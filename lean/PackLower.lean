import PackUpper

/-! 对任意两个大集同时选点，按阶梯矩阵指定的先后顺序交织。 -/
namespace PackFinite
open PackTriangle
variable {m n : Nat} {p : Shape n} {b : Bool} {x y z : Path n}

def Above (S : Path n → Prop) (k : Nat) (x : Path n) :=
  S x ∧ Ordered x ∧ ∀ i, k < x i
theorem pick_high {S : Path n → Prop} (s : Big S) (k : Nat) : ∃ x, Above S k x := by
  induction n generalizing k with
  | zero =>
    obtain ⟨x,h⟩ := s
    exact ⟨x,h,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨a,t,v⟩ := s k
    obtain ⟨x,h,o,r⟩ := ih v a
    refine ⟨push a x,h,ord_push o r,?_⟩
    intro i
    cases i using Fin.cases
    · exact t
    exact Nat.lt_trans t (r _)

def Interleave (M : Matrix m n) (x : Path m) (y : Path n) :=
  ∀ i j, (M i j = true → x i < y j) ∧ (M i j = false → y j < x i)

theorem interleave {S : Path m → Prop} {T : Path n → Prop} (s : Big S) (t : Big T)
    {M : Matrix m n} (h : Stair M) (k : Nat) :
    ∃ x y, Above S k x ∧ Above T k y ∧ Interleave M x y := by
  induction m generalizing n k with
  | zero =>
    obtain ⟨x,a⟩ := pick_high s k
    obtain ⟨y,c⟩ := pick_high t k
    exact ⟨x,y,a,c,fun i => Fin.elim0 i⟩
  | succ m ih =>
    induction n generalizing k with
    | zero =>
      obtain ⟨x,a⟩ := pick_high s k
      obtain ⟨y,c⟩ := pick_high t k
      exact ⟨x,y,a,c,fun _ j => Fin.elim0 j⟩
    | succ n inner =>
      cases e : M 0 0 with
      | true =>
        obtain ⟨a,u,v⟩ := s k
        have r : Stair (fun (i : Fin m) j => M i.succ j) :=
          fun _ _ _ _ p q => h _ _ _ _ (Nat.succ_le_succ p) q
        obtain ⟨x,y,⟨sx,ox,rx⟩,⟨sy,oy,ry⟩,w⟩ := ih v t r a
        refine ⟨push a x,y,⟨sx,ord_push ox rx,?_⟩,⟨sy,oy,fun i => Nat.lt_trans u (ry i)⟩,?_⟩
        · intro i
          cases i using Fin.cases
          · exact u
          exact Nat.lt_trans u (rx _)
        intro i j
        cases i using Fin.cases
        · have p := h 0 0 0 j (Nat.le_refl _) (Nat.zero_le _) e
          exact ⟨fun _ => ry j,fun no => Bool.noConfusion (p.symm.trans no)⟩
        exact w _ _
      | false =>
        obtain ⟨a,u,v⟩ := t k
        have r : Stair (fun i (j : Fin n) => M i j.succ) :=
          fun _ _ _ _ p q => h _ _ _ _ p (Nat.succ_le_succ q)
        obtain ⟨x,y,⟨sx,ox,rx⟩,⟨sy,oy,ry⟩,w⟩ := inner v r a
        refine ⟨x,push a y,⟨sx,ox,fun i => Nat.lt_trans u (rx i)⟩,⟨sy,ord_push oy ry,?_⟩,?_⟩
        · intro j
          cases j using Fin.cases
          · exact u
          exact Nat.lt_trans u (ry _)
        intro i j
        cases j using Fin.cases
        · exact ⟨fun p => Bool.noConfusion ((h i 0 0 0 (Nat.zero_le _) (Nat.le_refl _) p).symm.trans e),
            fun _ => rx i⟩
        exact w _ _

theorem found (a : Allowed b p) {S} (s : Big S) (k) :
    ∃ x y, Above S k x ∧ Above S k y ∧ Fits p x y := by
  induction p generalizing k with
  | fork M =>
    rw [Allowed] at a
    obtain ⟨x,y,q,r,w⟩ := interleave s s a.1.1 k
    refine ⟨x,y,q,r,?_⟩
    rw [Fits]
    refine ⟨q.2.1,r.2.1,?_,?_,(w 0 0).1 a.1.2⟩
    · intro i j
      cases t : M i j with
      | false => exact (Nat.ne_of_lt ((w i j).2 t)).symm
      | true => exact Nat.ne_of_lt ((w i j).1 t)
    funext i j
    cases t : M i j with
    | false => exact decide_eq_false (Nat.not_lt_of_ge (Nat.le_of_lt ((w i j).2 t)))
    | true => exact mat_lt.mpr ((w i j).1 t)
  | under p ih =>
    obtain ⟨j,lt,h⟩ := s k
    obtain ⟨x,y,⟨u,o,f⟩,⟨v,r,g⟩,z⟩ := ih a h j
    refine ⟨push j x,push j y,⟨u,ord_push o f,?_⟩,⟨v,ord_push r g,?_⟩,?_⟩
    · intro i
      cases i using Fin.cases
      · exact lt
      exact Nat.lt_trans lt (f _)
    · intro i
      cases i using Fin.cases
      · exact lt
      exact Nat.lt_trans lt (g _)
    rw [Fits]
    exact ⟨ord_push o f,ord_push r g,rfl,z⟩

theorem no_triple (a : Allowed b p) (u : Fits p x y) (v : Fits p x z) (w : Fits p y z) :
    False := by
  induction p with
  | fork M =>
    rw [Allowed] at a
    rw [Fits] at u v w
    obtain ⟨ox,oy,d,rfl,_⟩ := u
    have c : Realizable x y := ⟨x,y,z,ox,oy,v.2.1,d,v.2.2.1,w.2.2.1,
      mat_same.mp rfl,mat_same.mp v.2.2.2.1.symm,mat_same.mp w.2.2.2.1.symm⟩
    exact a.2.1 ((noncycle d).mpr (excludes c))
  | under p ih =>
    rw [Fits] at u v w
    exact ih a u.2.2.2 v.2.2.2 w.2.2.2

theorem ends_left (a : Allowed true p) (u : Fits p x y) : ∀ i, ∃ j, y i < x j := by
  induction p with
  | @fork n M =>
    rw [Allowed] at a
    rw [Fits] at u
    obtain ⟨_,o,d,rfl,_⟩ := u
    intro i
    have t : y (Fin.last n) < x (Fin.last n) := (mat_gt d).mp (a.2.2 rfl)
    have no : ¬ Fin.last n < i := Nat.not_lt_of_le (Nat.le_of_lt_succ i.isLt)
    have := ordered_reflect o (Fin.last n) i
    exact ⟨Fin.last n,by omega⟩
  | @under n p ih =>
    rw [Fits] at u
    intro i
    cases i using Fin.cases with
    | succ i =>
      obtain ⟨j,t⟩ := ih a u.2.2.2 i
      exact ⟨j.succ,t⟩
    | zero =>
      cases n with
      | zero => cases p
      | succ n =>
        rw [← u.2.2.1]
        exact ⟨Fin.succ 0,u.1 _ _ (Nat.succ_pos _)⟩

def colour (p : Shape n) : Graph n := fun x y => Fits p (code x) (code y)
theorem colour_bad (a : Allowed b p) : Bad (colour p) := by
  refine ⟨fun _ _ _ => no_triple a,?_⟩
  intro S h
  let T := fun z => ∃ x, S x ∧ code x = z
  obtain ⟨f,g,r⟩ := h.copy
  have big : Big T := big_of_emb _ (code_emb.comp g) (fun x => ⟨_,r x,rfl⟩)
  obtain ⟨_,_,⟨⟨x,m,rfl⟩,_⟩,⟨⟨y,l,rfl⟩,_⟩,e⟩ := found a big 0
  exact ⟨x,m,y,l,code_emb.reflect e.base.2.2,e⟩

theorem code_high (x : Path n) (i) : x i ≤ code x i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [code]
    cases i using Fin.cases with
    | zero => exact Nat.le_add_left _ _
    | succ i =>
      exact Nat.le_trans (ih (tl x) i) ((seq_rise _).bound _)

theorem colour_forward (a : Allowed true p) : Forward (colour p) := by
  intro x
  let t := top (code x) (List.finRange n)
  obtain ⟨L,h⟩ := tables n t
  refine ⟨L.map (fun f i => (f i).val),?_⟩
  intro y e
  have bounded (i) : y i < t := by
    obtain ⟨j,u⟩ := ends_left a e i
    exact Nat.lt_of_le_of_lt (code_high _ _) (Nat.lt_of_lt_of_le u (le_top _ _ (by simp)))
  exact List.mem_map.mpr ⟨fun i => ⟨_,bounded i⟩,h _,rfl⟩
end PackFinite
#print axioms PackFinite.colour_bad
#print axioms PackFinite.colour_forward
