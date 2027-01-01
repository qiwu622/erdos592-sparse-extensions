import PackCode

/-! 上界。逐行有限足以排除右端点含最大标号的型。 -/
namespace PackFinite
open PackTriangle
variable {n : Nat} {s : Nat → Nat} {p : Shape n} {x y : Path n} {G : Graph n}
def Row (x y : Path n) := ∀ i : Fin n, i.val + 1 < n → x i = y i
def Rows (G : Graph n) :=
  ∀ x y, ∃ k, ∀ z, Row y z → G x z → ∀ i, z i ≤ k
theorem Rows.pull (h : Rows G) (r : Rising s) : Rows (PackFinite.pull G (substPath s)) := by
  intro x y
  obtain ⟨k,v⟩ := h (substPath s x) (substPath s y)
  refine ⟨k,fun z t e i => Nat.le_trans (r.bound _) (v _ ?_ e i)⟩
  exact fun j u => congrArg s (t j u)

theorem Forward.rows (h : Forward G) : Rows G := by
  intro x _
  obtain ⟨L,w⟩ := h x
  let f (z : Path n) := top z (List.finRange n)
  exact ⟨top f L,fun z _ g i => Nat.le_trans (le_top _ _ (v:=i) (by simp))
    (le_top f L (w z g))⟩

def wrap (x : Path n) := push 0 (substPath Nat.succ x)
theorem Fits.wrap (h : Fits p x y) : Fits (.under p) (PackFinite.wrap x) (PackFinite.wrap y) := by
  have w := h.subst (s:=Nat.succ) (fun {_ _} => Nat.succ_lt_succ)
  rw [Fits]
  exact ⟨ord_push w.base.1 (fun _ => Nat.succ_pos _),
    ord_push w.base.2.1 (fun _ => Nat.succ_pos _),rfl,w⟩
theorem Rows.wrap {G : Graph (n+1)} (h : Rows G) : Rows (PackFinite.pull G PackFinite.wrap) := by
  intro x y
  obtain ⟨k,v⟩ := h (PackFinite.wrap x) (PackFinite.wrap y)
  refine ⟨k,fun z t e i => ?_⟩
  have row : Row (PackFinite.wrap y) (PackFinite.wrap z) := by
    intro j lt
    cases j using Fin.cases with
    | zero => rfl
    | succ j => exact congrArg Nat.succ (t _ (Nat.lt_of_succ_lt_succ lt))
  exact Nat.le_trans (Nat.le_succ _) (v _ row e i.succ)

theorem fork_triangle {M : Square (n+1)} {x y}
    (h : Fits (.fork M) x y) (c : Coherent M) :
    ∃ a b d, Fits (.fork M) a b ∧ Fits (.fork M) a d ∧ Fits (.fork M) b d := by
  rw [Fits] at h
  obtain ⟨ox,oy,D,rfl,f⟩ := h
  obtain ⟨a,b,d,u,v,w,l,k,m,e,q,r⟩ := realizes ox oy D ((noncycle D).mp c)
  exact ⟨a,b,d,⟨u,v,l,(mat_same.mpr e).symm,(e _ _).mp f⟩,
    ⟨u,w,k,(mat_same.mpr q).symm,(q _ _).mp f⟩,
    ⟨v,w,m,(mat_same.mpr r).symm,(r _ _).mp f⟩⟩

def raiseLast (x : Path (n+1)) (k : Nat) : Path (n+1) :=
  fun i => if i = Fin.last n then x i + k else x i
theorem fork_row {M : Square (n+1)} {x y} (h : Fits (.fork M) x y)
    (no : ¬ LastX M) (k) :
    Row y (raiseLast y k) ∧ Fits (.fork M) x (raiseLast y k) := by
  rw [Fits] at h
  obtain ⟨ox,oy,d,rfl,f⟩ := h
  have e : x (Fin.last n) < y (Fin.last n) := by
    apply mat_lt.mp
    unfold LastX at no
    cases t : matrix x y (Fin.last n) (Fin.last n)
    · exact (no t).elim
    rfl
  have le (i : Fin (n+1)) : i.val ≤ n := Nat.le_of_lt_succ i.isLt
  have small (i) : x i < y (Fin.last n) := by
    have z := (ordered_reflect ox (Fin.last n) i)
    have t : ¬ Fin.last n < i := Nat.not_lt_of_le (le i)
    omega
  have up (i) : y i ≤ raiseLast y k i := by unfold raiseLast; split <;> omega
  refine ⟨?_,ox,?_,?_,?_,Nat.lt_of_lt_of_le f (up 0)⟩
  · intro i t
    unfold raiseLast; split
    · rename_i w; subst i
      exact False.elim (Nat.lt_irrefl _ t)
    rfl
  · intro i j t
    have ne : i ≠ Fin.last n := by intro w; subst i; exact Nat.not_lt_of_le (le j) t
    rw [show raiseLast y k i = y i by simp [raiseLast,ne]]
    exact Nat.lt_of_lt_of_le (oy _ _ t) (up j)
  · intro i j
    by_cases eq : j = Fin.last n
    · subst j; exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (small _) (up _))
    simpa [raiseLast,eq] using d i j
  apply mat_same.mpr
  intro i j
  by_cases eq : j = Fin.last n
  · subst j
    exact ⟨fun _ => small _,fun _ => Nat.lt_of_lt_of_le (small _) (up _)⟩
  simp [raiseLast,eq]

def Solid (G : Graph n) (p : Shape n) := ∀ x y, Fits p x y → G x y
theorem allowed_of_solid {b : Bool} (tri : TriFree G) (row : b = true → Rows G)
    (a : Fits p x y) (solid : Solid G p) : Allowed b p := by
  induction p with
  | fork M =>
    have f : First M := by
      rw [Fits] at a
      rw [← a.2.2.2.1]
      exact ⟨stair_mat a.1 a.2.1,mat_lt.mpr a.2.2.2.2⟩
    refine ⟨f,?_,?_⟩
    · intro c
      obtain ⟨u,v,w,l,k,m⟩ := fork_triangle a c
      exact tri _ _ _ (solid _ _ l) (solid _ _ k) (solid _ _ m)
    intro e
    apply Classical.byContradiction
    intro no
    obtain ⟨k,t⟩ := row e x y
    obtain ⟨q,r⟩ := fork_row a no (k+1)
    have bad := t _ q (solid _ _ r) (Fin.last _)
    simp only [raiseLast,ite_true] at bad
    omega
  | under p ih =>
    rw [Allowed]
    have u := a
    rw [Fits] at u
    exact ih (G:=pull G wrap) (fun _ _ _ => tri _ _ _) (fun e => (row e).wrap)
      u.2.2.2 (fun _ _ h => solid _ _ h.wrap)

def Apart {k} (F : Fin k → Graph n) :=
  ∀ i j x y, F i x y → F j x y → i = j
def Family (b : Bool) (n k : Nat) := ∃ F : Fin k → Graph n,
  Apart F ∧ ∀ i, Bad (F i) ∧ (b = true → Rows (F i))

theorem upper {b : Bool} {k} (h : Family b n k) : k ≤ total b n := by
  obtain ⟨F,a,g⟩ := h
  obtain ⟨s,r,w⟩ := normalize F
  let C i := pull (F i) (substPath s)
  have hit i : ∃ p, Allowed b p ∧ Solid (C i) p ∧ ∃ x y, Fits p x y := by
    have bad := (g i).1.pull (subst_emb r)
    obtain ⟨p,x,y,hp,e⟩ := edge_type bad
    have solid : Solid (C i) p := fun _ _ t => (w i p _ _ _ _ hp t).mp e
    exact ⟨p,allowed_of_solid bad.1 (fun e => ((g i).2 e).pull r) hp solid,solid,x,y,hp⟩
  let f i := Classical.choose (hit i)
  have p i : Allowed b (f i) ∧ Solid (C i) (f i) ∧ ∃ x y, Fits (f i) x y :=
    Classical.choose_spec (hit i)
  have size : Size (fun _ : Fin k => True) k :=
    ⟨List.finRange k,List.nodup_finRange _,by simp,by simp⟩
  apply size.injection (count_shapes b n) f (fun i _ => (p i).1)
  intro i _ j _ eq
  obtain ⟨x,y,t⟩ := (p i).2.2
  exact a _ _ _ _ ((p i).2.1 _ _ t) ((p j).2.1 _ _ (eq ▸ t))
end PackFinite
#print axioms PackFinite.upper
