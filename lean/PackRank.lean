import PackRamsey

/-!
将有限族坐标规范化。以严格前驱数为槽号，重复标号使用同一槽号。
在稀释的自然数序列中留出空位，再把每个槽号延伸为严格递增的全表。
-/
namespace PackFinite
open PackTriangle
variable {V : Type} {n : Nat}

def OrderEq (x y : V → Nat) := ∀ i j, x i < x j ↔ y i < y j
def small (x : V → Nat) (i j : V) := x i < x j
noncomputable def slot (L : List V) (x : V → Nat) (i : V) : Fin (L.length+1) := by
  classical
  exact ⟨rank (small x) L i,Nat.lt_succ_of_le (List.length_filter_le _ _)⟩

theorem slot_lt (L : List V) (h : Covered L) (x : V → Nat) {i j} (t : x i < x j) :
    slot L x i < slot L x j :=
  rank_lt (small x) (fun _ => Nat.lt_irrefl _) (fun u v => Nat.lt_trans u v) t L (h i)
theorem slot_same (L : List V) {x y : V → Nat} (e : OrderEq x y) : slot L x = slot L y := by
  have eq : small x = small y := funext fun i => funext fun j => propext (e i j)
  funext i
  apply Fin.ext
  change rank (small x) L i = rank (small y) L i
  rw [eq]

def space (m a : Nat) := (a+1)*(m+1)
theorem spaced (m) {a b} (lt : a < b) : space m a + m < space m b := by
  have u := Nat.mul_le_mul_right (m+1) lt
  change (a+1)*(m+1) ≤ b*(m+1) at u
  unfold space
  rw [Nat.succ_mul b]
  omega

def top (f : V → Nat) (L : List V) := L.foldr (fun x n => max (f x) n) 0
theorem top_le {f : V → Nat} {a} (L : List V) (h : ∀ v, f v ≤ a) : top f L ≤ a := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons v l ih => exact Nat.max_le.mpr ⟨h _,ih⟩
theorem le_top (f : V → Nat) (L : List V) {v} (h : v ∈ L) : f v ≤ top f L := by
  induction L with
  | nil => contradiction
  | cons w l ih =>
    rcases List.mem_cons.mp h with eq|p
    · subst v; exact Nat.le_max_left _ _
    exact Nat.le_trans (ih p) (Nat.le_max_right _ _)

theorem insert_slots (L : List V) (cover : Covered L) (x : V → Nat) :
    ∃ u : Path (L.length+1), Ordered u ∧
      ∀ i, u (slot L x i) = space L.length (x i) := by
  let m := L.length
  let r i := (slot L x i).val
  let a i := space m (x i)
  let f (j : Nat) (i : V) := if r i ≤ j then a i - r i else 0
  have rle (i) : r i ≤ m := Nat.le_of_lt_succ (slot L x i).isLt
  have high (i) : m ≤ a i := by
    unfold a space
    rw [Nat.succ_mul]
    omega
  refine ⟨fun j => j.val + top (f j.val) L,?_,?_⟩
  · intro i j lt
    have q : top (f i.val) L ≤ top (f j.val) L := by
      apply top_le
      intro v
      apply Nat.le_trans _ (le_top (f j.val) L (cover v))
      have t : i.val < j.val := lt
      unfold f
      split <;> split <;> omega
    exact Nat.add_lt_add_of_lt_of_le lt q
  intro i
  change r i + top (f (r i)) L = a i
  have lo := le_top (f (r i)) L (cover i)
  have hi : top (f (r i)) L ≤ a i - r i := by
    apply top_le
    intro v
    unfold f
    split
    · rename_i h
      rcases Nat.lt_trichotomy (x v) (x i) with l|e|l
      · have d : a v + m < a i := spaced _ l
        have := rle i
        omega
      · have z : r v = r i := by
          apply Fin.val_eq_of_eq
          apply Fin.ext
          change rank (small x) L v = rank (small x) L i
          unfold rank
          congr 2
          funext j
          apply decide_eq_decide.mpr
          simp [small,e]
        simp [a,e,z]
      have w : r i < r v := slot_lt L cover x l
      omega
    exact Nat.zero_le _
  rw [show f (r i) i = a i - r i by simp [f]] at lo
  have := rle i
  have := high i
  omega

theorem space_rise (m) : Rising (space m) := by
  intro a b t
  have := spaced m t
  omega

def Canon (s : Nat → Nat) (P : (V → Nat) → Prop) :=
  ∀ x y, OrderEq x y → (P (s ∘ x) ↔ P (s ∘ y))

theorem canon_all (L : List V) (h : Covered L) (T : List (V → Fin (L.length+1))) (t : Covered T)
    {I : Type} (D : List I) (d : Covered D) (P : I → (V → Nat) → Prop) :
    ∃ s, Rising s ∧ ∀ i, Canon s (P i) := by
  let U := D.flatMap (fun i => T.map (fun r => (i,r)))
  have all (i) (r) : (i,r) ∈ U :=
    List.mem_flatMap.mpr ⟨i,d i,List.mem_map.mpr ⟨r,t r,rfl⟩⟩
  let Q (p : I × (V → Fin (L.length+1))) (u : Path (L.length+1)) := P p.1 (u ∘ p.2)
  obtain ⟨B,b,_,w⟩ := finite_ramsey _ all_high Q U
  obtain ⟨a,ha,mem⟩ := increasing_picks _ b
  let s := a ∘ space L.length
  refine ⟨s,fun {_ _} h => ha (space_rise _ h),?_⟩
  intro i x y eq
  obtain ⟨p,hp⟩ := w (i,slot L x) (all _ _)
  have same (z : V → Nat) (e : slot L x = slot L z) : P i (s ∘ z) ↔ p := by
    obtain ⟨u,o,g⟩ := insert_slots L h z
    have v : (a ∘ u) ∘ slot L x = s ∘ z := by
      rw [e]
      funext j
      exact congrArg a (g j)
    rw [← v]
    exact hp (a ∘ u) (fun _ _ t => ha (o _ _ t)) (fun _ => mem _)
  exact (same x rfl).trans (same y (slot_same _ eq)).symm

end PackFinite
#print axioms PackFinite.canon_all
