import OrdinalLayers

/-! 任意有限初始约束可由一个尾部同时满足。还可在指定的共尾集序列中逐步选点。 -/
noncomputable section
open Set Ordinal
open scoped Ordinal
namespace Particion592.Rangos
universe w
variable {a b : O.{w}} {C : O.{w} → O.{w} → Prop} {h : O.{w} → ℕ}

theorem Layers.finite_after (s : Layers a b C h) (F : Finset O.{w})
    (sub : ∀ x ∈ F, x < ω^a) : ∃ z < ω^a, ∀ y, z ≤ y → y < ω^a →
      ∀ x ∈ F, x < y ∧ ¬ C x y := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0,opow_pos _ omega0_pos,fun _ _ _ _ q => (Finset.notMem_empty _ q).elim⟩
  | @insert x F _ ih =>
    obtain ⟨u,hu,xu,q⟩ := s.after (sub x (Finset.mem_insert_self _ _))
    obtain ⟨v,hv,p⟩ := ih (fun y hy => sub y (Finset.mem_insert_of_mem hy))
    refine ⟨max u v,max_lt hu hv,?_⟩
    intro y le hy i hi
    rcases Finset.mem_insert.mp hi with rfl | k
    · exact ⟨xu.trans_le ((le_max_left _ _).trans le),q _ ((le_max_left _ _).trans le) hy⟩
    exact p _ ((le_max_right _ _).trans le) hy _ k

def UnboundedAt (α : O.{w}) (T : Set O.{w}) := ∀ i < α, ∃ x ∈ T, i ≤ x ∧ x < α

theorem Layers.diagonal (s : Layers a b C h) (T : ℕ → Set O.{w})
    (cof : ∀ n, UnboundedAt (ω^a) (T n)) (F : Finset O.{w}) (sub : ∀ x ∈ F, x < ω^a) :
    ∃ g : ℕ → O.{w}, StrictMono g ∧ (∀ n, g n ∈ T n ∧ g n < ω^a) ∧
      (∀ n m, n < m → ¬ C (g n) (g m)) ∧ (∀ n, ∀ x ∈ F, x < g n ∧ ¬ C x (g n)) := by
  classical
  let A := {D : Finset O.{w} // ∀ x ∈ D, x < ω^a}
  have step (n : ℕ) (D : A) : ∃ y ∈ T n, y < ω^a ∧ ∀ x ∈ D.val, x < y ∧ ¬ C x y := by
    obtain ⟨z,hz,k⟩ := s.finite_after _ D.property
    obtain ⟨y,hy,zy,lt⟩ := cof n z hz
    exact ⟨y,hy,lt,k _ zy lt⟩
  choose pick rule using step
  let states : ℕ → A := Nat.rec ⟨F,sub⟩ fun n D => ⟨insert (pick n D) D.val,by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | u
    · exact (rule n D).2.1
    exact D.property _ u⟩
  let g := fun n => pick n (states n)
  have next (n : ℕ) : (states (n+1)).val = insert (g n) (states n).val := rfl
  have grow : Monotone (fun n => (states n).val) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [next]
    exact Finset.subset_insert _ _
  have k (i j : ℕ) (lt : i < j) : g i < g j ∧ ¬ C (g i) (g j) := by
    apply (rule j (states j)).2.2
    apply (show (states (i+1)).val ⊆ (states j).val from grow lt)
    rw [next]
    exact Finset.mem_insert_self _ _
  exact ⟨g,fun i j lt => (k i j lt).1,fun n => ⟨(rule n _).1,(rule n _).2.1⟩,
    fun i j lt => (k i j lt).2,fun n x hx => (rule n (states n)).2.2 x
      ((show F ⊆ (states n).val from grow (Nat.zero_le n)) hx)⟩

theorem Layers.cofinal (s : Layers a b C h) (F : Finset O.{w}) (sub : ∀ x ∈ F, x < ω^a) :
    ∃ g : ℕ → O.{w}, StrictMono g ∧ (∀ n, g n < ω^a) ∧ UnboundedAt (ω^a) (range g) ∧
      (∀ n m, n < m → ¬ C (g n) (g m)) ∧ (∀ n, ∀ x ∈ F, x < g n ∧ ¬ C x (g n)) := by
  let T := fun n => {x | n < h x}
  have cof : ∀ n, UnboundedAt (ω^a) (T n) := by
    intro n i hi
    obtain ⟨x,hx,lt⟩ := s.escape (max n (h i))
    refine ⟨x,(le_max_left _ _).trans_lt lt,?_,hx⟩
    exact le_of_not_gt fun xi => lt.not_ge ((s.mono _ _ xi hi).trans (le_max_right _ _))
  obtain ⟨g,mono,mem,red,ext⟩ := s.diagonal T cof F sub
  refine ⟨g,mono,fun n => (mem n).2,?_,red,ext⟩
  intro i hi
  exact ⟨g (h i),⟨h i,rfl⟩,le_of_not_gt fun lt =>
    (not_le_of_gt (show h i < h (g (h i)) from (mem (h i)).1)) (s.mono _ _ lt hi),(mem _).2⟩

end Particion592.Rangos
#print axioms Particion592.Rangos.Layers.cofinal
#print axioms Particion592.Rangos.Layers.diagonal
