import OrdinalBudgetBound

/-!
按题面使用无向边与真正的顶点有限集。点的预算按序数坐标读取。
从染色抽回秩谓词及其逆向均无需可数性，也没有使用候选指数正向定理。
-/
noncomputable section
open Set Ordinal Cardinal Particion592.Rangos
open scoped Ordinal Cardinal
namespace Independent592
universe u

def Within {α : Ordinal.{u}} (c : Edge α → Colour) (g : Ordinal.{u} → ℕ) :=
  ∀ i : α.ToType, ∃ L : Finset α.ToType, L.card ≤ g (idxOf i) ∧
    ∀ j (ij : i < j), c ⟨(i,j),ij⟩ = .blue → j ∈ L

def BudgetRamsey (α : Ordinal.{u}) (g : Ordinal.{u} → ℕ) :=
  ∀ c : Edge α → Colour, Within c g →
    (∃ f : α.ToType → α.ToType, ∃ hf : StrictMono f,
      ∀ i j (hij : i < j), c ⟨(f i, f j), hf hij⟩ = .red) ∨
    (∃ i j k : α.ToType, ∃ hij : i < j, ∃ hjk : j < k,
      c ⟨(i,j),hij⟩ = .blue ∧ c ⟨(i,k),hij.trans hjk⟩ = .blue ∧ c ⟨(j,k),hjk⟩ = .blue)

theorem Ramsey.restrict {α : Ordinal.{u}} (s : Ramsey α) (g : Ordinal.{u} → ℕ) :
    BudgetRamsey α g := fun c _ => s c

theorem budget_edges_iff (a : Ordinal.{u}) (g : Ordinal.{u} → ℕ) :
    ¬ BudgetRamsey (ω^a) g ↔ ∃ C, BadAt a C ∧ Capped (ω^a) C g := by
  classical
  let α := ω^a
  let d := point 0 (show 0 < α from opow_pos _ omega0_pos)
  let atOrd := fun i => if hi : i < α then point i hi else d
  have val (x) (hx : x < α) : idxOf (atOrd x) = x := by
    rw [show atOrd x = point x hx from dite_eq_left hx,point_idx]
  have lift (i : α.ToType) : atOrd (idxOf i) = i := by
    apply (idx_strict α).injective
    exact val _ (idx_mem i)
  have asc (x y) (xy : x < y) (hy : y < α) : atOrd x < atOrd y :=
    (idx_strict α).lt_iff_lt.mp (by rw [val x (xy.trans hy),val y hy];exact xy)
  constructor
  · intro miss
    obtain ⟨c,q⟩ := not_forall.mp miss
    obtain ⟨low,no⟩ := not_imp.mp q
    let C := fun x y => ∃ h : atOrd x < atOrd y, c ⟨(atOrd x,atOrd y),h⟩ = .blue
    refine ⟨C,⟨?_,?_⟩,?_⟩
    · rintro i j k _ _ _ ⟨ij,u⟩ ⟨_,v⟩ ⟨jk,w⟩
      exact no (.inr ⟨_,_,_,ij,jk,u,v,w⟩)
    · intro U sub big
      obtain ⟨e,mem,ord⟩ := ordinal_rank_iff.mp big
      let f := fun i : α.ToType => atOrd (e (idxOf i))
      have lt {i j : α.ToType} (ij : i < j) : e (idxOf i) < e (idxOf j) :=
        ord _ _ (idx_strict α ij) (idx_mem j)
      have mono : StrictMono f := fun _ j ij => asc _ _ (lt ij) (sub (mem _ (idx_mem j)))
      by_contra red
      apply no
      refine .inl ⟨f,mono,?_⟩
      intro i j ij
      cases h : c ⟨(f i,f j),mono ij⟩ with
      | red => rfl
      | blue => exact (red ⟨_,mem _ (idx_mem i),_,mem _ (idx_mem j),lt ij,mono ij,h⟩).elim
    intro x hx
    obtain ⟨L,l,m⟩ := low (atOrd x)
    rw [val x hx] at l
    refine ⟨L.image idxOf,Finset.card_image_le.trans l,?_⟩
    rintro y _ hy ⟨u,h⟩
    exact Finset.mem_image.mpr ⟨atOrd y,m _ u h,val _ hy⟩
  rintro ⟨C,b,cap⟩ r
  let c : Edge α → Colour := fun p =>
    if C (idxOf p.val.1) (idxOf p.val.2) then .blue else .red
  have blue (p : Edge α) (h : c p = .blue) : C (idxOf p.val.1) (idxOf p.val.2) := by
    by_contra n
    simp [c,n] at h
  have low : Within c g := by
    intro i
    obtain ⟨L,l,m⟩ := cap _ (idx_mem i)
    refine ⟨L.image atOrd,Finset.card_image_le.trans l,?_⟩
    intro j ij h
    exact Finset.mem_image.mpr ⟨idxOf j,m _ (idx_strict _ ij) (idx_mem j) (blue _ h),lift j⟩
  rcases r c low with ⟨f,hf,red⟩|⟨i,j,k,ij,jk,u,v,w⟩
  · let e := fun i : α.ToType => idxOf (f i)
    have mono := (idx_strict α).comp hf
    have high : Alta (· < ·) a (range e) :=
      Copia.alta ⟨fun x => e (atOrd x),fun x _ => ⟨_,rfl⟩,
        fun x y xy hy => mono (asc _ _ xy hy)⟩
    obtain ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,lt,edge⟩ := b.2 _ (by
      rintro _ ⟨i,rfl⟩
      exact idx_mem (f i)) high
    have h := red i j (mono.lt_iff_lt.mp lt)
    change C (idxOf (f i)) (idxOf (f j)) at edge
    simp [c,edge] at h
  exact b.1 _ _ _ (idx_strict α ij) (idx_strict α jk) (idx_mem k)
    (blue _ u) (blue _ v) (blue _ w)

theorem budget_reduction {a : Ordinal.{u}} (num : a.card ≤ ℵ₀)
    {g : Ordinal.{u} → ℕ} (p : ProperBudget (ω^a) g) :
    ¬ BudgetRamsey (ω^a) g ↔ ForwardBad a :=
  (budget_edges_iff a g).trans (capped_iff num p)

end Independent592
#print axioms Independent592.budget_edges_iff
#print axioms Independent592.budget_reduction
