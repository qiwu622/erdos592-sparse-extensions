import BudgetRankCut

/-!
若有界次水平集的秩共尾于极限指数，则任意满足预算的图都有满秩独立集。
这一向完全不用禁止蓝三角的假设。
-/
noncomputable section
open Set Ordinal Cardinal Particion592.Rangos.Anclaje
open scoped Ordinal Cardinal
namespace Particion592.Rangos
universe u
variable {a : O.{u}} {C : O.{u} → O.{u} → Prop} {g : O.{u} → ℕ}

theorem cofinal_seq (num : a.card ≤ ℵ₀) (lim : Limite a) :
    ∃ h : ℕ → O.{u}, (∀ i, h i < a) ∧ ∀ b < a, ∃ i, ∀ j ≥ i, b < h j := by
  classical
  obtain ⟨e,enum⟩ := de_cardinal num
  let v (n : ℕ) := if e n < a then e n else 0
  let h : ℕ → O.{u} := Nat.rec 0 (fun i x => max x (v i))
  have start : 0 < a := lt_of_le_of_ne zero_le (Ne.symm lim.1)
  have step (n) : h (n+1) = max (h n) (v n) := rfl
  have mono : Monotone h := monotone_nat_of_le_succ fun n => by rw [step]; exact le_max_left _ _
  refine ⟨h,?_,?_⟩
  · intro i
    induction i with
    | zero => exact start
    | succ i ih =>
      rw [step]
      exact max_lt ih (by unfold v; split <;> assumption)
  intro b hb
  obtain ⟨i,hi⟩ := enum _ (lim.gap b hb)
  have ei : e i < a := hi.symm ▸ lim.gap b hb
  refine ⟨i+1,fun j hj => lt_of_lt_of_le ?_ (mono hj)⟩
  rw [step]
  exact lt_of_lt_of_le (by rw [show v i = e i from ite_eq_left ei,hi]
                           exact lt_add_of_pos_right _ zero_lt_one) (le_max_right _ _)

theorem rich_interval (lim : Limite a) (fail : ¬ LowRank a g)
    {l b : O.{u}} (hl : l < ω^a) (hb : b < a) :
    ∃ z < ω^a, l < z ∧ ∃ d, Alta (· < ·) b {x | x ∈ Ico l z ∧ g x ≤ d} := by
  obtain ⟨q,hq,n,short⟩ := (lt_omega0_opow lim.1).mp hl
  let k := max b (q+1)
  have ka : k < a := max_lt hb (lim.gap _ hq)
  have large : l < ω^k := short.trans_le
    ((opow_mul_lt_opow (natCast_lt_omega0 n) (lt_add_of_pos_right q zero_lt_one)).le.trans
      ((opow_le_opow_iff_right one_lt_omega0).mpr (le_max_right _ _)))
  have e : ∃ d, Alta (· < ·) (k+1) {x | x < ω^a ∧ g x ≤ d} := by
    by_contra! h
    exact fail ⟨_,lim.gap _ ka,h⟩
  obtain ⟨d,t⟩ := e
  cases t.bloques (lt_add_of_pos_right k zero_lt_one) 2 with
  | paso p r sep high chain =>
    cases chain with
    | paso s _ _ h _ =>
      obtain ⟨z,hz⟩ := h.hay
      obtain ⟨x,hx⟩ := (tail_full high large).hay
      refine ⟨z,(r (s hz)).1,hx.2.trans_lt (sep _ hx.1 z (s hz)),d,?_⟩
      exact ((tail_full high large).bajar (le_max_left b _)).subir
        (fun _ hy => ⟨⟨hy.2,sep _ hy.1 z (s hz)⟩,(p hy.1).2⟩)

/-- 在任给共尾精度下找出互相分离、预算在每一块分别有界的独立集。 -/
theorem rich_blocks (num : a.card ≤ ℵ₀) (lim : Limite a) (fail : ¬ LowRank a g)
    (cap : Capped (ω^a) C g) {h : ℕ → O.{u}} (lt : ∀ i, h i < a) :
    ∃ (S : ℕ → Set O.{u}) (d : ℕ → ℕ),
      (∀ i, S i ⊆ Iio (ω^a)) ∧ (∀ i, Alta (· < ·) (h i) (S i)) ∧
      (∀ i j, i < j → Antes (· < ·) (S i) (S j)) ∧
      (∀ i x, x ∈ S i → g x ≤ d i) ∧ ∀ i, ¬ EdgeOn (· < ·) C (S i) := by
  classical
  let I := Iio (ω^a)
  have pick (i : ℕ) (l : I) : ∃ z : I, l < z ∧ ∃ d, ∃ S ⊆ Ico l.val z.val,
      Alta (· < ·) (h i) S ∧ (∀ x ∈ S, g x ≤ d) ∧ ¬ EdgeOn (· < ·) C S := by
    obtain ⟨z,hz,lz,d,u⟩ := rich_interval lim fail l.property (lt i)
    obtain ⟨V,v,w,r⟩ := cap.red num (fun _ hx => hx.1.2.trans hz) u (fun _ hx => hx.2)
    exact ⟨⟨z,hz⟩,lz,d,V,fun _ hx => (v hx).1,w,fun _ hx => (v hx).2,r⟩
  let x : ℕ → I := Nat.rec ⟨0,opow_pos _ omega0_pos⟩ (fun i l => (pick i l).choose)
  have step (i) : x i < x (i+1) ∧ ∃ d, ∃ S ⊆ Ico (x i).val (x (i+1)).val,
      Alta (· < ·) (h i) S ∧ (∀ z ∈ S, g z ≤ d) ∧ ¬ EdgeOn (· < ·) C S :=
    (pick i (x i)).choose_spec
  have mono : Monotone x := monotone_nat_of_le_succ fun i => (step i).1.le
  choose d S sub high low red using fun i => (step i).2
  refine ⟨S,d,fun i _ t => (sub i t).2.trans (x (i+1)).property,high,?_,low,red⟩
  intro i j ij y hy z hz
  exact (sub i hy).2.trans_le ((show (x (i+1)).val ≤ (x j).val from mono ij).trans (sub j hz).1)

theorem Capped.cofinal_red (num : a.card ≤ ℵ₀) (lim : Limite a) (cap : Capped (ω^a) C g)
    (fail : ¬ LowRank a g) :
    ∃ U ⊆ Iio (ω^a), Alta (· < ·) a U ∧ ¬ EdgeOn (· < ·) C U := by
  classical
  obtain ⟨h,lt,cof⟩ := cofinal_seq num lim
  obtain ⟨S,d,sub,high,sep,low,red⟩ := rich_blocks num lim fail cap lt
  have apart (i j x) (u : x ∈ S i) (v : x ∈ S j) : i = j := by
    rcases lt_trichotomy i j with l|e|l
    · exact (lt_irrefl _ (sep i j l _ u _ v)).elim
    · exact e
    exact (lt_irrefl _ (sep j i l _ v _ u)).elim
  let P (i : ℕ) (T : O.{u} → Prop) := Alta (· < ·) (h i) {x | T x}
  have part (i) : BudgetFusion.LargeSplit (P i) (fun x => x ∈ S i) := by
    intro m f b
    obtain ⟨j,hj,u⟩ := (high i).pocos_colores f (m+1) (fun x hx => Nat.lt_succ_of_le (b x hx))
    exact ⟨fun x => x ∈ Fibra f (S i) j,fun _ v => v.1,u,j,Nat.le_of_lt_succ hj,fun _ v => v.2⟩
  let E := fun x y => x < y ∧ y < ω^a ∧ C x y
  have deg (i x) (hx : x ∈ S i) : ∃ L : List O.{u}, L.length ≤ d i ∧ ∀ y, E x y → y ∈ L := by
    obtain ⟨L,l,u⟩ := cap _ (sub _ hx)
    exact ⟨L.toList,by rw [Finset.length_toList]; exact l.trans (low _ _ hx),
      fun y e => Finset.mem_toList.mpr (u y e.1 e.2.1 e.2.2)⟩
  obtain ⟨s,inc,T,into,highT,no⟩ := BudgetFusion.blocks (fun i x => x ∈ S i) P E apart part d deg
  have bound (i : ℕ) : i ≤ s i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (inc _ _ (Nat.lt_succ_self i)))
  let U := {x | ∃ i, T i x}
  have mem : U ⊆ Iio (ω^a) := by
    rintro x ⟨i,hx⟩
    exact sub _ (into _ _ hx)
  have grow (i) : Alta (· < ·) (h (s i)) U :=
    Alta.subir (highT i) fun _ hx => ⟨i,hx⟩
  refine ⟨U,mem,?_,?_⟩
  · rw [Alta]
    refine ⟨(grow 0).hay,?_⟩
    intro b hb n
    obtain ⟨i,k⟩ := cof _ hb
    exact (grow i).bloques (k _ (bound i)) n
  rintro ⟨x,⟨i,hx⟩,y,⟨j,hy⟩,xy,c⟩
  rcases lt_trichotomy i j with l|rfl|l
  · exact no i j l x hx y (into _ _ hy) ⟨xy,mem ⟨j,hy⟩,c⟩
  · exact red _ ⟨x,into _ _ hx,y,into _ _ hy,xy,c⟩
  exact xy.asymm (sep _ _ (inc _ _ l) _ (into _ _ hy) _ (into _ _ hx))

theorem limit_budget (num : a.card ≤ ℵ₀) (lim : Limite a) (absorb : ∀ b < a, b+a=a) :
    ¬ Independent592.BudgetRamsey (ω^a) g ↔ ForwardBad a ∧ LowRank a g := by
  rw [Independent592.budget_edges_iff]
  refine ⟨?_,fun h => low_cap num absorb h.2 h.1⟩
  rintro ⟨C,s,cap⟩
  refine ⟨⟨C,s,cap.finite⟩,?_⟩
  by_contra h
  obtain ⟨U,sub,high,no⟩ := cap.cofinal_red num lim h
  exact no (s.2 U sub high)

end Particion592.Rangos
#print axioms Particion592.Rangos.Capped.cofinal_red
#print axioms Particion592.Rangos.limit_budget
