import OrdinalLayers

/-! 在 ω^(a+1) 的每个 ω^a 块开头嵌入一对蓝点。任何长度 ω^a+2 的区间都含一整对。
这里只要求每个尾部含蓝边。 -/
noncomputable section
open Set Ordinal
open scoped Ordinal
namespace Particion592.Rangos
universe w
namespace Breaks
variable {a α : O.{w}} {C : O.{w} → O.{w} → Prop}

def Recurrent (α : O.{w}) (C : O.{w} → O.{w} → Prop) :=
  ∀ l < α, EdgeOn (· < ·) C (Ico l α)

theorem recur (hit : ∀ U ⊆ Iio (ω^a), Alta (· < ·) a U → EdgeOn (· < ·) C U) :
    Recurrent (ω^a) C := by
  intro l hl
  exact hit _ (fun _ hx => hx.2) (window_iff.mpr (add_omega0_opow hl).le)

theorem spaced (_ha : 0 < a) (r : Recurrent (ω^(a+1)) C) :
    ∃ x y : ℕ → O.{w}, (∀ n, x n < y n ∧ y n < ω^(a+1) ∧ C (x n) (y n)) ∧
      ∀ i j, i < j → y i + ω^a ≤ x j := by
  let A := {l : O.{w} // l < ω^(a+1)}
  have one (l : A) : ∃ x y, l.val ≤ x ∧ x < y ∧ y < ω^(a+1) ∧ C x y := by
    obtain ⟨x,hx,y,hy,xy,c⟩ := r l.val l.property
    exact ⟨x,y,hx.1,xy,hy.2,c⟩
  choose f g spec using one
  have le : ω^a < ω^(a+1) := (opow_lt_opow_iff_right one_lt_omega0).mpr
    (lt_add_of_pos_right _ zero_lt_one)
  let states : ℕ → A := Nat.rec ⟨0,opow_pos _ omega0_pos⟩ (fun _ s =>
    ⟨g s + ω^a,isPrincipal_add_omega0_opow _ (spec s).2.2.1 le⟩)
  have grow : Monotone (fun i => (states i).val) := by
    apply monotone_nat_of_le_succ
    intro i
    exact (spec _).1.trans ((spec _).2.1.le.trans le_self_add)
  exact ⟨fun i => f (states i), fun i => g (states i),fun i => (spec _).2,
    fun i j ij => (show (states (i+1)).val ≤ (states j).val from grow ij).trans (spec _).1⟩

/-- 块内把首点改为 x，余下点从 y 开始依次排列。 -/
def block (x y t : O.{w}) := if t = 0 then x else y+(t-1)

theorem block_spec {x y : O.{w}} (xy : x < y) {t} (ht : t < ω^a) :
    x ≤ block x y t ∧ block x y t < y+ω^a := by
  unfold block
  split
  · exact ⟨le_rfl,xy.trans_le le_self_add⟩
  exact ⟨xy.le.trans le_self_add,(add_lt_add_iff_left y).mpr ((Ordinal.sub_le_self _ _).trans_lt ht)⟩

theorem block_strict {x y : O.{w}} (xy : x < y) : StrictMono (block x y) := by
  intro i j lt
  have j0 := (zero_le.trans_lt lt).ne'
  unfold block
  rw [ite_eq_right j0]
  split
  · exact xy.trans_le le_self_add
  next i0 =>
    apply (add_lt_add_iff_left y).mpr
    apply (add_lt_add_iff_left 1).mp
    rwa [Ordinal.add_sub_cancel_of_le (Order.one_le_iff_ne_zero.mpr i0),
      Ordinal.add_sub_cancel_of_le (Order.one_le_iff_ne_zero.mpr j0)]

theorem embed (ha : 0 < a) (r : Recurrent (ω^(a+1)) C) :
    ∃ e, Inside (ω^(a+1)) e ∧ ∀ i < ω^(a+1),
      EdgeOn (· < ·) (fun x y => C (e x) (e y)) (Ico i (i+(ω^a+2))) := by
  obtain ⟨x,y,k,sep⟩ := spaced ha r
  let d := ω^a
  have pd : 0 < d := opow_pos _ omega0_pos
  have ld : 1 < d := Independent592.Margin.unit_lt ha
  have lt : d < ω^(a+1) := (opow_lt_opow_iff_right one_lt_omega0).mpr
    (lt_add_of_pos_right _ zero_lt_one)
  have cast (i) (hi : i < ω^(a+1)) : ∃ n : ℕ, i / d = (n : O.{w}) := by
    rw [opow_add_one] at hi
    exact lt_omega0.mp ((lt_mul_iff_div_lt pd.ne').mp hi)
  let idx := fun i => if hi : i < ω^(a+1) then (cast i hi).choose else 0
  have key (i) (hi : i < ω^(a+1)) : i/d = (idx i : O.{w}) := by
    simpa only [idx,dite_eq_left hi] using (cast i hi).choose_spec
  let e := fun i => block (x (idx i)) (y (idx i)) (i%d)
  have bd (i) : x (idx i) ≤ e i ∧ e i < y (idx i)+d :=
    block_spec (k _).1 (mod_lt _ pd.ne')
  refine ⟨e,⟨fun i _ => (bd i).2.trans (isPrincipal_add_omega0_opow _ (k _).2.1 lt),?_⟩,?_⟩
  · intro i j ij hj
    have eq := key i (ij.trans hj)
    have eq' := key j hj
    have m : idx i ≤ idx j := by
      apply Nat.cast_le (α := O.{w}) |>.mp
      rw [← eq,← eq']
      exact Ordinal.div_le_left ij.le d
    rcases m.eq_or_lt with same | less
    · have rem : i%d < j%d := by
        apply (add_lt_add_iff_left (d*(i/d))).mp
        rw [div_add_mod,eq,same,← eq',div_add_mod]
        exact ij
      unfold e
      rw [same]
      exact block_strict (k _).1 rem
    exact (bd i).2.trans_le ((sep _ _ less).trans (bd j).1)
  intro i hi
  let n := idx i + 1
  let z := d*(n : O.{w})
  have bound : z < ω^(a+1) := by
    rw [opow_add_one]
    exact mul_lt_mul_of_pos_left (natCast_lt_omega0 n) pd
  have jump : i+d = z := by
    calc
      i+d = d*(i/d)+i%d+d := by rw [div_add_mod]
      _ = z := by
        rw [add_assoc,add_omega0_opow (mod_lt i pd.ne'),key i hi]
        simp only [z,n,Nat.cast_succ,mul_add,mul_one]
        rfl
  have iz : i < z := jump ▸ lt_add_of_pos_right _ pd
  have next : z+1 < ω^(a+1) := isPrincipal_add_omega0_opow _ bound (ld.trans lt)
  have id0 : idx z = n := by
    apply Nat.cast_injective (R := O.{w})
    rw [← key _ bound]
    exact Ordinal.mul_div_cancel _ pd.ne'
  have id1 : idx (z+1) = n := by
    apply Nat.cast_injective (R := O.{w})
    rw [← key _ next,show z = _ from (rfl : z = d*(n:O.{w})),Ordinal.mul_add_div _ pd.ne',
      Ordinal.div_eq_zero_of_lt ld,add_zero]
  have ends : z+1 < i+(d+2) := by
    rw [← add_assoc,jump,← one_add_one_eq_two,← add_assoc]
    exact lt_add_of_pos_right _ zero_lt_one
  have step : z < z+1 := lt_add_of_pos_right _ zero_lt_one
  refine ⟨z,⟨iz.le,step.trans ends⟩,z+1,⟨iz.le.trans step.le,ends⟩,step,?_⟩
  have rm : (z+1)%d = 1 := by
    rw [show z = d*(n:O.{w}) from rfl,Ordinal.mul_add_mod_self,Ordinal.mod_eq_of_lt ld]
  have rm0 : z%d = 0 := Ordinal.mul_mod _ _
  change C (e z) (e (z+1))
  simpa only [e,id0,id1,rm,rm0,block,↓reduceIte,one_ne_zero,Ordinal.sub_self,add_zero] using (k n).2.2

theorem upper (ha : 0 < a) (r : Recurrent (ω^(a+1)) C) :
    ¬ PersistentWindow (ω^(a+1)) C (ω^a+2) := by
  obtain ⟨e,p,ob⟩ := embed ha r
  intro all
  obtain ⟨i,_,hi,no⟩ := all e p 0 (opow_pos _ omega0_pos)
  exact no (ob i (le_self_add.trans_lt hi))

end Breaks
end Particion592.Rangos
#print axioms Particion592.Rangos.Breaks.upper
