import PackBudget
import BudgetEdges

/-!
长度 n 的元组与 (ω^n).ToType 的显式序同构。用真正的序数初段表示顶点。
归纳步骤同时覆盖 n=0 与 n=1。
-/
noncomputable section
open Set Ordinal Independent592 Particion592.Rangos Particion592.Rangos.Anclaje
open Particion592.Modelos.Cube PackTriangle PackFinite
open scoped Ordinal
namespace Independent592.FinitePower
universe u
variable {n : ℕ}

abbrev heightN (n : ℕ) : Ordinal.{u} := ω^(n:Ordinal.{u})
theorem height_succ (n : ℕ) : heightN.{u} (n+1) = heightN.{u} n * ω := by
  unfold heightN
  rw [Nat.cast_succ,opow_add,opow_one]

def val : {m : ℕ} → Path m → Ordinal.{u}
  | 0,_ => 0
  | m+1,x => heightN m * (x 0 : Ordinal.{u}) + val (tl x)
theorem val_push (i : ℕ) (x : Path n) :
    val.{u} (push i x) = heightN n * (i:Ordinal.{u}) + val x := by rw [val]; rfl

theorem val_lt (x : Path n) : val.{u} x < heightN n := by
  induction n with
  | zero => simpa only [val,heightN,Nat.cast_zero,opow_zero] using
      (zero_lt_one : (0:Ordinal.{u}) < 1)
  | succ n ih =>
    rw [val,height_succ]
    exact block_lt _ (ih _)

theorem val_strict {x y : Path n} (h : PackFinite.Lex x y) : val.{u} x < val y := by
  induction n with
  | zero => rw [PackFinite.Lex] at h; exact h.elim
  | succ n ih =>
    rw [PackFinite.Lex] at h
    rw [val,val]
    rcases h with l|⟨e,w⟩
    · exact next_block l (val_lt _)
    rw [e]
    exact (add_lt_add_iff_left _).mpr (ih w)

theorem val_onto {t : Ordinal.{u}} (h : t < heightN n) : ∃ x : Path n, val x = t := by
  induction n generalizing t with
  | zero =>
    rw [heightN,Nat.cast_zero,opow_zero,Order.lt_one_iff] at h
    exact ⟨fun _ => 0,by rw [val,h]⟩
  | succ n ih =>
    rw [height_succ] at h
    have p : 0 < heightN.{u} n := opow_pos _ omega0_pos
    have q := (lt_mul_iff_div_lt p.ne').mp h
    obtain ⟨x,hx⟩ := ih (mod_lt t p.ne')
    refine ⟨push (natural (t/heightN n)) x,?_⟩
    rw [val_push,hx,← natural_eq q,div_add_mod]

def atPath (x : Path n) : (heightN.{u} n).ToType := point _ (val_lt x)

theorem at_lt {x y : Path n} : atPath.{u} x < atPath y ↔ PackFinite.Lex x y := by
  rw [← (idx_strict (heightN n)).lt_iff_lt]
  unfold atPath
  rw [point_idx,point_idx]
  refine ⟨?_,val_strict⟩
  intro h
  rcases lex_total x y with l|rfl|l
  · exact l
  · exact (lt_irrefl _ h).elim
  exact (h.asymm (val_strict l)).elim

theorem at_bijective : Function.Bijective (atPath.{u} (n:=n)) := by
  constructor
  · intro x y e
    rcases lex_total x y with h|h|h
    · exact ((at_lt.mpr h).ne e).elim
    · exact h
    exact ((at_lt.mpr h).ne e.symm).elim
  intro i
  obtain ⟨x,hx⟩ := val_onto (n:=n) (idx_mem i)
  exact ⟨x,(idx_strict _).injective ((point_idx _ (val_lt x)).trans hx)⟩

def coords (n : ℕ) : Path n ≃ (heightN.{u} n).ToType :=
  Equiv.ofBijective atPath at_bijective

theorem coords_idx (x : Path n) : idxOf (coords.{u} n x) = val x := point_idx _ (val_lt x)
theorem coords_lt {x y : Path n} : coords.{u} n x < coords n y ↔ PackFinite.Lex x y := at_lt
theorem back_lt {i j : (heightN.{u} n).ToType} :
    PackFinite.Lex ((coords n).symm i) ((coords n).symm j) ↔ i < j := by
  rw [← coords_lt.{u},Equiv.apply_symm_apply,Equiv.apply_symm_apply]

/-- 行由端点 t+ω 表示，无需给元组补一个假的末坐标。 -/
theorem same_row {x y : Path n} (r : Row x y) : val.{u} x + ω = val y + ω := by
  induction n with
  | zero => rw [empty_eq x y]
  | succ n ih =>
    cases n with
    | zero =>
      simp only [val,heightN,Nat.cast_zero,opow_zero,one_mul,add_zero]
      have f (i : ℕ) : (i:Ordinal.{u}) + ω = ω := by
        simpa only [opow_one] using (add_omega0_opow (show (i:Ordinal.{u}) < ω^ (1:Ordinal.{u}) by rw [opow_one]; exact natCast_lt_omega0 i))
      rw [f,f]
    | succ n =>
      have e : x 0 = y 0 := r 0 (Nat.succ_lt_succ (Nat.zero_lt_succ n))
      have t : Row (tl x) (tl y) := fun i hi => r i.succ (Nat.succ_lt_succ hi)
      change heightN (n+1) * (x 0 : Ordinal.{u}) + val (tl x) + ω =
        heightN (n+1) * (y 0 : Ordinal.{u}) + val (tl y) + ω
      rw [e,add_assoc (_ * _) _ ω,add_assoc (_ * _) _ ω,ih t]

end Independent592.FinitePower
#print axioms Independent592.FinitePower.at_bijective
#print axioms Independent592.FinitePower.coords_lt
#print axioms Independent592.FinitePower.same_row
