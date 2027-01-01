import OrdinalTransfer
import OrdinalScale

/-! 统一归纳的两个实例。Tope、Perdida、niveles 保留固定稿本 Iteracion 的定义。 -/
noncomputable section
open Set Ordinal Independent592.Margin
open scoped Ordinal
namespace Particion592.Rangos
universe w u
variable {X : Type u}
variable {r : X → X → Prop} {C : O.{w} → Set X} {cab : X → ℕ}
variable {p : O.{w} → ℕ → Set X → Prop} {κ δ R A θ ξ : O.{w}} {K k : ℕ} {S : Set X}

def Tope (r : X → X → Prop) (θ : O.{w}) (U : Set X) : Prop := ¬ Alta r (ω^θ+1) U

def Perdida (r : X → X → Prop) (θ : O.{w}) (U : Set X) (P : Set X → Prop) : Prop :=
  ∃ R : O.{w}, 0 < R ∧ R < ω^θ ∧ ∀ T ⊆ U, ¬ P T → ¬ Alta r R T

theorem tope_de_numeracion (f : X → O.{w}) (g : Creciente r S f)
    (h : ∀ x ∈ S, f x < ω^(ω^θ)) : Tope r θ S := by
  intro t
  have a := (opow_le_opow_iff_right one_lt_omega0).mp (t.cota f _ h g)
  exact (lt_add_of_pos_right _ zero_lt_one).not_ge a

theorem Perdida.realiza {P : Set X → Prop} {U : Set X} (q : Perdida r θ U P)
    (incl : S ⊆ U) (e : Copia r S (ω^(ω^θ))) : P S := by
  obtain ⟨R,_,small,fail⟩ := q
  exact Classical.byContradiction fun no => fail S incl no (e.alta.bajar small.le)

def blocks (θ R i : O.{w}) (k : ℕ) := ω^θ*k + R*ω^i

theorem blockEnvelope (hθ : 0 < θ) (hr : 0 < R) (cap : R*ω^κ ≤ ω^θ) :
    Envelope (blocks θ R) κ 0 K where
  grows _ _ _ _ lt _ _ _ := (add_lt_add_iff_left _).mpr
    (mul_lt_mul_of_pos_left ((opow_lt_opow_iff_right one_lt_omega0).mpr lt) hr)
  step i hi k _ _ := by
    have pos := mul_pos hr (opow_pos i omega0_pos)
    have lt := (lt_add_of_pos_right i zero_lt_one).trans_le hi
    have under := (mul_lt_mul_of_pos_left
      ((opow_lt_opow_iff_right one_lt_omega0).mpr lt) hr).trans_le cap
    refine ⟨ω^θ,R*ω^i+1,pos.trans_le le_self_add,?_,?_,?_⟩
    · intro n
      exact add_omega0_opow (Independent592.Margin.finite
        (isPrincipal_add_omega0_opow θ under (unit_lt hθ)) n)
    · intro j _
      simp [blocks,add_assoc]
    · intro m
      unfold blocks
      rw [opow_add_one, ← mul_assoc R, ← absorb pos]
      exact add_le_add_right (mul_le_mul_right (natCast_lt_omega0 _).le _) _

theorem blockBound (e : Esquema r C cab p κ K) (hθ : 0 < θ) (hr : 0 < R)
    (cap : R*ω^κ ≤ ω^θ) (base : Tope r θ (C 0))
    (start : ∀ T ⊆ C 0, ¬ p 0 1 T → ¬ Alta r R T)
    (hd : δ ≤ κ) (hk : k ≤ K) (inc : S ⊆ C δ) (no : ¬ p δ (k+1) S) :
    ¬ Alta r (blocks θ R δ k + 1) S := by
  refine propagate e (blockEnvelope hθ hr cap) (fun _ _ _ h => (Nat.not_lt_zero _ h).elim)
    ?_ hd (Nat.zero_le _) hk inc no
  intro j _ _ T sub fail high
  cases j with
  | zero =>
    apply start T sub fail
    exact high.bajar (by simp [blocks])
  | succ j =>
    apply base
    apply Alta.subir _ sub
    apply high.bajar
    apply add_le_add_left
    unfold blocks
    rw [Nat.cast_succ, mul_add, mul_one]
    exact le_add_self.trans le_self_add

theorem transferencia (e : Esquema r C cab p κ K) (hθ : 0 < θ)
    (hk : 0 < κ) (ancho : ∀ b, b < θ → b + κ ≤ θ)
    (base : Tope r θ (C 0)) (inicio : Perdida r θ (C 0) (p 0 1)) (l : k ≤ K) :
    Perdida r (θ+κ) (C κ) (p κ (k+1)) := by
  obtain ⟨R,hr,below,init⟩ := inicio
  have cap := (width θ κ).mp ancho R below
  refine ⟨blocks θ R κ k+1,zero_lt_one.trans_le le_add_self,?_,
    fun _ => blockBound e hθ hr cap base init le_rfl l⟩
  have lt := (opow_lt_opow_iff_right one_lt_omega0).mpr (lt_add_of_pos_right θ hk)
  exact isPrincipal_add_omega0_opow _ (isPrincipal_add_omega0_opow _
    (Independent592.Margin.finite lt k) (cap.trans_lt lt)) (unit_lt (hθ.trans_le le_self_add))

theorem un_grupo (e : Esquema r C cab p κ K) (hθ : 0 < θ)
    (_hk : 0 < κ) (ancho : ∀ b, b < θ → b + κ ≤ θ)
    (base : Tope r θ (C 0)) (inicio : Perdida r θ (C 0) (p 0 1)) (hd : δ ≤ κ)
    (d : S ⊆ C δ) (no : ¬ p δ 1 S) : Tope r θ S := by
  obtain ⟨R,hr,below,init⟩ := inicio
  have cap := (width θ κ).mp ancho R below
  intro h
  apply blockBound e hθ hr cap base init hd (Nat.zero_le K) d no
  apply h.bajar
  simp only [blocks,Nat.cast_zero,mul_zero,zero_add]
  exact add_le_add_left ((mul_le_mul_right (opow_le_opow_right omega0_pos hd) R).trans cap) _

def fork (A d : O.{w}) (k : ℕ) := if k = 0 then A else A*ω*(1+d)

theorem forkEnvelope (ha : 0 < A) : Envelope (fork A) κ 1 1 where
  grows d _ _ i lt k lo hi := by
    have eq : k = 1 := Nat.le_antisymm hi lo
    simp only [fork,eq,one_ne_zero,↓reduceIte]
    exact mul_lt_mul_of_pos_left ((add_lt_add_iff_left _).mpr lt) (mul_pos ha omega0_pos)
  step i _ k lo hi := by
    have eq : k = 1 := Nat.le_antisymm hi lo
    subst k
    refine ⟨A*ω*(1+i),A,ha,?_,?_,?_⟩
    · intro n
      rw [mul_add (A*ω), mul_one, ← add_assoc, ← mul_add, natCast_add_omega0]
    · intro j hj
      rcases Nat.eq_zero_or_pos j with z | pos
      · simp [fork,z]
      · have eq : j = 1 := Nat.le_antisymm hj pos
        simp only [eq, fork, one_ne_zero, ↓reduceIte, le_refl,Nat.cast_one,mul_one]
        exact add_le_add_right (Order.one_le_iff_ne_zero.mpr ha.ne') _
    · intro m
      simp only [fork,one_ne_zero,↓reduceIte,Nat.cast_one,mul_one,← add_assoc]
      rw [mul_add (A*ω) (1+i) 1, mul_one]
      exact add_le_add_right (mul_le_mul_right (natCast_lt_omega0 _).le _) _

theorem forkBound (e : Esquema r C cab p κ 1 1) (ha : 0 < A)
    (weak : ∀ d < κ, ∀ T ⊆ C d, ¬ p d 1 T → ¬ Alta r A T)
    (base : ¬ Alta r (A*ω+1) (C 0)) (hd : δ ≤ κ)
    (d : S ⊆ C δ) (fail : ¬ p δ 2 S) : ¬ Alta r (A*ω*(1+δ)+1) S := by
  refine propagate e (forkEnvelope ha) ?_ ?_ hd (k:=1) le_rfl le_rfl d fail
  · intro i lt j low
    have z : j = 0 := by omega
    subst j
    exact weak i lt
  · intro j lo hi T sub _ t
    have eq : j = 1 := Nat.le_antisymm hi lo
    apply base
    exact (by simpa [fork,eq] using t : Alta r (A*ω+1) T).subir sub

def niveles (b : ℕ → O.{w} → Set X → Prop) (j : ℕ) (δ : O.{w}) : ℕ → Set X → Prop
  | 0 => fun T => T.Nonempty
  | 1 => b j δ
  | 2 => b (j+1) δ
  | _ => fun _ => False

end Particion592.Rangos
#print axioms Particion592.Rangos.blockBound
#print axioms Particion592.Rangos.transferencia
#print axioms Particion592.Rangos.un_grupo
#print axioms Particion592.Rangos.forkBound
