import OrdinalProduct
import OrdinalMargin

/-! 分叉和多块共用一次良基归纳。Esquema 的字段沿用固定稿本
Propagacion 的接口，秩估计由 OrdinalProduct 提供，不导入原来的两个传播模块。 -/
noncomputable section
open Set Ordinal Independent592.Margin
open scoped Ordinal
namespace Particion592.Rangos
universe w
universe u
abbrev O := Ordinal.{w}

def Limite (a : O.{w}) := a ≠ 0 ∧ ¬ ∃ b, a = b+1

variable {X : Type u}
variable {r : X → X → Prop} {C : O.{w} → Set X} {cab : X → ℕ}
variable {p : O.{w} → ℕ → Set X → Prop} {κ δ R N A θ : O.{w}} {K k : ℕ} {S : Set X}

structure Esquema (r : X → X → Prop) (C : O.{w} → Set X) (cab : X → ℕ)
    (p : O.{w} → ℕ → Set X → Prop) (κ : O.{w}) (K : ℕ) (L : ℕ := 0) : Prop where
  asim : ∀ {x y}, r x y → r y x → False
  orden : ∀ δ ≤ κ, ∀ x ∈ C δ, ∀ y ∈ C δ, r x y → cab x ≤ cab y
  libre : ∀ δ ≤ κ, ∀ x, p δ 0 {x}
  sucesor : ∀ δ, δ+1 ≤ κ → ∀ k, L ≤ k → k ≤ K → ∀ S ⊆ C (δ+1), ¬ p (δ+1) (k+1) S →
    ∀ m, ∃ f : X → List X,
      (∀ x ∈ Fibra cab S m, ∀ y ∈ Fibra cab S m, r x y → List.Lex r (f x) (f y)) ∧
      Uniforme (f '' Fibra cab S m) (C δ) m ∧
      ¬ Grupos (p δ) (k+1) (f '' Fibra cab S m)
  limite : ∀ δ ≤ κ, Limite δ → ∀ k, L ≤ k → k ≤ K → ∀ S ⊆ C δ, ¬ p δ (k+1) S →
    ∀ m, ∃ d < δ, ∃ f : X → X,
      (∀ x ∈ Fibra cab S m, ∀ y ∈ Fibra cab S m, r x y → r (f x) (f y)) ∧
      f '' Fibra cab S m ⊆ C d ∧ ¬ p d (k+1) (f '' Fibra cab S m)

variable {L : ℕ}

/-- q 描述可变的秩上界。低于 L 的请求可直接供给，免去递归。
后继步中，每个标签可自行选择大块尺度 N 与尾段 R。 -/
structure Envelope (q : O.{w} → ℕ → O.{w}) (κ : O.{w}) (L K : ℕ) : Prop where
  grows : ∀ d ≤ κ, Limite d → ∀ i < d, ∀ k, L ≤ k → k ≤ K → q i k < q d k
  step : ∀ i, i+1 ≤ κ → ∀ k, L ≤ k → k ≤ K →
    ∃ N R : O.{w}, 0 < R ∧ (∀ n : ℕ, R*n+N=N) ∧
      (∀ j ≤ k, (if L ≤ j then q i j+1 else q i j) ≤ N*j+R) ∧
      (∀ m : ℕ, N*k+R*((m+1 : ℕ) : O.{w}) ≤ q (i+1) k)

theorem propagate (e : Esquema r C cab p κ K L) {q : O.{w} → ℕ → O.{w}}
    (a : Envelope q κ L K)
    (small : ∀ i < κ, ∀ j < L, ∀ T ⊆ C i, ¬ p i (j+1) T → ¬ Alta r (q i j) T)
    (base : ∀ k, L ≤ k → k ≤ K → ∀ T ⊆ C 0, ¬ p 0 (k+1) T → ¬ Alta r (q 0 k+1) T)
    (hd : δ ≤ κ) (lo : L ≤ k) (hi : k ≤ K)
    (inc : S ⊆ C δ) (bad : ¬ p δ (k+1) S) : ¬ Alta r (q δ k+1) S := by
  induction δ using WellFoundedLT.induction generalizing k S with
  | ind d ih =>
    by_cases z : d = 0
    · subst d
      exact base k lo hi S inc bad
    intro h
    obtain ⟨m,t⟩ := h.suma_numerable cab (fun x hx y hy => e.orden d hd x (inc hx) y (inc hy))
    by_cases s : ∃ i, d = i+1
    · obtain ⟨i,rfl⟩ := s
      have lt : i < i+1 := lt_add_of_pos_right i zero_lt_one
      obtain ⟨N,R,pos,absorbN,prev,next⟩ := a.step i hd k lo hi
      obtain ⟨f,mono,uniform,fail⟩ := e.sucesor i hd k lo hi S inc bad m
      obtain ⟨x,_⟩ := t.hay
      refine cota_producto x e.asim (p i) (e.libre i (lt.le.trans hd)) pos absorbN ?_ uniform fail
        ((t.imagen f mono).bajar (next m))
      intro j hj T sub no high
      have back := prev j hj
      split at back
      · rename_i ok
        exact ih i lt (lt.le.trans hd) ok (hj.trans hi) sub no (high.bajar back)
      · rename_i low
        exact small i (lt.trans_le hd) j (Nat.lt_of_not_ge low) T sub no (high.bajar back)
    · obtain ⟨i,lt,f,mono,sub,no⟩ := e.limite d hd ⟨z,s⟩ k lo hi S inc bad m
      apply ih i lt (lt.le.trans hd) lo hi sub no
      apply (t.imagen f mono).bajar
      rw [← Order.succ_eq_add_one]
      exact Order.succ_le_of_lt (a.grows d hd ⟨z,s⟩ i lt k lo hi)

end Particion592.Rangos
#print axioms Particion592.Rangos.propagate
