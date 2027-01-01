import LecturaCNF

/-! 用题面的无向边染色重新表述 Erdős #592。 -/

open Cardinal Ordinal
open scoped Cardinal Ordinal

namespace Independent592

universe u

/-- 每条无向边由按序排列的两个端点唯一指定。 -/
def Edge (α : Ordinal.{u}) := { p : α.ToType × α.ToType // p.1 < p.2 }

inductive Colour where
  | red
  | blue
  deriving DecidableEq

def Ramsey (α : Ordinal.{u}) : Prop :=
  ∀ c : Edge α → Colour,
    (∃ f : α.ToType → α.ToType, ∃ hf : StrictMono f,
      ∀ i j (hij : i < j), c ⟨(f i, f j), hf hij⟩ = .red) ∨
    (∃ i j k : α.ToType, ∃ hij : i < j, ∃ hjk : j < k,
      c ⟨(i, j), hij⟩ = .blue ∧
      c ⟨(i, k), hij.trans hjk⟩ = .blue ∧ c ⟨(j, k), hjk⟩ = .blue)

private def Colour.toBool : Colour → Bool
  | .red => false
  | .blue => true

private def Colour.ofBool : Bool → Colour
  | false => .red
  | true => .blue

private theorem Colour.red_iff (c : Colour) : c.toBool = false ↔ c = .red := by
  cases c <;> decide

private theorem Colour.blue_iff (c : Colour) : c.toBool = true ↔ c = .blue := by
  cases c <;> decide

private theorem Colour.fromRed {b : Bool} (h : Colour.ofBool b = .red) : b = false := by
  cases b <;> first | rfl | contradiction

private theorem Colour.fromBlue {b : Bool} (h : Colour.ofBool b = .blue) : b = true := by
  cases b <;> first | rfl | contradiction

def BoolRamsey (α : Ordinal.{u}) : Prop :=
  ∀ c : α.ToType → α.ToType → Bool,
    (∃ f : α.ToType → α.ToType, StrictMono f ∧ ∀ i j, i < j → c (f i) (f j) = false) ∨
    ∃ i j k, i < j ∧ j < k ∧ c i j = true ∧ c i k = true ∧ c j k = true

theorem edge_form_iff_bool (α : Ordinal.{u}) : Ramsey α ↔ BoolRamsey α := by
  classical
  constructor
  · intro h c
    let d : Edge α → Colour := fun e => Colour.ofBool (c e.val.1 e.val.2)
    rcases h d with ⟨f, hf, hr⟩ | ⟨i, j, k, hij, hjk, a, b, dblue⟩
    · exact .inl ⟨f, hf, fun i j hij => Colour.fromRed (hr i j hij)⟩
    · exact .inr ⟨i, j, k, hij, hjk, Colour.fromBlue a, Colour.fromBlue b, Colour.fromBlue dblue⟩
  · intro h c
    let d : α.ToType → α.ToType → Bool := fun i j =>
      if hij : i < j then (c ⟨(i, j), hij⟩).toBool else false
    have eval (i j : α.ToType) (hij : i < j) :
        d i j = (c ⟨(i, j), hij⟩).toBool := by simp only [d, dite_eq_left hij]
    rcases h d with ⟨f, hf, hr⟩ | ⟨i, j, k, hij, hjk, a, b, dblue⟩
    · exact .inl ⟨f, hf, fun i j hij =>
        (Colour.red_iff _).mp ((eval (f i) (f j) (hf hij)).symm.trans (hr i j hij))⟩
    · exact .inr ⟨i, j, k, hij, hjk,
        (Colour.blue_iff _).mp ((eval i j hij).symm.trans a),
        (Colour.blue_iff _).mp ((eval i k (hij.trans hjk)).symm.trans b),
        (Colour.blue_iff _).mp ((eval j k hjk).symm.trans dblue)⟩

/-- Mathlib 的 Cantor 正规形用自然数系数压缩，这里按系数展开。 -/
noncomputable def expandedCNF (γ : Ordinal.{u}) : List Ordinal.{u} :=
  (Ordinal.CNF ω γ).flatMap (fun p =>
    List.replicate (Erdos592.Canon.coef p.2) (ω ^ p.1))

noncomputable def Classified (β : Ordinal.{u}) : Prop :=
  β = 0 ∨ β = 2 ∨ ∃ γ : Ordinal.{u}, β = ω ^ γ ∧
    ((expandedCNF γ).length ≤ 2 ∨
     ((expandedCNF γ).length = 3 ∧ ∀ s ∈ expandedCNF γ, s = 1 ∨ ω ^ s = s))

theorem expandedCNF_eq (γ : Ordinal.{u}) : expandedCNF γ = Erdos592.Canon.sumandos γ := by
  simp only [expandedCNF, Erdos592.Canon.sumandos, Erdos592.Canon.exponentes,
    List.map_flatMap, List.map_replicate]


theorem cantor_form_iff (β : Ordinal.{u}) : Erdos592.Canon.criterio β ↔ Classified β := by
  unfold Erdos592.Canon.criterio Classified
  simp only [expandedCNF_eq, Erdos592.Canon.admite]
  apply or_congr_right
  apply or_congr_right
  constructor
  · rintro ⟨e, he⟩
    exact ⟨_, e, he⟩
  · rintro ⟨γ, rfl, he⟩
    rw [log_opow one_lt_omega0]
    exact ⟨rfl, he⟩

end Independent592

#print axioms Independent592.edge_form_iff_bool
#print axioms Independent592.cantor_form_iff
