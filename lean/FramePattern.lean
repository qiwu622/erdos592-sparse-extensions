import FrameGap

/-! 形如 G₀* c₁ G₁* … cₘ Gₘ* 的模板。
每个 G 为独立上界给出的矩形或空集，每个 c 为必须出现的字对。
Seal 只核验模板中出现的单个字对，不再量化任意长区间。 -/
namespace Audit592.Coord.Frame
open Mix Tensor Corner
variable {s t : Pairs} {c i : Letter} {u v q : Trio}

inductive Shape where
  | last (gap : Letter)
  | next (gap mark : Letter) (tail : Shape)
  deriving DecidableEq, Repr

def Shape.size : Shape → Nat
  | .last _ => 0
  | .next _ _ r => r.size+1

def Shape.valid : Shape → Prop
  | .last g => capOK g
  | .next g m r => capOK g ∧ good m ∧ r.valid

inductive Has : Shape → Pairs → Prop where
  | last {g s} : Inside g s → Has (.last g) s
  | next {g i s r t} : Inside g s → Has r t → Has (.next g i r) (s++i::t)

inductive Seal : Trio → Shape → Trio → Prop where
  | last {g v} : permits v g → Seal v (.last g) v
  | next {v g i u r q} : permits v g → good i → step3 v (symbols i) u →
      total u < total v → Seal u r q → Seal v (.next g i r) q

variable {r : Shape}

theorem Seal.valid (e : Seal v r q) : r.valid := by
  induction e with
  | last p => exact p.1
  | next p g _ _ _ ih => exact ⟨p.1,g,ih⟩

theorem Seal.size (e : Seal v r q) : r.size + total q ≤ total v := by
  induction e with
  | last => simp [Shape.size]
  | next _ _ _ _ _ ih => rw [Shape.size]; omega

theorem Seal.expand (e : Seal v r q) (h : Has r s) : step3 v (flat s) q := by
  induction e generalizing s with
  | last p =>
    cases h with
    | last y => exact open_gap p y
  | next p _ l _ _ ih =>
    cases h with
    | next a b =>
      rw [flat_app,flat_head]
      exact compose (open_gap p a) (compose l (ih b))

theorem extract (a : Bounds s) (h : step3 v (flat s) q) : ∃ r, Seal v r q ∧ Has r s := by
  suffices ∀ n, total v ≤ n → ∃ r, Seal v r q ∧ Has r s from this _ (Nat.le_refl _)
  intro n
  induction n generalizing s v with
  | zero =>
    intro l
    obtain ⟨g,t,rfl,i,m⟩ := first_exit h
    obtain ⟨c,u,e⟩ := pack (sub a).1 i
    rcases m with ⟨rfl,rfl⟩|⟨_,_,_,_,_,_,_⟩
    · rw [List.append_nil]; exact ⟨_,.last u,.last e⟩
    omega
  | succ n ih =>
    intro l
    obtain ⟨g,t,rfl,i,m⟩ := first_exit h
    obtain ⟨c,u,e⟩ := pack (sub a).1 i
    rcases m with ⟨rfl,rfl⟩|⟨x,y,z,rfl,k,f,p⟩
    · rw [List.append_nil]; exact ⟨_,.last u,.last e⟩
    obtain ⟨b,d⟩ := List.forall_mem_cons.mp (sub a).2
    obtain ⟨r,o,w⟩ := ih d p (by omega)
    exact ⟨_,.next u b k f o,.next e w⟩

end Audit592.Coord.Frame
#print axioms Audit592.Coord.Frame.Seal.expand
#print axioms Audit592.Coord.Frame.extract
