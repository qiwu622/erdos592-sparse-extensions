import SourceSimulation

/-! 同步检查一列状态表、首状态和来源模式。 -/
namespace Audit592.SourceLanguage

structure Packed where
  m : Nat
  a : Nat
  b : Nat
  c : Nat

def Packed.win (p : Packed) : Window :=
  ⟨fun q => decide ((q >>> 1) < (1 <<< p.m)), fun q x =>
    let n := if x = 1 then p.a else if x = 2 then p.b else p.c
    ((n >>> (32 * (q >>> 1))) &&& ((1 <<< 32)-1)) ^^^ (q &&& 1)⟩

def checkColumns (v : Window) (e : Bool) (r : Option Nat) :
    Bool → Option Nat → Nat → List (Bool × Nat) → List Nat → List Graph → Bool
  | b, l, g, [], [q], [d] => Column.verify ⟨b,e,l,r,g⟩ v q d
  | b, l, g, (c,h)::t, q::qs, d::ds =>
    Column.verify ⟨b,c,l,none,g⟩ v q d && checkColumns v e r (!c) none h t qs ds
  | _, _, _, _, _, _ => false

def Checked (v : Window) (z : Nat) (p : Pattern) (qs : List Nat) (ds : List Graph) :=
  v.sink && checkColumns v true (some z) false (some 1) p.gap p.marks qs ds

def Accepted (jump : Nat → Nat → Nat) : List Nat → List (List Nat) → Prop
  | [], [] => True
  | q::qs, u::us => Alphabet u ∧ runDFA jump q u = true ∧ Accepted jump qs us
  | _, _ => False

theorem columns_exact {v : Window} {jump : Nat → Nat → Nat} (hv : Faithful v jump)
    (hz : v.sink) {b e : Bool} {l r : Option Nat} {g : Nat} {t : List (Bool × Nat)}
    {qs : List Nat} {ds : List Graph} (ok : checkColumns v e r b l g t qs ds = true)
    {us : List (List Nat)} : Domains b e l r ⟨g,t⟩ us ↔ Accepted jump qs us := by
  induction t generalizing b l g qs ds us with
  | nil =>
    match qs, ds with
    | [q], [d] =>
      have h : Column.verify ⟨b,e,l,r,g⟩ v q d := ok
      constructor
      · intro hd
        cases hd with
        | last a => exact ⟨a.alphabet,(Column.verified hv hz h a.alphabet).mpr a,trivial⟩
      · intro ha
        cases us with
        | nil => contradiction
        | cons u us =>
          obtain ⟨hu, hw, tail⟩ := ha
          cases us with
          | nil => exact .last ((Column.verified hv hz h hu).mp hw)
          | cons _ _ => contradiction
    | [], _ | _::_::_, _ | [_], [] | [_], _::_::_ => contradiction
  | cons x t ih =>
    obtain ⟨c,h⟩ := x
    cases qs with
    | nil => contradiction
    | cons q qs =>
      cases ds with
      | nil => contradiction
      | cons d ds =>
        rw [checkColumns] at ok
        obtain ⟨a,m⟩ := Bool.and_eq_true_iff.mp ok
        constructor
        · intro hd
          cases hd with
          | cut w tail => exact ⟨w.alphabet,(Column.verified hv hz a w.alphabet).mpr w,(ih m).mp tail⟩
        · intro ha
          cases us with
          | nil => contradiction
          | cons u us =>
            obtain ⟨hu, hw, tail⟩ := ha
            exact .cut ((Column.verified hv hz a hu).mp hw) ((ih m).mpr tail)

theorem Checked.exact {v : Window} {jump : Nat → Nat → Nat} (hv : Faithful v jump)
    {z : Nat} {p : Pattern} {qs : List Nat} {ds : List Graph} (ok : Checked v z p qs ds = true)
    {us : List (List Nat)} : Domains false true (some 1) (some z) p us ↔ Accepted jump qs us := by
  obtain ⟨hz,h⟩ := Bool.and_eq_true_iff.mp ok
  exact columns_exact hv hz h

theorem Accepted.length {jump : Nat → Nat → Nat} {qs : List Nat} {us : List (List Nat)}
    (h : Accepted jump qs us) : qs.length = us.length := by
  induction qs generalizing us with
  | nil => cases us <;> first | rfl | contradiction
  | cons q qs ih =>
    cases us with
    | nil => contradiction
    | cons u us => exact congrArg Nat.succ (ih h.2.2)

def atWord (us : List (List Nat)) (i : Nat) := us[i]?.getD []

theorem Accepted.lookup {jump : Nat → Nat → Nat} {qs : List Nat} {us : List (List Nat)}
    (h : Accepted jump qs us) {i q : Nat} (hi : qs[i]? = some q) :
    Alphabet (atWord us i) ∧ runDFA jump q (atWord us i) = true := by
  induction qs generalizing us i with
  | nil => simp at hi
  | cons r rs ih =>
    cases us with
    | nil => contradiction
    | cons u us =>
      cases i with
      | zero =>
        simp at hi
        subst r
        exact ⟨h.1,h.2.1⟩
      | succ i => exact ih h.2.2 (i:=i) hi

theorem atWord_range (us : List (List Nat)) : (List.range us.length).map (atWord us) = us := by
  apply List.ext_getElem
  · simp
  intro i _ hi
  simp [atWord,hi]

#print axioms Checked.exact
end Audit592.SourceLanguage
