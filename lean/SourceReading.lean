import SourceCoverage

/-! 在原始三字母表上逐字读取因子。前一字母为 0 表示尚未开始。 -/
namespace Audit592.SourceLanguage

structure Column where
  start : Bool
  stop : Bool
  left : Option Nat
  right : Option Nat
  gap : Nat
  deriving Repr

def Column.holds (c : Column) (w : List Nat) : Prop :=
  Factor c.start c.stop c.left c.right c.gap w

def NoPair (w : List Nat) : Prop := ∀ a d : List Nat, w ≠ a ++ 3 :: 3 :: d

theorem noPair_cons {x : Nat} {w : List Nat} :
    NoPair (x::w) ↔ (x = 3 → w.head? ≠ some 3) ∧ NoPair w := by
  constructor
  · intro h
    refine ⟨?_, fun a d e => h (x::a) d (by simp [e])⟩
    intro hx hw
    obtain ⟨d, hd⟩ := List.head?_eq_some_iff.mp hw
    exact h [] d (by simp [hd,hx])
  · rintro ⟨h,hw⟩ (_|⟨y,a⟩) d e
    · simp only [List.nil_append,List.cons.injEq] at e
      exact h e.1 (by rw [e.2]; rfl)
    · exact hw a d (List.cons.inj e).2

theorem gap_read {b : Bool} {x g : Nat} {w : List Nat} :
    Gap b g (x :: w) ↔ (x = 3 → allowed g b = true) ∧ Gap (!b) g w := by
  by_cases hx : x = 3 <;> simp [Gap,sources,hx]

def finalLetter (prev : Nat) (w : List Nat) := w.getLast?.getD prev

theorem final_cons (prev x : Nat) (w : List Nat) :
    finalLetter prev (x::w) = finalLetter x w := by
  cases w <;> rfl

def matchEnd (a : Option Nat) (x : Nat) : Bool := a.isNone || a == some x

theorem match_iff {a : Option Nat} {x : Nat} : matchEnd a x = true ↔ Endpoint a (some x) := by
  cases a <;> simp [matchEnd, Endpoint] <;> exact eq_comm

def startOK (left : Option Nat) (prev x : Nat) : Bool :=
  prev != 0 || matchEnd left x

def safe (prev x : Nat) : Bool := x != 3 || (prev != 0 && prev != 3)

theorem safe_iff {prev x : Nat} :
    safe prev x = true ↔ (prev = 0 ∨ prev = 3 → x ≠ 3) := by
  simp only [safe,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne]
  omega

def Column.take (c : Column) (b : Bool) (prev x : Nat) : Bool :=
  safe prev x && startOK c.left prev x && (x != 3 || allowed c.gap b)

def Column.endOK (c : Column) (b : Bool) (prev : Nat) : Bool :=
  prev != 0 && prev != 3 && b == c.stop && matchEnd c.right prev

def Column.read (c : Column) : Bool → Nat → List Nat → Bool
  | b, prev, [] => c.endOK b prev
  | b, prev, x::w => c.take b prev x && c.read (!b) x w

theorem Column.read_iff (c : Column) (b : Bool) (prev : Nat) (w : List Nat) (ha : Alphabet w) :
    c.read b prev w = true ↔
      (prev = 0 ∨ prev = 3 → w.head? ≠ some 3) ∧ NoPair w ∧
      (prev = 0 → w ≠ [] → Endpoint c.left w.head?) ∧ Gap b c.gap w ∧
      finalLetter prev w ≠ 0 ∧ finalLetter prev w ≠ 3 ∧ after b w = c.stop ∧
      Endpoint c.right (some (finalLetter prev w)) := by
  induction w generalizing b prev with
  | nil => simp [read,endOK,NoPair,Gap,sources,after_nil,finalLetter,match_iff,and_assoc]
  | cons x w ih =>
    obtain ⟨hx,hw⟩ := List.forall_mem_cons.mp ha
    have hn : x ≠ 0 := by omega
    rw [read,Bool.and_eq_true_iff,ih _ _ hw,noPair_cons,gap_read,after_cons,final_cons]
    simp only [take, startOK, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, safe_iff, match_iff,
      List.head?_cons, ne_eq, Option.some.injEq, hn, false_or, List.cons_ne_nil, not_false_eq_true,
      false_implies, true_implies, true_and]
    grind

theorem Column.exact (c : Column) {w : List Nat} (ha : Alphabet w) :
    c.read c.start 0 w = true ↔ c.holds w := by
  rw [read_iff _ _ _ _ ha]
  cases w with
  | nil =>
    constructor
    · intro h
      exact False.elim (h.2.2.2.2.1 rfl)
    · intro h
      exact False.elim (h.clean.1 rfl)
  | cons x w =>
    cases hl : (x::w).getLast? with
    | none => simp at hl
    | some z =>
      obtain ⟨t,ht⟩ := List.getLast?_eq_some_iff.mp hl
      have hz : z ≠ 0 := by
        have h := ha z (by rw [ht]; simp)
        omega
      simp only [finalLetter,hl,Option.getD_some]
      constructor
      · rintro ⟨a,d,l,g,_,n,p,r⟩
        exact ⟨⟨by simp, a (.inl trivial), by rw [hl]; simpa using n, d⟩,
          ha,p,g,l trivial (by simp),by rw [hl]; exact r⟩
      · intro h
        exact ⟨fun _ => h.clean.2.1, h.clean.2.2.2, fun _ _ => h.first, h.gap, hz,
          by simpa [hl] using h.clean.2.2.1, h.parity, by simpa only [hl] using h.last⟩

end Audit592.SourceLanguage
