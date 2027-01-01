import Std

/-! 产品头的二元来源语言。false 表示奇位置的 3，true 表示偶位置的 3。 -/
namespace Audit592.SourceLanguage

structure Pattern where
  gap : Nat
  marks : List (Bool × Nat)
  deriving DecidableEq, Repr

def allowed (p : Nat) : Bool → Bool
  | false => p.testBit 0
  | true => p.testBit 1

/-- 每个来源可留在许可的间隙，或用掉下一个指定标记。 -/
inductive Fits : Pattern → List Bool → Prop where
  | empty (p) : Fits ⟨p, []⟩ []
  | gap {p b w} : allowed p.gap b = true → Fits p w → Fits p (b :: w)
  | mark (p) {b q t w} : Fits ⟨q, t⟩ w → Fits ⟨p, (b,q) :: t⟩ (b :: w)

def derive (b : Bool) (p : Pattern) : List Pattern :=
  (if allowed p.gap b then [p] else []) ++
  match p.marks with
  | [] => []
  | (a,g)::t => if a == b then [⟨g,t⟩] else []

theorem fits_nil : Fits p [] ↔ p.marks = [] := by
  constructor
  · intro h
    cases h
    rfl
  · cases p with
    | mk g m =>
      intro h
      change m = [] at h
      subst m
      exact .empty _

theorem fits_cons : Fits p (b::w) ↔ ∃ q ∈ derive b p, Fits q w := by
  constructor
  · intro h
    cases h with
    | gap h a => exact ⟨_, by simp [derive,h], a⟩
    | mark g a =>
      refine ⟨_, ?_, a⟩
      simp [derive]
  · rintro ⟨q, h, fq⟩
    cases p with
    | mk g m =>
      simp only [derive,List.mem_append] at h
      rcases h with h|h
      · by_cases ok : allowed g b = true
        · simp [ok] at h
          subst q
          exact .gap ok fq
        · simp [ok] at h
      · cases m with
        | nil => simp at h
        | cons ar t =>
          obtain ⟨a,r⟩ := ar
          by_cases ok : a = b
          · subst a
            simp at h
            subst q
            exact .mark _ fq
          · simp [ok] at h

def init (ps : List Pattern) (qs : List Pattern) : Bool := qs.all (ps.contains ·)

def nullable (ps : List Pattern) : Bool := ps.any (·.marks.isEmpty)

def advances (ps qs : List Pattern) (b : Bool) : Bool :=
  qs.all fun q => ps.any fun p => (derive b p).contains q

structure Row where
  patterns : List Pattern
  off : Nat
  on : Nat
  deriving Repr

def rowOK (rows : Array Row) (s : Row) : Bool :=
  nullable s.patterns &&
  match rows[s.off]?, rows[s.on]? with
  | some a, some b => advances s.patterns a.patterns false && advances s.patterns b.patterns true
  | _, _ => false

def valid (ps : List Pattern) (rows : Array Row) : Bool :=
  (rows[0]?.any fun s => init ps s.patterns) && rows.toList.all (rowOK rows)

theorem row_sound {rows : Array Row} (ok : rows.toList.all (rowOK rows) = true) (w : List Bool) :
    ∀ s ∈ rows, ∃ p ∈ s.patterns, Fits p w := by
  induction w with
  | nil =>
    intro s hs
    have h := List.all_eq_true.mp ok s (by simpa using hs)
    unfold rowOK at h
    obtain ⟨a,_⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨p,hp,n⟩ := List.any_eq_true.mp a
    exact ⟨p,hp,fits_nil.mpr (List.isEmpty_iff.mp n)⟩
  | cons b w ih =>
    intro s hs
    have h := List.all_eq_true.mp ok s (by simpa using hs)
    unfold rowOK at h
    have h := (Bool.and_eq_true_iff.mp h).2
    cases ha : rows[s.off]? with
    | none => simp [ha] at h
    | some a =>
      cases hb : rows[s.on]? with
      | none => simp [ha,hb] at h
      | some c =>
        have h' := Bool.and_eq_true_iff.mp (show (advances s.patterns a.patterns false &&
            advances s.patterns c.patterns true) = true from by simpa only [ha,hb] using h)
        have step {j : Nat} {t : Row} (ht : rows[j]? = some t)
            (hv : advances s.patterns t.patterns b = true) : ∃ p ∈ s.patterns, Fits p (b::w) := by
          obtain ⟨q,hq,fq⟩ := ih t (Array.mem_of_getElem? ht)
          obtain ⟨p,hp,hd⟩ := List.any_eq_true.mp (List.all_eq_true.mp hv q hq)
          exact ⟨p,hp,fits_cons.mpr ⟨q,List.contains_iff_mem.mp hd,fq⟩⟩
        cases b
        · exact step ha h'.1
        · exact step hb h'.2

theorem sound {ps : List Pattern} {rows : Array Row} (ok : valid ps rows = true)
    (w : List Bool) : ∃ p ∈ ps, Fits p w := by
  obtain ⟨hinit,hrows⟩ := Bool.and_eq_true_iff.mp ok
  cases hs : rows[0]? with
  | none => simp [hs] at hinit
  | some s =>
    have h : init ps s.patterns = true := by simpa only [hs,Option.any_some] using hinit
    obtain ⟨p,hp,hfit⟩ := row_sound hrows w s (Array.mem_of_getElem? hs)
    exact ⟨p,List.contains_iff_mem.mp (List.all_eq_true.mp h p hp),hfit⟩

def plainX : Pattern := ⟨1,[]⟩
def plainY : Pattern := ⟨2,[]⟩

theorem fits_plain {g : Nat} {w : List Bool} :
    Fits ⟨g,[]⟩ w ↔ ∀ b ∈ w, allowed g b = true := by
  induction w with
  | nil => simp [fits_nil]
  | cons b w ih =>
    rw [fits_cons]
    by_cases h : allowed g b = true <;> simp [derive,h,ih]

theorem both {ps : List Pattern} {rows : Array Row} (ok : valid (ps ++ [plainX,plainY]) rows = true)
    {w : List Bool} (x : false ∈ w) (y : true ∈ w) : ∃ p ∈ ps, Fits p w := by
  obtain ⟨p,hp,hf⟩ := sound ok w
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with h|rfl|rfl
  · exact ⟨p,h,hf⟩
  · have e := fits_plain.mp hf true y
    exact False.elim ((by decide : allowed 1 true ≠ true) e)
  · have e := fits_plain.mp hf false x
    exact False.elim ((by decide : allowed 2 false ≠ true) e)

end Audit592.SourceLanguage
