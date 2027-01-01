import BoxMeet
import BoxSplice
import BoxRUP

/-! 由真实输入逐列定值。正文字被否定表示不接受，负文字被否定表示接受。
矩形只使用后者。若同列收到多个条件，只保留一个也安全。 -/
namespace Audit592.Box
open SourceLanguage Coord.Threshold Coord.Corner
variable {ds : List DFA} {us : Parts} {vs : Vars}

theorem OK.atCol (h : OK ds us) {j : Nat} {d : DFA} (k : ds[j]? = some d) :
    Alphabet (us[j]?.getD []) ∧ d.has (us[j]?.getD []) := by
  induction h generalizing j with
  | nil => simp at k
  | cons a e _ ih =>
    cases j with
    | zero => simp only [List.getElem?_cons_zero,Option.some.injEq] at k
              subst d; exact ⟨a,e⟩
    | succ j => exact ih (j:=j) k

theorem OK.change (h : OK ds us) (j : Nat) (d : DFA) (e : d.has (us[j]?.getD [])) :
    OK (ds.set j d) us := by
  induction h generalizing j with
  | nil => simp; exact .nil
  | cons a f g ih =>
    cases j with
    | zero => exact .cons a e g
    | succ j => exact .cons a f (ih j e)

def restrict (ds : List DFA) (vs : Vars) : List Nat → List DFA
  | [] => ds
  | l::ls =>
    let tail := restrict ds vs ls
    let a := atom vs (var l)
    if sign l then tail.set a.col a.d else tail

theorem OK.restrict {ls : List Nat} (h : OK ds us) (m : Miss (val vs us) ls) :
    OK (Box.restrict ds vs ls) us := by
  induction ls with
  | nil => exact h
  | cons l ls ih =>
    have t := ih (fun x a => m x (List.mem_cons_of_mem _ a))
    rw [Box.restrict]
    change OK (if sign l then (Box.restrict ds vs ls).set (atom vs (var l)).col
        (atom vs (var l)).d else Box.restrict ds vs ls) us
    split
    next b =>
      exact t.change _ _ ((m l (by simp)).trans b)
    exact t

inductive Evidence where
  | column (j : Nat) (links : List Link)
  | box (plan : Plan)

def Evidence.test (ds : List DFA) (vs : Vars) (D : Nat) (ls : RUP.Clause) :
    Evidence → Bool
  | .column j links =>
    match ds[j]? with
    | some d => narrow vs j d ls links
    | none => false
  | .box p => p.check (restrict ds vs ls) D

variable {D : Nat} {ls : RUP.Clause}

theorem Evidence.correct (h : OK ds us) (hw : WordOK (us.intersperse [3]).flatten)
    (m : RUP.failAt (val vs us) ls) {e : Evidence} (v : test ds vs D ls e) :
    Solo (us.intersperse [3]).flatten D := by
  cases e with
  | column j links =>
    rw [test] at v
    split at v
    next d k =>
      obtain ⟨a,b⟩ := h.atCol k
      exact (narrow_sound a b v m).elim
    contradiction
  | box p => exact Plan.solo (r:=p) v (h.restrict m) hw

end Audit592.Box
#print axioms Audit592.Box.Evidence.correct
