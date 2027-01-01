import BoxClause

/-! 完整的产品语言证书。每个子句的见证可按需构造。
构造程序无须受信任，验算函数只使用它的返回值。 -/
namespace Audit592.Box
open SourceLanguage Coord.Threshold Coord.Corner

structure Certificate where
  vars : Vars
  db : RUP.DB
  proof : List RUP.Step
  give : Nat → RUP.Clause → Evidence

def Certificate.row (c : Certificate) (ds : List DFA) (D i : Nat) :=
  match c.db[i]? with
  | some ls => Evidence.test ds c.vars D ls (c.give i ls)
  | none => false

def Certificate.check (c : Certificate) (ds : List DFA) (D : Nat) :=
  RUP.conflict c.db c.proof && across (c.row ds D) c.db.size

variable {c : Certificate} {ds : List DFA} {us : Parts} {D z : Nat} {p : Pattern} {w : Text}

theorem Certificate.solo (v : c.check ds D) (h : OK ds us)
    (hw : WordOK (us.intersperse [3]).flatten) : Solo (us.intersperse [3]).flatten D := by
  obtain ⟨r,t⟩ := Bool.and_eq_true_iff.mp v
  apply Classical.byContradiction
  intro e
  apply RUP.unsat (f:=val c.vars us) r
  intro i ls a m
  have l : i < c.db.size := (Array.getElem?_eq_some_iff.mp a).choose
  have b := across_at t l
  rw [row,a] at b
  exact e (Evidence.correct h hw m b)

theorem Certificate.product (v : c.check (bases z p) D)
    (hw : WordOK w) (h : Product [p] 1 z w) : Solo w D := by
  obtain ⟨u,hu,us,rfl,g⟩ := h
  obtain rfl := List.mem_singleton.mp hu
  exact solo v (factors g) hw

abbrev Header := Nat × Pattern
def headers : List Header := heads11.map (1,·) ++ heads12.map (2,·)

def checkAll (D : Nat) : List Header → List Certificate → Bool
  | [], [] => true
  | (z,p)::hs, b::bs => b.check (bases z p) D && checkAll D hs bs
  | _, _ => false

theorem checkAll_sound {hs : List Header} {bs : List Certificate}
    (v : checkAll D hs bs) (m : (z,p) ∈ hs) (hw : WordOK w)
    (h : Product [p] 1 z w) : Solo w D := by
  induction hs generalizing bs with
  | nil => contradiction
  | cons a hs ih =>
    obtain ⟨u,q⟩ := a
    cases bs with
    | nil => contradiction
    | cons b bs =>
      obtain ⟨k,g⟩ := Bool.and_eq_true_iff.mp v
      rcases List.mem_cons.mp m with e|e
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        exact Certificate.product k hw h
      exact ih g e

end Audit592.Box
#print axioms Audit592.Box.Certificate.product
#print axioms Audit592.Box.checkAll_sound
