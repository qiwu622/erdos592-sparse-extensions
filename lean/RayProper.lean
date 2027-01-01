import RayTrace
import RayBack
import Coord141
import CoordThreshold

/-! 回跳保留自由位的计数。真实词的长度和字母范围均由轨迹推出。 -/
namespace Audit592.Coord.Ray
open Threshold

def charge (x : Nat) : Nat := if 1 ≤ x ∧ x ≤ 3 then 0 else 1

def bad : List Nat → Nat
  | [] => 0
  | x::xs => charge x + bad xs

theorem bad_append (u v : List Nat) : bad (u++v) = bad u + bad v := by
  induction u with
  | nil => simp [bad]
  | cons i u ih => simp [bad,ih,Nat.add_assoc]

theorem bad_reverse (w : List Nat) : bad w.reverse = bad w := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [bad,bad_append,ih,Nat.add_comm]

theorem bad_zero {w : List Nat} (h : bad w = 0) : ∀ i ∈ w, 1 ≤ i ∧ i ≤ 3 := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [bad] at h
    have z : charge i = 0 := by omega
    have a : 1 ≤ i ∧ i ≤ 3 := by
      unfold charge at z
      split at z
      · assumption
      contradiction
    exact List.forall_mem_cons.mpr ⟨a,ih (by omega)⟩

def due (k : Nat) := (2-k) + min 2 (145-k)

set_option maxRecDepth 8192 in
theorem ledger : ∀ k : Fin 145,
    due k = charge (target (pad word141) (k.val+1)) + due (k.val+1) ∧
    (allowed.testBit (k.val+1) = true → due (k.val+1) = due (k.val-1)) := by
  decide +kernel

variable {w t : List Nat} {L k j : Nat}

theorem Back.due_eq (s : Back allowed k j) (e : k ≤ 145) : due k = due j := by
  induction s with
  | same => rfl
  | @step m i h _ ih =>
    have a := (ledger ⟨m+1,by omega⟩).2 h
    simp only [Nat.add_sub_cancel] at a
    exact a.trans (ih (by omega))

theorem Trace.atLeast (p : Ray.Trace t L k w) : t.length ≤ w.length+k := by
  induction p with
  | done => simp
  | read _ r _ _ _ ih =>
    have := r.le
    rw [List.length_cons]; omega

theorem size_pad : (pad word141).length = 145 := by decide +kernel

theorem Trace.account (p : Ray.Trace (pad word141) allowed k w) : bad w = due k := by
  induction p with
  | done => rw [size_pad]; rfl
  | @read m i _ b r _ _ _ ih =>
    rw [size_pad] at b
    rw [bad,ih,← r.due_eq b]
    exact (ledger ⟨m,b⟩).1.symm

theorem proper (p : Ray.Trace (pad word141) allowed 0 (pad w).reverse) :
    WordOK w ∧ 141 ≤ w.length := by
  have e := p.account
  rw [bad_reverse,pad,bad_append,bad_append] at e
  change 2 + bad w + 2 = 4 at e
  have l := p.atLeast
  have g := p.par
  rw [size_pad] at l g
  simp only [List.length_reverse,pad,List.length_append,List.length_cons,
    List.length_nil] at l g
  exact ⟨⟨by omega,bad_zero (by omega)⟩,by omega⟩

end Audit592.Coord.Ray
#print axioms Audit592.Coord.Ray.proper
