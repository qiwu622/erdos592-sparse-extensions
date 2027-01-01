import RayWords

/-! 以正向词标注逆读的路径。经过 d、d+1 均未开启回跳的位置后，
即使一次连跳许多格，也不能回到 d 左边。 -/
namespace Audit592.Coord.Ray
open Blocks (base)
variable {a b d i j k : Nat} {u v w : List Nat}

def Gate (d : Nat) := allowed.testBit d = false ∧ allowed.testBit (d+1) = false
instance (d : Nat) : Decidable (Gate d) := by unfold Gate; infer_instance

theorem Back.lower (e : Back allowed i j) (g : Gate d) (l : d ≤ i) : d ≤ j := by
  induction e with
  | same => exact l
  | @step k j t _ ih =>
    apply ih
    apply Classical.byContradiction
    intro h
    have : k+2=d ∨ k+2=d+1 := by omega
    rcases this with q|q
    · rw [q,g.1] at t; contradiction
    rw [q,g.2] at t; contradiction

inductive Slice : Nat → Nat → List Nat → Prop where
  | nil (i : Nat) : Slice i i []
  | snoc {k j b : Nat} {v : List Nat} (l : k < 145)
      (s : Back allowed (k+1) j) (p : 0 < j)
      (e : target base (k+1) = target base j) (r : Slice j b v) :
      Slice k b (v ++ [target base (k+1)])

theorem Slice.remain (q : Slice k b v) (g : Gate d) (h : d ≤ k) : d ≤ b := by
  induction q with
  | nil => exact h
  | snoc _ s _ _ _ ih => exact ih (s.lower g (by omega))

theorem Slice.lower (r : Slice i b w) (g : Gate d) (l : d ≤ i+1) (z : b < d) :
    b = i ∧ w = [] := by
  cases r with
  | nil => exact ⟨rfl,rfl⟩
  | snoc _ s _ _ q => exact (Nat.not_lt_of_le (q.remain g (s.lower g l)) z).elim

theorem Slice.bound (r : Slice i b w) (g : Gate (b+1)) : i ≤ b := by
  induction r with
  | nil => exact Nat.le_refl _
  | snoc _ s _ _ _ ih =>
    have e := ih g
    apply Classical.byContradiction
    intro h
    have f := s.lower g (by omega)
    omega

theorem Slice.concat (q : Slice i j u) (r : Slice j b v) : Slice i b (v++u) := by
  induction q with
  | nil => simpa using r
  | snoc l s p e _ ih =>
    rw [← List.append_assoc]
    exact .snoc l s p e (ih r)

theorem Slice.cut (r : Slice i b w) (g : Gate d) (l : i < d) (h : d ≤ b) :
    ∃ v u, w = v ++ target base d :: u ∧ Slice d b v ∧ Slice i (d-1) u := by
  induction r with
  | nil => omega
  | @snoc k j b v a s p e q ih =>
    by_cases eq : d=k+1
    · subst d
      obtain rfl : j=k+1 := Nat.le_antisymm s.le (s.lower g (Nat.le_refl _))
      exact ⟨v,[],rfl,q,.nil _⟩
    have z := s.le
    obtain ⟨t,u,rfl,y,f⟩ := ih (by omega) h
    exact ⟨t,u++[target base (k+1)],by simp,y,.snoc a s p e f⟩

theorem Slice.join (q : Slice d b v) (r : Slice i (d-1) u) (h : 0 < d) (z : d ≤ 145) :
    Slice i b (v ++ target base d :: u) := by
  have a : Slice (d-1) b (v ++ [target base d]) := by
    cases d with
    | zero => contradiction
    | succ d => exact .snoc (by omega) .same h rfl q
  simpa using r.concat a

theorem Slice.trace (h : Slice i 145 w) : Trace base allowed i w.reverse := by
  generalize e : 145 = b at h
  induction h with
  | nil => subst_vars; exact .done
  | snoc l s p f _ ih =>
    rw [List.reverse_append]
    exact .read (by rw [size_pad]; exact l) s p f (ih e)

theorem Trace.slice (h : Trace base allowed i w) : Slice i 145 w.reverse := by
  induction h with
  | done => exact .nil _
  | read l s p f _ ih =>
    rw [List.reverse_cons]
    exact .snoc (by rw [size_pad] at l; exact l) s p f ih

end Audit592.Coord.Ray
#print axioms Audit592.Coord.Ray.Slice.cut
#print axioms Audit592.Coord.Ray.Slice.join
