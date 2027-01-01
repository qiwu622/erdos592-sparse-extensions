import RayProper

/-!
在基准带逆读第十格之后插入块 [1,a]。下一个 a 为 2 时，前一个 a
不能为 3，起始按 3 计。第 11、13、15 格的回跳可把块首送到所需位置。
-/
namespace Audit592.Coord.Ray
variable {u t : List Nat} {k L : Nat}

theorem Trace.straight (n : Nat) (p : Trace t L (k+n) u) :
    Trace t L k (((t.reverse.drop k).take n) ++ u) := by
  induction n generalizing k with
  | zero => simpa using p
  | succ n ih =>
    have b := p.bound
    have a : k < t.length := by omega
    rw [reverse_tail a,List.take_succ_cons,List.cons_append]
    exact .read a .same (by omega) rfl (ih (k:=k+1) (by rwa [show k+1+n=k+n.succ by omega]))

theorem Trace.suffix (b : k ≤ t.length) : Trace t L k (t.reverse.drop k) := by
  have h : Trace t L (k+(t.length-k)) [] := by rw [Nat.add_sub_of_le b]; exact .done
  have j := straight _ h
  rwa [List.append_nil,List.take_of_length_le (by simp)] at j

namespace Blocks
abbrev base := pad word141

def choices (b : Bool) (a : Nat) : Prop := a = 1 ∨ (a = 2 ∧ b = false) ∨ a = 3
def pos (a : Nat) := if a = 1 then 12 else if a = 2 then 14 else 10
def live (b : Bool) (i : Nat) := i = 12 ∨ i = 14 ∨ (i = 10 ∧ b = true)
def pair (a : Nat) (w : List Nat) := 1 :: a :: w

variable {b : Bool} {i a : Nat} {w : List Nat}

theorem jump (h : live b i) (c : choices b a) :
    Back allowed (i+1) (pos a - 1) := by
  have e : allowed.testBit 11 := by decide +kernel
  have f : allowed.testBit 13 := by decide +kernel
  have g : allowed.testBit 15 := by decide +kernel
  rcases h with rfl|rfl|⟨rfl,rfl⟩ <;> rcases c with rfl|⟨rfl,q⟩|rfl
  · exact .step f .same
  · exact .same
  · exact .step f (.step e .same)
  · exact .step g (.step f .same)
  · exact .step g .same
  · exact .step g (.step f (.step e .same))
  · exact .same
  · contradiction
  · exact .step e .same

theorem join (h : live b i) (c : choices b a) (s : Trace base allowed (pos a) w) :
    Trace base allowed i (pair a w) := by
  have ei : i < base.length ∧ target base (i+1) = 1 := by
    rcases h with rfl|rfl|⟨rfl,_⟩ <;> decide +kernel
  have ea : 0 < pos a-1 ∧ pos a-1 < base.length ∧
      pos a-1+1 = pos a ∧ target base (pos a-1) = 1 ∧ target base (pos a) = a := by
    rcases c with rfl|⟨rfl,_⟩|rfl <;> decide +kernel
  unfold pair
  rw [← ei.2]
  apply Trace.read ei.1 (jump h c) ea.1 (ei.2.trans ea.2.2.2.1.symm)
  have j : Trace base allowed (pos a-1) (target base (pos a-1+1)::w) :=
    .read ea.2.1 .same (by omega) rfl (by rwa [ea.2.2.1])
  rwa [ea.2.2.1,ea.2.2.2.2] at j

def blocks : List Nat → List Nat
  | [] => []
  | a::s => pair a (blocks s)

inductive Code : Bool → List Nat → Prop where
  | stop {b : Bool} : Code b []
  | more {a : Nat} {b : Bool} {s : List Nat} (c : choices b a) (d : Code (a == 3) s) : Code b (a::s)

theorem route (d : Code b w) (h : live b i) :
    Trace base allowed i (blocks w ++ base.reverse.drop 10) := by
  induction d generalizing i with
  | stop =>
    have e : Back allowed (i+1) 11 := jump h (a:=1) (.inl rfl)
    have f : i < base.length ∧ target base (i+1) = target base 11 := by
      rcases h with rfl|rfl|⟨rfl,_⟩ <;> decide +kernel
    rw [reverse_tail (show 10 < base.length by decide +kernel)]
    change Trace base allowed i (target base 11 :: base.reverse.drop 11)
    rw [← f.2]
    exact .read f.1 e (by decide) f.2 (Trace.suffix (by decide +kernel))
  | @more a b s c _ ih =>
    have l : live (a == 3) (pos a) := by
      rcases c with rfl|⟨rfl,_⟩|rfl <;> simp [pos,live]
    exact join h c (ih l)

def make (w : List Nat) :=
  (word141.reverse.take 8 ++ blocks w ++ word141.reverse.drop 8).reverse

theorem traced (d : Code true w) : Trace base allowed 0 (pad (make w)).reverse := by
  have t := Trace.straight (k:=0) 10 (route d (i:=10) (.inr (.inr ⟨rfl,rfl⟩)))
  have e : base.reverse.take 10 = [4,4] ++ word141.reverse.take 8 := by decide +kernel
  have f : base.reverse.drop 10 = word141.reverse.drop 8 ++ [4,4] := by decide +kernel
  rw [List.drop_zero,e,f] at t
  simpa only [make,pad,List.reverse_append,List.reverse_reverse,
    show ([4,4] : List Nat).reverse = [4,4] by rfl,List.append_assoc] using t

theorem inject {v : List Nat} (h : make w = make v) : w = v := by
  have k := List.append_cancel_left (List.append_cancel_right (List.reverse_inj.mp h))
  clear h
  induction w generalizing v with
  | nil => cases v <;> simp_all [blocks,pair]
  | cons x xs ih =>
    cases v with
    | nil => contradiction
    | cons y ys =>
      simp only [blocks,pair,List.cons.injEq] at k
      rw [k.2.1,ih k.2.2]

theorem size (w : List Nat) : (make w).length = 141 + 2*w.length := by
  have g : (blocks w).length = 2*w.length := by
    induction w with
    | nil => rfl
    | cons a w ih => simp only [blocks,pair,List.length_cons]; omega
  have z : word141.length = 141 := by decide +kernel
  simp only [make,List.length_reverse,List.length_append,List.length_take,
    List.length_drop,z,g]
  omega

end Blocks
end Audit592.Coord.Ray
#print axioms Audit592.Coord.Ray.Blocks.traced
#print axioms Audit592.Coord.Ray.Blocks.inject
