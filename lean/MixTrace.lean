import MixLink

/-! 读带轨迹在每个字母后可以丢掉任意个候选。若最后仍能接受，则有一条
贯穿全词的真实执行。初末各有两个自由位，也必须逐次消费。 -/
namespace Audit592.Coord.Mix.Code

inductive Trace : Nat → Word → Prop where
  | nil {n} : final n → Trace n []
  | cons {m n x w} : m ∈ step n x → Trace m w → Trace n (x::w)

def May (l : List Nat) (w : Word) : Prop := ∃ n ∈ l, Trace n w
def advance (l : List Nat) (x : Nat) := l.flatMap (fun n => step n x)
def twice (l : List Nat) := advance (advance l 4) 4
def finish (l : List Nat) := (twice l).any final
def includes (l r : List Nat) := r.all (l.contains ·)

variable {l r : List Nat} {n x : Nat} {w : Word} {t : Task}

theorem sound (h : Fits n t) (tr : Trace n w) : Reads t w := by
  induction tr generalizing t with
  | nil f => exact suffix_ok h f
  | cons e _ ih =>
    obtain ⟨u,a,b⟩ := step_sound h e
    exact (derive_iff _ _ _).mpr ⟨u,a,ih b⟩

theorem liftMay (s : includes l r) (k : May r w) : May l w := by
  obtain ⟨m,h,u⟩ := k
  exact ⟨m,List.contains_iff_mem.mp (List.all_eq_true.mp s m h),u⟩

theorem add (h : May (advance l x) w) : May l (x::w) := by
  obtain ⟨m,i,g⟩ := h
  obtain ⟨n,k,e⟩ := List.mem_flatMap.mp i
  exact ⟨n,k,.cons e g⟩

theorem stop (h : finish l) : May l [4,4] := by
  obtain ⟨m,i,f⟩ := List.any_eq_true.mp h
  exact add (add ⟨m,i,.nil f⟩)

theorem start (h : Fits n t) (s : includes (twice [n]) l) (k : May l (w++[4,4])) :
    Reads t (pad w) := by
  have j : May [n] (pad w) := add (add (liftMay s k))
  obtain ⟨m,i,f⟩ := j
  obtain rfl := List.mem_singleton.mp i
  exact sound h f

end Audit592.Coord.Mix.Code
#print axioms Audit592.Coord.Mix.Code.start
