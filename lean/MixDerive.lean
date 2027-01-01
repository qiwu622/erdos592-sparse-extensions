import MixProgram

/-! 单带的左商。peek 不消耗输入。对主段保留继续读与立即换对两种
可能，任何一条成功路径都可送回拼接定理。 -/
namespace Audit592.Coord.Mix

def nullable : Task → Bool
  | .empty => true
  | .rest n => n==0
  | _ => false

def derive (x : Nat) : Task → List Task
  | .empty => []
  | .side => if x==4 then [.empty] else []
  | .rest n => if decide (1≤x ∧ x≤4) then [.rest (n-1)] else []
  | .pop p t => if x≤4 ∧ test p true x then [t] else []
  | .peek p f t => if x≤4 ∧ test p f x then derive x t else []
  | .run d t =>
    if d.allows x then
      if d.closes x then [t,.run (d.next x) t] else [.run (d.next x) t]
    else []

variable {x : Nat} {t u : Task} {X : Word}

theorem empty_iff (t : Task) : Reads t [] ↔ nullable t=true := by
  cases t <;> simp [Reads,nullable,Range]
  rintro a e _
  cases e

theorem derive_iff (x : Nat) (t : Task) (X : Word) :
    Reads t (x::X) ↔ ∃ u ∈ derive x t, Reads u X := by
  induction t with
  | empty => simp [Reads,derive]
  | side =>
    by_cases h : x=4 <;> simp [Reads,derive,h]
  | rest n =>
    have e : Range (x::X) ↔ (1≤x ∧ x≤4) ∧ Range X := List.forall_mem_cons
    by_cases h : 1≤x ∧ x≤4
    · simp [Reads,derive,e,h]
    simp [Reads,derive,e,h]
  | pop p t _ =>
    simp only [Reads,derive,List.cons.injEq]
    split <;> simp <;> grind
  | peek p f t ih =>
    simp only [Reads,derive,List.cons.injEq,ih]
    split <;> simp <;> grind
  | run d t _ =>
    constructor
    · rintro ⟨T,e,h⟩
      cases e with
      | endAt m n => exact ⟨t,by simp [derive,m,n],h⟩
      | more m n =>
        refine ⟨.run (d.next x) t,?_,T,n,h⟩
        simp only [derive,m,↓reduceIte]
        split <;> simp
    rintro ⟨u,e,h⟩
    simp only [derive] at e
    split at e
    · rename_i a
      split at e
      · rename_i b
        rcases List.mem_cons.mp e with rfl|e
        · exact ⟨X,.endAt a b,h⟩
        obtain rfl := List.mem_singleton.mp e
        obtain ⟨T,g,j⟩ := h
        exact ⟨T,.more a g,j⟩
      obtain rfl := List.mem_singleton.mp e
      obtain ⟨T,g,j⟩ := h
      exact ⟨T,.more a g,j⟩
    simp at e

def scan (ts : List Task) (x : Nat) := ts.flatMap (derive x)
def someReads (ts : List Task) (X : Word) := ∃ t ∈ ts, Reads t X

theorem scan_iff (ts : List Task) (x : Nat) (X : Word) :
    someReads ts (x::X) ↔ someReads (scan ts x) X := by
  simp only [someReads,scan,derive_iff,List.mem_flatMap]
  constructor
  · rintro ⟨t,m,u,e,f⟩
    exact ⟨u,⟨t,m,e⟩,f⟩
  rintro ⟨u,⟨t,m,e⟩,f⟩
  exact ⟨t,m,u,e,f⟩

end Audit592.Coord.Mix
#print axioms Audit592.Coord.Mix.derive_iff
