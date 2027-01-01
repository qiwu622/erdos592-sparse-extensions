import BoxTidy

/-! 与既有 step_sound 相反的方向。只对编译可达的任务要求完整性。 -/
namespace Audit592.Box.Build
open Coord Coord.Mix Coord.Mix.Code
open Make (encode)
variable {t u : Task} {x : Nat}

theorem below {p m : Nat} (a : p < 8) :
    behind (3 + 8*p + 16384*m) = m := by unfold behind; omega

theorem basic (x : Nat) (h : Tidy t) (a : plain t) :
    base (encode t) x = (derive x t).map encode := by
  have b := h.fits
  cases t with
  | empty => rfl
  | side => by_cases e : x=4 <;> simp [base,derive,encode,Code.tag,e]
  | rest n =>
    simp only [Fits,Bool.and_eq_true,beq_iff_eq] at b
    by_cases e : 1≤x ∧ x≤4 <;> simp [base,b.1,b.2,derive,e] <;> rfl
  | pop p t =>
    simp only [Fits,Bool.and_eq_true,beq_iff_eq] at b
    have k : behind (encode (.pop p t)) = encode t := below h.1
    by_cases e : x≤4 ∧ test p true x <;> simp only [base,b.1.1,b.1.2,k,derive] <;>
      simp [e]
  | peek => contradiction
  | run d t =>
    have k := push_ok (encode t) d h.1 h.2.1
    cases e : d.allows x <;> cases g : d.closes x <;>
      simp [base,encode,k.1,k.2.1,k.2.2,derive,e,g]

theorem one (x : Nat) (h : Tidy t) :
    step (encode t) x = (derive x t).map encode := by
  by_cases a : plain t
  · have r : Code.tag (encode t) ≠ 4 := by
      have b := h.fits
      cases t <;> simp only [Fits,Bool.and_eq_true,beq_iff_eq] at b
      all_goals first | exact (a.elim) | (simp only [b.1.1] ; decide) |
        (simp only [b.1] ; decide) | (simp only [b] ; decide)
    simpa [step,r] using basic x h a
  cases t <;> try exact (a trivial).elim
  rename_i p f t
  obtain ⟨l,e,y⟩ := h
  obtain ⟨g,k,r,j⟩ := packet p (encode t) f l
  simp only [step,encode,g,k,r,j,beq_self_eq_true,↓reduceIte,derive]
  split
  · exact basic x y e
  rfl

def codes (ts : List Task) := ts.map encode

theorem advance_eq {ts : List Task} (x : Nat) (h : ∀ t ∈ ts, Tidy t) :
    advance (codes ts) x = codes (scan ts x) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have l := ih (fun u m => h u (List.mem_cons_of_mem _ m))
    simp only [codes,advance,scan,List.map_cons,List.flatMap_cons,List.map_append] at l ⊢
    rw [one x (h t List.mem_cons_self),l]

theorem final_ok (h : Tidy t) (a : nullable t) : final (encode t) := by
  cases t <;> simp [nullable] at a
  · rfl
  subst_vars
  rfl

end Audit592.Box.Build
#print axioms Audit592.Box.Build.one
#print axioms Audit592.Box.Build.advance_eq
