import MixCode

/-! 码的单步模拟只需要一个方向。嵌套预读被拒绝，即使以后允许更一般的指令，
只要证书通过，仍能逐层还原真实任务。 -/
namespace Audit592.Coord.Mix.Code
variable {n m x : Nat} {t : Task}

theorem base_sound (h : Fits n t) (e : m ∈ base n x) :
    ∃ u ∈ derive x t, Fits m u = true := by
  cases t with
  | empty =>
    have a : tag n = 0 := eq_of_beq h
    simp [base,a] at e
  | peek =>
    simp only [Fits,Bool.and_eq_true,beq_iff_eq] at h
    simp [base,h.1.1.1] at e
  | side =>
    have a : tag n = 1 := eq_of_beq h
    by_cases g : x=4
    · simp [base,a,g] at e
      subst m; exact ⟨.empty,by simp [derive,g],rfl⟩
    simp [base,a,g] at e
  | rest k =>
    simp only [Fits,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨a,rfl⟩ := h
    by_cases g : 1≤x ∧ x≤4
    · simp [base,a,g] at e
      subst m
      refine ⟨.rest (par n-1),by simp [derive,g],?_⟩
      simp only [Fits,Bool.and_eq_true,beq_iff_eq,tag,par]
      constructor <;> omega
    simp [base,a,g] at e
  | pop p t =>
    simp only [Fits,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨a,rfl⟩,b⟩ := h
    by_cases g : x≤4 ∧ test (par n) true x
    · simp [base,a,g] at e
      subst m; exact ⟨t,by simp [derive,g],b⟩
    simp [base,a,g] at e
  | run d t =>
    have h' := h
    simp only [Fits,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h'
    obtain ⟨⟨a,rfl⟩,b⟩ := h'
    cases g : (block n).allows x with
    | false => simp [base,a,g] at e
    | true =>
      cases c : (block n).closes x with
      | true =>
        simp [base,a,g,c] at e
        rcases e with rfl|rfl
        · exact ⟨t,by simp [derive,g,c],b⟩
        exact ⟨_,by simp [derive,g,c],fit_next (x:=x) h⟩
      | false =>
        simp [base,a,g,c] at e
        subst m; exact ⟨_,by simp [derive,g,c],fit_next (x:=x) h⟩

theorem step_sound (h : Fits n t) (e : m ∈ step n x) :
    ∃ u ∈ derive x t, Fits m u = true := by
  by_cases f : tag n = 4
  · cases t <;> try (simp [Fits,f] at h)
    rename_i p g t
    obtain ⟨⟨a,b⟩,c⟩ := h
    subst p; subst g
    simp only [step,f,beq_self_eq_true,↓reduceIte] at e
    split at e
    · rename_i k
      simp only [derive,k]
      exact base_sound c e
    contradiction
  exact base_sound h (by simpa [step,f] using e)

end Audit592.Coord.Mix.Code
#print axioms Audit592.Coord.Mix.Code.step_sound
