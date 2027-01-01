import MixStep
/-! 两条侧带各余一个自由位，主带可任意收尾。 -/
namespace Audit592.Coord.Mix
open Codes Corner Threshold
variable {a b c x y : Nat} {u v w : Bool} {X : Word}

theorem two (o : Order3 a b c) (hx : 1≤x ∧ x≤4) (hy : 1≤y ∧ y≤4) :
    Real a b c u v w [x,y] [4] [4] 0 := by
  obtain ⟨la,lb,_,ab,ac,bc⟩ := o
  have ma : Match u x (min x 3) := by
    by_cases p : x=4
    · exact .inl p
    exact .inr ⟨by omega,.inr (by omega)⟩
  have mb : y=4 ∨ y=min y 3 := by omega
  have f : fits b a [y] [(b,min y 3)]=true := by
    simp only [fits,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq]
    exact ⟨⟨True.intro,mb⟩,True.intro⟩
  refine ⟨[(a,min x 3),(b,min y 3)],?_,?_,⟨x,[y],_,_,rfl,?_,ma,f⟩,
    ⟨4,[],min x 3,[],rfl,?_,.inl rfl,rfl⟩,⟨4,[],min y 3,[],rfl,?_,.inl rfl,rfl⟩,Nat.le_refl _⟩
  · simp only [legal,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne]
    exact ⟨⟨⟨⟨la,by omega⟩,by omega⟩,by omega⟩,⟨⟨⟨lb,ab.symm⟩,by omega⟩,by omega⟩,True.intro⟩
  · intro i t e; exact ac (congrArg Prod.fst (List.cons.inj e).1)
  · simp [tape,project,prependRun,ab]
  · simp [tape,project,prependRun,ab.symm,bc]
  · simp [tape,project,prependRun,ab,ac]

def Range (X : Word) := ∀ x ∈ X, 1≤x ∧ x≤4

theorem finish (o : Order3 a b c) (r : Range X) (l : 2≤X.length) :
    Real a b c u v w X [4] [4] 0 := by
  induction X generalizing a b u v w with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨hx,r'⟩ := List.forall_mem_cons.mp r
    by_cases g : 2≤xs.length
    · have m : Match u x (min x 3) := by
        by_cases p : x=4
        · exact .inl p
        exact .inr ⟨by omega,.inr (by omega)⟩
      exact stay o ⟨by omega,by omega⟩ m (.inl rfl) (z:=false) (by simp) (ih o.stay r' g)
    cases xs with
    | nil => contradiction
    | cons y ys =>
      cases ys with
      | nil => exact two o hx (r' _ (by simp))
      | cons => simp at g

end Audit592.Coord.Mix
#print axioms Audit592.Coord.Mix.finish
