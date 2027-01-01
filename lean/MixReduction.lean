import MixRoutes
import MixOffers

/-! 仅用 Std。任意奇长三值词若不能以代价 11 实现，则它或其反向
属于二十个产品语言之一。这里不假定各个产品的可实现性。 -/
namespace Audit592.MixCert
open Coord Coord.Threshold Coord.Corner SourceLanguage SourceLanguage.Residual.Lift
open SourceLanguage.OuterReduce

variable {w : List Nat}

def ProductCase (w : List Nat) : Prop :=
  ∃ z p, Roster z p ∧ Product [p] 1 z w

theorem direct_solo (hw : WordOK w) {q : Nat} (k : q ∈ kept)
    (h : runDFA jump q w = true) : Solo w 11 := by
  obtain ⟨i,b,e⟩ := direct q k w hw.2 h
  exact routes i b w hw e

theorem reduce (hw : WordOK w) (h : ¬ Solo w 11) :
    ProductCase w ∨ ProductCase w.reverse := by
  have no : ¬ Solo w 3 := fun e => h (Outer.relax e (by decide))
  have ex : ¬ Outer.EvenTwo w := fun e => h (Outer.relax (Outer.upper hw e) (by decide))
  rcases directory w hw no ex with ⟨q,_,k,f|f⟩|⟨z,p,m,_,f|f⟩
  · exact (h (direct_solo hw k f)).elim
  · have a : WordOK w.reverse := by simpa [WordOK] using hw
    apply False.elim
    apply h
    simpa using Outer.revSolo (direct_solo a k f)
  · exact .inl ⟨z,p,m,f⟩
  exact .inr ⟨z,p,m,f⟩

theorem all_iff {d : Nat} (hd : 11 ≤ d) :
    (∀ u, WordOK u → Solo u d) ↔ (∀ u, WordOK u → ProductCase u → Solo u d) := by
  refine ⟨fun c u a _ => c u a,?_⟩
  intro c u a
  by_cases low : Solo u 11
  · exact Outer.relax low hd
  rcases reduce a low with e|e
  · exact c u a e
  simpa using Outer.revSolo (c u.reverse (by simpa [WordOK] using a) e)

end Audit592.MixCert
#print axioms Audit592.MixCert.direct_solo
#print axioms Audit592.MixCert.reduce
#print axioms Audit592.MixCert.all_iff
