import SourceSepData

/-! 产品的正反两种阅读至多给出一个表头。没有长度下界，也不要求是残余词。 -/
namespace Audit592.SourceLanguage

theorem Product.oddLength (h : Product ps a z w) : w.length % 2 = 1 := by
  obtain ⟨_,_,_,rfl,d⟩ := h
  obtain ⟨_,k,e⟩ := d.parts
  rw [k.join]
  simpa [after] using e

namespace Residual.Lift
open Separation

theorem sep11 {p q w} (hp : p ∈ heads11) (hq : q ∈ heads11)
    (a : Fits p w ∨ Fits p w.reverse) (b : Fits q w ∨ Fits q w.reverse) : p = q :=
  separated (w := w) checked1 (a.elim (Separation.forward hp) (Separation.backward hp))
    (b.elim (Separation.forward hq) (Separation.backward hq))

theorem sep12 {p q w} (hp : p ∈ heads12 ++ extra12) (hq : q ∈ heads12 ++ extra12)
    (a : Fits p w) (b : Fits q w) : p = q :=
  separated checked2 (Separation.forward hp a) (Separation.forward hq b)

theorem sep12_extra {p w} (hp : p ∈ heads12) (a : Fits p w) : ¬Matches extra12 w := by
  rintro ⟨q,m,b⟩
  have e := sep12 (List.mem_append_left _ hp) (List.mem_append_right _ m) a b
  subst q
  have dis : heads12.all (fun r => !(extra12.contains r)) = true := by decide +kernel
  have k := List.all_eq_true.mp dis p hp
  simp [m] at k

theorem match_unique {z p r q w} (hp : Roster z p) (hq : Roster r q)
    (l : w.head? = some 1) (t : w.getLast? = some z) (odd : w.length % 2 = 1)
    (a : Fits p (sources false w) ∨ z = 1 ∧ Fits p (sources false w).reverse)
    (b : Reads r q w) : r = z ∧ q = p := by
  rcases b with b|b
  · obtain ⟨_,e,f⟩ := b.trace
    have d := Option.some.inj (e.symm.trans t)
    subst r
    refine ⟨rfl,?_⟩
    rcases hp with ⟨rfl,m⟩|⟨rfl,m⟩
    · exact sep11 (by simpa [Roster] using hq) m (.inl (single f)) (a.imp id And.right)
    · have n : q ∈ heads12 := by simpa [Roster] using hq
      exact sep12 (List.mem_append_left _ n) (List.mem_append_left _ m) (single f)
        (a.resolve_right fun h => by cases h.1)
  · obtain ⟨u,v,f⟩ := b.trace
    simp only [List.head?_reverse,t,Option.some.injEq] at u
    simp only [List.getLast?_reverse,l,Option.some.injEq] at v
    subst r
    subst z
    rw [odd_sources_reverse odd] at f
    exact ⟨rfl,sep11 (by simpa [Roster] using hq) (by simpa [Roster] using hp)
      (.inr (single f)) (a.imp id And.right)⟩

theorem reads_unique {z p r q w} (hp : Roster z p) (hq : Roster r q)
    (a : Reads z p w) (b : Reads r q w) : r = z ∧ q = p := by
  rcases a with a|a
  · obtain ⟨l,t,f⟩ := a.trace
    exact match_unique hp hq l t a.oddLength (.inl (single f)) b
  · obtain ⟨l,t,f⟩ := a.trace
    apply match_unique hp hq l t a.oddLength (.inl (single f))
    simpa only [Reads,List.reverse_reverse] using Or.symm b

theorem live_unique {v : Window} {jump : Nat → Nat → Nat} {ns : Array Node}
    (hv : Faithful v jump) (upper : verify v ns 3170) {w} (h : Live jump w) :
    ∃ z p, Roster z p ∧ Exclusive jump z p w := by
  obtain ⟨z,p,m,_,a⟩ := covered hv upper (select := Roster) (fun _ _ k => k) h
  exact ⟨z,p,m,h,a,fun _ _ n => reads_unique m n a⟩

#print axioms reads_unique
#print axioms sep12_extra
#print axioms live_unique
end Residual.Lift
end Audit592.SourceLanguage
