import DirectCombined

/-! 正反两向的排他性。来源串匹配必须与端点及相邻字母约束同时使用。 -/
namespace Audit592.SourceLanguage

theorem join_noPair {u v : List Nat} (a : NoPair u) (b : u.getLast? ≠ some 3)
    (c : v.head? ≠ some 3 ∧ NoPair v) : NoPair (u ++ 3::v) := by
  induction u with
  | nil => exact noPair_cons.mpr ⟨fun _ => c.1,c.2⟩
  | cons x u ih =>
    obtain ⟨l,r⟩ := noPair_cons.mp a
    cases u with
    | nil =>
      have e : x ≠ 3 := by simpa using b
      exact noPair_cons.mpr ⟨fun h => (e h).elim,ih r (by simp)⟩
    | cons y u => exact noPair_cons.mpr ⟨l,ih r b⟩

theorem Domains.pairFree (h : Domains b e l r p us) :
    (us.intersperse [3]).flatten.head? ≠ some 3 ∧ NoPair (us.intersperse [3]).flatten := by
  induction h with
  | last a => simpa using And.intro a.clean.2.1 (show NoPair _ from a.clean.2.2.2)
  | @cut b c l g u e r k t us a h ih =>
    have joined : ((u::us).intersperse [3]).flatten = u ++ 3::(us.intersperse [3]).flatten := by
      cases h <;> rfl
    rw [joined]
    refine ⟨?_,join_noPair a.clean.2.2.2 a.clean.2.2.1 ih⟩
    have m := a.clean.1
    have z := a.clean.2.1
    cases u with
    | nil => contradiction
    | cons => exact z

namespace Combined
open Residual Residual.Lift

def separated : List Nat → Bool
  | [] => true
  | x::u => (x != 3 || u.head? != some 3) && separated u

theorem separated_of {w : List Nat} (h : NoPair w) : separated w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    obtain ⟨a,b⟩ := noPair_cons.mp h
    simp only [separated,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne]
    exact ⟨by by_cases e : x = 3; exact .inr (a e); exact .inl e,ih b⟩

def possible (w : List Nat) :=
  separated w && w.head? == some 1 &&
    ((w.getLast? == some 1 && accepts heads11 (sources false w)) ||
     (w.getLast? == some 2 && accepts heads12 (sources false w)))

theorem possible_of {w z p} (m : Roster z p) (h : Product [p] 1 z w) : possible w := by
  obtain ⟨l,r,f⟩ := h.trace
  obtain ⟨_,_,us,rfl,hd⟩ := h
  simp only [possible,separated_of hd.pairFree.2,l,r,Bool.and_eq_true,Bool.or_eq_true,
    beq_iff_eq,accepts_iff]
  refine ⟨⟨trivial,trivial⟩,?_⟩
  rcases m with ⟨rfl,k⟩|⟨rfl,k⟩
  · exact .inl ⟨rfl,p,k,single f⟩
  · exact .inr ⟨rfl,p,k,single f⟩

def Hit (jump : Nat → Nat → Nat) (q : Nat) (w : List Nat) :=
  runDFA jump q w = true ∨ runDFA jump q w.reverse = true

def Total (jump : Nat → Nat → Nat) (s : List Nat) (d : Nat → Prop) (p : Nat → Pattern → Prop) :=
  ∀ w, Alphabet w → w.length % 2 = 1 →
    (∃ q ∈ s, d q ∧ Hit jump q w) ∨ CoveredBy p w

def rejects (v : Window) (s g w : List Nat) :=
  s.all fun q => g.contains q ||
    (Direct.matchesRun v false q w && Direct.matchesRun v false q w.reverse)

def test (v : Window) (s : List Nat) (a : List Nat × List Nat) :=
  a.2.length % 2 == 1 && a.2.all (fun x => decide (1 ≤ x ∧ x ≤ 3)) &&
    !possible a.2 && !possible a.2.reverse && rejects v s a.1 a.2

def seedTest (v : Window) (s : List Nat) (a : Nat × Pattern) :=
  rejects v s [] (encode 0 a.1 (seed a.2))

variable {v : Window} {jump : Nat → Nat → Nat} {s w g : List Nat}
    {d : Nat → Prop} {p : Nat → Pattern → Prop}

theorem reject_sound (hv : Faithful v jump) (hz : v.sink) (a : Alphabet w)
    (ok : rejects v s g w) {q} (m : q ∈ s) (b : Hit jump q w) : q ∈ g := by
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp ok q m) with h|h
  · exact List.contains_iff_mem.mp h
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
  unfold Hit at b
  rw [Direct.matches_sound hv hz a l,Direct.matches_sound hv hz (rev_alpha a) r] at b
  simp at b

theorem necessary (hv : Faithful v jump) (hz : v.sink) (all : Total jump s d p)
    {t : List Nat × List Nat} (ok : test v s t) : ∃ q ∈ t.1, d q := by
  simp only [test,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨o,k⟩,l⟩,r⟩,h⟩ := ok
  have a : Alphabet t.2 := fun x hx => of_decide_eq_true (List.all_eq_true.mp k x hx)
  rcases all _ a o with ⟨q,m,u,b⟩|⟨z,f,m,_,b|b⟩
  · exact ⟨q,reject_sound hv hz a h m b,u⟩
  · rw [possible_of m b] at l; contradiction
  · rw [possible_of m b] at r; contradiction

theorem heads_needed (hv : Faithful v jump) (hz : v.sink) (all : Total jump s d p)
    (ok : keys.all (seedTest v s)) {z f} (m : Roster z f) : p z f := by
  have t := List.all_eq_true.mp ok _ (keys_iff.mpr m)
  have e := (private_spec m).1
  have a := alphabet e 0 (seed f)
  have o : (encode 0 z (seed f)).length % 2 = 1 := by rw [size]; omega
  rcases all _ a o with ⟨q,k,_,b⟩|⟨r,u,k,h,b⟩
  · have bad : q ∈ ([] : List Nat) := reject_sound hv hz a t k b
    simp at bad
  · obtain ⟨l,j⟩ := endpoints 0 z (seed f)
    obtain ⟨rfl,rfl⟩ := Lift.unique m l j o (decode e 0 _) k b
    exact h

#print axioms necessary
#print axioms heads_needed
end Combined
end Audit592.SourceLanguage
