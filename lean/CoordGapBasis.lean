import CoordGapData

/-! 去掉所有代价至多三的词后，在固定的 50 个直接域和 20 个产品头中，
恰有两种极小覆盖，均为 31 个直接域与全部 20 个头。 -/
namespace Audit592.SourceLanguage.GapReduce
open Combined Residual Residual.Lift Coord.Threshold Coord.Corner Coord.Corner.Pass
variable {v : Window} {jump : Nat → Nat → Nat} {w s : List Nat} {t : HeadsList}

def Basis (jump : Nat → Nat → Nat) (s : List Nat) (t : HeadsList) :=
  ∀ w, WordOK w → ¬Solo w 3 →
    (∃ q ∈ catalog, q ∈ s ∧ Hit jump q w) ∨ CoveredBy (fun z p => (z,p) ∈ t) w

theorem no_run (hv : Faithful v jump) (sink : v.sink) (c : Verified v)
    (hw : WordOK w) (h : hard w = true) {q : Nat} (m : q ∈ gone) :
    runDFA jump q w ≠ true := by
  obtain ⟨a,x,y,b,f,l⟩ := endpoints_of hw
  have head : w.head?=some a := by rw [f]; rfl
  have last : w.getLast?=some b := by rw [l]; simp
  obtain ⟨e,k,_⟩ := hard_ends hw h f l
  rcases e with rfl|rfl <;> rcases k with rfl|rfl
  · exact excludes hv sink c.t11 m hw h head last
  · exact excludes hv sink c.t12 m hw h head last
  · exact excludes hv sink c.t21 m hw h head last
  · exact excludes hv sink c.t22 m hw h head last

theorem shrink (hv : Faithful v jump) (sink : v.sink) (c : Verified v)
    (old : Selection jump (gone++s) t) : Basis jump s t := by
  intro w hw no
  have h := (reject_iff hw).mpr no
  rcases old w hw.2 hw.1 with ⟨q,m,n,j⟩|z
  · rcases List.mem_append.mp n with g|g
    · obtain j|j := j
      · exact (no_run hv sink c hw h g j).elim
      exact (no_run hv sink c (by simpa [WordOK] using hw) (hard_rev hw h) g j).elim
    exact .inl ⟨q,m,g,j⟩
  exact .inr z

theorem force_direct (hv : Faithful v jump) (sink : v.sink) (c : Verified v)
    (all : Basis jump s t) : remain ⊆ s ∨ other ⊆ s := by
  have meet : ∀ g ∈ samplesD.map Prod.fst, ∃ q ∈ g, q ∈ s := by
    intro g mg
    obtain ⟨u,m,rfl⟩ := List.mem_map.mp mg
    have ok := List.all_eq_true.mp c.data u m
    simp only [testD,test,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at ok
    obtain ⟨hardU,⟨⟨⟨o,k⟩,l⟩,r⟩,e⟩ := ok
    have a : Alphabet u.2 := fun x hx => of_decide_eq_true (List.all_eq_true.mp k x hx)
    have hw : WordOK u.2 := ⟨o,a⟩
    rcases all _ hw ((reject_iff hw).mp hardU) with ⟨q,b,d,h⟩|⟨z,f,b,_,h|h⟩
    · exact ⟨q,reject_sound hv sink a e b h,d⟩
    · rw [possible_of b h] at l; contradiction
    rw [possible_of b h] at r; contradiction
  obtain ⟨l,m,h⟩ := (pick_iff _ (· ∈ s)).mp meet
  exact (forced l m).imp (fun k _ i => h _ (k i)) (fun k _ i => h _ (k i))

theorem force_heads (hv : Faithful v jump) (c : Checks v)
    (all : Basis jump s t) : keys ⊆ t := by
  rintro ⟨z,p⟩ k
  have m := keys_iff.mp k
  have h := List.all_eq_true.mp hard_keys _ k
  have e := (private_spec m).1
  have a := alphabet e 0 (seed p)
  have o : (encode 0 z (seed p)).length % 2 = 1 := by rw [size]; omega
  have hw : WordOK (encode 0 z (seed p)) := ⟨o,a⟩
  rcases all _ hw ((reject_iff hw).mp h) with ⟨q,u,_,b⟩|⟨r,f,g,j,b⟩
  · have bad : q ∈ ([] : List Nat) := reject_sound hv c.zero a
      (List.all_eq_true.mp c.seeds _ k) u b
    simp at bad
  obtain ⟨l,y⟩ := endpoints 0 z (seed p)
  obtain ⟨rfl,rfl⟩ := Lift.unique m l y o (decode e 0 _) g b
  exact j

theorem basis_iff (hv : Faithful v jump) (c : Checks v) (z : Verified v)
    (s : List Nat) (t : HeadsList) :
    Basis jump s t ↔ (remain ⊆ s ∨ other ⊆ s) ∧ keys ⊆ t := by
  constructor
  · intro b
    exact ⟨force_direct hv c.zero z b,force_heads hv c b⟩
  rintro ⟨h,k⟩
  apply shrink hv c.zero z
  rw [select_iff hv c]
  refine ⟨?_,k⟩
  obtain ⟨_,_,_,_,_,_,_,x,y⟩ := sizes
  rcases h with g|g
  · obtain ⟨d,m,u⟩ := x
    exact ⟨d,m,u.trans (fun {_} i => List.mem_append.mpr ((List.mem_append.mp i).imp_right (fun t => g t)))⟩
  obtain ⟨d,m,u⟩ := y
  exact ⟨d,m,u.trans (fun {_} i => List.mem_append.mpr ((List.mem_append.mp i).imp_right (fun t => g t)))⟩

theorem minimum (hv : Faithful v jump) (c : Checks v) (z : Verified v) :
    (∀ s t, Basis jump s t → 31 ≤ s.length ∧ 20 ≤ t.length ∧ 51 ≤ s.length+t.length) ∧
    Basis jump remain keys ∧ Basis jump other keys ∧ remain.length+keys.length=51 ∧
    other.length+keys.length=51 := by
  obtain ⟨a,b,d,e,_⟩ := sizes
  obtain ⟨_,_,f,g,_⟩ := statistics
  refine ⟨?_,(basis_iff hv c z _ _).mpr ⟨.inl (List.Subset.refl _),List.Subset.refl _⟩,
    (basis_iff hv c z _ _).mpr ⟨.inr (List.Subset.refl _),List.Subset.refl _⟩,by omega,by omega⟩
  intro s t ok
  obtain ⟨k,p⟩ := (basis_iff hv c z _ _).mp ok
  have := f.length_le_of_subset p
  rcases k with l|l
  · have := b.length_le_of_subset l
    omega
  have := e.length_le_of_subset l
  omega

end Audit592.SourceLanguage.GapReduce
#print axioms Audit592.SourceLanguage.GapReduce.basis_iff
#print axioms Audit592.SourceLanguage.GapReduce.minimum
