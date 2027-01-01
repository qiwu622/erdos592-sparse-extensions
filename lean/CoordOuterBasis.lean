import CoordOuterFilter

/-! 精确求解剩余目录。已经能用间隔构造或偶位上界解决的词一概不要求命中。 -/
namespace Audit592.SourceLanguage.OuterReduce
open Combined Residual Residual.Lift Coord.Threshold Coord.Corner Coord.Corner.Pass
open Coord.Corner.Outer GapReduce
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false
variable {w s : List Nat} {t : HeadsList} {v : Window} {jump : Nat → Nat → Nat}

def kept : List Nat := remain.drop 3

def Need (jump : Nat → Nat → Nat) (s : List Nat) (t : HeadsList) :=
  ∀ w, WordOK w → ¬ Solo w 3 → ¬ EvenTwo w →
    (∃ q ∈ catalog, q ∈ s ∧ Hit jump q w) ∨ CoveredBy (fun z p => (z,p) ∈ t) w

theorem shape : kept.length=28 ∧ kept.Nodup ∧ kept ⊆ catalog ∧ remain ⊆ removed ++ kept :=
  by decide +kernel

theorem exclusive : ∀ q ∈ kept, ∃ u ∈ samplesD, u.1=[q] ∧ sees false u.2 = true :=
  by decide +kernel

theorem mix_seeds : keys.all (fun k => sees false (encode 0 k.1 (seed k.2))) = true :=
  by decide +kernel

theorem sufficient (hv : Faithful v jump) (c : Checks v) (z : Verified v) (st : Stable v)
    (h : kept ⊆ s) (g : keys ⊆ t) : Need jump s t := by
  intro w hw no mix
  rcases (basis_iff hv c z remain t).mpr ⟨.inl (List.Subset.refl _),g⟩ w hw no with
    ⟨q,a,m,k⟩ | f
  · rcases List.mem_append.mp (shape.2.2.2 m) with r|r
    · exact (mix (eliminated hv c.zero st hw r k)).elim
    exact .inl ⟨q,a,h r,k⟩
  exact .inr f

theorem need_direct (hv : Faithful v jump) (sink : v.sink) (c : Verified v)
    (all : Need jump s t) : kept ⊆ s := by
  intro q m
  obtain ⟨u,mem,eq,y⟩ := exclusive q m
  have ok := List.all_eq_true.mp c.data u mem
  simp only [testD,test,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at ok
  obtain ⟨hardU,⟨⟨⟨o,k⟩,l⟩,r⟩,e⟩ := ok
  have a : Alphabet u.2 := fun x hx => of_decide_eq_true (List.all_eq_true.mp k x hx)
  have hw : WordOK u.2 := ⟨o,a⟩
  have ex : ¬ EvenTwo u.2 := by rw [odd_only hw,y]; decide
  rcases all _ hw ((reject_iff hw).mp hardU) ex with ⟨j,b,d,h⟩ | ⟨_,_,b,_,h|h⟩
  · have p := reject_sound hv sink a e b h
    rw [eq,List.mem_singleton] at p
    exact p ▸ d
  · rw [possible_of b h] at l; contradiction
  rw [possible_of b h] at r; contradiction

theorem need_heads (hv : Faithful v jump) (sink : v.sink)
    (seeds : keys.all (seedTest v catalog))
    (all : Need jump s t) : keys ⊆ t := by
  rintro ⟨z,p⟩ k
  have m := keys_iff.mp k
  have h := List.all_eq_true.mp hard_keys _ k
  have e := (private_spec m).1
  have a := alphabet e 0 (seed p)
  have o : (encode 0 z (seed p)).length % 2 = 1 := by rw [size]; omega
  have hw : WordOK (encode 0 z (seed p)) := ⟨o,a⟩
  have y : sees false (encode 0 z (seed p)) = true := List.all_eq_true.mp mix_seeds _ k
  have ex : ¬ EvenTwo (encode 0 z (seed p)) := by rw [odd_only hw,y]; decide
  rcases all _ hw ((reject_iff hw).mp h) ex with ⟨q,u,_,b⟩|⟨r,f,g,j,b⟩
  · have bad : q ∈ ([] : List Nat) := reject_sound hv sink a
      (List.all_eq_true.mp seeds _ k) u b
    simp at bad
  obtain ⟨l,y'⟩ := endpoints 0 z (seed p)
  obtain ⟨rfl,rfl⟩ := Lift.unique m l y' o (decode e 0 _) g b
  exact j

theorem selection (hv : Faithful v jump) (c : Checks v) (z : Verified v) (st : Stable v)
    (s : List Nat) (t : HeadsList) : Need jump s t ↔ kept ⊆ s ∧ keys ⊆ t :=
  ⟨fun k => ⟨need_direct hv c.zero z k,need_heads hv c.zero c.seeds k⟩,
    fun k => sufficient hv c z st k.1 k.2⟩

theorem minimum (hv : Faithful v jump) (c : Checks v) (z : Verified v) (st : Stable v) :
    Need jump kept keys ∧ kept.length+keys.length=48 ∧
    ∀ s t, Need jump s t → 28 ≤ s.length ∧ 20 ≤ t.length ∧ 48 ≤ s.length+t.length := by
  obtain ⟨a,b,_⟩ := shape
  obtain ⟨_,_,f,g,_⟩ := statistics
  refine ⟨sufficient hv c z st (List.Subset.refl _) (List.Subset.refl _), by omega, ?_⟩
  intro s t k
  obtain ⟨h,l⟩ := (selection hv c z st s t).mp k
  have := b.length_le_of_subset h
  have := f.length_le_of_subset l
  omega

end Audit592.SourceLanguage.OuterReduce
#print axioms Audit592.SourceLanguage.OuterReduce.selection
#print axioms Audit592.SourceLanguage.OuterReduce.minimum
