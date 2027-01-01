import DirectCriterion

/-! 固定的 50 个直接域和 20 个产品头中，按集合计数的全部极小解。 -/
namespace Audit592.SourceLanguage.Combined
open Residual Residual.Lift
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

def pick : List (List Nat) → List (List Nat)
  | [] => [[]]
  | g::gs => g.flatMap fun x => (pick gs).map (x :: ·)

theorem pick_iff (gs : List (List Nat)) (d : Nat → Prop) :
    (∀ g ∈ gs, ∃ q ∈ g, d q) ↔ ∃ l ∈ pick gs, ∀ q ∈ l, d q := by
  induction gs with
  | nil => simp [pick]
  | cons g gs ih =>
    constructor
    · intro h
      obtain ⟨q,m,n⟩ := h g List.mem_cons_self
      obtain ⟨l,u,f⟩ := ih.mp (fun a k => h a (List.mem_cons_of_mem _ k))
      refine ⟨q::l,List.mem_flatMap.mpr ⟨q,m,List.mem_map.mpr ⟨l,u,rfl⟩⟩,?_⟩
      simpa using And.intro n f
    · rintro ⟨l,m,h⟩
      obtain ⟨q,k,a⟩ := List.mem_flatMap.mp m
      obtain ⟨t,b,rfl⟩ := List.mem_map.mp a
      have f := ih.mpr ⟨t,b,fun r i => h r (List.mem_cons_of_mem _ i)⟩
      intro s hs
      rcases List.mem_cons.mp hs with rfl|i
      · exact ⟨q,k,h q List.mem_cons_self⟩
      · exact f s i

theorem enumeration : ∀ l ∈ pick groups, ∃ s ∈ choices, ∀ q ∈ s, q ∈ l := by decide +kernel

theorem legal : ∀ s ∈ choices, ∀ g ∈ groups, ∃ q ∈ g, q ∈ s := by decide +kernel

theorem statistics : catalog.Nodup ∧ catalog.length = 50 ∧ keys.Nodup ∧ keys.length = 20 ∧
    choices.Nodup ∧ choices.length = 8 ∧ ∀ s ∈ choices,
      s.Nodup ∧ s.length = 39 ∧ (∀ q ∈ s, q ∈ catalog) := by decide +kernel

theorem antichain : ∀ s ∈ choices, ∀ t ∈ choices, (∀ q ∈ s, q ∈ t) → s = t := by decide +kernel

theorem choices_iff (d : Nat → Prop) : Meets d ↔ ∃ s ∈ choices, ∀ q ∈ s, d q := by
  constructor
  · intro m
    obtain ⟨l,h,f⟩ := (pick_iff groups d).mp m
    obtain ⟨s,k,a⟩ := enumeration l h
    exact ⟨s,k,fun q v => f q (a q v)⟩
  · rintro ⟨s,k,a⟩ g m
    obtain ⟨q,h,f⟩ := legal s k g m
    exact ⟨q,h,a q f⟩

abbrev HeadsList := List (Nat × Pattern)
def Selection (jump : Nat → Nat → Nat) (s : List Nat) (t : HeadsList) :=
  Total jump catalog (· ∈ s) (fun z p => (z,p) ∈ t)

def Minimal (jump : Nat → Nat → Nat) (s : List Nat) (t : HeadsList) :=
  Selection jump s t ∧ ∀ a b, a ⊆ s → b ⊆ t → Selection jump a b → s ⊆ a ∧ t ⊆ b

variable {v : Window} {jump : Nat → Nat → Nat} (hv : Faithful v jump) (c : Checks v)
include hv c

theorem select_iff (s : List Nat) (t : HeadsList) :
    Selection jump s t ↔ (∃ a ∈ choices, a ⊆ s) ∧ keys ⊆ t := by
  unfold Selection
  rw [criterion hv c, choices_iff]
  constructor
  · rintro ⟨⟨a,m,h⟩,k⟩
    exact ⟨⟨a,m,fun {_} u => h _ u⟩,fun {x} u => k x.1 x.2 (keys_iff.mp u)⟩
  · rintro ⟨⟨a,m,h⟩,k⟩
    exact ⟨⟨a,m,fun _ u => h u⟩,fun _ _ u => k (keys_iff.mpr u)⟩

theorem lower_bound {s : List Nat} {t : HeadsList} (h : Selection jump s t) :
    39 ≤ s.length ∧ 20 ≤ t.length ∧ 59 ≤ s.length + t.length := by
  obtain ⟨⟨a,m,k⟩,l⟩ := (select_iff hv c s t).mp h
  obtain ⟨_,_,n,r,_,_,f⟩ := statistics
  obtain ⟨d,b,_⟩ := f a m
  have h1 := d.length_le_of_subset k
  have h2 := n.length_le_of_subset l
  omega

theorem minimal_iff (s : List Nat) (t : HeadsList) :
    Minimal jump s t ↔ (∃ a ∈ choices, a ⊆ s ∧ s ⊆ a) ∧ keys ⊆ t ∧ t ⊆ keys := by
  constructor
  · rintro ⟨h,f⟩
    obtain ⟨⟨a,m,i⟩,k⟩ := (select_iff hv c _ _).mp h
    obtain ⟨u,w⟩ := f a keys i k ((select_iff hv c _ _).mpr ⟨⟨a,m,List.Subset.refl _⟩,List.Subset.refl _⟩)
    exact ⟨⟨a,m,i,u⟩,k,w⟩
  · rintro ⟨⟨a,m,i,j⟩,k,l⟩
    refine ⟨(select_iff hv c _ _).mpr ⟨⟨a,m,i⟩,k⟩,?_⟩
    intro u w e _ h
    obtain ⟨⟨b,n,f⟩,g⟩ := (select_iff hv c _ _).mp h
    have eq := antichain b n a m (fun _ z => j (e (f z)))
    subst b
    exact ⟨j.trans f,l.trans g⟩

theorem attains {a} (m : a ∈ choices) :
    Minimal jump a keys ∧ a.length + keys.length = 59 := by
  obtain ⟨_,_,_,r,_,_,f⟩ := statistics
  exact ⟨(minimal_iff hv c _ _).mpr ⟨⟨a,m,List.Subset.refl _,List.Subset.refl _⟩,
    List.Subset.refl _,List.Subset.refl _⟩,by rw [(f a m).2.1,r]⟩

#print axioms statistics
#print axioms minimal_iff
#print axioms lower_bound
#print axioms attains
end Audit592.SourceLanguage.Combined
