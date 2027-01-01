import DirectWitness
import DirectCombinedData

namespace Audit592.SourceLanguage.Combined
open Residual Residual.Lift
set_option maxHeartbeats 0
set_option maxRecDepth 65536

structure Checks (v : Window) : Prop where
  zero : v.sink
  upper : Combined.verify v proofRows (catalog.take 41)
  first : mirror0.check v 24 28
  second : mirror1.check v 136 168
  third : includes v inc 354 2762
  lower : tests.all (test v catalog)
  seeds : keys.all (seedTest v catalog)

def Replaces (q r : Nat) :=
  q = r ∨ (q = 24 ∧ r = 28) ∨ (q = 28 ∧ r = 24) ∨
  (q = 136 ∧ r = 168) ∨ (q = 168 ∧ r = 136) ∨ (q = 354 ∧ r = 2762)

instance (q r : Nat) : Decidable (Replaces q r) := by unfold Replaces; infer_instance

theorem table : ∀ q ∈ catalog.take 41, ∃ g ∈ groups, ∀ r ∈ g, r ∈ catalog ∧ Replaces q r := by
  decide +kernel

variable {v : Window} {jump : Nat → Nat → Nat} {w : List Nat} {a b : Nat}

theorem flip_hit (hv : Faithful v jump) {m : Mirror} (ok : m.check v a b)
    (ha : Alphabet w) : Hit jump a w ↔ Hit jump b w := by
  unfold Hit
  rw [mirror_sound hv ok ha,mirror_sound hv ok (rev_alpha ha),List.reverse_reverse,or_comm]

theorem replace_hit (hv : Faithful v jump) (c : Checks v) (ha : Alphabet w)
    (rel : Replaces a b) (h : Hit jump a w) : Hit jump b w := by
  rcases rel with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h
  · exact (flip_hit hv c.first ha).mp h
  · exact (flip_hit hv c.first ha).mpr h
  · exact (flip_hit hv c.second ha).mp h
  · exact (flip_hit hv c.second ha).mpr h
  · exact h.imp (includes_sound hv c.third ha) (includes_sound hv c.third (rev_alpha ha))

def Meets (d : Nat → Prop) := ∀ g ∈ groups, ∃ q ∈ g, d q

theorem criterion (hv : Faithful v jump) (c : Checks v) (d : Nat → Prop)
    (p : Nat → Pattern → Prop) :
    Total jump catalog d p ↔ Meets d ∧ ∀ z f, Roster z f → p z f := by
  constructor
  · intro h
    refine ⟨?_,fun _ _ m => heads_needed hv c.zero h c.seeds m⟩
    intro g hg
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hg
    exact necessary hv c.zero h (List.all_eq_true.mp c.lower t ht)
  rintro ⟨hd,hp⟩ u ha ho
  have direct {q} (hq : q ∈ catalog.take 41) (hit : Hit jump q u) :
      ∃ r ∈ catalog, d r ∧ Hit jump r u := by
    obtain ⟨g,m,k⟩ := table q hq
    obtain ⟨r,i,f⟩ := hd g m
    exact ⟨r,(k r i).1,f,replace_hit hv c ha (k r i).2 hit⟩
  rcases Combined.cover hv c.upper ha ho with ⟨q,m,h⟩|l
  · exact .inl (direct m (.inl h))
  rcases Combined.cover hv c.upper (rev_alpha ha) (by simpa using ho) with ⟨q,m,h⟩|r
  · exact .inl (direct m (.inr h))
  right
  have split {x} (t : Handled x) : ∃ z f, Roster z f ∧ Product [f] 1 z x := by
    rcases t with ⟨f,m,k⟩|⟨f,m,k⟩
    · exact ⟨1,f,.inl ⟨rfl,m⟩,f,List.mem_cons_self,k⟩
    · exact ⟨2,f,.inr ⟨rfl,m⟩,f,List.mem_cons_self,k⟩
  rcases reduce l r with t|t
  · obtain ⟨z,f,m,k⟩ := split t
    exact ⟨z,f,m,hp z f m,.inl k⟩
  · obtain ⟨z,f,m,k⟩ := split t
    exact ⟨z,f,m,hp z f m,.inr k⟩

#print axioms criterion
end Audit592.SourceLanguage.Combined
