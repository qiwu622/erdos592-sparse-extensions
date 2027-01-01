import BinaryLattice
import CodeViews

/-! 极小排除集在真实整数词中强制成立的比较。 -/
namespace Audit592.Codes

theorem looks.role_at {t : Template} {e : Edge} {v : View} (h : looks t e v = true)
    (i : Nat) (iv : i < v.length) : v[i].1 = (roles e t.size)[i]'(by
      rw [roles_length, ← looks.length_eq h]; exact iv) := by
  have q := get_by_eq (looks.roles_eq h) rfl (by simpa using iv) (by simpa [roles_length, ← looks.length_eq h] using iv)
  simpa only [List.getElem_map] using q

theorem EdgeRead.forceAt {u : Actor → Tree} {lo : Nat} {vs : Views} {e : Edge} {t : Template}
    (o : Observed lo u vs) (r : EdgeRead u e (vs e)) (l : looks t e (vs e) = true)
    (i j k : Nat) (li : 2 ≤ i) (ij : i < j) (jk : j < k) (rk : k+2 < 2*t.size+1)
    (a : (roles e t.size)[i]'(by rw [roles_length]; omega) =
         (roles e t.size)[j]'(by rw [roles_length]; omega))
    (b : (roles e t.size)[j]'(by rw [roles_length]; omega) =
         (roles e t.size)[k]'(by rw [roles_length]; omega))
    (c : t.bands[i-2]? = t.bands[j-2]?) (d : t.bands[j-2]? = t.bands[k-2]?) :
    (Beats (r.point j) (r.point k) → Beats (r.point i) (r.point k)) ∧
    (Beats (r.point k) (r.point i) → Beats (r.point k) (r.point j)) := by
  have ln := looks.length_eq l
  have hb := congrArg List.length (looks.parts l)
  simp only [List.length_map,List.length_take,List.length_drop] at hb
  have x := looks.tier_eq l i li (by omega)
  have y := looks.tier_eq l j (by omega) (by omega)
  have z := looks.tier_eq l k (by omega) (by omega)
  apply r.force o i j k ij jk (by omega)
  · rw [looks.role_at l, looks.role_at l]; exact a
  · rw [looks.role_at l, looks.role_at l]; exact b
  · rw [x,y]
    apply Option.some.inj
    simpa only [List.getElem?_eq_getElem (by omega : i-2 < t.bands.length),
      List.getElem?_eq_getElem (by omega : j-2 < t.bands.length)] using c
  · rw [y,z]
    apply Option.some.inj
    simpa only [List.getElem?_eq_getElem (by omega : j-2 < t.bands.length),
      List.getElem?_eq_getElem (by omega : k-2 < t.bands.length)] using d

namespace Binary

def sufficient1 : List Comparison := [(2,4),(6,2),(9,5),(9,7),(11,13),(11,15),(14,18),(18,16)]
def sufficient2 : List Comparison := [(5,3),(9,3),(9,5),(9,13),(9,15),(13,15)]
def sufficient3 : List Comparison := [(10,6),(10,12),(12,22),(12,24),(12,26),(17,15),(26,22),(26,24)]

def Priorities (point : Nat → Entry) (xs : List Comparison) : Prop :=
  ∀ c ∈ xs, Beats (point c.1) (point c.2)

theorem priorities_cons {p : Nat → Entry} {i j : Nat} {xs : List Comparison} :
    Priorities p ((i,j)::xs) ↔ Beats (p i) (p j) ∧ Priorities p xs := by
  simp only [Priorities, List.mem_cons, forall_eq_or_imp]

theorem priorities_nil {p : Nat → Entry} : Priorities p [] := by simp [Priorities]

theorem Priorities.ofAbove {u : Actor → Tree} {e : Edge} {v : View} (r : EdgeRead u e v)
    {S : List Comparison} (a : ∀ c ∈ S, above v c = true) : Priorities r.point S :=
  fun c m => r.beats c (a c m)

theorem Priorities.ofMin {p : Nat → Entry} {S : List Comparison} {ms : Family}
    (h : Priorities p S) (k : ContainsMin ms S) : ∃ m ∈ ms, Priorities p m := by
  obtain ⟨m, mem, sub⟩ := k
  exact ⟨m,mem,fun c hc => h c (sub hc)⟩

variable {u : Actor → Tree} {lo : Nat} {vs : Views} {e : Edge} {S : List Comparison}

theorem force1 (o : Observed lo u vs) (r : EdgeRead u e (vs e)) (l : looks t1 e (vs e) = true)
    (a : ∀ c ∈ S, above (vs e) c = true) (m : ContainsMin minima1 S) : Priorities r.point sufficient1 := by
  have f := (r.forceAt o l 5 7 9 (by decide) (by decide) (by decide) (by decide)
    (by cases e <;> decide) (by cases e <;> decide) (by decide) (by decide)).2
  obtain ⟨m,hm,p⟩ := (Priorities.ofAbove r a).ofMin m
  simp only [minima1,List.mem_cons,List.not_mem_nil,or_false] at hm
  simp only [sufficient1,priorities_cons,priorities_nil,and_true]
  rcases hm with rfl|rfl|rfl|rfl <;>
    simp only [priorities_cons,priorities_nil,and_true] at p <;> grind only [Beats.trans]

theorem force2 (o : Observed lo u vs) (r : EdgeRead u e (vs e)) (l : looks t2 e (vs e) = true)
    (a : ∀ c ∈ S, above (vs e) c = true) (m : ContainsMin minima2 S) : Priorities r.point sufficient2 := by
  have f := (r.forceAt o l 3 5 9 (by decide) (by decide) (by decide) (by decide)
    (by cases e <;> decide) (by cases e <;> decide) (by decide) (by decide)).2
  obtain ⟨m,hm,p⟩ := (Priorities.ofAbove r a).ofMin m
  simp only [minima2,List.mem_cons,List.not_mem_nil,or_false] at hm
  simp only [sufficient2,priorities_cons,priorities_nil,and_true]
  rcases hm with rfl|rfl <;>
    simp only [priorities_cons,priorities_nil,and_true] at p <;> grind only [Beats.trans]

theorem force3 (o : Observed lo u vs) (r : EdgeRead u e (vs e)) (l : looks t3 e (vs e) = true)
    (a : ∀ c ∈ S, above (vs e) c = true) (m : ContainsMin minima3 S) : Priorities r.point sufficient3 := by
  have f := (r.forceAt o l 22 24 26 (by decide) (by decide) (by decide) (by decide)
    (by cases e <;> decide) (by cases e <;> decide) (by decide) (by decide)).2
  obtain ⟨m,hm,p⟩ := (Priorities.ofAbove r a).ofMin m
  simp only [minima3,List.mem_cons,List.not_mem_nil,or_false] at hm
  simp only [sufficient3,priorities_cons,priorities_nil,and_true]
  rcases hm with rfl|rfl|rfl|rfl <;>
    simp only [priorities_cons,priorities_nil,and_true] at p <;> grind only [Beats.trans]

end Binary
end Audit592.Codes
#print axioms Audit592.Codes.Binary.force1
#print axioms Audit592.Codes.Binary.force2
#print axioms Audit592.Codes.Binary.force3
