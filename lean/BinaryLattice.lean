import BinaryWitnesses

/-! 上闭和下闭集合的精确对偶。证明对任意列表成立，顺序和重复不影响结论。 -/
namespace Audit592.Codes.Binary

abbrev Family := List (List Comparison)

def ContainsMin (ms : Family) (S : List Comparison) := ∃ m ∈ ms, m ⊆ S

def FitsMax (Ms : Family) (S : List Comparison) := ∃ M ∈ Ms, S ⊆ M

def gaps (t : Template) (Ms : Family) : Family :=
  Ms.map fun M => t.tests.filter fun c => c ∉ M

theorem fits_iff_avoids {t : Template} {S : List Comparison} (sub : S ⊆ t.tests) (Ms : Family) :
    FitsMax Ms S ↔ ∃ g ∈ gaps t Ms, ∀ c ∈ g, c ∉ S := by
  unfold FitsMax gaps
  constructor
  · rintro ⟨M,hm,hs⟩
    refine ⟨_, List.mem_map_of_mem (f := fun M : List Comparison =>
      t.tests.filter fun c => c ∉ M) hm, ?_⟩
    intro c hc h
    exact (of_decide_eq_true (List.mem_filter.mp hc).2) (hs h)
  · rintro ⟨g,hg,ha⟩
    obtain ⟨M,hm,rfl⟩ := List.mem_map.mp hg
    refine ⟨M,hm,?_⟩
    intro c hc
    apply Classical.byContradiction
    intro hn
    exact ha _ (List.mem_filter.mpr ⟨sub hc, decide_eq_true hn⟩) hc

set_option maxHeartbeats 600000

theorem dual1 {S : List Comparison} (sub : S ⊆ t1.tests) :
    FitsMax maxima1 S ↔ ¬ ContainsMin minima1 S := by
  have eq : gaps t1 maxima1 = [[(18,16)],[(14,18)],[(11,15),(13,15)],[(11,13)],
            [(9,5),(9,7)],[(7,5),(9,5)],[(6,2)],[(2,4)]] := by decide +kernel
  rw [fits_iff_avoids sub, eq]
  simp [ContainsMin, minima1, List.cons_subset]
  grind only

theorem dual2 {S : List Comparison} (sub : S ⊆ t2.tests) :
    FitsMax maxima2 S ↔ ¬ ContainsMin minima2 S := by
  have eq : gaps t2 maxima2 = [[(13,15)],[(9,13)],[(9,3),(9,5)],[(5,3)]] := by decide +kernel
  rw [fits_iff_avoids sub, eq]
  simp [ContainsMin, minima2, List.cons_subset]
  grind only

theorem dual3 {S : List Comparison} (sub : S ⊆ t3.tests) :
    FitsMax maxima3 S ↔ ¬ ContainsMin minima3 S := by
  have eq : gaps t3 maxima3 = [[(26,22),(26,24)],[(24,22),(26,22)],[(17,15)],[(12,26)],
            [(6,12),(10,12)],[(10,6)]] := by decide +kernel
  rw [fits_iff_avoids sub, eq]
  simp [ContainsMin, minima3, List.cons_subset]
  grind only

theorem dual4 {S : List Comparison} (_ : S ⊆ t4.tests) :
    FitsMax maxima4 S ↔ ¬ ContainsMin minima4 S := by
  simp [FitsMax, maxima4, ContainsMin, minima4]

theorem FitsMax.realize {t : Template} {S : List Comparison} {Ms : Family} {lo : Nat}
    (h : FitsMax Ms S) (hit : ∀ x ∈ Ms, Exact t x lo) : Triangle t S lo := by
  obtain ⟨_,hm,hs⟩ := h
  exact (hit _ hm).triangle hs

theorem realize1 {S : List Comparison} (sub : S ⊆ t1.tests) (ok : ¬ ContainsMin minima1 S)
    (lo : Nat) : Triangle t1 S lo := ((dual1 sub).mpr ok).realize (attain1 lo)

theorem realize2 {S : List Comparison} (sub : S ⊆ t2.tests) (ok : ¬ ContainsMin minima2 S)
    (lo : Nat) : Triangle t2 S lo := ((dual2 sub).mpr ok).realize (attain2 lo)

theorem realize3 {S : List Comparison} (sub : S ⊆ t3.tests) (ok : ¬ ContainsMin minima3 S)
    (lo : Nat) : Triangle t3 S lo := ((dual3 sub).mpr ok).realize (attain3 lo)

end Audit592.Codes.Binary
#print axioms Audit592.Codes.Binary.realize1
#print axioms Audit592.Codes.Binary.realize2
#print axioms Audit592.Codes.Binary.realize3
#print axioms Audit592.Codes.Binary.dual4
