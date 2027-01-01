import CostLocal
import SourceLength
import CostP0
import CostP1
import CostP2
import CostP3
import CostP6
import CostP7
import CostP9
import CostP11
import CostP12
import CostP13
import CostP14
import CostP15
import CostP16
import CostP17
import CostP18
import CostP19

/-! 不假定来自某一步的残余。所有无法在 14 以内完成的词只有四类来源。 -/
namespace Audit592.Cost
open SourceLanguage SourceLanguage.Residual.Lift Coord
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def p5 : Pattern := ⟨0, [(true, 2), (true, 0), (false, 1), (false, 0), (true, 2), (true, 0)]⟩
def p8 : Pattern := ⟨0, [(true, 2), (true, 0), (false, 3), (true, 0), (false, 1), (true, 0)]⟩
def p10 : Pattern := ⟨0, [(true, 2), (true, 0), (false, 3), (true, 0), (false, 1)]⟩
def hot := [p4,p5,p8,p10]

theorem roster14 {z p} (m : Roster z p) : HeadD 14 z p ∨ z = 1 ∧ p ∈ hot := by
  rcases m with ⟨rfl,h⟩|⟨rfl,h⟩
  · simp only [heads11,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inl fun us a => enlarge (by decide) (bound0 us a)
    · exact .inl fun us a => enlarge (by decide) (bound1 us a)
    · exact .inl fun us a => enlarge (by decide) (bound2 us a)
    · exact .inl fun us a => enlarge (by decide) (bound3 us a)
    · exact .inr ⟨rfl,by decide +kernel⟩
    · exact .inr ⟨rfl,by decide +kernel⟩
    · exact .inl fun us a => enlarge (by decide) (bound6 us a)
    · exact .inl fun us a => enlarge (by decide) (bound7 us a)
    · exact .inr ⟨rfl,by decide +kernel⟩
    · exact .inl fun us a => enlarge (by decide) (bound9 us a)
    · exact .inr ⟨rfl,by decide +kernel⟩
    · exact .inl fun us a => enlarge (by decide) (bound11 us a)
  · simp only [heads12,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inl fun us a => enlarge (by decide) (bound12 us a)
    · exact .inl fun us a => enlarge (by decide) (bound13 us a)
    · exact .inl fun us a => enlarge (by decide) (bound14 us a)
    · exact .inl fun us a => enlarge (by decide) (bound15 us a)
    · exact .inl fun us a => enlarge (by decide) (bound16 us a)
    · exact .inl fun us a => enlarge (by decide) (bound17 us a)
    · exact .inl fun us a => enlarge (by decide) (bound18 us a)
    · exact .inl fun us a => enlarge (by decide) (bound19 us a)

theorem read_shape {w p} (h : Reads 1 p w) :
    w.head? = some 1 ∧ w.getLast? = some 1 ∧ minimum false true (seed p) ≤ w.length := by
  have aux {u} (a : Product [p] 1 1 u) :
      u.head? = some 1 ∧ u.getLast? = some 1 ∧ minimum false true (seed p) ≤ u.length := by
    obtain ⟨l,r,_⟩ := a.trace
    obtain ⟨q,m,us,rfl,d⟩ := a
    obtain rfl := List.mem_singleton.mp m
    exact ⟨l,r,(domain_bound d).1⟩
  rcases h with h|h
  · exact aux h
  · obtain ⟨u,v,n⟩ := aux h
    exact ⟨by simpa using v,by simpa using u,by simpa using n⟩

theorem necessary15 {w} (hw : Word w) (no : ¬Feasible 14 w) :
    w.head? = some 1 ∧ w.getLast? = some 1 ∧
    ∃ p ∈ hot, Reads 1 p w ∧ minimum false true (seed p) ≤ w.length ∧
      ∀ r q, Roster r q → Reads r q w → r = 1 ∧ q = p := by
  have low : ¬Feasible 11 w := by
    rintro ⟨xs,v,l⟩
    exact no ⟨xs,v,by omega⟩
  obtain ⟨z,p,m,a,k⟩ := high_unique hw low
  rcases roster14 m with b|⟨rfl,h⟩
  · exact False.elim (no (feasible_of_cover hw (head_reads b a)))
  obtain ⟨f,l,n⟩ := read_shape a
  exact ⟨f,l,p,h,a,n,k⟩

theorem non11 {w} (hw : Word w) (ne : ¬(w.head? = some 1 ∧ w.getLast? = some 1)) :
    Feasible 14 w := by
  apply Classical.byContradiction
  intro no
  obtain ⟨a,b,_⟩ := necessary15 hw no
  exact ne ⟨a,b⟩

theorem four_or_long {w} (hw : Word w) (no : ¬Feasible 14 w) :
    (Reads 1 p4 w ∧ 11 ≤ w.length) ∨ (Reads 1 p5 w ∧ 15 ≤ w.length) ∨
    (Reads 1 p8 w ∧ 17 ≤ w.length) ∨ (Reads 1 p10 w ∧ 15 ≤ w.length) := by
  obtain ⟨_,_,p,h,a,b,_⟩ := necessary15 hw no
  simp only [hot,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact .inl ⟨a,b⟩
  · exact .inr (.inl ⟨a,b⟩)
  · exact .inr (.inr (.inl ⟨a,b⟩))
  · exact .inr (.inr (.inr ⟨a,b⟩))

#print axioms roster14
#print axioms necessary15
#print axioms non11
#print axioms four_or_long
end Audit592.Cost
