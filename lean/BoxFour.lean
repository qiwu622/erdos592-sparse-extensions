import BoxComplete
import RayCount

/-! 批量最坏词都在同一个正向产品中。四个标记固定在第 19、44、64、91
个位置（从零起）。只有第五列变化，插入的每个块均为该列的一个环。 -/
namespace Audit592.Box.Four
open SourceLanguage Coord Coord.Ray.Blocks Build

def pat : Pattern := ⟨0,[(true,0),(false,1),(false,0),(true,2)]⟩
def u := word141.take 19
def v := (word141.drop 20).take 24
def w := (word141.drop 45).take 19
def x := (word141.drop 65).take 26
def y := (word141.drop 92).take 41
def z := word141.drop 133
def lastCol : Column := ⟨false,true,none,some 1,2⟩

variable {s : Text} {b : Bool}

theorem breaks (s : Text) :
    make s = ([u,v,w,x,y ++ (blocks s).reverse ++ z].intersperse [3]).flatten := by
  have a : (word141.reverse.take 8).reverse = z := by decide +kernel
  have f : (word141.reverse.drop 8).reverse =
      u ++ 3 :: (v ++ 3 :: (w ++ 3 :: (x ++ 3 :: y))) := by decide +kernel
  rw [make,List.reverse_append,List.reverse_append,a,f]
  simp only [List.intersperse_cons_cons,List.intersperse_singleton,List.flatten_cons,
    List.flatten_nil,List.append_nil,List.append_assoc,List.cons_append,List.nil_append]

theorem loop (c : Code b s) :
    Alphabet (blocks s).reverse ∧
      List.foldl (source lastCol).next 5 (blocks s).reverse = 5 := by
  induction c with
  | stop => exact ⟨by simp [blocks,Alphabet],rfl⟩
  | @more a b s h _ ih =>
    have step : Alphabet [a,1] ∧ List.foldl (source lastCol).next 5 [a,1] = 5 := by
      rcases h with rfl|⟨rfl,_⟩|rfl <;> unfold Alphabet <;> decide +kernel
    have id : (blocks (a::s)).reverse = (blocks s).reverse ++ [a,1] := by
      simp [blocks,pair]
    rw [id,List.foldl_append,ih.2]
    exact ⟨fun j m => (List.mem_append.mp m).elim (ih.1 j) (step.1 j),step.2⟩

theorem final_factor (c : Code b s) :
    lastCol.holds (y ++ (blocks s).reverse ++ z) := by
  obtain ⟨a,l⟩ := loop c
  apply Build.holds
  · have e : Alphabet y ∧ Alphabet z := by unfold Alphabet; decide +kernel
    intro i h
    rcases List.mem_append.mp h with m|m
    · exact (List.mem_append.mp m).elim (e.1 _) (a _)
    exact e.2 _ m
  have h : place (source lastCol) y = 5 := by decide +kernel
  rw [arrival,place,List.foldl_append,List.foldl_append]
  unfold place at h
  rw [h,l]
  decide +kernel

theorem member (c : Code b s) : Product [pat] 1 1 (make s) := by
  refine ⟨pat,List.mem_cons_self,_,(breaks s).symm,?_⟩
  refine .cut ?_ (.cut ?_ (.cut ?_ (.cut ?_ (.last (final_factor c)))))
  all_goals
    apply Build.holds (c:=⟨_,_,_,_,_⟩)
    · unfold Alphabet; decide +kernel
    · decide +kernel

theorem contains {n : Nat} {a : Text} (h : a ∈ batch n) : Product [pat] 1 1 a := by
  obtain ⟨s,e,rfl⟩ := List.mem_map.mp h
  exact member (mem_code.mp e).2

theorem listed : (1,pat) ∈ headers := by decide +kernel

end Audit592.Box.Four
#print axioms Audit592.Box.Four.contains
