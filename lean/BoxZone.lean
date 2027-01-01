import BoxSteps

/-! 每一行仅需保留从代表元可达的全部短码。无需比较含重复的候选列表。 -/
namespace Audit592.Box.Build
open Coord Coord.Mix Coord.Mix.Code Coord.Tensor
open Make (encode)
variable {k : Nat} {t u : Task} {a b w : Word} {A : Front}

theorem clean_reach (h : Tidy t) (m : u ∈ follow t w) : Tidy u := by
  induction w generalizing t with
  | nil =>
    obtain rfl := List.mem_singleton.mp m
    exact h
  | cons x w ih =>
    obtain ⟨v,l,g⟩ := List.mem_flatMap.mp m
    exact ih (h.derive_mem l) g

def line (t : Task) (w : Word) : Front := [codes (follow t w)]
def Zone (A : Front) (t : Task) (w : Word) :=
  ∀ l ∈ A, ∀ u ∈ follow t w, encode u ∈ l

theorem zone (t : Task) (w : Word) : Zone (line t w) t w := by
  intro l m u h
  obtain rfl := List.mem_singleton.mp m
  exact List.mem_map.mpr ⟨_,h,rfl⟩

theorem Zone.next (h : Zone A t w) (c : Tidy t) (x : Nat) :
    Zone (move A x) t (w++[x]) := by
  intro l e u m
  obtain ⟨r,g,rfl⟩ := List.mem_map.mp e
  obtain ⟨v,y,z⟩ := (join _ _ _ _).mp m
  obtain ⟨i,p,q⟩ := List.mem_flatMap.mp z
  obtain rfl := List.mem_singleton.mp q
  refine List.mem_flatMap.mpr ⟨_,h _ g _ y,?_⟩
  rw [one x (clean_reach c y)]
  exact List.mem_map.mpr ⟨_,p,rfl⟩

theorem Zone.change (h : Zone A t w) (p : t ∈ pool k) (e : stamp k w = stamp k a) :
    Zone A t a :=
  fun l m u f => h l m u (((stamp_iff.mp e) t p u).mpr f)

theorem Zone.enough (h : Zone A t a) : refines A (line t a) := by
  apply List.all_eq_true.mpr
  intro l m
  refine List.any_eq_true.mpr ⟨_,List.mem_cons_self,List.all_eq_true.mpr ?_⟩
  intro n j
  obtain ⟨u,y,rfl⟩ := List.mem_map.mp j
  exact List.contains_iff_mem.mpr (h l m _ y)

theorem initial (h : Tidy t) : Zone [twice [encode t]] t [4,4] :=
  ((zone t []).next h 4).next h 4

theorem Zone.done (h : Zone A t a) (c : Tidy t) (r : Reads t (a++[4,4])) :
    A.all finish := by
  have g := (h.next c 4).next c 4
  rw [List.append_assoc] at g
  obtain ⟨u,b,d⟩ := (accept _ _).mp r
  apply List.all_eq_true.mpr
  intro l m
  have n : twice l ∈ move (move A 4) 4 :=
    List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,rfl⟩
  exact List.any_eq_true.mpr ⟨_,g _ n _ b,final_ok (clean_reach c b) d⟩

end Audit592.Box.Build
#print axioms Audit592.Box.Build.Zone.done
