import ShortPool

/-! 从初始三带出发，读任意多个字母后仍在压缩表内。 -/
namespace Audit592.Coord.Short
open Mix Tensor
variable {t u v : Task} {d : Block} {f : Bool} {p k x : Nat} {w : Word}

theorem zero (h : t ∈ tasks 0) (e : u ∈ derive x t) : u ∈ tasks 0 :=
  Tensor.closed (k:=0) h e

theorem looked (ih : ∀ t ∈ tasks k, ∀ u ∈ derive x t, u ∈ tasks k)
    (h : t ∈ look f ((layer k).active f)) (e : u ∈ derive x t) : u ∈ tasks k := by
  obtain ⟨v,m,a⟩ := List.mem_flatMap.mp h
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp a
  rw [derive] at e
  split at e
  · exact ih _ (active m) _ e
  contradiction

theorem waiting (ih : ∀ t ∈ tasks k, ∀ u ∈ derive x t, u ∈ tasks k)
    (h : t ∈ (layer (k+1)).passive) (e : u ∈ derive x t) : u ∈ tasks k := by
  rcases List.mem_cons.mp h with rfl|h
  · exact mono (zero (by simp [tasks]) e) (Nat.zero_le k)
  rcases List.mem_append.mp h with a|a
  · rcases List.mem_append.mp a with a|a
    · obtain ⟨v,m,b⟩ := List.mem_flatMap.mp a
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp b
      rw [derive] at e
      split at e
      · obtain rfl := List.mem_singleton.mp e
        exact passive m
      contradiction
    exact looked (f:=false) ih a e
  exact looked (f:=true) ih a e

theorem closed (h : t ∈ tasks k) (e : u ∈ derive x t) : u ∈ tasks k := by
  induction k generalizing t u with
  | zero => exact zero h e
  | succ k ih =>
    rw [tasks,List.mem_append,List.mem_append] at h
    rcases h with (h|h)|h
    · exact grow (ih h e)
    · exact grow (waiting (fun _ a _ b => ih a b) h e)
    obtain ⟨v,m,a⟩ := List.mem_flatMap.mp h
    obtain ⟨d,l,rfl⟩ := List.mem_map.mp a
    have hd := (blocks_iff d).mp l
    have r : Task.run (d.next x) v ∈ tasks (k+1) :=
      List.mem_append_right _ (in_runs ((blocks_iff _).mpr ⟨hd.2,hd.1⟩) m)
    rw [derive] at e
    split at e
    · split at e
      · rcases List.mem_cons.mp e with rfl|b
        · exact grow (passive m)
        rwa [List.mem_singleton.mp b]
      rwa [List.mem_singleton.mp e]
    contradiction

theorem inside (h : t ∈ tasks k) (e : u ∈ follow t w) : u ∈ tasks k := by
  induction w generalizing t with
  | nil => obtain rfl := List.mem_singleton.mp e; exact h
  | cons x w ih =>
    obtain ⟨v,a,b⟩ := List.mem_flatMap.mp e
    exact ih (closed h a) b

end Audit592.Coord.Short
#print axioms Audit592.Coord.Short.closed
