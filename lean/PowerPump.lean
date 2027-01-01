import PowerRank

/-! 读一个固定偶长块，要么原地不动，要么专属秩严格下降。
因此在该秩以上的每一次接受都能插入或删去一个同样的块。 -/
namespace Audit592.Coord.Power
open Mix Tensor
variable {t u : Task} {n : Nat} {w r s : Word}

theorem rest (m : u ∈ follow (.rest n) w) : u = .rest (n-w.length) := by
  induction w generalizing n with
  | nil => exact List.mem_singleton.mp m
  | cons x w ih =>
    obtain ⟨v,h,m⟩ := List.mem_flatMap.mp m
    rw [derive] at h
    split at h
    · obtain rfl := List.mem_singleton.mp h
      rw [ih m,List.length_cons]
      congr 1
      omega
    contradiction

theorem run_down {d : Block} (e : w.length % 2 = 0) (m : u ∈ follow (.run d t) w) :
    u = .run d t ∨ rank w u < rank w (.run d t) := by
  rcases segment m with rfl|h
  · by_cases l : spin w d = d
    · exact .inl (congrArg (fun a => Task.run a t) l)
    right
    simp only [rank,idempotent e d,l,↓reduceIte]
    omega
  right
  have := Nat.le_trans (rank_le w u) h
  rw [rank]
  split <;> omega

theorem down (e : w.length % 2 = 0) (m : u ∈ follow t w) :
    u = t ∨ rank w u < rank w t := by
  cases w with
  | nil => exact .inl (List.mem_singleton.mp m)
  | cons x w =>
    cases t with
    | run d t => exact run_down e m
    | rest n =>
      obtain rfl := rest m
      cases n with
      | zero => exact .inl (by simp)
      | succ n =>
        right
        simp only [List.length_cons] at e
        simp only [rank,mass,List.length_cons]
        omega
    | empty =>
      obtain ⟨_,a,_⟩ := List.mem_flatMap.mp m
      contradiction
    | side =>
      obtain ⟨_,a,b⟩ := List.mem_flatMap.mp m
      rw [derive] at a
      split at a
      · obtain rfl := List.mem_singleton.mp a
        exact .inr (Nat.lt_succ_of_le (Nat.le_trans (rank_le _ u) (bound b)))
      contradiction
    | pop j t =>
      obtain ⟨_,a,b⟩ := List.mem_flatMap.mp m
      rw [derive] at a
      split at a
      · obtain rfl := List.mem_singleton.mp a
        exact .inr (Nat.lt_succ_of_le (Nat.le_trans (rank_le _ u) (bound b)))
      contradiction
    | peek j f t =>
      obtain ⟨_,a,b⟩ := List.mem_flatMap.mp m
      rw [derive] at a
      split at a
      · exact .inr (Nat.lt_succ_of_le (Nat.le_trans (rank_le _ u) (Nat.le_trans (bound b) (one a))))
      contradiction

theorem append (t : Task) (s r : Word) :
    Reads t (s ++ r) ↔ ∃ u ∈ follow t s, Reads u r := by
  rw [accept]
  constructor
  · rintro ⟨u,m,a⟩
    obtain ⟨v,h,g⟩ := (join _ _ _ _).mp m
    exact ⟨v,h,(accept _ _).mpr ⟨_,g,a⟩⟩
  rintro ⟨v,h,g⟩
  obtain ⟨u,m,a⟩ := (accept _ _).mp g
  exact ⟨u,(join _ _ _ _).mpr ⟨_,h,m⟩,a⟩

def pow (w : Word) : Nat → Word
  | 0 => []
  | n+1 => w ++ pow w n

theorem next (t : Task) (w r : Word) (n : Nat) :
    Reads t (pow w (n+1) ++ r) ↔
    ∃ u ∈ follow t w, Reads u (pow w n ++ r) := by
  rw [pow,List.append_assoc,append]

theorem stable (e : w.length % 2 = 0) (l : rank w t < n) (r : Word) :
    Reads t (pow w n ++ r) ↔ Reads t (pow w (n+1) ++ r) := by
  induction n generalizing t with
  | zero => omega
  | succ n ih =>
    constructor
    · intro a
      obtain ⟨u,m,b⟩ := (next _ _ _ _).mp a
      apply (next _ _ _ _).mpr
      rcases down e m with rfl|g
      · exact ⟨_,m,a⟩
      exact ⟨_,m,(ih (t:=u) (by omega)).mp b⟩
    intro b
    obtain ⟨u,m,a⟩ := (next _ _ _ _).mp b
    rcases down e m with rfl|g
    · exact a
    exact (next _ _ _ _).mpr ⟨_,m,(ih (t:=u) (by omega)).mpr a⟩

theorem context (e : w.length % 2 = 0) (l : mass t < n) (s r : Word) :
    Reads t (s ++ pow w n ++ r) ↔ Reads t (s ++ pow w (n+1) ++ r) := by
  rw [List.append_assoc,List.append_assoc,append,append]
  exact exists_congr fun u => and_congr_right fun h => stable e
    (Nat.lt_of_le_of_lt (Nat.le_trans (rank_le w u) (bound h)) l) r

end Audit592.Coord.Power
#print axioms Audit592.Coord.Power.down
#print axioms Audit592.Coord.Power.context
