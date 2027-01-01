import MixDerive
import MixParse

/-! 从换对预算得到一个有限的任务表。只需证明封闭性，不具体展开大表。 -/
namespace Audit592.Coord.Tensor
open Mix Mix.Inverse

def low (p : Nat) := 1 ≤ p ∧ p ≤ 4
def levels := [1,2,3,4]
def flags := [false,true]

theorem level (p : Nat) : p ∈ levels ↔ low p := by simp [levels,low]; omega
theorem flag (b : Bool) : b ∈ flags := by cases b <;> simp [flags]

def blocks : List Block :=
  flags.flatMap fun s => flags.flatMap fun o =>
  levels.flatMap fun p => levels.flatMap fun q =>
  flags.flatMap fun f => flags.flatMap fun u => flags.map fun v =>
    ⟨s,o,p,q,f,u,v⟩

theorem blocks_iff (d : Block) : d ∈ blocks ↔ low d.p ∧ low d.q := by
  obtain ⟨s,o,p,q,f,u,v⟩ := d
  simp only [blocks,List.mem_flatMap,List.mem_map,Block.mk.injEq,flag,level,true_and]
  constructor
  · rintro ⟨_,_,a,h,b,g,_,_,_,_,_,rfl,rfl,_,_,_⟩
    exact ⟨h,g⟩
  exact fun h => ⟨s,o,p,h.1,q,h.2,f,u,v,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def shell (t : Task) : List Task :=
  (levels.map fun p => Task.pop p t) ++
  (levels.flatMap fun p => flags.map fun b => Task.peek p b t) ++
  (blocks.map fun d => Task.run d t)

theorem shell_iff {t u : Task} :
    u ∈ shell t ↔ (∃ p, low p ∧ u = .pop p t) ∨
      (∃ p b, low p ∧ u = .peek p b t) ∨
      (∃ d : Block, (low d.p ∧ low d.q) ∧ u = .run d t) := by
  simp only [shell,List.mem_append,List.mem_map,List.mem_flatMap,flag,level,blocks_iff,true_and]
  constructor
  · rintro ((⟨p,h,rfl⟩|⟨p,h,b,rfl⟩)|⟨d,h,rfl⟩)
    · exact .inl ⟨p,h,rfl⟩
    · exact .inr (.inl ⟨p,b,h,rfl⟩)
    exact .inr (.inr ⟨d,h,rfl⟩)
  rintro (⟨p,h,rfl⟩|⟨p,b,h,rfl⟩|⟨d,h,rfl⟩)
  · exact .inl (.inl ⟨p,h,rfl⟩)
  · exact .inl (.inr ⟨p,h,b,rfl⟩)
  exact .inr ⟨d,h,rfl⟩

def pool : Nat → List Task
  | 0 => [.empty,.side,.rest 0,.rest 1,.rest 2]
  | k+1 => pool k ++ (pool k).flatMap shell

variable {t u : Task} {n k x : Nat}

theorem grow (h : t ∈ pool k) : t ∈ pool (k+1) :=
  List.mem_append_left _ h

theorem mono (h : t ∈ pool k) (l : k ≤ n) : t ∈ pool n := by
  induction l with
  | refl => exact h
  | step _ ih => exact grow ih

theorem add (h : t ∈ pool k) (v : u ∈ shell t) : u ∈ pool (k+1) :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨t,h,v⟩)

theorem closed (h : t ∈ pool k) (e : u ∈ derive x t) : u ∈ pool k := by
  induction k generalizing u t with
  | zero =>
    simp only [pool,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;>
      simp only [derive] at e
    · contradiction
    all_goals split at e <;> simp_all [pool]
  | succ k ih =>
    rw [pool,List.mem_append] at h
    rcases h with h|h
    · exact grow (ih h e)
    obtain ⟨v,hv,a⟩ := List.mem_flatMap.mp h
    rcases shell_iff.mp a with ⟨p,_,rfl⟩|⟨p,b,_,rfl⟩|⟨d,c,rfl⟩
    · rw [derive] at e
      split at e
      · obtain rfl := List.mem_singleton.mp e
        exact grow hv
      contradiction
    · rw [derive] at e
      split at e
      · exact grow (ih hv e)
      contradiction
    have r : Task.run (d.next x) v ∈ pool (k+1) :=
      add hv (shell_iff.mpr (.inr (.inr ⟨d.next x,⟨c.2,c.1⟩,rfl⟩)))
    rw [derive] at e
    split at e
    · split at e
      · rcases List.mem_cons.mp e with rfl|m
        · exact grow hv
        rwa [List.mem_singleton.mp m]
      rwa [List.mem_singleton.mp e]
    contradiction

def inTable (k : Nat) (w : Trio) :=
  w.x ∈ pool k ∧ w.y ∈ pool k ∧ w.z ∈ pool k

theorem compiled {s : List Rule} (b : ∀ r ∈ s, Bounded r) (f : Bool) :
    inTable s.length (compile s f) := by
  induction s generalizing f with
  | nil => simp [inTable,compile,pool]
  | cons j s ih =>
    have h := b j List.mem_cons_self
    obtain ⟨a,v,c⟩ := ih (fun i m => b i (List.mem_cons_of_mem _ m)) j.out
    have g : Task.run (j.start f) (compile s j.out).y ∈ pool (s.length+1) :=
      add v (shell_iff.mpr (.inr (.inr ⟨j.start f,h,rfl⟩)))
    rw [compile]
    split
    · exact ⟨g,add c (shell_iff.mpr (.inl ⟨_,h.1,rfl⟩)),
        add a (shell_iff.mpr (.inr (.inl ⟨_,_,h.2,rfl⟩)))⟩
    exact ⟨g,add a (shell_iff.mpr (.inr (.inl ⟨_,_,h.1,rfl⟩))),
      add c (shell_iff.mpr (.inl ⟨_,h.2,rfl⟩))⟩

end Audit592.Coord.Tensor
#print axioms Audit592.Coord.Tensor.closed
#print axioms Audit592.Coord.Tensor.compiled
