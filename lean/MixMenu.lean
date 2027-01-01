import MixInverse
import MixDerive

/-! 只枚举一条带的延续。主带换对后成为侧带，未弹出的侧带成为主带，
另一侧带仍是侧带。对主带的延续，入段标记由前一步的指令唯一决定。
因此不必枚举三条带的全部程序元组。 -/
namespace Audit592.Coord.Mix.Menu
open Inverse

def flags := [false,true]
def heights := [1,2,3,4]
theorem flag (b : Bool) : b ∈ flags := by cases b <;> decide
theorem height {n : Nat} (h : 1≤n ∧ n≤4) : n ∈ heights := by simp [heights]; omega

def runs (f u v : Bool) (ts : List Task) : List Task :=
  ts.flatMap fun t => flags.flatMap fun b => flags.flatMap fun g =>
    heights.flatMap fun p => heights.map fun q => .run ⟨b,g,p,q,f,u,v⟩ t

def exposed (ts : List Task) : List Task :=
  flags.flatMap fun f => flags.flatMap fun u => flags.flatMap fun v => runs f u v ts

structure Choices where
  main : Bool → List Task
  side : List Task

def sides (m : Choices) :=
  (m.side.flatMap fun t => heights.map (fun p => Task.pop p t)) ++
  flags.flatMap fun g => (m.main g).flatMap fun t => heights.map (fun p => Task.peek p g t)

def choices : Nat → Choices
  | 0 => ⟨fun _ => [.rest 2],[.side]⟩
  | n+1 => let m := choices n
           ⟨fun f => runs f false false m.side, sides m⟩

def pool : Nat → List Task
  | 0 => [.empty,.side,.rest 0,.rest 1,.rest 2]
  | n+1 => pool n ++ (choices (n+1)).side ++ exposed (choices n).side

variable {d : Block} {t r : Task} {n x : Nat} {ts : List Task}

theorem inRuns (a : 1≤d.p ∧ d.p≤4) (b : 1≤d.q ∧ d.q≤4) (k : t ∈ ts) :
    Task.run d t ∈ runs d.first d.u d.v ts := by
  simp only [runs,List.mem_flatMap,List.mem_map]
  exact ⟨t,k,d.stop,flag _,d.out,flag _,d.p,height a,d.q,height b,rfl⟩

theorem wide (a : 1≤d.p ∧ d.p≤4) (b : 1≤d.q ∧ d.q≤4) (k : t ∈ ts) :
    Task.run d t ∈ exposed ts :=
  List.mem_flatMap.mpr ⟨d.first,flag _,List.mem_flatMap.mpr ⟨d.u,flag _,
    List.mem_flatMap.mpr ⟨d.v,flag _,inRuns a b k⟩⟩⟩

theorem compiled {s : List Rule} (k : ∀ j ∈ s, Bounded j) (f : Bool) :
    (compile s f).x ∈ (choices s.length).main f ∧
    (compile s f).y ∈ (choices s.length).side ∧
    (compile s f).z ∈ (choices s.length).side := by
  induction s generalizing f with
  | nil => simp [compile,choices]
  | cons j s ih =>
    obtain ⟨⟨p,q⟩,tail⟩ := List.forall_mem_cons.mp k
    obtain ⟨a,b,c⟩ := ih tail j.out
    have l := inRuns (d:=j.start f) p q b
    have pop (x : Nat) (h : 1≤x ∧ x≤4) :
        Task.pop x (compile s j.out).z ∈ sides (choices s.length) :=
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,c,List.mem_map.mpr ⟨_,height h,rfl⟩⟩)
    have peek (x : Nat) (h : 1≤x ∧ x≤4) :
        Task.peek x j.out (compile s j.out).x ∈ sides (choices s.length) :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨j.out,flag _,
        List.mem_flatMap.mpr ⟨_,a,List.mem_map.mpr ⟨_,height h,rfl⟩⟩⟩)
    cases e : j.stop <;> simp only [compile,e,Bool.false_eq_true,↓reduceIte,List.length_cons,choices]
    · exact ⟨l,peek _ p,pop _ q⟩
    exact ⟨l,pop _ p,peek _ q⟩

theorem side_mem (h : t ∈ (choices n).side) : t ∈ pool n := by
  cases n with
  | zero => simp [choices] at h; simp [pool,h]
  | succ n => rw [pool]; exact List.mem_append_left _ (List.mem_append_right _ h)

theorem main_mem {f : Bool} (h : t ∈ (choices n).main f) : t ∈ pool n := by
  cases n with
  | zero => simp [choices] at h; simp [pool,h]
  | succ n =>
    rw [pool]
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨f,flag _,
      List.mem_flatMap.mpr ⟨false,flag _,List.mem_flatMap.mpr ⟨false,flag _,h⟩⟩⟩)

theorem monotone {m : Nat} (l : n≤m) (h : t ∈ pool n) : t ∈ pool m := by
  induction l with
  | refl => exact h
  | step l ih => rw [pool]; exact List.mem_append_left _ (List.mem_append_left _ ih)

theorem closed (a : t ∈ pool n) (b : r ∈ derive x t) : r ∈ pool n := by
  induction n generalizing t with
  | zero =>
    simp only [pool,List.mem_cons,List.not_mem_nil,or_false] at a
    rcases a with rfl|rfl|rfl|rfl|rfl <;> simp only [derive] at b
    all_goals first | contradiction | split at b <;> simp_all [pool]
  | succ n ih =>
    have prev : ∀ s ∈ pool n, s ∈ pool (n+1) := fun s k => monotone (by omega) k
    rw [pool,List.mem_append,List.mem_append] at a
    rcases a with (i|i)|i
    · exact prev _ (ih i b)
    · simp only [choices,sides,List.mem_append,List.mem_flatMap,List.mem_map] at i
      rcases i with ⟨s,k,p,_,rfl⟩|⟨g,_,s,k,p,_,rfl⟩
      · rw [derive] at b
        split at b
        · obtain rfl := List.mem_singleton.mp b
          exact prev _ (side_mem k)
        contradiction
      rw [derive] at b
      split at b
      · exact prev _ (ih (main_mem k) b)
      contradiction
    simp only [exposed,runs,List.mem_flatMap,List.mem_map] at i
    obtain ⟨f,_,u,_,v,_,s,k,o,_,g,_,p,hp,q,hq,rfl⟩ := i
    let z : Block := ⟨o,g,p,q,f,u,v⟩
    have extend : Task.run (z.next x) s ∈ pool (n+1) := by
      rw [pool]
      refine List.mem_append_right _ (wide ?_ ?_ k)
      · change 1≤q ∧ q≤4
        simp [heights] at hq; omega
      change 1≤p ∧ p≤4
      simp [heights] at hp; omega
    rw [derive] at b
    split at b
    · split at b
      · rcases List.mem_cons.mp b with rfl|e
        · exact prev _ (side_mem k)
        exact (List.mem_singleton.mp e).symm ▸ extend
      exact (List.mem_singleton.mp b).symm ▸ extend
    contradiction

end Audit592.Coord.Mix.Menu
#print axioms Audit592.Coord.Mix.Menu.compiled
#print axioms Audit592.Coord.Mix.Menu.closed
