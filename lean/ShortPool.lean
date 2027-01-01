import TensorSize

/-!
压缩任务表。未进入的交替段没有任何达标位，且有一个确定的首步标志。
被动带只会取走一个字母或查看一个字母后变成主动带。只有最外层
正在读取的段需要保留一般的达标位。
-/
namespace Audit592.Coord.Short
open Mix Mix.Inverse Tensor

structure Layer where
  passive : List Task
  active : Bool → List Task

def starts (f : Bool) : List Block :=
  flags.flatMap fun a => flags.flatMap fun b =>
    levels.flatMap fun p => levels.map fun q => ⟨a,b,p,q,f,false,false⟩

def runs (bs : List Block) (us : List Task) : List Task :=
  us.flatMap fun u => bs.map fun d => Task.run d u

def takeOne (us : List Task) : List Task :=
  us.flatMap fun u => levels.map fun p => Task.pop p u

def look (g : Bool) (us : List Task) : List Task :=
  us.flatMap fun u => levels.map fun p => Task.peek p g u

def layer : Nat → Layer
  | 0 => ⟨[.side],fun _ => [.rest 2]⟩
  | k+1 =>
    let r := layer k
    ⟨.side :: (takeOne r.passive ++ look false (r.active false) ++ look true (r.active true)),
      fun f => .rest 2 :: runs (starts f) r.passive⟩

def tasks : Nat → List Task
  | 0 => [.empty,.side,.rest 0,.rest 1,.rest 2]
  | k+1 => tasks k ++ (layer (k+1)).passive ++ runs blocks (layer k).passive

variable {t u : Task} {d : Block} {f : Bool} {p k x : Nat}

theorem starts_mem (f : Bool) (j : Rule) (h : Bounded j) : j.start f ∈ starts f := by
  exact List.mem_flatMap.mpr ⟨_,flag j.stop,List.mem_flatMap.mpr ⟨_,flag j.out,
    List.mem_flatMap.mpr ⟨_,(level _).mpr h.1,List.mem_map.mpr ⟨_,(level _).mpr h.2,rfl⟩⟩⟩⟩

theorem starts_sub (h : d ∈ starts f) : d ∈ blocks := by
  obtain ⟨a,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨b,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨i,e,h⟩ := List.mem_flatMap.mp h
  obtain ⟨j,r,rfl⟩ := List.mem_map.mp h
  exact (blocks_iff _).mpr ⟨(level i).mp e,(level j).mp r⟩

theorem in_runs {bs us} (a : d ∈ bs) (b : t ∈ us) :
    Task.run d t ∈ runs bs us :=
  List.mem_flatMap.mpr ⟨_,b,List.mem_map.mpr ⟨_,a,rfl⟩⟩

theorem pop (h : low p) (v : t ∈ (layer k).passive) :
    Task.pop p t ∈ (layer (k+1)).passive := by
  exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨_,v,List.mem_map.mpr ⟨_,(level _).mpr h,rfl⟩⟩)))

theorem peek (h : low p) (v : t ∈ (layer k).active f) :
    Task.peek p f t ∈ (layer (k+1)).passive := by
  have e : Task.peek p f t ∈ look f ((layer k).active f) :=
    List.mem_flatMap.mpr ⟨_,v,List.mem_map.mpr ⟨_,(level _).mpr h,rfl⟩⟩
  apply List.mem_cons_of_mem
  cases f
  · exact List.mem_append_left _ (List.mem_append_right _ e)
  exact List.mem_append_right _ e

theorem shapes {s : List Rule} (h : ∀ j ∈ s, Bounded j) (f : Bool) :
    (compile s f).x ∈ (layer s.length).active f ∧
    (compile s f).y ∈ (layer s.length).passive ∧
    (compile s f).z ∈ (layer s.length).passive := by
  induction s generalizing f with
  | nil => simp [compile,layer]
  | cons j s ih =>
    have e := h j List.mem_cons_self
    obtain ⟨a,b,c⟩ := ih (fun i m => h i (List.mem_cons_of_mem _ m)) j.out
    have m := in_runs (starts_mem f j e) b
    rw [compile,List.length_cons]
    split
    · exact ⟨List.mem_cons_of_mem _ m,pop e.1 c,peek e.2 a⟩
    exact ⟨List.mem_cons_of_mem _ m,peek e.1 a,pop e.2 c⟩

theorem grow (h : t ∈ tasks k) : t ∈ tasks (k+1) :=
  List.mem_append_left _ (List.mem_append_left _ h)

theorem mono (h : t ∈ tasks k) (l : k ≤ p) : t ∈ tasks p := by
  induction l with
  | refl => exact h
  | step _ ih => exact grow ih

theorem passive (h : t ∈ (layer k).passive) : t ∈ tasks k := by
  cases k with
  | zero => obtain rfl := List.mem_singleton.mp h; simp [tasks]
  | succ k => exact List.mem_append_left _ (List.mem_append_right _ h)

theorem active (h : t ∈ (layer k).active f) : t ∈ tasks k := by
  have e : Task.rest 2 ∈ tasks k := mono (k:=0) (by simp [tasks]) (Nat.zero_le _)
  cases k with
  | zero => obtain rfl := List.mem_singleton.mp h; exact e
  | succ k =>
    rcases List.mem_cons.mp h with rfl|h
    · exact e
    obtain ⟨u,m,a⟩ := List.mem_flatMap.mp h
    obtain ⟨d,n,rfl⟩ := List.mem_map.mp a
    exact List.mem_append_right _ (in_runs (starts_sub n) m)

theorem compiled {s : List Rule} (h : ∀ j ∈ s, Bounded j) (f : Bool) :
    (compile s f).x ∈ tasks s.length ∧ (compile s f).y ∈ tasks s.length ∧
    (compile s f).z ∈ tasks s.length := by
  obtain ⟨a,b,c⟩ := shapes h f
  exact ⟨active a,passive b,passive c⟩

end Audit592.Coord.Short
#print axioms Audit592.Coord.Short.compiled
