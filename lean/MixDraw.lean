import MixProfile

/-! 反向把无角色的读带补上角色。交替段里的任意停点都可以恢复：
最后动作的角色由 stop 决定，段前已命中的两侧由 u,v 记录。 -/
namespace Audit592.Coord.Mix.Phase
open Particion592.Reflejo
variable {a b i : Actor} {g : Bool} {p : Cota} {z : Diario} {X T : Word} {d : Block}

def draw (a b : Actor) : Word → Diario
  | [] => []
  | x::xs => (a,x)::draw b a xs

theorem erase (a b : Actor) (X : Word) : notes (draw a b X) = X := by
  induction X generalizing a b with
  | nil => rfl
  | cons x xs ih => exact congrArg (fun y => x::y) (ih b a)

theorem roles (a b : Actor) (X : Word) : alterna a b (draw a b X) := by
  induction X generalizing a b with
  | nil => intro i hi; simp [draw] at hi
  | cons x xs ih =>
    rw [draw]
    intro i hi
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.length_cons,Nat.succ_lt_succ_iff] at hi
      rw [List.getElem_cons_succ,ih b a i hi]
      split <;> split <;> first | rfl | omega

theorem widen {x : Nat} (h : alcanza p i z) : alcanza p i ((a,x)::z) := by
  rcases h with j|⟨k,v,l⟩
  · exact .inl j
  exact .inr ⟨k,List.mem_cons_of_mem _ v,l⟩

theorem pay {x : Nat} (e : d.p = p a)
    (k : d.hit x = true ∨ alcanza p a z) : d.u=true ∨ alcanza p a ((a,x)::z) := by
  rcases k with f|f
  · rcases Bool.or_eq_true_iff.mp f with r|r
    · exact .inl r
    exact .inr (.inr ⟨x,List.mem_cons_self ..,e ▸ of_decide_eq_true r⟩)
  exact .inr (widen f)

theorem active {x : Nat} (e : d.p = p a) (h : d.allows x)
    (m : Activas p false z) : Activas p d.first ((a,x)::z) := by
  simp only [Block.allows,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq,e] at h
  refine .paso h.1.1 h.1.2.1 ?_ m
  rcases h.2 with (u|u)|u
  · exact .inl u
  · exact .inr (.inr u)
  exact .inr (.inl u)

def last (d : Block) (a b : Actor) := if d.stop then a else b
def other (d : Block) (a b : Actor) := if d.stop then b else a

theorem describe (s : Segment d X T) (e : d.p=p a) (f : d.q=p b) :
    ∃ z, draw a b X = z ++ draw (other d a b) (last d a b) T ∧
      Hasta (last d a b) (other d a b) a b z ∧ Activas p d.first z ∧
      (d.req=true → d.u=true ∨ alcanza p a z) ∧
      (d.req'=true → d.v=true ∨ alcanza p b z) := by
  induction s generalizing a b with
  | @endAt d x X ok close =>
    simp only [Block.closes,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
      Bool.not_eq_true'] at close
    have t := close.1.1
    simp only [last,other,t,↓reduceIte]
    refine ⟨[(a,x)],rfl,.solo x,active e ok .nada,fun _ => ?_,fun k => ?_⟩
    · rcases close.1.2 with q|q
      · exact .inr (.inl (e.symm.trans q))
      exact pay e (.inl q)
    simp [Block.req',t] at k
    exact .inl (close.2.resolve_left (by simp [k]))
  | @more d x X T ok _ ih =>
    obtain ⟨z,eq,alt,act,first,second⟩ := ih (a:=b) (b:=a) f e
    have a1 : last (d.next x) b a = last d a b := by cases l : d.stop <;> simp [last,Block.next,l]
    have a2 : other (d.next x) b a = other d a b := by cases l : d.stop <;> simp [other,Block.next,l]
    rw [a1,a2] at eq alt
    have r : (d.next x).req' = d.req := by simp [Block.req,Block.req',Block.next]
    refine ⟨(a,x)::z,by rw [draw,eq];rfl,.mas x alt,active e ok act,?_,?_⟩
    · intro q
      exact pay e (second (r.trans q))
    intro q
    exact (first q).imp_right widen

theorem cut (s : Segment d X T) : ∃ U, X=U++T := by
  induction s with
  | @endAt _ x _ _ _ => exact ⟨[x],rfl⟩
  | @more _ x _ _ _ _ ih =>
    obtain ⟨u,rfl⟩ := ih
    exact ⟨x::u,rfl⟩

end Audit592.Coord.Mix.Phase
#print axioms Audit592.Coord.Mix.Phase.describe
