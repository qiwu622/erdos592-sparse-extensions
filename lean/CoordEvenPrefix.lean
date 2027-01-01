import CoordEvenProof

/-! 可以在首个奇位 3 之后任意续写，唯一的尾端条件是末字母为 1。 -/
namespace Audit592.Coord.Corner.EvenOne
open Threshold Pass
variable {p q r t u v : Pairs} {w : List Nat}

def Low (w : List Nat) : Prop :=
  ∃ v r, w=flat v++3::flat r ∧ Cap v 2 ∧ LastCap v 1

def shift (p : Pairs) : Pairs := p.map fun i => (1,i.1)

theorem ones (d : Bounds p) (k : LastCap p 1) (i) (m : i ∈ p) : i.2=1 :=
  Nat.le_antisymm (k i m) (d i m).2.1

theorem shifted (d : Bounds p) (k : LastCap p 1) :
    1::flat p=flat (shift p)++[1] := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    rcases i with ⟨a,b⟩
    have f : b=1 := ones d k (a,b) (by simp)
    subst b
    have g := ih (List.forall_mem_cons.mp d).2 (List.forall_mem_cons.mp k).2
    change 1::a::1::flat p=1::a::(flat (shift p)++[1])
    rw [g]

theorem decompose (d : Bounds v) (c : Cap v 2) (l : LastCap v 1)
    (e : w=flat v++3::flat r) (i : ∃ s, w=1::s) :
    ∃ q, w=1::(flat q++1::3::flat r) ∧ Cap q 1 ∧ LastCap q 2 := by
  obtain ⟨s,f⟩ := i
  cases v with
  | nil => simp [flat,e] at f
  | cons x v =>
    rcases x with ⟨a,b⟩
    have g : b=1 := ones d l (a,b) (by simp)
    have h : a=1 := (List.cons.inj (show a::b::(flat v++3::flat r)=1::s from e.symm.trans f)).1
    subst a; subst b
    refine ⟨shift v,?_,?_,?_⟩
    · have j := shifted (List.forall_mem_cons.mp d).2 (List.forall_mem_cons.mp l).2
      rw [e,flat,List.cons_append,← List.cons_append,j,List.cons_append,List.append_assoc]
      rfl
    · intro z m
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp m
      exact Nat.le_refl _
    intro z m
    obtain ⟨y,n,rfl⟩ := List.mem_map.mp m
    exact c y (List.mem_cons_of_mem _ n)

theorem first_two (d : Bounds v) (c : Cap v 2) (l : LastCap v 1)
    (e : w=flat v++3::flat r) (some2 : ∃ b, (2,b) ∈ v) :
    ∃ p u, flat (p++(2,1)::u)=w++[3] ∧ Cap p 1 ∧ LastCap p 1 := by
  obtain ⟨p,b,q,rfl,g⟩ := first_odd v c some2
  have j : b=1 := ones d l (2,b) (by simp)
  subst b
  obtain ⟨u,k⟩ := even_pack (flat q++3::(flat r++[3])) (by simp [flat_size]; omega)
  refine ⟨p,u,?_,fun x m => Nat.le_of_lt_succ (g x m),fun x m => l _ (List.mem_append.mpr (.inl m))⟩
  simp [flat_app,flat,k,e]

theorem make (hw : WordOK w) (h : hard w=true) (a : Low w) (b : ∃ j, w=j++[1]) :
    ∃ s, valid w s=true ∧ cost w s=4 := by
  obtain ⟨v,r,e,c,l⟩ := a
  obtain ⟨j,endw⟩ := b
  have d : Bounds v := bounded_flat (fun i hi => hw.2 i (by rw [e]; simp [hi]))
  obtain ⟨x,s,_,_,f,_⟩ := endpoints_of hw
  have cut : ¬Cap v x := by
    intro k
    apply ((hard_iff hw).mp h).1
    refine ⟨[],v,3,r,e,fun y m => (m.range hw).2,⟨[],3,3,rfl,by decide⟩,?_,?_⟩
    · intro a t eq
      rwa [← (List.cons.inj (f.symm.trans eq)).1]
    intro t y eq i m
    have : y=1 := by simpa using congrArg List.getLast? (eq.symm.trans endw)
    rw [this]; exact l i m
  have first : x=1 := by
    apply Classical.byContradiction
    intro ne
    have pos := (hw.2 x (by rw [f]; simp)).1
    exact cut (fun i m => Nat.le_trans (c i m) (by omega))
  subst x
  have some2 : ∃ b, (2,b) ∈ v := by
    apply Classical.byContradiction
    intro no
    apply cut
    rintro ⟨z,y⟩ m
    have hi : z ≤ 2 := c _ m
    have ne : z≠2 := by rintro rfl; exact no ⟨_,m⟩
    exact show z ≤ 1 by omega
  obtain ⟨q,ab,hq,cq⟩ := decompose d c l e ⟨_,f⟩
  obtain ⟨p,u,ac,hp,cp⟩ := first_two d c l e some2
  obtain ⟨t,k⟩ := even_pack j (by have := hw.1; rw [endw,List.length_append] at this; simp at this; omega)
  have bc : w=flat t++[1] := by rw [k,endw]
  have dt : Bounds t := bounded_flat (fun i hi => hw.2 i (by rw [bc]; simp [hi]))
  rw [← List.reverse_reverse t] at bc dt
  generalize t.reverse = m at bc dt
  cases m with
  | nil =>
    have step := congrArg List.length (bc.symm.trans ab)
    simp [flat_size] at step
  | cons y m =>
    rcases y with ⟨z,b⟩
    rw [List.reverse_cons] at bc dt
    have le : 1≤b := (dt (z,b) (by simp)).2.1
    exact ⟨_,build4 hw ab ac bc hp (fun i m => Nat.le_trans (cp i m) le) hq cq ⟨_,_,rfl⟩⟩

theorem bounded (hw : WordOK w) (a : Low w) (b : ∃ j, w=j++[1]) : Solo w 4 := by
  by_cases h : Solo w 3
  · obtain ⟨s,k,g⟩ := h
    exact ⟨s,k,Nat.le_trans g (by decide)⟩
  obtain ⟨s,k,g⟩ := make hw ((reject_iff hw).mpr h) a b
  exact ⟨s,k,Nat.le_of_eq g⟩

end Audit592.Coord.Corner.EvenOne
#print axioms Audit592.Coord.Corner.EvenOne.make
#print axioms Audit592.Coord.Corner.EvenOne.bounded
