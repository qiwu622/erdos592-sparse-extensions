import CoordOuterFive

/-! 由首个与末个奇位 3 独立确定三条带的分界。
无需从目录、轮廓或有限长度检验取得任何覆盖。 -/
namespace Audit592.Coord.Corner.Outer
open Threshold Pass
variable {w : List Nat} {v p t : Pairs} {b k : Nat}

def EndAt (w : List Nat) (b k : Nat) :=
  ∃ v, w=flat v++[b] ∧ LastCap v k

theorem v_top (hw : WordOK w) (a : w=flat v++[b]) (n : b≠3)
    (h : hard w=true) : HitL v 3 := by
  have d : Bounds v := bounded_flat fun i m => hw.2 _ (by rw [a]; simp [m])
  have o : OddAt w 3 := (sees_top w).mp (Bool.and_eq_true _ _ |>.mp
    ((Bool.and_eq_true _ _).mp h).1).1
  obtain ⟨c,m⟩ := o.pair
  have e : flat (v++[(b,3)])=w++[3] := by simp [flat_app,flat,a]
  have f := (pair_mem e).mpr m
  exact ⟨d.firstCap,c,(List.mem_append.mp f).resolve_right (by simp [Ne.symm n])⟩

theorem before (hw : WordOK w) (a : w=flat v++[2]) (kv : LastCap v 2)
    (h : hard w=true) (hv : HitL v 3) :
    ∃ p z, w=flat p++2::flat z ∧ Cap p 1 ∧ LastCap p 2 := by
  obtain ⟨l,c,r,rfl,g⟩ := first_odd v hv.1 hv.2
  have j : LastCap l 2 := fun i m => kv i (List.mem_append.mpr (.inl m))
  have e : w=flat l++3::(c::(flat r++[2])) := by simp [a,flat_app,flat]
  obtain ⟨d,f⟩ := even_pack (c::(flat r++[2])) (by simp [flat_size]; omega)
  have t : ∃ x, (2,x) ∈ l := by
    apply Classical.byContradiction
    intro no
    apply ((hard_iff hw).mp h).1
    refine ⟨[],l,3,d,by rw [f,e]; rfl,fun _ ha => (ha.range hw).2,
      ⟨[],3,3,rfl,by decide⟩,?_,?_⟩
    · rintro n s eq ⟨x,y⟩ m
      have le := (hw.2 n (by rw [eq]; simp)).1
      have xx : x≠2 := by intro r; subst x; exact no ⟨_,m⟩
      have lt : x<3 := g _ m
      change x≤n
      omega
    intro t b eq
    have : b=2 := by simpa using congrArg List.getLast? (eq.symm.trans a)
    rwa [this]
  obtain ⟨p,u,s,rfl,hp⟩ := first_odd l (fun i m => Nat.le_of_lt_succ (g i m)) t
  obtain ⟨z,hz⟩ := even_pack (u::(flat s++3::(c::(flat r++[2])))) (by simp [flat_size]; omega)
  exact ⟨p,z,by simp [hz,e,flat_app,flat],fun i m => Nat.le_of_lt_succ (hp i m),
    fun i m => j i (List.mem_append.mpr (.inl m))⟩

theorem shift (k : LastCap p 2) (d : Cap p 2) (c : b≤2) :
    ∃ q, b::(flat p++[2])=flat q ∧ Cap q 2 ∧ HitR q 2 := by
  induction p generalizing b with
  | nil => exact ⟨[(b,2)],rfl,by simpa [Cap],by simp [HitR,LastCap]⟩
  | cons i p ih =>
    rcases i with ⟨x,y⟩
    obtain ⟨hy,k'⟩ := List.forall_mem_cons.mp k
    obtain ⟨hx,d'⟩ := List.forall_mem_cons.mp d
    obtain ⟨q,e,m,u,z,j⟩ := ih k' d' hy
    exact ⟨(b,x)::q,by simp [flat,e],List.forall_mem_cons.mpr ⟨c,m⟩,
      List.forall_mem_cons.mpr ⟨hx,u⟩,z,List.mem_cons_of_mem _ j⟩

theorem after (a : w=flat v++[2]) (kv : LastCap v 2) (hv : HitL v 3) :
    ∃ p q, w=flat p++3::flat q ∧ Cap q 2 ∧ HitR q 2 := by
  obtain ⟨z,k⟩ := hv.2
  obtain ⟨r,c,l,eq,g⟩ := first_odd v.reverse
    (h:=3) (fun i m => hv.1 i (List.mem_reverse.mp m)) ⟨z,List.mem_reverse.mpr k⟩
  have e : v=l.reverse++(3,c)::r.reverse := by
    simpa using congrArg List.reverse eq
  rw [e] at a kv
  obtain ⟨q,f,u,t⟩ := shift
    (p:=r.reverse) (b:=c)
    (fun i m => kv i (by simp [m])) (fun i m => Nat.le_of_lt_succ (g i (List.mem_reverse.mp m)))
    (kv (3,c) (by simp))
  exact ⟨l.reverse,q,by simp [a,flat_app,flat,f],u,t⟩

theorem five (hw : WordOK w) (end2 : EndAt w 2 2) : Solo w 5 := by
  by_cases c : Solo w 3
  · exact relax c (by decide)
  have h := (reject_iff hw).mpr c
  obtain ⟨v,a,kv⟩ := end2
  have hv := v_top hw a (by decide) h
  obtain ⟨m,z,g,j,_⟩ := before hw a kv h hv
  obtain ⟨p,q,e,hq,kq⟩ := after a kv hv
  obtain ⟨u,t,rfl,last,lt⟩ := low_even m (h:=2) (by decide)
  exact Five.build hw e a g (fun i f => j i (List.mem_append.mpr (.inl f))) last hv kv
    (fun i f => j i (List.mem_append.mpr (.inr f))) (fun i f => Nat.le_of_lt_succ (lt i f)) hq kq

end Audit592.Coord.Corner.Outer
#print axioms Audit592.Coord.Corner.Outer.five
