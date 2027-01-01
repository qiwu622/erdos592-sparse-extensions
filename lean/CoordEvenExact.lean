import CoordEvenPrefix

/-! 偶位全是 1 的词的最优代价分界。此前的两个判据给出下界，
新构造独立给出 4 的上界，不使用任何有限目录或序数结论。 -/
namespace Audit592.Coord.Corner.EvenOne
open Threshold Pass
variable {w : List Nat}

def Even (w : List Nat) : Prop :=
  ∀ l x r, w=l++x::r → l.length%2=1 → x=1

theorem Even.rev (ev : Even w) (hw : WordOK w) : Even w.reverse := by
  intro l x r eq n
  have z := hw.1
  have v := congrArg List.length eq
  simp only [List.length_reverse,List.length_append,List.length_cons] at v
  apply ev r.reverse x l.reverse _ (by rw [List.length_reverse]; omega)
  simpa using congrArg List.reverse eq

theorem Even.low (ev : Even w) (hw : WordOK w) (o : OddAt w 3) : Low w := by
  obtain ⟨p,e⟩ := pack w hw.1
  obtain ⟨b,m⟩ := o.pair
  obtain ⟨v,c,u,rfl,g⟩ := first_odd p (packed_bounds hw e).firstCap ⟨b,(pair_mem e).mpr m⟩
  have k := congrArg List.dropLast e
  rw [flat_app,flat] at k
  have j : w=flat v++3::(c::flat u).dropLast := by
    simpa [List.dropLast_append_of_ne_nil] using k.symm
  have n := hw.1
  rw [j,List.length_append,flat_size,List.length_cons] at n
  obtain ⟨r,eq⟩ := even_pack (c::flat u).dropLast (by omega)
  refine ⟨v,r,by rw [eq,j],fun i m => Nat.le_of_lt_succ (g i m),?_⟩
  rintro ⟨x,y⟩ a
  obtain ⟨l,t,rfl⟩ := List.append_of_mem a
  have f := ev (flat l++[x]) y (flat t++3::(c::flat u).dropLast)
    (by simp [j,flat_app,flat]) (by rw [List.length_append,flat_size]; simp)
  exact Nat.le_of_eq f

theorem ends_one (hw : WordOK w) (h : hard w=true) (q : Low w) :
    ∃ t, w=1::t := by
  obtain ⟨v,r,e,c,l⟩ := q
  obtain ⟨a,t,_,_,f,_⟩ := endpoints_of hw
  by_cases z : a=1
  · exact ⟨t,by rw [f,z]⟩
  have k := (hw.2 a (by rw [f]; simp)).1
  exfalso
  apply ((hard_iff hw).mp h).1
  refine ⟨[],v,3,r,e,fun y m => (m.range hw).2,⟨[],3,3,rfl,by decide⟩,?_,?_⟩
  · intro x s eq i m
    have := (List.cons.inj (f.symm.trans eq)).1
    exact Nat.le_trans (c i m) (by omega)
  intro s y eq i m
  exact Nat.le_trans (l i m) (hw.2 y (by rw [eq]; simp)).1

theorem upper (hw : WordOK w) (ev : Even w) : Solo w 4 := by
  by_cases h : Solo w 3
  · obtain ⟨s,v,k⟩ := h
    exact ⟨s,v,Nat.le_trans k (by decide)⟩
  have z := (reject_iff hw).mpr h
  obtain ⟨_,_,_,_,f,l⟩ := endpoints_of hw
  have o := (hard_ends hw z f l).2.2
  have hv : WordOK w.reverse := by simpa [WordOK] using hw
  obtain ⟨r,e⟩ := ends_one hv (hard_rev hw z) ((ev.rev hw).low hv (o.rev hw))
  exact bounded hw (ev.low hw o) ⟨r.reverse,by simpa using congrArg List.reverse e⟩

def Minimum (w : List Nat) (d : Nat) :=
  (∃ s, valid w s=true ∧ cost w s=d) ∧ ∀ s, valid w s=true → d ≤ cost w s

theorem exact_four (hw : WordOK w) (k : Solo w 4) :
    Minimum w 4 ↔ hard w=true := by
  rw [decision hw]
  constructor
  · exact fun h => h.2
  intro l
  obtain ⟨s,v,c⟩ := k
  exact ⟨⟨s,v,Nat.le_antisymm c (l s v)⟩,l⟩

theorem exact_range (hw : WordOK w) (k : Solo w 4) :
    (Minimum w 2 ↔ Adjacent w) ∧
    (Minimum w 3 ↔ ¬Adjacent w ∧ (Gap w ∨ Gap w.reverse)) ∧
    (Minimum w 4 ↔ hard w=true) := by
  refine ⟨?_,?_,exact_four hw k⟩
  · rw [← exact_two hw]
    exact ⟨fun h => h.1,fun h => ⟨h,fun _ v => (lower_and_peak v).1⟩⟩
  rw [← exact_three hw,← exact_two hw]
  constructor
  · rintro ⟨⟨s,v,c⟩,l⟩
    refine ⟨?_,⟨s,v,Nat.le_of_eq c⟩⟩
    rintro ⟨t,d,e⟩
    have := l t d
    omega
  rintro ⟨no,⟨s,v,c⟩⟩
  have lo : ∀ t, valid w t=true → 3≤cost w t := by
    intro t d
    have := (lower_and_peak d).1
    have ne : cost w t ≠ 2 := fun h => no ⟨t,d,h⟩
    omega
  exact ⟨⟨s,v,Nat.le_antisymm c (lo s v)⟩,lo⟩

theorem optimal (hw : WordOK w) (ev : Even w) :
    Together w 4 ∧ (Minimum w 4 ↔ ¬ Gap w ∧ ¬ Gap w.reverse) :=
  ⟨(together_iff hw 4).mpr (upper hw ev),(exact_four hw (upper hw ev)).trans (hard_iff hw)⟩

theorem sharp :
    (∀ w, WordOK w → Even w → Together w 4) ∧
    (∃ w, WordOK w ∧ Even w ∧ Minimum w 4) := by
  refine ⟨fun _ h v => (optimal h v).1,?_⟩
  let w : List Nat := [1,1,2,1,3,1,2,1,1]
  have h : WordOK w := by unfold w WordOK; simp
  have e : Even w := by
    intro l x r eq n
    have f := congrArg (fun t : List Nat => t[l.length]?) eq
    simp only [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,List.getElem?_cons_zero] at f
    have g := congrArg List.length eq
    simp only [w,List.length_cons,List.length_nil,List.length_append] at g
    have i : l.length=1 ∨ l.length=3 ∨ l.length=5 ∨ l.length=7 := by omega
    rcases i with e|e|e|e <;> rw [e] at f <;> exact Option.some.inj f.symm
  exact ⟨w,h,e,(exact_four h (upper h e)).mpr (by decide)⟩

end Audit592.Coord.Corner.EvenOne
#print axioms Audit592.Coord.Corner.EvenOne.exact_range
#print axioms Audit592.Coord.Corner.EvenOne.optimal
#print axioms Audit592.Coord.Corner.EvenOne.sharp
