import CoordOuterDeep

/-! 统一覆盖所有偶位不超过 2 的奇长三值词。完全通过词上的切分与拼接实现。 -/
namespace Audit592.Coord.Corner.Outer
open Threshold Pass
variable {w : List Nat} {p s t l r v : Pairs} {x y : Nat}

def EvenTwo (w : List Nat) : Prop :=
  ∀ a x b, w=a++x::b → a.length%2=1 → x≤2

theorem EvenTwo.rev (k : EvenTwo w) (hw : WordOK w) : EvenTwo w.reverse := by
  intro a x b f n
  have z := hw.1
  have h := congrArg List.length f
  simp only [List.length_reverse,List.length_append,List.length_cons] at h
  apply k b.reverse x a.reverse _ (by rw [List.length_reverse]; omega)
  simpa using congrArg List.reverse f

theorem EvenTwo.pairs (k : EvenTwo w) {X : List Nat} (e : w=flat v++X) : LastCap v 2 := by
  rintro ⟨x,y⟩ m
  obtain ⟨l,t,rfl⟩ := List.append_of_mem m
  exact k (flat l++[x]) y (flat t++X) (by simp [e,flat_app,flat]) (by simp [flat_size])

theorem EvenTwo.close (k : EvenTwo w) (hw : WordOK w) (e : ∃ a, w=a++[x]) :
    EndAt w x 2 := by
  obtain ⟨a,rfl⟩ := e
  have n := hw.1
  simp at n
  obtain ⟨p,rfl⟩ := even_pack a (by omega)
  exact ⟨p,rfl,k.pairs rfl⟩

theorem two_case (hw : WordOK w) (k : EvenTwo w) (o : OddAt w 3)
    (e : w=flat (l++(2,y)::s)++3::flat t) (c : Cap (l++(2,y)::s) 2)
    (h : HitR (l++(2,y)::s) 2) (cl : Cap l 1) : Choices w := by
  have j : w=flat l++2::y::(flat s++3::flat t) := by simp [e,flat_app,flat]
  have dl : Bounds l := bounded_flat fun i m => hw.2 _ (by rw [j]; simp [m])
  have ds : Bounds s := bounded_flat fun i m => hw.2 _ (by rw [j]; simp [m])
  have kl : LastCap l 2 := k.pairs j
  have cs : Cap s 2 := fun i m => c _ (List.mem_append.mpr (.inr (List.mem_cons_of_mem _ m)))
  have ls : LastCap s 2 := fun i m => h.1 _ (List.mem_append.mpr (.inr (List.mem_cons_of_mem _ m)))
  have hy : y≤2 := h.1 (2,y) (by simp)
  obtain ⟨b,z,f⟩ := rest s t
  obtain ⟨v,g⟩ := even_pack (y::(flat s++3::flat t)) (by simp [flat_size]; omega)
  have a : w=flat l++2::flat v := by rw [g,j]
  have m := moveMiddle hw o k a cl kl
  refine ⟨⟨2,v,takeFront a cl,Nat.le_refl _⟩,.inr ⟨⟨y,b,z,takeFront (p:=l) (by rw [← f,j]) cl⟩,?_⟩⟩
  rcases weak_or_hit kl with one|hit
  · refine .inl ⟨mirror (l++(2,y)::s),mirror l,⟨mirror t,?_⟩,revHitL h,
      revHitR ⟨c,y,by simp⟩,m,revCap one,revLast cl⟩
    simp [mirror_flat,e]
  refine .inr ⟨getBend dl cl hit m,backE j dl cl hit cs ls hy,?_⟩
  by_cases eq : y=2
  · subst y
    exact .inl ⟨[],b,z,takeFront (p:=l) (by rw [← f,j]; rfl) cl,by simp [Cap],by simp [LastCap]⟩
  have gy := (hw.2 y (by rw [j]; simp)).1
  have eq1 : y=1 := by omega
  subst y
  rcases weak_or_hit ls with one|high
  · exact .inr ⟨getD j dl cl hit,backD j dl cl hit cs one⟩
  exact .inl (getE j cl ds cs high)

theorem firstCut (hw : WordOK w) (k : EvenTwo w) (o : OddAt w 3)
    (e : w=flat p++3::flat t) (c : Cap p 2) (end1 : ∃ a, w=a++[1]) :
    Solo w 4 ∨ Choices w := by
  have d : Bounds p := bounded_flat fun i m => hw.2 _ (by rw [e]; simp [m])
  rcases weak_or_hit (k.pairs e) with one|hit
  · exact .inl (EvenOne.bounded hw ⟨p,t,e,c,one⟩ end1)
  right
  rcases split_odd c with low|⟨l,y,s,rfl,cl⟩
  · obtain ⟨x,m⟩ := hit.2
    have eq : x=1 := Nat.le_antisymm (low _ m) (d _ m).1.1
    exact ⟨⟨3,t,takeFront e low,by decide⟩,
      .inl ⟨mirror p,⟨mirror t,by simp [e,mirror_flat]⟩,revCap hit.1,revHitR ⟨low,2,by rwa [← eq]⟩⟩⟩
  exact two_case hw k o e c hit cl

theorem at_one (hw : WordOK w) (k : EvenTwo w) (h : hard w=true)
    (end1 : ∃ a, w=a++[1]) : Middle w [1] ∧ (Solo w 4 ∨ Choices w) := by
  obtain ⟨v,e,z⟩ := k.close hw end1
  have hv := v_top hw e (by decide) h
  refine ⟨⟨v,e,hv,z⟩,?_⟩
  obtain ⟨p,x,r,rfl,d⟩ := first_odd v hv.1 hv.2
  obtain ⟨t,g⟩ := even_pack (x::(flat r++[1])) (by simp [flat_size]; omega)
  have o : OddAt w 3 := (sees_top w).mp ((Bool.and_eq_true _ _).mp
    ((Bool.and_eq_true _ _).mp h).1).1
  exact firstCut hw k o (p:=p) (t:=t) (by simp [e,flat_app,flat,g])
    (fun i m => Nat.le_of_lt_succ (d i m)) end1

theorem upper (hw : WordOK w) (k : EvenTwo w) : Solo w 8 := by
  by_cases x : Solo w 3
  · exact relax x (by decide)
  have h := (reject_iff hw).mpr x
  have hr : WordOK w.reverse := by simpa [WordOK] using hw
  obtain ⟨a,t,u,b,f,l⟩ := endpoints_of hw
  obtain ⟨ha,hb,_⟩ := hard_ends hw h f l
  have first : ∃ s, w.reverse=s++[a] := ⟨t.reverse,by simp [f]⟩
  rcases ha with rfl|rfl
  · rcases hb with rfl|rfl
    · obtain ⟨b,q|q⟩ := at_one hw k h ⟨u,l⟩
      · exact relax q (by decide)
      obtain ⟨g,r|r⟩ := at_one hr (k.rev hw) (hard_rev hw h) first
      · simpa using revSolo (relax r (e:=8) (by decide))
      exact both_ends hw q r g b
    exact relax (five hw (k.close hw ⟨u,l⟩)) (by decide)
  simpa using revSolo (relax (five hr ((k.rev hw).close hr first)) (e:=8) (by decide))

theorem common (hw : WordOK w) (k : EvenTwo w) : Together w 8 :=
  (together_iff hw 8).mpr (upper hw k)

end Audit592.Coord.Corner.Outer
#print axioms Audit592.Coord.Corner.Outer.upper
#print axioms Audit592.Coord.Corner.Outer.common
