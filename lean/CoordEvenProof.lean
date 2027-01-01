import CoordEvenPlay

/-! 只约束第一个奇位 3 之前的偶位。最后一个偶位可以任取高度，
它吸收 AC 前段中所有 C 的动作。 -/
namespace Audit592.Coord.Corner.EvenOne
open Codes Threshold Pass
variable {p q r t u : Pairs} {w : List Nat} {e : Nat}

theorem playBCend (hp : LastCap p e) (hq : Cap q 1) (hu : Bounds u) (hr : Bounds r)
    (last : ∃ v z, u=v++[(z,3)]) (endT : ∃ s x, t=s++[(x,e)]) :
    tape 1 2 (play t p q u r) = (1,3)::(2,3)::act 1 2 (t++[(1,3)]) [(1,3)] := by
  obtain ⟨s,k,rfl⟩ := endT
  have g : tape 1 2 (act 1 2 (s++[(k,e)]) (pauseA p q u r)) =
      act 1 2 ((s++[(k,e)])++[(1,3)]) [(1,3)] := by
    rw [act_app,act_app,act_app,act,act,act,act,act,act]
    refine full (by decide) ?_ s
    rw [visible _ _ (.inl rfl),pauseA,frontSecond (.inr rfl) (by decide) (by decide) hp,
      visible _ _ (.inr rfl),midBC hq hu hr last]
    rfl
  rw [play,hidden _ _ (by decide) (by decide),visible _ _ (.inl rfl),
      visible _ _ (.inr rfl),g]
  cases s with
  | nil => rfl
  | cons i s => cases i; rfl

theorem four (ab : w=1::(flat q++1::3::flat r))
    (ac : flat (p++(2,1)::u)=w++[3]) (bc : w=flat t++[1]) :
    cost w (play t p q u r) = 4 := by
  have i := congrArg List.length ab
  have j := congrArg List.length ac
  have k := congrArg List.length bc
  simp only [List.length_append,List.length_cons,List.length_nil,flat_size] at i j k
  simp only [cost,pad,play,pauseA,centre,tail,across,finish,act_size,List.length_append,
    List.length_cons,List.length_nil]
  omega

theorem build4 (hw : WordOK w) (ab : w=1::(flat q++1::3::flat r))
    (ac : flat (p++(2,1)::u)=w++[3]) (bc : w=flat t++[1])
    (hp : Cap p 1) (cp : LastCap p e) (hq : Cap q 1) (cq : LastCap q 2)
    (endT : ∃ s x, t=s++[(x,e)]) :
    valid w (play t p q u r) = true ∧ cost w (play t p q u r) = 4 := by
  have ht : Bounds t := bounded_flat (fun i hi => hw.2 i (by rw [bc]; simp [hi]))
  have hr : Bounds r := bounded_flat (fun i hi => hw.2 i (by rw [ab]; simp [hi]))
  have dq : Bounds q := bounded_flat (fun i hi => hw.2 i (by rw [ab]; simp [hi]))
  have d := packed_bounds hw ac
  have dp : Bounds p := fun i hi => d _ (List.mem_append.mpr (.inl hi))
  have du : Bounds u := fun i hi => d _ (List.mem_append.mpr (.inr (List.mem_cons_of_mem _ hi)))
  have last : ∃ v z, u=v++[(z,3)] := by
    obtain ⟨v,z,cut,_⟩ := split_last ac
    rw [←List.reverse_reverse u] at cut ⊢
    generalize u.reverse = l at cut ⊢
    cases l with
    | nil =>
      have g := congrArg List.getLast? cut
      simp at g
    | cons i l =>
      rw [List.reverse_cons] at cut
      change p ++ (((2,1)::l.reverse)++[i]) = _ at cut
      rw [← List.append_assoc] at cut
      have g := congrArg List.getLast? cut
      simp only [List.getLast?_concat,Option.some.injEq] at g
      rw [List.reverse_cons,g]
      exact ⟨_,_,rfl⟩
  refine ⟨?_,four ab ac bc⟩
  simp only [valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq]
  refine ⟨⟨⟨⟨⟨hw.1,hw.2⟩,legalPlay ht dp dq du hr⟩,?_⟩,?_⟩,?_⟩
  · rw [playAB ht hp du]
    have g := fits_act (a:=1) (b:=0) (s:=(1,1)::(0,3)::finish r)
      (w:=1::3::(flat r++[4,4])) q (by simp [fits,suffix_fits])
    simpa [ab,pad,fits] using g
  · rw [playAC ht cq hr]
    exact reads 0 2 3 ac
  · rw [playBCend cp hq du hr last endT]
    exact reads 1 2 3 (by rw [flat_app,bc]; simp [flat])

end Audit592.Coord.Corner.EvenOne
#print axioms Audit592.Coord.Corner.EvenOne.build4
