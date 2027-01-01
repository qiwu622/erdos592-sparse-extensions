import CoordPositions

/-! 代价至多 2 时，两个阈值上分别存在实现已经足够。 -/
namespace Audit592.Coord.Corner
open Threshold
variable {w : List Nat} {x y n : Nat}

theorem cut_ok (hw : WordOK w) (n : Nat) : WordOK (w.map (cut n)) := by
  refine ⟨by simpa using hw.1,?_⟩
  intro a h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  unfold cut
  split <;> omega

theorem OddAt.cut_at (o : OddAt w x) (n : Nat) : OddAt (w.map (cut n)) (cut n x) := by
  obtain ⟨l,t,e,rfl⟩ := o
  exact ⟨l.map (cut n),t.map (cut n),by simpa using e,by rw [List.map_append,List.map_cons]⟩

theorem uncut (e : NextTo (w.map (cut n)) x y) :
    ∃ i j, NextTo w i j ∧ cut n i=x ∧ (cut n j=y ∨ j=3) := by
  obtain ⟨p,q,l,h⟩ := e
  suffices aux : ∀ r v : List Nat, v.map (cut n) ++ [3]=r++x::y::q →
      ∃ a i j t, a.length=r.length ∧ v++[3]=a++i::j::t ∧ cut n i=x ∧ (cut n j=y ∨ j=3) by
    obtain ⟨a,i,j,t,f,g,b,c⟩ := aux p w h
    exact ⟨_,_,⟨_,_,by rwa [f],g⟩,b,c⟩
  intro r
  induction r with
  | nil =>
    intro v e
    cases v with
    | nil => simp at e
    | cons i v =>
      cases v with
      | nil =>
        simp at e
        exact ⟨[],i,3,[],rfl,rfl,e.1,.inr rfl⟩
      | cons j t =>
        simp at e
        exact ⟨[],i,j,t++[3],rfl,rfl,e.1,.inl e.2.1⟩
  | cons z r ih =>
    intro v e
    cases v with
    | nil =>
      have := congrArg List.length e
      simp at this
    | cons i v =>
      simp only [List.cons_append,List.map_cons,List.cons.injEq] at e
      obtain ⟨a,u,j,t,f,g,b,c⟩ := ih v e.2
      exact ⟨i::a,u,j,t,by simp [f],by rw [List.cons_append,g]; rfl,b,c⟩

/-- 有奇位 3 时只看上阈值。否则只看下阈值。 -/
def Deciding (w : List Nat) (n : Nat) : Prop :=
  (n=3 ∧ OddAt w 3) ∨ (n=2 ∧ ¬OddAt w 3)

theorem Deciding.rev (d : Deciding w n) (hw : WordOK w) : Deciding w.reverse n := by
  rcases d with ⟨rfl,h⟩|⟨rfl,h⟩
  · exact .inl ⟨rfl,h.rev hw⟩
  refine .inr ⟨rfl,fun g => h ?_⟩
  simpa using g.rev (by simpa [WordOK] using hw)

theorem Deciding.reflect (d : Deciding w n) (hw : WordOK w) (u : 1≤y)
    (h : ∀ i, OddAt w i → cut n i ≤ cut n y) (x : Nat) (e : OddAt w x) :
    x ≤ y := by
  have q := e.range hw
  rcases d with ⟨rfl,p⟩|⟨rfl,p⟩
  · have z := h 3 p
    unfold cut at z
    split at z <;> split at z <;> omega
  have lt : x≠3 := by intro eq; subst x; contradiction
  have z := h x e
  unfold cut at z
  split at z <;> split at z <;> omega

theorem Deciding.lift_right (d : Deciding w n) (hw : WordOK w)
    (u : Right (w.map (cut n))) : Right w := by
  obtain ⟨x,y,t,g⟩ := (right_iff (cut_ok hw n)).mp u
  obtain ⟨a,b,l,rfl,h⟩ := uncut t
  have p : 1≤a := (l.odd.range hw).1
  have q : 1≤b := by
    obtain ⟨s,v,_,e⟩ := l
    have mem : b ∈ w++[3] := by rw [e]; simp
    rcases List.mem_append.mp mem with f|f
    · exact (hw.2 _ f).1
    simp at f
    omega
  apply (right_iff hw).mpr
  refine ⟨a,b,l,fun i r => ⟨d.reflect hw p (fun j k => (g _ (k.cut_at n)).1) i r,?_⟩⟩
  rcases h with rfl|rfl
  · exact d.reflect hw q (fun j k => (g _ (k.cut_at n)).2) i r
  exact (r.range hw).2

theorem Deciding.lift (d : Deciding w n) (hw : WordOK w)
    (u : Adjacent (w.map (cut n))) : Adjacent w := by
  rcases u with l|l
  · exact .inl (d.lift_right hw l)
  apply Or.inr
  apply (d.rev hw).lift_right (by simpa [WordOK] using hw)
  simpa [List.map_reverse] using l

def Solo (w : List Nat) (D : Nat) : Prop := ∃ s, valid w s = true ∧ cost w s ≤ D

theorem project_solo {D : Nat} (hw : WordOK w) (s : Solo w D) (n : Nat) :
    Solo (w.map (cut n)) D := by
  obtain ⟨x,v,c⟩ := s
  obtain ⟨y,g,t⟩ := Schedules.project (r:=x.map Prod.fst) ⟨_,v,rfl⟩ hw n
  refine ⟨y,g,?_⟩
  rw [← formula,t]
  simpa [charge,cost,pad] using c

theorem separate_two (hw : WordOK w) (D : Nat) (b : D ≤ 2) :
    Together w D ↔ Solo (w.map (cut 2)) D ∧ Solo (w.map (cut 3)) D := by
  constructor
  · intro g
    have s := (together_iff hw D).mp g
    exact ⟨project_solo hw s 2,project_solo hw s 3⟩
  rintro ⟨l,u⟩
  have lift : ∀ n, Deciding w n → Solo (w.map (cut n)) D → Together w D := by
    rintro n t ⟨s,v,c⟩
    have h := lower_and_peak v
    have eq : D=2 := by omega
    rw [eq,joint_two hw]
    exact t.lift hw (h.2 (by omega))
  by_cases c : OddAt w 3
  · exact lift _ (.inl ⟨rfl,c⟩) u
  exact lift _ (.inr ⟨rfl,c⟩) l

end Audit592.Coord.Corner
#print axioms Audit592.Coord.Corner.separate_two
