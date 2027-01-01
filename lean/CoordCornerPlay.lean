import CoordCorner

/-! 右邻不低于某个最大奇位时可直接用两个双标记。最后一个奇位的右邻为自由端。 -/
namespace Audit592.Coord.Corner
open Threshold

def Right (w : List Nat) : Prop :=
  ∃ p h k q, Peak p h k q ∧ flat (p ++ (h,k)::q) = w ++ [3]

variable {p q d : Pairs} {w : List Nat} {h k : Nat}

theorem split_last (e : flat d = w ++ [3]) :
    ∃ t z, d=t++[(z,3)] ∧ w=flat t++[z] := by
  rw [← List.reverse_reverse d] at e ⊢
  generalize d.reverse = u at e ⊢
  cases u with
  | nil => simp [flat] at e
  | cons a t =>
    rcases a with ⟨x,y⟩
    rw [List.reverse_cons] at e ⊢
    rw [flat_app,flat,flat] at e
    have u : (flat t.reverse++[x])++[y]=w++[3] := by simpa using e
    have hy : y=3 := by
      have f := congrArg List.getLast? u
      simpa using f
    subst y
    exact ⟨t.reverse,x,rfl,(List.append_cancel_right u).symm⟩

theorem reads (a b endHeight : Nat) (e : flat d = w ++ [3]) :
    fits a b (pad w) ((a,3)::(b,3)::act a b d [(a,endHeight)]) = true := by
  obtain ⟨t,z,rfl,rfl⟩ := split_last e
  rw [act_app]
  have g := fits_act (a:=a) (b:=b) (s:=[(a,z),(b,3),(a,endHeight)]) (w:=[z,4,4]) t
    (by simp [fits])
  simpa [pad,act,fits] using g

theorem play_cost (e : flat (p++(h,k)::q) = w ++ [3]) :
    cost w (play p h k q) = 2 := by
  have len := (flat_size (p++(h,k)::q)).symm.trans (congrArg List.length e)
  simp only [List.length_append,List.length_cons,List.length_nil] at len
  simp only [cost,pad,play,centre,stop,act_size,List.length_append,List.length_cons,List.length_nil]
  omega

theorem Peak.valid_play (m : Peak p h k q) (e : flat (p++(h,k)::q) = w ++ [3])
    (hw : WordOK w) : valid w (play p h k q) = true := by
  obtain ⟨t,z,l,_⟩ := split_last e
  obtain ⟨y,f⟩ := m.bc
  simp only [valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq]
  exact ⟨⟨⟨⟨⟨hw.1,hw.2⟩,m.legal⟩,by rw [m.ab]; exact reads 0 1 3 e⟩,
    by rw [m.ac ⟨t,z,l⟩]; exact reads 0 2 3 e⟩,by rw [f]; exact reads 1 2 y e⟩

theorem cheap (hw : WordOK w) (c : Right w) :
    ∃ xs, valid w xs = true ∧ cost w xs = 2 := by
  obtain ⟨p,h,k,q,m,e⟩ := c
  exact ⟨_,m.valid_play e hw,play_cost e⟩

theorem together (hw : WordOK w) (c : Right w) : Together w 2 := by
  obtain ⟨xs,h,e⟩ := cheap hw c
  exact (together_iff hw 2).mpr ⟨xs,h,Nat.le_of_eq e⟩

end Audit592.Coord.Corner
#print axioms Audit592.Coord.Corner.cheap
#print axioms Audit592.Coord.Corner.together
