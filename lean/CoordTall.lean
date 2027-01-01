import CoordFirstCap

/-! 两个角色都在内部达到最高奇位值。AB 投影保留这个事实。 -/
namespace Audit592.Coord.Corner.Pass
open Codes Threshold
variable {i a b h k : Nat} {p m q l d r s : Moves} {w : List Nat}

def Tall (i h : Nat) (s : Moves) : Prop := ∃ y, (i,y)∈s ∧ h≤y

theorem tall_or (i h : Nat) (s : Moves) : Tall i h s ∨ Ceiling i (h-1) s := by
  by_cases u : Tall i h s
  · exact .inl u
  refine .inr ?_
  rintro ⟨j,k⟩ g (rfl : j=i)
  have := mt (fun v => (show Tall j h s from ⟨k,g,v⟩)) u
  change k ≤ h-1
  omega

theorem top_m (f : Frame p m q) (v : valid w (p++m++q) = true)
    (o : OddAt w h) (ij : i=0 ∨ i=1) : Tall i h m := by
  rcases tall_or i h m with y|z
  · exact y
  obtain ⟨d,g⟩ := pack w (parts v).1.1
  have u := (cap_iff g).mp (f.cap v g ij z) h o
  have := o.range (parts v).1
  omega

theorem more (u : Tall i h s) (j k : Nat) :
    Tall i h (prependRun Nat.max j k s) := by
  obtain ⟨y,e,b⟩ := u
  cases s with
  | nil => contradiction
  | cons x s =>
    obtain ⟨a,l⟩ := x
    by_cases same : j=a
    · subst j
      rcases List.mem_cons.mp e with g|g
      · cases g
        exact ⟨Nat.max k y,by simp [prependRun],Nat.le_trans b (Nat.le_max_right _ _)⟩
      exact ⟨y,by simp [prependRun,g],b⟩
    exact ⟨y,by rw [prependRun,ite_eq_right same]; exact List.mem_cons_of_mem _ e,b⟩

theorem tall_tape (u : Tall i h s) (ij : i=0 ∨ i=1) : Tall i h (tape 0 1 s) := by
  induction s with
  | nil => simp [Tall] at u
  | cons x s ih =>
    obtain ⟨j,k⟩ := x
    obtain ⟨y,e,b⟩ := u
    rcases List.mem_cons.mp e with eq|l
    · cases eq
      rw [visible _ _ ij]
      cases tape 0 1 s with
      | nil => exact ⟨_,List.mem_cons_self,b⟩
      | cons z t =>
        cases z
        rw [prependRun]
        split
        · exact ⟨_,List.mem_cons_self,Nat.le_trans b (Nat.le_max_left _ _)⟩
        exact ⟨_,List.mem_cons_self,b⟩
    have g := ih ⟨_,l,b⟩
    by_cases y : j=0 ∨ j=1
    · rw [visible _ _ y]; exact more g j k
    rw [hidden _ _ (by omega : j≠0) (by omega : j≠1)]
    exact g

def Narrow (s : Moves) := ∀ x ∈ s, x.1<3

theorem narrow (ok : legal i s = true) : Narrow s := by
  induction s generalizing i with
  | nil => simp [Narrow]
  | cons x s ih =>
    cases x
    simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact List.forall_mem_cons.mpr ⟨ok.1.1.1.1,ih ok.2⟩

theorem impact (ij : i=0 ∨ i=1) (no : Miss (1-i) s) (z : Narrow s) (t : Moves) :
    (tape 0 1 (s++t) = tape 0 1 t ∧ Miss i s) ∨
    ∃ y, Ceiling i y s ∧ tape 0 1 (s++t) = prependRun Nat.max i y (tape 0 1 t) := by
  by_cases u : Has i s
  · exact .inr (one_side ij (fun x h => by have := z x h; have := no x h; omega) u t)
  have g := miss_of_not_has u
  refine .inl ⟨?_,g⟩
  clear z u
  induction s with
  | nil => rfl
  | cons x s ih =>
    obtain ⟨j,k⟩ := x
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp no
    obtain ⟨c,d⟩ := List.forall_mem_cons.mp g
    change j≠1-i at a
    change j≠i at c
    rw [List.cons_append,hidden _ _ (by omega : j≠0) (by omega : j≠1)]
    exact ih b d

theorem sides (u : Side s) (z : Narrow s) (t : Moves) :
    (tape 0 1 (s++t)).length ≤ (tape 0 1 t).length+1 := by
  obtain ⟨i,e,f⟩ : ∃ i, (i=0 ∨ i=1) ∧ Miss (1-i) s := by
    rcases u with y|y
    · exact ⟨1,.inr rfl,y⟩
    exact ⟨0,.inl rfl,y⟩
  rcases impact e f z t with ⟨g,_⟩|⟨y,_,g⟩
  · rw [g]; omega
  rw [g]
  cases tape 0 1 t with
  | nil => exact Nat.le_refl _
  | cons x l =>
    cases x
    rw [prependRun]
    split <;> simp

theorem short (u : Side l) (v : Side d) (g : Side r) (z : Narrow (l++d++r)) :
    (tape 0 1 (l++d++r)).length ≤ 3 := by
  have a : Narrow l := fun x h => z _ (by simp [h])
  have b : Narrow d := fun x h => z _ (by simp [h])
  have c : Narrow r := fun x h => z _ (by simp [h])
  have y := sides g c []
  rw [List.append_nil] at y
  change (tape 0 1 r).length ≤ 0+1 at y
  have := sides v b r
  have := sides u a (d++r)
  rw [List.append_assoc]
  omega

end Audit592.Coord.Corner.Pass
#print axioms Audit592.Coord.Corner.Pass.short
