import CoordReadArc

/-! 第二条精确分界。代价不超过 3 当且仅当正读或反读有可用间隔。 -/
namespace Audit592.Coord.Corner.Pass
open Threshold
variable {i h a b : Nat} {p q l d r s : Moves} {w t u : List Nat}

theorem top_rev (hw : WordOK w) (z : ∀ i, OddAt w i → i≤h) :
    ∀ i, OddAt w.reverse i → i≤h := by
  intro i o
  apply z
  simpa using o.rev (by simpa [WordOK] using hw)

theorem strict_first (hw : WordOK w) (no : ¬Gap w) (top : ∀ i, OddAt w i → i≤h)
    (e : w=a::t) : a<h := by
  have ai : OddAt w a := ⟨[],t,rfl,e⟩
  apply Nat.lt_of_le_of_ne (top _ ai)
  rintro rfl
  have n := hw.1
  rw [e,List.length_cons] at n
  obtain ⟨z,rfl⟩ := even_pack t (by omega)
  exact no ⟨[],[],a,z,e,top,⟨[],3,3,rfl,(ai.range hw).2⟩,
    fun _ _ _ => by simp [Cap],fun _ _ _ => by simp [LastCap]⟩

theorem cannot_same (f : Frame p (l++d++r) q) (v : valid w (p++(l++d++r)++q) = true)
    (o : OddAt w h) (e : w=a::t) (g : a<h)
    (ij : i=0 ∨ i=1) (m : Miss i l) (n : Miss i r) (k : Miss 2 d) : False := by
  obtain ⟨y,s,b⟩ := top_m f v o ij
  have c := ((m.ceil a).app (start_cap f v ij m k e)).app (n.ceil a)
  exact Nat.not_le_of_lt g (Nat.le_trans b (c _ s rfl))

theorem direction (f : Frame p (l++d++r) q) (v : valid w (p++(l++d++r)++q) = true)
    (o : OddAt w h) (first : w=a::t) (last : w=u++[b]) (aa : a<h) (bb : b<h)
    (x : Side l) (y : Thin d) (z : Side r) :
    Arc a b h (tape 0 1 (l++d++r)) ∨ Arc b a h (tape 0 1 (l++d++r)).reverse := by
  rcases y with side|noc
  · have len := short x side z (narrow (trim_legal (parts v).2.1))
    exact (near len (tall_tape (top_m f v o (.inl rfl)) (.inl rfl))
      (tall_tape (top_m f v o (.inr rfl)) (.inr rfl))).arc
  rcases x with x|x <;> rcases z with z|z
  · exact (cannot_same f v o first aa (.inl rfl) x z noc).elim
  · exact .inl (through f v o first last aa bb x z noc)
  · have f' := f.rev
    have v' := valid_rev v
    rw [List.reverse_append,List.reverse_append,← List.append_assoc] at v'
    rw [List.reverse_append,List.reverse_append,← List.append_assoc r.reverse d.reverse l.reverse] at f' v'
    rw [← tape_rev,List.reverse_append,List.reverse_append,← List.append_assoc]
    exact .inr (through f' v' (o.rev (parts v).1) (s':=u.reverse) (t':=t.reverse)
      (by rw [last]; simp) (by rw [first]; simp) bb aa z.rev x.rev noc.rev)
  exact (cannot_same f v o first aa (.inr rfl) x z noc).elim

theorem necessary (v : valid w s = true) (cheap : cost w s≤3) : Gap w ∨ Gap w.reverse := by
  have hw := (parts v).1
  have hw' : WordOK w.reverse := by simpa [WordOK] using hw
  obtain ⟨h,o,top⟩ := maximum hw
  obtain ⟨a,t,e⟩ : ∃ a t, w=a::t := by
    cases w with
    | nil => exact nomatch hw.1
    | cons => exact ⟨_,_,rfl⟩
  obtain ⟨j,k⟩ := pack w hw.1
  obtain ⟨l,b,_,last⟩ := split_last k
  have last' : w.reverse=b::(flat l).reverse := by rw [last]; simp
  have top' := top_rev hw top
  by_cases f : Gap w
  · exact .inl f
  by_cases g : Gap w.reverse
  · exact .inr g
  have aa := strict_first hw f top e
  have bb := strict_first hw' g top' last'
  obtain ⟨p,m,q,rfl,frame⟩ := get_frame v
  have turns_in := frame.inside
  have k := (cost_formula v).2
  obtain ⟨u,d,r,rfl,x,y,z⟩ := strips frame.fst frame.lst (by omega)
  rcases direction frame v o e last aa bb x y z with arc|arc
  · exact .inl (decode frame v o top e last arc)
  have v' := valid_rev v
  rw [List.reverse_append,List.reverse_append,← List.append_assoc] at v'
  rw [← tape_rev] at arc
  exact .inr (decode frame.rev v' (o.rev hw) top' last' (t':=t.reverse)
    (by rw [e]; simp) arc)

theorem exact_three (hw : WordOK w) : Solo w 3 ↔ Gap w ∨ Gap w.reverse := by
  constructor
  · rintro ⟨s,v,h⟩
    exact necessary v h
  rintro (e|e)
  · obtain ⟨s,v,k⟩ := build hw e
    exact ⟨s,v,Nat.le_of_eq k⟩
  obtain ⟨s,v,k⟩ := build (by simpa [WordOK] using hw) e
  have f := valid_rev v
  have g := (cost_rev _ _).trans k
  rw [List.reverse_reverse] at f g
  exact ⟨_,f,Nat.le_of_eq g⟩

theorem shared_three (hw : WordOK w) : Together w 3 ↔ Gap w ∨ Gap w.reverse :=
  (together_iff hw 3).trans (exact_three hw)

theorem four_or_more (hw : WordOK w) :
    (∀ s, valid w s = true → 4 ≤ cost w s) ↔ ¬ Gap w ∧ ¬ Gap w.reverse := by
  rw [← not_or,← exact_three hw]
  constructor
  · rintro f ⟨s,v,b⟩
    have := f s v
    omega
  intro g s v
  have : ¬cost w s≤3 := fun k => g ⟨s,v,k⟩
  omega

end Audit592.Coord.Corner.Pass
#print axioms Audit592.Coord.Corner.Pass.necessary
#print axioms Audit592.Coord.Corner.Pass.shared_three
#print axioms Audit592.Coord.Corner.Pass.four_or_more
