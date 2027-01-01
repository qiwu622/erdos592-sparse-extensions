import CoordPairBlocks

/-! 从未来首次出现的顺序反向搭建动作。三个位置各有一个布尔量，
为真表示首游程在更早部分已经达标，后缀只须不越界。 -/
namespace Audit592.Coord.Mix
open Codes Corner Threshold
abbrev Word := List Nat
abbrev Play := List Move

structure Order3 (a b c : Nat) : Prop where
  la : a<3
  lb : b<3
  lc : c<3
  ab : a≠b
  ac : a≠c
  bc : b≠c

def Match (f : Bool) (x h : Nat) : Prop := x=4 ∨ h≤x ∧ (f=true ∨ x=h)

def View (a b : Nat) (f : Bool) (X : Word) (s : Play) : Prop :=
  ∃ x xs h l, X=x::xs ∧ tape a b s=(a,h)::l ∧ Match f x h ∧ fits b a xs l=true

def Real (a b c : Nat) (u v w : Bool) (X Y Z : Word) (n : Nat) : Prop :=
  ∃ s : Play, legal 3 s=true ∧ (∀ h t, s=(c,h)::t → False) ∧
    View a b u X s ∧ View a c v Y s ∧ View b c w Z s ∧
    X.length+Y.length+Z.length ≤ s.length+2+n

variable {a b c x y h k n : Nat} {s : Play} {X Y Z : Word} {u v w : Bool}

theorem Order3.stay (o : Order3 a b c) : Order3 b a c :=
  ⟨o.lb,o.la,o.lc,o.ab.symm,o.bc,o.ac⟩
theorem Order3.turn (o : Order3 a b c) : Order3 b c a :=
  ⟨o.lb,o.lc,o.la,o.bc,o.ab.symm,o.ac.symm⟩

theorem Match.full (m : Match false x h) : x=4 ∨ x=h := by
  rcases m with r|⟨_,p|q⟩
  · exact .inl r
  · contradiction
  exact .inr q

theorem View.done (r : View a b false X s) : fits a b X (tape a b s)=true := by
  obtain ⟨i,t,z,l,rfl,e,m,q⟩ := r
  rw [e]
  rcases m.full with rfl|rfl <;> simp [fits,q]

theorem add (ne : a≠b) (m : Match u x h) (r : View b a false X s) :
    View a b u (x::X) ((a,h)::s) := by
  obtain ⟨v,t,z,l,rfl,e,m',q⟩ := r
  refine ⟨x,_,h,(b,z)::l,rfl,?_,m,?_⟩
  · have f : tape a b s=tape b a s := by simp [tape,Bool.or_comm]
    rw [visible _ _ (.inl rfl),f,e]
    simp [prependRun,ne]
  rcases m'.full with rfl|rfl <;> simp [fits,q]

theorem skip (na : a≠b) (nb : a≠c) (r : View b c u X s) (h : Nat) :
    View b c u X ((a,h)::s) := by
  simpa only [View,hidden _ _ na nb] using r

theorem retain (le : y=4 ∨ h≤y) (gate : w=true → v=true ∨ y=4 ∨ y=h)
    (r : View a c w (y::Y) s) : View a c v (y::Y) ((a,h)::s) := by
  obtain ⟨i,t,z,l,g,e,m,q⟩ := r
  obtain ⟨rfl,rfl⟩ := List.cons.inj g
  refine ⟨_,_,max h z,l,rfl,?_,?_,q⟩
  · rw [visible _ _ (.inl rfl),e]; simp [prependRun]
  rcases le with f|f
  · exact .inl f
  rcases m with d|⟨k,j|j⟩
  · exact .inl d
  · rcases gate j with p|p|p
    · exact .inr ⟨by omega,.inl p⟩
    · exact .inl p
    exact .inr ⟨by omega,.inr (by omega)⟩
  exact .inr ⟨by omega,.inr (by omega)⟩

theorem head_ne (r : View b a u X s) (ne : a≠b) : ∀ h t, s=(a,h)::t → False := by
  rintro h t rfl
  obtain ⟨_,_,_,_,_,e,_⟩ := r
  rw [visible _ _ (.inr rfl)] at e
  generalize tape b a t = l at e
  cases l with
  | nil => simp [prependRun,ne] at e
  | cons j l =>
    cases j
    simp only [prependRun] at e
    split at e <;> simp [ne] at e

theorem push (l : a<3) (d : 1≤h ∧ h≤3) (g : legal 3 s=true)
    (ne : ∀ j t, s=(a,j)::t → False) : legal 3 ((a,h)::s)=true := by
  have na : a≠3 := by omega
  cases s with
  | nil => simp [legal,l,na,d]
  | cons p s =>
    obtain ⟨i,v⟩ := p
    have k : i≠a := fun e => ne v s (by rw [e])
    simp only [legal,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at *
    exact ⟨⟨⟨⟨l,na⟩,d.1⟩,d.2⟩,⟨⟨⟨g.1.1.1.1,k⟩,g.1.1.2⟩,g.1.2⟩,g.2⟩

theorem stay (o : Order3 a b c) (d : 1≤h ∧ h≤3) (m : Match u x h)
    (le : y=4 ∨ h≤y) {z : Bool} (gate : z=true → v=true ∨ y=4 ∨ y=h)
    (r : Real b a c false w z X Z (y::Y) n) : Real a b c u v w (x::X) (y::Y) Z n := by
  obtain ⟨s,g,_,f,j,k,l⟩ := r
  refine ⟨(a,h)::s,push o.la d g (head_ne f o.ab),?_,add o.ab m f,
    retain le gate k,skip o.ab o.ac j _,?_⟩
  · intro i t e; exact o.ac (congrArg Prod.fst (List.cons.inj e).1)
  simp only [List.length_cons] at l ⊢
  omega

theorem turn (o : Order3 a b c) (d : 1≤h ∧ h≤3) (m : Match u x h) (p : Match v y h)
    (r : Real b c a w false false Z X Y n) : Real a b c u v w (x::X) (y::Y) Z (n+1) := by
  obtain ⟨s,g,ne,f,j,k,l⟩ := r
  refine ⟨(a,h)::s,push o.la d g ne,?_,add o.ab m j,add o.ac p k,skip o.ab o.ac f _,?_⟩
  · intro i t e; exact o.ac (congrArg Prod.fst (List.cons.inj e).1)
  simp only [List.length_cons]
  omega

theorem result {t : Word} (hw : WordOK t)
    (r : Real 0 1 2 false false false (pad t) (pad t) (pad t) (n+1)) :
    ∃ s, valid t s=true ∧ cost t s≤n := by
  obtain ⟨s,g,_,x,y,z,l⟩ := r
  refine ⟨s,?_,by unfold cost; omega⟩
  simp only [valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq]
  exact ⟨⟨⟨⟨⟨hw.1,hw.2⟩,g⟩,x.done⟩,y.done⟩,z.done⟩

end Audit592.Coord.Mix
#print axioms Audit592.Coord.Mix.turn
#print axioms Audit592.Coord.Mix.stay
