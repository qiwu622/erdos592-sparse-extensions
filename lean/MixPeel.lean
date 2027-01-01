import MixProgram
import CoordTurns

/-! 从真实动作表反读指令。每条带始终带着最后的自由位。
删去一个动作有两种结果，开新游程或合并到后继。 -/
namespace Audit592.Coord.Mix.Inverse
open Codes Corner Threshold

variable {a b c x y h j : Nat} {u v : Bool} {s : Play} {X Y : Word}

structure Ready (X : Word) : Prop where
  range : Range X
  last : X.getLast? = some 4

theorem Ready.tail (r : Ready (x::X)) (e : X≠[]) : Ready X := by
  refine ⟨(List.forall_mem_cons.mp r.range).2,?_⟩
  cases X with
  | nil => contradiction
  | cons => exact r.last

theorem Ready.single (r : Ready X) (n : X.length = 1) : X = [4] := by
  obtain ⟨ys,e⟩ := List.getLast?_eq_some_iff.mp r.last
  rw [e] at n
  simp at n
  simpa [n] using e

theorem Ready.head (r : Ready (x::X)) : 1≤x ∧ x≤4 :=
  r.range x (List.mem_cons_self ..)

theorem readView (k : X≠[]) (f : fits a b X (tape a b s)) : View a b false X s := by
  cases X with
  | nil => contradiction
  | cons x X =>
    generalize g : tape a b s = p at f
    cases p with
    | nil => contradiction
    | cons i p =>
      obtain ⟨i,h⟩ := i
      simp only [fits,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at f
      obtain ⟨⟨rfl,l⟩,t⟩ := f
      refine ⟨x,X,h,p,rfl,g,?_,t⟩
      rcases l with e|e
      · exact .inl e
      exact .inr ⟨by omega,.inr e⟩

theorem viewLen (r : View a b u X s) : (tape a b s).length=X.length := by
  obtain ⟨x,xs,h,t,rfl,e,_,g⟩ := r
  rw [e,List.length_cons,List.length_cons,fits_len g]

theorem flipTape (a b : Nat) (s : Play) : tape a b s = tape b a s := by
  simp [tape,Bool.or_comm]

theorem peel (ab : a≠b) (r : View a b u (x::X) ((a,h)::s))
    (g : tape a b s = (b,j)::t) :
    Match u x h ∧ X≠[] ∧ View b a false X s := by
  obtain ⟨x',xs,i,l,e,p,m,f⟩ := r
  obtain ⟨rfl,rfl⟩ := List.cons.inj e
  rw [visible _ _ (.inl rfl),g] at p
  simp only [prependRun,ab,↓reduceIte,List.cons.injEq,Prod.mk.injEq] at p
  obtain ⟨⟨_,rfl⟩,rfl⟩ := p
  have k : X≠[] := by rintro rfl; contradiction
  refine ⟨m,k,readView k ?_⟩
  rwa [flipTape,g]

theorem merge (hy : y≤4) (f : Match u x h) (r : View a c v (y::Y) ((a,h)::s))
    (g : tape a c s = (a,j)::t) :
    (y=4 ∨ h≤y) ∧ View a c (v || decide (y≤x)) (y::Y) s := by
  obtain ⟨y',ys,i,l,e,p,m,k⟩ := r
  obtain ⟨rfl,rfl⟩ := List.cons.inj e
  rw [visible _ _ (.inl rfl),g] at p
  simp only [prependRun,↓reduceIte,List.cons.injEq,Prod.mk.injEq] at p
  obtain ⟨⟨_,rfl⟩,rfl⟩ := p
  change Match v y (max h j) at m
  refine ⟨?_,y,Y,j,t,rfl,g,?_,k⟩
  · unfold Match at m
    omega
  unfold Match at *
  simp only [Bool.or_eq_true,decide_eq_true_eq]
  rcases m with a|⟨b,e|e⟩
  · exact .inl a
  · exact .inr ⟨by omega,.inl (.inl e)⟩
  rcases f with a|⟨b,_⟩ <;> omega

theorem freeOfHidden (r : View b c v X ((a,h)::s)) (ab : a≠b) (ac : a≠c) :
    View b c v X s := by
  simpa only [View,hidden _ _ ab ac] using r

theorem legalTail (g : legal a s) : legal 3 s = true := by
  cases s with
  | nil => rfl
  | cons x t =>
    cases x
    simp only [legal,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at g ⊢
    exact ⟨⟨⟨⟨g.1.1.1.1,by omega⟩,g.1.1.2⟩,g.1.2⟩,g.2⟩

end Audit592.Coord.Mix.Inverse
#print axioms Audit592.Coord.Mix.Inverse.merge
