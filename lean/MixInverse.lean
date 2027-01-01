import MixParse
import CoordCutExact

/-! 指令还原。首两角色 a,b 已确定。第三步若回到 a 则保持本段，
否则必须换对到 b,c。恰好每次换对消耗一条指令。 -/
namespace Audit592.Coord.Mix.Inverse
open Corner Threshold Codes
variable {a b c h j k : Nat} {s : Play} {X Y Z : Word} {f u v : Bool}

theorem halt (o : Order3 a b c)
    (r : View a b f X [(a,h),(b,j)]) (p : View a c u Y [(a,h),(b,j)])
    (q : View b c v Z [(a,h),(b,j)]) (ry : Ready Y) (rz : Ready Z) :
    Parse f u v X Y Z 0 := by
  have e := viewLen r
  have l := viewLen p
  have m := viewLen q
  simp [tape,project,prependRun,o.ab,o.ac,o.bc,o.ab.symm] at e l m
  rw [ry.single l.symm,rz.single m.symm]
  exact .finish (by omega)

theorem parse (o : Order3 a b c) (g : legal 3 ((a,h)::(b,j)::s))
    (r : View a b f X ((a,h)::(b,j)::s)) (p : View a c u Y ((a,h)::(b,j)::s))
    (q : View b c v Z ((a,h)::(b,j)::s)) (rx : Ready X) (ry : Ready Y) (rz : Ready Z) :
    Parse f u v X Y Z (turns ((a,h)::(b,j)::s)) := by
  induction s generalizing a b c h j X Y Z f u v with
  | nil => exact halt o r p q ry rz
  | cons i s ih =>
    obtain ⟨d,k⟩ := i
    obtain ⟨x,X,rfl⟩ : ∃ x xs, X=x::xs := by obtain ⟨x,t,_,_,e,_⟩ := r; exact ⟨x,t,e⟩
    obtain ⟨y,Y,rfl⟩ : ∃ y ys, Y=y::ys := by obtain ⟨y,t,_,_,e,_⟩ := p; exact ⟨y,t,e⟩
    obtain ⟨z,Z,rfl⟩ : ∃ z zs, Z=z::zs := by obtain ⟨z,t,_,_,e,_⟩ := q; exact ⟨z,t,e⟩
    obtain ⟨l,t,head⟩ := starts (a:=a) (b:=b) j ((d,k)::s) (.inr rfl)
    obtain ⟨m,nx,rr⟩ := peel o.ab r head
    have rq := freeOfHidden q o.ab o.ac
    have tl := legalTail (Bool.and_eq_true_iff.mp g).2
    have casesD : d=a ∨ d=c := by
      obtain ⟨la,lb,lc,e,l,t⟩ := o
      simp only [legal,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at g
      omega
    rcases casesD with ha|hc
    · subst d
      obtain ⟨w,l,e⟩ := starts (a:=a) (b:=c) k s (.inl rfl)
      have e' := (hidden j _ o.ab.symm o.bc).trans e
      obtain ⟨hy,c'⟩ := merge ry.head.2 m p e'
      have t := ih o.stay tl rr rq c' (rx.tail nx) rz ry
      simp only [turns,↓reduceIte,Nat.zero_add]
      exact Parse.stay rx.head ry.head m hy t
    · subst d
      obtain ⟨w,l,e⟩ := starts (a:=a) (b:=c) k s (.inr rfl)
      have e' := (hidden j _ o.ab.symm o.bc).trans e
      obtain ⟨hy,ny,c'⟩ := peel o.ac p e'
      have t := ih o.turn tl rq rr c' rz (rx.tail nx) (ry.tail ny)
      simp only [turns,o.ac,↓reduceIte,Nat.add_comm 1]
      exact Parse.turn rx.head ry.head m hy (t.close rz (rx.tail nx) (ry.tail ny))

theorem prepared (hw : WordOK X) : Ready (pad X) := by
  constructor
  · intro x a
    by_cases e : x = 4
    · subst x; decide
    have := hw.2 x (by simpa [pad,e] using a)
    omega
  exact List.getLast?_eq_some_iff.mpr ⟨[4,4] ++ X ++ [4], by simp [pad]⟩

theorem firstTwo (g : legal 3 s) (r : View 0 1 false X s) (q : View 1 2 false X s) :
    ∃ h j t, s=(0,h)::(1,j)::t := by
  cases s with
  | nil => obtain ⟨_,_,_,_,_,e,_⟩ := r; contradiction
  | cons i s =>
    obtain ⟨a,h⟩ := i
    have n : a≠1 := fun e => head_ne r (by decide : 1≠0) h s (by rw [e])
    have m : a≠2 := fun e => head_ne q (by decide : 2≠1) h s (by rw [e])
    have l : a < 3 := by simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at g; exact g.1.1.1.1
    obtain rfl : a=0 := by omega
    have p := freeOfHidden q (by decide) (by decide)
    cases s with
    | nil => obtain ⟨_,_,_,_,_,e,_⟩ := p; contradiction
    | cons i t =>
      obtain ⟨b,j⟩ := i
      have x : b≠2 := fun e => head_ne p (by decide : 2≠1) j t (by rw [e])
      simp only [legal,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at g
      obtain rfl : b=1 := by omega
      exact ⟨h,j,t,rfl⟩

theorem extract (e : valid X s) :
    Program false (pad X) (pad X) (pad X) (turns s) := by
  obtain ⟨hw,g,x,y,z⟩ := parts e
  have ne : pad X ≠ [] := by simp [pad]
  have a := readView ne x
  have b := readView ne y
  have c := readView ne z
  have r := prepared hw
  obtain ⟨h,j,t,rfl⟩ := firstTwo g a c
  exact (parse (by constructor <;> decide) g a b c r r r).close r r r

theorem exact_iff (D : Nat) (hw : WordOK X) :
    Solo X D ↔ ∃ n ≤ D+1, Program false (pad X) (pad X) (pad X) n := by
  constructor
  · rintro ⟨s,e,l⟩
    rw [(cost_formula e).2] at l
    exact ⟨turns s,by omega,extract e⟩
  rintro ⟨n,l,s,rfl,_,e⟩
  exact Mix.play hw l e

end Audit592.Coord.Mix.Inverse
#print axioms Audit592.Coord.Mix.Inverse.extract
#print axioms Audit592.Coord.Mix.Inverse.exact_iff
