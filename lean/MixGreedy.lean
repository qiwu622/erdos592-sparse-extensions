import MixLengths

/-! 只在保持或换对之间分支。当前动作一律取两条可见带所准许的最大高度。
不猜测真实高度、两条上限或传给下一段的命中位。 -/
namespace Audit592.Coord.Mix.Greedy
open Codes Corner Threshold Inverse Spectrum

def guardAt (f : Bool) (x y : Nat) := x=4 ∨ f=true ∨ x≤y
def raiseTo (x y : Nat) := min 3 (min x y)
def marked (u : Bool) (x y : Nat) := u || decide (y≤x)

inductive Path : Bool → Bool → Bool → Word → Word → Word → Nat → Prop where
  | done {f u v x y} (hx : 1≤x ∧ x≤4) (hy : 1≤y ∧ y≤4) :
      Path f u v [x,y] [4] [4] 0
  | stay {f u v x y X Y Z n} (hx : 1≤x ∧ x≤4) (hy : 1≤y ∧ y≤4)
      (g : guardAt f x y)
      (p : Path false v (marked u x y) X Z (y::Y) n) :
      Path f u v (x::X) (y::Y) Z n
  | turn {f u v x y X Y Z n} (hx : 1≤x ∧ x≤4) (hy : 1≤y ∧ y≤4)
      (g : guardAt f x y) (g' : guardAt u y x)
      (p : Path v false false Z X Y n) :
      Path f u v (x::X) (y::Y) Z (n+1)

variable {a b c x y z h j k n : Nat} {s : Play} {X Y Z : Word} {f u v : Bool}

theorem need (m : Match f x h) (t : y=4 ∨ h≤y) (hx : x≤4) : guardAt f x y := by
  rcases m with e|⟨_,e|e⟩
  · exact .inl e
  · exact .inr (.inl e)
  exact .inr (.inr (by omega))

theorem raised (hx : 1≤x ∧ x≤4) (hy : 1≤y ∧ y≤4) (g : guardAt f x y) :
    (1≤raiseTo x y ∧ raiseTo x y≤3) ∧ Match f x (raiseTo x y) := by
  unfold raiseTo
  refine ⟨by omega,?_⟩
  by_cases p : x=4
  · exact .inl p
  refine .inr ⟨by omega,?_⟩
  exact (g.resolve_left p).imp_right (by intro; omega)

theorem carry (t : marked u x y=true) : u=true ∨ y=4 ∨ y=raiseTo x y ∨ 4<y := by
  simp only [marked,Bool.or_eq_true,decide_eq_true_eq] at t
  exact t.imp_right (by unfold raiseTo; intro; omega)

theorem Path.perform (p : Path f u v X Y Z n) (o : Order3 a b c) :
    Exact a b c f u v X Y Z n := by
  induction p generalizing a b c with
  | done hx hy => exact Spectrum.two o hx hy
  | @stay f u v x y X Y Z n hx hy g _ ih =>
    obtain ⟨d,m⟩ := raised hx hy g
    refine keep o d m (.inr (by unfold raiseTo; omega)) ?_ (ih o.stay)
    intro t
    exact (carry t).imp_right (fun r => r.imp_right (fun k => k.resolve_right (by omega)))
  | turn hx hy g g' _ ih =>
    obtain ⟨d,m⟩ := raised hx hy g
    have t := (raised hy hx g').2
    exact switch o d m (by simpa only [raiseTo,Nat.min_comm] using t) (ih o.turn)

theorem halt (o : Order3 a b c)
    (r : View a b f X [(a,h),(b,j)]) (p : View a c u Y [(a,h),(b,j)])
    (q : View b c v Z [(a,h),(b,j)]) (rx : Ready X) (ry : Ready Y) (rz : Ready Z) :
    Path f u v X Y Z 0 := by
  have e := viewLen r
  have l := viewLen p
  have m := viewLen q
  simp [tape,project,prependRun,o.ab,o.ac,o.bc,o.ab.symm] at e l m
  rw [ry.single l.symm,rz.single m.symm]
  have l2 : X.length = 2 := e.symm
  obtain ⟨x,y,rfl⟩ : ∃ x y, X=[x,y] := by
    cases X with
    | nil => contradiction
    | cons x X =>
      cases X with
      | nil => simp at l2
      | cons y X => simp at l2; exact ⟨x,y,by rw [l2]⟩
  exact .done rx.head (rx.range _ (by simp))

theorem parse (o : Order3 a b c) (g : legal 3 ((a,h)::(b,j)::s))
    (r : View a b f X ((a,h)::(b,j)::s)) (p : View a c u Y ((a,h)::(b,j)::s))
    (q : View b c v Z ((a,h)::(b,j)::s)) (rx : Ready X) (ry : Ready Y) (rz : Ready Z) :
    Path f u v X Y Z (turns ((a,h)::(b,j)::s)) := by
  induction s generalizing a b c h j X Y Z f u v with
  | nil => exact halt o r p q rx ry rz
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
      exact Path.stay rx.head ry.head (need m hy rx.head.2) t
    · subst d
      obtain ⟨w,l,e⟩ := starts (a:=a) (b:=c) k s (.inr rfl)
      have e' := (hidden j _ o.ab.symm o.bc).trans e
      obtain ⟨hy,ny,c'⟩ := peel o.ac p e'
      have t := ih o.turn tl rq rr c' rz (rx.tail nx) (ry.tail ny)
      simp only [turns,o.ac,↓reduceIte,Nat.add_comm 1]
      exact Path.turn rx.head ry.head (need m (hy.imp_right And.left) rx.head.2)
        (need hy (m.imp_right And.left) ry.head.2) t

def Count (w : Word) (n : Nat) :=
  Path false false false (pad w) (pad w) (pad w) n

theorem count_iff (hw : WordOK X) :
    Count X n ↔ ∃ s, valid X s = true ∧ turns s=n := by
  constructor
  · intro p
    obtain ⟨s,g,_,a,b,c,l⟩ := Path.perform p (a:=0) (b:=1) (c:=2) (by constructor <;> decide)
    have ok : valid X s = true := by
      simp only [valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq]
      exact ⟨⟨⟨⟨⟨hw.1,hw.2⟩,g⟩,a.done⟩,b.done⟩,c.done⟩
    have e := (cost_formula ok).1
    exact ⟨s,ok,by omega⟩
  rintro ⟨s,e,rfl⟩
  obtain ⟨_,g,x,y,z⟩ := parts e
  have ne : pad X ≠ [] := by simp [pad]
  have a := readView ne x
  have b := readView ne y
  have c := readView ne z
  obtain ⟨h,j,t,rfl⟩ := firstTwo g a c
  have r := prepared hw
  exact parse (by constructor <;> decide) g a b c r r r

theorem alternatives (hw : WordOK X) :
    Count X n ↔ Program false (pad X) (pad X) (pad X) n :=
  (count_iff hw).trans (turns_iff hw)

end Audit592.Coord.Mix.Greedy
#print axioms Audit592.Coord.Mix.Greedy.count_iff
#print axioms Audit592.Coord.Mix.Greedy.alternatives
