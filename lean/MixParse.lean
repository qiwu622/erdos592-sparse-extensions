import MixPeel

/-! 每段的上限直接取两条侧带的当前字母。与原生成器不同，这里并不
猜测更小上限。换对时将另一侧的达标位移交给新主带。 -/
namespace Audit592.Coord.Mix.Inverse
open Corner

def Bounded (r : Rule) := (1≤r.p ∧ r.p≤4) ∧ (1≤r.q ∧ r.q≤4)

def Program (f : Bool) (X Y Z : Word) (n : Nat) : Prop :=
  ∃ s : List Rule, s.length=n ∧ (∀ r ∈ s, Bounded r) ∧ All (compile s f) X Y Z

def Rest (b g : Bool) (T : Word) (y : Nat) (Y : Word) (z : Nat) (Z : Word) (n : Nat) :=
  if b then Program g (z::Z) T Y n else Program g (y::Y) T Z n

inductive Parse (f u v : Bool) : Word → Word → Word → Nat → Prop where
  | finish {X} (len : 2≤X.length) : Parse f u v X [4] [4] 0
  | part {X y Y z Z b g T n} (seg : Segment ⟨b,g,y,z,f,u,v⟩ X T)
      (rest : Rest b g T y Y z Z n) : Parse f u v X (y::Y) (z::Z) (n+1)

variable {f u v : Bool} {x y z h n : Nat} {X Y Z : Word}

theorem same (p : Nat) (b : Bool) : test p b p = true := by simp [test]

theorem Parse.close (e : Parse f false false X Y Z n)
    (a : Ready X) (b : Ready Y) (c : Ready Z) : Program f X Y Z n := by
  cases e with
  | finish l => exact ⟨[],rfl,by simp,⟨a.range,l⟩,rfl,rfl⟩
  | @part y Y z Z s g T n seg rest =>
    let i : Rule := ⟨s,g,y,z⟩
    have bound : Bounded i := ⟨b.head,c.head⟩
    have aux : ∀ l : List Rule, (∀ r ∈ l, Bounded r) → ∀ r ∈ (i::l), Bounded r :=
      fun _ h => List.forall_mem_cons.mpr ⟨bound,h⟩
    cases s
    · obtain ⟨rs,l,k,p,q,r⟩ := rest
      refine ⟨i::rs,by simp [l],aux rs k,?_⟩
      exact ⟨⟨T,seg,q⟩,⟨y,Y,rfl,b.head.2,same _ _,p⟩,⟨z,Z,rfl,c.head.2,same _ _,r⟩⟩
    · obtain ⟨rs,l,k,p,q,r⟩ := rest
      refine ⟨i::rs,by simp [l],aux rs k,?_⟩
      exact ⟨⟨T,seg,q⟩,⟨y,Y,rfl,b.head.2,same _ _,r⟩,⟨z,Z,rfl,c.head.2,same _ _,p⟩⟩

theorem allow (hx : 1≤x ∧ x≤4) (hy : 1≤y ∧ y≤4) (m : Match f x h)
    (k : y=4 ∨ h≤y) (s g : Bool) (z : Nat) (u v : Bool) :
    Block.allows ⟨s,g,y,z,f,u,v⟩ x = true := by
  simp only [Block.allows,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
  refine ⟨⟨hx.1,hx.2,hy.1⟩,?_⟩
  rcases m with e|⟨_,e|e⟩
  · exact .inl (.inl e)
  · exact .inl (.inr e)
  exact .inr (by omega)

theorem Parse.stay (hx : 1≤x ∧ x≤4) (hy : 1≤y ∧ y≤4)
    (m : Match f x h) (k : y=4 ∨ h≤y)
    (r : Parse false v (u || decide (y≤x)) X (z::Z) (y::Y) n) :
    Parse f u v (x::X) (y::Y) (z::Z) n := by
  cases r with
  | finish l => exact .finish (by simp; omega)
  | @part _ _ _ _ s g T _ seg rest =>
    refine .part (b:=!s) (g:=g) (T:=T)
      (.more (allow hx hy m k _ _ _ _ _) ?_) ?_
    · simpa [Block.next,Block.hit] using seg
    · cases s <;> exact rest

theorem Parse.turn (hx : 1≤x ∧ x≤4) (hy : 1≤y ∧ y≤4) (m : Match f x h)
    (k : Match u y h) (r : Program v (z::Z) X Y n) :
    Parse f u v (x::X) (y::Y) (z::Z) (n+1) := by
  have d : y=4 ∨ h≤y := k.imp_right And.left
  refine .part (b:=true) (g:=v) (T:=X) (.endAt (allow hx hy m d _ _ _ _ _) ?_) r
  simp only [Block.closes,Block.hit,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
  refine ⟨⟨True.intro,?_⟩,by cases v <;> simp⟩
  unfold Match at m k
  rcases k with e|⟨_,e|e⟩
  · exact .inl e
  · exact .inr (.inl e)
  exact .inr (.inr (by omega))

end Audit592.Coord.Mix.Inverse
#print axioms Audit592.Coord.Mix.Inverse.Parse.close
