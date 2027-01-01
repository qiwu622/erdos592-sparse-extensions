import MixBlock

/-! 将同一串换对指令分解成三套互不通信的读带规则。
各带可独立选择交替段的长度，只共用末角色、上限与达标位。 -/
namespace Audit592.Coord.Mix
open Threshold

inductive Task where
  | empty
  | side
  | rest (minLen : Nat)
  | pop (p : Nat) (t : Task)
  | peek (p : Nat) (strong : Bool) (t : Task)
  | run (d : Block) (t : Task)
  deriving DecidableEq, Repr

def Reads : Task → Word → Prop
  | .empty, X => X=[]
  | .side, X => X=[4]
  | .rest n, X => Range X ∧ n≤X.length
  | .pop p t, X => ∃ y Y, X=y::Y ∧ y≤4 ∧ test p true y ∧ Reads t Y
  | .peek p f t, X => ∃ y Y, X=y::Y ∧ y≤4 ∧ test p f y ∧ Reads t X
  | .run d t, X => ∃ U, Segment d X U ∧ Reads t U

structure Rule where
  stop : Bool
  out : Bool
  p : Nat
  q : Nat
  deriving DecidableEq, Repr

def Rule.start (j : Rule) (f : Bool) : Block :=
  ⟨j.stop,j.out,j.p,j.q,f,false,false⟩

structure Trio where
  x : Task
  y : Task
  z : Task
  deriving DecidableEq, Repr

def compile : List Rule → Bool → Trio
  | [],_ => ⟨.rest 2,.side,.side⟩
  | j::s,f =>
    let w := compile s j.out
    if j.stop then ⟨.run (j.start f) w.y,.pop j.p w.z,.peek j.q j.out w.x⟩
    else ⟨.run (j.start f) w.y,.peek j.p j.out w.x,.pop j.q w.z⟩

def All (t : Trio) (X Y Z : Word) := Reads t.x X ∧ Reads t.y Y ∧ Reads t.z Z

variable {a b c : Nat} {X Y Z : Word} {s : List Rule} {f : Bool}

theorem compile_sound (o : Order3 a b c) (r : All (compile s f) X Y Z) :
    Real a b c f false false X Y Z s.length := by
  induction s generalizing a b c X Y Z f with
  | nil =>
    simp only [All,compile,Reads] at r
    obtain ⟨⟨g,h⟩,rfl,rfl⟩ := r
    exact finish o g h
  | cons j s ih =>
    obtain ⟨stop,g,p,q⟩ := j
    cases stop
    · simp only [All,compile,Rule.start,Bool.false_eq_true,↓reduceIte,Reads] at r
      obtain ⟨⟨T,t,r⟩,⟨y,Y,rfl,hy,k,l⟩,z,Z,rfl,hz,j',h⟩ := r
      have m := ih o.stay.turn (f:=g) (X:=y::Y) (Y:=T) (Z:=Z) ⟨l,r,h⟩
      exact build_segment t o k j' hy hz m
    · simp only [All,compile,Rule.start,↓reduceIte,Reads] at r
      obtain ⟨⟨T,t,r⟩,⟨y,Y,rfl,hy,k,l⟩,z,Z,rfl,hz,j',h⟩ := r
      have m := ih o.turn (f:=g) (X:=z::Z) (Y:=T) (Z:=Y) ⟨h,r,l⟩
      have e : (!true || g)=g := rfl
      have k' : test q (!true || g) z := by rwa [e]
      exact build_segment t o k k' hy hz m

theorem play {D : Nat} (hw : WordOK X) (l : s.length≤D+1)
    (r : All (compile s false) (pad X) (pad X) (pad X)) :
    ∃ v, valid X v=true ∧ cost X v≤D := by
  have h := compile_sound (a:=0) (b:=1) (c:=2) (by constructor <;> decide) r
  obtain ⟨v,g,n,x,y,z,f⟩ := h
  exact result hw ⟨v,g,n,x,y,z,by omega⟩

end Audit592.Coord.Mix
#print axioms Audit592.Coord.Mix.compile_sound
#print axioms Audit592.Coord.Mix.play
