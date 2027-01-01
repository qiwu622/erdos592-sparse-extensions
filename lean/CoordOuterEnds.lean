import CoordOuterLong

/-! 把三条带需要的切口彼此隔离。Front 是顺读 BC，Tail 是 AB，
Middle 是 AC。一个端点的顺读数据和另一端点的逆读数据可以任意拼接。 -/
namespace Audit592.Coord.Corner.Outer
open Threshold Pass
variable {w X Y Z : List Nat} {u v t p q r : Pairs} {x y k : Nat}

def Front (w Z : List Nat) : Prop :=
  ∃ u t, w=flat u++flat t++Z ∧ Cap u 1 ∧ Five.Enough u 2 ∧ Cap t 1 ∧ LastCap t 1
def Tail (w X : List Nat) : Prop := ∃ p, w=flat p++3::X
def Middle (w Y : List Nat) : Prop :=
  ∃ v, w=flat v++Y ∧ HitL v 3 ∧ LastCap v 2

theorem combine (a : Tail w X) (c : Middle w Y) (j : Front w Z) :
    ∃ p u v t, Head p u v t ∧ w=flat p++3::X ∧ w=flat v++Y ∧ w=flat u++flat t++Z := by
  obtain ⟨p,e⟩ := a
  obtain ⟨v,f,h,k⟩ := c
  obtain ⟨u,t,g,i,l,m,n⟩ := j
  exact ⟨p,u,v,t,⟨i,l,h,k,m,n⟩,e,f,g⟩

def StartB (w : List Nat) : Prop := ∃ b z, Front w (b::flat z) ∧ 2≤b
def BackB (w : List Nat) : Prop :=
  ∃ q, Tail w (flat q) ∧ Cap q 2 ∧ HitR q 1

def StartC (w : List Nat) : Prop := ∃ y b z, Front w (2::y::b::flat z)
def BackC (w : List Nat) : Prop :=
  ∃ q r, Tail w (flat q) ∧ HitL q 2 ∧ HitR q 2 ∧
    Middle w (2::flat r) ∧ Cap r 1 ∧ LastCap r 1

def Bend (w : List Nat) : Prop :=
  ∃ r e, Middle w (2::(flat r++[e,1])) ∧ Turn r e ∧ LastCap r 1

def StartD (w : List Nat) : Prop :=
  ∃ m z, Front w (1::2::(flat m++2::flat z)) ∧ Cap m 1 ∧ LastCap m 1
def BackD (w : List Nat) : Prop :=
  ∃ q f, Tail w (flat q++flat f) ∧ Cap q 1 ∧ HitR q 2 ∧ (∃ v x, q=v++[(x,2)]) ∧
    Cap f 2 ∧ HitR f 1

def StartE (w : List Nat) : Prop :=
  ∃ m b z, Front w (2::(flat m++2::b::flat z)) ∧ Cap m 1 ∧ LastCap m 2
def BackE (w : List Nat) : Prop :=
  ∃ q f, Tail w (flat q++2::1::flat f) ∧ Cap q 2 ∧ HitR q 2 ∧ Cap f 1 ∧ LastCap f 1

theorem solveB (hw : WordOK w) (s : StartB w) (c : Middle w [1]) (a : BackB w) :
    Solo w 5 := by
  obtain ⟨b,z,j,k⟩ := s
  obtain ⟨q,t,h,g⟩ := a
  obtain ⟨_,_,_,_,head,A,C,J⟩ := combine t c j
  exact short hw head A C J (fun i m => Nat.le_trans (h i m) k) g

theorem solveC (hw : WordOK w) (s : StartC w) (a : BackC w) : Solo w 6 := by
  obtain ⟨y,b,z,j⟩ := s
  obtain ⟨q,r,t,h,g,c,d,e⟩ := a
  obtain ⟨_,_,_,_,head,A,C,J⟩ := combine t c j
  exact cutShort hw head A C J h g d e

theorem solveD (hw : WordOK w) (s : StartD w) (c : Bend w) (a : BackD w) :
    Solo w 8 := by
  obtain ⟨m,z,j,cm,lm⟩ := s
  obtain ⟨r,e,k,tr,lr⟩ := c
  obtain ⟨q,f,t,cq,gq,lq,cf,gf⟩ := a
  obtain ⟨_,_,_,_,head,A,C,J⟩ := combine t k j
  exact dLong hw head A C J cq gq lq tr (fun i m => Nat.le_trans (lr i m) (by decide))
    cm lm cf gf

theorem solveE (hw : WordOK w) (s : StartE w) (c : Bend w) (a : BackE w) :
    Solo w 8 := by
  obtain ⟨m,b,z,j,cm,lm⟩ := s
  obtain ⟨r,e,k,tr,lr⟩ := c
  obtain ⟨q,f,t,cq,gq,cf,lf⟩ := a
  obtain ⟨_,_,_,_,head,A,C,J⟩ := combine t k j
  have hb := (hw.2 b (by rw [J]; simp)).1
  exact eLong hw head A C J cq gq tr lr cm lm (fun i n => Nat.le_trans (cf i n) hb) lf

def Deep (w : List Nat) : Prop :=
  Bend w.reverse ∧ BackE w.reverse ∧ (StartE w ∨ StartD w ∧ BackD w.reverse)

def Choices (w : List Nat) : Prop :=
  StartB w ∧ (BackB w.reverse ∨ StartC w ∧ (BackC w.reverse ∨ Deep w))

theorem deep_join (hw : WordOK w) (l : Deep w) (r : Deep w.reverse) : Solo w 8 := by
  rw [Deep,List.reverse_reverse] at r
  rcases l.2.2 with x|⟨x,_⟩
  · exact solveE hw x r.1 r.2.1
  rcases r.2.2 with y|⟨_,y⟩
  · have hr : WordOK w.reverse := by simpa [WordOK] using hw
    simpa using revSolo (solveE hr y l.1 l.2.1)
  exact solveD hw x r.1 y

theorem both_ends (hw : WordOK w) (l : Choices w) (r : Choices w.reverse)
    (f : Middle w.reverse [1]) (b : Middle w [1]) : Solo w 8 := by
  have hr : WordOK w.reverse := by simpa [WordOK] using hw
  rw [Choices,List.reverse_reverse] at r
  rcases l with ⟨sl,al|⟨cl,dl⟩⟩
  · simpa using revSolo (relax (solveB hr r.1 f al) (e:=8) (by decide))
  rcases r with ⟨_,ar|⟨cr,dr⟩⟩
  · exact relax (solveB hw sl b ar) (by decide)
  rcases dl with dl|dl
  · simpa using revSolo (relax (solveC hr cr dl) (e:=8) (by decide))
  rcases dr with dr|dr
  · exact relax (solveC hw cl dr) (by decide)
  exact deep_join hw dl dr

end Audit592.Coord.Corner.Outer
#print axioms Audit592.Coord.Corner.Outer.both_ends
