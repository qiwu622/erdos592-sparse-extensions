import MixEnd

/-! 交替段的局部语义。stop 记录末次动作是否由当前首角色发出。
p、q 是两条侧带给出的上限，u、v 记录本段中上限是否已被达到。
out 表示下一段可以放宽首游程。 -/
namespace Audit592.Coord.Mix

structure Block where
  stop : Bool
  out : Bool
  p : Nat
  q : Nat
  first : Bool
  u : Bool
  v : Bool
  deriving DecidableEq, Repr

def test (p : Nat) (f : Bool) (y : Nat) : Bool :=
  y==4 || (decide (p≤y) && (!f || y==p))

def Block.req (d : Block) := d.stop || d.out
def Block.req' (d : Block) := !d.stop || d.out

def Block.allows (d : Block) (x : Nat) : Bool :=
  decide (1≤x ∧ x≤4 ∧ 1≤d.p) && (x==4 || d.first || decide (x≤d.p))

def Block.hit (d : Block) (x : Nat) := d.u || decide (d.p≤x)

def Block.next (d : Block) (x : Nat) : Block :=
  ⟨!d.stop,d.out,d.q,d.p,false,d.v,d.hit x⟩

def Block.closes (d : Block) (x : Nat) : Bool :=
  d.stop && (d.p==4 || d.hit x) && (!d.out || d.v)

inductive Segment : Block → Word → Word → Prop where
  | endAt {d : Block} {x X} : d.allows x → d.closes x → Segment d (x::X) X
  | more {d : Block} {x X T} : d.allows x → Segment (d.next x) X T → Segment d (x::X) T

variable {a b c x y z n : Nat} {d : Block} {X Y Z T : Word}

def after (a b c : Nat) (d : Block) (T Y Z : Word) (y z n : Nat) : Prop :=
  if d.stop then Real b c a d.out false false (z::Z) T Y n
  else Real a c b d.out false false (y::Y) T Z n

def value (d : Block) (x : Nat) := min 3 (min x d.p)

theorem bounds (g : d.allows x) :
    (1≤value d x ∧ value d x≤3) ∧ Match d.first x (value d x) := by
  simp only [Block.allows,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at g
  unfold value
  refine ⟨⟨by omega,by omega⟩,?_⟩
  rcases g.2 with (e|e)|e
  · exact .inl e
  · exact .inr ⟨by omega,.inl e⟩
  by_cases l : x=4
  · exact .inl l
  exact .inr ⟨by omega,.inr (by omega)⟩

theorem guard_max (h : test d.p d.req y) (x : Nat) : y=4 ∨ value d x≤y := by
  simp only [test,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,decide_eq_true_eq] at h
  unfold value
  rcases h with e|e
  · exact .inl e
  exact .inr (by omega)

theorem guard_hit (h : test d.p d.req y) (g : d.req=true) (high : d.p≤x) :
    y=4 ∨ y=value d x ∨ 4<y := by
  simp [test,g] at h
  unfold value
  omega

theorem limit_side (h : test d.p d.req y) (hy : y≤4) (x : Nat)
    (ok : (d.hit x && d.req)=true) : (d.u && d.req)=true ∨ y=4 ∨ y=value d x := by
  obtain ⟨t,s⟩ := Bool.and_eq_true_iff.mp ok
  rcases Bool.or_eq_true_iff.mp t with i|i
  · exact .inl (Bool.and_eq_true_iff.mpr ⟨i,s⟩)
  exact .inr ((guard_hit h s (of_decide_eq_true i)).imp_right fun k => k.resolve_right (by omega))

theorem last_side (h : test d.p d.req y) (hy : y≤4) (g : d.closes x) :
    Match (d.u && d.req) y (value d x) := by
  obtain ⟨⟨s,t⟩,_⟩ := Bool.and_eq_true_iff.mp g |>.imp_left Bool.and_eq_true_iff.mp
  have r : d.req=true := by simp [Block.req,s]
  rcases Bool.or_eq_true_iff.mp t with j|j
  · have eq := eq_of_beq j
    simp [test,r,eq] at h
    exact .inl (by omega)
  rcases guard_max h x with k|k
  · exact .inl k
  rcases limit_side h hy x (Bool.and_eq_true_iff.mpr ⟨j,r⟩) with i|i|i
  · exact .inr ⟨k,.inl i⟩
  · exact .inl i
  exact .inr ⟨k,.inr i⟩

theorem build_segment (e : Segment d X T) (o : Order3 a b c)
    (fy : test d.p d.req y) (fz : test d.q d.req' z) (hy : y≤4) (hz : z≤4)
    (r : after a b c d T Y Z y z n) :
    Real a b c d.first (d.u && d.req) (d.v && d.req') X (y::Y) (z::Z) (n+1) := by
  induction e generalizing a b y z Y Z with
  | @endAt d x X g k =>
    have s : d.stop=true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp k).1).1
    have eq : (d.v && d.req')=d.out := by
      have h := (Bool.and_eq_true_iff.mp k).2
      cases u : d.out <;> simp [Block.req',s,u] at h ⊢
      exact h
    simp only [after,s,↓reduceIte] at r
    rw [eq]
    exact turn o (bounds g).1 (bounds g).2 (last_side fy hy k) r
  | @more d x X T g _ ih =>
    have e : (d.next x).req = d.req' := rfl
    have j : (d.next x).req' = d.req := by simp [Block.next,Block.req,Block.req']
    have h : after b a c (d.next x) T Z Y z y n := by
      cases m : d.stop <;> simp [after,Block.next,m] at r ⊢ <;> exact r
    have q := ih o.stay (by rw [e]; exact fz) (by rw [j]; exact fy) hz hy h
    rw [j] at q
    exact stay o (bounds g).1 (bounds g).2 (guard_max fy x) (limit_side fy hy x) q

end Audit592.Coord.Mix
#print axioms Audit592.Coord.Mix.build_segment
