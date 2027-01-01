import Coordination
/-! 从三带投影直接导出逆扫。首游程允许尚未达标，尾部均须精确匹配。 -/
namespace Audit592.Coord
open Codes

def actor (a b i : Nat) := if i % 2 = 0 then a else b
def target (t : List Nat) (k : Nat) := t[t.length-k]?.getD 0
def hit (u h : Nat) : Bool := u == 4 || u == h
def ok (u h : Nat) : Prop := u = 4 ∨ h ≤ u

def Good (t : List Nat) (a b : Nat) : List Move → Prop
  | [] => True
  | (i,h)::ys =>
    ys.length < t.length ∧ i = actor a b (t.length-(ys.length+1)) ∧
    ok (target t (ys.length+1)) h ∧ Good t a b ys ∧
    (∀ j v zs, ys = (j,v)::zs → hit (target t ys.length) v = true)

def doneAt (t : List Nat) : List Move → Bool
  | [] => true
  | (_,v)::zs => hit (target t (zs.length+1)) v

theorem fits_good (t : List Nat) (a b : Nat) (p : Nat) (us : List Nat) (ys : List Move)
    (e : us = t.drop p) (le : p ≤ t.length)
    (f : fits (actor a b p) (actor b a p) us ys = true) :
    Good t a b ys ∧ doneAt t ys = true ∧ ys.length + p = t.length := by
  induction us generalizing p ys with
  | nil =>
    have eq := congrArg List.length e
    cases ys <;> simp [Good,doneAt,fits] at *
    omega
  | cons u us ih =>
    cases ys with
    | nil => simp [fits] at f
    | cons y ys =>
      obtain ⟨i,h⟩ := y
      simp only [fits,Bool.and_eq_true,beq_iff_eq] at f
      obtain ⟨⟨ei,hh⟩,ft⟩ := f
      have lp : p < t.length := by
        have q := congrArg List.length e
        simp at q
        omega
      have eu : u = t[p]?.getD 0 := by
        have q := congrArg List.head? e
        simpa using congrArg (fun z : Option Nat => z.getD 0) q
      have et : us = t.drop (p+1) := by
        simpa using congrArg List.tail e
      have sw : ∀ x y, actor x y (p+1) = actor y x p := by
        intro x y
        unfold actor
        split <;> split <;> first | rfl | omega
      obtain ⟨g,d,l⟩ := ih (p+1) ys et lp (by rw [sw,sw]; exact ft)
      have sub : t.length - (ys.length+1) = p := by omega
      have tar : target t (ys.length+1) = u := by rw [target,sub,eu]
      rw [Good,doneAt,List.length_cons,sub,tar]
      refine ⟨⟨by omega,ei,?_,g,?_⟩,hh,by omega⟩
      · simp [ok] at *
        omega
      · intro j v zs eq
        subst ys
        exact d

structure Cursor where
  k : Nat
  met : Bool
  deriving DecidableEq, Repr

def readC (t : List Nat) (ys : List Move) : Cursor := ⟨ys.length,doneAt t ys⟩

def push (t : List Nat) (a b i h : Nat) (s : Cursor) : Option Cursor :=
  if i == a || i == b then
    if s.k != 0 && i == actor a b (t.length-s.k) then
      let u := target t s.k
      if u == 4 || h ≤ u then some ⟨s.k,s.met || hit u h⟩ else none
    else
      let u := target t (s.k+1)
      if s.met && s.k < t.length && i == actor a b (t.length-(s.k+1)) &&
          (u == 4 || h ≤ u) then some ⟨s.k+1,hit u h⟩ else none
  else some s

theorem hit_max {u h v : Nat} (ho : ok u (Nat.max h v)) :
    ok u h ∧ ok u v ∧ hit u (Nat.max h v) = (hit u v || hit u h) := by
  unfold ok at *
  have e : Nat.max h v = max h v := rfl
  rw [e] at ho ⊢
  refine ⟨by omega,by omega,?_⟩
  apply Bool.eq_iff_iff.mpr
  simp only [hit,Bool.or_eq_true,beq_iff_eq]
  omega

theorem push_spec (t : List Nat) (a b i h : Nat) (xs : List Move)
    (g : Good t a b (tape a b ((i,h)::xs))) :
    Good t a b (tape a b xs) ∧
    push t a b i h (readC t (tape a b xs)) =
      some (readC t (tape a b ((i,h)::xs))) := by
  change Good _ _ _ (project _ _ _) at g
  unfold tape
  rw [project] at g ⊢
  generalize project Nat.max (fun j => j == a || j == b) xs = ys at g ⊢
  by_cases keep : (i == a || i == b) = true
  · simp only [keep,↓reduceIte] at g ⊢
    by_cases same : ys.length != 0 && i == actor a b (t.length-ys.length)
    · cases ys with
      | nil => simp at same
      | cons y ys =>
        obtain ⟨j,v⟩ := y
        simp only [Bool.and_eq_true,beq_iff_eq,List.length_cons] at same
        have eq : i = j := by
          apply Classical.byContradiction
          intro ne
          simp only [prependRun,ne,↓reduceIte,Good,List.length_cons] at g
          exact ne (same.2.trans g.2.2.2.1.2.1.symm)
        subst j
        simp only [prependRun,↓reduceIte,Good] at g ⊢
        obtain ⟨oh,ov,eh⟩ := hit_max g.2.2.1
        refine ⟨⟨g.1,g.2.1,ov,g.2.2.2⟩,?_⟩
        unfold ok at oh
        rw [push,ite_eq_left keep]
        simp [readC,doneAt,same.2,oh,eh]
    · have add : prependRun Nat.max i h ys = (i,h)::ys := by
        cases ys with
        | nil => rfl
        | cons y ys =>
          obtain ⟨j,v⟩ := y
          by_cases eq : i = j
          · subst j
            simp only [prependRun,↓reduceIte,Good] at g
            simp [g.2.1] at same
          · simp [prependRun,eq]
      rw [add,Good] at g
      have d : doneAt t ys = true := by
        cases ys with
        | nil => rfl
        | cons y ys => exact g.2.2.2.2 y.1 y.2 ys rfl
      refine ⟨g.2.2.2.1,?_⟩
      have oh := g.2.2.1
      unfold ok at oh
      rw [add]
      rw [push,ite_eq_left keep,readC,readC]
      simp only [d]
      simp [doneAt,g.1,g.2.1,oh] at same ⊢
      grind
  · simp only [keep,↓reduceIte,Bool.false_eq_true,push] at g ⊢
    exact ⟨g,trivial⟩
end Audit592.Coord

namespace Audit592.Coord

structure State where
  x : Cursor
  y : Cursor
  z : Cursor
  last : Nat
  deriving DecidableEq, Repr

def empty : Cursor := ⟨0,true⟩
def start : State := ⟨empty,empty,empty,3⟩
def State.level (s : State) : Nat := s.x.k + s.y.k + s.z.k

def State.complete (t : List Nat) (s : State) : Bool :=
  s.x.k == t.length && s.y.k == t.length && s.z.k == t.length &&
  s.x.met && s.y.met && s.z.met

def next (t : List Nat) (s : State) (i h : Nat) : Option State :=
  if i < 3 && i != s.last && 1 ≤ h && h ≤ 3 then do
    let x ← push t 0 1 i h s.x
    let y ← push t 0 2 i h s.y
    let z ← push t 1 2 i h s.z
    return ⟨x,y,z,i⟩
  else none

def lastOf (xs : List Move) : Nat := xs.head?.map Prod.fst |>.getD 3

def snapshot (t : List Nat) (xs : List Move) : State :=
  ⟨readC t (tape 0 1 xs),readC t (tape 0 2 xs),readC t (tape 1 2 xs),lastOf xs⟩

inductive Walk (t : List Nat) : State → Nat → Prop where
  | start : Walk t start 0
  | step {s r n i h} : Walk t s n → next t s i h = some r → Walk t r (n+1)

theorem legal_front {old i h : Nat} {xs : List Move} (l : legal old ((i,h)::xs) = true) :
    (i < 3 && i != lastOf xs && 1 ≤ h && h ≤ 3) = true ∧ legal 3 xs = true := by
  simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at l
  cases xs with
  | nil => simp [lastOf,legal,Nat.ne_of_lt l.1.1.1.1,l.1.1.1.1,l.1.1.2,l.1.2]
  | cons x xs =>
    obtain ⟨j,v⟩ := x
    simp only [legal,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at l ⊢
    simp only [lastOf,List.head?_cons,Option.map_some,Option.getD_some]
    exact ⟨⟨⟨⟨l.1.1.1.1,l.2.1.1.1.2.symm⟩,l.1.1.2⟩,l.1.2⟩,
      ⟨⟨⟨⟨l.2.1.1.1.1,Nat.ne_of_lt l.2.1.1.1.1⟩,l.2.1.1.2⟩,l.2.1.2⟩,l.2.2⟩⟩

theorem snapshot_walk (t : List Nat) (xs : List Move) (l : legal 3 xs = true)
    (gx : Good t 0 1 (tape 0 1 xs)) (gy : Good t 0 2 (tape 0 2 xs))
    (gz : Good t 1 2 (tape 1 2 xs)) : Walk t (snapshot t xs) xs.length := by
  induction xs with
  | nil => exact .start
  | cons x xs ih =>
    obtain ⟨a,h⟩ := x
    obtain ⟨leg,l'⟩ := legal_front l
    obtain ⟨gx,ex⟩ := push_spec _ _ _ _ _ _ gx
    obtain ⟨gy,ey⟩ := push_spec _ _ _ _ _ _ gy
    obtain ⟨gz,ez⟩ := push_spec _ _ _ _ _ _ gz
    apply Walk.step (ih l' gx gy gz) (i := a) (h := h)
    simp only [next,snapshot,leg,↓reduceIte,ex,ey,ez]
    rfl

theorem valid_walk {w : List Nat} {xs : List Move} (v : valid w xs = true) :
    Walk (pad w) (snapshot (pad w) xs) xs.length ∧
    (snapshot (pad w) xs).complete (pad w) = true := by
  simp only [valid,Bool.and_eq_true] at v
  obtain ⟨⟨⟨⟨-,legal⟩,fitx⟩,fity⟩,fitz⟩ := v
  have get (a b : Nat) (f : fits a b (pad w) (tape a b xs) = true) :=
    fits_good (pad w) a b 0 (pad w) (tape a b xs) (by simp) (by simp) (by simpa [actor] using f)
  obtain ⟨gx,dx,lx⟩ := get 0 1 fitx
  obtain ⟨gy,dy,ly⟩ := get 0 2 fity
  obtain ⟨gz,dz,lz⟩ := get 1 2 fitz
  exact ⟨snapshot_walk _ _ legal gx gy gz,by simp_all [State.complete,snapshot,readC]⟩

#print axioms valid_walk
end Audit592.Coord
