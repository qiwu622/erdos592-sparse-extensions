import CoordOuterSplit

/-! 三带长段拼接。Read 额外保存首游程非空且高度为正。
因此即使目标首位是自由位，也能吸收任意多个高度 1 的同角色动作。 -/
namespace Audit592.Coord.Corner.Outer
open Codes Threshold Pass
variable {p q : Pairs} {i j k x y h : Nat} {s l : Moves} {w : List Nat}

def Read (i j : Nat) (s : Moves) (w : List Nat) : Prop :=
  ∃ x t, tape i j s = (i,x)::t ∧ 1 ≤ x ∧ fits i j w ((i,x)::t) = true

theorem switch (i j : Nat) (s : Moves) : tape i j s = tape j i s := by
  simp [tape,Bool.or_comm]

theorem Read.fitsOf (r : Read i j s w) : fits i j w (tape i j s) = true := by
  obtain ⟨_,_,e,_,f⟩ := r
  rwa [e]

theorem Read.eq (r : Read i j s w) (e : tape i j l = tape i j s) : Read i j l w := by
  simpa only [Read,e] using r

theorem Read.hide (r : Read i j s w) (a : k≠i) (b : k≠j) (x : Nat) :
    Read i j ((k,x)::s) w := r.eq (hidden _ _ a b)

theorem Read.pre (r : Read j i s w) (d : i≠j) (a : 1≤x) (b : y=4 ∨ y=x) :
    Read i j ((i,x)::s) (y::w) := by
  obtain ⟨v,t,e,_,f⟩ := r
  refine ⟨x,(j,v)::t,?_,a,?_⟩
  · rw [visible _ _ (.inl rfl),switch i j,e]
    simp [prependRun,d]
  rcases b with rfl|rfl <;> simp [fits,f]

theorem Read.block (r : Read i j s w) (d : i≠j) (hp : Bounds p) :
    Read i j (act i j p s) (flat p++w) := by
  obtain ⟨v,t,e,a,f⟩ := r
  have g := full d e p
  have z := fits_act p f
  cases p with
  | nil => exact ⟨_,_,g,a,z⟩
  | cons u p =>
    rcases u with ⟨u,b⟩
    exact ⟨_,_,g,(hp (u,b) (by simp)).1.1,z⟩

theorem Read.lowL (r : Read i j s w) (a : k≠i) (b : k≠j) (c : Cap p 1) :
    Read i j (act i k p s) w := by
  obtain ⟨v,t,e,u,f⟩ := r
  exact ⟨_,_,back (.inl rfl) a b (fun i m => Nat.le_trans (c i m) u) e,u,f⟩

theorem Read.lowR (r : Read i j s w) (a : k≠i) (b : k≠j) (c : LastCap p 1) :
    Read i j (act k i p s) w := by
  obtain ⟨v,t,e,u,f⟩ := r
  exact ⟨_,_,backSecond (.inl rfl) a b (fun i m => Nat.le_trans (c i m) u) e,u,f⟩

theorem Read.hitL (r : Read j i s w) (d : i≠j) (a : k≠i) (b : k≠j)
    (x1 : 1≤x) (c : HitL p x) :
    Read i j (act i k p s) (x::w) :=
  (r.pre d x1 (.inr rfl)).eq (collapseL (.inl rfl) a b c _)

theorem Read.hitR (r : Read j i s w) (d : i≠j) (a : k≠i) (b : k≠j)
    (x1 : 1≤x) (c : HitR p x) :
    Read i j (act k i p s) (x::w) :=
  (r.pre d x1 (.inr rfl)).eq (collapseR (.inl rfl) a b c _)

theorem Read.capL (r : Read i j ((i,x)::s) w) (a : k≠i) (b : k≠j) (c : Cap p x) :
    Read i j ((i,x)::act i k p s) w := r.eq (front (.inl rfl) a b c _)

theorem Read.capR (r : Read i j ((i,x)::s) w) (a : k≠i) (b : k≠j) (c : LastCap p x) :
    Read i j ((i,x)::act k i p s) w := r.eq (frontSecond (.inl rfl) a b c _)

theorem Read.capBefore (r : Read i j ((i,x)::s) w) (c : y≤x) :
    Read i j ((i,x)::(i,y)::s) w := by
  apply r.eq
  rw [visible _ _ (.inl rfl),visible _ _ (.inl rfl),visible _ _ (.inl rfl)]
  cases tape i j s with
  | nil => simp [prependRun,Nat.max_eq_left c]
  | cons u t =>
    rcases u with ⟨u,z⟩
    by_cases d : i=u
    · subst u; simp [prependRun,← Nat.max_assoc,Nat.max_eq_left c]
    simp [prependRun,d,Nat.max_eq_left c]

theorem Read.gate (r : Read i j s w) (d : i≠j) (hp : Bounds p)
    (a : k≠i) (b : k≠j) (cap : LastCap q h)
    (last : ∃ v x y, p=v++[(x,y)] ∧ h≤y) :
    Read i j (act i j p (act k j q s)) (flat p++w) := by
  obtain ⟨v,x,y,rfl,l⟩ := last
  obtain ⟨g,f⟩ : Bounds v ∧ (1≤x ∧ x≤3) ∧ (1≤y ∧ y≤3) :=
    ⟨fun z m => hp z (List.mem_append.mpr (.inl m)),hp (x,y) (by simp)⟩
  rw [flat_app,act_app,act,act,flat,flat,List.append_assoc]
  exact (((r.pre (Ne.symm d) f.2.1 (.inr rfl)).capR b a
    (fun i m => Nat.le_trans (cap i m) l)).pre d f.1.1 (.inr rfl)).block d g

theorem Read.fill (r : Read j i s w) (d : i≠j) (a : k≠i) (b : k≠j)
    (x1 : 1≤x) (c : Cap p x) (e : 1≤y) (l : y≤x)
    (hit : y=x ∨ ∃ u, (x,u) ∈ p) :
    Read i j (act i k p ((i,y)::s)) (x::w) := by
  rcases hit with rfl|hit
  · apply (r.pre d e (.inr rfl)).eq
    obtain ⟨v,t,m,_,_⟩ := r
    have g : tape i j ((i,y)::s) = (i,y)::(j,v)::t := by
      rw [visible _ _ (.inl rfl),switch i j,m]
      simp [prependRun,d]
    exact (back (.inl rfl) a b c g).trans g.symm
  exact ((r.pre d x1 (.inr rfl)).capBefore l).eq
    (collapseL (.inl rfl) a b ⟨c,hit⟩ _)

end Audit592.Coord.Corner.Outer
#print axioms Audit592.Coord.Corner.Outer.Read.gate
#print axioms Audit592.Coord.Corner.Outer.Read.fill

namespace Audit592.Coord.Corner.Outer
open Codes Threshold Pass
variable {p q : Pairs} {i j k x y h : Nat} {s l : Moves} {w : List Nat}

theorem Read.gateL (r : Read i j s w) (d : i≠j) (hp : Bounds p)
    (a : k≠i) (b : k≠j) (cap : Cap q 1) (x : Nat)
    (last : p≠[]) :
    Read i j (act i j p ((k,x)::act j k q s)) (flat p++w) := by
  obtain ⟨v,u,y,rfl⟩ : ∃ v u y, p=v++[(u,y)] := by
    cases e : p.reverse with
    | nil => simp at e; contradiction
    | cons z t =>
      rcases z with ⟨u,y⟩
      exact ⟨t.reverse,u,y,by simpa using (congrArg List.reverse e)⟩
  obtain ⟨g,f⟩ : Bounds v ∧ (1≤u ∧ u≤3) ∧ (1≤y ∧ y≤3) :=
    ⟨fun z m => hp z (List.mem_append.mpr (.inl m)),hp (u,y) (by simp)⟩
  rw [flat_app,act_app,act,act,flat,flat,List.append_assoc]
  have z := (r.pre (Ne.symm d) f.2.1 (.inr rfl)).capL b a
    (p:=q) (fun i m => Nat.le_trans (cap i m) f.2.1)
  have e : tape j i ((j,y)::(k,x)::act j k q s) = tape j i ((j,y)::act j k q s) := by
    rw [visible _ _ (.inl rfl),hidden _ _ b a,visible _ _ (.inl rfl)]
  exact ((z.eq e).pre d f.1.1 (.inr rfl)).block d g

theorem Read.release (r : Read i j s (x::y::w)) : Read i j s (4::4::w) := by
  obtain ⟨v,t,e,l,f⟩ := r
  refine ⟨_,_,e,l,?_⟩
  cases t with
  | nil => simp [fits] at f
  | cons z t => cases z; simp [fits] at f ⊢; exact ⟨f.2.1.1,f.2.2⟩

theorem boundedL (p : Pairs) (h : Bounds p) (n : p≠[]) :
    ∃ v x y, p=v++[(x,y)] ∧ 1≤y := by
  cases e : p.reverse with
  | nil => simp at e; contradiction
  | cons z t =>
    rcases z with ⟨x,y⟩
    have k : p=t.reverse++[(x,y)] := by simpa using congrArg List.reverse e
    exact ⟨_,_,_,k,(h (x,y) (by simp [k])).2.1⟩

theorem startsActive (d : i<3) (e : j<3) (n : i≠j) (a : i≠k)
    (b : Bounds p) (h : legal j s = true) (m : p≠[]) :
    legal k (act i j p s)=true := by
  have g := legal_act d e n b h
  cases p with
  | nil => contradiction
  | cons z p =>
    cases z
    simpa [act,legal,a,n] using g

theorem HitL.some (h : HitL p x) : p≠[] := by
  obtain ⟨_,_,e⟩ := h
  intro k
  simp [k] at e

theorem HitR.some (h : HitR p x) : p≠[] := by
  obtain ⟨_,_,e⟩ := h
  intro k
  simp [k] at e

end Audit592.Coord.Corner.Outer
