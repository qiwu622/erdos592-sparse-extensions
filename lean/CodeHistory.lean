import CodeSupport

/-! 已闭合游程的严格上界。每个保留记录都来自真实峰值，删掉旧记录不会产生新矛盾。 -/
namespace Audit592.Codes
open Edge

structure Record where
  edge : Edge
  idx : Nat
  upper : List Nat
  deriving Repr, DecidableEq

def Record.Sound (d : Events) (r : Record) := Supports d r.edge r.idx r.upper

def SoundHistory (d : Events) (rs : List Record) := ∀ r ∈ rs, r.Sound d

def Record.conflict (r s : Record) : Bool :=
  decide (r.edge.other r.idx = s.edge ∧ s.edge.other s.idx = r.edge ∧
    r.idx ∈ s.upper ∧ s.idx ∈ r.upper)

def Record.live (p : Cursor) (r : Record) : Bool :=
  r.upper.any (fun j => decide (p.idx (r.edge.other r.idx) ≤ j))

def compatible (rs ss : List Record) : Bool :=
  rs.all (fun r => ss.all (fun s => !r.conflict s))

variable {d : Events} {r s : Record} {rs ss : List Record} {p : Cursor} {a : Advance}
  {t : Template} {cs : List Comparison} {z : Nat}

theorem Record.Sound.no_conflict (u : r.Sound d) (v : s.Sound d) : r.conflict s = false := by
  apply decide_eq_false
  rintro ⟨e,f,i,j⟩
  have b := u _ j
  have c := v _ i
  rw [e] at b
  rw [f] at c
  exact b c.flip

theorem SoundHistory.compatible (h : SoundHistory d rs) (g : SoundHistory d ss) :
    Codes.compatible rs ss = true := by
  refine List.all_eq_true.mpr (fun r m => List.all_eq_true.mpr (fun s n => ?_))
  simp only [(h r m).no_conflict (g s n),Bool.not_false]

theorem SoundHistory.append (h : SoundHistory d rs) (g : SoundHistory d ss) :
    SoundHistory d (rs ++ ss) := fun r m => (List.mem_append.mp m).elim (h r) (g r)

theorem SoundHistory.filter (h : SoundHistory d rs) (f : Record → Bool) :
    SoundHistory d (rs.filter f) := fun r m => h r (List.mem_filter.mp m).1

structure Slots where
  ab : Pending
  ac : Pending
  bc : Pending
  deriving Repr, DecidableEq

def Slots.get (u : Slots) : Edge → Pending | AB => u.ab | AC => u.ac | BC => u.bc

def Slots.ofFn (f : Edge → Pending) : Slots := ⟨f AB, f AC, f BC⟩

theorem Slots.get_ofFn (f : Edge → Pending) (e : Edge) : (Slots.ofFn f).get e = f e := by
  cases e <;> rfl

def Slots.Sound (d : Events) (p : Cursor) (z : Nat) (u : Slots) :=
  ∀ e, Pending.Sound d e (p.idx e) z (u.get e)

def Slots.update (t : Template) (cs : List Comparison) (p : Cursor) (a : Advance) (u : Slots) :=
  Slots.ofFn fun e => Pending.update p a cs t e (u.get e)

def Slots.canClose (t : Template) (p : Cursor) (a : Advance) (u : Slots) : Bool :=
  everyEdge fun e => !(a.moves p e) || (decide (p.idx e < t.last) && (u.get e).isSome)

def Slots.record (p : Cursor) (a : Advance) (u : Slots) (e : Edge) : Option Record :=
  if a.moves p e then
    match u.get e with
    | some (k::ks) => some ⟨e,p.idx e,k::ks⟩
    | _ => none
  else none

def Slots.fresh (p : Cursor) (a : Advance) (u : Slots) :=
  [AB,AC,BC].filterMap (u.record p a)

def Slots.reset (p : Cursor) (a : Advance) (u : Slots) :=
  Slots.ofFn fun e => if a.moves p e then none else u.get e

variable {u : Slots}

theorem Slots.Sound.update (b : u.Sound d p z) (k : Tick t d p z a) (h : Tracks t d)
    (f : Frame t d p z) (pr : PrioritiesOn d cs) : (u.update t cs p a).Sound d p (d.first p+1) := by
  intro e
  rw [Slots.update,Slots.get_ofFn]
  exact k.update_sound h f pr (b e)

theorem Slots.Sound.canClose (b : u.Sound d p (d.first p+1)) (k : Tick t d p z a)
    (h : Tracks t d) : u.canClose t p a = true := by
  apply everyEdge_iff.mpr
  intro e
  cases m : a.moves p e with
  | false => rfl
  | true =>
    obtain ⟨ks,eq,_⟩ := k.closing h m (b e)
    simp only [k.bound e m,decide_true,eq,Option.isSome_some,Bool.and_true,Bool.or_true]

theorem Slots.Sound.fresh (b : u.Sound d p (d.first p+1)) (k : Tick t d p z a)
    (h : Tracks t d) : SoundHistory d (u.fresh p a) := by
  intro r m
  obtain ⟨e,_,eq⟩ := List.mem_filterMap.mp m
  unfold Slots.record at eq
  split at eq
  · rename_i moves
    obtain ⟨ks,eqk,up⟩ := k.closing h moves (b e)
    rw [eqk] at eq
    cases ks with
    | nil => contradiction
    | cons k ks =>
      have re := Option.some.inj eq
      subst r
      exact up
  · contradiction

theorem Slots.Sound.reset (b : u.Sound d p (d.first p+1)) (k : Tick t d p z a)
    (h : Tracks t d) : (u.reset p a).Sound d (p.advance a) (d.first p+1) := by
  intro e
  rw [Slots.reset,Slots.get_ofFn]
  split
  · exact k.reset h (by assumption)
  · rename_i no
    simp only [p.advance_idx,Bool.eq_false_iff.mpr no,Bool.toNat_false,Nat.add_zero]
    exact b e

end Audit592.Codes
#print axioms Audit592.Codes.Record.Sound.no_conflict
#print axioms Audit592.Codes.Slots.Sound.fresh
#print axioms Audit592.Codes.Slots.Sound.reset
