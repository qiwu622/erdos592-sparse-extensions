import CodeFrontier

/-! 每个读头的上界集合。尚未覆盖取 none，空集合表示已覆盖且不再要求上界。 -/
namespace Audit592.Codes
open Edge

abbrev Pending := Option (List Nat)

def upperIndices (cs : List Comparison) (j : Nat) : List Nat :=
  (cs.filter (fun c => c.2 == j)).map Prod.fst

inductive ContactKind where
  | free | equal | lower
  deriving Repr, DecidableEq

def contactKind (t : Template) (i j : Nat) : ContactKind :=
  match t.level i, t.level j with
  | some a, some b => if a < b then .free else if a = b then .equal else .lower
  | _, _ => .free

def Pending.meet (s : Pending) (cs : List Comparison) (t : Template) (i j : Nat) : Pending :=
  match contactKind t i j with
  | .free => some []
  | .equal => some (match s with
      | none => upperIndices cs j
      | some xs => xs.filter (fun k => decide ((k,j) ∈ cs)))
  | .lower => s

def Supports (d : Events) (e : Edge) (i : Nat) (ks : List Nat) : Prop :=
  ∀ k ∈ ks, Beats (d.point (e.other i) k) (d.point e i)

def BoundedBy (d : Events) (e : Edge) (i : Nat) (s : Pending) : Prop :=
  ∃ ks, s = some ks ∧ Supports d e i ks

def PrioritiesOn (d : Events) (cs : List Comparison) : Prop :=
  ∀ e c, c ∈ cs → Beats (d.point e c.1) (d.point e c.2)

def Cursor.contacts (p : Cursor) (a : Advance) (e : Edge) : Bool :=
  decide (e = a.edge ∨ e = p.other a.edge)

def Pending.update (p : Cursor) (a : Advance) (cs : List Comparison) (t : Template)
    (e : Edge) (s : Pending) : Pending :=
  if p.contacts a e then Pending.meet s cs t (p.idx e) (p.idx (p.other e)) else s

def Pending.Sound (d : Events) (e : Edge) (i z : Nat) (s : Pending) : Prop :=
  z ≤ (d.point e i).1 ∨ BoundedBy d e i s

variable {p : Cursor} {a : Advance} {t : Template} {d : Events} {cs : List Comparison}
  {s : Pending} {e : Edge} {i j z : Nat}

theorem BoundedBy.free : BoundedBy d e i (some []) := ⟨[],rfl,by simp [Supports]⟩

theorem BoundedBy.meet (b : BoundedBy d e i s) :
    BoundedBy d e i (Pending.meet s cs t i j) := by
  obtain ⟨ks,rfl,h⟩ := b
  unfold Pending.meet
  cases contactKind t i j
  · exact BoundedBy.free
  · exact ⟨_,rfl,fun k hk => h k (List.mem_filter.mp hk).1⟩
  · exact ⟨ks,rfl,h⟩

theorem mem_upperIndices {k : Nat} (m : k ∈ upperIndices cs j) : (k,j) ∈ cs := by
  obtain ⟨⟨a,b⟩,h,rfl⟩ := List.mem_map.mp m
  obtain ⟨inCs,eq⟩ := List.mem_filter.mp h
  change (b == j) = true at eq
  rw [← beq_iff_eq.mp eq]
  exact inCs

theorem BoundedBy.hit (h : Tracks t d) (pr : PrioritiesOn d cs)
    (hit : FineLE (d.point e i) (d.point (e.other i) j)) :
    BoundedBy d e i (Pending.meet s cs t i j) := by
  have up (k : Nat) (hk : (k,j) ∈ cs) : Beats (d.point (e.other i) k) (d.point e i) :=
    fun le => pr _ _ hk (le.trans hit)
  unfold Pending.meet contactKind
  cases x : t.level i with
  | none => exact BoundedBy.free
  | some b =>
    cases y : t.level j with
    | none => exact BoundedBy.free
    | some c =>
      have le := hit.tier
      rw [h.levels _ _ _ x,h.levels _ _ _ y] at le
      rcases Nat.eq_or_lt_of_le le with rfl|lt
      · simp only [Nat.lt_irrefl,↓reduceIte]
        cases s with
        | none => exact ⟨_,rfl,fun k hk => up k (mem_upperIndices hk)⟩
        | some ks => exact ⟨_,rfl,fun k hk => up k (of_decide_eq_true (List.mem_filter.mp hk).2)⟩
      · simp only [lt,↓reduceIte]
        exact BoundedBy.free

theorem Tick.peak_contact (k : Tick t d p z a) (h : Tracks t d) (f : Frame t d p z)
    (lo : z ≤ (d.point e (p.idx e)).1) (hi : (d.point e (p.idx e)).1 ≤ d.first p) :
    p.contacts a e = true ∧ FineLE (d.point e (p.idx e)) (d.point (p.other e) (p.idx (p.other e))) := by
  have n : p.idx e ≤ 2*t.size := by have := f.indices e; have := t.tail h.positive; omega
  obtain ⟨j,_,same,atj,le⟩ := h.peak e (p.idx e) n
  have atp := (f.atTime (p.other e)).extend lo (Nat.le_trans hi (d.first_le p (p.other e)))
  have eq := atj.unique atp
  subst j
  exact ⟨decide_eq_true (p.touch_pair k.contact same),le⟩

theorem Tick.update_sound (k : Tick t d p z a) (h : Tracks t d) (f : Frame t d p z)
    (pr : PrioritiesOn d cs) (b : Pending.Sound d e (p.idx e) z s) :
    Pending.Sound d e (p.idx e) (d.first p+1) (Pending.update p a cs t e s) := by
  rcases b with lo | old
  · by_cases hi : (d.point e (p.idx e)).1 ≤ d.first p
    · obtain ⟨touch,le⟩ := k.peak_contact h f lo hi
      simp only [Pending.update,touch,↓reduceIte]
      exact .inr (BoundedBy.hit h pr le)
    · exact .inl (by omega)
  · right
    unfold Pending.update
    split
    · exact old.meet
    · exact old

theorem Tick.closing (k : Tick t d p z a) (h : Tracks t d) (m : a.moves p e = true)
    (b : Pending.Sound d e (p.idx e) (d.first p+1) s) : BoundedBy d e (p.idx e) s := by
  have n : p.idx e ≤ 2*t.size := by have := k.bound _ m; have := t.tail h.positive; omega
  have le := (h.located e _ n).1
  rw [(k.moves e).mp m] at le
  exact b.resolve_left (by omega)

theorem Tick.reset (k : Tick t d p z a) (h : Tracks t d) (m : a.moves p e = true) :
    Pending.Sound d e ((p.advance a).idx e) (d.first p+1) none := by
  rw [p.advance_idx,m,Bool.toNat_true]
  have n : p.idx e+1 ≤ 2*t.size := by have := k.bound _ m; have := t.tail h.positive; omega
  have lt := (h.located e _ n).2 (p.idx e) (by omega)
  rw [(k.moves e).mp m] at lt
  exact .inl lt

end Audit592.Codes
#print axioms Audit592.Codes.Tick.peak_contact
#print axioms Audit592.Codes.Tick.update_sound
#print axioms Audit592.Codes.Tick.closing
#print axioms Audit592.Codes.Tick.reset
