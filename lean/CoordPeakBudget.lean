import CoordPeak

/-! 按总游程分层。允许以较少预算和较强游标替换一行，
    给出拒绝证书存在与不存在低代价动作串之间的等价。 -/
namespace Audit592.Coord

theorem Edge.layers (e : Edge t s r i h) :
    r.level = s.level + 1 ∨ r.level = s.level + 2 := by
  have hi := e.role
  have lo := e.grows
  unfold Triple.level at lo ⊢
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with a|a|a
  · have x := (push_active (.inl a) e.x).2
    have y := (push_active (.inl a) e.y).2
    rw [push_idle (by omega) (by omega) e.z] at lo ⊢
    omega
  · have x := (push_active (.inr a) e.x).2
    have z := (push_active (.inl a) e.z).2
    rw [push_idle (by omega) (by omega) e.y] at lo ⊢
    omega
  · have y := (push_active (.inr a) e.y).2
    have z := (push_active (.inr a) e.z).2
    rw [push_idle (by omega) (by omega) e.x] at lo ⊢
    omega

def toll (s r : Triple) : Nat := r.level - s.level - 1

theorem PeakWalk.budget (p : PeakWalk t s n) : n ≤ s.level ∧ s.level ≤ 2*n := by
  induction p with
  | start => decide
  | step _ e ih => have k := e.layers; omega

theorem PeakWalk.pay (p : PeakWalk t s n) (e : Edge t s r i h) :
    r.level - (n+1) = s.level - n + toll s r ∧ toll s r ≤ 1 := by
  have k := e.layers
  have l := p.budget
  unfold toll
  omega

theorem Dominates.self (s : Triple) : Dominates s s :=
  ⟨⟨rfl,id⟩,⟨rfl,id⟩,⟨rfl,id⟩⟩

theorem Dominates.chain (a : Dominates s r) (b : Dominates r v) : Dominates s v :=
  ⟨⟨a.x.1.trans b.x.1,b.x.2 ∘ a.x.2⟩,⟨a.y.1.trans b.y.1,b.y.2 ∘ a.y.2⟩,
   ⟨a.z.1.trans b.z.1,b.z.2 ∘ a.z.2⟩⟩

/-- 从任意中间状态出发再走指定步数。 -/
inductive Suffix (t : List Nat) (s : Triple) : Triple → Nat → Prop where
  | nil : Suffix t s s 0
  | snoc {r u n i} : Suffix t s r n → Edge t r u i (r.peak t i) → Suffix t s u (n+1)

theorem Suffix.append (h : Suffix t s r m) (p : PeakWalk t s n) : PeakWalk t r (n+m) := by
  induction h with
  | nil => exact p
  | snoc _ e ih => exact .step ih e

theorem Suffix.up (h : Suffix t s r m) (d : Dominates s v) :
    ∃ u, Suffix t v u m ∧ Dominates r u := by
  induction h with
  | nil => exact ⟨_,.nil,d⟩
  | snoc _ e ih =>
    obtain ⟨_,a,b⟩ := ih
    obtain ⟨_,f,g⟩ := e.up b
    exact ⟨_,.snoc a f,g⟩

theorem Suffix.prune (h : Suffix t s r m) (p : PeakWalk t s n) (q : PeakWalk t v k)
    (d : Dominates s v) (less : v.level - k ≤ s.level - n) (fin : r.done t = true) :
    ∃ u, PeakWalk t u (k+m) ∧ u.done t = true ∧ n+m ≤ k+m ∧
      u.level - (k+m) ≤ r.level - (n+m) := by
  obtain ⟨u,a,b⟩ := h.up d
  have le := p.budget
  have e := d.eq_level
  have f := b.eq_level
  exact ⟨u,a.append q,b.finished fin,by omega,by omega⟩

/-- 不要求每行可达，也不要求列出所有弱状态。 -/
structure Barrier (t : List Nat) (cap : Nat) (R : Triple → Nat → Prop) : Prop where
  init : R start.strip 0
  reject : ∀ s d, R s d → s.done t ≠ true
  close : ∀ s d r i, R s d → Edge t s r i (s.peak t i) → d + toll s r ≤ cap →
    ∃ v k, R v k ∧ Dominates r v ∧ k ≤ d + toll s r

theorem Barrier.reach {R} (b : Barrier t cap R) (p : PeakWalk t s n)
    (bd : s.level - n ≤ cap) : ∃ v d, R v d ∧ Dominates s v ∧ d ≤ s.level - n := by
  induction p with
  | start => exact ⟨_,_,b.init,.self _,Nat.zero_le _⟩
  | @step s r n i w e ih =>
    have pay := (w.pay e).1
    obtain ⟨v,d,a,f,k⟩ := ih (by omega)
    obtain ⟨u,g,l⟩ := e.up f
    have eq : toll v u = toll s r := by rw [toll,toll,← f.eq_level,← l.eq_level]
    obtain ⟨x,y,c,m,j⟩ := b.close v d u i a g (by omega)
    exact ⟨x,y,c,l.chain m,by omega⟩

theorem barrier_iff (t : List Nat) (cap : Nat) :
    (∃ R, Barrier t cap R) ↔
    ∀ s n, PeakWalk t s n → s.done t = true → cap < s.level - n := by
  constructor
  · rintro ⟨R,b⟩ s n p h
    apply Nat.lt_of_not_ge
    intro le
    obtain ⟨v,d,a,f,_⟩ := b.reach p le
    exact b.reject v d a (f.finished h)
  · intro no
    let R := fun s d => ∃ n, PeakWalk t s n ∧ d = s.level - n ∧ d ≤ cap
    refine ⟨R,⟨⟨0,.start,rfl,Nat.zero_le _⟩,?_,?_⟩⟩
    · rintro s d ⟨n,p,rfl,h⟩ a
      exact Nat.not_lt_of_ge h (no _ _ p a)
    · rintro s d r i ⟨n,p,rfl,_⟩ e bd
      exact ⟨r,_,⟨n+1,.step p e,(p.pay e).1.symm,bd⟩,.self _,Nat.le_refl _⟩

theorem barrier_cost {w : List Nat} (hw : AlphabetOK w) (D : Nat) :
    (∃ R, Barrier (pad w) (D+3) R) ↔
    ∀ xs, valid w xs = true → D < cost w xs := by
  rw [barrier_iff]
  constructor
  · intro no xs h
    obtain ⟨s,p,a⟩ := (exact_peak hw).mp ⟨xs,h,rfl⟩
    have b := no _ _ p a
    have z : s.level = 3 * (pad w).length :=
      State.complete_level (s := ⟨s.x,s.y,s.z,3⟩) a
    unfold cost
    omega
  · intro no s n p a
    obtain ⟨xs,h,rfl⟩ := (exact_peak hw).mpr ⟨s,p,a⟩
    have b := no _ h
    have z : s.level = 3 * (pad w).length :=
      State.complete_level (s := ⟨s.x,s.y,s.z,3⟩) a
    unfold cost at b
    omega

#print axioms Suffix.prune
#print axioms barrier_cost
end Audit592.Coord
