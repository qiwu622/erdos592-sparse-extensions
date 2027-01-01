import CoordReconstruct

/-! 只看三个游标。增长条件替代上一角色，最高许可高度支配所有更低高度。 -/
namespace Audit592.Coord

def Strong (u v : Cursor) : Prop :=
  u.k = v.k ∧ (u.met = true → v.met = true)

def limit (t : List Nat) (a b i : Nat) (s : Cursor) : Nat :=
  if i == a || i == b then
    if s.k != 0 && i == actor a b (t.length-s.k) then target t s.k
    else target t (s.k+1)
  else 4

theorem push_limit {t : List Nat} {a b i h : Nat} {s r : Cursor}
    (e : push t a b i h s = some r) (le : h ≤ 3) : h ≤ limit t a b i s := by
  unfold push at e
  unfold limit
  split
  · rename_i keep
    simp only [keep,↓reduceIte] at e
    split
    · rename_i same
      simp only [same,↓reduceIte] at e
      split at e
      · rename_i f
        simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at f
        omega
      · contradiction
    · rename_i diff
      simp only [diff,Bool.false_eq_true,↓reduceIte] at e
      split at e
      · rename_i f
        simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at f
        omega
      · contradiction
  · omega

theorem hit_up {u h k : Nat} (lo : h ≤ k) (hi : k ≤ u)
    (a : hit u h = true) : hit u k = true := by
  simp only [hit,Bool.or_eq_true,beq_iff_eq] at *
  omega

theorem push_up {t : List Nat} {a b i h k : Nat} {s v r : Cursor}
    (e : push t a b i h s = some r) (d : Strong s v)
    (lo : h ≤ k) (hi : k ≤ limit t a b i v) :
    ∃ w, push t a b i k v = some w ∧ Strong r w := by
  obtain ⟨n,x⟩ := s
  obtain ⟨m,y⟩ := v
  obtain ⟨eq,xy⟩ := d
  change n = m at eq
  subst m
  change x = true → y = true at xy
  unfold limit at hi
  unfold push at e ⊢
  split at hi
  · rename_i keep
    simp only [keep,↓reduceIte] at e ⊢
    split at hi
    · rename_i same
      simp only [same,↓reduceIte] at e ⊢
      split at e
      · cases e
        have good : (target t n == 4 || decide (k ≤ target t n)) = true :=
          by rw [Bool.or_eq_true]; exact .inr (decide_eq_true hi)
        rw [ite_eq_left good]
        refine ⟨_,rfl,rfl,?_⟩
        simp only [Bool.or_eq_true]
        exact Or.imp xy (hit_up lo hi)
      · contradiction
    · rename_i diff
      simp only [diff,Bool.false_eq_true,↓reduceIte] at e ⊢
      split at e
      · rename_i f
        cases e
        simp only [Bool.and_eq_true] at f
        split
        · exact ⟨_,rfl,rfl,hit_up lo hi⟩
        · rename_i bad
          apply False.elim
          apply bad
          simp only [Bool.and_eq_true,Bool.or_eq_true]
          exact ⟨⟨⟨xy f.1.1.1,f.1.1.2⟩,f.1.2⟩,.inr (decide_eq_true hi)⟩
      · contradiction
  · rename_i skip
    simp only [skip,Bool.false_eq_true,↓reduceIte] at e ⊢
    cases e
    exact ⟨_,rfl,rfl,xy⟩

structure Triple where
  x : Cursor
  y : Cursor
  z : Cursor
  deriving DecidableEq, Repr

def State.strip (s : State) : Triple := ⟨s.x,s.y,s.z⟩
def Triple.level (s : Triple) := s.x.k + s.y.k + s.z.k
def Triple.done (t : List Nat) (s : Triple) := (State.mk s.x s.y s.z 3).complete t
def Triple.peak (t : List Nat) (s : Triple) (i : Nat) :=
  min 3 (min (limit t 0 1 i s.x) (min (limit t 0 2 i s.y) (limit t 1 2 i s.z)))

structure Edge (t : List Nat) (s r : Triple) (i h : Nat) : Prop where
  role : i < 3
  low : 1 ≤ h
  high : h ≤ 3
  grows : s.level < r.level
  x : push t 0 1 i h s.x = some r.x
  y : push t 0 2 i h s.y = some r.y
  z : push t 1 2 i h s.z = some r.z

theorem edge_of_next {s r : State} (w : Walk t s n) (e : next t s i h = some r) :
    Edge t s.strip r.strip i h := by
  obtain ⟨a,-,b,c,-,x,y,z⟩ := next_parts e
  exact ⟨a,b,c,next_level w.recent e,x,y,z⟩

theorem no_growth {s r : Cursor} (e : push t a b i h s = some r)
    (p : (i = a ∨ i = b) → s.current t a b i) : r.k = s.k := by
  by_cases m : i = a ∨ i = b
  · obtain ⟨nz,eq⟩ := p m
    have keep : (i == a || i == b) = true := by simpa using m
    have same : (s.k != 0 && i == actor a b (t.length-s.k)) = true := by
      simp [eq,Nat.ne_of_gt nz]
    simp only [push,keep,same,↓reduceIte] at e
    split at e
    · cases e; rfl
    · contradiction
  · rw [push_idle (fun h => m (.inl h)) (fun h => m (.inr h)) e]

theorem Edge.lift {s : State} {r : Triple} (w : Walk t s n) (e : Edge t s.strip r i h) :
    next t s i h = some ⟨r.x,r.y,r.z,i⟩ := by
  have ne : i ≠ s.last := by
    intro eq
    subst i
    rcases w.recent with a|⟨-,x,y,z⟩
    · have p := e.role
      rw [a] at p
      exact Nat.lt_irrefl _ p
    · have gx := no_growth e.x x
      have gy := no_growth e.y y
      have gz := no_growth e.z z
      have g := e.grows
      rw [Triple.level,Triple.level,gx,gy,gz] at g
      exact Nat.lt_irrefl _ g
  have f : (i < 3 && i != s.last && 1 ≤ h && h ≤ 3) = true := by
    simp [e.role,ne,e.low,e.high]
  rw [next,ite_eq_left f]
  have x : push t 0 1 i h s.x = some r.x := e.x
  have y : push t 0 2 i h s.y = some r.y := e.y
  have z : push t 1 2 i h s.z = some r.z := e.z
  simp only [x,y,z]
  rfl

structure Dominates (s v : Triple) : Prop where
  x : Strong s.x v.x
  y : Strong s.y v.y
  z : Strong s.z v.z

theorem Dominates.eq_level (d : Dominates s v) : s.level = v.level := by
  rw [Triple.level,Triple.level,d.x.1,d.y.1,d.z.1]

theorem Dominates.finished (d : Dominates s v) (a : s.done t = true) : v.done t = true := by
  simp only [Triple.done,State.complete,Bool.and_eq_true,beq_iff_eq] at a ⊢
  obtain ⟨⟨⟨⟨⟨x,y⟩,z⟩,hx⟩,hy⟩,hz⟩ := a
  exact ⟨⟨⟨⟨⟨d.x.1.symm.trans x,d.y.1.symm.trans y⟩,d.z.1.symm.trans z⟩,
    d.x.2 hx⟩,d.y.2 hy⟩,d.z.2 hz⟩

theorem Edge.maximal (e : Edge t s r i h) : h ≤ s.peak t i := by
  have x := push_limit e.x e.high
  have y := push_limit e.y e.high
  have z := push_limit e.z e.high
  have a := e.high
  unfold Triple.peak
  omega

theorem Edge.up (e : Edge t s r i h) (d : Dominates s v) :
    ∃ w, Edge t v w i (v.peak t i) ∧ Dominates r w := by
  have ki {a b : Nat} {x y : Cursor} (m : Strong x y) :
      limit t a b i x = limit t a b i y := by unfold limit; rw [m.1]
  have eq : s.peak t i = v.peak t i := by
    rw [Triple.peak,Triple.peak,ki d.x,ki d.y,ki d.z]
  have lo := e.maximal
  rw [eq] at lo
  obtain ⟨x,ex,dx⟩ := push_up e.x d.x lo (by unfold Triple.peak; omega)
  obtain ⟨y,ey,dy⟩ := push_up e.y d.y lo (by unfold Triple.peak; omega)
  obtain ⟨z,ez,dz⟩ := push_up e.z d.z lo (by unfold Triple.peak; omega)
  have a : Dominates r ⟨x,y,z⟩ := ⟨dx,dy,dz⟩
  refine ⟨_,⟨e.role,Nat.le_trans e.low lo,by unfold Triple.peak; omega,?_,ex,ey,ez⟩,a⟩
  rw [← d.eq_level,← a.eq_level]
  exact e.grows

inductive PeakWalk (t : List Nat) : Triple → Nat → Prop where
  | start : PeakWalk t start.strip 0
  | step {s r n i} : PeakWalk t s n → Edge t s r i (s.peak t i) → PeakWalk t r (n+1)

theorem PeakWalk.lift (a : PeakWalk t s n) : ∃ v : State, Walk t v n ∧ v.strip = s := by
  induction a with
  | start => exact ⟨_,.start,rfl⟩
  | step _ e ih =>
    obtain ⟨v,p,rfl⟩ := ih
    exact ⟨_,.step p (e.lift p),rfl⟩

theorem Walk.peak (a : Walk t s n) : ∃ v, PeakWalk t v n ∧ Dominates s.strip v := by
  induction a with
  | start => exact ⟨_,.start,⟨rfl,id⟩,⟨rfl,id⟩,⟨rfl,id⟩⟩
  | step p e ih =>
    obtain ⟨v,a,d⟩ := ih
    obtain ⟨r,h,k⟩ := (edge_of_next p e).up d
    exact ⟨_,.step a h,k⟩

theorem exact_peak {w : List Nat} {n : Nat} (hw : AlphabetOK w) :
    (∃ xs, valid w xs = true ∧ xs.length = n) ↔
    ∃ s, PeakWalk (pad w) s n ∧ s.done (pad w) = true := by
  rw [exact_walk hw]
  constructor
  · rintro ⟨s,a,c⟩
    obtain ⟨v,p,d⟩ := a.peak
    exact ⟨v,p,d.finished c⟩
  · rintro ⟨s,a,c⟩
    obtain ⟨v,p,rfl⟩ := a.lift
    exact ⟨v,p,c⟩

#print axioms Edge.lift
#print axioms exact_peak
end Audit592.Coord
