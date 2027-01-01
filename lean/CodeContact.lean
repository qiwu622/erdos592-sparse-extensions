import CodeViews

/-! 从游程表抽取有限的时间和峰值条件。坐标可有间隙，长度无统一上界。 -/
namespace Audit592.Codes
open Actor Edge

def Edge.actor (e : Edge) (i : Nat) : Actor := if i % 2 = 0 then e.left else e.right

def Edge.other (e : Edge) (i : Nat) : Edge :=
  match e with
  | AB => if i % 2 = 0 then AC else BC
  | AC => if i % 2 = 0 then AB else BC
  | BC => if i % 2 = 0 then AB else AC

theorem Edge.kept (e : Edge) (i : Nat) : (e.other i).keep (e.actor i) = true := by
  cases e <;> by_cases h : i % 2 = 0 <;> simp [other,actor,h,keep,left,right]

theorem Edge.opposite (e : Edge) (i : Nat) : e.other i ≠ e := by
  cases e <;> by_cases h : i % 2 = 0 <;> simp [other,h]

theorem Edge.back {e : Edge} {i j : Nat} (same : (e.other i).actor j = e.actor i) :
    (e.other i).other j = e := by
  cases e <;> by_cases a : i % 2 = 0 <;> by_cases b : j % 2 = 0 <;>
    simp [actor,other,a,b,left,right] at same ⊢

theorem roles_at (e : Edge) (n i : Nat) (h : i < (roles e n).length) :
    (roles e n)[i] = e.actor i := by
  induction n generalizing i with
  | zero =>
    rw [roles_length] at h
    have : i = 0 := by omega
    subst i
    rfl
  | succ n ih =>
    match i with
    | 0 => rfl
    | 1 => rfl
    | i+2 =>
      simp only [roles,List.getElem_cons_succ]
      rw [ih]
      simp [Edge.actor]

def Template.last (t : Template) := 2*t.size-1

def Template.level (t : Template) (i : Nat) : Option Nat :=
  if 2 ≤ i ∧ i < t.last then t.bands[i-2]? else none

theorem Template.tail {t : Template} (pos : 0 < t.size) : t.last+1 = 2*t.size := by
  unfold last; omega

theorem Template.odd {t : Template} (pos : 0 < t.size) : t.last % 2 ≠ 0 := by
  have h := Template.tail pos
  omega

/-- 三个有限投影中只记录末时刻和峰值。 -/
structure Events where
  finish : Edge → Nat → Nat
  point : Edge → Nat → Entry

def Events.At (d : Events) (e : Edge) (i x : Nat) :=
  x ≤ d.finish e i ∧ ∀ j, j < i → d.finish e j < x

/-- 投影必须同时覆盖另一侧的末时刻和峰值。 -/
structure Tracks (t : Template) (d : Events) : Prop where
  positive : 0 < t.size
  rising : ∀ e i j, i < j → j ≤ 2*t.size → d.finish e i < d.finish e j
  located : ∀ e i, i ≤ 2*t.size → d.At e i (d.point e i).1
  endpoint : ∀ e i, i ≤ 2*t.size → ∃ j, j ≤ 2*t.size ∧ (e.other i).actor j = e.actor i ∧
    d.At (e.other i) j (d.finish e i)
  peak : ∀ e i, i ≤ 2*t.size → ∃ j, j ≤ 2*t.size ∧ (e.other i).actor j = e.actor i ∧
    d.At (e.other i) j (d.point e i).1 ∧ FineLE (d.point e i) (d.point (e.other i) j)
  levels : ∀ e i b, t.level i = some b → (d.point e i).2.tier = b

variable {u : Actor → Tree} {e : Edge} {v : View} {vs : Views} {t : Template}

/-- 存在性和完备性都只用到每个角色拼接出的完整词。 -/
theorem RunList.locate {L : List (Block Actor)} {a : Actor} {x : Nat}
    (r : RunList e.keep u L) (kept : e.keep a = true) (mem : x ∈ preorder (u a)) :
    ∃ (i : Nat) (h : i < L.length), L[i].1 = a ∧ x ∈ L[i].2 := by
  have m : x ∈ integers a L := by simpa only [r.words, kept, ↓reduceIte] using mem
  obtain ⟨xs,b,h⟩ := List.mem_flatten.mp m
  obtain ⟨i,il,eq⟩ := List.mem_iff_getElem.mp ((mem_blocksOf_iff ..).mp b)
  exact ⟨i,il,by rw [eq],by rw [eq]; exact h⟩

theorem RunList.in_word {L : List (Block Actor)} {i x : Nat}
    (r : RunList e.keep u L) (hi : i < L.length) (mem : x ∈ L[i].2) :
    x ∈ preorder (u L[i].1) := by
  have m : x ∈ integers L[i].1 L := List.mem_flatten.mpr
    ⟨_, (mem_blocksOf_iff ..).mpr (List.getElem_mem hi),mem⟩
  rw [r.words] at m
  split at m
  · exact m
  · contradiction

def EdgeRead.close (r : EdgeRead u e v) (i : Nat) : Nat :=
  if h : i < r.blocks.length then r.blocks[i].2.max (r.real.nonempty _ (List.getElem_mem h)) else 0

theorem EdgeRead.close_mem (r : EdgeRead u e v) {i : Nat} (hi : i < r.blocks.length) :
    r.close i ∈ r.blocks[i].2 := by
  simp only [close,hi,↓reduceDIte]
  exact List.max_mem _

theorem EdgeRead.le_close (r : EdgeRead u e v) {i x : Nat} (hi : i < r.blocks.length)
    (m : x ∈ r.blocks[i].2) : x ≤ r.close i := by
  simp only [close,hi,↓reduceDIte]
  exact List.le_max_of_mem m

theorem EdgeRead.earlier (r : EdgeRead u e v) {i x : Nat} (hi : i < r.blocks.length)
    (m : x ∈ r.blocks[i].2) (j : Nat) (lt : j < i) : r.close j < x :=
  blocks_ordered r.real.ordered lt (by omega) hi (r.close_mem _) m

theorem EdgeRead.len (r : EdgeRead u e v) (h : looks t e v = true) :
    r.blocks.length = 2*t.size+1 := r.measured.length.trans (looks.length_eq h)

theorem EdgeRead.actor_eq (r : EdgeRead u e v) (h : looks t e v = true) {i : Nat}
    (hi : i < r.blocks.length) : r.blocks[i].1 = e.actor i := by
  have eq := r.measured.roles.trans (looks.roles_eq h)
  have m := get_by_eq eq (i := i) rfl (by simpa using hi) (by rw [←eq]; simpa using hi)
  simpa only [List.getElem_map,roles_at] using m

abbrev Readers (u : Actor → Tree) (vs : Views) := ∀ e, EdgeRead u e (vs e)

def readEvents (r : Readers u vs) : Events := ⟨fun e => (r e).close,fun e => (r e).point⟩

theorem readAt (r : Readers u vs) {i x : Nat} (hi : i < (r e).blocks.length)
    (m : x ∈ (r e).blocks[i].2) : (readEvents r).At e i x :=
  ⟨(r e).le_close hi m,(r e).earlier hi m⟩

theorem readAcross (r : Readers u vs) (l : ∀ f, looks t f (vs f) = true)
    {i x : Nat} (hi : i < (r e).blocks.length) (m : x ∈ (r e).blocks[i].2) :
    ∃ (j : Nat) (hj : j < (r (e.other i)).blocks.length), (e.other i).actor j = e.actor i ∧
    x ∈ (r (e.other i)).blocks[j].2 := by
  have w := (r e).real.in_word hi m
  rw [(r e).actor_eq (l e) hi] at w
  obtain ⟨j,hj,a,b⟩ := (r (e.other i)).real.locate (e.kept i) w
  rw [(r _).actor_eq (l _) hj] at a
  exact ⟨j,hj,a,b⟩

theorem readTracks (r : Readers u vs) (l : ∀ e, looks t e (vs e) = true)
    (pos : 0 < t.size) : Tracks t (readEvents r) := by
  have size := fun e => (r e).len (l e)
  have len := fun e => looks.length_eq (l e)
  refine ⟨pos,?_,?_,?_,?_,?_⟩
  · intro e i j lt hj
    have h : j < (r e).blocks.length := by rw [size]; omega
    exact (r e).earlier h ((r e).close_mem h) _ lt
  · intro e i hi
    exact readAt r (e := e) (by rw [size]; omega)
      ((r e).peak i (by rw [len]; omega)).1.inside
  · intro e i hi
    have h : i < (r e).blocks.length := by rw [size]; omega
    obtain ⟨j,hj,a,b⟩ := readAcross r l h ((r e).close_mem h)
    exact ⟨j,by rw [size] at hj; omega,a,readAt r hj b⟩
  · intro e i hi
    have h : i < (r e).blocks.length := by rw [size]; omega
    have p := ((r e).peak i (by rw [len]; omega)).1
    obtain ⟨j,hj,a,b⟩ := readAcross r l h p.inside
    have jn : j ≤ 2*t.size := by rw [size] at hj; omega
    have q := ((r (e.other i)).peak j (by rw [len]; omega)).1
    refine ⟨j,jn,a,readAt r hj b,?_⟩
    rw [(r e).actor_eq (l _) h] at p
    rw [(r _).actor_eq (l _) hj,a] at q
    exact p.contact q b
  · intro e i b hb
    unfold Template.level at hb
    split at hb
    · next h =>
      obtain ⟨hbnd,eq⟩ := List.getElem?_eq_some_iff.mp hb
      have tail := Template.tail pos
      change ((r e).point i).2.tier = b
      rw [((r e).peak i (by rw [len]; omega)).2,looks.tier_eq (l e) i h.1 (by rw [len]; omega)]
      exact eq
    · contradiction

end Audit592.Codes
#print axioms Audit592.Codes.readAcross
#print axioms Audit592.Codes.readTracks
