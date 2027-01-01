import BoxZone

/-! 一列的有限状态。每个状态同时记录原机位置和该列已读前缀的标记。
未实现的编号也给一个真实代表，故表的每一行均可核对。 -/
namespace Audit592.Box.Build
open Coord Coord.Mix Coord.Tensor SourceLanguage
noncomputable section

def Small (d : DFA) := d.start < 9 ∧ ∀ q, q < 9 → ∀ x, 1 ≤ x ∧ x ≤ 3 → d.next q x < 9

theorem source_small (c : Column) : Small (source c) := by
  constructor
  · change tag c.start 0 < 9
    cases c.start <;> decide
  intro q _ x hx
  simp only [source]
  split
  · unfold tag; cases decide (4 ≤ q) <;> simp <;> omega
  decide

def place (d : DFA) : Word → Nat := List.foldl d.next d.start
variable {d : DFA} {w : Word} {k x i : Nat}

theorem snoc_place (d : DFA) (w : Word) (x : Nat) :
    place d (w++[x]) = d.next (place d w) x := by simp [place]

theorem place_ok (h : Small d) (a : Alphabet w) : place d w < 9 := by
  suffices ∀ q, q < 9 → List.foldl d.next q w < 9 from this _ h.1
  induction w with
  | nil => exact fun _ m => m
  | cons x w ih =>
    obtain ⟨e,t⟩ := List.forall_mem_cons.mp a
    exact fun q m => ih t _ (h.2 q m x e)

theorem arrival (d : DFA) (w : Word) : d.has w = d.accept (place d w) := by
  suffices ∀ q, d.run q w = d.accept (List.foldl d.next q w) from this _
  induction w with
  | nil => exact fun _ => rfl
  | cons x w ih => exact fun q => ih _

def cap (k : Nat) := 9 * 2 ^ ((pool k).length ^ 2)
def slot (k : Nat) (d : DFA) (w : Word) := place d w + 9 * stamp k w

theorem slot_lt (k : Nat) (h : Small d) (a : Alphabet w) : slot k d w < cap k := by
  have u := place_ok h a
  have y := finite k w
  unfold slot cap
  omega

structure Plane (k : Nat) (d : DFA) where
  rep : Nat → Word
  valid : ∀ i, Alphabet (rep i)
  base : ∀ w, Alphabet w → place d (rep (slot k d w)) = place d w
  mark : ∀ w, Alphabet w → stamp k (rep (slot k d w)) = stamp k w
  small : Small d

theorem plane_exists (k : Nat) (h : Small d) : Nonempty (Plane k d) := by
  classical
  have witness (i : Nat) : ∃ u, Alphabet u ∧
      ∀ w, Alphabet w → slot k d w = i → slot k d u = slot k d w := by
    by_cases m : ∃ u, Alphabet u ∧ slot k d u = i
    · obtain ⟨u,a,r⟩ := m
      exact ⟨u,a,fun _ _ e => r.trans e.symm⟩
    exact ⟨[],by simp [Alphabet],fun w a e => (m ⟨w,a,e⟩).elim⟩
  let r := fun i => (witness i).choose
  have b (i) : Alphabet (r i) := (witness i).choose_spec.1
  have same (w) (a : Alphabet w) :
      place d (r (slot k d w)) = place d w ∧ stamp k (r (slot k d w)) = stamp k w := by
    have e : slot k d (r (slot k d w)) = slot k d w :=
      (witness (slot k d w)).choose_spec.2 w a rfl
    have u := place_ok h a
    have v := place_ok h (b (slot k d w))
    unfold slot at e
    change place d (r (slot k d w)) + 9 * stamp k (r (slot k d w)) =
      place d w + 9 * stamp k w at e
    constructor <;> omega
  exact ⟨r,b,fun w a => (same w a).1,fun w a => (same w a).2,h⟩

namespace Plane
variable (p : Plane k d)

def init (_ : Plane k d) := slot k d []
def go (i x : Nat) := slot k d (p.rep i ++ [x])
def pos (i : Nat) := place d (p.rep i)
def live (i : Nat) := d.accept (p.pos i)
def machine (f : Nat → Bool) : DFA := ⟨cap k,p.init,f,p.go⟩
def part (j : Nat) := p.machine (fun i => i == j)

theorem start : p.init < cap k := slot_lt _ p.small (by simp [Alphabet])
theorem begin_pos : p.pos p.init = d.start := p.base [] (by simp [Alphabet])
theorem begin_mark : stamp k (p.rep p.init) = stamp k [] := p.mark [] (by simp [Alphabet])

theorem letter (i : Nat) (e : 1 ≤ x ∧ x ≤ 3) : Alphabet (p.rep i ++ [x]) := by
  intro y m
  rcases List.mem_append.mp m with a|a
  · exact p.valid i y a
  rwa [List.mem_singleton.mp a]

theorem step_lt (i : Nat) (e : 1 ≤ x ∧ x ≤ 3) : p.go i x < cap k :=
  slot_lt k p.small (p.letter i e)

theorem step_pos (i : Nat) (e : 1 ≤ x ∧ x ≤ 3) : p.pos (p.go i x) = d.next (p.pos i) x :=
  (p.base _ (p.letter i e)).trans (snoc_place d _ _)

theorem step_mark (i : Nat) (e : 1 ≤ x ∧ x ≤ 3) :
    stamp k (p.rep (p.go i x)) = stamp k (p.rep i ++ [x]) := p.mark _ (p.letter i e)

end Plane
end
end Audit592.Box.Build
#print axioms Audit592.Box.Build.plane_exists
