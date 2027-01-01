import Coordination

/-! 固定三角色的次序，逐步合并两份高度记录。只要求合并运算保最大值。
不同投影中的同一物理位置在合并前后始终对应同一个角色。 -/
namespace Audit592.Coord.Threshold
open Codes
abbrev Mixer := Nat → Nat → Nat

structure GoodMix (f : Mixer) : Prop where
  max_eq (a b c d : Nat) : f (max a b) (max c d) = max (f a c) (f b d)
  range (a b : Nat) : 1 ≤ a → a ≤ 3 → 1 ≤ b → b ≤ 3 → 1 ≤ f a b ∧ f a b ≤ 3

inductive Sync (f : Mixer) : List Move → List Move → List Move → Prop where
  | nil : Sync f [] [] []
  | cons {xs ys zs} (i h k : Nat) : Sync f xs ys zs →
      Sync f ((i,h)::xs) ((i,k)::ys) ((i,f h k)::zs)

variable {f : Mixer} {xs ys zs : List Move} {a b : Nat}

theorem Sync.make (f : Mixer) (e : xs.map Prod.fst = ys.map Prod.fst) :
    ∃ zs, Sync f xs ys zs := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨[],.nil⟩
    | cons => simp at e
  | cons x xs ih =>
    rcases x with ⟨i,h⟩
    cases ys with
    | nil => simp at e
    | cons y ys =>
      rcases y with ⟨j,k⟩
      simp only [List.map_cons,List.cons.injEq] at e
      obtain ⟨rfl,q⟩ := e
      obtain ⟨zs,z⟩ := ih q
      exact ⟨_,.cons _ _ _ z⟩

theorem Sync.left (s : Sync f xs ys zs) : zs.map Prod.fst = xs.map Prod.fst := by
  induction s with
  | nil => rfl
  | cons _ _ _ _ ih => simp only [List.map_cons,ih]

theorem Sync.prepend (s : Sync f xs ys zs) (m : GoodMix f) (i h k : Nat) :
    Sync f (prependRun Nat.max i h xs) (prependRun Nat.max i k ys)
      (prependRun Nat.max i (f h k) zs) := by
  cases s with
  | nil => exact .cons _ _ _ .nil
  | cons j u v t =>
    by_cases e : i = j
    · subst j
      simp only [prependRun,↓reduceIte,← m.max_eq]
      exact .cons _ _ _ t
    · simp only [prependRun,e,↓reduceIte]
      exact .cons _ _ _ (.cons _ _ _ t)

theorem Sync.projected (s : Sync f xs ys zs) (m : GoodMix f) (a b : Nat) :
    Sync f (tape a b xs) (tape a b ys) (tape a b zs) := by
  unfold tape
  induction s with
  | nil => exact .nil
  | cons i h k _ ih =>
    simp only [project]
    split
    · exact ih.prepend m i h k
    exact ih

theorem Sync.legal (s : Sync f xs ys zs) (m : GoodMix f)
    (lx : Coord.legal a xs = true) (ly : Coord.legal a ys = true) :
    Coord.legal a zs = true := by
  induction s generalizing a with
  | nil => rfl
  | cons i h k _ ih =>
    simp only [Coord.legal,Bool.and_eq_true,decide_eq_true_eq] at lx ly ⊢
    obtain ⟨u,v⟩ := m.range h k lx.1.1.2 lx.1.2 ly.1.1.2 ly.1.2
    exact ⟨⟨⟨lx.1.1.1,u⟩,v⟩,ih lx.2 ly.2⟩

/-- 自由端恰好与自由端配对。其余位置的读数服从合并运算。 -/
inductive Read (f : Mixer) : List Nat → List Nat → List Nat → Prop where
  | nil : Read f [] [] []
  | free {u v w} : Read f u v w → Read f (4::u) (4::v) (4::w)
  | step {u v w i j} : i ≠ 4 → j ≠ 4 → Read f u v w → Read f (i::u) (j::v) (f i j::w)

variable {u v w : List Nat}

theorem Read.padded (p : Read f u v w) : Read f (pad u) (pad v) (pad w) := by
  apply Read.free
  apply Read.free
  change Read f (u ++ [4,4]) (v ++ [4,4]) (w ++ [4,4])
  induction p with
  | nil => exact .free (.free .nil)
  | free _ ih => exact .free ih
  | step l r _ ih => exact .step l r ih

theorem Read.fits (p : Read f u v w) (s : Sync f xs ys zs)
    (x : Coord.fits a b u xs = true) (y : Coord.fits a b v ys = true) :
    Coord.fits a b w zs = true := by
  induction p generalizing a b xs ys zs with
  | nil => cases s <;> simp_all only [Coord.fits,Bool.false_eq_true]
  | free _ ih =>
    cases s with
    | nil => contradiction
    | cons i h k t =>
      simp only [Coord.fits,Bool.and_eq_true,beq_self_eq_true,Bool.true_or] at x y ⊢
      exact ⟨x.1,ih t x.2 y.2⟩
  | step l r _ ih =>
    cases s with
    | nil => contradiction
    | cons i h k t =>
      simp only [Coord.fits,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at x y ⊢
      exact ⟨⟨x.1.1,.inr (by rw [x.1.2.resolve_left l,y.1.2.resolve_left r])⟩,
        ih t x.2 y.2⟩

def WordOK (w : List Nat) := w.length % 2 = 1 ∧ ∀ i ∈ w, 1 ≤ i ∧ i ≤ 3

theorem combine (m : GoodMix f) (p : Read f u v w) (hw : WordOK w)
    (s : Sync f xs ys zs) (x : valid u xs = true) (y : valid v ys = true) :
    valid w zs = true := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at x y ⊢
  exact ⟨⟨⟨⟨⟨hw.1,hw.2⟩,s.legal m x.1.1.1.2 y.1.1.1.2⟩,
    p.padded.fits (s.projected m 0 1) x.1.1.2 y.1.1.2⟩,
    p.padded.fits (s.projected m 0 2) x.1.2 y.1.2⟩,
    p.padded.fits (s.projected m 1 2) x.2 y.2⟩

end Audit592.Coord.Threshold
#print axioms Audit592.Coord.Threshold.combine
