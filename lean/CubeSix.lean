import Espacios
import Mathlib.Data.Nat.Pairing

/-! 固定稿 RamseyCuatro 的六元推广。见 scripts/emit_cube.py。 -/
noncomputable section
open Filter
namespace Particion592.Modelos.Cube

abbrev Pred := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop

def grande (P : Pred) :=
  ∀ᶠ a in semillas, ∀ᶠ b in semillas, ∀ᶠ c in semillas, ∀ᶠ d in semillas, ∀ᶠ e in semillas, ∀ᶠ f in semillas, P a b c d e f

theorem signo (P : Pred) : grande (fun a b c d e f => P a b c d e f ↔ grande P) := by
  by_cases h : grande P
  · simp only [h,iff_true]
  have w : grande (fun a b c d e f => ¬ P a b c d e f) := by
    unfold grande at *
    simpa only [Ultrafilter.eventually_not] using h
  simpa only [h,iff_false] using w

theorem conj {P Q : Pred} (h : grande P) (v : grande Q) : grande (fun a b c d e f =>
    P a b c d e f ∧ Q a b c d e f) := by
  unfold grande at *
  filter_upwards [h,v] with a ha va
  filter_upwards [ha,va] with b hb vb
  filter_upwards [hb,vb] with c hc vc
  filter_upwards [hc,vc] with d hd vd
  filter_upwards [hd,vd] with e he ve
  exact he.and ve

def ant {n : ℕ} (i : Fin n) (j : Fin i.val) : Fin n := ⟨j.val,j.isLt.trans i.isLt⟩

def paso (P : Pred) (n : ℕ) (s : Fin n → ℕ) (t : ℕ) :=
  (∀ᶠ b in semillas, ∀ᶠ c in semillas, ∀ᶠ d in semillas, ∀ᶠ e in semillas, ∀ᶠ f in semillas, P t b c d e f) ∧
  ∀ i : Fin n, s i < t ∧ (∀ᶠ c in semillas, ∀ᶠ d in semillas, ∀ᶠ e in semillas, ∀ᶠ f in semillas, P (s i) t c d e f) ∧
  ∀ j : Fin i.val, (∀ᶠ d in semillas, ∀ᶠ e in semillas, ∀ᶠ f in semillas, P (s (ant i j)) (s i) t d e f) ∧
  ∀ k : Fin j.val, (∀ᶠ e in semillas, ∀ᶠ f in semillas, P (s (ant i (ant j k))) (s (ant i j)) (s i) t e f) ∧
  ∀ l : Fin k.val, (∀ᶠ f in semillas, P (s (ant i (ant j (ant k l)))) (s (ant i (ant j k))) (s (ant i j)) (s i) t f) ∧
  ∀ m : Fin l.val, (P (s (ant i (ant j (ant k (ant l m))))) (s (ant i (ant j (ant k l)))) (s (ant i (ant j k))) (s (ant i j)) (s i) t)
theorem se_puede {P : Pred} (h : grande P) (s : ℕ → ℕ) (n : ℕ)
    (ih : ∀ m < n, paso P m (fun i => s i.val) (s m)) :
    ∃ t, paso P n (fun i => s i.val) t := by
  suffices ∀ᶠ t in semillas, paso P n (fun i => s i.val) t from this.exists
  unfold paso
  apply h.and
  rw [eventually_all]
  intro i
  have r := ih _ i.isLt
  refine ((eventually_gt_atTop _).filter_mono libre).and (r.1.and ?_)
  rw [eventually_all]
  intro j
  refine (r.2 j).2.1.and ?_
  rw [eventually_all]
  intro k
  refine ((r.2 j).2.2 k).1.and ?_
  rw [eventually_all]
  intro l
  refine (((r.2 j).2.2 k).2 l).1.and ?_
  rw [eventually_all]
  intro m
  exact ((((r.2 j).2.2 k).2 l).2 m).1

theorem extraer {P : Pred} (h : grande P) : ∃ s : ℕ → ℕ, StrictMono s ∧
    ∀ a b c d e f, a<b → b<c → c<d → d<e → e<f → P (s a) (s b) (s c) (s d) (s e) (s f) := by
  classical
  let elegir := fun (n : ℕ) (g : ∀ i : ℕ, i<n → ℕ) =>
    if e : ∃ y, paso P n (fun i => g i.val i.isLt) y then e.choose else 0
  let s := fun n => Nat.strongRecOn (motive:=fun _ => ℕ) n elegir
  have q (n) : paso P n (fun i => s i.val) (s n) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have t := se_puede h s n ih
      have eq : s n = t.choose := by
        rw [show s n = elegir n (fun i _ => s i) from Nat.strongRecOn_eq elegir n]
        exact dite_eq_left t
      rw [eq]
      exact t.choose_spec
  exact ⟨s,fun _ b lt => ((q b).2 ⟨_,lt⟩).1,fun _ _ _ _ _ f ab bc cd de ef =>
    (((((q f).2 ⟨_,ef⟩).2.2 ⟨_,de⟩).2 ⟨_,cd⟩).2 ⟨_,bc⟩).2 ⟨_,ab⟩⟩

variable {V : Type*} {G : V → V → Prop}

def Safe (v : ℕ → ℕ → ℕ → V) (G : V → V → Prop) (n t : ℕ) :=
  ∀ a b c d e : Fin (n+1), ¬ G (v a b c) (v d e t)

theorem safe_large (v : ℕ → ℕ → ℕ → V)
    (cap : ∀ a b c d e, ∀ᶠ t in semillas, ¬ G (v a b c) (v d e t)) :
    grande (fun _ _ _ _ n t => Safe v G n t) := by
  unfold grande
  filter_upwards with a
  filter_upwards with b
  filter_upwards with c
  filter_upwards with d
  filter_upwards with n
  unfold Safe
  simp only [eventually_all]
  exact fun _ _ _ _ _ => cap _ _ _ _ _

theorem patterns (v : ℕ → ℕ → ℕ → V)
    (tri : ∀ x y z, G x y → G x z → G y z → False)
    (cap : ∀ a b c d e, ∀ᶠ t in semillas, ¬ G (v a b c) (v d e t)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧
      (∀ a b c d e f, a<b → b<c → c<d → d<e → e<f →
        ¬ G (v (s a) (s b) (s f)) (v (s c) (s d) (s e)) ∧
        ¬ G (v (s a) (s c) (s f)) (v (s b) (s d) (s e)) ∧
        ¬ G (v (s a) (s d) (s f)) (v (s b) (s c) (s e)) ∧
        ¬ G (v (s a) (s e) (s f)) (v (s b) (s c) (s d)) ∧
        ¬ G (v (s a) (s b) (s e)) (v (s a) (s c) (s d))) ∧
      ∀ n t, 4 ≤ n → n < t → Safe v G (s n) (s t) := by
  let P0 : Pred := fun a b c d e f => G (v a b f) (v c d e)
  let P1 : Pred := fun a b c d e f => G (v a c f) (v b d e)
  let P2 : Pred := fun a b c d e f => G (v a d f) (v b c e)
  let P3 : Pred := fun a b c d e f => G (v a e f) (v b c d)
  let P4 : Pred := fun a b c d e _ => G (v a b e) (v a c d)
  obtain ⟨s,h,eq⟩ := extraer (conj (signo P0) (conj (signo P1) (conj (signo P2) (conj (signo P3) (conj (signo P4) (safe_large v cap))))))
  have p0 : ¬ grande P0 := fun u => tri _ _ _
    ((eq 0 1 2 3 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)).1.mpr u)
    ((eq 0 1 4 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide)).1.mpr u)
    ((eq 2 3 4 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)).1.mpr u)
  have p1 : ¬ grande P1 := fun u => tri _ _ _
    ((eq 0 1 3 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)).2.1.mpr u)
    ((eq 0 2 3 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide)).2.1.mpr u)
    ((eq 1 2 4 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)).2.1.mpr u)
  have p2 : ¬ grande P2 := fun u => tri _ _ _
    ((eq 0 1 4 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.1.mpr u)
    ((eq 0 2 3 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.1.mpr u)
    ((eq 1 2 3 4 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.1.mpr u)
  have p3 : ¬ grande P3 := fun u => tri _ _ _
    ((eq 0 1 5 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.1.mpr u)
    ((eq 0 2 3 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.1.mpr u)
    ((eq 1 2 3 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.1.mpr u)
  have p4 : ¬ grande P4 := fun u => tri _ _ _
    ((eq 0 1 2 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2.1.mpr u)
    ((eq 0 1 3 4 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2.1.mpr u)
    ((eq 0 2 3 4 5 7 (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2.1.mpr u)
  refine ⟨s,h,?_,?_⟩
  · intro a b c d e f ab bc cd de ef
    obtain ⟨l,m,n,k,o,_⟩ := eq a b c d e f ab bc cd de ef
    exact ⟨fun u => p0 (l.mp u),fun u => p1 (m.mp u),fun u => p2 (n.mp u),
      fun u => p3 (k.mp u),fun u => p4 (o.mp u)⟩
  intro n t hn ht
  exact (eq 0 1 2 3 n t (by decide) (by decide) (by decide) hn ht).2.2.2.2.2

end Particion592.Modelos.Cube
#print axioms Particion592.Modelos.Cube.patterns
