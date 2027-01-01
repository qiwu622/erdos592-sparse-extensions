import Espacios
import Mathlib.Data.Nat.Pairing

/-! 固定稿 RamseyCuatro 的八元推广。见 scripts/emit_eight.py。 -/
noncomputable section
open Filter
namespace Particion592.Modelos.Four

abbrev Pred := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop

def grande (P : Pred) :=
  ∀ᶠ a in semillas, ∀ᶠ b in semillas, ∀ᶠ c in semillas, ∀ᶠ d in semillas, ∀ᶠ e in semillas, ∀ᶠ f in semillas, ∀ᶠ g in semillas, ∀ᶠ h in semillas, P a b c d e f g h

theorem signo (P : Pred) : grande (fun a b c d e f g h => P a b c d e f g h ↔ grande P) := by
  by_cases h : grande P
  · simp only [h,iff_true]
  have w : grande (fun a b c d e f g h => ¬ P a b c d e f g h) := by
    unfold grande at *
    simpa only [Ultrafilter.eventually_not] using h
  simpa only [h,iff_false] using w

theorem conj {P Q : Pred} (h : grande P) (v : grande Q) : grande (fun a b c d e f g h =>
    P a b c d e f g h ∧ Q a b c d e f g h) := by
  unfold grande at *
  filter_upwards [h,v] with a ha va
  filter_upwards [ha,va] with b hb vb
  filter_upwards [hb,vb] with c hc vc
  filter_upwards [hc,vc] with d hd vd
  filter_upwards [hd,vd] with e he ve
  filter_upwards [he,ve] with f hf vf
  filter_upwards [hf,vf] with g hg vg
  exact hg.and vg

def ant {n : ℕ} (i : Fin n) (j : Fin i.val) : Fin n := ⟨j.val,j.isLt.trans i.isLt⟩

def paso (P : Pred) (n : ℕ) (s : Fin n → ℕ) (t : ℕ) :=
  (∀ᶠ b in semillas, ∀ᶠ c in semillas, ∀ᶠ d in semillas, ∀ᶠ e in semillas, ∀ᶠ f in semillas, ∀ᶠ g in semillas, ∀ᶠ h in semillas, P t b c d e f g h) ∧
  ∀ i : Fin n, s i < t ∧ (∀ᶠ c in semillas, ∀ᶠ d in semillas, ∀ᶠ e in semillas, ∀ᶠ f in semillas, ∀ᶠ g in semillas, ∀ᶠ h in semillas, P (s i) t c d e f g h) ∧
  ∀ j : Fin i.val, (∀ᶠ d in semillas, ∀ᶠ e in semillas, ∀ᶠ f in semillas, ∀ᶠ g in semillas, ∀ᶠ h in semillas, P (s (ant i j)) (s i) t d e f g h) ∧
  ∀ k : Fin j.val, (∀ᶠ e in semillas, ∀ᶠ f in semillas, ∀ᶠ g in semillas, ∀ᶠ h in semillas, P (s (ant i (ant j k))) (s (ant i j)) (s i) t e f g h) ∧
  ∀ l : Fin k.val, (∀ᶠ f in semillas, ∀ᶠ g in semillas, ∀ᶠ h in semillas, P (s (ant i (ant j (ant k l)))) (s (ant i (ant j k))) (s (ant i j)) (s i) t f g h) ∧
  ∀ m : Fin l.val, (∀ᶠ g in semillas, ∀ᶠ h in semillas, P (s (ant i (ant j (ant k (ant l m))))) (s (ant i (ant j (ant k l)))) (s (ant i (ant j k))) (s (ant i j)) (s i) t g h) ∧
  ∀ n : Fin m.val, (∀ᶠ h in semillas, P (s (ant i (ant j (ant k (ant l (ant m n)))))) (s (ant i (ant j (ant k (ant l m))))) (s (ant i (ant j (ant k l)))) (s (ant i (ant j k))) (s (ant i j)) (s i) t h) ∧
  ∀ o : Fin n.val, P (s (ant i (ant j (ant k (ant l (ant m (ant n o))))))) (s (ant i (ant j (ant k (ant l (ant m n)))))) (s (ant i (ant j (ant k (ant l m))))) (s (ant i (ant j (ant k l)))) (s (ant i (ant j k))) (s (ant i j)) (s i) t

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
  refine ((((r.2 j).2.2 k).2 l).2 m).1.and ?_
  rw [eventually_all]
  intro n
  refine (((((r.2 j).2.2 k).2 l).2 m).2 n).1.and ?_
  rw [eventually_all]
  intro o
  exact ((((((r.2 j).2.2 k).2 l).2 m).2 n).2 o).1

theorem extraer {P : Pred} (h : grande P) : ∃ s : ℕ → ℕ, StrictMono s ∧
    ∀ a b c d e f g h, a<b → b<c → c<d → d<e → e<f → f<g → g<h → P (s a) (s b) (s c) (s d) (s e) (s f) (s g) (s h) := by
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
  exact ⟨s,fun _ b lt => ((q b).2 ⟨_,lt⟩).1,fun _ _ _ _ _ _ _ z ab bc cd de ef fg gz =>
    (((((((q z).2 ⟨_,gz⟩).2.2 ⟨_,fg⟩).2 ⟨_,ef⟩).2 ⟨_,de⟩).2 ⟨_,cd⟩).2 ⟨_,bc⟩).2 ⟨_,ab⟩⟩

end Particion592.Modelos.Four
#print axioms Particion592.Modelos.Four.extraer
