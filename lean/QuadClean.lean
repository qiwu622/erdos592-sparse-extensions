import QuadEight

/-! 四元路径的二十个型，末位取自左端。 -/
noncomputable section
open Filter
namespace Particion592.Modelos.Four
variable {V : Type*} {G : V → V → Prop}

abbrev Map4 (V : Type*) := ℕ → ℕ → ℕ → ℕ → V

def Safe (v : Map4 V) (G : V → V → Prop) (n t : ℕ) :=
  ∀ a b c d e f g : Fin (n+1), ¬ G (v a b c d) (v e f g t)

def Cap (v : Map4 V) (G : V → V → Prop) :=
  ∀ a b c d e f g, ∀ᶠ t in semillas, ¬ G (v a b c d) (v e f g t)

theorem safe_large {v : Map4 V} (cap : Cap v G) :
    grande (fun _ _ _ _ _ _ n t => Safe v G n t) := by
  unfold grande
  filter_upwards with a
  filter_upwards with b
  filter_upwards with c
  filter_upwards with d
  filter_upwards with e
  filter_upwards with f
  filter_upwards with n
  unfold Safe
  simp only [eventually_all]
  exact fun _ _ _ _ _ _ _ => cap _ _ _ _ _ _ _

def Txxxyyyyx (v : Map4 V) (G : V → V → Prop) : Pred := fun a b c d e f g h => G (v a b c h) (v d e f g)
def Txxyyxyyx (v : Map4 V) (G : V → V → Prop) : Pred := fun a b c d e f g h => G (v a b e h) (v c d f g)
def Txxyyyxyx (v : Map4 V) (G : V → V → Prop) : Pred := fun a b c d e f g h => G (v a b f h) (v c d e g)
def Txxyyyyxx (v : Map4 V) (G : V → V → Prop) : Pred := fun a b c d e f g h => G (v a b g h) (v c d e f)
def Txyxxyyyx (v : Map4 V) (G : V → V → Prop) : Pred := fun a b c d e f g h => G (v a c d h) (v b e f g)
def Txyxyxyyx (v : Map4 V) (G : V → V → Prop) : Pred := fun a b c d e f g h => G (v a c e h) (v b d f g)
def Txyxyyxyx (v : Map4 V) (G : V → V → Prop) : Pred := fun a b c d e f g h => G (v a c f h) (v b d e g)
def Txyxyyyxx (v : Map4 V) (G : V → V → Prop) : Pred := fun a b c d e f g h => G (v a c g h) (v b d e f)
def Txyyxxyyx (v : Map4 V) (G : V → V → Prop) : Pred := fun a b c d e f g h => G (v a d e h) (v b c f g)
def Txyyxyxyx (v : Map4 V) (G : V → V → Prop) : Pred := fun a b c d e f g h => G (v a d f h) (v b c e g)
def Txyyxyyxx (v : Map4 V) (G : V → V → Prop) : Pred := fun a b c d e f g h => G (v a d g h) (v b c e f)
def Txyyyxxyx (v : Map4 V) (G : V → V → Prop) : Pred := fun a b c d e f g h => G (v a e f h) (v b c d g)
def Txyyyyxxx (v : Map4 V) (G : V → V → Prop) : Pred := fun a b c d e f g h => G (v a f g h) (v b c d e)
def Txxyyyx (v : Map4 V) (G : V → V → Prop) : Pred := fun a b c d e f g _ => G (v a b c g) (v a d e f)
def Txyxyyx (v : Map4 V) (G : V → V → Prop) : Pred := fun a b c d e f g _ => G (v a b d g) (v a c e f)
def Txyyxyx (v : Map4 V) (G : V → V → Prop) : Pred := fun a b c d e f g _ => G (v a b e g) (v a c d f)
def Txyyyxx (v : Map4 V) (G : V → V → Prop) : Pred := fun a b c d e f g _ => G (v a b f g) (v a c d e)
def Txyyx (v : Map4 V) (G : V → V → Prop) : Pred := fun a b c d e f _ _ => G (v a b c f) (v a b d e)
def Txxyxyyyx (v : Map4 V) (G : V → V → Prop) : Pred := fun a b c d e f g h => G (v a b d h) (v c e f g)
def Txyyyxyxx (v : Map4 V) (G : V → V → Prop) : Pred := fun a b c d e f g h => G (v a e g h) (v b c d f)

def Tri (G : V → V → Prop) := ∀ x y z, G x y → G x z → G y z → False

theorem no_xxxyyyyx (v : Map4 V) (tri : Tri G) : ¬ grande (Txxxyyyyx v G) := by
  intro h
  obtain ⟨s,_,w⟩ := extraer h
  exact tri _ _ _
    (w 0 1 2 3 4 5 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (w 0 1 2 6 7 8 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (w 3 4 5 6 7 8 9 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

theorem no_xxyyxyyx (v : Map4 V) (tri : Tri G) : ¬ grande (Txxyyxyyx v G) := by
  intro h
  obtain ⟨s,_,w⟩ := extraer h
  exact tri _ _ _
    (w 0 1 2 3 6 7 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (w 0 1 4 5 6 8 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (w 2 3 4 5 7 8 9 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

theorem no_xxyyyxyx (v : Map4 V) (tri : Tri G) : ¬ grande (Txxyyyxyx v G) := by
  intro h
  obtain ⟨s,_,w⟩ := extraer h
  exact tri _ _ _
    (w 0 1 2 3 7 8 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (w 0 1 4 5 6 8 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (w 2 3 4 5 6 7 9 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

theorem no_xxyyyyxx (v : Map4 V) (tri : Tri G) : ¬ grande (Txxyyyyxx v G) := by
  intro h
  obtain ⟨s,_,w⟩ := extraer h
  exact tri _ _ _
    (w 0 1 2 3 8 9 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (w 0 1 4 5 6 7 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (w 2 3 4 5 6 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

theorem no_xyxxyyyx (v : Map4 V) (tri : Tri G) : ¬ grande (Txyxxyyyx v G) := by
  intro h
  obtain ⟨s,_,w⟩ := extraer h
  exact tri _ _ _
    (w 0 1 3 4 5 6 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (w 0 2 3 4 7 8 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (w 1 2 5 6 7 8 9 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

theorem no_xyxyxyyx (v : Map4 V) (tri : Tri G) : ¬ grande (Txyxyxyyx v G) := by
  intro h
  obtain ⟨s,_,w⟩ := extraer h
  exact tri _ _ _
    (w 0 1 3 4 6 7 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (w 0 2 3 5 6 8 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (w 1 2 4 5 7 8 9 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

theorem no_xyxyyxyx (v : Map4 V) (tri : Tri G) : ¬ grande (Txyxyyxyx v G) := by
  intro h
  obtain ⟨s,_,w⟩ := extraer h
  exact tri _ _ _
    (w 0 1 3 4 7 8 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (w 0 2 3 5 6 8 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (w 1 2 4 5 6 7 9 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

theorem no_xyxyyyxx (v : Map4 V) (tri : Tri G) : ¬ grande (Txyxyyyxx v G) := by
  intro h
  obtain ⟨s,_,w⟩ := extraer h
  exact tri _ _ _
    (w 0 1 3 4 8 9 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (w 0 2 3 5 6 7 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (w 1 2 4 5 6 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

theorem no_xyyxxyyx (v : Map4 V) (tri : Tri G) : ¬ grande (Txyyxxyyx v G) := by
  intro h
  obtain ⟨s,_,w⟩ := extraer h
  exact tri _ _ _
    (w 0 1 4 5 6 7 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (w 0 2 3 5 6 8 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (w 1 2 3 4 7 8 9 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

theorem no_xyyxyxyx (v : Map4 V) (tri : Tri G) : ¬ grande (Txyyxyxyx v G) := by
  intro h
  obtain ⟨s,_,w⟩ := extraer h
  exact tri _ _ _
    (w 0 1 4 5 7 8 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (w 0 2 3 5 6 8 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (w 1 2 3 4 6 7 9 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

theorem no_xyyxyyxx (v : Map4 V) (tri : Tri G) : ¬ grande (Txyyxyyxx v G) := by
  intro h
  obtain ⟨s,_,w⟩ := extraer h
  exact tri _ _ _
    (w 0 1 4 5 8 9 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (w 0 2 3 5 6 7 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (w 1 2 3 4 6 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

theorem no_xyyyxxyx (v : Map4 V) (tri : Tri G) : ¬ grande (Txyyyxxyx v G) := by
  intro h
  obtain ⟨s,_,w⟩ := extraer h
  exact tri _ _ _
    (w 0 1 5 6 7 8 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (w 0 2 3 4 7 8 9 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (w 1 2 3 4 5 6 9 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

theorem no_xyyyyxxx (v : Map4 V) (tri : Tri G) : ¬ grande (Txyyyyxxx v G) := by
  intro h
  obtain ⟨s,_,w⟩ := extraer h
  exact tri _ _ _
    (w 0 1 6 7 8 9 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (w 0 2 3 4 5 9 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (w 1 2 3 4 5 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

theorem no_xxyyyx (v : Map4 V) (tri : Tri G) : ¬ grande (Txxyyyx v G) := by
  intro h
  obtain ⟨s,_,w⟩ := extraer h
  exact tri _ _ _
    (w 0 1 2 3 4 8 9 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (w 0 1 2 5 6 7 9 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (w 0 3 4 5 6 7 8 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

theorem no_xyxyyx (v : Map4 V) (tri : Tri G) : ¬ grande (Txyxyyx v G) := by
  intro h
  obtain ⟨s,_,w⟩ := extraer h
  exact tri _ _ _
    (w 0 1 2 4 5 8 9 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (w 0 1 3 4 6 7 9 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (w 0 2 3 5 6 7 8 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

theorem no_xyyxyx (v : Map4 V) (tri : Tri G) : ¬ grande (Txyyxyx v G) := by
  intro h
  obtain ⟨s,_,w⟩ := extraer h
  exact tri _ _ _
    (w 0 1 2 5 6 8 9 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (w 0 1 3 4 6 7 9 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (w 0 2 3 4 5 7 8 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

theorem no_xyyyxx (v : Map4 V) (tri : Tri G) : ¬ grande (Txyyyxx v G) := by
  intro h
  obtain ⟨s,_,w⟩ := extraer h
  exact tri _ _ _
    (w 0 1 2 6 7 8 9 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (w 0 1 3 4 5 8 9 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (w 0 2 3 4 5 6 7 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

theorem no_xyyx (v : Map4 V) (tri : Tri G) : ¬ grande (Txyyx v G) := by
  intro h
  obtain ⟨s,_,w⟩ := extraer h
  exact tri _ _ _
    (w 0 1 2 3 6 7 12 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (w 0 1 2 4 5 7 12 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (w 0 1 3 4 5 6 12 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

theorem incompatible (v : Map4 V) (tri : Tri G) (h : grande (Txxyxyyyx v G))
    (k : grande (Txyyyxyxx v G)) : False := by
  obtain ⟨s,_,w⟩ := extraer (conj h k)
  exact tri _ _ _
    ((w 0 1 2 4 7 9 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1)
    ((w 0 1 3 4 5 6 8 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1)
    ((w 2 3 5 6 7 8 9 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2)

theorem negative {P : Pred} (k : ¬ grande P) : grande (fun a b c d e f g h => ¬ P a b c d e f g h) := by
  unfold grande at *
  simpa only [Ultrafilter.eventually_not] using k

def Clean (v : Map4 V) (G : V → V → Prop) (s : ℕ → ℕ) :=
  ∀ a b c d e f g h : ℕ, a<b → b<c → c<d → d<e → e<f → f<g → g<h →
    ¬ G (v (s a) (s b) (s c) (s h)) (v (s d) (s e) (s f) (s g)) ∧
    ¬ G (v (s a) (s b) (s e) (s h)) (v (s c) (s d) (s f) (s g)) ∧
    ¬ G (v (s a) (s b) (s f) (s h)) (v (s c) (s d) (s e) (s g)) ∧
    ¬ G (v (s a) (s b) (s g) (s h)) (v (s c) (s d) (s e) (s f)) ∧
    ¬ G (v (s a) (s c) (s d) (s h)) (v (s b) (s e) (s f) (s g)) ∧
    ¬ G (v (s a) (s c) (s e) (s h)) (v (s b) (s d) (s f) (s g)) ∧
    ¬ G (v (s a) (s c) (s f) (s h)) (v (s b) (s d) (s e) (s g)) ∧
    ¬ G (v (s a) (s c) (s g) (s h)) (v (s b) (s d) (s e) (s f)) ∧
    ¬ G (v (s a) (s d) (s e) (s h)) (v (s b) (s c) (s f) (s g)) ∧
    ¬ G (v (s a) (s d) (s f) (s h)) (v (s b) (s c) (s e) (s g)) ∧
    ¬ G (v (s a) (s d) (s g) (s h)) (v (s b) (s c) (s e) (s f)) ∧
    ¬ G (v (s a) (s e) (s f) (s h)) (v (s b) (s c) (s d) (s g)) ∧
    ¬ G (v (s a) (s f) (s g) (s h)) (v (s b) (s c) (s d) (s e)) ∧
    ¬ G (v (s a) (s b) (s c) (s g)) (v (s a) (s d) (s e) (s f)) ∧
    ¬ G (v (s a) (s b) (s d) (s g)) (v (s a) (s c) (s e) (s f)) ∧
    ¬ G (v (s a) (s b) (s e) (s g)) (v (s a) (s c) (s d) (s f)) ∧
    ¬ G (v (s a) (s b) (s f) (s g)) (v (s a) (s c) (s d) (s e)) ∧
    ¬ G (v (s a) (s b) (s c) (s f)) (v (s a) (s b) (s d) (s e)) ∧
    ¬ G (v (s a) (s b) (s d) (s h)) (v (s c) (s e) (s f) (s g)) ∧
    ¬ G (v (s a) (s e) (s g) (s h)) (v (s b) (s c) (s d) (s f))

set_option maxHeartbeats 1200000 in
theorem clear (v : Map4 V) (tri : Tri G) (cap : Cap v G)
    (h : ¬ grande (Txxyxyyyx v G)) (k : ¬ grande (Txyyyxyxx v G)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ Clean v G s ∧ ∀ n t, 6 ≤ n → n < t → Safe v G (s n) (s t) := by
  obtain ⟨s,u,w⟩ := extraer (conj (safe_large cap)
    (conj (negative (no_xxxyyyyx v tri))
    (conj (negative (no_xxyyxyyx v tri))
    (conj (negative (no_xxyyyxyx v tri))
    (conj (negative (no_xxyyyyxx v tri))
    (conj (negative (no_xyxxyyyx v tri))
    (conj (negative (no_xyxyxyyx v tri))
    (conj (negative (no_xyxyyxyx v tri))
    (conj (negative (no_xyxyyyxx v tri))
    (conj (negative (no_xyyxxyyx v tri))
    (conj (negative (no_xyyxyxyx v tri))
    (conj (negative (no_xyyxyyxx v tri))
    (conj (negative (no_xyyyxxyx v tri))
    (conj (negative (no_xyyyyxxx v tri))
    (conj (negative (no_xxyyyx v tri))
    (conj (negative (no_xyxyyx v tri))
    (conj (negative (no_xyyxyx v tri))
    (conj (negative (no_xyyyxx v tri))
    (conj (negative (no_xyyx v tri))
    (conj (negative h) (negative k)))))))))))))))))))))
  refine ⟨s,u,fun _ _ _ _ _ _ _ _ a b c d e f g => (w _ _ _ _ _ _ _ _ a b c d e f g).2,?_⟩
  intro n t hn nt
  exact (w 0 1 2 3 4 5 n t (by decide) (by decide) (by decide) (by decide) (by decide) hn nt).1

end Particion592.Modelos.Four
#print axioms Particion592.Modelos.Four.clear
#print axioms Particion592.Modelos.Four.incompatible
