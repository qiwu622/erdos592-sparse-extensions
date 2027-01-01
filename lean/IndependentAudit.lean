import Std

namespace Audit592

/-- 两个视角的优先级取值可以相交，只有各自内部的比较已知。 -/
theorem conflict {I J A : Type} (le lt : A → A → Prop)
    (trans : ∀ a b c, le a b → lt b c → lt a c)
    (asymm : ∀ a b, lt a b → lt b a → False)
    (x : I → A) (y : J → A) (r : I) (q : J) (U : J → Prop) (V : I → Prop)
    (s : ∃ u, U u ∧ le (x r) (y u)) (t : ∃ v, V v ∧ le (y q) (x v))
    (p : ∀ u, U u → lt (y u) (y q)) (h : ∀ v, V v → lt (x v) (x r)) : False := by
  obtain ⟨u, hu, a⟩ := s
  obtain ⟨v, hv, b⟩ := t
  exact asymm _ _ (trans _ _ _ a (p _ hu)) (trans _ _ _ b (h _ hv))

/-- 若每个物理间隙都受另一侧某个接触点约束，达到最大值的间隙给出见证。 -/
theorem contact {A G I : Type} (le : A → A → Prop)
    (gap : G → A) (bound : I → A) (U : I → Prop) (r : A)
    (attained : ∃ g, gap g = r)
    (cover : ∀ g, ∃ u, U u ∧ le (gap g) (bound u)) :
    ∃ u, U u ∧ le r (bound u) := by
  obtain ⟨g, rfl⟩ := attained
  exact cover g

/-- 覆盖与残余语言，不要求词长有界。 -/
theorem exhaust {W : Type} (rev : W → W) (allowed hit : W → Prop)
    (R : Nat → W → Prop) (n : Nat)
    (start : ∀ w, allowed w → R 0 w)
    (mirror : ∀ w, allowed w → allowed (rev w))
    (flip : ∀ w, hit (rev w) → hit w)
    (step : ∀ i, i < n → ∀ w, R i w → hit w ∨ R (i+1) w)
    (stop : ∀ w, R n w → R n (rev w) → False) :
    ∀ w, allowed w → hit w := by
  have loop (i : Nat) (hi : i ≤ n) (w : W) (hw : allowed w) : hit w ∨ R i w := by
    induction i with
    | zero => exact .inr (start w hw)
    | succ i ih =>
      exact (ih (Nat.le_of_succ_le hi)).elim Or.inl (step i hi w)
  intro w hw
  rcases loop n (Nat.le_refl _) w hw with a | a
  · exact a
  rcases loop n (Nat.le_refl _) _ (mirror _ hw) with b | b
  · exact flip w b
  exact False.elim (stop w a b)

/-- 以保序嵌入编码。只需编码空间中每个满副本含一条边。 -/
def Mono {X Y : Type} (r : X → X → Prop) (s : Y → Y → Prop) (f : X → Y) :=
  ∀ i j, r i j → s (f i) (f j)

theorem pullback {X Y : Type} (r : X → X → Prop) (s : Y → Y → Prop)
    (f : X → Y) (hf : Mono r s f) (blue : Y → Y → Prop)
    (free : ∀ i j k, s i j → s j k → blue i j → blue i k → blue j k → False)
    (dense : ∀ g : X → Y, Mono r s g → ∃ i j, r i j ∧ blue (g i) (g j)) :
    ∃ c : X → X → Prop,
      (∀ i j k, r i j → r j k → c i j → c i k → c j k → False) ∧
      (∀ g : X → X, Mono r r g → ∃ i j, r i j ∧ c (g i) (g j)) := by
  refine ⟨fun i j => blue (f i) (f j), ?_, ?_⟩
  · exact fun _ _ _ a b => free _ _ _ (hf _ _ a) (hf _ _ b)
  · exact fun g hg => dense (fun i => f (g i)) (fun _ _ a => hf _ _ (hg _ _ a))

/-- 只要每步的右因子吸收前一层末尾的 1，迭代公式便精确成立。 -/
theorem iterate_exact {A : Type} (succ mul add pow : A → A)
    (theta : A) (absorb : ∀ a, mul (succ (pow a)) = pow (add a)) (m : Nat) :
    Nat.repeat (fun a => succ (mul a)) m (succ (pow theta)) =
      succ (pow (Nat.repeat add m theta)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [Nat.repeat, ih, absorb]

end Audit592
#print axioms Audit592.conflict
#print axioms Audit592.contact
#print axioms Audit592.exhaust
#print axioms Audit592.pullback
#print axioms Audit592.iterate_exact
