import Std

/-!
有限优先级系统。层号越小，优先级越高。没有弱支持要求时令 U x = [x]。
R 是剩余变量，R 外的变量视为已经在更高层安放。允许列表有重复项。
-/
namespace Audit592.Layers
variable {I : Type} [DecidableEq I] (P U : I → List I)

def Valid (R : List I) (r : I → Nat) : Prop :=
  ∀ x ∈ R, (∀ y ∈ P x, y ∈ R → r y < r x) ∧ (∃ y ∈ U x, y ∉ R ∨ r y ≤ r x)

def Safe (R : List I) (S : I → Prop) : Prop :=
  ∀ x, S x → x ∈ R ∧ (∀ y ∈ P x, y ∉ R) ∧ (∃ y ∈ U x, y ∉ R ∨ S y)

def start (R : List I) := R.filter (fun x => (P x).all fun y => !R.contains y)

def prune (R S : List I) :=
  S.filter (fun x => (U x).any fun y => !R.contains y || S.contains y)

def stabilize (R : List I) : Nat → List I → List I
  | 0, S => S
  | n+1, S => stabilize R n (prune U R S)

def layer (R : List I) := stabilize U R R.length (start P R)

theorem mem_start {R : List I} {x : I} :
    x ∈ start P R ↔ x ∈ R ∧ ∀ y ∈ P x, y ∉ R := by
  simp [start, List.all_eq_true]

theorem mem_prune {R S : List I} {x : I} :
    x ∈ prune U R S ↔ x ∈ S ∧ ∃ y ∈ U x, y ∉ R ∨ y ∈ S := by
  simp [prune, List.any_eq_true]

theorem stable_of_fixed {R S : List I} (h : prune U R S = S) (n : Nat) :
    stabilize U R n S = S := by
  induction n with
  | zero => rfl
  | succ n ih => rw [stabilize, h, ih]

theorem stable {R S : List I} {n : Nat} (hn : S.length ≤ n) :
    prune U R (stabilize U R n S) = stabilize U R n S := by
  induction n generalizing S with
  | zero =>
    have : S = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst S
    rfl
  | succ n ih =>
    by_cases h : (prune U R S).length < S.length
    · rw [stabilize]
      exact ih (by omega)
    · have e : prune U R S = S := List.filter_sublist.eq_of_length_le (Nat.le_of_not_lt h)
      rw [stable_of_fixed U e, e]

theorem shrinks (R S : List I) (n : Nat) : stabilize U R n S ⊆ S := by
  induction n generalizing S with
  | zero => exact fun _ h => h
  | succ n ih =>
    intro x h
    exact ((mem_prune U).mp (ih _ h)).1

theorem safe_layer (R : List I) : Safe P U R (fun x => x ∈ layer P U R) := by
  have fixed : prune U R (layer P U R) = layer P U R :=
    stable U (List.length_filter_le _ _)
  intro x hx
  have a := (mem_start P).mp (shrinks U R (start P R) R.length hx)
  have b : x ∈ prune U R (layer P U R) := fixed.symm ▸ hx
  exact ⟨a.1, a.2, ((mem_prune U).mp b).2⟩

theorem greatest {R : List I} {S : I → Prop} (h : Safe P U R S) :
    ∀ x, S x → x ∈ layer P U R := by
  have keep (n : Nat) (T : List I) (incl : ∀ x, S x → x ∈ T) :
      ∀ x, S x → x ∈ stabilize U R n T := by
    induction n generalizing T with
    | zero => exact incl
    | succ n ih =>
      rw [stabilize]
      apply ih
      intro x hx
      obtain ⟨y, hy, a⟩ := (h x hx).2.2
      exact (mem_prune U).mpr ⟨incl _ hx, y, hy, a.imp_right (incl _)⟩
  exact keep _ _ fun x hx => (mem_start P).mpr ⟨(h x hx).1, (h x hx).2.1⟩

theorem minimum_in_layer {R : List I} {r : I → Nat} (h : Valid P U R r)
    {a : I} (ha : a ∈ R) (lo : ∀ y ∈ R, r a ≤ r y) : a ∈ layer P U R := by
  apply greatest P U (S := fun x => x ∈ R ∧ r x = r a) _ a ⟨ha, rfl⟩
  rintro x ⟨hx, eq⟩
  obtain ⟨strict, y, hy, weak⟩ := h x hx
  refine ⟨hx, fun z hz hzr => ?_, y, hy, ?_⟩
  · exact Nat.not_lt.mpr (eq ▸ lo _ hzr) (strict _ hz hzr)
  · by_cases e : y ∈ R
    · exact .inr ⟨e, Nat.le_antisymm (Nat.le_trans (weak.resolve_left (fun ne => ne e)) (Nat.le_of_eq eq)) (lo _ e)⟩
    · exact .inl e

omit [DecidableEq I] in
theorem has_min {R : List I} (hne : R ≠ []) (r : I → Nat) :
    ∃ a ∈ R, ∀ y ∈ R, r a ≤ r y := by
  induction R with
  | nil => contradiction
  | cons a as ih =>
    by_cases he : as = []
    · subst as
      exact ⟨a, by simp⟩
    obtain ⟨b, hb, h⟩ := ih he
    by_cases hab : r a ≤ r b
    · refine ⟨a, by simp, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | ht
      · exact Nat.le_refl _
      · exact Nat.le_trans hab (h _ ht)
    · refine ⟨b, List.mem_cons_of_mem _ hb, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | ht
      · omega
      · exact h _ ht

def rest (R : List I) := R.filter (fun x => !(layer P U R).contains x)

theorem mem_rest {R : List I} {x : I} :
    x ∈ rest P U R ↔ x ∈ R ∧ x ∉ layer P U R := by simp [rest]

theorem progress {R : List I} (hne : R ≠ []) {r : I → Nat} (h : Valid P U R r) :
    (rest P U R).length < R.length := by
  obtain ⟨a, ha, hlo⟩ := has_min hne r
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨a, ha, by simp [minimum_in_layer P U h ha hlo]⟩

def extend (S : List I) (r : I → Nat) (x : I) : Nat := if x ∈ S then 0 else r x + 1

theorem extend_valid {R : List I} {r : I → Nat} (h : Valid P U (rest P U R) r) :
    Valid P U R (extend (layer P U R) r) := by
  intro x hx
  by_cases xl : x ∈ layer P U R
  · obtain ⟨_, hp, y, hy, s⟩ := safe_layer P U R x xl
    refine ⟨fun z hz hzr => False.elim (hp z hz hzr), y, hy, s.imp_right ?_⟩
    intro yl
    simp [extend, yl]
  · obtain ⟨hp, y, hy, s⟩ := h x ((mem_rest P U).mpr ⟨hx, xl⟩)
    constructor
    · intro z hz hzr
      by_cases zl : z ∈ layer P U R
      · simp [extend, xl, zl]
      · simp [extend, xl, zl, hp z hz ((mem_rest P U).mpr ⟨hzr, zl⟩)]
    · refine ⟨y, hy, ?_⟩
      by_cases yr : y ∈ R
      · right
        by_cases yl : y ∈ layer P U R
        · simp [extend, yl]
        · have hle := s.resolve_left (fun n => n ((mem_rest P U).mpr ⟨yr, yl⟩))
          simp [extend, xl, yl, hle]
      · exact .inl yr

theorem rest_pos {R : List I} {r : I → Nat} (h : Valid P U R r)
    {x : I} (hx : x ∈ rest P U R) : 0 < r x := by
  obtain ⟨hr, hl⟩ := (mem_rest P U).mp hx
  exact Nat.pos_of_ne_zero fun e => hl (minimum_in_layer P U h hr (by simp [e]))

theorem reduce_valid {R : List I} {r : I → Nat} (h : Valid P U R r) :
    Valid P U (rest P U R) (fun x => r x - 1) := by
  intro x hx
  obtain ⟨hp, y, hy, s⟩ := h _ ((mem_rest P U).mp hx).1
  constructor
  · intro z hz hr
    have := hp z hz ((mem_rest P U).mp hr).1
    have := rest_pos P U h hr
    change r z - 1 < r x - 1
    omega
  · refine ⟨y, hy, s.imp (fun n hr => n ((mem_rest P U).mp hr).1) ?_⟩
    exact fun hle => Nat.sub_le_sub_right hle 1

/-- 每一轮最多做 R.length 次弱支持修剪，总共最多做输入长度轮。 -/
def solve : Nat → List I → Option (I → Nat)
  | 0, R => if R = [] then some (fun _ => 0) else none
  | n+1, R =>
    if R = [] then some (fun _ => 0)
    else if (rest P U R).length < R.length then
      (solve n (rest P U R)).map (extend (layer P U R))
    else none

theorem sound {n : Nat} {R : List I} {r : I → Nat} (h : solve P U n R = some r) :
    Valid P U R r ∧ ∀ x ∈ R, r x < n := by
  induction n generalizing R r with
  | zero =>
    by_cases he : R = []
    · simp [he, Valid]
    · simp [solve, he] at h
  | succ n ih =>
    by_cases he : R = []
    · simp [he, Valid]
    by_cases hs : (rest P U R).length < R.length
    · rw [solve, ite_eq_right he, ite_eq_left hs] at h
      obtain ⟨s, hsol, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨v, b⟩ := ih hsol
      refine ⟨extend_valid P U v, fun x hx => ?_⟩
      by_cases hl : x ∈ layer P U R
      · simp [extend, hl]
      · simp [extend, hl, b x ((mem_rest P U).mpr ⟨hx, hl⟩)]
    · simp [solve, he, hs] at h

theorem complete_min {n : Nat} {R : List I} {r : I → Nat} (hlen : R.length ≤ n)
    (h : Valid P U R r) :
    ∃ s, solve P U n R = some s ∧ ∀ x ∈ R, s x ≤ r x := by
  induction n generalizing R r with
  | zero =>
    have he := List.eq_nil_of_length_eq_zero (show R.length = 0 by omega)
    subst R
    simp [solve]
  | succ n ih =>
    by_cases he : R = []
    · simp [solve, he]
    have hs := progress P U he h
    obtain ⟨s, hsol, b⟩ := ih (by omega) (reduce_valid P U h)
    refine ⟨extend (layer P U R) s, by simp [solve, he, hs, hsol], fun x hx => ?_⟩
    by_cases hl : x ∈ layer P U R
    · simp [extend, hl]
    have hr := (mem_rest P U).mpr ⟨hx, hl⟩
    have pos := rest_pos P U h hr
    have := b x hr
    simp only [extend, ite_eq_right hl]
    omega

theorem solve_iff (R : List I) :
    (∃ s, solve P U R.length R = some s) ↔ ∃ r, Valid P U R r := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s, (sound P U hs).1⟩
  · rintro ⟨r, hr⟩
    obtain ⟨s, hs, _⟩ := complete_min P U (Nat.le_refl _) hr
    exact ⟨s, hs⟩

theorem least {R : List I} {s : I → Nat} (hs : solve P U R.length R = some s) :
    Valid P U R s ∧ ∀ r, Valid P U R r → ∀ x ∈ R, s x ≤ r x := by
  refine ⟨(sound P U hs).1, fun r hr => ?_⟩
  obtain ⟨t, ht, lo⟩ := complete_min P U (Nat.le_refl _) hr
  have := Option.some.inj (hs.symm.trans ht)
  exact this.symm ▸ lo

end Audit592.Layers
#print axioms Audit592.Layers.safe_layer
#print axioms Audit592.Layers.greatest
#print axioms Audit592.Layers.solve_iff
#print axioms Audit592.Layers.least
