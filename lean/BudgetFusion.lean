import BoundedForward

/-!
按块的有限预算。每块的预算上界可以不同。只用有限分割性质，
从无穷多个块中按原次序抽出无穷多个大子块，消去所有向前的跨块边。
-/
namespace BudgetFusion
universe u v
variable {X : Type u} {I : Type v}

/-- 允许每个任务有自己的大集合。所有已选点只造成有限多个禁区。 -/
theorem transversal (t : I → Nat) (inj : ∀ i j, t i = t j → i = j)
    (S : I → X → Prop) (D : X → X → Prop)
    (supply : ∀ i (l : List X), ∃ x, S i x ∧ ∀ y ∈ l, ¬ D x y ∧ ¬ D y x) :
    ∃ f : I → X, (∀ i, S i (f i)) ∧ ∀ i j, i ≠ j → ¬ D (f i) (f j) := by
  classical
  let p i l := Classical.choose (supply i l)
  let step (n : Nat) (l : List X) :=
    if h : ∃ i, t i = n then p (Classical.choose h) l :: l else l
  let seen : Nat → List X := Nat.rec [] step
  let f i := p i (seen (t i))
  have add (i) : seen (t i + 1) = f i :: seen (t i) := by
    have h : ∃ j, t j = t i := ⟨i,rfl⟩
    change step (t i) (seen (t i)) = _
    simp only [step,dite_eq_left h,inj _ i (Classical.choose_spec h),f]
  have old (i) (n : Nat) (lt : t i < n) : f i ∈ seen n := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases e : t i = n
      · subst n; rw [add]; exact List.mem_cons_self
      have mem := ih (by omega)
      change f i ∈ step n (seen n)
      unfold step
      split
      · exact List.mem_cons_of_mem _ mem
      exact mem
  have r (i) := Classical.choose_spec (supply i (seen (t i)))
  refine ⟨f,fun i => (r i).1,?_⟩
  intro i j ne
  rcases Nat.lt_trichotomy (t i) (t j) with h|e|h
  · exact ((r j).2 _ (old i _ h)).2
  · exact (ne (inj i j e)).elim
  exact ((r i).2 _ (old j _ h)).1

def LargeSplit (P : (X → Prop) → Prop) (S : X → Prop) :=
  ∀ d (c : X → Nat), (∀ x, S x → c x ≤ d) →
    ∃ T, (∀ x, T x → S x) ∧ P T ∧ ∃ k ≤ d, ∀ x, T x → c x = k

def Inc (s : Nat → Nat) := ∀ i j, i < j → s i < s j

theorem miss_group (S : X → Prop) (P : (X → Prop) → Prop) (E : X → X → Prop)
    (part : LargeSplit P S) (d : Nat)
    (deg : ∀ x, S x → ∃ L : List X, L.length ≤ d ∧ ∀ y, E x y → y ∈ L)
    (g : X → Nat) :
    ∃ T, (∀ x, T x → S x) ∧ P T ∧ ∃ k ≤ d, ∀ x, T x → ∀ y, g y = k → ¬ E x y := by
  classical
  have pick (x : X) : ∃ k ≤ d, S x → ∀ y, g y = k → ¬ E x y := by
    by_cases hx : S x
    · obtain ⟨L,l,h⟩ := deg _ hx
      obtain ⟨k,r,u⟩ := BoundedForward.missing (L.map g) (by rwa [List.length_map])
      exact ⟨k,r,fun _ y e b => u (List.mem_map.mpr ⟨y,h y b,e⟩)⟩
    exact ⟨0,Nat.zero_le _,fun p => (hx p).elim⟩
  let c x := Classical.choose (pick x)
  have v x := Classical.choose_spec (pick x)
  obtain ⟨T,a,b,k,u,e⟩ := part d c (fun x _ => (v x).1)
  exact ⟨T,a,b,k,u,fun x h y t => (v x).2 (a _ h) y (t.trans (e x h).symm)⟩

/-- 只要求块两两不交。E 在块内的边由调用者另行处理。 -/
theorem blocks (S : Nat → X → Prop) (P : Nat → (X → Prop) → Prop) (E : X → X → Prop)
    (apart : ∀ i j x, S i x → S j x → i = j)
    (part : ∀ i, LargeSplit (P i) (S i)) (d : Nat → Nat)
    (deg : ∀ i x, S i x → ∃ L : List X, L.length ≤ d i ∧ ∀ y, E x y → y ∈ L) :
    ∃ s : Nat → Nat, Inc s ∧ ∃ T : Nat → X → Prop,
      (∀ i x, T i x → S (s i) x) ∧ (∀ i, P (s i) (T i)) ∧
      ∀ i j, i < j → ∀ x, T i x → ∀ y, S (s j) y → ¬ E x y := by
  classical
  let A := {s : Nat → Nat // Inc s}
  have advance (a : A) : ∃ T, (∀ x, T x → S (a.val 0) x) ∧ P (a.val 0) T ∧
      ∃ b : A, (∀ j, ∃ k > 0, b.val j = a.val k) ∧
        ∀ x, T x → ∀ j y, S (b.val j) y → ¬ E x y := by
    let m := d (a.val 0) + 1
    let pos (x : X) := if h : ∃ i, S (a.val i) x then Classical.choose h else 0
    have index (i x) (h : S (a.val i) x) : pos x = i := by
      have e : ∃ j, S (a.val j) x := ⟨i,h⟩
      have eq := apart _ _ x (Classical.choose_spec e) h
      rw [show pos x = _ from dite_eq_left e]
      rcases Nat.lt_trichotomy (Classical.choose e) i with l|t|l
      · exact (Nat.ne_of_lt (a.property _ _ l) eq).elim
      · exact t
      exact (Nat.ne_of_lt (a.property _ _ l) eq.symm).elim
    obtain ⟨T,h,p,k,le,avoid⟩ := miss_group _ _ E (part _) _ (deg (a.val 0))
      (fun y => pos y % m)
    let r (n : Nat) := k + m*(n+1)
    have mp : 0 < m := Nat.succ_pos _
    have rp (n) : 0 < r n :=
      Nat.lt_of_lt_of_le (Nat.mul_pos mp (Nat.succ_pos n)) (Nat.le_add_left _ _)
    have mono : Inc (a.val ∘ r) := fun i j l =>
      a.property _ _ (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left
        (Nat.succ_lt_succ l) mp) _)
    refine ⟨T,h,p,⟨_,mono⟩,fun j => ⟨r j,rp j,rfl⟩,?_⟩
    intro x hx j y hy
    apply avoid x hx y
    change pos y % m = k
    rw [index (r j) y hy]
    unfold r
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (show k < m from Nat.lt_succ_of_le le)]
  let T a := Classical.choose (advance a)
  have useT (a) := Classical.choose_spec (advance a)
  let next a := Classical.choose (useT a).2.2
  have rule (a) := Classical.choose_spec (useT a).2.2
  let state : Nat → A := Nat.rec ⟨id,fun _ _ h => h⟩ (fun _ a => next a)
  let s n := (state n).val 0
  have chain (i j : Nat) (l : i < j) (u : Nat) :
      ∃ v, (state j).val u = (next (state i)).val v := by
    induction j generalizing u with
    | zero => omega
    | succ j ih =>
      by_cases g : i = j
      · subst j; exact ⟨u,rfl⟩
      obtain ⟨v,_,eq⟩ := (rule (state j)).1 u
      obtain ⟨w,ew⟩ := ih (by omega) v
      exact ⟨w,eq.trans ew⟩
  have later (i j : Nat) (lt : i < j) : ∃ k, s j = (next (state i)).val k :=
    chain i j lt 0
  refine ⟨s,?_,fun i => T (state i),fun i => (useT _).1,fun i => (useT _).2.1,?_⟩
  · intro i j l
    obtain ⟨k,h⟩ := later i j l
    obtain ⟨u,p,e⟩ := (rule (state i)).1 k
    rw [h,e]
    exact (state i).property _ _ p
  intro i j l x hx y hy
  obtain ⟨k,h⟩ := later i j l
  rw [h] at hy
  exact (rule (state i)).2 _ hx k _ hy

end BudgetFusion
#print axioms BudgetFusion.transversal
#print axioms BudgetFusion.blocks
