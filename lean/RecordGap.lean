import Std

/-!
可数良序中延迟下一次上界更新。只用 Std。
若集合包含一个 ω×ω 字典序网格，任给 n，可先选 k>n，然后对任意 b
在集合中选点，其严格上界更新序列包含 k，下一次更新晚于 b。
-/
namespace RecordGap
universe u
variable {X : Type u}

/-- 只列明证明需要的严格良序性质，避免依赖序数库。 -/
structure OrderData (r : X → X → Prop) : Prop where
  wf : WellFounded r
  asymm : ∀ {x y}, r x y → ¬ r y x
  trans : ∀ {x y z}, r x y → r y z → r x z
  total : ∀ x y, r x y ∨ x = y ∨ r y x

def Grid (r : X → X → Prop) (S : X → Prop) :=
  ∃ v : Nat → Nat → X, (∀ i j, S (v i j)) ∧
    (∀ i j l, j < l → r (v i j) (v i l)) ∧
    ∀ i k, i < k → ∀ j l, r (v i j) (v k l)

def Update (r : X → X → Prop) (e : Nat → X) (x : X) (k : Nat) :=
  (¬ r (e k) x) ∧ ∀ j, j < k → (¬ r (e j) x) → r (e k) (e j)

def Supply (r : X → X → Prop) (e : Nat → X) (code : X → Nat) (S : X → Prop) :=
  ∀ n : Nat, ∃ k > n, ∀ b : Nat, ∃ x, S x ∧ b < code x ∧ Update r e x k ∧
    ∀ j, k < j → j ≤ b → ¬ Update r e x j

variable {r : X → X → Prop} {S : X → Prop} {e : Nat → X} {code : X → Nat}

theorem least {P : X → Prop} (wf : WellFounded r) (h : ∃ x, P x) :
    ∃ t, P t ∧ ∀ y, r y t → ¬ P y := by
  obtain ⟨x,hx⟩ := h
  induction x using wf.induction with
  | h x ih =>
    by_cases p : ∃ y, r y x ∧ P y
    · obtain ⟨y,lt,hy⟩ := p
      exact ih y lt hy
    exact ⟨x,hx,fun y lt py => p ⟨y,lt,py⟩⟩

/-- 略去有限个给定的切点。只选行，不改动行内的序列。 -/
theorem select_row (o : OrderData r) (a : Nat → X)
    (inc : ∀ i j, i < j → r (a i) (a j)) (e : Nat → X) (n : Nat) :
    ∃ i, ∀ j < n, r (e j) (a i) ∨ r (a (i+1)) (e j) := by
  have aux (m : Nat) : ∃ l, ∀ i ≥ l, ∀ j < m, r (e j) (a i) ∨ r (a (i+1)) (e j) := by
    induction m with
    | zero => exact ⟨0,fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ m ih =>
      obtain ⟨l,hl⟩ := ih
      by_cases t : ∃ i, r (e m) (a i)
      · obtain ⟨q,hq⟩ := t
        refine ⟨l+q+1,?_⟩
        intro i hi j hj
        by_cases h : j = m
        · subst j
          exact .inl (o.trans hq (inc q i (by omega)))
        exact hl i (by omega) j (by omega)
      refine ⟨l,?_⟩
      intro i hi j hj
      by_cases h : j = m
      · subst j
        rcases o.total (a (i+1)) (e m) with lt|eq|lt
        · exact .inr lt
        · exact (t ⟨i+2,eq ▸ inc (i+1) (i+2) (by omega)⟩).elim
        exact (t ⟨_,lt⟩).elim
      exact hl i hi j (by omega)
  obtain ⟨l,hl⟩ := aux n
  exact ⟨l,hl l (Nat.le_refl _)⟩

theorem supply (o : OrderData r) (rows : Grid r S)
    (hit : ∀ x, S x → ∀ y, ¬ r x y → ∃ j, e j = y)
    (right : ∀ x, S x → e (code x) = x) : Supply r e code S := by
  classical
  obtain ⟨v,mem,line,sep⟩ := rows
  intro n
  obtain ⟨i,avoid⟩ := select_row o (fun i => v i 0) (fun i k h => sep i k h 0 0) e (n+1)
  let U := fun t => ∀ j, ¬ r t (v i j)
  have upper : U (v (i+1) 0) := fun j => o.asymm (sep i (i+1) (by omega) j 0)
  obtain ⟨t,bound,minimal⟩ := least (P:=U) o.wf ⟨_,upper⟩
  have top : ¬ r (v (i+1) 0) t := fun lt => minimal _ lt upper
  obtain ⟨k,eq,first⟩ := least (P:=fun j => e j = t) Nat.lt_wfRel.wf
    (hit _ (mem (i+1) 0) _ top)
  have late : n < k := by
    by_cases a : n < k
    · exact a
    rcases avoid k (by omega) with lt|lt
    · exact (bound 0 (eq ▸ lt)).elim
    exact (top (eq ▸ lt)).elim
  refine ⟨k,late,?_⟩
  intro b
  have above (m : Nat) : ∃ q, ∀ j < m, r (e j) t → r (e j) (v i q) := by
    induction m with
    | zero => exact ⟨0,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ m ih =>
      obtain ⟨q,hq⟩ := ih
      by_cases lt : r (e m) t
      · have existsHigher : ∃ w, r (e m) (v i w) := by
          apply Classical.byContradiction
          intro no
          exact minimal _ lt (fun j l => no ⟨j,l⟩)
        obtain ⟨w,hw⟩ := existsHigher
        refine ⟨q+w+1,?_⟩
        intro j hj hjt
        by_cases h : j = m
        · subst j; exact o.trans hw (line i w _ (by omega))
        exact o.trans (hq j (by omega) hjt) (line i q _ (by omega))
      exact ⟨q,fun j hj hjt => hq j (by
        have ne : j ≠ m := fun eq => lt (eq ▸ hjt)
        omega) hjt⟩
  obtain ⟨q,hq⟩ := above (b+k+1)
  let x := v i q
  have xt : r x t := by
    rcases o.total x t with lt|h|lt
    · exact lt
    · exact (bound (q+1) (h ▸ (show r x (v i (q+1)) from line i q _ (by omega)))).elim
    exact (bound q lt).elim
  have mx : S x := mem i q
  have cap : b < code x := by
    by_cases p : code x < b+k+1
    · have ex := right x mx
      have bad := hq _ p (ex.symm ▸ xt)
      rw [ex] at bad
      exact (o.asymm bad bad).elim
    omega
  have uk : Update r e x k := by
    refine ⟨eq.symm ▸ o.asymm xt,?_⟩
    intro j jk no
    rw [eq]
    rcases o.total t (e j) with lt|h|lt
    · exact lt
    · exact (first j jk h.symm).elim
    exact (no (hq j (by omega) lt)).elim
  refine ⟨x,mx,cap,uk,?_⟩
  intro j jk jb uj
  have lt := uj.2 k jk uk.1
  rw [eq] at lt
  exact uj.1 (hq j (by omega) lt)
end RecordGap
#print axioms RecordGap.supply
