import Std

/-! 间隙来源、并列细化以及有序间隙块的最大值比较。 -/
namespace Audit592.Preorder

/-- 每个节点的子树在先序中占据一个半开区间。 -/
structure Spans where
  stop : Nat → Nat
  nested : ∀ {a b}, a < b → b < stop a → stop b ≤ stop a

/-- 在 j 处写入父节点 p 的优先级。c 是刚结束的非末子树根。
    immediate 排除 c 和 p 之间的其他祖先。 -/
structure Boundary (T : Spans) (p j : Nat) : Prop where
  witness : ∃ c, p < c ∧ c ≤ j ∧ T.stop c = j+1 ∧ j+1 < T.stop p ∧
    ∀ q, p < q → q < c → T.stop q ≤ c

def IsSource (T : Spans) (p j : Nat) : Prop := p = j ∨ Boundary T p j

theorem source_le {T : Spans} {p j : Nat} (h : IsSource T p j) : p ≤ j := by
  rcases h with rfl | ⟨c, pc, cj, _⟩ <;> omega

/-- 边界的来源是覆盖下一坐标的最晚起点。 -/
theorem boundary_latest {T : Spans} {p j : Nat} (h : Boundary T p j) :
    j+1 < T.stop p ∧ ∀ q, p < q → q ≤ j → T.stop q ≤ j+1 := by
  obtain ⟨c, _, cj, ec, live, immediate⟩ := h.witness
  refine ⟨live, fun q pq qj => ?_⟩
  rcases Nat.lt_trichotomy q c with qc | rfl | cq
  · exact Nat.le_trans (immediate q pq qc) (by omega)
  · omega
  · exact Nat.le_trans (T.nested cq (by omega)) (by omega)

theorem boundary_unique {T : Spans} {p q j : Nat}
    (a : Boundary T p j) (b : Boundary T q j) : p = q := by
  have ap := boundary_latest a
  have bp := boundary_latest b
  rcases Nat.lt_trichotomy p q with pq | rfl | qp
  · exact False.elim (Nat.not_lt_of_ge (ap.2 q pq (source_le (.inr b))) bp.1)
  · rfl
  · exact False.elim (Nat.not_lt_of_ge (bp.2 p qp (source_le (.inr a))) ap.1)

theorem separated_sources {T : Spans} {p q j k : Nat}
    (hjk : j < k) (hpq : p < q) (a : IsSource T p j) (b : IsSource T q k) : j < q := by
  rcases a with rfl | a
  · exact hpq
  rcases b with rfl | b
  · exact hjk
  apply Nat.lt_of_not_ge
  intro h
  have ap := (boundary_latest a).2 q hpq (by omega)
  have bq := (boundary_latest b).1
  omega

/-- 保留原来的带。只在同带内用坐标细化同优先级的并列。 -/
def rank (N p j : Nat) : Nat := (N-p)*(N+1)+j

theorem preserves_strict {N i j p q : Nat} (hj : j < N) (h : N-q < N-p) :
    rank N q j < rank N p i := by
  have step : (N-q+1)*(N+1) ≤ (N-p)*(N+1) := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at step
  unfold rank
  omega


/-- 比较先看来源，来源相同则优先取右坐标。 -/
theorem rank_iff {N i j p q : Nat} (hi : i < N) (hj : j < N)
    (pi : p ≤ i) (qj : q ≤ j) :
    rank N q j < rank N p i ↔ p < q ∨ (p = q ∧ j < i) := by
  rcases Nat.lt_trichotomy p q with h | rfl | h
  · exact iff_of_true (preserves_strict hj (by omega)) (.inl h)
  · simp [rank]
  · have : rank N p i < rank N q j := preserves_strict hi (by omega)
    omega

structure Word where
  T : Spans
  N : Nat
  src : Nat → Nat
  band : Nat → Nat
  source : ∀ i, i < N → IsSource T (src i) i

variable (w : Word)

def old (i : Nat) := w.N - w.src i
def fine (i : Nat) := rank w.N (w.src i) i

theorem fine_iff {i j : Nat} (hi : i < w.N) (hj : j < w.N) :
    fine w j < fine w i ↔ w.src i < w.src j ∨ (w.src i = w.src j ∧ j < i) :=
  rank_iff hi hj (source_le (w.source i hi)) (source_le (w.source j hj))

theorem fine_ne {i j : Nat} (ij : i < j) (hj : j < w.N) : fine w i ≠ fine w j := by
  have hi : i < w.N := by omega
  have a := fine_iff w hi hj
  have b := fine_iff w hj hi
  omega

theorem earlier {i j k : Nat} (ij : i < j) (jk : j < k) (hk : k < w.N)
    (h : fine w k < fine w j) : fine w k < fine w i := by
  have hj : j < w.N := by omega
  have hi : i < w.N := by omega
  have hsrc := (fine_iff w hj hk).mp h
  have sep := separated_sources jk (show w.src j < w.src k by omega)
    (w.source j hj) (w.source k hk)
  have := source_le (w.source i hi)
  exact (fine_iff w hi hk).mpr (.inl (by omega))

theorem later {i j k : Nat} (ij : i < j) (jk : j < k) (hk : k < w.N)
    (h : fine w i < fine w k) : fine w j < fine w k := by
  have a := fine_ne w jk hk
  have b := earlier w ij jk hk
  omega

/-- 块可有孔，且可以包含较低带的点。 -/
def Inside (s : List Nat) : Prop := ∀ i ∈ s, i < w.N

def Before (s t : List Nat) : Prop := ∀ i ∈ s, ∀ j ∈ t, i < j

def Peak (f : Nat → Nat) (s : List Nat) (i : Nat) : Prop :=
  i ∈ s ∧ ∀ j ∈ s, w.band j ≤ w.band i ∧ (w.band j = w.band i → f j ≤ f i)

theorem has_peak (f : Nat → Nat) {s : List Nat} (ne : s ≠ []) : ∃ i, Peak w f s i := by
  induction s with
  | nil => contradiction
  | cons a s ih =>
    by_cases empty : s = []
    · subst s
      exact ⟨a, by simp [Peak]⟩
    obtain ⟨b, hb, hg⟩ := ih empty
    by_cases le : w.band a ≤ w.band b ∧ (w.band a = w.band b → f a ≤ f b)
    · refine ⟨b, List.mem_cons_of_mem _ hb, fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl | h
      · exact le
      · exact hg j h
    · refine ⟨a, List.mem_cons_self, fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl | h
      · simp
      · have := hg j h
        omega

theorem fine_peak_old {s : List Nat} (inside : Inside w s) {i : Nat}
    (pi : Peak w (fine w) s i) : Peak w (old w) s i := by
  refine ⟨pi.1, fun j hj => ⟨(pi.2 _ hj).1, fun eq => ?_⟩⟩
  have a := (pi.2 j hj).2 eq
  exact Nat.le_of_not_gt fun h => Nat.not_lt_of_ge a (preserves_strict (inside _ pi.1) h)

theorem peak_eq {s : List Nat} {f : Nat → Nat} {i j : Nat}
    (a : Peak w f s i) (b : Peak w f s j) : w.band i = w.band j ∧ f i = f j := by
  have := a.2 _ b.1
  have := b.2 _ a.1
  omega

/-- 重新取极大值保持带，且保留原视角内每个严格比较。 -/
theorem strict_peaks {s t : List Nat} (si : Inside w s) (ti : Inside w t)
    {a b i j : Nat} (pa : Peak w (old w) s a) (pb : Peak w (old w) t b)
    (pi : Peak w (fine w) s i) (pj : Peak w (fine w) t j) (lt : old w b < old w a) :
    w.band i = w.band a ∧ w.band j = w.band b ∧ fine w j < fine w i := by
  obtain ⟨ei, xi⟩ := peak_eq w (fine_peak_old w si pi) pa
  obtain ⟨ej, xj⟩ := peak_eq w (fine_peak_old w ti pj) pb
  refine ⟨ei, ej, preserves_strict (ti j pj.1) ?_⟩
  change old w j < old w i
  omega

/-- 新的极大值见证所在的另一视角块，仍然提供足够的接触支持。 -/
theorem peak_contact {s t : List Nat} {i j : Nat}
    (pi : Peak w (fine w) s i) (pj : Peak w (fine w) t j) (it : i ∈ t) :
    (∃ k, k ∈ s ∧ k ∈ t) ∧
    (w.band i < w.band j ∨ (w.band i = w.band j ∧ fine w i ≤ fine w j)) := by
  refine ⟨⟨i, pi.1, it⟩, ?_⟩
  have := pj.2 i it
  omega

/-- 两条结论只在三块极大值同带时被当作字典序比较使用。 -/
theorem three_peaks {s t u : List Nat} (st : Before s t) (tu : Before t u)
    (inside : Inside w u) {i j k : Nat}
    (pi : Peak w (fine w) s i) (pj : Peak w (fine w) t j) (pk : Peak w (fine w) u k) :
    (fine w k < fine w j → fine w k < fine w i) ∧
    (fine w i < fine w k → fine w j < fine w k) := by
  have ij := st _ pi.1 _ pj.1
  have jk := tu _ pj.1 _ pk.1
  exact ⟨earlier w ij jk (inside k pk.1), later w ij jk (inside k pk.1)⟩

end Audit592.Preorder
#print axioms Audit592.Preorder.boundary_unique
#print axioms Audit592.Preorder.separated_sources
#print axioms Audit592.Preorder.has_peak
#print axioms Audit592.Preorder.strict_peaks
#print axioms Audit592.Preorder.peak_contact
#print axioms Audit592.Preorder.three_peaks
