import CodePatterns

/-! 直接在真实坐标上追踪父节点来源。坐标允许任意间隙，不依赖子树的大小。 -/
namespace Audit592.Codes

structure Origins (w : Trace) : Prop where
  le : ∀ p ∈ w, p.2.origin ≤ p.1
  separate : ∀ p ∈ w, ∀ q ∈ w, p.1 < q.1 → p.2.origin < q.2.origin → p.1 < q.2.origin

/-- 森林中只允许两种外部来源，分别为非末孩子和末孩子收到的出口。 -/
structure FromForest (w : Trace) (m exit : Nat) : Prop extends Origins w where
  localize : ∀ p ∈ w, p.2.origin ∈ keys w ∨ p.2.origin = m ∨ p.2.origin = exit

variable {s t : Trace} {m k : Nat}

theorem FromForest.lower (h : FromForest s m m) (lo : ∀ p ∈ s, m ≤ p.1) :
    ∀ p ∈ s, m ≤ p.2.origin := by
  intro p hp
  rcases h.localize p hp with l | eq | eq
  · obtain ⟨q,hq,e⟩ := exists_entry l
    exact e ▸ lo _ hq
  · exact Nat.le_of_eq eq.symm
  · exact Nat.le_of_eq eq.symm

theorem FromForest.append (a : FromForest s m m) (b : FromForest t m k)
    (ord : Ordered (s ++ t)) (lo : ∀ p ∈ s, m ≤ p.1) (exit : k ≤ m) :
    FromForest (s ++ t) m k := by
  have cross := (ordered_append ord).2.2
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro p hp
    exact (List.mem_append.mp hp).elim (a.le p) (b.le p)
  · intro p hp q hq lt inc
    rcases List.mem_append.mp hp with hp | hp <;> rcases List.mem_append.mp hq with hq | hq
    · exact a.separate _ hp _ hq lt inc
    · have := a.lower lo _ hp
      rcases b.localize _ hq with l | e | e
      · obtain ⟨r,hr,eq⟩ := exists_entry l
        exact eq ▸ cross _ hp _ hr
      · omega
      · omega
    · have := cross _ hq _ hp; omega
    · exact b.separate _ hp _ hq lt inc
  · intro p hp
    rw [keys_append]
    rcases List.mem_append.mp hp with hp | hp
    · rcases a.localize _ hp with l | e | e
      · exact .inl (List.mem_append_left _ l)
      · exact .inr (.inl e)
      · exact .inr (.inl e)
    · rcases b.localize _ hp with l | e
      · exact .inl (List.mem_append_right _ l)
      · exact .inr e

theorem FromForest.root (h : FromForest t m k) (low : ∀ p ∈ t, m < p.1) :
    FromForest ((m,⟨1,m⟩)::t) k k := by
  refine ⟨⟨List.forall_mem_cons.mpr ⟨Nat.le_refl _,h.le⟩,?_⟩,?_⟩
  · intro p hp q hq lt inc
    rcases List.mem_cons.mp hp with rfl | hp
    · exact inc
    rcases List.mem_cons.mp hq with rfl | hq
    · exact (Nat.lt_asymm (low _ hp) lt).elim
    · exact h.separate _ hp _ hq lt inc
  · intro p hp
    rw [keys_cons]
    rcases List.mem_cons.mp hp with rfl | hp
    · exact .inl List.mem_cons_self
    · rcases h.localize _ hp with l | e | e
      · exact .inl (List.mem_cons_of_mem _ l)
      · exact .inl (List.mem_cons.mpr (.inl e))
      · exact .inr (.inl e)

theorem Valid.origins {a : Label} {u : Tree} (hu : Valid a u) (e : Score)
    (o : Ordered (paint a u e)) (lo : ∀ p ∈ paint a u e, e.origin ≤ p.1) :
    FromForest (paint a u e) e.origin e.origin := by
  induction hu generalizing e with
  | @node a m cs pos count each ih =>
    cases cs with
    | nil =>
      rw [paint] at lo ⊢
      exact ⟨⟨by simpa using lo, by simp⟩,by simp⟩
    | cons v vs =>
      rw [paint] at o lo ⊢
      have ek : e.origin ≤ m := lo _ List.mem_cons_self
      obtain ⟨low,rest⟩ := ordered_cons o
      apply FromForest.root _ low
      clear lo o count each
      induction vs generalizing v with
      | nil =>
        simp only [paintForest, List.isEmpty_nil, ↓reduceIte, List.append_nil] at rest low ⊢
        have a := ih v (by simp) e rest (fun _ hp => Nat.le_trans ek (Nat.le_of_lt (low _ hp)))
        exact ⟨a.toOrigins,fun p hp => (a.localize p hp).imp_right fun h => .inr (h.elim id id)⟩
      | cons w ws inner =>
        rw [paintForest] at low rest ⊢
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at rest low ⊢
        obtain ⟨o₁,o₂,_⟩ := ordered_append rest
        have l : ∀ p ∈ paint (child a m) v (branch a m), m ≤ p.1 :=
          fun _ hp => Nat.le_of_lt (low _ (List.mem_append_left _ hp))
        have r := inner w (fun t ht => ih t (List.mem_cons_of_mem _ ht))
          (fun _ hp => low _ (List.mem_append_right _ hp)) o₂
        exact FromForest.append (ih _ (by simp) _ o₁ l) r rest l ek

/-- 首坐标改成保留值后，对中间坐标应用来源分离仍无例外。 -/
theorem Origins.three (h : Origins s) (o : Ordered s) {p q r : Entry}
    (hp : p ∈ markFirst s) (hq : q ∈ markFirst s) (hr : r ∈ markFirst s)
    (pq : p.1 < q.1) (qr : q.1 < r.1) (inc : q.2.origin < r.2.origin) :
    p.2.origin < r.2.origin := by
  cases s with
  | nil => contradiction
  | cons x xs =>
    have hx : ∀ y ∈ markFirst (x::xs), x.1 ≤ y.1 := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Nat.le_refl _
      · exact Nat.le_of_lt ((ordered_cons o).1 _ hy)
    have xp := hx _ hp
    have mem : ∀ y ∈ markFirst (x::xs), x.1 < y.1 → y ∈ x::xs := by
      intro y hy lt
      rcases List.mem_cons.mp hy with rfl | hy
      · exact (Nat.lt_irrefl _ lt).elim
      · exact List.mem_cons_of_mem _ hy
    have sep := h.separate _ (mem _ hq (by omega)) _ (mem _ hr (by omega)) qr inc
    rcases List.mem_cons.mp hp with rfl | hp
    · exact Nat.lt_of_le_of_lt (Nat.zero_le _) inc
    · have := h.le p (List.mem_cons_of_mem _ hp); omega

theorem Valid.three {u : Tree} (h : Valid root u) (o : (preorder u).Pairwise (· < ·))
    {p q r : Entry} (hp : p ∈ word u) (hq : q ∈ word u) (hr : r ∈ word u)
    (pq : p.1 < q.1) (qr : q.1 < r.1) (inc : q.2.origin < r.2.origin) :
    p.2.origin < r.2.origin := by
  have ord : Ordered (paint root u reserve) := by simpa only [Ordered,keys_paint] using o
  exact (h.origins reserve ord (fun _ _ => Nat.zero_le _)).three ord hp hq hr pq qr inc

end Audit592.Codes
#print axioms Audit592.Codes.Valid.origins
#print axioms Audit592.Codes.Valid.three
