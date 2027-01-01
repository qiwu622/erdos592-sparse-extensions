import CodeRefinement

/-! 从真实游程表提取各下标的角色、带和细化峰值。 -/
namespace Audit592.Codes

variable {u : Actor → Tree} {L : List (Block Actor)} {v : View}

theorem Measured.roles (h : Measured u L v) : L.map Prod.fst = v.map Prod.fst := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simpa using ih

theorem Measured.length (h : Measured u L v) : L.length = v.length := by
  simpa using congrArg List.length h.roles

theorem Measured.atIndex (h : Measured u L v) (i : Nat) (iv : i < v.length) :
    let b := L[i]'(h.length.symm ▸ iv)
    b.1 = v[i].1 ∧ PeakOn (word (u b.1)) b.2 v[i].2 := by
  induction h generalizing i with
  | nil => simp at iv
  | cons f _ ih =>
    cases i with
    | zero => exact ⟨rfl,f⟩
    | succ j => exact ih j (by simpa using iv)

theorem blocks_ordered {α : Type} {L : List (Block α)}
    (o : (contents L).Pairwise (· < ·)) {i j : Nat} (lt : i < j) (hi : i < L.length)
    (hj : j < L.length) {x y : Nat} (hx : x ∈ L[i].2) (hy : y ∈ L[j].2) : x < y := by
  induction L generalizing i j with
  | nil => simp at hj
  | cons b L ih =>
    obtain ⟨_,tail,cross⟩ := List.pairwise_append.mp (show (b.2 ++ contents L).Pairwise (· < ·) from o)
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        apply cross _ hx _
        have mem : L[j]'(by simpa using hj) ∈ L := List.getElem_mem ..
        exact List.mem_flatten.mpr ⟨_,List.mem_map_of_mem (f := Prod.snd) mem,hy⟩
      | succ i => exact ih tail (by omega) (by simpa using hi) (by simpa using hj) hx hy

theorem looks.roles_eq {t : Template} {e : Edge} {v : View} (h : looks t e v = true) :
    v.map Prod.fst = roles e t.size := by
  simp only [looks,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1

theorem roles_length (e : Edge) (n : Nat) : (roles e n).length = 2*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [roles,List.length_cons,ih]; omega

theorem looks.length_eq {t : Template} {e : Edge} {v : View} (h : looks t e v = true) :
    v.length = 2*t.size+1 := by
  simpa [roles_length] using congrArg List.length (looks.roles_eq h)

theorem get_by_eq {α : Type} {xs ys : List α} (e : xs = ys) {i j : Nat} (f : i = j)
    (hi : i < xs.length) (hj : j < ys.length) : xs[i] = ys[j] := by
  subst ys j
  rfl

theorem looks.parts {t : Template} {e : Edge} {v : View} (h : looks t e v = true) :
    ((v.drop 2).take (v.length-4)).map (fun p => p.2.tier) = t.bands := by
  simp only [looks,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.2

theorem looks.tier_eq {t : Template} {e : Edge} {v : View} (h : looks t e v = true)
    (i : Nat) (l : 2 ≤ i) (r : i + 2 < v.length) :
    (v[i]'(by omega)).2.tier = t.bands[i-2]'(by
      have eq := looks.parts h
      have ln := congrArg List.length eq
      simp only [List.length_map,List.length_take,List.length_drop] at ln
      omega) := by
  have eq := looks.parts h
  have hi : i-2 < (((v.drop 2).take (v.length-4)).map (fun p => p.2.tier)).length := by
    simp only [List.length_map,List.length_take,List.length_drop]
    omega
  have vEq := get_by_eq eq rfl hi (by rwa [← eq])
  simp only [List.getElem_map,List.getElem_take,List.getElem_drop] at vEq
  exact (congrArg (fun p : Actor × Score => p.2.tier) (get_by_eq (xs := v) rfl (by omega : i = 2+(i-2)) (by omega) (by omega))).trans vEq

structure EdgeRead (u : Actor → Tree) (e : Edge) (v : View) where
  blocks : List (Block Actor)
  real : RunList e.keep u blocks
  measured : Measured u blocks v
  point : Nat → Entry
  peak : ∀ i (iv : i < v.length),
    let b := blocks[i]'(measured.length.symm ▸ iv)
    FinePeak (word (u b.1)) b.2 (point i) ∧ (point i).2 = v[i].2

noncomputable def EdgeRead.ofMeasured {e : Edge} (r : RunList e.keep u L) (m : Measured u L v) :
    EdgeRead u e v where
  blocks := L
  real := r
  measured := m
  point i := if h : i < v.length then Classical.choose (m.atIndex i h).2.refine else (0,reserve)
  peak i iv := by
    simp only [dite_eq_left iv]
    exact Classical.choose_spec (m.atIndex i iv).2.refine

theorem Observed.read {lo : Nat} {vs : Views} (o : Observed lo u vs) (e : Edge) :
    Nonempty (EdgeRead u e (vs e)) := by
  obtain ⟨L,r,m⟩ := o.reads e
  exact ⟨EdgeRead.ofMeasured r m⟩

theorem EdgeRead.role {e : Edge} (r : EdgeRead u e v) (i : Nat) (iv : i < v.length) :
    (r.blocks[i]'(r.measured.length.symm ▸ iv)).1 = v[i].1 := (r.measured.atIndex i iv).1

theorem EdgeRead.beats {e : Edge} (r : EdgeRead u e v) (c : Comparison)
    (h : above v c = true) : Beats (r.point c.1) (r.point c.2) := by
  unfold above at h
  by_cases i : c.1 < v.length
  · by_cases j : c.2 < v.length
    · rw [List.getElem?_eq_getElem i,List.getElem?_eq_getElem j] at h
      simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not] at h
      apply Beats.of_raw
      rw [(r.peak c.1 i).2,(r.peak c.2 j).2]
      exact h.2
    · simp [List.getElem?_eq_getElem i,List.getElem?_eq_none (Nat.le_of_not_lt j)] at h
  · simp [List.getElem?_eq_none (Nat.le_of_not_lt i)] at h

theorem EdgeRead.force {e : Edge} {lo : Nat} {vs : Views} (o : Observed lo u vs)
    (r : EdgeRead u e v) (i j k : Nat) (ij : i < j) (jk : j < k) (kv : k < v.length)
    (a : (v[i]'(by omega)).1 = (v[j]'(by omega)).1)
    (b : (v[j]'(by omega)).1 = v[k].1)
    (c : (v[i]'(by omega)).2.tier = (v[j]'(by omega)).2.tier)
    (d : (v[j]'(by omega)).2.tier = v[k].2.tier) :
    (Beats (r.point j) (r.point k) → Beats (r.point i) (r.point k)) ∧
    (Beats (r.point k) (r.point i) → Beats (r.point k) (r.point j)) := by
  have ip := (r.peak i (by omega)).1
  have jp := (r.peak j (by omega)).1
  have kp := (r.peak k kv).1
  have ai := r.role i (by omega)
  have aj := r.role j (by omega)
  have ak := r.role k kv
  apply (o.valid v[k].1).force (o.ordered _)
  · simpa only [ai,a,b] using ip.mem
  · simpa only [aj,b] using jp.mem
  · simpa only [ak] using kp.mem
  · exact blocks_ordered r.real.ordered ij _ _ ip.inside jp.inside
  · exact blocks_ordered r.real.ordered jk _ _ jp.inside kp.inside
  · rwa [(r.peak i _).2,(r.peak j _).2]
  · rwa [(r.peak j _).2,(r.peak k _).2]

end Audit592.Codes
#print axioms Audit592.Codes.Observed.read
#print axioms Audit592.Codes.EdgeRead.beats
#print axioms Audit592.Codes.EdgeRead.force
