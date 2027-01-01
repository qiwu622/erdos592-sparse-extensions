import CodeRanking

/-! 从相邻切点的半开区间到任意非空动作块。两个端点只在完整词上保留。 -/
namespace Audit592.Codes

def markFirst : Trace → Trace
  | [] => []
  | p::ps => (p.1,reserve)::ps

def word (u : Tree) := markFirst (paint root u reserve)

@[simp] theorem keys_markFirst (w : Trace) : keys (markFirst w) = keys w := by
  cases w <;> rfl

@[simp] theorem keys_word (u : Tree) : keys (word u) = preorder u := by simp [word]

structure PeakOn (w : Trace) (xs : List Nat) (c : Score) : Prop where
  attains : ∃ p ∈ w, p.1 ∈ xs ∧ p.2 = c
  upper : ∀ p ∈ w, p.1 ∈ xs → p.2.Below c

inductive BlockPeaks (w : Trace) : List (List Nat) → List Score → Prop where
  | nil : BlockPeaks w [] []
  | cons {x xs c cs} (first : PeakOn w x c) (rest : BlockPeaks w xs cs) :
      BlockPeaks w (x::xs) (c::cs)

variable {w : Trace} {xs ys pre post : List Nat} {c d : Score}

theorem PeakOn.unique (a : PeakOn w xs c) (b : PeakOn w xs d) : c = d := by
  obtain ⟨p,hp,l,rfl⟩ := a.attains
  obtain ⟨q,hq,r,rfl⟩ := b.attains
  exact Score.antisymm (b.upper _ hp l) (a.upper _ hq r)

theorem PeakOn.concat (a : PeakOn w xs c) (b : PeakOn w ys d) :
    PeakOn w (xs ++ ys) (c.join d) := by
  obtain ⟨p,hp,l,rfl⟩ := a.attains
  obtain ⟨q,hq,r,rfl⟩ := b.attains
  constructor
  · unfold Score.join
    split
    · exact ⟨q,hq,List.mem_append_right _ r,rfl⟩
    · exact ⟨p,hp,List.mem_append_left _ l,rfl⟩
  · intro k hk m
    rcases List.mem_append.mp m with h | h
    · exact Score.trans (a.upper _ hk h) (Score.le_join _ _).1
    · exact Score.trans (b.upper _ hk h) (Score.le_join _ _).2

theorem PeakOn.mark (a : PeakOn w xs c) (h : (keys w).headD 0 ∉ xs) :
    PeakOn (markFirst w) xs c := by
  obtain ⟨p,hp,l,rfl⟩ := a.attains
  cases w with
  | nil => contradiction
  | cons z w =>
    change z.1 ∉ xs at h
    have hm : p ∈ w := (List.mem_cons.mp hp).resolve_left (by rintro rfl; contradiction)
    refine ⟨⟨p,List.mem_cons_of_mem _ hm,l,rfl⟩,?_⟩
    intro k hk m
    rcases List.mem_cons.mp hk with rfl | hk
    · exact (h m).elim
    · exact a.upper _ (List.mem_cons_of_mem _ hk) m

theorem head_mem (ne : xs ≠ []) : xs.headD 0 ∈ xs := by
  cases xs with
  | nil => contradiction
  | cons => exact List.mem_cons_self

theorem head_le (ord : xs.Pairwise (· < ·)) {x : Nat} (hm : x ∈ xs) : xs.headD 0 ≤ x := by
  cases xs with
  | nil => contradiction
  | cons y ys =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact Nat.le_refl _
    · exact Nat.le_of_lt ((List.pairwise_cons.mp ord).1 _ hm)

theorem head_append (ne : xs ≠ []) (ys : List Nat) : (xs ++ ys).headD 0 = xs.headD 0 := by
  cases xs <;> simp_all

/-- 严格递增的坐标表中，相邻非空块的首坐标精确截出前一块。 -/
theorem in_block (ord : (pre ++ (xs ++ (ys ++ post))).Pairwise (· < ·))
    (nx : xs ≠ []) (ny : ys ≠ []) {x : Nat} (h : x ∈ pre ++ (xs ++ (ys ++ post))) :
    x ∈ xs ↔ xs.headD 0 ≤ x ∧ x < ys.headD 0 := by
  obtain ⟨_,t,earlier⟩ := List.pairwise_append.mp ord
  obtain ⟨ox,oy,later⟩ := List.pairwise_append.mp t
  constructor
  · intro hx
    exact ⟨head_le ox hx,later _ hx _ (List.mem_append_left _ (head_mem ny))⟩
  · intro e
    rcases List.mem_append.mp h with h | h
    · have := earlier _ h _ (List.mem_append_left _ (head_mem nx)); omega
    rcases List.mem_append.mp h with h | h
    · exact h
    have := head_le oy h
    rw [head_append ny] at this
    omega

theorem PeakBetween.block (a : PeakBetween w (xs.headD 0) (ys.headD 0) c)
    (o : Ordered w) (eq : keys w = pre ++ (xs ++ (ys ++ post)))
    (nx : xs ≠ []) (ny : ys ≠ []) : PeakOn w xs c := by
  have point : ∀ p ∈ w, p.1 ∈ xs ↔ xs.headD 0 ≤ p.1 ∧ p.1 < ys.headD 0 := by
    intro p hp
    exact in_block (eq ▸ o : (pre ++ (xs ++ (ys ++ post))).Pairwise (· < ·)) nx ny
      (eq ▸ mem_keys hp)
  obtain ⟨p,hp,l,r,rfl⟩ := a.attains
  exact ⟨⟨p,hp,(point _ hp).mpr ⟨l,r⟩,rfl⟩,fun k hk h =>
    (point _ hk).mp h |>.elim (a.upper _ hk)⟩

theorem Bounded.last_block (bound : Bounded w reserve reserve) (o : Ordered w)
    (eq : keys w = pre ++ xs) (nx : xs ≠ []) : PeakOn w xs reserve := by
  obtain ⟨z,hz,ze,high⟩ := bound.last
  refine ⟨⟨z,hz,?_,ze⟩,fun p hp _ => bound.all o (Score.refl _) p hp⟩
  have h := mem_keys hz
  rw [eq] at h
  rcases List.mem_append.mp h with h | h
  · have mem : xs.headD 0 ∈ keys w := by rw [eq]; exact List.mem_append_right _ (head_mem nx)
    obtain ⟨p,hp,he⟩ := exists_entry mem
    rw [Ordered,eq] at o
    have := (List.pairwise_append.mp o).2.2 _ h _ (head_mem nx)
    have := high p hp
    omega
  · exact h

theorem Bounded.first_block (bound : Bounded w reserve reserve) (o : Ordered w)
    (eq : keys w = xs ++ post) (nx : xs ≠ []) : PeakOn (markFirst w) xs reserve := by
  cases w with
  | nil => have := bound.last; simp at this
  | cons z w =>
    have hz : z.1 ∈ xs := by
      have h := congrArg (fun zs : List Nat => zs.headD 0) eq
      rw [head_append nx] at h
      exact (show z.1 = xs.headD 0 from h).symm ▸ head_mem nx
    refine ⟨⟨(z.1,reserve),List.mem_cons_self,hz,rfl⟩,?_⟩
    intro p hp _
    rcases List.mem_cons.mp hp with rfl | h
    · exact Score.refl _
    · exact bound.all o (Score.refl _) _ (List.mem_cons_of_mem _ h)

theorem after_first (o : Ordered w) (eq : keys w = pre ++ (xs ++ post)) (ne : pre ≠ []) :
    (keys w).headD 0 ∉ xs := by
  rw [Ordered,eq] at o
  rw [eq,head_append ne]
  intro h
  exact Nat.lt_irrefl _ ((List.pairwise_append.mp o).2.2 _ (head_mem ne) _ (List.mem_append_left _ h))

variable {bs : List (List Nat)} {cs : List Score}

theorem Separations.tail_blocks (sep : Separations w (bs.map (·.headD 0)) cs)
    (bound : Bounded w reserve reserve) (o : Ordered w)
    (eq : keys w = pre ++ bs.flatten) (ne : pre ≠ []) (each : ∀ x ∈ bs, x ≠ []) :
    BlockPeaks (markFirst w) bs (cs ++ [reserve]) := by
  induction bs generalizing pre cs with
  | nil => cases sep
  | cons x l ih =>
    have nx := each x List.mem_cons_self
    simp only [List.flatten_cons] at eq
    have free := after_first o eq ne
    cases l with
    | nil =>
      cases sep with
      | one =>
        simp only [List.flatten_nil,List.append_nil] at eq
        exact .cons ((bound.last_block o eq nx).mark free) .nil
    | cons y ys =>
      cases sep with
      | more _ peak rest =>
        have ny := each y (by simp)
        rw [List.flatten_cons] at eq
        refine .cons ((peak.block o eq nx ny).mark free) ?_
        exact ih rest (pre := pre ++ x) (by simp only [eq,List.append_assoc,List.flatten_cons])
          (by simp [ne]) (fun _ h => each _ (List.mem_cons_of_mem _ h))

theorem Separations.blocks (sep : Separations w (bs.map (·.headD 0)).tail cs)
    (bound : Bounded w reserve reserve) (o : Ordered w)
    (eq : keys w = bs.flatten) (each : ∀ x ∈ bs, x ≠ []) :
    BlockPeaks (markFirst w) bs (reserve :: (cs ++ [reserve])) := by
  cases bs with
  | nil => cases sep
  | cons x xs =>
    have nx := each x List.mem_cons_self
    rw [List.flatten_cons] at eq
    exact .cons (bound.first_block o eq nx) (Separations.tail_blocks (bs := xs) sep bound o eq nx
      (fun _ h => each _ (List.mem_cons_of_mem _ h)))

/-- 同一个真实词的所有块同时实现规定的峰值列表。 -/
theorem Model.blocks {s : Shape} (model : Model root s bs.flatten (bs.map (·.headD 0)).tail)
    (fits : s.Fits 3) (o : bs.flatten.Pairwise (· < ·)) (ne : ∀ x ∈ bs, x ≠ []) :
    ∃ u f, Valid root u ∧ preorder u = bs.flatten ∧ Rises f ∧
      BlockPeaks (word u) bs (s.scores.map (Score.rename f)) := by
  obtain ⟨u,fs,hu,eq,h⟩ := model
  obtain ⟨f,hf,sep⟩ := h.ranked hu fits (eq.symm ▸ o)
  have ord : Ordered (paint root u reserve) := by simpa [Ordered,eq] using o
  have le : (branch root u.first).Below reserve := .inl (by simp [branch,root,band,reserve])
  have bound := (hu.bounded reserve ord).raise le
  refine ⟨u,f,hu,eq,hf,?_⟩
  simp only [Shape.scores,List.map_cons,List.map_append,Score.rename_reserve,List.map_nil]
  exact sep.blocks bound ord (by rw [keys_paint,eq]) ne

variable {α : Type} [DecidableEq α] {shapes : α → Shape} {turns : List α}
    {lo hi : Nat} {L : List (Block α)}

theorem Realization.blocks (h : Realization shapes turns lo hi L) (a : α) (fit : (shapes a).Fits 3) :
    ∃ u f, Valid root u ∧ preorder u = (blocksOf a L).flatten ∧ Rises f ∧
      BlockPeaks (word u) (blocksOf a L) ((shapes a).scores.map (Score.rename f)) :=
  Model.blocks (h.model a) fit (h.each a).1 (fun xs hx => h.nonempty (a,xs) ((mem_blocksOf_iff ..).mp hx))

end Audit592.Codes
#print axioms Audit592.Codes.PeakOn.concat
#print axioms Audit592.Codes.Separations.blocks
#print axioms Audit592.Codes.Realization.blocks
