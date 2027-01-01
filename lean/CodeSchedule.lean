import CodeEmbedding

/-! 把各词的暂停选择沿统一时间线交错。 -/
namespace Audit592.Codes

inductive Live : Nat → Nat → Test → Prop where
  | done {lo : Nat} {P : Test} (ok : P [] []) : Live 0 lo P
  | more {n lo : Nat} {P : Test}
      (next : ∀ b, lo ≤ b → ∃ m, b < m ∧ Plays n m (fun ys ms => P (m :: ys) (m :: ms))) :
      Live (n+1) lo P

theorem Live.raise {n lo hi : Nat} {P : Test} (p : Live n lo P) (h : lo ≤ hi) : Live n hi P := by
  cases p with
  | done ok => exact .done ok
  | more next => exact .more fun b hb => next b (Nat.le_trans h hb)

theorem Live.advance {n lo : Nat} {P : Test} (p : Live (n+1) lo P) :
    ∃ xs hi, xs ≠ [] ∧ Increasing lo hi xs ∧
      Live n hi (fun ys ms => P (xs ++ ys) (xs.headD 0 :: ms)) := by
  cases p with
  | more next =>
    obtain ⟨m, gt, r⟩ := next lo (Nat.le_refl lo)
    cases r with
    | done ord ok =>
      exact ⟨m :: _, _, by simp, increasing_cons gt ord, .done (by simpa using ok)⟩
    | more ord pick gt' resume =>
      refine ⟨m :: _, _, by simp, increasing_cons gt ord, .more ?_⟩
      intro b hb
      exact ⟨pick b, gt' b, resume b hb⟩

/-- 第一次输出从根整数开始。首段的段首不是切点。 -/
theorem Shape.live_root {s : Shape} (fits : s.Fits 3) (lo : Nat) :
    Live (s.leaves+1) lo (fun xs hs => Model root s xs hs.tail) := by
  refine .more ?_
  intro b hb
  let m := max b s.task.2 + 1
  have gt : b < m := by dsimp [m]; omega
  have live : 0 < arity root m := by simp [arity, root]
  have le : Le s.task (child root m) := by
    have f := s.task_fst fits
    have hh : s.task.2 < m := by dsimp [m]; omega
    apply Or.inr
    simp only [Lt, child, root, ne_eq, not_true_eq_false, ite_false, Nat.reduceSub]
    omega
  exact ⟨m, gt, embed_tail live ((s.can_task fits).promote le m) gt⟩

variable {α : Type} [DecidableEq α]

abbrev Block (α : Type) := α × List Nat

def blocksOf (a : α) (L : List (Block α)) : List (List Nat) :=
  L.filterMap fun (b, xs) => if b = a then some xs else none

def contents (L : List (Block α)) : List Nat := L.flatMap Prod.snd

theorem blocksOf_cons_same (a : α) (xs : List Nat) (L : List (Block α)) :
    blocksOf a ((a,xs)::L) = xs :: blocksOf a L := by simp [blocksOf]

theorem blocksOf_cons_diff {a b : α} (ne : b ≠ a) (xs : List Nat) (L : List (Block α)) :
    blocksOf a ((b,xs)::L) = blocksOf a L := by simp [blocksOf, ne]

/-- 调度只需要每个角色出现的次数正确。 -/
theorem realize_schedule (turns : List α) (lo : Nat) (P : α → Test)
    (can : ∀ a, Live (turns.count a) lo (P a)) :
    ∃ (L : List (Block α)) (hi : Nat),
      L.map Prod.fst = turns ∧ (∀ bl ∈ L, bl.2 ≠ []) ∧ Increasing lo hi (contents L) ∧
      ∀ a, P a (blocksOf a L).flatten ((blocksOf a L).map (·.headD 0)) := by
  induction turns generalizing lo P with
  | nil =>
    refine ⟨[], lo, rfl, by simp, increasing_nil lo, ?_⟩
    intro a
    have h : Live 0 lo (P a) := can a
    cases h with
    | done ok => exact ok
  | cons a ts ih =>
    have h : Live (ts.count a + 1) lo (P a) := by simpa only [List.count_cons_self] using can a
    obtain ⟨xs, mid, hn, ox, nx⟩ := h.advance
    let Q : α → Test := fun b ys ms => if b = a then P b (xs ++ ys) (xs.headD 0 :: ms) else P b ys ms
    have c : ∀ b, Live (ts.count b) mid (Q b) := by
      intro b
      by_cases e : b = a
      · subst b
        simpa [Q] using nx
      · have p : Live (ts.count b) lo (P b) := by
          simpa only [List.count_cons_of_ne (Ne.symm e)] using can b
        simpa [Q, e] using p.raise ox.2.2
    obtain ⟨L, hi, labels, ne, ord, ok⟩ := ih mid Q c
    refine ⟨(a,xs)::L, hi, by simp [labels], ?_, increasing_append ox ord, ?_⟩
    · intro bl hbl
      rcases List.mem_cons.mp hbl with rfl | hb
      · exact hn
      · exact ne bl hb
    · intro b
      by_cases e : a = b
      · subst b
        simpa [Q, blocksOf_cons_same] using ok a
      · simpa [Q, Ne.symm e, blocksOf_cons_diff e] using ok b

theorem mem_blocksOf_iff (a : α) (L : List (Block α)) (xs : List Nat) :
    xs ∈ blocksOf a L ↔ (a,xs) ∈ L := by
  induction L with
  | nil => simp [blocksOf]
  | cons p L ih =>
    rcases p with ⟨b, ys⟩
    by_cases e : b = a
    · subst b
      simp [blocksOf_cons_same, ih]
    · simp [blocksOf_cons_diff e, ih, Ne.symm e]

omit [DecidableEq α] in
theorem contents_nodup {L : List (Block α)} {lo hi : Nat} (h : Increasing lo hi (contents L)) :
    (contents L).Nodup := h.1.imp Nat.ne_of_lt

theorem disjoint_words {L : List (Block α)} (h : (contents L).Nodup) {a b : α} (ab : a ≠ b)
    {m : Nat} (hm : m ∈ (blocksOf a L).flatten) : m ∉ (blocksOf b L).flatten := by
  intro hn
  obtain ⟨xs, ax₀, hx⟩ := List.mem_flatten.mp hm
  obtain ⟨ys, bys₀, hy⟩ := List.mem_flatten.mp hn
  have ax := (mem_blocksOf_iff ..).mp ax₀
  have bys := (mem_blocksOf_iff ..).mp bys₀
  clear hm hn ax₀ bys₀
  induction L with
  | nil => contradiction
  | cons p L ih =>
    change (p.2 ++ contents L).Nodup at h
    obtain ⟨_, nd, sep⟩ := List.nodup_append.mp h
    rcases List.mem_cons.mp ax with pa | ax
    · rcases List.mem_cons.mp bys with pb | bys
      · exact ab (congrArg Prod.fst (pa.trans pb.symm))
      · have hm : m ∈ p.2 := pa ▸ hx
        exact sep m hm m (List.mem_flatMap.mpr ⟨(b,ys), bys, hy⟩) rfl
    · rcases List.mem_cons.mp bys with pb | bys
      · have hm : m ∈ p.2 := pb ▸ hy
        exact sep m hm m (List.mem_flatMap.mpr ⟨(a,xs), ax, hx⟩) rfl
      · exact ih nd ax bys

theorem word_sublist (a : α) (L : List (Block α)) :
    (blocksOf a L).flatten.Sublist (contents L) := by
  induction L with
  | nil => exact .slnil
  | cons p L ih =>
    rcases p with ⟨b,xs⟩
    change List.Sublist _ (xs ++ contents L)
    by_cases h : b = a
    · subst b
      rw [blocksOf_cons_same, List.flatten_cons]
      exact ih.append_left xs
    · rw [blocksOf_cons_diff h]
      exact ih.trans (List.sublist_append_right xs (contents L))

structure Realization (shapes : α → Shape) (turns : List α) (lo hi : Nat)
    (L : List (Block α)) : Prop where
  roles : L.map Prod.fst = turns
  nonempty : ∀ bl ∈ L, bl.2 ≠ []
  ordered : Increasing lo hi (contents L)
  model : ∀ a, Model root (shapes a) (blocksOf a L).flatten ((blocksOf a L).map (·.headD 0)).tail
  each : ∀ a, Increasing lo hi (blocksOf a L).flatten
  disjoint : ∀ a b, a ≠ b → ∀ x ∈ (blocksOf a L).flatten, x ∉ (blocksOf b L).flatten

theorem realize_shapes {shapes : α → Shape} {turns : List α} (lo : Nat)
    (fits : ∀ a, (shapes a).Fits 3) (ct : ∀ a, turns.count a = (shapes a).leaves+1) :
    ∃ L hi, Realization shapes turns lo hi L := by
  obtain ⟨L, hi, roles, ne, ord, model⟩ := realize_schedule turns lo
    (fun a xs hs => Model root (shapes a) xs hs.tail)
    (fun a => by rw [ct]; exact Shape.live_root (fits a) lo)
  refine ⟨L, hi, roles, ne, ord, model, ?_, ?_⟩
  · intro a
    have sub := word_sublist a L
    exact ⟨ord.1.sublist sub, fun x hx => ord.2.1 _ (sub.subset hx), ord.2.2⟩
  · exact fun _ _ ne _ => disjoint_words (contents_nodup ord) ne

end Audit592.Codes
#print axioms Audit592.Codes.realize_schedule
#print axioms Audit592.Codes.disjoint_words
#print axioms Audit592.Codes.realize_shapes
