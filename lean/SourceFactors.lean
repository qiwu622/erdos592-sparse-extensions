import SourceTables

/-! 从原词的位置奇偶恢复产品证书的分隔与因子。 -/
namespace Audit592.SourceLanguage

/-- 读完整段后，下一个位置的奇偶。false 表示奇位。 -/
def after (b : Bool) (w : List α) : Bool := b ^^ (w.length % 2 == 1)

theorem after_nil (b : Bool) : after b ([] : List α) = b := by
  cases b <;> rfl

theorem after_cons (b : Bool) (x : α) (w : List α) :
    after b (x :: w) = after (!b) w := by
  have h : w.length % 2 = 0 ∨ w.length % 2 = 1 := by omega
  rcases h with h | h <;> have ht : (w.length + 1) % 2 = 1 - w.length % 2 := by omega
  all_goals cases b <;> simp [after, ht, h]

def sources (b : Bool) : List Nat → List Bool
  | [] => []
  | x :: w => if x = 3 then b :: sources (!b) w else sources (!b) w

def Gap (b : Bool) (g : Nat) (u : List Nat) : Prop :=
  ∀ q ∈ sources b u, allowed g q = true

/-- 未消耗标记的 3 留在因子中。消耗标记的 3 是因子之间的分隔符。 -/
inductive Parts : Bool → Pattern → List Nat → List (List Nat) → Prop where
  | last : Gap b g u → Parts b ⟨g, []⟩ u [u]
  | cut : Gap b g u → after b u = c → Parts (!c) ⟨h, t⟩ v us →
      Parts b ⟨g, (c,h) :: t⟩ (u ++ 3 :: v) (u :: us)

theorem gap_cons {x : Nat} {w : List Nat} {g : Nat} {b : Bool}
    (hu : Gap (!b) g w) (hx : x = 3 → allowed g b = true) : Gap b g (x :: w) := by
  intro q hq
  by_cases h : x = 3
  · simp [sources, h] at hq
    rcases hq with rfl | hq
    · exact hx h
    · exact hu q hq
  · exact hu q (by simpa [sources, h] using hq)

theorem Parts.prepend (h : Parts (!b) p w us) (hx : x = 3 → allowed p.gap b = true) :
    ∃ u t, us = u :: t ∧ Parts b p (x :: w) ((x :: u) :: t) := by
  cases h with
  | last hu => exact ⟨_, [], rfl, .last (gap_cons hu hx)⟩
  | cut hu hp hv =>
    exact ⟨_, _, rfl, .cut (gap_cons hu hx) (by simpa only [after_cons] using hp) hv⟩

theorem fits_to_parts {p : Pattern} {b : Bool} {w : List Nat} (f : Fits p (sources b w)) :
    ∃ us, Parts b p w us := by
  induction w generalizing b p with
  | nil =>
    have he : p.marks = [] := fits_nil.mp f
    cases p with
    | mk g m =>
      cases he
      exact ⟨_, .last (by simp [Gap, sources])⟩
  | cons x w ih =>
    by_cases hx : x = 3
    · subst x
      simp [sources] at f
      cases f with
      | gap hb hf =>
        obtain ⟨us, h⟩ := ih hf
        obtain ⟨u, t, _, hp⟩ := h.prepend (fun _ => hb : 3 = 3 → _)
        exact ⟨_, hp⟩
      | mark g hf =>
        obtain ⟨us, h⟩ := ih hf
        exact ⟨[] :: us, .cut (by simp [Gap, sources]) (after_nil _) h⟩
    · simp [sources, hx] at f
      obtain ⟨us, h⟩ := ih f
      obtain ⟨u, t, _, hp⟩ := h.prepend (fun h => False.elim (hx h))
      exact ⟨_, hp⟩

theorem after_append (b : Bool) (u v : List α) :
    after b (u ++ v) = after (after b u) v := by
  induction u generalizing b with
  | nil => simp [after_nil]
  | cons x u ih => simp only [List.cons_append, after_cons, ih]

theorem sources_append (b : Bool) (u v : List Nat) :
    sources b (u ++ v) = sources b u ++ sources (after b u) v := by
  induction u generalizing b with
  | nil => simp [sources, after_nil]
  | cons x u ih => by_cases e : x = 3 <;> simp [sources,e,after_cons,ih]

theorem after_flip (b : Bool) (u : List α) : after (!b) u = !(after b u) := by
  unfold after
  cases b <;> cases (u.length % 2 == 1) <;> rfl

theorem after_invol (b : Bool) (u : List α) : after (after b u) u.reverse = b := by
  simp only [after,List.length_reverse]
  cases b <;> cases (u.length % 2 == 1) <;> rfl

theorem sources_reverse (b : Bool) (w : List Nat) :
    sources (!(after b w)) w.reverse = (sources b w).reverse := by
  induction w generalizing b with
  | nil => simp [sources]
  | cons x w ih =>
    have e : after (!(after (!b) w)) w.reverse = b := by
      rw [after_flip (after (!b) w) w.reverse] <;> simp [after_invol]
    rw [List.reverse_cons,after_cons,sources_append,ih,e]
    by_cases e : x = 3 <;> simp [sources,e]

theorem fits_prefix {p : Pattern} {v : List Bool} (h : Fits p v)
    (s : List Bool) (hs : ∀ x ∈ s, allowed p.gap x = true) : Fits p (s ++ v) := by
  induction s with
  | nil => exact h
  | cons x s ih => exact .gap (hs x (by simp)) (ih fun y hy => hs y (by simp [hy]))

theorem Parts.fits (h : Parts b p w us) : Fits p (sources b w) := by
  induction h with
  | last hg => exact fits_plain.mpr hg
  | cut hg he _ ih =>
    rw [sources_append,he,sources,ite_eq_left rfl]
    exact fits_prefix (.mark _ ih) _ hg

theorem Parts.join (h : Parts b p w us) : (us.intersperse [3]).flatten = w := by
  induction h with
  | last => simp
  | cut _ _ hv ih =>
    cases hv <;> simp only [List.intersperse, List.flatten_cons, List.cons_append, List.nil_append] at ih ⊢ <;> rw [ih]

theorem Parts.size (h : Parts b p w us) : us.length = p.marks.length + 1 := by
  induction h with
  | last => rfl
  | cut _ _ _ ih => simp [ih]

/-- 两端都不是 3，并且没有相邻的 3。 -/
def Clean (w : List Nat) : Prop :=
  w ≠ [] ∧ w.head? ≠ some 3 ∧ w.getLast? ≠ some 3 ∧
  ∀ a d : List Nat, w ≠ a ++ 3 :: 3 :: d

theorem clean_cut {u v : List Nat} (h : Clean (u ++ 3 :: v)) : Clean u ∧ Clean v := by
  obtain ⟨_,hf,hl,hn⟩ := h
  have hu : u ≠ [] := by rintro rfl; exact hf rfl
  have hv : v ≠ [] := by rintro rfl; simp at hl
  refine ⟨⟨hu, ?_, ?_, ?_⟩, ⟨hv, ?_, ?_, ?_⟩⟩
  · cases u <;> simp_all
  · intro he
    obtain ⟨a,ha⟩ := List.getLast?_eq_some_iff.mp he
    exact hn a v (by simp [ha])
  · intro a d he
    exact hn a (d ++ 3 :: v) (by simp [he])
  · intro he
    obtain ⟨d,hd⟩ := List.head?_eq_some_iff.mp he
    exact hn u d (by rw [hd])
  · intro he
    obtain ⟨a,ha⟩ := List.getLast?_eq_some_iff.mp he
    apply hl
    exact List.getLast?_eq_some_iff.mpr ⟨u ++ 3 :: a, by simp [ha]⟩
  · intro a d he
    exact hn (u ++ 3 :: a) d (by simp [he])

theorem Parts.clean (h : Parts b p w us) (hc : Clean w) : ∀ u ∈ us, Clean u := by
  induction h with
  | last => simpa using hc
  | cut _ _ _ ih =>
    obtain ⟨hu,hv⟩ := clean_cut hc
    exact List.forall_mem_cons.mpr ⟨hu,ih hv⟩

end Audit592.SourceLanguage
