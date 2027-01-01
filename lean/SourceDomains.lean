import SourceFactors

/-! 产品头的局部定义域以及覆盖定理。只使用 Std。 -/
namespace Audit592.SourceLanguage

/-- 指定端点，或不加额外限制。 -/
def Endpoint (a : Option Nat) (x : Option Nat) : Prop :=
  ∀ k, a = some k → x = some k

def Alphabet (w : List Nat) : Prop := ∀ a ∈ w, 1 ≤ a ∧ a ≤ 3

structure Factor (b e : Bool) (left right : Option Nat) (g : Nat) (u : List Nat) : Prop where
  clean : Clean u
  alphabet : Alphabet u
  parity : after b u = e
  gap : Gap b g u
  first : Endpoint left u.head?
  last : Endpoint right u.getLast?

/-- 每个因子单独满足正则定义域，外端点仅施加于首末因子。 -/
inductive Domains : Bool → Bool → Option Nat → Option Nat → Pattern → List (List Nat) → Prop where
  | last : Factor b e l r g u → Domains b e l r ⟨g, []⟩ [u]
  | cut : Factor b c l none g u → Domains (!c) e none r ⟨h,t⟩ us →
      Domains b e l r ⟨g,(c,h)::t⟩ (u::us)

theorem endpoint_any (a : Option Nat) : Endpoint none a := by simp [Endpoint]

theorem Parts.domains (hp : Parts b p w us) (hc : Clean w) (ha : Alphabet w)
    (he : after b w = e) (hl : Endpoint l w.head?) (hr : Endpoint r w.getLast?) :
    Domains b e l r p us := by
  induction hp generalizing l with
  | last hg => exact .last ⟨hc,ha,he,hg,hl,hr⟩
  | cut hg hb hv ih =>
    rename_i b g u c h t v us
    obtain ⟨hu, hcv⟩ := clean_cut hc
    refine .cut ⟨hu, fun x hx => ha x (List.mem_append_left _ hx), hb, hg, ?_, endpoint_any _⟩
      (ih hcv (fun x hx => ha x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))) ?_ (endpoint_any _) ?_)
    · cases u with
      | nil => exact False.elim (hu.1 rfl)
      | cons x u => exact hl
    · simpa only [after_append,hb,after_cons] using he
    · cases v with
      | nil => exact False.elim (hcv.1 rfl)
      | cons x v =>
        have hv : (x :: v).getLast? ≠ none := by simp
        cases hx : (x :: v).getLast? with
        | none => contradiction
        | some k => simpa only [List.getLast?_append, List.getLast?_cons, hx, Option.or, Option.getD_some] using hr

theorem Domains.parts (hd : Domains b e l r p us) :
    ∃ w, Parts b p w us ∧ after b w = e := by
  induction hd with
  | last h => exact ⟨_, .last h.gap, h.parity⟩
  | cut h _ ih =>
    obtain ⟨v,hv,he⟩ := ih
    exact ⟨_, .cut h.gap h.parity hv, by simp only [after_append,h.parity,after_cons,he]⟩

theorem clean_reverse (h : Clean w) : Clean w.reverse := by
  refine ⟨by simpa using h.1, ?_, ?_, ?_⟩
  · simpa using h.2.2.1
  · simpa using h.2.1
  · intro a d he
    have hr := congrArg List.reverse he
    exact h.2.2.2 d.reverse a.reverse (by simpa using hr)

theorem odd_sources_reverse (h : w.length % 2 = 1) :
    sources false w.reverse = (sources false w).reverse := by
  simpa [after,h] using sources_reverse false w

/-- 带分隔符的词有一个实际的定义域分解。 -/
theorem factorization (hp : Fits p (sources false w)) (hc : Clean w) (ha : Alphabet w)
    (he : w.length % 2 = 1) (hl : w.head? = some a) (hr : w.getLast? = some z) :
    ∃ us, (us.intersperse [3]).flatten = w ∧ Domains false true (some a) (some z) p us := by
  obtain ⟨us,h⟩ := fits_to_parts hp
  exact ⟨us,h.join,h.domains hc ha (by simp [after,he]) (by simp [Endpoint,hl]) (by simp [Endpoint,hr])⟩

end Audit592.SourceLanguage
