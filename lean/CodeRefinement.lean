import CodeOrigins

/-! 在同一个真实词上先固定全序。平分时取最右坐标，这个选择与所用投影无关。 -/
namespace Audit592.Codes

variable {p q r : Entry} {w : Trace} {xs ys : List Nat} {c d : Score}

def FineLE (p q : Entry) : Prop := p.2.Below q.2 ∧ (p.2 = q.2 → p.1 ≤ q.1)
def Beats (p q : Entry) : Prop := ¬ FineLE p q

theorem FineLE.refl (p : Entry) : FineLE p p := ⟨Score.refl _,fun _ => Nat.le_refl _⟩

theorem FineLE.trans (h : FineLE p q) (g : FineLE q r) : FineLE p r := by
  refine ⟨Score.trans h.1 g.1, fun e => ?_⟩
  have eq : q.2 = r.2 := Score.antisymm g.1 (e ▸ h.1 : r.2.Below q.2)
  exact Nat.le_trans (h.2 (e.trans eq.symm)) (g.2 eq)

theorem FineLE.total (p q : Entry) : FineLE p q ∨ FineLE q p := by
  by_cases e : p.2 = q.2
  · rcases Nat.le_total p.1 q.1 with h | h
    · exact .inl ⟨e ▸ Score.refl _,fun _ => h⟩
    · exact .inr ⟨e ▸ Score.refl _,fun _ => h⟩
  · exact (Score.total p.2 q.2).imp (fun h => ⟨h, fun t => (e t).elim⟩)
      (fun h => ⟨h, fun t => (e t.symm).elim⟩)

theorem FineLE.antisymm (h : FineLE p q) (g : FineLE q p) : p = q := by
  have e := Score.antisymm h.1 g.1
  exact Prod.ext (Nat.le_antisymm (h.2 e) (g.2 e.symm)) e

theorem FineLE.tier (h : FineLE p q) : p.2.tier ≤ q.2.tier := by
  rcases h.1 with h | h <;> omega

theorem Beats.flip (h : Beats p q) : FineLE q p := (FineLE.total _ _).resolve_left h

theorem Beats.trans (h : Beats p q) (k : Beats q r) : Beats p r :=
  fun e => h (e.trans k.flip)

theorem Beats.of_raw (h : ¬ p.2.Below q.2) : Beats p q := fun e => h e.1

theorem Beats.of_tier (h : q.2.tier < p.2.tier) : Beats p q := fun e => Nat.not_le_of_gt h e.tier

structure FinePeak (w : Trace) (xs : List Nat) (p : Entry) : Prop where
  mem : p ∈ w
  inside : p.1 ∈ xs
  upper : ∀ q ∈ w, q.1 ∈ xs → FineLE q p

theorem FinePeak.peak (a : FinePeak w xs p) : PeakOn w xs p.2 :=
  ⟨⟨_,a.mem,a.inside,rfl⟩,fun _ h l => (a.upper _ h l).1⟩

theorem FinePeak.contact (a : FinePeak w xs p) (b : FinePeak w ys q) (l : p.1 ∈ ys) :
    FineLE p q := b.upper _ a.mem l

theorem FinePeak.unique (a : FinePeak w xs p) (b : FinePeak w xs q) : p = q :=
  FineLE.antisymm (a.contact b a.inside) (b.contact a b.inside)

theorem FinePeak.exists (ne : ∃ x ∈ w, x.1 ∈ xs) : ∃ p, FinePeak w xs p := by
  induction w with
  | nil => simp at ne
  | cons x w ih =>
    by_cases rest : ∃ y ∈ w, y.1 ∈ xs
    · obtain ⟨y,b⟩ := ih rest
      by_cases good : x.1 ∈ xs → FineLE x y
      · refine ⟨y,List.mem_cons_of_mem _ b.mem,b.inside,?_⟩
        intro q hq l
        rcases List.mem_cons.mp hq with rfl | hq
        · exact good l
        · exact b.upper _ hq l
      · have inside := Classical.byContradiction (fun h => good fun i => (h i).elim)
        have le := (FineLE.total x y).resolve_left fun k => good fun _ => k
        refine ⟨x,List.mem_cons_self,inside,?_⟩
        intro q hq l
        rcases List.mem_cons.mp hq with rfl | hq
        · exact FineLE.refl _
        · exact (b.upper _ hq l).trans le
    · obtain ⟨y,hy,l⟩ := ne
      have eq := (List.mem_cons.mp hy).resolve_right (fun h => rest ⟨_,h,l⟩)
      subst y
      refine ⟨x,List.mem_cons_self,l,?_⟩
      intro q hq k
      rcases List.mem_cons.mp hq with rfl | hq
      · exact FineLE.refl _
      · exact (rest ⟨_,hq,k⟩).elim

theorem PeakOn.refine (h : PeakOn w xs c) : ∃ p, FinePeak w xs p ∧ p.2 = c := by
  obtain ⟨p,hp,l,_⟩ := h.attains
  obtain ⟨q,b⟩ := FinePeak.exists (w := w) (xs := xs) ⟨_,hp,l⟩
  exact ⟨_,b,b.peak.unique h⟩

theorem FinePeak.strict (a : FinePeak w xs p) (b : FinePeak w ys q)
    (x : PeakOn w xs c) (y : PeakOn w ys d) (h : ¬ c.Below d) : Beats p q := by
  apply Beats.of_raw
  rw [a.peak.unique x,b.peak.unique y]
  exact h

/-- 等带三点规则。向左推广较早的胜者，或将较晚胜者的对手右移。 -/
theorem Valid.force {u : Tree} (hv : Valid root u) (ho : (preorder u).Pairwise (· < ·))
    (hp : p ∈ word u) (hq : q ∈ word u) (hr : r ∈ word u)
    (pq : p.1 < q.1) (qr : q.1 < r.1) (a : p.2.tier = q.2.tier) (b : q.2.tier = r.2.tier) :
    (Beats q r → Beats p r) ∧ (Beats r p → Beats r q) := by
  have early : FineLE r q → Beats p r := by
    intro l
    have inc : q.2.origin < r.2.origin := by
      have le := l.1
      have diff : q.2 ≠ r.2 := fun e => Nat.not_le_of_gt qr (l.2 e.symm)
      have ne : q.2.origin ≠ r.2.origin := by
        intro e
        have ext : ∀ x y : Score, x.tier = y.tier → x.origin = y.origin → x = y := by
          rintro ⟨_,_⟩ ⟨_,_⟩ h₁ h₂
          exact (Score.mk.injEq ..).mpr ⟨h₁,h₂⟩
        exact diff (ext _ _ b e)
      unfold Score.Below at le
      omega
    have s := hv.three ho hp hq hr pq qr inc
    apply Beats.of_raw
    unfold Score.Below
    omega
  exact ⟨fun k => early k.flip,fun k l => k (early l).flip⟩

end Audit592.Codes
#print axioms Audit592.Codes.PeakOn.refine
#print axioms Audit592.Codes.FinePeak.strict
#print axioms Audit592.Codes.Valid.force
