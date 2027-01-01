import BoxTotal

/-! 对任意模式和任意预算，原始布尔检查器的证书存在性与整个产品
逐词存在合法动作完全等价。这个证明只依赖 Std，不需要预计算表。 -/
namespace Audit592.Box
open SourceLanguage Coord Coord.Tensor Coord.Threshold Coord.Corner
namespace Build

theorem sink (c : Column) (w : Text) : (source c).run 8 w = false := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [DFA.run,show (source c).next 8 x = 8 by simp [source]]
    exact ih

theorem back (c : Column) {b v w} (n : v < 4) (a : Alphabet w)
    (h : (source c).run (tag b v) w) : c.read b v w := by
  induction w generalizing b v with
  | nil =>
    have l : tag b v < 8 := by cases b <;> simp [tag] <;> omega
    have e : decide (4≤tag b v)=b := by cases b <;> simp [tag] <;> omega
    have f : tag b v % 4 = v := by cases b <;> simp [tag] <;> omega
    simpa [DFA.run,source,l,e,f,Column.read] using h
  | cons x w ih =>
    have l : tag b v < 8 := by cases b <;> simp [tag] <;> omega
    have e : decide (4≤tag b v)=b := by cases b <;> simp [tag] <;> omega
    have f : tag b v % 4 = v := by cases b <;> simp [tag] <;> omega
    obtain ⟨hx,hw⟩ := List.forall_mem_cons.mp a
    rw [DFA.run] at h
    cases g : c.take b v x with
    | false =>
      have t : (source c).next (tag b v) x = 8 := by simp [source,l,e,f,g]
      rw [t,sink] at h
      contradiction
    | true =>
      have t : (source c).next (tag b v) x = tag (!b) x := by simp [source,l,e,f,g]
      rw [t] at h
      exact Bool.and_eq_true_iff.mpr ⟨g,ih (by omega) hw h⟩

theorem holds {c : Column} {u} (a : Alphabet u) (h : (source c).has u) : c.holds u :=
  (Column.exact c a).mp (back c (by decide : 0<4) a (b:=c.start) h)

theorem recover {b e l r g t us}
    (h : OK (columns e r b l g t) us) : Domains b e l r ⟨g,t⟩ us := by
  induction t generalizing b l g us with
  | nil =>
    cases h with
    | cons a f h =>
      cases h
      exact .last (holds a f)
  | cons q t ih =>
    obtain ⟨c,j⟩ := q
    cases h with
    | cons a f h => exact .cut (holds a f) (ih h)

theorem sizes (b e l r g t) : ∀ d ∈ columns e r b l g t, Small d := by
  induction t generalizing b l g with
  | nil =>
    intro d h
    obtain rfl := List.mem_singleton.mp h
    exact source_small _
  | cons q t ih =>
    obtain ⟨c,j⟩ := q
    intro d h
    rcases List.mem_cons.mp h with rfl|a
    · exact source_small _
    exact ih _ _ _ _ a

end Build

theorem certificate_iff (z : Nat) (p : Pattern) (D : Nat) :
    (∃ c : Certificate, c.check (bases z p) D = true) ↔
      ∀ w, WordOK w → Product [p] 1 z w → Solo w D := by
  constructor
  · rintro ⟨c,h⟩ w hw e
    exact Certificate.product h hw e
  intro h
  apply Build.total (Build.sizes _ _ _ _ _ _)
  intro us a
  have m : domain z p us := Build.recover a
  have b := valid_glue m
  exact ⟨b,h _ b ⟨p,List.mem_cons_self,us,rfl,m⟩⟩

end Audit592.Box
#print axioms Audit592.Box.certificate_iff
