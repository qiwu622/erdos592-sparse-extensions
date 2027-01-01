import PackLower

/-!
给出逐行有限、有限后邻和不限制后邻三种情形的充要计数界。
family_iff 使用字典序 ωⁿ 上的有向蓝边。所有构造出的蓝边方向严格递增。
-/
namespace PackFinite
open PackTriangle
variable {b : Bool} {n k : Nat}
def Strong (b : Bool) (n k : Nat) := ∃ F : Fin k → Graph n, Apart F ∧
  ∀ i, Bad (F i) ∧ (b = true → Forward (F i)) ∧ ∀ x y, F i x y → Lex x y

theorem Strong.family (h : Strong b n k) : Family b n k := by
  obtain ⟨F,a,t⟩ := h
  exact ⟨F,a,fun i => ⟨(t i).1,fun e => ((t i).2.1 e).rows⟩⟩

theorem lower (le : k ≤ total b n) : Strong b n k := by
  obtain ⟨L,d,h,size⟩ := count_shapes b n
  let j (i : Fin k) : Fin L.length := ⟨i.val,Nat.lt_of_lt_of_le i.isLt (size.symm ▸ le)⟩
  let p i := L.get (j i)
  have a (i) : Allowed b (p i) := (h _).mp (List.get_mem _ _)
  refine ⟨fun i => colour (p i),?_,fun i => ⟨colour_bad (a i),?_,?_⟩⟩
  · intro i u x y c e
    have eq : p i = p u := Fits.unique c e
    exact Fin.ext (d.eq_of_getElem_eq (j i).isLt (j u).isLt eq)
  · intro eq
    subst b
    exact colour_forward (a _)
  intro x y e
  exact code_emb.reflect (Fits.base e).2.2

theorem family_iff : Family b n k ↔ k ≤ total b n :=
  ⟨upper,fun le => (lower le).family⟩
theorem strong_iff : Strong b n k ↔ k ≤ total b n :=
  ⟨fun h => upper h.family,lower⟩

theorem no_blue {G : Graph n} (h : total b n = 0) (t : TriFree G) (r : b = true → Rows G) :
    ¬ Hits G := by
  intro hit
  have fam : Family b n 1 := ⟨fun _ => G,fun i j _ _ _ _ => Fin.ext (by omega),
    fun _ => ⟨⟨t,hit⟩,r⟩⟩
  have := upper fam
  omega

theorem small_table :
    total false 3 = 1 ∧ total true 3 = 0 ∧
    total false 4 = 9 ∧ total true 4 = 2 ∧
    total false 5 = 54 ∧ total true 5 = 18 := by
  simp [total,term,paths]

end PackFinite
#print axioms PackFinite.family_iff
#print axioms PackFinite.strong_iff
#print axioms PackFinite.small_table
