import TensorReplace
import SourceDomains

/-! 在固定的来源模式中，逐列打上有限标记。每个非空纤维是整个笛卡尔积，
且不同标记向量对应的纤维互不相交。各列共用同一个标记函数。 -/
namespace Audit592.Coord.Tensor
open Mix Threshold Corner SourceLanguage

abbrev Row := List Word
def glue (us : Row) := (us.intersperse [3]).flatten
def domain (z : Nat) (p : Pattern) (us : Row) :=
  Domains false true (some 1) (some z) p us
def Fibre (k z : Nat) (p : Pattern) (key : List Nat) (us : Row) :=
  domain z p us ∧ us.map (stamp k) = key

variable {us vs ws : Row} {p : Pattern} {k z d : Nat} {key : List Nat}

theorem alphabet {b e l r} (h : Domains b e l r p us) : Alphabet (glue us) := by
  induction h with
  | last a => simpa [glue] using a.alphabet
  | @cut b c l g u e r a t v f h ih =>
    have j : glue (u::v) = u ++ 3 :: glue v := by cases h <;> rfl
    rw [j]
    intro x m
    rcases List.mem_append.mp m with s|s
    · exact f.alphabet x s
    rcases List.mem_cons.mp s with rfl|s
    · decide
    exact ih x s

theorem valid_glue (h : domain z p us) : WordOK (glue us) := by
  obtain ⟨w,q,r⟩ := Domains.parts h
  have m : glue us = w := q.join
  refine ⟨?_,alphabet h⟩
  rw [m]
  simpa [SourceLanguage.after] using r

theorem select {b e l r} (n : us.length = p.marks.length+1)
    (h : ∀ i < us.length, ∃ vs, Domains b e l r p vs ∧ vs[i]? = us[i]?) :
    Domains b e l r p us := by
  obtain ⟨g,t⟩ := p
  induction t generalizing g b l us with
  | nil =>
    obtain ⟨v,a,j⟩ := h 0 (by omega)
    cases a with
    | last f =>
      cases us with
      | nil => contradiction
      | cons u w =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at j
        subst u
        have : w = [] := by simpa using n
        subst w
        exact .last f
  | cons q t ih =>
    obtain ⟨c,a⟩ := q
    cases us with
    | nil => contradiction
    | cons u w =>
      obtain ⟨v,m,j⟩ := h 0 (by simp)
      cases m with
      | cut f _ =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at j
        subst u
        refine .cut f (ih a (by simpa using n) ?_)
        intro i hi
        obtain ⟨v,m,s⟩ := h (i+1) (by simpa using hi)
        cases m with
        | cut _ t => exact ⟨_,t,s⟩

/-- 只要求每一列来自此纤维的某一行。各列来源可互不相同。 -/
theorem product_iff : Fibre k z p key us ↔
    us.length = p.marks.length+1 ∧ key.length = us.length ∧
    ∀ i < us.length, ∃ vs, Fibre k z p key vs ∧ vs[i]? = us[i]? := by
  constructor
  · intro h
    obtain ⟨_,a,_⟩ := Domains.parts h.1
    exact ⟨a.size,by rw [← h.2,List.length_map],fun i _ => ⟨us,h,rfl⟩⟩
  rintro ⟨n,l,h⟩
  refine ⟨select n (fun i m => ?_),?_⟩
  · obtain ⟨v,f,s⟩ := h i m
    exact ⟨v,f.1,s⟩
  apply List.ext_getElem?
  intro i
  by_cases m : i < us.length
  · obtain ⟨v,f,s⟩ := h i m
    rw [← f.2,List.getElem?_map,List.getElem?_map,s]
  rw [List.getElem?_eq_none (by rw [List.length_map];omega),List.getElem?_eq_none (by omega)]

theorem key_unique (h : domain z p us) :
    ∃ key, Fibre k z p key us ∧
      (∀ i ∈ key, i < 2 ^ ((5 * 525 ^ k) ^ 2)) ∧
      ∀ other, Fibre k z p other us → other = key := by
  refine ⟨us.map (stamp k),⟨h,rfl⟩,?_,fun _ f => f.2.symm⟩
  intro i m
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp m
  exact bound k w

theorem fibre_iff (l : d+1 ≤ k) (a : Fibre k z p key us) (b : Fibre k z p key vs)
    (c : Fibre k z p key ws) :
    JointPlay (glue us) (glue vs) (glue ws) d ↔ Solo (glue us) d :=
  shared l (splice [3] (a.2.trans b.2.symm)) (splice [3] (a.2.trans c.2.symm))
    (valid_glue a.1) (valid_glue b.1) (valid_glue c.1)

end Audit592.Coord.Tensor
#print axioms Audit592.Coord.Tensor.product_iff
#print axioms Audit592.Coord.Tensor.key_unique
#print axioms Audit592.Coord.Tensor.fibre_iff
