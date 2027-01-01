import ShortRows
import MixBits

/-! 从任意头与预算直接构造闭合布尔测试。只枚举给定界内的因子。
公式用于证明可判定性。大预算时不会实际展开整张表。 -/
namespace Audit592.Coord.Short
open Mix Mix.Greedy Tensor Threshold Corner SourceLanguage Box
variable {w : Word} {k n z D : Nat} {p : Pattern}
    {ds : List DFA} {us : Box.Parts}

def alphabet := [1,2,3]
def words : Nat → List Word
  | 0 => []
  | n+1 => [] :: alphabet.flatMap fun x => (words n).map (x::·)

theorem word_mem : w ∈ words n ↔ Alphabet w ∧ w.length < n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words,Alphabet]
    | cons x w =>
      have allow : x ∈ alphabet ↔ 1 ≤ x ∧ x ≤ 3 := by simp [alphabet]; omega
      rw [words,List.mem_cons]
      constructor
      · rintro (h|h)
        · contradiction
        obtain ⟨y,hy,m⟩ := List.mem_flatMap.mp h
        obtain ⟨u,hu,e⟩ := List.mem_map.mp m
        obtain ⟨rfl,rfl⟩ := List.cons.inj e
        obtain ⟨a,l⟩ := ih.mp hu
        exact ⟨List.forall_mem_cons.mpr ⟨allow.mp hy,a⟩,Nat.succ_lt_succ l⟩
      rintro ⟨a,l⟩
      obtain ⟨h,g⟩ := List.forall_mem_cons.mp a
      exact .inr (List.mem_flatMap.mpr ⟨_,allow.mpr h,
        List.mem_map.mpr ⟨_,ih.mpr ⟨g,Nat.lt_of_succ_lt_succ l⟩,rfl⟩⟩)

def rows (k : Nat) : List DFA → List Box.Parts
  | [] => [[]]
  | d::ds =>
    ((words (width 9 k)).filter d.has).flatMap fun u => (rows k ds).map (u::·)

theorem row_mem : us ∈ rows k ds ↔ OK ds us ∧ SmallRows k us := by
  induction ds generalizing us with
  | nil =>
    constructor
    · intro h
      obtain rfl := List.mem_singleton.mp h
      exact ⟨.nil,by simp [SmallRows]⟩
    rintro ⟨a,_⟩
    cases a
    exact List.mem_cons_self
  | cons d ds ih =>
    constructor
    · intro h
      obtain ⟨u,hu,r⟩ := List.mem_flatMap.mp h
      obtain ⟨m,b⟩ := List.mem_filter.mp hu
      obtain ⟨a,c⟩ := word_mem.mp m
      obtain ⟨v,i,rfl⟩ := List.mem_map.mp r
      obtain ⟨ok,q⟩ := ih.mp i
      exact ⟨.cons a b ok,List.forall_mem_cons.mpr ⟨c,q⟩⟩
    rintro ⟨ok,q⟩
    cases ok with
    | cons a b h =>
      obtain ⟨c,l⟩ := List.forall_mem_cons.mp q
      exact List.mem_flatMap.mpr ⟨_,List.mem_filter.mpr ⟨word_mem.mpr ⟨a,c⟩,b⟩,
        List.mem_map.mpr ⟨_,ih.mpr ⟨h,l⟩,rfl⟩⟩

theorem in_base :
    us ∈ rows k (bases z p) ↔ domain z p us ∧ SmallRows k us := by
  rw [row_mem]
  exact and_congr ⟨Build.recover,fun a => factors a⟩ Iff.rfl

def feasible (D : Nat) (w : Word) := (List.range (D+2)).any (solve w).testBit

theorem feasible_iff (hw : WordOK w) :
    feasible D w = true ↔ Solo w D := by
  rw [← equal_iff hw,joint_iff,feasible,List.any_eq_true]
  apply exists_congr
  intro i
  rw [List.mem_range,Nat.lt_succ_iff,exact_solve hw]
  apply and_congr_right
  intro _
  exact exists_congr fun _ => and_congr
    ⟨TrioFits.of_valid,fun h => h.valid_of hw.1 hw.2⟩ Iff.rfl

def test (z : Nat) (p : Pattern) (D : Nat) :=
  (rows (D+1) (bases z p)).all fun us => feasible D (glue us)

theorem test_iff :
    test z p D = true ↔ ∀ w, WordOK w → Product [p] 1 z w → Solo w D := by
  rw [test,List.all_eq_true]
  constructor
  · rintro h u a ⟨q,m,us,rfl,e⟩
    obtain rfl := List.mem_singleton.mp m
    obtain ⟨vs,v,b,_,s⟩ := shorten e (D+1)
    have ok := valid_glue v
    exact (solo (Nat.le_refl _) s a ok).mpr
      ((feasible_iff ok).mp (h _ (in_base.mpr ⟨v,b⟩)))
  intro h us m
  have a := (in_base.mp m).1
  have t := valid_glue a
  exact (feasible_iff t).mpr (h _ t ⟨p,List.mem_cons_self,us,rfl,a⟩)

theorem test_cert :
    test z p D = true ↔ ∃ c : Certificate, c.check (bases z p) D = true :=
  test_iff.trans (certificate_iff z p D).symm

theorem small_counter (h : test z p D = false) :
    ∃ us, domain z p us ∧ SmallRows (D+1) us ∧
      (glue us).length < (p.marks.length+1) * width 9 (D+1) ∧
      WordOK (glue us) ∧ ¬ Solo (glue us) D := by
  apply Classical.byContradiction
  intro no
  have pass : test z p D = true := by
    apply List.all_eq_true.mpr
    intro us m
    obtain ⟨v,b⟩ := in_base.mp m
    obtain ⟨_,g,_⟩ := Domains.parts v
    have l := g.size
    have cut : (glue us).length < (p.marks.length+1) * width 9 (D+1) := by
      rw [← l]
      exact small_length b (by intro e; simp [e] at l)
    exact (feasible_iff (valid_glue v)).mpr
      (Classical.byContradiction fun t => no ⟨_,v,b,cut,valid_glue v,t⟩)
  rw [h] at pass
  contradiction

end Audit592.Coord.Short
#print axioms Audit592.Coord.Short.test_cert
#print axioms Audit592.Coord.Short.small_counter
