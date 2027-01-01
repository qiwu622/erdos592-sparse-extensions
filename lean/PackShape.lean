import PackCount
import PackRank

/-! 交织型带有共同前缀长度。递归记号 under 表示两条路径有一个共同首项。 -/
namespace PackFinite
open PackTriangle
variable {n : Nat} {b : Bool}
inductive Shape : Nat → Type where
  | fork {n : Nat} : Square (n+1) → Shape (n+1)
  | under {n : Nat} : Shape n → Shape (n+1)

def Allowed (b : Bool) : {n : Nat} → Shape n → Prop
  | _, .fork M => Good b M
  | _, .under p => Allowed b p

def total (b : Bool) : Nat → Nat
  | 0 => 0
  | n+1 => total b n + term b n

theorem count_shapes (b n) : Size (Allowed (n:=n) b) (total b n) := by
  induction n with
  | zero => exact Size.empty (fun x => by cases x)
  | succ n ih =>
    let U (p : Shape (n+1)) := ∃ q, Allowed b q ∧ Shape.under q = p
    let F (p : Shape (n+1)) := ∃ M, Good b M ∧ Shape.fork M = p
    have u : Size U (total b n) := ih.map Shape.under (fun _ _ h => by cases h; rfl)
      (fun p hp => ⟨p,hp,rfl⟩) (fun _ => id)
    have f : Size F (term b n) := (term_count b n).map Shape.fork
      (fun _ _ h => by cases h; rfl) (fun p hp => ⟨p,hp,rfl⟩) (fun _ => id)
    rw [total]
    apply (u.sum f (by rintro _ ⟨p,h,rfl⟩ ⟨M,_,e⟩; cases e)).congr
    intro p
    constructor
    · rintro (⟨q,h,rfl⟩|⟨M,h,rfl⟩) <;> exact h
    cases p with
    | fork M => exact fun h => .inr ⟨M,h,rfl⟩
    | under q => exact fun h => .inl ⟨q,h,rfl⟩

def matrix (x y : Path n) : Square n := fun i j => decide (x i < y j)
theorem mat_lt {x y : Path n} {i j} : matrix x y i j = true ↔ x i < y j := decide_eq_true_iff
theorem mat_gt {x y : Path n} (d : Disjoint x y) {i j} :
    matrix x y i j = false ↔ y j < x i := by
  have := d i j
  simp only [matrix,decide_eq_false_iff_not]
  omega
theorem ordered_reflect {x : Path n} (o : Ordered x) (i j) : x i < x j ↔ i < j := by
  refine ⟨fun h => ?_,o i j⟩
  have ne : i ≠ j := fun e => Nat.ne_of_lt h (congrArg x e)
  have no : ¬ j < i := fun s => Nat.lt_asymm h (o _ _ s)
  omega

theorem stair_mat {x y : Path n} (p : Ordered x) (q : Ordered y) : Stair (matrix x y) := by
  intro i j k l h t e
  apply mat_lt.mpr
  have u := mat_lt.mp e
  have := (ordered_reflect p i k)
  have := (ordered_reflect q l j)
  omega
theorem mat_same {x y z w : Path n} :
    matrix x y = matrix z w ↔ Same x y z w := by
  constructor
  · intro h i j
    rw [← mat_lt,← mat_lt,h]
  intro h
  funext i j
  exact decide_eq_decide.mpr (h i j)

theorem noncycle {x y : Path n} (d : Disjoint x y) :
    Coherent (matrix x y) ↔ ¬ Cycle x y := by
  constructor
  · rintro c ⟨i,j,k,t|t⟩
    · have a := mat_lt.mpr t.1
      have b := mat_lt.mpr t.2.1
      exact Nat.lt_asymm (mat_lt.mp ((c _ _ _ (a.trans b.symm)).trans a)) t.2.2
    have a := (mat_gt d).mpr t.1
    have b := (mat_gt d).mpr t.2.1
    exact Nat.lt_asymm ((mat_gt d).mp ((c _ _ _ (a.trans b.symm)).trans a)) t.2.2
  intro h i j k e
  cases f : matrix x y i j <;> cases g : matrix x y i k
  · rfl
  · exact False.elim (h ⟨i,j,k,.inr ⟨(mat_gt d).mp f,(mat_gt d).mp (e.symm.trans f),mat_lt.mp g⟩⟩)
  · exact False.elim (h ⟨i,j,k,.inl ⟨mat_lt.mp f,mat_lt.mp (e.symm.trans f),(mat_gt d).mp g⟩⟩)
  rfl

def Fits : {n : Nat} → Shape n → Path n → Path n → Prop
  | _, .fork M,x,y => Ordered x ∧ Ordered y ∧ Disjoint x y ∧ matrix x y = M ∧ x 0 < y 0
  | _, .under p,x,y => Ordered x ∧ Ordered y ∧ x 0 = y 0 ∧ Fits p (tl x) (tl y)

theorem Fits.base {p : Shape n} {x y} (h : Fits p x y) :
    Ordered x ∧ Ordered y ∧ Lex x y := by
  induction p with
  | fork M =>
    rw [Fits] at h
    exact ⟨h.1,h.2.1,by rw [Lex]; exact .inl h.2.2.2.2⟩
  | under p ih =>
    rw [Fits] at h
    rw [Lex]
    exact ⟨h.1,h.2.1,.inr ⟨h.2.2.1,(ih h.2.2.2).2.2⟩⟩

theorem Fits.unique {p q : Shape n} {x y} (h : Fits p x y) (k : Fits q x y) : p = q := by
  induction p with
  | fork M =>
    rw [Fits] at h
    cases q with
    | fork N =>
      rw [Fits] at k
      exact congrArg Shape.fork (h.2.2.2.1.symm.trans k.2.2.2.1)
    | under q =>
      rw [Fits] at k
      exact (Nat.ne_of_lt h.2.2.2.2 k.2.2.1).elim
  | under p ih =>
    rw [Fits] at h
    cases q with
    | fork N =>
      rw [Fits] at k
      exact (Nat.ne_of_lt k.2.2.2.2 h.2.2.1).elim
    | under q =>
      rw [Fits] at k
      exact congrArg Shape.under (ih h.2.2.2 k.2.2.2)

end PackFinite
#print axioms PackFinite.count_shapes
#print axioms PackFinite.noncycle
