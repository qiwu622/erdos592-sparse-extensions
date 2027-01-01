import Std

/-! 有限交织的三路实现。跨路比较由同一个矩阵给出。
局部证书只依赖 Std，不调用外部判定器。 -/
namespace PackTriangle

abbrev Path (n : Nat) := Fin n → Nat
def Ordered {n : Nat} (x : Path n) := ∀ i j, i < j → x i < x j
def Disjoint {n : Nat} (x y : Path n) := ∀ i j, x i ≠ y j
def Same {n : Nat} (x y u v : Path n) := ∀ i j, x i < y j ↔ u i < v j
def Realizable {n : Nat} (x y : Path n) :=
  ∃ a b c : Path n, Ordered a ∧ Ordered b ∧ Ordered c ∧
    Disjoint a b ∧ Disjoint a c ∧ Disjoint b c ∧
    Same x y a b ∧ Same x y a c ∧ Same x y b c

def Cycle {n : Nat} (x y : Path n) :=
  ∃ i j k, (x i < y j ∧ x j < y k ∧ y k < x i) ∨
    (y j < x i ∧ y k < x j ∧ x i < y k)

variable {n : Nat} {x y : Path n}

theorem excludes (h : Realizable x y) : ¬ Cycle x y := by
  obtain ⟨a,b,c,_,_,_,d,e,f,p,q,r⟩ := h
  rintro ⟨i,j,k,t|t⟩
  · have u := (p i j).mp t.1
    have v := (r j k).mp t.2.1
    have w := (q i k).mpr (Nat.lt_trans u v)
    exact Nat.lt_asymm w t.2.2
  have u : ¬ a i < b j := fun s => Nat.lt_asymm ((p i j).mpr s) t.1
  have v : ¬ b j < c k := fun s => Nat.lt_asymm ((r j k).mpr s) t.2.1
  have w := (q i k).mp t.2.2
  omega

inductive Lane where
  | first | middle | last
  deriving DecidableEq

abbrev Node (n : Nat) := Lane × Fin n

def Before (x y : Path n) (a b : Node n) : Prop :=
  match a.1,b.1 with
  | .first,.first | .middle,.middle | .last,.last => a.2 < b.2
  | .first,.middle | .first,.last | .middle,.last => x a.2 < y b.2
  | .middle,.first | .last,.first | .last,.middle => y a.2 < x b.2

theorem strict (x y : Path n) (u : Node n) : ¬ Before x y u u := by
  rcases u with ⟨a,i⟩
  cases a <;> exact Fin.lt_irrefl i

theorem trans (ox : Ordered x) (oy : Ordered y) (d : Disjoint x y)
    (h : ¬ Cycle x y) {u v w : Node n} :
    Before x y u v → Before x y v w → Before x y u w := by
  have back (i j : Fin n) (lt : x i < x j) : i < j := by
    have := ox j i
    by_cases eq : i = j
    · subst j; omega
    omega
  have back' (i j : Fin n) (lt : y i < y j) : i < j := by
    have := oy j i
    by_cases eq : i = j
    · subst j; omega
    omega
  rcases u with ⟨a,i⟩
  rcases v with ⟨b,j⟩
  rcases w with ⟨c,k⟩
  cases a <;> cases b <;> cases c <;> simp only [Before] <;> intro p q
  · exact Fin.lt_trans p q
  · exact Nat.lt_trans (ox i j p) q
  · exact Nat.lt_trans (ox i j p) q
  · exact back i k (Nat.lt_trans p q)
  · exact Nat.lt_trans p (oy j k q)
  · have no : ¬ ((x i < y j ∧ x j < y k ∧ y k < x i) ∨ (y j < x i ∧ y k < x j ∧ x i < y k)) := fun z => h ⟨i,j,k,z⟩
    have := d i k
    have := d k i
    omega
  · exact back i k (Nat.lt_trans p q)
  · have no : ¬ ((x i < y k ∧ x k < y j ∧ y j < x i) ∨ (y k < x i ∧ y j < x k ∧ x i < y j)) := fun z => h ⟨i,k,j,z⟩
    have := d i k
    have := d k i
    omega
  · exact Nat.lt_trans p (oy j k q)
  · exact Nat.lt_trans p (ox j k q)
  · exact back' i k (Nat.lt_trans p q)
  · have no : ¬ ((x j < y i ∧ x i < y k ∧ y k < x j) ∨ (y i < x j ∧ y k < x i ∧ x j < y k)) := fun z => h ⟨j,i,k,z⟩
    have := d i k
    have := d k i
    omega
  · exact Nat.lt_trans (oy i j p) q
  · exact Fin.lt_trans p q
  · exact Nat.lt_trans (ox i j p) q
  · have no : ¬ ((x k < y i ∧ x i < y j ∧ y j < x k) ∨ (y i < x k ∧ y j < x i ∧ x k < y j)) := fun z => h ⟨k,i,j,z⟩
    have := d i k
    have := d k i
    omega
  · exact back i k (Nat.lt_trans p q)
  · exact Nat.lt_trans p (oy j k q)
  · exact Nat.lt_trans p (ox j k q)
  · have no : ¬ ((x j < y k ∧ x k < y i ∧ y i < x j) ∨ (y k < x j ∧ y i < x k ∧ x j < y i)) := fun z => h ⟨j,k,i,z⟩
    have := d i k
    have := d k i
    omega
  · exact back' i k (Nat.lt_trans p q)
  · have no : ¬ ((x k < y j ∧ x j < y i ∧ y i < x k) ∨ (y j < x k ∧ y i < x j ∧ x k < y i)) := fun z => h ⟨k,j,i,z⟩
    have := d i k
    have := d k i
    omega
  · exact Nat.lt_trans p (ox j k q)
  · exact back' i k (Nat.lt_trans p q)
  · exact Nat.lt_trans (oy i j p) q
  · exact Nat.lt_trans (oy i j p) q
  · exact Fin.lt_trans p q

section
variable {V : Type} (R : V → V → Prop)
open Classical in
noncomputable def rank (l : List V) (a : V) : Nat :=
  (l.filter fun b => decide (R b a)).length

open Classical in
theorem rank_lt (ir : ∀ a, ¬ R a a) (tr : ∀ {a b c}, R a b → R b c → R a c)
    {a b : V} (p : R a b) (l : List V) (mem : a ∈ l) : rank R l a < rank R l b := by
  have aux (s : List V) : rank R s a ≤ rank R s b ∧ (a ∈ s → rank R s a < rank R s b) := by
    induction s with
    | nil => simp [rank]
    | cons x s ih =>
      simp only [rank,List.filter_cons,List.mem_cons] at *
      by_cases hx : R x a
      · have hy := tr hx p
        have ne : a ≠ x := fun e => ir a (e ▸ hx)
        simp only [hx,hy,decide_true,ite_true,List.length_cons,ne,false_or]
        exact ⟨Nat.succ_le_succ ih.1,fun z => Nat.succ_lt_succ (ih.2 z)⟩
      by_cases hy : R x b
      · simp only [hx,hy,decide_false,decide_true,Bool.false_eq_true,ite_false,ite_true,List.length_cons]
        omega
      have ne : a ≠ x := fun e => hy (e ▸ p)
      simp only [hx,hy,decide_false,Bool.false_eq_true,ite_false,ne,false_or]
      exact ih
  exact (aux l).2 mem
end

theorem realizes (ox : Ordered x) (oy : Ordered y) (d : Disjoint x y)
    (h : ¬ Cycle x y) : Realizable x y := by
  let l := [Lane.first,Lane.middle,Lane.last].flatMap (fun a => (List.finRange n).map (fun i => (a,i)))
  have mem (u : Node n) : u ∈ l := by
    rcases u with ⟨a,i⟩
    apply List.mem_flatMap.mpr
    exact ⟨a,by cases a <;> simp,List.mem_map.mpr ⟨i,by simp,rfl⟩⟩
  let r := rank (Before x y) l
  have lt {u v : Node n} (p : Before x y u v) : r u < r v :=
    rank_lt _ (strict x y) (trans ox oy d h) p l (mem u)
  have pair (a b : Lane) (p : ∀ i j, x i < y j → Before x y (a,i) (b,j))
      (q : ∀ i j, y j < x i → Before x y (b,j) (a,i)) :
      Disjoint (fun i => r (a,i)) (fun j => r (b,j)) ∧ Same x y (fun i => r (a,i)) (fun j => r (b,j)) := by
    have t (i j : Fin n) (u : x i < y j) : r (a,i) < r (b,j) := lt (p i j u)
    have z (i j : Fin n) (u : y j < x i) : r (b,j) < r (a,i) := lt (q i j u)
    constructor
    · intro i j
      have := d i j
      have := t i j
      have := z i j
      change r (a,i) ≠ r (b,j)
      omega
    intro i j
    change x i < y j ↔ r (a,i) < r (b,j)
    refine ⟨t i j,?_⟩
    have := d i j
    have := z i j
    omega
  have ab := pair .first .middle (fun _ _ => id) (fun _ _ => id)
  have ac := pair .first .last (fun _ _ => id) (fun _ _ => id)
  have bc := pair .middle .last (fun _ _ => id) (fun _ _ => id)
  exact ⟨fun i => r (.first,i),fun i => r (.middle,i),fun i => r (.last,i),
    fun _ _ t => lt t,fun _ _ t => lt t,fun _ _ t => lt t,
    ab.1,ac.1,bc.1,ab.2,ac.2,bc.2⟩

theorem criterion (ox : Ordered x) (oy : Ordered y) (d : Disjoint x y) :
    Realizable x y ↔ ¬ Cycle x y := ⟨excludes,realizes ox oy d⟩
end PackTriangle
#print axioms PackTriangle.criterion
