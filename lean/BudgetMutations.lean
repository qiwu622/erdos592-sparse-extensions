import BudgetUpdates
import RecordMutations

/-!
三个只删一项的反例保留单调层号。第四个反例说明抽象层号无单调性时
不能同时删去层序检验。对于真的单调层号，非严格层序检验本来就自动成立。
-/
namespace BudgetPivot.Mutations
open RecordGap
open RecordGap.Mutations (up up_ok table)

inductive Omit where
  | bound | silence | later | order
  deriving DecidableEq

def relaxed (m : Omit) (e c f p g : Nat → Nat) (x y : Nat) :=
  (m = .order ∨ f x < f y) ∧ (m = .bound ∨ c y < p x) ∧ c y < g x ∧
  (∃ i ≤ f y, ¬ e i < x) ∧
  (m = .silence ∨ ∀ j, f y < j → j ≤ f y+p y → ¬ Update (· < ·) e x j) ∧
  (m = .later ∨ ∃ k, f y+p y < k ∧ k ≤ c y ∧ Update (· < ·) e x k)

def check (m : Omit) (e c f p g : Nat → Nat) (x y i k : Nat) : Bool :=
  decide ((m = .order ∨ f x < f y) ∧ (m = .bound ∨ c y < p x) ∧ c y < g x ∧
    i ≤ f y ∧ ¬ e i < x ∧
    (m = .silence ∨ (List.range (f y+p y+1)).all (fun j => decide (j ≤ f y ∨ up e x j ≠ true)) = true) ∧
    (m = .later ∨ f y+p y < k ∧ k ≤ c y ∧ up e x k = true))

theorem check_ok {m : Omit} {e c f p g : Nat → Nat} {x y i k : Nat}
    (h : check m e c f p g x y i k = true) : relaxed m e c f p g x y := by
  obtain ⟨a,b,d,l,ix,s,r⟩ := of_decide_eq_true h
  refine ⟨a,b,d,⟨i,l,ix⟩,s.imp_right ?_,r.imp_right ?_⟩
  · intro u j fj jh w
    have q := List.all_eq_true.mp u j (List.mem_range.mpr (Nat.lt_succ_of_le jh))
    exact (of_decide_eq_true q).elim (Nat.not_le.mpr fj) (fun ne => ne ((up_ok e x j).mpr w))
  exact fun v => ⟨k,v.1,v.2.1,(up_ok _ _ _).mp v.2.2⟩

structure Data where
  e : List Nat
  c : List Nat
  f : List Nat
  p : List Nat
  y : Nat
  z : Nat
  a : Nat
  b : Nat
  d : Nat
  k : Nat
  l : Nat
  n : Nat

def test (m : Omit) (v : Data) : Bool :=
  let e := table v.e
  let c := table v.c
  let f := table v.f
  let p := table v.p
  let ok := check m e c f p (fun _ => 10)
  decide (0 < v.y ∧ v.y < v.z ∧ (m = .order ∨ f 0 ≤ f v.y ∧ f v.y ≤ f v.z) ∧
    e (c 0) = 0 ∧ e (c v.y) = v.y ∧ e (c v.z) = v.z) &&
    ok 0 v.y v.a v.k && ok 0 v.z v.b v.l && ok v.y v.z v.d v.n

def data : Omit → Data
  | .bound => ⟨[3,3,3,0,1,2],[3,4,5],[0,1,2],[0,0,0],1,2,0,0,0,3,3,4⟩
  | .silence => ⟨[4,4,4,3,2,4,4,0,1],[7,8,4],[0,1,2],[9,5,0],1,2,0,0,0,7,3,3⟩
  | .later => ⟨[0,1,2],[0,1,2],[0,1,2],[3,3,3],1,2,0,0,1,0,0,0⟩
  | .order => ⟨[4,1,3,4,4,0,2],[5,1,6,2,0],[0,0,1,0,0],[7,0,3,0,0],2,3,1,0,0,5,1,2⟩

theorem counterexamples (m : Omit) :
    ∃ e c f p g y z, 0 < y ∧ y < z ∧ (m = .order ∨ f 0 ≤ f y ∧ f y ≤ f z) ∧
      e (c 0) = 0 ∧ e (c y) = y ∧ e (c z) = z ∧
      relaxed m e c f p g 0 y ∧ relaxed m e c f p g 0 z ∧ relaxed m e c f p g y z ∧
      ¬ (Edge (· < ·) e c f p g 0 y ∧ Edge (· < ·) e c f p g 0 z ∧ Edge (· < ·) e c f p g y z) := by
  have h : test m (data m) = true := by cases m <;> decide +kernel
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨a,b,d,l,p,q⟩,u⟩,v⟩,w⟩ := h
  have o : OrderData ((· < ·) : Nat → Nat → Prop) :=
    ⟨Nat.lt_wfRel.wf,fun x y => Nat.lt_asymm x y,fun x y => Nat.lt_trans x y,Nat.lt_trichotomy⟩
  exact ⟨_,_,_,_,_,_,_,a,b,d,l,p,q,check_ok u,check_ok v,check_ok w,
    fun s => triangle o s.1 s.2.1 s.2.2⟩
end BudgetPivot.Mutations
#print axioms BudgetPivot.Mutations.counterexamples
