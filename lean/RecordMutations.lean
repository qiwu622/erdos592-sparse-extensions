import RecordColour

/-!
四个三点反例。用有限初段的可计算判据检查严格更新，并证明判据与
RecordGap.Update 完全一致。每个反例只删除一个条件，保留开区间。
-/
namespace RecordGap.Mutations

inductive Omit where
  | sep | cap | update | gap
  deriving DecidableEq

def up (e : Nat → Nat) (x k : Nat) : Bool :=
  decide (x ≤ e k) && (List.range k).all (fun j => decide (e j < x ∨ e k < e j))

theorem up_ok (e : Nat → Nat) (x k : Nat) :
    up e x k = true ↔ Update (· < ·) e x k := by
  simp only [up,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,Update]
  constructor
  · rintro ⟨h,q⟩
    refine ⟨Nat.not_lt.mpr h,?_⟩
    intro i hi le
    exact (q i hi).resolve_left le
  rintro ⟨h,q⟩
  refine ⟨Nat.not_lt.mp h,?_⟩
  intro i hi
  by_cases l : e i < x
  · exact .inl l
  exact .inr (q i hi l)

def edge (m : Omit) (e c f g : Nat → Nat) (x y : Nat) : Prop :=
  (m = .sep ∨ mark f g x < f y) ∧
  (m = .cap ∨ stop f g c y < stop f g c x) ∧
  ∃ k, f y < k ∧ k < mark f g y ∧ (m = .update ∨ Update (· < ·) e x k) ∧
    (m = .gap ∨ ∀ j, k < j → j ≤ stop f g c y → ¬ Update (· < ·) e x j)

def check (m : Omit) (e c f g : Nat → Nat) (x y k : Nat) : Bool :=
  decide ((m = .sep ∨ mark f g x < f y) ∧ (m = .cap ∨ stop f g c y < stop f g c x) ∧
    f y < k ∧ k < mark f g y ∧ (m = .update ∨ up e x k = true) ∧
    (m = .gap ∨ (List.range (stop f g c y+1)).all
       (fun j => decide (j ≤ k ∨ up e x j ≠ true)) = true))

theorem check_ok {m e c f g x y k} (h : check m e c f g x y k = true) :
    edge m e c f g x y := by
  unfold check at h
  obtain ⟨a,b,l,t,u,s⟩ := of_decide_eq_true h
  refine ⟨a,b,k,l,t,u.imp_right (up_ok e x k).mp,?_⟩
  apply s.imp_right
  intro z j hj ij bad
  have q := List.all_eq_true.mp z j (List.mem_range.mpr (Nat.lt_succ_of_le ij))
  exact (of_decide_eq_true q).elim (Nat.not_le.mpr hj) (fun ne => ne ((up_ok e x j).mpr bad))

structure Data where
  list : List Nat
  ids : List Nat
  layer : List Nat
  level : List Nat
  x : Nat
  y : Nat
  z : Nat
  i : Nat
  j : Nat
  k : Nat

def table (v : List Nat) (i : Nat) : Nat := v[i]?.getD 0
def test (m : Omit) (d : Data) : Bool :=
  let e := table d.list
  let c := table d.ids
  let f := table d.layer
  let g := table d.level
  decide (d.x < d.y ∧ d.y < d.z ∧ f d.x ≤ f d.y ∧ f d.y ≤ f d.z ∧
     e (c d.x) = d.x ∧ e (c d.y) = d.y ∧ e (c d.z) = d.z) &&
  check m e c f g d.x d.y d.i && check m e c f g d.x d.z d.j && check m e c f g d.y d.z d.k

def sample : Omit → Data
  | .sep => ⟨[2,1,1,1,0],[4,1,0],[0,0,0],[0,2,2],0,1,2,1,1,1⟩
  | .cap => ⟨[3,3,1,3,3,2,3,3,3,0],[9,2,5,0],[0,0,1,4],[0,0,2,6],0,2,3,2,9,5⟩
  | .update => ⟨[3,1,1,1,2,2,2,2,0],[8,1,4,0],[0,0,1,4],[0,0,2,2],0,2,3,2,5,5⟩
  | .gap => ⟨[3,3,2,2,2,2,1,1,1,1,1,0],[11,6,2,0],[0,1,5,5],[0,3,2,0],0,1,2,2,6,6⟩

theorem counterexamples (m : Omit) :
    ∃ e c f g x y z, x < y ∧ y < z ∧ f x ≤ f y ∧ f y ≤ f z ∧
      e (c x) = x ∧ e (c y) = y ∧ e (c z) = z ∧
      edge m e c f g x y ∧ edge m e c f g x z ∧ edge m e c f g y z ∧
      ¬ (Blue (· < ·) e c f g x y ∧ Blue (· < ·) e c f g x z ∧ Blue (· < ·) e c f g y z) := by
  have h : test m (sample m) = true := by cases m <;> decide +kernel
  simp only [test, Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨a,b,d,t,p,q,s⟩,u⟩,v⟩,w⟩ := h
  exact ⟨_,_,_,_,_,_,_,a,b,d,t,p,q,s,check_ok u,check_ok v,check_ok w,
    fun tri => triangle tri.1 tri.2.1 tri.2.2⟩
end RecordGap.Mutations
#print axioms RecordGap.Mutations.counterexamples
