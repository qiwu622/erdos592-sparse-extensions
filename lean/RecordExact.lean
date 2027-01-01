import RecordGap

/-!
延迟更新判据的逆向。允许枚举重复，也不要求 code 在集合外是右逆。
对每个能任意延迟的时刻 k，枚举值 e k 以下的已枚举界都可被同一行越过。
-/
namespace RecordGap
universe u
variable {X : Type u} {r : X → X → Prop} {S : X → Prop}
variable {e : Nat → X} {code : X → Nat}

def Stable (r : X → X → Prop) (e : Nat → X) (code : X → Nat)
    (S : X → Prop) (k : Nat) :=
  ∀ b : Nat, ∃ x, S x ∧ b < code x ∧ Update r e x k ∧
    ∀ j, k < j → j ≤ b → ¬ Update r e x j

theorem escape_seen (o : OrderData r) {k j b : Nat} {x : X}
    (ok : Update r e x k) (wait : ∀ i, k < i → i ≤ b → ¬ Update r e x i)
    (early : j ≤ b) (lt : r (e j) (e k)) : r (e j) x := by
  by_cases h : r (e j) x
  · exact h
  obtain ⟨i,⟨u,v⟩,first⟩ := least
    (P:=fun i => ¬ r (e i) x ∧ r (e i) (e k)) Nat.lt_wfRel.wf ⟨j,h,lt⟩
  have le : i ≤ j := Nat.le_of_not_gt fun gt => first j gt ⟨h,lt⟩
  have ki : k < i := by
    rcases Nat.lt_trichotomy i k with small|eq|big
    · exact (o.asymm v (ok.2 i small u)).elim
    · subst i; exact (o.asymm v v).elim
    exact big
  apply False.elim
  apply wait i ki (Nat.le_trans le early)
  refine ⟨u,?_⟩
  intro l li no
  rcases o.total (e i) (e l) with il|eq|li'
  · exact il
  · exact (first l li ⟨no,eq ▸ v⟩).elim
  exact (first l li ⟨no,o.trans li' v⟩).elim

theorem Stable.between (o : OrderData r) {k : Nat}
    (s : Stable r e code S k) {j : Nat} (lt : r (e j) (e k)) :
    ∃ x, S x ∧ r (e j) x ∧ r x (e k) := by
  obtain ⟨x,hx,big,u,no⟩ := s (j+code (e k))
  refine ⟨x,hx,escape_seen o u no (by omega) lt,?_⟩
  rcases o.total x (e k) with t|eq|t
  · exact t
  · rw [eq] at big; omega
  exact (u.1 t).elim

theorem Stable.fresh {k : Nat} (s : Stable r e code S k)
    (o : OrderData r) (j : Nat) (lt : j < k) : e j ≠ e k := by
  obtain ⟨x,_,_,h,_⟩ := s 0
  intro eq
  have no : ¬ r (e j) x := by rw [eq]; exact h.1
  have t := h.2 j lt no
  rw [eq] at t
  exact o.asymm t t

theorem nat_chain {v : Nat → X} (o : OrderData r)
    (step : ∀ i, r (v i) (v (i+1))) (i j : Nat) (lt : i < j) : r (v i) (v j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : i = j
    · subst i; exact step j
    exact o.trans (ih (by omega)) (step j)

theorem Supply.chain (o : OrderData r) (s : Supply r e code S) :
    ∃ k : Nat → Nat, (∀ i, Stable r e code S (k i)) ∧
      ∀ i j, i < j → r (e (k i)) (e (k j)) := by
  have pick (n : Nat) : ∃ k > n, Stable r e code S k ∧
      ∀ l > n, Stable r e code S l → ¬ r (e l) (e k) := by
    obtain ⟨k,hk,h⟩ := s n
    obtain ⟨_,⟨j,gt,v,rfl⟩,min⟩ := least
      (P:=fun x => ∃ i > n, Stable r e code S i ∧ e i = x)
      o.wf ⟨e k,k,hk,h,rfl⟩
    exact ⟨j,gt,v,fun l t p lt => min _ lt ⟨l,t,p,rfl⟩⟩
  let f := fun n => Classical.choose (pick n)
  have spec (n) : n < f n ∧ Stable r e code S (f n) ∧
      ∀ l > n, Stable r e code S l → ¬ r (e l) (e (f n)) :=
    Classical.choose_spec (pick n)
  let a : Nat → Nat := Nat.rec 0 (fun _ n => f n)
  refine ⟨fun i => f (a i),fun i => (spec _).2.1,nat_chain o ?_⟩
  intro i
  let n := a i
  change r (e (f n)) (e (f (f n)))
  have u := spec n
  have v := spec (f n)
  rcases o.total (e (f n)) (e (f (f n))) with p|p|p
  · exact p
  · exact (v.2.1.fresh o _ v.1 p).elim
  exact (u.2.2 _ (Nat.lt_trans u.1 v.1) v.2.1 p).elim

theorem Supply.grid (o : OrderData r) (s : Supply r e code S)
    (right : ∀ x, S x → e (code x) = x) : Grid r S := by
  obtain ⟨k,stable,chain⟩ := s.chain o
  let A := fun i x => S x ∧ r (e (k i)) x ∧ r x (e (k (i+1)))
  have start (i) : ∃ x, A i x := (stable (i+1)).between o (chain i _ (by omega))
  have next (i) (x : {x // A i x}) : ∃ y : {x // A i x}, r x.val y.val := by
    have eq := right x.val x.property.1
    have lt : r (e (code x.val)) (e (k (i+1))) := by rw [eq]; exact x.property.2.2
    obtain ⟨y,m,xy,t⟩ := (stable (i+1)).between o lt
    rw [eq] at xy
    exact ⟨⟨y,m,o.trans x.property.2.1 xy,t⟩,xy⟩
  let v (i) : Nat → {x // A i x} := Nat.rec
    ⟨Classical.choose (start i),Classical.choose_spec (start i)⟩
    (fun _ x => Classical.choose (next i x))
  refine ⟨fun i j => (v i j).val,fun i j => (v i j).property.1,?_,?_⟩
  · intro i
    exact nat_chain o (fun j => Classical.choose_spec (next i (v i j)))
  intro i l il j h
  have r₁ := (v i j).property.2.2
  have r₂ := (v l h).property.2.1
  by_cases e' : i+1=l
  · rw [e'] at r₁
    exact o.trans r₁ r₂
  exact o.trans r₁ (o.trans (chain (i+1) l (by omega)) r₂)

theorem supply_iff_grid (o : OrderData r)
    (hit : ∀ x, S x → ∀ y, ¬ r x y → ∃ j, e j = y)
    (right : ∀ x, S x → e (code x) = x) : Supply r e code S ↔ Grid r S :=
  ⟨fun s => s.grid o right,fun h => supply o h hit right⟩
end RecordGap
#print axioms RecordGap.Supply.grid
#print axioms RecordGap.supply_iff_grid
