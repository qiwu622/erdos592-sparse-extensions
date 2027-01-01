import BudgetObstructions

/-!
两个时段内的上界。早期上界到观察时刻仍然最小，截止时刻前出现了严格改进。
若第三边存在，它给出的改进必在第一条边的禁止时段内。
-/
namespace BudgetPivot
open RecordGap BudgetObstructions
universe u
variable {X : Type u} {r : X → X → Prop} {e : Nat → X} {c f p g : X → Nat} {S : X → Prop}

def Edge (r : X → X → Prop) (e : Nat → X) (c f p g : X → Nat) (x y : X) :=
  f x < f y ∧ c y < p x ∧ c y < g x ∧
  ∃ i ≤ f y, ∃ k ≤ c y, (¬ r (e k) x) ∧ r (e k) (e i) ∧
    ∀ j ≤ f y + p y, (¬ r (e j) x) → ¬ r (e j) (e i)

theorem triangle (o : OrderData r) {x y z}
    (a : Edge r e c f p g x y) (b : Edge r e c f p g x z) (d : Edge r e c f p g y z) : False := by
  obtain ⟨_,_,_,i,m,_,_,h,l,q⟩ := a
  obtain ⟨_,_,_,_,_,k,s,u,v,w⟩ := b
  have iy : ¬ r (e i) x := fun lt => h (o.trans l lt)
  have cy := d.2.1
  have sep := d.1
  have lhs := q k (by omega) u
  have rhs := w i (by omega) iy
  rcases o.total (e i) (e k) with lt|eq|lt
  · exact rhs (o.trans lt v)
  · exact rhs (eq.symm ▸ v)
  exact lhs lt

/-- 右侧只需要层号和商块编号同时固定的一串点，实际编号可任意大。 -/
def Targets (c f p : X → Nat) (S : X → Prop) :=
  ∀ n, ∃ l > n, ∃ d, ∀ m, ∃ y, S y ∧ f y = l ∧ p y = d ∧ m < c y

theorem hits (o : OrderData r) (mono : ∀ x, S x → ∀ y, S y → r x y → f x ≤ f y)
    (enum : ∀ x, S x → ∀ y, ¬ r x y → ∃ j, e j = y)
    (targets : Targets c f p S)
    (source : ∃ u, S u ∧ Escaping r (fun x => min (g x) (p x)) (fun x => S x ∧ r x u)) :
    ∃ x, S x ∧ ∃ y, S y ∧ r x y ∧ Edge r e c f p g x y := by
  classical
  obtain ⟨u,su,v,m,line,sep⟩ := source
  let Upper a := ∀ i j, ¬ r a (v i j)
  have ub : Upper u := fun i j => o.asymm (m i j).1.2
  obtain ⟨t,top,leastT⟩ := least (P:=Upper) o.wf ⟨u,ub⟩
  obtain ⟨i,eq⟩ := enum u su t (fun h => leastT u h ub)
  obtain ⟨l,hl,d,right⟩ := targets (i + f u)
  have near (n : Nat) : ∃ a, ∀ j < n, r (e j) t → r (e j) (v a 0) := by
    induction n with
    | zero => exact ⟨0,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ n ih =>
      obtain ⟨a,old⟩ := ih
      by_cases s : r (e n) t
      · have past : ∃ b k, r (e n) (v b k) := Classical.byContradiction fun no =>
          leastT _ s (fun b k h => no ⟨b,k,h⟩)
        obtain ⟨b,k,h⟩ := past
        refine ⟨a+b+1,?_⟩
        intro j jn w
        by_cases q : j=n
        · subst j; exact o.trans h (sep b _ (by omega) k 0)
        exact o.trans (old j (by omega) w) (sep a _ (by omega) 0 0)
      exact ⟨a,fun j jn w => old j (by have ne : j ≠ n := fun e => s (e ▸ w); omega) w⟩
  obtain ⟨a,cut⟩ := near (l+d+1)
  let b := v (a+1) 0
  obtain ⟨k,ek⟩ := enum u su b (o.asymm (m (a+1) 0).1.2)
  obtain ⟨y,sy,fy,py,ky⟩ := right k
  let x := v a (c y+1)
  have sx : S x := (m a (c y+1)).1.1
  have fx : f x < f y :=
    Nat.lt_of_le_of_lt (mono _ sx u su (m a (c y+1)).1.2) (by omega)
  have xy : r x y := by
    rcases o.total x y with lt|q|lt
    · exact lt
    · exact (Nat.ne_of_lt fx (congrArg f q)).elim
    exact (Nat.not_le_of_lt fx (mono _ sy _ sx lt)).elim
  have xb : r x b := sep a _ (Nat.lt_succ_self _) _ _
  have bt : r b t := by
    rcases o.total b t with lt|q|lt
    · exact lt
    · exact (top (a+1) 1 (q ▸ (show r b (v (a+1) 1) from line _ _ _ (by decide)))).elim
    exact (top (a+1) 0 lt).elim
  have budget : a+(c y+1) < min (g x) (p x) := (m a (c y+1)).2
  refine ⟨x,sx,y,sy,xy,fx,by omega,by omega,i,by omega,k,by omega,?_,?_,?_⟩
  · rw [ek]; exact o.asymm xb
  · rw [ek,eq]; exact bt
  intro j hj non lt
  rw [eq] at lt
  exact non (o.trans (cut j (by omega) lt) (line a 0 _ (Nat.succ_pos _)))

end BudgetPivot
#print axioms BudgetPivot.triangle
#print axioms BudgetPivot.hits
