import RecordColour

/-!
两种预算障碍。极限行使用原更新引理，把选点的编号下界换成同时满足预算下界。
后继行用第三个自然数标号，右端点固定后仍可提高左端点预算。
-/
namespace BudgetObstructions
open RecordGap
universe u
variable {X : Type u} {r : X → X → Prop} {S : X → Prop}
variable {e : Nat → X} {c f t z g : X → Nat}

def Escaping (r : X → X → Prop) (g : X → Nat) (S : X → Prop) :=
  ∃ v : Nat → Nat → X, (∀ i j, S (v i j) ∧ i+j < g (v i j)) ∧
    (∀ i j l, j < l → r (v i j) (v i l)) ∧
    ∀ i k, i < k → ∀ j l, r (v i j) (v k l)

theorem cap_box (w : Nat → Nat → Nat) (b : Nat) :
    ∃ d, ∀ i j, i+j ≤ b → w i j ≤ d := by
  have line (i n : Nat) : ∃ d, ∀ j ≤ n, w i j ≤ d := by
    induction n with
    | zero => exact ⟨w i 0,fun j h => by rw [Nat.eq_zero_of_le_zero h]; exact Nat.le_refl _⟩
    | succ n ih =>
      obtain ⟨d,h⟩ := ih
      refine ⟨d+w i (n+1),?_⟩
      intro j l
      by_cases t : j=n+1
      · subst j; omega
      have := h j (by omega); omega
  have all (n : Nat) : ∃ D, ∀ i ≤ n, ∀ j ≤ b, w i j ≤ D := by
    induction n with
    | zero =>
      obtain ⟨D,u⟩ := line 0 (b)
      exact ⟨D,fun i l => by rw [Nat.eq_zero_of_le_zero l]; exact u⟩
    | succ n old =>
      obtain ⟨D,u⟩ := old
      obtain ⟨M,v⟩ := line (n+1) (b)
      refine ⟨D+M,?_⟩
      intro i l j q
      by_cases e : i=n+1
      · subst i; have := v j q; omega
      have := u i (by omega) j q; omega
  obtain ⟨D,u⟩ := all (b)
  exact ⟨D,fun i j t => u i (by omega) j (by omega)⟩

theorem raise (o : OrderData r) (rows : Escaping r g S)
    (hit : ∀ x, S x → ∀ y, ¬ r x y → ∃ j, e j = y)
    (right : ∀ x, S x → e (c x) = x) :
    ∀ n, ∃ k > n, ∀ b, ∃ x, S x ∧ b < c x ∧ b < g x ∧ Update r e x k ∧
      ∀ j, k < j → j ≤ b → ¬ Update r e x j := by
  obtain ⟨v,mem,line,sep⟩ := rows
  let V x := ∃ i j, v i j = x
  have sub : ∀ x, V x → S x := by rintro _ ⟨i,j,rfl⟩; exact (mem i j).1
  have grid : Grid r V := ⟨v,fun i j => ⟨i,j,rfl⟩,line,sep⟩
  intro n
  obtain ⟨k,l,u⟩ := supply o grid (fun x h => hit x (sub x h)) (fun x h => right x (sub x h)) n
  refine ⟨k,l,?_⟩
  intro b
  obtain ⟨d,q⟩ := cap_box (fun i j => c (v i j)) b
  obtain ⟨_,⟨i,j,rfl⟩,big,a,z⟩ := u (b+d)
  have w := (mem i j).2
  have p : b < i+j := Nat.lt_of_not_ge fun h => by have := q i j h; omega
  exact ⟨_,(mem i j).1,by omega,Nat.lt_trans p w,a,fun t h r => z t h (by omega)⟩

def Delay (r : X → X → Prop) (e : Nat → X) (c f t g : X → Nat) (x y : X) :=
  Blue r e c f t x y ∧ c y < g x

theorem delay_hits (o : OrderData r) (mono : ∀ x, S x → ∀ y, S y → r x y → f x ≤ f y)
    (hit : ∀ x, S x → ∀ y, ¬ r x y → ∃ j, e j = y)
    (right : ∀ x, S x → e (c x) = x)
    (rich : ∀ n, ∃ i > n, ∀ m, ∃ j > m, Escaping r g (fun x => S x ∧ f x = i ∧ t x = j)) :
    ∃ x, S x ∧ ∃ y, S y ∧ r x y ∧ Delay r e c f t g x y := by
  obtain ⟨i,_,h⟩ := rich 0
  obtain ⟨j,_,left⟩ := h 0
  obtain ⟨l,il,w⟩ := rich (i+j)
  obtain ⟨k,lk,next⟩ := raise o left (fun x p => hit x p.1) (fun x p => right x p.1) l
  obtain ⟨m,km,v,mem,_,_⟩ := w k
  let y := v 0 0
  obtain ⟨sy,fy,ty⟩ := (mem 0 0).1
  change f y = l at fy
  change t y = m at ty
  obtain ⟨x,⟨sx,fx,tx⟩,large,big,u,no⟩ := next (stop f t c y)
  have ord : r x y := by
    rcases o.total x y with lt|eq|lt
    · exact lt
    · have := congrArg f eq; omega
    have := mono y sy x sx lt; omega
  refine ⟨x,sx,y,sy,ord,⟨?_,?_,k,?_,?_,u,no⟩,?_⟩
  · unfold mark; omega
  · exact Nat.lt_of_lt_of_le large (Nat.le_add_left _ _)
  · omega
  · unfold mark; omega
  exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) big

def Fence (c f t z g : X → Nat) (x y : X) :=
  f x < f y ∧ z y < t x ∧ t x < c y ∧ c y < z x ∧ c y < g x

theorem fence_tri {x y w} (p : Fence c f t z g x y) (q : Fence c f t z g x w)
    (u : Fence c f t z g y w) : False :=
  (Nat.lt_asymm (Nat.lt_trans p.2.1 q.2.2.1) u.2.2.2.1)

theorem fence_hits
    (order : ∀ x, S x → ∀ y, S y → f x < f y → r x y)
    (rich : ∀ n, ∃ i > n,
      (∀ m, ∃ j > m, ∀ b, ∃ x, S x ∧ f x = i ∧ t x = j ∧ b < z x ∧ b < g x) ∧
      ∃ k, ∀ b, ∃ y, S y ∧ f y = i ∧ z y = k ∧ b < c y) :
    ∃ x, S x ∧ ∃ y, S y ∧ r x y ∧ Fence c f t z g x y := by
  obtain ⟨i,_,left,_⟩ := rich 0
  obtain ⟨l,il,_,k,right⟩ := rich i
  obtain ⟨j,kj,w⟩ := left k
  obtain ⟨y,sy,fy,zy,jc⟩ := right j
  obtain ⟨x,sx,fx,tx,p,q⟩ := w (c y)
  exact ⟨x,sx,y,sy,order x sx y sy (by omega),by omega,by omega,by omega,p,q⟩
end BudgetObstructions
#print axioms BudgetObstructions.delay_hits
#print axioms BudgetObstructions.fence_tri
#print axioms BudgetObstructions.fence_hits
