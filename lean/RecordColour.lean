import RecordGap

/-!
记录间隙染色。右端点只须给出两个界，左端点在其间更新一次，
且此后至右端点的截止时刻不再更新。任何有向二步路径都缺少跨边。
-/
namespace RecordGap
universe u
variable {X : Type u} {r : X → X → Prop} {S : X → Prop}
variable {e : Nat → X} {code f g : X → Nat}

def mark (f g : X → Nat) (x : X) := f x + g x
def stop (f g code : X → Nat) (x : X) := mark f g x + code x

def Blue (r : X → X → Prop) (e : Nat → X) (code f g : X → Nat) (x y : X) :=
  mark f g x < f y ∧ stop f g code y < stop f g code x ∧
    ∃ k, f y < k ∧ k < mark f g y ∧ Update r e x k ∧
      ∀ j, k < j → j ≤ stop f g code y → ¬ Update r e x j

def Rich (r : X → X → Prop) (f g : X → Nat) (S : X → Prop) :=
  ∀ n : Nat, ∃ i > n, ∀ m : Nat, ∃ j > m,
    Grid r (fun x => S x ∧ f x = i ∧ g x = j)

theorem layer_lt {x y} (h : Blue r e code f g x y) : f x < f y :=
  Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h.1

theorem index_lt {x y} (h : Blue r e code f g x y) :
    code y < stop f g code x :=
  Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h.2.1

theorem triangle {x y z} (a : Blue r e code f g x y) (b : Blue r e code f g x z)
    (c : Blue r e code f g y z) : False := by
  obtain ⟨_,_,k,_,kp,_,gap⟩ := a
  obtain ⟨_,_,j,fj,jp,u,_⟩ := b
  have jk := Nat.lt_trans kp (Nat.lt_trans c.1 fj)
  have cap : mark f g z ≤ stop f g code z := Nat.le_add_right _ _
  exact gap j jk (Nat.le_trans (Nat.le_trans (Nat.le_of_lt jp) cap) (Nat.le_of_lt c.2.1)) u

theorem hits (o : OrderData r) (high : Rich r f g S)
    (mono : ∀ x, S x → ∀ y, S y → r x y → f x ≤ f y)
    (hit : ∀ x, S x → ∀ y, ¬ r x y → ∃ j, e j = y)
    (right : ∀ x, S x → e (code x) = x) :
    ∃ x, S x ∧ ∃ y, S y ∧ r x y ∧ Blue r e code f g x y := by
  obtain ⟨i,_,hx⟩ := high 0
  obtain ⟨j,_,left⟩ := hx 0
  obtain ⟨l,sep,hy⟩ := high (i+j)
  obtain ⟨k,lk,next⟩ := supply o left (fun x h => hit x h.1) (fun x h => right x h.1) l
  obtain ⟨m,km,v,mem,_,_⟩ := hy k
  obtain ⟨sy,fy,gy⟩ := mem 0 0
  let y := v 0 0
  obtain ⟨x,⟨sx,fx,gx⟩,big,u,no⟩ := next (stop f g code y)
  change f y = l at fy
  change g y = m at gy
  have ord : r x y := by
    rcases o.total x y with h|h|h
    · exact h
    · have t := congrArg f h
      omega
    have := mono y sy x sx h
    omega
  refine ⟨x,sx,y,sy,ord,?_,?_,k,?_,?_,u,no⟩
  · unfold mark
    omega
  · exact Nat.lt_of_lt_of_le big (Nat.le_add_left _ _)
  · omega
  unfold mark
  omega

/-- 给定左点，可显式列出覆盖全部蓝后邻点的有限表。 -/
theorem neighbours (x : X) (right : ∀ y, S y → e (code y) = y) :
    ∀ y, S y → Blue r e code f g x y → y ∈ (List.range (stop f g code x)).map e := by
  intro y hy edge
  exact List.mem_map.mpr ⟨code y,List.mem_range.mpr (index_lt edge),right _ hy⟩

end RecordGap
#print axioms RecordGap.triangle
#print axioms RecordGap.hits
#print axioms RecordGap.neighbours
