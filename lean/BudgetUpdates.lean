import BudgetPivot

/-! 用逐时更新刻画两个时段的最小上界。枚举允许重复。
早期上界存在性只用于原定义的等价性。去掉这一条件后，无三角性仍由时间区间保证。 -/
namespace BudgetPivot
open RecordGap
universe u
variable {X : Type u} {r : X → X → Prop} {e : Nat → X} {c f p g : X → Nat}
variable {x y : X} {a b d : Nat}

def Window (r : X → X → Prop) (e : Nat → X) (x : X) (a b d : Nat) :=
  ∃ i ≤ a, ∃ k ≤ d, (¬ r (e k) x) ∧ r (e k) (e i) ∧
    ∀ j ≤ b, (¬ r (e j) x) → ¬ r (e j) (e i)

def Quiet (U : Nat → Prop) (a b d : Nat) :=
  (∀ j, a < j → j ≤ b → ¬ U j) ∧ ∃ k, b < k ∧ k ≤ d ∧ U k

theorem first_drop (o : OrderData r) {t : X}
    (h : ∃ j ≤ d, (¬ r (e j) x) ∧ r (e j) t) :
    ∃ k ≤ d, Update r e x k ∧ r (e k) t := by
  obtain ⟨k,⟨kd,kx,kt⟩,minK⟩ := least Nat.lt_wfRel.wf h
  refine ⟨k,kd,⟨kx,?_⟩,kt⟩
  intro j jk jx
  rcases o.total (e k) (e j) with v|v|v
  · exact v
  · exact (minK _ jk ⟨by omega,jx,v ▸ kt⟩).elim
  exact (minK _ jk ⟨by omega,jx,o.trans v kt⟩).elim

theorem window_iff (o : OrderData r) (ab : a ≤ b) :
    Window r e x a b d ↔
      (∃ i ≤ a, ¬ r (e i) x) ∧ Quiet (Update r e x) a b d := by
  constructor
  · rintro ⟨i,ia,k,kd,kx,ki,base⟩
    have ix : ¬ r (e i) x := fun t => kx (o.trans ki t)
    refine ⟨⟨i,ia,ix⟩,fun j aj jb u => base j jb u.1 (u.2 i (by omega) ix),?_⟩
    obtain ⟨l,ld,u,li⟩ := first_drop (x:=x) (t:=e i) o ⟨k,kd,kx,ki⟩
    exact ⟨l,Nat.lt_of_not_ge (fun le => base l le u.1 li),ld,u⟩
  rintro ⟨⟨i,ia,ix⟩,silence,k,bk,kd,u⟩
  let P t := ∃ j ≤ a, e j = t ∧ ¬ r (e j) x
  obtain ⟨_,⟨l,la,rfl,lx⟩,best⟩ := least (P:=P) o.wf ⟨e i,i,ia,rfl,ix⟩
  refine ⟨l,la,k,kd,u.1,u.2 l (by omega) lx,?_⟩
  intro j jb jx jl
  obtain ⟨h,hb,w,hl⟩ := first_drop (x:=x) (t:=e l) o ⟨j,jb,jx,jl⟩
  exact silence h (Nat.lt_of_not_ge fun ha => best _ hl ⟨h,ha,rfl,w.1⟩) hb w

theorem edge_iff (o : OrderData r) :
    Edge r e c f p g x y ↔ f x < f y ∧ c y < p x ∧ c y < g x ∧
      (∃ i ≤ f y, ¬ r (e i) x) ∧ Quiet (Update r e x) (f y) (f y+p y) (c y) := by
  exact and_congr_right_iff.mpr fun _ => and_congr_right_iff.mpr fun _ =>
    and_congr_right_iff.mpr fun _ => window_iff o (Nat.le_add_right _ _)

/-- 对任意事件表，两个端点给出的区间只需满足交错的弱不等式。 -/
def Cross (U : X → Nat → Prop) (l h d : X → Nat) (x y : X) :=
  l x ≤ h y ∧ d y ≤ h x ∧ Quiet (U x) (l y) (h y) (d y)

theorem cross_triangle {U : X → Nat → Prop} {l h v : X → Nat} {z : X}
    (xy : Cross U l h v x y) (xz : Cross U l h v x z) (yz : Cross U l h v y z) : False := by
  obtain ⟨k,hk,kv,u⟩ := xz.2.2.2
  exact xy.2.2.1 k (Nat.lt_of_le_of_lt yz.1 hk) (Nat.le_trans kv yz.2.1) u

theorem edge_cross (o : OrderData r) (h : Edge r e c f p g x y) :
    Cross (Update r e) f (fun t => f t + p t) c x y ∧ c y < g x := by
  obtain ⟨a,b,k,_,q⟩ := (edge_iff o).mp h
  exact ⟨⟨Nat.le_trans (Nat.le_of_lt a) (Nat.le_add_right _ _),
    Nat.le_trans (Nat.le_of_lt b) (Nat.le_add_left _ _),q⟩,k⟩

theorem cross_hits {S : X → Prop} (o : OrderData r)
    (mono : ∀ x, S x → ∀ y, S y → r x y → f x ≤ f y)
    (enum : ∀ x, S x → ∀ y, ¬ r x y → ∃ j, e j = y)
    (right : Targets c f p S)
    (left : ∃ u, S u ∧ BudgetObstructions.Escaping r (fun x => min (g x) (p x))
      (fun x => S x ∧ r x u)) :
    ∃ x, S x ∧ ∃ y, S y ∧ r x y ∧
      Cross (Update r e) f (fun t => f t + p t) c x y ∧ c y < g x := by
  obtain ⟨x,sx,y,sy,lt,ed⟩ := hits o mono enum right left
  exact ⟨x,sx,y,sy,lt,edge_cross o ed⟩
end BudgetPivot
#print axioms BudgetPivot.window_iff
#print axioms BudgetPivot.edge_iff
#print axioms BudgetPivot.cross_triangle
#print axioms BudgetPivot.cross_hits
