import RayExact
import RayJoint
import RayCount

/-! 任取三条轨迹，字母和长度均可不同。最大动作数等于补边总长减 18。
对角线给出每个允许长度上的一批不同的精确代价词。 -/
namespace Audit592.Coord.Ray
open Threshold Blocks
variable {x y z : List Nat}

theorem joint_exact (a : Family x) (b : Family y) (c : Family z) :
    (∃ s, TrioFits x y z s ∧ s.length + 18 = width x y z) ∧
    ∀ s, TrioFits x y z s → s.length + 18 ≤ width x y z := by
  have upper : ∀ s, TrioFits x y z s → s.length + 18 ≤ width x y z :=
    fun _ f => Verified.bound ⟨padded_size,checked_planes,back_planes⟩ p_start p_end a b c f
  have r : Mix.All (Mix.compile program false) (pad x) (pad y) (pad z) :=
    ⟨readX a,readY b,readZ c⟩
  obtain ⟨s,g,_,u,v,w,l⟩ :=
    Mix.compile_sound (a:=0) (b:=1) (c:=2) (by constructor <;> decide) r
  have f : TrioFits x y z s := ⟨g,u.done,v.done,w.done⟩
  rw [size16] at l
  exact ⟨⟨s,f,Nat.le_antisymm (upper s f) l⟩,upper⟩

theorem joint_iff (a : Family x) (b : Family y) (c : Family z) (D : Nat) :
    JointPlay x y z D ↔ 15 ≤ D := by
  obtain ⟨⟨s,h,e⟩,all⟩ := joint_exact a b c
  constructor
  · rintro ⟨t,v,k⟩
    have := all t v
    omega
  exact fun _ => ⟨s,h,by omega⟩

theorem many (n : Nat) :
    (batch n).Nodup ∧ (batch n).length = fib (2*n+1) ∧
    ∀ w ∈ batch n, WordOK w ∧ w.length = 141+2*n ∧
      (∃ s, valid w s = true ∧ cost w s = 15) ∧
      (∀ s, valid w s = true → 15 ≤ cost w s) ∧
      (∀ D, Together w D ↔ 15 ≤ D) := by
  obtain ⟨g,h,k⟩ := batch_spec n
  refine ⟨g,h,?_⟩
  intro w hw
  obtain ⟨l,f⟩ := k w hw
  obtain ⟨ok,_,⟨s,v,e⟩,bound⟩ := family_exact f
  refine ⟨ok,l,⟨s,v,e⟩,bound,fun D => (together_iff ok D).trans ?_⟩
  exact ⟨fun ⟨t,q,u⟩ => Nat.le_trans (bound t q) u,
    fun b => ⟨s,v,e.symm ▸ b⟩⟩

theorem grid {a b c : Nat} (u : x ∈ batch a) (v : y ∈ batch b) (w : z ∈ batch c) :
    (∃ s, TrioFits x y z s ∧ s.length = 417+2*(a+b+c)) ∧
      ∀ s, TrioFits x y z s → s.length ≤ 417+2*(a+b+c) := by
  obtain ⟨lx,hx⟩ := (batch_spec a).2.2 _ u
  obtain ⟨ly,hy⟩ := (batch_spec b).2.2 _ v
  obtain ⟨lz,hz⟩ := (batch_spec c).2.2 _ w
  obtain ⟨⟨s,h,e⟩,all⟩ := joint_exact hx hy hz
  have l : width x y z = 435+2*(a+b+c) := by
    simp only [width,pad,List.length_append,List.length_cons,List.length_nil,lx,ly,lz]
    omega
  exact ⟨⟨s,h,by omega⟩,fun t q => by have := all t q; omega⟩

theorem every_length (n : Nat) :
    ∃ w, WordOK w ∧ w.length = 141+2*n ∧ ∀ D, Together w D ↔ 15 ≤ D := by
  obtain ⟨ok,l,_,_,e⟩ := (many n).2.2 _ (Blocks.nonempty n)
  exact ⟨_,ok,l,e⟩
end Audit592.Coord.Ray
#print axioms Audit592.Coord.Ray.joint_exact
#print axioms Audit592.Coord.Ray.joint_iff
#print axioms Audit592.Coord.Ray.many
#print axioms Audit592.Coord.Ray.grid
#print axioms Audit592.Coord.Ray.every_length
