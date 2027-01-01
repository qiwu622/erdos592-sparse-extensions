import TensorExact
import TensorSize

/-! 三个输入可分别替换。有限读带关系同时保持预算内全部可达换对数。 -/
namespace Audit592.Coord.Tensor
open Mix Mix.Inverse Threshold Corner
variable {x y z x' y' z' : Word} {k n d : Nat}

theorem accept_program (l : n ≤ k) (a : stamp k x = stamp k x')
    (b : stamp k y = stamp k y') (c : stamp k z = stamp k z') :
    Program false (pad x) (pad y) (pad z) n → Program false (pad x') (pad y') (pad z') n := by
  rintro ⟨s,rfl,h,p,q,r⟩
  obtain ⟨u,v,w⟩ := compiled h false
  exact ⟨s,rfl,h,
    (((stamp_iff.mp a).context [4,4] [4,4]).reads (mono u l)).mp p,
    (((stamp_iff.mp b).context [4,4] [4,4]).reads (mono v l)).mp q,
    (((stamp_iff.mp c).context [4,4] [4,4]).reads (mono w l)).mp r⟩

theorem replace (l : n ≤ k) (a : stamp k x = stamp k x')
    (b : stamp k y = stamp k y') (c : stamp k z = stamp k z')
    (hx : WordOK x) (hy : WordOK y) (hz : WordOK z)
    (hx' : WordOK x') (hy' : WordOK y') (hz' : WordOK z') :
    At x y z n ↔ At x' y' z' n := by
  rw [parse_iff hx hy hz,parse_iff hx' hy' hz']
  exact ⟨accept_program l a b c,accept_program l a.symm b.symm c.symm⟩

theorem replace_budget (l : d+1 ≤ k) (a : stamp k x = stamp k x')
    (b : stamp k y = stamp k y') (c : stamp k z = stamp k z')
    (hx : WordOK x) (hy : WordOK y) (hz : WordOK z)
    (hx' : WordOK x') (hy' : WordOK y') (hz' : WordOK z') :
    JointPlay x y z d ↔ JointPlay x' y' z' d := by
  rw [joint_iff,joint_iff]
  exact exists_congr fun _ => and_congr_right fun m =>
    replace (Nat.le_trans m l) a b c hx hy hz hx' hy' hz'

theorem shared (l : d+1 ≤ k) (a : stamp k x = stamp k y) (b : stamp k x = stamp k z)
    (hx : WordOK x) (hy : WordOK y) (hz : WordOK z) :
    JointPlay x y z d ↔ Solo x d :=
  (replace_budget l (x:=x) rfl a.symm b.symm hx hy hz hx hx hx).trans (equal_iff hx)

/-- 任取列数，逐列同色就可在任意公共分隔词下独立替换。 -/
theorem splice {us vs : List Word} (p : Word) (h : us.map (stamp k) = vs.map (stamp k)) :
    stamp k (us.intersperse p).flatten = stamp k (vs.intersperse p).flatten := by
  induction us generalizing vs with
  | nil => cases vs <;> simp_all
  | cons u us ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      obtain ⟨a,b⟩ := List.cons.inj h
      have t := ih b
      cases us <;> cases vs
      · simpa using a
      · contradiction
      · contradiction
      simp only [List.intersperse_cons_cons,List.flatten_cons]
      exact stamp_mul a (stamp_mul rfl t)

end Audit592.Coord.Tensor
#print axioms Audit592.Coord.Tensor.replace_budget
#print axioms Audit592.Coord.Tensor.splice
