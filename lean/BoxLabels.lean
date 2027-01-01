import BoxColumn

/-! 各列使用互不重叠的整段变量编号。前缀的约束只覆盖前缀，
对余下各列仍可使用原始机器的单列证明。 -/
namespace Audit592.Box.Build
open Coord.Mix Coord.Tensor RUP.Tree
noncomputable section
open Classical
def choosePart (k : Nat) (d : DFA) (j : Nat) : DFA :=
  if h : Small d then (Classical.choice (plane_exists k h)).part j else noneD

def labels (ds : List DFA) (k : Nat) : Vars :=
  Array.ofFn fun i : Fin (cap k * ds.length) =>
    let c := i.val / cap k
    ⟨c,choosePart k (ds[c]?.getD noneD) (i.val % cap k)⟩

variable {k i c : Nat} {d : DFA} {ds : List DFA} {v : Vars}

theorem numbered (k : Nat) (a : ds[c]? = some d) (h : Small d) :
    ∃ p : Plane k d, p.Numbered (labels ds k) c := by
  refine ⟨Classical.choice (plane_exists k h),?_⟩
  intro j hj
  have z : 0 < cap k := Nat.lt_of_le_of_lt (Nat.zero_le j) hj
  have e : c < ds.length := (List.getElem?_eq_some_iff.mp a).choose
  have lt : addr k c j < cap k * ds.length := by
    apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left _ (show c+1 ≤ ds.length from e))
    rw [Nat.mul_succ]
    exact Nat.add_lt_add_left hj _
  have col : addr k c j / cap k = c := by rw [addr,Nat.mul_add_div z,Nat.div_eq_of_lt hj,Nat.add_zero]
  have ix : addr k c j % cap k = j := by rw [addr,Nat.mul_add_mod,Nat.mod_eq_of_lt hj]
  have fix (d : DFA) (r : Small d) :
      choosePart k d j = (Classical.choice (plane_exists k r)).part j := by
    unfold choosePart
    split
    · rfl
    contradiction
  simp only [atom,labels,Array.getElem?_ofFn,lt,↓reduceDIte,col,ix,a,Option.getD]
  exact congrArg (Atom.mk c) (fix d h)

theorem change {p : Plane k d} (n : p.Numbered v c) (m : i < cap k)
    {pre tail : List DFA} {g : RUP.Clause} (hc : pre.length = c)
    (e : restrict ds v g = pre ++ (d :: tail)) :
    restrict ds v (neg (addr k c i) :: g) = (pre ++ [p.part i]) ++ tail := by
  subst c
  simp only [restrict,(polarity _).2.2.1,(polarity _).2.2.2,n _ m,↓reduceIte,e]
  rw [List.set_append_right _ _ (Nat.le_refl _),Nat.sub_self]
  simp

theorem OK_snoc {us : Parts} {p : Plane k d} (h : OK ds us) (l : p.live i) :
    OK (ds++[d]) (us++[p.rep i]) := by
  apply h.append
  exact .cons (p.valid _) (by rw [arrival]; exact l) .nil

end
end Audit592.Box.Build
#print axioms Audit592.Box.Build.numbered
