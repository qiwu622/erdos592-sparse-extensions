import LiftRoof

/-! 读完上界段回到同一任务时，段内没有提前结束 run 的分支。
先推出该段每个位置都通过上限测试，再换成同一上界下的任意若干对。 -/
namespace Audit592.Coord.Lift
open Mix Tensor Power Corner
variable {d e : Block} {x y a b : Nat} {t : Task} {u : Word} {s z : Pairs}

theorem keep (h : .run e t ∈ follow (.run d t) (x::u)) :
    d.allows x ∧ .run e t ∈ follow (.run (d.next x) t) u := by
  obtain ⟨v,m,l⟩ := List.mem_flatMap.mp h
  rw [derive] at m
  split at m
  · rename_i g
    refine ⟨g,?_⟩
    split at m
    · rcases List.mem_cons.mp m with rfl|q
      · have p := path l
        rw [fuel] at p
        split at p <;> omega
      rw [List.mem_singleton.mp q] at l
      exact l
    rw [List.mem_singleton.mp m] at l
    exact l
  contradiction

theorem keep_of (g : d.allows x) (h : .run e t ∈ follow (.run (d.next x) t) u) :
    .run e t ∈ follow (.run d t) (x::u) := by
  apply List.mem_flatMap.mpr
  exact ⟨_,by simp only [derive,g,↓reduceIte]; split <;> simp,h⟩

theorem limits (m : .run e t ∈ follow (.run d t) (flat s))
    (f : d.first = false) (v : Bounds s) : Cap s d.p ∧ LastCap s d.q := by
  induction s generalizing d with
  | nil => simp [Cap,LastCap]
  | cons j s ih =>
    obtain ⟨x,y⟩ := j
    obtain ⟨g,l⟩ := keep m
    obtain ⟨h,r⟩ := keep l
    obtain ⟨⟨i,k⟩,w⟩ := List.forall_mem_cons.mp v
    change 1 ≤ x ∧ x ≤ 3 at i
    change 1 ≤ y ∧ y ≤ 3 at k
    obtain ⟨c,b⟩ := ih r rfl w
    simp [Block.allows,f] at g h
    simp [Block.next] at h
    exact ⟨List.forall_mem_cons.mpr ⟨show x ≤ d.p by omega,c⟩,
      List.forall_mem_cons.mpr ⟨show y ≤ d.q by omega,b⟩⟩

theorem stuck (h : spin [a,b] d = d) (i : x ≤ a) (j : y ≤ b) :
    (d.next x).next y = d := by
  change (d.next a).next b = d at h
  rw [spin_pair] at h ⊢
  have first : d.first = false := (congrArg Block.first h).symm
  have v : (d.u || decide (d.p ≤ a)) = d.u := congrArg Block.u h
  have w : (d.v || decide (d.q ≤ b)) = d.v := congrArg Block.v h
  have shrink (flag : Bool) (p a x : Nat) (l : x ≤ a)
      (g : (flag || decide (p ≤ a)) = flag) : (flag || decide (p ≤ x)) = flag := by
    cases flag <;> simp at g ⊢
    omega
  rw [shrink _ _ _ _ i v,shrink _ _ _ _ j w,← first]

theorem run_loop (r : Roof a b s) (q : Below a b z)
    (h : .run d t ∈ follow (.run d t) (flat s)) :
    .run d t ∈ follow (.run d t) (flat z) := by
  have f : spin [a,b] d = d := by
    rw [← r.spin_eq]
    rcases run h with l|l
    · exact (Task.run.inj l).1.symm
    rw [fuel] at l
    split at l <;> omega
  have e : d.first = false := (congrArg Block.first f).symm
  obtain ⟨lo,hi⟩ := limits h e r.bounds
  obtain ⟨_,p⟩ := r.left
  obtain ⟨_,m⟩ := r.right
  have u : a ≤ d.p := lo _ p
  have v : b ≤ d.q := hi _ m
  induction z with
  | nil => exact List.mem_singleton_self _
  | cons j z ih =>
    obtain ⟨x,y⟩ := j
    obtain ⟨⟨g,l⟩,w⟩ := List.forall_mem_cons.mp q.bounds
    obtain ⟨c,k⟩ := List.forall_mem_cons.mp q.lo
    obtain ⟨i,o⟩ := List.forall_mem_cons.mp q.hi
    change 1 ≤ x ∧ x ≤ 3 at g
    change 1 ≤ y ∧ y ≤ 3 at l
    change x ≤ a at c
    change y ≤ b at i
    apply keep_of
    · simp [Block.allows]; omega
    apply keep_of
    · simp [Block.allows]; simp [Block.next]; omega
    rw [stuck f c i]
    exact ih ⟨w,k,o⟩

end Audit592.Coord.Lift
#print axioms Audit592.Coord.Lift.run_loop
