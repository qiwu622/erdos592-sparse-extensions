import BudgetRows

/-!
请求表可以重叠。只要每项有任意大编号的候选点，就可分成任意有限多个部分，
每部分仍能满足整张表。两次配对编码分别记录任务、组号与最低编号。
-/
namespace BudgetFusion
universe u
variable {X : Type u}

def Available (c : X → Nat) (J : Nat → Region X) (S : Region X) :=
  ∀ i b, ∃ x, S x ∧ J i x ∧ b < c x

def Requests (c : X → Nat) (P : Region X → Prop) (S : Region X) :=
  ∃ J, Available c J S ∧ ∀ T, Sub T S → (∀ i, ∃ x, T x ∧ J i x) → P T

theorem unbounded_list (c : X → Nat) (l : List X) : ∃ b, ∀ x ∈ l, c x ≤ b := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons y l ih =>
    obtain ⟨b,k⟩ := ih
    refine ⟨b+c y,?_⟩
    intro x h
    rcases List.mem_cons.mp h with rfl|t
    · omega
    have := k x t; omega

theorem split_available (c : X → Nat) (J : Nat → Region X) : SplitAll (Available c J) := by
  classical
  intro S h d
  let I := Nat × Nat × Nat
  let f (t : I) := PackFinite.pair t.1 (PackFinite.pair t.2.1 t.2.2)
  have inj : ∀ i j, f i = f j → i = j := by
    rintro ⟨i,k,b⟩ ⟨j,l,a⟩ e
    obtain ⟨rfl,u⟩ := PackFinite.pair_inj e
    obtain ⟨rfl,rfl⟩ := PackFinite.pair_inj u
    rfl
  let A (t : I) (x : X) := S x ∧ J t.1 x ∧ t.2.2 < c x
  have supply (t : I) (l : List X) : ∃ x, A t x ∧ ∀ y ∈ l, ¬ x = y ∧ ¬ y = x := by
    obtain ⟨b,take⟩ := unbounded_list c l
    obtain ⟨x,u,v,w⟩ := h t.1 (b+t.2.2)
    refine ⟨x,⟨u,v,by omega⟩,?_⟩
    intro y hy
    have ne : x ≠ y := by
      intro e
      subst y
      have := take x hy
      omega
    exact ⟨ne,Ne.symm ne⟩
  obtain ⟨a,m,q⟩ := transversal f inj A Eq supply
  let g (x : X) := if p : ∃ t, a t = x then p.choose.2.1 else 0
  refine ⟨g,?_⟩
  intro k _ i b
  let t : I := (i,k,b)
  have h : ∃ s, a s = a t := ⟨t,rfl⟩
  have eq : h.choose = t := Classical.byContradiction fun ne => q _ _ ne h.choose_spec
  refine ⟨a t,⟨(m t).1,?_⟩,(m t).2⟩
  unfold g
  rw [dite_eq_left h,eq]

theorem Requests.tasks {p : Scheme X} {S : Region X} (h : Requests p.code p.large S) :
    p.Tasks S := by
  obtain ⟨J,full,done⟩ := h
  refine ⟨_,J,full,split_available _ _,?_,done⟩
  intro V v i
  obtain ⟨x,u,t,_⟩ := v i 0
  exact ⟨x,u,t⟩

/-- 可数多张局部请求合并为一张。子集不必不交。 -/
theorem combine_requests {c : X → Nat} {S : Region X} {P : Region X → Prop}
    (A : Nat → Region X) (Q : Nat → Region X → Prop)
    (sub : ∀ i, Sub (A i) S) (task : ∀ i, Requests c (Q i) (A i))
    (done : ∀ T, Sub T S → (∀ i, Q i (fun x => T x ∧ A i x)) → P T) : Requests c P S := by
  classical
  let J i := (task i).choose
  let F n x := ∀ i j, PackFinite.pair i j = n → A i x ∧ J i j x
  refine ⟨F,?_,?_⟩
  · intro n b
    by_cases t : ∃ i j, PackFinite.pair i j = n
    · obtain ⟨i,j,rfl⟩ := t
      obtain ⟨x,h,k,m⟩ := (task i).choose_spec.1 j b
      refine ⟨x,sub i x h,?_,m⟩
      intro r s e
      obtain ⟨rfl,rfl⟩ := PackFinite.pair_inj e
      exact ⟨h,k⟩
    obtain ⟨x,h,_,m⟩ := (task 0).choose_spec.1 0 b
    exact ⟨x,sub 0 x h,fun i j e => (t ⟨i,j,e⟩).elim,m⟩
  intro T u all
  refine done T u (fun i => (task i).choose_spec.2 _ (fun _ m => m.2) ?_)
  intro j
  obtain ⟨x,v,w⟩ := all (PackFinite.pair i j)
  exact ⟨x,⟨v,(w i j rfl).1⟩,(w i j rfl).2⟩

end BudgetFusion
#print axioms BudgetFusion.split_available
#print axioms BudgetFusion.combine_requests
