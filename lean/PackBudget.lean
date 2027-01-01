import PackBudgetLimit

/-! 给定一个逐点预算，判定是否存在无三角且命中所有满副本的有向图。 -/
namespace PackFinite
open PackTriangle
variable {n : Nat}
def Cell (g : Path (n+2) → Nat) (i j : Nat) :=
  ∃ d, Big (fun z : Path n => g (push i (push j z)) ≤ d)
def GridLow (g : Path (n+2) → Nat) :=
  ∀ a, ∃ i > a, ∀ b, ∃ j > b, Cell g i j
def BlockCopy (g : Path n → Nat) :=
  ∃ f, Emb f ∧ ∃ v, Early v ∧ ∀ x, g (f x) ≤ v x

theorem of_grid {g : Path (n+2) → Nat} (h : GridLow g) : BlockCopy g := by
  obtain ⟨s,r,p⟩ := increasing_picks (fun i => ∀ b, ∃ j > b, Cell g i j) h
  let t i := Classical.choose (increasing_picks _ (p i))
  have u i : Rising (t i) ∧ ∀ j, Cell g (s i) (t i j) :=
    Classical.choose_spec (increasing_picks _ (p i))
  let d i j := Classical.choose ((u i).2 j)
  have a i j : Big (fun z => g (push (s i) (push (t i j) z)) ≤ d i j) :=
    Classical.choose_spec ((u i).2 j)
  let w i j := Classical.choose (a i j).copy
  have sel i j : Emb (w i j) ∧ ∀ x, g (push (s i) (push (t i j) (w i j x))) ≤ d i j :=
    Classical.choose_spec (a i j).copy
  let f (x : Path (n+2)) := push (s (x 0))
    (push (t (x 0) (tl x 0)) (w (x 0) (tl x 0) (tl (tl x))))
  let v (x : Path (n+2)) := d (x 0) (tl x 0)
  refine ⟨f,?_,v,?_,fun _ => (sel _ _).2 _⟩
  · intro x y xy
    rw [Lex] at xy
    unfold f
    apply lex_push.mpr
    rcases xy with l|⟨e,xy⟩
    · exact .inl (r l)
    rw [e]
    refine .inr ⟨rfl,lex_push.mpr ?_⟩
    rw [Lex] at xy
    rcases xy with l|⟨q,z⟩
    · exact .inl ((u _).1 l)
    rw [q]
    exact .inr ⟨rfl,(sel _ _).1 _ _ z⟩
  intro x y q
  have a : x 0 = y 0 := q 0 (Nat.zero_lt_succ _)
  have b : tl x 0 = tl y 0 := q (Fin.succ 0) (Nat.lt_succ_self _)
  unfold v
  rw [a,b]

theorem block_excludes {g : Path n → Nat} (h : BlockCopy g) : ¬ BudgetBad g := by
  obtain ⟨f,r,v,e,c⟩ := h
  rintro ⟨G,t,u⟩
  exact no_early e ⟨_,t.pull r,u.restrict r c⟩

def index : {m : Nat} → Path m → Nat
  | 0,_ => 0
  | _+1,x => pair (x 0) (index (tl x))
theorem index_inj (x y : Path n) (e : index x = index y) : x = y := by
  induction n with
  | zero => exact empty_eq _ _
  | succ n ih =>
    simp only [index] at e
    obtain ⟨u,v⟩ := pair_inj e
    have w := ih _ _ v
    rw [← push_tl x,u,w,push_tl]

/-- 不要求输入路径本身的数值递增。 -/
def fence (g : Path (n+4) → Nat) : Graph (n+4) := fun x y =>
  x 0 < y 0 ∧ tl (tl y) 0 < tl x 0 ∧ tl x 0 < tl (tl (tl y)) 0 ∧
  tl (tl (tl y)) 0 < tl (tl x) 0 ∧ index y < g x

theorem fence_ord (g : Path (n+4) → Nat) (x y) (e : fence g x y) : Lex x y := by
  rw [Lex]; exact .inl e.1
theorem fence_triangle (g : Path (n+4) → Nat) : TriFree (fence g) := by
  intro x y z xy xz yz
  exact Nat.lt_asymm (Nat.lt_trans xz.2.2.1 yz.2.2.2.1) xy.2.1
theorem fence_cap (g : Path (n+4) → Nat) : Capped (fence g) g := by
  obtain ⟨decode,h⟩ := left_inverse (index (m:=n+4)) index_inj (fun _ => 0)
  intro x
  exact ⟨(List.range (g x)).map decode,by simp,fun y e =>
    List.mem_map.mpr ⟨_,List.mem_range.mpr e.2.2.2.2,h y⟩⟩

theorem avoid {g : Path (n+1) → Nat} (h : ¬ ∃ d, Big (fun x => g x ≤ d))
    {S : Path (n+1) → Prop} (s : Big S) (k d : Nat) :
    ∃ x, S x ∧ k < x 0 ∧ d < g x := by
  apply Classical.byContradiction
  intro no
  apply h
  refine ⟨d,?_⟩
  intro a
  obtain ⟨b,u,v⟩ := s (a+k)
  refine ⟨b,by omega,v.mono ?_⟩
  intro x t
  exact Nat.le_of_not_gt (fun w => no ⟨_,t,show k < b by omega,w⟩)

theorem fence_hits {g : Path (n+4) → Nat} (h : ¬ GridLow g) : Hits (fence g) := by
  intro S s
  obtain ⟨a,na⟩ := Classical.not_forall.mp h
  obtain ⟨i,hi,si⟩ := s a
  have no : ¬ ∀ b, ∃ j > b, Cell g i j := fun w => na ⟨i,hi,w⟩
  obtain ⟨b,nb⟩ := Classical.not_forall.mp no
  obtain ⟨u,iu,su⟩ := s i
  obtain ⟨v,_,sv⟩ := su 0
  obtain ⟨w,_,sw⟩ := sv 0
  obtain ⟨j,t,sj⟩ := si (w+b)
  have cell : ¬ Cell g i j := fun e => nb ⟨j,by omega,e⟩
  obtain ⟨l,jl,sl⟩ := sw j
  obtain ⟨y,hy⟩ := sl.mem
  let Y := push u (push v (push w (push l y)))
  obtain ⟨x,hx,lt,far⟩ := avoid (g:=fun z => g (push i (push j z))) cell sj l (index Y)
  let X := push i (push j x)
  have e : fence g X Y := ⟨iu,show w < j by omega,jl,lt,far⟩
  exact ⟨X,hx,Y,hy,fence_ord _ _ _ e,e⟩

theorem budget_iff {g : Path (n+4) → Nat} : BudgetBad g ↔ ¬ GridLow g :=
  ⟨fun h q => block_excludes (of_grid q) h,
   fun h => ⟨fence g,⟨fence_triangle g,fence_hits h⟩,fence_cap g⟩⟩
theorem copy_iff {g : Path (n+4) → Nat} : BlockCopy g ↔ GridLow g :=
  ⟨fun w => Classical.byContradiction (fun no => block_excludes w (budget_iff.mpr no)),of_grid⟩
theorem small_no_budget {g : Path n → Nat} (sm : n < 4) : ¬ BudgetBad g := by
  rintro ⟨G,b,h⟩
  have e : total true n = 0 := by
    have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> simp [total,term,paths]
  have fin : Forward G := by
    intro x
    obtain ⟨L,_,q⟩ := h x
    exact ⟨L,q⟩
  exact no_blue e b.1 (fun _ => fin.rows) b.2

end PackFinite
#print axioms PackFinite.budget_iff
#print axioms PackFinite.copy_iff
#print axioms PackFinite.small_no_budget
