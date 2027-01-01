import BudgetJobs

/-!
二级有界预算。A i j 是第 i 行第 j 格，P j 是所需的秩。
内部已红的格子可由统一度数界和有限分割得到。
-/
namespace BudgetFusion
universe u
variable {X : Type u}

structure Table (X : Type u) where
  E : X → X → Prop
  code : X → Nat
  unique : ∀ x y z, E x y → code y = code z → y = z
  tri : ∀ x y z, E x y → E x z → E y z → False
  A : Nat → Nat → Region X
  P : Nat → Region X → Prop
  apart : ∀ i j k l x, A i j x → A k l x → i = k ∧ j = l
  order : ∀ i j k l, k < i ∨ (i = k ∧ l ≤ j) → Clear E (A i j) (A k l)
  full : ∀ i j, P j (A i j)
  cap : ∀ i j, ∃ d : Nat, ∀ x, A i j x → ∃ L : List X,
    L.length ≤ d ∧ ∀ y, E x y → y ∈ L
  nonempty : ∀ j S, P j S → ∃ x, S x
  divide : ∀ j S, P j S → LargeSplit (P j) S
  jobs : ∀ i j S, Sub S (A i j) → P j S → Requests code (P j) S

namespace Table
variable (a : Table X)

def Reach (n : Nat) (S : Region X) :=
  ∃ j ≥ n, ∃ i T, Sub T (a.A i j) ∧ Sub T S ∧ a.P j T

def Rich (S : Region X) := ∀ n, a.Reach n S

theorem divide_reach {n : Nat} {S : Region X} (s : a.Reach n S) (B : Region X) :
    a.Reach n (fun x => S x ∧ B x) ∨ a.Reach n (fun x => S x ∧ ¬ B x) := by
  classical
  obtain ⟨j,h,i,T,p,t,k⟩ := s
  let f x := if B x then 0 else 1
  obtain ⟨U,u,v,l,_,m⟩ := a.divide j T k 1 f (by intro x _; unfold f; split <;> omega)
  by_cases e : l=0
  · refine .inl ⟨j,h,i,U,Sub.trans u p,fun x hx => ⟨t x (u x hx),?_⟩,v⟩
    have q := (m x hx).trans e
    exact Classical.byContradiction fun no => by simp [f,no] at q
  refine .inr ⟨j,h,i,U,Sub.trans u p,fun x hx => ⟨t x (u x hx),?_⟩,v⟩
  intro r
  exact e ((m x hx).symm.trans (ite_eq_left r))

theorem divide_rich (S : Region X) (s : a.Rich S) (B : Region X) :
    a.Rich (fun x => S x ∧ B x) ∨ a.Rich (fun x => S x ∧ ¬ B x) := by
  classical
  by_cases q : a.Rich (fun x => S x ∧ B x)
  · exact .inl q
  have h : ∃ m, ¬ a.Reach m (fun x => S x ∧ B x) := Classical.byContradiction fun no =>
    q (fun n => Classical.byContradiction fun v => no ⟨n,v⟩)
  obtain ⟨m,u⟩ := h
  right
  intro n
  rcases a.divide_reach (s (m+n)) B with ⟨j,l,t⟩|⟨j,l,t⟩
  · exact (u ⟨j,by omega,t⟩).elim
  exact ⟨j,by omega,t⟩

def game : Scheme X where
  E := a.E
  large := a.Rich
  need := a.Reach
  nonempty := by
    intro S h
    obtain ⟨j,_,_,T,_,t,k⟩ := h 0
    obtain ⟨x,m⟩ := a.nonempty _ T k
    exact ⟨x,t _ m⟩
  split := a.divide_rich
  finish := by
    intro S h n
    obtain ⟨m,l,T,t,j,b,i,U,u,v,w⟩ := h n
    exact ⟨j,Nat.le_trans l b,i,U,u,v.trans t,w⟩
  code := a.code
  unique := a.unique
  tri := a.tri

theorem ready (S : Region X) : a.game.Ready S := by
  intro V _ high n
  obtain ⟨j,l,i,T,t,s,k⟩ := high n
  obtain ⟨d,h⟩ := a.cap i j
  refine ⟨T,s,?_,d,fun x hx => h _ (t _ hx)⟩
  intro r c z
  obtain ⟨U,p,q,w⟩ := a.divide j T k r c z
  exact ⟨U,p,⟨j,l,i,U,Sub.trans p t,.refl _,q⟩,w⟩

theorem tasks (S : Region X) (h : a.Rich S) : a.game.Tasks S := by
  classical
  let j n := (h n).choose
  let i n := (h n).choose_spec.2.choose
  let T n := (h n).choose_spec.2.choose_spec.choose
  have v n : Sub (T n) (a.A (i n) (j n)) ∧ Sub (T n) S ∧ a.P (j n) (T n) :=
    (h n).choose_spec.2.choose_spec.choose_spec
  apply Requests.tasks
  apply combine_requests T (fun n => a.P (j n)) (fun n => (v n).2.1)
    (fun n => a.jobs _ _ _ (v n).1 (v n).2.2)
  intro U _ k n
  exact ⟨j n,(h n).choose_spec.1,i n,_,fun x hx => (v n).1 x hx.2,fun _ m => m.1,k n⟩

theorem extract (i : Nat) :
    ∃ B, Sub B (Join (a.A i)) ∧ a.Rich B ∧ Clear a.E B B := by
  classical
  obtain ⟨s,up,T,u,t,q⟩ := blocks (a.A i) a.P a.E
    (fun _ _ _ h k => (a.apart _ _ _ _ _ h k).2)
    (fun j => a.divide _ _ (a.full i j)) (fun j => (a.cap i j).choose)
    (fun j => (a.cap i j).choose_spec)
  have inc j : j ≤ s j := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => exact Nat.lt_of_le_of_lt ih (up _ _ (Nat.lt_succ_self _))
  refine ⟨Join T,?_,fun n => ⟨s n,inc n,i,T n,u n,fun _ m => ⟨n,m⟩,t n⟩,?_⟩
  · rintro x ⟨j,m⟩; exact ⟨s j,u j _ m⟩
  rintro x ⟨j,hx⟩ y ⟨k,hy⟩
  rcases Nat.lt_trichotomy j k with l|rfl|l
  · exact q _ _ l _ hx _ (u _ _ hy)
  · exact a.order _ _ _ _ (.inr ⟨rfl,Nat.le_refl _⟩) _ (u _ _ hx) _ (u _ _ hy)
  exact a.order _ _ _ _ (.inr ⟨rfl,Nat.le_of_lt (up _ _ l)⟩) _ (u _ _ hx) _ (u _ _ hy)

def Wins (W : Region X) := ∀ n, ∃ i ≥ n, ∀ m, ∃ j ≥ m, ∃ T,
  Sub T (a.A i j) ∧ Sub T W ∧ a.P j T

theorem fuse : ∃ W, Clear a.E W W ∧ a.Wins W := by
  classical
  let B i := (a.extract i).choose
  have v i : Sub (B i) (Join (a.A i)) ∧ a.Rich (B i) ∧ Clear a.E (B i) (B i) :=
    (a.extract i).choose_spec
  have disj : Apart B := by
    intro i j x u w
    obtain ⟨k,h⟩ := (v i).1 x u
    obtain ⟨l,g⟩ := (v j).1 x w
    exact (a.apart i k j l x h g).1
  have back (i j) (h : j ≤ i) : Clear a.E (B i) (B j) := by
    by_cases e : j=i
    · subst j; exact (v i).2.2
    intro x hx y hy
    obtain ⟨k,p⟩ := (v i).1 x hx
    obtain ⟨l,q⟩ := (v j).1 y hy
    exact a.order i k j l (.inl (by omega)) x p y q
  obtain ⟨W,free,tall⟩ := Scheme.rows (g:=a.game) disj back (fun i => (v i).2.1)
    (fun _ => a.ready _) (fun _ _ _ => a.tasks _)
  refine ⟨W,free,?_⟩
  intro n
  obtain ⟨i,l,S,s,h,k⟩ := tall n
  refine ⟨i,l,?_⟩
  intro m
  obtain ⟨j,b,r,T,t,z,p⟩ := k m
  obtain ⟨x,xm⟩ := a.nonempty _ _ p
  obtain ⟨q,y⟩ := (v i).1 _ (s _ (z x xm))
  have eq := (a.apart _ _ _ _ _ (t _ xm) y).1
  subst r
  exact ⟨j,b,T,t,z.trans h,p⟩
end Table
end BudgetFusion
#print axioms BudgetFusion.Table.tasks
#print axioms BudgetFusion.Table.fuse
