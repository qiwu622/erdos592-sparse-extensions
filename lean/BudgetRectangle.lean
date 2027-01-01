import BudgetFusion

/-!
分离一对大集合。逐点稳定蓝邻关系所得的公共邻点形成独立集。
避开它之后可交替保留一个大源块和一个目标点，直到两个方向都满足全部要求。
-/
namespace BudgetFusion
universe u
abbrev Region (X : Type u) := X → Prop
variable {X : Type u}
def Sub (A B : Region X) := ∀ x, A x → B x
def Plus (A B : Region X) : Region X := fun x => A x ∨ B x
def Clear (E : X → X → Prop) (A B : Region X) :=
  ∀ x, A x → ∀ y, B y → ¬ E x y
theorem Sub.refl (A : Region X) : Sub A A := fun _ => id
theorem Sub.trans {A B C : Region X} (ab : Sub A B) (bc : Sub B C) :
    Sub A C := fun _ h => bc _ (ab _ h)
theorem Clear.shrink {E : X → X → Prop} {A B C D : Region X} (h : Clear E A B)
    (ac : Sub C A) (bd : Sub D B) : Clear E C D :=
  fun x hx y hy => h x (ac x hx) y (bd y hy)

def SplitAll (D : Region X → Prop) :=
  ∀ V, D V → ∀ d : Nat, ∃ c : X → Nat, ∀ k ≤ d, D (fun y => V y ∧ c y = k)

/-- 第 n 个要求允许一个比 n 更大的指标来完成。 -/
structure Scheme (X : Type u) where
  E : X → X → Prop
  large : Region X → Prop
  need : Nat → Region X → Prop
  nonempty : ∀ A, large A → ∃ x, A x
  split : ∀ A, large A → ∀ B : Region X,
    large (fun x => A x ∧ B x) ∨ large (fun x => A x ∧ ¬ B x)
  finish : ∀ U, (∀ n, ∃ m ≥ n, ∃ T, Sub T U ∧ need m T) → large U
  code : X → Nat
  unique : ∀ x y z, E x y → code y = code z → y = z
  tri : ∀ x y z, E x y → E x z → E y z → False

namespace Scheme
variable (g : Scheme X)

def Ready (A : Region X) := ∀ S, Sub S A → g.large S → ∀ n : Nat,
  ∃ B, Sub B S ∧ LargeSplit (g.need n) B ∧
    ∃ d : Nat, ∀ x, B x → ∃ L : List X, L.length ≤ d ∧ ∀ y, g.E x y → y ∈ L

/-- 每个任务只需选一个点。D 记录余下可选集必须保有的性质。 -/
def Tasks (A : Region X) :=
  ∃ (D : Region X → Prop) (job : Nat → Region X),
    D A ∧ SplitAll D ∧ (∀ V, D V → ∀ n, ∃ y, V y ∧ job n y) ∧
    ∀ T, Sub T A → (∀ n, ∃ y, T y ∧ job n y) → g.large T

variable {g} {A B : Region X}

theorem shield (ha : g.Ready A) (big : g.large A) (n : Nat)
    {D : Region X → Prop} (split : SplitAll D) {V} (live : D V) :
    ∃ T, Sub T A ∧ g.need n T ∧ ∃ Z, Sub Z V ∧ D Z ∧ Clear g.E T Z := by
  obtain ⟨B,sub,part,d,deg⟩ := ha A (.refl _) big n
  obtain ⟨c,r⟩ := split V live d
  obtain ⟨T,t,k,i,p,q⟩ := miss_group _ _ _ part _ deg c
  exact ⟨T,Sub.trans t sub,k,_,fun _ h => h.1,r _ p,fun _ h _ a => q _ h _ a.2⟩

/-- 记录对每个点的最终态度。W 外的任何有限点表都能被一个大子集同时避开。 -/
theorem common (h : g.large A) :
    ∃ W, Clear g.E W W ∧ ∀ L : List X, (∀ y ∈ L, ¬ W y) →
      ∃ S, Sub S A ∧ g.large S ∧ ∀ x, S x → ∀ y ∈ L, ¬ g.E x y := by
  classical
  let R := {S : Region X // g.large S}
  let B (n : Nat) (x : X) := ∃ y, g.code y = n ∧ g.E x y
  have advance (n) (s : R) : ∃ t : R, Sub t.val s.val ∧
      ((∀ x, t.val x → B n x) ∨ (∀ x, t.val x → ¬ B n x)) := by
    rcases g.split s.val s.property (B n) with u|u
    · exact ⟨⟨_,u⟩,fun _ p => p.1,.inl (fun _ p => p.2)⟩
    exact ⟨⟨_,u⟩,fun _ p => p.1,.inr (fun _ p => p.2)⟩
  let s : Nat → R := Nat.rec ⟨A,h⟩ (fun n r => (advance n r).choose)
  have step n : Sub (s (n+1)).val (s n).val ∧
      ((∀ x, (s (n+1)).val x → B n x) ∨ (∀ x, (s (n+1)).val x → ¬ B n x)) :=
    (advance n (s n)).choose_spec
  have mono (i j : Nat) (l : i ≤ j) : Sub (s j).val (s i).val := by
    induction j with
    | zero => have : i=0 := by omega
              subst i; exact .refl _
    | succ j ih =>
      by_cases e : i = j+1
      · subst i; exact .refl _
      exact (step j).1.trans (ih (by omega))
  let W y := ∀ x, (s (g.code y + 1)).val x → g.E x y
  refine ⟨W,?_,?_⟩
  · intro y hy z hz
    let m := g.code y + g.code z + 1
    obtain ⟨x,hx⟩ := g.nonempty _ (s m).property
    exact g.tri _ _ _ (hy x (mono (g.code y + 1) m (by unfold m; omega) _ hx))
      (hz x (mono (g.code z + 1) m (by unfold m; omega) _ hx))
  intro L ok
  have upper (l : List X) : ∃ n, ∀ y ∈ l, g.code y < n := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons y l ih =>
      obtain ⟨n,r⟩ := ih
      refine ⟨n + g.code y + 1,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|p
      · omega
      have := r z p; omega
  obtain ⟨n,r⟩ := upper L
  refine ⟨(s n).val,mono 0 n (Nat.zero_le _),(s n).property,?_⟩
  intro x hx y hy e
  rcases (step (g.code y)).2 with a|a
  · apply ok y hy
    intro z hz
    obtain ⟨w,eq,v⟩ := a z hz
    exact g.unique _ _ _ v eq ▸ v
  exact a x (mono _ n (r _ hy) _ hx) ⟨y,rfl,e⟩

theorem simultaneous (ready : g.Ready A) (high : g.large A) :
    ∃ W, Clear g.E W W ∧ ∀ (B : Region X) (D : Region X → Prop)
      (job : Nat → Region X), D B → SplitAll D →
      (∀ V, D V → ∀ n, ∃ y, V y ∧ job n y) → (∀ y, B y → ¬ W y) →
      ∃ S T, Sub S A ∧ Sub T B ∧ g.large S ∧ (∀ n, ∃ y, T y ∧ job n y) ∧ Clear g.E S T := by
  classical
  obtain ⟨W,free,safe⟩ := common high
  refine ⟨W,free,?_⟩
  intro B D job init split pick avoid
  let R := {p : Region X × List X // Sub p.1 B ∧ D p.1 ∧ ∀ y ∈ p.2, ¬ W y}
  have advance (n : Nat) (r : R) : ∃ (T : Region X) (y : X) (v : R),
      Sub T A ∧ g.need n T ∧ B y ∧ job n y ∧ r.val.1 y ∧
      Sub v.val.1 r.val.1 ∧ v.val.2 = y :: r.val.2 ∧
      Clear g.E T v.val.1 ∧ ∀ x, T x → ∀ z ∈ v.val.2, ¬ g.E x z := by
    obtain ⟨y,mem,j⟩ := pick _ r.property.2.1 n
    have byy := r.property.1 _ mem
    have ok : ∀ z ∈ y::r.val.2, ¬ W z := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|q
      · exact avoid _ byy
      exact r.property.2.2 _ q
    obtain ⟨S,sa,big,t⟩ := safe _ ok
    have rr : g.Ready S := fun U h => ready U (h.trans sa)
    obtain ⟨T,ts,need,Z,zr,dz,clear⟩ := shield rr big n split r.property.2.1
    exact ⟨T,y,⟨(Z,y::r.val.2),zr.trans r.property.1,dz,ok⟩,ts.trans sa,need,byy,j,mem,
      zr,rfl,clear,fun x h => t x (ts x h)⟩
  let a n r := (advance n r).choose
  let y n r := (advance n r).choose_spec.choose
  let v n r := (advance n r).choose_spec.choose_spec.choose
  let s : Nat → R := Nat.rec ⟨(B,[]),.refl _,init,by simp⟩ v
  let P i := a i (s i)
  let f i := y i (s i)
  have step (i : Nat) : Sub (P i) A ∧ g.need i (P i) ∧ B (f i) ∧ job i (f i) ∧
      (s i).val.1 (f i) ∧ Sub (s (i+1)).val.1 (s i).val.1 ∧
      (s (i+1)).val.2 = f i :: (s i).val.2 ∧ Clear g.E (P i) (s (i+1)).val.1 ∧
      ∀ x, P i x → ∀ z ∈ (s (i+1)).val.2, ¬ g.E x z :=
    (advance i (s i)).choose_spec.choose_spec.choose_spec
  have later (i j : Nat) (h : i ≤ j) :
      Sub (s j).val.1 (s i).val.1 ∧ (s i).val.2 ⊆ (s j).val.2 := by
    induction j with
    | zero => have : i=0 := by omega
              subst i; exact ⟨.refl _,fun _ p => p⟩
    | succ j ih =>
      by_cases e : i = j+1
      · subst i; exact ⟨.refl _,fun _ p => p⟩
      obtain ⟨u,w⟩ := ih (by omega)
      obtain ⟨_,_,_,_,_,l,t,_⟩ := step j
      rw [t]
      exact ⟨l.trans u,fun _ p => List.mem_cons_of_mem _ (w p)⟩
  let S x := ∃ i, P i x
  let T x := ∃ j, f j = x
  have sb : Sub T B := by
    rintro _ ⟨i,rfl⟩; exact (step i).2.2.1
  refine ⟨S,T,?_,sb,g.finish _ ?_,?_,?_⟩
  · rintro x ⟨i,h⟩; exact (step i).1 _ h
  · exact fun n => ⟨n,Nat.le_refl _,P n,fun _ h => ⟨n,h⟩,(step n).2.1⟩
  · exact fun n => ⟨_,⟨n,rfl⟩,(step n).2.2.2.1⟩
  rintro x ⟨i,hx⟩ _ ⟨j,rfl⟩
  obtain ⟨_,_,_,_,_,_,_,cl,old⟩ := step i
  obtain ⟨_,_,_,_,m,_,e,_⟩ := step j
  by_cases l : i < j
  · exact cl x hx _ ((later (i+1) j l).1 _ m)
  apply old _ hx
  apply (later (j+1) (i+1) (by omega)).2
  rw [e]
  exact List.mem_cons_self
theorem separate (ready : g.Ready A) (high : g.large A) :
    ∃ W, Clear g.E W W ∧ ∀ B : Region X, g.Tasks B → (∀ y, B y → ¬ W y) →
      ∃ S T, Sub S A ∧ Sub T B ∧ g.large S ∧ g.large T ∧ Clear g.E S T := by
  obtain ⟨W,free,act⟩ := simultaneous ready high
  refine ⟨W,free,?_⟩
  rintro B ⟨D,job,init,split,pick,done⟩ avoid
  obtain ⟨S,T,sa,tb,s,t,u⟩ := act B D job init split pick avoid
  exact ⟨S,T,sa,tb,s,done T tb t,u⟩
end Scheme
end BudgetFusion
#print axioms BudgetFusion.Scheme.common
#print axioms BudgetFusion.Scheme.simultaneous
#print axioms BudgetFusion.Scheme.separate
