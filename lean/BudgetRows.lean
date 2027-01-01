import BudgetRectangle
import PackCode

/-!
同时处理可数多行。先一次固定一条完整的源行，随后每个候选行仍保留全部要求。
落定的源行不再缩小，避免对递降满秩集取无穷交。
-/
namespace BudgetFusion
universe u
variable {X : Type u}

def Apart (B : Nat → Region X) := ∀ i j x, B i x → B j x → i = j
def Join (B : Nat → Region X) : Region X := fun x => ∃ i, B i x

theorem split_join {B : Nat → Region X} (ap : Apart B)
    {D : Nat → Region X → Prop} (sp : ∀ i, SplitAll (D i)) :
    SplitAll (fun V => ∀ i, D i (fun y => V y ∧ B i y)) := by
  classical
  intro V h d
  let c i := (sp i _ (h i) d).choose
  let f x := if p : ∃ i, B i x then c p.choose x else 0
  refine ⟨f,?_⟩
  intro k hk i
  have eq : (fun y => (V y ∧ f y = k) ∧ B i y) =
      (fun y => (V y ∧ B i y) ∧ c i y = k) := by
    funext y
    by_cases hy : B i y
    · have p : ∃ j, B j y := ⟨i,hy⟩
      have t : p.choose = i := ap _ _ y p.choose_spec hy
      simp only [hy,and_true,f,dite_eq_left p,t]
    simp only [hy,and_false,false_and]
  rw [eq]
  exact (sp i _ (h i) d).choose_spec _ hk

namespace Scheme
variable {g : Scheme X} {A : Region X}

/-- 目标集合的全部任务可同时完成，不假定各次分割给出相同的分组。 -/
theorem many (ready : g.Ready A) (high : g.large A) :
    ∃ W, Clear g.E W W ∧ ∀ B : Nat → Region X, Apart B → (∀ i, g.Tasks (B i)) →
      (∀ i y, B i y → ¬ W y) →
      ∃ S, ∃ T : Nat → Region X, Sub S A ∧ g.large S ∧ (∀ i, Sub (T i) (B i) ∧ g.large (T i)) ∧
        ∀ i, Clear g.E S (T i) := by
  classical
  obtain ⟨W,free,act⟩ := simultaneous ready high
  refine ⟨W,free,?_⟩
  intro B ap jobs skip
  let D i := (jobs i).choose
  let J i := (jobs i).choose_spec.choose
  have spec i : D i (B i) ∧ SplitAll (D i) ∧
      (∀ V, D i V → ∀ n, ∃ y, V y ∧ J i n y) ∧
      ∀ T, Sub T (B i) → (∀ n, ∃ y, T y ∧ J i n y) → g.large T :=
    (jobs i).choose_spec.choose_spec
  let Live (V : Region X) := ∀ i, D i (fun y => V y ∧ B i y)
  have init : Live (Join B) := by
    intro i
    have eq : (fun y => Join B y ∧ B i y) = B i := by
      funext y; exact propext ⟨fun h => h.2,fun h => ⟨⟨i,h⟩,h⟩⟩
    rw [eq]; exact (spec i).1
  let goal (n : Nat) (y : X) := ∀ i j, PackFinite.pair i j = n → B i y ∧ J i j y
  have pick (V : Region X) (h : Live V) (n : Nat) : ∃ y, V y ∧ goal n y := by
    by_cases small : ∃ i j, PackFinite.pair i j = n
    · obtain ⟨i,j,rfl⟩ := small
      obtain ⟨y,⟨v,b⟩,t⟩ := (spec i).2.2.1 _ (h i) j
      refine ⟨y,v,?_⟩
      intro k l e
      obtain ⟨rfl,rfl⟩ := PackFinite.pair_inj e
      exact ⟨b,t⟩
    obtain ⟨y,⟨v,_⟩,_⟩ := (spec 0).2.2.1 _ (h 0) 0
    exact ⟨y,v,fun i j e => (small ⟨i,j,e⟩).elim⟩
  obtain ⟨S,T,sa,_,s,t,c⟩ := act _ Live goal init (split_join ap (fun i => (spec i).2.1)) pick
    (by rintro y ⟨i,hy⟩; exact skip i y hy)
  refine ⟨S,fun i y => T y ∧ B i y,sa,s,?_,fun _ x hx y hy => c _ hx _ hy.1⟩
  intro i
  refine ⟨fun _ h => h.2,(spec i).2.2.2 _ (fun _ h => h.2) ?_⟩
  intro j
  obtain ⟨y,hy,r⟩ := t (PackFinite.pair i j)
  exact ⟨y,⟨hy,(r i j rfl).1⟩,(r i j rfl).2⟩

def Tall (g : Scheme X) (B : Nat → Region X) (W : Region X) :=
  ∀ n, ∃ i ≥ n, ∃ T, Sub T (B i) ∧ Sub T W ∧ g.large T

/-- 各行自身已独立，跨行关系只能从早到晚。 -/
theorem rows {B : Nat → Region X}
    (ap : Apart B) (later : ∀ i j, j ≤ i → Clear g.E (B i) (B j))
    (large : ∀ i, g.large (B i)) (ready : ∀ i, g.Ready (B i))
    (task : ∀ i C, Sub C (B i) → g.large C → g.Tasks C) :
    ∃ W, Clear g.E W W ∧ g.Tall B W := by
  classical
  apply Classical.byContradiction
  intro no
  have tail (W : Region X) (free : Clear g.E W W) :
      ∃ n, ∀ i ≥ n, ∀ T, Sub T (B i) → Sub T W → ¬ g.large T := by
    apply Classical.byContradiction
    intro all
    apply no; refine ⟨W,free,?_⟩
    intro n
    apply Classical.byContradiction
    intro p
    exact all ⟨n,fun i k T t s h => p ⟨i,k,T,t,s,h⟩⟩
  let R := {p : Nat × (Nat → Region X) //
    ∀ i, Sub (p.2 i) (B (p.1+i)) ∧ g.large (p.2 i)}
  let start : R := ⟨(0,B),fun i => ⟨by simp only [Nat.zero_add]; exact .refl _,large i⟩⟩
  let pos (r : R) := r.val.1
  let atR (r : R) := r.val.2
  have ok (r : R) i : Sub (atR r i) (B (pos r + i)) ∧ g.large (atR r i) := r.property i
  have zero (r : R) : Sub (atR r 0) (B (pos r)) := (ok r 0).1
  have advance (r : R) : ∃ S v, Sub S (atR r 0) ∧ g.large S ∧ pos r < pos v ∧
      ∀ i, Clear g.E S (atR v i) ∧ ∃ j, Sub (atR v i) (atR r j) := by
    have rr : g.Ready (atR r 0) := fun U h => ready _ U (h.trans (zero r))
    obtain ⟨W,free,act⟩ := many rr (ok r 0).2
    obtain ⟨n,lt⟩ := tail _ free
    let k i := n+1+i
    let H i y := atR r (k i) y ∧ ¬ W y
    have sub i : Sub (H i) (B (pos r+k i)) := fun _ h => (ok r _).1 _ h.1
    have big i : g.large (H i) :=
      (g.split _ (ok r (k i)).2 W).resolve_left
        (lt (pos r+k i) (by unfold k; omega) _ (fun _ h => (ok r _).1 _ h.1) (fun _ h => h.2))
    have apart : Apart H := by
      intro i j y u v
      have := ap _ _ _ (sub _ _ u) (sub _ _ v)
      unfold k at this; omega
    obtain ⟨S,T,s,h,b,c⟩ := act H apart (fun i => task _ _ (sub i) (big i)) (fun _ _ m => m.2)
    refine ⟨S,⟨(pos r+(n+1),T),?_⟩,s,h,?_,fun i => ⟨c i,k i,fun _ w => ((b i).1 _ w).1⟩⟩
    · intro i
      change Sub (T i) (B (pos r+(n+1)+i)) ∧ _
      rw [Nat.add_assoc]
      exact ⟨(b i).1.trans (sub i),(b i).2⟩
    change pos r < pos r+(n+1)
    omega
  let r : Nat → R := Nat.rec start (fun _ v => (advance v).choose_spec.choose)
  let T i := (advance (r i)).choose
  let f i := pos (r i)
  have step i : Sub (T i) (atR (r i) 0) ∧ g.large (T i) ∧ f i < f (i+1) ∧
      ∀ j, Clear g.E (T i) (atR (r (i+1)) j) ∧ ∃ k, Sub (atR (r (i+1)) j) (atR (r i) k) :=
    (advance (r i)).choose_spec.choose_spec
  have inside i : Sub (T i) (B (f i)) := (step i).1.trans (zero _)
  have bound i : i ≤ f i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.lt_of_le_of_lt ih (step i).2.2.1
  have before (i j) (l : i < j) : f i < f j ∧ ∀ k, Clear g.E (T i) (atR (r j) k) := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases e : i=j
      · subst j; exact ⟨(step i).2.2.1,fun k => ((step i).2.2.2 k).1⟩
      obtain ⟨a,b⟩ := ih (by omega)
      refine ⟨Nat.lt_trans a (step j).2.2.1,?_⟩
      intro k
      obtain ⟨m,sm⟩ := ((step j).2.2.2 k).2
      exact (b m).shrink (.refl _) sm
  apply no
  refine ⟨Join T,?_,fun n => ⟨f n,bound n,T n,inside n,fun _ h => ⟨n,h⟩,(step n).2.1⟩⟩
  rintro x ⟨i,hx⟩ y ⟨j,hy⟩
  rcases Nat.lt_trichotomy i j with l|rfl|l
  · exact (before _ _ l).2 0 x hx y ((step j).1 y hy)
  · exact later _ _ (Nat.le_refl _) _ (inside _ _ hx) _ (inside _ _ hy)
  exact later _ _ (Nat.le_of_lt (before _ _ l).1) _ (inside _ _ hx) _ (inside _ _ hy)
end Scheme
end BudgetFusion
#print axioms BudgetFusion.Scheme.many
#print axioms BudgetFusion.Scheme.rows
