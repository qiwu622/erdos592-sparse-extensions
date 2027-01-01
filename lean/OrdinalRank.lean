import Mathlib.SetTheory.Ordinal.Principal

/-! 定义、构造器与对外名称沿用固定稿本 Rango.lean（见 verification/ordinal-source.sha256）。
本文件重新证明所需接口。链可按覆盖拆分并精确计数，投影只要求在中间含高秩块时严格。
不假设源关系是线序、传递或良基。 -/
noncomputable section
open Set Ordinal
open scoped Ordinal
namespace Particion592.Rangos
universe w

universe u v

variable {X : Type u} {Y : Type v}
variable {r : X → X → Prop} {s : Y → Y → Prop}
variable {P Q : Set X → Prop} {S T A B : Set X} {a b : Ordinal.{w}}

def Antes (r : X → X → Prop) (A B : Set X) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, r x y

inductive Cadena (r : X → X → Prop) (P : Set X → Prop) : Set X → ℕ → Prop where
  | cero (S : Set X) : Cadena r P S 0
  | paso {S A B : Set X} {n : ℕ} : A ⊆ S → B ⊆ S → Antes r A B → P A → Cadena r P B n →
      Cadena r P S (n+1)

def Alta (r : X → X → Prop) (a : Ordinal.{w}) (S : Set X) : Prop :=
  S.Nonempty ∧ ∀ b < a, ∀ n, Cadena r (Alta r b) S n
termination_by a

def Fibra (f : X → Y) (S : Set X) (y : Y) : Set X := {x | x ∈ S ∧ f x = y}

def Copia (r : X → X → Prop) (S : Set X) (a : Ordinal.{w}) : Prop :=
  ∃ f : Ordinal.{w} → X, (∀ i < a, f i ∈ S) ∧ ∀ i j, i < j → j < a → r (f i) (f j)

def Creciente (r : X → X → Prop) (S : Set X) (f : X → Ordinal.{w}) :=
  ∀ x ∈ S, ∀ y ∈ S, r x y → f x < f y

def cola (F : Set (List Y)) (y : Y) : Set (List Y) := {l | y::l ∈ F}

inductive Grupos (p : ℕ → Set Y → Prop) : ℕ → Set (List Y) → Prop where
  | cero {F : Set (List Y)} : F.Nonempty → Grupos p 0 F
  | anexar {n m : ℕ} {U : Set Y} {F : Set (List Y)} :
      p n U → (∀ y ∈ U, Grupos p m (cola F y)) → Grupos p (n+m) F

def Uniforme (F : Set (List Y)) (U : Set Y) (m : ℕ) :=
  ∀ l ∈ F, l.length = m ∧ ∀ y ∈ l, y ∈ U

theorem Alta.hay (h : Alta r a S) : S.Nonempty := (
  (Alta.eq_1 r a S).mp h).1

theorem Alta.bloques (h : Alta r a S) (i : b < a) (n : ℕ) : Cadena r (Alta r b) S n :=
  ((Alta.eq_1 r a S).mp h).2 b i n

theorem Alta.bajar (h : Alta r a S) (i : b ≤ a) : Alta r b S :=
  (Alta.eq_1 _ _ _).mpr ⟨h.hay,fun _ j => h.bloques (j.trans_le i)⟩

theorem Cadena.liftChain {n} (h : Cadena r P S n) (inc : S ⊆ T)
    (push : ∀ U ⊆ S, P U → Q U) : Cadena r Q T n := by
  induction h generalizing T with
  | cero => exact .cero T
  | paso i j g p _ ih =>
    exact .paso (i.trans inc) (j.trans inc) g (push _ i p)
      (ih Subset.rfl (fun U u => push U (u.trans j)))

theorem Cadena.subir {n} (h : Cadena r P S n) (i : S ⊆ T) : Cadena r P T n :=
  h.liftChain i fun _ _ => id

theorem Alta.subir (h : Alta r a S) (i : S ⊆ T) : Alta r a T :=
  (Alta.eq_1 _ _ _).mpr ⟨h.hay.mono i,fun _ lt n => (h.bloques lt n).subir i⟩

/-- 每块选择一个颜色，两个子链的长度和恰等于原长度。允许两色重叠。 -/
theorem Cadena.shuffle {n} (h : Cadena r P S n) (A B : Set X)
    (split : ∀ U ⊆ S, P U → Q (U ∩ A) ∨ Q (U ∩ B)) :
    ∃ i j, i+j=n ∧ Cadena r Q (S ∩ A) i ∧ Cadena r Q (S ∩ B) j := by
  induction h with
  | cero => exact ⟨0,0,rfl,.cero _,.cero _⟩
  | @paso S U V n iu iv sep p _ ih =>
    obtain ⟨i,j,e,left,right⟩ := ih (fun D hD => split D (hD.trans iv))
    have join : ∀ C : Set X, ∀ k, Q (U ∩ C) → Cadena r Q (V ∩ C) k →
        Cadena r Q (S ∩ C) (k+1) := fun _ _ q c =>
      .paso (fun _ hx => ⟨iu hx.1,hx.2⟩) (fun _ hx => ⟨iv hx.1,hx.2⟩)
        (fun x hx y hy => sep x hx.1 y hy.1) q c
    rcases split U iu p with x | y
    · exact ⟨i+1,j,by omega,join A i x left,right.subir (fun _ hx => ⟨iv hx.1,hx.2⟩)⟩
    · exact ⟨i,j+1,by omega,left.subir (fun _ hx => ⟨iv hx.1,hx.2⟩),join B j y right⟩

theorem Cadena.trim {m n} (h : Cadena r P S n) (le : m ≤ n) : Cadena r P S m := by
  induction h generalizing m with
  | cero => obtain rfl := Nat.eq_zero_of_le_zero le; exact .cero _
  | paso u v g p _ ih =>
    cases m with
    | zero => exact .cero _
    | succ m => exact .paso u v g p (ih (Nat.le_of_succ_le_succ le))

/-- 正秩的失败等价于某一低秩下链长存在统一上界。 -/
theorem chain_limit (ha : 0 < a) (fail : ¬ Alta r a S) :
    ∃ b < a, ∃ m, ∀ n, Cadena r (Alta r b) S n → n < m := by
  by_contra! unbounded
  have chains : ∀ b < a, ∀ m, Cadena r (Alta r b) S m := by
    intro d lt m
    obtain ⟨_,c,le⟩ := unbounded d lt m
    exact c.trim le
  apply fail
  rw [Alta]
  refine ⟨?_,chains⟩
  cases chains 0 ha 1 with
  | paso u _ _ p _ => exact p.hay.mono u

/-- 有限并原理的二元形式。无需不交性。 -/
theorem Alta.cover (h : Alta r a S) (cov : S ⊆ A ∪ B) : Alta r a A ∨ Alta r a B := by
  induction a using WellFoundedLT.induction generalizing S A B with
  | ind a ih =>
    by_cases pos : 0 < a
    · by_contra! fail
      obtain ⟨b,b_lt,m,l⟩ := chain_limit pos fail.1
      obtain ⟨c,c_lt,n,g⟩ := chain_limit pos fail.2
      have lt := max_lt b_lt c_lt
      have split : ∀ U ⊆ S, Alta r (max b c) U →
          Alta r (max b c) (U ∩ A) ∨ Alta r (max b c) (U ∩ B) := by
        intro U sub big
        apply ih _ lt big
        intro x hx
        exact (cov (sub hx)).imp (And.intro hx) (And.intro hx)
      obtain ⟨i,j,e,u,v⟩ := (h.bloques lt (m+n)).shuffle A B split
      have l' := l i (u.liftChain inter_subset_right fun _ _ high => high.bajar (le_max_left _ _))
      have g' := g j (v.liftChain inter_subset_right fun _ _ high => high.bajar (le_max_right _ _))
      omega
    · have zero : ∀ D : Set X, D.Nonempty → Alta r a D := by
        intro D ne
        rw [Alta]
        exact ⟨ne,fun _ lt => (pos (zero_le.trans_lt lt)).elim⟩
      obtain ⟨x,hx⟩ := h.hay
      exact (cov hx).imp (fun z => zero _ ⟨x,z⟩) (fun z => zero _ ⟨x,z⟩)

theorem Alta.dos_colores (h : Alta r a S) (A : Set X) :
    Alta r a (S ∩ A) ∨ Alta r a (S \ A) := by
  apply h.cover
  intro x hx
  exact (Classical.em (x ∈ A)).imp (And.intro hx) (And.intro hx)

theorem Alta.finite_cover (h : Alta r a S) (f : Y → Set X) (t : Finset Y)
    (cover : ∀ x ∈ S, ∃ y ∈ t, x ∈ f y) : ∃ y ∈ t, Alta r a (f y) := by
  classical
  induction t using Finset.induction_on generalizing S with
  | empty =>
    obtain ⟨x,hx⟩ := h.hay
    obtain ⟨y,hy,_⟩ := cover x hx
    exact (Finset.notMem_empty y hy).elim
  | @insert y t _ ih =>
    rcases h.dos_colores (f y) with hit | miss
    · exact ⟨y,Finset.mem_insert_self _ _,hit.subir inter_subset_right⟩
    obtain ⟨z,mem,big⟩ := ih miss (by
      intro x hx
      obtain ⟨z,hz,hf⟩ := cover x hx.1
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact (hx.2 hf).elim
      exact ⟨z,hz,hf⟩)
    exact ⟨z,Finset.mem_insert_of_mem mem,big⟩

theorem Alta.pocos_colores (h : Alta r a S) (f : X → ℕ) (n : ℕ) (k : ∀ x ∈ S, f x < n) :
    ∃ j < n, Alta r a (Fibra f S j) := by
  simpa only [Finset.mem_range] using h.finite_cover (Fibra f S) (Finset.range n)
    (fun x hx => ⟨f x,Finset.mem_range.mpr (k _ hx),hx,rfl⟩)

/-- 目标只要求每个点之前（含自己）有有限个可能的像。 -/
theorem Alta.finite_prefix (h : Alta r (a+1) S) (f : X → Y)
    (finite : ∀ y ∈ S, ∃ t : Finset Y, ∀ x ∈ S, r x y → f x ∈ t) :
    ∃ j, Alta r a (Fibra f S j) := by
  cases h.bloques (lt_add_of_pos_right a zero_lt_one) 2 with
  | @paso _ U V _ i j g p c =>
    cases c with
    | paso u _ _ q _ =>
      obtain ⟨x,hx⟩ := q.hay
      obtain ⟨t,ok⟩ := finite _ (j (u hx))
      obtain ⟨z,_,big⟩ := p.finite_cover (Fibra f S) t (fun y hy =>
        ⟨f y,ok y (i hy) (g _ hy x (u hx)),i hy,rfl⟩)
      exact ⟨z,big⟩

theorem Alta.suma_numerable (h : Alta r (a+1) S) (f : X → ℕ)
    (hmono : ∀ x ∈ S, ∀ y ∈ S, r x y → f x ≤ f y) : ∃ j, Alta r a (Fibra f S j) :=
  h.finite_prefix f (fun y hy => ⟨Finset.range (f y+1), fun x hx k =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hmono x hx y hy k))⟩)

end Particion592.Rangos
#print axioms Particion592.Rangos.Alta.finite_cover
#print axioms Particion592.Rangos.Alta.finite_prefix
