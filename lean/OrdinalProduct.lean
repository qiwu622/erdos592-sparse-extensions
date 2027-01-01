import OrdinalMeasure

/-! 逐层二分，不要求 p 或 Grupos 随组数单调。只用非空长度上的权重，
长度一时严格投影，免去空尾段的开销。基础定义与接口来自固定稿本 Rango。 -/
noncomputable section
open Set Ordinal
open scoped Ordinal
namespace Particion592.Rangos
universe u w
variable {Y : Type u} {s : Y → Y → Prop} {p : ℕ → Set Y → Prop}
variable {F D : Set (List Y)} {U : Set Y} {m k : ℕ} {a : Ordinal.{w}}

private theorem layers {X : Type u} {r : X → X → Prop} {S : Set X}
    (h : Alta r a S) (P : ℕ → X → Prop) (start : ∀ x ∈ S, P 0 x)
    (stop : ∀ x ∈ S, ¬ P (k+1) x) :
    ∃ t ≤ k, ∃ T ⊆ S, Alta r a T ∧ ∀ x ∈ T, P t x ∧ ¬ P (t+1) x := by
  induction k generalizing S with
  | zero => exact ⟨0,le_rfl,S,Subset.rfl,h,fun x hx => ⟨start x hx,stop x hx⟩⟩
  | succ k ih =>
    rcases h.dos_colores {x | P (k+1) x} with yes | no
    · exact ⟨k+1,le_rfl,_,inter_subset_left,yes,fun x hx => ⟨hx.2,stop x hx.1⟩⟩
    obtain ⟨t,le,T,sub,big,v⟩ := ih no (fun x hx => start x hx.1) (fun _ hx => hx.2)
    exact ⟨t,Nat.le_succ_of_le le,T,sub.trans sdiff_subset,big,v⟩

private theorem splitHead (h : Uniforme F U (m+1)) (d : Y) {l : List Y} (hl : l ∈ F) :
    l.headD d ∈ U ∧ l.headD d :: l.tail = l := by
  cases l with
  | nil => have e := (h [] hl).1; simp at e
  | cons => exact ⟨(h _ hl).2 _ List.mem_cons_self,rfl⟩

private theorem sameHead (h : Uniforme F U (m+1)) (d : Y) {y : Y} (sub : D ⊆ F)
    (big : Alta (List.Lex s) a (Fibra (fun l => l.headD d) D y))
    (irr : ∀ z, ¬ s z z) : Alta (List.Lex s) a (cola F y) := by
  let E := Fibra (fun l => l.headD d) D y
  have eq : ∀ l ∈ E, y :: l.tail = l := by
    intro l hl
    exact (congrArg (fun z => z :: l.tail) (show l.headD d = y from hl.2).symm).trans
      (splitHead h d (sub hl.1)).2
  have mono : ∀ l ∈ E, ∀ v ∈ E, List.Lex s l v → List.Lex s l.tail v.tail := by
    intro l hl v hv rel
    have u : List.Lex s (y :: l.tail) (y :: v.tail) := by rwa [eq l hl,eq v hv]
    cases u with
    | rel bad => exact (irr y bad).elim
    | cons t => exact t
  apply (big.imagen List.tail mono).subir
  rintro _ ⟨l,hl,rfl⟩
  change y :: l.tail ∈ F
  rw [eq l hl]
  exact sub hl.1

/-- W n k 用于长 n+1 的词。头预算 H 可任意给定，尾预算在左侧相加。 -/
theorem weighted_product (d : Y) (asym : ∀ {x y}, s x y → s y x → False)
    (free : ∀ y, p 0 {y}) (H : ℕ → Ordinal.{w}) (W : ℕ → ℕ → Ordinal.{w})
    (one : ∀ j ≤ k, H j ≤ W 0 j)
    (step : ∀ n < m, ∀ j ≤ k, ∀ t ≤ j, W n t + H (j-t) ≤ W (n+1) j)
    (head : ∀ j ≤ k, ∀ A ⊆ U, Alta s (H j) A → p (j+1) A)
    (h : Uniforme F U (m+1)) (big : Alta (List.Lex s) (W m k) F) :
    Grupos p (k+1) F := by
  let f := fun l : List Y => l.headD d
  have sub : f '' F ⊆ U := by
    rintro _ ⟨l,hl,rfl⟩
    exact (splitHead h d hl).1
  have zero : ∀ l ∈ F, Grupos p 0 (cola F (f l)) := by
    intro l hl
    refine .cero ⟨l.tail,?_⟩
    change l.headD d :: l.tail ∈ F
    rwa [(splitHead h d hl).2]
  induction m generalizing F k with
  | zero =>
    have inj : ∀ x ∈ F, ∀ y ∈ F, List.Lex s x y → s (f x) (f y) := by
      intro x hx y hy rel
      cases rel with
      | nil => have e := (h [] hx).1; simp at e
      | rel a => exact a
      | @cons z l v u =>
        have el : l = [] := List.length_eq_zero_iff.mp (Nat.succ.inj (h _ hx).1)
        have ev : v = [] := List.length_eq_zero_iff.mp (Nat.succ.inj (h _ hy).1)
        rw [el,ev] at u
        cases u
    have hp := head k le_rfl _ sub ((big.bajar (one k le_rfl)).imagen f inj)
    exact Grupos.anexar (m:=0) hp (by rintro _ ⟨l,hl,rfl⟩; exact zero l hl)
  | succ m ih =>
    by_contra bad
    have stop : ∀ l ∈ F, ¬ Grupos p (k+1) (cola F (f l)) := by
      intro l _ g
      have r : Grupos p (0+(k+1)) F := .anexar (free (f l)) (by rintro _ rfl; exact g)
      exact bad (by simpa using r)
    obtain ⟨t,le,D,inc,high,tag⟩ := layers big (fun j l => Grupos p j (cola F (f l))) zero stop
    have thin : ∀ y, ¬ Alta (List.Lex s) (W m t) (Fibra f D y) := by
      intro y u
      obtain ⟨l,hl⟩ := u.hay
      have eq : f l = y := hl.2
      subst y
      have tailU : Uniforme (cola F (f l)) U (m+1) := by
        intro v hv
        have e := h (f l :: v) hv
        exact ⟨Nat.succ.inj e.1,fun z hz => e.2 z (List.mem_cons_of_mem _ hz)⟩
      apply (tag l hl.1).2
      apply ih (fun j hj => one j (hj.trans le))
        (fun n hn j hj => step n (Nat.lt_succ_of_lt hn) j (hj.trans le))
        (fun j hj => head j (hj.trans le)) tailU
        (sameHead h d inc u (fun _ z => asym z z))
      · rintro _ ⟨v,hv,rfl⟩
        exact (splitHead tailU d hv).1
      · intro v hv
        refine .cero ⟨v.tail,?_⟩
        change v.headD d :: v.tail ∈ cola F (f l)
        rwa [(splitHead tailU d hv).2]
    have weak : ∀ x ∈ D, ∀ y ∈ D, List.Lex s x y → f x = f y ∨ s (f x) (f y) := by
      intro x hx y _ rel
      cases rel with
      | nil => have e := (h _ (inc hx)).1; simp at e
      | rel a => exact .inr a
      | cons => exact .inl rfl
    have highHead := (high.bajar (step m (Nat.lt_succ_self _) k le_rfl t le)).producto (s:=s) f asym weak thin
    have hp := head _ (Nat.sub_le k t) _ ((image_mono inc).trans sub) highHead
    have g : Grupos p (k-t+1+t) F := .anexar hp (by
      rintro _ ⟨l,hl,rfl⟩
      exact (tag l hl).1)
    rw [show k-t+1+t=k+1 by omega] at g
    exact bad g

variable {N R : Ordinal.{w}}

/-- 所有小于长度的有限倍都能左吸收时，小尾段可以移到各头项之后。 -/
theorem weight_step (absorb : ∀ i : ℕ, i ≤ m+1 → R*i + N = N) {t : ℕ} (le : t ≤ k) :
    N*t + R*((m+1 : ℕ) : Ordinal.{w}) + (N*((k-t : ℕ) : Ordinal.{w})+R) ≤
      N*k + R*((m+2 : ℕ) : Ordinal.{w}) := by
  have commute : R*((m+1 : ℕ) : Ordinal.{w}) + N*((k-t : ℕ) : Ordinal.{w}) ≤
      N*((k-t : ℕ) : Ordinal.{w}) + R*((m+1 : ℕ) : Ordinal.{w}) := by
    cases k-t with
    | zero => simp
    | succ n =>
      have expand : N*((n+1 : ℕ) : Ordinal.{w}) = N + N*n := by
        rw [Nat.add_comm, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      rw [expand, ← add_assoc, absorb _ le_rfl]
      exact le_self_add
  have sum : N*t + N*((k-t : ℕ) : Ordinal.{w}) = N*k := by
    rw [← mul_add, ← Nat.cast_add, Nat.add_sub_of_le le]
  rw [← add_assoc, add_assoc (N*_), show m+2=m+1+1 from rfl, Nat.cast_succ (m+1),
    mul_add R _ 1, mul_one, ← add_assoc (N*k)]
  apply add_le_add_left
  rw [← sum, add_assoc (N*_) (N*_)]
  exact add_le_add_right commute _

theorem tight_product (d : Y) (asym : ∀ {x y}, s x y → s y x → False)
    (free : ∀ y, p 0 {y}) (absorb : ∀ i : ℕ, i ≤ m → R*i + N = N)
    (small : ∀ j ≤ k, ∀ A ⊆ U, ¬ p (j+1) A → ¬ Alta s (N*j+R) A)
    (h : Uniforme F U (m+1)) (bad : ¬ Grupos p (k+1) F) :
    ¬ Alta (List.Lex s) (N*k+R*((m+1 : ℕ) : Ordinal.{w})) F := by
  intro high
  apply bad
  refine weighted_product (s:=s) d asym free (fun j => N*j+R)
    (fun n j => N*j+R*((n+1 : ℕ) : Ordinal.{w})) ?_ ?_ ?_ h high
  · intro j _; simp
  · intro n hn j _ t ht
    exact weight_step (m:=n) (fun i hi => absorb i (hi.trans hn)) ht
  · intro j hj A inc a
    exact Classical.byContradiction fun z => small j hj A inc z a

theorem tight_lt_old (N : Ordinal.{w}) (pos : 0 < R) (m k : ℕ) :
    N*k+R*(m : Ordinal.{w}) < N*k+R*((m+1 : ℕ) : Ordinal.{w}) := by
  rw [Nat.cast_succ,mul_add,mul_one,← add_assoc]
  exact lt_add_of_pos_right _ pos

theorem cota_producto (d : Y) (asym : ∀ {y z}, s y z → s z y → False)
    (p : ℕ → Set Y → Prop) (vacio : ∀ y, p 0 {y})
    (hr : 0 < R) (ab : ∀ j : ℕ, R*j + N = N)
    (pequeno : ∀ j ≤ k, ∀ A ⊆ U, ¬ p (j+1) A → ¬ Alta s (N*j+R) A)
    (h : Uniforme F U m) (no : ¬ Grupos p (k+1) F) :
    ¬ Alta (List.Lex s) (N*k+R*((m+1 : ℕ) : Ordinal.{w})) F := by
  intro high
  cases m with
  | zero =>
    have positive : (0 : Ordinal.{w}) < N*k+R*((0+1 : ℕ) : Ordinal.{w}) := by
      simpa using hr.trans_le (le_add_self : R ≤ N*k+R)
    have two := high.bloques positive 2
    cases two with
    | paso i j a p c =>
      cases c with
      | paso ii _ _ q _ =>
        obtain ⟨x,hx⟩ := p.hay
        obtain ⟨y,hy⟩ := q.hay
        have r := a x hx y (ii hy)
        rw [List.length_eq_zero_iff.mp (h x (i hx)).1,
          List.length_eq_zero_iff.mp (h y (j (ii hy))).1] at r
        cases r
  | succ n =>
    exact tight_product (s:=s) d asym vacio (fun i _ => ab i) pequeno h no
      (high.bajar (tight_lt_old N hr (n+1) k).le)

end Particion592.Rangos
#print axioms Particion592.Rangos.weighted_product
#print axioms Particion592.Rangos.tight_product
#print axioms Particion592.Rangos.tight_lt_old
#print axioms Particion592.Rangos.cota_producto
