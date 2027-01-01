import PackOrder

/-! 二色无限 Ramsey 定理的逐层抽取，以及任意有限族的同时抽取。 -/
namespace PackFinite
open PackTriangle
variable {n : Nat}

abbrev Pool := Nat → Prop
def High (A : Pool) := ∀ a, ∃ b > a, A b
def Sub (A B : Pool) := ∀ i, A i → B i
def InPool (A : Pool) (x : Path n) := ∀ i, A (x i)
def SameOn (A : Pool) (P : Path n → Prop) :=
  ∃ b : Prop, ∀ x, Ordered x → InPool A x → (P x ↔ b)
theorem SameOn.sub {A B : Pool} {P : Path n → Prop} (h : SameOn A P) (s : Sub B A) :
    SameOn B P := by
  obtain ⟨b,k⟩ := h
  exact ⟨b,fun x ox hx => k x ox (fun i => s _ (hx i))⟩
theorem Rising.le {s} (h : Rising s) {i j} (t : i ≤ j) : s i ≤ s j := by
  by_cases e : i = j
  · rw [e]; exact Nat.le_refl _
  exact Nat.le_of_lt (h (Nat.lt_of_le_of_ne t e))
theorem Rising.reflect {s} (h : Rising s) {i j} (t : s i < s j) : i < j :=
  Nat.lt_of_not_ge (fun u => Nat.not_le_of_gt t (h.le u))

theorem tail_ord {x : Path (n+1)} (o : Ordered x) : Ordered (tl x) :=
  fun i j t => o i.succ j.succ (Nat.succ_lt_succ t)
theorem ord_push {x : Path n} (o : Ordered x) {a} (h : ∀ i, a < x i) :
    Ordered (push a x) := by
  intro i j lt
  cases j using Fin.cases with
  | zero => exact False.elim (Nat.not_lt_zero i.val lt)
  | succ j =>
    cases i using Fin.cases with
    | zero => exact h j
    | succ i => exact o i j (Nat.lt_of_succ_lt_succ lt)

theorem one_colour (p : Nat → Prop) :
    ∃ B, High B ∧ ∃ b : Prop, ∀ i, B i → (p i ↔ b) := by
  by_cases h : High p
  · exact ⟨p,h,True,fun _ q => iff_true_intro q⟩
  obtain ⟨c,w⟩ := Classical.not_forall.mp h
  exact ⟨fun i => c < i,fun a => ⟨a+c+1,by omega,by omega⟩,
    False,fun i hi => iff_false_intro (fun q => w ⟨i,hi,q⟩)⟩

theorem ramsey (A : Pool) (ha : High A) (P : Path n → Prop) :
    ∃ B, High B ∧ Sub B A ∧ SameOn B P := by
  induction n generalizing A with
  | zero =>
    refine ⟨A,ha,fun _ => id,P (fun _ => 0),fun x _ _ => ?_⟩
    rw [empty_eq x (fun _ => 0)]
  | succ n ih =>
    let U := {C : Pool // High C}
    let start : U := ⟨A,ha⟩
    let g (C : U) := Classical.choose (C.property 0)
    have here (C : U) : C.val (g C) := (Classical.choose_spec (C.property 0)).2
    have step (C : U) : ∃ D : U, (∀ i, D.val i → C.val i ∧ g C < i) ∧
        SameOn D.val (fun x => P (push (g C) x)) := by
      have h : High (fun i => C.val i ∧ g C < i) := by
        intro a
        obtain ⟨b,u,v⟩ := C.property (a+g C)
        exact ⟨b,by omega,v,by omega⟩
      obtain ⟨B,b,s,r⟩ := ih _ h (fun x => P (push (g C) x))
      exact ⟨⟨B,b⟩,s,r⟩
    let seq : Nat → U := Nat.rec start (fun _ C => Classical.choose (step C))
    let a i := g (seq i)
    have useStep (i) : (∀ k, (seq (i+1)).val k → (seq i).val k ∧ a i < k) ∧
        SameOn (seq (i+1)).val (fun x => P (push (a i) x)) :=
      Classical.choose_spec (step (seq i))
    have down (i j : Nat) (t : i ≤ j) : Sub (seq j).val (seq i).val := by
      induction j with
      | zero =>
        have e : i = 0 := by omega
        subst i; exact fun _ => id
      | succ j hj =>
        by_cases e : i = j+1
        · subst i; exact fun _ => id
        exact fun k hk => hj (by omega) k (((useStep j).1 k hk).1)
    have rising : Rising a := fun {i j} t =>
      ((useStep i).1 _ (down (i+1) j t _ (here (seq j)))).2
    let p i := Classical.choose (useStep i).2
    obtain ⟨B,hb,b,h⟩ := one_colour p
    let D := fun k => ∃ i, B i ∧ a i = k
    refine ⟨D,?_,?_,b,?_⟩
    · intro k
      obtain ⟨i,t,u⟩ := hb k
      exact ⟨a i,Nat.lt_of_lt_of_le t (rising.bound i),i,u,rfl⟩
    · rintro _ ⟨i,_,rfl⟩
      exact down 0 i (Nat.zero_le _) _ (here (seq i))
    intro x ox hx
    obtain ⟨i,bi,e⟩ := hx 0
    have mem : InPool (seq (i+1)).val (tl x) := by
      intro k
      obtain ⟨j,_,u⟩ := hx k.succ
      have t : a i < a j := by rw [e,u]; exact ox _ _ (Nat.succ_pos k.val)
      unfold tl
      rw [← u]
      exact down (i+1) j (rising.reflect t) _ (here (seq j))
    have w : P (push (a i) (tl x)) ↔ p i :=
      Classical.choose_spec (useStep i).2 (tl x) (tail_ord ox) mem
    rw [e,push_tl] at w
    exact w.trans (h _ bi)

theorem all_high : High (fun _ => True) := fun a => ⟨a+1,Nat.lt_succ_self _,trivial⟩

def Covered {V : Type} (L : List V) := ∀ v, v ∈ L
theorem finite_ramsey {V : Type} (A : Pool) (ha : High A) (P : V → Path n → Prop)
    (L : List V) : ∃ B, High B ∧ Sub B A ∧ ∀ v ∈ L, SameOn B (P v) := by
  induction L generalizing A with
  | nil => exact ⟨A,ha,fun _ => id,by simp⟩
  | cons v l ih =>
    obtain ⟨B,b,t,r⟩ := ramsey A ha (P v)
    obtain ⟨C,c,s,f⟩ := ih B b
    refine ⟨C,c,fun x h => t _ (s _ h),?_⟩
    intro i mem
    rcases List.mem_cons.mp mem with eq|q
    · subst i; exact r.sub s
    exact f i q

theorem tables (n m : Nat) : ∃ L : List (Fin n → Fin m), Covered L := by
  induction n with
  | zero =>
    let x : Fin 0 → Fin m := Fin.elim0
    refine ⟨[x],fun y => List.mem_singleton.mpr ?_⟩
    funext i; exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨L,h⟩ := ih
    refine ⟨(List.finRange m).flatMap (fun i => L.map (fun y => (Fin.cases i y : Fin (n+1) → Fin m))),?_⟩
    intro x
    apply List.mem_flatMap.mpr
    refine ⟨x 0,by simp,List.mem_map.mpr ⟨fun i => x i.succ,h _,?_⟩⟩
    funext j
    cases j using Fin.cases <;> rfl
end PackFinite
#print axioms PackFinite.finite_ramsey
