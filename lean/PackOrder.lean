import PackTriangle

/-! 在原生 Lean 上以有限元组的字典序表示 ω 的有限次幂。 -/
namespace PackFinite
open PackTriangle
variable {n : Nat}

def push (a : Nat) (x : Path n) : Path (n+1) := Fin.cases a x
def tl (x : Path (n+1)) : Path n := fun i => x i.succ
@[simp] theorem push_z (a) (x : Path n) : push a x 0 = a := rfl
@[simp] theorem push_s (a) (x : Path n) (i : Fin n) : push a x i.succ = x i := rfl
@[simp] theorem tl_push (a) (x : Path n) : tl (push a x) = x := rfl
@[simp] theorem push_tl (x : Path (n+1)) : push (x 0) (tl x) = x := by
  funext i
  cases i using Fin.cases <;> rfl
theorem empty_eq (x y : Path 0) : x = y := by funext i; exact Fin.elim0 i

def Lex : {m : Nat} → Path m → Path m → Prop
  | 0, _, _ => False
  | _+1,x,y => x 0 < y 0 ∨ (x 0 = y 0 ∧ Lex (tl x) (tl y))

theorem lex_push {a b} {x y : Path n} : Lex (push a x) (push b y) ↔
    a < b ∨ a = b ∧ Lex x y := by rw [Lex]; rfl
theorem Lex.head {x y : Path (n+1)} (h : Lex x y) : x 0 ≤ y 0 := by
  rw [Lex] at h
  exact h.elim Nat.le_of_lt (fun t => Nat.le_of_eq t.1)
theorem Lex.tail {x y : Path (n+1)} (h : Lex x y) (e : x 0 = y 0) : Lex (tl x) (tl y) := by
  rw [Lex] at h
  exact h.elim (fun s => (Nat.ne_of_lt s e).elim) And.right
theorem Lex.trans {x y z : Path n} (p : Lex x y) (q : Lex y z) : Lex x z := by
  induction n with
  | zero => exact False.elim p
  | succ n ih =>
    rw [Lex] at p q ⊢
    rcases p with l|⟨e,p⟩ <;> rcases q with r|⟨f,q⟩
    · exact .inl (Nat.lt_trans l r)
    · exact .inl (f ▸ l)
    · exact .inl (e.symm ▸ r)
    exact .inr ⟨e.trans f,ih p q⟩

def Emb (f : Path n → Path n) := ∀ x y, Lex x y → Lex (f x) (f y)

theorem Emb.comp {f g : Path n → Path n} (hf : Emb f) (hg : Emb g) : Emb (f ∘ g) :=
  fun _ _ p => hf _ _ (hg _ _ p)
theorem min_exists (S : Path n → Prop) (h : ∃ x, S x) :
    ∃ x, S x ∧ ∀ y, S y → ¬ Lex y x := by
  induction n with
  | zero =>
    obtain ⟨x,p⟩ := h
    exact ⟨x,p,fun _ _ t => t⟩
  | succ n ih =>
    let Q (a : Nat) := ∃ x : Path n, S (push a x)
    have existsMin (a : Nat) (ha : Q a) : ∃ b, Q b ∧ ∀ c, Q c → ¬ c < b := by
      induction a using Nat.strongRecOn with
      | ind a ih =>
        by_cases low : ∃ k < a, Q k
        · obtain ⟨k,t,p⟩ := low
          exact ih k t p
        exact ⟨a,ha,fun c hc t => low ⟨c,t,hc⟩⟩
    obtain ⟨x,p⟩ := h
    obtain ⟨b,v,r⟩ := existsMin (x 0) ⟨tl x,by rwa [push_tl]⟩
    obtain ⟨w,hw,s⟩ := ih (fun z => S (push b z)) v
    refine ⟨push b w,hw,?_⟩
    intro y hy lt
    rw [Lex,push_z,tl_push] at lt
    rcases lt with u|⟨e,t⟩
    · exact r (y 0) ⟨tl y,by rwa [push_tl]⟩ u
    exact s (tl y) (by rwa [← e,push_tl]) t

theorem Emb.large {f : Path n → Path n} (h : Emb f) (x) : ¬ Lex (f x) x := by
  intro bad
  obtain ⟨y,u,v⟩ := min_exists (fun z => Lex (f z) z) ⟨x,bad⟩
  exact v _ (h _ _ u) u

def Big : {m : Nat} → (Path m → Prop) → Prop
  | 0, S => ∃ x, S x
  | _+1,S => ∀ a : Nat, ∃ b > a, Big (fun x => S (push b x))

theorem Big.mono {S T : Path n → Prop} (h : Big S) (sub : ∀ x, S x → T x) : Big T := by
  induction n with
  | zero =>
    obtain ⟨x,t⟩ := h
    exact ⟨x,sub x t⟩
  | succ n ih =>
    intro a
    obtain ⟨b,hb,s⟩ := h a
    exact ⟨b,hb,ih s (fun x => sub _)⟩

theorem Big.mem {S : Path n → Prop} (h : Big S) : ∃ x, S x := by
  induction n with
  | zero => exact h
  | succ n ih =>
    obtain ⟨b,_,s⟩ := h 0
    obtain ⟨x,p⟩ := ih s
    exact ⟨_,p⟩

def Rising (s : Nat → Nat) := ∀ ⦃i j⦄, i < j → s i < s j
theorem Rising.bound {s} (h : Rising s) (i) : i ≤ s i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => exact Nat.lt_of_le_of_lt ih (h (Nat.lt_succ_self i))
theorem increasing_picks (P : Nat → Prop) (p : ∀ a, ∃ b > a, P b) :
    ∃ s, Rising s ∧ ∀ i, P (s i) := by
  let g a := Classical.choose (p a)
  have t (a) : a < g a ∧ P (g a) := Classical.choose_spec (p a)
  let s : Nat → Nat := Nat.rec (g 0) (fun _ => g)
  refine ⟨s,?_,?_⟩
  · intro i j lt
    induction j with
    | zero => omega
    | succ j ih =>
      have q : s j < s (j+1) := (t _).1
      by_cases e : i = j
      · exact e.symm ▸ q
      exact Nat.lt_trans (ih (by omega)) q
  intro i
  cases i
  · exact (t 0).2
  exact (t _).2

theorem Big.copy {S : Path n → Prop} (h : Big S) : ∃ f, Emb f ∧ ∀ x, S (f x) := by
  induction n with
  | zero =>
    obtain ⟨x,hx⟩ := h
    exact ⟨fun _ => x,fun _ _ p => p,fun _ => hx⟩
  | succ n ih =>
    obtain ⟨s,p,q⟩ := increasing_picks (fun i => Big (fun x => S (push i x))) h
    let g i := Classical.choose (ih (q i))
    have t i : Emb (g i) ∧ ∀ x, S (push (s i) (g i x)) := Classical.choose_spec (ih (q i))
    refine ⟨fun x => push (s (x 0)) (g (x 0) (tl x)),?_,fun _ => (t _).2 _⟩
    intro x y xy
    rw [Lex] at xy
    apply lex_push.mpr
    rcases xy with u|⟨e,v⟩
    · exact .inl (p u)
    rw [e]
    exact .inr ⟨rfl,(t _).1 _ _ v⟩

theorem prefix_shift (x : Path n) :
    ∃ g, Emb g ∧ ∀ y, g y = x ∨ Lex x (g y) := by
  cases n with
  | zero => exact ⟨id,fun _ _ h => h,fun _ => .inl (empty_eq _ _)⟩
  | succ n =>
    refine ⟨fun y => push (x 0 + 1 + y 0) (tl y),?_,?_⟩
    · intro y z h
      rw [Lex] at h
      exact lex_push.mpr (h.imp (Nat.add_lt_add_left · _) (fun p => ⟨congrArg _ p.1,p.2⟩))
    intro y
    right
    rw [Lex]; dsimp only [push_z]
    exact .inl (by omega)

theorem bounded_max {V : Type} (v : V) (f : V → Nat) (k) (h : ∀ x, f x ≤ k) :
    ∃ u, ∀ x, f x ≤ f u := by
  induction k with
  | zero => exact ⟨v,fun x => Nat.le_trans (h x) (Nat.zero_le _)⟩
  | succ k ih =>
    by_cases e : ∃ u, f u = k+1
    · obtain ⟨u,t⟩ := e
      exact ⟨u,fun x => t.symm ▸ h x⟩
    exact ih (fun x => Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (h x) (fun t => e ⟨x,t⟩)))

theorem big_of_emb {S : Path n → Prop} (f) (h : Emb f) (mem : ∀ x, S (f x)) : Big S := by
  induction n with
  | zero => exact ⟨_,mem (fun _ => 0)⟩
  | succ n ih =>
    intro a
    let u (x : Path n) := f (push (a+1) x)
    let z : Path n := fun _ => 0
    have cap (x) : u x 0 ≤ f (push (a+2) z) 0 :=
      (h _ _ (lex_push.mpr (.inl (Nat.lt_succ_self _)))).head
    obtain ⟨w,hi⟩ := bounded_max z (fun x => u x 0) _ cap
    have lt : a < u w 0 := by
      apply Nat.le_of_not_gt
      intro t
      exact h.large (push (a+1) w) (by rw [Lex]; exact .inl t)
    obtain ⟨g,r,v⟩ := prefix_shift w
    have key x : u (g x) 0 = u w 0 := by
      apply Nat.le_antisymm (hi _)
      rcases v x with e|q
      · rw [e]; exact Nat.le_refl _
      exact (h _ _ (lex_push.mpr (.inr ⟨rfl,q⟩))).head
    refine ⟨_,lt,ih (fun x => tl (u (g x))) ?_ ?_⟩
    · intro x y p
      have c : Lex (u (g x)) (u (g y)) := h _ _ (lex_push.mpr (.inr ⟨rfl,r _ _ p⟩))
      exact c.tail ((key _).trans (key _).symm)
    intro x
    change S (push (u w 0) (tl (u (g x))))
    rw [← key x,push_tl]
    exact mem _

theorem big_iff (S : Path n → Prop) : Big S ↔ ∃ f, Emb f ∧ ∀ x, S (f x) :=
  ⟨Big.copy,fun ⟨f,p,q⟩ => big_of_emb f p q⟩

end PackFinite
#print axioms PackFinite.big_iff
