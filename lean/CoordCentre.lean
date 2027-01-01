import CoordZig

/-! 中段的 A 在 B 之前。删除 C 后它们各归入一个游程，外部合并只能抬高上界。 -/
namespace Audit592.Coord.Corner
open Codes Threshold
variable {a b i j h k : Nat} {p m q s t : Moves} {w : List Nat}

def Ceiling (i h : Nat) (s : Moves) := ∀ x ∈ s, x.1=i → x.2 ≤ h

theorem Ceiling.up (c : Ceiling i h s) (l : h≤k) : Ceiling i k s :=
  fun x t e => Nat.le_trans (c x t e) l

theorem Ceiling.app (u : Ceiling i h s) (v : Ceiling i h t) : Ceiling i h (s++t) := by
  intro x e
  exact (List.mem_append.mp e).elim (u x) (v x)

theorem Miss.ceil (m : Miss i s) (h : Nat) : Ceiling i h s := fun x t e => (m x t e).elim

theorem Ceiling.prepend (c : Ceiling i h s) (e : j=i → k≤h) :
    Ceiling i h (prependRun Nat.max j k s) := by
  cases s with
  | nil => exact List.forall_mem_cons.mpr ⟨e,by simp⟩
  | cons y s =>
    obtain ⟨l,r⟩ := y
    rw [prependRun]
    split
    · rename_i p
      subst j
      obtain ⟨u,v⟩ := List.forall_mem_cons.mp c
      exact List.forall_mem_cons.mpr ⟨fun g => Nat.max_le.mpr ⟨e g,u g⟩,v⟩
    exact List.forall_mem_cons.mpr ⟨e,c⟩

theorem Ceiling.taped (c : Ceiling i h s) (a b : Nat) : Ceiling i h (tape a b s) := by
  induction s with
  | nil => exact c
  | cons x s ih =>
    obtain ⟨j,k⟩ := x
    obtain ⟨u,v⟩ := List.forall_mem_cons.mp c
    by_cases p : j=a ∨ j=b
    · rw [visible _ _ p]; exact (ih v).prepend u
    rw [hidden _ _ (by omega : j≠a) (by omega : j≠b)]
    exact ih v

theorem one_side (e : i=0 ∨ i=1) (g : ∀ x ∈ s, x.1=i ∨ x.1=2)
    (v : Has i s) (q : Moves) :
    ∃ h, Ceiling i h s ∧ tape 0 1 (s++q) = prependRun Nat.max i h (tape 0 1 q) := by
  induction s with
  | nil => obtain ⟨_,u,_⟩ := v; contradiction
  | cons x s ih =>
    obtain ⟨a,k⟩ := x
    obtain ⟨y,l⟩ := List.forall_mem_cons.mp g
    change a=i ∨ a=2 at y
    rw [List.cons_append]
    rcases y with rfl|rfl
    · rw [visible _ _ e]
      by_cases has : Has a s
      · obtain ⟨h,c,r⟩ := ih l has
        refine ⟨max k h,List.forall_mem_cons.mpr ⟨fun _ => Nat.le_max_left _ _,
          c.up (Nat.le_max_right _ _)⟩,?_⟩
        rw [r]
        cases tape 0 1 q with
        | nil => simp [prependRun]
        | cons z t =>
          obtain ⟨b,u⟩ := z
          by_cases f : a=b
          · subst b; simp [prependRun,Nat.max_assoc]
          simp [prependRun,f]
      have miss := miss_of_not_has has
      refine ⟨k,List.forall_mem_cons.mpr ⟨fun _ => Nat.le_refl _,miss.ceil _⟩,?_⟩
      have eq : ∀ t : Moves, (∀ x ∈ t, x.1=2) → tape 0 1 (t++q) = tape 0 1 q := by
        intro t
        induction t with
        | nil => intro _; rfl
        | cons y t ih =>
          cases y
          intro h
          obtain ⟨u,d⟩ := List.forall_mem_cons.mp h
          rw [List.cons_append,hidden _ _ (by omega) (by omega),ih d]
      rw [eq s (fun x u => (l x u).resolve_left (miss x u))]
    have h : Has i s := by
      obtain ⟨x,r,u⟩ := v
      rcases List.mem_cons.mp r with rfl|r
      · simp at u; omega
      exact ⟨_,r,u⟩
    obtain ⟨b,c,u⟩ := ih l h
    rw [hidden _ _ (by decide) (by decide)]
    exact ⟨b,List.forall_mem_cons.mpr ⟨by simp; omega,c⟩,u⟩

theorem act_only (i : Nat) (u : Pairs) : ∀ x ∈ act i 2 u [], x.1=i ∨ x.1=2 := by
  induction u with
  | nil => simp [act]
  | cons y t ih =>
    cases y
    rw [act]
    exact List.forall_mem_cons.mpr ⟨.inl rfl,List.forall_mem_cons.mpr ⟨.inr rfl,ih⟩⟩

theorem OrderAB.bound (o : OrderAB m) (a : Has 0 m) (b : Has 1 m) (q : Moves) :
    ∃ h k r, Ceiling 0 h m ∧ Ceiling 1 k m ∧ tape 0 1 (m++q) = (0,h)::(1,k)::r := by
  obtain ⟨l,u,v,rfl⟩ := o
  rw [act_append_tail,← List.cons_append] at a b ⊢
  have n : Miss 1 ((2,l)::act 0 2 u []) :=
    List.forall_mem_cons.mpr ⟨by simp,stripe_miss 0 1 u (by decide) (by decide)⟩
  have d := stripe_miss 1 0 v (by decide) (by decide)
  obtain ⟨x,h,t⟩ := a
  obtain ⟨y,k,g⟩ := b
  have e := (List.mem_append.mp h).resolve_right (fun s => d x s t)
  have f := (List.mem_append.mp k).resolve_left (fun s => n y s g)
  obtain ⟨r,c,z⟩ := one_side (.inl rfl)
    (List.forall_mem_cons.mpr ⟨.inr rfl,act_only 0 u⟩) ⟨x,e,t⟩ (act 1 2 v []++q)
  obtain ⟨j,w,p⟩ := one_side (.inr rfl) (act_only 1 v) ⟨y,f,g⟩ q
  rw [List.append_assoc,z,p]
  cases tape 0 1 q with
  | nil => exact ⟨_,_,_,c.app (d.ceil _),(n.ceil _).app w,rfl⟩
  | cons u t =>
    obtain ⟨i,s⟩ := u
    by_cases ht : 1=i
    · subst i; exact ⟨_,max j s,_,c.app (d.ceil _),(n.ceil _).app (w.up (Nat.le_max_left _ _)),rfl⟩
    simp only [prependRun,ht,↓reduceIte,Nat.zero_ne_one]
    exact ⟨_,_,_,c.app (d.ceil _),(n.ceil _).app w,rfl⟩

end Audit592.Coord.Corner
#print axioms Audit592.Coord.Corner.OrderAB.bound
