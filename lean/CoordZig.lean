import CoordInside

/-! 以 C 起止且只换一次对的中段只有两种方向。 -/
namespace Audit592.Coord.Corner
open Threshold
variable {i j h k : Nat} {s t p m q : Moves} {w : List Nat}

theorem drop_end {x y : Move} (last : Begins 2 (x::y::s).reverse) :
    Begins 2 (y::s).reverse := by
  obtain ⟨l,t,r⟩ := last
  rw [List.reverse_cons] at r
  generalize g : (y::s).reverse = a at r ⊢
  cases a with
  | nil => simp at g
  | cons z a =>
    simp only [List.cons_append,List.cons.injEq] at r
    exact ⟨_,_,by rw [r.1]⟩

theorem no_return {x y : Move} (a : x.1≠2) (b : y.1≠2)
    (l : Begins 2 (x::y::s).reverse) (n : turns (x::y::s)=0) : False := by
  induction s generalizing x y with
  | nil =>
    obtain ⟨k,t,e⟩ := drop_end l
    simp at e
    rw [e.1] at b
    exact b rfl
  | cons z s ih =>
    rw [turns] at n
    split at n
    · rename_i e
      exact ih b (e ▸ a) (drop_end l) (by omega)
    omega

theorem stripe {i j h k : Nat} {s : Moves} (a : i<2) (b : j<2) (d : i≠j)
    (last : Begins 2 ((2,k)::(i,h)::s).reverse)
    (ok : legal i s = true) (r : turns ((2,k)::(i,h)::s) ≤ 1) :
    ∃ u v, (i,h)::s = act i 2 u (act j 2 v []) ∧
      (turns ((2,k)::(i,h)::s) = 0 → v=[]) := by
  cases s with
  | nil =>
    obtain ⟨_,_,e⟩ := drop_end last
    simp at e
    omega
  | cons x s =>
    obtain ⟨c,g⟩ := x
    have eq : c=2 := by
      by_cases z : c=2
      · exact z
      rw [turns,ite_eq_right (Ne.symm z)] at r
      exact (no_return (by exact Nat.ne_of_lt a) z (drop_end last) (by omega)).elim
    subst c
    have tail := drop_end (drop_end last)
    cases s with
    | nil => exact ⟨[(h,g)],[],rfl,fun _ => rfl⟩
    | cons y s =>
      obtain ⟨l,f⟩ := y
      have li : l < 2 ∧ legal l s = true := by
        simp only [legal,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at ok
        exact ⟨by omega,ok.2.2⟩
      have eq : turns ((2,k)::(i,h)::(2,g)::(l,f)::s) =
          (if i=l then 0 else 1) + turns ((2,g)::(l,f)::s) := by
        rw [turns,turns]; simp
      rw [eq] at r
      have z : l=i ∨ l=j := by omega
      rcases z with rfl|rfl
      · obtain ⟨u,v,e,t⟩ := stripe li.1 b d tail li.2 (by omega)
        exact ⟨(h,g)::u,v,by rw [act,← e],fun l => t (by rw [eq] at l; omega)⟩
      obtain ⟨u,v,e,t⟩ := stripe li.1 a (Ne.symm d) tail li.2 (by omega)
      rw [t (by split at r <;> omega),act] at e
      refine ⟨[(h,g)],u,by rw [act,act,← e],?_⟩
      intro l
      rw [eq,ite_eq_right d] at l
      omega
termination_by s.length

theorem stripe_miss (i j : Nat) (x : Pairs) (d : i≠j) (k : j≠2) :
    Miss j (act i 2 x []) := by
  induction x with
  | nil => simp [act,Miss]
  | cons p x ih =>
    cases p
    rw [act]
    exact List.forall_mem_cons.mpr ⟨d,List.forall_mem_cons.mpr ⟨Ne.symm k,ih⟩⟩

def OrderAB (m : Moves) : Prop :=
  ∃ k u v, m=(2,k)::act 0 2 u (act 1 2 v [])

theorem stripe_end (p : Moves) (x : Pairs) (d : x≠[]) :
    ∃ h k t, (p++act i 2 x []).reverse = (2,h)::(i,k)::t := by
  induction x generalizing p with
  | nil => contradiction
  | cons z x ih =>
    obtain ⟨a,b⟩ := z
    by_cases h : x=[]
    · subst x
      simp [act,List.reverse_append]
    have y := ih (p++[(i,a),(2,b)]) h
    simpa [act,List.append_assoc] using y

theorem strip_first (a : i<2) (b : j<2) (d : i≠j)
    (ok : legal 3 ((2,k)::(i,h)::s) = true)
    (l : Begins 2 ((2,k)::(i,h)::s).reverse)
    (c : Has j ((2,k)::(i,h)::s)) (n : turns ((2,k)::(i,h)::s) ≤ 1) :
    (∃ u v, (i,h)::s = act i 2 u (act j 2 v []) ∧ v≠[]) ∧
      turns ((2,k)::(i,h)::s) = 1 := by
  simp only [legal,Bool.and_eq_true] at ok
  obtain ⟨u,v,e,t⟩ := stripe a b d l ok.2.2 n
  have q : v≠[] := by
    intro g
    rw [e,g,act] at c
    have miss : Miss j ((2,k)::act i 2 u []) :=
      List.forall_mem_cons.mpr ⟨Ne.symm (Nat.ne_of_lt b),stripe_miss i j u d (Nat.ne_of_lt b)⟩
    obtain ⟨x,m,y⟩ := c
    exact miss x m y
  exact ⟨⟨u,v,e,q⟩,by have := mt t q; omega⟩

theorem act_append_tail (a b : Nat) (p : Pairs) (s : Moves) :
    act a b p s = act a b p [] ++ s := by
  induction p with
  | nil => rfl
  | cons x p ih => cases x; rw [act,act,ih]; rfl

theorem Frame.orient (f : Frame p m q) (v : valid w (p++m++q) = true) (n : turns m ≤ 1) :
    turns m = 1 ∧ (OrderAB m ∨ OrderAB m.reverse) := by
  have ok := trim_legal (parts v).2.1
  have lst := f.lst
  have a := f.both v (.inl rfl)
  have b := f.both v (.inr rfl)
  obtain ⟨k,s,rfl⟩ := f.fst
  cases s with
  | nil => simp [Has] at a
  | cons x s =>
    obtain ⟨i,h⟩ := x
    have d : i = 0 ∨ i = 1 := by
      simp only [legal,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at ok
      omega
    rcases d with rfl|rfl
    · obtain ⟨⟨u,z,e,_⟩,g⟩ := strip_first (by decide) (by decide) (by decide) ok lst b n
      exact ⟨g,.inl ⟨k,u,z,by rw [e]⟩⟩
    obtain ⟨⟨u,z,e,ne⟩,g⟩ := strip_first (by decide) (by decide) (by decide) ok lst a n
    have rh := stripe_end (i:=0) ((2,k)::act 1 2 u []) z ne
    rw [List.cons_append,← act_append_tail,← e] at rh
    obtain ⟨x,y,t,r⟩ := rh
    have ro := reverse_legal ok
    have rl : Begins 2 ((2,k)::(1,h)::s).reverse.reverse := by
      rw [List.reverse_reverse]; exact ⟨_,_,rfl⟩
    have rn := (turns_rev _).trans g
    have rb := b.rev
    rw [r] at ro rl rn rb ⊢
    obtain ⟨⟨l,z',eq,_⟩,_⟩ := strip_first (by decide) (by decide) (by decide) ro rl rb (Nat.le_of_eq rn)
    exact ⟨g,.inr ⟨x,l,z',by rw [eq]⟩⟩

end Audit592.Coord.Corner
#print axioms Audit592.Coord.Corner.Frame.orient
