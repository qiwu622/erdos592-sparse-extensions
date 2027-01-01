import CoordCornerExact

/-! 用奇位、右邻和最大值表述第一条精确分界。下标从 1 开始。 -/
namespace Audit592.Coord.Corner
open Threshold
variable {x y z n : Nat} {w : List Nat} {d : Pairs}

def OddAt (w : List Nat) (x : Nat) : Prop :=
  ∃ l t, l.length % 2 = 0 ∧ w=l++x::t
def NextTo (w : List Nat) (x y : Nat) : Prop :=
  ∃ l t, l.length % 2 = 0 ∧ w++[3]=l++x::y::t

theorem flat_inj {e : Pairs} (r : flat d = flat e) : d=e := by
  induction d generalizing e with
  | nil =>
    cases e with
    | nil => rfl
    | cons u t => cases u; contradiction
  | cons u t ih =>
    cases u
    cases e with
    | nil => contradiction
    | cons v l =>
      cases v
      simp only [flat,List.cons.injEq] at r
      rw [r.1,r.2.1,ih r.2.2]

theorem even_pack (w : List Nat) (h : w.length%2=0) : ∃ d, flat d=w := by
  cases w with
  | nil => exact ⟨[],rfl⟩
  | cons x w =>
    cases w with
    | nil => contradiction
    | cons y w =>
      simp only [List.length_cons] at h
      obtain ⟨d,rfl⟩ := even_pack w (by omega)
      exact ⟨(x,y)::d,rfl⟩
termination_by w.length

theorem pair_mem (e : flat d=w++[3]) : (x,y) ∈ d ↔ NextTo w x y := by
  constructor
  · intro h
    obtain ⟨a,b,rfl⟩ := List.append_of_mem h
    exact ⟨flat a,flat b,by rw [flat_size]; omega,by rw [← e,flat_app,flat]⟩
  rintro ⟨l,t,h,f⟩
  have sz := congrArg List.length (e.trans f)
  simp only [flat_size,List.length_append,List.length_cons] at sz
  obtain ⟨a,rfl⟩ := even_pack l h
  obtain ⟨b,rfl⟩ := even_pack t (by omega)
  have g : d=a++(x,y)::b := flat_inj (by rw [flat_app,flat,e,f])
  simp [g]

theorem NextTo.odd (t : NextTo w x y) : OddAt w x := by
  obtain ⟨l,s,h,e⟩ := t
  suffices aux : ∀ (v r : List Nat), v++[3] = r++x::y::s → ∃ z, v=r++x::z by
    obtain ⟨z,g⟩ := aux w l e
    exact ⟨l,z,h,g⟩
  intro v r
  induction r generalizing v with
  | nil =>
    cases v with
    | nil => intro e; simp at e
    | cons a v =>
      intro g
      simp only [List.cons_append,List.nil_append,List.cons.injEq] at g
      exact ⟨v,by rw [g.1]; rfl⟩
  | cons a r ih =>
    cases v with
    | nil =>
      intro f
      have := congrArg List.length f
      simp at this
    | cons b v =>
      intro f
      simp only [List.cons_append,List.cons.injEq] at f
      obtain ⟨z,u⟩ := ih v f.2
      exact ⟨z,by rw [u,f.1]; rfl⟩

theorem OddAt.pair (h : OddAt w x) : ∃ y, NextTo w x y := by
  obtain ⟨l,t,d,rfl⟩ := h
  cases t with
  | nil => exact ⟨3,l,[],d,by rw [List.append_assoc]; rfl⟩
  | cons y t => exact ⟨y,l,t++[3],d,by rw [List.append_assoc]; rfl⟩

theorem OddAt.rev (o : OddAt w x) (hw : WordOK w) : OddAt w.reverse x := by
  obtain ⟨l,t,d,rfl⟩ := o
  have z := hw.1
  simp only [List.length_append,List.length_cons] at z
  exact ⟨t.reverse,l.reverse,by rw [List.length_reverse]; omega,by
    rw [List.reverse_append,List.reverse_cons,List.append_assoc]; rfl⟩

theorem OddAt.range (o : OddAt w x) (hw : WordOK w) : 1 ≤ x ∧ x ≤ 3 := by
  obtain ⟨l,t,_,rfl⟩ := o
  exact hw.2 x (by simp)

theorem cap_iff (e : flat d=w++[3]) : Cap d z ↔ ∀ i, OddAt w i → i≤z := by
  constructor
  · intro c i h
    obtain ⟨j,t⟩ := h.pair
    exact c _ ((pair_mem e).mpr t)
  rintro c ⟨i,j⟩ h
  exact c _ ((pair_mem e).mp h).odd

theorem right_iff (hw : WordOK w) : Right w ↔
    ∃ i j, NextTo w i j ∧ ∀ x, OddAt w x → x≤i ∧ x≤j := by
  constructor
  · rintro ⟨p,i,j,q,a,e⟩
    exact ⟨i,j,(pair_mem e).mp (by simp),fun x h =>
      ⟨(cap_iff e).mp a.first x h,(cap_iff e).mp a.next x h⟩⟩
  rintro ⟨i,j,t,u⟩
  obtain ⟨d,e⟩ := pack w hw.1
  obtain ⟨a,b,rfl⟩ := List.append_of_mem ((pair_mem e).mpr t)
  have bd : Bounds (a++(i,j)::b) := by
    apply bounded_flat
    rw [e]
    intro v h
    rcases List.mem_append.mp h with g|g
    · exact hw.2 _ g
    have : v=3 := by simpa using g
    omega
  have p : Bounds a := fun y h => bd _ (List.mem_append.mpr (.inl h))
  have q : Bounds ((i,j)::b) := fun y h => bd _ (List.mem_append.mpr (.inr h))
  obtain ⟨⟨g,k⟩,l⟩ := List.forall_mem_cons.mp q
  exact ⟨a,i,j,b,⟨p,l,g,k,(cap_iff e).mpr (fun x h => (u x h).1),
    (cap_iff e).mpr (fun x h => (u x h).2)⟩,e⟩

end Audit592.Coord.Corner
#print axioms Audit592.Coord.Corner.right_iff
