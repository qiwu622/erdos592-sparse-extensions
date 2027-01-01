import CoordPassProof

/-! 从左到右找第一个最高奇位，再向左找到第一个不低于它的偶位。
若中间的奇位、偶位分别不超过词首、词末，就得到一个 Gap。
特别地，任意二值词都满足这个判据。 -/
namespace Audit592.Coord.Corner.Pass
open Threshold
variable {p q : Pairs} {h a b : Nat} {w : List Nat}

theorem low_even (p : Pairs) (le : h≤3) :
    ∃ v q, p=v++q ∧ Gate v h ∧ ∀ i ∈ q, i.2<h := by
  rw [← List.reverse_reverse p]
  generalize p.reverse = r
  induction r with
  | nil => exact ⟨[],[],rfl,⟨[],3,3,rfl,le⟩,by simp⟩
  | cons x r ih =>
    obtain ⟨a,b⟩ := x
    rw [List.reverse_cons]
    by_cases g : h≤b
    · exact ⟨r.reverse++[(a,b)],[],(List.append_nil _).symm,⟨(3,3)::r.reverse,a,b,rfl,g⟩,by simp⟩
    obtain ⟨v,q,e,z,t⟩ := ih
    refine ⟨v,q++[(a,b)],by rw [e,List.append_assoc],z,?_⟩
    intro i hi
    rcases List.mem_append.mp hi with l|l
    · exact t i l
    have : i=(a,b) := by simpa using l
    rw [this]
    exact Nat.lt_of_not_ge g

theorem first_odd (p : Pairs) (top : Cap p h) (someH : ∃ b, (h,b) ∈ p) :
    ∃ v c u, p=v++(h,c)::u ∧ ∀ i ∈ v, i.1<h := by
  induction p with
  | nil => simp at someH
  | cons x p ih =>
    obtain ⟨a,b⟩ := x
    by_cases e : a=h
    · subst a; exact ⟨[],b,p,rfl,by simp⟩
    obtain ⟨f,t⟩ := List.forall_mem_cons.mp top
    obtain ⟨k,l⟩ := someH
    have m : (h,k) ∈ p := (List.mem_cons.mp l).resolve_left (fun y => e (congrArg Prod.fst y.symm))
    obtain ⟨v,c,u,rfl,g⟩ := ih t ⟨_,m⟩
    exact ⟨(a,b)::v,c,u,rfl,List.forall_mem_cons.mpr ⟨Nat.lt_of_le_of_ne f e,g⟩⟩

/-- 不依赖固定字母表的相对比较条件。 -/
def Ends (w : List Nat) (h : Nat) : Prop :=
  (∀ a s, w=a::s → ∀ i, OddAt w i → i<h → i≤a) ∧
  (∀ s b, w=s++[b] → ∀ x y, NextTo w x y → y<h → y≤b)

theorem gap_of_ends (hw : WordOK w) (atH : OddAt w h) (top : ∀ i, OddAt w i → i≤h)
    (ok : Ends w h) : Gap w := by
  obtain ⟨p,e⟩ := pack w hw.1
  obtain ⟨b,r⟩ := atH.pair
  obtain ⟨v,c,u,rfl,g⟩ := first_odd p ((cap_iff e).mpr top) ⟨b,(pair_mem e).mpr r⟩
  obtain ⟨p,q,rfl,k,t⟩ := low_even v (atH.range hw).2
  have flat_eq : ∃ r, w=flat p++flat q++h::flat r := by
    have ex : ∃ s, w=flat (p++q)++h::s := by
      have k' := congrArg List.dropLast e
      rw [flat_app,flat] at k'
      exact ⟨(c::flat u).dropLast,by simpa [List.dropLast_append_of_ne_nil] using k'.symm⟩
    obtain ⟨s,l⟩ := ex
    have n := hw.1
    rw [l,List.length_append,flat_size,List.length_cons] at n
    obtain ⟨r,rfl⟩ := even_pack s (by omega)
    exact ⟨r,by rw [l,flat_app]⟩
  obtain ⟨r,l⟩ := flat_eq
  have sub : ∀ x y, (x,y) ∈ q → NextTo w x y := fun x y d =>
    (pair_mem e).mp (by simp [d])
  refine ⟨p,q,h,r,l,top,k,?_,?_⟩
  · rintro a s f ⟨x,y⟩ z
    exact ok.1 a s f x (sub x y z).odd (g _ (List.mem_append.mpr (.inr z)))
  rintro s b f ⟨x,y⟩ z
  exact ok.2 s b f x y (sub x y z) (t _ z)

theorem maximum (hw : WordOK w) :
    ∃ h, OddAt w h ∧ ∀ i, OddAt w i → i≤h := by
  by_cases f : OddAt w 3
  · exact ⟨3,f,fun _ i => (i.range hw).2⟩
  by_cases g : OddAt w 2
  · refine ⟨2,g,fun i z => ?_⟩
    have := z.range hw
    have ne : i≠3 := by intro e; subst i; contradiction
    omega
  cases w with
  | nil => exact nomatch hw.1
  | cons a w =>
    refine ⟨a,⟨[],w,rfl,rfl⟩,fun i z => ?_⟩
    have := z.range hw
    have ha := hw.2 a (by simp)
    have ne : i≠3 := by intro e; subst i; contradiction
    have nd : i≠2 := by intro e; subst i; contradiction
    omega

theorem small_peak (hw : WordOK w) (small : ¬OddAt w 3) : Gap w := by
  obtain ⟨h,k,t⟩ := maximum hw
  have r := k.range hw
  have ne : h≠3 := by intro e; subst h; contradiction
  apply gap_of_ends hw k t
  constructor
  · intro a s f i _ _
    have := hw.2 a (by rw [f]; simp)
    omega
  intro s b f x y _ _
  have := hw.2 b (by rw [f]; simp)
  omega

theorem inner_high (hw : WordOK w)
    (l : ∀ a s, w=a::s → 2≤a) (r : ∀ s b, w=s++[b] → 2≤b) : Gap w := by
  obtain ⟨h,k,t⟩ := maximum hw
  have := k.range hw
  apply gap_of_ends hw k t
  constructor
  · intro a s f i _ _
    have := l a s f
    omega
  intro s b f x y _ _
  have := r s b f
  omega

theorem cut_solo (hw : WordOK w) (n : Nat) : Solo (w.map (cut n)) 3 := by
  have cw := cut_ok hw n
  have lo : ¬ OddAt (w.map (cut n)) 3 := by
    rintro ⟨l,t,_,e⟩
    obtain ⟨i,_,q⟩ := List.mem_map.mp (show 3 ∈ w.map (cut n) by rw [e]; simp)
    unfold cut at q
    split at q <;> contradiction
  obtain ⟨s,v,c⟩ := build cw (small_peak cw lo)
  exact ⟨s,v,Nat.le_of_eq c⟩

end Audit592.Coord.Corner.Pass
#print axioms Audit592.Coord.Corner.Pass.gap_of_ends
#print axioms Audit592.Coord.Corner.Pass.cut_solo
