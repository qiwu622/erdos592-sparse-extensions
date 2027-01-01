import CoordWitness

/-! 两个上界各控制原词的全部奇位。只把最后一个偶位按自由端处理。 -/
namespace Audit592.Coord.Corner
open Threshold
variable {i a b h k : Nat} {m p q s : Moves} {w : List Nat} {d : Pairs}

theorem bounded_flat (l : ∀ i ∈ flat d, 1≤i ∧ i≤3) : Bounds d := by
  induction d with
  | nil => simp [Bounds]
  | cons y d ih =>
    obtain ⟨x,z⟩ := y
    rw [flat] at l
    obtain ⟨u,h⟩ := List.forall_mem_cons.mp l
    obtain ⟨v,t⟩ := List.forall_mem_cons.mp h
    exact List.forall_mem_cons.mpr ⟨⟨u,v⟩,ih t⟩

theorem read_cap (d : Pairs) (e : flat d = w++[3]) (hw : WordOK w)
    (r : fits i 2 (w++[4,4]) (s++[(i,k)]) = true) (c : Ceiling i h s) :
    Cap d h := by
  induction d generalizing w s with
  | nil => simp [Cap]
  | cons y d ih =>
    obtain ⟨x,z⟩ := y
    cases w with
    | nil => exact (nomatch hw.1)
    | cons u w =>
      simp only [flat,List.cons_append,List.cons.injEq] at e
      have l := fits_len r
      simp at l
      cases s with
      | nil => simp at l
      | cons v s =>
        obtain ⟨a,b⟩ := v
        obtain ⟨t,f⟩ := List.forall_mem_cons.mp c
        simp only [List.cons_append,fits,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at r
        have hu := (List.forall_mem_cons.mp hw.2).1
        have hb : b ≤ h := t r.1.1
        have xh : x ≤ h := by omega
        refine List.forall_mem_cons.mpr ⟨xh,?_⟩
        cases w with
        | nil =>
          have eq : flat d=[] := (List.cons.inj e.2).2
          cases d with
          | nil => simp
          | cons y d => cases y; contradiction
        | cons j w =>
          cases s with
          | nil => simp at l
          | cons v s =>
            simp only [List.cons_append,List.cons.injEq] at e
            have odd := hw.1
            simp only [List.length_cons] at odd
            have len : WordOK w :=
              ⟨by omega,(List.forall_mem_cons.mp (List.forall_mem_cons.mp hw.2).2).2⟩
            simp only [List.cons_append,fits,Bool.and_eq_true] at r
            exact ih e.2.2 len r.2.2 (List.forall_mem_cons.mp f).2

theorem Frame.cap (f : Frame p m q) (v : valid w (p++m++q) = true)
    (e : flat d = w++[3]) (g : i=0 ∨ i=1) (c : Ceiling i h m) : Cap d h := by
  obtain ⟨x,y,t⟩ := f.wrap v g
  obtain ⟨hw,_,_,a,b⟩ := parts v
  have r : fits i 2 (pad w) (tape i 2 (p++m++q)) = true := by
    rcases g with rfl|rfl
    · exact a
    exact b
  rw [t] at r
  have z := c.taped i 2
  generalize tape i 2 m = l at r z
  cases l with
  | nil =>
    have := fits_len r
    simp [pad] at this
  | cons u s =>
    simp only [pad,List.cons_append,List.nil_append,fits,Bool.and_eq_true] at r
    exact read_cap d e hw r.2.2 (List.forall_mem_cons.mp z).2

theorem Frame.right_peak (f : Frame p m q) (v : valid w (p++m++q) = true)
    (o : OrderAB m) : Right w := by
  obtain ⟨r,j,l,t,h,c,k,g⟩ := locate f v o
  have hw := (parts v).1
  obtain ⟨u,z,b,e,a⟩ := place hw h g
  have bd : Bounds (u++(j,z)::b) := by
    apply bounded_flat
    rw [e]
    intro i hi
    rcases List.mem_append.mp hi with w|r
    · exact hw.2 i w
    have : i=3 := by simpa using r
    omega
  have first : Bounds u := fun x h => bd x (List.mem_append.mpr (.inl h))
  have last : Bounds ((j,z)::b) := fun x h => bd x (List.mem_append.mpr (.inr h))
  obtain ⟨⟨bj,bz⟩,br⟩ := List.forall_mem_cons.mp last
  refine ⟨u,j,z,b,⟨first,br,bj,bz,f.cap v e (.inl rfl) c,?_⟩,e⟩
  rcases a with rfl|rfl
  · exact f.cap v e (.inr rfl) k
  exact bd.firstCap

end Audit592.Coord.Corner
#print axioms Audit592.Coord.Corner.Frame.right_peak
