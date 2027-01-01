import CoordExtendArc

/-! 将带上标出的区间精确落回词的下标，排除自由末位。 -/
namespace Audit592.Coord.Corner.Pass
open Threshold
variable {x y h a b : Nat} {p m q u d r s : Moves} {w t t' : List Nat}

theorem odd_tail (hw : WordOK (a::b::w)) : WordOK w := by
  obtain ⟨o,l⟩ := hw
  simp only [List.length_cons] at o
  exact ⟨by omega,(List.forall_mem_cons.mp (List.forall_mem_cons.mp l).2).2⟩

theorem inside {w : List Nat} {d : Moves} (hw : WordOK w) (read : fits 0 1 (w++[4,4]) (d++(0,y)::r) = true)
    (nr : r≠[]) (lo : Ceiling 0 a d) (hi : Ceiling 1 b d) :
    ∃ v l, w=flat v++y::flat l ∧ Cap v a ∧ LastCap v b := by
  cases w with
  | nil => exact nomatch hw.1
  | cons i w =>
    have il := hw.2 i (by simp)
    cases d with
    | nil =>
      simp only [List.nil_append,List.cons_append,fits,Bool.and_eq_true,Bool.or_eq_true,
        beq_iff_eq] at read
      have eq : i=y := by omega
      have l := hw.1
      rw [List.length_cons] at l
      obtain ⟨r,rfl⟩ := even_pack w (by omega)
      exact ⟨[],r,by rw [eq]; rfl,by simp [Cap],by simp [LastCap]⟩
    | cons z d =>
      cases d with
      | nil => cases w <;> simp [fits] at read
      | cons z' d =>
        cases w with
        | nil =>
          have := fits_len read
          simp at this
          have := List.length_pos_iff.mpr nr
          omega
        | cons j w =>
          have jl := hw.2 j (by simp)
          simp only [List.cons_append,fits,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at read
          obtain ⟨u,t⟩ := List.forall_mem_cons.mp lo
          obtain ⟨_,t⟩ := List.forall_mem_cons.mp t
          obtain ⟨_,z⟩ := List.forall_mem_cons.mp hi
          obtain ⟨v,z⟩ := List.forall_mem_cons.mp z
          have := u read.1.1
          have := v read.2.1.1
          obtain ⟨q,l,e,f,g⟩ := inside (odd_tail hw) read.2.2 nr t z
          exact ⟨(i,j)::q,l,by rw [flat,e]; rfl,List.forall_mem_cons.mpr
            ⟨show i≤a by omega,f⟩,List.forall_mem_cons.mpr ⟨show j≤b by omega,g⟩⟩
termination_by w.length

theorem enter {w : List Nat} {u : Moves} (hw : WordOK w) (read : fits 0 1 (w++[4,4]) (u++(1,x)::s) = true)
    (long : 2≤s.length) :
    ∃ p i l, w=flat (p++[(i,x)])++l ∧ WordOK l ∧ fits 0 1 (l++[4,4]) s=true := by
  cases w with
  | nil => exact nomatch hw.1
  | cons i w =>
    cases u with
    | nil => simp [fits] at read
    | cons z u =>
      cases w with
      | nil =>
        have := fits_len read
        simp at this
        omega
      | cons j w =>
        cases u with
        | nil =>
          have := hw.2 j (by simp)
          simp only [List.cons_append,List.nil_append,fits,Bool.and_eq_true,Bool.or_eq_true,
            beq_iff_eq] at read
          have e : j=x := by omega
          exact ⟨[],i,w,by rw [e]; rfl,odd_tail hw,read.2.2⟩
        | cons z' u =>
          simp only [List.cons_append,fits,Bool.and_eq_true] at read
          obtain ⟨q,k,l,e,f,g⟩ := enter (odd_tail hw) read.2.2 long
          exact ⟨(i,j)::q,k,l,by rw [e]; rfl,f,g⟩
termination_by w.length

theorem gate_in (hw : WordOK w) (read : fits 0 1 (pad w) (u++(1,x)::s) = true)
    (long : 2≤s.length) (bound : h≤3) (high : h≤x) :
    ∃ p l, w=flat p++l ∧ WordOK l ∧ fits 0 1 (l++[4,4]) s=true ∧ Gate p h := by
  cases u with
  | nil => simp [pad,fits] at read
  | cons z u =>
    cases u with
    | nil =>
      simp only [pad,List.cons_append,List.nil_append,fits,Bool.and_eq_true] at read
      exact ⟨[],w,rfl,hw,read.2.2,[],3,3,rfl,bound⟩
    | cons z' u =>
      simp only [pad,List.cons_append,List.nil_append,fits,Bool.and_eq_true] at read
      obtain ⟨p,i,l,e,k,y⟩ := enter hw read.2.2 long
      exact ⟨_,l,e,k,y,(3,3)::p,i,x,rfl,high⟩

theorem decode (f : Frame p m q) (v : valid w (p++m++q) = true)
    (o : OddAt w h) (top : ∀ i, OddAt w i → i≤h) (first : w=a::t) (last : w=t'++[b])
    (z : Arc a b h (tape 0 1 m)) : Gap w := by
  obtain ⟨u,x,d,y,r,g,k,j,lo,hi,n⟩ := keep_arc f v z
  have hw := (parts v).1
  have len := List.length_pos_iff.mpr n
  obtain ⟨p,l,e,t',g',gate⟩ := gate_in hw g (by simp; omega) (o.range hw).2 k
  obtain ⟨q,s,m,c,b'⟩ := inside t' g' n lo hi
  have form : w=flat p++flat q++y::flat s := by rw [e,m,List.append_assoc]
  have atY : OddAt w y := ⟨_,_,by rw [List.length_append,flat_size,flat_size]; omega,form⟩
  have eq := Nat.le_antisymm (top _ atY) j
  subst y
  refine ⟨p,q,h,s,form,top,gate,?_,?_⟩
  · intro i u r
    have e := (List.cons.inj (first.symm.trans r)).1
    rwa [← e]
  intro u i r
  have e : b=i := by simpa using congrArg List.getLast? (last.symm.trans r)
  rwa [← e]

end Audit592.Coord.Corner.Pass
#print axioms Audit592.Coord.Corner.Pass.decode
