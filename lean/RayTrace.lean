import CoordBudget

/-!
从右向左读取。每读一格都可以在基准带上退若干次，每次两格。
降落点须有相同的当前字母。不同带作出选择的时刻可以完全不同。
-/
namespace Audit592.Coord.Ray

inductive Back (L : Nat) : Nat → Nat → Prop where
  | same {k} : Back L k k
  | step {k j} (h : L.testBit (k+2)) (r : Back L k j) : Back L (k+2) j

inductive Trace (t : List Nat) (L : Nat) : Nat → List Nat → Prop where
  | done : Trace t L t.length []
  | read {k j w} (b : k < t.length) (r : Back L (k+1) j)
      (p : 0 < j) (v : target t (k+1) = target t j) (s : Trace t L j w) :
      Trace t L k (target t (k+1)::w)

variable {u t w : List Nat} {k j L a b i h : Nat} {s q r : Cursor}

theorem Back.le (d : Back L k j) : j ≤ k := by
  induction d <;> omega

theorem Back.par (d : Back L k j) : k%2 = j%2 := by
  induction d <;> omega

theorem Trace.bound (z : Trace t L k w) : k ≤ t.length := by
  cases z <;> omega

theorem Trace.par (z : Trace t L k w) : w.length%2 = (t.length-k)%2 := by
  induction z with
  | done => simp
  | read b d _ _ _ ih =>
    have l := d.le
    have p := d.par
    rw [List.length_cons]
    omega

theorem Trace.zero (z : Trace t L k []) : k = t.length := by cases z; rfl

theorem Trace.out {x} (z : Trace t L k (x::w)) :
    k < t.length ∧ x = target t (k+1) ∧
    ∃ j, Back L (k+1) j ∧ 0 < j ∧ x = target t j ∧ Trace t L j w := by
  cases z with
  | read b d p v s => exact ⟨b,rfl,_,d,p,v,s⟩

theorem reverse_tail (a : k < u.length) :
    u.reverse.drop k = target u (k+1) :: u.reverse.drop (k+1) := by
  have b : k < u.reverse.length := by simpa using a
  rw [List.drop_eq_getElem_cons b]
  have g := List.getElem?_reverse (l:=u) a
  rw [List.getElem?_eq_getElem b,show u.length-1-k=u.length-(k+1) by omega] at g
  simp only [target,← g,Option.getD_some]

structure Link (u t : List Nat) (L : Nat) (s q : Cursor) : Prop where
  live : Trace t L q.k (u.reverse.drop s.k)
  met : q.met = s.met
  zero : s.k = 0 ↔ q.k = 0
  cur : s.k ≠ 0 → target u s.k = target t q.k

theorem Link.initial (z : Trace t L 0 u.reverse) : Link u t L empty empty :=
  ⟨z,rfl,Iff.rfl,fun e => (e rfl).elim⟩

theorem Link.finish (z : Link u t L s q) (e : s.k = u.length) (m : s.met = true) :
    q = ⟨t.length,true⟩ := by
  have f := z.live
  rw [List.drop_eq_nil_of_le (show u.reverse.length ≤ s.k by simp [e])] at f
  have l := f.zero
  have g := z.met.trans m
  cases q
  simp_all only

theorem Link.par (z : Link u t L s q) :
    (u.length-s.k)%2=(t.length-q.k)%2 := by
  simpa only [List.length_drop,List.length_reverse] using z.live.par

theorem Link.carry (z : Link u t L s q) (m : Bool) :
    Link u t L ⟨s.k,m⟩ ⟨q.k,m⟩ := ⟨z.live,rfl,z.zero,z.cur⟩

def Fall (L : Nat) (q r : Cursor) := Back L q.k r.k ∧ q.met = r.met

theorem Link.simulate (z : Link u t L s q) (e : push u a b i h s = some r) :
    ∃ p f, push t a b i h q = some p ∧ p.k+s.k = r.k+q.k ∧
      Fall L p f ∧ Link u t L r f := by
  have eq : (q.k != 0 && i == actor a b (t.length-q.k)) =
      (s.k != 0 && i == actor a b (u.length-s.k)) := by
    have g : (q.k != 0)=(s.k != 0) := by
      apply Bool.eq_iff_iff.mpr
      simp [z.zero]
    simp only [g,actor,z.par]
  simp only [push] at e ⊢
  rw [eq]
  split at e
  · rename_i yes
    rw [ite_eq_left yes]
    split at e
    · rename_i here
      have ne := (Bool.and_eq_true_iff.mp here).1
      have tg := z.cur (bne_iff_ne.mp ne)
      rw [ite_eq_left here,← tg,z.met]
      split at e
      · rename_i ok
        cases e
        rw [ite_eq_left ok]
        exact ⟨_,_,rfl,Nat.add_comm _ _,⟨.same,rfl⟩,z.carry _⟩
      contradiction
    · rename_i other
      rw [ite_eq_right other]
      split at e
      · rename_i go
        have d := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp go).1).1
        have l := of_decide_eq_true (Bool.and_eq_true_iff.mp d).2
        have v := z.live
        rw [reverse_tail l] at v
        obtain ⟨bq,sg,j,w,p,tg,rest⟩ := v.out
        have par := z.par
        have par' : (t.length-(q.k+1))%2=(u.length-(s.k+1))%2 := by omega
        simp only [actor,par',z.met,← sg,bq,decide_true,Bool.and_true] at go ⊢
        simp only [l,decide_true,Bool.and_true] at go
        rw [ite_eq_left go]
        cases e
        exact ⟨_,⟨j,_⟩,rfl,by dsimp; omega,⟨w,rfl⟩,
          ⟨rest,rfl,by dsimp; omega,fun _ => tg⟩⟩
      contradiction
  · rename_i no
    rw [ite_eq_right no]
    cases e
    exact ⟨_,_,rfl,Nat.add_comm _ _,⟨.same,rfl⟩,z⟩

end Audit592.Coord.Ray
#print axioms Audit592.Coord.Ray.Link.simulate
