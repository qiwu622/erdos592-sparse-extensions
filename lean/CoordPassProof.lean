import CoordPassTapes

/-! 若某个最高奇位与它之前的高偶位之间有合适的间隔，五段构造适用。
第零位视为高度 3。 -/
namespace Audit592.Coord.Corner.Pass
open Threshold
variable {p q r t u : Pairs} {a b c h y : Nat} {w : List Nat}

def Gate (p : Pairs) (h : Nat) := ∃ v x y, (3,3)::p = v++[(x,y)] ∧ h≤y

def Gap (w : List Nat) : Prop :=
  ∃ p q h r, w=flat p++flat q++h::flat r ∧ (∀ i, OddAt w i → i≤h) ∧
    Gate p h ∧ (∀ a s, w=a::s → Cap q a) ∧ (∀ s b, w=s++[b] → LastCap q b)

theorem suffix_fits (r : Pairs) :
    fits 1 0 (flat r++[4,4]) (finish r) = true :=
  fits_act r (by rfl)

theorem ab_fits (e : w=flat p++flat q++h::flat r) :
    fits 0 1 (pad w) (act 0 1 ((3,3)::p) (act 0 1 q ((0,h)::finish r))) = true := by
  have v := fits_act p (fits_act q (s:=(0,h)::finish r) (w:=h::(flat r++[4,4]))
    (a:=0) (b:=1) (by simp [fits,suffix_fits]))
  simpa [pad,e,act,fits] using v

theorem split_front (e : flat ((a,c)::u)=w++[3]) :
    (∃ s, w=a::s) ∧ (c=3 ∨ ∃ v z, u=v++[(z,3)]) := by
  obtain ⟨t,b,j,_⟩ := split_last e
  constructor
  · cases w with
    | nil => simp [flat] at e
    | cons x w =>
      simp only [flat,List.cons_append,List.cons.injEq] at e
      exact ⟨_,by rw [e.1]⟩
  cases t with
  | nil => simp at j; omega
  | cons z t =>
    rw [List.cons_append,List.cons.injEq] at j
    exact .inr ⟨_,_,j.2⟩

theorem cost_three (e : w=flat p++flat q++h::flat r) (f : flat ((a,c)::u)=w++[3])
    (g : w=flat t++[b]) :
    cost w (play ((3,3)::p) t b q a c h u r) = 3 := by
  have l := congrArg List.length e
  have m := congrArg List.length f
  have n := congrArg List.length g
  simp only [List.length_append,List.length_cons,List.length_nil,flat_size] at l m n
  simp only [cost,pad,play,cross,mid,across,finish,act_size,List.length_append,
    List.length_cons,List.length_nil]
  omega

theorem packed_bounds (hw : WordOK w) (e : flat p=w++[3]) : Bounds p := by
  apply bounded_flat
  rw [e]
  intro z f
  rcases List.mem_append.mp f with h|h
  · exact hw.2 z h
  have : z=3 := by simpa using h
  omega

theorem build (hw : WordOK w) (d : Gap w) :
    ∃ s, valid w s = true ∧ cost w s = 3 := by
  obtain ⟨p,q,h,r,e,top,⟨v,x,y,cut,g⟩,left,right⟩ := d
  obtain ⟨l,f⟩ := pack w hw.1
  have bd := packed_bounds hw f
  have cap := (cap_iff f).mpr top
  obtain ⟨t,b,j,k⟩ := split_last f
  cases l with
  | nil => simp at j
  | cons z u =>
    obtain ⟨a,c⟩ := z
    obtain ⟨⟨s,first⟩,last⟩ := split_front f
    obtain ⟨⟨ga,gc⟩,du⟩ := List.forall_mem_cons.mp bd
    obtain ⟨ha,cu⟩ := List.forall_mem_cons.mp cap
    change a≤h at ha
    have bc : Bounds (t++[(b,3)]) := j ▸ bd
    have bt : Cap (t++[(b,3)]) h := j ▸ cap
    have dt : Bounds t := fun i hi => bc _ (List.mem_append.mpr (.inl hi))
    have ct : Cap t y := fun i hi => Nat.le_trans (bt _ (List.mem_append.mpr (.inl hi))) g
    have gb := (bc (b,3) (by simp)).1
    have by' := Nat.le_trans (bt (b,3) (by simp)) g
    have gh := hw.2 h (by rw [e]; simp)
    have dp : Bounds p := bounded_flat (fun i hi => hw.2 _ (by rw [e]; simp [hi]))
    have dq : Bounds q := bounded_flat (fun i hi => hw.2 _ (by rw [e]; simp [hi]))
    have dr : Bounds r := bounded_flat (fun i hi => hw.2 _ (by rw [e]; simp [hi]))
    refine ⟨play ((3,3)::p) t b q a c h u r,?_,cost_three e f k⟩
    simp only [valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq]
    refine ⟨⟨⟨⟨⟨hw.1,hw.2⟩,play_legal dp dt dq du dr ga gb gc gh⟩,?_⟩,?_⟩,?_⟩
    · rw [play_ab cu ha ct by' ⟨v,x,cut⟩]
      exact ab_fits e
    · rw [play_ac dr gh.2 (left a s first) dt dp]
      exact reads 0 2 3 f
    · rw [play_bc dr du gc.2 (right _ b k) dp last,← j]
      exact reads 1 2 3 f

end Audit592.Coord.Corner.Pass
#print axioms Audit592.Coord.Corner.Pass.build
