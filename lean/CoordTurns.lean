import CoordMirror

/-! 角色表的代价完全由连续三步中换对的次数确定。 -/
namespace Audit592.Coord.Corner
open Codes Threshold
variable {a b i j k : Nat} {s t : List Move} {w : List Nat}

def turns : List Move → Nat
  | x::y::z::r => (if x.1=z.1 then 0 else 1) + turns (y::z::r)
  | _ => 0

def total (s : List Move) := (tape 0 1 s).length + (tape 0 2 s).length + (tape 1 2 s).length

theorem starts (h : Nat) (s : List Move) (e : i=a ∨ i=b) :
    ∃ u r, tape a b ((i,h)::s) = (i,u)::r := by
  rw [visible _ _ e]
  cases tape a b s with
  | nil => exact ⟨_,_,rfl⟩
  | cons x xs =>
    cases x
    rw [prependRun]
    split <;> exact ⟨_,_,rfl⟩

private theorem inc (h : Nat) (see : i=a ∨ i=b) {u : Nat} {r : List Move}
    (e : tape a b s = (j,u)::r) :
    (tape a b ((i,h)::s)).length = (tape a b s).length + (if i=j then 0 else 1) := by
  rw [visible _ _ see,e,prependRun]
  split <;> rfl

private theorem step (h l m : Nat) (s : List Move) (li : i<3) (lj : j<3) (lk : k<3)
    (x : i≠j) (y : j≠k) :
    total ((i,h)::(j,l)::(k,m)::s) =
    total ((j,l)::(k,m)::s) + 1 + (if i=k then 0 else 1) := by
  have delta (a b : Nat) (h₁ : a<b) (h₂ : b<3) :
      (tape a b ((i,h)::(j,l)::(k,m)::s)).length =
      (tape a b ((j,l)::(k,m)::s)).length +
        (if i=a ∨ i=b then if j=a ∨ j=b then 1 else if i=k then 0 else 1 else 0) := by
    by_cases p : i=a ∨ i=b
    · rw [ite_eq_left p]
      by_cases q : j=a ∨ j=b
      · obtain ⟨_,_,f⟩ := starts l ((k,m)::s) q
        rw [ite_eq_left q,inc h p f,ite_eq_right x]
      have r : k=a ∨ k=b := by omega
      obtain ⟨_,_,f⟩ := starts m s r
      rw [ite_eq_right q,inc h p ((hidden l _ (by omega : j≠a) (by omega : j≠b)).trans f)]
    rw [ite_eq_right p,hidden _ _ (by omega : i≠a) (by omega : i≠b),Nat.add_zero]
  unfold total
  rw [delta 0 1 (by decide) (by decide),delta 0 2 (by decide) (by decide),
    delta 1 2 (by decide) (by decide)]
  have d : i=0 ∨ i=1 ∨ i=2 := by omega
  have e : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases d with rfl|rfl|rfl <;> rcases e with rfl|rfl|rfl <;>
    first | contradiction | simp <;> omega

theorem count (x y : Move) (s : List Move) (g : legal a (x::y::s) = true) :
    total (x::y::s) = (x::y::s).length + 2 + turns (x::y::s) := by
  induction s generalizing a x y with
  | nil =>
    obtain ⟨i,h⟩ := x
    obtain ⟨j,l⟩ := y
    simp only [legal,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at g
    have d : i=0 ∨ i=1 ∨ i=2 := by omega
    have e : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases d with rfl|rfl|rfl <;> rcases e with rfl|rfl|rfl <;> first | rfl | omega
  | cons z s ih =>
    obtain ⟨i,h⟩ := x
    obtain ⟨j,l⟩ := y
    obtain ⟨k,m⟩ := z
    have tail := (Bool.and_eq_true _ _).mp g
    have r := ih _ _ tail.2
    simp only [legal,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at g
    rw [step _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega),
      r,turns]
    simp only [List.length_cons]
    omega

theorem parts (v : valid w s = true) :
    WordOK w ∧ legal 3 s = true ∧ fits 0 1 (pad w) (tape 0 1 s) = true ∧
      fits 0 2 (pad w) (tape 0 2 s) = true ∧ fits 1 2 (pad w) (tape 1 2 s) = true := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at v
  exact ⟨v.1.1.1.1,v.1.1.1.2,v.1.1.2,v.1.2,v.2⟩

theorem tape_short (a b : Nat) (s : List Move) : (tape a b s).length ≤ s.length := by
  induction s with
  | nil => exact Nat.le_refl 0
  | cons x s ih =>
    obtain ⟨i,h⟩ := x
    rw [List.length_cons]
    by_cases p : i=a ∨ i=b
    · rw [visible _ _ p]
      generalize tape a b s = r at ih ⊢
      cases r with
      | nil => exact Nat.succ_le_succ ih
      | cons y r =>
        cases y
        rw [prependRun]
        split <;> simp only [List.length_cons] at ih ⊢ <;> omega
    rw [hidden _ _ (by omega : i≠a) (by omega : i≠b)]
    omega

theorem cost_formula (v : valid w s = true) :
    3 * (pad w).length = s.length + 2 + turns s ∧ cost w s = turns s - 1 := by
  obtain ⟨_,g,p,q,r⟩ := parts v
  have h := Nat.le_trans (Nat.le_of_eq (fits_len p).symm) (tape_short 0 1 s)
  have big : 2 ≤ s.length := by simp [pad] at h; omega
  obtain ⟨x,y,t,rfl⟩ : ∃ x y t, s=x::y::t := by
    cases s with
    | nil => contradiction
    | cons x s => cases s with
      | nil => contradiction
      | cons y t => exact ⟨_,_,_,rfl⟩
  have e := count _ _ _ g
  rw [total,fits_len p,fits_len q,fits_len r] at e
  unfold cost
  omega

end Audit592.Coord.Corner
#print axioms Audit592.Coord.Corner.cost_formula
