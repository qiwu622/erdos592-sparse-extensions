import Std

/-! 带提示的反向单元传播。数据库只按下标访问，后面的子句不能用于前面的推导。
偶码表示正文字，奇码表示负文字。 -/
namespace Audit592.Box.RUP

abbrev Clause := List Nat
abbrev DB := Array Clause
abbrev Mark := Std.HashSet Nat

def off (f : Nat → Bool) (l : Nat) := f (l/2) = (l%2==1)
def failAt (f : Nat → Bool) (c : Clause) := ∀ l ∈ c, off f l
def models (f : Nat → Bool) (db : DB) := ∀ (i : Nat) c, db[i]? = some c → ¬failAt f c
def inv (l : Nat) := if l%2=0 then l+1 else l-1

theorem opposite {f : Nat → Bool} {l : Nat} (h : ¬off f l) : off f (inv l) := by
  have q : inv l/2=l/2 := by unfold inv; split <;> omega
  unfold off at *
  rw [q]
  cases e : f (l/2) <;> simp [e,inv] at * <;> split <;> omega

def spread (db : DB) : Mark → List Nat → Bool
  | _, [] => false
  | bad, i::is =>
    match db[i]? with
    | none => false
    | some u =>
      match u.filter (fun l => !(bad.contains l)) with
      | [] => true
      | [x] => spread db (bad.insert (inv x)) is
      | _ => false

variable {f : Nat → Bool} {db : DB} {bad : Mark} {steps : List Nat}

theorem spread_sound (ok : models f db) (m : ∀ l ∈ bad, off f l)
    (e : spread db bad steps) : False := by
  induction steps generalizing bad with
  | nil => contradiction
  | cons i is ih =>
    rw [spread] at e
    split at e
    · contradiction
    next u h =>
      have g := ok i u h
      have rest (l : Nat) (a : l ∈ u) (b : ¬off f l) :
          l ∈ u.filter (fun l => !(bad.contains l)) := by
        exact List.mem_filter.mpr ⟨a,by simp; exact fun v => b (m l v)⟩
      split at e
      · rename_i k
        apply g
        intro l a
        apply Classical.byContradiction
        intro b
        have j := rest l a b
        rw [k] at j
        contradiction
      · rename_i x k
        have z : ¬ off f x := by
          intro d
          apply g
          intro l a
          apply Classical.byContradiction
          intro b
          have j := rest l a b
          rw [k,List.mem_singleton] at j
          exact b (j.symm ▸ d)
        refine ih (bad:=bad.insert (inv x)) ?_ e
        intro l a
        rcases Std.HashSet.mem_insert.mp a with t|t
        · obtain rfl := eq_of_beq t
          exact opposite z
        exact m l t
      · contradiction

structure Step where
  goal : Clause
  refs : List Nat

def conflict : DB → List Step → Bool
  | _, [] => false
  | d, t::ts =>
    spread d (Std.HashSet.ofList t.goal) t.refs &&
      (t.goal.isEmpty || conflict (d.push t.goal) ts)

theorem unsat {p : List Step} (e : conflict db p) (m : models f db) : False := by
  induction p generalizing db with
  | nil => contradiction
  | cons t ts ih =>
    obtain ⟨a,k⟩ := Bool.and_eq_true_iff.mp e
    have u : ¬failAt f t.goal := by
      intro h
      exact spread_sound m (fun l b => h l (List.contains_iff_mem.mp (Std.HashSet.mem_ofList.mp b))) a
    rcases Bool.or_eq_true_iff.mp k with nil|go
    · apply u
      simp [failAt,List.isEmpty_iff.mp nil]
    apply ih go
    intro i c h
    rw [Array.getElem?_push] at h
    split at h
    · obtain rfl := Option.some.inj h
      exact u
    exact m _ _ h

end Audit592.Box.RUP
#print axioms Audit592.Box.RUP.unsat
