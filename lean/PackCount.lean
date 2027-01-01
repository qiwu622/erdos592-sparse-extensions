import PackBlocks

/-!
固定首尾方向，计数无三点循环的矩阵。第一项的重复和两种起段的选法互斥。
-/
namespace PackFinite
variable {n t : Nat} {a b : Bool}

def Ends (a b : Bool) (M : Square (n+1)) :=
  Valid M ∧ M 0 0 = a ∧ M (Fin.last n) (Fin.last n) = b
def EndsR (b : Bool) (M : Square (n+1)) :=
  Valid M ∧ M (Fin.last n) (Fin.last n) = b

theorem ends_right {r s : Nat} (p : Size (Ends (n:=n) true b) r)
    (q : Size (Ends (n:=n) false b) s) : Size (EndsR (n:=n) b) (r+s) := by
  apply (p.sum q (fun _ h k => Bool.noConfusion (h.2.1.symm.trans k.2.1))).congr
  intro M
  constructor
  · rintro (⟨v,_,t⟩ | ⟨v,_,t⟩) <;> exact ⟨v,t⟩
  rintro ⟨v,t⟩
  cases c : M 0 0
  · exact .inr ⟨v,c,t⟩
  exact .inl ⟨v,c,t⟩

theorem split_count (a : Bool) (c : Size (EndsR (n:=n) b) t) :
    Size (fun M : Square (n+2) => Ends a b M ∧ Split M) t := by
  refine c.map (cut a) (fun _ _ h => congrArg rest h) ?_ ?_
  · rintro M ⟨v,e⟩
    exact ⟨⟨v.cut a,rfl,e⟩,rfl,rfl⟩
  rintro M ⟨⟨v,r,e⟩,s⟩
  exact ⟨rest M,⟨v.rest,e⟩,r ▸ cut_of_split v.1 s⟩

theorem double_count (c : Size (Ends (n:=n) a b) t) :
    Size (fun M : Square (n+2) => Ends a b M ∧ ¬ Split M) t := by
  refine c.map double (fun _ _ h => congrArg rest h) ?_ ?_
  · rintro M ⟨v,r,e⟩
    refine ⟨⟨v.double,r,e⟩,fun h => ?_⟩
    have lo : M 0 0 = true := h.1
    have hi : M 0 0 = false := h.2
    exact Bool.noConfusion (lo.symm.trans hi)
  rintro M ⟨⟨v,r,e⟩,s⟩
  have h := double_of_nonsplit v s
  exact ⟨rest M,⟨v.rest,(congrArg (fun N : Square (n+2) => N 0 0) h).trans r,e⟩,h⟩

def walks (a b : Bool) (n : Nat) := (3^n - 1) / 2 + if a = b then 1 else 0

theorem ends_count (n) (a b) : Size (Ends (n:=n) a b) (walks a b n) := by
  induction n generalizing a b with
  | zero =>
    by_cases e : a = b
    · subst b
      rw [show walks a a 0 = 1 by simp [walks]]
      apply Size.single (fun _ _ => a)
      · exact ⟨⟨fun _ _ _ _ _ _ h => h,fun _ _ _ _ => rfl⟩,rfl,rfl⟩
      intro M h
      funext i j
      have x : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
      have y : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt))
      rw [x,y]
      exact h.2.1
    rw [show walks a b 0 = 0 by simp [walks,e]]
    exact Size.empty fun _ h => e (h.2.1.symm.trans h.2.2)
  | succ n ih =>
    have odd (k : Nat) : 3^k = 2*((3^k - 1) / 2) + 1 := by
      induction k with
      | zero => decide
      | succ k h => rw [Nat.pow_succ]; omega
    have eq : walks a b (n+1) = walks true b n + walks false b n + walks a b n := by
      have := odd n
      cases a <;> cases b <;> simp only [walks, Nat.pow_succ] <;> simp <;> omega
    rw [eq]
    have k := split_count a (ends_right (ih true b) (ih false b))
    apply (k.sum (double_count (ih a b)) (fun _ p q => q.2 p.2)).congr
    intro M
    exact ⟨fun h => h.elim And.left And.left,fun h =>
      (Classical.em (Split M)).elim (fun u => .inl ⟨h,u⟩) (fun u => .inr ⟨h,u⟩)⟩

theorem head_count (n) :
    Size (fun M : Square (n+1) => First M ∧ Coherent M) (3^n) := by
  have odd (k : Nat) : 3^k = 2*((3^k - 1) / 2) + 1 := by
    induction k with
    | zero => decide
    | succ k h => rw [Nat.pow_succ]; omega
  have eq : 3^n = walks true true n + walks true false n := by
    have := odd n
    simp [walks]
    omega
  rw [eq]
  apply ((ends_count n true true).sum (ends_count n true false)
    (fun _ p q => Bool.noConfusion (p.2.2.symm.trans q.2.2))).congr
  intro M
  constructor
  · rintro (⟨⟨s,c⟩,h,_⟩ | ⟨⟨s,c⟩,h,_⟩) <;> exact ⟨⟨s,h⟩,c⟩
  rintro ⟨⟨s,h⟩,c⟩
  cases e : M (Fin.last n) (Fin.last n)
  · exact .inr ⟨⟨s,c⟩,h,e⟩
  exact .inl ⟨⟨s,c⟩,h,e⟩

def Good (sparse : Bool) (M : Square (n+1)) :=
  First M ∧ ¬ Coherent M ∧ (sparse = true → LastX M)

def term (sparse : Bool) (n : Nat) :=
  if sparse then (match n with
    | 0 => 0
    | k+1 => paths k (k+2) - (3^(k+1)-1)/2)
  else paths n (n+1) - 3^n

theorem term_count (sparse : Bool) (n) : Size (Good (n:=n) sparse) (term sparse n) := by
  cases sparse with
  | false =>
    apply ((first_count n).diff (head_count n) (fun _ h => h.1)).congr
    intro M
    exact ⟨fun h => ⟨h.1,fun k => h.2 ⟨h.1,k⟩,by simp⟩,fun h =>
      ⟨h.1,fun k => h.2.1 k.2⟩⟩
  | true =>
    cases n with
    | zero =>
      apply Size.empty
      intro M h
      have e : M 0 0 = false := h.2.2 rfl
      exact Bool.noConfusion (h.1.2.symm.trans e)
    | succ k =>
      have h := (sparse_count k).diff (ends_count (k+1) true false)
        (fun _ h => ⟨⟨h.1.1,h.2.1⟩,h.2.2⟩)
      apply h.congr
      intro M
      exact ⟨fun p => ⟨p.1.1,fun c => p.2 ⟨⟨p.1.1.1,c⟩,p.1.1.2,p.1.2⟩,fun _ => p.1.2⟩,
        fun p => ⟨⟨p.1,p.2.2 rfl⟩,fun q => p.2.1 q.1.2⟩⟩

end PackFinite
#print axioms PackFinite.ends_count
#print axioms PackFinite.term_count
