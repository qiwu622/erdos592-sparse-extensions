import CoordScan

/-! 逆扫游程计数的单调性。预算是已开启的游程数减去动作数。 -/
namespace Audit592.Coord

def Cursor.current (t : List Nat) (a b i : Nat) (s : Cursor) : Prop :=
  0 < s.k ∧ actor a b (t.length-s.k) = i

theorem push_idle {t : List Nat} {a b i h : Nat} {s r : Cursor}
    (na : i ≠ a) (nb : i ≠ b) (e : push t a b i h s = some r) : r = s := by
  simpa [push,na,nb] using e.symm

theorem push_active {t : List Nat} {a b i h : Nat} {s r : Cursor}
    (m : i = a ∨ i = b) (e : push t a b i h s = some r) :
    r.current t a b i ∧ (r.k = s.k ∨ r.k = s.k + 1) := by
  have ha : (i == a || i == b) = true := by simpa using m
  simp only [push,ha,↓reduceIte] at e
  split at e
  · rename_i c
    simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at c
    split at e
    · cases e
      exact ⟨⟨Nat.pos_of_ne_zero c.1,c.2.symm⟩,.inl rfl⟩
    · contradiction
  · split at e
    · rename_i c
      simp only [Bool.and_eq_true,beq_iff_eq] at c
      cases e
      exact ⟨⟨Nat.zero_lt_succ _,c.1.2.symm⟩,.inr rfl⟩
    · contradiction

theorem push_ge {t : List Nat} {a b i h : Nat} {s r : Cursor}
    (e : push t a b i h s = some r) : s.k ≤ r.k := by
  by_cases m : i = a ∨ i = b
  · rcases (push_active m e).2 with h|h <;> omega
  · rw [push_idle (fun h => m (.inl h)) (fun h => m (.inr h)) e]
    exact Nat.le_refl _

theorem push_positive {t : List Nat} {a b i h : Nat} {s r : Cursor}
    (m : i = a ∨ i = b) (e : push t a b i h s = some r) : 0 < r.k :=
  (push_active m e).1.1

theorem push_lt_of_current {t : List Nat} {a b i j h : Nat} {s r : Cursor}
    (m : i = a ∨ i = b) (e : push t a b i h s = some r)
    (prev : s.current t a b j) (ne : i ≠ j) : s.k < r.k := by
  obtain ⟨curr,k⟩ := push_active m e
  rcases k with eq|eq
  · have c := curr.2
    rw [eq,prev.2] at c
    exact False.elim (ne c.symm)
  · omega

theorem next_parts {t : List Nat} {s r : State} {i h : Nat}
    (e : next t s i h = some r) :
    i < 3 ∧ i ≠ s.last ∧ 1 ≤ h ∧ h ≤ 3 ∧ r.last = i ∧
    push t 0 1 i h s.x = some r.x ∧ push t 0 2 i h s.y = some r.y ∧
    push t 1 2 i h s.z = some r.z := by
  unfold next at e
  split at e
  · rename_i leg
    simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at leg
    cases ex : push t 0 1 i h s.x <;> simp [ex] at e
    cases ey : push t 0 2 i h s.y <;> simp [ey] at e
    cases ez : push t 1 2 i h s.z <;> simp [ez] at e
    cases e
    exact ⟨leg.1.1.1,leg.1.1.2,leg.1.2,leg.2,rfl,rfl,rfl,rfl⟩
  · contradiction

def State.recent (t : List Nat) (s : State) : Prop :=
  s.last < 3 ∧
    ((s.last = 0 ∨ s.last = 1) → s.x.current t 0 1 s.last) ∧
    ((s.last = 0 ∨ s.last = 2) → s.y.current t 0 2 s.last) ∧
    ((s.last = 1 ∨ s.last = 2) → s.z.current t 1 2 s.last)

theorem next_recent {t : List Nat} {s r : State} {i h : Nat}
    (e : next t s i h = some r) : r.recent t := by
  obtain ⟨hi,-,-,-,a,ex,ey,ez⟩ := next_parts e
  unfold State.recent
  rw [a]
  exact ⟨hi,fun m => (push_active m ex).1,fun m => (push_active m ey).1,
    fun m => (push_active m ez).1⟩

theorem Walk.recent {t : List Nat} {s : State} (w : Walk t s n) :
    s = Coord.start ∨ s.recent t := by
  cases w with
  | start => exact .inl rfl
  | step _ e => exact .inr (next_recent e)

theorem next_level {t : List Nat} {s r : State} {i h : Nat}
    (inv : s = Coord.start ∨ s.recent t) (e : next t s i h = some r) : s.level < r.level := by
  obtain ⟨hi,ne,-,-,-,ex,ey,ez⟩ := next_parts e
  have gx := push_ge ex
  have gy := push_ge ey
  have gz := push_ge ez
  unfold State.level
  have ti : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases inv with eq|⟨hj,cx,cy,cz⟩
  · subst s
    change 0 < r.x.k + r.y.k + r.z.k
    rcases ti with ei|ei|ei
    · have p := push_positive (.inl ei) ex
      omega
    · have p := push_positive (.inr ei) ex
      omega
    · have p := push_positive (.inr ei) ey
      omega
  · have tj : s.last = 0 ∨ s.last = 1 ∨ s.last = 2 := by omega
    rcases ti with ei|ei|ei <;> rcases tj with ej|ej|ej
    · omega
    · have p := push_lt_of_current (.inl ei) ex (cx (.inr ej)) ne
      omega
    · have p := push_lt_of_current (.inl ei) ey (cy (.inr ej)) ne
      omega
    · have p := push_lt_of_current (.inr ei) ex (cx (.inl ej)) ne
      omega
    · omega
    · have p := push_lt_of_current (.inl ei) ez (cz (.inr ej)) ne
      omega
    · have p := push_lt_of_current (.inr ei) ey (cy (.inl ej)) ne
      omega
    · have p := push_lt_of_current (.inr ei) ez (cz (.inl ej)) ne
      omega
    · omega

theorem Walk.le_level {t : List Nat} {s : State} (w : Walk t s n) : n ≤ s.level := by
  induction w with
  | start => decide
  | step w e ih => have inc := next_level w.recent e; omega

theorem next_gap {t : List Nat} {s r : State} {i h n : Nat}
    (w : Walk t s n) (e : next t s i h = some r) :
    r.level - (n+1) = (s.level-n) + (r.level-s.level-1) := by
  have le := w.le_level
  have inc := next_level w.recent e
  omega

theorem State.complete_level {t : List Nat} {s : State} (a : s.complete t = true) :
    s.level = 3 * t.length := by
  simp only [State.complete,Bool.and_eq_true,beq_iff_eq] at a
  rcases a with ⟨⟨⟨⟨⟨x,y⟩,z⟩,-⟩,-⟩,-⟩
  simp [State.level,x,y,z]
  omega

#print axioms next_gap
end Audit592.Coord
