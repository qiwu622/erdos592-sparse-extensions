import SourceColumns

/-! 对第 50 步残余，只用九种来源模式导数。未给来源串和原词设置长度上界。 -/
namespace Audit592.SourceLanguage.Residual

def Matches (ps : List Pattern) (l : List Bool) : Prop := ∃ p ∈ ps, Fits p l

theorem nullable_spec {ps : List Pattern} : nullable ps = true ↔ Matches ps [] := by
  simp [nullable, Matches, fits_nil]

theorem matches_cons {ps : List Pattern} {b : Bool} {l : List Bool} :
    Matches ps (b::l) ↔ Matches (ps.flatMap (derive b)) l := by
  constructor
  · rintro ⟨p,h,f⟩
    obtain ⟨q,hq,g⟩ := fits_cons.mp f
    exact ⟨q,List.mem_flatMap.mpr ⟨p,h,hq⟩,g⟩
  · rintro ⟨q,hq,g⟩
    obtain ⟨p,h,f⟩ := List.mem_flatMap.mp hq
    exact ⟨p,h,fits_cons.mpr ⟨q,f,g⟩⟩

structure Tag where
  b : Bool
  first : Nat
  prev : Nat
  seenX : Bool
  seenY : Bool
  ps : List Pattern
  deriving DecidableEq, Repr

def initial : Tag := ⟨false,0,0,false,false,extra12⟩

def advance (s : Tag) (x : Nat) : Tag :=
  ⟨!s.b, if s.first = 0 then x else s.first, x,
   s.seenX || (x == 3 && !s.b), s.seenY || (x == 3 && s.b),
   if x = 3 then s.ps.flatMap (derive s.b) else s.ps⟩

def finish (s : Tag) : Bool :=
  s.b && s.seenX && s.seenY &&
    ((s.first == 1 && s.prev == 1) ||
     (s.first == 1 && s.prev == 2 && !nullable s.ps) || (s.first == 2 && s.prev == 1))

def Ends (a z : Nat) (ps : List Pattern) (bs : List Bool) :=
  a = 1 ∧ z = 1 ∨ a = 1 ∧ z = 2 ∧ ¬Matches ps bs ∨ a = 2 ∧ z = 1

def leftmost (a : Nat) (w : List Nat) := if a = 0 then w.head?.getD 0 else a

theorem leftmost_cons {a x : Nat} (hx : 1 ≤ x) (w : List Nat) :
    leftmost a (x::w) = leftmost (if a = 0 then x else a) w := by
  by_cases ha : a = 0 <;> simp [leftmost, ha, show x ≠ 0 by omega]

def Post (s : Tag) (w : List Nat) : Prop :=
  (s.prev = 0 ∨ s.prev = 3 → w.head? ≠ some 3) ∧ NoPair w ∧ after s.b w = true ∧
  (s.seenX = true ∨ false ∈ sources s.b w) ∧ (s.seenY = true ∨ true ∈ sources s.b w) ∧
  Ends (leftmost s.first w) (finalLetter s.prev w) s.ps (sources s.b w)

theorem post_nil {s : Tag} (h : finish s) : Post s [] := by
  have left : leftmost s.first [] = s.first := by
    by_cases a : s.first = 0 <;> simp [leftmost,a]
  simp only [finish,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true',
    or_assoc] at h
  exact ⟨by simp,by simp [NoPair],by rw [after_nil]; exact h.1.1.1,
    .inl h.1.1.2,.inl h.1.2,by rw [left]; simpa only [Ends,finalLetter,List.getLast?_nil,
      Option.getD_none,sources,and_assoc,← nullable_spec,Bool.not_eq_true] using h.2⟩

theorem post_cons {s : Tag} {x : Nat} {w : List Nat} (hx : 1 ≤ x)
    (h : safe s.prev x) (k : Post (advance s x) w) : Post s (x::w) := by
  obtain ⟨a,n,e,dx,dy,r⟩ := k

  refine ⟨fun p => by simpa using safe_iff.mp h p,
          noPair_cons.mpr ⟨fun q => a (.inr q),n⟩,by rw [after_cons]; exact e,?_⟩
  rw [leftmost_cons hx,final_cons]
  by_cases gx : x = 3
  · cases hb : s.b <;>
      simp [advance,hb,gx,sources,Ends,matches_cons] at dx dy r ⊢ <;> exact ⟨by assumption,r⟩
  · simp [advance,gx,sources] at dx dy r ⊢
    exact ⟨dx,dy,r⟩

def Shape (w : List Nat) : Prop :=
  Mixed 1 1 w ∨ (Mixed 1 2 w ∧ ¬Matches extra12 (sources false w)) ∨ Mixed 2 1 w

theorem shape {w : List Nat} (ha : Alphabet w) (p : Post initial w) : Shape w := by
  obtain ⟨_,n,e,dx,dy,r⟩ := p
  have odd : w.length % 2 = 1 := by simpa [initial,after] using e
  have x : false ∈ sources false w := by simpa [initial] using dx
  have y : true ∈ sources false w := by simpa [initial] using dy
  have pair {a z : Nat} (hl : leftmost 0 w = a) (hr : finalLetter 0 w = z)
      (al : 1 ≤ a ∧ a ≤ 2) (az : 1 ≤ z ∧ z ≤ 2) : Mixed a z w := by
    have ne : w ≠ [] := by intro k; simp [k] at odd
    have u : w.head? = some a := by
      cases w with
      | nil => contradiction
      | cons h t => exact congrArg some hl
    have v : w.getLast? = some z := by
      unfold finalLetter at hr
      cases hz : w.getLast? with
      | none => simp [hz] at hr; omega
      | some q => simpa [hz] using congrArg some hr
    exact ⟨⟨ne, by rw [u]; simp; omega, by rw [v]; simp; omega,n⟩,ha,odd,u,v,x,y⟩
  rcases r with ⟨l,t⟩|⟨l,t,extra⟩|⟨l,t⟩
  · exact .inl (pair l t (by decide) (by decide))
  · exact .inr (.inl ⟨pair l t (by decide) (by decide),extra⟩)
  · exact .inr (.inr (pair l t (by decide) (by decide)))

theorem from12 {w : List Nat} (h : Mixed 1 2 w) (k : ¬Matches extra12 (sources false w)) :
    Product heads12 1 2 w := by
  obtain ⟨p,hp,hf⟩ := cover12 h.x h.y
  rcases List.mem_append.mp hp with hp|hp
  · exact h.product hp hf
  · exact False.elim (k ⟨p,hp,hf⟩)

def Handled (w : List Nat) := Product heads11 1 1 w ∨ Product heads12 1 2 w

theorem reduce {w : List Nat} (a : Shape w) (b : Shape w.reverse) :
    Handled w ∨ Handled w.reverse := by
  rcases a with a|⟨a,k⟩|a
  · exact (product11 a).imp Or.inl Or.inl
  · exact .inl (.inr (from12 a k))
  · rcases b with b|⟨b,k⟩|b
    · have h := b.right
      simp [a.left] at h
    · exact .inr (.inr (from12 b k))
    · have h := b.left
      simp [a.right] at h

#print axioms reduce
end Audit592.SourceLanguage.Residual
