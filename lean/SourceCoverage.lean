import SourceDomains

namespace Audit592.SourceLanguage

def snoc (p : Pattern) (b : Bool) (g : Nat) : Pattern :=
  ⟨p.gap, p.marks ++ [(b,g)]⟩

def mirrorAux (g : Nat) : List (Bool × Nat) → Pattern
  | [] => ⟨g,[]⟩
  | (b,h)::t => snoc (mirrorAux h t) b g

def mirror (p : Pattern) := mirrorAux p.gap p.marks

def exitAux (g : Nat) : List (Bool × Nat) → Nat
  | [] => g
  | (_,h)::t => exitAux h t

def exitGap (p : Pattern) := exitAux p.gap p.marks

theorem exit_snoc (p : Pattern) (c : Bool) (k : Nat) : exitGap (snoc p c k) = k := by
  obtain ⟨g,t⟩ := p
  induction t generalizing g with
  | nil => rfl
  | cons x t ih =>
    obtain ⟨b,h⟩ := x
    exact ih h

theorem exit_mirror (p : Pattern) : exitGap (mirror p) = p.gap := by
  obtain ⟨g,m⟩ := p
  cases m
  · rfl
  · rename_i x t
    obtain ⟨b,h⟩ := x
    exact exit_snoc (mirrorAux h t) b g

theorem Fits.rightGap (f : Fits p w) (a : allowed (exitGap p) b = true) :
    Fits p (w ++ [b]) := by
  induction f with
  | empty => exact .gap a (.empty _)
  | gap h _ ih => exact .gap h (ih a)
  | mark _ _ ih => exact .mark _ (ih a)

theorem Fits.rightMark (f : Fits p w) (b : Bool) (g : Nat) :
    Fits (snoc p b g) (w ++ [b]) := by
  induction f with
  | empty => exact .mark _ (.empty _)
  | gap h _ ih => exact .gap h ih
  | mark _ _ ih => exact .mark _ ih

theorem Fits.reflect (f : Fits p w) : Fits (mirror p) w.reverse := by
  induction f with
  | empty => exact .empty _
  | gap h _ ih => rw [List.reverse_cons]; exact ih.rightGap (by rw [exit_mirror]; exact h)
  | mark _ _ ih => rw [List.reverse_cons]; exact ih.rightMark _ _

theorem mirrored11 : extra11.map mirror = heads11 := by decide

def Product (ps : List Pattern) (a z : Nat) (w : List Nat) : Prop :=
  ∃ p ∈ ps, ∃ us, (us.intersperse [3]).flatten = w ∧ Domains false true (some a) (some z) p us

structure Mixed (a z : Nat) (w : List Nat) : Prop where
  clean : Clean w
  alphabet : Alphabet w
  odd : w.length % 2 = 1
  left : w.head? = some a
  right : w.getLast? = some z
  x : false ∈ sources false w
  y : true ∈ sources false w

theorem Mixed.reflect (h : Mixed a z w) : Mixed z a w.reverse := by
  exact ⟨clean_reverse h.clean, fun k hk => h.alphabet k (by simpa using hk),
    by simpa using h.odd, by simpa using h.right, by simpa using h.left,
    by simpa [odd_sources_reverse h.odd] using h.x,
    by simpa [odd_sources_reverse h.odd] using h.y⟩

theorem Mixed.product (h : Mixed a z w) (hp : p ∈ ps) (hf : Fits p (sources false w)) :
    Product ps a z w :=
  ⟨p,hp,factorization hf h.clean h.alphabet h.odd h.left h.right⟩

theorem product11 (h : Mixed 1 1 w) :
    Product heads11 1 1 w ∨ Product heads11 1 1 w.reverse := by
  obtain ⟨p,hp,hf⟩ := cover11 h.x h.y
  rcases List.mem_append.mp hp with hp|hp
  · exact .inl (h.product hp hf)
  · right
    apply h.reflect.product (p := mirror p)
    · rw [← mirrored11]
      exact List.mem_map_of_mem hp
    · rw [odd_sources_reverse h.odd]
      exact hf.reflect

theorem product12 (h : Mixed 1 2 w) :
    Product heads12 1 2 w ∨ Product extra12 1 2 w := by
  obtain ⟨p,hp,hf⟩ := cover12 h.x h.y
  rcases List.mem_append.mp hp with hp|hp
  · exact .inl (h.product hp hf)
  · exact .inr (h.product hp hf)

theorem product21 (h : Mixed 2 1 w) :
    Product heads12 1 2 w.reverse ∨ Product extra12 1 2 w.reverse :=
  product12 h.reflect

#print axioms mirrored11
#print axioms product12
#print axioms product11
#print axioms product21
end Audit592.SourceLanguage
