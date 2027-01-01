import SourceEssential

/-! 同一状态中保留原模式及其导数，逐步检查所有可能分支。 -/
namespace Audit592.SourceLanguage.Residual.Lift.Separation

abbrev Items := List (Pattern × Pattern)
structure Cell where
  items : Items
  lo : Nat
  hi : Nat

def start (both : Bool) (ps : List Pattern) : Items :=
  ps.map (fun p => (p,p)) ++ if both then ps.map (fun p => (p,mirror p)) else []

def next (xs : Items) (b : Bool) := xs.flatMap fun x =>
  (derive b x.2).map fun q => (x.1,q)

def included (xs ys : Items) := xs.all (ys.contains ·)

def finals (xs : Items) := (xs.filter fun x => x.2.marks.isEmpty).map Prod.fst

def checkCell (cs : Array Cell) (s : Cell) :=
  let a := finals s.items
  (a.all fun x => a.all fun y => x == y) &&
  (cs[s.lo]?.any fun t => included (next s.items false) t.items) &&
  (cs[s.hi]?.any fun t => included (next s.items true) t.items)

def valid (xs : Items) (cs : Array Cell) :=
  (cs[0]?.any fun s => included xs s.items) && cs.toList.all (checkCell cs)

def Hit (xs : Items) (w : List Bool) (p : Pattern) := ∃ q, (p,q) ∈ xs ∧ Fits q w

theorem advance {xs : Items} {w b p} (h : Hit xs (b::w) p) : Hit (next xs b) w p := by
  obtain ⟨r,m,f⟩ := h
  obtain ⟨q,k,a⟩ := fits_cons.mp f
  exact ⟨q,List.mem_flatMap.mpr ⟨(p,r),m,List.mem_map.mpr ⟨q,k,rfl⟩⟩,a⟩

theorem terminal {xs : Items} {p} (h : Hit xs [] p) : p ∈ finals xs := by
  obtain ⟨r,m,f⟩ := h
  exact List.mem_map.mpr ⟨(p,r),List.mem_filter.mpr ⟨m,by simp [fits_nil.mp f]⟩,rfl⟩

theorem atCell {cs : Array Cell} {j : Nat} {xs : Items}
    (h : (cs[j]?.any fun t => included xs t.items) = true) :
    ∃ s ∈ cs, ∀ {w p}, Hit xs w p → Hit s.items w p := by
  cases ht : cs[j]? with
  | none => simp [ht] at h
  | some t =>
    simp only [ht,Option.any_some,included,List.all_eq_true,List.contains_iff_mem] at h
    refine ⟨t,Array.mem_of_getElem? ht,?_⟩
    rintro w p ⟨r,m,f⟩
    exact ⟨r,h _ m,f⟩

theorem separated {xs : Items} {cs} (ok : valid xs cs = true) {w p q}
    (x : Hit xs w p) (y : Hit xs w q) : p = q := by
  obtain ⟨init,checks⟩ := Bool.and_eq_true_iff.mp ok
  suffices ∀ s ∈ cs, Hit s.items w p → Hit s.items w q → p = q by
    obtain ⟨s,m,f⟩ := atCell init
    exact this s m (f x) (f y)
  clear x y
  induction w with
  | nil =>
    intro s m a b
    have k := List.all_eq_true.mp checks s (by simpa using m)
    have u := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp k).1).1
    exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp u p (terminal a)) q (terminal b))
  | cons c w ih =>
    intro s m a b
    have k := List.all_eq_true.mp checks s (by simpa using m)
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp k
    cases c
    · obtain ⟨t,n,f⟩ := atCell (Bool.and_eq_true_iff.mp l).2
      exact ih t n (f (advance a)) (f (advance b))
    · obtain ⟨t,n,f⟩ := atCell r
      exact ih t n (f (advance a)) (f (advance b))

theorem forward {ps : List Pattern} {b p w} (m : p ∈ ps) (a : Fits p w) :
    Hit (start b ps) w p :=
  ⟨p,List.mem_append.mpr (.inl (List.mem_map.mpr ⟨p,m,rfl⟩)),a⟩

theorem backward {ps : List Pattern} {p w} (m : p ∈ ps) (a : Fits p w.reverse) :
    Hit (start true ps) w p :=
  ⟨mirror p,List.mem_append.mpr (.inr (List.mem_map.mpr ⟨p,m,rfl⟩)),by simpa using a.reflect⟩

end Audit592.SourceLanguage.Residual.Lift.Separation
