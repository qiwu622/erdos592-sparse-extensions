import BoxRUP

/-! 从有限分支证明构造 RUP 提示。归纳中允许保留已经推出的子句，
出现空子句时原检查器可提前结束。 -/
namespace Audit592.Box.RUP.Tree
def pos (i : Nat) := 2*i
def neg (i : Nat) := 2*i+1

def grow (d : DB) (c : Clause) := ∃ refs, spread d (Std.HashSet.ofList c) refs = true

inductive Path : DB → DB → Prop where
  | stay (d) : Path d d
  | more {d e : DB} {c : Clause} : Path d e → grow e c → Path d (e.push c)

variable {d e r : DB} {c g : Clause} {ls : List Nat} {P : Clause → Prop}

theorem Path.trans (a : Path d e) (b : Path e r) : Path d r := by
  induction b with
  | stay => exact a
  | more _ m ih => exact .more ih m

theorem Path.keep (h : Path d e) (m : c ∈ d) : c ∈ e := by
  induction h with
  | stay => exact m
  | more _ _ ih => exact Array.mem_push.mpr (.inl ih)

theorem Path.back (h : Path d e) (a : ∃ ts, conflict e ts) : ∃ ts, conflict d ts := by
  induction h with
  | stay => exact a
  | @more e c _ m ih =>
    obtain ⟨l,p⟩ := m
    obtain ⟨ts,u⟩ := a
    exact ih ⟨⟨c,l⟩::ts,Bool.and_eq_true_iff.mpr ⟨p,Bool.or_eq_true_iff.mpr (.inr u)⟩⟩

theorem subset (m : c ∈ d) (h : ∀ l ∈ c, l ∈ g) : grow d g := by
  obtain ⟨i,e⟩ := Array.mem_iff_getElem?.mp m
  refine ⟨[i],?_⟩
  have b : c.filter (fun l => !((Std.HashSet.ofList g).contains l)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro l a
    have t : l ∈ Std.HashSet.ofList g := Std.HashSet.mem_ofList.mpr
      (List.contains_iff_mem.mpr (h l a))
    simpa using t
  simp only [spread,e,b]

theorem done (h : Path d e) (m : ([] : Clause) ∈ e) : ∃ ts, conflict d ts := by
  obtain ⟨l,p⟩ := subset m (g:=[]) (fun _ a => a)
  exact h.back ⟨[⟨[],l⟩],Bool.and_eq_true_iff.mpr ⟨p,rfl⟩⟩

theorem split_refs (a : ls.map pos ∈ d) (b : ∀ i ∈ ls, (neg i :: g) ∈ d)
    (bad : Mark) (offg : ∀ l ∈ g, l ∈ bad) (todo : List Nat)
    (cover : ∀ i ∈ ls, pos i ∈ bad ∨ i ∈ todo) (sub : ∀ i ∈ todo, i ∈ ls) :
    ∃ refs, spread d bad refs = true := by
  induction todo generalizing bad with
  | nil =>
    obtain ⟨j,v⟩ := Array.mem_iff_getElem?.mp a
    have e : (ls.map pos).filter (fun l => !(bad.contains l)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro l h
      obtain ⟨i,k,rfl⟩ := List.mem_map.mp h
      simpa using (cover i k).resolve_right (by simp)
    exact ⟨[j],by simp only [spread,v,e]⟩
  | cons i todo ih =>
    obtain ⟨j,v⟩ := Array.mem_iff_getElem?.mp (b i (sub i List.mem_cons_self))
    have e : g.filter (fun l => !(bad.contains l)) = [] :=
      List.filter_eq_nil_iff.mpr (fun l m => by simpa using offg l m)
    by_cases y : neg i ∈ bad
    · exact ⟨[j],by simp [spread,v,e,y]⟩
    have u : inv (neg i) = pos i := by unfold inv neg pos; split <;> omega
    obtain ⟨l,h⟩ := ih (bad.insert (pos i))
      (fun l m => Std.HashSet.mem_insert.mpr (.inr (offg l m))) (by
        intro x m
        rcases cover x m with f|f
        · exact .inl (Std.HashSet.mem_insert.mpr (.inr f))
        rcases List.mem_cons.mp f with rfl|f
        · exact .inl (Std.HashSet.mem_insert.mpr (.inl (by simp)))
        exact .inr f)
      (fun x m => sub x (List.mem_cons_of_mem _ m))
    exact ⟨j::l,by simp [spread,v,e,y,u,h]⟩

theorem branch (a : ls.map pos ∈ d) (b : ∀ i ∈ ls, (neg i :: g) ∈ d) : grow d g :=
  split_refs a b _ (fun _ e => Std.HashSet.mem_ofList.mpr (List.contains_iff_mem.mpr e))
    ls (fun _ m => .inr m) (fun _ m => m)

end Audit592.Box.RUP.Tree
#print axioms Audit592.Box.RUP.Tree.branch
