import PackEdges

/-! 以任意序数的无向边定义两两不交的坏染色族。
逐行有限与逐点有限分别给出公式的上界和下界。 -/
noncomputable section
open Set Ordinal PackTriangle PackFinite
open scoped Ordinal
namespace Independent592.FinitePower
universe u
variable {α : Ordinal.{u}} {n k : ℕ} {b : Bool}

def EdgeForward (c : Edge α → Colour) :=
  ∀ i, {j | relation c i j}.Finite
def EdgeRows (c : Edge α → Colour) :=
  ∀ i j : α.ToType, {z | idxOf j + ω = idxOf z + ω ∧ relation c i z}.Finite
def Packing (α : Ordinal.{u}) (sparse strong : Bool) (k : ℕ) :=
  ∃ F : Fin k → Edge α → Colour,
    (∀ i j e, F i e = .blue → F j e = .blue → i = j) ∧
    ∀ i, Loses (F i) ∧ (sparse = true →
      if strong then EdgeForward (F i) else EdgeRows (F i))

theorem forward_rows {c : Edge α → Colour} (h : EdgeForward c) : EdgeRows c :=
  fun i _ => (h i).subset fun _ p => p.2

theorem rows_of_edges {c : Edge (heightN.{u} n) → Colour} (h : EdgeRows c) :
    Rows (decode c) := by
  classical
  intro x y
  let v (i : (heightN.{u} n).ToType) := PackFinite.top ((coords n).symm i) (List.finRange n)
  obtain ⟨d,t⟩ := ((h (coords n x) (coords n y)).image v).bddAbove
  refine ⟨d,?_⟩
  intro z r e i
  have eq : idxOf (coords.{u} n y) + ω = idxOf (coords.{u} n z) + ω := by
    rw [coords_idx,coords_idx]
    exact same_row r
  have p : v (coords n z) ≤ d := t ⟨_,⟨eq,e⟩,rfl⟩
  simp only [v,Equiv.symm_apply_apply] at p
  exact (le_top z (List.finRange n) (v:=i) (by simp)).trans p

theorem edges_of_forward {c : Edge (heightN.{u} n) → Colour} (h : Forward (decode c)) :
    EdgeForward c := by
  classical
  intro i
  obtain ⟨L,t⟩ := h ((coords n).symm i)
  apply (L.toFinset.finite_toSet.image (coords n)).subset
  intro j v
  refine ⟨(coords n).symm j,List.mem_toFinset.mpr (t _ ?_),Equiv.apply_symm_apply _ _⟩
  change relation c i j at v
  simpa only [decode,Equiv.apply_symm_apply] using v

theorem packing_iff (strong : Bool) :
    Packing (heightN.{u} n) b strong k ↔ k ≤ total b n := by
  constructor
  · rintro ⟨F,a,t⟩
    apply upper
    refine ⟨fun i => decode (F i),?_,fun i => ⟨decoded_bad.mpr (t i).1,?_⟩⟩
    · rintro i j x y ⟨h,u⟩ ⟨_,v⟩
      exact a _ _ _ u v
    intro e
    apply rows_of_edges
    have p := (t i).2 e
    cases strong
    · exact p
    exact forward_rows p
  intro le
  obtain ⟨G,a,t⟩ := lower le
  let F := fun i => encode.{u} (G i)
  have eq i : decode (F i) = G i := roundtrip (t i).2.2
  refine ⟨F,?_,fun i => ⟨decoded_bad.mp (by rw [eq];exact (t i).1),?_⟩⟩
  · intro i j e u v
    apply a i j ((coords n).symm e.val.1) ((coords n).symm e.val.2)
    · simpa [F,encode] using u
    simpa [F,encode] using v
  intro p
  have q : EdgeForward (F i) := edges_of_forward (by rw [eq];exact (t i).2.1 p)
  cases strong
  · exact forward_rows q
  exact q

theorem binomial_paths (m n : ℕ) : paths m n = (m+n).choose m := by
  induction m generalizing n with
  | zero => simp [paths]
  | succ m ih =>
    induction n with
    | zero => simp [paths]
    | succ n i =>
      rw [paths,ih,i,show m+1+(n+1) = (m+(n+1))+1 by omega,
        show m+1+n = m+(n+1) by omega,Nat.choose_succ_succ]

def stepCount (sparse : Bool) (m : ℕ) :=
  if sparse then (2*m).choose (m+1) - (3^m-1)/2 else (2*m+1).choose m - 3^m

theorem step_closed (b : Bool) (m : ℕ) : term b m = stepCount b m := by
  cases b with
  | false =>
    simp only [term,stepCount,binomial_paths,Bool.false_eq_true,↓reduceIte]
    rw [show m+(m+1)=2*m+1 by omega]
  | true =>
    cases m with
    | zero => decide
    | succ m =>
      simp only [term,stepCount,binomial_paths,↓reduceIte]
      rw [show m+(m+2) = 2*(m+1) by omega]
      have eq := Nat.choose_symm (show m+1+1 ≤ 2*(m+1) by omega)
      rw [show 2*(m+1)-(m+1+1)=m by omega] at eq
      rw [eq]

theorem packing_formula (strong : Bool) :
    Packing (ω^(n:Ordinal.{u})) b strong k ↔
      k ≤ ∑ m ∈ Finset.range n, stepCount b m := by
  have eq : total b n = ∑ m ∈ Finset.range n, stepCount b m := by
    induction n with
    | zero => simp [total]
    | succ n ih => rw [total,ih,Finset.sum_range_succ,step_closed]
  exact (packing_iff strong).trans (by rw [eq])

end Independent592.FinitePower
#print axioms Independent592.FinitePower.packing_iff
#print axioms Independent592.FinitePower.packing_formula
