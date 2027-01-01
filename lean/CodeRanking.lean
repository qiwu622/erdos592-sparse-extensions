import CodeSeparation

/-! 分叉先序编号和坐标整数的严格同序性。保留值不参与来源编号。 -/
namespace Audit592.Codes

def Rises (f : Nat → Nat) : Prop := ∀ ⦃i j⦄, i < j → f i < f j

theorem Rises.le_iff {f : Nat → Nat} (hf : Rises f) {i j : Nat} : f i ≤ f j ↔ i ≤ j := by
  rcases Nat.lt_trichotomy i j with h | rfl | h
  · have := hf h; omega
  · simp
  · have := hf h; omega

def Score.rename (f : Nat → Nat) (p : Score) : Score :=
  ⟨p.tier, if p.tier = 4 then p.origin else f p.origin⟩

@[simp] theorem Score.rename_tier (f : Nat → Nat) (p : Score) : (p.rename f).tier = p.tier := rfl
@[simp] theorem Score.rename_reserve (f : Nat → Nat) : reserve.rename f = reserve := rfl

theorem Score.rename_below {f : Nat → Nat} (hf : Rises f) (p q : Score) :
    (p.rename f).Below (q.rename f) ↔ p.Below q := by
  by_cases eq : p.tier = q.tier
  · simp only [Below, rename, eq, Nat.lt_irrefl, false_or, true_and]
    split
    · rfl
    · exact hf.le_iff
  · simp [Below, eq]

theorem Score.rename_join {f : Nat → Nat} (hf : Rises f) (p q : Score) :
    (p.join q).rename f = (p.rename f).join (q.rename f) := by
  by_cases h : p.Below q <;> simp [join, Score.rename_below hf, h]

/-- 在有穷先序列表之后按步长一补齐，使重编号在全体自然数上严格递增。 -/
def extend : Nat → List Nat → Nat → Nat
  | lo, [], i => lo+i
  | _, x::_, 0 => x
  | _, x::xs, i+1 => extend (x+1) xs i

theorem extend_bound {lo k : Nat} {xs : List Nat} (h : ∀ x ∈ xs, lo ≤ x) (hk : lo ≤ k) (i : Nat) :
    lo ≤ extend k xs i := by
  induction xs generalizing k i with
  | nil => rw [extend]; omega
  | cons x xs ih =>
    have hx := h _ List.mem_cons_self
    cases i with
    | zero => exact hx
    | succ i => exact ih (fun _ hy => h _ (List.mem_cons_of_mem _ hy)) (k := x+1) (by omega) i

theorem extend_rises {lo : Nat} {xs : List Nat} (pw : xs.Pairwise (· < ·)) :
    Rises (extend lo xs) := by
  induction xs generalizing lo with
  | nil => intro i j lt; simp only [extend]; omega
  | cons x xs ih =>
    obtain ⟨low,rest⟩ := List.pairwise_cons.mp pw
    intro i j lt
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero => exact extend_bound (lo := x+1) low (Nat.le_refl _) j
      | succ i => exact ih (lo := x+1) rest (Nat.lt_of_succ_lt_succ lt)

def enumerate (f : Nat → Nat) (i n : Nat) := (List.range' i n).map f

@[simp] theorem enumerate_length (f : Nat → Nat) (i n : Nat) : (enumerate f i n).length = n := by
  simp [enumerate]

theorem enumerate_add (f : Nat → Nat) (i m n : Nat) :
    enumerate f i (m+n) = enumerate f i m ++ enumerate f (i+m) n := by
  unfold enumerate
  rw [← List.range'_append, Nat.one_mul, List.map_append]

theorem enumerate_succ (f : Nat → Nat) (i n : Nat) :
    enumerate f i (n+1) = f i :: enumerate f (i+1) n := by simp [enumerate, List.range'_succ]

theorem enumerate_extend (lo : Nat) (xs : List Nat) : enumerate (extend lo xs) 0 xs.length = xs := by
  induction xs generalizing lo with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, enumerate_succ, extend]
    congr 1
    conv => rhs; rw [← ih (x+1)]
    simp [enumerate, List.range'_eq_map_range, List.map_map, Function.comp_def, Nat.add_comm 1,
      extend]

def Shape.nodes : Shape → Nat
  | .leaf => 0
  | .fork _ l r => (l.nodes + r.nodes) + 1

def Shape.gapsFrom : Shape → Nat → List Score
  | .leaf, _ => []
  | .fork b l r, i => l.gapsFrom (i+1) ++ ⟨b,i⟩ :: r.gapsFrom (i+1+l.nodes)

def Shape.scores (s : Shape) : List Score := reserve :: (s.gapsFrom 0 ++ [reserve])

theorem Shape.num_leaves (s : Shape) : s.leaves = s.nodes+1 := by
  induction s with
  | leaf => rfl
  | fork b l r il ir => rw [leaves,nodes,il,ir]; omega

@[simp] theorem Shape.gaps_length (s : Shape) (i : Nat) : (s.gapsFrom i).length = s.nodes := by
  induction s generalizing i with
  | leaf => rfl
  | fork b l r il ir => simp only [gapsFrom, nodes, List.length_append, List.length_cons, il, ir]; omega

@[simp] theorem Shape.scores_length (s : Shape) : s.scores.length = s.leaves + 1 := by
  simp [scores, num_leaves]

variable {s : Shape} {fs ms : List Nat} {cs : List Score}

theorem Readout.length (h : Readout s fs cs) : fs.length = s.nodes := by
  induction h with
  | leaf => rfl
  | fork _ _ il ir => simp [il,ir,Shape.nodes]

theorem Readout.ranked (h : Readout s fs cs) {k : Nat} (fit : s.Fits k) (cap : k ≤ 3)
    (f : Nat → Nat) (i : Nat) (eq : enumerate f i s.nodes = fs) :
    (s.gapsFrom i).map (Score.rename f) = cs := by
  induction h generalizing i k with
  | leaf => rfl
  | @fork b m l r fl fr cl cr hl hr il ir =>
    obtain ⟨_,hb,lf,rf⟩ := fit
    rw [Shape.nodes,enumerate_succ,enumerate_add,List.cons.injEq] at eq
    obtain ⟨el,er⟩ := List.append_inj eq.2 ((enumerate_length ..).trans hl.length.symm)
    rw [Shape.gapsFrom,List.map_append,List.map_cons,il lf (by omega) _ el,ir rf (by omega) _ er]
    simp [Score.rename,show b ≠ 4 by omega,eq.1]

/-- 真实整数域中的间隙表是抽象中序表的一次严格单调重编号。 -/
theorem Embeds.ranked {u : Tree} (h : Embeds root u s ms fs) (hu : Valid root u)
    (fit : s.Fits 3) (ord : (preorder u).Pairwise (· < ·)) :
    ∃ f, Rises f ∧ Separations (paint root u reserve) ms ((s.gapsFrom 0).map (Score.rename f)) := by
  obtain ⟨ds,read,sep⟩ := h.separations hu reserve (by simpa [Ordered] using ord)
  have hf := extend_rises (lo := 0) (ord.sublist h.subroots)
  refine ⟨_,hf,?_⟩
  rw [read.ranked fit (Nat.le_refl _) _ 0 (by rw [← read.length, enumerate_extend])]
  exact sep

end Audit592.Codes
#print axioms Audit592.Codes.Score.rename_below
#print axioms Audit592.Codes.Score.rename_join
#print axioms Audit592.Codes.Embeds.ranked
