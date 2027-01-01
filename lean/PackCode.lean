import PackCanon

/-! 每个分支取配对编码的一列，第零项留给父节点，从第一项起编码子树。 -/
namespace PackFinite
open PackTriangle
variable {n : Nat} {s : Nat → Nat} {p : Shape n} {x y : Path n}

theorem ord_subst (r : Rising s) (o : Ordered x) : Ordered (substPath s x) :=
  fun _ _ t => r (o _ _ t)
theorem Rising.inj (r : Rising s) {i j} (e : s i = s j) : i = j := by
  rcases Nat.lt_trichotomy i j with a|a|a
  · exact (Nat.ne_of_lt (r a) e).elim
  · exact a
  exact (Nat.ne_of_lt (r a) e.symm).elim
theorem Fits.subst (h : Fits p x y) (r : Rising s) :
    Fits p (substPath s x) (substPath s y) := by
  induction p with
  | fork M =>
    rw [Fits] at h ⊢
    refine ⟨ord_subst r h.1,ord_subst r h.2.1,fun i j e => h.2.2.1 i j (r.inj e),
      Eq.trans ?_ h.2.2.2.1,r h.2.2.2.2⟩
    exact mat_same.mpr (fun _ _ => ⟨fun t => r.reflect t,fun t => r t⟩)
  | under p ih =>
    rw [Fits] at h ⊢
    exact ⟨ord_subst r h.1,ord_subst r h.2.1,congrArg s h.2.2.1,ih h.2.2.2⟩

def pair (a b : Nat) := (a+b)*(a+b) + a
theorem pair_lt {a b c d} (h : a+b < c+d) : pair a b < pair c d := by
  have le := Nat.mul_le_mul h h
  change (a+b+1)*(a+b+1) ≤ (c+d)*(c+d) at le
  rw [Nat.succ_mul,Nat.mul_succ] at le
  unfold pair
  omega
theorem pair_inj {a b c d} (h : pair a b = pair c d) : a = c ∧ b = d := by
  rcases Nat.lt_trichotomy (a+b) (c+d) with u|e|u
  · exact (Nat.ne_of_lt (pair_lt u) h).elim
  · unfold pair at h; rw [e] at h; omega
  exact (Nat.ne_of_lt (pair_lt u) h.symm).elim
def seq (a j) := pair a (j+1)
theorem seq_rise (a) : Rising (seq a) := fun {_ _} h => pair_lt (by omega)

def code : {n : Nat} → Path n → Path n
  | 0,x => x
  | _+1,x => push (pair (x 0) 0) (substPath (seq (x 0)) (code (tl x)))

theorem code_order (x : Path n) : Ordered (code x) := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    rw [code]
    apply ord_push (ord_subst (seq_rise _) (ih _))
    intro i
    apply pair_lt
    omega

theorem code_mem (x : Path (n+1)) (i) : ∃ j, code x i = pair (x 0) j := by
  rw [code]
  cases i using Fin.cases
  · exact ⟨0,rfl⟩
  exact ⟨_,rfl⟩

theorem code_emb : Emb (code (n:=n)) := by
  intro x y xy
  induction n with
  | zero => exact xy
  | succ n ih =>
    rw [Lex] at xy
    simp only [code] <;> apply lex_push.mpr
    rcases xy with h|⟨e,t⟩
    · exact .inl (pair_lt (by omega))
    rw [e]
    exact .inr ⟨rfl,subst_emb (seq_rise _) _ _ (ih _ _ t)⟩

theorem code_fits (h : Lex x y) : ∃ p, Fits p (code x) (code y) := by
  induction n with
  | zero => exact False.elim h
  | succ n ih =>
    rw [Lex] at h
    rcases h with u|⟨e,t⟩
    · refine ⟨.fork (matrix (code x) (code y)),?_⟩
      rw [Fits]
      refine ⟨code_order _,code_order _,?_,rfl,?_⟩
      · intro i j eq
        obtain ⟨a,hx⟩ := code_mem x i
        obtain ⟨b,hy⟩ := code_mem y j
        exact Nat.ne_of_lt u (pair_inj (hx.symm.trans (eq.trans hy))).1
      simp only [code,push_z]
      exact pair_lt (by omega)
    obtain ⟨p,v⟩ := ih t
    refine ⟨.under p,?_⟩
    rw [Fits]
    refine ⟨code_order _,code_order _,?_⟩
    simp only [code,push_z,tl_push,e]
    exact ⟨trivial,v.subst (seq_rise _)⟩

theorem edge_type {G : Graph n} (bad : Bad G) : ∃ p x y, Fits p x y ∧ G x y := by
  obtain ⟨x,y,t,b⟩ := hits_emb.mp bad.2 _ code_emb
  obtain ⟨p,h⟩ := code_fits (code_emb.reflect t)
  exact ⟨p,_,_,h,b⟩

end PackFinite
#print axioms PackFinite.edge_type
