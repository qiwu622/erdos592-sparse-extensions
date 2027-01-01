import BoxTunnel

/-! 每列的一条正子句与拒绝态的负单元子句。所有筛选都提供原 narrow
所要求的 Link 及末端全拒绝机器，包含初始状态也不例外。 -/
namespace Audit592.Box.Build
open RUP.Tree
noncomputable section
def addr (k c i : Nat) := cap k * c + i
def ids (k c : Nat) := (List.range (cap k)).map (addr k c)

theorem polarity (j : Nat) :
    var (pos j) = j ∧ sign (pos j) = false ∧ var (neg j) = j ∧ sign (neg j) = true := by
  simp [var,sign,pos,neg] <;> omega

namespace Plane
variable {d u : DFA} {k : Nat} (p : Plane k d) {v : Vars} {c D : Nat}

def Numbered (v : Vars) (c : Nat) :=
  ∀ i, i < cap k → atom v (addr k c i) = ⟨c,p.part i⟩

theorem prune (n : p.Numbered v c) {f : Nat → Nat} (r : p.Projects u f)
    (is : List Nat) (ne : is ≠ []) (sz : ∀ i ∈ is, i < cap k)
    (all : ∀ i, i < cap k → u.accept (f i) = true → i ∈ is) :
    ∃ links, narrow v c u (is.map (addr k c) |>.map RUP.Tree.pos) links := by
  induction is generalizing u f with
  | nil => contradiction
  | cons j is ih =>
    let a := sieve u f j false
    have rest : ∀ i, i < cap k → a i → i ∈ is := by
      intro i m e
      have l := (Bool.and_eq_true_iff.mp e).1
      rcases List.mem_cons.mp (all i m l) with rfl|t
      · simp [a,sieve] at e
      exact t
    have g : ∃ links, narrow v c (p.machine a) (is.map (addr k c) |>.map RUP.Tree.pos) links := by
      by_cases z : is = []
      · subst is
        refine ⟨[],p.halt ?_⟩
        intro i m
        cases e : a i with
        | false => rfl
        | true => exact (List.not_mem_nil (rest i m e)).elim
      exact ih (p.same a) z (fun i e => sz i (List.mem_cons_of_mem _ e)) rest
    obtain ⟨ls,t⟩ := g
    refine ⟨p.link u f j false :: ls,?_⟩
    simp only [List.map_cons,narrow,(polarity _).1,(polarity _).2.1,n j (sz j List.mem_cons_self)]
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by simp,p.link_ok r j false⟩,t⟩

theorem some_state {ds : List DFA} (hd : ds[c]? = some d) (n : p.Numbered v c) :
    Has ds v D ((ids k c).map RUP.Tree.pos) := by
  obtain ⟨ls,g⟩ := p.prune n p.orig (List.range (cap k))
    (fun e => by have w := List.mem_range.mpr p.start; rw [e] at w; contradiction)
    (fun _ x => List.mem_range.mp x) (fun _ m _ => List.mem_range.mpr m)
  exact ⟨.column c ls,by rw [Evidence.test,hd]; exact g⟩

theorem reject {ds : List DFA} (hd : ds[c]? = some d) (n : p.Numbered v c)
    {j : Nat} (m : j < cap k) (dead : p.live j = false) :
    Has ds v D [neg (addr k c j)] := by
  refine ⟨.column c [p.link d p.pos j true],?_⟩
  simp only [Evidence.test,hd,narrow,(polarity _).2.2.1,(polarity _).2.2.2,n j m]
  have e : narrow v c (p.machine (sieve d p.pos j true)) [] [] := by
    apply p.halt
    intro i _
    by_cases eq : i=j
    · subst i
      change d.accept (p.pos j) = false at dead
      simp [sieve,dead]
    simp [sieve,eq]
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by simp,p.link_ok p.orig j true⟩,e⟩

end Plane
end
end Audit592.Box.Build
#print axioms Audit592.Box.Build.Plane.some_state
#print axioms Audit592.Box.Build.Plane.reject
