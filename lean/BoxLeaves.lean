import BoxProofTree
import BoxCertificate

/-! 叶子只保留有真实检查证据的子句。把分支树线性化时，
所有叶子先入库，之后的推导只引用已经入库的项。 -/
namespace Audit592.Box.RUP.Tree
variable {d e : DB} {c g : Clause} {ls : List Nat} {P : Clause → Prop}

def Derives (P : Clause → Prop) (g : Clause) :=
  ∃ leaves : List Clause, (∀ c ∈ leaves, P c) ∧
    ∀ d : DB, (∀ c ∈ leaves, c ∈ d) → ∃ e, Path d e ∧ g ∈ e

theorem weaken (m : P c) (h : ∀ l ∈ c, l ∈ g) : Derives P g := by
  refine ⟨[c],by simpa using m,fun d a => ⟨d.push g,?_,?_⟩⟩
  · exact .more (.stay _) (subset (a c List.mem_cons_self) h)
  exact Array.mem_push.mpr (.inr rfl)

theorem leaf (m : P g) : Derives P g := weaken m (fun _ h => h)

theorem collect (b : ∀ i ∈ ls, Derives P (neg i :: g)) :
    ∃ leaves : List Clause, (∀ c ∈ leaves, P c) ∧
    ∀ d : DB, (∀ c ∈ leaves, c ∈ d) → ∃ e, Path d e ∧ ∀ i ∈ ls, (neg i :: g) ∈ e := by
  induction ls with
  | nil => exact ⟨[],by simp,fun d _ => ⟨d,.stay _,by simp⟩⟩
  | cons i ls ih =>
    obtain ⟨a,p,u⟩ := b i List.mem_cons_self
    obtain ⟨s,q,v⟩ := ih (fun j m => b j (List.mem_cons_of_mem _ m))
    refine ⟨a++s,?_,?_⟩
    · intro c h
      exact (List.mem_append.mp h).elim (p c) (q c)
    intro d h
    obtain ⟨e,g1,x⟩ := u d (fun c m => h c (List.mem_append_left _ m))
    obtain ⟨r,g2,y⟩ := v e (fun c m => g1.keep (h c (List.mem_append_right _ m)))
    exact ⟨r,g1.trans g2,List.forall_mem_cons.mpr ⟨g2.keep x,y⟩⟩

theorem split (a : P (ls.map pos)) (b : ∀ i ∈ ls, Derives P (neg i :: g)) :
    Derives P g := by
  obtain ⟨s,q,v⟩ := collect b
  refine ⟨ls.map pos :: s,List.forall_mem_cons.mpr ⟨a,q⟩,?_⟩
  intro d h
  obtain ⟨x,y⟩ := List.forall_mem_cons.mp h
  obtain ⟨e,l,j⟩ := v d y
  exact ⟨e.push g,.more l (branch (l.keep x) j),Array.mem_push.mpr (.inr rfl)⟩

theorem finish (a : Derives P []) :
    ∃ (d : DB) (ts : List Step), conflict d ts ∧ ∀ c ∈ d, P c := by
  obtain ⟨s,q,v⟩ := a
  obtain ⟨e,l,x⟩ := v s.toArray (fun _ m => List.mem_toArray.mpr m)
  obtain ⟨ts,t⟩ := done l x
  exact ⟨_,ts,t,fun _ m => q _ (List.mem_toArray.mp m)⟩

end Audit592.Box.RUP.Tree

namespace Audit592.Box.Build
def Has (ds : List DFA) (vs : Vars) (D : Nat) (c : RUP.Clause) :=
  ∃ v, Evidence.test ds vs D c v = true

theorem certify {ds : List DFA} {vs : Vars} {D : Nat}
    (h : RUP.Tree.Derives (Has ds vs D) []) : ∃ c : Certificate, c.check ds D = true := by
  classical
  obtain ⟨db,ts,e,r⟩ := RUP.Tree.finish h
  let give := fun (_ : Nat) (l : RUP.Clause) =>
    if m : l ∈ db then (r l m).choose else Evidence.column 0 []
  let c : Certificate := ⟨vs,db,ts,give⟩
  refine ⟨c,Bool.and_eq_true_iff.mpr ⟨e,List.all_eq_true.mpr ?_⟩⟩
  intro i h
  have l : i < db.size := List.mem_range.mp h
  have m : db[i] ∈ db := Array.getElem_mem l
  change c.row ds D i = true
  simpa [Certificate.row,c,Array.getElem?_eq_getElem l,give,m] using (r _ m).choose_spec

end Audit592.Box.Build
#print axioms Audit592.Box.Build.certify
