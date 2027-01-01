import ShortCut
import BoxComplete

/-!
逐列从右向左删段。同一个产品内保留每列的自动机终态。
后缀的接受位可以越过分隔符向左传递，无须不同列具有相同的取值范围。
-/
namespace Audit592.Coord.Short
open Mix Tensor Threshold Corner SourceLanguage Box Box.Build
variable {w v : Word} {d : DFA} {k D z : Nat} {p : Pattern} {us vs : Box.Parts}

theorem parity : Prefix (fun u => u.length % 2) 2 := by
  constructor
  · intro u _; omega
  intro u v e r
  simp only [List.length_append]
  omega

theorem plain (h : WordOK w) (k : Nat) :
    ∃ v : Word, v.Sublist w ∧ v.length < width 2 k ∧ WordOK v ∧ code k w = code k v := by
  obtain ⟨u,m,l,e,s⟩ := reduce parity h.2 [4,4] k
  exact ⟨u,m,l,⟨e.symm.trans h.1,fun i t => h.2 _ (m.subset t)⟩,s⟩

theorem prefixDFA (h : Small d) : Prefix (place d) 9 := by
  constructor
  · exact fun _ => place_ok h
  intro u v e r
  unfold Build.place at *
  rw [List.foldl_append,List.foldl_append,e]

theorem shrink (c : Column) (h : c.holds w) (s : Word) (k : Nat) :
    ∃ v : Word, v.Sublist w ∧ v.length < width 9 k ∧ c.holds v ∧
      state k (w++s) = state k (v++s) := by
  have a := h.alphabet
  obtain ⟨u,m,l,e,t⟩ := reduce (prefixDFA (source_small c)) a s k
  refine ⟨u,m,l,Build.holds (fun i j => a i (m.subset j)) ?_,t⟩
  have b : (source c).has w :=
    read_ok c (Nat.zero_lt_succ _) a ((Column.exact c a).mpr h)
  rw [arrival,← e,← arrival]
  exact b

def SmallRows (k : Nat) (us : Box.Parts) := ∀ u ∈ us, u.length < width 9 k

theorem shorten {b e l r} (h : Domains b e l r p us) (k : Nat) :
    ∃ vs, Domains b e l r p vs ∧ SmallRows k vs ∧ (glue vs).Sublist (glue us) ∧
      code k (glue us) = code k (glue vs) := by
  induction h with
  | @last b e l r g u h =>
    obtain ⟨v,m,d,a,t⟩ := shrink ⟨b,e,l,r,g⟩ h [4,4] k
    exact ⟨[v],.last a,by simpa [SmallRows] using d,by simpa [glue] using m,
      by simpa [glue,code] using t⟩
  | @cut b c l g u e r j t us h a ih =>
    obtain ⟨vs,q,v,m,y⟩ := ih
    have i : glue (u::us) = u ++ 3 :: glue us := by cases a <;> rfl
    obtain ⟨w,n,d,o,s⟩ := shrink ⟨b,c,l,none,g⟩ h (3::(glue vs++[4,4])) k
    have f : glue (w::vs) = w ++ 3 :: glue vs := by cases q <;> rfl
    refine ⟨w::vs,.cut o q,List.forall_mem_cons.mpr ⟨d,v⟩,?_,?_⟩
    · rw [i,f]
      exact n.append ((List.Sublist.refl [3]).append m)
    rw [i,f]
    simp only [code,List.append_assoc,List.cons_append]
    exact (prepend (prepend y [3]) u).trans s

theorem small_length (s : SmallRows k us) (n : us ≠ []) :
    (glue us).length < us.length * width 9 k := by
  induction us with
  | nil => contradiction
  | cons u us ih =>
    obtain ⟨d,h⟩ := List.forall_mem_cons.mp s
    cases us with
    | nil => simpa [glue] using d
    | cons v vs =>
      have y := ih h (by simp)
      rw [show glue (u::v::vs) = u ++ 3 :: glue (v::vs) from rfl,
        List.length_append,List.length_cons,List.length_cons (a:=u),Nat.succ_mul]
      omega

theorem shorter (h : Product [p] 1 z w) (k : Nat) :
    ∃ v, v.Sublist w ∧ v.length < (p.marks.length+1) * width 9 k ∧
      Product [p] 1 z v ∧ WordOK v ∧ code k w = code k v := by
  obtain ⟨q,m,us,rfl,s⟩ := h
  obtain rfl := List.mem_singleton.mp m
  obtain ⟨vs,t,b,h',e⟩ := shorten s k
  obtain ⟨_,g,_⟩ := Domains.parts t
  have l := g.size
  refine ⟨glue vs,h',?_,⟨_,List.mem_cons_self,vs,rfl,t⟩,valid_glue t,e⟩
  rw [← l]
  exact small_length b (by intro a; simp [a] at l)

end Audit592.Coord.Short
#print axioms Audit592.Coord.Short.plain
#print axioms Audit592.Coord.Short.shorter
