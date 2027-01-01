import MixPhase
import MixDerive

/-! 相邻两段的交接。末端日记的三个剩余长度是 1,1,0。
倒数第二段不再换对，它和末段合成一个普通终段。 -/
namespace Audit592.Coord.Mix.Phase
open Particion592.Reflejo Inverse
variable {d o : Actor} {p : Cota} {z : Diario} {g h : Bool}
variable {q r n : Nat} {X Y Z T L K : Word}

def Good (X : Word) := X=[] ∨ Ready X

theorem head (a : Good (q::L)) : Ready (q::L) :=
  a.resolve_left (by simp)

theorem Good.suffix (U : Word) (a : Good (U++X)) : Good X := by
  induction U with
  | nil => exact a
  | cons x U ih =>
    apply ih
    by_cases e : U++X=[]
    · exact .inl e
    exact .inr ((head a).tail e)

theorem Good.next (a : Good (q::L)) : Good L := a.suffix [q]

theorem free (j : Rule) (v : Task) (f : Bool) :
    derive 4 (.run (j.start f) v) = derive 4 (.run (j.start h) v) := by
  rfl

theorem adjust (k : Program h (r::K) T L n) (e : p o ≤ r) (b : r≤4) :
    Program (emit p o h) (r::K) T L n := by
  by_cases a : p o=4
  · obtain rfl : r=4 := by omega
    obtain ⟨s,t,w,f⟩ := k
    refine ⟨s,t,w,?_⟩
    cases s with
    | nil => exact f
    | cons j s =>
      cases j with
      | mk i m u v =>
        cases i <;> simp only [All,compile,↓reduceIte, Bool.false_eq_true,derive_iff] at f ⊢ <;>
          rw [free (h:=h)] <;> exact f
  simpa [emit,a] using k

inductive Done (g : Bool) : Word → Word → Word → Nat → Prop where
  | last : Done g [4] [4] [] 1
  | exec {n : Nat} {X Y Z : Word} : Program g X Y Z n → Done g X Y Z (n+2)

theorem terminal {a b : Actor} (k : Hasta d o a b z) (x : Good (notes z ++ [4]))
    (y : Good [q]) : Done g (notes z ++ [4]) [q] [4] 2 := by
  have e := (head y).single rfl
  rw [e]
  have len : 2 ≤ (notes z ++ [4]).length := by
    have u : z≠[] := by cases k <;> simp
    have := List.length_pos_iff.mpr u
    simp [notes]; omega
  have a := x.resolve_left (fun w => by simp [w] at len)
  exact .exec (n:=0) ⟨[],rfl,by simp,⟨a.range,len⟩,rfl,rfl⟩

theorem passive (u : q=4 ∨ q=p d) : test (p d) true q = true := by
  rcases u with rfl|rfl <;> simp [test]

theorem pending (u : p o ≤ r) (v : h=true → r=4 ∨ r=p o) :
    test (p o) (emit p o h) r = true := by
  cases h with
  | false => simp [emit,test,u]
  | true =>
    rcases v rfl with rfl|rfl <;> simp [test]

theorem left (ne : d≠o) (k : Hasta d o d o z) (f : Fase p d o q r g h z)
    (x : Good (notes z ++ T)) (y : Good (q::L)) (w : Good (r::K))
    (child : Done h (r::K) T L n) : Done g (notes z ++ T) (q::L) (r::K) (n+1) := by
  cases child with
  | last => exact terminal k x y
  | @exec n _ _ _ prog =>
    have t := initial f.llega f.da
    have s := phase ne k f.topes f.activas (t d) (t o) T
    rw [show decide (d=d) = true by simp] at s
    have yr := (head y).head.2
    have wr := (head w).head.2
    obtain ⟨l,a,b,u,v,i⟩ := adjust prog f.pendiente wr
    let j : Rule := ⟨true,emit p o h,p d,p o⟩
    have bound : Bounded j := ⟨f.topes d,f.topes o⟩
    refine .exec (n:=n+1) ⟨j::l,by simp [a],List.forall_mem_cons.mpr ⟨bound,b⟩,?_⟩
    exact ⟨⟨T,s,v⟩,⟨q,L,rfl,yr,passive f.pasivo,i⟩,
      ⟨r,K,rfl,wr,pending f.pendiente f.exacto,u⟩⟩

theorem right (ne : d≠o) (k : Hasta d o o d z) (f : Fase p d o q r g h z)
    (x : Good (notes z ++ T)) (y : Good (q::L)) (w : Good (r::K))
    (child : Done h (r::K) T L n) : Done g (notes z ++ T) (r::K) (q::L) (n+1) := by
  cases child with
  | last =>
    have e := (head y).single rfl
    rw [e]
    exact terminal k x (.inr (by constructor <;> simp [Range]))
  | @exec n _ _ _ prog =>
    have t := initial f.llega f.da
    have s := phase ne k f.topes f.activas (t o) (t d) T
    rw [show decide (o=d) = false by simp [ne.symm]] at s
    have yr := (head y).head.2
    have wr := (head w).head.2
    obtain ⟨l,a,b,u,v,i⟩ := adjust prog f.pendiente wr
    let j : Rule := ⟨false,emit p o h,p o,p d⟩
    have bound : Bounded j := ⟨f.topes o,f.topes d⟩
    refine .exec (n:=n+1) ⟨j::l,by simp [a],List.forall_mem_cons.mpr ⟨bound,b⟩,?_⟩
    exact ⟨⟨T,s,v⟩,⟨r,K,rfl,wr,pending f.pendiente f.exacto,u⟩,
      ⟨q,L,rfl,yr,passive f.pasivo,i⟩⟩

end Audit592.Coord.Mix.Phase
#print axioms Audit592.Coord.Mix.Phase.left
#print axioms Audit592.Coord.Mix.Phase.right
