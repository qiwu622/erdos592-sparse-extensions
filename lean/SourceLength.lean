import SourceEssential

/-! 每个标记间隔的精确长度下界，以及取等时的全部候选。 -/
namespace Audit592.SourceLanguage.Residual.Lift

def width (b e : Bool) : Nat := if b = e then 2 else 1

def minimum (b e : Bool) : List Bool → Nat
  | [] => width b e
  | c :: cs => width b c + 1 + minimum (!c) e cs

def tiny (b e : Bool) : List (List Nat) :=
  if b = e then [[1,1],[1,2],[2,1],[2,2]] else [[1],[2]]

def tight (b e : Bool) : List Bool → List (List Nat)
  | [] => tiny b e
  | c :: cs => (tiny b c).flatMap fun u => (tight (!c) e cs).map fun v => u ++ 3 :: v

theorem factor_bound (h : Factor b e l r g u) :
    width b e ≤ u.length ∧ (u.length = width b e → u ∈ tiny b e) := by
  obtain ⟨⟨ne,f,k,_⟩,a,p,_⟩ := h
  cases u with
  | nil => contradiction
  | cons x xs =>
    have hx := a x (by simp)
    simp at f
    cases xs with
    | nil =>
      cases b <;> cases e <;> simp [after] at p <;> simp [width,tiny] <;> omega
    | cons y ys =>
      have hy := a y (by simp)
      cases ys with
      | nil =>
        simp at k
        cases b <;> cases e <;> simp [width,tiny] <;> omega
      | cons => simp [width]; split <;> omega

theorem domain_bound (h : Domains b e l r p us) :
    let w := (us.intersperse [3]).flatten
    minimum b e (seed p) ≤ w.length ∧
      (w.length = minimum b e (seed p) → w ∈ tight b e (seed p)) := by
  induction h with
  | last h => simpa [seed,minimum,tight] using factor_bound h
  | @cut b c l g u e r k t us a h ih =>
    have join : ((u::us).intersperse [3]).flatten = u ++ 3::(us.intersperse [3]).flatten := by
      cases h <;> rfl
    simp only [join,seed,List.map_cons,minimum,tight,List.length_append,List.length_cons] at ih ⊢
    obtain ⟨x,y⟩ := factor_bound a
    obtain ⟨i,j⟩ := ih
    refine ⟨by omega,fun eq => List.mem_flatMap.mpr ⟨u,y (by omega),?_⟩⟩
    exact List.mem_map.mpr ⟨_,j (by omega),rfl⟩

def exception (z : Nat) (t : List Bool) :=
  z == 2 && (t == [true,false,true] || t == [false,true,false,true] || t == [true,false,false,true])

def threshold (z : Nat) (p : Pattern) : Nat :=
  minimum false true (seed p) + if exception z (seed p) then 2 else 0

def reject (v : Window) (z : Nat) (w : List Nat) :=
  w.head? != some 1 || w.getLast? != some z ||
    (path v 3170 w && !(w.foldl v.step 3170).testBit 0)

def escapes (v : Window) (t : List Bool) := (tight false true t).all (reject v 2)

def lowerOK (v : Window) := escapes v [true,false,true] && escapes v [false,true,false,true] &&
  escapes v [true,false,false,true]

variable {v : Window} {jump : Nat → Nat → Nat} {ns : Array Node}

theorem finish (hv : Faithful v jump) {q w} (h : path v q w) :
    runDFA jump q w = (w.foldl v.step q).testBit 0 := by
  have r := read hv h []
  rw [List.append_nil] at r
  exact r

theorem live_odd (hv : Faithful v jump) (upper : verify v ns 3170) {w} (h : Live jump w) :
    w.length % 2 = 1 := by
  rcases live_shape hv upper h with a|⟨a,_⟩|a <;> exact a.odd

theorem product_lower (hv : Faithful v jump) (upper : verify v ns 3170) (ok : lowerOK v)
    {w z p} (h : Live jump w) (a : Product [p] 1 z w) : threshold z p ≤ w.length := by
  have odd := live_odd hv upper h
  obtain ⟨hl,hr,_⟩ := a.trace
  obtain ⟨q,hq,us,e,d⟩ := a
  obtain rfl := List.mem_singleton.mp hq
  have k := domain_bound d
  rw [e] at k
  obtain ⟨min,mem⟩ := k
  unfold threshold
  split
  · rename_i ex
    simp only [exception,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,or_assoc] at ex
    simp only [lowerOK,Bool.and_eq_true,and_assoc] at ok
    obtain ⟨rfl,cs⟩ := ex
    have r : escapes v (seed q) ∧ minimum false true (seed q) % 2 = 1 := by
      rcases cs with h|h|h
      · rw [h]; exact ⟨ok.1,rfl⟩
      · rw [h]; exact ⟨ok.2.1,rfl⟩
      · rw [h]; exact ⟨ok.2.2,rfl⟩
    have ne : w.length ≠ minimum false true (seed q) := by
      intro eq
      have b := List.all_eq_true.mp r.1 w (mem eq)
      simp only [reject,hl,hr,bne_self_eq_false,Bool.false_or,Bool.and_eq_true] at b
      have f := h.2.1
      rw [finish hv b.1] at f
      simpa [f] using b.2
    have := r.2
    omega
  · omega

theorem reading_lower (hv : Faithful v jump) (upper : verify v ns 3170) (ok : lowerOK v)
    {w z p} (h : Live jump w) (a : Reads z p w) : threshold z p ≤ w.length := by
  rcases a with a|a
  · exact product_lower hv upper ok h a
  · simpa using product_lower hv upper ok (reflect_live h) a

structure Sample where
  z : Nat
  p : Pattern
  word : List Nat

end Audit592.SourceLanguage.Residual.Lift
