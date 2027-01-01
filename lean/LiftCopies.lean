import LiftStart

/-! 固定一条已编译的带。在左右语境不变时，非严格秩界即足够增删整块。 -/
namespace Audit592.Coord.Lift
open Mix Tensor Power
variable {t : Task} {n k : Nat} {w x y : Word}

theorem stable (e : w.length % 2 = 0) (b : Range w) (l : gauge w t ≤ n) (r : Word) :
    Reads t (Power.pow w n ++ (r++[4,4])) ↔
      Reads t (Power.pow w (n+1) ++ (r++[4,4])) := by
  induction n generalizing t with
  | zero =>
    simp only [Power.pow,List.append_nil,List.nil_append]
    have z := Nat.eq_zero_of_le_zero l
    constructor
    · intro a
      obtain rfl := bottom z a
      obtain ⟨c,_⟩ := (show Range _ ∧ _ from a)
      exact ⟨fun i m => (List.mem_append.mp m).elim (b i) (c i),Nat.zero_le _⟩
    intro a
    rw [← List.append_assoc] at a
    obtain rfl := bottom z a
    rw [List.append_assoc] at a
    obtain ⟨c,_⟩ := (show Range _ ∧ _ from a)
    exact ⟨fun i m => c i (List.mem_append_right _ m),Nat.zero_le _⟩
  | succ n ih =>
    constructor
    · intro a
      obtain ⟨u,m,g⟩ := (Power.next _ _ _ _).mp a
      apply (Power.next _ _ _ _).mpr
      rcases fall e m with rfl|h
      · exact ⟨_,m,a⟩
      exact ⟨_,m,(ih (t:=u) (by omega)).mp g⟩
    intro a
    obtain ⟨u,m,g⟩ := (Power.next _ _ _ _).mp a
    rcases fall e m with rfl|h
    · exact g
    exact (Power.next _ _ _ _).mpr ⟨_,m,(ih (t:=u) (by omega)).mpr g⟩

def Extends (k : Nat) (x y : Word) :=
  ∀ t, Ready k t → Reads t (pad x) → Reads t (pad y)

def Same (k : Nat) (x y : Word) := Extends k x y ∧ Extends k y x

theorem restore (s r x : Word) : pad (s ++ x ++ r) = ([4,4] ++ s) ++ (x ++ (r++[4,4])) := by
  simp only [pad,List.append_assoc]

theorem copies (e : w.length % 2 = 0) (b : Range w) (l : k ≤ n) (s r : Word) :
    Same k (s ++ Power.pow w n ++ r) (s ++ Power.pow w (n+1) ++ r) := by
  have h : ∀ t, Ready k t → (Reads t (pad (s ++ Power.pow w n ++ r)) ↔
      Reads t (pad (s ++ Power.pow w (n+1) ++ r))) := by
    intro t g
    rw [restore,restore,Power.append,Power.append]
    exact exists_congr fun u => and_congr_right fun m =>
      stable e b (Nat.le_trans (upper e u) (Nat.le_trans (g.after s m) l)) r
  exact ⟨fun _ a => (h _ a).mp,fun _ a => (h _ a).mpr⟩

theorem refl (k : Nat) (x : Word) : Same k x x :=
  ⟨fun _ _ h => h,fun _ _ h => h⟩

theorem Same.trans {z : Word} (h : Same k x y) (g : Same k y z) : Same k x z :=
  ⟨fun _ a b => g.1 _ a (h.1 _ a b),fun _ a b => h.2 _ a (g.2 _ a b)⟩

theorem truncate (e : w.length % 2 = 0) (b : Range w) (n k : Nat) (s r : Word) :
    Same k (s ++ Power.pow w (min n k) ++ r) (s ++ Power.pow w n ++ r) := by
  induction n with
  | zero => rw [Nat.zero_min]; exact refl _ _
  | succ n ih =>
    by_cases h : k ≤ n
    · rw [Nat.min_eq_right (Nat.le_succ_of_le h)]
      rw [Nat.min_eq_right h] at ih
      exact ih.trans (copies e b h s r)
    rw [Nat.min_eq_left (by omega : n+1 ≤ k)]; exact refl _ _

end Audit592.Coord.Lift
#print axioms Audit592.Coord.Lift.truncate
