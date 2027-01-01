import LiftTrio
import CoordPairBlocks

/-!
将一段偶长字串按局部奇、偶位置配对。两列分别有给定的最大值，
无需在同一个对子里取到。一直留在 run 时，每列只记录其最大值。
-/
namespace Audit592.Coord.Lift
open Mix Tensor Power Corner
variable {d : Block} {t : Task} {a b x y : Nat} {s z : Pairs}

structure Below (a b : Nat) (s : Pairs) : Prop where
  bounds : Bounds s
  lo : Cap s a
  hi : LastCap s b

structure Roof (a b : Nat) (s : Pairs) : Prop extends Below a b s where
  left : ∃ y, (a,y) ∈ s
  right : ∃ x, (x,b) ∈ s

theorem Below.append (p : Below a b s) (q : Below a b z) : Below a b (s ++ z) :=
  ⟨fun i m => (List.mem_append.mp m).elim (p.bounds i) (q.bounds i),
    fun i m => (List.mem_append.mp m).elim (p.lo i) (q.lo i),
    fun i m => (List.mem_append.mp m).elim (p.hi i) (q.hi i)⟩

theorem Below.range (p : Below a b s) : Range (flat s) := by
  induction s with
  | nil => simp [Range,flat]
  | cons u s ih =>
    obtain ⟨x,y⟩ := u
    obtain ⟨⟨l,r⟩,g⟩ := List.forall_mem_cons.mp p.bounds
    exact List.forall_mem_cons.mpr ⟨⟨l.1,Nat.le_succ_of_le l.2⟩,
      List.forall_mem_cons.mpr ⟨⟨r.1,Nat.le_succ_of_le r.2⟩,ih
        ⟨g,(List.forall_mem_cons.mp p.lo).2,(List.forall_mem_cons.mp p.hi).2⟩⟩⟩

theorem Roof.ne (h : Roof a b s) : s ≠ [] := by
  obtain ⟨_,m⟩ := h.left
  rintro rfl
  contradiction

theorem Roof.nonempty (h : Roof a b s) : flat s ≠ [] := by
  intro e
  have z := flat_size s
  rw [e,List.length_nil] at z
  exact h.ne (List.length_eq_zero_iff.mp (by omega))

theorem even (s : Pairs) : (flat s).length % 2 = 0 := by rw [flat_size]; omega

theorem spin_flat (s : Pairs) (d : Block) :
    spin (flat s) d = ⟨d.stop,d.out,d.p,d.q,d.first && s.isEmpty,
      d.u || s.any (fun j => decide (d.p ≤ j.1)),
      d.v || s.any (fun j => decide (d.q ≤ j.2))⟩ := by
  induction s generalizing d with
  | nil => simp [spin,flat]
  | cons u s ih =>
    obtain ⟨x,y⟩ := u
    change spin (flat s) ((d.next x).next y) = _
    rw [spin_pair,ih]
    simp [Bool.or_assoc]

theorem Roof.spin_eq (h : Roof a b s) (d : Block) :
    spin (flat s) d = spin [a,b] d := by
  have x : s.any (fun j => decide (d.p ≤ j.1)) = decide (d.p ≤ a) := by
    rw [Bool.eq_iff_iff,List.any_eq_true,decide_eq_true_eq]
    obtain ⟨y,m⟩ := h.left
    exact ⟨fun ⟨i,v,g⟩ => Nat.le_trans (of_decide_eq_true g) (h.lo i v),
      fun e => ⟨_,m,decide_eq_true e⟩⟩
  have y : s.any (fun j => decide (d.q ≤ j.2)) = decide (d.q ≤ b) := by
    rw [Bool.eq_iff_iff,List.any_eq_true,decide_eq_true_eq]
    obtain ⟨x,m⟩ := h.right
    exact ⟨fun ⟨i,v,g⟩ => Nat.le_trans (of_decide_eq_true g) (h.hi i v),
      fun e => ⟨_,m,decide_eq_true e⟩⟩
  rw [spin_flat,x,y]
  change _ = (d.next a).next b
  rw [spin_pair]
  cases s with
  | nil => exact (h.ne rfl).elim
  | cons j s => simp

theorem Roof.gauge_eq (h : Roof a b s) (t : Task) : gauge (flat s) t = gauge [a,b] t := by
  cases t with
  | run d t => simp [gauge,h.spin_eq]
  | _ => rfl

end Audit592.Coord.Lift
#print axioms Audit592.Coord.Lift.Roof.gauge_eq
