import RayTrace
import MixTrace

/-!
逆读轨迹沿反方向给出一条正读路径。每个坐标存若干个候选集，
每个集合只要包含一个可接受的余任务即可。回跳反向是空步。
-/
namespace Audit592.Coord.Ray
open Mix Mix.Code

abbrev Board := Array (List (List Nat))
def cells (b : Board) (k : Nat) := b[k]?.getD []

def row (b : Board) (t : List Nat) (L k : Nat) : Bool :=
  (if k = 0 then (cells b 0).all fun r => r.any final
   else (cells b k).all fun r => (cells b (k-1)).any fun s =>
      includes (advance r (target t k)) s) &&
  (if 2 ≤ k ∧ L.testBit k then (cells b (k-2)).all fun r =>
      (cells b k).any (includes r) else true)

def boardOK (b : Board) (t : List Nat) (L n : Nat) :=
  (cells b t.length).any (includes [n]) &&
  (List.range (t.length+1)).all (row b t L)

variable {t w y r : List Nat} {b : Board} {L n k j : Nat}

theorem boardOK.atIndex (h : boardOK b t L n) (e : k ≤ t.length) : row b t L k :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 k (List.mem_range.mpr (by omega))

theorem boardOK.lift (h : boardOK b t L n) (s : Back L k j)
    (e : k ≤ t.length) (p : r ∈ cells b j) :
    ∃ v ∈ cells b k, ∀ z, May v z → May r z := by
  induction s with
  | same => exact ⟨_,p,fun _ f => f⟩
  | @step m i u _ ih =>
    obtain ⟨v,hv,f⟩ := ih (by omega) p
    have a := (Bool.and_eq_true_iff.mp (boardOK.atIndex h e)).2
    rw [ite_eq_left ⟨by omega,u⟩,Nat.add_sub_cancel] at a
    obtain ⟨q,d,g⟩ := List.any_eq_true.mp (List.all_eq_true.mp a v hv)
    exact ⟨q,d,fun z l => f z (liftMay g l)⟩

theorem boardOK.chain (h : boardOK b t L n) (p : Ray.Trace t L k w) :
    ∃ r ∈ cells b k, ∀ z, May r z → May [n] (w.reverse ++ z) := by
  induction p with
  | done =>
    obtain ⟨r,d,g⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp h).1
    exact ⟨r,d,fun _ y => liftMay g y⟩
  | @read m i xs e d _ _ _ ih =>
    obtain ⟨u,hu,f⟩ := ih
    obtain ⟨v,hv,g⟩ := boardOK.lift h d e hu
    have a := (Bool.and_eq_true_iff.mp (boardOK.atIndex h (k:=m+1) e)).1
    rw [ite_eq_right (by omega),Nat.add_sub_cancel] at a
    obtain ⟨q,hq,c⟩ := List.any_eq_true.mp (List.all_eq_true.mp a v hv)
    refine ⟨q,hq,fun z l => ?_⟩
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact f _ (g _ (Code.add (liftMay c l)))

theorem boardOK.reads {u : Task} (h : boardOK b t L n)
    (p : Ray.Trace t L 0 w.reverse) (q : Code.Fits n u) : Reads u w := by
  obtain ⟨r,m,f⟩ := boardOK.chain h p
  have a := (Bool.and_eq_true_iff.mp (boardOK.atIndex h (Nat.zero_le _))).1
  rw [ite_eq_left rfl] at a
  obtain ⟨i,e,l⟩ := List.any_eq_true.mp (List.all_eq_true.mp a r m)
  have z := f [] ⟨i,e,.nil l⟩
  rw [List.reverse_reverse,List.append_nil] at z
  obtain ⟨x,u,g⟩ := z
  obtain rfl := List.mem_singleton.mp u
  exact Code.sound q g

end Audit592.Coord.Ray
#print axioms Audit592.Coord.Ray.boardOK.reads
