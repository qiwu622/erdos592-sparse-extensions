import BinaryClassification
import BinaryExtrema

/-! 极小、极大均按集合包含定义。最后一个参数是任意禁集的最小长度。 -/
namespace Audit592.Codes.Binary

theorem extremes1 (lo : Nat) : Extremes t1 lo minima1 maxima1 4 8 7 :=
  extremes_of_test boundary1 triangle1 dual1

theorem extremes2 (lo : Nat) : Extremes t2 lo minima2 maxima2 2 4 4 :=
  extremes_of_test boundary2 triangle2 dual2

theorem extremes3 (lo : Nat) : Extremes t3 lo minima3 maxima3 4 6 5 :=
  extremes_of_test boundary3 triangle3 dual3

theorem extremes4 (lo : Nat) : Extremes t4 lo minima4 maxima4 1 0 0 :=
  extremes_of_test boundary4 (fun _ => triangle4) dual4

theorem optima (lo : Nat) :
    Optimum t1 lo 7 ∧ Optimum t2 lo 4 ∧ Optimum t3 lo 5 ∧ Optimum t4 lo 0 :=
  ⟨(extremes1 lo).optimal,(extremes2 lo).optimal,(extremes3 lo).optimal,(extremes4 lo).optimal⟩

end Audit592.Codes.Binary
#print axioms Audit592.Codes.Binary.extremes1
#print axioms Audit592.Codes.Binary.extremes2
#print axioms Audit592.Codes.Binary.extremes3
#print axioms Audit592.Codes.Binary.extremes4
#print axioms Audit592.Codes.Binary.optima
