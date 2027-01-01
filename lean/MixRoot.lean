import MixGraph
import MixWindow
import CoordCutExact

/-! 指令、图、候选语言三者的接点。 -/
namespace Audit592.MixCert
open Coord Coord.Corner Coord.Mix SourceLanguage

def Route (i : Nat) := ∀ w, Threshold.WordOK w → runDFA jump (names i) w = true → Solo w 11

theorem route {s : ProfileCover.Table} {i : Nat} {r : Graph.Entry}
    (h : Graph.full win s) (e : Graph.triple s (names i) 11 r) : Route i :=
  fun _ a k => Graph.cover same (Graph.closed h) e a k

end Audit592.MixCert
#print axioms Audit592.MixCert.route
