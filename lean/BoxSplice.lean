import BoxFront
import CoordOuterTools

/-! 三次独立读带，同一套换对指令。反向时同时颠倒列序和各列内容。
分隔符严格只在相邻两列间消耗一个。 -/
namespace Audit592.Box
open SourceLanguage Coord Coord.Mix Coord.Mix.Code
open Coord.Threshold Coord.Corner
variable {us vs : Parts} {ds es : List DFA}

theorem OK.append (h : OK ds us) (g : OK es vs) : OK (ds++es) (us++vs) := by
  induction h with
  | nil => exact g
  | cons a k _ ih => exact .cons a k ih

theorem OK.rev (h : OK ds us) : OK ds.reverse us.reverse := by
  induction h with
  | nil => exact .nil
  | cons a k _ ih =>
    rw [List.reverse_cons,List.reverse_cons]
    exact ih.append (.cons a k .nil)

def orient (b : Bool) (w : Text) := if b then w.reverse else w
def send (b : Bool) (us : Parts) := ((us.map (orient b)).intersperse [3]).flatten

theorem snoc (u : Text) {us : Parts} (ne : us≠[]) :
    send true (us++[u]) = send true us ++ 3 :: u.reverse := by
  induction us with
  | nil => contradiction
  | cons a as ih =>
    cases as with
    | nil => simp [send,orient,List.intersperse]
    | cons b bs =>
      specialize ih (by simp)
      simp only [send,List.cons_append,List.map_cons,List.intersperse_cons_cons,
        List.flatten_cons,List.append_assoc,List.nil_append] at ih ⊢
      rw [ih]

theorem reversed (us : Parts) :
    send true us.reverse = (us.intersperse [3]).flatten.reverse := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    rw [List.reverse_cons]
    cases us with
    | nil => simp [send,orient,List.intersperse]
    | cons a as =>
      rw [snoc u (by simp),ih]
      simp only [List.intersperse_cons_cons,List.flatten_cons,List.reverse_append,
        List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]

def journey (b : Bool) : Front → List DFA → List Chart → Bool
  | A, [], [] => A.all Code.finish
  | A, d::ds, c::cs =>
    (if b then mirror c d A else direct c d A) &&
    journey b (if ds.isEmpty then c.out else move c.out 3) ds cs
  | _, _, _ => false

variable {b : Bool} {cs : List Chart} {A : Front}

theorem journey_sound (g : OK ds us) (h : journey b A ds cs) :
    Safe A (send b us ++ [4,4]) := by
  induction g generalizing cs A with
  | nil =>
    cases cs with
    | nil => exact fun _ e => stop (List.all_eq_true.mp h _ e)
    | cons => contradiction
  | @cons d u ds us a e g ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      obtain ⟨p,k⟩ := Bool.and_eq_true_iff.mp h
      have tail := ih k
      have aux (z : Text) (r : Safe c.out z) : Safe A (orient b u ++ z) := by
        cases b
        · exact direct_sound p a e r
        exact mirror_sound p a e r
      cases g with
      | nil => simpa [send,List.intersperse] using aux [4,4] tail
      | @cons d' u' ds' us' _ _ _ =>
        have t := aux (3::(send b (u'::us')++[4,4])) (prepend tail)
        simpa only [send,List.map_cons,List.intersperse_cons_cons,List.flatten_cons,
          List.append_assoc,List.cons_append,List.nil_append] using t

structure Band where
  key : Nat
  charts : List Chart

def checkBand (b : Bool) (ds : List DFA) (t : Task) (y : Band) :=
  Code.Fits y.key t &&
  journey b [twice [y.key]] (if b then ds.reverse else ds) y.charts

theorem checkBand_sound {t : Task} {y : Band} (g : OK ds us) (v : checkBand b ds t y) :
    Reads t (pad (orient b (us.intersperse [3]).flatten)) := by
  obtain ⟨e,k⟩ := Bool.and_eq_true_iff.mp v
  apply Code.start e (l:=twice [y.key])
  · exact List.all_eq_true.mpr (fun _ i => List.contains_iff_mem.mpr i)
  cases b
  · simpa [send,show orient false = id from rfl] using journey_sound g k (twice [y.key]) (by simp)
  have r := journey_sound g.rev k
  rw [reversed] at r
  exact r (twice [y.key]) (by simp)

structure Plan where
  rev : Bool
  steps : List Rule
  x : Band
  y : Band
  z : Band

def Plan.check (r : Plan) (ds : List DFA) (D : Nat) :=
  let t := compile r.steps false
  decide (r.steps.length ≤ D+1) && checkBand r.rev ds t.x r.x &&
    checkBand r.rev ds t.y r.y && checkBand r.rev ds t.z r.z

theorem Plan.solo {r : Plan} {D : Nat} (v : r.check ds D) (g : OK ds us)
    (hw : WordOK (us.intersperse [3]).flatten) :
    Solo (us.intersperse [3]).flatten D := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at v
  have a : WordOK (orient r.rev (us.intersperse [3]).flatten) := by
    unfold orient
    split
    · simpa [WordOK] using hw
    exact hw
  have z := Mix.play (D:=D) a v.1.1.1
    ⟨checkBand_sound g v.1.1.2,checkBand_sound g v.1.2,checkBand_sound g v.2⟩
  unfold orient at z
  split at z
  · simpa using Outer.revSolo z
  exact z

end Audit592.Box
#print axioms Audit592.Box.Plan.solo
