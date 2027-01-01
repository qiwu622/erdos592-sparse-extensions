import CoordOuterCover
import CoordGapBasis

/-! 从四个入口可达的非零状态按下一个位置的奇偶性分组。
每次偶位读到 3 都进入 0。只需检查 27 行，无词长上限。 -/
namespace Audit592.SourceLanguage.OuterReduce
open Combined Coord.Threshold Coord.Corner.Pass Coord.Corner.Outer
variable {w : List Nat} {v : Window} {jump : Nat → Nat → Nat} {q : Nat} {odd : Bool}

def removed : List Nat := [68,92,136,168]
def live : Bool → List Nat
  | true => [68,92,136,168,74,76,96,98,140,142,106,108,150,152]
  | false => [70,72,94,138,79,100,102,104,144,146,148,111,155]

def safe (v : Window) (o : Bool) := (live o).all fun i =>
  v.contains i && allThree fun x => v.step i x == 0 ||
    ((o || x != 3) && (live (!o)).contains (v.step i x))

def Stable (v : Window) := safe v true ∧ safe v false

theorem step_ok (hv : Faithful v jump) (sink : v.sink) (stable : Stable v)
    (a : Alphabet w) (m : q ∈ live odd) (k : runDFA jump q w = true) :
    sees (!odd) w = false := by
  induction w generalizing odd q with
  | nil => rfl
  | cons x w ih =>
    have f : safe v odd = true := by cases odd; exact stable.2; exact stable.1
    obtain ⟨hx,hw⟩ := List.forall_mem_cons.mp a
    obtain ⟨i,n⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp f q m)
    rw [runDFA,← hv _ i x hx.1 hx.2] at k
    rcases Bool.or_eq_true_iff.mp (allThree_spec n hx) with zero|ok
    · rw [eq_of_beq zero,sink_sound hv sink hw] at k; contradiction
    obtain ⟨u,h⟩ := Bool.and_eq_true_iff.mp ok
    have e := ih hw (List.contains_iff_mem.mp h) k
    rw [sees,e,Bool.or_false]
    cases odd
    · simpa using u
    · rfl

theorem odd_only (hw : WordOK w) : EvenTwo w ↔ sees false w = false := by
  constructor
  · intro h
    apply Bool.eq_false_iff.mpr
    intro k
    obtain ⟨a,b,n,e⟩ := (sees_iff false w).mp k
    exact Nat.not_succ_le_self 2 (h a 3 b e n)
  intro h a x b e n
  have u := (hw.2 x (by rw [e]; simp)).2
  have f : x≠3 := by
    rintro rfl
    have y := (sees_iff false w).mpr ⟨a,b,n,e⟩
    rw [h] at y; contradiction
  omega

theorem from_start (hv : Faithful v jump) (sink : v.sink) (stable : Stable v)
    (hw : WordOK w) (m : q ∈ removed) (k : runDFA jump q w=true) : EvenTwo w := by
  have mm : removed ⊆ live true := by decide
  exact (odd_only hw).mpr (step_ok hv sink stable hw.2 (mm m) k)

theorem eliminated (hv : Faithful v jump) (sink : v.sink) (stable : Stable v)
    (hw : WordOK w) (m : q ∈ removed) (h : Hit jump q w) : EvenTwo w := by
  rcases h with k|k
  · exact from_start hv sink stable hw m k
  have hr : WordOK w.reverse := by simpa [WordOK] using hw
  simpa using (from_start hv sink stable hr m k).rev hr

theorem realize (hv : Faithful v jump) (sink : v.sink) (stable : Stable v)
    (hw : WordOK w) (m : q ∈ removed) (h : Hit jump q w) : Together w 8 :=
  common hw (eliminated hv sink stable hw m h)

end Audit592.SourceLanguage.OuterReduce
#print axioms Audit592.SourceLanguage.OuterReduce.realize
