import BoxPlane

/-! 逐列等价类的完整正向图。状态 q 对应的行只存一个候选集。
边上传播后由前缀标记相等推出包含；不运行启发式图搜索。 -/
namespace Audit592.Box.Build
open Coord Coord.Mix Coord.Tensor
open Make (encode)
noncomputable section
variable {k : Nat} {t : Task} {A : Front} {a : Word}
  {d : DFA} {ds : List DFA} {us : Parts}

theorem all_rows {f : Nat → Bool} {n : Nat} (h : ∀ i, i < n → f i) : across f n :=
  List.all_eq_true.mpr (fun i m => h i (List.mem_range.mp m))

theorem all_letters {f : Nat → Bool} (h : ∀ x, 1 ≤ x ∧ x ≤ 3 → f x) : triple f :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h 1 (by decide),h 2 (by decide)⟩,h 3 (by decide)⟩

namespace Plane
variable (p : Plane k d)
def table (t : Task) (a : Word) (j : Nat) : Chart :=
  ⟨Array.ofFn fun i : Fin (cap k) => line t (a ++ p.rep i.val), line t (a ++ p.rep j)⟩

theorem row {i : Nat} (h : i < cap k) (j : Nat) :
    (p.table t a j).get i = line t (a ++ p.rep i) := by
  simp [table,Chart.get,h]

theorem edge (c : Tidy t) (m : t ∈ pool k) (h : Zone A t a) (j : Nat) :
    direct (p.table t a j) (p.part j) A := by
  simp only [direct,part,machine,Bool.and_eq_true]
  refine ⟨⟨decide_eq_true p.start,?_⟩,all_rows ?_⟩
  · rw [p.row p.start]
    have eq := stamp_mul (k:=k) (x:=a) rfl p.begin_mark.symm
    rw [List.append_nil] at eq
    exact (h.change m eq).enough
  intro i hi
  rw [p.row hi]
  refine Bool.and_eq_true_iff.mpr ⟨?_,all_letters ?_⟩
  · by_cases g : i=j
    · subst i
      simp only [beq_self_eq_true,Bool.not_true,Bool.false_or]
      exact (zone _ _).enough
    simp [g]
  intro x ex
  have u := p.step_lt i ex
  simp only [Bool.and_eq_true,p.row u]
  have e := stamp_mul (k:=k) (x:=a) rfl (p.step_mark i ex).symm
  rw [← List.append_assoc] at e
  exact ⟨decide_eq_true u,(((zone _ _).next c x).change m e).enough⟩

end Plane

inductive Track (k : Nat) : List DFA → Parts → Prop where
  | nil : Track k [] []
  | cons {d : DFA} {ds : List DFA} {us : Parts} (p : Plane k d) (j : Nat) :
      Track k ds us → Track k (p.part j :: ds) (p.rep j :: us)

theorem Track.snoc (l : Track k ds us) (p : Plane k d) (j : Nat) :
    Track k (ds++[p.part j]) (us++[p.rep j]) := by
  induction l with
  | nil => exact .cons p j .nil
  | cons q i _ ih => exact .cons q i ih

theorem Track.journey (l : Track k ds us) (c : Tidy t) (m : t ∈ pool k)
    (h : Zone A t a) (r : Reads t (a ++ glue us ++ [4,4])) :
    ∃ cs, Box.journey false A ds cs := by
  induction l generalizing A a with
  | nil =>
    rw [show glue [] = [] from rfl,List.append_nil] at r
    exact ⟨[],h.done c r⟩
  | @cons d ds us p j v ih =>
    have z := zone t (a ++ p.rep j)
    suffices g : ∃ cs, Box.journey false
        (if ds.isEmpty then line t (a ++ p.rep j) else move (line t (a ++ p.rep j)) 3) ds cs by
      obtain ⟨cs,q⟩ := g
      exact ⟨p.table t a j :: cs,Bool.and_eq_true_iff.mpr ⟨p.edge c m h j,q⟩⟩
    cases v with
    | nil =>
      apply ih z
      simpa [glue,List.intersperse] using r
    | cons q i w =>
      apply ih (z.next c 3)
      simpa only [glue,List.intersperse_cons_cons,List.flatten_cons,List.append_assoc,
        List.cons_append,List.nil_append] using r

theorem Track.band (l : Track k ds us) (c : Tidy t) (m : t ∈ pool k)
    (r : Reads t (pad (glue us))) : ∃ y, checkBand false ds t y := by
  obtain ⟨cs,g⟩ := l.journey c m (initial c) r
  exact ⟨⟨encode t,cs⟩,Bool.and_eq_true_iff.mpr ⟨c.fits,g⟩⟩

end
end Audit592.Box.Build
#print axioms Audit592.Box.Build.Plane.edge
#print axioms Audit592.Box.Build.Track.band
