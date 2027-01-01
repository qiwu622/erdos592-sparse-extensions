import CoordGapDecision
import DirectMinimal

/-! 将正读和反读的两次扫描放在同一张表中。反读状态是从右端读完
剩余后缀时的状态，故在读入一个字母时只需检验反向的一条边。
行与边均由内核复核，不假设表生成程序正确。 -/
namespace Audit592.Coord.Corner.Pass
open Threshold
variable {w : List Nat} {a b x : Nat} {g u : Bool}

theorem scan_last (w : List Nat) (x : Nat) (odd g : Bool) :
    scan a b odd g (w++[x]) = (scan a b odd g w).bind
      (fun z => step a b (if w.length%2=0 then odd else !odd) z x) := by
  induction w generalizing odd g with
  | nil => simp [scan]
  | cons y w ih =>
    have flip : (if w.length%2=0 then !odd else !!odd) =
        (if (y::w).length%2=0 then odd else !odd) := by
      rw [List.length_cons,Bool.not_not]
      split <;> split <;> first | rfl | omega
    simp only [List.cons_append,scan]
    cases step a b odd g y with
    | none => rfl
    | some t => simp only [Option.bind_some,ih,flip]

theorem read_back (s : scan b a true true (x::w).reverse = some u)
    (p : (x::w).length%2 = g.toNat) :
    ∃ t, scan b a true true w.reverse = some t ∧ step b a g t x = some u := by
  have k : (if w.reverse.length%2=0 then true else !true) = g := by
    rw [List.length_reverse]
    rw [List.length_cons] at p
    cases g <;> simp at p ⊢ <;> omega
  rw [List.reverse_cons,scan_last,k] at s
  cases e : scan b a true true w.reverse with
  | none => simp [e] at s
  | some t => exact ⟨t,rfl,by simpa [e] using s⟩

end Audit592.Coord.Corner.Pass
namespace Audit592.SourceLanguage.GapReduce
open Coord.Threshold Coord.Corner.Pass
structure Row where
  q : Nat
  odd : Bool
  f : Bool
  r : Bool
  high : Bool
  prev : Nat
  deriving DecidableEq

def start (q : Nat) (z : Bool) : Row := ⟨q,true,true,z,false,0⟩

def Row.next (i : Row) (q x : Nat) (f r : Bool) : Row :=
  ⟨q,!i.odd,f,r,i.high || (i.odd && x==3),x⟩

def both (p : Bool → Bool) := p true && p false

def Row.edge (i : Row) (v : Window) (a b : Nat) (rs : List Row) (x : Nat) :=
  if (i.prev == 0 && x != a) || v.step i.q x == 0 then true else
  match step a b i.odd i.f x with
  | none => true
  | some f => both fun r =>
    if step b a i.odd r x == some i.r then rs.contains (i.next (v.step i.q x) x f r)
    else true

def Row.valid (i : Row) (v : Window) (a b : Nat) (rs : List Row) :=
  v.contains i.q && !(i.q.testBit 0 && !i.odd && i.high && i.r && i.prev == b) &&
    allThree (i.edge v a b rs)

def verify (v : Window) (a b : Nat) (qs : List Nat) (rs : List Row) :=
  (qs.all fun q => both fun z => rs.contains (start q z)) && rs.all fun i => i.valid v a b rs

theorem every {p : Bool → Bool} (h : both p = true) (r : Bool) : p r = true := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  cases r <;> assumption

variable {v : Window} {jump : Nat → Nat → Nat} {a b q : Nat} {qs : List Nat}
    {i : Row} {rs : List Row} {w : List Nat}

theorem impossible (hv : Faithful v jump) (sink : v.sink)
    (ok : rs.all (fun i => i.valid v a b rs) = true) (hi : i ∈ rs)
    (ha : Alphabet w) (hp : w.length%2=i.odd.toNat)
    (first : i.prev=0 → w.head?=some a) (last : w.getLast?.getD i.prev=b)
    (peak : (i.high || sees i.odd w)=true)
    (l : ∃ z, scan a b i.odd i.f w = some z)
    (r : scan b a true true w.reverse = some i.r)
    (run : runDFA jump i.q w = true) : False := by
  induction w generalizing i with
  | nil =>
    have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp ok i hi)).1).2
    have o : i.odd=false := by cases e : i.odd <;> simp [e] at hp ⊢
    have t : i.r=true := (Option.some.inj (show some true=some i.r from r)).symm
    have k : i.high=true := by simpa [sees] using peak
    change i.prev=b at last
    change i.q.testBit 0=true at run
    simp [o,t,k,last,run] at h
  | cons x w ih =>
    obtain ⟨hx,hw⟩ := List.forall_mem_cons.mp ha
    obtain ⟨m,n⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok i hi)
    have j := hv i.q (Bool.and_eq_true_iff.mp m).1 x hx.1 hx.2
    rw [runDFA,← j] at run
    have nz : v.step i.q x ≠ 0 := by
      intro e
      rw [e,sink_sound hv sink hw] at run
      contradiction
    have skip : (i.prev == 0 && x != a) = false := by
      by_cases e : i.prev=0
      · have k : x=a := Option.some.inj (first e)
        simp [k]
      simp [e]
    obtain ⟨t,s,back⟩ := read_back r hp
    obtain ⟨z,u⟩ := l
    rw [scan] at u
    cases e : step a b i.odd i.f x with
    | none => simp [e] at u
    | some f =>
      have g := allThree_spec n hx
      simp only [Row.edge,skip,Bool.false_or,beq_iff_eq,nz,ite_false,e] at g
      have push : i.next (v.step i.q x) x f t ∈ rs := by
        have k := every g t
        simpa [back] using k
      refine ih push hw ?_ ?_ ?_ ?_ ⟨z,by simpa [e,Row.next] using u⟩ s run
      · rw [List.length_cons] at hp
        simp only [Row.next]
        cases h : i.odd <;> simp [h] at hp ⊢ <;> omega
      · exact fun eq => (Nat.ne_of_gt hx.1 eq).elim
      · cases w <;> exact last
      · simpa only [Row.next,sees,Bool.or_assoc] using peak

theorem excludes (hv : Faithful v jump) (sink : v.sink)
    (ok : verify v a b qs rs = true) (m : q ∈ qs)
    (hw : WordOK w) (h : hard w = true) (f : w.head?=some a) (l : w.getLast?=some b) :
    runDFA jump q w ≠ true := by
  obtain ⟨k,d⟩ := Bool.and_eq_true_iff.mp ok
  simp only [hard,f,l,Option.getD_some,Bool.and_eq_true,Option.isSome_iff_exists] at h
  obtain ⟨⟨o,left⟩,u,right⟩ := h
  have init : start q u ∈ rs := List.contains_iff_mem.mp (every (List.all_eq_true.mp k q m) u)
  exact impossible hv sink d init hw.2 hw.1 (fun _ => f) (by rw [l]; rfl) o left right

end Audit592.SourceLanguage.GapReduce
#print axioms Audit592.SourceLanguage.GapReduce.excludes
