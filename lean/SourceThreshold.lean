import SourceLengthData

/-! 固定目录任意一级的全覆盖判据。最短可读长度恰是最短独占长度。 -/
namespace Audit592.SourceLanguage.Residual.Lift

abbrev keys := heads11.map (1,·) ++ heads12.map (2,·)

theorem keys_iff {z p} : (z,p) ∈ keys ↔ Roster z p := by
  simp [keys,Roster,eq_comm]
  exact or_congr and_comm and_comm

theorem samples_all : samples.map (fun s => (s.z,s.p)) = keys := by rfl

def sampleOK (v : Window) (s : Sample) :=
  let w := s.word
  let q := w.reverse.foldl v.step 3170
  let r := v.step (v.step q 1) 1
  w.length == threshold s.z s.p && w.length % 2 == 1 &&
    w.head? == some 1 && w.getLast? == some s.z && sources false w == seed s.p &&
    path v 3170 w && (w.foldl v.step 3170).testBit 0 &&
    path v 3174 w && (w.foldl v.step 3174).testBit 0 &&
    path v 3170 w.reverse && q.testBit 0 &&
    path v q [1,1] && path v r [1,1] && v.step (v.step r 1) 1 == r && r.testBit 0

variable {v : Window} {jump : Nat → Nat → Nat} {ns : Array Node}

theorem path_alphabet {q w} (h : path v q w) : Alphabet w := by
  induction w generalizing q with
  | nil => simp [Alphabet]
  | cons x w ih =>
    simp only [path,Bool.and_eq_true,decide_eq_true_eq] at h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | m
    · exact h.1.2
    · exact ih h.2 y m

theorem pad_alphabet (n) {w} (a : Alphabet w) : Alphabet (pad n ++ w) := by
  induction n with
  | zero => simpa [pad,Alphabet] using a
  | succ n ih => simpa [pad,Alphabet] using ih

theorem pad_sources (n w) : sources false (pad n ++ w) = sources false w := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem extend (hv : Faithful v jump) (upper : verify v ns 3170) (ok : check v)
    {s : Sample} (m : Roster s.z s.p) (a : sampleOK v s) {L : Nat}
    (o : L % 2 = 1) (d : threshold s.z s.p ≤ L) :
    ∃ w, w.length = L ∧ Exclusive jump s.z s.p w := by
  simp only [sampleOK,Bool.and_eq_true,beq_iff_eq,and_assoc] at a
  obtain ⟨size,odd,left,right,src,p,f,p',f',b,k,l,l',e',r⟩ := a
  have alphabet := path_alphabet p
  by_cases eq : s.word.length = L
  · refine ⟨s.word,eq,exclusive hv upper m ⟨alphabet,?_,?_⟩ left right odd src⟩
    · rwa [finish hv p]
    · rwa [finish hv b]
  · let n := (L - s.word.length - 2)/2
    have length : (pad n ++ s.word).length = L := by
      rw [List.length_append,pad_length]
      dsimp [n]; omega
    refine ⟨_,length,exclusive hv upper m ⟨pad_alphabet n alphabet,?_,?_⟩ ?_ ?_
      (by rw [length,o]) (by rw [pad_sources,src])⟩
    · simp only [check,Bool.and_eq_true,beq_iff_eq,and_assoc] at ok
      obtain ⟨a,c,d,g,_⟩ := ok
      rwa [loop hv a c d g,finish hv p']
    · have h := loop hv l rfl l' e' n []
      rw [List.append_nil] at h
      rw [List.reverse_append,pad_reverse,read hv b,h]
      exact r
    · cases n <;> rfl
    · simp [right]

theorem exclusive_at (hv : Faithful v jump) (upper : verify v ns 3170) (ok : check v)
    (all : samples.all (sampleOK v)) {z p} (m : Roster z p) {L}
    (o : L % 2 = 1) (d : threshold z p ≤ L) :
    ∃ w, w.length = L ∧ Exclusive jump z p w := by
  have h := keys_iff.mpr m
  rw [← samples_all] at h
  obtain ⟨s,hs,e⟩ := List.mem_map.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact extend hv upper ok m (List.all_eq_true.mp all s hs) o d

structure VerifiedLengths (v : Window) (jump : Nat → Nat → Nat) (ns : Array Node) : Prop where
  exactStep : Faithful v jump
  shape : verify v ns 3170
  loops : check v
  low : lowerOK v
  high : samples.all (sampleOK v)

def TotalAt (jump : Nat → Nat → Nat) (L : Nat) (select : Nat → Pattern → Prop) :=
  ∀ w, w.length = L → Live jump w → CoveredBy select w

def Required (L z : Nat) (p : Pattern) := L % 2 = 1 ∧ threshold z p ≤ L

namespace VerifiedLengths

variable (cert : VerifiedLengths v jump ns)
include cert

theorem exact_length {z p} (m : Roster z p) (L) :
    ((∃ w, w.length = L ∧ Live jump w ∧ Reads z p w) ↔ Required L z p) ∧
    ((∃ w, w.length = L ∧ Exclusive jump z p w) ↔ Required L z p) := by
  have k : (∃ w, w.length = L ∧ Live jump w ∧ Reads z p w) → Required L z p := by
    rintro ⟨w,rfl,h,a⟩
    exact ⟨live_odd cert.exactStep cert.shape h,
      reading_lower cert.exactStep cert.shape cert.low h a⟩
  have x : Required L z p → ∃ w, w.length = L ∧ Exclusive jump z p w :=
    fun r => exclusive_at cert.exactStep cert.shape cert.loops cert.high m r.1 r.2
  have y : (∃ w, w.length = L ∧ Exclusive jump z p w) →
      ∃ w, w.length = L ∧ Live jump w ∧ Reads z p w := by
    rintro ⟨w,e,h,a,_⟩
    exact ⟨w,e,h,a⟩
  exact ⟨⟨k,y ∘ x⟩,⟨k ∘ y,x⟩⟩

theorem level (L : Nat) (select : Nat → Pattern → Prop) :
    TotalAt jump L select ↔ ∀ z p, Roster z p → Required L z p → select z p := by
  constructor
  · intro f z p m d
    obtain ⟨w,e,h,_,u⟩ := ((cert.exact_length m L).2).mpr d
    obtain ⟨r,q,k,s,a⟩ := f w e h
    obtain ⟨rfl,rfl⟩ := u _ _ k a
    exact s
  · intro f w e h
    obtain ⟨z,p,m,_,a⟩ := covered cert.exactStep cert.shape (select := Roster) (fun _ _ b => b) h
    exact ⟨z,p,m,f z p m ((cert.exact_length m L).1.mp ⟨w,e,h,a⟩),a⟩

omit cert in
theorem thresholds : keys.map (fun s => threshold s.1 s.2) =
    [7,11,13,9,11,15,15,19,17,13,15,19,11,15,13,19,25,13,15,17] := by decide +kernel

omit cert in
theorem largest : (∀ z p, Roster z p → threshold z p ≤ 25) ∧
    ∃ z p, Roster z p ∧ threshold z p = 25 := by
  have a : (keys.map (fun s => threshold s.1 s.2)).all (· ≤ 25) = true := by
    rw [thresholds]; decide
  have b : 25 ∈ keys.map (fun s => threshold s.1 s.2) := by rw [thresholds]; decide
  obtain ⟨⟨z,p⟩,m,e⟩ := List.mem_map.mp b
  refine ⟨fun r q k => ?_,z,p,keys_iff.mp m,e⟩
  exact of_decide_eq_true (List.all_eq_true.mp a _ (List.mem_map.mpr ⟨_,keys_iff.mpr k,rfl⟩))

theorem sharp (L : Nat) :
    (∀ select, TotalAt jump L select → ∀ z p, Roster z p → select z p) ↔
      L % 2 = 1 ∧ 25 ≤ L := by
  constructor
  · intro h
    obtain ⟨z,p,m,e⟩ := largest.2
    have f := h (Required L) ((cert.level L _).mpr (fun _ _ _ d => d)) _ _ m
    exact ⟨f.1,e ▸ f.2⟩
  · exact fun h s a z p m => (cert.level L s).mp a z p m ⟨h.1,Nat.le_trans (largest.1 _ _ m) h.2⟩

end VerifiedLengths

#print axioms VerifiedLengths.sharp
end Audit592.SourceLanguage.Residual.Lift
