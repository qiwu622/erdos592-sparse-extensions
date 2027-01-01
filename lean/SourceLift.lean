import SourceResidualCheck

/-! 来源串的显式右逆。正反两个方向分别核对原窗口，每次可多添一对 1。 -/
namespace Audit592.SourceLanguage.Residual.Lift

def block : Bool → List Nat
  | false => [2,1,3,2]
  | true => [1,3,1,2]

def pad : Nat → List Nat
  | 0 => [1,1]
  | n+1 => [1,1] ++ pad n

def encode (n z : Nat) (bs : List Bool) := pad n ++ (bs.flatMap block ++ [z])

theorem pad_length (n) : (pad n).length = 2*n+2 := by
  induction n <;> simp_all [pad] <;> omega

theorem pad_reverse (n) : (pad n).reverse = pad n := by
  have a (k) : pad k ++ [1,1] = [1,1] ++ pad k := by
    induction k <;> simp_all [pad]
  induction n with
  | zero => rfl
  | succ n ih => rw [pad,List.reverse_append,ih]; exact a n

theorem size (n z bs) : (encode n z bs).length = 2*n+3+4*bs.length := by
  have h : (bs.flatMap block).length = 4*bs.length := by
    induction bs with
    | nil => rfl
    | cons b bs ih => cases b <;> simp [block,ih] <;> omega
  simp only [encode,List.length_append,pad_length,h,List.length_cons,List.length_nil]
  omega

theorem decode {z : Nat} (hz : z = 1 ∨ z = 2) (n bs) :
    sources false (encode n z bs) = bs := by
  have h : sources false (bs.flatMap block ++ [z]) = bs := by
    induction bs with
    | nil => rcases hz with rfl|rfl <;> rfl
    | cons b bs ih =>
      cases b <;> simp [block,sources,ih]
  induction n with
  | zero => exact h
  | succ n ih => exact ih

theorem endpoints (n z bs) :
    (encode n z bs).head? = some 1 ∧ (encode n z bs).getLast? = some z := by
  constructor
  · cases n <;> rfl
  · simp [encode]

theorem alphabet {z : Nat} (hz : z = 1 ∨ z = 2) (n bs) : Alphabet (encode n z bs) := by
  intro x hx
  have one (k) : x ∈ pad k → x = 1 := by
    induction k <;> simp_all [pad] <;> grind
  simp only [encode,List.mem_append,List.mem_flatMap,List.mem_singleton] at hx
  rcases hx with h|(⟨b,_,h⟩|h)
  · rw [one _ h]; decide
  · cases b <;> simp [block] at h <;> omega
  · omega

variable {v : Window} {jump : Nat → Nat → Nat}

def path (v : Window) : Nat → List Nat → Bool
  | _, [] => true
  | q, x::xs => v.contains q && decide (1 ≤ x ∧ x ≤ 3) && path v (v.step q x) xs

theorem read (hv : Faithful v jump) {q w} (h : path v q w) (t) :
    runDFA jump q (w ++ t) = runDFA jump (w.foldl v.step q) t := by
  induction w generalizing q with
  | nil => rfl
  | cons x w ih =>
    simp only [path,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [List.cons_append,runDFA,← hv _ h.1.1 _ h.1.2.1 h.1.2.2,List.foldl_cons]
    exact ih h.2

structure State where
  q : Nat
  x : Bool
  y : Bool
  ps : List Pattern
  deriving DecidableEq

def move (v : Window) (f : Bool → List Nat) (s : State) (b : Bool) : State :=
  ⟨(f b).foldl v.step s.q, s.x || !b, s.y || b, s.ps.flatMap (derive b)⟩

def nextOK (v : Window) (f : Bool → List Nat) (g : List State) (s : State) (b : Bool) :=
  path v s.q (f b) && g.contains (move v f s b)

def close (v : Window) (f : Bool → List Nat) (g : List State) :=
  g.all fun s => nextOK v f g s false && nextOK v f g s true

def Spec (acceptExtra : Bool) (s : State) (bs : List Bool) :=
  (s.x = true ∨ false ∈ bs) ∧ (s.y = true ∨ true ∈ bs) ∧ (acceptExtra = true ∨ ¬ Matches s.ps bs)

theorem simulateBlocks (hv : Faithful v jump) {g f} (ok : close v f g)
    {acceptExtra : Bool} {tail : List Nat} (endOK : ∀ s ∈ g, runDFA jump s.q tail = true ↔ Spec acceptExtra s [])
    {s} (hs : s ∈ g) (bs : List Bool) :
    runDFA jump s.q (bs.flatMap f ++ tail) = true ↔ Spec acceptExtra s bs := by
  induction bs generalizing s with
  | nil => exact endOK s hs
  | cons b bs ih =>
    have a := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok s hs)
    have h : nextOK v f g s b := by cases b; exact a.1; exact a.2
    obtain ⟨p,m⟩ := Bool.and_eq_true_iff.mp h
    rw [List.flatMap_cons,List.append_assoc,read hv p]
    change runDFA jump (move v f s b).q _ = true ↔ _
    rw [ih (List.contains_iff_mem.mp m)]
    cases b <;> simp [Spec,move,matches_cons]

def rev (b) := (block b).reverse

def fw : List State :=
  [⟨3174,false,false,extra12⟩,
   ⟨2978,true,false,extra12.flatMap (derive false)⟩,
   ⟨3256,false,true,extra12.flatMap (derive true)⟩,
   ⟨2978,true,false,((extra12.flatMap (derive false)).flatMap (derive false))⟩,
   ⟨352,true,true,((extra12.flatMap (derive false)).flatMap (derive true))⟩,
   ⟨310,true,true,((extra12.flatMap (derive true)).flatMap (derive false))⟩,
   ⟨278,true,true,(((extra12.flatMap (derive false)).flatMap (derive true)).flatMap (derive false))⟩,
   ⟨62,true,true,[]⟩,
   ⟨274,true,true,((((extra12.flatMap (derive false)).flatMap (derive true)).flatMap (derive false)).flatMap (derive true))⟩]

def bw : List State :=
  [⟨3172,false,false,[]⟩,⟨206,false,false,[]⟩,⟨220,true,false,[]⟩,⟨3232,false,true,[]⟩,
   ⟨214,false,true,[]⟩,⟨229,true,true,[]⟩,⟨230,true,true,[]⟩]

def backOK (v : Window) (s : State) :=
  let r := v.step (v.step s.q 1) 1
  path v s.q [1,1] && path v r [1,1] && (v.step (v.step r 1) 1 == r) &&
    (r.testBit 0 == (s.x && s.y && !nullable s.ps))

def frontOK (v : Window) (z : Nat) (s : State) :=
  path v s.q [z] && ((v.step s.q z).testBit 0 == (s.x && s.y && (z == 1 || !nullable s.ps)))

def startOK (v : Window) (z : Nat) :=
  path v 3170 [z] && bw.contains ⟨v.step 3170 z,false,false,[]⟩

def check (v : Window) :=
  path v 3170 [1,1] && (v.step (v.step 3170 1) 1 == 3174) &&
  path v 3174 [1,1] && (v.step (v.step 3174 1) 1 == 3174) &&
  close v block fw && close v rev bw && bw.all (backOK v) &&
  fw.all (frontOK v 1) && fw.all (frontOK v 2) && startOK v 1 && startOK v 2


theorem loop (hv : Faithful v jump) {q r : Nat} (p : path v q [1,1])
    (e : v.step (v.step q 1) 1 = r) (p' : path v r [1,1]) (e' : v.step (v.step r 1) 1 = r)
    (n) (t : List Nat) : runDFA jump q (pad n ++ t) = runDFA jump r t := by
  induction n generalizing q with
  | zero => rw [pad, read hv p,show List.foldl v.step q [1,1] = r from e]
  | succ n ih =>
    rw [pad,List.append_assoc,read hv p,show List.foldl v.step q [1,1] = r from e]
    exact ih p' e'

theorem forward (hv : Faithful v jump) (ok : check v) {z} (hz : z = 1 ∨ z = 2) (n bs) :
    runDFA jump 3170 (encode n z bs) = true ↔
      false ∈ bs ∧ true ∈ bs ∧ (z = 1 ∨ ¬Matches extra12 bs) := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,and_assoc] at ok
  obtain ⟨p,e,p',e',c,_,_,a,b,_⟩ := ok
  have t : fw.all (frontOK v z) := by rcases hz with rfl|rfl <;> assumption
  have h (s) (hs : s ∈ fw) : runDFA jump s.q [z] = true ↔ Spec (z == 1) s [] := by
    have f := List.all_eq_true.mp t _ hs
    obtain ⟨u,r⟩ := Bool.and_eq_true_iff.mp f
    have val := read hv u []
    change runDFA jump s.q [z] = (v.step s.q z).testBit 0 at val
    rw [val,eq_of_beq r]
    simp [Spec,← nullable_spec,and_assoc]
  rw [encode,loop hv p e p' e']
  have m : (⟨3174,false,false,extra12⟩ : State) ∈ fw := List.mem_cons_self
  simpa [Spec] using simulateBlocks hv c h m bs

theorem flat_reverse (bs : List Bool) :
    (bs.flatMap block).reverse = bs.reverse.flatMap rev := by
  induction bs <;> simp_all [rev]

theorem backward (hv : Faithful v jump) (ok : check v) {z} (hz : z = 1 ∨ z = 2) (n bs) :
    runDFA jump 3170 (encode n z bs).reverse = true ↔ false ∈ bs ∧ true ∈ bs := by
  simp only [check,Bool.and_eq_true,and_assoc] at ok
  obtain ⟨_,_,_,_,_,c,a,_,_,s₁,s₂⟩ := ok
  have st : startOK v z := by rcases hz with rfl|rfl <;> assumption
  obtain ⟨start,k⟩ := Bool.and_eq_true_iff.mp st
  have h (s) (hs : s ∈ bw) : runDFA jump s.q (pad n) = true ↔ Spec false s [] := by
    have f := List.all_eq_true.mp a _ hs
    simp only [backOK,Bool.and_eq_true,beq_iff_eq,and_assoc] at f
    obtain ⟨p,p',e',r⟩ := f
    have val := loop hv p rfl p' e' n []
    rw [List.append_nil] at val
    change runDFA jump s.q (pad n) = (v.step (v.step s.q 1) 1).testBit 0 at val
    rw [val,r]
    simp [Spec,← nullable_spec,and_assoc]
  rw [encode,List.reverse_append,List.reverse_append,List.append_assoc,flat_reverse,pad_reverse]
  change runDFA jump 3170 ([z] ++ _) = true ↔ _
  rw [read hv start]
  simpa [Spec,Matches] using simulateBlocks hv c h (List.contains_iff_mem.mp k) bs.reverse

def Live (jump : Nat → Nat → Nat) (w : List Nat) :=
  Alphabet w ∧ runDFA jump 3170 w = true ∧ runDFA jump 3170 w.reverse = true

def Allowed (z : Nat) (bs : List Bool) :=
  false ∈ bs ∧ true ∈ bs ∧ (z = 1 ∨ ¬Matches extra12 bs)

theorem exact_lift (hv : Faithful v jump) (ok : check v) {z} (hz : z = 1 ∨ z = 2) (n bs) :
    Live jump (encode n z bs) ↔ Allowed z bs := by
  rw [Live,forward hv ok hz,backward hv ok hz]
  exact ⟨fun h => h.2.1, fun h => ⟨alphabet hz n bs,h,h.1,h.2.1⟩⟩

theorem necessity (sh : Shape w) (left : w.head? = some 1) (right : w.getLast? = some z) :
    Allowed z (sources false w) := by
  rcases sh with h|⟨h,k⟩|h
  · exact ⟨h.x,h.y,.inl (Option.some.inj (right.symm.trans h.right))⟩
  · exact ⟨h.x,h.y,.inr k⟩
  · have a := h.left
    simp [left] at a

theorem projection (hv : Faithful v jump) (ok : check v) {ns} (upper : verify v ns 3170)
    {z} (hz : z = 1 ∨ z = 2) (bs) :
    (∃ w, Live jump w ∧ w.head? = some 1 ∧ w.getLast? = some z ∧ sources false w = bs) ↔
      Allowed z bs := by
  constructor
  · rintro ⟨w,h,l,r,rfl⟩
    exact necessity (verified hv upper h.1 h.2.1) l r
  · exact fun h => ⟨encode 0 z bs, (exact_lift hv ok hz _ _).mpr h, (endpoints _ _ _).1,
      (endpoints _ _ _).2,decode hz _ _⟩

#print axioms projection
#print axioms exact_lift
end Audit592.SourceLanguage.Residual.Lift
