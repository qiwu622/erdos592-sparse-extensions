import SourceSimulation

/-! 用有限的循环关系证明一个语言包含于一族语言的并。只对输入词归纳。
每行以 16 位为单位，依次存左状态、三条边、右状态个数、空词见证、
各右状态。另有三个来源下标串，每项占 8 位。 -/
namespace Audit592.SourceLanguage.ProfileCover

def field (r i : Nat) := (r >>> (16*i)) &&& 65535
def left (r : Nat) := r &&& 65535
def width (r : Nat) := field r 4
def rhs (r k : Nat) := field r (6+k)
def source (r x k : Nat) :=
  (r >>> (16*(6+width r) + 8*((x-1)*width r+k))) &&& 255

def every (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => p n && every p n

theorem every_spec {p : Nat → Bool} {n k : Nat} (h : every p n) (hk : k < n) : p k = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every,Bool.and_eq_true] at h
    by_cases e : k = n
    · exact e.symm ▸ h.1
    · exact ih h.2 (by omega)

structure Table where
  count : Nat
  get : Nat → Nat

def liftOne (v : Window) (r t x k : Nat) :=
  let a := source r x k
  decide (a < width r) && v.contains (rhs r a) && (v.step (rhs r a) x == rhs t k)

def edge (v : Window) (s : Table) (r x : Nat) :=
  let j := field r x
  let t := s.get j
  decide (j < s.count) && (v.step (left r) x == left t) && every (liftOne v r t x) (width t)

def valid (v : Window) (s : Table) (i : Nat) :=
  let r := s.get i
  v.contains (left r) &&
    (!((left r).testBit 0) || (decide (field r 5 < width r) && (rhs r (field r 5)).testBit 0)) &&
    allThree (edge v s r)

def Closed (v : Window) (s : Table) := ∀ i, i < s.count → valid v s i = true

def part (v : Window) (s : Table) (start len : Nat) :=
  every (fun k => valid v s (start+k)) len

theorem piece {v : Window} {s : Table} {a n : Nat} (h : part v s a n) :
    ∀ i, a ≤ i → i < a+n → valid v s i = true := by
  intro i ha hn
  have e := every_spec (p := fun k => valid v s (a+k)) (n := n) h (k := i-a) (by omega)
  rwa [Nat.add_sub_of_le ha] at e

theorem join {v : Window} {s : Table} {a b c : Nat}
    (l : ∀ i, a ≤ i → i < b → valid v s i = true)
    (r : ∀ i, b ≤ i → i < c → valid v s i = true) :
    ∀ i, a ≤ i → i < c → valid v s i = true := by
  intro i ha hc
  exact (Nat.lt_or_ge i b).elim (l i ha) (fun h => r i h hc)

theorem close {v : Window} {s : Table}
    (h : ∀ i, 0 ≤ i → i < s.count → valid v s i = true) : Closed v s :=
  fun i => h i (Nat.zero_le i)

variable {v : Window} {s : Table} {jump : Nat → Nat → Nat}

theorem simulate (hv : Faithful v jump) (ok : Closed v s)
    {w : List Nat} (ha : Alphabet w) {i : Nat} (hi : i < s.count)
    (hit : runDFA jump (left (s.get i)) w = true) :
    ∃ k, k < width (s.get i) ∧ runDFA jump (rhs (s.get i) k) w = true := by
  induction w generalizing i with
  | nil =>
    have e := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (ok i hi)).1).2
    rw [runDFA] at hit
    simp only [hit,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at e
    exact ⟨_,e.1,e.2⟩
  | cons x w ih =>
    obtain ⟨hx,hw⟩ := List.forall_mem_cons.mp ha
    obtain ⟨u,h⟩ := Bool.and_eq_true_iff.mp (ok i hi)
    have e := allThree_spec h hx
    simp only [edge,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at e
    rw [runDFA,← hv _ (Bool.and_eq_true_iff.mp u).1 _ hx.1 hx.2,e.1.2] at hit
    obtain ⟨k,hk,y⟩ := ih hw e.1.1 hit
    have a := every_spec e.2 hk
    simp only [liftOne,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at a
    refine ⟨_,a.1.1,?_⟩
    rwa [runDFA,← hv _ a.1.2 _ hx.1 hx.2,a.2]

def starts (s : Table) (name : Nat → Nat) (limit q links : Nat) :=
  decide (0 < s.count) && (left (s.get 0) == q) &&
    every (fun k => decide (field links k < limit) && (name (field links k) == rhs (s.get 0) k))
      (width (s.get 0))

theorem covered (hv : Faithful v jump) (ok : Closed v s)
    {name : Nat → Nat} {limit q links : Nat} (h : starts s name limit q links)
    {w : List Nat} (ha : Alphabet w) (hit : runDFA jump q w = true) :
    ∃ i, i < limit ∧ runDFA jump (name i) w = true := by
  simp only [starts,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  rw [← h.1.2] at hit
  obtain ⟨k,hk,a⟩ := simulate hv ok ha h.1.1 hit
  have b := every_spec h.2 hk
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at b
  exact ⟨_,b.1,by rwa [b.2]⟩

/-- 每块独立存放多行，偏移量以字节计。越界查询也给出确定的自然数。 -/
def unpack (blocks : List Nat) (i : Nat) :=
  let b := blocks[i/32]?.getD 0
  let a := field b (i%32)
  let z := field b (i%32+1)
  (b >>> (8*a)) &&& ((1 <<< (8*(z-a)))-1)

#print axioms covered
end Audit592.SourceLanguage.ProfileCover
