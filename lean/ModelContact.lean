import Cronologia
import CodeContact

/-!
从固定研究稿的宽松区间模型构造三条扫描轨道。
模型只承诺存在某个交叠段，同分时各自随意选点可能互相矛盾。
改为每段取所有支持点中的最右者，同分的支持可反向，故细化后的比较仍成立。
-/
namespace Audit592.Codes.Intervals
open Particion592.Cronologia
open Edge Actor

def number : Edge → Nat | AB => 0 | AC => 1 | BC => 2

def letter : Actor → Nat | A => 0 | B => 1 | C => 2

theorem small (e : Edge) : number e < 3 := by cases e <;> decide

theorem letter_inj {a b : Actor} (h : letter a = letter b) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

theorem actor_at (e : Edge) (i : Nat) : Particion592.Cronologia.actor (number e) i = letter (e.actor i) := by
  have par : i%2 = 0 ∨ i%2 = 1 := by omega
  cases e <;> rcases par with h|h <;>
    simp [Particion592.Cronologia.actor,number,Edge.actor,h,Edge.left,Edge.right,letter]

theorem other_at (e : Edge) (i : Nat) : otro (number e) i = number (e.other i) := by
  cases e <;> by_cases h : i%2 = 0 <;> simp [otro,number,Edge.other,h]

theorem options {p : Patron} {e : Edge} {i j : Nat} {support : Bool}
    (h : j ∈ opciones p support (number e) i) :
    j < p.bandas.length ∧ (e.other i).actor j = e.actor i ∧
    (support = true → p.banda i ≤ p.banda j) := by
  simp only [opciones,List.mem_filter,List.mem_range,Bool.and_eq_true,beq_iff_eq,
    other_at,actor_at] at h
  refine ⟨h.1,letter_inj h.2.1,?_⟩
  intro on
  simpa [on] using h.2.2

variable {p : Patron} (s : Modelo p)

def endAt (e : Edge) := s.t (number e)

theorem increasing (e : Edge) (i j : Nat) (lt : i < j) : endAt s e i < endAt s e j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have step : endAt s e j < endAt s e (j+1) := s.crece _ _
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl | ij
    · exact step
    · exact Nat.lt_trans (ih ij) step

def Inside (e : Edge) (i x : Nat) :=
  x ≤ endAt s e i ∧ ∀ j, j < i → endAt s e j < x

theorem inside {e : Edge} {i x : Nat} (right : x ≤ endAt s e i)
    (left : if i == 0 then True else endAt s e (i-1) < x) : Inside s e i x := by
  refine ⟨right,fun j hj => ?_⟩
  have nz : i ≠ 0 := by omega
  simp [nz] at left
  rcases Nat.eq_or_lt_of_le (show j ≤ i-1 by omega) with rfl | lt
  · exact left
  · exact Nat.lt_trans (increasing s e _ _ lt) left

theorem intersect {e : Edge} {i y : Nat}
    (h : if i == 0 then True else endAt s e (i-1) < y) :
    Inside s e i (min (endAt s e i) y) := by
  apply inside s (Nat.min_le_left _ _)
  split
  · trivial
  · rename_i nz
    simp only [nz] at h
    have ni : i ≠ 0 := by intro z; simp [z] at nz
    exact Nat.lt_min.mpr ⟨increasing s _ _ _ (by omega), h⟩

theorem endpoint (e : Edge) (i : Nat) (hi : i < p.bandas.length) :
    ∃ j < p.bandas.length, (e.other i).actor j = e.actor i ∧
      Inside s (e.other i) j (endAt s e i) := by
  obtain ⟨j,m,u⟩ := s.requisito false _ i (small e) hi
  obtain ⟨hj,same,_⟩ := options m
  simp only [condicion,other_at,Bool.false_eq_true,↓reduceIte] at u
  exact ⟨j,hj,same,inside s (Nat.le_of_not_gt u.2.1) u.1⟩

/-- 只在精细带保留优先级。M 统一封顶，用反向差编码自然数优先级。 -/
def score (M : Nat) (e : Edge) (i : Nat) : Score :=
  ⟨p.banda i, if p.banda i = p.fina then M - s.h (number e) i else 0⟩

theorem below {e f : Edge} {i j : Nat} (M : Nat) (le : p.banda i ≤ p.banda j)
    (order : p.banda i = p.fina → p.banda j = p.fina → s.h (number e) i ≤ s.h (number f) j) :
    (score s M e i).Below (score s M f j) := by
  rcases Nat.eq_or_lt_of_le le with eq | lt
  · refine .inr ⟨eq,?_⟩
    by_cases fine : p.banda j = p.fina
    · have h := order (eq.trans fine) fine
      simp only [score,eq,fine,↓reduceIte]
      omega
    · simp [score,eq,fine]
  · exact .inl lt

variable (M : Nat)

def Supported (e : Edge) (i x : Nat) :=
  Inside s e i x ∧ ∃ j < p.bandas.length, (e.other i).actor j = e.actor i ∧
    Inside s (e.other i) j x ∧ (score s M e i).Below (score s M (e.other i) j)

theorem supported (e : Edge) (i : Nat) (hi : i < p.bandas.length) :
    ∃ x, Supported s M e i x := by
  obtain ⟨j,m,u⟩ := s.requisito true _ i (small e) hi
  obtain ⟨hj,same,le⟩ := options m
  simp only [condicion,other_at,Bool.true_and,Bool.and_eq_true,beq_iff_eq,↓reduceIte] at u
  refine ⟨min (endAt s e i) (endAt s (e.other i) j),
    intersect s (e := e) (i := i) ?_,j,hj,same,?_,below s M (le rfl) ?_⟩
  · simpa only [beq_iff_eq,endAt] using u.2.1
  · rw [Nat.min_comm]
    apply intersect
    simpa only [beq_iff_eq,endAt] using u.1
  · intro a b
    exact Nat.le_of_not_gt (by simpa only [a,b,↓reduceIte,and_self] using u.2.2)

private theorem maximal (P : Nat → Prop) (n : Nat) (ne : ∃ x, P x) (b : ∀ x, P x → x ≤ n) :
    ∃ x, P x ∧ ∀ y, P y → y ≤ x := by
  induction n with
  | zero =>
    obtain ⟨x,h⟩ := ne
    exact ⟨x,h,fun y hy => Nat.le_trans (b y hy) (Nat.zero_le _)⟩
  | succ n ih =>
    by_cases h : P (n+1)
    · exact ⟨n+1,h,b⟩
    · apply ih
      intro x hx
      have ne : x ≠ n+1 := fun e => h (e ▸ hx)
      have := b x hx
      omega

theorem chooseRight (e : Edge) (i : Nat) :
    ∃ x, i < p.bandas.length → Supported s M e i x ∧ ∀ y, Supported s M e i y → y ≤ x := by
  by_cases h : i < p.bandas.length
  · obtain ⟨x,good⟩ := maximal _ (endAt s e i) (supported s M e i h) (fun _ u => u.1.1)
    exact ⟨x,fun _ => good⟩
  · exact ⟨0,fun a => (h a).elim⟩

noncomputable def rightmost (e : Edge) (i : Nat) := Classical.choose (chooseRight s M e i)

noncomputable def events : Events :=
  ⟨endAt s,fun e i => (rightmost s M e i,score s M e i)⟩

theorem peak (e : Edge) (i : Nat) (hi : i < p.bandas.length) :
    ∃ j < p.bandas.length, (e.other i).actor j = e.actor i ∧
      Inside s (e.other i) j (rightmost s M e i) ∧
      FineLE ((events s M).point e i) ((events s M).point (e.other i) j) := by
  obtain ⟨here,j,hj,same,there,b⟩ := (Classical.choose_spec (chooseRight s M e i) hi).1
  refine ⟨j,hj,same,there,b,?_⟩
  intro tie
  change score s M e i = score s M (e.other i) j at tie
  apply (Classical.choose_spec (chooseRight s M (e.other i) j) hj).2
  refine ⟨there,i,hi,?_⟩
  rw [Edge.back same]
  exact ⟨same.symm,here,tie ▸ Score.refl _⟩

structure Match (p : Patron) (t : Template) : Prop where
  positive : 0 < t.size
  length : p.bandas.length = 2*t.size+1
  bands : ∀ i b, t.level i = some b → p.banda i = b

theorem tracks {t : Template} (matchup : Match p t) : Tracks t (events s M) := by
  have iff (i : Nat) : i < p.bandas.length ↔ i ≤ 2*t.size := by rw [matchup.length]; omega
  refine ⟨matchup.positive,fun e i j h _ => increasing s e i j h,?_,?_,?_,?_⟩
  · intro e i hi
    exact (Classical.choose_spec (chooseRight s M e i) ((iff i).mpr hi)).1.1
  · intro e i hi
    obtain ⟨j,hj,u⟩ := endpoint s e i ((iff i).mpr hi)
    exact ⟨j,(iff j).mp hj,u⟩
  · intro e i hi
    obtain ⟨j,hj,u⟩ := peak s M e i ((iff i).mpr hi)
    exact ⟨j,(iff j).mp hj,u⟩
  · intro _ i b h
    exact matchup.bands i b h

end Audit592.Codes.Intervals
#print axioms Audit592.Codes.Intervals.peak
#print axioms Audit592.Codes.Intervals.tracks
