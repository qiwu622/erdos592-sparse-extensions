import MixLengths
import CoordTrio

/-! 三条独立的目标词。在每个换对数上，物理动作与同一程序三带分别接受等价。 -/
namespace Audit592.Coord.Tensor
open Corner Threshold Mix Mix.Inverse

variable {x y z : Word} {s : Play} {n : Nat}

theorem balance (h : TrioFits x y z s) :
    width x y z = s.length + 2 + turns s := by
  obtain ⟨g,a,b,c⟩ := h
  have l := Nat.le_trans (Nat.le_of_eq (fits_len a).symm) (tape_short 0 1 s)
  have big : 2 ≤ s.length := by simp [pad] at l; omega
  obtain ⟨p,q,t,rfl⟩ : ∃ p q t, s=p::q::t := by
    cases s with
    | nil => contradiction
    | cons p s => cases s with
      | nil => contradiction
      | cons q t => exact ⟨_,_,_,rfl⟩
  have e := Corner.count _ _ _ g
  rw [total,fits_len a,fits_len b,fits_len c] at e
  exact e

theorem starting (g : legal 3 s) (r : View 0 1 false (pad x) s)
    (q : View 1 2 false (pad z) s) : ∃ i j t, s=(0,i)::(1,j)::t := by
  cases s with
  | nil => obtain ⟨_,_,_,_,_,e,_⟩ := r; contradiction
  | cons m s =>
    obtain ⟨a,h⟩ := m
    have n : a≠1 := fun e => head_ne r (by decide : 1≠0) h s (by rw [e])
    have k : a≠2 := fun e => head_ne q (by decide : 2≠1) h s (by rw [e])
    have l : a < 3 := by simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at g; exact g.1.1.1.1
    obtain rfl : a=0 := by omega
    have p := freeOfHidden q (by decide) (by decide)
    cases s with
    | nil => obtain ⟨_,_,_,_,_,e,_⟩ := p; contradiction
    | cons m t =>
      obtain ⟨b,j⟩ := m
      have d : b≠2 := fun e => head_ne p (by decide : 2≠1) j t (by rw [e])
      simp only [legal,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at g
      obtain rfl : b=1 := by omega
      exact ⟨h,j,t,rfl⟩

def At (x y z : Word) (n : Nat) : Prop :=
  ∃ s, TrioFits x y z s ∧ turns s = n

theorem parse_iff (a : WordOK x) (b : WordOK y) (c : WordOK z) :
    At x y z n ↔ Program false (pad x) (pad y) (pad z) n := by
  constructor
  · rintro ⟨t,⟨g,p,q,r⟩,rfl⟩
    have l := readView (by simp [pad] : pad x ≠ []) p
    have m := readView (by simp [pad] : pad y ≠ []) q
    have k := readView (by simp [pad] : pad z ≠ []) r
    obtain ⟨i,j,t,rfl⟩ := starting g l k
    exact (Inverse.parse (by constructor <;> decide) g l m k (prepared a)
      (prepared b) (prepared c)).close (prepared a) (prepared b) (prepared c)
  rintro ⟨u,rfl,_,reads⟩
  obtain ⟨t,g,_,p,q,r,h⟩ :=
    Spectrum.compile_eq (a:=0) (b:=1) (c:=2) (by constructor <;> decide) reads
  have f : TrioFits x y z t := ⟨g,p.done,q.done,r.done⟩
  exact ⟨t,f,Nat.add_left_cancel ((balance f).symm.trans h)⟩

theorem joint_iff (D : Nat) :
    JointPlay x y z D ↔ ∃ n ≤ D+1, At x y z n := by
  constructor
  · rintro ⟨s,f,h⟩
    have := balance f
    exact ⟨_,by omega,s,f,rfl⟩
  rintro ⟨n,l,s,f,rfl⟩
  have := balance f
  exact ⟨s,f,by omega⟩

theorem equal_iff {d : Nat} (h : WordOK x) : JointPlay x x x d ↔ Solo x d := by
  constructor
  · rintro ⟨s,f,k⟩
    exact ⟨s,f.valid_of h.1 h.2,by unfold width at k; unfold cost; omega⟩
  rintro ⟨s,f,k⟩
  exact ⟨s,.of_valid f,by unfold cost at k; unfold width; omega⟩

end Audit592.Coord.Tensor
#print axioms Audit592.Coord.Tensor.parse_iff
#print axioms Audit592.Coord.Tensor.joint_iff
