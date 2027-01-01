import MixMenu

/-! 后缀的特征码。每一位记录一个单带任务从此处能否成功。
特征码相等蕴含在任意共同前缀下完全等价，允许前缀中有自由位。 -/
namespace Audit592.Coord.Mix.Menu
open Inverse
variable {X Y : Word} {n m : Nat} {t : Task}

def readBit : Word → Task → Bool
  | [],t => nullable t
  | x::xs,t => (derive x t).any (readBit xs)

theorem bit_iff : readBit X t = true ↔ Reads t X := by
  induction X generalizing t with
  | nil => exact (empty_iff t).symm
  | cons x X ih => simp only [readBit,List.any_eq_true,ih,derive_iff]

def encode (X : Word) : List Task → Nat
  | [] => 0
  | t::ts => (readBit X t).toNat + 2*encode X ts

theorem capacity (ts : List Task) : encode X ts < 2^ts.length := by
  induction ts with
  | nil => simp [encode]
  | cons t ts ih =>
    rw [encode,List.length_cons,Nat.two_pow_succ]
    cases readBit X t <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega

def Same (n : Nat) (X Y : Word) := ∀ t ∈ pool n, Reads t X ↔ Reads t Y

theorem unique {ts : List Task} (e : encode X ts = encode Y ts) (k : t ∈ ts) :
    Reads t X ↔ Reads t Y := by
  induction ts with
  | nil => contradiction
  | cons z zs ih =>
    rw [encode,encode] at e
    have p : readBit X z = readBit Y z ∧ encode X zs = encode Y zs := by
      generalize readBit X z = b at e ⊢
      generalize readBit Y z = c at e ⊢
      cases b <;> cases c <;> simp only [Bool.toNat_true,Bool.toNat_false] at e <;>
        first | exact ⟨rfl,by omega⟩ | omega
    rcases List.mem_cons.mp k with rfl|a
    · rw [← bit_iff,← bit_iff,p.1]
    exact ih p.2 a

theorem Same.cons (s : Same n X Y) (x : Nat) : Same n (x::X) (x::Y) := by
  intro t k
  rw [derive_iff,derive_iff]
  exact ⟨fun ⟨u,i,g⟩ => ⟨u,i,(s u (closed k i)).mp g⟩,
         fun ⟨u,i,g⟩ => ⟨u,i,(s u (closed k i)).mpr g⟩⟩

theorem Same.prefixes (s : Same n X Y) (U : Word) : Same n (U++X) (U++Y) := by
  induction U with
  | nil => exact s
  | cons x u ih => exact ih.cons x

theorem Same.trans (a : Same n X Y) {Z : Word} (b : Same n Y Z) : Same n X Z :=
  fun t k => (a t k).trans (b t k)

theorem Same.trio (s : Same n X Y) {r : List Rule} {f : Bool} (l : r.length ≤ n)
    (v : ∀ j ∈ r, Bounded j) :
    All (compile r f) X X X ↔ All (compile r f) Y Y Y := by
  obtain ⟨x,y,z⟩ := compiled v f
  exact and_congr (s _ (monotone l (main_mem x)))
    (and_congr (s _ (monotone l (side_mem y))) (s _ (monotone l (side_mem z))))

theorem Same.program (s : Same n X Y) (l : m ≤ n) (f : Bool) :
    Program f X X X m ↔ Program f Y Y Y m := by
  constructor
  · rintro ⟨r,rfl,v,a⟩
    exact ⟨r,rfl,v,(s.trio l v).mp a⟩
  rintro ⟨r,rfl,v,a⟩
  exact ⟨r,rfl,v,(s.trio l v).mpr a⟩

end Audit592.Coord.Mix.Menu
#print axioms Audit592.Coord.Mix.Menu.Same.program
