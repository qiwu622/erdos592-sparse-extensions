import SourceReading

/-! 原生 Std。输入取三字母。自动机在每个自然数状态上都有定义，
size 只是证明表的检查边界，绝不从未验证的数据推断可达性。 -/
namespace Audit592.Box
open SourceLanguage
abbrev Text := List Nat
abbrev Parts := List Text

structure DFA where
  size : Nat
  start : Nat
  accept : Nat → Bool
  next : Nat → Nat → Nat

def DFA.run (d : DFA) : Nat → Text → Bool
  | q, [] => d.accept q
  | q, x::w => d.run (d.next q x) w

def DFA.has (d : DFA) (u : Text) := d.run d.start u

def noneD : DFA := ⟨1,0,fun _ => false,fun _ _ => 0⟩

def tag (b : Bool) (v : Nat) := 4*b.toNat+v
def source (c : Column) : DFA :=
  ⟨9,tag c.start 0,fun q => decide (q<8) && c.endOK (decide (4≤q)) (q%4),
    fun q x => if q<8 ∧ c.take (decide (4≤q)) (q%4) x then tag (!(decide (4≤q))) x else 8⟩

theorem read_ok (c : Column) {b : Bool} {v : Nat} {w : Text} (n : v<4) (a : Alphabet w)
    (h : c.read b v w = true) : (source c).run (tag b v) w = true := by
  induction w generalizing b v with
  | nil =>
    have l : tag b v < 8 := by cases b <;> simp [tag] <;> omega
    have e : decide (4≤tag b v)=b := by cases b <;> simp [tag] <;> omega
    have f : tag b v % 4 = v := by cases b <;> simp [tag] <;> omega
    simp only [DFA.run,source,l,decide_true,Bool.true_and,e,f]
    exact h
  | cons x w ih =>
    have l : tag b v < 8 := by cases b <;> simp [tag] <;> omega
    have e : decide (4≤tag b v)=b := by cases b <;> simp [tag] <;> omega
    have f : tag b v % 4 = v := by cases b <;> simp [tag] <;> omega
    obtain ⟨u,g⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hx,hw⟩ := List.forall_mem_cons.mp a
    change 1≤x ∧ x≤3 at hx
    have t : (source c).next (tag b v) x = tag (!b) x := by simp [source,l,e,f,u]
    rw [DFA.run,t]
    exact ih (by omega) hw g

def columns (e : Bool) (r : Option Nat) : Bool → Option Nat → Nat →
    List (Bool × Nat) → List DFA
  | b,l,g,[] => [source ⟨b,e,l,r,g⟩]
  | b,l,g,(c,h)::t => source ⟨b,c,l,none,g⟩ :: columns e r (!c) none h t

def bases (z : Nat) (p : Pattern) := columns true (some z) false (some 1) p.gap p.marks

inductive OK : List DFA → Parts → Prop where
  | nil : OK [] []
  | cons {d u ds us} : Alphabet u → d.has u → OK ds us → OK (d::ds) (u::us)

theorem factors {b e l r p us} (a : Domains b e l r p us) :
    OK (columns e r b l p.gap p.marks) us := by
  induction a with
  | last k =>
    exact .cons k.alphabet (read_ok _ (Nat.zero_lt_succ _) k.alphabet
      ((Column.exact _ k.alphabet).mpr k)) .nil
  | cut k _ ih =>
    exact .cons k.alphabet (read_ok _ (Nat.zero_lt_succ _) k.alphabet
      ((Column.exact _ k.alphabet).mpr k)) ih

def across (p : Nat → Bool) (n : Nat) := (List.range n).all p
theorem across_at {p : Nat → Bool} {n i : Nat} (e : across p n) (h : i<n) : p i = true :=
  List.all_eq_true.mp e _ (List.mem_range.mpr h)
def triple (p : Nat → Bool) := p 1 && p 2 && p 3
theorem choose {p : Nat → Bool} {x : Nat} (m : triple p) (a : 1≤x ∧ x≤3) : p x = true := by
  simp only [triple,Bool.and_eq_true] at m
  have : x=1 ∨ x=2 ∨ x=3 := by omega
  rcases this with rfl|rfl|rfl
  · exact m.1.1
  · exact m.1.2
  exact m.2

end Audit592.Box
#print axioms Audit592.Box.factors
