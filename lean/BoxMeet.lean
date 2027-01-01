import BoxDFA

/-! 验证两台确定自动机逐步求交时的商。只用包含方向。
若交语言的每个词均被结果接受，则可以丢弃其余见证而保留这个结果。 -/
namespace Audit592.Box
open SourceLanguage

structure Row where
  a : Nat
  b : Nat
  c : Nat
  one : Nat
  two : Nat
  three : Nat
  deriving Inhabited

def Row.next (r : Row) (x : Nat) := if x=1 then r.one else if x=2 then r.two else r.three

structure Link where
  d : DFA
  rows : Array Row

def Link.get (v : Link) (i : Nat) := v.rows[i]?.getD default

def Link.atRow (v : Link) (i a b c : Nat) :=
  let r := v.get i
  decide (i < v.rows.size) && r.a == a && r.b == b && r.c == c

def Link.check (v : Link) (u w : DFA) (bit : Bool) :=
  v.atRow 0 u.start w.start v.d.start &&
    across (fun i =>
      let r := v.get i
      (!(u.accept r.a && w.accept r.b == bit) || v.d.accept r.c) &&
      triple (fun x => v.atRow (r.next x) (u.next r.a x) (w.next r.b x) (v.d.next r.c x)))
      v.rows.size

variable {v : Link} {u w : DFA} {bit : Bool} {s : Text}

theorem Link.valid (test : v.check u w bit) (ok : Alphabet s)
    (a : u.has s) (b : w.has s = bit) : v.d.has s = true := by
  obtain ⟨h,t⟩ := Bool.and_eq_true_iff.mp test
  suffices ∀ i x y z, v.atRow i x y z → u.run x s → w.run y s = bit → v.d.run z s = true from
    this _ _ _ _ h a b
  clear a b h
  induction s with
  | nil =>
    intro i x y z k a b
    simp only [atRow,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at k
    obtain ⟨⟨⟨m,rfl⟩,rfl⟩,rfl⟩ := k
    have l := (Bool.and_eq_true_iff.mp (across_at t m)).1
    simp only [DFA.run] at a b ⊢
    simpa [a,b] using l
  | cons x s ih =>
    intro i e f g k a b
    simp only [atRow,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at k
    obtain ⟨⟨⟨m,rfl⟩,rfl⟩,rfl⟩ := k
    obtain ⟨k,o⟩ := List.forall_mem_cons.mp ok
    have e := choose (Bool.and_eq_true_iff.mp (across_at t m)).2 k
    exact ih o _ _ _ _ e a b

structure Atom where
  col : Nat
  d : DFA

abbrev Vars := Array Atom

def atom (vs : Vars) (i : Nat) : Atom := vs[i]?.getD ⟨0,noneD⟩
def var (l : Nat) := l / 2
def sign (l : Nat) := l%2 == 1
def val (vs : Vars) (us : Parts) (i : Nat) :=
  let t := atom vs i
  t.d.has (us[t.col]?.getD [])

def FalseAt (f : Nat → Bool) (l : Nat) : Prop := f (var l) = sign l
def Miss (f : Nat → Bool) (ls : List Nat) : Prop := ∀ l ∈ ls, FalseAt f l

def narrow (vs : Vars) (j : Nat) : DFA → List Nat → List Link → Bool
  | d, [], [] => !d.accept d.start && across (fun i =>
      !(d.accept i) && triple (fun x => decide (d.next i x < d.size))) d.size &&
      decide (d.start < d.size)
  | d, l::ls, v::cs =>
      let a := atom vs (var l)
      j == a.col && v.check d a.d (sign l) && narrow vs j v.d ls cs
  | _, _, _ => false

theorem no_word {d : DFA} (s : Text) (ok : Alphabet s)
    (t : across (fun i => !(d.accept i) && triple (fun x => decide (d.next i x < d.size))) d.size) :
    ∀ i, i<d.size → d.run i s = false := by
  induction s with
  | nil =>
    intro i b
    simpa [DFA.run] using (Bool.and_eq_true_iff.mp (across_at t b)).1
  | cons x s ih =>
    intro i b
    obtain ⟨a,r⟩ := List.forall_mem_cons.mp ok
    have e := choose (Bool.and_eq_true_iff.mp (across_at t b)).2 a
    exact ih r _ (of_decide_eq_true e)

theorem narrow_sound {vs : Vars} {j : Nat} {d : DFA} {ls : List Nat} {cs : List Link}
    {us : Parts} (ok : Alphabet (us[j]?.getD [])) (a : d.has (us[j]?.getD []))
    (h : narrow vs j d ls cs) (m : Miss (val vs us) ls) : False := by
  induction ls generalizing d cs with
  | nil =>
    cases cs with
    | nil =>
      simp only [narrow,Bool.and_eq_true,decide_eq_true_eq] at h
      exact Bool.false_ne_true ((no_word _ ok h.1.2 _ h.2).symm.trans a)
    | cons => contradiction
  | cons l ls ih =>
    cases cs with
    | nil => contradiction
    | cons v cs =>
      simp only [narrow,Bool.and_eq_true,beq_iff_eq] at h
      have b := m l (by simp)
      simp only [FalseAt,val] at b
      rw [← h.1.1] at b
      exact ih (Link.valid h.1.2 ok a b) h.2 (fun x e => m x (List.mem_cons_of_mem _ e))

end Audit592.Box
#print axioms Audit592.Box.narrow_sound
