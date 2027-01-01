import CoordBudget
import KMinBits
import KMinMascaras

/-! 逆扫开启游程的势函数。固定版本的两个通用位运算引理见
verification/local_model。各带只读取自己的 push 结果。 -/
namespace Audit592.Coord
open Particion592.Reflejo.Minimo

def Cursor.code (s : Cursor) := 2*s.k+s.met.toNat
def decodeCursor (x : Nat) : Cursor := ⟨x/2,x%2 == 1⟩
def offset (m : Nat) := (m+1)/2
def opens (m : Nat) := m/2

def mask (t : List Nat) (a b i h m x : Nat) : Bool :=
  if x < 292 then
    match push t a b i h (decodeCursor x) with
    | none => false
    | some r => r.code == x + offset m && r.k == x/2 + opens m
  else false

def checkPlane (t l : List Nat) (i h m n : Nat) : Bool :=
  let p := opens m + opens n
  if p = 0 then true else
  if i = 0 then
    pasa l (planoX (mask t 0 1 0 h m) 292 9 &&& planoY (mask t 0 2 0 h n) 292 9)
      (offset m + 292*offset n) (p-1)
  else if i = 1 then
    pasa l (planoX (mask t 0 1 1 h m) 292 9 &&& planoZ (mask t 1 2 1 h n) 292 9)
      (offset m + 85264*offset n) (p-1)
  else
    pasa l (planoY (mask t 0 2 2 h m) 292 9 &&& planoZ (mask t 1 2 2 h n) 292 9)
      (292*offset m + 85264*offset n) (p-1)

def PlaneOK (t l : List Nat) :=
  ∀ (i h : Fin 3) (m n : Fin 4), checkPlane t l i.val (h.val+1) m.val n.val = true

def potential (l : List Nat) (s : State) :=
  valor l (caja 292 s.x.code s.y.code s.z.code)

theorem decode_code (s : Cursor) : decodeCursor s.code = s ∧ s.code/2 = s.k := by
  obtain ⟨k,b⟩ := s
  cases b <;> simp [decodeCursor,Cursor.code] <;> omega

theorem mode_exists {t : List Nat} {a b i h : Nat} {s r : Cursor}
    (e : push t a b i h s = some r) :
    ∃ m : Fin 4, r.code = s.code + offset m.val ∧ r.k = s.k + opens m.val := by
  simp only [push] at e
  split at e
  · split at e
    · split at e
      · cases e
        cases hm : s.met <;> cases hv : hit (target t s.k) h
        · exact ⟨0,by simp [Cursor.code,offset,opens,hm]⟩
        · exact ⟨1,by simp [Cursor.code,offset,opens,hm]⟩
        · exact ⟨0,by simp [Cursor.code,offset,opens,hm]⟩
        · exact ⟨0,by simp [Cursor.code,offset,opens,hm]⟩
      · contradiction
    · split at e
      · rename_i hp
        simp only [Bool.and_eq_true] at hp
        cases e
        have hm := hp.1.1.1
        cases hv : hit (target t (s.k+1)) h
        · exact ⟨2,by simp [Cursor.code,offset,opens,hm]; omega⟩
        · exact ⟨3,by simp [Cursor.code,offset,opens,hm]; omega⟩
      · contradiction
  · cases e
    exact ⟨0,by simp [offset,opens]⟩

theorem masked {t : List Nat} {a b i h : Nat} {s r : Cursor}
    (le : s.code < 292) (e : push t a b i h s = some r) :
    ∃ m : Fin 4, mask t a b i h m.val s.code = true ∧
      r.code = s.code + offset m.val ∧ r.k = s.k + opens m.val := by
  obtain ⟨m,d,k⟩ := mode_exists e
  exact ⟨m,by simp [mask,le,(decode_code s).1,e,(decode_code s).2,d,k],d,k⟩

theorem bounded_push {t : List Nat} {a b i h : Nat} {s r : Cursor}
    (le : s.k ≤ t.length) (e : push t a b i h s = some r) : r.k ≤ t.length := by
  simp only [push] at e
  split at e
  · split at e
    · split at e
      · cases e; exact le
      · contradiction
    · split at e
      · rename_i hp
        simp only [Bool.and_eq_true,decide_eq_true_eq] at hp
        cases e; exact hp.1.1.2
      · contradiction
  · cases e; exact le

theorem Walk.bounds {t : List Nat} {s : State} (w : Walk t s n) :
    s.x.k ≤ t.length ∧ s.y.k ≤ t.length ∧ s.z.k ≤ t.length := by
  induction w with
  | start => exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  | step _ e ih =>
    obtain ⟨-,-,-,-,-,x,y,z⟩ := next_parts e
    exact ⟨bounded_push ih.1 x,bounded_push ih.2.1 y,bounded_push ih.2.2 z⟩

end Audit592.Coord
