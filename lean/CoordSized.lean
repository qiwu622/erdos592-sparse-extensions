import CoordPlanes

/-! 任意词长的逆扫位平面证书。边长 N 和掩码深度 d 由检查者选定，
只要 2|t|+2 ≤ N ≤ 2^d 即可。无须预先固定任何长词或预算。 -/
namespace Audit592.Coord.Sized
open Particion592.Reflejo.Minimo

def mask (N : Nat) (t : List Nat) (a b i h m x : Nat) : Bool :=
  if x < N then
    match push t a b i h (decodeCursor x) with
    | none => false
    | some r => r.code == x + offset m && r.k == x/2 + opens m
  else false

def checkPlane (N d : Nat) (t l : List Nat) (i h m n : Nat) : Bool :=
  let p := opens m + opens n
  if p = 0 then true else
  if i = 0 then
    pasa l (planoX (mask N t 0 1 0 h m) N d &&& planoY (mask N t 0 2 0 h n) N d)
      (offset m + N*offset n) (p-1)
  else if i = 1 then
    pasa l (planoX (mask N t 0 1 1 h m) N d &&& planoZ (mask N t 1 2 1 h n) N d)
      (offset m + N^2*offset n) (p-1)
  else
    pasa l (planoY (mask N t 0 2 2 h m) N d &&& planoZ (mask N t 1 2 2 h n) N d)
      (N*offset m + N^2*offset n) (p-1)

def PlaneOK (N d : Nat) (t l : List Nat) :=
  ∀ (i h : Fin 3) (m n : Fin 4), checkPlane N d t l i.val (h.val+1) m.val n.val = true

def potential (N : Nat) (l : List Nat) (s : State) :=
  valor l (caja N s.x.code s.y.code s.z.code)

theorem masked {N : Nat} {t : List Nat} {a b i h : Nat} {s r : Cursor}
    (le : s.code < N) (e : push t a b i h s = some r) :
    ∃ m : Fin 4, mask N t a b i h m.val s.code = true ∧
      r.code = s.code + offset m.val ∧ r.k = s.k + opens m.val := by
  obtain ⟨m,d,k⟩ := mode_exists e
  exact ⟨m,by simp [mask,le,(decode_code s).1,e,(decode_code s).2,d,k],d,k⟩

private theorem code_bound {N : Nat} {t : List Nat} (len : 2*t.length+2 ≤ N) {c : Cursor} (h : c.k ≤ t.length) : c.code < N := by
  cases e : c.met <;> simp [Cursor.code,e] <;> omega

theorem plane_step {N d : Nat} {t l : List Nat} {s r : State} {i h n : Nat}
    (len : 2*t.length+2 ≤ N) (lim : N ≤ 2^d) (ok : PlaneOK N d t l)
    (w : Walk t s n) (e : next t s i h = some r) :
    potential N l s ≤ potential N l r + (r.level-s.level-1) := by
  obtain ⟨hi,-,lo,up,-,x,y,z⟩ := next_parts e
  have bounds := w.bounds
  have a := code_bound len bounds.1
  have b := code_bound len bounds.2.1
  have c := code_bound len bounds.2.2
  have adv := next_level w.recent e
  have ck (j : Fin 3) (m k : Fin 4) : checkPlane N d t l j.val h m.val k.val = true := by
    simpa only [Nat.sub_add_cancel lo] using ok j ⟨h-1,by omega⟩ m k
  unfold State.level at adv
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · obtain ⟨m,hm,x1,x2⟩ := masked a x
    obtain ⟨k,hk,y1,y2⟩ := masked b y
    have z1 := push_idle (by decide) (by decide) z
    have sum : r.level-s.level = opens m.val + opens k.val := by
      simp only [State.level,z1,x2,y2]; omega
    have pos : opens m.val + opens k.val ≠ 0 := by rw [z1] at adv; omega
    have hx := enX lim a b c hm
    have hy := enY lim a b c hk
    have test := ck ⟨0,by decide⟩ m k
    simp only [checkPlane,pos,↓reduceIte] at test
    have good := desigualdad (i:=caja N s.x.code s.y.code s.z.code) test
      (by rw [Nat.testBit_and,hx,hy]; rfl)
    have eq : offset m.val + N*offset k.val + caja N s.x.code s.y.code s.z.code =
        caja N r.x.code r.y.code r.z.code := by
      simp only [caja,x1,y1,z1,Nat.mul_add]; omega
    rw [eq] at good
    rw [sum]; exact good
  · obtain ⟨m,hm,x1,x2⟩ := masked a x
    obtain ⟨k,hk,z1,z2⟩ := masked c z
    have y1 := push_idle (by decide) (by decide) y
    have sum : r.level-s.level = opens m.val + opens k.val := by
      simp only [State.level,y1,x2,z2]; omega
    have pos : opens m.val + opens k.val ≠ 0 := by rw [y1] at adv; omega
    have hx := enX lim a b c hm
    have hz := enZ lim a b c hk
    have test := ck ⟨1,by decide⟩ m k
    simp only [checkPlane,pos,show (1:Nat) ≠ 0 by decide,↓reduceIte] at test
    have good := desigualdad (i:=caja N s.x.code s.y.code s.z.code) test
      (by rw [Nat.testBit_and,hx,hz]; rfl)
    have eq : offset m.val + N^2*offset k.val + caja N s.x.code s.y.code s.z.code =
        caja N r.x.code r.y.code r.z.code := by
      simp only [caja,x1,y1,z1,Nat.mul_add]; omega
    rw [eq] at good
    rw [sum]; exact good
  · obtain ⟨m,hm,y1,y2⟩ := masked b y
    obtain ⟨k,hk,z1,z2⟩ := masked c z
    have x1 := push_idle (by decide) (by decide) x
    have sum : r.level-s.level = opens m.val + opens k.val := by
      simp only [State.level,x1,y2,z2]; omega
    have pos : opens m.val + opens k.val ≠ 0 := by rw [x1] at adv; omega
    have hy := enY lim a b c hm
    have hz := enZ lim a b c hk
    have test := ck ⟨2,by decide⟩ m k
    simp only [checkPlane,pos,show (2:Nat) ≠ 0 by decide,show (2:Nat) ≠ 1 by decide,
      ↓reduceIte] at test
    have good := desigualdad (i:=caja N s.x.code s.y.code s.z.code) test
      (by rw [Nat.testBit_and,hy,hz]; rfl)
    have eq : N*offset m.val + N^2*offset k.val + caja N s.x.code s.y.code s.z.code =
        caja N r.x.code r.y.code r.z.code := by
      simp only [caja,x1,y1,z1,Nat.mul_add]; omega
    rw [eq] at good
    rw [sum]; exact good

theorem plane_walk {N d : Nat} {t l : List Nat} {s : State} {n : Nat}
    (len : 2*t.length+2 ≤ N) (lim : N ≤ 2^d) (ok : PlaneOK N d t l) (w : Walk t s n) :
    potential N l start ≤ potential N l s + (s.level-n) := by
  induction w with
  | start => exact Nat.le_add_right _ _
  | step w e ih =>
    have step := plane_step len lim ok w e
    rw [next_gap w e]; omega

theorem lower {w l : List Nat} {N d b : Nat}
    (len : 2*(pad w).length+2 ≤ N) (lim : N ≤ 2^d) (ok : PlaneOK N d (pad w) l)
    (init : b+3 ≤ potential N l start)
    (last : potential N l ⟨⟨(pad w).length,true⟩,⟨(pad w).length,true⟩,⟨(pad w).length,true⟩,0⟩ = 0)
    {s : List Move} (v : valid w s = true) : b ≤ cost w s := by
  obtain ⟨p,h⟩ := valid_walk v
  have bound := plane_walk len lim ok p
  have z : potential N l (snapshot (pad w) s) = 0 := by
    simp only [State.complete,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨x,y⟩,k⟩,j⟩,r⟩,a⟩ := h
    simpa only [potential,Cursor.code,x,y,k,j,r,a] using last
  rw [z,State.complete_level h] at bound
  unfold cost
  omega

#print axioms lower
end Audit592.Coord.Sized
