import RayBack
import RayTrace

/-!
把 CoordPotential.plane_step 的逐掩码证明推广到基准图中未必可直接到达的点。
回跳可抵达旧图中没有 Walk 的状态。这里只需要坐标不越界、该动作至少开一格。
-/
namespace Audit592.Coord.Ray
open Particion592.Reflejo.Minimo

theorem code_bound {c : Cursor} (h : c.k ≤ 145) : c.code < 292 := by
  cases e : c.met <;> simp [Cursor.code,e] <;> omega

theorem local_step {t l : List Nat} {s r : State} {i h : Nat}
    (ok : PlaneOK t l)
    (bounds : s.x.k ≤ 145 ∧ s.y.k ≤ 145 ∧ s.z.k ≤ 145)
    (adv : s.level < r.level) (e : next t s i h = some r) :
    potential l s ≤ potential l r + (r.level-s.level-1) := by
  obtain ⟨hi,-,lo,up,-,x,y,z⟩ := next_parts e
  have a := code_bound bounds.1
  have b := code_bound bounds.2.1
  have c := code_bound bounds.2.2
  have lim : 292 ≤ 2^9 := by decide
  have ck (j : Fin 3) (m k : Fin 4) : checkPlane t l j.val h m.val k.val = true := by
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
    have good := desigualdad (i:=caja 292 s.x.code s.y.code s.z.code) test
      (by rw [Nat.testBit_and,hx,hy]; rfl)
    have eq : offset m.val + 292*offset k.val + caja 292 s.x.code s.y.code s.z.code =
        caja 292 r.x.code r.y.code r.z.code := by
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
    have good := desigualdad (i:=caja 292 s.x.code s.y.code s.z.code) test
      (by rw [Nat.testBit_and,hx,hz]; rfl)
    have eq : offset m.val + 85264*offset k.val + caja 292 s.x.code s.y.code s.z.code =
        caja 292 r.x.code r.y.code r.z.code := by
      simp only [caja,x1,y1,z1,Nat.mul_add,show 292^2 = 85264 by decide]; omega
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
    have good := desigualdad (i:=caja 292 s.x.code s.y.code s.z.code) test
      (by rw [Nat.testBit_and,hy,hz]; rfl)
    have eq : 292*offset m.val + 85264*offset k.val + caja 292 s.x.code s.y.code s.z.code =
        caja 292 r.x.code r.y.code r.z.code := by
      simp only [caja,x1,y1,z1,Nat.mul_add,show 292^2 = 85264 by decide]; omega
    rw [eq] at good
    rw [sum]; exact good

end Audit592.Coord.Ray
#print axioms Audit592.Coord.Ray.local_step
