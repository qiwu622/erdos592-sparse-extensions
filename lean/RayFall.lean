import RayStep

/-! 三个轴上的回跳分别不降势，故其任意有限合成也不降势。 -/
namespace Audit592.Coord.Ray
open Particion592.Reflejo.Minimo

variable {L : Nat} {l : List Nat} {x y z a b c : Cursor}

def Good (s : State) := s.x.k ≤ 145 ∧ s.y.k ≤ 145 ∧ s.z.k ≤ 145

theorem Fall.le (h : Fall L a b) : b.k ≤ a.k := h.1.le

theorem Fall.iterate (h : Fall L a b) (n : a.k ≤ 145) (v : Cursor → Nat)
    (step : ∀ k m, k+2 ≤ 145 → L.testBit (k+2) → v ⟨k+2,m⟩ ≤ v ⟨k,m⟩) :
    v a ≤ v b := by
  obtain ⟨i,m⟩ := a
  obtain ⟨j,f⟩ := b
  obtain ⟨r,rfl⟩ := h
  change Back L i j at r
  change i ≤ 145 at n
  induction r with
  | same => exact Nat.le_refl _
  | step a _ ih => exact Nat.le_trans (step _ _ n a) (ih (by omega))

theorem mark {k : Nat} (b : L.testBit (k+2)) (m : Bool) : atLoop L (Cursor.code ⟨k,m⟩) := by
  unfold atLoop
  rw [(decode_code _).2]
  exact b

theorem BackOK.lift (h : BackOK L l) {i : Nat} (g : Good ⟨x,y,z,i⟩)
    (u : Fall L x a) (v : Fall L y b) (w : Fall L z c) :
    potential l ⟨x,y,z,i⟩ ≤ potential l ⟨a,b,c,i⟩ := by
  change x.k ≤ 145 ∧ y.k ≤ 145 ∧ z.k ≤ 145 at g
  have ha := code_bound (Nat.le_trans u.le g.1)
  have hb := code_bound (Nat.le_trans v.le g.2.1)
  have hy := code_bound g.2.1
  have hz := code_bound g.2.2
  have lim : 292 ≤ 2^9 := by decide
  refine Nat.le_trans (m:=potential l ⟨a,y,z,i⟩) ?_ (Nat.le_trans (m:=potential l ⟨a,b,z,i⟩) ?_ ?_)
  · apply u.iterate g.1 (fun t => potential l ⟨t,y,z,i⟩)
    intro k m n s
    have p := code_bound (c:=⟨k,m⟩) (by dsimp; omega)
    have r := back_ok h.1 (enX lim p hy hz (mark s m))
    have e : 4+caja 292 (Cursor.code ⟨k,m⟩) y.code z.code =
        caja 292 (Cursor.code ⟨k+2,m⟩) y.code z.code := by simp only [caja,Cursor.code]; omega
    rw [e] at r
    exact r
  · apply v.iterate g.2.1 (fun t => potential l ⟨a,t,z,i⟩)
    intro k m n s
    have p := code_bound (c:=⟨k,m⟩) (by dsimp; omega)
    have r := back_ok h.2.1 (enY lim ha p hz (mark s m))
    have e : 4*292+caja 292 a.code (Cursor.code ⟨k,m⟩) z.code =
        caja 292 a.code (Cursor.code ⟨k+2,m⟩) z.code := by simp only [caja,Cursor.code]; omega
    rw [e] at r
    exact r
  apply w.iterate g.2.2 (fun t => potential l ⟨a,b,t,i⟩)
  intro k m n s
  have p := code_bound (c:=⟨k,m⟩) (by dsimp; omega)
  have r := back_ok h.2.2 (enZ lim ha hb p (mark s m))
  have e : 4*85264+caja 292 a.code b.code (Cursor.code ⟨k,m⟩) =
      caja 292 a.code b.code (Cursor.code ⟨k+2,m⟩) := by
    simp only [caja,Cursor.code,show 292^2=85264 by decide]; omega
  rw [e] at r
  exact r

end Audit592.Coord.Ray
#print axioms Audit592.Coord.Ray.BackOK.lift
