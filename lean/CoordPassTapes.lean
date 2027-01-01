import CoordPass

/-! 五段动作的三条带。自由位容许任意合法高度。 -/
namespace Audit592.Coord.Corner.Pass
open Codes Threshold
variable {p q r t u : Pairs} {a b c h x y : Nat} {s l : Moves}

theorem mid_ab (d : Cap u h) (f : a≤h) :
    tape 0 1 (mid q a c h u r) = act 0 1 q ((0,h)::finish r) := by
  refine full (by decide) ?_ q
  rw [visible _ _ (.inl rfl),hidden _ _ (by decide) (by decide),across_ab d]
  simp [prependRun,Nat.max_eq_right f]

theorem mid_ac (d : Bounds r) (g : h≤3) (l : Cap q a) :
    tape 0 2 (mid q a c h u r) = (0,a)::(2,c)::act 0 2 u [(0,3)] := by
  refine back (.inl rfl) (by decide) (by decide) l ?_
  rw [visible _ _ (.inl rfl),visible _ _ (.inr rfl),across_ac d g]
  cases u with
  | nil => rfl
  | cons v u => cases v; rfl

theorem mid_bc (d : Bounds r) (e : Bounds u) (hc : c≤3) (l : LastCap q b)
    (last : c=3 ∨ ∃ v z, u=v++[(z,3)]) :
    tape 1 2 ((1,b)::mid q a c h u r) = [(1,b),(2,3),(1,3)] := by
  rw [mid,frontSecond (.inl rfl) (by decide) (by decide) l,
    visible _ _ (.inl rfl),hidden _ _ (by decide) (by decide),across_bc d e hc last]
  rfl

theorem pause (g : Cap t y) (j : b≤y) (z : tape 0 1 s = (0,a)::l) :
    tape 0 1 ((0,x)::(1,y)::cross t b s) = (0,x)::(1,y)::(0,a)::l := by
  rw [visible _ _ (.inl rfl),cross,visible _ _ (.inr rfl),hidden _ _ (by decide) (by decide),
    ← visible _ _ (.inr rfl),front (.inr rfl) (by decide) (by decide) g,
    visible _ _ (.inr rfl),visible _ _ (.inr rfl),z]
  simp [prependRun,Nat.max_eq_left j]

theorem play_ab (d : Cap u h) (f : a≤h) (g : Cap t y) (j : b≤y)
    (pos : ∃ v x, p=v++[(x,y)]) :
    tape 0 1 (play p t b q a c h u r) = act 0 1 p (act 0 1 q ((0,h)::finish r)) := by
  obtain ⟨v,x,rfl⟩ := pos
  obtain ⟨z,l,e⟩ : ∃ z l, act 0 1 q ((0,h)::finish r) = (0,z)::l := by
    cases q with
    | nil => exact ⟨_,_,rfl⟩
    | cons i q => cases i; exact ⟨_,_,rfl⟩
  rw [play,act_app,act_app,act,act,act,act,e]
  exact full (by decide) (pause g j ((mid_ab d f).trans e)) v

theorem play_ac (d : Bounds r) (g : h≤3) (l : Cap q a) (z : Bounds t) (m : Bounds p) :
    tape 0 2 (play ((3,3)::p) t b q a c h u r) =
      (0,3)::(2,3)::act 0 2 ((a,c)::u) [(0,3)] := by
  rw [play,act,visible _ _ (.inl rfl),hidden _ _ (by decide) (by decide),
    ← visible _ _ (.inl rfl),front (.inl rfl) (by decide) (by decide) m.firstCap,
    cross,visible _ _ (.inl rfl),frontSecond (.inr rfl) (by decide) (by decide) z.lastCap,
    visible _ _ (.inr rfl),hidden _ _ (by decide) (by decide),mid_ac d g l]
  rfl

theorem play_bc (d : Bounds r) (e : Bounds u) (hc : c≤3) (l : LastCap q b) (m : Bounds p)
    (last : c=3 ∨ ∃ v z, u=v++[(z,3)]) :
    tape 1 2 (play ((3,3)::p) t b q a c h u r) =
      (1,3)::(2,3)::act 1 2 (t++[(b,3)]) [(1,3)] := by
  rw [play,act,hidden _ _ (by decide) (by decide),
    frontSecond (.inl rfl) (by decide) (by decide) m.lastCap,cross,
    visible _ _ (.inl rfl),visible _ _ (.inr rfl),
    full (by decide) (mid_bc d e hc l last),act_app,act,act]
  cases t with
  | nil => rfl
  | cons x t => cases x; rfl

theorem play_legal (dp : Bounds p) (dt : Bounds t) (dq : Bounds q) (du : Bounds u)
    (dr : Bounds r) (ga : 1≤a ∧ a≤3) (gb : 1≤b ∧ b≤3) (gc : 1≤c ∧ c≤3)
    (gh : 1≤h ∧ h≤3) : legal 3 (play ((3,3)::p) t b q a c h u r) = true := by
  have z : legal 0 (finish r) = true :=
    legal_act (by decide) (by decide) (by decide) dr (by rfl)
  have y : legal 2 (across h u r) = true :=
    legal_act (by decide) (by decide) (by decide) du (by simp [legal,gh.1,gh.2,z])
  have x : legal 1 (mid q a c h u r) = true :=
    legal_act (by decide) (by decide) (by decide) dq (by simp [legal,ga.1,ga.2,gc.1,gc.2,y])
  have v : legal 2 (act 1 2 t ((1,b)::mid q a c h u r)) = true :=
    legal_act (by decide) (by decide) (by decide) dt (by simp [legal,gb.1,gb.2,x])
  have u' := legal_act (a:=0) (b:=1) (s:=cross t b (mid q a c h u r))
    (by decide) (by decide) (by decide) dp (by simp [cross,legal,v])
  simp [play,act,legal,u']

end Audit592.Coord.Corner.Pass
#print axioms Audit592.Coord.Corner.Pass.play_ab
#print axioms Audit592.Coord.Corner.Pass.play_ac
#print axioms Audit592.Coord.Corner.Pass.play_bc
