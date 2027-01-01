import CoordGapDecision

/-! 偶位全为 1 时的六段构造。先让 AC 走到首个奇位 2，
再让 AB 走到首个奇位 3，回到 AC 后才把 AB 暂停处的高度补到 3。 -/
namespace Audit592.Coord.Corner.EvenOne
open Codes Threshold Pass
variable {p q r t u : Pairs} {x : Nat}

def tail (u r : Pairs) : Moves := (2,1)::across 3 u r
def centre (q u r : Pairs) : Moves := act 1 0 q ((1,1)::(0,2)::tail u r)
def pauseA (p q u r : Pairs) : Moves := act 0 2 p ((0,1)::centre q u r)
def play (t p q u r : Pairs) : Moves := (0,3)::(1,3)::(2,3)::act 1 2 t (pauseA p q u r)

theorem midAB (hu : Bounds u) (q r : Pairs) :
    tape 0 1 (centre q u r) = act 1 0 q ((1,1)::(0,3)::finish r) := by
  refine fullRev (by decide) ?_ q
  rw [visible _ _ (.inr rfl),visible _ _ (.inl rfl),tail,hidden _ _ (by decide) (by decide),
      across_ab hu.firstCap]
  rfl

theorem playAB (ht : Bounds t) (hp : Cap p 1) (hu : Bounds u) (q r : Pairs) :
    tape 0 1 (play t p q u r) = (0,3)::(1,3)::(0,1)::act 1 0 q ((1,1)::(0,3)::finish r) := by
  obtain ⟨z,l,eq⟩ : ∃ z l, act 1 0 q ((1,1)::(0,3)::finish r)=(1,z)::l := by
    cases q with
    | nil => exact ⟨_,_,rfl⟩
    | cons i q => cases i; exact ⟨_,_,rfl⟩
  have g : tape 0 1 (pauseA p q u r) = (0,1)::(1,z)::l := by
    refine back (.inl rfl) (by decide) (by decide) hp ?_
    rw [visible _ _ (.inl rfl),midAB hu,eq]
    rfl
  rw [play,visible _ _ (.inl rfl),visible _ _ (.inr rfl),hidden _ _ (by decide) (by decide),
      ← visible _ _ (.inr rfl),front (.inr rfl) (by decide) (by decide) ht.firstCap,
      visible _ _ (.inr rfl),g,eq]
  rfl

theorem midAC (hq : LastCap q 2) (hr : Bounds r) (u : Pairs) :
    tape 0 2 (centre q u r) = (0,2)::(2,1)::act 0 2 u [(0,3)] := by
  refine backSecond (.inl rfl) (by decide) (by decide) hq ?_
  rw [hidden _ _ (by decide) (by decide),visible _ _ (.inl rfl),tail,
      visible _ _ (.inr rfl),across_ac hr (by decide)]
  cases u with
  | nil => rfl
  | cons i u => cases i; rfl

theorem playAC (ht : Bounds t) (hq : LastCap q 2) (hr : Bounds r) (p u : Pairs) :
    tape 0 2 (play t p q u r) = (0,3)::(2,3)::act 0 2 (p++(2,1)::u) [(0,3)] := by
  have h : tape 0 2 (pauseA p q u r) = act 0 2 (p++(2,1)::u) [(0,3)] := by
    rw [act_app,act]
    refine full (by decide) ?_ p
    rw [visible _ _ (.inl rfl),midAC hq hr]
    rfl
  rw [play,visible _ _ (.inl rfl),hidden _ _ (by decide) (by decide),
      frontSecond (.inr rfl) (by decide) (by decide) ht.lastCap,visible _ _ (.inr rfl),h]
  cases p with
  | nil => rfl
  | cons i p => cases i; rfl

theorem midBC (hq : Cap q 1) (hu : Bounds u) (hr : Bounds r)
    (last : ∃ v z, u=v++[(z,3)]) :
    tape 1 2 ((0,1)::centre q u r) = [(1,1),(2,3),(1,3)] := by
  rw [hidden _ _ (by decide) (by decide)]
  refine back (.inl rfl) (by decide) (by decide) hq ?_
  rw [visible _ _ (.inl rfl),hidden _ _ (by decide) (by decide),tail,
    across_bc hr hu (by decide) (.inr last)]
  rfl

theorem playBC (hp : LastCap p 1) (hq : Cap q 1) (hu : Bounds u) (hr : Bounds r)
    (last : ∃ v z, u=v++[(z,3)]) (endT : ∃ s x, t=s++[(x,1)]) :
    tape 1 2 (play t p q u r) = (1,3)::(2,3)::act 1 2 (t++[(1,3)]) [(1,3)] := by
  obtain ⟨s,k,rfl⟩ := endT
  have g : tape 1 2 (act 1 2 (s++[(k,1)]) (pauseA p q u r)) =
      act 1 2 ((s++[(k,1)])++[(1,3)]) [(1,3)] := by
    rw [act_app,act_app,act_app,act,act,act,act,act,act]
    refine full (by decide) ?_ s
    rw [visible _ _ (.inl rfl),pauseA,frontSecond (.inr rfl) (by decide) (by decide) hp,
      visible _ _ (.inr rfl),midBC hq hu hr last]
    rfl
  rw [play,hidden _ _ (by decide) (by decide),visible _ _ (.inl rfl),
      visible _ _ (.inr rfl),g]
  cases s with
  | nil => rfl
  | cons i s => cases i; rfl

theorem legalPlay (ht : Bounds t) (hp : Bounds p) (hq : Bounds q)
    (hu : Bounds u) (hr : Bounds r) : legal 3 (play t p q u r) = true := by
  have a : legal 0 (finish r) = true := legal_act (by decide) (by decide) (by decide) hr rfl
  have b : legal 2 (across 3 u r) = true :=
    legal_act (by decide) (by decide) (by decide) hu (by simp [legal,a])
  have c : legal 0 (centre q u r) = true :=
    legal_act (by decide) (by decide) (by decide) hq (by simp [legal,tail,b])
  have d : legal 2 (pauseA p q u r) = true :=
    legal_act (by decide) (by decide) (by decide) hp (by simp [legal,c])
  have e := legal_act (a:=1) (b:=2) (by decide) (by decide) (by decide) ht d
  simp [play,legal,e]

end Audit592.Coord.Corner.EvenOne
#print axioms Audit592.Coord.Corner.EvenOne.playAB
#print axioms Audit592.Coord.Corner.EvenOne.playAC
#print axioms Audit592.Coord.Corner.EvenOne.playBC
