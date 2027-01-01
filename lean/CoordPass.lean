import CoordCutExact

/-! 用两处停顿构造代价 3 的动作。按顺序读 AB、BC、AB、AC、AB。
中间的 AB 子段分别受首、末字母的限制。 -/
namespace Audit592.Coord.Corner.Pass
open Codes Threshold
variable {p q r t u : Pairs} {a b c h x y i j v : Nat} {s l : Moves} {w : List Nat}

theorem backSecond (see : j=a ∨ j=b) (na : i≠a) (nb : i≠b) (d : LastCap p v)
    (e : tape a b s = (j,v)::l) : tape a b (act i j p s) = (j,v)::l := by
  induction p with
  | nil => exact e
  | cons z p ih =>
    obtain ⟨m,n⟩ := z
    obtain ⟨g,r⟩ := List.forall_mem_cons.mp d
    change n ≤ v at g
    rw [act,hidden _ _ na nb,visible _ _ see,ih r]
    simp [prependRun,Nat.max_eq_right g]

theorem fullRev (ne : a ≠ b) (e : tape a b s = (b,h)::l) (p : Pairs) :
    tape a b (act b a p s) = act b a p ((b,h)::l) := by
  have symm (s : Moves) : tape a b s = tape b a s := by simp [tape,Bool.or_comm]
  rw [symm] at e ⊢
  exact full (Ne.symm ne) e p

/-- p 含起首的自由对，末项的偶位足够高。r 按偶、奇位打包。 -/
def finish (r : Pairs) := act 1 0 r [(1,3),(0,3)]
def across (h : Nat) (u r : Pairs) := act 0 2 u ((0,h)::finish r)
def mid (q : Pairs) (a c h : Nat) (u r : Pairs) :=
  act 0 1 q ((0,a)::(2,c)::across h u r)
def cross (t : Pairs) (b : Nat) (s : Moves) :=
  (2,3)::act 1 2 t ((1,b)::s)
def play (p t : Pairs) (b : Nat) (q : Pairs) (a c h : Nat) (u r : Pairs) :=
  act 0 1 p (cross t b (mid q a c h u r))

theorem fin_ab (r : Pairs) : tape 0 1 (finish r) = finish r := by
  exact fullRev (a:=0) (b:=1) (h:=3) (s:=[(1,3),(0,3)]) (l:=[(0,3)]) (by decide) rfl r

theorem fin_ac (d : Bounds r) (g : h≤3) :
    tape 0 2 ((0,h)::finish r) = [(0,3)] := by
  rw [visible _ _ (.inl rfl),finish,backSecond (.inl rfl) (by decide) (by decide)
    d.lastCap (l:=[]) (by rfl)]
  simp [prependRun,Nat.max_eq_right g]

theorem fin_bc (d : Bounds r) : tape 1 2 (finish r) = [(1,3)] :=
  back (i:=1) (j:=0) (.inl rfl) (by decide) (by decide) d.firstCap (by rfl)

theorem across_ab (d : Cap u h) :
    tape 0 1 (across h u r) = (0,h)::finish r := by
  refine back (.inl rfl) (by decide) (by decide) d ?_
  rw [visible _ _ (.inl rfl),fin_ab]
  cases r with
  | nil => rfl
  | cons v r => cases v; rfl

theorem across_ac (d : Bounds r) (g : h≤3) :
    tape 0 2 (across h u r) = act 0 2 u [(0,3)] :=
  full (by decide) (fin_ac d g) u

theorem across_bc (d : Bounds r) (e : Bounds u) (hc : c≤3)
    (last : c=3 ∨ ∃ v z, u=v++[(z,3)]) :
    tape 1 2 ((2,c)::across h u r) = [(2,3),(1,3)] := by
  have f : tape 1 2 ((0,h)::finish r) = [(1,3)] := by
    rw [hidden _ _ (by decide) (by decide),fin_bc d]
  rcases last with rfl|⟨v,z,rfl⟩
  · rw [across,frontSecond (.inr rfl) (by decide) (by decide) e.lastCap,
      visible _ _ (.inr rfl),f]
    rfl
  · have g : Bounds v := fun x h => e _ (List.mem_append.mpr (.inl h))
    have k : tape 1 2 ((0,z)::(2,3)::(0,h)::finish r) = [(2,3),(1,3)] := by
      rw [hidden _ _ (by decide) (by decide),visible _ _ (.inr rfl),f]
      rfl
    rw [across,act_app,act,act,visible _ _ (.inr rfl),
      backSecond (.inr rfl) (by decide) (by decide) g.lastCap k]
    simp [prependRun,Nat.max_eq_right hc]

end Audit592.Coord.Corner.Pass
