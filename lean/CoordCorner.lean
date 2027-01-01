import CoordPairBlocks

/-! 一次相邻比较足以构造代价为 2 的完整三带协调。
AB 先读前缀，AC、BC 依次整段读词，最后 AB 再读后缀。 -/
namespace Audit592.Coord.Corner
open Codes Threshold
variable {p q d : Pairs} {h k : Nat} {w : List Nat}

def stop (k : Nat) (q : Pairs) := (1,k)::act 0 1 q [(0,3)]
def centre (d : Pairs) (h k : Nat) (q : Pairs) :=
  (0,h)::(2,3)::act 0 2 d (act 1 2 d (stop k q))
def play (p : Pairs) (h k : Nat) (q : Pairs) :=
  (0,3)::(1,3)::act 0 1 p (centre (p++(h,k)::q) h k q)

structure Peak (p : Pairs) (h k : Nat) (q : Pairs) : Prop where
  left : Bounds p
  right : Bounds q
  hv : 1 ≤ h ∧ h ≤ 3
  kv : 1 ≤ k ∧ k ≤ 3
  first : Cap (p++(h,k)::q) h
  next : Cap (p++(h,k)::q) k

theorem Peak.bd (m : Peak p h k q) : Bounds (p++(h,k)::q) := by
  intro x hx
  rcases List.mem_append.mp hx with a|a
  · exact m.left _ a
  rcases List.mem_cons.mp a with rfl|b
  · exact ⟨m.hv,m.kv⟩
  exact m.right _ b

theorem Peak.legal (m : Peak p h k q) : Coord.legal 3 (play p h k q) = true := by
  have z : Coord.legal 2 (stop k q) = true := by
    simp only [stop,Coord.legal,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne]
    exact ⟨⟨⟨⟨by decide,by decide⟩,m.kv.1⟩,m.kv.2⟩,
      legal_act (by decide) (by decide) (by decide) m.right (by rfl)⟩
  have y := legal_act (a:=1) (b:=2) (by decide) (by decide) (by decide) m.bd z
  have x := legal_act (a:=0) (b:=2) (by decide) (by decide) (by decide) m.bd y
  have t : Coord.legal 1 (centre (p++(h,k)::q) h k q) = true := by
    simp [centre,Coord.legal,m.hv.1,m.hv.2,x]
  have a := legal_act (a:=0) (b:=1) (by decide) (by decide) (by decide) m.left t
  simp [play,Coord.legal,a]

theorem head0 (q : Pairs) : ∃ u s, act 0 1 q [(0,3)] = (0,u)::s := by
  cases q with
  | nil => exact ⟨3,[],rfl⟩
  | cons p q => cases p; exact ⟨_,_,rfl⟩

theorem ab_body (f : Cap d h) (g : Cap d k) (q : Pairs) :
    tape 0 1 (centre d h k q) = (0,h)::(1,k)::act 0 1 q [(0,3)] := by
  have e : tape 0 1 (stop k q) = (1,k)::act 0 1 q [(0,3)] := by
    rw [stop,visible _ _ (.inr rfl),full (by decide) (s:=[(0,3)]) (h:=3) (t:=[]) (by rfl)]
    obtain ⟨u,s,r⟩ := head0 q
    rw [r]; rfl
  have b := back (a:=0) (b:=1) (j:=2) (.inr rfl) (by decide) (by decide) g e
  unfold centre
  rw [visible _ _ (.inl rfl),hidden _ _ (by decide) (by decide),← visible _ _ (.inl rfl),
    front (.inl rfl) (by decide) (by decide) f,visible _ _ (.inl rfl),b]
  rfl

theorem Peak.ab (m : Peak p h k q) :
    tape 0 1 (play p h k q) = (0,3)::(1,3)::act 0 1 (p++(h,k)::q) [(0,3)] := by
  have b := ab_body m.first m.next q
  rw [play,visible _ _ (.inl rfl),visible _ _ (.inr rfl),full (by decide) b,act_app,act]
  cases p with
  | nil => rfl
  | cons a p => cases a; rfl

theorem tailAC (bd : Bounds q) (k : Nat) : tape 0 2 (stop k q) = [(0,3)] := by
  rw [stop,hidden _ _ (by decide) (by decide)]
  exact back (i:=0) (j:=1) (.inl rfl) (by decide) (by decide) bd.firstCap (by rfl)

theorem ac_inside (bd : Bounds d) (bq : Bounds q) (k : Nat)
    (last : ∃ t z, d=t++[(z,3)]) :
    tape 0 2 (act 0 2 d (act 1 2 d (stop k q))) = act 0 2 d [(0,3)] := by
  have aux (t : Pairs) (z : Nat) :
      tape 0 2 (act 0 2 (t++[(z,3)]) (act 1 2 d (stop k q))) =
        act 0 2 (t++[(z,3)]) [(0,3)] := by
    rw [act_app,act_app,act,act,act,act]
    have e : tape 0 2 ((0,z)::(2,3)::act 1 2 d (stop k q)) = [(0,z),(2,3),(0,3)] := by
      rw [visible _ _ (.inl rfl),frontSecond (.inr rfl) (by decide) (by decide) bd.lastCap,
        visible _ _ (.inr rfl),tailAC bq]
      rfl
    exact full (by decide) e t
  obtain ⟨t,z,e⟩ := last
  exact (show ∀ l, l=t++[(z,3)] →
    tape 0 2 (act 0 2 l (act 1 2 d (stop k q))) = act 0 2 l [(0,3)]
      from fun _ eq => eq.symm ▸ aux t z) _ e

theorem Peak.ac (m : Peak p h k q) (last : ∃ t z, p++(h,k)::q=t++[(z,3)]) :
    tape 0 2 (play p h k q) = (0,3)::(2,3)::act 0 2 (p++(h,k)::q) [(0,3)] := by
  have r := ac_inside m.bd m.right k last
  rw [play,visible _ _ (.inl rfl),hidden _ _ (by decide) (by decide),← visible _ _ (.inl rfl),
    front (.inl rfl) (by decide) (by decide) m.left.firstCap,centre,
    visible _ _ (.inl rfl),visible _ _ (.inl rfl),visible _ _ (.inr rfl),r]
  obtain ⟨u,s,e⟩ : ∃ u s, act 0 2 (p++(h,k)::q) [(0,3)] = (0,u)::s := by
    cases p with
    | nil => exact ⟨_,_,rfl⟩
    | cons x p => cases x; exact ⟨_,_,rfl⟩
  rw [e]
  simp [prependRun,Nat.max_eq_left m.hv.2]

theorem tailBC (q : Pairs) (k : Nat) : ∃ z, tape 1 2 (stop k q) = [(1,z)] := by
  induction q generalizing k with
  | nil => exact ⟨k,rfl⟩
  | cons x q ih =>
    rcases x with ⟨u,v⟩
    obtain ⟨z,e⟩ := ih v
    unfold stop at e ⊢
    rw [act,visible _ _ (.inl rfl),hidden _ _ (by decide) (by decide),e]
    exact ⟨_,rfl⟩

theorem Peak.bc (m : Peak p h k q) :
    ∃ z, tape 1 2 (play p h k q) = (1,3)::(2,3)::act 1 2 (p++(h,k)::q) [(1,z)] := by
  obtain ⟨z,e⟩ := tailBC q k
  refine ⟨z,?_⟩
  rw [play,hidden _ _ (by decide) (by decide),
    frontSecond (.inl rfl) (by decide) (by decide) m.left.lastCap,centre,
    visible _ _ (.inl rfl),hidden _ _ (by decide) (by decide),
    frontSecond (.inr rfl) (by decide) (by decide) m.bd.lastCap,
    visible _ _ (.inr rfl),full (by decide) e]
  cases p with
  | nil => rfl
  | cons x p => cases x; rfl
end Audit592.Coord.Corner
#print axioms Audit592.Coord.Corner.Peak.ab
#print axioms Audit592.Coord.Corner.Peak.ac
#print axioms Audit592.Coord.Corner.Peak.bc
