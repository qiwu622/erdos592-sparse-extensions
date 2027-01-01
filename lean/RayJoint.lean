import RayTransport
import CoordTrio
import CoordTurns

/-!
每个坐标独立模拟。归纳量写成初势与已走步数的和，避免自然数截断减法。
每添加一步，至少新增一段，由真实角色序列的计数公式单独保证。
-/
namespace Audit592.Coord.Ray
open Corner

variable {x y z t l : List Nat} {L i h : Nat} {s : List Move} {q : State}

theorem single_total (h : Nat) (u : i < 3) : total [(i,h)] = 2 := by
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> rfl

theorem rises (g : legal 3 ((i,h)::s)) : total s < total ((i,h)::s) := by
  obtain ⟨k,a⟩ := legal_front g
  simp only [Bool.and_eq_true,decide_eq_true_eq] at k
  cases s with
  | nil => rw [single_total _ k.1.1.1]; exact Nat.zero_lt_succ _
  | cons j s =>
    cases s with
    | nil =>
      obtain ⟨j,m⟩ := j
      have e := (legal_front a).1
      simp only [Bool.and_eq_true,decide_eq_true_eq] at e
      rw [single_total _ e.1.1.1,count _ _ _ g]
      exact Nat.lt_add_right _ (by decide : 2 < 2+2)
    | cons u s =>
      rw [count _ _ _ a,count _ _ _ g,turns]
      simp only [List.length_cons]
      omega

structure Joined (x y z t : List Nat) (L : Nat) (s : List Move) (q : State) : Prop where
  last : q.last = lastOf s
  left : Link x t L (readC x (tape 0 1 s)) q.x
  mid : Link y t L (readC y (tape 0 2 s)) q.y
  right : Link z t L (readC z (tape 1 2 s)) q.z

theorem Verified.joined (a : Verified t l L)
    (px : Trace t L 0 x.reverse) (py : Trace t L 0 y.reverse) (pz : Trace t L 0 z.reverse)
    (g : legal 3 s)
    (gx : Coord.Good x 0 1 (tape 0 1 s)) (gy : Coord.Good y 0 2 (tape 0 2 s))
    (gz : Coord.Good z 1 2 (tape 1 2 s)) :
    ∃ q, Joined x y z t L s q ∧ potential l start + s.length ≤ potential l q + total s := by
  induction s with
  | nil => exact ⟨start,⟨rfl,.initial px,.initial py,.initial pz⟩,Nat.le_refl _⟩
  | cons m s ih =>
    obtain ⟨i,h⟩ := m
    obtain ⟨leg,ok⟩ := legal_front g
    obtain ⟨gx',hx⟩ := push_spec _ _ _ _ _ _ gx
    obtain ⟨gy',hy⟩ := push_spec _ _ _ _ _ _ gy
    obtain ⟨gz',hz⟩ := push_spec _ _ _ _ _ _ gz
    obtain ⟨q,j,k⟩ := ih ok gx' gy' gz'
    obtain ⟨u,u',ex,dx,fx,lx⟩ := j.left.simulate hx
    obtain ⟨v,v',ey,dy,fy,ly⟩ := j.mid.simulate hy
    obtain ⟨w,w',ez,dz,fz,lz⟩ := j.right.simulate hz
    refine ⟨⟨u',v',w',i⟩,⟨rfl,lx,ly,lz⟩,?_⟩
    have ep : next t q i h = some ⟨u,v,w,i⟩ := by
      simp only [next,j.last,leg,↓reduceIte,ex,ey,ez]
      rfl
    have b := j.left.live.bound
    have c := j.mid.live.bound
    have d := j.right.live.bound
    have old : Good q := by unfold Good; rw [← a.size]; exact ⟨b,c,d⟩
    have new : Good ⟨u,v,w,i⟩ := by
      unfold Good
      rw [← a.size]
      exact ⟨bounded_push b ex,bounded_push c ey,bounded_push d ez⟩
    have delta : (State.mk u v w i).level + total s =
        total ((i,h)::s) + q.level := by
      simp only [readC,State.level,total] at dx dy dz ⊢
      omega
    have inc := rises g
    have up : q.level < (State.mk u v w i).level := by omega
    have step := local_step a.acts old up ep
    have back := a.loops.lift new fx fy fz
    rw [List.length_cons]
    omega

theorem Verified.bound (a : Verified t l L)
    (beg : potential l start = 18)
    (fin : potential l ⟨⟨145,true⟩,⟨145,true⟩,⟨145,true⟩,0⟩ = 0)
    (px : Trace t L 0 (pad x).reverse) (py : Trace t L 0 (pad y).reverse)
    (pz : Trace t L 0 (pad z).reverse) (v : TrioFits x y z s) :
    s.length + 18 ≤ width x y z := by
  have get (u : List Nat) (i j : Nat) (f : fits i j u (tape i j s)) :=
    fits_good u i j 0 u (tape i j s) (by simp) (by simp) (by simpa [actor] using f)
  obtain ⟨gx,dx,lx⟩ := get _ 0 1 v.2.1
  obtain ⟨gy,dy,ly⟩ := get _ 0 2 v.2.2.1
  obtain ⟨gz,dz,lz⟩ := get _ 1 2 v.2.2.2
  obtain ⟨q,j,k⟩ := a.joined px py pz v.1 gx gy gz
  have last : potential l q = 0 := by
    unfold potential
    rw [j.left.finish lx dx,j.mid.finish ly dy,j.right.finish lz dz,a.size]
    exact fin
  rw [beg,last] at k
  unfold total at k
  unfold width
  omega

end Audit592.Coord.Ray
#print axioms Audit592.Coord.Ray.Verified.bound
