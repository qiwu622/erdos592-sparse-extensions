import RayFall

/-!
先执行基准图的一个普通动作，再按需在每个坐标回跳。
记账用长带上的真实增量，绝不扣掉回跳的格子数。
-/
namespace Audit592.Coord.Ray
variable {L n i h : Nat} {u t l : List Nat} {s q r : State}

structure Links (u t : List Nat) (L : Nat) (s q : State) : Prop where
  last : q.last = s.last
  x : Link u t L s.x q.x
  y : Link u t L s.y q.y
  z : Link u t L s.z q.z

structure Verified (t l : List Nat) (L : Nat) : Prop where
  size : t.length = 145
  acts : PlaneOK t l
  loops : BackOK L l

theorem Verified.step (a : Verified t l L) (g : Links u t L s q) (w : Walk u s n)
    (e : next u s i h = some r) :
    ∃ f, Links u t L r f ∧ potential l q ≤ potential l f + (r.level-s.level-1) := by
  obtain ⟨ii,ne,lo,up,last,hx,hy,hz⟩ := next_parts e
  obtain ⟨x,x',ex,dx,fx,lx⟩ := g.x.simulate hx
  obtain ⟨y,y',ey,dy,fy,ly⟩ := g.y.simulate hy
  obtain ⟨z,z',ez,dz,fz,lz⟩ := g.z.simulate hz
  refine ⟨⟨x',y',z',i⟩,⟨last.symm,lx,ly,lz⟩,?_⟩
  have ep : next t q i h = some ⟨x,y,z,i⟩ := by
    simp [next,ii,g.last,ne,lo,up,ex,ey,ez]
  have b := g.x.live.bound
  have c := g.y.live.bound
  have d := g.z.live.bound
  have old : Good q := by unfold Good; rw [← a.size]; exact ⟨b,c,d⟩
  have new : Good ⟨x,y,z,i⟩ := by
    unfold Good
    rw [← a.size]
    exact ⟨bounded_push b ex,bounded_push c ey,bounded_push d ez⟩
  have rise := next_level w.recent e
  have eq : (State.mk x y z i).level + s.level = r.level + q.level := by
    simp only [State.level]
    omega
  have inc : q.level < (State.mk x y z i).level := by omega
  have delta : (State.mk x y z i).level-q.level = r.level-s.level := by omega
  have normal := local_step a.acts old inc ep
  rw [delta] at normal
  exact Nat.le_trans normal (Nat.add_le_add_right (a.loops.lift new fx fy fz) _)

theorem Verified.follow (a : Verified t l L) (p : Trace t L 0 u.reverse) (w : Walk u s n) :
    ∃ q, Links u t L s q ∧ potential l start ≤ potential l q + (s.level-n) := by
  induction w with
  | start =>
    have e := Link.initial p
    exact ⟨start,⟨rfl,e,e,e⟩,Nat.le_add_right _ _⟩
  | step w e ih =>
    obtain ⟨q,g,k⟩ := ih
    obtain ⟨f,j,m⟩ := a.step g w e
    rw [next_gap w e]
    exact ⟨f,j,by omega⟩

theorem Verified.lower (a : Verified t l L)
    (beg : potential l start = 18)
    (fin : potential l ⟨⟨145,true⟩,⟨145,true⟩,⟨145,true⟩,0⟩ = 0)
    {v : List Nat} {xs : List Move} (p : Trace t L 0 (pad v).reverse)
    (ok : valid v xs = true) : 15 ≤ cost v xs := by
  obtain ⟨w,h⟩ := valid_walk ok
  obtain ⟨q,g,k⟩ := a.follow p w
  rw [beg,State.complete_level h] at k
  simp only [State.complete,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨x,y⟩,z⟩,m⟩,n⟩,o⟩ := h
  have last : potential l q = 0 := by
    unfold potential
    rw [g.x.finish x m,g.y.finish y n,g.z.finish z o,a.size]
    exact fin
  rw [last] at k
  unfold cost
  omega

end Audit592.Coord.Ray
#print axioms Audit592.Coord.Ray.Verified.lower
