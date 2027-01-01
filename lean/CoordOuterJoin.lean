import CoordOuterRead

/-! 三条带的共同开头和结束。先读 AB 的 p，在 BC 的 u 与 t 之间读 AC 的 v。
结束段允许第一个 B 高度任取。 -/
namespace Audit592.Coord.Corner.Outer
open Codes Pass
variable {p q u v t z : Pairs} {x y b : Nat} {s : Moves} {w X Y Z : List Nat}

structure Head (p u v t : Pairs) : Prop where
  capU : Cap u 1
  endU : Five.Enough u 2
  hitV : HitL v 3
  evenV : LastCap v 2
  capT : Cap t 1
  evenT : LastCap t 1

def beginAt (p u v t : Pairs) (s : Moves) :=
  act 0 1 ((3,3)::p) ((2,3)::act 1 2 u (act 0 2 v (act 1 2 t s)))

structure Ready (s : Moves) (X Y Z : List Nat) : Prop where
  ok : legal 2 s=true
  ab : Read 1 0 s (X++[4,4])
  ac : Read 0 2 s (Y++[4,4])
  bc : Read 1 2 s (Z++[4,4])

theorem padFirst (h : Read 0 2 s Y) (hp : Bounds p) (hu : Bounds u) :
    Read 0 2 (act 0 1 ((3,3)::p) ((2,3)::act 1 2 u s)) (4::4::Y) := by
  have x := (h.pre (by decide) (x:=3) (by decide) (.inl rfl)).capR
    (k:=1) (by decide) (by decide) hu.lastCap
  have l := (x.pre (by decide) (x:=3) (by decide) (.inl rfl)).capL
    (k:=1) (by decide) (by decide) hp.firstCap
  apply l.eq
  rw [act,visible _ _ (.inl rfl),hidden _ _ (by decide) (by decide),visible _ _ (.inl rfl)]

theorem join (hw : Threshold.WordOK w) (a : w=flat p++3::X)
    (b : w=flat v++Y) (c : w=flat u++flat t++Z)
    (head : Head p u v t) (r : Ready s X Y Z) : valid w (beginAt p u v t s) = true := by
  have hp : Bounds p := bounded_flat fun i m => hw.2 _ (by rw [a]; simp [m])
  have hu : Bounds u := bounded_flat fun i m => hw.2 _ (by rw [c]; simp [m])
  have hv : Bounds v := bounded_flat fun i m => hw.2 _ (by rw [b]; simp [m])
  have ht : Bounds t := bounded_flat fun i m => hw.2 _ (by rw [c]; simp [m])
  have dp : Bounds ((3,3)::p) := List.forall_mem_cons.mpr ⟨by decide,hp⟩
  have du : Bounds ((3,3)::u) := List.forall_mem_cons.mpr ⟨by decide,hu⟩
  simp only [valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq]
  refine ⟨⟨⟨⟨⟨hw.1,hw.2⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · have h1 := legal_act (a:=1) (by decide) (by decide) (by decide) ht r.ok
    have h2 := legal_act (a:=0) (by decide) (by decide) (by decide) hv h1
    have h3 := legal_act (a:=1) (by decide) (by decide) (by decide) hu h2
    apply startsActive (by decide) (by decide) (by decide) (by decide) dp _ (by simp)
    simp [legal,h3]
  · have f := r.ab.lowL (k:=2) (by decide) (by decide) head.capT
    have g := f.hitL (k:=2) (by decide) (by decide) (by decide) (by decide) head.hitV
    have j := g.gateL (k:=2) (by decide) dp (by decide) (by decide) head.capU 3 (by simp)
    simpa [pad,a,beginAt,flat] using j.release.fitsOf
  · have f := r.ac.gate (k:=1) (by decide) hv (by decide) (by decide) head.evenT
      (boundedL v hv head.hitV.some)
    simpa [beginAt,pad,b] using (padFirst f hp hu).fitsOf
  have f := (r.bc.block (by decide) ht).gate (k:=0) (by decide) du
    (by decide) (by decide) head.evenV head.endU
  have g := f.release
  rw [act] at g
  have j := (g.capR (k:=0) (by decide) (by decide) hp.lastCap).hide
    (k:=0) (by decide) (by decide) 3
  simpa [beginAt,pad,c,act,flat] using j.fitsOf

def endAt (b : Nat) (z : Pairs) := (1,b)::Four.stop z

theorem finalAB (hb : 1≤b) (hz : Bounds z) :
    Read 1 0 (endAt b z) [4,4] := by
  have k : tape 1 0 [(2,3),(1,3),(0,3)] = [(1,3),(0,3)] := rfl
  have g := backSecond (i:=2) (.inl rfl) (by decide) (by decide) hz.lastCap k
  refine ⟨max b 3,[(0,3)],?_,Nat.le_trans hb (Nat.le_max_left b 3),?_⟩
  · rw [endAt,Four.stop,visible _ _ (.inl rfl),g]
    rfl
  rfl

theorem finalAC (b : Nat) (hz : Bounds z) : Read 2 0 (endAt b z) [4,4] := by
  have k : tape 2 0 [(2,3),(1,3),(0,3)] = [(2,3),(0,3)] := rfl
  have g := back (j:=1) (.inl rfl) (by decide) (by decide) hz.firstCap k
  exact ⟨3,[(0,3)],(hidden _ _ (by decide) (by decide)).trans g,by decide,rfl⟩

theorem finalBC (hb : 1≤b) (hz : Bounds z) : Read 1 2 (endAt b z) (b::(flat z++[4,4])) := by
  have k : Read 2 1 [(2,3),(1,3),(0,3)] [4,4] := ⟨3,[(1,3)],rfl,by decide,rfl⟩
  exact (k.block (by decide) hz).pre (by decide) hb (.inr rfl)

theorem finalLegal (hb : 1≤b ∧ b≤3) (hz : Bounds z) : legal 0 (endAt b z)=true := by
  have k : legal 1 (Four.stop z)=true := legal_act (by decide) (by decide) (by decide) hz rfl
  simp [endAt,legal,k,hb]

end Audit592.Coord.Corner.Outer
#print axioms Audit592.Coord.Corner.Outer.join
