import CoordOuterJoin

/-! 两种短尾。无奇位 2 时用末尾的 1 吸收所有 A。
若最后一个奇位 2 之后的偶位全为 1，则在 AB 走完后再补 AC 的尾段。 -/
namespace Audit592.Coord.Corner.Outer
open Codes Pass
variable {p u v t q z r : Pairs} {x y b : Nat} {w : List Nat}

theorem lastBB (b : Nat) (hz : Bounds z) (hb : 1≤b) (h : Cap q b) :
    Read 1 2 (act 1 0 q (endAt b z)) (b::(flat z++[4,4])) := by
  obtain ⟨i,l,e,a,f⟩ := finalBC hb hz
  have j : i=b := by
    have e' := e
    rw [endAt,Four.stop,visible _ _ (.inl rfl)] at e'
    have g : tape 1 2 (act 2 1 z [(2,3),(1,3),(0,3)]) =
        act 2 1 z [(2,3),(1,3)] :=
      fullRev (by decide) (s:=[(2,3),(1,3),(0,3)]) (by rfl) z
    rw [g] at e'
    cases z with
    | nil => simp [act,prependRun] at e'; exact e'.1.symm
    | cons k z => cases k; simp [act,prependRun] at e'; exact e'.1.symm
  subst i
  exact ⟨_,_,back (.inl rfl) (by decide) (by decide) h e,a,f⟩

theorem shortReady (hq : Bounds q) (hz : Bounds z) (k : Cap q b)
    (g : HitR q x) (hb : 1≤b ∧ b≤3) (hx : 1≤x) :
    Ready (act 1 0 q (endAt b z)) (flat q) [x] (b::flat z) := by
  refine ⟨startsActive (by decide) (by decide) (by decide) (by decide)
    hq (finalLegal hb hz) g.some,(finalAB hb.1 hz).block (by decide) hq,?_,lastBB b hz hb.1 k⟩
  exact (finalAC b hz).hitR (by decide) (by decide) (by decide) hx g

theorem short (hw : Threshold.WordOK w) (head : Head p u v t)
    (a : w=flat p++3::flat q) (c : w=flat v++[x])
    (e : w=flat u++flat t++b::flat z)
    (k : Cap q b) (g : HitR q x) : Solo w 5 := by
  have hq : Bounds q := bounded_flat fun i m => hw.2 _ (by rw [a]; simp [m])
  have hz : Bounds z := bounded_flat fun i m => hw.2 _ (by rw [e]; simp [m])
  have hb := hw.2 b (by rw [e]; simp)
  have hx := (hw.2 x (by rw [c]; simp)).1
  refine ⟨_,join hw a c e head (shortReady hq hz k g hb hx),?_⟩
  have i := congrArg List.length a
  have j := congrArg List.length c
  have l := congrArg List.length e
  simp only [List.length_append,List.length_cons,List.length_nil,flat_size] at i j l
  simp only [cost,pad,beginAt,act_size,endAt,Four.stop,List.length_append,List.length_cons,List.length_nil]
  omega

def cutTail (q r : Pairs) (y b : Nat) (z : Pairs) :=
  act 1 0 q (act 2 0 r ((2,y)::endAt b z))

theorem cutReady (hq : Bounds q) (hr : Bounds r) (hz : Bounds z)
    (q1 : HitL q 2) (q2 : HitR q 2) (cr : Cap r 1) (dr : LastCap r 1)
    (hy : 1≤y ∧ y≤3) (hb : 1≤b ∧ b≤3) :
    Ready (cutTail q r y b z) (flat q) (2::flat r) (2::y::b::flat z) := by
  unfold cutTail
  have g := finalLegal hb hz
  have h : legal 0 ((2,y)::endAt b z)=true := by
    have k : legal 2 (endAt b z) = true := by
      simpa [endAt,legal] using g
    simp [legal,k,hy]
  refine ⟨startsActive (by decide) (by decide) (by decide) (by decide) hq
    (legal_act (by decide) (by decide) (by decide) hr h) q2.some,?_,?_,?_⟩
  · exact ((finalAB hb.1 hz).hide (k:=2) (by decide) (by decide) y).gate
      (by decide) hq (by decide) (by decide) dr (boundedL q hq q2.some)
  · have k := finalAC b hz
    have j : Read 2 0 ((2,y)::endAt b z) [4,4] := by
      obtain ⟨i,l,e,f,p⟩ := k
      refine ⟨max y i,l,?_,Nat.le_trans f (Nat.le_max_right _ _),?_⟩
      · rw [visible _ _ (.inl rfl),e]
        rfl
      simpa [fits] using p
    exact (j.block (by decide) hr).hitR (by decide) (by decide) (by decide) (by decide) q2
  have h2 : Cap r y := fun i m => Nat.le_trans (cr i m) hy.1
  have j := (finalBC hb.1 hz).fill (k:=0) (by decide) (by decide) (by decide)
    hy.1 h2 hy.1 (Nat.le_refl _) (.inl rfl)
  exact j.hitL (by decide) (by decide) (by decide) (by decide) q1

theorem cutShort (hw : Threshold.WordOK w) (head : Head p u v t)
    (a : w=flat p++3::flat q) (c : w=flat v++2::flat r)
    (e : w=flat u++flat t++2::y::b::flat z)
    (q1 : HitL q 2) (q2 : HitR q 2) (cr : Cap r 1) (dr : LastCap r 1) : Solo w 6 := by
  have hq : Bounds q := bounded_flat fun i m => hw.2 _ (by rw [a]; simp [m])
  have hr : Bounds r := bounded_flat fun i m => hw.2 _ (by rw [c]; simp [m])
  have hz : Bounds z := bounded_flat fun i m => hw.2 _ (by rw [e]; simp [m])
  have hb := hw.2 b (by rw [e]; simp)
  have hy := hw.2 y (by rw [e]; simp)
  refine ⟨_,join hw a c e head (cutReady hq hr hz q1 q2 cr dr hy hb),?_⟩
  have i := congrArg List.length a
  have j := congrArg List.length c
  have l := congrArg List.length e
  simp only [List.length_append,List.length_cons,flat_size] at i j l
  simp only [cost,pad,beginAt,cutTail,act_size,endAt,Four.stop,List.length_append,List.length_cons,List.length_nil]
  omega

end Audit592.Coord.Corner.Outer
#print axioms Audit592.Coord.Corner.Outer.short
#print axioms Audit592.Coord.Corner.Outer.cutShort
