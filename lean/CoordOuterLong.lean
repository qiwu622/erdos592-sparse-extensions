import CoordOuterShort

/-! 两种长尾均从“暂停在 3”过渡到“暂停在 2”，再到“暂停在 1”。
d 型在最后的奇位 2 之后读一段全 1 的 BC，e 型在此之前读一段 CB。 -/
namespace Audit592.Coord.Corner.Outer
open Pass
variable {p u v t q r m f z : Pairs} {x e b : Nat} {w : List Nat}

def dTail (q r : Pairs) (e : Nat) (m f : Pairs) (b : Nat) (z : Pairs) :=
  act 1 0 q (act 2 0 r ((2,e)::act 1 2 m (act 1 0 f (endAt b z))))

structure Turn (r : Pairs) (e : Nat) : Prop where
  ev : Cap r 2
  el : 1≤e
  eu : e≤2
  hit : e=2 ∨ ∃ u, (2,u) ∈ r

theorem dReady (hq : Bounds q) (hr : Bounds r) (hm : Bounds m) (hf : Bounds f) (hz : Bounds z)
    (hb : 1≤b ∧ b≤3) (cq : Cap q 1) (gq : HitR q 2)
    (endq : ∃ v x, q=v++[(x,2)]) (tr : Turn r e) (lr : LastCap r 2)
    (cm : Cap m 1) (lm : LastCap m 1) (cf : Cap f b) (gf : HitR f 1) :
    Ready (dTail q r e m f b z) (flat q++flat f)
      (2::(flat r++[e,1])) (1::2::(flat m++b::flat z)) := by
  have tail := shortReady hf hz cf gf hb (by decide)
  have g : legal 0 ((2,e)::act 1 2 m (act 1 0 f (endAt b z)))=true := by
    have k := legal_act (a:=1) (by decide) (by decide) (by decide) hm tail.ok
    have le : e≤3 := Nat.le_trans tr.eu (by decide)
    simp [legal,k,tr.el,le]
  unfold dTail
  refine ⟨startsActive (by decide) (by decide) (by decide) (by decide) hq
    (legal_act (by decide) (by decide) (by decide) hr g) gq.some,?_,?_,?_⟩
  · rw [List.append_assoc]
    obtain ⟨i,j,l⟩ := endq
    exact ((tail.ab.lowL (k:=2) (by decide) (by decide) cm).hide
      (k:=2) (by decide) (by decide) e).gate (by decide) hq (by decide) (by decide)
      lr ⟨i,j,2,l,by decide⟩
  · rw [List.cons_append,List.append_assoc]
    have k := ((tail.ac.pre (by decide) tr.el (.inr rfl)).capR (k:=1) (by decide)
      (by decide) (p:=m) (fun i j => Nat.le_trans (lm i j) tr.el)).block (by decide) hr
    exact k.hitR (by decide) (by decide) (by decide) (by decide) gq
  simp only [List.cons_append,List.append_assoc]
  have k := (tail.bc.block (by decide) hm).fill (k:=0) (by decide) (by decide) (by decide)
    (by decide) tr.ev tr.el tr.eu tr.hit
  have y : HitL q 1 := by
    obtain ⟨a,i,j⟩ := endq
    have h : (i,2)∈q := by simp [j]
    exact ⟨cq,2,by rwa [←Nat.le_antisymm (cq _ h) (hq _ h).1.1]⟩
  exact k.hitL (by decide) (by decide) (by decide) (by decide) y

theorem dLong (hw : Threshold.WordOK w) (head : Head p u v t)
    (a : w=flat p++3::(flat q++flat f)) (c : w=flat v++2::(flat r++[e,1]))
    (j : w=flat u++flat t++1::2::(flat m++b::flat z))
    (cq : Cap q 1) (gq : HitR q 2) (endq : ∃ v x, q=v++[(x,2)])
    (tr : Turn r e) (lr : LastCap r 2)
    (cm : Cap m 1) (lm : LastCap m 1) (cf : Cap f b) (gf : HitR f 1) : Solo w 8 := by
  have hq : Bounds q := bounded_flat fun i h => hw.2 _ (by rw [a]; simp [h])
  have hf : Bounds f := bounded_flat fun i h => hw.2 _ (by rw [a]; simp [h])
  have hr : Bounds r := bounded_flat fun i h => hw.2 _ (by rw [c]; simp [h])
  have hm : Bounds m := bounded_flat fun i h => hw.2 _ (by rw [j]; simp [h])
  have hz : Bounds z := bounded_flat fun i h => hw.2 _ (by rw [j]; simp [h])
  have hb := hw.2 b (by rw [j]; simp)
  refine ⟨_,join hw a c j head (dReady hq hr hm hf hz hb cq gq endq tr lr cm lm cf gf),?_⟩
  have i := congrArg List.length a
  have k := congrArg List.length c
  have l := congrArg List.length j
  simp only [List.length_append,List.length_cons,List.length_nil,flat_size] at i k l
  simp only [cost,pad,beginAt,dTail,act_size,endAt,Four.stop,List.length_append,List.length_cons,List.length_nil]
  omega

def eTail (q m r : Pairs) (e : Nat) (f : Pairs) (b : Nat) (z : Pairs) :=
  act 1 0 q ((1,2)::act 2 1 m (act 2 0 r ((2,e)::(0,1)::act 1 0 f (endAt b z))))

theorem eReady (hq : Bounds q) (hr : Bounds r) (hm : Bounds m) (hf : Bounds f) (hz : Bounds z)
    (hb : 1≤b ∧ b≤3) (cq : Cap q 2) (gq : HitR q 2) (tr : Turn r e)
    (lr : LastCap r 1) (cm : Cap m 1) (lm : LastCap m 2) (cf : Cap f b) (lf : LastCap f 1) :
    Ready (eTail q m r e f b z) (flat q++2::1::flat f)
      (2::(flat r++[e,1])) (2::(flat m++2::b::flat z)) := by
  have ok := legal_act (a:=1) (by decide) (by decide) (by decide) hf (finalLegal hb hz)
  have g : legal 0 ((2,e)::(0,1)::act 1 0 f (endAt b z))=true := by
    have le : e≤3 := Nat.le_trans tr.eu (by decide)
    simp [legal,ok,tr.el,le]
  have k : legal 1 (act 2 0 r ((2,e)::(0,1)::act 1 0 f (endAt b z)))=true :=
    Five.first (by decide) (by decide) hr g (by decide) (by decide)
  have u := legal_act (a:=2) (by decide) (by decide) (by decide) hm k
  unfold eTail
  refine ⟨Five.first (by decide) (by decide) hq (by simp [legal,u]) (by decide) (by decide),?_,?_,?_⟩
  · simp only [List.append_assoc,List.cons_append]
    have h := (((finalAB hb.1 hz).block (by decide) hf).pre (by decide) (x:=1)
      (by decide) (.inr rfl)).hide (k:=2) (by decide) (by decide) e
    exact (((h.lowR (k:=2) (by decide) (by decide) lr).pre (by decide) (x:=2) (by decide)
      (.inr rfl)).capR (by decide) (by decide) lm).block (by decide) hq
  · rw [List.cons_append,List.append_assoc]
    have h := ((finalAC b hz).pre (by decide) (x:=1) (by decide) (.inr rfl)).capR
      (k:=1) (by decide) (by decide) lf
    have l := ((h.pre (by decide) tr.el (.inr rfl)).block (by decide) hr).lowL
      (k:=1) (by decide) (by decide) cm
    exact (l.hide (k:=1) (by decide) (by decide) 2).hitR (by decide) (by decide)
      (by decide) (by decide) gq
  simp only [List.cons_append,List.append_assoc]
  have h := ((lastBB b hz hb.1 cf).hide (k:=0) (by decide) (by decide) 1).fill
    (k:=0) (by decide) (by decide) (by decide) (by decide) tr.ev tr.el tr.eu tr.hit
  exact (h.block (by decide) hm).fill (by decide) (by decide) (by decide) (by decide)
    cq (by decide) (Nat.le_refl _) (.inl rfl)

theorem eLong (hw : Threshold.WordOK w) (head : Head p u v t)
    (a : w=flat p++3::(flat q++2::1::flat f)) (c : w=flat v++2::(flat r++[e,1]))
    (j : w=flat u++flat t++2::(flat m++2::b::flat z))
    (cq : Cap q 2) (gq : HitR q 2) (tr : Turn r e)
    (lr : LastCap r 1) (cm : Cap m 1) (lm : LastCap m 2) (cf : Cap f b) (lf : LastCap f 1) :
    Solo w 8 := by
  have hq : Bounds q := bounded_flat fun i h => hw.2 _ (by rw [a]; simp [h])
  have hf : Bounds f := bounded_flat fun i h => hw.2 _ (by rw [a]; simp [h])
  have hr : Bounds r := bounded_flat fun i h => hw.2 _ (by rw [c]; simp [h])
  have hm : Bounds m := bounded_flat fun i h => hw.2 _ (by rw [j]; simp [h])
  have hz : Bounds z := bounded_flat fun i h => hw.2 _ (by rw [j]; simp [h])
  have hb := hw.2 b (by rw [j]; simp)
  refine ⟨_,join hw a c j head (eReady hq hr hm hf hz hb cq gq tr lr cm lm cf lf),?_⟩
  have i := congrArg List.length a
  have k := congrArg List.length c
  have l := congrArg List.length j
  simp only [List.length_append,List.length_cons,List.length_nil,flat_size] at i k l
  simp only [cost,pad,beginAt,eTail,act_size,endAt,Four.stop,List.length_append,List.length_cons,List.length_nil]
  omega
end Audit592.Coord.Corner.Outer
#print axioms Audit592.Coord.Corner.Outer.dLong
#print axioms Audit592.Coord.Corner.Outer.eLong
