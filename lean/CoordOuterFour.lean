import CoordOuterTools

/-! 左端从 1 开始，在第一个 2 之前全是 1。右端为 2。
AB 在右端一段二元后缀之前的 3 停下，AC 在末尾的 2 等待。
BC 的所有前导 1 均能在另外两带中并入现有游程。 -/
namespace Audit592.Coord.Corner.Outer
open Codes Threshold Pass
variable {p q v t z : Pairs} {s l : Moves} {x y : Nat} {w : List Nat}

def lead (p v : Pairs) (s : Moves) :=
  (0,3)::(1,3)::act 0 1 p ((0,3)::(2,3)::act 0 2 v s)

theorem leadAB (d : Bounds v) (p : Pairs) (e : tape 0 1 s=(1,x)::l) :
    tape 0 1 (lead p v s)=(0,3)::(1,3)::act 0 1 p ((0,3)::(1,x)::l) := by
  have g : tape 0 1 ((0,3)::(2,3)::act 0 2 v s)=(0,3)::(1,x)::l := by
    rw [visible _ _ (.inl rfl),hidden _ _ (by decide) (by decide),
      ← visible _ _ (.inl rfl),front (.inl rfl) (by decide) (by decide) d.firstCap,
      visible _ _ (.inl rfl),e]
    rfl
  rw [lead,visible _ _ (.inl rfl),visible _ _ (.inr rfl),full (by decide) g]
  cases p with
  | nil => rfl
  | cons i p => cases i; rfl

theorem leadAC (d : Bounds p)
    (e : tape 0 2 (act 0 2 v s)=act 0 2 v ((0,x)::l)) :
    tape 0 2 (lead p v s)=(0,3)::(2,3)::act 0 2 v ((0,x)::l) := by
  rw [lead,visible _ _ (.inl rfl),hidden _ _ (by decide) (by decide),
    ← visible _ _ (.inl rfl),front (.inl rfl) (by decide) (by decide) d.firstCap,
    visible _ _ (.inl rfl),visible _ _ (.inl rfl),visible _ _ (.inr rfl),e]
  cases v with
  | nil => rfl
  | cons i v => cases i; rfl

theorem leadBC (d : Bounds p) (h : Bounds v) (e : tape 1 2 s=(1,x)::l) :
    tape 1 2 (lead p v s)=(1,3)::(2,3)::(1,x)::l := by
  rw [lead,hidden _ _ (by decide) (by decide),frontSecond (.inl rfl) (by decide) (by decide) d.lastCap,
      visible _ _ (.inl rfl),hidden _ _ (by decide) (by decide),
      frontSecond (.inr rfl) (by decide) (by decide) h.lastCap,visible _ _ (.inr rfl),e]
  rfl

theorem leadLegal (d : Bounds p) (h : Bounds v) (ok : legal 2 s=true) :
    legal 3 (lead p v s)=true := by
  have k := legal_act (a:=0) (b:=2) (by decide) (by decide) (by decide) h ok
  have j : legal 1 ((0,3)::(2,3)::act 0 2 v s)=true := by simp [legal,k]
  have f := legal_act (a:=0) (b:=1) (by decide) (by decide) (by decide) d j
  simp [lead,legal,f]

namespace Four

def stop (z : Pairs) : Moves := act 2 1 z [(2,3),(1,3),(0,3)]
def waitB (q z : Pairs) := act 1 0 q ((1,2)::stop z)
def play (p v t q z : Pairs) := lead p v (act 1 2 t (waitB q z))

theorem stageB (d : Bounds z) (q : Pairs) :
    tape 0 1 (waitB q z)=act 1 0 q [(1,3),(0,3)] := by
  refine fullRev (by decide) ?_ q
  rw [visible _ _ (.inr rfl),stop,backSecond (.inr rfl) (by decide) (by decide) d.lastCap
    (l:=[(0,3)]) (by rfl)]
  rfl

theorem ab (hv : Bounds v) (ht : Cap t 1) (hz : Bounds z) (hq : Bounds q) (p : Pairs) :
    tape 0 1 (play p v t q z) =
      (0,3)::(1,3)::act 0 1 p ((0,3)::finish q) := by
  obtain ⟨i,m,h,f⟩ : ∃ i m, finish q=(1,i)::m ∧ 1≤i := by
    cases q with
    | nil => exact ⟨_,_,rfl,by decide⟩
    | cons a q =>
      rcases a with ⟨i,j⟩
      exact ⟨_,_,rfl,(hq (i,j) (by simp)).1.1⟩
  rw [play,h]
  exact leadAB hv p (back (.inr rfl) (by decide) (by decide)
    (fun a m => Nat.le_trans (ht a m) f) ((stageB hz q).trans h))

theorem ac (hp : Bounds p) (ht : LastCap t 1) (hz : Bounds z) (hq : HitR q 2)
    (hv : Bounds v) (last : ∃ s x y, v=s++[(x,y)]) :
    tape 0 2 (play p v t q z) =
      (0,3)::(2,3)::act 0 2 v [(0,2),(2,3),(0,3)] := by
  have g : tape 0 2 (waitB q z)=[(0,2),(2,3),(0,3)] := by
    rw [waitB,collapseR (.inl rfl) (by decide) (by decide) hq,visible _ _ (.inl rfl),
      hidden _ _ (by decide) (by decide),stop,back (.inr rfl) (by decide) (by decide)
        hz.firstCap (t:=[(0,3)]) (by rfl)]
    rfl
  apply leadAC hp
  obtain ⟨s,x,y,rfl⟩ := last
  have c : LastCap t y := fun a m => Nat.le_trans (ht a m) (hv (x,y) (by simp)).2.1
  rw [act_app,act_app,act,act]
  refine full (by decide) ?_ s
  rw [visible _ _ (.inl rfl),frontSecond (.inr rfl) (by decide) (by decide) c,
    visible _ _ (.inr rfl),g]
  rfl

theorem bc (hp : Bounds p) (hv : Bounds v) (hq : Cap q 2) (t z : Pairs) :
    tape 1 2 (play p v t q z) =
      (1,3)::(2,3)::act 1 2 t ((1,2)::act 2 1 z [(2,3),(1,3)]) := by
  have g : tape 1 2 (waitB q z) = (1,2)::act 2 1 z [(2,3),(1,3)] := by
    refine back (.inl rfl) (by decide) (by decide) hq ?_
    rw [visible _ _ (.inl rfl),stop,fullRev (a:=1) (b:=2) (h:=3)
      (by decide) (s:=[(2,3),(1,3),(0,3)]) (l:=[(1,3)]) rfl]
    cases z with
    | nil => rfl
    | cons i z => cases i; rfl
  obtain ⟨x,l,e⟩ : ∃ x l, act 1 2 t ((1,2)::act 2 1 z [(2,3),(1,3)])=(1,x)::l := by
    cases t with
    | nil => exact ⟨_,_,rfl⟩
    | cons i t => cases i; exact ⟨_,_,rfl⟩
  rw [play,e]
  exact leadBC hp hv ((full (by decide) g t).trans e)

theorem build (hw : WordOK w) (a : w=flat p++3::flat q)
    (b : w=flat v++[2]) (c : w=flat t++2::flat z)
    (ht : Cap t 1) (kt : LastCap t 1) (hq : Cap q 2) (kq : HitR q 2) :
    Solo w 4 := by
  have hp : Bounds p := bounded_flat fun i m => hw.2 _ (by rw [a]; simp [m])
  have dq : Bounds q := bounded_flat fun i m => hw.2 _ (by rw [a]; simp [m])
  have hv : Bounds v := bounded_flat fun i m => hw.2 _ (by rw [b]; simp [m])
  have dt : Bounds t := bounded_flat fun i m => hw.2 _ (by rw [c]; simp [m])
  have hz : Bounds z := bounded_flat fun i m => hw.2 _ (by rw [c]; simp [m])
  have last : ∃ s x y, v=s++[(x,y)] := by
    rw [←List.reverse_reverse v] at b ⊢
    generalize v.reverse = j at b ⊢
    cases j with
    | nil =>
      have k := congrArg List.length (a.symm.trans b)
      simp [flat_size] at k
      obtain ⟨f,h⟩ := kq.2
      have := List.length_pos_of_mem h
      omega
    | cons i j => rcases i with ⟨x,y⟩; exact ⟨j.reverse,x,y,by rw [List.reverse_cons]⟩
  refine ⟨play p v t q z,?_,?_⟩
  · simp only [valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq]
    refine ⟨⟨⟨⟨⟨hw.1,hw.2⟩,?_⟩,?_⟩,?_⟩,?_⟩
    · have z0 : legal 1 (stop z)=true :=
        legal_act (by decide) (by decide) (by decide) hz rfl
      have q0 : legal 0 (waitB q z)=true :=
        legal_act (by decide) (by decide) (by decide) dq (by simp [legal,z0])
      exact leadLegal hp hv (legal_act (by decide) (by decide) (by decide) dt
        (by cases q with
            | nil => simpa [waitB,act,legal] using z0
            | cons i q => cases i; simpa [waitB,act,legal] using q0))
    · rw [ab hv ht hz dq p]
      simpa [pad,a,fits] using (fits_act (a:=0) (b:=1) (w:=3::(flat q++[4,4]))
        (s:=(0,3)::finish q) p (by simp [fits,suffix_fits]))
    · rw [ac hp kt hz kq hv last]
      simpa [pad,b,fits] using (fits_act (a:=0) (b:=2) (w:=[2,4,4])
        (s:=[(0,2),(2,3),(0,3)]) v rfl)
    · rw [bc hp hv hq t z]
      have f : fits 2 1 (flat z++[4,4]) (act 2 1 z [(2,3),(1,3)])=true := fits_act z rfl
      simpa [pad,c,fits] using (fits_act (a:=1) (b:=2) (w:=2::(flat z++[4,4]))
        (s:=(1,2)::act 2 1 z [(2,3),(1,3)]) t (by simp [fits,f]))
  have i := congrArg List.length a
  have j := congrArg List.length b
  have k := congrArg List.length c
  simp only [List.length_append,List.length_cons,List.length_nil,flat_size] at i j k
  simp only [cost,pad,play,lead,waitB,stop,act_size,List.length_append,List.length_cons,List.length_nil]
  omega
end Four
end Audit592.Coord.Corner.Outer
#print axioms Audit592.Coord.Corner.Outer.Four.build
