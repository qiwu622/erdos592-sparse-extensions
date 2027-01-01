import CoordOuterFour

/-! 第一个奇位 2 前允许有偶位 2。将 BC 的前段移到完整 AC 段之前。
AC 的所有偶位并入 BC 已达 2 的 C 游程，所有奇位并入 AB 的 3。
如果前段为空，则使用起始自由的 C 游程。 -/
namespace Audit592.Coord.Corner.Outer.Five
open Codes Threshold Pass Four
variable {p q v t z u : Pairs} {w : List Nat} {s l : Moves} {x y : Nat}

def mid (v t q z : Pairs) := act 0 2 v (act 1 2 t (waitB q z))
def play (p u v t q z : Pairs) :=
  (0,3)::(1,3)::act 0 1 p ((2,3)::act 1 2 u (mid v t q z))

theorem midAB (hv : HitL v 3) (ht : Cap t 1) (hz : Bounds z) (hq : Bounds q) :
    tape 0 1 (mid v t q z) = (0,3)::finish q := by
  obtain ⟨i,m,h,f⟩ : ∃ i m, finish q=(1,i)::m ∧ 1≤i := by
    cases q with
    | nil => exact ⟨_,_,rfl,by decide⟩
    | cons a q =>
      rcases a with ⟨i,j⟩
      exact ⟨_,_,rfl,(hq (i,j) (by simp)).1.1⟩
  rw [mid,collapseL (.inl rfl) (by decide) (by decide) hv,visible _ _ (.inl rfl),
    back (.inr rfl) (by decide) (by decide)
      (show Cap t i from fun a m => Nat.le_trans (ht a m) f) ((stageB hz q).trans h),h]
  rfl

theorem ab (hp : Bounds p) (hu : Cap u 1) (hv : HitL v 3)
    (ht : Cap t 1) (hz : Bounds z) (hq : Bounds q) :
    tape 0 1 (play p u v t q z) =
      (0,3)::(1,3)::act 0 1 p ((0,3)::finish q) := by
  suffices h : tape 0 1 (act 0 1 ((3,3)::p) ((2,3)::act 1 2 u (mid v t q z))) =
      act 0 1 ((3,3)::p) ((0,3)::finish q) from h
  obtain ⟨r,a,b,e⟩ : ∃ r a b, (3,3)::p=r++[(a,b)] := by
    rw [←List.reverse_reverse p]
    generalize p.reverse = d
    cases d with
    | nil => exact ⟨[],3,3,rfl⟩
    | cons i d =>
      cases i
      rw [List.reverse_cons]
      exact ⟨_::_,_,_,rfl⟩
  have d : Bounds ((3,3)::p) := List.forall_mem_cons.mpr ⟨by decide,hp⟩
  have h : Cap u b := fun i k =>
    Nat.le_trans (hu i k) (d (a,b) (by rw [e]; simp)).2.1
  rw [e,act_app,act_app,act,act,act,act]
  refine full (by decide) ?_ r
  rw [visible _ _ (.inl rfl),visible _ _ (.inr rfl),hidden _ _ (by decide) (by decide),
    ← visible _ _ (.inr rfl),front (.inr rfl) (by decide) (by decide) h,
    visible _ _ (.inr rfl),midAB hv ht hz hq]
  rfl

theorem ac (hp : Bounds p) (hu : Bounds u) (ht : LastCap t 1) (hz : Bounds z)
    (hq : HitR q 2) (hv : Bounds v) (last : ∃ s x y, v=s++[(x,y)]) :
    tape 0 2 (play p u v t q z) =
      (0,3)::(2,3)::act 0 2 v [(0,2),(2,3),(0,3)] := by
  rw [← Four.ac hp ht hz hq hv last,play,Four.play,lead,mid,
      visible _ _ (.inl rfl),hidden _ _ (by decide) (by decide),
      ← visible _ _ (.inl rfl),front (.inl rfl) (by decide) (by decide) hp.firstCap,
      visible _ _ (.inl rfl),frontSecond (.inr rfl) (by decide) (by decide) hu.lastCap]
  conv =>
    rhs
    rw [visible _ _ (.inl rfl),hidden _ _ (by decide) (by decide),
      ← visible _ _ (.inl rfl),front (.inl rfl) (by decide) (by decide) hp.firstCap,
      visible _ _ (.inl rfl),visible _ _ (.inl rfl)]
  obtain ⟨i,k,g⟩ := starts (a:=0) (b:=2) 3 (act 0 2 v (act 1 2 t (waitB q z))) (.inr rfl)
  rw [g]
  rfl

def Enough (u : Pairs) (n : Nat) :=
  ∃ r a b, (3,3)::u=r++[(a,b)] ∧ n≤b

theorem insert (endU : Enough u 2) (kv : LastCap v 2) (s : Moves) :
    tape 1 2 (act 1 2 ((3,3)::u) (act 0 2 v s)) =
    tape 1 2 (act 1 2 ((3,3)::u) s) := by
  obtain ⟨r,a,b,e,h⟩ := endU
  have c : LastCap v b := fun i k => Nat.le_trans (kv i k) h
  rw [e,act_app,act_app,act,act,act,act]
  obtain ⟨y,m,g⟩ := starts (a:=1) (b:=2) a ((2,b)::s) (.inl rfl)
  rw [full (by decide) g]
  refine full (by decide) ?_ r
  rw [visible _ _ (.inl rfl),frontSecond (.inr rfl) (by decide) (by decide) c,
    ← visible _ _ (.inl rfl),g]

theorem bc (hp : Bounds p) (kv : LastCap v 2) (hq : Cap q 2)
    (endU : Enough u 2) (t z : Pairs) :
    tape 1 2 (play p u v t q z) =
      (1,3)::(2,3)::act 1 2 (u++t) ((1,2)::act 2 1 z [(2,3),(1,3)]) := by
  rw [← Four.bc hp (v:=[]) (by simp [Bounds]) hq (u++t) z]
  rw [play,Four.play,lead,mid,act,act_app,hidden _ _ (by decide) (by decide),
      frontSecond (.inl rfl) (by decide) (by decide) hp.lastCap,
      hidden (i:=0) _ _ (by decide) (by decide),
      frontSecond (.inl rfl) (by decide) (by decide) hp.lastCap]
  conv =>
    rhs
    rw [visible _ _ (.inl rfl),hidden _ _ (by decide) (by decide),
      ← visible _ _ (.inl rfl)]
  exact insert endU kv _

theorem first {i j k : Nat} (ne : i≠k) (lt : i<3)
    {p : Pairs} {x : Nat} {s : Moves}
    (hp : Bounds p) (ok : legal j ((i,x)::s)=true) (b : j<3) (m : i≠j) :
    legal k (act i j p ((i,x)::s))=true := by
  have g := legal_act lt b m hp ok
  cases p with
  | nil => simpa [legal,act,ne,m] using ok
  | cons t p => cases t; simpa [legal,act,ne,m] using g

theorem build (hw : WordOK w) (a : w=flat p++3::flat q)
    (b : w=flat v++[2]) (c : w=flat (u++t)++2::flat z)
    (hu : Cap u 1) (endU : Enough u 2)
    (hv : HitL v 3) (kv : LastCap v 2)
    (ht : Cap t 1) (kt : LastCap t 1) (hq : Cap q 2) (kq : HitR q 2) :
    Solo w 5 := by
  have hp : Bounds p := bounded_flat fun i m => hw.2 _ (by rw [a]; simp [m])
  have dq : Bounds q := bounded_flat fun i m => hw.2 _ (by rw [a]; simp [m])
  have dv : Bounds v := bounded_flat fun i m => hw.2 _ (by rw [b]; simp [m])
  have dt : Bounds t := bounded_flat fun i m => hw.2 _ (by rw [c,flat_app]; simp [m])
  have du : Bounds u := bounded_flat fun i m => hw.2 _ (by rw [c,flat_app]; simp [m])
  have hz : Bounds z := bounded_flat fun i m => hw.2 _ (by rw [c]; simp [m])
  have last : ∃ s x y, v=s++[(x,y)] := by
    obtain ⟨j,h⟩ := hv.2
    rw [←List.reverse_reverse v] at h ⊢
    generalize v.reverse = d at h ⊢
    cases d with
    | nil => simp at h
    | cons i d => rcases i with ⟨x,y⟩; exact ⟨d.reverse,x,y,by rw [List.reverse_cons]⟩
  refine ⟨play p u v t q z,?_,?_⟩
  · simp only [valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq]
    refine ⟨⟨⟨⟨⟨hw.1,hw.2⟩,?_⟩,?_⟩,?_⟩,?_⟩
    · have z0 : legal 1 (Four.stop z)=true :=
        legal_act (by decide) (by decide) (by decide) hz rfl
      have q0 : legal 2 (waitB q z)=true :=
        first (by decide) (by decide) dq (by simp [legal,z0]) (by decide) (by decide)
      have t0 := legal_act (a:=1) (b:=2) (by decide) (by decide) (by decide) dt q0
      have v0 := legal_act (a:=0) (b:=2) (by decide) (by decide) (by decide) dv t0
      have u0 := legal_act (a:=1) (b:=2) (by decide) (by decide) (by decide) du v0
      have p0 := legal_act (a:=0) (b:=1) (s:=(2,3)::act 1 2 u (mid v t q z))
        (by decide) (by decide) (by decide) hp (by simp [legal,mid,u0])
      simp [play,legal,p0]
    · rw [ab hp hu hv ht hz dq]
      simpa [pad,a,fits] using (fits_act (a:=0) (b:=1) (w:=3::(flat q++[4,4]))
        (s:=(0,3)::finish q) p (by simp [fits,suffix_fits]))
    · rw [ac hp du kt hz kq dv last]
      simpa [pad,b,fits] using (fits_act (a:=0) (b:=2) (w:=[2,4,4])
        (s:=[(0,2),(2,3),(0,3)]) v rfl)
    · rw [bc hp kv hq endU t z]
      have f : fits 2 1 (flat z++[4,4]) (act 2 1 z [(2,3),(1,3)])=true := fits_act z rfl
      simpa [pad,c,fits] using (fits_act (a:=1) (b:=2) (w:=2::(flat z++[4,4]))
        (s:=(1,2)::act 2 1 z [(2,3),(1,3)]) (u++t) (by simp [fits,f]))
  have i := congrArg List.length a
  have j := congrArg List.length b
  have k := congrArg List.length c
  simp only [List.length_append,List.length_cons,List.length_nil,flat_size] at i j k
  simp only [cost,pad,play,mid,waitB,Four.stop,act_size,List.length_append,List.length_cons,List.length_nil]
  omega
end Audit592.Coord.Corner.Outer.Five
#print axioms Audit592.Coord.Corner.Outer.Five.build
