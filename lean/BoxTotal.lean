import BoxLabels

/-! 一般的证书存在定理。只要求源机的可达位置在九个编号内，
且它们的每个实际拼接词均合法并有指定预算的对角动作。
构造中不使用反读，没有依赖搜索的截断深度。 -/
namespace Audit592.Box.Build
open Coord Coord.Mix Coord.Tensor Coord.Threshold Coord.Corner
variable {D : Nat} {ds pre orig tail : List DFA} {us : Parts} {g : RUP.Clause}

theorem Track.plan (l : Track (D+1) ds us) (h : WordOK (glue us)) (s : Solo (glue us) D) :
    ∃ p : Plan, p.rev = false ∧ p.check ds D := by
  obtain ⟨n,b,a⟩ := (joint_iff D).mp ((equal_iff h).mpr s)
  obtain ⟨xs,rfl,t,r,q,v⟩ := (parse_iff h h h).mp a
  obtain ⟨_,e,f,u⟩ := clean t false
  obtain ⟨i,j,k⟩ := compiled t false
  obtain ⟨x,hx⟩ := l.band e (mono i b) r
  obtain ⟨y,hy⟩ := l.band f (mono j b) q
  obtain ⟨z,hz⟩ := l.band u (mono k b) v
  refine ⟨⟨false,xs,x,y,z⟩,rfl,?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true b,hx⟩,hy⟩,hz⟩

def Whole (ds : List DFA) (D : Nat) :=
  ∀ us, OK ds us → WordOK (glue us) ∧ Solo (glue us) D

theorem columns_tree (h : Whole ds D)
    (sizes : ∀ d ∈ tail, Small d)
    (base : ds = orig ++ tail) (len : pre.length = orig.length)
    (eq : restrict ds (labels ds (D+1)) g = pre ++ tail)
    (o : OK orig us) (l : Track (D+1) pre us) :
    RUP.Tree.Derives (Has ds (labels ds (D+1)) D) g := by
  induction tail generalizing orig pre g us with
  | nil =>
    rw [List.append_nil] at base eq
    have t := h us (base.symm ▸ o)
    obtain ⟨p,_,z⟩ := l.plan t.1 t.2
    exact RUP.Tree.leaf ⟨.box p,by rw [Evidence.test,eq]; exact z⟩
  | cons d tail ih =>
    have hd : ds[orig.length]? = some d := by
      rw [base,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]; rfl
    obtain ⟨p,n⟩ := numbered (D+1) hd (sizes d List.mem_cons_self)
    apply RUP.Tree.split (p.some_state hd n)
    intro j m
    obtain ⟨i,a,rfl⟩ := List.mem_map.mp m
    have b := List.mem_range.mp a
    cases e : p.live i with
    | false =>
      apply RUP.Tree.weaken (p.reject hd n b e)
      intro v t
      obtain rfl := List.mem_singleton.mp t
      exact List.mem_cons_self
    | true =>
      exact ih (fun u t => sizes u (List.mem_cons_of_mem _ t))
        (orig:=orig++[d]) (by simpa using base) (by simp [len])
        (change n b len eq) (OK_snoc o e) (l.snoc p i)

theorem total (sizes : ∀ d ∈ ds, Small d) (h : Whole ds D) :
    ∃ c : Certificate, c.check ds D = true :=
  certify (columns_tree (g:=[]) h sizes rfl (orig:=[]) (pre:=[]) rfl rfl .nil .nil)

end Audit592.Box.Build
#print axioms Audit592.Box.Build.Track.plan
#print axioms Audit592.Box.Build.total
