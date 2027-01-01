import SourceLift

/-! 在固定的第 50 步残余上，允许反读的 20 个产品头构成不可删的覆盖。 -/
namespace Audit592.SourceLanguage

theorem Domains.boundaries (hd : Domains b e l r p us) :
    let w := (us.intersperse [3]).flatten
    w ≠ [] ∧ Endpoint l w.head? ∧ Endpoint r w.getLast? := by
  induction hd with
  | last h => simpa using And.intro h.clean.1 (And.intro h.first h.last)
  | @cut b c l g u e r k t us a h ih =>
    have joined : ((u::us).intersperse [3]).flatten = u ++ 3::(us.intersperse [3]).flatten := by
      cases h <;> rfl
    rw [joined]
    generalize (us.intersperse [3]).flatten = v at *
    obtain ⟨hn,_,hr⟩ := ih
    have ne := a.clean.1
    have l := a.first
    cases u with
    | nil => contradiction
    | cons x u =>
      refine ⟨List.cons_ne_nil _ _,l,?_⟩
      intro k hk
      have e := hr k hk
      obtain ⟨d,hd⟩ := List.getLast?_eq_some_iff.mp e
      exact List.getLast?_eq_some_iff.mpr ⟨(x::u) ++ 3::d, by simp [hd]⟩

theorem Product.trace (h : Product ps a z w) :
    w.head? = some a ∧ w.getLast? = some z ∧ Residual.Matches ps (sources false w) := by
  obtain ⟨p,hp,us,rfl,hd⟩ := h
  obtain ⟨_,l,r⟩ := hd.boundaries
  obtain ⟨w,a,_⟩ := hd.parts
  exact ⟨l _ rfl,r _ rfl,p,hp,by rw [a.join]; exact a.fits⟩

namespace Residual.Lift

def Roster (z : Nat) (p : Pattern) := z = 1 ∧ p ∈ heads11 ∨ z = 2 ∧ p ∈ heads12

def Reads (z : Nat) (p : Pattern) (w : List Nat) :=
  Product [p] 1 z w ∨ Product [p] 1 z w.reverse

def CoveredBy (select : Nat → Pattern → Prop) (w : List Nat) :=
  ∃ z p, Roster z p ∧ select z p ∧ Reads z p w

def seed (p : Pattern) := p.marks.map Prod.fst

def accepts (ps : List Pattern) : List Bool → Bool
  | [] => nullable ps
  | b::bs => accepts (ps.flatMap (derive b)) bs

theorem accepts_iff {ps bs} : accepts ps bs = true ↔ Matches ps bs := by
  induction bs generalizing ps with
  | nil => exact nullable_spec
  | cons b bs ih => rw [accepts,ih,matches_cons]

def privateTest (z : Nat) (ps : List Pattern) (p : Pattern) :=
  let t := seed p
  let rest := ps.filter (· != p)
  t.contains false && t.contains true && (z == 1 || !accepts extra12 t) &&
    !accepts rest t && (z != 1 || !accepts rest t.reverse)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem private11 : heads11.all (privateTest 1 heads11) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem private12 : heads12.all (privateTest 2 heads12) = true := by decide +kernel

theorem private_spec {z p} (hp : Roster z p) :
    (z = 1 ∨ z = 2) ∧ Allowed z (seed p) ∧
    ∀ q, Roster z q → (Fits q (seed p) ∨ z = 1 ∧ Fits q (seed p).reverse) → q = p := by
  have h : ∃ ps, privateTest z ps p = true ∧ ∀ q, Roster z q → q ∈ ps := by
    rcases hp with ⟨rfl,m⟩|⟨rfl,m⟩
    · exact ⟨_,List.all_eq_true.mp private11 p m,by simp [Roster]⟩
    · exact ⟨_,List.all_eq_true.mp private12 p m,by simp [Roster]⟩
  obtain ⟨ps,h,k⟩ := h
  simp only [privateTest,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,
    List.contains_iff_mem,Bool.not_eq_true',← Bool.not_eq_true,accepts_iff,and_assoc] at h
  obtain ⟨x,y,d,fw,bw⟩ := h
  refine ⟨hp.imp And.left And.left,⟨x,y,d⟩,?_⟩
  intro q hq f
  apply Classical.byContradiction
  intro ne
  have mem : q ∈ ps.filter (· != p) := List.mem_filter.mpr ⟨k q hq,bne_iff_ne.mpr ne⟩
  rcases f with f|⟨e,f⟩
  · exact fw ⟨q,mem,f⟩
  · exact (bw.resolve_left (fun a => a e)) ⟨q,mem,f⟩

theorem seed_fits (p : Pattern) : Fits p (seed p) := by
  obtain ⟨g,t⟩ := p
  induction t generalizing g with
  | nil => exact .empty _
  | cons a t ih => exact .mark _ (ih a.2)

theorem single {p bs} (h : Matches [p] bs) : Fits p bs := by
  simpa [Matches] using h

theorem unique {z p} (hp : Roster z p) {w : List Nat} (l : w.head? = some 1)
    (t : w.getLast? = some z) (odd : w.length % 2 = 1) (src : sources false w = seed p)
    {r q} (hq : Roster r q) (h : Reads r q w) : r = z ∧ q = p := by
  obtain ⟨_,_,k⟩ := private_spec hp
  rcases h with h|h
  · obtain ⟨_,e,f⟩ := h.trace
    have a := Option.some.inj (e.symm.trans t)
    subst r
    rw [src] at f
    exact ⟨rfl,k q hq (.inl (single f))⟩
  · obtain ⟨a,e,f⟩ := h.trace
    simp only [List.head?_reverse,t,Option.some.injEq] at a
    simp only [List.getLast?_reverse,l,Option.some.injEq] at e
    subst r
    subst z
    rw [odd_sources_reverse odd,src] at f
    exact ⟨rfl,k q hq (.inr ⟨rfl,single f⟩)⟩

variable {v : Window} {jump : Nat → Nat → Nat} {ns : Array Node}

theorem reflect_live {w} (h : Live jump w) : Live jump w.reverse :=
  ⟨fun x m => h.1 x (by simpa using m),h.2.2,by simpa using h.2.1⟩

theorem live_shape (hv : Faithful v jump) (upper : verify v ns 3170) {w} (h : Live jump w) :
    Shape w := verified hv upper h.1 h.2.1

theorem live_cases (hv : Faithful v jump) (upper : verify v ns 3170) {w} (h : Live jump w) :
    Mixed 1 1 w ∨ (Mixed 1 2 w ∧ ¬ Matches extra12 (sources false w)) ∨
      (Mixed 2 1 w ∧ ¬ Matches extra12 (sources false w).reverse) := by
  rcases live_shape hv upper h with a|a|a
  · exact .inl a
  · exact .inr (.inl a)
  · have k := necessity (live_shape hv upper (reflect_live h)) a.reflect.left a.reflect.right
    rw [odd_sources_reverse a.odd] at k
    exact .inr (.inr ⟨a,k.2.2.resolve_left (by decide)⟩)

def Image (a z : Nat) (bs : List Bool) :=
  (a = 1 ∧ (z = 1 ∨ z = 2) ∧ Allowed z bs) ∨ (a = 2 ∧ z = 1 ∧ Allowed 2 bs.reverse)

theorem all_endpoints (hv : Faithful v jump) (ok : check v) (upper : verify v ns 3170)
    (a z : Nat) (bs : List Bool) (N : Nat) :
    (∃ w, Live jump w ∧ N ≤ w.length ∧ w.head? = some a ∧ w.getLast? = some z ∧
      sources false w = bs) ↔ Image a z bs := by
  constructor
  · rintro ⟨w,h,_,l,r,rfl⟩
    rcases live_cases hv upper h with m|⟨m,k⟩|⟨m,k⟩
    · have e := Option.some.inj (r.symm.trans m.right)
      exact .inl ⟨Option.some.inj (l.symm.trans m.left),.inl e,m.x,m.y,.inl e⟩
    · exact .inl ⟨Option.some.inj (l.symm.trans m.left),.inr (Option.some.inj (r.symm.trans m.right)),
        m.x,m.y,.inr k⟩
    · exact .inr ⟨Option.some.inj (l.symm.trans m.left),Option.some.inj (r.symm.trans m.right),
        by simpa using m.x,by simpa using m.y,.inr k⟩
  · rintro (⟨rfl,hz,k⟩|⟨rfl,rfl,k⟩)
    · exact ⟨_, (exact_lift hv ok hz N _).mpr k, by rw [size]; omega,
        (endpoints _ _ _).1,(endpoints _ _ _).2,decode hz _ _⟩
    · have e := endpoints N 2 bs.reverse
      refine ⟨_,reflect_live ((exact_lift hv ok (.inr rfl) N _).mpr k),
        by rw [List.length_reverse,size]; omega, by simpa using e.2,by simpa using e.1,?_⟩
      rw [odd_sources_reverse (by rw [size]; omega),decode (.inr rfl),List.reverse_reverse]

theorem covered (hv : Faithful v jump) (upper : verify v ns 3170)
    {select : Nat → Pattern → Prop} (all : ∀ z p, Roster z p → select z p)
    {w} (h : Live jump w) : CoveredBy select w := by
  have split {u} (r : Handled u) : ∃ z p, Roster z p ∧ Product [p] 1 z u := by
    rcases r with ⟨p,m,k⟩|⟨p,m,k⟩
    · exact ⟨1,p,.inl ⟨rfl,m⟩,p,List.mem_cons_self,k⟩
    · exact ⟨2,p,.inr ⟨rfl,m⟩,p,List.mem_cons_self,k⟩
  rcases reduce (live_shape hv upper h) (live_shape hv upper (reflect_live h)) with r|r
  · obtain ⟨z,p,m,k⟩ := split r
    exact ⟨z,p,m,all z p m,.inl k⟩
  · obtain ⟨z,p,m,k⟩ := split r
    exact ⟨z,p,m,all z p m,.inr k⟩

def Exclusive (jump : Nat → Nat → Nat) (z : Nat) (p : Pattern) (w : List Nat) :=
  Live jump w ∧ Reads z p w ∧ ∀ r q, Roster r q → Reads r q w → r = z ∧ q = p

theorem exclusive (hv : Faithful v jump) (upper : verify v ns 3170) {z p}
    (hp : Roster z p) {w} (h : Live jump w) (l : w.head? = some 1)
    (t : w.getLast? = some z) (odd : w.length % 2 = 1) (src : sources false w = seed p) :
    Exclusive jump z p w := by
  have u := @unique z p hp w l t odd src
  obtain ⟨r,q,m,_,k⟩ := covered hv upper (select := Roster) (fun _ _ a => a) h
  obtain ⟨rfl,rfl⟩ := u m k
  exact ⟨h,k,fun _ _ => u⟩

theorem unbounded (hv : Faithful v jump) (ok : check v) (upper : verify v ns 3170)
    {z p} (hp : Roster z p) (n) : Exclusive jump z p (encode n z (seed p)) := by
  obtain ⟨hz,allow,_⟩ := private_spec hp
  exact exclusive hv upper hp ((exact_lift hv ok hz _ _).mpr allow) (endpoints _ _ _).1
    (endpoints _ _ _).2 (by rw [size]; omega) (decode hz _ _)

theorem tail_iff (hv : Faithful v jump) (ok : check v) (upper : verify v ns 3170)
    (select : Nat → Pattern → Prop) (N : Nat) :
    (∀ w, N ≤ w.length → Live jump w → CoveredBy select w) ↔
    ∀ z p, Roster z p → select z p := by
  refine ⟨?_,fun all _ _ => covered hv upper all⟩
  intro f z p hp
  obtain ⟨h,_,u⟩ := unbounded hv ok upper hp N
  obtain ⟨r,q,m,s,k⟩ := f _ (by rw [size]; omega) h
  obtain ⟨rfl,rfl⟩ := u _ _ m k
  exact s

theorem counts : heads11.Nodup ∧ heads12.Nodup ∧ heads11.length = 12 ∧ heads12.length = 8 := by
  decide +kernel

#print axioms all_endpoints
#print axioms tail_iff
end Residual.Lift
end Audit592.SourceLanguage
