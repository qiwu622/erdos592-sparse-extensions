import BinaryLattice

/-!
把比较列表视为集合。输入可以乱序或重复。证明极小禁集和极大可实现集的
列举既完备又无重，并给出禁集所需比较条数的最优下界。这里不依赖扫描证书。
-/
namespace Audit592.Codes.Binary

abbrev Tests := List Comparison

def SameTests (x y : Tests) : Prop := x ⊆ y ∧ y ⊆ x

def Represents (f : Family) (s : Tests) : Prop := ∃ q ∈ f, SameTests q s

def MinimalObstruction (t : Template) (lo : Nat) (s : Tests) : Prop :=
  s ⊆ t.tests ∧ ¬ Triangle t s lo ∧ ∀ u, u ⊆ s → ¬ Triangle t u lo → s ⊆ u

def MaximalRealizable (t : Template) (lo : Nat) (s : Tests) : Prop :=
  s ⊆ t.tests ∧ Triangle t s lo ∧ ∀ u, u ⊆ t.tests → s ⊆ u → Triangle t u lo → u ⊆ s

/-- 反链条件同时排除不同位置的同一集合。 -/
abbrev Irredundant (f : Family) :=
  f.Pairwise fun a b => ¬ a ⊆ b ∧ ¬ b ⊆ a

abbrev Legal (t : Template) (f : Family) := ∀ q ∈ f, q ⊆ t.tests ∧ q.Nodup

variable {t : Template} {lo : Nat} {f g : Family} {s x y : Tests}

theorem Irredundant.unique (h : Irredundant f) (hx : x ∈ f) (hy : y ∈ f)
    (hxy : x ⊆ y) : x = y := by
  let R : Tests → Tests → Prop := fun a b => a ⊆ b → a = b
  have hr : f.Pairwise R := h.imp fun p sub => (p.1 sub).elim
  have hs : f.Pairwise (flip R) := h.imp fun p sub => (p.2 sub).elim
  exact List.Pairwise.forall_of_forall_of_flip (fun _ _ _ => rfl) hr hs hx hy hxy

theorem Irredundant.nodup (h : Irredundant f) : f.Nodup := by
  apply List.Pairwise.imp _ h
  intro a b p e
  subst b
  exact p.1 (List.Subset.refl _)

theorem Irredundant.representative (h : Irredundant f) (hx : x ∈ f) (hy : y ∈ f)
    (a : SameTests x s) (b : SameTests y s) : x = y := h.unique hx hy (a.1.trans b.2)

theorem minimum_iff (legal : Legal t f) (h : Irredundant f)
    (test : ∀ {u}, u ⊆ t.tests → (Triangle t u lo ↔ ¬ ContainsMin f u)) :
    MinimalObstruction t lo s ↔ Represents f s := by
  constructor
  · rintro ⟨hs,dead,mini⟩
    have hit : ContainsMin f s := Classical.byContradiction fun a => dead ((test hs).mpr a)
    obtain ⟨x,hx,hxs⟩ := hit
    refine ⟨x,hx,hxs,mini x hxs ?_⟩
    exact fun tr => (test (legal x hx).1).mp tr ⟨x,hx,List.Subset.refl x⟩
  · rintro ⟨x,hx,hxs,hsx⟩
    have hs := hsx.trans (legal x hx).1
    refine ⟨hs,fun tr => (test hs).mp tr ⟨x,hx,hxs⟩,?_⟩
    intro u hus dead
    have bound := hus.trans hs
    have hit : ContainsMin f u := Classical.byContradiction fun a => dead ((test bound).mpr a)
    obtain ⟨y,hy,hyu⟩ := hit
    have eq := h.unique hy hx (hyu.trans (hus.trans hsx))
    subst y
    exact hsx.trans hyu

theorem maximum_iff (legal : Legal t g) (h : Irredundant g)
    (test : ∀ {u}, u ⊆ t.tests → (Triangle t u lo ↔ FitsMax g u)) :
    MaximalRealizable t lo s ↔ Represents g s := by
  constructor
  · rintro ⟨hs,tr,maxi⟩
    obtain ⟨x,hx,hsx⟩ := (test hs).mp tr
    have bound := (legal x hx).1
    exact ⟨x,hx,maxi x bound hsx ((test bound).mpr ⟨x,hx,List.Subset.refl x⟩),hsx⟩
  · rintro ⟨x,hx,hxs,hsx⟩
    have hs := hsx.trans (legal x hx).1
    refine ⟨hs,(test hs).mpr ⟨x,hx,hsx⟩,?_⟩
    intro u bound hsu tr
    obtain ⟨y,hy,huy⟩ := (test bound).mp tr
    have eq := h.unique hx hy (hxs.trans (hsu.trans huy))
    subst y
    exact huy.trans hxs

/-- 下界对允许重复的比较列表也成立，上界由无重复的极小禁集取得。 -/
def Optimum (t : Template) (lo k : Nat) : Prop :=
  (∀ u, u ⊆ t.tests → ¬ Triangle t u lo → k ≤ u.length) ∧
  ∃ u, u.Nodup ∧ u.length = k ∧ MinimalObstruction t lo u

abbrev BoundaryData (t : Template) (f g : Family) (a b k : Nat) :=
  t.tests.Nodup ∧ Legal t f ∧ Legal t g ∧ Irredundant f ∧ Irredundant g ∧
  f.length = a ∧ g.length = b ∧ (∀ u ∈ f, k ≤ u.length) ∧ ∃ u ∈ f, u.length = k

structure Extremes (t : Template) (lo : Nat) (f g : Family) (a b k : Nat) : Prop where
  lists : BoundaryData t f g a b k
  minima : ∀ s, MinimalObstruction t lo s ↔ Represents f s
  maxima : ∀ s, MaximalRealizable t lo s ↔ Represents g s
  optimal : Optimum t lo k

theorem extremes_of_test {a b k : Nat} (d : BoundaryData t f g a b k)
    (test : ∀ {u}, u ⊆ t.tests → (Triangle t u lo ↔ ¬ ContainsMin f u))
    (dual : ∀ {u}, u ⊆ t.tests → (FitsMax g u ↔ ¬ ContainsMin f u)) :
    Extremes t lo f g a b k := by
  refine ⟨d,?_,?_,?_⟩
  · exact fun _ => minimum_iff d.2.1 d.2.2.2.1 test
  · exact fun _ => maximum_iff d.2.2.1 d.2.2.2.2.1 (fun sub => (test sub).trans (dual sub).symm)
  obtain ⟨_,legal,_,anti,_,_,_,lb,u,hu,eu⟩ := d
  constructor
  · intro v hv dead
    have hit : ContainsMin f v := Classical.byContradiction fun x => dead ((test hv).mpr x)
    obtain ⟨w,hw,sub⟩ := hit
    exact Nat.le_trans (lb w hw) ((legal w hw).2.length_le_of_subset sub)
  · refine ⟨u,(legal u hu).2,eu,(minimum_iff legal anti test).mpr ?_⟩
    exact ⟨u,hu,List.Subset.refl _,List.Subset.refl _⟩

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem boundary1 : BoundaryData t1 minima1 maxima1 4 8 7 := by decide +kernel
theorem boundary2 : BoundaryData t2 minima2 maxima2 2 4 4 := by decide +kernel
theorem boundary3 : BoundaryData t3 minima3 maxima3 4 6 5 := by decide +kernel
theorem boundary4 : BoundaryData t4 minima4 maxima4 1 0 0 := by decide +kernel

end Audit592.Codes.Binary
#print axioms Audit592.Codes.Binary.extremes_of_test
#print axioms Audit592.Codes.Binary.boundary1
#print axioms Audit592.Codes.Binary.boundary2
#print axioms Audit592.Codes.Binary.boundary3
#print axioms Audit592.Codes.Binary.boundary4
