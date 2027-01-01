import CubeCanonical

/-! 每个坏染色都含有同一个诱导满序型副本。 -/
noncomputable section
open Set Ordinal Cardinal Particion592.Rangos
open scoped Ordinal Cardinal
namespace Particion592.Modelos.Cube
universe u
variable {C : O.{u} → O.{u} → Prop}

def Standard (x y : O.{u}) :=
  Cross (fst x) (snd x) (thd x) (fst y) (snd y)

def Contains (C T : O.{u} → O.{u} → Prop) :=
  ∃ f, Inside height f ∧ ∀ i j, i < j → j < height → (C (f i) (f j) ↔ T i j)

theorem pull_bad (b : BadAt 3 C) {T} (p : Contains C T) : BadAt 3 T := by
  obtain ⟨f,k,r⟩ := p
  obtain ⟨tri,hit⟩ := b
  unfold BadAt
  rw [← height_eq] at tri hit ⊢
  constructor
  · intro i j l ij jl hl a d e
    exact tri _ _ _ (k.inc i j ij (jl.trans hl)) (k.inc j l jl hl) (k.mem l hl)
      ((r _ _ ij (jl.trans hl)).mpr a) ((r _ _ (ij.trans jl) hl).mpr d) ((r _ _ jl hl).mpr e)
  intro U sub big
  have high := big.imagen (s:=(· < ·)) f (fun _ _ _ hj ij => k.inc _ _ ij (sub hj))
  obtain ⟨_,⟨i,hi,rfl⟩,_,⟨j,hj,rfl⟩,lt,edge⟩ := hit _ (by
    rintro _ ⟨i,hi,rfl⟩
    exact k.mem i (sub hi)) high
  rcases lt_trichotomy i j with ij|eq|ji
  · exact ⟨i,hi,j,hj,ij,(r _ _ ij (sub hj)).mp edge⟩
  · exact (lt.ne (congrArg f eq)).elim
  exact (lt.asymm (k.inc _ _ ji (sub hi))).elim

theorem dichotomy (tri : TriangleFreeAt height C) :
    ∃ p : Prop, Contains C (fun i j => p ∧ Standard i j) := by
  let G := fun x y => x < y ∧ y < height ∧ C x y
  have t : ∀ x y z, G x y → G x z → G y z → False :=
    fun x y z p q r => tri x y z p.1 r.1 r.2.1 p.2.2 q.2.2 r.2.2
  obtain ⟨s,h,p,r⟩ := normal_rows box t
  let f := fun x : O.{u} => box.{u} (s (A (fst x))) (s (B (fst x) (snd x)))
    (s (D (fst x) (snd x) (thd x)))
  have k : Inside height f := ⟨fun _ _ => box_lt _ _ _,
    fun _ _ xy hy => box_order (path_order h (read_order xy hy))⟩
  refine ⟨p,f,k,?_⟩
  intro i j ij hj
  have q := r _ _ _ _ _ _ (read_order ij hj)
  exact ⟨fun c => q.mp ⟨k.inc _ _ ij hj,k.mem _ hj,c⟩,fun u => (q.mpr u).2.2⟩

theorem universal (b : BadAt 3 C) : Contains C Standard := by
  have tr := b.1
  rw [← height_eq] at tr
  obtain ⟨p,r⟩ := dichotomy tr
  have hit := (pull_bad b r).2
  have full : Alta (· < ·) (3:O.{u}) (Iio (ω^(3:O.{u}))) :=
    Copia.alta ⟨id,fun _ => id,fun _ _ l _ => l⟩
  obtain ⟨_,_,_,_,_,hp,_⟩ := hit _ Subset.rfl full
  obtain ⟨f,k,h⟩ := r
  exact ⟨f,k,fun i j ij hj => (h i j ij hj).trans ⟨And.right,fun e => ⟨hp,e⟩⟩⟩

theorem standard_bad : BadAt 3 Standard.{u} := by
  have eq : (3:O.{u}) = 2+1 := by exact_mod_cast (show (3:ℕ) = 2+1 by decide)
  have n : (3:O.{u}).card ≤ ℵ₀ := by
    simp
  obtain ⟨e,he⟩ := count_power n
  rw [eq] at he
  obtain ⟨D,_,s,_⟩ := Anclaje.succ_sparse le_rfl (e:=e) he
  have b := s.bad
  rw [← eq] at b
  exact pull_bad b (universal b)

theorem persistent (b : BadAt 3 C) {e} (he : Inside height e) :
    Contains (fun i j => C (e i) (e j)) Standard :=
  universal (pull_bad b ⟨e,he,fun _ _ _ _ => Iff.rfl⟩)

theorem recurrent_iff (tri : TriangleFreeAt height C) :
    BadAt 3 C ↔ ∀ e, Inside height e → Contains (fun i j => C (e i) (e j)) Standard := by
  refine ⟨fun b _ h => persistent b h,?_⟩
  intro all
  unfold BadAt
  rw [← height_eq]
  refine ⟨tri,?_⟩
  intro U sub big
  obtain ⟨e,mem,ord⟩ := ordinal_rank_iff.mp big
  rw [← height_eq] at mem ord
  have he : Inside height e := ⟨fun i hi => sub (mem i hi),ord⟩
  obtain ⟨g,hg,r⟩ := all e he
  have hit := (standard_bad.{u}).2
  have full : Alta (· < ·) (3:O.{u}) (Iio (ω^(3:O.{u}))) :=
    Copia.alta ⟨id,fun _ => id,fun _ _ l _ => l⟩
  obtain ⟨i,_,j,hj,ij,c⟩ := hit _ Subset.rfl full
  rw [← height_eq] at hj
  have v := hg.inc _ _ ij hj
  have w := hg.mem _ hj
  exact ⟨_,mem _ (v.trans w),_,mem _ w,ord _ _ v w,(r _ _ ij hj).mpr c⟩

end Particion592.Modelos.Cube
#print axioms Particion592.Modelos.Cube.universal
#print axioms Particion592.Modelos.Cube.standard_bad
#print axioms Particion592.Modelos.Cube.recurrent_iff
