import OrdinalEndpoint
import Anclaje

/-! 将稿本 Anclaje 的三坐标构造加强为分层障碍。每个蓝后邻点的块号受限，
且每个点只有有限多个蓝前邻点。 -/
noncomputable section
open Set Ordinal Cardinal
open scoped Ordinal Cardinal
namespace Particion592.Rangos
universe w

def SparseLayers (a b : O.{w}) :=
  ∃ C h, Layers a b C h ∧ FiniteBack (ω^a) C

namespace Anclaje
variable {a b d : O.{w}} {e : ℕ → O.{w}}

theorem anchored (f g : O.{w} → ℕ) (enum : Tiene e (ω^d))
    (hb : 0 < b) (lt : b < d) (asc : Sube f (Iio (ω^d)))
    (small : ∀ i, ¬ Alta (· < ·) d (Fibra f (Iio (ω^d)) i))
    (step : ∀ U ⊆ Iio (ω^d), ∀ i, Alta (· < ·) b (Fibra f U i) →
      ∀ n, ∃ j > n, ∀ k, ∃ x ∈ U, f x = i ∧ g x = j ∧ k < indice e x) :
    SparseLayers d b := by
  let p := fun x => f x + g x
  let C := fun x y => p x < f y ∧ f y < indice e x ∧ indice e x < p y
  refine ⟨C,f,⟨hb,lt,?_,fun x y xy hy => asc _ (xy.trans hy) _ hy xy,?_,?_,?_,?_⟩,?_⟩
  · rintro _ _ _ _ _ _ ⟨_,_,u⟩ ⟨_,v,_⟩ ⟨t,_,_⟩
    exact (lt_irrefl _ (u.trans (t.trans v)))
  · intro n
    have full : Alta (· < ·) d (Iio (ω^d)) := Copia.alta ⟨id,fun _ => id,fun _ _ l _ => l⟩
    exact (full.above Subset.rfl small n).hay
  · rintro x y _ _ eq ⟨u,_⟩
    unfold p at u
    omega
  · exact fun x _ => ⟨indice e x,fun _ _ _ z => z.2.1.le⟩
  · intro U inc red
    by_contra! many
    have rich : Rica f g (indice e) U := by
      intro n
      obtain ⟨i,hi,v⟩ := many n
      exact ⟨i,hi,step U inc i v⟩
    obtain ⟨i,_,hi⟩ := rich 0
    obtain ⟨j,_,hj⟩ := hi 0
    obtain ⟨k,hk,hk'⟩ := rich (i+j)
    obtain ⟨x,hx,r,s,t⟩ := hj k
    obtain ⟨l,hl,hl'⟩ := hk' (indice e x)
    obtain ⟨y,hy,u,v,_⟩ := hl' 0
    apply red
    refine ⟨x,hx,y,hy,?_,by simpa [p,r,s,u] using hk,by rwa [u],?_⟩
    · by_contra! w
      rcases w.eq_or_lt with w|w
      · subst y; omega
      have q := asc _ (inc hy) _ (inc hx) w
      omega
    · unfold p
      omega
  · refine ⟨indice e,?_,fun y _ => ⟨p y,fun _ _ u => u.2.2⟩⟩
    intro i j ij hj eq
    exact ij.ne ((igual enum (ij.trans hj)).symm.trans ((congrArg e eq).trans (igual enum hj)))

/- 以下坐标与单纤维推导取自固定版本 Anclaje。 -/
theorem succ_sparse (p : 2 ≤ a) (enum : Tiene e (ω^(a+1))) :
    SparseLayers (a+1) a := by
  have pa : 0 < a := lt_of_lt_of_le (zero_lt_two : (0:O.{w})<2) p
  have ac (x) (hx : x ∈ Iio (ω^(a+1))) : x/(ω^a)<ω := by
    simpa using (cociente a (b:=1) hx)
  let f := fun x => natural (x/(ω^a))
  let g := fun x => tramo e (ω^a) (x%(ω^a))
  have asc : Sube f (Iio (ω^(a+1))) := by
    intro x hx y hy t
    apply Nat.cast_le (α:=O.{w}) |>.mp
    have h := Ordinal.div_le_left t.le (ω^a)
    rw [natural_eq (ac x hx),natural_eq (ac y hy)] at h
    exact h
  apply anchored f g enum pa (lt_add_of_pos_right _ zero_lt_one) asc
  · intro i
    apply fibras (d:=(i:O.{w})) zero_lt_one _ (by rw [opow_one];exact natCast_lt_omega0 _)
    intro x hx
    exact ((natural_eq (ac x hx.1)).trans (congrArg (fun l : ℕ => (l:O.{w})) hx.2)).le
  intro S inc i t
  let S₁ := Fibra f S i
  have igualF (x y) (hx : x ∈ S₁) (hy : y ∈ S₁) : x/(ω^a) = y/(ω^a) :=
    (natural_eq (ac x (inc hx.1))).trans
      ((congrArg (fun l : ℕ => (l:O.{w})) (hx.2.trans hy.2.symm)).trans
        (natural_eq (ac y (inc hy.1))).symm)
  have creciente : Creciente (· < ·) S₁ (fun x => x%(ω^a)) :=
    fun _ hx _ hy lt => resto lt (igualF _ _ hx hy)
  have sub : Sube g S₁ := fun _ hx _ hy z =>
    tramo_le (cabe enum) (creciente _ hx _ hy z).le (mod_lt _ (opow_pos _ omega0_pos).ne')
  have corte (x) (_hx : x ∈ S₁) : x%(ω^a) ≤ e (g x) ∧ e (g x) < ω^a :=
    numTramo (cabe enum) (mod_lt _ (opow_pos _ omega0_pos).ne')
  have no₁ : ∀ j, ¬ Alta (· < ·) a (Fibra g S₁ j) := by
    intro j u
    obtain ⟨x,hx,k⟩ := u.hay
    refine no_cabe (fun y => y%(ω^a))
      (fun _ hy _ hz => creciente _ hy.1 _ hz.1) pa (corte x hx).2 ?_ u
    intro y hy
    rw [k,← hy.2]
    exact (corte y hy.1).1
  intro n
  obtain ⟨j,hj,w⟩ := grande t no₁ sub (b:=1) (by rwa [one_add_one_eq_two]) n
  refine ⟨j,hj,?_⟩
  intro k
  obtain ⟨x,hx,b⟩ := ilimitado w enum (fun _ hy => inc hy.1.1) k
  exact ⟨x,hx.1.1,hx.1.2,hx.2,b⟩

/- 以下坐标与单纤维推导取自固定版本 Anclaje。 -/
theorem limit_sparse (hb : 2≤b) (ab : 1+b≤a)
    (enum : Tiene e (ω^(a+b))) : SparseLayers (a+b) (a+1) := by
  have pb : 0<b := lt_of_lt_of_le (zero_lt_two : (0:O.{w})<2) hb
  let o := fun x => x/(ω^a)
  let f := fun x => tramo e (ω^b) (o x)
  let g := fun x => indice e (o x)
  have asc : Sube f (Iio (ω^(a+b))) := fun _ _ _ hy lt =>
    tramo_le (superior enum) (Ordinal.div_le_left lt.le _) (cociente a hy)
  have gap : a+1 < a+b := (add_lt_add_iff_left a).mpr
    ((show (1:O.{w}) < 2 from one_lt_two).trans_le hb)
  apply anchored f g enum (add_pos_of_right zero_lt_one _) gap asc
  · intro i u
    obtain ⟨x,hx,rfl⟩ := u.hay
    refine fibras pb ?_ (numTramo (superior enum) (cociente a hx)).2 u
    intro y hy
    change o y ≤ e (f x)
    rw [← hy.2]
    exact (numTramo (superior enum) (cociente a hy.1)).1
  intro S inc i t
  have fr (x) (hx : x ∈ S) : o x ≤ e (f x) ∧ e (f x) < ω^b :=
    numTramo (superior enum) (cociente a (inc hx))
  have gr (x) (hx : x ∈ S) : e (g x)=o x :=
    igual (superior enum) (cociente a (inc hx))
  let S₁ := Fibra f S i
  have no₁ : ∀ j, ¬ Alta (· < ·) (a+1) (Fibra g S₁ j) := by
    intro j u
    have eq (x) (hx : x ∈ Fibra g S₁ j) : o x=e j :=
      (gr x hx.1.1).symm.trans (congrArg e hx.2)
    have l := u.cota (fun x => x%(ω^a)) (ω^a)
      (fun _ _ => mod_lt _ (opow_pos _ omega0_pos).ne')
      (fun _ hx _ hy lt => resto lt ((eq _ hx).trans (eq _ hy).symm))
    exact ((opow_lt_opow_iff_right one_lt_omega0).mpr (lt_add_of_pos_right a zero_lt_one)).not_ge l
  intro n
  have v := borrar t no₁ n
  obtain ⟨x,hx,hxi⟩ := t.hay
  have l : e i < ω^b := hxi ▸ (fr x hx).2
  obtain ⟨j,w⟩ := mucho (v.bajar le_self_add) pb ab (fun y hy => by
    rw [← hy.1.2];exact (fr y hy.1.1).1) l
  obtain ⟨x,u,q⟩ := w.hay
  refine ⟨g x,u.2,?_⟩
  intro k
  obtain ⟨y,hy,l⟩ := ilimitado w enum (fun _ hz => inc hz.1.1.1) k
  exact ⟨y,hy.1.1.1,hy.1.1.2,congrArg (indice e) (hy.2.trans q.symm),l⟩

end Anclaje

theorem successor_exact {a : O.{w}} (ha : 2 ≤ a) (num : Numerable (ω^(a+1))) :
    ∃ C h, Layers (a+1) a C h ∧ FiniteBack (ω^(a+1)) C ∧
      ∀ t, PersistentWindow (ω^(a+1)) C t ↔ t ≤ ω^a+1 := by
  obtain ⟨e,k⟩ := num
  obtain ⟨C,h,s,f⟩ := Anclaje.succ_sparse ha (e := e) k
  exact ⟨C,h,s,f,s.exact_windows f s.pos⟩

end Particion592.Rangos
#print axioms Particion592.Rangos.successor_exact
#print axioms Particion592.Rangos.Anclaje.limit_sparse
