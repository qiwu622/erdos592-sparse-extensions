import OrdinalFree

/-! 对所有 d≥3 的后继指数 d+1 增加一个坐标。
先取两层递增的内部坐标，最后用枚举号限制右端点。 -/
noncomputable section
open Set Ordinal
open scoped Ordinal
namespace Particion592.Rangos.Anclaje
universe u
variable {a d : O.{u}} {e : ℕ → O.{u}}

def RichFour (f g k r : O.{u} → ℕ) (S : Set O.{u}) :=
  ∀ n, ∃ i > n, ∀ m, ∃ j > m, ∀ l, ∃ t > l,
    ∀ b, ∃ x ∈ S, f x = i ∧ g x = j ∧ k x = t ∧ b < r x

def Quad (f g k r : O.{u} → ℕ) (x y : O.{u}) :=
  f x + g x < f y ∧ f y < k x ∧ k x < f y + g y ∧ r y < r x

theorem quad_hits {f g k r : O.{u} → ℕ} {S : Set O.{u}}
    (asc : Sube f S) (rich : RichFour f g k r S) :
    EdgeOn (· < ·) (Quad f g k r) S := by
  obtain ⟨i,_,hi⟩ := rich 0
  obtain ⟨j,_,hj⟩ := hi 0
  obtain ⟨i',u,hi'⟩ := rich (i+j)
  obtain ⟨t,v,ht⟩ := hj i'
  obtain ⟨j',w,hj'⟩ := hi' t
  obtain ⟨_,_,h⟩ := hj' 0
  obtain ⟨y,hy,fy,gy,_⟩ := h 0
  obtain ⟨x,hx,fx,gx,kx,lt⟩ := ht (r y)
  refine ⟨x,hx,y,hy,?_,?_⟩
  · by_contra! le
    rcases le.eq_or_lt with eq|l
    · subst y
      omega
    have := asc y hy x hx l
    omega
  unfold Quad
  omega

theorem quad_layers (enum : Tiene e (ω^a)) (f g k : O.{u} → ℕ)
    (asc : Sube f (Iio (ω^a))) (pos : 0 < d) (lt : d < a)
    (small : ∀ i, ¬ Alta (· < ·) a (Fibra f (Iio (ω^a)) i))
    (step : ∀ S ⊆ Iio (ω^a), ∀ i, Alta (· < ·) d (Fibra f S i) →
      ∀ m, ∃ j > m, ∀ l, ∃ t > l, ∀ b, ∃ x ∈ S,
        f x = i ∧ g x = j ∧ k x = t ∧ b < indice e x) :
    ForwardLayers a := by
  refine ⟨d,Quad f g k (indice e),f,⟨pos,lt,?_,fun x y xy hy => asc x (xy.trans hy) y hy xy,
    ?_,?_,?_,?_⟩,?_⟩
  · rintro x y z _ _ _ ⟨_,_,h,_⟩ ⟨_,v,_⟩ ⟨u,_⟩
    exact (h.trans u).asymm v
  · intro n
    have full : Alta (· < ·) a (Iio (ω^a)) := Copia.alta ⟨id,fun _ => id,fun _ _ l _ => l⟩
    exact (full.above Subset.rfl small n).hay
  · rintro x y _ _ eq ⟨u,_⟩
    omega
  · exact fun x _ => ⟨k x,fun _ _ _ z => z.2.1.le⟩
  · intro S sub red
    by_contra! many
    apply red
    apply quad_hits (fun x hx y hy => asc _ (sub hx) _ (sub hy))
    intro n
    obtain ⟨i,hi,h⟩ := many n
    exact ⟨i,hi,step S sub i h⟩
  intro x _
  apply ((Finset.range (indice e x)).finite_toSet.image e).subset
  rintro y ⟨_,hy,c⟩
  exact ⟨indice e y,Finset.mem_range.mpr c.2.2.2,igual enum hy⟩

theorem quad_successor (p : 2 ≤ a) (enum : Tiene e (ω^(a+1+1))) :
    ForwardLayers (a+1+1) := by
  have pa := (zero_lt_two : (0:O.{u}) < 2).trans_le p
  have ac (x) (hx : x ∈ Iio (ω^(a+1+1))) : x/(ω^(a+1))<ω := by
    simpa using (cociente (a+1) (b:=1) hx)
  let f := fun x => natural (x/(ω^(a+1)))
  let v := fun x => x%(ω^(a+1))
  let g := fun x => natural (v x/(ω^a))
  let k := fun x => tramo e (ω^a) (v x%(ω^a))
  have asc : Sube f (Iio (ω^(a+1+1))) := by
    intro x hx y hy t
    apply Nat.cast_le (α:=O.{u}) |>.mp
    have h := Ordinal.div_le_left t.le (ω^(a+1))
    rw [natural_eq (ac x hx),natural_eq (ac y hy)] at h
    exact h
  apply quad_layers enum f g k asc (add_pos_of_right zero_lt_one a) (lt_add_of_pos_right _ zero_lt_one)
  · intro i
    apply fibras (d:=(i:O.{u})) zero_lt_one _ (by rw [opow_one];exact natCast_lt_omega0 _)
    intro x hx
    exact ((natural_eq (ac x hx.1)).trans (congrArg (fun l : ℕ => (l:O.{u})) hx.2)).le
  intro S inc i t
  let U := Fibra f S i
  have sv : Creciente (· < ·) U v := by
    intro x hx y hy lt
    exact resto lt ((natural_eq (ac x (inc hx.1))).trans
      ((congrArg (fun l : ℕ => (l:O.{u})) (hx.2.trans hy.2.symm)).trans
        (natural_eq (ac y (inc hy.1))).symm))
  have eq (x) : v x/ω^a = (g x : O.{u}) := by
    apply natural_eq
    simpa using (cociente a (b:=1) (x:=v x) (mod_lt _ (opow_pos _ omega0_pos).ne'))
  have sg : Sube g U := by
    intro x hx y hy lt
    apply Nat.cast_le (α:=O.{u}) |>.mp
    rw [← eq,← eq]
    exact Ordinal.div_le_left (sv _ hx _ hy lt).le _
  have same {j} {x y} (hx : x ∈ Fibra g U j) (hy : y ∈ Fibra g U j) :
      v x/ω^a = v y/ω^a := by rw [eq,eq,hx.2,hy.2]
  have low : ∀ j, ¬ Alta (· < ·) (a+1) (Fibra g U j) := by
    intro j u
    have le := u.cota (fun x => v x%ω^a) (ω^a)
      (fun _ _ => mod_lt _ (opow_pos _ omega0_pos).ne')
      (fun _ hx _ hy lt => resto (sv _ hx.1 _ hy.1 lt) (same hx hy))
    exact ((opow_lt_opow_iff_right one_lt_omega0).mpr (lt_add_of_pos_right a zero_lt_one)).not_ge le
  intro n
  obtain ⟨j,hj,w⟩ := grande t low sg (b:=a) le_rfl n
  let V := Fibra g U j
  have sk : Creciente (· < ·) V (fun x => v x%ω^a) :=
    fun _ hx _ hy lt => resto (sv _ hx.1 _ hy.1 lt) (same hx hy)
  have en : Tiene e (ω^a) := cabe (cabe enum)
  have sub : Sube k V := fun _ hx _ hy z =>
    tramo_le en (sk _ hx _ hy z).le (mod_lt _ (opow_pos _ omega0_pos).ne')
  have cut (x) : v x%ω^a ≤ e (k x) ∧ e (k x) < ω^a :=
    numTramo en (mod_lt _ (opow_pos _ omega0_pos).ne')
  have low' : ∀ l, ¬ Alta (· < ·) a (Fibra k V l) := by
    intro l u
    obtain ⟨x,_,r⟩ := u.hay
    refine no_cabe (fun y => v y%ω^a)
      (fun _ hy _ hz => sk _ hy.1 _ hz.1) pa (cut x).2 ?_ u
    intro y hy
    rw [r,← hy.2]
    exact (cut y).1
  refine ⟨j,hj,?_⟩
  intro l
  obtain ⟨m,hm,u⟩ := grande w low' sub (b:=1) (by rwa [one_add_one_eq_two]) l
  refine ⟨m,hm,?_⟩
  intro b
  obtain ⟨x,hx,r⟩ := ilimitado u enum (fun _ hy => inc hy.1.1.1) b
  exact ⟨x,hx.1.1.1,hx.1.1.2,hx.1.2,hx.2,r⟩

end Particion592.Rangos.Anclaje
#print axioms Particion592.Rangos.Anclaje.quad_successor
