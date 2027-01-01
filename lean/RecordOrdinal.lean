import RecordColour
import OrdinalFinite

/-!
从局部记录引理得到分层障碍。每个达到阈值的首层只需无界多个
二级纤维达到秩二。不要求存在一个固定的第三级编号。
-/
noncomputable section
open Set Ordinal Particion592.Modelos.Cube
open scoped Ordinal
namespace Particion592.Rangos.Anclaje
universe u
variable {a b d : O.{u}} {e : ℕ → O.{u}} {S : Set O.{u}}

theorem grid_of_two (s : Alta (· < ·) (2:O.{u}) S) :
    RecordGap.Grid (· < ·) S := by
  obtain ⟨v,mem,inc⟩ := ordinal_rank_iff.mp s
  let p := fun i j : ℕ => ω*(i:O.{u})+(j:O.{u})
  have bound (i j : ℕ) : p i j < ω^(2:O.{u}) := by
    rw [← one_add_one_eq_two,opow_add,opow_one]
    exact block_lt i (natCast_lt_omega0 j)
  refine ⟨fun i j => v (p i j),fun i j => mem _ (bound i j),?_,?_⟩
  · intro i j l h
    exact inc _ _ ((add_lt_add_iff_left _).mpr (by exact_mod_cast h :
      (j:O.{u}) < (l:O.{u}))) (bound i l)
  exact fun i k h j l => inc _ _ (next_block h (natCast_lt_omega0 j)) (bound k l)

def Recorded (e : ℕ → O.{u}) (f g : O.{u} → ℕ) :=
  RecordGap.Blue (· < ·) e (indice e) f g

theorem record_layers (enum : Tiene e (ω^a)) (f g : O.{u} → ℕ)
    (asc : Sube f (Iio (ω^a))) (pos : 0 < d) (lt : d < a)
    (small : ∀ i, ¬ Alta (· < ·) a (Fibra f (Iio (ω^a)) i))
    (step : ∀ S ⊆ Iio (ω^a), ∀ i, Alta (· < ·) d (Fibra f S i) →
      ∀ m, ∃ j > m, Alta (· < ·) (2:O.{u}) (Fibra g (Fibra f S i) j)) :
    Layers a d (Recorded e f g) f ∧ FiniteForward (ω^a) (Recorded e f g) := by
  refine ⟨⟨pos,lt,?_,fun x y xy hy => asc x (xy.trans hy) y hy xy,?_,?_,?_,?_⟩,?_⟩
  · exact fun _ _ _ _ _ _ => RecordGap.triangle
  · intro n
    have full : Alta (· < ·) a (Iio (ω^a)) := Copia.alta ⟨id,fun _ => id,fun _ _ z _ => z⟩
    exact (full.above Subset.rfl small n).hay
  · intro x y _ _ eq edge
    exact (RecordGap.layer_lt edge).ne eq
  · intro x _
    refine ⟨RecordGap.stop f g (indice e) x,?_⟩
    intro y _ _ h
    exact le_trans (Nat.le_add_right (f y) (g y))
      (le_trans (Nat.le_add_right _ _) (le_of_lt h.2.1))
  · intro U sub red
    by_contra! many
    apply red
    have rich : RecordGap.Rich (· < ·) f g U := by
      intro n
      obtain ⟨i,hi,q⟩ := many n
      refine ⟨i,hi,?_⟩
      intro m
      obtain ⟨j,hj,h⟩ := step U sub i q m
      exact ⟨j,hj,grid_of_two (h.subir (T:={x | x ∈ U ∧ f x = i ∧ g x = j})
        fun _ hx => ⟨hx.1.1,hx.1.2,hx.2⟩)⟩
    have o : RecordGap.OrderData (fun x y : O.{u} => x < y) :=
      ⟨wellFounded_lt,fun h k => lt_asymm h k,fun h k => h.trans k,lt_trichotomy⟩
    exact RecordGap.hits o rich (fun _ hx _ hy => asc _ (sub hx) _ (sub hy))
      (fun _ hx _ h => enum _ ((le_of_not_gt h).trans_lt (sub hx)))
      (fun _ hx => igual enum (sub hx))
  intro x _
  apply ((Finset.range (RecordGap.stop f g (indice e) x)).finite_toSet.image e).subset
  rintro y ⟨_,hy,c⟩
  exact ⟨indice e y,Finset.mem_range.mpr (RecordGap.index_lt c),igual enum hy⟩

/-- 在商的有界区间内，把原一维纤维结论提高至任给的秩。 -/
theorem many_rank (h : Alta (· < ·) a S) (l : 0<b) (k : d+b≤a)
    {t : O.{u}} (u : ∀ x ∈ S, x/(ω^a) ≤ t) (p : t < ω^b) :
    ∃ j, Alta (· < ·) d (Fibra (fun x => x/(ω^a)) S j) := by
  by_contra! todos
  have z := (h.bajar k).producto (fun x => x/(ω^a)) (s:=(· < ·))
    (fun x y => (lt_asymm x y))
    (fun _ _ _ _ v => (Ordinal.div_le_left v.le _).eq_or_lt) todos
  refine no_cabe id (fun _ _ _ _ v => v) l p ?_ z
  rintro _ ⟨x,hx,rfl⟩
  exact u x hx

theorem record_limit (hb : 2≤b) (ab : 2+b≤a)
    (enum : Tiene e (ω^(a+b))) : ForwardLayers (a+b) := by
  have pb : 0<b := zero_lt_two.trans_le hb
  let o := fun x => x/(ω^a)
  let f := fun x => tramo e (ω^b) (o x)
  let g := fun x => indice e (o x)
  have asc : Sube f (Iio (ω^(a+b))) := fun _ _ _ hy v =>
    tramo_le (superior enum) (Ordinal.div_le_left v.le _) (cociente a hy)
  have gap : a+1 < a+b := (add_lt_add_iff_left a).mpr
    ((show (1:O.{u}) < 2 from one_lt_two).trans_le hb)
  refine ⟨a+1,Recorded e f g,f,record_layers enum f g asc (add_pos_of_right zero_lt_one _) gap ?_ ?_⟩
  · intro i u
    obtain ⟨x,hx,rfl⟩ := u.hay
    refine fibras pb ?_ (numTramo (superior enum) (cociente a hx)).2 u
    intro y hy
    exact (numTramo (superior enum) (cociente a hy.1)).1.trans_eq (congrArg e hy.2)
  intro U inc i high
  have fr (x) (hx : x ∈ U) : o x ≤ e (f x) ∧ e (f x) < ω^b :=
    numTramo (superior enum) (cociente a (inc hx))
  have gr (x) (hx : x ∈ U) : e (g x)=o x :=
    igual (superior enum) (cociente a (inc hx))
  let L := Fibra f U i
  have no : ∀ j, ¬ Alta (· < ·) (a+1) (Fibra g L j) := by
    intro j u
    have eq (x) (hx : x ∈ Fibra g L j) : o x=e j :=
      (gr x hx.1.1).symm.trans (congrArg e hx.2)
    have h := u.cota (fun x => x%(ω^a)) (ω^a)
      (fun _ _ => mod_lt _ (opow_pos _ omega0_pos).ne')
      (fun _ hx _ hy v => resto v ((eq _ hx).trans (eq _ hy).symm))
    exact ((opow_lt_opow_iff_right one_lt_omega0).mpr (lt_add_of_pos_right a zero_lt_one)).not_ge h
  intro n
  have v := borrar high no n
  obtain ⟨x,hx,hxi⟩ := high.hay
  have l : e i < ω^b := hxi ▸ (fr x hx).2
  obtain ⟨j,w⟩ := many_rank (v.bajar le_self_add) pb ab (fun y hy => by
    rw [← hy.1.2];exact (fr y hy.1.1).1) l
  obtain ⟨x,u,q⟩ := w.hay
  exact ⟨g x,u.2,w.subir (fun _ hy => ⟨hy.1.1,congrArg (indice e) (hy.2.trans q.symm)⟩)⟩

end Particion592.Rangos.Anclaje
#print axioms Particion592.Rangos.Anclaje.grid_of_two
#print axioms Particion592.Rangos.Anclaje.record_layers
#print axioms Particion592.Rangos.Anclaje.record_limit
