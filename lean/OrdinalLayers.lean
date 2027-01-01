import OrdinalSpectrum

/-! 以自然数给凸块编号。每个点只与有限多个后块有蓝边，每个红集只有有限多块达到同一个阈值。
这两项的量词顺序不同。满序型副本可以同时保留全部条件及同一个阈值。 -/
noncomputable section
open Set Ordinal
open scoped Ordinal
namespace Particion592.Rangos
universe w

structure Inside (α : O.{w}) (e : O.{w} → O.{w}) : Prop where
  mem : ∀ i < α, e i < α
  inc : ∀ i j, i < j → j < α → e i < e j

structure Layers (a b : O.{w}) (C : O.{w} → O.{w} → Prop) (h : O.{w} → ℕ) : Prop where
  pos : 0 < b
  small : b < a
  tri : TriangleFreeAt (ω^a) C
  mono : ∀ x y, x < y → y < ω^a → h x ≤ h y
  escape : ∀ N : ℕ, ∃ x < ω^a, N < h x
  diff : ∀ x y, x < y → y < ω^a → h x = h y → ¬ C x y
  ceiling : ∀ x < ω^a, ∃ N : ℕ, ∀ y, x < y → y < ω^a → C x y → h y ≤ N
  few : ∀ U ⊆ Iio (ω^a), ¬ EdgeOn (· < ·) C U →
    ∃ N : ℕ, ∀ j > N, ¬ Alta (· < ·) b (Fibra h U j)

def Layered (a : O.{w}) := ∃ b C h, Layers a b C h

def RedWindow (α : O.{w}) (C : O.{w} → O.{w} → Prop) (t : O.{w}) :=
  ∀ l < α, ∃ i ≥ l, i+t < α ∧ ¬ EdgeOn (· < ·) C (Ico i (i+t))

def PersistentWindow (α : O.{w}) (C : O.{w} → O.{w} → Prop) (t : O.{w}) :=
  ∀ e, Inside α e → RedWindow α (fun x y => C (e x) (e y)) t

variable {a b α : O.{w}} {C : O.{w} → O.{w} → Prop} {h : O.{w} → ℕ}
variable {e : O.{w} → O.{w}} {U : Set O.{w}}

theorem Inside.identity (α : O.{w}) : Inside α id := ⟨fun _ => id,fun _ _ ij _ => ij⟩

theorem Inside.above (p : Inside (ω^a) e) {x} (hx : x < ω^a) :
    ∃ j < ω^a, x ≤ e j := by
  by_contra! bad
  have full : Alta (· < ·) a (Iio (ω^a)) := Copia.alta ⟨id,fun _ => id,fun _ _ lt _ => lt⟩
  exact hx.not_ge (full.cota e x bad (fun i _ j hj lt => p.inc i j lt hj))

theorem Layers.pull (s : Layers a b C h) (p : Inside (ω^a) e) :
    Layers a b (fun i j => C (e i) (e j)) (h ∘ e) := by
  refine ⟨s.pos,s.small,?_,?_,?_,?_,?_,?_⟩
  · intro x y z xy yz hz
    exact s.tri _ _ _ (p.inc x y xy (yz.trans hz)) (p.inc y z yz hz) (p.mem z hz)
  · intro i j ij hj
    exact s.mono _ _ (p.inc i j ij hj) (p.mem j hj)
  · intro n
    obtain ⟨x,hx,k⟩ := s.escape n
    obtain ⟨i,hi,le⟩ := p.above hx
    refine ⟨i,hi,k.trans_le ?_⟩
    rcases le.eq_or_lt with eq | lt
    · exact (congrArg h eq).le
    exact s.mono _ _ lt (p.mem _ hi)
  · intro i j ij hj
    exact s.diff _ _ (p.inc i j ij hj) (p.mem j hj)
  · intro x hx
    obtain ⟨n,k⟩ := s.ceiling _ (p.mem x hx)
    exact ⟨n,fun y xy hy => k _ (p.inc x y xy hy) (p.mem y hy)⟩
  · intro U inc red
    have sub : e '' U ⊆ Iio (ω^a) := by
      rintro _ ⟨i,hi,rfl⟩
      exact p.mem _ (inc hi)
    have clean : ¬ EdgeOn (· < ·) C (e '' U) := by
      rintro ⟨_,⟨i,hi,rfl⟩,_,⟨j,hj,rfl⟩,lt,edge⟩
      rcases lt_trichotomy i j with ij | eq | ji
      · exact red ⟨i,hi,j,hj,ij,edge⟩
      · exact lt.ne (congrArg e eq)
      exact lt.asymm (p.inc _ _ ji (inc hi))
    obtain ⟨N,low⟩ := s.few _ sub clean
    refine ⟨N,?_⟩
    intro j hj high
    apply low j hj
    apply (high.imagen (s := (· < ·)) e (fun x _ y hy xy => p.inc x y xy (inc hy.1))).subir
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨⟨i,hi.1,rfl⟩,hi.2⟩

theorem Layers.tail (s : Layers a b C h) (inc : U ⊆ Iio (ω^a))
    (red : ¬ EdgeOn (· < ·) C U) : ∃ i < ω^a, ¬ Copia (· < ·) (U ∩ Ici i) (ω^b+1) := by
  obtain ⟨n,bound⟩ := s.few U inc red
  exact bounded_tail s.mono inc bound (s.escape n)

theorem Layers.hit (s : Layers a b C h) (inc : U ⊆ Iio (ω^a))
    (big : Alta (· < ·) a U) : EdgeOn (· < ·) C U := by
  by_contra red
  obtain ⟨i,hi,low⟩ := s.tail inc red
  obtain ⟨g,mem,ord⟩ := ordinal_rank_iff.mp (tail_full big hi)
  have le : ω^b+1 ≤ ω^a := by
    rw [← Order.succ_eq_add_one]
    exact Order.succ_le_of_lt ((opow_lt_opow_iff_right one_lt_omega0).mpr s.small)
  exact low ⟨g,fun j hj => mem j (hj.trans_le le),fun j k jk hk => ord j k jk (hk.trans_le le)⟩

theorem Layered.falla (s : Layered a) : Falla (ω^a) := by
  obtain ⟨_,C,_,k⟩ := s
  exact (failure_iff_rank _).mpr ⟨C,k.tri,fun _ => k.hit⟩

theorem Limite.gap (ha : Limite a) (i) (hi : i < a) : i+1 < a := by
  have le : i+1 ≤ a := by rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt hi
  exact lt_of_le_of_ne le (fun e => ha.2 ⟨i,e.symm⟩)

theorem Layers.limit_windows (s : Layers a b C h) (ha : Limite a) {t} (ht : t < ω^a) :
    PersistentWindow (ω^a) C t := by
  intro e p l hl
  have k := s.pull p
  exact red_interval ha.gap (s.pos.trans s.small) k.mono k.diff hl ht

theorem Layered.spectrum (s : Layered a) (ha : Limite a) : Spectrum a := by
  obtain ⟨b,C,h,k⟩ := s
  exact ⟨C,k.tri,fun l hl _ ht => k.limit_windows ha ht id (.identity _) l hl,
    b,k.pos,ha.gap b k.small,fun _ => k.tail⟩

theorem Layers.after (s : Layers a b C h) {x} (hx : x < ω^a) :
    ∃ z < ω^a, x < z ∧ ∀ y, z ≤ y → y < ω^a → ¬ C x y := by
  obtain ⟨N,cap⟩ := s.ceiling x hx
  obtain ⟨z,hz,lt⟩ := s.escape (max N (h x))
  have xz : x < z := by
    by_contra! le
    rcases le.eq_or_lt with eq | less
    · exact (not_le_of_gt lt) ((congrArg h eq).le.trans (le_max_right _ _))
    exact lt.not_ge ((s.mono z x less hx).trans (le_max_right _ _))
  refine ⟨z,hz,xz,?_⟩
  intro y zy hy edge
  have le : h z ≤ h y := by
    rcases zy.eq_or_lt with eq | less
    · exact (congrArg h eq).le
    exact s.mono _ _ less hy
  exact lt.not_ge ((le.trans (cap y (xz.trans_le zy) hy edge)).trans (le_max_left _ _))

end Particion592.Rangos
#print axioms Particion592.Rangos.Layers.pull
#print axioms Particion592.Rangos.Layers.limit_windows
#print axioms Particion592.Rangos.Layers.after
#print axioms Particion592.Rangos.Layered.falla
