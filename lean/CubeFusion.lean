import CubeTail
import CubeMeet

/-! 可数多个坏染色在一个副本上按块逐步稳定。 -/
noncomputable section
open Set Ordinal Particion592.Rangos
open scoped Ordinal
namespace Particion592.Modelos.Cube
universe u

def Thins (s t : ℕ → ℕ) := ∃ r, StrictMono r ∧ t = s ∘ r

theorem Thins.trans {s t u} (h : Thins s t) (k : Thins t u) : Thins s u := by
  obtain ⟨r,hr,rfl⟩ := h
  obtain ⟨p,hp,rfl⟩ := k
  exact ⟨r ∘ p,hr.comp hp,rfl⟩

theorem diagonal (s : ℕ → ℕ → ℕ) (mono : ∀ n, StrictMono (s n))
    (step : ∀ n, Thins (s n) (s (n+1))) :
    StrictMono (fun n => s n n) ∧ ∀ i n, i ≤ n → ∃ j, s n n = s i j := by
  constructor
  · apply strictMono_nat_of_lt_succ
    intro n
    obtain ⟨r,h,e⟩ := step n
    change s n n < s (n+1) (n+1)
    rw [e]
    exact mono n (lt_of_lt_of_le (Nat.lt_succ_self n) (h.id_le _))
  intro i n le
  have k : Thins (s i) (s n) := by
    induction le with
    | refl => exact ⟨id,strictMono_id,rfl⟩
    | step _ ih => exact ih.trans (step _)
  obtain ⟨r,_,e⟩ := k
  exact ⟨r n,congrFun e n⟩

theorem fusion {V : Type*} (v : ℕ → ℕ → ℕ → V) (G : ℕ → V → V → Prop)
    (tri : ∀ i x y z, G i x y → G i x z → G i y z → False) :
    ∃ t, StrictMono t ∧ ∀ i, ∃ p, TailSix v (G i) t p i := by
  have get (i : ℕ) (s : ℕ → ℕ) :
      ∃ r, StrictMono r ∧ ∃ p, RegularSix v (G i) (s ∘ r) p :=
    normalize (fun a b c => v (s a) (s b) (s c)) (tri i)
  choose r hr reg using get
  let s : ℕ → ℕ → ℕ := Nat.rec (r 0 id) (fun i t => t ∘ r (i+1) t)
  have mono (i) : StrictMono (s i) := by
    induction i with
    | zero => exact hr 0 id
    | succ i ih => exact ih.comp (hr _ (s i))
  have stage (i) : ∃ p, RegularSix v (G i) (s i) p := by
    cases i with
    | zero => exact reg 0 id
    | succ i => exact reg _ (s i)
  obtain ⟨h,sub⟩ := diagonal s mono (fun i => ⟨_,hr (i+1) (s i),rfl⟩)
  refine ⟨_,h,?_⟩
  intro i
  obtain ⟨p,w⟩ := stage i
  refine ⟨p,?_⟩
  intro a b c d e f ia ab bc cd de ef
  obtain ⟨a',ha⟩ := sub i a ia
  obtain ⟨b',hb⟩ := sub i b (by omega)
  obtain ⟨c',hc⟩ := sub i c (by omega)
  obtain ⟨d',hd⟩ := sub i d (by omega)
  obtain ⟨e',he⟩ := sub i e (by omega)
  obtain ⟨f',hf⟩ := sub i f (by omega)
  have lt {j k x y} (jk : j < k) (u : s j j = s i x) (z : s k k = s i y) : x < y :=
    (mono i).lt_iff_lt.mp (u ▸ z ▸ (show s j j < s k k from h jk))
  simp only [ha,hb,hc,hd,he,hf]
  exact w _ _ _ _ _ _ (lt ab ha hb) (lt bc hb hc) (lt cd hc hd) (lt de hd he) (lt ef he hf)

end Particion592.Modelos.Cube
#print axioms Particion592.Modelos.Cube.diagonal
#print axioms Particion592.Modelos.Cube.fusion
