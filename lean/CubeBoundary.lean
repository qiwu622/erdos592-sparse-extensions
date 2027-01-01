import CubeCountable
import QuadPair
import OrdinalFinite

/-! 从有限交到不相交的分界。 -/
noncomputable section
open Set Ordinal Cardinal Particion592.Rangos Particion592.Rangos.Anclaje
open scoped Ordinal Cardinal
namespace Particion592.Modelos.Cube
universe u

theorem no_apart {C D : O.{u} → O.{u} → Prop} (c : BadAt 3 C) (d : BadAt 3 D) :
    ∃ x y, x < y ∧ y < height ∧ C x y ∧ D x y := by
  let G := fun i : Bool => if i then C else D
  have b : ∀ i, BadAt 3 (G i) := by
    intro i
    cases i
    · exact d
    exact c
  obtain ⟨x,y,_,xy,hy,h⟩ := tail_hit (meet_bad b (F:=Finset.univ) Finset.univ_nonempty) 0
  exact ⟨x,y,xy,hy,h true (Finset.mem_univ _),h false (Finset.mem_univ _)⟩

theorem apart_split (n : ℕ) (hn : 3 ≤ n) :
    (∃ C D : O.{u} → O.{u} → Prop, BadAt n C ∧ BadAt n D ∧
      ∀ x y, x < y → y < ω^(n:O.{u}) → C x y → D x y → False) ↔ 4 ≤ n := by
  constructor
  · rintro ⟨C,D,c,d,v⟩
    by_contra! lt
    have eq : (n:O.{u}) = 3 := by exact_mod_cast (show n = 3 by omega)
    rw [eq] at c d v
    obtain ⟨x,y,xy,hy,a,z⟩ := no_apart c d
    rw [height_eq] at hy
    exact v _ _ xy hy a z
  intro h
  have num : (n:O.{u}).card ≤ ℵ₀ :=
    (Ordinal.card_le_card (natCast_lt_omega0 n).le).trans card_omega0.le
  obtain ⟨e,he⟩ := count_power num
  let m := n-2
  have eq : (n:O.{u}) = (m:O.{u}) + 1 + 1 := by
    exact_mod_cast (show n = m+1+1 by unfold m; omega)
  rw [eq] at he ⊢
  obtain ⟨C,D,c,d,_,_,p⟩ := pair_successor (by exact_mod_cast (show 2 ≤ m by unfold m; omega)) (e:=e) he
  exact ⟨C,D,c,d,fun x y _ _ => p x y⟩

end Particion592.Modelos.Cube
#print axioms Particion592.Modelos.Cube.no_apart
#print axioms Particion592.Modelos.Cube.apart_split
