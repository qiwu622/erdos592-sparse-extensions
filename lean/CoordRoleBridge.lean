import CoordRoles
import CoordBridge

/-! 原稿动作表的固定角色判定、逐位最大代表及精确代价。 -/
namespace Audit592.Coord.Roles
open Particion592.Reflejo

variable {w r : List Nat} {s t : Diario} {xs ys : List Move}

def actors (s : Diario) := s.map (fun a => a.1.val)

def Matches (w r : List Nat) (s : Diario) :=
  Ready s ∧ (∀ x y : Actor, x < y → vista x y w s) ∧ actors s = r

def Greatest (w r : List Nat) (s : Diario) :=
  Matches w r s ∧ ∀ t, Matches w r t → Below (erase t) (erase s)

theorem alphabet (hw : Word w) : AlphabetOK w := by
  simpa [Word,AlphabetOK,List.all_eq_true] using hw

theorem actors_eq (s : Diario) : (erase s).map Prod.fst = actors s := by
  simp [erase,actors,Function.comp_def]

theorem erase_inj (e : erase s = erase t) : s = t := by
  induction s generalizing t with
  | nil => simpa [erase] using e.symm
  | cons a s ih =>
    cases t with
    | nil => simp [erase] at e
    | cons b t =>
      change (a.1.val,a.2)::erase s = (b.1.val,b.2)::erase t at e
      obtain ⟨h,g⟩ := List.cons.inj e
      have eq : a = b := Prod.ext (Fin.ext (congrArg Prod.fst h)) (congrArg (fun x : Move => x.2) h)
      rw [eq,ih g]

theorem Below.antisymm (a : Below xs ys) (b : Below ys xs) : xs = ys := by
  induction a with
  | nil => rfl
  | cons h _ ih =>
    cases b with
    | cons k l => rw [Nat.le_antisymm h k,ih l]

theorem Greatest.unique (a : Greatest w r s) (b : Greatest w r t) : s = t :=
  erase_inj ((b.2 _ a.1).antisymm (a.2 _ b.1))

theorem matches_iff (hw : Word w) : Matches w r s ↔
    valid w (erase s) = true ∧ (erase s).map Prod.fst = r := by
  rw [valid_erase,actors_eq]
  exact ⟨fun ⟨a,b,c⟩ => ⟨⟨hw,a,b⟩,c⟩,fun ⟨⟨_,a,b⟩,c⟩ => ⟨a,b,c⟩⟩

theorem lift_solution (hw : Word w) (e : solve w r = some ys) :
    ∃ s, erase s = ys ∧ Greatest w r s := by
  obtain ⟨v,m,a⟩ := solve_spec (alphabet hw) e
  have l := v
  simp only [valid,Bool.and_eq_true] at l
  obtain ⟨s,rfl⟩ := legal_lift l.1.1.1.2
  refine ⟨s,rfl,(matches_iff hw).mpr ⟨v,m⟩,?_⟩
  intro t ht
  exact (matches_iff hw |>.mp ht).elim (a _)

theorem greatest_iff (hw : Word w) : Greatest w r s ↔ solve w r = some (erase s) := by
  constructor
  · intro g
    obtain ⟨v,m⟩ := (matches_iff hw).mp g.1
    obtain ⟨ys,e,-⟩ := normal (alphabet hw) v
    rw [m] at e
    obtain ⟨t,rfl,k⟩ := lift_solution hw e
    rw [g.unique k,e]
  · intro e
    obtain ⟨t,h,k⟩ := lift_solution hw e
    rwa [← erase_inj h]

theorem decide_diary (hw : Word w) :
    (solve w r).isSome = true ↔ ∃ s, Matches w r s := by
  constructor
  · intro h
    cases e : solve w r with
    | none => simp [e] at h
    | some ys =>
      obtain ⟨s,_,g⟩ := lift_solution hw e
      exact ⟨s,g.1⟩
  · rintro ⟨s,h⟩
    exact (exact_roles (alphabet hw)).mpr ⟨_,(matches_iff hw).mp h⟩

theorem Matches.cost (h : Matches w r s) :
    coste w s = 3 * (pad w).length - r.length - 3 := by
  rw [← cost_erase (h.2.1 0 1 (by decide)),Coord.cost,← h.2.2]
  simp [erase,actors]

theorem realize_roles (hw : Word w) (D : Nat) :
    realizable w D ↔ ∃ r, (solve w r).isSome = true ∧
      3 * (pad w).length - r.length - 3 ≤ D := by
  constructor
  · rintro ⟨s,c,a,v,l⟩
    have m : Matches w (actors s) s := ⟨⟨c,a⟩,v,rfl⟩
    exact ⟨_,(decide_diary hw).mpr ⟨_,m⟩,m.cost ▸ l⟩
  · rintro ⟨r,h,l⟩
    obtain ⟨s,m⟩ := (decide_diary hw).mp h
    exact ⟨s,m.1.1,m.1.2,m.2.1,by rw [m.cost]; exact l⟩

#print axioms Greatest.unique
#print axioms greatest_iff
#print axioms decide_diary
#print axioms realize_roles
end Audit592.Coord.Roles
