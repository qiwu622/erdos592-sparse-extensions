import BudgetScales
import BudgetRankJobs

/-!
后继指数正向。每个格子可以有自己的预算上界。各行的格号子序列独立选取，
第 j 个选中格子承载共同的目标秩 h j。
-/
noncomputable section
open Set Ordinal Cardinal Particion592.Rangos.Anclaje
open scoped Ordinal Cardinal
namespace Particion592.Rangos.BudgetRows.Slices
universe u
variable {a : O.{u}} {s : Slices a} {g : O.{u} → ℕ}

theorem red (num : (a+1).card ≤ ℵ₀) (pos : 1 < a) (grid : s.Grid g) :
    Independent592.BudgetRamsey (ω^(a+1)) g := by
  classical
  by_contra bad
  obtain ⟨C,⟨tri,hit⟩,cap⟩ := (Independent592.budget_edges_iff _ _).mp bad
  obtain ⟨e,enum⟩ := count_power num
  have small : a.card ≤ ℵ₀ := (Ordinal.card_le_card (show a ≤ a+1 from le_self_add)).trans num
  obtain ⟨h,range,cof⟩ := scales small pos
  obtain ⟨r,up,good⟩ := select_seq (P:=fun _ i => s.good g i) (fun _ => grid)
  have pick (i : ℕ) : ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ j, ∃ d : ℕ,
      Alta (· < ·) (h j) {x | x ∈ s.cell (r i) (t j) ∧ g x ≤ d} :=
    select_seq (fun j => good i _ (range j).2)
  choose t grow low using pick
  have get (i j : ℕ) : ∃ A ⊆ s.cell (r i) (t i j), Alta (· < ·) (h j) A ∧
      ¬ EdgeOn (· < ·) C A ∧ ∃ d, ∀ x ∈ A, g x ≤ d := by
    obtain ⟨d,b⟩ := low i j
    obtain ⟨A,p,q,z⟩ := cap.red num (fun _ m => m.1.1.1) b (fun _ m => m.2)
    exact ⟨A,fun _ m => (p m).1,q,z,d,fun _ m => (p m).2⟩
  choose A sub high free bound using get
  have into i j x (hx : x ∈ A i j) : x < ω^(a+1) := (sub i j hx).1.1
  have rowAt i j x (hx : x ∈ A i j) : s.row x = r i := (sub i j hx).1.2
  have partAt i j x (hx : x ∈ A i j) : s.part x = t i j := (sub i j hx).2
  let E (x y : O.{u}) := x < y ∧ y < ω^(a+1) ∧ C x y
  have late (i j k l : ℕ) (q : k < i ∨ (i = k ∧ l ≤ j)) :
      BudgetFusion.Clear E (A i j) (A k l) := by
    rintro x hx y hy ⟨xy,_,c⟩
    rcases q with lt | ⟨rfl,le⟩
    · have u := s.mono x (into _ _ _ hx) y (into _ _ _ hy) xy
      rw [rowAt _ _ _ hx,rowAt _ _ _ hy] at u
      exact (up lt).not_ge u
    rcases le.eq_or_lt with rfl|lt
    · exact free _ _ ⟨x,hx,y,hy,xy,c⟩
    have u := s.withinRow (r i) x (sub i j hx).1 y (sub i l hy).1 xy
    rw [partAt _ _ _ hx,partAt _ _ _ hy] at u
    exact (grow i lt).not_ge u
  let aTab : BudgetFusion.Table O.{u} := {
    E := E
    code := name (ω^(a+1)) e
    unique := fun _ _ _ m => unique_name enum m.2.1
    tri := fun x y z p q v => tri x y z p.1 v.1 v.2.1 p.2.2 q.2.2 v.2.2
    A := fun i j x => x ∈ A i j
    P := fun j S => Alta (· < ·) (h j) S
    apart := by
      intro i j k l x u w
      have eq := up.injective ((rowAt _ _ _ u).symm.trans (rowAt _ _ _ w))
      subst k
      exact ⟨rfl,(grow i).injective ((partAt _ _ _ u).symm.trans (partAt _ _ _ w))⟩
    order := late
    full := high
    cap := by
      intro i j
      obtain ⟨d,v⟩ := bound i j
      refine ⟨d,?_⟩
      intro x hx
      obtain ⟨L,l,m⟩ := cap x (into i j x hx)
      exact ⟨L.toList,by rw [Finset.length_toList]; exact l.trans (v _ hx),
        fun y hy => Finset.mem_toList.mpr (m y hy.1 hy.2.1 hy.2.2)⟩
    nonempty := fun _ _ u => u.hay
    divide := by
      intro j S u m f b
      obtain ⟨k,hk,tall⟩ := u.pocos_colores f (m+1) (fun x hx => Nat.lt_succ_of_le (b x hx))
      exact ⟨_,fun _ w => w.1,tall,k,Nat.le_of_lt_succ hk,fun _ w => w.2⟩
    jobs := fun i j _ p q => jobs (range j).1 q
      (fun _ hx _ _ => unique_name enum (into i j _ (p _ hx)))
  }
  obtain ⟨W,no,win⟩ := aTab.fuse
  let U : Set O.{u} := {x | x < ω^(a+1) ∧ W x}
  have total : Alta (· < ·) (a+1) U := by
    apply high_from_tail (S:=U) ((zero_lt_one.trans pos).trans_le (show a ≤ a+1 from le_self_add)) s.row
      (fun _ hx _ hy => s.mono _ hx.1 _ hy.1)
    intro b hb n
    obtain ⟨i,l,ok⟩ := win (n+1)
    refine ⟨r i,l.trans (up.id_le i),Alta.bajar ?_ (b:=b)
      (by rw [← Order.succ_eq_add_one] at hb; exact Order.le_of_lt_succ hb : b ≤ a)⟩
    apply high_from_tail (S:=Fibra s.row U (r i)) (zero_lt_one.trans pos) s.part
      (fun _ hx _ hy => s.withinRow _ _ ⟨hx.1.1,hx.2⟩ _ ⟨hy.1.1,hy.2⟩)
    intro z hz k
    obtain ⟨j₀,hj⟩ := cof z hz
    obtain ⟨j,p,T,u,v,w⟩ := ok (max (k+1) j₀)
    refine ⟨t i j,((le_max_left _ _).trans p).trans ((grow i).id_le j),?_⟩
    have big : Alta (· < ·) (h j) T := w
    exact (big.bajar (hj j ((le_max_right _ _).trans p))).subir fun x hx =>
      ⟨⟨⟨into i j x (u x hx),v x hx⟩,rowAt i j x (u x hx)⟩,partAt i j x (u x hx)⟩
  obtain ⟨x,hx,y,hy,xy,c⟩ := hit U (fun _ hx => hx.1) total
  exact no x hx.2 y hy.2 ⟨xy,hy.1,c⟩
end Particion592.Rangos.BudgetRows.Slices
#print axioms Particion592.Rangos.BudgetRows.Slices.red
