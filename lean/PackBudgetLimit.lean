import PackExact
import BoundedForward

/-!
若预算只依赖前两个坐标，则任何无三角的预算染色都含满序型红集。
关键在于每个不可成三角的型有一个右标号不在左路中，且超过左路前两个标号。
-/
namespace PackFinite
open PackTriangle
variable {n : Nat} {p : Shape n} {x y : Path n} {G : Graph n}

def Capped (G : Graph n) (g : Path n → Nat) :=
  ∀ x, ∃ L : List (Path n), L.length ≤ g x ∧ ∀ y, G x y → y ∈ L
def BudgetBad (g : Path n → Nat) := ∃ G, Bad G ∧ Capped G g
def Early (g : Path n → Nat) := ∀ x y, (∀ i : Fin n, i.val < 2 → x i = y i) → g x = g y

theorem separates (a : Allowed false p) (h : Fits p x y) :
    ∃ j, (∀ i, x i ≠ y j) ∧ ∀ i : Fin n, i.val < 2 → x i < y j := by
  induction p with
  | @fork n M =>
    rw [Allowed] at a
    rw [Fits] at h
    obtain ⟨ox,oy,d,rfl,f⟩ := h
    apply Classical.byContradiction
    intro no
    apply a.2.1
    have first (j) : x 0 < y j := by
      have z := ordered_reflect oy j 0
      have e : ¬ j < (0 : Fin (n+1)) := Nat.not_lt_zero j.val
      omega
    have later (i : Fin (n+1)) (u : 0 < i.val) (j) : y j < x i := by
      have ne := d i j
      apply Nat.lt_of_not_ge
      intro le
      apply no
      refine ⟨j,fun k => d k j,?_⟩
      intro k t
      have pos : k ≤ i := by change k.val ≤ i.val; omega
      have := ordered_reflect ox i k
      omega
    intro i j k _
    cases i using Fin.cases with
    | zero => exact (mat_lt.mpr (first k)).trans (mat_lt.mpr (first j)).symm
    | succ i =>
      exact ((mat_gt d).mpr (later i.succ (Nat.succ_pos i.val) k)).trans
        ((mat_gt d).mpr (later i.succ (Nat.succ_pos i.val) j)).symm
  | under p ih =>
    rw [Fits] at h
    obtain ⟨j,d,f⟩ := ih a h.2.2.2
    have lt : x 0 < y j.succ := by rw [h.2.2.1]; exact h.2.1 _ _ (Nat.succ_pos _)
    refine ⟨j.succ,?_,?_⟩
    · intro i
      cases i using Fin.cases
      · exact Nat.ne_of_lt lt
      exact d _
    intro i t
    cases i using Fin.cases with
    | zero => exact lt
    | succ i => exact f i (Nat.lt_trans (Nat.lt_succ_self _) t)

def spread (c d i z : Nat) := if z < c then z else if z = c then c + i else z + d
theorem spread_rise {d i} (c) (h : i ≤ d) : Rising (spread c d i) := by
  intro a b t
  unfold spread
  split <;> split <;> repeat' first | omega | split

theorem overloaded {g : Path n → Nat} (early : Early g) (cap : Capped G g)
    (a : Allowed false p) (h : Fits p x y) (solid : Solid G p) : False := by
  obtain ⟨j,d,f⟩ := separates a h
  let D := g x
  let r i := spread (y j) D i
  let z := substPath (r 0) x
  have agree i : substPath (r i) x = z := by
    funext k
    simp [substPath,z,r,spread,d k]
  have eq : g z = D := by
    apply early
    intro i t
    simp [z,substPath,r,spread,f i t]
  obtain ⟨L,l,q⟩ := cap z
  rw [eq] at l
  let u (w : Path n) := w j - y j
  obtain ⟨i,v,no⟩ := BoundedForward.missing (L.map u) (by rwa [List.length_map])
  have e := solid _ _ (h.subst (spread_rise (y j) v))
  change G (substPath (r i) x) (substPath (r i) y) at e
  rw [agree] at e
  exact no (List.mem_map.mpr ⟨_,q _ e,by simp [u,substPath,r,spread]⟩)

theorem Emb.inj {f : Path n → Path n} (h : Emb f) {x y} (e : f x = f y) : x = y := by
  rcases lex_total x y with t|t|t
  · have w := h x y t; rw [e] at w; exact (Lex.irrefl _ w).elim
  · exact t
  have w := h y x t; rw [e] at w; exact (Lex.irrefl _ w).elim

theorem left_inverse {V : Type} (f : V → Nat) (inj : ∀ i j, f i = f j → i = j)
    (v : V) : ∃ g : Nat → V, ∀ x, g (f x) = x := by
  classical
  let g n := if h : ∃ x, f x = n then Classical.choose h else v
  refine ⟨g,fun x => ?_⟩
  have p : ∃ w, f w = f x := ⟨_,rfl⟩
  simp only [g,dite_eq_left p]
  exact inj _ _ (Classical.choose_spec p)

theorem Capped.restrict {g : Path n → Nat} (h : Capped G g)
    {f : Path n → Path n} (e : Emb f) {v : Path n → Nat} (le : ∀ x, g (f x) ≤ v x) :
    Capped (pull G f) v := by
  classical
  let back (z : Path n) := if a : ∃ y, f y = z then Classical.choose a else fun _ => 0
  have inv y : back (f y) = y := by
    have a : ∃ w, f w = f y := ⟨_,rfl⟩
    simp only [back,dite_eq_left a]
    exact e.inj (Classical.choose_spec a)
  intro x
  obtain ⟨L,r,b⟩ := h (f x)
  exact ⟨L.map back,by rw [List.length_map]; exact Nat.le_trans r (le _),
    fun y c => List.mem_map.mpr ⟨_,b _ c,inv y⟩⟩

theorem no_early {g : Path n → Nat} (e : Early g) : ¬ BudgetBad g := by
  rintro ⟨G,b,c⟩
  obtain ⟨s,r,w⟩ := normalize (k:=1) (fun _ => G)
  have f := subst_emb (n:=n) r
  have h := b.pull f
  obtain ⟨p,x,y,k,u⟩ := edge_type h
  have solid : Solid (pull G (substPath s)) p := fun _ _ q => (w 0 p _ _ _ _ k q).mp u
  have a := allowed_of_solid (b:=false) h.1 (by simp) k solid
  have ev : Early (g ∘ substPath s) :=
    fun _ _ t => e _ _ (fun i hi => congrArg _ (t i hi))
  exact overloaded ev (c.restrict f (fun _ => Nat.le_refl _)) a k solid
end PackFinite
#print axioms PackFinite.no_early
