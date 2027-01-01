import Coordination
import Reflejo

/-! 固定版本的任意合并顺序与本地确定性最大游程投影等价。 -/
namespace Audit592.Coord
open Codes Particion592.Reflejo

def erase (l : Diario) : List Move := l.map fun a => (a.1.val,a.2)
def norm (l : Diario) := project Nat.max (fun _ => true) l

theorem norm_cons (x : Actor) (h : Nat) (l : Diario) :
    norm ((x,h)::l) = prependRun Nat.max x h (norm l) := by rfl

theorem norm_pair (x : Actor) (a b : Nat) (l : Diario) :
    norm ((x,a)::(x,b)::l) = norm ((x,max a b)::l) := by
  rw [norm_cons,norm_cons,norm_cons]
  cases norm l with
  | nil => simp [prependRun]
  | cons z s =>
    obtain ⟨y,c⟩ := z
    by_cases e : x = y
    · subst y
      simp only [prependRun,↓reduceIte]
      change (x,max a (max b c))::s = (x,max (max a b) c)::s
      rw [Nat.max_assoc]
    · simp [prependRun,e]

theorem norm_prefix {l r : Diario} (p : Diario) (h : norm l = norm r) :
    norm (p ++ l) = norm (p ++ r) := by
  induction p with
  | nil => exact h
  | cons a p ih =>
    obtain ⟨x,k⟩ := a
    rw [List.cons_append,List.cons_append,norm_cons,norm_cons,ih]

theorem norm_invariant {l t : Diario} (h : Reduce l t) : norm l = norm t := by
  induction h with
  | quieto => rfl
  | unir p x a b s _ ih => exact (norm_prefix p (norm_pair x a b s)).trans ih

theorem reduce_norm (l : Diario) : Reduce l (norm l) := by
  induction l with
  | nil => exact .quieto _
  | cons a l ih =>
    obtain ⟨x,h⟩ := a
    rw [norm_cons]
    generalize norm l = v at ih ⊢
    suffices ∀ s, Reduce s v → Reduce ((x,h)::s) (prependRun Nat.max x h v) from this l ih
    intro s red
    clear ih
    induction red with
    | quieto t =>
      cases t with
      | nil => exact .quieto _
      | cons y t =>
        obtain ⟨b,k⟩ := y
        by_cases e : x=b
        · subst b
          rw [prependRun,ite_eq_left rfl]
          exact .unir [] x h k t (.quieto _)
        · rw [prependRun,ite_eq_right e]
          exact .quieto _
    | unir p y a b s _ ih => exact .unir ((x,h)::p) y a b s ih

theorem erase_tape (x y : Actor) (s : Diario) :
    tape x.val y.val (erase s) = erase (norm (observar x y s)) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    obtain ⟨i,h⟩ := a
    have step (l : Diario) :
        prependRun Nat.max i.val h (erase l) = erase (prependRun Nat.max i h l) := by
      cases l with
      | nil => rfl
      | cons b t =>
        obtain ⟨j,k⟩ := b
        by_cases e : i = j
        · subst j; simp [erase,prependRun]
        · simp [erase,prependRun,e,show i.val ≠ j.val from fun he => e (Fin.ext he)]
    unfold tape at ih ⊢
    unfold observar at ih ⊢
    change project _ _ ((i.val,h)::erase s) = _
    rw [project,List.filter_cons]
    have eq : (i.val == x.val || i.val == y.val) = decide (i=x ∨ i=y) := by
      apply Bool.eq_iff_iff.mpr
      simp [Fin.ext_iff]
    simp only [eq,ih]
    split
    · rw [norm_cons,step]
    · rfl

theorem alt_cons {x y z : Actor} {k : Nat} {t : Diario} :
    alterna x y ((z,k)::t) ↔ z=x ∧ alterna y x t := by
  constructor
  · intro h
    refine ⟨h 0 (by simp),?_⟩
    intro i hi
    have e := h (i+1) (by simpa using hi)
    rw [List.getElem_cons_succ] at e
    rw [e]
    split <;> split <;> first | rfl | omega
  · rintro ⟨rfl,h⟩ i hi
    cases i with
    | zero => rfl
    | succ i =>
      rw [List.getElem_cons_succ,h i (by simpa using hi)]
      split <;> split <;> first | rfl | omega

theorem rep_norm {l t : Diario} (v : Representa l t) {x y : Actor}
    (ne : x ≠ y) (a : alterna x y t) :
    norm l = l ∧ fits x.val y.val (t.map Prod.snd) (erase l) = true := by
  induction v generalizing x y with
  | fin => exact ⟨rfl,rfl⟩
  | @paso z h r l t hr rep ih =>
    obtain ⟨rfl,alt⟩ := alt_cons.mp a
    obtain ⟨nl,ft⟩ := ih ne.symm alt
    constructor
    · rw [norm_cons,nl]
      cases rep with
      | fin => rfl
      | paso _ _ =>
        rw [prependRun,ite_eq_right (by rw [(alt_cons.mp alt).1]; exact ne)]
    · change fits _ _ (r::t.map Prod.snd) ((z.val,h)::erase l) = true
      simp [fits,ft,show r=4 ∨ r=h from hr.imp_right Eq.symm]

theorem fits_rep {l : Diario} {x y : Actor} {w : List Nat}
    (f : fits x.val y.val w (erase l) = true) :
    ∃ t, Representa l t ∧ alterna x y t ∧ t.map Prod.snd = w := by
  induction l generalizing x y w with
  | nil =>
    cases w with
    | nil => exact ⟨[],.fin,fun _ h => False.elim (Nat.not_lt_zero _ h),rfl⟩
    | cons => contradiction
  | cons a l ih =>
    obtain ⟨z,h⟩ := a
    cases w with
    | nil => contradiction
    | cons r w =>
      change fits _ _ (r::w) ((z.val,h)::erase l) = true at f
      simp only [fits,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at f
      obtain ⟨⟨e,k⟩,g⟩ := f
      have ez := Fin.ext e
      subst z
      obtain ⟨t,rep,alt,eq⟩ := ih g
      exact ⟨(x,r)::t,.paso (k.imp_right Eq.symm) rep,alt_cons.mpr ⟨rfl,alt⟩,
        by rw [List.map_cons,eq]⟩

theorem vista_iff {x y : Actor} (ne : x ≠ y) (w : List Nat) (s : Diario) :
    vista x y w s ↔ fits x.val y.val (pad w) (tape x.val y.val (erase s)) = true := by
  rw [erase_tape]
  constructor
  · rintro ⟨l,t,red,rep,alt,eq⟩
    obtain ⟨nl,f⟩ := rep_norm rep ne alt
    rw [norm_invariant red,nl]
    rw [eq] at f
    exact f
  · intro f
    obtain ⟨t,r,a,e⟩ := fits_rep f
    exact ⟨_,t,reduce_norm _,r,a,e⟩

#print axioms vista_iff
end Audit592.Coord
namespace Audit592.Coord
open Codes Particion592.Reflejo

def Ready (s : Diario) := cambios s ∧ ∀ a ∈ s, 1 ≤ a.2 ∧ a.2 ≤ 3

theorem legal_erase (s : Diario) (old : Nat) :
    legal old (erase s) = true ↔
    (∀ a t, s = a::t → a.1.val ≠ old) ∧ Ready s := by
  induction s generalizing old with
  | nil => simp [legal,erase,Ready,cambios]
  | cons a s ih =>
    obtain ⟨i,h⟩ := a
    change legal old ((i.val,h)::erase s) = true ↔ _
    rw [legal,Bool.and_eq_true,ih]
    cases s with
    | nil => simp [Ready,cambios,i.isLt]; grind
    | cons b s =>
      obtain ⟨j,k⟩ := b
      simp [Ready,cambios.eq_3,Fin.ext_iff,i.isLt]
      grind

theorem legal_lift {xs : List Move} {old : Nat} (h : legal old xs = true) :
    ∃ s, erase s = xs := by
  induction xs generalizing old with
  | nil => exact ⟨[],rfl⟩
  | cons a xs ih =>
    obtain ⟨i,k⟩ := a
    simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨s,rfl⟩ := ih h.2
    exact ⟨(⟨i,h.1.1.1.1⟩,k)::s,rfl⟩

theorem vista_length {x y : Actor} {w : List Nat} {s : Diario}
    (v : vista x y w s) : w.length + 4 ≤ s.length := by
  obtain ⟨l,t,red,rep,_,e⟩ := v
  have len (p q : Diario) (r : Reduce p q) : q.length ≤ p.length := by
    induction r with
    | quieto => exact Nat.le_refl _
    | unir _ _ _ _ _ _ ih => simp only [List.length_append,List.length_cons] at *; omega
  have same (p q : Diario) (r : Representa p q) : p.length = q.length := by
    induction r with
    | fin => rfl
    | paso _ _ ih => simp only [List.length_cons,ih]
  have ht := congrArg List.length e
  simp only [List.length_map,List.length_append,List.length_cons,List.length_nil] at ht
  have le := len _ _ red
  have eq := same _ _ rep
  have sub : (observar x y s).length ≤ s.length := List.length_filter_le _ _
  omega

theorem cost_erase {w : List Nat} {s : Diario} (v : vista 0 1 w s) :
    cost w (erase s) = coste w s := by
  have le := vista_length v
  simp only [cost,coste,pad,erase,List.length_map,List.length_append,List.length_cons,List.length_nil]
  omega

def Word (w : List Nat) := w.length % 2 = 1 ∧ ∀ i ∈ w, 1 ≤ i ∧ i ≤ 3

theorem valid_erase (w : List Nat) (s : Diario) :
    valid w (erase s) = true ↔ Word w ∧ Ready s ∧ ∀ x y : Actor, x < y → vista x y w s := by
  have h : legal 3 (erase s) = true ↔ Ready s :=
    (legal_erase _ _).trans (and_iff_right (fun a _ _ => Nat.ne_of_lt a.1.isLt))
  have pair (x y : Actor) (lt : x < y) := vista_iff (Fin.ne_of_lt lt) w s
  simp only [valid,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq,h,Word]
  constructor
  · rintro ⟨⟨⟨⟨⟨o,a⟩,r⟩,u⟩,v⟩,z⟩
    refine ⟨⟨o,a⟩,r,?_⟩
    intro x y lt
    apply (pair x y lt).mpr
    have cases3 : ∀ i j : Actor, i < j →
        (i=0 ∧ j=1) ∨ (i=0 ∧ j=2) ∨ (i=1 ∧ j=2) := by decide
    rcases cases3 x y lt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact u
    · exact v
    · exact z
  · rintro ⟨a,r,v⟩
    have get (x y : Actor) (l : x < y) := (pair x y l).mp (v x y l)
    exact ⟨⟨⟨⟨a,r⟩,get 0 1 (by decide)⟩,get 0 2 (by decide)⟩,get 1 2 (by decide)⟩

theorem realizable_iff (w : List Nat) (D : Nat) :
    Word w ∧ realizable w D ↔ ∃ xs, valid w xs = true ∧ cost w xs ≤ D := by
  constructor
  · rintro ⟨a,s,c,r,v,d⟩
    exact ⟨erase s,(valid_erase w s).mpr ⟨a,⟨c,r⟩,v⟩,by rw [cost_erase (v 0 1 (by decide))]; exact d⟩
  · rintro ⟨xs,h,d⟩
    have l := h
    simp only [valid,Bool.and_eq_true] at l
    obtain ⟨s,rfl⟩ := legal_lift l.1.1.1.2
    obtain ⟨a,⟨c,r⟩,v⟩ := (valid_erase w s).mp h
    rw [cost_erase (v 0 1 (by decide))] at d
    exact ⟨a,s,c,r,v,d⟩

#print axioms realizable_iff
end Audit592.Coord
