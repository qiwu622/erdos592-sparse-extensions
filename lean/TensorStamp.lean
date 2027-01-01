import TensorPool

/-! 有限任务表上的二元转移关系。把它逐位编码后，整段替换适用于任意左右语境。
这里的池只用于给出上界，不对指数规模的表做实际展开。 -/
namespace Audit592.Coord.Tensor
open Mix

def follow (t : Task) : Word → List Task
  | [] => [t]
  | a::x => (derive a t).flatMap fun u => follow u x

variable {t u : Task} {x y a b : Word} {k : Nat}

theorem inside (h : t ∈ pool k) (m : u ∈ follow t x) : u ∈ pool k := by
  induction x generalizing t with
  | nil =>
    obtain rfl := List.mem_singleton.mp m
    exact h
  | cons a x ih =>
    obtain ⟨v,l,r⟩ := List.mem_flatMap.mp m
    exact ih (closed h l) r

theorem join (t u : Task) (x y : Word) :
    u ∈ follow t (x ++ y) ↔ ∃ v ∈ follow t x, u ∈ follow v y := by
  induction x generalizing t with
  | nil => simp [follow]
  | cons a x ih =>
    simp only [List.cons_append,follow,List.mem_flatMap,ih]
    constructor
    · rintro ⟨v,l,w,m,n⟩
      exact ⟨w,⟨v,l,m⟩,n⟩
    rintro ⟨w,⟨v,l,m⟩,n⟩
    exact ⟨v,l,w,m,n⟩

theorem accept (t : Task) (x : Word) : Reads t x ↔ ∃ u ∈ follow t x, nullable u := by
  induction x generalizing t with
  | nil => simp [empty_iff,follow]
  | cons a x ih =>
    simp only [derive_iff,follow,List.mem_flatMap,ih]
    constructor
    · rintro ⟨v,l,w,m,n⟩
      exact ⟨w,⟨v,l,m⟩,n⟩
    rintro ⟨w,⟨v,l,m⟩,n⟩
    exact ⟨v,l,w,m,n⟩

def Same (k : Nat) (x y : Word) :=
  ∀ t ∈ pool k, ∀ u, u ∈ follow t x ↔ u ∈ follow t y

theorem Same.ident (k : Nat) (x : Word) : Same k x x := fun _ _ _ => Iff.rfl

theorem Same.mul (h : Same k x y) (g : Same k a b) : Same k (x++a) (y++b) := by
  intro t ht u
  rw [join,join]
  constructor
  · rintro ⟨v,r,s⟩
    exact ⟨v,(h _ ht _).mp r,(g _ (inside ht r) _).mp s⟩
  rintro ⟨v,r,s⟩
  exact ⟨v,(h _ ht _).mpr r,(g _ (inside ht r) _).mpr s⟩

theorem Same.context (h : Same k x y) (a b : Word) : Same k (a++x++b) (a++y++b) :=
  ((Same.ident k a).mul h).mul (Same.ident k b)

theorem Same.reads (h : Same k x y) (m : t ∈ pool k) : Reads t x ↔ Reads t y := by
  rw [accept,accept]
  exact exists_congr fun u => and_congr_left fun _ => h t m u

def encode {α : Type} (f : α → Bool) : List α → Nat
  | [] => 0
  | p::ps => 2*encode f ps + (f p).toNat

theorem encode_lt {α : Type} (f : α → Bool) (ps : List α) :
    encode f ps < 2^ps.length := by
  induction ps with
  | nil => simp [encode]
  | cons p ps ih =>
    rw [encode,List.length_cons,Nat.pow_succ]
    cases f p <;> simp [Bool.toNat] <;> omega

theorem encode_iff {α : Type} (f g : α → Bool) (ps : List α) :
    encode f ps = encode g ps ↔ ∀ p ∈ ps, f p = g p := by
  induction ps with
  | nil => simp [encode]
  | cons p ps ih =>
    rw [encode,encode,List.forall_mem_cons,← ih]
    cases f p <;> cases g p <;> simp only [Bool.toNat] <;> simp <;> omega

def cells (k : Nat) := (pool k).flatMap fun t => (pool k).map fun u => (t,u)
def bit (x : Word) (p : Task × Task) := decide (p.2 ∈ follow p.1 x)
def stamp (k : Nat) (x : Word) := encode (bit x) (cells k)

theorem stamp_iff : stamp k x = stamp k y ↔ Same k x y := by
  rw [stamp,stamp,encode_iff]
  constructor
  · intro h t ht u
    by_cases m : u ∈ pool k
    · have w := h (t,u) (List.mem_flatMap.mpr ⟨t,ht,List.mem_map.mpr ⟨u,m,rfl⟩⟩)
      change decide (u ∈ follow t x) = decide (u ∈ follow t y) at w
      exact ⟨fun a => of_decide_eq_true (w ▸ decide_eq_true a),
        fun b => of_decide_eq_true (w.symm ▸ decide_eq_true b)⟩
    exact ⟨fun a => (m (inside ht a)).elim,fun b => (m (inside ht b)).elim⟩
  intro h p a
  obtain ⟨t,ht,l⟩ := List.mem_flatMap.mp a
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp l
  simp [bit,h t ht u]

theorem stamp_mul (h : stamp k x = stamp k y) (g : stamp k a = stamp k b) :
    stamp k (x++a) = stamp k (y++b) :=
  stamp_iff.mpr ((stamp_iff.mp h).mul (stamp_iff.mp g))

theorem cells_size (k : Nat) : (cells k).length = (pool k).length ^ 2 := by
  unfold cells
  generalize pool k = w
  suffices h : ∀ v : List Task, (v.flatMap fun t => w.map fun u => (t,u)).length =
      v.length*w.length by rw [h,Nat.pow_two]
  intro v
  induction v with
  | nil => simp
  | cons t v ih => simp [ih,Nat.succ_mul,Nat.add_comm]

theorem finite (k : Nat) (x : Word) : stamp k x < 2^((pool k).length ^ 2) := by
  rw [← cells_size]
  exact encode_lt _ _

end Audit592.Coord.Tensor
#print axioms Audit592.Coord.Tensor.stamp_mul
#print axioms Audit592.Coord.Tensor.finite
