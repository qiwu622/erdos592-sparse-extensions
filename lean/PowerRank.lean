import TensorStamp

/-! 一个偶长词在同一交替段内读完两次，第二次不再改变段的状态。
这只描述一直留在该段的分支。任何提前结束段的分支由下方的秩另计。 -/
namespace Audit592.Coord.Power
open Mix Tensor
variable {t u : Task} {x : Nat} {w : Word}

def spin (w : Word) (d : Block) := w.foldl Block.next d

theorem spin_pair (d : Block) (x y : Nat) :
    (d.next x).next y =
      ⟨d.stop,d.out,d.p,d.q,false,d.u || decide (d.p ≤ x),d.v || decide (d.q ≤ y)⟩ := by
  obtain ⟨s,g,p,q,e,u,v⟩ := d
  cases s <;> rfl

theorem spin_spec (h : w.length % 2 = 0) :
    ∃ a b : Nat → Bool, ∀ d : Block,
      spin w d = ⟨d.stop,d.out,d.p,d.q,d.first && w.isEmpty,
        d.u || a d.p,d.v || b d.q⟩ := by
  suffices ∀ n, w.length ≤ n → ∃ a b : Nat → Bool, ∀ d : Block,
      spin w d = ⟨d.stop,d.out,d.p,d.q,d.first && w.isEmpty,
        d.u || a d.p,d.v || b d.q⟩ from this _ (Nat.le_refl _)
  intro n
  induction n generalizing w with
  | zero =>
    intro l
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero l)
    exact ⟨fun _ => false,fun _ => false,fun d => by simp [spin]⟩
  | succ n ih =>
    intro l
    cases w with
    | nil => exact ⟨fun _ => false,fun _ => false,fun d => by simp [spin]⟩
    | cons x w =>
      cases w with
      | nil => contradiction
      | cons y w =>
        simp only [List.length_cons] at h l
        obtain ⟨a,b,g⟩ := ih (w:=w) (by omega) (by omega)
        refine ⟨fun p => decide (p ≤ x) || a p,fun q => decide (q ≤ y) || b q,?_⟩
        intro d
        change spin w ((d.next x).next y) = _
        rw [spin_pair,g]
        simp [Bool.or_assoc]

theorem idempotent (h : w.length % 2 = 0) (d : Block) :
    spin w (spin w d) = spin w d := by
  obtain ⟨a,b,s⟩ := spin_spec h
  rw [s,s]
  simp

def mass : Task → Nat
  | .empty => 0
  | .side => 1
  | .rest n => (n+1)/2
  | .pop _ t | .peek _ _ t => mass t + 1
  | .run _ t => mass t + 2

def rank (w : Word) : Task → Nat
  | .run d t => mass t + if spin w d = d then 1 else 2
  | t => mass t

theorem rank_le (w : Word) (t : Task) : rank w t ≤ mass t := by
  cases t <;> simp only [rank,mass,Nat.le_refl]
  split <;> omega

theorem one (h : u ∈ derive x t) : mass u ≤ mass t := by
  induction t with
  | empty => contradiction
  | side =>
    rw [derive] at h
    split at h
    · obtain rfl := List.mem_singleton.mp h
      decide
    contradiction
  | rest n =>
    rw [derive] at h
    split at h
    · obtain rfl := List.mem_singleton.mp h
      simp only [mass]
      omega
    contradiction
  | pop p t _ =>
    rw [derive] at h
    split at h
    · obtain rfl := List.mem_singleton.mp h
      simp [mass]
    contradiction
  | peek p b t ih =>
    rw [derive] at h
    split at h
    · exact Nat.le_succ_of_le (ih h)
    contradiction
  | run d t _ =>
    rw [derive] at h
    split at h
    · split at h
      · rcases List.mem_cons.mp h with rfl|a
        · simp [mass]
        rw [List.mem_singleton.mp a]
        exact Nat.le_refl _
      rw [List.mem_singleton.mp h]
      exact Nat.le_refl _
    contradiction

theorem bound (h : u ∈ follow t w) : mass u ≤ mass t := by
  induction w generalizing t with
  | nil => rw [List.mem_singleton.mp h]; exact Nat.le_refl _
  | cons x w ih =>
    obtain ⟨v,m,e⟩ := List.mem_flatMap.mp h
    exact Nat.le_trans (ih e) (one m)

theorem segment {d : Block} (h : u ∈ follow (.run d t) w) :
    u = .run (spin w d) t ∨ mass u ≤ mass t := by
  induction w generalizing d with
  | nil => exact .inl (List.mem_singleton.mp h)
  | cons x w ih =>
    obtain ⟨v,e,m⟩ := List.mem_flatMap.mp h
    rw [derive] at e
    split at e
    · split at e
      · rcases List.mem_cons.mp e with rfl|a
        · exact .inr (bound m)
        rw [List.mem_singleton.mp a] at m
        exact ih m
      rw [List.mem_singleton.mp e] at m
      exact ih m
    contradiction

end Audit592.Coord.Power
#print axioms Audit592.Coord.Power.idempotent
#print axioms Audit592.Coord.Power.segment
