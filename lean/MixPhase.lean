import MixInverse
import TresLecturas

/-! 从固定稿本的单带谓词直接编译，不经过物理动作反射。
上限 4 的侧带在稿本中自动达标，但本目录的 out 位要求一次实际达标。
这时侧带首项必为 4，故可消去下一段的首项豁免。 -/
namespace Audit592.Coord.Mix.Phase
open Particion592.Reflejo Inverse
variable {a b c d o : Actor} {p : Cota} {z : Diario} {g h u v : Bool}
abbrev notes (z : Diario) := z.map Prod.snd

def Demand (p : Cota) (d o : Actor) (h : Bool) (i : Actor) (u : Bool) (z : Diario) :=
  (i=d ∧ p i≠4 ∨ i=o ∧ h=true) →
    u=true ∨ ∃ k, (i,k) ∈ z ∧ p i ≤ k

def emit (p : Cota) (o : Actor) (h : Bool) := h && decide (p o ≠ 4)

theorem initial (r : alcanza p d z) (s : h=true → alcanza p o z)
    (i : Actor) : Demand p d o (emit p o h) i false z := by
  rintro (⟨rfl,ne⟩|⟨rfl,q⟩)
  · exact .inr (r.resolve_left ne)
  have ⟨t,m⟩ := Bool.and_eq_true_iff.mp q
  exact .inr ((s t).resolve_left (of_decide_eq_true m))

theorem swap {t : Diario} {x : Nat} (ab : a ≠ b)
    (r : Demand p d o h b v ((a,x)::t)) : Demand p d o h b v t := by
  intro f
  rcases r f with m|⟨k,w,l⟩
  · exact .inl m
  exact .inr ⟨k,(List.mem_cons.mp w).resolve_left (fun j => ab (congrArg Prod.fst j).symm),l⟩

theorem mark {t : Diario} {x : Nat} (r : Demand p d o h a u ((a,x)::t)) :
    Demand p d o h a (u || decide (p a ≤ x)) t := by
  intro f
  rcases r f with m|⟨k,w,l⟩
  · exact .inl (by simp [m])
  rcases List.mem_cons.mp w with j|j
  · obtain rfl := (Prod.mk.inj j).2
    exact .inl (by simp [l])
  exact .inr ⟨k,j,l⟩

theorem alternate (k : Hasta d o a b z) : (a=d ∧ b=o) ∨ (a=o ∧ b=d) := by
  induction k with
  | solo => exact .inl ⟨rfl,rfl⟩
  | mas _ _ ih => exact ih.elim (fun l => .inr l.symm) (fun l => .inl l.symm)

theorem allows {x : Nat} {t : Diario} (l : ∀ i, 1 ≤ p i ∧ p i ≤ 4)
    (r : Activas p g ((a,x)::t)) (b : Actor) (s h u v : Bool) :
    Block.allows ⟨s,h,p a,p b,g,u,v⟩ x = true := by
  cases r with
  | paso lo hi t _ =>
    simp only [Block.allows,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
    refine ⟨⟨lo,hi,(l a).1⟩,?_⟩
    exact t.elim (fun i => .inl (.inl i)) (fun j => j.elim Or.inr (fun k => .inl (.inr k)))

theorem phase (e : d≠o) (k : Hasta d o a b z)
    (l : ∀ i, 1 ≤ p i ∧ p i ≤ 4) (r : Activas p g z)
    (m : Demand p d o h a u z) (n : Demand p d o h b v z) (T : Word) :
    Segment ⟨decide (a=d),h,p a,p b,g,u,v⟩ (notes z ++ T) T := by
  induction k generalizing g u v with
  | solo x =>
    refine .endAt (allows l r _ _ _ _ _) ?_
    simp only [Block.closes,Block.hit,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
      decide_eq_true_eq,Bool.not_eq_true']
    refine ⟨⟨True.intro,?_⟩,?_⟩
    · by_cases j : p d=4
      · exact .inl j
      rcases m (.inl ⟨rfl,j⟩) with b|⟨y,t,q⟩
      · exact .inr (.inl b)
      obtain rfl := (Prod.mk.inj (List.mem_singleton.mp t)).2
      exact .inr (.inr q)
    cases j : h
    · exact .inl rfl
    rcases n (.inr ⟨rfl,j⟩) with b|⟨_,t,_⟩
    · exact .inr b
    exact (e (congrArg Prod.fst (List.mem_singleton.mp t)).symm).elim
  | @mas a b t x alt ih =>
    have pair := alternate alt
    have ab : a≠b := by
      rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact e.symm
      · exact e
    have sw : (!decide (a=d)) = decide (b=d) := by
      rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [e.symm]
    refine .more (allows l r _ _ _ _ _) ?_
    cases r with
    | paso _ _ _ tail =>
      simp only [Block.next,sw]
      exact ih tail (swap ab n) (mark m)

end Audit592.Coord.Mix.Phase
#print axioms Audit592.Coord.Mix.Phase.phase
