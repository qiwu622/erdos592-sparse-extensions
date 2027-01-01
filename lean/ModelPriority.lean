import ModelContact
import CodeScan
import BinaryForcing
import Pares

/-!
把实际蓝边使用的四个模板接到扫描证书。带号逐位核对，严格比较
按有向路径核对。只靠模型的高度传递性，无需对来源另作假设。
-/
namespace Audit592.Codes.Intervals
open Particion592.Cronologia
open Binary

/-- 第四个模板直接按数据定义，避免导入原排除证明。 -/
def fourth : Patron := ⟨[5,5,1,1,1,3,4,2,2,3,1,5,5],0,[]⟩

variable {p : Patron} {t : Template} {cs : List Comparison}

theorem bounded (s : Modelo p) (n : Nat) : ∃ M, ∀ e i, i < n → s.h (number e) i ≤ M := by
  induction n with
  | zero => exact ⟨0,fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨M,b⟩ := ih
    refine ⟨M + s.h 0 n + s.h 1 n + s.h 2 n,fun e i hi => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
    · cases e <;> simp only [number] <;> omega
    · have := b e i lt
      omega

def aligned (p : Patron) (t : Template) : Bool :=
  decide (0 < t.size) && decide (p.bandas.length = 2*t.size+1) &&
    (List.range p.bandas.length).all fun i => (t.level i).all (fun b => p.banda i == b)

theorem aligned.matchup (ok : aligned p t = true) : Match p t := by
  simp only [aligned,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ok
  refine ⟨ok.1.1,ok.1.2,fun i b hb => ?_⟩
  have bound : i < p.bandas.length := by
    rw [ok.1.2]
    unfold Template.level Template.last at hb
    split at hb <;> first | contradiction | omega
  simpa only [hb,Option.all_some,beq_iff_eq] using ok.2 i bound

/-- 搜索长度不超过 n 的非空升链。允许重复结点，正确性只需逐步严格递增。 -/
def up (p : Patron) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | n+1, i, j => p.menores.any (fun c => c.1 == i && (c.2 == j || up p n c.2 j))

theorem up.strict (s : Modelo p) (e : Nat) {n i j : Nat} (h : up p n i j = true) :
    s.h e i < s.h e j := by
  induction n generalizing i with
  | zero => contradiction
  | succ n ih =>
    simp only [up,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true] at h
    obtain ⟨⟨a,b⟩,m,eq,k⟩ := h
    have ab := s.respeta e a b m
    subst i
    rcases k with eq | tail
    · subst j; exact ab
    · exact Nat.lt_trans ab (ih tail)

def certified (p : Patron) (cs : List Comparison) (n : Nat) :=
  cs.all fun c => decide (c.1 < p.bandas.length) && p.banda c.1 == p.fina &&
    p.banda c.2 == p.fina && up p n c.2 c.1

theorem certified.priorities (s : Modelo p) {n M : Nat}
    (b : ∀ e i, i < p.bandas.length → s.h (number e) i ≤ M)
    (ok : certified p cs n = true) : PrioritiesOn (events s M) cs := by
  intro e c hc
  have v := List.all_eq_true.mp ok c hc
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at v
  have lt := up.strict s (number e) v.2
  have le := b e c.1 v.1.1.1
  apply Beats.of_raw
  change ¬ (score s M e c.1).Below (score s M e c.2)
  simp only [score,Score.Below,v.1.1.2,v.1.2,↓reduceIte]
  omega

theorem impossible {n : Nat} (bands : aligned p t = true) (cmp : certified p cs n = true)
    (dead : Dead t cs State.start) (s : Modelo p) : False := by
  obtain ⟨M,b⟩ := bounded s p.bandas.length
  exact dead.exclude (tracks s M (aligned.matchup bands)) (certified.priorities s b cmp)

theorem impossible1 : Dead t1 sufficient1 State.start → Modelo primero → False :=
  impossible (n := 2) (by decide +kernel) (by decide +kernel)

theorem impossible2 : Dead t2 sufficient2 State.start → Modelo segundo → False :=
  impossible (n := 2) (by decide +kernel) (by decide +kernel)

theorem impossible3 : Dead t3 sufficient3 State.start → Modelo tercero → False :=
  impossible (n := 3) (by decide +kernel) (by decide +kernel)

theorem impossible4 : Dead t4 [] State.start → Modelo fourth → False :=
  impossible (n := 0) (by decide +kernel) (by decide +kernel)

theorem noTriangle {A B C : Vertice} (no : Modelo p → False) :
    Azul p A B → Azul p A C → Azul p B C → False :=
  sin_triangulo (fun r => no r.modelo)

end Audit592.Codes.Intervals
#print axioms Audit592.Codes.Intervals.impossible1
#print axioms Audit592.Codes.Intervals.impossible2
#print axioms Audit592.Codes.Intervals.impossible3
#print axioms Audit592.Codes.Intervals.impossible4
#print axioms Audit592.Codes.Intervals.noTriangle
