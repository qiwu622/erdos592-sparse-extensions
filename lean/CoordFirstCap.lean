import CoordStrips

/-! 在首个 AC 投影的 A 高度上读出中间一段的上界。
只要此前没有 A、该段内没有 C，段内所有 A 就共享第一游程。
对 BC 反向读取得到对称结论。 -/
namespace Audit592.Coord.Corner.Pass
open Codes Threshold
variable {i a b h k : Nat} {p m q l d r s : Moves} {w s' t' : List Nat}

def First (i a : Nat) : Moves → Prop
  | [] => True
  | (j,k)::t => if j=i then k≤a else First i a t

theorem forget (z : First i a (prependRun Nat.max b h s)) (ne : b≠i) :
    First i a s := by
  cases s with
  | nil => trivial
  | cons x t =>
    obtain ⟨j,k⟩ := x
    by_cases e : b=j
    · subst j
      simpa [prependRun,First,ne] using z
    simp only [prependRun,ite_eq_right e,First,ite_eq_right ne] at z
    exact z

def Initial (i a : Nat) (s : Moves) := ∀ k t, s=(i,k)::t → k≤a

theorem under (z : Initial i a (prependRun Nat.max i h s)) :
    h≤a ∧ Initial i a s := by
  cases s with
  | nil => exact ⟨z _ _ rfl,by simp [Initial]⟩
  | cons x t =>
    obtain ⟨j,k⟩ := x
    by_cases e : i=j
    · subst j
      obtain ⟨f,g⟩ := Nat.max_le.mp (show Nat.max h k ≤ a from z _ t (by simp [prependRun]))
      refine ⟨f,?_⟩
      rintro _ _ e
      simp at e
      exact e.1 ▸ g
    exact ⟨z h ((j,k)::t) (by simp [prependRun,e]),by simp [Initial,Ne.symm e]⟩

theorem middle (pre : Miss i l) (noc : Miss 2 d)
    (z : First i a (tape i 2 (l++d++r))) : Ceiling i a d := by
  have remove : First i a (tape i 2 (d++r)) := by
    induction l with
    | nil => exact z
    | cons x l ih =>
      obtain ⟨j,k⟩ := x
      obtain ⟨g,t⟩ := List.forall_mem_cons.mp pre
      change j≠i at g
      rw [List.cons_append,List.cons_append] at z
      apply ih t
      by_cases e : j=2
      · rw [visible _ _ (.inr e)] at z
        exact forget z g
      rwa [hidden _ _ g e] at z
  have start : Initial i a (tape i 2 (d++r)) := by
    intro k t e
    rw [e] at remove
    simpa [First] using remove
  clear z remove
  induction d with
  | nil => simp [Ceiling]
  | cons x d ih =>
    obtain ⟨j,k⟩ := x
    obtain ⟨g,t⟩ := List.forall_mem_cons.mp noc
    change j≠2 at g
    rw [List.cons_append] at start
    by_cases e : j=i
    · subst j
      rw [visible _ _ (.inl rfl)] at start
      obtain ⟨v,u⟩ := under start
      exact List.forall_mem_cons.mpr ⟨fun _ => v,ih t u⟩
    rw [hidden _ _ e g] at start
    exact List.forall_mem_cons.mpr ⟨fun y => (e y).elim,ih t start⟩

theorem first_height (f : Frame p m q) (v : valid w (p++m++q) = true)
    (small : i=0 ∨ i=1) (e : w=a::s') : First i a (tape i 2 m) := by
  obtain ⟨x,y,b⟩ := f.wrap v small
  have u : fits i 2 (pad w) (tape i 2 (p++m++q)) = true := by
    rcases small with rfl|rfl
    · exact (parts v).2.2.2.1
    exact (parts v).2.2.2.2
  have z := (parts v).1.2 a (by rw [e]; simp)
  rw [b,e] at u
  generalize tape i 2 m = t at u ⊢
  have n := fits_len u
  simp [pad] at n
  cases t with
  | nil => simp [First]
  | cons x t =>
    obtain ⟨j,h⟩ := x
    cases t with
    | nil => simp at n
    | cons x t =>
      obtain ⟨k,h'⟩ := x
      simp only [pad,List.cons_append,List.nil_append,fits,Bool.and_eq_true,
        Bool.or_eq_true,beq_iff_eq] at u
      have : k=i ∧ j≠i ∧ h'=a := by omega
      simp [First,this.1,this.2.1,this.2.2]

theorem start_cap (f : Frame p (l++d++r) q) (v : valid w (p++(l++d++r)++q) = true)
    (small : i=0 ∨ i=1) (pre : Miss i l) (noc : Miss 2 d) (e : w=a::s') :
    Ceiling i a d :=
  middle pre noc (first_height f v small e)

theorem end_cap (f : Frame p (l++d++r) q) (v : valid w (p++(l++d++r)++q) = true)
    (small : i=0 ∨ i=1) (post : Miss i r) (noc : Miss 2 d) (e : w=t'++[b]) :
    Ceiling i b d := by
  have u := valid_rev v
  have g := f.rev
  rw [List.reverse_append,List.reverse_append,← List.append_assoc] at u
  have z := first_height g u small (a:=b) (s':=t'.reverse) (by rw [e]; simp)
  rw [List.reverse_append,List.reverse_append,← List.append_assoc] at z
  have c := middle post.rev noc.rev z
  exact fun x h => c x (List.mem_reverse.mpr h)

end Audit592.Coord.Corner.Pass
#print axioms Audit592.Coord.Corner.Pass.start_cap
#print axioms Audit592.Coord.Corner.Pass.end_cap
