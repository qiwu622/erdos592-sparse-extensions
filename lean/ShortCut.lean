import ShortState
import SourceDomains

/-! 在每处切口同时记前缀与后缀颜色。相撞的两个切口之间可以删除，
而且可以重复任意次。前缀状态仅要求对向右拼接相容。 -/
namespace Audit592.Coord.Short
open Mix SourceLanguage
variable {w p q r u v tail : Word} {k m : Nat} {mark : Word → Nat}

theorem collide (w : Word) (F : Word → Word → Nat) (ids : List Nat)
    (h : ∀ u v, w=u++v → F u v ∈ ids) (l : ids.length ≤ w.length) :
    ∃ p q r : Word, w=p++q++r ∧ q ≠ [] ∧ F p (q++r) = F (p++q) r := by
  induction w generalizing F ids with
  | nil =>
    have a := h [] [] rfl
    have z : ids = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero l)
    subst ids; contradiction
  | cons x w ih =>
    let cur := F [] (x::w)
    have hm : cur ∈ ids := h [] (x::w) rfl
    by_cases e : ∃ u v, w = u++v ∧ F (x::u) v = cur
    · obtain ⟨u,v,rfl,a⟩ := e
      exact ⟨[],x::u,v,rfl,by simp,a.symm⟩
    have ready : ∀ a b, w = a++b → F (x::a) b ∈ ids.erase cur := by
      intro a b g
      have t : F (x::a) b ≠ cur := fun y => e ⟨a,b,g,y⟩
      exact (List.mem_erase_of_ne t).mpr (h _ _ (by simp [g]))
    have short : (ids.erase cur).length ≤ w.length := by
      rw [List.length_erase_of_mem hm]
      simp only [List.length_cons] at l
      omega
    obtain ⟨p,q,r,g,ne,d⟩ := ih (fun a b => F (x::a) b) _ ready short
    exact ⟨x::p,q,r,by simp [g],ne,d⟩

structure Prefix (mark : Word → Nat) (m : Nat) : Prop where
  bound : ∀ u, Alphabet u → mark u < m
  right : ∀ {u v}, mark u = mark v → ∀ r, mark (u++r) = mark (v++r)

def width (m k : Nat) := m * limit k

theorem cuts (g : Prefix mark m) (a : Alphabet w) (tail : Word) (k : Nat)
    (l : width m k ≤ w.length) :
    ∃ p q r : Word, w=p++q++r ∧ q ≠ [] ∧ mark p = mark (p++q) ∧
      state k (q++(r++tail)) = state k (r++tail) := by
  let f := fun u v => mark u + m * state k (v++tail)
  have b : ∀ u v, w = u++v → mark u < m := by
    intro u v e
    apply g.bound
    intro i h
    exact a i (e.symm ▸ List.mem_append_left v h)
  have c : ∀ u v, w=u++v → f u v ∈ List.range (width m k) := by
    intro u v e
    apply List.mem_range.mpr
    have s := Nat.mul_le_mul_left m (Nat.succ_le_of_lt (state_lt k (v++tail)))
    rw [Nat.mul_succ] at s
    exact Nat.lt_of_lt_of_le (by unfold f; rw [Nat.add_comm]; exact Nat.add_lt_add_left (b _ _ e) _) s
  obtain ⟨p,q,r,e,n,t⟩ := collide w f _ c (by rw [List.length_range]; exact l)
  have i := b p (q++r) (by rw [← List.append_assoc]; exact e)
  have j := b _ _ e
  have div := congrArg (fun a => a / m) t
  have md := congrArg (fun a => a % m) t
  have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) i
  dsimp only [f] at div md
  rw [Nat.add_mul_div_left _ _ pos,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt i,
    Nat.div_eq_of_lt j,Nat.zero_add,Nat.zero_add,List.append_assoc] at div
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i,
    Nat.mod_eq_of_lt j] at md
  exact ⟨p,q,r,e,n,md,div⟩

theorem reduce (g : Prefix mark m) (a : Alphabet w) (tail : Word) (k : Nat) :
    ∃ v : Word, v.Sublist w ∧ v.length < width m k ∧ mark w = mark v ∧
      state k (w++tail) = state k (v++tail) := by
  suffices ∀ n, w.length ≤ n → ∃ v : Word,
      v.Sublist w ∧ v.length < width m k ∧ mark w = mark v ∧
      state k (w++tail) = state k (v++tail) from this _ (Nat.le_refl _)
  intro n
  induction n generalizing w with
  | zero =>
    intro l
    have pos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) (g.bound _ a)
    exact ⟨w,List.Sublist.refl _,Nat.lt_of_le_of_lt l
      (Nat.mul_pos pos (Nat.pow_pos (by decide))),rfl,rfl⟩
  | succ n ih =>
    intro l
    by_cases e : w.length < width m k
    · exact ⟨w,List.Sublist.refl _,e,rfl,rfl⟩
    obtain ⟨p,q,r,rfl,ne,h,s⟩ := cuts g a tail k (Nat.le_of_not_gt e)
    have sub : (p++r).Sublist (p++q++r) :=
      (List.sublist_append_left p q).append_right _
    have al : Alphabet (p++r) := fun i t => a i (sub.subset t)
    have ln : (p++r).length ≤ n := by
      have : q.length ≠ 0 := fun e => ne (List.length_eq_zero_iff.mp e)
      simp only [List.length_append] at l ⊢
      omega
    obtain ⟨v,b,c,d,z⟩ := ih al ln
    refine ⟨v,b.trans sub,c,(g.right h.symm r).trans d,Eq.trans ?_ z⟩
    simp only [List.append_assoc]
    exact prepend s p

end Audit592.Coord.Short
#print axioms Audit592.Coord.Short.reduce
