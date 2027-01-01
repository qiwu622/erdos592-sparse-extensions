import CoordTall

/-! 在 AB 投影上标出两端都足够高的连续区间。方向可随整张表反转。 -/
namespace Audit592.Coord.Corner.Pass
open Codes Threshold
variable {i a b h k : Nat} {p m q l d r s : Moves} {w s' t' : List Nat}

def Arc (a b h : Nat) (s : Moves) :=
  ∃ p x d y q, s=p++(1,x)::(d++(0,y)::q) ∧
    h≤x ∧ h≤y ∧ Ceiling 0 a d ∧ Ceiling 1 b d

theorem peak_start (e : i=0 ∨ i=1) (miss : Miss (1-i) l) (z : Narrow l)
    (g : Ceiling i b r) (low : b<h) (u : Tall i h (tape 0 1 (l++r))) :
    ∃ x t, tape 0 1 (l++r)=(i,x)::t ∧ h≤x ∧ Ceiling i b t := by
  obtain ⟨y,c,v⟩ := u
  have all := g.taped 0 1
  rcases impact e miss z r with ⟨f,_⟩|⟨j,_,f⟩
  · rw [f] at c
    exact (Nat.not_le_of_lt low (Nat.le_trans v (all _ c rfl))).elim
  rw [f] at c ⊢
  suffices aux : ∃ x t, prependRun Nat.max i j (tape 0 1 r)=(i,x)::t ∧ Ceiling i b t by
    obtain ⟨x,t,k,f'⟩ := aux
    rw [k] at c
    rcases List.mem_cons.mp c with h|h
    · simp at h
      exact ⟨_,_,k,h ▸ v,f'⟩
    exact (Nat.not_le_of_lt low (Nat.le_trans v (f' _ h rfl))).elim
  generalize tape 0 1 r = t at all ⊢
  cases t with
  | nil => exact ⟨_,_,rfl,all⟩
  | cons x t =>
    cases x
    rw [prependRun]
    split
    · exact ⟨_,_,rfl,(List.forall_mem_cons.mp all).2⟩
    exact ⟨_,_,rfl,all⟩

theorem joined (x y : Nat) (u : s=(1,x)::l) (v : s.reverse=(0,y)::r)
    (f : h≤x) (g : h≤y) (c : Ceiling 1 b l) (z : Ceiling 0 a r) : Arc a b h s := by
  rw [u,List.reverse_cons] at v
  generalize k : l.reverse=t at v
  cases t with
  | nil => simp at v
  | cons m t =>
    simp only [List.cons_append,List.cons.injEq] at v
    have eq : l=t.reverse++[(0,y)] := by
      simpa [v.1] using congrArg List.reverse k
    refine ⟨[],x,t.reverse,y,[],by rw [u,eq]; rfl,f,g,?_,?_⟩
    · intro j q
      exact z j (by rw [← v.2]; simp [List.mem_reverse.mp q])
    intro j q
    exact c j (by rw [eq]; simp [q])

theorem through (f : Frame p (l++d++r) q) (v : valid w (p++(l++d++r)++q) = true)
    (o : OddAt w h) (first : w=a::s') (last : w=t'++[b]) (aa : a<h) (bb : b<h)
    (pre : Miss 0 l) (post : Miss 1 r) (noc : Miss 2 d) :
    Arc a b h (tape 0 1 (l++d++r)) := by
  have z := narrow (trim_legal (parts v).2.1)
  have one := end_cap f v (.inr rfl) post noc last
  have zero := start_cap f v (.inl rfl) pre noc first
  have hi := tall_tape (top_m f v o (.inr rfl)) (.inr rfl)
  have lo := tall_tape (top_m f v o (.inl rfl)) (.inl rfl)
  rw [List.append_assoc] at hi
  have u : Narrow l := fun x m => z _ (by simp [m])
  have u' : Narrow r.reverse := fun x m => z _ (by simp [List.mem_reverse.mp m])
  obtain ⟨x,j,y,g,t⟩ := peak_start (.inr rfl) pre u (one.app (post.ceil _)) bb hi
  have rc : Ceiling 0 a (l++d).reverse :=
    fun x m => ((pre.ceil _).app zero) x (List.mem_reverse.mp m)
  have rt : Tall 0 h (tape 0 1 (r.reverse++(l++d).reverse)) := by
    obtain ⟨k,i,j⟩ := lo
    rw [← List.reverse_append,tape_rev]
    exact ⟨_,List.mem_reverse.mpr i,j⟩
  obtain ⟨y',k,w',g',t'⟩ := peak_start (.inl rfl) post.rev u' rc aa rt
  rw [← List.reverse_append,tape_rev] at w'
  rw [← List.append_assoc] at y
  exact joined x y' y w' g g' t t'

end Audit592.Coord.Corner.Pass
#print axioms Audit592.Coord.Corner.Pass.through
