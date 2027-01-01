import CoordCornerPlay

/-! 原生模型的反转。两个端点的合并可以交换，故三条带也分别反转。 -/
namespace Audit592.Coord.Corner
open Codes Threshold

variable {a b i j h k : Nat} {s t : List Move} {w : List Nat}

private abbrev pre (x : Move) (s : List Move) := prependRun Nat.max x.1 x.2 s
private def post (x : Move) (s : List Move) := (pre x s.reverse).reverse

private theorem pre_cons (x y z : Move) (s : List Move) :
    pre x (y::s++[z]) = pre x (y::s) ++ [z] := by
  cases x; cases y; simp only [pre,List.cons_append,prependRun]; split <;> rfl

private theorem post_cons (x y z : Move) (s : List Move) :
    post x (y::s++[z]) = y :: post x (s++[z]) := by
  simp only [post,List.cons_append,List.reverse_cons,List.reverse_append,
    List.reverse_nil,List.nil_append]
  rw [← List.cons_append,show pre x (z::s.reverse ++ [y]) = pre x (z::s.reverse) ++ [y] from
    pre_cons _ _ _ _,List.reverse_append,List.reverse_singleton,List.singleton_append]

private theorem comm (x z : Move) (s : List Move) :
    pre x (post z s) = post z (pre x s) := by
  cases s with
  | nil => cases x; cases z; simp [post,pre,prependRun]; split <;> simp_all [Nat.max_comm,eq_comm]
  | cons y s =>
    rw [← List.reverse_reverse s]
    generalize s.reverse = l
    cases l with
    | nil =>
      rcases x with ⟨a,h⟩
      rcases y with ⟨b,k⟩
      rcases z with ⟨c,u⟩
      by_cases p : a=b <;> by_cases q : c=b <;>
        simp [post,pre,prependRun,p,q,Nat.max_left_comm,Nat.max_comm]
    | cons y' l =>
      rw [List.reverse_cons,← List.cons_append,post_cons,pre_cons]
      rcases x with ⟨a,h⟩
      rcases y with ⟨b,k⟩
      by_cases p : a=b
      · subst a
        simp only [pre,prependRun,↓reduceIte,List.cons_append]
        exact (post_cons _ _ _ _).symm
      simp only [pre,prependRun,p,↓reduceIte,List.cons_append]
      rw [← List.cons_append,← List.cons_append,post_cons,post_cons]

theorem tape_end (a b : Nat) (s : List Move) (i h : Nat) :
    tape a b (s++[(i,h)]) =
    if i == a || i == b then (prependRun Nat.max i h (tape a b s).reverse).reverse
    else tape a b s := by
  induction s with
  | nil => simp [tape,project]; split <;> rfl
  | cons x s ih =>
    obtain ⟨j,k⟩ := x
    unfold tape at ih ⊢
    simp only [List.cons_append,project,ih]
    split <;> split <;> first | rfl | exact comm (j,k) (i,h) _

theorem tape_rev (a b : Nat) (s : List Move) :
    tape a b s.reverse = (tape a b s).reverse := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    obtain ⟨i,h⟩ := x
    rw [List.reverse_cons,tape_end,ih,List.reverse_reverse]
    unfold tape
    rw [project]
    split <;> rfl

theorem fits_len (f : fits a b w s = true) : s.length = w.length := by
  induction w generalizing s a b with
  | nil => cases s <;> simp_all [fits]
  | cons u w ih =>
    cases s with
    | nil => contradiction
    | cons x s =>
      simp only [fits,Bool.and_eq_true] at f
      exact congrArg Nat.succ (ih f.2)

theorem fits_snoc (f : fits a b w s = true) (c : i = if w.length%2=0 then a else b)
    (d : j = 4 ∨ j = h) : fits a b (w++[j]) (s++[(i,h)]) = true := by
  induction w generalizing s a b with
  | nil =>
    cases s with
    | cons => contradiction
    | nil => simp [fits,show i=a by simpa using c,d]
  | cons u w ih =>
    cases s with
    | nil => contradiction
    | cons x s =>
      simp only [List.cons_append,fits,Bool.and_eq_true] at f ⊢
      exact ⟨f.1,ih f.2 (by simp only [List.length_cons] at c; split <;> split at c <;> omega)⟩

theorem fits_rev (f : fits a b w s = true) :
    (w.length%2=1 → fits a b w.reverse s.reverse = true) ∧
    (w.length%2=0 → fits b a w.reverse s.reverse = true) := by
  induction w generalizing s a b with
  | nil => cases s <;> simp_all [fits]
  | cons u w ih =>
    cases s with
    | nil => contradiction
    | cons x s =>
      obtain ⟨i,h⟩ := x
      simp only [fits,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at f
      simp only [List.length_cons,List.reverse_cons]
      constructor
      · intro p
        exact fits_snoc ((ih f.2).2 (by omega)) (by simp only [List.length_reverse]; split <;> omega) f.1.2
      intro p
      exact fits_snoc ((ih f.2).1 (by omega)) (by simp only [List.length_reverse]; split <;> omega) f.1.2

theorem reverse_read (hw : WordOK w) (f : fits a b (pad w) (tape a b s) = true) :
    fits a b (pad w.reverse) (tape a b s.reverse) = true := by
  rw [tape_rev]
  have g := (fits_rev f).1 (by have := hw.1; simp [pad]; omega)
  simpa [pad,List.reverse_append] using g

theorem reverse_legal (e : legal i s = true) : legal 3 s.reverse = true := by
  suffices aux : ∀ t, legal 3 t = true → (t=[] ∨ ∃ x u, t=x::u ∧ x.1=i) →
      legal 3 (s.reverse++t) = true from
    by simpa using aux [] rfl (.inl rfl)
  induction s generalizing i with
  | nil => intro t u _; simpa using u
  | cons x s ih =>
    obtain ⟨j,h⟩ := x
    intro t ok ht
    simp only [legal,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at e
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    apply ih e.2 _ _ (.inr ⟨_,_,rfl,rfl⟩)
    rcases ht with rfl|⟨⟨k,v⟩,u,rfl,rfl⟩
    · simp only [legal,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq]; exact ⟨⟨⟨⟨e.1.1.1.1,by omega⟩,e.1.1.2⟩,e.1.2⟩,trivial⟩
    simp only [legal,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at ok ⊢
    exact ⟨⟨⟨⟨e.1.1.1.1,by omega⟩,e.1.1.2⟩,e.1.2⟩,
      ⟨⟨⟨⟨ok.1.1.1.1,Ne.symm e.1.1.1.2⟩,ok.1.1.2⟩,ok.1.2⟩,ok.2⟩⟩

theorem valid_rev (f : valid w s = true) : valid w.reverse s.reverse = true := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at f ⊢
  have ok : WordOK w := f.1.1.1.1
  exact ⟨⟨⟨⟨by simpa [WordOK] using ok,reverse_legal f.1.1.1.2⟩,
    reverse_read ok f.1.1.2⟩,reverse_read ok f.1.2⟩,reverse_read ok f.2⟩

theorem cost_rev (w : List Nat) (s : List Move) : cost w.reverse s.reverse = cost w s := by
  simp [cost,pad]

end Audit592.Coord.Corner
#print axioms Audit592.Coord.Corner.valid_rev
