import LiftBand

/-!
两份窗口可重叠。若 s ++ z = x ++ s，读完 s 的方案可延长到 s ++ z。
中间没有要求切成两份不交的 s。每下降一层只需将等式左端的首块消去。
-/
namespace Audit592.Coord.Lift
open Mix Power Tensor Corner Threshold
variable {a b k n : Nat} {t : Task} {s z x p : Pairs}

theorem Below.sub (h : Below a b s) (e : ∀ i ∈ x, i ∈ s) : Below a b x :=
  ⟨fun i m => h.bounds _ (e i m),fun i m => h.lo _ (e i m),fun i m => h.hi _ (e i m)⟩

theorem cancel {α : Type} (u v r w : List α) (l : u.length ≤ v.length)
    (e : u ++ r = v ++ w) : ∃ y, r = y ++ w := by
  induction u generalizing v with
  | nil => exact ⟨v,e⟩
  | cons i u ih =>
    cases v with
    | nil => simp at l
    | cons j v =>
      simp only [List.cons_append,List.cons.injEq] at e
      exact ih _ (Nat.le_of_succ_le_succ l) e.2

theorem rotate (e : (p++s)++z=x++(p++s)) : ∃ y, s++z=y++s := by
  rw [List.append_assoc,←List.append_assoc x p s] at e
  exact cancel p (x++p) _ _ (by simp) e

theorem Band.overlap (p : Band a b n s) (q : Below a b z) (e : s++z=x++s)
    (l : gauge [a,b] t ≤ n) (r : Word) (h : Reads t (flat s ++ (r++[4,4]))) :
    Reads t (flat (s++z) ++ (r++[4,4])) := by
  induction p generalizing t x with
  | nil =>
    simp only [flat,List.nil_append] at h ⊢
    obtain rfl := bottom (Nat.eq_zero_of_le_zero l) h
    exact (Power.append _ _ _).mpr ⟨_,free q.range,h⟩
  | @cons n u s top rest ih =>
    have g := h
    rw [flat_app,List.append_assoc,Power.append] at g
    obtain ⟨v,i,m⟩ := g
    have y := fall (even u) i
    rw [top.gauge_eq,top.gauge_eq] at y
    rcases y with rfl|d
    · have below : Below a b x := ((top.toBelow.append rest.bounded).append q).sub
        (fun j a => by rw [e];exact List.mem_append_left _ a)
      rw [e,flat_app,List.append_assoc]
      exact (Power.append _ _ _).mpr ⟨_,loop top below i,h⟩
    obtain ⟨y,k⟩ := rotate e
    rw [List.append_assoc,flat_app,List.append_assoc]
    exact (Power.append _ _ _).mpr ⟨_,i,ih k (by omega) m⟩

theorem Band.grow (p : Band a b n s) (q : Below a b z) (e : s++z=x++s)
    (l : k ≤ n) (u r : Word) : Extends k (u ++ flat s ++ r) (u ++ flat (s++z) ++ r) := by
  intro t g h
  rw [restore,Power.append] at h ⊢
  obtain ⟨v,m,i⟩ := h
  exact ⟨_,m,p.overlap q e
    (Nat.le_trans (upper (w:=[a,b]) (by simp) _) (Nat.le_trans (g.after _ m) l)) r i⟩

theorem erase_valid {u r : Word} (h : WordOK (u ++ flat (s++z) ++ r)) :
    WordOK (u ++ flat s ++ r) := by
  obtain ⟨l,v⟩ := h
  constructor
  · simp only [List.length_append,flat_size] at l ⊢
    omega
  rw [flat_app,←List.append_assoc] at v
  exact fun i m => v _ (((List.sublist_append_left (u++flat s) (flat z)).append_right r).subset m)

end Audit592.Coord.Lift
#print axioms Audit592.Coord.Lift.Band.grow
