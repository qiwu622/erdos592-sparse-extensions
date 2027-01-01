import CoordBudget

/-! 逆扫的充分性。由已完成路径恢复动作表，保持步数。 -/
namespace Audit592.Coord
open Codes

theorem push_good {t : List Nat} {a b i h : Nat} {ys : List Move} {r : Cursor}
    (g : Good t a b ys) (e : push t a b i h (readC t ys) = some r) :
    Good t a b (if i == a || i == b then prependRun Nat.max i h ys else ys) := by
  by_cases keep : (i == a || i == b) = true
  · simp only [keep,↓reduceIte,push] at e ⊢
    split at e
    · rename_i same
      simp only [readC] at same
      cases ys with
      | nil => simp at same
      | cons y ys =>
        obtain ⟨j,v⟩ := y
        simp only [Good] at g
        simp only [List.length_cons,Bool.and_eq_true,beq_iff_eq] at same
        have eq := same.2.trans g.2.1.symm
        subst j
        split at e
        · rename_i hi
          simp only [readC,Bool.or_eq_true,beq_iff_eq,List.length_cons] at hi
          have hh := hi.imp_right of_decide_eq_true
          simp only [prependRun,↓reduceIte,Good]
          refine ⟨g.1,g.2.1,?_,g.2.2.2⟩
          have hv := g.2.2.1
          unfold ok at *
          change _ ∨ max h v ≤ _
          omega
        · contradiction
    · rename_i same
      simp only [readC] at same
      split at e
      · rename_i add
        simp only [readC,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true] at add
        have p : prependRun Nat.max i h ys = (i,h)::ys := by
          cases ys with
          | nil => rfl
          | cons y ys =>
            obtain ⟨j,v⟩ := y
            simp only [Good] at g
            have ne : i ≠ j := by
              intro he
              exact same (by simp [he,g.2.1])
            simp [prependRun,ne]
        rw [p,Good]
        refine ⟨of_decide_eq_true add.1.1.2,add.1.2,add.2.imp_right of_decide_eq_true,g,?_⟩
        rintro j v zs rfl
        exact add.1.1.1
      · contradiction
  · simpa [keep] using g

theorem full_fits {t : List Nat} {a b : Nat} {ys : List Move}
    (g : Good t a b ys) (d : doneAt t ys = true) {p : Nat} (l : ys.length + p = t.length) :
    fits (actor a b p) (actor b a p) (t.drop p) ys = true := by
  induction ys generalizing p with
  | nil =>
    simp at l
    rw [l,List.drop_length]; rfl
  | cons y ys ih =>
    obtain ⟨i,h⟩ := y
    simp only [Good] at g
    simp only [List.length_cons] at l
    have lt : p < t.length := by omega
    have sub : t.length - (ys.length+1) = p := by omega
    have sw : ∀ x y, actor x y (p+1) = actor y x p := by
      intro x y
      unfold actor
      split <;> split <;> first | rfl | omega
    have dt : doneAt t ys = true := by
      cases ys with
      | nil => rfl
      | cons z zs => exact g.2.2.2.2 z.1 z.2 zs rfl
    have ft := ih g.2.2.2.1 dt (p:=p+1) (by omega)
    rw [sw,sw] at ft
    have eq := g.2.1
    rw [sub] at eq
    simp only [doneAt,target,sub,List.getElem?_eq_getElem lt,Option.getD_some,hit] at d
    rw [List.drop_eq_getElem_cons lt]
    simp only [fits,eq,beq_self_eq_true,d,ft,Bool.and_self]

theorem legal_insert {i h : Nat} {xs : List Move} (le : legal 3 xs = true)
    (hi : i < 3) (ne : i ≠ lastOf xs) (lo : 1 ≤ h) (up : h ≤ 3) :
    legal 3 ((i,h)::xs) = true := by
  have rest : legal i xs = true := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      obtain ⟨j,v⟩ := x
      change i ≠ j at ne
      simp only [legal,Bool.and_eq_true,bne_iff_ne] at le ⊢
      exact ⟨⟨⟨⟨le.1.1.1.1,Ne.symm ne⟩,le.1.1.2⟩,le.1.2⟩,le.2⟩
  simp [legal,hi,Nat.ne_of_lt hi,lo,up,rest]

theorem Walk.reconstruct {t : List Nat} {s : State} {n : Nat} (w : Walk t s n) :
    ∃ xs, xs.length = n ∧ legal 3 xs = true ∧ s = snapshot t xs ∧
      Good t 0 1 (tape 0 1 xs) ∧ Good t 0 2 (tape 0 2 xs) ∧ Good t 1 2 (tape 1 2 xs) := by
  induction w with
  | start => exact ⟨[],rfl,rfl,rfl,trivial,trivial,trivial⟩
  | @step s r n i h w e ih =>
    obtain ⟨xs,eq,l,rfl,gx,gy,gz⟩ := ih
    obtain ⟨hi,ne,lo,up,-,ex,ey,ez⟩ := next_parts e
    have x : Good t 0 1 (tape 0 1 ((i,h)::xs)) := push_good gx ex
    have y : Good t 0 2 (tape 0 2 ((i,h)::xs)) := push_good gy ey
    have z : Good t 1 2 (tape 1 2 ((i,h)::xs)) := push_good gz ez
    refine ⟨(i,h)::xs,by simp [eq],legal_insert l hi ne lo up,?_,x,y,z⟩
    have leg := (legal_front (legal_insert l hi ne lo up)).1
    simp only [next,snapshot,leg,↓reduceIte,(push_spec _ _ _ _ _ _ x).2,
      (push_spec _ _ _ _ _ _ y).2,(push_spec _ _ _ _ _ _ z).2] at e
    exact (Option.some.inj e).symm

def AlphabetOK (w : List Nat) :=
  w.length % 2 = 1 ∧ w.all (fun t => 1 ≤ t && t ≤ 3) = true

theorem exact_walk {w : List Nat} {n : Nat} (hw : AlphabetOK w) :
    (∃ xs, valid w xs = true ∧ xs.length = n) ↔
    ∃ s, Walk (pad w) s n ∧ s.complete (pad w) = true := by
  constructor
  · rintro ⟨xs,v,rfl⟩
    exact ⟨_,valid_walk v⟩
  · rintro ⟨s,walk,comp⟩
    obtain ⟨xs,len,l,rfl,x,y,z⟩ := walk.reconstruct
    simp only [State.complete,snapshot,readC,Bool.and_eq_true,beq_iff_eq] at comp
    obtain ⟨⟨⟨⟨⟨lx,ly⟩,lz⟩,dx⟩,dy⟩,dz⟩ := comp
    refine ⟨xs,?_,len⟩
    simp only [valid,Bool.and_eq_true,beq_iff_eq]
    exact ⟨⟨⟨⟨⟨hw.1,hw.2⟩,l⟩,full_fits x dx (p:=0) lx⟩,
      full_fits y dy (p:=0) ly⟩,full_fits z dz (p:=0) lz⟩

#print axioms exact_walk
end Audit592.Coord
