import RecordGap

/-!
可数集上的向前关系若每点至多有 d 个后邻点，可用 d+1 种颜色正常着色。
有限部分从最小点递归，可数极限用逐列无界抽取。只需关系包含于良基关系。
-/
namespace BoundedForward
universe u
variable {X : Type u} {E r : X → X → Prop} {d : Nat}

def Bounded (E : X → X → Prop) (d : Nat) :=
  ∀ x, ∃ L : List X, L.length ≤ d ∧ ∀ y, E x y → y ∈ L

theorem missing (L : List Nat) (len : L.length ≤ d) : ∃ i ≤ d, i ∉ L := by
  apply Classical.byContradiction
  intro no
  have sub : List.range (d+1) ⊆ L := by
    intro x hx
    exact Classical.byContradiction fun ne => no ⟨x,Nat.le_of_lt_succ (List.mem_range.mp hx),ne⟩
  have bad := List.nodup_range.length_le_of_subset sub
  rw [List.length_range] at bad
  omega

theorem finite (wf : WellFounded r) (forward : ∀ x y, E x y → r x y)
    (deg : Bounded E d) (l : List X) :
    ∃ f : X → Nat, (∀ x, f x ≤ d) ∧ ∀ x ∈ l, ∀ y ∈ l, E x y → f x ≠ f y := by
  classical
  suffices ∀ n, l.length ≤ n → ∃ f : X → Nat, (∀ x, f x ≤ d) ∧
      ∀ x ∈ l, ∀ y ∈ l, E x y → f x ≠ f y from this _ (Nat.le_refl _)
  intro n
  induction n generalizing l with
  | zero =>
    intro hl
    have nil := List.eq_nil_of_length_eq_zero (show l.length = 0 by omega)
    exact ⟨fun _ => 0,fun _ => Nat.zero_le _,fun x hx => by simp [nil] at hx⟩
  | succ n ih =>
    intro hl
    by_cases present : ∃ x, x ∈ l
    · obtain ⟨a,ha,first⟩ := RecordGap.least wf present
      have len : (l.erase a).length ≤ n := by
        rw [List.length_erase_of_mem ha]
        omega
      obtain ⟨f,range,good⟩ := ih _ len
      obtain ⟨L,size,cover⟩ := deg a
      obtain ⟨k,hk,miss⟩ := missing (L.map f) (by rw [List.length_map]; exact size)
      refine ⟨fun x => if x = a then k else f x,fun x => by dsimp only; split; exact hk; exact range x,?_⟩
      intro x hx y hy edge
      have ny : y ≠ a := by
        intro eq
        subst y
        exact first x (forward _ _ edge) hx
      dsimp only
      rw [ite_eq_right ny]
      split
      · rename_i eq
        subst x
        intro eq
        exact miss (List.mem_map.mpr ⟨y,cover y edge,eq.symm⟩)
      rename_i nx
      exact good _ ((List.mem_erase_of_ne nx).mpr hx) _
        ((List.mem_erase_of_ne ny).mpr hy) edge
    exact ⟨fun _ => 0,fun _ => Nat.zero_le _,fun x hx => (present ⟨x,hx⟩).elim⟩

def Often (P : Nat → Prop) := ∀ n, ∃ k > n, P k

theorem stabilize {P : Nat → Prop} (high : Often P) (f : Nat → Nat)
    (bound : ∀ n, f n ≤ d) : ∃ k ≤ d, Often (fun n => P n ∧ f n = k) := by
  have aux (m : Nat) (h : Often (fun n => P n ∧ f n ≤ m)) :
      ∃ k ≤ m, Often (fun n => P n ∧ f n = k) := by
    induction m with
    | zero =>
      refine ⟨0,Nat.le_refl _,?_⟩
      intro n
      obtain ⟨t,p,q,r⟩ := h n
      exact ⟨t,p,q,by omega⟩
    | succ m ih =>
      by_cases top : Often (fun n => P n ∧ f n = m+1)
      · exact ⟨_,Nat.le_refl _,top⟩
      obtain ⟨u,low⟩ := Classical.not_forall.mp top
      have keep : Often (fun n => P n ∧ f n ≤ m) := by
        intro n
        obtain ⟨t,p,q,r⟩ := h (n+u)
        have ne : f t ≠ m+1 := fun eq => low ⟨t,by omega,q,eq⟩
        exact ⟨t,by omega,q,by omega⟩
      obtain ⟨k,b,v⟩ := ih keep
      exact ⟨k,by omega,v⟩
  exact aux d fun n => by
    obtain ⟨t,p,q⟩ := high n
    exact ⟨t,p,q,bound _⟩

theorem countable (wf : WellFounded r) (forward : ∀ x y, E x y → r x y)
    (deg : Bounded E d) (enum : Nat → X) (idx : X → Nat)
    (key : ∀ x y, E x y → enum (idx x) = x ∧ enum (idx y) = y) :
    ∃ f : X → Nat, (∀ x, f x ≤ d) ∧ ∀ x y, E x y → f x ≠ f y := by
  let L n := (List.range n).map enum
  let c n := Classical.choose (finite wf forward deg (L n))
  have spec n : (∀ x, c n x ≤ d) ∧ ∀ x ∈ L n, ∀ y ∈ L n, E x y → c n x ≠ c n y :=
    Classical.choose_spec (finite wf forward deg (L n))
  let A := {P : Nat → Prop // Often P}
  have pick (i : Nat) (s : A) := stabilize s.property
    (fun n => c n (enum i)) (d:=d) (fun n => (spec n).1 _)
  let v i s := Classical.choose (pick i s)
  let step (i : Nat) (s : A) : A :=
    ⟨fun n => s.val n ∧ c n (enum i) = v i s,(Classical.choose_spec (pick i s)).2⟩
  let state : Nat → A := Nat.rec ⟨fun _ => True,fun n => ⟨n+1,by omega,trivial⟩⟩ step
  have mono (i j : Nat) (le : i ≤ j) (m : Nat) (inJ : (state j).val m) : (state i).val m := by
    induction j with
    | zero => have eq : i=0 := by omega
              subst i; exact inJ
    | succ j ih =>
      by_cases eq : i=j+1
      · subst i; exact inJ
      exact ih (by omega) inJ.1
  let f := fun x => v (idx x) (state (idx x))
  refine ⟨f,fun x => (Classical.choose_spec (pick (idx x) _)).1,?_⟩
  intro x y edge eq
  let n := idx x + idx y + 1
  obtain ⟨m,gt,good⟩ := (state n).property n
  have read (z : X) (hz : idx z < n) (p : enum (idx z) = z) :
      z ∈ L m ∧ c m z = f z := by
    have h : c m (enum (idx z)) = f z := (mono (idx z + 1) n hz m good).2
    rw [p] at h
    exact ⟨List.mem_map.mpr ⟨idx z,List.mem_range.mpr (Nat.lt_trans hz gt),p⟩,h⟩
  obtain ⟨ex,ey⟩ := key x y edge
  obtain ⟨mx,fx⟩ := read x (by unfold n; omega) ex
  obtain ⟨my,fy⟩ := read y (by unfold n; omega) ey
  exact (spec m).2 _ mx _ my edge (fx.trans (eq.trans fy.symm))

end BoundedForward
#print axioms BoundedForward.finite
#print axioms BoundedForward.countable
