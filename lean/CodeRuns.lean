import CodeBlocks

/-! 删除未入选角色的动作，连接相邻同角色动作，得到真实整数并集的极大游程。 -/
namespace Audit592.Codes

variable {α β : Type} [DecidableEq α]

def prependRun (op : β → β → β) (a : α) (x : β) : List (α × β) → List (α × β)
  | [] => [(a,x)]
  | (b,y)::ys => if a = b then (a,op x y)::ys else (a,x)::(b,y)::ys

def project (op : β → β → β) (keep : α → Bool) : List (α × β) → List (α × β)
  | [] => []
  | (a,x)::xs => if keep a then prependRun op a x (project op keep xs) else project op keep xs

def Alternates : List α → Prop
  | [] => True
  | [_] => True
  | a::b::l => a ≠ b ∧ Alternates (b::l)

variable {op : β → β → β} {keep : α → Bool} {a b : α} {x : β} {ts : List (α × β)}

theorem prependRun.alternates (alt : Alternates (ts.map Prod.fst)) :
    Alternates ((prependRun op a x ts).map Prod.fst) := by
  cases ts with
  | nil => trivial
  | cons t ts =>
    rcases t with ⟨b,y⟩
    by_cases e : a = b
    · subst b
      simpa [prependRun] using alt
    · simp only [prependRun,e,↓reduceIte,List.map_cons,Alternates]
      exact ⟨e,alt⟩

theorem project.alternates (op : β → β → β) (keep : α → Bool) (ts : List (α × β)) :
    Alternates ((project op keep ts).map Prod.fst) := by
  induction ts with
  | nil => trivial
  | cons t ts ih =>
    rcases t with ⟨a,x⟩
    rw [project]
    split
    · exact prependRun.alternates ih
    · exact ih

def joinWords (xs ys : List Nat) := xs ++ ys

abbrev runs (keep : α → Bool) (L : List (Block α)) := project joinWords keep L

variable {L : List (Block α)} {xs : List Nat}

theorem contents_prependRun (a : α) (xs : List Nat) (L : List (Block α)) :
    contents (prependRun joinWords a xs L) = xs ++ contents L := by
  cases L with
  | nil => rfl
  | cons t L =>
    rcases t with ⟨b,ys⟩
    by_cases e : a = b <;> simp [prependRun,e,contents,joinWords]

theorem runs.sublist (keep : α → Bool) (L : List (Block α)) :
    (contents (runs keep L)).Sublist (contents L) := by
  induction L with
  | nil => exact .slnil
  | cons p L ih =>
    rcases p with ⟨a,xs⟩
    change (contents (project _ _ _)).Sublist (xs ++ contents L)
    rw [project]
    split
    · rw [contents_prependRun]; exact ih.append_left _
    · exact ih.trans (List.sublist_append_right _ _)

theorem runs.nonempty (keep : α → Bool) (h : ∀ bl ∈ L, bl.2 ≠ []) :
    ∀ bl ∈ runs keep L, bl.2 ≠ [] := by
  induction L with
  | nil => simp [runs,project]
  | cons p L ih =>
    rcases p with ⟨a,xs⟩
    obtain ⟨nx,ne⟩ := List.forall_mem_cons.mp h
    have tail := ih ne
    change xs ≠ [] at nx
    change ∀ bl ∈ project _ _ _, _
    rw [project]
    split
    · unfold runs at tail
      generalize project joinWords keep L = rest at tail ⊢
      cases rest with
      | nil => simpa [prependRun] using nx
      | cons t ts =>
        rcases t with ⟨b,ys⟩
        by_cases eq : a = b
        · rw [prependRun,ite_eq_left eq]
          exact List.forall_mem_cons.mpr ⟨by simp [joinWords,nx],(List.forall_mem_cons.mp tail).2⟩
        · rw [prependRun, ite_eq_right eq]
          exact List.forall_mem_cons.mpr ⟨nx,tail⟩
    · exact tail

def integers (a : α) (L : List (Block α)) := (blocksOf a L).flatten

theorem integers_cons (a b : α) (xs : List Nat) (L : List (Block α)) :
    integers a ((b,xs)::L) = if b = a then xs ++ integers a L else integers a L := by
  by_cases eq : b = a
  · subst b; simp [integers,blocksOf_cons_same]
  · simp [integers,blocksOf_cons_diff eq,eq]

theorem integers_prependRun (a b : α) (xs : List Nat) (L : List (Block α)) :
    integers a (prependRun joinWords b xs L) = integers a ((b,xs)::L) := by
  cases L with
  | nil => rfl
  | cons p L =>
    rcases p with ⟨c,ys⟩
    by_cases eq : b = c
    · subst c; by_cases e : b = a <;> simp [prependRun,integers_cons,e,joinWords]
    · rw [prependRun,ite_eq_right eq]

theorem runs.kept (a : α) (keep : α → Bool) (L : List (Block α)) :
    integers a (runs keep L) = if keep a then integers a L else [] := by
  induction L with
  | nil => simp [runs,project,integers,blocksOf]
  | cons p L ih =>
    rcases p with ⟨b,xs⟩
    unfold runs at ih ⊢
    rw [project]
    by_cases e : b = a
    · subst b
      cases h : keep a <;> simp [h,integers_prependRun,integers_cons,ih]
    · cases h : keep b <;> simp [integers_prependRun,integers_cons,ih,e]

/-- 用非空、全局顺序、角色交替和各词逐项相等刻画真实的极大游程表。 -/
structure RunList (keep : α → Bool) (u : α → Tree) (L : List (Block α)) : Prop where
  nonempty : ∀ bl ∈ L, bl.2 ≠ []
  ordered : (contents L).Pairwise (· < ·)
  alternates : Alternates (L.map Prod.fst)
  words : ∀ a, integers a L = if keep a then preorder (u a) else []

theorem runs.real {u : α → Tree} (nonempty : ∀ bl ∈ L, bl.2 ≠ [])
    (ord : (contents L).Pairwise (· < ·)) (eq : ∀ a, integers a L = preorder (u a))
    (keep : α → Bool) : RunList keep u (runs keep L) :=
  ⟨runs.nonempty keep nonempty,ord.sublist (runs.sublist ..),project.alternates ..,
    fun a => by rw [runs.kept,eq]⟩

end Audit592.Codes
#print axioms Audit592.Codes.runs.real
