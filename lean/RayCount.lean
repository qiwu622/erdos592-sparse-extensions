import RayWords

/-! 按最后一次读到的符号分两态计数，不同编码不会因轨迹合并而重复。 -/
namespace Audit592.Coord.Ray.Blocks

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => fib n + fib (n+1)

def pushAll (a : Nat) (s : List (List Nat)) := s.map (a :: ·)
def codes : Nat → Bool → List (List Nat)
  | 0, _ => [[]]
  | n+1, b =>
    pushAll 1 (codes n false) ++ pushAll 3 (codes n true) ++
      (if b then [] else pushAll 2 (codes n false))

variable {a d n : Nat} {b : Bool} {u v : List (List Nat)} {s : List Nat}

theorem pushed : s ∈ pushAll a u ↔ ∃ t ∈ u, s = a::t := by
  simp only [pushAll,List.mem_map,eq_comm]

theorem mem_code : s ∈ codes n b ↔ s.length = n ∧ Code b s := by
  induction n generalizing s b with
  | zero =>
    rw [codes,List.mem_singleton,List.length_eq_zero_iff]
    exact ⟨fun h => ⟨h,h.symm ▸ Code.stop⟩,And.left⟩
  | succ n ih =>
    rw [codes,List.mem_append,List.mem_append,pushed,pushed]
    constructor
    · rintro ((⟨t,e,rfl⟩|⟨t,e,rfl⟩)|h)
      · obtain ⟨l,k⟩ := ih.mp e
        exact ⟨by simp [l],.more (.inl rfl) k⟩
      · obtain ⟨l,k⟩ := ih.mp e
        exact ⟨by simp [l],.more (.inr (.inr rfl)) k⟩
      · cases b with
        | true => contradiction
        | false =>
          obtain ⟨t,e,rfl⟩ := pushed.mp h
          obtain ⟨l,k⟩ := ih.mp e
          exact ⟨by simp [l],.more (.inr (.inl ⟨rfl,rfl⟩)) k⟩
    rintro ⟨l,c⟩
    cases c with
    | stop => contradiction
    | @more a b s e k =>
      have m := ih.mpr ⟨Nat.succ.inj l,k⟩
      rcases e with rfl|⟨rfl,rfl⟩|rfl
      · exact .inl (.inl ⟨_,m,rfl⟩)
      · exact .inr (pushed.mpr ⟨_,m,rfl⟩)
      exact .inl (.inr ⟨_,m,rfl⟩)

theorem nodup_of_inj {α β : Type} {f : α → β} {z : List α}
    (g : ∀ {x y}, f x = f y → x = y) (p : z.Nodup) : (z.map f).Nodup :=
  List.pairwise_map.mpr (p.imp_of_mem fun _ _ h e => h (g e))

theorem uniquePush (a : Nat) (h : u.Nodup) : (pushAll a u).Nodup :=
  nodup_of_inj (f:=(a::·)) (fun e => (List.cons.inj e).2) h

theorem separate (e : a ≠ d) (x) (p : x ∈ pushAll a u) (y) (q : y ∈ pushAll d v) :
    x ≠ y := by
  obtain ⟨_,_,rfl⟩ := pushed.mp p
  obtain ⟨_,_,rfl⟩ := pushed.mp q
  exact fun h => e (List.cons.inj h).1

theorem distinct (n : Nat) (b : Bool) : (codes n b).Nodup := by
  induction n generalizing b with
  | zero => simp [codes]
  | succ n ih =>
    rw [codes]
    have h := List.nodup_append.mpr
      ⟨uniquePush 1 (ih false),uniquePush 3 (ih true),separate (by decide)⟩
    cases b with
    | true => simpa using h
    | false =>
      refine List.nodup_append.mpr ⟨h,uniquePush 2 (ih false),?_⟩
      intro x p y q
      change y ∈ pushAll 2 _ at q
      rcases List.mem_append.mp p with g|g
      · exact separate (by decide) x g y q
      exact separate (by decide) x g y q

theorem count (n : Nat) : (codes n true).length = fib (2*n+1) ∧
    (codes n false).length = fib (2*n+2) := by
  induction n with
  | zero => constructor <;> rfl
  | succ n ih =>
    have h : fib (2*n+3) = fib (2*n+1) + fib (2*n+2) := by rw [fib]
    have k : fib (2*n+4) = fib (2*n+2) + fib (2*n+3) := by rw [fib]
    simp only [codes,pushAll,List.length_append,List.length_map,↓reduceIte,Bool.false_eq_true,
      List.length_nil,ih.1,ih.2,show 2*(n+1)+1=2*n+3 by omega,show 2*(n+1)+2=2*n+4 by omega]
    omega

def batch (n : Nat) := (codes n true).map make
theorem batch_spec (n : Nat) :
    (batch n).Nodup ∧ (batch n).length = fib (2*n+1) ∧
    ∀ w ∈ batch n, w.length = 141+2*n ∧ Trace base allowed 0 (pad w).reverse := by
  refine ⟨nodup_of_inj inject (distinct n true),by rw [batch,List.length_map,(count n).1],?_⟩
  intro w h
  obtain ⟨s,e,rfl⟩ := List.mem_map.mp h
  obtain ⟨l,c⟩ := mem_code.mp e
  exact ⟨by rw [size,l],traced c⟩

theorem nonempty (n : Nat) : make (List.replicate n 1) ∈ batch n := by
  have h : ∀ b, Code b (List.replicate n 1) := by
    induction n with
    | zero => exact fun _ => .stop
    | succ n ih =>
      intro b
      rw [List.replicate_succ]
      exact .more (.inl rfl) (ih _)
  exact List.mem_map.mpr ⟨_,mem_code.mpr ⟨List.length_replicate,h _⟩,rfl⟩

end Audit592.Coord.Ray.Blocks
#print axioms Audit592.Coord.Ray.Blocks.batch_spec
#print axioms Audit592.Coord.Ray.Blocks.nonempty
