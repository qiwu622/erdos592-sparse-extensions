import PackShape

/-! 对有限族染色同时抽取得到只依赖共同前缀和交织型的染色。 -/
namespace PackFinite
open PackTriangle
variable {n : Nat} {p : Shape n} {x y u v : Path n}

theorem Fits.both (h : Fits p x y) (k : Fits p u v) : Same x y u v ∧ Same y x v u := by
  induction p with
  | fork M =>
    rw [Fits] at h k
    have a := h.2.2.2.1.trans k.2.2.2.1.symm
    refine ⟨mat_same.mp a,fun i j => ?_⟩
    rw [← mat_gt h.2.2.1,← mat_gt k.2.2.1,a]
  | under p ih =>
    rw [Fits] at h k
    obtain ⟨s,t⟩ := ih h.2.2.2 k.2.2.2
    have extend {m : Nat} {x y u v : Path (m+1)} (a : Ordered x) (b : Ordered y)
        (c : Ordered u) (d : Ordered v) (e : x 0 = y 0) (f : u 0 = v 0)
        (p : Same (tl x) (tl y) (tl u) (tl v)) : Same x y u v := by
      intro i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · simp [e,f]
      · rw [e,f,ordered_reflect b,ordered_reflect d]
      · rw [← e,← f,ordered_reflect a,ordered_reflect c]
      exact p _ _
    exact ⟨extend h.1 h.2.1 k.1 k.2.1 h.2.2.1 k.2.2.1 s,
      extend h.2.1 h.1 k.2.1 k.1 h.2.2.1.symm k.2.2.1.symm t⟩

abbrev PairPos (n) := Bool × Fin n
def merge (x y : Path n) (i : PairPos n) := if i.1 then x i.2 else y i.2
theorem Fits.compare (h : Fits p x y) (k : Fits p u v) : OrderEq (merge x y) (merge u v) := by
  obtain ⟨a,b,_⟩ := h.base
  obtain ⟨c,d,_⟩ := k.base
  rintro ⟨i,r⟩ ⟨j,t⟩
  cases i <;> cases j <;> simp only [merge,ite_false,ite_true,Bool.false_eq_true]
  · rw [ordered_reflect b,ordered_reflect d]
  · exact (h.both k).2 r t
  · exact (h.both k).1 r t
  rw [ordered_reflect a,ordered_reflect c]

abbrev Graph (n) := Path n → Path n → Prop
def Uniform (G : Graph n) := ∀ p : Shape n, ∀ x y u v, Fits p x y → Fits p u v →
  (G x y ↔ G u v)
def pull {m} (G : Graph n) (f : Path m → Path n) : Graph m := fun x y => G (f x) (f y)
def substPath (s : Nat → Nat) (x : Path n) : Path n := s ∘ x

theorem subst_emb {s} (h : Rising s) : Emb (substPath (n:=n) s) := by
  intro x y xy
  induction n with
  | zero => exact xy
  | succ n ih =>
    rw [Lex] at xy ⊢
    exact xy.imp (fun t => h t) (fun q => ⟨congrArg s q.1,ih _ _ q.2⟩)

theorem normalize {k : Nat} (G : Fin k → Graph n) :
    ∃ s, Rising s ∧ ∀ i, Uniform (pull (G i) (substPath s)) := by
  let L := (List.finRange n).flatMap (fun i => [(true,i),(false,i)])
  have c : Covered L := by
    rintro ⟨b,i⟩
    exact List.mem_flatMap.mpr ⟨i,by simp,by cases b <;> simp⟩
  obtain ⟨R,r⟩ := tables n (L.length+1)
  let T : List (PairPos n → Fin (L.length+1)) :=
    R.flatMap (fun x => R.map (fun y z => if z.1 then x z.2 else y z.2))
  have t : Covered T := by
    intro z
    apply List.mem_flatMap.mpr
    refine ⟨fun i => z (true,i),r _,List.mem_map.mpr ⟨fun i => z (false,i),r _,?_⟩⟩
    funext a
    rcases a with ⟨b,i⟩
    cases b <;> rfl
  let P := fun i (z : PairPos n → Nat) => G i (fun j => z (true,j)) (fun j => z (false,j))
  obtain ⟨s,h,v⟩ := canon_all L c T t (List.finRange k) (by intro i; simp) P
  exact ⟨s,h,fun i _ _ _ _ _ a b => v i _ _ (a.compare b)⟩

def TriFree (G : Graph n) := ∀ x y z, G x y → G x z → G y z → False
def Hits (G : Graph n) :=
  ∀ S, Big S → ∃ x, S x ∧ ∃ y, S y ∧ Lex x y ∧ G x y
def Bad (G : Graph n) := TriFree G ∧ Hits G
def Forward (G : Graph n) := ∀ x, ∃ L : List (Path n), ∀ y, G x y → y ∈ L

theorem hits_emb {G : Graph n} : Hits G ↔
    ∀ f, Emb f → ∃ x y, Lex (f x) (f y) ∧ G (f x) (f y) := by
  constructor
  · intro h f hf
    obtain ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,s,t⟩ :=
      h (fun z => ∃ u, f u = z) (big_of_emb f hf (fun x => ⟨x,rfl⟩))
    exact ⟨x,y,s,t⟩
  intro h S b
  obtain ⟨f,p,q⟩ := b.copy
  obtain ⟨x,y,k,m⟩ := h f p
  exact ⟨_,q x,_,q y,k,m⟩

theorem lex_total (x y : Path n) : Lex x y ∨ x = y ∨ Lex y x := by
  induction n with
  | zero => exact .inr (.inl (empty_eq _ _))
  | succ n ih =>
    simp only [Lex]
    rcases Nat.lt_trichotomy (x 0) (y 0) with l|e|l
    · exact .inl (.inl l)
    · rcases ih (tl x) (tl y) with l|t|l
      · exact .inl (.inr ⟨e,l⟩)
      · exact .inr (.inl (by rw [← push_tl x,e,t,push_tl]))
      exact .inr (.inr (.inr ⟨e.symm,l⟩))
    exact .inr (.inr (.inl l))

theorem Lex.irrefl (x : Path n) : ¬ Lex x x :=
  Emb.large (f:=id) (fun _ _ h => h) x
theorem Emb.reflect {f : Path n → Path n} (h : Emb f) {x y} (t : Lex (f x) (f y)) :
    Lex x y := by
  rcases lex_total x y with p|e|q
  · exact p
  · subst y; exact (Lex.irrefl _ t).elim
  exact (Lex.irrefl _ (t.trans (h _ _ q))).elim

theorem Bad.pull {G : Graph n} (k : Bad G) {f} (h : Emb f) : Bad (PackFinite.pull G f) := by
  refine ⟨fun _ _ _ => k.1 _ _ _,hits_emb.mpr ?_⟩
  intro g p
  obtain ⟨x,y,u,v⟩ := hits_emb.mp k.2 _ (h.comp p)
  exact ⟨x,y,h.reflect u,v⟩

end PackFinite
#print axioms PackFinite.normalize
