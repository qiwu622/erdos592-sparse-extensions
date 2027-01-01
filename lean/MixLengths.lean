import MixInverse

/-! 固定每条指令的换对语义。把 MixStep 至 MixProgram 的构造加强到长度等式，
旧模块的上界仍供已检查的直接域使用。每条指令增加一次换对。
不预设可达换对数的集合是区间。 -/
namespace Audit592.Coord.Mix.Spectrum
open Codes Corner Threshold Inverse
variable {a b c x y z h k n : Nat} {X Y Z T : Word} {u v w : Bool}
variable {d : Block} {s : List Rule} {f : Bool}

def Exact (a b c : Nat) (u v w : Bool) (X Y Z : Word) (n : Nat) : Prop :=
  ∃ s : Play, legal 3 s=true ∧ (∀ h t, s=(c,h)::t → False) ∧
    View a b u X s ∧ View a c v Y s ∧ View b c w Z s ∧
    X.length+Y.length+Z.length = s.length+2+n

theorem keep (o : Order3 a b c) (d : 1≤h ∧ h≤3) (m : Match u x h)
    (le : y=4 ∨ h≤y) {z : Bool} (gate : z=true → v=true ∨ y=4 ∨ y=h)
    (r : Exact b a c false w z X Z (y::Y) n) : Exact a b c u v w (x::X) (y::Y) Z n := by
  obtain ⟨s,g,_,f,j,k,l⟩ := r
  refine ⟨(a,h)::s,push o.la d g (head_ne f o.ab),?_,add o.ab m f,
    retain le gate k,skip o.ab o.ac j _,?_⟩
  · intro i t e; exact o.ac (congrArg Prod.fst (List.cons.inj e).1)
  simp only [List.length_cons] at l ⊢
  omega

theorem switch (o : Order3 a b c) (d : 1≤h ∧ h≤3) (m : Match u x h) (p : Match v y h)
    (r : Exact b c a w false false Z X Y n) : Exact a b c u v w (x::X) (y::Y) Z (n+1) := by
  obtain ⟨s,g,ne,f,j,k,l⟩ := r
  refine ⟨(a,h)::s,push o.la d g ne,?_,add o.ab m j,add o.ac p k,skip o.ab o.ac f _,?_⟩
  · intro i t e; exact o.ac (congrArg Prod.fst (List.cons.inj e).1)
  simp only [List.length_cons]
  omega

theorem two (o : Order3 a b c) (hx : 1≤x ∧ x≤4) (hy : 1≤y ∧ y≤4) :
    Exact a b c u v w [x,y] [4] [4] 0 := by
  obtain ⟨la,lb,_,ab,ac,bc⟩ := o
  have ma : Match u x (min x 3) := by
    by_cases p : x=4
    · exact .inl p
    exact .inr ⟨by omega,.inr (by omega)⟩
  have mb : y=4 ∨ y=min y 3 := by omega
  have f : fits b a [y] [(b,min y 3)]=true := by
    simp only [fits,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq]
    exact ⟨⟨True.intro,mb⟩,True.intro⟩
  refine ⟨[(a,min x 3),(b,min y 3)],?_,?_,⟨x,[y],_,_,rfl,?_,ma,f⟩,
    ⟨4,[],min x 3,[],rfl,?_,.inl rfl,rfl⟩,⟨4,[],min y 3,[],rfl,?_,.inl rfl,rfl⟩,rfl⟩
  · simp only [legal,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne]
    exact ⟨⟨⟨⟨la,by omega⟩,by omega⟩,by omega⟩,⟨⟨⟨lb,ab.symm⟩,by omega⟩,by omega⟩,True.intro⟩
  · intro i t e; exact ac (congrArg Prod.fst (List.cons.inj e).1)
  · simp [tape,project,prependRun,ab]
  · simp [tape,project,prependRun,ab.symm,bc]
  · simp [tape,project,prependRun,ab,ac]

theorem finish (o : Order3 a b c) (r : Range X) (l : 2≤X.length) :
    Exact a b c u v w X [4] [4] 0 := by
  induction X generalizing a b u v w with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨hx,r'⟩ := List.forall_mem_cons.mp r
    by_cases g : 2≤xs.length
    · have m : Match u x (min x 3) := by
        by_cases p : x=4
        · exact .inl p
        exact .inr ⟨by omega,.inr (by omega)⟩
      exact keep o ⟨by omega,by omega⟩ m (.inl rfl) (z:=false) (by simp) (ih o.stay r' g)
    cases xs with
    | nil => contradiction
    | cons y ys =>
      cases ys with
      | nil => exact two o hx (r' _ (by simp))
      | cons => simp at g

def after (a b c : Nat) (d : Block) (T Y Z : Word) (y z n : Nat) : Prop :=
  if d.stop then Exact b c a d.out false false (z::Z) T Y n
  else Exact a c b d.out false false (y::Y) T Z n

theorem segment_eq (e : Segment d X T) (o : Order3 a b c)
    (fy : test d.p d.req y) (fz : test d.q d.req' z) (hy : y≤4) (hz : z≤4)
    (r : after a b c d T Y Z y z n) :
    Exact a b c d.first (d.u && d.req) (d.v && d.req') X (y::Y) (z::Z) (n+1) := by
  induction e generalizing a b y z Y Z with
  | @endAt d x X g k =>
    have s : d.stop=true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp k).1).1
    have eq : (d.v && d.req')=d.out := by
      have h := (Bool.and_eq_true_iff.mp k).2
      cases u : d.out <;> simp [Block.req',s,u] at h ⊢
      exact h
    simp only [after,s,↓reduceIte] at r
    rw [eq]
    exact switch o (bounds g).1 (bounds g).2 (last_side fy hy k) r
  | @more d x X T g _ ih =>
    have e : (d.next x).req = d.req' := rfl
    have j : (d.next x).req' = d.req := by simp [Block.next,Block.req,Block.req']
    have h : after b a c (d.next x) T Z Y z y n := by
      cases m : d.stop <;> simp [after,Block.next,m] at r ⊢ <;> exact r
    have q := ih o.stay (by rw [e]; exact fz) (by rw [j]; exact fy) hz hy h
    rw [j] at q
    exact keep o (bounds g).1 (bounds g).2 (guard_max fy x) (limit_side fy hy x) q

theorem compile_eq (o : Order3 a b c) (r : All (compile s f) X Y Z) :
    Exact a b c f false false X Y Z s.length := by
  induction s generalizing a b c X Y Z f with
  | nil =>
    simp only [All,compile,Reads] at r
    obtain ⟨⟨g,h⟩,rfl,rfl⟩ := r
    exact finish o g h
  | cons j s ih =>
    obtain ⟨stop,g,p,q⟩ := j
    cases stop
    · simp only [All,compile,Rule.start,Bool.false_eq_true,↓reduceIte,Reads] at r
      obtain ⟨⟨T,t,r⟩,⟨y,Y,rfl,hy,k,l⟩,z,Z,rfl,hz,j',h⟩ := r
      have m := ih o.stay.turn (f:=g) (X:=y::Y) (Y:=T) (Z:=Z) ⟨l,r,h⟩
      exact segment_eq t o k j' hy hz m
    · simp only [All,compile,Rule.start,↓reduceIte,Reads] at r
      obtain ⟨⟨T,t,r⟩,⟨y,Y,rfl,hy,k,l⟩,z,Z,rfl,hz,j',h⟩ := r
      have m := ih o.turn (f:=g) (X:=z::Z) (Y:=T) (Z:=Y) ⟨h,r,l⟩
      have e : (!true || g)=g := rfl
      have k' : test q (!true || g) z := by rwa [e]
      exact segment_eq t o k k' hy hz m


theorem compile_length (hw : WordOK X)
    (r : All (compile s false) (pad X) (pad X) (pad X)) :
    ∃ v, valid X v = true ∧ turns v = s.length ∧
      v.length + 2 + s.length = 3 * (X.length + 4) := by
  obtain ⟨v,g,_,a,b,c,e⟩ := compile_eq (a:=0) (b:=1) (c:=2) (by constructor <;> decide) r
  have ok : valid X v = true := by
    simp only [valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq]
    exact ⟨⟨⟨⟨⟨hw.1,hw.2⟩,g⟩,a.done⟩,b.done⟩,c.done⟩
  have h := (cost_formula ok).1
  have l : (pad X).length = X.length+4 := by simp [pad] <;> omega
  exact ⟨v,ok,by omega,by omega⟩

theorem turns_iff (hw : WordOK X) :
    (∃ v, valid X v = true ∧ turns v = n) ↔ Program false (pad X) (pad X) (pad X) n := by
  constructor
  · rintro ⟨v,g,rfl⟩
    exact extract g
  rintro ⟨s,rfl,_,r⟩
  obtain ⟨v,g,t,_⟩ := compile_length hw r
  exact ⟨v,g,t⟩

theorem length_iff (hw : WordOK X) (l : Nat) :
    (∃ v, valid X v = true ∧ v.length = l) ↔
    ∃ n, l+2+n = 3*(X.length+4) ∧ Program false (pad X) (pad X) (pad X) n := by
  constructor
  · rintro ⟨v,g,rfl⟩
    have c := (cost_formula g).1
    have k : (pad X).length = X.length+4 := by simp [pad] <;> omega
    exact ⟨_,by rw [← k,c],extract g⟩
  rintro ⟨_,e,s,rfl,_,r⟩
  obtain ⟨v,g,_,k⟩ := compile_length hw r
  exact ⟨v,g,by omega⟩

end Audit592.Coord.Mix.Spectrum
#print axioms Audit592.Coord.Mix.Spectrum.compile_length
#print axioms Audit592.Coord.Mix.Spectrum.turns_iff
#print axioms Audit592.Coord.Mix.Spectrum.length_iff
