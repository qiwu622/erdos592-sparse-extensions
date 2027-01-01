import CoordOuterBlocks

/-! 深切口的构造。设 2 是首个奇位 2，其左方已有偶位 2。
BC 总可在此前最后一个偶位 2 处暂停。若从这个奇位 2 起又遇到偶位 2，
则另有一个更靠后的暂停点。 -/
namespace Audit592.Coord.Corner.Outer
open Threshold Pass
variable {w : List Nat} {p s t l r v : Pairs} {x y : Nat}

theorem rest (p t : Pairs) : ∃ b z, flat p++3::flat t=b::flat z := by
  cases p with
  | nil => exact ⟨3,t,rfl⟩
  | cons i p =>
    obtain ⟨x,y⟩ := i
    obtain ⟨z,h⟩ := even_pack (y::(flat p++3::flat t)) (by simp [flat_size]; omega)
    exact ⟨x,z,by rw [h]; rfl⟩

theorem getBend (bd : Bounds l) (c : Cap l 1) (h : HitR l 2)
    (k : Middle w (2::flat (mirror l))) : Bend w := by
  cases l with
  | nil => simp [HitR] at h
  | cons i l =>
    obtain ⟨x,y⟩ := i
    have a := List.forall_mem_cons.mp bd
    obtain ⟨b,d⟩ := List.forall_mem_cons.mp c
    have f : x=1 := Nat.le_antisymm b a.1.1.1
    subst x
    obtain ⟨g,j,m⟩ := h
    obtain ⟨u,z⟩ := List.forall_mem_cons.mp g
    refine ⟨mirror l,y,?_,⟨revCap z,a.1.2.1,u,?_⟩,revLast d⟩
    · simpa [mirror_flat,flat] using k
    rcases List.mem_cons.mp m with f|f
    · exact .inl (congrArg Prod.snd f.symm)
    exact .inr (revHitL (p:=l) ⟨z,j,f⟩).2

theorem getD (e : w=flat l++2::y::(flat s++3::flat t))
    (bd : Bounds l) (c : Cap l 1) (h : HitR l 2) : StartD w := by
  obtain ⟨a,x,b,f,k⟩ := split_even (p:=l.reverse)
    ⟨fun i m => h.1 i (List.mem_reverse.mp m),
      by obtain ⟨j,n⟩ := h.2; exact ⟨j,List.mem_reverse.mpr n⟩⟩
  have j : l=b.reverse++(x,2)::a.reverse := by simpa using congrArg List.reverse f
  rw [j] at e bd c
  have m : (x,2)∈b.reverse++(x,2)::a.reverse := by simp
  have hx : x=1 := Nat.le_antisymm (c _ m) (bd _ m).1.1
  subst x
  obtain ⟨z,g⟩ := even_pack (y::(flat s++3::flat t)) (by simp [flat_size]; omega)
  refine ⟨a.reverse,z,takeFront (p:=b.reverse) ?_ ?_,?_,?_⟩
  · simp [e,flat_app,flat,g]
  · exact fun i n => c i (List.mem_append.mpr (.inl n))
  · exact fun i n => c i (List.mem_append.mpr (.inr (List.mem_cons_of_mem _ n)))
  exact fun i n => k _ (List.mem_reverse.mp n)

theorem backD (e : w=flat l++2::1::(flat s++3::flat t)) (bd : Bounds l)
    (c : Cap l 1) (h : HitR l 2) (cs : Cap s 2) (ls : LastCap s 1) :
    BackD w.reverse := by
  have hl : HitL l 1 := by
    obtain ⟨x,m⟩ := h.2
    have f : x=1 := Nat.le_antisymm (c _ m) (bd _ m).1.1
    exact ⟨c,2,by rwa [← f]⟩
  refine ⟨mirror ((2,1)::s),mirror l,⟨mirror t,?_⟩,
    revCap (List.forall_mem_cons.mpr ⟨by decide,ls⟩),revHitR
      ⟨List.forall_mem_cons.mpr ⟨by decide,cs⟩,1,by simp⟩,
    ⟨mirror s,1,by simp [mirror]⟩,?_,revHitR hl⟩
  · simp [mirror_flat,flat,e]
  exact revCap h.1

theorem backE (e : w=flat l++2::y::(flat s++3::flat t)) (bd : Bounds l)
    (c : Cap l 1) (h : HitR l 2) (cs : Cap s 2) (ls : LastCap s 2) (hy : y≤2) :
    BackE w.reverse := by
  obtain ⟨a,x,b,rfl,k⟩ := split_even h
  have m : (x,2)∈a++(x,2)::b := by simp
  have hx : x=1 := Nat.le_antisymm (c _ m) (bd _ m).1.1
  subst x
  have ca : Cap a 1 := fun i n => c i (List.mem_append.mpr (.inl n))
  have cb : Cap b 1 := fun i n => c i (List.mem_append.mpr (.inr (List.mem_cons_of_mem _ n)))
  have lb : LastCap b 2 := fun i n => h.1 i (List.mem_append.mpr (.inr (List.mem_cons_of_mem _ n)))
  refine ⟨mirror (b++(2,y)::s),mirror a,⟨mirror t,?_⟩,revCap ?_,revHitR ⟨?_,y,by simp⟩,
    revCap k,revLast ca⟩
  · simp [mirror_flat,flat_app,flat,e]
  · intro i n
    rcases List.mem_append.mp n with j|j
    · exact lb _ j
    exact (show LastCap ((2,y)::s) 2 from List.forall_mem_cons.mpr ⟨hy,ls⟩) i j
  intro i n
  rcases List.mem_append.mp n with j|j
  · exact Nat.le_trans (cb _ j) (by decide)
  exact (show Cap ((2,y)::s) 2 from List.forall_mem_cons.mpr ⟨Nat.le_refl 2,cs⟩) i j

theorem getE (e : w=flat l++2::1::(flat s++3::flat t))
    (c : Cap l 1) (ds : Bounds s) (cs : Cap s 2) (hs : HitR s 2) :
    StartE w := by
  obtain ⟨a,x,b,rfl,k⟩ := split_even hs
  obtain ⟨j,z,g⟩ := rest b t
  have da : Bounds a := fun i m => ds _ (List.mem_append.mpr (.inl m))
  have h := EvenOne.shifted da k
  refine ⟨EvenOne.shift a++[(1,x)],j,z,takeFront (p:=l) ?_ c,?_,?_⟩
  · simp only [e,flat_app,flat,List.append_assoc,List.cons_append,g]
    rw [← List.cons_append, h]
    simp
  · intro i m
    rcases List.mem_append.mp m with n|n
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp n
      exact Nat.le_refl _
    simp at n
    rw [n]; exact Nat.le_refl _
  intro i m
  rcases List.mem_append.mp m with n|n
  · obtain ⟨j,r,rfl⟩ := List.mem_map.mp n
    exact cs _ (List.mem_append.mpr (.inl r))
  simp at n
  rw [n]; exact cs (x,2) (by simp)

end Audit592.Coord.Corner.Outer
#print axioms Audit592.Coord.Corner.Outer.getE
