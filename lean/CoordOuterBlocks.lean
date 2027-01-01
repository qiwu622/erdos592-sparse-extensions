import CoordOuterEnds

/-! 从首个奇位 3 向左切分。只在此首段内按位置区分 1 和 2。
反读一个偶长段时，每一对交换左右坐标，并把对的次序颠倒。 -/
namespace Audit592.Coord.Corner.Outer
open Threshold Pass
variable {w X : List Nat} {u v t p q r : Pairs} {x y k : Nat}

def mirror (p : Pairs) : Pairs := p.reverse.map Prod.swap

theorem mirror_flat (p : Pairs) : flat (mirror p) = (flat p).reverse := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    obtain ⟨x,y⟩ := i
    have h : mirror ((x,y)::p)=mirror p++[(y,x)] := by simp [mirror]
    rw [h,flat_app,ih]
    simp [flat]

theorem revCap (l : LastCap p k) : Cap (mirror p) k := by
  intro i m
  obtain ⟨j,n,rfl⟩ := List.mem_map.mp m
  exact l j (List.mem_reverse.mp n)
theorem revLast (c : Cap p k) : LastCap (mirror p) k := by
  intro i m
  obtain ⟨j,n,rfl⟩ := List.mem_map.mp m
  exact c j (List.mem_reverse.mp n)
theorem revHitL (l : HitR p k) : HitL (mirror p) k := by
  obtain ⟨a,x,m⟩ := l
  exact ⟨revCap a,x,List.mem_map.mpr ⟨(x,k),List.mem_reverse.mpr m,rfl⟩⟩
theorem revHitR (c : HitL p k) : HitR (mirror p) k := by
  obtain ⟨a,x,m⟩ := c
  exact ⟨revLast a,x,List.mem_map.mpr ⟨(k,x),List.mem_reverse.mpr m,rfl⟩⟩

theorem takeFront (e : w=flat p++X) (c : Cap p 1) : Front w X := by
  obtain ⟨u,t,rfl,h,d⟩ := low_even p (h:=2) (by decide)
  exact ⟨u,t,by rw [e,flat_app],fun i m => c i (List.mem_append.mpr (.inl m)),h,
    fun i m => c i (List.mem_append.mpr (.inr m)),fun i m => Nat.le_of_lt_succ (d i m)⟩

theorem weak_or_hit (u : LastCap p 2) : LastCap p 1 ∨ HitR p 2 := by
  by_cases h : ∃ i, (i,2)∈p
  · exact .inr ⟨u,h⟩
  left
  rintro ⟨x,y⟩ m
  have n : y≠2 := by intro e; subst y; exact h ⟨x,m⟩
  have k : y≤2 := u _ m
  change y≤1
  omega

theorem split_odd (u : Cap p 2) : Cap p 1 ∨
    ∃ l y s, p=l++(2,y)::s ∧ Cap l 1 := by
  by_cases h : ∃ i, (2,i)∈p
  · obtain ⟨l,y,s,e,t⟩ := first_odd p u h
    exact .inr ⟨l,y,s,e,fun i m => Nat.le_of_lt_succ (t i m)⟩
  left
  rintro ⟨x,y⟩ m
  have n : x≠2 := by intro e; subst x; exact h ⟨y,m⟩
  have k : x≤2 := u _ m
  change x≤1
  omega

theorem split_even (u : HitR p 2) :
    ∃ l x s, p=l++(x,2)::s ∧ LastCap l 1 := by
  induction p with
  | nil => simp [HitR] at u
  | cons i p ih =>
    obtain ⟨x,y⟩ := i
    by_cases e : y=2
    · subst y; exact ⟨[],x,p,rfl,by simp [LastCap]⟩
    obtain ⟨c,k,h⟩ := u
    obtain ⟨f,t⟩ := List.forall_mem_cons.mp c
    have m : (k,2) ∈ p := (List.mem_cons.mp h).resolve_left
      (fun g => e (congrArg Prod.snd g.symm))
    obtain ⟨l,j,s,rfl,lc⟩ := ih ⟨t,k,m⟩
    exact ⟨(x,y)::l,j,s,rfl,List.forall_mem_cons.mpr ⟨Nat.le_of_lt_succ (Nat.lt_of_le_of_ne f e),lc⟩⟩

theorem middle_at (hw : WordOK w) (o : OddAt w 3)
    (k : ∀ l x r, w=l++x::r → l.length%2=1 → x≤2)
    (e : w=flat v++2::X) (sz : X.length%2=0)
    (low : ∀ i ∈ X, i≤2) : Middle w (2::X) := by
  have d : Bounds v := bounded_flat fun i m => hw.2 _ (by rw [e]; simp [m])
  obtain ⟨b,m⟩ := o.pair
  obtain ⟨z,hz⟩ := even_pack (2::(X++[3])) (by simp; omega)
  have eq : flat (v++z)=w++[3] := by simp [flat_app,e,hz]
  have h : (3,b)∈v := by
    rcases List.mem_append.mp ((pair_mem eq).mpr m) with f|f
    · exact f
    obtain ⟨a,t,rfl⟩ := List.append_of_mem f
    have bad : 3 ∈ (flat (a++(3,b)::t)).dropLast := by
      rw [flat_app,flat,List.dropLast_append_of_ne_nil (by simp)]
      simp
    rw [hz,← List.cons_append,List.dropLast_concat] at bad
    have mem : 3 ∈ X := by simpa using bad
    exact False.elim (Nat.not_succ_le_self 2 (low _ mem))
  refine ⟨v,e,⟨d.firstCap,b,h⟩,?_⟩
  rintro ⟨x,y⟩ m
  obtain ⟨l,t,rfl⟩ := List.append_of_mem m
  exact k (flat l++[x]) y (flat t++2::X) (by simp [e,flat_app,flat]) (by simp [flat_size])

theorem below_flat (c : Cap p 1) (l : LastCap p 2) : ∀ i ∈ flat p, i≤2 := by
  induction p with
  | nil => simp [flat]
  | cons i p ih =>
    obtain ⟨x,y⟩ := i
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp c
    obtain ⟨g,h⟩ := List.forall_mem_cons.mp l
    exact List.forall_mem_cons.mpr ⟨Nat.le_trans a (by decide),List.forall_mem_cons.mpr ⟨g,ih b h⟩⟩

theorem moveMiddle (hw : WordOK w) (o : OddAt w 3)
    (k : ∀ l x r, w=l++x::r → l.length%2=1 → x≤2)
    (e : w=flat p++2::flat v) (c : Cap p 1) (l : LastCap p 2) :
    Middle w.reverse (2::flat (mirror p)) := by
  have hr : WordOK w.reverse := by simpa [WordOK] using hw
  apply middle_at hr (o.rev hw) _ (v:=mirror v) (by simp [e,mirror_flat])
    (by rw [flat_size]; omega)
  · simpa [mirror_flat] using below_flat c l
  intro a x b f n
  have z := hw.1
  have h := congrArg List.length f
  simp only [List.length_reverse,List.length_append,List.length_cons] at h
  apply k b.reverse x a.reverse _ (by rw [List.length_reverse]; omega)
  simpa using congrArg List.reverse f

end Audit592.Coord.Corner.Outer
#print axioms Audit592.Coord.Corner.Outer.moveMiddle
