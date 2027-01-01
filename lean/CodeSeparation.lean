import CodePriority

/-! 半开区间在真实编码上的极大值。端点直接使用严格递增的坐标整数。 -/
namespace Audit592.Codes

structure PeakBetween (w : Trace) (x y : Nat) (d : Score) : Prop where
  attains : ∃ p ∈ w, x ≤ p.1 ∧ p.1 < y ∧ p.2 = d
  upper : ∀ p ∈ w, x ≤ p.1 → p.1 < y → p.2.Below d

variable {s t w : Trace} {x y z : Nat} {c d e : Score}

theorem PeakBetween.unique (a : PeakBetween w x y c) (b : PeakBetween w x y d) : c = d := by
  obtain ⟨p,hp,l,r,rfl⟩ := a.attains
  obtain ⟨q,hq,u,v,rfl⟩ := b.attains
  exact Score.antisymm (b.upper _ hp l r) (a.upper _ hq u v)

theorem PeakBetween.concat (a : PeakBetween w x y c) (b : PeakBetween w y z d) :
    PeakBetween w x z (c.join d) := by
  obtain ⟨p,hp,l,r,rfl⟩ := a.attains
  obtain ⟨q,hq,u,v,rfl⟩ := b.attains
  constructor
  · unfold Score.join
    split
    · exact ⟨q,hq,by omega,v,rfl⟩
    · exact ⟨p,hp,l,by omega,rfl⟩
  · intro k hk lk rk
    rcases Nat.lt_or_ge k.1 y with h | h
    · exact Score.trans (a.upper _ hk lk h) (Score.le_join _ _).1
    · exact Score.trans (b.upper _ hk h rk) (Score.le_join _ _).2

theorem exists_entry {x : Nat} {s : Trace} (h : x ∈ keys s) : ∃ p ∈ s, p.1 = x :=
  List.mem_map.mp h

/-- 两个端点都落在同一个连续子词内，外接的前后段不影响极大值。 -/
theorem PeakBetween.append_right (a : PeakBetween s x y c) (hy : y ∈ keys s)
    (ord : Ordered (s ++ t)) : PeakBetween (s ++ t) x y c := by
  obtain ⟨q,hq,rfl⟩ := exists_entry hy
  obtain ⟨p,hp,h⟩ := a.attains
  refine ⟨⟨p,List.mem_append_left _ hp,h⟩, ?_⟩
  intro k hk l r
  rcases List.mem_append.mp hk with h | h
  · exact a.upper k h l r
  · have := (ordered_append ord).2.2 _ hq _ h; omega

theorem PeakBetween.append_left (a : PeakBetween t x y c) (hx : x ∈ keys t)
    (ord : Ordered (s ++ t)) : PeakBetween (s ++ t) x y c := by
  obtain ⟨q,hq,rfl⟩ := exists_entry hx
  obtain ⟨p,hp,h⟩ := a.attains
  refine ⟨⟨p,List.mem_append_right _ hp,h⟩, ?_⟩
  intro k hk l r
  rcases List.mem_append.mp hk with h | h
  · have := (ordered_append ord).2.2 _ h _ hq; omega
  · exact a.upper k h l r

/-- 左孩子末坐标取到分叉值。右孩子的末边界始终在区间外。 -/
theorem cross_peak (ord : Ordered (s ++ t)) (left : Bounded s c c) (right : Bounded t c e)
    (hx : x ∈ keys s) (hy : y ∈ keys t) : PeakBetween (s ++ t) x y c := by
  obtain ⟨p,hp,rfl⟩ := exists_entry hx
  obtain ⟨q,hq,rfl⟩ := exists_entry hy
  obtain ⟨k,hk,ke,high⟩ := left.last
  refine ⟨⟨k,List.mem_append_left _ hk,high _ hp,(ordered_append ord).2.2 _ hk _ hq,ke⟩,?_⟩
  intro i hi _ r
  rcases List.mem_append.mp hi with h | h
  · exact left.all (ordered_append ord).1 (Score.refl _) _ h
  · exact right.interior _ h _ hq r

/-- 逐对相邻切点的极大值列表，且所有切点均来自本词。 -/
inductive Separations (w : Trace) : List Nat → List Score → Prop where
  | one {x : Nat} (hx : x ∈ keys w) : Separations w [x] []
  | more {x y : Nat} {xs : List Nat} {c : Score} {ds : List Score}
      (hx : x ∈ keys w) (peak : PeakBetween w x y c)
      (rest : Separations w (y::xs) ds) : Separations w (x::y::xs) (c::ds)

variable {ms ns : List Nat} {cs ds : List Score}

theorem Separations.inside (a : Separations w ms cs) : ∀ x ∈ ms, x ∈ keys w := by
  induction a with
  | one h => simpa using h
  | more h _ _ ih => exact List.forall_mem_cons.mpr ⟨h,ih⟩

theorem Separations.lift (a : Separations s ms cs) (mem : ∀ x ∈ keys s, x ∈ keys w)
    (lift : ∀ x ∈ keys s, ∀ y ∈ keys s, ∀ c, PeakBetween s x y c → PeakBetween w x y c) :
    Separations w ms cs := by
  induction a with
  | one hx => exact .one (mem _ hx)
  | more hx peak rest ih => exact .more (mem _ hx) (lift _ hx _ (rest.inside _ List.mem_cons_self) _ peak) ih

theorem Separations.right (a : Separations s ms cs) (ord : Ordered (s ++ t)) :
    Separations (s ++ t) ms cs :=
  a.lift (by simp only [keys_append]; exact fun _ h => List.mem_append_left _ h)
    (fun _ _ _ hy _ p => p.append_right hy ord)

theorem Separations.left (a : Separations t ms cs) (ord : Ordered (s ++ t)) :
    Separations (s ++ t) ms cs :=
  a.lift (by simp only [keys_append]; exact fun _ h => List.mem_append_right _ h)
    (fun _ hx _ _ _ p => p.append_left hx ord)

theorem Separations.link (a : Separations w ms cs) (b : Separations w ns ds)
    (cross : ∀ x ∈ ms, ∀ y ∈ ns, PeakBetween w x y c) :
    Separations w (ms ++ ns) (cs ++ c :: ds) := by
  induction a with
  | one hx =>
    cases ns with
    | nil => cases b
    | cons y ys => exact .more hx (cross _ (by simp) _ List.mem_cons_self) b
  | more hx peak rest ih =>
    exact .more hx peak (ih fun _ h => cross _ (List.mem_cons_of_mem _ h))

/-- 骨架的中序读出。参数列表的次序是先序。 -/
inductive Readout : Shape → List Nat → List Score → Prop where
  | leaf : Readout .leaf [] []
  | fork {b m : Nat} {l r : Shape} {fl fr : List Nat} {cl cr : List Score}
    (left : Readout l fl cl) (right : Readout r fr cr) :
    Readout (.fork b l r) (m :: (fl ++ fr)) (cl ++ ⟨b,m⟩ :: cr)

theorem Embeds.subroots {a : Label} {u : Tree} {sh : Shape} {fs : List Nat}
    (h : Embeds a u sh ms fs) : fs.Sublist (preorder u) := by
  induction h with
  | leaf => exact List.nil_sublist _
  | @down a m u ts sh ms fs _ ih =>
    rw [preorder, forestOrder]
    exact (ih.trans (List.sublist_append_left _ _)).cons _
  | @fork a m b u v ts l r ml mr fl fr _ _ _ il ir =>
    rw [preorder, forestOrder, forestOrder]
    exact (il.append (ir.trans (List.sublist_append_left _ _))).cons_cons _

theorem Valid.child_at {a : Label} {m : Nat} {ts : List Tree} (h : Valid a (.node m ts)) :
    ∀ u ∈ ts, Valid (child a m) u := by cases h; assumption

theorem below_at {a : Label} {m : Nat} {u : Tree} {f : Score}
    (live : 0 < arity a m) (low : ∀ p ∈ paint (child a m) u f, m < p.1)
    (hu : Valid (child a m) u) (o : Ordered (paint (child a m) u f)) :
    Bounded (paint (child a m) u f) (branch a m) f := by
  obtain ⟨p,hp,eq⟩ := exists_entry (first_key (child a m) u f)
  exact (hu.bounded f o).raise (branch_le live (eq ▸ low _ hp))

/-- 分叉对应的每个真实半开区间均具有骨架直接给出的带和来源。 -/
theorem Embeds.separations {a : Label} {u : Tree} {sh : Shape} {fs : List Nat}
    (h : Embeds a u sh ms fs) (hu : Valid a u) (exit : Score) (o : Ordered (paint a u exit)) :
    ∃ scores, Readout sh fs scores ∧ Separations (paint a u exit) ms scores := by
  induction h generalizing exit with
  | leaf m => exact ⟨[],.leaf,.one (by simp [preorder])⟩
  | @down a m u ts sh ms fs _ ih =>
    rw [paint, paintForest] at o ⊢
    have rest := (ordered_cons o).2
    obtain ⟨p,read,hp⟩ := ih (hu.child_at _ (by simp)) _ (ordered_append rest).1
    exact ⟨p, read, (hp.right rest).left (s := [_]) o⟩
  | @fork a m b u v ts l r ml mr fl fr hb el er il ir =>
    subst b
    have live : 0 < arity a m := by cases hu with | node _ count _ => rw [← count]; simp
    have vu := hu.child_at u (by simp)
    have vv := hu.child_at v (by simp)
    rw [paint, paintForest, paintForest] at o ⊢
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, ← List.append_assoc] at o ⊢
    obtain ⟨low,rest⟩ := ordered_cons o
    have pair := (ordered_append rest).1
    obtain ⟨ou,ov,_⟩ := ordered_append pair
    obtain ⟨cl,rl,hl⟩ := il vu _ ou
    obtain ⟨cr,rr,hr⟩ := ir vv _ ov
    have lu := below_at live (fun _ h => low _ (List.mem_append_left _ (List.mem_append_left _ h))) vu ou
    have lv := below_at live (fun _ h => low _ (List.mem_append_left _ (List.mem_append_right _ h))) vv ov
    have joined := (hl.right pair).link (hr.left pair) (c := branch a m)
      (fun x hx y hy => cross_peak pair lu lv (hl.inside _ hx) (hr.inside _ hy))
    exact ⟨_, .fork rl rr, (joined.right rest).left (s := [_]) o⟩

end Audit592.Codes
#print axioms Audit592.Codes.PeakBetween.concat
#print axioms Audit592.Codes.Embeds.subroots
#print axioms Audit592.Codes.Embeds.separations
