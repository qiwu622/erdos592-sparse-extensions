import Std

/-! 用无重复列表作计数证书。只使用原生 Lean 4。 -/
namespace PackFinite
universe u v
variable {X : Type u} {Y : Type v} {A B : X → Prop} {P : Y → Prop} {m n : Nat}

def Size (A : X → Prop) (n : Nat) :=
  ∃ l : List X, l.Nodup ∧ (∀ x, x ∈ l ↔ A x) ∧ l.length = n

theorem Size.unique (a : Size A m) (b : Size A n) : m = n := by
  obtain ⟨l,d,h,rfl⟩ := a
  obtain ⟨s,k,q,rfl⟩ := b
  exact ((List.perm_ext_iff_of_nodup d k).mpr (fun x => (h x).trans (q x).symm)).length_eq

theorem Size.congr (a : Size A m) (h : ∀ x, A x ↔ B x) : Size B m := by
  obtain ⟨l,d,k,rfl⟩ := a
  exact ⟨l,d,fun x => (k x).trans (h x),rfl⟩

theorem Size.empty (h : ∀ x, ¬ A x) : Size A 0 :=
  ⟨[],by simp,fun x => by simp [h x],rfl⟩

theorem Size.single (x : X) (h : A x) (u : ∀ y, A y → y = x) : Size A 1 := by
  refine ⟨[x],by simp,?_ ,rfl⟩
  intro y
  simp only [List.mem_singleton]
  exact ⟨fun e => e.symm ▸ h,u y⟩

theorem Size.sum (a : Size A m) (b : Size B n) (apart : ∀ x, A x → B x → False) :
    Size (fun x => A x ∨ B x) (m+n) := by
  obtain ⟨l,d,h,rfl⟩ := a
  obtain ⟨s,k,q,rfl⟩ := b
  refine ⟨l++s,List.nodup_append.mpr ⟨d,k,?_⟩,fun x => by simp [h,q],List.length_append⟩
  rintro x hx _ hy rfl
  exact apart _ ((h _).mp hx) ((q _).mp hy)

theorem Size.map (a : Size A m) (f : X → Y)
    (inj : ∀ x y, f x = f y → x = y)
    (into : ∀ x, A x → P (f x)) (onto : ∀ y, P y → ∃ x, A x ∧ f x = y) : Size P m := by
  obtain ⟨l,d,h,rfl⟩ := a
  refine ⟨l.map f,List.pairwise_map.mpr (d.imp (fun {i j} ne e => ne (inj i j e))),?_,by simp⟩
  intro y
  rw [List.mem_map]
  constructor
  · rintro ⟨x,k,rfl⟩
    exact into x ((h x).mp k)
  intro hy
  obtain ⟨x,hx,e⟩ := onto y hy
  exact ⟨x,(h x).mpr hx,e⟩

theorem Size.restrict (a : Size A m) (B : X → Prop) :
    ∃ n, Size (fun x => A x ∧ B x) n := by
  classical
  obtain ⟨l,d,h,rfl⟩ := a
  let s := l.filter (fun x => decide (B x))
  exact ⟨s.length,s,List.Pairwise.filter _ d,fun x => by simp [s,h],rfl⟩

theorem Size.diff (a : Size A m) (b : Size B n) (sub : ∀ x, B x → A x) :
    Size (fun x => A x ∧ ¬ B x) (m-n) := by
  obtain ⟨t,h⟩ := a.restrict (fun x => ¬ B x)
  have eq : n+t = m := Size.unique ((b.sum h (fun _ y z => z.2 y)).congr (B:=A) (by
    intro x
    exact ⟨fun p => p.elim (sub _) And.left,fun hx =>
      (Classical.em (B x)).elim Or.inl (fun no => .inr ⟨hx,no⟩)⟩)) a
  rwa [show m-n=t by omega]

theorem Size.injection (a : Size A m) (b : Size P n) (f : X → Y)
    (into : ∀ x, A x → P (f x)) (inj : ∀ x, A x → ∀ y, A y → f x = f y → x = y) :
    m ≤ n := by
  let I := fun y => ∃ x, A x ∧ f x = y
  have im : Size I m := by
    obtain ⟨l,d,h,rfl⟩ := a
    refine ⟨l.map f,List.pairwise_map.mpr ?_,fun y => by simp [I,h],by simp⟩
    apply List.Pairwise.imp_of_mem _ d
    exact fun {x y} hx hy ne eq => ne (inj x ((h x).mp hx) y ((h y).mp hy) eq)
  obtain ⟨t,q⟩ := b.restrict (fun y => ¬ I y)
  have eq := Size.unique ((im.sum q (fun _ hy hz => hz.2 hy)).congr (B:=P) (by
    intro y
    constructor
    · rintro (⟨x,hx,rfl⟩|w)
      · exact into _ hx
      exact w.1
    intro hy
    exact (Classical.em (I y)).elim Or.inl (fun no => .inr ⟨hy,no⟩))) b
  omega

end PackFinite
