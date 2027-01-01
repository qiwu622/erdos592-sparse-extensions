import CoordPassExact

/-! 单向有限状态检查。none 表示已经读到可用的最高奇位，
some true 表示当前还可延续一段满足上界的间隔。 -/
namespace Audit592.Coord.Corner.Pass
open Threshold
variable {a b x y h : Nat} {p q : Pairs} {w t u : List Nat} {g : Bool}

def step (a b : Nat) (odd g : Bool) (x : Nat) : Option Bool :=
  if odd then
    if g && x==3 then none else some (g && decide (x≤a))
  else some (x==3 || (g && decide (x≤b)))

def scan (a b : Nat) : Bool → Bool → List Nat → Option Bool
  | _,g,[] => some g
  | odd,g,x::t => (step a b odd g x).bind (fun z => scan a b (!odd) z t)

def Open (p : Pairs) (a b : Nat) : Prop :=
  ∃ v q, p=v++q ∧ Gate v 3 ∧ Cap q a ∧ LastCap q b

theorem initial (a b : Nat) : Open [] a b :=
  ⟨[],[],rfl,⟨[],3,3,rfl,by decide⟩,by simp [Cap],by simp [LastCap]⟩

theorem advance (yes : g=true → Open p a b)
    (e : (y==3 || (g && decide (x≤a) && decide (y≤b))) = true) :
    Open (p++[(x,y)]) a b := by
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at e
  rcases e with rfl|⟨⟨hg,l⟩,r⟩
  · exact ⟨_,[],(List.append_nil _).symm,⟨(3,3)::p,x,3,rfl,by decide⟩,
      by simp [Cap],by simp [LastCap]⟩
  obtain ⟨v,q,rfl,k,j,d⟩ := yes hg
  refine ⟨v,q++[(x,y)],List.append_assoc _ _ _,k,?_,?_⟩
  · intro i n
    rcases List.mem_append.mp n with f|f
    · exact j i f
    have : i=(x,y) := by simpa using f
    rw [this]; exact l
  intro i n
  rcases List.mem_append.mp n with f|f
  · exact d i f
  have : i=(x,y) := by simpa using f
  rw [this]; exact r

theorem hit (hw : WordOK w) (f : w=a::t) (l : w=u++[b]) {p : Pairs} {g : Bool} {s : List Nat}
    (e : w=flat p++s) (yes : g=true → Open p a b)
    (z : scan a b true g s = none) : Gap w := by
  cases s with
  | nil => contradiction
  | cons x s =>
    by_cases good : (g && x==3)=true
    · obtain ⟨k,rfl⟩ := (show g=true ∧ x=3 by simpa using good)
      have n := hw.1
      rw [e,List.length_append,flat_size,List.length_cons] at n
      obtain ⟨r,rfl⟩ := even_pack s (by omega)
      obtain ⟨v,q,rfl,gate,j,d⟩ := yes k
      rw [flat_app] at e
      refine ⟨v,q,3,r,e,fun _ g => (g.range hw).2,gate,?_,?_⟩
      · intro i u r
        rwa [← (List.cons.inj (f.symm.trans r)).1]
      intro u i r
      have eq : b=i := by simpa using congrArg List.getLast? (l.symm.trans r)
      rwa [← eq]
    cases s with
    | nil => simp [scan,step,good] at z
    | cons y s =>
      refine hit hw f l (p:=p++[(x,y)]) (g:=y==3 || (g && decide (x≤a) && decide (y≤b))) (s:=s) (by rw [e,flat_app,List.append_assoc]; rfl)
        (advance (x:=x) (y:=y) yes) ?_
      simpa [scan,step,good] using z
termination_by s.length

theorem scan_some (hw : WordOK w) (f : w=a::t) (l : w=u++[b]) (no : ¬Gap w) :
    ∃ z, scan a b true true w=some z := by
  cases e : scan a b true true w with
  | none => exact (no (hit hw f l (p:=[]) rfl (fun _ => initial a b) e)).elim
  | some z => exact ⟨_,rfl⟩

theorem forward_hit (k : Cap q a) (j : LastCap q b) (s : List Nat) :
    scan a b true true (flat q++3::s) = none := by
  induction q with
  | nil => rfl
  | cons z q ih =>
    obtain ⟨x,y⟩ := z
    obtain ⟨u,v⟩ := List.forall_mem_cons.mp k
    obtain ⟨r,l⟩ := List.forall_mem_cons.mp j
    change x≤a at u
    change y≤b at r
    by_cases f : x=3
    · subst x; rfl
    simp [flat,scan,step,f,u,r,ih v l]

theorem propagate (q : Pairs) (z : ∀ t, scan a b true t w=none) :
    scan a b true g (flat q++w)=none := by
  induction q generalizing g with
  | nil => exact z g
  | cons v q ih =>
    obtain ⟨x,y⟩ := v
    by_cases f : (g && x==3)=true
    · simp [flat,scan,step,f]
    simp [flat,scan,step,f,ih]

theorem top_hit (hw : WordOK w) (f : w=a::t) (l : w=u++[b]) (at3 : OddAt w 3)
    (cut : Gap w) : scan a b true true w=none := by
  obtain ⟨p,q,h,r,e,cap,gate,j,k⟩ := cut
  have hh := hw.2 h (by rw [e]; simp)
  have := cap 3 at3
  have : h=3 := by omega
  subst h
  have z := forward_hit (j _ _ f) (k _ _ l) (flat r)
  rw [e,List.append_assoc]
  obtain ⟨v,x,y,u,g⟩ := gate
  cases v with
  | nil =>
    simp only [List.nil_append,List.cons.injEq] at u
    rw [u.2]
    exact z
  | cons i v =>
    simp only [List.cons_append,List.cons.injEq] at u
    have x3 := hw.2 y (by rw [e,u.2,flat_app]; simp [flat])
    have eq : y=3 := by omega
    subst y
    rw [u.2,flat_app,List.append_assoc]
    apply propagate
    intro t
    by_cases good : (t && x==3)=true
    · simp [flat,scan,step,good]
    simp [flat,scan,step,good,z]

end Audit592.Coord.Corner.Pass
#print axioms Audit592.Coord.Corner.Pass.scan_some
#print axioms Audit592.Coord.Corner.Pass.top_hit
