import MixGreedy

/-! 输出一个自然数，第 n 位恰好判定换对数 n 是否可达。
燃料只用于结构递归，任取大于三个余词总长的值都精确。 -/
namespace Audit592.Coord.Mix.Greedy
open Corner Threshold Inverse
variable {f u v : Bool} {x y i j n : Nat} {X Y Z : Word}

instance (f : Bool) (x y : Nat) : Decidable (guardAt f x y) := by
  unfold guardAt
  infer_instance

def ValidEnd (X Y Z : Word) :=
  X.length=2 ∧ (∀ t ∈ X, 1≤t ∧ t≤4) ∧ Y=[4] ∧ Z=[4]

instance (X Y Z : Word) : Decidable (ValidEnd X Y Z) := by
  unfold ValidEnd
  infer_instance

def mask (p : Prop) [Decidable p] (m : Nat) := if p then m else 0

theorem mask_iff {p : Prop} [Decidable p] :
    (mask p i).testBit n = true ↔ p ∧ i.testBit n = true := by
  by_cases q : p <;> simp [mask,q]

theorem low_iff : Nat.testBit 1 n = true ↔ n=0 := by
  cases n with
  | zero => decide
  | succ n => rw [Nat.testBit_succ]; change Nat.testBit 0 n = true ↔ n+1=0; simp

theorem next_iff :
    (i <<< 1).testBit n = true ↔ ∃ j, n=j+1 ∧ i.testBit j=true := by
  cases n <;> simp [Nat.testBit_shiftLeft]

def bits : Nat → Bool → Bool → Bool → Word → Word → Word → Nat
  | 0,_,_,_,_,_,_ => 0
  | k+1,f,u,v,x::X,y::Y,Z =>
    mask (ValidEnd (x::X) (y::Y) Z) 1 |||
      (if 1≤x ∧ x≤4 ∧ 1≤y ∧ y≤4 ∧ guardAt f x y then
        bits k false v (marked u x y) X Z (y::Y) |||
          (if guardAt u y x then bits k v false false Z X Y <<< 1 else 0)
       else 0)
  | _+1,_,_,_,_,_,_ => 0

theorem end_path (e : ValidEnd X Y Z) : Path f u v X Y Z 0 := by
  obtain ⟨l,r,rfl,rfl⟩ := e
  match X with
  | [] => contradiction
  | [_] => simp at l
  | x::y::t =>
    simp only [List.length_cons,Nat.succ.injEq,List.length_eq_zero_iff] at l
    subst t
    exact .done (r x (by simp)) (r y (by simp))

theorem emptyX : ¬ Path f u v [] Y Z n := by intro p; cases p
theorem emptyY : ¬ Path f u v X [] Z n := by intro p; cases p

theorem exact_bits (k : Nat) (b : X.length+Y.length+Z.length < k) :
    (bits k f u v X Y Z).testBit n = true ↔ Path f u v X Y Z n := by
  induction k generalizing f u v X Y Z n with
  | zero => omega
  | succ k ih =>
    cases X with
    | nil => simp [bits,emptyX]
    | cons x X =>
      cases Y with
      | nil => simp [bits,emptyY]
      | cons y Y =>
        simp only [List.length_cons] at b
        have p : X.length+Z.length+(y::Y).length < k := by simp; omega
        have q : Z.length+X.length+Y.length < k := by omega
        rw [bits]
        change (_ ||| mask _ (_ ||| mask _ (_ <<< 1))).testBit n = true ↔ _
        simp only [Nat.testBit_or,Bool.or_eq_true,mask_iff,low_iff,next_iff,ih p,ih q]
        constructor
        · rintro (⟨t,rfl⟩ | ⟨⟨l,h,r,s,g⟩,t⟩)
          · exact end_path t
          rcases t with a|⟨w,j,rfl,c⟩
          · exact .stay ⟨l,h⟩ ⟨r,s⟩ g a
          exact .turn ⟨l,h⟩ ⟨r,s⟩ g w c
        intro t
        cases t with
        | done hx hy =>
          exact .inl ⟨⟨rfl,List.forall_mem_cons.mpr ⟨hx,by simpa using hy⟩,rfl,rfl⟩,rfl⟩
        | stay hx hy g a => exact .inr ⟨⟨hx.1,hx.2,hy.1,hy.2,g⟩,.inl a⟩
        | turn hx hy g w c => exact .inr ⟨⟨hx.1,hx.2,hy.1,hy.2,g⟩,.inr ⟨w,_,rfl,c⟩⟩

def solve (X : Word) :=
  let T := pad X
  bits (3*T.length+1) false false false T T T

theorem exact_solve (hw : WordOK X) :
    (solve X).testBit n = true ↔ ∃ s, valid X s=true ∧ turns s=n :=
  (exact_bits _ (by omega)).trans (count_iff hw)

end Audit592.Coord.Mix.Greedy
#print axioms Audit592.Coord.Mix.Greedy.exact_solve
