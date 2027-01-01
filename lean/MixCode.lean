import MixDerive

/-! 单带余任务的短码。只在起点核对编译树，其后每次只处理最外层。
高位未用的数与越界的输入均不作为正确性假设。 -/
namespace Audit592.Coord.Mix.Code

def tag (n : Nat) := n % 8
def par (n : Nat) := (n/8)%8
def par' (n : Nat) := (n/64)%8
def flag (n : Nat) := n%2 == 1
def bit (b : Bool) (m : Nat) := m*2 + b.toNat
def behind (n : Nat) := n/16384

def block (n : Nat) : Block :=
  ⟨flag (n/512),flag (n/1024),par n,par' n,flag (n/2048),flag (n/4096),flag (n/8192)⟩

def push (d : Block) (m : Nat) :=
  let f := bit d.stop (bit d.out (bit d.first (bit d.u (bit d.v m))))
  7 + 8 * (d.p + 8 * (d.q + 8 * f))

def Fits (n : Nat) : Task → Bool
  | .empty => tag n == 0
  | .side => tag n == 1
  | .rest k => tag n == 2 && par n == k
  | .pop p t => tag n == 3 && par n == p && Fits (behind n) t
  | .peek p f t => tag n == 4 && par n == p && flag (n/512) == f && Fits (behind n) t
  | .run d t => tag n == 7 && (decide (block n = d)) && Fits (behind n) t

private theorem div8 (a b : Nat) (h : a<8) : (a+8*b)/8 = b := by omega
private theorem mod8 (a b : Nat) (h : a<8) : (a+8*b)%8 = a := by omega
private theorem div2 (b : Bool) (m : Nat) : bit b m/2=m := by
  cases b <;> simp [bit] <;> omega
private theorem low (b : Bool) (m : Nat) : flag (bit b m) = b := by
  cases b <;> simp [flag,bit] <;> omega

theorem push_ok (m : Nat) (d : Block) (p : d.p < 8) (q : d.q < 8) :
    tag (push d m) = 7 ∧ block (push d m) = d ∧ behind (push d m) = m := by
  let n := push d m
  have r : n/8=d.p+8*(d.q+8*bit d.stop (bit d.out (bit d.first (bit d.u (bit d.v m))))) :=
    div8 7 _ (by decide)
  have k : n/64=d.q+8*bit d.stop (bit d.out (bit d.first (bit d.u (bit d.v m)))) := by
    rw [show 64=8*8 from rfl,← Nat.div_div_eq_div_mul,r,div8 _ _ p]
  have e : n/512=bit d.stop (bit d.out (bit d.first (bit d.u (bit d.v m)))) := by
    rw [show 512=64*8 from rfl,← Nat.div_div_eq_div_mul,k,div8 _ _ q]
  have j (i : Nat) : n/(i*2)=n/i/2 := (Nat.div_div_eq_div_mul _ _ _).symm
  have u : n/1024=bit d.out (bit d.first (bit d.u (bit d.v m))) := by
    rw [show 1024=512*2 from rfl,j,e,div2]
  have v : n/2048=bit d.first (bit d.u (bit d.v m)) := by
    rw [show 2048=1024*2 from rfl,j,u,div2]
  have w : n/4096=bit d.u (bit d.v m) := by
    rw [show 4096=2048*2 from rfl,j,v,div2]
  have z : n/8192=bit d.v m := by rw [show 8192=4096*2 from rfl,j,w,div2]
  refine ⟨mod8 7 _ (by decide),?_,?_⟩
  · change block n = d
    simp only [block,par,par',r,k,e,u,v,w,z,low,mod8 _ _ p,mod8 _ _ q]
  · change n/16384=m
    rw [show 16384=8192*2 from rfl,j,z,div2]

theorem fit_next {n x : Nat} {d : Block} {t : Task}
    (h : Fits n (.run d t)) :
    Fits (push (d.next x) (behind n)) (.run (d.next x) t) = true := by
  simp only [Fits,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨_,rfl⟩,k⟩ := h
  have e := push_ok (behind n) ((block n).next x)
    (Nat.mod_lt _ (by decide : 0<8)) (Nat.mod_lt _ (by decide : 0<8))
  simp [Fits,e.1,e.2.1,e.2.2,k]

def base (n x : Nat) : List Nat :=
  if tag n == 1 then (if x==4 then [0] else [])
  else if tag n == 2 then (if 1≤x ∧ x≤4 then [2+8*(par n-1)] else [])
  else if tag n == 3 then (if x≤4 ∧ test (par n) true x then [behind n] else [])
  else if tag n == 7 then
    let d := block n
    if d.allows x then
      let k := push (d.next x) (behind n)
      if d.closes x then [behind n,k] else [k]
    else []
  else []

def step (n x : Nat) : List Nat :=
  if tag n == 4 then
    if x≤4 ∧ test (par n) (flag (n/512)) x then base (behind n) x else []
  else base n x

def final (n : Nat) := tag n == 0 || (tag n == 2 && par n == 0)

theorem suffix_ok {n : Nat} {t : Task} (e : Fits n t) (f : final n) : Reads t [] := by
  apply (empty_iff _).mpr
  cases t <;> simp [Fits,final,nullable] at * <;> grind

end Audit592.Coord.Mix.Code
