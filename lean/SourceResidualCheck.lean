import SourceResidual

/-! 残余自动机与来源摘要的可达乘积。后继编号只是提示，内核重算三种动作。 -/
namespace Audit592.SourceLanguage.Residual

structure Node where
  q : Nat
  tag : Tag
  one : Nat
  two : Nat
  three : Nat

def Node.index (n : Node) (x : Nat) := if x = 1 then n.one else if x = 2 then n.two else n.three

def Node.edge (n : Node) (v : Window) (ns : Array Node) (x : Nat) : Bool :=
  let q := v.step n.q x
  q == 0 || (safe n.tag.prev x &&
    ns[n.index x]?.any (fun u => u.q == q && u.tag == advance n.tag x))

def Node.valid (n : Node) (v : Window) (ns : Array Node) : Bool :=
  v.contains n.q && (!n.q.testBit 0 || finish n.tag) && allThree (n.edge v ns)

def verify (v : Window) (ns : Array Node) (q : Nat) : Bool :=
  v.sink && (ns[0]?.any fun n => n.q == q && n.tag == initial) &&
    ns.toList.all (·.valid v ns)

theorem exists_node {ns : Array Node} {i : Nat} {p : Node → Bool} (h : ns[i]?.any p) :
    ∃ n ∈ ns, p n = true := by
  cases e : ns[i]? with
  | none => simp [e] at h
  | some n => exact ⟨n,Array.mem_of_getElem? e,by simpa only [e,Option.any_some] using h⟩

theorem sound {v : Window} {jump : Nat → Nat → Nat} (hv : Faithful v jump)
    (hz : v.sink) {ns : Array Node} (ok : ns.toList.all (·.valid v ns) = true)
    {w : List Nat} (ha : Alphabet w) {n : Node} (hn : n ∈ ns)
    (acc : runDFA jump n.q w = true) : Post n.tag w := by
  induction w generalizing n with
  | nil =>
    have h := List.all_eq_true.mp ok n (by simpa using hn)
    rw [runDFA] at acc
    simp only [Node.valid,acc,Bool.not_true,Bool.false_or,Bool.and_eq_true] at h
    exact post_nil h.1.2
  | cons x w ih =>
    obtain ⟨hx,hw⟩ := List.forall_mem_cons.mp ha
    have h := List.all_eq_true.mp ok n (by simpa using hn)
    obtain ⟨a,e⟩ := Bool.and_eq_true_iff.mp h
    rw [runDFA,← hv _ (Bool.and_eq_true_iff.mp a).1 _ hx.1 hx.2] at acc
    have step := allThree_spec e hx
    rw [Node.edge] at step
    rcases Bool.or_eq_true_iff.mp step with dead|live
    · rw [eq_of_beq dead,sink_sound hv hz hw] at acc
      contradiction
    obtain ⟨safe,edge⟩ := Bool.and_eq_true_iff.mp live
    obtain ⟨u,hu,a⟩ := exists_node edge
    obtain ⟨q,t⟩ := Bool.and_eq_true_iff.mp a
    apply post_cons hx.1 safe
    rw [← eq_of_beq t]
    exact ih hw hu (by rw [eq_of_beq q]; exact acc)

theorem verified {v : Window} {jump : Nat → Nat → Nat} (hv : Faithful v jump)
    {ns : Array Node} {q : Nat} (ok : verify v ns q = true) {w : List Nat}
    (ha : Alphabet w) (acc : runDFA jump q w = true) : Shape w := by
  obtain ⟨a,h⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hz,i⟩ := Bool.and_eq_true_iff.mp a
  obtain ⟨n,hn,e⟩ := exists_node i
  obtain ⟨eq,tag⟩ := Bool.and_eq_true_iff.mp e
  apply shape ha
  rw [← eq_of_beq tag]
  exact sound hv hz h ha hn (by rw [eq_of_beq eq]; exact acc)

#print axioms verified
end Audit592.SourceLanguage.Residual
