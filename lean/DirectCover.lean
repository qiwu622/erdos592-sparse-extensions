import SourceSimulation

/-! 有限目录的覆盖与必要性。行只需保留后继集合的子集，无需假设确定化正确。 -/
namespace Audit592.SourceLanguage.Direct

structure Row where
  qs : List Nat
  parity : Nat
  one : Nat
  two : Nat
  three : Nat

def Row.index (r : Row) (x : Nat) := if x = 1 then r.one else if x = 2 then r.two else r.three

def inside (s t : List Nat) := s.all (fun q => t.contains q)

def Row.edge (r : Row) (v : Window) (rs : Array Row) (x : Nat) : Bool :=
  let t := r.qs.map (fun q => v.step q x)
  rs[r.index x]?.any (fun a => a.parity == 1 - r.parity && inside a.qs t)

def Row.valid (r : Row) (v : Window) (rs : Array Row) :=
  r.qs.all v.contains && (r.parity != 0 || r.qs.any (·.testBit 0)) && allThree (r.edge v rs)

def verify (v : Window) (rs : Array Row) (s : List Nat) :=
  (rs[0]?.any (fun r => r.parity == 1 && inside r.qs s)) && rs.toList.all (·.valid v rs)

variable {v : Window} {jump : Nat → Nat → Nat} {rs : Array Row} {s t : List Nat}
    {w : List Nat} {q : Nat}

theorem subset (h : inside s t) (hq : q ∈ s) : q ∈ t :=
  List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)

theorem in_table {i : Nat} {p : Row → Bool} (h : rs[i]?.any p) :
    ∃ r ∈ rs, p r = true := by
  cases e : rs[i]? with
  | none => simp [e] at h
  | some r => exact ⟨r,Array.mem_of_getElem? e,by simpa only [e,Option.any_some] using h⟩

theorem row_sound (hv : Faithful v jump) (ok : rs.toList.all (·.valid v rs) = true)
    (ha : Alphabet w) {r : Row} (hr : r ∈ rs) (hp : w.length % 2 = r.parity) :
    ∃ q ∈ r.qs, runDFA jump q w = true := by
  induction w generalizing r with
  | nil =>
    have h := List.all_eq_true.mp ok r (by simpa using hr)
    have z : r.parity = 0 := hp.symm
    simp only [Row.valid,z,bne_self_eq_false,Bool.false_or,Bool.and_eq_true] at h
    exact List.any_eq_true.mp h.1.2
  | cons x w ih =>
    obtain ⟨hx,hw⟩ := List.forall_mem_cons.mp ha
    obtain ⟨h,e⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok r (by simpa using hr))
    obtain ⟨t,ht,a⟩ := in_table (allThree_spec e hx)
    obtain ⟨p,m⟩ := Bool.and_eq_true_iff.mp a
    have pt : w.length % 2 = t.parity := by
      rw [eq_of_beq p]; rw [List.length_cons] at hp; omega
    obtain ⟨q,hq,u⟩ := ih hw ht pt
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (subset m hq)
    refine ⟨b,hb,?_⟩
    have c := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 b hb
    rwa [runDFA,← hv _ c _ hx.1 hx.2]

theorem covered (hv : Faithful v jump) (ok : verify v rs s) (ha : Alphabet w)
    (hp : w.length % 2 = 1) : ∃ q ∈ s, runDFA jump q w = true := by
  obtain ⟨b,e⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨r,hr,a⟩ := in_table b
  obtain ⟨p,m⟩ := Bool.and_eq_true_iff.mp a
  obtain ⟨q,hq,k⟩ := row_sound hv e ha hr (hp.trans (eq_of_beq p).symm)
  exact ⟨q,subset m hq,k⟩

/-- 在零状态提前停止。遇到窗口之外的非终点一律拒绝证书。 -/
def matchesRun (v : Window) (b : Bool) : Nat → List Nat → Bool
  | q, [] => q.testBit 0 == b
  | q, x::w => if q = 0 then !b else v.contains q && matchesRun v b (v.step q x) w

theorem matches_sound (hv : Faithful v jump) (hz : v.sink) (ha : Alphabet w) {b : Bool}
    (h : matchesRun v b q w) : runDFA jump q w = b := by
  induction w generalizing q with
  | nil => exact eq_of_beq (show q.testBit 0 == b from h)
  | cons x w ih =>
    rw [matchesRun] at h
    split at h
    · subst q
      rw [sink_sound hv hz ha]; simp_all
    · obtain ⟨hx,hw⟩ := List.forall_mem_cons.mp ha
      obtain ⟨c,e⟩ := Bool.and_eq_true_iff.mp h
      rw [runDFA,← hv _ c _ hx.1 hx.2]; exact ih hw e

def uniqueWord (v : Window) (s : List Nat) (a : Nat × List Nat) :=
  s.contains a.1 && a.2.length % 2 == 1 && a.2.all (fun x => decide (1 ≤ x ∧ x ≤ 3)) &&
    s.all (fun q => matchesRun v (q == a.1) q a.2)

def Only (jump : Nat → Nat → Nat) (s : List Nat) (q : Nat) (w : List Nat) : Prop :=
  q ∈ s ∧ Alphabet w ∧ w.length % 2 = 1 ∧ ∀ r ∈ s, runDFA jump r w = (r == q)

theorem unique_sound (hv : Faithful v jump) (hz : v.sink) {a : Nat × List Nat}
    (h : uniqueWord v s a) : Only jump s a.1 a.2 := by
  simp only [uniqueWord,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at h
  obtain ⟨⟨⟨m,o⟩,l⟩,e⟩ := h
  have ha : Alphabet a.2 := fun x hx => of_decide_eq_true (List.all_eq_true.mp l x hx)
  exact ⟨m,ha,o,fun q hq => matches_sound hv hz ha (List.all_eq_true.mp e q hq)⟩

def Total (jump : Nat → Nat → Nat) (s : List Nat) (select : Nat → Prop) :=
  ∀ w, Alphabet w → w.length % 2 = 1 → ∃ q ∈ s, select q ∧ runDFA jump q w = true

theorem criterion (hv : Faithful v jump) (hz : v.sink) {ws : List (Nat × List Nat)}
    (lo : ws.all (uniqueWord v s)) (hi : verify v rs (ws.map Prod.fst)) (select : Nat → Prop) :
    Total jump s select ↔ ∀ q ∈ ws.map Prod.fst, select q := by
  have witness := fun a ha => unique_sound hv hz (List.all_eq_true.mp lo a ha)
  constructor
  · intro f q hq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
    obtain ⟨_,l,o,e⟩ := witness a ha
    obtain ⟨r,hr,b,k⟩ := f _ l o
    rw [e r hr] at k
    exact (eq_of_beq k) ▸ b
  · intro f w l o
    obtain ⟨q,hq,k⟩ := covered hv hi l o
    have b := f _ hq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
    exact ⟨_,(witness a ha).1,b,k⟩

#print axioms criterion
end Audit592.SourceLanguage.Direct
