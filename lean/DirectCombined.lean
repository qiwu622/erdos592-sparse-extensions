import DirectCover
import SourceThreshold

/-! 同时处理直接域和来源模式。证书仅保留每一步可达状态的一个子集。 -/
namespace Audit592.SourceLanguage.Combined
open Residual
structure State where
  row : Direct.Row
  tag : Option Tag

def nextTag (t : Option Tag) (x : Nat) :=
  t.bind fun s => if safe s.prev x then some (advance s x) else none

def State.edge (r : State) (v : Window) (rs : Array State) (x : Nat) :=
  rs[r.row.index x]?.any fun t =>
    t.row.parity == 1 - r.row.parity && t.tag == nextTag r.tag x &&
    Direct.inside t.row.qs (r.row.qs.map (fun q => v.step q x))

def State.valid (r : State) (v : Window) (rs : Array State) :=
  r.row.qs.all v.contains &&
    (r.row.parity != 0 || r.row.qs.any (·.testBit 0) || r.tag.any finish) &&
    allThree (r.edge v rs)

def verify (v : Window) (rs : Array State) (s : List Nat) :=
  (rs[0]?.any fun r => r.row.parity == 1 && r.tag == some initial && Direct.inside r.row.qs s)
  && rs.toList.all (·.valid v rs)

variable {v : Window} {jump : Nat → Nat → Nat} {rs : Array State} {s w : List Nat}

theorem findState {i : Nat} {p : State → Bool} (h : rs[i]?.any p) :
    ∃ r ∈ rs, p r = true := by
  cases e : rs[i]? with
  | none => simp [e] at h
  | some r => exact ⟨r,Array.mem_of_getElem? e,by simpa only [e,Option.any_some] using h⟩

theorem row_sound (hv : Faithful v jump) (ok : rs.toList.all (·.valid v rs))
    (ha : Alphabet w) {r : State} (hr : r ∈ rs) (hp : w.length % 2 = r.row.parity) :
    (∃ q ∈ r.row.qs, runDFA jump q w = true) ∨ ∃ t, r.tag = some t ∧ Post t w := by
  induction w generalizing r with
  | nil =>
    have h := List.all_eq_true.mp ok r (by simpa using hr)
    have z : r.row.parity = 0 := hp.symm
    simp only [State.valid,z,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true] at h
    rcases h.1.2 with a|a
    · exact .inl (List.any_eq_true.mp a)
    right
    cases e : r.tag with
    | none => simp [e] at a
    | some t => exact ⟨t,rfl,post_nil (by simpa [e] using a)⟩
  | cons x w ih =>
    obtain ⟨hx,hw⟩ := List.forall_mem_cons.mp ha
    obtain ⟨h,e⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok r (by simpa using hr))
    obtain ⟨t,ht,a⟩ := findState (allThree_spec e hx)
    simp only [Bool.and_eq_true,beq_iff_eq] at a
    obtain ⟨⟨p,m⟩,k⟩ := a
    have pt : w.length % 2 = t.row.parity := by
      rw [p]; rw [List.length_cons] at hp; omega
    rcases ih hw ht pt with ⟨q,hq,u⟩|⟨b,eq,u⟩
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (Direct.subset k hq)
      refine .inl ⟨b,hb,?_⟩
      have c := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 b hb
      rwa [runDFA,← hv _ c _ hx.1 hx.2]
    · right
      rw [m] at eq
      cases j : r.tag with
      | none => simp [j,nextTag] at eq
      | some d =>
        by_cases f : safe d.prev x
        · simp [nextTag,j,f] at eq
          exact ⟨d,rfl,post_cons hx.1 f (eq.symm ▸ u)⟩
        · simp [nextTag,j,f] at eq

theorem cover (hv : Faithful v jump) (ok : verify v rs s) (ha : Alphabet w)
    (hp : w.length % 2 = 1) : (∃ q ∈ s, runDFA jump q w = true) ∨ Shape w := by
  obtain ⟨b,e⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨r,hr,a⟩ := findState b
  simp only [Bool.and_eq_true,beq_iff_eq] at a
  obtain ⟨⟨p,m⟩,k⟩ := a
  rcases row_sound hv e ha hr (hp.trans p.symm) with ⟨q,hq,u⟩|⟨t,e,u⟩
  · exact .inl ⟨q,Direct.subset k hq,u⟩
  · rw [m] at e
    exact .inr (shape ha ((Option.some.inj e).symm ▸ u))

structure Mirror where
  left : List Nat
  right : List Nat
  rel : List (Nat × Nat)

def closed (v : Window) (s : List Nat) :=
  s.all fun q => v.contains q && allThree fun x => s.contains (v.step q x)

def Mirror.atPair (m : Mirror) (q r : Nat) := m.rel.contains (q,r)

def Mirror.check (m : Mirror) (v : Window) (a b : Nat) :=
  m.left.contains a && m.right.contains b && closed v m.left && closed v m.right &&
  (m.left.all fun q => m.atPair q b == q.testBit 0) &&
  (m.right.all fun r => m.atPair a r == r.testBit 0) &&
  m.left.all fun q => m.right.all fun r => allThree fun x =>
    m.atPair (v.step q x) r == m.atPair q (v.step r x)

theorem next_mem (hv : Faithful v jump) (h : closed v s) {q x : Nat}
    (m : q ∈ s) (hx : 1 ≤ x ∧ x ≤ 3) :
    jump q x ∈ s ∧ v.step q x = jump q x := by
  obtain ⟨c,k⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h q m)
  have e := hv _ c _ hx.1 hx.2
  exact ⟨by rw [← e]; exact List.contains_iff_mem.mp (allThree_spec k hx),e⟩

theorem fold_mem (hv : Faithful v jump) (h : closed v s) {q : Nat}
    (m : q ∈ s) (ha : Alphabet w) : w.foldl jump q ∈ s := by
  induction w generalizing q with
  | nil => exact m
  | cons x w ih =>
    obtain ⟨hx,hw⟩ := List.forall_mem_cons.mp ha
    exact ih (next_mem hv h m hx).1 hw

theorem rev_alpha (ha : Alphabet w) : Alphabet w.reverse :=
  fun x hx => ha x (by simpa using hx)

theorem run_fold (jump : Nat → Nat → Nat) (q : Nat) (w : List Nat) :
    runDFA jump q w = (w.foldl jump q).testBit 0 := by
  induction w generalizing q with
  | nil => rfl
  | cons x w ih => exact ih _

theorem mirror_sound (hv : Faithful v jump) {m : Mirror} {a b : Nat}
    (h : m.check v a b) (ha : Alphabet w) : runDFA jump a w = runDFA jump b w.reverse := by
  simp only [Mirror.check,Bool.and_eq_true,List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨⟨l,r⟩,cl⟩,cr⟩,el⟩,er⟩,mov⟩ := h
  have transport {q u} (mq : q ∈ m.left) (mu : u ∈ m.right) :
      m.atPair (w.foldl jump q) u = m.atPair q (w.reverse.foldl jump u) := by
    induction w generalizing q with
    | nil => rfl
    | cons x w ih =>
      obtain ⟨hx,hw⟩ := List.forall_mem_cons.mp ha
      obtain ⟨n,eq⟩ := next_mem hv cl mq hx
      have k := fold_mem hv cr mu (rev_alpha hw)
      have t := eq_of_beq (allThree_spec
        (List.all_eq_true.mp (List.all_eq_true.mp mov q mq) _ k) hx)
      rw [List.foldl_cons,ih hw n,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil]
      rwa [eq,(next_mem hv cr k hx).2] at t
  rw [run_fold,run_fold,← eq_of_beq (List.all_eq_true.mp el _ (fold_mem hv cl l ha)),
    ← eq_of_beq (List.all_eq_true.mp er _ (fold_mem hv cr r (rev_alpha ha)))]
  exact transport l r

def includes (v : Window) (pairs : List (Nat × Nat)) (a b : Nat) :=
  pairs.contains (a,b) && pairs.all fun p =>
    v.contains p.1 && v.contains p.2 && (!p.1.testBit 0 || p.2.testBit 0) &&
    allThree fun x => pairs.contains (v.step p.1 x,v.step p.2 x)

theorem includes_sound (hv : Faithful v jump) {pairs : List (Nat × Nat)} {a b : Nat}
    (h : includes v pairs a b) (ha : Alphabet w) :
    runDFA jump a w = true → runDFA jump b w = true := by
  obtain ⟨m,ok⟩ := Bool.and_eq_true_iff.mp h
  clear h
  induction w generalizing a b with
  | nil =>
    have t := List.all_eq_true.mp ok _ (List.contains_iff_mem.mp m)
    simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at t
    intro e
    exact t.1.2.resolve_left (by rw [show a.testBit 0 = true from e]; decide)
  | cons x w ih =>
    obtain ⟨hx,hw⟩ := List.forall_mem_cons.mp ha
    have t := List.all_eq_true.mp ok _ (List.contains_iff_mem.mp m)
    simp only [Bool.and_eq_true] at t
    have k := allThree_spec t.2 hx
    rw [hv _ t.1.1.1 _ hx.1 hx.2,hv _ t.1.1.2 _ hx.1 hx.2] at k
    exact ih hw k

#print axioms mirror_sound
#print axioms includes_sound
#print axioms cover
end Audit592.SourceLanguage.Combined
