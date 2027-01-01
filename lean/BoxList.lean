import BoxComplete
import SourceEssential

/-! 原生 Std。单头、整张表、存在逐头证书、逐产品词可行性四个接口。 -/
namespace Audit592.Box
open SourceLanguage SourceLanguage.Residual.Lift Coord.Threshold Coord.Corner

theorem in_headers {z : Nat} {p : Pattern} : (z,p) ∈ headers ↔ Roster z p := by
  constructor
  · intro h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨q,m,e⟩ := List.mem_map.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact .inl ⟨rfl,m⟩
    obtain ⟨q,m,e⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact .inr ⟨rfl,m⟩
  rintro (⟨rfl,m⟩|⟨rfl,m⟩)
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,m,rfl⟩)
  exact List.mem_append_right _ (List.mem_map.mpr ⟨_,m,rfl⟩)

theorem list_iff (hs : List Header) (D : Nat) :
    (∃ cs, checkAll D hs cs = true) ↔
      ∀ h ∈ hs, ∃ c : Certificate, c.check (bases h.1 h.2) D = true := by
  induction hs with
  | nil => exact ⟨fun _ => by simp,fun _ => ⟨[],rfl⟩⟩
  | cons h hs ih =>
    obtain ⟨z,p⟩ := h
    rw [List.forall_mem_cons,← ih]
    constructor
    · rintro ⟨(_|⟨c,cs⟩),r⟩
      · contradiction
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp r
      exact ⟨⟨_,a⟩,⟨_,b⟩⟩
    rintro ⟨⟨c,h⟩,⟨cs,t⟩⟩
    exact ⟨c::cs,Bool.and_eq_true_iff.mpr ⟨h,t⟩⟩

theorem list_exact (D : Nat) :
    (∃ cs, checkAll D headers cs = true) ↔
    ∀ z p, Roster z p → ∀ w, WordOK w → Product [p] 1 z w → Solo w D := by
  rw [list_iff]
  constructor
  · intro h z p m
    exact (certificate_iff z p D).mp (h (z,p) (in_headers.mpr m))
  rintro h ⟨z,p⟩ m
  exact (certificate_iff z p D).mpr (h z p (in_headers.mp m))

theorem count {D cs} (h : checkAll D headers cs = true) : cs.length = 20 := by
  suffices ∀ hs vs, checkAll D hs vs → vs.length = hs.length from
    (this _ _ h).trans (by decide +kernel : headers.length = 20)
  intro hs
  induction hs with
  | nil =>
    intro vs e
    cases vs
    · rfl
    contradiction
  | cons h hs ih =>
    obtain ⟨z,p⟩ := h
    intro vs e
    cases vs with
    | nil => contradiction
    | cons v vs => exact congrArg Nat.succ (ih vs (Bool.and_eq_true_iff.mp e).2)

end Audit592.Box
#print axioms Audit592.Box.list_exact
#print axioms Audit592.Box.count
