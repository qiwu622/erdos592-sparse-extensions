import MixLengths
import MixWrite

/-! 对比三种语义的完整可达集合。目标按换对数、实际代价或物理动作长度给定。
自然数截断在代价等式中由统一下界 2 排除。 -/
namespace Audit592.Coord.Mix.Spectrum
open Corner Inverse Phase Threshold Particion592.Reflejo
variable {X : Word} {n d : Nat} {s : Play}

theorem start (g : valid X s) : 3 ≤ turns s := by
  have l := (lower_and_peak g).1
  have e := (cost_formula g).2
  omega

theorem count (s : Play) : turns s + 2 ≤ max 2 s.length := by
  induction s with
  | nil => decide
  | cons x s ih =>
    cases s with
    | nil => simp [turns]
    | cons y t =>
      cases t with
      | nil => simp [turns]
      | cons z r =>
        rw [turns]
        simp only [List.length_cons] at ih ⊢
        split <;> omega

theorem interval (g : valid X s) :
    2 ≤ cost X s ∧ 2 * cost X s ≤ 3 * X.length + 5 := by
  have t := start g
  have m := count s
  have ⟨p,q⟩ := cost_formula g
  have a := (parts g).1.1
  have l : (pad X).length = X.length+4 := by simp [pad] <;> omega
  omega

theorem price (g : valid X s) : cost X s + 1 = turns s := by
  have h := start g
  have e := (cost_formula g).2
  omega

theorem cost_iff (hw : WordOK X) :
    (∃ s, valid X s = true ∧ cost X s = d) ↔
    Program false (pad X) (pad X) (pad X) (d+1) := by
  rw [← turns_iff hw]
  exact ⟨fun ⟨s,v,h⟩ => ⟨s,v,(price v).symm.trans (congrArg (·+1) h)⟩,
    fun ⟨s,v,h⟩ => ⟨s,v,Nat.add_right_cancel ((price v).trans h)⟩⟩

theorem profile_iff (hw : WordOK X) :
    (∃ s, valid X s = true ∧ cost X s = d) ↔
    (∃ P : Perfil, P.numero=d+3 ∧ P.valido ∧ tres P X) :=
  (cost_iff hw).trans (program_iff hw)

theorem profile_length (hw : WordOK X) :
    (∃ s, valid X s = true ∧ s.length = n) ↔
    (∃ P : Perfil, P.numero + n = 3*(X.length+4) ∧ P.valido ∧ tres P X) := by
  rw [length_iff hw]
  constructor
  · rintro ⟨k,g,t⟩
    obtain ⟨P,e,h,l⟩ := (program_iff hw).mp t
    exact ⟨P,by omega,h,l⟩
  rintro ⟨P,g,h,l⟩
  obtain ⟨k,e,t⟩ := toProgram hw h l
  exact ⟨k,by omega,t⟩

theorem reversed (hw : WordOK X) :
    Program false (pad X) (pad X) (pad X) n ↔
    Program false (pad X.reverse) (pad X.reverse) (pad X.reverse) n := by
  have hv : WordOK X.reverse := by simpa [WordOK] using hw
  rw [← turns_iff hw,← turns_iff hv]
  constructor
  · rintro ⟨s,h,t⟩
    exact ⟨s.reverse,valid_rev h,(turns_rev s).trans t⟩
  rintro ⟨s,h,t⟩
  exact ⟨s.reverse,by simpa using valid_rev h,(turns_rev s).trans t⟩

end Audit592.Coord.Mix.Spectrum
#print axioms Audit592.Coord.Mix.Spectrum.interval
#print axioms Audit592.Coord.Mix.Spectrum.profile_iff
#print axioms Audit592.Coord.Mix.Spectrum.profile_length
#print axioms Audit592.Coord.Mix.Spectrum.reversed
