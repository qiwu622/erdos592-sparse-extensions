import PhaseGeneric
import BoxCertificate

/-! 第二条路径。仅假设逐头检查成功，不导入任何局部轮廓证明。
本模块没有把原生可执行程序的返回值转为公理。 -/
noncomputable section
open Ordinal Cardinal Independent592
open scoped Ordinal Cardinal
namespace Audit592.Box
open SourceLanguage SourceLanguage.Residual.Lift PhaseProof
universe u
variable {D : ℕ}

def Accepted (D : ℕ) :=
  ∀ h ∈ headers, ∃ c : Certificate, c.check (bases h.1 h.2) D = true

theorem header_of {z p} (h : Roster z p) : (z,p) ∈ headers := by
  rcases h with ⟨rfl,m⟩|⟨rfl,m⟩
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,m,rfl⟩)
  exact List.mem_append_right _ (List.mem_map.mpr ⟨_,m,rfl⟩)

theorem products (e : Accepted D) : Products D := by
  rintro w hw ⟨z,p,h,k⟩
  obtain ⟨c,v⟩ := e (z,p) (header_of h)
  exact Certificate.product (c:=c) v hw k

theorem classification (d : 11 ≤ D) (e : Accepted D)
    {a : Ordinal.{u}} (num : a.card ≤ ℵ₀) : Ramsey (ω^a) ↔ Classified a :=
  classification_of d (products e) num

theorem triple_of_accepted (d : 11 ≤ D) (e : Accepted D)
    {x y z : Ordinal.{u}} (hy : y ≤ x) (hz : z ≤ y)
    (num : (ω^(ω^x + ω^y + ω^z)).card ≤ ℵ₀) :
    Ramsey (ω^(ω^(ω^x + ω^y + ω^z))) ↔
    (x = 0 ∨ ω^x = x) ∧ (y = 0 ∨ ω^y = y) ∧ (z = 0 ∨ ω^z = z) :=
  triple_of d (products e) hy hz num

end Audit592.Box
#print axioms Audit592.Box.products
#print axioms Audit592.Box.classification
#print axioms Audit592.Box.triple_of_accepted
