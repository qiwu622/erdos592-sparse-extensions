"""从已核验的单染色分支中抽取不依赖超滤的部分。"""
from pathlib import Path
root=Path(__file__).resolve().parents[1]
src=(root/'lean/CubeCanonical.lean').read_text()
block=src.split('∃ p : Prop,',1)[1].split(' := by',1)[0].strip()
normal=src.split('theorem normal_rows',1)[1].split('end Particion',1)[0]
claim=normal.split('∃ p : Prop, ',1)[1].split(' := by',1)[0]
proof=normal.split('  intro i j k l m n u',1)[1]
s="""import CubeUniversal

/-! 有限多个三次幂染色共用同一组自然数标号。 -/
noncomputable section
open Set Ordinal Particion592.Rangos
open scoped Ordinal
namespace Particion592.Modelos.Cube
universe u
variable {V I : Type*}

def RegularSix (v : ℕ → ℕ → ℕ → V) (G : V → V → Prop) (s : ℕ → ℕ) (p : Prop) :=
  """+block+"""

theorem common_six (v : ℕ → ℕ → ℕ → V) (G : I → V → V → Prop)
    (tri : ∀ i x y z, G i x y → G i x z → G i y z → False) (F : Finset I) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ i ∈ F, ∃ p, RegularSix v (G i) s p := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨id,strictMono_id,by simp⟩
  | @insert i F _ ih =>
    obtain ⟨s,h,r⟩ := ih
    obtain ⟨t,k,p,w⟩ := normalize (fun a b c => v (s a) (s b) (s c)) (tri i)
    refine ⟨s ∘ t,h.comp k,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|mem
    · exact ⟨p,w⟩
    obtain ⟨q,u⟩ := r j mem
    exact ⟨q,fun _ _ _ _ _ _ ab bc cd de ef =>
      u _ _ _ _ _ _ (k ab) (k bc) (k cd) (k de) (k ef)⟩

set_option maxHeartbeats 2000000 in
theorem RegularSix.read {v : ℕ → ℕ → ℕ → V} {G : V → V → Prop} {s : ℕ → ℕ} {p : Prop}
    (r : RegularSix v G s p) : """+claim+""" := by
  intro i j k l m n u"""+proof+"""
end Particion592.Modelos.Cube
#print axioms Particion592.Modelos.Cube.common_six
#print axioms Particion592.Modelos.Cube.RegularSix.read
"""
(root/'lean/CubeCommon.lean').write_text(s)
s2=s[:s.index('theorem common_six')].replace('import CubeUniversal','import CubeCommon').replace('RegularSix','TailSix').replace('(p : Prop) :=','(p : Prop) (N : ℕ) :=').replace('ℕ, a<b','ℕ, N ≤ a → a<b').replace('有限多个三次幂染色共用同一组自然数标号。','规范性只在尾部成立时的排序引理。')
import re
s2+=s[s.index('set_option'):].replace('RegularSix','TailSix').replace('(r : TailSix v G s p)','{N : ℕ} (r : TailSix v G s p N)').replace('n, Lex3','n, N ≤ A i → Lex3').replace('k l m n u','k l m n lo u').replace('#print axioms Particion592.Modelos.Cube.common_six\n','')
s2=re.sub(r'(\(r \(A i\).*?)( \(by omega\))',r'\1 lo\2',s2)
(root/'lean/CubeTail.lean').write_text(s2)
