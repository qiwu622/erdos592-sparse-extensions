import Lean

/-! 固定收缩证书的行数。每一项包含一行死状态。审计从此表独立枚举应检查的定理。 -/
namespace Audit592.Manifest
open Lean

def rows : Array (Nat × Nat) := #[
  (0,3),(1,10),(2,4),(4,12),(5,13),(6,1421),(7,25),(9,12),(10,16),(11,145),
  (12,811),(13,22),(14,14),(15,210),(16,399),(17,204),(18,19),(19,146),(20,152),
  (21,25),(22,85),(23,190),(24,410),(25,28),(26,60),(27,528),(28,3005),(29,157),
  (30,820),(31,1300),(32,574),(33,3216),(34,1821),(35,35),(36,2153),(37,24),
  (38,23),(39,20),(40,43)]

def cases := rows.map Prod.fst

def domain (d : Nat) := s!"Audit592.SourceLanguage.Combined.domain{d}".toName
def blocks (d n : Nat) := (Array.range ((n+127)/128)).map fun i =>
  s!"Audit592.SourceLanguage.Combined.check{d}_{128*i}".toName

def domains := cases.map domain
def checks := rows.flatMap fun p => blocks p.1 p.2
def heads := (Array.range 20).map fun i => s!"Audit592.SourceLanguage.Heads.head{i}".toName

theorem sizes : cases.toList = (List.range 41).filter (fun i => i != 3 && i != 8) ∧
    cases.size = 39 ∧ (rows.map fun p => (p.2+127)/128).toList.sum = 171 ∧ (rows.map Prod.snd).toList.sum = 18155 := by
  decide +kernel
end Audit592.Manifest
