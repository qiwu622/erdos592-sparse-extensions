import TileOrdinal

/-! 对矩形覆盖的分类根、两条分支、各表和来源翻译分别检查公理。 -/
open Lean Independent592 Audit592 Audit592.Coord Audit592.Coord.Mix
namespace Audit592.Tile.Audit

def indexes (a b : String) : Array Name :=
  (Array.range 20).map fun i => (a ++ toString i ++ b).toName

def direct : Array Name :=
  #[``MixCert.direct_solo,``MixCert.routes,``MixCert.direct,``MixCert.route,
    ``Graph.cover,``Code.step_sound,``Code.sound,``SourceLanguage.ProfileCover.simulate,
    ``MixCert.directory,``SourceLanguage.OuterReduce.sufficient,``Corner.Outer.upper,``derive_iff] ++
  ((Array.range 157).map fun i => ("Audit592.MixCert.route" ++ toString i).toName) ++
  ((#[11,12] ++ (Array.range 26).map (· + 15)).map fun i =>
    ("Audit592.MixCert.offer" ++ toString i).toName)

def through : Array Name :=
  #[``Tile.products,``Tile.roster,``Tile.all11,``Tile.all12,``Tile.Complete.solo,
    ``Tile.complete,``Tile.embed,``SourceLanguage.Checked.exact,
    ``Tile.close,``Tile.chooseMask,``Tile.merge,``Tile.sheet,``Tile.tile,``Tile.scan,
    ``Tile.uniform,``Tile.readThree,``Tile.finalProgram,``Tile.reversePlay,``Tile.diagonal,
    ``Phase.readers,``Phase.left,``Phase.right,``Phase.adjust,``Phase.phase,
    ``compile_sound,``build_segment,``stay,``turn,
    ``Particion592.Nucleo.Lista.menu,``Particion592.Nucleo.Probada.correcta,
    ``Particion592.Nucleo.proyeccion,``Particion592.Nucleo.consultar,
    ``Particion592.Nucleo.locales,``Particion592.Nucleo.paso,``Particion592.Nucleo.origen] ++
  indexes "Audit592.Tile.head" "" ++ indexes "Audit592.Tile.Case" ".chart" ++
  indexes "Audit592.SourceLanguage.Heads.check" "" ++
  indexes "Particion592.Nucleo.Caso" ".acreditaL" ++ indexes "Particion592.Nucleo.Caso" ".refutacion"

def pos : Array Name :=
  #[``Tile.positive,``Tile.coord,``PhaseProof.coord_of,``MixCert.all_iff,``MixCert.reduce,
    ``Threshold.together_iff,``Threshold.Covers.positive,``Threshold.Covers.small,
    ``Threshold.Covers.three,``Threshold.Covers.material,``Threshold.Covers.forms,``Threshold.operation]
def neg : Array Name :=
  #[``edge_necessary,``Codes.Binary.dead1,``Codes.Binary.dead2,``Codes.Binary.dead3,``Codes.Binary.dead4]

def mainTargets : Array Name :=
  #[``Tile.triple,``Tile.classification,``classified_three] ++ pos ++ neg ++ direct ++ through

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let targets := mainTargets
  unless targets.toList.eraseDups.length == targets.size do throwError "重复目标"
  for t in targets do
    let some (.thmInfo _) := env.find? t | throwError "缺少定理 {t}"
    let used ← collectAxioms t
    for a in used do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do
        throwError "额外公理 {t} {a}"
    logInfo m!"TILE_AXIOMS {t} {used}"
  logInfo m!"TILE_AUDIT_OK {targets.size}"
end Audit592.Tile.Audit
#print Independent592.Ramsey
#print Independent592.Classified
#check Audit592.Tile.triple
#check Audit592.Tile.classification
