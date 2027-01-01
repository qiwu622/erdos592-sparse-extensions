import BoxRange

/-! 分别审计序数分类、布尔证书的两个方向以及第 4 号来源的下界。 -/
open Lean Independent592 Audit592 Audit592.Coord Audit592.Coord.Mix
namespace Audit592.Box.Audit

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
  #[``Gateway.row,``Gateway.tiles,``Tile.all11,``Tile.all12,
    ``Tile.complete,``Tile.embed,``SourceLanguage.Checked.exact,
    ``Tile.close,``Tile.chooseMask,``Tile.merge,``Tile.sheet,``Tile.tile,``Tile.scan,
    ``Tile.uniform,``Tile.readThree,``Tile.finalProgram,``Tile.reversePlay,
    ``Phase.readers,``Phase.left,``Phase.right,``Phase.adjust,``Phase.phase,
    ``compile_sound,``build_segment,``stay,``turn,
    ``Particion592.Nucleo.Lista.menu,``Particion592.Nucleo.Probada.correcta,
    ``Particion592.Nucleo.proyeccion,``Particion592.Nucleo.consultar,
    ``Particion592.Nucleo.locales,``Particion592.Nucleo.paso,``Particion592.Nucleo.origen] ++
  indexes "Audit592.Tile.head" "" ++ indexes "Audit592.Tile.Case" ".chart" ++
  indexes "Audit592.SourceLanguage.Heads.check" "" ++
  indexes "Particion592.Nucleo.Caso" ".acreditaL" ++ indexes "Particion592.Nucleo.Caso" ".refutacion"

def pos : Array Name :=
  #[``PhaseProof.classification_of,``PhaseProof.positive_of,``PhaseProof.coord_of,``MixCert.all_iff,``MixCert.reduce,
    ``Threshold.together_iff,``Threshold.Covers.positive,``Threshold.Covers.small,
    ``Threshold.Covers.three,``Threshold.Covers.material,``Threshold.Covers.forms,``Threshold.operation]
def neg : Array Name :=
  #[``edge_necessary,``Codes.Binary.dead1,``Codes.Binary.dead2,``Codes.Binary.dead3,``Codes.Binary.dead4]

def soundness : Array Name :=
  #[``products,``header_of,``Certificate.product,``Certificate.solo,``RUP.unsat,``RUP.spread_sound,
    ``Evidence.correct,``OK.restrict,``Plan.solo,``checkBand_sound,``journey_sound,
    ``direct_sound,``mirror_sound,``narrow_sound,``Link.valid]

def completeness : Array Name :=
  #[``list_iff,``in_headers,``list_exact,``certificate_iff,``Build.total,``Build.sizes,``Build.recover,
    ``Build.columns_tree,``Build.certify,``Build.numbered,``Build.plane_exists,``Build.change,
    ``Build.Plane.reject,``Build.Plane.some_state,``Build.Plane.link_ok,``Build.Plane.prune,
    ``Build.Track.plan,``Build.Track.band,``Build.Track.journey,``Build.Plane.edge,
    ``Build.Zone.change,``Build.Zone.next,``Build.Zone.done,
    ``RUP.Tree.split,``RUP.Tree.branch,``RUP.Tree.split_refs,``RUP.Tree.finish,``RUP.Tree.done,
    ``Tensor.equal_iff,``Tensor.joint_iff,``Tensor.parse_iff,``Tensor.compiled,
    ``Tensor.stamp_iff,``Tensor.valid_glue]

def common : Array Name := through ++ completeness

def ordinal : Array Name :=
  #[``Gateway.triple,``Gateway.result,``classified_three,``classification,``Gateway.accepted,``Gateway.table] ++
  pos ++ neg ++ direct ++ soundness ++ common

def cost : Array Name :=
  #[``Gateway.list_threshold,``Gateway.threshold,``Gateway.four,``Gateway.all_at,``Gateway.witnesses,
    ``Box.count,``Four.listed,``Four.contains,``Four.member,``Four.final_factor,``Four.loop,``Four.breaks,
    ``Ray.many,``Ray.Blocks.nonempty,``Ray.Blocks.batch_spec,``Ray.Blocks.inject,
    ``Ray.Blocks.count,``Ray.Blocks.traced,``Ray.Blocks.route,``Ray.Blocks.jump,
    ``Ray.joint_iff,``Ray.joint_exact,``Ray.Verified.bound,``Ray.Verified.joined,``Ray.rises,
    ``Ray.Link.simulate,``Ray.local_step,``Ray.BackOK.lift,``Ray.checked_planes,``Ray.back_planes,
    ``Ray.readX,``Ray.readY,``Ray.readZ]

def mainTargets : Array Name :=
  ordinal ++ cost ++ #[``Gateway.products_iff,``Gateway.products_threshold]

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
    logInfo m!"BOX_AXIOMS {t} {used}"
  logInfo m!"BOX_AUDIT_OK {targets.size}"
end Audit592.Box.Audit
#print Independent592.Ramsey
#print Independent592.Classified
#check Audit592.Box.Gateway.triple
#check Audit592.Box.Gateway.result
#check Audit592.Box.Gateway.list_threshold
