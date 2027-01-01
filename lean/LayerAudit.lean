import CompactAudit
import OrdinalClassification
import OrdinalFour
import OrdinalFinite
import QuadExact
import PackTriangle

/-! 检查分层构造与分类入口的实际公理。 -/
open Lean Independent592 Particion592.Rangos
set_option maxHeartbeats 0 in
run_cmd do
  let targets := #[
    ``PackTriangle.criterion,
    ``Particion592.Modelos.Four.extraer, ``Particion592.Modelos.Four.incompatible,
    ``Particion592.Modelos.Four.clear, ``Particion592.Modelos.Four.rows,
    ``Particion592.Modelos.Four.one_type, ``Particion592.Modelos.Four.same,
    ``Particion592.Modelos.Four.three, ``Particion592.Modelos.Four.forward_three,
    ``Particion592.Modelos.Four.exact_two, ``Particion592.Modelos.Four.other,
    ``Anclaje.mirror_hits, ``Anclaje.pair_layers, ``Anclaje.pair_successor,
    ``Particion592.Modelos.Cube.no_apart, ``Particion592.Modelos.Cube.apart_split,
    ``Particion592.Modelos.Cube.common_six, ``Particion592.Modelos.Cube.RegularSix.read,
    ``Particion592.Modelos.Cube.simultaneous, ``Particion592.Modelos.Cube.meet_bad,
    ``Particion592.Modelos.Cube.common_row, ``Particion592.Modelos.Cube.TailSix.read,
    ``Particion592.Modelos.Cube.diagonal, ``Particion592.Modelos.Cube.fusion,
    ``Particion592.Modelos.Cube.countable, ``Particion592.Modelos.Cube.trim_bad,
    ``Particion592.Modelos.Cube.empty_meet,
    ``Particion592.Modelos.Cube.normalize, ``Particion592.Modelos.Cube.normal_rows,
    ``Particion592.Modelos.Cube.pull_bad, ``Particion592.Modelos.Cube.dichotomy,
    ``Particion592.Modelos.Cube.universal, ``Particion592.Modelos.Cube.standard_bad,
    ``Particion592.Modelos.Cube.persistent, ``Particion592.Modelos.Cube.recurrent_iff,
    ``finite_split, ``finite_high, ``not_three, ``Anclaje.quad_successor,
    ``Anclaje.quad_layers, ``Anclaje.quad_hits,
    ``Particion592.Modelos.Cube.patterns, ``Particion592.Modelos.Cube.rows,
    ``Particion592.Modelos.Cube.red_cube, ``Particion592.Modelos.Cube.infinite_row,
    ``Particion592.Modelos.Cube.no_forward_cube,
    ``bad_excludes, ``bad_iff_failure, ``classified_candidate,
    ``edge_necessary, ``excluded_layers, ``universal_witness,
    ``avoiding_iff, ``length_required, ``layered_iff,
    ``edge_via_layers, ``optimal_iff, ``attain_iff,
    ``triple_layers, ``forward_iff, ``forward_power,
    ``FiniteForward.select, ``FiniteForward.pull, ``pattern_forward,
    ``last_cap, ``finite_words, ``pattern_layers, ``head_cap,
    ``LayerProof.layers_of_inadmissible, ``not_candidate_layers,
    ``Layers.pull, ``Layers.hit, ``Layers.tail, ``Layers.after,
    ``Layers.cofinal, ``Layers.diagonal, ``Layers.endpoint,
    ``Layers.limit_windows, ``Layers.exact_windows, ``Breaks.embed,
    ``Breaks.upper, ``Anclaje.anchored, ``Anclaje.limit_sparse,
    ``successor_exact, ``successor_bound, ``limit_bound,
    ``spectrum_of_inadmissible, ``ordinal_rank_iff, ``failure_iff_rank,
    ``Independent592.Margin.edge_budget, ``Independent592.Margin.graph_boundary,
    ``Independent592.Margin.edge_scale]
  unless targets.toList.eraseDups.length == targets.size do throwError "重复目标"
  for t in targets do
    let used ← collectAxioms t
    for ax in used do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "额外公理 {t} {ax}"
    logInfo m!"LAYER_AXIOMS {t} {used}"
  logInfo m!"LAYER_AUDIT_OK {targets.size}"
#print Independent592.Avoiding
#print Independent592.LengthOK
#check Independent592.attain_iff
#check Independent592.optimal_iff
#check Independent592.forward_iff
#check Independent592.edge_via_layers
