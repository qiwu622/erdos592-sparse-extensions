import RayData
/-! 脚本 scripts/emit_ray592.py 生成。仅在专属 Colab 上归约。 -/
namespace Audit592.Coord.Ray
set_option maxHeartbeats 8000000
set_option maxRecDepth 65536

private theorem enum3 {P : Fin 3 → Prop} (a0 : P 0) (a1 : P 1) (a2 : P 2) : ∀ i, P i := by
  intro i
  rcases (show ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2 by decide) i with rfl|rfl|rfl <;> assumption

private theorem enum4 {P : Fin 4 → Prop} (a0 : P 0) (a1 : P 1) (a2 : P 2) (a3 : P 3) : ∀ i, P i := by
  intro i
  rcases (show ∀ i : Fin 4, i=0 ∨ i=1 ∨ i=2 ∨ i=3 by decide) i with rfl|rfl|rfl|rfl <;> assumption

private theorem edge0102 : plane141 0 1 0 2 = true := by decide +kernel
private theorem edge0103 : plane141 0 1 0 3 = true := by decide +kernel
private theorem edge0112 : plane141 0 1 1 2 = true := by decide +kernel
private theorem edge0113 : plane141 0 1 1 3 = true := by decide +kernel
private theorem edge0120 : plane141 0 1 2 0 = true := by decide +kernel
private theorem edge0121 : plane141 0 1 2 1 = true := by decide +kernel
private theorem edge0122 : plane141 0 1 2 2 = true := by decide +kernel
private theorem edge0123 : plane141 0 1 2 3 = true := by decide +kernel
private theorem edge0130 : plane141 0 1 3 0 = true := by decide +kernel
private theorem edge0131 : plane141 0 1 3 1 = true := by decide +kernel
private theorem edge0132 : plane141 0 1 3 2 = true := by decide +kernel
private theorem edge0133 : plane141 0 1 3 3 = true := by decide +kernel
private theorem edge0202 : plane141 0 2 0 2 = true := by decide +kernel
private theorem edge0203 : plane141 0 2 0 3 = true := by decide +kernel
private theorem edge0212 : plane141 0 2 1 2 = true := by decide +kernel
private theorem edge0213 : plane141 0 2 1 3 = true := by decide +kernel
private theorem edge0220 : plane141 0 2 2 0 = true := by decide +kernel
private theorem edge0221 : plane141 0 2 2 1 = true := by decide +kernel
private theorem edge0222 : plane141 0 2 2 2 = true := by decide +kernel
private theorem edge0223 : plane141 0 2 2 3 = true := by decide +kernel
private theorem edge0230 : plane141 0 2 3 0 = true := by decide +kernel
private theorem edge0231 : plane141 0 2 3 1 = true := by decide +kernel
private theorem edge0232 : plane141 0 2 3 2 = true := by decide +kernel
private theorem edge0233 : plane141 0 2 3 3 = true := by decide +kernel
private theorem edge0302 : plane141 0 3 0 2 = true := by decide +kernel
private theorem edge0303 : plane141 0 3 0 3 = true := by decide +kernel
private theorem edge0312 : plane141 0 3 1 2 = true := by decide +kernel
private theorem edge0313 : plane141 0 3 1 3 = true := by decide +kernel
private theorem edge0320 : plane141 0 3 2 0 = true := by decide +kernel
private theorem edge0321 : plane141 0 3 2 1 = true := by decide +kernel
private theorem edge0322 : plane141 0 3 2 2 = true := by decide +kernel
private theorem edge0323 : plane141 0 3 2 3 = true := by decide +kernel
private theorem edge0330 : plane141 0 3 3 0 = true := by decide +kernel
private theorem edge0331 : plane141 0 3 3 1 = true := by decide +kernel
private theorem edge0332 : plane141 0 3 3 2 = true := by decide +kernel
private theorem edge0333 : plane141 0 3 3 3 = true := by decide +kernel
private theorem edge1102 : plane141 1 1 0 2 = true := by decide +kernel
private theorem edge1103 : plane141 1 1 0 3 = true := by decide +kernel
private theorem edge1112 : plane141 1 1 1 2 = true := by decide +kernel
private theorem edge1113 : plane141 1 1 1 3 = true := by decide +kernel
private theorem edge1120 : plane141 1 1 2 0 = true := by decide +kernel
private theorem edge1121 : plane141 1 1 2 1 = true := by decide +kernel
private theorem edge1122 : plane141 1 1 2 2 = true := by decide +kernel
private theorem edge1123 : plane141 1 1 2 3 = true := by decide +kernel
private theorem edge1130 : plane141 1 1 3 0 = true := by decide +kernel
private theorem edge1131 : plane141 1 1 3 1 = true := by decide +kernel
private theorem edge1132 : plane141 1 1 3 2 = true := by decide +kernel
private theorem edge1133 : plane141 1 1 3 3 = true := by decide +kernel
private theorem edge1202 : plane141 1 2 0 2 = true := by decide +kernel
private theorem edge1203 : plane141 1 2 0 3 = true := by decide +kernel
private theorem edge1212 : plane141 1 2 1 2 = true := by decide +kernel
private theorem edge1213 : plane141 1 2 1 3 = true := by decide +kernel
private theorem edge1220 : plane141 1 2 2 0 = true := by decide +kernel
private theorem edge1221 : plane141 1 2 2 1 = true := by decide +kernel
private theorem edge1222 : plane141 1 2 2 2 = true := by decide +kernel
private theorem edge1223 : plane141 1 2 2 3 = true := by decide +kernel
private theorem edge1230 : plane141 1 2 3 0 = true := by decide +kernel
private theorem edge1231 : plane141 1 2 3 1 = true := by decide +kernel
private theorem edge1232 : plane141 1 2 3 2 = true := by decide +kernel
private theorem edge1233 : plane141 1 2 3 3 = true := by decide +kernel
private theorem edge1302 : plane141 1 3 0 2 = true := by decide +kernel
private theorem edge1303 : plane141 1 3 0 3 = true := by decide +kernel
private theorem edge1312 : plane141 1 3 1 2 = true := by decide +kernel
private theorem edge1313 : plane141 1 3 1 3 = true := by decide +kernel
private theorem edge1320 : plane141 1 3 2 0 = true := by decide +kernel
private theorem edge1321 : plane141 1 3 2 1 = true := by decide +kernel
private theorem edge1322 : plane141 1 3 2 2 = true := by decide +kernel
private theorem edge1323 : plane141 1 3 2 3 = true := by decide +kernel
private theorem edge1330 : plane141 1 3 3 0 = true := by decide +kernel
private theorem edge1331 : plane141 1 3 3 1 = true := by decide +kernel
private theorem edge1332 : plane141 1 3 3 2 = true := by decide +kernel
private theorem edge1333 : plane141 1 3 3 3 = true := by decide +kernel
private theorem edge2102 : plane141 2 1 0 2 = true := by decide +kernel
private theorem edge2103 : plane141 2 1 0 3 = true := by decide +kernel
private theorem edge2112 : plane141 2 1 1 2 = true := by decide +kernel
private theorem edge2113 : plane141 2 1 1 3 = true := by decide +kernel
private theorem edge2120 : plane141 2 1 2 0 = true := by decide +kernel
private theorem edge2121 : plane141 2 1 2 1 = true := by decide +kernel
private theorem edge2122 : plane141 2 1 2 2 = true := by decide +kernel
private theorem edge2123 : plane141 2 1 2 3 = true := by decide +kernel
private theorem edge2130 : plane141 2 1 3 0 = true := by decide +kernel
private theorem edge2131 : plane141 2 1 3 1 = true := by decide +kernel
private theorem edge2132 : plane141 2 1 3 2 = true := by decide +kernel
private theorem edge2133 : plane141 2 1 3 3 = true := by decide +kernel
private theorem edge2202 : plane141 2 2 0 2 = true := by decide +kernel
private theorem edge2203 : plane141 2 2 0 3 = true := by decide +kernel
private theorem edge2212 : plane141 2 2 1 2 = true := by decide +kernel
private theorem edge2213 : plane141 2 2 1 3 = true := by decide +kernel
private theorem edge2220 : plane141 2 2 2 0 = true := by decide +kernel
private theorem edge2221 : plane141 2 2 2 1 = true := by decide +kernel
private theorem edge2222 : plane141 2 2 2 2 = true := by decide +kernel
private theorem edge2223 : plane141 2 2 2 3 = true := by decide +kernel
private theorem edge2230 : plane141 2 2 3 0 = true := by decide +kernel
private theorem edge2231 : plane141 2 2 3 1 = true := by decide +kernel
private theorem edge2232 : plane141 2 2 3 2 = true := by decide +kernel
private theorem edge2233 : plane141 2 2 3 3 = true := by decide +kernel
private theorem edge2302 : plane141 2 3 0 2 = true := by decide +kernel
private theorem edge2303 : plane141 2 3 0 3 = true := by decide +kernel
private theorem edge2312 : plane141 2 3 1 2 = true := by decide +kernel
private theorem edge2313 : plane141 2 3 1 3 = true := by decide +kernel
private theorem edge2320 : plane141 2 3 2 0 = true := by decide +kernel
private theorem edge2321 : plane141 2 3 2 1 = true := by decide +kernel
private theorem edge2322 : plane141 2 3 2 2 = true := by decide +kernel
private theorem edge2323 : plane141 2 3 2 3 = true := by decide +kernel
private theorem edge2330 : plane141 2 3 3 0 = true := by decide +kernel
private theorem edge2331 : plane141 2 3 3 1 = true := by decide +kernel
private theorem edge2332 : plane141 2 3 3 2 = true := by decide +kernel
private theorem edge2333 : plane141 2 3 3 3 = true := by decide +kernel

theorem checked_planes : PlaneOK (pad word141) reverseData := by
  unfold PlaneOK
  apply enum3 <;> apply enum3 <;> apply enum4 <;> apply enum4
  · exact rfl
  · exact rfl
  · exact edge0102
  · exact edge0103
  · exact rfl
  · exact rfl
  · exact edge0112
  · exact edge0113
  · exact edge0120
  · exact edge0121
  · exact edge0122
  · exact edge0123
  · exact edge0130
  · exact edge0131
  · exact edge0132
  · exact edge0133
  · exact rfl
  · exact rfl
  · exact edge0202
  · exact edge0203
  · exact rfl
  · exact rfl
  · exact edge0212
  · exact edge0213
  · exact edge0220
  · exact edge0221
  · exact edge0222
  · exact edge0223
  · exact edge0230
  · exact edge0231
  · exact edge0232
  · exact edge0233
  · exact rfl
  · exact rfl
  · exact edge0302
  · exact edge0303
  · exact rfl
  · exact rfl
  · exact edge0312
  · exact edge0313
  · exact edge0320
  · exact edge0321
  · exact edge0322
  · exact edge0323
  · exact edge0330
  · exact edge0331
  · exact edge0332
  · exact edge0333
  · exact rfl
  · exact rfl
  · exact edge1102
  · exact edge1103
  · exact rfl
  · exact rfl
  · exact edge1112
  · exact edge1113
  · exact edge1120
  · exact edge1121
  · exact edge1122
  · exact edge1123
  · exact edge1130
  · exact edge1131
  · exact edge1132
  · exact edge1133
  · exact rfl
  · exact rfl
  · exact edge1202
  · exact edge1203
  · exact rfl
  · exact rfl
  · exact edge1212
  · exact edge1213
  · exact edge1220
  · exact edge1221
  · exact edge1222
  · exact edge1223
  · exact edge1230
  · exact edge1231
  · exact edge1232
  · exact edge1233
  · exact rfl
  · exact rfl
  · exact edge1302
  · exact edge1303
  · exact rfl
  · exact rfl
  · exact edge1312
  · exact edge1313
  · exact edge1320
  · exact edge1321
  · exact edge1322
  · exact edge1323
  · exact edge1330
  · exact edge1331
  · exact edge1332
  · exact edge1333
  · exact rfl
  · exact rfl
  · exact edge2102
  · exact edge2103
  · exact rfl
  · exact rfl
  · exact edge2112
  · exact edge2113
  · exact edge2120
  · exact edge2121
  · exact edge2122
  · exact edge2123
  · exact edge2130
  · exact edge2131
  · exact edge2132
  · exact edge2133
  · exact rfl
  · exact rfl
  · exact edge2202
  · exact edge2203
  · exact rfl
  · exact rfl
  · exact edge2212
  · exact edge2213
  · exact edge2220
  · exact edge2221
  · exact edge2222
  · exact edge2223
  · exact edge2230
  · exact edge2231
  · exact edge2232
  · exact edge2233
  · exact rfl
  · exact rfl
  · exact edge2302
  · exact edge2303
  · exact rfl
  · exact rfl
  · exact edge2312
  · exact edge2313
  · exact edge2320
  · exact edge2321
  · exact edge2322
  · exact edge2323
  · exact edge2330
  · exact edge2331
  · exact edge2332
  · exact edge2333
open Particion592.Reflejo.Minimo in
theorem back_planes : BackOK allowed reverseData := by
  unfold BackOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms back_planes
#print axioms checked_planes
end Audit592.Coord.Ray
