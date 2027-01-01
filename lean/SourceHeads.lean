import SourceHeadData
import SourceHeadBridge
import ConCaso0
import ConCaso1
import ConCaso2
import ConCaso3
import ConCaso4
import ConCaso5
import ConCaso6
import ConCaso7
import ConCaso8
import ConCaso9
import ConCaso10
import ConCaso11
import ConCaso12
import ConCaso13
import ConCaso14
import ConCaso15
import ConCaso16
import ConCaso17
import ConCaso18
import ConCaso19

/-! 由 scripts/source_heads.py 生成，只依赖各头的局部结论及核验过的窗口。 -/
namespace Audit592.SourceLanguage.Heads
open Particion592.Nucleo
set_option maxRecDepth 131072
set_option maxHeartbeats 0
set_option Elab.async false

theorem head0 : HeadCover 1 ⟨1, [(false, 0), (true, 2)]⟩ :=
  covered check0 (A := Caso0.universal) (R := Caso0.columnas)
    (fidedigna (by decide +kernel)) (by decide +kernel) Caso0.casoResuelto

theorem head1 : HeadCover 1 ⟨1, [(false, 0), (true, 0), (false, 1)]⟩ :=
  covered check1 (A := Caso1.universal) (R := Caso1.columnas)
    (fidedigna (by decide +kernel)) (by decide +kernel) Caso1.casoResuelto

theorem head2 : HeadCover 1 ⟨1, [(false, 0), (true, 3), (true, 0), (false, 1)]⟩ :=
  covered check2 (A := Caso2.universal) (R := Caso2.columnas)
    (fidedigna (by decide +kernel)) (by decide +kernel) Caso2.casoResuelto

theorem head3 : HeadCover 1 ⟨2, [(true, 0), (false, 0), (true, 2)]⟩ :=
  covered check3 (A := Caso3.universal) (R := Caso3.columnas)
    (fidedigna (by decide +kernel)) (by decide +kernel) Caso3.casoResuelto

theorem head4 : HeadCover 1 ⟨0, [(true, 0), (false, 1), (false, 0), (true, 2)]⟩ :=
  covered check4 (A := Caso4.universal) (R := Caso4.columnas)
    (fidedigna (by decide +kernel)) (by decide +kernel) Caso4.casoResuelto

theorem head5 : HeadCover 1 ⟨0, [(true, 2), (true, 0), (false, 1), (false, 0), (true, 2), (true, 0)]⟩ :=
  covered check5 (A := Caso5.universal) (R := Caso5.columnas)
    (fidedigna (by decide +kernel)) (by decide +kernel) Caso5.casoResuelto

theorem head6 : HeadCover 1 ⟨0, [(true, 1), (false, 3), (true, 0), (false, 1), (true, 0)]⟩ :=
  covered check6 (A := Caso6.universal) (R := Caso6.columnas)
    (fidedigna (by decide +kernel)) (by decide +kernel) Caso6.casoResuelto

theorem head7 : HeadCover 1 ⟨0, [(true, 2), (true, 0), (false, 3), (true, 1), (false, 0), (true, 2), (true, 0)]⟩ :=
  covered check7 (A := Caso7.universal) (R := Caso7.columnas)
    (fidedigna (by decide +kernel)) (by decide +kernel) Caso7.casoResuelto

theorem head8 : HeadCover 1 ⟨0, [(true, 2), (true, 0), (false, 3), (true, 0), (false, 1), (true, 0)]⟩ :=
  covered check8 (A := Caso8.universal) (R := Caso8.columnas)
    (fidedigna (by decide +kernel)) (by decide +kernel) Caso8.casoResuelto

theorem head9 : HeadCover 1 ⟨1, [(false, 2), (true, 0), (false, 1), (true, 0)]⟩ :=
  covered check9 (A := Caso9.universal) (R := Caso9.columnas)
    (fidedigna (by decide +kernel)) (by decide +kernel) Caso9.casoResuelto

theorem head10 : HeadCover 1 ⟨0, [(true, 2), (true, 0), (false, 3), (true, 0), (false, 1)]⟩ :=
  covered check10 (A := Caso10.universal) (R := Caso10.columnas)
    (fidedigna (by decide +kernel)) (by decide +kernel) Caso10.casoResuelto

theorem head11 : HeadCover 1 ⟨0, [(false, 1), (true, 2), (false, 3), (true, 1), (false, 0), (true, 0)]⟩ :=
  covered check11 (A := Caso11.universal) (R := Caso11.columnas)
    (fidedigna (by decide +kernel)) (by decide +kernel) Caso11.casoResuelto

theorem all11 : ∀ p ∈ heads11, HeadCover 1 p := by
  intro p hp
  simp only [heads11,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact head0
  · exact head1
  · exact head2
  · exact head3
  · exact head4
  · exact head5
  · exact head6
  · exact head7
  · exact head8
  · exact head9
  · exact head10
  · exact head11

theorem head12 : HeadCover 2 ⟨2, [(true, 0), (false, 0), (true, 2)]⟩ :=
  covered check12 (A := Caso12.universal) (R := Caso12.columnas)
    (fidedigna (by decide +kernel)) (by decide +kernel) Caso12.casoResuelto

theorem head13 : HeadCover 2 ⟨1, [(false, 0), (true, 3), (false, 0), (true, 2)]⟩ :=
  covered check13 (A := Caso13.universal) (R := Caso13.columnas)
    (fidedigna (by decide +kernel)) (by decide +kernel) Caso13.casoResuelto

theorem head14 : HeadCover 2 ⟨2, [(true, 1), (false, 0), (true, 2), (false, 1)]⟩ :=
  covered check14 (A := Caso14.universal) (R := Caso14.columnas)
    (fidedigna (by decide +kernel)) (by decide +kernel) Caso14.casoResuelto

theorem head15 : HeadCover 2 ⟨2, [(true, 1), (false, 0), (true, 2), (false, 1), (true, 2), (false, 1)]⟩ :=
  covered check15 (A := Caso15.universal) (R := Caso15.columnas)
    (fidedigna (by decide +kernel)) (by decide +kernel) Caso15.casoResuelto

theorem head16 : HeadCover 2 ⟨2, [(true, 1), (false, 0), (true, 2), (false, 3), (true, 1), (false, 0), (true, 2), (false, 1)]⟩ :=
  covered check16 (A := Caso16.universal) (R := Caso16.columnas)
    (fidedigna (by decide +kernel)) (by decide +kernel) Caso16.casoResuelto

theorem head17 : HeadCover 2 ⟨2, [(true, 0), (false, 1), (false, 0), (true, 2)]⟩ :=
  covered check17 (A := Caso17.universal) (R := Caso17.columnas)
    (fidedigna (by decide +kernel)) (by decide +kernel) Caso17.casoResuelto

theorem head18 : HeadCover 2 ⟨2, [(true, 1), (false, 3), (true, 0), (false, 1), (true, 0)]⟩ :=
  covered check18 (A := Caso18.universal) (R := Caso18.columnas)
    (fidedigna (by decide +kernel)) (by decide +kernel) Caso18.casoResuelto

theorem head19 : HeadCover 2 ⟨2, [(true, 1), (false, 3), (true, 0), (false, 1), (true, 2), (true, 0)]⟩ :=
  covered check19 (A := Caso19.universal) (R := Caso19.columnas)
    (fidedigna (by decide +kernel)) (by decide +kernel) Caso19.casoResuelto

theorem all12 : ∀ p ∈ heads12, HeadCover 2 p := by
  intro p hp
  simp only [heads12,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact head12
  · exact head13
  · exact head14
  · exact head15
  · exact head16
  · exact head17
  · exact head18
  · exact head19

#print axioms all11
#print axioms all12
end Audit592.SourceLanguage.Heads
