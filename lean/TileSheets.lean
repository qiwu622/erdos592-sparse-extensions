import TileSheet0
import TileSheet1
import TileSheet2
import TileSheet3
import TileSheet4
import TileSheet5
import TileSheet6
import TileSheet7
import TileSheet8
import TileSheet9
import TileSheet10
import TileSheet11
import TileSheet12
import TileSheet13
import TileSheet14
import TileSheet15
import TileSheet16
import TileSheet17
import TileSheet18
import TileSheet19

/-! 由 scripts/emit_tile_heads.py 生成。所有头用相同的三输入量词。 -/
namespace Audit592.Tile
open SourceLanguage

theorem all11 : ∀ p ∈ heads11, Complete 1 p := by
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

theorem all12 : ∀ p ∈ heads12, Complete 2 p := by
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

end Audit592.Tile
#print axioms Audit592.Tile.all11
#print axioms Audit592.Tile.all12
