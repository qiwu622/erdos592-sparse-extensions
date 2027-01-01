import SourceLanguage

/-! 此文件由 scripts/source_cover.py 生成。 -/
namespace Audit592.SourceLanguage

def heads11 : List Pattern := [
  ⟨1, [(false, 0), (true, 2)]⟩,
  ⟨1, [(false, 0), (true, 0), (false, 1)]⟩,
  ⟨1, [(false, 0), (true, 3), (true, 0), (false, 1)]⟩,
  ⟨2, [(true, 0), (false, 0), (true, 2)]⟩,
  ⟨0, [(true, 0), (false, 1), (false, 0), (true, 2)]⟩,
  ⟨0, [(true, 2), (true, 0), (false, 1), (false, 0), (true, 2), (true, 0)]⟩,
  ⟨0, [(true, 1), (false, 3), (true, 0), (false, 1), (true, 0)]⟩,
  ⟨0, [(true, 2), (true, 0), (false, 3), (true, 1), (false, 0), (true, 2), (true, 0)]⟩,
  ⟨0, [(true, 2), (true, 0), (false, 3), (true, 0), (false, 1), (true, 0)]⟩,
  ⟨1, [(false, 2), (true, 0), (false, 1), (true, 0)]⟩,
  ⟨0, [(true, 2), (true, 0), (false, 3), (true, 0), (false, 1)]⟩,
  ⟨0, [(false, 1), (true, 2), (false, 3), (true, 1), (false, 0), (true, 0)]⟩
]

def extra11 : List Pattern := [
  ⟨2, [(true, 0), (false, 1)]⟩,
  ⟨1, [(false, 0), (true, 0), (false, 1)]⟩,
  ⟨1, [(false, 0), (true, 3), (true, 0), (false, 1)]⟩,
  ⟨2, [(true, 0), (false, 0), (true, 2)]⟩,
  ⟨2, [(true, 0), (false, 1), (false, 0), (true, 0)]⟩,
  ⟨0, [(true, 2), (true, 0), (false, 1), (false, 0), (true, 2), (true, 0)]⟩,
  ⟨0, [(true, 1), (false, 0), (true, 3), (false, 1), (true, 0)]⟩,
  ⟨0, [(true, 2), (true, 0), (false, 1), (true, 3), (false, 0), (true, 2), (true, 0)]⟩,
  ⟨0, [(true, 1), (false, 0), (true, 3), (false, 0), (true, 2), (true, 0)]⟩,
  ⟨0, [(true, 1), (false, 0), (true, 2), (false, 1)]⟩,
  ⟨1, [(false, 0), (true, 3), (false, 0), (true, 2), (true, 0)]⟩,
  ⟨0, [(true, 0), (false, 1), (true, 3), (false, 2), (true, 1), (false, 0)]⟩
]

def rows11 : Array Row := #[
  ⟨[⟨1, []⟩, ⟨2, []⟩, ⟨1, [(false, 0), (true, 2)]⟩, ⟨1, [(false, 0), (true, 0), (false, 1)]⟩, ⟨1, [(false, 2), (true, 0), (false, 1), (true, 0)]⟩, ⟨0, [(false, 1), (true, 2), (false, 3), (true, 1), (false, 0), (true, 0)]⟩, ⟨1, [(false, 0), (true, 3), (false, 0), (true, 2), (true, 0)]⟩, ⟨1, [(false, 0), (true, 3), (true, 0), (false, 1)]⟩, ⟨2, [(true, 0), (false, 1)]⟩, ⟨0, [(true, 0), (false, 1), (false, 0), (true, 2)]⟩, ⟨2, [(true, 0), (false, 1), (false, 0), (true, 0)]⟩, ⟨2, [(true, 0), (false, 0), (true, 2)]⟩, ⟨0, [(true, 1), (false, 0), (true, 2), (false, 1)]⟩, ⟨0, [(true, 1), (false, 3), (true, 0), (false, 1), (true, 0)]⟩, ⟨0, [(true, 0), (false, 1), (true, 3), (false, 2), (true, 1), (false, 0)]⟩, ⟨0, [(true, 1), (false, 0), (true, 3), (false, 0), (true, 2), (true, 0)]⟩, ⟨0, [(true, 2), (true, 0), (false, 1), (false, 0), (true, 2), (true, 0)]⟩, ⟨0, [(true, 2), (true, 0), (false, 3), (true, 0), (false, 1)]⟩, ⟨0, [(true, 2), (true, 0), (false, 3), (true, 0), (false, 1), (true, 0)]⟩, ⟨0, [(true, 2), (true, 0), (false, 3), (true, 1), (false, 0), (true, 2), (true, 0)]⟩], 1, 2⟩,
  ⟨[⟨1, []⟩, ⟨1, [(false, 0), (true, 2)]⟩, ⟨1, [(false, 0), (true, 0), (false, 1)]⟩, ⟨1, [(false, 2), (true, 0), (false, 1), (true, 0)]⟩, ⟨1, [(false, 0), (true, 3), (false, 0), (true, 2), (true, 0)]⟩, ⟨1, [(false, 0), (true, 3), (true, 0), (false, 1)]⟩, ⟨0, [(true, 2)]⟩, ⟨0, [(true, 0), (false, 1)]⟩, ⟨2, [(true, 0), (false, 1), (true, 0)]⟩, ⟨1, [(true, 2), (false, 3), (true, 1), (false, 0), (true, 0)]⟩, ⟨0, [(true, 3), (false, 0), (true, 2), (true, 0)]⟩, ⟨0, [(true, 3), (true, 0), (false, 1)]⟩], 1, 3⟩,
  ⟨[⟨2, []⟩, ⟨0, [(false, 1)]⟩, ⟨0, [(false, 1), (false, 0), (true, 0)]⟩, ⟨0, [(false, 1), (false, 0), (true, 2)]⟩, ⟨0, [(false, 0), (true, 2)]⟩, ⟨1, [(false, 0), (true, 2), (false, 1)]⟩, ⟨1, [(false, 3), (true, 0), (false, 1), (true, 0)]⟩, ⟨0, [(false, 1), (true, 3), (false, 2), (true, 1), (false, 0)]⟩, ⟨1, [(false, 0), (true, 3), (false, 0), (true, 2), (true, 0)]⟩, ⟨2, [(true, 0), (false, 1)]⟩, ⟨2, [(true, 0), (false, 1), (false, 0), (true, 0)]⟩, ⟨2, [(true, 0), (false, 1), (false, 0), (true, 2), (true, 0)]⟩, ⟨2, [(true, 0), (false, 0), (true, 2)]⟩, ⟨2, [(true, 0), (false, 3), (true, 0), (false, 1)]⟩, ⟨2, [(true, 0), (false, 3), (true, 0), (false, 1), (true, 0)]⟩, ⟨2, [(true, 0), (false, 3), (true, 1), (false, 0), (true, 2), (true, 0)]⟩], 4, 5⟩,
  ⟨[⟨2, []⟩, ⟨0, [(false, 1)]⟩, ⟨0, [(false, 1), (true, 0)]⟩, ⟨2, [(false, 3), (true, 1), (false, 0), (true, 0)]⟩, ⟨3, [(false, 0), (true, 2), (true, 0)]⟩, ⟨3, [(true, 0), (false, 1)]⟩, ⟨2, [(true, 0), (false, 1), (true, 0)]⟩], 6, 3⟩,
  ⟨[⟨1, []⟩, ⟨1, [(false, 0), (true, 0)]⟩, ⟨1, [(false, 0), (true, 2)]⟩, ⟨1, [(false, 0), (true, 2), (false, 1)]⟩, ⟨1, [(false, 3), (true, 0), (false, 1), (true, 0)]⟩, ⟨1, [(false, 0), (true, 3), (false, 0), (true, 2), (true, 0)]⟩, ⟨0, [(true, 2)]⟩, ⟨0, [(true, 2), (false, 1)]⟩, ⟨3, [(true, 0), (false, 1), (true, 0)]⟩, ⟨1, [(true, 3), (false, 2), (true, 1), (false, 0)]⟩, ⟨0, [(true, 3), (false, 0), (true, 2), (true, 0)]⟩], 7, 8⟩,
  ⟨[⟨2, []⟩, ⟨0, [(false, 1)]⟩, ⟨0, [(false, 1), (false, 0), (true, 0)]⟩, ⟨0, [(false, 1), (false, 0), (true, 2), (true, 0)]⟩, ⟨0, [(false, 0), (true, 2)]⟩, ⟨0, [(false, 3), (true, 0), (false, 1)]⟩, ⟨0, [(false, 3), (true, 0), (false, 1), (true, 0)]⟩, ⟨0, [(false, 3), (true, 1), (false, 0), (true, 2), (true, 0)]⟩, ⟨2, [(true, 0), (false, 1)]⟩, ⟨2, [(true, 0), (false, 1), (false, 0), (true, 0)]⟩, ⟨2, [(true, 0), (false, 1), (false, 0), (true, 2), (true, 0)]⟩, ⟨2, [(true, 0), (false, 0), (true, 2)]⟩, ⟨2, [(true, 0), (false, 3), (true, 0), (false, 1)]⟩, ⟨2, [(true, 0), (false, 3), (true, 0), (false, 1), (true, 0)]⟩, ⟨2, [(true, 0), (false, 3), (true, 1), (false, 0), (true, 2), (true, 0)]⟩], 9, 5⟩,
  ⟨[⟨1, []⟩, ⟨3, [(false, 0), (true, 2), (true, 0)]⟩, ⟨1, [(true, 0)]⟩, ⟨3, [(true, 0), (false, 1)]⟩, ⟨3, [(true, 1), (false, 0), (true, 0)]⟩, ⟨0, [(true, 2), (true, 0)]⟩], 6, 10⟩,
  ⟨[⟨1, []⟩, ⟨1, [(false, 0), (true, 0)]⟩, ⟨1, [(false, 0), (true, 2)]⟩, ⟨1, [(false, 0), (true, 2), (false, 1)]⟩, ⟨1, [(false, 0), (true, 3), (false, 0), (true, 2), (true, 0)]⟩, ⟨0, [(true, 0)]⟩, ⟨0, [(true, 2)]⟩, ⟨0, [(true, 2), (false, 1)]⟩, ⟨3, [(true, 0), (false, 1), (true, 0)]⟩, ⟨1, [(true, 3), (false, 2), (true, 1), (false, 0)]⟩, ⟨0, [(true, 3), (false, 0), (true, 2), (true, 0)]⟩], 7, 11⟩,
  ⟨[⟨2, []⟩, ⟨2, [(false, 1)]⟩, ⟨0, [(false, 1), (true, 0)]⟩, ⟨3, [(false, 2), (true, 1), (false, 0)]⟩, ⟨3, [(false, 0), (true, 2), (true, 0)]⟩, ⟨3, [(true, 0), (false, 1), (true, 0)]⟩], 12, 8⟩,
  ⟨[⟨1, []⟩, ⟨1, [(false, 0), (true, 0)]⟩, ⟨1, [(false, 0), (true, 2), (true, 0)]⟩, ⟨0, [(true, 2)]⟩, ⟨3, [(true, 0), (false, 1)]⟩, ⟨3, [(true, 0), (false, 1), (true, 0)]⟩, ⟨3, [(true, 1), (false, 0), (true, 2), (true, 0)]⟩], 13, 14⟩,
  ⟨[⟨0, []⟩, ⟨0, [(false, 1)]⟩, ⟨1, [(false, 0), (true, 0)]⟩, ⟨3, [(false, 0), (true, 2), (true, 0)]⟩, ⟨2, [(true, 0)]⟩, ⟨3, [(true, 0), (false, 1)]⟩, ⟨3, [(true, 1), (false, 0), (true, 0)]⟩], 15, 10⟩,
  ⟨[⟨0, []⟩, ⟨2, []⟩, ⟨2, [(false, 1)]⟩, ⟨0, [(false, 1), (true, 0)]⟩, ⟨3, [(false, 2), (true, 1), (false, 0)]⟩, ⟨3, [(false, 0), (true, 2), (true, 0)]⟩, ⟨3, [(true, 0), (false, 1), (true, 0)]⟩], 12, 8⟩,
  ⟨[⟨1, []⟩, ⟨3, [(false, 2), (true, 1), (false, 0)]⟩, ⟨3, [(false, 0), (true, 2), (true, 0)]⟩, ⟨1, [(true, 0)]⟩, ⟨2, [(true, 1), (false, 0)]⟩, ⟨3, [(true, 0), (false, 1), (true, 0)]⟩, ⟨0, [(true, 2), (true, 0)]⟩], 12, 16⟩,
  ⟨[⟨1, []⟩, ⟨1, [(false, 0), (true, 0)]⟩, ⟨1, [(false, 0), (true, 2), (true, 0)]⟩, ⟨0, [(true, 0)]⟩, ⟨3, [(true, 0), (false, 1)]⟩, ⟨3, [(true, 0), (false, 1), (true, 0)]⟩, ⟨3, [(true, 1), (false, 0), (true, 2), (true, 0)]⟩, ⟨0, [(true, 2), (true, 0)]⟩], 13, 17⟩,
  ⟨[⟨2, []⟩, ⟨0, [(false, 1)]⟩, ⟨0, [(false, 1), (true, 0)]⟩, ⟨1, [(false, 0), (true, 2), (true, 0)]⟩, ⟨3, [(true, 0), (false, 1)]⟩, ⟨3, [(true, 0), (false, 1), (true, 0)]⟩, ⟨3, [(true, 1), (false, 0), (true, 2), (true, 0)]⟩], 18, 14⟩,
  ⟨[⟨1, []⟩, ⟨1, [(false, 0), (true, 0)]⟩, ⟨3, [(false, 0), (true, 2), (true, 0)]⟩, ⟨0, [(true, 0)]⟩, ⟨3, [(true, 0), (false, 1)]⟩, ⟨3, [(true, 1), (false, 0), (true, 0)]⟩, ⟨0, [(true, 2), (true, 0)]⟩], 15, 10⟩,
  ⟨[⟨0, []⟩, ⟨1, [(false, 0)]⟩, ⟨0, [(false, 1), (true, 0)]⟩, ⟨3, [(false, 2), (true, 1), (false, 0)]⟩, ⟨3, [(false, 0), (true, 2), (true, 0)]⟩, ⟨2, [(true, 0)]⟩, ⟨2, [(true, 1), (false, 0)]⟩, ⟨3, [(true, 0), (false, 1), (true, 0)]⟩], 19, 16⟩,
  ⟨[⟨0, []⟩, ⟨0, [(false, 1)]⟩, ⟨0, [(false, 1), (true, 0)]⟩, ⟨1, [(false, 0), (true, 2), (true, 0)]⟩, ⟨2, [(true, 0)]⟩, ⟨3, [(true, 0), (false, 1)]⟩, ⟨3, [(true, 0), (false, 1), (true, 0)]⟩, ⟨3, [(true, 1), (false, 0), (true, 2), (true, 0)]⟩], 18, 17⟩,
  ⟨[⟨1, []⟩, ⟨1, [(false, 0), (true, 2), (true, 0)]⟩, ⟨1, [(true, 0)]⟩, ⟨3, [(true, 0), (false, 1)]⟩, ⟨3, [(true, 0), (false, 1), (true, 0)]⟩, ⟨3, [(true, 1), (false, 0), (true, 2), (true, 0)]⟩, ⟨0, [(true, 2), (true, 0)]⟩], 18, 17⟩,
  ⟨[⟨0, []⟩, ⟨1, [(false, 0)]⟩, ⟨3, [(false, 2), (true, 1), (false, 0)]⟩, ⟨3, [(false, 0), (true, 2), (true, 0)]⟩, ⟨1, [(true, 0)]⟩, ⟨2, [(true, 1), (false, 0)]⟩, ⟨3, [(true, 0), (false, 1), (true, 0)]⟩, ⟨0, [(true, 2), (true, 0)]⟩], 19, 16⟩
]

theorem valid11 : valid (heads11 ++ extra11 ++ [plainX, plainY]) rows11 = true := by
  decide

theorem cover11 {w : List Bool} (x : false ∈ w) (y : true ∈ w) :
    ∃ p ∈ heads11 ++ extra11, Fits p w := by
  exact both valid11 x y

#print axioms cover11

def heads12 : List Pattern := [
  ⟨2, [(true, 0), (false, 0), (true, 2)]⟩,
  ⟨1, [(false, 0), (true, 3), (false, 0), (true, 2)]⟩,
  ⟨2, [(true, 1), (false, 0), (true, 2), (false, 1)]⟩,
  ⟨2, [(true, 1), (false, 0), (true, 2), (false, 1), (true, 2), (false, 1)]⟩,
  ⟨2, [(true, 1), (false, 0), (true, 2), (false, 3), (true, 1), (false, 0), (true, 2), (false, 1)]⟩,
  ⟨2, [(true, 0), (false, 1), (false, 0), (true, 2)]⟩,
  ⟨2, [(true, 1), (false, 3), (true, 0), (false, 1), (true, 0)]⟩,
  ⟨2, [(true, 1), (false, 3), (true, 0), (false, 1), (true, 2), (true, 0)]⟩
]

def extra12 : List Pattern := [
  ⟨0, [(false, 3), (false, 0)]⟩,
  ⟨1, [(false, 0), (true, 2)]⟩,
  ⟨2, [(true, 0), (false, 1)]⟩
]

def rows12 : Array Row := #[
  ⟨[⟨1, []⟩, ⟨2, []⟩, ⟨0, [(false, 3), (false, 0)]⟩, ⟨1, [(false, 0), (true, 2)]⟩, ⟨1, [(false, 0), (true, 3), (false, 0), (true, 2)]⟩, ⟨2, [(true, 0), (false, 1)]⟩, ⟨2, [(true, 0), (false, 1), (false, 0), (true, 2)]⟩, ⟨2, [(true, 0), (false, 0), (true, 2)]⟩, ⟨2, [(true, 1), (false, 0), (true, 2), (false, 1)]⟩, ⟨2, [(true, 1), (false, 3), (true, 0), (false, 1), (true, 0)]⟩, ⟨2, [(true, 1), (false, 0), (true, 2), (false, 1), (true, 2), (false, 1)]⟩, ⟨2, [(true, 1), (false, 0), (true, 2), (false, 3), (true, 1), (false, 0), (true, 2), (false, 1)]⟩, ⟨2, [(true, 1), (false, 3), (true, 0), (false, 1), (true, 2), (true, 0)]⟩], 1, 2⟩,
  ⟨[⟨1, []⟩, ⟨3, [(false, 0)]⟩, ⟨1, [(false, 0), (true, 2)]⟩, ⟨1, [(false, 0), (true, 3), (false, 0), (true, 2)]⟩, ⟨0, [(true, 2)]⟩, ⟨0, [(true, 3), (false, 0), (true, 2)]⟩], 3, 4⟩,
  ⟨[⟨2, []⟩, ⟨0, [(false, 1)]⟩, ⟨0, [(false, 1), (false, 0), (true, 2)]⟩, ⟨0, [(false, 0), (true, 2)]⟩, ⟨1, [(false, 0), (true, 2), (false, 1)]⟩, ⟨1, [(false, 3), (true, 0), (false, 1), (true, 0)]⟩, ⟨1, [(false, 0), (true, 2), (false, 1), (true, 2), (false, 1)]⟩, ⟨1, [(false, 0), (true, 2), (false, 3), (true, 1), (false, 0), (true, 2), (false, 1)]⟩, ⟨1, [(false, 3), (true, 0), (false, 1), (true, 2), (true, 0)]⟩, ⟨2, [(true, 0), (false, 1)]⟩, ⟨2, [(true, 0), (false, 1), (false, 0), (true, 2)]⟩, ⟨2, [(true, 0), (false, 0), (true, 2)]⟩, ⟨2, [(true, 1), (false, 0), (true, 2), (false, 1)]⟩, ⟨2, [(true, 1), (false, 3), (true, 0), (false, 1), (true, 0)]⟩, ⟨2, [(true, 1), (false, 0), (true, 2), (false, 1), (true, 2), (false, 1)]⟩, ⟨2, [(true, 1), (false, 0), (true, 2), (false, 3), (true, 1), (false, 0), (true, 2), (false, 1)]⟩, ⟨2, [(true, 1), (false, 3), (true, 0), (false, 1), (true, 2), (true, 0)]⟩], 5, 2⟩,
  ⟨[⟨0, []⟩, ⟨3, [(false, 0)]⟩, ⟨1, [(false, 0), (true, 2)]⟩, ⟨1, [(false, 0), (true, 3), (false, 0), (true, 2)]⟩, ⟨0, [(true, 2)]⟩, ⟨0, [(true, 3), (false, 0), (true, 2)]⟩], 3, 4⟩,
  ⟨[⟨2, []⟩, ⟨3, [(false, 0)]⟩, ⟨3, [(false, 0), (true, 2)]⟩], 6, 4⟩,
  ⟨[⟨1, []⟩, ⟨1, [(false, 0), (true, 2)]⟩, ⟨1, [(false, 0), (true, 2), (false, 1)]⟩, ⟨1, [(false, 0), (true, 2), (false, 1), (true, 2), (false, 1)]⟩, ⟨1, [(false, 0), (true, 2), (false, 3), (true, 1), (false, 0), (true, 2), (false, 1)]⟩, ⟨0, [(true, 2)]⟩, ⟨0, [(true, 2), (false, 1)]⟩, ⟨3, [(true, 0), (false, 1), (true, 0)]⟩, ⟨0, [(true, 2), (false, 1), (true, 2), (false, 1)]⟩, ⟨0, [(true, 2), (false, 3), (true, 1), (false, 0), (true, 2), (false, 1)]⟩, ⟨3, [(true, 0), (false, 1), (true, 2), (true, 0)]⟩], 5, 7⟩,
  ⟨[⟨0, []⟩, ⟨3, [(false, 0)]⟩, ⟨3, [(false, 0), (true, 2)]⟩, ⟨0, [(true, 2)]⟩], 6, 4⟩,
  ⟨[⟨2, []⟩, ⟨2, [(false, 1)]⟩, ⟨0, [(false, 1), (true, 0)]⟩, ⟨2, [(false, 1), (true, 2), (false, 1)]⟩, ⟨2, [(false, 3), (true, 1), (false, 0), (true, 2), (false, 1)]⟩, ⟨0, [(false, 1), (true, 2), (true, 0)]⟩, ⟨3, [(true, 0), (false, 1), (true, 0)]⟩, ⟨3, [(true, 0), (false, 1), (true, 2), (true, 0)]⟩], 8, 7⟩,
  ⟨[⟨1, []⟩, ⟨1, [(true, 0)]⟩, ⟨1, [(true, 2), (false, 1)]⟩, ⟨3, [(true, 0), (false, 1), (true, 0)]⟩, ⟨3, [(true, 1), (false, 0), (true, 2), (false, 1)]⟩, ⟨3, [(true, 0), (false, 1), (true, 2), (true, 0)]⟩, ⟨1, [(true, 2), (true, 0)]⟩], 8, 9⟩,
  ⟨[⟨0, []⟩, ⟨2, [(false, 1)]⟩, ⟨0, [(false, 1), (true, 0)]⟩, ⟨1, [(false, 0), (true, 2), (false, 1)]⟩, ⟨0, [(false, 1), (true, 2), (true, 0)]⟩, ⟨2, [(true, 0)]⟩, ⟨3, [(true, 0), (false, 1), (true, 0)]⟩, ⟨3, [(true, 1), (false, 0), (true, 2), (false, 1)]⟩, ⟨3, [(true, 0), (false, 1), (true, 2), (true, 0)]⟩], 10, 9⟩,
  ⟨[⟨1, []⟩, ⟨1, [(false, 0), (true, 2), (false, 1)]⟩, ⟨1, [(true, 0)]⟩, ⟨0, [(true, 2), (false, 1)]⟩, ⟨3, [(true, 0), (false, 1), (true, 0)]⟩, ⟨3, [(true, 1), (false, 0), (true, 2), (false, 1)]⟩, ⟨3, [(true, 0), (false, 1), (true, 2), (true, 0)]⟩, ⟨1, [(true, 2), (true, 0)]⟩], 10, 9⟩
]

theorem valid12 : valid (heads12 ++ extra12 ++ [plainX, plainY]) rows12 = true := by
  decide

theorem cover12 {w : List Bool} (x : false ∈ w) (y : true ∈ w) :
    ∃ p ∈ heads12 ++ extra12, Fits p w := by
  exact both valid12 x y

#print axioms cover12

end Audit592.SourceLanguage
