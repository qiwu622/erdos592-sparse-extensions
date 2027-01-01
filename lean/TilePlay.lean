import TileCover
import MixProfile
import CoordTrio
import CoordMirror

/-! 同一矩形内可分别取三份输入。共同轮廓可沿一个方向读完三条异长带，
得到只比三条带总长少至多 18 步的物理动作序列。 -/
namespace Audit592.Tile
open Particion592.Nucleo Particion592.Reflejo
open Coord Coord.Mix Coord.Mix.Inverse Coord.Mix.Phase Coord.Threshold Coord.Corner

variable {x y z : List Nat} {A : Mundo} {R : Cabecera} {c : Nat}

theorem finalProgram {X Y Z : Word} {n : Nat} (nz : Z ≠ []) (h : Done false X Y Z n) :
    ∃ m, n=m+2 ∧ Program false X Y Z m := by
  cases h with
  | last => contradiction
  | exec a => exact ⟨_,rfl,a⟩

/-- 三个见证只需各提供相应的一条带。 -/
theorem readThree {P : Perfil} (v : P.valido) (n : P.numero ≤ 18)
    (hx : WordOK x) (hy : WordOK y) (hz : WordOK z)
    (rx : tres P x) (ry : tres P y) (rz : tres P z) : JointPlay x y z 15 := by
  obtain ⟨_,⟨_,u⟩,a⟩ := rx.1
  obtain ⟨_,⟨_,l⟩,b⟩ := ry.2.1
  obtain ⟨_,⟨_,r⟩,e⟩ := rz.2.2
  have d := readers (by decide) (by decide) (by decide) v a b e
    (by rw [notes,u]; exact .inr (prepared hx))
    (by rw [notes,l]; exact .inr (prepared hy))
    (by rw [notes,r]; exact .inr (prepared hz))
  simp only [notes,u,l,r] at d
  change Done false (pad x) (pad y) (pad z) P.numero at d
  have prog := finalProgram (by simp [pad]) d
  obtain ⟨m,hm,t,rfl,_,g⟩ := prog
  obtain ⟨s,ok,_,a',b',c',len⟩ :=
    compile_sound (a:=0) (b:=1) (c:=2) (by constructor <;> decide) g
  exact ⟨s,⟨ok,a'.done,b'.done,c'.done⟩,by unfold width; omega⟩

theorem reversePlay (hx : WordOK x) (hy : WordOK y) (hz : WordOK z)
    (h : JointPlay x y z 15) : JointPlay x.reverse y.reverse z.reverse 15 := by
  obtain ⟨s,⟨a,b,c',d⟩,l⟩ := h
  exact ⟨s.reverse,⟨reverse_legal a,reverse_read hx b,reverse_read hy c',reverse_read hz d⟩,
    by simpa [width,pad] using l⟩

theorem uniform (t : Rectangle A R c) {U V W : Textos}
    (a : Admite A R U) (b : Admite A R V) (d : Admite A R W)
    (p : ¬disyuncion (valores A R U) c) (q : ¬disyuncion (valores A R V) c)
    (r : ¬disyuncion (valores A R W) c)
    (hx : WordOK (concatenar R U)) (hy : WordOK (concatenar R V))
    (hz : WordOK (concatenar R W)) :
    JointPlay (concatenar R U) (concatenar R V) (concatenar R W) 15 := by
  obtain ⟨flip,P,v,n,k⟩ := t
  cases flip
  · exact readThree v n hx hy hz (k U a p) (k V b q) (k W d r)
  have rev : ∀ {w : List Nat}, WordOK w → WordOK w.reverse :=
    fun h => by simpa [WordOK] using h
  have w := readThree v n (rev hx) (rev hy) (rev hz) (k U a p) (k V b q) (k W d r)
  simpa using reversePlay (rev hx) (rev hy) (rev hz) w

theorem diagonal (h : JointPlay x x x 15) (hw : WordOK x) : Solo x 15 := by
  obtain ⟨s,f,l⟩ := h
  exact ⟨s,f.valid_of hw.1 hw.2,by unfold width at l; unfold cost; omega⟩

end Audit592.Tile
#print axioms Audit592.Tile.uniform
