import BoxCharts
import TensorGrid

/-! 原短码机的 base 不处理第二层 peek。编译树的第一带以 run 或 rest
开头，故任何预读之后都可直接调用 base。该性质对左商封闭。 -/
namespace Audit592.Box.Build
open Coord Coord.Mix Coord.Mix.Inverse
open Coord.Mix.Code
open Make (encode)

def plain : Task → Prop
  | .peek .. => False
  | _ => True

def Tidy : Task → Prop
  | .empty | .side => True
  | .rest k => k < 8
  | .pop p t => p < 8 ∧ Tidy t
  | .peek p _ t => p < 8 ∧ plain t ∧ Tidy t
  | .run d t => d.p < 8 ∧ d.q < 8 ∧ Tidy t

theorem clean {s : List Rule} (h : ∀ r ∈ s, Bounded r) (f : Bool) :
    let a := compile s f
    plain a.x ∧ Tidy a.x ∧ Tidy a.y ∧ Tidy a.z := by
  induction s generalizing f with
  | nil => exact ⟨trivial,by exact (by decide : 2 < 8),trivial,trivial⟩
  | cons r rs ih =>
    obtain ⟨⟨_,p⟩,⟨_,q⟩⟩ := h r List.mem_cons_self
    obtain ⟨e,x,y,z⟩ := ih (fun i m => h i (List.mem_cons_of_mem _ m)) r.out
    have a : r.p < 8 := by omega
    have b : r.q < 8 := by omega
    simp only [compile]
    split
    · exact ⟨trivial,⟨a,b,y⟩,⟨a,z⟩,⟨b,e,x⟩⟩
    exact ⟨trivial,⟨a,b,y⟩,⟨a,e,x⟩,⟨b,z⟩⟩

variable {t u : Task} {x : Nat}

theorem Tidy.derive_mem (h : Tidy t) (e : u ∈ derive x t) : Tidy u := by
  induction t with
  | empty => contradiction
  | side =>
    rw [derive] at e
    split at e
    · obtain rfl := List.mem_singleton.mp e; trivial
    contradiction
  | rest n =>
    rw [derive] at e
    split at e
    · obtain rfl := List.mem_singleton.mp e
      rw [Tidy] at h ⊢
      omega
    contradiction
  | pop p t _ =>
    rw [derive] at e
    split at e
    · obtain rfl := List.mem_singleton.mp e; exact h.2
    contradiction
  | peek p f t ih =>
    rw [derive] at e
    split at e
    · exact ih h.2.2 e
    contradiction
  | run d t _ =>
    have k : Tidy (.run (d.next x) t) := ⟨h.2.1,h.1,h.2.2⟩
    rw [derive] at e
    split at e
    · split at e
      · rcases List.mem_cons.mp e with rfl|e
        · exact h.2.2
        rwa [List.mem_singleton.mp e]
      rwa [List.mem_singleton.mp e]
    contradiction

theorem packet (p m : Nat) (f : Bool) (a : p < 8) :
    let v := 4+8*p+512*f.toNat+16384*m
    Code.tag v = 4 ∧ par v = p ∧ flag (v/512) = f ∧ behind v = m := by
  cases f <;> simp [Code.tag,par,flag,behind] <;> omega

theorem Tidy.fits (h : Tidy t) : Fits (encode t) t := by
  induction t with
  | empty | side => rfl
  | rest n =>
    change n < 8 at h
    simp only [encode,Fits,Bool.and_eq_true,beq_iff_eq,Code.tag,par]
    constructor <;> omega
  | pop p t ih =>
    obtain ⟨a,b⟩ := h
    have k : behind (3+8*p+16384*encode t) = encode t := by unfold behind; omega
    simp only [encode,Fits,k,ih b,Bool.and_true,Bool.and_eq_true,beq_iff_eq,Code.tag,par]
    constructor <;> omega
  | peek p f t ih =>
    obtain ⟨a,_,b⟩ := h
    obtain ⟨e,l,r,k⟩ := packet p (encode t) f a
    simp only [encode,Fits,e,l,r,k,beq_self_eq_true,Bool.true_and,ih b]
  | run d t ih =>
    obtain ⟨a,b,c⟩ := h
    have e := push_ok (encode t) d a b
    simp [encode,Fits,e.1,e.2.1,e.2.2,ih c]

end Audit592.Box.Build
#print axioms Audit592.Box.Build.clean
#print axioms Audit592.Box.Build.Tidy.fits
