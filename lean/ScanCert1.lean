import CodeCertificate
import BinaryForcing

/-! scripts/emit_scan.py 由同编号的 JSON 生成。每个分块交给内核独立归约。 -/
namespace Audit592.Codes.Binary
namespace Cert1
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def r0 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],some [],some []⟩,[]⟩,a,b⟩
def r1 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],none,some []⟩,[]⟩,a,b⟩
def r2 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨none,some [],some []⟩,[⟨.AC,2,[6]⟩]⟩,a,b⟩
def r3 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨none,some [],some []⟩,[]⟩,a,b⟩
def r4 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],some [],some []⟩,[⟨.AC,2,[6]⟩]⟩,a,b⟩
def r5 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],some [],none⟩,[]⟩,a,b⟩
def r6 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],none,some []⟩,[⟨.AB,2,[6]⟩]⟩,a,b⟩
def r7 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],some [],none⟩,[⟨.AC,2,[6]⟩]⟩,a,b⟩
def r8 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨none,none,some []⟩,[]⟩,a,b⟩
def r9 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],none,none⟩,[]⟩,a,b⟩
def r10 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],some [],some []⟩,[⟨.AB,2,[6]⟩]⟩,a,b⟩
def r11 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],none,some []⟩,[⟨.BC,14,[9]⟩]⟩,a,b⟩
def r12 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],some [],some []⟩,[⟨.BC,14,[9]⟩]⟩,a,b⟩
def r13 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],some [],some []⟩,[⟨.AB,11,[6]⟩]⟩,a,b⟩
def r14 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],some [],none⟩,[⟨.AB,11,[6]⟩]⟩,a,b⟩
def r15 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨none,some [],some []⟩,[⟨.BC,14,[9]⟩]⟩,a,b⟩
def r16 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],some [],none⟩,[⟨.AC,14,[18]⟩]⟩,a,b⟩
def r17 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],some [],some []⟩,[⟨.AC,14,[18]⟩]⟩,a,b⟩
def r18 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨none,some [],some []⟩,[⟨.AC,14,[18]⟩]⟩,a,b⟩
def r19 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],some [],some [11]⟩,[⟨.AB,11,[6]⟩]⟩,a,b⟩

def l55 : List ScanRow := [
  r0 19 17 19 0 0,
  r0 19 18 18 0 0]
theorem h55 : ScanLayer t1 sufficient1 l55 :=
  ScanLayer.of_check ScanLayer.nil ScanLayer.nil (by decide +kernel)

def l54 : List ScanRow := [
  r0 19 17 18 1 0]
theorem h54 : ScanLayer t1 sufficient1 l54 :=
  ScanLayer.of_check h55 ScanLayer.nil (by decide +kernel)

def l53 : List ScanRow := [
  r0 19 17 17 1 2]
theorem h53 : ScanLayer t1 sufficient1 l53 :=
  ScanLayer.of_check h54 h55 (by decide +kernel)

def l52 : List ScanRow := [
  r0 19 17 16 1 0]
theorem h52 : ScanLayer t1 sufficient1 l52 :=
  ScanLayer.of_check h53 h54 (by decide +kernel)

def l51 : List ScanRow := [
  r5 19 15 17 0 0,
  r0 19 16 16 0 0,
  r1 19 17 15 1 0]
theorem h51 : ScanLayer t1 sufficient1 l51 :=
  ScanLayer.of_check h52 h53 (by decide +kernel)

def l50 : List ScanRow := [
  r0 19 15 16 1 0,
  r1 19 17 14 3 0]
theorem h50 : ScanLayer t1 sufficient1 l50 :=
  ScanLayer.of_check h51 h52 (by decide +kernel)

def l49 : List ScanRow := [
  r5 19 13 17 0 0,
  r0 19 14 16 0 0,
  r0 19 15 15 1 2,
  r0 19 16 14 0 0,
  r1 19 17 13 2 0]
theorem h49 : ScanLayer t1 sufficient1 l49 :=
  ScanLayer.of_check h50 h51 (by decide +kernel)

def l48 : List ScanRow := [
  r0 19 13 16 1 0,
  r0 19 15 14 3 0,
  r1 19 17 12 5 0]
theorem h48 : ScanLayer t1 sufficient1 l48 :=
  ScanLayer.of_check h49 h50 (by decide +kernel)

def l47 : List ScanRow := [
  r5 19 11 17 0 0,
  r0 19 12 16 0 0,
  r0 19 13 15 1 2,
  r0 19 14 14 0 0,
  r0 19 15 13 2 4,
  r0 19 16 12 0 0,
  r1 19 17 11 3 0]
theorem h47 : ScanLayer t1 sufficient1 l47 :=
  ScanLayer.of_check h48 h49 (by decide +kernel)

def l46 : List ScanRow := [
  r5 17 19 10 0 0,
  r18 18 18 10 0 0,
  r0 18 19 9 0 0,
  r0 19 11 16 1 0,
  r0 19 13 14 3 0,
  r0 19 15 12 5 0,
  r1 19 17 10 7 0]
theorem h46 : ScanLayer t1 sufficient1 l46 :=
  ScanLayer.of_check h47 h48 (by decide +kernel)

def l45 : List ScanRow := [
  r16 17 18 10 2 0,
  r0 17 19 9 1 0,
  r18 18 18 9 3 0,
  r5 19 9 17 0 0,
  r0 19 10 16 0 0,
  r0 19 11 15 4 2,
  r0 19 12 14 0 0,
  r0 19 13 13 5 4,
  r0 19 14 12 0 0,
  r0 19 15 11 6 6,
  r0 19 16 10 0 0,
  r1 19 17 9 7 0]
theorem h45 : ScanLayer t1 sufficient1 l45 :=
  ScanLayer.of_check h46 h47 (by decide +kernel)

def l44 : List ScanRow := [
  r5 17 17 10 0 0,
  r0 17 19 8 2 3,
  r0 18 16 10 11 7,
  r1 18 17 9 0 0,
  r18 18 17 9 3 2,
  r18 18 18 8 0 0,
  r0 19 9 16 4 0,
  r0 19 11 14 6 0,
  r0 19 13 12 8 0,
  r0 19 15 10 10 0,
  r1 19 17 8 12 0]
theorem h44 : ScanLayer t1 sufficient1 l44 :=
  ScanLayer.of_check h45 h46 (by decide +kernel)

def l43 : List ScanRow := [
  r5 17 16 10 3 0,
  r17 17 17 9 1 1,
  r1 17 17 9 1 0,
  r17 17 18 8 6 3,
  r0 17 19 7 2 0,
  r0 18 16 9 4 12,
  r5 19 7 17 0 0,
  r0 19 8 16 0 0,
  r0 19 9 15 7 5,
  r0 19 10 14 0 0,
  r0 19 11 13 8 7,
  r0 19 12 12 0 0,
  r0 19 13 11 9 9,
  r0 19 14 10 0 0,
  r0 19 15 9 10 11,
  r0 19 16 8 0 0]
theorem h43 : ScanLayer t1 sufficient1 l43 :=
  ScanLayer.of_check h44 h45 (by decide +kernel)

def l42 : List ScanRow := [
  r5 17 15 10 0 0,
  r17 17 17 8 2 5,
  r1 17 17 8 3 4,
  r3 17 19 6 5 0,
  r0 18 14 10 14 10,
  r0 18 15 9 6 3,
  r0 18 16 8 16 11,
  r0 19 7 16 7 0,
  r0 19 9 14 9 0,
  r0 19 11 12 11 0,
  r0 19 13 10 13 0,
  r0 19 15 8 15 0]
theorem h42 : ScanLayer t1 sufficient1 l42 :=
  ScanLayer.of_check h43 h44 (by decide +kernel)

def l41 : List ScanRow := [
  r5 17 14 10 5 0,
  r0 17 15 9 1 1,
  r0 17 16 8 7 6,
  r17 17 17 7 2 4,
  r1 17 17 7 3 0,
  r3 17 18 6 0 0,
  r3 17 19 5 4 0,
  r0 18 14 9 6 15,
  r0 19 3 19 0 0,
  r0 19 4 18 0 0,
  r5 19 5 17 0 0,
  r0 19 6 16 0 0,
  r0 19 7 15 8 8,
  r0 19 8 14 0 0,
  r0 19 9 13 9 10,
  r0 19 10 12 0 0,
  r0 19 11 11 10 12,
  r0 19 12 10 0 0,
  r0 19 13 9 11 14,
  r0 19 14 8 0 0]
theorem h41 : ScanLayer t1 sufficient1 l41 :=
  ScanLayer.of_check h42 h43 (by decide +kernel)

def l40 : List ScanRow := [
  r5 15 17 8 0 0,
  r19 15 19 6 0 0,
  r0 16 16 8 3 3,
  r1 16 17 7 0 0,
  r0 16 18 6 6 4,
  r0 16 19 5 0 0,
  r5 17 13 10 0 0,
  r0 17 15 8 2 6,
  r18 17 17 6 4 0,
  r8 17 17 6 5 0,
  r3 17 19 4 7 0,
  r0 18 12 10 18 11,
  r0 18 13 9 8 5,
  r0 18 14 8 20 12,
  r0 19 3 18 9 0,
  r0 19 5 16 11 0,
  r0 19 7 14 13 0,
  r0 19 9 12 15 0,
  r0 19 11 10 17 0,
  r0 19 13 8 19 0]
theorem h40 : ScanLayer t1 sufficient1 l40 :=
  ScanLayer.of_check h41 h42 (by decide +kernel)

def l39_0 : List ScanRow := [
  r5 15 16 8 3 0,
  r1 15 17 7 1 0,
  r19 15 18 6 5 0,
  r13 15 19 5 2 0,
  r0 16 16 7 4 5,
  r0 16 18 5 6 7,
  r5 17 12 10 12 0,
  r0 17 13 9 7 1,
  r0 17 14 8 14 8,
  r0 17 15 7 8 3,
  r3 17 16 6 0 0,
  r18 17 17 5 9 6,
  r8 17 17 5 10 0,
  r3 17 18 4 0 0,
  r3 17 19 3 11 0,
  r0 18 12 9 13 19,
  r0 19 1 19 0 0,
  r0 19 2 18 0 0,
  r0 19 3 17 15 10,
  r0 19 4 16 0 0,
  r0 19 5 15 16 12,
  r0 19 6 14 0 0,
  r0 19 7 13 17 14,
  r0 19 8 12 0 0]
theorem h39_0 : ScanLayer t1 sufficient1 l39_0 :=
  ScanLayer.of_check h40 h41 (by decide +kernel)

def l39_1 : List ScanRow := [
  r0 19 9 11 18 16,
  r0 19 10 10 0 0,
  r0 19 11 9 19 18,
  r0 19 12 8 0 0]
theorem h39_1 : ScanLayer t1 sufficient1 l39_1 :=
  ScanLayer.of_check h40 h41 (by decide +kernel)

def l39 := l39_0 ++ l39_1
theorem h39 : ScanLayer t1 sufficient1 l39 := (ScanLayer.append h39_0 h39_1)

def l38_0 : List ScanRow := [
  r5 11 17 10 0 0,
  r5 11 19 8 0 0,
  r3 12 16 10 0 0,
  r3 12 18 8 0 0,
  r0 12 19 7 0 0,
  r5 13 17 8 0 0,
  r14 13 19 6 0 0,
  r5 14 16 8 1 1,
  r1 14 17 7 0 0,
  r19 14 18 6 3 2,
  r0 14 19 5 0 0,
  r5 15 13 10 0 0,
  r5 15 15 8 0 0,
  r14 15 17 6 0 0,
  r1 15 17 6 2 4,
  r13 15 19 4 4 6,
  r5 16 12 10 7 7,
  r0 16 14 8 9 8,
  r0 16 15 7 5 3,
  r0 16 16 6 11 10,
  r0 16 17 5 6 5,
  r0 16 18 4 14 11,
  r0 16 19 3 0 0,
  r5 17 11 10 0 0]
theorem h38_0 : ScanLayer t1 sufficient1 l38_0 :=
  ScanLayer.of_check h39 h40 (by decide +kernel)

def l38_1 : List ScanRow := [
  r0 17 13 8 8 13,
  r3 17 15 6 10 0,
  r18 17 17 4 12 0,
  r0 18 10 10 26 19,
  r0 18 11 9 16 12,
  r0 18 12 8 28 20,
  r0 19 1 18 17 0,
  r0 19 3 16 19 0,
  r0 19 5 14 21 0,
  r0 19 7 12 23 0,
  r0 19 9 10 25 0,
  r0 19 11 8 27 0]
theorem h38_1 : ScanLayer t1 sufficient1 l38_1 :=
  ScanLayer.of_check h39 h40 (by decide +kernel)

def l38 := l38_0 ++ l38_1
theorem h38 : ScanLayer t1 sufficient1 l38 := (ScanLayer.append h38_0 h38_1)

def l37_0 : List ScanRow := [
  r1 8 10 19 0 0,
  r0 9 9 19 0 0,
  r15 9 10 18 0 0,
  r5 11 16 10 3 0,
  r1 11 17 9 1 0,
  r5 11 18 8 4 0,
  r0 11 19 7 2 0,
  r3 12 18 7 5 0,
  r5 13 16 8 8 0,
  r1 13 17 7 6 0,
  r14 13 18 6 10 0,
  r13 13 19 5 7 0,
  r0 14 16 7 9 2,
  r13 14 18 5 11 4,
  r5 15 12 10 17 0,
  r5 15 14 8 18 0,
  r0 15 15 7 13 1,
  r0 15 16 6 20 5,
  r13 15 17 5 14 3,
  r1 15 17 5 15 0,
  r0 15 18 4 22 6,
  r13 15 19 3 16 0,
  r0 16 14 7 19 10,
  r0 16 16 5 21 13]
theorem h37_0 : ScanLayer t1 sufficient1 l37_0 :=
  ScanLayer.of_check h38 h39 (by decide +kernel)

def l37_1 : List ScanRow := [
  r0 16 18 3 23 15,
  r5 17 10 10 28 0,
  r0 17 11 9 24 7,
  r0 17 12 8 30 16,
  r0 17 13 7 25 9,
  r3 17 14 6 0 0,
  r3 17 15 5 26 11,
  r18 17 17 3 27 14,
  r0 18 10 9 29 27,
  r0 19 1 17 31 18,
  r0 19 2 16 0 0,
  r0 19 3 15 32 20,
  r0 19 4 14 0 0,
  r0 19 5 13 33 22,
  r0 19 6 12 0 0,
  r0 19 7 11 34 24,
  r0 19 8 10 0 0,
  r0 19 9 9 35 26,
  r0 19 10 8 0 0]
theorem h37_1 : ScanLayer t1 sufficient1 l37_1 :=
  ScanLayer.of_check h38 h39 (by decide +kernel)

def l37 := l37_0 ++ l37_1
theorem h37 : ScanLayer t1 sufficient1 l37 := (ScanLayer.append h37_0 h37_1)

def l36_0 : List ScanRow := [
  r0 8 9 19 1 0,
  r11 8 10 18 3 0,
  r15 9 9 18 2 0,
  r5 10 16 10 4 1,
  r1 10 17 9 0 0,
  r5 11 15 10 0 0,
  r5 11 17 8 0 0,
  r0 11 19 6 7 5,
  r3 12 14 10 0 0,
  r5 12 16 8 9 6,
  r1 12 17 7 0 0,
  r3 12 17 7 8 4,
  r3 12 18 6 0 0,
  r0 12 19 5 0 0,
  r5 13 13 10 0 0,
  r5 13 15 8 0 0,
  r14 13 17 6 0 0,
  r1 13 17 6 10 9,
  r13 13 19 4 12 11,
  r5 14 12 10 15 12,
  r5 14 14 8 16 13,
  r0 14 15 7 13 8,
  r0 14 16 6 18 15,
  r13 14 17 5 14 10]
theorem h36_0 : ScanLayer t1 sufficient1 l36_0 :=
  ScanLayer.of_check h37 h38 (by decide +kernel)

def l36_1 : List ScanRow := [
  r1 14 17 5 0 0,
  r13 14 18 4 21 16,
  r0 14 19 3 0 0,
  r5 15 11 10 0 0,
  r5 15 13 8 0 0,
  r0 15 15 6 17 19,
  r13 15 17 4 19 21,
  r5 16 10 10 26 24,
  r0 16 12 8 28 25,
  r0 16 13 7 23 18,
  r0 16 14 6 30 26,
  r0 16 15 5 24 20,
  r0 16 17 3 25 22,
  r5 17 9 10 0 0,
  r0 17 11 8 27 29,
  r3 17 13 6 29 0,
  r0 18 8 10 41 35,
  r0 18 9 9 33 28,
  r0 18 10 8 43 36,
  r0 19 1 16 34 0,
  r0 19 3 14 36 0,
  r0 19 5 12 38 0,
  r0 19 7 10 40 0,
  r0 19 9 8 42 0]
theorem h36_1 : ScanLayer t1 sufficient1 l36_1 :=
  ScanLayer.of_check h37 h38 (by decide +kernel)

def l36 := l36_0 ++ l36_1
theorem h36 : ScanLayer t1 sufficient1 l36 := (ScanLayer.append h36_0 h36_1)

def l35_0 : List ScanRow := [
  r0 8 8 19 1 2,
  r1 8 10 17 0 0,
  r15 9 8 18 0 0,
  r15 9 9 17 3 3,
  r0 10 16 9 5 5,
  r5 11 14 10 9 0,
  r0 11 15 9 6 4,
  r5 11 16 8 10 0,
  r0 11 17 7 7 6,
  r0 11 18 6 13 8,
  r0 11 19 5 8 0,
  r0 12 16 7 11 10,
  r3 12 18 5 14 0,
  r5 13 12 10 20 0,
  r5 13 14 8 21 0,
  r0 13 15 7 16 9,
  r0 13 16 6 23 13,
  r13 13 17 5 17 11,
  r1 13 17 5 18 0,
  r13 13 18 4 26 14,
  r13 13 19 3 19 0,
  r0 14 14 7 22 17,
  r0 14 16 5 25 20,
  r13 14 18 3 27 22]
theorem h35_0 : ScanLayer t1 sufficient1 l35_0 :=
  ScanLayer.of_check h36 h37 (by decide +kernel)

def l35_1 : List ScanRow := [
  r5 15 10 10 32 0,
  r5 15 12 8 33 0,
  r0 15 13 7 29 16,
  r0 15 14 6 35 23,
  r0 15 15 5 30 18,
  r13 15 17 3 31 21,
  r0 16 12 7 34 29,
  r0 16 14 5 36 31,
  r17 16 16 3 37 32,
  r5 17 8 10 41 0,
  r0 17 9 9 38 26,
  r0 17 10 8 43 33,
  r0 17 11 7 39 28,
  r3 17 12 6 0 0,
  r3 17 13 5 40 30,
  r5 17 15 3 0 0,
  r0 18 8 9 42 42,
  r0 19 1 15 44 35,
  r0 19 2 14 0 0,
  r0 19 3 13 45 37,
  r0 19 4 12 0 0,
  r0 19 5 11 46 39,
  r0 19 6 10 0 0,
  r0 19 7 9 47 41]
theorem h35_1 : ScanLayer t1 sufficient1 l35_1 :=
  ScanLayer.of_check h36 h37 (by decide +kernel)

def l35_2 : List ScanRow := [
  r0 19 8 8 0 0]
theorem h35_2 : ScanLayer t1 sufficient1 l35_2 :=
  ScanLayer.of_check h36 h37 (by decide +kernel)

def l35 := l35_0 ++ l35_1 ++ l35_2
theorem h35 : ScanLayer t1 sufficient1 l35 := (ScanLayer.append (ScanLayer.append h35_0 h35_1) h35_2)

def l34_0 : List ScanRow := [
  r0 8 7 19 1 0,
  r12 8 8 18 3 3,
  r12 8 9 17 2 2,
  r5 10 14 10 6 6,
  r0 10 15 9 5 4,
  r5 10 16 8 8 7,
  r1 10 17 7 0 0,
  r5 11 13 10 0 0,
  r5 11 15 8 0 0,
  r0 11 17 6 9 12,
  r0 11 19 4 11 14,
  r5 12 12 10 14 15,
  r5 12 14 8 15 16,
  r0 12 15 7 12 10,
  r0 12 16 6 17 18,
  r1 12 17 5 0 0,
  r3 12 17 5 13 13,
  r13 12 18 4 20 19,
  r3 12 18 4 0 0,
  r0 12 19 3 0 0,
  r5 13 11 10 0 0,
  r5 13 13 8 0 0,
  r0 13 15 6 16 22,
  r13 13 17 4 18 24]
theorem h34_0 : ScanLayer t1 sufficient1 l34_0 :=
  ScanLayer.of_check h35 h36 (by decide +kernel)

def l34_1 : List ScanRow := [
  r5 14 10 10 25 28,
  r5 14 12 8 26 29,
  r0 14 13 7 22 21,
  r0 14 14 6 28 30,
  r0 14 15 5 23 23,
  r13 14 17 3 24 26,
  r5 15 11 8 0 0,
  r0 15 13 6 27 34,
  r0 16 10 8 36 39,
  r0 16 11 7 31 33,
  r0 16 12 6 38 40,
  r0 16 13 5 32 35,
  r16 16 15 3 33 0,
  r5 17 7 10 0 0,
  r0 17 9 8 35 42,
  r3 17 11 6 37 0,
  r3 17 13 4 39 0,
  r0 18 6 10 47 47,
  r0 18 7 9 41 41,
  r0 18 8 8 49 48,
  r0 19 1 14 42 0,
  r0 19 3 12 44 0,
  r0 19 5 10 46 0,
  r0 19 7 8 48 0]
theorem h34_1 : ScanLayer t1 sufficient1 l34_1 :=
  ScanLayer.of_check h35 h36 (by decide +kernel)

def l34 := l34_0 ++ l34_1
theorem h34 : ScanLayer t1 sufficient1 l34 := (ScanLayer.append h34_0 h34_1)

def l33_0 : List ScanRow := [
  r1 6 8 19 0 0,
  r0 7 7 19 0 0,
  r12 7 8 18 2 1,
  r3 8 6 19 1 0,
  r12 8 8 17 3 4,
  r0 10 14 9 5 7,
  r0 10 16 7 7 9,
  r5 11 12 10 12 0,
  r0 11 13 9 8 6,
  r5 11 14 8 13 0,
  r0 11 15 7 9 8,
  r0 11 16 6 15 12,
  r0 11 17 5 10 10,
  r0 11 18 4 19 13,
  r0 11 19 3 11 0,
  r0 12 14 7 14 16,
  r0 12 16 5 16 19,
  r13 12 18 3 20 21,
  r3 12 18 3 20 0,
  r5 13 10 10 25 0,
  r5 13 12 8 26 0,
  r0 13 13 7 22 15,
  r0 13 14 6 28 22,
  r0 13 15 5 23 17]
theorem h33_0 : ScanLayer t1 sufficient1 l33_0 :=
  ScanLayer.of_check h34 h35 (by decide +kernel)

def l33_1 : List ScanRow := [
  r13 13 17 3 24 20,
  r0 14 12 7 27 27,
  r0 14 14 5 29 29,
  r13 14 16 3 30 30,
  r5 15 10 8 33 0,
  r0 15 11 7 31 26,
  r0 15 12 6 35 31,
  r0 15 13 5 32 28,
  r5 15 15 3 0 0,
  r0 16 10 7 34 37,
  r0 16 12 5 36 39,
  r9 16 14 3 37 40,
  r5 17 6 10 42 0,
  r0 17 7 9 38 34,
  r0 17 8 8 44 41,
  r0 17 9 7 39 36,
  r3 17 10 6 0 0,
  r3 17 11 5 40 38,
  r3 17 12 4 0 0,
  r5 17 13 3 0 0,
  r0 18 6 9 43 48,
  r0 19 1 13 45 43,
  r0 19 2 12 0 0,
  r0 19 3 11 46 45]
theorem h33_1 : ScanLayer t1 sufficient1 l33_1 :=
  ScanLayer.of_check h34 h35 (by decide +kernel)

def l33_2 : List ScanRow := [
  r0 19 4 10 0 0,
  r0 19 5 9 47 47,
  r0 19 6 8 0 0,
  r0 19 7 7 48 49,
  r0 19 8 6 0 0]
theorem h33_2 : ScanLayer t1 sufficient1 l33_2 :=
  ScanLayer.of_check h34 h35 (by decide +kernel)

def l33 := l33_0 ++ l33_1 ++ l33_2
theorem h33 : ScanLayer t1 sufficient1 l33 := (ScanLayer.append (ScanLayer.append h33_0 h33_1) h33_2)

def l32_0 : List ScanRow := [
  r0 6 7 19 1 0,
  r11 6 8 18 3 0,
  r0 7 7 18 2 1,
  r3 8 5 19 4 0,
  r3 8 6 18 0 0,
  r12 8 7 17 5 2,
  r5 10 12 10 8 8,
  r0 10 13 9 6 4,
  r5 10 14 8 10 9,
  r0 10 15 7 7 6,
  r0 10 16 6 12 10,
  r1 10 17 5 0 0,
  r0 10 18 4 14 11,
  r0 10 19 3 0 0,
  r5 11 11 10 0 0,
  r5 11 13 8 0 0,
  r0 11 15 6 11 14,
  r0 11 17 4 13 17,
  r0 11 19 2 15 20,
  r5 12 10 10 20 21,
  r5 12 12 8 21 22,
  r0 12 13 7 16 13,
  r0 12 14 6 23 23,
  r0 12 15 5 17 15]
theorem h32_0 : ScanLayer t1 sufficient1 l32_0 :=
  ScanLayer.of_check h33 h34 (by decide +kernel)

def l32_1 : List ScanRow := [
  r3 12 16 4 0 0,
  r13 12 17 3 18 18,
  r3 12 17 3 19 19,
  r3 12 18 2 0 0,
  r5 13 11 8 0 0,
  r0 13 13 6 22 27,
  r5 14 10 8 29 31,
  r0 14 11 7 26 26,
  r0 14 12 6 31 32,
  r0 14 13 5 27 28,
  r14 14 15 3 28 0,
  r5 15 9 8 0 0,
  r0 15 11 6 30 34,
  r0 15 13 4 32 36,
  r0 16 8 8 39 39,
  r0 16 9 7 34 33,
  r0 16 10 6 41 40,
  r0 16 11 5 35 35,
  r0 16 12 4 43 41,
  r5 16 13 3 36 0,
  r5 17 5 10 0 0,
  r0 17 7 8 38 43,
  r3 17 9 6 40 0,
  r3 17 11 4 42 0]
theorem h32_1 : ScanLayer t1 sufficient1 l32_1 :=
  ScanLayer.of_check h33 h34 (by decide +kernel)

def l32_2 : List ScanRow := [
  r3 17 13 2 44 0,
  r0 18 4 10 49 47,
  r0 18 5 9 45 42,
  r0 18 6 8 51 48,
  r0 19 1 12 46 0,
  r0 19 3 10 48 0,
  r0 19 5 8 50 0,
  r0 19 7 6 52 0]
theorem h32_2 : ScanLayer t1 sufficient1 l32_2 :=
  ScanLayer.of_check h33 h34 (by decide +kernel)

def l32 := l32_0 ++ l32_1 ++ l32_2
theorem h32 : ScanLayer t1 sufficient1 l32 := (ScanLayer.append (ScanLayer.append h32_0 h32_1) h32_2)

def l31_0 : List ScanRow := [
  r0 6 6 19 1 2,
  r1 6 8 17 0 0,
  r0 7 5 19 0 0,
  r0 7 6 18 5 4,
  r12 7 7 17 3 3,
  r3 8 4 19 4 0,
  r15 8 6 17 6 0,
  r0 10 12 9 8 9,
  r0 10 14 7 10 11,
  r0 10 16 5 12 13,
  r0 10 18 3 14 15,
  r5 11 10 10 20 0,
  r0 11 11 9 15 8,
  r5 11 12 8 21 0,
  r0 11 13 7 16 10,
  r0 11 14 6 23 16,
  r0 11 15 5 17 12,
  r0 11 16 4 25 17,
  r0 11 17 3 18 14,
  r0 11 18 2 28 19,
  r0 11 19 1 19 0,
  r0 12 12 7 22 22,
  r0 12 14 5 24 24,
  r13 12 16 3 26 25]
theorem h31_0 : ScanLayer t1 sufficient1 l31_0 :=
  ScanLayer.of_check h32 h33 (by decide +kernel)

def l31_1 : List ScanRow := [
  r3 12 16 3 27 0,
  r5 13 10 8 31 0,
  r0 13 11 7 29 21,
  r0 13 12 6 33 26,
  r0 13 13 5 30 23,
  r5 13 15 3 0 0,
  r0 14 10 7 32 30,
  r0 14 12 5 34 32,
  r14 14 14 3 35 33,
  r5 15 8 8 39 0,
  r0 15 9 7 36 29,
  r0 15 10 6 41 34,
  r0 15 11 5 37 31,
  r0 15 12 4 43 35,
  r5 15 13 3 0 0,
  r0 16 8 7 40 40,
  r0 16 10 5 42 42,
  r5 16 12 3 44 44,
  r5 17 4 10 50 0,
  r0 17 5 9 45 37,
  r0 17 6 8 52 45,
  r0 17 7 7 46 39,
  r3 17 8 6 0 0,
  r3 17 9 5 47 41]
theorem h31_1 : ScanLayer t1 sufficient1 l31_1 :=
  ScanLayer.of_check h32 h33 (by decide +kernel)

def l31_2 : List ScanRow := [
  r3 17 10 4 0 0,
  r5 17 11 3 0 0,
  r3 17 12 2 0 0,
  r0 18 4 9 51 50,
  r0 19 1 11 53 47,
  r0 19 2 10 0 0,
  r0 19 3 9 54 49,
  r0 19 4 8 0 0,
  r0 19 5 7 55 51,
  r0 19 6 6 0 0,
  r0 19 7 5 56 53,
  r0 19 8 4 0 0]
theorem h31_2 : ScanLayer t1 sufficient1 l31_2 :=
  ScanLayer.of_check h32 h33 (by decide +kernel)

def l31 := l31_0 ++ l31_1 ++ l31_2
theorem h31 : ScanLayer t1 sufficient1 l31 := (ScanLayer.append (ScanLayer.append h31_0 h31_1) h31_2)

def l30_0 : List ScanRow := [
  r0 6 5 19 1 0,
  r0 6 6 18 4 3,
  r12 6 7 17 2 2,
  r0 7 5 18 3 4,
  r3 8 3 19 6 0,
  r3 8 4 18 0 0,
  r15 8 5 17 7 5,
  r5 10 10 10 12 15,
  r0 10 11 9 8 7,
  r5 10 12 8 14 16,
  r0 10 13 7 9 9,
  r0 10 14 6 16 17,
  r0 10 15 5 10 11,
  r0 10 16 4 18 18,
  r0 10 17 3 11 13,
  r0 10 18 2 20 19,
  r0 10 19 1 0 0,
  r5 11 11 8 0 0,
  r0 11 13 6 15 22,
  r0 11 15 4 17 24,
  r0 11 17 2 19 27,
  r5 12 10 8 26 29,
  r0 12 11 7 22 21,
  r0 12 12 6 28 30]
theorem h30_0 : ScanLayer t1 sufficient1 l30_0 :=
  ScanLayer.of_check h31 h32 (by decide +kernel)

def l30_1 : List ScanRow := [
  r0 12 13 5 23 23,
  r3 12 14 4 0 0,
  r14 12 15 3 24 0,
  r3 12 15 3 25 25,
  r3 12 16 2 0 0,
  r5 13 9 8 0 0,
  r0 13 11 6 27 32,
  r0 13 13 4 29 34,
  r5 14 8 8 34 36,
  r0 14 9 7 31 31,
  r0 14 10 6 36 37,
  r0 14 11 5 32 33,
  r0 14 12 4 38 38,
  r14 14 13 3 33 0,
  r5 15 7 8 0 0,
  r0 15 9 6 35 40,
  r0 15 11 4 37 42,
  r0 15 13 2 39 44,
  r0 16 6 8 45 46,
  r0 16 7 7 40 39,
  r0 16 8 6 47 47,
  r0 16 9 5 41 41,
  r0 16 10 4 49 48,
  r5 16 11 3 42 0]
theorem h30_1 : ScanLayer t1 sufficient1 l30_1 :=
  ScanLayer.of_check h31 h32 (by decide +kernel)

def l30_2 : List ScanRow := [
  r0 16 12 2 51 49,
  r5 17 3 10 0 0,
  r0 17 5 8 44 51,
  r3 17 7 6 46 0,
  r3 17 9 4 48 0,
  r3 17 11 2 50 0,
  r0 18 2 10 54 54,
  r0 18 3 9 52 50,
  r0 18 4 8 56 55,
  r1 18 8 4 60 0,
  r0 19 1 10 53 0,
  r0 19 3 8 55 0,
  r0 19 5 6 57 0,
  r0 19 7 4 59 0]
theorem h30_2 : ScanLayer t1 sufficient1 l30_2 :=
  ScanLayer.of_check h31 h32 (by decide +kernel)

def l30 := l30_0 ++ l30_1 ++ l30_2
theorem h30 : ScanLayer t1 sufficient1 l30 := (ScanLayer.append (ScanLayer.append h30_0 h30_1) h30_2)

def l29_0 : List ScanRow := [
  r1 2 8 19 0 0,
  r0 3 7 19 0 0,
  r3 3 8 18 0 0,
  r6 4 6 19 0 0,
  r0 5 5 19 0 0,
  r0 5 6 18 2 1,
  r0 6 4 19 1 3,
  r12 6 6 17 3 5,
  r0 7 3 19 0 0,
  r0 7 4 18 6 6,
  r0 7 5 17 4 4,
  r15 8 4 17 7 0,
  r5 9 10 10 8 0,
  r0 10 10 9 9 13,
  r0 10 12 7 11 15,
  r0 10 14 5 13 17,
  r0 10 16 3 15 19,
  r0 10 18 1 17 21,
  r5 11 10 8 22 0,
  r0 11 11 7 18 14,
  r0 11 12 6 24 22,
  r0 11 13 5 19 16,
  r0 11 14 4 26 23,
  r0 11 15 3 20 18]
theorem h29_0 : ScanLayer t1 sufficient1 l29_0 :=
  ScanLayer.of_check h30 h31 (by decide +kernel)

def l29_1 : List ScanRow := [
  r0 11 16 2 29 25,
  r0 11 17 1 21 20,
  r0 12 10 7 23 27,
  r0 12 12 5 25 29,
  r14 12 14 3 27 30,
  r3 12 14 3 28 0,
  r5 13 8 8 33 0,
  r0 13 9 7 30 26,
  r0 13 10 6 35 31,
  r0 13 11 5 31 28,
  r0 13 12 4 37 32,
  r5 13 13 3 0 0,
  r0 14 8 7 34 35,
  r0 14 10 5 36 37,
  r14 14 12 3 38 39,
  r5 15 6 8 43 0,
  r0 15 7 7 39 34,
  r0 15 8 6 45 40,
  r0 15 9 5 40 36,
  r0 15 10 4 47 41,
  r0 15 11 3 41 38,
  r0 15 12 2 49 42,
  r0 16 6 7 44 46,
  r0 16 8 5 46 48]
theorem h29_1 : ScanLayer t1 sufficient1 l29_1 :=
  ScanLayer.of_check h30 h31 (by decide +kernel)

def l29_2 : List ScanRow := [
  r5 16 10 3 48 50,
  r5 17 2 10 55 0,
  r0 17 3 9 50 43,
  r0 17 4 8 57 52,
  r0 17 5 7 51 45,
  r3 17 6 6 0 0,
  r3 17 7 5 52 47,
  r3 17 8 4 0 0,
  r5 17 9 3 0 0,
  r3 17 10 2 0 0,
  r0 18 2 9 56 55,
  r1 18 8 3 0 0,
  r0 19 1 9 59 54,
  r0 19 2 8 0 0,
  r0 19 3 7 60 56,
  r0 19 4 6 0 0,
  r0 19 5 5 61 58,
  r0 19 6 4 0 0,
  r0 19 7 3 62 60,
  r0 19 8 2 0 0]
theorem h29_2 : ScanLayer t1 sufficient1 l29_2 :=
  ScanLayer.of_check h30 h31 (by decide +kernel)

def l29 := l29_0 ++ l29_1 ++ l29_2
theorem h29 : ScanLayer t1 sufficient1 l29 := (ScanLayer.append (ScanLayer.append h29_0 h29_1) h29_2)

def l28_0 : List ScanRow := [
  r0 2 7 19 1 0,
  r1 2 8 18 3 0,
  r3 3 7 18 2 0,
  r10 4 5 19 4 0,
  r6 4 6 18 6 0,
  r0 5 5 18 5 1,
  r0 6 3 19 7 0,
  r0 6 4 18 10 4,
  r12 6 5 17 8 2,
  r0 7 3 18 9 5,
  r15 8 3 17 12 6,
  r9 8 10 10 13 0,
  r5 9 9 10 0 0,
  r3 10 8 10 0 0,
  r0 10 9 9 14 8,
  r5 10 10 8 19 18,
  r0 10 11 7 15 10,
  r0 10 12 6 21 19,
  r0 10 13 5 16 12,
  r0 10 14 4 23 20,
  r0 10 15 3 17 14,
  r0 10 16 2 25 21,
  r0 10 17 1 18 16,
  r0 11 11 6 20 23]
theorem h28_0 : ScanLayer t1 sufficient1 l28_0 :=
  ScanLayer.of_check h29 h30 (by decide +kernel)

def l28_1 : List ScanRow := [
  r0 11 13 4 22 25,
  r0 11 15 2 24 28,
  r5 12 8 8 31 30,
  r0 12 9 7 27 22,
  r0 12 10 6 33 31,
  r0 12 11 5 28 24,
  r0 12 12 4 35 32,
  r14 12 13 3 29 0,
  r3 12 13 3 30 26,
  r3 12 14 2 0 0,
  r0 13 9 6 32 34,
  r0 13 11 4 34 36,
  r13 13 13 2 36 38,
  r5 14 6 8 40 39,
  r0 14 7 7 37 33,
  r0 14 8 6 42 40,
  r0 14 9 5 38 35,
  r0 14 10 4 44 41,
  r14 14 11 3 39 0,
  r0 14 12 2 46 42,
  r5 15 5 8 0 0,
  r0 15 7 6 41 44,
  r0 15 9 4 43 46,
  r0 15 11 2 45 48]
theorem h28_1 : ScanLayer t1 sufficient1 l28_1 :=
  ScanLayer.of_check h29 h30 (by decide +kernel)

def l28_2 : List ScanRow := [
  r0 16 4 8 52 51,
  r0 16 5 7 47 43,
  r0 16 6 6 54 52,
  r0 16 7 5 48 45,
  r0 16 8 4 56 53,
  r5 16 9 3 49 0,
  r0 16 10 2 58 54,
  r5 17 1 10 0 0,
  r0 17 3 8 51 56,
  r3 17 5 6 53 0,
  r3 17 7 4 55 0,
  r3 17 9 2 57 0,
  r0 18 1 9 59 55,
  r0 18 2 8 62 60,
  r1 18 3 7 0 0,
  r0 18 6 4 66 62,
  r0 18 7 3 60 58,
  r1 18 8 2 68 0,
  r0 19 1 8 61 0,
  r0 19 3 6 63 0,
  r0 19 5 4 65 0,
  r0 19 7 2 67 0]
theorem h28_2 : ScanLayer t1 sufficient1 l28_2 :=
  ScanLayer.of_check h29 h30 (by decide +kernel)

def l28 := l28_0 ++ l28_1 ++ l28_2
theorem h28 : ScanLayer t1 sufficient1 l28 := (ScanLayer.append (ScanLayer.append h28_0 h28_1) h28_2)

def l27_0 : List ScanRow := [
  r0 2 6 19 1 2,
  r1 2 8 17 0 0,
  r0 3 5 19 0 0,
  r3 3 6 18 0 0,
  r3 3 7 17 3 3,
  r10 4 4 19 4 5,
  r6 4 6 17 0 0,
  r0 5 3 19 0 0,
  r0 5 4 18 8 7,
  r0 5 5 17 6 6,
  r12 6 4 17 9 11,
  r0 7 3 17 10 10,
  r1 8 10 9 0 0,
  r5 9 8 10 14 0,
  r0 9 9 9 13 13,
  r5 9 10 8 16 0,
  r3 10 8 9 15 0,
  r0 10 10 7 17 20,
  r0 10 12 5 19 22,
  r0 10 14 3 21 24,
  r0 10 16 1 23 26,
  r0 11 10 6 29 27,
  r0 11 11 5 24 21,
  r0 11 12 4 31 28]
theorem h27_0 : ScanLayer t1 sufficient1 l27_0 :=
  ScanLayer.of_check h28 h29 (by decide +kernel)

def l27_1 : List ScanRow := [
  r0 11 13 3 25 23,
  r0 11 14 2 34 30,
  r0 11 15 1 26 25,
  r0 12 8 7 28 32,
  r0 12 10 5 30 34,
  r14 12 12 3 32 36,
  r0 13 8 6 40 37,
  r0 13 9 5 35 33,
  r0 13 10 4 42 38,
  r0 13 11 3 36 35,
  r13 13 12 2 44 39,
  r0 14 6 7 39 41,
  r0 14 8 5 41 43,
  r14 14 10 3 43 45,
  r1 14 10 3 0 0,
  r5 15 4 8 49 0,
  r0 15 5 7 45 40,
  r0 15 6 6 51 47,
  r0 15 7 5 46 42,
  r0 15 8 4 53 48,
  r0 15 9 3 47 44,
  r0 15 10 2 55 49,
  r0 16 4 7 50 53,
  r0 16 6 5 52 55]
theorem h27_1 : ScanLayer t1 sufficient1 l27_1 :=
  ScanLayer.of_check h28 h29 (by decide +kernel)

def l27_2 : List ScanRow := [
  r5 16 8 3 54 57,
  r1 16 8 3 0 0,
  r0 17 1 9 56 50,
  r0 17 2 8 62 59,
  r0 17 3 7 57 52,
  r3 17 4 6 0 0,
  r3 17 5 5 58 54,
  r3 17 6 4 0 0,
  r5 17 7 3 0 0,
  r3 17 7 3 59 56,
  r1 17 8 2 66 60,
  r3 17 8 2 0 0,
  r0 18 2 7 63 63,
  r0 18 6 3 65 67,
  r1 18 8 1 0 0,
  r0 19 1 7 67 62,
  r0 19 2 6 0 0,
  r0 19 3 5 68 64,
  r0 19 4 4 0 0,
  r0 19 5 3 69 66,
  r0 19 6 2 0 0,
  r0 19 7 1 70 68]
theorem h27_2 : ScanLayer t1 sufficient1 l27_2 :=
  ScanLayer.of_check h28 h29 (by decide +kernel)

def l27 := l27_0 ++ l27_1 ++ l27_2
theorem h27 : ScanLayer t1 sufficient1 l27 := (ScanLayer.append (ScanLayer.append h27_0 h27_1) h27_2)

def l26_0 : List ScanRow := [
  r0 2 5 19 1 0,
  r0 2 6 18 4 3,
  r0 2 7 17 2 2,
  r3 3 5 18 3 0,
  r10 4 3 19 6 0,
  r0 4 4 18 9 6,
  r10 4 5 17 7 5,
  r0 5 3 18 8 7,
  r12 6 3 17 11 8,
  r12 7 3 16 12 11,
  r1 8 3 15 0 0,
  r5 8 8 10 14 13,
  r0 8 9 9 13 12,
  r9 8 10 8 16 0,
  r0 9 9 8 15 15,
  r3 10 8 8 0 0,
  r0 10 9 7 18 16,
  r0 10 10 6 22 24,
  r0 10 11 5 19 18,
  r0 10 12 4 24 25,
  r0 10 13 3 20 20,
  r0 10 14 2 26 26,
  r0 10 15 1 21 22,
  r0 11 11 4 23 30]
theorem h26_0 : ScanLayer t1 sufficient1 l26_0 :=
  ScanLayer.of_check h27 h28 (by decide +kernel)

def l26_1 : List ScanRow := [
  r0 11 13 2 25 33,
  r3 12 6 8 0 0,
  r0 12 7 7 28 27,
  r0 12 8 6 31 35,
  r0 12 9 5 29 29,
  r0 12 10 4 33 36,
  r14 12 11 3 30 0,
  r13 12 12 2 35 37,
  r0 13 9 4 32 41,
  r13 13 11 2 34 43,
  r5 14 4 8 40 45,
  r0 14 5 7 36 38,
  r0 14 6 6 42 46,
  r0 14 7 5 37 40,
  r0 14 8 4 44 47,
  r0 14 9 3 39 42,
  r0 14 10 2 46 48,
  r5 15 3 8 0 0,
  r0 15 5 6 41 50,
  r0 15 7 4 43 52,
  r0 15 9 2 45 54,
  r0 16 2 8 52 57,
  r0 16 3 7 47 49,
  r0 16 4 6 54 58]
theorem h26_1 : ScanLayer t1 sufficient1 l26_1 :=
  ScanLayer.of_check h27 h28 (by decide +kernel)

def l26_2 : List ScanRow := [
  r0 16 5 5 48 51,
  r0 16 6 4 56 59,
  r0 16 7 3 50 53,
  r0 16 8 2 60 60,
  r0 17 1 8 51 61,
  r1 17 3 6 53 63,
  r3 17 3 6 53 0,
  r3 17 5 4 55 0,
  r0 17 7 2 57 65,
  r0 18 1 7 61 62,
  r0 18 2 6 65 68,
  r1 18 3 5 0 0,
  r0 18 4 4 67 69,
  r0 18 5 3 62 64,
  r0 18 6 2 69 70,
  r0 18 7 1 63 66,
  r0 19 1 6 64 0,
  r0 19 3 4 66 0,
  r0 19 5 2 68 0]
theorem h26_2 : ScanLayer t1 sufficient1 l26_2 :=
  ScanLayer.of_check h27 h28 (by decide +kernel)

def l26 := l26_0 ++ l26_1 ++ l26_2
theorem h26 : ScanLayer t1 sufficient1 l26 := (ScanLayer.append (ScanLayer.append h26_0 h26_1) h26_2)

def l25_0 : List ScanRow := [
  r0 2 4 19 1 3,
  r0 2 6 17 3 5,
  r0 3 3 19 0 0,
  r10 3 4 18 6 6,
  r3 3 4 18 0 0,
  r3 3 5 17 4 4,
  r10 4 4 17 7 10,
  r0 5 3 17 8 9,
  r11 7 3 15 10 0,
  r5 7 8 10 12 0,
  r0 8 8 9 13 15,
  r1 8 10 7 0 0,
  r0 9 8 8 16 17,
  r0 9 9 7 15 16,
  r0 9 10 6 18 18,
  r3 10 8 7 17 0,
  r0 10 10 5 19 23,
  r0 10 12 3 21 25,
  r0 10 14 1 23 27,
  r0 11 10 4 30 29,
  r0 11 11 3 24 24,
  r3 11 12 2 32 30,
  r0 11 13 1 25 26,
  r3 12 6 7 27 0]
theorem h25_0 : ScanLayer t1 sufficient1 l25_0 :=
  ScanLayer.of_check h26 h27 (by decide +kernel)

def l25_1 : List ScanRow := [
  r0 12 8 5 29 32,
  r14 12 10 3 31 34,
  r1 12 10 3 0 0,
  r5 13 4 8 35 0,
  r0 13 8 4 39 37,
  r0 13 9 3 33 33,
  r13 13 10 2 41 38,
  r1 13 10 2 41 39,
  r0 14 4 7 36 41,
  r0 14 6 5 38 43,
  r0 14 8 3 40 45,
  r5 15 2 8 46 0,
  r0 15 3 7 42 40,
  r0 15 4 6 48 47,
  r0 15 5 5 43 42,
  r0 15 6 4 50 48,
  r0 15 7 3 44 44,
  r0 15 8 2 52 49,
  r0 16 2 7 47 53,
  r0 16 4 5 49 55,
  r0 16 6 3 51 58,
  r1 16 8 1 0 0,
  r0 17 1 7 53 52,
  r0 17 2 6 59 61]
theorem h25_1 : ScanLayer t1 sufficient1 l25_1 :=
  ScanLayer.of_check h26 h27 (by decide +kernel)

def l25_2 : List ScanRow := [
  r1 17 3 5 54 0,
  r3 17 3 5 55 54,
  r3 17 4 4 0 0,
  r5 17 5 3 0 0,
  r3 17 5 3 56 56,
  r0 17 6 2 63 62,
  r0 17 7 1 57 59,
  r0 18 2 5 60 66,
  r0 18 4 3 62 68,
  r0 18 6 1 64 70,
  r0 19 1 5 65 65,
  r0 19 2 4 0 0,
  r0 19 3 3 66 67,
  r0 19 4 2 0 0,
  r0 19 5 1 67 69]
theorem h25_2 : ScanLayer t1 sufficient1 l25_2 :=
  ScanLayer.of_check h26 h27 (by decide +kernel)

def l25 := l25_0 ++ l25_1 ++ l25_2
theorem h25 : ScanLayer t1 sufficient1 l25 := (ScanLayer.append (ScanLayer.append h25_0 h25_1) h25_2)

def l24_0 : List ScanRow := [
  r0 2 3 19 1 0,
  r0 2 4 18 5 4,
  r0 2 5 17 2 2,
  r10 3 3 18 3 5,
  r3 3 3 18 3 0,
  r10 4 3 17 7 6,
  r12 5 3 16 8 9,
  r1 6 3 15 0 0,
  r9 6 8 10 10 0,
  r9 7 3 14 9 11,
  r5 7 7 10 0 0,
  r1 8 3 13 0 0,
  r3 8 6 10 0 0,
  r0 8 7 9 11 12,
  r0 8 8 8 13 15,
  r0 8 9 7 12 14,
  r1 8 10 6 15 0,
  r0 9 9 6 14 17,
  r3 10 6 8 0 0,
  r3 10 7 7 16 16,
  r3 10 8 6 0 0,
  r0 10 9 5 17 18,
  r0 10 10 4 20 24,
  r0 10 11 3 18 20]
theorem h24_0 : ScanLayer t1 sufficient1 l24_0 :=
  ScanLayer.of_check h25 h26 (by decide +kernel)

def l24_1 : List ScanRow := [
  r0 10 12 2 22 25,
  r0 10 13 1 19 22,
  r3 11 11 2 21 31,
  r3 12 4 8 0 0,
  r3 12 5 7 24 26,
  r3 12 6 6 0 0,
  r0 12 7 5 25 28,
  r0 12 8 4 29 33,
  r0 12 9 3 27 30,
  r13 12 10 2 31 34,
  r1 12 10 2 32 0,
  r5 13 3 8 0 0,
  r0 13 9 2 30 40,
  r5 14 2 8 36 42,
  r0 14 3 7 33 35,
  r0 14 4 6 38 43,
  r0 14 5 5 34 37,
  r0 14 6 4 40 44,
  r0 14 7 3 35 39,
  r0 14 8 2 42 45,
  r5 15 1 8 0 0,
  r0 15 3 6 37 47,
  r0 15 5 4 39 49,
  r0 15 7 2 41 51]
theorem h24_1 : ScanLayer t1 sufficient1 l24_1 :=
  ScanLayer.of_check h25 h26 (by decide +kernel)

def l24_2 : List ScanRow := [
  r0 16 1 7 43 46,
  r0 16 2 6 48 54,
  r0 16 3 5 44 48,
  r0 16 4 4 51 56,
  r0 16 5 3 45 50,
  r0 16 6 2 54 57,
  r0 16 7 1 46 52,
  r0 17 1 6 47 58,
  r1 17 3 4 49 60,
  r3 17 3 4 50 0,
  r0 17 5 2 52 62,
  r0 18 1 5 56 59,
  r0 18 2 4 60 66,
  r0 18 3 3 57 61,
  r0 18 4 2 62 67,
  r0 18 5 1 58 63,
  r0 19 1 4 59 0,
  r0 19 3 2 61 0]
theorem h24_2 : ScanLayer t1 sufficient1 l24_2 :=
  ScanLayer.of_check h25 h26 (by decide +kernel)

def l24 := l24_0 ++ l24_1 ++ l24_2
theorem h24 : ScanLayer t1 sufficient1 l24 := (ScanLayer.append (ScanLayer.append h24_0 h24_1) h24_2)

def l23_0 : List ScanRow := [
  r0 2 2 19 1 3,
  r0 2 4 17 3 6,
  r3 3 2 18 0 0,
  r10 3 3 17 4 4,
  r3 3 3 17 5 5,
  r11 5 3 15 7 0,
  r9 5 8 10 9 0,
  r1 6 8 9 0 0,
  r1 7 3 13 10 0,
  r5 7 6 10 13 0,
  r0 7 7 9 11 10,
  r0 7 8 8 15 11,
  r3 8 2 13 12 0,
  r3 8 6 9 14 0,
  r0 8 8 7 16 14,
  r1 8 10 5 0 0,
  r0 9 8 6 21 16,
  r0 9 9 5 18 15,
  r0 9 10 4 23 17,
  r3 10 6 7 20 0,
  r3 10 8 5 22 0,
  r0 10 10 3 24 21,
  r0 10 12 1 26 23,
  r5 11 4 8 28 0]
theorem h23_0 : ScanLayer t1 sufficient1 l23_0 :=
  ScanLayer.of_check h24 h25 (by decide +kernel)

def l23_1 : List ScanRow := [
  r5 11 9 3 0 0,
  r1 11 10 2 35 27,
  r3 11 10 2 34 26,
  r3 11 11 1 27 22,
  r3 12 4 7 29 0,
  r3 12 6 5 31 0,
  r0 12 8 3 33 30,
  r1 12 10 1 0 0,
  r5 13 2 8 38 0,
  r0 13 3 7 36 28,
  r0 13 4 6 40 33,
  r5 13 7 3 0 0,
  r0 13 8 2 44 35,
  r0 13 9 1 37 32,
  r0 14 2 7 39 37,
  r0 14 4 5 41 39,
  r0 14 6 3 43 41,
  r1 14 8 1 0 0,
  r0 15 1 7 45 36,
  r0 15 2 6 50 43,
  r0 15 3 5 46 38,
  r0 15 4 4 52 44,
  r0 15 5 3 47 40,
  r0 15 6 2 54 45]
theorem h23_1 : ScanLayer t1 sufficient1 l23_1 :=
  ScanLayer.of_check h24 h25 (by decide +kernel)

def l23_2 : List ScanRow := [
  r0 15 7 1 48 42,
  r0 16 2 5 51 49,
  r0 16 4 3 53 53,
  r0 16 6 1 55 55,
  r0 17 1 5 56 48,
  r0 17 2 4 61 56,
  r3 17 3 3 58 51,
  r0 17 4 2 63 57,
  r0 17 5 1 59 54,
  r0 18 2 3 62 61,
  r0 18 4 1 64 63,
  r0 19 1 3 65 60,
  r0 19 2 2 0 0,
  r0 19 3 1 66 62]
theorem h23_2 : ScanLayer t1 sufficient1 l23_2 :=
  ScanLayer.of_check h24 h25 (by decide +kernel)

def l23 := l23_0 ++ l23_1 ++ l23_2
theorem h23 : ScanLayer t1 sufficient1 l23 := (ScanLayer.append (ScanLayer.append h23_0 h23_1) h23_2)

def l22_0 : List ScanRow := [
  r0 2 1 19 1 0,
  r0 2 2 18 3 5,
  r0 2 3 17 2 2,
  r10 3 3 16 4 6,
  r3 3 3 16 5 0,
  r1 4 3 15 0 0,
  r9 4 8 10 7 0,
  r9 5 3 14 6 8,
  r5 5 7 10 0 0,
  r1 6 3 13 0 0,
  r5 6 6 10 10 11,
  r0 6 7 9 8 9,
  r1 6 8 8 12 0,
  r1 7 3 12 9 12,
  r0 7 7 8 11 14,
  r3 8 2 12 0 0,
  r1 8 3 11 0 0,
  r3 8 6 8 0 0,
  r0 8 7 7 15 15,
  r0 8 8 6 17 18,
  r0 8 9 5 16 17,
  r1 8 10 4 19 0,
  r0 9 9 4 18 22,
  r3 10 4 8 0 0]
theorem h22_0 : ScanLayer t1 sufficient1 l22_0 :=
  ScanLayer.of_check h23 h24 (by decide +kernel)

def l22_1 : List ScanRow := [
  r3 10 5 7 20 19,
  r3 10 6 6 0 0,
  r3 10 7 5 21 21,
  r3 10 8 4 0 0,
  r0 10 9 3 22 23,
  r0 10 10 2 27 27,
  r0 10 11 1 23 25,
  r5 11 3 8 0 0,
  r0 11 9 2 25 33,
  r5 12 2 8 33 36,
  r3 12 3 7 29 28,
  r3 12 4 6 0 0,
  r3 12 5 5 30 30,
  r3 12 6 4 0 0,
  r0 12 7 3 31 32,
  r0 12 8 2 37 37,
  r0 12 9 1 32 35,
  r5 13 1 8 0 0,
  r0 13 3 6 34 39,
  r0 13 7 2 36 43,
  r0 14 1 7 39 38,
  r0 14 2 6 44 46,
  r0 14 3 5 40 40,
  r0 14 4 4 46 47]
theorem h22_1 : ScanLayer t1 sufficient1 l22_1 :=
  ScanLayer.of_check h23 h24 (by decide +kernel)

def l22_2 : List ScanRow := [
  r0 14 5 3 41 42,
  r0 14 6 2 48 48,
  r0 14 7 1 42 44,
  r0 15 1 6 43 49,
  r0 15 3 4 45 51,
  r0 15 5 2 47 53,
  r0 16 1 5 50 50,
  r0 16 2 4 54 57,
  r0 16 3 3 51 52,
  r0 16 4 2 56 59,
  r0 16 5 1 52 54,
  r0 17 1 4 53 60,
  r3 17 3 2 55 0,
  r0 18 1 3 58 61,
  r0 18 2 2 61 66,
  r0 18 3 1 59 63,
  r0 19 1 2 60 0]
theorem h22_2 : ScanLayer t1 sufficient1 l22_2 :=
  ScanLayer.of_check h23 h24 (by decide +kernel)

def l22 := l22_0 ++ l22_1 ++ l22_2
theorem h22 : ScanLayer t1 sufficient1 l22 := (ScanLayer.append (ScanLayer.append h22_0 h22_1) h22_2)

def l21_0 : List ScanRow := [
  r0 1 1 19 0 0,
  r0 1 2 18 2 1,
  r0 2 2 17 3 5,
  r3 3 2 16 0 0,
  r6 3 3 15 4 0,
  r8 3 3 15 5 0,
  r9 3 8 10 7 0,
  r1 4 8 9 0 0,
  r1 5 3 13 8 0,
  r5 5 6 10 11 0,
  r0 5 7 9 9 7,
  r1 5 8 8 13 8,
  r0 6 2 13 10 9,
  r0 6 6 9 12 11,
  r1 6 8 7 0 0,
  r0 7 2 12 16 13,
  r1 7 3 11 14 0,
  r0 7 6 8 18 14,
  r0 7 7 7 15 12,
  r0 7 8 6 20 15,
  r3 8 2 11 17 0,
  r3 8 6 7 19 0,
  r0 8 8 5 21 18,
  r1 8 10 3 0 0]
theorem h21_0 : ScanLayer t1 sufficient1 l21_0 :=
  ScanLayer.of_check h22 h23 (by decide +kernel)

def l21_1 : List ScanRow := [
  r5 9 4 8 24 0,
  r0 9 8 4 28 21,
  r0 9 9 3 23 19,
  r0 9 10 2 30 22,
  r3 10 4 7 25 0,
  r3 10 6 5 27 0,
  r5 10 8 3 29 25,
  r3 10 8 3 29 0,
  r0 10 10 1 31 28,
  r5 11 2 8 34 0,
  r0 11 3 7 32 24,
  r0 11 4 6 36 29,
  r5 11 7 3 0 0,
  r0 11 8 2 40 31,
  r0 11 9 1 33 26,
  r3 12 2 7 35 0,
  r3 12 4 5 37 0,
  r5 12 6 3 39 36,
  r3 12 6 3 39 0,
  r0 12 8 1 41 38,
  r0 13 1 7 42 33,
  r0 13 2 6 46 39,
  r0 13 3 5 43 35,
  r0 13 4 4 48 40]
theorem h21_1 : ScanLayer t1 sufficient1 l21_1 :=
  ScanLayer.of_check h22 h23 (by decide +kernel)

def l21_2 : List ScanRow := [
  r5 13 5 3 0 0,
  r0 13 6 2 50 41,
  r0 13 7 1 44 37,
  r0 14 2 5 47 45,
  r0 14 4 3 49 47,
  r0 14 6 1 51 49,
  r0 15 1 5 52 44,
  r0 15 2 4 56 50,
  r0 15 3 3 53 46,
  r0 15 4 2 58 51,
  r0 15 5 1 54 48,
  r0 16 2 3 57 55,
  r0 16 4 1 59 57,
  r0 17 1 3 60 54,
  r0 17 2 2 63 58,
  r3 17 3 1 61 56,
  r0 18 2 1 64 62,
  r0 19 1 1 65 61]
theorem h21_2 : ScanLayer t1 sufficient1 l21_2 :=
  ScanLayer.of_check h22 h23 (by decide +kernel)

def l21 := l21_0 ++ l21_1 ++ l21_2
theorem h21 : ScanLayer t1 sufficient1 l21 := (ScanLayer.append (ScanLayer.append h21_0 h21_1) h21_2)

def l20_0 : List ScanRow := [
  r0 1 1 18 1 1,
  r0 2 1 17 3 2,
  r0 2 2 16 4 5,
  r1 2 3 15 0 0,
  r6 3 3 14 5 6,
  r8 3 3 14 6 0,
  r5 3 7 10 0 0,
  r1 4 3 13 0 0,
  r5 4 6 10 10 9,
  r0 4 7 9 8 7,
  r1 4 8 8 12 0,
  r1 5 3 12 9 10,
  r5 5 5 10 0 0,
  r0 5 7 8 11 12,
  r0 6 2 12 16 14,
  r1 6 3 11 0 0,
  r2 6 4 10 0 0,
  r0 6 5 9 14 11,
  r0 6 6 8 18 15,
  r0 6 7 7 15 13,
  r1 6 8 6 20 0,
  r5 7 3 10 0 0,
  r1 7 3 10 17 17,
  r5 7 5 8 0 0]
theorem h20_0 : ScanLayer t1 sufficient1 l20_0 :=
  ScanLayer.of_check h21 h22 (by decide +kernel)

def l20_1 : List ScanRow := [
  r0 7 7 6 19 19,
  r3 8 2 10 0 0,
  r1 8 3 9 0 0,
  r3 8 4 8 0 0,
  r3 8 5 7 22 18,
  r3 8 6 6 0 0,
  r0 8 7 5 23 20,
  r0 8 8 4 26 23,
  r0 8 9 3 24 22,
  r1 8 10 2 28 0,
  r5 9 3 8 0 0,
  r0 9 9 2 27 29,
  r5 10 2 8 34 32,
  r3 10 3 7 29 24,
  r3 10 4 6 0 0,
  r3 10 5 5 30 26,
  r3 10 6 4 0 0,
  r5 10 7 3 31 0,
  r3 10 7 3 32 28,
  r0 10 8 2 38 33,
  r0 10 9 1 33 30,
  r5 11 1 8 0 0,
  r0 11 3 6 35 35,
  r0 11 7 2 37 39]
theorem h20_1 : ScanLayer t1 sufficient1 l20_1 :=
  ScanLayer.of_check h21 h22 (by decide +kernel)

def l20_2 : List ScanRow := [
  r3 12 1 7 40 34,
  r0 12 2 6 46 43,
  r3 12 3 5 41 36,
  r3 12 4 4 0 0,
  r5 12 5 3 42 0,
  r3 12 5 3 43 38,
  r0 12 6 2 50 44,
  r0 12 7 1 44 40,
  r0 13 1 6 45 45,
  r0 13 3 4 47 47,
  r0 13 5 2 49 49,
  r0 14 1 5 52 46,
  r0 14 2 4 56 53,
  r0 14 3 3 53 48,
  r0 14 4 2 58 54,
  r0 14 5 1 54 50,
  r0 15 1 4 55 55,
  r0 15 3 2 57 57,
  r0 16 1 3 60 56,
  r0 16 2 2 63 61,
  r0 16 3 1 61 58,
  r0 17 1 2 62 62,
  r0 18 1 1 65 63,
  r0 19 1 0 66 0]
theorem h20_2 : ScanLayer t1 sufficient1 l20_2 :=
  ScanLayer.of_check h21 h22 (by decide +kernel)

def l20 := l20_0 ++ l20_1 ++ l20_2
theorem h20 : ScanLayer t1 sufficient1 l20 := (ScanLayer.append (ScanLayer.append h20_0 h20_1) h20_2)

def l19_0 : List ScanRow := [
  r0 1 1 17 1 2,
  r0 1 2 16 3 3,
  r0 2 2 15 4 6,
  r3 3 2 14 0 0,
  r6 3 3 13 5 0,
  r8 3 3 13 6 0,
  r5 3 6 10 9 0,
  r0 3 7 9 7 7,
  r1 3 8 8 11 8,
  r0 4 2 13 8 9,
  r0 4 6 9 10 11,
  r0 5 2 12 15 13,
  r1 5 3 11 12 0,
  r7 5 4 10 17 0,
  r0 5 5 9 13 10,
  r0 5 6 8 19 14,
  r0 5 7 7 14 12,
  r1 5 8 6 21 15,
  r0 6 2 11 16 17,
  r2 6 4 9 18 0,
  r0 6 6 7 20 19,
  r1 6 8 5 0 0,
  r0 7 2 10 26 21,
  r1 7 3 9 22 0]
theorem h19_0 : ScanLayer t1 sufficient1 l19_0 :=
  ScanLayer.of_check h20 h21 (by decide +kernel)

def l19_1 : List ScanRow := [
  r5 7 4 8 28 0,
  r0 7 5 7 24 18,
  r0 7 6 6 30 22,
  r0 7 7 5 25 20,
  r0 7 8 4 32 23,
  r3 8 2 9 27 0,
  r3 8 4 7 29 0,
  r3 8 6 5 31 0,
  r0 8 8 3 33 27,
  r1 8 10 1 0 0,
  r5 9 2 8 37 0,
  r0 9 3 7 35 25,
  r0 9 4 6 39 29,
  r5 9 7 3 0 0,
  r0 9 8 2 44 31,
  r0 9 9 1 36 28,
  r3 10 2 7 38 0,
  r3 10 4 5 40 0,
  r5 10 6 3 42 37,
  r3 10 6 3 43 0,
  r0 10 8 1 45 39,
  r0 11 1 7 46 34,
  r0 11 2 6 50 40,
  r0 11 3 5 47 36]
theorem h19_1 : ScanLayer t1 sufficient1 l19_1 :=
  ScanLayer.of_check h20 h21 (by decide +kernel)

def l19_2 : List ScanRow := [
  r0 11 4 4 52 41,
  r5 11 5 3 0 0,
  r0 11 6 2 55 42,
  r0 11 7 1 48 38,
  r3 12 2 5 51 0,
  r5 12 4 3 53 49,
  r3 12 4 3 54 0,
  r0 12 6 1 56 51,
  r0 13 1 5 57 46,
  r0 13 2 4 61 52,
  r0 13 3 3 58 48,
  r0 13 4 2 63 53,
  r0 13 5 1 59 50,
  r0 14 2 3 62 57,
  r0 14 4 1 64 59,
  r0 15 1 3 65 56,
  r0 15 2 2 68 60,
  r0 15 3 1 66 58,
  r0 16 2 1 69 64,
  r0 17 1 1 70 63,
  r0 18 0 1 71 66,
  r0 19 0 0 0 0]
theorem h19_2 : ScanLayer t1 sufficient1 l19_2 :=
  ScanLayer.of_check h20 h21 (by decide +kernel)

def l19 := l19_0 ++ l19_1 ++ l19_2
theorem h19 : ScanLayer t1 sufficient1 l19 := (ScanLayer.append (ScanLayer.append h19_0 h19_1) h19_2)

def l18_0 : List ScanRow := [
  r0 1 1 16 1 2,
  r0 2 1 15 3 3,
  r0 2 2 14 4 6,
  r1 2 3 13 0 0,
  r6 3 3 12 5 8,
  r5 3 5 10 0 0,
  r0 3 7 8 8 10,
  r0 4 2 12 12 12,
  r1 4 3 11 0 0,
  r7 4 4 10 14 13,
  r0 4 5 9 11 9,
  r0 4 6 8 16 14,
  r5 5 3 10 0 0,
  r1 5 3 10 13 16,
  r0 5 5 8 15 18,
  r0 5 7 6 17 20,
  r0 6 2 10 23 23,
  r1 6 3 9 0 0,
  r5 6 4 8 25 24,
  r2 6 4 8 0 0,
  r0 6 5 7 21 19,
  r0 6 6 6 27 25,
  r0 6 7 5 22 21,
  r1 6 8 4 29 0]
theorem h18_0 : ScanLayer t1 sufficient1 l18_0 :=
  ScanLayer.of_check h19 h20 (by decide +kernel)

def l18_1 : List ScanRow := [
  r5 7 3 8 0 0,
  r1 7 3 8 24 27,
  r0 7 5 6 26 29,
  r0 7 7 4 28 31,
  r5 8 2 8 35 35,
  r3 8 2 8 0 0,
  r1 8 3 7 0 0,
  r3 8 3 7 31 28,
  r3 8 4 6 0 0,
  r3 8 5 5 32 30,
  r3 8 6 4 0 0,
  r0 8 7 3 33 32,
  r0 8 8 2 39 36,
  r0 8 9 1 34 34,
  r5 9 1 8 0 0,
  r0 9 3 6 36 38,
  r0 9 7 2 38 42,
  r3 10 1 7 41 37,
  r0 10 2 6 47 47,
  r3 10 3 5 42 39,
  r3 10 4 4 0 0,
  r5 10 5 3 43 0,
  r3 10 5 3 44 41,
  r0 10 6 2 51 48]
theorem h18_1 : ScanLayer t1 sufficient1 l18_1 :=
  ScanLayer.of_check h19 h20 (by decide +kernel)

def l18_2 : List ScanRow := [
  r0 10 7 1 45 44,
  r0 11 1 6 46 49,
  r0 11 3 4 48 51,
  r0 11 5 2 50 53,
  r3 12 1 5 53 50,
  r0 12 2 4 58 58,
  r3 12 3 3 55 52,
  r0 12 4 2 60 59,
  r0 12 5 1 56 55,
  r0 13 1 4 57 60,
  r0 13 3 2 59 62,
  r0 14 1 3 62 61,
  r0 14 2 2 65 66,
  r0 14 3 1 63 63,
  r0 15 1 2 64 67,
  r0 16 1 1 67 68,
  r0 17 1 0 68 71,
  r0 18 0 0 70 72]
theorem h18_2 : ScanLayer t1 sufficient1 l18_2 :=
  ScanLayer.of_check h19 h20 (by decide +kernel)

def l18 := l18_0 ++ l18_1 ++ l18_2
theorem h18 : ScanLayer t1 sufficient1 l18 := (ScanLayer.append (ScanLayer.append h18_0 h18_1) h18_2)

def l17_0 : List ScanRow := [
  r0 1 1 15 1 2,
  r0 1 2 14 3 3,
  r0 2 2 13 4 6,
  r0 3 2 12 8 10,
  r6 3 3 11 5 0,
  r7 3 4 10 10 0,
  r0 3 5 9 6 7,
  r0 3 6 8 12 11,
  r0 3 7 7 7 9,
  r3 3 8 6 0 0,
  r0 4 2 11 9 13,
  r0 4 4 9 11 15,
  r0 5 2 10 17 19,
  r1 5 3 9 13 0,
  r4 5 4 8 20 20,
  r5 5 4 8 19 0,
  r0 5 5 7 15 16,
  r0 5 6 6 22 21,
  r0 5 7 5 16 18,
  r1 5 8 4 24 22,
  r0 6 2 9 18 24,
  r0 6 4 7 21 26,
  r0 6 6 5 23 28,
  r1 6 8 3 0 0]
theorem h17_0 : ScanLayer t1 sufficient1 l17_0 :=
  ScanLayer.of_check h18 h19 (by decide +kernel)

def l17_1 : List ScanRow := [
  r0 7 2 8 30 30,
  r0 7 3 7 25 25,
  r0 7 4 6 33 31,
  r0 7 5 5 27 27,
  r0 7 6 4 35 32,
  r0 7 7 3 28 29,
  r0 7 8 2 37 33,
  r0 8 2 7 31 36,
  r3 8 4 5 34 0,
  r5 8 6 3 36 38,
  r3 8 6 3 36 0,
  r0 8 8 1 38 40,
  r0 9 1 7 39 35,
  r0 9 2 6 43 41,
  r0 9 3 5 40 37,
  r0 9 4 4 45 42,
  r5 9 5 3 0 0,
  r0 9 6 2 48 43,
  r0 9 7 1 41 39,
  r3 10 2 5 44 0,
  r5 10 4 3 46 50,
  r3 10 4 3 47 0,
  r0 10 6 1 49 52,
  r0 11 1 5 50 47]
theorem h17_1 : ScanLayer t1 sufficient1 l17_1 :=
  ScanLayer.of_check h18 h19 (by decide +kernel)

def l17_2 : List ScanRow := [
  r0 11 2 4 54 53,
  r0 11 3 3 51 49,
  r0 11 4 2 56 54,
  r0 11 5 1 52 51,
  r3 12 2 3 55 0,
  r0 12 4 1 57 61,
  r0 13 1 3 58 58,
  r0 13 2 2 61 62,
  r0 13 3 1 59 60,
  r0 14 2 1 62 66,
  r0 15 1 1 63 65,
  r0 16 0 1 64 68,
  r0 17 0 0 66 69]
theorem h17_2 : ScanLayer t1 sufficient1 l17_2 :=
  ScanLayer.of_check h18 h19 (by decide +kernel)

def l17 := l17_0 ++ l17_1 ++ l17_2
theorem h17 : ScanLayer t1 sufficient1 l17 := (ScanLayer.append (ScanLayer.append h17_0 h17_1) h17_2)

def l16_0 : List ScanRow := [
  r0 1 1 14 1 2,
  r0 2 1 13 3 3,
  r3 2 2 12 4 5,
  r1 2 3 11 0 0,
  r5 3 3 10 0 0,
  r6 3 3 10 5 9,
  r0 3 5 8 7 11,
  r3 3 7 6 9 0,
  r0 4 2 10 13 14,
  r4 4 3 9 12 10,
  r1 4 3 9 0 0,
  r4 4 4 8 15 15,
  r1 4 8 4 20 0,
  r5 5 3 8 0 0,
  r1 5 3 8 14 18,
  r0 5 5 6 17 21,
  r0 5 7 4 19 23,
  r0 6 2 8 25 26,
  r0 6 3 7 22 19,
  r0 6 4 6 27 27,
  r0 6 5 5 23 22,
  r0 6 6 4 29 28,
  r0 6 7 3 24 24,
  r1 6 8 2 31 0]
theorem h16_0 : ScanLayer t1 sufficient1 l16_0 :=
  ScanLayer.of_check h17 h18 (by decide +kernel)

def l16_1 : List ScanRow := [
  r5 7 1 8 0 0,
  r0 7 3 6 26 32,
  r0 7 5 4 28 34,
  r0 7 7 2 30 36,
  r0 8 1 7 32 29,
  r0 8 2 6 38 40,
  r1 8 3 5 0 0,
  r3 8 3 5 33 33,
  r3 8 4 4 0 0,
  r5 8 5 3 34 0,
  r3 8 5 3 35 35,
  r0 8 6 2 42 41,
  r0 8 7 1 36 37,
  r0 9 1 6 37 42,
  r0 9 3 4 39 44,
  r0 9 5 2 41 46,
  r3 10 1 5 44 43,
  r0 10 2 4 49 51,
  r3 10 3 3 46 45,
  r0 10 4 2 51 52,
  r0 10 5 1 47 48,
  r0 11 1 4 48 53,
  r0 11 3 2 50 55,
  r3 12 1 3 53 54]
theorem h16_1 : ScanLayer t1 sufficient1 l16_1 :=
  ScanLayer.of_check h17 h18 (by decide +kernel)

def l16_2 : List ScanRow := [
  r0 12 2 2 56 59,
  r0 12 3 1 54 56,
  r0 13 1 2 55 60,
  r0 14 1 1 58 61,
  r0 15 1 0 59 64,
  r0 16 0 0 61 65]
theorem h16_2 : ScanLayer t1 sufficient1 l16_2 :=
  ScanLayer.of_check h17 h18 (by decide +kernel)

def l16 := l16_0 ++ l16_1 ++ l16_2
theorem h16 : ScanLayer t1 sufficient1 l16 := (ScanLayer.append (ScanLayer.append h16_0 h16_1) h16_2)

def l15_0 : List ScanRow := [
  r0 1 1 13 1 2,
  r0 1 2 12 3 3,
  r3 2 2 11 4 5,
  r0 3 2 10 9 11,
  r4 3 3 9 5 6,
  r1 3 3 9 5 0,
  r4 3 4 8 12 12,
  r0 3 5 7 7 8,
  r3 3 6 6 0 0,
  r3 3 7 5 8 10,
  r3 3 8 4 0 0,
  r0 4 2 9 11 14,
  r1 4 8 3 0 0,
  r0 5 2 8 18 21,
  r0 5 3 7 14 16,
  r0 5 4 6 20 22,
  r0 5 5 5 16 18,
  r0 5 6 4 22 23,
  r0 5 7 3 17 20,
  r1 5 8 2 24 24,
  r0 6 2 7 19 26,
  r0 6 4 5 21 28,
  r0 6 6 3 23 30,
  r1 6 8 1 0 0]
theorem h15_0 : ScanLayer t1 sufficient1 l15_0 :=
  ScanLayer.of_check h16 h17 (by decide +kernel)

def l15_1 : List ScanRow := [
  r0 7 1 7 25 25,
  r0 7 2 6 30 32,
  r0 7 3 5 26 27,
  r0 7 4 4 33 33,
  r0 7 5 3 27 29,
  r0 7 6 2 36 34,
  r0 7 7 1 28 31,
  r0 8 2 5 31 39,
  r5 8 4 3 34 41,
  r3 8 4 3 35 0,
  r0 8 6 1 37 43,
  r0 9 1 5 38 38,
  r0 9 2 4 42 44,
  r0 9 3 3 39 40,
  r0 9 4 2 44 45,
  r0 9 5 1 40 42,
  r3 10 2 3 43 0,
  r0 10 4 1 45 52,
  r0 11 1 3 46 49,
  r0 11 2 2 49 53,
  r0 11 3 1 47 51,
  r0 12 2 1 50 57,
  r0 13 1 1 51 56,
  r0 14 0 1 52 59]
theorem h15_1 : ScanLayer t1 sufficient1 l15_1 :=
  ScanLayer.of_check h16 h17 (by decide +kernel)

def l15_2 : List ScanRow := [
  r0 15 0 0 54 60]
theorem h15_2 : ScanLayer t1 sufficient1 l15_2 :=
  ScanLayer.of_check h16 h17 (by decide +kernel)

def l15 := l15_0 ++ l15_1 ++ l15_2
theorem h15 : ScanLayer t1 sufficient1 l15 := (ScanLayer.append (ScanLayer.append h15_0 h15_1) h15_2)

def l14_0 : List ScanRow := [
  r0 1 1 12 1 2,
  r3 2 1 11 3 3,
  r5 2 2 10 4 5,
  r3 2 2 10 4 6,
  r1 2 3 9 0 0,
  r1 2 8 4 11 0,
  r5 3 1 10 0 0,
  r4 3 3 8 5 10,
  r1 3 3 8 6 11,
  r3 3 5 6 8 0,
  r3 3 7 4 10 0,
  r0 4 1 9 12 9,
  r0 4 2 8 14 15,
  r1 4 3 7 0 0,
  r0 4 6 4 18 17,
  r0 4 7 3 13 13,
  r1 4 8 2 20 0,
  r5 5 1 8 0 0,
  r0 5 3 6 15 19,
  r0 5 5 4 17 21,
  r0 5 7 2 19 23,
  r0 6 1 7 21 18,
  r0 6 2 6 26 26,
  r0 6 3 5 22 20]
theorem h14_0 : ScanLayer t1 sufficient1 l14_0 :=
  ScanLayer.of_check h15 h16 (by decide +kernel)

def l14_1 : List ScanRow := [
  r0 6 4 4 28 27,
  r0 6 5 3 23 22,
  r0 6 6 2 30 28,
  r0 6 7 1 24 24,
  r0 7 1 6 25 29,
  r0 7 3 4 27 32,
  r0 7 5 2 29 34,
  r0 8 1 5 32 30,
  r0 8 2 4 37 39,
  r3 8 3 3 34 33,
  r0 8 4 2 39 40,
  r0 8 5 1 35 36,
  r0 9 1 4 36 41,
  r0 9 3 2 38 43,
  r3 10 1 3 41 42,
  r0 10 2 2 44 47,
  r0 10 3 1 42 44,
  r0 11 1 2 43 48,
  r0 12 1 1 46 49,
  r0 13 1 0 47 52,
  r0 14 0 0 49 53]
theorem h14_1 : ScanLayer t1 sufficient1 l14_1 :=
  ScanLayer.of_check h15 h16 (by decide +kernel)

def l14 := l14_0 ++ l14_1
theorem h14 : ScanLayer t1 sufficient1 l14 := (ScanLayer.append h14_0 h14_1)

def l13_0 : List ScanRow := [
  r0 1 1 11 1 2,
  r0 1 2 10 4 3,
  r0 2 2 9 5 6,
  r1 2 8 3 0 0,
  r0 3 1 9 7 4,
  r0 3 2 8 13 12,
  r4 3 3 7 8 7,
  r1 3 3 7 9 0,
  r3 3 4 6 0 0,
  r3 3 5 5 10 9,
  r3 3 6 4 0 0,
  r3 3 7 3 11 11,
  r1 3 8 2 17 13,
  r0 4 2 7 14 15,
  r0 4 6 3 16 19,
  r1 4 8 1 0 0,
  r0 5 1 7 18 14,
  r0 5 2 6 23 21,
  r0 5 3 5 19 16,
  r0 5 4 4 25 22,
  r0 5 5 3 20 18,
  r0 5 6 2 27 23,
  r0 5 7 1 21 20,
  r0 6 2 5 24 27]
theorem h13_0 : ScanLayer t1 sufficient1 l13_0 :=
  ScanLayer.of_check h14 h15 (by decide +kernel)

def l13_1 : List ScanRow := [
  r0 6 4 3 26 29,
  r0 6 6 1 28 31,
  r0 7 1 5 29 26,
  r0 7 2 4 33 32,
  r0 7 3 3 30 28,
  r0 7 4 2 35 33,
  r0 7 5 1 31 30,
  r3 8 2 3 34 0,
  r0 8 4 1 36 40,
  r0 9 1 3 37 37,
  r0 9 2 2 40 41,
  r0 9 3 1 38 39,
  r0 10 2 1 41 45,
  r0 11 1 1 42 44,
  r0 12 0 1 43 47,
  r0 13 0 0 45 48]
theorem h13_1 : ScanLayer t1 sufficient1 l13_1 :=
  ScanLayer.of_check h14 h15 (by decide +kernel)

def l13 := l13_0 ++ l13_1
theorem h13 : ScanLayer t1 sufficient1 l13 := (ScanLayer.append h13_0 h13_1)

def l12_0 : List ScanRow := [
  r0 1 1 10 1 2,
  r0 2 1 9 3 3,
  r0 2 2 8 6 9,
  r1 2 3 7 0 0,
  r0 2 6 4 11 11,
  r0 2 7 3 4 6,
  r1 2 8 2 13 0,
  r0 3 1 8 5 12,
  r1 3 3 6 8 14,
  r2 3 3 6 7 0,
  r3 3 5 4 10 0,
  r3 3 7 2 12 0,
  r0 4 1 7 14 13,
  r0 4 2 6 18 19,
  r1 4 3 5 0 0,
  r0 4 4 4 20 20,
  r0 4 5 3 15 15,
  r0 4 6 2 22 21,
  r0 4 7 1 16 17,
  r0 5 1 6 17 22,
  r0 5 3 4 19 24,
  r0 5 5 2 21 26,
  r0 6 1 5 24 23,
  r0 6 2 4 28 30]
theorem h12_0 : ScanLayer t1 sufficient1 l12_0 :=
  ScanLayer.of_check h13 h14 (by decide +kernel)

def l12_1 : List ScanRow := [
  r0 6 3 3 25 25,
  r0 6 4 2 30 31,
  r0 6 5 1 26 27,
  r0 7 1 4 27 32,
  r0 7 3 2 29 34,
  r3 8 1 3 32 33,
  r0 8 2 2 35 38,
  r0 8 3 1 33 35,
  r0 9 1 2 34 39,
  r0 10 1 1 37 40,
  r0 11 1 0 38 43,
  r0 12 0 0 40 44]
theorem h12_1 : ScanLayer t1 sufficient1 l12_1 :=
  ScanLayer.of_check h13 h14 (by decide +kernel)

def l12 := l12_0 ++ l12_1
theorem h12 : ScanLayer t1 sufficient1 l12 := (ScanLayer.append h12_0 h12_1)

def l11_0 : List ScanRow := [
  r0 1 1 9 1 2,
  r0 1 2 8 3 3,
  r0 2 2 7 4 8,
  r0 2 6 3 6 12,
  r1 2 8 1 0 0,
  r0 3 1 7 8 6,
  r0 3 2 6 14 14,
  r1 3 3 5 9 0,
  r2 3 3 5 10 9,
  r3 3 4 4 0 0,
  r3 3 5 3 11 11,
  r0 3 6 2 18 15,
  r3 3 7 1 12 13,
  r0 4 2 5 15 19,
  r0 4 4 3 17 21,
  r0 4 6 1 19 23,
  r0 5 1 5 20 18,
  r0 5 2 4 24 24,
  r0 5 3 3 21 20,
  r0 5 4 2 26 25,
  r0 5 5 1 22 22,
  r0 6 2 3 25 29,
  r0 6 4 1 27 31,
  r0 7 1 3 28 28]
theorem h11_0 : ScanLayer t1 sufficient1 l11_0 :=
  ScanLayer.of_check h12 h13 (by decide +kernel)

def l11_1 : List ScanRow := [
  r0 7 2 2 31 32,
  r0 7 3 1 29 30,
  r0 8 2 1 32 36,
  r0 9 1 1 33 35,
  r0 10 0 1 34 38,
  r0 11 0 0 36 39]
theorem h11_1 : ScanLayer t1 sufficient1 l11_1 :=
  ScanLayer.of_check h12 h13 (by decide +kernel)

def l11 := l11_0 ++ l11_1
theorem h11 : ScanLayer t1 sufficient1 l11 := (ScanLayer.append h11_0 h11_1)

def l10_0 : List ScanRow := [
  r0 1 1 8 1 2,
  r0 2 1 7 3 3,
  r0 2 2 6 7 9,
  r1 2 3 5 0 0,
  r0 2 4 4 10 11,
  r0 2 5 3 4 5,
  r0 2 6 2 12 12,
  r0 2 7 1 5 7,
  r0 3 1 6 6 13,
  r1 3 3 4 8 15,
  r2 3 3 4 9 0,
  r3 3 5 2 11 0,
  r0 4 1 5 14 14,
  r0 4 2 4 18 21,
  r0 4 3 3 15 16,
  r0 4 4 2 20 22,
  r0 4 5 1 16 18,
  r0 5 1 4 17 23,
  r0 5 3 2 19 25,
  r0 6 1 3 22 24,
  r0 6 2 2 25 29,
  r0 6 3 1 23 26,
  r0 7 1 2 24 30,
  r0 8 1 1 27 31]
theorem h10_0 : ScanLayer t1 sufficient1 l10_0 :=
  ScanLayer.of_check h11 h12 (by decide +kernel)

def l10_1 : List ScanRow := [
  r0 9 1 0 28 34,
  r0 10 0 0 30 35]
theorem h10_1 : ScanLayer t1 sufficient1 l10_1 :=
  ScanLayer.of_check h11 h12 (by decide +kernel)

def l10 := l10_0 ++ l10_1
theorem h10 : ScanLayer t1 sufficient1 l10 := (ScanLayer.append h10_0 h10_1)

def l9 : List ScanRow := [
  r0 1 1 7 1 2,
  r0 1 2 6 3 3,
  r0 2 2 5 4 8,
  r0 2 4 3 6 11,
  r0 2 6 1 8 13,
  r0 3 1 5 9 7,
  r0 3 2 4 14 14,
  r2 3 3 3 11 10,
  r0 3 4 2 16 15,
  r3 3 5 1 12 12,
  r0 4 2 3 15 19,
  r0 4 4 1 17 21,
  r0 5 1 3 18 18,
  r0 5 2 2 21 22,
  r0 5 3 1 19 20,
  r0 6 2 1 22 26,
  r0 7 1 1 23 25,
  r0 8 0 1 24 28,
  r0 9 0 0 26 29]
theorem h9 : ScanLayer t1 sufficient1 l9 :=
  ScanLayer.of_check h10 h11 (by decide +kernel)

def l8 : List ScanRow := [
  r0 1 1 6 1 2,
  r0 2 1 5 3 3,
  r0 2 2 4 7 10,
  r0 2 3 3 4 5,
  r0 2 4 2 9 12,
  r0 2 5 1 5 7,
  r0 3 1 4 6 13,
  r2 3 3 2 8 0,
  r0 4 1 3 11 14,
  r0 4 2 2 14 19,
  r0 4 3 1 12 16,
  r0 5 1 2 13 20,
  r0 6 1 1 16 21,
  r0 7 1 0 17 24,
  r0 8 0 0 19 25]
theorem h8 : ScanLayer t1 sufficient1 l8 :=
  ScanLayer.of_check h9 h10 (by decide +kernel)

def l7 : List ScanRow := [
  r0 1 1 5 1 2,
  r0 1 2 4 3 3,
  r1 2 2 3 4 8,
  r0 2 4 1 6 10,
  r0 3 1 3 7 7,
  r0 3 2 2 10 11,
  r2 3 3 1 8 9,
  r0 4 2 1 11 15,
  r0 5 1 1 12 14,
  r0 6 0 1 13 17,
  r0 7 0 0 15 18]
theorem h7 : ScanLayer t1 sufficient1 l7 :=
  ScanLayer.of_check h8 h9 (by decide +kernel)

def l6 : List ScanRow := [
  r0 1 1 4 1 2,
  r0 2 1 3 3 3,
  r1 2 2 2 6 8,
  r0 2 3 1 4 5,
  r0 3 1 2 5 9,
  r0 4 1 1 8 10,
  r0 5 1 0 9 13,
  r0 6 0 0 11 14]
theorem h6 : ScanLayer t1 sufficient1 l6 :=
  ScanLayer.of_check h7 h8 (by decide +kernel)

def l5 : List ScanRow := [
  r0 1 1 3 1 2,
  r1 1 2 2 3 3,
  r1 2 2 1 4 7,
  r0 3 1 1 5 6,
  r0 4 0 1 6 9,
  r0 5 0 0 8 10]
theorem h5 : ScanLayer t1 sufficient1 l5 :=
  ScanLayer.of_check h6 h7 (by decide +kernel)

def l4 : List ScanRow := [
  r0 1 1 2 1 2,
  r0 2 1 1 3 3,
  r0 3 1 0 4 6,
  r0 4 0 0 6 7]
theorem h4 : ScanLayer t1 sufficient1 l4 :=
  ScanLayer.of_check h5 h6 (by decide +kernel)

def l3 : List ScanRow := [
  r0 1 1 1 1 2,
  r0 2 0 1 2 4,
  r0 3 0 0 4 5]
theorem h3 : ScanLayer t1 sufficient1 l3 :=
  ScanLayer.of_check h4 h5 (by decide +kernel)

def l2 : List ScanRow := [
  r0 1 1 0 1 2,
  r0 2 0 0 3 3]
theorem h2 : ScanLayer t1 sufficient1 l2 :=
  ScanLayer.of_check h3 h4 (by decide +kernel)

def l1 : List ScanRow := [
  r0 1 0 0 2 2]
theorem h1 : ScanLayer t1 sufficient1 l1 :=
  ScanLayer.of_check h2 h3 (by decide +kernel)

def l0 : List ScanRow := [
  r0 0 0 0 1 1]
theorem h0 : ScanLayer t1 sufficient1 l0 :=
  ScanLayer.of_check h1 h2 (by decide +kernel)

end Cert1

theorem dead1 : Dead t1 sufficient1 State.start :=
  (Cert1.h0.target (k := 1) (s := (Cert1.r0 0 0 0 1 1).state) rfl).weaken (by decide +kernel)

end Audit592.Codes.Binary
#print axioms Audit592.Codes.Binary.dead1
