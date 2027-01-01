import CodeCertificate
import BinaryForcing

/-! scripts/emit_scan.py 由同编号的 JSON 生成。每个分块交给内核独立归约。 -/
namespace Audit592.Codes.Binary
namespace Cert3
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def r0 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],some [],some []⟩,[]⟩,a,b⟩
def r1 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],none,some []⟩,[]⟩,a,b⟩
def r2 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],some [],none⟩,[]⟩,a,b⟩
def r3 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨none,some [],some []⟩,[]⟩,a,b⟩
def r4 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],none,none⟩,[]⟩,a,b⟩
def r5 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨none,some [],none⟩,[]⟩,a,b⟩
def r6 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],some [],some []⟩,[⟨.AC,12,[10]⟩]⟩,a,b⟩
def r7 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨none,some [],some []⟩,[⟨.AC,10,[10]⟩]⟩,a,b⟩
def r8 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],some [],some []⟩,[⟨.AC,10,[10]⟩]⟩,a,b⟩
def r9 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],none,none⟩,[⟨.AC,10,[10]⟩]⟩,a,b⟩
def r10 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨none,none,some []⟩,[]⟩,a,b⟩
def r11 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],some [],some []⟩,[⟨.BC,12,[17]⟩]⟩,a,b⟩
def r12 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],some [],none⟩,[⟨.AC,10,[10]⟩]⟩,a,b⟩
def r13 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨none,some [],some []⟩,[⟨.AC,12,[10]⟩]⟩,a,b⟩
def r14 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],none,some []⟩,[⟨.AC,12,[10]⟩]⟩,a,b⟩
def r15 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],none,none⟩,[⟨.AC,12,[10]⟩]⟩,a,b⟩
def r16 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],some [],some []⟩,[⟨.AC,12,[12,26]⟩]⟩,a,b⟩
def r17 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],some [],none⟩,[⟨.AC,12,[10]⟩]⟩,a,b⟩
def r18 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],some [],some []⟩,[⟨.AB,12,[10]⟩]⟩,a,b⟩
def r19 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨none,some [],some []⟩,[⟨.BC,12,[17]⟩]⟩,a,b⟩
def r20 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],some [],none⟩,[⟨.AB,12,[10]⟩]⟩,a,b⟩
def r21 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨none,none,some []⟩,[⟨.AB,12,[10]⟩]⟩,a,b⟩
def r22 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],none,some []⟩,[⟨.AB,12,[10]⟩]⟩,a,b⟩
def r23 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],none,some []⟩,[⟨.BC,12,[17]⟩]⟩,a,b⟩
def r24 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [12],some [],some []⟩,[⟨.BC,12,[17]⟩]⟩,a,b⟩
def r25 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨none,some [],some []⟩,[⟨.AC,12,[12,26]⟩]⟩,a,b⟩
def r26 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],some [12,26],some []⟩,[]⟩,a,b⟩
def r27 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [12],some [],some []⟩,[⟨.AC,12,[10]⟩]⟩,a,b⟩
def r28 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],none,some []⟩,[⟨.AC,12,[12,26]⟩]⟩,a,b⟩
def r29 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],some [12,26],none⟩,[]⟩,a,b⟩
def r30 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],some [],none⟩,[⟨.AC,12,[12,26]⟩]⟩,a,b⟩
def r31 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [12],some [],some []⟩,[⟨.AC,12,[12,26]⟩]⟩,a,b⟩
def r32 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨none,some [],some []⟩,[⟨.AB,12,[10]⟩]⟩,a,b⟩
def r33 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],some [12],some []⟩,[⟨.AB,12,[10]⟩]⟩,a,b⟩

def l89 : List ScanRow := [
  r0 31 27 31 0 0,
  r0 31 28 30 0 0]
theorem h89 : ScanLayer t3 sufficient3 l89 :=
  ScanLayer.of_check ScanLayer.nil ScanLayer.nil (by decide +kernel)

def l88 : List ScanRow := [
  r0 31 27 30 1 0]
theorem h88 : ScanLayer t3 sufficient3 l88 :=
  ScanLayer.of_check h89 ScanLayer.nil (by decide +kernel)

def l87 : List ScanRow := [
  r0 31 27 29 1 2,
  r0 31 28 28 0 0]
theorem h87 : ScanLayer t3 sufficient3 l87 :=
  ScanLayer.of_check h88 h89 (by decide +kernel)

def l86 : List ScanRow := [
  r0 31 27 28 1 0]
theorem h86 : ScanLayer t3 sufficient3 l86 :=
  ScanLayer.of_check h87 h88 (by decide +kernel)

def l85 : List ScanRow := [
  r0 31 23 31 0 0,
  r0 31 24 30 0 0,
  r0 31 27 27 1 2,
  r0 31 28 26 0 0]
theorem h85 : ScanLayer t3 sufficient3 l85 :=
  ScanLayer.of_check h86 h87 (by decide +kernel)

def l84 : List ScanRow := [
  r0 31 23 30 1 0,
  r0 31 27 26 3 0]
theorem h84 : ScanLayer t3 sufficient3 l84 :=
  ScanLayer.of_check h85 h86 (by decide +kernel)

def l83 : List ScanRow := [
  r0 31 23 29 1 2,
  r0 31 24 28 0 0,
  r0 31 27 25 2 4,
  r0 31 28 24 0 0]
theorem h83 : ScanLayer t3 sufficient3 l83 :=
  ScanLayer.of_check h84 h85 (by decide +kernel)

def l82 : List ScanRow := [
  r0 31 23 28 1 0,
  r0 31 27 24 3 0]
theorem h82 : ScanLayer t3 sufficient3 l82 :=
  ScanLayer.of_check h83 h84 (by decide +kernel)

def l81 : List ScanRow := [
  r0 31 19 31 0 0,
  r0 31 20 30 0 0,
  r0 31 23 27 1 2,
  r0 31 24 26 0 0,
  r0 31 27 23 2 4]
theorem h81 : ScanLayer t3 sufficient3 l81 :=
  ScanLayer.of_check h82 h83 (by decide +kernel)

def l80 : List ScanRow := [
  r2 27 31 22 0 0,
  r0 28 31 21 0 0,
  r0 31 19 30 1 0,
  r0 31 23 26 3 0,
  r0 31 27 22 5 0]
theorem h80 : ScanLayer t3 sufficient3 l80 :=
  ScanLayer.of_check h81 h82 (by decide +kernel)

def l79 : List ScanRow := [
  r0 27 31 21 1 0,
  r0 31 17 31 0 0,
  r0 31 18 30 0 0,
  r0 31 19 29 3 2,
  r0 31 20 28 0 0,
  r0 31 23 25 4 4,
  r0 31 24 24 0 0,
  r2 31 25 23 0 0,
  r0 31 26 22 0 0,
  r1 31 27 21 5 0]
theorem h79 : ScanLayer t3 sufficient3 l79 :=
  ScanLayer.of_check h80 h81 (by decide +kernel)

def l78 : List ScanRow := [
  r0 27 31 20 1 2,
  r2 29 27 22 0 0,
  r0 30 26 22 9 5,
  r1 30 27 21 0 0,
  r0 31 17 30 2 0,
  r0 31 19 28 4 0,
  r0 31 23 24 6 0,
  r0 31 25 22 8 0,
  r1 31 27 20 10 0]
theorem h78 : ScanLayer t3 sufficient3 l78 :=
  ScanLayer.of_check h79 h80 (by decide +kernel)

def l77 : List ScanRow := [
  r0 27 31 19 1 0,
  r2 29 26 22 3 0,
  r1 29 27 21 2 0,
  r0 30 26 21 4 10,
  r0 31 15 31 0 0,
  r0 31 16 30 0 0,
  r0 31 17 29 5 3,
  r0 31 18 28 0 0,
  r0 31 19 27 6 5,
  r0 31 20 26 0 0,
  r0 31 23 23 7 7,
  r0 31 24 22 0 0,
  r0 31 25 21 8 9,
  r0 31 26 20 0 0]
theorem h77 : ScanLayer t3 sufficient3 l77 :=
  ScanLayer.of_check h78 h79 (by decide +kernel)

def l76 : List ScanRow := [
  r2 23 31 22 0 0,
  r3 24 30 22 0 0,
  r0 24 31 21 0 0,
  r2 25 31 20 0 0,
  r31 26 30 20 0 0,
  r3 26 30 20 0 0,
  r0 26 31 19 0 0,
  r2 27 27 22 0 0,
  r3 27 31 18 1 0,
  r2 28 26 22 2 2,
  r1 28 27 21 0 0,
  r2 29 25 22 0 0,
  r1 29 27 20 3 4,
  r0 30 24 22 12 8,
  r0 30 25 21 4 3,
  r0 30 26 20 14 9,
  r0 31 15 30 5 0,
  r0 31 17 28 7 0,
  r0 31 19 26 9 0,
  r0 31 23 22 11 0,
  r0 31 25 20 13 0]
theorem h76 : ScanLayer t3 sufficient3 l76 :=
  ScanLayer.of_check h77 h78 (by decide +kernel)

def l75 : List ScanRow := [
  r2 23 30 22 2 0,
  r0 23 31 21 1 0,
  r3 24 30 21 3 0,
  r0 25 31 19 4 0,
  r0 26 30 19 7 1,
  r2 27 26 22 10 0,
  r1 27 27 21 8 0,
  r3 27 31 17 9 0,
  r0 28 26 21 11 3,
  r2 29 24 22 14 0,
  r0 29 25 21 12 2,
  r0 29 26 20 16 4,
  r0 30 24 21 15 13,
  r0 31 15 29 17 6,
  r0 31 16 28 0 0,
  r0 31 17 27 18 8,
  r0 31 18 26 0 0,
  r0 31 19 25 19 10,
  r0 31 20 24 0 0,
  r0 31 22 22 0 0,
  r0 31 23 21 20 12,
  r0 31 24 20 0 0]
theorem h75 : ScanLayer t3 sufficient3 l75 :=
  ScanLayer.of_check h76 h77 (by decide +kernel)

def l74_0 : List ScanRow := [
  r2 23 29 22 0 0,
  r0 23 31 20 2 3,
  r3 24 28 22 0 0,
  r3 24 29 21 3 2,
  r3 24 30 20 0 0,
  r2 25 27 22 0 0,
  r0 25 31 18 4 7,
  r2 26 26 22 6 8,
  r1 26 27 21 0 0,
  r31 26 28 20 0 0,
  r3 26 28 20 0 0,
  r31 26 29 19 5 5,
  r2 26 29 19 5 0,
  r3 26 29 19 5 6,
  r31 26 30 18 0 0,
  r0 26 31 17 0 0,
  r2 27 25 22 0 0,
  r1 27 27 20 7 11,
  r3 27 31 16 8 0,
  r2 28 24 22 10 12,
  r0 28 25 21 9 10,
  r0 28 26 20 12 13,
  r2 29 23 22 0 0,
  r0 29 25 20 11 15]
theorem h74_0 : ScanLayer t3 sufficient3 l74_0 :=
  ScanLayer.of_check h75 h76 (by decide +kernel)

def l74_1 : List ScanRow := [
  r0 30 22 22 20 20,
  r0 30 23 21 13 14,
  r0 30 24 20 22 21,
  r0 31 15 28 14 0,
  r0 31 17 26 16 0,
  r0 31 19 24 18 0,
  r0 31 23 20 21 0]
theorem h74_1 : ScanLayer t3 sufficient3 l74_1 :=
  ScanLayer.of_check h75 h76 (by decide +kernel)

def l74 := l74_0 ++ l74_1
theorem h74 : ScanLayer t3 sufficient3 l74 := (ScanLayer.append h74_0 h74_1)

def l73_0 : List ScanRow := [
  r1 20 22 31 0 0,
  r0 21 21 31 0 0,
  r2 23 28 22 3 0,
  r0 23 29 21 1 1,
  r0 23 30 20 5 3,
  r0 23 31 19 2 0,
  r3 24 28 21 4 0,
  r2 25 26 22 8 0,
  r1 25 27 21 6 0,
  r2 25 28 20 11 0,
  r2 25 29 19 0 0,
  r16 25 30 18 15 5,
  r0 25 31 17 7 0,
  r0 26 26 21 9 7,
  r31 26 28 19 12 0,
  r3 26 28 19 14 0,
  r0 26 30 17 16 8,
  r2 27 24 22 20 0,
  r0 27 25 21 17 6,
  r0 27 26 20 22 9,
  r2 27 29 17 0 0,
  r3 27 30 16 0 0,
  r3 27 31 15 19 0,
  r0 28 24 21 21 11]
theorem h73_0 : ScanLayer t3 sufficient3 l73_0 :=
  ScanLayer.of_check h74 h75 (by decide +kernel)

def l73_1 : List ScanRow := [
  r2 29 22 22 25 0,
  r0 29 23 21 23 10,
  r0 29 24 20 27 13,
  r0 30 22 21 26 21,
  r0 31 11 31 0 0,
  r0 31 12 30 0 0,
  r0 31 15 27 28 15,
  r0 31 16 26 0 0,
  r0 31 17 25 29 17,
  r0 31 18 24 0 0,
  r0 31 19 23 30 19,
  r0 31 20 22 0 0,
  r0 31 22 20 0 0]
theorem h73_1 : ScanLayer t3 sufficient3 l73_1 :=
  ScanLayer.of_check h74 h75 (by decide +kernel)

def l73 := l73_0 ++ l73_1
theorem h73 : ScanLayer t3 sufficient3 l73 := (ScanLayer.append h73_0 h73_1)

def l72_0 : List ScanRow := [
  r0 20 21 31 1 0,
  r0 22 30 20 5 2,
  r0 22 31 19 0 0,
  r2 23 27 22 0 0,
  r0 23 29 20 4 4,
  r3 23 31 18 6 0,
  r2 24 26 22 8 6,
  r1 24 27 21 0 0,
  r3 24 27 21 7 3,
  r3 24 28 20 0 0,
  r16 24 30 18 12 7,
  r0 24 31 17 0 0,
  r2 25 25 22 0 0,
  r2 25 27 20 0 0,
  r1 25 27 20 9 9,
  r0 25 29 18 11 13,
  r0 25 31 16 13 16,
  r2 26 24 22 18 17,
  r0 26 25 21 14 8,
  r0 26 26 20 20 18,
  r31 26 27 19 15 10,
  r3 26 27 19 16 11,
  r31 26 28 18 0 0,
  r31 26 29 17 17 15]
theorem h72_0 : ScanLayer t3 sufficient3 l72_0 :=
  ScanLayer.of_check h73 h74 (by decide +kernel)

def l72_1 : List ScanRow := [
  r2 26 29 17 17 0,
  r0 26 30 16 22 19,
  r0 26 31 15 0 0,
  r2 27 23 22 0 0,
  r0 27 25 20 19 21,
  r3 27 29 16 21 0,
  r2 28 22 22 25 23,
  r0 28 23 21 24 20,
  r0 28 24 20 27 24,
  r0 29 23 20 26 26,
  r0 30 22 20 37 31,
  r0 31 11 30 29 0,
  r0 31 15 26 31 0,
  r0 31 17 24 33 0,
  r0 31 19 22 35 0]
theorem h72_1 : ScanLayer t3 sufficient3 l72_1 :=
  ScanLayer.of_check h73 h74 (by decide +kernel)

def l72 := l72_0 ++ l72_1
theorem h72 : ScanLayer t3 sufficient3 l72 := (ScanLayer.append h72_0 h72_1)

def l71_0 : List ScanRow := [
  r0 20 20 31 1 2,
  r0 22 30 19 3 6,
  r2 23 26 22 7 0,
  r0 23 27 21 4 3,
  r0 23 28 20 10 7,
  r0 23 29 19 5 5,
  r3 23 30 18 0 0,
  r3 23 31 17 6 0,
  r0 24 26 21 8 9,
  r0 24 30 17 12 13,
  r2 25 24 22 18 0,
  r0 25 25 21 13 8,
  r0 25 26 20 20 14,
  r0 25 27 19 14 10,
  r16 25 28 18 23 16,
  r16 25 29 17 16 12,
  r0 25 30 16 26 17,
  r0 25 31 15 17 0,
  r0 26 24 21 19 19,
  r31 26 26 19 21 0,
  r31 26 28 17 24 0,
  r2 26 28 17 25 21,
  r0 26 30 15 27 23,
  r2 27 22 22 31 0]
theorem h71_0 : ScanLayer t3 sufficient3 l71_0 :=
  ScanLayer.of_check h72 h73 (by decide +kernel)

def l71_1 : List ScanRow := [
  r0 27 23 21 28 18,
  r0 27 24 20 33 24,
  r2 27 27 17 0 0,
  r3 27 28 16 0 0,
  r3 27 29 15 30 22,
  r0 28 22 21 32 26,
  r0 29 22 20 35 28,
  r0 31 9 31 0 0,
  r0 31 10 30 0 0,
  r0 31 11 29 36 30,
  r0 31 12 28 0 0,
  r0 31 15 25 37 32,
  r0 31 16 24 0 0,
  r0 31 17 23 38 34,
  r0 31 18 22 0 0,
  r0 31 19 21 39 36,
  r0 31 20 20 0 0,
  r2 31 29 11 0 0]
theorem h71_1 : ScanLayer t3 sufficient3 l71_1 :=
  ScanLayer.of_check h72 h73 (by decide +kernel)

def l71 := l71_0 ++ l71_1
theorem h71 : ScanLayer t3 sufficient3 l71 := (ScanLayer.append h71_0 h71_1)

def l70_0 : List ScanRow := [
  r0 20 19 31 1 0,
  r0 22 28 20 5 5,
  r0 22 29 19 2 2,
  r0 22 30 18 7 6,
  r0 22 31 17 0 0,
  r2 23 25 22 0 0,
  r0 23 27 20 4 9,
  r3 23 29 18 6 0,
  r3 23 31 16 8 0,
  r2 24 24 22 11 13,
  r0 24 25 21 9 7,
  r0 24 26 20 13 15,
  r16 24 28 18 15 16,
  r16 24 29 17 10 11,
  r0 24 30 16 17 17,
  r0 24 31 15 0 0,
  r2 25 23 22 0 0,
  r0 25 25 20 12 19,
  r0 25 27 18 14 22,
  r16 25 29 16 16 25,
  r2 26 22 22 24 28,
  r0 26 23 21 19 18,
  r0 26 24 20 26 29,
  r31 26 25 19 20 20]
theorem h70_0 : ScanLayer t3 sufficient3 l70_0 :=
  ScanLayer.of_check h71 h72 (by decide +kernel)

def l70_1 : List ScanRow := [
  r31 26 26 18 0 0,
  r31 26 27 17 21 23,
  r2 26 27 17 22 0,
  r0 26 28 16 28 30,
  r0 26 29 15 23 26,
  r0 27 23 20 25 32,
  r3 27 27 16 27 0,
  r0 28 22 20 31 34,
  r2 29 19 22 0 0,
  r0 30 18 22 39 39,
  r1 30 19 21 0 0,
  r1 30 20 20 41 0,
  r0 31 9 30 32 0,
  r0 31 11 28 34 0,
  r0 31 15 24 36 0,
  r0 31 17 22 38 0,
  r0 31 19 20 40 0,
  r0 31 29 10 42 0]
theorem h70_1 : ScanLayer t3 sufficient3 l70_1 :=
  ScanLayer.of_check h71 h72 (by decide +kernel)

def l70 := l70_0 ++ l70_1
theorem h70 : ScanLayer t3 sufficient3 l70 := (ScanLayer.append h70_0 h70_1)

def l69_0 : List ScanRow := [
  r1 18 20 31 0 0,
  r0 19 19 31 0 0,
  r3 20 18 31 1 0,
  r0 22 28 19 3 6,
  r0 22 30 17 5 8,
  r2 23 24 22 10 0,
  r0 23 25 21 6 3,
  r0 23 26 20 12 9,
  r0 23 27 19 7 5,
  r3 23 28 18 0 0,
  r2 23 29 17 0 0,
  r3 23 29 17 8 7,
  r0 23 30 16 15 10,
  r3 23 31 15 9 0,
  r0 24 24 21 11 12,
  r16 24 28 17 14 16,
  r0 24 30 15 16 18,
  r2 25 22 22 21 0,
  r0 25 23 21 17 11,
  r0 25 24 20 23 19,
  r0 25 25 19 18 13,
  r16 25 26 18 25 20,
  r16 25 27 17 19 15,
  r0 25 28 16 28 22]
theorem h69_0 : ScanLayer t3 sufficient3 l69_0 :=
  ScanLayer.of_check h70 h71 (by decide +kernel)

def l69_1 : List ScanRow := [
  r16 25 29 15 20 17,
  r0 26 22 21 22 25,
  r31 26 24 19 24 0,
  r31 26 26 17 26 0,
  r2 26 26 17 27 27,
  r0 26 28 15 29 29,
  r0 27 22 20 32 30,
  r2 27 25 17 0 0,
  r3 27 26 16 0 0,
  r3 27 27 15 31 28,
  r2 29 18 22 34 0,
  r1 29 19 21 33 0,
  r4 29 20 20 36 0,
  r0 30 18 21 35 40,
  r1 30 20 19 0 0,
  r0 31 7 31 0 0,
  r0 31 8 30 0 0,
  r0 31 9 29 37 33,
  r0 31 10 28 0 0,
  r0 31 11 27 38 35,
  r0 31 15 23 39 37,
  r0 31 16 22 0 0,
  r0 31 17 21 40 39,
  r0 31 18 20 0 0]
theorem h69_1 : ScanLayer t3 sufficient3 l69_1 :=
  ScanLayer.of_check h70 h71 (by decide +kernel)

def l69_2 : List ScanRow := [
  r0 31 19 19 41 41,
  r0 31 20 18 0 0,
  r0 31 28 10 0 0]
theorem h69_2 : ScanLayer t3 sufficient3 l69_2 :=
  ScanLayer.of_check h70 h71 (by decide +kernel)

def l69 := l69_0 ++ l69_1 ++ l69_2
theorem h69 : ScanLayer t3 sufficient3 l69 := (ScanLayer.append (ScanLayer.append h69_0 h69_1) h69_2)

def l68_0 : List ScanRow := [
  r0 18 19 31 1 0,
  r3 20 17 31 3 0,
  r0 22 26 20 8 7,
  r0 22 27 19 4 2,
  r0 22 28 18 10 8,
  r0 22 29 17 5 4,
  r0 22 30 16 13 9,
  r0 22 31 15 0 0,
  r2 23 23 22 0 0,
  r0 23 25 20 7 11,
  r3 23 27 18 9 0,
  r3 23 29 16 11 0,
  r2 24 22 22 18 17,
  r0 24 23 21 15 10,
  r0 24 24 20 20 18,
  r16 24 26 18 22 19,
  r16 24 27 17 16 13,
  r16 24 28 16 24 20,
  r0 24 29 15 17 15,
  r0 25 23 20 19 22,
  r16 25 25 18 21 24,
  r16 25 27 16 23 27,
  r0 26 22 20 31 30,
  r31 26 23 19 27 23]
theorem h68_0 : ScanLayer t3 sufficient3 l68_0 :=
  ScanLayer.of_check h69 h70 (by decide +kernel)

def l68_1 : List ScanRow := [
  r31 26 24 18 0 0,
  r31 26 25 17 28 25,
  r2 26 25 17 29 0,
  r0 26 26 16 33 31,
  r0 26 27 15 30 28,
  r3 27 25 16 32 0,
  r2 27 31 10 0 0,
  r2 28 18 22 35 33,
  r1 28 19 21 0 0,
  r2 29 17 22 0 0,
  r2 29 19 20 0 0,
  r1 29 19 20 36 35,
  r2 29 29 10 0 0,
  r0 30 16 22 46 40,
  r0 30 17 21 38 34,
  r0 30 18 20 48 41,
  r0 30 19 19 39 36,
  r1 30 20 18 50 0,
  r0 30 28 10 51 42,
  r0 31 7 30 40 0,
  r0 31 9 28 42 0,
  r0 31 11 26 44 0,
  r0 31 15 22 45 0,
  r0 31 17 20 47 0]
theorem h68_1 : ScanLayer t3 sufficient3 l68_1 :=
  ScanLayer.of_check h69 h70 (by decide +kernel)

def l68_2 : List ScanRow := [
  r0 31 19 18 49 0]
theorem h68_2 : ScanLayer t3 sufficient3 l68_2 :=
  ScanLayer.of_check h69 h70 (by decide +kernel)

def l68 := l68_0 ++ l68_1 ++ l68_2
theorem h68 : ScanLayer t3 sufficient3 l68 := (ScanLayer.append (ScanLayer.append h68_0 h68_1) h68_2)

def l67_0 : List ScanRow := [
  r1 16 20 31 0 0,
  r0 17 19 31 0 0,
  r24 17 20 30 0 0,
  r0 18 18 31 1 2,
  r0 19 17 31 0 0,
  r0 22 26 19 4 9,
  r0 22 28 17 6 12,
  r0 22 30 15 8 14,
  r2 23 22 22 13 0,
  r0 23 23 21 9 6,
  r0 23 24 20 15 15,
  r0 23 25 19 10 8,
  r3 23 26 18 0 0,
  r2 23 27 17 0 0,
  r3 23 27 17 11 10,
  r3 23 28 16 0 0,
  r3 23 29 15 12 13,
  r0 24 22 21 14 19,
  r16 24 26 17 17 23,
  r16 24 28 15 19 25,
  r0 25 22 20 23 26,
  r0 25 23 19 20 20,
  r16 25 24 18 25 27,
  r16 25 25 17 21 22]
theorem h67_0 : ScanLayer t3 sufficient3 l67_0 :=
  ScanLayer.of_check h68 h69 (by decide +kernel)

def l67_1 : List ScanRow := [
  r0 25 26 16 28 29,
  r16 25 27 15 22 24,
  r25 26 22 19 24 0,
  r31 26 24 17 26 0,
  r2 26 24 17 27 32,
  r0 26 26 15 29 34,
  r2 27 18 22 32 0,
  r2 27 23 17 0 0,
  r3 27 24 16 0 0,
  r3 27 25 15 30 33,
  r0 27 31 9 31 0,
  r0 28 18 21 33 36,
  r2 29 16 22 38 0,
  r0 29 17 21 34 35,
  r0 29 18 20 40 38,
  r0 29 19 19 35 37,
  r1 29 20 18 42 39,
  r2 29 28 10 43 0,
  r33 30 10 27 0 0,
  r0 30 16 21 39 47,
  r0 30 18 19 41 49,
  r1 30 20 17 0 0,
  r0 31 7 29 44 41,
  r0 31 8 28 0 0]
theorem h67_1 : ScanLayer t3 sufficient3 l67_1 :=
  ScanLayer.of_check h68 h69 (by decide +kernel)

def l67_2 : List ScanRow := [
  r0 31 9 27 45 43,
  r0 31 10 26 0 0,
  r1 31 11 25 46 0,
  r0 31 15 21 47 46,
  r0 31 16 20 0 0,
  r0 31 17 19 48 48,
  r0 31 18 18 0 0,
  r0 31 19 17 49 50,
  r0 31 20 16 0 0,
  r2 31 25 11 0 0,
  r2 31 29 7 0 0]
theorem h67_2 : ScanLayer t3 sufficient3 l67_2 :=
  ScanLayer.of_check h68 h69 (by decide +kernel)

def l67 := l67_0 ++ l67_1 ++ l67_2
theorem h67 : ScanLayer t3 sufficient3 l67 := (ScanLayer.append (ScanLayer.append h67_0 h67_1) h67_2)

def l66_0 : List ScanRow := [
  r2 13 31 22 0 0,
  r0 14 31 21 0 0,
  r0 16 19 31 1 0,
  r0 17 19 30 2 1,
  r0 18 17 31 4 0,
  r0 19 17 30 5 2,
  r1 20 17 29 0 0,
  r2 22 22 22 9 9,
  r1 22 23 21 0 0,
  r0 22 24 20 11 10,
  r0 22 25 19 6 3,
  r0 22 26 18 13 11,
  r0 22 27 17 7 5,
  r0 22 28 16 16 12,
  r0 22 29 15 8 7,
  r0 23 23 20 10 14,
  r3 23 25 18 12 0,
  r3 23 27 16 14 0,
  r0 24 22 20 21 20,
  r16 24 24 18 23 21,
  r16 24 25 17 19 16,
  r16 24 26 16 25 22,
  r16 24 27 15 20 18,
  r16 25 23 18 22 24]
theorem h66_0 : ScanLayer t3 sufficient3 l66_0 :=
  ScanLayer.of_check h67 h68 (by decide +kernel)

def l66_1 : List ScanRow := [
  r16 25 25 16 24 27,
  r2 25 31 10 0 0,
  r3 26 20 20 0 0,
  r25 26 21 19 27 23,
  r25 26 22 18 0 0,
  r31 26 23 17 28 25,
  r2 26 23 17 29 0,
  r0 26 24 16 33 30,
  r0 26 25 15 30 28,
  r3 26 30 10 0 0,
  r0 26 31 9 0 0,
  r2 27 17 22 0 0,
  r3 27 23 16 32 0,
  r3 27 31 8 35 0,
  r2 28 16 22 37 34,
  r0 28 17 21 36 32,
  r0 28 18 20 39 36,
  r1 28 20 18 41 0,
  r2 28 28 10 42 37,
  r2 29 11 26 0 0,
  r0 29 17 20 38 39,
  r0 29 19 18 40 41,
  r0 30 10 26 50 46,
  r1 30 11 25 0 0]
theorem h66_1 : ScanLayer t3 sufficient3 l66_1 :=
  ScanLayer.of_check h67 h68 (by decide +kernel)

def l66_2 : List ScanRow := [
  r0 30 16 20 53 48,
  r0 30 17 19 45 40,
  r0 30 18 18 55 49,
  r0 30 19 17 46 42,
  r1 30 20 16 57 0,
  r0 31 7 28 47 0,
  r0 31 9 26 49 0,
  r1 31 11 24 51 0,
  r0 31 15 20 52 0,
  r0 31 17 18 54 0,
  r0 31 19 16 56 0,
  r0 31 25 10 58 0,
  r0 31 29 6 59 0]
theorem h66_2 : ScanLayer t3 sufficient3 l66_2 :=
  ScanLayer.of_check h67 h68 (by decide +kernel)

def l66 := l66_0 ++ l66_1 ++ l66_2
theorem h66 : ScanLayer t3 sufficient3 l66 := (ScanLayer.append (ScanLayer.append h66_0 h66_1) h66_2)

def l65_0 : List ScanRow := [
  r0 13 31 21 1 0,
  r0 16 18 31 3 2,
  r0 17 17 31 0 0,
  r24 17 18 30 0 0,
  r24 17 19 29 4 3,
  r24 17 20 28 0 0,
  r0 18 16 31 5 5,
  r3 19 16 30 0 0,
  r1 19 17 29 6 0,
  r2 21 22 22 8 0,
  r0 22 22 21 9 10,
  r0 22 24 19 11 12,
  r0 22 26 17 13 15,
  r0 22 28 15 15 17,
  r0 23 22 20 19 18,
  r0 23 23 19 16 11,
  r3 23 24 18 0 0,
  r2 23 25 17 0 0,
  r3 23 25 17 17 13,
  r3 23 26 16 0 0,
  r3 23 27 15 18 16,
  r16 24 24 17 21 24,
  r16 24 26 15 23 26,
  r16 25 22 18 29 27]
theorem h65_0 : ScanLayer t3 sufficient3 l65_0 :=
  ScanLayer.of_check h66 h67 (by decide +kernel)

def l65_1 : List ScanRow := [
  r16 25 23 17 24 23,
  r0 25 24 16 32 29,
  r16 25 25 15 25 25,
  r0 25 31 9 26 0,
  r25 26 20 19 28 0,
  r2 26 22 17 31 32,
  r25 26 22 17 30 0,
  r0 26 24 15 33 34,
  r0 26 30 9 35 35,
  r2 27 16 22 39 0,
  r0 27 17 21 36 31,
  r0 27 18 20 41 36,
  r2 27 21 17 0 0,
  r3 27 22 16 0 0,
  r3 27 23 15 37 33,
  r2 27 28 10 43 0,
  r2 27 29 9 0 0,
  r3 27 30 8 0 0,
  r3 27 31 7 38 0,
  r33 28 10 27 0 0,
  r0 28 16 21 40 38,
  r1 28 20 17 0 0,
  r33 29 10 26 47 43,
  r2 29 10 26 47 0]
theorem h65_1 : ScanLayer t3 sufficient3 l65_1 :=
  ScanLayer.of_check h66 h67 (by decide +kernel)

def l65_2 : List ScanRow := [
  r1 29 11 25 44 0,
  r0 29 16 20 49 44,
  r0 29 17 19 45 39,
  r0 29 18 18 51 45,
  r0 29 19 17 46 41,
  r1 29 20 16 53 46,
  r0 30 10 25 48 51,
  r0 30 16 19 50 54,
  r0 30 18 17 52 56,
  r1 30 20 15 0 0,
  r0 31 7 27 54 48,
  r0 31 8 26 0 0,
  r0 31 9 25 55 50,
  r0 31 10 24 0 0,
  r0 31 15 19 57 53,
  r0 31 16 18 0 0,
  r0 31 17 17 58 55,
  r0 31 18 16 0 0,
  r0 31 19 15 59 57,
  r0 31 20 14 0 0,
  r0 31 24 10 0 0,
  r0 31 28 6 0 0]
theorem h65_2 : ScanLayer t3 sufficient3 l65_2 :=
  ScanLayer.of_check h66 h67 (by decide +kernel)

def l65 := l65_0 ++ l65_1 ++ l65_2
theorem h65 : ScanLayer t3 sufficient3 l65 := (ScanLayer.append (ScanLayer.append h65_0 h65_1) h65_2)

def l64_0 : List ScanRow := [
  r2 11 31 22 0 0,
  r0 12 31 21 0 0,
  r0 13 31 20 1 2,
  r0 16 17 31 2 0,
  r0 17 17 30 3 5,
  r24 17 19 28 5 0,
  r0 18 15 31 7 0,
  r0 18 16 30 8 6,
  r1 18 17 29 0 0,
  r1 19 17 28 9 7,
  r1 20 17 27 0 0,
  r4 20 22 22 10 0,
  r2 21 21 22 0 0,
  r3 22 20 22 0 0,
  r0 22 21 21 11 8,
  r0 22 22 20 15 16,
  r0 22 23 19 12 10,
  r0 22 24 18 17 17,
  r0 22 25 17 13 12,
  r0 22 26 16 20 18,
  r0 22 27 15 14 14,
  r3 23 23 18 16 0,
  r3 23 25 16 18 0,
  r2 23 31 10 0 0]
theorem h64_0 : ScanLayer t3 sufficient3 l64_0 :=
  ScanLayer.of_check h65 h66 (by decide +kernel)

def l64_1 : List ScanRow := [
  r3 24 18 22 0 0,
  r1 24 19 21 0 0,
  r16 24 22 18 24 24,
  r16 24 23 17 22 20,
  r16 24 24 16 26 25,
  r16 24 25 15 23 22,
  r16 25 23 16 25 31,
  r0 25 31 8 28 35,
  r3 26 18 20 0 0,
  r25 26 19 19 29 27,
  r3 26 20 18 0 0,
  r2 26 21 17 30 0,
  r25 26 21 17 31 29,
  r0 26 22 16 38 37,
  r0 26 23 15 32 32,
  r3 26 28 10 0 0,
  r2 26 29 9 33 0,
  r3 26 29 9 33 34,
  r0 26 30 8 42 38,
  r0 26 31 7 0 0,
  r2 27 11 26 0 0,
  r2 27 15 22 0 0,
  r0 27 17 20 35 40,
  r3 27 21 16 37 0]
theorem h64_1 : ScanLayer t3 sufficient3 l64_1 :=
  ScanLayer.of_check h65 h66 (by decide +kernel)

def l64_2 : List ScanRow := [
  r2 27 27 10 0 0,
  r3 27 29 8 41 0,
  r2 27 31 6 0 0,
  r33 28 10 26 47 0,
  r2 28 10 26 48 44,
  r1 28 11 25 0 0,
  r0 28 15 21 45 39,
  r0 28 16 20 50 45,
  r1 28 17 19 0 0,
  r0 28 18 18 52 46,
  r0 28 19 17 46 42,
  r1 28 20 16 54 0,
  r1 29 11 24 49 48,
  r2 29 15 20 0 0,
  r0 29 17 18 51 50,
  r0 29 19 16 53 52,
  r2 29 25 10 0 0,
  r2 29 29 6 0 0,
  r0 30 10 24 62 56,
  r0 30 15 19 56 49,
  r0 30 16 18 64 58,
  r0 30 17 17 57 51,
  r0 30 18 16 66 59,
  r0 30 19 15 58 53]
theorem h64_2 : ScanLayer t3 sufficient3 l64_2 :=
  ScanLayer.of_check h65 h66 (by decide +kernel)

def l64_3 : List ScanRow := [
  r0 30 24 10 69 60,
  r0 30 28 6 70 61,
  r0 31 7 26 59 0,
  r0 31 9 24 61 0,
  r0 31 15 18 63 0,
  r0 31 17 16 65 0,
  r0 31 19 14 67 0]
theorem h64_3 : ScanLayer t3 sufficient3 l64_3 :=
  ScanLayer.of_check h65 h66 (by decide +kernel)

def l64 := l64_0 ++ l64_1 ++ l64_2 ++ l64_3
theorem h64 : ScanLayer t3 sufficient3 l64 := (ScanLayer.append (ScanLayer.append (ScanLayer.append h64_0 h64_1) h64_2) h64_3)

def l63_0 : List ScanRow := [
  r0 11 31 21 1 0,
  r0 13 31 19 3 0,
  r0 16 16 31 4 3,
  r0 17 15 31 0 0,
  r0 17 16 30 8 7,
  r24 17 17 29 5 4,
  r1 17 17 29 5 0,
  r24 17 18 28 0 0,
  r24 17 19 27 6 6,
  r24 17 20 26 0 0,
  r0 18 16 29 9 9,
  r3 19 16 28 0 0,
  r1 19 17 27 10 0,
  r3 20 16 27 11 0,
  r1 20 22 21 0 0,
  r2 21 20 22 14 0,
  r0 21 21 21 13 10,
  r22 22 10 31 0 0,
  r3 22 20 21 15 0,
  r0 22 22 19 17 16,
  r0 22 24 17 19 19,
  r0 22 26 15 21 21,
  r3 23 10 30 0 0,
  r2 23 18 22 25 0]
theorem h63_0 : ScanLayer t3 sufficient3 l63_0 :=
  ScanLayer.of_check h64 h65 (by decide +kernel)

def l63_1 : List ScanRow := [
  r3 23 22 18 0 0,
  r2 23 23 17 0 0,
  r3 23 23 17 22 17,
  r3 23 24 16 0 0,
  r3 23 25 15 23 20,
  r0 23 31 9 24 0,
  r3 24 18 21 26 0,
  r16 24 22 17 28 25,
  r16 24 24 15 30 27,
  r2 25 18 20 33 0,
  r2 25 21 17 0 0,
  r0 25 22 16 38 30,
  r16 25 23 15 31 26,
  r2 25 28 10 40 0,
  r2 25 29 9 0 0,
  r0 25 30 8 43 33,
  r0 25 31 7 32 0,
  r33 26 10 27 0 0,
  r25 26 18 19 34 0,
  r2 26 20 17 36 37,
  r25 26 20 17 37 0,
  r0 26 22 15 39 39,
  r2 26 28 9 41 41,
  r3 26 28 9 42 0]
theorem h63_1 : ScanLayer t3 sufficient3 l63_1 :=
  ScanLayer.of_check h64 h65 (by decide +kernel)

def l63_2 : List ScanRow := [
  r0 26 30 7 44 43,
  r33 27 10 26 52 44,
  r2 27 10 26 53 0,
  r1 27 11 25 45 0,
  r0 27 15 21 46 34,
  r0 27 16 20 56 45,
  r0 27 17 19 47 36,
  r3 27 18 18 0 0,
  r2 27 19 17 0 0,
  r1 27 20 16 60 46,
  r3 27 20 16 0 0,
  r3 27 21 15 48 38,
  r0 27 27 9 49 40,
  r3 27 28 8 0 0,
  r3 27 29 7 50 42,
  r0 27 31 5 51 0,
  r0 28 10 25 54 49,
  r0 28 16 19 57 51,
  r0 28 18 17 59 53,
  r1 28 20 15 0 0,
  r0 29 10 24 67 55,
  r0 29 15 19 62 50,
  r0 29 16 18 69 56,
  r0 29 17 17 63 52]
theorem h63_2 : ScanLayer t3 sufficient3 l63_2 :=
  ScanLayer.of_check h64 h65 (by decide +kernel)

def l63_3 : List ScanRow := [
  r0 29 18 16 71 57,
  r0 29 19 15 64 54,
  r2 29 24 10 73 0,
  r2 29 28 6 74 0,
  r1 30 10 23 0 0,
  r0 30 16 17 70 65,
  r0 30 18 15 72 67,
  r1 30 26 7 0 0,
  r0 31 1 31 0 0,
  r0 31 2 30 0 0,
  r0 31 7 25 75 60,
  r0 31 8 24 0 0,
  r0 31 9 23 76 62,
  r0 31 15 17 77 64,
  r0 31 16 16 0 0,
  r0 31 17 15 78 66,
  r0 31 19 13 79 68,
  r0 31 20 12 0 0,
  r2 31 25 7 0 0]
theorem h63_3 : ScanLayer t3 sufficient3 l63_3 :=
  ScanLayer.of_check h64 h65 (by decide +kernel)

def l63 := l63_0 ++ l63_1 ++ l63_2 ++ l63_3
theorem h63 : ScanLayer t3 sufficient3 l63 := (ScanLayer.append (ScanLayer.append (ScanLayer.append h63_0 h63_1) h63_2) h63_3)

def l62_0 : List ScanRow := [
  r0 11 31 20 1 2,
  r3 13 31 18 2 0,
  r0 16 15 31 3 0,
  r0 16 16 30 5 5,
  r1 16 17 29 0 0,
  r0 17 15 30 4 7,
  r24 17 17 28 6 0,
  r1 17 17 28 7 9,
  r24 17 19 26 9 0,
  r0 18 15 29 11 8,
  r0 18 16 28 12 10,
  r1 18 17 27 0 0,
  r2 19 17 26 0 0,
  r1 19 17 26 13 11,
  r3 20 16 26 0 0,
  r1 20 17 25 0 0,
  r2 20 20 22 16 13,
  r0 20 21 21 15 12,
  r0 21 21 20 17 15,
  r22 22 10 30 23 0,
  r3 22 20 20 0 0,
  r0 22 21 19 20 16,
  r0 22 22 18 25 22,
  r0 22 23 17 21 18]
theorem h62_0 : ScanLayer t3 sufficient3 l62_0 :=
  ScanLayer.of_check h63 h64 (by decide +kernel)

def l62_1 : List ScanRow := [
  r0 22 24 16 28 23,
  r0 22 25 15 22 20,
  r2 23 17 22 0 0,
  r3 23 23 16 26 0,
  r3 23 31 8 30 0,
  r3 24 16 22 0 0,
  r3 24 17 21 31 25,
  r3 24 18 20 0 0,
  r3 24 20 18 0 0,
  r16 24 21 17 32 27,
  r16 24 22 16 36 31,
  r16 24 23 15 33 29,
  r3 24 28 10 0 0,
  r0 24 30 8 40 32,
  r0 24 31 7 0 0,
  r2 25 11 26 0 0,
  r2 25 17 20 0 0,
  r0 25 21 16 35 36,
  r2 25 27 10 0 0,
  r0 25 29 8 39 41,
  r0 25 31 6 41 44,
  r33 26 10 26 50 0,
  r2 26 10 26 51 45,
  r1 26 11 25 0 0]
theorem h62_1 : ScanLayer t3 sufficient3 l62_1 :=
  ScanLayer.of_check h63 h64 (by decide +kernel)

def l62_2 : List ScanRow := [
  r0 26 16 20 54 47,
  r25 26 17 19 43 33,
  r3 26 18 18 0 0,
  r2 26 19 17 44 0,
  r25 26 19 17 45 35,
  r0 26 20 16 59 48,
  r0 26 21 15 46 38,
  r3 26 27 9 48 40,
  r0 26 28 8 62 50,
  r0 26 29 7 49 43,
  r31 26 30 6 0 0,
  r3 26 30 6 0 0,
  r0 26 31 5 0 0,
  r1 27 11 24 52 54,
  r0 27 15 20 53 55,
  r3 27 17 18 55 0,
  r0 27 19 16 57 59,
  r2 27 25 10 0 0,
  r3 27 27 8 61 0,
  r3 27 31 4 64 0,
  r0 28 10 24 69 61,
  r0 28 15 19 66 56,
  r0 28 16 18 71 63,
  r0 28 17 17 67 58]
theorem h62_2 : ScanLayer t3 sufficient3 l62_2 :=
  ScanLayer.of_check h63 h64 (by decide +kernel)

def l62_3 : List ScanRow := [
  r0 28 18 16 73 64,
  r0 28 19 15 68 60,
  r2 28 24 10 75 65,
  r2 28 28 6 76 66,
  r2 29 7 26 0 0,
  r2 29 9 24 0 0,
  r0 29 15 18 70 68,
  r0 29 17 16 72 70,
  r1 30 7 25 0 0,
  r0 30 8 24 84 76,
  r0 30 9 23 77 67,
  r0 30 15 17 78 69,
  r0 30 16 16 87 78,
  r0 30 17 15 79 71,
  r2 30 25 7 80 0,
  r0 31 1 30 81 0,
  r0 31 7 24 83 0,
  r0 31 15 16 86 0,
  r0 31 17 14 88 0,
  r0 31 19 12 89 0,
  r0 31 25 6 91 0]
theorem h62_3 : ScanLayer t3 sufficient3 l62_3 :=
  ScanLayer.of_check h63 h64 (by decide +kernel)

def l62 := l62_0 ++ l62_1 ++ l62_2 ++ l62_3
theorem h62 : ScanLayer t3 sufficient3 l62 := (ScanLayer.append (ScanLayer.append (ScanLayer.append h62_0 h62_1) h62_2) h62_3)

def l61_0 : List ScanRow := [
  r0 11 31 19 1 0,
  r3 13 31 17 2 0,
  r0 15 15 31 0 0,
  r0 15 16 30 4 3,
  r0 16 16 29 5 7,
  r0 17 15 29 6 5,
  r0 17 16 28 11 11,
  r24 17 17 27 7 8,
  r1 17 17 27 8 0,
  r24 17 18 26 0 0,
  r24 17 19 25 9 10,
  r24 17 20 24 0 0,
  r1 18 12 31 0 0,
  r0 18 16 27 12 13,
  r3 19 12 30 0 0,
  r0 19 16 26 15 14,
  r1 19 17 25 13 0,
  r2 19 20 22 17 0,
  r1 20 10 31 0 0,
  r3 20 16 25 16 0,
  r0 20 20 21 18 17,
  r22 21 10 30 20 18,
  r0 21 20 20 21 19,
  r22 22 10 29 0 0]
theorem h61_0 : ScanLayer t3 sufficient3 l61_0 :=
  ScanLayer.of_check h62 h63 (by decide +kernel)

def l61_1 : List ScanRow := [
  r3 22 20 19 22 0,
  r0 22 22 17 24 27,
  r0 22 24 15 26 29,
  r0 23 7 31 0 0,
  r3 23 10 28 0 0,
  r2 23 16 22 30 0,
  r0 23 17 21 27 24,
  r0 23 18 20 32 31,
  r2 23 21 17 0 0,
  r3 23 22 16 0 0,
  r3 23 23 15 28 28,
  r2 23 28 10 37 0,
  r2 23 29 9 0 0,
  r3 23 30 8 0 0,
  r3 23 31 7 29 0,
  r33 24 10 27 0 0,
  r3 24 16 21 31 0,
  r25 24 20 17 34 0,
  r16 24 22 15 36 37,
  r0 24 30 7 39 41,
  r33 25 10 26 46 42,
  r2 25 10 26 47 0,
  r1 25 11 25 40 0,
  r2 25 16 20 49 0]
theorem h61_1 : ScanLayer t3 sufficient3 l61_1 :=
  ScanLayer.of_check h62 h63 (by decide +kernel)

def l61_2 : List ScanRow := [
  r0 25 17 19 41 34,
  r16 25 18 18 51 43,
  r2 25 19 17 0 0,
  r0 25 20 16 54 44,
  r0 25 21 15 42 36,
  r0 25 27 9 43 38,
  r0 25 28 8 57 47,
  r0 25 29 7 44 40,
  r0 25 31 5 45 0,
  r0 26 10 25 48 52,
  r25 26 16 19 50 0,
  r2 26 18 17 52 57,
  r25 26 18 17 53 0,
  r0 26 20 15 55 60,
  r0 26 28 7 58 63,
  r0 26 30 5 61 64,
  r0 27 10 24 69 65,
  r0 27 15 19 63 54,
  r0 27 16 18 71 66,
  r3 27 17 17 64 56,
  r0 27 18 16 73 67,
  r0 27 19 15 65 58,
  r2 27 24 10 75 0,
  r3 27 27 7 67 62]
theorem h61_2 : ScanLayer t3 sufficient3 l61_2 :=
  ScanLayer.of_check h62 h63 (by decide +kernel)

def l61_3 : List ScanRow := [
  r2 27 28 6 76 0,
  r2 27 29 5 0 0,
  r3 27 30 4 0 0,
  r3 27 31 3 68 0,
  r1 28 10 23 0 0,
  r0 28 16 17 72 72,
  r0 28 18 15 74 74,
  r1 28 26 7 0 0,
  r1 29 7 25 77 0,
  r2 29 8 24 82 0,
  r0 29 9 23 78 69,
  r0 29 15 17 79 71,
  r0 29 16 16 85 78,
  r0 29 17 15 80 73,
  r2 29 25 7 0 0,
  r0 30 6 25 81 83,
  r0 30 8 23 83 85,
  r0 30 16 15 86 88,
  r2 30 24 7 87 91,
  r0 31 1 29 88 82,
  r0 31 2 28 0 0,
  r0 31 6 24 0 0,
  r0 31 7 23 89 84,
  r0 31 15 15 90 87]
theorem h61_3 : ScanLayer t3 sufficient3 l61_3 :=
  ScanLayer.of_check h62 h63 (by decide +kernel)

def l61_4 : List ScanRow := [
  r1 31 17 13 91 0,
  r0 31 19 11 92 90,
  r0 31 20 10 0 0,
  r0 31 24 6 0 0]
theorem h61_4 : ScanLayer t3 sufficient3 l61_4 :=
  ScanLayer.of_check h62 h63 (by decide +kernel)

def l61 := l61_0 ++ l61_1 ++ l61_2 ++ l61_3 ++ l61_4
theorem h61 : ScanLayer t3 sufficient3 l61 := (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append h61_0 h61_1) h61_2) h61_3) h61_4)

def l60_0 : List ScanRow := [
  r2 7 31 22 0 0,
  r0 8 31 21 0 0,
  r3 11 31 18 1 0,
  r3 13 31 16 2 0,
  r0 15 15 30 3 3,
  r0 16 15 29 5 4,
  r0 16 16 28 7 8,
  r1 16 17 27 0 0,
  r0 17 15 28 6 10,
  r24 17 17 26 8 0,
  r1 17 17 26 9 12,
  r24 17 19 24 11 0,
  r0 18 11 31 13 0,
  r1 18 12 30 15 0,
  r0 18 15 27 14 11,
  r0 18 16 26 16 14,
  r1 18 17 25 0 0,
  r2 19 17 24 0 0,
  r1 19 17 24 17 16,
  r2 19 19 22 0 0,
  r0 20 9 31 19 0,
  r22 20 10 30 22 0,
  r3 20 16 24 0 0,
  r1 20 17 23 0 0]
theorem h60_0 : ScanLayer t3 sufficient3 l60_0 :=
  ScanLayer.of_check h61 h62 (by decide +kernel)

def l60_1 : List ScanRow := [
  r3 20 18 22 0 0,
  r0 20 19 21 21 17,
  r0 20 20 20 23 19,
  r22 22 10 28 29 0,
  r3 22 18 20 0 0,
  r3 22 19 19 25 21,
  r3 22 20 18 0 0,
  r0 22 21 17 26 23,
  r0 22 22 16 34 28,
  r0 22 23 15 27 25,
  r0 22 30 8 38 29,
  r0 22 31 7 0 0,
  r3 23 7 30 28 0,
  r2 23 11 26 0 0,
  r2 23 15 22 0 0,
  r0 23 17 20 31 31,
  r3 23 21 16 33 0,
  r2 23 27 10 0 0,
  r3 23 29 8 37 0,
  r2 23 31 6 0 0,
  r33 24 10 26 45 0,
  r2 24 10 26 46 40,
  r1 24 11 25 0 0,
  r3 24 15 21 41 30]
theorem h60_1 : ScanLayer t3 sufficient3 l60_1 :=
  ScanLayer.of_check h61 h62 (by decide +kernel)

def l60_2 : List ScanRow := [
  r2 24 16 20 48 41,
  r3 24 16 20 0 0,
  r1 24 17 19 0 0,
  r3 24 18 18 0 0,
  r25 24 19 17 42 33,
  r0 24 20 16 52 42,
  r16 24 21 15 43 35,
  r0 24 28 8 55 44,
  r0 24 29 7 44 38,
  r1 25 11 24 47 48,
  r2 25 15 20 0 0,
  r16 25 17 18 49 50,
  r0 25 19 16 51 52,
  r2 25 25 10 0 0,
  r0 25 27 8 54 56,
  r0 25 31 4 57 61,
  r0 26 10 24 65 62,
  r25 26 15 19 59 49,
  r0 26 16 18 67 64,
  r25 26 17 17 61 51,
  r0 26 18 16 69 65,
  r0 26 19 15 62 54,
  r2 26 24 10 71 66,
  r0 26 27 7 63 57]
theorem h60_2 : ScanLayer t3 sufficient3 l60_2 :=
  ScanLayer.of_check h61 h62 (by decide +kernel)

def l60_3 : List ScanRow := [
  r31 26 28 6 0 0,
  r3 26 28 6 0 0,
  r31 26 29 5 64 59,
  r2 26 29 5 64 0,
  r3 26 29 5 64 60,
  r0 26 30 4 75 68,
  r0 26 31 3 0 0,
  r2 27 7 26 0 0,
  r2 27 9 24 0 0,
  r0 27 15 18 66 70,
  r3 27 17 16 68 0,
  r2 27 27 6 0 0,
  r3 27 29 4 74 0,
  r3 27 31 2 76 0,
  r1 28 7 25 0 0,
  r2 28 8 24 82 78,
  r0 28 9 23 77 69,
  r0 28 15 17 78 71,
  r0 28 16 16 85 80,
  r0 28 17 15 79 73,
  r2 28 25 7 80 0,
  r2 29 7 24 0 0,
  r1 29 7 24 81 81,
  r0 29 15 16 84 84]
theorem h60_3 : ScanLayer t3 sufficient3 l60_3 :=
  ScanLayer.of_check h61 h62 (by decide +kernel)

def l60_4 : List ScanRow := [
  r0 29 25 6 87 87,
  r0 30 6 24 94 89,
  r0 30 7 23 89 82,
  r0 30 15 15 90 85,
  r0 30 24 6 100 93,
  r0 31 1 28 92 0,
  r0 31 7 22 95 0,
  r0 31 15 14 96 0,
  r1 31 17 12 97 0,
  r0 31 19 10 98 0]
theorem h60_4 : ScanLayer t3 sufficient3 l60_4 :=
  ScanLayer.of_check h61 h62 (by decide +kernel)

def l60 := l60_0 ++ l60_1 ++ l60_2 ++ l60_3 ++ l60_4
theorem h60 : ScanLayer t3 sufficient3 l60 := (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append h60_0 h60_1) h60_2) h60_3) h60_4)

def l59_0 : List ScanRow := [
  r0 7 31 21 1 0,
  r3 11 31 17 3 0,
  r2 13 29 17 0 0,
  r3 13 30 16 0 0,
  r3 13 31 15 4 0,
  r0 15 15 29 5 4,
  r0 15 16 28 7 5,
  r1 16 12 31 0 0,
  r0 16 16 27 8 9,
  r0 17 11 31 0 0,
  r1 17 12 30 14 13,
  r0 17 15 27 9 7,
  r0 17 16 26 16 14,
  r24 17 17 25 10 10,
  r1 17 17 25 11 0,
  r24 17 18 24 0 0,
  r24 17 19 23 12 12,
  r19 17 20 22 0 0,
  r1 18 10 31 0 0,
  r1 18 12 29 0 0,
  r0 18 16 25 17 17,
  r0 19 9 31 0 0,
  r22 19 10 30 22 19,
  r3 19 10 30 0 0]
theorem h59_0 : ScanLayer t3 sufficient3 l59_0 :=
  ScanLayer.of_check h60 h61 (by decide +kernel)

def l59_1 : List ScanRow := [
  r3 19 12 28 0 0,
  r0 19 16 24 23 20,
  r1 19 17 23 18 0,
  r2 19 18 22 25 0,
  r0 19 19 21 20 18,
  r0 19 20 20 27 21,
  r1 20 10 29 0 0,
  r3 20 16 23 24 0,
  r3 20 18 21 26 0,
  r22 21 10 28 28 24,
  r2 21 18 20 29 0,
  r2 21 21 17 0 0,
  r0 21 22 16 33 26,
  r22 22 10 27 0 0,
  r3 22 18 19 30 0,
  r2 22 20 17 32 33,
  r3 22 20 17 32 0,
  r0 22 22 15 34 35,
  r0 22 30 7 36 39,
  r10 23 7 29 37 0,
  r33 23 10 26 45 40,
  r2 23 10 26 46 0,
  r1 23 11 25 38 0,
  r0 23 15 21 39 30]
theorem h59_1 : ScanLayer t3 sufficient3 l59_1 :=
  ScanLayer.of_check h60 h61 (by decide +kernel)

def l59_2 : List ScanRow := [
  r0 23 16 20 50 41,
  r0 23 17 19 40 32,
  r3 23 18 18 0 0,
  r2 23 19 17 0 0,
  r3 23 20 16 0 0,
  r3 23 21 15 41 34,
  r0 23 27 9 42 36,
  r3 23 28 8 0 0,
  r3 23 29 7 43 38,
  r0 23 31 5 44 0,
  r0 24 10 25 47 47,
  r0 24 16 19 51 49,
  r25 24 18 17 53 0,
  r16 24 20 15 55 53,
  r0 24 28 7 57 56,
  r0 25 10 24 65 58,
  r0 25 15 19 59 48,
  r16 25 16 18 67 59,
  r16 25 17 17 60 50,
  r0 25 18 16 69 60,
  r0 25 19 15 61 52,
  r2 25 24 10 71 0,
  r0 25 27 7 63 55,
  r0 25 28 6 74 63]
theorem h59_2 : ScanLayer t3 sufficient3 l59_2 :=
  ScanLayer.of_check h60 h61 (by decide +kernel)

def l59_3 : List ScanRow := [
  r2 25 29 5 0 0,
  r0 25 30 4 78 64,
  r0 25 31 3 64 0,
  r22 26 10 23 0 0,
  r25 26 16 17 68 0,
  r0 26 18 15 70 70,
  r0 26 26 7 72 72,
  r31 26 28 5 75 0,
  r2 26 28 5 76 74,
  r3 26 28 5 77 0,
  r0 26 30 3 79 76,
  r1 27 7 25 80 0,
  r2 27 8 24 88 0,
  r0 27 9 23 81 65,
  r0 27 15 17 82 67,
  r0 27 16 16 91 78,
  r3 27 17 15 83 69,
  r2 27 25 7 0 0,
  r0 27 27 5 84 73,
  r3 27 28 4 0 0,
  r3 27 29 3 85 75,
  r3 27 30 2 0 0,
  r3 27 31 1 86 0,
  r0 28 6 25 87 81]
theorem h59_3 : ScanLayer t3 sufficient3 l59_3 :=
  ScanLayer.of_check h60 h61 (by decide +kernel)

def l59_4 : List ScanRow := [
  r0 28 8 23 89 83,
  r0 28 16 15 92 86,
  r2 28 24 7 93 87,
  r0 29 6 24 98 88,
  r0 29 7 23 94 82,
  r0 29 15 15 96 85,
  r0 29 24 6 101 91,
  r0 30 6 23 99 95,
  r0 30 14 15 100 96,
  r0 31 1 27 102 93,
  r0 31 2 26 0 0,
  r0 31 6 22 0 0,
  r1 31 7 21 103 0,
  r2 31 13 15 0 0,
  r0 31 14 14 0 0,
  r1 31 15 13 104 0,
  r1 31 17 11 105 0,
  r0 31 19 9 106 99,
  r0 31 20 8 0 0]
theorem h59_4 : ScanLayer t3 sufficient3 l59_4 :=
  ScanLayer.of_check h60 h61 (by decide +kernel)

def l59 := l59_0 ++ l59_1 ++ l59_2 ++ l59_3 ++ l59_4
theorem h59 : ScanLayer t3 sufficient3 l59 := (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append h59_0 h59_1) h59_2) h59_3) h59_4)

def l58_0 : List ScanRow := [
  r0 7 31 20 1 2,
  r27 10 30 18 0 0,
  r0 10 31 17 0 0,
  r3 11 31 16 2 0,
  r0 12 30 16 4 4,
  r0 12 31 15 0 0,
  r3 13 29 16 3 0,
  r0 15 15 28 6 6,
  r0 16 11 31 8 0,
  r1 16 12 30 11 0,
  r0 16 15 27 9 7,
  r0 16 16 26 13 11,
  r1 16 17 25 0 0,
  r0 17 11 30 10 13,
  r0 17 15 26 12 15,
  r24 17 17 24 14 0,
  r1 17 17 24 15 17,
  r19 17 19 22 17 0,
  r0 18 9 31 19 0,
  r1 18 10 30 24 0,
  r0 18 11 29 20 14,
  r1 18 12 28 25 0,
  r0 18 15 25 21 16,
  r0 18 16 24 26 19]
theorem h58_0 : ScanLayer t3 sufficient3 l58_0 :=
  ScanLayer.of_check h59 h60 (by decide +kernel)

def l58_1 : List ScanRow := [
  r1 18 17 23 0 0,
  r0 19 9 30 22 21,
  r2 19 17 22 0 0,
  r1 19 17 22 27 24,
  r0 19 19 20 29 26,
  r18 20 9 29 31 22,
  r22 20 10 28 34 0,
  r3 20 16 22 0 0,
  r1 20 17 21 0 0,
  r3 20 17 21 33 25,
  r3 20 18 20 0 0,
  r1 20 22 16 37 0,
  r2 21 11 26 0 0,
  r2 21 17 20 0 0,
  r0 21 21 16 36 32,
  r1 22 7 29 0 0,
  r2 22 10 26 46 38,
  r22 22 10 26 45 0,
  r1 22 11 25 0 0,
  r0 22 16 20 49 40,
  r3 22 17 19 39 29,
  r3 22 18 18 0 0,
  r2 22 19 17 40 0,
  r3 22 19 17 41 31]
theorem h58_1 : ScanLayer t3 sufficient3 l58_1 :=
  ScanLayer.of_check h59 h60 (by decide +kernel)

def l58_2 : List ScanRow := [
  r0 22 20 16 53 41,
  r0 22 21 15 42 33,
  r0 22 28 8 56 43,
  r0 22 29 7 43 35,
  r10 23 7 28 44 0,
  r1 23 11 24 47 47,
  r0 23 15 20 48 48,
  r3 23 17 18 50 0,
  r3 23 19 16 52 0,
  r3 23 27 8 55 0,
  r3 23 31 4 58 0,
  r0 24 10 24 64 58,
  r0 24 15 19 60 49,
  r3 24 16 18 0 0,
  r25 24 17 17 61 52,
  r0 24 18 16 68 61,
  r16 24 19 15 62 54,
  r2 24 24 10 70 62,
  r0 24 27 7 63 56,
  r3 24 28 6 0 0,
  r2 25 7 26 0 0,
  r2 25 9 24 0 0,
  r16 25 15 18 65 66,
  r16 25 17 16 67 68]
theorem h58_2 : ScanLayer t3 sufficient3 l58_2 :=
  ScanLayer.of_check h59 h60 (by decide +kernel)

def l58_3 : List ScanRow := [
  r0 25 27 6 71 72,
  r0 25 29 4 73 76,
  r0 25 31 2 75 79,
  r1 26 7 25 0 0,
  r2 26 8 24 85 81,
  r18 26 9 23 76 65,
  r25 26 15 17 77 67,
  r0 26 16 16 88 83,
  r0 26 17 15 78 69,
  r2 26 25 7 79 0,
  r31 26 26 6 0 0,
  r31 26 27 5 80 73,
  r3 26 27 5 82 74,
  r0 26 28 4 92 85,
  r0 26 29 3 83 78,
  r0 26 30 2 94 86,
  r0 26 31 1 0 0,
  r2 27 7 24 0 0,
  r1 27 7 24 84 87,
  r0 27 15 16 87 90,
  r0 27 25 6 90 93,
  r3 27 27 4 91 0,
  r3 27 29 2 93 0,
  r0 28 6 24 100 95]
theorem h58_3 : ScanLayer t3 sufficient3 l58_3 :=
  ScanLayer.of_check h59 h60 (by decide +kernel)

def l58_4 : List ScanRow := [
  r0 28 7 23 97 88,
  r0 28 15 15 98 91,
  r0 28 24 6 103 97,
  r0 29 7 22 101 99,
  r0 29 15 14 102 100,
  r0 30 6 22 108 103,
  r1 30 7 21 0 0,
  r2 30 13 15 105 0,
  r0 30 14 14 111 104,
  r0 31 1 26 106 0,
  r1 31 7 20 109 0,
  r0 31 13 14 110 0,
  r1 31 15 12 112 0,
  r1 31 17 10 113 0,
  r0 31 19 8 114 0]
theorem h58_4 : ScanLayer t3 sufficient3 l58_4 :=
  ScanLayer.of_check h59 h60 (by decide +kernel)

def l58 := l58_0 ++ l58_1 ++ l58_2 ++ l58_3 ++ l58_4
theorem h58 : ScanLayer t3 sufficient3 l58 := (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append h58_0 h58_1) h58_2) h58_3) h58_4)

def l57_0 : List ScanRow := [
  r0 7 31 19 1 0,
  r0 10 30 17 3 2,
  r2 11 29 17 0 0,
  r3 11 30 16 0 0,
  r3 11 31 15 4 0,
  r0 12 30 15 6 5,
  r2 13 27 17 0 0,
  r3 13 28 16 0 0,
  r3 13 29 15 7 4,
  r0 15 11 31 0 0,
  r1 15 12 30 10 8,
  r0 15 15 27 8 7,
  r0 15 16 26 12 9,
  r0 16 10 31 9 10,
  r1 16 12 29 0 0,
  r0 16 16 25 13 15,
  r0 17 9 31 0 0,
  r1 17 10 30 20 19,
  r0 17 11 29 14 11,
  r1 17 12 28 22 20,
  r0 17 15 25 15 13,
  r0 17 16 24 24 21,
  r24 17 17 23 16 16,
  r1 17 17 23 17 0]
theorem h57_0 : ScanLayer t3 sufficient3 l57_0 :=
  ScanLayer.of_check h58 h59 (by decide +kernel)

def l57_1 : List ScanRow := [
  r19 17 18 22 0 0,
  r19 17 19 21 18 18,
  r3 17 20 20 0 0,
  r0 18 8 31 19 22,
  r1 18 10 29 0 0,
  r1 18 12 27 0 0,
  r0 18 16 23 25 27,
  r3 19 8 30 0 0,
  r18 19 9 29 26 23,
  r1 19 9 29 26 0,
  r3 19 9 29 26 24,
  r22 19 10 28 31 31,
  r3 19 10 28 0 0,
  r0 19 16 22 32 32,
  r0 19 17 21 27 28,
  r0 19 18 20 35 33,
  r0 19 19 19 29 30,
  r3 19 20 18 0 0,
  r1 20 10 27 0 0,
  r3 20 16 21 33 0,
  r1 20 22 15 0 0,
  r2 21 10 26 41 0,
  r22 21 10 26 42 38,
  r1 21 11 25 37 0]
theorem h57_1 : ScanLayer t3 sufficient3 l57_1 :=
  ScanLayer.of_check h58 h59 (by decide +kernel)

def l57_2 : List ScanRow := [
  r2 21 16 20 44 0,
  r0 21 17 19 38 35,
  r0 21 18 18 46 39,
  r2 21 19 17 0 0,
  r0 21 20 16 49 40,
  r0 21 21 15 39 37,
  r0 22 6 29 40 44,
  r0 22 10 25 43 47,
  r3 22 16 19 45 0,
  r2 22 18 17 47 52,
  r3 22 18 17 48 0,
  r0 22 20 15 50 54,
  r0 22 28 7 52 57,
  r3 23 6 28 0 0,
  r0 23 10 24 60 59,
  r0 23 15 19 55 49,
  r0 23 16 18 62 60,
  r3 23 17 17 56 51,
  r3 23 18 16 0 0,
  r3 23 19 15 57 53,
  r2 23 24 10 66 0,
  r2 23 25 9 0 0,
  r3 23 26 8 0 0,
  r3 23 27 7 58 56]
theorem h57_2 : ScanLayer t3 sufficient3 l57_2 :=
  ScanLayer.of_check h58 h59 (by decide +kernel)

def l57_3 : List ScanRow := [
  r0 23 28 6 68 63,
  r2 23 29 5 0 0,
  r3 23 30 4 0 0,
  r3 23 31 3 59 0,
  r22 24 10 23 0 0,
  r25 24 16 17 63 0,
  r16 24 18 15 65 69,
  r0 24 26 7 67 71,
  r1 25 7 25 69 0,
  r2 25 8 24 77 0,
  r0 25 9 23 70 64,
  r16 25 15 17 71 66,
  r16 25 16 16 80 77,
  r16 25 17 15 72 68,
  r2 25 25 7 0 0,
  r0 25 27 5 73 72,
  r0 25 28 4 86 81,
  r0 25 29 3 74 74,
  r0 25 30 2 88 83,
  r0 25 31 1 75 0,
  r0 26 6 25 76 84,
  r18 26 8 23 78 86,
  r0 26 16 15 81 89,
  r2 26 24 7 82 90]
theorem h57_3 : ScanLayer t3 sufficient3 l57_3 :=
  ScanLayer.of_check h58 h59 (by decide +kernel)

def l57_4 : List ScanRow := [
  r31 26 26 5 84 0,
  r0 26 28 3 87 93,
  r0 26 30 1 89 95,
  r0 27 6 24 96 96,
  r0 27 7 23 90 85,
  r0 27 15 15 92 88,
  r0 27 24 6 99 99,
  r2 27 25 5 0 0,
  r3 27 26 4 0 0,
  r3 27 27 3 94 92,
  r3 27 28 2 0 0,
  r3 27 29 1 95 94,
  r0 28 6 23 97 101,
  r0 28 14 15 98 102,
  r0 29 6 22 102 104,
  r1 29 7 21 100 0,
  r2 29 13 15 0 0,
  r0 29 14 14 105 105,
  r0 30 6 21 103 109,
  r2 30 12 15 104 110,
  r1 30 14 13 0 0,
  r0 31 1 25 106 107,
  r0 31 2 24 0 0,
  r0 31 6 20 0 0]
theorem h57_4 : ScanLayer t3 sufficient3 l57_4 :=
  ScanLayer.of_check h58 h59 (by decide +kernel)

def l57_5 : List ScanRow := [
  r2 31 11 15 0 0,
  r0 31 12 14 0 0,
  r0 31 13 13 108 111,
  r0 31 14 12 0 0,
  r1 31 15 11 109 0,
  r1 31 17 9 110 0,
  r0 31 19 7 111 115,
  r0 31 20 6 0 0]
theorem h57_5 : ScanLayer t3 sufficient3 l57_5 :=
  ScanLayer.of_check h58 h59 (by decide +kernel)

def l57 := l57_0 ++ l57_1 ++ l57_2 ++ l57_3 ++ l57_4 ++ l57_5
theorem h57 : ScanLayer t3 sufficient3 l57 := (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append h57_0 h57_1) h57_2) h57_3) h57_4) h57_5)

def l56_0 : List ScanRow := [
  r3 7 31 18 1 0,
  r27 10 28 18 0 0,
  r27 10 29 17 2 2,
  r0 10 30 16 4 4,
  r0 10 31 15 0 0,
  r3 11 29 16 3 0,
  r0 12 28 16 8 7,
  r0 12 29 15 6 5,
  r3 13 27 16 7 0,
  r0 15 11 30 10 9,
  r0 15 15 26 12 11,
  r0 16 9 31 14 0,
  r0 16 11 29 15 10,
  r1 16 12 28 20 0,
  r0 16 15 25 16 12,
  r0 16 16 24 22 17,
  r1 16 17 23 0 0,
  r0 17 9 30 17 19,
  r0 17 11 28 19 21,
  r0 17 15 24 21 23,
  r1 17 17 22 24 25,
  r19 17 17 22 23 0,
  r19 17 19 20 26 0,
  r0 18 7 31 28 0]
theorem h56_0 : ScanLayer t3 sufficient3 l56_0 :=
  ScanLayer.of_check h57 h58 (by decide +kernel)

def l56_1 : List ScanRow := [
  r0 18 8 30 32 26,
  r0 18 9 29 29 20,
  r1 18 10 28 37 0,
  r0 18 11 27 30 22,
  r0 18 15 23 31 24,
  r0 18 16 22 38 28,
  r1 18 17 21 0 0,
  r1 18 20 18 42 0,
  r18 19 9 28 33 30,
  r3 19 9 28 35 0,
  r2 19 11 26 0 0,
  r0 19 17 20 39 34,
  r3 19 19 18 41 0,
  r18 20 9 27 43 31,
  r2 20 10 26 46 37,
  r22 20 10 26 47 0,
  r1 20 11 25 0 0,
  r3 20 16 20 0 0,
  r0 20 20 16 53 39,
  r0 20 21 15 45 36,
  r1 21 11 24 48 43,
  r2 21 15 20 0 0,
  r0 21 17 18 50 45,
  r0 21 19 16 52 47]
theorem h56_1 : ScanLayer t3 sufficient3 l56_1 :=
  ScanLayer.of_check h57 h58 (by decide +kernel)

def l56_2 : List ScanRow := [
  r0 22 6 28 62 53,
  r0 22 10 24 63 54,
  r3 22 15 19 57 44,
  r0 22 16 18 65 56,
  r3 22 17 17 59 46,
  r0 22 18 16 67 57,
  r0 22 19 15 60 49,
  r0 22 26 8 71 58,
  r0 22 27 7 61 51,
  r2 23 7 26 0 0,
  r2 23 9 24 0 0,
  r0 23 15 18 64 61,
  r3 23 17 16 66 0,
  r2 23 23 10 0 0,
  r3 23 25 8 70 0,
  r2 23 27 6 0 0,
  r3 23 29 4 74 0,
  r3 23 31 2 76 0,
  r1 24 7 25 0 0,
  r2 24 8 24 82 70,
  r18 24 9 23 77 60,
  r25 24 15 17 78 62,
  r16 24 16 16 85 72,
  r3 24 16 16 0 0]
theorem h56_2 : ScanLayer t3 sufficient3 l56_2 :=
  ScanLayer.of_check h57 h58 (by decide +kernel)

def l56_3 : List ScanRow := [
  r16 24 17 15 79 64,
  r2 24 25 7 80 0,
  r0 24 30 2 91 75,
  r0 24 31 1 0 0,
  r2 25 7 24 0 0,
  r1 25 7 24 81 76,
  r16 25 15 16 84 79,
  r0 25 25 6 87 82,
  r0 25 27 4 88 85,
  r0 25 29 2 90 87,
  r0 26 6 24 100 91,
  r18 26 7 23 94 77,
  r0 26 15 15 95 80,
  r0 26 24 6 103 93,
  r31 26 25 5 97 83,
  r0 26 26 4 105 94,
  r0 26 27 3 98 86,
  r0 26 28 2 107 95,
  r0 26 29 1 99 88,
  r0 27 7 22 101 97,
  r0 27 15 14 102 98,
  r2 27 23 6 0 0,
  r3 27 25 4 104 0,
  r3 27 27 2 106 0]
theorem h56_3 : ScanLayer t3 sufficient3 l56_3 :=
  ScanLayer.of_check h57 h58 (by decide +kernel)

def l56_4 : List ScanRow := [
  r0 28 6 22 111 100,
  r1 28 7 21 0 0,
  r2 28 13 15 110 0,
  r0 28 14 14 114 101,
  r1 29 7 20 112 103,
  r0 29 13 14 113 104,
  r2 29 15 12 0 0,
  r0 30 6 20 120 107,
  r2 30 11 15 116 0,
  r0 30 12 14 122 108,
  r0 30 13 13 117 105,
  r0 30 14 12 124 109,
  r1 30 20 6 128 0,
  r0 31 1 24 118 0,
  r0 31 11 14 121 0,
  r0 31 13 12 123 0,
  r1 31 15 10 125 0,
  r1 31 17 8 126 0,
  r0 31 19 6 127 0]
theorem h56_4 : ScanLayer t3 sufficient3 l56_4 :=
  ScanLayer.of_check h57 h58 (by decide +kernel)

def l56 := l56_0 ++ l56_1 ++ l56_2 ++ l56_3 ++ l56_4
theorem h56 : ScanLayer t3 sufficient3 l56 := (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append h56_0 h56_1) h56_2) h56_3) h56_4)

def l55_0 : List ScanRow := [
  r3 7 31 17 1 0,
  r27 10 28 17 3 0,
  r0 10 30 15 5 5,
  r2 11 27 17 0 0,
  r3 11 28 16 0 0,
  r3 11 29 15 6 4,
  r0 12 28 15 8 9,
  r2 13 25 17 0 0,
  r3 13 26 16 0 0,
  r3 13 27 15 9 8,
  r0 15 11 29 10 11,
  r1 15 12 28 14 15,
  r0 15 15 25 11 13,
  r0 15 16 24 16 16,
  r0 16 8 31 12 17,
  r1 16 12 27 0 0,
  r0 16 16 23 17 24,
  r0 17 7 31 0 0,
  r0 17 8 30 25 28,
  r0 17 9 29 18 18,
  r1 17 10 28 27 29,
  r0 17 11 27 19 20,
  r0 17 15 23 20 22,
  r0 17 16 22 30 31]
theorem h55_0 : ScanLayer t3 sufficient3 l55_0 :=
  ScanLayer.of_check h56 h57 (by decide +kernel)

def l55_1 : List ScanRow := [
  r1 17 17 21 21 0,
  r19 17 17 21 22 25,
  r3 17 18 20 0 0,
  r19 17 19 19 23 27,
  r3 17 20 18 0 0,
  r1 18 6 31 0 0,
  r0 18 8 29 26 34,
  r1 18 10 27 0 0,
  r0 18 16 21 31 39,
  r1 18 20 17 0 0,
  r0 19 5 31 0 0,
  r3 19 6 30 0 0,
  r3 19 8 28 0 0,
  r18 19 9 27 33 36,
  r3 19 9 27 34 37,
  r2 19 10 26 39 0,
  r22 19 10 26 40 43,
  r1 19 11 25 35 0,
  r0 19 16 20 42 44,
  r0 19 17 19 36 40,
  r3 19 18 18 0 0,
  r3 19 19 17 37 42,
  r3 19 20 16 0 0,
  r32 20 8 27 38 0]
theorem h55_1 : ScanLayer t3 sufficient3 l55_1 :=
  ScanLayer.of_check h56 h57 (by decide +kernel)

def l55_2 : List ScanRow := [
  r0 20 10 25 41 48,
  r0 20 20 15 44 54,
  r0 21 6 28 49 55,
  r0 21 10 24 50 56,
  r0 21 15 19 46 49,
  r0 21 16 18 52 57,
  r0 21 17 17 47 51,
  r0 21 18 16 54 58,
  r0 21 19 15 48 53,
  r22 22 10 23 0 0,
  r3 22 16 17 53 0,
  r0 22 18 15 55 68,
  r0 22 26 7 57 72,
  r1 23 7 25 58 0,
  r2 23 8 24 68 0,
  r0 23 9 23 59 63,
  r0 23 15 17 60 65,
  r16 23 16 16 72 78,
  r3 23 16 16 0 0,
  r3 23 17 15 61 67,
  r0 23 23 9 62 69,
  r3 23 24 8 0 0,
  r2 23 25 7 0 0,
  r3 23 25 7 63 71]
theorem h55_2 : ScanLayer t3 sufficient3 l55_2 :=
  ScanLayer.of_check h56 h57 (by decide +kernel)

def l55_3 : List ScanRow := [
  r0 23 27 5 64 73,
  r3 23 28 4 0 0,
  r3 23 29 3 65 75,
  r3 23 30 2 0 0,
  r3 23 31 1 66 0,
  r0 24 6 25 67 81,
  r18 24 8 23 69 83,
  r16 24 16 15 73 86,
  r2 24 24 7 74 87,
  r0 24 30 1 76 92,
  r0 25 6 24 83 93,
  r0 25 7 23 77 82,
  r16 25 15 15 79 85,
  r0 25 24 6 86 96,
  r2 25 25 5 0 0,
  r16 25 26 4 88 97,
  r0 25 27 3 81 89,
  r0 25 28 2 90 98,
  r0 25 29 1 82 91,
  r18 26 6 23 84 101,
  r0 26 14 15 85 102,
  r31 26 24 5 87 0,
  r0 26 26 3 89 106,
  r0 26 28 1 91 108]
theorem h55_3 : ScanLayer t3 sufficient3 l55_3 :=
  ScanLayer.of_check h56 h57 (by decide +kernel)

def l55_4 : List ScanRow := [
  r0 27 6 22 97 109,
  r1 27 7 21 92 0,
  r2 27 13 15 0 0,
  r0 27 14 14 100 110,
  r1 27 15 13 93 0,
  r0 27 23 5 94 103,
  r3 27 24 4 0 0,
  r3 27 25 3 95 105,
  r3 27 26 2 0 0,
  r3 27 27 1 96 107,
  r0 28 6 21 98 112,
  r2 28 12 15 99 113,
  r1 28 14 13 0 0,
  r0 29 6 20 104 115,
  r2 29 11 15 0 0,
  r0 29 12 14 106 116,
  r0 29 13 13 102 114,
  r2 29 14 12 108 0,
  r4 29 20 6 109 0,
  r2 30 10 15 105 121,
  r0 30 12 13 107 123,
  r1 30 14 11 0 0,
  r0 31 1 23 110 119,
  r0 31 2 22 0 0]
theorem h55_4 : ScanLayer t3 sufficient3 l55_4 :=
  ScanLayer.of_check h56 h57 (by decide +kernel)

def l55_5 : List ScanRow := [
  r2 31 9 15 0 0,
  r0 31 10 14 0 0,
  r0 31 11 13 111 122,
  r0 31 12 12 0 0,
  r0 31 13 11 112 124,
  r0 31 14 10 0 0,
  r1 31 15 9 113 0,
  r1 31 17 7 114 0,
  r0 31 18 6 0 0]
theorem h55_5 : ScanLayer t3 sufficient3 l55_5 :=
  ScanLayer.of_check h56 h57 (by decide +kernel)

def l55 := l55_0 ++ l55_1 ++ l55_2 ++ l55_3 ++ l55_4 ++ l55_5
theorem h55 : ScanLayer t3 sufficient3 l55 := (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append h55_0 h55_1) h55_2) h55_3) h55_4) h55_5)

def l54_0 : List ScanRow := [
  r3 7 31 16 1 0,
  r13 10 22 22 0 0,
  r1 10 23 21 0 0,
  r27 10 26 18 0 0,
  r27 10 27 17 2 2,
  r0 10 28 16 5 6,
  r0 10 29 15 3 4,
  r3 11 27 16 4 0,
  r0 12 26 16 9 9,
  r0 12 27 15 7 7,
  r3 13 25 16 8 0,
  r3 14 18 22 0 0,
  r1 14 19 21 0 0,
  r0 15 11 28 11 13,
  r0 15 15 24 13 15,
  r0 16 7 31 15 0,
  r0 16 8 30 19 18,
  r1 16 9 29 0 0,
  r1 16 10 28 21 0,
  r0 16 11 27 16 14,
  r0 16 15 23 17 16,
  r0 16 16 22 24 21,
  r1 16 17 21 0 0,
  r1 16 20 18 29 0]
theorem h54_0 : ScanLayer t3 sufficient3 l54_0 :=
  ScanLayer.of_check h55 h56 (by decide +kernel)

def l54_1 : List ScanRow := [
  r0 17 7 30 18 24,
  r0 17 9 28 20 26,
  r0 17 11 26 22 28,
  r0 17 15 22 23 29,
  r1 17 17 20 25 31,
  r19 17 17 20 26 0,
  r19 17 19 18 28 0,
  r0 18 5 31 30 0,
  r0 18 7 29 31 25,
  r0 18 8 28 37 34,
  r0 18 9 27 32 27,
  r2 18 10 26 40 35,
  r22 18 10 26 41 0,
  r1 18 11 25 0 0,
  r0 18 15 21 33 30,
  r0 18 16 20 43 36,
  r1 18 17 19 0 0,
  r0 18 18 18 45 37,
  r0 18 19 17 34 32,
  r1 18 20 16 47 0,
  r3 19 5 30 35 0,
  r18 19 9 26 38 38,
  r2 19 9 26 0 0,
  r1 19 11 24 42 41]
theorem h54_1 : ScanLayer t3 sufficient3 l54_1 :=
  ScanLayer.of_check h55 h56 (by decide +kernel)

def l54_2 : List ScanRow := [
  r3 19 17 18 44 0,
  r3 19 19 16 46 0,
  r1 20 6 28 51 0,
  r3 20 8 26 0 0,
  r0 20 9 25 49 39,
  r0 20 10 24 52 45,
  r0 20 18 16 56 48,
  r0 20 19 15 50 43,
  r2 21 7 26 0 0,
  r2 21 9 24 0 0,
  r0 21 15 18 53 51,
  r0 21 17 16 55 53,
  r1 22 7 25 0 0,
  r2 22 8 24 63 59,
  r18 22 9 23 58 50,
  r3 22 15 17 59 52,
  r0 22 16 16 67 61,
  r0 22 17 15 60 54,
  r0 22 24 8 70 63,
  r0 22 25 7 61 56,
  r0 22 30 2 76 66,
  r0 22 31 1 0 0,
  r2 23 7 24 0 0,
  r1 23 7 24 62 67]
theorem h54_2 : ScanLayer t3 sufficient3 l54_2 :=
  ScanLayer.of_check h55 h56 (by decide +kernel)

def l54_3 : List ScanRow := [
  r16 23 15 16 65 70,
  r3 23 15 16 65 0,
  r3 23 23 8 69 0,
  r0 23 25 6 71 74,
  r3 23 27 4 73 0,
  r3 23 29 2 75 0,
  r0 24 6 24 83 78,
  r18 24 7 23 79 68,
  r16 24 15 15 80 71,
  r0 24 24 6 86 80,
  r0 24 28 2 90 82,
  r0 24 29 1 82 75,
  r18 25 7 22 84 84,
  r2 25 7 22 0 0,
  r2 25 15 14 0 0,
  r2 25 23 6 0 0,
  r16 25 25 4 87 87,
  r0 25 27 2 89 89,
  r0 26 6 22 97 92,
  r1 26 7 21 0 0,
  r2 26 13 15 93 0,
  r0 26 14 14 100 93,
  r1 26 15 13 0 0,
  r25 26 22 6 0 0]
theorem h54_3 : ScanLayer t3 sufficient3 l54_3 :=
  ScanLayer.of_check h55 h56 (by decide +kernel)

def l54_4 : List ScanRow := [
  r31 26 23 5 94 86,
  r0 26 24 4 103 95,
  r0 26 25 3 95 88,
  r0 26 26 2 105 96,
  r0 26 27 1 96 90,
  r1 27 7 20 98 98,
  r0 27 13 14 99 99,
  r2 27 15 12 0 0,
  r3 27 23 4 102 0,
  r3 27 25 2 104 0,
  r0 28 6 20 110 101,
  r2 28 11 15 108 0,
  r0 28 12 14 112 102,
  r0 28 13 13 109 100,
  r2 28 14 12 114 103,
  r4 28 20 6 115 0,
  r0 29 11 14 111 105,
  r0 29 13 12 113 107,
  r2 29 15 10 0 0,
  r2 29 19 6 0 0,
  r2 30 9 15 116 0,
  r0 30 10 14 122 111,
  r0 30 11 13 117 106,
  r0 30 12 12 124 112]
theorem h54_4 : ScanLayer t3 sufficient3 l54_4 :=
  ScanLayer.of_check h55 h56 (by decide +kernel)

def l54_5 : List ScanRow := [
  r0 30 13 11 118 108,
  r0 30 14 10 126 113,
  r0 30 18 6 129 115,
  r0 31 1 22 119 0,
  r0 31 9 14 121 0,
  r0 31 11 12 123 0,
  r0 31 13 10 125 0,
  r1 31 15 8 127 0,
  r1 31 17 6 128 0]
theorem h54_5 : ScanLayer t3 sufficient3 l54_5 :=
  ScanLayer.of_check h55 h56 (by decide +kernel)

def l54 := l54_0 ++ l54_1 ++ l54_2 ++ l54_3 ++ l54_4 ++ l54_5
theorem h54 : ScanLayer t3 sufficient3 l54 := (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append h54_0 h54_1) h54_2) h54_3) h54_4) h54_5)

def l53_0 : List ScanRow := [
  r0 7 15 31 0 0,
  r2 7 29 17 0 0,
  r3 7 30 16 0 0,
  r3 7 31 15 1 0,
  r13 10 22 21 3 0,
  r27 10 26 17 5 0,
  r0 10 28 15 7 6,
  r2 11 25 17 0 0,
  r3 11 26 16 0 0,
  r3 11 27 15 8 5,
  r0 12 26 15 10 10,
  r2 13 18 22 12 0,
  r2 13 23 17 0 0,
  r3 13 24 16 0 0,
  r3 13 25 15 11 9,
  r3 14 18 21 13 0,
  r0 15 7 31 0 0,
  r0 15 8 30 17 15,
  r0 15 11 27 14 12,
  r0 15 15 23 15 14,
  r0 15 16 22 22 17,
  r0 16 6 31 16 18,
  r0 16 8 29 18 20,
  r0 16 10 27 20 22]
theorem h53_0 : ScanLayer t3 sufficient3 l53_0 :=
  ScanLayer.of_check h54 h55 (by decide +kernel)

def l53_1 : List ScanRow := [
  r0 16 16 21 23 25,
  r1 16 20 17 0 0,
  r0 17 5 31 0 0,
  r24 17 6 30 0 0,
  r3 17 6 30 0 0,
  r0 17 7 29 25 19,
  r0 17 8 28 34 31,
  r0 17 9 27 26 21,
  r22 17 10 26 37 32,
  r1 17 11 25 27 0,
  r0 17 15 21 28 24,
  r0 17 16 20 40 33,
  r1 17 17 19 29 0,
  r19 17 17 19 30 27,
  r3 17 18 18 0 0,
  r19 17 19 17 31 29,
  r1 17 20 16 44 34,
  r0 18 4 31 32 35,
  r0 18 8 27 35 39,
  r0 18 10 25 38 42,
  r0 18 16 19 41 44,
  r0 18 18 17 43 46,
  r1 18 20 15 0 0,
  r0 19 3 31 0 0]
theorem h53_1 : ScanLayer t3 sufficient3 l53_1 :=
  ScanLayer.of_check h54 h55 (by decide +kernel)

def l53_2 : List ScanRow := [
  r3 19 4 30 0 0,
  r3 19 5 29 45 36,
  r3 19 6 28 0 0,
  r18 19 8 26 52 48,
  r2 19 8 26 52 0,
  r0 19 9 25 47 40,
  r0 19 10 24 54 49,
  r3 19 16 18 0 0,
  r3 19 17 17 49 45,
  r3 19 18 16 0 0,
  r3 19 19 15 50 47,
  r1 20 6 27 0 0,
  r3 20 8 25 53 0,
  r1 20 10 23 0 0,
  r0 20 18 15 56 57,
  r1 20 26 7 0 0,
  r1 21 7 25 57 0,
  r2 21 8 24 62 0,
  r0 21 9 23 58 52,
  r0 21 15 17 59 54,
  r0 21 16 16 65 59,
  r0 21 17 15 60 56,
  r2 21 25 7 0 0,
  r0 22 6 25 61 62]
theorem h53_2 : ScanLayer t3 sufficient3 l53_2 :=
  ScanLayer.of_check h54 h55 (by decide +kernel)

def l53_3 : List ScanRow := [
  r18 22 8 23 63 64,
  r0 22 16 15 66 68,
  r0 22 24 7 68 72,
  r0 22 30 1 70 77,
  r0 23 6 24 79 78,
  r0 23 7 23 71 63,
  r16 23 15 15 73 66,
  r3 23 15 15 74 67,
  r3 23 23 7 75 70,
  r0 23 24 6 82 81,
  r2 23 25 5 0 0,
  r3 23 26 4 0 0,
  r3 23 27 3 77 74,
  r3 23 28 2 0 0,
  r3 23 29 1 78 76,
  r18 24 6 23 80 84,
  r16 24 14 15 81 85,
  r0 24 28 1 84 91,
  r18 25 6 22 91 92,
  r2 25 6 22 91 0,
  r1 25 7 21 86 0,
  r2 25 13 15 0 0,
  r0 25 14 14 94 93,
  r1 25 15 13 87 0]
theorem h53_3 : ScanLayer t3 sufficient3 l53_3 :=
  ScanLayer.of_check h54 h55 (by decide +kernel)

def l53_4 : List ScanRow := [
  r0 25 23 5 88 86,
  r16 25 24 4 98 94,
  r16 25 25 3 89 88,
  r0 25 26 2 100 95,
  r0 25 27 1 90 90,
  r0 26 6 21 92 98,
  r2 26 12 15 93 99,
  r0 26 14 13 95 101,
  r25 26 22 5 97 0,
  r0 26 24 3 99 104,
  r0 26 26 1 101 106,
  r0 27 6 20 107 107,
  r2 27 11 15 0 0,
  r0 27 12 14 109 108,
  r0 27 13 13 103 100,
  r2 27 14 12 111 0,
  r1 27 15 11 104 0,
  r4 27 20 6 112 0,
  r2 27 21 5 0 0,
  r3 27 22 4 0 0,
  r3 27 23 3 105 103,
  r3 27 24 2 0 0,
  r3 27 25 1 106 105,
  r2 28 10 15 108 111]
theorem h53_4 : ScanLayer t3 sufficient3 l53_4 :=
  ScanLayer.of_check h54 h55 (by decide +kernel)

def l53_5 : List ScanRow := [
  r0 28 12 13 110 113,
  r1 28 14 11 0 0,
  r2 29 9 15 0 0,
  r0 29 10 14 118 116,
  r0 29 11 13 113 112,
  r0 29 12 12 120 117,
  r0 29 13 11 114 114,
  r2 29 14 10 122 0,
  r2 29 18 6 123 0,
  r2 30 8 15 117 121,
  r0 30 10 13 119 123,
  r0 30 12 11 121 125,
  r1 30 14 9 0 0,
  r0 31 1 21 124 120,
  r0 31 2 20 0 0,
  r2 31 7 15 0 0,
  r0 31 8 14 0 0,
  r0 31 9 13 125 122,
  r0 31 10 12 0 0,
  r0 31 11 11 126 124,
  r0 31 12 10 0 0,
  r0 31 13 9 127 126,
  r0 31 14 8 0 0,
  r1 31 15 7 128 0]
theorem h53_5 : ScanLayer t3 sufficient3 l53_5 :=
  ScanLayer.of_check h54 h55 (by decide +kernel)

def l53_6 : List ScanRow := [
  r0 31 16 6 0 0]
theorem h53_6 : ScanLayer t3 sufficient3 l53_6 :=
  ScanLayer.of_check h54 h55 (by decide +kernel)

def l53 := l53_0 ++ l53_1 ++ l53_2 ++ l53_3 ++ l53_4 ++ l53_5 ++ l53_6
theorem h53 : ScanLayer t3 sufficient3 l53 := (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append h53_0 h53_1) h53_2) h53_3) h53_4) h53_5) h53_6)

def l52_0 : List ScanRow := [
  r0 6 30 16 3 1,
  r0 6 31 15 0 0,
  r3 7 15 30 1 0,
  r3 7 29 16 2 0,
  r3 10 20 22 0 0,
  r13 10 21 21 5 2,
  r27 10 24 18 0 0,
  r27 10 25 17 6 4,
  r0 10 26 16 9 8,
  r0 10 27 15 7 6,
  r3 11 25 16 8 0,
  r3 12 18 22 0 0,
  r1 12 19 21 0 0,
  r0 12 24 16 14 11,
  r0 12 25 15 11 9,
  r2 13 17 22 0 0,
  r3 13 23 16 13 0,
  r3 14 16 22 0 0,
  r3 14 17 21 16 12,
  r3 14 18 20 0 0,
  r0 15 7 30 17 16,
  r0 15 11 26 19 20,
  r0 15 15 22 20 21,
  r0 16 5 31 22 0]
theorem h52_0 : ScanLayer t3 sufficient3 l52_0 :=
  ScanLayer.of_check h53 h54 (by decide +kernel)

def l52_1 : List ScanRow := [
  r0 16 7 29 23 17,
  r0 16 8 28 31 26,
  r0 16 9 27 24 19,
  r1 16 11 25 0 0,
  r0 16 15 21 25 22,
  r0 16 16 20 36 29,
  r1 16 17 19 0 0,
  r11 16 18 18 39 31,
  r0 16 19 17 26 24,
  r1 16 20 16 41 0,
  r0 17 5 30 27 32,
  r0 17 7 28 30 33,
  r0 17 9 26 32 35,
  r1 17 11 24 34 38,
  r0 17 15 20 35 39,
  r1 17 17 18 37 41,
  r19 17 17 18 38 0,
  r19 17 19 16 40 0,
  r0 18 3 31 42 0,
  r0 18 4 30 49 45,
  r1 18 5 29 0 0,
  r1 18 6 28 51 0,
  r0 18 7 27 43 34,
  r18 18 8 26 52 46]
theorem h52_1 : ScanLayer t3 sufficient3 l52_1 :=
  ScanLayer.of_check h53 h54 (by decide +kernel)

def l52_2 : List ScanRow := [
  r2 18 8 26 53 47,
  r0 18 9 25 44 36,
  r0 18 10 24 55 48,
  r0 18 15 19 45 40,
  r0 18 16 18 56 49,
  r0 18 17 17 46 42,
  r0 18 18 16 58 50,
  r0 18 19 15 47 44,
  r3 19 3 30 48 0,
  r3 19 5 28 50 0,
  r2 19 7 26 0 0,
  r0 19 9 24 54 53,
  r3 19 17 16 57 0,
  r0 20 5 27 60 51,
  r1 20 7 25 0 0,
  r2 20 8 24 66 58,
  r3 20 8 24 0 0,
  r0 20 9 23 62 54,
  r0 20 16 16 69 60,
  r0 20 17 15 63 55,
  r2 20 25 7 64 0,
  r2 21 7 24 0 0,
  r1 21 7 24 65 61,
  r0 21 15 16 68 64]
theorem h52_2 : ScanLayer t3 sufficient3 l52_2 :=
  ScanLayer.of_check h53 h54 (by decide +kernel)

def l52_3 : List ScanRow := [
  r0 21 25 6 71 68,
  r0 22 6 24 77 72,
  r18 22 7 23 73 62,
  r0 22 15 15 74 65,
  r0 22 23 7 75 67,
  r0 22 24 6 82 76,
  r0 22 28 2 86 78,
  r0 22 29 1 76 69,
  r18 23 7 22 78 80,
  r2 23 7 22 0 0,
  r16 23 15 14 79 81,
  r2 23 23 6 0 0,
  r3 23 25 4 83 0,
  r3 23 27 2 85 0,
  r18 24 6 22 91 85,
  r2 24 6 22 92 86,
  r1 24 7 21 0 0,
  r30 24 13 15 89 0,
  r2 24 14 14 95 87,
  r3 24 14 14 0 0,
  r1 24 15 13 0 0,
  r0 24 26 2 100 90,
  r0 24 27 1 90 83,
  r1 25 7 20 93 92]
theorem h52_3 : ScanLayer t3 sufficient3 l52_3 :=
  ScanLayer.of_check h53 h54 (by decide +kernel)

def l52_4 : List ScanRow := [
  r0 25 13 14 94 93,
  r2 25 15 12 0 0,
  r16 25 23 4 97 97,
  r16 25 25 2 99 99,
  r0 26 6 20 108 102,
  r2 26 11 15 103 0,
  r0 26 12 14 110 103,
  r0 26 13 13 104 94,
  r2 26 14 12 112 104,
  r1 26 15 11 0 0,
  r3 26 20 6 0 0,
  r25 26 21 5 105 96,
  r0 26 22 4 116 105,
  r0 26 23 3 106 98,
  r0 26 24 2 118 106,
  r0 26 25 1 107 100,
  r0 27 11 14 109 108,
  r0 27 13 12 111 110,
  r2 27 15 10 0 0,
  r2 27 19 6 0 0,
  r3 27 21 4 115 0,
  r3 27 23 2 117 0,
  r2 28 9 15 120 0,
  r0 28 10 14 124 113]
theorem h52_4 : ScanLayer t3 sufficient3 l52_4 :=
  ScanLayer.of_check h53 h54 (by decide +kernel)

def l52_5 : List ScanRow := [
  r0 28 11 13 121 109,
  r0 28 12 12 126 114,
  r0 28 13 11 122 111,
  r2 28 14 10 128 115,
  r2 28 18 6 129 116,
  r0 29 9 14 123 117,
  r0 29 11 12 125 119,
  r0 29 13 10 127 121,
  r2 29 17 6 0 0,
  r2 30 7 15 130 0,
  r0 30 8 14 137 125,
  r0 30 9 13 131 118,
  r0 30 10 12 139 126,
  r0 30 11 11 132 120,
  r0 30 12 10 141 127,
  r0 30 13 9 133 122,
  r0 30 14 8 143 128,
  r0 30 16 6 145 129,
  r0 31 1 20 134 0,
  r0 31 7 14 136 0,
  r0 31 9 12 138 0,
  r0 31 11 10 140 0,
  r0 31 13 8 142 0,
  r1 31 15 6 144 0]
theorem h52_5 : ScanLayer t3 sufficient3 l52_5 :=
  ScanLayer.of_check h53 h54 (by decide +kernel)

def l52 := l52_0 ++ l52_1 ++ l52_2 ++ l52_3 ++ l52_4 ++ l52_5
theorem h52 : ScanLayer t3 sufficient3 l52 := (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append h52_0 h52_1) h52_2) h52_3) h52_4) h52_5)

def l51_0 : List ScanRow := [
  r0 6 30 15 2 4,
  r0 7 13 31 0 0,
  r3 7 14 30 0 0,
  r10 7 15 29 3 0,
  r2 7 27 17 0 0,
  r3 7 28 16 0 0,
  r3 7 29 15 4 3,
  r2 9 20 22 5 0,
  r13 10 20 21 6 0,
  r27 10 24 17 8 0,
  r0 10 26 15 10 10,
  r2 11 18 22 12 0,
  r2 11 23 17 0 0,
  r3 11 24 16 0 0,
  r3 11 25 15 11 9,
  r3 12 18 21 13 0,
  r0 12 24 15 15 15,
  r2 13 16 22 18 0,
  r0 13 17 21 16 12,
  r0 13 18 20 20 16,
  r2 13 21 17 0 0,
  r3 13 22 16 0 0,
  r3 13 23 15 17 14,
  r3 14 16 21 19 0]
theorem h51_0 : ScanLayer t3 sufficient3 l51_0 :=
  ScanLayer.of_check h52 h53 (by decide +kernel)

def l51_1 : List ScanRow := [
  r0 15 7 29 21 18,
  r0 15 8 28 26 23,
  r1 15 11 25 22 0,
  r0 15 15 21 23 21,
  r0 15 16 20 30 25,
  r0 16 4 31 24 27,
  r0 16 8 27 27 32,
  r0 16 10 25 28 34,
  r0 16 16 19 31 37,
  r11 16 18 17 33 40,
  r1 16 20 15 0 0,
  r0 17 3 31 0 0,
  r0 17 4 30 44 42,
  r24 17 5 29 35 28,
  r1 17 5 29 35 0,
  r3 17 5 29 35 29,
  r24 17 6 28 0 0,
  r3 17 6 28 0 0,
  r0 17 7 27 36 31,
  r18 17 8 26 48 43,
  r18 17 9 25 37 33,
  r1 17 9 25 37 0,
  r0 17 10 24 51 44,
  r0 17 15 19 39 36]
theorem h51_1 : ScanLayer t3 sufficient3 l51_1 :=
  ScanLayer.of_check h52 h53 (by decide +kernel)

def l51_2 : List ScanRow := [
  r0 17 16 18 53 45,
  r19 17 17 17 41 39,
  r0 17 18 16 55 46,
  r19 17 19 15 42 41,
  r0 18 2 31 43 48,
  r0 18 4 29 45 50,
  r1 18 6 27 0 0,
  r0 18 8 25 50 54,
  r1 18 10 23 0 0,
  r0 18 16 17 54 57,
  r0 18 18 15 56 59,
  r1 18 26 7 0 0,
  r3 19 2 30 0 0,
  r3 19 3 29 57 49,
  r3 19 4 28 0 0,
  r3 19 5 27 58 51,
  r0 19 7 25 59 53,
  r0 19 8 24 65 61,
  r0 19 9 23 60 55,
  r3 19 16 16 0 0,
  r3 19 17 15 61 58,
  r2 19 25 7 0 0,
  r3 20 4 27 62 0,
  r0 20 6 25 63 65]
theorem h51_2 : ScanLayer t3 sufficient3 l51_2 :=
  ScanLayer.of_check h52 h53 (by decide +kernel)

def l51_3 : List ScanRow := [
  r0 20 8 23 66 67,
  r0 20 16 15 68 70,
  r2 20 24 7 69 71,
  r0 21 6 24 74 72,
  r0 21 7 23 70 66,
  r0 21 15 15 72 69,
  r0 21 24 6 78 75,
  r18 22 6 23 75 78,
  r0 22 14 15 76 80,
  r0 22 22 7 77 81,
  r0 22 28 1 80 87,
  r18 23 6 22 87 88,
  r2 23 6 22 88 0,
  r1 23 7 21 82 0,
  r2 23 13 15 0 0,
  r16 23 14 14 92 89,
  r28 23 15 13 83 0,
  r0 23 23 5 84 82,
  r3 23 24 4 0 0,
  r3 23 25 3 85 84,
  r3 23 26 2 0 0,
  r3 23 27 1 86 86,
  r0 24 6 21 89 93,
  r29 24 12 15 90 94]
theorem h51_3 : ScanLayer t3 sufficient3 l51_3 :=
  ScanLayer.of_check h52 h53 (by decide +kernel)

def l51_4 : List ScanRow := [
  r0 24 14 13 93 96,
  r0 24 26 1 95 101,
  r0 25 6 20 101 102,
  r2 25 11 15 0 0,
  r0 25 12 14 103 103,
  r0 25 13 13 97 95,
  r2 25 14 12 105 0,
  r1 25 15 11 98 0,
  r2 25 20 6 107 0,
  r2 25 21 5 0 0,
  r16 25 22 4 109 105,
  r16 25 23 3 99 98,
  r0 25 24 2 111 106,
  r16 25 25 1 100 100,
  r2 26 10 15 102 109,
  r0 26 12 13 104 111,
  r0 26 14 11 106 113,
  r25 26 20 5 108 0,
  r0 26 22 3 110 117,
  r0 26 24 1 112 119,
  r2 27 9 15 0 0,
  r0 27 10 14 120 120,
  r0 27 11 13 113 110,
  r0 27 12 12 122 121]
theorem h51_4 : ScanLayer t3 sufficient3 l51_4 :=
  ScanLayer.of_check h52 h53 (by decide +kernel)

def l51_5 : List ScanRow := [
  r0 27 13 11 114 112,
  r2 27 14 10 124 0,
  r1 27 15 9 115 0,
  r2 27 18 6 125 0,
  r0 27 19 5 116 114,
  r3 27 20 4 0 0,
  r3 27 21 3 117 116,
  r3 27 22 2 0 0,
  r3 27 23 1 118 118,
  r2 28 8 15 119 123,
  r0 28 10 13 121 125,
  r0 28 12 11 123 127,
  r1 28 14 9 0 0,
  r2 29 7 15 0 0,
  r0 29 8 14 131 130,
  r0 29 9 13 126 124,
  r0 29 10 12 133 131,
  r0 29 11 11 127 126,
  r0 29 12 10 135 132,
  r0 29 13 9 128 128,
  r1 29 14 8 137 133,
  r2 29 16 6 138 0,
  r2 30 6 15 130 136,
  r0 30 8 13 132 138]
theorem h51_5 : ScanLayer t3 sufficient3 l51_5 :=
  ScanLayer.of_check h52 h53 (by decide +kernel)

def l51_6 : List ScanRow := [
  r0 30 10 11 134 140,
  r0 30 12 9 136 142,
  r1 30 14 7 0 0,
  r0 31 1 19 139 135,
  r0 31 2 18 0 0,
  r2 31 5 15 0 0,
  r0 31 6 14 0 0,
  r0 31 7 13 140 137,
  r0 31 8 12 0 0,
  r0 31 9 11 141 139,
  r0 31 10 10 0 0,
  r0 31 11 9 142 141,
  r0 31 12 8 0 0,
  r0 31 13 7 143 143,
  r0 31 14 6 0 0]
theorem h51_6 : ScanLayer t3 sufficient3 l51_6 :=
  ScanLayer.of_check h52 h53 (by decide +kernel)

def l51 := l51_0 ++ l51_1 ++ l51_2 ++ l51_3 ++ l51_4 ++ l51_5 ++ l51_6
theorem h51 : ScanLayer t3 sufficient3 l51 := (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append h51_0 h51_1) h51_2) h51_3) h51_4) h51_5) h51_6)

def l50_0 : List ScanRow := [
  r0 6 28 16 6 4,
  r0 6 29 15 1 1,
  r3 7 13 30 2 0,
  r10 7 15 28 4 0,
  r3 7 27 16 5 0,
  r2 9 19 22 0 0,
  r3 10 18 22 0 0,
  r1 10 19 21 0 0,
  r13 10 19 21 9 5,
  r3 10 20 20 0 0,
  r13 10 22 18 0 0,
  r27 10 23 17 10 7,
  r0 10 24 16 14 11,
  r0 10 25 15 11 9,
  r2 11 17 22 0 0,
  r3 11 23 16 13 0,
  r2 12 16 22 18 16,
  r3 12 17 21 16 12,
  r3 12 18 20 0 0,
  r0 12 22 16 22 17,
  r0 12 23 15 17 14,
  r2 13 15 22 0 0,
  r0 13 17 20 19 19,
  r3 13 21 16 21 0]
theorem h50_0 : ScanLayer t3 sufficient3 l50_0 :=
  ScanLayer.of_check h51 h52 (by decide +kernel)

def l50_1 : List ScanRow := [
  r2 13 31 6 0 0,
  r3 14 15 21 24 18,
  r3 14 16 20 0 0,
  r0 15 7 28 25 25,
  r1 15 11 24 27 28,
  r0 15 15 20 28 29,
  r0 16 3 31 30 0,
  r0 16 4 30 37 35,
  r1 16 5 29 0 0,
  r0 16 6 28 42 36,
  r0 16 7 27 31 26,
  r18 16 8 26 44 37,
  r1 16 9 25 0 0,
  r0 16 10 24 47 38,
  r0 16 15 19 33 30,
  r0 16 16 18 49 40,
  r11 16 17 17 34 32,
  r11 16 18 16 51 42,
  r0 16 19 15 35 34,
  r0 17 3 30 36 43,
  r24 17 5 28 38 0,
  r1 17 5 28 39 45,
  r3 17 5 28 40 0,
  r0 17 7 26 43 47]
theorem h50_1 : ScanLayer t3 sufficient3 l50_1 :=
  ScanLayer.of_check h51 h52 (by decide +kernel)

def l50_2 : List ScanRow := [
  r18 17 9 24 45 50,
  r1 17 9 24 46 50,
  r0 17 15 18 48 52,
  r19 17 17 16 50 0,
  r0 18 1 31 53 0,
  r0 18 2 30 61 57,
  r0 18 3 29 54 44,
  r0 18 4 28 63 58,
  r0 18 5 27 55 46,
  r0 18 7 25 56 49,
  r0 18 8 24 66 60,
  r0 18 9 23 57 51,
  r0 18 15 17 58 53,
  r0 18 16 16 68 61,
  r0 18 17 15 59 55,
  r2 18 25 7 60 0,
  r3 19 3 28 62 0,
  r2 19 5 26 0 0,
  r2 19 7 24 0 0,
  r1 19 7 24 65 63,
  r0 19 25 6 70 69,
  r5 20 3 27 71 0,
  r3 20 4 26 0 0,
  r1 20 5 25 0 0]
theorem h50_2 : ScanLayer t3 sufficient3 l50_2 :=
  ScanLayer.of_check h51 h52 (by decide +kernel)

def l50_3 : List ScanRow := [
  r0 20 6 24 76 71,
  r0 20 7 23 73 64,
  r0 20 15 15 74 67,
  r0 20 24 6 79 73,
  r18 21 7 22 77 75,
  r0 21 15 14 78 76,
  r18 22 6 22 84 81,
  r2 22 6 22 85 82,
  r1 22 7 21 0 0,
  r2 22 13 15 81 0,
  r16 22 14 14 88 83,
  r3 22 14 14 0 0,
  r1 22 15 13 0 0,
  r2 22 21 7 82 0,
  r0 22 26 2 93 86,
  r0 22 27 1 83 79,
  r1 23 7 20 86 89,
  r16 23 13 14 87 90,
  r2 23 15 12 0 0,
  r3 23 23 4 90 0,
  r3 23 25 2 92 0,
  r0 24 6 20 99 96,
  r2 24 11 15 96 0,
  r0 24 12 14 101 97]
theorem h50_3 : ScanLayer t3 sufficient3 l50_3 :=
  ScanLayer.of_check h51 h52 (by decide +kernel)

def l50_4 : List ScanRow := [
  r0 24 13 13 97 91,
  r2 24 14 12 103 98,
  r1 24 15 11 0 0,
  r3 24 20 6 0 0,
  r16 24 24 2 109 100,
  r0 24 25 1 98 94,
  r0 25 11 14 100 102,
  r0 25 13 12 102 104,
  r2 25 15 10 0 0,
  r2 25 19 6 0 0,
  r16 25 21 4 106 108,
  r16 25 23 2 108 110,
  r2 26 9 15 111 0,
  r0 26 10 14 118 113,
  r0 26 11 13 112 103,
  r0 26 12 12 120 114,
  r0 26 13 11 113 105,
  r2 26 14 10 122 115,
  r1 26 15 9 0 0,
  r2 26 18 6 124 116,
  r25 26 19 5 114 107,
  r0 26 20 4 126 117,
  r0 26 21 3 115 109,
  r0 26 22 2 128 118]
theorem h50_4 : ScanLayer t3 sufficient3 l50_4 :=
  ScanLayer.of_check h51 h52 (by decide +kernel)

def l50_5 : List ScanRow := [
  r0 26 23 1 116 111,
  r0 27 9 14 117 119,
  r0 27 11 12 119 121,
  r0 27 13 10 121 123,
  r10 27 15 8 123 0,
  r2 27 17 6 0 0,
  r3 27 19 4 125 0,
  r3 27 21 2 127 0,
  r2 28 7 15 130 0,
  r0 28 8 14 135 126,
  r0 28 9 13 131 120,
  r0 28 10 12 137 127,
  r0 28 11 11 132 122,
  r0 28 12 10 139 128,
  r0 28 13 9 133 124,
  r1 28 14 8 141 0,
  r2 28 16 6 142 129,
  r0 29 7 14 134 130,
  r0 29 9 12 136 132,
  r0 29 11 10 138 134,
  r0 29 13 8 140 136,
  r2 29 15 6 0 0,
  r0 30 6 14 151 140,
  r0 30 7 13 144 131]
theorem h50_5 : ScanLayer t3 sufficient3 l50_5 :=
  ScanLayer.of_check h51 h52 (by decide +kernel)

def l50_6 : List ScanRow := [
  r0 30 8 12 153 141,
  r0 30 9 11 145 133,
  r0 30 10 10 155 142,
  r0 30 11 9 146 135,
  r0 30 12 8 157 143,
  r0 30 13 7 147 137,
  r0 30 14 6 159 144,
  r0 31 1 18 148 0,
  r0 31 5 14 150 0,
  r0 31 7 12 152 0,
  r0 31 9 10 154 0,
  r0 31 11 8 156 0,
  r0 31 13 6 158 0]
theorem h50_6 : ScanLayer t3 sufficient3 l50_6 :=
  ScanLayer.of_check h51 h52 (by decide +kernel)

def l50 := l50_0 ++ l50_1 ++ l50_2 ++ l50_3 ++ l50_4 ++ l50_5 ++ l50_6
theorem h50 : ScanLayer t3 sufficient3 l50 := (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append h50_0 h50_1) h50_2) h50_3) h50_4) h50_5) h50_6)

def l49_0 : List ScanRow := [
  r0 6 28 15 2 7,
  r0 7 11 31 0 0,
  r3 7 12 30 0 0,
  r3 7 13 29 3 3,
  r3 7 14 28 0 0,
  r10 7 15 27 4 0,
  r2 7 25 17 0 0,
  r3 7 26 16 0 0,
  r3 7 27 15 5 6,
  r2 9 18 22 7 0,
  r0 9 19 21 6 8,
  r6 9 20 20 10 9,
  r3 10 18 21 8 0,
  r13 10 22 17 12 0,
  r0 10 24 15 14 15,
  r2 11 16 22 17 0,
  r0 11 17 21 15 12,
  r0 11 18 20 19 16,
  r2 11 21 17 0 0,
  r3 11 22 16 0 0,
  r3 11 23 15 16 14,
  r3 12 16 21 18 0,
  r0 12 22 15 21 23,
  r0 13 15 21 22 18]
theorem h49_0 : ScanLayer t3 sufficient3 l49_0 :=
  ScanLayer.of_check h50 h51 (by decide +kernel)

def l49_1 : List ScanRow := [
  r0 13 16 20 27 24,
  r0 13 17 19 23 20,
  r3 13 18 18 0 0,
  r2 13 19 17 0 0,
  r3 13 20 16 0 0,
  r3 13 21 15 24 22,
  r0 13 31 5 25 0,
  r0 15 7 27 28 26,
  r18 15 8 26 36 31,
  r0 15 10 24 38 32,
  r0 15 15 19 30 29,
  r0 15 16 18 40 33,
  r0 16 2 31 31 36,
  r0 16 4 29 33 39,
  r0 16 6 27 35 43,
  r0 16 8 25 37 46,
  r1 16 10 23 0 0,
  r11 16 16 17 41 50,
  r11 16 18 15 43 52,
  r1 16 26 7 0 0,
  r0 17 1 31 0 0,
  r0 17 2 30 54 53,
  r0 17 3 29 44 37,
  r0 17 4 28 56 54]
theorem h49_1 : ScanLayer t3 sufficient3 l49_1 :=
  ScanLayer.of_check h50 h51 (by decide +kernel)

def l49_2 : List ScanRow := [
  r24 17 5 27 45 41,
  r3 17 5 27 47 42,
  r24 17 6 26 0 0,
  r18 17 7 25 48 44,
  r1 17 7 25 48 0,
  r0 17 8 24 59 56,
  r18 17 9 23 49 47,
  r0 17 15 17 51 49,
  r0 17 16 16 62 58,
  r19 17 17 15 52 51,
  r2 17 25 7 0 0,
  r0 18 2 29 55 62,
  r0 18 4 27 57 64,
  r0 18 6 25 58 65,
  r0 18 8 23 60 67,
  r0 18 16 15 63 69,
  r2 18 24 7 64 70,
  r3 19 2 28 0 0,
  r2 19 3 27 0 0,
  r3 19 3 27 65 63,
  r0 19 4 26 71 71,
  r1 19 5 25 66 0,
  r0 19 6 24 73 72,
  r0 19 7 23 67 66]
theorem h49_2 : ScanLayer t3 sufficient3 l49_2 :=
  ScanLayer.of_check h50 h51 (by decide +kernel)

def l49_3 : List ScanRow := [
  r0 19 24 6 76 75,
  r5 20 2 27 70 0,
  r3 20 4 25 72 0,
  r0 20 6 23 74 77,
  r0 20 14 15 75 78,
  r1 20 22 7 0 0,
  r18 21 6 22 79 80,
  r2 21 6 22 80 0,
  r0 21 14 14 84 81,
  r1 21 15 13 78 0,
  r2 21 21 7 0 0,
  r0 22 6 21 81 86,
  r2 22 12 15 82 87,
  r16 22 14 13 85 89,
  r3 22 14 13 85 0,
  r5 22 20 7 86 0,
  r0 22 26 1 88 94,
  r0 23 6 20 94 95,
  r2 23 11 15 0 0,
  r26 23 12 14 96 96,
  r16 23 13 13 90 88,
  r2 23 14 12 98 0,
  r1 23 15 11 91 0,
  r2 23 20 6 100 0]
theorem h49_3 : ScanLayer t3 sufficient3 l49_3 :=
  ScanLayer.of_check h50 h51 (by decide +kernel)

def l49_4 : List ScanRow := [
  r2 23 21 5 0 0,
  r3 23 22 4 0 0,
  r3 23 23 3 92 91,
  r3 23 24 2 0 0,
  r3 23 25 1 93 93,
  r2 24 10 15 95 100,
  r0 24 12 13 97 102,
  r0 24 14 11 99 104,
  r16 24 24 1 102 110,
  r2 25 9 15 0 0,
  r0 25 10 14 110 111,
  r0 25 11 13 103 101,
  r0 25 12 12 112 112,
  r0 25 13 11 104 103,
  r2 25 14 10 114 0,
  r1 25 15 9 105 0,
  r2 25 18 6 116 0,
  r0 25 19 5 106 105,
  r16 25 20 4 118 114,
  r16 25 21 3 107 107,
  r0 25 22 2 120 115,
  r16 25 23 1 108 109,
  r2 26 8 15 109 117,
  r0 26 10 13 111 119]
theorem h49_4 : ScanLayer t3 sufficient3 l49_4 :=
  ScanLayer.of_check h50 h51 (by decide +kernel)

def l49_5 : List ScanRow := [
  r0 26 12 11 113 121,
  r0 26 14 9 115 123,
  r25 26 18 5 117 0,
  r0 26 20 3 119 127,
  r0 26 22 1 121 129,
  r2 27 7 15 0 0,
  r0 27 8 14 130 130,
  r0 27 9 13 122 118,
  r0 27 10 12 132 131,
  r0 27 11 11 123 120,
  r0 27 12 10 134 132,
  r0 27 13 9 124 122,
  r1 27 14 8 136 133,
  r3 27 14 8 0 0,
  r10 27 15 7 125 0,
  r2 27 16 6 137 0,
  r0 27 17 5 126 124,
  r3 27 18 4 0 0,
  r3 27 19 3 127 126,
  r3 27 20 2 0 0,
  r3 27 21 1 128 128,
  r2 28 6 15 129 134,
  r0 28 8 13 131 136,
  r0 28 10 11 133 138]
theorem h49_5 : ScanLayer t3 sufficient3 l49_5 :=
  ScanLayer.of_check h50 h51 (by decide +kernel)

def l49_6 : List ScanRow := [
  r0 28 12 9 135 140,
  r1 28 14 7 0 0,
  r0 29 6 14 143 143,
  r0 29 7 13 138 135,
  r0 29 8 12 145 144,
  r0 29 9 11 139 137,
  r0 29 10 10 147 145,
  r0 29 11 9 140 139,
  r0 29 12 8 149 146,
  r0 29 13 7 141 141,
  r2 29 14 6 151 0,
  r0 30 6 13 144 152,
  r0 30 8 11 146 154,
  r0 30 10 9 148 156,
  r0 30 12 7 150 158,
  r0 31 1 17 152 149,
  r0 31 2 16 0 0,
  r0 31 5 13 153 151,
  r0 31 6 12 0 0,
  r0 31 7 11 154 153,
  r0 31 8 10 0 0,
  r0 31 9 9 155 155,
  r0 31 10 8 0 0,
  r0 31 11 7 156 157]
theorem h49_6 : ScanLayer t3 sufficient3 l49_6 :=
  ScanLayer.of_check h50 h51 (by decide +kernel)

def l49_7 : List ScanRow := [
  r0 31 12 6 0 0]
theorem h49_7 : ScanLayer t3 sufficient3 l49_7 :=
  ScanLayer.of_check h50 h51 (by decide +kernel)

def l49 := l49_0 ++ l49_1 ++ l49_2 ++ l49_3 ++ l49_4 ++ l49_5 ++ l49_6 ++ l49_7
theorem h49 : ScanLayer t3 sufficient3 l49 := (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append h49_0 h49_1) h49_2) h49_3) h49_4) h49_5) h49_6) h49_7)

def l48_0 : List ScanRow := [
  r0 6 14 28 5 4,
  r1 6 15 27 0 0,
  r0 6 26 16 8 5,
  r0 6 27 15 1 1,
  r3 7 11 30 2 0,
  r3 7 13 28 4 0,
  r3 7 25 16 7 0,
  r2 8 18 22 10 6,
  r1 8 19 21 0 0,
  r2 9 15 24 0 0,
  r2 9 17 22 0 0,
  r6 9 19 20 11 9,
  r1 9 19 20 11 8,
  r3 10 14 24 0 0,
  r2 10 16 22 16 15,
  r1 10 17 21 0 0,
  r3 10 17 21 13 7,
  r3 10 18 20 0 0,
  r3 10 20 18 0 0,
  r13 10 21 17 14 11,
  r0 10 22 16 20 16,
  r0 10 23 15 15 13,
  r2 11 15 22 0 0,
  r0 11 17 20 17 18]
theorem h48_0 : ScanLayer t3 sufficient3 l48_0 :=
  ScanLayer.of_check h49 h50 (by decide +kernel)

def l48_1 : List ScanRow := [
  r3 11 21 16 19 0,
  r2 11 31 6 0 0,
  r3 12 15 21 22 17,
  r0 12 16 20 25 23,
  r0 12 20 16 29 24,
  r0 12 21 15 23 20,
  r2 13 11 24 0 0,
  r0 13 15 20 24 26,
  r3 13 17 18 26 0,
  r3 13 19 16 28 0,
  r3 13 31 4 31 0,
  r0 14 10 24 34 29,
  r3 14 28 6 0 0,
  r0 15 7 26 32 35,
  r0 15 15 18 35 39,
  r0 16 1 31 37 0,
  r0 16 2 30 46 44,
  r0 16 3 29 38 32,
  r0 16 4 28 48 46,
  r0 16 5 27 39 34,
  r18 16 7 25 40 36,
  r1 16 7 25 0 0,
  r0 16 8 24 54 50,
  r0 16 9 23 41 38]
theorem h48_1 : ScanLayer t3 sufficient3 l48_1 :=
  ScanLayer.of_check h49 h50 (by decide +kernel)

def l48_2 : List ScanRow := [
  r11 16 15 17 42 40,
  r11 16 16 16 57 52,
  r11 16 17 15 43 42,
  r2 16 25 7 44 0,
  r0 17 1 30 45 53,
  r0 17 3 28 47 55,
  r24 17 5 26 49 0,
  r18 17 7 24 52 58,
  r1 17 7 24 53 58,
  r0 17 15 16 56 61,
  r0 17 25 6 59 64,
  r0 18 1 29 60 54,
  r0 18 2 28 66 65,
  r0 18 3 27 61 56,
  r2 18 4 26 69 66,
  r1 18 5 25 0 0,
  r0 18 6 24 71 68,
  r0 18 7 23 63 59,
  r0 18 15 15 64 62,
  r0 18 24 6 73 69,
  r0 19 3 26 67 70,
  r2 19 5 24 0 0,
  r0 19 7 22 72 74,
  r3 20 2 26 0 0]
theorem h48_2 : ScanLayer t3 sufficient3 l48_2 :=
  ScanLayer.of_check h49 h50 (by decide +kernel)

def l48_3 : List ScanRow := [
  r3 20 3 25 75 71,
  r3 20 4 24 0 0,
  r0 20 5 23 76 73,
  r18 20 6 22 79 77,
  r4 20 6 22 80 0,
  r0 20 14 14 81 78,
  r1 20 15 13 0 0,
  r2 20 21 7 78 0,
  r2 21 15 12 0 0,
  r1 21 15 12 82 85,
  r0 21 21 6 83 86,
  r0 22 6 20 90 89,
  r2 22 11 15 85 0,
  r1 22 12 14 92 90,
  r16 22 13 13 86 83,
  r2 22 14 12 94 91,
  r3 22 14 12 0 0,
  r1 22 15 11 0 0,
  r3 22 20 6 0 0,
  r0 22 24 2 100 93,
  r0 22 25 1 89 87,
  r0 23 11 14 91 95,
  r16 23 13 12 93 97,
  r2 23 13 12 0 0]
theorem h48_3 : ScanLayer t3 sufficient3 l48_3 :=
  ScanLayer.of_check h49 h50 (by decide +kernel)

def l48_4 : List ScanRow := [
  r2 23 15 10 0 0,
  r2 23 19 6 0 0,
  r3 23 21 4 97 0,
  r3 23 23 2 99 0,
  r2 24 9 15 102 0,
  r0 24 10 14 107 103,
  r0 24 11 13 103 96,
  r0 24 12 12 109 104,
  r0 24 13 11 104 98,
  r2 24 14 10 111 105,
  r1 24 15 9 0 0,
  r2 24 18 6 113 106,
  r16 24 22 2 117 108,
  r16 24 23 1 105 101,
  r0 25 9 14 106 109,
  r0 25 11 12 108 111,
  r0 25 13 10 110 113,
  r1 25 15 8 112 115,
  r2 25 17 6 0 0,
  r16 25 19 4 114 117,
  r16 25 21 2 116 119,
  r2 26 7 15 119 0,
  r0 26 8 14 127 122,
  r0 26 9 13 120 110]
theorem h48_4 : ScanLayer t3 sufficient3 l48_4 :=
  ScanLayer.of_check h49 h50 (by decide +kernel)

def l48_5 : List ScanRow := [
  r0 26 10 12 129 123,
  r0 26 11 11 121 112,
  r0 26 12 10 131 124,
  r0 26 13 9 122 114,
  r0 26 14 8 134 125,
  r1 26 15 7 0 0,
  r2 26 16 6 136 126,
  r1 26 17 5 0 0,
  r25 26 17 5 123 116,
  r0 26 18 4 138 127,
  r0 26 19 3 124 118,
  r0 26 20 2 140 128,
  r0 26 21 1 125 120,
  r0 27 7 14 126 129,
  r0 27 9 12 128 131,
  r0 27 11 10 130 133,
  r0 27 13 8 132 135,
  r2 27 15 6 0 0,
  r3 27 17 4 137 0,
  r3 27 19 2 139 0,
  r0 28 6 14 147 138,
  r0 28 7 13 143 130,
  r0 28 8 12 149 139,
  r0 28 9 11 144 132]
theorem h48_5 : ScanLayer t3 sufficient3 l48_5 :=
  ScanLayer.of_check h49 h50 (by decide +kernel)

def l48_6 : List ScanRow := [
  r0 28 10 10 151 140,
  r0 28 11 9 145 134,
  r0 28 12 8 153 141,
  r0 28 13 7 146 136,
  r2 28 14 6 155 142,
  r0 29 7 12 148 144,
  r0 29 9 10 150 146,
  r0 29 11 8 152 148,
  r0 29 13 6 154 150,
  r0 30 6 12 163 154,
  r0 30 7 11 157 145,
  r0 30 8 10 165 155,
  r0 30 9 9 158 147,
  r0 30 10 8 167 156,
  r0 30 11 7 159 149,
  r0 30 12 6 169 157,
  r0 31 1 16 160 0,
  r0 31 5 12 162 0,
  r0 31 7 10 164 0,
  r0 31 9 8 166 0,
  r0 31 11 6 168 0]
theorem h48_6 : ScanLayer t3 sufficient3 l48_6 :=
  ScanLayer.of_check h49 h50 (by decide +kernel)

def l48 := l48_0 ++ l48_1 ++ l48_2 ++ l48_3 ++ l48_4 ++ l48_5 ++ l48_6
theorem h48 : ScanLayer t3 sufficient3 l48 := (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append h48_0 h48_1) h48_2) h48_3) h48_4) h48_5) h48_6)

def l47_0 : List ScanRow := [
  r0 6 14 27 2 6,
  r0 6 26 15 4 9,
  r0 7 9 31 0 0,
  r3 7 10 30 0 0,
  r3 7 11 29 5 3,
  r3 7 12 28 0 0,
  r3 7 13 27 6 5,
  r2 7 18 22 8 0,
  r2 7 23 17 0 0,
  r3 7 24 16 0 0,
  r3 7 25 15 7 8,
  r0 8 18 21 9 11,
  r2 9 14 24 14 0,
  r2 9 16 22 15 0,
  r0 9 17 21 11 10,
  r0 9 18 20 18 13,
  r6 9 19 19 12 12,
  r3 9 20 18 0 0,
  r0 10 16 21 16 17,
  r13 10 20 17 20 0,
  r0 10 22 15 22 21,
  r0 11 15 21 23 16,
  r0 11 16 20 28 22,
  r0 11 17 19 24 18]
theorem h47_0 : ScanLayer t3 sufficient3 l47_0 :=
  ScanLayer.of_check h48 h49 (by decide +kernel)

def l47_1 : List ScanRow := [
  r3 11 18 18 0 0,
  r2 11 19 17 0 0,
  r3 11 20 16 0 0,
  r3 11 21 15 25 20,
  r0 11 31 5 26 0,
  r0 12 20 15 30 30,
  r2 13 10 24 36 0,
  r0 13 15 19 32 25,
  r3 13 16 18 0 0,
  r3 13 17 17 33 27,
  r3 13 18 16 0 0,
  r3 13 19 15 34 29,
  r2 13 28 6 37 0,
  r2 13 29 5 0 0,
  r3 13 30 4 0 0,
  r3 13 31 3 35 0,
  r0 15 1 31 0 0,
  r0 15 2 30 41 37,
  r18 15 7 25 38 33,
  r1 15 7 25 38 0,
  r0 15 8 24 47 40,
  r0 15 15 17 39 36,
  r11 15 16 16 50 42,
  r2 15 25 7 0 0]
theorem h47_1 : ScanLayer t3 sufficient3 l47_1 :=
  ScanLayer.of_check h48 h49 (by decide +kernel)

def l47_2 : List ScanRow := [
  r0 16 2 29 42 47,
  r0 16 4 27 44 50,
  r0 16 6 25 46 53,
  r18 16 8 23 48 55,
  r11 16 16 15 51 58,
  r2 16 24 7 52 59,
  r0 17 1 29 53 46,
  r0 17 2 28 61 60,
  r0 17 3 27 54 48,
  r24 17 4 26 0 0,
  r24 17 5 25 55 51,
  r0 17 6 24 65 62,
  r18 17 7 23 56 54,
  r0 17 15 15 58 57,
  r0 17 24 6 68 65,
  r0 18 2 27 62 68,
  r0 18 4 25 64 70,
  r0 18 6 23 66 72,
  r1 18 14 15 0 0,
  r1 18 22 7 0 0,
  r0 19 2 26 72 74,
  r0 19 3 25 69 69,
  r0 19 4 24 74 75,
  r0 19 5 23 70 71]
theorem h47_2 : ScanLayer t3 sufficient3 l47_2 :=
  ScanLayer.of_check h48 h49 (by decide +kernel)

def l47_3 : List ScanRow := [
  r18 19 6 22 76 76,
  r4 19 6 22 77 0,
  r0 19 14 14 78 77,
  r2 19 21 7 0 0,
  r3 20 2 25 73 0,
  r3 20 4 23 75 0,
  r1 20 6 21 0 0,
  r1 20 12 15 0 0,
  r0 20 14 13 79 82,
  r2 20 20 7 80 83,
  r0 21 6 20 84 84,
  r1 21 12 14 86 85,
  r0 21 14 12 89 87,
  r1 21 15 11 81 0,
  r0 21 20 6 91 88,
  r2 22 10 15 85 91,
  r1 22 12 13 87 93,
  r0 22 14 11 90 95,
  r0 22 24 1 93 101,
  r2 23 9 15 0 0,
  r0 23 10 14 102 102,
  r0 23 11 13 94 92,
  r0 23 12 12 104 103,
  r0 23 13 11 96 94]
theorem h47_3 : ScanLayer t3 sufficient3 l47_3 :=
  ScanLayer.of_check h48 h49 (by decide +kernel)

def l47_4 : List ScanRow := [
  r2 23 14 10 106 0,
  r1 23 15 9 97 0,
  r2 23 18 6 108 0,
  r0 23 19 5 98 96,
  r3 23 20 4 0 0,
  r3 23 21 3 99 98,
  r3 23 22 2 0 0,
  r3 23 23 1 100 100,
  r2 24 8 15 101 106,
  r0 24 10 13 103 108,
  r0 24 12 11 105 110,
  r0 24 14 9 107 112,
  r16 24 22 1 110 118,
  r2 25 7 15 0 0,
  r0 25 8 14 119 119,
  r0 25 9 13 111 107,
  r0 25 10 12 121 120,
  r0 25 11 11 112 109,
  r0 25 12 10 123 121,
  r0 25 13 9 113 111,
  r0 25 14 8 125 122,
  r1 25 15 7 114 0,
  r2 25 16 6 127 0,
  r0 25 17 5 115 113]
theorem h47_4 : ScanLayer t3 sufficient3 l47_4 :=
  ScanLayer.of_check h48 h49 (by decide +kernel)

def l47_5 : List ScanRow := [
  r16 25 18 4 130 123,
  r16 25 19 3 116 115,
  r0 25 20 2 132 124,
  r16 25 21 1 117 117,
  r2 26 6 15 118 126,
  r0 26 8 13 120 128,
  r0 26 10 11 122 130,
  r0 26 12 9 124 132,
  r0 26 14 7 126 135,
  r0 26 16 5 128 137,
  r0 26 18 3 131 139,
  r0 26 20 1 133 141,
  r0 27 6 14 141 142,
  r0 27 7 13 134 127,
  r0 27 8 12 143 143,
  r0 27 9 11 135 129,
  r0 27 10 10 145 144,
  r0 27 11 9 136 131,
  r0 27 12 8 147 145,
  r0 27 13 7 137 133,
  r2 27 14 6 149 0,
  r0 27 15 5 138 136,
  r3 27 16 4 0 0,
  r3 27 17 3 139 138]
theorem h47_5 : ScanLayer t3 sufficient3 l47_5 :=
  ScanLayer.of_check h48 h49 (by decide +kernel)

def l47_6 : List ScanRow := [
  r3 27 18 2 0 0,
  r3 27 19 1 140 140,
  r0 28 6 13 142 148,
  r0 28 8 11 144 150,
  r0 28 10 9 146 152,
  r0 28 12 7 148 154,
  r0 29 6 12 154 156,
  r0 29 7 11 150 149,
  r0 29 8 10 156 157,
  r0 29 9 9 151 151,
  r0 29 10 8 158 158,
  r0 29 11 7 152 153,
  r0 29 12 6 160 159,
  r0 30 6 11 155 164,
  r0 30 8 9 157 166,
  r0 30 10 7 159 168,
  r0 31 1 15 161 161,
  r0 31 2 14 0 0,
  r0 31 5 11 162 163,
  r0 31 6 10 0 0,
  r0 31 7 9 163 165,
  r0 31 8 8 0 0,
  r0 31 9 7 164 167,
  r0 31 10 6 0 0]
theorem h47_6 : ScanLayer t3 sufficient3 l47_6 :=
  ScanLayer.of_check h48 h49 (by decide +kernel)

def l47 := l47_0 ++ l47_1 ++ l47_2 ++ l47_3 ++ l47_4 ++ l47_5 ++ l47_6
theorem h47 : ScanLayer t3 sufficient3 l47 := (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append h47_0 h47_1) h47_2) h47_3) h47_4) h47_5) h47_6)

def l46_0 : List ScanRow := [
  r0 6 12 28 6 6,
  r0 6 13 27 1 1,
  r0 6 24 16 10 7,
  r0 6 25 15 2 3,
  r3 7 9 30 3 0,
  r3 7 11 28 5 0,
  r2 7 15 24 0 0,
  r2 7 17 22 0 0,
  r3 7 23 16 9 0,
  r2 8 14 24 13 10,
  r2 8 16 22 14 11,
  r0 8 17 21 12 8,
  r0 8 18 20 16 13,
  r1 8 20 18 18 0,
  r2 9 13 24 0 0,
  r2 9 15 22 0 0,
  r0 9 17 20 15 17,
  r13 9 19 18 17 0,
  r7 10 12 24 0 0,
  r0 10 15 21 19 15,
  r0 10 16 20 23 24,
  r1 10 17 19 0 0,
  r3 10 18 18 0 0,
  r13 10 19 17 20 19]
theorem h46_0 : ScanLayer t3 sufficient3 l46_0 :=
  ScanLayer.of_check h47 h48 (by decide +kernel)

def l46_1 : List ScanRow := [
  r0 10 20 16 27 25,
  r0 10 21 15 21 21,
  r2 11 11 24 0 0,
  r0 11 15 20 22 27,
  r3 11 17 18 24 0,
  r3 11 19 16 26 0,
  r3 11 31 4 29 0,
  r2 12 10 24 31 31,
  r0 12 18 16 35 34,
  r0 12 19 15 30 29,
  r3 12 28 6 0 0,
  r3 13 15 18 32 0,
  r3 13 17 16 34 0,
  r2 13 27 6 0 0,
  r3 13 29 4 38 0,
  r3 13 31 2 40 0,
  r0 15 1 30 41 40,
  r18 15 7 24 43 45,
  r1 15 7 24 44 46,
  r11 15 15 16 46 49,
  r0 15 25 6 48 52,
  r0 16 1 29 49 41,
  r0 16 2 28 56 54,
  r0 16 3 27 50 43]
theorem h46_1 : ScanLayer t3 sufficient3 l46_1 :=
  ScanLayer.of_check h47 h48 (by decide +kernel)

def l46_2 : List ScanRow := [
  r11 16 4 26 58 55,
  r1 16 5 25 0 0,
  r0 16 6 24 60 57,
  r18 16 7 23 52 47,
  r11 16 15 15 53 50,
  r0 16 24 6 63 59,
  r0 17 1 28 55 60,
  r0 17 3 26 57 62,
  r24 17 5 24 59 0,
  r18 17 7 22 61 66,
  r0 17 15 14 62 67,
  r0 18 1 27 64 61,
  r0 18 2 26 69 69,
  r0 18 3 25 65 63,
  r2 18 4 24 71 70,
  r0 18 5 23 66 65,
  r18 18 6 22 73 71,
  r2 18 13 15 67 0,
  r1 18 14 14 75 0,
  r1 18 15 13 0 0,
  r2 18 21 7 68 0,
  r0 19 3 24 70 73,
  r0 19 5 22 72 75,
  r0 19 21 6 76 80]
theorem h46_2 : ScanLayer t3 sufficient3 l46_2 :=
  ScanLayer.of_check h47 h48 (by decide +kernel)

def l46_3 : List ScanRow := [
  r3 20 2 24 0 0,
  r3 20 3 23 78 74,
  r3 20 4 22 0 0,
  r0 20 5 21 79 77,
  r1 20 6 20 83 0,
  r2 20 11 15 80 0,
  r1 20 12 14 84 0,
  r0 20 14 12 85 82,
  r1 20 15 11 0 0,
  r0 20 20 6 87 83,
  r2 21 11 14 0 0,
  r2 21 15 10 0 0,
  r1 21 15 10 86 90,
  r2 22 9 15 88 0,
  r0 22 10 14 93 94,
  r0 22 11 13 89 86,
  r2 22 12 12 95 96,
  r1 22 12 12 95 95,
  r0 22 13 11 90 88,
  r2 22 14 10 97 97,
  r3 22 14 10 0 0,
  r1 22 15 9 0 0,
  r0 22 22 2 103 100,
  r0 22 23 1 91 92]
theorem h46_3 : ScanLayer t3 sufficient3 l46_3 :=
  ScanLayer.of_check h47 h48 (by decide +kernel)

def l46_4 : List ScanRow := [
  r0 23 9 14 92 101,
  r0 23 11 12 94 103,
  r0 23 13 10 96 105,
  r1 23 15 8 98 107,
  r2 23 17 6 0 0,
  r3 23 19 4 100 0,
  r3 23 21 2 102 0,
  r2 24 7 15 105 0,
  r0 24 8 14 111 111,
  r0 24 9 13 106 102,
  r0 24 10 12 113 112,
  r0 24 11 11 107 104,
  r0 24 12 10 115 113,
  r0 24 13 9 108 106,
  r0 24 14 8 117 114,
  r1 24 15 7 0 0,
  r2 24 16 6 119 115,
  r16 24 20 2 123 117,
  r16 24 21 1 109 109,
  r0 25 7 14 110 118,
  r0 25 9 12 112 120,
  r0 25 11 10 114 122,
  r0 25 13 8 116 124,
  r2 25 15 6 0 0]
theorem h46_4 : ScanLayer t3 sufficient3 l46_4 :=
  ScanLayer.of_check h47 h48 (by decide +kernel)

def l46_5 : List ScanRow := [
  r16 25 17 4 120 129,
  r1 25 17 4 120 128,
  r16 25 19 2 122 131,
  r0 26 6 14 133 134,
  r0 26 7 13 126 119,
  r0 26 8 12 135 135,
  r0 26 9 11 127 121,
  r0 26 10 10 137 136,
  r0 26 11 9 128 123,
  r0 26 12 8 139 137,
  r0 26 13 7 129 125,
  r2 26 14 6 141 138,
  r0 26 15 5 130 127,
  r0 26 16 4 143 139,
  r0 26 17 3 131 130,
  r0 26 18 2 145 140,
  r0 26 19 1 132 132,
  r0 27 7 12 134 142,
  r0 27 9 10 136 144,
  r0 27 11 8 138 146,
  r0 27 13 6 140 148,
  r3 27 15 4 142 0,
  r3 27 17 2 144 0,
  r0 28 6 12 151 150]
theorem h46_5 : ScanLayer t3 sufficient3 l46_5 :=
  ScanLayer.of_check h47 h48 (by decide +kernel)

def l46_6 : List ScanRow := [
  r0 28 7 11 148 143,
  r0 28 8 10 153 151,
  r0 28 9 9 149 145,
  r0 28 10 8 155 152,
  r0 28 11 7 150 147,
  r0 28 12 6 157 153,
  r0 29 7 10 152 155,
  r0 29 9 8 154 157,
  r0 29 11 6 156 159,
  r0 30 6 10 164 163,
  r0 30 7 9 159 156,
  r0 30 8 8 166 164,
  r0 30 9 7 160 158,
  r0 30 10 6 168 165,
  r0 31 1 14 161 0,
  r0 31 5 10 163 0,
  r0 31 7 8 165 0,
  r0 31 9 6 167 0]
theorem h46_6 : ScanLayer t3 sufficient3 l46_6 :=
  ScanLayer.of_check h47 h48 (by decide +kernel)

def l46 := l46_0 ++ l46_1 ++ l46_2 ++ l46_3 ++ l46_4 ++ l46_5 ++ l46_6
theorem h46 : ScanLayer t3 sufficient3 l46 := (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append h46_0 h46_1) h46_2) h46_3) h46_4) h46_5) h46_6)

def l45_0 : List ScanRow := [
  r0 6 12 27 2 7,
  r0 6 24 15 4 11,
  r0 7 7 31 0 0,
  r3 7 8 30 0 0,
  r3 7 9 29 5 4,
  r3 7 10 28 0 0,
  r3 7 11 27 6 6,
  r2 7 14 24 10 0,
  r1 7 15 23 7 0,
  r2 7 16 22 11 0,
  r0 7 17 21 8 8,
  r0 7 18 20 13 12,
  r2 7 21 17 0 0,
  r3 7 22 16 0 0,
  r3 7 23 15 9 10,
  r0 8 16 21 12 15,
  r1 8 20 17 0 0,
  r12 9 12 24 19 0,
  r0 9 15 21 16 14,
  r0 9 16 20 21 19,
  r0 9 17 19 17 16,
  r3 9 18 18 0 0,
  r13 9 19 17 18 18,
  r3 9 20 16 0 0]
theorem h45_0 : ScanLayer t3 sufficient3 l45_0 :=
  ScanLayer.of_check h46 h47 (by decide +kernel)

def l45_1 : List ScanRow := [
  r0 10 16 19 22 24,
  r13 10 18 17 24 0,
  r0 10 20 15 26 28,
  r2 11 10 24 32 0,
  r0 11 15 19 28 23,
  r3 11 16 18 0 0,
  r3 11 17 17 29 25,
  r3 11 18 16 0 0,
  r3 11 19 15 30 27,
  r2 11 28 6 35 0,
  r2 11 29 5 0 0,
  r3 11 30 4 0 0,
  r3 11 31 3 31 0,
  r0 12 18 15 34 36,
  r3 13 15 17 36 33,
  r3 13 16 16 0 0,
  r3 13 17 15 37 35,
  r0 13 27 5 38 37,
  r3 13 28 4 0 0,
  r3 13 29 3 39 39,
  r3 13 30 2 0 0,
  r3 13 31 1 40 0,
  r0 15 1 29 41 42,
  r0 15 2 28 47 49]
theorem h45_1 : ScanLayer t3 sufficient3 l45_1 :=
  ScanLayer.of_check h46 h47 (by decide +kernel)

def l45_2 : List ScanRow := [
  r0 15 6 24 51 51,
  r18 15 7 23 42 45,
  r11 15 15 15 44 47,
  r0 15 24 6 54 54,
  r0 16 2 27 48 57,
  r11 16 4 25 50 59,
  r18 16 6 23 52 61,
  r1 16 6 23 0 0,
  r1 16 14 15 0 0,
  r1 16 22 7 0 0,
  r0 17 1 27 55 56,
  r0 17 2 26 61 64,
  r24 17 3 25 56 58,
  r19 17 4 24 0 0,
  r24 17 5 23 57 60,
  r18 17 6 22 65 66,
  r19 17 6 22 0 0,
  r2 17 13 15 0 0,
  r1 17 14 14 67 67,
  r1 17 15 13 59 0,
  r2 17 21 7 0 0,
  r0 18 2 25 62 70,
  r0 18 4 23 64 72,
  r1 18 12 15 0 0]
theorem h45_2 : ScanLayer t3 sufficient3 l45_2 :=
  ScanLayer.of_check h46 h47 (by decide +kernel)

def l45_3 : List ScanRow := [
  r1 18 14 13 0 0,
  r2 18 20 7 69 76,
  r0 19 2 24 73 77,
  r0 19 3 23 70 71,
  r0 19 4 22 75 78,
  r0 19 5 21 71 74,
  r1 19 6 20 77 79,
  r2 19 11 15 0 0,
  r1 19 12 14 79 80,
  r0 19 14 12 80 81,
  r0 19 20 6 82 82,
  r3 20 2 23 74 0,
  r3 20 4 21 76 0,
  r1 20 10 15 0 0,
  r1 20 12 13 0 0,
  r0 20 14 11 81 86,
  r0 21 10 14 87 88,
  r0 21 11 13 83 84,
  r2 21 12 12 89 0,
  r1 21 12 12 90 89,
  r0 21 14 10 93 90,
  r1 21 15 9 84 0,
  r2 22 8 15 86 92,
  r0 22 10 13 88 94]
theorem h45_3 : ScanLayer t3 sufficient3 l45_3 :=
  ScanLayer.of_check h46 h47 (by decide +kernel)

def l45_4 : List ScanRow := [
  r0 22 12 11 91 96,
  r0 22 14 9 94 98,
  r0 22 22 1 96 104,
  r2 23 7 15 0 0,
  r0 23 8 14 105 105,
  r0 23 9 13 97 93,
  r0 23 10 12 107 106,
  r0 23 11 11 98 95,
  r0 23 12 10 109 107,
  r0 23 13 9 99 97,
  r0 23 14 8 111 108,
  r1 23 15 7 100 0,
  r2 23 16 6 113 0,
  r0 23 17 5 101 99,
  r3 23 18 4 0 0,
  r3 23 19 3 102 101,
  r3 23 20 2 0 0,
  r3 23 21 1 103 103,
  r2 24 6 15 104 110,
  r0 24 8 13 106 112,
  r0 24 10 11 108 114,
  r0 24 12 9 110 116,
  r0 24 14 7 112 118,
  r16 24 20 1 115 124]
theorem h45_4 : ScanLayer t3 sufficient3 l45_4 :=
  ScanLayer.of_check h46 h47 (by decide +kernel)

def l45_5 : List ScanRow := [
  r0 25 6 14 124 125,
  r0 25 7 13 116 111,
  r0 25 8 12 126 126,
  r0 25 9 11 117 113,
  r0 25 10 10 128 127,
  r0 25 11 9 118 115,
  r0 25 12 8 130 128,
  r0 25 13 7 119 117,
  r2 25 14 6 132 0,
  r0 25 15 5 120 119,
  r0 25 16 4 134 130,
  r16 25 17 3 121 121,
  r1 25 17 3 122 0,
  r0 25 18 2 136 131,
  r16 25 19 1 123 123,
  r0 26 6 13 125 134,
  r0 26 8 11 127 136,
  r0 26 10 9 129 138,
  r0 26 12 7 131 140,
  r0 26 14 5 133 142,
  r0 26 16 3 135 144,
  r0 26 18 1 137 146,
  r0 27 6 12 144 147,
  r0 27 7 11 138 135]
theorem h45_5 : ScanLayer t3 sufficient3 l45_5 :=
  ScanLayer.of_check h46 h47 (by decide +kernel)

def l45_6 : List ScanRow := [
  r0 27 8 10 146 148,
  r0 27 9 9 139 137,
  r0 27 10 8 148 149,
  r0 27 11 7 140 139,
  r0 27 12 6 150 150,
  r0 27 13 5 141 141,
  r3 27 14 4 0 0,
  r3 27 15 3 142 143,
  r3 27 16 2 0 0,
  r3 27 17 1 143 145,
  r0 28 6 11 145 152,
  r0 28 8 9 147 154,
  r0 28 10 7 149 156,
  r0 29 6 10 154 158,
  r0 29 7 9 151 153,
  r0 29 8 8 156 159,
  r0 29 9 7 152 155,
  r0 29 10 6 158 160,
  r0 30 8 7 157 167,
  r0 31 1 13 159 162,
  r0 31 2 12 0 0,
  r0 31 5 9 160 164,
  r0 31 6 8 0 0,
  r0 31 7 7 161 166]
theorem h45_6 : ScanLayer t3 sufficient3 l45_6 :=
  ScanLayer.of_check h46 h47 (by decide +kernel)

def l45_7 : List ScanRow := [
  r0 31 8 6 0 0]
theorem h45_7 : ScanLayer t3 sufficient3 l45_7 :=
  ScanLayer.of_check h46 h47 (by decide +kernel)

def l45 := l45_0 ++ l45_1 ++ l45_2 ++ l45_3 ++ l45_4 ++ l45_5 ++ l45_6 ++ l45_7
theorem h45 : ScanLayer t3 sufficient3 l45 := (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append h45_0 h45_1) h45_2) h45_3) h45_4) h45_5) h45_6) h45_7)

def l44_0 : List ScanRow := [
  r0 6 10 28 6 6,
  r0 6 11 27 1 1,
  r2 6 14 24 8 7,
  r1 6 15 23 0 0,
  r0 6 22 16 14 9,
  r0 6 23 15 2 3,
  r3 7 7 30 3 0,
  r3 7 9 28 5 0,
  r2 7 13 24 0 0,
  r2 7 15 22 0 0,
  r0 7 17 20 11 12,
  r3 7 21 16 13 0,
  r2 7 31 6 0 0,
  r12 8 12 24 18 15,
  r0 8 15 21 16 11,
  r0 8 16 20 20 17,
  r1 8 17 19 0 0,
  r6 8 18 18 22 18,
  r0 8 19 17 17 14,
  r1 8 20 16 24 0,
  r2 9 11 24 0 0,
  r0 9 15 20 19 20,
  r1 9 17 18 21 22,
  r3 9 17 18 21 0]
theorem h44_0 : ScanLayer t3 sufficient3 l44_0 :=
  ScanLayer.of_check h45 h46 (by decide +kernel)

def l44_1 : List ScanRow := [
  r13 9 19 16 23 0,
  r2 9 29 6 0 0,
  r2 10 10 24 28 27,
  r0 10 15 19 25 21,
  r0 10 16 18 30 29,
  r13 10 17 17 26 23,
  r0 10 18 16 32 30,
  r0 10 19 15 27 25,
  r3 10 28 6 0 0,
  r3 11 15 18 29 0,
  r3 11 17 16 31 0,
  r2 11 27 6 0 0,
  r3 11 29 4 35 0,
  r3 11 31 2 37 0,
  r0 12 16 16 40 37,
  r0 12 17 15 38 33,
  r0 12 30 2 45 40,
  r0 12 31 1 0 0,
  r2 13 7 24 0 0,
  r3 13 15 16 39 0,
  r2 13 25 6 0 0,
  r3 13 27 4 42 0,
  r3 13 29 2 44 0,
  r0 14 6 24 49 43]
theorem h44_1 : ScanLayer t3 sufficient3 l44_1 :=
  ScanLayer.of_check h45 h46 (by decide +kernel)

def l44_2 : List ScanRow := [
  r0 14 24 6 52 45,
  r0 15 1 28 47 46,
  r18 15 7 22 50 52,
  r11 15 15 14 51 53,
  r0 16 1 27 53 47,
  r0 16 2 26 60 56,
  r11 16 3 25 54 49,
  r11 16 4 24 62 57,
  r0 16 5 23 56 51,
  r18 16 6 22 64 58,
  r2 16 13 15 57 0,
  r1 16 14 14 67 0,
  r1 16 15 13 0 0,
  r2 16 21 7 58 0,
  r0 17 1 26 59 60,
  r19 17 3 24 61 0,
  r19 17 5 22 63 0,
  r0 17 13 14 66 66,
  r1 17 15 12 68 68,
  r0 17 21 6 69 69,
  r0 18 1 25 70 61,
  r0 18 2 24 75 70,
  r0 18 3 23 71 63,
  r0 18 4 22 77 71]
theorem h44_2 : ScanLayer t3 sufficient3 l44_2 :=
  ScanLayer.of_check h45 h46 (by decide +kernel)

def l44_3 : List ScanRow := [
  r1 18 5 21 0 0,
  r1 18 6 20 79 0,
  r2 18 11 15 72 0,
  r1 18 12 14 81 0,
  r0 18 13 13 73 67,
  r1 18 14 12 82 0,
  r1 18 15 11 0 0,
  r0 18 20 6 83 72,
  r0 19 3 22 76 74,
  r0 19 5 20 78 76,
  r0 19 11 14 80 78,
  r2 19 15 10 0 0,
  r3 20 2 22 0 0,
  r3 20 3 21 85 75,
  r3 20 4 20 0 0,
  r2 20 9 15 86 0,
  r2 20 10 14 89 83,
  r1 20 10 14 89 0,
  r0 20 11 13 87 79,
  r1 20 12 12 92 0,
  r0 20 14 10 93 85,
  r1 20 15 9 0 0,
  r2 21 9 14 0 0,
  r0 21 11 12 90 88]
theorem h44_3 : ScanLayer t3 sufficient3 l44_3 :=
  ScanLayer.of_check h45 h46 (by decide +kernel)

def l44_4 : List ScanRow := [
  r2 21 13 10 0 0,
  r1 21 15 8 94 94,
  r2 22 7 15 95 0,
  r0 22 8 14 101 97,
  r0 22 9 13 96 87,
  r0 22 10 12 103 98,
  r0 22 11 11 97 89,
  r0 22 12 10 105 99,
  r0 22 13 9 98 92,
  r0 22 14 8 107 100,
  r1 22 15 7 0 0,
  r0 22 20 2 113 103,
  r0 22 21 1 99 95,
  r0 23 7 14 100 104,
  r0 23 9 12 102 106,
  r0 23 11 10 104 108,
  r0 23 13 8 106 110,
  r2 23 15 6 0 0,
  r3 23 17 4 110 0,
  r3 23 19 2 112 0,
  r0 24 6 14 121 116,
  r0 24 7 13 116 105,
  r0 24 8 12 123 117,
  r0 24 9 11 117 107]
theorem h44_4 : ScanLayer t3 sufficient3 l44_4 :=
  ScanLayer.of_check h45 h46 (by decide +kernel)

def l44_5 : List ScanRow := [
  r0 24 10 10 125 118,
  r0 24 11 9 118 109,
  r0 24 12 8 127 119,
  r0 24 13 7 119 111,
  r2 24 14 6 129 120,
  r1 24 15 5 0 0,
  r16 24 18 2 134 123,
  r16 24 19 1 120 114,
  r0 25 7 12 122 125,
  r0 25 9 10 124 127,
  r0 25 11 8 126 129,
  r0 25 13 6 128 131,
  r0 25 15 4 130 133,
  r16 25 17 2 132 135,
  r1 25 17 2 133 135,
  r0 26 6 12 143 138,
  r0 26 7 11 137 126,
  r0 26 8 10 145 139,
  r0 26 9 9 138 128,
  r0 26 10 8 147 140,
  r0 26 11 7 139 130,
  r0 26 12 6 149 141,
  r0 26 13 5 140 132,
  r0 26 14 4 151 142]
theorem h44_5 : ScanLayer t3 sufficient3 l44_5 :=
  ScanLayer.of_check h45 h46 (by decide +kernel)

def l44_6 : List ScanRow := [
  r0 26 15 3 141 134,
  r0 26 16 2 153 143,
  r0 26 17 1 142 136,
  r0 27 7 10 144 145,
  r0 27 9 8 146 147,
  r0 27 11 6 148 149,
  r3 27 13 4 150 0,
  r3 27 15 2 152 0,
  r0 28 6 10 158 151,
  r0 28 7 9 156 146,
  r0 28 8 8 160 152,
  r0 28 9 7 157 148,
  r0 28 10 6 162 153,
  r0 29 7 8 159 155,
  r0 29 9 6 161 157,
  r0 30 7 7 163 156,
  r0 30 8 6 169 162,
  r0 31 1 12 164 0,
  r0 31 5 8 166 0,
  r0 31 7 6 168 0]
theorem h44_6 : ScanLayer t3 sufficient3 l44_6 :=
  ScanLayer.of_check h45 h46 (by decide +kernel)

def l44 := l44_0 ++ l44_1 ++ l44_2 ++ l44_3 ++ l44_4 ++ l44_5 ++ l44_6
theorem h44 : ScanLayer t3 sufficient3 l44 := (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append h44_0 h44_1) h44_2) h44_3) h44_4) h44_5) h44_6)

def l43_0 : List ScanRow := [
  r0 6 10 27 2 7,
  r0 6 14 23 4 9,
  r0 6 22 15 6 15,
  r3 7 7 29 7 4,
  r3 7 8 28 0 0,
  r3 7 9 27 8 6,
  r12 7 12 24 14 0,
  r0 7 13 23 9 8,
  r0 7 15 21 10 10,
  r0 7 16 20 16 16,
  r0 7 17 19 11 12,
  r3 7 18 18 0 0,
  r2 7 19 17 0 0,
  r1 7 20 16 20 17,
  r3 7 20 16 0 0,
  r3 7 21 15 12 14,
  r0 7 31 5 13 0,
  r0 8 16 19 17 21,
  r6 8 18 17 19 23,
  r1 8 20 15 0 0,
  r2 9 10 24 27 0,
  r0 9 15 19 22 20,
  r0 9 16 18 29 25,
  r3 9 17 17 24 22]
theorem h43_0 : ScanLayer t3 sufficient3 l43_0 :=
  ScanLayer.of_check h44 h45 (by decide +kernel)

def l43_1 : List ScanRow := [
  r3 9 18 16 0 0,
  r13 9 19 15 25 24,
  r2 9 28 6 33 0,
  r13 10 16 17 30 0,
  r0 10 18 15 32 33,
  r3 11 15 17 34 30,
  r3 11 16 16 0 0,
  r3 11 17 15 35 32,
  r0 11 27 5 36 34,
  r3 11 28 4 0 0,
  r3 11 29 3 37 36,
  r3 11 30 2 0 0,
  r3 11 31 1 38 0,
  r0 12 16 15 40 41,
  r0 12 30 1 42 46,
  r2 13 6 24 48 0,
  r3 13 15 15 44 40,
  r2 13 24 6 49 0,
  r2 13 25 5 0 0,
  r3 13 26 4 0 0,
  r3 13 27 3 46 43,
  r3 13 28 2 0 0,
  r3 13 29 1 47 45,
  r0 15 1 27 50 48]
theorem h43_1 : ScanLayer t3 sufficient3 l43_1 :=
  ScanLayer.of_check h44 h45 (by decide +kernel)

def l43_2 : List ScanRow := [
  r0 15 2 26 54 53,
  r18 15 6 22 58 55,
  r22 15 7 21 51 0,
  r2 15 13 15 0 0,
  r1 15 14 14 60 57,
  r23 15 15 13 52 0,
  r2 15 21 7 0 0,
  r11 16 2 25 55 61,
  r11 16 4 23 57 63,
  r2 16 12 15 59 66,
  r0 16 14 13 61 68,
  r2 16 20 7 62 69,
  r0 17 1 25 63 60,
  r0 17 2 24 70 70,
  r2 17 3 23 0 0,
  r19 17 3 23 64 62,
  r0 17 4 22 72 71,
  r19 17 5 21 65 65,
  r3 17 6 20 0 0,
  r2 17 11 15 0 0,
  r1 17 12 14 76 72,
  r0 17 13 13 66 67,
  r1 17 14 12 78 73,
  r1 17 15 11 67 0]
theorem h43_2 : ScanLayer t3 sufficient3 l43_2 :=
  ScanLayer.of_check h44 h45 (by decide +kernel)

def l43_3 : List ScanRow := [
  r0 17 20 6 80 74,
  r0 18 2 23 71 76,
  r0 18 4 21 73 78,
  r1 18 6 19 0 0,
  r2 18 10 15 75 80,
  r1 18 12 13 0 0,
  r1 18 14 11 0 0,
  r0 19 2 22 85 84,
  r0 19 3 21 81 77,
  r0 19 4 20 87 85,
  r0 19 5 19 82 79,
  r3 19 6 18 0 0,
  r2 19 9 15 0 0,
  r1 19 10 14 90 86,
  r0 19 11 13 83 81,
  r1 19 12 12 92 87,
  r0 19 14 10 93 88,
  r1 19 15 9 84 0,
  r3 20 2 21 86 0,
  r5 20 8 15 88 0,
  r0 20 10 13 91 90,
  r1 20 12 11 0 0,
  r0 20 14 9 94 94,
  r0 21 8 14 100 95]
theorem h43_3 : ScanLayer t3 sufficient3 l43_3 :=
  ScanLayer.of_check h44 h45 (by decide +kernel)

def l43_4 : List ScanRow := [
  r0 21 9 13 95 89,
  r0 21 10 12 102 96,
  r0 21 11 11 96 91,
  r0 21 12 10 104 97,
  r0 21 13 9 97 93,
  r0 21 14 8 106 98,
  r1 21 15 7 98 0,
  r2 22 6 15 99 100,
  r0 22 8 13 101 102,
  r0 22 10 11 103 104,
  r0 22 12 9 105 106,
  r0 22 14 7 107 108,
  r0 22 20 1 109 114,
  r0 23 6 14 117 115,
  r0 23 7 13 110 101,
  r0 23 8 12 119 116,
  r0 23 9 11 111 103,
  r0 23 10 10 121 117,
  r0 23 11 9 112 105,
  r0 23 12 8 123 118,
  r0 23 13 7 113 107,
  r2 23 14 6 125 0,
  r0 23 15 5 114 109,
  r3 23 16 4 0 0]
theorem h43_4 : ScanLayer t3 sufficient3 l43_4 :=
  ScanLayer.of_check h44 h45 (by decide +kernel)

def l43_5 : List ScanRow := [
  r3 23 17 3 115 111,
  r3 23 18 2 0 0,
  r3 23 19 1 116 113,
  r0 24 6 13 118 122,
  r0 24 8 11 120 124,
  r0 24 10 9 122 126,
  r0 24 12 7 124 128,
  r0 24 14 5 126 130,
  r16 24 18 1 128 135,
  r0 25 6 12 136 136,
  r0 25 7 11 129 123,
  r0 25 8 10 138 137,
  r0 25 9 9 130 125,
  r0 25 10 8 140 138,
  r0 25 11 7 131 127,
  r0 25 12 6 142 139,
  r0 25 13 5 132 129,
  r0 25 14 4 144 140,
  r0 25 15 3 133 131,
  r0 25 16 2 146 141,
  r16 25 17 1 134 134,
  r0 26 6 11 137 144,
  r0 26 8 9 139 146,
  r0 26 10 7 141 148]
theorem h43_5 : ScanLayer t3 sufficient3 l43_5 :=
  ScanLayer.of_check h44 h45 (by decide +kernel)

def l43_6 : List ScanRow := [
  r0 26 12 5 143 150,
  r0 26 14 3 145 152,
  r0 26 16 1 147 154,
  r0 27 6 10 153 155,
  r0 27 7 9 148 145,
  r0 27 8 8 155 156,
  r0 27 9 7 149 147,
  r0 27 10 6 157 157,
  r0 27 11 5 150 149,
  r3 27 12 4 0 0,
  r3 27 13 3 151 151,
  r3 27 14 2 0 0,
  r3 27 15 1 152 153,
  r0 28 8 7 156 161,
  r0 29 7 7 158 160,
  r0 29 8 6 161 163,
  r0 30 6 7 160 168,
  r0 31 1 11 162 165,
  r0 31 2 10 0 0,
  r0 31 5 7 163 167,
  r0 31 6 6 0 0]
theorem h43_6 : ScanLayer t3 sufficient3 l43_6 :=
  ScanLayer.of_check h44 h45 (by decide +kernel)

def l43 := l43_0 ++ l43_1 ++ l43_2 ++ l43_3 ++ l43_4 ++ l43_5 ++ l43_6
theorem h43 : ScanLayer t3 sufficient3 l43 := (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append h43_0 h43_1) h43_2) h43_3) h43_4) h43_5) h43_6)

def l42_0 : List ScanRow := [
  r0 6 8 28 5 8,
  r0 6 9 27 1 1,
  r12 6 12 24 7 9,
  r0 6 13 23 2 3,
  r0 6 20 16 15 12,
  r0 6 21 15 3 5,
  r3 7 7 28 4 0,
  r2 7 11 24 0 0,
  r0 7 15 20 9 15,
  r3 7 17 18 11 0,
  r0 7 19 16 13 19,
  r3 7 31 4 17 0,
  r2 8 10 24 21 21,
  r0 8 15 19 18 16,
  r0 8 16 18 23 23,
  r6 8 17 17 19 18,
  r6 8 18 16 25 25,
  r0 8 19 15 20 20,
  r2 8 28 6 27 26,
  r2 9 9 24 0 0,
  r0 9 15 18 22 28,
  r3 9 17 16 24 0,
  r3 10 8 24 0 0,
  r13 10 15 17 28 29]
theorem h42_0 : ScanLayer t3 sufficient3 l42_0 :=
  ScanLayer.of_check h43 h44 (by decide +kernel)

def l42_1 : List ScanRow := [
  r0 10 16 16 31 35,
  r0 10 17 15 29 31,
  r0 10 30 2 36 38,
  r0 10 31 1 0 0,
  r2 11 7 24 0 0,
  r3 11 15 16 30 0,
  r3 11 27 4 33 0,
  r3 11 29 2 35 0,
  r2 12 6 24 40 43,
  r0 12 15 15 38 39,
  r2 12 24 6 42 45,
  r0 12 28 2 46 47,
  r0 12 29 1 39 41,
  r2 13 7 22 0 0,
  r2 13 23 6 0 0,
  r3 13 25 4 43 0,
  r3 13 27 2 45 0,
  r18 14 6 22 50 51,
  r1 14 7 21 0 0,
  r0 15 1 26 48 53,
  r21 15 7 20 51 0,
  r0 15 13 14 52 59,
  r4 15 15 12 54 61,
  r0 15 21 6 55 62]
theorem h42_1 : ScanLayer t3 sufficient3 l42_1 :=
  ScanLayer.of_check h43 h44 (by decide +kernel)

def l42_2 : List ScanRow := [
  r11 16 1 25 56 54,
  r11 16 2 24 62 64,
  r11 16 3 23 57 56,
  r11 16 4 22 65 65,
  r1 16 5 21 0 0,
  r1 16 6 20 67 0,
  r2 16 11 15 58 0,
  r1 16 12 14 69 0,
  r0 16 13 13 59 60,
  r1 16 14 12 71 0,
  r1 16 15 11 0 0,
  r0 16 20 6 73 68,
  r0 17 1 24 61 69,
  r0 17 3 22 63 71,
  r19 17 5 20 66 0,
  r0 17 11 14 68 75,
  r0 17 13 12 70 77,
  r1 17 15 10 72 79,
  r0 18 1 23 74 70,
  r0 18 2 22 80 81,
  r0 18 3 21 75 72,
  r0 18 4 20 82 82,
  r0 18 5 19 76 74,
  r1 18 6 18 84 0]
theorem h42_2 : ScanLayer t3 sufficient3 l42_2 :=
  ScanLayer.of_check h43 h44 (by decide +kernel)

def l42_3 : List ScanRow := [
  r2 18 9 15 77 0,
  r1 18 10 14 86 0,
  r0 18 11 13 78 76,
  r1 18 12 12 88 0,
  r0 18 13 11 79 78,
  r2 18 14 10 89 84,
  r1 18 14 10 89 0,
  r1 18 15 9 0 0,
  r0 19 3 20 81 86,
  r3 19 5 18 83 0,
  r0 19 9 14 85 88,
  r0 19 11 12 87 91,
  r2 19 13 10 0 0,
  r1 19 15 8 90 94,
  r3 20 2 20 0 0,
  r5 20 7 15 92 0,
  r2 20 8 14 96 95,
  r3 20 8 14 0 0,
  r0 20 9 13 93 89,
  r0 20 10 12 98 96,
  r0 20 11 11 94 92,
  r2 20 12 10 100 97,
  r1 20 12 10 100 0,
  r0 20 13 9 95 93]
theorem h42_3 : ScanLayer t3 sufficient3 l42_3 :=
  ScanLayer.of_check h43 h44 (by decide +kernel)

def l42_4 : List ScanRow := [
  r0 20 14 8 102 98,
  r1 20 15 7 0 0,
  r2 21 7 14 0 0,
  r0 21 9 12 97 101,
  r0 21 11 10 99 103,
  r0 21 13 8 101 105,
  r1 21 15 6 103 107,
  r0 22 6 14 110 110,
  r0 22 7 13 105 100,
  r0 22 8 12 112 111,
  r0 22 9 11 106 102,
  r0 22 10 10 114 112,
  r0 22 11 9 107 104,
  r0 22 12 8 116 113,
  r0 22 13 7 108 106,
  r2 22 14 6 118 114,
  r3 22 14 6 0 0,
  r1 22 15 5 0 0,
  r0 22 18 2 122 116,
  r0 22 19 1 109 108,
  r0 23 7 12 111 118,
  r0 23 9 10 113 120,
  r0 23 11 8 115 122,
  r0 23 13 6 117 124]
theorem h42_4 : ScanLayer t3 sufficient3 l42_4 :=
  ScanLayer.of_check h43 h44 (by decide +kernel)

def l42_5 : List ScanRow := [
  r3 23 15 4 119 0,
  r3 23 17 2 121 0,
  r0 24 6 12 130 129,
  r0 24 7 11 125 119,
  r0 24 8 10 132 130,
  r0 24 9 9 126 121,
  r0 24 10 8 134 131,
  r0 24 11 7 127 123,
  r0 24 12 6 136 132,
  r0 24 13 5 128 125,
  r0 24 16 2 140 135,
  r16 24 17 1 129 127,
  r0 25 7 10 131 137,
  r0 25 9 8 133 139,
  r0 25 11 6 135 141,
  r0 25 13 4 137 143,
  r0 25 15 2 139 145,
  r0 26 6 10 148 148,
  r0 26 7 9 143 138,
  r0 26 8 8 150 149,
  r0 26 9 7 144 140,
  r0 26 10 6 152 150,
  r0 26 11 5 145 142,
  r0 26 12 4 154 151]
theorem h42_5 : ScanLayer t3 sufficient3 l42_5 :=
  ScanLayer.of_check h43 h44 (by decide +kernel)

def l42_6 : List ScanRow := [
  r0 26 13 3 146 144,
  r0 26 14 2 156 152,
  r0 26 15 1 147 146,
  r0 27 7 8 149 154,
  r0 27 9 6 151 156,
  r3 27 11 4 153 0,
  r3 27 13 2 155 0,
  r0 28 7 7 158 155,
  r0 28 8 6 160 159,
  r0 29 7 6 159 160,
  r0 30 6 6 165 164,
  r0 31 1 10 162 0,
  r0 31 5 6 164 0]
theorem h42_6 : ScanLayer t3 sufficient3 l42_6 :=
  ScanLayer.of_check h43 h44 (by decide +kernel)

def l42 := l42_0 ++ l42_1 ++ l42_2 ++ l42_3 ++ l42_4 ++ l42_5 ++ l42_6
theorem h42 : ScanLayer t3 sufficient3 l42 := (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append h42_0 h42_1) h42_2) h42_3) h42_4) h42_5) h42_6)

def l41_0 : List ScanRow := [
  r1 4 6 31 0 0,
  r0 5 5 31 0 0,
  r3 5 6 30 0 0,
  r0 6 8 27 2 6,
  r0 6 12 23 4 8,
  r0 6 20 15 6 16,
  r3 7 6 28 0 0,
  r3 7 7 27 7 5,
  r2 7 10 24 13 0,
  r8 7 11 23 8 7,
  r0 7 15 19 9 10,
  r0 7 16 18 15 18,
  r3 7 17 17 10 12,
  r3 7 18 16 0 0,
  r0 7 19 15 11 14,
  r2 7 28 6 19 0,
  r2 7 29 5 0 0,
  r3 7 30 4 0 0,
  r3 7 31 3 12 0,
  r6 8 16 17 16 24,
  r6 8 18 15 18 26,
  r2 9 8 24 23 0,
  r0 9 15 17 21 23,
  r6 9 16 16 25 28]
theorem h41_0 : ScanLayer t3 sufficient3 l41_0 :=
  ScanLayer.of_check h42 h43 (by decide +kernel)

def l41_1 : List ScanRow := [
  r3 9 16 16 0 0,
  r3 9 17 15 22 25,
  r0 10 16 15 26 32,
  r0 10 30 1 28 37,
  r2 11 6 24 33 0,
  r3 11 15 15 30 31,
  r2 11 24 6 35 0,
  r2 11 25 5 0 0,
  r3 11 26 4 0 0,
  r3 11 27 3 31 34,
  r3 11 28 2 0 0,
  r3 11 29 1 32 36,
  r0 12 14 15 34 41,
  r0 12 28 1 37 47,
  r20 13 6 22 42 0,
  r1 13 7 21 38 0,
  r2 13 13 15 0 0,
  r0 13 23 5 39 42,
  r3 13 24 4 0 0,
  r3 13 25 3 40 44,
  r3 13 26 2 0 0,
  r3 13 27 1 41 46,
  r18 14 6 21 43 51,
  r1 14 12 15 0 0]
theorem h41_1 : ScanLayer t3 sufficient3 l41_1 :=
  ScanLayer.of_check h42 h43 (by decide +kernel)

def l41_2 : List ScanRow := [
  r0 15 1 25 44 49,
  r11 15 2 24 50 56,
  r3 15 6 20 0 0,
  r2 15 11 15 0 0,
  r1 15 12 14 56 58,
  r0 15 13 13 46 53,
  r1 15 14 12 58 59,
  r1 15 15 11 47 0,
  r0 15 20 6 60 60,
  r11 16 2 23 51 64,
  r11 16 4 21 53 66,
  r1 16 6 19 0 0,
  r2 16 10 15 55 68,
  r0 16 12 13 57 70,
  r0 16 14 11 59 72,
  r0 17 1 23 61 62,
  r0 17 2 22 68 74,
  r0 17 3 21 62 65,
  r0 17 4 20 70 75,
  r19 17 5 19 63 67,
  r1 17 6 18 72 76,
  r2 17 9 15 0 0,
  r1 17 10 14 74 77,
  r0 17 11 13 64 69]
theorem h41_2 : ScanLayer t3 sufficient3 l41_2 :=
  ScanLayer.of_check h42 h43 (by decide +kernel)

def l41_3 : List ScanRow := [
  r1 17 12 12 76 78,
  r0 17 13 11 65 71,
  r1 17 14 10 79 79,
  r1 17 15 9 66 0,
  r0 18 2 21 69 81,
  r0 18 4 19 71 83,
  r1 18 6 17 0 0,
  r2 18 8 15 73 85,
  r0 18 10 13 75 87,
  r1 18 12 11 0 0,
  r0 18 14 9 80 90,
  r0 19 2 20 87 91,
  r0 19 3 19 81 82,
  r3 19 4 18 0 0,
  r2 19 5 17 0 0,
  r3 19 5 17 82 84,
  r3 19 6 16 0 0,
  r2 19 7 15 0 0,
  r0 19 8 14 90 92,
  r0 19 9 13 83 86,
  r0 19 10 12 92 93,
  r0 19 11 11 84 88,
  r2 19 12 10 94 0,
  r1 19 12 10 95 94]
theorem h41_3 : ScanLayer t3 sufficient3 l41_3 :=
  ScanLayer.of_check h42 h43 (by decide +kernel)

def l41_4 : List ScanRow := [
  r0 19 13 9 85 89,
  r0 19 14 8 97 95,
  r1 19 15 7 86 0,
  r1 20 6 15 0 0,
  r0 20 8 13 91 97,
  r0 20 10 11 93 99,
  r0 20 12 9 96 101,
  r0 20 14 7 98 103,
  r0 21 6 14 104 104,
  r0 21 7 13 99 96,
  r0 21 8 12 106 105,
  r0 21 9 11 100 98,
  r0 21 10 10 108 106,
  r0 21 11 9 101 100,
  r0 21 12 8 110 107,
  r0 21 13 7 102 102,
  r0 21 14 6 113 108,
  r0 22 6 13 105 111,
  r0 22 8 11 107 113,
  r0 22 10 9 109 115,
  r0 22 12 7 111 117,
  r0 22 14 5 114 119,
  r0 22 18 1 116 123,
  r0 23 6 12 123 124]
theorem h41_4 : ScanLayer t3 sufficient3 l41_4 :=
  ScanLayer.of_check h42 h43 (by decide +kernel)

def l41_5 : List ScanRow := [
  r0 23 7 11 117 112,
  r0 23 8 10 125 125,
  r0 23 9 9 118 114,
  r0 23 10 8 127 126,
  r0 23 11 7 119 116,
  r0 23 12 6 129 127,
  r0 23 13 5 120 118,
  r3 23 14 4 0 0,
  r3 23 15 3 121 120,
  r3 23 16 2 0 0,
  r3 23 17 1 122 122,
  r0 24 6 11 124 131,
  r0 24 8 9 126 133,
  r0 24 10 7 128 135,
  r0 24 12 5 130 137,
  r16 24 16 1 132 141,
  r0 25 6 10 138 142,
  r0 25 7 9 133 132,
  r0 25 8 8 140 143,
  r0 25 9 7 134 134,
  r0 25 10 6 142 144,
  r0 25 11 5 135 136,
  r0 25 12 4 144 145,
  r0 25 13 3 136 138]
theorem h41_5 : ScanLayer t3 sufficient3 l41_5 :=
  ScanLayer.of_check h42 h43 (by decide +kernel)

def l41_6 : List ScanRow := [
  r0 25 14 2 146 146,
  r0 25 15 1 137 140,
  r0 26 8 7 141 151,
  r0 26 10 5 143 153,
  r0 26 12 3 145 155,
  r0 26 14 1 147 157,
  r0 27 7 7 148 150,
  r0 27 8 6 153 158,
  r0 27 9 5 149 152,
  r3 27 10 4 0 0,
  r3 27 11 3 150 154,
  r3 27 12 2 0 0,
  r3 27 13 1 151 156,
  r0 28 6 7 152 159,
  r0 29 6 6 155 161,
  r1 30 6 5 0 0,
  r0 31 1 9 156 163,
  r0 31 2 8 0 0,
  r2 31 3 7 0 0,
  r0 31 4 6 0 0,
  r0 31 5 5 157 165,
  r0 31 6 4 0 0]
theorem h41_6 : ScanLayer t3 sufficient3 l41_6 :=
  ScanLayer.of_check h42 h43 (by decide +kernel)

def l41 := l41_0 ++ l41_1 ++ l41_2 ++ l41_3 ++ l41_4 ++ l41_5 ++ l41_6
theorem h41 : ScanLayer t3 sufficient3 l41 := (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append h41_0 h41_1) h41_2) h41_3) h41_4) h41_5) h41_6)

def l40_0 : List ScanRow := [
  r0 4 5 31 1 0,
  r1 4 6 30 3 0,
  r3 5 5 30 2 0,
  r0 6 6 28 7 7,
  r0 6 7 27 4 1,
  r2 6 10 24 9 8,
  r8 6 11 23 5 3,
  r0 6 18 16 14 11,
  r0 6 19 15 6 5,
  r2 7 9 24 0 0,
  r0 7 15 18 11 14,
  r3 7 17 16 13 0,
  r2 7 27 6 0 0,
  r3 7 29 4 17 0,
  r3 7 31 2 19 0,
  r2 8 8 24 22 20,
  r6 8 15 17 20 15,
  r0 8 16 16 25 22,
  r6 8 17 15 21 17,
  r2 9 7 24 0 0,
  r6 9 15 16 23 24,
  r3 9 15 16 23 0,
  r2 10 6 24 29 29,
  r0 10 15 15 27 25]
theorem h40_0 : ScanLayer t3 sufficient3 l40_0 :=
  ScanLayer.of_check h41 h42 (by decide +kernel)

def l40_1 : List ScanRow := [
  r13 10 24 6 0 0,
  r0 10 28 2 35 32,
  r0 10 29 1 28 27,
  r2 11 7 22 0 0,
  r2 11 23 6 0 0,
  r3 11 25 4 32 0,
  r3 11 27 2 34 0,
  r5 12 6 22 39 38,
  r1 12 7 21 0 0,
  r2 12 13 15 37 0,
  r0 12 26 2 45 41,
  r0 12 27 1 38 36,
  r1 13 7 20 40 43,
  r3 13 23 4 42 0,
  r3 13 25 2 44 0,
  r18 14 6 20 51 45,
  r2 14 11 15 48 0,
  r0 14 20 6 57 48,
  r11 15 1 24 49 49,
  r0 15 11 14 52 55,
  r0 15 13 12 54 57,
  r1 15 15 10 56 59,
  r11 16 1 23 58 50,
  r0 16 2 22 65 62]
theorem h40_1 : ScanLayer t3 sufficient3 l40_1 :=
  ScanLayer.of_check h41 h42 (by decide +kernel)

def l40_2 : List ScanRow := [
  r11 16 3 21 59 52,
  r11 16 4 20 67 63,
  r0 16 5 19 60 54,
  r1 16 6 18 69 0,
  r2 16 9 15 61 0,
  r1 16 10 14 71 0,
  r0 16 11 13 62 56,
  r1 16 12 12 73 0,
  r0 16 13 11 63 58,
  r1 16 14 10 75 0,
  r1 16 15 9 0 0,
  r0 17 1 22 64 67,
  r0 17 3 20 66 69,
  r19 17 5 18 68 0,
  r0 17 9 14 70 73,
  r0 17 11 12 72 75,
  r0 17 13 10 74 77,
  r1 17 15 8 76 80,
  r0 18 1 21 77 68,
  r0 18 2 20 84 81,
  r0 18 3 19 78 70,
  r0 18 4 18 86 82,
  r0 18 5 17 79 72,
  r1 18 6 16 89 0]
theorem h40_2 : ScanLayer t3 sufficient3 l40_2 :=
  ScanLayer.of_check h41 h42 (by decide +kernel)

def l40_3 : List ScanRow := [
  r2 18 7 15 80 0,
  r0 18 8 14 91 83,
  r0 18 9 13 81 74,
  r0 18 10 12 93 84,
  r0 18 11 11 82 76,
  r2 18 12 10 95 85,
  r1 18 12 10 96 0,
  r0 18 13 9 83 78,
  r0 18 14 8 98 86,
  r1 18 15 7 0 0,
  r3 19 3 18 85 0,
  r3 19 5 16 87 0,
  r0 19 7 14 90 88,
  r0 19 9 12 92 91,
  r0 19 11 10 94 93,
  r0 19 13 8 97 96,
  r1 19 15 6 99 98,
  r2 20 5 15 100 0,
  r2 20 6 14 105 99,
  r1 20 6 14 105 0,
  r0 20 7 13 101 89,
  r0 20 8 12 107 100,
  r0 20 9 11 102 92,
  r0 20 10 10 109 101]
theorem h40_3 : ScanLayer t3 sufficient3 l40_3 :=
  ScanLayer.of_check h41 h42 (by decide +kernel)

def l40_4 : List ScanRow := [
  r0 20 11 9 103 94,
  r0 20 12 8 111 102,
  r0 20 13 7 104 97,
  r0 20 14 6 113 103,
  r0 21 7 12 106 105,
  r0 21 9 10 108 107,
  r0 21 11 8 110 109,
  r0 21 13 6 112 111,
  r0 22 6 12 120 117,
  r0 22 7 11 115 106,
  r0 22 8 10 122 118,
  r0 22 9 9 116 108,
  r0 22 10 8 124 119,
  r0 22 11 7 117 110,
  r0 22 12 6 126 120,
  r0 22 13 5 118 112,
  r0 22 16 2 130 122,
  r0 22 17 1 119 115,
  r0 23 7 10 121 124,
  r0 23 9 8 123 126,
  r0 23 11 6 125 128,
  r0 23 13 4 127 130,
  r3 23 15 2 129 0,
  r0 24 6 10 137 133]
theorem h40_4 : ScanLayer t3 sufficient3 l40_4 :=
  ScanLayer.of_check h41 h42 (by decide +kernel)

def l40_5 : List ScanRow := [
  r0 24 7 9 133 125,
  r0 24 8 8 139 134,
  r0 24 9 7 134 127,
  r0 24 10 6 141 135,
  r0 24 11 5 135 129,
  r0 24 14 2 145 137,
  r16 24 15 1 136 131,
  r0 25 7 8 138 139,
  r0 25 9 6 140 141,
  r0 25 11 4 142 143,
  r0 25 13 2 144 145,
  r0 26 7 7 147 140,
  r0 26 8 6 152 149,
  r0 26 9 5 148 142,
  r0 26 10 4 154 150,
  r0 26 11 3 149 144,
  r0 26 12 2 156 151,
  r0 26 13 1 150 146,
  r0 27 7 6 151 152,
  r3 27 9 4 153 0,
  r3 27 11 2 155 0,
  r0 28 6 6 159 154,
  r2 29 5 6 0 0,
  r0 30 4 6 164 157]
theorem h40_5 : ScanLayer t3 sufficient3 l40_5 :=
  ScanLayer.of_check h41 h42 (by decide +kernel)

def l40_6 : List ScanRow := [
  r0 30 5 5 160 155,
  r1 30 6 4 166 0,
  r0 31 1 8 161 0,
  r0 31 3 6 163 0,
  r0 31 5 4 165 0]
theorem h40_6 : ScanLayer t3 sufficient3 l40_6 :=
  ScanLayer.of_check h41 h42 (by decide +kernel)

def l40 := l40_0 ++ l40_1 ++ l40_2 ++ l40_3 ++ l40_4 ++ l40_5 ++ l40_6
theorem h40 : ScanLayer t3 sufficient3 l40 := (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append h40_0 h40_1) h40_2) h40_3) h40_4) h40_5) h40_6)

def l39_0 : List ScanRow := [
  r1 2 6 31 0 0,
  r0 3 5 31 0 0,
  r1 3 6 30 2 1,
  r0 4 4 31 1 2,
  r1 4 6 29 0 0,
  r0 5 3 31 0 0,
  r3 5 4 30 0 0,
  r3 5 5 29 3 3,
  r3 5 6 28 0 0,
  r0 6 6 27 5 8,
  r1 6 10 23 7 10,
  r0 6 18 15 9 15,
  r2 7 8 24 16 0,
  r0 7 9 23 10 9,
  r0 7 15 17 11 12,
  r6 7 16 16 18 20,
  r3 7 16 16 0 0,
  r3 7 17 15 12 14,
  r0 7 27 5 13 16,
  r3 7 28 4 0 0,
  r3 7 29 3 14 18,
  r3 7 30 2 0 0,
  r3 7 31 1 15 0,
  r6 8 16 15 19 26]
theorem h39_0 : ScanLayer t3 sufficient3 l39_0 :=
  ScanLayer.of_check h40 h41 (by decide +kernel)

def l39_1 : List ScanRow := [
  r2 9 6 24 23 0,
  r6 9 15 15 21 24,
  r3 9 15 15 22 25,
  r17 9 24 6 25 0,
  r0 10 14 15 24 30,
  r0 10 28 1 27 36,
  r2 11 6 22 32 0,
  r1 11 7 21 28 0,
  r2 11 13 15 0 0,
  r0 11 23 5 29 31,
  r3 11 24 4 0 0,
  r3 11 25 3 30 33,
  r3 11 26 2 0 0,
  r3 11 27 1 31 35,
  r0 12 6 21 33 40,
  r2 12 12 15 34 41,
  r0 12 26 1 36 46,
  r18 13 6 20 40 47,
  r2 13 11 15 0 0,
  r2 13 20 6 42 0,
  r2 13 21 5 0 0,
  r3 13 22 4 0 0,
  r3 13 23 3 38 43,
  r3 13 24 2 0 0]
theorem h39_1 : ScanLayer t3 sufficient3 l39_1 :=
  ScanLayer.of_check h40 h41 (by decide +kernel)

def l39_2 : List ScanRow := [
  r3 13 25 1 39 45,
  r2 14 10 15 41 52,
  r11 15 1 23 43 50,
  r11 15 2 22 48 58,
  r2 15 9 15 0 0,
  r3 15 10 14 0 0,
  r0 15 11 13 44 53,
  r1 15 12 12 56 62,
  r0 15 13 11 45 55,
  r1 15 14 10 58 63,
  r1 15 15 9 46 0,
  r11 16 2 21 49 66,
  r11 16 4 19 51 68,
  r1 16 6 17 0 0,
  r2 16 8 15 53 70,
  r0 16 10 13 55 72,
  r0 16 12 11 57 74,
  r0 16 14 9 59 76,
  r0 17 1 21 60 65,
  r0 17 2 20 68 77,
  r0 17 3 19 61 67,
  r0 17 4 18 70 78,
  r2 17 5 17 0 0,
  r19 17 5 17 62 69]
theorem h39_2 : ScanLayer t3 sufficient3 l39_2 :=
  ScanLayer.of_check h40 h41 (by decide +kernel)

def l39_3 : List ScanRow := [
  r1 17 6 16 72 79,
  r2 17 7 15 0 0,
  r0 17 8 14 74 80,
  r0 17 9 13 63 71,
  r0 17 10 12 76 81,
  r0 17 11 11 64 73,
  r1 17 12 10 79 82,
  r0 17 13 9 65 75,
  r0 17 14 8 81 83,
  r1 17 15 7 66 0,
  r0 18 2 19 69 85,
  r0 18 4 17 71 88,
  r2 18 6 15 73 90,
  r1 18 6 15 0 0,
  r0 18 8 13 75 92,
  r0 18 10 11 77 94,
  r0 18 12 9 80 97,
  r0 18 14 7 82 99,
  r3 19 2 18 0 0,
  r2 19 3 17 0 0,
  r3 19 3 17 83 86,
  r3 19 4 16 0 0,
  r2 19 5 15 0 0,
  r3 19 5 15 84 89]
theorem h39_3 : ScanLayer t3 sufficient3 l39_3 :=
  ScanLayer.of_check h40 h41 (by decide +kernel)

def l39_4 : List ScanRow := [
  r1 19 6 14 92 100,
  r0 19 7 13 85 91,
  r0 19 8 12 94 101,
  r0 19 9 11 86 93,
  r0 19 10 10 96 102,
  r0 19 11 9 87 95,
  r0 19 12 8 98 103,
  r0 19 13 7 88 98,
  r0 19 14 6 100 104,
  r5 20 4 15 90 0,
  r0 20 6 13 93 106,
  r0 20 8 11 95 108,
  r0 20 10 9 97 110,
  r0 20 12 7 99 112,
  r0 21 6 12 105 114,
  r0 21 7 11 101 107,
  r0 21 8 10 107 115,
  r0 21 9 9 102 109,
  r0 21 10 8 109 116,
  r0 21 11 7 103 111,
  r0 21 12 6 111 117,
  r0 22 6 11 106 121,
  r0 22 8 9 108 123,
  r0 22 10 7 110 125]
theorem h39_4 : ScanLayer t3 sufficient3 l39_4 :=
  ScanLayer.of_check h40 h41 (by decide +kernel)

def l39_5 : List ScanRow := [
  r0 22 12 5 112 127,
  r0 22 16 1 114 131,
  r0 23 6 10 120 132,
  r0 23 7 9 115 122,
  r0 23 8 8 122 133,
  r0 23 9 7 116 124,
  r0 23 10 6 124 134,
  r0 23 11 5 117 126,
  r3 23 12 4 0 0,
  r3 23 13 3 118 128,
  r3 23 14 2 0 0,
  r3 23 15 1 119 130,
  r0 24 8 7 123 140,
  r0 24 10 5 125 142,
  r16 24 14 1 127 146,
  r0 25 7 7 128 139,
  r0 25 8 6 133 147,
  r0 25 9 5 129 141,
  r0 25 10 4 135 148,
  r0 25 11 3 130 143,
  r0 25 12 2 137 149,
  r0 25 13 1 131 145,
  r0 26 6 7 132 151,
  r0 26 8 5 134 153]
theorem h39_5 : ScanLayer t3 sufficient3 l39_5 :=
  ScanLayer.of_check h40 h41 (by decide +kernel)

def l39_6 : List ScanRow := [
  r0 26 10 3 136 155,
  r0 26 12 1 138 157,
  r0 27 6 6 142 158,
  r0 27 7 5 139 152,
  r3 27 8 4 0 0,
  r3 27 9 3 140 154,
  r3 27 10 2 0 0,
  r3 27 11 1 141 156,
  r1 28 6 5 0 0,
  r2 29 4 6 144 0,
  r0 29 5 5 143 159,
  r1 29 6 4 146 160,
  r0 30 4 5 145 165,
  r1 30 6 3 0 0,
  r0 31 1 7 147 162,
  r0 31 2 6 0 0,
  r0 31 3 5 148 164,
  r0 31 4 4 0 0,
  r0 31 5 3 149 166,
  r0 31 6 2 0 0]
theorem h39_6 : ScanLayer t3 sufficient3 l39_6 :=
  ScanLayer.of_check h40 h41 (by decide +kernel)

def l39 := l39_0 ++ l39_1 ++ l39_2 ++ l39_3 ++ l39_4 ++ l39_5 ++ l39_6
theorem h39 : ScanLayer t3 sufficient3 l39 := (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append h39_0 h39_1) h39_2) h39_3) h39_4) h39_5) h39_6)

def l38_0 : List ScanRow := [
  r0 2 5 31 1 0,
  r0 3 5 30 2 1,
  r0 4 3 31 4 0,
  r0 4 4 30 7 3,
  r0 4 5 29 5 2,
  r1 4 6 28 9 0,
  r3 5 3 30 6 0,
  r3 5 5 28 8 0,
  r0 6 5 27 10 4,
  r2 6 8 24 13 10,
  r0 6 9 23 11 6,
  r0 6 16 16 17 12,
  r0 6 17 15 12 8,
  r0 6 30 2 22 15,
  r0 6 31 1 0 0,
  r2 7 7 24 0 0,
  r6 7 15 16 15 17,
  r3 7 15 16 15 0,
  r3 7 27 4 19 0,
  r3 7 29 2 21 0,
  r2 8 6 24 25 20,
  r6 8 15 15 24 18,
  r15 8 24 6 28 0,
  r2 9 7 22 0 0]
theorem h38_0 : ScanLayer t3 sufficient3 l38_0 :=
  ScanLayer.of_check h39 h40 (by decide +kernel)

def l38_1 : List ScanRow := [
  r6 9 15 14 26 24,
  r2 10 6 22 31 28,
  r1 10 7 21 0 0,
  r2 10 13 15 29 0,
  r3 10 14 14 0 0,
  r0 10 26 2 37 31,
  r0 10 27 1 30 26,
  r1 11 7 20 32 33,
  r3 11 23 4 34 0,
  r3 11 25 2 36 0,
  r3 12 6 20 42 37,
  r2 12 11 15 40 0,
  r3 12 20 6 0 0,
  r0 12 24 2 48 39,
  r0 12 25 1 41 35,
  r0 13 11 14 43 41,
  r2 13 19 6 0 0,
  r3 13 21 4 45 0,
  r3 13 23 2 47 0,
  r2 14 9 15 50 0,
  r0 14 10 14 54 44,
  r3 14 18 6 0 0,
  r11 15 1 22 51 47,
  r0 15 11 12 55 55]
theorem h38_1 : ScanLayer t3 sufficient3 l38_1 :=
  ScanLayer.of_check h39 h40 (by decide +kernel)

def l38_2 : List ScanRow := [
  r0 15 13 10 57 57,
  r1 15 15 8 59 59,
  r11 16 1 21 60 48,
  r0 16 2 20 68 61,
  r11 16 3 19 61 50,
  r11 16 4 18 70 62,
  r0 16 5 17 62 52,
  r1 16 6 16 73 0,
  r2 16 7 15 63 0,
  r0 16 8 14 75 63,
  r0 16 9 13 64 54,
  r0 16 10 12 77 64,
  r0 16 11 11 65 56,
  r1 16 12 10 79 0,
  r0 16 13 9 66 58,
  r0 16 14 8 81 66,
  r1 16 15 7 0 0,
  r0 17 1 20 67 67,
  r0 17 3 18 69 69,
  r0 17 5 16 71 71,
  r0 17 7 14 74 73,
  r0 17 9 12 76 75,
  r0 17 11 10 78 77,
  r0 17 13 8 80 80]
theorem h38_2 : ScanLayer t3 sufficient3 l38_2 :=
  ScanLayer.of_check h39 h40 (by decide +kernel)

def l38_3 : List ScanRow := [
  r1 17 15 6 82 82,
  r0 18 1 19 83 68,
  r0 18 2 18 91 83,
  r0 18 3 17 84 70,
  r0 18 4 16 94 84,
  r0 18 5 15 86 72,
  r1 18 6 14 97 0,
  r0 18 7 13 87 74,
  r0 18 8 12 99 86,
  r0 18 9 11 88 76,
  r0 18 10 10 101 87,
  r0 18 11 9 89 78,
  r0 18 12 8 103 88,
  r0 18 13 7 90 81,
  r0 18 14 6 105 89,
  r3 19 3 16 92 0,
  r0 19 5 14 95 90,
  r0 19 7 12 98 93,
  r0 19 9 10 100 95,
  r0 19 11 8 102 97,
  r0 19 13 6 104 99,
  r5 20 3 15 106 0,
  r3 20 4 14 0 0,
  r0 20 5 13 107 91]
theorem h38_3 : ScanLayer t3 sufficient3 l38_3 :=
  ScanLayer.of_check h39 h40 (by decide +kernel)

def l38_4 : List ScanRow := [
  r0 20 6 12 111 101,
  r0 20 7 11 108 94,
  r0 20 8 10 113 102,
  r0 20 9 9 109 96,
  r0 20 10 8 115 103,
  r0 20 11 7 110 98,
  r0 20 12 6 117 104,
  r0 21 7 10 112 106,
  r0 21 9 8 114 108,
  r0 21 11 6 116 110,
  r0 22 6 10 123 115,
  r0 22 7 9 119 107,
  r0 22 8 8 125 116,
  r0 22 9 7 120 109,
  r0 22 10 6 127 117,
  r0 22 11 5 121 111,
  r0 22 14 2 131 119,
  r0 22 15 1 122 113,
  r0 23 7 8 124 121,
  r0 23 9 6 126 123,
  r0 23 11 4 128 125,
  r3 23 13 2 130 0,
  r0 24 7 7 133 122,
  r0 24 8 6 137 129]
theorem h38_4 : ScanLayer t3 sufficient3 l38_4 :=
  ScanLayer.of_check h39 h40 (by decide +kernel)

def l38_5 : List ScanRow := [
  r0 24 9 5 134 124,
  r0 24 12 2 141 131,
  r16 24 13 1 135 126,
  r0 25 7 6 136 132,
  r0 25 9 4 138 134,
  r0 25 11 2 140 136,
  r0 26 6 6 147 139,
  r0 26 7 5 144 133,
  r0 26 8 4 149 140,
  r0 26 9 3 145 135,
  r0 26 10 2 151 141,
  r0 26 11 1 146 137,
  r2 27 5 6 0 0,
  r3 27 7 4 148 0,
  r3 27 9 2 150 0,
  r2 28 4 6 154 143,
  r0 28 5 5 153 142,
  r2 29 3 6 0 0,
  r0 29 5 4 155 145,
  r0 30 2 6 160 148,
  r0 30 3 5 157 144,
  r0 30 4 4 162 149,
  r0 30 5 3 158 146,
  r1 30 6 2 164 0]
theorem h38_5 : ScanLayer t3 sufficient3 l38_5 :=
  ScanLayer.of_check h39 h40 (by decide +kernel)

def l38_6 : List ScanRow := [
  r0 31 1 6 159 0,
  r0 31 3 4 161 0,
  r0 31 5 2 163 0]
theorem h38_6 : ScanLayer t3 sufficient3 l38_6 :=
  ScanLayer.of_check h39 h40 (by decide +kernel)

def l38 := l38_0 ++ l38_1 ++ l38_2 ++ l38_3 ++ l38_4 ++ l38_5 ++ l38_6
theorem h38 : ScanLayer t3 sufficient3 l38 := (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append h38_0 h38_1) h38_2) h38_3) h38_4) h38_5) h38_6)

def l37_0 : List ScanRow := [
  r0 2 4 31 1 2,
  r0 3 3 31 0 0,
  r0 3 4 30 4 4,
  r0 3 5 29 2 3,
  r1 3 6 28 6 5,
  r0 4 2 31 3 6,
  r0 4 4 29 5 8,
  r1 4 6 27 0 0,
  r3 5 2 30 0 0,
  r3 5 3 29 7 7,
  r3 5 4 28 0 0,
  r3 5 5 27 8 9,
  r3 6 4 27 9 0,
  r0 6 8 23 11 14,
  r0 6 16 15 13 18,
  r0 6 30 1 15 23,
  r2 7 6 24 21 0,
  r0 7 7 23 16 13,
  r6 7 15 15 17 16,
  r3 7 15 15 18 17,
  r15 7 24 6 23 0,
  r2 7 25 5 0 0,
  r3 7 26 4 0 0,
  r3 7 27 3 19 20]
theorem h37_0 : ScanLayer t3 sufficient3 l37_0 :=
  ScanLayer.of_check h38 h39 (by decide +kernel)

def l37_1 : List ScanRow := [
  r3 7 28 2 0 0,
  r3 7 29 1 20 22,
  r6 8 14 15 22 27,
  r1 8 14 15 0 0,
  r2 9 6 22 26 0,
  r1 9 7 21 24 0,
  r2 9 13 15 0 0,
  r0 9 14 14 29 29,
  r0 10 6 21 27 32,
  r2 10 12 15 28 33,
  r0 10 26 1 31 38,
  r0 11 6 20 35 39,
  r2 11 11 15 0 0,
  r2 11 20 6 37 0,
  r2 11 21 5 0 0,
  r3 11 22 4 0 0,
  r3 11 23 3 33 35,
  r3 11 24 2 0 0,
  r3 11 25 1 34 37,
  r2 12 10 15 36 43,
  r0 12 24 1 39 49,
  r2 13 9 15 0 0,
  r0 13 10 14 45 50,
  r2 13 18 6 46 0]
theorem h37_1 : ScanLayer t3 sufficient3 l37_1 :=
  ScanLayer.of_check h38 h39 (by decide +kernel)

def l37_2 : List ScanRow := [
  r0 13 19 5 41 44,
  r3 13 20 4 0 0,
  r3 13 21 3 42 46,
  r3 13 22 2 0 0,
  r3 13 23 1 43 48,
  r2 14 8 15 44 53,
  r11 15 1 21 47 52,
  r11 15 2 20 52 60,
  r2 15 7 15 0 0,
  r0 15 8 14 58 63,
  r0 15 10 12 60 64,
  r0 15 11 11 48 56,
  r1 15 12 10 62 65,
  r0 15 13 9 49 58,
  r0 15 14 8 64 66,
  r1 15 15 7 50 0,
  r11 16 2 19 53 69,
  r11 16 4 17 55 72,
  r2 16 4 17 55 71,
  r2 16 6 15 57 74,
  r1 16 6 15 0 0,
  r0 16 8 13 59 76,
  r0 16 10 11 61 78,
  r0 16 12 9 63 80]
theorem h37_2 : ScanLayer t3 sufficient3 l37_2 :=
  ScanLayer.of_check h38 h39 (by decide +kernel)

def l37_3 : List ScanRow := [
  r0 16 14 7 65 82,
  r0 17 1 19 66 68,
  r0 17 2 18 75 83,
  r0 17 3 17 67 70,
  r0 17 4 16 77 84,
  r0 17 5 15 68 73,
  r1 17 6 14 79 85,
  r0 17 7 13 69 75,
  r0 17 8 12 81 87,
  r0 17 9 11 70 77,
  r0 17 10 10 83 88,
  r0 17 11 9 71 79,
  r0 17 12 8 85 89,
  r0 17 13 7 72 81,
  r0 17 14 6 87 90,
  r0 18 2 17 76 93,
  r0 18 4 15 78 96,
  r0 18 6 13 80 98,
  r0 18 8 11 82 100,
  r0 18 10 9 84 102,
  r0 18 12 7 86 104,
  r3 19 2 16 0 0,
  r2 19 3 15 0 0,
  r3 19 3 15 88 94]
theorem h37_3 : ScanLayer t3 sufficient3 l37_3 :=
  ScanLayer.of_check h38 h39 (by decide +kernel)

def l37_4 : List ScanRow := [
  r0 19 4 14 95 106,
  r0 19 5 13 89 97,
  r0 19 6 12 97 107,
  r0 19 7 11 90 99,
  r0 19 8 10 99 108,
  r0 19 9 9 91 101,
  r0 19 10 8 101 109,
  r0 19 11 7 92 103,
  r0 19 12 6 103 110,
  r5 20 2 15 94 0,
  r3 20 4 13 96 0,
  r0 20 6 11 98 112,
  r0 20 8 9 100 114,
  r0 20 10 7 102 116,
  r0 21 6 10 107 118,
  r0 21 7 9 104 113,
  r0 21 8 8 109 119,
  r0 21 9 7 105 115,
  r0 21 10 6 111 120,
  r0 22 6 9 108 124,
  r0 22 8 7 110 126,
  r0 22 10 5 112 128,
  r0 22 14 1 114 132,
  r3 23 6 8 0 0]
theorem h37_4 : ScanLayer t3 sufficient3 l37_4 :=
  ScanLayer.of_check h38 h39 (by decide +kernel)

def l37_5 : List ScanRow := [
  r0 23 7 7 115 125,
  r0 23 8 6 120 133,
  r0 23 9 5 116 127,
  r3 23 10 4 0 0,
  r3 23 11 3 117 129,
  r3 23 12 2 0 0,
  r3 23 13 1 118 131,
  r0 24 6 7 119 136,
  r0 24 8 5 121 138,
  r1 24 12 1 123 142,
  r0 25 6 6 127 143,
  r0 25 7 5 124 137,
  r0 25 8 4 129 144,
  r0 25 9 3 125 139,
  r0 25 10 2 131 145,
  r0 25 11 1 126 141,
  r0 26 6 5 128 148,
  r0 26 8 3 130 150,
  r0 26 10 1 132 152,
  r0 27 5 5 133 147,
  r3 27 6 4 0 0,
  r3 27 7 3 134 149,
  r3 27 8 2 0 0,
  r3 27 9 1 135 151]
theorem h37_5 : ScanLayer t3 sufficient3 l37_5 :=
  ScanLayer.of_check h38 h39 (by decide +kernel)

def l37_6 : List ScanRow := [
  r0 28 4 5 137 155,
  r2 29 2 6 140 0,
  r0 29 3 5 138 154,
  r0 29 4 4 142 157,
  r0 29 5 3 139 156,
  r1 29 6 2 144 158,
  r0 30 2 5 141 161,
  r0 30 4 3 143 163,
  r1 30 6 1 0 0,
  r0 31 1 5 145 160,
  r0 31 2 4 0 0,
  r0 31 3 3 146 162,
  r0 31 4 2 0 0,
  r0 31 5 1 147 164]
theorem h37_6 : ScanLayer t3 sufficient3 l37_6 :=
  ScanLayer.of_check h38 h39 (by decide +kernel)

def l37 := l37_0 ++ l37_1 ++ l37_2 ++ l37_3 ++ l37_4 ++ l37_5 ++ l37_6
theorem h37 : ScanLayer t3 sufficient3 l37 := (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append h37_0 h37_1) h37_2) h37_3) h37_4) h37_5) h37_6)

def l36_0 : List ScanRow := [
  r0 2 3 31 1 0,
  r0 2 4 30 3 2,
  r1 2 5 29 0 0,
  r1 2 6 28 5 0,
  r0 3 3 30 2 3,
  r0 3 5 28 4 5,
  r0 4 2 30 9 7,
  r0 4 3 29 7 4,
  r0 4 4 28 11 8,
  r0 4 5 27 8 6,
  r3 5 3 28 10 0,
  r2 5 5 26 0 0,
  r5 6 3 27 13 0,
  r3 6 4 26 0 0,
  r1 6 5 25 0 0,
  r2 6 6 24 17 16,
  r0 6 7 23 14 10,
  r0 6 15 15 15 12,
  r0 6 28 2 25 20,
  r0 6 29 1 16 14,
  r2 7 7 22 0 0,
  r6 7 15 14 19 22,
  r2 7 23 6 0 0,
  r3 7 25 4 22 0]
theorem h36_0 : ScanLayer t3 sufficient3 l36_0 :=
  ScanLayer.of_check h37 h38 (by decide +kernel)

def l36_1 : List ScanRow := [
  r3 7 27 2 24 0,
  r2 8 6 22 29 24,
  r1 8 7 21 0 0,
  r2 8 13 15 28 0,
  r6 8 14 14 32 25,
  r1 8 14 14 32 0,
  r1 9 7 20 30 27,
  r0 9 13 14 31 28,
  r2 9 15 12 0 0,
  r0 10 6 20 36 32,
  r2 10 11 15 34 0,
  r7 10 12 14 0 0,
  r3 10 14 12 0 0,
  r3 10 20 6 0 0,
  r0 10 24 2 42 34,
  r0 10 25 1 35 30,
  r0 11 11 14 37 36,
  r2 11 19 6 0 0,
  r3 11 21 4 39 0,
  r3 11 23 2 41 0,
  r2 12 9 15 44 0,
  r0 12 10 14 47 40,
  r2 12 18 6 48 41,
  r0 12 22 2 52 43]
theorem h36_1 : ScanLayer t3 sufficient3 l36_1 :=
  ScanLayer.of_check h37 h38 (by decide +kernel)

def l36_2 : List ScanRow := [
  r0 12 23 1 45 38,
  r2 13 11 12 0 0,
  r2 13 17 6 0 0,
  r3 13 19 4 49 0,
  r3 13 21 2 51 0,
  r2 14 7 15 54 0,
  r0 14 10 12 59 48,
  r3 14 16 6 0 0,
  r11 15 1 20 55 51,
  r0 15 7 14 57 57,
  r0 15 11 10 60 61,
  r0 15 13 8 62 63,
  r1 15 15 6 64 65,
  r11 16 1 19 65 52,
  r0 16 2 18 75 67,
  r11 16 3 17 66 54,
  r2 16 3 17 67 0,
  r0 16 4 16 77 68,
  r0 16 5 15 69 56,
  r1 16 6 14 79 0,
  r0 16 7 13 70 58,
  r0 16 8 12 81 70,
  r0 16 9 11 71 60,
  r0 16 10 10 83 71]
theorem h36_2 : ScanLayer t3 sufficient3 l36_2 :=
  ScanLayer.of_check h37 h38 (by decide +kernel)

def l36_3 : List ScanRow := [
  r0 16 11 9 72 62,
  r0 16 12 8 85 72,
  r0 16 13 7 73 64,
  r0 16 14 6 87 73,
  r0 17 1 18 74 74,
  r0 17 3 16 76 76,
  r0 17 5 14 78 78,
  r0 17 7 12 80 80,
  r0 17 9 10 82 82,
  r0 17 11 8 84 84,
  r0 17 13 6 86 86,
  r0 18 1 17 88 75,
  r0 18 2 16 94 88,
  r0 18 3 15 89 77,
  r0 18 4 14 97 89,
  r0 18 5 13 90 79,
  r0 18 6 12 99 90,
  r0 18 7 11 91 81,
  r0 18 8 10 101 91,
  r0 18 9 9 92 83,
  r0 18 10 8 103 92,
  r0 18 11 7 93 85,
  r0 18 12 6 105 93,
  r0 19 3 14 95 94]
theorem h36_3 : ScanLayer t3 sufficient3 l36_3 :=
  ScanLayer.of_check h37 h38 (by decide +kernel)

def l36_4 : List ScanRow := [
  r0 19 5 12 98 96,
  r0 19 7 10 100 98,
  r0 19 9 8 102 100,
  r0 19 11 6 104 102,
  r3 20 2 14 0 0,
  r3 20 3 13 107 95,
  r3 20 4 12 0 0,
  r0 20 5 11 108 97,
  r0 20 6 10 111 104,
  r0 20 7 9 109 99,
  r0 20 8 8 113 105,
  r0 20 9 7 110 101,
  r0 20 10 6 115 106,
  r0 21 7 8 112 108,
  r0 22 6 8 120 115,
  r0 22 7 7 117 109,
  r0 22 8 6 122 116,
  r0 22 9 5 118 111,
  r0 22 12 2 126 118,
  r0 22 13 1 119 113,
  r0 23 7 6 121 119,
  r0 23 9 4 123 121,
  r3 23 11 2 125 0,
  r0 24 6 6 131 124]
theorem h36_4 : ScanLayer t3 sufficient3 l36_4 :=
  ScanLayer.of_check h37 h38 (by decide +kernel)

def l36_5 : List ScanRow := [
  r0 24 7 5 129 120,
  r0 24 10 2 135 126,
  r0 24 11 1 130 122,
  r2 25 5 6 0 0,
  r0 25 7 4 132 128,
  r0 25 9 2 134 130,
  r3 26 4 6 0 0,
  r0 26 5 5 137 127,
  r0 26 6 4 141 134,
  r0 26 7 3 138 129,
  r0 26 8 2 143 135,
  r0 26 9 1 139 131,
  r0 27 5 4 140 137,
  r3 27 7 2 142 0,
  r2 28 2 6 146 138,
  r0 28 3 5 145 136,
  r0 28 4 4 148 139,
  r1 28 5 3 0 0,
  r1 28 6 2 150 0,
  r2 29 1 6 0 0,
  r0 29 3 4 147 141,
  r0 29 5 2 149 143,
  r0 30 1 5 151 140,
  r0 30 2 4 155 146]
theorem h36_5 : ScanLayer t3 sufficient3 l36_5 :=
  ScanLayer.of_check h37 h38 (by decide +kernel)

def l36_6 : List ScanRow := [
  r0 30 3 3 152 142,
  r0 30 4 2 157 147,
  r0 30 5 1 153 144,
  r0 31 1 4 154 0,
  r0 31 3 2 156 0]
theorem h36_6 : ScanLayer t3 sufficient3 l36_6 :=
  ScanLayer.of_check h37 h38 (by decide +kernel)

def l36 := l36_0 ++ l36_1 ++ l36_2 ++ l36_3 ++ l36_4 ++ l36_5 ++ l36_6
theorem h36 : ScanLayer t3 sufficient3 l36 := (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append h36_0 h36_1) h36_2) h36_3) h36_4) h36_5) h36_6)

def l35_0 : List ScanRow := [
  r0 2 2 31 1 2,
  r0 2 4 29 3 4,
  r1 2 6 27 0 0,
  r0 3 2 30 7 6,
  r0 3 3 29 5 3,
  r0 3 4 28 9 7,
  r0 3 5 27 6 5,
  r0 4 2 29 8 10,
  r0 4 4 27 10 12,
  r3 5 2 28 0 0,
  r2 5 3 27 0 0,
  r0 5 4 26 14 13,
  r1 5 5 25 12 0,
  r2 5 6 24 16 0,
  r5 6 2 27 13 0,
  r3 6 4 25 15 0,
  r0 6 6 23 17 18,
  r0 6 14 15 18 20,
  r0 6 28 1 20 26,
  r2 7 6 22 26 0,
  r1 7 7 21 21 0,
  r2 7 13 15 0 0,
  r6 7 14 14 29 27,
  r1 7 14 14 30 28]
theorem h35_0 : ScanLayer t3 sufficient3 l35_0 :=
  ScanLayer.of_check h36 h37 (by decide +kernel)

def l35_1 : List ScanRow := [
  r14 7 15 13 22 0,
  r6 7 23 5 23 21,
  r3 7 24 4 0 0,
  r3 7 25 3 24 23,
  r3 7 26 2 0 0,
  r3 7 27 1 25 25,
  r0 8 6 21 27 30,
  r2 8 12 15 28 31,
  r0 9 6 20 34 33,
  r2 9 11 15 0 0,
  r8 9 12 14 36 34,
  r2 9 14 12 37 0,
  r2 9 20 6 38 0,
  r2 10 10 15 35 37,
  r0 10 24 1 40 43,
  r2 11 9 15 0 0,
  r0 11 10 14 46 44,
  r2 11 18 6 47 0,
  r0 11 19 5 42 38,
  r3 11 20 4 0 0,
  r3 11 21 3 43 40,
  r3 11 22 2 0 0,
  r3 11 23 1 44 42,
  r2 12 8 15 45 46]
theorem h35_1 : ScanLayer t3 sufficient3 l35_1 :=
  ScanLayer.of_check h36 h37 (by decide +kernel)

def l35_2 : List ScanRow := [
  r0 12 22 1 49 53,
  r2 13 7 15 0 0,
  r2 13 10 12 55 0,
  r2 13 16 6 56 0,
  r0 13 17 5 51 48,
  r3 13 18 4 0 0,
  r3 13 19 3 52 50,
  r3 13 20 2 0 0,
  r3 13 21 1 53 52,
  r2 14 6 15 54 57,
  r11 15 1 19 57 56,
  r11 15 2 18 63 65,
  r2 15 5 15 0 0,
  r1 15 6 14 68 68,
  r3 15 6 14 0 0,
  r0 15 7 13 58 58,
  r0 15 8 12 70 70,
  r0 15 10 10 72 71,
  r0 15 11 9 59 61,
  r0 15 12 8 74 72,
  r0 15 13 7 60 63,
  r0 15 14 6 76 73,
  r11 16 2 17 64 76,
  r2 16 2 17 65 76]
theorem h35_2 : ScanLayer t3 sufficient3 l35_2 :=
  ScanLayer.of_check h36 h37 (by decide +kernel)

def l35_3 : List ScanRow := [
  r0 16 4 15 67 78,
  r0 16 6 13 69 80,
  r0 16 8 11 71 82,
  r0 16 10 9 73 84,
  r0 16 12 7 75 86,
  r0 17 1 17 77 75,
  r0 17 2 16 85 88,
  r0 17 3 15 78 77,
  r0 17 4 14 87 89,
  r0 17 5 13 79 79,
  r0 17 6 12 89 90,
  r0 17 7 11 80 81,
  r0 17 8 10 91 91,
  r0 17 9 9 81 83,
  r0 17 10 8 93 92,
  r0 17 11 7 82 85,
  r0 17 12 6 95 93,
  r0 18 2 15 86 96,
  r0 18 4 13 88 98,
  r0 18 6 11 90 100,
  r0 18 8 9 92 102,
  r0 18 10 7 94 104,
  r0 19 2 14 101 106,
  r0 19 3 13 96 97]
theorem h35_3 : ScanLayer t3 sufficient3 l35_3 :=
  ScanLayer.of_check h36 h37 (by decide +kernel)

def l35_4 : List ScanRow := [
  r0 19 4 12 103 107,
  r0 19 5 11 97 99,
  r0 19 6 10 105 108,
  r0 19 7 9 98 101,
  r0 19 8 8 107 109,
  r0 19 9 7 99 103,
  r0 19 10 6 109 110,
  r3 20 2 13 102 0,
  r3 20 4 11 104 0,
  r0 20 6 9 106 112,
  r0 20 8 7 108 114,
  r0 21 6 8 111 116,
  r0 21 7 7 110 113,
  r0 22 6 7 112 121,
  r0 22 8 5 114 123,
  r0 22 12 1 116 127,
  r0 23 6 6 120 128,
  r0 23 7 5 117 122,
  r3 23 8 4 0 0,
  r3 23 9 3 118 124,
  r3 23 10 2 0 0,
  r3 23 11 1 119 126,
  r0 24 6 5 121 132,
  r0 24 10 1 123 136]
theorem h35_4 : ScanLayer t3 sufficient3 l35_4 :=
  ScanLayer.of_check h36 h37 (by decide +kernel)

def l35_5 : List ScanRow := [
  r0 25 5 5 124 131,
  r0 25 6 4 129 137,
  r0 25 7 3 125 133,
  r0 25 8 2 131 138,
  r0 25 9 1 126 135,
  r0 26 4 5 128 140,
  r0 26 6 3 130 142,
  r0 26 8 1 132 144,
  r2 27 2 6 135 0,
  r2 27 3 5 0 0,
  r0 27 4 4 137 145,
  r1 27 5 3 133 0,
  r3 27 5 3 133 141,
  r3 27 6 2 0 0,
  r3 27 7 1 134 143,
  r0 28 2 5 136 147,
  r0 28 4 3 138 149,
  r1 28 6 1 0 0,
  r0 29 1 5 140 146,
  r0 29 2 4 144 151,
  r0 29 3 3 141 148,
  r0 29 4 2 146 152,
  r0 29 5 1 142 150,
  r0 30 2 3 145 156]
theorem h35_5 : ScanLayer t3 sufficient3 l35_5 :=
  ScanLayer.of_check h36 h37 (by decide +kernel)

def l35_6 : List ScanRow := [
  r0 30 4 1 147 158,
  r0 31 1 3 148 155,
  r0 31 2 2 0 0,
  r0 31 3 1 149 157]
theorem h35_6 : ScanLayer t3 sufficient3 l35_6 :=
  ScanLayer.of_check h36 h37 (by decide +kernel)

def l35 := l35_0 ++ l35_1 ++ l35_2 ++ l35_3 ++ l35_4 ++ l35_5 ++ l35_6
theorem h35 : ScanLayer t3 sufficient3 l35 := (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append h35_0 h35_1) h35_2) h35_3) h35_4) h35_5) h35_6)

def l34_0 : List ScanRow := [
  r0 2 1 31 1 0,
  r0 2 2 30 4 5,
  r0 2 3 29 2 2,
  r0 2 4 28 6 6,
  r0 2 5 27 3 4,
  r0 3 3 28 5 8,
  r0 3 5 26 7 10,
  r0 4 2 28 10 11,
  r0 4 3 27 9 9,
  r2 4 4 26 12 12,
  r1 4 5 25 0 0,
  r4 4 6 24 14 0,
  r0 5 3 26 11 13,
  r2 5 5 24 0 0,
  r3 6 2 26 0 0,
  r3 6 3 25 16 14,
  r3 6 4 24 0 0,
  r0 6 5 23 17 16,
  r2 6 6 22 20 21,
  r1 6 7 21 0 0,
  r2 6 13 15 18 0,
  r6 6 14 14 23 22,
  r1 6 15 13 0 0,
  r0 6 26 2 29 25]
theorem h34_0 : ScanLayer t3 sufficient3 l34_0 :=
  ScanLayer.of_check h35 h36 (by decide +kernel)

def l34_1 : List ScanRow := [
  r0 6 27 1 19 19,
  r1 7 7 20 21 27,
  r0 7 13 14 22 28,
  r2 7 15 12 0 0,
  r13 7 23 4 26 0,
  r3 7 25 2 28 0,
  r0 8 6 20 33 31,
  r2 8 11 15 32 0,
  r8 8 12 14 35 32,
  r2 8 14 12 36 33,
  r4 8 20 6 37 0,
  r0 9 11 14 34 35,
  r2 9 13 12 0 0,
  r2 9 19 6 0 0,
  r2 10 9 15 38 0,
  r0 10 10 14 41 41,
  r7 10 12 12 0 0,
  r3 10 14 10 0 0,
  r2 10 18 6 42 42,
  r0 10 22 2 46 44,
  r0 10 23 1 39 39,
  r2 11 11 12 0 0,
  r2 11 17 6 0 0,
  r3 11 19 4 43 0]
theorem h34_1 : ScanLayer t3 sufficient3 l34_1 :=
  ScanLayer.of_check h35 h36 (by decide +kernel)

def l34_2 : List ScanRow := [
  r3 11 21 2 45 0,
  r2 12 7 15 48 0,
  r2 12 10 12 51 50,
  r2 12 16 6 52 51,
  r0 12 20 2 56 53,
  r0 12 21 1 49 48,
  r0 13 7 14 50 54,
  r2 13 11 10 0 0,
  r2 13 15 6 0 0,
  r3 13 17 4 53 0,
  r3 13 19 2 55 0,
  r0 14 6 14 63 58,
  r0 14 10 10 66 59,
  r0 14 14 6 70 61,
  r11 15 1 18 59 62,
  r0 15 5 14 61 67,
  r0 15 7 12 64 69,
  r0 15 11 8 67 73,
  r0 15 13 6 69 75,
  r11 16 1 17 71 63,
  r0 16 2 16 79 78,
  r0 16 3 15 73 66,
  r0 16 4 14 81 79,
  r0 16 5 13 74 68]
theorem h34_2 : ScanLayer t3 sufficient3 l34_2 :=
  ScanLayer.of_check h35 h36 (by decide +kernel)

def l34_3 : List ScanRow := [
  r0 16 6 12 83 80,
  r0 16 7 11 75 70,
  r0 16 8 10 85 81,
  r0 16 9 9 76 72,
  r0 16 10 8 87 82,
  r0 16 11 7 77 74,
  r0 16 12 6 89 83,
  r0 17 1 16 78 84,
  r0 17 3 14 80 86,
  r0 17 5 12 82 88,
  r0 17 7 10 84 90,
  r0 17 9 8 86 92,
  r0 17 11 6 88 94,
  r0 18 1 15 90 85,
  r0 18 2 14 95 96,
  r0 18 3 13 91 87,
  r0 18 4 12 97 97,
  r0 18 5 11 92 89,
  r0 18 6 10 99 98,
  r0 18 7 9 93 91,
  r0 18 8 8 101 99,
  r0 18 9 7 94 93,
  r0 18 10 6 103 100,
  r0 19 3 12 96 102]
theorem h34_3 : ScanLayer t3 sufficient3 l34_3 :=
  ScanLayer.of_check h35 h36 (by decide +kernel)

def l34_4 : List ScanRow := [
  r0 19 5 10 98 104,
  r0 19 7 8 100 106,
  r3 20 2 12 0 0,
  r3 20 3 11 105 103,
  r3 20 4 10 0 0,
  r0 20 5 9 106 105,
  r0 20 6 8 108 110,
  r0 20 7 7 107 107,
  r0 21 7 6 109 112,
  r0 22 6 6 113 117,
  r0 22 7 5 111 113,
  r0 22 10 2 117 119,
  r0 22 11 1 112 115,
  r2 23 5 6 0 0,
  r0 23 7 4 114 121,
  r3 23 9 2 116 0,
  r3 24 4 6 0 0,
  r0 24 5 5 119 120,
  r0 24 8 2 124 126,
  r0 24 9 1 120 122,
  r0 25 5 4 121 128,
  r0 25 7 2 123 130,
  r3 26 2 6 0 0,
  r2 26 3 5 126 0]
theorem h34_4 : ScanLayer t3 sufficient3 l34_4 :=
  ScanLayer.of_check h35 h36 (by decide +kernel)

def l34_5 : List ScanRow := [
  r3 26 3 5 126 127,
  r0 26 4 4 131 133,
  r0 26 5 3 127 129,
  r0 26 6 2 134 134,
  r0 26 7 1 128 131,
  r2 27 1 6 0 0,
  r0 27 3 4 130 136,
  r1 27 5 2 132 138,
  r3 27 5 2 133 0,
  r0 28 1 5 136 135,
  r0 28 2 4 140 141,
  r0 28 3 3 137 137,
  r0 28 4 2 142 142,
  r0 28 5 1 138 139,
  r0 29 1 4 139 143,
  r0 29 3 2 141 145,
  r0 30 1 3 144 144,
  r0 30 2 2 147 149,
  r0 30 3 1 145 146,
  r0 31 1 2 146 0]
theorem h34_5 : ScanLayer t3 sufficient3 l34_5 :=
  ScanLayer.of_check h35 h36 (by decide +kernel)

def l34 := l34_0 ++ l34_1 ++ l34_2 ++ l34_3 ++ l34_4 ++ l34_5
theorem h34 : ScanLayer t3 sufficient3 l34 := (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append h34_0 h34_1) h34_2) h34_3) h34_4) h34_5)

def l33_0 : List ScanRow := [
  r0 1 1 31 0 0,
  r0 1 2 30 2 1,
  r0 2 2 29 3 5,
  r0 2 4 27 5 7,
  r0 3 2 28 8 8,
  r0 3 3 27 6 6,
  r2 3 4 26 10 0,
  r1 3 5 25 7 0,
  r4 3 6 24 12 0,
  r2 4 2 27 9 11,
  r0 4 4 25 11 13,
  r1 4 6 23 0 0,
  r0 5 2 26 15 15,
  r0 5 3 25 13 12,
  r0 5 4 24 17 16,
  r0 5 5 23 14 14,
  r2 5 6 22 19 0,
  r3 6 2 25 16 0,
  r3 6 4 23 18 0,
  r0 6 6 21 20 21,
  r2 6 12 15 21 22,
  r6 6 14 13 23 25,
  r0 6 26 1 25 30,
  r0 7 6 20 31 31]
theorem h33_0 : ScanLayer t3 sufficient3 l33_0 :=
  ScanLayer.of_check h34 h35 (by decide +kernel)

def l33_1 : List ScanRow := [
  r2 7 11 15 0 0,
  r8 7 12 14 33 32,
  r0 7 13 13 27 24,
  r2 7 14 12 34 0,
  r1 7 15 11 28 0,
  r4 7 20 6 35 0,
  r2 7 21 5 0 0,
  r3 7 22 4 0 0,
  r13 7 23 3 29 27,
  r3 7 24 2 0 0,
  r3 7 25 1 30 29,
  r2 8 10 15 32 34,
  r2 9 9 15 0 0,
  r0 9 10 14 40 38,
  r12 9 12 12 41 0,
  r2 9 14 10 42 0,
  r2 9 18 6 43 0,
  r2 10 8 15 39 40,
  r0 10 22 1 45 47,
  r2 11 7 15 0 0,
  r2 11 10 12 51 0,
  r2 11 16 6 52 0,
  r0 11 17 5 47 42,
  r3 11 18 4 0 0]
theorem h33_1 : ScanLayer t3 sufficient3 l33_1 :=
  ScanLayer.of_check h34 h35 (by decide +kernel)

def l33_2 : List ScanRow := [
  r3 11 19 3 48 44,
  r3 11 20 2 0 0,
  r3 11 21 1 49 46,
  r2 12 6 15 50 50,
  r0 12 20 1 54 57,
  r0 13 6 14 60 58,
  r2 13 10 10 61 0,
  r2 13 14 6 62 0,
  r0 13 15 5 57 52,
  r3 13 16 4 0 0,
  r3 13 17 3 58 54,
  r3 13 18 2 0 0,
  r3 13 19 1 59 56,
  r11 15 1 17 63 60,
  r0 15 2 16 69 72,
  r0 15 5 13 64 62,
  r0 15 6 12 73 74,
  r0 15 7 11 65 65,
  r0 15 8 10 75 75,
  r0 15 11 7 66 68,
  r0 15 12 6 79 77,
  r0 16 2 15 70 80,
  r0 16 4 13 72 82,
  r0 16 6 11 74 84]
theorem h33_2 : ScanLayer t3 sufficient3 l33_2 :=
  ScanLayer.of_check h34 h35 (by decide +kernel)

def l33_3 : List ScanRow := [
  r0 16 8 9 76 86,
  r0 16 10 7 78 88,
  r0 17 1 15 80 79,
  r0 17 2 14 87 90,
  r0 17 3 13 81 81,
  r0 17 4 12 89 91,
  r0 17 5 11 82 83,
  r0 17 6 10 91 92,
  r0 17 7 9 83 85,
  r0 17 8 8 93 93,
  r0 17 9 7 84 87,
  r0 17 10 6 95 94,
  r0 18 2 13 88 96,
  r0 18 4 11 90 98,
  r0 18 6 9 92 100,
  r0 18 8 7 94 102,
  r0 19 2 12 99 104,
  r0 19 3 11 96 97,
  r0 19 4 10 101 105,
  r0 19 5 9 97 99,
  r0 19 6 8 103 106,
  r0 19 7 7 98 101,
  r3 20 2 11 100 0,
  r0 20 6 7 104 109]
theorem h33_3 : ScanLayer t3 sufficient3 l33_3 :=
  ScanLayer.of_check h34 h35 (by decide +kernel)

def l33_4 : List ScanRow := [
  r0 21 6 6 106 110,
  r0 22 6 5 107 114,
  r0 22 10 1 109 118,
  r0 23 5 5 110 113,
  r3 23 6 4 0 0,
  r1 23 7 3 111 0,
  r3 23 7 3 111 115,
  r3 23 8 2 0 0,
  r3 23 9 1 112 117,
  r0 24 4 5 114 121,
  r0 24 8 1 116 125,
  r2 25 2 6 119 0,
  r2 25 3 5 0 0,
  r0 25 4 4 122 126,
  r0 25 5 3 117 122,
  r0 25 6 2 124 127,
  r0 25 7 1 118 124,
  r2 26 2 5 120 130,
  r3 26 2 5 121 0,
  r0 26 4 3 123 132,
  r0 26 6 1 125 135,
  r0 27 1 5 126 129,
  r0 27 2 4 131 136,
  r0 27 3 3 127 131]
theorem h33_4 : ScanLayer t3 sufficient3 l33_4 :=
  ScanLayer.of_check h34 h35 (by decide +kernel)

def l33_5 : List ScanRow := [
  r0 27 4 2 133 137,
  r3 27 5 1 129 134,
  r0 28 2 3 132 141,
  r0 28 4 1 134 143,
  r0 29 1 3 135 140,
  r0 29 2 2 138 144,
  r0 29 3 1 136 142,
  r0 30 2 1 139 148,
  r0 31 1 1 140 147]
theorem h33_5 : ScanLayer t3 sufficient3 l33_5 :=
  ScanLayer.of_check h34 h35 (by decide +kernel)

def l33 := l33_0 ++ l33_1 ++ l33_2 ++ l33_3 ++ l33_4 ++ l33_5
theorem h33 : ScanLayer t3 sufficient3 l33 := (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append h33_0 h33_1) h33_2) h33_3) h33_4) h33_5)

def l32_0 : List ScanRow := [
  r0 1 1 30 1 1,
  r0 2 1 29 3 2,
  r0 2 2 28 5 6,
  r0 2 3 27 4 4,
  r2 2 4 26 7 7,
  r1 2 5 25 0 0,
  r4 2 6 24 9 0,
  r0 3 3 26 6 9,
  r2 3 5 24 0 0,
  r0 4 2 26 13 13,
  r0 4 3 25 11 10,
  r2 4 4 24 15 14,
  r0 4 5 23 12 12,
  r0 5 3 24 14 16,
  r0 5 5 22 16 18,
  r3 6 2 24 0 0,
  r3 6 3 23 19 17,
  r3 6 4 22 0 0,
  r0 6 5 21 20 19,
  r0 6 6 20 24 26,
  r2 6 11 15 21 0,
  r8 6 12 14 26 27,
  r6 6 13 13 22 22,
  r2 6 14 12 28 28]
theorem h32_0 : ScanLayer t3 sufficient3 l32_0 :=
  ScanLayer.of_check h33 h34 (by decide +kernel)

def l32_1 : List ScanRow := [
  r1 6 15 11 0 0,
  r0 6 24 2 34 30,
  r0 6 25 1 23 24,
  r0 7 11 14 25 32,
  r2 7 13 12 0 0,
  r2 7 15 10 0 0,
  r2 7 19 6 0 0,
  r3 7 21 4 31 0,
  r13 7 23 2 33 0,
  r2 8 9 15 36 0,
  r0 8 10 14 38 36,
  r12 8 12 12 39 37,
  r4 8 14 10 40 0,
  r2 8 18 6 41 38,
  r0 9 9 14 37 39,
  r2 9 11 12 0 0,
  r2 9 17 6 0 0,
  r2 10 7 15 42 0,
  r3 10 8 14 0 0,
  r2 10 10 12 45 46,
  r7 10 12 10 0 0,
  r2 10 16 6 46 47,
  r0 10 20 2 50 49,
  r0 10 21 1 43 44]
theorem h32_1 : ScanLayer t3 sufficient3 l32_1 :=
  ScanLayer.of_check h33 h34 (by decide +kernel)

def l32_2 : List ScanRow := [
  r0 11 7 14 44 50,
  r2 11 11 10 0 0,
  r2 11 15 6 0 0,
  r3 11 17 4 47 0,
  r3 11 19 2 49 0,
  r0 12 6 14 54 55,
  r2 12 10 10 55 56,
  r2 12 14 6 56 57,
  r1 12 15 5 0 0,
  r0 12 18 2 60 59,
  r0 12 19 1 53 53,
  r2 13 7 12 0 0,
  r2 13 13 6 0 0,
  r3 13 15 4 57 0,
  r3 13 17 2 59 0,
  r0 14 6 12 65 65,
  r0 14 12 6 69 67,
  r11 15 1 16 62 68,
  r0 15 5 12 64 72,
  r0 15 7 10 66 74,
  r0 15 11 6 68 78,
  r0 16 1 15 70 69,
  r0 16 2 14 76 81,
  r0 16 3 13 71 71]
theorem h32_2 : ScanLayer t3 sufficient3 l32_2 :=
  ScanLayer.of_check h33 h34 (by decide +kernel)

def l32_3 : List ScanRow := [
  r0 16 4 12 78 82,
  r0 16 5 11 72 73,
  r0 16 6 10 80 83,
  r0 16 7 9 73 75,
  r0 16 8 8 82 84,
  r0 16 9 7 74 77,
  r0 16 10 6 84 85,
  r0 17 1 14 75 86,
  r0 17 3 12 77 88,
  r0 17 5 10 79 90,
  r0 17 7 8 81 92,
  r0 18 1 13 85 87,
  r0 18 2 12 89 96,
  r0 18 3 11 86 89,
  r0 18 4 10 91 97,
  r0 18 5 9 87 91,
  r0 18 6 8 93 98,
  r0 18 7 7 88 93,
  r0 19 3 10 90 100,
  r0 19 5 8 92 102,
  r0 19 7 6 94 104,
  r3 20 2 10 0 0,
  r0 20 5 7 96 103,
  r0 20 6 6 97 105]
theorem h32_3 : ScanLayer t3 sufficient3 l32_3 :=
  ScanLayer.of_check h33 h34 (by decide +kernel)

def l32_4 : List ScanRow := [
  r2 21 5 6 0 0,
  r3 22 4 6 0 0,
  r0 22 5 5 98 106,
  r0 22 6 4 101 111,
  r1 22 7 3 0 0,
  r0 22 8 2 104 112,
  r0 22 9 1 99 108,
  r0 23 5 4 100 114,
  r3 23 7 2 103 0,
  r3 24 2 6 0 0,
  r2 24 3 5 106 0,
  r3 24 3 5 106 113,
  r0 24 4 4 110 117,
  r1 24 5 3 0 0,
  r0 24 6 2 112 118,
  r0 24 7 1 107 115,
  r2 25 1 6 0 0,
  r0 25 3 4 109 120,
  r0 25 5 2 111 123,
  r3 26 1 5 115 119,
  r0 26 2 4 119 127,
  r0 26 3 3 116 122,
  r0 26 4 2 121 128,
  r0 26 5 1 117 124]
theorem h32_4 : ScanLayer t3 sufficient3 l32_4 :=
  ScanLayer.of_check h33 h34 (by decide +kernel)

def l32_5 : List ScanRow := [
  r0 27 1 4 118 130,
  r0 27 3 2 120 132,
  r0 28 1 3 123 131,
  r0 28 2 2 126 136,
  r0 28 3 1 124 133,
  r0 29 1 2 125 137,
  r0 30 1 1 128 138,
  r0 31 1 0 129 0]
theorem h32_5 : ScanLayer t3 sufficient3 l32_5 :=
  ScanLayer.of_check h33 h34 (by decide +kernel)

def l32 := l32_0 ++ l32_1 ++ l32_2 ++ l32_3 ++ l32_4 ++ l32_5
theorem h32 : ScanLayer t3 sufficient3 l32 := (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append h32_0 h32_1) h32_2) h32_3) h32_4) h32_5)

def l31_0 : List ScanRow := [
  r0 1 1 29 1 2,
  r0 1 2 28 3 3,
  r0 2 2 27 4 6,
  r0 2 4 25 6 8,
  r1 2 6 23 0 0,
  r0 3 2 26 10 10,
  r0 3 3 25 8 7,
  r2 3 4 24 12 0,
  r0 3 5 23 9 9,
  r0 4 2 25 11 14,
  r0 4 4 23 13 16,
  r0 5 2 24 16 18,
  r0 5 3 23 14 15,
  r0 5 4 22 18 19,
  r0 5 5 21 15 17,
  r0 5 6 20 20 20,
  r3 6 2 23 17 0,
  r3 6 4 21 19 0,
  r2 6 10 15 21 25,
  r1 6 12 13 23 27,
  r0 6 14 11 25 29,
  r0 6 24 1 27 35,
  r2 7 9 15 0 0,
  r0 7 10 14 35 36]
theorem h31_0 : ScanLayer t3 sufficient3 l31_0 :=
  ScanLayer.of_check h32 h33 (by decide +kernel)

def l31_1 : List ScanRow := [
  r8 7 11 13 28 26,
  r12 7 12 12 36 0,
  r0 7 13 11 29 28,
  r4 7 14 10 37 0,
  r1 7 15 9 30 0,
  r2 7 18 6 38 0,
  r0 7 19 5 31 30,
  r3 7 20 4 0 0,
  r3 7 21 3 32 32,
  r3 7 22 2 0 0,
  r13 7 23 1 33 34,
  r2 8 8 15 34 37,
  r2 9 7 15 0 0,
  r0 9 8 14 43 42,
  r2 9 10 12 44 0,
  r12 9 12 10 45 0,
  r2 9 16 6 46 0,
  r2 10 6 15 42 44,
  r0 10 20 1 48 51,
  r0 11 6 14 54 52,
  r2 11 10 10 55 0,
  r2 11 14 6 56 0,
  r0 11 15 5 51 46,
  r3 11 16 4 0 0]
theorem h31_1 : ScanLayer t3 sufficient3 l31_1 :=
  ScanLayer.of_check h32 h33 (by decide +kernel)

def l31_2 : List ScanRow := [
  r3 11 17 3 52 48,
  r3 11 18 2 0 0,
  r3 11 19 1 53 50,
  r0 12 14 5 57 57,
  r0 12 18 1 59 61,
  r2 13 6 12 64 0,
  r2 13 12 6 65 0,
  r0 13 13 5 61 56,
  r3 13 14 4 0 0,
  r3 13 15 3 62 58,
  r3 13 16 2 0 0,
  r3 13 17 1 63 60,
  r11 15 1 15 66 63,
  r0 15 2 14 71 70,
  r0 15 5 11 67 65,
  r0 15 6 10 75 72,
  r0 15 7 9 68 67,
  r0 15 8 8 77 73,
  r0 15 10 6 79 74,
  r0 16 2 13 72 77,
  r0 16 4 11 74 79,
  r0 16 6 9 76 81,
  r0 16 8 7 78 83,
  r0 17 1 13 80 76]
theorem h31_2 : ScanLayer t3 sufficient3 l31_2 :=
  ScanLayer.of_check h32 h33 (by decide +kernel)

def l31_3 : List ScanRow := [
  r0 17 2 12 85 85,
  r0 17 3 11 81 78,
  r0 17 4 10 87 86,
  r0 17 5 9 82 80,
  r0 17 6 8 89 87,
  r0 17 7 7 83 82,
  r0 18 2 11 86 90,
  r0 18 4 9 88 92,
  r0 18 6 7 90 94,
  r0 19 2 10 94 95,
  r0 19 3 9 91 91,
  r3 19 4 8 0 0,
  r0 19 5 7 92 93,
  r0 19 6 6 96 96,
  r3 20 4 7 95 0,
  r1 20 6 5 0 0,
  r0 21 5 5 97 97,
  r0 21 6 4 100 98,
  r0 22 4 5 99 100,
  r0 22 6 3 101 102,
  r0 22 8 1 103 105,
  r2 23 2 6 106 0,
  r2 23 3 5 0 0,
  r0 23 4 4 109 106]
theorem h31_3 : ScanLayer t3 sufficient3 l31_3 :=
  ScanLayer.of_check h32 h33 (by decide +kernel)

def l31_4 : List ScanRow := [
  r1 23 5 3 104 0,
  r3 23 5 3 104 101,
  r3 23 6 2 0 0,
  r3 23 7 1 105 104,
  r2 24 2 5 107 109,
  r3 24 2 5 108 0,
  r0 24 4 3 110 111,
  r0 24 6 1 112 113,
  r0 25 1 5 113 108,
  r0 25 2 4 117 114,
  r0 25 3 3 114 110,
  r0 25 4 2 119 116,
  r0 25 5 1 115 112,
  r0 26 2 3 118 120,
  r0 26 4 1 120 122,
  r0 27 1 3 121 119,
  r0 27 2 2 124 123,
  r0 27 3 1 122 121,
  r0 28 2 1 125 127,
  r0 29 1 1 126 126,
  r0 30 0 1 127 129,
  r0 31 0 0 0 0]
theorem h31_4 : ScanLayer t3 sufficient3 l31_4 :=
  ScanLayer.of_check h32 h33 (by decide +kernel)

def l31 := l31_0 ++ l31_1 ++ l31_2 ++ l31_3 ++ l31_4
theorem h31 : ScanLayer t3 sufficient3 l31 := (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append h31_0 h31_1) h31_2) h31_3) h31_4)

def l30_0 : List ScanRow := [
  r0 1 1 28 1 2,
  r0 2 1 27 3 3,
  r0 2 2 26 6 8,
  r0 2 3 25 4 5,
  r2 2 4 24 8 9,
  r0 2 5 23 5 7,
  r0 3 3 24 7 11,
  r0 3 5 22 9 13,
  r0 4 2 24 12 14,
  r0 4 3 23 11 12,
  r0 4 4 22 14 15,
  r1 4 5 21 0 0,
  r1 4 6 20 16 0,
  r0 5 3 22 13 17,
  r0 5 5 20 15 19,
  r3 6 2 22 0 0,
  r3 6 3 21 18 18,
  r3 6 4 20 0 0,
  r2 6 9 15 19 0,
  r0 6 10 14 24 28,
  r8 6 11 13 20 22,
  r12 6 12 12 26 29,
  r0 6 13 11 21 24,
  r6 6 22 2 34 33]
theorem h30_0 : ScanLayer t3 sufficient3 l30_0 :=
  ScanLayer.of_check h31 h32 (by decide +kernel)

def l30_1 : List ScanRow := [
  r0 6 23 1 22 26,
  r0 7 9 14 23 34,
  r2 7 11 12 0 0,
  r2 7 13 10 0 0,
  r10 7 15 8 29 0,
  r2 7 17 6 0 0,
  r3 7 19 4 31 0,
  r3 7 21 2 33 0,
  r2 8 7 15 36 0,
  r0 8 8 14 38 39,
  r2 8 10 12 39 40,
  r9 8 12 10 40 0,
  r2 8 16 6 41 41,
  r0 9 7 14 37 42,
  r2 9 9 12 0 0,
  r2 9 15 6 0 0,
  r0 10 6 14 44 49,
  r3 10 8 12 0 0,
  r2 10 10 10 45 50,
  r2 10 14 6 46 51,
  r1 10 15 5 0 0,
  r0 10 18 2 50 53,
  r0 10 19 1 43 47,
  r2 11 7 12 0 0]
theorem h30_1 : ScanLayer t3 sufficient3 l30_1 :=
  ScanLayer.of_check h31 h32 (by decide +kernel)

def l30_2 : List ScanRow := [
  r2 11 13 6 0 0,
  r3 11 15 4 47 0,
  r3 11 17 2 49 0,
  r2 12 6 12 54 60,
  r2 12 12 6 55 61,
  r0 12 13 5 52 56,
  r0 12 16 2 59 63,
  r0 12 17 1 53 58,
  r2 13 7 10 0 0,
  r2 13 11 6 0 0,
  r3 13 13 4 56 0,
  r3 13 15 2 58 0,
  r0 14 6 10 64 68,
  r0 14 10 6 67 69,
  r11 15 1 14 61 70,
  r0 15 5 10 63 74,
  r0 15 7 8 65 76,
  r0 16 1 13 68 71,
  r0 16 2 12 73 81,
  r0 16 3 11 69 73,
  r0 16 4 10 75 82,
  r0 16 5 9 70 75,
  r0 16 6 8 77 83,
  r0 16 7 7 71 77]
theorem h30_2 : ScanLayer t3 sufficient3 l30_2 :=
  ScanLayer.of_check h31 h32 (by decide +kernel)

def l30_3 : List ScanRow := [
  r0 17 1 12 72 84,
  r0 17 3 10 74 86,
  r0 17 5 8 76 88,
  r0 17 7 6 78 90,
  r0 18 1 11 79 85,
  r0 18 2 10 82 91,
  r0 18 3 9 80 87,
  r0 18 4 8 84 92,
  r0 18 5 7 81 89,
  r0 18 6 6 86 93,
  r3 19 3 8 83 0,
  r0 19 5 6 85 95,
  r5 20 3 7 87 0,
  r3 20 4 6 0 0,
  r0 20 5 5 88 96,
  r0 21 5 4 89 99,
  r3 22 2 6 0 0,
  r2 22 3 5 91 0,
  r3 22 3 5 91 98,
  r0 22 4 4 96 104,
  r0 22 5 3 92 100,
  r0 22 6 2 99 105,
  r0 22 7 1 93 102,
  r2 23 1 6 0 0]
theorem h30_3 : ScanLayer t3 sufficient3 l30_3 :=
  ScanLayer.of_check h31 h32 (by decide +kernel)

def l30_4 : List ScanRow := [
  r0 23 3 4 95 107,
  r1 23 5 2 97 110,
  r3 23 5 2 98 0,
  r3 24 1 5 102 106,
  r0 24 2 4 106 114,
  r0 24 3 3 103 109,
  r0 24 4 2 108 115,
  r0 24 5 1 104 111,
  r0 25 1 4 105 116,
  r0 25 3 2 107 118,
  r0 26 1 3 110 117,
  r0 26 2 2 113 122,
  r0 26 3 1 111 119,
  r0 27 1 2 112 123,
  r0 28 1 1 115 124,
  r0 29 1 0 116 127,
  r0 30 0 0 118 128]
theorem h30_4 : ScanLayer t3 sufficient3 l30_4 :=
  ScanLayer.of_check h31 h32 (by decide +kernel)

def l30 := l30_0 ++ l30_1 ++ l30_2 ++ l30_3 ++ l30_4
theorem h30 : ScanLayer t3 sufficient3 l30 := (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append h30_0 h30_1) h30_2) h30_3) h30_4)

def l29_0 : List ScanRow := [
  r0 1 1 27 1 2,
  r0 1 2 26 3 3,
  r0 2 2 25 4 7,
  r0 2 4 23 6 9,
  r0 3 2 24 9 10,
  r0 3 3 23 7 8,
  r0 3 4 22 11 11,
  r1 3 5 21 8 0,
  r4 3 6 20 13 0,
  r0 4 2 23 10 13,
  r0 4 4 21 12 15,
  r1 4 6 19 0 0,
  r0 5 2 22 16 17,
  r0 5 3 21 14 14,
  r0 5 4 20 18 18,
  r0 5 5 19 15 16,
  r3 5 6 18 0 0,
  r3 6 2 21 17 0,
  r2 6 8 15 19 23,
  r1 6 10 13 21 25,
  r0 6 12 11 23 27,
  r6 6 22 1 25 35,
  r2 7 7 15 0 0,
  r0 7 8 14 34 36]
theorem h29_0 : ScanLayer t3 sufficient3 l29_0 :=
  ScanLayer.of_check h30 h31 (by decide +kernel)

def l29_1 : List ScanRow := [
  r0 7 9 13 26 24,
  r2 7 10 12 35 0,
  r8 7 11 11 27 26,
  r9 7 12 10 36 0,
  r0 7 13 9 28 28,
  r3 7 14 8 0 0,
  r10 7 15 7 29 0,
  r2 7 16 6 37 0,
  r0 7 17 5 30 30,
  r3 7 18 4 0 0,
  r3 7 19 3 31 32,
  r3 7 20 2 0 0,
  r3 7 21 1 32 34,
  r2 8 6 15 33 37,
  r0 9 6 14 41 42,
  r2 9 8 12 42 0,
  r2 9 10 10 43 0,
  r2 9 14 6 44 0,
  r0 10 14 5 45 47,
  r0 10 18 1 47 51,
  r2 11 6 12 52 0,
  r2 11 12 6 53 0,
  r0 11 13 5 49 46,
  r3 11 14 4 0 0]
theorem h29_1 : ScanLayer t3 sufficient3 l29_1 :=
  ScanLayer.of_check h30 h31 (by decide +kernel)

def l29_2 : List ScanRow := [
  r3 11 15 3 50 48,
  r3 11 16 2 0 0,
  r3 11 17 1 51 50,
  r0 12 12 5 54 56,
  r0 12 16 1 56 60,
  r2 13 6 10 61 0,
  r2 13 10 6 62 0,
  r0 13 11 5 58 55,
  r3 13 12 4 0 0,
  r3 13 13 3 59 57,
  r3 13 14 2 0 0,
  r3 13 15 1 60 59,
  r11 15 1 13 63 62,
  r0 15 2 12 67 68,
  r0 15 5 9 64 64,
  r0 15 6 8 71 70,
  r0 15 7 7 65 66,
  r0 16 2 11 68 74,
  r0 16 4 9 70 76,
  r0 16 6 7 72 78,
  r0 17 1 11 73 73,
  r0 17 2 10 78 79,
  r0 17 3 9 74 75,
  r0 17 4 8 80 80]
theorem h29_2 : ScanLayer t3 sufficient3 l29_2 :=
  ScanLayer.of_check h30 h31 (by decide +kernel)

def l29_3 : List ScanRow := [
  r0 17 5 7 75 77,
  r0 17 6 6 82 81,
  r0 18 2 9 79 83,
  r0 18 4 7 81 85,
  r1 18 6 5 0 0,
  r3 19 2 8 0 0,
  r2 19 3 7 0 0,
  r3 19 3 7 83 84,
  r0 19 4 6 86 87,
  r0 19 5 5 84 86,
  r3 19 6 4 0 0,
  r5 20 2 7 85 0,
  r0 20 4 5 87 89,
  r2 21 2 6 89 0,
  r2 21 3 5 0 0,
  r0 21 4 4 92 91,
  r0 21 5 3 88 90,
  r0 21 6 2 94 92,
  r2 22 2 5 90 95,
  r3 22 2 5 91 0,
  r0 22 4 3 93 97,
  r0 22 6 1 95 100,
  r0 23 1 5 96 94,
  r0 23 2 4 101 101]
theorem h29_3 : ScanLayer t3 sufficient3 l29_3 :=
  ScanLayer.of_check h30 h31 (by decide +kernel)

def l29_4 : List ScanRow := [
  r0 23 3 3 97 96,
  r0 23 4 2 103 103,
  r3 23 5 1 99 99,
  r0 24 2 3 102 107,
  r0 24 4 1 104 109,
  r0 25 1 3 105 106,
  r0 25 2 2 108 110,
  r0 25 3 1 106 108,
  r0 26 2 1 109 114,
  r0 27 1 1 110 113,
  r0 28 0 1 111 116,
  r0 29 0 0 113 117]
theorem h29_4 : ScanLayer t3 sufficient3 l29_4 :=
  ScanLayer.of_check h30 h31 (by decide +kernel)

def l29 := l29_0 ++ l29_1 ++ l29_2 ++ l29_3 ++ l29_4
theorem h29 : ScanLayer t3 sufficient3 l29 := (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append h29_0 h29_1) h29_2) h29_3) h29_4)

def l28_0 : List ScanRow := [
  r0 1 1 26 1 2,
  r0 2 1 25 3 3,
  r0 2 2 24 5 7,
  r0 2 3 23 4 5,
  r0 2 4 22 7 8,
  r1 2 5 21 0 0,
  r4 2 6 20 9 0,
  r0 3 3 22 6 10,
  r2 3 5 20 0 0,
  r0 4 2 22 13 14,
  r0 4 3 21 11 11,
  r0 4 4 20 15 15,
  r0 4 5 19 12 13,
  r1 4 6 18 17 0,
  r0 5 3 20 14 17,
  r3 5 5 18 16 0,
  r3 6 2 20 0 0,
  r2 6 7 15 19 0,
  r0 6 8 14 24 26,
  r0 6 9 13 20 20,
  r2 6 10 12 26 27,
  r8 6 11 11 21 22,
  r0 6 14 8 30 29,
  r1 6 15 7 0 0]
theorem h28_0 : ScanLayer t3 sufficient3 l28_0 :=
  ScanLayer.of_check h29 h30 (by decide +kernel)

def l28_1 : List ScanRow := [
  r0 6 20 2 36 32,
  r6 6 21 1 22 24,
  r0 7 7 14 23 33,
  r2 7 9 12 0 0,
  r2 7 11 10 0 0,
  r3 7 13 8 29 0,
  r2 7 15 6 0 0,
  r3 7 17 4 33 0,
  r3 7 19 2 35 0,
  r0 8 6 14 39 38,
  r2 8 8 12 40 39,
  r4 8 10 10 41 0,
  r2 8 14 6 42 40,
  r2 9 7 12 0 0,
  r2 9 9 10 0 0,
  r2 9 13 6 0 0,
  r2 10 6 12 45 48,
  r3 10 8 10 0 0,
  r2 10 12 6 46 49,
  r0 10 13 5 43 44,
  r0 10 16 2 50 51,
  r0 10 17 1 44 46,
  r2 11 7 10 0 0,
  r2 11 11 6 0 0]
theorem h28_1 : ScanLayer t3 sufficient3 l28_1 :=
  ScanLayer.of_check h29 h30 (by decide +kernel)

def l28_2 : List ScanRow := [
  r0 11 13 4 47 54,
  r3 11 15 2 49 0,
  r2 12 6 10 54 57,
  r2 12 10 6 55 58,
  r0 12 11 5 52 53,
  r0 12 14 2 59 60,
  r0 12 15 1 53 55,
  r2 13 9 6 0 0,
  r3 13 11 4 56 0,
  r3 13 13 2 58 0,
  r3 14 8 6 0 0,
  r2 15 1 12 61 66,
  r0 15 5 8 63 70,
  r0 15 7 6 65 72,
  r0 16 1 11 66 67,
  r0 16 2 10 70 74,
  r0 16 3 9 67 69,
  r0 16 4 8 72 75,
  r0 16 5 7 68 71,
  r0 16 6 6 74 76,
  r0 17 1 10 69 77,
  r0 17 3 8 71 79,
  r0 17 5 6 73 81,
  r0 18 1 9 75 78]
theorem h28_2 : ScanLayer t3 sufficient3 l28_2 :=
  ScanLayer.of_check h29 h30 (by decide +kernel)

def l28_3 : List ScanRow := [
  r0 18 2 8 78 83,
  r0 18 3 7 76 80,
  r0 18 4 6 81 84,
  r0 18 5 5 77 82,
  r0 19 3 6 79 85,
  r0 19 5 4 82 87,
  r3 20 2 6 0 0,
  r2 20 3 5 85 0,
  r3 20 3 5 85 86,
  r0 20 4 4 88 88,
  r1 20 5 3 0 0,
  r1 20 6 2 90 0,
  r2 21 1 6 0 0,
  r0 21 3 4 87 90,
  r0 21 5 2 89 93,
  r3 22 1 5 92 89,
  r0 22 2 4 96 97,
  r0 22 3 3 93 92,
  r0 22 4 2 98 98,
  r0 22 5 1 94 94,
  r0 23 1 4 95 100,
  r0 23 3 2 97 102,
  r0 24 1 3 100 101,
  r0 24 2 2 103 106]
theorem h28_3 : ScanLayer t3 sufficient3 l28_3 :=
  ScanLayer.of_check h29 h30 (by decide +kernel)

def l28_4 : List ScanRow := [
  r0 24 3 1 101 103,
  r0 25 1 2 102 107,
  r0 26 1 1 105 108,
  r0 27 1 0 106 111,
  r0 28 0 0 108 112]
theorem h28_4 : ScanLayer t3 sufficient3 l28_4 :=
  ScanLayer.of_check h29 h30 (by decide +kernel)

def l28 := l28_0 ++ l28_1 ++ l28_2 ++ l28_3 ++ l28_4
theorem h28 : ScanLayer t3 sufficient3 l28 := (ScanLayer.append (ScanLayer.append (ScanLayer.append (ScanLayer.append h28_0 h28_1) h28_2) h28_3) h28_4)

def l27_0 : List ScanRow := [
  r0 1 1 25 1 2,
  r0 1 2 24 3 3,
  r0 2 2 23 4 6,
  r0 2 4 21 6 8,
  r1 2 6 19 0 0,
  r0 3 2 22 10 10,
  r0 3 3 21 8 7,
  r0 3 4 20 12 11,
  r0 3 5 19 9 9,
  r1 3 6 18 14 12,
  r0 4 2 21 11 14,
  r0 4 4 19 13 16,
  r1 4 6 17 0 0,
  r0 5 2 20 17 18,
  r0 5 3 19 15 15,
  r3 5 4 18 0 0,
  r2 5 5 17 0 0,
  r3 5 6 16 0 0,
  r2 6 6 15 18 23,
  r0 6 8 13 20 25,
  r1 6 10 11 22 27,
  r0 6 14 7 24 31,
  r6 6 20 1 26 37,
  r0 7 6 14 34 38]
theorem h27_0 : ScanLayer t3 sufficient3 l27_0 :=
  ScanLayer.of_check h28 h29 (by decide +kernel)

def l27_1 : List ScanRow := [
  r0 7 7 13 27 24,
  r2 7 8 12 35 0,
  r0 7 9 11 28 26,
  r4 7 10 10 36 0,
  r8 7 11 9 29 28,
  r3 7 12 8 0 0,
  r3 7 13 7 30 30,
  r2 7 14 6 37 0,
  r0 7 15 5 31 32,
  r3 7 16 4 0 0,
  r3 7 17 3 32 34,
  r3 7 18 2 0 0,
  r3 7 19 1 33 36,
  r2 9 6 12 41 0,
  r2 9 8 10 42 0,
  r2 9 12 6 43 0,
  r0 10 12 5 44 47,
  r0 10 16 1 46 51,
  r2 11 6 10 51 0,
  r2 11 10 6 52 0,
  r0 11 11 5 48 46,
  r3 11 12 4 0 0,
  r3 11 13 3 49 48,
  r3 11 14 2 0 0]
theorem h27_1 : ScanLayer t3 sufficient3 l27_1 :=
  ScanLayer.of_check h28 h29 (by decide +kernel)

def l27_2 : List ScanRow := [
  r3 11 15 1 50 50,
  r0 12 10 5 53 56,
  r0 12 14 1 55 60,
  r2 13 8 6 59 0,
  r0 13 9 5 56 55,
  r3 13 10 4 0 0,
  r3 13 11 3 57 57,
  r3 13 12 2 0 0,
  r3 13 13 1 58 59,
  r0 15 1 11 60 62,
  r0 15 2 10 64 66,
  r0 15 5 7 61 64,
  r0 15 6 6 68 68,
  r0 16 2 9 65 71,
  r0 16 4 7 67 73,
  r1 16 6 5 0 0,
  r0 17 1 9 69 70,
  r0 17 2 8 73 75,
  r0 17 3 7 70 72,
  r0 17 4 6 75 76,
  r0 17 5 5 71 74,
  r3 17 6 4 0 0,
  r0 18 2 7 74 80,
  r0 18 4 5 76 82]
theorem h27_2 : ScanLayer t3 sufficient3 l27_2 :=
  ScanLayer.of_check h28 h29 (by decide +kernel)

def l27_3 : List ScanRow := [
  r0 19 2 6 79 84,
  r0 19 3 5 77 81,
  r0 19 4 4 82 85,
  r1 19 5 3 78 0,
  r3 19 5 3 78 83,
  r3 19 6 2 0 0,
  r2 20 2 5 80 87,
  r3 20 2 5 81 0,
  r0 20 4 3 83 89,
  r1 20 6 1 0 0,
  r0 21 1 5 85 86,
  r0 21 2 4 89 91,
  r0 21 3 3 86 88,
  r0 21 4 2 91 93,
  r0 21 5 1 87 90,
  r0 22 2 3 90 97,
  r0 22 4 1 92 99,
  r0 23 1 3 93 96,
  r0 23 2 2 96 100,
  r0 23 3 1 94 98,
  r0 24 2 1 97 104,
  r0 25 1 1 98 103,
  r0 26 0 1 99 106,
  r0 27 0 0 101 107]
theorem h27_3 : ScanLayer t3 sufficient3 l27_3 :=
  ScanLayer.of_check h28 h29 (by decide +kernel)

def l27 := l27_0 ++ l27_1 ++ l27_2 ++ l27_3
theorem h27 : ScanLayer t3 sufficient3 l27 := (ScanLayer.append (ScanLayer.append (ScanLayer.append h27_0 h27_1) h27_2) h27_3)

def l26_0 : List ScanRow := [
  r0 1 1 24 1 2,
  r0 2 1 23 3 3,
  r0 2 2 22 6 8,
  r0 2 3 21 4 5,
  r2 2 4 20 8 9,
  r0 2 5 19 5 7,
  r1 2 6 18 10 0,
  r0 3 3 20 7 11,
  r0 3 5 18 9 13,
  r0 4 2 20 14 15,
  r0 4 3 19 12 12,
  r0 4 4 18 16 16,
  r0 4 5 17 13 14,
  r1 4 6 16 18 0,
  r3 5 3 18 15 0,
  r3 5 5 16 17 0,
  r2 6 5 15 19 0,
  r0 6 6 14 24 27,
  r0 6 7 13 20 19,
  r2 6 8 12 26 28,
  r0 6 9 11 21 21,
  r0 6 12 8 30 30,
  r0 6 13 7 22 23,
  r2 6 14 6 32 31]
theorem h26_0 : ScanLayer t3 sufficient3 l26_0 :=
  ScanLayer.of_check h27 h28 (by decide +kernel)

def l26_1 : List ScanRow := [
  r1 6 15 5 0 0,
  r0 6 18 2 36 33,
  r6 6 19 1 23 25,
  r2 7 7 12 0 0,
  r2 7 9 10 0 0,
  r7 7 11 8 29 0,
  r2 7 13 6 0 0,
  r3 7 15 4 33 0,
  r3 7 17 2 35 0,
  r2 8 6 12 38 38,
  r2 8 8 10 39 39,
  r2 8 12 6 40 40,
  r2 9 7 10 0 0,
  r2 9 11 6 0 0,
  r2 10 6 10 43 47,
  r2 10 10 6 44 48,
  r0 10 11 5 41 43,
  r0 10 14 2 48 50,
  r0 10 15 1 42 45,
  r2 11 9 6 0 0,
  r0 11 11 4 45 53,
  r3 11 13 2 47 0,
  r2 12 8 6 52 56,
  r0 12 9 5 50 52]
theorem h26_1 : ScanLayer t3 sufficient3 l26_1 :=
  ScanLayer.of_check h27 h28 (by decide +kernel)

def l26_2 : List ScanRow := [
  r0 12 12 2 56 58,
  r0 12 13 1 51 54,
  r2 13 7 6 0 0,
  r3 13 9 4 53 0,
  r3 13 11 2 55 0,
  r0 14 6 6 61 62,
  r0 15 1 10 58 63,
  r0 15 5 6 60 67,
  r0 16 1 9 62 64,
  r0 16 2 8 66 70,
  r0 16 3 7 63 66,
  r0 16 4 6 68 71,
  r0 16 5 5 64 68,
  r0 17 1 8 65 72,
  r0 17 3 6 67 74,
  r0 17 5 4 69 76,
  r0 18 1 7 71 73,
  r0 18 2 6 73 77,
  r0 18 3 5 72 75,
  r0 18 4 4 75 78,
  r1 18 5 3 0 0,
  r1 18 6 2 78 0,
  r2 19 1 6 0 0,
  r0 19 3 4 74 80]
theorem h26_2 : ScanLayer t3 sufficient3 l26_2 :=
  ScanLayer.of_check h27 h28 (by decide +kernel)

def l26_3 : List ScanRow := [
  r1 19 5 2 76 83,
  r3 19 5 2 77 0,
  r3 20 1 5 80 79,
  r0 20 2 4 84 86,
  r0 20 3 3 81 82,
  r0 20 4 2 86 87,
  r0 20 5 1 82 84,
  r0 21 1 4 83 88,
  r0 21 3 2 85 90,
  r0 22 1 3 88 89,
  r0 22 2 2 91 94,
  r0 22 3 1 89 91,
  r0 23 1 2 90 95,
  r0 24 1 1 93 96,
  r0 25 1 0 94 99,
  r0 26 0 0 96 100]
theorem h26_3 : ScanLayer t3 sufficient3 l26_3 :=
  ScanLayer.of_check h27 h28 (by decide +kernel)

def l26 := l26_0 ++ l26_1 ++ l26_2 ++ l26_3
theorem h26 : ScanLayer t3 sufficient3 l26 := (ScanLayer.append (ScanLayer.append (ScanLayer.append h26_0 h26_1) h26_2) h26_3)

def l25_0 : List ScanRow := [
  r0 1 1 23 1 2,
  r0 1 2 22 3 3,
  r0 2 2 21 4 7,
  r0 2 4 19 6 9,
  r1 2 6 17 0 0,
  r0 3 2 20 10 11,
  r0 3 3 19 8 8,
  r0 3 4 18 12 12,
  r0 3 5 17 9 10,
  r1 3 6 16 14 13,
  r0 4 2 19 11 15,
  r2 4 4 17 13 17,
  r1 4 6 15 0 0,
  r3 5 2 18 0 0,
  r2 5 3 17 0 0,
  r3 5 4 16 0 0,
  r2 5 5 15 0 0,
  r0 5 6 14 18 19,
  r5 6 4 15 17 0,
  r0 6 6 13 19 25,
  r0 6 8 11 21 27,
  r0 6 12 7 23 31,
  r0 6 14 5 25 33,
  r6 6 18 1 27 37]
theorem h25_0 : ScanLayer t3 sufficient3 l25_0 :=
  ScanLayer.of_check h26 h27 (by decide +kernel)

def l25_1 : List ScanRow := [
  r2 7 6 12 34 0,
  r0 7 7 11 28 26,
  r2 7 8 10 35 0,
  r0 7 9 9 29 28,
  r3 7 10 8 0 0,
  r7 7 11 7 30 30,
  r2 7 12 6 36 0,
  r0 7 13 5 31 32,
  r3 7 14 4 0 0,
  r3 7 15 3 32 34,
  r3 7 16 2 0 0,
  r3 7 17 1 33 36,
  r2 9 6 10 39 0,
  r2 9 10 6 40 0,
  r0 10 10 5 41 45,
  r0 10 14 1 43 49,
  r2 11 8 6 47 0,
  r0 11 9 5 44 44,
  r3 11 10 4 0 0,
  r3 11 11 3 45 46,
  r3 11 12 2 0 0,
  r3 11 13 1 46 48,
  r0 12 8 5 48 53,
  r0 12 12 1 50 57]
theorem h25_1 : ScanLayer t3 sufficient3 l25_1 :=
  ScanLayer.of_check h26 h27 (by decide +kernel)

def l25_2 : List ScanRow := [
  r2 13 6 6 54 0,
  r0 13 7 5 51 52,
  r3 13 8 4 0 0,
  r3 13 9 3 52 54,
  r3 13 10 2 0 0,
  r3 13 11 1 53 56,
  r1 14 6 5 0 0,
  r0 15 1 9 55 59,
  r0 15 2 8 58 62,
  r0 15 5 5 56 61,
  r3 15 6 4 0 0,
  r0 16 2 7 59 67,
  r0 16 4 5 61 69,
  r0 17 1 7 62 66,
  r0 17 2 6 66 71,
  r0 17 3 5 63 68,
  r0 17 4 4 68 72,
  r1 17 5 3 64 0,
  r3 17 5 3 64 70,
  r3 17 6 2 0 0,
  r0 18 2 5 67 74,
  r0 18 4 3 69 76,
  r1 18 6 1 0 0,
  r0 19 1 5 71 73]
theorem h25_2 : ScanLayer t3 sufficient3 l25_2 :=
  ScanLayer.of_check h26 h27 (by decide +kernel)

def l25_3 : List ScanRow := [
  r0 19 2 4 76 79,
  r0 19 3 3 72 75,
  r0 19 4 2 78 81,
  r3 19 5 1 74 78,
  r0 20 2 3 77 85,
  r0 20 4 1 79 87,
  r0 21 1 3 80 84,
  r0 21 2 2 83 88,
  r0 21 3 1 81 86,
  r0 22 2 1 84 92,
  r0 23 1 1 85 91,
  r0 24 0 1 86 94,
  r0 25 0 0 88 95]
theorem h25_3 : ScanLayer t3 sufficient3 l25_3 :=
  ScanLayer.of_check h26 h27 (by decide +kernel)

def l25 := l25_0 ++ l25_1 ++ l25_2 ++ l25_3
theorem h25 : ScanLayer t3 sufficient3 l25 := (ScanLayer.append (ScanLayer.append (ScanLayer.append h25_0 h25_1) h25_2) h25_3)

def l24_0 : List ScanRow := [
  r0 1 1 22 1 2,
  r0 2 1 21 3 3,
  r0 2 2 20 6 8,
  r0 2 3 19 4 5,
  r0 2 4 18 8 9,
  r0 2 5 17 5 7,
  r1 2 6 16 10 0,
  r0 3 3 18 7 11,
  r0 3 5 16 9 13,
  r0 4 2 18 14 15,
  r2 4 3 17 12 0,
  r0 4 4 16 16 16,
  r0 4 5 15 13 14,
  r1 4 6 14 18 0,
  r3 5 3 16 15 0,
  r0 5 5 14 17 17,
  r5 6 3 15 19 0,
  r3 6 4 14 0 0,
  r0 6 5 13 20 18,
  r2 6 6 12 25 28,
  r0 6 7 11 21 20,
  r1 6 10 8 29 30,
  r0 6 11 7 22 22,
  r2 6 12 6 31 31]
theorem h24_0 : ScanLayer t3 sufficient3 l24_0 :=
  ScanLayer.of_check h25 h26 (by decide +kernel)

def l24_1 : List ScanRow := [
  r0 6 13 5 23 24,
  r0 6 16 2 35 33,
  r6 6 17 1 24 26,
  r2 7 7 10 0 0,
  r3 7 9 8 28 0,
  r2 7 11 6 0 0,
  r3 7 13 4 32 0,
  r3 7 15 2 34 0,
  r2 8 6 10 37 37,
  r2 8 10 6 38 38,
  r2 9 9 6 0 0,
  r2 10 8 6 41 44,
  r0 10 9 5 39 40,
  r0 10 12 2 45 46,
  r0 10 13 1 40 42,
  r2 11 7 6 0 0,
  r0 11 9 4 42 48,
  r3 11 11 2 44 0,
  r2 12 6 6 49 51,
  r0 12 7 5 47 47,
  r0 12 10 2 53 53,
  r0 12 11 1 48 49,
  r2 13 5 6 0 0,
  r3 13 7 4 50 0]
theorem h24_1 : ScanLayer t3 sufficient3 l24_1 :=
  ScanLayer.of_check h25 h26 (by decide +kernel)

def l24_2 : List ScanRow := [
  r3 13 9 2 52 0,
  r3 14 4 6 0 0,
  r0 14 5 5 55 54,
  r0 15 1 8 56 57,
  r0 15 5 4 58 61,
  r0 16 1 7 60 58,
  r0 16 2 6 63 63,
  r0 16 3 5 61 60,
  r0 16 4 4 65 64,
  r1 16 5 3 0 0,
  r1 16 6 2 68 0,
  r0 17 1 6 62 65,
  r0 17 3 4 64 67,
  r1 17 5 2 66 69,
  r3 17 5 2 67 0,
  r0 18 1 5 69 66,
  r0 18 2 4 73 72,
  r0 18 3 3 70 68,
  r0 18 4 2 75 73,
  r0 18 5 1 71 70,
  r0 19 1 4 72 75,
  r0 19 3 2 74 77,
  r0 20 1 3 77 76,
  r0 20 2 2 80 81]
theorem h24_2 : ScanLayer t3 sufficient3 l24_2 :=
  ScanLayer.of_check h25 h26 (by decide +kernel)

def l24_3 : List ScanRow := [
  r0 20 3 1 78 78,
  r0 21 1 2 79 82,
  r0 22 1 1 82 83,
  r0 23 1 0 83 86,
  r0 24 0 0 85 87]
theorem h24_3 : ScanLayer t3 sufficient3 l24_3 :=
  ScanLayer.of_check h25 h26 (by decide +kernel)

def l24 := l24_0 ++ l24_1 ++ l24_2 ++ l24_3
theorem h24 : ScanLayer t3 sufficient3 l24 := (ScanLayer.append (ScanLayer.append (ScanLayer.append h24_0 h24_1) h24_2) h24_3)

def l23_0 : List ScanRow := [
  r0 1 1 21 1 2,
  r0 1 2 20 3 3,
  r0 2 2 19 4 7,
  r0 2 4 17 6 9,
  r1 2 6 15 0 0,
  r0 3 2 18 10 11,
  r0 3 3 17 8 8,
  r0 3 4 16 12 12,
  r0 3 5 15 9 10,
  r1 3 6 14 14 13,
  r2 4 2 17 11 15,
  r2 4 4 15 13 17,
  r1 4 6 13 0 0,
  r3 5 2 16 0 0,
  r2 5 3 15 0 0,
  r0 5 4 14 18 19,
  r0 5 5 13 16 18,
  r2 5 6 12 20 0,
  r5 6 2 15 17 0,
  r3 6 4 13 19 0,
  r0 6 6 11 21 26,
  r1 6 10 7 23 30,
  r0 6 12 5 25 32,
  r6 6 16 1 27 36]
theorem h23_0 : ScanLayer t3 sufficient3 l23_0 :=
  ScanLayer.of_check h24 h25 (by decide +kernel)

def l23_1 : List ScanRow := [
  r2 7 6 10 33 0,
  r0 7 7 9 28 27,
  r3 7 8 8 0 0,
  r3 7 9 7 29 29,
  r2 7 10 6 34 0,
  r0 7 11 5 30 31,
  r3 7 12 4 0 0,
  r3 7 13 3 31 33,
  r3 7 14 2 0 0,
  r3 7 15 1 32 35,
  r2 9 8 6 36 0,
  r0 10 8 5 37 42,
  r0 10 12 1 39 46,
  r2 11 6 6 43 0,
  r0 11 7 5 40 41,
  r3 11 8 4 0 0,
  r3 11 9 3 41 43,
  r3 11 10 2 0 0,
  r3 11 11 1 42 45,
  r0 12 6 5 44 50,
  r0 12 10 1 46 54,
  r0 13 5 5 47 49,
  r3 13 6 4 0 0,
  r3 13 7 3 48 51]
theorem h23_1 : ScanLayer t3 sufficient3 l23_1 :=
  ScanLayer.of_check h24 h25 (by decide +kernel)

def l23_2 : List ScanRow := [
  r3 13 8 2 0 0,
  r3 13 9 1 49 53,
  r0 14 4 5 51 58,
  r0 15 1 7 52 57,
  r0 15 2 6 55 60,
  r2 15 3 5 0 0,
  r0 15 4 4 57 61,
  r1 15 5 3 53 0,
  r3 15 5 3 53 59,
  r3 15 6 2 0 0,
  r0 16 2 5 56 64,
  r0 16 4 3 58 66,
  r1 16 6 1 0 0,
  r0 17 1 5 60 63,
  r0 17 2 4 65 69,
  r0 17 3 3 61 65,
  r0 17 4 2 67 70,
  r3 17 5 1 63 68,
  r0 18 2 3 66 74,
  r0 18 4 1 68 76,
  r0 19 1 3 69 73,
  r0 19 2 2 72 77,
  r0 19 3 1 70 75,
  r0 20 2 1 73 81]
theorem h23_2 : ScanLayer t3 sufficient3 l23_2 :=
  ScanLayer.of_check h24 h25 (by decide +kernel)

def l23_3 : List ScanRow := [
  r0 21 1 1 74 80,
  r0 22 0 1 75 83,
  r0 23 0 0 77 84]
theorem h23_3 : ScanLayer t3 sufficient3 l23_3 :=
  ScanLayer.of_check h24 h25 (by decide +kernel)

def l23 := l23_0 ++ l23_1 ++ l23_2 ++ l23_3
theorem h23 : ScanLayer t3 sufficient3 l23 := (ScanLayer.append (ScanLayer.append (ScanLayer.append h23_0 h23_1) h23_2) h23_3)

def l22_0 : List ScanRow := [
  r0 1 1 20 1 2,
  r0 2 1 19 3 3,
  r0 2 2 18 6 8,
  r0 2 3 17 4 5,
  r0 2 4 16 8 9,
  r0 2 5 15 5 7,
  r1 2 6 14 10 0,
  r0 3 3 16 7 11,
  r0 3 5 14 9 13,
  r0 4 2 16 14 15,
  r2 4 3 15 12 0,
  r0 4 4 14 16 16,
  r0 4 5 13 13 14,
  r4 4 6 12 18 0,
  r0 5 3 14 15 17,
  r0 5 5 12 17 19,
  r3 6 2 14 0 0,
  r3 6 3 13 20 18,
  r3 6 4 12 0 0,
  r0 6 5 11 21 20,
  r2 6 6 10 25 28,
  r0 6 8 8 27 29,
  r0 6 9 7 22 22,
  r2 6 10 6 29 30]
theorem h22_0 : ScanLayer t3 sufficient3 l22_0 :=
  ScanLayer.of_check h23 h24 (by decide +kernel)

def l22_1 : List ScanRow := [
  r0 6 11 5 23 24,
  r0 6 14 2 33 32,
  r6 6 15 1 24 26,
  r3 7 7 8 26 0,
  r2 7 9 6 0 0,
  r3 7 11 4 30 0,
  r3 7 13 2 32 0,
  r2 8 8 6 35 35,
  r2 9 7 6 0 0,
  r2 10 6 6 38 40,
  r0 10 7 5 36 36,
  r0 10 10 2 42 42,
  r0 10 11 1 37 38,
  r2 11 5 6 0 0,
  r0 11 7 4 39 44,
  r3 11 9 2 41 0,
  r3 12 4 6 0 0,
  r0 12 5 5 44 43,
  r0 12 8 2 49 49,
  r0 12 9 1 45 45,
  r0 13 5 4 46 51,
  r3 13 7 2 48 0,
  r3 14 2 6 0 0,
  r2 14 3 5 51 0]
theorem h22_1 : ScanLayer t3 sufficient3 l22_1 :=
  ScanLayer.of_check h23 h24 (by decide +kernel)

def l22_2 : List ScanRow := [
  r3 14 3 5 51 50,
  r0 14 4 4 55 53,
  r1 14 5 3 0 0,
  r1 14 6 2 58 0,
  r0 15 1 6 52 54,
  r0 15 3 4 54 56,
  r1 15 5 2 56 58,
  r3 15 5 2 57 0,
  r0 16 1 5 59 55,
  r0 16 2 4 63 61,
  r0 16 3 3 60 57,
  r0 16 4 2 65 62,
  r0 16 5 1 61 59,
  r0 17 1 4 62 64,
  r0 17 3 2 64 66,
  r0 18 1 3 67 65,
  r0 18 2 2 70 70,
  r0 18 3 1 68 67,
  r0 19 1 2 69 71,
  r0 20 1 1 72 72,
  r0 21 1 0 73 75,
  r0 22 0 0 75 76]
theorem h22_2 : ScanLayer t3 sufficient3 l22_2 :=
  ScanLayer.of_check h23 h24 (by decide +kernel)

def l22 := l22_0 ++ l22_1 ++ l22_2
theorem h22 : ScanLayer t3 sufficient3 l22 := (ScanLayer.append (ScanLayer.append h22_0 h22_1) h22_2)

def l21_0 : List ScanRow := [
  r0 1 1 19 1 2,
  r0 1 2 18 3 3,
  r0 2 2 17 4 7,
  r0 2 4 15 6 9,
  r1 2 6 13 0 0,
  r0 3 2 16 10 11,
  r0 3 3 15 8 8,
  r0 3 4 14 12 12,
  r0 3 5 13 9 10,
  r4 3 6 12 14 0,
  r2 4 2 15 11 15,
  r0 4 4 13 13 17,
  r1 4 6 11 0 0,
  r0 5 2 14 17 19,
  r0 5 3 13 15 16,
  r0 5 4 12 19 20,
  r0 5 5 11 16 18,
  r2 5 6 10 21 0,
  r3 6 2 13 18 0,
  r3 6 4 11 20 0,
  r0 6 8 7 23 28,
  r0 6 10 5 25 30,
  r6 6 14 1 27 34,
  r3 7 6 8 0 0]
theorem h21_0 : ScanLayer t3 sufficient3 l21_0 :=
  ScanLayer.of_check h22 h23 (by decide +kernel)

def l21_1 : List ScanRow := [
  r3 7 7 7 28 27,
  r2 7 8 6 32 0,
  r0 7 9 5 29 29,
  r3 7 10 4 0 0,
  r3 7 11 3 30 31,
  r3 7 12 2 0 0,
  r3 7 13 1 31 33,
  r2 9 6 6 34 0,
  r0 10 6 5 35 39,
  r0 10 10 1 37 43,
  r0 11 5 5 38 38,
  r3 11 6 4 0 0,
  r3 11 7 3 39 40,
  r3 11 8 2 0 0,
  r3 11 9 1 40 42,
  r0 12 4 5 42 46,
  r0 12 8 1 44 50,
  r2 13 2 6 47 0,
  r2 13 3 5 0 0,
  r0 13 4 4 50 51,
  r1 13 5 3 45 0,
  r3 13 5 3 45 47,
  r3 13 6 2 0 0,
  r3 13 7 1 46 49]
theorem h21_1 : ScanLayer t3 sufficient3 l21_1 :=
  ScanLayer.of_check h22 h23 (by decide +kernel)

def l21_2 : List ScanRow := [
  r2 14 2 5 48 54,
  r3 14 2 5 49 0,
  r0 14 4 3 51 56,
  r1 14 6 1 0 0,
  r0 15 1 5 53 53,
  r0 15 2 4 58 59,
  r0 15 3 3 54 55,
  r0 15 4 2 60 60,
  r3 15 5 1 56 58,
  r0 16 2 3 59 64,
  r0 16 4 1 61 66,
  r0 17 1 3 62 63,
  r0 17 2 2 65 67,
  r0 17 3 1 63 65,
  r0 18 2 1 66 71,
  r0 19 1 1 67 70,
  r0 20 0 1 68 73,
  r0 21 0 0 70 74]
theorem h21_2 : ScanLayer t3 sufficient3 l21_2 :=
  ScanLayer.of_check h22 h23 (by decide +kernel)

def l21 := l21_0 ++ l21_1 ++ l21_2
theorem h21 : ScanLayer t3 sufficient3 l21 := (ScanLayer.append (ScanLayer.append h21_0 h21_1) h21_2)

def l20_0 : List ScanRow := [
  r0 1 1 18 1 2,
  r0 2 1 17 3 3,
  r0 2 2 16 6 8,
  r0 2 3 15 4 5,
  r0 2 4 14 8 9,
  r0 2 5 13 5 7,
  r4 2 6 12 10 0,
  r0 3 3 14 7 11,
  r0 3 5 12 9 13,
  r0 4 2 14 14 15,
  r0 4 3 13 12 12,
  r0 4 4 12 16 16,
  r0 4 5 11 13 14,
  r4 4 6 10 18 0,
  r0 5 3 12 15 18,
  r0 5 5 10 17 20,
  r3 6 2 12 0 0,
  r3 6 3 11 20 19,
  r3 6 4 10 0 0,
  r0 6 6 8 24 28,
  r0 6 7 7 21 22,
  r2 6 8 6 26 29,
  r0 6 9 5 22 24,
  r0 6 12 2 30 31]
theorem h20_0 : ScanLayer t3 sufficient3 l20_0 :=
  ScanLayer.of_check h21 h22 (by decide +kernel)

def l20_1 : List ScanRow := [
  r6 6 13 1 23 26,
  r2 7 7 6 0 0,
  r3 7 9 4 27 0,
  r3 7 11 2 29 0,
  r2 8 6 6 32 33,
  r2 9 5 6 0 0,
  r3 10 4 6 0 0,
  r0 10 5 5 33 34,
  r0 10 8 2 38 40,
  r0 10 9 1 34 36,
  r0 11 5 4 35 42,
  r3 11 7 2 37 0,
  r3 12 2 6 0 0,
  r2 12 3 5 40 0,
  r3 12 3 5 40 41,
  r0 12 4 4 44 45,
  r1 12 5 3 0 0,
  r0 12 6 2 47 46,
  r0 12 7 1 41 43,
  r2 13 1 6 0 0,
  r0 13 3 4 43 48,
  r1 13 5 2 45 51,
  r3 13 5 2 46 0,
  r3 14 1 5 50 47]
theorem h20_1 : ScanLayer t3 sufficient3 l20_1 :=
  ScanLayer.of_check h21 h22 (by decide +kernel)

def l20_2 : List ScanRow := [
  r0 14 2 4 54 54,
  r0 14 3 3 51 50,
  r0 14 4 2 56 55,
  r0 14 5 1 52 52,
  r0 15 1 4 53 57,
  r0 15 3 2 55 59,
  r0 16 1 3 58 58,
  r0 16 2 2 61 63,
  r0 16 3 1 59 60,
  r0 17 1 2 60 64,
  r0 18 1 1 63 65,
  r0 19 1 0 64 68,
  r0 20 0 0 66 69]
theorem h20_2 : ScanLayer t3 sufficient3 l20_2 :=
  ScanLayer.of_check h21 h22 (by decide +kernel)

def l20 := l20_0 ++ l20_1 ++ l20_2
theorem h20 : ScanLayer t3 sufficient3 l20 := (ScanLayer.append (ScanLayer.append h20_0 h20_1) h20_2)

def l19_0 : List ScanRow := [
  r0 1 1 17 1 2,
  r0 1 2 16 3 3,
  r0 2 2 15 4 7,
  r0 2 4 13 6 9,
  r1 2 6 11 0 0,
  r0 3 2 14 10 11,
  r0 3 3 13 8 8,
  r0 3 4 12 12 12,
  r0 3 5 11 9 10,
  r4 3 6 10 14 0,
  r0 4 2 13 11 15,
  r0 4 4 11 13 17,
  r1 4 6 9 0 0,
  r0 5 2 12 17 19,
  r0 5 3 11 15 16,
  r0 5 4 10 19 20,
  r0 5 5 9 16 18,
  r3 5 6 8 0 0,
  r3 6 2 11 18 0,
  r0 6 6 7 21 25,
  r0 6 8 5 23 27,
  r1 6 12 1 25 31,
  r2 7 6 6 29 0,
  r0 7 7 5 26 26]
theorem h19_0 : ScanLayer t3 sufficient3 l19_0 :=
  ScanLayer.of_check h20 h21 (by decide +kernel)

def l19_1 : List ScanRow := [
  r3 7 8 4 0 0,
  r3 7 9 3 27 28,
  r3 7 10 2 0 0,
  r3 7 11 1 28 30,
  r1 8 6 5 0 0,
  r2 9 4 6 31 0,
  r0 9 5 5 30 32,
  r3 9 6 4 0 0,
  r0 10 4 5 32 35,
  r0 10 8 1 34 39,
  r2 11 2 6 37 0,
  r2 11 3 5 0 0,
  r0 11 4 4 40 40,
  r1 11 5 3 35 0,
  r3 11 5 3 35 36,
  r3 11 6 2 0 0,
  r3 11 7 1 36 38,
  r2 12 2 5 38 43,
  r3 12 2 5 39 0,
  r0 12 4 3 41 45,
  r0 12 6 1 43 48,
  r0 13 1 5 44 42,
  r0 13 2 4 49 49,
  r0 13 3 3 45 44]
theorem h19_1 : ScanLayer t3 sufficient3 l19_1 :=
  ScanLayer.of_check h20 h21 (by decide +kernel)

def l19_2 : List ScanRow := [
  r0 13 4 2 51 51,
  r3 13 5 1 47 47,
  r0 14 2 3 50 55,
  r0 14 4 1 52 57,
  r0 15 1 3 53 54,
  r0 15 2 2 56 58,
  r0 15 3 1 54 56,
  r0 16 2 1 57 62,
  r0 17 1 1 58 61,
  r0 18 0 1 59 64,
  r0 19 0 0 61 65]
theorem h19_2 : ScanLayer t3 sufficient3 l19_2 :=
  ScanLayer.of_check h20 h21 (by decide +kernel)

def l19 := l19_0 ++ l19_1 ++ l19_2
theorem h19 : ScanLayer t3 sufficient3 l19 := (ScanLayer.append (ScanLayer.append h19_0 h19_1) h19_2)

def l18_0 : List ScanRow := [
  r0 1 1 16 1 2,
  r0 2 1 15 3 3,
  r0 2 2 14 6 8,
  r0 2 3 13 4 5,
  r0 2 4 12 8 9,
  r0 2 5 11 5 7,
  r4 2 6 10 10 0,
  r0 3 3 12 7 11,
  r0 3 5 10 9 13,
  r0 4 2 12 14 15,
  r0 4 3 11 12 12,
  r0 4 4 10 16 16,
  r0 4 5 9 13 14,
  r1 4 6 8 18 0,
  r0 5 3 10 15 18,
  r3 5 5 8 17 0,
  r3 6 2 10 0 0,
  r0 6 5 7 20 20,
  r2 6 6 6 23 26,
  r0 6 7 5 21 22,
  r0 6 10 2 27 28,
  r0 6 11 1 22 24,
  r2 7 5 6 0 0,
  r3 7 7 4 24 0]
theorem h18_0 : ScanLayer t3 sufficient3 l18_0 :=
  ScanLayer.of_check h19 h20 (by decide +kernel)

def l18_1 : List ScanRow := [
  r3 7 9 2 26 0,
  r2 8 4 6 30 30,
  r0 8 5 5 29 29,
  r2 9 3 6 0 0,
  r0 9 5 4 31 32,
  r3 10 2 6 0 0,
  r2 10 3 5 33 0,
  r3 10 3 5 33 31,
  r0 10 4 4 37 35,
  r1 10 5 3 0 0,
  r0 10 6 2 40 36,
  r0 10 7 1 34 33,
  r2 11 1 6 0 0,
  r0 11 3 4 36 38,
  r1 11 5 2 38 41,
  r3 11 5 2 39 0,
  r3 12 1 5 43 37,
  r0 12 2 4 47 45,
  r0 12 3 3 44 40,
  r0 12 4 2 49 46,
  r0 12 5 1 45 42,
  r0 13 1 4 46 48,
  r0 13 3 2 48 50,
  r0 14 1 3 51 49]
theorem h18_1 : ScanLayer t3 sufficient3 l18_1 :=
  ScanLayer.of_check h19 h20 (by decide +kernel)

def l18_2 : List ScanRow := [
  r0 14 2 2 54 54,
  r0 14 3 1 52 51,
  r0 15 1 2 53 55,
  r0 16 1 1 56 56,
  r0 17 1 0 57 59,
  r0 18 0 0 59 60]
theorem h18_2 : ScanLayer t3 sufficient3 l18_2 :=
  ScanLayer.of_check h19 h20 (by decide +kernel)

def l18 := l18_0 ++ l18_1 ++ l18_2
theorem h18 : ScanLayer t3 sufficient3 l18 := (ScanLayer.append (ScanLayer.append h18_0 h18_1) h18_2)

def l17_0 : List ScanRow := [
  r0 1 1 15 1 2,
  r0 1 2 14 3 3,
  r0 2 2 13 4 7,
  r0 2 4 11 6 9,
  r1 2 6 9 0 0,
  r0 3 2 12 10 11,
  r0 3 3 11 8 8,
  r0 3 4 10 12 12,
  r0 3 5 9 9 10,
  r1 3 6 8 14 13,
  r0 4 2 11 11 15,
  r0 4 4 9 13 17,
  r1 4 6 7 0 0,
  r0 5 2 10 17 19,
  r0 5 3 9 15 16,
  r3 5 4 8 0 0,
  r3 5 5 7 16 18,
  r2 5 6 6 19 0,
  r3 6 4 7 18 0,
  r0 6 6 5 20 24,
  r0 6 10 1 22 28,
  r0 7 5 5 23 23,
  r3 7 6 4 0 0,
  r3 7 7 3 24 25]
theorem h17_0 : ScanLayer t3 sufficient3 l17_0 :=
  ScanLayer.of_check h18 h19 (by decide +kernel)

def l17_1 : List ScanRow := [
  r3 7 8 2 0 0,
  r3 7 9 1 25 27,
  r0 8 4 5 27 31,
  r2 9 2 6 30 0,
  r0 9 3 5 28 30,
  r0 9 4 4 33 33,
  r1 9 5 3 29 0,
  r3 9 5 3 29 32,
  r3 9 6 2 0 0,
  r2 10 2 5 31 36,
  r3 10 2 5 32 0,
  r0 10 4 3 34 38,
  r0 10 6 1 36 41,
  r0 11 1 5 37 35,
  r0 11 2 4 42 42,
  r0 11 3 3 38 37,
  r0 11 4 2 44 44,
  r3 11 5 1 40 40,
  r0 12 2 3 43 48,
  r0 12 4 1 45 50,
  r0 13 1 3 46 47,
  r0 13 2 2 49 51,
  r0 13 3 1 47 49,
  r0 14 2 1 50 55]
theorem h17_1 : ScanLayer t3 sufficient3 l17_1 :=
  ScanLayer.of_check h18 h19 (by decide +kernel)

def l17_2 : List ScanRow := [
  r0 15 1 1 51 54,
  r0 16 0 1 52 57,
  r0 17 0 0 54 58]
theorem h17_2 : ScanLayer t3 sufficient3 l17_2 :=
  ScanLayer.of_check h18 h19 (by decide +kernel)

def l17 := l17_0 ++ l17_1 ++ l17_2
theorem h17 : ScanLayer t3 sufficient3 l17 := (ScanLayer.append (ScanLayer.append h17_0 h17_1) h17_2)

def l16_0 : List ScanRow := [
  r0 1 1 14 1 2,
  r0 2 1 13 3 3,
  r0 2 2 12 6 8,
  r0 2 3 11 4 5,
  r0 2 4 10 8 9,
  r0 2 5 9 5 7,
  r1 2 6 8 10 0,
  r0 3 3 10 7 11,
  r0 3 5 8 9 13,
  r0 4 2 10 14 15,
  r0 4 3 9 12 12,
  r0 4 4 8 16 16,
  r0 4 5 7 13 14,
  r4 4 6 6 18 0,
  r3 5 3 8 15 0,
  r2 5 5 6 0 0,
  r5 6 3 7 19 0,
  r3 6 4 6 0 0,
  r0 6 5 5 20 19,
  r0 6 8 2 25 25,
  r0 6 9 1 21 21,
  r0 7 5 4 22 27,
  r3 7 7 2 24 0,
  r2 8 2 6 28 28]
theorem h16_0 : ScanLayer t3 sufficient3 l16_0 :=
  ScanLayer.of_check h17 h18 (by decide +kernel)

def l16_1 : List ScanRow := [
  r0 8 3 5 27 26,
  r0 8 4 4 30 29,
  r1 8 5 3 0 0,
  r1 8 6 2 33 0,
  r2 9 1 6 0 0,
  r0 9 3 4 29 31,
  r1 9 5 2 31 34,
  r3 9 5 2 32 0,
  r3 10 1 5 35 30,
  r0 10 2 4 39 38,
  r0 10 3 3 36 33,
  r0 10 4 2 41 39,
  r0 10 5 1 37 35,
  r0 11 1 4 38 41,
  r0 11 3 2 40 43,
  r0 12 1 3 43 42,
  r0 12 2 2 46 47,
  r0 12 3 1 44 44,
  r0 13 1 2 45 48,
  r0 14 1 1 48 49,
  r0 15 1 0 49 52,
  r0 16 0 0 51 53]
theorem h16_1 : ScanLayer t3 sufficient3 l16_1 :=
  ScanLayer.of_check h17 h18 (by decide +kernel)

def l16 := l16_0 ++ l16_1
theorem h16 : ScanLayer t3 sufficient3 l16 := (ScanLayer.append h16_0 h16_1)

def l15_0 : List ScanRow := [
  r0 1 1 13 1 2,
  r0 1 2 12 3 3,
  r0 2 2 11 4 7,
  r0 2 4 9 6 9,
  r1 2 6 7 0 0,
  r0 3 2 10 10 11,
  r0 3 3 9 8 8,
  r0 3 4 8 12 12,
  r0 3 5 7 9 10,
  r4 3 6 6 14 0,
  r0 4 2 9 11 15,
  r0 4 4 7 13 17,
  r1 4 6 5 0 0,
  r3 5 2 8 0 0,
  r2 5 3 7 0 0,
  r0 5 4 6 18 19,
  r0 5 5 5 16 18,
  r3 5 6 4 0 0,
  r5 6 2 7 17 0,
  r0 6 4 5 19 22,
  r0 6 8 1 21 26,
  r2 7 2 6 24 0,
  r2 7 3 5 0 0,
  r0 7 4 4 26 27]
theorem h15_0 : ScanLayer t3 sufficient3 l15_0 :=
  ScanLayer.of_check h16 h17 (by decide +kernel)

def l15_1 : List ScanRow := [
  r1 7 5 3 22 0,
  r3 7 5 3 22 23,
  r3 7 6 2 0 0,
  r3 7 7 1 23 25,
  r0 8 2 5 25 29,
  r0 8 4 3 27 31,
  r1 8 6 1 0 0,
  r0 9 1 5 29 28,
  r0 9 2 4 34 34,
  r0 9 3 3 30 30,
  r0 9 4 2 36 36,
  r3 9 5 1 32 33,
  r0 10 2 3 35 40,
  r0 10 4 1 37 42,
  r0 11 1 3 38 39,
  r0 11 2 2 41 43,
  r0 11 3 1 39 41,
  r0 12 2 1 42 47,
  r0 13 1 1 43 46,
  r0 14 0 1 44 49,
  r0 15 0 0 46 50]
theorem h15_1 : ScanLayer t3 sufficient3 l15_1 :=
  ScanLayer.of_check h16 h17 (by decide +kernel)

def l15 := l15_0 ++ l15_1
theorem h15 : ScanLayer t3 sufficient3 l15 := (ScanLayer.append h15_0 h15_1)

def l14_0 : List ScanRow := [
  r0 1 1 12 1 2,
  r0 2 1 11 3 3,
  r0 2 2 10 6 8,
  r0 2 3 9 4 5,
  r0 2 4 8 8 9,
  r0 2 5 7 5 7,
  r4 2 6 6 10 0,
  r0 3 3 8 7 11,
  r0 3 5 6 9 13,
  r0 4 2 8 14 15,
  r0 4 3 7 12 12,
  r2 4 4 6 16 16,
  r0 4 5 5 13 14,
  r1 4 6 4 18 0,
  r0 5 3 6 15 17,
  r0 5 5 4 17 19,
  r3 6 2 6 0 0,
  r2 6 3 5 20 0,
  r3 6 3 5 20 18,
  r0 6 4 4 24 22,
  r1 6 5 3 0 0,
  r0 6 6 2 27 23,
  r0 6 7 1 21 20,
  r2 7 1 6 0 0]
theorem h14_0 : ScanLayer t3 sufficient3 l14_0 :=
  ScanLayer.of_check h15 h16 (by decide +kernel)

def l14_1 : List ScanRow := [
  r0 7 3 4 23 25,
  r1 7 5 2 25 27,
  r3 7 5 2 26 0,
  r0 8 1 5 29 24,
  r0 8 2 4 33 30,
  r0 8 3 3 30 26,
  r0 8 4 2 35 31,
  r0 8 5 1 31 28,
  r0 9 1 4 32 33,
  r0 9 3 2 34 35,
  r0 10 1 3 37 34,
  r0 10 2 2 40 39,
  r0 10 3 1 38 36,
  r0 11 1 2 39 40,
  r0 12 1 1 42 41,
  r0 13 1 0 43 44,
  r0 14 0 0 45 45]
theorem h14_1 : ScanLayer t3 sufficient3 l14_1 :=
  ScanLayer.of_check h15 h16 (by decide +kernel)

def l14 := l14_0 ++ l14_1
theorem h14 : ScanLayer t3 sufficient3 l14 := (ScanLayer.append h14_0 h14_1)

def l13_0 : List ScanRow := [
  r0 1 1 11 1 2,
  r0 1 2 10 3 3,
  r0 2 2 9 4 7,
  r0 2 4 7 6 9,
  r1 2 6 5 0 0,
  r0 3 2 8 10 11,
  r0 3 3 7 8 8,
  r2 3 4 6 12 0,
  r0 3 5 5 9 10,
  r1 3 6 4 14 13,
  r2 4 2 7 11 15,
  r0 4 4 5 13 17,
  r1 4 6 3 0 0,
  r0 5 2 6 17 19,
  r0 5 3 5 15 16,
  r0 5 4 4 20 20,
  r1 5 5 3 16 0,
  r3 5 5 3 16 18,
  r3 5 6 2 0 0,
  r2 6 2 5 18 23,
  r3 6 2 5 19 0,
  r0 6 4 3 21 25,
  r0 6 6 1 23 28,
  r0 7 1 5 24 22]
theorem h13_0 : ScanLayer t3 sufficient3 l13_0 :=
  ScanLayer.of_check h14 h15 (by decide +kernel)

def l13_1 : List ScanRow := [
  r0 7 2 4 29 29,
  r0 7 3 3 25 24,
  r0 7 4 2 31 30,
  r3 7 5 1 27 27,
  r0 8 2 3 30 34,
  r0 8 4 1 32 36,
  r0 9 1 3 33 33,
  r0 9 2 2 36 37,
  r0 9 3 1 34 35,
  r0 10 2 1 37 41,
  r0 11 1 1 38 40,
  r0 12 0 1 39 43,
  r0 13 0 0 41 44]
theorem h13_1 : ScanLayer t3 sufficient3 l13_1 :=
  ScanLayer.of_check h14 h15 (by decide +kernel)

def l13 := l13_0 ++ l13_1
theorem h13 : ScanLayer t3 sufficient3 l13 := (ScanLayer.append h13_0 h13_1)

def l12_0 : List ScanRow := [
  r0 1 1 10 1 2,
  r0 2 1 9 3 3,
  r0 2 2 8 6 8,
  r0 2 3 7 4 5,
  r2 2 4 6 8 9,
  r0 2 5 5 5 7,
  r0 3 3 6 7 11,
  r0 3 5 4 9 13,
  r0 4 2 6 14 15,
  r0 4 3 5 12 12,
  r0 4 4 4 16 16,
  r0 4 5 3 13 14,
  r1 4 6 2 19 0,
  r2 5 1 6 0 0,
  r0 5 3 4 15 18,
  r1 5 5 2 17 21,
  r3 5 5 2 18 0,
  r3 6 1 5 21 17,
  r0 6 2 4 25 25,
  r0 6 3 3 22 20,
  r0 6 4 2 27 26,
  r0 6 5 1 23 22,
  r0 7 1 4 24 28,
  r0 7 3 2 26 30]
theorem h12_0 : ScanLayer t3 sufficient3 l12_0 :=
  ScanLayer.of_check h13 h14 (by decide +kernel)

def l12_1 : List ScanRow := [
  r0 8 1 3 29 29,
  r0 8 2 2 32 34,
  r0 8 3 1 30 31,
  r0 9 1 2 31 35,
  r0 10 1 1 34 36,
  r0 11 1 0 35 39,
  r0 12 0 0 37 40]
theorem h12_1 : ScanLayer t3 sufficient3 l12_1 :=
  ScanLayer.of_check h13 h14 (by decide +kernel)

def l12 := l12_0 ++ l12_1
theorem h12 : ScanLayer t3 sufficient3 l12 := (ScanLayer.append h12_0 h12_1)

def l11_0 : List ScanRow := [
  r0 1 1 9 1 2,
  r0 1 2 8 3 3,
  r0 2 2 7 4 7,
  r0 2 4 5 6 9,
  r0 3 2 6 9 11,
  r0 3 3 5 7 8,
  r0 3 4 4 11 12,
  r0 3 5 3 8 10,
  r1 3 6 2 13 13,
  r0 4 2 5 10 15,
  r0 4 4 3 12 17,
  r1 4 6 1 0 0,
  r0 5 1 5 14 14,
  r0 5 2 4 19 20,
  r0 5 3 3 15 16,
  r0 5 4 2 21 22,
  r3 5 5 1 17 19,
  r0 6 2 3 20 26,
  r0 6 4 1 22 28,
  r0 7 1 3 23 25,
  r0 7 2 2 26 29,
  r0 7 3 1 24 27,
  r0 8 2 1 27 33,
  r0 9 1 1 28 32]
theorem h11_0 : ScanLayer t3 sufficient3 l11_0 :=
  ScanLayer.of_check h12 h13 (by decide +kernel)

def l11_1 : List ScanRow := [
  r0 10 0 1 29 35,
  r0 11 0 0 31 36]
theorem h11_1 : ScanLayer t3 sufficient3 l11_1 :=
  ScanLayer.of_check h12 h13 (by decide +kernel)

def l11 := l11_0 ++ l11_1
theorem h11 : ScanLayer t3 sufficient3 l11 := (ScanLayer.append h11_0 h11_1)

def l10 : List ScanRow := [
  r0 1 1 8 1 2,
  r0 2 1 7 3 3,
  r0 2 2 6 5 7,
  r0 2 3 5 4 5,
  r0 2 4 4 7 8,
  r1 2 5 3 0 0,
  r1 2 6 2 9 0,
  r2 3 1 6 0 0,
  r0 3 3 4 6 10,
  r0 3 5 2 8 12,
  r0 4 1 5 10 9,
  r0 4 2 4 14 15,
  r0 4 3 3 11 11,
  r0 4 4 2 16 16,
  r0 4 5 1 12 13,
  r0 5 1 4 13 18,
  r0 5 3 2 15 20,
  r0 6 1 3 18 19,
  r0 6 2 2 21 24,
  r0 6 3 1 19 21,
  r0 7 1 2 20 25,
  r0 8 1 1 23 26,
  r0 9 1 0 24 29,
  r0 10 0 0 26 30]
theorem h10 : ScanLayer t3 sufficient3 l10 :=
  ScanLayer.of_check h11 h12 (by decide +kernel)

def l9 : List ScanRow := [
  r0 1 1 7 1 2,
  r0 1 2 6 3 3,
  r0 2 2 5 4 6,
  r0 2 4 3 6 8,
  r1 2 6 1 0 0,
  r0 3 1 5 8 5,
  r0 3 2 4 12 10,
  r0 3 3 3 9 7,
  r0 3 4 2 14 11,
  r0 3 5 1 10 9,
  r0 4 2 3 13 15,
  r0 4 4 1 15 17,
  r0 5 1 3 16 14,
  r0 5 2 2 19 18,
  r0 5 3 1 17 16,
  r0 6 2 1 20 22,
  r0 7 1 1 21 21,
  r0 8 0 1 22 24,
  r0 9 0 0 24 25]
theorem h9 : ScanLayer t3 sufficient3 l9 :=
  ScanLayer.of_check h10 h11 (by decide +kernel)

def l8 : List ScanRow := [
  r0 1 1 6 1 2,
  r0 2 1 5 3 3,
  r0 2 2 4 7 9,
  r0 2 3 3 4 5,
  r0 2 4 2 9 10,
  r0 2 5 1 5 7,
  r0 3 1 4 6 11,
  r0 3 3 2 8 13,
  r0 4 1 3 11 12,
  r0 4 2 2 14 17,
  r0 4 3 1 12 14,
  r0 5 1 2 13 18,
  r0 6 1 1 16 19,
  r0 7 1 0 17 22,
  r0 8 0 0 19 23]
theorem h8 : ScanLayer t3 sufficient3 l8 :=
  ScanLayer.of_check h9 h10 (by decide +kernel)

def l7 : List ScanRow := [
  r0 1 1 5 1 2,
  r0 1 2 4 3 3,
  r0 2 2 3 4 8,
  r0 2 4 1 6 10,
  r0 3 1 3 7 7,
  r0 3 2 2 10 11,
  r0 3 3 1 8 9,
  r0 4 2 1 11 15,
  r0 5 1 1 12 14,
  r0 6 0 1 13 17,
  r0 7 0 0 15 18]
theorem h7 : ScanLayer t3 sufficient3 l7 :=
  ScanLayer.of_check h8 h9 (by decide +kernel)

def l6 : List ScanRow := [
  r0 1 1 4 1 2,
  r0 2 1 3 3 3,
  r0 2 2 2 6 8,
  r0 2 3 1 4 5,
  r0 3 1 2 5 9,
  r0 4 1 1 8 10,
  r0 5 1 0 9 13,
  r0 6 0 0 11 14]
theorem h6 : ScanLayer t3 sufficient3 l6 :=
  ScanLayer.of_check h7 h8 (by decide +kernel)

def l5 : List ScanRow := [
  r0 1 1 3 1 2,
  r0 1 2 2 3 3,
  r0 2 2 1 4 7,
  r0 3 1 1 5 6,
  r0 4 0 1 6 9,
  r0 5 0 0 8 10]
theorem h5 : ScanLayer t3 sufficient3 l5 :=
  ScanLayer.of_check h6 h7 (by decide +kernel)

def l4 : List ScanRow := [
  r0 1 1 2 1 2,
  r0 2 1 1 3 3,
  r0 3 1 0 4 6,
  r0 4 0 0 6 7]
theorem h4 : ScanLayer t3 sufficient3 l4 :=
  ScanLayer.of_check h5 h6 (by decide +kernel)

def l3 : List ScanRow := [
  r0 1 1 1 1 2,
  r0 2 0 1 2 4,
  r0 3 0 0 4 5]
theorem h3 : ScanLayer t3 sufficient3 l3 :=
  ScanLayer.of_check h4 h5 (by decide +kernel)

def l2 : List ScanRow := [
  r0 1 1 0 1 2,
  r0 2 0 0 3 3]
theorem h2 : ScanLayer t3 sufficient3 l2 :=
  ScanLayer.of_check h3 h4 (by decide +kernel)

def l1 : List ScanRow := [
  r0 1 0 0 2 2]
theorem h1 : ScanLayer t3 sufficient3 l1 :=
  ScanLayer.of_check h2 h3 (by decide +kernel)

def l0 : List ScanRow := [
  r0 0 0 0 1 1]
theorem h0 : ScanLayer t3 sufficient3 l0 :=
  ScanLayer.of_check h1 h2 (by decide +kernel)

end Cert3

theorem dead3 : Dead t3 sufficient3 State.start :=
  (Cert3.h0.target (k := 1) (s := (Cert3.r0 0 0 0 1 1).state) rfl).weaken (by decide +kernel)

end Audit592.Codes.Binary
#print axioms Audit592.Codes.Binary.dead3
