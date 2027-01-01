import CodeCertificate
import BinaryForcing

/-! scripts/emit_scan.py 由同编号的 JSON 生成。每个分块交给内核独立归约。 -/
namespace Audit592.Codes.Binary
namespace Cert4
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
  ⟨⟨⟨x,y,z⟩,⟨none,none,some []⟩,[]⟩,a,b⟩

def l31 : List ScanRow := [
  r0 11 9 11 0 0,
  r0 11 10 10 0 0]
theorem h31 : ScanLayer t4 [] l31 :=
  ScanLayer.of_check ScanLayer.nil ScanLayer.nil (by decide +kernel)

def l30 : List ScanRow := [
  r0 11 9 10 1 0]
theorem h30 : ScanLayer t4 [] l30 :=
  ScanLayer.of_check h31 ScanLayer.nil (by decide +kernel)

def l29 : List ScanRow := [
  r0 11 9 9 1 2]
theorem h29 : ScanLayer t4 [] l29 :=
  ScanLayer.of_check h30 h31 (by decide +kernel)

def l28 : List ScanRow := [
  r0 11 9 8 1 0]
theorem h28 : ScanLayer t4 [] l28 :=
  ScanLayer.of_check h29 h30 (by decide +kernel)

def l27 : List ScanRow := [
  r0 11 5 11 0 0,
  r0 11 6 10 0 0,
  r2 11 7 9 0 0,
  r0 11 8 8 0 0,
  r1 11 9 7 1 0]
theorem h27 : ScanLayer t4 [] l27 :=
  ScanLayer.of_check h28 h29 (by decide +kernel)

def l26 : List ScanRow := [
  r0 11 5 10 1 0,
  r0 11 7 8 3 0,
  r1 11 9 6 5 0]
theorem h26 : ScanLayer t4 [] l26 :=
  ScanLayer.of_check h27 h28 (by decide +kernel)

def l25 : List ScanRow := [
  r0 11 5 9 1 2,
  r0 11 6 8 0 0,
  r0 11 7 7 2 4,
  r0 11 8 6 0 0]
theorem h25 : ScanLayer t4 [] l25 :=
  ScanLayer.of_check h26 h27 (by decide +kernel)

def l24 : List ScanRow := [
  r2 7 11 6 0 0,
  r3 8 10 6 0 0,
  r2 9 9 6 0 0,
  r0 10 8 6 4 3,
  r0 11 5 8 1 0,
  r0 11 7 6 3 0]
theorem h24 : ScanLayer t4 [] l24 :=
  ScanLayer.of_check h25 h26 (by decide +kernel)

def l23 : List ScanRow := [
  r2 7 10 6 2 0,
  r0 7 11 5 1 0,
  r2 9 8 6 4 0,
  r0 11 1 11 0 0,
  r0 11 2 10 0 0,
  r0 11 5 7 5 2,
  r0 11 6 6 0 0]
theorem h23 : ScanLayer t4 [] l23 :=
  ScanLayer.of_check h24 h25 (by decide +kernel)

def l22 : List ScanRow := [
  r2 6 10 6 1 1,
  r0 6 11 5 0 0,
  r2 7 9 6 0 0,
  r3 7 11 4 2 0,
  r2 8 8 6 3 3,
  r2 9 7 6 0 0,
  r0 10 6 6 7 6,
  r0 11 1 10 4 0,
  r0 11 5 6 6 0]
theorem h22 : ScanLayer t4 [] l22 :=
  ScanLayer.of_check h23 h24 (by decide +kernel)

def l21 : List ScanRow := [
  r1 4 6 11 0 0,
  r0 5 5 11 0 0,
  r3 5 6 10 0 0,
  r0 6 10 5 2 2,
  r2 7 8 6 5 0,
  r0 7 9 5 3 1,
  r3 7 10 4 0 0,
  r3 7 11 3 4 0,
  r2 9 6 6 7 0,
  r1 10 6 5 0 0,
  r0 11 1 9 8 5,
  r0 11 2 8 0 0,
  r2 11 3 7 0 0,
  r0 11 4 6 0 0,
  r0 11 5 5 9 7,
  r0 11 6 4 0 0]
theorem h21 : ScanLayer t4 [] l21 :=
  ScanLayer.of_check h22 h23 (by decide +kernel)

def l20 : List ScanRow := [
  r0 4 5 11 1 0,
  r1 4 6 10 3 0,
  r3 5 5 10 2 0,
  r2 6 8 6 5 3,
  r0 6 9 5 4 1,
  r2 7 7 6 0 0,
  r3 7 9 4 6 0,
  r3 7 11 2 8 0,
  r2 8 6 6 9 6,
  r2 9 5 6 0 0,
  r0 10 4 6 14 9,
  r0 10 5 5 10 7,
  r0 11 1 8 11 0,
  r0 11 3 6 13 0,
  r0 11 5 4 15 0]
theorem h20 : ScanLayer t4 [] l20 :=
  ScanLayer.of_check h21 h22 (by decide +kernel)

def l19_0 : List ScanRow := [
  r1 2 6 11 0 0,
  r0 3 5 11 0 0,
  r1 3 6 10 2 1,
  r0 4 4 11 1 2,
  r1 4 6 9 0 0,
  r0 5 3 11 0 0,
  r3 5 4 10 0 0,
  r3 5 5 9 3 3,
  r0 6 8 5 5 6,
  r2 7 6 6 9 0,
  r0 7 7 5 6 5,
  r3 7 8 4 0 0,
  r3 7 9 3 7 7,
  r3 7 10 2 0 0,
  r3 7 11 1 8 0,
  r1 8 6 5 0 0,
  r0 9 5 5 10 9,
  r3 9 6 4 0 0,
  r0 10 4 5 12 15,
  r0 11 1 7 13 12,
  r0 11 2 6 0 0,
  r0 11 3 5 14 14,
  r0 11 4 4 0 0,
  r0 11 5 3 15 16]
theorem h19_0 : ScanLayer t4 [] l19_0 :=
  ScanLayer.of_check h20 h21 (by decide +kernel)

def l19_1 : List ScanRow := [
  r0 11 6 2 0 0]
theorem h19_1 : ScanLayer t4 [] l19_1 :=
  ScanLayer.of_check h20 h21 (by decide +kernel)

def l19 := l19_0 ++ l19_1
theorem h19 : ScanLayer t4 [] l19 := (ScanLayer.append h19_0 h19_1)

def l18_0 : List ScanRow := [
  r0 2 5 11 1 0,
  r1 2 6 10 3 0,
  r0 3 5 10 2 1,
  r0 4 3 11 4 0,
  r0 4 4 10 7 3,
  r0 4 5 9 5 2,
  r3 5 3 10 6 0,
  r3 5 5 8 8 0,
  r1 6 5 7 0 0,
  r2 6 6 6 10 6,
  r0 6 7 5 9 4,
  r0 6 10 2 14 8,
  r0 6 11 1 0 0,
  r2 7 5 6 0 0,
  r3 7 7 4 11 0,
  r3 7 9 2 13 0,
  r3 8 4 6 0 0,
  r0 8 5 5 16 9,
  r0 9 5 4 17 12,
  r0 10 2 6 21 14,
  r0 10 3 5 19 11,
  r0 10 4 4 23 15,
  r1 10 5 3 0 0,
  r1 10 6 2 25 0]
theorem h18_0 : ScanLayer t4 [] l18_0 :=
  ScanLayer.of_check h19 h20 (by decide +kernel)

def l18_1 : List ScanRow := [
  r0 11 1 6 20 0,
  r0 11 3 4 22 0,
  r0 11 5 2 24 0]
theorem h18_1 : ScanLayer t4 [] l18_1 :=
  ScanLayer.of_check h19 h20 (by decide +kernel)

def l18 := l18_0 ++ l18_1
theorem h18 : ScanLayer t4 [] l18 := (ScanLayer.append h18_0 h18_1)

def l17_0 : List ScanRow := [
  r0 2 4 11 1 2,
  r1 2 6 9 0 0,
  r0 3 3 11 0 0,
  r0 3 4 10 5 4,
  r0 3 5 9 3 3,
  r0 4 2 11 4 6,
  r0 4 4 9 6 8,
  r3 5 2 10 0 0,
  r2 5 3 9 0 0,
  r3 5 4 8 0 0,
  r6 5 5 7 8 0,
  r2 5 6 6 10 0,
  r3 6 4 7 9 0,
  r0 6 6 5 11 11,
  r0 6 10 1 13 15,
  r0 7 5 5 14 10,
  r3 7 6 4 0 0,
  r3 7 7 3 15 12,
  r3 7 8 2 0 0,
  r3 7 9 1 16 14,
  r0 8 4 5 18 17,
  r2 9 2 6 20 0,
  r2 9 3 5 0 0,
  r0 9 4 4 22 19]
theorem h17_0 : ScanLayer t4 [] l17_0 :=
  ScanLayer.of_check h18 h19 (by decide +kernel)

def l17_1 : List ScanRow := [
  r1 9 5 3 19 0,
  r3 9 5 3 19 18,
  r3 9 6 2 0 0,
  r0 10 2 5 21 22,
  r0 10 4 3 23 24,
  r1 10 6 1 0 0,
  r0 11 1 5 25 21,
  r0 11 2 4 0 0,
  r0 11 3 3 26 23,
  r0 11 4 2 0 0,
  r0 11 5 1 27 25]
theorem h17_1 : ScanLayer t4 [] l17_1 :=
  ScanLayer.of_check h18 h19 (by decide +kernel)

def l17 := l17_0 ++ l17_1
theorem h17 : ScanLayer t4 [] l17 := (ScanLayer.append h17_0 h17_1)

def l16_0 : List ScanRow := [
  r0 2 3 11 1 0,
  r0 2 4 10 4 3,
  r0 2 5 9 2 2,
  r0 3 3 10 3 4,
  r0 3 5 8 5 6,
  r0 4 2 10 8 7,
  r0 4 3 9 7 5,
  r0 4 4 8 10 8,
  r1 4 5 7 0 0,
  r4 4 6 6 12 0,
  r3 5 3 8 9 0,
  r2 5 5 6 0 0,
  r5 6 3 7 13 0,
  r3 6 4 6 0 0,
  r0 6 5 5 14 10,
  r0 6 8 2 19 16,
  r0 6 9 1 15 12,
  r0 7 5 4 16 18,
  r3 7 7 2 18 0,
  r3 8 2 6 0 0,
  r2 8 3 5 21 0,
  r3 8 3 5 21 17,
  r0 8 4 4 24 19,
  r1 8 5 3 0 0]
theorem h16_0 : ScanLayer t4 [] l16_0 :=
  ScanLayer.of_check h17 h18 (by decide +kernel)

def l16_1 : List ScanRow := [
  r1 8 6 2 27 0,
  r2 9 1 6 0 0,
  r0 9 3 4 23 21,
  r1 9 5 2 25 23,
  r3 9 5 2 26 0,
  r0 10 1 5 28 20,
  r0 10 2 4 32 26,
  r0 10 3 3 29 22,
  r0 10 4 2 34 27,
  r0 10 5 1 30 24,
  r0 11 1 4 31 0,
  r0 11 3 2 33 0]
theorem h16_1 : ScanLayer t4 [] l16_1 :=
  ScanLayer.of_check h17 h18 (by decide +kernel)

def l16 := l16_0 ++ l16_1
theorem h16 : ScanLayer t4 [] l16 := (ScanLayer.append h16_0 h16_1)

def l15_0 : List ScanRow := [
  r0 2 2 11 1 3,
  r0 2 4 9 3 5,
  r0 3 2 10 6 6,
  r0 3 3 9 4 4,
  r0 3 4 8 8 7,
  r1 3 5 7 5 0,
  r4 3 6 6 10 0,
  r2 4 2 9 7 9,
  r0 4 4 7 9 11,
  r1 4 6 5 0 0,
  r3 5 2 8 0 0,
  r2 5 3 7 0 0,
  r0 5 4 6 14 13,
  r0 5 5 5 12 12,
  r3 5 6 4 0 0,
  r5 6 2 7 13 0,
  r0 6 4 5 15 16,
  r0 6 8 1 17 20,
  r2 7 2 6 20 0,
  r2 7 3 5 0 0,
  r0 7 4 4 23 21,
  r1 7 5 3 18 0,
  r3 7 5 3 18 17,
  r3 7 6 2 0 0]
theorem h15_0 : ScanLayer t4 [] l15_0 :=
  ScanLayer.of_check h16 h17 (by decide +kernel)

def l15_1 : List ScanRow := [
  r3 7 7 1 19 19,
  r2 8 2 5 21 23,
  r3 8 2 5 22 0,
  r0 8 4 3 24 25,
  r1 8 6 1 0 0,
  r0 9 1 5 26 22,
  r0 9 2 4 31 28,
  r0 9 3 3 27 24,
  r0 9 4 2 33 29,
  r3 9 5 1 29 27,
  r0 10 2 3 32 33,
  r0 10 4 1 34 35,
  r0 11 1 3 35 32,
  r0 11 2 2 0 0,
  r0 11 3 1 36 34]
theorem h15_1 : ScanLayer t4 [] l15_1 :=
  ScanLayer.of_check h16 h17 (by decide +kernel)

def l15 := l15_0 ++ l15_1
theorem h15 : ScanLayer t4 [] l15 := (ScanLayer.append h15_0 h15_1)

def l14_0 : List ScanRow := [
  r0 2 1 11 1 0,
  r0 2 2 10 3 4,
  r0 2 3 9 2 2,
  r0 2 4 8 5 5,
  r1 2 5 7 0 0,
  r4 2 6 6 7 0,
  r0 3 3 8 4 7,
  r2 3 5 6 0 0,
  r0 4 2 8 11 11,
  r0 4 3 7 9 8,
  r2 4 4 6 13 12,
  r0 4 5 5 10 10,
  r1 4 6 4 15 0,
  r0 5 3 6 12 13,
  r0 5 5 4 14 15,
  r3 6 2 6 0 0,
  r2 6 3 5 17 0,
  r3 6 3 5 17 14,
  r0 6 4 4 21 18,
  r1 6 5 3 0 0,
  r0 6 6 2 24 19,
  r0 6 7 1 18 16,
  r2 7 1 6 0 0,
  r0 7 3 4 20 21]
theorem h14_0 : ScanLayer t4 [] l14_0 :=
  ScanLayer.of_check h15 h16 (by decide +kernel)

def l14_1 : List ScanRow := [
  r1 7 5 2 22 24,
  r3 7 5 2 23 0,
  r3 8 1 5 27 20,
  r0 8 2 4 31 27,
  r0 8 3 3 28 23,
  r0 8 4 2 33 28,
  r0 8 5 1 29 25,
  r0 9 1 4 30 30,
  r0 9 3 2 32 32,
  r0 10 1 3 35 31,
  r0 10 2 2 38 36,
  r0 10 3 1 36 33,
  r0 11 1 2 37 0]
theorem h14_1 : ScanLayer t4 [] l14_1 :=
  ScanLayer.of_check h15 h16 (by decide +kernel)

def l14 := l14_0 ++ l14_1
theorem h14 : ScanLayer t4 [] l14 := (ScanLayer.append h14_0 h14_1)

def l13_0 : List ScanRow := [
  r0 1 1 11 0 0,
  r0 1 2 10 2 1,
  r0 2 2 9 3 4,
  r0 2 4 7 5 6,
  r1 2 6 5 0 0,
  r0 3 2 8 9 8,
  r0 3 3 7 7 5,
  r2 3 4 6 11 0,
  r0 3 5 5 8 7,
  r1 3 6 4 13 10,
  r2 4 2 7 10 12,
  r0 4 4 5 12 14,
  r1 4 6 3 0 0,
  r0 5 2 6 16 16,
  r0 5 3 5 14 13,
  r0 5 4 4 19 17,
  r1 5 5 3 15 0,
  r3 5 5 3 15 15,
  r3 5 6 2 0 0,
  r2 6 2 5 17 20,
  r3 6 2 5 18 0,
  r0 6 4 3 20 22,
  r0 6 6 1 22 25,
  r0 7 1 5 23 19]
theorem h13_0 : ScanLayer t4 [] l13_0 :=
  ScanLayer.of_check h14 h15 (by decide +kernel)

def l13_1 : List ScanRow := [
  r0 7 2 4 28 26,
  r0 7 3 3 24 21,
  r0 7 4 2 30 28,
  r3 7 5 1 26 24,
  r0 8 2 3 29 32,
  r0 8 4 1 31 34,
  r0 9 1 3 32 31,
  r0 9 2 2 35 35,
  r0 9 3 1 33 33,
  r0 10 2 1 36 39,
  r0 11 1 1 37 38]
theorem h13_1 : ScanLayer t4 [] l13_1 :=
  ScanLayer.of_check h14 h15 (by decide +kernel)

def l13 := l13_0 ++ l13_1
theorem h13 : ScanLayer t4 [] l13 := (ScanLayer.append h13_0 h13_1)

def l12_0 : List ScanRow := [
  r0 1 1 10 1 1,
  r0 2 1 9 3 2,
  r0 2 2 8 6 7,
  r0 2 3 7 4 4,
  r2 2 4 6 8 8,
  r0 2 5 5 5 6,
  r0 3 3 6 7 10,
  r0 3 5 4 9 12,
  r0 4 2 6 14 14,
  r0 4 3 5 12 11,
  r0 4 4 4 16 15,
  r0 4 5 3 13 13,
  r1 4 6 2 19 0,
  r2 5 1 6 0 0,
  r0 5 3 4 15 17,
  r1 5 5 2 17 20,
  r3 5 5 2 18 0,
  r3 6 1 5 21 16,
  r0 6 2 4 25 24,
  r0 6 3 3 22 19,
  r0 6 4 2 27 25,
  r0 6 5 1 23 21,
  r0 7 1 4 24 27,
  r0 7 3 2 26 29]
theorem h12_0 : ScanLayer t4 [] l12_0 :=
  ScanLayer.of_check h13 h14 (by decide +kernel)

def l12_1 : List ScanRow := [
  r0 8 1 3 29 28,
  r0 8 2 2 32 33,
  r0 8 3 1 30 30,
  r0 9 1 2 31 34,
  r0 10 1 1 34 35,
  r0 11 1 0 35 0]
theorem h12_1 : ScanLayer t4 [] l12_1 :=
  ScanLayer.of_check h13 h14 (by decide +kernel)

def l12 := l12_0 ++ l12_1
theorem h12 : ScanLayer t4 [] l12 := (ScanLayer.append h12_0 h12_1)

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
theorem h11_0 : ScanLayer t4 [] l11_0 :=
  ScanLayer.of_check h12 h13 (by decide +kernel)

def l11_1 : List ScanRow := [
  r0 10 0 1 29 35,
  r0 11 0 0 0 0]
theorem h11_1 : ScanLayer t4 [] l11_1 :=
  ScanLayer.of_check h12 h13 (by decide +kernel)

def l11 := l11_0 ++ l11_1
theorem h11 : ScanLayer t4 [] l11 := (ScanLayer.append h11_0 h11_1)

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
theorem h10 : ScanLayer t4 [] l10 :=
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
theorem h9 : ScanLayer t4 [] l9 :=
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
theorem h8 : ScanLayer t4 [] l8 :=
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
theorem h7 : ScanLayer t4 [] l7 :=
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
theorem h6 : ScanLayer t4 [] l6 :=
  ScanLayer.of_check h7 h8 (by decide +kernel)

def l5 : List ScanRow := [
  r0 1 1 3 1 2,
  r0 1 2 2 3 3,
  r0 2 2 1 4 7,
  r0 3 1 1 5 6,
  r0 4 0 1 6 9,
  r0 5 0 0 8 10]
theorem h5 : ScanLayer t4 [] l5 :=
  ScanLayer.of_check h6 h7 (by decide +kernel)

def l4 : List ScanRow := [
  r0 1 1 2 1 2,
  r0 2 1 1 3 3,
  r0 3 1 0 4 6,
  r0 4 0 0 6 7]
theorem h4 : ScanLayer t4 [] l4 :=
  ScanLayer.of_check h5 h6 (by decide +kernel)

def l3 : List ScanRow := [
  r0 1 1 1 1 2,
  r0 2 0 1 2 4,
  r0 3 0 0 4 5]
theorem h3 : ScanLayer t4 [] l3 :=
  ScanLayer.of_check h4 h5 (by decide +kernel)

def l2 : List ScanRow := [
  r0 1 1 0 1 2,
  r0 2 0 0 3 3]
theorem h2 : ScanLayer t4 [] l2 :=
  ScanLayer.of_check h3 h4 (by decide +kernel)

def l1 : List ScanRow := [
  r0 1 0 0 2 2]
theorem h1 : ScanLayer t4 [] l1 :=
  ScanLayer.of_check h2 h3 (by decide +kernel)

def l0 : List ScanRow := [
  r0 0 0 0 1 1]
theorem h0 : ScanLayer t4 [] l0 :=
  ScanLayer.of_check h1 h2 (by decide +kernel)

end Cert4

theorem dead4 : Dead t4 [] State.start :=
  (Cert4.h0.target (k := 1) (s := (Cert4.r0 0 0 0 1 1).state) rfl).weaken (by decide +kernel)

end Audit592.Codes.Binary
#print axioms Audit592.Codes.Binary.dead4
