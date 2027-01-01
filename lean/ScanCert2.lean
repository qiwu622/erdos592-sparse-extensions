import CodeCertificate
import BinaryForcing

/-! scripts/emit_scan.py 由同编号的 JSON 生成。每个分块交给内核独立归约。 -/
namespace Audit592.Codes.Binary
namespace Cert2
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
  ⟨⟨⟨x,y,z⟩,⟨some [],some [],some []⟩,[⟨.BC,13,[5,9]⟩]⟩,a,b⟩
def r6 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨none,some [],none⟩,[]⟩,a,b⟩
def r7 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨none,some [],some [9]⟩,[]⟩,a,b⟩
def r8 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],some [],some []⟩,[⟨.AC,9,[5,9]⟩]⟩,a,b⟩
def r9 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],none,some []⟩,[⟨.BC,13,[5,9]⟩]⟩,a,b⟩
def r10 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨none,some [],some []⟩,[⟨.BC,13,[5,9]⟩]⟩,a,b⟩
def r11 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],some [],some [9]⟩,[]⟩,a,b⟩
def r12 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],some [],some []⟩,[⟨.BC,13,[9]⟩]⟩,a,b⟩
def r13 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],some [],none⟩,[⟨.AC,9,[5,9]⟩]⟩,a,b⟩
def r14 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],none,some []⟩,[⟨.BC,13,[9]⟩]⟩,a,b⟩
def r15 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨none,none,some []⟩,[]⟩,a,b⟩
def r16 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨none,some [],none⟩,[⟨.BC,13,[9]⟩]⟩,a,b⟩
def r17 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],some [],some []⟩,[⟨.AC,13,[5,9]⟩]⟩,a,b⟩
def r18 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],some [],none⟩,[⟨.BC,13,[9]⟩]⟩,a,b⟩
def r19 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨none,some [9],some []⟩,[]⟩,a,b⟩
def r20 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],some [],some [9]⟩,[⟨.AC,9,[5,9]⟩]⟩,a,b⟩
def r21 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],some [9],some []⟩,[]⟩,a,b⟩
def r22 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨none,some [],some []⟩,[⟨.AC,13,[5,9]⟩]⟩,a,b⟩
def r23 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨none,none,some []⟩,[⟨.BC,13,[9]⟩]⟩,a,b⟩
def r24 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],some [],some []⟩,[⟨.AC,13,[9]⟩]⟩,a,b⟩
def r25 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],some [],none⟩,[⟨.AC,13,[5,9]⟩]⟩,a,b⟩
def r26 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],some [],none⟩,[⟨.AC,13,[9]⟩]⟩,a,b⟩
def r27 (x y z a b : Nat) : ScanRow :=
  ⟨⟨⟨x,y,z⟩,⟨some [],none,some []⟩,[⟨.AC,13,[9]⟩]⟩,a,b⟩

def l47 : List ScanRow := [
  r0 17 13 17 0 0,
  r0 17 14 16 0 0]
theorem h47 : ScanLayer t2 sufficient2 l47 :=
  ScanLayer.of_check ScanLayer.nil ScanLayer.nil (by decide +kernel)

def l46 : List ScanRow := [
  r0 17 13 16 1 0]
theorem h46 : ScanLayer t2 sufficient2 l46 :=
  ScanLayer.of_check h47 ScanLayer.nil (by decide +kernel)

def l45 : List ScanRow := [
  r0 17 13 15 1 2,
  r0 17 14 14 0 0]
theorem h45 : ScanLayer t2 sufficient2 l45 :=
  ScanLayer.of_check h46 h47 (by decide +kernel)

def l44 : List ScanRow := [
  r0 17 13 14 1 0]
theorem h44 : ScanLayer t2 sufficient2 l44 :=
  ScanLayer.of_check h45 h46 (by decide +kernel)

def l43 : List ScanRow := [
  r0 17 9 17 0 0,
  r0 17 10 16 0 0,
  r0 17 13 13 1 2,
  r0 17 14 12 0 0]
theorem h43 : ScanLayer t2 sufficient2 l43 :=
  ScanLayer.of_check h44 h45 (by decide +kernel)

def l42 : List ScanRow := [
  r0 17 9 16 1 0,
  r0 17 13 12 3 0]
theorem h42 : ScanLayer t2 sufficient2 l42 :=
  ScanLayer.of_check h43 h44 (by decide +kernel)

def l41 : List ScanRow := [
  r0 17 9 15 1 2,
  r0 17 10 14 0 0,
  r0 17 13 11 2 4,
  r0 17 14 10 0 0,
  r26 17 15 9 0 0]
theorem h41 : ScanLayer t2 sufficient2 l41 :=
  ScanLayer.of_check h42 h43 (by decide +kernel)

def l40 : List ScanRow := [
  r0 17 9 14 1 0,
  r0 17 13 10 3 0,
  r24 17 15 8 5 0]
theorem h40 : ScanLayer t2 sufficient2 l40 :=
  ScanLayer.of_check h41 h42 (by decide +kernel)

def l39 : List ScanRow := [
  r0 17 5 17 0 0,
  r0 17 6 16 0 0,
  r0 17 9 13 1 2,
  r0 17 10 12 0 0,
  r0 17 13 9 2 4,
  r0 17 14 8 0 0,
  r27 17 15 7 3 0]
theorem h39 : ScanLayer t2 sufficient2 l39 :=
  ScanLayer.of_check h40 h41 (by decide +kernel)

def l38 : List ScanRow := [
  r2 13 17 8 0 0,
  r0 14 17 7 0 0,
  r2 15 15 8 0 0,
  r24 16 14 8 6 3,
  r1 16 15 7 0 0,
  r0 17 5 16 1 0,
  r0 17 9 12 3 0,
  r0 17 13 8 5 0,
  r27 17 15 6 7 0]
theorem h38 : ScanLayer t2 sufficient2 l38 :=
  ScanLayer.of_check h39 h40 (by decide +kernel)

def l37 : List ScanRow := [
  r0 13 17 7 1 0,
  r26 15 14 8 4 0,
  r1 15 15 7 3 0,
  r24 16 14 7 5 7,
  r0 17 3 17 0 0,
  r0 17 4 16 0 0,
  r0 17 5 15 6 2,
  r0 17 6 14 0 0,
  r0 17 9 11 7 4,
  r0 17 10 10 0 0,
  r2 17 11 9 0 0,
  r0 17 12 8 0 0,
  r0 17 13 7 8 6,
  r0 17 14 6 0 0]
theorem h37 : ScanLayer t2 sufficient2 l37 :=
  ScanLayer.of_check h38 h39 (by decide +kernel)

def l36 : List ScanRow := [
  r0 13 17 6 1 2,
  r26 14 14 8 2 3,
  r1 14 15 7 0 0,
  r2 15 13 8 0 0,
  r1 15 15 6 3 5,
  r0 16 12 8 12 8,
  r1 16 13 7 0 0,
  r24 16 14 6 14 9,
  r0 17 3 16 5 0,
  r0 17 5 14 7 0,
  r0 17 9 10 9 0,
  r0 17 11 8 11 0,
  r0 17 13 6 13 0]
theorem h36 : ScanLayer t2 sufficient2 l36 :=
  ScanLayer.of_check h37 h38 (by decide +kernel)

def l35 : List ScanRow := [
  r0 9 9 17 0 0,
  r26 13 14 8 2 0,
  r0 13 17 5 1 0,
  r0 14 14 7 3 3,
  r2 15 12 8 6 0,
  r1 15 13 7 4 0,
  r24 15 14 6 8 4,
  r0 16 12 7 7 13,
  r0 17 1 17 0 0,
  r0 17 2 16 0 0,
  r0 17 3 15 9 6,
  r0 17 4 14 0 0,
  r0 17 5 13 10 8,
  r0 17 6 12 0 0,
  r0 17 8 10 0 0,
  r0 17 9 9 11 10,
  r0 17 10 8 0 0,
  r0 17 11 7 12 12,
  r0 17 12 6 0 0]
theorem h35 : ScanLayer t2 sufficient2 l35 :=
  ScanLayer.of_check h36 h37 (by decide +kernel)

def l34 : List ScanRow := [
  r3 9 9 16 1 0,
  r2 9 17 8 0 0,
  r3 10 16 8 0 0,
  r0 10 17 7 0 0,
  r2 11 17 6 0 0,
  r3 12 16 6 0 0,
  r0 12 17 5 0 0,
  r2 13 13 8 0 0,
  r3 13 17 4 3 0,
  r2 14 12 8 5 4,
  r21 14 13 7 4 2,
  r24 14 14 6 7 5,
  r2 15 9 10 0 0,
  r2 15 11 8 0 0,
  r1 15 13 6 6 7,
  r0 16 8 10 15 11,
  r0 16 10 8 17 12,
  r0 16 11 7 8 6,
  r0 16 12 6 19 13,
  r0 17 1 16 9 0,
  r0 17 3 14 11 0,
  r0 17 5 12 13 0,
  r0 17 9 8 16 0,
  r0 17 11 6 18 0]
theorem h34 : ScanLayer t2 sufficient2 l34 :=
  ScanLayer.of_check h35 h36 (by decide +kernel)

def l33_0 : List ScanRow := [
  r23 9 9 15 1 0,
  r2 9 16 8 3 0,
  r0 9 17 7 2 0,
  r3 10 16 7 4 0,
  r2 11 16 6 6 0,
  r0 11 17 5 5 0,
  r0 12 16 5 7 3,
  r2 13 12 8 10 0,
  r21 13 13 7 8 2,
  r24 13 14 6 12 4,
  r20 13 15 5 0 0,
  r25 13 15 5 0 0,
  r3 13 16 4 0 0,
  r3 13 17 3 9 0,
  r0 14 12 7 11 6,
  r2 15 8 10 16 0,
  r2 15 10 8 17 0,
  r0 15 11 7 14 5,
  r0 15 12 6 19 8,
  r0 16 10 7 18 18,
  r0 17 1 15 20 10,
  r0 17 2 14 0 0,
  r0 17 3 13 21 12,
  r0 17 4 12 0 0]
theorem h33_0 : ScanLayer t2 sufficient2 l33_0 :=
  ScanLayer.of_check h34 h35 (by decide +kernel)

def l33_1 : List ScanRow := [
  r0 17 5 11 22 14,
  r0 17 6 10 0 0,
  r2 17 7 9 0 0,
  r0 17 8 8 0 0,
  r0 17 9 7 23 17,
  r0 17 10 6 0 0]
theorem h33_1 : ScanLayer t2 sufficient2 l33_1 :=
  ScanLayer.of_check h34 h35 (by decide +kernel)

def l33 := l33_0 ++ l33_1
theorem h33 : ScanLayer t2 sufficient2 l33 := (ScanLayer.append h33_0 h33_1)

def l32_0 : List ScanRow := [
  r14 8 9 15 0 0,
  r23 9 9 14 1 0,
  r2 9 15 8 0 0,
  r0 9 17 6 3 4,
  r3 10 14 8 0 0,
  r1 10 15 7 0 0,
  r3 10 15 7 4 3,
  r2 10 16 6 5 5,
  r3 10 16 6 0 0,
  r0 10 17 5 0 0,
  r2 11 13 8 0 0,
  r2 11 15 6 0 0,
  r0 11 17 4 6 7,
  r2 12 12 8 8 8,
  r1 12 13 7 0 0,
  r3 12 14 6 0 0,
  r20 12 15 5 7 0,
  r3 12 15 5 7 6,
  r0 12 16 4 13 9,
  r0 12 17 3 0 0,
  r2 13 9 10 0 0,
  r2 13 11 8 0 0,
  r21 13 13 6 9 11,
  r22 13 15 4 12 0]
theorem h32_0 : ScanLayer t2 sufficient2 l32_0 :=
  ScanLayer.of_check h33 h34 (by decide +kernel)

def l32_1 : List ScanRow := [
  r2 14 8 10 16 13,
  r2 14 10 8 17 14,
  r0 14 11 7 15 10,
  r0 14 12 6 19 15,
  r2 15 9 8 0 0,
  r0 15 11 6 18 18,
  r0 16 8 8 28 23,
  r0 16 9 7 20 17,
  r0 16 10 6 30 24,
  r0 17 1 14 21 0,
  r0 17 3 12 23 0,
  r0 17 5 10 25 0,
  r0 17 7 8 27 0,
  r0 17 9 6 29 0]
theorem h32_1 : ScanLayer t2 sufficient2 l32_1 :=
  ScanLayer.of_check h33 h34 (by decide +kernel)

def l32 := l32_0 ++ l32_1
theorem h32 : ScanLayer t2 sufficient2 l32 := (ScanLayer.append h32_0 h32_1)

def l31_0 : List ScanRow := [
  r1 6 8 17 0 0,
  r0 7 7 17 0 0,
  r12 8 8 15 1 1,
  r3 9 8 14 0 0,
  r2 9 14 8 5 0,
  r0 9 15 7 3 2,
  r0 9 16 6 9 4,
  r0 9 17 5 4 0,
  r3 10 14 7 6 0,
  r0 10 16 5 10 6,
  r2 11 12 8 14 0,
  r1 11 13 7 11 0,
  r2 11 14 6 16 0,
  r0 11 15 5 12 5,
  r0 11 16 4 19 7,
  r0 11 17 3 13 0,
  r0 12 12 7 15 9,
  r20 12 14 5 17 11,
  r3 12 14 5 18 0,
  r0 12 16 3 20 14,
  r2 13 8 10 25 0,
  r2 13 10 8 26 0,
  r0 13 11 7 22 8,
  r0 13 12 6 28 15]
theorem h31_0 : ScanLayer t2 sufficient2 l31_0 :=
  ScanLayer.of_check h32 h33 (by decide +kernel)

def l31_1 : List ScanRow := [
  r21 13 13 5 23 10,
  r3 13 14 4 0 0,
  r22 13 15 3 24 13,
  r0 14 10 7 27 18,
  r2 15 8 8 31 0,
  r0 15 9 7 29 17,
  r0 15 10 6 33 20,
  r0 16 8 7 32 29,
  r0 17 1 13 34 22,
  r0 17 2 12 0 0,
  r0 17 3 11 35 24,
  r0 17 4 10 0 0,
  r0 17 5 9 36 26,
  r0 17 6 8 0 0,
  r0 17 7 7 37 28,
  r0 17 8 6 0 0]
theorem h31_1 : ScanLayer t2 sufficient2 l31_1 :=
  ScanLayer.of_check h32 h33 (by decide +kernel)

def l31 := l31_0 ++ l31_1
theorem h31 : ScanLayer t2 sufficient2 l31 := (ScanLayer.append h31_0 h31_1)

def l30_0 : List ScanRow := [
  r0 6 7 17 1 0,
  r18 8 7 15 3 0,
  r12 8 8 14 4 2,
  r0 8 16 6 7 4,
  r0 8 17 5 0 0,
  r2 9 13 8 0 0,
  r0 9 15 6 6 7,
  r0 9 17 4 8 10,
  r2 10 12 8 11 11,
  r1 10 13 7 0 0,
  r3 10 13 7 9 5,
  r2 10 14 6 13 12,
  r3 10 14 6 0 0,
  r0 10 15 5 10 8,
  r0 10 16 4 15 13,
  r0 10 17 3 0 0,
  r2 11 9 10 0 0,
  r2 11 11 8 0 0,
  r2 11 13 6 0 0,
  r0 11 15 4 14 18,
  r0 11 17 2 16 20,
  r2 12 8 10 21 21,
  r2 12 10 8 22 22,
  r0 12 11 7 17 14]
theorem h30_0 : ScanLayer t2 sufficient2 l30_0 :=
  ScanLayer.of_check h31 h32 (by decide +kernel)

def l30_1 : List ScanRow := [
  r0 12 12 6 24 23,
  r13 12 13 5 18 0,
  r3 12 13 5 19 16,
  r17 12 14 4 26 24,
  r3 12 14 4 0 0,
  r0 12 15 3 20 19,
  r3 12 16 2 0 0,
  r2 13 9 8 0 0,
  r0 13 11 6 23 27,
  r19 13 13 4 25 0,
  r2 14 8 8 29 29,
  r0 14 9 7 28 26,
  r0 14 10 6 31 30,
  r2 15 7 8 0 0,
  r0 15 9 6 30 32,
  r0 16 6 8 38 37,
  r0 16 7 7 32 31,
  r0 16 8 6 40 38,
  r0 17 1 12 33 0,
  r0 17 3 10 35 0,
  r0 17 5 8 37 0,
  r0 17 7 6 39 0]
theorem h30_1 : ScanLayer t2 sufficient2 l30_1 :=
  ScanLayer.of_check h31 h32 (by decide +kernel)

def l30 := l30_0 ++ l30_1
theorem h30 : ScanLayer t2 sufficient2 l30 := (ScanLayer.append h30_0 h30_1)

def l29_0 : List ScanRow := [
  r0 6 6 17 1 2,
  r2 7 7 15 0 0,
  r12 7 8 14 3 3,
  r16 8 6 15 2 0,
  r0 8 16 5 5 8,
  r2 9 12 8 9 0,
  r0 9 13 7 6 5,
  r0 9 14 6 13 9,
  r0 9 15 5 7 7,
  r0 9 16 4 15 10,
  r0 9 17 3 8 0,
  r0 10 12 7 10 12,
  r0 10 14 5 14 14,
  r0 10 16 3 16 16,
  r2 11 8 10 22 0,
  r2 11 10 8 23 0,
  r0 11 11 7 18 11,
  r0 11 12 6 25 17,
  r0 11 13 5 19 13,
  r0 11 14 4 29 19,
  r0 11 15 3 20 15,
  r0 11 16 2 31 20,
  r0 11 17 1 21 0,
  r0 12 10 7 24 23]
theorem h29_0 : ScanLayer t2 sufficient2 l29_0 :=
  ScanLayer.of_check h30 h31 (by decide +kernel)

def l29_1 : List ScanRow := [
  r13 12 12 5 26 25,
  r17 12 14 3 30 27,
  r3 12 14 3 30 0,
  r2 13 8 8 35 0,
  r0 13 9 7 32 22,
  r0 13 10 6 37 28,
  r0 13 11 5 33 24,
  r3 13 12 4 0 0,
  r15 13 13 3 34 26,
  r0 14 8 7 36 30,
  r2 15 6 8 40 0,
  r0 15 7 7 38 29,
  r0 15 8 6 42 32,
  r0 16 6 7 41 39,
  r0 17 1 11 43 34,
  r0 17 2 10 0 0,
  r0 17 3 9 44 36,
  r0 17 4 8 0 0,
  r0 17 5 7 45 38,
  r0 17 6 6 0 0]
theorem h29_1 : ScanLayer t2 sufficient2 l29_1 :=
  ScanLayer.of_check h30 h31 (by decide +kernel)

def l29 := l29_0 ++ l29_1
theorem h29 : ScanLayer t2 sufficient2 l29 := (ScanLayer.append h29_0 h29_1)

def l28_0 : List ScanRow := [
  r0 6 5 17 1 0,
  r14 6 8 14 3 0,
  r12 7 7 14 2 2,
  r3 8 6 14 0 0,
  r0 8 14 6 8 7,
  r0 8 15 5 5 4,
  r0 8 16 4 10 8,
  r0 8 17 3 0 0,
  r2 9 9 10 0 0,
  r2 9 11 8 0 0,
  r0 9 13 6 7 11,
  r0 9 15 4 9 14,
  r0 9 17 2 11 16,
  r2 10 8 10 15 17,
  r2 10 10 8 16 18,
  r0 10 11 7 12 9,
  r2 10 12 6 18 19,
  r3 10 12 6 0 0,
  r0 10 13 5 13 12,
  r0 10 14 4 20 20,
  r0 10 15 3 14 15,
  r0 10 16 2 22 21,
  r0 10 17 1 0 0,
  r2 11 9 8 0 0]
theorem h28_0 : ScanLayer t2 sufficient2 l28_0 :=
  ScanLayer.of_check h29 h30 (by decide +kernel)

def l28_1 : List ScanRow := [
  r0 11 11 6 17 24,
  r0 11 13 4 19 27,
  r0 11 15 2 21 30,
  r2 12 8 8 28 32,
  r0 12 9 7 24 23,
  r0 12 10 6 30 33,
  r13 12 11 5 25 0,
  r0 12 12 4 32 34,
  r1 12 13 3 26 28,
  r3 12 13 3 27 29,
  r3 12 14 2 0 0,
  r2 13 7 8 0 0,
  r0 13 9 6 29 36,
  r3 13 11 4 31 0,
  r15 13 13 2 33 0,
  r2 14 6 8 35 38,
  r0 14 7 7 34 35,
  r0 14 8 6 37 39,
  r2 15 5 8 0 0,
  r0 15 7 6 36 41,
  r0 16 4 8 42 45,
  r0 16 5 7 38 40,
  r0 16 6 6 44 46,
  r0 17 1 10 39 0]
theorem h28_1 : ScanLayer t2 sufficient2 l28_1 :=
  ScanLayer.of_check h29 h30 (by decide +kernel)

def l28_2 : List ScanRow := [
  r0 17 3 8 41 0,
  r0 17 5 6 43 0]
theorem h28_2 : ScanLayer t2 sufficient2 l28_2 :=
  ScanLayer.of_check h29 h30 (by decide +kernel)

def l28 := l28_0 ++ l28_1 ++ l28_2
theorem h28 : ScanLayer t2 sufficient2 l28 := (ScanLayer.append (ScanLayer.append h28_0 h28_1) h28_2)

def l27_0 : List ScanRow := [
  r1 4 6 17 0 0,
  r0 5 5 17 0 0,
  r3 5 6 16 0 0,
  r3 6 4 17 1 0,
  r1 6 8 13 0 0,
  r12 7 6 14 4 4,
  r11 7 7 13 3 3,
  r0 8 14 5 6 9,
  r0 8 16 3 8 11,
  r2 9 8 10 14 0,
  r2 9 10 8 15 0,
  r0 9 11 7 10 6,
  r0 9 12 6 18 12,
  r0 9 13 5 11 8,
  r0 9 14 4 20 13,
  r0 9 15 3 12 10,
  r0 9 16 2 22 14,
  r0 9 17 1 13 0,
  r0 10 10 7 16 17,
  r0 10 12 5 19 19,
  r0 10 14 3 21 21,
  r0 10 16 1 23 23,
  r2 11 8 8 28 0,
  r0 11 9 7 24 16]
theorem h27_0 : ScanLayer t2 sufficient2 l27_0 :=
  ScanLayer.of_check h28 h29 (by decide +kernel)

def l27_1 : List ScanRow := [
  r0 11 10 6 30 24,
  r0 11 11 5 25 18,
  r8 11 12 4 32 25,
  r0 11 13 3 26 20,
  r0 11 14 2 35 27,
  r0 11 15 1 27 22,
  r0 12 8 7 29 29,
  r13 12 10 5 31 31,
  r1 12 10 5 0 0,
  r0 12 12 3 33 33,
  r2 13 6 8 40 0,
  r0 13 7 7 36 28,
  r0 13 8 6 42 34,
  r0 13 9 5 37 30,
  r3 13 10 4 0 0,
  r2 13 11 3 0 0,
  r3 13 12 2 0 0,
  r0 14 6 7 41 36,
  r2 15 4 8 45 0,
  r0 15 5 7 43 35,
  r0 15 6 6 47 38,
  r0 16 4 7 46 43,
  r1 16 6 5 0 0,
  r0 17 1 9 48 40]
theorem h27_1 : ScanLayer t2 sufficient2 l27_1 :=
  ScanLayer.of_check h28 h29 (by decide +kernel)

def l27_2 : List ScanRow := [
  r0 17 2 8 0 0,
  r0 17 3 7 49 42,
  r0 17 4 6 0 0,
  r0 17 5 5 50 44,
  r0 17 6 4 0 0]
theorem h27_2 : ScanLayer t2 sufficient2 l27_2 :=
  ScanLayer.of_check h28 h29 (by decide +kernel)

def l27 := l27_0 ++ l27_1 ++ l27_2
theorem h27 : ScanLayer t2 sufficient2 l27 := (ScanLayer.append (ScanLayer.append h27_0 h27_1) h27_2)

def l26_0 : List ScanRow := [
  r0 4 5 17 1 0,
  r0 5 5 16 2 1,
  r3 6 3 17 4 0,
  r3 6 4 16 0 0,
  r9 6 5 15 0 0,
  r12 6 6 14 6 3,
  r11 6 7 13 5 2,
  r2 8 8 10 10 9,
  r0 8 12 6 13 11,
  r0 8 13 5 8 5,
  r0 8 14 4 15 12,
  r0 8 15 3 9 7,
  r0 8 16 2 17 13,
  r0 8 17 1 0 0,
  r2 9 9 8 0 0,
  r0 9 11 6 12 16,
  r0 9 13 4 14 19,
  r0 9 15 2 16 21,
  r2 10 8 8 23 24,
  r0 10 9 7 19 15,
  r0 10 10 6 25 25,
  r0 10 11 5 20 17,
  r8 10 12 4 27 26,
  r0 10 13 3 21 20]
theorem h26_0 : ScanLayer t2 sufficient2 l26_0 :=
  ScanLayer.of_check h27 h28 (by decide +kernel)

def l26_1 : List ScanRow := [
  r0 10 14 2 29 27,
  r0 10 15 1 22 22,
  r0 11 9 6 24 29,
  r8 11 11 4 26 31,
  r0 11 13 2 28 34,
  r0 12 8 6 37 37,
  r0 12 9 5 33 30,
  r0 12 10 4 39 38,
  r0 12 11 3 34 32,
  r0 12 12 2 41 39,
  r2 13 5 8 0 0,
  r0 13 7 6 36 41,
  r3 13 9 4 38 0,
  r3 13 11 2 40 0,
  r2 14 4 8 43 43,
  r0 14 5 7 42 40,
  r0 14 6 6 45 44,
  r2 15 3 8 0 0,
  r0 15 5 6 44 46,
  r0 16 2 8 49 49,
  r0 16 3 7 46 45,
  r0 16 4 6 51 50,
  r0 16 5 5 47 47,
  r1 16 6 4 53 0]
theorem h26_1 : ScanLayer t2 sufficient2 l26_1 :=
  ScanLayer.of_check h27 h28 (by decide +kernel)

def l26_2 : List ScanRow := [
  r0 17 1 8 48 0,
  r0 17 3 6 50 0,
  r0 17 5 4 52 0]
theorem h26_2 : ScanLayer t2 sufficient2 l26_2 :=
  ScanLayer.of_check h27 h28 (by decide +kernel)

def l26 := l26_0 ++ l26_1 ++ l26_2
theorem h26 : ScanLayer t2 sufficient2 l26 := (ScanLayer.append (ScanLayer.append h26_0 h26_1) h26_2)

def l25_0 : List ScanRow := [
  r1 2 6 17 0 0,
  r0 3 5 17 0 0,
  r3 3 6 16 0 0,
  r0 4 4 17 1 2,
  r0 5 3 17 0 0,
  r0 5 4 16 4 4,
  r3 5 5 15 2 3,
  r3 5 6 14 0 0,
  r10 6 4 15 5 0,
  r11 6 6 13 7 7,
  r2 7 8 10 8 0,
  r0 8 12 5 10 14,
  r0 8 14 3 12 16,
  r0 8 16 1 14 18,
  r2 9 8 8 19 0,
  r0 9 9 7 15 11,
  r0 9 10 6 21 19,
  r0 9 11 5 16 13,
  r3 9 12 4 0 0,
  r0 9 13 3 17 15,
  r0 9 14 2 25 21,
  r0 9 15 1 18 17,
  r0 10 8 7 20 24,
  r0 10 10 5 22 26]
theorem h25_0 : ScanLayer t2 sufficient2 l25_0 :=
  ScanLayer.of_check h26 h27 (by decide +kernel)

def l25_1 : List ScanRow := [
  r0 10 12 3 24 28,
  r0 10 14 1 26 30,
  r0 11 8 6 30 31,
  r0 11 9 5 27 25,
  r8 11 10 4 32 32,
  r1 11 10 4 32 33,
  r8 11 11 3 28 27,
  r2 11 11 3 0 0,
  r0 11 12 2 34 34,
  r0 11 13 1 29 29,
  r0 12 8 5 31 38,
  r2 12 10 3 33 40,
  r1 12 10 3 0 0,
  r2 13 4 8 39 0,
  r0 13 5 7 35 35,
  r0 13 6 6 41 42,
  r0 13 7 5 36 37,
  r3 13 8 4 0 0,
  r3 13 9 3 37 39,
  r3 13 10 2 0 0,
  r0 14 4 7 40 44,
  r1 14 6 5 0 0,
  r2 15 2 8 44 0,
  r0 15 3 7 42 43]
theorem h25_1 : ScanLayer t2 sufficient2 l25_1 :=
  ScanLayer.of_check h26 h27 (by decide +kernel)

def l25_2 : List ScanRow := [
  r0 15 4 6 46 46,
  r0 15 5 5 43 45,
  r1 15 6 4 48 47,
  r0 16 2 7 45 50,
  r0 16 4 5 47 52,
  r1 16 6 3 0 0,
  r0 17 1 7 49 49,
  r0 17 2 6 0 0,
  r0 17 3 5 50 51,
  r0 17 4 4 0 0,
  r0 17 5 3 51 53,
  r0 17 6 2 0 0]
theorem h25_2 : ScanLayer t2 sufficient2 l25_2 :=
  ScanLayer.of_check h26 h27 (by decide +kernel)

def l25 := l25_0 ++ l25_1 ++ l25_2
theorem h25 : ScanLayer t2 sufficient2 l25 := (ScanLayer.append (ScanLayer.append h25_0 h25_1) h25_2)

def l24_0 : List ScanRow := [
  r0 2 5 17 1 0,
  r1 2 6 16 3 0,
  r0 3 5 16 2 1,
  r0 4 3 17 4 0,
  r0 4 4 16 6 2,
  r9 4 5 15 0 0,
  r1 4 6 14 8 0,
  r0 5 3 16 5 3,
  r3 5 5 14 7 0,
  r10 6 3 15 9 4,
  r3 6 4 14 0 0,
  r11 6 5 13 10 6,
  r4 6 8 10 11 0,
  r2 7 7 10 0 0,
  r3 8 6 10 0 0,
  r2 8 8 8 15 15,
  r1 8 9 7 0 0,
  r0 8 10 6 17 16,
  r0 8 11 5 12 9,
  r0 8 12 4 19 17,
  r0 8 13 3 13 11,
  r0 8 14 2 21 18,
  r0 8 15 1 14 13,
  r0 9 9 6 16 20]
theorem h24_0 : ScanLayer t2 sufficient2 l24_0 :=
  ScanLayer.of_check h25 h26 (by decide +kernel)

def l24_1 : List ScanRow := [
  r0 9 11 4 18 22,
  r0 9 13 2 20 24,
  r3 10 6 8 0 0,
  r0 10 7 7 23 19,
  r0 10 8 6 27 27,
  r0 10 9 5 24 21,
  r8 10 10 4 29 28,
  r8 10 11 3 25 23,
  r0 10 12 2 33 29,
  r0 10 13 1 26 25,
  r0 11 9 4 28 31,
  r0 11 11 2 32 33,
  r0 12 6 6 40 36,
  r0 12 7 5 35 30,
  r0 12 8 4 42 37,
  r0 12 9 3 37 32,
  r0 12 10 2 44 38,
  r2 13 3 8 0 0,
  r0 13 5 6 39 40,
  r3 13 7 4 41 0,
  r3 13 9 2 43 0,
  r2 14 2 8 47 42,
  r0 14 3 7 45 39,
  r0 14 4 6 49 43]
theorem h24_1 : ScanLayer t2 sufficient2 l24_1 :=
  ScanLayer.of_check h25 h26 (by decide +kernel)

def l24_2 : List ScanRow := [
  r0 14 5 5 46 41,
  r1 14 6 4 51 0,
  r2 15 1 8 0 0,
  r0 15 3 6 48 45,
  r0 15 5 4 50 47,
  r0 16 1 7 52 44,
  r0 16 2 6 56 50,
  r0 16 3 5 53 46,
  r0 16 4 4 58 51,
  r0 16 5 3 54 48,
  r1 16 6 2 60 0,
  r0 17 1 6 55 0,
  r0 17 3 4 57 0,
  r0 17 5 2 59 0]
theorem h24_2 : ScanLayer t2 sufficient2 l24_2 :=
  ScanLayer.of_check h25 h26 (by decide +kernel)

def l24 := l24_0 ++ l24_1 ++ l24_2
theorem h24 : ScanLayer t2 sufficient2 l24 := (ScanLayer.append (ScanLayer.append h24_0 h24_1) h24_2)

def l23_0 : List ScanRow := [
  r0 2 4 17 1 2,
  r1 2 6 15 0 0,
  r0 3 3 17 0 0,
  r0 3 4 16 5 4,
  r3 3 5 15 3 3,
  r3 3 6 14 0 0,
  r5 4 4 15 6 7,
  r1 4 6 13 0 0,
  r0 5 3 15 8 6,
  r5 5 4 14 11 9,
  r3 5 4 14 0 0,
  r3 5 5 13 9 8,
  r7 6 4 13 12 0,
  r1 6 8 9 0 0,
  r2 7 6 10 15 0,
  r0 7 7 9 14 11,
  r2 7 8 8 16 0,
  r0 8 8 7 17 16,
  r0 8 10 5 19 18,
  r0 8 12 3 21 20,
  r0 8 14 1 23 22,
  r2 9 6 8 27 0,
  r0 9 8 6 29 23,
  r0 9 9 5 24 17]
theorem h23_0 : ScanLayer t2 sufficient2 l23_0 :=
  ScanLayer.of_check h24 h25 (by decide +kernel)

def l23_1 : List ScanRow := [
  r3 9 10 4 0 0,
  r3 9 11 3 25 19,
  r0 9 12 2 33 25,
  r0 9 13 1 26 21,
  r3 10 6 7 28 0,
  r0 10 8 5 30 28,
  r8 10 10 3 32 31,
  r0 10 12 1 34 34,
  r2 11 6 6 37 0,
  r0 11 8 4 39 35,
  r0 11 9 3 35 30,
  r0 11 10 2 41 36,
  r0 11 11 1 36 33,
  r0 12 6 5 38 41,
  r0 12 8 3 40 43,
  r2 13 2 8 46 0,
  r0 13 3 7 42 38,
  r0 13 4 6 48 45,
  r0 13 5 5 43 40,
  r1 13 6 4 50 46,
  r3 13 6 4 0 0,
  r2 13 7 3 0 0,
  r3 13 7 3 44 42,
  r3 13 8 2 0 0]
theorem h23_1 : ScanLayer t2 sufficient2 l23_1 :=
  ScanLayer.of_check h24 h25 (by decide +kernel)

def l23_2 : List ScanRow := [
  r0 14 2 7 47 48,
  r0 14 4 5 49 50,
  r1 14 6 3 0 0,
  r0 15 1 7 51 47,
  r0 15 2 6 55 52,
  r0 15 3 5 52 49,
  r0 15 4 4 57 53,
  r0 15 5 3 53 51,
  r1 15 6 2 59 54,
  r0 16 2 5 56 57,
  r0 16 4 3 58 59,
  r1 16 6 1 0 0,
  r0 17 1 5 60 56,
  r0 17 2 4 0 0,
  r0 17 3 3 61 58,
  r0 17 4 2 0 0,
  r0 17 5 1 62 60]
theorem h23_2 : ScanLayer t2 sufficient2 l23_2 :=
  ScanLayer.of_check h24 h25 (by decide +kernel)

def l23 := l23_0 ++ l23_1 ++ l23_2
theorem h23 : ScanLayer t2 sufficient2 l23 := (ScanLayer.append (ScanLayer.append h23_0 h23_1) h23_2)

def l22_0 : List ScanRow := [
  r0 2 3 17 1 0,
  r0 2 4 16 4 3,
  r0 2 5 15 2 2,
  r1 2 6 14 6 0,
  r0 3 3 16 3 4,
  r3 3 5 14 5 0,
  r5 4 3 15 7 5,
  r0 4 4 14 11 9,
  r0 4 5 13 8 7,
  r5 5 3 14 9 10,
  r6 6 3 13 13 11,
  r2 6 6 10 15 14,
  r0 6 7 9 14 13,
  r4 6 8 8 17 0,
  r2 7 7 8 0 0,
  r3 8 6 8 0 0,
  r0 8 7 7 18 16,
  r0 8 8 6 23 24,
  r0 8 9 5 19 18,
  r0 8 10 4 25 25,
  r0 8 11 3 20 20,
  r0 8 12 2 27 26,
  r0 8 13 1 21 22,
  r2 9 5 8 0 0]
theorem h22_0 : ScanLayer t2 sufficient2 l22_0 :=
  ScanLayer.of_check h23 h24 (by decide +kernel)

def l22_1 : List ScanRow := [
  r0 9 9 4 24 30,
  r3 9 11 2 26 0,
  r3 10 4 8 0 0,
  r3 10 5 7 29 27,
  r3 10 6 6 0 0,
  r0 10 7 5 30 29,
  r0 10 8 4 34 35,
  r1 10 9 3 31 31,
  r0 10 10 2 36 36,
  r0 10 11 1 32 33,
  r2 11 5 6 0 0,
  r0 11 9 2 35 40,
  r0 12 4 6 42 43,
  r0 12 5 5 38 37,
  r0 12 6 4 45 44,
  r0 12 7 3 39 39,
  r0 12 8 2 48 45,
  r2 13 1 8 0 0,
  r0 13 3 6 41 47,
  r0 13 5 4 43 49,
  r3 13 7 2 46 0,
  r0 14 1 7 49 46,
  r0 14 2 6 53 52,
  r0 14 3 5 50 48]
theorem h22_1 : ScanLayer t2 sufficient2 l22_1 :=
  ScanLayer.of_check h23 h24 (by decide +kernel)

def l22_2 : List ScanRow := [
  r0 14 4 4 55 53,
  r0 14 5 3 51 50,
  r1 14 6 2 57 0,
  r0 15 1 6 52 54,
  r0 15 3 4 54 56,
  r0 15 5 2 56 58,
  r0 16 1 5 58 55,
  r0 16 2 4 62 61,
  r0 16 3 3 59 57,
  r0 16 4 2 64 62,
  r0 16 5 1 60 59,
  r0 17 1 4 61 0,
  r0 17 3 2 63 0]
theorem h22_2 : ScanLayer t2 sufficient2 l22_2 :=
  ScanLayer.of_check h23 h24 (by decide +kernel)

def l22 := l22_0 ++ l22_1 ++ l22_2
theorem h22 : ScanLayer t2 sufficient2 l22 := (ScanLayer.append (ScanLayer.append h22_0 h22_1) h22_2)

def l21_0 : List ScanRow := [
  r0 2 2 17 1 3,
  r0 2 4 15 3 5,
  r1 2 6 13 0 0,
  r3 3 2 16 0 0,
  r0 3 3 15 5 4,
  r5 3 4 14 8 7,
  r3 3 4 14 0 0,
  r3 3 5 13 6 6,
  r0 4 4 13 9 12,
  r2 5 3 13 10 10,
  r2 5 6 10 12 0,
  r6 6 2 13 11 0,
  r0 6 6 9 13 16,
  r1 6 8 7 0 0,
  r2 7 6 8 16 0,
  r0 7 7 7 15 17,
  r0 7 8 6 18 18,
  r3 8 6 7 17 0,
  r0 8 8 5 19 24,
  r0 8 10 3 21 26,
  r0 8 12 1 23 28,
  r2 9 4 8 27 0,
  r0 9 5 7 24 22,
  r0 9 6 6 29 29]
theorem h21_0 : ScanLayer t2 sufficient2 l21_0 :=
  ScanLayer.of_check h22 h23 (by decide +kernel)

def l21_1 : List ScanRow := [
  r0 9 8 4 31 30,
  r3 9 9 3 25 25,
  r3 9 10 2 0 0,
  r3 9 11 1 26 27,
  r3 10 4 7 28 0,
  r3 10 6 5 30 0,
  r0 10 8 3 32 35,
  r0 10 10 1 34 37,
  r2 11 4 6 37 0,
  r0 11 5 5 35 33,
  r0 11 6 4 39 38,
  r2 11 7 3 0 0,
  r0 11 8 2 41 39,
  r0 11 9 1 36 36,
  r0 12 4 5 38 43,
  r0 12 6 3 40 47,
  r1 12 8 1 0 0,
  r0 13 1 7 42 40,
  r0 13 2 6 47 49,
  r0 13 3 5 43 42,
  r0 13 4 4 49 50,
  r0 13 5 3 44 44,
  r1 13 6 2 51 51,
  r3 13 6 2 0 0]
theorem h21_1 : ScanLayer t2 sufficient2 l21_1 :=
  ScanLayer.of_check h22 h23 (by decide +kernel)

def l21_2 : List ScanRow := [
  r3 13 7 1 45 48,
  r0 14 2 5 48 54,
  r0 14 4 3 50 56,
  r1 14 6 1 0 0,
  r0 15 1 5 52 53,
  r0 15 2 4 56 58,
  r0 15 3 3 53 55,
  r0 15 4 2 58 59,
  r0 15 5 1 54 57,
  r0 16 2 3 57 63,
  r0 16 4 1 59 65,
  r0 17 1 3 60 62,
  r0 17 2 2 0 0,
  r0 17 3 1 61 64]
theorem h21_2 : ScanLayer t2 sufficient2 l21_2 :=
  ScanLayer.of_check h22 h23 (by decide +kernel)

def l21 := l21_0 ++ l21_1 ++ l21_2
theorem h21 : ScanLayer t2 sufficient2 l21 := (ScanLayer.append (ScanLayer.append h21_0 h21_1) h21_2)

def l20_0 : List ScanRow := [
  r0 2 1 17 1 0,
  r0 2 2 16 4 5,
  r0 2 3 15 2 2,
  r0 2 4 14 7 6,
  r0 2 5 13 3 4,
  r5 3 3 14 5 7,
  r3 3 3 14 5 0,
  r0 4 3 13 9 8,
  r4 4 6 10 11 0,
  r0 5 3 12 10 11,
  r2 5 5 10 0 0,
  r3 6 2 12 0 0,
  r1 6 3 11 0 0,
  r3 6 4 10 0 0,
  r0 6 5 9 13 12,
  r2 6 6 8 15 15,
  r0 6 7 7 14 14,
  r1 6 8 6 17 0,
  r0 7 7 6 16 17,
  r3 8 6 6 0 0,
  r0 8 7 5 19 18,
  r0 8 8 4 25 25,
  r0 8 9 3 20 20,
  r0 8 10 2 27 26]
theorem h20_0 : ScanLayer t2 sufficient2 l20_0 :=
  ScanLayer.of_check h21 h22 (by decide +kernel)

def l20_1 : List ScanRow := [
  r0 8 11 1 21 22,
  r2 9 3 8 0 0,
  r0 9 5 6 23 28,
  r3 9 9 2 26 0,
  r3 10 2 8 0 0,
  r3 10 3 7 29 27,
  r2 10 4 6 33 35,
  r3 10 4 6 0 0,
  r3 10 5 5 30 29,
  r3 10 6 4 0 0,
  r0 10 7 3 31 31,
  r0 10 8 2 37 36,
  r0 10 9 1 32 33,
  r2 11 3 6 0 0,
  r0 11 5 4 34 38,
  r0 11 7 2 36 40,
  r0 12 2 6 43 43,
  r0 12 3 5 39 37,
  r0 12 4 4 45 44,
  r0 12 5 3 40 39,
  r0 12 6 2 48 45,
  r0 12 7 1 41 41,
  r0 13 1 6 42 46,
  r0 13 3 4 44 48]
theorem h20_1 : ScanLayer t2 sufficient2 l20_1 :=
  ScanLayer.of_check h21 h22 (by decide +kernel)

def l20_2 : List ScanRow := [
  r0 13 5 2 46 50,
  r0 14 1 5 50 47,
  r0 14 2 4 54 53,
  r0 14 3 3 51 49,
  r0 14 4 2 56 54,
  r0 14 5 1 52 51,
  r0 15 1 4 53 55,
  r0 15 3 2 55 57,
  r0 16 1 3 58 56,
  r0 16 2 2 61 61,
  r0 16 3 1 59 58,
  r0 17 1 2 60 0]
theorem h20_2 : ScanLayer t2 sufficient2 l20_2 :=
  ScanLayer.of_check h21 h22 (by decide +kernel)

def l20 := l20_0 ++ l20_1 ++ l20_2
theorem h20 : ScanLayer t2 sufficient2 l20 := (ScanLayer.append (ScanLayer.append h20_0 h20_1) h20_2)

def l19_0 : List ScanRow := [
  r0 1 1 17 0 0,
  r0 1 2 16 2 1,
  r0 2 2 15 3 5,
  r0 2 4 13 5 8,
  r3 3 2 14 0 0,
  r2 3 3 13 6 6,
  r3 3 3 13 7 7,
  r4 3 6 10 9 0,
  r2 4 2 13 8 10,
  r1 4 6 9 0 0,
  r0 5 2 12 12 12,
  r1 5 3 11 10 0,
  r2 5 4 10 14 0,
  r0 5 5 9 11 11,
  r2 5 6 8 16 0,
  r3 6 2 11 13 0,
  r3 6 4 9 15 0,
  r0 6 6 7 17 16,
  r1 6 8 5 0 0,
  r0 7 6 6 20 18,
  r0 7 7 5 19 17,
  r0 7 8 4 22 19,
  r3 8 6 5 21 0,
  r0 8 8 3 23 26]
theorem h19_0 : ScanLayer t2 sufficient2 l19_0 :=
  ScanLayer.of_check h20 h21 (by decide +kernel)

def l19_1 : List ScanRow := [
  r0 8 10 1 25 28,
  r2 9 2 8 29 0,
  r0 9 3 7 26 22,
  r0 9 4 6 32 29,
  r0 9 5 5 27 24,
  r0 9 6 4 34 30,
  r2 9 7 3 0 0,
  r0 9 8 2 36 31,
  r3 9 9 1 28 27,
  r3 10 2 7 30 0,
  r3 10 4 5 33 0,
  r3 10 6 3 35 0,
  r0 10 8 1 37 38,
  r2 11 2 6 41 0,
  r0 11 3 5 38 33,
  r0 11 4 4 43 39,
  r0 11 5 3 39 35,
  r0 11 6 2 45 40,
  r0 11 7 1 40 37,
  r0 12 2 5 42 44,
  r0 12 4 3 44 46,
  r0 12 6 1 46 49,
  r0 13 1 5 47 43,
  r0 13 2 4 51 50]
theorem h19_1 : ScanLayer t2 sufficient2 l19_1 :=
  ScanLayer.of_check h20 h21 (by decide +kernel)

def l19_2 : List ScanRow := [
  r0 13 3 3 48 45,
  r0 13 4 2 53 51,
  r0 13 5 1 49 47,
  r0 14 2 3 52 55,
  r0 14 4 1 54 57,
  r0 15 1 3 55 54,
  r0 15 2 2 58 58,
  r0 15 3 1 56 56,
  r0 16 2 1 59 62,
  r0 17 1 1 60 61]
theorem h19_2 : ScanLayer t2 sufficient2 l19_2 :=
  ScanLayer.of_check h20 h21 (by decide +kernel)

def l19 := l19_0 ++ l19_1 ++ l19_2
theorem h19 : ScanLayer t2 sufficient2 l19 := (ScanLayer.append (ScanLayer.append h19_0 h19_1) h19_2)

def l18_0 : List ScanRow := [
  r0 1 1 16 1 1,
  r0 2 1 15 3 2,
  r0 2 2 14 5 7,
  r0 2 3 13 4 4,
  r4 2 6 10 8 0,
  r0 3 3 12 6 8,
  r2 3 5 10 0 0,
  r0 4 2 12 11 10,
  r1 4 3 11 0 0,
  r2 4 4 10 13 11,
  r0 4 5 9 10 9,
  r4 4 6 8 15 0,
  r2 5 3 10 0 0,
  r1 5 3 10 12 13,
  r0 5 5 8 14 15,
  r3 6 2 10 0 0,
  r3 6 3 9 17 14,
  r3 6 4 8 0 0,
  r0 6 5 7 18 16,
  r0 6 6 6 20 19,
  r0 6 7 5 19 18,
  r1 6 8 4 22 0,
  r2 7 5 6 0 0,
  r0 7 7 4 21 21]
theorem h18_0 : ScanLayer t2 sufficient2 l18_0 :=
  ScanLayer.of_check h19 h20 (by decide +kernel)

def l18_1 : List ScanRow := [
  r0 8 4 6 28 27,
  r3 8 5 5 23 20,
  r3 8 6 4 0 0,
  r0 8 7 3 24 22,
  r0 8 8 2 32 28,
  r0 8 9 1 25 24,
  r2 9 1 8 0 0,
  r0 9 3 6 27 30,
  r0 9 5 4 29 33,
  r0 9 7 2 31 35,
  r3 10 1 7 34 29,
  r2 10 2 6 38 38,
  r3 10 2 6 0 0,
  r3 10 3 5 35 31,
  r0 10 4 4 40 39,
  r3 10 5 3 36 34,
  r0 10 6 2 42 40,
  r0 10 7 1 37 36,
  r2 11 1 6 0 0,
  r0 11 3 4 39 42,
  r0 11 5 2 41 44,
  r0 12 1 5 44 41,
  r0 12 2 4 48 48,
  r0 12 3 3 45 43]
theorem h18_1 : ScanLayer t2 sufficient2 l18_1 :=
  ScanLayer.of_check h19 h20 (by decide +kernel)

def l18_2 : List ScanRow := [
  r0 12 4 2 50 49,
  r0 12 5 1 46 45,
  r0 13 1 4 47 50,
  r0 13 3 2 49 52,
  r0 14 1 3 52 51,
  r0 14 2 2 55 56,
  r0 14 3 1 53 53,
  r0 15 1 2 54 57,
  r0 16 1 1 57 58,
  r0 17 1 0 58 0]
theorem h18_2 : ScanLayer t2 sufficient2 l18_2 :=
  ScanLayer.of_check h19 h20 (by decide +kernel)

def l18 := l18_0 ++ l18_1 ++ l18_2
theorem h18 : ScanLayer t2 sufficient2 l18 := (ScanLayer.append (ScanLayer.append h18_0 h18_1) h18_2)

def l17_0 : List ScanRow := [
  r0 1 1 15 1 2,
  r0 1 2 14 3 3,
  r0 2 2 13 4 7,
  r1 2 6 9 0 0,
  r0 3 2 12 8 9,
  r1 3 3 11 6 0,
  r2 3 4 10 10 0,
  r0 3 5 9 7 8,
  r4 3 6 8 12 0,
  r0 4 2 11 9 12,
  r0 4 4 9 11 14,
  r1 4 6 7 0 0,
  r0 5 2 10 16 16,
  r0 5 3 9 13 13,
  r0 5 4 8 18 17,
  r0 5 5 7 15 15,
  r0 5 6 6 20 18,
  r3 6 2 9 17 0,
  r3 6 4 7 19 0,
  r0 6 6 5 21 21,
  r1 6 8 3 0 0,
  r2 7 4 6 25 0,
  r0 7 5 5 23 20,
  r0 7 6 4 27 23]
theorem h17_0 : ScanLayer t2 sufficient2 l17_0 :=
  ScanLayer.of_check h18 h19 (by decide +kernel)

def l17_1 : List ScanRow := [
  r0 7 7 3 24 22,
  r0 7 8 2 29 24,
  r3 8 4 5 26 0,
  r2 8 6 3 28 31,
  r3 8 6 3 28 0,
  r0 8 8 1 30 33,
  r0 9 1 7 31 26,
  r0 9 2 6 37 34,
  r0 9 3 5 32 28,
  r0 9 4 4 39 35,
  r0 9 5 3 33 30,
  r0 9 6 2 41 36,
  r0 9 7 1 34 32,
  r3 10 2 5 38 0,
  r3 10 4 3 40 0,
  r0 10 6 1 42 43,
  r0 11 1 5 43 38,
  r0 11 2 4 47 44,
  r0 11 3 3 44 40,
  r0 11 4 2 49 45,
  r0 11 5 1 45 42,
  r0 12 2 3 48 49,
  r0 12 4 1 50 51,
  r0 13 1 3 51 48]
theorem h17_1 : ScanLayer t2 sufficient2 l17_1 :=
  ScanLayer.of_check h18 h19 (by decide +kernel)

def l17_2 : List ScanRow := [
  r0 13 2 2 54 52,
  r0 13 3 1 52 50,
  r0 14 2 1 55 56,
  r0 15 1 1 56 55,
  r0 16 0 1 57 58,
  r0 17 0 0 0 0]
theorem h17_2 : ScanLayer t2 sufficient2 l17_2 :=
  ScanLayer.of_check h18 h19 (by decide +kernel)

def l17 := l17_0 ++ l17_1 ++ l17_2
theorem h17 : ScanLayer t2 sufficient2 l17 := (ScanLayer.append (ScanLayer.append h17_0 h17_1) h17_2)

def l16_0 : List ScanRow := [
  r0 1 1 14 1 2,
  r0 2 1 13 3 3,
  r0 2 2 12 5 6,
  r1 2 3 11 0 0,
  r2 2 4 10 7 7,
  r0 2 5 9 4 5,
  r2 3 3 10 0 0,
  r1 3 3 10 6 9,
  r0 3 5 8 8 11,
  r0 4 2 10 13 14,
  r0 4 3 9 11 10,
  r0 4 4 8 15 15,
  r0 4 5 7 12 12,
  r1 4 6 6 17 0,
  r0 5 3 8 14 17,
  r0 5 5 6 16 19,
  r3 6 2 8 0 0,
  r1 6 3 7 0 0,
  r3 6 3 7 19 18,
  r2 6 4 6 22 23,
  r3 6 4 6 0 0,
  r0 6 5 5 20 20,
  r0 6 6 4 24 24,
  r0 6 7 3 21 22]
theorem h16_0 : ScanLayer t2 sufficient2 l16_0 :=
  ScanLayer.of_check h17 h18 (by decide +kernel)

def l16_1 : List ScanRow := [
  r1 6 8 2 26 0,
  r2 7 3 6 0 0,
  r0 7 5 4 23 26,
  r0 7 7 2 25 28,
  r0 8 2 6 32 32,
  r3 8 3 5 27 25,
  r0 8 4 4 34 33,
  r3 8 5 3 29 27,
  r0 8 6 2 36 34,
  r0 8 7 1 30 29,
  r0 9 1 6 31 35,
  r0 9 3 4 33 38,
  r0 9 5 2 35 40,
  r3 10 1 5 38 36,
  r0 10 2 4 42 44,
  r3 10 3 3 39 39,
  r0 10 4 2 44 45,
  r0 10 5 1 40 41,
  r0 11 1 4 41 46,
  r0 11 3 2 43 48,
  r0 12 1 3 46 47,
  r0 12 2 2 49 52,
  r0 12 3 1 47 49,
  r0 13 1 2 48 53]
theorem h16_1 : ScanLayer t2 sufficient2 l16_1 :=
  ScanLayer.of_check h17 h18 (by decide +kernel)

def l16_2 : List ScanRow := [
  r0 14 1 1 51 54,
  r0 15 1 0 52 57,
  r0 16 0 0 54 58]
theorem h16_2 : ScanLayer t2 sufficient2 l16_2 :=
  ScanLayer.of_check h17 h18 (by decide +kernel)

def l16 := l16_0 ++ l16_1 ++ l16_2
theorem h16 : ScanLayer t2 sufficient2 l16 := (ScanLayer.append (ScanLayer.append h16_0 h16_1) h16_2)

def l15_0 : List ScanRow := [
  r0 1 1 13 1 2,
  r0 1 2 12 3 3,
  r0 2 2 11 4 6,
  r0 2 4 9 6 8,
  r0 3 2 10 10 10,
  r0 3 3 9 7 7,
  r0 3 4 8 12 11,
  r0 3 5 7 9 9,
  r1 3 6 6 14 12,
  r0 4 2 9 11 14,
  r0 4 4 7 13 16,
  r1 4 6 5 0 0,
  r0 5 2 8 17 18,
  r0 5 3 7 15 15,
  r0 5 4 6 21 19,
  r0 5 5 5 16 17,
  r0 5 6 4 23 20,
  r3 6 2 7 18 0,
  r0 6 4 5 22 23,
  r0 6 6 3 24 25,
  r1 6 8 1 0 0,
  r2 7 2 6 29 0,
  r0 7 3 5 26 22,
  r0 7 4 4 31 27]
theorem h15_0 : ScanLayer t2 sufficient2 l15_0 :=
  ScanLayer.of_check h16 h17 (by decide +kernel)

def l15_1 : List ScanRow := [
  r0 7 5 3 27 24,
  r0 7 6 2 33 28,
  r0 7 7 1 28 26,
  r3 8 2 5 30 0,
  r3 8 4 3 32 0,
  r0 8 6 1 34 37,
  r0 9 1 5 35 32,
  r0 9 2 4 39 38,
  r0 9 3 3 36 34,
  r0 9 4 2 41 39,
  r0 9 5 1 37 36,
  r3 10 2 3 40 0,
  r0 10 4 1 42 45,
  r0 11 1 3 43 42,
  r0 11 2 2 46 46,
  r0 11 3 1 44 44,
  r0 12 2 1 47 50,
  r0 13 1 1 48 49,
  r0 14 0 1 49 52,
  r0 15 0 0 51 53]
theorem h15_1 : ScanLayer t2 sufficient2 l15_1 :=
  ScanLayer.of_check h16 h17 (by decide +kernel)

def l15 := l15_0 ++ l15_1
theorem h15 : ScanLayer t2 sufficient2 l15 := (ScanLayer.append h15_0 h15_1)

def l14_0 : List ScanRow := [
  r0 1 1 12 1 2,
  r0 2 1 11 3 3,
  r0 2 2 10 5 8,
  r0 2 3 9 4 5,
  r1 2 6 6 9 0,
  r0 3 3 8 6 11,
  r0 3 5 6 8 13,
  r0 4 2 8 13 15,
  r0 4 3 7 11 12,
  r0 4 4 6 15 16,
  r0 4 5 5 12 14,
  r1 4 6 4 17 0,
  r2 5 1 8 0 0,
  r0 5 3 6 14 19,
  r0 5 5 4 16 22,
  r3 6 1 7 18 17,
  r2 6 2 6 22 26,
  r3 6 2 6 0 0,
  r0 6 3 5 19 20,
  r0 6 4 4 24 27,
  r0 6 5 3 20 23,
  r0 6 6 2 26 28,
  r0 6 7 1 21 25,
  r2 7 1 6 0 0]
theorem h14_0 : ScanLayer t2 sufficient2 l14_0 :=
  ScanLayer.of_check h15 h16 (by decide +kernel)

def l14_1 : List ScanRow := [
  r0 7 3 4 23 30,
  r0 7 5 2 25 32,
  r3 8 1 5 28 29,
  r0 8 2 4 32 36,
  r3 8 3 3 29 31,
  r0 8 4 2 34 37,
  r0 8 5 1 30 33,
  r0 9 1 4 31 38,
  r0 9 3 2 33 40,
  r3 10 1 3 36 39,
  r0 10 2 2 39 44,
  r0 10 3 1 37 41,
  r0 11 1 2 38 45,
  r0 12 1 1 41 46,
  r0 13 1 0 42 49,
  r0 14 0 0 44 50]
theorem h14_1 : ScanLayer t2 sufficient2 l14_1 :=
  ScanLayer.of_check h15 h16 (by decide +kernel)

def l14 := l14_0 ++ l14_1
theorem h14 : ScanLayer t2 sufficient2 l14 := (ScanLayer.append h14_0 h14_1)

def l13_0 : List ScanRow := [
  r0 1 1 11 1 2,
  r0 1 2 10 3 3,
  r0 2 2 9 4 6,
  r1 2 6 5 0 0,
  r0 3 2 8 8 10,
  r0 3 3 7 6 7,
  r0 3 4 6 10 11,
  r0 3 5 5 7 9,
  r1 3 6 4 12 12,
  r0 4 2 7 9 14,
  r0 4 4 5 11 16,
  r1 4 6 3 0 0,
  r0 5 1 7 13 13,
  r0 5 2 6 18 18,
  r0 5 3 5 14 15,
  r0 5 4 4 20 19,
  r0 5 5 3 15 17,
  r0 5 6 2 22 20,
  r0 6 2 5 19 23,
  r0 6 4 3 21 25,
  r0 6 6 1 23 27,
  r0 7 1 5 24 22,
  r0 7 2 4 28 28,
  r0 7 3 3 25 24]
theorem h13_0 : ScanLayer t2 sufficient2 l13_0 :=
  ScanLayer.of_check h14 h15 (by decide +kernel)

def l13_1 : List ScanRow := [
  r0 7 4 2 30 29,
  r0 7 5 1 26 26,
  r3 8 2 3 29 0,
  r0 8 4 1 31 35,
  r0 9 1 3 32 32,
  r0 9 2 2 35 36,
  r0 9 3 1 33 34,
  r0 10 2 1 36 40,
  r0 11 1 1 37 39,
  r0 12 0 1 38 42,
  r0 13 0 0 40 43]
theorem h13_1 : ScanLayer t2 sufficient2 l13_1 :=
  ScanLayer.of_check h14 h15 (by decide +kernel)

def l13 := l13_0 ++ l13_1
theorem h13 : ScanLayer t2 sufficient2 l13 := (ScanLayer.append h13_0 h13_1)

def l12_0 : List ScanRow := [
  r0 1 1 10 1 2,
  r0 2 1 9 3 3,
  r0 2 2 8 5 6,
  r1 2 3 7 0 0,
  r0 2 4 6 7 7,
  r0 2 5 5 4 5,
  r1 2 6 4 9 0,
  r2 3 1 8 0 0,
  r0 3 3 6 6 9,
  r0 3 5 4 8 11,
  r0 4 1 7 10 8,
  r0 4 2 6 14 14,
  r0 4 3 5 11 10,
  r0 4 4 4 16 15,
  r0 4 5 3 12 12,
  r1 4 6 2 18 0,
  r0 5 1 6 13 16,
  r0 5 3 4 15 19,
  r0 5 5 2 17 21,
  r0 6 1 5 19 17,
  r0 6 2 4 23 25,
  r0 6 3 3 20 20,
  r0 6 4 2 25 26,
  r0 6 5 1 21 22]
theorem h12_0 : ScanLayer t2 sufficient2 l12_0 :=
  ScanLayer.of_check h13 h14 (by decide +kernel)

def l12_1 : List ScanRow := [
  r0 7 1 4 22 27,
  r0 7 3 2 24 29,
  r3 8 1 3 27 28,
  r0 8 2 2 30 33,
  r0 8 3 1 28 30,
  r0 9 1 2 29 34,
  r0 10 1 1 32 35,
  r0 11 1 0 33 38,
  r0 12 0 0 35 39]
theorem h12_1 : ScanLayer t2 sufficient2 l12_1 :=
  ScanLayer.of_check h13 h14 (by decide +kernel)

def l12 := l12_0 ++ l12_1
theorem h12 : ScanLayer t2 sufficient2 l12 := (ScanLayer.append h12_0 h12_1)

def l11_0 : List ScanRow := [
  r0 1 1 9 1 2,
  r0 1 2 8 3 3,
  r0 2 2 7 4 6,
  r0 2 4 5 6 8,
  r1 2 6 3 0 0,
  r0 3 1 7 8 5,
  r0 3 2 6 12 10,
  r0 3 3 5 9 7,
  r0 3 4 4 14 11,
  r0 3 5 3 10 9,
  r1 3 6 2 16 12,
  r0 4 2 5 13 15,
  r0 4 4 3 15 17,
  r1 4 6 1 0 0,
  r0 5 1 5 17 14,
  r0 5 2 4 21 19,
  r0 5 3 3 18 16,
  r0 5 4 2 23 20,
  r0 5 5 1 19 18,
  r0 6 2 3 22 24,
  r0 6 4 1 24 26,
  r0 7 1 3 25 23,
  r0 7 2 2 28 27,
  r0 7 3 1 26 25]
theorem h11_0 : ScanLayer t2 sufficient2 l11_0 :=
  ScanLayer.of_check h12 h13 (by decide +kernel)

def l11_1 : List ScanRow := [
  r0 8 2 1 29 31,
  r0 9 1 1 30 30,
  r0 10 0 1 31 33,
  r0 11 0 0 33 34]
theorem h11_1 : ScanLayer t2 sufficient2 l11_1 :=
  ScanLayer.of_check h12 h13 (by decide +kernel)

def l11 := l11_0 ++ l11_1
theorem h11 : ScanLayer t2 sufficient2 l11 := (ScanLayer.append h11_0 h11_1)

def l10 : List ScanRow := [
  r0 1 1 8 1 2,
  r0 2 1 7 3 3,
  r0 2 2 6 7 9,
  r0 2 3 5 4 5,
  r0 2 4 4 9 10,
  r0 2 5 3 5 7,
  r1 2 6 2 11 0,
  r0 3 1 6 6 11,
  r0 3 3 4 8 13,
  r0 3 5 2 10 15,
  r0 4 1 5 12 12,
  r0 4 2 4 16 18,
  r0 4 3 3 13 14,
  r0 4 4 2 18 19,
  r0 4 5 1 14 16,
  r0 5 1 4 15 20,
  r0 5 3 2 17 22,
  r0 6 1 3 20 21,
  r0 6 2 2 23 26,
  r0 6 3 1 21 23,
  r0 7 1 2 22 27,
  r0 8 1 1 25 28,
  r0 9 1 0 26 31,
  r0 10 0 0 28 32]
theorem h10 : ScanLayer t2 sufficient2 l10 :=
  ScanLayer.of_check h11 h12 (by decide +kernel)

def l9 : List ScanRow := [
  r0 1 1 7 1 2,
  r0 1 2 6 3 3,
  r0 2 2 5 4 8,
  r0 2 4 3 6 10,
  r1 2 6 1 0 0,
  r0 3 1 5 8 7,
  r0 3 2 4 12 12,
  r0 3 3 3 9 9,
  r0 3 4 2 14 13,
  r0 3 5 1 10 11,
  r0 4 2 3 13 17,
  r0 4 4 1 15 19,
  r0 5 1 3 16 16,
  r0 5 2 2 19 20,
  r0 5 3 1 17 18,
  r0 6 2 1 20 24,
  r0 7 1 1 21 23,
  r0 8 0 1 22 26,
  r0 9 0 0 24 27]
theorem h9 : ScanLayer t2 sufficient2 l9 :=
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
theorem h8 : ScanLayer t2 sufficient2 l8 :=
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
theorem h7 : ScanLayer t2 sufficient2 l7 :=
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
theorem h6 : ScanLayer t2 sufficient2 l6 :=
  ScanLayer.of_check h7 h8 (by decide +kernel)

def l5 : List ScanRow := [
  r0 1 1 3 1 2,
  r0 1 2 2 3 3,
  r0 2 2 1 4 7,
  r0 3 1 1 5 6,
  r0 4 0 1 6 9,
  r0 5 0 0 8 10]
theorem h5 : ScanLayer t2 sufficient2 l5 :=
  ScanLayer.of_check h6 h7 (by decide +kernel)

def l4 : List ScanRow := [
  r0 1 1 2 1 2,
  r0 2 1 1 3 3,
  r0 3 1 0 4 6,
  r0 4 0 0 6 7]
theorem h4 : ScanLayer t2 sufficient2 l4 :=
  ScanLayer.of_check h5 h6 (by decide +kernel)

def l3 : List ScanRow := [
  r0 1 1 1 1 2,
  r0 2 0 1 2 4,
  r0 3 0 0 4 5]
theorem h3 : ScanLayer t2 sufficient2 l3 :=
  ScanLayer.of_check h4 h5 (by decide +kernel)

def l2 : List ScanRow := [
  r0 1 1 0 1 2,
  r0 2 0 0 3 3]
theorem h2 : ScanLayer t2 sufficient2 l2 :=
  ScanLayer.of_check h3 h4 (by decide +kernel)

def l1 : List ScanRow := [
  r0 1 0 0 2 2]
theorem h1 : ScanLayer t2 sufficient2 l1 :=
  ScanLayer.of_check h2 h3 (by decide +kernel)

def l0 : List ScanRow := [
  r0 0 0 0 1 1]
theorem h0 : ScanLayer t2 sufficient2 l0 :=
  ScanLayer.of_check h1 h2 (by decide +kernel)

end Cert2

theorem dead2 : Dead t2 sufficient2 State.start :=
  (Cert2.h0.target (k := 1) (s := (Cert2.r0 0 0 0 1 1).state) rfl).weaken (by decide +kernel)

end Audit592.Codes.Binary
#print axioms Audit592.Codes.Binary.dead2
