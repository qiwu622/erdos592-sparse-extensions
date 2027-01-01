import CodePatterns

/-! 由 scripts/emit_binary_lean.py 从 experiments/binary.json 生成。 -/
namespace Audit592.Codes.Binary
open Actor

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def t1 : Template := ⟨10, [1, 2, 1, 1, 1, 1, 2, 1, 3, 1, 2, 1, 1, 1, 1, 2, 1], [(2,4),(6,2),(6,4),(7,5),(9,5),(9,7),(11,13),(11,15),(13,15),(14,16),(14,18),(18,16)]⟩
def core1 : List Comparison := [(2,4),(6,2),(6,4),(9,5),(9,7),(11,13),(11,15),(14,16),(14,18),(18,16)]
def minima1 : List (List Comparison) := [
  [(2,4),(6,2),(9,5),(11,13),(11,15),(14,18),(18,16)],
  [(2,4),(6,2),(7,5),(9,7),(11,13),(11,15),(14,18),(18,16)],
  [(2,4),(6,2),(9,5),(11,13),(13,15),(14,18),(18,16)],
  [(2,4),(6,2),(7,5),(9,7),(11,13),(13,15),(14,18),(18,16)]]

def p1_1 : Plan := ⟨
  (.fork 3 (.fork 2 (.fork 1 (.fork 1 .leaf (.fork 1 .leaf .leaf)) .leaf) .leaf) (.fork 3 (.fork 2 (.fork 1 (.fork 1 .leaf (.fork 1 .leaf .leaf)) .leaf) .leaf) (.fork 2 .leaf (.fork 2 .leaf (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf))))))))),
  (.fork 3 (.fork 2 .leaf (.fork 2 (.fork 1 (.fork 1 (.fork 1 .leaf .leaf) .leaf) (.fork 1 (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf)))) .leaf)) .leaf)) (.fork 2 .leaf (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf))))),
  (.fork 2 .leaf (.fork 2 (.fork 1 (.fork 1 (.fork 1 .leaf .leaf) .leaf) (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf)))) (.fork 2 (.fork 1 (.fork 1 (.fork 1 .leaf .leaf) .leaf) (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf)))) .leaf))),
  [A,B,A,B,A,B,A,B,A,B,A,C,A,C,A,C,A,C,A,C,A,C,A,B,A,B,A,B,A,C,A,C,A,C,B,C,B,C,B,C,A,B,C,B,C,B,C,B,C,B,C,B,A]⟩
def r1_1 : List Comparison := [(2,4),(6,2),(6,4),(7,5),(9,5),(9,7),(11,13),(11,15),(13,15),(14,16),(14,18)]
theorem v1_1 : p1_1.verify t1 r1_1 = true := by decide +kernel
theorem exact1_1 (lo : Nat) : Exact t1 r1_1 lo := Plan.realize v1_1 lo

def p1_2 : Plan := ⟨
  (.fork 3 (.fork 2 (.fork 1 (.fork 1 .leaf (.fork 1 .leaf .leaf)) .leaf) .leaf) (.fork 3 (.fork 2 (.fork 1 (.fork 1 .leaf (.fork 1 .leaf .leaf)) .leaf) .leaf) (.fork 2 .leaf (.fork 2 .leaf (.fork 1 .leaf (.fork 1 (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf))) .leaf)))))),
  (.fork 3 (.fork 2 .leaf (.fork 2 (.fork 1 (.fork 1 (.fork 1 .leaf .leaf) .leaf) (.fork 1 (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf)))) .leaf)) .leaf)) (.fork 2 .leaf (.fork 1 .leaf (.fork 1 (.fork 1 .leaf .leaf) .leaf)))),
  (.fork 2 .leaf (.fork 2 (.fork 1 (.fork 1 (.fork 1 .leaf .leaf) .leaf) (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf)))) (.fork 2 (.fork 1 (.fork 1 (.fork 1 .leaf .leaf) .leaf) (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf)))) .leaf))),
  [A,B,A,B,A,B,A,B,A,B,A,C,A,C,A,C,A,C,A,C,A,C,A,B,A,B,A,B,A,C,A,C,A,C,B,C,B,C,B,C,A,B,C,B,C,B,C,B,C,B,C,B,A]⟩
def r1_2 : List Comparison := [(2,4),(6,2),(6,4),(7,5),(9,5),(9,7),(11,13),(11,15),(13,15),(14,16),(18,16)]
theorem v1_2 : p1_2.verify t1 r1_2 = true := by decide +kernel
theorem exact1_2 (lo : Nat) : Exact t1 r1_2 lo := Plan.realize v1_2 lo

def p1_3 : Plan := ⟨
  (.fork 3 (.fork 2 (.fork 1 (.fork 1 .leaf (.fork 1 .leaf .leaf)) .leaf) .leaf) (.fork 3 (.fork 2 (.fork 1 (.fork 1 .leaf (.fork 1 .leaf .leaf)) .leaf) .leaf) (.fork 2 .leaf (.fork 2 .leaf (.fork 1 .leaf (.fork 1 .leaf (.fork 1 (.fork 1 .leaf (.fork 1 .leaf .leaf)) .leaf))))))),
  (.fork 3 (.fork 2 .leaf (.fork 2 (.fork 1 (.fork 1 (.fork 1 .leaf .leaf) .leaf) (.fork 1 (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf))) .leaf)) .leaf)) (.fork 2 .leaf (.fork 1 .leaf (.fork 1 (.fork 1 .leaf .leaf) .leaf)))),
  (.fork 2 .leaf (.fork 2 (.fork 1 (.fork 1 (.fork 1 .leaf .leaf) .leaf) (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf)))) (.fork 2 (.fork 1 (.fork 1 (.fork 1 .leaf .leaf) .leaf) (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf)))) .leaf))),
  [A,B,A,B,A,B,A,B,A,B,A,C,A,C,A,C,A,C,A,C,A,C,A,B,A,B,A,C,A,C,A,C,B,C,B,C,A,B,A,C,B,C,B,C,B,C,B,C,B,C,B,A]⟩
def r1_3 : List Comparison := [(2,4),(6,2),(6,4),(7,5),(9,5),(9,7),(11,13),(14,16),(14,18),(18,16)]
theorem v1_3 : p1_3.verify t1 r1_3 = true := by decide +kernel
theorem exact1_3 (lo : Nat) : Exact t1 r1_3 lo := Plan.realize v1_3 lo

def p1_4 : Plan := ⟨
  (.fork 3 (.fork 2 (.fork 1 (.fork 1 .leaf (.fork 1 .leaf .leaf)) .leaf) .leaf) (.fork 3 (.fork 2 (.fork 1 (.fork 1 .leaf (.fork 1 .leaf .leaf)) .leaf) .leaf) (.fork 2 .leaf (.fork 2 .leaf (.fork 1 .leaf (.fork 1 (.fork 1 .leaf .leaf) (.fork 1 (.fork 1 .leaf .leaf) .leaf))))))),
  (.fork 3 (.fork 2 .leaf (.fork 2 (.fork 1 (.fork 1 (.fork 1 .leaf .leaf) .leaf) (.fork 1 (.fork 1 .leaf (.fork 1 .leaf .leaf)) (.fork 1 .leaf .leaf))) .leaf)) (.fork 2 .leaf (.fork 1 .leaf (.fork 1 (.fork 1 .leaf .leaf) .leaf)))),
  (.fork 2 .leaf (.fork 2 (.fork 1 (.fork 1 (.fork 1 .leaf .leaf) .leaf) (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf)))) (.fork 2 (.fork 1 (.fork 1 (.fork 1 .leaf .leaf) .leaf) (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf)))) .leaf))),
  [A,B,A,B,A,B,A,B,A,B,A,C,A,C,A,C,A,C,A,C,A,C,A,B,A,C,A,C,A,C,B,C,B,C,A,B,A,B,A,C,B,C,B,C,B,C,B,C,B,C,B,A]⟩
def r1_4 : List Comparison := [(2,4),(6,2),(6,4),(7,5),(9,5),(9,7),(11,15),(13,15),(14,16),(14,18),(18,16)]
theorem v1_4 : p1_4.verify t1 r1_4 = true := by decide +kernel
theorem exact1_4 (lo : Nat) : Exact t1 r1_4 lo := Plan.realize v1_4 lo

def p1_5 : Plan := ⟨
  (.fork 3 (.fork 2 (.fork 1 (.fork 1 (.fork 1 .leaf (.fork 1 .leaf .leaf)) (.fork 1 .leaf .leaf)) .leaf) .leaf) (.fork 3 (.fork 2 .leaf (.fork 1 .leaf (.fork 1 (.fork 1 .leaf .leaf) .leaf))) (.fork 2 .leaf (.fork 1 .leaf (.fork 1 (.fork 1 .leaf .leaf) .leaf))))),
  (.fork 3 (.fork 2 (.fork 1 (.fork 1 .leaf (.fork 1 .leaf .leaf)) .leaf) .leaf) (.fork 2 .leaf (.fork 2 .leaf (.fork 2 (.fork 1 (.fork 1 .leaf .leaf) (.fork 1 .leaf (.fork 1 (.fork 1 .leaf .leaf) (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf)))))) .leaf)))),
  (.fork 2 .leaf (.fork 2 (.fork 1 (.fork 1 .leaf .leaf) (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf))))) (.fork 2 (.fork 1 (.fork 1 .leaf .leaf) (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf))))) .leaf))),
  [A,B,C,B,C,B,C,B,C,B,C,B,C,B,A,B,A,B,A,B,C,B,C,B,C,A,C,A,C,A,C,B,A,C,A,C,A,C,A,C,A,C,A,B,A,B,A,B,A,B,A,B,A]⟩
def r1_5 : List Comparison := [(2,4),(6,2),(6,4),(7,5),(11,13),(11,15),(13,15),(14,16),(14,18),(18,16)]
theorem v1_5 : p1_5.verify t1 r1_5 = true := by decide +kernel
theorem exact1_5 (lo : Nat) : Exact t1 r1_5 lo := Plan.realize v1_5 lo

def p1_6 : Plan := ⟨
  (.fork 3 (.fork 2 (.fork 1 (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf))) .leaf) .leaf) (.fork 3 (.fork 2 .leaf (.fork 1 .leaf (.fork 1 (.fork 1 .leaf .leaf) .leaf))) (.fork 2 .leaf (.fork 1 .leaf (.fork 1 (.fork 1 .leaf .leaf) .leaf))))),
  (.fork 3 (.fork 2 (.fork 1 (.fork 1 .leaf (.fork 1 .leaf .leaf)) .leaf) .leaf) (.fork 2 .leaf (.fork 2 .leaf (.fork 2 (.fork 1 .leaf (.fork 1 .leaf (.fork 1 (.fork 1 .leaf (.fork 1 .leaf .leaf)) (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf)))))) .leaf)))),
  (.fork 2 .leaf (.fork 2 (.fork 1 .leaf (.fork 1 (.fork 1 .leaf .leaf) (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf))))) (.fork 2 (.fork 1 .leaf (.fork 1 (.fork 1 .leaf .leaf) (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf))))) .leaf))),
  [A,B,C,B,C,B,C,B,C,B,C,B,C,B,A,B,A,B,C,B,C,B,C,A,C,A,C,B,A,B,C,A,C,A,C,A,C,A,C,A,C,A,B,A,B,A,B,A,B,A,B,A]⟩
def r1_6 : List Comparison := [(2,4),(6,2),(6,4),(9,7),(11,13),(11,15),(13,15),(14,16),(14,18),(18,16)]
theorem v1_6 : p1_6.verify t1 r1_6 = true := by decide +kernel
theorem exact1_6 (lo : Nat) : Exact t1 r1_6 lo := Plan.realize v1_6 lo

def p1_7 : Plan := ⟨
  (.fork 3 (.fork 2 (.fork 1 .leaf (.fork 1 (.fork 1 .leaf .leaf) .leaf)) .leaf) (.fork 3 (.fork 2 (.fork 1 .leaf (.fork 1 (.fork 1 .leaf .leaf) .leaf)) .leaf) (.fork 2 .leaf (.fork 2 .leaf (.fork 1 .leaf (.fork 1 .leaf (.fork 1 (.fork 1 .leaf (.fork 1 .leaf .leaf)) .leaf))))))),
  (.fork 3 (.fork 2 .leaf (.fork 2 (.fork 1 (.fork 1 (.fork 1 .leaf .leaf) .leaf) (.fork 1 .leaf (.fork 1 .leaf (.fork 1 (.fork 1 .leaf .leaf) .leaf)))) .leaf)) (.fork 2 .leaf (.fork 1 .leaf (.fork 1 (.fork 1 .leaf .leaf) .leaf)))),
  (.fork 2 .leaf (.fork 2 (.fork 1 (.fork 1 (.fork 1 .leaf .leaf) .leaf) (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf)))) (.fork 2 (.fork 1 (.fork 1 (.fork 1 .leaf .leaf) .leaf) (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf)))) .leaf))),
  [A,B,A,B,A,B,A,B,A,B,A,C,A,C,A,C,A,C,A,C,A,C,A,B,A,B,A,C,A,C,A,C,B,C,B,C,A,B,A,C,B,C,B,C,B,C,B,C,B,C,B,A]⟩
def r1_7 : List Comparison := [(2,4),(6,4),(7,5),(9,5),(9,7),(11,13),(11,15),(13,15),(14,16),(14,18),(18,16)]
theorem v1_7 : p1_7.verify t1 r1_7 = true := by decide +kernel
theorem exact1_7 (lo : Nat) : Exact t1 r1_7 lo := Plan.realize v1_7 lo

def p1_8 : Plan := ⟨
  (.fork 3 (.fork 2 (.fork 1 (.fork 1 (.fork 1 .leaf (.fork 1 .leaf .leaf)) .leaf) .leaf) .leaf) (.fork 3 (.fork 2 .leaf (.fork 1 .leaf (.fork 1 (.fork 1 .leaf .leaf) .leaf))) (.fork 2 .leaf (.fork 1 .leaf (.fork 1 (.fork 1 .leaf .leaf) .leaf))))),
  (.fork 3 (.fork 2 (.fork 1 (.fork 1 .leaf (.fork 1 .leaf .leaf)) .leaf) .leaf) (.fork 2 .leaf (.fork 2 .leaf (.fork 2 (.fork 1 .leaf (.fork 1 (.fork 1 .leaf (.fork 1 (.fork 1 .leaf .leaf) .leaf)) (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf))))) .leaf)))),
  (.fork 2 .leaf (.fork 2 (.fork 1 (.fork 1 (.fork 1 .leaf .leaf) .leaf) (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf)))) (.fork 2 (.fork 1 (.fork 1 (.fork 1 .leaf .leaf) .leaf) (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf)))) .leaf))),
  [A,B,C,B,C,B,C,B,C,B,C,B,C,B,A,B,C,B,C,B,C,A,C,A,C,B,A,B,A,B,C,A,C,A,C,A,C,A,C,A,C,A,B,A,B,A,B,A,B,A,B,A]⟩
def r1_8 : List Comparison := [(6,2),(6,4),(7,5),(9,5),(9,7),(11,13),(11,15),(13,15),(14,16),(14,18),(18,16)]
theorem v1_8 : p1_8.verify t1 r1_8 = true := by decide +kernel
theorem exact1_8 (lo : Nat) : Exact t1 r1_8 lo := Plan.realize v1_8 lo

def maxima1 : List (List Comparison) := [r1_1,r1_2,r1_3,r1_4,r1_5,r1_6,r1_7,r1_8]
theorem attain1 (lo : Nat) : ∀ x ∈ maxima1, Exact t1 x lo := by
  simp only [maxima1, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const]
  exact ⟨exact1_1 lo, exact1_2 lo, exact1_3 lo, exact1_4 lo, exact1_5 lo, exact1_6 lo, exact1_7 lo, exact1_8 lo, trivial⟩

def t2 : Template := ⟨9, [1, 2, 1, 2, 2, 1, 3, 2, 3, 1, 2, 2, 1, 2, 1], [(5,3),(9,3),(9,5),(9,13),(9,15),(13,15)]⟩
def core2 : List Comparison := [(5,3),(9,3),(9,5),(9,13),(9,15),(13,15)]
def minima2 : List (List Comparison) := [
  [(5,3),(9,3),(9,13),(13,15)],
  [(5,3),(9,5),(9,13),(13,15)]]

def p2_1 : Plan := ⟨
  (.fork 3 (.fork 2 (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf))) .leaf) (.fork 3 .leaf (.fork 3 (.fork 2 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf))) (.fork 3 .leaf (.fork 2 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf))))))),
  (.fork 3 (.fork 2 (.fork 1 .leaf (.fork 1 .leaf .leaf)) .leaf) (.fork 3 .leaf (.fork 2 .leaf (.fork 2 (.fork 2 (.fork 2 .leaf .leaf) (.fork 1 .leaf (.fork 1 .leaf .leaf))) (.fork 2 (.fork 1 .leaf .leaf) (.fork 2 .leaf .leaf)))))),
  (.fork 2 (.fork 2 (.fork 2 .leaf .leaf) (.fork 1 .leaf .leaf)) (.fork 2 (.fork 2 (.fork 2 (.fork 1 .leaf .leaf) (.fork 2 .leaf .leaf)) (.fork 1 .leaf .leaf)) (.fork 2 (.fork 1 .leaf .leaf) (.fork 2 .leaf .leaf)))),
  [A,B,C,B,C,B,C,B,C,B,C,B,C,B,A,B,A,B,C,B,C,A,C,A,C,B,A,C,A,C,A,C,A,C,A,C,A,B,A,B,A,B,A,B,A,B,A]⟩
def r2_1 : List Comparison := [(5,3),(9,3),(9,5),(9,13),(9,15)]
theorem v2_1 : p2_1.verify t2 r2_1 = true := by decide +kernel
theorem exact2_1 (lo : Nat) : Exact t2 r2_1 lo := Plan.realize v2_1 lo

def p2_2 : Plan := ⟨
  (.fork 3 (.fork 2 (.fork 1 .leaf (.fork 1 .leaf .leaf)) .leaf) (.fork 3 (.fork 2 (.fork 1 .leaf (.fork 1 .leaf .leaf)) .leaf) (.fork 3 .leaf (.fork 2 .leaf (.fork 2 .leaf (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf)))))))),
  (.fork 3 (.fork 2 (.fork 2 (.fork 2 .leaf .leaf) (.fork 1 .leaf .leaf)) (.fork 2 (.fork 1 .leaf (.fork 1 .leaf .leaf)) (.fork 2 .leaf .leaf))) (.fork 3 .leaf (.fork 2 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf))))),
  (.fork 2 (.fork 2 (.fork 2 .leaf (.fork 2 (.fork 2 (.fork 2 .leaf .leaf) (.fork 1 .leaf .leaf)) (.fork 1 .leaf .leaf))) (.fork 2 .leaf (.fork 1 .leaf .leaf))) (.fork 2 (.fork 1 .leaf .leaf) (.fork 2 .leaf .leaf))),
  [A,B,A,B,A,B,A,B,A,B,C,B,C,A,C,A,C,A,C,A,C,A,C,A,B,A,C,A,C,B,C,A,B,A,B,C,B,C,B,C,B,C,B,C,B,A]⟩
def r2_2 : List Comparison := [(5,3),(9,3),(9,5),(9,15),(13,15)]
theorem v2_2 : p2_2.verify t2 r2_2 = true := by decide +kernel
theorem exact2_2 (lo : Nat) : Exact t2 r2_2 lo := Plan.realize v2_2 lo

def p2_3 : Plan := ⟨
  (.fork 3 (.fork 2 (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf))) .leaf) (.fork 3 .leaf (.fork 3 (.fork 2 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf))) (.fork 2 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf)))))),
  (.fork 3 (.fork 2 (.fork 1 .leaf (.fork 1 .leaf .leaf)) .leaf) (.fork 3 .leaf (.fork 2 .leaf (.fork 2 (.fork 2 .leaf .leaf) (.fork 2 (.fork 1 .leaf (.fork 1 .leaf .leaf)) (.fork 2 (.fork 1 .leaf .leaf) (.fork 2 .leaf .leaf))))))),
  (.fork 2 (.fork 2 .leaf .leaf) (.fork 2 (.fork 1 .leaf .leaf) (.fork 2 (.fork 2 (.fork 1 .leaf .leaf) .leaf) (.fork 2 (.fork 1 .leaf .leaf) (.fork 2 (.fork 1 .leaf .leaf) (.fork 2 .leaf .leaf)))))),
  [A,B,C,B,C,B,C,B,C,B,C,B,C,B,A,B,A,B,C,A,C,A,C,B,A,C,A,C,A,C,A,C,A,B,C,B,A,B,A,B,A,B,A,B,A]⟩
def r2_3 : List Comparison := [(5,3),(9,13),(9,15),(13,15)]
theorem v2_3 : p2_3.verify t2 r2_3 = true := by decide +kernel
theorem exact2_3 (lo : Nat) : Exact t2 r2_3 lo := Plan.realize v2_3 lo

def p2_4 : Plan := ⟨
  (.fork 3 (.fork 2 (.fork 1 .leaf (.fork 1 .leaf .leaf)) .leaf) (.fork 3 (.fork 2 (.fork 1 .leaf (.fork 1 .leaf .leaf)) .leaf) (.fork 3 .leaf (.fork 2 .leaf (.fork 2 .leaf (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf)))))))),
  (.fork 3 (.fork 2 (.fork 2 .leaf (.fork 2 .leaf (.fork 1 .leaf .leaf))) (.fork 2 (.fork 1 .leaf (.fork 1 .leaf .leaf)) (.fork 2 .leaf .leaf))) (.fork 3 .leaf (.fork 2 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf))))),
  (.fork 2 (.fork 2 .leaf (.fork 2 (.fork 2 .leaf (.fork 2 .leaf (.fork 1 .leaf .leaf))) (.fork 2 (.fork 1 .leaf .leaf) (.fork 2 .leaf (.fork 1 .leaf .leaf))))) (.fork 2 (.fork 1 .leaf .leaf) (.fork 2 .leaf .leaf))),
  [A,B,A,B,A,B,A,B,A,B,C,B,C,A,C,A,C,A,C,A,C,A,C,A,B,A,C,A,C,B,C,A,B,A,B,C,B,C,B,C,B,C,B,C,B,A]⟩
def r2_4 : List Comparison := [(9,3),(9,5),(9,13),(9,15),(13,15)]
theorem v2_4 : p2_4.verify t2 r2_4 = true := by decide +kernel
theorem exact2_4 (lo : Nat) : Exact t2 r2_4 lo := Plan.realize v2_4 lo

def maxima2 : List (List Comparison) := [r2_1,r2_2,r2_3,r2_4]
theorem attain2 (lo : Nat) : ∀ x ∈ maxima2, Exact t2 x lo := by
  simp only [maxima2, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const]
  exact ⟨exact2_1 lo, exact2_2 lo, exact2_3 lo, exact2_4 lo, trivial⟩

def t3 : Template := ⟨16, [1, 1, 1, 2, 3, 2, 1, 2, 3, 2, 3, 2, 2, 3, 1, 3, 1, 2, 2, 1, 3, 2, 3, 1, 3, 2, 1, 1, 1], [(6,12),(6,22),(6,24),(6,26),(10,6),(10,12),(10,22),(10,24),(10,26),(12,22),(12,24),(12,26),(17,15),(24,22),(26,22),(26,24)]⟩
def core3 : List Comparison := [(6,12),(6,22),(6,24),(6,26),(10,6),(10,12),(10,22),(10,24),(10,26),(12,22),(12,24),(12,26),(17,15),(26,22),(26,24)]
def minima3 : List (List Comparison) := [
  [(6,12),(10,6),(12,26),(17,15),(26,22)],
  [(10,6),(10,12),(12,26),(17,15),(26,22)],
  [(6,12),(10,6),(12,26),(17,15),(24,22),(26,24)],
  [(10,6),(10,12),(12,26),(17,15),(24,22),(26,24)]]

def p3_1 : Plan := ⟨
  (.fork 3 (.fork 3 (.fork 1 .leaf (.fork 1 .leaf .leaf)) (.fork 1 .leaf .leaf)) (.fork 3 .leaf (.fork 3 (.fork 3 (.fork 2 .leaf (.fork 2 (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf))) .leaf)) (.fork 3 .leaf (.fork 1 .leaf .leaf))) (.fork 3 .leaf (.fork 3 (.fork 3 (.fork 2 .leaf (.fork 2 (.fork 1 .leaf (.fork 1 .leaf .leaf)) .leaf)) .leaf) (.fork 3 .leaf (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf))))))))),
  (.fork 3 (.fork 3 (.fork 2 (.fork 1 .leaf .leaf) (.fork 2 .leaf (.fork 2 .leaf (.fork 2 .leaf (.fork 2 .leaf .leaf))))) .leaf) (.fork 3 (.fork 3 (.fork 1 .leaf (.fork 1 .leaf .leaf)) (.fork 1 .leaf .leaf)) (.fork 3 .leaf (.fork 3 (.fork 3 (.fork 2 .leaf (.fork 2 (.fork 1 .leaf .leaf) (.fork 2 (.fork 1 .leaf (.fork 1 .leaf .leaf)) (.fork 1 .leaf .leaf)))) .leaf) (.fork 3 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf))))))),
  (.fork 3 (.fork 3 (.fork 2 (.fork 1 .leaf .leaf) (.fork 2 .leaf (.fork 2 .leaf (.fork 2 .leaf (.fork 2 .leaf (.fork 2 (.fork 1 .leaf .leaf) (.fork 2 .leaf (.fork 2 .leaf (.fork 2 .leaf (.fork 2 .leaf .leaf)))))))))) (.fork 3 .leaf .leaf)) (.fork 2 .leaf (.fork 2 .leaf (.fork 2 (.fork 1 .leaf .leaf) (.fork 2 (.fork 1 .leaf .leaf) (.fork 2 (.fork 1 .leaf (.fork 1 .leaf .leaf)) (.fork 2 (.fork 1 .leaf .leaf) (.fork 1 .leaf .leaf)))))))),
  [A,B,A,B,A,B,A,B,A,B,A,B,A,B,A,B,A,B,C,B,C,B,C,B,C,B,C,B,C,B,C,A,C,A,C,B,A,B,A,B,A,C,A,C,A,C,A,C,A,C,A,C,B,C,B,C,A,C,A,C,A,C,A,C,A,C,A,C,B,C,A,B,A,B,C,B,C,B,C,B,C,B,C,B,A]⟩
def r3_1 : List Comparison := [(6,12),(6,22),(6,24),(6,26),(10,6),(10,12),(10,22),(10,24),(10,26),(12,22),(12,24),(12,26),(17,15),(24,22)]
theorem v3_1 : p3_1.verify t3 r3_1 = true := by decide +kernel
theorem exact3_1 (lo : Nat) : Exact t3 r3_1 lo := Plan.realize v3_1 lo

def p3_2 : Plan := ⟨
  (.fork 3 (.fork 3 (.fork 1 .leaf (.fork 1 .leaf .leaf)) (.fork 1 .leaf .leaf)) (.fork 3 .leaf (.fork 3 (.fork 3 (.fork 2 .leaf (.fork 2 (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf)))) .leaf)) (.fork 1 .leaf .leaf)) (.fork 3 .leaf (.fork 3 (.fork 3 .leaf (.fork 2 .leaf (.fork 2 (.fork 1 .leaf (.fork 1 .leaf .leaf)) .leaf))) (.fork 3 (.fork 3 .leaf .leaf) (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf))))))))),
  (.fork 3 (.fork 3 (.fork 2 (.fork 1 .leaf .leaf) (.fork 2 .leaf (.fork 2 .leaf (.fork 2 .leaf (.fork 2 .leaf .leaf))))) (.fork 3 (.fork 1 .leaf (.fork 1 .leaf .leaf)) (.fork 1 .leaf .leaf))) (.fork 3 .leaf (.fork 3 (.fork 2 .leaf (.fork 2 (.fork 1 .leaf .leaf) (.fork 2 (.fork 1 .leaf (.fork 1 .leaf .leaf)) (.fork 1 .leaf .leaf)))) (.fork 3 (.fork 3 .leaf .leaf) (.fork 1 .leaf (.fork 1 .leaf .leaf)))))),
  (.fork 3 (.fork 3 (.fork 2 (.fork 1 .leaf .leaf) (.fork 2 (.fork 1 .leaf .leaf) (.fork 2 .leaf (.fork 2 .leaf (.fork 2 .leaf (.fork 2 .leaf (.fork 2 .leaf (.fork 2 .leaf (.fork 2 .leaf .leaf))))))))) (.fork 3 .leaf .leaf)) (.fork 2 .leaf (.fork 2 .leaf (.fork 2 (.fork 1 .leaf .leaf) (.fork 2 (.fork 1 .leaf .leaf) (.fork 2 (.fork 1 .leaf (.fork 1 .leaf .leaf)) (.fork 2 (.fork 1 .leaf .leaf) (.fork 1 .leaf .leaf)))))))),
  [A,B,A,B,A,B,A,B,A,B,A,B,A,B,A,B,A,C,A,C,A,C,B,C,B,C,B,C,B,C,B,C,B,A,B,A,B,A,C,A,C,A,C,A,B,A,C,A,C,A,C,B,C,B,C,A,C,A,C,A,C,A,C,A,C,A,C,B,C,A,B,A,B,C,B,C,B,C,B,C,B,C,B,A]⟩
def r3_2 : List Comparison := [(6,12),(6,22),(6,24),(6,26),(10,6),(10,12),(10,22),(10,24),(10,26),(12,22),(12,24),(12,26),(17,15),(26,24)]
theorem v3_2 : p3_2.verify t3 r3_2 = true := by decide +kernel
theorem exact3_2 (lo : Nat) : Exact t3 r3_2 lo := Plan.realize v3_2 lo

def p3_3 : Plan := ⟨
  (.fork 3 (.fork 3 (.fork 1 .leaf (.fork 1 .leaf .leaf)) (.fork 1 .leaf .leaf)) (.fork 3 .leaf (.fork 3 (.fork 3 (.fork 3 (.fork 3 (.fork 2 .leaf (.fork 2 (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf))) .leaf)) (.fork 1 .leaf .leaf)) (.fork 3 .leaf (.fork 3 (.fork 3 (.fork 3 (.fork 2 .leaf (.fork 2 (.fork 1 .leaf (.fork 1 .leaf .leaf)) .leaf)) .leaf) .leaf) (.fork 3 (.fork 1 .leaf (.fork 1 .leaf .leaf)) .leaf)))) .leaf) (.fork 1 .leaf (.fork 1 .leaf .leaf))))),
  (.fork 3 (.fork 2 (.fork 1 .leaf .leaf) (.fork 2 .leaf (.fork 2 .leaf (.fork 2 .leaf (.fork 2 .leaf .leaf))))) (.fork 3 (.fork 3 (.fork 1 .leaf (.fork 1 .leaf .leaf)) (.fork 1 .leaf .leaf)) (.fork 3 .leaf (.fork 3 (.fork 3 (.fork 3 (.fork 2 .leaf (.fork 2 (.fork 1 .leaf (.fork 1 .leaf .leaf)) .leaf)) .leaf) .leaf) (.fork 2 .leaf (.fork 2 (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf))) (.fork 2 (.fork 1 .leaf .leaf) (.fork 1 .leaf .leaf)))))))),
  (.fork 3 (.fork 2 (.fork 1 .leaf .leaf) (.fork 2 .leaf (.fork 2 .leaf (.fork 2 .leaf (.fork 2 .leaf .leaf))))) (.fork 3 .leaf (.fork 3 (.fork 2 .leaf (.fork 2 (.fork 1 .leaf .leaf) (.fork 2 (.fork 1 .leaf (.fork 1 .leaf .leaf)) (.fork 2 (.fork 1 .leaf .leaf) (.fork 2 .leaf (.fork 2 .leaf (.fork 2 .leaf .leaf))))))) (.fork 3 .leaf (.fork 2 .leaf (.fork 2 (.fork 1 .leaf .leaf) (.fork 2 (.fork 1 .leaf .leaf) (.fork 1 .leaf .leaf)))))))),
  [A,B,A,B,A,B,A,B,A,B,A,B,A,B,A,B,C,B,C,B,C,B,C,B,C,B,C,B,C,B,C,B,C,B,C,B,C,B,C,B,C,A,C,A,B,A,B,C,B,C,B,A,B,A,C,A,C,A,C,A,C,A,C,A,C,A,C,A,C,A,C,A,C,A,C,A,C,A,C,A,B,A,B,A,B,A,B,A,B,A]⟩
def r3_3 : List Comparison := [(6,12),(6,22),(6,24),(6,26),(10,6),(10,12),(10,22),(10,24),(10,26),(12,22),(12,24),(12,26),(24,22),(26,22),(26,24)]
theorem v3_3 : p3_3.verify t3 r3_3 = true := by decide +kernel
theorem exact3_3 (lo : Nat) : Exact t3 r3_3 lo := Plan.realize v3_3 lo

def p3_4 : Plan := ⟨
  (.fork 3 (.fork 3 (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf))) (.fork 3 (.fork 1 .leaf .leaf) (.fork 1 .leaf .leaf))) (.fork 3 .leaf (.fork 3 (.fork 3 (.fork 3 (.fork 2 .leaf (.fork 2 (.fork 1 .leaf (.fork 1 .leaf .leaf)) .leaf)) (.fork 3 .leaf .leaf)) (.fork 3 (.fork 3 (.fork 2 .leaf (.fork 2 (.fork 1 .leaf (.fork 1 .leaf .leaf)) .leaf)) .leaf) .leaf)) (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf)))))),
  (.fork 3 (.fork 3 (.fork 1 .leaf (.fork 1 .leaf .leaf)) (.fork 1 .leaf .leaf)) (.fork 3 (.fork 3 (.fork 2 (.fork 1 .leaf .leaf) (.fork 2 .leaf (.fork 2 .leaf (.fork 2 .leaf (.fork 2 .leaf .leaf))))) .leaf) (.fork 3 (.fork 3 (.fork 3 (.fork 2 .leaf (.fork 2 (.fork 1 .leaf .leaf) (.fork 2 (.fork 1 .leaf (.fork 1 .leaf .leaf)) (.fork 1 .leaf .leaf)))) .leaf) .leaf) (.fork 1 .leaf (.fork 1 .leaf .leaf))))),
  (.fork 3 (.fork 3 (.fork 2 (.fork 1 .leaf .leaf) (.fork 2 .leaf (.fork 2 .leaf (.fork 2 (.fork 1 .leaf .leaf) (.fork 2 .leaf (.fork 2 .leaf (.fork 2 .leaf (.fork 2 .leaf .leaf)))))))) (.fork 3 .leaf .leaf)) (.fork 2 .leaf (.fork 2 .leaf (.fork 2 (.fork 1 .leaf .leaf) (.fork 2 (.fork 1 .leaf .leaf) (.fork 2 (.fork 1 .leaf (.fork 1 .leaf .leaf)) (.fork 2 (.fork 1 .leaf .leaf) (.fork 1 .leaf .leaf)))))))),
  [A,B,C,B,C,B,C,B,C,B,C,B,A,B,A,B,C,A,C,A,C,A,C,A,B,A,B,A,B,A,B,A,B,A,B,A,B,A,B,A,C,A,B,A,C,A,C,A,C,B,C,B,C,A,C,A,C,A,C,A,C,A,C,A,C,B,C,A,B,A,B,C,B,C,B,C,B,C,B,C,B,A]⟩
def r3_4 : List Comparison := [(6,12),(6,22),(6,24),(6,26),(10,6),(10,12),(10,22),(10,24),(10,26),(12,22),(12,24),(17,15),(24,22),(26,22),(26,24)]
theorem v3_4 : p3_4.verify t3 r3_4 = true := by decide +kernel
theorem exact3_4 (lo : Nat) : Exact t3 r3_4 lo := Plan.realize v3_4 lo

def p3_5 : Plan := ⟨
  (.fork 3 (.fork 3 (.fork 3 (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf))) (.fork 1 .leaf .leaf)) (.fork 3 .leaf (.fork 1 .leaf .leaf))) (.fork 3 .leaf (.fork 3 (.fork 3 (.fork 3 (.fork 3 (.fork 3 (.fork 2 .leaf (.fork 2 .leaf (.fork 2 (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf))) .leaf))) .leaf) .leaf) (.fork 3 (.fork 1 .leaf (.fork 1 .leaf .leaf)) .leaf)) .leaf) (.fork 1 .leaf (.fork 1 .leaf .leaf))))),
  (.fork 3 (.fork 3 (.fork 1 .leaf (.fork 1 .leaf .leaf)) (.fork 1 .leaf .leaf)) (.fork 3 .leaf (.fork 3 (.fork 3 (.fork 3 (.fork 2 (.fork 1 .leaf .leaf) (.fork 2 .leaf (.fork 2 .leaf (.fork 2 .leaf (.fork 2 .leaf (.fork 2 (.fork 1 .leaf (.fork 1 .leaf .leaf)) .leaf)))))) .leaf) (.fork 3 .leaf .leaf)) (.fork 2 .leaf (.fork 2 (.fork 1 .leaf (.fork 1 .leaf .leaf)) (.fork 2 (.fork 1 .leaf .leaf) (.fork 1 .leaf .leaf))))))),
  (.fork 3 (.fork 3 (.fork 2 (.fork 1 .leaf .leaf) (.fork 2 .leaf (.fork 2 .leaf (.fork 2 .leaf (.fork 2 (.fork 1 .leaf .leaf) (.fork 2 .leaf (.fork 2 .leaf (.fork 2 .leaf (.fork 2 .leaf .leaf))))))))) (.fork 3 .leaf .leaf)) (.fork 2 .leaf (.fork 2 (.fork 1 .leaf .leaf) (.fork 2 (.fork 1 .leaf .leaf) (.fork 2 (.fork 1 .leaf (.fork 1 .leaf .leaf)) (.fork 2 (.fork 1 .leaf .leaf) (.fork 1 .leaf .leaf))))))),
  [A,B,C,B,C,B,C,B,C,B,C,B,C,B,A,B,A,B,C,A,C,A,C,A,C,A,C,A,B,A,B,A,B,A,B,A,C,A,C,A,C,B,C,B,C,B,C,B,C,B,C,B,A,B,A,B,C,A,C,B,C,B,A,C,A,C,A,C,A,C,A,C,A,B,A,B,A,B,A,B,A,B,A]⟩
def r3_5 : List Comparison := [(6,22),(6,24),(6,26),(10,6),(10,22),(10,24),(10,26),(12,22),(12,24),(12,26),(17,15),(24,22),(26,22),(26,24)]
theorem v3_5 : p3_5.verify t3 r3_5 = true := by decide +kernel
theorem exact3_5 (lo : Nat) : Exact t3 r3_5 lo := Plan.realize v3_5 lo

def p3_6 : Plan := ⟨
  (.fork 3 (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf))) (.fork 3 (.fork 1 .leaf .leaf) (.fork 3 .leaf (.fork 3 (.fork 3 (.fork 3 (.fork 2 .leaf (.fork 2 (.fork 1 .leaf (.fork 1 .leaf .leaf)) .leaf)) (.fork 3 .leaf (.fork 3 (.fork 3 (.fork 3 (.fork 2 .leaf (.fork 2 (.fork 1 .leaf (.fork 1 .leaf .leaf)) .leaf)) .leaf) .leaf) (.fork 3 (.fork 1 .leaf (.fork 1 .leaf .leaf)) .leaf)))) .leaf) (.fork 1 .leaf (.fork 1 .leaf .leaf)))))),
  (.fork 3 (.fork 1 .leaf (.fork 1 .leaf .leaf)) (.fork 3 (.fork 1 .leaf .leaf) (.fork 3 .leaf (.fork 3 (.fork 3 (.fork 3 (.fork 2 .leaf (.fork 2 (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf))) (.fork 2 .leaf (.fork 2 .leaf (.fork 2 .leaf (.fork 2 .leaf .leaf)))))) .leaf) (.fork 3 .leaf .leaf)) (.fork 2 .leaf (.fork 2 (.fork 1 .leaf (.fork 1 .leaf (.fork 1 .leaf .leaf))) (.fork 2 (.fork 1 .leaf .leaf) (.fork 1 .leaf .leaf)))))))),
  (.fork 3 (.fork 3 (.fork 2 (.fork 1 .leaf .leaf) (.fork 2 .leaf (.fork 2 .leaf (.fork 2 .leaf (.fork 2 .leaf .leaf))))) .leaf) (.fork 3 (.fork 3 (.fork 2 (.fork 1 .leaf .leaf) (.fork 2 (.fork 1 .leaf .leaf) (.fork 2 (.fork 1 .leaf .leaf) (.fork 2 (.fork 1 .leaf .leaf) (.fork 2 .leaf .leaf))))) .leaf) (.fork 2 .leaf (.fork 2 (.fork 1 .leaf .leaf) (.fork 2 (.fork 1 .leaf .leaf) (.fork 1 .leaf .leaf)))))),
  [A,B,C,B,C,B,C,B,C,B,C,B,C,B,C,B,C,B,C,B,A,B,A,C,A,C,B,C,A,B,A,B,A,B,A,B,A,B,C,B,C,B,A,B,A,B,C,B,C,B,A,B,A,C,A,C,A,C,A,C,A,C,A,C,A,C,A,C,A,C,A,C,A,C,A,B,A,B,A,B,A,B,A,B,A]⟩
def r3_6 : List Comparison := [(6,12),(6,22),(6,24),(6,26),(10,12),(10,22),(10,24),(10,26),(12,22),(12,24),(12,26),(17,15),(24,22),(26,22),(26,24)]
theorem v3_6 : p3_6.verify t3 r3_6 = true := by decide +kernel
theorem exact3_6 (lo : Nat) : Exact t3 r3_6 lo := Plan.realize v3_6 lo

def maxima3 : List (List Comparison) := [r3_1,r3_2,r3_3,r3_4,r3_5,r3_6]
theorem attain3 (lo : Nat) : ∀ x ∈ maxima3, Exact t3 x lo := by
  simp only [maxima3, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const]
  exact ⟨exact3_1 lo, exact3_2 lo, exact3_3 lo, exact3_4 lo, exact3_5 lo, exact3_6 lo, trivial⟩

def t4 : Template := ⟨6, [1, 1, 1, 3, 4, 2, 2, 3, 1], []⟩
def core4 : List Comparison := []
def minima4 : List (List Comparison) := [
  []]

def maxima4 : List (List Comparison) := []
theorem attain4 (lo : Nat) : ∀ x ∈ maxima4, Exact t4 x lo := by
  simp [maxima4]

end Audit592.Codes.Binary
#print axioms Audit592.Codes.Binary.attain1
#print axioms Audit592.Codes.Binary.attain2
#print axioms Audit592.Codes.Binary.attain3
#print axioms Audit592.Codes.Binary.attain4
