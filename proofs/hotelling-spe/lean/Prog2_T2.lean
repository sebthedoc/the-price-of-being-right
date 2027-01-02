import P_T2
import Levels
open IA
set_option maxRecDepth 100000
namespace Prog2_T2

def s0 : TSt := tinit 3
def s1 : TSt := ⟨s0.ops ++ [.rat 1 1, .sub 10 6, .sub 8 9, .sub 11 7, .sub 12 8, .mul 0 0, .mul 3 0, .mul 0 3, .add 16 17, .rat 2 1, .inv 19, .mul 20 20, .mul 21 8, .sub 8 22, .mul 15 20, .mul 18 20, .mul 15 23, .add 25 26, .add 24 13, .add 27 14, .mul 19 7, .mul 8 7, .mul 19 8, .add 31 32, .inv 30, .mul 34 34, .mul 35 33, .sub 8 36, .mul 10 34, .mul 8 34, .mul 10 37, .add 39 40, .sub 1 24, .sub 4 27, .mul 38 42, .mul 41 42, .mul 38 43, .add 45 46, .exp 44, .mul 48 47, .inv 7, .mul 50 50, .mul 51 8, .sub 8 52, .mul 2 50, .mul 5 50, .mul 2 53, .add 55 56, .add 1 13, .add 4 14, .int 38 42 58, .mul 38 42, .exp 61, .sub 58 42, .inv 63, .mul 62 64, .inv 58, .sub 65 66, .sub 67 60, .inv 38, .mul 68 69, .mul 58 60, .sub 71 70, .mul 64 64, .mul 62 73, .mul 66 66, .sub 74 75, .mul 38 60, .sub 76 77, .sub 8 78, .mul 72 41, .mul 74 43, .mul 79 59, .add 80 81, .add 83 82, .mul 54 60, .mul 57 60, .mul 54 84, .add 86 87, .sub 48 85, .sub 49 88], s0.pm ++ [10, 11, 13, 15, 19, 20, 24, 28, 30, 34, 38, 42, 44, 48, 50, 54, 58, 60, 85, 89], s0.tm ++ [8, 12, 14, 18, 8, 23, 27, 29, 33, 37, 41, 43, 47, 49, 53, 57, 59, 84, 88, 90]⟩
theorem h1 : (((Cert.T2.progs 1).eq.drop 0).take 20).foldl (tstep 8) s0 = s1 := by decide +kernel
def s2 : TSt := ⟨s1.ops ++ [.rat 0 1, .sub 91 44, .sub 8 47, .exp 92, .mul 94 93, .mul 94 91, .mul 95 91, .mul 94 8, .add 97 98, .mul 24 50, .mul 27 50, .mul 24 53, .add 101 102, .sub 91 38, .sub 8 41, .sub 58 13, .sub 59 14, .int 104 42 106, .mul 104 42, .exp 109, .sub 106 42, .inv 111, .mul 110 112, .inv 106, .sub 113 114, .sub 115 108, .inv 104, .mul 116 117, .mul 106 108, .sub 119 118, .mul 112 112, .mul 110 121, .mul 114 114, .sub 122 123, .mul 104 108, .sub 124 125, .sub 8 126, .mul 120 105, .mul 122 43, .mul 127 107, .add 128 129, .add 131 130, .mul 100 108, .mul 103 108, .mul 100 132, .add 134 135, .add 96 133, .add 99 136, .sub 89 10, .sub 90 8, .mul 30 139, .mul 33 139, .mul 30 140, .add 142 143, .mul 19 2, .mul 8 2, .mul 19 5, .add 146 147, .inv 28, .mul 149 149, .mul 150 29, .sub 8 151, .mul 10 149, .mul 8 149, .mul 10 152, .add 154 155, .inv 58, .mul 157 157, .mul 158 59, .sub 8 159, .mul 10 157, .mul 8 157, .mul 10 160, .add 162 163, .sub 153 161, .sub 156 164, .mul 145 165, .mul 148 165, .mul 145 166, .add 168 169, .add 141 167, .add 144 170], s1.pm ++ [91, 92, 94, 96, 100, 104, 106, 108, 133, 137, 139, 141, 145, 149, 153, 157, 161, 165, 167, 171], s1.tm ++ [8, 93, 95, 99, 103, 105, 107, 132, 136, 138, 140, 144, 148, 152, 156, 160, 164, 166, 170, 172]⟩
theorem h2 : (((Cert.T2.progs 1).eq.drop 20).take 20).foldl (tstep 8) s1 = s2 := by decide +kernel
def s3 : TSt := ⟨s2.ops ++ [.sub 58 28, .sub 59 29, .mul 19 24, .mul 8 24, .mul 19 27, .add 176 177, .inv 24, .mul 179 179, .mul 180 27, .sub 8 181, .mul 10 179, .mul 8 179, .mul 10 182, .add 184 185, .inv 1, .mul 187 187, .mul 188 4, .sub 8 189, .mul 10 187, .mul 8 187, .mul 10 190, .add 192 193, .sub 183 191, .sub 186 194, .mul 175 195, .mul 178 195, .mul 175 196, .add 198 199, .mul 30 137, .mul 33 137, .mul 30 138, .add 202 203, .sub 197 201, .sub 200 204, .sub 173 205, .sub 174 206, .mul 58 58, .mul 59 58, .mul 58 59, .add 210 211, .mul 89 209, .mul 90 209, .mul 89 212, .add 214 215, .sub 213 145, .sub 216 148, .add 28 207, .add 29 208, .add 10 6, .add 8 9, .sub 221 7, .sub 222 8, .add 219 223, .add 220 224, .mul 225 20, .mul 226 20, .mul 225 23, .add 228 229, .sub 0 227, .sub 3 230], s2.pm ++ [173, 175, 179, 183, 187, 191, 195, 197, 201, 205, 207, 209, 213, 217, 219, 221, 223, 225, 227, 231], s2.tm ++ [174, 178, 182, 186, 190, 194, 196, 200, 204, 206, 208, 212, 216, 218, 220, 222, 224, 226, 230, 232]⟩
theorem h3 : (((Cert.T2.progs 1).eq.drop 40).take 20).foldl (tstep 8) s2 = s3 := by decide +kernel
def s4 : TSt := ⟨s3.ops ++ [.sub 0 1, .sub 3 4, .mul 89 233, .mul 90 233, .mul 89 234, .add 236 237, .add 171 235, .add 172 238, .mul 239 20, .mul 240 20, .mul 239 23, .add 242 243, .add 7 241, .add 8 244, .mul 28 245, .mul 29 245, .mul 28 246, .add 248 249, .sub 247 2, .sub 250 5], s3.pm ++ [233, 235, 239, 241, 245, 247, 251], s3.tm ++ [234, 238, 240, 244, 246, 250, 252]⟩
theorem h4 : (((Cert.T2.progs 1).eq.drop 60).take 20).foldl (tstep 8) s3 = s4 := by decide +kernel
theorem split : (Cert.T2.progs 1).eq = (((Cert.T2.progs 1).eq.drop 0).take 20) ++ (((Cert.T2.progs 1).eq.drop 20).take 20) ++ (((Cert.T2.progs 1).eq.drop 40).take 20) ++ (((Cert.T2.progs 1).eq.drop 60).take 20) := by decide +kernel
theorem tang_eq : tang 3 (Cert.T2.progs 1).eq = s4 := by
  unfold tang
  conv_lhs => rw [split]
  simp only [List.foldl_append]
  show _ = s4
  rw [show tinit 3 = s0 from rfl, h1, h2, h3, h4]
def c0 : List Op := [.rat 0 1, .rat 1 1, .rat 1 1, .sub 10 6, .sub 8 9, .sub 11 7, .sub 12 8, .mul 0 0, .mul 3 0, .mul 0 3, .add 16 17, .rat 2 1, .inv 19, .mul 20 20, .mul 21 8, .sub 8 22, .mul 15 20, .mul 18 20, .mul 15 23, .add 25 26, .add 24 13, .add 27 14, .mul 19 7, .mul 8 7]
def c1 : List Op := [.mul 19 8, .add 31 32, .inv 30, .mul 34 34, .mul 35 33, .sub 8 36, .mul 10 34, .mul 8 34, .mul 10 37, .add 39 40, .sub 1 24, .sub 4 27, .mul 38 42, .mul 41 42, .mul 38 43, .add 45 46, .exp 44, .mul 48 47, .inv 7, .mul 50 50, .mul 51 8, .sub 8 52, .mul 2 50, .mul 5 50]
def c2 : List Op := [.mul 2 53, .add 55 56, .add 1 13, .add 4 14, .int 38 42 58, .mul 38 42, .exp 61, .sub 58 42, .inv 63, .mul 62 64, .inv 58, .sub 65 66, .sub 67 60, .inv 38, .mul 68 69, .mul 58 60, .sub 71 70, .mul 64 64, .mul 62 73, .mul 66 66, .sub 74 75, .mul 38 60, .sub 76 77, .sub 8 78]
def c3 : List Op := [.mul 72 41, .mul 74 43, .mul 79 59, .add 80 81, .add 83 82, .mul 54 60, .mul 57 60, .mul 54 84, .add 86 87, .sub 48 85, .sub 49 88, .rat 0 1, .sub 91 44, .sub 8 47, .exp 92, .mul 94 93, .mul 94 91, .mul 95 91, .mul 94 8, .add 97 98, .mul 24 50, .mul 27 50, .mul 24 53, .add 101 102]
def c4 : List Op := [.sub 91 38, .sub 8 41, .sub 58 13, .sub 59 14, .int 104 42 106, .mul 104 42, .exp 109, .sub 106 42, .inv 111, .mul 110 112, .inv 106, .sub 113 114, .sub 115 108, .inv 104, .mul 116 117, .mul 106 108, .sub 119 118, .mul 112 112, .mul 110 121, .mul 114 114, .sub 122 123, .mul 104 108, .sub 124 125, .sub 8 126]
def c5 : List Op := [.mul 120 105, .mul 122 43, .mul 127 107, .add 128 129, .add 131 130, .mul 100 108, .mul 103 108, .mul 100 132, .add 134 135, .add 96 133, .add 99 136, .sub 89 10, .sub 90 8, .mul 30 139, .mul 33 139, .mul 30 140, .add 142 143, .mul 19 2, .mul 8 2, .mul 19 5, .add 146 147, .inv 28, .mul 149 149, .mul 150 29]
def c6 : List Op := [.sub 8 151, .mul 10 149, .mul 8 149, .mul 10 152, .add 154 155, .inv 58, .mul 157 157, .mul 158 59, .sub 8 159, .mul 10 157, .mul 8 157, .mul 10 160, .add 162 163, .sub 153 161, .sub 156 164, .mul 145 165, .mul 148 165, .mul 145 166, .add 168 169, .add 141 167, .add 144 170, .sub 58 28, .sub 59 29, .mul 19 24]
def c7 : List Op := [.mul 8 24, .mul 19 27, .add 176 177, .inv 24, .mul 179 179, .mul 180 27, .sub 8 181, .mul 10 179, .mul 8 179, .mul 10 182, .add 184 185, .inv 1, .mul 187 187, .mul 188 4, .sub 8 189, .mul 10 187, .mul 8 187, .mul 10 190, .add 192 193, .sub 183 191, .sub 186 194, .mul 175 195, .mul 178 195, .mul 175 196]
def c8 : List Op := [.add 198 199, .mul 30 137, .mul 33 137, .mul 30 138, .add 202 203, .sub 197 201, .sub 200 204, .sub 173 205, .sub 174 206, .mul 58 58, .mul 59 58, .mul 58 59, .add 210 211, .mul 89 209, .mul 90 209, .mul 89 212, .add 214 215, .sub 213 145, .sub 216 148, .add 28 207, .add 29 208, .add 10 6, .add 8 9, .sub 221 7]
def c9 : List Op := [.sub 222 8, .add 219 223, .add 220 224, .mul 225 20, .mul 226 20, .mul 225 23, .add 228 229, .sub 0 227, .sub 3 230, .sub 0 1, .sub 3 4, .mul 89 233, .mul 90 233, .mul 89 234, .add 236 237, .add 171 235, .add 172 238, .mul 239 20, .mul 240 20, .mul 239 23, .add 242 243, .add 7 241, .add 8 244, .mul 28 245]
def c10 : List Op := [.mul 29 245, .mul 28 246, .add 248 249, .sub 247 2, .sub 250 5]
def eqs : List Op := c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10
theorem ops_eq : s4.ops = eqs := by decide +kernel
def outs : Fin (3 + 3) → Nat := ![217, 231, 251, 218, 232, 252]
def L : Progs (3 + 3) := ⟨eqs, outs, [], [], [], [], 0⟩
theorem L_eq : tsys (Cert.T2.progs 1) = L := by
  have e1 : (tang 3 (Cert.T2.progs 1).eq).ops = eqs := by rw [tang_eq, ops_eq]
  have e2 : (tsys (Cert.T2.progs 1)).eqOut = outs := by
    unfold tsys
    rw [tang_eq]
    funext i
    revert i
    decide +kernel
  unfold L
  rw [← e1, ← e2]
  rfl
end Prog2_T2
#print axioms Prog2_T2.L_eq
