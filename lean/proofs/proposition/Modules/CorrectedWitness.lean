import RationalMatrices

open Matrix
open scoped BigOperators ComplexOrder

namespace QutritNeg

def v : I → ℚ := 3 • e (0,1) + 4 • e (1,0)
def w : I → ℚ := 4 • e (0,0) + 3 • e (1,2)
def u : I → ℚ := 5 • e (0,0) + 3 • e (1,1)

def rho : RMatrix := dyad (1/50) v + dyad (1/50) w
def sigma : RMatrix := dyad (1/50) u + dyad (7/50) (e (1,0)) + dyad (9/50) (e (1,2))

def negativeA : I → ℚ := 2 • e (1,1) - e (0,0)
def negativeB : I → ℚ := 2 • e (0,2) - e (1,0)
def probe : RMatrix := dyad (1/5) negativeA + dyad (1/5) negativeB

def sigmaP : RMatrix :=
  dyad (1/1350) (15 • e (0,1) + 17 • e (1,0)) +
    dyad (25/50) (e (0,0)) + dyad (9/50) (e (1,1)) + dyad (9/50) (e (1,2))

def sigmaM : RMatrix := dyad (1/1350) (15 • e (0,1) - 10 • e (1,0))

theorem rhoTrace : rho.trace = 1 := by decide +kernel
theorem sigmaTrace : sigma.trace = 1 := by decide +kernel
theorem rhoA : rB rho = Matrix.diagonal ![(1/2 : ℚ),1/2,0] := by decide +kernel
theorem rhoB : rA rho = Matrix.diagonal ![(32/50 : ℚ),9/50,9/50] := by decide +kernel
theorem sigmaA : rB sigma = Matrix.diagonal ![(1/2 : ℚ),1/2,0] := by decide +kernel
theorem sigmaB : rA sigma = Matrix.diagonal ![(32/50 : ℚ),9/50,9/50] := by decide +kernel
theorem sigmaSplit : rPt sigma = sigmaP - sigmaM := by decide +kernel
theorem sigmaMTrace : sigmaM.trace = 13/54 := by decide +kernel
theorem probeSymm : probeᵀ = probe := by decide +kernel
theorem probeSq : probe * probe = probe := by decide +kernel
theorem probeScore : (probe * rPt rho).trace = -(32/125) := by decide +kernel

theorem rhoPSD : (complexMatrix rho).PosSemidef := by
  simp only [rho, map_add]
  exact (dyad_psd _ _ (by norm_num)).add (dyad_psd _ _ (by norm_num))

theorem sigmaPSD : (complexMatrix sigma).PosSemidef := by
  simp only [sigma, map_add]
  repeat first | apply Matrix.PosSemidef.add | exact dyad_psd _ _ (by norm_num)

theorem sigmaPPSD : (complexMatrix sigmaP).PosSemidef := by
  simp only [sigmaP, map_add]
  repeat first | apply Matrix.PosSemidef.add | exact dyad_psd _ _ (by norm_num)

theorem sigmaMPSD : (complexMatrix sigmaM).PosSemidef :=
  dyad_psd _ _ (by norm_num)

theorem probePSD : (complexMatrix probe).PosSemidef := by
  simp only [probe, map_add]
  exact (dyad_psd _ _ (by norm_num)).add (dyad_psd _ _ (by norm_num))

theorem probeComplementPSD : (1 - complexMatrix probe).PosSemidef := by
  let K := complexMatrix probe
  have hH : Kᴴ = K := by rw [complexMatrix_transpose, probeSymm]
  have hK : K * K = K := by rw [← map_mul, probeSq]
  have h := Matrix.posSemidef_conjTranspose_mul_self (1 - K)
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hK,
    sub_self, sub_zero] at h
  simpa only [Matrix.one_mul, K] using h

end QutritNeg
