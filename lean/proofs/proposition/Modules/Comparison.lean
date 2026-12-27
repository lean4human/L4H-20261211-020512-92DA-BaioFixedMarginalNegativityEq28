import CorrectedWitness

open Matrix
open scoped BigOperators ComplexOrder

namespace QutritNeg

theorem rho_trace_complex : (complexMatrix rho).trace = 1 := by
  rw [complexMatrix_trace, rhoTrace, Rat.cast_one]

theorem sigma_trace_complex : (complexMatrix sigma).trace = 1 := by
  rw [complexMatrix_trace, sigmaTrace, Rat.cast_one]

theorem rho_bound : 32/125 ≤ negativity (complexMatrix rho) := by
  rw [negPart_formula (pt_hermitian rhoPSD.isHermitian) (pt_trace _ |>.trans rho_trace_complex)]
  have h := negPart_lower (pt_hermitian rhoPSD.isHermitian) probePSD probeComplementPSD
  rw [pt_complexMatrix, ← map_mul, complexMatrix_trace, probeScore] at h
  norm_num at h
  exact h

theorem sigma_bound : negativity (complexMatrix sigma) ≤ 13/54 := by
  rw [negPart_formula (pt_hermitian sigmaPSD.isHermitian) (pt_trace _ |>.trans sigma_trace_complex)]
  have hs : pt (complexMatrix sigma) = complexMatrix sigmaP - complexMatrix sigmaM := by
    rw [pt_complexMatrix, sigmaSplit, map_sub]
  have h := negPart_upper (pt_hermitian sigmaPSD.isHermitian) sigmaPPSD sigmaMPSD hs
  rw [complexMatrix_trace, sigmaMTrace] at h
  norm_num at h
  exact h

def marginal (a b : ℝ) : Matrix Q Q ℂ := fun i j =>
  if i = j then
    if i = 0 then ((1-a-b : ℝ) : ℂ) else if i = 1 then (a : ℂ) else (b : ℂ)
  else 0

def leftMarginal (A : Op) : Matrix Q Q ℂ := fun i k => ∑ j : Q, A (i,j) (k,j)
def rightMarginal (A : Op) : Matrix Q Q ℂ := fun j l => ∑ i : Q, A (i,j) (i,l)

theorem rho_left : leftMarginal (complexMatrix rho) = marginal (1/2) 0 := by
  have h := complexMatrix_rB rho
  change complexMatrix (rB rho) = leftMarginal (complexMatrix rho) at h
  rw [← h, rhoA]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [marginal, Matrix.diagonal_apply, Fin.isValue]

theorem rho_right : rightMarginal (complexMatrix rho) = marginal (9/50) (9/50) := by
  have h := complexMatrix_rA rho
  change complexMatrix (rA rho) = rightMarginal (complexMatrix rho) at h
  rw [← h, rhoB]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [marginal, Matrix.diagonal_apply, Fin.isValue]

noncomputable def candidate (a b c d : ℝ) : Op :=
  let phi : I → ℂ := fun p =>
    if p = (0,0) then (Real.sqrt (1-a-b) : ℂ)
    else if p = (1,1) then (Real.sqrt c : ℂ)
    else if p = (2,2) then (Real.sqrt b : ℂ) else 0
  fun p q => phi p * star (phi q) +
    (if p = (1,0) ∧ q = (1,0) then ((a+b-(c+d) : ℝ) : ℂ) else 0) +
    (if p = (1,2) ∧ q = (1,2) then ((d-b : ℝ) : ℂ) else 0)

theorem candidate_eq : candidate (1/2) 0 (9/50) (9/50) = complexMatrix sigma := by
  have h₁ : Real.sqrt (1 - 1/2 - 0) = 5 * (Real.sqrt 50)⁻¹ := by
    rw [show (1 - 1/2 - 0 : ℝ) = 25/50 by norm_num, Real.sqrt_div (by norm_num)]
    norm_num [div_eq_mul_inv]
  have h₂ : Real.sqrt (9/50) = 3 * (Real.sqrt 50)⁻¹ := by
    rw [Real.sqrt_div (by norm_num)]
    norm_num [div_eq_mul_inv]
  have hsq : ((Real.sqrt 50)⁻¹) ^ 2 = (1/50 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  have hsqC : (((Real.sqrt 50)⁻¹ : ℝ) : ℂ) ^ 2 = (1/50 : ℂ) := by
    have he := congrArg (fun a : ℝ => (a : ℂ)) hsq
    simpa only [Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using he
  have h₁' : (Real.sqrt 2)⁻¹ = 5 * (Real.sqrt 50)⁻¹ := by
    calc
      _ = Real.sqrt (1/2) := by rw [Real.sqrt_div (by norm_num)]; norm_num [one_div]
      _ = _ := by simpa only [sub_zero, show (1 - 1/2 : ℝ) = 1/2 by norm_num] using h₁
  apply Matrix.ext
  rintro ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [candidate,h₁,h₁',h₂,sigma,dyad,rOuter,u,e, Matrix.add_apply, Matrix.smul_apply,
      Pi.add_apply, Pi.smul_apply, Fin.isValue, Complex.ofReal_mul, Complex.ofReal_inv] <;>
    simp only [Complex.conj_ofNat] <;>
    simp only [Complex.ofReal_inv] at hsqC <;>
    first | linear_combination 25 * hsqC | linear_combination 15 * hsqC |
      linear_combination 9 * hsqC
end QutritNeg
