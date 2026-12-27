import Target

open Matrix
open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section
namespace QutritNeg

abbrev Q := Fin 3
abbrev I := Q × Q
abbrev Op := Matrix I I ℂ

def pt (A : Op) : Op := fun p q => A (p.1,q.2) (q.1,p.2)

def targetPSD (A : Op) : Prop :=
  Aᴴ = A ∧ ∀ v : I → ℂ,
    0 ≤ (∑ p, ∑ q, star (v p) * A p q * v q).re

theorem targetPSD_iff (A : Op) : targetPSD A ↔ A.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  change (Aᴴ = A ∧ _) ↔ (Aᴴ = A ∧ _)
  refine and_congr_right fun hA => forall_congr' fun v => ?_
  have hq : (∑ p, ∑ q, star (v p) * A p q * v q) =
      star v ⬝ᵥ (A *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]
  have him : (star v ⬝ᵥ (A *ᵥ v)).im = 0 := by
    have h := Matrix.isHermitian_conjTranspose_mul_mul (Matrix.replicateCol Unit v)
      (show A.IsHermitian from hA)
    have he := h.apply () ()
    have ht : ((Matrix.replicateCol Unit v)ᴴ * A * Matrix.replicateCol Unit v) () () =
        star v ⬝ᵥ (A *ᵥ v) := by
      rw [Matrix.mul_assoc]
      simp [Matrix.mul_apply, dotProduct, Matrix.mulVec]
    rw [ht, Complex.star_def] at he
    have h' := congrArg Complex.im he
    rw [Complex.conj_im] at h'
    linarith
  rw [hq, Complex.nonneg_iff]
  exact ⟨fun h => ⟨h,him.symm⟩, And.left⟩

def traceNorm (A : Op) : ℝ := sInf {r : ℝ | ∃ S : Op, targetPSD S ∧
  S * S = Aᴴ * A ∧ r = S.trace.re}

def negativity (A : Op) : ℝ := (traceNorm (pt A) - 1) / 2

theorem traceNorm_eq (A : Op) : traceNorm A = (CFC.abs A).trace.re := by
  have hset : {r : ℝ | ∃ S : Op, targetPSD S ∧ S * S = Aᴴ * A ∧ r = S.trace.re} =
      {(CFC.abs A).trace.re} := by
    ext r
    constructor
    · rintro ⟨S,hS,hs,hr⟩
      have h : CFC.abs A = S := by
        rw [CFC.abs, CFC.sqrt_eq_iff _ _ (star_mul_self_nonneg A)
          ((targetPSD_iff S).mp hS).nonneg]
        exact hs
      exact hr.trans (congrArg (fun X : Op => X.trace.re) h.symm)
    · intro hr
      exact ⟨CFC.abs A, (targetPSD_iff _).mpr (CFC.abs_nonneg A).posSemidef, CFC.abs_mul_abs A, hr⟩
  rw [traceNorm,hset,csInf_singleton]

theorem negPart_formula {A : Op} (hA : (pt A).IsHermitian) (htr : (pt A).trace = 1) :
    negativity A = ((pt A)⁻).trace.re := by
  have h := CFC.abs_sub_self (pt A) hA
  have hh := congrArg (fun X : Op => X.trace.re) h
  change ((CFC.abs (pt A) - pt A).trace).re = ((2 : ℕ) • (pt A)⁻).trace.re at hh
  simp only [Matrix.trace_sub, Complex.sub_re, htr, Complex.one_re,
    two_nsmul, Matrix.trace_add, Complex.add_re] at hh
  rw [negativity,traceNorm_eq]
  linarith

theorem pt_hermitian {A : Op} (hA : A.IsHermitian) : (pt A).IsHermitian := by
  apply Matrix.ext
  rintro ⟨i,j⟩ ⟨k,l⟩
  exact hA.apply _ _

theorem pt_trace (A : Op) : (pt A).trace = A.trace := rfl

theorem trace_product_nonneg {A B : Op} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  obtain ⟨L, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  have h := (hB.mul_mul_conjTranspose_same L).trace_nonneg
  rw [← Matrix.trace_mul_cycle, Matrix.mul_assoc,
    Matrix.trace_mul_comm] at h
  rw [Matrix.star_eq_conjTranspose]
  exact (Complex.nonneg_iff.mp h).1

theorem negPart_upper {H P M : Op} (hH : H.IsHermitian)
    (hP : P.PosSemidef) (hM : M.PosSemidef) (he : H = P - M) :
    H⁻.trace.re ≤ M.trace.re := by
  -- The spectral projection can be built by diagonalizing H, so there is no
  -- continuity premise for the sign function on the ambient real line.
  let U := hH.eigenvectorUnitary
  let D : Op := Matrix.diagonal fun i => if hH.eigenvalues i < 0 then 1 else 0
  let E' : Op := (U : Op) * D * (U : Op)ᴴ
  have hD : D.PosSemidef := Matrix.PosSemidef.diagonal (fun i => by
    by_cases hh : hH.eigenvalues i < 0 <;> simp [hh])
  have hD' : (1 - D).PosSemidef := by
    rw [show 1 - D = Matrix.diagonal (fun i => 1 - (if hH.eigenvalues i < 0 then 1 else 0)) from by
      rw [← Matrix.diagonal_sub]
      simp [D]]
    exact Matrix.PosSemidef.diagonal (fun i => by
      by_cases hh : hH.eigenvalues i < 0 <;> simp [hh])
  have hE : E'.PosSemidef := hD.mul_mul_conjTranspose_same (U : Op)
  have hU : (U : Op)ᴴ * (U : Op) = 1 := by
    simpa only [← Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U
  have hU' : (U : Op) * (U : Op)ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_mul_star_self U
  have hEc : (1 - E').PosSemidef := by
    have hh := hD'.mul_mul_conjTranspose_same (U : Op)
    simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU', E'] using hh
  have hscore : (E' * H).trace.re = - H⁻.trace.re := by
    have hdiag : H = (U : Op) * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * (U : Op)ᴴ := by
      simpa only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Function.comp_def] using hH.spectral_theorem
    have hterm : (E' * H).trace = ∑ i, (if hH.eigenvalues i < 0 then 1 else 0) *
        (hH.eigenvalues i : ℂ) := by
      have hcalc : E' * H = (U : Op) *
          (D * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))) * (U : Op)ᴴ := by
        conv_lhs => rw [hdiag]
        simp only [E', Matrix.mul_assoc]
        rw [← Matrix.mul_assoc ((U : Op)ᴴ) (U : Op), hU, Matrix.one_mul]
      rw [hcalc, Matrix.trace_mul_cycle, hU, Matrix.one_mul]
      simp [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    have hneg : H⁻.trace = ∑ i, ((max (-hH.eigenvalues i) 0 : ℝ) : ℂ) := by
      rw [CFC.negPart_def, cfcₙ_eq_cfc (hf0 := by simp), hH.cfc_eq]
      change ((U : Op) * Matrix.diagonal (fun i => (((hH.eigenvalues i)⁻ : ℝ) : ℂ)) *
        (U : Op)ᴴ).trace = _
      rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_diagonal]
      rfl
    rw [hterm,hneg]
    simp only [Complex.re_sum, Complex.ofReal_re, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hh : hH.eigenvalues i < 0
    · simp [hh, max_eq_left (by linarith : 0 ≤ -hH.eigenvalues i)]
    · simp [hh, max_eq_right (by linarith : -hH.eigenvalues i ≤ 0)]
  have hP' := trace_product_nonneg hE hP
  have hM' := trace_product_nonneg hEc hM
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re] at hM'
  have hmul : E' * H = E' * P - E' * M := by rw [he, Matrix.mul_sub]
  rw [hmul, Matrix.trace_sub, Complex.sub_re] at hscore
  linarith

theorem negPart_lower {H K : Op} (hH : H.IsHermitian)
    (hK : K.PosSemidef) (hK' : (1-K).PosSemidef) :
    - (K * H).trace.re ≤ H⁻.trace.re := by
  have hP := trace_product_nonneg hK (CFC.posPart_nonneg H).posSemidef
  have hM := trace_product_nonneg hK' (CFC.negPart_nonneg H).posSemidef
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re] at hM
  have he := congrArg (fun X : Op => (K * X).trace.re) (CFC.posPart_sub_negPart H hH)
  simp only [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at he
  linarith

end QutritNeg
