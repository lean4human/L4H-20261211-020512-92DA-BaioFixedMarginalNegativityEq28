import Mathlib

def wishpool_target_prop : Prop :=
  let QutritPair := Fin 3 × Fin 3
  let JointMatrix := Matrix QutritPair QutritPair ℂ
  let positiveSemidefinite : JointMatrix → Prop := fun X =>
    Matrix.conjTranspose X = X ∧
      ∀ v : QutritPair → ℂ,
        0 ≤ Complex.re (Finset.sum Finset.univ (fun p : QutritPair =>
          Finset.sum Finset.univ (fun q : QutritPair => star (v p) * X p q * v q)))
  let marginal : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℂ := fun a b i j =>
    if i = j then
      if i = 0 then ((1 - a - b : ℝ) : ℂ) else if i = 1 then (a : ℂ) else (b : ℂ)
    else 0
  let traceOutB : JointMatrix → Matrix (Fin 3) (Fin 3) ℂ := fun X i k =>
    Finset.sum Finset.univ (fun j : Fin 3 => X (i, j) (k, j))
  let traceOutA : JointMatrix → Matrix (Fin 3) (Fin 3) ℂ := fun X j l =>
    Finset.sum Finset.univ (fun i : Fin 3 => X (i, j) (i, l))
  let partialTransposeB : JointMatrix → JointMatrix := fun X p q =>
    X (p.1, q.2) (q.1, p.2)
  let traceNorm : JointMatrix → ℝ := fun X =>
    sInf {r : ℝ | ∃ S : JointMatrix,
      positiveSemidefinite S ∧ S * S = Matrix.conjTranspose X * X ∧
        r = Complex.re (Matrix.trace S)}
  let negativity : JointMatrix → ℝ := fun X => (traceNorm (partialTransposeB X) - 1) / 2
  ∀ (l₁ l₂ m₁ m₂ : ℝ),
    0 ≤ l₂ → l₂ ≤ l₁ → l₁ ≤ 1 - l₁ - l₂ →
    0 ≤ m₂ → m₂ ≤ m₁ → m₁ ≤ 1 - m₁ - m₂ →
    m₁ + m₂ ≤ l₁ + l₂ → l₂ < m₂ →
    let phi : QutritPair → ℂ := fun p =>
      if p = (0, 0) then (Real.sqrt (1 - l₁ - l₂) : ℂ)
      else if p = (1, 1) then (Real.sqrt m₁ : ℂ)
      else if p = (2, 2) then (Real.sqrt l₂ : ℂ)
      else 0
    let sigma : JointMatrix := fun p q =>
      phi p * star (phi q) +
        (if p = (1, 0) ∧ q = (1, 0) then ((l₁ + l₂ - (m₁ + m₂) : ℝ) : ℂ) else 0) +
        (if p = (1, 2) ∧ q = (1, 2) then ((m₂ - l₂ : ℝ) : ℂ) else 0)
    ∀ R : JointMatrix, positiveSemidefinite R → Matrix.trace R = 1 →
      traceOutB R = marginal l₁ l₂ → traceOutA R = marginal m₁ m₂ →
      negativity R ≤ negativity sigma
