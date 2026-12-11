# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Baio et al.’s fixed-marginal negativity conjecture for two qutrits, Eq. (28)

## Original statement

    For each ordered pair of qutrit marginals in the branch described below, let the candidate from Eq. (28) be
    $$
    \begin{aligned}
    \lvert\phi\rangle&=\sqrt{1-\lambda_1-\lambda_2}\,\lvert00\rangle
      +\sqrt{\mu_1}\,\lvert11\rangle+\sqrt{\lambda_2}\,\lvert22\rangle,\\
    \sigma&=\lvert\phi\rangle\langle\phi\rvert
      +(\lambda_1+\lambda_2-\mu_1-\mu_2)\lvert10\rangle\langle10\rvert
      +(\mu_2-\lambda_2)\lvert12\rangle\langle12\rvert .
    \end{aligned}
    $$
    
    Here $\lvert ij\rangle=\lvert i\rangle\otimes\lvert j\rangle$ denotes the product basis, with $i,j\in\{0,1,2\}$. The coefficient of the first diagonal term added to the outer product is the one given by the Kraus operators in Appendix A and forced by the two prescribed marginals. In Eq. (28), the printed expression for $p_{10}$ repeats the first lambda parameter, giving $\lambda_1+\lambda_1-(\mu_1+\mu_2)$.
    
    With the partial transpose on the second qutrit and the positive semidefinite square root in the trace norm, define negativity by
    $$
    \mathcal N(R)=\frac{\lVert R^{\Gamma_B}\rVert_1-1}{2},\qquad
     (R^{\Gamma_B})_{(i,j),(k,l)}=R_{(i,l),(k,j)},\qquad
     \lVert X\rVert_1=\operatorname{Tr}\sqrt{X^\dagger X}.
    $$
    
    Does
    $$
    \mathcal N(R)\le \mathcal N(\sigma)
    $$
    hold for every joint density matrix $R$ with the two prescribed marginals, for all parameters in this branch?

## Source or original work

    Giuseppe Baio, Dariusz Chruściński, Paweł Horodecki, Antonino Messina, and Gniewomir Sarbicki. Bounds on bipartite entanglement from fixed marginals. arXiv:1904.07650v2 (2019). The journal version is Bounds on the entanglement of two-qutrit systems from fixed marginals, Physical Review A 99, 062312 (2019), DOI 10.1103/PhysRevA.99.062312.
    
    Page 7, final paragraph of Section IV, for the conjecture. Page 4, Section III A, equations (24) and (28), and page 8, Appendix A, first set of Kraus operators for the second and third candidates, for the marginals and the candidate. Page 1, equation (4), for negativity.

## Definitions and assumptions

    Take arbitrary real parameters satisfying
    $$
    \begin{gathered}
    0\le \lambda_2\le \lambda_1\le 1-\lambda_1-\lambda_2,\qquad
    0\le \mu_2\le \mu_1\le 1-\mu_1-\mu_2,\\
    \mu_1+\mu_2\le \lambda_1+\lambda_2,\qquad \lambda_2<\mu_2 .
    \end{gathered}
    $$
    
    The prescribed marginal matrices are
    $$
    \rho_A=\operatorname{diag}(1-\lambda_1-\lambda_2,\lambda_1,\lambda_2),\qquad
    \rho_B=\operatorname{diag}(1-\mu_1-\mu_2,\mu_1,\mu_2).
    $$
    
    The comparison ranges over all complex Hermitian positive semidefinite matrices $R$ of trace one on $\mathbb C^3\otimes\mathbb C^3$ such that $\operatorname{Tr}_B R=\rho_A$ and $\operatorname{Tr}_A R=\rho_B$. In the product basis, the two partial traces are
    $$
    (\operatorname{Tr}_B R)_{ik}=\sum_{j=0}^2 R_{(i,j),(k,j)},\qquad
    (\operatorname{Tr}_A R)_{jl}=\sum_{i=0}^2 R_{(i,j),(i,l)}.
    $$
