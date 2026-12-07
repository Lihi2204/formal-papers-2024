# Formalization of `arXiv:2404.13429`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Adjoint-Based Projections for Uncertainty Quantification near
Stochastically Perturbed Limit Cycles and Tori** by Zaid Ahsan, Harry Dankowicz, and Christian
Kuehn (`arXiv:2404.13429v1`, 20 April 2024).

## Formalization Notes

This section records the mathematical discrepancies identified in Ahsan, Dankowicz, and Kuehn,
*Adjoint-Based Projections for Uncertainty Quantification near Stochastically Perturbed Limit
Cycles and Tori* (`arXiv:2404.13429v1`, 20 April 2024, `AhsanDankowiczKuehn.tex`), together with
the formal counterexamples and sharp repairs implemented in `Papers/arxiv_2404_13429/`.

All three items are local hypothesis or formula slips whose natural repairs preserve every
downstream theorem and analytical example in Sections 2, 3, and Appendix A.

---

### 1. Section 2.1.1 (lines 294–299): Algebraic vs. Geometric Simplicity in the Converse Remark

### Source statement
Following Corollary 2.4 (`AhsanDankowiczKuehn.tex`, lines 294–299), the paper remarks that if a
periodic orbit satisfies $\dim \ker \Gamma(0) = 1$, i.e., $\ker \Gamma(0) = \mathrm{span}\{f(\gamma(0))\}$,
then there exists a covector $w \in \mathbb{R}^n$ satisfying $X^{\mathsf{T}}(1) w = w$ and
$w^{\mathsf{T}} f(\gamma(0)) = 1$, from which a hyperbolic projection $Q(0) = I_n - f(\gamma(0)) w^{\mathsf{T}}$
and invariant transversal bundle are constructed.

### Mathematical issue
Geometric simplicity $\ker(I_n - X(1)) = \mathrm{span}\{f(\gamma(0))\}$ does not exclude a
nontrivial Jordan block for the unit Floquet multiplier $1$ of $X(1)$. When $1$ has geometric
multiplicity $1$ and algebraic multiplicity $\ge 2$, $f(\gamma(0))$ lies in $\mathrm{im}(I_n - X(1))$;
consequently, every left eigenvector $w$ with $X^{\mathsf{T}}(1) w = w$ satisfies
$w^{\mathsf{T}} f(\gamma(0)) = 0 \neq 1$, so no normalized left nullvector exists.

### Formal counterexample and sharp repair (`PeriodicAdjoint.lean`)
- **Counterexample**: `shearLimitCycleOrbit : PeriodicOrbit 2` models a smooth planar autonomous
  system with the unit circle $\gamma(t) = (\cos 2\pi t, \sin 2\pi t)$ as periodic orbit ($T = 1$)
  whose monodromy matrix is a Jordan shear block along the tangent/radial frame. Theorem
  `ker_gammaOp_zero_shearLimitCycleOrbit` proves $\ker \Gamma(0) = \mathbb{R} \cdot f(\gamma(0))$,
  while `not_exists_leftNullvector_shearLimitCycleOrbit` proves that no $w \in \mathbb{R}^2$
  satisfies both $(X(1))^{\mathsf{T}} w = w$ and $\langle w, f(\gamma(0)) \rangle = 1$.
- **Sharp repair**: `PeriodicOrbit.toHyperbolicPeriodicOrbitOfKerGammaOpSq` proves that under
  algebraic simplicity $\ker(\Gamma(0)^2) = \mathbb{R} \cdot f(\gamma(0))$ (which holds on every
  hyperbolic periodic orbit by `HyperbolicPeriodicOrbit.ker_gammaOp_sq_eq_span`), a unique
  normalized left nullvector $w$ exists and induces a `HyperbolicPeriodicOrbit`.

---

### 2. Section 2.1.2 (Proposition 2.13 proof & Corollary 2.16): Period Factor $T$ and Kronecker Identity Size

### Source statement
1. **Corollary 2.16 (Section 2.1.2)**: The displayed equations of Corollary 2.16 state that the
   initial periodic covariance $C_{\mathrm{per}}(0)$ is obtained from
   $$\begin{pmatrix} \mathfrak{vec}\!\left(Q(0) X(1) \mathcal{I} X^{\mathsf{T}}(1) Q^{\mathsf{T}}(0)\right) \\ 0 \end{pmatrix}$$
   under multiplication by
   $$\begin{pmatrix} I_{2n} - X(1) \otimes X(1) & f(\gamma(0)) \otimes f(\gamma(0)) \\ w^{\mathsf{T}} \otimes w^{\mathsf{T}} & 0 \end{pmatrix}^{-1},$$
   writing the upper-left identity block as $I_{2n}$ and asserting invertibility because "no pair
   of eigenvalues of $X(1)$ are reciprocal numbers."
2. **Intermediate step in the proof of Proposition 2.13 (Section 2.1.2)**:
   Writes $X(1) C(0) X^{\mathsf{T}}(1) = T \sum_{n=2}^{\infty} Q(0) X(n) \mathcal{I} X^{\mathsf{T}}(n) Q^{\mathsf{T}}(0)$
   for arbitrary $b \in \mathbb{R}$, omitting the $+ b \, f(\gamma(0)) f^{\mathsf{T}}(\gamma(0))$ term
   on the right-hand side (which is preserved under conjugation by $X(1)$ since $X(1) f(\gamma(0)) = f(\gamma(0))$).

### Mathematical issue
- **Missing period scalar $T$ in Corollary 2.16**: By Lemma 2.12 and Proposition 2.13 at $b = 0$,
  the discrete Lyapunov fixed-point equation is
  $$C_{\mathrm{per}}(0) - X(1) C_{\mathrm{per}}(0) X^{\mathsf{T}}(1)
    = T \, Q(0) X(1) \mathcal{I} X^{\mathsf{T}}(1) Q^{\mathsf{T}}(0),$$
  carrying the factor $T$. Whenever $T \neq 1$ and the projected noise Gramian is nonzero, omitting
  $T$ scales the solution by $1 / T$.
- **Kronecker block dimension in Corollary 2.16**: Since $X(1) \in \mathbb{R}^{n \times n}$, the
  Kronecker product $X(1) \otimes X(1)$ has size $n^2 \times n^2$, so the identity block is $I_{n^2}$
  rather than $I_{2n}$ (which agrees with $n^2$ only when $n \in \{0, 2\}$). Moreover, $X(1)$ always
  has the trivial Floquet multiplier $1$ (satisfying $1 \cdot 1 = 1$), so $(I_{n^2} - X(1) \otimes X(1))$
  itself has a $1$-dimensional kernel spanned by $\mathrm{vec}(f(\gamma(0)) f^{\mathsf{T}}(\gamma(0)))$;
  it is specifically the $(n^2 + 1) \times (n^2 + 1)$ bordering under transversal stability
  (`IsTransversallyStable`) that removes this kernel and makes the bordered matrix invertible.

### Formal counterexamples and sharp repairs (`PeriodicCovariance.lean`, `PeriodicExamples.lean`)
- **Counterexamples**: On Example 1 (`hopfHyperbolicOrbit`, where $n = 2$ and $T = 2\pi \neq 1$),
  `hopf_corollary_2_16_missing_T_counterexample` proves that the literal unscaled RHS of Corollary 2.16
  fails both the Kronecker equation and the bordered inverse formula. Theorem
  `corollary_2_16_identity_dim_mismatch` proves $n^2 = 2n \iff n = 0 \lor n = 2$ (in particular
  $3^2 \neq 2 \cdot 3$).
- **Sharp repairs**:
  - `HyperbolicPeriodicOrbit.fundMat_one_mul_stationaryInitCov` proves the exact conjugation identity
    for Proposition 2.13 at all $b \in \mathbb{R}$, and `exists_stationary_initCov` proves
    Proposition 2.13 as stated.
  - `HyperbolicPeriodicOrbit.borderedLyapunovMat` uses `(1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)`
    ($I_{n^2}$), `isUnit_borderedLyapunovMat` proves its invertibility under `IsTransversallyStable`,
    and `borderedLyapunovMat_inv_mulVec_periodicCov` proves the exact bordered inverse formula with
    the factor $T$ included (`hopf_borderedLyapunovMat_inv_mulVec_periodicCov` instantiates it on
    Example 1).

---

### 3. Section 3.1 and Lemma 3.3: Homogeneous Integer Resonances for $m \ge 2$

### Source statement
Section 3.1 defines a quasiperiodic invariant $(m + 1)$-torus with rotation vector
$\rho \in \mathbb{R}^m$ by requiring "$r^{\mathsf{T}} \rho \neq 1$ for $r \in \mathbb{Q}^m$" (stated as
"$r^{\mathsf{T}} \rho \neq 1$ for all rational vectors $r \in \mathbb{R}^m$"). Lemma 3.3 then asserts
that $\lambda_t$ and $\lambda_{\phi_i}$ are the unique $\mathbb{Z}^m$-periodic solutions of their
respective adjoint boundary-value problems, arguing that a periodic trajectory satisfying
$\mu(\phi, 1) = \mu(\phi + \rho, 0)$ fills a dense subset of $\mathbb{S}^m$ so the integral
normalization forces the tangent coefficient $c(\phi)$ to vanish identically.

### Mathematical issue
For $m = 1$, the condition $\forall r \in \mathbb{Q},\, r \rho_1 \neq 1$ is equivalent to irrationality
of $\rho_1$, which implies Kronecker density of $\{k \rho_1 \bmod 1 : k \in \mathbb{N}\}$ on
$\mathbb{R}/\mathbb{Z}$. For $m \ge 2$, however, $\forall r \in \mathbb{Q}^m,\, r^{\mathsf{T}} \rho \neq 1$
only excludes inhomogeneous resonances $k^{\mathsf{T}} \rho = q$ with $k \in \mathbb{Z}^m$ and
$q \in \mathbb{Z} \setminus \{0\}$; it permits non-zero homogeneous integer resonances
$k^{\mathsf{T}} \rho = 0$ ($k \in \mathbb{Z}^m \setminus \{0\}$). For instance, $\rho = (\sqrt{2}, \sqrt{2}) \in \mathbb{R}^2$
satisfies $r_1 \sqrt{2} + r_2 \sqrt{2} = (r_1 + r_2)\sqrt{2} \neq 1$ for all $(r_1, r_2) \in \mathbb{Q}^2$,
yet $(1, -1)^{\mathsf{T}} \rho = 0$. Consequently, any non-constant smooth $\mathbb{Z}^2$-periodic
function of $\phi_1 - \phi_2$ with mean $1$, such as $c(\phi) = 1 + \cos(2\pi(\phi_1 - \phi_2))$,
is shift-invariant ($c(\phi + \rho) = c(\phi)$) and produces infinitely many distinct smooth
solutions $\mu(\phi, t) = c(\phi) \lambda_t(\phi, t)$ of Lemma 3.3's BVP.

### Formal counterexample and sharp repair (`QuasiperiodicAdjoint.lean`, `QuasiperiodicHopfTori.lean`)
- **Counterexample**: `hopfResonantTorus : NormallyHyperbolicTorus 6 2` constructs three decoupled
  planar Hopf limit cycles with $\rho = (\sqrt{2}, \sqrt{2})$. Theorem
  `hopfResonantTorus_rat_dot_ne_one` proves $\sum_{j} r_j \rho_j \neq 1$ for all $r : \mathrm{Fin}\, 2 \to \mathbb{Q}$,
  while `exists_ne_adjointTime_bvp_hopfResonantTorus` exhibits the smooth $\mathbb{Z}^2$-periodic
  function $\mu(\phi, t) = (1 + \cos(2\pi(\phi_0 - \phi_1))) \lambda_t(\phi, t) \neq \lambda_t(\phi, t)$
  solving every equation and integral normalization of Lemma 3.3.
- **Sharp repair**: Replacing $r^{\mathsf{T}} \rho \neq 1$ with standard Kronecker non-resonance
  modulo $\mathbb{Z}$ (`UnitAddTorus.IsNonResonantModZ o.ρ`, i.e., $\forall k \in \mathbb{Z}^m \setminus \{0\},\,
  k^{\mathsf{T}} \rho \notin \mathbb{Z}$), Theorems `existsUnique_adjointTime_bvp`,
  `existsUnique_adjointPhase_bvp`, `gammaZeroOp_eq_zero_iff_of_isNonResonantModZ`, and
  `omegaMat_transpose_mul_eq_zero_of_isNonResonantModZ` hold in full generality for arbitrary
  $m \ge 0$, instantiated on `hopfNonResonantTorus` (`m = 1`, $\rho = (\sqrt{2})$).

## Source & Attribution

- **Title**: *Adjoint-Based Projections for Uncertainty Quantification near Stochastically Perturbed Limit Cycles and Tori*
- **Author(s)**: Zaid Ahsan, Harry Dankowicz, Christian Kuehn
- **Copyright**: Copyright © 2024 Zaid Ahsan, Harry Dankowicz, Christian Kuehn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.13429 (`arXiv:2404.13429`); arXiv math.DS
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (including `Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Scope

Every theorem in `Papers.arxiv_2404_13429` compiles cleanly and depends only on the standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Carriers**: Autonomous and non-autonomous ODE variational propagators are built from the
  time-ordered Dyson series (`TauCeti.dysonSeriesLeft` / `PaperLib.Analysis.ODE.Floquet`);
  local tubular coordinates use the Banach-space Implicit Function Theorem; Brownian Ornstein–Uhlenbeck
  processes and Itô isometry identities are built on `TauCeti.Probability.Brownian` (`MultiWienerSpace`,
  `itoIntegral`); quasiperiodic Kronecker non-resonance and density use
  `PaperLib.Dynamics.Torus.KroneckerApprox` (`UnitAddTorus.IsNonResonantModZ`).
- **Non-formalized computational plots**: Numerical Euler–Maruyama Monte Carlo point clouds and
  `COCO` piecewise-polynomial continuation plots in Figures 1–3 (§2.2) and Figures 4–8 (§3.2,
  including the $\epsilon = 0.5, \beta = 0.5$ numerical continuation of Example 2), as well as the
  qualitative prose summary in Section 4 (Conclusions), are computational illustrations rather than
  mathematical theorems. Every closed-form analytical formula in §2.2 (Examples 1 and 2) and §3.2
  (Example 1 and the analytical $\epsilon = 0, \beta = 0$ invariant 2-torus of Example 2) is
  formalized and proved in full.

---

## Module & Declaration Map

| Paper Section | Items Formalized | Lean Module | Key Declarations |
|---|---|---|---|
| §2.1, §2.1.1 | Orbit setup, Lemmas 2.1–2.3, Cor 2.4 | `PeriodicDefs.lean` | `PeriodicOrbit`, `HyperbolicPeriodicOrbit`, `gammaOp`, `gammaOp_conj_proj0`, `gammaOp_bijOn_range_proj`, `ker_gammaOp_eq_span`, `ker_gammaOp_sq_eq_span` |
| §2.1.1 | Converse remark, Lemmas 2.5, 2.7, 2.9, Cors 2.6, 2.8, 2.10 | `PeriodicAdjoint.lean` | `toHyperbolicPeriodicOrbitOfKerGammaOpSq`, `shearLimitCycleOrbit`, `existsUnique_adjointBVP`, `eq_proj_of_periodic_invariance_bijOn`, `genEigenspace_monodromy_le_range_proj0`, `exists_local_phase_decomposition`, `hasDerivAt_transversal_and_proj_eq` |
| §2.1.2 | Prop 2.11, Itô identities `(448)` & `(453)` | `PeriodicOU.lean` | `exists_firstOrder_ou_expansion`, `detMatrixIto`, `integral_detMatrixIto_eq_zero`, `integral_vecMulVec_detMatrixIto`, `ouTransversalProcess`, `rescaledCov_ouTransversalProcess` |
| §2.1.2 | Lemma 2.12, Props 2.13, 2.15, Cors 2.14, 2.16 | `PeriodicCovariance.lean` | `covEvol_natCast_succ`, `stationaryInitCov`, `exists_stationary_initCov`, `tendsto_covEvol_sub_stationaryInitCov`, `eq_zero_of_periodic_lyapunov`, `existsUnique_periodic_lyapunov_zero`, `borderedLyapunovMat`, `isUnit_borderedLyapunovMat`, `borderedLyapunovMat_inv_mulVec_periodicCov` |
| §2.2 Ex. 1 & Cor 2.16 | Hopf limit cycle & Cor 2.16 counterexamples | `PeriodicExamples.lean` | `hopfPeriodicOrbit`, `hopfHyperbolicOrbit`, `periodicCov_hopfHyperbolicOrbit`, `rescaledCov_hopf_wiener`, `hopf_corollary_2_16_missing_T_counterexample`, `corollary_2_16_identity_dim_mismatch` |
| §2.2 Ex. 2 | Harmonically excited damped linear oscillator | `PeriodicOscillatorExample.lean` | `excitedOscillatorGamma`, `excitedOscillatorFundMat`, `excitedOscillatorCov`, `excitedOscillatorCov_eq_integral`, `excitedOscillatorCov_zero_eq_tsum`, `excitedOscillatorCov_eigenvalue_iff`, `rescaledCov_excitedOscillatorOUProcess_wiener` |
| §3 Preliminaries | Parametric Dyson $C^1$, torus calculus, Kronecker constancy | `TorusCalculus.lean` | `contDiff_dysonSeriesLeft_uncurry`, `IsZPeriodic`, `torusIntegral`, `eq_apply_zero_of_nat_smul_eq_of_isNonResonantModZ` |
| §3.1 | Quasiperiodic & normally hyperbolic tori | `QuasiperiodicDefs.lean` | `QuasiperiodicTorus`, `NormallyHyperbolicTorus`, `nablaMat`, `omegaMat`, `lambdaMat`, `proj`, `gammaZeroOp`, `gammaTimeOp` |
| §3.1.1 | Lemmas 3.1, 3.3, 3.5, Cors 3.2, 3.4, 3.6 | `QuasiperiodicAdjoint.lean` | `existsUnique_wTime_leftNullspace`, `existsUnique_wPhase_leftNullspace`, `gammaZeroOp_eq_zero_iff_of_isNonResonantModZ`, `existsUnique_adjointTime_bvp`, `existsUnique_adjointPhase_bvp`, `proj_eq_sub_sum`, `exists_local_decomposition`, `hasDerivAt_transversal_along_curve` |
| §3.1.1 | Decoupled Hopf tori & Lemma 3.3 counterexample | `QuasiperiodicHopfTori.lean` | `hopfTorus`, `hopfNonResonantTorus`, `hopfResonantTorus`, `hopfResonantTorus_rat_dot_ne_one`, `exists_ne_adjointTime_bvp_hopfResonantTorus` |
| §3.1.2 | Prop 3.7, torus OU covariance, Lemma 3.8 | `QuasiperiodicOU.lean` | `exists_firstOrder_torus_ou_expansion`, `torusOUProcess`, `torusCovEvol`, `rescaledCov_torusOUProcess`, `torusCovEvol_natCast_succ` |
| §3.1.2 | Props 3.9, 3.11, Cor 3.10, point transversality | `QuasiperiodicCovariance.lean` | `torusStationaryInitCov`, `exists_torus_stationary_initCov`, `tendsto_torusCovEvol_sub_stationaryInitCov`, `eq_zero_of_quasiperiodic_torusLyapunov`, `existsUnique_quasiperiodic_torusLyapunov_zero`, `existsUnique_quasiperiodic_torusLyapunov_zero_at_zero` |
| §3.2 Ex. 1 | Non-autonomous quasiperiodic 2-torus | `QuasiperiodicExamples.lean` | `quasiEx1Drift`, `quasiEx1Gamma`, `quasiEx1FundMat`, `quasiEx1Covector`, `quasiEx1Proj`, `quasiEx1InitCov`, `quasiEx1Cov`, `quasiEx1Cov_eq_integral`, `quasiEx1InitCov_eq_tsum` |
| §3.2 Ex. 2 | Coupled Van der Pol oscillators | `QuasiperiodicVanDerPolExample.lean` | `coupledVanDerPolDrift`, `coupledVanDerPolNoise`, `coupledVanDerPolLimitTorus`, `isNonResonantModZ_coupledVanDerPolLimitTorus` |
| Appendix A | Lemma A.4, Cor A.5, exact Fourier quadrature | `FourierCollocation.lean` | `fourierMat_mul_fourierInvMat`, `fourierMat_transpose_mul_weight_mul_fourierMat`, `trigPoly_kronecker_collocationVec_eq`, `hasDerivAt_fourierRotMat`, `trigPoly_add_kronecker_collocationVec_eq`, `intervalIntegral_inner_trigPoly_deriv_eq` |
| Appendix A | Props A.1, A.2, Cor A.3 (continuous variational BVPs) | `VariationalAdjoint.lean` | `exists_periodicLagrangianStationary_iff`, `exists_quasiperiodicTimeLagrangianStationary_iff`, `exists_quasiperiodicPhaseLagrangianStationary_iff`, `canonicalPeriodicPhaseCond`, `canonicalPhaseCond` |
| Appendix A | Spectral Fourier collocation operators | `DiscretizedOps.lean` | `nodalStack`, `nodalVarCoeff`, `nodalF`, `orbitCollocStack`, `IsDiscretizedQuasiperiodicAdjointBVP`, `continuousBVP_to_discretizedBVP` |
| Appendix A | Prop A.6, Cor A.7 (discretized variational BVPs) | `DiscreteVariationalAdjoint.lean` | `discretizedLagrangianStationary_multipliers`, `exists_discretizedLagrangianStationary_iff`, `exists_discretizedTimeLagrangianStationary_iff`, `exists_discretizedPhaseLagrangianStationary_iff` |

---

## Summary of Formalization Adjustments

See [Formalization Notes](#formalization-notes) for mathematical details, formal counterexamples, and sharp repairs:

1. **Section 2.1.1 (converse remark)**: Geometric simplicity $\ker \Gamma(0) = \mathrm{span}\{f(\gamma(0))\}$
   alone fails when eigenvalue $1$ of $X(1)$ has a Jordan block (`shearLimitCycleOrbit`); repaired
   sharply under algebraic simplicity $\ker(\Gamma(0)^2) = \mathrm{span}\{f(\gamma(0))\}$.
2. **Section 2.1.2 (Proposition 2.13 proof and Corollary 2.16)**: Omitted
   $+ b \, f(\gamma(0)) f^{\mathsf{T}}(\gamma(0))$ term in Proposition 2.13's intermediate step,
   omitted period factor $T$ on the right-hand side of Corollary 2.16
   (`hopf_corollary_2_16_missing_T_counterexample`), and Kronecker block identity size $I_{n^2}$ vs.
   $I_{2n}$ in Corollary 2.16 (`corollary_2_16_identity_dim_mismatch`), repaired in
   `borderedLyapunovMat` and `borderedLyapunovMat_inv_mulVec_periodicCov`.
3. **Section 3.1 and Lemma 3.3**: For $m \ge 2$, the condition
   $\forall r \in \mathbb{Q}^m,\, r^{\mathsf{T}} \rho \neq 1$ permits homogeneous integer resonances
   $k^{\mathsf{T}} \rho = 0$ ($k \in \mathbb{Z}^m \setminus \{0\}$), under which Lemma 3.3's
   uniqueness fails (`hopfResonantTorus`, `exists_ne_adjointTime_bvp_hopfResonantTorus`); repaired
   sharply under `UnitAddTorus.IsNonResonantModZ`.
