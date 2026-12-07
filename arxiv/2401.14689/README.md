# First Isola of Modulational Instability of Stokes Waves in Deep Water (`arXiv:2401.14689`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Massimiliano Berti, Alberto Maspero, and Paolo Ventura, *"First isola of
modulational instability of Stokes waves in deep water"* (`arXiv:2401.14689`, `PD7.tex`).

## Source & Attribution

- **Title**: *First isola of modulational instability of Stokes waves in deep water*
- **Author(s)**: Massimiliano Berti, Alberto Maspero, Paolo Ventura
- **Copyright**: Copyright © 2024 Massimiliano Berti, Alberto Maspero, Paolo Ventura (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.14689 (`arXiv:2401.14689v1`); arXiv math.AP
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `HasStokesExpansion` (fourth-order Stokes wave expansion `(apexp)` in `PD7.tex:510-523`, assumed in `Papers.arxiv_2401_14689.thm_main` and unconditionally realized on `Papers.arxiv_2401_14689.canonicalStokesWaveFamily` in `Papers.arxiv_2401_14689.exists_first_isola_stokes_waves_witness`).

---

## Scope & Foundations

Every definition, lemma, proposition, and theorem in `Papers/arxiv-2401.14689/` is proved in Lean 4
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and
zero custom axioms.

- **Function-space and operator carriers**: `XSpace := CircleSobolev 0 E2` for $L^2(\mathbb{T},
  \mathbb{C}^2)$ and `YSpace := CircleSobolev 1 E2` for $H^1(\mathbb{T}, \mathbb{C}^2)$, with dense
  inclusion `inclYX`, unbounded Bloch–Floquet operator `LUnbounded S μ ε : XSpace →ₗ.[ℂ] XSpace`,
  Dunford–Riesz contour projection via `TauCeti.Contour.circleCycle` and
  `PaperLib.Analysis.Spectral.RieszProjection`, and Banach-valued real/complex analyticity
  (`AnalyticAt`, `AnalyticOnNhd`).
- **Deep-water Stokes wave input**: as in Section 1 of the paper (`PD7.tex:510-523`), the nonlinear
  traveling Stokes wave background enters the linearized water-wave operator through a real-analytic
  even periodic coefficient pair $(p_\varepsilon, a_\varepsilon)$ (`StokesWaveFamily`) satisfying
  the fourth-order Stokes expansion `(apexp)` (`HasStokesExpansion`), which the paper cites from
  prior Stokes-wave expansions. We construct the explicit canonical realization
  `canonicalStokesWaveFamily` (`hasStokesExpansion_canonicalStokesWaveFamily`) and instantiate the
  unconditional witness `exists_first_isola_stokes_waves_witness`.
- **Statement notes**: three minor statement discrepancies in `PD7.tex` (piecewise analyticity at
  $\underline{\mu} = 0$ for odd $p \ge 3$ in Lemmas 2.1 and 2.3, the shifted $(1, n)$-jet index in
  `(paritymatters)` / Lemma 4.3 `(entexp2)`, and the omitted factor $\mathrm{i}$ on the right-hand
  side of `(TCabc)` in Proposition 5.1) are documented in [Formalization Notes](#formalization-notes) alongside both
  their machine-checked Lean refutations and their sharp repaired theorems.

---

## Theorem & Section Correspondence

| Paper Result (`PD7.tex`) | Lean 4 Declaration(s) (`Papers.arxiv_2401_14689`) | Module |
|---|---|---|
| **Theorem 1.1** (`thm:main`, `mupm`, `final.eig`, `degenerateexpD0`) | `thm_main`, `exists_first_isola_stokes_waves_witness` | `MainTheorem.lean` |
| **Approximating ellipse** (`isola.intro`) | `thm_main_approximating_ellipse` | `MainTheorem.lean` |
| **Remark 1.2** (`Brillouin`, spectral symmetries) | `conj_mem_spectrum_neg`, `spectrum_add_one`, `grazieStrauss` | `StokesOperators.lean` |
| **Unperturbed spectrum** (`initialspectrum`, `sympbas`, `baserev`) | `L0_fEig`, `sympForm_fEig`, `revRho_fEig_pos`, `revRho_fEig_neg`, `spectrum_LUnbounded_zero` | `UnperturbedResolvent.lean` |
| **Lemma 1.3** (`thm:unpert.coll`, `spettrodiviso0`) | `unperturbed_collisions`, `eigenspace_omegaStar`, `spectral_gap` | `UnperturbedSpectrum.lean` |
| **Theorem 1.4** (`thm:expansion`, `final.mat`) | `thm_expansion` | `MatrixEntryExpansions.lean` |
| **Lemma 2.1** (`lem:Kato1`, Kato projector & `U(μ, ε)`) | `kato_lemma_even`, `kato_lemma_right`, `kato_lemma_left`, `KatoSpectralAt.spectrum_spectralPartOnRange` | `KatoProjection.lean`, `KatoSymmetries.lean` |
| **Lemma 2.3** (`tocomputematrix`, `Bgotico`, `bmuzero`) | `matrix_rep_LOp`, `katoReduction_analytic_even`, `katoReduction_analytic_right`, `katoReduction_analytic_left`, `bmuzero`, `spectrum_LUnbounded_inter_ball_eq` | `KatoReduction.lean`, `MainTheorem.lean` |
| **Assumption 2.4 & curves `μ₀, μ_±`** (`H`, `impfunc`, `muexpa`) | `InstabilityAssumptionH`, `mu0Fun`, `muPlusFun`, `muMinusFun`, `mu0Fun_exp`, `muPlusFun_exp`, `muMinusFun_exp`, `maxalternative` | `Defs.lean`, `InstabilityCriteria.lean` |
| **Theorem 2.5 & Lemma 2.6** (`instacrit`, `cases`, `expnuends`) | `instability_criterion`, `instability_case_nondegenerate`, `instability_case_first_degenerate`, `expnuends` | `InstabilityCriteria.lean` |
| **Theorem 2.7 / Isola geometry** (`degenerateisola`, `numax`, `(Isola)`) | `degenerate_eigenvalues`, `degenerate_expD`, `degenerate_expS`, `nuReFun_exp`, `degenerate_max_re`, `isola_graphs`, `isolaX_vertical_tangent`, `strictConcaveOn_isolaX`, `convex_isolaRegion` | `InstabilityIsola.lean`, `InstabilityCurve.lean` |
| **Lemma 2.8** (`lem:appell`, `truncation`) | `approximating_ellipse`, `truncation_approximating_ellipse` | `InstabilityCriteria.lean`, `InstabilityCurve.lean` |
| **Lemma 3.1 & Projector jets** (`Bsani`, `Psani`) | `BC2_sub_sum_BDegOp_isAnalyticBigO`, `katoPXY2_sub_sum_PDegXY_isAnalyticBigO`, `katoPY2_sub_sum_PDegY_isAnalyticBigO` | `OperatorExpansions.lean`, `ProjectorExpansions.lean` |
| **Lemma 3.2** (`expansionthm`, `upto4exp`) | `kB2_sub_sum_kBDegOp_isAnalyticBigO`, `kBDegOp_zero`..`kBDegOp_four` | `EntanglementFormulas.lean`, `ReducedOperatorExpansion.lean` |
| **Section 4 Entanglement calculus** (`actionofL`, `psmirabilis`, `lem:entexp`, `rem:res`, `remarkinoid`) | `calP_modeShift_fEig`, `psmirabilis`, `entCoeff_BJetModeOp_one_zero`, `entCoeff_BJetModeOp_zero_succ`, `entCoeff_BJetModeOp_one_succ`, `generalResidue_single_pole`, `P0_Y_calP_BJetModeOp_fEig`, `one_sub_P0_Y_calP_BJetModeOp_fEig` | `EntanglementCoeffs.lean`, `EntanglementEvaluation.lean`, `ProjectorJets.lean` |
| **Proposition 5.1** (`expbT`, `abc`, `TCabc`) | `prop_expbT`, `stokesAssumptionH`, `stokes_mu0_and_sumS_exp_four` | `MatrixEntryExpansions.lean` |
| **Lemmas 5.2–5.3** (`zerocoeff`, quadratic jets, `lem:beta2`) | `sesqForm_kBJetOp_eq_zero_of_odd`, `kBJetOp_zerocoeff`, `kBJetOp_r0Default_linear_quadratic`, `sesqForm_kBJetOp_one_two_offdiag` | `QuadraticAndCubicCoeffs.lean`, `CubicBeta2.lean` |
| **Lemma 5.4** (`beta2.aux1`, `beta2.aux2`) | `beta2_aux1`, `beta2_aux2` | `CubicBeta2Aux.lean` |
| **Quartic `β₃`** (`nodelta`, `beta3formula`, `beta3expfin`) | `sesqForm_BJetModeOp_calP_calP_eq_zero_of_ne`, `sesqForm_kBJetOp_zero_four_offdiag_eq`, `beta3Part1Sum_val`, `beta3Part2Sum_eq`, `sesqForm_kBJetOp_zero_four_offdiag` | `QuarticBeta3Aux.lean`, `QuarticBeta3EvalHelpers.lean`, `QuarticBeta3EvalPart1.lean`, `QuarticBeta3EvalPart2.lean`, `QuarticBeta3.lean`, `MatrixEntryExpansions.lean` |

---

## Module Architecture (`Papers/arxiv-2401.14689/`)

- **Foundations & Kato–Riesz Spectral Reduction**:
  `Defs.lean`, `StokesOperators.lean`, `UnperturbedResolvent.lean`, `UnperturbedSpectrum.lean`,
  `KatoProjection.lean`, `KatoSymmetries.lean`, `KatoReduction.lean`.
- **Abstract `2 × 2` Hamiltonian-Reversible Instability & Isola Geometry**:
  `InstabilityCriteria.lean`, `InstabilityIsola.lean`, `InstabilityCurve.lean`,
  `AnalyticBigOExt.lean`, `BivariateTaylor.lean`.
- **Bivariate Operator, Projector & Reduced Hamiltonian Taylor Expansions**:
  `OperatorJets.lean`, `OperatorExpansions.lean`, `EntanglementCoeffs.lean`,
  `EntanglementEvaluation.lean`, `ProjectorJets.lean`, `ProjectorExpansions.lean`,
  `EntanglementFormulas.lean`, `ReducedOperatorExpansion.lean`.
- **Explicit Jet Evaluations & Main Theorems (`p = 2`)**:
  `QuadraticCoeffsAux.lean`, `QuadraticAndCubicCoeffs.lean`, `CubicBeta2Aux.lean`,
  `CubicBeta2.lean`, `QuarticBeta3Aux.lean`, `QuarticBeta3EvalHelpers.lean`,
  `QuarticBeta3EvalPart1.lean`, `QuarticBeta3EvalPart2.lean`, `QuarticBeta3.lean`,
  `MatrixEntryExpansions.lean`, `MainTheorem.lean`.

## Formalization Notes

### Statement Notes and Errata for `arXiv:2401.14689`

This document records minor statement discrepancies and typographical notes identified during the
Lean 4 formalization of Massimiliano Berti, Alberto Maspero, and Paolo Ventura, *"First isola of
modulational instability of Stokes waves in deep water"* (`arXiv:2401.14689`,
`PD7.tex`). None of these items affects the main results at `p = 2`
(`Theorem 1.1`, `Theorem 1.4`, `Proposition 5.1`); each item is accompanied in Lean 4 by both a
machine-checked counterexample to the literal printed formula and the corresponding sharp repaired
statement proved under standard Lean axioms.

---

### 1. Piecewise Real Analyticity Across `μ = 0` for Odd Collision Indices `p ≥ 3`

- **Location**: Section 1, equation `(WW)` prose (`PD7.tex:576`), Lemma 2.1 (`lem:Kato1`,
  `PD7.tex:764-766`, `PD7.tex:797`), and Lemma 2.3 (`tocomputematrix`, `PD7.tex:841`,
  `PD7.tex:855`) of `arXiv:2401.14689`.
- **Printed statement**: Section 1 states that `(μ, ε) ↦ L_{μ,ε} ∈ L(H^1(𝕋), L^2(𝕋))` is analytic,
  and Lemmas 2.1 and 2.3 state that for every integer `p ≥ 2` the Kato projector `P(μ, ε)`, similarity
  operator `U(μ, ε)`, and reduced matrix entries `α(μ, ε), β(μ, ε), γ(μ, ε)` are analytic on a
  two-sided rectangle `B_{δ₀}(μ̄_p) × B_{ε₀}(0)` centered at `(μ̄_p, 0)`.
- **Mathematical note**: On Fourier mode `j = 0`, the Fourier multiplier `|D + μ|` acts as
  multiplication by `|μ|`, which is affine on `[0, 1]` (`PD7.tex:580`, `grazieStrauss`) and
  on `[-1, 0]` separately, but is not differentiable across `μ = 0`. For even `p ≥ 2` (including
  the paper's primary case `p = 2`), `μ̄_p = 1/4 ∉ ℤ` so `|D + μ|` is genuinely two-sided analytic
  around `μ̄_p = 1/4`. For odd `p ≥ 3`, `μ̄_p = 0`, so two-sided differentiability at `(μ̄_p, 0)` does
  not hold, whereas one-sided real-analytic extensions hold on `[0, δ₀) × (-ε₀, ε₀)` (the Brillouin
  zone `0 ≤ μ < 1/2` of Remark 1.2) and on `(-δ₀, 0] × (-ε₀, ε₀)`.
- **Lean 4 counterexamples**:
  - `Papers.arxiv_2401_14689.not_differentiableAt_LOp_odd_muBar`
  - `Papers.arxiv_2401_14689.not_analyticAt_LOp_odd_muBar`
- **Lean 4 sharp repairs**:
  - Even `p ≥ 2` (two-sided): `Papers.arxiv_2401_14689.kato_lemma_even` and
    `Papers.arxiv_2401_14689.katoReduction_analytic_even`.
  - Odd `p ≥ 3` (one-sided right/left real-analytic extensions):
    `Papers.arxiv_2401_14689.kato_lemma_right`, `Papers.arxiv_2401_14689.kato_lemma_left`,
    `Papers.arxiv_2401_14689.katoReduction_analytic_right`, and
    `Papers.arxiv_2401_14689.katoReduction_analytic_left`.

---

### 2. Degree Index in `\mathcal{B}_{1,n}^{[\kappa]}` (`paritymatters` and Lemma 4.3 `entexp2`)

- **Location**: Section 4, equation `(paritymatters)` (`PD7.tex:1710-1714`) and Lemma 4.3
  (`lem:entexp`, equation `(entexp2)`, `PD7.tex:1745-1747`) of `arXiv:2401.14689`.
- **Printed statement**: For `i = 1` and `n = 1, 2, 3`, equations `(paritymatters)` and `(entexp2)`
  write `\mathcal{B}_{1,n}^{[\kappa]}` and its entanglement coefficient with `p_{n-1}^{[\kappa]}
  \delta \varepsilon^{n-1}` under the parity/support condition `\kappa \not\equiv n \pmod 2` and
  `|\kappa| \le n - 1` (which would vanish identically at `n = 1` and shift total homogeneous
  degree from `1 + n` to `n`).
- **Mathematical note**: Under the bivariate jet convention `A_{i,n} = \frac{1}{i! n!}
  (\partial_\mu^i \partial_\varepsilon^n A)(\underline{\mu}, 0) \delta^i \varepsilon^n`
  (`PD7.tex:1343`, `notazione`) and the explicit operator expansions `(B2sano)`–`(B4sano)`
  (`PD7.tex:1396-1409`), `\mathcal{B}_{1,n}` has homogeneous `(δ, ε)`-bidegree `(1, n)` and carries
  `p_n^{[\kappa]} \delta \varepsilon^n` supported on `\kappa \equiv n \pmod 2` with `|\kappa| \le n`
  (matching `(cB evodd)` at `PD7.tex:1415-1420` and the paper's own evaluation of `Θ` via
  `\mathcal{B}_{1,2}^{[2]}` and `p_2^{[2]} = -2` at `PD7.tex:2165`).
- **Lean 4 counterexample**:
  - `Papers.arxiv_2401_14689.entCoeff_BJetMode_one_two_ne_literal_entexp2` (showing that at
    `(n, \kappa, j, \sigma', \sigma, \delta, \varepsilon) = (2, 2, 0, +, -, 1, 1)`, the literal
    printed formula evaluates to `0`, whereas `\mathcal{B}_{1,2}^{[2]}(0, -; 2, +) = -i / \sqrt{3}
    \ne 0`).
- **Lean 4 sharp repairs**:
  - `Papers.arxiv_2401_14689.entCoeff_BJetModeOp_one_succ`,
    `Papers.arxiv_2401_14689.entCoeff_BJetMode_one_succ`, and
    `Papers.arxiv_2401_14689.entCoeff_BJetMode_one_succ_ite`.

---

### 3. Omitted Imaginary Unit `i` on the Right-Hand Side of `(TCabc)` in Proposition 5.1

- **Location**: Section 5, Proposition 5.1 (`expbT`, equation `(TCabc)`,
  `PD7.tex:1913-1915`) of `arXiv:2401.14689`.
- **Printed statement**: Equation `(TCabc)` writes
  `i \beta_2 \delta \varepsilon^2 := (\mathfrak{B}_{1,2} f_0^-, f_2^+) = -\frac{1}{2\sqrt{3}} \delta
  \varepsilon^2` and
  `i \beta_3 \varepsilon^4 := (\mathfrak{B}_{0,4} f_0^-, f_2^+) = -\frac{39\sqrt{3}}{512}
  \varepsilon^4`.
- **Mathematical note**: By Lemma 2.3 (`tocomputematrix`, `PD7.tex:845-855`), `\beta(\mu, \varepsilon)`
  is real-valued and `(\mathfrak{B}(\mu, \varepsilon) f_0^-, f_2^+) = i \beta(\mu, \varepsilon)` is
  purely imaginary. As derived in Section 5 (`PD7.tex:2195` and `PD7.tex:2543`), the scalar products
  equal `-\frac{i}{2\sqrt{3}} \delta \varepsilon^2` and `-\frac{39\sqrt{3}}{512} i \varepsilon^4`,
  giving the real coefficients `\beta_2 = -\frac{1}{2\sqrt{3}}` and
  `\beta_3 = -\frac{39\sqrt{3}}{512}` used in Theorems 1.1 and 1.4.
- **Lean 4 counterexamples**:
  - `Papers.arxiv_2401_14689.sesqForm_kBJetOp_one_two_ne_real_rhs`
  - `Papers.arxiv_2401_14689.sesqForm_kBJetOp_zero_four_ne_real_rhs`
- **Lean 4 sharp repairs**:
  - `Papers.arxiv_2401_14689.sesqForm_kBJetOp_one_two_offdiag`,
    `Papers.arxiv_2401_14689.sesqForm_kBJetOp_zero_four_offdiag`, and
    `Papers.arxiv_2401_14689.prop_expbT`.

---

### Minor Source Typographical Notes (Proof Prose Only)

The following proof-internal display typos in `PD7.tex` have no effect on any theorem statement:

- `PD7.tex:1754-1759`: writes `\mathcal{B}_{0,1}^{[0]}` in place of `\mathcal{B}_{1,0}^{[0]}` inside
  the proof of `(entexp0)`.
- `PD7.tex:2189`: prints `\mathcal{B}_{1,2}^{[+1]}` in the first factor of `IVb` where the expansion
  from `PD7.tex:2116` uses `\mathcal{B}_{0,1}^{[+1]}`, evaluating to `-5 i / (16 \sqrt{3})` as
  stated in `PD7.tex:2190`.
- `PD7.tex:2220-2226`: minor subscript/summand display typos in the proof of Proposition 5.1
  (computation of `β₃`: `\ell_1` for `\ell_{p+1}`, omitted ellipsis in `(nodelta)`, and repeated
  `\mathcal{B}_2 \widehat{P}_2` in place of `\mathcal{B}_3 P_1, \mathcal{B}_1 \widehat{P}_3`).
