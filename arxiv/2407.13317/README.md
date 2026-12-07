# Gravitation as a Statistical Theory on the Light Cone (`arXiv:2407.13317v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Gravitation as a Statistical Theory on the Light Cone*
- **Author(s)**: José M. Isidro, Claudio F. Paganini, Alessandro Pesci
- **Copyright**: Copyright © 2024 José M. Isidro, Claudio F. Paganini, Alessandro Pesci (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.13317 (`arXiv:2407.13317v1`); arXiv gr-qc (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, lemmas, propositions, theorems, and corollaries of Isidro, Paganini, and Pesci (*Gravitation as a Statistical Theory on the Light Cone*, `arXiv:2407.13317v1`, `main.tex`) in Lean 4 under `namespace Papers.arxiv_2407_13317` using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external megatheorems.

Where the paper contains non-mathematical sections (the conceptual introduction in Section 1, the narrative summary and open research outlook in Section 7, and three mathematical divergences documented in [Formalization Notes](#formalization-notes)), all mathematical content—including the expectation-perturbation identity `(7.2)` in Section 7.2, formalizing counterexamples for the three formalization-note items, and proving their corrected sharp hypotheses—is verified in the modules below.

## Module Map

- `Papers/arxiv_2407_13317.lean` — Root entry module re-exporting all nine paper modules.
- `Papers/arxiv_2407_13317/LightConeGeometry.lean` — Section 2: null geodesics, Past Light Cone Bundle (PLCB), Past Celestial Sphere Bundle (PCSB), smooth embedded submanifold structure (`isEmbeddedSubmanifold_plcbSet`, `isEmbeddedSubmanifold_pcsbSet`), tetrad null parameterization, global factorization $\mathcal{L} \cong \mathbb{R}_+ \times \mathcal{S}$, and 4D Minkowski realization.
- `Papers/arxiv_2407_13317/LightConeProbability.lean` — Appendix A and Section 4: positivity lemma, fiber probability measures `densityToFiberMeasure`, expectation `lightConeExpectation`, gravitational dissipation tensor `gravitationalDissipation` (Definition 3.1), past-timelike expectation theorem (Lemma 4.2), orthonormal frame alignment (Corollary 4.3), coordinate vs. pushforward radial rescaling (Lemma 4.4 discussion), order-`n` degeneracy (Definition 4.6), and sharp hyperplane/density positive-definiteness criteria (`gravitationalDissipation_posDef_iff`, `not_posDef_of_isDegenerateOfOrder`, `gravitationalDissipation_posDef_of_density`).
- `Papers/arxiv_2407_13317/RegularizationDistributions.lean` — Appendix B, Section 7.2 (`(7.2)`), and Lemma 4.4 counterexample: explicit radial Dirac shell (`P₀`), hard cutoff (`P₁`), and exponential `iε` (`P₂`) regularizations, normalization, finite second moments, expectation vectors, spacetime-dependent `ε(x)` densities `χ₀, χ₁, χ₂`, signed perturbation linearity, and the explicit 4D Minkowski counterexample `rescaledDensity_not_probability_and_not_unit_expectation`.
- `Papers/arxiv_2407_13317/ModifiedMeasureAction.lean` — Section 6 (Eqs. `(6.1)`–`(6.2)`): antisymmetrized coordinate density `Φ(A)`, exterior derivative identity `dA = Φ(A) d⁴x`, intrinsic top-form MMT action `mmtFormAction`, Stokes shift invariance (`L_m ↦ L_m + C`), `δA` Euler-Lagrange constancy lemma, and global bridge `modifiedMeasureRatio` (`χ = Φ(A) / √|g|`) relating `integralTopForm` and `g.volume`.
- `Papers/arxiv_2407_13317/PLCBModifiedMeasure.lean` — Section 6 (Definition 6.1, Eqs. `(6.3)`–`(6.10)`): coordinate and intrinsic PLCB gravitational state densities `gravitationalStateDensity` and `fiberStateDensity`, Lorentz-tetrad frame independence, Fubini reduction from PLCB action to MMT scalar and 4-form actions, and volume-constrained Euler-Lagrange constancy `(-1 / κ) R + L_m = M_const`.
- `Papers/arxiv_2407_13317/EinsteinBianchi.lean` — Sections 3 and 5: Lorentzian past-lightlike and fixed-norm timelike polarization lemmas, Einstein tensor and field equations, twice-contracted second Bianchi identity `2 div_g Ric = d R` (`div_g G = 0`), Jacobson null-ray Einstein recovery with integration constant `Λ`, and 4D Minkowski flatness.
- `Papers/arxiv_2407_13317/EinsteinObservations.lean` — Section 3 (Padmanabhan pure-state Dirac limit), Section 5 (Eqs. `(5.1)`–`(5.9)`): tensor contractions, pure-state vs. mixed-state thermodynamic comparison, constrained expectation variation and formal integration constant `G`, trace-eliminated Einstein equations, cosmological-constant variance contraction identities (`contractDissipation_div_lamAvg_sq_eq_cosmological`, `contractDissipation_normalizedState_eq_cosmological`), regular-tetrahedron Minkowski counterexample (`exists_nonDegenerate_not_posDef_minkowski`), and Minkowski cosmological witness.
- `Papers/arxiv_2407_13317/ModifiedMeasureGravity.lean` — Section 6 (Eqs. `(6.11)`–`(6.13)`): pseudo-Riemannian gradient, covariant Hessian, d'Alembertian wave operator, Bochner/Ricci commutator identity, MMT field equations `IsMMTFieldEquations`, trace equivalence with `(-1 / κ) R + L_m = M_const`, GR reduction under `χ = const`, stress-energy divergence non-conservation identity, and explicit non-conserved 4D Minkowski witness.
- `Papers/arxiv_2407_13317/UnimodularGravity.lean` — Section 6.1 (Eqs. `(6.14)`–`(6.15)`): covariant two-measure Unimodular Gravity action, volume-preserving and covariant shift invariance (`ugTwoMeasureAction_shift_invariant`, `ugTwoMeasure_setIntegral_shift_invariant`, `ugTwoMeasureAction_shift_compensation`, `ugTwoMeasure_deltaA_shift_invariant`), `δA` and `δΛ` Euler-Lagrange equations with simultaneous 4D Minkowski non-vacuity witness (`exists_ugTwoMeasure_stationary_minkowski`), PLCB constrained and two-measure unimodular formulations, literal unconstrained-`δΛ` counterexample (`exists_ugLiteral_stationarity_without_const_chi`), and infinite annular family of distinct PLCB measures sharing identical `χ(x)` and `⟨n⟩(x)` (`exists_plcbMeasures_same_density_and_expectation`).

## Companion Shared Modules

Reusable Lorentzian geometry infrastructure introduced alongside this paper lives in:
- `PaperLib/Geometry/Lorentzian/LightConeBundle.lean`
- `PaperLib/Geometry/Lorentzian/LorentzTetrad.lean`

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via scoped `lake build`, `runLinter`, and `module-system`.

## Formalization Notes

### Source Clarifications and Divergences: `arXiv:2407.13317v1`

This note records claims in *Gravitation as a Statistical Theory on the Light Cone* by José M. Isidro, Claudio F. Paganini, and Alessandro Pesci (`arXiv:2407.13317v1`, `main.tex`) that fail as literally stated under the paper's stated hypotheses, together with verified counterexamples and sharp repairs in `Papers/arxiv_2407_13317/`.

### 1. Radial Coordinate Rescaling Without Jacobian Factor (Section 4, Lemma 4.4, `main.tex` lines 349–365)

- **Compiled claim**: Given a non-concentrated probability density $P(\lambda, \bar{k})$ on $\mathbb{R}_+ \times S^2$ with adapted expectation $\langle n^\mu \rangle_{\mathcal{L}(P)} = \lambda_{\mathrm{avg}} e_0^\mu$, the proof introduces the unscaled coordinate substitution $\tilde{P}(\lambda, \bar{k}) := P(\alpha \lambda, \bar{k})$ ($\alpha > 0$), evaluates $\langle n^\mu \rangle_{\mathcal{L}(\tilde{P})} = (\lambda_{\mathrm{avg}} / \alpha^2) e_0^\mu$, and sets $\alpha^2 = \lambda_{\mathrm{avg}}$ to normalize the expectation to $e_0^\mu$.
- **Discrepancy**: Defining $\tilde{P}(\lambda, \bar{k}) = P(\alpha \lambda, \bar{k})$ without the radial Jacobian factor $\alpha$ changes the total mass to
  $$\int_{\mathbb{R}_+ \times S^2} P(\alpha \lambda, \bar{k})\, d\lambda\, d\Omega = \alpha^{-1} \int_{\mathbb{R}_+ \times S^2} P(\tilde{\lambda}, \bar{k})\, d\tilde{\lambda}\, d\Omega = \alpha^{-1},$$
  so $\tilde{P}$ is not a probability measure unless $\alpha = 1$. Conversely, the probability-preserving pushforward $d\tilde{P}(n^\mu) = dP(\alpha n^\mu)$ (which corresponds to $\alpha P(\alpha \lambda, \bar{k})$ in coordinates) scales the expectation by $\alpha^{-1}$ rather than $\alpha^{-2}$, giving unit timelike expectation at $\alpha = \lambda_{\mathrm{avg}}$ rather than $\alpha = \sqrt{\lambda_{\mathrm{avg}}}$.
- **Formalization**:
  - Counterexample (`Papers/arxiv_2407_13317/RegularizationDistributions.lean`): `rescaledDensity_not_probability_and_not_unit_expectation` instantiates the exponential density `expDensity (1 / 2)` on 4D Minkowski spacetime (`λ_avg = 2`, $\alpha = \sqrt{2}$), proving both that `rescaledDensity (√2) _ P` fails `IsProbabilityMeasure` (total integral `(√2)⁻¹ ≠ 1`) and that the probability-preserving pushforward `rescaledMeasure (√2) _ μ` has `⟨n⟩ = √2 • e₀` (`g(⟨n⟩, ⟨n⟩) = -2 ≠ -1`), while `normalizeLightConeMeasure` with $\alpha = \lambda_{\mathrm{avg}} = 2$ yields a normalized probability measure.
  - General scaling identities (`Papers/arxiv_2407_13317/LightConeProbability.lean`): `integral_rescaledDensity`, `integral_rescaledDensity_mul_lambda`, `lightConeExpectation_rescaledMeasure`, and `isNormalizedState_normalizeLightConeMeasure`.

### 2. Non-Degeneracy Does Not Imply Strict Positive Definiteness of $\sigma(P)$ (Section 4, Theorem 4.7, `main.tex` lines 384–407)

- **Compiled claim**: Theorem 4.7 states that for any probability measure $P(\lambda, \bar{k})$ that is non-degenerate in the sense of Definition 4.6 (neither supported orthogonal to a nonzero spatial vector $k_0 \in S^2$ nor supported on a constant radial shell $\lambda = \lambda_0$ when $\dim \mathrm{span}\{k_i\}^\perp \ge 1$), the variance/dissipation tensor $\sigma(P)^{\mu\nu} = \langle n^\mu n^\nu \rangle - \langle n^\mu \rangle \langle n^\nu \rangle$ is strictly positive definite.
- **Discrepancy**: Definition 4.6 rules out homogeneous linear hyperplanes in $\mathbb{R}^3$ (`⟪k, v⟫ = 0`) and constant-radius shells (`λ = λ_0`), which suffices for positive definiteness on the frame basis covectors $e^0, e^1, e^2, e^3$ separately, but does not prevent the measure from concentrating on an inhomogeneous tilted affine hyperplane $\eta_\mu n^\mu = c$ (`c ≠ 0`) with $\eta = e^0 + \sum_i \beta_i e^i$ (`\|\beta\| < 1`). Along any such covector $\eta \neq 0$, $\sigma(P)(\eta, \eta) = \mathrm{Var}_P(\eta_\mu n^\mu) = 0$.
- **Formalization**:
  - Counterexample (`Papers/arxiv_2407_13317/EinsteinObservations.lean`): `exists_nonDegenerate_not_posDef_minkowski` constructs an explicit 4-point regular-tetrahedron probability measure `tetraMeasure` on `PastLightConeFiber (minkowskiTimeOrientation 3) 0` with non-constant radial values $\lambda_m = (1 + \frac{1}{2} k_{m,0})^{-1}$ and weights $w_m = \frac{1}{4} (1 + \frac{1}{2} k_{m,0})$, proves `IsProbabilityMeasure`, `IsNormalizedState (minkowskiFrame 3 0)`, and `¬ IsDegenerateOfOrder ... n` for every `n ≥ 1`, yet proves `gravitationalDissipation tetraMeasure (e^0 + (1/2) e^1) (e^0 + (1/2) e^1) = 0`.
  - Sharp repairs (`Papers/arxiv_2407_13317/LightConeProbability.lean`): `gravitationalDissipation_posDef_iff` characterizes strict positive definiteness as non-concentration almost everywhere on every affine hyperplane `ω v.val = c` (`ω ≠ 0`), and `gravitationalDissipation_posDef_of_density` proves unconditional strict positive definiteness for every nonnegative integrable density $P(\lambda, \bar{k})$ with integral $1$ and finite radial second moment.

### 3. Unconstrained $\delta\Lambda$ Variation in Constrained PLCB Unimodular Gravity (Section 6.1, Eqs. `(6.14)`–`(6.15)`, `main.tex` lines 516–525)

- **Compiled claim**: In Section 6.1, Eqs. `(6.14)`–`(6.15)` formulate unimodular gravity as minimizing $S = \int d^4x\,\sqrt{-g}\langle R + 2\Lambda + \mathcal{L}_m \rangle_{\mathcal{L}}$ subject to the constraint $\int d^4x\,\sqrt{-g}\langle \Lambda \rangle_{\mathcal{L}} = \text{const.}$, and the text states that varying the constraint with respect to $\Lambda$ forces the state density $\chi(x)$ to be constant.
- **Discrepancy**: For an unconstrained scalar perturbation $\delta\Lambda$, varying $S[\Lambda]$ gives $\int_M 2\,\delta\Lambda(x)\,\chi(x)\,dV_g = 0$, while the linearized constraint $\delta\left(\int_M \Lambda(x)\,\chi(x)\,dV_g\right) = \int_M \delta\Lambda(x)\,\chi(x)\,dV_g = 0$ already imposes the identical integral equation, leaving $\chi$ completely undetermined whenever $\chi$ varies over $M$. Either passing to volume-preserving variations $\int_M \delta\Lambda\,dV_g = 0$ on Eq. `(6.15)` (`ugPLCB_deltaLambda_const_chi`) or coupling the PLCB constraint to the unweighted metric volume action in the two-measure form `ugPLCBTwoMeasureAction` (`ugPLCBTwoMeasure_deltaLambda_ratio_one`) recovers constancy of $\chi(x)$.
- **Formalization**:
  - Counterexample (`Papers/arxiv_2407_13317/UnimodularGravity.lean`): `exists_ugLiteral_stationarity_without_const_chi` constructs a smooth positive state weight $P(x, \lambda, k) = \chi(x)\,\mathbf{1}_{(0,1]}(\lambda)/(4\pi)$ on 4D Minkowski spacetime with $\chi(x) = 1 + e^{-(x_0^2 + \|\vec{x}\|^2)}$ (`χ(0) ≠ χ(1)`), proving that the unconstrained $\delta\Lambda$-variation `ugPLCBAction g 0 δΛ 0 P - 2 * ugPLCBConstraint g δΛ P` vanishes identically for every compactly supported continuous `δΛ` despite `χ` being non-constant.
  - Corrected formulations (`Papers/arxiv_2407_13317/UnimodularGravity.lean`): `ugPLCB_deltaLambda_const_chi` (volume-preserving variations $\int \delta\Lambda\,dV_g = 0$ force $\chi(x) = \chi(y)$) and `ugPLCBTwoMeasure_deltaLambda_ratio_one` (unconstrained variations of the two-measure PLCB action force $\chi(x) = 1$).
