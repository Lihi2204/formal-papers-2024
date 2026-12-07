# Formalization of `arXiv:2409.06469v1`: Quantitative Quantum Zeno and Strong Damping Limits in Strong Topology

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Quantitative Quantum Zeno and Strong Damping Limits in Strong Topology*
- **Author(s)**: Robert Salzmann
- **Copyright**: Copyright © 2024 Robert Salzmann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.06469 (`arXiv:2409.06469v1`, submitted `2024-09-10`, categories `quant-ph`, `math-ph`, `math.FA`, `math.MP`; no DOI).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode). No separate upstream `NOTICE` file is present in `arXiv:2409.06469v1`.
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, constructions, lemmas, propositions, theorems, corollaries, and remarks of `arXiv:2409.06469v1` are formalized in Lean 4 (`v4.36.0`, `module` system) strictly inside `namespace Papers.arxiv_2409_06469`. Every declaration compiles with zero `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) only, with zero megatheorems, zero conditional conjecture axioms, and zero omitted theorems.

Four minor typographical/definitional errata in the compiled LaTeX source (each localized to an isolated definition, overlap formula, footnote formula, or parenthesization) are documented with standard-Lean-axioms counterexamples and repaired formulations in [Formalization Notes](#formalization-notes).

## Canonical Shared Carriers

- **Complex Banach spaces & bounded operator semigroups**: `X →L[ℂ] X` and `NormedSpace.exp` (`Mathlib`); `TauCeti.Semigroups.StronglyContinuousSemigroup`, `TauCeti.Semigroups.ContractionSemigroup`, `IsComplexLinear`, `complexGenerator`, and `rescale` (`TauCeti` and `PaperLib.Analysis.Semigroups.{Constructions,ResolventPerturbation,Duhamel}`).
- **Hilbert spaces, trace-class operators, quantum channels & partial trace**: `lp`, `HilbertBasis` (`Mathlib`); `TauCeti.TraceClassEnd`, `TauCeti.traceClassRankOne`, `TauCeti.traceClassTraceCLM`, `TauCeti.traceClassAdjointLIE`, `TauCeti.IsTraceClassPositive`, `TauCeti.IsDensityState`, `TauCeti.IsTraceClassCP`, `TauCeti.IsTracePreserving`, `TauCeti.IsTraceClassCPTP`, and `TauCeti.unitaryConjCLM` (`TauCeti` and `PaperLib.Analysis.OperatorIdeal.LindbladSemigroup.{Bimodule,CompletelyPositive}`, `PaperLib.Analysis.OperatorIdeal.PartialTrace`, `PaperLib.Analysis.Spectral.LebesgueDecomposition.SelfAdjoint`).

## Module Map

The top-level barrel [`Papers/arxiv_2409_06469.lean`](Papers/arxiv_2409_06469/) exports all 13 modules:

| Module | Main Formalized Content & Source Labels |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2409_06469/Defs.lean) | Contractions (`IsContraction`), `fixedSubspace`, `cesaroMean`, strong/uniform power convergence & mixing (`IsStronglyPowerConvergentTo`, `IsUniformlyPowerConvergentTo`, `IsStronglyMixingTo`, `IsUniformlyMixingTo`), speeds (`uniformPowerSpeed`, `powerSpeed`, `mixingSpeed`), `discreteSimplex`, `discreteSimplexInterior`, `genBinomProd`, `effectiveBinomOp`, `effectiveZenoOp`, `zenoProd`, `perturbedSemigroup`, `dampedSemigroup`, `dampedEvolution`, quantitative suprema (`sSupBino`, `sSupZeno`, `vSupDamp`). |
| [`DiscreteSimplex.lean`](Papers/arxiv_2409_06469/DiscreteSimplex.lean) | Stars-and-bars cardinalities (`card_discreteSimplex_eq_choose`, `card_discreteSimplexInterior_eq_choose`), Lemma 6.1 (`lem:cardinality`: `tendsto_card_discreteSimplex_div`, `abs_card_discreteSimplex_sub_interior_div_le`), and discrete-simplex binomial expansion (`genBinomProd_eq_pow_add_sum_simplexOpSum`). |
| [`BinomialProduct.lean`](Papers/arxiv_2409_06469/BinomialProduct.lean) | Fixed-point projection laws (`comp_eq_of_isStronglyPowerConvergentTo`), Cesàro mean convergence (`tendsto_cesaroMean_of_isStronglyPowerConvergentTo`), norm binomial projection limit (`tendsto_genBinomProd_proj_norm`), Lemma 6.2 (`lem:ZenoWorkhorse`: `zenoWorkhorse_bound`, `tendstoUniformlyOn_simplexOpSum`), and Theorem 3.1 (`thm:StrongBinoFormula`: `norm_genBinomProd_sub_effectiveBinomOp_le`, `tendstoUniformlyOn_genBinomProd`). |
| [`DuhamelSemigroup.lean`](Papers/arxiv_2409_06469/DuhamelSemigroup.lean) | Joint continuity (`continuous_contraction_realOperator_uncurry`), mixing limit projection & generator kernel (`comp_eq_of_isStronglyMixingTo`, `ker_complexGenerator_eq_range_of_isStronglyMixingTo`), `mixingSpeed` API, rescaling (`dampedEvolution_eq_rescale`), Duhamel representation (`dampedEvolution_sub_eq_integral`), and `norm_discreteDeriv_dampedEvolution_sub_duhamelLimOp_le`. |
| [`QuantumZeno.lean`](Papers/arxiv_2409_06469/QuantumZeno.lean) | Zeno-to-binomial reduction (`zenoProd_eq_genBinomProd`), discrete-derivative Taylor bound (`norm_discreteDeriv_exp_sub_le`), and Theorem 4.1 (`thm:StrongZenoGeneralQuant`: `norm_zenoProd_sub_effectiveZenoOp_le_ennreal`, `norm_zenoProd_sub_effectiveZenoOp_le`, `tendsto_zenoProd`). |
| [`StrongDamping.lean`](Papers/arxiv_2409_06469/StrongDamping.lean) | Theorem 4.2 (`thm:StrongDamping`: `norm_dampedEvolution_sub_effectiveZenoOp_le_ennreal`, `norm_dampedEvolution_sub_effectiveZenoOp_le`, `tendsto_dampedEvolution`). |
| [`UniformLimits.lean`](Papers/arxiv_2409_06469/UniformLimits.lean) | Exponential decay under uniform convergence (`exists_exp_decay_of_isUniformlyPowerConvergentTo`, `exists_exp_decay_of_isUniformlyMixingTo`), Theorem 5.1 (`thm:UniformZenoGeneralQuant`: `norm_zenoProd_sub_effectiveZenoOp_le_log_div`, `tendsto_zenoProd_norm`), and Theorem 5.3 (`thm:UniformStrongDamping`: `norm_dampedEvolution_sub_effectiveZenoOp_le_log_div`, `tendsto_dampedEvolution_norm`). |
| [`CoherentState.lean`](Papers/arxiv_2409_06469/CoherentState.lean) | Number operator (`numberOperator`, `particleNumber`, `particleNumberPlusOne`), coherent vectors/states (`coherentVec`, `inner_coherentVec`, `coherentState`, `vacuumState`, `vacuumProj`), pure-state trace distance (`norm_traceClassRankOne_self_sub_self`), resolution of identity (`eq:CoherenIdent`: `integrable_inner_coherentVec_mul_inner`, `integral_inner_coherentVec_mul_inner`, `tendsto_integral_closedBall_coherentState_apply`), density & uniqueness (`dense_span_range_coherentVec`, `ext_of_coherentState`), and errata counterexamples `coherentVec_overlap_errata_counterexample`, `unnormalized_coherent_series_norm_ne_one`. |
| [`AttenuatorBasics.lean`](Papers/arxiv_2409_06469/AttenuatorBasics.lean) | Kraus operators & trace-norm sum (`attenuatorKraus`, `hasSum_attenuatorKraus`), CPTP attenuator channel (`attenuatorChannel`, `isTraceClassCPTP_attenuatorChannel`, `attenuatorChannel_coherentState`, `existsUnique_attenuatorChannel`), Lemma 5.4 (`lem:AttBasics`: `attenuatorStinespring`, `exists_tmul_of_partialTraceSnd_eq_rankOne`, `existsUnique_envIsometry_attenuatorStinespring`, `existsUnique_envIsometry_attenuatorStinespring_of_coherentState`, `existsUnique_envIsometry_attenuatorStinespring_of_norm_eq_one`), semigroup property (`attenuatorChannel_mul`), and uniform discontinuity (`norm_attenuatorChannel_sub_eq_two`, `eq:AttNotUniformCont`). |
| [`AttenuatorMixing.lean`](Papers/arxiv_2409_06469/AttenuatorMixing.lean) | Strong continuity (`continuousOn_attenuatorChannel`), Lemma 5.5 (`lem:AttenMixing`: `enorm_attenuatorChannel_sub_vacuumProj_le`, `norm_attenuatorChannel_sub_vacuumProj_le`), `attenuatorSemigroup`, strong vs. non-uniform convergence (`isStronglyPowerConvergentTo_attenuatorChannel`, `not_isUniformlyPowerConvergentTo_attenuatorChannel`, `isStronglyMixingTo_attenuatorSemigroup`, `not_isUniformlyMixingTo_attenuatorSemigroup`), and exponential speed bounds (`powerSpeed_attenuatorChannel_le`, `mixingSpeed_attenuatorSemigroup_le`). |
| [`TraceClassDecomp.lean`](Papers/arxiv_2409_06469/TraceClassDecomp.lean) | Cartesian & spectral Jordan decompositions (`traceClassRealPart`, `traceClassImagPart`, `exists_pos_sub_pos_of_adjoint_eq`, `exists_four_positive_decomp_traceClass`), footnote counterexample `not_isSelfAdjoint_sub_adjoint_div_two`, Arazy's Radon–Riesz property (`tendsto_traceClass_iff_tendsto_norm_and_weak`), and weak-to-strong CPTP Zeno/damping corollaries (`tendsto_zenoProd_of_isWeaklyPowerConvergentTo_cptp`, `tendsto_dampedEvolution_of_isWeaklyMixingTo_cptp`). |
| [`AttenuatorZeno.lean`](Papers/arxiv_2409_06469/AttenuatorZeno.lean) | Sublinearity of speeds (`powerSpeed_add_le`, `mixingSpeed_add_le`, etc.), Proposition 5.6 (`prop:AttZenoDamp`) and Example 1.1 (`ex:Atten`: `tendsto_zenoProd_attenuatorChannel`, `tendsto_dampedEvolution_attenuatorSemigroup`, `norm_zenoProd_sub_effectiveZenoOp_attenuator_le`, `norm_dampedEvolution_sub_effectiveZenoOp_attenuator_le`), `particleNumber_coherentState`, and erratum counterexample `attenuatorChannel_apply_pow_sub_vacuumProj_errata`. |
| [`AttenuatorRemark.lean`](Papers/arxiv_2409_06469/AttenuatorRemark.lean) | Duhamel derivative at `t = 0+` (`tendsto_duhamel_inv_smul_sub_atZero`), Remark 5.7 (`rem:AttZeno`: `hermiticityAndTraceless_of_dampedSemigroup`, `exists_jordan_parts_vacuum_of_dampedSemigroup_cptp`, `norm_zenoProd_attenuatorChannel_density_le`, `norm_dampedEvolution_attenuatorSemigroup_density_le`, `tendsto_zenoProd_attenuatorChannel_density`, `tendsto_dampedEvolution_attenuatorSemigroup_density`), and joint non-vacuity witness `exists_attenuator_zeno_damping_witness`. |

## Minor LaTeX Typos and Illustrative Figure Note

The following minor typographic discrepancies and illustrative plot details in the source TeX do not affect mathematical truth after standard reading and are noted here for reference (see [Formalization Notes](#formalization-notes) for substantive formula/inequality errata):

1. **Missing closing parenthesis (`General_Bino_Formel_and_Application.tex:723,729`)**: The exponential prefactor `e^{t \Tr(\cL(\kb{0})}` is missing a closing `)` around `\cL(\kb{0})`.
2. **Duplicate lower-bound quantifier (`General_Bino_Formel_and_Application.tex:726,732`)**: The text writes `for all \gamma \ge 2` before the display and `for all \gamma \ge e` immediately after it. As in Theorems 4.2 and 5.3 and the preceding lines of Proposition 5.6, `norm_dampedEvolution_sub_effectiveZenoOp_attenuator_le` proves the bound for all `γ ≥ 2` (which subsumes `γ ≥ e`).
3. **Missing opening parenthesis (`General_Bino_Formel_and_Application.tex:739,743`)**: The particle-number factor prints `\Tr(N +\1)\rho)` with a missing opening `(` before `N + 1`.
4. **Illustrative simplex plot (`Simplex.jpg`, `General_Bino_Formel_and_Application.tex:822-827`, )**: The figure titled `Simplex I_{30,2}(3,4,1)` illustrates the region `i₁ ≥ 3`, `i₂ ≥ 4`, `i₁ + i₂ ≤ 29` (with upper vertices at `(3, 26)` and `(25, 4)`), whereas the formal definition `\eqref{eq:Ink}` (`General_Bino_Formel_and_Application.tex:792`) gives `i₁ + i₂ ≤ n - k - N_{k+1} = 30 - 2 - 1 = 27` (`N₃ = 1`, vertices `(3, 24)` and `(23, 4)`). The Lean formalization (`discreteSimplexInterior`) follows `\eqref{eq:Ink}` and Lemma 6.1 (`lem:cardinality`).

## Formalization Notes

This note records minor localized discrepancies identified during the Lean 4 formalization of Robert Salzmann, *Quantitative Quantum Zeno and Strong Damping Limits in Strong Topology* (`arXiv:2409.06469v1`). Each item is repaired in the main Lean formalization (allowing all downstream theorems in the paper to be proved cleanly under standard Lean axioms), and the literal printed statement is refuted by an explicit standard-Lean-axioms counterexample theorem inside `namespace Papers.arxiv_2409_06469`.

### 1. Missing Square Root in Coherent-State Definition (`ex:Atten`)

- **Source location**: `Zeno_Intro_Mainresults.tex:96` (, `arXiv:2409.06469v1`).
- **Printed formula**: The introductory coherent-state expansion writes
  $$|\alpha\rangle = e^{-|\alpha|^2/2} \sum_{m=0}^{\infty} \frac{\alpha^m}{m!} |m\rangle,$$
  omitting the square root on `m!` (whereas `General_Bino_Formel_and_Application.tex:476` writes `\sqrt{m!}` correctly).
- **Verified counterexample**: [`Papers.arxiv_2409_06469.unnormalized_coherent_series_norm_ne_one`](Papers/arxiv_2409_06469/CoherentState.lean#L353-L397) constructs `ψ = e^{-1/2} ∑_{m=0}^∞ (1 / m!) |m⟩` in `ℓ²(ℕ, ℂ)` at `α = 1` and proves `‖ψ‖ < 1` and `‖ψ‖ ≠ 1`, showing that the series without `√(m!)` is not a normalized state vector.
- **Repaired formalization**: `Papers.arxiv_2409_06469.coherentVec` uses coefficients `exp(-‖α‖^2 / 2) * (α^m / √(m!))`, matching `General_Bino_Formel_and_Application.tex:476` and satisfying `‖coherentVec b α‖ = 1` (`norm_coherentVec`).

### 2. Missing Factor `1 / 2` in Coherent-State Overlap Formula (`eq:CoherentOverlap`)

- **Source location**: `General_Bino_Formel_and_Application.tex:481` (`\eqref{eq:CoherentOverlap}`, `arXiv:2409.06469v1`).
- **Printed formula**: The overlap identity prints
  $$\langle \alpha | \beta \rangle = e^{-(|\alpha|^2 + |\beta|^2 - 2 \alpha^* \beta)},$$
  omitting the factor `1 / 2` in the exponent.
- **Verified counterexample**: [`Papers.arxiv_2409_06469.coherentVec_overlap_errata_counterexample`](Papers/arxiv_2409_06469/CoherentState.lean#L339-L349) proves on `ℓ²(ℕ, ℂ)` at `α = 1`, `β = 0` that `⟪coherentVec b 1, coherentVec b 0⟫_ℂ ≠ Complex.exp (-1)`.
- **Repaired formalization**: [`Papers.arxiv_2409_06469.inner_coherentVec`](Papers/arxiv_2409_06469/CoherentState.lean#L274-L292) proves the exact identity `⟪coherentVec b α, coherentVec b β⟫_ℂ = Complex.exp (-(((‖α‖^2 + ‖β‖^2 : ℝ) : ℂ) - 2 * star α * β) / 2)`.

### 3. Missing Imaginary Unit in Trace-Class Imaginary Part (`prop:AttZenoDamp` Footnote)

- **Source location**: `General_Bino_Formel_and_Application.tex:733` (footnote inside , `arXiv:2409.06469v1`).
- **Printed formula**: In the Cartesian decomposition `x = Re(x) + i Im(x)` into self-adjoint components, the footnote defines
  $$\Im(x) \coloneqq \frac{x - x^*}{2},$$
  omitting the factor `i` in the denominator (it should be `(x - x^*) / (2 i) = (-i / 2) • (x - x^*)`).
- **Verified counterexample**: [`Papers.arxiv_2409_06469.not_isSelfAdjoint_sub_adjoint_div_two`](Papers/arxiv_2409_06469/TraceClassDecomp.lean#L159-L203) takes `x = i |0⟩⟨0|` on `ℓ²(ℕ, ℂ)` and proves that `(x - x^*) / 2` is not self-adjoint, cannot be written as `p - q` with `p, q ≥ 0`, and fails `Re(x) + i ((x - x^*) / 2) = x`.
- **Repaired formalization**: `Papers.arxiv_2409_06469.traceClassImagPart x := (-Complex.I / 2 : ℂ) • (x - TauCeti.traceClassAdjointLIE x)` is self-adjoint, satisfies `traceClassRealPart x + Complex.I • traceClassImagPart x = x` (`traceClassRealPart_add_I_smul_traceClassImagPart`), and produces the four-positive Jordan decomposition (`exists_four_positive_decomp_traceClass`) used in Proposition 5.6.

### 4. Misparenthesized Channel Power in Attenuator Mixing Inequality

- **Source location**: `General_Bino_Formel_and_Application.tex:696` and `Zeno_Intro_Mainresults.tex:124` (`arXiv:2409.06469v1`).
- **Printed formula**: Both locations write
  $$\left\| \left(\Phi_\eta^{\mathrm{att}}(\rho)\right)^n - P(\rho) \right\|_1 \le 4 |\eta|^n \Tr((N + 1)\rho),$$
  raising the output operator `Φ_η(ρ)` to the `n`-th operator power instead of applying the `n`-fold composed channel `(Φ_η)^n(ρ)`.
- **Verified counterexample**: [`Papers.arxiv_2409_06469.attenuatorChannel_apply_pow_sub_vacuumProj_errata`](Papers/arxiv_2409_06469/AttenuatorZeno.lean#L1111-L1184) takes `ρ = |1⟩⟨1|` (coherent state at `α = 1`), `η = 1 / 2`, and `n = 10` on `ℓ²(ℕ, ℂ)`, proving that `(Φ_{1/2}(ρ))^{10} = |1/2⟩⟨1/2|` satisfies `4 ‖η‖^{10} Tr((N + 1) ρ) = 1 / 128 < ‖(Φ_{1/2}(ρ))^{10} - P(ρ)‖₁`.
- **Repaired formalization**: Lemma 5.5 ([`Papers.arxiv_2409_06469.norm_attenuatorChannel_sub_vacuumProj_le`](Papers/arxiv_2409_06469/AttenuatorMixing.lean)) and [`Papers.arxiv_2409_06469.powerSpeed_attenuatorChannel_le`](Papers/arxiv_2409_06469/AttenuatorMixing.lean) bound the `n`-fold composed channel `((attenuatorChannel b η) ^ n) ρ - vacuumProj b ρ` using `(attenuatorChannel b η) ^ n = attenuatorChannel b (η ^ n)` (`attenuatorChannel_pow`), as required for Proposition 5.6 and Example 1.1.
