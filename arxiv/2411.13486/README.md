# Formalization of `arXiv:2411.13486v2` — *Around Krygin-Atkinson, Shneiberg theorems, the recurrence with zero integrals*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record one statement discrepancy encountered while formalizing Valery V. Ryzhikov,
*"Around Krygin-Atkinson, Shneiberg theorems, the recurrence with zero integrals"*
(`arXiv:2411.13486v2`, `main.tex`, lines 1–466).

### 1. Theorem C — Conservativity or Atomlessness on Standard $\sigma$-Finite Spaces

- **Source location**: `arXiv:2411.13486v2`, `main.tex`,
  Section 3 (*Remarks — Infinite Krygin-Atkinson Theorem*), Theorem C and its proof
  (English text lines 151–165; Russian text lines 367–382).
- **Note**: Theorem C states that if $(X, \mu)$ is a standard space with
  $\sigma$-finite measure, $S$ is an ergodic automorphism of $(X, \mu)$, and $f : X \to \mathbb{Z}$
  has zero mean, then the cylindrical cascade $C(x, n) = (S x, n + f(x))$ is conservative. In the
  proof (lines 159–160; Russian lines 376–377), the reduction to Kakutani's induced transformation
  on a subset $A \subset X$ of measure $\mu(A) = 1$ selects for $x \in A$ the first return time
  $n(x) \ge 1$ with $S^{n(x)} x \in A$ and $S^k x \notin A$ for $0 < k < n(x)$. In the Russian
  ergodic-theory convention following Rokhlin, an infinite standard Lebesgue measure space is often
  tacitly taken to be non-atomic (`NullSingletonClass μ` / `IsAtomless μ`), where every ergodic
  measure-preserving automorphism is automatically conservative. Under the general Borel definition
  of a standard Borel space with $\sigma$-finite measure, however, purely atomic transitive shifts
  are ergodic yet dissipative: on $X = \mathbb{Z}$ equipped with counting measure $\mu = \sharp$
  (`StandardBorelSpace ℤ`, `SigmaFinite Measure.count`), the unit translation $S(x) = x + 1$ is an
  invertible measure-preserving ergodic automorphism (and $A = \{0\}$ satisfies $\mu(A) = 1$), yet
  for the integrable zero-mean dipole cocycle $f : \mathbb{Z} \to \mathbb{Z}$ given by
  $f(0) = 1$, $f(1) = -1$, and $f(x) = 0$ for $x \notin \{0, 1\}$, no point returns to any finite
  subset under positive iterates and $C$ is not conservative.
- **Lean counterexample**: [`Papers/arxiv_2411_13486/InfiniteCascade.lean`](Papers/arxiv_2411_13486/InfiniteCascade.lean):
  - `Papers.arxiv_2411_13486.intShiftDipoleCocycle`
  - `Papers.arxiv_2411_13486.ergodic_addRight_one_int_count`
  - `Papers.arxiv_2411_13486.integrable_intShiftDipoleCocycle`
  - `Papers.arxiv_2411_13486.integral_intShiftDipoleCocycle`
  - `Papers.arxiv_2411_13486.not_conservative_cylindricalCascade_intShiftDipoleCocycle`
- **Amended statements proved in Lean**: [`Papers/arxiv_2411_13486/InfiniteCascade.lean`](Papers/arxiv_2411_13486/InfiniteCascade.lean):
  - `Papers.arxiv_2411_13486.conservative_cylindricalCascade_of_sigmaFinite_conservative`: adds the
    explicit base conservativity hypothesis `Conservative S μ` used by the Kakutani return-time
    argument (without requiring `StandardBorelSpace X`).
  - `Papers.arxiv_2411_13486.conservative_of_ergodic_of_standardBorel_noAtoms` and
    `Papers.arxiv_2411_13486.conservative_cylindricalCascade_of_standardBorel_noAtoms`: prove that
    on any standard Borel $\sigma$-finite space without singleton atoms (`[NullSingletonClass μ]`,
    and more generally `[IsAtomless μ]` in
    `Papers.arxiv_2411_13486.conservative_cylindricalCascade_of_isAtomless`), ergodicity of $S$
    implies `Conservative S μ` automatically, so Theorem C holds as stated for all non-atomic
    standard $\sigma$-finite measure spaces.

## Source & Attribution

- **Title**: *Around Krygin-Atkinson, Shneiberg theorems, the recurrence with zero integrals*
- **Author(s)**: Valery V. Ryzhikov
- **Copyright**: Copyright © 2024 Valery V. Ryzhikov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.13486 (`arXiv:2411.13486v2`); arXiv math.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

- **Compiled source**: `main.tex` (`arXiv:2411.13486v2`, lines 1–466, covering the English text and matching Russian text prior to `\end{document}`).
- **Root export module**: [`Papers/arxiv_2411_13486.lean`](Papers/arxiv_2411_13486/) (`namespace Papers.arxiv_2411_13486`).
- **Shared library foundations used**:
  - `TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus`
  - `PaperLib.Dynamics.Ergodic.HopfDecomposition`
  - `PaperLib.Dynamics.Ergodic.ProductErgodicity`
  - `PaperLib.Dynamics.Ergodic.SkewShiftMixing`
  - `PaperLib.Dynamics.Birkhoff.FlowErgodic.Basic`
  - `PaperLib.Dynamics.Birkhoff.FlowErgodic.ErgodicTheorem`
  - `PaperLib.Dynamics.Flow.SuspensionMeasure.Basic`
  - `PaperLib.MeasureTheory.Constructions.MeasurableProjection`
  - `PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic`
  - `PaperLib.Probability.Combinatorics.LittlewoodOfford`
- **Axiom & formalization status**: `0` `sorry`s, proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Every formalizable definition, lemma, proposition, and theorem in Sections 1–3 of `arXiv:2411.13486v2` is formalized and proved on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, together with concrete intended-domain non-vacuity witnesses and a formal counterexample and repair for Theorem C (see `## Formalization Notes`).

## Mathematical Highlights

1. **Cylindrical Cascades, Krygin–Atkinson Theorem & Sublinear Recurrence (`CylindricalCascade.lean`)**:
   - Defines `cylindricalCascade S f (x, z) = (S x, z + f x)` and `cylindricalCascadeEquiv`, proves preservation of `μ.prod Measure.count`, establishes Hopf/wandering-set conservativity under sublinear Birkhoff-sum growth (`conservative_cylindricalCascade_of_sublinear`, `ae_infinite_birkhoffSum_eq_zero_of_sublinear` — Weiss's Theorem D), and deduces the Krygin–Atkinson recurrence theorem (`conservative_cylindricalCascade_of_ergodic`, `ae_infinite_cylindricalCascade_mem_singleton`, `ae_exists_strictMono_mem_and_birkhoffSum_eq_zero`) as well as topological zero-sum return `S^[n_k] x → x` on open-positive metric spaces (`ae_exists_strictMono_tendsto_and_birkhoffSum_eq_zero`).
2. **Cylindrical Flows, Orbital Differentiation & Shneiberg's Theorem (`CylindricalFlow.lean`)**:
   - Defines `cylindricalFlow T f t (x, r) = (T t x, r + ∫ s in 0..t, f (T s x))`, proves joint measurability and preservation of `μ.prod volume`, establishes almost-everywhere local orbital integrability, continuity of `t ↦ σ(t, x)`, and Lebesgue orbital differentiation `HasDerivAt (fun t ↦ σ(t, x)) (f x) 0` (`ae_hasDerivAt_flowOrbitalIntegral_zero`), and proves conservativity of the cylindrical flow (`conservative_cylindricalFlow_of_pos`) and Shneiberg's theorem (`ae_exists_strictMono_tendsto_atTop_flowOrbitalIntegral_eq_zero`).
3. **Two-Sided Special Flows & Planar Euclidean Phase Spaces (`SpecialFlow.lean`)**:
   - Constructs two-sided $\mathbb{Z}$-Birkhoff sums (`zBirkhoffSum`), the full-measure non-exploding base locus (`nonExplodingBaseSet`), the two-sided lap counter (`zLapCount`), and the exact $\mathbb{R}$-group special flow (`specialFlow`) over an invertible base automorphism $P : A \simeq^{\mathrm{m}} A$ and positive integrable roof $r : A \to \mathbb{R}$ without uniform positive lower bounds.
   - Builds the `WithLp 2 (A × ℝ)` phase space `SpecialPhaseL2 r`, its normalized suspension measure `specialPhaseL2Measure μ r`, ergodicity (`isErgodicSemiflow_specialFlowL2`), and local Euclidean distance preservation (`dist_specialFlowL2_eq_abs_sub`, `exists_pos_forall_dist_specialFlowL2_eq`).
4. **Zero-Integral Topological & Set Recurrence (`ZeroIntegralRecurrence.lean`)**:
   - Proves the local positive-measure zero-integral return lemma (`exists_measurableSubset_pos_dist_lt_and_orbitalIntegral_eq_zero`) and deduces almost-everywhere topological recurrence $T_{t_k} x \to x$ with $\sigma(t_k, x) = 0$ for locally continuous flows, open-positive metric flows (Corollary), compact metric spaces (`ae_exists_strictMono_tendsto_zero_integral_of_compact_continuous` — Denisova's theorem), two-sided special flows (`ae_exists_strictMono_tendsto_zero_integral_specialFlowL2`, `ae_exists_strictMono_tendsto_zero_integral_specialFlowL2_realSubtype` — Theorem B), and ergodic torus windings on `UnitAddTorus d` (`torusWindingFlow`, `isErgodicSemiflow_torusWindingFlow_iff_linearIndependent`, `ae_exists_strictMono_tendsto_zero_integral_torusWindingFlow` — Theorem B).
   - Proves general measurable set return $T_{t_k} x \in E$ with $\sigma(t_k, x) = 0$ (`ae_exists_strictMono_mem_and_flowOrbitalIntegral_eq_zero`, `ae_exists_strictMono_mem_and_flowOrbitalIntegral_eq_zero_specialFlow` — Theorem A) and removes continuity in the open-positive metric flow corollary (`ae_exists_strictMono_tendsto_zero_integral_of_measurable_isOpenPosMeasure`).
5. **Infinite Krygin–Atkinson Theorem & Kakutani Induced Cascades (`InfiniteCascade.lean`)**:
   - Formalizes Kakutani's first-return induced transformation `inducedSubEquiv` and induced cocycle `inducedCocycle` on the invariant bi-recurrent core `biRecurrentCore S A` over arbitrary conservative $\sigma$-finite measure spaces, proving measure preservation, ergodicity, and Kakutani's integral identity $\int_A \tilde f\,\mathrm{d}\mu = \int_X f\,\mathrm{d}\mu$ (`integrable_and_integral_inducedCocycle`).
   - Proves automatic conservativity of ergodic automorphisms on atomless spaces (`conservative_of_ergodic_of_isAtomless`, `conservative_of_ergodic_of_standardBorel_noAtoms`) and establishes the infinite Krygin–Atkinson theorem (`conservative_cylindricalCascade_of_sigmaFinite_conservative`, `conservative_cylindricalCascade_of_isAtomless`, `conservative_cylindricalCascade_of_standardBorel_noAtoms`), alongside the explicit atomic shift counterexample (`not_conservative_cylindricalCascade_intShiftDipoleCocycle`).
6. **Skew Products, Self-Joinings & Lifting the del Junco–Rudolph Property (`SkewProductJoining.lean`)**:
   - Defines integer-cocycle skew products `intCocycleSkewProduct S T n`, pairwise independent self-joinings (`IsPairwiseIndepSelfJoining`), and the del Junco–Rudolph joining-triviality property (`HasDelJuncoRudolphProperty`).
   - Uses Krygin–Atkinson zero-cocycle returns to prove joining disjointness (`eq_prod_of_measurePreserving_skewProduct_of_isStronglyMixing`) and lifts the del Junco–Rudolph property from $S$ to strongly mixing zero-mean integer-cocycle skew products $R(x, y) = (S(x), T^{n(x)}(y))$ (`HasDelJuncoRudolphProperty.intCocycleSkewProduct`), complemented by a 3-fold XOR self-joining counterexample showing that the fair two-sided Bernoulli shift fails the JR property (`not_hasDelJuncoRudolphProperty_coordShift_int_bool`).
7. **Mixing of Multiplicity $k$, Symbolic Coding & Lifting Multiple Mixing (`MultipleMixing.lean`, `SymbolicMultipleMixing.lean`, `MultipleMixingLifting.lean`)**:
   - Defines mixing of multiplicity $k$ (`IsMultipleMixing k S μ`), characterizes $k = 0$ and $k = 1$ (`isMultipleMixing_zero_iff`, `isMultipleMixing_one_iff_isStronglyMixing`), proves downward monotonicity (`IsMultipleMixing.of_succ`) and factor inheritance (`MeasurePreserving.isMultipleMixing_of_semiconj`), and verifies that two-sided i.i.d. shifts mix with every multiplicity (`isMultipleMixing_coordShift_infinitePi`).
   - Constructs compact symbolic Cantor factors (`baseFactorMap`, `fiberFactorMap`), finite-bit continuous cocycle truncations (`approxFactorCocycle`), and Lévy–Prokhorov weak-limit joining extraction to lift mixing of multiplicity $k$ from $S$ to strongly mixing zero-mean integer-cocycle skew products $R(x, y) = (S(x), T^{n(x)}(y))$ (`IsMultipleMixing.intCocycleSkewProduct`, `IsMultipleMixing.intCocycleSkewProduct'`), instantiated on a concrete two-sided Bernoulli skew product with $\pm 1$ jump cocycle via Littlewood–Offord anti-concentration (`bernoulliSkewProduct_isMultipleMixing`).
8. **Concrete Dynamical Non-Vacuity Witnesses (`Witnesses.lean`)**:
   - Instantiates the main theorems on four non-degenerate dynamical systems: (i) irrational rotation $x \mapsto x + \sqrt{2} \bmod 1$ on `UnitAddCircle` with a balanced $\pm 1$ cocycle; (ii) 2D irrational Kronecker winding $(1, \sqrt{2})$ on `UnitAddTorus (Fin 2)` with cosine observable; (iii) planar under-graph special ergodic flow over $[0, 1) \subseteq \mathbb{R}$ with non-constant linear roof $r(a) = 1 + a$; and (iv) an infinite-measure ($\mu(X) = \infty$) atomless standard Borel Kakutani skyscraper over `UnitAddCircle`.

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Module | Key Declarations (`Papers.arxiv_2411_13486.*`) |
|:--- |:--- |:--- |
| Abstract & Sec. 1–2, Theorem A (lines 39, 82–83, 140–145) | `ZeroIntegralRecurrence.lean` | `ae_exists_strictMono_mem_and_flowOrbitalIntegral_eq_zero`, `ae_exists_strictMono_mem_and_flowOrbitalIntegral_eq_zero_specialFlow`, `ae_exists_strictMono_mem_and_flowOrbitalIntegral_eq_zero_specialFlowL2` |
| Sec. 1, Cylindrical cascade & Krygin–Atkinson theorem (lines 42–63) | `CylindricalCascade.lean` | `cylindricalCascade`, `measurePreserving_cylindricalCascade`, `conservative_cylindricalCascade_of_ergodic`, `ae_infinite_cylindricalCascade_mem_singleton`, `ae_exists_strictMono_mem_and_birkhoffSum_eq_zero`, `ae_exists_strictMono_tendsto_and_birkhoffSum_eq_zero` |
| Sec. 1, Cylindrical flow & Shneiberg's theorem (lines 48–51, 65–68) | `CylindricalFlow.lean` | `cylindricalFlow`, `measurePreserving_cylindricalFlow`, `conservative_cylindricalFlow_of_pos`, `ae_exists_strictMono_tendsto_atTop_flowOrbitalIntegral_eq_zero` |
| Sec. 1, Denisova's theorem (lines 76–78) | `ZeroIntegralRecurrence.lean` | `ae_exists_strictMono_tendsto_zero_integral_of_compact_continuous` |
| Sec. 1, Open-positive metric flow Corollary (lines 87–88) | `ZeroIntegralRecurrence.lean` | `ae_exists_strictMono_tendsto_zero_integral_of_isOpenPosMeasure`, `ae_exists_strictMono_tendsto_zero_integral_of_measurable_isOpenPosMeasure` |
| Sec. 2, Two-sided special flow & planar phase space (lines 91–95) | `SpecialFlow.lean` | `zBirkhoffSum`, `nonExplodingBaseSet`, `zLapCount`, `specialFlow`, `measurePreserving_specialFlow_suspensionMeasure`, `isErgodicSemiflow_specialFlow_suspensionMeasure`, `SpecialPhaseL2`, `specialFlowL2`, `specialPhaseL2Measure`, `dist_specialFlowL2_eq_abs_sub` |
| Sec. 2, Local return Lemma & Theorem B (lines 97–98, 100–137) | `CylindricalFlow.lean`, `ZeroIntegralRecurrence.lean` | `ae_hasDerivAt_flowOrbitalIntegral_zero`, `exists_measurableSubset_pos_dist_lt_and_orbitalIntegral_eq_zero`, `exists_measurableSubset_pos_dist_lt_and_orbitalIntegral_eq_zero_specialFlowL2`, `ae_exists_strictMono_tendsto_zero_integral_specialFlowL2`, `ae_exists_strictMono_tendsto_zero_integral_specialFlowL2_realSubtype`, `torusWindingFlow`, `isErgodicSemiflow_torusWindingFlow_iff_linearIndependent`, `ae_exists_strictMono_tendsto_zero_integral_torusWindingFlow` |
| Sec. 3, Infinite Krygin–Atkinson Theorem C (lines 148–166) | `InfiniteCascade.lean` | `inducedCocycle`, `biRecurrentCore`, `inducedSubEquiv`, `integrable_and_integral_inducedCocycle`, `conservative_cylindricalCascade_of_sigmaFinite_conservative`, `conservative_cylindricalCascade_of_isAtomless`, `conservative_cylindricalCascade_of_standardBorel_noAtoms`, `not_conservative_cylindricalCascade_intShiftDipoleCocycle` |
| Sec. 3, Multiple mixing & JR-property lifting (lines 169–182) | `SkewProductJoining.lean`, `MultipleMixing.lean`, `SymbolicMultipleMixing.lean`, `MultipleMixingLifting.lean` | `intCocycleSkewProduct`, `IsPairwiseIndepSelfJoining`, `HasDelJuncoRudolphProperty`, `eq_prod_of_measurePreserving_skewProduct_of_isStronglyMixing`, `HasDelJuncoRudolphProperty.intCocycleSkewProduct`, `not_hasDelJuncoRudolphProperty_coordShift_int_bool`, `IsMultipleMixing`, `IsMultipleMixing.intCocycleSkewProduct`, `IsMultipleMixing.intCocycleSkewProduct'`, `bernoulliSkewProduct_isMultipleMixing` |
| Sec. 3, Weiss's sublinear recurrence Theorem D (lines 184–190) | `CylindricalCascade.lean` | `conservative_cylindricalCascade_of_sublinear`, `ae_infinite_birkhoffSum_eq_zero_of_sublinear` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| [`Papers/arxiv_2411_13486.lean`](Papers/arxiv_2411_13486/) | 119 |
| [`Papers/arxiv_2411_13486/CylindricalCascade.lean`](Papers/arxiv_2411_13486/CylindricalCascade.lean) | 822 |
| [`Papers/arxiv_2411_13486/CylindricalFlow.lean`](Papers/arxiv_2411_13486/CylindricalFlow.lean) | 1,150 |
| [`Papers/arxiv_2411_13486/SpecialFlow.lean`](Papers/arxiv_2411_13486/SpecialFlow.lean) | 1,485 |
| [`Papers/arxiv_2411_13486/InfiniteCascade.lean`](Papers/arxiv_2411_13486/InfiniteCascade.lean) | 1,254 |
| [`Papers/arxiv_2411_13486/SkewProductJoining.lean`](Papers/arxiv_2411_13486/SkewProductJoining.lean) | 1,482 |
| [`Papers/arxiv_2411_13486/MultipleMixing.lean`](Papers/arxiv_2411_13486/MultipleMixing.lean) | 819 |
| [`Papers/arxiv_2411_13486/SymbolicMultipleMixing.lean`](Papers/arxiv_2411_13486/SymbolicMultipleMixing.lean) | 722 |
| [`Papers/arxiv_2411_13486/MultipleMixingLifting.lean`](Papers/arxiv_2411_13486/MultipleMixingLifting.lean) | 1,280 |
| [`Papers/arxiv_2411_13486/ZeroIntegralRecurrence.lean`](Papers/arxiv_2411_13486/ZeroIntegralRecurrence.lean) | 1,473 |
| [`Papers/arxiv_2411_13486/Witnesses.lean`](Papers/arxiv_2411_13486/Witnesses.lean) | 1,480 |
