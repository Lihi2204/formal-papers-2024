# Uniform $h$-dichotomies: noncritical uniformity and expansivity

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Title**: *Uniform $h$-dichotomies: noncritical uniformity and expansivity*
- **Authors**: Heli Elorreaga, Juan Francisco Peña, and Gonzalo Robledo
- **Source**: `arXiv:2411.05765v1` [math.CA] (`https://arxiv.org/abs/2411.05765`)

## Scope

This formalization covers all definitions, propositions, lemmas, remarks, theorems, and concrete
illustrative examples of `arXiv:2411.05765v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Section 1 & Section 1.1** (`LinearSystem.lean`, `DichotomyAndGrowth.lean`,
  `IllustrativeExamples.lean`): linear non-autonomous systems $x'(t) = A(t)x(t)$ on open
  unbounded-above intervals $J = (a_0, +\infty)$ or $\mathbb{R}$, fundamental and transition
  operators $\Phi(t, s)$, uniform $h$-dichotomy (`Definition 1`, `(1.2)`–`(1.3)`), solution
  splitting into $h$-contractions and $h$-expansions (`(1.4)`), and the two concrete
  two-dimensional diagonal examples on $(0, +\infty)$ for $h(t) = \ln(1 + t)$ and $h(t) = t$.
- **Section 2** (`GrowthGroup.lean`, `DichotomyAndGrowth.lean`): growth rates
  $h \colon J \xrightarrow{\sim} (0, +\infty)$, the induced totally ordered abelian topological
  group $(J, \ast, e_*, \cdot^{*-1}, |\cdot|_*, d_*)$ (`Proposition 1`, `Lemma 2.1`,
  `(2.1)`–`(2.4)`, `(2.6)`–`(2.11)`, `(2.13)`), Archimedean power partitions
  $s \ast T^{*n} \le t < s \ast T^{*(n+1)}$, and the reformulations `(2.5)` and `(2.12)` of
  uniform $h$-dichotomy.
- **Section 3** (`DichotomyAndGrowth.lean`): uniform bounded $h$-growth (`Definition 2`,
  `Lemma 3.1`), uniform bounded $h$-decay (`Definition 3`, `Lemma 3.2`), uniform bounded
  $h$-growth and $h$-decay (`Definition 4`, `Lemma 3.3`), equivalence with uniform continuity of
  solutions with respect to initial data (`Remark 1`), and the exponent inequality $\alpha \le \beta$
  (`Lemma 3.4`).
- **Section 4** (`ProjectorCharacterizations.lean`): constant-projector characterization
  (`Proposition 2`, `(4.1)`), vector-norm bounds with uniformly bounded projections
  (`Proposition 3`, `(4.2a)`–`(4.2c)`), automatic boundedness of projections under uniform
  bounded $h$-growth (`Lemma 4.1`), and interval extension of uniform $h$-dichotomy from
  $[T_1, +\infty)$ to $[e_*, +\infty)$ preserving $P(t)$ and $\alpha > 0$ (`Lemma 4.2`).
- **Section 5** (`NoncriticalDichotomy.lean`, `ExpansivityEquivalence.lean`): uniform
  $h$-noncriticality (`Definition 5`, `(5.1)`), $h$-expansiveness (`Definition 6`, `(5.2)`),
  uniform $h$-dichotomy implies uniform $h$-noncriticality (`Lemma 5.1`), $h$-contraction and
  $h$-expansion bounds on bounded and unbounded solutions (`Lemmas 5.2`–`5.3`), sufficiency of
  uniform $h$-noncriticality and uniform bounded $h$-growth for uniform $h$-dichotomy in finite
  dimensions (`Theorem 1`), and the three-way equivalence (`List.TFAE`) between uniform
  $h$-dichotomy, $h$-expansiveness, and uniform $h$-noncriticality (`Theorem 2`).

Sections 1–5.1 and the implications `(i) ⇒ (ii) ⇒ (iii)` of Theorem 2 are proved on general
real Banach spaces; Theorem 1 and the full three-way equivalence of Theorem 2 assume
`[FiniteDimensional ℝ E]`, matching the finite-dimensional setting $\mathbb{R}^n$ of the paper.

## Section-to-Module Map

| Paper Section | Lean Module | Key Declarations |
|---|---|---|
| Section 2 (`Prop. 1`, `Lemma 2.1`, `(2.1)`–`(2.4)`, `(2.6)`–`(2.13)`) | `Papers/arxiv_2411_05765/GrowthGroup.lean` | `GrowthRate`, `GrowthRate.mul`, `GrowthRate.one`, `GrowthRate.inv`, `GrowthRate.zpow`, `GrowthRate.starLE`, `GrowthRate.abs`, `GrowthRate.dist`, `GrowthRate.exists_zpow_partition` |
| Section 1 (`(1.1)`) | `Papers/arxiv_2411_05765/LinearSystem.lean` | `IsTimeDomain`, `fundamentalMatrix`, `transitionMatrix`, `IsLinearSolution`, `IsFundamentalMatrix`, `transitionMatrix_eq_of_isFundamentalMatrix`, `norm_transitionMatrix_le_exp_integral` |
| Sections 1, 2, 3 (`Def. 1–4`, `(1.2)`–`(1.4)`, `(2.5)`, `(2.12)`, `Lemmas 3.1–3.4`, `Remark 1`) | `Papers/arxiv_2411_05765/DichotomyAndGrowth.lean` | `IsInvariantProjector`, `HasUniformHDichotomyWith`, `HasUniformHDichotomy`, `hasUniformHDichotomy_iff_mul_inv`, `hasUniformHDichotomy_iff_dist`, `solution_splitting`, `HasUniformBoundedHGrowth`, `HasUniformBoundedHDecay`, `HasUniformBoundedHGrowthDecay`, `hasUniformBoundedHGrowth_iff`, `hasUniformBoundedHDecay_iff`, `hasUniformBoundedHGrowthDecay_iff`, `uniformContinuous_initialData_of_boundedHGrowthDecay`, `hasUniformBoundedHGrowthDecay_iff_uniformContinuous_initialData`, `alpha_le_beta_of_dichotomy_of_boundedGrowthDecay` |
| Section 4 (`Prop. 2–3`, `Lemmas 4.1–4.2`) | `Papers/arxiv_2411_05765/ProjectorCharacterizations.lean` | `hasUniformHDichotomy_iff_constProjector`, `hasUniformHDichotomy_iff_vectorBounds`, `exists_bound_projector_of_vectorBounds`, `hasUniformHDichotomy_Ici_starOne_of_Ici`, `hasUniformHDichotomyWith_Ici_starOne_of_invariant` |
| Sections 5–5.1 (`Def. 5–6`, `Lemmas 5.1–5.3`) | `Papers/arxiv_2411_05765/NoncriticalDichotomy.lean` | `IsUniformlyHNoncritical`, `IsHExpansive`, `isUniformlyHNoncritical_of_hasUniformHDichotomy`, `norm_le_of_bounded_of_noncritical`, `norm_le_of_unbounded_of_noncritical`, `norm_le_of_unbounded_of_noncritical_unnormalized` |
| Sections 5.2–5.3 (`Theorems 1–2`) | `Papers/arxiv_2411_05765/ExpansivityEquivalence.lean` | `hasUniformHDichotomy_of_noncritical_of_boundedGrowth`, `isHExpansive_of_hasUniformHDichotomy`, `isUniformlyHNoncritical_of_isHExpansive`, `uniform_h_dichotomy_tfae` |
| Section 1.1 (`Illustrative Examples`) | `Papers/arxiv_2411_05765/IllustrativeExamples.lean` | `exampleLogGrowthRate`, `exampleLogCoeff`, `exampleLog_hasUniformHDichotomy`, `exampleLog_hasUniformBoundedHGrowth`, `exampleLog_expansive_and_noncritical`, `examplePowerGrowthRate`, `examplePowerCoeff`, `examplePower_hasUniformHDichotomy`, `examplePower_counterexample_universal_T1` |

## Formalization Notes

- **Banach space generality**: Sections 1–5.1 and `(i) ⇒ (ii) ⇒ (iii)` of Theorem 2 hold over
  arbitrary real Banach spaces (`[NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]`).
  Theorem 1 and the full `List.TFAE` equivalence in Theorem 2 require `[FiniteDimensional ℝ E]`,
  matching the finite-dimensional setting $\mathbb{R}^n$ of the paper.
- **Explicit interval & domain guards**:
  - Lemmas 3.1–3.3 and Remark 1 explicitly assume `ℐ.OrdConnected` (matching the paper's
    standing hypothesis that `ℐ ⊆ J` is an interval).
  - Lemma 3.4 (`alpha_le_beta_of_dichotomy_of_boundedGrowthDecay`) explicitly assumes
    `[Nontrivial E]` (since `‖I‖ = 1` fails on the zero space) and unboundedness above of `ℐ`
    (needed to take `t → +∞` in `ℐ`).
  - Lemma 4.1 (`exists_bound_projector_of_vectorBounds`) explicitly assumes closure of `ℐ` under
    right multiplication `t ↦ t * T` for `T > e_*` (satisfied in particular by `ℐ = J` and
    `ℐ = [e_*, +∞)`).
  - Lemma 4.2 (`hasUniformHDichotomy_Ici_starOne_of_Ici`) takes an explicit-witness dichotomy
    `HasUniformHDichotomyWith` on `[T₁, +∞)` and proves extension to `[e_*, +∞)` preserving
    the same exponent `α > 0` and an invariant projector `Pext` agreeing with `P` on `[T₁, +∞)`
    (with `hasUniformHDichotomyWith_Ici_starOne_of_invariant` showing `Pext = P` on `[e_*, +∞)`
    when `P` is already invariant on `[e_*, +∞)`).
  - Theorem 1 (`hasUniformHDichotomy_of_noncritical_of_boundedGrowth`) slightly relaxes `C_T > 1`
    to `1 ≤ C_T`.
- **Lemma 5.3 quantifier-order repair and normalization**:
  - The literal statement of Lemma 5.3 in `arXiv:2411.05765v1` quantifies
    `∃ K ≥ 1, α > 0, T₁ > e_*` *outside* `∀ x` unbounded on `[e_*, +∞)`. That universal-`T₁`
    quantifier order is false even on the paper's own Section 1.1 system
    $A(t) = \operatorname{diag}(-1/t, 1/t)$ on $(0, +\infty)$ with $h(t) = t$ (`examplePowerCoeff 1`),
    which satisfies all hypotheses of Theorem 1 yet has unbounded solutions
    $x_\varepsilon(t) = (t^{-1}, \varepsilon t)$ violating any fixed $(K, \alpha, T_1)$ bound for
    small $\varepsilon > 0$ and large $s / T_1$ (proved formally in
    `examplePower_counterexample_universal_T1`). The paper's proof constructs a solution-dependent
    hitting time `T₁ = t₁(x) > e_*` inside `∀ x`, with uniform `K = θ⁻¹ C_T` and
    `α = -ln θ / ln h(T)` (Section 5.2 then recovers a uniform `T₁` on the complementary subspace
    `V₂` by compactness of its unit sphere).
  - `norm_le_of_unbounded_of_noncritical` formalizes this repaired per-solution statement together
    with the proof's unit-initial-norm hypothesis `(hx1 : ‖x h.one‖ = 1)`, which is needed for
    the exact hitting-time clauses `‖x(T₁)‖ = θ⁻¹ C_T` and `‖x(u)‖ < θ⁻¹ C_T` on `[e_*, T₁)` used
    in Theorem 1. The corollary `norm_le_of_unbounded_of_noncritical_unnormalized` drops
    `(hx1 : ‖x h.one‖ = 1)` by rescaling `x` by `‖x(e_*)‖⁻¹`, providing the sharp unnormalized
    per-solution Lemma 5.3 expansion bound for arbitrary unbounded solutions.


## Source & Attribution

- **Title**: *Uniform $h$-dichotomies: noncritical uniformity and expansivity*
- **Author(s)**: Heli Elorreaga, Juan Peña, Gonzalo Robledo
- **Copyright**: Copyright © 2024 Heli Elorreaga, Juan Peña, Gonzalo Robledo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.05765 (`arXiv:2411.05765v1`); arXiv math.CA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
