# Formalization of `arXiv:2412.21074v1`: Relatively Uniformly Continuous Semigroups on Ordered Vector Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Eduard Emelyanov, Nazife Erkurşun-Özcan, and Svetlana Gorokhova,
*Relatively uniformly continuous semigroups on ordered vector spaces* (`arXiv:2412.21074v1`,
`main.tex`).

## Formalization Notes

The notes below record three statement discrepancies in Section 4 of Eduard Emelyanov,
Nazife Erkurşun-Özcan, and Svetlana Gorokhova, *Relatively uniformly continuous semigroups on
ordered vector spaces* (`arXiv:2412.21074v1`, `main.tex`), together
with compiling counterexamples on genuine carriers satisfying the remaining hypotheses and sharp
amended theorems in `Papers.arxiv_2412_21074`.

---

### Item 1: Lemma 4.1 (`\label{localization at zero 1}`, `main.tex:669–678`)

- **Compiled statement**: Lemma 4.1 states that every positive `ruc` at zero semigroup
  $(T_s)_{s \ge 0}$ on an *almost Archimedean* ordered vector space $X$ is order continuous at
  zero, arguing in the proof (`main.tex:676`) that $\frac{1}{n} u \downarrow 0$ holds in every
  almost Archimedean OVS.
- **Analysis and counterexample**: The property $\forall u \ge 0,\; (n + 1)^{-1} u \downarrow 0$
  characterizes *Archimedean* OVSs (`OrderedVectorSpace.isArchimedeanOVS_iff_tendstoDown_nat_inv_smul`),
  which form a strictly narrower class than almost Archimedean OVSs. On
  `Order.WithCone OrderedVectorSpace.almostArchCone` — $\mathbb{R}^2$ ordered by the pointed cone
  $\{(a, b) \in \mathbb{R}^2 \mid 0 \le a \land 0 < b\} \cup \{(0, 0)\}$ with the product supremum
  norm — the cone is generating, normal, and almost Archimedean, yet not Archimedean because
  $(-1, 0) \le y$ for every strictly positive $y > 0$. The positive contraction semigroup
  `Papers.arxiv_2412_21074.almostArchDecaySemigroup` defined by $T_s = e^{-s} I$ satisfies
  $T_0 = I$, $T_{s + t} = T_s \circ T_t$, positivity, `IsRuc`, and `IsRucAtZero`, yet fails
  `IsOrderContinuousAtZero` at $(0, 1)$.
- **Lean counterexample**:
  `Papers.arxiv_2412_21074.almostArchDecaySemigroup_ruc_not_isOrderContinuousAtZero`
  (`Papers/arxiv_2412_21074/DomainRegularity.lean`).
- **Amended theorems**:
  - `Papers.arxiv_2412_21074.IsRucAtZero.isOrderContinuousAtZero`
    (`Papers/arxiv_2412_21074/DomainRegularity.lean`), replacing `IsAlmostArchimedeanOVS X` by
    `IsArchimedeanOVS X` (and omitting unused positivity and semigroup-law assumptions).
  - `Papers.arxiv_2412_21074.isOrderContinuousAtZero_of_isClosed_of_isRucAtZero`
    (`Papers/arxiv_2412_21074/DomainRegularity.lean`), deducing `IsOrderContinuousAtZero` whenever
    the positive cone is closed (which suffices for the application in the proof of Theorem 4.5 at
    `main.tex:842`).

---

### Item 2: Lemma 4.2 (`\label{normtoru}`, `main.tex:680–708`)

- **Compiled statement**: Lemma 4.2 assumes that $X$ is an ordered Banach space with a closed
  generating cone and asserts equivalence between `(i)` $x_n \to x$ in norm and `(ii)` every
  subsequence of $(x_n)$ admits a further subsequence `ru`-converging to $x$.
- **Analysis and counterexample**: The implication `(i) ⇒ (ii)` holds for every ordered Banach
  space with a closed generating cone (and is the only direction used later in Lemma 4.3(ii)).
  The converse `(ii) ⇒ (i)` relies at `main.tex:706` on the implication
  $x_{n_{k_j}} \xrightarrow{\mathrm{ru}} 0 \implies \lVert x_{n_{k_j}} \rVert \to 0$, which
  requires normality of the positive cone. On `NormedSpace.ContDiffIcc 0 1 1` ($C^1[0, 1]$ with its
  $C^1$ Banach norm $\lVert f \rVert_1 = \lVert f \rVert_\infty + \lVert f' \rVert_\infty$ and
  pointwise order), the positive cone is closed and generating ($1$ is an order unit) but not
  normal (`NormedSpace.ContDiffIcc.not_isNormalCone`). The sequence
  $x_n(t) = (n + 1)^{-1} \sin((n + 1)^2 t)$ satisfies $\pm x_n \le (n + 1)^{-1} \cdot 1$, so every
  subsequence `ru`-converges to $0$ with regulator $1$, whereas $\lVert x_n \rVert_1 \ge n + 1 \ge 1$
  prevents norm convergence to $0$.
- **Lean counterexample**:
  `Papers.arxiv_2412_21074.contDiffIcc_not_tendsto_of_subseq_ruTendsto`
  (`Papers/arxiv_2412_21074/DomainRegularity.lean`).
- **Amended theorems**:
  - `Papers.arxiv_2412_21074.subseq_ruTendsto_of_tendsto`
    (`Papers/arxiv_2412_21074/DomainRegularity.lean`), proving `(i) ⇒ (ii)` without cone normality.
  - `Papers.arxiv_2412_21074.tendsto_iff_forall_subseq_exists_ruTendsto`
    (`Papers/arxiv_2412_21074/DomainRegularity.lean`), adding `IsNormalCone X` for the full
    equivalence `(i) ↔ (ii)`.

---

### Item 3: Lemma 4.3(i) (`\label{Lemma 2.2-OBS}`, `main.tex:712–735`)

- **Compiled statement**: For a positive $C_0$-semigroup $(T_s)_{s \ge 0}$ with generator $(A, D(A))$
  on an ordered Banach space $X$ with a closed generating normal cone, Lemma 4.3(i) denotes by
  $\omega$ *the* growth bound $\omega_0 := \inf\{\omega \in \mathbb{R} \mid \exists M,\; \forall s \ge 0,\; \lVert T_s \rVert \le M e^{\omega s}\}$
  and states that for every $g \in D(A)$ there exists $z \in D(A)$ such that
  $\pm T_s g \le e^{\omega s} z$ for all $s \ge 0$ (invoking the resolvent $R(\omega, A)$ at
  $\omega = \omega_0$ at `main.tex:727`).
- **Analysis and counterexample**: The infimal growth bound $\omega_0$ need not be attained, and
  $\omega_0$ can belong to the spectrum $\sigma(A)$, so neither $R(\omega_0, A)$ nor an
  $e^{\omega_0 s}$-order bound on generator-domain orbits need exist; the resolvent argument holds
  for every exponent $\lambda > \omega_0$ (or $\lambda > \omega$ for any achieved growth rate
  $\lVert T_s \rVert \le M e^{\omega s}$). On $X = \mathbb{R} \times \mathbb{R}$ equipped with the
  coordinatewise order and product supremum norm (a Banach lattice with a closed generating normal
  cone), the positive nilpotent shear $C_0$-semigroup `Papers.arxiv_2412_21074.shearSemigroup`
  generated by `shearOp (x, y) = (0, x)` acts by $S(s)(x, y) = (x, s x + y)$, has infimal growth
  bound `shearSemigroup.growthBound = 0` (`IsGLB {ω : ℝ | ∃ M, shearSemigroup.HasGrowthBound ω M} 0`),
  admits no $M$ with `shearSemigroup.HasGrowthBound 0 M`, and satisfies $S(s)(1, 0) = (1, s)$, which
  cannot be bounded above by $e^{0 \cdot s} z = z$ over $s \ge 0$ for any $z \in \mathbb{R} \times \mathbb{R}$.
- **Lean counterexample**:
  `Papers.arxiv_2412_21074.shearSemigroup_growthBound_unbounded`
  (`Papers/arxiv_2412_21074/DomainRegularity.lean`).
- **Amended theorems**:
  - `Papers.arxiv_2412_21074.exists_domain_abs_le_exp_smul_of_growthBound_lt`
    (`Papers/arxiv_2412_21074/DomainRegularity.lean`), valid for every $\lambda \in \mathbb{R}$ with
    `S.growthBound < (λ : EReal)` (and omitting unused `IsNormalCone X`).
  - `Papers.arxiv_2412_21074.exists_domain_abs_le_exp_smul`
    (`Papers/arxiv_2412_21074/DomainRegularity.lean`), valid for any achieved growth bound
    `hb : S.HasGrowthBound ω M` and any $\lambda > \omega$.

## Source & Attribution

- **Title**: *Relatively uniformly continuous semigroups on ordered vector spaces*
- **Author(s)**: Eduard Emelyanov, Nazife Erkurşun-Özcan, Svetlana Gorokhova
- **Copyright**: Copyright © 2026 Eduard Emelyanov, Nazife Erkurşun-Özcan, Svetlana Gorokhova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.21074 (`arXiv:2412.21074v1`, `arXiv:2412.21074v1`); DOI: https://doi.org/10.1016/j.jmaa.2026.130556; *Journal of Mathematical Analysis and Applications* (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Standing conventions**: Following standard ordered-vector-space literature cited by the paper,
  `main.tex` uses the positive-integer convention $\mathbb{N} = \{1, 2, \dots\}$ (cf. `\frac{1}{n}u`
  in Definition 1.1(b)); in Lean `ℕ` includes `0`, so positive-order/dimension hypotheses `1 ≤ n`
  and `1 ≤ k` are stated explicitly in Examples 3.5 and 3.6 alongside complementary `ru`-completeness
  theorems for `n = 0` and `k = 0`.
- **Section 4 statement discrepancies**: Three statement discrepancies in `arXiv:2412.21074v1`
  (`Lemma 4.1`, `Lemma 4.2`, and `Lemma 4.3(i)`) are documented in `## Formalization Notes` together
  with compiling counterexamples on genuine carriers and sharp amended theorems.
- **Infinite-dimensional joint witness**: `Papers.arxiv_2412_21074.positiveOBS_infiniteDim_joint_witness`
  constructs the non-identity multiplication semigroup $(S(s) f)(t) = e^{-s t} f(t)$ on the
  infinite-dimensional ordered Banach space `NormedSpace.ContDiffIcc 0 1 0` ($C^0[0, 1]$, closed
  generating normal cone), jointly witnessing all hypotheses and equivalent conclusions of
  Theorem 4.5.

## Module Organization

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2412_21074.lean` | Umbrella module re-exporting `Defs`, `Localization`, `PropertyRD`, `DomainRegularity`, and `PositiveOBS` |
| `Papers/arxiv_2412_21074/Defs.lean` | Semigroup continuity predicates (`Def 2.1`), compact-interval `[0, ε] → [0, M]` extension helpers, closed-cone `StronglyContinuousSemigroup` resolvent/generator bridges, and `exists_tsum_scaled_bound` |
| `Papers/arxiv_2412_21074/Localization.lean` | Section 2 localization at zero theorems (`Thm 2.2`, `Prop 2.3`, `Prop 2.4`, `Ex 2.5` Krengel nilpotent semigroup witness, `Thm 2.6`, `Thm 2.7`, `Cor 2.8`) |
| `Papers/arxiv_2412_21074/PropertyRD.lean` | Section 3 conditions `(R)` and `(D)` (`Def 3.1`, `Lem 3.2`, `Def 3.3`, `Thm 3.4`), `ContDiffIcc` and `SmoothMap` `ru`-completeness dichotomy (`Ex 3.5`, `Ex 3.6`), and `ruc` localization (`Thm 3.7`) |
| `Papers/arxiv_2412_21074/DomainRegularity.lean` | Section 4a generator-domain regularity and norm-vs-`ru` lemmas (`Lem 4.1`, `Lem 4.2`, `Lem 4.3`) with counterexamples and amended statements |
| `Papers/arxiv_2412_21074/PositiveOBS.lean` | Section 4b main positive $C_0$-semigroup localization theorems (`Lem 4.4`, `Thm 4.5`) and `positiveOBS_infiniteDim_joint_witness` |
| `## Formalization Notes` | Documentation of the three Section 4 statement discrepancies in `arXiv:2412.21074v1` |

Shared ordered-vector-space, functional-space, and Banach-cone prerequisites live in
`PaperLib.Algebra.Order.OrderedVectorSpace.{OrderConvergence,RelativelyUniform}`,
`PaperLib.Analysis.C0DirectSum.Order`,
`PaperLib.Analysis.Distribution.SmoothMapOrder`,
`PaperLib.Analysis.FunctionalSpaces.ContDiffIcc`, and
`PaperLib.Analysis.Normed.BanachLattice.{ConeIntegral,ConeBoundedness}`.

## Source Correspondence (`main.tex`, `arXiv:2412.21074v1`)

All paper-specific declarations below reside in `namespace Papers.arxiv_2412_21074`:

| Source item (`main.tex`) | Lean declaration(s) | Notes |
|:--- |:--- |:--- |
| `Def 1.1` (`\label{def of convergences in OVS}`, L75) | `OrderedVectorSpace.{OrderTendsto,RuTendstoWith,RuTendsto,IsRuCauchyWith,IsRuCauchy}` | Canonical OVS convergence predicates |
| `Def 1.2` (`\label{def of subsets of OVS}`, L93) | `OrderedVectorSpace.{IsRuClosed,IsRuDense,IsRuComplete}` | Net and sequential characterizations |
| `Def 2.1` (`\label{def of r-cont semigroup}`, L145) | `IsRucAtZero`, `IsRuc`, `isRuc_iff_two_sided`, `IsRightRuc`, `IsOrderContinuousAtZero`, `IsOrderContinuousSemigroup`, `IsRightOrderContinuous`, `IsOrderBoundedAtZero` | `Defs.lean` |
| `Thm 2.2` (`\label{localization at zero}`, L167) | `isRuc_of_isRucAtZero_of_bdd_Icc`, `isOrderContinuousSemigroup_of_isOrderContinuousAtZero` | Generalizes (omits unused `IsGeneratingCone` and `T 0 = id`) |
| `Prop 2.3` (`\label{ruc and oc to C_0}`, L234) | `exists_stronglyContinuousSemigroup_of_isRucAtZero`, `exists_stronglyContinuousSemigroup_of_isOrderContinuousAtZero` | Upgrades to `TauCeti.Semigroups.StronglyContinuousSemigroup` |
| `Prop 2.4` (`\label{localization at zero of obz in OVS}`, L259) | `isOrderBoundedAtZero_tfae_of_pos` | Generalizes (omits unused `T 0 = id`) |
| `Ex 2.5` (`\label{example -(n+1)}`, L315) | `krengelNilpotent`, `krengelSemigroup`, `krengelSemigroup_example_witness` | Nilpotent semigroup on `C0DirectSum.KrengelSpace × C0DirectSum.KrengelSpace` |
| `Thm 2.6` (`\label{ob-ruc}`, L364) | `orbit_bdd_Icc_of_isRucAtZero`, `orbit_bdd_Icc_of_isOrderContinuousAtZero` | Generalizes to any positive sequence `r k → 0` and any `M ≥ 0` |
| `Thm 2.7` (`\label{loc-ruc}`, L419) | `isRightRuc_of_isRucAtZero_of_isOrderBounded`, `orderBounded_Icc_of_isRucAtZero_of_pos`, `isRuc_of_isRucAtZero_of_pos`, `isRightOrderContinuous_of_isOrderContinuousAtZero_of_orderContinuous` | `Localization.lean` |
| `Cor 2.8` (`\label{loc-ruc-gen}`, L464) | `isRuc_of_pos_at_cone` | `Localization.lean` |
| `Def 3.1` (`\label{R-property}`, L480) | `HasPropertyR`, `not_hasPropertyR_finsupp_nat_real` | `PropertyRD.lean` |
| `Lem 3.2` (`\label{C-prop}`, L490) | `hasPropertyR_tfae` | Four-way equivalence for `(R)` |
| `Def 3.3` (`\label{Def.5.1-KK2020}`, L546) | `HasPropertyD` | `PropertyRD.lean` |
| `Thm 3.4` (`\label{R implies D}`, L565) | `hasPropertyR_imp_hasPropertyD` | `(R) ⇒ (D)` under `IsGeneratingCone` |
| `Ex 3.5` (`\label{OBS with (R)}`, L615) | `contDiffIcc_unit_hasPropertyR_not_isRuComplete`, `contDiffIcc_hasPropertyR_not_isRuComplete`, `contDiffIcc_zero_isRuComplete` | Explicit `1 ≤ n` (positive-integer convention) + `n = 0` completeness |
| `Ex 3.6` (`\label{OVS with (R)}`, L622) | `smoothMap_hasPropertyR_not_isRuComplete`, `smoothMap_dim_zero_isRuComplete` | Explicit `1 ≤ k` (positive-integer convention) + `k = 0` completeness |
| `Thm 3.7` (`\label{Thm.5.7-KK2020}`, L631) | `isRuc_iff_isRuDense_and_isOrderBoundedAtZero` | `PropertyRD.lean` |
| `Lem 4.1` (`\label{localization at zero 1}`, L669) | `almostArchDecaySemigroup_ruc_not_isOrderContinuousAtZero`, `IsRucAtZero.isOrderContinuousAtZero`, `isOrderContinuousAtZero_of_isClosed_of_isRucAtZero` | Disproved for almost Archimedean OVSs; repaired under `IsArchimedeanOVS` / closed cone (`## Formalization Notes` Item 1) |
| `Lem 4.2` (`\label{normtoru}`, L680) | `subseq_ruTendsto_of_tendsto`, `contDiffIcc_not_tendsto_of_subseq_ruTendsto`, `tendsto_iff_forall_subseq_exists_ruTendsto` | `(i) ⇒ (ii)` holds unconditionally; `(ii) ⇒ (i)` repaired with `IsNormalCone` (`## Formalization Notes` Item 2) |
| `Lem 4.3` (`\label{Lemma 2.2-OBS}`, L712) | `shearSemigroup_growthBound_unbounded`, `exists_domain_abs_le_exp_smul_of_growthBound_lt`, `exists_domain_abs_le_exp_smul`, `ruTendsto_domain` | Part `(i)` repaired for `S.growthBound < λ` (`ω < λ`); part `(ii)` omits unused `IsNormalCone` (`## Formalization Notes` Item 3) |
| `Lem 4.4` (`\label{ob0 to ruc0}`, L794) | `isRucAtZero_of_isOrderBoundedAtZero` | Generalizes (omits unused `IsNormalCone`) |
| `Thm 4.5` (`\label{localization at zero of onbd in OBS}`, L821) | `isRuc_tfae_of_pos`, `positiveOBS_infiniteDim_joint_witness` | Generalizes (omits unused `IsNormalCone`); infinite-dimensional witness on `ContDiffIcc 0 1 0` |
