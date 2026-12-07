# Formalization of `arXiv:2404.17696` — New Second-Order Optimality Conditions for Directional Optimality

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Wei Ouyang, Jane J. Ye, and Binbin Zhang, *"New Second-Order Optimality
Conditions for Directional Optimality of a General Set-Constrained Optimization Problem"*
(`arXiv:2404.17696`; *SIAM Journal on Optimization*, 2025, DOI `10.1137/24m1657493`).

All definitions, propositions, lemmas, theorems, corollaries, and concrete examples in the compiled
source `main.tex` are formally verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). All cited external variational-analysis pillars
(including directional Clarke polarity, directional MSCQ from FOSCMS/RCQ, second-order tangent
set calculus, Ekeland variational arguments, and Sion minimax / conic linear duality) are proved
from first principles alongside the paper's results. Two minor repairable source discrepancies
(Lemma 4.13 subsequence passage and Example 4.3's contingent cone $T_C(0) = \mathbb{R}$) are
documented with compiling counterexamples and repairs in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *New Second-Order Optimality Conditions for Directional Optimality of a General Set-Constrained Optimization Problem*
- **Author(s)**: Wei Ouyang, Jane J. Ye, Binbin Zhang
- **Copyright**: Copyright © 2025 Wei Ouyang, Jane J. Ye, Binbin Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.17696 (`arXiv:2404.17696v2`); DOI: https://doi.org/10.1137/24m1657493; SIAM Journal on Optimization
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalization scope**: Complete coverage of Sections 1–4 of `arXiv:2404.17696`, including all
  22 core definitions/lemmas/propositions/theorems/corollaries and all 6 concrete examples
  (plus the cusp variant in §4).
- **Generalizations relative to source**:
  - Abstract Hilbert/Banach space results (`Defs`, `SecondOrderGeometry`, `AbstractOptimality`,
    and parts of `NecessaryConditions` / `SufficientConditions`) are stated in natural generality
    on universe-polymorphic `NormedAddCommGroup` / `InnerProductSpace ℝ` spaces without
    unnecessary `ℝⁿ` coordinate pins.
  - Several geometry, subregularity, and duality results omit unused hypotheses from the prose
    statements, strictly strengthening them: `SecondOrderGeometry` lemmas drop unused
    closedness/basepoint hypotheses where valid unconditionally, `SecondOrderSubregularity`
    Proposition 2.7 bounds/equalities hold without requiring `[FiniteDimensional ℝ F]`,
    `dirClarkeMultiplier_tfae` (Proposition 4.9) omits unused minimality assumptions (`hf`, `hmin`,
    `hgrad`), and `second_order_necessary_dirClarke_tangent` (Corollary 4.10(ii)) omits the
    redundant `T_K^2 ≠ ∅` hypothesis (implied by `Kd.Nonempty` and `Kd ⊆ T_K^2`).

## Module Architecture

Root import module: [`Papers/arxiv_2404_17696.lean`](Papers/arxiv_2404_17696/) (`namespace Papers.arxiv_2404_17696`).

| Module | Contents | Source Anchor (`main.tex`) |
| :--- | :--- | :--- |
| `Defs.lean` | Directional neighborhoods `dirNbhd`, directional cones (`dirLimitingNormalCone`, `dirClarkeTangentCone`, `dirClarkeNormalCone`, `asympSecondOrderTangentCone`), support functions (`supportFn`, `lowerGenSupportFun`), constraint qualifications (`IsDirMetricallySubregularWith`, `HasDirMSCQWith`, `HasDirMSCQ`, `HasDirFOSCMS`, `HasDirRCQ`, `HasDirNondegeneracy`), optimality predicates, Lagrangians, multiplier sets, Taylor remainder | §1 (`72–86`), §2.1 (`231–303`), §2.2 (`387–417`), §3 (`529–533`), §4 (`704–706, 798–802, 871–877, 941, 988`) |
| `SecondOrderGeometry.lean` | Closedness, conic invariance, `T_S''(x;0) = T_S(x)`, Proposition 2.2, Eq. (14) (positive-scaling homogeneity), directional Clarke polarity (Gfrerer et al., 2022, Prop. 3), Proposition 2.3, Lemma 2.4 | §2.1 (`231–375`) |
| `Subregularity.lean` | Lemma 2.6 (Eq. (17)) directional normal-cone chain rule under directional MSCQ | §2.2 (`420–433`) |
| `DirMSCQOfFOSCMS.lean` | First-principles proof of Gfrerer & Klatte (2016, Theorem 1): `HasDirFOSCMS.hasDirMSCQ` and `HasDirRCQ.hasDirMSCQ` | §2.1 (`372–377`), §4 (`873–877, 894`) |
| `SecondOrderSubregularity.lean` | First-order tangent characterization (§4, `main.tex:686`), Proposition 2.7 (Eqs. (18)–(21)), Proposition 2.8 | §2.2 (`435–518`), §4 (`686`) |
| `AbstractOptimality.lean` | Directional optimality remarks, Proposition 3.2, Proposition 3.4 | §3 (`522–661`) |
| `NecessaryConditions.lean` | Proposition 4.1, Theorem 4.2, Theorem 4.4, Proposition 4.6, Theorem 4.7 | §4 (`688–865`) |
| `ClarkeDuality.lean` | Compactness of `dirClarkeMultiplierSet` under `HasDirRCQ`, Proposition 4.9, Corollary 4.10, directional nondegeneracy uniqueness (Gfrerer et al., 2022, Lemma 7), Corollary 4.11 | §4 (`871–953`) |
| `SufficientConditions.lean` | Lemma 4.13 counterexample and subsequence repair, Theorem 4.14, Corollary 4.15 | §4 (`971–1052`) |
| `Examples.lean` | Example 2.5, Example 3.3, Example 3.5, Example 4.16 (and cusp variant) | §2.1 (`377–381`), §3 (`624–627, 665–674`), §4 (`1061–1090`) |
| `ExamplesSetConstrained.lean` | Example 4.3 (including $T_C(0) = \mathbb{R}$ verification) and Example 4.12 | §4 (`746–760, 956–966`) |

## Canonical Shared Carriers

The formalization reuses shared carriers from `Mathlib`, `TauCeti`, and `PaperLib`:
- `posTangentConeAt` (`Mathlib.Analysis.Calculus.TangentCone.Defs`, `PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus`)
- `VariationalAnalysis.secondOrderTangentSet` (`PaperLib.Optimization.VariationalAnalysis.SecondOrderTangent`)
- `VariationalAnalysis.innerFrechetNormalCone`, `VariationalAnalysis.innerLimitingNormalCone` (`PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus`)
- `VariationalAnalysis.supportFun` (`PaperLib.Optimization.VariationalAnalysis.InfimalConvolution`)
- `Optimization.polarCone` (`PaperLib.Optimization.TrustRegion.ProjectedGradient`)
- `TauCeti.ekeland_on_isClosed` (`PaperLib.Analysis.Variational.Ekeland`)
- `Optimization.forall_exists_le_iff_exists_forall_le_of_convexOn_concaveOn` (`PaperLib.Optimization.Minimax.SionMinimax`)
- `PaperLib.Optimization.QuasiFejer.MetricSubregularity` and `PaperLib.Optimization.VariationalAnalysis.{LimitingSumRule,LimitingCoincidence,SubregularityCalculus}`

## Verification

Build, lint, module-system compliance, and axiom verification:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2404_17696
lake exe axioms --module Papers.arxiv_2404_17696
```

## Formalization Notes

The notes below record two minor statement adjustments relative to the compiled LaTeX source `main.tex`
of Wei Ouyang, Jane J. Ye, and Binbin Zhang, *"New Second-Order Optimality Conditions for Directional
Optimality of a General Set-Constrained Optimization Problem"* (`arXiv:2404.17696`, published in
*SIAM Journal on Optimization*, 2025, DOI `https://doi.org/10.1137/24m1657493`).

Both items below are minor, locally repairable statement discrepancies; all repaired statements and
all downstream theorems, corollaries, and examples are formally verified in Lean 4 under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Lemma 4.13 (`main.tex:971-977`) — Missing Subsequence Passage

- **Source location**: Section 4 (`main.tex:971-977`), Lemma 4.13
  (attributed to Jiménez and Novo, *Appl. Math. Optim.* 49, 2004, Lemma 3.4).
- **Literal source statement**: Given a closed (or arbitrary) set $S \subseteq \mathbb{R}^n$,
  $\bar x \in S$, and a sequence $x_k \in S \setminus \{\bar x\}$ converging to $\bar x$ with
  $t_k^{-1}(x_k - \bar x) \to d \in T_S(\bar x) \setminus \{0\}$ ($t_k := \|x_k - \bar x\|$), the
  statement asserts without passing to a subsequence that either the parabolic difference quotients
  $\frac{x_k - \bar x - t_k d}{\frac{1}{2} t_k^2}$ converge to some $w \in T_S^2(\bar x; d) \cap
  \{d\}^\bot$, or there exists $r_k \downarrow 0$ with $t_k / r_k \to 0$ such that
  $\frac{x_k - \bar x - t_k d}{\frac{1}{2} t_k r_k}$ converges to some
  $w \in T_S''(\bar x; d) \cap (\{d\}^\bot \setminus \{0\})$.
- **Discrepancy**: Without passing to a subsequence of $(x_k)$, the dichotomy fails even for closed
  sets $S \subseteq \mathbb{R}^2$. Taking $S = \{(x_1, x_2) \in \mathbb{R}^2 \mid x_2^2 = x_1^4 / 4\}$,
  $\bar x = (0, 0)$, $d = (1, 0) \in T_S(\bar x)$, and $x_k = (s_k, (-1)^k s_k^2 / 2)$ with
  $s_k = 1 / (k + 1)$, we have $x_k \in S \setminus \{\bar x\}$, $x_k \to \bar x$, and
  $t_k^{-1}(x_k - \bar x) \to d$, yet the parabolic quotients alternate between $(0, 1)$ and
  $(0, -1)$ and fail to converge, while any scaling sequence $r_k \downarrow 0$ with
  $t_k / r_k \to 0$ forces the asymptotic quotients to converge to $0$ rather than a nonzero vector.
- **Formalization & Repair**:
  - Counterexample (`Papers.arxiv_2404_17696.lemma_li_literal_counterexample`,
    `Papers/arxiv_2404_17696/SufficientConditions.lean`): formally refutes the un-subsequenced
    statement under all standing hypotheses ($S$ closed in $\mathbb{R}^2$, $\bar x \in S$,
    $x_k \in S \setminus \{\bar x\}$, $x_k \to \bar x$, $d \in T_S(\bar x) \setminus \{0\}$,
    $\|x_k - \bar x\|^{-1}(x_k - \bar x) \to d$).
  - Repair (`Papers.arxiv_2404_17696.exists_subseq_secondOrderTangent_or_asymp`,
    `Papers/arxiv_2404_17696/SufficientConditions.lean`): proves the sharp subsequence version,
    yielding a strictly increasing subsequence $\varphi : \mathbb{N} \to \mathbb{N}$ along which
    one of the two limits exists in $T_S^2(\bar x; d) \cap \{d\}^\bot$ or
    $T_S''(\bar x; d) \cap (\{d\}^\bot \setminus \{0\})$. This subsequence form suffices verbatim
    for the contradiction proof of Theorem 4.14 (`second_order_sufficient_dir`) and
    Corollary 4.15.

---

### 2. Example 4.3 (`main.tex:751`) — Contingent Cone $T_C(0) = \mathbb{R}$

- **Source location**: Section 4 (`main.tex:751`), Example 4.3.
- **Literal source statement**: For $g(x) = (x^2, x)$, $K = \{(u, v) \in \mathbb{R}^2 \mid (u - 1)^2 + v^2 \le 1\}$,
  $C := g^{-1}(K) = [-1, 1]$, and $\bar x = 0$, line 751 writes $d \in T_C(\bar x) = \mathbb{R}_+$
  for $d = 1$.
- **Discrepancy**: Because $\bar x = 0$ lies in the interior of $C = [-1, 1]$, the contingent cone
  at $0$ is $T_C(0) = \mathbb{R}$, not $\mathbb{R}_+$. (All remaining assertions of Example 4.3
  — $d = 1 \in T_C(0)$, $T_C''(0; 1) = T_C^2(0; 1) = \mathbb{R}$, $\Omega = \{2\} \times \mathbb{R}
  \subsetneq T_K^2(g(0); Dg(0) d) = \{w \in \mathbb{R}^2 \mid w_1 \ge 1\}$, directional MSCQ with
  $\kappa = 1$, and the comparison between $\sigma_\Omega$ and $\sigma_{T_K^2}$ — are completely
  unaffected.)
- **Formalization & Repair**:
  - `Papers.arxiv_2404_17696.posTangentConeAt_example43`
    (`Papers/arxiv_2404_17696/ExamplesSetConstrained.lean`) proves
    `posTangentConeAt (example43Map ⁻¹' example43Set) 0 = Set.univ` together with
    `posTangentConeAt (example43Map ⁻¹' example43Set) 0 ≠ {d : ℝ | 0 ≤ d}`.

---

### Minor Notational Remarks (No Mathematical Discrepancy)

For clarity during formalization, the Lean development also uses typed Hilbert-space codomain
vectors `lam : F` in `dirMMultiplierSet` and `dirClarkeMultiplierSet` (`main.tex:705, 872` write
$\lambda \in \mathbb{R}^n$ instead of $\mathbb{R}^m$), notes that the distance equality in
Example 4.3 (`main.tex:751`) holds on the directional MSCQ neighborhood $0 + V_{1, 1}(1)$ (and
throughout $[-1, 1]$; `infDist_preimage_eq_on_dirNbhd_example43`), while globally
$d(x, g^{-1}(K)) \le d(g(x), K)$ is strict for $|x| > 1$ (`infDist_preimage_le_example43`), and
corrects the obvious typographical slip $\nabla g(\bar x)(d, d)$ to $\nabla^2 g(\bar x)(d, d)$ in
the proof of Theorem 4.4 (`main.tex:794`).
