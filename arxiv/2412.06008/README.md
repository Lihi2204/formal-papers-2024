# Smoothness of Random Self-Similar Measures on the Line and the Existence of Interior Points (`arXiv:2412.06008`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free, standard Lean axioms Lean 4 (`v4.36.0`) formalization of:

> **Balázs Bárány and Michał Rams**, *Smoothness of random self-similar measures on the line and the existence of interior points* (`internalpoints_revision_M.tex`).

Every definition, lemma, proposition, theorem, corollary, and sharpness remark in the paper is formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers using **only the three standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) — including Carleson's $L^2(\mathbb{R})$ Fourier inversion theorem (`CarlesonHuntReal`), Kolmogorov's continuity theorem on arbitrary bounded subsets of $\mathbb{R}$ (`KolmogorovContinuity.Subset`), Plancherel $L^2$ measure absolute continuity (`PlancherelDensity`), and Carathéodory joint measurability (`CaratheodoryJoint`).

---

## Formalization Notes

*Paper*: Balázs Bárány and Michał Rams, "Smoothness of random self-similar measures on the line and the existence of interior points" (`internalpoints_revision_M.tex`).

Both top-level results of the paper — Theorem 1.1 and Corollary 1.2 — as well as Proposition 2.3, Lemma 3.2, and Proposition 3.3 hold under standard Lean axioms under their **exact published hypotheses**. Two minor points of precision are clarified in the formalization: in Section 2, Lemma 2.4 states measurability using the classical product-completion measurability convention (as reflected in its proof and its application in Theorem 1.1); and in Section 3, one intermediate display in the proof of Proposition 3.3 drops a factor of $2$ in an exponent without affecting any theorem statement.

---

### 1. Lemma 2.4: Product-Completion Measurability Convention

1. **Exact source location**:
   `internalpoints_revision_M.tex`, Section 2, Lemma 2.4, statement at lines 337–344 and proof at lines 345–367 (applied in the proof of Theorem 1.1 at lines 589–592).

2. **Clarification of the convention**:
   Lemma 2.4 lets $(X, \mu)$ and $(Y, \nu)$ be compact separable metric spaces equipped with Borel measures and assumes $f : X \times Y \to \mathbb{R}$ satisfies:
   - for $\nu$-almost every $y \in Y$, $x \mapsto f(x, y)$ is continuous;
   - there exists a dense sequence $(x_i)_i \subseteq X$ such that $y \mapsto f(x_i, y)$ is Borel measurable for every $i$.

   The conclusion states "Then $f$ is measurable" under the classical product-completion measurability convention: lines 360–364 of its proof decompose $A = f^{-1}(I)$ as $A = A' \cup (A \setminus A')$ with $A'$ Borel and $A \setminus A' \subseteq X \times \bigl(Y_0 \cup \bigcup_i Y_1(x_i)\bigr)$ of $(\mu \otimes \nu)$-measure zero, concluding measurability because a subset of a $(\mu \otimes \nu)$-null set is measurable in the **Lebesgue completion** of $\mu \otimes \nu$ (as explicitly written when Lemma 2.4 is invoked at line 589: *"measurable with respect to $\mathcal{L}|_I \times \mathbb{P}$"*).

   In Lean 4, `Measurable f` on `X × Y` denotes literal product-Borel measurability, whereas `NullMeasurable f (μ.prod ν)` denotes measurability with respect to the completion of `μ × ν`. Without passing to the completion, literal Borel measurability `Measurable f` does not hold in general, even when $X = Y = [0, 1]$ equipped with Lebesgue Borel probability measure $\mu = \nu = \mathcal{L}|_{[0, 1]}$:
   - The middle-thirds Cantor set $C \subseteq [0, 1]$ has cardinality $\mathfrak{c} = 2^{\aleph_0}$ and $\mathcal{L}(C) = 0$, whereas the Borel $\sigma$-algebra $\mathcal{B}([0, 1])$ on a second-countable space has cardinality at most $\mathfrak{c} < 2^{\mathfrak{c}} = \#\mathcal{P}(C)$, so there exists a subset $S \subseteq C$ with $\mathcal{L}(S) = 0$ and $S \notin \mathcal{B}([0, 1])$.
   - Choosing $x_* = \sqrt{2}/2 \in [0, 1] \setminus \mathbb{Q}$ and enumerating $[0, 1] \cap \mathbb{Q}$ as $(d_i)_{i \in \mathbb{N}}$ (dense in $[0, 1]$, with $d_i \ne x_*$ for all $i$), the function $f(x, y) = 1$ if $x = x_*$ and $y \in S$ (and $0$ otherwise) satisfies all hypotheses of Lemma 2.4 yet $f(x_*, \cdot)^{-1}(\{1\}) = S \notin \mathcal{B}([0, 1])$.

3. **Compiling Lean 4 illustration**:
   - General library theorem: `MeasureTheory.exists_not_measurable_of_ae_continuous_of_measurable_denseSeq` in `PaperLib/MeasureTheory/Constructions/CaratheodoryJoint.lean`.
   - Paper-level compact Borel probability specialization: `Papers.arxiv_2412_06008.exists_compact_borel_prob_not_measurable_of_ae_continuous_of_measurable_denseSeq` in `Papers/arxiv_2412_06008/DensityProcess.lean`, proving `CompactSpace unitInterval ∧ SeparableSpace unitInterval ∧ BorelSpace unitInterval ∧ IsProbabilityMeasure (volume : Measure unitInterval)` together with all hypotheses of Lemma 2.4, `NullMeasurable f (volume.prod volume)`, and `¬ Measurable f`.

4. **Formalized statements**:
   - **Completion measurability (exact match to ll. 360–364 and l. 589)**: `MeasureTheory.nullMeasurable_of_ae_continuous_of_measurable_denseSeq` (`PaperLib/MeasureTheory/Constructions/CaratheodoryJoint.lean`), establishing `NullMeasurable f (μ.prod ν)`.
   - **Product-Borel modification**: `Papers.arxiv_2412_06008.exists_measurable_modification_of_ae_continuous_of_measurable_denseSeq` (`Papers/arxiv_2412_06008/DensityProcess.lean`), producing a product-Borel `Measurable g` with `∀ᵐ y ∂ν, ∀ x : X, g (x, y) = f (x, y)` and `g =ᵐ[μ.prod ν] f`.
   - **Everywhere-continuous Borel case**: `MeasureTheory.measurable_of_continuous_left_of_measurable_denseSeq` (`PaperLib/MeasureTheory/Constructions/CaratheodoryJoint.lean`) proves literal `Measurable f` when $x \mapsto f(x, y)$ is continuous for *every* $y \in Y$.

---

### 2. Internal Proof Calculation Note: Exponent $-1 - 2\gamma$ in Proposition 3.3 (Line 539)

- **Location**: `internalpoints_revision_M.tex`, proof of Proposition 3.3, display line 539 and Eq. (3.6) (line 550).
- **Detail**: Inverting the laminar upper-triangular cluster coordinates $\eta_k = \lambda_{v_k} \sum_{\ell \in S_k} \xi_\ell$ expresses each $\xi_k = \lambda_{v_k}^{-1} \eta_k - \sum_{m \in \mathrm{ch}(k)} \lambda_{v_m}^{-1} \eta_m$, so each $\lambda_{v_m}^{-1} \eta_m$ appears at most twice in $\prod_{k=1}^p |\xi_k|^\gamma$ (at $m$ and at its laminar parent in $\{1, \ldots, m - 1\}$). Together with the Jacobian factor $\prod_{m=1}^p \lambda_{v_m}^{-1}$, peeling the $\eta$-integrals yields $\prod_{k=2}^p \lambda_{\omega^{(k), N_k}}^{-1 - 2\gamma}$ (requiring $1 + 2\gamma < \min(s', M)$, matching the authors' own commented energy exponent $1 + 2\gamma$ at lines 469–471) rather than $\lambda_{\omega^{(k), N_k}}^{-1 - \gamma}$.
- **Impact on statements**: Zero impact on any theorem or proposition statement. Since $1 < s'$ and $1 < M$, choosing $\gamma > 0$ with $1 + 2\gamma < \min(s', M)$ and an even integer $p = 2m$ with $p\gamma > 1$ proves Proposition 3.3 (`Papers.arxiv_2412_06008.exists_holderModification_carlesonGoodPoints`), Theorem 1.1 (`Papers.arxiv_2412_06008.ae_treePerturbMeasure_absolutelyContinuous_and_holderDensity`), and Corollary 1.2 (`Papers.arxiv_2412_06008.ae_treePerturbMeasure_exists_Ioo_subset_randomAttractor`) under their exact published hypotheses (`Papers/arxiv_2412_06008/TreeMoments.lean` and `Papers/arxiv_2412_06008/HolderDensity.lean`).

## Source & Attribution

- **Title**: *Smoothness of random self-similar measures on the line and the existence of interior points*
- **Author(s)**: Balázs Bárány, Michał Rams
- **Copyright**: Copyright © 2025 Balázs Bárány, Michał Rams (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.06008 (`arXiv:2412.06008v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## 1. Reusable Infrastructure (`PaperLib/`)

| Module | Lines | Mathematical Scope |
|:--- | ---: |:--- |
| `PaperLib/Analysis/Bochner/PlancherelDensity.lean` | 698 | Finite Borel measure $\mu$ on $\mathbb{R}$ has $\hat{\mu} \in L^2(\mathbb{R})$ iff $\mu \ll \mathrm{Leb}$ with $\frac{\mathrm{d}\mu}{\mathrm{d}x} \in L^2(\mathbb{R})$, plus Plancherel energy identity $\int (\frac{\mathrm{d}\mu}{\mathrm{d}x})^2 = \frac{1}{2\pi}\int |\hat{\mu}|^2$ and algebraic decay corollary ($M > 1/2$). |
| `PaperLib/Analysis/HarmonicAnalysis/CarlesonHuntReal.lean` | 1,315 | Real-line symmetric Carleson maximal operator $L^2(\mathbb{R})$ bound (from `CarlesonHunt.lintegral_iSup_carlesonOp_le`) and Lebesgue-a.e. convergence of symmetric truncated inverse Fourier integrals on $L^2(\mathbb{R})$ (Theorem 2.1). |
| `PaperLib/MeasureTheory/Constructions/CaratheodoryJoint.lean` | 692 | Carathéodory Borel selectors, $(\mu \otimes \nu)$-null measurability and Borel modification under $\nu$-a.e. continuity and countable dense-sequence measurability, plus Cantor-set non-Borel counterexample on $[0, 1]^2$. |
| `PaperLib/Probability/StochasticProcess/KolmogorovContinuity/Subset.lean` | 900 | Kolmogorov–Chentsov $\gamma$-Hölder modification theorem indexed by arbitrary bounded subsets $T \subseteq \mathbb{R}$ (`Bornology.IsBounded T`) with measurable closure extension across $T \subseteq S \subseteq \overline{T}$ (Theorem 2.2). |

Stacks-Project-style textbook expositions are integrated in `PaperLib/Analysis/Bochner`, `PaperLib/Analysis/HarmonicAnalysis`, `PaperLib/MeasureTheory/Constructions`, and `PaperLib/Probability/StochasticProcess`.

---

## 2. Paper Modules (`Papers/arxiv_2412_06008/`)

| Module | Lines | Scope |
|:--- | ---: |:--- |
| `Papers/arxiv_2412_06008/RandomIFS.lean` | 1,298 | §1 setup: random coding map $\Pi_{\underline{\Theta}}$, attractor $\Lambda_{\underline{\Theta}}$, projected measure $\nu_{\underline{\Theta}}$, tree laws `treePerturbMeasure` & `boundedTreeMeasure`, symbolic Frostman local dimension `HasSymbolicLocalDimGt` (Eq. (1.4)), Moran bound $s' \le s$, `HasCompactSupportLaw`, `HasFourierPowerDecay` (Eq. (1.3)), and cardinal B-spline witnesses `uniformSumLaw`. |
| `Papers/arxiv_2412_06008/TreeMoments.lean` | 1,481 | §§2–3 Fourier moments: finite-word tree expectation factorization, minimal separating prefix tree (`splitDepth`, `splitWord`, `splitCluster`), upper-triangular Jacobian peeling, Proposition 2.3, and $p$-point weighted Fourier moment integrability (Eqs. (3.6)–(3.7)). |
| `Papers/arxiv_2412_06008/DensityProcess.lean` | 1,294 | §§2–3 density process: Carleson $L^2$ measure bridges, Lemma 2.4 completion-measurability & Borel modification, symmetric open-ball differentiation (Eq. (3.1)), jointly continuous $Z_\delta(x, \underline{\Theta})$, jointly Borel $\vartheta_{\underline{\Theta}}(x)$, time-space Carleson set $T$, and good set $\mathcal{T}$ (Lemma 3.2). |
| `Papers/arxiv_2412_06008/HolderDensity.lean` | 669 | §3 Hölder modification: unconditional full-measure properties of $T$ and $\mathcal{T}$, Fatou–Fubini $L^{2m}$ increment bound (Eqs. (3.4), (3.5)), and Proposition 3.3. |
| `Papers/arxiv_2412_06008/MainTheorem.lean` | 924 | §§1 & 3 main results: boundary-collar vanishing & global Hölder extension on $\mathbb{R}$, Theorem 1.1, sharp quantitative exponent range, Corollary 1.2, deterministic subcritical sharpness, and 3-branch joint witness. |
| `Papers/arxiv_2412_06008.lean` | 166 | Top-level umbrella re-exporting all five paper modules. |

---

## 3. Source-to-Lean Correspondence

| Paper Item | Source Location | Main Lean Declarations |
|:--- |:--- |:--- |
| Similarity dimension (Eq. (1.1)) & natural Bernoulli measure | §1, ll. 160–185 | `Dynamics.similarityDim`, `Dynamics.bernoulliSymMeasure`, `Papers.arxiv_2412_06008.hasSymbolicLocalDimGt_bernoulliSymMeasure_similarityDim` |
| Compactly supported Fourier-decaying perturbation (Eq. (1.3)) | §1, ll. 202–206 | `Papers.arxiv_2412_06008.HasCompactSupportLaw`, `Papers.arxiv_2412_06008.HasFourierPowerDecay`, `Papers.arxiv_2412_06008.uniformSumLaw`, `Papers.arxiv_2412_06008.exists_hasCompactSupportLaw_and_hasFourierPowerDecay` |
| Random tree space $\mathbb{T}$, law $\mathbb{P}$, coding $\Pi_{\underline{\Theta}}$, attractor $\Lambda_{\underline{\Theta}}$, measure $\nu_{\underline{\Theta}}$ | §1, ll. 208–218 | `Papers.arxiv_2412_06008.treePerturbMeasure`, `Papers.arxiv_2412_06008.BoundedPerturbSpace`, `Papers.arxiv_2412_06008.boundedTreeMeasure`, `Papers.arxiv_2412_06008.randomCodingMap`, `Papers.arxiv_2412_06008.randomAttractor`, `Papers.arxiv_2412_06008.randomProjMeasure` |
| Symbolic local dimension (Eq. (1.4)) & $s' \le s$ | §1, ll. 225–230 | `Papers.arxiv_2412_06008.HasSymbolicLocalDimGt`, `Papers.arxiv_2412_06008.HasSymbolicLocalDimGt.le_similarityDim`, `Papers.arxiv_2412_06008.HasSymbolicLocalDimGt.one_lt_similarityDim` |
| **Theorem 1.1** | §1, ll. 232–234; §3, ll. 587–598 | `Papers.arxiv_2412_06008.ae_treePerturbMeasure_absolutelyContinuous_and_holderDensity`, `Papers.arxiv_2412_06008.ae_treePerturbMeasure_absolutelyContinuous_and_holderDensity_of_one_lt`, `Papers.arxiv_2412_06008.ae_treePerturbMeasure_holderDensity_forall_lt` |
| **Corollary 1.2** | §1, ll. 238–240; §3, ll. 600–602 | `Papers.arxiv_2412_06008.ae_treePerturbMeasure_exists_Ioo_subset_randomAttractor`, `Papers.arxiv_2412_06008.ae_treePerturbMeasure_exists_Ioo_subset_randomAttractor_of_one_lt`, `Papers.arxiv_2412_06008.ae_treePerturbMeasure_interior_randomAttractor_nonempty` |
| Subcritical similarity- & symbolic-dimension sharpness | §1, ll. 242–246 | `Papers.arxiv_2412_06008.volume_randomAttractor_eq_zero_of_similarityDim_lt_one`, `Papers.arxiv_2412_06008.not_exists_bdd_density_randomProjMeasure_of_frequently_gt` |
| Theorem 2.1 (Carleson) | §2, ll. 298–303 | `MeasureTheory.ae_tendsto_angularTruncatedFourierInv_of_memLp_two`, `Papers.arxiv_2412_06008.ae_tendsto_angularTruncatedFourierInv_re_nat_charFun_rnDeriv` |
| Theorem 2.2 (Kolmogorov) | §2, ll. 309–315 | `ProbabilityTheory.exists_holderModification_of_isBounded_integral`, `Papers.arxiv_2412_06008.exists_holderModification_randomDensity` |
| Proposition 2.3 | §2, ll. 329–333 | `Papers.arxiv_2412_06008.ae_boundedTreeMeasure_absolutelyContinuous_and_memLp_rnDeriv_two`, `Papers.arxiv_2412_06008.ae_treePerturbMeasure_absolutelyContinuous_and_memLp_rnDeriv_two_of_le` |
| Lemma 2.4 (completion measurability + Borel modification) | §2, ll. 337–367 | `Papers.arxiv_2412_06008.exists_compact_borel_prob_not_measurable_of_ae_continuous_of_measurable_denseSeq`, `MeasureTheory.nullMeasurable_of_ae_continuous_of_measurable_denseSeq`, `Papers.arxiv_2412_06008.exists_measurable_modification_of_ae_continuous_of_measurable_denseSeq` |
| Open-ball differentiation (Eq. (3.1)) & Lemma 3.1 ($Z_r$, Borel $\vartheta_{\underline{\Theta}}$) | §3, ll. 386–413 | `Papers.arxiv_2412_06008.ae_tendsto_measure_ball_div_two_mul_rnDeriv`, `Papers.arxiv_2412_06008.smoothedBallDensity`, `Papers.arxiv_2412_06008.randomDensity`, `Papers.arxiv_2412_06008.measurable_uncurry_randomDensity`, `Papers.arxiv_2412_06008.ae_randomDensity_eq_rnDeriv` |
| Lemma 3.2 ($T$ and $\mathcal{T}$) | §3, ll. 425–451 | `Papers.arxiv_2412_06008.carlesonDensitySet`, `Papers.arxiv_2412_06008.carlesonGoodPoints`, `Papers.arxiv_2412_06008.measure_compl_carlesonDensitySet_eq_zero_of_fourierPowerDecay`, `Papers.arxiv_2412_06008.volume_randomSupportInterval_diff_carlesonGoodPoints_eq_zero_of_fourierPowerDecay` |
| Proposition 3.3 & Fatou–Fubini moment bound | §3, ll. 458–585 | `Papers.arxiv_2412_06008.integrable_prod_rpow_mul_norm_integral_prod_charFun_randomProjMeasure`, `Papers.arxiv_2412_06008.exists_integral_sub_randomDensity_rpow_even_le`, `Papers.arxiv_2412_06008.exists_holderModification_carlesonGoodPoints_of_le` |

---

## 4. Verification Summary

- **`sorry` / `admit` count**: `0`
- **Formalization notes**: documented with compiling counterexample in `## Formalization Notes`
