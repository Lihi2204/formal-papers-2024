# On the MacWilliams Theorem over Codes and Lattices (`arXiv:2407.20874`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Zhiyong Zheng, Fengxia Liu, and Kun Tian,
*"On the MacWilliams Theorem over Codes and Lattices"* (`arXiv:2407.20874`), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On the MacWilliams Theorem over Codes and Lattices*
- **Author(s)**: Zhiyong Zheng, Fengxia Liu, Kun Tian
- **Copyright**: Copyright © 2024 Zhiyong Zheng, Fengxia Liu, Kun Tian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.20874 (`arXiv:2407.20874v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, propositions, and theorems in
`main.tex` (`arXiv:2407.20874`):

1. **Matrix finite Fourier transform and the $m$-tuple MacWilliams identity** (Section 1.1 and
   Section 2): classical MacWilliams identities (Eqs. 1.1–1.2), effective length weight and block
   linear codes over $F_q^{m \times n}$, trace pairing and matrix Fourier transform
   (Definition 2.1, inversion formula, Lemmas 2.1–2.2), and **Theorem 1** (Eq. 1.3 and its
   homogeneous form).
2. **MacWilliams distribution and code smoothing parameter** (Section 1.2, Section 3, and the
   Section 5 lower bound): MacWilliams probability mass functions on $C$ and on $F_q^n / C$, the
   smoothing parameter $\eta_\epsilon(C)$ (Definition 1.1, Eq. 1.4 / 3.1), **Proposition 3.1**,
   **Theorem 2** (statistical closeness to uniform, plus convergence as $z \to 1^-$), and the
   rough lower bound for $\eta_\epsilon(C)$ in Section 5 (`main.tex:596`).
3. **Lattice Poisson summation and theta functions** (Section 1.3 and Lemma 4.1): Poisson
   summation over full-rank Euclidean lattices (**Lemma 4.1**, with the continuity hypothesis
   clarified) and the Jacobi–Poisson formula for lattice theta functions (Eq. 1.5 with exponent
   $n / 2$).
4. **Construction A, the lattice $\nu$-function, and Solé's Conjecture 1** (Section 1.3 and
   Section 4): Construction A (Eq. 1.6), the theta-function identity (Eq. 1.7), **Lemmas 4.2–4.6**
   (with the nonnegativity guard $z \ge 0$ clarified in Lemma 4.2), and **Theorem 3** (Eq. 1.8).

## Modules

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2407_20874.lean](Papers/arxiv_2407_20874/) | Public umbrella exporting all submodules |
| [MatrixFourier.lean](Papers/arxiv_2407_20874/MatrixFourier.lean) | Eqs. 1.1–1.2, Definition 2.1, inversion, Lemmas 2.1–2.2, Eq. 2.4, Theorem 1 |
| [MacWilliamsDistribution.lean](Papers/arxiv_2407_20874/MacWilliamsDistribution.lean) | MacWilliams PMFs, Definition 1.1, Proposition 3.1, Theorem 2, Section 5 lower bound |
| [LatticePoisson.lean](Papers/arxiv_2407_20874/LatticePoisson.lean) | Lemma 4.1 (+ counterexample without continuity), Eq. 1.5 Jacobi–Poisson (+ witness for $\pi/2$ typo) |
| [NuFunction.lean](Papers/arxiv_2407_20874/NuFunction.lean) | Construction A (Eq. 1.6), Eq. 1.7, Lemmas 4.2–4.6 (+ counterexample for $z < 0$), Theorem 3 |
| [Witnesses.lean](Papers/arxiv_2407_20874/Witnesses.lean) | Non-degenerate intended-domain joint-hypothesis witnesses for Theorems 1–3 and Lemma 4.1 |

## Upstream Carriers Reused

- **Mathlib**: `hammingNorm`, `AddChar`, `AddChar.IsPrimitive.of_ne_one`, `ZMod.stdAddChar`,
  `IsZLattice`, `ZLattice.covolume`, `LinearMap.BilinForm.dualSubmodule`, `FourierTransform`,
  `fourier_gaussian_innerProductSpace`, `UnitAddTorus.hasSum_mFourier_series_apply_of_summable`,
  `Real.tanh` / `Real.sinh` / `Real.cosh`, `PMF`.
- **TauCeti**: `TauCeti.LinearCode`, `Submodule.euclideanDual`, `Set.weightEnumerator`,
  `Set.weightPolynomial`, `Submodule.sum_addChar_dotProduct`,
  `Submodule.sum_sum_addChar_dotProduct_smul`, `Submodule.aeval_weightEnumerator_euclideanDual`,
  `TauCeti.ConstructionA.realLattice`, `TauCeti.repetitionCode`, `TauCeti.singleParityCheckCode`.
- **Cslib**: `Cslib.Probability.PMF.uniformOfFintype`, `Cslib.Probability.PMF.instMetricSpace`,
  `Cslib.Probability.PMF.dist_eq`, `Cslib.Probability.PMF.StatisticallyClose`.
- **CslibFrontier**: `ZLattice.discreteTopology_dualSubmodule`,
  `ZLattice.isZLattice_dualSubmodule`, `ZLattice.setIntegral_comp_basis`,
  `ZLattice.integral_fourierChar_tsum_translate`, `ZLattice.tsum_eq_tsum_fourier_of_rpow_decay`,
  `ZLattice.summable_norm_restrict_translate`.

## Statement Correspondence

| Source item (`main.tex`) | Lean declaration (`namespace Papers.arxiv_2407_20874`) |
| :--- | :--- |
| Eq. (1.1) (`main.tex:46`) | `macWilliams_univariate` |
| Eq. (1.2) (`main.tex:50`) | `macWilliams_homogeneous` |
| Theorem 1 / Eq. (1.3) (`main.tex:65-68`) | `mTuple_macWilliams_identity`, `mTuple_macWilliams_identity_hom` |
| Definition 1.1 / Eq. (1.4) (`main.tex:95-98`) | `smoothingParameter`, `dualErrorSum` |
| Theorem 2 (`main.tex:102`) | `theorem_2`, `tendsto_dist_macWilliamsQuotientPMF_uniform` |
| Eq. (1.5) (`main.tex:120`) | `jacobi_poisson_formula` |
| Construction A / Eq. (1.6) (`main.tex:130`) | `constructionA` |
| Eq. (1.7) (`main.tex:134`) | `theta_constructionA_eq_weightEnumerator` |
| Definition 2.1 (`main.tex:163-166`) | `matrixFourierTransform` |
| Fourier inversion (`main.tex:169`) | `matrixFourierTransform_inversion` |
| Lemma 2.1 (`main.tex:173-177`) | `matrixFourierTransform_indicator_blockCode` |
| Lemma 2.2 (`main.tex:204-207`) | `poisson_summation_blockCode`, `poisson_summation_linearCode` |
| Eq. (2.2) / (2.4) (`main.tex:230, 266`) | `matrixFourierTransform_effectiveWeight`, `matrixFourierTransform_effectiveWeight_hom` |
| Proposition 3.1 (`main.tex:293-296`) | `proposition_3_1`, `proposition_3_1_statisticallyClose` |
| Lemma 4.1 (`main.tex:372-382`) | `lattice_poisson_summation`, `lattice_poisson_summation_shift` |
| Theorem 3 / Eq. (1.8) (`main.tex:388-392`) | `theorem_3` |
| Lemma 4.2 (`main.tex:396-402`) | `nuFunction_two_smul` |
| Lemma 4.3 (`main.tex:404-408`) | `dualLattice_constructionA` |
| Lemma 4.4 (`main.tex:419-423`) | `nuFunction_constructionA_tanh_half`, `nuFunction_constructionA_eq_weightEnumerator` |
| Lemma 4.5 (`main.tex:466-470`) | `card_mul_covolume_constructionA` |
| Lemma 4.6 (`main.tex:490-494`) | `lemma_4_6` |
| Section 5 lower bound (`main.tex:596`) | `smoothingParameter_ge_rough_bound` |

## Formalization Notes

1. **Continuity hypothesis in Lemma 4.1 (`main.tex:372-382`, `arXiv:2407.20874`)**: The statement of
   Lemma 4.1 lists (V1)–(V3) without explicitly stating that $f : \mathbb{R}^n \to \mathbb{C}$ is
   continuous (a hypothesis present in the cited source, Ebeling [07], Theorem 2.3). Without
   continuity, the point indicator $f = \mathbf{1}_{\{0\}}$ on $\Lambda = \mathbb{Z} \subseteq
   \mathbb{R}$ satisfies (V1), (V2), and (V3) verbatim while yielding $\sum_{x \in \mathbb{Z}}
   f(x) = 1 \neq 0 = \det(\mathbb{Z})^{-1} \sum_{w \in \mathbb{Z}^*} \mathrm{FT}f(w)$; this is
   verified in `Papers.arxiv_2407_20874.lemma_4_1_counterexample_without_continuity`. Adding
   `Continuous f` restores the statement in full (`Papers.arxiv_2407_20874.lattice_poisson_summation`),
   and all Gaussian applications in the paper are smooth.
2. **Nonnegativity parameter guard in Lemma 4.2 (`main.tex:396-402`, `arXiv:2407.20874`)**: For a
   general lattice $L \subseteq \mathbb{R}^n$ whose vectors can have non-integer $L^1$-norms (such
   as $L = \frac{1}{2}\mathbb{Z} = A(\{0\})^*$), the identity $\nu_{2L}(z) = \nu_L(z^2)$ requires
   $z \ge 0$ so that $z^{|2y|_1} = (z^2)^{|y|_1}$. At $L = \frac{1}{2}\mathbb{Z}$ and $z = -1/2$,
   $\nu_{2L}(-1/2) = 1/3 \neq 3 = \nu_L(1/4)$, verified in
   `Papers.arxiv_2407_20874.lemma_4_2_counterexample_neg`. Under `0 ≤ z`, Lemma 4.2 holds for
   every lattice (`Papers.arxiv_2407_20874.nuFunction_two_smul`), and Theorem 3 applies it at
   $z = \tanh(\beta / 2) > 0$ (forced by $e^{-2\beta} = \tanh \alpha$).
3. **Exponent typo in background Eq. (1.5) (`main.tex:120`, `arXiv:2407.20874`)**: The recalled
   Jacobi–Poisson formula in Section 1.3 prints $(i/z)^{\pi/2}$ in place of $(i/z)^{n/2}$.
   `Papers.arxiv_2407_20874.eq_1_5_pi_exponent_counterexample` confirms that the printed exponent
   $\pi/2$ fails for $\Lambda = \mathbb{Z}$ ($n = 1$) at $\tau = 2i$, while
   `Papers.arxiv_2407_20874.jacobi_poisson_formula` proves the identity with the standard
   exponent $n/2$.
4. **Infimum vs. minimum in Definition 1.1 (`main.tex:95-98`, `arXiv:2407.20874`)**: The defining
   set $\{z \in (0, 1) \mid \mathrm{dualErrorSum}(C, z) < \epsilon\}$ is open and never possesses a
   least element (`Papers.arxiv_2407_20874.not_exists_isLeast_smoothingSet`). Formalizing
   $\eta_\epsilon(C)$ via `sInf` (`Papers.arxiv_2407_20874.smoothingParameter`) preserves the exact
   threshold where the dual error sum reaches $\epsilon$ (or $0$ when $\epsilon \ge |C^\perp| - 1$)
   and satisfies Proposition 3.1, Theorem 2, and the Section 5 lower bound verbatim.

## Conventions

- Section 1.1 (`main.tex:42, 50`) writes the homogeneous weight enumerator with the weight exponent
  first, whereas Section 1.3 (`main.tex:134`) and Section 4 (`main.tex:421, 556`) use the standard
  co-weight-first order matching `TauCeti`'s `Set.weightEnumerator`; both conventions are aligned
  across `macWilliams_homogeneous`, `theta_constructionA_eq_weightEnumerator`, and
  `nuFunction_constructionA_tanh_half`.
