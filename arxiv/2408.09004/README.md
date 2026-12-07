# Controlling Statistical, Discretization, and Truncation Errors in Learning Fourier Linear Operators

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, propositions, lemmas, theorems, and
corollaries of:

- **Authors**: Unique Subedi, Ambuj Tewari
- **Title**: *Controlling Statistical, Discretization, and Truncation Errors in Learning Fourier Linear Operators*
- **Source Version**: `arXiv:2408.09004v2` (https://arxiv.org/abs/2408.09004)

---

## Scope

All mathematical results in Sections 1–3 and Appendices A–E of `arXiv:2408.09004v2` are proved
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom
axioms, zero imported `megatheorem`s, and zero unproven conjecture hypotheses. Section 4 consists
solely of numerical simulation experiments and contains no mathematical propositions or theorems.

Two mathematical discrepancies in `arXiv:2408.09004v2` — the $\ell^\infty$ lattice-shell count in
Appendix C Lemma 7 for $d \ge 2$ and the $(2\pi)^{2s}$ Sobolev
derivative scaling in Section 3.3 Theorem 2 / Appendix E — are
documented with compiling Lean counterexamples and amended statements in
`## Formalization Notes`. Incorporating the repaired lattice-sum bound together with the
$(2\pi)^{2s}$ Sobolev weight factor preserves the paper's headline excess-risk upper bound
(Theorem 1) verbatim with its original constant $8 B^2 (C + 1)^2$.

---

## Section-to-Module Mapping

All declarations reside in `namespace Papers.arxiv_2408_09004` and are re-exported by the root
umbrella module [`Papers/arxiv_2408_09004.lean`](Papers/arxiv_2408_09004/).

| Source Section (`main.tex`) | Module | Key Lean Declarations |
|:--- |:--- |:--- |
| Sec. 2.1–2.2 (`main.tex:209-229`): Torus $\mathbb{T}^d$, real/complex $L^2(\mathbb{T}^d)$, Fourier basis, Parseval & Plancherel | [`FourierL2.lean`](Papers/arxiv_2408_09004/FourierL2.lean) | `maxNormInt`, `modesLe`, `modesGt`, `L2RealTorus`, `L2ComplexTorus`, `realFourierCoeff`, `torusFourierEquiv`, `hasSum_norm_sq_realFourierCoeff`, `ofConjSymmCoeffsL2` |
| Sec. 2.3 (`main.tex:230-243`): Smooth periodic test functions & weak mixed partial derivatives $\partial^k u$ | [`WeakDeriv.lean`](Papers/arxiv_2408_09004/WeakDeriv.lean) | `torusCoordPartial`, `torusMixedPartial`, `IsSmoothTorusFun`, `derivSymbol`, `HasWeakMixedPartial`, `hasWeakMixedPartial_iff_fourier`, `exists_hasWeakMixedPartial_iff` |
| Sec. 2.3 (`main.tex:230-243`): $(s, 2)$-Sobolev Hilbert space $\mathcal{H}^s(\mathbb{T}^d, \mathbb{R})$ & continuous pointwise evaluation | [`Sobolev.lean`](Papers/arxiv_2408_09004/Sobolev.lean) | `MemSobolevTorus`, `sobolevModeWeight`, `SobolevTorus` (`NormedAddCommGroup`, `InnerProductSpace ℝ`, `CompleteSpace`, `SecondCountableTopology`, `BorelSpace`), `SobolevTorus.hasSum_sobolev_norm_sq`, `SobolevTorus.ofSmoothFun`, `SobolevTorus.eval` |
| Sec. 3 (`main.tex:274-306`): Fourier linear operators, rank-one outer products $\varphi_m \otimes \varphi_{-m}$, classes $\mathcal{T}$ and $\mathcal{T}_K$, symmetrized modes $\psi_m$ | [`Operators.lean`](Papers/arxiv_2408_09004/Operators.lean) | `FourierOp`, `fourierModeL2`, `fourierRankOne`, `fourierLinearOp`, `hasSum_fourierLinearOp_sub_sq`, `truncatedFourierOp`, `fourierOpClass`, `truncatedFourierOpClass`, `opModeCoeff`, `symmFourierSobolev`, `symmFourierL2` |
| Sec. 3.1–3.2 (`main.tex:309-374`) & App. D (`main.tex:836-875`): Uniform grid $G$, $\mathrm{DFT}$, constrained least-squares estimator $\widehat{T}_K^N$, and excess risk $\mathcal{E}_n$ | [`Estimator.lean`](Papers/arxiv_2408_09004/Estimator.lean) | `gridPoint`, `gridValues`, `gridDFT`, `projDisk`, `dftEmpiricalObjective`, `dftModeEstimator`, `dftEmpiricalObjective_dftModeEstimator_le`, `eq_dftModeEstimator_of_isMin`, `dftLeastSquaresEstimator`, `popRisk`, `empRisk`, `discEmpRisk`, `excessRisk` |
| Sec. 3 Prop. 1, App. B (`main.tex:614-631`), App. A Prop. 2 (`\label{thm:decomp}`, `main.tex:537-610`), FNO layer (`main.tex:134`), & Sec. 3.3 $L^2$-ball lower bound $\mathcal{E}_n \ge 1$ (`main.tex:382-394`) | [`Decomposition.lean`](Papers/arxiv_2408_09004/Decomposition.lean) | `prop_svd_hasSum_L2`, `prop_svd_hasSum_uniform`, `l1FourierOpClass_subset_fourierOpClass`, `mercerFourierKernel`, `prop_mercer_fourier_decomp`, `integral_mercerFourierKernel_mul_mFourier`, `fnoKernelLayer_mercerFourierKernel_eq`, `one_le_l2ExcessRisk_l2BallHardMeasure`, `one_le_excessRisk_sobolevHardMeasureL2UnitBall` |
| App. C Lemmas 1–7 (`\label{lem:Fouriercoeff}`–`\label{lem:lattice_sum}`, `main.tex:660-821`), continuous evaluation `evalCLM`, & $d=3, s=2$ Lemma 7 counterexample | [`TechnicalLemmas.lean`](Papers/arxiv_2408_09004/TechnicalLemmas.lean) | `lemma1_fourierCoeff_decay`, `lemma2_fourier_weighted_tsum_le`, `lemma3_high_freq_l2_tail_le`, `lemma4_high_freq_l1_tail_le`, `lemma5_grid_character_orthogonality`, `lemma6_dft_cft_aliasing_eq`, `lemma6_dft_cft_error_le`, `lemma7_lattice_sum_repaired`, `counterexample_lemma7_unscaled_d3_s2`, `SobolevTorus.evalCLM` |
| App. D.1–D.2 (`main.tex:884-1008`): Truncation and discretization error upper bounds | [`DiscretizationError.lean`](Papers/arxiv_2408_09004/DiscretizationError.lean) | `truncGap`, `truncation_error_sharp_le`, `truncation_error_le`, `discSup`, `sum_dft_sub_fourierCoeff_sq_le`, `discretization_error_sharp_le`, `discretization_error_le` |
| App. D.3 (`main.tex:1011-1086`): $K$-free symmetrization & Khintchine statistical error bound | [`StatisticalError.lean`](Papers/arxiv_2408_09004/StatisticalError.lean) | `statSupFull`, `statSupTrunc`, `statRademacherSup`, `expect_statRademacherSup_le`, `statistical_error_full_sup_le`, `statistical_error_sup_le` |
| Sec. 3.3 Theorem 1 (`\label{thm:rates}`, `main.tex:399-406`), App. D decomposition (`main.tex:845-881`), $\sqrt{n}$-consistency, $d=3, s=2$ non-vacuity, & unscaled Theorem 2 disproof | [`UpperBound.lean`](Papers/arxiv_2408_09004/UpperBound.lean) | `exactLeastSquaresEstimator`, `excessRisk_decomposition_le`, `theorem1_excessRisk_upperBound`, `corollary_sqrt_n_consistency`, `nonvacuity_theorem1_d3_s2`, `counterexample_theorem2_unscaled_d1_s1`, `not_exists_unscaled_theorem2_d1_s1` |
| Sec. 3.3 Theorem 2 (`\label{thm:lowerbounds}`, `main.tex:423-426`) & App. E (`main.tex:1087-1194`): Repaired excess-risk lower bound | [`LowerBoundSetup.lean`](Papers/arxiv_2408_09004/LowerBoundSetup.lean), [`LowerBound.lean`](Papers/arxiv_2408_09004/LowerBound.lean) | `axisMode`, `norm_symmFourierSobolev_sq`, `norm_symmFourierSobolev_axisMode_le`, `theorem2_excessRisk_lowerBound_repaired`, `theorem2_excessRisk_lowerBound_existsB` |

---

## Formalization Notes

The notes below record mathematical discrepancies identified while formalizing
Unique Subedi and Ambuj Tewari, *"Controlling Statistical, Discretization, and Truncation Errors in
Learning Fourier Linear Operators"*, `arXiv:2408.09004v2` (submitted 2024-08-16, revised metadata
2025-02-06; compiled source `main.tex`). Each entry cites the exact
compiled source location, explains the discrepancy, provides a compiling Lean 4 counterexample on
the paper's genuine carriers satisfying all standing assumptions, and cites the amended statement
proved in this formalization.

---

### 1. Appendix C, Lemma 7 (`\label{lem:lattice_sum}`, `main.tex:814-821` in `arXiv:2408.09004v2`)

- **Compiled statement (`main.tex:815-817`)**:
  For $2s > d$,
  $$\sum_{k \in \mathbb{Z}^d \setminus \{\mathbf{0}\}} \frac{1}{|k|_\infty^{2s}} \le \pi^2 \, 3^{d-2}.$$
- **Note**:
  In the proof (`main.tex:820`), the $\ell^\infty$ shell cardinality
  $|\{k \in \mathbb{Z}^d : |k|_\infty = j\}| = (2j + 1)^d - (2j - 1)^d$ ($j \ge 1$) is written as
  $2(2j + 1)^{d-1}$. While $(2j + 1)^d - (2j - 1)^d = 2(2j + 1)^{d-1}$ holds for $d = 1$, for
  $d \ge 2$ the expression $2(2j + 1)^{d-1}$ counts only a single coordinate pair at $\pm j$ and
  undercounts the shell. At $d = 3$ and $s = 2$ (satisfying $2s = 4 > 3 = d$), the first two shells
  have cardinalities $3^3 - 1^3 = 26$ ($j = 1$) and $5^3 - 3^3 = 98$ ($j = 2$), so
  $$\sum_{k \in \mathbb{Z}^3 \setminus \{\mathbf{0}\}} \frac{1}{|k|_\infty^4}
    \ge 26 \cdot 1 + \frac{98}{2^4} = \frac{257}{8} = 32.125
    > 29.7675 = 3 \cdot 3.15^2 > \pi^2 \, 3^{3-2}.$$
- **Lean 4 counterexample**:
  `Papers.arxiv_2408_09004.counterexample_lemma7_unscaled_d3_s2` in
  `Papers/arxiv_2408_09004/TechnicalLemmas.lean`.
- **Formalized statement**:
  Using the binomial inequality $(2j + 1)^d - (2j - 1)^d \le (3^d - 1) j^{d-1}$ (`shell_pow_sub_le`,
  valid for all $d \in \mathbb{N}$ and $j \ge 1$) together with $\sum_{j=1}^\infty j^{-2} = \pi^2 / 6$,
  every $d, s \in \mathbb{N}$ with $s > d / 2$ satisfies
  $$\sum_{k \in \mathbb{Z}^d \setminus \{\mathbf{0}\}} \frac{1}{|k|_\infty^{2s}}
    \le \frac{\pi^2 (3^d - 1)}{6},$$
  proved in `Papers.arxiv_2408_09004.lemma7_lattice_sum_repaired`
  (`Papers/arxiv_2408_09004/TechnicalLemmas.lean`). Combining this amended bound with the
  $(2\pi)^{2s}$ factor retained from the Sobolev norm in Appendix D.2 and Appendix D.3 yields
  $\frac{\pi^2 (3^d - 1)}{6 (2\pi)^{2s}} \le \frac{\pi}{12} \le \frac{1}{3}$ and
  $\frac{\pi^2 (3^d - 1)}{6 \pi^{2s}} \le \frac{\pi^d}{6}$ for all $d$ and $s > d / 2$ (including
  $d = 1$, where the intermediate step $\pi \sqrt{3^{d-2}} \le \sqrt{\pi^d}$ in `main.tex:1007`
  reverses because $\pi > 3$), so the headline excess-risk upper bound in Theorem 1
  (`\label{thm:rates}`, `main.tex:399-403`) holds verbatim with its stated constant
  $8 B^2 (C + 1)^2$ (`Papers.arxiv_2408_09004.theorem1_excessRisk_upperBound`).

---

### 2. Section 3.3, Theorem 2 (`\label{thm:lowerbounds}`, `main.tex:423-426`) and Appendix E (`main.tex:1108-1114` in `arXiv:2408.09004v2`)

- **Compiled statement (`main.tex:423-426`)**:
  For $\mathcal{V} = \mathcal{W} = \mathcal{H}^s(\mathbb{T}^d, \mathbb{R})$ with $s > d / 2$ and
  $C = 1$, given $n, N, K \in \mathbb{N}$, there exists a distribution $\mu$ on
  $\mathcal{V} \times \mathcal{W}$ and $B > 0$ such that $\|v\|_{\mathcal{H}^s} \le B$ and
  $\|w\|_{\mathcal{H}^s} \le B$ almost surely and, for $N^s \ge \sqrt{2} B$,
  $$\mathcal{E}_n(\widehat{T}_K^N, \mathcal{T}, \mu)
    \ge \frac{B^2}{3(s + 1)} \left(\frac{1}{8n} + \frac{1}{N^{2s}} + \frac{2}{(K + 2)^{2s}}\right).$$
- **Note**:
  In Appendix E (`main.tex:1108-1110`), differentiating the symmetrized Fourier mode
  $\psi_m(x) = \frac{1}{\sqrt{2}}(e^{-2\pi i \langle m, x\rangle} + e^{2\pi i \langle m, x\rangle})$
  for $m = q e_1$ ($q \ge 1$) produces $(2\pi q)^{k_1}$ rather than $q^{k_1}$, so
  $\|\psi_{q e_1}\|_{\mathcal{H}^s}^2 = \sum_{r=0}^s (2\pi q)^{2r} \le (s + 1)(2\pi q)^{2s}$
  (`norm_symmFourierSobolev_axisMode_le`). Without the $(2\pi)^{-2s}$ factor in the prefactor, the
  claimed lower bound exceeds the actual worst-case excess risk for large $n$ and $N$. Specifically,
  at $d = 1, s = 1$ ($s = 1 > 1/2 = d/2$), $C = 1, K = 2, N = 10^5$, and $n = 10^8$, for **every**
  Borel probability measure $\mu$ on $\mathcal{H}^1(\mathbb{T}^1, \mathbb{R}) \times
  \mathcal{H}^1(\mathbb{T}^1, \mathbb{R})$ and **every** $B > 0$ with $\|v\|_{\mathcal{H}^1} \le B$
  and $\|w\|_{\mathcal{H}^1} \le B$ $\mu$-almost surely (including when $N^s \ge \sqrt{2} B$), the
  statistical, discretization, and sharp $(2\pi(K + 1))^{2s}$ truncation upper bounds yield
  $$\mathcal{E}_{10^8}(\widehat{T}_2^{10^5}, \mathcal{T}, \mu)
    < \left(\frac{32}{10^4} + \frac{20}{10^5} + \frac{1}{108}\right) B^2
    < \frac{B^2}{48}
    < \frac{B^2}{3(1 + 1)} \left(\frac{1}{8 \cdot 10^8} + \frac{1}{(10^5)^2} + \frac{2}{(2 + 2)^2}\right).$$
  Additionally, in the hard-instance support (`main.tex:1098-1102`), when $N \mid (K + 1)$ the
  high-frequency truncation mode at $(K + 1) e_1$ aliases to mode $0$ on the $N$-grid; choosing
  $q_{\mathrm{trunc}} = K + 2$ if $N \mid (K + 1)$ and $q_{\mathrm{trunc}} = K + 1$ otherwise avoids
  mode-$0$ aliasing for all $N \ge 2$ while preserving the truncation denominator $(K + 2)^{2s}$.
- **Lean 4 counterexamples**:
  `Papers.arxiv_2408_09004.counterexample_theorem2_unscaled_d1_s1` and
  `Papers.arxiv_2408_09004.not_exists_unscaled_theorem2_d1_s1` in
  `Papers/arxiv_2408_09004/UpperBound.lean`.
- **Formalized statement**:
  Incorporating the $(2\pi)^{2s}$ Sobolev derivative factor (which also removes the side condition
  $N^s \ge \sqrt{2} B$ since $\sqrt{2} / (2\pi N)^s < 1$ for all $s \ge 1, N \ge 1$), for all
  $d \ge 1$, $s > d / 2$, $n \ge 1$, $N \ge 1$, $K \ge 1$, and every $B > 0$, there exists a Borel
  probability measure $\mu$ on $\mathcal{H}^s(\mathbb{T}^d, \mathbb{R}) \times
  \mathcal{H}^s(\mathbb{T}^d, \mathbb{R})$ with $\|v\|_{\mathcal{H}^s} \le B$ and
  $\|w\|_{\mathcal{H}^s} \le B$ $\mu$-almost surely such that
  $$\mathcal{E}_n(\widehat{T}_K^N, \mathcal{T}, \mu)
    \ge \frac{B^2}{3(s + 1)(2\pi)^{2s}}
      \left(\frac{1}{8n} + \frac{1}{N^{2s}} + \frac{2}{(K + 2)^{2s}}\right),$$
  proved in `Papers.arxiv_2408_09004.theorem2_excessRisk_lowerBound_repaired` and
  `Papers.arxiv_2408_09004.theorem2_excessRisk_lowerBound_existsB`
  (`Papers/arxiv_2408_09004/LowerBound.lean`).

## Source & Attribution

- **Title**: *Controlling Statistical, Discretization, and Truncation Errors in Learning Fourier Linear Operators*
- **Author(s)**: Unique Subedi, Ambuj Tewari
- **Copyright**: Copyright © 2024 Unique Subedi, Ambuj Tewari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.09004 (`arXiv:2408.09004v2`); arXiv stat.ML (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
