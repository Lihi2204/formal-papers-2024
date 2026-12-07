# Quasi-Monte Carlo Lattice Rules and the MDI-LR Algorithm (`arXiv:2404.08867v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The items below record compiled statements in `paper3_v5b.tex` (`arXiv:2404.08867v1`) that require sharpened hypotheses or minor structural adjustments relative to the text as printed. Each item includes both a compiling Lean counterexample satisfying the standing assumptions and the proved repair.

### 1. Eq. (2.8) (`paper3_v5b.tex:199–207`, Section 2.1): Bernoulli expansion of $P_{\alpha, n, d}(\mathbf{z})$ for odd $\alpha > 1$

- **Compiled claim**: Displays two equalities for $P_{\alpha, n, d}(\mathbf{z})$ with $\alpha > 1$, the second substituting $\frac{(-1)^{\alpha/2+1}(2\pi)^\alpha}{\alpha!} B_\alpha(\{kz_j/n\})$ for $\sum_{h \in \mathbb{Z}\setminus\{0\}} e^{2\pi i k h z_j / n} / |h|^\alpha$ (also omitting $\mathbb{Z}$ in `\sum_{h\in\setminus\{0\}}` at line 200).
- **Note**: The exponential product formula (first equality of Eq. (2.8)) holds for all real $\alpha > 1$ (`korobovQualityP_eq_prod`). The Bernoulli polynomial formula (second equality) holds for all even integers $\alpha = 2m$ with $m \ge 1$ (`korobovQualityP_even_eq_bernoulli`), but fails for odd integers $\alpha > 1$ because $B_{2k+1}(1/2) = 0$.
- **Counterexample & repair** (`LatticePreliminaries.lean`, `counterexample_korobovQualityP_odd_alpha`): For $d = 1$, $n = 2$, $\mathbf{z} = (1)$, and $\alpha = 3$, the true value is $P_{3,2,1}((1)) = \frac{1}{4}\zeta(3)$, whereas $B_3(1/2) = 0$ forces the Bernoulli expression to evaluate to $\zeta(3) \neq \frac{1}{4}\zeta(3)$ for every real prefactor multiplying $B_3(\{kz_1/n\})$.

### 2. Theorem 2.4 / Eq. (2.12) (`paper3_v5b.tex:245–254`, Section 2.1): Product-form simplification requires product weights

- **Compiled claim**: States both the subset-sum formula (first line of Eq. (2.12)) and the closed product formula $-\prod_{j=1}^d (1 + \gamma_j \beta) + \frac{1}{n}\sum_{k=0}^{n-1}\prod_{j=1}^d (1 + \gamma_j [B_2(\{kz_j/n\}) + \beta])$ for general weights $\{\gamma_\nu\}$ without assuming product-weight factorization $\gamma_\nu = \prod_{j\in\nu}\gamma_j$.
- **Note**: The subset-sum formula holds for arbitrary nonnegative subset weights $\gamma_\nu \ge 0$ (`dks13_shiftAvg_wce_rankOne_anchored` and `dks13_shiftAvg_wce_rankOne_unanchored`), while the closed product formula holds under the product-weight assumption $\gamma_\nu = \prod_{j\in\nu}\gamma_{1,j}$ (`dks13_shiftAvg_wce_rankOne_productWeights`). Without product factorization, substituting single-coordinate weights $\gamma_j = \gamma_{\{j\}}$ into the product formula violates the true error.
- **Counterexample & repair** (`LatticePreliminaries.lean`, `counterexample_eq212_non_product_weights`): At $d = 2$, $n = 2$, $\mathbf{z} = (1, 1)$ with $\gamma_\emptyset = \gamma_{\{0\}} = \gamma_{\{1\}} = 1$ and $\gamma_{\{0,1\}} = 1/2$ ($\neq \gamma_{\{0\}}\gamma_{\{1\}}$), the true shift-averaged squared worst-case error equals $53/576$ (unanchored, $\beta = 0$) and $61/576$ (anchored at $c = 0$, $\beta = 1/3$), whereas the product-form RHS with $\gamma_j = \gamma_{\{j\}} = 1$ evaluates to $29/288 \neq 53/576$ and $37/288 \neq 61/576$, respectively.

### 3. Example 3 (`paper3_v5b.tex:305–339`, Section 2.2): CBC search space cardinality $|\mathbb{N}_n|$

- **Compiled claim**: Following Example 3, the text states that in each step of the CBC construction, the search space $\mathbb{N}_n = \{z \in \mathbb{Z} : 1 \le z \le n - 1 \text{ and } \gcd(z, n) = 1\}$ has cardinality $n - 1$ (and step descriptions write $E^{(sh)}_{n,d}((z_1,\dots,z_k))$ rather than dimension-$k$ $E^{(sh)}_{n,k}$).
- **Note**: $|\mathbb{N}_n| = \varphi(n)$ (`card_cbcSearchSet`), so $|\mathbb{N}_n| = n - 1$ (for $n \ge 2$) holds if and only if $n$ is prime (`card_cbcSearchSet_eq_sub_one_iff`). For composite $n \ge 4$, $|\mathbb{N}_n| = \varphi(n) < n - 1$; the upper bound $\varphi(n) \le n - 1$ nevertheless suffices for the $O(dn)$ search-space estimate (`card_korobovParamChoices_le`).
- **Counterexample & repair** (`LatticePreliminaries.lean`, `counterexample_cbc_search_space_card`, `cbcSobolevAnchoredVec_spec`, `cbcSobolevUnanchoredVec_spec`): At $n = 4$ and $n = 81$ (the point count used in Figures 1–2), $|\mathbb{N}_4| = 2 \neq 3$ and $|\mathbb{N}_{81}| = 54 \neq 80$. The constructive CBC vectors are formalized using dimension-$s$ Sobolev objectives $[E^{(sh)}_{n,s}]^2$ at each prefix step $s \le d$.

### 4. Theorem 3.1 (Eqs. (3.1) and (3.9)), Figure 3 (Eq. (3.12)), and Definition 3.3 (`paper3_v5b.tex:371–470, 514–535, 565–567`): Shift dependence, strict grid containment, and 1D projections

- **Compiled claim**: Calls $\mathbf{y}_j = \mathrm{abs}(A\mathbf{x}_j + \mathbf{b})$ an affine coordinate transformation with $\mathbf{b} \in \mathbb{R}^d$, defines $\Gamma_{n_i}^1$ as the image of $j \in \{0,\dots,n-1\}$ with $n_i$ distinct elements, and writes the transformed lattice as having Cartesian product structure $\Gamma_n^d = \Gamma_{n_1}^1 \otimes \cdots \otimes \Gamma_{n_d}^1$.
- **Discrepancies**:
  1. In Eq. (3.1) (and Eqs. (3.12) and (3.13)), the last entry of $\mathbf{b}(\mathbf{x}) = (0,\dots,0, -\{n x_d / z_d\}\cdot z_d / n)^\top$ is a piecewise-linear function of $x_d$ rather than a constant shift $\mathbf{b} \in \mathbb{R}^d$ whenever neither $z_d \mid n$ nor $n \mid z_d$ (`exists_coordShiftVec_ne_zero_of_not_dvd`, `coordShiftVec_rankOnePoint_eq_zero_forall_iff`). In Section 4.1 (`cubeIntegral_eq_coordTransform_integral`), change of variables uses a genuine fixed shift $\mathbf{b} \in \mathbb{R}^d$.
  2. Every transformed point $\mathbf{y}_j$ belongs to the canonical Cartesian grid $\prod_i \mathrm{canonicalGrid1D}(n, \mathbf{z}, i)$ (`transformedPoint_mem_piFinset_canonicalGrid1D`), but the $n$ transformed points are generally a strict subset ($n < \prod_i n_i$, e.g. $81 < 84$ in Figure 3, `counterexample_transformedPoints_proper_subset_grid`) and non-Korobov vectors can exhibit collisions (`d = 2, n = 7, z = (2, 3)` produces `6 < 7` distinct transformed points).
  3. For $1 \le i \le d - 1$, the empirical 1D projection `projGrid1D n z i` equals `canonicalGrid1D n z i` when $\operatorname{lcm}(z_i, z_{i+1}) \le n$ (`projGrid1D_eq_canonicalGrid1D_of_lcm_le`), whereas it can have strictly fewer than $n_i$ points when $\operatorname{lcm}(z_i, z_{i+1}) > n$.
- **Counterexamples** (`ImprovedLatticeRule.lean` & `CoordinateTransform.lean`):
  - `fig3_coordShiftVec_nonconstant_and_no_constant_shift`: for Figure 3 (`d = 2, n = 81, z = (1, 4)`), `coordShiftVec` vanishes at $j = 1$ and equals $-3/81 \neq 0$ at $j = 21$; no constant $\mathbf{b} \in \mathbb{R}^2$ satisfies $A\mathbf{x}_j + \mathbf{b} = \mathbf{y}_j$ for all $0 \le j < 81$, and any constant shift leaves $81$ distinct second coordinates rather than $21$ levels.
  - `counterexample_projGrid1D_card_lt_gridCount` & `counterexample_transformedPoints_proper_subset_grid`: at $d = 2, n = 7, \mathbf{z} = (3, 5)$, $n_1 = 5$ while `(projGrid1D 7 ![3, 5] 0).card = 4 < 5`; at $d = 2, n = 7, \mathbf{z} = (2, 3)$, only $6$ distinct transformed points occur.

### 5. Lemma 3.2 (`paper3_v5b.tex:472–512`, Section 3.1): Exact characterization of equal grid counts

- **Compiled claim**: States that if $a = [n^{1/d}]$, then $n_1 = n_2 = \cdots = n_d = a$.
- **Note**: For Korobov generators $\mathbf{z} = (1, a, \dots, a^{d-1})$ with $d \ge 2$ and $a \ge 1$, `n_1 = ... = n_d = a` holds if and only if $(a - 1)a^{d-1} < n \le a^d$ (`korobov_gridCount_all_eq_iff`, witnessed with $\gcd(a, n) = 1$ at $d = 2, a = 3, n = 8$ in `witness_korobov_gridCount_all_eq`). Whenever $d \ge 2$, $a = \lfloor n^{1/d}\rfloor \ge 2$, and $\gcd(a, n) = 1$, divisibility forces $a^d < n$ and therefore $n_d \ge a + 1$ (`korobov_gridCount_last_gt_of_natFloor_rpow`).
- **Counterexample** (`CoordinateTransform.lean`, `korobov_gridCount_101_discrepancy`): At $d = 2, n = 101$, $\gcd(10, 101) = 1$ and both $\lfloor 101^{1/2}\rfloor = 10$ and nearest-integer $\lfloor 101^{1/2} + 1/2\rfloor = 10$, yet $(n_1, n_2) = (10, 11)$ with $n_2 = 11 \neq 10$.

### 6. Eq. (4.3) (`paper3_v5b.tex:625–628`, Section 4.1): Missing directional 1D quadrature weights

- **Compiled claim**: Writes $\widehat{Q}_{n,d}(f) = \frac{1}{|A|}\sum_{s_1=1}^{n_1}\cdots\sum_{s_d=1}^{n_d} g(y_{s_1},\dots,y_{s_d})$ as an unweighted multi-sum, whereas Eq. (4.4) (Algorithm 4.1) weights each summation index by directional 1D quadrature weights $w_{i_r}$.
- **Discrepancy & repair** (`MDILatticeAlgorithm.lean`): Without directional weights $w_{i_r}$, `|A|⁻¹ ∑ g(y_s)` equals $(n + n^*) |A|^{-1}$ rather than $1$ on $f \equiv 1$. Supplying the canonical 1D rectangle weights `korobovDirWeight` ($a^{-r} n_r^{-1}$ for $r < d - 1$ and $n_{d-1}^{-1}$ for $r = d - 1$) satisfies `(|A|)⁻¹ ∏ w_r = (∏ n_r)⁻¹` (`prod_korobovDirWeight_div_det`) and proves the amended identity `improvedKorobovRule_eq_weightedTensorSum_div_det` matching Algorithm 4.1 (`mdiLrAlg_eq_improvedKorobovRule`).
- **Counterexample** (`MDILatticeAlgorithm.lean`, `counterexample_unweighted_iQMC`): On $f \equiv 1$, the unweighted formula evaluates to $84 \neq 1$ at $d = 2, n = 81, a = 4$, and to $256 \neq 1$ at $d = 3, n = 64, a = 4$ (even though $n^* = 0$ when $n = a^d$).

### 7. Section 6.1 (`paper3_v5b.tex:991–993`): Integer rounding $a = [n^{1/d}]$ vs continuous minimum $n^{1/d}$

- **Compiled claim**: States after Figure 7 that the MDI-LR algorithm is most efficient when $a = N = [n^{1/d}]$.
- **Discrepancy & repair** (`MDILatticeAlgorithm.lean`): Minimizing the continuous total directional iteration count $(d - 1)a + n / a^{d-1}$ over $a > 0$ uniquely achieves its minimum at $a = n^{1/d}$ (`korobov_continuous_dirIters_ge`, `korobov_continuous_dirIters_eq_iff`), matching integer choices when $n^{1/d} \in \mathbb{Z}$ (`fig8_iteration_counts_and_unique_min` at $d = 2, n = 100, a = 10$). When $n^{1/d} \notin \mathbb{Z}$, neither $\lfloor n^{1/d}\rfloor$ nor nearest-integer rounding is universally minimal among coprime integers; optimal integer selection requires comparing adjacent integers.
- **Counterexamples** (`MDILatticeAlgorithm.lean`, `korobov_floor_not_optimal_witness`): At $d = 3, n = 25$ ($\lfloor 25^{1/3}\rfloor = 2$, $\gcd(2, 25) = \gcd(3, 25) = 1$), $a = 3$ uses $9$ directional iterations versus $11$ at $a = 2$; at $d = 5, n = 97$ ($2 < 97^{1/5} < 5/2$, $\gcd(2, 97) = \gcd(3, 97) = 1$), $a = 3$ uses $14$ directional iterations versus $15$ at $a = 2$.

## Source & Attribution

- **Title**: *An efficient implementation algorithm for quasi-Monte Carlo approximations of high-dimensional integrals*
- **Author(s)**: Huicong Zhong, Xiaobing Feng
- **Copyright**: Copyright © 2024 Huicong Zhong, Xiaobing Feng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.08867 (`arXiv:2404.08867v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **every compiled mathematical definition, construction, lemma, theorem, algorithm, worked example, and lattice-geometry figure** in `paper3_v5b.tex` (`arXiv:2404.08867v1`), proved **100% under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero extra axioms or `sorry`.

- **Mathematical content formalized**: Sections 1–4 and Section 6.1 (plus Figures 1–5 and Figure 8).
- **Non-theorem empirical content excluded**: Sections 5 (Tests 1–4), 6.2 (Test 6 and Tables 3.1–3.3), 7 (Test 7 least-squares CPU regression tables and Figures 6–7, 9–10), and 8 (Conclusions) report empirical Matlab runtime/accuracy measurements and regression fits rather than mathematical theorems; background literature remarks in prose (e.g., Niederreiter's asymptotic $O((\log n)^{\alpha d} / n^\alpha)$ rate in §2.1 and general references to optimal Korobov coefficients) are likewise historical commentary rather than formal theorems of the paper.
- **Discrepancies documented**: See `## Formalization Notes` for the seven statement discrepancies between the compiled preprint and exact mathematical conditions, each accompanied by a compiling Lean counterexample and adjusted formulation.

## Module Architecture

| Module | Source Coverage | Main Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2404_08867/LatticePreliminaries.lean`](Papers/arxiv_2404_08867/LatticePreliminaries.lean) | §§1–2, Theorems 2.2–2.4, Examples 1–3, Figs. 1–2 | `latticeRule`, `HasAbsConvFourierSeries`, `latticeRule_fourier_error`, `rankOneRule_fourier_error`, `InKorobovClass`, `korobovClass_error_le`, `exists_korobovClass_attains_bound`, `korobovQualityP_eq_prod`, `korobovQualityP_even_eq_bernoulli`, `normedWorstCaseError`, `normedSpace_abs_error_le`, `shiftedQmcRule`, `normedSpace_shifted_abs_error_le`, `normedShiftAvgWorstCaseError`, `normedSpace_rms_shifted_error_le`, `exists_good_shift_normedSpace`, `normedWorstCaseError_eq_rkhs`, `normedShiftAvgWorstCaseError_eq_rkhs`, `rkhs_abs_error_le`, `rkhs_rms_shifted_error_le`, `exists_good_shift`, `dks13_shiftAvg_wce_rankOne_*`, `fibonacciLattice_*`, `korobovLattice_*`, `cbcSearchSet`, `cbcSobolevAnchoredVec`, `cbcSobolevUnanchoredVec`, `cbcKorobovRule_bounds`, `fig1_lattice_properties`, `fig2_lattice_properties` |
| [`Papers/arxiv_2404_08867/CoordinateTransform.lean`](Papers/arxiv_2404_08867/CoordinateTransform.lean) | Base QMC defs, §3.1, Figs. 3–4 | `cubeIntegral`, `qmcCubature`, `rankOnePoint`, `rankOneRule`, `IsCoprimeGenerator`, `korobovVec`, `korobovModVec`, `coordTransformMatrix`, `coordTransformInvMatrix`, `coordShiftVec`, `transformedPoint`, `gridCount`, `canonicalGrid1D`, `projGrid1D`, `korobov_gridCount_all_eq_iff`, `fig3_lattice_properties`, `fig4_lattice_properties` |
| [`Papers/arxiv_2404_08867/ImprovedLatticeRule.lean`](Papers/arxiv_2404_08867/ImprovedLatticeRule.lean) | §3.2, Fig. 3 shift obstruction, Fig. 5 | `improvedQmcRule`, `korobovTensorGridPoint`, `korobovMissingCount`, `improvedKorobovRule`, `improvedKorobovRule_eq_improvedQmcRule`, `improvedKorobovRule_pow_eq_rankOneRule`, `fig5_lattice_properties`, `fig3_coordShiftVec_nonconstant_and_no_constant_shift` |
| [`Papers/arxiv_2404_08867/MDILatticeAlgorithm.lean`](Papers/arxiv_2404_08867/MDILatticeAlgorithm.lean) | §4 (Algorithms MDI and MDI-LR), §6.1, Fig. 8 | `affineMap`, `transformedDomain`, `pullbackIntegrand`, `cubeIntegral_eq_coordTransform_integral`, `weightedTensorSum`, `korobovDirWeight`, `improvedKorobovRule_eq_weightedTensorSum_div_det`, `mdiStep`, `mdiAlg`, `mdiAlg_eq_weightedTensorSum`, `mdiAlg_prod_separable`, `mdiLrAlg`, `mdiLrAlg_eq_improvedKorobovRule`, `korobovTotalDirIters`, `korobov_continuous_dirIters_ge`, `korobov_continuous_dirIters_eq_iff`, `fig8_iteration_counts_and_unique_min` |

## Upstream Reusable Components Used

All domain-independent foundations are reused directly from `Mathlib` and `PaperLib`:

- **Integration lattices & Fourier quality**: `PaperLib.NumericalAnalysis.QuasiMonteCarlo.IntegrationLattice` (`QMC.IsIntegrationLattice`, `QMC.latticeUnitPoints`, `QMC.dualIntLattice`, `QMC.rankOneSubgroup`, `QMC.integrationLattice_fourier_error`, `QMC.korobovQualityP`, `QMC.korobovQualityP_even_eq_bernoulli`), `RankOneLattice`, and `KorobovCBC`.
- **Weighted Sobolev spaces & shift-averaged error**: `PaperLib.NumericalAnalysis.QuasiMonteCarlo.ShiftedLatticeSobolev`, `ShiftedLatticeError`, `SobolevQuadratureError`, and `UnanchoredSobolev` (reproducing kernels, ANOVA identities, DKS13 Lemma 5.5 shift-averaged worst-case error formulas, and quadrature error bounds under standard Lean axioms).
- **Bernoulli polynomials, Fibonacci coprimality, and Jacobian change of variables**: `Mathlib.NumberTheory.ZetaValues` (`bernoulliFun`, `bernoulliFun_eval_half_eq_zero`), `Mathlib.Data.Nat.Fib.Basic` (`Nat.fib_coprime_fib_succ`), and `Mathlib.MeasureTheory.Function.Jacobian` (`integral_image_eq_integral_abs_det_fderiv_smul`).

## Verification

Verified on a frozen git commit with zero warnings and zero `sorry`s under standard Lean axioms:

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system Papers.arxiv_2404_08867`
- `lake exe axioms --root Papers`
