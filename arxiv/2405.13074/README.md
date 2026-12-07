# Generalized Leonardo-Alwyn Hybrid Numbers (`arXiv:2405.13074v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Introduction to generalized Leonardo-Alwyn hybrid numbers*
- **Author(s)**: Gamaliel Cerda-Morales
- **Copyright**: Copyright © 2024 Gamaliel Cerda-Morales (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.13074 (`arXiv:2405.13074v1`); arXiv math.GM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, remarks, propositions, theorems, and corollaries in Gamaliel Cerda-Morales, *Introduction to generalized Leonardo-Alwyn hybrid numbers* (`arXiv:2405.13074v1`, compiled from `Alwyn.tex`), built on canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

Every declaration in `Papers/arxiv_2405_13074/` is placed inside `namespace Papers.arxiv_2405_13074`. Explicit mathematical hypotheses left tacit in the preprint are stated directly:

- **Characteristic-root formulas (`psiOne`, `psiTwo`)**: Real statements explicitly assume positive discriminant `0 < (p : ℝ)^2 + 4 * (q : ℝ)`. Arbitrary-field (`[Field K]`) statements assume Vieta relations `ψ₁ + ψ₂ = p`, `ψ₁ * ψ₂ = -q`, and `ψ₁ ≠ ψ₂`, and complex specializations via `HybridNumber.map Complex.ofRealHom` cover the full nondegenerate locus `(p : ℂ)^2 + 4 * (q : ℂ) ≠ 0` (including `p^2 + 4q < 0`).
- **Affine Binet normalization (`1 - p - q ≠ 0`)**: Divided Binet, character, partial-sum, Vajda, Catalan, Cassini, and d'Ocagne theorems explicitly assume `1 - p - q ≠ 0`, paired with division-free identities over arbitrary commutative rings (`sub_mul_one_sub_mul_leonardoAlwyn_eq`, `sub_mul_one_sub_mul_laH_eq`, `sq_mul_char_laH_eq`, and `one_sub_smul_sum_laH`).
- **Generating functions**: Formal identities in `(HybridNumber R)⟦X⟧` (`laH_ogf_powerSeries`, `laH_egf_powerSeries`) are accompanied by analytic `HasSum` theorems over `HybridNumber ℝ` and `HybridNumber ℂ` under explicit radius-of-convergence bounds for the OGF (`|t| < 1`, `|ψ₁ * t| < 1`, `|ψ₂ * t| < 1`, and `|psiOne 1 1 * t| < 1` for the Leonardo specialization) and globally over `ℝ` and `ℂ` for the EGF.
- **Noncommutative Cereceda determinants**: Because `HybridNumber` multiplication is noncommutative, Cereceda's determinantal representation uses the row-ordered noncommutative determinant `Matrix.ncDet` (`Matrix.colLeibnizDet` fails already at `n = 2`) under explicit invertibility hypotheses `2 ≤ n → HybridNumber.normSq (laH a b p q r 0) ≠ 0` (the paper's character $\mathcal{C}$) and `3 ≤ n → q ≠ 0` (with `IsUnit` commutative-ring variants via `HybridNumber.isUnit_iff_normSq_isUnit`, and joint satisfiability verified on the Leonardo parameters `(1, 1, 1, 1, 1)` in `leonardo_params_satisfy_all_hypotheses`, where `normSq (Laℋ_0^{(1)}) = -29 ≠ 0`).
- **Minor notation notes**: `Alwyn.tex:292` prints exponent `m` where index `n` is meant in `\mathcal{H}_n`; `Alwyn.tex:318` refers to Eq. `BinH` as `Theorem \ref{BinH}`; `Alwyn.tex:345` prints `p ≥ 0, n ≥ p` where `u ≥ 0, n ≥ u` is meant; `Alwyn.tex:432` refers to `formula (\ref{f1})` where the recurrence `(\ref{e1})` / `(\ref{f2})` is used; `Alwyn.tex:462` prints `-p` for `-q` in an intermediate step of the matrix-power proof; and `Alwyn.tex:513` indexes `\{x_n\}_{n \ge 1}` while using initial term `x_0 = A` and omits `w ≠ 0` for `n ≥ 3`.

Statement discrepancies in `Alwyn.tex` (`arXiv:2405.13074v1`) that are mathematically false under the preprint's standing assumptions, together with formal counterexamples and sharp repairs, are documented in [Formalization Notes](#formalization-notes).

## Module Map

### Reusable Mathematical Foundations (`PaperLib/`)

- `PaperLib/Algebra/Quaternion/HybridNumber.lean`: Özdemir's algebra `QuaternionAlgebra.HybridNumber R` over commutative rings, all nine basis-unit products (`I`, `eps`, `H`), quadratic norm `normSq`, polar `scalarProd` and `vecProd`, subalgebra embeddings (`ofComplex`, `ofDual`, `ofSplitComplex`), and $2 \times 2$ matrix representations (`toMatrix`, `toMatrixAlgEquiv`).
- `PaperLib/Algebra/Quaternion/HybridNumberAnalysis.lean`: Özdemir character form `normSq_eq_char`, `normSqForm : QuadraticForm R _`, unit criterion `isUnit_iff_normSq_isUnit`, functorial `HybridNumber.map`, field inverse `HybridNumber.inv`, multiplicative real norm `hybridNorm`, `R`-algebra isomorphism `toSplitQuaternion`, product topology (`equivProdHomeomorph`, `equivTupleHomeomorph`, `T2Space`, `IsTopologicalAddGroup`, `ContinuousSMul`, `IsTopologicalRing`, `ContinuousStar`), coordinatewise infinite-sum API (`hasSum_iff`, `summable_iff`, `tsum_*`), and noncommutativity/isotropic witnesses.
- `PaperLib/Algebra/LinearRecurrence/Horadam.lean`, `PaperLib/NumberTheory/FibonacciPolynomial/Leonardo.lean`, and `PaperLib/NumberTheory/FibonacciPolynomial/Lucas.lean`: Horadam recurrence API (`horadam`, `horadamRootPlus`, `horadamRootMinus`), Leonardo polynomials (`leonardoPoly`, `eval_one_leonardoPoly`), and Jacobsthal identities (`Nat.jacobsthal`, `Nat.three_mul_cast_jacobsthal_eq`).
- `PaperLib/LinearAlgebra/Determinant/NoncommHessenberg.lean`: $3 \times 3$ expansion `Matrix.ncDet_fin_three` and column-ordered determinant `Matrix.colLeibnizDet` (`Mᵀ.ncDet`) extending `Matrix.ncDet` (`PaperLib/LinearAlgebra/Matrix/NoncommDet.lean`), noncommutative lower-Hessenberg last-row reduction (`Matrix.IsLowerHessenberg.ncDet_succ`, `Matrix.IsLowerHessenberg.ncDet_succ_of_algebraMap`), and Cereceda's third-order recurrence determinant theorem (`Matrix.ncDet_cerecedaMatrix_eq`, `Matrix.ncDet_cerecedaMatrix_eq_of_isUnit`, `Matrix.det_cerecedaMatrix_field_eq`).

### Paper Modules (`Papers/arxiv_2405_13074/`)

- `Papers/arxiv_2405_13074.lean`: entry module re-exporting all seven submodules below.
- `Papers/arxiv_2405_13074/Defs.lean`: scalar sequence `leonardoAlwyn`, Remark 1 specializations (`leonardoSeq`, `ernstSeq`), characteristic roots and scalar Binet formulas, hybrid elements (`hybridPsi`, `hybridPsiRoot`, `laH`), `HybridNumber.map` functoriality (`map_laH`), Remark 2, `hybrid_table_summary`, `hybrid_norm_summary`, recurrences (`laH_add_two`, `laH_add_three`), sharp `laH_zero_eq`/`laH_one_eq`, and initial-condition errata disproofs.
- `Papers/arxiv_2405_13074/BinetAndCharacter.lean`: hybrid Binet theorem (`teo1`) over fields, `ℝ`, and `ℂ` (`laH_binet_field`, `laH_binet_real`, `laH_binet_complex`), hybrid Leonardo Binet remark (`laH_leonardo_binet`), shifted Horadam sequence `hScalarSeq`, and character proposition (`sq_mul_char_laH_eq`, `char_laH_eq`).
- `Papers/arxiv_2405_13074/OrdinaryGenFun.lean`: formal power-series OGF (`laH_ogf_powerSeries`), analytic `HasSum` OGFs over `HybridNumber ℝ` and `HybridNumber ℂ` (`laH_ogf_hasSum_real`, `laH_ogf_hasSum_complex`), Leonardo specializations (`laH_leonardo_ogf_powerSeries`, `laH_leonardo_ogf_hasSum`), and numerator juxtaposition erratum disproof (`erratum_ogf_missing_plus_ne`).
- `Papers/arxiv_2405_13074/PartialSumsAndEGF.lean`: division-free and sharp field partial-sum identities (`one_sub_smul_sum_laH`, `sum_laH_range_succ`), Leonardo summation remark (`sum_laH_leonardo_range_succ`), formal and analytic EGFs (`laH_egf_powerSeries`, `laH_egf_hasSum_real`, `laH_egf_hasSum_complex`), and partial-sum / EGF errata disproofs (`erratum_partial_sum_printed_ne`, `erratum_egf_printed_ne`).
- `Papers/arxiv_2405_13074/Identities.lean`: homogeneous hybrid Binet sequence `hHybridSeq`/`hHybridReal`, difference operator `hHybridDiff`, affine Binet bridges (`laH_eq_add_hHybridField`, `laH_eq_inv_smul_add_hHybridField`, `laH_eq_add_hHybridReal`), exact noncommutativity characterization `hybridPsiRoot_mul_comm_ne_iff`, and Vajda's identities (`hHybrid_vajda_*`, `laH_vajda_*`).
- `Papers/arxiv_2405_13074/IdentityCorollaries.lean`: homogeneous Catalan identity `hHybrid_catalan_field`, sharp repaired Catalan/Cassini/d'Ocagne corollaries (`laH_catalan_*`, `laH_cassini_*`, `laH_docagne_*`), and Section 2 Vajda / Catalan / Cassini / d'Ocagne errata disproofs (`erratum_vajda_t2_*`, `erratum_catalan_c1_printed_ne`, `erratum_cassini_c2_printed_ne`, `erratum_docagne_c3_printed_ne`).
- `Papers/arxiv_2405_13074/MatrixAndDet.lean`: companion matrix `matrixQH`, vector recurrence (`matrixQH_mulVec_laHVec3`), `3 × 3` matrix power theorem (`laHMatrix3_eq_mul_pow`) and Leonardo remark (`laHMatrix3_leonardo_eq`), Cereceda matrix `laHCerecedaMatrix` and `ncDet` representation (`ncDet_laHCerecedaMatrix_eq`, `ncDet_cerecedaMatrix_laH_eq_of_isUnit`), `(5, 3)` entry and `colLeibnizDet` errata disproofs, and `leonardo_params_satisfy_all_hypotheses`.

## Formalization Notes

This note records statements in Gamaliel Cerda-Morales, *Introduction to generalized Leonardo-Alwyn hybrid numbers* (`arXiv:2405.13074v1`, `Alwyn.tex`), that are mathematically false as printed under the preprint's standing assumptions, together with compiling Lean 4 counterexamples (in `namespace Papers.arxiv_2405_13074`) and sharp repairs.

### 1. Scalar Initial Condition Index Typo (`Alwyn.tex:53`)

- **Printed statement (`Alwyn.tex:53`)**: Following Eq. (`e1`), the preprint states the initial conditions as $L\mathcal{A}_0^{(r)} = a$, $L\mathcal{A}_1^{(r)} = b$, and $L\mathcal{A}_3^{(r)} = pb + qa + r$.
- **Discrepancy**: The nonhomogeneous recurrence $L\mathcal{A}_{n+2}^{(r)} = p L\mathcal{A}_{n+1}^{(r)} + q L\mathcal{A}_n^{(r)} + r$ requires $L\mathcal{A}_2^{(r)} = pb + qa + r$ (not $L\mathcal{A}_3^{(r)}$). On the classical Leonardo parameters $a = b = p = q = r = 1$ (Remark 1, `Alwyn.tex:74`), $L\mathcal{A}_3^{(1)} = Le_3 = 5 \neq 3 = 1\cdot 1 + 1\cdot 1 + 1$; conversely, imposing Eq. (`e1`) together with $x_0 = 1$, $x_1 = 1$, and $x_3 = 3$ forces $x_2 = 2 \neq 3 = 2 F_3 - 1$.
- **Counterexamples**: `erratum_initial_cond_three_ne` and `erratum_e1_printed_init_ne` (`Defs.lean`).
- **Sharp repair**: `leonardoAlwyn_two` (`L𝒜_2^{(r)} = p * b + q * a + r`, `Defs.lean`).

### 2. Initial Hybrid Terms `Laℋ_0^{(r)}` and `Laℋ_1^{(r)}` (`Alwyn.tex:131, 138`)

- **Printed statement (`Alwyn.tex:131`)**: The first Section 2 theorem writes
  - $La\mathcal{H}_0^{(r)} = a + bi + (pb + qa + r)\varepsilon + ((p^2 + q)b + (pq + q)a + (p + 1)r)h$, and
  - $La\mathcal{H}_1^{(r)} = b + (pb + qa + r)i + ((p^2 + q)b + (pq + q)a + (p + 1)r)\varepsilon + ((p^2 + 2pq)b + (p^2 q + pq + q^2)a + (p^2 + p + q + 1)r)h$.
  (The proof at `Alwyn.tex:138` also writes $p^2(p + 2p)b$ in the $h$-coordinate.)
- **Discrepancy**: Expanding $L\mathcal{A}_3^{(r)}$ and $L\mathcal{A}_4^{(r)}$ gives coefficient $pq\,a$ (rather than $(pq + q)a$) in both the $h$-coordinate of $La\mathcal{H}_0^{(r)}$ and the $\varepsilon$-coordinate of $La\mathcal{H}_1^{(r)}$, and gives $((p^3 + 2pq)b + (p^2 q + q^2)a + (p^2 + p + q + 1)r)h$ in $La\mathcal{H}_1^{(r)}$. At $a = b = p = q = r = 1$, $La\mathcal{H}_0^{(1)} = 1 + i + 3\varepsilon + 5h$ (not $6h$) and $La\mathcal{H}_1^{(1)} = 1 + 3i + 5\varepsilon + 9h$ (not $6\varepsilon + 10h$).
- **Counterexamples**: `erratum_laH_zero_printed_ne` and `erratum_laH_one_printed_ne` (`Defs.lean`).
- **Sharp repairs**: `laH_zero_eq` and `laH_one_eq` (`Defs.lean`).

### 3. Ordinary Generating Function Numerator (`Alwyn.tex:217, 237`)

- **Printed statement (`Alwyn.tex:217, 237`)**: Both the theorem statement and the displayed conclusion of its proof omit the $+$ sign between the linear $t$-term and the quadratic $t^2$-term in the numerator, printing them as a juxtaposed product.
- **Discrepancy**: For $a = b = p = q = r = 1$, the juxtaposed product has vanishing $t^1$-coefficient whereas $(G \cdot D)_1 = La\mathcal{H}_1^{(1)} - 2 La\mathcal{H}_0^{(1)} = -1 + i - \varepsilon - h \neq 0$, and at $t = \frac{1}{2}$ (inside the disk of convergence) the juxtaposed quotient disagrees with the series sum.
- **Counterexample**: `erratum_ogf_missing_plus_ne` (`OrdinaryGenFun.lean`).
- **Sharp repairs**: `laH_ogf_powerSeries`, `laH_ogf_hasSum_real`, `laH_ogf_hasSum_complex`, and the Leonardo specializations `laH_leonardo_ogf_powerSeries`, `laH_leonardo_ogf_hasSum` (`OrdinaryGenFun.lean`).

### 4. Partial Summation Formula (`Alwyn.tex:251, 263–264`)

- **Printed statement (`Alwyn.tex:251`)**:
  $$\sum_{j=0}^{m} La\mathcal{H}_j^{(r)} = \frac{1}{\rho}\bigl[r\Psi(m + 2p + q)\bigr] + (1 - p)La\mathcal{H}_0^{(r)} + La\mathcal{H}_1^{(r)} - La\mathcal{H}_{m+1}^{(r)} - (p + q)La\mathcal{H}_m^{(r)}.$$
- **Discrepancy**: The factor $\frac{1}{\rho}$ ($\rho = 1 - p - q$) multiplies the entire numerator rather than only the first bracket, the first term inside the numerator is $m r \Psi$ (not $r\Psi(m + 2p + q)$), and the final coefficient is $-q$ (not $-(p + q)$). At $a = b = p = q = r = 1$ and $m = 0$, the left-hand side equals $La\mathcal{H}_0^{(1)} = 1 + i + 3\varepsilon + 5h$, whereas the printed right-hand side evaluates to $-5 - 5i - 9\varepsilon - 13h$.
- **Counterexample**: `erratum_partial_sum_printed_ne` (`PartialSumsAndEGF.lean`).
- **Sharp repairs**: `one_sub_smul_sum_laH` and `sum_laH_range_succ` (`PartialSumsAndEGF.lean`).

### 5. Exponential Generating Function Repeated Root (`Alwyn.tex:279, 286`)

- **Printed statement (`Alwyn.tex:279, 286`)**: Both the theorem statement and the end of its proof print
  $$\frac{1}{1 - p - q}\left[r\Psi e^t + \frac{\Phi_1 \Psi_1 e^{\psi_1 t} - \Phi_2 \Psi_2 e^{\psi_1 t}}{\psi_1 - \psi_2}\right],$$
  repeating $e^{\psi_1 t}$ in the second exponential factor instead of $e^{\psi_2 t}$.
- **Discrepancy**: At $a = b = p = q = r = 1$ and $t = 1$, the printed formula differs in its real part from the exponential generating series sum because $\psi_2 = \frac{1 - \sqrt{5}}{2} \neq 0$ and $e^{\psi_2} \neq e^{\psi_1}$.
- **Counterexample**: `erratum_egf_printed_ne` (`PartialSumsAndEGF.lean`).
- **Sharp repairs**: `laH_egf_powerSeries`, `laH_egf_hasSum_real`, and `laH_egf_hasSum_complex` (`PartialSumsAndEGF.lean`).

### 6. Vajda's Identity for `Laℋ_n^{(r)}` (`Alwyn.tex:308–314, 331–332`)

- **Printed statement (`Alwyn.tex:308–314`)**: Eq. (`t2`) of Theorem `pp` omits the factor $\frac{1}{\Delta^2}$ ($\Delta = \psi_1 - \psi_2$) before the $\Phi_1\Phi_2$ term and reverses the $r$-commutator indices, printing $r[\Psi\mathcal{K}_n(u) - \mathcal{K}_{n+v}(u)\Psi]$ (repeated in the proof at `Alwyn.tex:331–332`).
- **Discrepancy**: Expanding $(r\Psi + \mathcal{H}_{n+u})(r\Psi + \mathcal{H}_{n+v}) - (r\Psi + \mathcal{H}_n)(r\Psi + \mathcal{H}_{n+u+v})$ gives $\mathcal{H}_{n+u}\mathcal{H}_{n+v} - \mathcal{H}_n\mathcal{H}_{n+u+v} + r[\Psi(\mathcal{H}_{n+v} - \mathcal{H}_{n+u+v}) - (\mathcal{H}_n - \mathcal{H}_{n+u})\Psi]$, so the $r$-term is $+r[\Psi\mathcal{K}_{n+v}(u) - \mathcal{K}_n(u)\Psi]$ and the homogeneous term retains $\frac{1}{\Delta^2}$ as in Eq. (`t1`). Both discrepancies independently falsify Eq. (`t2`) on $a = b = p = q = r = 1$, $n = u = v = 1$.
- **Counterexamples**: `erratum_vajda_t2_printed_ne` (printed Eq. `t2`), `erratum_vajda_t2_missing_delta_ne` (omitted $\frac{1}{\Delta^2}$ alone), and `erratum_vajda_t2_reversed_comm_ne` (swapped commutator indices alone) (`IdentityCorollaries.lean`).
- **Sharp repairs**: `laH_vajda_field`, `laH_vajda_real`, and `laH_vajda_complex` (`Identities.lean`).

### 7. Catalan, Cassini, and d'Ocagne Corollaries (`Alwyn.tex:351, 364, 377`)

- **Printed statements (`Alwyn.tex:351, 364, 377`)**: While Eqs. (`c1`), (`c2`), and (`c3`) preserve the $\frac{1}{\Delta^2}$ factor and exact homogeneous terms, all three inherit the swapped commutator indices in the $r$-term from Eq. (`t2`), printing $r[\Psi\mathcal{K}_n(u) - \mathcal{K}_{n-u}(u)\Psi]$, $r[\Psi\mathcal{K}_n(1) - \mathcal{K}_{n-1}(1)\Psi]$, and $r[\Psi\mathcal{K}_n(1) - \mathcal{K}_m(1)\Psi]$ respectively.
- **Discrepancy**: Setting $v = -u$, $(u, v) = (1, -1)$, and $(u, v) = (1, m - n)$ in the repaired Vajda identity yields $r[\Psi\mathcal{K}_{n-u}(u) - \mathcal{K}_n(u)\Psi]$, $r[\Psi\mathcal{K}_{n-1}(1) - \mathcal{K}_n(1)\Psi]$, and $r[\Psi\mathcal{K}_m(1) - \mathcal{K}_n(1)\Psi]$. Each printed formula fails on $a = b = p = q = r = 1$ (e.g., at $n = u = 1$ and $n = 1, m = 2$).
- **Counterexamples**: `erratum_catalan_c1_printed_ne`, `erratum_cassini_c2_printed_ne`, and `erratum_docagne_c3_printed_ne` (`IdentityCorollaries.lean`).
- **Sharp repairs**: `laH_catalan_field`/`_real`/`_complex`, `laH_cassini_field`/`_real`/`_complex`, and `laH_docagne_field`/`_real`/`_complex` (`IdentityCorollaries.lean`).

### 8. Cereceda Matrix `(5, 3)` Entry and Noncommutative Determinant Order (`Alwyn.tex:527–540`)

- **Printed statement (`Alwyn.tex:535`)**: In the tridiagonal Cereceda matrix of Eq. (`f2`), the $(5, 3)$ entry (0-indexed `(4, 2)`) is printed as $\frac{1}{2}$ instead of $\frac{1}{w} = -\frac{1}{q}$. Moreover, `Alwyn.tex:530` writes a standard determinant $|\cdot|$ without specifying multiplication order over the noncommutative hybrid algebra $\mathbb{K}$.
- **Discrepancy**:
  1. For $a = b = p = q = r = 1$ and $n = 4$ ($5 \times 5$ matrix), using $\frac{1}{2}$ in entry `(4, 2)` yields row-ordered determinant `Matrix.ncDet` with real part $\frac{21}{2} \neq 9 = Le_4$.
  2. Over the noncommutative ring `HybridNumber ℝ`, determinant factor ordering is essential: the row-ordered noncommutative determinant `Matrix.ncDet` recovers $La\mathcal{H}_n^{(r)}$ for all $n \ge 0$, whereas the column-ordered Leibniz determinant `Matrix.colLeibnizDet` fails already at $n = 2$ ($3 \times 3$ matrix, giving $\mathbf{i}$-coordinate $\frac{49}{29} \neq 5$).
- **Counterexamples**: `erratum_cereceda_five_three_printed_ne` and `erratum_cereceda_colLeibnizDet_ne` (`MatrixAndDet.lean`).
- **Sharp repairs**: `ncDet_laHCerecedaMatrix_eq`, `ncDet_laHCerecedaMatrix_real`, and `ncDet_cerecedaMatrix_laH_eq_of_isUnit` (`MatrixAndDet.lean`, backed by `Matrix.ncDet_cerecedaMatrix_eq` in `PaperLib/LinearAlgebra/Determinant/NoncommHessenberg.lean`).
