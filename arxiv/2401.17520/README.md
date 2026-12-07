# arXiv:2401.17520 — Formalization Overview

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of:

> Alexander Borichev, Karine Fouchet, and Rachid Zarouf,
> *On the Fourier coefficients of powers of a finite Blaschke product*,
> `arXiv:2401.17520` (`main.tex`).

## Formalization Notes

All numbered theorems, lemmas, propositions, and remarks in `main.tex`
(Theorems 1, 2, 3; Lemmas 4, 5; Propositions 6, 7, 8; Remark 9) hold verbatim as stated without
repair hypotheses. One displayed intermediate identity in Section 3.2 does not hold as stated and is
amended below.

### 1. Unconjugated determinant of the compressed backward shift (Section 3.2, eq. (3.2))

1. **Source location**: `main.tex`, Section 3.2, lines 503–508, equation (3.2):
   > The backward shift operator $S$ has a lower triangular matrix with respect to this basis, with
   > diagonal $(\lambda_1, \dots, \lambda_1, \dots, \lambda_m, \dots, \lambda_m)$ ... Hence,
   > $$\det S = \prod_{j=1}^m \lambda_j^n.$$
2. **Mathematical counterexample**: For $f_k(z) = (1 - \overline{\lambda_k} z)^{-1} \in K_B$
   (line 479) and the backward shift $S : f \mapsto (f - f(0))/z$ (line 489), direct calculation
   gives
   $$(S f_k)(z) = \frac{(1 - \overline{\lambda_k} z)^{-1} - 1}{z} = \overline{\lambda_k} f_k(z).$$
   Thus the eigenvalues of $S$ on $K_B$ are $\overline{\lambda_j}$ (each with algebraic multiplicity
   $n$), not $\lambda_j$, so $\det S = \prod_{j=1}^m \overline{\lambda_j}^n$. At $m = 1$, $n = 1$,
   and $\lambda_1 = \mathrm{i}/2 \in \mathbb{D} \setminus \{0\}$, all hypotheses of Section 3.2 hold
   while $\det S = -\mathrm{i}/2 \ne \mathrm{i}/2 = \prod_{j=1}^1 \lambda_j^1$.
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2401_17520.not_det_modelBackwardShift_eq_prod_at_I_div_two` in
   `Papers/arxiv_2401_17520/OperatorTheory.lean` proves that for $\mu = ![\mathrm{i}/2]$ and
   $n = 1$, all hypotheses ($\mu_i \in \mathbb{D}$, $\mu$ injective, $\mu_i \ne 0$) hold and
   $\det S \ne \prod_{i=1}^1 \mu_i^1$, while $|\det S| = |\prod_{i=1}^1 \mu_i^1| = 1/2$.
4. **Sharp amended theorem**:
   - `Papers.arxiv_2401_17520.det_modelBackwardShiftLinftyA` (and
     `TauCeti.det_modelBackwardShift_repeatTuple` in `PaperLib`) proves the exact formula
     $$\det S = \prod_{j=1}^m \overline{\lambda_j}^n.$$
   - `Papers.arxiv_2401_17520.norm_det_modelBackwardShiftLinftyA` proves
     $$|\det S| = \prod_{j=1}^m |\lambda_j|^n,$$
     so Theorem 3(i) (`Papers.arxiv_2401_17520.norm_det_mul_opNorm_inv_lower_bound` /
     `Papers.arxiv_2401_17520.theorem_three_operator_theory`) holds verbatim without modification.

### Non-statement proof-prose notes

The following minor typographical slips occur inside proof text only and do not affect any theorem
or proposition statement:

- Section 5.1, line 1024: the leading power of $\mathrm{i}$ in the $k$-th term of the series for
  $\psi_B''(\theta)$ is $\mathrm{i}^{k(N-1)+1}$ (with $k = 1$ giving $\mathrm{i}^N$), matching
  the leading-term analysis in `ExamplesGeneral.lean`.
- Sections 5.2.1 (line 1140), 5.2.2 (line 1242), and 5.3 (line 1356): since
  $h(x) = x(1 + x^2) h_1(x^2)$, a zero of $h$ at $x_0 \ne 0$ corresponds to a zero of $h_1$ at
  $y_0 = x_0^2 > 0$ (written $y_0 = \sqrt{|x_0|}$ in the prose). The degree-bound contradiction on
  the numerator polynomial $Q$ holds identically at $y_0 = x_0^2 \ne 0$ (`ExamplesLowDegree.lean`).

## Source & Attribution

- **Title**: *On the Fourier coefficients of powers of a finite Blaschke product*
- **Author(s)**: Alexander Borichev, Karine Fouchet, Rachid Zarouf
- **Source**: [https://arxiv.org/abs/2401.17520](https://arxiv.org/abs/2401.17520) (latest arXiv record: [`arXiv:2401.17520v1`](https://arxiv.org/abs/2401.17520v1), 2024-01-31)
- **Copyright**: Copyright © 2024 Alexander Borichev, Karine Fouchet, Rachid Zarouf (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2401_17520.lean` and `Papers/arxiv_2401_17520/**/*.lean`) and accompanying `README.md` are a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs (and any formalization discrepancies recorded in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Reusable Infrastructure (`PaperLib/`)

| Module | Role |
|---|---|
| `PaperLib.Analysis.SpecialFunctions.OscillatoryGamma` | Laplace–Gamma integral on $\{\mathrm{Re}\, z > 0\}$, improper oscillatory Gamma integrals with explicit tail bounds, monomial-phase stationary integrals for even and odd $N \ge 2$ |
| `PaperLib.Analysis.Fourier.OscillatoryMonotone` | Minimal-regularity first- and second-derivative van der Corput oscillatory integral estimates with monotone weights |
| `PaperLib.Analysis.Complex.HardySpace.ModelSpace` | Model spaces $K_B = H^2 \ominus B H^2$, generalized Szegő kernel basis for repeated poles, compressed backward shift $S$, determinant, and invertibility |
| `PaperLib.Analysis.Complex.WienerDivision` | Analytic Wiener algebra $\mathcal{A}^+$, division by finite Blaschke products, and Hardy-space embedding bounds |

## Paper Modules (`Papers/arxiv_2401_17520/`)

All paper declarations live in `namespace Papers.arxiv_2401_17520`.

| Module | Paper Sections / Results | Key Declarations |
|---|---|---|
| `Defs.lean` | §§1–2, §4 (eq. (4.1)) | `blaschkeFourierCoeff`, `blaschkeFourierLinfty`, `blaschkeArg`, `blaschkeOrderAt`, `blaschkeMaxOrder`, `exists_strictMono_zeros_blaschkeArg`, `blaschkeMaxOrder_eq_sup_zeros` |
| `UpperBound.lean` | §4 (Lemmas 4–5, eq. (4.2)), §6 (eq. (6.2)) | `vanDerCorput_order_one`, `vanDerCorput_order_two`, `blaschkeFourierLinfty_upper_bound`, `weighted_blaschkeFourier_upper_bound` |
| `LowerBound.lean` | §4 (Theorem 1 lower bound) | `blaschkeFourierLinfty_lower_bound` |
| `ExamplesGeneral.lean` | §5.1 (Theorem 2 general case) | `exists_degree_eq_blaschkeMaxOrder_eq` |
| `ExamplesLowDegree.lean` | §§2, 5.2–5.3 (Propositions 6–8) | `blaschkeMaxOrder_singleton_eq_three`, `example1Zeros` / `blaschkeMaxOrder_example1_eq_five` / `example1_witness_satisfies`, `example2Zeros` / `blaschkeMaxOrder_example2_eq_five` / `example2_witness_satisfies`, `example3Zeros` / `blaschkeMaxOrder_example3_eq_seven` / `example3_witness_satisfies` |
| `OperatorTheory.lean` | §§3, 6 (eq. (3.2), Theorem 3, Remark 9, eq. (6.5)) | `ModelSpaceLinftyA`, `modelBackwardShiftLinftyA`, `norm_modelBackwardShiftLinftyA_le_one`, `norm_modelBackwardShiftLinftyA_eq_one`, `det_modelBackwardShiftLinftyA`, `norm_det_modelBackwardShiftLinftyA`, `not_det_modelBackwardShift_eq_prod_at_I_div_two`, `gmpPhi`, `gmpPhi_repeatTuple_eq_sInf_mul_blaschke`, `remark9_gmpPhi_ge_inv_sub`, `norm_det_mul_opNorm_inv_lower_bound`, `gmpPhi_repeatTuple_lower_bound`, `theorem_three_operator_theory` |
| `Main.lean` | §§1–2, 5 (eq. (1.4), Theorems 1–2, Propositions 6–8) | `theorem_one_intrinsic`, `theorem_one_upper_bd`, `exists_order_asymptotic`, `prop_example1_asymptotics`, `prop_example1_witness`, `prop_example2_asymptotics`, `prop_example2_witness`, `prop_example3_asymptotics`, `prop_example3_witness`, `theorem_two_general`, `theorem_two_part_one`, `theorem_two_part_two`, `theorem_two_part_three`, `theorem_two_constr_examples` |
