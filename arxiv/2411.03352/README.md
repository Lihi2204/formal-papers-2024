# Bohr Phenomenon for $K$-Quasiconformal Harmonic Mappings (`arXiv:2411.03352v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Raju Biswas and Rajib Mandal, *"The Bohr's Phenomenon for the class of K-quasiconformal harmonic mappings"* (`arXiv:2411.03352v1`, dated `2024-11-04`, `Biswas-Mandal.tex`).

## Formalization Notes

The notes below record the mathematical statement and proof discrepancies identified when formalizing Raju Biswas and Rajib Mandal, *"The Bohr's Phenomenon for the class of K-quasiconformal harmonic mappings"* (`arXiv:2411.03352v1`, `Biswas-Mandal.tex`). Each item is paired with a compiling Lean counterexample on canonical unit-disk holomorphic and $K$-quasiconformal harmonic mappings in `Papers/arxiv_2411_03352/Counterexamples.lean` and `Papers/arxiv_2411_03352/RefinedBohr.lean`, together with the sharp amended statement.

---

### 1. Missing normalization $\|h\|_\infty \le 1$ in Theorems 3.1 and 3.6

- **Source location**: `Biswas-Mandal.tex` (`arXiv:2411.03352v1`), Theorem 3.1 (`\label{T1}`, lines 206–208) and Theorem 3.6 (`\label{T3}`, lines 412–415).
- **Note**: Both theorems hypothesize only that $h$ is bounded on $\mathbb{D}$ (without normalizing $\|h\|_\infty \le 1$), yet write $\|h\|_\infty$ linearly on the right-hand side while keeping quadratic-in-$h$ expressions ($S_\rho(h)/\pi$, and in Theorem 3.6 also $\sum_{n=1}^\infty |a_n|^2\rho^{2n}$) unrescaled on the left-hand side. Replacing $h$ by $c h$ scales the linear terms by $c$ and the quadratic terms by $c^2$, so both inequalities fail whenever $\|h\|_\infty$ is sufficiently large. (Inside their proofs, lines 210 and 418 immediately normalize to $\|h\|_\infty \le 1$.)
- **Counterexamples**:
  - `Papers.arxiv_2411_03352.counterexample_theorem_T1_unnormalized` (`Papers/arxiv_2411_03352/Counterexamples.lean`): for every $K \ge 1$, $h(z) = 20 z$ ($\|h\|_\infty = 20$) and $g(z) = 0$ satisfy every hypothesis of Theorem 3.1, yet strictly exceed $\|h\|_\infty = 20$ at $\rho = (K + 1)/(5K + 1)$.
  - `Papers.arxiv_2411_03352.counterexample_theorem_T3_unnormalized` (`Papers/arxiv_2411_03352/Counterexamples.lean`) and `Papers.arxiv_2411_03352.exists_unrescaled_refined_bohr_area_gt_supNorm` (`Papers/arxiv_2411_03352/RefinedBohr.lean`, using $K = 1$, $h(z) = 10z$, $g = 0$, $\rho = 1/3$): satisfy every hypothesis of Theorem 3.6 while strictly exceeding $\|h\|_\infty$.
- **Sharp amended statements**:
  - Normalized form ($\|h\|_\infty \le 1$): `Papers.arxiv_2411_03352.improved_bohr_area_le_one` (`ImprovedBohr.lean`) and `Papers.arxiv_2411_03352.refined_bohr_area_le_one` (`RefinedBohr.lean`).
  - Scale-invariant homogeneous $H^\infty(\mathbb{D})$ form dividing quadratic terms by $M = \|h\|_{H^\infty(\mathbb{D})}$: `Papers.arxiv_2411_03352.improved_bohr_area_le_supNorm` (`ImprovedBohr.lean`) and `Papers.arxiv_2411_03352.refined_bohr_area_le_supNorm` (`RefinedBohr.lean`).

---

### 2. Non-sharpness of the claimed area coefficient in Theorems 3.1 and 3.6

- **Source location**: `Biswas-Mandal.tex` (`arXiv:2411.03352v1`), Theorem 3.1 (`\label{T1}`, line 208) and Theorem 3.6 (`\label{T3}`, line 415).
- **Note**: Even after normalizing $\|h\|_\infty \le 1$, both theorems assert that the area coefficient
  $$\lambda_0(K) = \frac{8 K^2 (3K + 1)^2}{(5K + 1)^2 (K + 1)^2}$$
  cannot be replaced by a larger value. In Theorem 3.1, $\lambda_0(1) = 8/9$, whereas Kayumov and Ponnusamy's sharp conformal bound allows $16/9$; more generally, for every $K \ge 1$ in Theorem 3.1 and for every $K > 1$ in Theorem 3.6, strictly larger area constants remain valid on $0 \le \rho \le (K + 1)/(5K + 1)$ (in Theorem 3.1 because the refined squared tail $\bigl(\frac{1}{1+\|h(0)\|}+\frac{\rho}{1-\rho}\bigr)\sum_{n=1}^\infty |a_n|^2\rho^{2n}$ can be retained before bounding $S_\rho(h)/\pi$, and in Theorem 3.6 for $K > 1$ because the Cauchy–Schwarz bound on $\sum |b_n|\rho^n$ admits a slack proportional to $k \sum |a_n|^2\rho^{2n}$). At $K = 1$ in Theorem 3.6, $\lambda_0(1) = 8/9$ is sharp (`Papers.arxiv_2411_03352.exists_refined_bohr_area_conformal_gt_one_of_gt_coeff` in `RefinedBohr.lean`).
- **Counterexamples**:
  - `Papers.arxiv_2411_03352.not_sharp_area_coeff_T1` (`Counterexamples.lean`, using `Papers.arxiv_2411_03352.strengthenedAreaCoeffT1` and `Papers.arxiv_2411_03352.strengthened_theorem_T1_le_one`; also `Papers.arxiv_2411_03352.improvedAreaCoeff_lt_strengthenedAreaCoeff` and `Papers.arxiv_2411_03352.improved_bohr_area_strengthened_le_one` in `ImprovedBohr.lean`): for every $K \ge 1$, the strictly larger constant
    $$\lambda_1(K) = \frac{8 K^2 (3K + 1)^2}{(5K + 1)^2 (K + 1)^2} + \frac{2 (3K + 1)^2}{(5K + 1)^2}$$
    (with $\lambda_1(1) = 16/9$) still satisfies the normalized inequality of Theorem 3.1 on $[0, (K+1)/(5K+1)]$.
  - `Papers.arxiv_2411_03352.not_sharp_area_coeff_T3` (`Counterexamples.lean`, using `Papers.arxiv_2411_03352.strengthenedAreaCoeffT3` and `Papers.arxiv_2411_03352.strengthened_theorem_T3_le_one`): for every $K > 1$, the strictly larger constant
    $$\lambda_3(K) = \frac{8 K^2 (3K + 1)^2}{(5K + 1)^2 (K + 1)^2} + \frac{K - 1}{K + 1}\frac{(3K + 1)^2}{(5K + 1)^2}$$
    still satisfies the normalized inequality of Theorem 3.6 on $[0, (K+1)/(5K+1)]$.
- **Sharp amended statements**: Radius sharpness holds for both theorems (`Papers.arxiv_2411_03352.exists_improved_bohr_area_gt_one`, `Papers.arxiv_2411_03352.exists_refined_bohr_area_gt_one`), constant sharpness holds at $K = 1$ for Theorem 3.6 (`Papers.arxiv_2411_03352.exists_refined_bohr_area_conformal_gt_one_of_gt_coeff`), and the strengthened valid constants $\lambda_1(K)$ and $\lambda_3(K)$ are established in `ImprovedBohr.lean` and `Counterexamples.lean`.

---

### 3. Sign discrepancy in the half-plane sharpness map $h_4$ (Theorem 3.4)

- **Source location**: `Biswas-Mandal.tex` (`arXiv:2411.03352v1`), proof of Theorem 3.4 (`\label{T2}`, line 394).
- **Note**: The sharpness proof defines $h_4(z) = a - 2(1 - a)\frac{z}{1 + z}$, which is intended to satisfy $\mathrm{Re}\,h_4(z) < 1$ on $\mathbb{D}$ for $a \in (0, 1)$. However, at $z = -1/2 \in \mathbb{D}$ one has $h_4(-1/2) = 2 - a > 1$.
- **Counterexample**: `Papers.arxiv_2411_03352.counterexample_paper_h4_re_gt_one` (`Papers/arxiv_2411_03352/Counterexamples.lean`) verifies $-1/2 \in B(0, 1)$ and $\mathrm{Re}\,h_4(-1/2) = 2 - a > 1$ for every $a < 1$.
- **Sharp amended statement**: Replacing the minus sign by plus yields `Complex.halfPlaneExtremal a z = a + 2(1 - a) z / (1 + z)` (`PaperLib.Analysis.Complex.Bohr.Area`), which satisfies $\mathrm{Re}\,h_a(z) < 1$ on $\mathbb{D}$ (`Complex.re_halfPlaneExtremal_lt_one`) and establishes sharpness of both Theorem 3.4 and Theorem 3.5 in `Papers.arxiv_2411_03352.exists_half_plane_bohr_rogosinski_sq_gt_one` and `Papers.arxiv_2411_03352.exists_half_plane_bohr_rogosinski_gt_one` (`Papers/arxiv_2411_03352/HalfPlaneBohr.lean`).

---

### 4. Evaluation-point discrepancy in the sharpness proof of Theorem 3.7

- **Source location**: `Biswas-Mandal.tex` (`arXiv:2411.03352v1`), proof of Theorem 3.7 (`\label{T4}`, lines 501–502).
- **Note**: For the extremal Blaschke map $h_7(z) = \frac{a - z}{1 - a z}$ ($a \in [0, 1)$), line 501 writes $|h_7(\rho)|^p$ on the left-hand side while equating it on line 502 to $\left(\frac{a + \rho}{1 + a\rho}\right)^p$, which is instead $|h_7(-\rho)|^p$. For $a, \rho \in (0, 1)$ and $p > 0$, one has $|h_7(\rho)|^p < \left(\frac{a + \rho}{1 + a\rho}\right)^p$; moreover, evaluating at $z = +\rho$ fails to violate $\le 1$ past the critical radius (for example at $K = 1$, $p = 1$, $\rho = 1/4 > \sqrt{5} - 2$).
- **Counterexample**: `Papers.arxiv_2411_03352.counterexample_theorem_T4_eval_point` (`Papers/arxiv_2411_03352/Counterexamples.lean`) proves $|h_7(\rho)|^p < ((a + \rho)/(1 + a\rho))^p$ for all $a, \rho \in (0, 1)$ and $p > 0$, and shows that at $K = 1$, $p = 1$, $\rho = 1/4 > \sqrt{5} - 2$, evaluating $(h_7, 0)$ at $z = +(1/4 : \mathbb{C})$ gives a sum strictly less than $1$ for every $a \in [0, 1)$.
- **Sharp amended statement**: Evaluating at $z = -\rho \in \mathbb{D}$ produces $|h_7(-\rho)|^p = ((a + \rho)/(1 + a\rho))^p$ and establishes sharpness of `Papers.arxiv_2411_03352.refinedBohrRogosinskiRadius K p` in `Papers.arxiv_2411_03352.exists_refined_bohr_rogosinski_gt_one` (`Papers/arxiv_2411_03352/RefinedBohr.lean`).

## Source & Attribution

- **Title**: *The Bohr's Phenomenon for the class of K-quasiconformal harmonic mappings*
- **Author(s)**: Raju Biswas, Rajib Mandal
- **Copyright**: Copyright © 2024 Raju Biswas, Rajib Mandal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.03352 (`arXiv:2411.03352v1`); DOI: https://doi.org/10.1007/s10473-026-0215-1; Acta Math. Sci. 46B(2) (2026), 790-811 (Rank #176)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All 6 preliminary lemmas in Section 2 (Lemmas 2.1–2.6) and all 12 main theorems and corollaries in Section 3 (Theorems 3.1–3.9 and Corollaries 3.1–3.3) are formalized in full, including existence/uniqueness of all sharp critical radii, numerical enclosures for the sense-preserving limiting constants ($R_1 \approx 0.1671$, $R_2 \approx 0.255508$, and $\rho_0 \approx 0.254876$), extremal Blaschke and half-plane harmonic sharpness witnesses, and Lean refutations/repairs for four statement discrepancies (see `## Formalization Notes`).

## Mathematical Framework

All planar harmonic mappings $f = h + \overline{g}$ on the open unit disk $\mathbb{D} = \mathrm{Metric.ball}\,(0 : \mathbb{C})\,1$ are modeled directly on canonical `ℂ → ℂ` functions via:

- `PaperLib.Analysis.HarmonicMapping`: canonical decomposition $f = h + \overline{g}$, sense-preserving mappings (`Complex.IsSensePreservingOn`), holomorphic dilatation $\omega_f = g' / h'$ (`Complex.harmonicDilatation`), $K$-quasiconformal harmonic mappings (`Complex.IsKQuasiconformalHarmonicOn` with $|g'| \le \frac{K-1}{K+1}|h'|$), and Schwarz-type dilatation bounds when $g'(0) = 0$.
- `PaperLib.Analysis.Complex.Bohr`: Taylor coefficients `Complex.taylorCoeffZero`, bounded holomorphic $H^\infty(\mathbb{D})$ supremum norm `Complex.BoundedHolomorphicAlg.supNorm`, real Blaschke involutions `Complex.blaschkeInvol`, Pick's bound, Wiener's inequality, Ruscheweyh's higher-order Schwarz–Pick inequality, radial $L^2$ Parseval, the Liu–Liu–Ponnusamy refined Bohr tail inequality (`Complex.refined_bohr_tail_le`), Kayumov–Ponnusamy–Shakirov derivative-domination $L^2$ bounds, quasi-subordination (`Complex.IsQuasiSubordinate`) and the Liu–Ponnusamy–Wang derivative Bohr inequality, planar subdisk area integrals $S_\rho(h)$ (`Complex.subdiskAreaIntegral`), and Carathéodory half-plane coefficient/growth bounds with `Complex.halfPlaneExtremal`.

## Source-to-Module Mapping

| Source location (`Biswas-Mandal.tex`) | Mathematical content | Lean module / declarations |
|:--- |:--- |:--- |
| Sec. 2, Lemma 2.1 | Pick's invariant Schwarz lemma | `PaperLib.Analysis.BoundarySchwarz.Interior` (`Complex.norm_le_add_div_one_add_mul`) |
| Sec. 2, Lemma 2.2 | Ruscheweyh higher-order Schwarz–Pick & Wiener bounds | `PaperLib.Analysis.Complex.Bohr.SchwarzPick` (`Complex.norm_iteratedDeriv_div_factorial_le`, `Complex.norm_taylorCoeffZero_le_one_sub_norm_sq`) |
| Sec. 2, Lemma 2.3 | $L^2$ coefficient domination under $\lvert g'\rvert \le k\lvert h'\rvert$ | `PaperLib.Analysis.Complex.Bohr.RefinedCoeff` (`Complex.tsum_norm_taylorCoeffZero_sq_mul_pow_le_of_norm_deriv_le`, `Complex.tsum_norm_taylorCoeffZero_mul_pow_le_of_norm_deriv_le`) |
| Sec. 2, Lemma 2.4 | Liu–Ponnusamy–Wang derivative domination for $\rho \le 1/3$ | `PaperLib.Analysis.Complex.Bohr.RefinedCoeff` (`Complex.tsum_nat_mul_norm_taylorCoeffZero_mul_pow_le_of_norm_deriv_le_mul_norm`, `Complex.tsum_norm_taylorCoeffZero_succ_succ_mul_pow_le_of_norm_deriv_le_mul_norm`) |
| Sec. 2, Lemma 2.5 | Liu–Liu–Ponnusamy refined Bohr tail inequality | `PaperLib.Analysis.Complex.Bohr.RefinedCoeff` (`Complex.refined_bohr_tail_le`, `Complex.refined_bohr_tail_one_le`, `Complex.refined_bohr_tail_two_le`) |
| Sec. 2, Lemma 2.6 | Carathéodory positive-real-part coefficient bound | `PaperLib.Analysis.Complex.Bohr.Area` (`Complex.norm_taylorCoeffZero_le_two_mul_re_zero_of_re_nonneg`, `Complex.norm_taylorCoeffZero_le_two_mul_one_sub_re_zero_of_re_le_one`) |
| Sec. 3, Theorem 3.1 | Improved area-augmented Bohr inequality at $\rho_0 = \frac{K+1}{5K+1}$ | `Papers.arxiv_2411_03352.ImprovedBohr` (`Papers.arxiv_2411_03352.improved_bohr_area_le_one`, `Papers.arxiv_2411_03352.improved_bohr_area_le_supNorm`, `Papers.arxiv_2411_03352.improved_bohr_area_strengthened_le_one`, `Papers.arxiv_2411_03352.exists_improved_bohr_area_gt_one`) & `Counterexamples` |
| Sec. 3, Theorem 3.2 | Improved Bohr inequality with $\lvert h(z)\rvert + \lvert h'(z)\rvert\rho$ | `Papers.arxiv_2411_03352.DerivBohr` (`Papers.arxiv_2411_03352.derivBohrPolyOne`, `Papers.arxiv_2411_03352.derivBohrRadiusOne`, `Papers.arxiv_2411_03352.deriv_bohr_one_le_one`, `Papers.arxiv_2411_03352.exists_deriv_bohr_one_gt_one`) |
| Sec. 3, Theorem 3.3 | Improved Bohr inequality with $\lvert h(z)\rvert^2 + \lvert h'(z)\rvert\rho$ | `Papers.arxiv_2411_03352.DerivBohr` (`Papers.arxiv_2411_03352.derivBohrPolyTwo`, `Papers.arxiv_2411_03352.derivBohrRadiusTwo`, `Papers.arxiv_2411_03352.deriv_bohr_two_le_one`, `Papers.arxiv_2411_03352.exists_deriv_bohr_two_gt_one`) |
| Sec. 3, Corollaries 3.1 & 3.2 | Limiting sense-preserving cases ($K \to \infty$) of Theorems 3.2 & 3.3 | `Papers.arxiv_2411_03352.DerivBohr` (`Papers.arxiv_2411_03352.sensePreservingDerivBohrRadiusOne`, `Papers.arxiv_2411_03352.sense_preserving_deriv_bohr_one_le_one`, `Papers.arxiv_2411_03352.sensePreservingDerivBohrRadiusTwo`, `Papers.arxiv_2411_03352.sense_preserving_deriv_bohr_two_le_one`) |
| Sec. 3, Theorems 3.4 & 3.5 | Sharp half-plane Bohr–Rogosinski inequalities ($\mathrm{Re}\,h < 1$) | `Papers.arxiv_2411_03352.HalfPlaneBohr` (`Papers.arxiv_2411_03352.halfPlaneBohrRadius`, `Papers.arxiv_2411_03352.halfPlaneBohrRadius_one`, `Papers.arxiv_2411_03352.half_plane_bohr_rogosinski_le_one`, `Papers.arxiv_2411_03352.half_plane_bohr_rogosinski_sq_le_one`, `Papers.arxiv_2411_03352.exists_half_plane_bohr_rogosinski_sq_gt_one`) |
| Sec. 3, Theorem 3.6 | Sharp refined area-augmented Bohr inequality | `Papers.arxiv_2411_03352.RefinedBohr` (`Papers.arxiv_2411_03352.refined_bohr_area_le_one`, `Papers.arxiv_2411_03352.refined_bohr_area_le_supNorm`, `Papers.arxiv_2411_03352.exists_refined_bohr_area_gt_one`, `Papers.arxiv_2411_03352.exists_refined_bohr_area_conformal_gt_one_of_gt_coeff`) & `Counterexamples` |
| Sec. 3, Theorem 3.7 | Sharp refined Bohr–Rogosinski inequality for $p \in (0, 2]$ | `Papers.arxiv_2411_03352.RefinedBohr` (`Papers.arxiv_2411_03352.refinedBohrRogosinskiRadius`, `Papers.arxiv_2411_03352.refined_bohr_rogosinski_le_one`, `Papers.arxiv_2411_03352.exists_refined_bohr_rogosinski_gt_one`) |
| Sec. 3, Theorem 3.8 | Sharp refined Bohr-type inequality with $g'(0) = b_1 = 0$ | `Papers.arxiv_2411_03352.ZeroFirstCoeffBohr` (`Papers.arxiv_2411_03352.zeroFirstCoeffRefinedRadius`, `Papers.arxiv_2411_03352.zero_first_coeff_refined_bohr_le_one`, `Papers.arxiv_2411_03352.exists_zero_first_coeff_refined_bohr_gt_one`) |
| Sec. 3, Corollary 3.3 | Limiting sense-preserving case ($K \to \infty$) with $g'(0) = 0$ | `Papers.arxiv_2411_03352.ZeroFirstCoeffBohr` (`Papers.arxiv_2411_03352.sensePreservingZeroFirstCoeffRadius`, `Papers.arxiv_2411_03352.sensePreservingZeroFirstCoeffRadius_mem_Ioo_approx`, `Papers.arxiv_2411_03352.sense_preserving_zero_first_coeff_refined_bohr_le_one`, `Papers.arxiv_2411_03352.exists_sense_preserving_zero_first_coeff_refined_bohr_gt_one`) |
| Sec. 3, Theorem 3.9 | Sharp version of Theorem F ($g'(0) = b_1 = 0$) | `Papers.arxiv_2411_03352.ZeroFirstCoeffBohr` (`Papers.arxiv_2411_03352.sharpTheoremFEq`, `Papers.arxiv_2411_03352.sharpTheoremFRadius`, `Papers.arxiv_2411_03352.sharpTheoremFRadius_one`, `Papers.arxiv_2411_03352.sharp_theorem_F_le_supNorm`, `Papers.arxiv_2411_03352.exists_sharp_theorem_F_gt_supNorm`) |
| Formalization notes & disproofs | Counterexamples and sharpened area bounds | `Papers.arxiv_2411_03352.Counterexamples` (`Papers.arxiv_2411_03352.counterexample_theorem_T1_unnormalized`, `Papers.arxiv_2411_03352.counterexample_theorem_T3_unnormalized`, `Papers.arxiv_2411_03352.not_sharp_area_coeff_T1`, `Papers.arxiv_2411_03352.not_sharp_area_coeff_T3`, `Papers.arxiv_2411_03352.counterexample_paper_h4_re_gt_one`, `Papers.arxiv_2411_03352.counterexample_theorem_T4_eval_point`) |

## Build Verification

From the repository root:

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2411_03352'
```
