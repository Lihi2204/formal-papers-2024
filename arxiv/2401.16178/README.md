# Bézier Curves and the Takagi Function (`arXiv:2401.16178v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Lenka Ptáčková and Franco Vivaldi, *Bézier curves and the Takagi function*, *Bulletin des Sciences Mathématiques* (2024), `arXiv:2401.16178v2`, DOI: `10.1016/j.bulsci.2024.103543`.

## Overview & Verification Scope

This formalization covers all definitions, lemmas, propositions, theorems, and corollaries in `Takagi_bulsci_final.tex` (Sections 2–4, up to `\end{document}`), verified with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2**: Contraction mappings, the Banach fixed-point theorem (Theorem 2.1), finite hyperbolic iterated function systems, Hutchinson's contraction theorem on nonempty compact sets (Theorem 2.2), and Hata's / Barnsley's binary connectedness dichotomy (Theorem 3.1), built on `PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson` and `PaperLib.Dynamics.IteratedFunctionSystem.Connectedness`.
- **Section 3**: Bernstein basis polynomials, the recursive de Casteljau algorithm, left and right subdivision control points and matrices $\mathbf{L}(t)$ and $\mathbf{R}(t)$, the four homogeneous block forms I–IV and their anti-diagonal/transposition equivalences, the Schaefer–Goldman basis-change conjugacy, simultaneous upper-triangularization of $\mathbf{L}(t)$ and $\mathbf{R}(t)$ via the Pascal eigenvector matrix $\mathbf{S}$ (Lemma 3.2), double-sum identities (unnumbered Corollary following Lemma 3.2, with a compiling counterexample and sharp two-index repair recorded under `## Formalization Notes`), the simultaneous upper-triangularization joint spectral radius formula (Lemma 3.1, built on `PaperLib.Analysis.Matrix.JointSpectralRadius`), and uniqueness and connectedness of the de Casteljau IFS attractor on $|t| < 1 \wedge |1 - t| < 1$ (Theorem 3.2).
- **Section 4**: The Takagi function $\mathrm{T}(x)$ and graph $\mathcal{T}$, canonical binary coding $\pi : \Omega \to [0, 1]$, prefix reversal, the dyadic Takagi increment formula (Lemma 4.3), the two-point complex de Casteljau IFS, symbolic orbit polynomials $Z_n^{(d)}(\beta)$ and increment polynomials $W_n^{(d)}(\beta)$ (Lemma 4.1), uniform coefficient bounds $|a_k^{(d)}| < 2^{k+1}$ and analytic limit series $Z^{(d)}(\beta)$ (Lemma 4.2), the tangent vector field $\mathbf{v}(\alpha) = 2\mathrm{i}\,\mathrm{T}(\alpha)$ (Lemma 4.4), anisotropic scaling $\mathrm{g}(z, \beta)$, Hausdorff convergence $\lim_{\beta \to 0} \mathrm{d}_H(\mathcal{A}^*(\beta), \mathcal{T}) = 0$ via both the power-series remainder bound and the reverse-orbit / finite-approximant inclusion chain (Theorem 4.1), and the degree-$m$ first-component generalization.

## Formalization Notes

- **Unbound row index in the second identity of the unnumbered Corollary following Lemma 3.2**: In `Takagi_bulsci_final.tex` (lines 860–872, Section 3.2, `arXiv:2401.16178v2`), for $T^{(n)}_{i,j} = (\mathbf{S}^{-1}\mathbf{R}(t)\mathbf{S})_{i,j}$ and $n \ge 0$, $j = 0, \dots, n$, the second displayed identity is printed as
  $$T^{(n+1)}_{j+1,j+1} = (1 - t)\,T^{(n)}_{i,j} \qquad i = 0, \dots, n.$$
  Because $i$ does not appear on the left-hand side while $T^{(n)}_{i,j} = \hat T^{(n)}_{i,j} = \binom{n - i}{n - j} t^{j - i} (1 - t)^i$ depends on $i$ (vanishing for $i > j$ and equaling $(1 - t)^j$ for $i = j$, so that $(1 - t)\,T^{(n)}_{j,j} = (1 - t)^{j+1}$), the literal identity does not hold when $i \ne j$ (for instance at $n = 1$, $j = 1$, $i = 0$, and $t = 0$, where $T^{(2)}_{2,2} = 1 \ne 0 = (1 - 0)\,T^{(1)}_{0,1}$). This counterexample is formalized in `Papers.arxiv_2401_16178.erratum_cor_identities_counterexample`. Replacing the single-character typo $j+1$ with $i+1$ on the left-hand side yields the intended two-index identity $T^{(n+1)}_{i+1,j+1} = (1 - t)\,T^{(n)}_{i,j}$ for all $0 \le i, j \le n$ (accounting for the printed quantifier $i = 0, \dots, n$), formalized in `Papers.arxiv_2401_16178.bezierConjugateSum_succ_succ_succ` alongside its diagonal specialization $i = j$ in `Papers.arxiv_2401_16178.bezierConjugateSum_diag_succ` (`Papers/arxiv_2401_16178/DeCasteljau.lean`).

## Module Map

- [`Papers/arxiv_2401_16178/DeCasteljau.lean`](Papers/arxiv_2401_16178/DeCasteljau.lean): Bernstein basis polynomials, de Casteljau subdivision matrices, homogeneous block forms I–IV, Schaefer–Goldman conjugacy, Pascal eigenvector diagonalization and upper-triangularization (Lemma 3.2), and double-sum identities (unnumbered Corollary following Lemma 3.2, two-index repair, and counterexample).
- [`Papers/arxiv_2401_16178/BezierAttractor.lean`](Papers/arxiv_2401_16178/BezierAttractor.lean): Section 2 IFS bridges (Theorem 2.1, Theorem 2.2, Theorem 3.1), simultaneous upper-triangularization joint spectral radius (Lemma 3.1), type-IV matrices, fixed points, and global attractor uniqueness, invariance, and connectedness (Theorem 3.2) for both type-IV and Schaefer–Goldman representations.
- [`Papers/arxiv_2401_16178/TakagiFunction.lean`](Papers/arxiv_2401_16178/TakagiFunction.lean): Takagi function and curve, canonical binary coding, prefix reversal, dyadic Takagi increment (Lemma 4.3), two-point complex Bézier IFS, orbit polynomials (Lemma 4.1), coefficient bounds and limiting series (Lemma 4.2), and vector field derivative (Lemma 4.4).
- [`Papers/arxiv_2401_16178/TakagiLimit.lean`](Papers/arxiv_2401_16178/TakagiLimit.lean): Anisotropic scaling, scaled attractor $\mathcal{A}^*(\beta)$, symbolic attractor decomposition, Hausdorff convergence to the Takagi curve via both proofs (Theorem 4.1), and the higher-degree first-component generalization (bridging `degMFirstAttractor` to both $\{m z : z \in \mathcal{A}(\beta)\}$ and the first-coordinate projection of `bezierTypeIVPiAttractor`).

Supporting reusable library modules in `PaperLib/`:

- `PaperLib/Dynamics/IteratedFunctionSystem/Connectedness.lean`: Branch fixed-point inclusion, Hata's overlap-chain connectedness criterion, total disconnectedness under disjoint $1$-cells, and Barnsley's binary dichotomy.
- `PaperLib/Analysis/Matrix/JointSpectralRadius.lean`: Word matrix products, joint spectral radius of finite matrix families, and simultaneous upper-triangularization formula.
- `PaperLib/Analysis/Matrix/RotaStrangNorm.lean`: Rota–Strang adapted norm, complete space `Matrix.RotaStrangVec`, and affine IFS hyperbolicity.

## Source-to-Lean Correspondence

| Paper Reference (`Takagi_bulsci_final.tex`) | Lean Declaration (`Papers.arxiv_2401_16178.*`) |
| :--- | :--- |
| Theorem 2.1 (Banach fixed-point theorem, L309–313) | `banach_fixed_point_attractor` |
| Theorem 2.2 (Hutchinson's theorem, L336–353) | `hutchinson_contraction_attractor` |
| Section 3.1: de Casteljau recursion and subdivision matrices (L407–470) | `deCasteljauPoint`, `leftSubdivPoint`, `rightSubdivPoint`, `leftSubdivMat`, `rightSubdivMat` |
| Section 3.2: Homogeneous block forms I–IV & Schaefer–Goldman conjugacy (L497–545) | `homogBlockI`–`homogBlockIV`, `antiDiagMat`, `schaeferGoldmanMat`, `conj_leftSubdivMat_homogBlockII`, `conj_rightSubdivMat_homogBlockII` |
| Lemma 3.1 (Joint spectral radius, L602–607) | `familyJointSpectralRadius_pair_eq_max_single` |
| Lemma 3.2 (Pascal upper-triangularization, L629–642) | `pascalMat`, `pascalInvMat`, `pascalInvMat_mul_leftSubdivMat_mul_pascalMat`, `pascalInvMat_mul_rightSubdivMat_mul_pascalMat` |
| Corollary (unnumbered, after Lemma 3.2, L860–872) | `bezierConjugateSum_succ_succ_eq`, `bezierConjugateSum_succ_succ_succ`, `bezierConjugateSum_diag_succ` (see `## Formalization Notes` & `erratum_cor_identities_counterexample`) |
| Theorem 3.1 (Binary IFS connectedness dichotomy, L877–888) | `binary_ifs_connectedness_dichotomy` |
| Theorem 3.2 (Bézier IFS attractor uniqueness & connectedness, L911–970) | `bezierTypeIVHomogMat0`, `bezierTypeIVHomogMat1`, `familyJointSpectralRadius_bezierTypeIVLinMat`, `eq_bezierTypeIVPiAttractor_of_iUnion_image_eq`, `isConnected_bezierTypeIVAttractor`, `isRotaStrangRadius_schaeferGoldmanTransposeLinFamily`, `iUnion_image_schaeferGoldmanPiAttractor`, `eq_schaeferGoldmanPiAttractor_of_iUnion_image_eq`, `isConnected_schaeferGoldmanPiAttractor` |
| Section 4: Two-point complex Bézier IFS & anisotropic scaling (L1013–1036) | `linearBezierHomogMat`, `linearBezierMap`, `anisotropicScale`, `scaledBezierAttractor` |
| Section 4: Canonical binary coding & prefix reversal (L1079–1109) | `binVal`, `canonicalBinEquiv`, `revPrefix`, `binPrefixVal`, `binOnesCount`, `tendsto_binPrefixVal`, `tendsto_binVal_revPrefix_zero_iff` |
| Lemma 4.1 (Orbit polynomials recursion, L1112–1165) | `iteratedBezierHomogMat`, `iteratedBezierMap`, `iteratedBezierMap_eq`, `orbitPolyBeta_eq_tsum`, `orbitPolyBeta_succ` |
| Lemma 4.2 (Coefficient bounds & limit series, L1218–1231) | `tendsto_orbitCoeffSeq`, `abs_orbitCoeff_lt`, `tendsto_orbitPolyBeta` |
| Lemma 4.3 (Dyadic Takagi increment, L1263–1271) | `takagi_binPrefixVal_add_two_pow_inv` |
| Lemma 4.4 (Tangent vector field, L1291–1384) | `orbitCoeff_zero`, `orbitCoeff_one`, `coeffFn`, `bezierVectorField_eq` |
| Theorem 4.1 (Hausdorff convergence to the Takagi curve, L1417–1525) | `hausdorffDist_scaledBezierAttractor_takagiCurve_le`, `tendsto_hausdorffDist_scaledBezierAttractor_takagiCurve`, `revOrbitPrefixSet_subset_orbitApproxSet`, `orbitApproxSet_subset_twoPointBezierAttractor`, `closure_iUnion_orbitApproxSet_eq`, `norm_anisotropicScale_orbitPolyBeta_sub_le` |
| Section 4: Higher-degree first-component generalization (L1539–1604) | `degMOrbitVector_one_eq_iteratedDegMMap`, `degMOrbitVector_one_eq_mul_orbitPolyBeta`, `degMBezierVectorField_eq`, `isHyperbolicIFS_degMFirstMap`, `degMFirstAttractor`, `degMFirstAttractor_eq_mul_image`, `degMFirstAttractor_eq_fst_proj_bezierTypeIVPiAttractor`, `tendsto_hausdorffDist_degMFirstAttractor_takagiCurve` |

## Source & Attribution

- **Title**: *Bézier curves and the Takagi function*
- **Author(s)**: Lenka Ptáčková, Franco Vivaldi
- **Copyright**: Copyright © 2024 Lenka Ptáčková, Franco Vivaldi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.16178 (`arXiv:2401.16178v2`); DOI: https://doi.org/10.1016/j.bulsci.2024.103543; *Bulletin des Sciences Mathématiques* (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
