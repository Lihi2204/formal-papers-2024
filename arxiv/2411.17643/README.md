# Formalization of `arXiv:2411.17643`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical foundations, algebraic proofs, elliptic-curve
cryptography constructions, and security-metric properties in:

> Yehia Lalili, Toufik Bouden, Morad Grimes, and Abderrazek Lachouri,
> *A robust image encryption scheme based on new 4-D hyperchaotic system and elliptic curve*,
> `arXiv:2411.17643v1` (posted to arXiv in 2024; manuscript header: *2023 4th International
> Conference on Technological Advances in Electrical Engineering (ICTAEE)*, University of 20 August
> 1955, Skikda, Algeria).

## Source & Attribution

- **Title**: *A robust image encryption scheme based on new 4-D hyperchaotic system and elliptic curve*
- **Author(s)**: Yehia Lalili, Toufik Bouden, Morad Grimes, Abderrazek Lachouri
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2411.17643 (`arXiv:2411.17643v1`, posted to arXiv in November 2024; `main.tex` carries the conference header of the 2023 4th International Conference on Technological Advances in Electrical Engineering (ICTAEE), University of 20 August 1955, Skikda, Algeria)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all analytical and algebraic definitions, statements, and proofs in
`main.tex` (`arXiv:2411.17643v1`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry` and zero megatheorem axioms:

- **4-D hyperchaotic system (Sections 2.1, 2.3, 4.1; Eqs. (1)–(3), (5)–(8), Table 1):**
  Autonomous vector field on `EuclideanSpace ℝ (Fin 4)`, the Section 2.3 proof of non-existence
  of equilibrium points for positive parameters (with sharpness converses at `b = 0` and `m = 0`),
  exact `ℤ/2ℤ` equivariance `(x, y, z, w) ↦ (-x, -y, z, -w)`, Fréchet differentiability and
  `C^∞` smoothness, constant divergence `c - a` (`-7.5 < 0` for Eq. (2), confirming uniform
  volume contraction), local existence (Picard–Lindelöf), trajectory uniqueness (Grönwall),
  non-constancy of solutions, and the `10⁻¹⁵` initial-state perturbation of Section 4.1.
- **Elliptic-curve cryptography (Section 2.5, Table 1; Eqs. (9)–(16)):**
  Short Weierstrass curves `y² = x³ + a x + b` on Mathlib's `WeierstrassCurve` /
  `WeierstrassCurve.Affine.Point` group law, discriminant and nonsingularity criterion
  `4a³ + 27b² ≠ 0` over fields of characteristic `≠ 2`, ECC ElGamal encryption and decryption
  correctness (bridged directly to `CslibFrontier.Crypto.Computational.ElGamal`), explicit affine
  chord-and-tangent addition/doubling formulas, and kernel-verified instantiation on Table 1's
  curve `E_{123457}(5376, 2438)` — including primality of `123457`, nonsingularity,
  `36548 • G = P_B`, `23412 • G`, `23412 • P_B`, and exact additive order
  `addOrderOf paperG = 30847`.
- **Security metrics & confusion–diffusion structure (Sections 3, 4.3–4.5; Eqs. (17)–(23)):**
  Empirical mean, variance, covariance, and Pearson correlation coefficient (bridged to Mathlib
  `ProbabilityTheory.variance` / `ProbabilityTheory.covariance` under
  `Cslib.Probability.PMF.uniformOfFintype`), Cauchy–Schwarz bound `|r_{x,y}| ≤ 1`, affine
  invariance, equality characterization, NPCR and UACI range and coupling inequalities
  (`NPCR / 255 ≤ UACI ≤ NPCR`), single-pixel perturbation formulas (Eq. (23)), exact uniform-random
  ideal expectations (`E[NPCR] = 6375 / 64 = 99.609375%`, `E[UACI] = 6425 / 192 ≈ 33.46354%`),
  histogram invariance of pixel-permutation confusion, and end-to-end lossless two-stage
  confusion–diffusion decryption instantiated on Table 1's curve `E_{123457}(5376, 2438)`.

**Out-of-scope empirical components:** Numerical Wolf-algorithm Lyapunov exponent estimates
(Eq. (4), `main.tex:123–125`), MATLAB Peppers image experiments (Section 4, Tables 2–3,
Figs. 1–9), and the flowchart figures (`figure4.png`, `figure5.png`, which are not present in
the staged TeX source) are empirical/visual components rather than proved theorems and are
documented here rather than modeled by fiat.

## Modules

| Module | Source sections | Key declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2411_17643.HyperchaoticSystem` | §§2.1, 2.3, 4.1 (Eqs. (1)–(3), (5)–(8), Table 1) | `hyperchaoticField`, `no_equilibrium_of_ne_zero`, `no_equilibrium`, `no_equilibrium_paper`, `isEquilibrium_of_b_eq_zero`, `exists_equilibrium_of_m_eq_zero`, `hyperchaoticField_comp_sym`, `hasFDerivAt_hyperchaoticField`, `contDiff_hyperchaoticField`, `trace_hyperchaoticJacobian`, `trace_hyperchaoticJacobian_paper`, `exists_local_solution`, `solution_eq_of_eq_at`, `not_const_of_isSolution` |
| `Papers.arxiv_2411_17643.EllipticCurveCrypto` | §2.5, Table 1 (Eqs. (9)–(16)) | `shortWeierstrassCurve`, `shortWeierstrass_isElliptic_iff`, `shortWeierstrassZMod_isElliptic_iff`, `eccEncrypt`, `eccDecrypt`, `eccDecrypt_eccEncrypt`, `elGamalDecrypt_elGamalEncrypt_paper`, `point_add_eq_formula`, `point_double_eq_formula`, `paperCurve_isElliptic`, `paperKeyRelation`, `paperC1_eq`, `paperSharedSecret_eq`, `paperG_addOrderOf`, `paper_eccDecrypt_eccEncrypt` |
| `Papers.arxiv_2411_17643.SecurityMetrics` | §§3, 4.3–4.5 (Eqs. (17)–(23)) | `sampleMean_eq_integral`, `sampleCov_eq_covariance`, `sampleVar_eq_variance`, `abs_pearsonCorr_le_one`, `pearsonCorr_affine_left`, `abs_pearsonCorr_eq_one_iff`, `npcrLiteral_eq_zero`, `npcrLiteral_refutes_distinct_nonzero`, `npcr_le_hundred`, `uaci_le_hundred`, `npcr_div_255_le_uaci`, `uaci_le_npcr`, `npcr_perturbPixel`, `uaci_perturbPixel_succ`, `expected_npcr_uniform`, `expected_uaci_uniform`, `pixelHistogram_confuseImage`, `twoStageDecrypt_twoStageEncrypt`, `paperTwoStage_roundtrip_witness` |
| `Papers.arxiv_2411_17643` | Umbrella re-export | Re-exports all three modules above |

## Formalization Notes

1. **Printed piecewise indicator in Eq. (22) (`main.tex:308–312`, `arXiv:2411.17643`):**
   Both branches of `D_{R,G,B}(i, j)` in Eq. (22) are printed as `0` (for both
   `C₂(i, j) = C₁(i, j)` and `C₂(i, j) ≠ C₁(i, j)`), which makes the literal `NPCR` formula
   identically `0` for every pair of images (`Papers.arxiv_2411_17643.npcrLiteral_eq_zero`,
   witnessed on distinct `256 × 256` channels by
   `Papers.arxiv_2411_17643.npcrLiteral_refutes_distinct_nonzero`), conflicting with the prose
   definition ("how many pixels are different", `main.tex:276`) and Table 3 (`main.tex:341`).
   We formalize the standard repaired `0`/`1` indicator as `Papers.arxiv_2411_17643.pixelDiff`
   and `Papers.arxiv_2411_17643.npcr`.

2. **Vertical-line edge cases in Eq. (16) (`main.tex:179–183`, `arXiv:2411.17643`):**
   The printed slope formula distinguishes only `P ≠ Q` and `P = Q`, omitting the two cases in
   which the chord or tangent is vertical and the sum is the point at infinity `O` rather than an
   affine point: opposite affine points `Q = -P` (`X_P = X_Q, Y_Q = -Y_P`, formalized in
   `Papers.arxiv_2411_17643.point_add_neg_eq_zero`) and affine 2-torsion points (`Y_P = 0`,
   formalized in `Papers.arxiv_2411_17643.point_double_of_Y_eq_zero`). Both edge cases occur on
   Table 1's own curve `E_{123457}(5376, 2438)` and are witnessed by
   `Papers.arxiv_2411_17643.paperG_ne_neg_and_add_eq_zero` and
   `Papers.arxiv_2411_17643.paperTwoTorsion_ne_zero_and_add_self`. The explicit affine formulas
   `point_add_eq_formula` and `point_double_eq_formula` state the exact non-vertical side
   conditions `X_P ≠ X_Q` and `Y_P ≠ 0` (with `char F ≠ 2`).

3. **Characteristic `≠ 2` in Eq. (10) (`main.tex:152–155`, `arXiv:2411.17643`):**
   Over `ZMod 2`, the short Weierstrass discriminant `Δ = -16(4a³ + 27b²)` vanishes identically
   even when `4a³ + 27b² ≢ 0 (mod 2)`
   (`Papers.arxiv_2411_17643.not_isElliptic_shortWeierstrassZMod_two`,
   `Papers.arxiv_2411_17643.disc_expr_mod_two_witness`). Requiring `p ≠ 2` (consistent with
   "$p$ is a large prime number", `main.tex:152`) yields the exact equivalence
   `Papers.arxiv_2411_17643.shortWeierstrassZMod_isElliptic_iff`.
