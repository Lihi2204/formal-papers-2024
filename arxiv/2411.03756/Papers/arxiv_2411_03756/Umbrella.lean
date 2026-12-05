module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ningxin Zhang, "Characteristic Polynomials
   of Deformations of Coxeter Arrangements Via Levels of Regions", arXiv:2411.03756,
   https://arxiv.org/abs/2411.03756, DOI: https://doi.org/10.1007/s00454-026-00826-w. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03756.Applications
public import Papers.arxiv_2411_03756.Background
public import Papers.arxiv_2411_03756.MCatalanBijection
public import Papers.arxiv_2411_03756.MCatalanEnumeration
public import Papers.arxiv_2411_03756.MCatalanLevels
public import Papers.arxiv_2411_03756.TypeA
public import Papers.arxiv_2411_03756.TypeB
public import Papers.arxiv_2411_03756.TypeBExamples

/-!
# Characteristic Polynomials of Deformations of Coxeter Arrangements Via Levels of Regions

Top-level module re-exporting the formalization of Ningxin Zhang, *Characteristic Polynomials of
Deformations of Coxeter Arrangements Via Levels of Regions* (`arXiv:2411.03756`,
DOI `10.1007/s00454-026-00826-w`):
- `Papers.arxiv_2411_03756.Background`: binomial polynomials in `ℚ[X]`, rational characteristic
  polynomials, Section 2 hyperplane arrangement results (deletion–restriction, Athanasiadis's
  finite-field theorem, Zaslavsky's theorem, parallel-addition region-level recurrence), and the
  planar region-level benchmark (Example 2.6, including individual region-level counts).
- `Papers.arxiv_2411_03756.TypeA`: type $A_{n-1}$ Coxeter arrangements and non-degenerate
  deformations, coordinate-omission restriction stability (Lemma 3.1), the main level-count
  expansion for characteristic polynomials (Theorem 1.1), Zaslavsky consistency at $t = -1$
  (Remark 1.2), and the three-dimensional example with region-level counts (Example 1.3).
- `Papers.arxiv_2411_03756.TypeB`: type $B_n$ Coxeter arrangements and non-degenerate
  deformations, case-by-case restriction stability across coordinate, difference, and sum
  hyperplanes (Lemma 3.2), and the shifted half-argument binomial expansion (Theorem 1.4).
- `Papers.arxiv_2411_03756.TypeBExamples`: Zaslavsky consistency at $t = -1$ (Remark 1.5) and
  the two-dimensional type $B_2$ example with characteristic polynomial and region-level counts
  (Example 1.6).
- `Papers.arxiv_2411_03756.Applications`: shift-set deformations $\bar{\mathcal{A}}_n$,
  Catalan-type arrangements $\mathcal{C}_{n,A}$, semiorder-type arrangements $\mathcal{C}^*_{n,A}$,
  $m$-Catalan arrangements $\mathcal{C}_{n,[m]}$, and Theorem 3.3.
- `Papers.arxiv_2411_03756.MCatalanEnumeration`: generating-series and Lagrange–Bürmann
  enumeration of $m$-subdiagonal monotone sequences by diagonal hit count.
- `Papers.arxiv_2411_03756.MCatalanBijection`: $S_n$ Weyl-chamber symmetry of
  $\mathcal{C}_{n,[m]}$ and bijection between fundamental-chamber regions and $m$-subdiagonal
  monotone sequences.
- `Papers.arxiv_2411_03756.MCatalanLevels`: exact region-level identification via recession
  cones, unconditional proof of Theorem 3.4 (`regionLevelCount_mCatalanArrangement`), and the
  explicit characteristic polynomial of $\mathcal{C}_{n,[m]}$ (`charPolyRat_mCatalanArrangement`).
-/

public section

namespace Papers.arxiv_2411_03756

end Papers.arxiv_2411_03756
