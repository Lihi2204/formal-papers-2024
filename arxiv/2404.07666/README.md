# Formalization of `arXiv:2404.07666`: On the elliptic harmonic mappings and sense-preserving harmonic mappings

## Source & Attribution

- **Title**: *On the elliptic harmonic mappings and sense-preserving harmonic mappings*
- **Author(s)**: Ming-Sheng Liu, Hao XU
- **Copyright**: Copyright © 2024 Ming-Sheng Liu, Hao XU (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.07666 (`arXiv:2404.07666`); DOI: https://doi.org/10.1007/s00605-024-02019-0; Monatshefte für Mathematik
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All modules compile in Lean 4 (`v4.36.0`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external `megatheorem` axioms, with every declaration isolated inside `namespace Papers.arxiv_2404_07666`.

- **Formalized in full**: Definition 1.2 for harmonic mappings (`IsEllipticHarmonicOn` and `IsQuasiregularHarmonicOn`), Lemmas E–H, Theorems A–D, Theorems 1–4, Corollaries 1–5, Theorems 7–9, the Remark after Theorem 8, all sharpness theorems via the extremals `landauBoundedStretchExtremal` ($f_1$), `ellipticCoeffExtremal` ($f_n$), and `classicalLandauExtremal` ($f_0$), and Conjecture 1 (`QuasiregularCoeffConjecture`) as an open `Prop` together with its extremal equality verification on `quasiregularCoeffExtremal` ($F_n$).
- **Formally refuted key results (Case 2)**:
  - For **Theorem 5** (Section 2), the sharpness claim ("The radius $\rho_0$ is sharp with the extremal function $f_0$") is constructively refuted **even as a supremum (without relying on $f_0$)** for every $M \ge 8/5$ under all standing and local hypotheses (`not_sharp_classicalLandauRadius_of_ge_eight_fifths`, `not_sharp_classicalLandauRadius_sensePreserving_bounded_h`, with explicit strictly larger disk $\mathbb{D}_{3/10}$ at $M = 2$), alongside the extremal and proof-convexity counterexamples (`not_isSensePreservingOn_classicalLandauExtremal`, `not_convex_image_ball_sensePreserving_bounded_h`), standing-hypothesis witness, and verified univalence theorems (`M \ge 8/5` on $\mathbb{D}_{\rho_0}$ and strictly larger disks, and all $M > 1$ on $\mathbb{D}_{\rho_0} \cap h^{-1}(\mathbb{D}_{R_0})$ and $\mathbb{D}_{\rho_0^2}$).
  - For **Theorem 6** (Section 2), the univalence claim on $\mathbb{D}_{1/\Lambda}$ is directly refuted under all standing and local hypotheses (`exists_not_injOn_sensePreserving_bounded_deriv_h`, `not_sensePreserving_bounded_deriv_h_landau`), alongside verified repairs ($\Lambda \ge 9/5$ on $\mathbb{D}_{1/\Lambda}$, and all $\Lambda > 1$ on $\mathbb{D}_{1/(2\Lambda)}$) and standing-hypothesis non-vacuity witness.
  - No downstream theorems in the paper depend on Theorem 5 or Theorem 6.

## Refuted Key Results

- **Theorem 5 (Section 2, `main.tex:625-627, 879-905`, `arXiv:2404.07666`)**: sharpness of $\rho_0$ is constructively refuted even as a supremum (without referencing $f_0$) by `Papers.arxiv_2404_07666.not_sharp_classicalLandauRadius_of_ge_eight_fifths` and `Papers.arxiv_2404_07666.not_sharp_classicalLandauRadius_sensePreserving_bounded_h` (via `Papers.arxiv_2404_07666.sensePreserving_bounded_h_injOn_exists_gt_of_ge_eight_fifths` for all $M \ge 8/5$ and explicit witness $r = 3/10 > 2 - \sqrt{3} = \rho_0(2)$ at $M = 2$ in `Papers.arxiv_2404_07666.sensePreserving_bounded_h_injOn_three_tenths_at_two`, `Papers.arxiv_2404_07666.classicalLandauRadius_two_lt_three_tenths`), alongside `Papers.arxiv_2404_07666.not_isSensePreservingOn_classicalLandauExtremal` ($f_0'(\rho_0) = 0$) and `Papers.arxiv_2404_07666.not_convex_image_ball_sensePreserving_bounded_h` ($h(\mathbb{D}_{\rho_0})$ fails real convexity at $M = 190/189$), with standing-hypothesis witness `Papers.arxiv_2404_07666.exists_sensePreserving_bounded_h_witness` and verified univalence theorems `Papers.arxiv_2404_07666.sensePreserving_bounded_h_injOn_ge_eight_fifths` ($M \ge 8/5$ on $\mathbb{D}_{\rho_0}$), `Papers.arxiv_2404_07666.sensePreserving_bounded_h_injOn_preimage_ball` ($M > 1$ on $\mathbb{D}_{\rho_0} \cap h^{-1}(\mathbb{D}_{R_0})$), and `Papers.arxiv_2404_07666.sensePreserving_bounded_h_injOn_sq_radius` ($M > 1$ on $\mathbb{D}_{\rho_0^2}$); logged in [Formalization Notes](#formalization-notes).
- **Theorem 6 (Section 2, `main.tex:629-631, 907-920`, `arXiv:2404.07666`)**: refuted by `Papers.arxiv_2404_07666.not_sensePreserving_bounded_deriv_h_landau`, `Papers.arxiv_2404_07666.exists_not_injOn_sensePreserving_bounded_deriv_h` ($\Lambda = e^{1/25}$ sense-preserving counterexample failing injectivity on $\mathbb{D}_{1/\Lambda}$), and `Papers.arxiv_2404_07666.not_isSensePreservingOn_landauBoundedStretchExtremal` ($f_1'(1/\Lambda) = 0$), with standing-hypothesis witness `Papers.arxiv_2404_07666.exists_sensePreserving_bounded_deriv_h_witness` and verified repairs `Papers.arxiv_2404_07666.sensePreserving_bounded_deriv_h_injOn_ge_nine_fifths` ($\Lambda \ge 9/5$ full disk) and `Papers.arxiv_2404_07666.sensePreserving_bounded_deriv_h_injOn_half_inv` ($\Lambda > 1$ halved disk $\mathbb{D}_{1/(2\Lambda)}$); logged in [Formalization Notes](#formalization-notes).

Downstream results not formalized (depend on refuted Theorems 5–6): None (all remaining theorems, corollaries, lemmas, and remarks in `main.tex` are logically independent of Theorems 5 and 6 and are formalized in full).

## Module Inventory

Root module: `Papers/arxiv_2404_07666.lean` (`Papers.arxiv_2404_07666`).

| Module | Source Items Covered |
| :--- | :--- |
| `Classes.lean` | Definition 1.2 (`IsEllipticHarmonicOn`, `IsQuasiregularHarmonicOn`), Landau radii & coefficient bounds, extremal mappings $f_1, f_n, F_n$ |
| `KeyLemmas.lean` | Lemmas E, F, G, H (`main.tex:685-720`) |
| `ParsevalBounds.lean` | Power-series coefficient extraction, Parseval–Bessel circle identities, and Cauchy–Schwarz radial derivative tail bounds |
| `BoundedStretchLandau.lean` | Theorem A (`main.tex:369-381`, $\Lambda_f \le 1$ and $\Lambda_f < \Lambda$ with sharpness) |
| `EllipticLandau.lean` | Theorems 1–2, Corollaries 1–2, Table 1–2 dominance inequalities, and $K=1, K'=0$ sharpness |
| `AlluKumarComparison.lean` | Theorems C and D (`main.tex:405-422`, `[AK2022, Theorems 2.5, 2.7]`) |
| `CoefficientEstimates.lean` | Theorem 3, Corollaries 3–5, sharpness via $f_n$, Conjecture 1 (`QuasiregularCoeffConjecture`) + $F_n$ equality |
| `SensePreservingStretchLandau.lean` | Theorem 4 (proved for all $\lambda \ge 1$) and joint non-vacuity witnesses |
| `SensePreservingBoundedRadiusLandau.lean` | Theorem 5 extremal-free sharpness refutation for all $M \ge 8/5$ (and explicit $r = 3/10$ at $M = 2$), convexity counterexample at $M = 190/189$, preimage-ball & $\mathbb{D}_{\rho_0^2}$ univalence ($M > 1$), and full-disk univalence ($M \ge 8/5$) |
| `SensePreservingBoundedDerivLandau.lean` | Theorem 6 refutation via $\Lambda = e^{1/25}$, extremal non-sense-preservation, $\Lambda \ge 9/5$ repair, and $\mathbb{D}_{1/(2\Lambda)}$ repair |
| `QuasiregularBoundedLandau.lean` | Theorem 7 for $K$-quasiregular harmonic mappings with $\|h\| \le M$ |
| `DerivDiffLandau.lean` | Theorem 8 + $f_0$ sharpness, Remark (`main.tex:660-664`), Theorem B (`[LLL2020, Theorem 3.5]`) + $f_0$ sharpness |
| `RadialStretchLandau.lean` | Theorem 9 + $f_1$ / $\mathrm{id}$ sharpness |

## Canonical Shared Foundations Reused

- `PaperLib.Analysis.HarmonicMapping.Basic`: `maxDirectionalStretch`, `minDirectionalStretch`, `complexJacobian`, `planarWirtingerDeriv`, `planarWirtingerDerivBar`, `IsSensePreservingOn`, `IsSchlichtDisk`.
- `PaperLib.Analysis.HarmonicMapping.BoundaryDisc`: `ball_subset_image_ball_of_continuousOn_of_injOn`, `exists_open_connected_preimage_ball_of_continuousOn_of_injOn`.
- `PaperLib.Analysis.HarmonicMapping.Bloch`: `classicalLandauRadius`, `classicalLandauSchlichtRadius`, `classicalLandauExtremal`.
- `PaperLib.Analysis.Complex.PositiveRealPart`: `IsNormalizedCaratheodory`, `cayleySchwarzMap_spec`.
- `TauCeti.Analysis.Calculus.Deriv.InjOn`, `TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative`, `TauCeti.Analysis.Complex.Conformal.Inverse.Function`, `TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain`.

## Formalization Notes

This section records mathematical discrepancies, proof gaps, and minor typographical notes found during the Lean 4 formalization of M.-S. Liu and H. Xu, *On the elliptic harmonic mappings and sense-preserving harmonic mappings* (`main.tex`, `arXiv:2404.07666`).

### 1. Refuted Key Claims (Case 2)

### 1.1 Theorem 5 (Section 2, `main.tex:625-627`, proof Section 4.6, `main.tex:879-905`)

- **Statement discrepancy**: Theorem 5 asserts that every sense-preserving harmonic mapping $f = h + \overline{g}$ on $\mathbb{D}$ with $f(0) = f_z(0) - 1 = f_{\overline{z}}(0) = 0$ and $|h(z)| \le M$ ($M > 1$) is univalent on $\mathbb{D}_{\rho_0}$ ($\rho_0 = 1 / (M + \sqrt{M^2 - 1})$), and that $\rho_0$ is sharp with extremal $f_0(z) = M z \frac{1 - M z}{M - z}$.
  1. **Sharpness of $\rho_0$ fails constructively even as a supremum**: Under the paper's definition of sense-preserving (`main.tex:336`, $J_f > 0$ everywhere on $\mathbb{D}$), $|h'(z)| > |g'(z)| \ge 0$ forces $h'(z) \neq 0$ throughout $\mathbb{D}$. Not only does the classical extremal $f_0$ fail sense-preservation at $\rho_0 \in \mathbb{D}$ (`Papers.arxiv_2404_07666.not_isSensePreservingOn_classicalLandauExtremal`), but for every $M \ge 8/5$ there exists a strictly larger radius $r > \rho_0(M)$ on which **every** sense-preserving mapping satisfying all standing and local hypotheses of Theorem 5 is univalent (`Papers.arxiv_2404_07666.sensePreserving_bounded_h_injOn_exists_gt_of_ge_eight_fifths`). In particular, at $M = 2$, every such mapping is univalent on $\mathbb{D}_{3/10}$ while $\rho_0(2) = 2 - \sqrt{3} < 3/10$ (`Papers.arxiv_2404_07666.sensePreserving_bounded_h_injOn_three_tenths_at_two`, `Papers.arxiv_2404_07666.classicalLandauRadius_two_lt_three_tenths`). This directly refutes the sharpness assertion without referencing $f_0$ (`Papers.arxiv_2404_07666.not_sharp_classicalLandauRadius_of_ge_eight_fifths`, `Papers.arxiv_2404_07666.not_sharp_classicalLandauRadius_sensePreserving_bounded_h`), alongside the standing-hypothesis non-vacuity witness `Papers.arxiv_2404_07666.exists_sensePreserving_bounded_h_witness`.
  2. **Proof convexity gap (`main.tex:892-898`)**: In the printed proof, Schwarz's lemma is invoked to assert $F(\mathbb{D}_{\rho_0}) \subset \mathbb{D}$ (despite only $|F(z)| = |h(z)| \le M$ with $M > 1$), and $g = f \circ F^{-1}$ is integrated along line segments $\overline{\zeta_1, \zeta_2}$ inside $\Delta = F(\mathbb{D}_{\rho_0}) = h(\mathbb{D}_{\rho_0})$ without establishing that $\Delta$ is convex. In fact, $h(\mathbb{D}_{\rho_0})$ need not be convex: at $M = 190/189$, the rational map $h(z) = (z - \frac{9}{10} z^2) / (1 - \frac{89}{100} z)$ satisfies all hypotheses ($|h(z)| \le M$ and $h'(z) \neq 0$ on $\mathbb{D}$), yet $h(\mathbb{D}_{\rho_0})$ is not real-convex (`Papers.arxiv_2404_07666.not_convex_image_ball_sensePreserving_bounded_h`). (By contrast, `[CG2011, Theorem 2]` restricts to the convex disk $\mathbb{D}_{R_0} \subset h(\mathbb{D}_{\rho_0})$.)
- **Verified univalence results (`SensePreservingBoundedRadiusLandau.lean`)**:
  - For all $M > 1$, $f$ is univalent on the preimage subdomain $\mathbb{D}_{\rho_0} \cap h^{-1}(\mathbb{D}_{R_0})$ and covers the schlicht disk $\mathbb{D}_{(1 - \rho_0) R_0}$ (`Papers.arxiv_2404_07666.sensePreserving_bounded_h_injOn_preimage_ball`), and in particular is univalent on the full disk $\mathbb{D}_{\rho_0^2}$ (`Papers.arxiv_2404_07666.sensePreserving_bounded_h_injOn_sq_radius`).
  - For all $M \ge 8/5$, $f$ is univalent on the full disk $\mathbb{D}_{\rho_0}$ (`Papers.arxiv_2404_07666.sensePreserving_bounded_h_injOn_ge_eight_fifths`) and in fact on a strictly larger disk $\mathbb{D}_r$ with $r > \rho_0$ (`Papers.arxiv_2404_07666.sensePreserving_bounded_h_injOn_exists_gt_of_ge_eight_fifths`).
  - Whether full-disk univalence on $\mathbb{D}_{\rho_0}$ holds in the remaining interval $1 < M < 8/5$ is not established by the printed proof in `main.tex:879-898` (where convexity and local derivative-argument bounds such as Noshiro–Warschawski fail); unlike Theorem 6, no univalence counterexample on $\mathbb{D}_{\rho_0}$ is known for Theorem 5, and full-disk univalence on $1 < M < 8/5$ is neither proved nor refuted here.

### 1.2 Theorem 6 (Section 2, `main.tex:629-631`, proof Section 4.7, `main.tex:907-920`)

- **Statement discrepancy**: Theorem 6 asserts that every sense-preserving harmonic mapping $f = h + \overline{g}$ on $\mathbb{D}$ with $f(0) = f_z(0) - 1 = f_{\overline{z}}(0) = 0$ and $|h'(z)| < \Lambda$ ($\Lambda > 1$) is univalent on $\mathbb{D}_{r_6}$ ($r_6 = 1/\Lambda$), and that $r_6$ is sharp with extremal $f_1(z) = \int_0^z \Lambda \frac{1 - \Lambda w}{\Lambda - w}\,dw$.
  1. Univalence on $\mathbb{D}_{1/\Lambda}$ fails for $\Lambda$ close to $1$: taking $a = 1/25$, $\Lambda = e^{1/25}$, $h'(z) = \Lambda \exp(-a \frac{1 + z}{1 - z})$, $g'(z) = z h'(z)$ with $h(0) = g(0) = 0$ defines a sense-preserving harmonic mapping on $\mathbb{D}$ satisfying every hypothesis of Theorem 6 ($|h'(z)| < \Lambda$, $|g'(z)| < |h'(z)|$ everywhere on $\mathbb{D}$), yet there exist $z_1 \neq z_2 \in \mathbb{D}_{1/\Lambda}$ with $f(z_1) = f(z_2)$ (`Papers.arxiv_2404_07666.exists_not_injOn_sensePreserving_bounded_deriv_h`, `Papers.arxiv_2404_07666.not_sensePreserving_bounded_deriv_h_landau`, with standing-hypothesis non-vacuity witness `Papers.arxiv_2404_07666.exists_sensePreserving_bounded_deriv_h_witness`).
  2. The stated extremal $f_1$ has $f_1'(1/\Lambda) = 0$ with $1/\Lambda \in \mathbb{D}$, so $f_1$ is not sense-preserving on $\mathbb{D}$ (`Papers.arxiv_2404_07666.not_isSensePreservingOn_landauBoundedStretchExtremal`), and the proof (`main.tex:919`) inherits the convexity gap from Theorem 5.
- **Verified repairs (`SensePreservingBoundedDerivLandau.lean`)**:
  - Univalence on $\mathbb{D}_{1/\Lambda}$ holds for all $\Lambda \ge 9/5$ (`Papers.arxiv_2404_07666.sensePreserving_bounded_deriv_h_injOn_ge_nine_fifths`).
  - Univalence on the halved disk $\mathbb{D}_{1/(2\Lambda)}$ holds unconditionally for all $\Lambda > 1$ (`Papers.arxiv_2404_07666.sensePreserving_bounded_deriv_h_injOn_half_inv`).

### 2. Proof Discrepancy with Verified True Theorem

### 2.1 Proof of Theorem 4 (Section 4.5, `main.tex:860-876`)

- **Proof note**: Theorem 4 itself (`main.tex:617-623`) holds for all $\lambda \ge 1$ and is formalized in full in `Papers.arxiv_2404_07666.sensePreserving_stretch_landau`. In the printed proof (`main.tex:860-876`), the rescaled function $P(z) = (\sqrt{2}+1) f(z/(\sqrt{2}+1))$ satisfies $\Lambda_P(z) \le (\sqrt{2}+1)\lambda$ and is univalent on $\mathbb{D}_{r_4'}$ ($r_4' = 1/((\sqrt{2}+1)\lambda)$), which directly implies univalence of $f$ only on $\mathbb{D}_{r_4'/(\sqrt{2}+1)}$ rather than $\mathbb{D}_{r_4'/2}$ (the printed calculation sets $r_4 = r_4'/2$ and $\sigma_4 = \sigma_4'/2$). Our formal proof establishes the stated radii $r_4 = 1/(2(\sqrt{2}+1)\lambda)$ and $\sigma_4$ directly via Schwarz's lemma on $g'/h'$ and Cayley–Schwarz Carathéodory bounds on $\log h'$.

### 3. Minor Typographical & Notation Notes

- **Section 1 (`main.tex:333, 343, 437`)**:
  - `main.tex:333` prints $J_f = |f_z|^2 - |f_z|^2 = |h'|^2 - |g'|^2$ (missing the conjugation bar on the second $f_{\overline{z}}$).
  - Definition 1.2 (`main.tex:343`) writes "of $\mathbb{D}$ onto $\mathbb{C}$" for "into $\mathbb{C}$".
  - `main.tex:437` includes Theorems 5 and 6 among affirmative answers to Problem 1.
- **Critical zeros of extremals $f_1, f_n$ (`main.tex:454, 488, 500, 511, 551, 568, 579, 590, 673`)**: The extremals $f_1$ (Theorem A, Theorem 1, Corollary 1, Theorem 2, Corollary 2, Theorem 9) and $f_n$ (Theorem 3, Corollaries 3–5) vanish at isolated critical points inside $\mathbb{D}$ ($z = 1/\Lambda$ and roots of $z^{n-1} = -1/\Lambda$), so $J_f \ge 0$ everywhere on $\mathbb{D}$ while $J_f > 0$ fails at those critical points. Accordingly, `IsEllipticHarmonicOn` and `IsQuasiregularHarmonicOn` (`Classes.lean`) require $0 \le J_f$ on $\mathbb{D}$ (matching $J_f \neq 0$ a.e. in Definition 1.2), strengthening the forward theorems and matching the paper's extremal sharpness claims.
- **Corollaries 1 & 2 (`main.tex:488, 511`)**: Print the extremal integrand numerator as $\Lambda z - 1$ rather than $1 - \Lambda z$, giving $-f_1$ (which also satisfies $\lambda_{-f_1}(0) = J_{-f_1}(0) = 1$ and achieves the same sharp radii).
- **Table 2 and Proof of Corollary 2 (`main.tex:519, 803, 807`)**: Print $\rho_3, R_3$ for the Theorem D benchmark radii $\rho_2, R_2$.
- **Proof of Theorem 3 (`main.tex:811`)**: Prints strict $\lambda_f(z) < \Lambda$, whereas Theorem 3 (`main.tex:536`) assumes $\lambda_f(z) \le \Lambda$; the formal proof uses only $\lambda_f(z) \le \Lambda$.
- **Theorem 7 (`main.tex:634, 636, 961`) and Proof of Theorem 4 (`main.tex:869`)**: Theorem 7 calls the schlicht-disk radius $R_7$ in prose (`main.tex:634`) and $\sigma_7$ in the display (`main.tex:636`); `main.tex:869, 961` write $F(\mathbb{D}_{r_4'})$, $F(\mathbb{D}_{r_7'})$ for $P(\mathbb{D}_{r_4'})$, $P(\mathbb{D}_{r_7'})$.
- **Proof of Theorem 8 (`main.tex:1024`)**: Prints $0 \le r < 1$ on the side condition for the $|z|$-bound in $f_0$.
