# Fractional Hardy's Inequality for Half-Spaces in the Heisenberg Group (`arXiv:2412.07439v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Rama Rawat** and **Haripada Roy**, *"Fractional Hardy's inequality for half-spaces in the Heisenberg group"* (`arXiv:2412.07439v2`, DOI: https://doi.org/10.1016/j.jmaa.2025.129674).

## Source & Attribution

- **Title**: *Fractional Hardy's inequality for half-spaces in the Heisenberg group*
- **Author(s)**: Rama Rawat, Haripada Roy
- **Copyright**: Copyright © 2025 Rama Rawat, Haripada Roy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.07439v2 (`arXiv:2412.07439v2`); DOI: https://doi.org/10.1016/j.jmaa.2025.129674; Journal of Mathematical Analysis and Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Verification Scope

Every definition, property, lemma, theorem, and appendix calculation in `main.tex` (`arXiv:2412.07439v2`) is formalized in `namespace Papers.arxiv_2412_07439` and verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero megatheorems, and zero open-conjecture hypotheses.

The ambient group is the canonical $(2n+1)$-dimensional Heisenberg group `HeisenbergGroupN n` (`PaperLib.Analysis.HeisenbergHeat.Group`, homogeneous dimension $Q = 2n + 2 = \text{`homDimNat n`}$) equipped with its Korányi–Folland gauge `koranyiNorm`, left-invariant Haar/Lebesgue measure `volume`, and Carnot dilations `dilation r`. Note that `HeisenbergGroupN n` uses the group multiplication
$$(\eta \cdot \zeta).\tau = \eta.\tau + \zeta.\tau + 2\bigl(\langle \eta.x, \zeta.y \rangle - \langle \zeta.x, \eta.y \rangle\bigr),$$
which is isometrically isomorphic via $\tau \mapsto -\tau$ to the sign convention $(x, y, t) \circ (x', y', t') = (x + x', y + y', t + t' + 2\langle y, x' \rangle - 2\langle x, y' \rangle)$ in `main.tex`, preserving Lebesgue measure, horizontal projections, Korányi distances, and horizontal half-spaces. In $0$-indexed `Fin n` coordinates (`[NeZero n]` for $n \ge 1$), the paper's first horizontal coordinate $x_1$ corresponds to `ξ.x 0`.

Nonnegative singular integrals are stated primarily via extended-real Lebesgue integration (`∫⁻` in `ℝ≥0∞`) accompanied by:
- extended-division guard identities (`horizGagliardoEnergy_eq_lintegral_ediv`, `lintegral_halfSpaceHardy_eq_ediv`, `lintegral_wholeSpaceHardy_eq_ediv`) proving equality with extended division `/` in `ℝ≥0∞` where $a / 0 = \top$ for $a > 0$,
- real-valued Bochner integral (`∫`) and `horizGagliardoSeminorm` corollaries whenever the horizontal-singular Gagliardo energy is finite,
- $W_0^{s,p,\alpha}$ closure extensions (`fractional_hardy_halfSpaceX_sobolevZero`, `fractional_hardy_wholeSpace_subcritical_sobolevZero`, `fractional_hardy_wholeSpace_supercritical_sobolevZero`) together with a smooth compactly supported nonzero witness `exists_nonzero_memHorizFracSobolevZero`, and
- explicit intended-domain non-vacuity witnesses (`exists_intended_witness_halfSpaceX`, `exists_intended_witness_wholeSpace_subcritical`, `exists_intended_witness_wholeSpace_supercritical`) exhibiting compactly supported test functions with strictly positive finite Hardy integral and finite horizontal-singular Gagliardo energy in every dimension $n \ge 1$.

Two statement discrepancies in intermediate decomposition lemmas (Lemma 2.1 at $j = 0$ / boundary-straddling vertical intervals and Lemma 3.2 with restricted $B^c \times B^c$ inner integration domain) are documented with compiling counterexamples and local repairs under [`## Formalization Notes`](#formalization-notes); all main results (Theorem 1.1, Theorem 1.2, Lemma 2.2, Lemma 3.1) hold unconditionally as stated.

---

## Formalization Notes

During formalization against `main.tex` (`arXiv:2412.07439v2`), two statement discrepancies in intermediate decomposition lemmas were identified, accompanied by compiling Lean 4 counterexamples on `HeisenbergGroupN n` and local repairs that leave all downstream theorems unconditional.

### 1. Section 2 Decomposition at $j = 0$ and Boundary-Straddling Vertical Intervals in Lemma 2.1 (`main.tex:473–483` and `504–506`, `arXiv:2412.07439v2`)

- **Source statement**: In `main.tex` (`main.tex:473–478`), for each $j = 0, 1, 2, \dots$, the transverse cube $L(\rho) = (-\rho/2, \rho/2)^{2n-1}$ is decomposed into $2^{j(2n-1)}$ open sub-cubes of side length $\rho / 2^j$, grouped into classes $\{L_{j,k}^i\}$ for $k = 1, 2, \dots, 2^{j-1}$ characterized by $\sup_{\tilde{L}} \{|x_2|, \dots, |x_n|, |y_1|, \dots, |y_n|\} = k\rho / 2^j$. For $\ell \in \mathbb{Z}$, the vertical intervals $I_{j,k}^\ell = (\ell k \rho^2 / 2^{2j}, (\ell + 1) k \rho^2 / 2^{2j})$ define $E_{j,k}^{i,\ell} = L_{j,k}^i \times I_{j,k}^\ell$ and $\mathcal{Q}_{j,k}^{i,\ell} = \mathcal{Q}(E_{j,k}^{i,\ell}, \rho)$, and Lemma 2.1 (`main.tex:481–483`) asserts that for $E_1 = \mathcal{A}_j \cap \mathcal{Q}_{j,k}^{i,\ell}$ and $E_2 = \mathcal{A}_{j+m} \cap \mathcal{Q}_{j,k}^{i,\ell}$,
  $$E_2 \subset \Sigma_{R_1, R_2}(\xi) \cap \mathcal{Q}(\rho) \quad \text{and} \quad |E_2| \ge S x_1^{Q-1} \|z\| \quad \forall \, \xi \in E_1,$$
  with $R_1 = 2\sqrt{2}(n^2 + n + 2)^{1/4} + 1$, $R_2 = 2\sqrt{2n} + 1$, and $S = 2^{-m-1}/\sqrt{2n}$.
- **Discrepancies**:
  1. **Level $j = 0$ class range**: At $j = 0$, $L(\rho)$ consists of a single cube $(-\rho/2, \rho/2)^{2n-1}$ of side length $\rho / 2^0 = \rho$ whose coordinate supremum is $\rho / 2 = \frac{1/2}{2^0}\rho$, while the integer range $1 \le k \le 2^{0-1} = 1/2$ is empty (`Papers.arxiv_2412_07439.empty_halfSpaceClass_zero`), leaving the top slice $\mathcal{A}_0 = \{\rho/2 \le x_1 < \rho\}$ uncovered by the indexed classes.
  2. **Vertical boundary clipping**: Because $\mathcal{A}_j, \mathcal{A}_{j+m} \subseteq \mathcal{Q}(\rho)$ restrict the vertical coordinate $t$ to $(-\rho^2/2, \rho^2/2)$, the vertical projection of $E_1$ and $E_2$ is $I_{j,k}^\ell \cap (-\rho^2/2, \rho^2/2)$ rather than the unclipped interval $I_{j,k}^\ell$ of length $k\rho^2 / 2^{2j}$ used at `main.tex:505`. Whenever $k \in \{1, \dots, 2^{j-1}\}$ does not divide $2^{2j-1}$ (for instance $j = 2n + 5$ and $k = 2^{j-1} - 1$), the interval $I_{j,k}^\ell$ with $\ell = 2^j + 2$ straddles $t = \rho^2/2$ so that $E_1$ is nonempty while $|E_2| < S x_1^{Q-1} \|z\|$.
- **Lean counterexamples and repairs (`HalfSpaceDecomposition.lean`, `HalfSpaceHardy.lean`)**:
  - **Counterexamples**: `Papers.arxiv_2412_07439.empty_halfSpaceClass_zero` and `Papers.arxiv_2412_07439.not_lemma_2_1_unrestricted_ell` (constructing for every $n \ge 1$, $\rho > 0$, and $m \in \mathbb{N}$ a nonempty cell $E_1 = \mathcal{A}_j \cap \mathcal{Q}_{j,k}^{i,\ell}$ containing a point $\xi_0$ with $|E_2| < S x_1(\xi_0)^{Q-1} \|z(\xi_0)\|$).
  - **Repairs**: `Papers.arxiv_2412_07439.lemma_2_1` establishes the literal statement of Lemma 2.1 with the exact constants $R_1, R_2, S$ for all $j \ge 1$, $1 \le k \le 2^{j-1}$, and interior vertical intervals $I_{j,k}^\ell \subseteq (-\rho^2/2, \rho^2/2)$. To cover every slice $\mathcal{A}_j$ ($j \ge 0$) up to measure zero without boundary clipping, `Papers.arxiv_2412_07439.partSliceCell` and `Papers.arxiv_2412_07439.lemma_2_1_partition` subdivide $L(\rho)$ into sub-cubes of side length $\rho / 2^{j+1}$ (so $1 \le k \le 2^j$ is nonempty for every $j \ge 0$) and partition $(-\rho^2/2, \rho^2/2)$ into $\lfloor 2^{2j+1}/k \rfloor \ge 2$ equal open subintervals of length $\Delta \in [k\rho^2 / 2^{2j+1}, k\rho^2 / 2^{2j}]$, yielding Lemma 2.2 (`Papers.arxiv_2412_07439.lemma_2_2`) and Theorem 1.1 (`Papers.arxiv_2412_07439.fractional_hardy_halfSpaceX`) unconditionally.

### 2. Inner Integration Domain in Lemma 3.2 (Equation (3.5), `main.tex:612–618` and `646`, `arXiv:2412.07439v2`)

- **Source statement**: In `main.tex` (Lemma 3.2, Equation (3.5), `main.tex:612–618`), for $p \ge 1$, $s \in (0, 1)$, $\alpha \ge 0$ with $sp + \alpha > Q - 2$, and $r > 0$, the exterior cylinder estimate is printed with both variables of the fractional Gagliardo double integral restricted to $B^c = B_z(0, 2^m r)^c$:
  $$\int_{B^c} \frac{|f(\xi)|^p}{\|z\|^{sp+\alpha}} \, d\xi \le C \left( \int_{B^c} \int_{B^c} \frac{|f(\xi) - f(\xi')|^p}{d(\xi^{-1} \circ \xi')^{Q+sp} \, \|z' - z\|^\alpha} \, d\xi' \, d\xi + \int_A \frac{|f(\xi)|^p}{\|z\|^{sp+\alpha}} \, d\xi \right) \quad \forall \, f \in C_c(\mathbb{H}^n),$$
  where $B = B_z(0, 2^m r)$ and $A = B_z(0, 2^m r) \setminus B_z(0, r)$ (and `main.tex:613` writes $m = m(n, p, s)$, whereas `main.tex:632` selects $m$ so that $\gamma = 2^{(Q - 2 - sp - \alpha)m} 2^{p + 1 + sp + \alpha} < 1$, which depends on $\alpha$ as well as $n, p, s$ while remaining independent of $r > 0$).
- **Discrepancy**: In the proof, `main.tex:620` sets $\mathscr{D} = B_z(0, r)^c$ and `main.tex:645` applies Property 4, which integrates the outer variable over $B^c \setminus G \subseteq \mathscr{D} \setminus G$ and the inner variable $\xi'$ over $\mathscr{D} = B_z(0, r)^c$ rather than $B^c = B_z(0, 2^m r)^c$. When both variables are restricted to $B^c \times B^c$, jumps of $f$ across the cylinder boundary $\|z\| = 2^m r$ are not detected by the double integral over $B^c \times B^c$, while multiplying an $L^{-1}$-dilated Korányi tent by a sharp radial cutoff supported in $\{2^m r - \varepsilon \le \|z\| \le 2^m r\}$ makes the shell integral over $A$ arbitrarily small as $\varepsilon \downarrow 0$; sending $L \to \infty$ yields left-hand side growth of order $L^2$ against $B^c \times B^c$ Gagliardo energy of order $L^{Q - (sp + \alpha)} = o(L^2)$.
- **Lean counterexamples and repairs (`WholeSpaceErratum.lean`, `WholeSpaceExterior.lean`, `WholeSpaceHardy.lean`)**:
  - **Counterexamples**: `Papers.arxiv_2412_07439.not_lemma_3_2_restricted_inner_domain_of_params`, `Papers.arxiv_2412_07439.not_lemma_3_2_restricted_inner_domain` (at $p = 4n + 2$, $s = 1/2$, $\alpha = 1/2$, $r = 1$ for every $n \ge 1$), and `Papers.arxiv_2412_07439.not_lemma_3_2_literal` disprove the literal $B^c \times B^c$ inequality even when $C > 0$ and $m \in \mathbb{N}$ are allowed to depend on all of $n, p, s, \alpha, r$.
  - **Repairs**: `Papers.arxiv_2412_07439.lemma_3_2_asymmetric` (integrating over $B^c \times B_z(0, r)^c$) and `Papers.arxiv_2412_07439.lemma_3_2` (integrating over $B_z(0, r)^c \times B_z(0, r)^c$) establish the exterior cylinder inequality with $C > 0$ and $m \in \mathbb{N}$ depending only on $(n, p, s, \alpha)$ and independent of $r > 0$. Choosing $r > 0$ small enough that $\mathrm{supp}(f) \cap B_z(0, 2^m r) = \emptyset$ then yields Theorem 1.2(ii) (`Papers.arxiv_2412_07439.fractional_hardy_wholeSpace_supercritical`) unconditionally.

---

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2412_07439.lean` | Top-level umbrella re-exporting all modules of the formalization. |
| `Papers/arxiv_2412_07439/Geometry.lean` | Euclidean horizontal plane `HorizSpace n`, projection `horizProj`, quartic Korányi distance bound `dist_pow_four_le`, sub-gradient norm squared `subGradientSq`, product volume equivalence `measurableEquivHorizProd`, Korányi balls `koranyiBall`, and vertical cylinders `horizCylinder`. |
| `Papers/arxiv_2412_07439/BoundaryDistance.lean` | Korányi boundary distance `boundaryDist`, horizontal half-space `halfSpaceX` (`boundaryDist_halfSpaceX`), vertical half-space `halfSpaceT` (`boundaryDist_halfSpaceT_le_sqrt`, `boundaryDist_halfSpaceT_verticalAxis`, `appendixOmega`, `boundaryDist_halfSpaceT_lt_sqrt`), zero-extension `extendZero` / `extendZeroCc`, Korányi tent `koranyiTent`, and level-comparable subset `nearLevelSet`. |
| `Papers/arxiv_2412_07439/FractionalSobolev.lean` | Horizontal-singular fractional Gagliardo energy `horizGagliardoEnergy`, extended-division guard `horizGagliardoEnergy_eq_lintegral_ediv`, dilation scaling `horizGagliardoEnergy_comp_dilation`, seminorm `horizGagliardoSeminorm`, extended norm `eHorizFracSobolevNorm`, and spaces `MemHorizFracSobolev` ($W^{s,p,\alpha}(\Omega)$) and `MemHorizFracSobolevZero` ($W_0^{s,p,\alpha}(\Omega)$). |
| `Papers/arxiv_2412_07439/TentEnergy.lean` | Upper Ahlfors $(2n)$-regularity on `HorizSpace n`, radial power integrability, and finite horizontal-singular Gagliardo energy `horizGagliardoEnergy_koranyiTent_lt_top` / `memHorizFracSobolev_koranyiTent` for `koranyiTent`. |
| `Papers/arxiv_2412_07439/HalfSpaceProperties.lean` | Anisotropic neighborhoods `halfSpaceNghd` ($\Sigma_{R_1, R_2}(\xi)$), localized bad set `halfSpaceBadSet` ($F$), `property_1`–`property_3`, prism domains `halfSpacePrism` ($\mathcal{Q}(E,\rho)$), `truncHalfSpace` ($\mathcal{Q}(\rho)$), and dyadic slices `xSlice` ($\mathcal{A}_j$). |
| `Papers/arxiv_2412_07439/HalfSpaceDecomposition.lean` | Transverse dyadic sub-cubes `dyadicSubCube`, vertical intervals `vertInterval`, prism cells `paperPrismCell` ($\mathcal{Q}_{j,k}^{i,\ell}$), Section 2 counterexamples `empty_halfSpaceClass_zero` and `not_lemma_2_1_unrestricted_ell`, and interior companion-slice estimate `lemma_2_1`. |
| `Papers/arxiv_2412_07439/HalfSpaceHardy.lean` | Uniform-$t$ refined partition `partSliceCell` and `lemma_2_1_partition` for all $j \ge 0$, truncated-prism inequality `lemma_2_2`, main half-space fractional Hardy inequality `fractional_hardy_halfSpaceX` (plus `boundaryDist`, ambient-$C_c$, and Bochner corollaries), and witness `exists_intended_witness_halfSpaceX`. |
| `Papers/arxiv_2412_07439/WholeSpaceDecomposition.lean` | Whole-space bad set `wholeSpaceBadSet` ($G$), `property_4`–`property_6`, cylindrical shells `cylShell` ($A_j$), and anisotropic cylindrical cells `cylCell` ($J_j^{k,\ell}$). |
| `Papers/arxiv_2412_07439/WholeSpaceExterior.lean` | Subcritical exterior cylinder estimate `lemma_3_1` / `lemma_3_1_of_pos` and repaired supercritical exterior cylinder estimates `lemma_3_2_asymmetric` / `lemma_3_2`. |
| `Papers/arxiv_2412_07439/WholeSpaceErratum.lean` | Disproofs `not_lemma_3_2_restricted_inner_domain_of_params`, `not_lemma_3_2_restricted_inner_domain`, and `not_lemma_3_2_literal` of the literal $B^c \times B^c$ inner domain in Lemma 3.2. |
| `Papers/arxiv_2412_07439/WholeSpaceHardy.lean` | Whole-space fractional Hardy inequalities `fractional_hardy_wholeSpace_subcritical` and `fractional_hardy_wholeSpace_supercritical`, ambient-$C_c$ and Bochner corollaries, and witnesses `exists_intended_witness_wholeSpace_subcritical` and `exists_intended_witness_wholeSpace_supercritical`. |
| `Papers/arxiv_2412_07439/SobolevHardy.lean` | Finite energy for globally Korányi-Lipschitz compactly supported functions (`horizGagliardoEnergy_lt_top_of_lipschitzWith`), smooth compactly supported nonzero witness `exists_nonzero_memHorizFracSobolevZero` in $W_0^{s,p,\alpha}(\Omega)$, and $W_0^{s,p,\alpha}$ closure extensions of Theorems 1.1 and 1.2. |

---

## Source-to-Lean Correspondence

| Source Item (`main.tex`, `arXiv:2412.07439v2`) | Lean Declaration(s) (`namespace Papers.arxiv_2412_07439`) |
| :--- | :--- |
| Section 1 background: $B(\xi, r)$ (Equation (1.6)), $B_z(\xi, r)$ (Equation (1.7)), $\|\nabla_{\mathbb{H}^n} u\|^2$ | `koranyiBall`, `volume_ball_eq`, `horizCylinder`, `subGradientSq` |
| Section 1 & Appendix (Equation (4.2)): $\delta_\Omega$, $\mathbb{H}^n_+$, $\mathbb{H}^n_{+,t}$ | `boundaryDist`, `halfSpaceX`, `boundaryDist_halfSpaceX`, `halfSpaceT`, `boundaryDist_halfSpaceT_le_sqrt`, `boundaryDist_halfSpaceT_verticalAxis`, `boundaryDist_halfSpaceT_le_sum_inv_sq`, `appendixOmega`, `boundaryDist_halfSpaceT_lt_sqrt` |
| Section 1: $W^{s,p,\alpha}(\Omega)$, $W_0^{s,p,\alpha}(\Omega)$ | `horizGagliardoEnergy`, `horizGagliardoSeminorm`, `MemHorizFracSobolev`, `eHorizFracSobolevNorm`, `horizFracSobolevNorm`, `MemHorizFracSobolevZero`, `exists_nonzero_memHorizFracSobolevZero` |
| **Theorem 1.1** (Equation (1.9)) | `fractional_hardy_halfSpaceX`, `fractional_hardy_halfSpaceX_boundaryDist`, `fractional_hardy_halfSpaceX_ambient`, `fractional_hardy_halfSpaceX_integral`, `fractional_hardy_halfSpaceX_sobolevZero` |
| **Theorem 1.2(i)** (Equation (1.8), $sp + \alpha < Q - 2$) | `fractional_hardy_wholeSpace_subcritical`, `fractional_hardy_wholeSpace_subcritical_integral`, `fractional_hardy_wholeSpace_subcritical_sobolevZero` |
| **Theorem 1.2(ii)** (Equation (1.8), $sp + \alpha > Q - 2$) | `fractional_hardy_wholeSpace_supercritical`, `fractional_hardy_wholeSpace_supercritical_of_tsupport`, `fractional_hardy_wholeSpace_supercritical_integral`, `fractional_hardy_wholeSpace_supercritical_sobolevZero` |
| Properties 1–3 | `property_1`, `property_2`, `property_3` |
| Lemma 2.1 | `lemma_2_1`, `lemma_2_1_partition` (counterexamples: `empty_halfSpaceClass_zero`, `not_lemma_2_1_unrestricted_ell`) |
| Lemma 2.2 (Equation (2.3)) | `lemma_2_2`, `lemma_2_2_ambient` |
| Properties 4–6 | `property_4`, `property_5`, `property_6` |
| Lemma 3.1 (Equation (3.2)) | `lemma_3_1`, `lemma_3_1_of_pos` |
| Lemma 3.2 (Equation (3.5)) | `lemma_3_2_asymmetric`, `lemma_3_2` (counterexamples: `not_lemma_3_2_restricted_inner_domain_of_params`, `not_lemma_3_2_restricted_inner_domain`, `not_lemma_3_2_literal`) |
