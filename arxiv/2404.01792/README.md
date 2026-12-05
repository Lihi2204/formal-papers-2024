# Realizations and Star-Product of Doubly $\kappa$-Deformed Yang Models (`arXiv:2404.01792v1`)

Formalization in Lean 4 of T. Martinić-Bilać, S. Meljanac, and S. Mignemi, *Realizations and star-product of doubly $\kappa$-deformed Yang models* (`main.tex`, `arXiv:2404.01792v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Realizations and star-product of doubly $\kappa$-deformed Yang models*
- **Author(s)**: T. Martinić-Bilać, S. Meljanac, S. Mignemi
- **Copyright**: Copyright © 2024 T. Martinić-Bilać, S. Meljanac, S. Mignemi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.01792 (`arXiv:2404.01792v1`); arXiv hep-th (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope and Highlights

- **Source version**: Formalized against `main.tex` (`arXiv:2404.01792v1`, checked as latest non-withdrawn version). Sections 1 (`Introduction`) and 7 (`Conclusions`) are prose context containing no mathematical claims; every compiled mathematical construction, identity, and remark in Sections 2–6 is formalized in `Papers.arxiv_2404_01792`.
- **Canonical mathematical carriers**:
  - $\mathfrak{so}(1,5)$, $\mathfrak{so}(2,4)$, $\mathfrak{so}(3,3)$, and $\mathfrak{so}(1,5; g)$ Lie algebras are formalized via `skewAdjointMatricesLieSubalgebra`, `LieAlgebra.Orthogonal.so'`, and `skewAdjointMatricesLieSubalgebraEquiv` (`Mathlib.Algebra.Lie.Classical`).
  - The $6\mathrm{D}$ generalized Heisenberg algebra (`IsHeisenbergPair`) is realized both in the Weyl algebra `WeylAlgebra R Pair6` (`PaperLib.RingTheory.WeylAlgebra.*`) and as differential operators on `MvPolynomial Pair6 R`.
  - The all-order Weyl realization is instantiated via `LieAlgebra.weylRealizationOp` and `LieAlgebra.duhamel_bernoulli'` on `UniversalEnvelopingAlgebra`, paired with the PBW symmetrization isomorphism `UniversalEnvelopingAlgebra.symmetrizationEquiv` (`PaperLib.RingTheory.WeylAlgebra.DuhamelSymmetrization`, `PaperLib.RingTheory.WeylAlgebra.LieWeylRealization`).
  - First-order $O(\lambda^2)$ identities (associativity of deformed addition, coassociativity of the first-order coproduct, plane-wave star-product associativity, and twist conjugation $\mathcal{F} \Delta_0 m \mathcal{F}^{-1} = \Delta m$) are proved over `DualNumber R`, while $3$-truncated BCH comparisons use `IsNilpotent.exp`, `IsNilpotent.log`, and `TauCeti.TruncatedEnveloping R L 3`, and the all-order cocommutative Hopf structure uses `UniversalEnvelopingAlgebra`.
- **Source discrepancies repaired**: Eight groups of typographical, sign, prefactor, and index discrepancies in `arXiv:2404.01792v1` are formally refuted on genuine carriers (complex matrix realizations and `WeylAlgebra ℂ Pair6`) and replaced by sharp repaired theorems; see [Formalization Notes](#formalization-notes) for the complete inventory. Note also that, as explicitly stated at `main.tex:438`, the first-order deformed addition and first-order coproduct formulas are associative and coassociative modulo $O(\lambda^2)$ (`DualNumber R`) while failing strict associativity/coassociativity if left untruncated (`deformedAdd1_not_assoc_untruncated`, `deltaK_not_coassoc_untruncated`), whereas the exact all-order UEA coproduct (`uea_so15Deformed_hopf_coassoc_antipode`) and Weyl star product (`weylStarMul_assoc`) hold to all orders.

---

## Module Map

All paper declarations live in `namespace Papers.arxiv_2404_01792` and are exported by the root umbrella [`Papers/arxiv_2404_01792.lean`](Papers/arxiv_2404_01792/).

### Paper Modules (`Papers/arxiv_2404_01792/`)

| Module | Paper Coverage | Main Contents & Key Theorems |
| :--- | :--- | :--- |
| [`MetricAndLieAlgebra.lean`](Papers/arxiv_2404_01792/MetricAndLieAlgebra.lean) | Sec. 2 (lines 140–284) | Metrics `eta4`, `eta6`, `metricSig6`, `deformedMetric`; lower-triangular factor `lowerTriangularS`, inverse `lowerTriangularSInv`, congruence $S\eta_6 S^{\mathsf{T}} = g$, determinant $\det g = -A^2 B^2 \cos^2(\phi+\theta)$ (`det_deformedMetric_real`, `deformedMetric_det_paper_counterexample`); plane rotation `planeRot45`, `fullTransformT`; $\mathfrak{so}(2,4)$ `hyperbolicS`; `so15`, `so15EquivSo'`, `so15Deformed`, `so15EquivDeformed`, `basisGen`, `complexGen`. |
| [`YangAlgebra.lean`](Papers/arxiv_2404_01792/YangAlgebra.lean) | Sec. 2 (lines 140–215) | Abstract predicate `IsSo15gGenerators` and congruence pushforward; undeformed Yang brackets and Born duality (`bornDual_yang_brackets`); all eight deformed Yang brackets (`deformed_yang*`), generalized Born duality (`bornDual_deformed_brackets`), and counterexamples to eqs. (192) and (204). |
| [`YangDeformedGenerators.lean`](Papers/arxiv_2404_01792/YangDeformedGenerators.lean) | Sec. 2 (lines 172–209, 275–284) | Explicit deformed generators `deformedX`, `deformedP`, `deformedH`; inverse formulas (`yangX_eq_inverse_deformed`, `yangP_eq_inverse_deformed`); direct proof `deformedGenerators_isSo15gGenerators`; KL–Yang isomorphism (`klYang_isomorphism`); 1-angle and 2-angle hyperbolic $\mathfrak{so}(2,4)$ congruence pushforwards (`hyperbolicS_isSo15gGenerators`, `fullTransformT_so24_real_isSo15gGenerators`). |
| [`YangSTransforms.lean`](Papers/arxiv_2404_01792/YangSTransforms.lean) | Sec. 2 (lines 263–273) | Repaired forward $S$-component relations (`lowerTriangularS_yang*`) and inverse relations (`lowerTriangularSInv_yang*`, `yang*_eq_lowerTriangularSInv`), with seven counterexamples refuting lines 265–273. |
| [`HeisenbergAlgebra.lean`](Papers/arxiv_2404_01792/HeisenbergAlgebra.lean) | Sec. 3 (lines 286–337, 368, 387) | `Pair6`, `IsHeisenbergPair`, `WeylAlgebra R Pair6` realization (`weylHeisX`, `weylHeisK`) and `MvPolynomial Pair6 R` differential realization (`polyDiffHeisX`, `polyDiffHeisK`); index lowering and congruence invariance; $4\mathrm{D}$ brackets (`heis_X_Q_bracket`, `heis_P_Y_bracket`, `heis_H_W_bracket`, `heis_M_K_bracket`, and cross-brackets); repaired $K$–$k$ relations and counterexamples to eqs. (311), (313), (315). |
| [`WeylRealization.lean`](Papers/arxiv_2404_01792/WeylRealization.lean) | Sec. 3 (lines 338–375, 384–387) | Structure-constant tensor `structConstTensor` and symmetries; $\mathcal{C}$-matrix `weylCMat` and `weylCMatSq`; all-order Weyl realization `yangWeylOp`, `yangWeylM_isSo15gGenerators`, Duhamel–Bernoulli match (`yangWeylOp_eq_duhamel_weylCMat`); exponential plane-wave actions (`yangWeyl_exp_action_one_powerSeries`, `polyDiffHeisK_exp_plane_wave_powerSeries`). |
| [`CoproductAndStar.lean`](Papers/arxiv_2404_01792/CoproductAndStar.lean) | Sec. 4 (lines 424–446, 461–470) | First-order deformed addition `deformedAdd1` and coproduct `deltaK`, congruence pushforward, mod-$O(\lambda^2)$ associativity and coassociativity over `DualNumber`, untruncated counterexamples, $3$-truncated BCH derivation (`log_exp_mul_exp_trunc3_so15g`), trivial antipode (`deltaK_antipode_*`), all-order `UniversalEnvelopingAlgebra` Hopf properties (`uea_so15Deformed_hopf_coassoc_antipode`), exact associative Weyl star product `weylStarMul` (`weylStarMul_assoc`, `weylStarMul_trunc3_planeWave`), and $O(\lambda^2)$ plane-wave associativity. |
| [`WeylOrderExpansions.lean`](Papers/arxiv_2404_01792/WeylOrderExpansions.lean) | Sec. 3 (lines 376–423) | First- and second-order Weyl expansions `weylOrder1M`, `weylOrder2M` matching `yangWeylM` up to degree $1$ and $2$; `[M̃^(1), K]` bracket; $4\mathrm{D}$ expansions `weylOrder1M_ij`, `_X`, `_P`, `_H` with counterexamples to lines 409 and 411; similarity conjugation preserving `IsSo15gGenerators` and linearity in $X$. |
| [`Coproduct4D.lean`](Papers/arxiv_2404_01792/Coproduct4D.lean) | Sec. 4 (lines 447–460, 471–486) | Noncommutative $4\mathrm{D}$ formulas for `deformedAdd1` (`deformedAdd1_ij`, `_4`, `_bar4`, `_scalar`) and `deltaK` (`deltaK_ij`, `_Q`, `_Y`, `_W`), plus seven counterexamples refuting lines 453–460 and 477–486. |
| [`TwistRealization.lean`](Papers/arxiv_2404_01792/TwistRealization.lean) | Sec. 5 (lines 489–522) & line 422 | First-order twist `twistF`, `twistF_eq_doubleSum`, `PowerSeries` and dual-number BCH identities (`twist_bch_powerSeries_eq`, `twist_bch_dual_eq`, `twist_bch_dual_witness`), dual-number conjugation (`twist_dual_deltaZero_conj`), $4\mathrm{D}$ block decomposition `twistF_fourD` with counterexamples to lines 515–521, and similarity pushforward of Heisenberg pairs, twists, and coproducts. |
| [`OriginalYangHopf.lean`](Papers/arxiv_2404_01792/OriginalYangHopf.lean) | Sec. 6 (lines 523–549) & line 280 | Specialization $A = B = 1, \phi = \theta = 0, a = b = 0$, non-disentanglement (`origYang_deltaK_nonDisentangled_W`), repaired $4\mathrm{D}$ coproduct and twist (`origYang_deltaK_*`, `origYang_twistF_fourD`), counterexamples to lines 530–548, and $\mathfrak{so}(3,3)$ congruence construction (`deformedMetric33`, `fullTransformT_so33_congruence`, `so33_complexGen_witness`). |

### Companion Library Modules (`PaperLib/`)

- `PaperLib/RingTheory/WeylAlgebra/DuhamelSymmetrization.lean`: universe-polymorphic noncommutative Duhamel–Bernoulli identities (`LieAlgebra.duhamel_diff_pow`, `LieAlgebra.duhamel_bernoulli`, `LieAlgebra.duhamel_bernoulli'`) and PBW symmetrization equivalence (`UniversalEnvelopingAlgebra.symmetrizationEquiv`).
- `PaperLib/RingTheory/WeylAlgebra/LieWeylRealization.lean`: explicit Duhamel–Bernoulli formal differential operator realization `LieAlgebra.weylRealizationOp` and universal `WeylAlgebra` lifts (`LieAlgebra.weylAlgebraRealizationTrunc`) for finite-basis Lie algebras over `ℚ`-algebras.

## Formalization Notes

This document records source-text discrepancies found in `main.tex` (`arXiv:2404.01792v1`) during formalization in Lean 4, together with machine-checked counterexamples on genuine carriers (all proved under standard Lean axioms in `namespace Papers.arxiv_2404_01792`) and the repaired statements proved in the formalization.

---

### 1. Deformed Yang Brackets: Eqs. (192) and (204)

- **Source location**: `main.tex:192,204`.
- **Discrepancies**:
  1. Line 192 omits the imaginary unit $i$ on the right-hand side of $[\tilde{P}_i, \tilde{P}_j]$, writing $\left(\alpha^2 \tilde{B} \tilde{M}_{ij} + \alpha(b_i \tilde{P}_j - b_j \tilde{P}_i)\right)$ instead of $i\left(\alpha^2 \tilde{B} \tilde{M}_{ij} + \alpha(b_i \tilde{P}_j - b_j \tilde{P}_i)\right)$.
  2. Line 204 writes $+\alpha b_i \tilde{H}$ instead of $-\alpha b_i \tilde{H}$ in $[\tilde{H}, \tilde{P}_i] = i\left(-\alpha^2 \tilde{B} \tilde{X}_i + \alpha\beta \tilde{\rho} \tilde{P}_i - \alpha b_i \tilde{H}\right)$, breaking the generalized Born duality of lines 213–214.
- **Counterexamples**: `Papers.arxiv_2404_01792.deformed_yangP_yangP_paper_counterexample` and `Papers.arxiv_2404_01792.deformed_yangH_yangP_paper_counterexample` in `Papers/arxiv_2404_01792/YangAlgebra.lean` (over `Matrix (Fin 6) (Fin 6) ℂ`).
- **Repaired theorems**: `Papers.arxiv_2404_01792.deformed_yangP_yangP_bracket` and `Papers.arxiv_2404_01792.deformed_yangH_yangP_bracket` (`YangAlgebra.lean`), together with `Papers.arxiv_2404_01792.bornDual_deformed_brackets`.

---

### 2. Determinant of the Deformed Metric $g_{\mu\nu}$

- **Source location**: `main.tex:237`.
- **Discrepancy**: States $\det g = A^2 B^2 \cos^2(\phi + \theta)$, omitting the minus sign induced by $\det \eta_6 = -1$ in $g = S \eta_6 S^{\mathsf{T}}$ (line 241). Since $\det S = A B \cos(\phi + \theta)$, the true determinant is $\det g = -A^2 B^2 \cos^2(\phi + \theta)$.
- **Counterexample**: `Papers.arxiv_2404_01792.deformedMetric_det_paper_counterexample` in `Papers/arxiv_2404_01792/MetricAndLieAlgebra.lean` (at $A = B = 1, \phi = \theta = 0, a = b = 0$, where $\det g = -1 \ne 1$).
- **Repaired theorems**: `Papers.arxiv_2404_01792.det_deformedMetric` and `Papers.arxiv_2404_01792.det_deformedMetric_real` (`MetricAndLieAlgebra.lean`).

---

### 3. Forward and Inverse $S$-Component Transformations

- **Source location**: `main.tex:265-273`.
- **Discrepancies**:
  1. The forward expressions for $\tilde{X}_i, \tilde{P}_i, \tilde{H}$ in lines 265–267 (derived from $\tilde{M} = S \hat{M} S^{\mathsf{T}}$, line 261) accidentally display the inverse scaling coefficients $1/\sigma, 1/\tau, \upsilon/(\sigma\tau)$ and reversed signs on $a^k, b^k$ instead of the forward matrix entries of $S$ ($\sigma, \upsilon, \tau$).
  2. The inverse expressions in lines 271–273 omit the $\alpha, \beta$ scalings relating $\hat{x}_i, \hat{p}_i, \hat{h}$ to $\hat{M}_{i4}, \hat{M}_{i5}, \hat{M}_{45}$ (eq. 166), misprint $\tau \tilde{x}_i$ instead of $\upsilon \tilde{x}_i$ in line 272 (modulo $\alpha, \beta$), and misprint $+\sigma b^k$ instead of $-\sigma b^k$ in line 273.
- **Counterexamples**: Seven witnesses over $\mathbb{C}$ in `Papers/arxiv_2404_01792/YangSTransforms.lean`:
  - `Papers.arxiv_2404_01792.lowerTriangularS_eq265_paper_counterexample`
  - `Papers.arxiv_2404_01792.lowerTriangularS_eq266_paper_counterexample`
  - `Papers.arxiv_2404_01792.lowerTriangularS_eq267_paper_counterexample`
  - `Papers.arxiv_2404_01792.lowerTriangularSInv_eq271_paper_counterexample`
  - `Papers.arxiv_2404_01792.lowerTriangularSInv_eq272_paper_counterexample`
  - `Papers.arxiv_2404_01792.lowerTriangularSInv_eq273_paper_counterexample`
  - `Papers.arxiv_2404_01792.lowerTriangularS_forward_bSign_paper_counterexample`
- **Repaired theorems**: `Papers.arxiv_2404_01792.lowerTriangularS_yangX`, `lowerTriangularS_yangP`, `lowerTriangularS_yangP_invBeta`, `lowerTriangularS_yangH` (forward), and `lowerTriangularSInv_yangX`, `lowerTriangularSInv_yangP`, `lowerTriangularSInv_yangP_invBeta`, `lowerTriangularSInv_yangH`, `yangX_eq_lowerTriangularSInv`, `yangP_eq_lowerTriangularSInv`, `yangH_eq_lowerTriangularSInv` (inverse) in `YangSTransforms.lean`.

---

### 4. 4D Heisenberg Momentum Transformations ($K$–$k$)

- **Source location**: `main.tex:311,313,315`.
- **Discrepancies**:
  1. Line 311 omits the $(\sigma\tau)^{-1}$ prefactor on $\alpha\beta(a_i b_j - a_j b_i) w$ in $K_{ij}$.
  2. Line 313 swaps $\upsilon$ and $\tau$ in $Q_i$, writing $\frac{1}{\sigma\tau}\left(\upsilon q_i - \frac{\alpha\tau}{\beta} y_i + \alpha b_i w\right)$ instead of $\frac{1}{\sigma\tau}\left(\tau q_i - \frac{\alpha\upsilon}{\beta} y_i + \alpha b_i w\right)$ (raising indices via `raise4` consistently with `lowerTriangularS`).
  3. Line 315 writes $\alpha a_i w$ instead of $\beta a_i w$ in $Y_i = \frac{1}{\sigma\tau}(\sigma y_i - \alpha a_i w)$.
- **Counterexamples**: Three witnesses in `WeylAlgebra ℂ Pair6` in `Papers/arxiv_2404_01792/HeisenbergAlgebra.lean`:
  - `Papers.arxiv_2404_01792.heisK_eq311_paper_counterexample`
  - `Papers.arxiv_2404_01792.heisK_eq313_paper_counterexample`
  - `Papers.arxiv_2404_01792.heisK_eq315_paper_counterexample`
- **Repaired theorems**: `Papers.arxiv_2404_01792.lowerTriangularS_heisK_ij`, `Papers.arxiv_2404_01792.lowerTriangularS_heisQ`, and `Papers.arxiv_2404_01792.lowerTriangularS_heisY` (`HeisenbergAlgebra.lean`). Note that the inverse formulas in lines 321–327 hold cleanly as proved in `lowerTriangularSInv_heisK_ij`, `lowerTriangularSInv_heisQ`, `lowerTriangularSInv_heisY`, and `lowerTriangularSInv_heisW`.

---

### 5. First-Order 4D Weyl Realization Expansions: Lines 409 and 411

- **Source location**: `main.tex:409,411`.
- **Discrepancies**:
  1. Line 409 introduces a spurious factor $\beta$ multiplying $b_j Q^j$ in the $\tilde{P}_i^{(1)}$ expansion, writing $\alpha X_i(\beta b_j Q^j - \alpha\tilde{B} W)$ instead of $\alpha X_i(b_j Q^j - \alpha\tilde{B} W)$.
  2. Line 411 writes $-\beta\tilde{\rho} Q^i$ instead of $+\beta\tilde{\rho} Q^i$ inside $\alpha X_i(\alpha\tilde{B} Y^i - \beta\tilde{\rho} Q^i + b_j K^{ij})$ in $\tilde{H}^{(1)}$.
- **Counterexamples**: `Papers.arxiv_2404_01792.weylOrder1M_P_eq409_paper_counterexample` and `Papers.arxiv_2404_01792.weylOrder1M_H_eq411_paper_counterexample` in `Papers/arxiv_2404_01792/WeylOrderExpansions.lean` (in `WeylAlgebra ℂ Pair6`).
- **Repaired theorems**: `Papers.arxiv_2404_01792.weylOrder1M_P` and `Papers.arxiv_2404_01792.weylOrder1M_H` (`WeylOrderExpansions.lean`).

---

### 6. 4D First-Order Coproduct and Deformed Addition

- **Source location**: `main.tex:453-460,477-486`.
- **Discrepancies**:
  1. Lines 453–454 ($\Delta Q^i$) and lines 477–478 ($\mathcal{D}^i(s, t)$) invert the sign of $K^{ik}\otimes Q_k - Q_k\otimes K^{ik}$ (resp. $s^{ik}t_k - t^{ik}s_k$, which also transposes noncommutative factor order relative to $s_k t^{ik}$) and omit the linear $a_k, b_k$ cross-terms $\beta \sum_k a_k(Q^k\otimes Q^i - Q^i\otimes Q^k) + \alpha \sum_k b_k(Q^k\otimes Y^i - Y^i\otimes Q^k)$ (resp. in $s, t$).
  2. Lines 456–457 ($\Delta Y^i$) and lines 480–481 ($\bar{\mathcal{D}}^i(s, t)$) invert the signs of both $K^{ik}\otimes Y_k - Y_k\otimes K^{ik}$ (resp. $s^{ik}\bar{t}_k - \bar{s}_k t^{ik}$) and $\beta^2\tilde{A}(Q^i\otimes W - W\otimes Q^i)$ (resp. $\beta^2\tilde{A}(s^i t - s t^i)$), and omit the linear $a_k, b_k$ cross-terms $\beta \sum_k a_k(Y^k\otimes Q^i - Q^i\otimes Y^k) + \alpha \sum_k b_k(Y^k\otimes Y^i - Y^i\otimes Y^k)$.
  3. Line 459 ($\Delta W$) and line 483 ($\mathcal{D}(s, t)$) omit the linear $a_k, b_k$ cross-terms $\beta \sum_k a_k(Q^k\otimes W - W\otimes Q^k) + \alpha \sum_k b_k(Y^k\otimes W - W\otimes Y^k)$.
  4. Lines 485–486 identify $t^i = t^{i4}$, $\bar{t}^i = t^{i5}$, $t = t^{45}$ without the $\beta^{-1}, \alpha^{-1}, (\alpha\beta)^{-1}$ scalings of eq. (331), which are required for the $\alpha, \beta$ prefactors in lines 474–483.
- **Counterexamples**: Seven witnesses in `Papers/arxiv_2404_01792/Coproduct4D.lean`:
  - `Papers.arxiv_2404_01792.deltaK_Q_eq453_paper_counterexample`, `deltaK_Y_eq456_paper_counterexample`, `deltaK_W_eq459_paper_counterexample` (in `WeylAlgebra ℂ Pair6 ⊗[ℂ] WeylAlgebra ℂ Pair6`);
  - `Papers.arxiv_2404_01792.deformedAdd1_4_eq477_paper_counterexample`, `deformedAdd1_bar4_eq480_paper_counterexample`, `deformedAdd1_scalar_eq483_paper_counterexample`, and `deformedAdd1_4_lines485_lit_counterexample` (over $\mathbb{C}$).
- **Repaired theorems**: `Papers.arxiv_2404_01792.deltaK_Q`, `deltaK_Y`, `deltaK_W`, `deformedAdd1_4`, `deformedAdd1_bar4`, and `deformedAdd1_scalar` (`Coproduct4D.lean`).

---

### 7. 4D First-Order Twist Exponent $F$

- **Source location**: `main.tex:515-521`.
- **Discrepancies**:
  1. Line 515 omits the overall $\frac{i}{2}$ prefactor present in eq. (500), $F = \frac{i}{2} K^{\mu\nu}\otimes (\tilde{M}_{\mu\nu} - X_{\mu\nu})$.
  2. Lines 519–520 inherit the spurious factor $\beta$ multiplying $b_j Q^j$ from line 409 and the sign error $-\beta\tilde{\rho} Q^i$ from line 411.
- **Counterexamples**: `Papers.arxiv_2404_01792.twistF_missing_halfI_paper_counterexample`, `twistF_eq519_paper_counterexample`, and `twistF_eq520_paper_counterexample` in `Papers/arxiv_2404_01792/TwistRealization.lean` (in `WeylAlgebra ℂ Pair6 ⊗[ℂ] WeylAlgebra ℂ Pair6`).
- **Repaired theorem**: `Papers.arxiv_2404_01792.twistF_fourD` (with `twistFBlockK`, `twistFBlockQ`, `twistFBlockY`, `twistFBlockW`) in `TwistRealization.lean`.

---

### 8. Original Yang Specialization of the Coproduct and Twist

- **Source location**: `main.tex:530-548`.
- **Discrepancies**:
  1. Specializing $A = B = 1, \phi = \theta = 0, a = b = 0$ gives $\tilde{\rho} = A B \sin(\phi + \theta) + a\cdot b = 0$, whereas lines 531, 533, 536, and 546–548 keep nonzero $\alpha\beta$ cross-terms corresponding to $\tilde{\rho} = 1$.
  2. Lines 533 ($\Delta Q^i$) and 536 ($\Delta Y^i$) inherit the sign flips on $K^{ik}\otimes Q_k - Q_k\otimes K^{ik}$, $K^{ik}\otimes Y_k - Y_k\otimes K^{ik}$, and $\beta^2(Q^i\otimes W - W\otimes Q^i)$ from lines 453 and 456.
  3. Lines 545–548 omit the overall $\frac{i}{2}$ prefactor and misplace lowered indices $Q_i, Y_i$ on the left tensor factors and $Y^i, Q^i$ in $H Y^i, H Q^i$ in lines 546–547 (in addition to retaining spurious $\tilde{\rho} = 1$ terms in lines 546–548).
- **Counterexamples**: `Papers.arxiv_2404_01792.origYang_deltaK_ij_eq530_paper_counterexample`, `origYang_deltaK_Q_eq533_paper_counterexample`, `origYang_deltaK_Y_eq536_paper_counterexample`, and `origYang_twistF_eq545_548_paper_counterexample` in `Papers/arxiv_2404_01792/OriginalYangHopf.lean` (in `WeylAlgebra ℂ Pair6 ⊗[ℂ] WeylAlgebra ℂ Pair6`).
- **Repaired theorems**: `Papers.arxiv_2404_01792.origYang_deltaK_ij`, `origYang_deltaK_Q`, `origYang_deltaK_Y`, `origYang_deltaK_W`, and `origYang_twistF_fourD` (`OriginalYangHopf.lean`).
