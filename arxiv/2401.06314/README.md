# $p$-Adic Rational Maps Having Empty Fatou Set (`arXiv:2401.06314v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Aihua Fan, Shilei Fan, Yahia Mwanis, and Yuefei Wang, *"$p$-adic rational maps having empty Fatou set"*, `arXiv:2401.06314v1` (`arXiv:2401.06314`, `main.tex`, submitted 2024-01-11).

## Formalization Notes

Source audited: Aihua Fan, Shilei Fan, Yahia Mwanis, and Yuefei Wang, *"$p$-adic rational maps having empty Fatou set"*, `arXiv:2401.06314v1` (`arXiv:2401.06314`, `main.tex`, submitted 2024-01-11).

### 1. Lemma 2.3 (`main.tex:182-185`)

- **Compiled statement**: For positive integers $m > n \ge 1$ and $x, y \in \mathcal{O}_K$ with $|x - y|_p < 1$,
  $$|M_m(x) - M_m(y)|_p < |M_n(x) - M_n(y)|_p < |x - y|_p,$$
  where $M_k(z) = z^{p^{kf}}$.
- **Mathematical observation**: In the proof (`main.tex:187-196`), multiplying $M_k(x) - M_k(y)$ by a factor in $\pi \mathcal{O}_K$ yields $|M_{k+1}(x) - M_{k+1}(y)|_p \le |\pi|_p |M_k(x) - M_k(y)|_p$; this inequality is strict only when $M_k(x) \ne M_k(y)$. Whenever $M_n(x) = M_n(y)$, one also has $M_m(x) = M_{m-n}(M_n(x)) = M_{m-n}(M_n(y)) = M_m(y)$, so $|M_m(x) - M_m(y)|_p = 0 = |M_n(x) - M_n(y)|_p$ and the first strict inequality fails. This occurs even for distinct points $x \ne y$ in $\mathcal{O}_K$ with $|x - y|_p < 1$: taking $K = \mathbb{Q}_2$ ($f = 1$), $m = 2$, $n = 1$, $x = 1$, and $y = -1$ gives $x, y \in \mathbb{Z}_2$, $x \ne y$, and $|1 - (-1)|_2 = |2|_2 = 1/2 < 1$, while $M_1(1) = 1^2 = 1 = (-1)^2 = M_1(-1)$ and $M_2(1) = 1^4 = 1 = (-1)^4 = M_2(-1)$.
- **Formalized counterexamples**:
  - `Papers.arxiv_2401_06314.not_mono_lemma2_original_of_distinct` (`Papers/arxiv_2401_06314/MonomialBounds.lean`)
  - `Papers.arxiv_2401_06314.not_mono_lemma2_original` (`Papers/arxiv_2401_06314/MonomialBounds.lean`)
- **Formalized repairs and downstream impact**:
  - `Papers.arxiv_2401_06314.mono_lemma2_repaired` proves the unconditional non-strict chain $|M_m(x) - M_m(y)|_p \le |M_n(x) - M_n(y)|_p \le |x - y|_p$.
  - `Papers.arxiv_2401_06314.mono_lemma2_strict_of_ne` and `Papers.arxiv_2401_06314.mono_lemma2_strict_iff` prove that $M_n(x) \ne M_n(y)$ is both necessary and sufficient for the strict double inequality.
  - `Papers.arxiv_2401_06314.mono_lemma2_diff_eq` proves the ultrametric difference identity $|(M_m(x) - M_n(x)) - (M_m(y) - M_n(y))|_p = |M_n(x) - M_n(y)|_p$ unconditionally (splitting on $M_n(x) = M_n(y)$), so Corollary 2.4 (`mono_cor`), Lemma 3.1 (`lemma_3_1_local_scaling`), Theorem 1.1 (`main_thm_empty_fatouSet`), and Corollary 1.2 (`main_thm_Qp`) hold in full generality without any added hypotheses.

## Source & Attribution

- **Title**: *$p$-adic rational maps having empty Fatou set*
- **Author(s)**: Aihua Fan, Shilei Fan, Yahia Mwanis, Yuefei Wang
- **Copyright**: Copyright © 2024 Aihua Fan, Shilei Fan, Yahia Mwanis, Yuefei Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.06314 (`arXiv:2401.06314`, `arXiv:2401.06314v1`); arXiv math.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, equation, lemma, corollary, and theorem in `main.tex` (`arXiv:2401.06314v1`) is formalized inside `namespace Papers.arxiv_2401_06314` and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external `megatheorem` axioms and zero conditional conjecture or preprint hypotheses.

Local fields $K / \mathbb{Q}_p$ are modeled on `Mathlib` and `TauCeti` carriers (`ℚ_[p]`, `IsNonarchimedeanLocalField K`, `𝒪[K]`, `𝓂[K]`, `𝓀[K]`, `TauCeti.FinitePadicExtension K p`, `TauCeti.absoluteRamificationIndex K p`, `TauCeti.inertiaDegree ℚ_[p] K`, `TauCeti.IsUniformizer K π`, `TauCeti.algebraicExtensionNormedField ℚ_[p] K`), while projective rational dynamics and shift systems use `PaperLib` carriers (`P1 K`, `RatFunc.evalP1`, `P1.sphericalDist`, `P1.sphericalMetricSpace`, `Dynamics.oneSidedShift`, `Homeomorph.IsTopologicalConjugacy`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `PaperLib/Dynamics/Polynomial/SphericalMetric.lean` | Paper-independent nonarchimedean spherical ultrametric `P1.sphericalDist` and `P1.sphericalMetricSpace` on `P1 K`, coordinate and inversion formulas, open Lipschitz embedding of $K$, continuity of `RatFunc.evalP1`, and compactness criterion. |
| `Papers/arxiv_2401_06314/LocalFieldNorm.lean` | Canonical spectral normed field `spectralNormedField`, extended $p$-adic absolute value `padicAbs` ($|\cdot|_p$), additive valuation `padicLogValuation` ($v_p$), and normalized valuation `normalizedPiValuation` ($v_\pi = e \cdot v_p$); $e \cdot f = [K : \mathbb{Q}_p]$ and $f = d / e$; uniformizer characterizations $|\pi|_p = p^{-1/e}$ and $v_p(\pi) = 1/e$; value groups $|K^\times|_p = p^{\mathbb{Z}/e}$, $v_p(K^\times) = \frac{1}{e}\mathbb{Z}$, and $v_\pi(K^\times) = \mathbb{Z}$; and $\mathfrak{m}_K^k$ norm-ball equivalences. |
| `Papers/arxiv_2401_06314/ResidueExpansion.lean` | Unique $\pi$-adic series expansions on $\mathcal{O}_K$, $K$, and $K \setminus \{0\}$ (Equation (2.1)), together with $(p^f - 1)$-th roots of unity and unique Teichmüller lifting on residue balls (Lemma 2.1). |
| `Papers/arxiv_2401_06314/MonomialBounds.lean` | Monomials $M_k(z) = z^{p^{kf}}$ (`monomialPow`), Lemma 2.2 (`mono_lemma1`), amended Lemma 2.3 (`mono_lemma2_repaired`, `mono_lemma2_strict_of_ne`, `mono_lemma2_strict_iff`, `mono_lemma2_diff_eq`) and distinct-point counterexample in $\mathbb{Q}_2$ (`not_mono_lemma2_original_of_distinct`, `not_mono_lemma2_original`), Corollary 2.4 (`mono_cor`), and Lemma 2.5 (`frac_lemma_le`, `frac_lemma_eq`, `frac_lemma`, `frac_lemma_eq_of_mem_maximalIdeal`). |
| `Papers/arxiv_2401_06314/TargetRationalMap.lean` | Target rational function $\phi(z) = (z^{p^f} - z)/(\pi + z^{p^{mf}} - z^{p^{nf}})$ (`targetRatFunc`), Bézout coprimality and degree $p^{mf} \ge 2$, attraction $\phi(\mathbb{P}^1(K) \setminus \mathcal{O}_K) \subseteq \mathfrak{m}_K$, invariance $\phi(\mathcal{O}_K) \subseteq \mathcal{O}_K$ (`restrictedRatMap`), and Lemma 3.1 (`lemma_3_1_local_scaling`, `lemma_3_1_sphericalDist`) for all $m > n \ge 1$. |
| `Papers/arxiv_2401_06314/SymbolicConjugacy.lean` | Itinerary map $H : \mathcal{O}_K \to \kappa_K^{\mathbb{N}}$ (`symbolicCodingMap`) and homeomorphic topological conjugacy $(\mathcal{O}_K, \phi) \simeq_t (\kappa_K^{\mathbb{N}}, \sigma)$ (`symbolicConjugacy`, `isTopologicalConjugacy_symbolicConjugacy`, `isTopologicallyConjugate_restrictedRatMap_oneSidedShift`). |
| `Papers/arxiv_2401_06314/EmptyFatouSet.lean` | Spherical Fatou and Julia sets (`fatouSetNormed`, `juliaSetNormed`, `fatouSet`, `juliaSet`), good-reduction full-Fatou benchmark (`fatouSetNormed_X_pow`, `juliaSetNormed_X_pow`), nowhere equicontinuity (`not_equicontinuousAt_targetRatFunc`), Theorem 1.1 (`main_thm_empty_fatouSet`, `main_thm_empty_fatouSet_of_padicAbs_eq`, `main_thm_empty_fatouSet_of_padicLogValuation_eq`, `main_thm_juliaSet_eq_univ`), Corollary 1.2 (`targetRatFuncQp`, `main_thm_Qp`, `main_thm_Qp_juliaSet_eq_univ`), and concrete instantiations on $\mathbb{Q}_2$, $\mathbb{Q}_2(\sqrt{2})$, and $\mathbb{Q}_2(\zeta_3)$. |
| `Papers/arxiv_2401_06314.lean` | Top-level umbrella module re-exporting all six paper modules. |

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2401_06314`) |
|:--- |:--- |
| $e \mid d$, $f = d/e$, $\#(\mathcal{O}_K / \mathfrak{m}_K) = p^f$ (`main.tex:101, 128-151`) | `absoluteRamificationIndex_mul_inertiaDegree`, `absoluteRamificationIndex_dvd_finrank`, `inertiaDegree_eq_finrank_div_ramificationIndex`, `natCard_residueField_eq` |
| $\|\cdot\|_p$, $v_p$, $v_\pi$, uniformizers, $\|K^\times\|_p = p^{\mathbb{Z}/e}$, $v_p(K^\times) = \frac{1}{e}\mathbb{Z}$ (`main.tex:131-148`) | `spectralNormedField`, `padicAbs`, `padicLogValuation`, `normalizedPiValuation`, `isUniformizer_iff_padicAbs_eq`, `isUniformizer_iff_neg_logb_padicAbs_eq`, `isUniformizer_iff_padicLogValuation_eq`, `padicLogValuation_eq_inv_ramificationIndex_iff`, `range_padicAbs_units`, `range_neg_logb_padicAbs_units`, `range_padicLogValuation_units`, `range_normalizedPiValuation_units`, `ramificationIndex_mul_neg_logb_padicAbs_mem_range_intCast` |
| Equation (2.1) (`main.tex:151-158`) | `existsUnique_piAdic_expansion_integerRing`, `exists_piAdic_expansion`, `existsUnique_piAdic_expansion_of_ne_zero` |
| Lemma 2.1 (`main.tex:162-163`) | `lemma_2_1_roots_of_unity`, `lemma_2_1_unique_root_in_ball`, `lemma_2_1` |
| Monomial $M_k(z) = z^{p^{kf}}$ & Lemma 2.2 (`main.tex:165-180`) | `monomialPow`, `mono_lemma1_mem_maximalIdeal_sq`, `mono_lemma1` |
| Lemma 2.3 (`main.tex:182-199`) | `mono_lemma2_step`, `mono_lemma2_repaired`, `mono_lemma2_strict_of_ne`, `mono_lemma2_strict_iff`, `mono_lemma2_diff_eq`, `not_mono_lemma2_original_of_distinct`, `not_mono_lemma2_original` |
| Corollary 2.4 (`main.tex:201-205`) | `mono_cor`, `monomialPow_one_sub_id_padicAbs_eq` |
| Lemma 2.5 (`main.tex:214-229`) | `frac_lemma_le`, `frac_lemma_eq`, `frac_lemma`, `frac_lemma_eq_of_mem_maximalIdeal` |
| Spherical metric $\rho$ on $\mathbb{P}^1(K)$ (`main.tex:258-261`) | `P1.sphericalDist`, `P1.sphericalDist_mkHom`, `P1.sphericalMetricSpace`, `RatFunc.continuous_evalP1` |
| Fatou & Julia sets (`main.tex:92-93, 264-266`) | `fatouSetNormed`, `juliaSetNormed`, `fatouSet`, `juliaSet`, `fatouSetNormed_X_pow`, `juliaSetNormed_X_pow` |
| Lemma 3.1 (`main.tex:271-298`) | `lemma_3_1_local_scaling`, `lemma_3_1_sphericalDist` |
| Symbolic shift conjugacy $(\mathcal{O}_K, \phi) \simeq_t (\Sigma_{\mathbb{F}_{p^f}}, \sigma)$ (`main.tex:312-322`) | `symbolicCodingMap`, `semiconj_symbolicCodingMap`, `symbolicConjugacy`, `isTopologicalConjugacy_symbolicConjugacy`, `isTopologicallyConjugate_restrictedRatMap_oneSidedShift` |
| Theorem 1.1 (`main.tex:78, 102-106, 300-324`) | `targetRatFunc`, `not_equicontinuousAt_targetRatFunc`, `main_thm_empty_fatouSet`, `main_thm_juliaSet_eq_univ`, `main_thm_empty_fatouSet_of_padicAbs_eq`, `main_thm_juliaSet_eq_univ_of_padicAbs_eq`, `main_thm_empty_fatouSet_of_padicLogValuation_eq`, `main_thm_juliaSet_eq_univ_of_padicLogValuation_eq` |
| Corollary 1.2 (`main.tex:108-112`) | `targetRatFuncQp`, `main_thm_Qp`, `main_thm_Qp_juliaSet_eq_univ`, `main_thm_Q2_m2_n1`, `main_thm_dyadicSqrtTwo_m2_n1`, `main_thm_unramifiedQuadratic_m2_n1` |
