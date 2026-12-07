# Formalization of `arXiv:2406.15826`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source file: `main.tex` (`arXiv:2406.15826`, published in *Fuzzy Sets and Systems*, Vol. 506, art. 109296, 2025).

### Statement Generalizations & Index Conventions

1. **Nonnegative level parameter $\ell \in \mathbb{N}$ in Theorem 3.1, Remark 3.2, and Theorem 4.1**:
   - In `main.tex` (lines 321, 416–420, 480), the source restricts $\ell \in \mathbb{N}_{\ge 1}$ to positive integers. In Lean, `Papers.arxiv_2406_15826.theorem_K_rec`, `Papers.arxiv_2406_15826.theorem_K_rec_ext`, and `Papers.arxiv_2406_15826.theorem_F_rec` are formalized for all `ℓ : ℕ` without requiring `0 < ℓ` (when `ℓ = 0`, `returnTimesL f 0 U` equals `Set.univ` whenever `U.Nonempty`; if `Set.univ ∈ 𝒜` then every self-map is topologically `(0, 𝒜)`-recurrent, whereas if `Set.univ ∉ 𝒜` — i.e., `𝒜 = ∅` — then every clause in the equivalence reduces simultaneously to `IsEmpty X`).

2. **Partition index range in Lemma 2.6 and Equation (4)**:
   - In `main.tex` (lines 311, 500, 670, 714), the first clause writes $d_H(u_\alpha, u_{\alpha_{i+1}}) < \varepsilon$ for $\alpha \in (\alpha_i, \alpha_{i+1}]$ with $1 \le i \le N - 1$, while the immediately following sentence invokes the $i = 0$ case $\alpha \in (0, \alpha_1]$ to deduce $d_H(u_0, u_{\alpha_1}) \le \varepsilon$. In Lean, `FuzzySet.NormalFuzzySet.exists_levelPartition_dist_lt` and `Papers.arxiv_2406_15826.lemma_eps_pisos` index over `i : Fin N` ($0 \le i \le N - 1$), uniformly covering $(\alpha_0, \alpha_1] = (0, \alpha_1]$ as well as $(\alpha_i, \alpha_{i+1}]$ for $1 \le i \le N - 1$.

### Minor Proof Notation Typos in Compiled TeX

- **Proof of Theorem 3.1 (`main.tex` lines 335–387)**:
  - Line 335 writes $M := \sum_{j=1}^n k_j$ with $n$ instead of $N$.
  - Line 337 writes $\overline{f}^{-in}(U_k^j)$ instead of $f^{-in}(U_k^j)$.
  - Line 387 writes $\prod_{0 \le j \le N}^{k_0 \neq j \neq j_0} U_j$ for the $(N - 1)$-tuple obtained from $(U_1, \dots, U_N)$ by replacing $U_{j_0}$ with $U_0 = U_{j_0} \cap f^{-i_0 n_0}(U_{k_0})$ and omitting $U_{k_0}$.
- **Remark 5.2 (`main.tex` lines 672, 684)**:
  - Line 672 writes $\mathcal{B}_H(\alpha_i, \tfrac{\varepsilon}{2})$ instead of $\mathcal{B}_H(u_{\alpha_i}, \tfrac{\varepsilon}{2})$.
  - Line 684 writes $d_H(K, f(u_1))$ instead of $d_H(K, f^n(u_1))$.

## Source & Attribution

- **Title**: *Recurrence in collective dynamics: From the hyperspace to fuzzy dynamical systems*
- **Author(s)**: Illych Alvarez, Antoni López-Martínez, Alfred Peris
- **Copyright**: Copyright © 2025 Illych Alvarez, Antoni López-Martínez, Alfred Peris (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.15826 (`arXiv:2406.15826v2`); DOI: https://doi.org/10.1016/j.fss.2025.109296; Fuzzy Sets and Systems, Volume 506, article number 109296, (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all compiled mathematical definitions, propositions, lemmas, theorems, corollaries, and remarks in `main.tex` (`arXiv:2406.15826`, Sections 2–5). All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Structure

All paper-specific declarations live inside `namespace Papers.arxiv_2406_15826` and are re-exported by `Papers/arxiv_2406_15826.lean`:

- **`Papers/arxiv_2406_15826/HyperspaceRecurrence.lean`** (Section 3):
  - `hyperExt`, `hyperExt_iterate`, `preimage_hyperExt_vietorisBasic`, `mem_returnTimesL_hyperExt_vietorisBasic_iff`, `range_mem_iInter_preimage_hyperExt_vietorisBasic`: hyperextension $\overline{f}$ on `TopologicalSpace.NonemptyCompacts X` equipped with the Vietoris topology, preimage identities on basic Vietoris sets, and finite-set lifting.
  - `theorem_K_rec` (Theorem 3.1): three-way equivalence (`List.TFAE`) of topological $(\ell, \mathcal{A})$-recurrence for all finite products $f_{(N)}$ ($N > 0$), all finite products $\overline{f}_{(N)}$, and $\overline{f}$ on an arbitrary topological space $X$.
  - `prodNonemptyCompactsToCompactsProd`, `continuous_prodNonemptyCompactsToCompactsProd`, `injective_prodNonemptyCompactsToCompactsProd`, `exists_not_mem_range_prodNonemptyCompactsToCompactsProd_real`, `theorem_K_rec_ext` (Remark 3.2): canonical continuous injection $\mathcal{K}(X)^N \hookrightarrow \mathcal{K}(X^N)$, non-surjectivity witness via the unit circle in $\mathbb{R}^2$, and five-way extended equivalence adding $\overline{f_{(N)}}$.
  - `corollary_K_rec_topological`, `corollary_K_rec_multiple`, `corollary_K_rec_furstenberg` (Corollary 3.3): characterizations of topological recurrence, multiple recurrence, and topological $\mathcal{A}$-recurrence for $\overline{f}$.

- **`Papers/arxiv_2406_15826/FuzzyRecurrence.lean`** (Section 2.2 & Section 4):
  - `hausdorffDist_sup_le_max`, `hausdorffDist_finset_sup'_le` (Proposition 2.4): sub-maxativity of the Hausdorff distance under binary and finite unions of nonempty compact sets.
  - `proposition_Zadeh` (Proposition 2.5), `lemma_eps_pisos` (Lemma 2.6): level-cut commutation, iterate compatibility, characteristic-set action, $d_0 \le d_\infty$ and $d_0(u, \chi_K) = d_\infty(u, \chi_K)$, and finite $\varepsilon$-approximation level partitions.
  - `theorem_F_rec` (Theorem 4.1): four-way equivalence (`List.TFAE`) of topological $(\ell, \mathcal{A})$-recurrence across all finite products $f_{(N)}$, $\overline{f}$ on `TopologicalSpace.NonemptyCompacts X`, Zadeh's extension $\widehat{f}$ on `FuzzySet.FuzzySupSpace X` ($d_\infty$), and $\widehat{f}$ on `FuzzySet.FuzzySkorokhodSpace X` ($d_0$) for any continuous map $f$ on a metric space $(X, d)$.
  - `corollary_F_rec_topological`, `corollary_F_rec_multiple`, `corollary_F_rec_furstenberg` (Corollary 4.2): four-way characterizations of topological recurrence, multiple recurrence, and topological $\mathcal{A}$-recurrence for $\widehat{f}$.

- **`Papers/arxiv_2406_15826/CompleteRecurrence.lean`** (Section 5):
  - `corollary_point_rec`, `corollary_ap_rec` (Corollary 5.1): four-way equivalences of point-recurrence and $\mathcal{AP}$-recurrence on complete metric spaces (`[MetricSpace X] [CompleteSpace X]`), using completeness of $\mathcal{K}(X)$, completeness of $\mathcal{F}_\infty(X)$, and complete metrizability of $\mathcal{F}_0(X)$ via Billingsley's metric $d_1$.
  - `remark_point_rec_hyperspace_of_prod`, `remark_ap_rec_hyperspace_of_prod`, `remark_point_rec_fuzzySup_of_prod`, `remark_ap_rec_fuzzySup_of_prod`, `remark_point_rec_fuzzySkorokhod_of_fuzzySup`, `remark_ap_rec_fuzzySkorokhod_of_fuzzySup`, `remark_point_rec_hyperspace_of_fuzzySkorokhod`, `remark_ap_rec_hyperspace_of_fuzzySkorokhod` (Remark 5.2): unconditional topological and non-complete metric implications for point-recurrence and $\mathcal{AP}$-recurrence.
  - `corollary_quasi_rigid` (Corollary 5.3): four-way equivalence of quasi-rigidity for $f$, $\overline{f}$, $\widehat{f}$ on $\mathcal{F}_\infty(X)$, and $\widehat{f}$ on $\mathcal{F}_0(X)$ on separable complete metric (Polish) spaces (`[MetricSpace X] [CompleteSpace X] [SeparableSpace X]`).
  - `remark_quasi_rigid_hyperspace_of_topological`, `remark_quasi_rigid_tfae_metric` (Remark 5.4): unconditional topological lift `(i) ⇒ (ii)` and metric equivalence `(ii) ⇔ (iii) ⇔ (iv)` for quasi-rigidity without completeness or separability.

## Reusable Library Foundations (`PaperLib`)

The general mathematical foundations supporting this formalization live in reusable `PaperLib` modules:
- `PaperLib.Dynamics.Topological.FurstenbergRecurrence.Families`: Furstenberg families ($\mathcal{A}_\infty$, $\mathcal{A}_{\mathrm{cf}}$, $\mathcal{A}_{\mathrm{th}}$), $\ell$-return sets, topological $(\ell, \mathcal{A})$-recurrence, topological/multiple/$\mathcal{A}$-recurrence equivalences, and $N$-fold product maps.
- `PaperLib.Dynamics.Topological.FurstenbergRecurrence.PointRecurrence`: point recurrence, $\mathcal{AP}$-recurrence, quasi-rigidity, product inheritance, and Baire/Polish converses.
- `PaperLib.Topology.Hyperspace.Fuzzy.NormalFuzzy`: normal upper-semicontinuous compactly-supported fuzzy sets (`FuzzySet.NormalFuzzySet`), $\alpha$-level cuts, characteristic sets $\chi_K$, finite weighted maxima, and Zadeh's extension.
- `PaperLib.Topology.Hyperspace.Fuzzy.SupMetric`: supremum metric $d_\infty$ (`FuzzySet.FuzzySupSpace`), isometric embedding of `NonemptyCompacts X`, continuity of Zadeh's extension, level-cut $\varepsilon$-partition lemma, completeness, and non-separability.
- `PaperLib.Topology.Hyperspace.Fuzzy.SkorokhodMetric`: Skorokhod metric $d_0$ (`FuzzySet.FuzzySkorokhodSpace`), order-automorphism reparametrizations, continuity of Zadeh's extension, and separability.
- `PaperLib.Topology.Hyperspace.Fuzzy.BillingsleyMetric`: bi-Lipschitz time-change group (`FuzzySet.TimeIsoLip`), Billingsley's metric $d_1$ (`FuzzySet.FuzzyBillingsleySpace`), topological equivalence $\mathcal{F}_1(X) \simeqₜ \mathcal{F}_0(X)$, completeness of $\mathcal{F}_1(X)$, and Polishness of $\mathcal{F}_0(X)$.
