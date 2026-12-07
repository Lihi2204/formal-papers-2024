# The Structure of Tiles in $\mathbb{Z}_{p^n} \times \mathbb{Z}_q$ and $\mathbb{Z}_{p^n} \times \mathbb{Z}_p$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shilei Fan, Mamateli Kadir, and Peishan Li, *"The structure of tiles in $\mathbb{Z}_{p^n}\times\mathbb{Z}_q$ and $\mathbb{Z}_{p^n}\times\mathbb{Z}_p$"* (`arXiv:2411.02696v1`, submitted 2024-11-04), compiling all definitions, examples, lemmas, propositions, and main classification theorems inside `namespace Papers.arxiv_2411_02696`.

## Source & Attribution

- **Title**: *The structure of tiles in $\mathbb{Z}_{p^n}\times \mathbb{Z}_q$ and $\mathbb{Z}_{p^n}\times \mathbb{Z}_p$*
- **Author(s)**: Shilei Fan, Mamateli Kadir, Peishan Li
- **Copyright**: Copyright © 2024 Shilei Fan, Mamateli Kadir, Peishan Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.02696 (`arXiv:2411.02696v1`); arXiv math.CA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** None (Fuglede's conjecture in $\mathbb{R}^d$, is represented as the background `Prop`-valued predicate `Papers.arxiv_2411_02696.fugledeConjecture` matching `MeasureTheory.FugledeConjecture d`).

## Scope

Every compiled definition, lemma, proposition, example, and main theorem in `p-homogenous1105arxiv.tex` (up to `\end{document}`, cross-checked against compiled figures `\ref{fig:1}`–`\ref{fig:5}`, `\ref{fig:7}`, `\ref{fig:sub}`) is formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. Several minor statement typos and index slips in the preprint are documented collegially under [Formalization Notes](#formalization-notes) below and proved in sharp, figure-consistent form alongside explicit standard-Lean-axioms counterexamples and non-vacuity witnesses in [Witnesses.lean](Papers/arxiv_2411_02696/Witnesses.lean).

## Module Inventory

| Module | Contents & Main Declarations |
| :--- | :--- |
| [Papers/arxiv_2411_02696.lean](Papers/arxiv_2411_02696/) | Umbrella module exporting all 9 leaf modules. |
| [Defs.lean](Papers/arxiv_2411_02696/Defs.lean) | Core definitions & `@[simp]`/`_def`/`_iff` APIs: `fugledeConjecture`, `IsTilingPair`, `fourierTransform`, `indicatorFourier`, `fourierZeroSet`, `primRootExp`, `rootRelationModule`, `levelModSet`, `descendantCount`, `IsPHomogeneousWith`, `IsPHomogeneous`, `toDigitSeq`, `ofDigitSeq`, `prodChar`, `zmodZeroSet`, `prodZeroSet`, `cyclicBranchSet`, `prodBranchSet`, `prodSlice`, `zpInnerProd`, `zpPlane`, `zpUnitSmul`, `zpSim`, `gammaCandidates`, `gammaOmega`, `tiltMap`, `tiltedMultiset`, `tiltedSet`, `congrSliceLiteral`, `congrSlice`. |
| [Preliminaries.lean](Papers/arxiv_2411_02696/Preliminaries.lean) | Sec. 2.1–2.2: `fourierZeroSet_vadd`, `mem_fourierZeroSet_zsmul`, `fourierZeroSet_prodSlice_of_forall`, `isTilingPair_tfae`, `isTilingPair_image_nsmul`, `isTilingPair_image_zsmul`, `isTilingPair_image_zpUnitSmul`. |
| [PHomogeneous.lean](Papers/arxiv_2411_02696/PHomogeneous.lean) | Sec. 2.3–2.4 (part 1): `rootRelationModule_add_mul_pow_eq`, repaired `exists_perm_modEq_of_sum_exp_eq_zero`, `exists_partition_of_sum_exp_eq_zero`, `digitSeqEquiv`, `arrayCoord_prime_pow`, `arrayDigit_prime_pow`, `IsPHomogeneousWith.{card,card_inter_plane,cyclotomic_dvd_iff,unique_set}`, `pow_card_dvd_sum_of_cyclotomic_dvd`. |
| [PHomogeneousTiles.lean](Papers/arxiv_2411_02696/PHomogeneousTiles.lean) | Sec. 2.4 (part 2): `IsPHomogeneousWith.{vadd,inter_plane,mem_zmodZeroSet_of_mem,isTilingPair_dualDigitTile}`, `example_27_isPHomogeneousWith`, `example_27_isPHomogeneous`, `multiset_isPHomogeneousWith_of_sum_exp_eq_zero`, `isPHomogeneousWith_of_branchSet_card_eq`, `dualDigitTile`, `exists_isTilingPair_iff_isPHomogeneous`. |
| [ZpnZqCM.lean](Papers/arxiv_2411_02696/ZpnZqCM.lean) | Sec. 3.1 & 3.2 opening: `pow_card_dvd_sum_of_cyclotomic_dvd_general`, `aeval_primRoot_*`, `pow_card_dvd_card_of_prime_pow_zero`, `exists_isTilingPair_of_satisfiesT1_of_satisfiesT2`, `IsTilingPair.satisfiesT1`, `IsTilingPair.satisfiesT2_of_card_primeFactors_le_two`, `isTilingPair_zmod_primePowMulPrime_satisfiesT1_satisfiesT2`, `zmod_primePowMulPrime_tiling_card_and_branchSet`, `crtEquiv` bridges. |
| [ZpnZqMain.lean](Papers/arxiv_2411_02696/ZpnZqMain.lean) | Sec. 3.2 main theorem: `eq_biUnion_prodSlice`, `image_fst_eq_biUnion_prodSlice`, `zpnZq_tiling_card_and_branchSet`, `main1_part1_with_branchSet`, `main1_part1`, `main1_part2_with_branchSet`, `main1_part2`, `main1`. |
| [ZpnZpFourier.lean](Papers/arxiv_2411_02696/ZpnZpFourier.lean) | Sec. 4.1–4.2a: `zpSim_equivalence`, repaired `zpSim_normal_form`, `prodZeroSet_equidistribution_tfae`, `pow_card_dvd_card_of_prodZeroSet`, `card_prodBranchSet_eq_sub_one_or_self`, `card_le_card_of_sub_mem_prodZeroSet`, `zero_one_mem_prodZeroSet_of_forall_notMem`, `gammaCandidates_nonempty`, `gammaOmega_mem_gammaCandidates`, `notMem_prodZeroSet_right_of_lt_gammaOmega`, `mem_prodZeroSet_of_lt_gammaOmega`. |
| [ZpnZpMain.lean](Papers/arxiv_2411_02696/ZpnZpMain.lean) | Sec. 4.2b main theorem: generalized `isPHomogeneousWith_image_fst_of_card_prodBranchSet_eq`, `isPHomogeneousWith_prodSlice_of_gammaOmega_eq`, generalized `isPHomogeneousWith_tiltedSet_of_gammaOmega_lt`, repaired `isPHomogeneousWith_congrSlice_of_gammaOmega_lt`, `gammaOmega_isMin_offBranch`, `eq_gammaOmega_of_isMin_offBranch`, generalized `main2_part1`, `main2_part2`, `main2_part3`, `main2`, `main2_trichotomy`. |
| [Witnesses.lean](Papers/arxiv_2411_02696/Witnesses.lean) | Explicit counterexample/boundary tiles (`ceTileOmega`/`ceTileT`, `ceDegOmega`/`ceDegT`), 5 standing-hypothesis non-vacuity theorems (`nonvacuity_*`), vacuity theorem `main2_part2_literal_vacuous`, and 4 counterexample theorems (`lem2_literal_counterexample`, `lem4_9_literal_counterexample`, `main2_part3_literal_counterexample_slices`, `main2_part3_literal_counterexample_tilted`). |

## Source Correspondence

| Source Label / Section | Lean Declaration(s) | Status |
| :--- | :--- | :--- |
| `\label{Fuglede}` (Sec. 1) | `fugledeConjecture` | Background `Prop` definition |
| Sec. 1, 2.1, 2.2 core defs | `IsTilingPair`, `fourierTransform`, `indicatorFourier`, `fourierZeroSet` | Faithful |
| `\label{lem-traninv}` (Sec. 2.1) | `fourierZeroSet_vadd`, `zmodZeroSet_vadd`, `prodZeroSet_vadd` | Faithful |
| `\label{unit}` (Sec. 2.1) | `mem_fourierZeroSet_zsmul`, `zmodZeroSet_unit_mul_iff`, `prodZeroSet_zpUnitSmul_iff` | Faithful |
| `\label{lem:periodic}` (Sec. 2.1) | `fourierZeroSet_prodSlice_of_forall`, `zmodZeroSet_prodSlice_of_forall` | Faithful |
| `\label{2.6}` (Sec. 2.2) | `isTilingPair_tfae`, `isTilingPair_iff_existsUnique`, `.symm`, `.vadd_*` | Faithful |
| `\label{lemma-replace}` (Sec. 2.2) | `isTilingPair_image_nsmul`, `isTilingPair_image_zsmul`, `isTilingPair_image_zpUnitSmul` | Faithful |
| `\label{lem1}` (Sec. 2.3) | `rootRelationModule_add_mul_pow_eq` | Faithful |
| `\label{2}` (Sec. 2.3) | `exists_perm_modEq_of_sum_exp_eq_zero`, `lem2_literal_counterexample` | Repaired (see Formalization Notes) |
| `\label{fenzhi}` (Sec. 2.3) | `exists_partition_of_sum_exp_eq_zero` | Faithful |
| Sec. 2.4 tree defs & Figs. `1`, `2`, `7`, `sub` | `levelModSet`, `descendantCount`, `IsTreeEdge`, `IsPHomogeneousWith`, `IsPHomogeneous`, `digitSeqEquiv` | Faithful (typo $p^{i-1} \to p^i$ fixed) |
| Example (Sec. 2.4) & Fig. `3` | `example_27_set`, `example_27_isPHomogeneousWith`, `example_27_isPHomogeneous` | Faithful |
| `\label{thm5.4}` (Sec. 2.4) | `multiset_isPHomogeneousWith_of_sum_exp_eq_zero`, `isPHomogeneousWith_of_branchSet_card_eq` | Faithful |
| `\label{homogeneous}` (Sec. 2.4) | `dualDigitTile`, `IsPHomogeneousWith.isTilingPair_dualDigitTile`, `exists_isTilingPair_iff_isPHomogeneous` | Faithful |
| `\label{lem5.1}` (Sec. 3.1) | `aeval_primRoot_setMaskPoly_unit_iff`, `aeval_primRoot_pow_setMaskPoly_iff_cyclotomic_dvd`, `pow_card_dvd_card_of_prime_pow_zero` | Faithful (notation `p^d \in \Z_N` clarified) |
| `[CM99]` & `\label{cor:T1T2}` (Sec. 3.1) | `exists_isTilingPair_of_satisfiesT1_of_satisfiesT2`, `IsTilingPair.satisfiesT1`, `IsTilingPair.satisfiesT2_of_card_primeFactors_le_two`, `isTilingPair_zmod_primePowMulPrime_satisfiesT1_satisfiesT2` | Faithful |
| Lemma (Sec. 3.2) & CRT bridge | `zmod_primePowMulPrime_tiling_card_and_branchSet`, `crtEquiv`, `zpnZq_tiling_card_and_branchSet` | Faithful |
| `\label{main1}` (Sec. 1.2, 3.2) | `main1_part1`, `main1_part2`, `main1` | Faithful |
| `\label{52}` (Sec. 4.1) | `prodZeroSet_equidistribution_tfae` | Faithful |
| Sec. 4.1 orbit normal forms | `zpSim_equivalence`, `zpSim_normal_form` | Repaired (see Formalization Notes) |
| `\label{lem-3.2}` (Sec. 4.1) | `pow_card_dvd_card_of_prodZeroSet`, `pow_card_prodBranchSet_dvd_card` | Faithful (typo $a \in \mathbb{Z}_{p^n} \to \mathbb{Z}_p$ fixed) |
| Lemma (Sec. 4.2) | `card_prodBranchSet_eq_sub_one_or_self` | Faithful |
| `\label{case t-1}` (Sec. 4.2) | `isPHomogeneousWith_image_fst_of_card_prodBranchSet_eq` | Generalized (omits unused tiling & `1 ≤ t ≤ n`) |
| `\label{lem-min}` (Sec. 4.2) | `zero_one_mem_prodZeroSet_of_forall_notMem`, `gammaCandidates_nonempty` | Faithful |
| `\label{lem-min2}` (Sec. 4.2) | `notMem_prodZeroSet_right_of_lt_gammaOmega`, `mem_prodZeroSet_of_lt_gammaOmega` | Faithful |
| `\label{prop4.6}` (Sec. 4.2) | `isPHomogeneousWith_prodSlice_of_gammaOmega_eq` | Faithful |
| `\label{prop4.7}` (Sec. 4.2) | `isPHomogeneousWith_tiltedSet_of_gammaOmega_lt` | Generalized (`1 ≤ t ≤ n`, `.Nodup`) |
| `\label{lem4.9}` & Figs. `4`, `5` (Sec. 4.2) | `isPHomogeneousWith_congrSlice_of_gammaOmega_lt`, `lem4_9_literal_counterexample` | Repaired (see Formalization Notes) |
| `\label{main2}` (Sec. 1.3, 4.2) | `main2_part1`, `main2_part2`, `main2_part3`, `main2`, `main2_trichotomy`, `main2_part2_literal_vacuous`, `main2_part3_literal_counterexample_*` | Repaired (see Formalization Notes; `main2_part1` generalized) |

## Formalization Notes

All references below are to the compiled LaTeX source `p-homogenous1105arxiv.tex` of `arXiv:2411.02696v1`. Every counterexample, vacuity proof, sharp repair, and standing-hypothesis non-vacuity witness below is proved in `Papers/arxiv_2411_02696/` strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Lemma `\label{2}` (`p-homogenous1105arxiv.tex:613–617`, `arXiv:2411.02696v1`)

- **Compiled statement**: Lemma `\label{2}` (citing `[FFS16]`) assumes $(b_0, b_1, \dots, b_{p-1}) \in \mathcal{M}_p$, meaning $\sum_{j=0}^{p-1} b_j \omega_p^j = 0$, and concludes that up to permutation there exists $0 \le r \le p^{n-1} - 1$ such that $b_j \equiv r + j p^{n-1} \pmod{p^n}$ for all $j = 0, \dots, p - 1$.
- **Discrepancy and counterexample**: Membership $(b_0, \dots, b_{p-1}) \in \mathcal{M}_p$ only imposes vanishing of a linear combination of $p$-th roots of unity with weights $b_j$, not vanishing of $\sum_{j=0}^{p-1} e^{2\pi i b_j / p^n}$. In `Papers.arxiv_2411_02696.lem2_literal_counterexample` (`Witnesses.lean`), for every prime $p$ and $n \ge 1$, the constant tuple $b = (1, 1, \dots, 1) \in \mathbb{Z}^p$ satisfies $\sum_{j=0}^{p-1} \omega_p^j = 0$, hence $b \in \mathcal{M}_p$, yet all entries are equal modulo $p^n$ and therefore cannot match $r + j p^{n-1} \pmod{p^n}$ for $j = 0, 1$.
- **Repair**: Replace the hypothesis $(b_0, \dots, b_{p-1}) \in \mathcal{M}_p$ with $\sum_{j=0}^{p-1} e^{2\pi i b_j / p^n} = 0$, which is what Lemma `\label{lem1}` (`Papers.arxiv_2411_02696.rootRelationModule_add_mul_pow_eq`) applies to and what Lemma `\label{fenzhi}` (`p-homogenous1105arxiv.tex:620`) uses directly. Formalized in `Papers.arxiv_2411_02696.exists_perm_modEq_of_sum_exp_eq_zero` (`PHomogeneous.lean`).

### 2. Theorem `\label{main2}`(2) (`p-homogenous1105arxiv.tex:380–381`, `arXiv:2411.02696v1`)

- **Compiled statement**: Theorem `\label{main2}`(2) assumes $|\mathcal{I}_\Omega| = t - 1$ and $(p^j, b) \notin \mathcal{Z}_\Omega$ for every $j \in \{0, 1, \dots, n\} \setminus \mathcal{I}_\Omega$ and $b \in \mathbb{Z}_p^*$.
- **Discrepancy and vacuity**: Because $p^n = 0$ in $\mathbb{Z}_{p^n}$ and $\mathcal{I}_\Omega \subseteq \{0, \dots, n - 1\}$, we always have $n \in \{0, 1, \dots, n\} \setminus \mathcal{I}_\Omega$. By Lemma `\label{lem-min}` (`Papers.arxiv_2411_02696.zero_one_mem_prodZeroSet_of_forall_notMem`, `p-homogenous1105arxiv.tex:939`), if $(p^j, b) \notin \mathcal{Z}_\Omega$ for all $j \in \{0, \dots, n - 1\} \setminus \mathcal{I}_\Omega$ and $b \in \mathbb{Z}_p^*$, then $(0, 1) = (p^n, 1) \in \mathcal{Z}_\Omega$. Hence the candidate set in `p-homogenous1105arxiv.tex:965` is always nonempty (`Papers.arxiv_2411_02696.gammaCandidates_nonempty`), and the literal hypothesis over $\{0, \dots, n\} \setminus \mathcal{I}_\Omega$ is always false. Proved in `Papers.arxiv_2411_02696.main2_part2_literal_vacuous` (`Witnesses.lean`).
- **Repair**: Restrict the universal condition to $j \in \{0, 1, \dots, n - 1\} \setminus \mathcal{I}_\Omega$ (matching Lemma `\label{lem-min}` and the dichotomy $\gamma_\Omega = n$ vs. $\gamma_\Omega < n$ at `p-homogenous1105arxiv.tex:1006`). Formalized in `Papers.arxiv_2411_02696.main2_part2` and `Papers.arxiv_2411_02696.main2` (`ZpnZpMain.lean`), with non-vacuity witnessed by `Papers.arxiv_2411_02696.nonvacuity_zpnZp_case2_repaired` on `ceDegOmega`, `ceDegT` in $\mathbb{Z}/4\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ (`Witnesses.lean`).

### 3. Theorem `\label{main2}`(3) and Lemma `\label{lem4.9}` (`p-homogenous1105arxiv.tex:382–387, 1060–1063, 1133–1134`, `arXiv:2411.02696v1`)

Two minor index/modulus discrepancies appear in `\label{main2}`(3) and `\label{lem4.9}`:

- **3a. Inclusion of $j_0 = n$ in $\{0, 1, \dots, n\} \setminus \mathcal{I}_\Omega$**: Theorem `\label{main2}`(3) defines $j_0$ as the minimal index in $\{0, 1, \dots, n\} \setminus \mathcal{I}_\Omega$ for which $(p^{j_0}, b_0) \in \mathcal{Z}_\Omega$ for some $b_0 \in \mathbb{Z}_p^*$, and forms $\widetilde{\Omega} = \{x + b_0 y p^{n - j_0 - 1} : (x, y) \in \Omega\} \subseteq \mathbb{Z}_{p^n}$ with $|\widetilde{\Omega}| = p^t$. When no $j < n$ outside $\mathcal{I}_\Omega$ admits $(p^j, b_0) \in \mathcal{Z}_\Omega$, Lemma `\label{lem-min}` forces $j_0 = \gamma_\Omega = n$; at $j_0 = n$, $n - j_0 - 1 = -1$ leaves $p^{n - j_0 - 1}$ undefined as an integer, and this regime belongs to Case (2). In `Papers.arxiv_2411_02696.main2_part3_literal_counterexample_tilted` (`Witnesses.lean`), the tiling pair `ceDegOmega` $= \{(0, 0), (1, 0), (0, 1), (3, 1)\}$, `ceDegT` $= \{(0, 0), (2, 0)\} \subseteq \mathbb{Z}/4\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ ($p = 2, n = 2, t = 2$) has $\mathcal{I}_{\Omega_{\mathrm{deg}}} = \{1\}$ and minimal candidate $j_0 = 2 = n$ (with $b_0 = 1$), yet under natural-number truncation $n - j_0 - 1 = 0$ the tilted image collapses to $\{0, 1\}$ of cardinality $2 \ne 2^2$. Restricting the off-branch existence condition and minimal index $j_0$ to $\{0, 1, \dots, n - 1\} \setminus \mathcal{I}_\Omega$ guarantees $j_0 = \gamma_\Omega < n$ (`Papers.arxiv_2411_02696.gammaOmega_isMin_offBranch`).
- **3b. Congruent-slice modulus $p^{n - j_0 - 1}$ vs. $p^{n - j_0}$**: Both Theorem `\label{main2}`(3) (`p-homogenous1105arxiv.tex:386–387`) and Lemma `\label{lem4.9}` (`p-homogenous1105arxiv.tex:1061–1062, 1133–1134`) write
  $$\Omega_{x,y} = \{x' \in \mathbb{Z}_{p^n} : (x', y) \in \Omega \text{ and } x' \equiv x \pmod{p^{n - j_0 - 1}}\}$$
  and state that these sets are $p$-homogeneous with branched level set $n - 1 - \{i \in \mathcal{I}_\Omega : i < \gamma_\Omega\}$ (or a common branched level set in `\label{main2}`(3)). In `Witnesses.lean`, the explicit tiling pair `ceTileOmega` $= \{(0, 0), (1, 0), (2, 0), (1, 1)\}$, `ceTileT` $= \{(0, 0), (4, 0), (2, 1), (6, 1)\} \subseteq \mathbb{Z}/8\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ ($p = 2, n = 3, t = 2$) satisfies $|\Omega_{\mathrm{ce}}| = 4 = 2^2$, $\mathcal{I}_{\Omega_{\mathrm{ce}}} = \{2\}$, and $j_0 = \gamma_{\Omega_{\mathrm{ce}}} = 1 < 3$ (witnessed by $(2^1, 1) \in \mathcal{Z}_{\Omega_{\mathrm{ce}}}$), so $\{i \in \mathcal{I}_{\Omega_{\mathrm{ce}}} : i < 1\} = \emptyset$. Under modulus $2^{3 - 1 - 1} = 2$, the literal slice at $(0, 0)$ is $\{0, 2\}$ (cardinality $2 \ne 1$, refuting literal `\label{lem4.9}` in `Papers.arxiv_2411_02696.lem4_9_literal_counterexample`), while the literal slice at $(1, 0)$ is $\{1\}$ (cardinality $1$, so no common branched level set exists for all literal slices, proved in `Papers.arxiv_2411_02696.main2_part3_literal_counterexample_slices`). As confirmed by Figures `\ref{fig:4}` and `\ref{fig:5}`, the hyperplane $H((p^{\gamma_\Omega}, \alpha), k)$ determines the blue branching edges descending from level $n - \gamma_\Omega - 1$ to level $n - \gamma_\Omega$, so fixing a branch below that level requires fixing the residue modulo $p^{n - \gamma_\Omega}$ (not $p^{n - \gamma_\Omega - 1}$), leaving free precisely the branched levels $n - 1 - i$ with $i \in \mathcal{I}_\Omega$ and $i < \gamma_\Omega$. Using `congrSlice` modulo $p^{n - j_0}$ (with $j_0 < n$), both Lemma `\label{lem4.9}` (`Papers.arxiv_2411_02696.isPHomogeneousWith_congrSlice_of_gammaOmega_lt`) and Theorem `\label{main2}`(3) (`Papers.arxiv_2411_02696.main2_part3`, `Papers.arxiv_2411_02696.main2`) hold unconditionally, with non-vacuity witnessed by `Papers.arxiv_2411_02696.nonvacuity_zpnZp_case3_repaired`.

### 4. Proposition `\label{prop4.7}` (`p-homogenous1105arxiv.tex:1030–1035, 1042`, `arXiv:2411.02696v1`)

Proposition `\label{prop4.7}` states $1 \le t \le n - 1$, although Theorem `\label{main2}`(3) invokes it whenever $|\Omega| = p^t$ ($1 \le t \le n$) and $\gamma_\Omega < n$, and line 1042 treats $\widetilde{\Omega}$ as a multiset without proving multiplicity-freeness. `Papers.arxiv_2411_02696.isPHomogeneousWith_tiltedSet_of_gammaOmega_lt` (`ZpnZpMain.lean`) proves the full range $1 \le t \le n$, `(tiltedSet ...).card = p ^ t`, `(tiltedMultiset ...).Nodup`, and $p$-homogeneity with branched level set $n - 1 - (\mathcal{I}_\Omega \cup \{\gamma_\Omega\})$.

### 5. Additional Minor Typographic and Domain Notes

1. **Sec. 4.1 orbit normal forms (`p-homogenous1105arxiv.tex:872`)**: The text writes the $\sim$-equivalence class representatives as "$(1, 0), (c, p^i)$ for all $c \in \mathbb{Z}_{p^n} \times \mathbb{Z}_p$ and $i \in \{0, 2, \dots, n - 1\}$", omitting $0 = (0, 0)$ and $(0, 1)$, omitting index $i = 1$, reversing $(p^i, c)$, and typing $c \in \mathbb{Z}_{p^n} \times \mathbb{Z}_p$ instead of $c \in \mathbb{Z}_p$. Formalized cleanly as `Papers.arxiv_2411_02696.zpSim_normal_form` (`ZpnZpFourier.lean`): every $u \in \mathbb{Z}_{p^n} \times \mathbb{Z}_p$ is $0$, $\sim (0, 1)$, or $\sim (p^i, c)$ for some $0 \le i < n$ and $c \in \mathbb{Z}_p$.
2. **Standing non-triviality bound $1 \le t \le n$ in Theorem `\label{main2}` (`p-homogenous1105arxiv.tex:367`)**: While `p-homogenous1105arxiv.tex:354, 889` assumes $1 \le t \le n$ (and Section 4.2 writes $|\mathcal{I}_\Omega| = t - 1$), the theorem display omits $1 \le t \le n$. The formalization carries explicit hypotheses `ht1 : 1 ≤ t` and `htn : t ≤ n` (needed e.g. at $t = 0$, where natural-number `t - 1 = 0` would overlap Case (1)).
3. **Tree level indexing in Section 2.4 (`p-homogenous1105arxiv.tex:654–656`)**: Items (1) and (2) write "every vertex in $C_{\bmod p^{i-1}}$" when defining branching at level $i \in \{0, \dots, n - 1\}$, whereas `p-homogenous1105arxiv.tex:634–647` and Figures `\ref{fig:1}`, `\ref{fig:2}`, `\ref{fig:3}`, `\ref{fig:7}` branch from level $i$ ($C_{\bmod p^i}$) to level $i + 1$ ($C_{\bmod p^{i+1}}$). Formalized with $C_{\bmod p^i} \to C_{\bmod p^{i+1}}$ (`IsTreeEdge`, `descendantCount`, `IsPHomogeneousWith`).
4. **Local notation typos in definitions and statements**:
   - `p-homogenous1105arxiv.tex:285`: writes "$J \in \{0, 1, 2, \dots, n - 1\} \setminus I$" instead of $J = \{0, 1, 2, \dots, n - 1\} \setminus I$.
   - `p-homogenous1105arxiv.tex:744` (`\label{lem5.1}`(3)): writes "$p^d \in \mathbb{Z}_N$" for prime-power divisors $p^d \mid N$ ($1 \le d \le v_p(N)$), formalized via `Finset.Icc 1 (N.factorization p)`.
   - `p-homogenous1105arxiv.tex:801`: writes $f(x, y)$ instead of $f(u, v)$ inside $\sum_{(u,v) \in \mathbb{Z}_{p^n} \times \mathbb{Z}_q} \dots$
   - `p-homogenous1105arxiv.tex:881`: writes $a \in \mathbb{Z}_{p^n}$ instead of $a \in \mathbb{Z}_p$ for the second coordinate in $\mathbb{Z}_{p^n} \times \mathbb{Z}_p$.
   - `p-homogenous1105arxiv.tex:956–957` (`\label{lem-min}` proof): writes $1 \le j < l$ instead of $0 \le j < l$.
   - `p-homogenous1105arxiv.tex:1051` (`\label{prop4.7}` proof): writes $\Omega_b = \{x \in \mathbb{Z}_{p^n} : (x, b) \in \mathbb{Z}_{p^n} \times \mathbb{Z}_p\}$ instead of $(x, b) \in \Omega$.
5. **Standing-hypothesis non-vacuity (`Witnesses.lean`)**: All five parameter regimes of the main results are jointly inhabited by explicit non-degenerate tiles in `Papers.arxiv_2411_02696.nonvacuity_zpnZq_tile_pow`, `Papers.arxiv_2411_02696.nonvacuity_zpnZq_tile_pow_mul`, `Papers.arxiv_2411_02696.nonvacuity_zpnZp_case1`, `Papers.arxiv_2411_02696.nonvacuity_zpnZp_case2_repaired`, and `Papers.arxiv_2411_02696.nonvacuity_zpnZp_case3_repaired`.
