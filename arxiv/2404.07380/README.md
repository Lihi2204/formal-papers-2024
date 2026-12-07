# Strong Bounds for Skew-Corner-Free Sets (`arXiv:2404.07380`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source audited: `ostuni_2025.tex` (*Strong Bounds for Skew-Corner-Free Sets*, Michael Jaber, Shachar Lovett, Anthony Ostuni, `arXiv:2404.07380`, *Discrete Analysis* 2025:20, published 30 September 2025, DOI `10.19086/da.144040`).

### Substantiated Statement Repairs (with Compiled Counterexamples)

#### 1. Parity restriction missing in finite-field decoupling (`lem:decoupling_ff`, `ostuni_2025.tex:494-500`)
- **Statement in source**: Lemma `lem:decoupling_ff` is stated for any integer $p \ge 1$ and arbitrary real-valued functions $\{f_g\}_{g \in S}$.
- **Counterexample**: At odd $p = 1$, the inequality $\|\sum_{g \in S} f_g \circ f_g^g\|_1 \le \|\sum_{g \in S} f_g \circ f_g\|_1$ is false for real-valued functions because the odd-power Fourier expansion can exhibit destructive cancellation when all phases are $1$ vs. nontrivial phases $\chi_\alpha(g)$. Formalized under standard Lean axioms on $G = \mathbb{Z}/4\mathbb{Z}$, $S = \{0, 1\}$, $p = 1$ in `Papers.arxiv_2404_07380.decoupling_ff_odd_counterexample` ([FiniteFieldBounds.lean](Papers/arxiv_2404_07380/FiniteFieldBounds.lean)).
- **Sharp repair**: Require `Even p` (matching the proof's application of Hölder/Fourier positivity and satisfied throughout Section 3 and Section 4 by picking even $p = 2 \max(1, \lceil d \rceil)$). Formalized in `expectLpNorm_sum_diffConv_translateFun_le` ([FiniteField.lean](Papers/arxiv_2404_07380/FiniteField.lean)) and `expectLpNormWeighted_sum_diffConv_translateFun_le` ([AbelianUnbalance.lean](Papers/arxiv_2404_07380/AbelianUnbalance.lean)).

#### 2. Field-size dependence in $q^{2n - \Omega(n^{1/9})}$ (`thm:corners_bounds_ff`, `ostuni_2025.tex:129-131, 449`)
- **Statement in source**: Theorem `thm:corners_bounds_ff` writes that for any prime power $q$, any skew-corner-free subset of $\mathbb{F}_q^n \times \mathbb{F}_q^n$ has size at most $q^{2n - \Omega(n^{1/9})}$, where Section 2 (`ostuni_2025.tex:148`) defines $\Omega(\cdot)$ without subscripts to suppress absolute constants independent of all parameters.
- **Counterexample**: A universal constant $c > 0$ independent of $q$ cannot hold in $q^{2n - c n^{1/9}}$: at $n = 1$ and prime $q = p$, Behrend/Beker-type sphere-and-inner-product constructions yield skew-corner-free subsets of $\mathbb{F}_p \times \mathbb{F}_p$ of size $p^{2 - o(1)}$ (specifically $\ge p^{2 - 5/k} / O_k(1)$ for every fixed $k \ge 1$). Formalized under standard Lean axioms via base-$2m$ embedding and Bertrand's postulate in `Papers.arxiv_2404_07380.corners_bounds_ff_universal_const_counterexample` ([FiniteFieldBounds.lean](Papers/arxiv_2404_07380/FiniteFieldBounds.lean)). Additionally, line 449 of the proof in `ostuni_2025.tex` writes $|V|^4 \ge 2^{-\Omega(d^9)} |\mathbb{F}_q^n|^4$ rather than $|V|^4 = q^{-O(d^9)} |\mathbb{F}_q^n|^4$.
- **Sharp repair**: The proof establishes $|A| \le 2^{-c_0 n^{1/9}} q^{2n} = q^{2n - (c_0 / \log_2 q) n^{1/9}}$ for a universal constant $c_0 > 0$ (comparing $|V|^4$ directly against $|V|^3$ rather than $|\mathbb{F}_q^n|^3$). Both forms are formalized in `skewCornerFree_card_le_rpow_ff` and `skewCornerFree_card_le_q_pow_ff` ([FiniteFieldBounds.lean](Papers/arxiv_2404_07380/FiniteFieldBounds.lean)).

#### 3. Missing `+ 1` in Bohr-set almost periodicity (`thm:almostperiod`, `ostuni_2025.tex:1022-1035`)
- **Statement in source**: Theorem `thm:almostperiod` (citing Schoen–Sisask 2016, Theorem 5.4 / Bloom–Sisask 2023, Theorem 17) assumes regular rank-$r$ Bohr sets $B, B' \subseteq G$ with $M_1 \subseteq B$, $M_2 \subseteq B'$ of relative densities $2^{-d_1}$ and $2^{-d_2}$, and $|S| \le 2|B|$, and asserts a regular sub-Bohr set $B'' \le B'$ with density bound $\mu(B'') \ge \exp(-O_\varepsilon((d_1^3 d_2 + r)(d_1 + d_2 + \log r))) \mu(B')$, omitting the additive $+1$ inside $1 + d_1 + d_2 + \log r$ at line 1029 (and not explicitly writing the sub-Bohr assumption $B' \le B$ of Schoen–Sisask / Bloom–Sisask, which holds where applied at `ostuni_2025.tex:1059` via $C'' = C'_\sigma \le C'$; note that $\phi \in [0, 2]$ is already part of the paper's standing Bohr-set definition at `ostuni_2025.tex:239`, and $0 \le d_1, d_2$ follows from $M_1 \subseteq B$ and $M_2 \subseteq B'$).
- **Counterexample**: On $G = \mathbb{Z}/11\mathbb{Z}$ with the regular rank-$1$ Bohr set $B = B' = \mathrm{zmodElevenRegularBohr} = \{0, 1, -1\}$ (width $7/10 \in [0, 2]$), $M_1 = M_2 = B$ (so $d_1 = d_2 = 0$), and $S = \{0\}$ ($|S| = 1 \le 2|B| = 6$), all hypotheses hold while $d_1 + d_2 + \log r = 0$ forces $\exp(-C \cdot 0) = 1$ for every $C \in \mathbb{R}$. Any $B'' \le B'$ satisfying the omitted-$+1$ lower bound $|B''| \ge |B'|$ must equal $B'$, yet $|\langle \mu_{B'} * \mu_{B'} \circ \mu_{B'}, 1_{\{0\}} \rangle - \langle \mu_{B'} \circ \mu_{B'}, 1_{\{0\}} \rangle| = |7/27 - 1/3| = 2/27 > 1/100$. Formalized under standard Lean axioms in `AddChar.bohrAlmostPeriodicity_missing_add_one_sharpness` ([AlmostPeriodicity.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Additive/AlmostPeriodicity.lean)).
- **Sharp repair**: Replace $(d_1 + d_2 + \log r)$ by $(1 + d_1 + d_2 + \log r)$ (together with the standing Bohr-set/sub-Bohr conditions $B' \le B$, $\phi_B \le 2$, and $0 \le d_1, d_2$), formalized in `AddChar.bohrAlmostPeriodicity_pillar` and instantiated via width capping (`capBohr`) in [AbelianGroup.lean](Papers/arxiv_2404_07380/AbelianGroup.lean).

#### 4. Convolution vs. difference-convolution sign for non-symmetric $B$ (`cor:robust_witness_int`, `ostuni_2025.tex:998-1016`)
- **Statement in source**: Corollary `cor:robust_witness_int` takes arbitrary subsets $B, B' \subseteq G$ with $\|\mu_f\|_{p(\mu_B * \mu_{B'})} \ge (1 + \varepsilon) \mu(R)^{-1}$ and concludes that there exist $M_1 \subseteq B$, $M_2 \subseteq B'$ satisfying $\langle \mu_{M_1} \circ \mu_{M_2}, 1_S \rangle \ge 1 - \varepsilon / 4$.
- **Counterexample**: Because $\mu_B * \mu_{B'}$ is supported on $B + B'$ whereas $\mu_{M_1} \circ \mu_{M_2}$ is supported on $M_2 - M_1 \subseteq B' - B$, the difference-convolution conclusion fails for non-symmetric $B$: on $G = \mathbb{Z}/5\mathbb{Z}$ with $R = G$, $C = \{0\}$, $A_0 = \{0, 2\}$, $B = \{1\}$, $B' = \{2\}$, $\varepsilon = 1/8$, and $p = 1$, we have $\|\mu_f\|_{1(\mu_B * \mu_{B'})} = \mu_f(3) = 5/4 \ge 9/8$ while $1 \notin S$ (since $\mu_f(1) = 0$), so every $M_1 \subseteq B$ and $M_2 \subseteq B'$ gives $\langle \mu_{M_1} \circ \mu_{M_2}, 1_S \rangle = 0 < 31/32$. Formalized under standard Lean axioms in `Papers.arxiv_2404_07380.robust_witness_int_nonsym_counterexample` ([AbelianGroup.lean](Papers/arxiv_2404_07380/AbelianGroup.lean)).
- **Sharp repair**: For arbitrary nonempty $B, B' \subseteq G$, `bohr_robust_witness` proves the exact convolution conclusion $\langle \mu_{M_1} * \mu_{M_2}, 1_S \rangle \ge 1 - \varepsilon / 4$ directly from `exists_sifted_subsets_diagConvSum` (with zero auxiliary hypotheses); and whenever $B$ is symmetric (`-B = B`, as holds for every Bohr set $B = C'$ in `thm:strucvspseudo`), `bohr_robust_witness_of_symm` yields the literal difference-convolution conclusion $\langle \mu_{M_1} \circ \mu_{M_2}, 1_S \rangle \ge 1 - \varepsilon / 4$ ([AbelianGroup.lean](Papers/arxiv_2404_07380/AbelianGroup.lean)).

### Minor Proof-Text & Notation Slips Repaired During Formalization

- **`lem:inftospread` (`ostuni_2025.tex:368`)**: writes $\varepsilon \in (0, 1)$ in place of $\delta \in (0, 1)$ (`expectLinfNorm_expectConv_le_of_isSimSpreadBohr` in [SpreadSets.lean](Papers/arxiv_2404_07380/SpreadSets.lean)).
- **`lem:nonuniform_ff` / `lem:nonuniform` (`ostuni_2025.tex:488, 789, 833, 837`)**: line 488 sets $p = \lceil d \rceil$ (which vanishes at $d = 0$, whereas $p = 2 \max(1, \lceil d \rceil)$ is always even and $\ge 2$); line 833 writes $\|D'\|_{1(\mu_C)} = \mathbb{E}_C[D']^{-1} \ge 2^{-d}$ instead of $\|D'\|_{1(\mu_C)} = \mathbb{E}_C[D'] \ge 2^{-d}$; line 837 writes $2^{d/p} \ge 3/2$ instead of $2^{d/p} \le 3/2$ (`expectInner_normalizedDensity_sub_le_or_expectLpNorm_ge` in [FiniteField.lean](Papers/arxiv_2404_07380/FiniteField.lean), `bohr_nonuniform` in [AbelianUnbalance.lean](Papers/arxiv_2404_07380/AbelianUnbalance.lean)).
- **`thm:usingoddmoments` (`ostuni_2025.tex:970`)**: omits the $\varepsilon$ factor in the $L^\infty(\mathrm{supp}(\nu))$ bound $\frac{1}{4}\mu(R)^{-1}$ (should be $\frac{\varepsilon}{4}\mu(R)^{-1}$ to combine with $1 + \frac{\varepsilon}{2}$ and obtain $1 + \frac{\varepsilon}{4}$; handled in `bohr_unbalancing_of_centered` in [AbelianUnbalance.lean](Papers/arxiv_2404_07380/AbelianUnbalance.lean)).
- **`thm:strucvspseudo` (`ostuni_2025.tex:1102`)**: the final density display in the proof omits the trailing $\mu(R)$ factor that is present in the theorem statement at line 757 (`bohr_struc_vs_pseudo` in [AbelianGroup.lean](Papers/arxiv_2404_07380/AbelianGroup.lean)).

## Source & Attribution

- **Title**: *Strong Bounds for Skew-Corner-Free Sets*
- **Author(s)**: Michael Jaber, Shachar Lovett, Anthony Ostuni
- **Copyright**: Copyright © 2025 Michael Jaber, Shachar Lovett, Anthony Ostuni (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.07380 (`arXiv:2404.07380v3`); *Discrete Analysis* 2025:20 (published 30 September 2025, DOI `10.19086/da.144040`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical definitions, lemmas, propositions, theorems, and corollaries of Jaber, Lovett, and Ostuni (*Strong Bounds for Skew-Corner-Free Sets*, `arXiv:2404.07380`, compiled source `ostuni_2025.tex`), proving:

- **Finite-field bound (`thm:corners_bounds_ff`)**: any skew-corner-free subset $A \subseteq E \times E$ of an $n$-dimensional vector space over $\mathbb{F}_q$ satisfies
  $$|A| \le 2^{-c_0 n^{1/9}} q^{2n} = q^{2n - (c_0 / \log_2 q) n^{1/9}}$$
  for an absolute constant $c_0 > 0$.
- **Finite abelian group & integer bounds (`thm:corner_bounds_Abelian`, `thm:corners_bounds_int`)**: any skew-corner-free subset $A \subseteq G \times G$ of a finite additive abelian group satisfies $|A| \le \exp(-c \log^{1/12} |G|) |G|^2$, and any skew-corner-free subset $A \subseteq [n] \times [n]$ satisfies $|A| \le \exp(-c \log^{1/12} n) n^2$, for an absolute constant $c > 0$.

All declarations in `Papers/arxiv_2404_07380/` lie strictly inside `namespace Papers.arxiv_2404_07380`.

## Repository Modules

### Paper Modules (`Papers/arxiv_2404_07380/`)

- Root entrypoint: [Papers/arxiv_2404_07380.lean](Papers/arxiv_2404_07380/)
- [Defs.lean](Papers/arxiv_2404_07380/Defs.lean): skew-corner definitions, link to Mathlib `IsCornerFree`, column slices, horizontal/vertical shift invariance, analytic counting identities, Fourier power-convolution identity $\widehat{f^p} = \widehat{f}^{(p)}$, and weighted $L^p(\nu)$ norm helpers.
- [SpreadSets.lean](Papers/arxiv_2404_07380/SpreadSets.lean): `(r, λ)`-spreadness and `(r, δ, λ)`-simultaneous spreadness in vector spaces and Bohr sets, $L^\infty$ convolution bounds, and non-degenerate witnesses on `ZMod 11` and `Fin 3 → ZMod 2`.
- [Sifting.lean](Papers/arxiv_2404_07380/Sifting.lean): exact dependent random choice sifting (`exists_sifted_subsets_exact`, Bloom–Sisask Lemma 8) and the general product-group robust witness lemma (`exists_sifted_subsets_diagConvSum`).
- [FiniteField.lean](Papers/arxiv_2404_07380/FiniteField.lean): iterative subspace spreadness, finite-field non-uniformity, even-power Fourier decoupling, unbalancing, uniform-ambient robust witnesses, almost periodicity, and finite-field structure vs. pseudorandomness.
- [FiniteFieldBounds.lean](Papers/arxiv_2404_07380/FiniteFieldBounds.lean): main finite-field theorems (`skewCornerFree_card_le_rpow_ff`, `skewCornerFree_card_le_q_pow_ff`) and compiling standard-axiom counterexamples and boundary witnesses for Section 3.
- [AbelianSpread.lean](Papers/arxiv_2404_07380/AbelianSpread.lean): iterative Bohr-set simultaneous spreadness (`exists_bohr_isSimSpreadBohr`).
- [AbelianUnbalance.lean](Papers/arxiv_2404_07380/AbelianUnbalance.lean): Bohr non-uniformity, regular-Bohr Fourier decoupling (`expectLpNormWeighted_sum_diffConv_translateFun_le`), spectral-moment unbalancing, and `bohr_unbalancing`.
- [AbelianGroup.lean](Papers/arxiv_2404_07380/AbelianGroup.lean): Bohr robust witnesses (`bohr_robust_witness`, `bohr_robust_witness_of_symm`, `robust_witness_int_nonsym_counterexample`), translated Bohr density increment (`bohr_density_increment`), and Bohr structure vs. pseudorandomness (`bohr_struc_vs_pseudo`).
- [IntegerCase.lean](Papers/arxiv_2404_07380/IntegerCase.lean): main bounds for arbitrary finite abelian groups (`skewCornerFree_card_le_exp_abelian`) and integer intervals (`skewCornerFree_card_le_exp_Ico`, `skewCornerFree_card_le_exp_Icc`).

### Shared Mathematical Prerequisites (`PaperLib/Combinatorics/Additive/`)

Paper-independent additive combinatorics prerequisites live in concrete `PaperLib` modules:

- [RegularBohr.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Additive/RegularBohr.lean): `AddChar.BohrSpec`, dilates, sub-Bohr order, regularity (`IsRegular`), and `ZMod 11` regular/non-regular witnesses.
- [BohrDilationBound.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Additive/BohrDilationBound.lean): Bohr dilation lower bound $|B_\rho| \ge (\rho/4)^{\mathrm{rk}(B)} |B|$ (`card_dilate_ge`).
- [BourgainRegularBohr.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Additive/BourgainRegularBohr.lean): Bourgain's regular dilation theorem (`exists_regular_dilate`).
- [BohrConvolution.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Additive/BohrConvolution.lean): discrete $L^p(\nu)$, convolutions, spectral non-negativity, and Bloom–Sisask Lemmas 4.5–4.6 (`AddChar.BohrSpec.le_two_mul_expectConv_dilate`, `AddChar.BohrSpec.expectLpNorm_one_expectConv_sub_le`, `AddChar.BohrSpec.abs_expectInner_expectConv_sub_le`).
- [SpectralMoments.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Additive/SpectralMoments.lean): Bloom–Sisask (2023) Lemma 7 (`exists_expectLpNormWeighted_add_one_ge`).
- [AlmostPeriodicity.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Additive/AlmostPeriodicity.lean): registered external almost-periodicity pillars (`AddChar.finiteFieldAlmostPeriodicity_pillar`, `AddChar.bohrAlmostPeriodicity_pillar`), corollaries, and standard-axiom sharpness witnesses.

## Source Correspondence

| Source Reference (`ostuni_2025.tex`) | Formal Declaration | Location |
|---|---|---|
| Skew corners & corners link (`sec:background`) | `IsSkewCorner`, `IsSkewCornerFree`, `isCornerFree_of_isSkewCornerFree` | [Defs.lean](Papers/arxiv_2404_07380/Defs.lean) |
| `obs:shift` | `skewCornerCount_hShift`, `skewCornerCount_vShift` | [Defs.lean](Papers/arxiv_2404_07380/Defs.lean) |
| `lem:corners_count`, `lem:normalized_corners_count` | `corners_count`, `normalized_corners_count` | [Defs.lean](Papers/arxiv_2404_07380/Defs.lean) |
| `obs:subbohrdil` | `subBohr_dilate_le_and_subset` | [SpreadSets.lean](Papers/arxiv_2404_07380/SpreadSets.lean) |
| `lem:regular_dilation`, `lem:bohrsize` | `BohrSpec.exists_regular_dilate`, `BohrSpec.card_dilate_ge` | `PaperLib` (`BourgainRegularBohr`, `BohrDilationBound`) |
| `lem:boundingWithDilation`, `lem:BohrConv`, `cor:approxbohr` | `BohrSpec.le_two_mul_expectConv_dilate`, `BohrSpec.expectLpNorm_one_expectConv_sub_le`, `BohrSpec.abs_expectInner_expectConv_sub_le` | `PaperLib` (`BohrConvolution`) |
| `def:og_spread`, `def:sim_spread_ff`, `def:sim_spread_int` | `IsSpreadFF`, `IsSimSpreadFF`, `IsSimSpreadSubspace`, `IsSimSpreadBohr` | [SpreadSets.lean](Papers/arxiv_2404_07380/SpreadSets.lean) |
| `lem:inftospread_ff`, `lem:inftospread` | `expectLinfNorm_expectConv_le_of_isSimSpreadFF`, `expectLinfNorm_expectConv_le_of_isSimSpreadBohr` | [SpreadSets.lean](Papers/arxiv_2404_07380/SpreadSets.lean) |
| `lem:spreadness_ff` | `exists_subspace_isSimSpreadSubspace` | [FiniteField.lean](Papers/arxiv_2404_07380/FiniteField.lean) |
| `lem:nonuniform_ff` | `expectInner_normalizedDensity_sub_le_or_expectLpNorm_ge` | [FiniteField.lean](Papers/arxiv_2404_07380/FiniteField.lean) |
| `lem:decoupling_ff` | `expectLpNorm_sum_diffConv_translateFun_le` | [FiniteField.lean](Papers/arxiv_2404_07380/FiniteField.lean) |
| `lem:oddmoments`, `cor:unbalancing_ff` | `AddChar.exists_expectLpNormWeighted_add_one_ge`, `exists_expectLpNorm_normalizedDensity_diagConvSum_ge` | `SpectralMoments`, [FiniteField.lean](Papers/arxiv_2404_07380/FiniteField.lean) |
| `lem:sifting`, `lem:robust_witness_gen`, `cor:robust_witness_ff` | `exists_sifted_subsets_exact`, `exists_sifted_subsets_diagConvSum`, `exists_sifted_subsets_diagConvSum_univ` | [Sifting.lean](Papers/arxiv_2404_07380/Sifting.lean), [FiniteField.lean](Papers/arxiv_2404_07380/FiniteField.lean) |
| `thm:periodicity_ff`, `cor:periodicity_ff` | `AddChar.finiteFieldAlmostPeriodicity_pillar`, `exists_subspace_expectInner_expectConv_diffConv_ge_half` | `AlmostPeriodicity`, [FiniteField.lean](Papers/arxiv_2404_07380/FiniteField.lean) |
| `thm:strucvspseudo_ff` | `strucvspseudo_ff` | [FiniteField.lean](Papers/arxiv_2404_07380/FiniteField.lean) |
| `thm:corners_bounds_ff` | `skewCornerFree_card_le_rpow_ff`, `skewCornerFree_card_le_q_pow_ff` | [FiniteFieldBounds.lean](Papers/arxiv_2404_07380/FiniteFieldBounds.lean) |
| `lem:simul-spread` | `exists_bohr_isSimSpreadBohr` | [AbelianSpread.lean](Papers/arxiv_2404_07380/AbelianSpread.lean) |
| `lem:nonuniform` | `bohr_nonuniform` | [AbelianUnbalance.lean](Papers/arxiv_2404_07380/AbelianUnbalance.lean) |
| `lem:settoconvolve`, `cor:usedecoupling` | `expectLpNormWeighted_sum_diffConv_translateFun_le`, `bohr_decoupling_centered` | [AbelianUnbalance.lean](Papers/arxiv_2404_07380/AbelianUnbalance.lean) |
| `thm:usingoddmoments`, `lem:unbalancing_int` | `bohr_unbalancing_of_centered`, `bohr_unbalancing` | [AbelianUnbalance.lean](Papers/arxiv_2404_07380/AbelianUnbalance.lean) |
| `cor:robust_witness_int` | `bohr_robust_witness`, `bohr_robust_witness_of_symm` | [AbelianGroup.lean](Papers/arxiv_2404_07380/AbelianGroup.lean) |
| `thm:almostperiod`, `cor:density_increment` | `AddChar.bohrAlmostPeriodicity_pillar`, `bohr_density_increment` | `AlmostPeriodicity`, [AbelianGroup.lean](Papers/arxiv_2404_07380/AbelianGroup.lean) |
| `thm:strucvspseudo` | `bohr_struc_vs_pseudo` | [AbelianGroup.lean](Papers/arxiv_2404_07380/AbelianGroup.lean) |
| `thm:corner_bounds_Abelian` | `skewCornerFree_card_le_exp_abelian` | [IntegerCase.lean](Papers/arxiv_2404_07380/IntegerCase.lean) |
| `thm:corners_bounds_int` | `skewCornerFree_card_le_exp_Ico`, `skewCornerFree_card_le_exp_Icc` | [IntegerCase.lean](Papers/arxiv_2404_07380/IntegerCase.lean) |
