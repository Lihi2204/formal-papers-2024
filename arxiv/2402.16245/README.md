# Random Staircase Generator Matrix Codes: Performance Analysis and Construction

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Qianfan Wang, Yiwen Wang, Yixin Wang, Jifan Liang, and Xiao Ma, *Random Staircase Generator Matrix Codes: Performance Analysis and Construction* (`arXiv:2402.16245v2`).

## Formalization Notes

The notes below record three mathematical discrepancies identified in `Random_Staircase_Generator_Matrix_Code_Ensembles.tex` (`arXiv:2402.16245v2`), together with compiling counterexamples and repaired formalizations in [`ErrataChecks.lean`](Papers/arxiv_2402_16245/ErrataChecks.lean).

### 1. Algorithm 1 Row-Index Update in `RowReduction(ℓ)`

- **Source location**: Section III-A, Algorithm 1 (line 630).
- **Note**: Inside `RowReduction(ℓ)` (`for i = ℓ - 1, ℓ - 2, ..., 0`), when `\widetilde{G}(ℓ, i) = 1`, the pseudocode updates `\widetilde{G}(ℓ, :) \leftarrow \widetilde{G}(ℓ, :) + G(ℓ, :)`, adding row `ℓ` to itself instead of adding row `i` (`+ G(i, :)`). Adding row `ℓ` to itself over $\mathbb{F}_2$ zeros out all entries of row `ℓ` rather than eliminating column `i` while preserving the diagonal `1` at `(ℓ, ℓ)`.
- **Counterexample**: On the $2 \times 2$ lower-triangular staircase generator matrix $G = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$ with profile $\bm{w} = (1, 1)$ (`errataCounterexampleGenMatrix2x2`), the literal update yields $\begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix} \ne \mathbf{I}_2$ (`algorithm1Literal_ne_one_counterexample` in [`ErrataChecks.lean`](Papers/arxiv_2402_16245/ErrataChecks.lean)).
- **Amended formalization**: Using row `i` (`row + G' ⟨idx, h⟩` in `parallelGE` in [`Decoding.lean`](Papers/arxiv_2402_16245/Decoding.lean)) reduces every `[L | Q]` with lower-triangular unit-diagonal `L` to `[I_k | P]` (`leftBlock_parallelGE_eq_one`, `algorithm1Repaired_eq_one`).

### 2. Partially RCU Bound Prefactor and Layer $\ell = 0$ Term

- **Source location**: Section III-C, Eqs. (30) and (32) (lines 768–781).
- **Note**: Eq. (30) defines $\mathrm{RCU}_\ell[n_\ell, R_\ell] \triangleq \mathbb{E}[\min\{1, (2^{n_\ell R_\ell} - 1)\,\mathrm{PEP}_\ell(\bm{Y})\}]$ for all $0 \le \ell \le k - 1$, and Eq. (32) states $\mathrm{FER}_{\mathrm{avg}} \le \sum_{\ell=0}^{k-1} \mathrm{RCU}_\ell[n_\ell, R_\ell]$. Unlike a totally random code of rate $R_\ell$ (which has $2^{n_\ell R_\ell} - 1$ nonzero codewords), every message in the layer subset $\mathcal{U}_\ell$ (`rightmostOneSet ℓ`) already has its $\ell$-th bit equal to $1$, so $|\mathcal{U}_\ell| = 2^\ell = 2^{n_\ell R_\ell}$ nonzero messages. In particular, at $\ell = 0$ we have $n_0 R_0 = 0$, so $2^{n_0 R_0} - 1 = 0$ and $\mathrm{RCU}_0[n_0, R_0] = 0$ instead of the length-$w_0$ repetition-code error probability (noted on line 782), and for $\ell \ge 1$ the union bound over $\mathcal{U}_\ell$ carries prefactor $2^\ell$ rather than $2^\ell - 1$.
- **Counterexample**: For $k = 1$, $n = 1$, profile $\bm{w} = (1)$, and the binary symmetric channel $\mathrm{BSC}(1/4)$, the literal sum in Eq. (32) evaluates to `0`, whereas the true ensemble-average ML frame error probability is `1 / 4 > 0` (`literalPartialRCU_fails_bsc_counterexample` in [`ErrataChecks.lean`](Papers/arxiv_2402_16245/ErrataChecks.lean)).
- **Amended formalization**: [`PartiallyRCU.lean`](Papers/arxiv_2402_16245/PartiallyRCU.lean) defines `tightenedUnionPartialRCUBound` (using `repetitionCodeErrProb W n (w ⟨0, hk⟩)` at $\ell = 0$ and prefactor $2^\ell$ for $\ell \ge 1$) and proves the unconditional upper bound `ensembleAvgMlErrProb_le_tightenedUnionPartialRCUBound`.

### 3. Numerator Prefactor in the Two-Dimensional Gaussian $Q$-Function

- **Source location**: Section III-D, Eq. (38) (line 834).
- **Note**: In the Simon–Alouini single-integral representation of the bivariate Gaussian $Q$-function $\psi(x, y)$ (citing Sason–Shamai [33] / Simon–Alouini), the integrand numerator is written as $\sqrt{1 - \rho_{ij}}$ instead of $\sqrt{1 - \rho_{ij}^2}$. For any correlation $0 < \rho_{ij} < 1$, $\sqrt{1 - \rho_{ij}} < \sqrt{1 - \rho_{ij}^2}$, so the literal formula underestimates the bivariate Gaussian orthant probability.
- **Counterexample**: For the $[3, 2]$ staircase generator matrix $G = \begin{pmatrix} 1 & 1 & 0 \\ 1 & 0 & 1 \end{pmatrix}$ with profile $\bm{w} = (2, 1)$ (`errataCounterexampleGenMatrix3x2`), the two rows have Hamming weights $w_1 = 2$, $w_2 = 2$, and difference weight $w_{1,2} = 2$, giving correlation $\rho_{1,2} = 1/2$, where $\sqrt{1 - \rho_{1,2}} = 1/\sqrt{2} < \sqrt{3}/2 = \sqrt{1 - \rho_{1,2}^2}$ (`literalPsiPrefactor_ne_exact_counterexample` in [`ErrataChecks.lean`](Papers/arxiv_2402_16245/ErrataChecks.lean)).
- **Amended formalization**: `simonAlouiniPsi` in [`BonferroniLowerBound.lean`](Papers/arxiv_2402_16245/BonferroniLowerBound.lean) uses the standard $\sqrt{1 - \rho^2}$ numerator prefactor and establishes nonnegativity (`simonAlouiniPsi_nonneg`), symmetry (`simonAlouiniPsi_comm`), and independence factorization at $\rho = 0$ (`simonAlouiniPsi_zero`).

## Source & Attribution

- **Title**: *Random Staircase Generator Matrix Codes: Performance Analysis and Construction*
- **Author(s)**: Qianfan Wang, Yiwen Wang, Yixin Wang, Jifan Liang, Xiao Ma
- **Copyright**: Copyright © 2024 Qianfan Wang, Yiwen Wang, Yixin Wang, Jifan Liang, Xiao Ma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.16245 (`arXiv:2402.16245v2`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, theorems, algorithms, weight enumerator identities, finite-length upper and lower bounds, BPSK-AWGN Gaussian tail representations, and counterexample checks are proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

The formalization covers all analytical definitions, theorems, algorithms, and exact algebraic/probabilistic examples in Sections 2–4 of `arXiv:2402.16245v2`:
- Staircase profiles, staircase generator matrices, linear independence of rows, the $[8, 4]$ Reed–Muller staircase example (Example 1), random SGMC ensembles, the rightmost-one message partition $\mathcal{U}_\ell$, the exact layer codeword distribution, and nearly uniform (NU) profiles (Definitions 1–3).
- Binary-input output-symmetric (BIOS) discrete memoryless channels, partial mutual information $I_0(p)$ and $I_1(p)$, BIOS channel capacity $C_{\mathrm{BIOS}} = I_0(1/2)$, Gallager's asymmetric error-exponent function $E_0(p, \gamma)$, uniform positivity of the SGMC error exponent below capacity, and codeword symmetry of ML error probability.
- The random coding error-exponent upper bound on ensemble-average FER (Theorem 1) and the capacity-achieving existence theorem for SGMCs (Theorem 2).
- LC-ROSD log-likelihood ratios, hard decisions, soft weights, representative staircase column-interleaving basis selection, row-independent parallel Gaussian elimination (Algorithm 1), and local constraint re-encoding.
- Partial and complete ensemble weight spectrum polynomials $B^{(\ell)}(X)$ and $B(X)$ (Table I, Example 2), sub-code minimum distance monotonicity $d_{\min, k} \le \dots \le d_{\min, 1} = w_0$, the exact ensemble PMF of $d_{\min, 2}$, and the $[128, 64]$ Reed–Muller tail bound $\Pr\{d_{\min, 2} \ge 13\} > 9/10$ (Example 3).
- Partially Random Coding Union (RCU) upper bounds (the tightened union bound `tightenedUnionPartialRCUBound` with exact $\ell = 0$ repetition-code error probability and exact layer message count $|\mathcal{U}_\ell| = 2^\ell$ for $\ell \ge 1$), the Gallager exponential bound on layer RCU terms, the second-order Bonferroni lower bound, Craig's single-integral Gaussian $Q$-function identity, BPSK pairwise correlation bounds, and Simon–Alouini's two-dimensional Gaussian $Q$-function representation.

Empirical Monte Carlo SNR-vs-FER, average TEP count, and runtime simulation curves (Examples 2, 4, 5, 6, 7, 8, 9, 10, and 11; Figures 1–12) report numerical simulations over AWGN channels rather than mathematical theorems and are outside the theorem scope. Three minor typographical discrepancies in the source preprint are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2402_16245.lean`](Papers/arxiv_2402_16245/) — Umbrella module importing and re-exporting all submodules.
- [`Basic.lean`](Papers/arxiv_2402_16245/Basic.lean) — Staircase profiles (`IsStaircaseProfile`, `staircaseStart`, `staircaseEnd`, `partialRate`), staircase generator matrices (`IsStaircaseMatrix`, `rmExampleGenMatrix`), random SGMC ensembles (`StaircaseEnsemble`, `rightmostOneSet`, `card_staircaseEnsemble_vecMul_eq`), and nearly uniform profiles (`nuProfile`).
- [`BIOSChannel.lean`](Papers/arxiv_2402_16245/BIOSChannel.lean) — BIOS channels (`IsBIOSChannel`), partial mutual information (`partialMutualInfoZero`, `partialMutualInfoOne`), capacity (`IsBIOSChannel.infoCapacity_eq_partialMutualInfoZero_half`), Gallager error exponents (`gallagerZ`, `gallagerE0`, `sgmcExponent`, `exists_pos_sgmcExponent_of_lt_capacity`), and ML codeword symmetry (`IsBIOSChannel.ensembleAvgMlErrProb_eq_mlErrProb_zero`).
- [`CodingTheorem.lean`](Papers/arxiv_2402_16245/CodingTheorem.lean) — Layer union bound, Gallager union-to-power inequality, Markov likelihood-ratio bound, three-block memoryless factorization, Theorem 1 (`ensembleAvgMlErrProb_le`), and Theorem 2 (`exists_staircaseMatrix_mlErrProb_le`).
- [`Decoding.lean`](Papers/arxiv_2402_16245/Decoding.lean) — LC-ROSD soft weights (`channelLLR`, `hardDecision`, `softWeight`, `softWeight_eq_logb_dmcExtend`, `softWeight_permute_split`), representative basis permutation (`IsLCROSDColPerm`, `exists_isLCROSDColPerm`, `isLowerTriangularOneDiag_of_isLCROSDColPerm`), Algorithm 1 parallel Gaussian elimination (`parallelGE`, `leftBlock_parallelGE_eq_one`, `parallelGE_eq_inv_mul`), and local constraint re-encoding (`lcrosd_reencoding_iff`).
- [`WeightSpectrum.lean`](Papers/arxiv_2402_16245/WeightSpectrum.lean) — Partial and complete ensemble weight enumerators (`partialEnsembleWeightPoly`, `avg_partialWeightPoly_eq`, `ensembleWeightPoly`, `avg_codeWeightPoly_eq`), sub-code minimum distances (`subcodeMinDist`, `subcodeMinDist_antitone`), $d_{\min, 2}$ PMF (`prob_subcodeMinDist_two_eq_of_lt`, `prob_subcodeMinDist_two_eq_of_eq`), and Example 3 (`prob_subcodeMinDist_two_ge_thirteen_of_rmExample`).
- [`PartiallyRCU.lean`](Papers/arxiv_2402_16245/PartiallyRCU.lean) — Conditional layer PEP ensemble identity (`layerCondPEP_eq_ensemble_prob`), partially RCU bounds (`partialRCUTerm`, `partialRCUBound`, `repetitionCodeErrProb`, `tightenedPartialRCUBound`, `tightenedUnionPartialRCUBound`, `ensembleAvgMlErrProb_le_tightenedUnionPartialRCUBound`), and Gallager layer RCU bound (`partialRCUTerm_le_gallager`).
- [`BonferroniLowerBound.lean`](Papers/arxiv_2402_16245/BonferroniLowerBound.lean) — Second-order Bonferroni lower bound (`mlErrProb_ge_bonferroni`), Craig's single-integral Gaussian $Q$-function (`craigGaussianQ`, `gaussianQ_eq_craigGaussianQ`, `craigSingleIntegral`, `gaussianQ_eq_craigSingleIntegral`), BPSK pairwise correlation (`bpskPairwiseCorr`, `abs_bpskPairwiseCorr_le_one`), and Simon–Alouini's 2D $Q$-function (`simonAlouiniPsi`, `simonAlouiniPsi_nonneg`, `simonAlouiniPsi_comm`, `simonAlouiniPsi_zero`).
- [`ErrataChecks.lean`](Papers/arxiv_2402_16245/ErrataChecks.lean) — Formal counterexamples and amended statements on genuine coding-theoretic carriers for the three source discrepancies in `## Formalization Notes`.
