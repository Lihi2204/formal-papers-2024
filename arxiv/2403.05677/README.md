# Lean 4 Formalization: `arXiv:2403.05677v1`

Formalization of:

> Deepak Bal, Louis DeBiasio, and Ella Oren-Dahan, *On the multicolor Ramsey numbers of balanced double stars*, `arXiv:2403.05677v1` (2024); published in *Discrete Mathematics* (2026), DOI `10.1016/j.disc.2025.114748`.

All declarations reside in `namespace Papers.arxiv_2403_05677` and verify strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Zero external `megatheorem` axioms are used.

## Scope & Open Problems

- **Verified paper results**: Formalizes the definitions, intermediate lemmas, claims, observations, examples, corollaries, and main theorems of `main.tex` across ordinary and bipartite multicolor Ramsey numbers for double stars, including self-contained proofs of the Decamillis–Song bipartite theorem (`thm_DS` and sharpness witnesses `thm_DS_sharp_regular`, `thm_DS_sharp_split`), the Ruotolo–Song unbalanced multicolor theorems (`thm_RS_odd`, `thm_RS_even`, `thm_RS_exact_condition` via `PaperLib.Combinatorics.Ramsey.DoubleStar`), the Grossman–Harary–Klawe and Hattingh–Joubert two-color balanced cases (`thm_GHK_balanced`, `thm_HJ_balanced`), and the paper's main theorems (`thm_main1` via the self-contained Cauchy–Schwarz double-star bound `cauchy_schwarz_doubleStar`, `thm_bipmain_i`, `thm_bipmain_ii_repaired`, `example_small`).
- **Source repairs**: Five localized statement discrepancies in the compiled source are documented with explicit counterexample theorems and repaired statements in [Formalization Notes](#formalization-notes) (`example_path_ii_refuted`, `cor_DS_ii_refuted`, `thm_bipmain_ii_refuted`, `example_DGKRS_refuted`, `combined_bipartite_bounds_refuted`).
- **Section 4 affine-plane example (`main.tex:709–727`)**: At `main.tex:725`, the proof cites Example 1.2(i) for the term `(r - 1)(n + m) + 1`, which uses the divisibility hypothesis `r - 1 ∣ n + m`. We provide:
  - `example_unbalanced_lower_odd` and `example_unbalanced_lower_even` with `hdiv : r - 1 ∣ n + m` (matching `main.tex:725`),
  - `example_unbalanced_lower_odd_uncond` and `example_unbalanced_lower_even_uncond` establishing all remaining terms without any divisibility assumption for all `r ≥ 3`, and
  - divisibility-free affine-plane bounds `example_unbalanced_lower_r3` and `example_unbalanced_lower_r4` (via weighted line-complement blowup `affinePlane_blowup_mod_pred_ramsey_lower`).
- **Open problems (`Prop` predicates)**:
  - `Papers.arxiv_2403_05677.GyarfasDoubleStarProblem` (Problem 1.1, `main.tex:212`)
  - `Papers.arxiv_2403_05677.BalancedDoubleStarGapProblem` (Problem 1.6, `main.tex:278`)
  - `Papers.arxiv_2403_05677.BalancedDoubleStarMinDegProblem` (Problem 2.3, `main.tex:460`)

## Module Map

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2403_05677.lean](Papers/arxiv_2403_05677/) | Public umbrella re-exporting all paper modules |
| [Defs.lean](Papers/arxiv_2403_05677/Defs.lean) | Family Ramsey numbers (`R_r(\mathcal{S}_k)`), `IsBalancedBipartite`, degree-partition sets (`L`, `M`, `S`), cross-edge counts, `ℕ∞`/`ℝ` bridges, open problem predicates |
| [Multicolor.lean](Papers/arxiv_2403_05677/Multicolor.lean) | `example_path_i`, `example_path_ii_refuted`/`repaired`, `lem_avdeg`, `obs_ES`, `eq_bounds`, `obs_SL`, `lemma_emptyLall`, `cauchy_schwarz_doubleStar`, `thm_main1` |
| [BipartiteLower.lean](Papers/arxiv_2403_05677/BipartiteLower.lean) | `thm_DS` and sharpness, `cor_DS_tight_lower`, `cor_DS_i`, `cor_DS_ii_refuted`/`repaired`, `cor_DS_asymptotic`, `example_DGKRS_refuted`/`repaired`, `lem_2col`, `example_small` |
| [BipartiteUpper.lean](Papers/arxiv_2403_05677/BipartiteUpper.lean) | Important-edge setup, `claim_doubles`, `claim_XC_YC`, `claim_bigC`, `thm_bipmain_i` (`+` asymptotic and `r = 2`), `thm_bipmain_ii_refuted`/`repaired` |
| [Conclusion.lean](Papers/arxiv_2403_05677/Conclusion.lean) | `thm_HJ_balanced`, `thm_GHK_balanced`, `combined_bipartite_bounds_refuted`/`repaired`, `thm_RS_odd`, `thm_RS_even`, Section 4 unbalanced lower-bound examples |
| [Formalization Notes](#formalization-notes) | Counterexamples and sharp repairs for localized source discrepancies |

## Source & Attribution

- **Title**: *On the multicolor Ramsey numbers of balanced double stars*
- **Author(s)**: Deepak Bal, Louis DeBiasio, Ella Oren-Dahan
- **Copyright**: Copyright © 2024 Deepak Bal, Louis DeBiasio, Ella Oren-Dahan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.05677 (`arXiv:2403.05677v1`, 2024); published in *Discrete Mathematics* (2026), DOI: https://doi.org/10.1016/j.disc.2025.114748
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Formalized discrepancies observed in `main.tex` (`arXiv:2403.05677v1`, 2024, *On the multicolor Ramsey numbers of balanced double stars*, Deepak Bal, Louis DeBiasio, Ella Oren-Dahan). All counterexample and repaired proofs in `Papers/arxiv_2403_05677/` verify under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Example 1.2(ii) (`main.tex:235, 242`)**:
   The statement asserts $R_r(G) \ge (r - 1)2n + 1$ for every balanced bipartite graph $G$ on $2n + 2$ vertices ($r \ge 3$) without assuming connectedness. For the edgeless balanced bipartite graph $\bot$ on $2n + 2$ vertices, $R_r(\bot) = 2n + 2 < (r - 1)2n + 1$ whenever $r \ge 3$ and $n \ge 1$.
   - *Counterexample*: `Papers.arxiv_2403_05677.example_path_ii_refuted` (`r = 3`, `n = 1`, `G = ⊥` on `Fin 4`).
   - *Repair*: `Papers.arxiv_2403_05677.example_path_ii_repaired` adds `G.Connected` and uses the cyclic partition with $r - 2$ cross-sets per vertex class (modulo $2r - 2$, correcting "$X_{i+2r-2}$" and "$K_n$" in `main.tex:242`), with specialization `Papers.arxiv_2403_05677.example_path_ii_doubleStar`.

2. **Corollary 1.8(ii) (`main.tex:300`)**:
   For $m \le n < 2m$ and $r \ge 2$, the statement gives $R_r^{\mathrm{bip}}(S_{n,m}) \le (r + \sqrt{r(r-2)})m + 1$ without taking the maximum with $rn$. When $r = 2$ and $m < n < 2m$, $(2 + 0)m + 1 = 2m + 1 < 2n + 1 \le R_2^{\mathrm{bip}}(S_{n,m})$.
   - *Counterexample*: `Papers.arxiv_2403_05677.cor_DS_ii_refuted` (`r = 2`, `n = 3`, `m = 2`, where `5 < 7 ≤ R_2^{bip}(S_{3,2})`).
   - *Repair*: `Papers.arxiv_2403_05677.cor_DS_ii_repaired` proves $R_r^{\mathrm{bip}}(S_{n,m}) \le \max\{rn, \lfloor (r + \sqrt{r(r-2)})m \rfloor\} + 1$ for all $r \ge 2$ and $m \le n < 2m$.

3. **Theorem 1.9(ii) (`main.tex:312, 358`)**:
   The bound $R_3^{\mathrm{bip}}(S_{n,n}) < 3.6678n$ omits the ceiling/additive unit term. At $n = 1$, a proper $3$-edge-coloring of $K_{3,3}$ avoids $S_{1,1}$, so $4 \le R_3^{\mathrm{bip}}(S_{1,1})$ while $3.6678 \cdot 1 < 4$.
   - *Counterexample*: `Papers.arxiv_2403_05677.thm_bipmain_ii_refuted` (via `Papers.arxiv_2403_05677.not_bipartiteRamseyNumber_fin_three_doubleStar_one_le_three`).
   - *Repair*: `Papers.arxiv_2403_05677.thm_bipmain_ii_repaired` and `Papers.arxiv_2403_05677.thm_bipmain_ii_repaired_real` prove $R_3^{\mathrm{bip}}(S_{n,n}) \le \lceil 3.6678n \rceil < 3.6678n + 1$ for all $n \ge 1$.

4. **Example 1.10 (`main.tex:324–333`)**:
   States the lower bound for every balanced bipartite graph $G$ on $2n + 2$ vertices without assuming $G$ is connected; $\bot$ again gives $R_r^{\mathrm{bip}}(\bot) = n + 1$.
   - *Counterexample*: `Papers.arxiv_2403_05677.example_DGKRS_refuted` (`r = 2`, `n = 1`, `G = ⊥` on `Fin 4`).
   - *Repair*: `Papers.arxiv_2403_05677.example_DGKRS_repaired` restores `G.Connected` for all $r \ge 1$ and $n \ge 1$.

5. **Combined Bipartite Display & Odd-`r` Construction Rounding (`main.tex:347–361, 497–509`)**:
   The combined display at `main.tex:356` writes $R_r^{\mathrm{bip}}(G)$ instead of $R_r^{\mathrm{bip}}(S_{n,n})$ (despite incorporating the $S_{n,n}$-specific bounds for $r = 3, 5$) and repeats `< 3.6678n` at `main.tex:358`. In the proof of Example 1.11 (`main.tex:497–509`) for odd $r = 2k - 1$, choosing $N = \lfloor \alpha n \rfloor - k$ with $|X_i| = \lceil (1 + \sqrt{k/(k-1)})n \rceil$ and $|Y_j| = \lfloor (1 + \sqrt{(k-1)/k})n \rfloor$ can violate $k|Y_j| \le N$ or Lemma 3.1's condition $|Y_j| - \lfloor |Y_j|n / |X_i| \rfloor \le n$ at small $n$ (such as $k = 2, n \in \{2, 3\}$).
   - *Counterexample*: `Papers.arxiv_2403_05677.combined_bipartite_bounds_refuted` (`r = 4`, `n = 1`, `G = ⊥` on `Fin 4`).
   - *Repair*: `Papers.arxiv_2403_05677.combined_bipartite_bounds` states the corrected combined bounds for $S_{n,n}$ (`r ≥ 3, n ≥ 1`), and `Papers.arxiv_2403_05677.example_small_odd` / `Papers.arxiv_2403_05677.example_small` establish the lower bound of Example 1.11 using $t = n + \lfloor \sqrt{k/(k-1)} n \rfloor$, $s = n + \lfloor \sqrt{(k-1)/k} n \rfloor$, and $N = \min((k - 1)(t + n),\, k s + (k - 2)n)$ for $n \ge 2$ (and `example_DGKRS_repaired` for $n = 1$).
