# List Decoding Bounds for Binary Codes with Noiseless Feedback

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Meghal Gupta and Rachel Yun Zhang, *List Decoding Bounds for Binary Codes with Noiseless Feedback* (`arXiv:2410.01951v1`), verified entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Unique-decoding radius scaling at $n = k/\varepsilon$ (`SW-3.7.tex:13-19`, Theorem 4.1)**:
   - *Source statement*: Setting $n = k / \varepsilon$ in the Spencer–Winkler ($\mathsf{SW}$) coin game is stated to yield $\operatorname{posc}_n(2) > (\frac{1}{3} - O(\varepsilon)) n$, giving unique decodability up to radius $\frac{1}{3} - O(\varepsilon)$.
   - *Mathematical discrepancy*: When $n = k/\varepsilon$, binomial fluctuations over the initial even-coin rounds create a gap of order $\Theta(\sqrt{\varepsilon})$ below $\frac{1}{3}$ rather than $O(\varepsilon)$. For every constant $C \in \mathbb{R}$, choosing $\varepsilon = (12 C' + 4)^{-2}$ with $C' = \max(1, \lceil C \rceil)$, $k = 192 (12 C' + 4)^4$, and $n = k/\varepsilon$, and selecting even-ranked coins for $2h$ steps followed by odd-ranked coins for $n - 2h$ steps forces $\operatorname{posc}_n(2) \le (\frac{1}{3} - C \varepsilon) n$.
   - *Counterexample & repairs*:
     - Disproofs in Lean: `Papers.arxiv_2410_01951.counterexample_sw_unique_linear_inv_eps` and `Papers.arxiv_2410_01951.not_isListDecodableProtocol_sw_unique_linear_inv_eps` (`Papers/arxiv_2410_01951/UniqueDecoding.lean`).
     - Sharp $\Theta(\sqrt{\varepsilon})$ repair at $n = \lceil k/\varepsilon \rceil$: `Papers.arxiv_2410_01951.thm_sw_unique_sqrt_eps` establishes $\operatorname{posc}_n(2) > (\frac{1}{3} - 2\sqrt{\varepsilon}) n$ for $0 < \varepsilon < 1/36$ and $k \ge \max(2, \lceil 1/\varepsilon \rceil)$.
     - Linear-rate $O(\varepsilon)$ repair at $n = O(k/\varepsilon^3)$: `Papers.arxiv_2410_01951.thm_sw_unique_eps` and `Papers.arxiv_2410_01951.thm_sw_unique_feedbackCode` prove `(1, 1/3 - ε)`-list decodability for $n(k) = \lceil 12 k / (\varepsilon/2)^3 \rceil$.

2. **Case 5 of the quadruple bijection in the proof of Lemma 4.5 (Claim 4.6, `SW-3.7.tex:115, 132`)**:
   - *Source step*: When Bob selects the even-ranked coins and $i_1$ is even while $i_2, i_3, i_4$ are odd, `SW-3.7.tex:115` defines $\varphi_t(i_1, i_2, i_3, i_4) = (i_1, i_2, i_3, i_4 - 1)$, and line 132 asserts that every single-even tuple satisfies $u^\mathsf{q}_t(i_1, i_2, i_3, i_4) + u^\mathsf{q}_t(\varphi_t(i_1, i_2, i_3, i_4)) = 1 + 2 = 3$.
   - *Mathematical discrepancy*: Because the smallest coin $i_1$ carries weight $\frac{1}{2}$ in $\operatorname{pos}^\mathsf{q}_t$, a quadruple with only $i_1$ moving increases in quadruple position by $\frac{1}{2}$ (not $1$), and $(i_1, i_2, i_3, i_4 - 1)$ has only $i_1$ and $i_4 - 1$ moving, increasing by $\frac{1}{2} + 1 = \frac{3}{2}$ (not $2$), for a pair sum of $2 < 3$. (Additionally, the dual forward branches require $j_4 + 1 \le K$.)
   - *Counterexample & repair*:
     - Disproof in Lean: `Papers.arxiv_2410_01951.counterexample_unamended_quad_bijection_case5` (`Papers/arxiv_2410_01951/OptimalTwoList.lean`) evaluates `pos := swTrajectory 8 (fun _ ↦ false) 2` on the 1-indexed quadruple $(2, 3, 5, 7)$ (`![1, 2, 4, 6]`) and unamended partner $(2, 3, 5, 6)$ (`![1, 2, 4, 5]`), showing movements $1/2$ and $3/2$ with sum $< 3$.
     - Repair: `Papers.arxiv_2410_01951.quadInvolution` (`Papers/arxiv_2410_01951/QuadruplePotential.lean`) maps $(i_1, i_2, i_3, i_4)$ in Case 5 to $(i_1, i_2, i_3 - 1, i_4 - 1)$ (movement $\frac{1}{2} + 1 + 1 = \frac{5}{2}$, pair sum $3$) and restricts dual forward shifts to $j_4 + 1 \le K$.

## Source & Attribution

- **Title**: *List Decoding Bounds for Binary Codes with Noiseless Feedback*
- **Author(s)**: Meghal Gupta, Rachel Yun Zhang
- **Copyright**: Copyright © 2024 Meghal Gupta, Rachel Yun Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.01951 (`arXiv:2410.01951v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: All compiled definitions, the feedback-code / coin-game equivalence, all intermediate claims and lemmas, Theorems 1.1, 1.2, 1.3, 3.1, 3.2, and 4.2, the Figure 3 checkpoint table, and adjusted formulations of two compiled-source discrepancies are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Discrepancies documented in `## Formalization Notes`**:
  1. The restated Spencer–Winkler unique-decoding bound at blocklength $n = k/\varepsilon$ gives error radius $1/3 - O(\sqrt{\varepsilon})$ rather than $1/3 - O(\varepsilon)$; both a counterexample at $n = k/\varepsilon$ and adjusted formulations at $n = \lceil k/\varepsilon \rceil$ and $n = O(k/\varepsilon^3)$ are formalized in `UniqueDecoding.lean`.
  2. Case 5 of the quadruple bijection in the proof of Lemma 4.5 (Claim 4.6, `SW-3.7.tex:115, 132`) is amended by shifting both $i_3$ and $i_4$ down by $1$ (`QuadruplePotential.lean`), with a counterexample to the unamended formula in `OptimalTwoList.lean`.

## Module Map

- `Papers/arxiv_2410_01951.lean`: Top-level export module.
- `Papers/arxiv_2410_01951/Defs.lean`: Deterministic binary feedback encoders/protocols/codes, `(ℓ, r)`-list decodability (exact-length equivalence and online adaptive adversary equivalence), coin-game dynamics, and `EveWinsIn` game-tree extension and embedding theorems.
- `Papers/arxiv_2410_01951/CoinGame.lean`: Coin-game order statistics (`coinAt`, `posc`), single-step `{0, 1}` increment (`claim_posc`), multi-step bound (`clm_one_per_step`), exact equivalence between feedback encoders and coin games (`exists_decoder_isListDecodable_iff_bobWinsCoinGame`), and the Spencer–Winkler protocol (`swEncoder`, `swBobStrategy`, `swFeedbackCode`).
- `Papers/arxiv_2410_01951/UpperBound.lean`: Base case `thm_base_case` (`ℓ = 1`), inductive step `thm_inductive_step` on `2^(ℓ+1) - 1` coins, and Theorem 1.1 (`thm_upper_bound`, plus asymptotic impossibility `not_exists_asymptotic_listFeedbackCode_upperBound`).
- `Papers/arxiv_2410_01951/QuadruplePotential.lean`: Gap inequality (`lem_x2_sub_x1`), quadruple coin game, parity-compensating involution (`quadInvolution`, `exists_quadruple_bijection`), bijected-pair weight bound (`claim_sum_bijected`), and potential lower bound (`lem_quadruple`, `lem_quadruple_sharp`).
- `Papers/arxiv_2410_01951/OptimalTwoList.lean`: Intermediate bounds (`eqn_x2_add_x3_one`, `eqn_x2_add_x3_two`, `eqn_x2_add_x3_three`), Theorem 4.2 (`thm_list2`), Theorem 1.2 (`thm_sw_3_7`), and the counterexample to unamended Case 5 (`counterexample_unamended_quad_bijection_case5`).
- `Papers/arxiv_2410_01951/SpencerWinklerCounterexample.lean`: Six-stage parity attack (`eveSixStageMoveOdd`), sixth-coin bound (`lem_12_bound`), parity no-catch-up (`clm_nocatchup`), `[62q, 64q]` window (`clm_even_window_62q`), Figure 3 checkpoint table (`sw_attack_table_bounds`), and Theorem 1.3 (`thm_counterexample`).
- `Papers/arxiv_2410_01951/UniqueDecoding.lean`: Counterexample to `1/3 - O(ε)` at $n = k/\varepsilon$ (`counterexample_sw_unique_linear_inv_eps`, `not_isListDecodableProtocol_sw_unique_linear_inv_eps`), triple-subset potential (`lem_triple`), and sharp unique-decoding theorems (`thm_sw_unique_sqrt_eps`, `thm_sw_unique_eps`, `thm_sw_unique_feedbackCode`).
