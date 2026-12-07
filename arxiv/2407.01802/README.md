# An XOR Lemma for Deterministic Communication Complexity (`arXiv:2407.01802`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **Siddharth Iyer** and **Anup Rao**, *"An XOR Lemma for Deterministic Communication Complexity"* (`arXiv:2407.01802`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Overview

Given a two-party Boolean function $f : \mathcal{X} \times \mathcal{Y} \to \{0, 1\}$, let $f^n$ denote the $n$-fold direct product evaluating $f$ on $n$ independent input pairs, and let $f^{\oplus n}$ denote the $n$-fold XOR (parity) of those $n$ evaluations. Writing $D(f)$ for deterministic communication complexity, $C(f)$ for the minimum monochromatic rectangle cover number, and $\operatorname{rk}(f)$ for the real rank of the $\pm 1$ sign matrix $M_{x,y} = (-1)^{f(x,y)}$, this package formalizes all definitions, preliminary propositions and lemmas, intermediate bounds, and main theorems of `arXiv:2407.01802` under standard Lean axioms:

- **Entropy Subadditivity for XOR Rectangles (Theorem 4)**: If $f^{\oplus n}$ ($n \ge 1$) admits a monochromatic rectangle of size at least $2^k$, then conditioning a uniform input pair $(X, Y)$ in that rectangle on prefixes $X_{< i}$, suffixes $Y_{> i}$, and prefix/suffix parities $U, V$ produces a monochromatic rectangle of $f$ of size at least $2^{k/n - 2}$.
- **Deterministic XOR Lemma (Theorem 3 & Equation (1))**: Combining monochromatic-cover averaging, Theorem 4, block-matrix Gaussian elimination on sign rank, row/column deduplication, Pascal-triangle leaf counting, and protocol-tree balancing yields a deterministic protocol for $f$ with at most $2^{45 (\log_2 C(f^{\oplus n})^{1/n} + \log_2 \operatorname{rk}(f)) \log_2 \operatorname{rk}(f)}$ leaves and establishes
  $$D(f^{\oplus n}) \ge \log_2 C(f^{\oplus n}) \ge n \cdot \left(\frac{c \cdot D(f)}{\log_2 \operatorname{rk}(f)} - \log_2 \operatorname{rk}(f)\right)$$
  with explicit universal constant $c = 1/181$.
- **Direct-Sum Bound and Rank Corollary (Theorem 1 & Corollary 2)**: Proves the Feder–Kushilevitz–Naor–Nisan direct-sum lower bound
  $$D(f^n) \ge \log_2 C(f^n) \ge n \cdot \left(\sqrt{D(f)} - \log_2 \log_2(|\mathcal{X}| \cdot |\mathcal{Y}|)\right)$$
  and its sign-rank corollary $D(f^n) \ge n \cdot (\sqrt{D(f)} - \log_2 \operatorname{rk}(f) - 1)$ from first principles under standard Lean axioms.

## Source & Attribution

- **Title**: *An XOR Lemma for Deterministic Communication Complexity*
- **Author(s)**: Siddharth Iyer, Anup Rao
- **Copyright**: Copyright © 2024 Siddharth Iyer, Anup Rao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.01802 (`arXiv:2407.01802v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module & Theorem Map

All paper declarations live in `namespace Papers.arxiv_2407_01802` and are re-exported by `Papers/arxiv_2407_01802.lean`. Reusable textbook foundations on deterministic protocol-tree balancing and monochromatic rectangle covers live in `PaperLib/Computability/CommunicationComplexity/`.

| Source Item | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Definitions of $f^n$, $f^{\oplus n}$, $D(f)$, $C(f)$, $\operatorname{rk}(f)$ (§1, `main.tex:25–36`) | `directProduct`, `xorPower`, `detCommComplexity`, `rectCoverNumber`, `signRank` | `Papers/arxiv_2407_01802/Defs.lean` |
| Introductory bounds $D(f^{\oplus n}) \le D(f^n)$, $D(\oplus) = D(\oplus^{\oplus n}) = 2$, $\log_2 C(f) \le D(f)$, $\log_2 \operatorname{rk}(f) \le D(f)$ (§1, `main.tex:28–30, 56`) | `detCommComplexity_xorPower_le_directProduct`, `detCommComplexity_bne`, `detCommComplexity_xorPower_bne`, `logb_rectCoverNumber_le_detCommComplexity`, `logb_signRank_le_detCommComplexity` | `Papers/arxiv_2407_01802/Defs.lean` |
| Theorem 1 — FKNN direct-sum bound (§1, `main.tex:31–33`) | `thm1_fknn` | `Papers/arxiv_2407_01802/DirectSum.lean` |
| Distinct rows/columns $\le 2^{\operatorname{rk}(f)}$ and Corollary 2 (§1, `main.tex:36–40`) | `PaperLib.Communication.card_rows_le_two_pow_rank_signMatrix`, `PaperLib.Communication.card_cols_le_two_pow_rank_signMatrix`, `cor2_directProduct_rank` | `PaperLib/.../MonochromaticCover.lean`, `Papers/arxiv_2407_01802/DirectSum.lean` |
| Theorem 3 — Deterministic XOR lemma (§1 & §4, `main.tex:57–59`) | `thm3_xor_lemma_explicit`, `thm3_xor_lemma`, `nonvacuity_equality_bitstring3` | `Papers/arxiv_2407_01802/MainTheorem.lean` |
| Theorem 4 — Entropy subadditivity for XOR rectangles (§1 & §3, `main.tex:61–93`) | `thm4_subadditivity`, `exists_monochromaticRectangle_of_xorPower_cover` | `Papers/arxiv_2407_01802/Subadditivity.lean` |
| Proposition 5 — Support upper bound & uniform equality for Shannon entropy (§2, `prelim.tex:5–7`) | `prop5_entropy_le_logb_card_support`, `prop5_entropy_eq_logb_card_support_of_uniform` | `Papers/arxiv_2407_01802/Defs.lean` |
| Entropy chain rule & Lemma 6 — Conditioning reduces entropy (§2, `prelim.tex:12–18`) | `entropy_chain_rule`, `lemma6_conditionalEntropy_le_entropy`, `lemma6_conditionalEntropy_eq_entropy_of_indep` | `Papers/arxiv_2407_01802/Defs.lean` |
| Proposition 7 — Matrix rank subadditivity (§2, `prelim.tex:21–24`) | `prop7_rank_add_le` | `Papers/arxiv_2407_01802/Defs.lean` |
| Lemma 8 — Protocol-tree balancing (§2, `prelim.tex:29–31`) | `PaperLib.Communication.exists_balanced_protocol`, `lemma8_protocol_balancing` | `PaperLib/.../ProtocolBalancing.lean`, `Papers/arxiv_2407_01802/Defs.lean` |
| Block sign-rank inequality, cover pullback, and Equation (1) leaf bound (§4, `main.tex:98–100, 122–172`) | `rank_row_add_rank_col_le`, `rectCoverNumber_xorPower_comap_le`, `eq1_exists_protocol_leafCount_bound` | `Papers/arxiv_2407_01802/MainTheorem.lean` |
