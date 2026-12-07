# Quaternary Legendre Pairs II (`arXiv:2408.16318v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ilias S. Kotsireas, Christoph Koutschan, and Arne Winterhof,
*Quaternary Legendre pairs II* (`arXiv:2408.16318v2`, formalized from `arXiv:2408.16318v2`;
*Discrete Mathematics*, 2025, DOI `10.1016/j.disc.2025.114501`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source
(`main.tex`, `arXiv:2408.16318v2`) of Ilias S. Kotsireas,
Christoph Koutschan, and Arne Winterhof, *Quaternary Legendre pairs II*, under the paper's standing
assumptions, together with compiling Lean 4 counterexamples and adjusted formulations.

---

### 1. Exponent Sign in the Wiener–Khinchin PSD Formula (Section 2.1, `main.tex:133`)

- **Compiled statement (`arXiv:2408.16318v2`, `main.tex:131-133`)**:
  With $\xi_\ell = e^{2\pi i / \ell}$, $\mathrm{DFT}(A, s) = \sum_{j=0}^{\ell-1} a_j \xi_\ell^{js}$,
  and $\mathrm{PAF}(A, s) = \sum_{j=0}^{\ell-1} a_j \overline{a_{j+s}}$, line 133 states
  $$\mathrm{PSD}(A, s) = |\mathrm{DFT}(A, s)|^2 = \sum_{j=0}^{\ell-1} \mathrm{PAF}(A, j)\,\xi_\ell^{js}.$$
- **Note**:
  Expanding $|\mathrm{DFT}(A, s)|^2 = \mathrm{DFT}(A, s)\,\overline{\mathrm{DFT}(A, s)}$ gives
  $$\mathrm{PSD}(A, s) = \sum_{j=0}^{\ell-1} \mathrm{PAF}(A, j)\,\xi_\ell^{-js} = \sum_{j=0}^{\ell-1} \overline{\mathrm{PAF}(A, j)}\,\xi_\ell^{js}.$$
  For binary sequences $\mathrm{PAF}(A, j) \in \mathbb{R}$, so the conjugated and unconjugated sums
  coincide; for quaternary sequences with non-real autocorrelations they generally differ.
- **Compiling Lean 4 counterexamples and repairs**:
  - `Papers.arxiv_2408_16318.not_psd_eq_sum_paf_pow_primRoot`
    (`Papers/arxiv_2408_16318/EvenLength.lean`) constructs the normalized balanced quaternary
    Legendre pair `(counterexampleA8, counterexampleB8)` of even length $\ell = 8$ ($a_0 = b_0 = 1$,
    $\sum_{j=0}^7 a_j = 0$, $\sum_{j=0}^7 b_j = 1 + i$) and proves
    $\mathrm{PSD}(A, 1) \ne \sum_{j=0}^7 \mathrm{PAF}(A, j)\,\xi_8^j$ (their difference is
    $(8 - 8i)\xi_8 \ne 0$).
  - `Papers.arxiv_2408_16318.not_psd_eq_sum_paf_pow_seqA28`
    (`Papers/arxiv_2408_16318/SpectralProducts.lean`) evaluates the paper's own normalized
    balanced length-$28$ sequence `seqA28` (Section 5.1, `main.tex:533-534`) at $s = 7$, proving
    $\mathrm{PSD}(\mathrm{seqA28}, 7) = 8$ while
    $\sum_{j=0}^{27} \mathrm{PAF}(\mathrm{seqA28}, j)\,\xi_{28}^{7j} = 40 \ne 8$.
  - Amended in `LegendrePair.psd_eq_sum_paf_inv`, `LegendrePair.psd_eq_sum_star_paf`,
    `Papers.arxiv_2408_16318.psd_eq_sum_paf_inv_primRoot`, and
    `Papers.arxiv_2408_16318.psd_eq_sum_star_paf_primRoot`.

---

### 2. Missing $\gcd(3, d) = 1$ Condition in the $3\ell/d$ Cyclotomic Norm Identities (Section 4, `main.tex:407, 409` and Theorem 7 `\label{prodcond}`, `main.tex:425-429`)

- **Compiled statement (`arXiv:2408.16318v2`, `main.tex:407-410, 415-430`)**:
  Let $d > 1$ divide $\ell$ and $n = \mathrm{lcm}(4, d)$. Line 407 asserts for $s \in \{1, 3\}$ that
  $$N\biggl(\mathrm{DFT}\biggl(A, s\frac{\ell}{d}\biggr)\biggr) = \prod_{\substack{j=0 \\ \gcd(4j+s, n)=1}}^{n/4-1} \mathrm{PSD}\biggl(A, (4j+s \bmod d)\frac{\ell}{d}\biggr);$$
  line 409 asserts $N(\mathrm{DFT}(A, \ell/d)) = N(\mathrm{DFT}(A, 3\ell/d))$ for $d \not\equiv 0 \pmod{4}$;
  and Theorem 7 (`\label{prodcond}`, lines 425–429) asserts for $d \equiv 0 \pmod{4}$ that
  $$N\biggl(\mathrm{DFT}\biggl(A, 3\frac{\ell}{d}\biggr)\biggr) = \prod_{\substack{j=0 \\ \gcd(4j+3, n)=1}}^{n/4-1} \mathrm{PSD}\biggl(A, (4j+3 \bmod d)\frac{\ell}{d}\biggr)$$
  and satisfies the same square-free prime-divisor obstructions as $N(\mathrm{DFT}(A, \ell/d))$.
- **Note**:
  Both left-hand identities require $\gcd(3, d) = 1$. When $3 \mid d$, multiplication by $3$ is not a
  unit modulo $d$, so $\mathrm{DFT}(A, 3\ell/d)$ is not a Galois conjugate of $\mathrm{DFT}(A, \ell/d)$
  (when $4 \nmid d$) or of $\mathrm{DFT}(A, (4j_0+3)\ell/d)$ for $\gcd(4j_0+3, d) = 1$ (when $4 \mid d$).
  In particular, for $\ell = 12$ and $d \in \{3, 12\}$ ($n = 12$), $3\ell/d \in \{12, 3\}$ is divisible
  by $3$, so $\mathrm{DFT}(B, 3\ell/d)$ lies in $\mathbb{Q}(i)$ rather than having $\mathbb{Q}(\zeta_{12})$-conjugates
  at frequencies coprime to $12$.
- **Compiling Lean 4 counterexamples and repairs**:
  - `Papers.arxiv_2408_16318.isQuaternaryLegendrePair_erratumSeq12`,
    `Papers.arxiv_2408_16318.erratum_theorem_seven_three_twelve`, and
    `Papers.arxiv_2408_16318.erratum_norm_dft_three_not_four_dvd`
    (`Papers/arxiv_2408_16318/ProductConditions.lean`) construct the normalized balanced quaternary
    Legendre pair `(erratumSeqA12, erratumSeqB12)` of length $\ell = 12$ ($a_0 = b_0 = 1$,
    $\sum_{j=0}^{11} a_j = 0$, $\sum_{j=0}^{11} b_j = 1 + i$) and prove:
    - For $d = 12$ ($4 \mid d$, $3 \mid d$):
      $N_{\mathbb{Q}(\zeta_{12})/\mathbb{Q}}(\mathrm{DFT}(B, 3 \cdot 12/12)) = \mathrm{PSD}(B, 3)^2 = 26^2 = 676$,
      whereas
      $\prod_{j=0, \gcd(4j+3, 12)=1}^{2} \mathrm{PSD}(B, (4j+3 \bmod 12)\cdot 1) = \mathrm{PSD}(B, 7)\,\mathrm{PSD}(B, 11) = 2 \cdot 2 = 4 \ne 676$.
    - For $d = 3$ ($4 \nmid d$, $3 \mid d$):
      $N_{\mathbb{Q}(\zeta_{12})/\mathbb{Q}}(\mathrm{DFT}(B, 12/3)) = \mathrm{PSD}(B, 4)\,\mathrm{PSD}(B, 8) = 26 \cdot 26 = 676$,
      whereas
      $N_{\mathbb{Q}(\zeta_{12})/\mathbb{Q}}(\mathrm{DFT}(B, 3 \cdot 12/3)) = \mathrm{PSD}(B, 0)^2 = 2^2 = 4 \ne 676$.
  - Amended in two ways:
    1. Adding `Nat.Coprime 3 d` ($\gcd(3, d) = 1$) in `norm_dft_three_eq_of_not_four_dvd` and
       `theorem_seven_three_of_coprime`.
    2. Replacing $3$ on the left-hand side by $d - 1 \equiv 3 \pmod{4}$ (which is always coprime to
       $d$) in `theorem_seven_three_rhs`, establishing the right-hand PSD product identity and its
       prime-divisor obstructions unconditionally for all $4 \mid d$ (and for all $d > 1$ in
       `complementary_prod_three_any_d`).

---

### 3. Separating Comma in `\PSD(B,12),\PSD(B,28)` for $\ell = 32$ (Section 5.3, `main.tex:652`)

- **Compiled statement (`arXiv:2408.16318v2`, `main.tex:647-662`)**:
  In the list of quantities for $\ell = 32$ asserted to be integers that are sums of two squares,
  line 651 prints $\mathrm{PSD}(A, 12)\,\mathrm{PSD}(A, 28)$ while line 652 prints
  $$\mathrm{PSD}(B, 12),\ \mathrm{PSD}(B, 28)$$
  with a separating comma instead of a product.
- **Note**:
  Taken literally as two separate entries, $\mathrm{PSD}(B, 12)$ and $\mathrm{PSD}(B, 28)$ are
  generally irrational elements of $\mathbb{Z}[\sqrt{2}] \setminus \mathbb{Z}$, not integers or
  sums of two integer squares; only their product $\mathrm{PSD}(B, 12)\,\mathrm{PSD}(B, 28)$ is an
  integer sum of two squares.
- **Compiling Lean 4 counterexample and repair**:
  - `Papers.arxiv_2408_16318.erratum_psd_twelve_twenty_eight_not_int`
    (`Papers/arxiv_2408_16318/Constructions.lean`) considers the normalized balanced length-$32$
    quaternary Legendre pair `(normSeqA32, normSeqB32)` obtained by cyclic shifts of the first
    length-$32$ pair in Section 5.3 (`main.tex:670-673`, with `normSeqA32 0 = normSeqB32 0 = 1`) and
    proves $\mathrm{PSD}(\mathrm{normSeqB32}, 12) = 58 + 4\sqrt{2} \notin \mathbb{Z}$ and
    $\mathrm{PSD}(\mathrm{normSeqB32}, 28) = 58 - 4\sqrt{2} \notin \mathbb{Z}$, while their product
    $\mathrm{PSD}(\mathrm{normSeqB32}, 12)\,\mathrm{PSD}(\mathrm{normSeqB32}, 28) = 3332 = 56^2 + 14^2$
    is a sum of two integer squares (proved generally for all quaternary sequences in
    `Papers.arxiv_2408_16318.prod_test_32_all`).

## Source & Attribution

- **Title**: *Quaternary Legendre pairs II*
- **Author(s)**: Ilias S. Kotsireas, Christoph Koutschan, Arne Winterhof
- **Copyright**: Copyright © 2025 Ilias S. Kotsireas, Christoph Koutschan, Arne Winterhof (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.16318 (`arXiv:2408.16318v2`, formalized version `arXiv:2408.16318v2`); DOI: https://doi.org/10.1016/j.disc.2025.114501; Discrete Mathematics (Rank #107)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical completeness**: All mathematical definitions, lemmas, propositions, theorems,
  examples, and explicit sequence constructions in `main.tex`
  (`arXiv:2408.16318v2`) are formalized:
  - Section 2.1 (balance normalization, DFT/PSD-test, Wiener–Khinchin identity) and Section 3
    (even/odd and mod-`4` subsequence sums, modulo-`8` and modulo-`16` congruences, Examples 4 and 5,
    and Proposition 1 — proved both under the paper's standing balance normalization
    `proposition_one` and unconditionally up to sequence swap and unimodular scaling
    `proposition_one_up_to_balance`).
  - Section 2.2 (Brock–Turyn cyclotomic norm-square obstructions Lemmas 1–3, Fermat and
    $q \equiv 3 \pmod{4}$ specializations, cyclotomic Galois correspondence, and relative norms
    into $\mathbb{Q}(i)$ and $\mathbb{Q}(\zeta_q)$) and Section 4 (Theorem 7, combined CRT
    modulus, complementary PSD products, and Example 8's exhaustive $\ell = 6$ candidate counts
    $4096 \to 100 \to 36 \to 20 \to 4$ and $12$ partner sequences).
  - Section 5 (eligible PSD-pair classifications and cyclotomic product-test prime congruences
    for $\ell \in \{28, 30, 32, 34\}$, explicit quaternary Legendre pairs for $\ell = 28$, $\ell = 30$
    including the Jedwab–Pender `legendreSym 61` construction and its inequivalence to both pairs
    found by computer search, $\ell = 32$, and $\ell = 34$, plus all eight exact PSD product
    factorizations and $p \equiv 1 \pmod{28}$ congruences in Example 9).
  - Empirical CPU-timing and partial search-count logs in Section 5 (the 46 CPU-day exhaustive
    search count for $\ell = 28$ and the 65-hour partial search counts for $\ell = 30, 32, 34$) are
    computational run reports rather than mathematical statements; all mathematical filtering
    conditions and all constructed Legendre pairs are proved in Lean.
- **Source discrepancies**: Three mathematical discrepancies in `arXiv:2408.16318v2` (`main.tex`
  lines 133, 407/409/425–429, and 652) are documented in `## Formalization Notes` with compiling
  counterexamples and adjusted formulations.

## Module Architecture

- [`Papers/arxiv_2408_16318.lean`](Papers/arxiv_2408_16318/): Root export module importing all five
  paper modules.
- [`Papers/arxiv_2408_16318/EvenLength.lean`](Papers/arxiv_2408_16318/EvenLength.lean): Sections 2.1 and 3, Note 1
  counterexample and repair, Examples 4 and 5, Proposition 1, and Section 5.1–5.4 eligible
  PSD-pair classifications.
- [`Papers/arxiv_2408_16318/ProductConditions.lean`](Papers/arxiv_2408_16318/ProductConditions.lean): Sections 2.2 and 4,
  Galois correspondence, Theorem 7, Note 2 counterexamples and adjusted formulations, combined CRT
  modulus, complementary PSD products, and Example 8 exhaustive $\ell = 6$ counts.
- [`Papers/arxiv_2408_16318/SpectralProducts.lean`](Papers/arxiv_2408_16318/SpectralProducts.lean): Section 5.1 explicit
  length-`28` quaternary Legendre pair and Example 9 exact PSD values, eight prime-power
  factorizations, primality certificates, and squarefree-part congruences modulo `28`.
- [`Papers/arxiv_2408_16318/Constructions.lean`](Papers/arxiv_2408_16318/Constructions.lean): Sections 5.2–5.4 explicit
  quaternary Legendre pairs for $\ell = 30, 32, 34$, Jedwab–Pender construction and inequivalence,
  and Note 3 length-`32` counterexample.
- [`Papers/arxiv_2408_16318/ProductTests.lean`](Papers/arxiv_2408_16318/ProductTests.lean): Section 5.1–5.4 cyclotomic
  product-test prime congruences and unified existence theorem for $\ell \in \{28, 30, 32, 34\}$.
- Supporting reusable modules:
  - [`PaperLib/Combinatorics/BlockDesign/LegendrePair.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/BlockDesign/LegendrePair.lean):
    periodic shift, PAF, DFT, PSD, Wiener–Khinchin identity, binary odd-length theorem, quaternary
    PSD-sum characterization, balance normalization, and open existence conjectures.
  - [`PaperLib/NumberTheory/Cyclotomic/NormSquare.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/Cyclotomic/NormSquare.lean):
    complex conjugation on $\mathbb{Q}(\zeta_n)$, Brock–Turyn norm-square obstructions, and
    cyclotomic relative norms.

## Correspondence with `main.tex`

| Paper Reference (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section 1 (`lines 66–85`), Legendre pairs & binary odd length | `LegendrePair.IsLegendrePair`, `LegendrePair.IsBinaryLegendrePair.odd_length`, `LegendrePair.IsQuaternaryLegendrePair`, `LegendrePair.BinaryLegendrePairConjecture`, `LegendrePair.EvenQuaternaryLegendrePairConjecture` |
| Section 2.1 (`lines 117–121`), Balance normalization | `IsBalancedQuaternaryLegendrePair`, `exists_isBalancedQuaternaryLegendrePair` (`EvenLength.lean`) |
| Section 2.1 (`lines 125–147`), DFT, PSD-test & Wiener–Khinchin | `LegendrePair.IsQuaternaryLegendrePair.psd_add_eq`, `psd_le`, `psd_eq_sum_paf_inv_primRoot`, `psd_eq_sum_star_paf_primRoot`, `not_psd_eq_sum_paf_pow_primRoot` |
| Section 2.2, Lemma 1 (`lines 160–168`) | `lemma_one_brock` (`ProductConditions.lean`) |
| Section 2.2, Lemma 2 (`lines 172–174`) | `lemma_two_twoSquare` (`ProductConditions.lean`) |
| Section 2.2, Lemma 3 (`lines 178–183`) & remarks | `lemma_three_brock_prime`, `lemma_three_mod_four_eq_three`, `lemma_three_fermat_prime` (`ProductConditions.lean`) |
| Section 2.2 (`lines 188–230`), Galois correspondence & relative norms | `cyclotomic_galois_bijection`, `relNorm_four_eq_prod_range`, `norm_adjoin_int_eq_normSq_subfields` (`ProductConditions.lean`) |
| Section 3 (`lines 236–270`, `\label{evenodd1}`–`\label{4k}`), Even/odd subsequence sums & mod-8 parity | `evenSubseqSum`, `oddSubseqSum`, `psd_half_A_eq`, `psd_half_B_eq`, `evenSubseqCount_identities`, `psdHalfNat_eq_four_mul_and_mod_eight` (`EvenLength.lean`) |
| Section 3, Example 4 (`lines 275–282`) | `psd_half_fin_six` (`EvenLength.lean`) |
| Section 3 (`lines 284–356`), Divisible-by-4 congruences | `modFourSubseqSum`, `dft_and_psd_quarter_gaussian`, `psdQuarterNat_mod_eight`, `psdHalfNat_mod_sixteen` (`EvenLength.lean`) |
| Section 3, Example 5 (`lines 358–362`) | `example_five_psdHalfNat_fin_32` (`EvenLength.lean`) |
| Section 3, Proposition 1 (`lines 365–383`) | `proposition_one`, `proposition_one_up_to_balance` (`EvenLength.lean`) |
| Section 4 (`lines 388–410`), Cyclotomic DFT integrality & $3\ell/d$ norm identities | `dft_mem_adjoin_roots`, `norm_dft_three_eq_of_not_four_dvd`, `erratum_norm_dft_three_not_four_dvd` (`ProductConditions.lean`) |
| Section 4, Theorem 7 (`lines 415–430`) & CRT modulus (`lines 432–435`) | `theorem_seven_one`, `theorem_seven_three_of_coprime`, `theorem_seven_three_rhs`, `oddPrimeRadFour`, `crt_combined_modulus`, `erratum_theorem_seven_three_twelve` (`ProductConditions.lean`) |
| Section 4 (`lines 440–442`), Complementary PSD products | `complementary_prod_one`, `complementary_prod_three`, `complementary_prod_three_any_d` (`ProductConditions.lean`) |
| Section 4, Example 8 (`lines 444–466`) | `example_eight_prime_mod_twelve`, `example_eight_products_len_six`, `example_eight_card_total`, `example_eight_card_balanced`, `example_eight_card_psd_three`, `example_eight_card_psd_le`, `example_eight_card_surviving`, `example_eight_surviving_paf`, `example_eight_card_partner_A` (`ProductConditions.lean`) |
| Section 5.1 (`lines 499–525`), $\ell = 28$ eligible PSDs & product tests | `eligible_psd_pairs_len_28` (`EvenLength.lean`), `IsEligiblePrimeMod28`, `prod_test_28_*` (`ProductTests.lean`) |
| Section 5.1, Example 9 (`lines 530–564`), $\ell = 28$ pair & 8 product factorizations | `seqA28`, `seqB28`, `isBalancedQuaternaryLegendrePair_seq28`, `psd_multiples_of_seven_seq28`, `not_psd_eq_sum_paf_pow_seqA28`, `psd_prod_*_seq28`, `shifted_psd_prod_seq28`, `prime_factors_psd_prod_seq28`, `squarefreePart_psd_prod_*_seq28`, `prime_dvd_squarefreePart_psd_prod_mod_28` (`SpectralProducts.lean`) |
| Section 5.2 (`lines 567–637`), $\ell = 30$ pairs, product tests & Jedwab–Pender construction | `eligible_psd_pairs_len_30` (`EvenLength.lean`), `prod_test_30_*` (`ProductTests.lean`), `seqA30First`, `seqB30First`, `seqA30Second`, `seqB30Second`, `seqA30JedwabPender`, `seqB30JedwabPender`, `inequivalent_seq30JedwabPender` (`Constructions.lean`) |
| Section 5.3 (`lines 639–682`), $\ell = 32$ pairs, product tests & comma discrepancy | `eligible_psd_pairs_len_32` (`EvenLength.lean`), `prod_test_32_all` (`ProductTests.lean`), `seqA32First`, `seqB32First`, `seqA32Second`, `seqB32Second`, `erratum_psd_twelve_twenty_eight_not_int` (`Constructions.lean`) |
| Section 5.4 (`lines 685–703`), $\ell = 34$ pair & product tests | `eligible_psd_pairs_len_34` (`EvenLength.lean`), `prod_test_34_even`, `prod_test_34_odd` (`ProductTests.lean`), `seqA34`, `seqB34`, `isBalancedQuaternaryLegendrePair_seq34`, `evenSubseqSum_seq34`, `psd_half_seq34` (`Constructions.lean`) |
| Abstract & Section 1 (`lines 50, 104`), Unified existence for $\ell \in \{28, 30, 32, 34\}$ | `exists_balanced_quaternaryLegendrePair_28_30_32_34`, `exists_quaternaryLegendrePair_28_30_32_34` (`ProductTests.lean`) |
