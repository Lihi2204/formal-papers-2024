# Semantic Security in the General Bounded Storage Model: A New Proof (`arXiv:2403.18935v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the encryption protocol, discrepancy and Chernoff bounds, decoder-goodness
estimates, hybrid security reduction, and exact scope analysis from Mohammad Moltafet, Hamid R.
Sadjadpour, and Zouheir Rezki, *"On the Semantic Security in the General Bounded Storage Model: A
New Proof"* (`arXiv:2403.18935v1`). All results are proved under standard Lean axioms.

## Formalization Notes

The notes below record three mathematical scope discrepancies identified while formalizing
Mohammad Moltafet, Hamid R. Sadjadpour, and Zouheir Rezki, *"On the Semantic Security in the
General Bounded Storage Model: A New Proof"* (`arXiv:2403.18935v1`,
`Main.tex`), together with machine-checked counterexamples in
[`Papers/arxiv-2403.18935/Errata.lean`](Papers/arxiv_2403_18935/Errata.lean) and exact amended theorems proved under
standard Lean axioms.

### 1. Global vs. Block-Wise Balance in Lemma 1

- **Compiled statement** (`Main.tex`, lines 286–295): Lemma 1 states that for any string
  $\underline{\alpha} \in \{0,1\}^{nk}$ in which neither the fraction of ones nor the fraction of
  zeros in $\underline{\alpha}$ is less than $1/8$ (written with a double negation in prose), the
  discrepancy satisfies $d(\underline{\nu}(i, \underline{\alpha})) \le K \cdot 2^{-k/3}$.
- **Note**: In the proof (`Main.tex`, lines 474–495), the fractions $p$ and $p' = 1 - p$ are
  treated as uniform across every individual $n$-bit block $\underline{\alpha}^{(j)}$ ($1 \le j \le k$),
  yielding $|\Pr(\mathbf{Z}(i, \underline{\alpha}) = 0) - \Pr(\mathbf{Z}(i, \underline{\alpha}) = 1)|
  = |p' - p|^k$. When $\underline{\alpha}$ is balanced only *globally* across all $kn$ bits, the
  product $\prod_{j=1}^k |\sum_{t=0}^{n-1} \overline{\alpha^{(j)}[t]}|$ can reach $K = n^k$.
- **Counterexample**: `errata_lemma1_global_balance_counterexample` in `Errata.lean` constructs
  `globalBalanceWitness n` for $k = 2$ and every $n \ge 1$ ($m \ge 1$), whose first block is all
  ones and whose second block is all zeros. Globally, half the bits are ones and half are zeros
  ($\ge 1/8$), yet $d(\underline{\nu}(i, \underline{\alpha})) = n^2 = K > K \cdot 2^{-2/3}$.
- **Formalization**: `discrepancy_eq_prod` and `discrepancy_le_of_block_balanced` in `Discrepancy.lean`
  prove the exact bound $d(\underline{\nu}(i, \underline{\alpha})) \le K \cdot 2^{-k/3}$ under the
  block-wise condition that each block $\underline{\alpha}^{(j)}$ contains at least $n/8$ ones and
  at least $n/8$ zeros.

### 2. Explicit Lower Bounds on $n$ in Lemmas 2, 3, and 9

- **Compiled statements** (`Main.tex`, lines 301–318 and 403–409): Lemma 2 states $|\mathcal{D}| <
  2^{0.544kn}$ and Lemma 3 states that each row of $\Delta = \mathbf{V}^T \mathbf{V}$ has at most
  $2^{0.544kn}$ entries exceeding $K \cdot 2^{-k/3}$ in magnitude, without an explicit lower bound
  on $n$ in the theorem statements (proof line 508 uses $-0.0003kn + 1 < 0$, noting in a footnote
  that in practice $n > 2^{45}$). Similarly, Lemma 9 (`Main.tex`, line 659) uses $-0.002kn + k/3 < 0$.
- **Note**: For small $n$ satisfying the standing condition $m < n$, the unguarded inequality
  $|\mathcal{D}| < 2^{0.544kn}$ fails.
- **Counterexample**: `errata_lemma2_and_lemma3_small_n_counterexample` in `Errata.lean` exhibits
  $k = 5$, $n = 3$, $m = 1$ ($m < n$), where any string with four constant blocks and one
  non-constant block has discrepancy at least $3^4 \cdot 1 = 81 > 243 \cdot 2^{-5/3}$. There are
  $5 \cdot 2^4 \cdot 6 = 480$ such strings, so $|\mathcal{D}| \ge 480 > 2^{0.544 \cdot 15}
  \approx 286.02$, and every row of $\Delta$ has at least $480$ entries exceeding $K \cdot 2^{-k/3}$.
- **Formalization**: `card_badDiscrepancySet_le_cosh` establishes the exact block-product Chernoff bound for
  all $k \ge 0$ and $n \ge 1$; `card_badDiscrepancySet_lt` and `card_gramMatrix_row_gt_le` prove
  Lemmas 2 and 3 for all $n \ge 16$; and `prob_isGoodDecoder_le` proves Lemma 9 for all $n \ge 167$
  (where $-0.002kn + k/3 \le 0$).

### 3. Multi-Bit ($m \ge 2$) Correlation Between $\mathbf{X}^{-i}$ and $B_1(\boldsymbol{\alpha})$ in Proposition 1 and Theorem 1

- **Compiled statements** (`Main.tex`, lines 207–212 and 247–253): Proposition 1 bounds the
  bit-prediction advantage $|\Pr(B_2(\boldsymbol{\eta}, \mathbf{Z}, \mathbf{X}^{-i}) =
  \mathbf{Z}(i, \boldsymbol{\alpha})) - 1/2| < 2^{-k/6} + 2^{-0.002kn + 1}$ for general message
  size $m < n$, and Theorem 1 deduces semantic security with advantage $< m(2^{-k/6 + 1} +
  2^{-0.002kn + 2})$.
- **Note**: Although Lemma 5 (`indepFun_key_puncturedKey`) proves that $\mathbf{X}^{-i}$ is independent
  of $\mathbf{Z}$ alone, $\mathbf{X}^{-i}$ and $\boldsymbol{\eta} = B_1(\boldsymbol{\alpha})$ both
  depend on the same public random string $\boldsymbol{\alpha}$. Conditioning on $\boldsymbol{\eta} =
  B_1(\boldsymbol{\alpha})$ in Lemma 9 (`prob_isGoodDecoder_le`) and Proposition 1 treats the
  good set $L_{\underline{H}(i, \boldsymbol{\eta})}$ as independent of $\mathbf{X}^{-i}$, whereas
  $\underline{H}(i, \boldsymbol{\eta})$ is evaluated at $\mathbf{X}^{-i}$ (which varies with
  $\boldsymbol{\alpha}$ and $\mathbf{Z}$). When $m \ge 2$ and $n$ is even, an adversary can correlate
  $B_1(\boldsymbol{\alpha})$ with $\mathbf{X}^{-i}$ using only $2k \le 0.45 kn$ bits of storage.
- **Counterexample**: `errata_prop1_and_thm1_multibit_counterexample` in `Errata.lean` instantiates
  $k = 300$, $n = 200 \ge 167$, $m = 199 < n$, and $\beta = 600 \le 0.45 kn$. In Phase I,
  `parityRecorder` stores the even-position XOR parity $\bigoplus_{r=0}^{99} \alpha^{(j)}[2r]$ and
  odd-position XOR parity $\bigoplus_{r=0}^{99} \alpha^{(j)}[2r+1]$ for each $j \in \mathrm{Fin}\, 300$
  ($600$ bits total). Because the sub-keys for even message indices $0, 2, \dots, 198$ shift by even
  offsets modulo $200$, XORing the selected block parities equals $\bigoplus_{r=0}^{99} X_{2r}$ for
  every $(\boldsymbol{\alpha}, \mathbf{Z})$. Hence `parityBitDecoder` recovers $X_0$ from
  $\mathbf{X}^{-0}$ with probability $1$ (advantage $1/2 > 2^{-50} + 2^{-119}$), and
  `parityDistinguisher` distinguishes $\mathbf{M}^0 = \mathbf{0}$ from $\mathbf{M}^1 = (1, 0, \dots, 0)$
  with probability difference $1 > 199(2^{-49} + 2^{-118})$.
- **Formalization**: In `Security.lean`, `bit_security_fixed_punctured` proves Proposition 1 for all
  $m \ge 1$, $n \ge 167$, $\beta \le 0.45 kn$, and every fixed punctured key $\underline{x}^{-i}$;
  `bit_security_single_bit` and `semantic_security_single_bit` prove Proposition 1 and Theorem 1
  unconditionally for single-bit messages ($m = 1$, where $\mathbf{X}^{-0}$ is empty); and
  `semantic_security_of_bit_security` proves the multi-bit semantic-security bound from bit security
  across all coordinates $i \in \mathrm{Fin}\, m$.

## Source & Attribution

- **Title**: *On the Semantic Security in the General Bounded Storage Model: A New Proof*
- **Author(s)**: Mohammad Moltafet, Hamid R. Sadjadpour, Zouheir Rezki
- **Copyright**: Copyright © 2024 Mohammad Moltafet, Hamid R. Sadjadpour, Zouheir Rezki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.18935 (`arXiv:2403.18935v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

The formalization covers every definition, lemma, proposition, theorem, and reduction in
`Main.tex` (`arXiv:2403.18935v1`), together with machine-checked
scope-boundary counterexamples in `Papers/arxiv-2403.18935/Errata.lean` (detailed in
`## Formalization Notes`):

- **Single-bit (`m = 1`) and fixed-punctured multi-bit (`m ≥ 1`) security**:
  - For $m = 1$ (where the punctured key $\mathbf{X}^{-0}$ is empty), both bit security
    (`bit_security_single_bit`) and semantic security (`semantic_security_single_bit`) hold
    unconditionally for all $k \ge 0$, $n \ge 167$, and storage bound $\beta \le 0.45 kn$.
  - For arbitrary message length $m \ge 1$, bit security holds at every fixed punctured key
    $\underline{x}^{-i}$ (`bit_security_fixed_punctured`), and multi-bit semantic security
    (`semantic_security_of_bit_security`) follows from bit security across all coordinates
    $i \in \mathrm{Fin}\, m$ via the hybrid reduction (`semantic_to_bit_security`).
  - For multi-bit messages $m \ge 2$ with even block length $n$ (such as the paper's benchmark
    $k = 300$, $n = 200$, $m = 199$, $\beta = 600 \le 0.45 kn$), conditioning on $B_1(\boldsymbol{\alpha})$
    does not keep $\mathbf{X}^{-i}$ independent of $B_1(\boldsymbol{\alpha})$: storing the
    even- and odd-position XOR parities of each block $\boldsymbol{\alpha}^{(j)}$ ($2k$ bits)
    allows exact recovery of $X_0$ from $\mathbf{X}^{-0}$ and distinguishing advantage $1$
    (`errata_prop1_and_thm1_multibit_counterexample`).
- **Explicit parameter thresholds**:
  - `Lemma 1` holds under block-wise $1/8$-balance (`discrepancy_le_of_block_balanced`), whereas
    global $1/8$-balance across all $kn$ bits allows $d(\underline{\nu}(i, \underline{\alpha})) = K$
    (`errata_lemma1_global_balance_counterexample`).
  - `Lemmas 2–3` hold for all $n \ge 16$ (`card_badDiscrepancySet_lt`, `card_gramMatrix_row_gt_le`)
    and `Lemma 9` / `Proposition 1` / `Theorem 1` hold for all $n \ge 167$ (`prob_isGoodDecoder_le`),
    where $-0.002kn + k/3 \le 0$.

## Module Map

- [`Papers/arxiv-2403.18935.lean`](Papers/arxiv_2403_18935/): root import file re-exporting all five modules.
- [`Papers/arxiv-2403.18935/Protocol.lean`](Papers/arxiv_2403_18935/Protocol.lean):
  - Carriers `AlphaSpace k n`, `KeySpace k n`, `Message m`, `uniformProb`.
  - Protocol operations `subKey`, `finalKeyBit`, `finalKey`, `puncturedKey`, `encrypt`, `decrypt`,
    and decryption correctness `decrypt_encrypt` (`Section II.A`, `Algorithm 1`).
  - Mutual independence of final key bits (`finalKeyBit_iIndepFun`, `finalKey_prob_eq`, `Lemma 4`)
    and statistical independence of $\mathbf{Z}$ and $\mathbf{X}^{-i}$ (`puncturedKey_cond_prob_eq`,
    `indepFun_key_puncturedKey`, `Lemma 5`).
- [`Papers/arxiv-2403.18935/Discrepancy.lean`](Papers/arxiv_2403_18935/Discrepancy.lean):
  - Enumerations and sign encodings `numKeys`, `numStrings`, `keyEnum`, `alphaEnum`, `bitSign`,
    `vecSign`, `nuVec`, `discrepancy`, `badDiscrepancySet`, `discrepancyMatrix`, `gramMatrix`,
    `gramMatrixEnum` (`Definitions 1–3`).
  - Block-product factorization `discrepancy_eq_prod` and repaired balance bound
    `discrepancy_le_of_block_balanced` (`Lemma 1`).
  - Block-product Chernoff bound `card_badDiscrepancySet_le_cosh`, `card_badDiscrepancySet_lt`
    (`Lemma 2`, $n \ge 16$), and Gram-matrix row bound `card_gramMatrix_row_gt_le` (`Lemma 3`, $n \ge 16$).
- [`Papers/arxiv-2403.18935/Goodness.lean`](Papers/arxiv_2403_18935/Goodness.lean):
  - Goodness predicate `isGoodDecoder`, key-output vector `decoderVec`, and sign inner product
    `decoderNuDot` (`Definitions 4–5`).
  - Inner-product equivalence `goodnessProb_eq`, `isGoodDecoder_iff` (`Lemma 6`), Cauchy–Schwarz
    cardinality bound `card_goodAlphaSet_lt` (`Lemma 7`, $n \ge 16$), preimage fiber bound
    `prob_card_preimageFiber_lt_le` (`Lemma 8`, $\beta \le 0.45 kn$), and goodness probability
    bound `prob_isGoodDecoder_le` (`Lemma 9`, $n \ge 167$, $\beta \le 0.45 kn$).
- [`Papers/arxiv-2403.18935/Security.lean`](Papers/arxiv_2403_18935/Security.lean):
  - Bit security `bit_security_fixed_punctured` and `bit_security_single_bit` (`Proposition 1`).
  - Hybrid-message reduction `hybridMessage` and `semantic_to_bit_security` (`Lemma 10`).
  - Semantic security `semantic_security_of_bit_security` and `semantic_security_single_bit`
    (`Theorem 1`), plus randomized-adversary Fubini reductions
    `randomized_bit_security_of_deterministic` and `randomized_semantic_security_of_deterministic`
    (`Remark 4`).
- [`Papers/arxiv-2403.18935/Errata.lean`](Papers/arxiv_2403_18935/Errata.lean):
  - Compiling counterexamples `errata_lemma1_global_balance_counterexample`,
    `errata_lemma2_and_lemma3_small_n_counterexample`, and
    `errata_prop1_and_thm1_multibit_counterexample`.
