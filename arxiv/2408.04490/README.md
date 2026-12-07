# Formalization of *Symmetric Encryption Scheme Based on Quasigroup Using Chained Mode of Operation*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Satish Kumar, Harshdeep Singh, Indivar Gupta, and Ashok Ji Gupta, *Symmetric Encryption Scheme Based on Quasigroup Using Chained Mode of Operation* (`arXiv:2408.04490v1`).

## Formalization Notes

Five statement discrepancies in `arXiv:2408.04490v1` are verified by explicit Lean counterexamples and paired with amended definitions or sharp theorems; full mathematical details appear below:

1. **Reversed component composition in the $\mathfrak{d}$-transformation** (Definition 2.5 item (ii), Theorem 2.6): disproved by `dTransformLit_counterexample` and repaired by `gVecAux` / `dTransform` in [`StringTransformations.lean`](Papers/arxiv_2408_04490/StringTransformations.lean).
2. **Chosen-ciphertext vulnerability of unauthenticated $\widetilde{\mathrm{SEBQ}}$** (Section 4.1, Algorithm 7, Theorem 4.3): disproved for all `k₀ : ℕ` by `tildeSebqScheme_indCca_adv_eq_one` (`l = 1`) and `tildeSebqMultiBlockCca_adv_eq_one` (`l = 2`), alongside the 0-query CPA break `tildeSebq_zeroQuery_indCpa_adv_eq_one`, with Encrypt-then-MAC reducing IND-CCA/LOR-CCA to MAC unforgeability plus inner IND-CPA (`repairedTildeSebqScheme_indCca_bound`, `repairedTildeSebqScheme_lorCca_bound`) in [`TildeSebqSecurity.lean`](Papers/arxiv_2408_04490/TildeSebqSecurity.lean).
3. **Single-block vector-update XOR omission and 64-bit operation count** (Section 5, Propositions 5.1 and 5.2): analyzed in `paperEncOps_one_block_lt_exact`, `paperEncOps_64bit_discrepancy`, and `sebqExact_64bit_discrepancy`, with exact operation counts proved in `sebqEnc_exact_ops_match` and `sebqDec_exact_ops_match` in [`ComplexityAndSecurityLevel.lean`](Papers/arxiv_2408_04490/ComplexityAndSecurityLevel.lean).
4. **Strict vs. non-strict Latin square order threshold for 128-bit security** (Proposition 5.3): disproved at $m = 11$ by `prop_securitylevel_counterexample_eleven` and repaired by `pow128_le_latinSquare_count_mul_380` (`∀ m ≥ 11, 2^128 ≤ L(m) * 380`) in [`ComplexityAndSecurityLevel.lean`](Papers/arxiv_2408_04490/ComplexityAndSecurityLevel.lean).
5. **Single-block single-IV `(l = 1, n = 1)` scope of non-repeated IND-CPA security** (Theorem 4.1, Bullet 2): `sebq_indcpa_nonrepeated` establishes `indCpaAdv = 0` for `(l = 1, n = 1)`, whereas `0`-query non-repeated adversaries achieve positive IND-CPA advantage for `l ≥ 2` (`sebqMultiBlockZeroQueryCpa_adv_pos`, `sebqMultiBlockOneBitCpa_adv_eq_one`) and `n ≥ 2` (`sebqMultiIvZeroQueryCpa_adv_eq_one`) in [`SecurityAnalysis.lean`](Papers/arxiv_2408_04490/SecurityAnalysis.lean).

This section records five mathematical statement discrepancies identified in the compiled LaTeX source of Satish Kumar, Harshdeep Singh, Indivar Gupta, and Ashok Ji Gupta, *Symmetric Encryption Scheme Based on Quasigroup Using Chained Mode of Operation* (`arXiv:2408.04490v1`, `interactnlmsample.tex`). Each item cites the exact compiled source location, explains the discrepancy under the paper's standing assumptions, exhibits a compiling Lean 4 counterexample on canonical carriers, and references the corresponding repaired or scoped Lean definitions and theorems.

---

### 1. Component indexing and composition order in the $\mathfrak{d}$-transformation (`g_c^n`)

- **Source location**: Section 2, Definition 2.5 item `(ii)`, in `interactnlmsample.tex` (`arXiv:2408.04490v1`, line 544).
- **Source statement**: For a quasigroup $(Q, *)$ with parastrophe $(Q, \backslash)$, left-division maps $G_b(c) = b \backslash c$, and $c \in Q$, item `(ii)` writes $g_c^n(b_1 b_2 \dots b_n) = d_1 d_2 \dots d_m$ with components
  $$
  d_{n-i+1} = G_{b_n} \circ G_{b_{n-1}} \circ \dots \circ G_{b_{n-i+1}}(c), \qquad i = \overline{1, n},
  $$
  and defines $G_c^n = f \circ g_c^n$ and $G^{l,n}$ (Theorem 2.6).
- **Note**: Alongside writing $d_1 d_2 \dots d_m$ for an element of $Q^n$, the displayed formula applies $G_{b_n}$ already at $i = 1$ (giving $d_n = b_n \backslash c$ rather than $d_n = c$) and composes $G_{b_j}$ in decreasing index order $n, n - 1, \dots, n - i + 1$ rather than increasing order $n - i + 2, \dots, n$. Because the forward map $f_a^n(b_1 \dots b_n) = (e_1, \dots, e_n)$ satisfies $e_1 = b_1 * a$, $e_j = b_j * e_{j-1}$ for $2 \le j \le n$, and $e_n = c = F_\beta(a)$, inverting $f_a^n(\beta)$ from $c = e_n$ requires setting $d_n = e_n = c$ and recovering $d_{j-1} = e_{j-1} = b_j \backslash d_j = G_{b_j}(d_j)$ for $j = n$ down to $2$, i.e., $d_{n-i+1} = (G_{b_{n-i+2}} \circ \dots \circ G_{b_n})(c)$ for $i = \overline{1, n}$. Notice that the paper's own decryption pseudocode in Section 3.3 (Algorithm 6, lines 791–798) computes $k_{n,j} = c_j$ and $k_{i-1,j} = k_{i,j-1} \backslash k_{i,j}$ for $i = n$ down to $2$, matching the corrected recurrence. Under the literal formula in Definition 2.5 item `(ii)`, $G^{l,n}$ fails to invert $F^{l,n}$ on multi-block plaintexts.
- **Lean counterexample** ([`StringTransformations.lean`](Papers/arxiv_2408_04490/StringTransformations.lean)):
  - `gVecAuxLit`, `dVecLit`, `dTransformLit`: literal formalization of Definition 2.5 item `(ii)`.
  - `dTransformLit_counterexample`: on $Q = (\mathrm{Fin}\ 1 \to \mathbb{Z}_2)$ equipped with the genuine Latin square `L = LatinSquare.add Q`, block count $l = 2$, state length $n = 2$, initial vector $\beta = ![0, 1]$, and plaintext $\alpha = ![0, 0]$, the second decrypted block satisfies `(dTransformLit L (eTransform L α β).1 β).1 1 ≠ α 1`.
- **Amended definitions and theorems** ([`StringTransformations.lean`](Papers/arxiv_2408_04490/StringTransformations.lean), [`SebqScheme.lean`](Papers/arxiv_2408_04490/SebqScheme.lean)):
  - `gVecAux`, `dVec`, `dTransform`, `dTransformText`: formalizes the corrected backward recurrence matching Algorithm 6 (lines 791–798).
  - `dTransform_eTransform`, `eTransform_dTransform`, `dTransform_eTransform_pair`, `eTransform_dTransform_pair`, `dTransformText_eTransformText`, `eTransformText_dTransformText`, `eTransformTextPerm`, `dTransformTextPerm`, `dTransformTextPerm_eq_symm`: proves full two-sided inversion and bijectivity for every `L : LatinSquare Q`, `0 < n`, `l : ℕ`, `α γ : Fin l → Q`, and `β : Fin n → Q`.
  - `sebqDecTable_eq_dTransform`: proves that the 2D table decryption algorithm in Section 3.3 (Algorithm 6, lines 780–801) coincides with `dTransform` for all `0 < n`.

---

### 2. Chosen-ciphertext vulnerability of the unauthenticated $\widetilde{\mathrm{SEBQ}}$ construction

- **Source location**: Section 4.1, Algorithm 7 and Theorem 4.3, in `interactnlmsample.tex` (`arXiv:2408.04490v1`, lines 964–991).
- **Source statement**: Algorithm 7 defines $\widetilde{\mathrm{SEBQ}}$ by expanding the initial vector $R \in Q^{k_0}$ via a variable-length output pseudorandom function $G_a(R) \in Q^a$ ($a > 1$) and setting
  $$
  \widetilde{E}_*(m_i, R^{(i)}) = E_*(m_i, G_a(R^{(i)})), \qquad
  \widetilde{D}_\backslash(c_i, S^{(i)}) = D_\backslash(c_i, G_a(S^{(i)})),
  $$
  and Theorem 4.3 states that $\widetilde{\mathrm{SEBQ}}$ is IND-CCA2 secure.
- **Note**:
  1. *(Missing authentication / IND-CCA2 & LOR-CCA breaks)*: The ciphertext of $\widetilde{\mathrm{SEBQ}}$ consists of $(R, C) \in Q^{k_0} \times Q^l$ without any integrity tag or message authentication code binding $C$ to $R$, and the decryption oracle $\widetilde{\mathcal{D}}_K(R', C')$ applies $G_{G_a(R')}^l(C')$ directly to arbitrary fresh ciphertext blocks $C' \ne C^*$ paired with the challenge prefix $R^*$. Consequently, regardless of the choice of $G$, $k_0 \in \mathbb{N}$, or expansion factor $a > 1$, an adaptive IND-CCA (or LOR-CCA) adversary can recover the challenge bit $b$ with advantage `1`:
     - For single-block messages ($l = 1$) and any $k \ge 1, k_0 \in \mathbb{N}, a > 1$, querying $\widetilde{\mathcal{D}}_K(R^*, C)$ on the $2^k - 1$ ciphertexts $C \ne C^*$ reveals whether any $C \ne C^*$ decrypts to $m_0$, yielding IND-CCA and LOR-CCA advantage `1`.
     - For multi-block messages ($l \ge 2$), modifying only the final ciphertext block $C' = (c_1^*, c_2^* \oplus \delta)$ with $\delta \ne 0$ preserves $R^*$ and the intermediate state $S^{(2)} = F_{m_1}^a(G_a(R^*))$, so $(R^*, C') \ne (R^*, C^*)$ is a legal decryption query that decrypts to $(m_b^{(1)}, m')$ with $m' \ne m_b^{(2)}$, yielding IND-CCA and LOR-CCA advantage `1` in **1 decryption query**.
  2. *(Unkeyed `G` IND-CPA vulnerability at `k = 1, a = 2`)*: Because `tildeSebqScheme` treats $G$ as a fixed unkeyed function (Algorithm 7 samples only the quasigroup key, not a secret PRF key for $G$) and for $k = 1, a = 2$ every Latin square satisfies $L(x, y) = x + y + L(0, 0)$ (so $e_{\mathrm{SEBQ}}(L, [r_0, r_1], [m])_0 = r_0 + r_1 + m$), a `0`-query IND-CPA adversary already achieves advantage `1` against `tildeSebqScheme 1 k₀ 1 2 G` for every $k_0 \in \mathbb{N}$ and every unkeyed function $G$.
- **Lean counterexamples** ([`TildeSebqSecurity.lean`](Papers/arxiv_2408_04490/TildeSebqSecurity.lean)):
  - `tildeSebqScheme`, `tildeSebqScheme_correct`: faithful formalization of Algorithm 7 and its decryption correctness for all $a > 0$.
  - `tildeSebqScheme_indCca_adv_eq_one`, `tildeSebqScheme_lorCca_adv_eq_one`: proves `indCcaAdv (tildeSebqScheme k k₀ 1 a G) (fun _ ↦ 1) (sebqIndCcaAdv k k₀ hk) = 1` (and `lorCcaAdv ... = 1` via `indCcaToLorCca`) universally for all $k \ge 1$, $k_0 \in \mathbb{N}$, $a > 1$, and all functions $G$.
  - `tildeSebqMultiBlockCcaAdv`, `tildeSebqMultiBlockCca_adv_eq_one`, `tildeSebqMultiBlockLorCca_adv_eq_one`: constructs an explicit 1-decryption-query adversary for $l = 2, k = 1$ (`tildeSebqMultiBlockCcaAdv_decQueryBound = 1`) and proves `indCcaAdv (tildeSebqScheme 1 k₀ 2 a G) (fun _ ↦ 2) (tildeSebqMultiBlockCcaAdv k₀) = 1` (and `lorCcaAdv ... = 1`) for all $k_0 \in \mathbb{N}$, $a \in \mathbb{N}$, and all functions $G$.
  - `tildeSebqZeroQueryCpaAdv`, `tildeSebq_zeroQuery_indCpa_adv_eq_one`: `0`-query IND-CPA distinguisher against unkeyed `tildeSebqScheme 1 k₀ 1 2 G` achieving advantage `1` for every `k₀ : ℕ` and every `G`.
- **Repaired construction and conditional security reduction** ([`TildeSebqSecurity.lean`](Papers/arxiv_2408_04490/TildeSebqSecurity.lean)):
  - `repairedTildeSebqScheme`, `repairedTildeSebqScheme_correct`: authenticated Encrypt-then-MAC composition appending a keyed tag `mac km (R, C)` and rejecting invalid tags in decryption.
  - `repairedToTildeCpaAdv`, `repairedToTildeCpaAdv_encQueryBound` (guarded by `[Finite Tag]`), `repairedMacForgeProb`, `repairedTildeSebqScheme_indCca_bound`, `repairedTildeSebqScheme_lorCca_bound`: proves via a concrete game-hopping reduction that for every IND-CCA adversary `A`,
    `indCcaAdv (repairedTildeSebqScheme ...) ≤ indCpaAdv (tildeSebqScheme ...) (repairedToTildeCpaAdv ... A) + 2 * repairedMacForgeProb ... A`
    (and likewise for `lorCcaAdv ... (indCcaToLorCca A)`). Thus Encrypt-then-MAC reduces IND-CCA/LOR-CCA security to MAC unforgeability plus IND-CPA security of the inner scheme; achieving full unconditional IND-CCA security additionally requires pairing the MAC with an IND-CPA-secure inner scheme (since unkeyed `tildeSebqScheme` itself fails `0`-query IND-CPA at `k = 1, a = 2`, as well as repeated-query and multi-block IND-CPA).

---

### 3. Operation count formula and 64-bit plaintext / 16-bit IV operation count

- **Source location**: Section 5, Propositions 5.1 and 5.2, and the 64-bit operation example, in `interactnlmsample.tex` (`arXiv:2408.04490v1`, lines 1409–1425).
- **Source statement**: For $Q = \mathbb{F}_2^k$, message $M \in (\mathbb{F}_2^k)^l$, and initial vector $IV \in Q^n$, Propositions 5.1 and 5.2 state that the number of operations required for encryption (and decryption) is $n + (l - 1)(n + k)$ (with proof stating $(l - 1)(n + k)$ operations plus $n$ XOR operations for updating the vector). Line 1425 further states that encrypting a 64-bit message ($lk = 64$) with a 16-bit initial vector ($nk = 16$) requires `70` operations.
- **Note**:
  1. *(Single-block omission and general block/bit accounting)*: In Algorithms 5 and 6 (lines 702–708 and 791–799), each of the $l$ message blocks performs $n$ quasigroup operations ($*$ or $\backslash$) together with a state update `xorTail` that XORs $n$ elements of $Q = \mathbb{F}_2^k$, requiring $n - 1$ block additions in $Q$ (i.e., $(n - 1)k$ bit XORs) per message block—a total of $ln$ quasigroup operations and $l(n - 1)$ block XORs (or $ln + l(n - 1)k$ bit-level operations) for $n \ge 1$. For $l = 1$ with $n \ge 2$ and $k \ge 1$, the stated formula $n + (l - 1)(n + k)$ evaluates to $n$, omitting the $n - 1$ block XORs ($(n - 1)k$ bit XORs) executed in the single block's vector update. (Even if the vector update on the final block is skipped when no further blocks follow, $l = 1$ requires $n$ operations, whereas for $l \ge 2$ updating $l - 1$ intermediate states with $(n - 1)k$ bit XORs each yields $ln + (l - 1)(n - 1)k$, which coincides with $n + (l - 1)(n + k)$ only when $n = 2$ or $k = 0$.)
  2. *(64-bit plaintext / 16-bit IV count)*: For $lk = 64$ and $nk = 16$, the positive divisors of $16$ give $(n, l, k) \in \{(16, 64, 1), (8, 32, 2), (4, 16, 4), (2, 8, 8), (1, 4, 16)\}$. Evaluating $n + (l - 1)(n + k)$ on these five parameter tuples gives $1088, 318, 124, 72, 69$ respectively (and $64$ for $n = 4, l = 16, k = 0$), so `70` does not occur for any valid factorization (nor under exact block or bit operation counts).
- **Lean witnesses and exact formalization** ([`ComplexityAndSecurityLevel.lean`](Papers/arxiv_2408_04490/ComplexityAndSecurityLevel.lean)):
  - `paperEncOps_one_block_lt_exact`: proves `paperEncOps n 1 k < sebqExactBlockOps n 1 ∧ paperEncOps n 1 k < sebqExactBitOps n 1 k` for all $n \ge 2$ and $k \ge 1$.
  - `paperEncOps_64bit_discrepancy` and `sebqExact_64bit_discrepancy`: proves `paperEncOps 4 16 4 = 124`, `paperEncOps 2 8 8 = 72`, `paperEncOps 4 16 0 = 64`, and `∀ n l k : ℕ, l * k = 64 → n * k = 16 → paperEncOps n l k ≠ 70 ∧ sebqExactBlockOps n l ≠ 70 ∧ sebqExactBitOps n l k ≠ 70`.
  - `sebqEncTableWithOps`, `sebqDecTableWithOps`, `sebqEnc_exact_ops_match`, `sebqDec_exact_ops_match`, `sebqEnc_exact_total_ops_match`, `sebqDec_exact_total_ops_match`: recursive cost-instrumented evaluators and inductive proofs establishing exact operation counts (`l * n` quasigroup operations and `l * (n - 1)` block XORs for all $n \ge 1$).

---

### 4. Latin square order threshold for 128-bit known-ciphertext security (`m = 11`)

- **Source location**: Section 5, Proposition 5.3, in `interactnlmsample.tex` (`arXiv:2408.04490v1`, lines 1431–1438).
- **Source statement**: For $Q = \mathbb{F}_2^4$ ($k = 4$), 128-bit ciphertext ($l = 32$), and 32-bit initial vector ($n = 8$, requiring $8 + 31 \times 12 = 380$ operations, using Eq. (5)), Proposition 5.3 states that to attain 128-bit security ($L(m) \times 380 \ge 2^{128}$), *"the order of Latin square must be greater than 11"* ($m > 11$).
- **Note**: At $m = 11$, the Dénes–Keedwell lower bound (Eq. (4)) already gives
  $$
  D(11) = \frac{(11!)^{22}}{11^{121}} \approx 1.648 \times 10^{41} > 1.64 \times 10^{41},
  $$
  so $D(11) \times 380 \approx 6.262 \times 10^{43} > 6.26 \times 10^{43} > 3.403 \times 10^{38} \approx 2^{128}$, and hence $L(11) \times 380 \ge 2^{128}$ holds already at $m = 11$ (by Hulpke, Kaski, and Östergård 2011, reference `[47]`, $L(11) \approx 7.77 \times 10^{47}$). Using the Brégman–Minc upper bound $L(m) \le \prod_{j=1}^m (j!)^{m/j}$ (Eq. (4)), every $m \le 9$ satisfies $L(m) \times 380 < 2^{128}$, while every $m \ge 11$ satisfies $L(m) \times 380 \ge 2^{128}$. Here $m = 10$ is intermediate only between the general Dénes–Keedwell lower bound ($D(10) \times 380 \approx 5.957 \times 10^{33} < 2^{128}$) and Brégman–Minc upper bound ($B(10) \times 380 \approx 6.812 \times 10^{42} > 2^{128}$), since Table 2 gives $L(10) \approx 9.982 \times 10^{36}$, so $L(10) \times 380 \approx 3.793 \times 10^{39} \ge 2^{128}$ already.
- **Lean counterexample and amended theorems** ([`ComplexityAndSecurityLevel.lean`](Papers/arxiv_2408_04490/ComplexityAndSecurityLevel.lean)):
  - `prop_securitylevel_counterexample_eleven`: proves `11 ≤ 11 ∧ 2 ^ 128 ≤ LatinSquare.squareCount (Fin 11) * 380`, giving a counterexample to the strict lower bound $m > 11$.
  - `pow128_le_denesKeedwellLower_mul_380`, `pow128_le_latinSquare_count_mul_380`, `latinSquare_count_mul_380_lt_pow128_of_le_nine`, `prop_securitylevel_128_sharpness_and_counterexample`: establishes `LatinSquare.squareCount (Fin m) * 380 < 2 ^ 128` for all $m \le 9$, `2 ^ 128 ≤ LatinSquare.squareCount (Fin m) * 380` for all $m \ge 11$, and the negation of the strict bound $\forall m,\ 2^{128} \le L(m) \cdot 380 \to 11 < m$.

---

### 5. Single-block and single-IV scope of non-repeated IND-CPA security (Theorem 4.1, Bullet 2)

- **Source location**: Section 4, Theorem 4.1, Bullet 2 (Figure 4), in `interactnlmsample.tex` (`arXiv:2408.04490v1`, lines 865–930).
- **Source statement**: Theorem 4.1 claims IND-CPA security for SEBQ, and Bullet 2 proves `Adv^{ind-cpa}_A = 0` when repeated plaintext queries are disallowed by arguing that querying all messages $m_i \notin \{m_0, m_1\}$ determines all columns of the Latin square except columns $m_0$ and $m_1$, leaving $C$ in row $R$ of either column with equal probability $1/2$.
- **Note**: The column-swap proof (Figure 4) requires single-block plaintexts ($l = 1$) and single-block initial vectors ($n = 1$), so that `enc L M` maps `M 0` directly to `(R, ![L (R 0) (M 0)])`. When either $l \ge 2$ or $n \ge 2$, a `0`-query non-repeated adversary (which submits zero encryption-oracle queries and therefore trivially avoids repeating any message) already achieves strictly positive IND-CPA advantage:
  1. *(Multi-block `l ≥ 2, n = 1`, general `k ≥ 1`)*: On a `2`-block (or `l ≥ 2`-block) ciphertext `cStar = (R*, C*)`, if `C* 0 = R* 0` then `L (R* 0) (M 0) = R* 0` makes `eVec L (M 0) R* = ![L (R* 0) (M 0)] = ![R* 0] = R*`, forcing the second block to satisfy `C* 1 = L (R* 0) (M 1)` as well; in particular `C* 0 = R* 0 → C* 1 = C* 0` holds iff `M 1 = M 0`. Comparing `M₀ = const 0` against `M₁` differing only at coordinate `1` yields exact IND-CPA advantage `((2 ^ (2 * k) : ℕ) : ℝ)⁻¹ > 0` in `0` queries for all $k \ge 1$ and $l \ge 2$.
  2. *(Multi-block `k = 1, l = 2, n = 1`)*: Since every order-2 Latin square over $\mathbb{F}_2$ has the form `L x y = x + y + c`, the constant `c = L 0 0` cancels across two chained steps (`C* 1 = R* 0 + M 0 + M 1`), allowing a `0`-query adversary to achieve IND-CPA advantage `1`.
  3. *(Multi-IV `k = 1, l = 1, n = 2`)*: Similarly, for $k = 1, l = 1, n = 2$, chaining two IV coordinates yields `C* 0 = R* 0 + R* 1 + M 0` independently of `L 0 0`, giving a `0`-query adversary with IND-CPA advantage `1`.
- **Lean counterexamples and scoped theorem** ([`SecurityAnalysis.lean`](Papers/arxiv_2408_04490/SecurityAnalysis.lean)):
  - `sebq_indcpa_nonrepeated`: proves `indCpaAdv (sebqScheme k 1 1) (fun _ ↦ 1) A.adv = 0` for every non-repeated adversary `A : NonRepeatedSingleBlockCpaAdv k` when `l = 1, n = 1`.
  - `sebqMultiBlockZeroQueryCpaAdv`, `sebqMultiBlockZeroQueryCpa_adv_eq`, `sebqMultiBlockZeroQueryCpa_adv_pos`: proves `indCpaAdv (sebqScheme k l 1) (fun _ ↦ l) (sebqMultiBlockZeroQueryCpaAdv k l hk hl) = ((2 ^ (2 * k) : ℕ) : ℝ)⁻¹ > 0` in `0` queries for all `k ≥ 1, l ≥ 2, n = 1`.
  - `sebqMultiBlockOneBitCpaAdv`, `sebqMultiBlockOneBitCpa_adv_eq_one`: proves `indCpaAdv (sebqScheme 1 2 1) (fun _ ↦ 2) sebqMultiBlockOneBitCpaAdv = 1` in `0` queries.
  - `sebqMultiIvZeroQueryCpaAdv`, `sebqMultiIvZeroQueryCpa_adv_eq_one`: proves `indCpaAdv (sebqScheme 1 1 2) (fun _ ↦ 1) sebqMultiIvZeroQueryCpaAdv = 1` in `0` queries.

## Source & Attribution

- **Title**: *Symmetric Encryption Scheme Based on Quasigroup Using Chained Mode of Operation*
- **Author(s)**: Satish Kumar, Harshdeep Singh, Indivar Gupta, Ashok Ji Gupta
- **Copyright**: Copyright © 2024 Satish Kumar, Harshdeep Singh, Indivar Gupta, Ashok Ji Gupta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.04490 (`arXiv:2408.04490v1`); arXiv cs.CR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, constructions, security games, complexity formulas, and security-level threshold theorems across Sections 1–5 of `arXiv:2408.04490v1`:

1. **Symmetric Encryption Security Games (Section 1.2)**: finite-depth adaptive oracle query trees (`OracleProg`), abstract symmetric encryption schemes (`SymmEncScheme`, `SymmEncScheme.Correct`), IND-CPA, IND-CCA, LOR-CPA, and LOR-CCA security experiments and advantages, and 1-decryption-query IND-CCA attacks on CBC (`cbcScheme`) and CTR (`ctrScheme`) achieving advantage `1`.
2. **Quasigroup Preliminaries, Latin Square Enumeration, and String Transformations (Section 2)**: quasigroup operations and left-division parastrophes (`quasigroupParastrophe`, `parastropheLatinSquare`), the explicit order-`5` non-associative example (`table1Quasigroup`), Shao–Wei inclusion–exclusion formulas (`shaoWei_latinSquare_count`, `shaoWei_latinRectangle_count`), Dénes–Keedwell lower and Brégman–Minc upper bounds (`denesKeedwell_latinSquare_lower`, `bregman_latinSquare_upper`), exact small-order counts `L(1)–L(4)`, the $\mathfrak{e}$- and $\mathfrak{d}$-transformations (`eTransform`, `dTransform`), and their mutual inversion and permutation theorems (`dTransform_eTransform`, `eTransform_dTransform`, `eTransformTextPerm`, `dTransformTextPerm`).
3. **The SEBQ Encryption and Decryption Scheme (Section 3)**: intermediate maps $E_*$ (`sebqEncStep`) and $D_\backslash$ (`sebqDecStep`), multi-block chained encryption and decryption (`sebqEncryptWithIV`, `sebqDecryptWithIV`), 2D state-table evaluators (`sebqEncTable`, `sebqDecTable`, Algorithms 5 and 6) proved equivalent to `eTransform` and `dTransform`, the probabilistic scheme `sebqScheme`, key-space cardinality `Fintype.card (SebqKey k) = LatinSquare.squareCount (Fin (2 ^ k))`, decryption correctness (`sebqScheme_correct`), and concrete non-associative witnesses over $\mathbb{F}_2^2$ and `Fin 5`.
4. **Provable Security Analysis, Left-or-Right Reductions, and Authenticated Repair (Section 4)**:
   - *Repeated-message IND-CPA attacks*: both under adversary-chosen IV (`sebqChosenIVCpa_adv_eq_one`, achieving advantage `1` in `1` query) and under uniform random IV (`sebqRepeatedCpa_adv_eq`, with exact advantage $1 - (1 - 2^{-nk})^q \to 1$ as $q \to \infty$ in `sebqRepeatedCpa_adv_tendsto`).
   - *Non-repeated-message single-block IND-CPA security (`l = 1, n = 1`) and Note 5 counterexamples*: information-theoretic zero advantage for `(l = 1, n = 1)` (`sebq_indcpa_nonrepeated`) proved via the column-swap Latin square isotopism involution (`swapColsEquiv`), paired with 0-query counterexamples for `l ≥ 2` (`sebqMultiBlockZeroQueryCpa_adv_pos`, `sebqMultiBlockOneBitCpa_adv_eq_one`) and `n ≥ 2` (`sebqMultiIvZeroQueryCpa_adv_eq_one`).
   - *SEBQ IND-CCA2 insecurity*: $(2^k - 1)$-decryption-query attack achieving advantage `1` for single-block (`sebqIndCca_adv_eq_one`) and for general `k ≥ 1, l ≥ 1, n ≥ 1` (`sebqMultiBlockIndCcaAdv`, `sebqMultiBlockIndCca_adv_eq_one`).
   - *Left-or-Right security reductions*: generic advantage-preserving reductions `indCpaToLorCpa` and `indCcaToLorCca` (`lorCpaAdv_indCpaToLorCpa`, `lorCcaAdv_indCcaToLorCca`) with exact query bounds, yielding SEBQ LOR-CCA and LOR-CPA insecurity corollaries (`sebqLorCca_adv_eq_one`, `sebqMultiBlockLorCca_adv_eq_one`, `sebqRepeatedLorCpa_adv_eq`, `sebqRepeatedLorCpa_adv_tendsto`).
   - *Transformed scheme $\widetilde{\mathrm{SEBQ}}$ and Encrypt-then-MAC repair*: formalization of `tildeSebqScheme`, explicit IND-CCA and LOR-CCA attacks showing $\widetilde{\mathrm{SEBQ}}$ remains vulnerable without ciphertext authentication for all `k₀ : ℕ` (`tildeSebqScheme_indCca_adv_eq_one` for `l = 1` and `tildeSebqMultiBlockCca_adv_eq_one` for `l = 2`), a `0`-query IND-CPA attack on unkeyed `tildeSebqScheme` (`tildeSebq_zeroQuery_indCpa_adv_eq_one`), and an Encrypt-then-MAC repair (`repairedTildeSebqScheme`) reducing IND-CCA and LOR-CCA security to MAC unforgeability plus IND-CPA security of the inner scheme (`repairedTildeSebqScheme_indCca_bound`, `repairedTildeSebqScheme_lorCca_bound`); full IND-CCA security additionally requires an IND-CPA-secure inner scheme.
5. **Operational Complexity and Security-Level Thresholds (Section 5)**: cost-instrumented 2D table evaluators (`sebqEncTableWithOps`, `sebqDecTableWithOps`) proved to perform `l * n` quasigroup lookups and `l * (n - 1)` block XORs (`sebqEnc_exact_ops_match`, `sebqDec_exact_ops_match`), analysis of the paper's operation count formula `paperEncOps n l k = n + (l - 1) * (n + k)` and its $\mathcal{O}(nl)$ linear bounds, and rigorous 128-bit and 256-bit security thresholds (`pow128_le_latinSquare_count_mul_380`, `latinSquare_count_mul_380_lt_pow128_of_le_nine`, `pow256_le_latinSquare_count_mul_380`, `latinSquare_count_mul_380_lt_pow256_of_le_twelve`).

### Scope Boundaries

- **Empirical Statistical Benchmarks (Sections 4.2–4.3, Tables 3–9)**: The NIST Statistical Test Suite randomness experiments (Section 4.2, Tables 3–5) and bit-avalanche experiments (Section 4.3, Tables 6–9) are empirical benchmark tables rather than formal mathematical theorems and are not formalized.
- **Tabulated Small-Order Latin Square Counts (Section 2, Table 2)**: Exact counts `L(1) = 1`, `L(2) = 2`, `L(3) = 12`, and `L(4) = 576` are proved directly in Lean (`latinSquare_count_one`–`latinSquare_count_four`), whereas literature values for orders `m = 5, …, 10` are not re-tabulated; the Dénes–Keedwell lower bound and Brégman–Minc upper bound are proved in full generality for all orders `m`.
- **Axioms**: Every theorem in this formalization is proved in Lean 4 under standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

## Module Overview

| Module | Paper Section | Summary of Contents |
|:--- |:--- |:--- |
| [`SecurityGames.lean`](Papers/arxiv_2408_04490/SecurityGames.lean) | Sec. 1.2 (Algorithms 1–4, Definitions 1.1–1.2, Propositions 1.3–1.4) | Adaptive oracle programs, symmetric encryption schemes, IND-CPA/IND-CCA/LOR-CPA/LOR-CCA advantages, and 1-query IND-CCA attacks on CBC and CTR |
| [`StringTransformations.lean`](Papers/arxiv_2408_04490/StringTransformations.lean) | Sec. 2 (Eqs. (1)–(4), Tables 1–2, Definitions 2.1–2.5, Theorems 2.3 & 2.6) | Quasigroup parastrophes, order-5 example, Shao–Wei enumeration, Dénes–Keedwell & Brégman–Minc bounds, $\mathfrak{e}/\mathfrak{d}$-transformations, Note 1 counterexample & repair, and mutual inversion |
| [`SebqScheme.lean`](Papers/arxiv_2408_04490/SebqScheme.lean) | Sec. 3 (Eq. (5), Sections 3.1–3.3, Algorithms 5 & 6) | Step maps $E_*, D_\backslash$, chained encryption/decryption, 2D table evaluators and equivalence with $\mathfrak{e}/\mathfrak{d}$-transformations, probabilistic `sebqScheme`, key-space size, and concrete witnesses |
| [`SecurityAnalysis.lean`](Papers/arxiv_2408_04490/SecurityAnalysis.lean) | Sec. 4 (Theorem 4.1, Proposition 4.2) | Repeated-message IND-CPA attacks, non-repeated `(l = 1, n = 1)` IND-CPA proof + Note 5 counterexamples, and general `l ≥ 1` SEBQ IND-CCA2 attacks |
| [`LeftOrRightSecurity.lean`](Papers/arxiv_2408_04490/LeftOrRightSecurity.lean) | Sec. 4 (LOR observation) | `OracleProg.bind`/`mapQuery`, advantage-preserving `indCpaToLorCpa` and `indCcaToLorCca` reductions, and SEBQ LOR-CCA / LOR-CPA insecurity corollaries |
| [`TildeSebqSecurity.lean`](Papers/arxiv_2408_04490/TildeSebqSecurity.lean) | Sec. 4.1 (Algorithm 7, Theorem 4.3, Note 2 & repair) | Unkeyed `tildeSebqScheme` 0-query CPA break, IND-CCA/LOR-CCA attacks for all `k₀ : ℕ`, and Encrypt-then-MAC reduction to MAC unforgeability + inner IND-CPA |
| [`ComplexityAndSecurityLevel.lean`](Papers/arxiv_2408_04490/ComplexityAndSecurityLevel.lean) | Sec. 5 (Propositions 5.1–5.4) | Cost-instrumented table evaluators, $\mathcal{O}(nl)$ linear bounds, Note 3 operation-count analysis, Note 4 threshold analysis at $m = 11$, and 128-bit / 256-bit Latin-square order bounds |
| [`Umbrella.lean`](Papers/arxiv_2408_04490/Umbrella.lean) | Umbrella export | Re-exports all seven modules under `Papers.arxiv_2408_04490` |

Reusable combinatorial infrastructure for rectangular matrix permanents, Shao–Wei inclusion–exclusion formulas, reduced Latin square factorization, Dénes–Keedwell lower bounds, and Brégman–Minc upper bounds resides in [`PaperLib.Combinatorics.LatinSquare.Enumeration`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/LatinSquare/Enumeration.lean).

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build PaperLib.Combinatorics.LatinSquare.Enumeration
lake exe axioms --module Papers.arxiv_2408_04490
```
