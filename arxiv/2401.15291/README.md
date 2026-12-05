# Improved Construction of Robust Gray Codes (`arXiv:2401.15291v1`)

Lean 4 formalization of Dorsa Fathollahi and Mary Wootters, *Improved Construction of Robust Gray
Codes* (`arXiv:2401.15291v1`). Every definition, construction, lemma, observation, remark, and
theorem in the compiled paper is formalized inside `namespace Papers.arxiv_2401_15291` and proved
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s,
zero custom axioms, and local literal source discrepancies repaired and witnessed by formal
counterexamples in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Improved Construction of Robust Gray Code*
- **Author(s)**: Dorsa Fathollahi, Mary Wootters
- **Copyright**: Copyright © 2024 Dorsa Fathollahi, Mary Wootters (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.15291 (`arXiv:2401.15291v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2401_15291.lean`](Papers/arxiv_2401_15291/) | Public umbrella importing all nine modules below |
| [`BRC.lean`](Papers/arxiv_2401_15291/BRC.lean) | `codeMinDist`, Binary Reflected Code `brc`/`brcEquiv`, flip index counts, Gray-ordered base code `grayCodeword`, repaired `computeR` |
| [`Chunks.lean`](Papers/arxiv_2401_15291/Chunks.lean) | Unary code `(unaryEnc, unaryDec)`, `5`-chunk block decomposition (`blockLen`, `chunkS1`–`chunkS3`, `assemble5Chunks`), intermediate code `wWord`, interpolation `interpWord` |
| [`Construction.lean`](Papers/arxiv_2401_15291/Construction.lean) | Prefix offsets `rOffset`, `blockLengthN`, `computeR_eq_rOffset`, final code `encG`, Gray property, rate bounds, unary restriction, injectivity, chunk lemmas |
| [`Decoder.lean`](Papers/arxiv_2401_15291/Decoder.lean) | Linear encoder `encC`, tie-broken `majBit`, repaired decoder `decG`, `FullChunksCorrect`, three-case lemma `decoder_cases_of_fullChunksCorrect` |
| [`DecoderAnalysis.lean`](Papers/arxiv_2401_15291/DecoderAnalysis.lean) | Crossover locus `encG_eqOn_compl_crossoverLocus`, `decG_case12`, `decG_case3_wrongGuess_ABC`, `decG_case3_dist`, `hammingDist_encG_decG_eq_natAbs` |
| [`Probability.lean`](Papers/arxiv_2401_15291/Probability.lean) | Finite BSC & coin `PMF`s, marginal projections, `codeFailProb`, `lem_pfail`, `lem_dist_2dc`, `lem_noise_chernoff` |
| [`RunningTime.lean`](Papers/arxiv_2401_15291/RunningTime.lean) | Asymptotics `d = Θ(n)` and `d = O(log N)`, `encG`/`decG` step-count bounds (`lem:running time`), binary Reed–Muller `RM(r, m)` row weights |
| [`MainTheorem.lean`](Papers/arxiv_2401_15291/MainTheorem.lean) | Optimality `hammingDist_received_decG_le` (`lem:returncloser`) and exponential tail bounds `decG_error_tail_bound_ge` / `decG_error_tail_bound` (`thm:main`) |
| [`Counterexamples.lean`](Papers/arxiv_2401_15291/Counterexamples.lean) | Finite counterexamples on genuine code carriers witnessing the compiled discrepancies in [Formalization Notes](#formalization-notes) |

## Canonical Shared Carriers Used

- **Linear codes, generator matrices, and minimum distance**: `TauCeti.LinearCode (ZMod 2) (Fin n)`
  (`TauCeti.InformationTheory.Coding.Basic`), `TauCeti.LinearCode.IsGeneratorMatrix` and
  `TauCeti.LinearCode.basisEquivFullRankGeneratorMatrix` (`TauCeti.InformationTheory.Coding.Matrix`),
  and `Set.hammingMinDist` (`TauCeti.InformationTheory.Coding.MinimumDistance.Basic`).
- **Hamming norm and distance**: `hammingNorm` and `hammingDist`
  (`Mathlib.InformationTheory.Hamming`, imported via `TauCeti.InformationTheory.Hamming`).
- **Binary reflected Gray codes**: `List.brgc` (`PaperLib.Combinatorics.Words.GrayCode`).
- **Binary multiplicative Chernoff bound**: `ProbabilityTheory.binomial_real_ge_one_add_mul_le_exp`
  (`PaperLib.Probability.Concentration.MultiplicativeChernoff`).
- **Reed–Muller codes and bases**: `TauCeti.reedMullerCode`, `TauCeti.reedMullerCodeBasis`, and
  `TauCeti.reducedExponentsLE` (`PaperLib.InformationTheory.Coding.ReedMuller.Basic`), with
  weight lemmas from `PaperLib.InformationTheory.Coding.ReedMuller.MinimumWeight`.
- **Probability**: `PMF` (`Mathlib.Probability.ProbabilityMassFunction.Constructions`),
  `ProbabilityTheory.binomial` (`Mathlib.Probability.Distributions.Binomial`), and
  `MeasureTheory.Measure.real` (`Mathlib.MeasureTheory.Measure.Real`).

## Paper-to-Lean Correspondence (`arxiv_version.tex`)

| Paper Item (`arxiv_version.tex`) | Lean Declaration(s) | Notes |
| :--- | :--- | :--- |
| Preliminaries (`L108`) | `codeMinDist` | Repaired `min` (`Set.hammingMinDist`); `minDist_max_counterexample` refutes `max` |
| Majority `maj_ℓ` (`L113`) | `majBit`, `majBit_const` | Explicit `Bool` tie-breaking coin |
| `def:BRC` (`L117–L127`) | `brc`, `brcEquiv`, `brc_one_zero`, `brc_one_one`, `brc_succ_lt`, `brc_succ_ge` | Pure reflection without complement; refuted literal form in `Counterexamples.lean` |
| Unary code (`L129–L134`) | `unaryEnc`, `unaryDec`, `unaryDec_unaryEnc`, `hammingDist_unaryEnc_unaryDec_le` | Minimum-distance unary decoder breaking ties toward smallest `v` |
| `def:prob-fail` (`L137–L144`) | `codeFailProb` | Worst-case failure probability over `v : Fin k → ZMod 2` |
| `def:order-c` & Lemma (`L159–L178`) | `brcFlipIndex`, `grayCodeword`, `grayCodeword_zero`, `grayCodeword_succ`, `grayCodeword_bij` | `c_{ℓ+1} = c_ℓ + a_{z_ℓ}`; `grayCodeword_literal_recurrence_counterexample` refutes `a_{z_i}` |
| `def:calw` (`L182–L192`) | `blockLen`, `parityBit`, `encW`, `wWord`, `hammingDist_wWord_succ` | Includes `w_0` (`intermediateCode_omits_w0_and_N_oob`) |
| `def:calg` & `def:bar` (`L198–L222`) | `rOffset`, `blockLengthN`, `locateBlock`, `jBar`, `hVec`, `encG`, `encG_eq_pref_suff` | Uses `N = r_{2^k - 1}` (`intermediateCode_omits_w0_and_N_oob`) |
| `obs:graycode` (`L226–L229`) | `encG_isGrayCode` | `hammingDist (encG D A j) (encG D A (j + 1)) = 1` for `j + 1 < N` |
| `obs:rate` (`L230–L232`) | `encG_rate_bounds`, `encG_rate_tendsto` | Proves both finite-`N` bounds and `log_2 N / d → R / 2` |
| `obs:unary` (`L233–L240`) | `encG_add_wWord_restrict_eq_unaryEnc` | Unary restriction on `hVec D A i` (generalizes `(r_i, r_{i+1})` to `[r_i, r_{i+1})`; repairs `i < 2^k - 1`, `g_j + w_i`, and length `Δ(w_i, w_{i+1}) - 1`) |
| `lem:injective` (`L244–L264`) | `encG_injective` | Full 3-case injectivity proof |
| Chunks (`L271–L278`) | `chunkS1`, `chunkC1`, `chunkS2`, `chunkC2`, `chunkS3`, `assemble5Chunks` | Exact additive Hamming distance splitting `hammingDist_eq_sum_chunks` |
| `lemma:one-broken-chunk` (`L283–L291`) | `encG_one_broken_chunk` | At most one of the five chunks differs from both `w_i` and `w_{i+1}` |
| Full chunks (`L292–L296`) | `FullChunksCorrect` | Correctness predicate on all non-broken chunks |
| `lem:repetition-differ` (`L301–L311`) | `encG_repetition_differ` | Adjacent `s`-chunks differ when crossover lies inside `c̃_1` or `c̃_2` |
| `lem:dec-g` (`L314–L338`) | `decoder_cases_of_fullChunksCorrect` | Full three-case characterization under `FullChunksCorrect` |
| `alg:compr` & `lem:computer` (`L359–L380`) | `computeR`, `computeR_eq_sum`, `computeR_eq_rOffset` | Repaired `3 * i * D` and `(i + 2^z) / 2^(z+1)`; literal form refuted by `computeRLit_counterexample` |
| `alg:Dec` (`L384–L477`) | `decG`, `decG_lt_blockLengthN` | Repaired Case 2 (`h_{ι̂}`), Case 3 (`chunkS3Init` of length `D - 1`), and boundary guards |
| `lem:running time` & Remark (`L484–L504`) | `blockLen_isTheta_length`, `blockLen_isBigO_logN`, `majSteps_isLittleO`, `decGStepCount_isBigO`, `encGStepCount_isBigO`, `decGStepCount_unprecomputed_isBigO`, `precomputeRowWeights_le_sq`, `hammingNorm_reedMullerGenMatrix_row` | Parameterized over code family `(C m, A m)` with cost models `tDecC m`, `tEncC m`, `rowCost m` (matching `d_m = Θ(n_m)`) and binary `RM(r, m)` generator row weights `2 ^ (m - t)` |
| `lem:chunks-show-up` (`L508–L516`) | `crossoverLocus`, `encG_eqOn_compl_crossoverLocus` | `encG` agrees with decoded output off `crossoverLocus` |
| `lem:alg-case12` (`L517–L562`) | `decG_case12`, `hammingDist_encG_eq_natAbs_of_mem_block` | Assumes `r_i < j` (`j = r_i` handled by `decG_case3_dist`) |
| `claim:ABC` & `lem:alg-case3-dist` (`L563–L637`) | `decG_case3_wrongGuess_ABC`, `decG_case3_dist`, `decG_mem_block_of_not_near`, `hammingDist_encG_decG_eq_natAbs` | `decG_case3_dist` generalizes `lem:alg-case3-dist` to arbitrary `j ∈ [r_i, r_{i+1})`; `lem_alg_case3_dist_proof_counterexample` refutes intermediate `|j - ĵ| ≤ D` |
| `lem:pfail` (`L641–L667`) | `lem_pfail` | Proved unconditionally for any deterministic `decC` via codeword-pair involution |
| `lem:dist-2dc` (`L670–L683`) | `lem_dist_2dc` | Majority failure probability bounded by `codeFailProb` |
| `lem:noise-chernoff` (`L686–L691`) | `lem_noise_chernoff` | Binary noise tail bound via `binomial_real_ge_one_add_mul_le_exp` |
| `lem:returncloser` (`L693–L756`) | `hammingDist_received_decG_le`, `hammingDist_add_noise_decG_le` | Optimality of `decG` under `FullChunksCorrect` across all three cases |
| `thm:main` (`L757–L809`) | `decG_error_tail_bound_ge`, `decG_error_tail_bound` | Repaired `+α = (1 - 2p)^2 / (4p + 2)` (`thm_main_literal_alpha_counterexample` refutes `-α`) |

## Verification

- All modules build cleanly with zero `sorry`s and pass `lake exe runLinter`, `lake exe module-system`,
  and `lake exe axioms --module 'Papers.arxiv_2401_15291'` using only standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All references below are to the compiled source `arxiv_version.tex`
(`arXiv:2401.15291v1`). Every discrepancy listed here is a local notational, indexing, sign, or
boundary issue (repairable while preserving the paper's intended algorithms, proofs, and main
theorem). Each substantive literal misstatement is witnessed by a compiling counterexample theorem
under standard Lean axioms on genuine `TauCeti.LinearCode` / matrix carriers in
`Papers/arxiv_2401_15291/Counterexamples.lean` (`namespace Papers.arxiv_2401_15291`).

---

### 1. Minimum Distance Formula (`arxiv_version.tex:108`, Section 2)

- **Compiled text**: Defines the minimum distance of $\mathcal{C} \subseteq \mathbb{F}_2^n$ as
  $D(\mathcal{C}) := \max_{c \neq c' \in C} \Delta(c, c')$ (`L108`).
- **Issue**: Uses $\max$ instead of $\min$ (diameter rather than minimum distance).
- **Counterexample**: `Papers.arxiv_2401_15291.minDist_max_counterexample` exhibits the
  $[3,2]$ linear code generated by $A = \begin{pmatrix} 1 & 0 & 0 \\ 0 & 1 & 1 \end{pmatrix}$ over
  $\mathbb{F}_2$, which has true minimum distance $D(\mathcal{C}) = 1$ while distinct codewords
  $000$ and $111$ are at Hamming distance $3$ ($\max_{c \neq c'} \Delta(c, c') = 3 \neq 1$).
- **Repair**: `codeMinDist C` uses `Set.hammingMinDist (C : Set (Fin n → ZMod 2))` (`BRC.lean`).

### 2. Binary Reflected Code Recursion (`def:BRC`, `arxiv_version.tex:124`, Section 2)

- **Compiled text**: For $k > 1$ and $i \ge 2^{k-1}$, writes
  $\mathcal{R}_k(i) = 1 \circ \overline{R}_{k-1}(2^k - i)$ (`L124`).
- **Issue**:
  1. At $i = 2^{k-1}$, $2^k - i = 2^{k-1}$ lies outside the domain $\{0, \ldots, 2^{k-1}-1\}$ of
     $\mathcal{R}_{k-1}$.
  2. Even with the intended reflected index $2^k - 1 - i$, applying bitwise complement
     $\overline{R}_{k-1}$ causes $\mathcal{R}_k(2^{k-1} - 1) = 0 \circ R_{k-1}(2^{k-1}-1)$ and
     $\mathcal{R}_k(2^{k-1}) = 1 \circ \overline{R}_{k-1}(2^{k-1}-1)$ to differ in all $k$ bits
     rather than only the leading bit.
- **Counterexamples**: `Papers.arxiv_2401_15291.brc_literal_index_out_of_bounds` (at $k = 2,
  i = 2$) and `Papers.arxiv_2401_15291.brc_literal_complement_not_gray` (at $k = 2$, transition
  $1 \to 2$ has Hamming distance $2 \neq 1$).
- **Repair**: `brc k` (`BRC.lean`) reflects without bitwise complement (`1 ∘ R_{k-1}(2^k - 1 - i)`
  with LSB at coordinate `0`), matching `List.brgc` and `grayCodeword` (`L176`).

### 3. Codeword Ordering Recurrence Index (`def:order-c`, `arxiv_version.tex:161–164`, Section 3.1)

- **Compiled text**: Defines $z_i$ by $\mathcal{R}_k(i)[z_i] \neq \mathcal{R}_k(i+1)[z_i]$ (`L161`)
  and writes $c_i = c_{i-1} + a_{z_i}$ for $i \in \{1, \ldots, 2^k - 1\}$ (`L163`), while the
  subsequent proof (`L176`) evaluates $c_i = \mathcal{R}_k(i)^T A_{\mathcal{C}}$.
- **Issue**: Off-by-one index on $z_i$: moving from $c_{i-1}$ to $c_i$ flips coordinate $z_{i-1}$
  (where $\mathcal{R}_k(i-1)$ and $\mathcal{R}_k(i)$ differ), not $z_i$.
- **Counterexample**: `Papers.arxiv_2401_15291.grayCodeword_literal_recurrence_counterexample`
  shows for $k = n = 2$, $A = I_2$ that $c_0 + a_{z_1} = (0, 1) \neq (1, 0) = \mathcal{R}_2(1)^T A$.
- **Repair**: `grayCodeword_succ` proves $c_{\ell + 1} = c_\ell + a_{z_\ell}$ (`BRC.lean`).

### 4. Intermediate Code `W` Omission of `w_0` and Out-of-Bounds `N = r_{2^k}` (`def:calw` `arxiv_version.tex:191`, `def:calg` `L200`, Section 3.2–3.3)

- **Compiled text**: `def:calw` (`L191`) writes $\mathcal{W} = \{w_i : i \in \{1, \ldots, 2^k - 1\}\}$
  (omitting $w_0$) immediately before ordering $(w_0, \ldots, w_{2^k - 1})$. `def:calg` (`L200`)
  writes $i \in [2^k]$ and $N = r_{2^k}$ (which sums $\Delta(w_{2^k - 1}, w_{2^k})$), while
  `def:bar` (`L221`), `lem:alg-case12` (`L518`), and `lem:alg-case3-dist` (`L565`) partition
  $\{0, \ldots, N - 1\}$ over $i \in \{0, \ldots, 2^k - 2\}$ with $N = r_{2^k - 1}$. Also
  `obs:graycode` (`L228`) writes $j \in \{0, \ldots, N - 1\}$ for $\Delta(g_j, g_{j+1}) = 1$
  instead of $j \in \{0, \ldots, N - 2\}$.
- **Counterexample**: `Papers.arxiv_2401_15291.intermediateCode_omits_w0_and_N_oob` witnesses
  that for $k = n = 1, A = [[1]]$, $w_0 \notin \{w_i : 1 \le i \le 2^1 - 1\}$ and $2^k \notin
  \{0, \ldots, 2^k - 1\}$.
- **Repair**: `blockLengthN D A := rOffset D A (2 ^ k - 1)` (`Construction.lean`), with
  `encG_isGrayCode` over $j + 1 < N$.

### 5. Offset Algorithm `compute-r` (`alg:compr`, `arxiv_version.tex:365`, `lem:computer` `L379`, Section 4.1)

- **Compiled text**: Accumulates $\hat{r}_i \gets \hat{r}_i + 2 \lfloor \frac{\max(i - 2^z, 0)}{2^{z+1}} \rfloor \cdot \|a_z\| + 3 D(\mathcal{C})$ inside the $z \in \{0, \ldots, k - 1\}$ loop (`L365`, and repeated in `L379`).
- **Issue**:
  1. Adding $+ 3 D(\mathcal{C})$ inside the $z$-loop produces $3 k D(\mathcal{C})$ instead of
     $3 i D(\mathcal{C})$.
  2. $\lfloor \max(i - 2^z, 0) / 2^{z+1} \rfloor$ omits the first flip of coordinate $z$ at step
     $\ell = 2^z - 1 < i$ (for instance at $i = 1, z = 0$, coordinate $0$ flips once on $0 \to 1$,
     but $\max(1 - 1, 0) = 0$ gives $0$).
- **Counterexample**: `Papers.arxiv_2401_15291.computeRLit_counterexample` shows that for
  $k = n = 2$, $A = I_2$, $D = 1$, $i = 1$, literal `computeRLit 1 A 1 = 6 ≠ 5 = rOffset 1 A 1`.
- **Repair**: `computeR D A i := 3 * i * D + ∑ z : Fin k, 2 * ((i + 2 ^ z.val) / 2 ^ (z.val + 1)) * ‖A.row z‖`, proved equal to `rOffset D A i` in `computeR_eq_rOffset` (`Construction.lean`).

### 6. Case 2 Crossover Index in `alg:Dec` (`arxiv_version.tex:443`, Section 4.1)

- **Compiled text**: Case 2 sets $\hat{\iota} = \mathcal{R}_k^{-1}(\hat{v}_2)$ (estimating $i$) and
  defines $H' = \{\ell \in h_{\hat{\iota} - 1} : \ell < n + 2 D(\mathcal{C})\}$ (`L443`).
- **Issue**: Uses $h_{\hat{\iota} - 1}$ instead of $h_{\hat{\iota}}$ (which disagrees with the
  comment on `L444`: "indices that appear in $h_i$").
- **Counterexample**: `Papers.arxiv_2401_15291.decGCase2Lit_counterexample` constructs a
  $[3, 2]$ code with $D = 2$, $j = r_1 + 3 = 13$, noiseless received word $x = g_{13}$, and
  all full chunks decoded correctly in Case 2, where literal `decGCase2Lit` outputs
  $r_1 + 2 = 12 \neq 13$ while repaired `decG` outputs `13`.
- **Repair**: Case 2 in `decG` (`Decoder.lean`) uses `hVecCase2 D A ihat`.

### 7. Case 3 `s_3` Slice and Boundary Indices in `alg:Dec` (`arxiv_version.tex:454,464,466,468`, Section 4.1)

- **Compiled text**: Case 3 computes $u_2 = \mathrm{Dec}_{\mathcal{U}}(x[> 2 D(\mathcal{C}) + 2 n] + \overline{b}_1^{D(\mathcal{C})})$ (`L464`), unguarded $\hat{\iota} - 1$ (`L454,468`), and both $\hat{j}_1 = u_1 + \texttt{compute-r}(\hat{\iota})$ (`L466`) and $\hat{j}_2$ without guarding $\hat{\iota} = 0$ or $\hat{\iota} = 2^k - 1$ (and writes $\min$ instead of $\mathrm{argmin}$ at `L472`).
- **Issue**:
  1. The slice $x[> 2D + 2n]$ is the last $D - 1$ bits of $s_3(x)$ (indices $2D + 2n + 1$ through
     $3D + 2n - 1$, omitting $2D + 2n$ and including the final bit $d - 1$), whereas $h_i$ omits the
     final differing coordinate $d - 1$ (`L216`) and includes $2D + 2n$ through $3D + 2n - 2$ (as
     used in `lem:alg-case3-dist` proof `L623`, $u_2 < D(\mathcal{C})$).
  2. When $\hat{\iota} = 0$, $j \in [r_0, r_1)$ cannot come from a preceding block $[r_{-1}, r_0)$
     and $\hat{\iota} - 1$ underflows; when $\hat{\iota} = 2^k - 1$, $\hat{j}_1 \ge r_{2^k - 1} = N$
     lies outside $\{0, \ldots, N - 1\}$.
- **Counterexamples**:
  - `Papers.arxiv_2401_15291.decGCase3Lit_counterexample` ($k = 1, n = 2, D = 2, j = 9$,
    noiseless $x = g_9$): `FullChunksCorrect` holds, `u2_lit = 0`, and `decGCase3Lit` outputs
    `8 ≠ 9` (strictly farther from `x` than `g_9`), whereas repaired `decG` outputs `9`.
  - `Papers.arxiv_2401_15291.decGCase3_unguarded_boundaries_counterexample` witnesses both
    unguarded boundary branches at $j = 0$ ($\hat{\iota} = 0$, $\hat{j}_2 = 5 \neq 0$) and $j = 9$
    ($\hat{\iota} = 2^1 - 1$, $\hat{j}_1 \ge N = 10$).
- **Repair**: `decG` (`Decoder.lean`) uses `chunkS3Init` (`x[2D + 2n : 3D + 2n - 1]`) and explicit
  boundary guards `if ihat = 0 then jhat1 else if ihat = 2 ^ k - 1 then jhat2 else ...`.

### 8. Proof Bound in `lem:alg-case3-dist` (`arxiv_version.tex:604,626`, Section 4.2)

- **Compiled text**: In the proof of `lem:alg-case3-dist`, Claim `claim:ABC` part C (`L604`)
  contains the typo $r - D(\mathcal{C})$ for $r_i - D(\mathcal{C})$, and `L626` claims
  $|j - \hat{j}| \le D(\mathcal{C})$ from $j < r_i + D(\mathcal{C})$ (`B`) and $\hat{j} \ge r_i -
  D(\mathcal{C})$ (`C`).
- **Issue**: Combining $j < r_i + D(\mathcal{C})$ and $\hat{j} \ge r_i - D(\mathcal{C})$ gives
  $|j - \hat{j}| < 2 D(\mathcal{C})$ (matching the lemma statement `L568`, $|j - \hat{j}| \le
  2 D(\mathcal{C})$), not $|j - \hat{j}| \le D(\mathcal{C})$.
- **Counterexample**: `Papers.arxiv_2401_15291.lem_alg_case3_dist_proof_counterexample`
  constructs a $[9, 2]$ code with $D = 6$, $j = r_1 + 5$, and a received word $x$ satisfying
  `FullChunksCorrect` where `decG` outputs $\hat{j} = r_1 - 4$, so $|j - \hat{j}| = 9 > 6 = D$.
- **Repair**: `decG_case3_dist` (`DecoderAnalysis.lean`) deduces $|j - \hat{j}| \le 2 D(\mathcal{C})$
  directly from `decG_case3_wrongGuess_ABC`.

### 9. Sign of Decay Constant `α` in `thm:main` (`arxiv_version.tex:763`, Section 4.2)

- **Compiled text**: `thm:main` (`L763`) defines $\alpha = -\frac{(1 - 2p)^2}{4p + 2}$ and
  $\gamma = \frac{2}{1 - \exp(-\alpha)}$.
- **Issue**: The negative sign reverses the positive exponent $\alpha = \frac{(1 - 2p)^2}{4p + 2}$
  from `lem:noise-chernoff` (`L689`) and `L783`. With $\alpha < 0$, we have $\gamma < 0$ and
  $\gamma \exp(-\alpha t) + 5 \pfail(\mathcal{C}) \to -\infty$ as $t \to \infty$, making the stated
  upper bound on a probability strictly negative for sufficiently large $t$.
- **Counterexample**: `Papers.arxiv_2401_15291.thm_main_literal_alpha_counterexample` proves
  that for any $p \in (0, 1/2)$ and $\pfail \ge 0$, the literal $\alpha_{\mathrm{lit}} < 0$,
  $\gamma_{\mathrm{lit}} < 0$, and there exists $t : \mathbb{N}$ with
  $\gamma_{\mathrm{lit}} \exp(-\alpha_{\mathrm{lit}} t) + 5 \pfail < 0$.
- **Repair**: `decG_error_tail_bound_ge` and `decG_error_tail_bound` (`MainTheorem.lean`) use the
  intended positive $\alpha = (1 - 2p)^2 / (4p + 2)$.

### 10. Minor Formalization & Indexing Notes

- **Introduction rate expression (`arxiv_version.tex:70`, Section 1)**: Writes rate
  $\frac{d}{\log N}$ instead of $\frac{\log_2 N}{d}$ (matching `obs:rate`, `L231`).
- **Indexing typos in `obs:unary` (`arxiv_version.tex:234–236`, Section 3.3)**: Writes
  $i \in \{0, \ldots, 2^k - 1\}$ (out of range at $2^k - 1$),
  $\mathcal{U} \subset \mathbb{F}_2^{\Delta(w_i, w_{i+1})}$ (vs. length $\Delta(w_i, w_{i+1}) - 1$ of
  $h_i$ at `L216`), and $(g_i + w_i)$ for $(g_j + w_i)$; `encG_add_wWord_restrict_eq_unaryEnc`
  (`Construction.lean`) uses $i + 1 < 2^k$, `encG D A j + wWord D A i`, and length
  `(hVec D A i).length` for all $j \in [r_i, r_{i+1})$.
- **Generator matrix row range (`lem:running time`, `arxiv_version.tex:487`)**: Reads
  $z \in \{0, \ldots, 2^k - 1\}$ instead of $z \in \{0, \ldots, k - 1\}$ (`L160`, `L364`).
- **Block lower boundary in `lem:alg-case12` (`arxiv_version.tex:518`)**: States $j \in [r_i,
  r_{i+1})$, whereas $h_{i, \bar{j}}$ requires $\bar{j} \ge 1$ ($r_i < j$); `decG_case12` assumes
  $r_i < j$ while $j = r_i$ is handled by `decG_case3_dist`.
- **Noise length in `lem:chunks-show-up` (`arxiv_version.tex:509`)**: Writes $\eta \sim \ber(p)^n$
  for a vector in $\mathbb{F}_2^d$; `encG_eqOn_compl_crossoverLocus` uses length `blockLen n D`.
- **Deterministic vs. randomized MLD in `lem:pfail` (`arxiv_version.tex:641–667`)**: `def:prob-fail`
  takes a deterministic decoder $\dec{\calc} : \mathbb{F}_2^n \to \mathbb{F}_2^k$, whereas the
  proof sketch appeals to a randomized MLD tie-breaker. `lem_pfail` (`Probability.lean`) proves the
  inequality directly for every deterministic $\dec{\calc}$ by pairing $\eta \leftrightarrow \eta + c_0$
  along a minimum-weight nonzero codeword $c_0 \in \mathcal{C}$ and averaging over the codeword pair
  $(0, v_0)$.
