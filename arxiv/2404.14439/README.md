# Type B Set Partitions, an Analogue of Restricted Growth Functions (`arXiv:2404.14439v1`)

Formalization in Lean 4 of Amrita Acharyya, *"Type B Set partitions, an analogue of restricted growth functions"* (`arXiv:2404.14439v1`, `main.tex`, 676 compiled lines).

## Formalization Notes

All notes below refer strictly to the compiled text of Amrita Acharyya, *"Type B Set partitions, an analogue of restricted growth functions"* (`arXiv:2404.14439v1`, `main.tex`). Each item cites the exact source location, provides a compiling Lean 4 counterexample satisfying all standing assumptions of the paper, and states the sharp amended theorem or definition proved under standard Lean axioms.

### 1. Generating functions for $lob_{B'}$ (Section 2, Corollary 17, lines 350--357)

- **Source statement**: Corollary 17 states:
  1. $\sum_{\pi \in S_B(\langle n \rangle, k)} q^{lob_{B'}(\pi)} = S_B[n, k]\, q^k$;
  2. $\sum_{\pi \in S_B^o(\langle n \rangle, k)} q^{lob_{B'}(\pi)} = S_B[n, k]$ (comparing $S_B^o(\langle n \rangle, k)$ and $Z_k$ from Lemma 16, lines 328--347);
  3. $\sum_{\pi \in S_B^o(\langle n \rangle, 1)} q^{lob_{B'}(\pi)} = S_B[n, 1]\, q + S_B[n, 1]$.
- **Note**: Because $lob_{B'}(\rho) = k$ is constant on $S_B(\langle n \rangle, k)$ and $lob_{B'}(\pi) = 0$ on $Z_k$, all three sums are governed by the classical (non-$q$) type B Stirling numbers $S_B(n, k)$ and $S_B(n, 1)$ rather than the $q$-Stirling numbers $S_B[n, k]$ and $S_B[n, 1]$. Moreover, the second equation on line 354 holds over $Z_k = \{\pi \in S_B^o(\langle n \rangle, k) \mid lob_{B'}(\pi) = 0\}$ rather than all of $S_B^o(\langle n \rangle, k)$.
- **Compiling counterexamples (`Papers/arxiv_2404_14439/TypeBGenerating.lean`)**:
  - `standard_sum_pow_lobB'_ne_qStirling_witness`: at $(n, k, q) = (2, 1, 2)$, the LHS equals $8$ whereas $S_B[2, 1]\, q = (2 + q + q^2) q = 16$.
  - `ordered_sum_pow_lobB'_ne_qStirling_witness` and `ordered_sum_pow_lobB'_ne_stirling_witness`: at $(n, k, q) = (1, 1, 2)$, the full ordered sum over $S_B^o(\langle 1 \rangle, 1)$ equals $3 \ne 1 = S_B[1, 1] = S_B(1, 1)$.
  - `zeroLobB'_sum_pow_ne_qStirling_witness`: even restricted to $Z_1$, at $(n, k, q) = (2, 1, 2)$ the LHS equals $4 \ne 8 = S_B[2, 1]$.
  - `ordered_sum_pow_lobB'_one_ne_qStirling_witness`: at $(n, q) = (2, 2)$, the LHS equals $12 \ne 24 = S_B[2, 1] q + S_B[2, 1]$.
- **Amended theorems**: `StandardSignedPartition.sum_pow_lobB'` ($S_B(n, k)\, q^k$), `OrderedSignedPartition.sum_zeroLobB'_pow` ($\sum_{\pi \in Z_k} q^{lob_{B'}(\pi)} = S_B(n, k)$), and `OrderedSignedPartition.sum_pow_lobB'_one` ($S_B(n, 1)\, q + S_B(n, 1)$).

### 2. Pointwise standard-complement $rcb_B$ conjecture (Section 2, Conjecture 20, lines 375--376)

- **Source statement**: For $f(\pi) = \mathrm{std}(\pi^c)$ on $S_B(\langle n \rangle, k)$, the first sentence of Conjecture 20 asserts $rcb_B(f(\pi)) = ros_B(\pi) + k(k - 1)$ for all $\pi \in S_B(\langle n \rangle, k)$.
- **Note**: Standardizing $\pi^c$ can swap odd/even blocks within a pair, changing positive counts relative to $ros_B(\pi)$.
- **Compiling counterexample (`Papers/arxiv_2404_14439/TypeBGenerating.lean`)**: `not_rcbStandardComplementPointwiseConjecture` exhibits $\rho = 0 / \bar{1}\bar{2}3 / 12\bar{3} \in S_B(\langle 3 \rangle, 1)$ (`cexPartition`), for which $f(\rho) = 0 / \bar{1}23 / 1\bar{2}\bar{3}$ (`cexComplement`) has $rcb_B(f(\rho)) = 2 \ne 1 + 0 = ros_B(\rho) + 1(1 - 1)$. (The companion generating-function claim `RcbStandardComplementGFConjecture` remains open.)

### 3. Initial bound $i \ge 1$ in the SRGF definition (Section 3, Definition 21, line 398)

- **Source statement**: Condition (3) in Definition 21 (Signed Restricted Growth Function) writes "$|a_{i+1}| \le 1 + \max\{|a_0|, |a_1|, \dots, |a_i|\}$ for $i \ge 1$".
- **Note**: Restricting to $i \ge 1$ (under 1-indexed notation $a_0 a_1 a_1^* \cdots a_n a_n^*$) leaves $|a_1|$ unbounded, allowing words whose associated ordered signed partitions fail standard form ($m_2 < m_4 < \cdots$).
- **Compiling counterexample (`Papers/arxiv_2404_14439/SignedRestrictedGrowth.lean`)**: `literalSRGFCounterexample` (`![0, -2, 2, -1, 1]`) satisfies `IsLiteralSRGF` (`literalSRGFCounterexample_isLiteralSRGF`), fails the repaired predicate `IsSRGF` (`literalSRGFCounterexample_not_isSRGF`), corresponds to the non-standard partition `0 / -2 / 2 / -1 / 1` with $m_2 = 2 > 1 = m_4$ (`literalSRGFCounterexamplePartition_not_isStandard`), and does not lie in the image of `toSRGF` (`literalSRGFCounterexample_not_mem_range_toSRGF`).
- **Amended definition**: `SignedRestrictedGrowthWord.IsSRGF` applies the prefix growth bound from the start ($i \ge 0$ in 0-indexed `Fin n`), yielding the bijection `equivSignedRestrictedGrowthWordBlock`.

### 4. SRGF major index pair indexing at `00` pairs (Section 3, Definition 26, lines 486--492; Theorem 28, lines 499--501)

- **Source statement**: Definition 26 defines $\mathrm{maj}(w) = \sum_{lb_i(w) > 0} t_i$ over individual sequence entries $i$, with $t_i = 1, t_{i+1} = 0$ when $a_i = a_{i+1} = 0$, $t_i = 2j$ when $a_i = j, a_{i+1} = \bar{j}$, and $t_i = 2j + 1$ when $a_i = \bar{j}, a_{i+1} = j$.
- **Note**: Under `lbBVec`, a pair $\bar{j}j$ stores its nonzero $lb_B$ value on the *second* (positive) coordinate $j$ and puts $0$ on $\bar{j}$, while a `00` pair stores its positive count on both coordinates. Summing at individual indices $i$ where $a_i$ is the left letter of a pair misses the active $\bar{j}j$ coordinate, while summing literally over positions `i : Fin (2 * n + 1)` with `a_i a_{i+1}` gives $t_i = 0$ at $i = 2r + 2$ whenever `0 < w.val (2r + 2)`.
- **Compiling counterexample (`Papers/arxiv_2404_14439/SRGFVectors.lean`)**: `benchmarkPartition8_majSRGFLiteral_ne` shows that on the paper's benchmark `benchmarkPartition8` (Example 25), the literal positionwise sum `majSRGFLiteral` evaluates to $3 \ne 10 = \mathrm{maj}(\pi)$.
- **Amended definition and theorem**: `majSRGF` indexes by signed pair `r : Fin n` (taking `1` for `00`, `2j` for `j\bar{j}`, and `2j + 1` for $\bar{j}j$ whenever the pair's active $lb_B$ entry is positive), and `majSRGF_toSRGF` proves Theorem 28 ($\mathrm{maj}(f(\rho)) = \mathrm{maj}(\rho) = 10$ on `benchmarkPartition8`, matching Example 27).

### 5. `rcb_B` vector example $0080608700402000210$ (Section 3, Example 33, lines 538--539)

- **Source statement**: Example 33 writes $\pi = 0\bar{1}13\bar{3}8\bar{8}/\bar{2}4/2\bar{4}/\bar{5}/5/\bar{6}\bar{8}/68/\bar{7}9/7\bar{9}$ and displays its $rcb_B$ vector as $0080608700402000210$.
- **Note**: First, $8$ and $\bar{8}$ are listed in $S_0$ as well as in $S_5, S_6$ (for $\langle 9 \rangle$ with length-19 vector, $S_0 = 0\bar{1}13\bar{3}$). Second, by rule (2) of Definition 32 (line 532: *"each $0$ contributes $m$"*), both coordinates of a `00` pair contribute equally; for pairs `±1` and `±3` in $S_0$, each coordinate contributes $4$ (giving `4, 4`) rather than `(0, 8)`.
- **Compiling verification (`Papers/arxiv_2404_14439/SRGFVectors.lean`)**: `benchmarkPartition9_rcbB` computes the exact vector `![0, 4, 4, 0, 6, 4, 4, 7, 0, 0, 4, 0, 2, 0, 0, 0, 2, 1, 0]` summing to `38`, and `benchmarkPartition9_rcbB_paperVec_ne` confirms it differs from `![0, 0, 8, 0, 6, 0, 8, 7, 0, 0, 4, 0, 2, 0, 0, 0, 2, 1, 0]` at index `1`.

### 6. `rcs_B` SRGF vector definition (Section 3, Definition 40, lines 580--587)

- **Source statement**: Definition 40 sets $rcs_B(a_l) = 0$ on $0$, counts $2(l - m)$ on repeated $\bar{j}j$ and $1 + 2(l - m)$ on $j\bar{j}$ using pairs strictly to the *left* of $\bar{j}j$ with $i < j$ ($l$) minus those with $i > j$ ($m$).
- **Note**: Using $l - m$ on left neighbors omits `00` pair contributions, can become negative, and fails to track whether an earlier block $i$ actually closes strictly before the current coordinate ($i \in \mathrm{leftPosSet} \setminus \mathrm{rightPosSet}$ with $i > j$).
- **Compiling counterexamples (`Papers/arxiv_2404_14439/SRGFVectors.lean`)**: `rcsLiteralCounterexample_ne` shows that on $02\bar{2}/\bar{1}/1 \in S_B(\langle 2 \rangle, 1)$, `rcsBLiteral` evaluates to $0 \ne 2 = rcs_B(\pi)$; `examplePartition1_rcsBVecLiteral_ne` shows that at position `13` of `examplePartition1`, `rcsBVecLiteral` equals $-3 \ne 5$.
- **Amended definition and theorem**: `rcsBVec` evaluates counts over `leftPosSet w r \ rightPosSet w r` filtered by `(w.pairVal r).natAbs < ·`, and `rcsB_toSRGF` proves `rcsB (toSRGF ρ).val = ρ.rcsB` universally (matching the paper's benchmark `000000000100250` in `examplePartition1_rcsB`).

### 7. `lcs_B` SRGF vector rule at $\bar{1}1$ (Section 3, Definition 42, lines 591--599)

- **Source statement**: Rule (1) of Definition 42 states that *"If we have repeated occurrence of $\bar{1}1$, the right most $1$ contributes $1$ provided there is no $\bar{1}$ to its right, otherwise that $1$ contributes $0$."*
- **Note**: The rightmost $1$ of $\bar{1}1$ contributes $1$ even when $\bar{1}1$ occurs only once (when there is no later $1$ or $\bar{1}$, i.e. $1 \notin \mathrm{rightPosSet}$).
- **Compiling counterexample (`Papers/arxiv_2404_14439/SRGFVectors.lean`)**: `lcsLiteralCounterexample_ne` shows that on $0/\bar{1}/1 \in S_B(\langle 1 \rangle, 1)$, `lcsBLiteral` gives $0 \ne 1 = lcs_B(\pi)$.
- **Amended definition and theorem**: `lcsBVec` awards $1$ at any $\bar{j}j$ ($j \ge 1$) with $j \notin \mathrm{rightPosSet}$, and `lcsB_toSRGF` proves `lcsB (toSRGF ρ).val = ρ.lcsB` universally.

### 8. Matrix bijection $h$ column indexing and $9 \times 17$ example (Section 3, lines 603--608 and 615--627; cf. Definition 31 and Theorem 44)

- **Source statement**: Lines 606--607 write $m_{1,j} = \bar{1}, m_{1,j+1} = 1$ for $\bar{j}, j \in S_0$ ($j \in \{1, \dots, 2n + 1\}$) and $m_{ij} = \bar{1}$ if $\bar{j} \in S_{i-1}$, $m_{ij} = 1$ if $j \in S_{i-1}$. Lines 617--627 display a $9 \times 17$ matrix for $\pi = 0\bar{1}13\bar{3}/\bar{2}4/2\bar{4}/\bar{5}/5/\bar{6}\bar{8}/68/\bar{7}/7$.
- **Note**: Lines 606--607 conflate the element $j \in \{1, \dots, n\}$ with its pair of columns `(2r + 1, 2r + 2)` (under 0-indexing for $r = j - 1$). In the displayed $9 \times 17$ matrix (lines 617--627), row 2 (`S_1`) places $+4$ in column `8` (0-indexed), while row 3 (`S_2`) shifts $-4$ right to column `9`, leaving column `7` completely zero, shifting `±5, ±6, ±7` right by 1, and creating a collision in column `15` containing both `-1` (`-8` in row 6) and `1` (`+7` in row 9), contradicting condition (3) of $RR(\langle n \rangle, k)$ (Definition 31, line 520: one nonzero entry per column).
- **Amended construction and verification (`Papers/arxiv_2404_14439/TypeBReducedMatrix.lean`)**: `toReducedMatrix` maps $0 \mapsto 0$, $-(r + 1) \mapsto 2r + 1$, and $+(r + 1) \mapsto 2r + 2$; `toReducedMatrix_examplePartition615_entries` verifies the corrected column positions `(1, 8) = 1`, `(2, 7) = -1`, `(7, 13) = -1`, `(8, 14) = 1`, `(5, 15) = -1`, and `(6, 16) = 1`, while `toReducedMatrix_examplePartition615_maj` proves Theorem 44 on this benchmark ($\mathrm{maj}(h(\pi)) = 10$).

### 9. Dual descent condition $s > m_{i-1}$ vs $s \ge m_{i-1}$ (Section 3, Definition 45 and Theorem 46, lines 631--641)

- **Source statement**: Definition 45 defines $a_i$ in $\widehat{\mathrm{Des}\,\pi} = \{2^{a_2} 3^{a_3} \cdots (2k + 1)^{a_{2k+1}}\}$ as the number of $s \in S_i$ with strict inequality $s > m_{i-1}$, and Theorem 46 states $\widehat{S_B}[n, k] = q^{2k} \widehat{S_B}[n - 1, k - 1] + [2k + 1] \widehat{S_B}[n - 1, k]$.
- **Note**: With strict inequality $s > m_{i-1}$, the minimum element $m_{2\ell} \in S_{2\ell}$ fails $m_{2\ell} > m_{2\ell - 1} = m_{2\ell}$, so inserting a top singleton pair $\{-(n + 1)\}, \{n + 1\}$ contributes $0$ rather than $2k$ to $\widehat{\mathrm{maj}_B}$.
- **Compiling counterexample (`Papers/arxiv_2404_14439/TypeBReducedMatrix.lean`)**: `dualMajLiteral_recurrence_counterexample` proves that at $(n, k, q) = (1, 1, 2)$, the strict-inequality generating function evaluates to $1$ on $S_B(\langle 1 \rangle, 1) = \{0/\bar{1}/1\}$, whereas $q^{2 \cdot 1} \widehat{S_B}^{\mathrm{lit}}[0, 0] + [3]_q \widehat{S_B}^{\mathrm{lit}}[0, 1] = 4 \ne 1$.
- **Amended definition and theorems**: `StandardSignedPartition.dualDescentCount` uses $s \ge m_i$ (0-indexed block $S_{i+1}$ and $m_i$), giving the recurrence `dualMajGF_succ_succ` and closed form `dualMajGF_eq` ($\widehat{S_B}[n, k] = q^{k(k+1)} S_B[n, k]$).

## Source & Attribution

- **Title**: *Type B Set partitions, an analogue of restricted growth functions*
- **Author(s)**: Amrita Acharyya
- **Copyright**: Copyright © 2024 Amrita Acharyya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.14439 (`arXiv:2404.14439v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizations in `Papers.arxiv_2404_14439` and its supporting library module `PaperLib.Combinatorics.TypeBStirling.QStirling` are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no extra axioms or megatheorems.

- **Formalized theorems & benchmarks**: Every compiled definition, bijection, symmetry, generating function, matrix correspondence, dual major-index recurrence, and numerical/partition benchmark across the Preliminary section, Section 2, and Section 3 of `arXiv:2404.14439v1` is formalized and proved in `Papers/arxiv_2404_14439/`.
- **Amended statements & counterexamples**: Nine printed formula/statement discrepancies in `arXiv:2404.14439v1` (Corollary 17 for $lob_{B'}$, the pointwise part of Conjecture 20 at $n = 3, k = 1$, the lower index bound $i \ge 1$ in Definition 21, the flat-index `majSRGF` formula in Definition 26, the $00$-pair entries and duplicate $8\bar{8}$ in Example 33, the literal `rcsB` and `lcsB` SRGF vector rules in Definitions 40 and 42, the column-indexing and $9 \times 17$ matrix shift/collision in $h$, and the strict $s > m_{i-1}$ dual descent condition in Definition 45 / Theorem 46) are documented with compiling Lean disproofs and sharp amended theorems in `## Formalization Notes`.
- **Open conjectures & questions**: The second part of Conjecture 20 — the standard-partition generating-function identity $\sum_{\rho \in S_B(\langle n \rangle, k)} X^{rcb_B(\rho)} = X^{k(k-1)} S_B[n, k]$ — is stated faithfully as the proposition `RcbStandardComplementGFConjecture` (together with semiring specializations `rcbStandardComplementGFConjecture_spec` and `rcbStandardComplementGFConjecture_iff_forall_commSemiring`), as its proof remains open in the paper. The open research questions posed in Section 3 (lines 415--419 and 642--646) are non-claim discussion prompts.

## Module Architecture

Root export module: [`Papers/arxiv_2404_14439.lean`](Papers/arxiv_2404_14439/) (`Papers.arxiv_2404_14439`), built atop Mathlib, `PaperLib.RingTheory.HabiroRing.QAnalogue`, `PaperLib.Combinatorics.Enumerative.QStirling`, `PaperLib.Combinatorics.TypeBStirling.Basic`, and `PaperLib.Combinatorics.TypeBStirling.QStirling`.

| Module | Mathematical Content |
|:--- |:--- |
| [`RestrictedGrowth.lean`](Papers/arxiv_2404_14439/RestrictedGrowth.lean) | Type A restricted growth functions ($R_n$, $R_{n,k}$), Wachs--White statistics ($lb, ls, rb, rs$), ordered/standard set partitions ($O\Pi_{n,k}$, $\Pi_{n,k}$), bijections $\Pi_{n,k} \simeq R_{n,k}$ and $\Sigma_k \Pi_{n,k} \simeq R_n$, and Type A benchmarks. |
| [`SteingrimssonStats.lean`](Papers/arxiv_2404_14439/SteingrimssonStats.lean) | Steingrímsson's ten statistics (`ros`--`lsb`), shifted statistics (`capROS`--`capLCB`), block-reversal (`reverseBlocks`) and complement (`complement`) symmetries, and 9-element benchmarks. |
| [`EulerMahonian.lean`](Papers/arxiv_2404_14439/EulerMahonian.lean) | Steingrímsson's Euler--Mahonian generating-function theorem $[k]_q!\, S_q(n, k)$ for $\mathrm{ROS}$, $\mathrm{RCB}$, $\mathrm{LOS}$, and $\mathrm{LCB}$, plus cardinality corollary. |
| [`TypeBPartition.lean`](Papers/arxiv_2404_14439/TypeBPartition.lean) | Signed ground set $\langle n \rangle$, ordered signed partitions $S_B^o(\langle n \rangle, k)$, standard signed partitions $S_B(\langle n \rangle, k)$, $m_i$, $M_i$, Sagan--Swanson $\mathrm{inv}$, and Acharyya's ten type B statistics (`rosB`--`lsbB`, `losB'`, `lobB'`). |
| [`TypeBSymmetry.lean`](Papers/arxiv_2404_14439/TypeBSymmetry.lean) | Type B complement $\pi^c$, duality ($rcb_B(\pi^c) = ros_B(\pi)$, $rcs_B(\pi^c) = rob_B(\pi)$), ordered equidistribution, standardization, and standard-complement involution $f(\pi) = \mathrm{std}(\pi^c)$. |
| [`TypeBInsertion.lean`](Papers/arxiv_2404_14439/TypeBInsertion.lean) | Block-pair partner involution `partner`, boundary defaults, $q$-sum helpers, and non-singleton top-element insertion/erasure equivalence (`insertIntoBlock`). |
| [`TypeBSingletonInsertion.lean`](Papers/arxiv_2404_14439/TypeBSingletonInsertion.lean) | Order-preserving index lifting `liftIdx`, singleton-pair insertion/erasure (`insertSingletonPair`), $\mathrm{inv}$ and $los_{B'}$ increments, and factored singleton sums. |
| [`TypeBGenerating.lean`](Papers/arxiv_2404_14439/TypeBGenerating.lean) | Sagan--Swanson $\mathrm{inv}$ theorems ($S_B[n, k]$, $S_B^o[n, k]$), Acharyya $los_{B'}$ theorems ($q^{k(k+1)} S_B[n, k]$, $q^k S_B^o[n, k]$), pair-swap bijection $A_k \simeq Z_k$, $lob_B = k$, repaired $lob_{B'}$ corollary with five $q$-Stirling disproofs, and standard-complement $rcb_B$ conjectures with pointwise disproof. |
| [`SignedRestrictedGrowth.lean`](Papers/arxiv_2404_14439/SignedRestrictedGrowth.lean) | Signed restricted growth functions ($SR_n$, $SR_{n,k}$), prefix bounds, bijections $S_B(\langle n \rangle, k) \simeq SR_{n,k}$ and $\Sigma_k S_B(\langle n \rangle, k) \simeq SR_n$, literal $i \ge 1$ counterexample, and worked examples. |
| [`TypeBFoata.lean`](Papers/arxiv_2404_14439/TypeBFoata.lean) | Matrix-style major index $\mathrm{maj}$, Type B Foata involution $F : S_B(\langle n \rangle, k) \simeq S_B(\langle n \rangle, k)$, identities $\mathrm{inv}(F(\pi)) = \mathrm{maj}(\pi)$ and $\mathrm{maj}(F(\pi)) = \mathrm{inv}(\pi)$, and 7-element table benchmark. |
| [`SRGFVectors.lean`](Papers/arxiv_2404_14439/SRGFVectors.lean) | All eight SRGF statistic vectors ($lb_B, ls_B, rcb_B, lcb_B, rob_B, lob_B, rcs_B, lcs_B$), SRGF major index $\mathrm{maj}(f(\pi)) = \mathrm{maj}(\pi)$, all eight matching identities, worked benchmarks, and literal-formula disproofs. |
| [`TypeBReducedMatrix.lean`](Papers/arxiv_2404_14439/TypeBReducedMatrix.lean) | Reduced row echelon matrices $RR(\langle n \rangle, k)$, bijection $h : S_B(\langle n \rangle, k) \simeq RR(\langle n \rangle, k)$, $\mathrm{maj}(h(\pi)) = \mathrm{maj}(\pi)$, $9 \times 17$ benchmark, dual descent multiset $\widehat{\mathrm{Des}\,\pi}$, dual major index $\widehat{\mathrm{maj}_B}$, recurrence, closed form $q^{k(k+1)} S_B[n, k]$, and strict-inequality counterexample. |

## Verification

Build, lint, module-system, and axiom audits run cleanly under scoped targets:

```bash
lake build --no-ansi -q PaperLib.Combinatorics.TypeBStirling.QStirling 'Papers.arxiv_2404_14439'
lake exe runLinter --no-build PaperLib.Combinatorics.TypeBStirling.QStirling 'Papers.arxiv_2404_14439'
lake exe module-system PaperLib.Combinatorics.TypeBStirling.QStirling 'Papers.arxiv_2404_14439'
lake exe axioms --module PaperLib.Combinatorics.TypeBStirling.QStirling
lake exe axioms --module 'Papers.arxiv_2404_14439'
```
