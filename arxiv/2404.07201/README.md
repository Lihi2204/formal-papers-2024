# Formalization of `arXiv:2404.07201v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Eduardo Camps-Moreno, Gretchen L. Matthews, and Welington Santos,
*Fractional decoding of algebraic geometry codes over extension fields*
(`FDONTC.tex`, `arXiv:2404.07201v1`), carried out strictly
inside `namespace Papers.arxiv_2404_07201` using only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Fractional decoding of algebraic geometry codes over extension fields*
- **Author(s)**: Eduardo Camps-Moreno, Gretchen L. Matthews, Welington Santos
- **Copyright**: Copyright © 2024 Eduardo Camps-Moreno, Gretchen L. Matthews, Welington Santos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.07201 (`arXiv:2404.07201v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, construction, lemma, proposition, theorem, corollary, and concrete curve
example compiled in `FDONTC.tex` (`arXiv:2404.07201v1`,
compiled lines 1–680; excluding the uncompiled `\rmv{...}` macro at lines 278–283) is
formalized over canonical algebraic-function-field, divisor, Riemann–Roch, constant-extension,
and linear-code types under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorry`s and zero extra axioms.

Where a literal statement in `FDONTC.tex` fails mathematically under its standing hypotheses
(documented in [Formalization Notes](#formalization-notes)), the main development proves the repaired theorem and
[ErrataCounterexamples.lean](Papers/arxiv_2404_07201/ErrataCounterexamples.lean) together with
[ErrataCounterexamplesInterleaved.lean](Papers/arxiv_2404_07201/ErrataCounterexamplesInterleaved.lean) exhibit
compiling counterexamples on genuine rational and Hermitian function fields over finite fields.
The concluding expository prose in `FDONTC.tex` lines 608–660 discusses qualitative applicability
of power decoding from Puchinger, Rosenkilde, and Bouw (2019) without stating or proving a theorem.

## Module Map

- [Papers/arxiv_2404_07201.lean](Papers/arxiv_2404_07201/) — Top-level entry module re-exporting
  all formalization modules.
- [ConstantExtensionEval.lean](Papers/arxiv_2404_07201/ConstantExtensionEval.lean) — Lifting of rational places
  (`liftRationalPlace`), constant-field-extension AG codes (`extensionAGCode`), Singleton-type
  minimum distance bound, dimension formula via lifted Riemann–Roch bases, information-set
  criterion, and non-principality subset information-set existence (Section 1 / Section 2.2
  supporting Corollary 6).
- [VirtualProjection.lean](Papers/arxiv_2404_07201/VirtualProjection.lean) — Trace-dual bases (`IsTraceDualPair`),
  $s$-projections (`sProj`, `sProjLinearMap`, Fact 2), pole divisors
  (`poleDivisor`), virtual projection maps (`virtualProjFun`, `virtualProjection`), and the
  repaired virtual-projection subcode inclusion (`virtualProjection_le_goppaEvalCode`,
  Proposition 4).
- [Recovery.lean](Papers/arxiv_2404_07201/Recovery.lean) — Iterated remainder maps (`virtualProjIterFun`,
  `virtualProjRemainder`), full-function recovery (`eq_of_virtualProjFun_eq`, repaired
  Theorem 5 and Corollary 6) and codeword-evaluation
  recovery (`goppaEval_eq_of_evalAtRational_virtualProjFun_eq_of_succ`,
  `goppaEval_eq_of_evalAtRational_virtualProjFun_eq_of_not_principal`), plus the Hermitian
  $\mathbb{F}_4$ non-information-set example (`hermitianQ2_exists_places_and_not_isInformationSet`,
  `FDONTC.tex` lines 272–276).
- [LinearizedKummerVP.lean](Papers/arxiv_2404_07201/LinearizedKummerVP.lean) — Linear annihilators
  (`linearAnnihilator`), refined virtual-projection subcode theorem for uniform fiber divisors
  (`virtualProjection_le_goppaEvalCode_of_fiberDivisor`, Theorem 9), linearized
  Kummer curves (`IsLinearizedKummerCoordinates`), explicit existence and corollaries for
  $x$-partitions (general $q^r$ and trace $q^{r-1}$ forms) and $y$-partitions ($u$), and the
  complete 8-point Hermitian $\mathbb{F}_4$ example (`hermitianQ2_section23_partitions`,
  `FDONTC.tex` lines 353–367).
- [DirectDecoding.lean](Papers/arxiv_2404_07201/DirectDecoding.lean) — Direct download array and matrix
  (`directDownloadArray`, `directDownloadMatrix`), row-wise distance bound, bounded-distance
  unique decoding (`uniqueDecode`), repaired direct fractional decoding radius
  (`fractionalDirectDecodeRadius`), three-step direct fractional decoder
  (`fractionalDirectDecode`, `fractionalDirectDecodeOn`), and full correctness theorems
  (Theorem 12 and Corollary 13, `FDONTC.tex` lines 423–477).
- [InterleavedVP.lean](Papers/arxiv_2404_07201/InterleavedVP.lean) — Heterogeneous and homogeneous interleaved codes and
  interleaved AG codes (`interleavedCode`, `interleavedAGCode`, `homogeneousInterleavedAGCode`),
  heterogeneous and homogeneous virtual-projection array inclusions (Section 3.2), and the
  collaborative Bleichenbacher–Kiayias–Yung / Brown–Minder–Shokrollahi (BMS) linear system
  (`bmsMatrixV`, `bmsMatrixW`, `bmsBlockW`, `bmsFullMatrix`), unused-row decoupling, true kernel
  solution existence (`exists_bms_true_solution`), and unique-ratio recovery
  (`recover_of_bms_unique_ratio`, Section 3.3).
- [InterleavedProbabilistic.lean](Papers/arxiv_2404_07201/InterleavedProbabilistic.lean) — Spurious BMS divisor/space
  bounding (`bmsSpuriousDivisor`, `bmsSpuriousSpace`), exact finite-field counting
  (`card_badBMSErrors_le`), closed-form probabilistic threshold over $\mathbb{F}_q^m$
  (`prob_badBMSErrors_le_threshold`, `vpBms_sum_le_threshold_of_le`, repaired Proposition 14),
  and deterministic recovery
  (`bms_recovers_of_not_hasSpuriousBMSSolution`, `bms_recovers_of_notMem_badBMSErrors`).
- [DirectErrorProjection.lean](Papers/arxiv_2404_07201/DirectErrorProjection.lean) — Symbol-level virtual-projection
  error map (`directErrorProjection`), surjectivity (`directErrorProjection_surjective`),
  uniform fiber cardinality $q^{l-m}$ (`natCard_fiber_directErrorProjection`,
  `card_fiber_directErrorProjection`, `card_fiber_directErrorProjection_nonzero`), column-wise
  array projection (`directErrorArray`, `card_fiber_directErrorArray`), and exact preimage
  counting and threshold probability for `badBMSErrors` (`card_preimage_badBMSErrors_eq`,
  `prob_preimage_badBMSErrors_le_threshold`).
- [InterleavedErrorProjection.lean](Papers/arxiv_2404_07201/InterleavedErrorProjection.lean) — Complete
  support-conditioned failure set `spuriousErrorsOn` over all nonzero $\mathbb{F}_{q^l}$-errors
  on support `E` (`|E| ≤ e`), explicitly covering errors whose `directErrorProjection` vanishes
  at one or more coordinates of `E`, sharp $\mathbb{N}$-counting bound
  (`card_spuriousErrorsOn_mul_le`), and closed-form threshold bounds
  (`prob_spuriousErrorsOn_le_threshold_of_le`, `prob_spuriousErrorsOn_le_threshold`).
- [InterleavedGlobalRecovery.lean](Papers/arxiv_2404_07201/InterleavedGlobalRecovery.lean) — Global Hamming-sphere
  (`errorsWeightEq`, `spuriousErrorsWeightEq`, `card_errorsWeightEq`,
  `prob_spuriousErrorsWeightEq_le_threshold`) and Hamming-ball (`errorsWeightLe`,
  `spuriousErrorsWeightLe`, `prob_spuriousErrorsWeightLe_le_threshold`) failure-probability bounds
  over $\mathbb{F}_{q^l}^n$, plus deterministic BMS recovery whenever no spurious BMS
  solution occurs (`bms_recovers_of_not_spurious_error`,
  `bms_recovers_of_notMem_spuriousErrorsOn`).
- [ErrataCounterexamples.lean](Papers/arxiv_2404_07201/ErrataCounterexamples.lean) — Compiling genuine-carrier
  counterexamples for Errata 1–4 (Proposition 4, Theorem 5 / Corollary 6,
  Corollary 10, and Theorem 12 / Equation (3.3)).
- [ErrataCounterexamplesInterleaved.lean](Papers/arxiv_2404_07201/ErrataCounterexamplesInterleaved.lean) — Compiling
  genuine-carrier counterexamples for Erratum 5 (Proposition 14, both deterministic/rate
  and probabilistic `- 1` failures).
- [Formalization Notes](#formalization-notes) — Detailed mathematical errata list with `arXiv:2404.07201v1` line
  citations, counterexample theorem pointers, and repaired statements.

## Formalization Notes

This document records compiled mathematical claims in `FDONTC.tex`
(`arXiv:2404.07201v1`, *Fractional decoding of algebraic geometry codes over extension fields*,
Eduardo Camps-Moreno, Gretchen L. Matthews, Welington Santos) that fail mathematically as
literally stated under the paper's standing assumptions, together with compiling genuine-carrier
counterexamples and the repaired statements proved in the Lean 4 formalization.

---

### 1. Wrong Sign in Virtual-Projection Divisor Inclusion (Proposition 4)

- **Source location**: `FDONTC.tex` lines 172–214 (Proposition 4,
  Equation (2.1); see also pole-divisor convention on lines 107–111).
- **Literal claim**:
  $$\mathcal{VP}_t(G, D) = \ev(T_t(\mathcal{L}_l(G))) \subseteq C\bigl(D, G - (l - m)(p_t)_\infty\bigr),$$
  with line 212 concluding
  $T_t(f) \in \mathcal{L}\bigl(G - (l - m) \sum_{P \in \supp (p_t)_\infty} v_P(p_t) P\bigr)$.
- **Mathematical error**: Under the standard effective pole divisor convention $(p_t)_\infty =
  \sum_{v_P(p_t) < 0} (-v_P(p_t)) P \ge 0$ matching $(f) = (f)_0 - (f)_\infty$ (`FDONTC.tex`
  line 107), adding $(l - m)$ factors of $p_t$ increases pole orders at poles of $p_t$, so the
  containing divisor is $G + (l - m)(p_t)_\infty$ (as used later on lines 441–442), not
  $G - (l - m)(p_t)_\infty$. (Equation (2.1) at lines 192–204 also omits the $i = 0$
  summand corresponding to $s = 1$ in Definition 3, line 164, though $p_t^0 = 1$ does
  not add poles.)
- **Counterexample (`ErrataCounterexamples.lean`)**:
  `Papers.arxiv_2404_07201.erratum_subcode_minus_counterexample` constructs $B = \mathbb{F}_2$,
  $K = \mathbb{F}_2(x)$, $l = 2$, $m = 1$, $G = 0$, $D = P_0 + P_1$, $p_1 = x$ (pole divisor
  $P_\infty$), and $f = \nu_2 \cdot 1 \in \mathcal{L}_2(0)$, giving $T_1(f) = x \notin
  \mathcal{L}(-P_\infty) = \{0\}$ and $\ev_D(T_1(f)) \notin C(D, -P_\infty) = \{0\}$.
- **Repaired formalization (`VirtualProjection.lean`)**:
  `virtualProjDivisor` (`G + ((l - m : ℕ) : ℤ) • poleDivisor hK (p t)`),
  `virtualProjFun_mem_riemannRochSpace`, and `virtualProjection_le_goppaEvalCode`.

---

### 2. Uniqueness of Recovery from Pointwise Evaluation Arrays and Index Range (Theorem 5, Corollary 6)

- **Source location**: `FDONTC.tex` lines 222–268 (Theorem 5
  and Corollary 6).
- **Literal claim**: Under $I \subseteq A_1 \dot{\cup} \cdots \dot{\cup} A_m \subseteq \{P_1, \dots,
  P_n\}$ for an information set $I$ of $C_l(G)$ (or $I = A_1 \dot{\cup} \cdots \dot{\cup} A_m$
  with $|I| \ge \deg G$ and $\sum_{P \in I} P - G$ non-principal), the function $f \in
  \mathcal{L}_l(G)$ depends only on the pointwise scalar values $\{T_t(f)(P) : t \in [m], P \in I\}$
  and $A|_I$. In addition, the proof at lines 242 and 253 writes "induct on $i \in [m]$ ...
  $\{f_s : s \in [m]\}$ may be determined" rather than recovering all $l$ projections via
  $i \in [l - m]$ and the $l - m + t$ remainder terms.
- **Mathematical errors**:
  1. Even assuming $\ev_D$ is injective on $\mathcal{L}(G)$ (tacitly needed whenever $I$ is an
     information set of the evaluation code rather than of $\mathcal{L}(G)$ itself), knowing only
     the pointwise scalar table $\{T_t(f)(P) : t \in [m], P \in I\}$ does not determine $f$ (or
     even $\ev_D(f)$) when $l - m \ge 1$: because $p_t(P) = 0$ on $A_t$, the step-$2$ division
     by $p_t$ cannot evaluate $T_t^{(2)}(f)(P)$ at $P \in A_t$ from $T_t(f)(P)$ alone, and values
     on $I \setminus A_t$ are not even included when $I = A_1 \dot{\cup} \cdots \dot{\cup} A_m$
     is restricted to $P \in A_t$ or when $|I \setminus A_t| < \dim \mathcal{L}(G)$.
  2. When $l > 2m$, inducting only over $i \in [m]$ would leave projections $f_{m+1}, \dots,
     f_{l-m}$ undetermined; the proof's actual division formula requires induction on
     $i \in [l - m]$ (`FDONTC.tex` line 229) using the rational functions $T_t(f)$ (line 228).
- **Counterexample (`ErrataCounterexamples.lean`)**:
  `Papers.arxiv_2404_07201.erratum_recover_pointwise_counterexample` constructs $B = \mathbb{F}_2$,
  $K = \mathbb{F}_2(x)$, $l = 3$, $m = 2$, $G = P_\infty$, $D = P_0 + P_1$, $A_1 = \{P_0\}$,
  $A_2 = \{P_1\}$, $p_1 = x$, $p_2 = x - 1$, and $I = \{P_0, P_1\}$ (an information set with
  $|I| = 2 \ge 1 = \deg G$ and $P_0 + P_1 - P_\infty$ non-principal), together with
  $f = 0 \ne f' = \nu_2 (x - 1) \in \mathcal{L}_3(P_\infty)$ having $\ev_D(f) \ne \ev_D(f')$
  while $(T_t(f))(P_j) = (T_t(f'))(P_j) = 0$ for every $t \in [2]$ and $j \in \{0, 1\}$.
- **Repaired formalization (`Recovery.lean`)**:
  - Function-level recovery from the rational functions $\{T_t(f) : t \in \mathrm{Fin}\,m\}$
    with `p t ≠ 0` and injective evaluation `goppaEvalLinearMap`:
    `sProj_lt_sub_eq_of_virtualProjFun_eq`, `eq_of_virtualProjFun_eq`, and
    `eq_of_virtualProjFun_eq_of_not_principal`.
  - Pointwise array recovery for $l = m + 1$ when each `S \ A_t` (or a subset `J_t ⊆ S` with
    `p_t(P_j) ≠ 0`) supports injective evaluation of `C(G, D)`:
    `goppaEval_eq_of_evalAtRational_virtualProjFun_eq_of_succ` and
    `goppaEval_eq_of_evalAtRational_virtualProjFun_eq_of_not_principal` (and more generally via
    decoding `T_t(f)` from $n > \deg(G + (l-m)(p_t)_\infty)$ points in `DirectDecoding.lean`).

---

### 3. Exponent $q^{r-1}$ vs. $q^r$ and Unused $n < \beta$ Hypothesis in Corollary 10

- **Source location**: `FDONTC.tex` lines 332–348 (Corollary 10, parts (1) and (2)).
- **Literal claim**: For the curve $\mathcal{X}$ given by $L(y) = x^u$ over $\mathbb{F}_{q^l}$
  with $L(y) = \sum_{i=0}^r a_i y^{q^i}$ ($a_0, a_r \ne 0$) and $D$ supported on $n < \beta$
  $\mathbb{F}_q$-rational points (or $\mathbb{F}_{q^r}$-rational points with $a \ne 0$), part (1)
  claims
  $$\mathcal{VP}_t(\beta P_\infty) \subseteq C\bigl((\beta + (l - m)|A'_t| q^{r-1}) P_\infty\bigr),$$
  and the preamble places $n < \beta$ (which makes $\deg G > n$, even though the same corollary is
  used later with $\beta < n$ in the Hermitian example on line 364).
- **Mathematical error**: Writing $L(y) = \sum_{i=0}^r a_i y^{q^i}$ with $a_r \ne 0$ gives
  $\deg_y L(y) = q^r$, so for $\gcd(u, q) = 1$ each rational function $x - a$ has principal divisor
  of degree $q^r$ (`s = q^r` in Theorem 9), not $q^{r-1}$ (which is only the
  $y$-degree when indexing $L(y) = \sum_{i=0}^{r-1} a_i y^{q^i}$). Consequently,
  $(l - m)|A'_t| q^{r-1}$ undercounts the pole order of $T_t(f)$ at $P_\infty$
  whenever $l - m > 0$ and $A'_t$ is nonempty, both when $n < \beta$ and when $\beta < n$.
  In addition, the Hermitian example on line 364 claims that partitioning $\{\alpha, \alpha+1\}$
  via $(y - a)_0 = P_{1,a} + P_{\alpha,a} + P_{\alpha+1,a}$ satisfies Theorem 5
  for all $\beta < 8$; however, the six points supported on $y \in \{\alpha, \alpha+1\}$ form
  the zero divisor of $y^2 + y + 1 \in \mathcal{L}(6 P_\infty)$, so no subset of those six
  points can be an information set of $C(\beta P_\infty)$ when $\beta \in \{6, 7\}$ (only
  $\beta < 6$ holds).
- **Counterexamples (`ErrataCounterexamples.lean`, `LinearizedKummerVP.lean`)**:
  - `Papers.arxiv_2404_07201.erratum_kummer_corollary_q_pow_counterexample` exhibits the
    $q = 3$, $r = 1$, $u = 4$ Hermitian curve $y^3 + y = x^4$ over $\mathbb{F}_9$ with
    $l = 2$, $m = 1$, $\beta = 4 > n = 3$, $A'_1 = \{0\}$, $p_1 = x$, and $f = \nu_2 x \in
    \mathcal{L}_2(4 P_\infty)$, where $\beta + 3^{1-1} \cdot 1 \cdot 1 = 5$ fails both in
    Riemann–Roch space ($T_1(f) = x^2 \notin \mathcal{L}(5 P_\infty)$) and as a code
    ($\ev_D(T_1(f)) \notin C(D, 5 P_\infty)$ since $\dim \mathcal{L}(5 P_\infty) = 3$).
  - `Papers.arxiv_2404_07201.erratum_kummer_corollary_q2_beta_lt_n_counterexample` exhibits the
    $q = 2$, $r = 1$, $u = 3$ Hermitian curve $x^3 = y^2 + y$ over $\mathbb{F}_4$ with $\beta = 0
    < n = 8$, $l = 2$, $m = 1$, $A'_1 = \{0\}$, $p_1 = x$, and $f = \nu_2 \cdot 1$, where
    $T_1(f) = x \notin \mathcal{L}(P_\infty)$ and $\ev_D(T_1(f)) \notin C(D, P_\infty)$.
  - `Papers.arxiv_2404_07201.hermitianQ2_section23_partitions` proves Theorem 5
    recovery for $x$-partitions with $\beta < 8$ and for $\{\alpha, \alpha + 1\}$ $y$-partitions
    with $\beta < 6$, and explicitly refutes the information-set condition for $\{\alpha, \alpha + 1\}$
    at $\beta = 6$ and $\beta = 7$.
- **Repaired formalization (`LinearizedKummerVP.lean`)**:
  `virtualProjection_le_goppaEvalCode_linearizedKummer_x` (with $q^r$ for degree-$q^r$
  linearized polynomial `Fin (r + 1)`), `virtualProjection_le_goppaEvalCode_traceKummer_x` (with
  $q^{r-1}$ for `Fin r`, e.g., norm-trace/trace curves), and
  `virtualProjection_le_goppaEvalCode_linearizedKummer_y` (with $u$).

---

### 4. Off-by-One in Direct Fractional Decoding Radius (Theorem 12, Equation (3.3))

- **Source location**: `FDONTC.tex` lines 423–449 (Theorem 12,
  Equation (3.3)) and lines 466–477 (Corollary 13).
- **Literal claim**: Under $I \subseteq A_1 \dot{\cup} \cdots \dot{\cup} A_m \subseteq \{P_1,
  \dots, P_n\}$ for an information set $I$ of $C_l(G)$ (or $I = A_1 \dot{\cup} \cdots \dot{\cup}
  A_m$ with $|I| \ge \deg G$ and $\sum_{P \in I} P - G$ non-principal), $C_l(D, G)$ can decode
  any
  $$\left\lfloor \frac{n - \bigl(\deg G + (l - m)\max_{t \in [m]} \deg(p_t)_\infty\bigr)}{2}
  \right\rfloor$$
  errors from $m n'$ (respectively $m n$) entries of $\mathbb{F}_q$.
- **Mathematical error**: By Proposition 4 (repaired), each row $\mathrm{Row}_t(\pi(w))$
  belongs to $C(D', G_t)$ where $G_t = G + (l - m)(p_t)_\infty$ has minimum distance at least
  $n' - \deg G_t$ (with $n' = |D'| \le n$, not $n$ when downloading $m n'$ symbols on a proper
  subset $D'$). Bounded-distance unique decoding guarantees recovery whenever $2 \cdot \mathrm{wt}(e)
  < d(C(D', G_t))$, i.e.,
  $$\mathrm{wt}(e) \le \left\lfloor \frac{n' - \bigl(\deg G + (l - m)\max_{t \in [m]}
  \deg(p_t)_\infty\bigr) - 1}{2} \right\rfloor.$$
  Omitting the `- 1` inside the numerator allows $2 \cdot \mathrm{wt}(e) = n' - \deg G_t$ when
  $n' - \deg G_t$ is even, which exceeds the unique-decoding radius $\lfloor (d - 1)/2 \rfloor$
  and permits distinct codewords to collide under $\pi$. (In addition, the proof tacitly requires
  $p_t \ne 0$ and $\deg G_t \ge \dots$ / $\ev_D$ injectivity, and note lines 420 and 458 have minor
  exposition typos `$e \in \F_{q^l}$`, `$C(G + G_t)$`, `$\ev(f) \in \F_{q^l}^{n'}$`.)
- **Counterexample (`ErrataCounterexamples.lean`)**:
  `Papers.arxiv_2404_07201.erratum_main_decoding_radius_counterexample` constructs $B = \mathbb{F}_3$,
  $K = \mathbb{F}_3(x)$, $l = 2$, $m = 1$, $n = 3$, $G = 0$, $p_1 = x$ (pole degree $1$),
  $I = A_1 = \{P_0\}$, where the unrepaired formula equals $\lfloor (3 - 1)/2 \rfloor = 1$ (while
  `fractionalDirectDecodeRadius = 0`). The distinct codewords $\ev(0)$ and $\ev(\nu_2 \cdot 1)$
  corrupted by weight-$1$ errors $e = \nu_2 \mathbf{e}_1$ and $e' = -\nu_2 \mathbf{e}_2$ yield
  the exact same downloaded array $\pi(w) = \pi(w') = [0, 1, 0]$, so no decoder can disambiguate
  $\ev(f)$ from $\ev(f')$ and `fractionalDirectDecode` returns $0$ on both.
- **Repaired formalization (`DirectDecoding.lean`)**:
  `fractionalDirectDecodeRadius` (`((n : ℤ) - (degG + ((l - m : ℕ) : ℤ) * maxPoleDeg) - 1) / 2`),
  `fractionalDirectDecode_eq_goppaEval`, `fractionalDirectDecodeOn_eq_goppaEval`, and
  `fractionalDirectDecode_eq_goppaEval_of_not_principal`.

---

### 5. Interleaved Decoding Radius, Interleaving Depth $l$ vs. $m$, and Missing `- 1` (Proposition 14)

- **Source location**: `FDONTC.tex` lines 546–606 (especially
  Equation (3.4) at lines 579–587, `A` at lines 588–595, `$T^t(f)$` at line 596,
  and Proposition 14 at lines 600–606).
- **Literal claim**: For $C_l(\beta P)$ with $T_t(\mathcal{L}_l(\beta P)) \subseteq
  \mathcal{L}(\alpha P)$ ($t \in [m]$) and $f \in \mathcal{L}_l(\alpha P)$ [sic], a received
  word $w = \ev(f) + e$ can be decoded from $m n < l n$ $\mathbb{F}_q$-symbols deterministically
  provided $\mathrm{wt}(e) \le (n - \alpha - g) b - \frac{c}{a l + 1}$ for some $c > 0$, where
  $a = \frac{\ln(q^l - 1)}{\ln q^l}$ and $b = \frac{l a}{l a + 1}$; and for
  $(n - \alpha - g) b - \frac{c}{a l + 1} < e \le g - 1$ the decoder succeeds with probability at
  least $1 - \frac{q}{q^c(q - 1)}$.
- **Mathematical errors**:
  1. **Zero-row decoupling gives interleaving depth $m$, not $l$**: Padding `A` with zero blocks
     $W_i = 0$ for $i \in [l] \setminus [m]$ forces the corresponding kernel blocks $v_i = 0$
     whenever $n > g + t' + \alpha$ (`bms_unused_rows_eq_zero`), so the collaborative BMS linear
     system is strictly an $m$-row interleaved system over $\mathbb{F}_q$, not an $l$-row system.
     In the BMS ratio formula, $a$ and $b$ depend on the number of active rows $m$ as
     $$a_m := \frac{\ln\!\bigl((q^{m+1} - 1)/(q^m - 1)\bigr)}{\ln q} = \mathrm{vpBmsRatioLog}(q, m),
     \qquad b_m := \frac{m}{m + a_m} = \mathrm{vpBmsSlope}(q, m),$$
     rather than the $l$-parameterized $a, b$ copied from Brown, Minder, and Shokrollahi (2005).
  2. **No deterministic guarantee in the BMS collaborative regime**: Even below $(n - \alpha - g)
     b_m - \frac{c}{a_m m + 1}$ (and below the literal $l$-formula), collaborative BMS decoding is
     inherently probabilistic and admits spurious kernel vectors producing false ratios $T^t(f)$.
  3. **Missing `- 1` in $(n - g - \alpha - 1)$ in the probabilistic failure bound**: For $e$ errors
     with $g + e + \alpha < n$, the homogeneous BMS system has rank bounded by $\ell((g + e + \alpha)
     P) \le g + e + \alpha + 1$ over $\mathbb{F}_q$, giving at least $q^{(n - g - e - \alpha - 1) m}$
     denominator-constraint equations per spurious hyperplane. Integrating the `- 1` into the
     threshold yields the sharp bound
     $$e \le (n - g - \alpha - 1) \, b_m - \frac{c - 1}{m + a_m}$$
     (`prob_badBMSErrors_le_threshold`, `prob_preimage_badBMSErrors_le_threshold`,
     `prob_spuriousErrorsOn_le_threshold`, `prob_spuriousErrorsWeightEq_le_threshold`,
     `prob_spuriousErrorsWeightLe_le_threshold`), which fails if `- 1` is omitted or $l$ is used
     in place of $m$.
  4. **Minor notation/indexing issues in Section 3.3**: Line 603 writes $f \in \mathcal{L}_l(\alpha
     P)$ instead of $f \in \mathcal{L}_l(\beta P)$; lines 580–586 index row $j$ of $W_i$ at
     $P_1$ instead of $P_j$ and write $\mathbb{F}_q^{m \times n'}$ / $\mathbb{F}_q^{n \times n}$
     instead of $\mathbb{F}_q^{n \times s'}$; and line 596 writes $v_{tj}$ instead of $v_{l+1,j}$
     in the denominator.
- **Counterexamples (`ErrataCounterexamplesInterleaved.lean`)**:
  - `Papers.arxiv_2404_07201.erratum_interleaved_deterministic_l_vs_m_counterexample` constructs
    $q = 13$, $K = \mathbb{F}_{13}(x)$, $l = 5$, $m = 1$, $n = 12$, $g = 0$, $\beta = 0$,
    $\alpha = 2$, $e = 6$, $p_1 = x$, $f = 0$, and an explicit error on $E = \{0, \dots, 5\}$
    lying in `badBMSErrors` with a spurious BMS kernel failure while satisfying both
    `vpBmsSlope 13 5` and the literal $l = 5$ BMS threshold.
  - `Papers.arxiv_2404_07201.erratum_interleaved_minus_one_counterexample` constructs
    $q = 11$, $K = \mathbb{F}_{11}(x)$, $l = 3$, $m = 2$, $n = 11$, $g = 0$, $\beta = 0$,
    $\alpha = 0$, $e = 6$, $p = [x, x - 1]$, $f = 0$, and an injective family of $792{,}000{,}000$
    bad $\mathbb{F}_{11}^2$-error arrays (and $792{,}000{,}000 \cdot 11^6$ bad $\mathbb{F}_{11^3}$-error
    vectors) whose failure fraction strictly exceeds $q / (q^c (q - 1))$ under the un-decremented
    $m = 2$ bounds (both with $c - 1$ and with $c$) and under the literal $l = 3$ bound, while
    satisfying the repaired threshold `prob_badBMSErrors_le_threshold` /
    `prob_preimage_badBMSErrors_le_threshold` (and hence `prob_spuriousErrorsOn_le_threshold`).
- **Repaired formalization (`InterleavedVP.lean`, `InterleavedProbabilistic.lean`, `DirectErrorProjection.lean`, `InterleavedErrorProjection.lean`, `InterleavedGlobalRecovery.lean`)**:
  `bmsMatrixV`, `bmsMatrixW`, `bmsBlockW`, `bmsFullMatrix`, `bms_unused_rows_eq_zero`,
  `exists_bms_true_solution`, `recover_of_bms_unique_ratio`, `vpBmsRatioLog`, `vpBmsSlope`,
  `prob_badBMSErrors_le_threshold`, `bms_recovers_of_not_hasSpuriousBMSSolution`,
  `bms_recovers_of_notMem_badBMSErrors`, `prob_preimage_badBMSErrors_le_threshold`,
  `spuriousErrorsOn`, `card_spuriousErrorsOn_mul_le`, `prob_spuriousErrorsOn_le_threshold`,
  `prob_spuriousErrorsWeightEq_le_threshold`, `prob_spuriousErrorsWeightLe_le_threshold`,
  `bms_recovers_of_not_spurious_error`, and `bms_recovers_of_notMem_spuriousErrorsOn`.
