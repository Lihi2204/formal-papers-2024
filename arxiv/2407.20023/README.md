# Optimization of the Implicit Constant for Upper Bounds for Moments of the Riemann Zeta Function

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tingyu Tao, *Optimization of the Implicit Constant for Upper Bounds for Moments of the Riemann Zeta Function* (`arXiv:2407.20023v1`). The 8 binder-free headline theorems in `Papers/arxiv_2407_20023/Unconditional.lean` discharge `RiemannHypothesis` via the registered `RH` megatheorem (`RiemannZeta.re_eq_half_of_eq_zero`, formally proved in Lean 4 by Levent Alpöge, Nov 20, 2026, `https://alpo.ge/remark.pdf`), while all 8 `*_of_rh` companions (and original `(hRH : RiemannHypothesis)` forms), intermediate lemmas, and counterexamples use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Optimization of the Implicit Constant for Upper Bounds for Moments of the Riemann zeta Function*
- **Author(s)**: Tingyu Tao
- **Copyright**: Copyright © 2024 Tingyu Tao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.20023 (`arXiv:2407.20023v1`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Axiom Dependencies (RH / GRH)

The following 8 public theorems in `Papers/arxiv_2407_20023/Unconditional.lean` discharge Mathlib's `RiemannHypothesis` via the registered `RH` megatheorem (`RiemannZeta.re_eq_half_of_eq_zero`, formally proved in Lean 4 by Levent Alpöge, Nov 20, 2026, `https://alpo.ge/remark.pdf`), while their `*_of_rh` (and original `(hRH : RiemannHypothesis)`) companions in `MainTheorem.lean` and `SoundararajanD3.lean` remain proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- `Papers.arxiv_2407_20023.proposition_logap_unconditional` (binder-free `RH`-discharged form of `Papers.arxiv_2407_20023.proposition_logap_of_rh` via `RH`, Levent Alpöge, Nov 20, 2026, `https://alpo.ge/remark.pdf`) — Proposition 2.1 (`main.tex:71`): `"Assume the Riemann Hypothesis is true, and let $T$ be large."`
- `Papers.arxiv_2407_20023.proposition_logap_exp_unconditional` (binder-free `RH`-discharged form of `Papers.arxiv_2407_20023.proposition_logap_exp_of_rh` via `RH`, Levent Alpöge, Nov 20, 2026, `https://alpo.ge/remark.pdf`) — Proposition 2.1 (`main.tex:71`): `"Assume the Riemann Hypothesis is true, and let $T$ be large."`
- `Papers.arxiv_2407_20023.theorem_soundararajan_tail_unconditional` (binder-free `RH`-discharged form of `Papers.arxiv_2407_20023.theorem_soundararajan_tail_of_rh` via `RH`, Levent Alpöge, Nov 20, 2026, `https://alpo.ge/remark.pdf`) — Theorem 2.6 (`main.tex:178`): `"Assume the Riemann Hypothesis is true, let $T$ be large, and $V\geq 3$."`
- `Papers.arxiv_2407_20023.soundararajan_moment_bound_unconditional` (binder-free `RH`-discharged form of `Papers.arxiv_2407_20023.soundararajan_moment_bound_of_rh` via `RH`, Levent Alpöge, Nov 20, 2026, `https://alpo.ge/remark.pdf`) — Theorem 2.6 (`main.tex:178`, dyadic moment bound at `main.tex:157`): `"Assume the Riemann Hypothesis is true, let $T$ be large, and $V\geq 3$."`
- `Papers.arxiv_2407_20023.soundararajan_moment_d3_unconditional` (binder-free `RH`-discharged form of `Papers.arxiv_2407_20023.soundararajan_moment_d3_of_rh` via `RH`, Levent Alpöge, Nov 20, 2026, `https://alpo.ge/remark.pdf`) — Theorem 2.6 (`main.tex:178`, $D_3(k)$ bound `\label{d3}` at `main.tex:265`): `"Assume the Riemann Hypothesis is true, let $T$ be large, and $V\geq 3$."`
- `Papers.arxiv_2407_20023.soundararajan_moment_d3_nonvacuous_unconditional` (binder-free `RH`-discharged form of `Papers.arxiv_2407_20023.soundararajan_moment_d3_nonvacuous_of_rh` via `RH`, Levent Alpöge, Nov 20, 2026, `https://alpo.ge/remark.pdf`) — Theorem 2.6 (`main.tex:178`, $D_3(k)$ non-vacuity check at `main.tex:265`): `"Assume the Riemann Hypothesis is true, let $T$ be large, and $V\geq 3$."`
- `Papers.arxiv_2407_20023.theorem_main_unconditional` (binder-free `RH`-discharged form of `Papers.arxiv_2407_20023.theorem_main_of_rh` via `RH`, Levent Alpöge, Nov 20, 2026, `https://alpo.ge/remark.pdf`) — Theorem 1.1 (`main.tex:58`): `"Assume the Riemann Hypothesis is true, and let $k\geq 0$ be fixed."`
- `Papers.arxiv_2407_20023.theorem_main_nonvacuous_unconditional` (binder-free `RH`-discharged form of `Papers.arxiv_2407_20023.theorem_main_nonvacuous_of_rh` via `RH`, Levent Alpöge, Nov 20, 2026, `https://alpo.ge/remark.pdf`) — Theorem 1.1 (`main.tex:58`, non-vacuity check): `"Assume the Riemann Hypothesis is true, and let $k\geq 0$ be fixed."`

## Scope

- **Version formalized**: `arXiv:2407.20023v1` (submitted 2024-07-29; `main.tex`).
- **Conditional and standard-axiom coverage**: Every conditional companion (`*_of_rh` and original `(hRH : RiemannHypothesis)` forms in `MainTheorem.lean` and `SoundararajanD3.lean`), every 0-conjecture-axiom lemma across `Parameters.lean`, `Intervals.lean`, `PrimeSquareBounds.lean`, `HarperSetup.lean`, `HarperBounds.lean`, every supporting `PaperLib.NumberTheory.ZetaMoments.*` prerequisite, and every constructive counterexample in `Errata.lean`, `ErrataPartition.lean`, and `ErrataOverlap.lean` uses only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Their 8 binder-free counterparts in `Papers/arxiv_2407_20023/Unconditional.lean` instantiate `RiemannHypothesis` via the registered `RH` megatheorem (`RiemannZeta.re_eq_half_of_eq_zero`, Levent Alpöge, Nov 20, 2026, `https://alpo.ge/remark.pdf`).
- **Repairs to intermediate formulas**: Several intermediate statements and parameter formulas in `arXiv:2407.20023v1` contain sign, factor, partition-overlap, or optimization discrepancies (documented collegially with constructive Lean 4 counterexamples under `## Formalization Notes` below and in `Errata.lean`, `ErrataPartition.lean`, and `ErrataOverlap.lean`). The main theorem (`theorem_main_unconditional` via `RH` [Levent Alpöge, Nov 20, 2026, `https://alpo.ge/remark.pdf`], and its 0-conjecture-axiom conditional companions `theorem_main_of_rh` / `theorem_main` under explicit `RiemannHypothesis`) is proved as stated for all $k \ge 0$ with an absolute implicit constant using the admissible rational parameter triple $(c_1, c_2, c_3) = (5/2, 93/5, 3/4)$ ($c_2 = 18.6 < 18.63$).

## Main Result

In `Papers.arxiv_2407_20023.theorem_main_unconditional` (via `RH`, and in its 0-conjecture-axiom conditional companions `Papers.arxiv_2407_20023.theorem_main_of_rh` and `Papers.arxiv_2407_20023.theorem_main` under explicit `RiemannHypothesis`):

There exists an absolute constant $C > 0$ such that for every $k \ge 0$, there exists $T_0 > 1$ such that for all $T \ge T_0$,
$$\int_T^{2T} \left|\zeta\!\left(\frac{1}{2} + it\right)\right|^{2k}\,dt \le C \exp\!\left(\exp(18.63\,k)\right)\,T (\log T)^{k^2}.$$

The companion theorems `theorem_main_nonvacuous_unconditional` (via `RH`, Levent Alpöge, Nov 20, 2026, `https://alpo.ge/remark.pdf`) and `theorem_main_nonvacuous_of_rh` / `theorem_main_nonvacuous` (under explicit `RiemannHypothesis`) instantiate the main bound simultaneously at $k = 0$, $k = 1/2$, and $k = 1$.

## Section-to-Module Mapping

All paper declarations live in `namespace Papers.arxiv_2407_20023` and are re-exported by `Papers/arxiv_2407_20023.lean`.

| Paper section (`main.tex`) | Lean module | Key declarations |
|---|---|---|
| Section 1 | `Papers/arxiv_2407_20023/Intervals.lean`, `MainTheorem.lean` | `zetaMoment`, `zetaDyadicMoment`, and explicit-`RiemannHypothesis` companions `theorem_main_of_rh`, `theorem_main_nonvacuous_of_rh`, `theorem_main`, `theorem_main_nonvacuous` (standard Lean axioms) |
| Section 2 (`\label{logap}`, partition $\beta_i, \mathcal{I}, G_{(i,j)}, \mathcal{T}, \mathcal{S}(j)$) | `Papers/arxiv_2407_20023/Intervals.lean`, `MainTheorem.lean` | explicit-`RiemannHypothesis` companions `proposition_logap_of_rh`, `proposition_logap_exp_of_rh`, `proposition_logap`, `proposition_logap_exp` (standard Lean axioms), plus `harperBeta`, `harperIndex`, `harperBlockPrimes`, `harperG`, `harperSetT`, `harperSetTFull`, `harperSetS`, `zetaDyadicMoment_eq_harperSetTFull_add_sum_harperSetS`, `zetaDyadicMoment_le_harperSetT_add_sum_harperSetS` |
| Section 2 | `Papers/arxiv_2407_20023/SoundararajanD3.lean`, `MainTheorem.lean` | explicit-`RiemannHypothesis` companions `theorem_soundararajan_tail_of_rh`, `soundararajan_moment_bound_of_rh`, `soundararajan_moment_d3_of_rh`, `soundararajan_moment_d3_nonvacuous_of_rh`, `theorem_soundararajan_tail`, `soundararajan_moment_bound`, `soundararajan_moment_d3`, `soundararajan_moment_d3_nonvacuous` (standard Lean axioms) |
| Sections 1–2 (`\label{theorem1}`, `\label{d3}` — `RH`-discharged via `RiemannZeta.re_eq_half_of_eq_zero`, Levent Alpöge, Nov 20, 2026) | `Papers/arxiv_2407_20023/Unconditional.lean` | The 8 `RH`-dependent theorems listed in `## Conditional Axiom Dependencies (RH / GRH)` above |
| Sections 2–3 | `Papers/arxiv_2407_20023/HarperSetup.lean`, `HarperBounds.lean` | `harper_lemma1_param`, `harper_lemma1`, `harper_lemma2_zero_param`, `harper_lemma2_zero`, `harper_lemma2_param`, `harper_lemma2` |
| Sections 2–3 | `Papers/arxiv_2407_20023/PrimeSquareBounds.lean` | `harper_lemma3_param`, `harper_lemma3`, `harper_lemma3_weighted_param`, `harper_lemma3_weighted`, `harper_lemma4_param`, `harper_lemma4`, `harper_lemma4_weighted_param`, `harper_lemma4_weighted` |
| Section 4 (Parameter optimization & constraints) | `Papers/arxiv_2407_20023/Parameters.lean` | `taoC1`, `taoC2`, `taoC3`, `harperC4`, `harperParamB`, `harperParamA`, `harperParamB_ge_220_of_ge_twenty`, `IsHarperLemma1Params`, `IsHarperLemma2Params`, `taoC2_lt_paper`, `two_mul_harperParamB_lt_taoC2`, `lemma1_constraint_tao`, `harper_tail_geom_sum_le` |
| Discrepancy counterexamples | `Papers/arxiv_2407_20023/Errata.lean`, `ErrataPartition.lean`, `ErrataOverlap.lean` | Constructive counterexamples corresponding to `## Formalization Notes` |

### Reusable Background Modules (`PaperLib.NumberTheory.ZetaMoments.*`)

General analytic number theory prerequisites proved under standard Lean axioms in `PaperLib/NumberTheory/ZetaMoments/`:
- `CosineDiagonal`: prime-block cosine Dirichlet polynomial mean values, Mertens sum bounds, and prime-square diagonal coupling.
- `SmoothedPerron`, `PerronLogShift`, `HadamardShift`, `PrimeSquareTail`, `LogZetaUpper`: smoothed Perron formula, Hadamard factorization shift, prime-square tail estimate, and Soundararajan's conditional $\log|\zeta(1/2 + it)|$ upper bound.
- `PrimeTailMarkov`, `SoundararajanTail`, `SoundararajanMoment`, `SoundararajanBounds`: three-regime upper-tail measure bounds and layer-cake moment integration for Soundararajan's conditional moment theorem.
- `HarperMoments`: truncated-exponential cosine mean-value integrals with prime-square and Markov factors.

## Formalization Notes

The following intermediate statement and formula discrepancies were encountered in `main.tex` (`arXiv:2407.20023v1`). None overturns the main theorem (Theorem 1.1), which holds as stated for all $k \ge 0$ with an absolute implicit constant; each discrepancy affects an intermediate lemma, formula, or parameter choice and is accompanied below by a verified standard-Lean-axioms counterexample in `Papers/arxiv_2407_20023/Errata.lean`, `Papers/arxiv_2407_20023/ErrataPartition.lean`, or `Papers/arxiv_2407_20023/ErrataOverlap.lean` and the repaired result in `Papers.arxiv_2407_20023`.

### 1. Sign and Parameter Typographical Discrepancies in Exponential Constraints

#### 1.1 Positive exponent in Lemma 1 (`main.tex`, line 106)
- **Source statement (`arXiv:2407.20023v1`, Section 2, Lemma `\label{lemma1}`, line 106)**: Assumes
  $$\frac{k a^2}{a - 1} e^{c_2 k (1 - c_3)} < \frac{1}{4}$$
  with $a = c_1^{1 - c_3}$ (note that the proof on line 297 writes the intended negative exponent $e^{-c_2 k (1 - c_3)}$).
- **Note**: For every $c_1 > 1$, $c_2 \ge 0$, $c_3 < 1$, and $k \ge 1$, we have $a > 1$, $a^2 / (a - 1) \ge 4$, and $e^{c_2 k (1 - c_3)} \ge 1$, so the left-hand side is always at least $4$ and the stated inequality is never satisfied.
- **Lean counterexample**: `Papers.arxiv_2407_20023.erratum_lemma1_pos_exp_ge_four`.
- **Formalized statement**: Using the negative exponent from line 297, $(k a^2 / (a - 1)) e^{-c_2 k (1 - c_3)} < 1/4$ holds for all $k \ge 1$ at $(c_1, c_2, c_3) = (5/2, 93/5, 3/4)$ (`Papers.arxiv_2407_20023.lemma1_constraint_tao`, with sharper bound $< 7/100$ in `lemma1_constraint_tao_lt_seven_hundredths`); `harper_lemma1_param` and `harper_lemma3_param` prove Lemmas 1 and 3 under the decoupled hypothesis `IsHarperLemma1Params c₁ c₂ c₃` (supporting e.g. $(5/2, 93/5, 3/4)$, $(5/2, 19, 3/4)$, $(20, 1000, 3/4)$, $(2, 100, 3/4)$, and $(3/2, 50, 1/2)$).

#### 1.2 Definition of $a$ and constraint formula in Section 4 (`main.tex`, lines 350 and 353)
- **Source statement (`arXiv:2407.20023v1`, Section 4, lines 350 and 353)**: Sets $a = c_1^{1 - c_4}$ and writes
  $$\frac{k a^2}{a - 1} e^{-a k (1 - c_4)} < \frac{1}{4}.$$
- **Note**: Because $c_1 > 1$ and $c_4 = \frac{c_1}{4 c_3 - 2} + 1 > 1$ for $c_3 \in (1/2, 1)$, setting $a = c_1^{1 - c_4}$ yields $0 < a < 1$ (so $a \ne c_1^{1 - c_3}$) and makes $\frac{k a^2}{a - 1} e^{-a k (1 - c_4)} < 0$, which trivially satisfies $< 1/4$ without controlling the geometric series from Lemma 1.
- **Lean counterexample**: `Papers.arxiv_2407_20023.erratum_sec4_a_neg`.
- **Formalized statement**: Retaining $a = c_1^{1 - c_3}$ (`harperParamA`) and the Lemma 1 exponent $-c_2 k (1 - c_3)$ restores the intended constraint (`lemma1_constraint_tao`).

#### 1.3 Direction reversal in the cutoff exponential bound (`main.tex`, line 171)
- **Source statement (`arXiv:2407.20023v1`, Section 2, proof of Theorem 1, line 171)**: States verbatim that from the definition of $\beta_{\mathcal{I}}$,
  $$\beta_{\mathcal{I}} \le c_1 e^{-c_2 k} = O(e^{-c_2 k}), \quad\text{hence}\quad e^{2k / \beta_{\mathcal{I}}} = O(e^{e^{c_2 k}}).$$
- **Note**: Under Theorem 1's large-$T$ regime (specifically once $T \ge \exp(\exp(e^{c_2 k / 2}))$, so $\beta_1 \le e^{-c_2 k}$), we indeed have $\mathcal{I} \ge 2$ and $0 < \beta_{\mathcal{I}} \le c_1 e^{-c_2 k}$; however, dividing by $\beta_{\mathcal{I}} \le c_1 e^{-c_2 k}$ gives the **lower** bound $2k / \beta_{\mathcal{I}} \ge 2k c_1^{-1} e^{c_2 k}$, i.e., $\exp(2k c_1^{-1} e^{c_2 k}) \le \exp(2k / \beta_{\mathcal{I}})$, and consequently for every $C \in \mathbb{R}$, $C \exp(e^{c_2 k}) < \exp(2k / \beta_{\mathcal{I}})$ for all sufficiently large $k$ and $T$, giving a counterexample to $e^{2k / \beta_{\mathcal{I}}} = O(e^{e^{c_2 k}})$.
- **Lean counterexample**: `Papers.arxiv_2407_20023.erratum_sec2_cutoff_exp_dominance`.
- **Formalized statement**: The actual upper bound uses the lower bound $\beta_{\mathcal{I}} > e^{-c_2 k}$ (so $2k / \beta_{\mathcal{I}} < 2k e^{c_2 k}$) together with the strict margin $c_2 = 18.6 < 18.63$ (`taoC2_lt_paper`), which ensures $2k e^{18.6 k}$ is absorbed into $\exp(18.63 k)$ for large $k$ and proves `theorem_main` with the stated $e^{e^{18.63 k}}$ upper bound.

---

### 2. Section 4 Parameter Choice and Lemma 2 Bounds

#### 2.1 Boundary equality $c_2 / b = 2$ and non-minimality of $b(1.38, 0.56)$ (`main.tex`, lines 357–361)
- **Source statement (`arXiv:2407.20023v1`, Section 4, lines 357–361)**: States that $b = c_1 \bigl(\frac{c_1}{4 c_3 - 2} + 1\bigr)$ reaches its minimum on $1 < c_1 < 20$, $1/2 < c_3 < 1$ at $(c_1, c_3) = (1.38, 0.56)$ and takes $c_2 = 18.63$ to satisfy $c_2 / b > 2$.
- **Note**:
  1. At $(1.38, 0.56)$, $b(1.38, 0.56) = 9.315$, so $18.63 / b = 2$ exactly rather than strictly exceeding $2$ (and $(c_2 - \log c_1) / b < 2$).
  2. As a function of $c_3 \in (1/2, 1)$ for fixed $c_1 > 1$, $b(c_1, c_3)$ is strictly decreasing in $c_3$; in particular $b(1.38, 0.7) < b(1.38, 0.56)$.
- **Lean counterexamples**: `Papers.arxiv_2407_20023.erratum_sec4_tao_params_ratio_eq_two` and `Papers.arxiv_2407_20023.erratum_sec4_tao_b_not_minimal`.
- **Formalized statement**: Choosing $(c_1, c_2, c_3) = (5/2, 93/5, 3/4)$ (`taoC1`, `taoC2`, `taoC3`) gives $c_4 = 7/2$, $b = 35/4 = 8.75$, $c_2 = 18.6 < 18.63$, $c_2 / b = 372 / 175 > 2$, and $(c_2 - \log c_1) / b > 2$ (`taoC2_lt_paper`, `two_mul_harperParamB_lt_taoC2`, `two_lt_taoC2_sub_log_div_harperParamB`), which directly yields the stated Theorem 1 bound $e^{e^{18.63 k}}$.

#### 2.2 Factor-of-$2$ discrepancy in $c_4$ and missing $c_3 > 1/2$ constraint in Lemma 2 (`main.tex`, lines 117–120, 326, 337)
- **Source statement (`arXiv:2407.20023v1`, Section 2, Lemma `\label{lemma2}`, lines 117–120, and Section 3 proof, lines 326 and 337)**: Assumes only $\log c_1 < c_1 / 2$, $c_2 / (c_1 c_4) > 2$, and $\mathcal{I} - j \le (1 / \beta_j) / \log c_1$ with $c_4 = \frac{c_1}{4 c_3 - 2} + 1$, uses the Markov exponent $2 / (c_1 \beta_{j+1})$ on line 326 together with threshold $\beta_{j+1}^{-c_3}$, and concludes decay rate $\exp(-\beta_{j+1}^{-1} \log(1 / \beta_{j+1}) / c_4)$.
- **Note**:
  1. Raising a mean-square bound of order $q! (\sum_{p} p^{-1})^q$ divided by $(\beta_{j+1}^{-c_3})^{2q}$ to power $q = \lfloor 1 / (c_1 \beta_{j+1}) \rfloor$ produces $\beta_{j+1}^{(2 c_3 - 1) q} = \exp\bigl(-\frac{2 c_3 - 1}{c_1} \beta_{j+1}^{-1} \log(1/\beta_{j+1}) + O(\beta_{j+1}^{-1})\bigr)$, whose denominator is $\frac{c_1}{2 c_3 - 1}$ rather than $\frac{c_1}{4 c_3 - 2} + 1$; at $(c_1, c_3) = (1.38, 0.56)$, $\frac{c_1}{4 c_3 - 2} + 1 = 27/4 < 25/3 = (2 c_3 - 1)^{-1} < 23/2 = \frac{c_1}{2 c_3 - 1}$ (so even the maximum single-moment degree $q \le 1 / \beta_{j+1}$ cannot reach denominator $c_4$ at $(1.38, 0.56)$).
  2. Moreover, the literal hypotheses on lines 117–119 do not exclude $0 < c_3 < 1/2$: at $(c_1, c_2, c_3) = (6/5, 1, 1/10)$, all of $c_1 > 1$, $c_2 > 0$, $0 < c_3 < 1$, $\log c_1 < c_1 / 2$, $c_4 = 1/4 > 0$, $c_2 / (c_1 c_4) = 10 / 3 > 2$, and $\mathcal{I} - j \le (1/\beta_j)/\log c_1$ hold simultaneously (while Lemma 2 part 1 fails for this triple by `erratum_lemma2_zero_small_c3`).
- **Lean verifications/counterexamples**: `Papers.arxiv_2407_20023.erratum_lemma2_proof_c4_gap` and `Papers.arxiv_2407_20023.erratum_lemma2_small_c3_satisfies_line117`.
- **Formalized statement**: Using the full available Markov degree $q = \lfloor \theta / \beta_{j+1} \rfloor$ ($\theta \in (0, 1)$ with $c_4^{-1} < (2 c_3 - 1) \theta$ and degree-sum budget leaving room for the truncated exponential products within total length $\le T$) under the decoupled predicate `IsHarperLemma2Params c₁ c₂ c₃` (satisfied by $(5/2, 93/5, 3/4)$, $(5/2, 19, 3/4)$, $(20, 1000, 3/4)$, $(2, 100, 3/4)$, and $(3, 100, 3/5)$) yields $c_4$ strictly in the Markov tail estimate (`harper_tail_bound_param`, `harper_lemma2_param`, `harper_lemma2`, `harper_lemma4_param`, `harper_lemma4`).

#### 2.3 Parameter threshold for Lemma 2 part 1 on $\mathcal{S}_{k, T}(0)$ (`main.tex`, line 115)
- **Source statement (`arXiv:2407.20023v1`, Section 2, Lemma `\label{lemma2}`, line 115)**: States $\operatorname{meas}(\mathcal{S}_{k, T}(0)) \le M T \exp(-2 (\log\log T)^2 / c_1)$ for $k \ge 1$ and $T \ge \exp(\exp((10000 k)^2))$, prior to the `Assume` block on line 117 and Section 4's $c_3 > 1/2$ restriction on line 357 (so only line 85's standing hypothesis $0 < c_3 < 1$ is in force).
- **Note**: Because the prime sum $\operatorname{Re} G_{(1, 1)}(t)$ has fluctuations of scale $\sqrt{\frac{1}{2} \log\log T}$ and threshold $\beta_1^{-c_3} = (\log\log T)^{2 c_3}$, its Gaussian tail decays at exponent order $(\log\log T)^{4 c_3 - 1}$, which is strictly slower than $(\log\log T)^2$ whenever $4 c_3 - 1 < 2$ (i.e., $c_3 < 3/4$), and at the critical exponent $c_3 = 3/4$ the quadratic coefficient requires $2 / c_1 < 1$ (i.e., $c_1 > 2$). In particular, whenever $0 < c_3 \le 1/5$ (within line 85's pre-line-117 range $0 < c_3 < 1$), $\operatorname{meas}(\mathcal{S}_{k, T}(0)) \ge \frac{1}{2097152} T$ for arbitrarily large $T$.
- **Lean counterexample**: `Papers.arxiv_2407_20023.erratum_lemma2_zero_small_c3`.
- **Formalized statement**: Under the sharp unbundled threshold $c_1 > 1$, $c_2 \ge 0$, and either $c_3 > 3/4$ or ($c_3 = 3/4$ and $c_1 > 2$), `harper_lemma2_zero_param` (and its specialization `harper_lemma2_zero` at $(5/2, 93/5, 3/4)$) establish $\operatorname{meas}(\mathcal{S}_{k, T}(0)) \le M T \exp(-2 (\log\log T)^2 / c_1)$.

---

### 3. Omitted $2k$ Multiplier and $\Re(\cdot)$ on the Prime-Square Sum in Lemmas 3 and 4

- **Source statement (`arXiv:2407.20023v1`, Section 2, Lemma `\label{lemma3}`, line 128, and Lemma `\label{lemma4}`, line 136)**: Writes the integrand as
  $$\exp\!\left(2k\,\Re\sum_{p \le T^{\beta_n}} \frac{1}{p^{\frac{1}{2} + \frac{1}{\beta_n \log T} + it}} \frac{\log(T^{\beta_n} / p)}{\log(T^{\beta_n})} + \sum_{p \le \log T} \frac{1/2}{p^{1 + 2it}}\right)$$
  (with $n = \mathcal{I}$ in Lemma 3 and $n = j$ in Lemma 4), omitting the outer factor $2k\,\Re$ around the second sum, whereas multiplying Proposition `\label{logap}` (line 72) by $2k$ applies $2k\,\Re$ to both sums.
- **Note**:
  1. As written without $\Re(\cdots)$, the second sum $\sum_{p \le \log T} \frac{1/2}{p^{1 + 2it}}$ is non-real even under all standing hypotheses of Lemmas 3 and 4: at $k = 1$ and $T = \exp(\exp(10000^2))$, there exists $t \in \mathcal{T}_{1, T}$ where $\operatorname{Im}\sum_{p \le \log T} \frac{1/2}{p^{1 + 2it}} \ne 0$.
  2. Even after taking $\Re$, at explicit points $t \in \mathcal{T}_{k, T}$ (and $\mathcal{T}_{\mathrm{full}}$) for $k = 1, 2$ and $T = \exp(\exp((10000 k)^2))$, $\Re\sum_{p \le \log T} \frac{1/2}{p^{1 + 2it}} > 0$, so omitting the multiplier $2k$ strictly underestimates the exponential integrand needed for Theorem 1 (by a factor $\exp((2k - 1)\Re\sum_{p \le \log T} \frac{1/2}{p^{1 + 2it}}) > 1$).
- **Lean counterexamples**: `Papers.arxiv_2407_20023.erratum_lemma3_lemma4_primeSqSum_nonreal`, `erratum_lemma3_lemma4_missing_factor_of_pos`, `erratum_lemma3_missing_factor_one`, and `erratum_lemma3_missing_factor_two`.
- **Formalized statement**: `harper_lemma3_param`, `harper_lemma3`, `harper_lemma3_weighted_param`, `harper_lemma3_weighted`, `harper_lemma4_param`, `harper_lemma4`, `harper_lemma4_weighted_param`, and `harper_lemma4_weighted` prove the coupled prime-square bounds with the full factor $2 k\,\Re(\cdots)$ applied to both sums and explicit $k$-dependence $C e^{k^3}$.

---

### 4. Section 2 Sum Factor $\mathcal{I}$ and $D_3(k)$ Integral Estimates

#### 4.1 Spurious unbounded factor $\mathcal{I}$ in the sum over $\mathcal{S}(j)$ (`main.tex`, lines 153, 166, 168)
- **Source statement (`arXiv:2407.20023v1`, Section 2, lines 151–153, 166, 168)**: After stating $\sum_{j=1}^{\mathcal{I}-1} e^{2k/\beta_j} e^{-\beta_{j+1}^{-1} \log(1/\beta_{j+1}) / c_4} \le 1$, multiplies the right-hand side by $\mathcal{I}$ in line 153 and sets $C(k) = e^{2k/\beta_{\mathcal{I}} + 2kN} D_1(k) + \mathcal{I} e^{2kN} D_2(k) + \sqrt{D_3(k) M}$ on line 168.
- **Note**: For any $c_1 > 1$ and fixed $k$, $\mathcal{I} = \mathcal{I}_{k, T} \to \infty$ as $T \to \infty$, so a constant $C(k)$ containing a factor of $\mathcal{I}$ is not independent of $T$.
- **Lean counterexample**: `Papers.arxiv_2407_20023.erratum_harperIndex_unbounded`.
- **Formalized statement**: Because the sum on line 151 is already bounded by $1$ (`harper_tail_geom_sum_le`), no factor of $\mathcal{I}$ appears in the bound for $\sum_{j=1}^{\mathcal{I}-1} \int_{\mathcal{S}(j)} |\zeta(1/2 + it)|^{2k}\,dt$, making $C(k)$ independent of $T$ (`theorem_main`).

#### 4.2 First-integral denominator $2 T_1$ instead of $2 k$ (`main.tex`, line 196)
- **Source statement (`arXiv:2407.20023v1`, Section 2, line 196)**: Evaluates $\int_{-\infty}^{T_1} e^{2kV} T\,dV = \frac{T}{2 T_1} e^{2 T_1 k}$.
- **Note**: The exact antiderivative yields $\int_{-\infty}^{T_1} e^{2kV} T\,dV = \frac{T}{2k} e^{2 T_1 k}$. For $k = 2$ and $T = \exp(\exp((10000 \cdot 2)^2))$, $T_1 = 10\sqrt{\log\log T} > k$, so the exact integral strictly exceeds $\frac{T}{2 T_1} e^{2 T_1 k}$.
- **Lean counterexample**: `Papers.arxiv_2407_20023.erratum_d3_first_integral_coeff`.
- **Formalized statement**: Using the exact evaluation $\frac{T}{2k} e^{2 T_1 k}$ (which satisfies $\frac{T}{2k} e^{2 T_1 k} \le T (\log T)^k$ for $k \ge 1$ and $T_1 \le \frac{1}{2} \log\log T$) is proved in `RiemannZeta.lintegral_regime0_le` and `soundararajan_moment_d3`.

#### 4.3 Fourth-integral estimate over $[T_3, e^{33(2k+1)}]$ (`main.tex`, lines 244–247)
- **Source statement (`arXiv:2407.20023v1`, Section 2, lines 244–247)**: States that
  $$\int_{T_3}^{e^{33(2k+1)}} e^{2kV} T V^{-V/33}\,dV \le \frac{b_3}{132 k} T (\log\log T \log_3 T)^2 (\log T)^{k \log_3 T} \le \frac{b_3}{132 k} T (\log T)^{11 k^2}.$$
- **Note**: At $k = 10$ and $T = \exp(\exp((10000 \cdot 10)^2))$, we have $T_3 < e^{33(2k+1)} = e^{693}$ and the integrand peaks near $V \approx e^{660 - 1}$ with value $\approx T \exp(33 e^{659})$, so for every $b_3 > 0$ the integral strictly exceeds both stated upper bounds (whereas once $T$ is taken large enough that $T_3 \ge e^{33(2k+1)}$, the interval $[T_3, e^{33(2k+1)}]$ is empty).
- **Lean counterexample**: `Papers.arxiv_2407_20023.erratum_d3_fourth_integral_fails`.
- **Formalized statement**: For every fixed $k \ge 1$ and $T$ sufficiently large (depending on $k$, specifically once $T_3 \ge e^{33(2k+1)}$), the entire range $[T_3, \infty)$ satisfies $V^{-V/33} \le e^{-(2k+1)V}$, so $\int_{T_3}^\infty e^{2kV} \operatorname{meas}(S(T, V))\,dV \le b_3 T$ directly (`RiemannZeta.lintegral_regime3_bound_le`, `soundararajan_moment_d3`).

---

### 5. Partition Overlap in Equation `\label{e2}` (`main.tex`, lines 84, 87–88, 94, 98)

- **Source statement (`arXiv:2407.20023v1`, Section 2, lines 84, 87–88, 94, and Equation `\label{e2}`, line 98)**: Defines $\mathcal{T} = \mathcal{T}_{k, T}$ (line 84) by $|{\Re} G_{(i, \mathcal{I})}(t)| \le \beta_i^{-c_3}$ for all $1 \le i \le \mathcal{I}$ (constraining only $l = \mathcal{I}$), defines $\mathcal{S}(j) = \mathcal{S}_{k, T}(j)$ (lines 87–88) by $|{\Re} G_{(i, l)}(t)| \le \beta_i^{-c_3}$ for all $1 \le i \le j$ and $i \le l \le \mathcal{I}$ together with $|{\Re} G_{(j+1, l)}(t)| > \beta_{j+1}^{-c_3}$ for some $j + 1 \le l \le \mathcal{I}$, observes $[T, 2T] = \mathcal{T} \cup \bigcup_{j=0}^{\mathcal{I}-1} \mathcal{S}(j)$ (line 94), and concludes the exact integral identity (`\label{e2}`, line 98):
  $$\int_T^{2T} \left|\zeta\!\left(\frac{1}{2} + it\right)\right|^{2k}\,dt = \int_{t \in \mathcal{T}} \left|\zeta\!\left(\frac{1}{2} + it\right)\right|^{2k}\,dt + \sum_{j=0}^{\mathcal{I}-1} \int_{t \in \mathcal{S}(j)} \left|\zeta\!\left(\frac{1}{2} + it\right)\right|^{2k}\,dt.$$
- **Note**: Because $\mathcal{T}$ constrains only $l = \mathcal{I}$ whereas $\mathcal{S}(j)$ tests all $l \in [j + 1, \mathcal{I}]$, the sets $\mathcal{T}$ and $\bigcup_{j=0}^{\mathcal{I}-1} \mathcal{S}(j)$ are not disjoint in general: a point $t \in [T, 2T]$ can satisfy $|{\Re} G_{(1, \mathcal{I})}(t)| \le \beta_1^{-c_3}$ and $|{\Re} G_{(2, \mathcal{I})}(t)| \le \beta_2^{-c_3}$ while simultaneously satisfying $|{\Re} G_{(1, 1)}(t)| > \beta_1^{-c_3}$. Under all standing assumptions ($c_1 > 1$, $c_2 > 0$, $0 < c_3 < 1$, $k = 1$, $T \ge \exp(\exp((10000 k)^2))$), the overlap $\mathcal{T}_{1, T} \cap \mathcal{S}_{1, T}(0)$ has strictly positive Lebesgue measure and the right-hand side of `\label{e2}` strictly exceeds $\int_T^{2T} |\zeta(1/2 + it)|^2\,dt$, disproving literal equality in `\label{e2}`.
- **Lean counterexample**: `Papers.arxiv_2407_20023.erratum_e2_partition_overlap` (`Papers/arxiv_2407_20023/ErrataOverlap.lean`).
- **Formalized statement**: For the paper's $\mathcal{T}$ (`harperSetT`), the covering $[T, 2T] = \mathcal{T} \cup \bigcup_{j=0}^{\mathcal{I}-1} \mathcal{S}(j)$ (`Icc_eq_harperSetT_union_biUnion_harperSetS`) yields the upper bound $\int_T^{2T} |\zeta(1/2 + it)|^{2k}\,dt \le \int_{\mathcal{T}} |\zeta(1/2 + it)|^{2k}\,dt + \sum_{j=0}^{\mathcal{I}-1} \int_{\mathcal{S}(j)} |\zeta(1/2 + it)|^{2k}\,dt$ (`zetaDyadicMoment_le_harperSetT_add_sum_harperSetS`), which suffices for the upper-bound proof of Theorem 1; exact equality holds after tightening $\mathcal{T}$ to $\mathcal{T}_{\mathrm{full}}$ (`harperSetTFull`, requiring $|{\Re} G_{(i, l)}(t)| \le \beta_i^{-c_3}$ for all $1 \le i \le l \le \mathcal{I}$), proved in `zetaDyadicMoment_eq_harperSetTFull_add_sum_harperSetS`.
