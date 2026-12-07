# Formalization of *Pseudorandomness, symmetry, smoothing: I* (`arXiv:2405.13143`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package formalizes *Pseudorandomness, symmetry, smoothing: I* by Harm Derksen, Peter Ivanov,
Chin Ho Lee, and Emanuele Viola (`arXiv:2405.13143`) in Lean 4 (`v4.36.0`). All definitions,
theorems, corollaries, lemmas, claims, facts, and boundary counterexamples are proved
unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Pseudorandomness, symmetry, smoothing: I*
- **Author(s)**: Harm Derksen, Peter Ivanov, Chin Ho Lee, Emanuele Viola
- **Copyright**: Copyright © 2024 Harm Derksen, Peter Ivanov, Chin Ho Lee, Emanuele Viola (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.13143 (`arXiv:2405.13143v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers.arxiv_2405_13143.Defs`: symmetric functions and distributions, XOR convolution
  `convolve`, coordinatewise noise `noiseDist`, normalized Krawtchouk polynomials
  `normKrawtchouk`, uniform weight layers `uniformWeightLayer`, and foundational facts
  (`fact:coeff-sym-fcn`, `claim:sym-close-to-bin-implies-non-sym-close`, `claim:bias-unif-weight`,
  `fact:tvd-conditioning`).
- `Papers.arxiv_2405_13143.KrawtchoukBounds`: attainable tuples (`fact:truncation`,
  `lemma:tao`), elementary symmetric polynomial inequality (`lemma:elem-sym-ineq`), and Krawtchouk
  upper bounds (`cor:bijlsv-ineq`, `prop:Harm-bound-H`, `cor:Harm-bound`).
- `Papers.arxiv_2405_13143.KrawtchoukLower`: Stirling binomial lower bounds, binary Krawtchouk
  weight recurrence, Krasikov ratio bound, and Krawtchouk lower bounds (`claim:K-lb`,
  `claim:sK-lb`) with boundary counterexamples.
- `Papers.arxiv_2405_13143.OdonnellZhao`: `(2k)`-th moment and tail bounds for bounded
  uniformity (`lemma:moment`, `cor:tail-bound`), and O'Donnell–Zhao closeness to `k`-wise
  uniformity without and with noise (`lemma:OZ`, `lemma:OZ-noise`), reusing
  `Cslib.BitString.lpNorm_two_le_exp_mul_lpNorm_one`.
- `Papers.arxiv_2405_13143.SymmetricNoise`: bounded uniformity and small-bias plus noise
  fooling symmetric tests (`thm:bipnvssym` Parts (i)–(ii)) and typical shifts fooling symmetric
  tests (`thm:improve-Bazzi`).
- `Papers.arxiv_2405_13143.DistAlpha`: the level-`2k` distribution `D_α` (`distAlpha`),
  nonnegativity (`claim:krawtchouk-even`), basic properties (L452), noise invariance
  (`claim:noise-invariant`), pointwise lower bound (`claim:ptwise-lb`), universal binomial lower
  tail, and threshold separation (`thm:sbpn-vs-uniform`).
- `Papers.arxiv_2405_13143.SmallBiasLowerBounds`: deterministic symmetric Boolean rounding
  (L518), the truncated-polynomial distinguisher (`claim:OZ-distinguish`), and separation against
  bounded uniformity (`thm:sbpn-vs-k-wise`).
- `Papers.arxiv_2405_13143.BlockProduct`: block-product distributions with uniform tail padding
  (`blockPadDist`), Chebyshev threshold boosting, and the two-counter `ReadOnceProgram`
  implementation of threshold-of-thresholds.
- `Papers.arxiv_2405_13143.Applications`: one-way small-space separation
  (`cor:thr-thr-const-advant`) and constant-depth `AC⁰` circuit separation
  (`cor:ac0-const-advant`).
- `Papers.arxiv_2405_13143.ShiftedSymmetric`: general shifted symmetric small-bias bound
  (`thm:shifted-sym-bias`).
- `Papers.arxiv_2405_13143.ShiftedSymmetricApps`: counterexample to the literal `k / 2` bias
  exponent in `thm:shifted-sym-bias`, special-regime shifted bound (`thm:shifted-sym-bias-special`),
  convolution with one or two symmetric small-bias distributions (`cor:shifted-sym-bias-special`,
  `thm:sym-xor-sym-fools-any`), and lower bound (`claim:shifted-sym-bias-lb`).
- `Papers.arxiv_2405_13143`: public re-export umbrella and non-degenerate joint-hypothesis
  non-vacuity witnesses.

## Source-to-Lean Declaration Map

| Source item (`SSS-I.tex`) | Lean declaration(s) in `Papers.arxiv_2405_13143` |
| :--- | :--- |
| `thm:bipnvssym` (L209–215) | `bipn_fools_symmetric`, `sbpn_fools_symmetric`, `sbpn_fools_symmetric_unguarded_counterexample` |
| `lemma:OZ` (L218–220) | `odonnell_zhao`, `exists_isKWiseIndependent_dist_le_exp_mul_sqrt_sum_bias_sq` |
| `lemma:OZ-noise` (L221–224) | `odonnell_zhao_noise`, `odonnell_zhao_noise_unguarded_counterexample` |
| `thm:sbpn-vs-uniform` (L229–231) | `sbpn_vs_uniform` |
| `thm:sbpn-vs-k-wise` (L247–254) | `sbpn_vs_kwise_real`, `sbpn_vs_kwise_bool`, `sbpn_vs_kwise_bool_uniform_counterexample` |
| `cor:thr-thr-const-advant` (L264–268) | `thr_thr_const_advant`, `thr_thr_const_advant_literal_half`, `thr_thr_rho_near_one_counterexample` |
| `cor:ac0-const-advant` (L295–297) | `ac0_const_advant` |
| `thm:sym-xor-sym-fools-any` (L326–329) | `sym_xor_sym_fools_any` |
| `thm:improve-Bazzi` (L343–350) | `typical_shift_fools_symmetric` |
| `cor:bijlsv-ineq` (L366–369) | `abs_normKrawtchouk_le` |
| `prop:Harm-bound-H` (L371–374) | `abs_krawtchoukEval_two_le_two_rpow`, `logb_abs_krawtchoukEval_two_le` |
| `cor:Harm-bound` (L376–378) | `abs_krawtchoukEval_two_le_two_rpow_sq` |
| `claim:sK-lb` (L381–384) | `normKrawtchouk_ge_pow`, `normKrawtchouk_even_ge_pow`, `claim_sK_lb_unguarded_counterexample` |
| `claim:krawtchouk-even` (L437–441) | `distAlphaWeight_nonneg` |
| Unlabeled claim (L452–457) | `distAlpha_properties`, `distAlpha_isSmallBias_pow` |
| `claim:noise-invariant` (L477–481) | `convolve_distAlpha_noiseDist` |
| `claim:ptwise-lb` (L485–488) | `distAlpha_ptwise_lb`, `claim_ptwise_lb_counterexample` |
| Unlabeled claim (L518–522) | `exists_symmetric_bool_advantage_ge`, `exists_symmetric_bool_bitVal_advantage_ge` |
| `claim:OZ-distinguish` (L544–558) | `distAlpha_oz_distinguish`, `claim_OZ_distinguish_kwise_counterexample` |
| `fact:coeff-sym-fcn` (L675–678) | `IsSymmetricFun.fourierCoeff_eq`, `IsSymmetricFun.abs_fourierCoeff_le` |
| `lemma:moment` (L693–696) | `IsKWiseIndependent.expect_signSum_pow_two_mul_le` |
| `cor:tail-bound` (L700–707) | `IsKWiseIndependent.prob_abs_signSum_ge_le` |
| `fact:tvd-conditioning` (L711–714) | `dist_conditioning` |
| `claim:sym-close-to-bin-implies-non-sym-close` (L802–805) | `IsSymmetricDist.dist_eq_dist_map_weightFin`, `IsSymmetricDist.dist_uniform_le_of_dist_weightFin_le` |
| `claim:bias-unif-weight` (L822–830) | `bias_uniformWeightLayer` |
| `thm:shifted-sym-bias-special` (L855–858) | `shifted_sym_bias_special` |
| `cor:shifted-sym-bias-special` (L862–865) | `cor_shifted_sym_bias_special` |
| `thm:shifted-sym-bias` (L968–977) | `shifted_sym_bias`, `shifted_sym_bias_odd_k1_counterexample` |
| `claim:shifted-sym-bias-lb` (L981–984) | `shifted_sym_bias_lb` |
| `lemma:elem-sym-ineq` (L1181–1189) | `abs_elemSym_le`, `abs_elemSym_eq_of_const_or_one`, `elemSymIneq_onlyIf_counterexample` |
| `fact:truncation` (L1235–1238) | `IsAttainable.truncate` |
| `lemma:tao` (L1259–1266) | `IsAttainable.abs_rpow_le` |
| `claim:K-lb` (L1359–1361) | `krawtchoukEval_two_ge_choose_mul_pow`, `claim_K_lb_unguarded_counterexample` |
| Krasikov Lemma (L1366–1371) | `krasikov_ratio_ge`, `krasikov_strict_zero_counterexample` |
| Unlabeled duality fact (L1374–1376) | `krawtchoukEval_two_duality` |

## Formalization Notes

The following minor side conditions, parameter regimes, and statement refinements in `arXiv:2405.13143`
(`SSS-I.tex`) were identified during formalization. Each discrepancy is accompanied by a public
compiling counterexample theorem proved unconditionally under standard Lean axioms, together with
the sharp repaired statement used for all downstream results.

1. **Equality characterization in `lemma:elem-sym-ineq` (`SSS-I.tex:1188`, `arXiv:2405.13143`)**:
   The "if" direction (`y_1 = ⋯ = y_n` or `ℓ = 1`) holds (`abs_elemSym_eq_of_const_or_one`),
   while the literal "only if" clause does not hold in general: for `n = 2`, `ℓ = 2`, and
   `y = (1, -1)`, both sides equal `1` despite `y_1 ≠ y_2` and `ℓ ≠ 1`
   (`elemSymIneq_onlyIf_counterexample`).

2. **Range and strictness side conditions in Krasikov's lemma (`SSS-I.tex:1366–1371`),
   `claim:K-lb` (`SSS-I.tex:1359–1361`), and `claim:sK-lb` (`SSS-I.tex:381–384`, `arXiv:2405.13143`)**:
   - In Krasikov's ratio lemma, equality holds at `ℓ = 0` (`n = 4, i = 1, ℓ = 0`,
     `krasikov_strict_zero_counterexample`); non-strict `≥` holds for all `2 i < n` and
     `2 ℓ ≤ n`, and strict `>` holds when `1 ≤ i` and `1 ≤ ℓ` (`krasikov_ratio_ge`).
   - Both `claim:K-lb` and `claim:sK-lb` require `2 ℓ ≤ n` (`2 k ≤ n`) and `2 i ≤ n` (`2 w ≤ n`):
     at `n = 10`, `i = 1`, `ℓ = 8` (`k = 8`, `w = 1`), the threshold `(n - 2 w) ≥ 2 √(k (n - k))`
     holds (`8 ≥ 8`), yet `K_10(8, 1) = -27 < 0` and `K_10(1, 8) = -6 < 0`
     (`claim_sK_lb_unguarded_counterexample`, `claim_K_lb_unguarded_counterexample`).
   - With `2 k ≤ n` and `2 w ≤ n`, `normKrawtchouk_ge_pow` and its symmetric even-degree corollary
     `normKrawtchouk_even_ge_pow` (requiring `4 k ≤ n` for `K(2 k, w)`) hold unconditionally.

3. **Small-`ρ` regime in `lemma:OZ-noise` (`SSS-I.tex:221–224`) and `thm:bipnvssym` Part (ii)
   (`SSS-I.tex:213–215`, `arXiv:2405.13143`)**:
   - Without `k ≤ ρ * n`, the bound `(e^3 ρ n / k)^(k / 2) * ε` in `lemma:OZ-noise` decays faster
     than `ρ` as `ρ → 0⁺` for `k ≥ 3`, whereas the single-bit bias of `D · N_ρ` scales linearly in
     `ρ` (`odonnell_zhao_noise_unguarded_counterexample` at `n = 4, k = 4, ε = 1 / 2, ρ = 10⁻⁴`).
     Under `k ≤ ρ * n`, `odonnell_zhao_noise` holds unconditionally.
   - Similarly, for fixed `n = 4, k = 4` and small `ρ`, a biased single-coordinate distribution
     gives `|𝔼[f(D · N_ρ)] - 𝔼[f(U)]| = Ω(ρ)`, which exceeds `C * (e ρ)^2` for every `c, C > 0`
     as `ρ → 0⁺` (`sbpn_fools_symmetric_unguarded_counterexample`). Under the regime
     `1 / e ≤ ρ ∨ 4 * k ≤ √(e * ρ) * n` (using the semigroup split
     `N_ρ = N_{√(e ρ)} · N_{√(ρ / e)}`), `sbpn_fools_symmetric` establishes
     `|𝔼[f(D · N_ρ)] - 𝔼[f(U)]| ≤ 12 * (e * ρ)^(k / 2)`.

4. **Threshold and denominator in `claim:ptwise-lb` (`SSS-I.tex:485–488`) and
   `thm:sbpn-vs-uniform` (`SSS-I.tex:229–231`, `arXiv:2405.13143`)**:
   Because `distAlpha` uses degree `2 k`, the Krawtchouk lower bound requires
   `|1^T x| ≥ 2 √(2 k (n - 2 k))` (or `2 √(2 k n)`), rather than `2 √(k n)`: at
   `n = 42, k = 6, w = 5`, we have `42 - 2 · 5 = 32 ≥ 2 √(6 · 42)`, yet
   `K_42(12, 5) = -467976 < 0` (`claim_ptwise_lb_counterexample`), so `D_α(x) < U(x)` for every
   `α > 0`. Using the sharp threshold `2 √(2 k (n - 2 k))` and denominator `8 k n`,
   `distAlpha_ptwise_lb` and `sbpn_vs_uniform` hold unconditionally for all `32 k ≤ n`.

5. **Parameters and Boolean-test quantifier order in `claim:OZ-distinguish`
   (`SSS-I.tex:544–558`) and `thm:sbpn-vs-k-wise` (`SSS-I.tex:247–254`, `arXiv:2405.13143`)**:
   - In `claim:OZ-distinguish` (L554), `D_α` itself is `(2 k - 1)`-wise (hence `k`-wise) uniform,
     so taking `Q = D_α` gives advantage `0` (`claim_OZ_distinguish_kwise_counterexample` at
     `n = 2, k = 1`). The bound holds for all `(2 k)`-wise uniform `Q` with
     `β = 1 / (100 * log (1 / α))` (whereas `SSS-I.tex:551` states `100 / log(1 / α)`;
     `distAlpha_oz_distinguish`).
   - In `thm:sbpn-vs-k-wise` (L252), `log (1 / (2 ρ))` is non-positive for `ρ ≥ 1 / 2`; using
     `log (2 / ρ)` keeps the bound well-defined for all `ρ ∈ (0, 1]`.
   - Moreover, for deterministic Boolean symmetric tests `f : {-1, 1}^n → {0, 1}`, the uniform
     quantifier order `∃ f, ∀ (2 k)-wise Q` does not hold at small parameters: at
     `n = 4, k = 1, ρ = 1 / 256`, for every distribution `D` and every symmetric Boolean `f`, at
     least one of uniform, even-parity, or odd-parity (all `2`-wise uniform) satisfies
     `𝔼[f(D · N_ρ)] ≤ 𝔼[f(Q)]` (`sbpn_vs_kwise_bool_uniform_counterexample`). Both sharp
     statements hold unconditionally: a single symmetric `[0, 1]`-valued test simultaneous over all
     `(2 k)`-wise uniform `Q` (`sbpn_vs_kwise_real`), and a deterministic symmetric Boolean test
     for each `(2 k)`-wise uniform `Q` (`sbpn_vs_kwise_bool`).

6. **Near-`1` noise regime in `cor:thr-thr-const-advant` (`SSS-I.tex:264–268`, `arXiv:2405.13143`)**:
   Because `log_{1/ρ} n → +∞` as `ρ → 1⁻`, for any `c > 0` and `n ≥ 2` there exists `ρ ∈ (0, 1)`
   such that every `n ^ (-c * log_{1/ρ} n)`-biased distribution has statistical distance `< 1 / 3`
   from uniform by Vazirani's XOR lemma (`thr_thr_rho_near_one_counterexample`). Replacing the
   logarithm base by `2 / ρ` yields `thr_thr_const_advant` for all `ρ ∈ (0, 1]`, which implies
   the exact literal `n ^ (-c * log_{1/ρ} n)` bias on `ρ ∈ (0, 1 / 2]`
   (`thr_thr_const_advant_literal_half`).

7. **Bias exponent in `thm:shifted-sym-bias` (`SSS-I.tex:968–977`, `arXiv:2405.13143`)**:
   The proof in `SSS-I.tex:1002,1054` establishes the bias term `(e^3 n / (2 k))^k * ε`, whereas
   the theorem display at L975 writes exponent `k / 2`. At `k = 1`, the literal `k / 2` exponent
   fails for every constant `C > 0` on the symmetric `p^2`-biased mixture
   `(1 / 2) N_p + (1 / 2) N_{-p}` with a moderately unbalanced shift
   (`shifted_sym_bias_odd_k1_counterexample`). Theorem `shifted_sym_bias` proves the sharp bound
   with exact constant `11` and bias term `(e^3 n / (2 k))^k * ε` for all `k ≥ 1, n ≥ 1`, which
   directly implies `thm:shifted-sym-bias-special`, `cor:shifted-sym-bias-special`, and
   `thm:sym-xor-sym-fools-any`.

## Proof Notes

- `thm:improve-Bazzi` (`SSS-I.tex:343–350`): the exact literal bound `6 * (k / n)^((k - 1) / 4)`
  is proved unconditionally in `typical_shift_fools_symmetric` via a three-region Krawtchouk
  analysis.
- `cor:ac0-const-advant` (`SSS-I.tex:295–297`): the exact literal bias
  `n ^ (-c_ρ * log₂ (log₂ n))` and polynomial-size constant-depth `AC⁰` circuit (AND/OR depth
  at most `3`, total depth at most `4`) are proved in `ac0_const_advant` using block length
  `b = ⌈(log₂ n)^2⌉`, `k = ⌊c₁(ρ) log₂ n⌋`, and the depth-`3` symmetric-function formulas
  (`Cslib.Circuits.Boolean.AltFormula.exists_of_isSymmetric_depth_three`).
- `claim:shifted-sym-bias-lb` (`SSS-I.tex:981–984`): the exact literal claim is proved for all
  `m ≥ 3, n ≥ 1` in `shifted_sym_bias_lb` using the odd modulus `M = 2 m - 1` (avoiding the
  full-parity bias `1` on `S = [n]` that occurs for `wt x ≡ 0 (mod m)` when `m` is even).
