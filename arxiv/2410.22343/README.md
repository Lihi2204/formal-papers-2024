# Series Associated with a Forgotten Identity of Nörlund (`arXiv:2410.22343v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every compiled theorem, lemma, corollary, and remark from Kunle Adegoke and
Robert Frontczak, *Series associated with a forgotten identity of Nörlund* (`arXiv:2410.22343v1`).

## Source & Attribution

- **Title**: *Series associated with a forgotten identity of Nörlund*
- **Author(s)**: Kunle Adegoke, Robert Frontczak
- **Copyright**: Copyright © 2024 Kunle Adegoke, Robert Frontczak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.22343 (`arXiv:2410.22343v1`); arXiv math.GM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

* **Axioms**: Every theorem, lemma, corollary, and counterexample in this formalization is proved
  with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
* **Domain repairs**: Six general complex-variable identities in Sections 2–3 omit
  pole-exclusion or convergence half-plane hypotheses in the compiled preprint (`arXiv:2410.22343v1`).
  Each general theorem is proved with its sharp repaired domain condition, and literal pole or
  divergence counterexamples are verified in [`Errata.lean`](Papers/arxiv_2410_22343/Errata.lean) (together with joint
  non-vacuity witnesses at `z = 3/2`, `h = 1/3`, `r = 1/3`). All integer/half-integer
  specializations in the paper are proved unconditionally as stated. See [Formalization Notes](#formalization-notes).
* **Shared upstream infrastructure**: Built on canonical `Mathlib` special functions (`Complex.Gamma`,
  `Complex.digamma`, `riemannZeta`, `Real.goldenRatio`), `TauCeti` Catalan identities, and
  paper-independent `PaperLib` modules (`PaperLib.NumberTheory.Harmonic.{Defs,OddHarmonic}`,
  `PaperLib.NumberTheory.Hyperharmonic.Analytic`,
  `PaperLib.Analysis.SpecialFunctions.{Polygamma,GammaBinomial,ComplexHarmonic,NorlundDigamma,NorlundTrigamma}`).

## Module Map

| Module | Contents |
| :--- | :--- |
| [`../arxiv_2410_22343.lean`](Papers/arxiv_2410_22343/) | Root umbrella re-exporting all modules of the paper formalization |
| [`Defs.lean`](Papers/arxiv_2410_22343/Defs.lean) | Domain regularity helpers, Lemma 1, Lemma 2, and half-integer `Complex.gammaChoose` identities |
| [`PiSeries.lean`](Papers/arxiv_2410_22343/PiSeries.lean) | Theorem 1 (`k ≥ 2`, incl. `k = 2`, and equations (6)–(9)), Theorem 2 (equation (10)), and `z = 1/3, 1/4, 1/5` (equation (11)) specializations |
| [`CatalanSeries.lean`](Papers/arxiv_2410_22343/CatalanSeries.lean) | Theorems 3, 4, 5, Corollary 6, and the remark following Corollary 6 (`z = 1` comparison) |
| [`CatalanHarmonicSeries.lean`](Papers/arxiv_2410_22343/CatalanHarmonicSeries.lean) | Theorem 7 (general identity and `z = 1, 2, 3/2` specializations) and Theorem 8 (general identity and `z = 1, 3/2` specializations) |
| [`BinomialOddHarmonicSeries.lean`](Papers/arxiv_2410_22343/BinomialOddHarmonicSeries.lean) | Theorem 9, the half-integer binomial identity in the proof of Corollary 10, Corollary 10, Theorem 11, and the `h = 0, 1` specializations |
| [`CentralBinomialSeries.lean`](Papers/arxiv_2410_22343/CentralBinomialSeries.lean) | Section 3 central binomial and Catalan series: Theorems 12, 13, 14, and 15 (including the intermediate complex identities in the proofs of Theorems 12 and 14) |
| [`Errata.lean`](Papers/arxiv_2410_22343/Errata.lean) | Literal divergence/pole counterexamples for the 6 missing-domain claims and joint non-vacuity witnesses |
| [Formalization Notes](#formalization-notes) | Detailed catalogue of statement discrepancies, counterexamples, and typographical notes |

## Source Correspondence

| Source Location (`main.tex`, `arXiv:2410.22343v1`) | Main Lean Declarations (`Papers.arxiv_2410_22343.*`) | Notes |
| :--- | :--- | :--- |
| Equations (3) (L124–126) and (12) (L249–251) | `Complex.hasSum_norlundDigamma`, `Complex.analyticHarmonic_add_sub_analyticHarmonic_eq_tsum` | Proved in `PaperLib.Analysis.SpecialFunctions.NorlundDigamma` |
| Theorem 1 & equations (6)–(9) (L194–212, L169) | `thm_series_pi`, `summable_series_pi`, `pi_id1`–`pi_id4` | Full range `k ≥ 2` incl. `k = 2`; `PiSeries.lean` |
| Theorem 2 (equations (10)–(11)) & `z = 1/3, 1/4, 1/5` (L222–231, L172) | `thm2_series_pi`, `thm2_series_pi_of_real`, `thm2_series_pi_one_third`, `thm2_series_pi_one_fourth`, `pi_id_one_fifth` | Golden-ratio series at `z = 1/5`; `PiSeries.lean` |
| Lemma 1 (L253–261) | `harmonic_nat_sub_half`, `genHarmonic_two_nat_sub_half`, `genHarmonic_three_neg_half`, `genHarmonic_succ_nat_sub_half_sub` | `Defs.lean` |
| Lemma 2 (L263–269) | `gamma_add_half_eq`, `gamma_add_half_ne_zero`, `gamma_neg_nat_sub_half` | Repaired non-pole hypothesis + `erratum_lem_iyajmzy_pole` |
| Theorem 3 (L271–287) | `cat_series1_general`, `cat_series1_one`, `cat_series1_two` (+ `*_tsum`) | Repaired `-(1/2) < z.re` + `erratum_cat_series1_diverges` |
| Theorem 4 (L302–315, L319–320) | `cat_series2_diff`, `cat_series2_general`, `cat_series2_oddHarmonic`, `cat_series2_harmonic` (+ `*_tsum`) | Repaired `-(1/2) < z.re` + `erratum_cat_series2_diverges` |
| Theorem 5 (L326–338) | `cat_series3_general`, `cat_series3_one`, `cat_series3_two` (+ `*_tsum`) | Repaired `1/2 < z.re` + `erratum_cat_series3_diverges{_zero,}` |
| Corollary 6 & Remark (L343–358) | `cat_series4_general`, `cat_series4_remark`, `cat_series4_remark_eq_cat_series3_two` | Repaired `1/2 < z.re` + `erratum_cat_series4_diverges` |
| Theorem 7 (L360–377) | `cat_series5_general`, `cat_series5_one`, `cat_series5_two`, `cat_series5_oddHarmonic` (+ `*_tsum`) | Repaired `1/2 < z.re` + `erratum_cat_series5_diverges` |
| Theorem 8 & note (L383–406) | `cat_series6_general`, `cat_series6_one{,_shift}`, `cat_series6_oddHarmonic{_nat,}`, `gammaChoose_nat_add_three_halves` | Repaired `1/2 < z.re` + `erratum_cat_series6_diverges` |
| Theorem 9 (L410–423, L176–177) | `inv_centralBinom_sq_series`, `inv_odd_mul_succ_series`, `binomial_centralBinom_series` (+ `tsum_*`) | Repaired `-(1/2) < h.re` + `erratum_giggzhv_diverges` |
| Corollary 10 & half-integer binomial identity in its proof (L444–460) | `binomial_oddHarmonic_const_series`, `gammaChoose_nat_add_half_eq_of_{ge,le}` | `BinomialOddHarmonicSeries.lean` |
| Theorem 11 & `h = 0, 1` cases (L470–499, L181–184) | `binomial_oddHarmonic_series_diff`, `binomial_oddHarmonic_series`, `oddHarmonic_div_succ_mul_two_mul_add_one_series`, `inv_succ_mul_two_mul_add_one_sq_series`, `oddHarmonic_sub_one_div_series{_shift,}` | Preview index typo L183 documented in `README.md#formalization-notes` |
| Theorem 12 & intermediate identities in its proof (L501–540) | `eq_z7cdm1p`, `centralBinom_inv_series{,_one}`, `gammaChoose_nat_sub_half` | Repaired `1/2 < z.re` + `erratum_z7cdm1p_diverges` |
| Theorem 13 & differentiated display in its proof (L542–565) | `centralBinom_oddHarmonic_series_diff`, `centralBinom_oddHarmonic_series{,_one}` | `CentralBinomialSeries.lean` |
| Theorem 14 & intermediate identity in its proof (L567–580) | `eq_pp9z2ev`, `catalan_centralBinom_series` (+ `*_tsum`) | Repaired `0 < z.re`, `z ≠ 1/2` + `erratum_pp9z2ev_diverges` |
| Theorem 15 & Remark (L582–605) | `thm_CO_xyz_diff`, `thm_CO_xyz`, `thm_CO_xyz_one`, `thm_CO_xyz_one_oddHarmonic`, `thm_CO_xyz_one_eq_cat_series2_oddHarmonic` | `CentralBinomialSeries.lean` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2410_22343
lake exe axioms --module Papers.arxiv_2410_22343
```

## Formalization Notes

This section records statement discrepancies identified while formalizing Kunle Adegoke and
Robert Frontczak, *Series associated with a forgotten identity of Nörlund* (`arXiv:2410.22343v1`,
`main.tex`). Every discrepancy below is a missing convergence,
pole-exclusion, or typographical index condition: each literal point counterexample is verified in
[`Papers/arxiv_2410_22343/Errata.lean`](Papers/arxiv_2410_22343/Errata.lean) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), and the repaired general identities are proved in full together
with all downstream specializations.

### Summary of Statement Discrepancies

### 1. Missing pole-exclusion hypothesis in Lemma 2 (`main.tex:266`)

* **Compiled source statement** (Lemma 2, part 1, `main.tex:266`, `arXiv:2410.22343v1`):
  `(r - 1/2)! = √π / 2^(2r) * binom(2r, r) * r!` for `r ∈ ℂ \ ℤ⁻`.
* **Discrepancy**: Excluding only negative integers `r ∈ ℤ⁻` leaves negative odd half-integers
  `r = -1/2, -3/2, ...` (`2r ∈ ℤ⁻`), where `Γ(r + 1/2)` and `Γ(2r + 1)` both hit simple poles.
* **Verified counterexample (`Errata.lean`)**:
  `Papers.arxiv_2410_22343.erratum_lem_iyajmzy_pole` proves at `r = -1/2` that
  `∀ k : ℤ, k < 0 → (-1/2 : ℂ) ≠ k`, while `Complex.Gamma` fails to be differentiable at
  `(-1/2) + 1/2 = 0` and `w ↦ Complex.Gamma (2 * w + 1)` fails to be differentiable at `-1/2`.
* **Repaired formalization (`Defs.lean`)**:
  `Papers.arxiv_2410_22343.gamma_add_half_ne_zero` enforces `∀ k : ℕ, 2 * r + 1 + k ≠ 0`, ensuring
  both `Complex.Gamma (r + 1/2)` and `Complex.Gamma (2 * r + 1)` are regular and nonzero; under
  totalized `Complex.Gamma`, `Papers.arxiv_2410_22343.gamma_add_half_eq` holds whenever
  `∀ k : ℕ, r + 1 + k ≠ 0` (both sides evaluate to `0` at poles).

### 2. Missing convergence half-plane `Re(z) > -1/2` in Theorems 3 and 4 (`main.tex:279–282`, `310–314`)

* **Compiled source statements** (general identities of Theorem 3, `main.tex:279–282`, and Theorem 4,
  `main.tex:310–314`, `arXiv:2410.22343v1`): state `0 ≠ z ∈ ℂ \ ℤ⁻` and `2z ∉ ℤ⁻`.
* **Discrepancy**: Because the proof sets `h = 1/2` in Nörlund's identity (3) (which
  requires `Re(z + h) > 0`), convergence requires `Re(z) > -1/2`. Since the `n`-th term has
  magnitude `Θ(n^(-Re(z) - 3/2))` (with an extra `log n` factor in Theorem 4), both series
  diverge for `Re(z) ≤ -1/2` (even though the terms still tend to `0` on `-3/2 < Re(z) ≤ -1/2`,
  failing to tend to `0` once `Re(z) ≤ -3/2`, such as at `z = -7/4`).
* **Verified counterexamples (`Errata.lean`)**:
  At `z = -7/4` (which satisfies `z ≠ 0`, `z ∉ ℤ⁻`, and `2z ∉ ℤ⁻`):
  - `Papers.arxiv_2410_22343.erratum_cat_series1_diverges` proves `¬ Summable` and `¬ HasSum`
    for the general identity of Theorem 3.
  - `Papers.arxiv_2410_22343.erratum_cat_series2_diverges` proves `¬ Summable` and `¬ HasSum`
    for the general identity of Theorem 4.
* **Repaired formalization (`CatalanSeries.lean`)**:
  `Papers.arxiv_2410_22343.cat_series1_general`, `Papers.arxiv_2410_22343.cat_series2_diff`,
  and `Papers.arxiv_2410_22343.cat_series2_general` require `-(1 / 2 : ℝ) < z.re` and `z ≠ 0`.

### 3. Missing convergence half-plane `Re(z) > 1/2` (and `z ∉ ℤ_{≤ 0}`) in Theorems 5, 7, 8 and Corollary 6 (`main.tex:334–337`, `344–347`, `361–365`, `384–389`)

* **Compiled source statements** (general identities of Theorem 5, `main.tex:334–337`; Corollary 6,
  `main.tex:344–347`; Theorem 7, `main.tex:361–365`; and Theorem 8, `main.tex:384–389`,
  `arXiv:2410.22343v1`): state only `z - 3/2 ∉ ℤ⁻`.
* **Discrepancy**: Setting `h = -1/2` in equation (3) requires `Re(z - 1/2) > 0`, i.e.,
  `Re(z) > 1/2` (which also rules out `z = 0` and negative integers). At `z = 0`, Theorem 5
  gives the divergent series `∑ (2n + 1) C_n / 2^(2n)` (terms asymptotic to `2 / √(π n)`); for
  `Re(z) ≤ 1/2` off poles, all four series diverge.
* **Verified counterexamples (`Errata.lean`)**:
  - `Papers.arxiv_2410_22343.erratum_cat_series3_diverges_zero`: at `z = 0`, proves
    `(0 : ℂ) - 3/2 ∉ ℤ⁻` while the general series of Theorem 5 has `¬ Summable` and `¬ HasSum`.
  - At `z = -3/4` (where `z - 3/2 = -9/4 ∉ ℤ⁻` and `z ∉ ℤ⁻`):
    `Papers.arxiv_2410_22343.erratum_cat_series3_diverges`,
    `Papers.arxiv_2410_22343.erratum_cat_series4_diverges`,
    `Papers.arxiv_2410_22343.erratum_cat_series5_diverges`, and
    `Papers.arxiv_2410_22343.erratum_cat_series6_diverges` prove `¬ Summable` and `¬ HasSum`
    for the general series of Theorem 5, Corollary 6, Theorem 7, and Theorem 8.
* **Repaired formalization (`CatalanSeries.lean`, `CatalanHarmonicSeries.lean`)**:
  `Papers.arxiv_2410_22343.cat_series3_general`, `Papers.arxiv_2410_22343.cat_series4_general`,
  `Papers.arxiv_2410_22343.cat_series5_general`, and
  `Papers.arxiv_2410_22343.cat_series6_general` require `(1 / 2 : ℝ) < z.re`.

### 4. Missing convergence half-plane `Re(h) > -1/2` in Theorem 9 (`main.tex:418–422`, `176–177`)

* **Compiled source statement** (general identity of Theorem 9, `main.tex:418–422`, and Section 1
  preview `main.tex:176–177`, `arXiv:2410.22343v1`): states `h ∉ ℤ` and `2h ∉ ℤ⁻`.
* **Discrepancy**: Substituting `z = 1/2` in equation (12) requires `Re(1/2 + h) > 0`, i.e.,
  `Re(h) > -1/2`. Since the `n`-th term has magnitude `Θ(n^(-Re(h) - 3/2))`, the series diverges
  for `Re(h) ≤ -1/2` (even though the terms still tend to `0` on `-3/2 < Re(h) ≤ -1/2`, failing
  to decay to `0` once `Re(h) ≤ -3/2`, such as at `h = -9/4`).
* **Verified counterexample (`Errata.lean`)**:
  `Papers.arxiv_2410_22343.erratum_giggzhv_diverges` proves at `h = -9/4` that `h ∉ ℤ` and
  `2h ∉ ℤ⁻`, while the general series of Theorem 9 has `¬ Summable` and `¬ HasSum`.
* **Repaired formalization (`BinomialOddHarmonicSeries.lean`)**:
  `Papers.arxiv_2410_22343.binomial_centralBinom_series` and
  `Papers.arxiv_2410_22343.binomial_oddHarmonic_series_diff` require `-(1 / 2 : ℝ) < h.re` and
  `∀ k : ℤ, h ≠ k`.

### 5. Missing convergence half-plane `Re(z) > 1/2` in the proof of Theorem 12 (`main.tex:532–535`)

* **Compiled source statement** (intermediate complex identity in the proof of Theorem 12,
  `main.tex:532–535`, `arXiv:2410.22343v1`): states `z ∈ ℂ \ ℤ⁻` with `2z ∉ ℤ⁻`, `z ≠ 0`, and
  `z ≠ 1/2`.
* **Discrepancy**: Replacing `z` with `z - 1/2` in the `h → 0` limit of equation (12)
  requires `Re(z - 1/2) > 0`, i.e., `Re(z) > 1/2`. For `Re(z) ≤ 1/2`, the series diverges.
* **Verified counterexample (`Errata.lean`)**:
  `Papers.arxiv_2410_22343.erratum_z7cdm1p_diverges` proves at `z = -3/4` that `z ∉ ℤ⁻`,
  `2z ∉ ℤ⁻`, `z ≠ 0`, and `z ≠ 1/2`, while the intermediate series in the proof of Theorem 12 has
  `¬ Summable` and `¬ HasSum`.
* **Repaired formalization (`CentralBinomialSeries.lean`)**:
  `Papers.arxiv_2410_22343.eq_z7cdm1p` and
  `Papers.arxiv_2410_22343.centralBinom_oddHarmonic_series_diff` require `(1 / 2 : ℝ) < z.re`.

### 6. Omitted domain clause (`Re(z) > 0` and `z ≠ 1/2`) in the proof of Theorem 14 (`main.tex:575–578`)

* **Compiled source statement** (intermediate complex identity in the proof of Theorem 14,
  `main.tex:575–578`, `arXiv:2410.22343v1`): omits an explicit domain clause on `z` (and even under
  the preceding clause `z ∈ ℂ \ ℤ⁻`, `2z ∉ ℤ⁻`, `z ≠ 0`, `z ≠ 1/2` from `main.tex:535`,
  convergence requires `Re(z) > 0`).
* **Discrepancy**: Setting `h = 1/2` and `z ↦ z - 1/2` in equation (12) requires `Re(z) > 0`
  and `z - 1/2 ∉ ℤ_{≤ 0}` (i.e. `z ≠ 1/2` when `Re(z) > 0`; at `z = 1/2`, `H_{z - 3/2} = H_{-1}`
  has a simple pole and `\binom{-1}{-1/2}_Γ = Γ(0) / Γ(1/2)^2` also has a simple pole whose
  reciprocal vanishes and cancels the pole of `H_{-1}` in the limit, while evaluating to `0` only
  under Lean's totalized convention `Complex.Gamma 0 = 0`). For `Re(z) ≤ 0`, the series diverges.
* **Verified counterexample (`Errata.lean`)**:
  `Papers.arxiv_2410_22343.erratum_pp9z2ev_diverges` proves at `z = -5/4` that `z ∉ ℤ⁻`,
  `2z ∉ ℤ⁻`, `z ≠ 0`, and `z ≠ 1/2`, while the intermediate series in the proof of Theorem 14 has
  `¬ Summable` and `¬ HasSum`.
* **Repaired formalization (`CentralBinomialSeries.lean`)**:
  `Papers.arxiv_2410_22343.eq_pp9z2ev` and `Papers.arxiv_2410_22343.thm_CO_xyz_diff` require
  `(0 : ℝ) < z.re` and `z ≠ 1 / 2`.

### Joint Repaired-Domain Non-Vacuity Witnesses

* `Papers.arxiv_2410_22343.nonvacuity_repaired_domains` and
  `Papers.arxiv_2410_22343.nonvacuity_repaired_series_converge` (`Errata.lean`) jointly witness all
  repaired domain hypotheses and series convergence on `z = 3/2`, `h = 1/3`, `r = 1/3`.

### Typographical and Algebraic Simplification Notes

* **Preview index typo in Theorem 11** (`main.tex:183` vs. `main.tex:475`): Inside the finite
  sum `∑_{n=0}^{h-1}` in the Section 1 preview (`main.tex:183`), the numerator prints `O_{n - h}`
  (negative index for `n < h`), whereas Theorem 11 (`main.tex:475`)
  correctly prints `O_{h - n}`. `Papers.arxiv_2410_22343.binomial_oddHarmonic_series` follows
  Theorem 11 (`main.tex:475`).
* **Cancelling `H_{z - 1}` terms in differentiated displays** (`main.tex:558–563`, `595–598`): Both
  intermediate differentiated displays in the proofs of Theorems 13 and 15 contain cancelling
  `H_{z - 1}` terms on the right-hand side
  (`+ z / binom(z - 3/2, z - 1) * ... * (-H_{z - 1}) + z H_{z - 1} / ...` at `main.tex:560–561`,
  and `- 2z (H_{z - 1} - H_{z - 3/2})^2 + 2z H_{z - 1} (H_{z - 1} - H_{z - 3/2})` at
  `main.tex:596–597`). `Papers.arxiv_2410_22343.centralBinom_oddHarmonic_series_diff` and
  `Papers.arxiv_2410_22343.thm_CO_xyz_diff` state the algebraically equivalent simplified forms.
