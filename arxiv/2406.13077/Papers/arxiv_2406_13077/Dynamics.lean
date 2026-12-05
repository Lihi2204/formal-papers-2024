module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiyoshi Sogo, "An extension of Gauss's
   arithmetic-geometric mean (AGM) to three variables iteration scheme", arXiv:2406.13077,
   https://arxiv.org/abs/2406.13077v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_13077.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Monotonicity, Convergence, and Benchmark Bounds for Sogo's Three-Variable AGM

This module establishes the dynamical properties, convergence to a common positive limit,
functional equations, Gauss AGM specialization, and benchmark numerical verification for Sogo's
three-variable arithmetic-geometric mean iteration under standard Lean axioms.

## Main definitions and results

* `sogoStep_fst_div_sq`, `sogoStep_snd_fst_div_sq`, `sogoStep_snd_snd_div_sq`: rational
  expressions for `(a₁ / a) ^ 2`, `(b₁ / a) ^ 2`, and `(c₁ / a) ^ 2` in terms of `sogoXi` and
  `sogoEta`.
* `sogoStep_fst_lt`, `lt_sogoStep_snd_fst`, `sogoNextKappa_add_sogoNextLambda_lt`,
  `sogoIter_fst_strictAnti`, `sogoIter_snd_fst_strictMono`: strict step inequalities proved via
  explicit positive Bernstein expansions, yielding strict antitonicity of `aₙ` and strict
  monotonicity of `bₙ`.
* `sogoMean`: common limit `M(a₀, b₀, c₀)` of `(aₙ, bₙ)` as `n → ∞`, with convergence of
  `(κₙ, λₙ) → (0, 0)`, `(aₙ, bₙ, cₙ) → (M, M, 0)`, `iInf`/`iSup` characterizations, strict
  bracketing `bₙ < M < aₙ`, shift invariance `sogoMean_sogoStep`, scale homogeneity
  `sogoMean_mul_left`, and specialization `sogoMean a₀ b₀ 0 = gaussAgm a₀ b₀`.
* `sogo_benchmark_domain`, `sogoIter_three_benchmark_bounds`, `sogoMean_benchmark_approx`:
  certified rational interval bounds at `(1, 1 / 2, 1 / 5)` verifying
  `|M(1, 1 / 2, 1 / 5) - 0.725092| < 10⁻⁶` and matching accuracy at the tenth iterate.

## Source correspondence

* Convergence announcement and properties (`\label{Result}` and Section 2.1): `sogoMean`,
  `tendsto_sogoIter_fst`, `tendsto_sogoIter_snd_fst`, `tendsto_sogoIter_snd_snd`,
  `sogoIter_snd_fst_lt_sogoMean_lt_fst`, `sogoMean_sogoStep`, `sogoMean_zero_right`.
* Numerical benchmark `(a₀, b₀, c₀) = (1, 0.5, 0.2)`: `sogo_benchmark_domain`,
  `sogoIter_three_benchmark_bounds`, `sogoMean_benchmark_approx`, `sogoIter_ten_snd_snd_lt`.
-/

public section

namespace Papers.arxiv_2406_13077

open Filter Real Topology

/-! ### Rational step square formulas and strict monotonicity -/

private lemma sogoXi_eta_denoms_ne_zero {a b c : ℝ}
    (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    1 + sogoXi a b c ≠ 0 ∧
      1 + sogoEta a b c ≠ 0 ∧
      sogoXi a b c + sogoEta a b c ≠ 0 ∧
      2 + sogoXi a b c + sogoEta a b c ≠ 0 ∧
      sogoXi a b c + sogoEta a b c + 2 * sogoXi a b c * sogoEta a b c ≠ 0 := by
  have heta0 : 0 < sogoEta a b c := sogoEta_pos hc hcb hsum
  have hxi0 : 0 < sogoXi a b c := heta0.trans (sogoEta_lt_sogoXi hc hcb hsum)
  exact ⟨by linarith, by linarith, by linarith, by linarith, by positivity⟩

/-- Rational formula for `((sogoStep a b c).1 / a) ^ 2` in terms of `sogoXi` and `sogoEta` on
`0 < c < b` and `b + c < a`. -/
theorem sogoStep_fst_div_sq {a b c : ℝ} (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    ((sogoStep a b c).1 / a) ^ 2 =
      (1 + sogoXi a b c) ^ 2 * (1 + sogoEta a b c) ^ 2 * (sogoXi a b c + sogoEta a b c) /
        (2 * (2 + sogoXi a b c + sogoEta a b c) *
          (sogoXi a b c + sogoEta a b c + 2 * sogoXi a b c * sogoEta a b c)) := by
  have hb : 0 < b := hc.trans hcb
  have ha : 0 < a := by linarith
  have heta0 : 0 < sogoEta a b c := sogoEta_pos hc hcb hsum
  have hxi0 : 0 < sogoXi a b c := heta0.trans (sogoEta_lt_sogoXi hc hcb hsum)
  have hlam₁_lt_1 : sogoNextLambda a b c < 1 :=
    (sogoNextLambda_lt_sogoNextKappa hc hcb hsum).trans (sogoNextKappa_lt_one hc hcb hsum)
  have h1lam₁_pos : 0 < 1 - sogoNextLambda a b c := sub_pos.mpr hlam₁_lt_1
  have hprod_nonneg : 0 ≤ (1 + sogoXi a b c) * (1 + sogoEta a b c) := by positivity
  obtain ⟨h1xi, h1eta, hxieta, h2xieta, hquad⟩ := sogoXi_eta_denoms_ne_zero hc hcb hsum
  rw [sogoStep_fst, sqrt_one_sub_sogoLambda_add_sqrt_one_sub_sogoKappa hc.le hb hsum.le,
    div_right_comm, mul_div_cancel_left₀ _ ha.ne', div_pow, mul_pow,
    Real.sq_sqrt hprod_nonneg, Real.sq_sqrt h1lam₁_pos.le,
    one_sub_sogoNextLambda hc hcb hsum]
  field_simp [h1xi, h1eta, hxieta, h2xieta, hquad]

/-- Rational formula for `((sogoStep a b c).2.1 / a) ^ 2` in terms of `sogoXi` and `sogoEta` on
`0 < c < b` and `b + c < a`. -/
theorem sogoStep_snd_fst_div_sq {a b c : ℝ} (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    ((sogoStep a b c).2.1 / a) ^ 2 =
      (2 + sogoXi a b c + sogoEta a b c) *
        (sogoXi a b c + sogoEta a b c + 2 * sogoXi a b c * sogoEta a b c) /
        (4 * (1 + sogoXi a b c) * (1 + sogoEta a b c)) := by
  have hκ₁_lt_1 : sogoNextKappa a b c < 1 := sogoNextKappa_lt_one hc hcb hsum
  have hlam₁_lt_1 : sogoNextLambda a b c < 1 :=
    (sogoNextLambda_lt_sogoNextKappa hc hcb hsum).trans hκ₁_lt_1
  have h1κ₁ : 0 ≤ 1 - sogoNextKappa a b c := sub_nonneg.mpr hκ₁_lt_1.le
  have h1lam₁ : 0 ≤ 1 - sogoNextLambda a b c := sub_nonneg.mpr hlam₁_lt_1.le
  obtain ⟨h1xi, h1eta, hxieta, h2xieta, hquad⟩ := sogoXi_eta_denoms_ne_zero hc hcb hsum
  rw [sogoStep_snd_fst_eq_mul_fst, mul_div_right_comm, mul_pow,
    Real.sq_sqrt (mul_nonneg h1κ₁ h1lam₁), sogoStep_fst_div_sq hc hcb hsum,
    one_sub_sogoNextKappa hc hcb hsum, one_sub_sogoNextLambda hc hcb hsum]
  field_simp [h1xi, h1eta, hxieta, h2xieta, hquad]
  ring

/-- Rational formula for `((sogoStep a b c).2.2 / a) ^ 2` in terms of `sogoXi` and `sogoEta` on
`0 < c < b` and `b + c < a`. -/
theorem sogoStep_snd_snd_div_sq {a b c : ℝ} (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    ((sogoStep a b c).2.2 / a) ^ 2 =
      (1 - sogoXi a b c * sogoEta a b c) ^ 2 * (sogoXi a b c - sogoEta a b c) ^ 2 /
        (4 * (1 + sogoXi a b c) * (1 + sogoEta a b c) *
          (2 + sogoXi a b c + sogoEta a b c) *
          (sogoXi a b c + sogoEta a b c + 2 * sogoXi a b c * sogoEta a b c)) := by
  have hlam₁_pos : 0 < sogoNextLambda a b c := sogoNextLambda_pos hc hcb hsum
  have hκ₁_pos : 0 < sogoNextKappa a b c :=
    hlam₁_pos.trans (sogoNextLambda_lt_sogoNextKappa hc hcb hsum)
  obtain ⟨h1xi, h1eta, hxieta, h2xieta, hquad⟩ := sogoXi_eta_denoms_ne_zero hc hcb hsum
  rw [sogoStep_snd_snd_eq_mul_fst, mul_div_right_comm, mul_pow,
    Real.sq_sqrt (mul_nonneg hκ₁_pos.le hlam₁_pos.le), sogoStep_fst_div_sq hc hcb hsum,
    sogoNextKappa_apply, sogoNextLambda_apply]
  field_simp [h1xi, h1eta, hxieta, h2xieta, hquad]
  ring

private lemma sogoXi_eta_barycentric_pos {a b c : ℝ}
    (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    0 < 1 - sogoXi a b c ∧
      0 < sogoXi a b c ∧
      0 < 1 - sogoEta a b c ∧
      0 < sogoEta a b c := by
  have hy₁ : 0 < sogoEta a b c := sogoEta_pos hc hcb hsum
  have hetaxi : sogoEta a b c < sogoXi a b c := sogoEta_lt_sogoXi hc hcb hsum
  have hxi1 : sogoXi a b c < 1 := sogoXi_lt_one hc hcb hsum
  exact ⟨sub_pos.mpr hxi1, hy₁.trans hetaxi, sub_pos.mpr (hetaxi.trans hxi1), hy₁⟩

/-- Strict decrease `(sogoStep a b c).1 < a` on `0 < c < b` and `b + c < a`. -/
theorem sogoStep_fst_lt {a b c : ℝ} (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    (sogoStep a b c).1 < a := by
  have ha : 0 < a := by linarith
  obtain ⟨hc₁, hcb₁, hba₁, _⟩ := sogoStep_domain hc hcb hsum
  have ha₁ : 0 < (sogoStep a b c).1 := (hc₁.trans hcb₁).trans hba₁
  obtain ⟨hx₀, hx₁, hy₀, hy₁⟩ := sogoXi_eta_barycentric_pos hc hcb hsum
  let ξ := sogoXi a b c
  let η := sogoEta a b c
  have hbern :
      2 * (2 + ξ + η) * (ξ + η + 2 * ξ * η) - (1 + ξ) ^ 2 * (1 + η) ^ 2 * (ξ + η) =
        3 * (1 - ξ) ^ 3 * (1 - η) ^ 2 * η + 6 * (1 - ξ) ^ 3 * (1 - η) * η ^ 2 +
          2 * (1 - ξ) ^ 3 * η ^ 3 + 3 * (1 - ξ) ^ 2 * ξ * (1 - η) ^ 3 +
          26 * (1 - ξ) ^ 2 * ξ * (1 - η) ^ 2 * η + 42 * (1 - ξ) ^ 2 * ξ * (1 - η) * η ^ 2 +
          14 * (1 - ξ) ^ 2 * ξ * η ^ 3 + 6 * (1 - ξ) * ξ ^ 2 * (1 - η) ^ 3 +
          42 * (1 - ξ) * ξ ^ 2 * (1 - η) ^ 2 * η + 60 * (1 - ξ) * ξ ^ 2 * (1 - η) * η ^ 2 +
          16 * (1 - ξ) * ξ ^ 2 * η ^ 3 + 2 * ξ ^ 3 * (1 - η) ^ 3 +
          14 * ξ ^ 3 * (1 - η) ^ 2 * η + 16 * ξ ^ 3 * (1 - η) * η ^ 2 := by
    ring
  have hdiff_pos :
      0 < 2 * (2 + ξ + η) * (ξ + η + 2 * ξ * η) -
        (1 + ξ) ^ 2 * (1 + η) ^ 2 * (ξ + η) := by
    rw [hbern]
    dsimp only [ξ, η]
    positivity
  have hden_pos : 0 < 2 * (2 + ξ + η) * (ξ + η + 2 * ξ * η) := by
    dsimp only [ξ, η]
    positivity
  have hsq_lt : ((sogoStep a b c).1 / a) ^ 2 < 1 := by
    rw [sogoStep_fst_div_sq hc hcb hsum]
    dsimp only [ξ, η] at hdiff_pos hden_pos
    exact (div_lt_one hden_pos).mpr (by linarith)
  have hdiv_nonneg : 0 ≤ (sogoStep a b c).1 / a := (div_pos ha₁ ha).le
  have hdiv_lt : (sogoStep a b c).1 / a < 1 := (sq_lt_one_iff₀ hdiv_nonneg).mp hsq_lt
  exact (div_lt_one ha).mp hdiv_lt

/-- Strict increase `b < (sogoStep a b c).2.1` on `0 < c < b` and `b + c < a`. -/
theorem lt_sogoStep_snd_fst {a b c : ℝ} (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    b < (sogoStep a b c).2.1 := by
  have hb : 0 < b := hc.trans hcb
  have ha : 0 < a := by linarith
  obtain ⟨hc₁, hcb₁, _⟩ := sogoStep_domain hc hcb hsum
  have hb₁ : 0 < (sogoStep a b c).2.1 := hc₁.trans hcb₁
  obtain ⟨hx₀, hx₁, hy₀, hy₁⟩ := sogoXi_eta_barycentric_pos hc hcb hsum
  let ξ := sogoXi a b c
  let η := sogoEta a b c
  have hbern :
      (2 + ξ + η) * (ξ + η + 2 * ξ * η) - (ξ + η) ^ 2 * (1 + ξ) * (1 + η) =
        2 * (1 - ξ) ^ 3 * (1 - η) ^ 2 * η + 4 * (1 - ξ) ^ 3 * (1 - η) * η ^ 2 +
          (1 - ξ) ^ 3 * η ^ 3 + 2 * (1 - ξ) ^ 2 * ξ * (1 - η) ^ 3 +
          16 * (1 - ξ) ^ 2 * ξ * (1 - η) ^ 2 * η + 25 * (1 - ξ) ^ 2 * ξ * (1 - η) * η ^ 2 +
          7 * (1 - ξ) ^ 2 * ξ * η ^ 3 + 4 * (1 - ξ) * ξ ^ 2 * (1 - η) ^ 3 +
          25 * (1 - ξ) * ξ ^ 2 * (1 - η) ^ 2 * η + 34 * (1 - ξ) * ξ ^ 2 * (1 - η) * η ^ 2 +
          8 * (1 - ξ) * ξ ^ 2 * η ^ 3 + ξ ^ 3 * (1 - η) ^ 3 +
          7 * ξ ^ 3 * (1 - η) ^ 2 * η + 8 * ξ ^ 3 * (1 - η) * η ^ 2 := by
    ring
  have hdiff_pos :
      0 < (2 + ξ + η) * (ξ + η + 2 * ξ * η) - (ξ + η) ^ 2 * (1 + ξ) * (1 + η) := by
    rw [hbern]
    dsimp only [ξ, η]
    positivity
  obtain ⟨h1xi, h1eta, _⟩ := sogoXi_eta_denoms_ne_zero hc hcb hsum
  have hba_sq :
      (b / a) ^ 2 = (ξ + η) ^ 2 * (1 + ξ) * (1 + η) / (4 * (1 + ξ) * (1 + η)) := by
    have hsum_eq : ξ + η = 2 * (b / a) := by
      dsimp only [ξ, η]
      rw [sogoXi_apply, sogoEta_apply]
      ring
    rw [hsum_eq]
    dsimp only [ξ, η]
    field_simp [h1xi, h1eta]
    ring
  have hden_pos : 0 < 4 * (1 + ξ) * (1 + η) := by
    dsimp only [ξ, η]
    positivity
  have hsq_lt : (b / a) ^ 2 < ((sogoStep a b c).2.1 / a) ^ 2 := by
    rw [hba_sq, sogoStep_snd_fst_div_sq hc hcb hsum]
    dsimp only [ξ, η] at hdiff_pos hden_pos ⊢
    exact div_lt_div_of_pos_right (by linarith) hden_pos
  have hdiv_lt : b / a < (sogoStep a b c).2.1 / a :=
    (sq_lt_sq₀ (div_pos hb ha).le (div_pos hb₁ ha).le).mp hsq_lt
  exact (div_lt_div_iff_of_pos_right ha).mp hdiv_lt

/-- Strict decrease of the modulus sum `κ₁ + λ₁ < κ₀ + λ₀` on `0 < c < b` and `b + c < a`. -/
theorem sogoNextKappa_add_sogoNextLambda_lt {a b c : ℝ}
    (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    sogoNextKappa a b c + sogoNextLambda a b c < sogoKappa a b c + sogoLambda a b c := by
  obtain ⟨hx₀, hx₁, hy₀, hy₁⟩ := sogoXi_eta_barycentric_pos hc hcb hsum
  obtain ⟨h1xi, h1eta, hxieta, _⟩ := sogoXi_eta_denoms_ne_zero hc hcb hsum
  let ξ := sogoXi a b c
  let η := sogoEta a b c
  have hbern :
      2 * (1 - ξ * η) * (1 + ξ) ^ 2 * (1 + η) ^ 2 * (ξ + η) -
          2 * (1 - ξ * η) ^ 2 * (ξ + η) - (ξ - η) ^ 2 * (1 + ξ) * (1 + η) =
        3 * (1 - ξ) ^ 4 * (1 - η) ^ 2 * η ^ 2 + 7 * (1 - ξ) ^ 4 * (1 - η) * η ^ 3 +
          4 * (1 - ξ) ^ 4 * η ^ 4 + 10 * (1 - ξ) ^ 3 * ξ * (1 - η) ^ 3 * η +
          55 * (1 - ξ) ^ 3 * ξ * (1 - η) ^ 2 * η ^ 2 +
          83 * (1 - ξ) ^ 3 * ξ * (1 - η) * η ^ 3 + 36 * (1 - ξ) ^ 3 * ξ * η ^ 4 +
          3 * (1 - ξ) ^ 2 * ξ ^ 2 * (1 - η) ^ 4 +
          55 * (1 - ξ) ^ 2 * ξ ^ 2 * (1 - η) ^ 3 * η +
          206 * (1 - ξ) ^ 2 * ξ ^ 2 * (1 - η) ^ 2 * η ^ 2 +
          252 * (1 - ξ) ^ 2 * ξ ^ 2 * (1 - η) * η ^ 3 +
          88 * (1 - ξ) ^ 2 * ξ ^ 2 * η ^ 4 + 7 * (1 - ξ) * ξ ^ 3 * (1 - η) ^ 4 +
          83 * (1 - ξ) * ξ ^ 3 * (1 - η) ^ 3 * η +
          252 * (1 - ξ) * ξ ^ 3 * (1 - η) ^ 2 * η ^ 2 +
          256 * (1 - ξ) * ξ ^ 3 * (1 - η) * η ^ 3 + 64 * (1 - ξ) * ξ ^ 3 * η ^ 4 +
          4 * ξ ^ 4 * (1 - η) ^ 4 + 36 * ξ ^ 4 * (1 - η) ^ 3 * η +
          88 * ξ ^ 4 * (1 - η) ^ 2 * η ^ 2 + 64 * ξ ^ 4 * (1 - η) * η ^ 3 := by
    ring
  have hnum_pos :
      0 < 2 * (1 - ξ * η) * (1 + ξ) ^ 2 * (1 + η) ^ 2 * (ξ + η) -
        2 * (1 - ξ * η) ^ 2 * (ξ + η) - (ξ - η) ^ 2 * (1 + ξ) * (1 + η) := by
    rw [hbern]
    dsimp only [ξ, η]
    positivity
  have hden_pos : 0 < 2 * (1 + ξ) ^ 2 * (1 + η) ^ 2 * (ξ + η) := by
    dsimp only [ξ, η]
    positivity
  have hdiff_eq :
      sogoKappa a b c + sogoLambda a b c - (sogoNextKappa a b c + sogoNextLambda a b c) =
        (2 * (1 - ξ * η) * (1 + ξ) ^ 2 * (1 + η) ^ 2 * (ξ + η) -
            2 * (1 - ξ * η) ^ 2 * (ξ + η) - (ξ - η) ^ 2 * (1 + ξ) * (1 + η)) /
          (2 * (1 + ξ) ^ 2 * (1 + η) ^ 2 * (ξ + η)) := by
    rw [sogoKappa_add_sogoLambda, sogoNextKappa_apply, sogoNextLambda_apply]
    dsimp only [ξ, η]
    field_simp [h1xi, h1eta, hxieta]
    ring
  have hpos : 0 < sogoKappa a b c + sogoLambda a b c -
      (sogoNextKappa a b c + sogoNextLambda a b c) := by
    rw [hdiff_eq]
    exact div_pos hnum_pos hden_pos
  linarith

/-- Strict antitonicity of the first coordinate `(sogoIter a₀ b₀ c₀ n).1` across all `n : ℕ`. -/
theorem sogoIter_fst_strictAnti {a₀ b₀ c₀ : ℝ}
    (hc : 0 < c₀) (hcb : c₀ < b₀) (hsum : b₀ + c₀ < a₀) :
    StrictAnti (fun n ↦ (sogoIter a₀ b₀ c₀ n).1) :=
  strictAnti_nat_of_succ_lt fun n ↦ by
    obtain ⟨hcₙ, hcbₙ, _, hsumₙ⟩ := sogoIter_domain hc hcb hsum n
    rw [sogoIter_succ]
    exact sogoStep_fst_lt hcₙ hcbₙ hsumₙ

/-- Strict monotonicity of the second coordinate `(sogoIter a₀ b₀ c₀ n).2.1` across all
`n : ℕ`. -/
theorem sogoIter_snd_fst_strictMono {a₀ b₀ c₀ : ℝ}
    (hc : 0 < c₀) (hcb : c₀ < b₀) (hsum : b₀ + c₀ < a₀) :
    StrictMono (fun n ↦ (sogoIter a₀ b₀ c₀ n).2.1) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    obtain ⟨hcₙ, hcbₙ, _, hsumₙ⟩ := sogoIter_domain hc hcb hsum n
    rw [sogoIter_succ]
    exact lt_sogoStep_snd_fst hcₙ hcbₙ hsumₙ

/-! ### Convergence of moduli and iterates to `sogoMean` -/

/-- Sogo's three-variable arithmetic-geometric mean `M(a₀, b₀, c₀)`, defined as the limit of the
first-coordinate iterate sequence `(sogoIter a₀ b₀ c₀ n).1`. -/
noncomputable def sogoMean (a₀ b₀ c₀ : ℝ) : ℝ :=
  limUnder atTop (fun n ↦ (sogoIter a₀ b₀ c₀ n).1)

/-- Unapplied function equation for `sogoMean`. -/
theorem sogoMean_def :
    sogoMean = fun a₀ b₀ c₀ ↦ limUnder atTop (fun n ↦ (sogoIter a₀ b₀ c₀ n).1) := by
  rfl

/-- Applied evaluation formula for `sogoMean`. -/
theorem sogoMean_apply (a₀ b₀ c₀ : ℝ) :
    sogoMean a₀ b₀ c₀ = limUnder atTop (fun n ↦ (sogoIter a₀ b₀ c₀ n).1) := by
  rfl

private lemma sqrt_one_sub_sogoLambda_sub_sqrt_one_sub_sogoKappa_sq {a b c : ℝ}
    (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    (√(1 - sogoLambda a b c) - √(1 - sogoKappa a b c)) ^ 2 =
      (1 - sogoXi a b c) * (1 - sogoEta a b c) := by
  have hb : 0 < b := hc.trans hcb
  have ha : 0 < a := by linarith
  have hκ1 : sogoKappa a b c < 1 := sogoKappa_lt_one hc hcb hsum
  have hlam1 : sogoLambda a b c < 1 := (sogoLambda_lt_sogoKappa hc hcb hsum).trans hκ1
  have h1κ : 0 ≤ 1 - sogoKappa a b c := sub_nonneg.mpr hκ1.le
  have h1lam : 0 ≤ 1 - sogoLambda a b c := sub_nonneg.mpr hlam1.le
  have hprod :
      √(1 - sogoLambda a b c) * √(1 - sogoKappa a b c) = b / a := by
    rw [← Real.sqrt_mul h1lam, mul_comm,
      one_sub_sogoKappa_mul_one_sub_sogoLambda hc.le hb hsum.le,
      Real.sqrt_sq (div_pos hb ha).le]
  have hsum_xi_eta : sogoXi a b c + sogoEta a b c = 2 * (b / a) := by
    rw [sogoXi_apply, sogoEta_apply]
    ring
  calc
    (√(1 - sogoLambda a b c) - √(1 - sogoKappa a b c)) ^ 2
        = (1 - sogoLambda a b c) + (1 - sogoKappa a b c) -
            2 * (√(1 - sogoLambda a b c) * √(1 - sogoKappa a b c)) := by
          rw [sub_sq, Real.sq_sqrt h1lam, Real.sq_sqrt h1κ]
          ring
    _ = 2 - (sogoKappa a b c + sogoLambda a b c) - 2 * (b / a) := by
          rw [hprod]
          ring
    _ = (1 - sogoXi a b c) * (1 - sogoEta a b c) := by
      rw [sogoKappa_add_sogoLambda, ← hsum_xi_eta]
      ring

private lemma sogoNextModuli_ratio_le_sq {a b c : ℝ}
    (hc : 0 < c) (hcb : c < b) (hsum : b + c < a) :
    (sogoNextKappa a b c - sogoNextLambda a b c) / (1 - sogoNextLambda a b c) ≤
      ((sogoKappa a b c - sogoLambda a b c) / (1 - sogoLambda a b c)) ^ 2 := by
  have hb : 0 < b := hc.trans hcb
  have heta0 : 0 < sogoEta a b c := sogoEta_pos hc hcb hsum
  have hetaxi : sogoEta a b c < sogoXi a b c := sogoEta_lt_sogoXi hc hcb hsum
  have hxi0 : 0 < sogoXi a b c := heta0.trans hetaxi
  have hκ1 : sogoKappa a b c < 1 := sogoKappa_lt_one hc hcb hsum
  have hlamκ : sogoLambda a b c < sogoKappa a b c := sogoLambda_lt_sogoKappa hc hcb hsum
  have hlam1 : sogoLambda a b c < 1 := hlamκ.trans hκ1
  have h1κ_pos : 0 < 1 - sogoKappa a b c := sub_pos.mpr hκ1
  have h1lam_pos : 0 < 1 - sogoLambda a b c := sub_pos.mpr hlam1
  obtain ⟨h1xi, h1eta, hxieta, h2xieta, hquad⟩ := sogoXi_eta_denoms_ne_zero hc hcb hsum
  have hrat :
      (sogoNextKappa a b c - sogoNextLambda a b c) / (1 - sogoNextLambda a b c) =
        ((1 - sogoXi a b c) * (1 - sogoEta a b c)) /
          ((1 + sogoXi a b c) * (1 + sogoEta a b c)) := by
    have hrew :
        (sogoNextKappa a b c - sogoNextLambda a b c) / (1 - sogoNextLambda a b c) =
          1 - (1 - sogoNextKappa a b c) / (1 - sogoNextLambda a b c) := by
      have h1nl : 1 - sogoNextLambda a b c ≠ 0 :=
        (sub_pos.mpr ((sogoNextLambda_lt_sogoNextKappa hc hcb hsum).trans
          (sogoNextKappa_lt_one hc hcb hsum))).ne'
      field_simp [h1nl]
      ring
    rw [hrew, one_sub_sogoNextKappa hc hcb hsum, one_sub_sogoNextLambda hc hcb hsum]
    field_simp [h1xi, h1eta, hxieta, h2xieta, hquad]
    ring
  let u := √(1 - sogoLambda a b c)
  let v := √(1 - sogoKappa a b c)
  have hu_pos : 0 < u := Real.sqrt_pos_of_pos h1lam_pos
  have hv_pos : 0 < v := Real.sqrt_pos_of_pos h1κ_pos
  have hv_lt_u : v < u := Real.sqrt_lt_sqrt h1κ_pos.le (by linarith)
  have huv_pos : 0 < u + v := by positivity
  have hsum_sq : (u + v) ^ 2 = (1 + sogoXi a b c) * (1 + sogoEta a b c) := by
    dsimp only [u, v]
    rw [sqrt_one_sub_sogoLambda_add_sqrt_one_sub_sogoKappa hc.le hb hsum.le,
      Real.sq_sqrt (by positivity)]
  have hdiff_sq : (u - v) ^ 2 = (1 - sogoXi a b c) * (1 - sogoEta a b c) :=
    sqrt_one_sub_sogoLambda_sub_sqrt_one_sub_sogoKappa_sq hc hcb hsum
  rw [hrat, ← hdiff_sq, ← hsum_sq, ← div_pow]
  have h_r_eq : (u - v) / (u + v) = (sogoKappa a b c - sogoLambda a b c) / (u + v) ^ 2 := by
    have hmul : (u - v) * (u + v) = sogoKappa a b c - sogoLambda a b c := by
      calc
        (u - v) * (u + v) = u ^ 2 - v ^ 2 := by ring
        _ = (1 - sogoLambda a b c) - (1 - sogoKappa a b c) := by
          dsimp only [u, v]
          rw [Real.sq_sqrt h1lam_pos.le, Real.sq_sqrt h1κ_pos.le]
        _ = sogoKappa a b c - sogoLambda a b c := by ring
    rw [← hmul, sq, mul_div_mul_right _ _ huv_pos.ne']
  have hden_le : 1 - sogoLambda a b c ≤ (u + v) ^ 2 := by
    calc
      1 - sogoLambda a b c = u ^ 2 := (Real.sq_sqrt h1lam_pos.le).symm
      _ ≤ (u + v) ^ 2 := by nlinarith
  have hr_nonneg : 0 ≤ (u - v) / (u + v) := div_nonneg (sub_nonneg.mpr hv_lt_u.le) huv_pos.le
  have hr_le :
      (u - v) / (u + v) ≤ (sogoKappa a b c - sogoLambda a b c) / (1 - sogoLambda a b c) := by
    rw [h_r_eq]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr hlamκ.le) h1lam_pos hden_le
  exact pow_le_pow_left₀ hr_nonneg hr_le 2

private lemma tendsto_sogoKappa_and_sogoLambda_sogoIter_zero {a₀ b₀ c₀ : ℝ}
    (hc : 0 < c₀) (hcb : c₀ < b₀) (hsum : b₀ + c₀ < a₀) :
    Tendsto (fun n ↦ let p := sogoIter a₀ b₀ c₀ n; sogoKappa p.1 p.2.1 p.2.2) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ let p := sogoIter a₀ b₀ c₀ n; sogoLambda p.1 p.2.1 p.2.2) atTop (𝓝 0) := by
  let a := fun n ↦ (sogoIter a₀ b₀ c₀ n).1
  let b := fun n ↦ (sogoIter a₀ b₀ c₀ n).2.1
  let c := fun n ↦ (sogoIter a₀ b₀ c₀ n).2.2
  let κ := fun n ↦ sogoKappa (a n) (b n) (c n)
  let lam := fun n ↦ sogoLambda (a n) (b n) (c n)
  let q := fun n ↦ (κ n - lam n) / (1 - lam n)
  have hdom : ∀ n, 0 < c n ∧ c n < b n ∧ b n < a n ∧ b n + c n < a n :=
    fun n ↦ sogoIter_domain hc hcb hsum n
  have hκ_succ : ∀ n, κ (n + 1) = sogoNextKappa (a n) (b n) (c n) := fun n ↦ by
    obtain ⟨hcₙ, hcbₙ, _, hsumₙ⟩ := hdom n
    dsimp only [κ, a, b, c]
    rw [sogoIter_succ]
    exact sogoKappa_sogoStep hcₙ hcbₙ hsumₙ
  have hlam_succ : ∀ n, lam (n + 1) = sogoNextLambda (a n) (b n) (c n) := fun n ↦ by
    obtain ⟨hcₙ, hcbₙ, _, hsumₙ⟩ := hdom n
    dsimp only [lam, a, b, c]
    rw [sogoIter_succ]
    exact sogoLambda_sogoStep hcₙ hcbₙ hsumₙ
  have hmod : ∀ n, 0 < lam n ∧ lam n < κ n ∧ κ n < 1 ∧ κ n + lam n < 1 := fun n ↦ by
    obtain ⟨hcₙ, hcbₙ, _, hsumₙ⟩ := hdom n
    exact ⟨sogoLambda_pos hcₙ hcbₙ hsumₙ, sogoLambda_lt_sogoKappa hcₙ hcbₙ hsumₙ,
      sogoKappa_lt_one hcₙ hcbₙ hsumₙ, sogoKappa_add_sogoLambda_lt_one hcₙ hcbₙ hsumₙ⟩
  have hq_bounds : ∀ n, 0 < q n ∧ q n < 1 := fun n ↦ by
    obtain ⟨hl0, hlκ, hκ1, _⟩ := hmod n
    have h1l : 0 < 1 - lam n := sub_pos.mpr (hlκ.trans hκ1)
    exact ⟨div_pos (sub_pos.mpr hlκ) h1l, (div_lt_one h1l).mpr (by linarith)⟩
  have hq_step : ∀ n, q (n + 1) ≤ q n ^ 2 := fun n ↦ by
    obtain ⟨hcₙ, hcbₙ, _, hsumₙ⟩ := hdom n
    dsimp only [q]
    rw [hκ_succ n, hlam_succ n]
    exact sogoNextModuli_ratio_le_sq hcₙ hcbₙ hsumₙ
  have hq0_pos : 0 < q 0 := (hq_bounds 0).1
  have hq0_lt : q 0 < 1 := (hq_bounds 0).2
  have hq_pow : ∀ n, q n ≤ q 0 ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hqn_nonneg : 0 ≤ q n := (hq_bounds n).1.le
      have hqn_le_q0 : q n ≤ q 0 :=
        ih.trans (pow_le_of_le_one hq0_pos.le hq0_lt.le (Nat.succ_ne_zero n))
      calc
        q (n + 1) ≤ q n ^ 2 := hq_step n
        _ = q n * q n := sq (q n)
        _ ≤ q 0 ^ (n + 1) * q 0 := mul_le_mul ih hqn_le_q0 hqn_nonneg (by positivity)
        _ = q 0 ^ (n + 2) := (pow_succ (q 0) (n + 1)).symm
  have hq_tendsto : Tendsto q atTop (𝓝 0) := by
    have hpow0 : Tendsto (fun n ↦ q 0 ^ (n + 1)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mpr (tendsto_pow_atTop_nhds_zero_of_lt_one hq0_pos.le hq0_lt)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow0
      (fun n ↦ (hq_bounds n).1.le) hq_pow
  have hdiff_tendsto : Tendsto (fun n ↦ κ n - lam n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hq_tendsto
      (fun n ↦ sub_nonneg.mpr (hmod n).2.1.le) fun n ↦ ?_
    obtain ⟨hl0, hlκ, hκ1, _⟩ := hmod n
    have h1l_pos : 0 < 1 - lam n := sub_pos.mpr (hlκ.trans hκ1)
    have h1l_le : 1 - lam n ≤ 1 := by linarith
    calc
      κ n - lam n = q n * (1 - lam n) := (div_mul_cancel₀ _ h1l_pos.ne').symm
      _ ≤ q n * 1 := mul_le_mul_of_nonneg_left h1l_le (hq_bounds n).1.le
      _ = q n := mul_one _
  let S := fun n ↦ κ n + lam n
  have hS_anti : Antitone S :=
    (strictAnti_nat_of_succ_lt fun n ↦ by
      obtain ⟨hcₙ, hcbₙ, _, hsumₙ⟩ := hdom n
      dsimp only [S]
      rw [hκ_succ n, hlam_succ n]
      exact sogoNextKappa_add_sogoNextLambda_lt hcₙ hcbₙ hsumₙ).antitone
  have hS_bdd : BddBelow (Set.range S) := ⟨0, by
    rintro _ ⟨n, rfl⟩
    obtain ⟨hl0, hlκ, _⟩ := hmod n
    dsimp only [S]
    linarith⟩
  have hS_tendsto : Tendsto S atTop (𝓝 (⨅ n, S n)) :=
    tendsto_atTop_ciInf hS_anti hS_bdd
  let L := (⨅ n, S n) / 2
  have hS_nonneg : 0 ≤ ⨅ n, S n := le_ciInf fun n ↦ by
    obtain ⟨hl0, hlκ, _⟩ := hmod n
    dsimp only [S]
    linarith
  have hS_lt_one : ⨅ n, S n < 1 :=
    (ciInf_le hS_bdd 0).trans_lt (hmod 0).2.2.2
  have hL_nonneg : 0 ≤ L := by dsimp only [L]; linarith
  have hL_lt_half : L < 1 / 2 := by dsimp only [L]; linarith
  have hκ_L : Tendsto κ atTop (𝓝 L) := by
    have h1 : Tendsto (fun n ↦ (S n + (κ n - lam n)) / 2) atTop (𝓝 (((⨅ n, S n) + 0) / 2)) :=
      (hS_tendsto.add hdiff_tendsto).div_const 2
    rw [add_zero] at h1
    exact h1.congr fun n ↦ by dsimp only [S]; ring
  have hlam_L : Tendsto lam atTop (𝓝 L) := by
    have h1 : Tendsto (fun n ↦ (S n - (κ n - lam n)) / 2) atTop (𝓝 (((⨅ n, S n) - 0) / 2)) :=
      (hS_tendsto.sub hdiff_tendsto).div_const 2
    rw [sub_zero] at h1
    exact h1.congr fun n ↦ by dsimp only [S]; ring
  have hba_L : Tendsto (fun n ↦ b n / a n) atTop (𝓝 (1 - L)) := by
    have h1 :
        Tendsto (fun n ↦ √((1 - κ n) * (1 - lam n))) atTop (𝓝 √((1 - L) * (1 - L))) :=
      ((tendsto_const_nhds.sub hκ_L).mul (tendsto_const_nhds.sub hlam_L)).sqrt
    rw [Real.sqrt_mul_self (by linarith)] at h1
    refine h1.congr fun n ↦ ?_
    obtain ⟨hcₙ, hcbₙ, _, hsumₙ⟩ := hdom n
    have hbₙ : 0 < b n := hcₙ.trans hcbₙ
    have haₙ : 0 < a n := by linarith
    rw [one_sub_sogoKappa_mul_one_sub_sogoLambda hcₙ.le hbₙ hsumₙ.le,
      Real.sqrt_sq (div_pos hbₙ haₙ).le]
  have hca_L : Tendsto (fun n ↦ c n / a n) atTop (𝓝 L) := by
    have h1 : Tendsto (fun n ↦ √(κ n * lam n)) atTop (𝓝 √(L * L)) :=
      (hκ_L.mul hlam_L).sqrt
    rw [Real.sqrt_mul_self hL_nonneg] at h1
    refine h1.congr fun n ↦ ?_
    obtain ⟨hcₙ, hcbₙ, _, hsumₙ⟩ := hdom n
    have hbₙ : 0 < b n := hcₙ.trans hcbₙ
    have haₙ : 0 < a n := by linarith
    rw [sogoKappa_mul_sogoLambda hcₙ.le hbₙ hsumₙ.le, Real.sqrt_sq (div_pos hcₙ haₙ).le]
  have hxi_L : Tendsto (fun n ↦ sogoXi (a n) (b n) (c n)) atTop (𝓝 1) := by
    have h1 := hba_L.add hca_L
    rw [sub_add_cancel] at h1
    exact h1.congr fun n ↦ by rw [sogoXi_apply, add_div]
  have heta_L : Tendsto (fun n ↦ sogoEta (a n) (b n) (c n)) atTop (𝓝 (1 - 2 * L)) := by
    have h1 := hba_L.sub hca_L
    rw [show 1 - L - L = 1 - 2 * L by ring] at h1
    exact h1.congr fun n ↦ by rw [sogoEta_apply, sub_div]
  have hden_ne : (1 + (1 : ℝ)) * (1 + (1 - 2 * L)) ≠ 0 := by linarith
  have hnext_L :
      Tendsto (fun n ↦ sogoNextKappa (a n) (b n) (c n)) atTop
        (𝓝 (((1 - 1 * (1 - 2 * L)) / ((1 + 1) * (1 + (1 - 2 * L)))) ^ 2)) := by
    have hnum := (tendsto_const_nhds (x := (1 : ℝ))).sub (hxi_L.mul heta_L)
    have hden :=
      ((tendsto_const_nhds (x := (1 : ℝ))).add hxi_L).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).add heta_L)
    exact ((hnum.div hden hden_ne).pow 2).congr fun n ↦ (sogoNextKappa_apply _ _ _).symm
  have hκ_succ_L : Tendsto (fun n ↦ sogoNextKappa (a n) (b n) (c n)) atTop (𝓝 L) :=
    ((tendsto_add_atTop_iff_nat 1).mpr hκ_L).congr hκ_succ
  have hL_eq : L = ((1 - 1 * (1 - 2 * L)) / ((1 + 1) * (1 + (1 - 2 * L)))) ^ 2 :=
    tendsto_nhds_unique hκ_succ_L hnext_L
  have hL_zero : L = 0 := by
    have h1L_pos : 0 < 1 - L := by linarith
    have hclear : 4 * L * (4 * (1 - L) ^ 2 - L) = 0 := by
      have hfrac :
          (1 - 1 * (1 - 2 * L)) / ((1 + 1) * (1 + (1 - 2 * L))) = L / (2 * (1 - L)) := by
        rw [div_eq_div_iff hden_ne (by linarith)]
        ring
      have hsimp : (L / (2 * (1 - L))) ^ 2 = L ^ 2 / (4 * (1 - L) ^ 2) := by
        rw [div_pow]
        ring
      rw [hfrac, hsimp] at hL_eq
      have hmul : L * (4 * (1 - L) ^ 2) = L ^ 2 :=
        (eq_div_iff (by positivity)).mp hL_eq
      linarith
    have hquad_pos : 0 < 4 * (1 - L) ^ 2 - L := by
      have hu : 0 < 1 / 2 - L := by linarith
      have hid : 4 * (1 - L) ^ 2 - L = 1 / 2 + 5 * (1 / 2 - L) + 4 * (1 / 2 - L) ^ 2 := by ring
      rw [hid]
      positivity
    nlinarith
  rw [hL_zero] at hκ_L hlam_L
  exact ⟨hκ_L, hlam_L⟩

/-- Convergence of the larger modulus `sogoKappa` along `sogoIter` to `0`. -/
theorem tendsto_sogoKappa_sogoIter_zero {a₀ b₀ c₀ : ℝ}
    (hc : 0 < c₀) (hcb : c₀ < b₀) (hsum : b₀ + c₀ < a₀) :
    Tendsto (fun n ↦ let p := sogoIter a₀ b₀ c₀ n; sogoKappa p.1 p.2.1 p.2.2) atTop (𝓝 0) :=
  (tendsto_sogoKappa_and_sogoLambda_sogoIter_zero hc hcb hsum).1

/-- Convergence of the smaller modulus `sogoLambda` along `sogoIter` to `0`. -/
theorem tendsto_sogoLambda_sogoIter_zero {a₀ b₀ c₀ : ℝ}
    (hc : 0 < c₀) (hcb : c₀ < b₀) (hsum : b₀ + c₀ < a₀) :
    Tendsto (fun n ↦ let p := sogoIter a₀ b₀ c₀ n; sogoLambda p.1 p.2.1 p.2.2) atTop (𝓝 0) :=
  (tendsto_sogoKappa_and_sogoLambda_sogoIter_zero hc hcb hsum).2

private lemma bddBelow_range_sogoIter_fst {a₀ b₀ c₀ : ℝ}
    (hc : 0 < c₀) (hcb : c₀ < b₀) (hsum : b₀ + c₀ < a₀) :
    BddBelow (Set.range fun n ↦ (sogoIter a₀ b₀ c₀ n).1) :=
  ⟨b₀, by
    rintro _ ⟨n, rfl⟩
    obtain ⟨_, _, hbaₙ, _⟩ := sogoIter_domain hc hcb hsum n
    have hb_mono := (sogoIter_snd_fst_strictMono hc hcb hsum).monotone (Nat.zero_le n)
    simp only [sogoIter_zero] at hb_mono
    exact hb_mono.trans hbaₙ.le⟩

private lemma bddAbove_range_sogoIter_snd_fst {a₀ b₀ c₀ : ℝ}
    (hc : 0 < c₀) (hcb : c₀ < b₀) (hsum : b₀ + c₀ < a₀) :
    BddAbove (Set.range fun n ↦ (sogoIter a₀ b₀ c₀ n).2.1) :=
  ⟨a₀, by
    rintro _ ⟨n, rfl⟩
    obtain ⟨_, _, hbaₙ, _⟩ := sogoIter_domain hc hcb hsum n
    have ha_anti := (sogoIter_fst_strictAnti hc hcb hsum).antitone (Nat.zero_le n)
    simp only [sogoIter_zero] at ha_anti
    exact hbaₙ.le.trans ha_anti⟩

/-- Characterization of `sogoMean` as the infimum `⨅ n, (sogoIter a₀ b₀ c₀ n).1` on
`0 < c₀ < b₀` and `b₀ + c₀ < a₀`. -/
theorem sogoMean_eq_iInf {a₀ b₀ c₀ : ℝ}
    (hc : 0 < c₀) (hcb : c₀ < b₀) (hsum : b₀ + c₀ < a₀) :
    sogoMean a₀ b₀ c₀ = ⨅ n : ℕ, (sogoIter a₀ b₀ c₀ n).1 := by
  rw [sogoMean_apply]
  exact (tendsto_atTop_ciInf (sogoIter_fst_strictAnti hc hcb hsum).antitone
    (bddBelow_range_sogoIter_fst hc hcb hsum)).limUnder_eq

/-- Convergence of `(sogoIter a₀ b₀ c₀ n).1` to `sogoMean a₀ b₀ c₀`. -/
theorem tendsto_sogoIter_fst {a₀ b₀ c₀ : ℝ}
    (hc : 0 < c₀) (hcb : c₀ < b₀) (hsum : b₀ + c₀ < a₀) :
    Tendsto (fun n ↦ (sogoIter a₀ b₀ c₀ n).1) atTop (𝓝 (sogoMean a₀ b₀ c₀)) := by
  rw [sogoMean_eq_iInf hc hcb hsum]
  exact tendsto_atTop_ciInf (sogoIter_fst_strictAnti hc hcb hsum).antitone
    (bddBelow_range_sogoIter_fst hc hcb hsum)

/-- Convergence of `(sogoIter a₀ b₀ c₀ n).2.1` to the same limit `sogoMean a₀ b₀ c₀`. -/
theorem tendsto_sogoIter_snd_fst {a₀ b₀ c₀ : ℝ}
    (hc : 0 < c₀) (hcb : c₀ < b₀) (hsum : b₀ + c₀ < a₀) :
    Tendsto (fun n ↦ (sogoIter a₀ b₀ c₀ n).2.1) atTop (𝓝 (sogoMean a₀ b₀ c₀)) := by
  have ha_lim := tendsto_sogoIter_fst hc hcb hsum
  have hκ_lim := tendsto_sogoKappa_sogoIter_zero hc hcb hsum
  have hlam_lim := tendsto_sogoLambda_sogoIter_zero hc hcb hsum
  have hprod :
      Tendsto
        (fun n ↦
          let p := sogoIter a₀ b₀ c₀ n
          p.1 * √((1 - sogoKappa p.1 p.2.1 p.2.2) * (1 - sogoLambda p.1 p.2.1 p.2.2)))
        atTop (𝓝 (sogoMean a₀ b₀ c₀ * √((1 - 0) * (1 - 0)))) :=
    ha_lim.mul (((tendsto_const_nhds.sub hκ_lim).mul (tendsto_const_nhds.sub hlam_lim)).sqrt)
  simp only [sub_zero, mul_one, Real.sqrt_one] at hprod
  refine hprod.congr fun n ↦ ?_
  obtain ⟨hcₙ, hcbₙ, _, hsumₙ⟩ := sogoIter_domain hc hcb hsum n
  have hbₙ : 0 < (sogoIter a₀ b₀ c₀ n).2.1 := hcₙ.trans hcbₙ
  have haₙ : 0 < (sogoIter a₀ b₀ c₀ n).1 := by linarith
  rw [one_sub_sogoKappa_mul_one_sub_sogoLambda hcₙ.le hbₙ hsumₙ.le,
    Real.sqrt_sq (div_pos hbₙ haₙ).le, mul_div_cancel₀ _ haₙ.ne']

/-- Convergence of the third coordinate `(sogoIter a₀ b₀ c₀ n).2.2` to `0`. -/
theorem tendsto_sogoIter_snd_snd {a₀ b₀ c₀ : ℝ}
    (hc : 0 < c₀) (hcb : c₀ < b₀) (hsum : b₀ + c₀ < a₀) :
    Tendsto (fun n ↦ (sogoIter a₀ b₀ c₀ n).2.2) atTop (𝓝 0) := by
  have ha_lim := tendsto_sogoIter_fst hc hcb hsum
  have hκ_lim := tendsto_sogoKappa_sogoIter_zero hc hcb hsum
  have hlam_lim := tendsto_sogoLambda_sogoIter_zero hc hcb hsum
  have hprod :
      Tendsto
        (fun n ↦
          let p := sogoIter a₀ b₀ c₀ n
          p.1 * √(sogoKappa p.1 p.2.1 p.2.2 * sogoLambda p.1 p.2.1 p.2.2))
        atTop (𝓝 (sogoMean a₀ b₀ c₀ * √(0 * 0))) :=
    ha_lim.mul ((hκ_lim.mul hlam_lim).sqrt)
  simp only [mul_zero, Real.sqrt_zero] at hprod
  refine hprod.congr fun n ↦ ?_
  obtain ⟨hcₙ, hcbₙ, _, hsumₙ⟩ := sogoIter_domain hc hcb hsum n
  have hbₙ : 0 < (sogoIter a₀ b₀ c₀ n).2.1 := hcₙ.trans hcbₙ
  have haₙ : 0 < (sogoIter a₀ b₀ c₀ n).1 := by linarith
  rw [sogoKappa_mul_sogoLambda hcₙ.le hbₙ hsumₙ.le,
    Real.sqrt_sq (div_pos hcₙ haₙ).le, mul_div_cancel₀ _ haₙ.ne']

/-- Characterization of `sogoMean` as the supremum `⨆ n, (sogoIter a₀ b₀ c₀ n).2.1` on
`0 < c₀ < b₀` and `b₀ + c₀ < a₀`. -/
theorem sogoMean_eq_iSup {a₀ b₀ c₀ : ℝ}
    (hc : 0 < c₀) (hcb : c₀ < b₀) (hsum : b₀ + c₀ < a₀) :
    sogoMean a₀ b₀ c₀ = ⨆ n : ℕ, (sogoIter a₀ b₀ c₀ n).2.1 :=
  tendsto_nhds_unique (tendsto_sogoIter_snd_fst hc hcb hsum)
    (tendsto_atTop_ciSup (sogoIter_snd_fst_strictMono hc hcb hsum).monotone
      (bddAbove_range_sogoIter_snd_fst hc hcb hsum))

/-- Strict monotone sandwich `(sogoIter a₀ b₀ c₀ n).2.1 < sogoMean a₀ b₀ c₀ <
(sogoIter a₀ b₀ c₀ n).1` for every `n : ℕ`. -/
theorem sogoIter_snd_fst_lt_sogoMean_lt_fst {a₀ b₀ c₀ : ℝ}
    (hc : 0 < c₀) (hcb : c₀ < b₀) (hsum : b₀ + c₀ < a₀) (n : ℕ) :
    (sogoIter a₀ b₀ c₀ n).2.1 < sogoMean a₀ b₀ c₀ ∧
      sogoMean a₀ b₀ c₀ < (sogoIter a₀ b₀ c₀ n).1 := by
  refine ⟨?_, ?_⟩
  · rw [sogoMean_eq_iSup hc hcb hsum]
    exact (sogoIter_snd_fst_strictMono hc hcb hsum (Nat.lt_succ_self n)).trans_le
      (le_ciSup (bddAbove_range_sogoIter_snd_fst hc hcb hsum) (n + 1))
  · rw [sogoMean_eq_iInf hc hcb hsum]
    exact (ciInf_le (bddBelow_range_sogoIter_fst hc hcb hsum) (n + 1)).trans_lt
      (sogoIter_fst_strictAnti hc hcb hsum (Nat.lt_succ_self n))

/-- Strict lower bound `b₀ < sogoMean a₀ b₀ c₀` on `0 < c₀ < b₀` and `b₀ + c₀ < a₀`. -/
theorem lt_sogoMean {a₀ b₀ c₀ : ℝ} (hc : 0 < c₀) (hcb : c₀ < b₀) (hsum : b₀ + c₀ < a₀) :
    b₀ < sogoMean a₀ b₀ c₀ := by
  simpa using (sogoIter_snd_fst_lt_sogoMean_lt_fst hc hcb hsum 0).1

/-- Strict upper bound `sogoMean a₀ b₀ c₀ < a₀` on `0 < c₀ < b₀` and `b₀ + c₀ < a₀`. -/
theorem sogoMean_lt {a₀ b₀ c₀ : ℝ} (hc : 0 < c₀) (hcb : c₀ < b₀) (hsum : b₀ + c₀ < a₀) :
    sogoMean a₀ b₀ c₀ < a₀ := by
  simpa using (sogoIter_snd_fst_lt_sogoMean_lt_fst hc hcb hsum 0).2

/-- Strict positivity `0 < sogoMean a₀ b₀ c₀` on `0 < c₀ < b₀` and `b₀ + c₀ < a₀`. -/
theorem sogoMean_pos {a₀ b₀ c₀ : ℝ} (hc : 0 < c₀) (hcb : c₀ < b₀) (hsum : b₀ + c₀ < a₀) :
    0 < sogoMean a₀ b₀ c₀ :=
  (hc.trans hcb).trans (lt_sogoMean hc hcb hsum)

/-- Shift functional equation: `sogoMean` is invariant under `sogoStep`. -/
theorem sogoMean_sogoStep (a₀ b₀ c₀ : ℝ) :
    let s := sogoStep a₀ b₀ c₀
    sogoMean s.1 s.2.1 s.2.2 = sogoMean a₀ b₀ c₀ := by
  dsimp only
  rw [sogoMean_apply, sogoMean_apply]
  have hshift :
      (fun n ↦ (sogoIter (sogoStep a₀ b₀ c₀).1 (sogoStep a₀ b₀ c₀).2.1
        (sogoStep a₀ b₀ c₀).2.2 n).1) =
        (fun n ↦ (sogoIter a₀ b₀ c₀ n).1) ∘ (fun n ↦ n + 1) := by
    ext n
    exact (congrArg Prod.fst (sogoIter_succ_eq_sogoIter_sogoStep a₀ b₀ c₀ n)).symm
  rw [hshift, limUnder, limUnder, ← Filter.map_map, Filter.map_add_atTop_eq_nat 1]

/-- Specialization of `sogoMean` at `c₀ = 0` to Gauss's two-variable AGM `gaussAgm a₀ b₀` for
`0 < b₀ < a₀`. -/
theorem sogoMean_zero_right {a₀ b₀ : ℝ} (hb : 0 < b₀) (hba : b₀ < a₀) :
    sogoMean a₀ b₀ 0 = gaussAgm a₀ b₀ := by
  rw [sogoMean_apply]
  have hlim :
      Tendsto (fun n ↦ (sogoIter a₀ b₀ 0 n).1) atTop (𝓝 (gaussAgm a₀ b₀)) :=
    (tendsto_gaussAgmSeq_fst (hb.trans hba).le hb.le).congr fun n ↦
      (congrArg Prod.fst (sogoIter_zero_right hb hba n)).symm
  exact hlim.limUnder_eq

/-- Scale homogeneity of `sogoMean` across `0 ≤ c₀ < b₀` and `b₀ + c₀ < a₀`. -/
theorem sogoMean_mul_left (t : ℝ) {a₀ b₀ c₀ : ℝ}
    (hc : 0 ≤ c₀) (hcb : c₀ < b₀) (hsum : b₀ + c₀ < a₀) :
    sogoMean (t * a₀) (t * b₀) (t * c₀) = t * sogoMean a₀ b₀ c₀ := by
  have hconv : Tendsto (fun n ↦ (sogoIter a₀ b₀ c₀ n).1) atTop (𝓝 (sogoMean a₀ b₀ c₀)) := by
    rcases hc.eq_or_lt with rfl | hc_pos
    · have hba : b₀ < a₀ := by linarith
      rw [sogoMean_zero_right hcb hba]
      exact (tendsto_gaussAgmSeq_fst (hcb.trans hba).le hcb.le).congr fun n ↦
        (congrArg Prod.fst (sogoIter_zero_right hcb hba n)).symm
    · exact tendsto_sogoIter_fst hc_pos hcb hsum
  rw [sogoMean_apply]
  have hmul :
      Tendsto (fun n ↦ (sogoIter (t * a₀) (t * b₀) (t * c₀) n).1)
        atTop (𝓝 (t * sogoMean a₀ b₀ c₀)) :=
    (hconv.const_mul t).congr fun n ↦
      (congrArg Prod.fst (sogoIter_mul_left t a₀ b₀ c₀ n)).symm
  exact hmul.limUnder_eq

/-! ### Benchmark numerical verification at `(1, 1 / 2, 1 / 5)` -/

/-- Verification that `(1, 1 / 2, 1 / 5)` satisfies Sogo's domain conditions
`0 < c₀ < b₀ < a₀` and `b₀ + c₀ < a₀`. -/
theorem sogo_benchmark_domain :
    (0 : ℝ) < 1 / 5 ∧ (1 / 5 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (1 / 2 : ℝ) + 1 / 5 < 1 := by
  norm_num

private lemma sqrt_mem_Icc {x lo hi : ℝ} (_hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    (h1 : lo ^ 2 ≤ x) (h2 : x ≤ hi ^ 2) :
    lo ≤ √x ∧ √x ≤ hi :=
  ⟨Real.le_sqrt_of_sq_le h1, Real.sqrt_le_iff.mpr ⟨hhi, h2⟩⟩

private lemma sogoStep_mem_Icc
    {a b c a_lo a_hi b_lo b_hi c_lo c_hi a'_lo a'_hi b'_lo b'_hi c'_lo c'_hi : ℝ}
    (ha : a_lo ≤ a ∧ a ≤ a_hi)
    (hb : b_lo ≤ b ∧ b ≤ b_hi)
    (hc : c_lo ≤ c ∧ c ≤ c_hi)
    (hc0 : 0 < c_lo) (hcb : c_hi < b_lo) (hsum : b_hi + c_hi < a_lo)
    (ha'_lo0 : 0 ≤ a'_lo) (ha'_hi0 : 0 ≤ a'_hi)
    (hb'_lo0 : 0 ≤ b'_lo) (hb'_hi0 : 0 ≤ b'_hi)
    (hc'_lo0 : 0 ≤ c'_lo) (hc'_hi0 : 0 ≤ c'_hi)
    (ha'_lo :
      let ξ_lo := (b_lo + c_lo) / a_hi
      let ξ_hi := (b_hi + c_hi) / a_lo
      let η_lo := (b_lo - c_hi) / a_hi
      let η_hi := (b_hi - c_lo) / a_lo
      a'_lo ^ 2 ≤ a_lo ^ 2 * ((1 + ξ_lo) ^ 2 * (1 + η_lo) ^ 2 * (ξ_lo + η_lo) /
        (2 * (2 + ξ_hi + η_hi) * (ξ_hi + η_hi + 2 * ξ_hi * η_hi))))
    (ha'_hi :
      let ξ_lo := (b_lo + c_lo) / a_hi
      let ξ_hi := (b_hi + c_hi) / a_lo
      let η_lo := (b_lo - c_hi) / a_hi
      let η_hi := (b_hi - c_lo) / a_lo
      a_hi ^ 2 * ((1 + ξ_hi) ^ 2 * (1 + η_hi) ^ 2 * (ξ_hi + η_hi) /
        (2 * (2 + ξ_lo + η_lo) * (ξ_lo + η_lo + 2 * ξ_lo * η_lo))) ≤ a'_hi ^ 2)
    (hb'_lo :
      let ξ_lo := (b_lo + c_lo) / a_hi
      let ξ_hi := (b_hi + c_hi) / a_lo
      let η_lo := (b_lo - c_hi) / a_hi
      let η_hi := (b_hi - c_lo) / a_lo
      b'_lo ^ 2 ≤ a_lo ^ 2 * ((2 + ξ_lo + η_lo) * (ξ_lo + η_lo + 2 * ξ_lo * η_lo) /
        (4 * (1 + ξ_hi) * (1 + η_hi))))
    (hb'_hi :
      let ξ_lo := (b_lo + c_lo) / a_hi
      let ξ_hi := (b_hi + c_hi) / a_lo
      let η_lo := (b_lo - c_hi) / a_hi
      let η_hi := (b_hi - c_lo) / a_lo
      a_hi ^ 2 * ((2 + ξ_hi + η_hi) * (ξ_hi + η_hi + 2 * ξ_hi * η_hi) /
        (4 * (1 + ξ_lo) * (1 + η_lo))) ≤ b'_hi ^ 2)
    (hc'_lo :
      let ξ_hi := (b_hi + c_hi) / a_lo
      let η_hi := (b_hi - c_lo) / a_lo
      let δ_lo := 2 * c_lo / a_hi
      c'_lo ^ 2 ≤ a_lo ^ 2 * ((1 - ξ_hi * η_hi) ^ 2 * δ_lo ^ 2 /
        (4 * (1 + ξ_hi) * (1 + η_hi) * (2 + ξ_hi + η_hi) *
          (ξ_hi + η_hi + 2 * ξ_hi * η_hi))))
    (hc'_hi :
      let ξ_lo := (b_lo + c_lo) / a_hi
      let η_lo := (b_lo - c_hi) / a_hi
      let δ_hi := 2 * c_hi / a_lo
      a_hi ^ 2 * ((1 - ξ_lo * η_lo) ^ 2 * δ_hi ^ 2 /
        (4 * (1 + ξ_lo) * (1 + η_lo) * (2 + ξ_lo + η_lo) *
          (ξ_lo + η_lo + 2 * ξ_lo * η_lo))) ≤ c'_hi ^ 2) :
    (a'_lo ≤ (sogoStep a b c).1 ∧ (sogoStep a b c).1 ≤ a'_hi) ∧
      (b'_lo ≤ (sogoStep a b c).2.1 ∧ (sogoStep a b c).2.1 ≤ b'_hi) ∧
      (c'_lo ≤ (sogoStep a b c).2.2 ∧ (sogoStep a b c).2.2 ≤ c'_hi) := by
  have hc_pos : 0 < c := hc0.trans_le hc.1
  have hcb_lt : c < b := hc.2.trans_lt (hcb.trans_le hb.1)
  have hsum_lt : b + c < a := (add_le_add hb.2 hc.2).trans_lt (hsum.trans_le ha.1)
  have ha_lo0 : 0 < a_lo := by linarith
  have ha_pos : 0 < a := ha_lo0.trans_le ha.1
  have ha_hi0 : 0 < a_hi := ha_pos.trans_le ha.2
  obtain ⟨hc₁_pos, hcb₁, hba₁, _⟩ := sogoStep_domain hc_pos hcb_lt hsum_lt
  have hb₁_pos : 0 < (sogoStep a b c).2.1 := hc₁_pos.trans hcb₁
  have ha₁_pos : 0 < (sogoStep a b c).1 := hb₁_pos.trans hba₁
  let ξ := sogoXi a b c
  let η := sogoEta a b c
  let ξ_lo := (b_lo + c_lo) / a_hi
  let ξ_hi := (b_hi + c_hi) / a_lo
  let η_lo := (b_lo - c_hi) / a_hi
  let η_hi := (b_hi - c_lo) / a_lo
  let δ_lo := 2 * c_lo / a_hi
  let δ_hi := 2 * c_hi / a_lo
  have hη_lo0 : 0 < η_lo := div_pos (by linarith) ha_hi0
  have hξ_lo0 : 0 < ξ_lo := div_pos (by linarith) ha_hi0
  have hδ_lo0 : 0 < δ_lo := div_pos (by linarith) ha_hi0
  have hξ_lo : ξ_lo ≤ ξ := by
    dsimp only [ξ_lo, ξ]
    rw [sogoXi_apply, div_le_div_iff₀ ha_hi0 ha_pos]
    exact mul_le_mul (by linarith) ha.2 ha_pos.le (by linarith)
  have hξ_hi : ξ ≤ ξ_hi := by
    dsimp only [ξ_hi, ξ]
    rw [sogoXi_apply, div_le_div_iff₀ ha_pos ha_lo0]
    exact mul_le_mul (by linarith) ha.1 ha_lo0.le (by linarith)
  have hη_lo : η_lo ≤ η := by
    dsimp only [η_lo, η]
    rw [sogoEta_apply, div_le_div_iff₀ ha_hi0 ha_pos]
    exact mul_le_mul (by linarith) ha.2 ha_pos.le (by linarith)
  have hη_hi : η ≤ η_hi := by
    dsimp only [η_hi, η]
    rw [sogoEta_apply, div_le_div_iff₀ ha_pos ha_lo0]
    exact mul_le_mul (by linarith) ha.1 ha_lo0.le (by linarith)
  have hξ_pos : 0 < ξ := hξ_lo0.trans_le hξ_lo
  have hη_pos : 0 < η := hη_lo0.trans_le hη_lo
  have hξ_hi_pos : 0 < ξ_hi := hξ_pos.trans_le hξ_hi
  have hη_hi_pos : 0 < η_hi := hη_pos.trans_le hη_hi
  have hξ_hi_lt : ξ_hi < 1 := (div_lt_one ha_lo0).mpr hsum
  have hη_hi_lt : η_hi < 1 := by
    have hlt : η_hi < ξ_hi := div_lt_div_of_pos_right (by linarith) ha_lo0
    exact hlt.trans hξ_hi_lt
  have hprod_hi_lt : ξ_hi * η_hi < 1 := by
    calc
      ξ_hi * η_hi < 1 * η_hi := mul_lt_mul_of_pos_right hξ_hi_lt hη_hi_pos
      _ = η_hi := one_mul _
      _ < 1 := hη_hi_lt
  have h1prod_hi_pos : 0 < 1 - ξ_hi * η_hi := sub_pos.mpr hprod_hi_lt
  have h1prod_lo : 1 - ξ_hi * η_hi ≤ 1 - ξ * η :=
    sub_le_sub_left (mul_le_mul hξ_hi hη_hi hη_pos.le hξ_hi_pos.le) 1
  have h1prod_hi : 1 - ξ * η ≤ 1 - ξ_lo * η_lo :=
    sub_le_sub_left (mul_le_mul hξ_lo hη_lo hη_lo0.le hξ_pos.le) 1
  have h1prod_pos : 0 < 1 - ξ * η := h1prod_hi_pos.trans_le h1prod_lo
  have hδ_eq : ξ - η = 2 * c / a := by
    dsimp only [ξ, η]
    rw [sogoXi_apply, sogoEta_apply]
    ring
  have hδ_lo : δ_lo ≤ ξ - η := by
    rw [hδ_eq]
    dsimp only [δ_lo]
    rw [div_le_div_iff₀ ha_hi0 ha_pos]
    exact mul_le_mul (by linarith) ha.2 ha_pos.le (by linarith)
  have hδ_hi : ξ - η ≤ δ_hi := by
    rw [hδ_eq]
    dsimp only [δ_hi]
    rw [div_le_div_iff₀ ha_pos ha_lo0]
    exact mul_le_mul (by linarith) ha.1 ha_lo0.le (by linarith)
  have hδ_pos : 0 < ξ - η := hδ_lo0.trans_le hδ_lo
  have ha₁_sq :
      (sogoStep a b c).1 ^ 2 =
        a ^ 2 * ((1 + ξ) ^ 2 * (1 + η) ^ 2 * (ξ + η) /
          (2 * (2 + ξ + η) * (ξ + η + 2 * ξ * η))) := by
    have hmul : (sogoStep a b c).1 ^ 2 = a ^ 2 * ((sogoStep a b c).1 / a) ^ 2 := by
      field_simp [ha_pos.ne']
    rw [hmul, sogoStep_fst_div_sq hc_pos hcb_lt hsum_lt]
  have hb₁_sq :
      (sogoStep a b c).2.1 ^ 2 =
        a ^ 2 * ((2 + ξ + η) * (ξ + η + 2 * ξ * η) / (4 * (1 + ξ) * (1 + η))) := by
    have hmul : (sogoStep a b c).2.1 ^ 2 = a ^ 2 * ((sogoStep a b c).2.1 / a) ^ 2 := by
      field_simp [ha_pos.ne']
    rw [hmul, sogoStep_snd_fst_div_sq hc_pos hcb_lt hsum_lt]
  have hc₁_sq :
      (sogoStep a b c).2.2 ^ 2 =
        a ^ 2 * ((1 - ξ * η) ^ 2 * (ξ - η) ^ 2 /
          (4 * (1 + ξ) * (1 + η) * (2 + ξ + η) * (ξ + η + 2 * ξ * η))) := by
    have hmul : (sogoStep a b c).2.2 ^ 2 = a ^ 2 * ((sogoStep a b c).2.2 / a) ^ 2 := by
      field_simp [ha_pos.ne']
    rw [hmul, sogoStep_snd_snd_div_sq hc_pos hcb_lt hsum_lt]
  obtain ⟨ha_lo, ha_hi⟩ := ha
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.sqrt_sq ha₁_pos.le]
    refine sqrt_mem_Icc ha'_lo0 ha'_hi0 (ha'_lo.trans ?_) (le_trans ?_ ha'_hi)
    · rw [ha₁_sq]; gcongr
    · rw [ha₁_sq]; gcongr
  · rw [← Real.sqrt_sq hb₁_pos.le]
    refine sqrt_mem_Icc hb'_lo0 hb'_hi0 (hb'_lo.trans ?_) (le_trans ?_ hb'_hi)
    · rw [hb₁_sq]; gcongr
    · rw [hb₁_sq]; gcongr
  · rw [← Real.sqrt_sq hc₁_pos.le]
    refine sqrt_mem_Icc hc'_lo0 hc'_hi0 (hc'_lo.trans ?_) (le_trans ?_ hc'_hi)
    · rw [hc₁_sq]; gcongr
    · rw [hc₁_sq]; gcongr

/-- Certified rational bounds on the third Sogo iterate at `(1, 1 / 2, 1 / 5)`: both
`(sogoIter 1 (1 / 2) (1 / 5) 3).2.1` and `(sogoIter 1 (1 / 2) (1 / 5) 3).1` lie strictly inside
`(0.7250915, 0.7250925)`. -/
theorem sogoIter_three_benchmark_bounds :
    0.7250915 < (sogoIter 1 (1 / 2) (1 / 5) 3).2.1 ∧
      (sogoIter 1 (1 / 2) (1 / 5) 3).1 < 0.7250925 := by
  have h1 :
      (189283381 / 250000000 ≤ (sogoIter 1 (1 / 2) (1 / 5) 1).1 ∧
        (sogoIter 1 (1 / 2) (1 / 5) 1).1 ≤ 378566763 / 500000000) ∧
      (1388381 / 2000000 ≤ (sogoIter 1 (1 / 2) (1 / 5) 1).2.1 ∧
        (sogoIter 1 (1 / 2) (1 / 5) 1).2.1 ≤ 347095251 / 500000000) ∧
      (25746971 / 500000000 ≤ (sogoIter 1 (1 / 2) (1 / 5) 1).2.2 ∧
        (sogoIter 1 (1 / 2) (1 / 5) 1).2.2 ≤ 6436743 / 125000000) := by
    rw [sogoIter_succ 1 (1 / 2) (1 / 5) 0, sogoIter_zero]
    exact sogoStep_mem_Icc ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by dsimp only; norm_num) (by dsimp only; norm_num)
      (by dsimp only; norm_num) (by dsimp only; norm_num)
      (by dsimp only; norm_num) (by dsimp only; norm_num)
  have h2 :
      (90713013 / 125000000 ≤ (sogoIter 1 (1 / 2) (1 / 5) 2).1 ∧
        (sogoIter 1 (1 / 2) (1 / 5) 2).1 ≤ 362852061 / 500000000) ∧
      (72448073 / 100000000 ≤ (sogoIter 1 (1 / 2) (1 / 5) 2).2.1 ∧
        (sogoIter 1 (1 / 2) (1 / 5) 2).2.1 ≤ 90560093 / 125000000) ∧
      (150293 / 125000000 ≤ (sogoIter 1 (1 / 2) (1 / 5) 2).2.2 ∧
        (sogoIter 1 (1 / 2) (1 / 5) 2).2.2 ≤ 601173 / 500000000) := by
    rw [sogoIter_succ 1 (1 / 2) (1 / 5) 1]
    exact sogoStep_mem_Icc h1.1 h1.2.1 h1.2.2
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by dsimp only; norm_num) (by dsimp only; norm_num)
      (by dsimp only; norm_num) (by dsimp only; norm_num)
      (by dsimp only; norm_num) (by dsimp only; norm_num)
  have h3 :
      (181273093 / 250000000 ≤ (sogoIter 1 (1 / 2) (1 / 5) 3).1 ∧
        (sogoIter 1 (1 / 2) (1 / 5) 3).1 ≤ 362546239 / 500000000) ∧
      (362545941 / 500000000 ≤ (sogoIter 1 (1 / 2) (1 / 5) 3).2.1 ∧
        (sogoIter 1 (1 / 2) (1 / 5) 3).2.1 ≤ 45318247 / 62500000) ∧
      (253 / 500000000 ≤ (sogoIter 1 (1 / 2) (1 / 5) 3).2.2 ∧
        (sogoIter 1 (1 / 2) (1 / 5) 3).2.2 ≤ 127 / 250000000) := by
    rw [sogoIter_succ 1 (1 / 2) (1 / 5) 2]
    exact sogoStep_mem_Icc h2.1 h2.2.1 h2.2.2
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by dsimp only; norm_num) (by dsimp only; norm_num)
      (by dsimp only; norm_num) (by dsimp only; norm_num)
      (by dsimp only; norm_num) (by dsimp only; norm_num)
  exact ⟨by linarith [h3.2.1.1], by linarith [h3.1.2]⟩

/-- Benchmark numerical verification for `(a₀, b₀, c₀) = (1, 1 / 2, 1 / 5)`: the limit
`sogoMean 1 (1 / 2) (1 / 5)` and the tenth iterate coordinates `(a₁₀, b₁₀)` all agree with
`0.725092` within `10⁻⁶`. -/
theorem sogoMean_benchmark_approx :
    |sogoMean 1 (1 / 2) (1 / 5) - 0.725092| < 1e-6 ∧
      |(sogoIter 1 (1 / 2) (1 / 5) 10).1 - 0.725092| < 1e-6 ∧
      |(sogoIter 1 (1 / 2) (1 / 5) 10).2.1 - 0.725092| < 1e-6 := by
  obtain ⟨hc, hcb, _, hsum⟩ := sogo_benchmark_domain
  obtain ⟨hb3_lo, ha3_hi⟩ := sogoIter_three_benchmark_bounds
  obtain ⟨hb3_lt_M, hM_lt_a3⟩ := sogoIter_snd_fst_lt_sogoMean_lt_fst hc hcb hsum 3
  obtain ⟨hb10_lt_M, hM_lt_a10⟩ := sogoIter_snd_fst_lt_sogoMean_lt_fst hc hcb hsum 10
  have hb3_lt_b10 : (sogoIter 1 (1 / 2) (1 / 5) 3).2.1 < (sogoIter 1 (1 / 2) (1 / 5) 10).2.1 :=
    sogoIter_snd_fst_strictMono hc hcb hsum (by norm_num)
  have ha10_lt_a3 : (sogoIter 1 (1 / 2) (1 / 5) 10).1 < (sogoIter 1 (1 / 2) (1 / 5) 3).1 :=
    sogoIter_fst_strictAnti hc hcb hsum (by norm_num)
  refine ⟨abs_lt.mpr ⟨by linarith, by linarith⟩,
    abs_lt.mpr ⟨by linarith, by linarith⟩,
    abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- At the tenth iterate for `(1, 1 / 2, 1 / 5)`, the third coordinate `c₁₀` is positive and
strictly below `10⁻⁶`. -/
theorem sogoIter_ten_snd_snd_lt :
    0 < (sogoIter 1 (1 / 2) (1 / 5) 10).2.2 ∧
      (sogoIter 1 (1 / 2) (1 / 5) 10).2.2 < 1e-6 := by
  obtain ⟨hc, hcb, _, hsum⟩ := sogo_benchmark_domain
  obtain ⟨hb3_lo, ha3_hi⟩ := sogoIter_three_benchmark_bounds
  obtain ⟨hc10_pos, _, _, hsum10⟩ := sogoIter_domain hc hcb hsum 10
  have hb3_lt_b10 : (sogoIter 1 (1 / 2) (1 / 5) 3).2.1 < (sogoIter 1 (1 / 2) (1 / 5) 10).2.1 :=
    sogoIter_snd_fst_strictMono hc hcb hsum (by norm_num)
  have ha10_lt_a3 : (sogoIter 1 (1 / 2) (1 / 5) 10).1 < (sogoIter 1 (1 / 2) (1 / 5) 3).1 :=
    sogoIter_fst_strictAnti hc hcb hsum (by norm_num)
  exact ⟨hc10_pos, by linarith⟩

end Papers.arxiv_2406_13077

end
