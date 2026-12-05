module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dingyu Wang, "Multi-dimensional Approximate
   Counting", arXiv:2411.03071, https://arxiv.org/abs/2411.03071. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03071.Defs
public import Papers.arxiv_2411_03071.SphereCovering
public import Papers.arxiv_2411_03071.UpperBound

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bound: From Counters to Multiplicative Space Coverings

This module formalizes Section 3 (`sec:lower`) of Dingyu Wang, *Multi-dimensional Approximate
Counting* (`arXiv:2411.03071`):

* **Lemma 4 (`lem:integer_to_real`)**: any `(n, d, σ)`-counter with `σ < 1/3` induces a
  `4σ`-multiplicative covering `R` of `[√d σ⁻¹, n / √d] S₊^{d-1}` with `|R| ≤ |Ω|`. We also prove
  the sharper `2σ`-multiplicative covering using the conditional query mean `μ_s = ∫ y ∂(query s)`.
* **Corollary 3, Part 1 (`cor:lower_bound`)**: for all `n ≥ 1`, `d ≥ 1`, `σ ∈ (0, 1/3)`,
  `|Ω| ≥ (1/3) 2^(-d) (4σ)^(-d) log(n / (e σ⁻¹ d))`.
* **Counterexamples to the unconditioned asymptotic bit lower bound** (`cor:lower_bound` Part 2 /
  `thm:main` Lower bound): we prove two public counterexamples showing that without an upper bound
  relating `d σ⁻¹` to `n`, deterministic counters achieve arbitrarily smaller space than
  `log₂ log₂ n + c d log₂(σ⁻¹) - C` (both as `σ → 0` for fixed `n = 8, d = 1` and as `d → ∞` for
  fixed `n = 8, σ = 1/32`).
* **Corollary 3, Part 2 (`cor:lower_bound`, repaired)**: under the regime condition
  `d σ⁻¹ ≤ n^(2/3)` (matching `n / (d σ⁻¹) ≥ n^(1/3)` in the proof at `main.tex:508`), every
  `(n, d, σ)`-counter with `n ≥ e²`, `d ≥ 1`, `σ ∈ (0, 1/16)` satisfies
  `log₂ |Ω| ≥ log₂ log₂ n + (1/32) d log₂(σ⁻¹)`.

## Main results

* `Papers.arxiv_2411_03071.integer_to_real_covering`: Lemma 4 (`lem:integer_to_real`).
* `Papers.arxiv_2411_03071.lower_bound_card`: Corollary 3, Part 1 (`cor:lower_bound`).
* `Papers.arxiv_2411_03071.lower_bound_bits_counterexample_small_sigma`,
  `Papers.arxiv_2411_03071.lower_bound_bits_counterexample_large_dim`: counterexamples to the
  unconditioned bit lower bound.
* `Papers.arxiv_2411_03071.lower_bound_bits`: repaired Corollary 3, Part 2.
-/

public section

namespace Papers.arxiv_2411_03071

open MeasureTheory
open scoped ENNReal

/-! ### Query-distribution averaging and mean-deviation lemmas -/

private theorem integrable_and_mean_norm_lt {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hsq : ∫⁻ y, ENNReal.ofReal (‖y - x‖ ^ 2) ∂μ < ENNReal.ofReal (r ^ 2)) :
    Integrable (fun y ↦ y) μ ∧
      ‖(∫ y, y ∂μ) - x‖ < r ∧
      ∫ y, ‖y - x‖ ∂μ < r := by
  have hint_sq : Integrable (fun y ↦ ‖y - x‖ ^ 2) μ := by
    refine ⟨(by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦
      ‖y - x‖ ^ 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖‖y - x‖ ^ 2‖ₑ) =
        fun y ↦ ENNReal.ofReal (‖y - x‖ ^ 2) := by
      funext y
      rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
    rw [heq]
    exact hsq.trans_le le_top
  have hint_norm : Integrable (fun y ↦ ‖y - x‖) μ := by
    refine (Integrable.add (integrable_const (1 : ℝ)) hint_sq).mono'
      (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - x‖).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (norm_nonneg _), Pi.add_apply]
    nlinarith [sq_nonneg (‖y - x‖ - 1)]
  have hint_sub : Integrable (fun y ↦ y - x) μ :=
    hint_norm.mono'
      (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦ y - x).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ le_rfl)
  have hint_id : Integrable (fun y ↦ y) μ := by
    have hadd := hint_sub.add (integrable_const x)
    convert hadd using 1
    funext y; simp only [Pi.add_apply]; abel
  -- Bound `∫ ‖y - x‖^2 < r^2`
  have hint_sq_lt : ∫ y, ‖y - x‖ ^ 2 ∂μ < r ^ 2 := by
    have hnn : 0 ≤ᵐ[μ] fun y ↦ ‖y - x‖ ^ 2 := Filter.Eventually.of_forall fun _ ↦ sq_nonneg _
    have hof := ofReal_integral_eq_lintegral_ofReal hint_sq hnn
    rw [← hof] at hsq
    exact (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hr)).mp hsq
  -- Cauchy–Schwarz via `0 ≤ ∫ (‖y - x‖ - m)^2`
  let m : ℝ := ∫ y, ‖y - x‖ ∂μ
  have hm_nn : 0 ≤ m := integral_nonneg fun _ ↦ norm_nonneg _
  have hvar_nn : 0 ≤ ∫ y, (‖y - x‖ - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hvar_eq : ∫ y, (‖y - x‖ - m) ^ 2 ∂μ = (∫ y, ‖y - x‖ ^ 2 ∂μ) - m ^ 2 := by
    have hexp : (fun y : EuclideanSpace ℝ (Fin d) ↦ (‖y - x‖ - m) ^ 2) =
        fun y ↦ (‖y - x‖ ^ 2 - (2 * m) * ‖y - x‖) + m ^ 2 := by funext y; ring
    have hsub_int : Integrable (fun y ↦ ‖y - x‖ ^ 2 - (2 * m) * ‖y - x‖) μ :=
      hint_sq.sub (hint_norm.const_mul (2 * m))
    rw [hexp, integral_add hsub_int (integrable_const (m ^ 2)),
      integral_sub hint_sq (hint_norm.const_mul (2 * m)), integral_const_mul, integral_const]
    have huniv : μ.real Set.univ = 1 := by simp [Measure.real]
    simp only [huniv, smul_eq_mul, one_mul, m]
    ring
  have hm_sq : m ^ 2 < r ^ 2 := by linarith
  have hm_lt : m < r := by nlinarith
  have hmean_lt : ‖(∫ y, y ∂μ) - x‖ < r := by
    have hsub_eq : (∫ y, y ∂μ) - x = ∫ y, (y - x) ∂μ := by
      rw [integral_sub hint_id (integrable_const x), integral_const]
      simp
    rw [hsub_eq]
    exact (norm_integral_le_integral_norm _).trans_lt hm_lt
  exact ⟨hint_id, hmean_lt, hm_lt⟩

private theorem exists_state_mse_lt {n d : ℕ} {Ω : Type*} [Fintype Ω]
    {C : EuclideanCounter d Ω} {σ : ℝ} (hC : C.IsCounter n σ)
    {w : List (Fin d)} (hw1 : 1 ≤ w.length) (hwn : w.length ≤ n) :
    ∃ s : Ω, ∫⁻ y, ENNReal.ofReal (‖y - countVec w‖ ^ 2) ∂(C.query s) <
      ENNReal.ofReal (σ ^ 2 * ‖countVec w‖ ^ 2) := by
  have hlt := hC w hw1 hwn
  rw [C.lintegral_outputMeasure] at hlt
  by_contra hnone
  push Not at hnone
  have hge : ENNReal.ofReal (σ ^ 2 * ‖countVec w‖ ^ 2) ≤
      ∑ s : Ω, C.runState w s *
        ∫⁻ y, ENNReal.ofReal (‖y - countVec w‖ ^ 2) ∂(C.query s) := by
    have hsum1 : ∑ s : Ω, C.runState w s = 1 := by
      have h := (C.runState w).tsum_coe
      rwa [tsum_fintype] at h
    calc
      ENNReal.ofReal (σ ^ 2 * ‖countVec w‖ ^ 2)
        = (∑ s : Ω, C.runState w s) * ENNReal.ofReal (σ ^ 2 * ‖countVec w‖ ^ 2) := by
          rw [hsum1, one_mul]
      _ = ∑ s : Ω, C.runState w s * ENNReal.ofReal (σ ^ 2 * ‖countVec w‖ ^ 2) :=
          Finset.sum_mul ..
      _ ≤ ∑ s : Ω, C.runState w s *
            ∫⁻ y, ENNReal.ofReal (‖y - countVec w‖ ^ 2) ∂(C.query s) :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hnone s) (by simp)
  exact not_lt_of_ge hge hlt

private theorem exists_state_mean_lt_of_natVec {n d : ℕ} {Ω : Type*} [Fintype Ω]
    {C : EuclideanCounter d Ω} {σ : ℝ} (hσ0 : 0 < σ) (hC : C.IsCounter n σ)
    {x : Fin d → ℕ} (hx1 : 1 ≤ ∑ j : Fin d, x j) (hxn : ∑ j : Fin d, x j ≤ n) :
    ∃ s : Ω, ‖(∫ y, y ∂(C.query s)) - WithLp.toLp 2 (fun j ↦ (x j : ℝ))‖ <
      σ * ‖WithLp.toLp 2 (fun j ↦ (x j : ℝ))‖ := by
  obtain ⟨w, hlen, hcoord⟩ := exists_stream_of_natVec x
  have hvec : countVec w = WithLp.toLp 2 (fun j ↦ (x j : ℝ)) := by
    ext j; exact hcoord j
  obtain ⟨s, hs⟩ := exists_state_mse_lt hC (hlen ▸ hx1) (hlen ▸ hxn)
  rw [hvec] at hs
  have hnorm_pos : 0 < ‖WithLp.toLp 2 (fun j ↦ (x j : ℝ))‖ := by
    have hsq : 0 < ‖countVec w‖ ^ 2 := norm_sq_countVec_pos (by omega)
    rw [hvec] at hsq
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun j ↦ (x j : ℝ)))]
  have hr : 0 < σ * ‖WithLp.toLp 2 (fun j ↦ (x j : ℝ))‖ := mul_pos hσ0 hnorm_pos
  have hsq' : ∫⁻ y, ENNReal.ofReal (‖y - WithLp.toLp 2 (fun j ↦ (x j : ℝ))‖ ^ 2) ∂(C.query s) <
      ENNReal.ofReal ((σ * ‖WithLp.toLp 2 (fun j ↦ (x j : ℝ))‖) ^ 2) := by
    simpa [mul_pow] using hs
  have := C.query_isProbabilityMeasure s
  exact ⟨s, (integrable_and_mean_norm_lt hr hsq').2.1⟩

/-! ### Lemma 4 (`lem:integer_to_real`) and sharper `2σ`-covering -/

/-- Sharper covering reduction via conditional query means `μ_s = ∫ y ∂(query s)`:
any `(n, d, σ)`-counter with `σ ∈ (0, 1/3)` induces a `2σ`-multiplicative covering `R` of
`[√d σ⁻¹, n / √d] S₊^{d-1}` with `|R| ≤ |Ω|`. -/
theorem two_sigma_covering {n d : ℕ} (hd : 1 ≤ d) {Ω : Type*} [Fintype Ω]
    {C : EuclideanCounter d Ω} {σ : ℝ} (hσ0 : 0 < σ) (hσ3 : σ < 1 / 3) (hC : C.IsCounter n σ) :
    ∃ R : Finset (EuclideanSpace ℝ (Fin d)),
      R.card ≤ Fintype.card Ω ∧
      IsMultiplicativeCovering (2 * σ)
        (posShell d (Real.sqrt (d : ℝ) * σ⁻¹) ((n : ℝ) / Real.sqrt (d : ℝ)))
        (R : Set (EuclideanSpace ℝ (Fin d))) := by
  classical
  let R : Finset (EuclideanSpace ℝ (Fin d)) :=
    Finset.univ.image fun s : Ω ↦ ∫ y, y ∂(C.query s)
  refine ⟨R, Finset.card_image_le, ?_⟩
  intro x ⟨hxpos, hxlo, hxhi⟩
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hsqd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hdpos
  let fx : Fin d → ℕ := fun j ↦ Nat.floor (x j)
  let fxVec : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j ↦ (fx j : ℝ)
  have hdiff_lt : ‖x - fxVec‖ < Real.sqrt (d : ℝ) := by
    have hsq : ‖x - fxVec‖ ^ 2 < (d : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]
      calc
        ∑ j : Fin d, ‖(x - fxVec) j‖ ^ 2
          < ∑ _j : Fin d, (1 : ℝ) := by
            refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) ?_
            intro j _
            simp only [PiLp.sub_apply, fxVec, fx, Real.norm_eq_abs, sq_abs]
            have h0 : 0 ≤ x j - (Nat.floor (x j) : ℝ) := sub_nonneg.mpr (Nat.floor_le (hxpos j))
            have h1 : x j - (Nat.floor (x j) : ℝ) < 1 := by
              linarith [Nat.lt_floor_add_one (x j)]
            nlinarith
        _ = (d : ℝ) := by simp
    have h1 := Real.lt_sqrt (norm_nonneg (x - fxVec)) |>.mpr hsq
    exact h1
  have hfx_le_x : ‖fxVec‖ ≤ ‖x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [fxVec, fx, Real.norm_eq_abs, sq_abs]
    have hfl : (Nat.floor (x j) : ℝ) ≤ x j := Nat.floor_le (hxpos j)
    have hnn : 0 ≤ (Nat.floor (x j) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hsum_le_n : ∑ j : Fin d, fx j ≤ n := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d)))
      (f := fun j ↦ (fx j : ℝ))
    have hnorm_sq : ∑ j : Fin d, (fx j : ℝ) ^ 2 = ‖fxVec‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [fxVec]
    rw [Finset.card_univ, Fintype.card_fin, hnorm_sq] at hcs
    have hprod_le : (∑ j : Fin d, (fx j : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 := by
      have h1 : (d : ℝ) * ‖fxVec‖ ^ 2 ≤ (d : ℝ) * ‖x‖ ^ 2 := by
        have hfx_sq : ‖fxVec‖ ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [norm_nonneg fxVec, norm_nonneg x]
        nlinarith
      have h2 : ‖x‖ ^ 2 ≤ (n : ℝ) ^ 2 / (d : ℝ) := by
        have hdiv := (le_div_iff₀ hsqd_pos).mp hxhi
        have hsq : (‖x‖ * Real.sqrt (d : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (norm_nonneg x) hsqd_pos.le) hdiv 2
        rw [mul_pow, Real.sq_sqrt hdpos.le] at hsq
        exact (le_div_iff₀ hdpos).mpr hsq
      have h3 : (d : ℝ) * ‖x‖ ^ 2 ≤ (n : ℝ) ^ 2 := (le_div_iff₀' hdpos).mp h2
      linarith
    have hsum_real : ∑ j : Fin d, (fx j : ℝ) ≤ (n : ℝ) := by
      nlinarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin d)))
        (f := fun j ↦ (fx j : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _), Nat.cast_nonneg (α := ℝ) n]
    have hcast : ((∑ j : Fin d, fx j : ℕ) : ℝ) ≤ (n : ℝ) := by simpa using hsum_real
    exact_mod_cast hcast
  have hsum_ge1 : 1 ≤ ∑ j : Fin d, fx j := by
    have hfx_pos : 0 < ‖fxVec‖ := by
      have htri : ‖x‖ - ‖fxVec‖ ≤ ‖x - fxVec‖ := norm_sub_norm_le x fxVec
      have h3 : 3 < σ⁻¹ := by rw [lt_inv_comm₀ (by norm_num) hσ0]; linarith
      have hx3 : 3 * Real.sqrt (d : ℝ) < ‖x‖ := by nlinarith
      linarith
    by_contra h0
    have hzero : ∑ j : Fin d, fx j = 0 := by omega
    have hall : ∀ j : Fin d, fx j = 0 := fun j ↦
      (Finset.sum_eq_zero_iff.mp hzero) j (Finset.mem_univ j)
    have hfx0 : fxVec = 0 := by ext j; simp [fxVec, hall j]
    rw [hfx0, norm_zero] at hfx_pos
    exact lt_irrefl 0 hfx_pos
  obtain ⟨s, hs⟩ := exists_state_mean_lt_of_natVec hσ0 hC hsum_ge1 hsum_le_n
  refine ⟨∫ y, y ∂(C.query s),
    Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ s)), ?_⟩
  have htri : ‖x - ∫ y, y ∂(C.query s)‖ ≤ ‖x - fxVec‖ + ‖fxVec - ∫ y, y ∂(C.query s)‖ := by
    have : x - ∫ y, y ∂(C.query s) = (x - fxVec) + (fxVec - ∫ y, y ∂(C.query s)) := by abel
    rw [this]; exact norm_add_le _ _
  rw [norm_sub_rev fxVec] at htri
  have hsqd_le : Real.sqrt (d : ℝ) ≤ σ * ‖x‖ := by
    have := mul_le_mul_of_nonneg_left hxlo hσ0.le
    have heq : σ * (Real.sqrt (d : ℝ) * σ⁻¹) = Real.sqrt (d : ℝ) := by
      field_simp [hσ0.ne']
    linarith
  have hσfx : σ * ‖fxVec‖ ≤ σ * ‖x‖ := mul_le_mul_of_nonneg_left hfx_le_x hσ0.le
  linarith

/-- **Lemma 4 (`lem:integer_to_real`)**: if `Ω` is the state space of an `(n, d, σ)`-counter with
`σ < 1/3`, then there exists a `4σ`-multiplicative covering `R` of
`{x ∈ ℝ₊^d | √d σ⁻¹ ≤ ‖x‖ ≤ n / √d}` with `|R| ≤ |Ω|`. -/
theorem integer_to_real_covering {n d : ℕ} (hd : 1 ≤ d) {Ω : Type*} [Fintype Ω]
    {C : EuclideanCounter d Ω} {σ : ℝ} (hσ0 : 0 < σ) (hσ3 : σ < 1 / 3) (hC : C.IsCounter n σ) :
    ∃ R : Finset (EuclideanSpace ℝ (Fin d)),
      R.card ≤ Fintype.card Ω ∧
      IsMultiplicativeCovering (4 * σ)
        (posShell d (Real.sqrt (d : ℝ) * σ⁻¹) ((n : ℝ) / Real.sqrt (d : ℝ)))
        (R : Set (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨R, hcard, hcov⟩ := two_sigma_covering hd hσ0 hσ3 hC
  refine ⟨R, hcard, fun x hx ↦ ?_⟩
  obtain ⟨y, hyR, hxy⟩ := hcov x hx
  refine ⟨y, hyR, hxy.trans_le ?_⟩
  nlinarith [norm_nonneg x]

/-! ### Corollary 3, Part 1 (`cor:lower_bound`): Cardinality lower bound -/

/-- **Corollary 3, Part 1 (`cor:lower_bound`)**: if `Ω` is the state space of an `(n, d, σ)`-counter
with `n ≥ 1`, `d ≥ 1`, and `σ ∈ (0, 1/3)`, then
`|Ω| ≥ (1 / 3) * 2^(-d) * (4σ)^(-d) * log(n / (e σ⁻¹ d))`. -/
theorem lower_bound_card {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) {Ω : Type*} [Fintype Ω]
    {C : EuclideanCounter d Ω} {σ : ℝ} (hσ0 : 0 < σ) (hσ3 : σ < 1 / 3) (hC : C.IsCounter n σ) :
    (1 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ d * (4 * σ)⁻¹ ^ d *
        Real.log ((n : ℝ) / (Real.exp 1 * σ⁻¹ * (d : ℝ))) ≤ (Fintype.card Ω : ℝ) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  by_cases htriv : (n : ℝ) ≤ Real.exp 1 * σ⁻¹ * (d : ℝ)
  · have hlog_le : Real.log ((n : ℝ) / (Real.exp 1 * σ⁻¹ * (d : ℝ))) ≤ 0 :=
      Real.log_nonpos (by positivity) ((div_le_one (by positivity)).mpr htriv)
    have hcoeff : 0 ≤ (1 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ d * (4 * σ)⁻¹ ^ d := by positivity
    have hneg : (1 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ d * (4 * σ)⁻¹ ^ d *
        Real.log ((n : ℝ) / (Real.exp 1 * σ⁻¹ * (d : ℝ))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hcoeff hlog_le
    exact hneg.trans (Nat.cast_nonneg _)
  · push Not at htriv
    let α : ℝ := Real.sqrt (d : ℝ) * σ⁻¹
    let β : ℝ := (n : ℝ) / Real.sqrt (d : ℝ)
    have hsqd : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hdpos
    have hα : 0 < α := by dsimp [α]; positivity
    have hratio : β / α = (n : ℝ) / (σ⁻¹ * (d : ℝ)) := by
      dsimp [α, β]
      field_simp [hsqd.ne', hdpos.ne', hσ0.ne']
      exact (Real.sq_sqrt hdpos.le).symm
    have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
    have hαβ : α ≤ β := by
      have h1 : σ⁻¹ * (d : ℝ) < (n : ℝ) := by nlinarith [mul_pos (inv_pos.mpr hσ0) hdpos]
      have h2 : 1 ≤ β / α := by rw [hratio, one_le_div (by positivity)]; exact h1.le
      exact (one_le_div hα).mp h2
    obtain ⟨R, hRcard, hRcov⟩ := two_sigma_covering hd hσ0 hσ3 hC
    let γ : ℝ := (1 + 2 * σ) / (1 - 2 * σ)
    have h12σ : (1 / 3 : ℝ) < 1 - 2 * σ := by linarith
    have hγpos : 0 < γ := by dsimp [γ]; positivity
    have hγ1 : 1 < γ := by dsimp [γ]; rw [one_lt_div (by linarith)]; linarith
    have hlogγ_pos : 0 < Real.log γ := Real.log_pos hγ1
    have hlogγ_le : Real.log γ ≤ 12 * σ := by
      have h1 := Real.log_le_sub_one_of_pos hγpos
      have h2 : γ - 1 = 4 * σ / (1 - 2 * σ) := by
        dsimp [γ]; field_simp [show 1 - 2 * σ ≠ 0 by linarith]; ring
      have h3 : 4 * σ / (1 - 2 * σ) ≤ 12 * σ := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
    have hanch := cover_shell_anchored hd hα hαβ (by linarith) (by linarith) (le_refl γ) hRcov
    have hlog_ge : Real.log ((n : ℝ) / (Real.exp 1 * σ⁻¹ * (d : ℝ))) ≤ Real.log (β / α) := by
      rw [hratio]
      apply Real.log_le_log (by positivity)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hnpos (mul_pos (inv_pos.mpr hσ0) hdpos)]
    have hlog_pos : 0 < Real.log ((n : ℝ) / (Real.exp 1 * σ⁻¹ * (d : ℝ))) :=
      Real.log_pos ((one_lt_div (by positivity)).mpr htriv)
    have hpow2d : (12 * σ) ≤ 3 * (2 : ℝ) ^ (d + 1) * σ := by
      have h2ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := by
        calc
          (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
          _ ≤ (2 : ℝ) ^ (d + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    have hdiv : Real.log ((n : ℝ) / (Real.exp 1 * σ⁻¹ * (d : ℝ))) / (3 * (2 : ℝ) ^ (d + 1) * σ) ≤
        Real.log (β / α) / Real.log γ := by
      calc
        Real.log ((n : ℝ) / (Real.exp 1 * σ⁻¹ * (d : ℝ))) / (3 * (2 : ℝ) ^ (d + 1) * σ)
          ≤ Real.log ((n : ℝ) / (Real.exp 1 * σ⁻¹ * (d : ℝ))) / Real.log γ :=
            div_le_div_of_nonneg_left hlog_pos.le hlogγ_pos (hlogγ_le.trans hpow2d)
        _ ≤ Real.log (β / α) / Real.log γ :=
            div_le_div_of_nonneg_right hlog_ge hlogγ_pos.le
    have halg : (1 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ d * (4 * σ)⁻¹ ^ d =
        (2 : ℝ)⁻¹ ^ d * (2 * σ)⁻¹ ^ (d - 1) / (3 * (2 : ℝ) ^ (d + 1) * σ) := by
      have hpow_split : (2 * σ)⁻¹ ^ (d - 1) * (2 * σ)⁻¹ = (2 * σ)⁻¹ ^ d := by
        rw [← pow_succ, Nat.sub_add_cancel hd]
      have h4split : (4 * σ)⁻¹ ^ d = (2 : ℝ)⁻¹ ^ d * (2 * σ)⁻¹ ^ d := by
        rw [← mul_pow, ← mul_inv]; congr 1; ring
      have h2inv : (2 : ℝ)⁻¹ ^ d * (2 : ℝ) ^ d = 1 := by rw [← mul_pow]; norm_num
      rw [h4split, ← hpow_split]
      have h2d : (2 : ℝ) ^ (d + 1) = 2 * (2 : ℝ) ^ d := by rw [pow_succ]; ring
      rw [h2d]
      have hne2d : (2 : ℝ) ^ d ≠ 0 := by positivity
      field_simp [hσ0.ne', hne2d]
      rw [← mul_pow]; norm_num
    have hcard_cast : (R.card : ℝ) ≤ (Fintype.card Ω : ℝ) := by exact_mod_cast hRcard
    calc
      (1 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ d * (4 * σ)⁻¹ ^ d *
          Real.log ((n : ℝ) / (Real.exp 1 * σ⁻¹ * (d : ℝ)))
        = (2 : ℝ)⁻¹ ^ d * (2 * σ)⁻¹ ^ (d - 1) *
            (Real.log ((n : ℝ) / (Real.exp 1 * σ⁻¹ * (d : ℝ))) / (3 * (2 : ℝ) ^ (d + 1) * σ)) := by
          rw [halg]; ring
      _ ≤ (2 : ℝ)⁻¹ ^ d * (2 * σ)⁻¹ ^ (d - 1) * (Real.log (β / α) / Real.log γ) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ ≤ (R.card : ℝ) := hanch
      _ ≤ (Fintype.card Ω : ℝ) := hcard_cast

/-! ### Counterexamples to the unconditioned bit lower bound -/

/-- Exact stream-buffer counter storing up to `n` raw coordinates in `Fin d`, with state space
size `(n + 1) * d^n`. Used to demonstrate the large-`d` failure of the unconditioned lower bound.
-/
@[ext]
structure StreamBuf (n d : ℕ) where
  /-- Number of stream elements recorded so far (`0..n`). -/
  len : Fin (n + 1)
  /-- Buffer storing the recorded stream elements in slots `0, ..., len - 1`. -/
  buf : Fin n → Fin d

/-- Explicit `Fintype` instance on `StreamBuf n d`. -/
instance instFintypeStreamBuf (n d : ℕ) : Fintype (StreamBuf n d) :=
  Fintype.ofEquiv (Fin (n + 1) × (Fin n → Fin d))
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun s ↦ (s.len, s.buf)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- `StreamBuf n d` is nonempty when `d ≥ 1`. -/
instance instNonemptyStreamBuf {n d : ℕ} [NeZero d] : Nonempty (StreamBuf n d) :=
  ⟨⟨⟨0, Nat.succ_pos n⟩, fun _ ↦ 0⟩⟩

private theorem card_streamBuf (n d : ℕ) :
    Fintype.card (StreamBuf n d) = (n + 1) * d ^ n := by
  rw [Fintype.card_congr
    { toFun := fun s : StreamBuf n d ↦ (s.len, s.buf)
      invFun := fun p ↦ ⟨p.1, p.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }]
  simp [Fintype.card_prod, Fintype.card_pi]

private def streamBufToList {n d : ℕ} (s : StreamBuf n d) : List (Fin d) :=
  ((List.finRange n).take s.len.val).map s.buf

private noncomputable def bufCounter (n d : ℕ) [NeZero d] : EuclideanCounter d (StreamBuf n d) where
  init := PMF.pure ⟨⟨0, Nat.succ_pos n⟩, fun _ ↦ 0⟩
  step := fun s j ↦
    PMF.pure <|
      if h : s.len.val < n then
        ⟨⟨s.len.val + 1, Nat.succ_lt_succ h⟩, Function.update s.buf ⟨s.len.val, h⟩ j⟩
      else s
  query := fun s ↦ Measure.dirac (countVec (streamBufToList s))
  query_isProbabilityMeasure := fun _ ↦ Measure.dirac.isProbabilityMeasure

private theorem bufCounter_runState_list (n d : ℕ) [NeZero d] (w : List (Fin d))
    (hw : w.length ≤ n) :
    ∃ s : StreamBuf n d,
      (bufCounter n d).runState w = PMF.pure s ∧
      s.len.val = w.length ∧
      streamBufToList s = w := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨⟨⟨0, Nat.succ_pos n⟩, fun _ ↦ 0⟩, by simp [bufCounter], rfl, ?_⟩
    simp [streamBufToList]
  | append_singleton w j ih =>
    have hw' : w.length ≤ n := by simp at hw; omega
    obtain ⟨s, hs_run, hs_len, hs_list⟩ := ih hw'
    have hlt : s.len.val < n := by simp at hw; omega
    let s' : StreamBuf n d :=
      ⟨⟨s.len.val + 1, Nat.succ_lt_succ hlt⟩, Function.update s.buf ⟨s.len.val, hlt⟩ j⟩
    refine ⟨s', ?_, by simp [s', hs_len], ?_⟩
    · rw [EuclideanCounter.runState_append_singleton, hs_run, PMF.pure_bind]
      simp [bufCounter, hlt, s']
    · have htake : (List.finRange n).take (s.len.val + 1) =
          (List.finRange n).take s.len.val ++ [⟨s.len.val, hlt⟩] := by
        have hget : (List.finRange n)[s.len.val]'(by simpa using hlt) = ⟨s.len.val, hlt⟩ := by
          simp
        rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hlt), hget]
        simp
      have hmap_old : ((List.finRange n).take s.len.val).map s'.buf =
          ((List.finRange n).take s.len.val).map s.buf := by
        refine List.map_congr_left fun i hi ↦ ?_
        have hi_lt : i.val < s.len.val := by
          obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hi
          have hkl : k < s.len.val := by
            have := List.length_take_le s.len.val (List.finRange n)
            omega
          have h1 : ((List.finRange n).take s.len.val)[k]'hk = (List.finRange n)[k]'(by
            simp; omega) := List.getElem_take
          rw [h1] at hget
          simp only [List.getElem_finRange] at hget
          rw [← hget]
          exact hkl
        have hne : i ≠ ⟨s.len.val, hlt⟩ := fun h ↦ by simp [h] at hi_lt
        exact Function.update_of_ne hne j s.buf
      simp only [streamBufToList, s', htake, List.map_append, List.map_singleton]
      rw [hmap_old, Function.update_self]
      simpa [streamBufToList] using congrArg (· ++ [j]) hs_list

private theorem bufCounter_isCounter (n d : ℕ) [NeZero d] {σ : ℝ} (hσ : 0 < σ) :
    (bufCounter n d).IsCounter n σ := by
  intro w hw1 hwn
  have hmeas : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (‖y - countVec w‖ ^ 2)) := by fun_prop
  rw [EuclideanCounter.lintegral_outputMeasure_dirac (bufCounter n d)
    (fun s ↦ countVec (streamBufToList s)) (fun _ ↦ rfl) w hmeas]
  obtain ⟨s₀, hs_run, _, hs_list⟩ := bufCounter_runState_list n d w hwn
  rw [hs_run]
  have hzero : ∑ s : StreamBuf n d,
      (PMF.pure s₀) s * ENNReal.ofReal (‖countVec (streamBufToList s) - countVec w‖ ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hs : s = s₀
    · subst hs; simp [hs_list]
    · simp [PMF.pure_apply, hs]
  rw [hzero]
  exact ENNReal.ofReal_pos.mpr (mul_pos (sq_pos_of_pos hσ) (norm_sq_countVec_pos hw1))

private theorem exp_two_le_eight : Real.exp 2 ≤ (8 : ℝ) := by
  have he : Real.exp 1 < 2.8 := by
    have := Real.exp_one_lt_d9
    linarith
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  rw [h2]
  nlinarith [Real.exp_pos 1]

/-- **Counterexample 1 (small `σ`, fixed `n = 8, d = 1`)** to the unconditioned bit lower bound in
Theorem 1 (`thm:main`, `main.tex:126`) and Corollary 3 (`cor:lower_bound`, `main.tex:500-501`):
for every `c > 0` and `C₀ : ℝ`, there exist `n ≥ e²`, `d ≥ 1`, `σ ∈ (0, 1/16)`, and an
`(n, d, σ)`-counter violating `log₂ |Ω| ≥ log₂ log₂ n + c d log₂(σ⁻¹) - C₀`. -/
theorem lower_bound_bits_counterexample_small_sigma {c : ℝ} (hc : 0 < c) (C₀ : ℝ) :
    ∃ (n d : ℕ) (σ : ℝ) (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω)
      (alg : EuclideanCounter d Ω),
      Real.exp 2 ≤ (n : ℝ) ∧ 1 ≤ d ∧ 0 < σ ∧ σ < 1 / 16 ∧ alg.IsCounter n σ ∧
      Real.logb 2 (Fintype.card Ω : ℝ) <
        Real.logb 2 (Real.logb 2 (n : ℝ)) + c * (d : ℝ) * Real.logb 2 σ⁻¹ - C₀ := by
  let K : ℕ := max 5 (Nat.ceil ((Real.logb 2 9 + |C₀| + 1) / c))
  have hK5 : 5 ≤ K := le_max_left _ _
  have hKbig : (Real.logb 2 9 + |C₀| + 1) / c ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 5 _)
  let σ : ℝ := ((2 : ℝ) ^ K)⁻¹
  have hσ0 : 0 < σ := by dsimp [σ]; positivity
  have hσ16 : σ < 1 / 16 := by
    dsimp [σ]
    have h32 : (16 : ℝ) < (2 : ℝ) ^ K := by
      calc
        (16 : ℝ) < (2 : ℝ) ^ (5 : ℕ) := by norm_num
        _ ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hK5
    rw [inv_lt_comm₀ (by positivity) (by norm_num)]
    norm_num; exact h32
  refine ⟨8, 1, σ, Fin 1 → Fin 9, inferInstance, inferInstance, detCounter 8 1,
    exp_two_le_eight, le_rfl, hσ0, hσ16, detCounter_isCounter 8 1 hσ0, ?_⟩
  have hcard : (Fintype.card (Fin 1 → Fin 9) : ℝ) = 9 := by simp
  have hlog8 : Real.logb 2 (8 : ℝ) = 3 := by
    have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [this, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
  have hloglog8 : 0 ≤ Real.logb 2 (Real.logb 2 (8 : ℝ)) := by
    rw [hlog8]; exact Real.logb_nonneg (by norm_num) (by norm_num)
  have hlogσ : Real.logb 2 σ⁻¹ = (K : ℝ) := by
    dsimp [σ]
    rw [inv_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hcK : Real.logb 2 9 + |C₀| + 1 ≤ c * (K : ℝ) := by
    have := (div_le_iff₀ hc).mp hKbig
    linarith
  have hC0 : C₀ ≤ |C₀| := le_abs_self C₀
  rw [hcard, hlogσ]
  norm_num
  linarith

private theorem sq_le_two_pow_of_four_le (m : ℕ) (hm : 4 ≤ m) :
    m ^ 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

/-- **Counterexample 2 (large `d`, fixed `n = 8, σ = 1/32`)** to the unconditioned bit lower bound
in Theorem 1 (`thm:main`, `main.tex:126`) and Corollary 3 (`cor:lower_bound`, `main.tex:500-501`):
for every `c > 0` and `C₀ : ℝ`, there exist `n ≥ e²`, `d ≥ 1`, `σ ∈ (0, 1/16)`, and an
`(n, d, σ)`-counter violating `log₂ |Ω| ≥ log₂ log₂ n + c d log₂(σ⁻¹) - C₀`. -/
theorem lower_bound_bits_counterexample_large_dim {c : ℝ} (hc : 0 < c) (C₀ : ℝ) :
    ∃ (n d : ℕ) (σ : ℝ) (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω)
      (alg : EuclideanCounter d Ω),
      Real.exp 2 ≤ (n : ℝ) ∧ 1 ≤ d ∧ 0 < σ ∧ σ < 1 / 16 ∧ alg.IsCounter n σ ∧
      Real.logb 2 (Fintype.card Ω : ℝ) <
        Real.logb 2 (Real.logb 2 (n : ℝ)) + c * (d : ℝ) * Real.logb 2 σ⁻¹ - C₀ := by
  let M : ℕ := max 4 (Nat.ceil ((8 + Real.logb 2 9 + |C₀| + 1) / (5 * c)))
  let d : ℕ := 2 ^ M
  have hM4 : 4 ≤ M := le_max_left _ _
  have hd1 : 1 ≤ d := Nat.one_le_two_pow
  have : NeZero d := ⟨by omega⟩
  refine ⟨8, d, 1 / 32, StreamBuf 8 d, inferInstance, inferInstance, bufCounter 8 d,
    exp_two_le_eight, hd1, by norm_num, by norm_num, bufCounter_isCounter 8 d (by norm_num), ?_⟩
  have hcard : (Fintype.card (StreamBuf 8 d) : ℝ) = 9 * (2 : ℝ) ^ (8 * M) := by
    rw [card_streamBuf]
    dsimp [d]
    rw [← pow_mul, mul_comm M 8]
    push_cast; norm_num
  have hlog_card : Real.logb 2 (Fintype.card (StreamBuf 8 d) : ℝ) =
      Real.logb 2 9 + (8 * M : ℝ) := by
    rw [hcard, Real.logb_mul (by norm_num) (by positivity), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one]
    push_cast; ring
  have hlog8 : Real.logb 2 (8 : ℝ) = 3 := by
    have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [this, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
  have hloglog8 : 0 ≤ Real.logb 2 (Real.logb 2 (8 : ℝ)) := by
    rw [hlog8]; exact Real.logb_nonneg (by norm_num) (by norm_num)
  have hlog32 : Real.logb 2 (1 / 32 : ℝ)⁻¹ = 5 := by
    have : (1 / 32 : ℝ)⁻¹ = (2 : ℝ) ^ (5 : ℕ) := by norm_num
    rw [this, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
  have hM_ge : (8 + Real.logb 2 9 + |C₀| + 1) / (5 * c) ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 4 _)
  have h5cM : 8 + Real.logb 2 9 + |C₀| + 1 ≤ 5 * c * (M : ℝ) := by
    have := (div_le_iff₀ (show 0 < 5 * c by positivity)).mp hM_ge
    linarith
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  have hMsq : (M : ℝ) ^ 2 ≤ (d : ℝ) := by
    dsimp [d]
    exact_mod_cast sq_le_two_pow_of_four_le M hM4
  have hlog9_nn : 0 ≤ Real.logb 2 9 := Real.logb_nonneg (by norm_num) (by norm_num)
  have hC0 : C₀ ≤ |C₀| := le_abs_self C₀
  have hstep1 : Real.logb 2 9 + 8 * (M : ℝ) + |C₀| + 1 ≤
      (8 + Real.logb 2 9 + |C₀| + 1) * (M : ℝ) := by
    nlinarith [abs_nonneg C₀]
  have hstep2 : (8 + Real.logb 2 9 + |C₀| + 1) * (M : ℝ) ≤ 5 * c * (M : ℝ) ^ 2 := by
    nlinarith
  have hstep3 : 5 * c * (M : ℝ) ^ 2 ≤ 5 * c * (d : ℝ) :=
    mul_le_mul_of_nonneg_left hMsq (by positivity)
  rw [hlog_card, hlog32]
  push_cast
  linarith

/-! ### Corollary 3, Part 2 (`cor:lower_bound`, repaired): Bit lower bound -/

private noncomputable def oneDimChain (σ : ℝ) : ℕ → ℕ
  | 0 => Nat.ceil σ⁻¹
  | m + 1 => Nat.floor (((1 + σ) / (1 - σ)) * (oneDimChain σ m : ℝ)) + 1

private theorem one_dim_card_ge {n : ℕ} {Ω : Type*} [Fintype Ω]
    {C : EuclideanCounter 1 Ω} {σ : ℝ} (hσ0 : 0 < σ) (hσ16 : σ < 1 / 16)
    (hn : σ⁻¹ ≤ (n : ℝ) ^ (2 / 3 : ℝ)) (hC : C.IsCounter n σ) :
    (7 / 100 : ℝ) * σ⁻¹ * Real.logb 2 (n : ℝ) ≤ (Fintype.card Ω : ℝ) := by
  have hσinv16 : (16 : ℝ) < σ⁻¹ := by rw [lt_inv_comm₀ (by norm_num) hσ0]; linarith
  have hn64 : (64 : ℝ) < (n : ℝ) := by
    have hpow : (16 : ℝ) ^ (3 : ℕ) < ((n : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) :=
      pow_lt_pow_left₀ (hσinv16.trans_le hn) (by norm_num) (by norm_num)
    have hrhs : ((n : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = (n : ℝ) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
      norm_num
    rw [hrhs] at hpow
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hn1 : 1 ≤ n := by
    have : 64 < n := by exact_mod_cast hn64
    omega
  let a : ℕ → ℕ := oneDimChain σ
  have ha0 : a 0 = Nat.ceil σ⁻¹ := rfl
  have hasucc : ∀ m, a (m + 1) = Nat.floor (((1 + σ) / (1 - σ)) * (a m : ℝ)) + 1 := fun _ ↦ rfl
  have ha_ge : ∀ m, σ⁻¹ ≤ (a m : ℝ) := by
    intro m
    induction m with
    | zero => exact Nat.le_ceil σ⁻¹
    | succ k ih =>
      rw [hasucc]
      have hratio : 1 ≤ (1 + σ) / (1 - σ) := by rw [one_le_div (by linarith)]; linarith
      have hge1 : (a k : ℝ) ≤ ((1 + σ) / (1 - σ)) * (a k : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (a k)]
      have hlt := Nat.lt_floor_add_one (((1 + σ) / (1 - σ)) * (a k : ℝ))
      push_cast
      linarith
  have ha_step_gt : ∀ m, ((1 + σ) / (1 - σ)) * (a m : ℝ) < (a (m + 1) : ℝ) := by
    intro m
    rw [hasucc]
    push_cast
    exact Nat.lt_floor_add_one _
  have ha_mono : StrictMono a := by
    refine strictMono_nat_of_lt_succ fun m ↦ ?_
    have hgt := ha_step_gt m
    have h1 : (a m : ℝ) < ((1 + σ) / (1 - σ)) * (a m : ℝ) := by
      have hr : 1 < (1 + σ) / (1 - σ) := by rw [one_lt_div (by linarith)]; linarith
      have hapos : 0 < (a m : ℝ) := (inv_pos.mpr hσ0).trans_le (ha_ge m)
      nlinarith
    exact_mod_cast h1.trans hgt
  let γ : ℝ := 1 + (47 / 15 : ℝ) * σ
  have hγpos : 0 < γ := by dsimp [γ]; positivity
  have hγ1 : 1 < γ := by dsimp [γ]; linarith
  have ha_upper : ∀ m, (a m : ℝ) ≤ (17 / 16 : ℝ) * σ⁻¹ * γ ^ m := by
    intro m
    induction m with
    | zero =>
      rw [ha0, pow_zero, mul_one]
      have hlt : (Nat.ceil σ⁻¹ : ℝ) < σ⁻¹ + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith
    | succ k ih =>
      rw [hasucc, pow_succ]
      have hfl : (Nat.floor (((1 + σ) / (1 - σ)) * (a k : ℝ)) : ℝ) ≤
          ((1 + σ) / (1 - σ)) * (a k : ℝ) :=
        Nat.floor_le (mul_nonneg (div_nonneg (by linarith) (by linarith)) (Nat.cast_nonneg _))
      have h1le : 1 ≤ σ * (a k : ℝ) := by
        have := mul_le_mul_of_nonneg_left (ha_ge k) hσ0.le
        rwa [mul_inv_cancel₀ hσ0.ne'] at this
      have hcoef : (1 + σ) / (1 - σ) + σ ≤ γ := by
        dsimp [γ]
        have h15 : (15 / 16 : ℝ) < 1 - σ := by linarith
        have hdiv : 2 * σ / (1 - σ) ≤ (32 / 15 : ℝ) * σ := by
          rw [div_le_iff₀ (by linarith)]; nlinarith
        have hident : (1 + σ) / (1 - σ) = 1 + 2 * σ / (1 - σ) := by
          field_simp [show 1 - σ ≠ 0 by linarith]; ring
        linarith
      push_cast
      have hstep : ((1 + σ) / (1 - σ)) * (a k : ℝ) + 1 ≤ γ * (a k : ℝ) := by
        have h1 : ((1 + σ) / (1 - σ)) * (a k : ℝ) + 1 ≤ ((1 + σ) / (1 - σ) + σ) * (a k : ℝ) := by
          linarith
        have h2 : ((1 + σ) / (1 - σ) + σ) * (a k : ℝ) ≤ γ * (a k : ℝ) :=
          mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)
        exact h1.trans h2
      calc
        (Nat.floor (((1 + σ) / (1 - σ)) * (a k : ℝ)) : ℝ) + 1
          ≤ ((1 + σ) / (1 - σ)) * (a k : ℝ) + 1 := by linarith
        _ ≤ γ * (a k : ℝ) := hstep
        _ ≤ γ * ((17 / 16 : ℝ) * σ⁻¹ * γ ^ k) := mul_le_mul_of_nonneg_left ih hγpos.le
        _ = (17 / 16 : ℝ) * σ⁻¹ * (γ ^ k * γ) := by ring
  -- Count `m` with `a m ≤ n`
  have hlogγ_pos : 0 < Real.log γ := Real.log_pos hγ1
  have hlogγ_le : Real.log γ ≤ (47 / 15 : ℝ) * σ := by
    have := Real.log_le_sub_one_of_pos hγpos
    dsimp [γ] at this; linarith
  have hns_ge : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) * σ := by
    have hmul := mul_le_mul_of_nonneg_right hn hσ0.le
    rw [inv_mul_cancel₀ hσ0.ne'] at hmul
    have hpow : (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    have hpos : 0 < (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have h1 : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) * ((n : ℝ) ^ (2 / 3 : ℝ) * σ) := by
      nlinarith [Real.rpow_pos_of_pos (show (0 : ℝ) < (n : ℝ) by linarith) (1 / 3 : ℝ)]
    linarith [show (n : ℝ) ^ (1 / 3 : ℝ) * ((n : ℝ) ^ (2 / 3 : ℝ) * σ) = (n : ℝ) * σ by
      rw [← mul_assoc, hpow]]
  have harg_gt1 : 1 < (16 / 17 : ℝ) * (n : ℝ) * σ := by
    have hn3 : (4 : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ) := by
      have hrhs : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
        norm_num
      have hpow : (4 : ℝ) ^ (3 : ℕ) < ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) := by
        rw [hrhs]; norm_num; exact_mod_cast hn64
      by_contra hle
      push Not at hle
      have : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) ≤ (4 : ℝ) ^ (3 : ℕ) :=
        pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) _) hle 3
      linarith
    linarith
  let M : ℕ := Nat.floor (Real.log ((16 / 17 : ℝ) * (n : ℝ) * σ) / Real.log γ)
  have ham_le_n : ∀ m ≤ M, a m ≤ n := by
    intro m hm
    have hm_real : (m : ℝ) ≤ Real.log ((16 / 17 : ℝ) * (n : ℝ) * σ) / Real.log γ :=
      (Nat.cast_le.mpr hm).trans
        (Nat.floor_le (div_nonneg (Real.log_nonneg harg_gt1.le) hlogγ_pos.le))
    have hmul : (m : ℝ) * Real.log γ ≤ Real.log ((16 / 17 : ℝ) * (n : ℝ) * σ) :=
      (le_div_iff₀ hlogγ_pos).mp hm_real
    have hγm : γ ^ m ≤ (16 / 17 : ℝ) * (n : ℝ) * σ := by
      rw [← Real.exp_log (pow_pos hγpos m), Real.log_pow]
      calc
        Real.exp ((m : ℝ) * Real.log γ) ≤ Real.exp (Real.log ((16 / 17 : ℝ) * (n : ℝ) * σ)) :=
          Real.exp_le_exp.mpr hmul
        _ = (16 / 17 : ℝ) * (n : ℝ) * σ := Real.exp_log (by linarith)
    have ham_real : (a m : ℝ) ≤ (n : ℝ) := by
      calc
        (a m : ℝ) ≤ (17 / 16 : ℝ) * σ⁻¹ * γ ^ m := ha_upper m
        _ ≤ (17 / 16 : ℝ) * σ⁻¹ * ((16 / 17 : ℝ) * (n : ℝ) * σ) :=
          mul_le_mul_of_nonneg_left hγm (by positivity)
        _ = (n : ℝ) := by field_simp [hσ0.ne']
    exact_mod_cast ham_real
  -- Each `m ∈ Fin (M + 1)` chooses a state `stateOf m : Ω` with `|μ - a m| < σ * a m`, all distinct
  have hex : ∀ m : Fin (M + 1), ∃ s : Ω,
      ‖(∫ y, y ∂(C.query s)) - WithLp.toLp 2 (fun _ : Fin 1 ↦ (a m.val : ℝ))‖ <
        σ * ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (a m.val : ℝ))‖ := by
    intro m
    have ha1 : 1 ≤ a m.val := by
      have h := ha_ge m.val
      have : (1 : ℝ) < (a m.val : ℝ) := by linarith
      exact_mod_cast this.le
    exact exists_state_mean_lt_of_natVec hσ0 hC (by simpa using ha1)
      (by simpa using ham_le_n m.val (Nat.lt_succ_iff.mp m.isLt))
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro m₁ m₂ hfeq
    by_contra hne
    have hsep : ∀ p q : Fin (M + 1), p.val < q.val → f p ≠ f q := by
      intro p q hpq heq
      have hp := hf p
      have hq := hf q
      rw [heq] at hp
      have hnorm_eq : ∀ k : ℕ, ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (k : ℝ))‖ = (k : ℝ) := by
        intro k
        rw [EuclideanSpace.norm_eq]
        simp [Real.sqrt_sq (Nat.cast_nonneg k)]
      have hdist_eq : ∀ (v : EuclideanSpace ℝ (Fin 1)) (k : ℕ),
          ‖v - WithLp.toLp 2 (fun _ : Fin 1 ↦ (k : ℝ))‖ = |v 0 - (k : ℝ)| := by
        intro v k
        rw [EuclideanSpace.norm_eq]
        simp [Real.sqrt_sq_eq_abs]
      rw [hnorm_eq, hdist_eq] at hp hq
      let μ0 : ℝ := (∫ y, y ∂(C.query (f q))) 0
      have hupper : μ0 < (1 + σ) * (a p.val : ℝ) := by
        have := (abs_lt.mp hp).2; linarith
      have hlower : (1 - σ) * (a q.val : ℝ) < μ0 := by
        have := (abs_lt.mp hq).1; linarith
      have hstep : ((1 + σ) / (1 - σ)) * (a p.val : ℝ) < (a q.val : ℝ) := by
        have h1 := ha_step_gt p.val
        have h2 : a (p.val + 1) ≤ a q.val := ha_mono.monotone hpq
        have h2' : (a (p.val + 1) : ℝ) ≤ (a q.val : ℝ) := by exact_mod_cast h2
        linarith
      have hmul : (1 + σ) * (a p.val : ℝ) < (1 - σ) * (a q.val : ℝ) := by
        have := (div_lt_iff₀ (show 0 < 1 - σ by linarith)).mp (by
          simpa [div_mul_eq_mul_div] using hstep)
        linarith
      linarith
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hsep m₁ m₂ hlt hfeq
    · exact hsep m₂ m₁ hgt hfeq.symm
  have hcard_ge : ((M + 1 : ℕ) : ℝ) ≤ (Fintype.card Ω : ℝ) := by
    have := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_fin] at this
    exact_mod_cast this
  -- Numerical lower bound on `Real.log ((16/17) * n * σ) / Real.log γ`
  have hlog_num : (61 / 192 : ℝ) * Real.log (n : ℝ) ≤
      Real.log ((16 / 17 : ℝ) * (n : ℝ) * σ) := by
    have hlogn4 : (4 : ℝ) < Real.log (n : ℝ) := by
      have h64 : Real.exp 4 < (64 : ℝ) := by
        have h2 := exp_two_le_eight
        have h2lt : Real.exp 2 < (8 : ℝ) := by
          have he : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
          have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          rw [this]; nlinarith [Real.exp_pos 1]
        have h4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
        rw [h4]; nlinarith [Real.exp_pos 2]
      exact (Real.lt_log_iff_exp_lt (by linarith)).mpr (h64.trans hn64)
    have hlog1716 : Real.log (17 / 16 : ℝ) ≤ 1 / 16 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 17 / 16 by norm_num)
      linarith
    have hlog1617 : -(1 / 16 : ℝ) ≤ Real.log (16 / 17 : ℝ) := by
      have : (16 / 17 : ℝ) = (17 / 16 : ℝ)⁻¹ := by norm_num
      rw [this, Real.log_inv]; linarith
    have hlog_ns : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log ((n : ℝ) * σ) := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) hns_ge
      rwa [Real.log_rpow (by linarith)] at h1
    have hsplit : Real.log ((16 / 17 : ℝ) * (n : ℝ) * σ) =
        Real.log (16 / 17 : ℝ) + Real.log ((n : ℝ) * σ) := by
      rw [mul_assoc, Real.log_mul (by norm_num) (by positivity)]
    rw [hsplit]
    linarith
  have hlog2_gt : (693 / 1000 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlogn_eq : Real.log (n : ℝ) = Real.log 2 * Real.logb 2 (n : ℝ) := by
    rw [Real.logb, mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne']
  have hlog2n_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hconst : (7 / 100 : ℝ) ≤ (61 / 192 : ℝ) * Real.log 2 / (47 / 15 : ℝ) := by
    nlinarith
  calc
    (7 / 100 : ℝ) * σ⁻¹ * Real.logb 2 (n : ℝ)
      ≤ ((61 / 192 : ℝ) * Real.log 2 / (47 / 15 : ℝ)) * σ⁻¹ * Real.logb 2 (n : ℝ) := by
        gcongr
    _ = ((61 / 192 : ℝ) * Real.log (n : ℝ)) / ((47 / 15 : ℝ) * σ) := by
        rw [hlogn_eq]; field_simp [hσ0.ne']
    _ ≤ Real.log ((16 / 17 : ℝ) * (n : ℝ) * σ) / Real.log γ := by
        have hpos_num : 0 ≤ (61 / 192 : ℝ) * Real.log (n : ℝ) :=
          mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
        calc
          ((61 / 192 : ℝ) * Real.log (n : ℝ)) / ((47 / 15 : ℝ) * σ)
            ≤ ((61 / 192 : ℝ) * Real.log (n : ℝ)) / Real.log γ :=
              div_le_div_of_nonneg_left hpos_num hlogγ_pos hlogγ_le
          _ ≤ Real.log ((16 / 17 : ℝ) * (n : ℝ) * σ) / Real.log γ :=
              div_le_div_of_nonneg_right hlog_num hlogγ_pos.le
    _ ≤ ((M + 1 : ℕ) : ℝ) := by push_cast; exact (Nat.lt_floor_add_one _).le
    _ ≤ (Fintype.card Ω : ℝ) := hcard_ge

private theorem high_dim_card_ge {n d : ℕ} (hn_gt2 : (2 : ℝ) < (n : ℝ)) (hd2 : 2 ≤ d)
    {Ω : Type*} [Fintype Ω] {C : EuclideanCounter d Ω}
    {σ : ℝ} (hσ0 : 0 < σ) (hσ16 : σ < 1 / 16)
    (hreg : (d : ℝ) * σ⁻¹ ≤ (n : ℝ) ^ (2 / 3 : ℝ)) (hC : C.IsCounter n σ) :
    (1 / 8 : ℝ) * (4 : ℝ)⁻¹ ^ d * σ⁻¹ ^ d * Real.logb 2 (n : ℝ) ≤ (Fintype.card Ω : ℝ) := by
  have hd : 1 ≤ d := by omega
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hlog2n_pos : 0 < Real.logb 2 (n : ℝ) := Real.logb_pos (by norm_num) (by linarith)
  let α : ℝ := Real.sqrt (d : ℝ) * σ⁻¹
  let β : ℝ := (n : ℝ) / Real.sqrt (d : ℝ)
  have hsqd : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hdpos
  have hα : 0 < α := by dsimp [α]; positivity
  have hratio : β / α = (n : ℝ) / ((d : ℝ) * σ⁻¹) := by
    dsimp [α, β]
    field_simp [hsqd.ne', hdpos.ne', hσ0.ne']
    exact (Real.sq_sqrt hdpos.le).symm
  have hratio_ge : (n : ℝ) ^ (1 / 3 : ℝ) ≤ β / α := by
    rw [hratio, le_div_iff₀ (by positivity)]
    have hpow : (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    calc
      (n : ℝ) ^ (1 / 3 : ℝ) * ((d : ℝ) * σ⁻¹)
        ≤ (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left hreg (Real.rpow_nonneg (by linarith) _)
      _ = (n : ℝ) := hpow
  have hαβ : α ≤ β := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    exact (one_le_div hα).mp (h1.trans hratio_ge)
  obtain ⟨R, hRcard, hRcov⟩ := two_sigma_covering hd hσ0 (by linarith) hC
  let γ : ℝ := (1 + 2 * σ) / (1 - 2 * σ)
  have hγ1 : 1 < γ := by dsimp [γ]; rw [one_lt_div (by linarith)]; linarith
  have hlogγ_pos : 0 < Real.log γ := Real.log_pos hγ1
  have hlogγ_le : Real.log γ ≤ (32 / 7 : ℝ) * σ := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < γ by linarith)
    have h2 : γ - 1 = 4 * σ / (1 - 2 * σ) := by
      dsimp [γ]; field_simp [show 1 - 2 * σ ≠ 0 by linarith]; ring
    have h3 : 4 * σ / (1 - 2 * σ) ≤ (32 / 7 : ℝ) * σ := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hanch := cover_shell_anchored_sharp hd2 hα hαβ (by linarith) (by linarith)
    (le_refl γ) hRcov
  have hgeom : (7 / 3 : ℝ) ≤
      (4 * (d : ℝ) / ((d : ℝ) + 1)) * Real.sqrt (1 - (2 * σ) ^ 2) := by
    have hd_cast : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    have hfrac : (8 / 3 : ℝ) ≤ 4 * (d : ℝ) / ((d : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    have hsq : (7 / 8 : ℝ) ≤ Real.sqrt (1 - (2 * σ) ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by nlinarith)]; nlinarith
    nlinarith
  have hlog_ba : (1 / 8 : ℝ) * Real.logb 2 (n : ℝ) ≤ Real.log (β / α) := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) hratio_ge
    rw [Real.log_rpow (by linarith)] at h1
    have h2 : Real.log (n : ℝ) = Real.log 2 * Real.logb 2 (n : ℝ) := by
      rw [Real.logb, mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne']
    have h3 : (1 / 8 : ℝ) ≤ Real.log 2 / 3 := by linarith [Real.log_two_gt_d9]
    rw [h2] at h1
    nlinarith
  have hdiv_step : (1 / (2 * σ)) * ((1 / 8 : ℝ) * Real.logb 2 (n : ℝ)) ≤
      (7 / 3 : ℝ) * (Real.log (β / α) / Real.log γ) := by
    have hcoef : (1 / (2 * σ)) ≤ (7 / 3 : ℝ) / ((32 / 7 : ℝ) * σ) := by
      have h1 : (7 / 3 : ℝ) / ((32 / 7 : ℝ) * σ) = (49 / 96 : ℝ) / σ := by
        field_simp [hσ0.ne']; ring
      rw [h1, div_le_div_iff₀ (by positivity) hσ0]
      linarith
    have h1 : (1 / (2 * σ)) * ((1 / 8 : ℝ) * Real.logb 2 (n : ℝ)) ≤
        ((7 / 3 : ℝ) / ((32 / 7 : ℝ) * σ)) * Real.log (β / α) :=
      mul_le_mul hcoef hlog_ba (by positivity) (by positivity)
    have h2 : ((7 / 3 : ℝ) / ((32 / 7 : ℝ) * σ)) * Real.log (β / α) ≤
        (7 / 3 : ℝ) * (Real.log (β / α) / Real.log γ) := by
      have hba_nn : 0 ≤ Real.log (β / α) := by
        linarith [mul_pos (by norm_num : (0 : ℝ) < 1 / 8) hlog2n_pos]
      rw [div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hba_nn hlogγ_pos hlogγ_le) (by norm_num)
    exact h1.trans h2
  have hpow_2 : (2 : ℝ)⁻¹ ^ d * (2 : ℝ)⁻¹ ^ d = (4 : ℝ)⁻¹ ^ d := by
    rw [← mul_pow]; norm_num
  have hpow_2split : (2 * σ)⁻¹ ^ (d - 1) * (1 / (2 * σ)) = (2 : ℝ)⁻¹ ^ d * σ⁻¹ ^ d := by
    rw [one_div, ← pow_succ, Nat.sub_add_cancel hd, mul_inv, mul_pow]
  have hR_le : (R.card : ℝ) ≤ (Fintype.card Ω : ℝ) := by exact_mod_cast hRcard
  have hba_div_nn : 0 ≤ Real.log (β / α) / Real.log γ :=
    div_nonneg (by linarith [mul_pos (by norm_num : (0 : ℝ) < 1 / 8) hlog2n_pos]) hlogγ_pos.le
  calc
    (1 / 8 : ℝ) * (4 : ℝ)⁻¹ ^ d * σ⁻¹ ^ d * Real.logb 2 (n : ℝ)
      = (2 : ℝ)⁻¹ ^ d * (2 * σ)⁻¹ ^ (d - 1) *
          ((1 / (2 * σ)) * ((1 / 8 : ℝ) * Real.logb 2 (n : ℝ))) := by
        rw [← hpow_2]
        have hstep : (2 : ℝ)⁻¹ ^ d * (2 * σ)⁻¹ ^ (d - 1) *
            ((1 / (2 * σ)) * ((1 / 8 : ℝ) * Real.logb 2 (n : ℝ))) =
            (2 : ℝ)⁻¹ ^ d * ((2 * σ)⁻¹ ^ (d - 1) * (1 / (2 * σ))) *
              ((1 / 8 : ℝ) * Real.logb 2 (n : ℝ)) := by ring
        rw [hstep, hpow_2split]; ring
    _ ≤ (2 : ℝ)⁻¹ ^ d * (2 * σ)⁻¹ ^ (d - 1) *
          ((7 / 3 : ℝ) * (Real.log (β / α) / Real.log γ)) :=
        mul_le_mul_of_nonneg_left hdiv_step (by positivity)
    _ ≤ (2 : ℝ)⁻¹ ^ d * (2 * σ)⁻¹ ^ (d - 1) *
          ((4 * (d : ℝ) / ((d : ℝ) + 1)) * Real.sqrt (1 - (2 * σ) ^ 2)) *
          (Real.log (β / α) / Real.log γ) := by
        rw [← mul_assoc]
        have h1 : (2 : ℝ)⁻¹ ^ d * (2 * σ)⁻¹ ^ (d - 1) * (7 / 3 : ℝ) ≤
            (2 : ℝ)⁻¹ ^ d * (2 * σ)⁻¹ ^ (d - 1) *
              ((4 * (d : ℝ) / ((d : ℝ) + 1)) * Real.sqrt (1 - (2 * σ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
        exact mul_le_mul_of_nonneg_right h1 hba_div_nn
    _ ≤ (R.card : ℝ) := hanch
    _ ≤ (Fintype.card Ω : ℝ) := hR_le

/-- **Corollary 3, Part 2 (`cor:lower_bound`, repaired)**: for all `n ≥ e²`, `d ≥ 1`, and
`σ ∈ (0, 1/16)` in the sublinear regime `d σ⁻¹ ≤ n^(2/3)` (matching `n / (d σ⁻¹) ≥ n^(1/3)` in
`main.tex:508`), every `(n, d, σ)`-counter with state space `Ω` satisfies
`log₂ |Ω| ≥ log₂ log₂ n + (1 / 32) d log₂(σ⁻¹)`. -/
theorem lower_bound_bits {n d : ℕ} (hn : Real.exp 2 ≤ (n : ℝ)) (hd : 1 ≤ d)
    {Ω : Type*} [Fintype Ω] {C : EuclideanCounter d Ω}
    {σ : ℝ} (hσ0 : 0 < σ) (hσ16 : σ < 1 / 16)
    (hreg : (d : ℝ) * σ⁻¹ ≤ (n : ℝ) ^ (2 / 3 : ℝ)) (hC : C.IsCounter n σ) :
    Real.logb 2 (Real.logb 2 (n : ℝ)) + (1 / 32 : ℝ) * (d : ℝ) * Real.logb 2 σ⁻¹ ≤
      Real.logb 2 (Fintype.card Ω : ℝ) := by
  have hσinv16 : (16 : ℝ) < σ⁻¹ := by rw [lt_inv_comm₀ (by norm_num) hσ0]; linarith
  have hlogσ4 : (4 : ℝ) < Real.logb 2 σ⁻¹ := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
    norm_num; exact hσinv16
  have hn_gt2 : (2 : ℝ) < (n : ℝ) := by
    have : (2 : ℝ) < Real.exp 2 := by
      have h1 := Real.add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num)
      linarith
    linarith
  have hlog2n_pos : 0 < Real.logb 2 (n : ℝ) :=
    Real.logb_pos (by norm_num) (by linarith)
  by_cases hd2 : 2 ≤ d
  · have hcard_lower := high_dim_card_ge hn_gt2 hd2 hσ0 hσ16 hreg hC
    have hlog_card : Real.logb 2 ((1 / 8 : ℝ) * (4 : ℝ)⁻¹ ^ d * σ⁻¹ ^ d * Real.logb 2 (n : ℝ)) ≤
        Real.logb 2 (Fintype.card Ω : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hcard_lower
    have hlog_expand :
        Real.logb 2 ((1 / 8 : ℝ) * (4 : ℝ)⁻¹ ^ d * σ⁻¹ ^ d * Real.logb 2 (n : ℝ)) =
        -3 - 2 * (d : ℝ) + (d : ℝ) * Real.logb 2 σ⁻¹ + Real.logb 2 (Real.logb 2 (n : ℝ)) := by
      rw [Real.logb_mul (by positivity) hlog2n_pos.ne',
        Real.logb_mul (by positivity) (by positivity),
        Real.logb_mul (by norm_num) (by positivity),
        Real.logb_pow, Real.logb_pow]
      have h18 : Real.logb 2 (1 / 8 : ℝ) = -3 := by
        have : (1 / 8 : ℝ) = ((2 : ℝ) ^ (3 : ℕ))⁻¹ := by norm_num
        rw [this, Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
      have h14 : Real.logb 2 (4 : ℝ)⁻¹ = -2 := by
        have : (4 : ℝ)⁻¹ = ((2 : ℝ) ^ (2 : ℕ))⁻¹ := by norm_num
        rw [this, Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
      rw [h18, h14]; ring
    rw [hlog_expand] at hlog_card
    have hd_cast : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    have hgap : (1 / 32 : ℝ) * (d : ℝ) * Real.logb 2 σ⁻¹ ≤
        -3 - 2 * (d : ℝ) + (d : ℝ) * Real.logb 2 σ⁻¹ := by
      have h1 : 3 ≤ (3 / 8 : ℝ) * ((d : ℝ) * Real.logb 2 σ⁻¹) := by nlinarith
      have h2 : 2 * (d : ℝ) ≤ (1 / 2 : ℝ) * ((d : ℝ) * Real.logb 2 σ⁻¹) := by nlinarith
      nlinarith
    linarith
  · have hd1 : d = 1 := by omega
    subst hd1
    have hreg1 : σ⁻¹ ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by simpa using hreg
    have hcard_lower := one_dim_card_ge hσ0 hσ16 hreg1 hC
    have hlog_card : Real.logb 2 ((7 / 100 : ℝ) * σ⁻¹ * Real.logb 2 (n : ℝ)) ≤
        Real.logb 2 (Fintype.card Ω : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hcard_lower
    rw [Real.logb_mul (by positivity) hlog2n_pos.ne',
      Real.logb_mul (by norm_num) (by positivity)] at hlog_card
    have hlog7 : -(31 / 8 : ℝ) ≤ Real.logb 2 (7 / 100 : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]
      have hpow : ((2 : ℝ) ^ (-(31 / 8 : ℝ))) ^ (8 : ℕ) ≤ (7 / 100 : ℝ) ^ (8 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        have hexp : -(31 / 8 : ℝ) * (8 : ℕ) = (-31 : ℤ) := by norm_num
        rw [hexp, Real.rpow_intCast]
        norm_num
      by_contra hlt
      push Not at hlt
      have : (7 / 100 : ℝ) ^ (8 : ℕ) < ((2 : ℝ) ^ (-(31 / 8 : ℝ))) ^ (8 : ℕ) :=
        pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
      linarith
    simp only [Nat.cast_one, mul_one]
    linarith

end Papers.arxiv_2411_03071
