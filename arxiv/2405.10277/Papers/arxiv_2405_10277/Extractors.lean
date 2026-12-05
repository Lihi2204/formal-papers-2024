module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Golovnev, Zeyu Guo, Pooya Hatami,
   Satyajeet Nagargoje, Chao Yan, "Hilbert Functions and Low-Degree Randomness Extractors",
   arXiv:2405.10277, https://arxiv.org/abs/2405.10277. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2405_10277.FixedSourceExtractor
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Single-Bit Low-Degree Extractors for Small Families

Formalizes Theorem 8.1 (`thm:extr` / `thm:intro-extractor`) of Golovnev, Guo, Hatami, Nagargoje,
and Yan, *Hilbert Functions and Low-Degree Randomness Extractors* (`arXiv:2405.10277`):

* `dist_bind_le_sum_dist` and `dist_map_le_of_isCloseToConvexComb`: convex-combination stability
  of deterministic extraction.
* `extr_exponent_ge`: exponential domination (`30 k^{d/2} / n^2 ≤ δ^2 \binom{ℓ}{\le d} / (C n^2)`).
* `prob_isBitExtractor_convex_ge` (Theorem 8.1, `thm:extr` / `thm:intro-extractor`): for all
  sufficiently large `n` (`n ≥ 2^100`), every `d ≥ 6`, and every family `𝒴` whose elements are
  `ε'`-close to convex combinations of a finite min-entropy-`≥ k` family `𝒳` (`k ≥ 5 log₂ n`),
  a uniformly random `p ∈ F2Poly n d` is an `((2d / k^{1/4})^d + ε')`-extractor for `𝒴` with
  probability at least `1 - |𝒳| · exp(3n - 30 k^{d/2} / n²)`.
-/

public section

namespace Papers.arxiv_2405_10277

open Finset
open scoped Cslib.Probability.PMF

/-! ### Convex Combination Stability & Factorial Bounds -/

section ExtractorHelpers

private theorem pmf_toOuterMeasure_le_one {α : Type*} (μ : PMF α) (s : Set α) :
    μ.toOuterMeasure s ≤ 1 := by
  rw [PMF.toOuterMeasure_apply, ← μ.tsum_coe]
  exact tsum_le_tsum (fun a => Set.indicator_le_self s μ a)

private theorem pmf_toOuterMeasure_ne_top {α : Type*} (μ : PMF α) (s : Set α) :
    μ.toOuterMeasure s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one μ s)

private theorem pmf_toOuterMeasure_univ {α : Type*} (μ : PMF α) :
    μ.toOuterMeasure Set.univ = 1 := by
  rw [PMF.toOuterMeasure_apply]
  simp [μ.tsum_coe]

private theorem pmf_toOuterMeasure_union_le {α : Type*} (μ : PMF α) (s t : Set α) :
    μ.toOuterMeasure (s ∪ t) ≤ μ.toOuterMeasure s + μ.toOuterMeasure t := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
    ← tsum_add]
  refine tsum_le_tsum fun a => ?_
  by_cases hs : a ∈ s <;> by_cases ht : a ∈ t <;> simp [hs, ht]

private theorem pmf_toOuterMeasure_biUnion_finset_le {α ι : Type*} (μ : PMF α)
    (I : Finset ι) (f : ι → Set α) :
    μ.toOuterMeasure (⋃ i ∈ I, f i) ≤ ∑ i ∈ I, μ.toOuterMeasure (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    exact (pmf_toOuterMeasure_union_le μ _ _).trans (add_le_add le_rfl ih)

/-- Convexity of statistical distance in the first argument:
`Δ(w.bind f, U) ≤ ∑_i w(i) Δ(f_i, U)`. -/
theorem dist_bind_le_sum_dist {ι β : Type*} [Fintype ι] [Fintype β]
    (w : PMF ι) (f : ι → PMF β) (U : PMF β) :
    dist (w.bind f) U ≤ ∑ i : ι, (w i).toReal * dist (f i) U := by
  rw [Cslib.Probability.PMF.dist_eq]
  simp_rw [Cslib.Probability.PMF.dist_eq]
  have hw_sum : ∑ i : ι, (w i).toReal = 1 := by
    rw [← ENNReal.toReal_one, ← w.tsum_coe, tsum_fintype,
      ENNReal.toReal_sum fun i _ => w.apply_ne_top i]
  have hterm : ∀ b : β,
      |((w.bind f) b).toReal - (U b).toReal| ≤
        ∑ i : ι, (w i).toReal * |(f i b).toReal - (U b).toReal| := by
    intro b
    have hbind : ((w.bind f) b).toReal = ∑ i : ι, (w i).toReal * (f i b).toReal := by
      rw [PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top (w.apply_ne_top i) ((f i).apply_ne_top b)]
      refine Finset.sum_congr rfl fun i _ => ENNReal.toReal_mul
    have hsub : ((w.bind f) b).toReal - (U b).toReal =
        ∑ i : ι, (w i).toReal * ((f i b).toReal - (U b).toReal) := by
      rw [hbind]
      calc ∑ i : ι, (w i).toReal * (f i b).toReal - (U b).toReal
          = ∑ i : ι, (w i).toReal * (f i b).toReal - (∑ i : ι, (w i).toReal) * (U b).toReal := by
              rw [hw_sum, one_mul]
        _ = ∑ i : ι, (w i).toReal * ((f i b).toReal - (U b).toReal) := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsub]
    calc |∑ i : ι, (w i).toReal * ((f i b).toReal - (U b).toReal)|
        ≤ ∑ i : ι, |(w i).toReal * ((f i b).toReal - (U b).toReal)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : ι, (w i).toReal * |(f i b).toReal - (U b).toReal| := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  calc (∑ b : β, |((w.bind f) b).toReal - (U b).toReal|) / 2
      ≤ (∑ b : β, ∑ i : ι, (w i).toReal * |(f i b).toReal - (U b).toReal|) / 2 :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun b _ => hterm b) (by norm_num)
    _ = (∑ i : ι, ∑ b : β, (w i).toReal * |(f i b).toReal - (U b).toReal|) / 2 := by
        rw [Finset.sum_comm]
    _ = ∑ i : ι, (w i).toReal * ((∑ b : β, |(f i b).toReal - (U b).toReal|) / 2) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum, mul_div_assoc]

/-- If `ext` maps every `X ∈ 𝒳` to within statistical distance `δ` of `U`, and `Y` is `ε'`-close
to a convex combination of `𝒳`, then `dist (Y.map ext) U ≤ δ + ε'`. -/
theorem dist_map_le_of_isCloseToConvexComb {α β : Type*} [Fintype α] [Fintype β]
    {𝒳 : Set (PMF α)} {ε' δ : ℝ} {Y : PMF α} {ext : α → β} {U : PMF β}
    (hY : IsCloseToConvexComb 𝒳 ε' Y)
    (hext : ∀ X ∈ 𝒳, dist (X.map ext) U ≤ δ) :
    dist (Y.map ext) U ≤ δ + ε' := by
  obtain ⟨Z, hZconv, hYZ⟩ := isCloseToConvexComb_iff.mp hY
  obtain ⟨ι, hfin, w, X, hX, rfl⟩ := isConvexComb_iff.mp hZconv
  have : Fintype ι := hfin
  have h1 : dist (Y.map ext) ((w.bind X).map ext) ≤ ε' :=
    (Cslib.Probability.PMF.dist_map_le Y (w.bind X) ext).trans hYZ
  have h2 : dist ((w.bind X).map ext) U ≤ δ := by
    have hmap : (w.bind X).map ext = w.bind (fun i => (X i).map ext) := by
      simp [PMF.map_bind]
    rw [hmap]
    have hle := dist_bind_le_sum_dist w (fun i => (X i).map ext) U
    have hsum : ∑ i : ι, (w i).toReal * dist ((X i).map ext) U ≤ ∑ i : ι, (w i).toReal * δ := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ w.support
      · exact mul_le_mul_of_nonneg_left (hext (X i) (hX i hi)) ENNReal.toReal_nonneg
      · have h0 : w i = 0 := (PMF.apply_eq_zero_iff w i).mpr hi
        simp [h0]
    have hw1 : ∑ i : ι, (w i).toReal = 1 := by
      rw [← ENNReal.toReal_one, ← w.tsum_coe, tsum_fintype,
        ENNReal.toReal_sum fun i _ => w.apply_ne_top i]
    rw [← Finset.sum_mul, hw1, one_mul] at hsum
    exact hle.trans hsum
  exact (dist_triangle (Y.map ext) ((w.bind X).map ext) U).trans (by linarith)

/-- Elementary factorial upper bound `d! ≤ (d / 2)^d` for all `d ≥ 6`. -/
theorem factorial_le_half_pow {d : ℕ} (hd : 6 ≤ d) :
    (d.factorial : ℝ) ≤ ((d : ℝ) / 2) ^ d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ m hm ih =>
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hstep : (2 : ℝ) ≤ ((m + 1 : ℝ) / (m : ℝ)) ^ m := by
      have h1 : (m + 1 : ℝ) / (m : ℝ) = 1 + 1 / (m : ℝ) := by field_simp
      rw [h1]
      have hbern := one_add_mul_le_pow
        (show (-2 : ℝ) ≤ 1 / (m : ℝ) by linarith [show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity]) m
      have hmul : (m : ℝ) * (1 / (m : ℝ)) = 1 := by field_simp
      linarith
    have hmul_pow : ((m : ℝ) / 2) ^ m * (m + 1 : ℝ) ≤ (((m + 1 : ℝ)) / 2) ^ (m + 1) := by
      rw [pow_succ, div_pow, div_pow]
      have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hm_pow : (m : ℝ) ^ m * 2 ≤ (m + 1 : ℝ) ^ m := by
        have h := mul_le_mul_of_nonneg_left hstep (show (0 : ℝ) ≤ (m : ℝ) ^ m by positivity)
        rw [div_pow] at h
        have hcancel : (m : ℝ) ^ m * ((m + 1 : ℝ) ^ m / (m : ℝ) ^ m) = (m + 1 : ℝ) ^ m := by
          field_simp [(show (0 : ℝ) < (m : ℝ) ^ m by positivity).ne']
        rwa [hcancel] at h
      have hstep2 : (m : ℝ) ^ m / (2 : ℝ) ^ m * (m + 1 : ℝ) ≤
          (m + 1 : ℝ) ^ m / (2 : ℝ) ^ m * ((m + 1 : ℝ) / 2) := by
        have hdiv : (m : ℝ) ^ m / (2 : ℝ) ^ m * 2 ≤ (m + 1 : ℝ) ^ m / (2 : ℝ) ^ m := by
          rw [← mul_div_right_comm]
          exact div_le_div_of_nonneg_right hm_pow h2m.le
        nlinarith [show (0 : ℝ) < (m + 1 : ℝ) / 2 by positivity]
      exact hstep2
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    calc ((m : ℝ) + 1) * (m.factorial : ℝ)
        ≤ ((m : ℝ) + 1) * ((m : ℝ) / 2) ^ m :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = ((m : ℝ) / 2) ^ m * ((m : ℝ) + 1) := mul_comm _ _
      _ ≤ (((m : ℝ) + 1) / 2) ^ (m + 1) := hmul_pow

/-- Lower bound `((ℓ - d : ℝ) ^ d) / d! ≤ C(ℓ, d)` for `d ≤ ℓ`. -/
theorem sub_pow_div_factorial_le_choose {ℓ d : ℕ} (hdℓ : d ≤ ℓ) :
    ((ℓ - d : ℕ) : ℝ) ^ d / (d.factorial : ℝ) ≤ (Nat.choose ℓ d : ℝ) := by
  have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  rw [div_le_iff₀ hfac_pos]
  have hnat : (ℓ - d) ^ d ≤ Nat.choose ℓ d * d.factorial := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    have hdesc : ∀ m : ℕ, ∏ j ∈ Finset.range d, (m - j) = m.descFactorial d := by
      intro m
      clear hdℓ ℓ hfac_pos
      induction d with
      | zero => simp
      | succ t ih => rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ, mul_comm]
    rw [← hdesc ℓ]
    calc (ℓ - d) ^ d = ∏ _j ∈ Finset.range d, (ℓ - d) := by simp
      _ ≤ ∏ j ∈ Finset.range d, (ℓ - j) := Finset.prod_le_prod fun j hj => by
          have := Finset.mem_range.mp hj; omega
  exact_mod_cast hnat

/-- Core exponential domination lemma for `thm:extr` (and multi-output Quarter Repair):
for `n ≥ 2 ^ 100`, `d ≥ 6`, `k ≥ 5 log₂ n`, and any `δ > 0` with `δ < 1/2` and
`δ ≥ (2d / k_base^{1/4})^d` where `k ≤ k_base ≤ 2 * k`, we have
`30 * k^{d/2} / n^2 ≤ δ^2 * chooseLe ℓ d / (7 * 32^2 * n^2)` where
`ℓ = Nat.floor (k/2 - log₂(32n / δ))`. -/
theorem extr_exponent_ge {n d k : ℕ} {k_base δ : ℝ}
    (hn : 2 ^ 100 ≤ n) (hd : 6 ≤ d)
    (hk_log : 5 * Real.logb 2 n ≤ (k : ℝ))
    (hk_lo : (k : ℝ) ≤ k_base) (hk_hi : k_base ≤ 2 * (k : ℝ))
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1 / 2)
    (hδ_ge : (2 * (d : ℝ) / k_base ^ ((1 : ℝ) / 4)) ^ d ≤ δ) :
    let ℓ : ℕ := Nat.floor ((k : ℝ) / 2 - Real.logb 2 (32 * n / δ))
    let C : ℝ := 7 * (32 : ℝ) ^ 2
    30 * (k : ℝ) ^ ((d : ℝ) / 2) / (n : ℝ) ^ 2 ≤
      δ ^ 2 * (chooseLe ℓ d : ℝ) / (C * (n : ℝ) ^ 2) := by
  intro ℓ C
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_ge100 : (100 : ℝ) ≤ Real.logb 2 n := by
    have h1 : (2 : ℝ) ^ (100 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
    simpa [Real.logb_pow] using h2
  have hk_ge500 : (500 : ℝ) ≤ (k : ℝ) := by linarith
  have hk_pos : (0 : ℝ) < k := by linarith
  have hkb_pos : (0 : ℝ) < k_base := by linarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  -- Step 1: `2 * d < k_base ^ (1/4)` from `δ < 1/2`.
  have h2d_lt : 2 * (d : ℝ) < k_base ^ ((1 : ℝ) / 4) := by
    by_contra hge
    push Not at hge
    have h1 : (1 : ℝ) ≤ 2 * (d : ℝ) / k_base ^ ((1 : ℝ) / 4) :=
      (one_le_div (by positivity)).mpr hge
    have h2 : (1 : ℝ) ≤ (2 * (d : ℝ) / k_base ^ ((1 : ℝ) / 4)) ^ d := one_le_pow₀ h1
    linarith
  -- Step 2: `k_base ^ (1/4) ≤ k / 50`.
  have hkb_q_le : k_base ^ ((1 : ℝ) / 4) ≤ (k : ℝ) / 50 := by
    have hpow4 : k_base ≤ ((k : ℝ) / 50) ^ 4 := by
      have h1 : (2 : ℝ) * (50 : ℝ) ^ 4 ≤ (k : ℝ) ^ 3 := by
        have : (500 : ℝ) ^ 3 ≤ (k : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hk_ge500 3
        linarith [show (2 : ℝ) * (50 : ℝ) ^ 4 = 12500000 by norm_num,
          show (500 : ℝ) ^ 3 = 125000000 by norm_num]
      have h2 : 2 * (k : ℝ) ≤ (k : ℝ) ^ 4 / (50 : ℝ) ^ 4 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 50 ^ 4)]
        have : (k : ℝ) ^ 4 = (k : ℝ) * (k : ℝ) ^ 3 := by ring
        rw [this]
        nlinarith
      rw [div_pow]; linarith
    have h4 := Real.rpow_le_rpow hkb_pos.le hpow4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hcancel : (((k : ℝ) / 50) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = (k : ℝ) / 50 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rwa [hcancel] at h4
  -- Step 3: `Real.logb 2 (1 / δ) ≤ k_base ^ (1/4)`.
  have hlog_inv_δ : Real.logb 2 (1 / δ) ≤ k_base ^ ((1 : ℝ) / 4) := by
    have h1 : 1 / δ ≤ (k_base ^ ((1 : ℝ) / 4) / (2 * (d : ℝ))) ^ d := by
      have hpos_rhs : 0 < (2 * (d : ℝ) / k_base ^ ((1 : ℝ) / 4)) ^ d := by positivity
      calc 1 / δ ≤ 1 / (2 * (d : ℝ) / k_base ^ ((1 : ℝ) / 4)) ^ d :=
            one_div_le_one_div_of_le hpos_rhs hδ_ge
        _ = (k_base ^ ((1 : ℝ) / 4) / (2 * (d : ℝ))) ^ d := by
            rw [one_div, ← inv_pow, inv_div]
    have hlog1 : Real.logb 2 (1 / δ) ≤
        (d : ℝ) * Real.logb 2 (k_base ^ ((1 : ℝ) / 4) / (2 * (d : ℝ))) := by
      have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
      rwa [Real.logb_pow] at h2
    have hlog_le : Real.log (k_base ^ ((1 : ℝ) / 4) / (2 * (d : ℝ))) ≤
        k_base ^ ((1 : ℝ) / 4) / (2 * (d : ℝ)) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    calc Real.logb 2 (1 / δ)
        ≤ (d : ℝ) * (Real.log (k_base ^ ((1 : ℝ) / 4) / (2 * (d : ℝ))) / Real.log 2) := hlog1
      _ ≤ (d : ℝ) * ((k_base ^ ((1 : ℝ) / 4) / (2 * (d : ℝ))) / Real.log 2) := by
          gcongr
      _ = k_base ^ ((1 : ℝ) / 4) / (2 * Real.log 2) := by field_simp [hd_pos.ne']
      _ ≤ k_base ^ ((1 : ℝ) / 4) / 1 := by
          exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      _ = k_base ^ ((1 : ℝ) / 4) := div_one _
  -- Step 4: `k / 4 ≤ ℓ - d` (and in particular `d ≤ ℓ`).
  have hℓ_sub_d_ge : (k : ℝ) / 4 ≤ ((ℓ - d : ℕ) : ℝ) := by
    have hlog_split : Real.logb 2 (32 * n / δ) = 5 + Real.logb 2 n + Real.logb 2 (1 / δ) := by
      rw [show (32 : ℝ) * n / δ = (32 * n) * (1 / δ) by ring,
        Real.logb_mul (by positivity) (by positivity),
        Real.logb_mul (by norm_num) hn_pos.ne',
        show (32 : ℝ) =
          (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      ring
    have hℓ_real_ge : (k : ℝ) * (7 / 25) - 5 ≤ (k : ℝ) / 2 - Real.logb 2 (32 * n / δ) := by
      rw [hlog_split]
      linarith
    have hℓ_ge : (k : ℝ) * (7 / 25) - 6 ≤ (ℓ : ℝ) := by
      have hlt := Nat.sub_one_lt_floor ((k : ℝ) / 2 - Real.logb 2 (32 * n / δ))
      linarith
    have hd_le_k100 : (d : ℝ) ≤ (k : ℝ) / 100 := by linarith
    have hd_le_ℓ : d ≤ ℓ := by
      have : (d : ℝ) ≤ (ℓ : ℝ) := by linarith
      exact_mod_cast this
    rw [Nat.cast_sub hd_le_ℓ]
    linarith
  have hd_le_ℓ : d ≤ ℓ := by
    by_contra hlt
    push Not at hlt
    have h0 : ℓ - d = 0 := by omega
    rw [h0, Nat.cast_zero] at hℓ_sub_d_ge
    linarith
  -- Step 5: Bound `δ^2 * chooseLe ℓ d` from below via `factorial_le_half_pow`.
  have hchooseLe : ((k : ℝ) / (2 * (d : ℝ))) ^ d ≤ (chooseLe ℓ d : ℝ) := by
    have h1 : (Nat.choose ℓ d : ℝ) ≤ (chooseLe ℓ d : ℝ) := by
      have := choose_add_one_le_chooseLe (k := ℓ) (by omega : 1 ≤ d)
      exact_mod_cast (show Nat.choose ℓ d ≤ chooseLe ℓ d by omega)
    have h2 := sub_pow_div_factorial_le_choose hd_le_ℓ
    have hfac := factorial_le_half_pow hd
    have h3 : ((k : ℝ) / 4) ^ d / ((d : ℝ) / 2) ^ d ≤
      ((ℓ - d : ℕ) : ℝ) ^ d / (d.factorial : ℝ) := by
      have hnum : ((k : ℝ) / 4) ^ d ≤ ((ℓ - d : ℕ) : ℝ) ^ d :=
        pow_le_pow_left₀ (by positivity) hℓ_sub_d_ge d
      calc ((k : ℝ) / 4) ^ d / ((d : ℝ) / 2) ^ d
          ≤ ((ℓ - d : ℕ) : ℝ) ^ d / ((d : ℝ) / 2) ^ d :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ ((ℓ - d : ℕ) : ℝ) ^ d / (d.factorial : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos d)) hfac
    have heq : ((k : ℝ) / 4) ^ d / ((d : ℝ) / 2) ^ d = ((k : ℝ) / (2 * (d : ℝ))) ^ d := by
      rw [← div_pow]; congr 1; field_simp [hd_pos.ne']; ring
    linarith
  have hδ2_ge : (2 * (d : ℝ)) ^ (2 * d) / (k_base ^ ((d : ℝ) / 2)) ≤ δ ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hδ_ge 2
    have hlhs : ((2 * (d : ℝ) / k_base ^ ((1 : ℝ) / 4)) ^ d) ^ 2 =
        (2 * (d : ℝ)) ^ (2 * d) / (k_base ^ ((d : ℝ) / 2)) := by
      rw [← pow_mul, mul_comm d 2, div_pow]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul hkb_pos.le]
      congr 1; push_cast; ring
    rwa [hlhs] at hsq
  have hprod_ge : ((2 * (d : ℝ)) ^ d / (2 : ℝ) ^ ((d : ℝ) / 2)) * (k : ℝ) ^ ((d : ℝ) / 2) ≤
      δ ^ 2 * (chooseLe ℓ d : ℝ) := by
    have hkb_rpow : k_base ^ ((d : ℝ) / 2) ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * (k : ℝ) ^ ((d : ℝ) / 2) := by
      rw [← Real.mul_rpow (by norm_num) hk_pos.le]
      exact Real.rpow_le_rpow hkb_pos.le hk_hi (by positivity)
    have hmain : ((2 * (d : ℝ)) ^ (2 * d) / ((2 : ℝ) ^ ((d : ℝ) / 2) * (k : ℝ) ^ ((d : ℝ) / 2))) *
        ((k : ℝ) / (2 * (d : ℝ))) ^ d =
        ((2 * (d : ℝ)) ^ d / (2 : ℝ) ^ ((d : ℝ) / 2)) * (k : ℝ) ^ ((d : ℝ) / 2) := by
      rw [div_pow, show 2 * d = d + d by omega, pow_add]
      have hk_split : (k : ℝ) ^ d = (k : ℝ) ^ ((d : ℝ) / 2) * (k : ℝ) ^ ((d : ℝ) / 2) := by
        rw [← Real.rpow_add hk_pos, ← Real.rpow_natCast]; congr 1; ring
      rw [hk_split]
      field_simp [(show (0 : ℝ) < (2 * (d : ℝ)) ^ d by positivity).ne',
        (show (0 : ℝ) < (2 : ℝ) ^ ((d : ℝ) / 2) by positivity).ne',
        (show (0 : ℝ) < (k : ℝ) ^ ((d : ℝ) / 2) by positivity).ne']
    calc ((2 * (d : ℝ)) ^ d / (2 : ℝ) ^ ((d : ℝ) / 2)) * (k : ℝ) ^ ((d : ℝ) / 2)
        = ((2 * (d : ℝ)) ^ (2 * d) / ((2 : ℝ) ^ ((d : ℝ) / 2) * (k : ℝ) ^ ((d : ℝ) / 2))) *
            ((k : ℝ) / (2 * (d : ℝ))) ^ d := hmain.symm
      _ ≤ ((2 * (d : ℝ)) ^ (2 * d) / k_base ^ ((d : ℝ) / 2)) * ((k : ℝ) / (2 * (d : ℝ))) ^ d := by
          gcongr
      _ ≤ δ ^ 2 * (chooseLe ℓ d : ℝ) :=
          mul_le_mul hδ2_ge hchooseLe (by positivity) (by positivity)
  -- Step 6: Constant check `(2d)^d / 2^(d/2) ≥ 30 * 7168 = 215040` for all `d ≥ 6`.
  have hconst : 30 * C ≤ (2 * (d : ℝ)) ^ d / (2 : ℝ) ^ ((d : ℝ) / 2) := by
    have hsq_ge : (30 * C) ^ 2 ≤ ((2 * (d : ℝ)) ^ d / (2 : ℝ) ^ ((d : ℝ) / 2)) ^ 2 := by
      rw [div_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((d : ℝ) / 2)) 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have h2d : ((d : ℝ) / 2) * (2 : ℕ) = (d : ℝ) := by push_cast; ring
      rw [h2d, Real.rpow_natCast, ← pow_mul, mul_comm d 2, pow_mul, ← div_pow]
      have hbase : (72 : ℝ) ≤ (2 * (d : ℝ)) ^ 2 / 2 := by
        have hd6 : (6 : ℝ) ≤ d := by exact_mod_cast hd
        nlinarith
      have h72 : (30 * C) ^ 2 ≤ (72 : ℝ) ^ 6 := by
        dsimp only [C]; norm_num
      have hpow : (72 : ℝ) ^ 6 ≤ ((2 * (d : ℝ)) ^ 2 / 2) ^ d :=
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 72) hd).trans
          (pow_le_pow_left₀ (by norm_num) hbase d)
      exact h72.trans hpow
    nlinarith [show (0 : ℝ) ≤ 30 * C by positivity,
      show (0 : ℝ) ≤ (2 * (d : ℝ)) ^ d / (2 : ℝ) ^ ((d : ℝ) / 2) by positivity]
  have hC_pos : (0 : ℝ) < C := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 30 * C * (k : ℝ) ^ ((d : ℝ) / 2) ≤ δ ^ 2 * (chooseLe ℓ d : ℝ) :=
    (mul_le_mul_of_nonneg_right hconst (by positivity)).trans hprod_ge
  nlinarith [show (0 : ℝ) < (n : ℝ) ^ 2 by positivity]

end ExtractorHelpers

/-! ### Theorem 8.1 (`thm:extr`) -/

section SmallFamilyExtractors

/-- **Theorem 8.1 (`thm:extr` / `thm:intro-extractor`)**: for all sufficiently large `n`
(`n ≥ 2 ^ 100`), every `d ≥ 6`, every finite family `𝒳` of distributions over `𝔽_2^n` of
min-entropy `k ≥ 5 log₂ n`, and every family `𝒴` whose members are `ε'`-close to convex
combinations of `𝒳`, a uniformly random polynomial `p ∈ F2Poly n d` is an
`((2d / k^{1/4})^d + ε')`-extractor for `𝒴` with probability at least
`1 - |𝒳| · exp(3n - 30 k^{d/2} / n²)`. -/
theorem prob_isBitExtractor_convex_ge :
    ∃ N₀ : ℕ, ∀ {n d k : ℕ}, N₀ ≤ n → 6 ≤ d → 5 * Real.logb 2 n ≤ (k : ℝ) →
      ∀ (𝒳 : Finset (PMF (Fin n → ZMod 2)))
        (_h𝒳 : ∀ X ∈ 𝒳, (k : ℝ) ≤ Cslib.Probability.PMF.minEntropy X)
        (𝒴 : Set (PMF (Fin n → ZMod 2))) {ε' : ℝ}
        (_h𝒴 : ∀ Y ∈ 𝒴, IsCloseToConvexComb (𝒳 : Set _) ε' Y),
      let ε : ℝ := (2 * (d : ℝ) / (k : ℝ) ^ ((1 : ℝ) / 4)) ^ d + ε'
      1 - (𝒳.card : ℝ) * Real.exp (3 * n - 30 * (k : ℝ) ^ ((d : ℝ) / 2) / (n : ℝ) ^ 2) ≤
        ((Cslib.Probability.PMF.uniformOfFintype (F2Poly n d)).toOuterMeasure
          {p : F2Poly n d | IsBitExtractor (fun x => MvPolynomial.eval x p.1) 𝒴 k ε}).toReal := by
  classical
  refine ⟨2 ^ 100, fun {n d k} hn hd hk_log 𝒳 h𝒳 𝒴 {ε'} h𝒴 => ?_⟩
  intro ε
  have hn1 : 1 ≤ n := by omega
  have hlog100 : (100 : ℝ) ≤ Real.logb 2 n := by
    have h1 : (2 : ℝ) ^ (100 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
    simpa [Real.logb_pow] using h2
  have hk1 : 1 ≤ k := by
    have : (500 : ℝ) ≤ k := by linarith
    exact_mod_cast (by linarith : (1 : ℝ) ≤ k)
  -- Handle `𝒴 = ∅` or `ε ≥ 1 / 2` trivially.
  rcases Set.eq_empty_or_nonempty 𝒴 with rfl | ⟨Y₀, hY₀⟩
  · have hall : {p : F2Poly n d |
        IsBitExtractor (fun x => MvPolynomial.eval x p.1) ∅ k ε} = Set.univ := by
      ext p; simp [isBitExtractor_iff]
    rw [hall, pmf_toOuterMeasure_univ, ENNReal.toReal_one]
    have : 0 ≤ (𝒳.card : ℝ) * Real.exp (3 * n - 30 * (k : ℝ) ^ ((d : ℝ) / 2) / (n : ℝ) ^ 2) := by
      positivity
    linarith
  have hε'_nn : 0 ≤ ε' := by
    obtain ⟨Z, _, hdist⟩ := isCloseToConvexComb_iff.mp (h𝒴 Y₀ hY₀)
    exact dist_nonneg.trans hdist
  set δ : ℝ := (2 * (d : ℝ) / (k : ℝ) ^ ((1 : ℝ) / 4)) ^ d
  by_cases hδ_half : 1 / 2 ≤ δ
  · have hall : {p : F2Poly n d |
        IsBitExtractor (fun x => MvPolynomial.eval x p.1) 𝒴 k ε} = Set.univ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, isBitExtractor_iff]
      intro Y _ _
      rw [isBitExtractorFor_iff]
      have h0 : 0 ≤ (((Y.map fun x => MvPolynomial.eval x p.1) 1).toReal) := ENNReal.toReal_nonneg
      have h1 : (((Y.map fun x => MvPolynomial.eval x p.1) 1).toReal) ≤ 1 := by
        have := ENNReal.toReal_mono ENNReal.one_ne_top
          (PMF.coe_le_one (Y.map fun x => MvPolynomial.eval x p.1) 1)
        simpa using this
      rw [abs_le]; constructor <;> linarith
    rw [hall, pmf_toOuterMeasure_univ, ENNReal.toReal_one]
    have : 0 ≤ (𝒳.card : ℝ) * Real.exp (3 * n - 30 * (k : ℝ) ^ ((d : ℝ) / 2) / (n : ℝ) ^ 2) := by
      positivity
    linarith
  push Not at hδ_half
  have hδ_pos : 0 < δ := by positivity
  -- Union bound over `X ∈ 𝒳` via `prob_isBitExtractorFor_ge` + `extr_exponent_ge`.
  let μF := Cslib.Probability.PMF.uniformOfFintype (F2Poly n d)
  let Good : Set (F2Poly n d) :=
    {p | IsBitExtractor (fun x => MvPolynomial.eval x p.1) 𝒴 k ε}
  let BadX (X : PMF (Fin n → ZMod 2)) : Set (F2Poly n d) :=
    {p | ¬ IsBitExtractorFor (fun x => MvPolynomial.eval x p.1) X δ}
  have hcompl_sub : Goodᶜ ⊆ ⋃ X ∈ 𝒳, BadX X := by
    intro p hp
    by_contra hnot
    simp only [Set.mem_iUnion, not_exists] at hnot
    apply hp
    change IsBitExtractor (fun x => MvPolynomial.eval x p.1) 𝒴 k ε
    rw [isBitExtractor_iff]
    intro Y hY _
    rw [isBitExtractorFor_iff, ← dist_uniformOfFintype_zmod2]
    refine dist_map_le_of_isCloseToConvexComb (h𝒴 Y hY) fun X hX => ?_
    have hgoodX : IsBitExtractorFor (fun x => MvPolynomial.eval x p.1) X δ :=
      by_contra fun h => hnot X (Finset.mem_coe.mp hX) h
    rwa [isBitExtractorFor_iff, ← dist_uniformOfFintype_zmod2] at hgoodX
  have hbadX_le : ∀ X ∈ 𝒳,
      (μF.toOuterMeasure (BadX X)).toReal ≤
        Real.exp (3 * n - 30 * (k : ℝ) ^ ((d : ℝ) / 2) / (n : ℝ) ^ 2) := by
    intro X hX
    have hmain := prob_isBitExtractorFor_ge (d := d) hn1 hk1 hδ_pos X (h𝒳 X hX)
    have hexp := extr_exponent_ge hn hd hk_log le_rfl (by linarith) hδ_pos hδ_half le_rfl
    have hadd1 :
        (μF.toOuterMeasure {p | IsBitExtractorFor (fun x => MvPolynomial.eval x p.1) X δ}).toReal +
        (μF.toOuterMeasure (BadX X)).toReal = 1 := by
      rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal,
        Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
      have hcompl := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (F2Poly n d)))
        (p := fun p : F2Poly n d => IsBitExtractorFor (fun x => MvPolynomial.eval x p.1) X δ)
      have hpos : (0 : ℝ) < Fintype.card (F2Poly n d) := Nat.cast_pos.mpr Fintype.card_pos
      have hcast : ((Finset.univ.filter fun p : F2Poly n d =>
            IsBitExtractorFor (fun x => MvPolynomial.eval x p.1) X δ).card : ℝ) +
          ((Finset.univ.filter fun p : F2Poly n d =>
            ¬ IsBitExtractorFor (fun x => MvPolynomial.eval x p.1) X δ).card : ℝ) =
          (Fintype.card (F2Poly n d) : ℝ) := by exact_mod_cast hcompl
      change ((Finset.univ.filter fun p : F2Poly n d =>
            IsBitExtractorFor (fun x => MvPolynomial.eval x p.1) X δ).card : ℝ) /
            (Fintype.card (F2Poly n d) : ℝ) +
          ((Finset.univ.filter fun p : F2Poly n d =>
            ¬ IsBitExtractorFor (fun x => MvPolynomial.eval x p.1) X δ).card : ℝ) /
            (Fintype.card (F2Poly n d) : ℝ) = 1
      rw [← add_div, hcast, div_self hpos.ne']
    have hexp_mon : Real.exp (3 * n - δ ^ 2 * (chooseLe (Nat.floor ((k : ℝ) / 2 -
          Real.logb 2 (32 * n / δ))) d : ℝ) / (7 * (32 : ℝ) ^ 2 * (n : ℝ) ^ 2)) ≤
        Real.exp (3 * n - 30 * (k : ℝ) ^ ((d : ℝ) / 2) / (n : ℝ) ^ 2) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  have hcompl_le : (μF.toOuterMeasure Goodᶜ).toReal ≤
      (𝒳.card : ℝ) * Real.exp (3 * n - 30 * (k : ℝ) ^ ((d : ℝ) / 2) / (n : ℝ) ^ 2) := by
    have hsub_sum : μF.toOuterMeasure Goodᶜ ≤ ∑ X ∈ 𝒳, μF.toOuterMeasure (BadX X) :=
      (μF.toOuterMeasure.mono hcompl_sub).trans
        (pmf_toOuterMeasure_biUnion_finset_le μF 𝒳 BadX)
    have htr : (μF.toOuterMeasure Goodᶜ).toReal ≤ ∑ X ∈ 𝒳, (μF.toOuterMeasure (BadX X)).toReal := by
      have h1 := ENNReal.toReal_mono
        (ENNReal.sum_ne_top.mpr fun _ _ => pmf_toOuterMeasure_ne_top μF _) hsub_sum
      rwa [ENNReal.toReal_sum fun _ _ => pmf_toOuterMeasure_ne_top μF _] at h1
    calc (μF.toOuterMeasure Goodᶜ).toReal
        ≤ ∑ _X ∈ 𝒳, Real.exp (3 * n - 30 * (k : ℝ) ^ ((d : ℝ) / 2) / (n : ℝ) ^ 2) :=
          htr.trans (Finset.sum_le_sum hbadX_le)
      _ = (𝒳.card : ℝ) * Real.exp (3 * n - 30 * (k : ℝ) ^ ((d : ℝ) / 2) / (n : ℝ) ^ 2) := by simp
  have hadd1 : (μF.toOuterMeasure Good).toReal + (μF.toOuterMeasure Goodᶜ).toReal = 1 := by
    rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal,
      Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
    have hcompl := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (F2Poly n d))) (p := fun p : F2Poly n d => p ∈ Good)
    have hpos : (0 : ℝ) < Fintype.card (F2Poly n d) := Nat.cast_pos.mpr Fintype.card_pos
    have hcast : ((Finset.univ.filter fun p : F2Poly n d => p ∈ Good).card : ℝ) +
        ((Finset.univ.filter fun p : F2Poly n d => p ∈ Goodᶜ).card : ℝ) =
        (Fintype.card (F2Poly n d) : ℝ) := by exact_mod_cast hcompl
    rw [← add_div, hcast, div_self hpos.ne']
  linarith

end SmallFamilyExtractors

end Papers.arxiv_2405_10277
