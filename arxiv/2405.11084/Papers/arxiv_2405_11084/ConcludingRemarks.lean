module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William D. Banks, "Shifting the ordinates
   of zeros of the Riemann zeta function", arXiv:2405.11084, https://arxiv.org/abs/2405.11084,
   DOI: https://doi.org/10.1515/forum-2024-0095. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.RiemannHypothesis.LinearIndependence
public import PaperLib.NumberTheory.ZetaZeroCorrelation.RiemannVonMangoldt
public import PaperLib.NumberTheory.ZetaZeroCorrelation.ZeroCounting
public import Papers.arxiv_2405_11084.MainTheorems

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Set.Countable

/-!
# Concluding Remarks: Shifted Zero Counting, Countability, and Linear Independence

This module formalizes Section 4 (*Concluding remarks*) of W. D. Banks,
*Shifting the ordinates of zeros of the Riemann zeta function* (`arXiv:2405.11084v2`), under
standard Lean axioms (with `RiemannHypothesis` or `RiemannZeta.LinearIndependenceConjecture`
passed explicitly as hypotheses where required):

1. **`shiftedNonvanishingZeroCount`**: the multiplicity-weighted counting function `N_{0,y}(T)` of
   critical-line zeros `ρ = 1/2 + i γ` (`0 < γ ≤ T`) with `ζ(ρ + i y) ≠ 0`.
2. **`exists_shiftedNonvanishingZeroCount_ge_exp`**: under `RiemannHypothesis`, for any `y ≠ 0`
   and `C' > 0`, `N_{0,y}(T) ≥ exp(C' log T / log log T)` for all sufficiently large `T`, proved
   by partitioning `[T / 2, T]` into short intervals and applying
   `exists_critical_zero_nonvanishing_shift_short_interval`.
3. **`zeroCountCritical_asymptotic_under_RH`**: under `RiemannHypothesis`,
   `N_0(T) = (T / (2π)) log(T / (2πe)) + O(log T)` for `T ≥ 10`.
4. **`countable_exceptional_shift_zeroCount`**: unconditionally, the set of nonzero shifts `y ≠ 0`
   for which `N_{0,y}(T) ≠ N_0(T)` at some height `T > 0` is countable.
5. **`shiftedNonvanishingZeroCount_eq_zeroCountCritical_of_rat`**: without assuming RH, under
   `RiemannZeta.LinearIndependenceConjecture`, `N_{0,q}(T) = N_0(T)` for all nonzero rationals
   `q ≠ 0` and all `T : ℝ`.

## Main declarations

* `Papers.arxiv_2405_11084.shiftedNonvanishingZeroCount`
* `Papers.arxiv_2405_11084.shiftedNonvanishingZeroCount_def`
* `Papers.arxiv_2405_11084.shiftedNonvanishingZeroCount_nonneg`
* `Papers.arxiv_2405_11084.shiftedNonvanishingZeroCount_le_zeroCountCritical`
* `Papers.arxiv_2405_11084.exists_shiftedNonvanishingZeroCount_ge_exp`
* `Papers.arxiv_2405_11084.zeroCountCritical_asymptotic_under_RH`
* `Papers.arxiv_2405_11084.countable_exceptional_shift_zeroCount`
* `Papers.arxiv_2405_11084.shiftedNonvanishingZeroCount_eq_zeroCountCritical_of_rat`

## Source correspondence

* `shiftzeta_v2.tex` (`arXiv:2405.11084v2`, Section 4):
  - Definition of `N_{0,y}(T)`: `shiftedNonvanishingZeroCount`.
  - Lower bound `N_{0,y}(T) ≫ exp(C' log T / log log T)`:
    `exists_shiftedNonvanishingZeroCount_ge_exp`.
  - Asymptotic `N_0(T) = (T / 2π) log(T / 2πe) + O(log T)`:
    `zeroCountCritical_asymptotic_under_RH`.
  - Countability of exceptional shifts `y ≠ 0`: `countable_exceptional_shift_zeroCount`.
  - Equality `N_{0,y}(T) = N_0(T)` for rational `y ≠ 0` under LIC:
    `shiftedNonvanishingZeroCount_eq_zeroCountCritical_of_rat`.

## Formalization Notes

None.
-/

public section

open Complex Real Filter Set Finset

namespace Papers.arxiv_2405_11084

/-! ### Section 1: Definition and basic bounds for `shiftedNonvanishingZeroCount` -/

/-- The multiplicity-weighted counting function of critical-line zeros `ρ = 1/2 + i γ` of
`riemannZeta` with `0 < γ ≤ T` such that `riemannZeta (ρ + i y) ≠ 0`. -/
noncomputable def shiftedNonvanishingZeroCount (y T : ℝ) : ℝ :=
  ∑ ρ ∈ (RiemannZeta.PairCorrelation.zetaZerosIoc T).filter
      (fun ρ ↦ ρ.re = 1 / 2 ∧ riemannZeta (ρ + (y : ℂ) * Complex.I) ≠ 0),
    (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ)

/-- Definitional unfolding of `shiftedNonvanishingZeroCount`. -/
lemma shiftedNonvanishingZeroCount_def (y T : ℝ) :
    shiftedNonvanishingZeroCount y T =
      ∑ ρ ∈ (RiemannZeta.PairCorrelation.zetaZerosIoc T).filter
          (fun ρ ↦ ρ.re = 1 / 2 ∧ riemannZeta (ρ + (y : ℂ) * Complex.I) ≠ 0),
        (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) := by
  rfl

/-- Nonnegativity of `shiftedNonvanishingZeroCount`. -/
theorem shiftedNonvanishingZeroCount_nonneg (y T : ℝ) :
    0 ≤ shiftedNonvanishingZeroCount y T := by
  rw [shiftedNonvanishingZeroCount_def]
  exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- Upper bound by the critical-line zero-counting function `zeroCountCritical`. -/
theorem shiftedNonvanishingZeroCount_le_zeroCountCritical (y T : ℝ) :
    shiftedNonvanishingZeroCount y T ≤ RiemannZeta.PairCorrelation.zeroCountCritical T := by
  rw [shiftedNonvanishingZeroCount_def, RiemannZeta.PairCorrelation.zeroCountCritical_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ Nat.cast_nonneg _)
  intro ρ hρ
  simp only [Finset.mem_filter] at hρ ⊢
  exact ⟨hρ.1, hρ.2.1⟩

/-! ### Section 2: Subexponential lower bound under the Riemann Hypothesis -/

private lemma div_log_ge_half_rpow_half {u : ℝ} (hu : 1 < u) :
    (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) ≤ u / Real.log u := by
  have hu_pos : 0 < u := by linarith
  have hlog_u_pos : 0 < Real.log u := Real.log_pos hu
  have hq_pos : 0 < u ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hu_pos _
  have hlog_q : Real.log (u ^ (1 / 2 : ℝ)) ≤ u ^ (1 / 2 : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hq_pos]
  rw [Real.log_rpow hu_pos] at hlog_q
  have hlog_le : Real.log u ≤ 2 * u ^ (1 / 2 : ℝ) := by linarith
  rw [le_div_iff₀ hlog_u_pos]
  have hsq : u ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) = u := by
    rw [← Real.rpow_add hu_pos]; norm_num
  calc (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) * Real.log u
      ≤ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) * (2 * u ^ (1 / 2 : ℝ)) := by gcongr
    _ = u := by linarith [hsq]

private lemma mul_log_div_log_log_ge {c K T : ℝ} (hc : 0 < c) (hK : 0 ≤ K)
    (hT : Real.exp (max 4 ((2 * K / c) ^ 2)) ≤ T) :
    K ≤ c * (Real.log T / Real.log (Real.log T)) := by
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT
  have hlog_ge : max 4 ((2 * K / c) ^ 2) ≤ Real.log T :=
    (Real.le_log_iff_exp_le hT_pos).mpr hT
  have h4 : 4 ≤ Real.log T := (le_max_left _ _).trans hlog_ge
  have hKsq : (2 * K / c) ^ 2 ≤ Real.log T := (le_max_right _ _).trans hlog_ge
  have h2Kc : 2 * K / c ≤ (Real.log T) ^ (1 / 2 : ℝ) := by
    have h1 : ((2 * K / c) ^ 2) ^ (1 / 2 : ℝ) ≤ (Real.log T) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (sq_nonneg _) hKsq (by norm_num)
    have h2 : ((2 * K / c) ^ 2) ^ (1 / 2 : ℝ) = 2 * K / c := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    linarith
  have hdiv := div_log_ge_half_rpow_half (by linarith : 1 < Real.log T)
  have hKc : K / c ≤ Real.log T / Real.log (Real.log T) := by
    rw [show K / c = (1 / 2 : ℝ) * (2 * K / c) by ring]
    linarith
  calc K = c * (K / c) := by field_simp [hc.ne']
    _ ≤ c * (Real.log T / Real.log (Real.log T)) := by gcongr

/-- Under `RiemannHypothesis`, for any fixed `y ≠ 0` and `C' > 0`, the shifted nonvanishing
critical zero count satisfies `shiftedNonvanishingZeroCount y T ≥ exp(C' log T / log log T)` for
all sufficiently large `T`. -/
theorem exists_shiftedNonvanishingZeroCount_ge_exp (hRH : RiemannHypothesis)
    {y C' : ℝ} (hy : y ≠ 0) (hC' : 0 < C') :
    ∃ T_star > 0, ∀ T : ℝ, T_star ≤ T →
      Real.exp (C' * Real.log T / Real.log (Real.log T)) ≤
        shiftedNonvanishingZeroCount y T := by
  obtain ⟨T₀, hT₀_pos, hshort⟩ :=
    exists_critical_zero_nonvanishing_shift_short_interval hRH hy (by positivity : 0 < 2 * C')
  let T_star : ℝ :=
    max (2 * T₀)
      (max (2 * Real.exp (Real.exp 2))
        (Real.exp (max 4 ((2 * Real.log 5 / (C' / 2)) ^ 2))))
  have hT_star_pos : 0 < T_star := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨T_star, hT_star_pos, fun T hT ↦ ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le hT_star_pos hT
  have hT₀_le : T₀ ≤ T / 2 := by
    have h1 : 2 * T₀ ≤ T := (le_max_left _ _).trans hT
    linarith
  have hexp2_le : Real.exp (Real.exp 2) ≤ T / 2 := by
    have h1 : 2 * Real.exp (Real.exp 2) ≤ T :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hT
    linarith
  have hT_log5 : Real.exp (max 4 ((2 * Real.log 5 / (C' / 2)) ^ 2)) ≤ T :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  have hexp2_gt4 : (4 : ℝ) < Real.exp 2 := by
    have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have hhalf_pos : 0 < T / 2 := by linarith
  have hlog_half_ge : Real.exp 2 ≤ Real.log (T / 2) :=
    (Real.le_log_iff_exp_le hhalf_pos).mpr hexp2_le
  have hlog_half_gt4 : 4 < Real.log (T / 2) := lt_of_lt_of_le hexp2_gt4 hlog_half_ge
  have hll_half_ge2 : 2 ≤ Real.log (Real.log (T / 2)) :=
    (Real.le_log_iff_exp_le (by linarith)).mpr hlog_half_ge
  have hlogT_gt4 : 4 < Real.log T :=
    lt_of_lt_of_le hlog_half_gt4 (Real.log_le_log hhalf_pos (by linarith))
  have hllT_ge2 : 2 ≤ Real.log (Real.log T) :=
    hll_half_ge2.trans (Real.log_le_log (by linarith) (Real.log_le_log hhalf_pos (by linarith)))
  let E : ℝ := Real.exp (C' * Real.log T / Real.log (Real.log T))
  have hE_gt1 : 1 < E := Real.one_lt_exp_iff.mpr (by positivity)
  let K : ℕ := Nat.ceil E
  have hE_le_K : E ≤ (K : ℝ) := Nat.le_ceil E
  have hK_pos_real : (0 : ℝ) < K := lt_of_lt_of_le (by linarith) hE_le_K
  have hK_le_2E : (K : ℝ) ≤ 2 * E := by
    have hlt : (K : ℝ) < E + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    linarith
  let step : ℝ := T / (2 * (K : ℝ))
  have hstep_pos : 0 < step := by positivity
  let u : ℕ → ℝ := fun k ↦ T / 2 + (k : ℝ) * step
  have hu_ge : ∀ k : ℕ, T / 2 ≤ u k := fun k ↦ by
    dsimp [u]; linarith [mul_nonneg (Nat.cast_nonneg k) hstep_pos.le]
  have hu_succ_le : ∀ k ∈ Finset.range K, u (k + 1) ≤ T := fun k hk ↦ by
    have hk_lt : k < K := Finset.mem_range.mp hk
    have hk_le : ((k + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk_lt
    dsimp [u, step]
    have hmul : ((k + 1 : ℕ) : ℝ) * (T / (2 * (K : ℝ))) ≤
        (K : ℝ) * (T / (2 * (K : ℝ))) :=
      mul_le_mul_of_nonneg_right hk_le (by positivity)
    have hKeq : (K : ℝ) * (T / (2 * (K : ℝ))) = T / 2 := by
      field_simp [hK_pos_real.ne']
    linarith
  let F : Finset ℂ := (RiemannZeta.PairCorrelation.zetaZerosIoc T).filter
    (fun ρ ↦ ρ.re = 1 / 2 ∧ riemannZeta (ρ + (y : ℂ) * Complex.I) ≠ 0)
  have h_ex : ∀ k ∈ Finset.range K, ∃ ρ ∈ F, u k ≤ ρ.im ∧ ρ.im < u (k + 1) := by
    intro k hk
    have huk_ge : T / 2 ≤ u k := hu_ge k
    have huk_le_succ : u k ≤ u (k + 1) := by dsimp [u]; push_cast; linarith
    have huk_le : u k ≤ T := huk_le_succ.trans (hu_succ_le k hk)
    have huk_pos : 0 < u k := lt_of_lt_of_le hhalf_pos huk_ge
    have hlog_uk_ge4 : 4 < Real.log (u k) :=
      lt_of_lt_of_le hlog_half_gt4 (Real.log_le_log hhalf_pos huk_ge)
    have hll_uk_ge2 : 2 ≤ Real.log (Real.log (u k)) :=
      hll_half_ge2.trans (Real.log_le_log (by linarith) (Real.log_le_log hhalf_pos huk_ge))
    have hll_uk_le : Real.log (Real.log (u k)) ≤ Real.log (Real.log T) :=
      Real.log_le_log (by linarith) (Real.log_le_log huk_pos huk_le)
    have hlog_uk_ge : (3 / 4 : ℝ) * Real.log T ≤ Real.log (u k) := by
      have h1 : Real.log (T / 2) ≤ Real.log (u k) := Real.log_le_log hhalf_pos huk_ge
      rw [Real.log_div hT_pos.ne' (by norm_num)] at h1
      have hlog2 : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hdiv_ge : (3 / 4 : ℝ) * Real.log T / Real.log (Real.log T) ≤
        Real.log (u k) / Real.log (Real.log (u k)) :=
      div_le_div₀ (by positivity) hlog_uk_ge (by linarith) hll_uk_le
    let eps_k : ℝ := (u k) ^ (-(2 * C') / Real.log (Real.log (u k)))
    have heps_le : eps_k ≤
        Real.exp (-((3 / 2 : ℝ) * C' * Real.log T / Real.log (Real.log T))) := by
      dsimp [eps_k]
      rw [Real.rpow_def_of_pos huk_pos]
      refine Real.exp_le_exp.mpr ?_
      have hmul1 : (3 / 2 : ℝ) * C' * Real.log T / Real.log (Real.log T) =
          (2 * C') * ((3 / 4 : ℝ) * Real.log T / Real.log (Real.log T)) := by ring
      have hmul2 : Real.log (u k) * (-(2 * C') / Real.log (Real.log (u k))) =
          -(2 * C') * (Real.log (u k) / Real.log (Real.log (u k))) := by ring
      rw [hmul1, hmul2]
      nlinarith only [hC', hdiv_ge]
    have hlog5_le : Real.log 5 ≤ (C' / 2) * (Real.log T / Real.log (Real.log T)) :=
      mul_log_div_log_log_ge (by positivity) (Real.log_nonneg (by norm_num)) hT_log5
    have h2Keps_lt : 2 * (K : ℝ) * eps_k < 1 := by
      have heps_neg : Real.exp (-(C' / 2 * (Real.log T / Real.log (Real.log T)))) ≤ 1 / 5 := by
        calc Real.exp (-(C' / 2 * (Real.log T / Real.log (Real.log T))))
            ≤ Real.exp (-Real.log 5) := Real.exp_le_exp.mpr (by linarith)
          _ = 1 / 5 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
      have hprod : E * Real.exp (-((3 / 2 : ℝ) * C' * Real.log T / Real.log (Real.log T))) =
          Real.exp (-(C' / 2 * (Real.log T / Real.log (Real.log T)))) := by
        dsimp [E]
        rw [← Real.exp_add]
        congr 1; ring
      calc 2 * (K : ℝ) * eps_k
          ≤ 2 * (2 * E) *
              Real.exp (-((3 / 2 : ℝ) * C' * Real.log T / Real.log (Real.log T))) := by
            gcongr
        _ = 4 * (E * Real.exp (-((3 / 2 : ℝ) * C' * Real.log T / Real.log (Real.log T)))) := by
            ring
        _ = 4 * Real.exp (-(C' / 2 * (Real.log T / Real.log (Real.log T)))) := by
            rw [hprod]
        _ ≤ 4 * (1 / 5 : ℝ) := by gcongr
        _ < 1 := by norm_num
    have huk_eps_lt : u k * eps_k < step := by
      have heps_lt : eps_k < 1 / (2 * (K : ℝ)) := by
        rw [lt_div_iff₀ (by positivity)]
        linarith
      calc u k * eps_k
          ≤ T * eps_k := by gcongr
        _ < T * (1 / (2 * (K : ℝ))) := mul_lt_mul_of_pos_left heps_lt hT_pos
        _ = step := by dsimp [step]; ring
    have huk_upper : u k * (1 + eps_k) < u (k + 1) := by
      have hstep_eq : u (k + 1) = u k + step := by dsimp [u]; push_cast; ring
      linarith [show u k * (1 + eps_k) = u k + u k * eps_k by ring]
    obtain ⟨γ, hγ_lo, hγ_hi, hζγ, hζ_shift⟩ := hshort (u k) (hT₀_le.trans huk_ge)
    change γ ≤ u k * (1 + eps_k) at hγ_hi
    let ρ : ℂ := (1 / 2 : ℂ) + (γ : ℂ) * Complex.I
    have hρ_re : ρ.re = 1 / 2 := by dsimp [ρ]; simp
    have hρ_im : ρ.im = γ := by dsimp [ρ]; simp
    have hγ_lt_succ : γ < u (k + 1) := lt_of_le_of_lt hγ_hi huk_upper
    have hρ_ioc : ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc T := by
      rw [RiemannZeta.PairCorrelation.mem_zetaZerosIoc, hρ_im]
      exact ⟨hζγ, by linarith, hγ_lt_succ.le.trans (hu_succ_le k hk)⟩
    have hρ_shift : riemannZeta (ρ + (y : ℂ) * Complex.I) ≠ 0 := by
      have heq : ρ + (y : ℂ) * Complex.I =
          (1 / 2 : ℂ) + ((γ + y : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [ρ]
      rwa [heq]
    refine ⟨ρ, Finset.mem_filter.mpr ⟨hρ_ioc, hρ_re, hρ_shift⟩, ?_, ?_⟩
    · rwa [hρ_im]
    · rwa [hρ_im]
  classical
  let f : ℕ → ℂ := fun k ↦ if hk : k ∈ Finset.range K then (h_ex k hk).choose else 0
  have hf_mem : ∀ k ∈ Finset.range K, f k ∈ F := fun k hk ↦ by
    dsimp [f]; split_ifs; exact (h_ex k hk).choose_spec.1
  have hf_lo : ∀ k ∈ Finset.range K, u k ≤ (f k).im := fun k hk ↦ by
    dsimp [f]; split_ifs; exact (h_ex k hk).choose_spec.2.1
  have hf_hi : ∀ k ∈ Finset.range K, (f k).im < u (k + 1) := fun k hk ↦ by
    dsimp [f]; split_ifs; exact (h_ex k hk).choose_spec.2.2
  have hf_inj : Set.InjOn f (Finset.range K) := by
    intro k₁ hk₁ k₂ hk₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hu12 : u (k₁ + 1) ≤ u k₂ := by
        have hk12 : ((k₁ + 1 : ℕ) : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hlt
        dsimp [u]
        nlinarith [hstep_pos]
      have him1 : (f k₁).im < u (k₁ + 1) := hf_hi k₁ hk₁
      have him2 : u k₂ ≤ (f k₂).im := hf_lo k₂ hk₂
      rw [heq] at him1
      linarith
    · have hu21 : u (k₂ + 1) ≤ u k₁ := by
        have hk21 : ((k₂ + 1 : ℕ) : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hgt
        dsimp [u]
        nlinarith [hstep_pos]
      have him2 : (f k₂).im < u (k₂ + 1) := hf_hi k₂ hk₂
      have him1 : u k₁ ≤ (f k₁).im := hf_lo k₁ hk₁
      rw [← heq] at him2
      linarith
  have hsub : (Finset.range K).image f ⊆ F := by
    intro ρ hρ
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hρ
    exact hf_mem k hk
  calc E ≤ (K : ℝ) := hE_le_K
    _ = ∑ _ ∈ Finset.range K, (1 : ℝ) := by simp
    _ = ∑ _ ∈ (Finset.range K).image f, (1 : ℝ) := by
        rw [Finset.sum_image (fun k₁ hk₁ k₂ hk₂ heq ↦ hf_inj hk₁ hk₂ heq)]
    _ ≤ ∑ ρ ∈ (Finset.range K).image f, (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) := by
        refine Finset.sum_le_sum fun ρ hρ ↦ ?_
        have hρF : ρ ∈ F := hsub hρ
        have hρ_ioc : ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc T :=
          (Finset.mem_filter.mp hρF).1
        exact_mod_cast RiemannZeta.PairCorrelation.one_le_zeroMultiplicity_of_mem hρ_ioc
    _ ≤ ∑ ρ ∈ F, (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ Nat.cast_nonneg _)
    _ = shiftedNonvanishingZeroCount y T := by
        rw [shiftedNonvanishingZeroCount_def]

/-! ### Section 3: Critical-line zero count asymptotic under the Riemann Hypothesis -/

private lemma re_eq_half_of_mem_zetaZerosIoc (hRH : RiemannHypothesis) {T : ℝ} {ρ : ℂ}
    (hρ : ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc T) : ρ.re = 1 / 2 := by
  obtain ⟨hζ, him_pos, _⟩ := RiemannZeta.PairCorrelation.mem_zetaZerosIoc.mp hρ
  have hne1 : ρ ≠ 1 := RiemannZeta.PairCorrelation.ne_one_of_mem_zetaZerosIoc hρ
  have htriv : ¬∃ n : ℕ, ρ = -2 * (n + 1) := by
    rintro ⟨n, rfl⟩
    simp at him_pos
  exact hRH ρ hζ htriv hne1

/-- Under `RiemannHypothesis`, the critical-line zero-counting function `zeroCountCritical T`
agrees with `zeroCount T` and satisfies the Riemann–von Mangoldt asymptotic with `O(log T)` error
for `T ≥ 10`. -/
theorem zeroCountCritical_asymptotic_under_RH (hRH : RiemannHypothesis) :
    ∃ C > 0, ∀ T : ℝ, 10 ≤ T →
      |RiemannZeta.PairCorrelation.zeroCountCritical T -
          (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1))| ≤
        C * Real.log T := by
  refine ⟨15, by norm_num, fun T hT ↦ ?_⟩
  have hfilter : (RiemannZeta.PairCorrelation.zetaZerosIoc T).filter (fun ρ ↦ ρ.re = 1 / 2) =
      RiemannZeta.PairCorrelation.zetaZerosIoc T :=
    Finset.filter_true_of_mem fun _ hρ ↦ re_eq_half_of_mem_zetaZerosIoc hRH hρ
  have hcrit : RiemannZeta.PairCorrelation.zeroCountCritical T =
      RiemannZeta.PairCorrelation.zeroCount T := by
    rw [RiemannZeta.PairCorrelation.zeroCountCritical_def,
      RiemannZeta.PairCorrelation.zeroCount_def, hfilter]
  rw [hcrit]
  have hbd := RiemannZeta.PairCorrelation.abs_zeroCount_sub_main_le hT
  have hexp2 : Real.exp 2 < 10 := by
    have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have hlogT : 2 ≤ Real.log T :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (le_trans hexp2.le hT)
  linarith

/-! ### Section 4: Countable exceptional shifts and Linear Independence Conjecture -/

/-- Unconditionally, the set of nonzero shifts `y ≠ 0` for which
`shiftedNonvanishingZeroCount y T` fails to equal `zeroCountCritical T` at some `T > 0` is
countable. -/
theorem countable_exceptional_shift_zeroCount :
    {y : ℝ | y ≠ 0 ∧ ∃ T : ℝ, 0 < T ∧
      shiftedNonvanishingZeroCount y T ≠
        RiemannZeta.PairCorrelation.zeroCountCritical T}.Countable := by
  let CritZeros : Set ℂ := {ρ : ℂ | ρ.re = 1 / 2 ∧ riemannZeta ρ = 0}
  have hCritZeros_sub :
      CritZeros ⊆ ⋃ n : ℕ, (RiemannZeta.zetaZerosInBox 0 n : Set ℂ) := by
    intro ρ ⟨hre, hζ⟩
    refine Set.mem_iUnion.mpr ⟨Nat.ceil |ρ.im|, ?_⟩
    rw [Finset.mem_coe, RiemannZeta.mem_zetaZerosInBox]
    exact ⟨hζ, by linarith, by linarith, Nat.le_ceil |ρ.im|⟩
  have hCritZeros_ct : CritZeros.Countable :=
    (Set.countable_iUnion fun n : ℕ ↦ (RiemannZeta.zetaZerosInBox 0 n).countable_toSet).mono
      hCritZeros_sub
  let CritOrdinates : Set ℝ := Complex.im '' CritZeros
  have hCritOrd_ct : CritOrdinates.Countable := hCritZeros_ct.image Complex.im
  let Diffs : Set ℝ := (fun p : ℝ × ℝ ↦ p.2 - p.1) '' (CritOrdinates ×ˢ CritOrdinates)
  have hDiffs_ct : Diffs.Countable := (hCritOrd_ct.prod hCritOrd_ct).image _
  refine hDiffs_ct.mono fun y hy ↦ ?_
  rcases hy with ⟨_, T, _, hne⟩
  have hex : ∃ ρ ∈ (RiemannZeta.PairCorrelation.zetaZerosIoc T).filter (fun ρ ↦ ρ.re = 1 / 2),
      riemannZeta (ρ + (y : ℂ) * Complex.I) = 0 := by
    by_contra! hall
    apply hne
    rw [shiftedNonvanishingZeroCount_def, RiemannZeta.PairCorrelation.zeroCountCritical_def]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext ρ
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, h2, hall ρ (Finset.mem_filter.mpr ⟨h1, h2⟩)⟩⟩
  obtain ⟨ρ, hρ_mem, hζ_shift⟩ := hex
  obtain ⟨hρ_ioc, hρ_re⟩ := Finset.mem_filter.mp hρ_mem
  have hζρ : riemannZeta ρ = 0 := (RiemannZeta.PairCorrelation.mem_zetaZerosIoc.mp hρ_ioc).1
  have hρ_crit : ρ ∈ CritZeros := ⟨hρ_re, hζρ⟩
  have hρ'_crit : ρ + (y : ℂ) * Complex.I ∈ CritZeros := by
    refine ⟨?_, hζ_shift⟩
    simp [hρ_re]
  refine ⟨⟨ρ.im, (ρ + (y : ℂ) * Complex.I).im⟩,
    ⟨⟨ρ, hρ_crit, rfl⟩, ⟨ρ + (y : ℂ) * Complex.I, hρ'_crit, rfl⟩⟩, ?_⟩
  simp

/-- Under `RiemannZeta.LinearIndependenceConjecture` (without assuming the Riemann Hypothesis),
no nonzero rational shift `q` can align two critical-line zeros, so
`shiftedNonvanishingZeroCount (q : ℝ) T = zeroCountCritical T` for every `T : ℝ`. -/
theorem shiftedNonvanishingZeroCount_eq_zeroCountCritical_of_rat
    (hLIC : RiemannZeta.LinearIndependenceConjecture) {q : ℚ} (hq : q ≠ 0) (T : ℝ) :
    shiftedNonvanishingZeroCount (q : ℝ) T =
      RiemannZeta.PairCorrelation.zeroCountCritical T := by
  rw [shiftedNonvanishingZeroCount_def, RiemannZeta.PairCorrelation.zeroCountCritical_def]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext ρ
  simp only [Finset.mem_filter]
  refine ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, fun hζ_shift ↦ ?_⟩⟩
  have hζρ : riemannZeta ρ = 0 := (RiemannZeta.PairCorrelation.mem_zetaZerosIoc.mp h1).1
  have hγ₁ : riemannZeta ((1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I) = 0 := by
    have heq : ρ = (1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [h2]
    rwa [← heq]
  have hγ₂ : riemannZeta ((1 / 2 : ℂ) + ((ρ.im + (q : ℝ) : ℝ) : ℂ) * Complex.I) = 0 := by
    have heq : ρ + ((q : ℝ) : ℂ) * Complex.I =
        (1 / 2 : ℂ) + ((ρ.im + (q : ℝ) : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [h2]
    rwa [← heq]
  exact hLIC.sub_ne_rat hγ₁ hγ₂ hq (by ring)

end Papers.arxiv_2405_11084
