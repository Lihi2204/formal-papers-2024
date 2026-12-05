module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El Mahdi Chayti, Nikita Doikov, Martin
   Jaggi, "Improving Stochastic Cubic Newton with Momentum", arXiv:2410.19644,
   https://arxiv.org/abs/2410.19644. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2410_19644.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Compiling Counterexamples for Source Statement Discrepancies

Concrete counterexamples on canonical Euclidean, matrix, and probability carriers documenting
statement and proof-step discrepancies in Chayti, Doikov, and Jaggi, *Improving Stochastic Cubic
Newton with Momentum* (`arXiv:2410.19644`), under standard Lean axioms.

## Main declarations

* `counterexample_accuracyMeasure_local_min`: `μ_c(x) ≤ ε ^ (3 / 2)` does not imply
  `λ_min(∇²f(x)) ≥ -c √ε` (it implies `-√(c ε)`).
* `counterexample_lyapMatr_martingale`: failure of the third-moment matrix martingale bound using
  the unconditional variance sum `∑ E[Y_k ^ 2]`.
* `counterexample_hessBound_dim_one`, `counterexample_hessBound_cube_expansion`: Hessian momentum
  dimension-factor vanishing at `d = 1` (`2 * log 1 = 0`) and cubic expansion slip (`4 ^ 3 = 64`).
* `counterexample_ncv_optM_F0_exponent`: `F_0 ^ (3 / 4)` vs. `F_0 ^ (1 / 2)` scaling in the
  optimized nonconvex bound and on a genuine one-dimensional quadratic cubic-Newton step.
* `counterexample_convex_line1459_negative_at`,
  `counterexample_convex_recurrence_without_nonneg_at`,
  `counterexample_convex_optM_missing_T_branch`: failure of the convex telescoping bound,
  abstract recurrence when `a_t` can be negative, and `T`-omission in `M`'s third branch.
* `counterexample_som_geom_sum_equal_params`, `counterexample_som_sigma_g_exponent`,
  `counterexample_hb_alpha_cancellation`, `counterexample_mvr_alpha_exponent`,
  `counterexample_hb_active_alpha_one_init_noise`, `counterexample_optM_sigma_h_sq_branch`:
  discrepancies in the SOM, HB, and MVR momentum analyses.

## Source correspondence

From `arXiv:2410.19644` (compiled `main.tex`):
* Section 2 (lines 576–590): `counterexample_accuracyMeasure_local_min`.
* Appendix B (`\label{lyapMatr}`, lines 1090–1097): `counterexample_lyapMatr_martingale`.
* Appendix C.2 (lines 1217–1294): `counterexample_hessBound_dim_one`,
  `counterexample_hessBound_cube_expansion`.
* Section 3.2 (`\label{NCVrate}`, line 897) & Appendix C.3 (lines 1379–1385):
  `counterexample_ncv_optM_F0_exponent`.
* Appendix C.4 (`\label{convex}`, lines 1456–1472): `counterexample_convex_line1459_negative_at`,
  `counterexample_convex_recurrence_without_nonneg_at`,
  `counterexample_convex_optM_missing_T_branch`.
* Appendices D, E, F:
  `counterexample_som_geom_sum_equal_params`, `counterexample_som_sigma_g_exponent`,
  `counterexample_hb_alpha_cancellation`, `counterexample_mvr_alpha_exponent`,
  `counterexample_hb_active_alpha_one_init_noise`, `counterexample_optM_sigma_h_sq_branch`.

## Formalization Notes

Each theorem in this module provides a compiling counterexample on genuine canonical carriers for
an entry in `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_19644

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder

/-! ### Private Probability, Rademacher, and Calculus Helpers -/

section Helpers

private lemma norm_smul_one_matrix {d : ℕ} [NeZero d] (c : ℝ) :
    ‖c • (1 : Matrix (Fin d) (Fin d) ℝ)‖ = |c| := by
  have h1 : ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ = 1 := by
    rw [Matrix.cstar_norm_def]
    have hid : Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin d) (Fin d) ℝ) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
      ext v i; simp [Matrix.toEuclideanCLM]
    have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
      refine ⟨⟨EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1, 0, fun h ↦ ?_⟩⟩
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, NeZero.pos d⟩) h
      simp at h0
    rw [hid, ContinuousLinearMap.norm_id]
  rw [norm_smul, Real.norm_eq_abs, h1, mul_one]

private def bernoulliMeasure (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

private lemma isProbabilityMeasure_bernoulli {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulliMeasure p) :=
  ⟨by simp [bernoulliMeasure, ← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)]⟩

private lemma integral_bernoulli {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : Bool → E) :
    ∫ b, f b ∂bernoulliMeasure p = p • f true + (1 - p) • f false := by
  have : IsProbabilityMeasure (bernoulliMeasure p) := isProbabilityMeasure_bernoulli hp0 hp1
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp [Measure.real, bernoulliMeasure, ENNReal.toReal_ofReal hp0,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

private def unifBool : Measure Bool :=
  (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false

private lemma isProbabilityMeasure_unifBool : IsProbabilityMeasure unifBool :=
  ⟨by
    change ((1 / 2 : ENNReal) • Measure.dirac true +
      (1 / 2 : ENNReal) • Measure.dirac false) Set.univ = 1
    rw [add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
    simp only [Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩

private lemma unifBool_singleton (b : Bool) : unifBool {b} = (1 / 2 : ENNReal) := by
  cases b <;> simp [unifBool]

private lemma integral_unifBool {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) :
    ∫ b, f b ∂unifBool = (1 / 2 : ℝ) • f true + (1 / 2 : ℝ) • f false := by
  have : IsProbabilityMeasure unifBool := isProbabilityMeasure_unifBool
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp [Measure.real, unifBool_singleton]

private def radMeasure (N : ℕ) : Measure (Fin N → Bool) := Measure.pi (fun _ : Fin N ↦ unifBool)

private lemma isProbabilityMeasure_radMeasure (N : ℕ) : IsProbabilityMeasure (radMeasure N) := by
  have : IsProbabilityMeasure unifBool := isProbabilityMeasure_unifBool
  exact Measure.pi.instIsProbabilityMeasure _

private def rad {N : ℕ} (k : Fin N) (u : Fin N → Bool) : ℝ := if u k then 1 else -1

private lemma rad_sq {N : ℕ} (k : Fin N) (u : Fin N → Bool) : rad k u ^ 2 = 1 := by
  cases h : u k <;> simp [rad, h]

private def flipCoord {N : ℕ} (k : Fin N) : (Fin N → Bool) ≃ (Fin N → Bool) where
  toFun u := Function.update u k (!u k)
  invFun u := Function.update u k (!u k)
  left_inv u := by ext i; by_cases h : i = k <;> simp [h]
  right_inv u := by ext i; by_cases h : i = k <;> simp [h]

private lemma rad_flip_self {N : ℕ} (k : Fin N) (u : Fin N → Bool) :
    rad k (flipCoord k u) = -rad k u := by cases h : u k <;> simp [rad, flipCoord, h]

private lemma rad_flip_ne {N : ℕ} {j k : Fin N} (hjk : j ≠ k) (u : Fin N → Bool) :
    rad j (flipCoord k u) = rad j u := by simp [rad, flipCoord, hjk]

private lemma radMeasure_singleton_eq {N : ℕ} (u : Fin N → Bool) :
    radMeasure N {u} = ∏ _ : Fin N, (1 / 2 : ENNReal) := by
  have : IsProbabilityMeasure unifBool := isProbabilityMeasure_unifBool
  rw [radMeasure, Measure.pi_singleton]
  exact Finset.prod_congr rfl fun i _ ↦ unifBool_singleton (u i)

private lemma integral_sum_rad {N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin N → Bool) → ℝ) :
    ∫ u, (∑ i ∈ s, f i u) ∂radMeasure N = ∑ i ∈ s, ∫ u, f i u ∂radMeasure N := by
  have : IsProbabilityMeasure (radMeasure N) := isProbabilityMeasure_radMeasure N
  simp_rw [integral_fintype Integrable.of_finite, Finset.smul_sum]
  exact Finset.sum_comm

private lemma integral_rad_flip_neg {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (k : Fin N) {f : (Fin N → Bool) → E}
    (hf : ∀ u, f (flipCoord k u) = -f u) :
    ∫ u, f u ∂radMeasure N = 0 := by
  have : IsProbabilityMeasure (radMeasure N) := isProbabilityMeasure_radMeasure N
  rw [integral_fintype Integrable.of_finite]
  set S := ∑ u : Fin N → Bool, (radMeasure N).real {u} • f u
  have hS : S = -S := by
    calc S = ∑ u : Fin N → Bool, (radMeasure N).real {flipCoord k u} • f (flipCoord k u) :=
            ((flipCoord k).sum_comp _).symm
      _ = ∑ u : Fin N → Bool, -((radMeasure N).real {u} • f u) := Finset.sum_congr rfl fun u _ ↦
            by simp [Measure.real, radMeasure_singleton_eq, hf u]
      _ = -S := Finset.sum_neg_distrib _
  have h2 : (2 : ℝ) • S = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hS
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma integral_weighted_rad_sq {N : ℕ} (w : Fin N → ℝ) :
    ∫ u, (∑ k : Fin N, w k * rad k u) ^ 2 ∂radMeasure N = ∑ k : Fin N, w k ^ 2 := by
  have : IsProbabilityMeasure (radMeasure N) := isProbabilityMeasure_radMeasure N
  have hexp : ∀ u, (∑ k : Fin N, w k * rad k u) ^ 2 =
      ∑ j : Fin N, ∑ k : Fin N, (w j * w k) * (rad j u * rad k u) := fun u ↦ by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hexp, integral_sum_rad]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · simp_rw [← sq, rad_sq, mul_one, integral_const, probReal_univ, one_smul]
  · intro k _ hkj
    rw [integral_const_mul,
      integral_rad_flip_neg j fun u ↦ by rw [rad_flip_self, rad_flip_ne hkj]; ring, mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma integral_rad_quad_zero_of_unpaired {N : ℕ} {i j k l : Fin N}
    (h1 : ¬ (i = j ∧ k = l)) (h2 : ¬ (i = k ∧ j = l)) (h3 : ¬ (i = l ∧ j = k)) :
    ∫ u, rad i u * rad j u * rad k u * rad l u ∂radMeasure N = 0 := by
  by_cases hij : i = j
  · subst hij
    have hkl : k ≠ l := fun h ↦ h1 ⟨rfl, h⟩
    by_cases hki : k = i
    · subst hki
      exact integral_rad_flip_neg l fun u ↦ by rw [rad_flip_ne hkl, rad_flip_self]; ring
    · exact integral_rad_flip_neg k fun u ↦ by
        rw [rad_flip_ne (Ne.symm hki), rad_flip_self, rad_flip_ne hkl.symm]; ring
  · by_cases hik : i = k
    · subst hik
      exact integral_rad_flip_neg j fun u ↦ by
        rw [rad_flip_ne hij, rad_flip_self, rad_flip_ne (fun h ↦ h2 ⟨rfl, h.symm⟩)]; ring
    · by_cases hil : i = l
      · subst hil
        exact integral_rad_flip_neg j fun u ↦ by
          rw [rad_flip_ne hij, rad_flip_self, rad_flip_ne (fun h ↦ h3 ⟨rfl, h.symm⟩)]; ring
      · exact integral_rad_flip_neg i fun u ↦ by
          rw [rad_flip_self, rad_flip_ne (Ne.symm hij), rad_flip_ne (Ne.symm hik),
            rad_flip_ne (Ne.symm hil)]; ring

private lemma integral_weighted_rad_pow_four_le {N : ℕ} (w : Fin N → ℝ) :
    ∫ u, (∑ k : Fin N, w k * rad k u) ^ 4 ∂radMeasure N ≤ 3 * (∑ k : Fin N, w k ^ 2) ^ 2 := by
  have : IsProbabilityMeasure (radMeasure N) := isProbabilityMeasure_radMeasure N
  have hexp : ∀ u, (∑ k : Fin N, w k * rad k u) ^ 4 =
      ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        (w i * w j * w k * w l) * (rad i u * rad j u * rad k u * rad l u) := fun u ↦ by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum]
    simp_rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hpair : ∀ a b : Fin N, ∫ u, rad a u ^ 2 * rad b u ^ 2 ∂radMeasure N = 1 := fun a b ↦ by
    simp_rw [rad_sq, one_mul, integral_const, probReal_univ, one_smul]
  let B (i j k l : Fin N) : ℝ :=
    (if i = j ∧ k = l then w i ^ 2 * w k ^ 2 else 0) +
      (if i = k ∧ j = l then w i ^ 2 * w j ^ 2 else 0) +
      (if i = l ∧ j = k then w i ^ 2 * w j ^ 2 else 0)
  simp_rw [hexp, integral_sum_rad, integral_const_mul]
  calc ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        w i * w j * w k * w l * ∫ u, rad i u * rad j u * rad k u * rad l u ∂radMeasure N
      ≤ ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N, B i j k l :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
    _ = 3 * (∑ k : Fin N, w k ^ 2) ^ 2 := ?_
  · by_cases h1 : i = j ∧ k = l
    · rcases h1 with ⟨rfl, rfl⟩
      have heq : (fun u ↦ rad i u * rad i u * rad k u * rad k u) =
          fun u ↦ rad i u ^ 2 * rad k u ^ 2 := funext fun u ↦ by ring
      rw [heq, hpair, mul_one]; dsimp only [B]; simp only [and_self, ↓reduceIte]
      have h2nn : 0 ≤ if i = k then w i ^ 2 * w i ^ 2 else 0 := by split_ifs <;> positivity
      nlinarith [sq_nonneg (w i * w k)]
    · by_cases h2 : i = k ∧ j = l
      · rcases h2 with ⟨rfl, rfl⟩
        have heq : (fun u ↦ rad i u * rad j u * rad i u * rad j u) =
            fun u ↦ rad i u ^ 2 * rad j u ^ 2 := funext fun u ↦ by ring
        rw [heq, hpair, mul_one]; dsimp only [B]; simp only [and_self, ↓reduceIte]
        have h1nn : 0 ≤ if i = j then w i ^ 2 * w i ^ 2 else 0 := by split_ifs <;> positivity
        have h3nn : 0 ≤ if i = j ∧ j = i then w i ^ 2 * w j ^ 2 else 0 := by
          split_ifs <;> positivity
        nlinarith [sq_nonneg (w i * w j)]
      · by_cases h3 : i = l ∧ j = k
        · rcases h3 with ⟨rfl, rfl⟩
          have heq : (fun u ↦ rad i u * rad j u * rad j u * rad i u) =
              fun u ↦ rad i u ^ 2 * rad j u ^ 2 := funext fun u ↦ by ring
          rw [heq, hpair, mul_one]; dsimp only [B]; simp only [and_self, ↓reduceIte]
          have h1nn : 0 ≤ if i = j then w i ^ 2 * w i ^ 2 else 0 := by split_ifs <;> positivity
          have h2nn : 0 ≤ if i = j ∧ j = i then w i ^ 2 * w j ^ 2 else 0 := by
            split_ifs; positivity
          nlinarith [sq_nonneg (w i * w j)]
        · rw [integral_rad_quad_zero_of_unpaired h1 h2 h3, mul_zero]
          dsimp only [B]; simp only [h1, h2, h3, ite_false, add_zero]; exact le_rfl
  · dsimp only [B]
    simp [Finset.sum_add_distrib, ite_and, sq, Finset.sum_mul_sum]
    ring

private lemma integral_abs_weighted_rad_cube_ge {N : ℕ} (w : Fin N → ℝ) :
    (Real.sqrt (∑ k : Fin N, w k ^ 2)) ^ 3 ≤
      ∫ u, |∑ k : Fin N, w k * rad k u| ^ 3 ∂radMeasure N := by
  have : IsProbabilityMeasure (radMeasure N) := isProbabilityMeasure_radMeasure N
  set V := ∑ k : Fin N, w k ^ 2
  set a := Real.sqrt V
  have hVnn : 0 ≤ V := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hpw : ∀ u : Fin N → Bool,
      3 * a * (∑ k : Fin N, w k * rad k u) ^ 2 ≤
        2 * |∑ k : Fin N, w k * rad k u| ^ 3 + a ^ 3 := fun u ↦ by
    set s := |∑ k : Fin N, w k * rad k u|
    rw [show (∑ k : Fin N, w k * rad k u) ^ 2 = s ^ 2 from (sq_abs _).symm]
    nlinarith [show 0 ≤ (s - a) ^ 2 * (2 * s + a) by positivity]
  have hint := integral_mono (μ := radMeasure N) Integrable.of_finite Integrable.of_finite hpw
  rw [integral_const_mul, integral_weighted_rad_sq,
    integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
    integral_const, probReal_univ, one_smul] at hint
  have ha3 : a * V = a ^ 3 := by rw [← Real.sq_sqrt hVnn]; ring
  linarith

private lemma integral_abs_weighted_rad_rpow_ge {N : ℕ} (w : Fin N → ℝ) :
    (1 / 2 : ℝ) * (∑ k : Fin N, w k ^ 2) ^ ((3 : ℝ) / 4) ≤
      ∫ u, |∑ k : Fin N, w k * rad k u| ^ ((3 : ℝ) / 2) ∂radMeasure N := by
  have : IsProbabilityMeasure (radMeasure N) := isProbabilityMeasure_radMeasure N
  set V := ∑ k : Fin N, w k ^ 2
  have hVnn : 0 ≤ V := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases hVnn.eq_or_lt with hV0 | hVpos
  · rw [← hV0, Real.zero_rpow (by norm_num), mul_zero]
    exact integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  · set a := (3 * V) ^ ((1 : ℝ) / 4)
    have hapos : 0 < a := Real.rpow_pos_of_pos (by positivity) _
    have ha4 : a ^ 4 = 3 * V := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have ha8 : a ^ 8 = 9 * V ^ 2 := by rw [show a ^ 8 = (a ^ 4) ^ 2 by ring, ha4]; ring
    have hpw : ∀ u : Fin N → Bool,
        (5 / a ^ 4) * (∑ k : Fin N, w k * rad k u) ^ 2 ≤
          (4 / a ^ 3) * |∑ k : Fin N, w k * rad k u| ^ ((3 : ℝ) / 2) +
            (1 / a ^ 8) * (∑ k : Fin N, w k * rad k u) ^ 4 := fun u ↦ by
      set s := |∑ k : Fin N, w k * rad k u|
      set t := Real.sqrt s / a
      have hsnn : 0 ≤ s := abs_nonneg _
      have hpoly : 5 * t ^ 4 ≤ 4 * t ^ 3 + t ^ 8 := by
        nlinarith [show 0 ≤ t ^ 3 * (t - 1) ^ 2 * (t ^ 3 + 2 * t ^ 2 + 3 * t + 4) by positivity]
      have ht3 : t ^ 3 = s ^ ((3 : ℝ) / 2) / a ^ 3 := by
        rw [div_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hsnn]; norm_num
      have ht4 : t ^ 4 = (∑ k : Fin N, w k * rad k u) ^ 2 / a ^ 4 := by
        rw [div_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hsnn, sq_abs]
      have ht8 : t ^ 8 = (∑ k : Fin N, w k * rad k u) ^ 4 / a ^ 8 := by
        rw [div_pow, show (8 : ℕ) = 2 * 4 by rfl, pow_mul, Real.sq_sqrt hsnn]
        congr 1; rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
      rw [ht3, ht4, ht8] at hpoly; ring_nf at hpoly ⊢; linarith
    have hint := integral_mono (μ := radMeasure N) Integrable.of_finite Integrable.of_finite hpw
    rw [integral_const_mul, integral_weighted_rad_sq,
      integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
      integral_const_mul] at hint
    set I := ∫ u, |∑ k : Fin N, w k * rad k u| ^ ((3 : ℝ) / 2) ∂radMeasure N
    have hstep : 4 / 3 ≤ (4 / a ^ 3) * I := by
      have h1 : (5 / a ^ 4) * V = 5 / 3 := by rw [ha4]; field_simp [hVpos.ne']
      have h2 : (1 / a ^ 8) * (3 * V ^ 2) = 1 / 3 := by
        rw [ha8]; field_simp [hVpos.ne']; norm_num
      have h3 := mul_le_mul_of_nonneg_left (integral_weighted_rad_pow_four_le w)
        (show 0 ≤ 1 / a ^ 8 by positivity)
      linarith
    have ha3_le : a ^ 3 / 3 ≤ I := by
      have h4a : 0 < a ^ 3 := pow_pos hapos 3
      have hmul := mul_le_mul_of_nonneg_left hstep h4a.le
      have hsimp : a ^ 3 * ((4 / a ^ 3) * I) = 4 * I := by field_simp [h4a.ne']
      linarith
    refine le_trans (le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) ?_) ha3_le
    have hV3 : (V ^ ((3 : ℝ) / 4)) ^ 4 = V ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hVnn]; norm_num
    simp only [mul_pow, div_pow, hV3]
    rw [show (a ^ 3) ^ 4 = (a ^ 4) ^ 3 by ring, ha4]
    linarith [pow_pos hVpos 3]

private lemma gradient_const_mul_half_norm_sq {d : ℕ} (a : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ a * (‖y‖ ^ 2 / 2)) x = a • x := by
  have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ a * (‖y‖ ^ 2 / 2))
      (innerSL ℝ (a • x)) x := by
    have h1 := (TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin d))).hasFDerivAt x
    convert h1.const_mul a using 1; ext v; simp
  exact hd.hasGradientAt.gradient.trans ((InnerProductSpace.toDual ℝ _).symm_apply_apply _)

private lemma hasLipschitzHessian_const_mul_half_norm_sq {d : ℕ} (a : ℝ) :
    TauCeti.HasLipschitzHessian 0 (fun y : EuclideanSpace ℝ (Fin d) ↦ a * (‖y‖ ^ 2 / 2)) := by
  have hhalf : TauCeti.HasLipschitzHessian 0 (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2 / 2) :=
    PaperLib.Optimization.hasLipschitzHessian_half_norm_sq
  rw [TauCeti.HasLipschitzHessian, PaperLib.Optimization.hasLipschitzHessian_iff]
  refine ⟨le_rfl, hhalf.differentiable.const_mul a, ?_, fun x y ↦ ?_⟩
  · rw [show gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ a * (‖y‖ ^ 2 / 2)) = fun x ↦ a • x
      from funext (gradient_const_mul_half_norm_sq a)]
    exact differentiable_id.const_smul a
  · rw [PaperLib.Optimization.hessianOperator_const_mul a (hhalf.differentiable_gradient x),
      PaperLib.Optimization.hessianOperator_const_mul a (hhalf.differentiable_gradient y),
      PaperLib.Optimization.hessianOperator_half_norm_sq,
      PaperLib.Optimization.hessianOperator_half_norm_sq,
      sub_self, norm_zero, zero_mul]

private lemma gradient_zero_fn {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) x = 0 :=
  ((hasFDerivAt_const (0 : ℝ) x).hasGradientAt.gradient).trans (map_zero _)

private lemma hessianMatrix_zero_fn {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    hessianMatrix (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) x = 0 := by
  apply (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin d) (n := Fin d)).injective
  rw [toEuclideanLin_hessianMatrix, map_zero]
  ext v
  have h0 : TauCeti.hessianOperator (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) x = 0 := by
    rw [← TauCeti.fderiv_gradient, show gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) =
      fun _ ↦ 0 from funext gradient_zero_fn]
    exact fderiv_const_apply (0 : EuclideanSpace ℝ (Fin d))
  simp [h0]

private lemma hasLipschitzHessian_zero_fn {d : ℕ} :
    TauCeti.HasLipschitzHessian 0 (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) := by
  simpa using hasLipschitzHessian_const_mul_half_norm_sq (d := d) 0

end Helpers

/-! ### 1. Section 2: Accuracy Measure vs. Approximate Second-Order Local Minimum -/

/-- Counterexample to Section 2 of `arXiv:2410.19644`: for `f(x) = -(1 / 4) * ‖x‖ ^ 2` on `ℝ^1`,
`x = 0`, `c = 1 / 4`, and `ε = 1`, we have `HasLipschitzHessian 0 f` and
`accuracyMeasure f c x ≤ ε ^ (3 / 2)` (in fact equal to `1`), yet
`λ_min(∇²f(x)) = -(1 / 2) < -(1 / 4) = -c * √ε`. -/
theorem counterexample_accuracyMeasure_local_min :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ -(1 / 4 : ℝ) * ‖x‖ ^ 2
    let x : EuclideanSpace ℝ (Fin 1) := 0
    let c : ℝ := 1 / 4
    let ε : ℝ := 1
    TauCeti.HasLipschitzHessian 0 f ∧ 0 < c ∧ 0 < ε ∧
      accuracyMeasure f c x ≤ ε ^ ((3 : ℝ) / 2) ∧
      (hessianMatrix f x).lambdaMin < -(c * Real.sqrt ε) := by
  dsimp only
  have hfeq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ -(1 / 4 : ℝ) * ‖x‖ ^ 2) =
      fun x ↦ (-(1 / 2 : ℝ)) * (‖x‖ ^ 2 / 2) := by ext x; ring
  have hgrad0 : gradient (fun x : EuclideanSpace ℝ (Fin 1) ↦ -(1 / 4 : ℝ) * ‖x‖ ^ 2) 0 = 0 := by
    rw [hfeq, gradient_const_mul_half_norm_sq, smul_zero]
  have hH0 : hessianMatrix (fun x : EuclideanSpace ℝ (Fin 1) ↦ -(1 / 4 : ℝ) * ‖x‖ ^ 2) 0 =
      (-(1 / 2 : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    apply (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin 1) (n := Fin 1)).injective
    rw [toEuclideanLin_hessianMatrix, hfeq,
      PaperLib.Optimization.hessianOperator_const_mul _
        (PaperLib.Optimization.hasLipschitzHessian_half_norm_sq.differentiable_gradient 0),
      PaperLib.Optimization.hessianOperator_half_norm_sq]
    ext v i; simp [Matrix.toEuclideanLin]
  have hlam :
      (hessianMatrix (fun x : EuclideanSpace ℝ (Fin 1) ↦ -(1 / 4 : ℝ) * ‖x‖ ^ 2) 0).lambdaMin =
        -(1 / 2 : ℝ) := by
    rw [hH0]
    have hsymm : ((-(1 / 2 : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).IsSymm :=
      Matrix.isSymm_one.smul _
    have hinner : ∀ v : EuclideanSpace ℝ (Fin 1),
        ⟪((-(1 / 2 : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin v, v⟫_ℝ =
          -(1 / 2 : ℝ) * ‖v‖ ^ 2 := fun v ↦ by
      rw [map_smul, LinearMap.smul_apply, inner_smul_left,
        show (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin v = v by
          ext i; simp [Matrix.toEuclideanLin],
        real_inner_self_eq_norm_sq]; simp
    have hge := le_lambdaMin_of_forall_le_inner (by norm_num) hsymm fun v ↦ (hinner v).ge
    have hle := le_inner_toEuclideanLin_of_le_lambdaMin hsymm (EuclideanSpace.single 0 (1 : ℝ))
    rw [hinner, show ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 by
      simp [EuclideanSpace.single, PiLp.norm_single]] at hle
    linarith
  refine ⟨by rw [hfeq]; exact hasLipschitzHessian_const_mul_half_norm_sq _,
    by norm_num, by norm_num, ?_, by rw [hlam]; norm_num⟩
  rw [accuracyMeasure_def, hgrad0, hlam, norm_zero, Real.zero_rpow (by norm_num)]
  have hpow : ((1 / 4 : ℝ) ^ ((3 : ℝ) / 2)) = 1 / 8 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]; norm_num
  rw [hpow]; norm_num

/-! ### 2. Appendix B: Martingale Counterexample to Matrix Moment Lemma -/

private def prefixMap (N k : ℕ) (ω : Bool × (Fin N → Bool)) : Bool × (Fin N → Option Bool) :=
  (ω.1, fun i ↦ if i.1 < k then some (ω.2 i) else none)

private def prefixFiltration (N : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (Bool × (Fin N → Bool))) where
  seq k := MeasurableSpace.comap (prefixMap N k) ⊤
  mono' k₁ k₂ hk := by
    dsimp only
    let g : Bool × (Fin N → Option Bool) → Bool × (Fin N → Option Bool) :=
      fun p ↦ (p.1, fun i ↦ if i.1 < k₁ then p.2 i else none)
    have hcomp : prefixMap N k₁ = g ∘ prefixMap N k₂ := by
      funext ω; refine Prod.ext rfl (funext fun i ↦ ?_)
      dsimp only [prefixMap, g, Function.comp_apply]
      split_ifs with h1 h2
      · rfl
      · exact absurd (lt_of_lt_of_le h1 hk) h2
      · rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono le_top
  le' _ s _ := MeasurableSet.of_discrete

/-- Counterexample to the martingale ("weakly independent") matrix moment inequality in Appendix B
of `arXiv:2410.19644`: for every `r ≥ max 3 (2 * log 2)`, there exist a finite probability space,
a filtration `ℱ`, a horizon `N > 0`, and adapted symmetric `2 × 2` martingale-difference matrices
`Y : Fin N → Ω → Matrix (Fin 2) (Fin 2) ℝ` whose third-moment norm strictly exceeds the bound
expressed in terms of the unconditional variance sum `∑ E[Y_k ^ 2]`. -/
theorem counterexample_lyapMatr_martingale {r : ℝ} (hr : max (3 : ℝ) (2 * Real.log 2) ≤ r) :
    ∃ (Ω : Type) (_ : Fintype Ω) (m0 : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (ℱ : Filtration ℕ m0) (N : ℕ) (hN : 0 < N)
      (Y : Fin N → Ω → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ k : Fin N, StronglyMeasurable[ℱ (k.1 + 1)] (Y k)) ∧
      (∀ k : Fin N, ∀ ω : Ω, (Y k ω).IsSymm) ∧
      (∀ k : Fin N, μ[Y k | ℱ k.1] =ᵐ[μ] 0) ∧
      (∀ k : Fin N, ∫ ω, Y k ω ∂μ = 0) ∧
      2 * Real.sqrt (Real.exp 1 * r) * Real.sqrt ‖∑ k : Fin N, ∫ ω, (Y k ω) ^ 2 ∂μ‖ +
          4 * Real.exp 1 * r *
            (∫ ω,
              (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
                fun k ↦ ‖Y k ω‖) ^ (3 : ℕ) ∂μ) ^ ((1 : ℝ) / 3) <
        (∫ ω, ‖∑ k : Fin N, Y k ω‖ ^ (3 : ℕ) ∂μ) ^ ((1 : ℝ) / 3) := by
  have hr3 : (3 : ℝ) ≤ r := le_trans (le_max_left _ _) hr
  set m : ℕ := Nat.ceil (24 * r) + 1
  have hm_gt : 24 * r < (m : ℝ) := by
    have := Nat.le_ceil (24 * r); push_cast [m]; linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  set N : ℕ := m ^ 2
  have hN : 0 < N := pow_pos (by exact_mod_cast hm_pos) 2
  set p : ℝ := (1 / (m : ℝ)) ^ (6 : ℕ)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hm_pos).mpr (by linarith))
  let Ω := Bool × (Fin N → Bool)
  have : IsProbabilityMeasure (bernoulliMeasure p) := isProbabilityMeasure_bernoulli hp0 hp1
  have : IsProbabilityMeasure (radMeasure N) := isProbabilityMeasure_radMeasure N
  let μ : Measure Ω := (bernoulliMeasure p).prod (radMeasure N)
  let ℱ := prefixFiltration N
  let Y : Fin N → Ω → Matrix (Fin 2) (Fin 2) ℝ :=
    fun k ω ↦ if ω.1 then (rad k ω.2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) else 0
  refine ⟨Ω, inferInstance, inferInstance, μ, inferInstance, ℱ, N, hN, Y, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    let φ : Bool × (Fin N → Option Bool) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun q ↦ if q.1 then (if q.2 k = some true then 1 else -1) • 1 else 0
    have hYeq : Y k = φ ∘ prefixMap N (k.1 + 1) := by
      funext ⟨b, u⟩; ext i j
      simp only [Y, φ, prefixMap, Function.comp_apply, Nat.lt_succ_self, ↓reduceIte, rad]
      by_cases hb : b <;> by_cases hu : u k <;> simp [hb, hu]
    rw [hYeq]
    exact measurable_from_top.stronglyMeasurable.comp_measurable (comap_measurable _)
  · intro k ω; dsimp only [Y]; split_ifs
    · exact Matrix.isSymm_one.smul _
    · exact Matrix.isSymm_zero
  · intro k; symm
    refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le k.1) Integrable.of_finite
      (fun _ _ _ ↦ Integrable.integrableOn Integrable.of_finite) (fun s hs _ ↦ ?_)
      aestronglyMeasurable_const
    simp only [Pi.zero_apply, integral_zero]
    rw [eq_comm, ← integral_indicator (ℱ.le k.1 s hs), integral_fintype Integrable.of_finite]
    let τ : Ω ≃ Ω := Equiv.prodCongr (Equiv.refl Bool) (flipCoord k)
    have hμτ : ∀ ω : Ω, μ {τ ω} = μ {ω} := fun ⟨b, u⟩ ↦ by
      change ((bernoulliMeasure p).prod (radMeasure N)) {(b, flipCoord k u)} =
        ((bernoulliMeasure p).prod (radMeasure N)) {(b, u)}
      rw [← Set.singleton_prod_singleton, ← Set.singleton_prod_singleton,
        Measure.prod_prod, Measure.prod_prod, radMeasure_singleton_eq, radMeasure_singleton_eq]
    have hsτ : ∀ ω : Ω, τ ω ∈ s ↔ ω ∈ s := fun ⟨b, u⟩ ↦ by
      rcases hs with ⟨t, _, rfl⟩
      have hpre : prefixMap N k.1 (b, flipCoord k u) = prefixMap N k.1 (b, u) := by
        refine Prod.ext rfl (funext fun i ↦ ?_)
        dsimp only [prefixMap]; split_ifs with hi
        · congr 1; simp [flipCoord, Fin.ne_of_lt hi]
        · rfl
      change prefixMap N k.1 (b, flipCoord k u) ∈ t ↔ prefixMap N k.1 (b, u) ∈ t
      rw [hpre]
    set S := ∑ ω : Ω, μ.real {ω} • s.indicator (Y k) ω
    have hS : S = -S := by
      calc S = ∑ ω : Ω, μ.real {τ ω} • s.indicator (Y k) (τ ω) := (τ.sum_comp _).symm
        _ = ∑ ω : Ω, -(μ.real {ω} • s.indicator (Y k) ω) := Finset.sum_congr rfl fun ω _ ↦ by
              by_cases hω : ω ∈ s
              · rcases ω with ⟨b, u⟩
                have hYτ : Y k (τ (b, u)) = -Y k (b, u) := by
                  change Y k (b, flipCoord k u) = -Y k (b, u)
                  cases b <;> simp [Y, rad_flip_self]
                simp [Measure.real, hμτ (b, u), Set.indicator_of_mem hω,
                  Set.indicator_of_mem ((hsτ (b, u)).mpr hω), hYτ]
              · simp [Set.indicator_of_notMem hω,
                  Set.indicator_of_notMem (fun h ↦ hω ((hsτ ω).mp h))]
        _ = -S := Finset.sum_neg_distrib _
    have h2 : (2 : ℝ) • S = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hS
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  · intro k
    rw [integral_prod _ Integrable.of_finite, integral_bernoulli hp0 hp1]
    rw [integral_rad_flip_neg k fun u ↦ by simp [Y, rad_flip_self]]
    simp [Y]
  · have hnorm_sq : ‖∑ k : Fin N, ∫ ω, (Y k ω) ^ 2 ∂μ‖ = (N : ℝ) * p := by
      have hsq : ∀ k : Fin N, ∫ ω, (Y k ω) ^ 2 ∂μ = p • (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun k ↦ by
        rw [integral_prod _ Integrable.of_finite, integral_bernoulli hp0 hp1]
        have ht : ∀ u, Y k (true, u) ^ 2 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun u ↦ by
          dsimp only [Y]; rw [ite_eq_left_iff.mpr (by simp), smul_pow, rad_sq, one_pow, one_smul]
        simp_rw [ht, integral_const, probReal_univ, one_smul]
        simp [Y]
      simp only [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      rw [norm_smul_one_matrix, abs_of_nonneg (by positivity)]
    have hmax_int :
        ∫ ω, (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
          fun k ↦ ‖Y k ω‖) ^ (3 : ℕ) ∂μ = p := by
      have hsup : ∀ ω : Ω,
          Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) (fun k ↦ ‖Y k ω‖) =
            if ω.1 then 1 else 0 := fun ω ↦ by
        have hk : ∀ k : Fin N, ‖Y k ω‖ = if ω.1 then 1 else 0 := fun k ↦ by
          dsimp only [Y]; split_ifs
          · rw [norm_smul_one_matrix]; cases h : ω.2 k <;> simp [rad, h]
          · simp
        simp_rw [hk]; exact Finset.sup'_const _ _
      simp_rw [hsup]
      rw [integral_prod _ Integrable.of_finite, integral_bernoulli hp0 hp1]
      simp [probReal_univ]
    have hsum_int :
        ∫ ω, ‖∑ k : Fin N, Y k ω‖ ^ (3 : ℕ) ∂μ =
          p * ∫ u, |∑ k : Fin N, rad k u| ^ (3 : ℕ) ∂radMeasure N := by
      have hsn : ∀ ω : Ω, ‖∑ k : Fin N, Y k ω‖ = if ω.1 then |∑ k : Fin N, rad k ω.2| else 0 :=
        fun ω ↦ by
          by_cases h1 : ω.1
          · simp only [Y, h1, ↓reduceIte, ← Finset.sum_smul, norm_smul_one_matrix]
          · simp [Y, h1]
      simp_rw [hsn]
      rw [integral_prod _ Integrable.of_finite, integral_bernoulli hp0 hp1]; simp
    have hcube_lb : ((m : ℝ) ^ 3) ≤ ∫ u, |∑ k : Fin N, rad k u| ^ (3 : ℕ) ∂radMeasure N := by
      have h := integral_abs_weighted_rad_cube_ge (fun _ : Fin N ↦ (1 : ℝ))
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at h
      have hsqN : Real.sqrt (N : ℝ) = (m : ℝ) := by
        dsimp only [N]; push_cast; exact Real.sqrt_sq hm_pos.le
      rwa [hsqN] at h
    have hp13 : p ^ ((1 : ℝ) / 3) = (1 / (m : ℝ)) ^ 2 := by
      dsimp only [p]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hsqrtNp : Real.sqrt ((N : ℝ) * p) = (1 / (m : ℝ)) ^ 2 := by
      rw [show (N : ℝ) * p = ((1 / (m : ℝ)) ^ 2) ^ 2 by
        dsimp only [N, p]; push_cast; field_simp [hm_pos.ne'], Real.sqrt_sq (by positivity)]
    have hrhs_lb : (1 / (m : ℝ)) ≤ (∫ ω, ‖∑ k : Fin N, Y k ω‖ ^ (3 : ℕ) ∂μ) ^ ((1 : ℝ) / 3) := by
      rw [hsum_int]
      have hprod : (1 / (m : ℝ)) ^ 3 ≤
          p * ∫ u, |∑ k : Fin N, rad k u| ^ (3 : ℕ) ∂radMeasure N := by
        rw [show (1 / (m : ℝ)) ^ 3 = p * (m : ℝ) ^ 3 by dsimp only [p]; field_simp [hm_pos.ne']]
        exact mul_le_mul_of_nonneg_left hcube_lb hp0
      have hrp := Real.rpow_le_rpow (by positivity) hprod (show (0 : ℝ) ≤ 1 / 3 by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hrp
      norm_num at hrp; simpa [one_div] using hrp
    rw [hnorm_sq, hmax_int, hp13, hsqrtNp]
    have hexp3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hterm1 : 2 * Real.sqrt (Real.exp 1 * r) * (1 / (m : ℝ)) ^ 2 < 1 / (2 * (m : ℝ)) := by
      have hs := Real.sqrt_lt_sqrt (by positivity)
        (show Real.exp 1 * r < ((m : ℝ) / 4) ^ 2 by nlinarith)
      rw [Real.sqrt_sq (by positivity)] at hs
      calc 2 * Real.sqrt (Real.exp 1 * r) * (1 / (m : ℝ)) ^ 2
          < ((m : ℝ) / 2) * (1 / (m : ℝ)) ^ 2 :=
            mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = 1 / (2 * (m : ℝ)) := by field_simp [hm_pos.ne']
    have hterm2 : 4 * Real.exp 1 * r * (1 / (m : ℝ)) ^ 2 < 1 / (2 * (m : ℝ)) := by
      calc 4 * Real.exp 1 * r * (1 / (m : ℝ)) ^ 2
          < ((m : ℝ) / 2) * (1 / (m : ℝ)) ^ 2 :=
            mul_lt_mul_of_pos_right (by nlinarith) (by positivity)
        _ = 1 / (2 * (m : ℝ)) := by field_simp [hm_pos.ne']
    have hsum : 1 / (2 * (m : ℝ)) + 1 / (2 * (m : ℝ)) = 1 / (m : ℝ) := by
      field_simp [hm_pos.ne']; ring
    linarith

/-! ### 3. Appendix C.2: Hessian Momentum `d = 1` Dimension Factor and Cubic Expansion -/

/-- Counterexample to the literal Hessian momentum bound in Appendix C.2 of `arXiv:2410.19644`
when `d = 1`: with `r = 2 * log 1 = 0`, `f = 0`, `β = 1`, `T = 2`, `σ_{h,0} = 0`, and unit
Rademacher Hessian noise at step `1`, the left-hand side equals `1 / 2` while the literal
right-hand side vanishes. -/
theorem counterexample_hessBound_dim_one :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
    let μ : Measure Bool :=
      (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false
    let x : ℕ → Bool → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    let hessOracle : ℕ → EuclideanSpace ℝ (Fin 1) → Bool → Matrix (Fin 1) (Fin 1) ℝ :=
      fun t _ ω ↦ if t = 0 then 0 else if ω then 1 else -1
    let H : ℕ → Bool → Matrix (Fin 1) (Fin 1) ℝ := fun t ω ↦ hessOracle t (x t ω) ω
    let r : ℝ := 2 * Real.log (1 : ℝ)
    let σTildeCube : ℝ :=
      8 * (Real.exp 1 * r) ^ ((3 : ℝ) / 2) * (1 : ℝ) ^ (3 : ℕ) +
        16 * (Real.exp 1 * r) ^ (3 : ℕ) * (1 : ℝ) ^ ((3 : ℝ) / 2) * (1 : ℝ) ^ (3 : ℕ)
    IsProbabilityMeasure μ ∧
      TauCeti.HasLipschitzHessian 0 f ∧
      IsHBHessMomentum 1 x H hessOracle ∧
      (∀ t y ω, (hessOracle t y ω).IsSymm) ∧
      (∀ t, ∫ ω, (hessOracle t (x t ω) ω - hessianMatrix f (x t ω)) ∂μ = 0) ∧
      (∫ ω, ‖hessOracle 0 (x 0 ω) ω - hessianMatrix f (x 0 ω)‖ ^ (3 : ℕ) ∂μ = 0) ∧
      (∀ t, ∫ ω, ‖hessOracle t (x t ω) ω - hessianMatrix f (x t ω)‖ ^ (2 : ℕ) ∂μ ≤ 1) ∧
      (∀ t ω, ‖hessOracle t (x t ω) ω - hessianMatrix f (x t ω)‖ ≤ 1) ∧
      10 / (1 * 2 : ℝ) * (0 : ℝ) ^ (3 : ℕ) + (1 : ℝ) ^ ((3 : ℝ) / 2) * σTildeCube +
          9 * (1 - 1) * (0 : ℝ) ^ (3 : ℕ) / (1 : ℝ) ^ (3 : ℕ) *
            ((1 / 2 : ℝ) * ∑ t ∈ Finset.range 2, ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ∂μ) <
        (1 / 2 : ℝ) *
          ∑ t ∈ Finset.range 2, ∫ ω, ‖H t ω - hessianMatrix f (x t ω)‖ ^ (3 : ℕ) ∂μ := by
  dsimp only
  have hpm : IsProbabilityMeasure unifBool := isProbabilityMeasure_unifBool
  have hnorm_pm : ∀ ω : Bool, ‖(if ω then (1 : Matrix (Fin 1) (Fin 1) ℝ) else -1)‖ = 1 := fun ω ↦ by
    cases ω
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show (-1 : Matrix (Fin 1) (Fin 1) ℝ) = (-1 : ℝ) • 1 by simp, norm_smul_one_matrix]
      norm_num
    · simp only [↓reduceIte]
      rw [show (1 : Matrix (Fin 1) (Fin 1) ℝ) = (1 : ℝ) • 1 by simp, norm_smul_one_matrix]
      norm_num
  refine ⟨hpm, hasLipschitzHessian_zero_fn, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isHBHessMomentum_iff]; exact ⟨fun _ ↦ rfl, fun _ _ ↦ by simp⟩
  · intro t y ω; split_ifs
    · exact Matrix.isSymm_zero
    · exact Matrix.isSymm_one
    · exact Matrix.isSymm_one.neg
  · intro t; simp_rw [hessianMatrix_zero_fn, sub_zero]
    change ∫ ω, (if t = 0 then (0 : Matrix (Fin 1) (Fin 1) ℝ) else if ω then 1 else -1)
      ∂unifBool = 0
    rw [integral_unifBool]; by_cases ht : t = 0 <;> simp [ht]
  · simp [hessianMatrix_zero_fn]
  · intro t; simp_rw [hessianMatrix_zero_fn, sub_zero]
    change ∫ ω, ‖if t = 0 then (0 : Matrix (Fin 1) (Fin 1) ℝ) else if ω then 1 else -1‖ ^ 2
      ∂unifBool ≤ 1
    by_cases ht : t = 0
    · simp [ht]
    · simp only [ht, ↓reduceIte, hnorm_pm, one_pow, integral_const, probReal_univ, one_smul]
      exact le_rfl
  · intro t ω; simp_rw [hessianMatrix_zero_fn, sub_zero]
    by_cases ht : t = 0
    · simp [ht]
    · simp only [ht, ↓reduceIte, hnorm_pm]
      exact le_rfl
  · simp only [hessianMatrix_zero_fn, sub_zero, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, ↓reduceIte, one_ne_zero, hnorm_pm, norm_zero, one_pow,
      zero_pow (by norm_num : (3 : ℕ) ≠ 0), integral_zero, Real.log_one, mul_zero,
      Real.zero_rpow (by norm_num : ((3 : ℝ) / 2) ≠ 0)]
    change _ < (1 / 2 : ℝ) * ∫ _ : Bool, (1 : ℝ) ∂unifBool
    rw [integral_const, probReal_univ, one_smul]; norm_num

/-- Counterexample to the cubic expansion step in Appendix C.2 of `arXiv:2410.19644`: at
`σ_h = 0`, `δ_h = 1`, `r = 3`, and `β = 1`, the cube of `4 * e * r * δ_h` equals
`64 * (e * r) ^ 3`, strictly exceeding `16 * (e * r) ^ 3`. -/
theorem counterexample_hessBound_cube_expansion :
    let σ_h : ℝ := 0
    let δ_h : ℝ := 1
    let r : ℝ := 3
    let β : ℝ := 1
    8 * (Real.exp 1 * r * β) ^ ((3 : ℝ) / 2) * σ_h ^ (3 : ℕ) +
        16 * (Real.exp 1 * r * β) ^ (3 : ℕ) * δ_h ^ (3 : ℕ) <
      β ^ (3 : ℕ) * (2 * Real.sqrt (Real.exp 1 * r / β) * σ_h + 4 * Real.exp 1 * r * δ_h) ^
        (3 : ℕ) := by
  dsimp only; ring_nf; nlinarith [pow_pos (Real.exp_pos 1) 3]

/-! ### 4. Section 3.2 & Appendix C.3: Optimized `M` and `F_0 ^ (3 / 4)` Scaling -/

private lemma isCubicStep_one_dim_quad {M x0 h a : ℝ} (hM : 0 < M) (hh : 0 ≤ h) (ha : 0 < a)
    (heq : x0 = h * a + (M / 2) * a ^ 2) :
    let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    IsCubicStep M (x0 • e0) (h • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (x0 • e0) ((x0 - a) • e0) := by
  intro e0; rw [isCubicStep_iff]; intro y _
  dsimp only [Set.mem_ofPred_eq]
  rw [cubicModel_def, cubicModel_def]
  have hy : y - x0 • e0 = (y 0 - x0) • e0 := by ext i; fin_cases i; simp [e0]
  have hx : (x0 - a) • e0 - x0 • e0 = (-a) • e0 := by ext i; fin_cases i; simp [e0]
  have he0_norm : ‖e0‖ = 1 := by simp [e0, EuclideanSpace.single, PiLp.norm_single]
  have he0_inner : ⟪e0, e0⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he0_norm, one_pow]
  have h1e0 : (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin e0 = e0 := by
    ext i; simp [Matrix.toEuclideanLin]
  have hval : ∀ t : ℝ,
      ⟪x0 • e0, t • e0⟫_ℝ +
          (1 / 2) * ⟪(h • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin (t • e0), t • e0⟫_ℝ +
          (M / 6) * ‖t • e0‖ ^ 3 =
        x0 * t + (h / 2) * t ^ 2 + (M / 6) * |t| ^ 3 := fun t ↦ by
    rw [inner_smul_left, inner_smul_right, map_smul, map_smul, LinearMap.smul_apply,
      h1e0, inner_smul_left, inner_smul_left, inner_smul_right,
      he0_inner, norm_smul, Real.norm_eq_abs, he0_norm, mul_one]
    simp; ring
  set s := y 0 - x0
  rw [hy, hx, hval (-a), hval s, abs_neg, abs_of_pos ha, heq]
  have hcub : 0 ≤ |s| ^ 3 + 2 * a ^ 3 + 3 * a ^ 2 * s := by
    by_cases hs : 0 ≤ s
    · rw [abs_of_nonneg hs]; positivity
    · push Not at hs; rw [abs_of_neg hs]
      have hns : 0 < -s := neg_pos.mpr hs
      nlinarith [show 0 ≤ (-s - a) ^ 2 * (-s + 2 * a) by positivity]
  nlinarith [show 0 ≤ (h / 2) * (s + a) ^ 2 by positivity]

/-- Counterexample to the `F_0 ^ (1 / 2)` exponent in Section 3.2 and Appendix C.3 of
`arXiv:2410.19644`: for every constant `C > 0`, there exists `F_0 > 0` such that at `L = 0`,
`σ_g = 0`, `a_g = 0`, `σ_h = 1`, `a_h = 1`, `T = 1`, the paper's chosen `M` yields
`√M * F_0 / T = F_0 ^ (3 / 4) > C * F_0 ^ (1 / 2)`, and on the quadratic `f(x) = ‖x‖ ^ 2 / 2`
with exact cubic steps and unit-variance symmetric initial Hessian noise, `E[μ_M(x_1)]` itself
strictly exceeds `C * F_0 ^ (1 / 2)`. -/
theorem counterexample_ncv_optM_F0_exponent {C : ℝ} (hC : 0 < C) :
    ∃ (F0 : ℝ), 0 < F0 ∧
      let M : ℝ := max (100 * 0)
        (max 0 (max 0
          ((1 : ℝ) ^ ((9 : ℝ) / 10) * (1 : ℝ) ^ ((3 : ℝ) / 2) * (1 : ℝ) ^ ((1 : ℝ) / 5) /
            Real.sqrt F0)))
      let paperBound : ℝ :=
        C * ((1 : ℝ) ^ ((9 : ℝ) / 20) * (1 : ℝ) ^ ((3 : ℝ) / 4) * F0 ^ ((1 : ℝ) / 2) /
          (1 : ℝ) ^ ((9 : ℝ) / 10))
      let μ : Measure Bool :=
        (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false
      M = 1 / Real.sqrt F0 ∧
      Real.sqrt M * F0 / 1 = F0 ^ ((3 : ℝ) / 4) ∧
      paperBound < Real.sqrt M * F0 / 1 ∧
      ∃ (x0 : EuclideanSpace ℝ (Fin 1)) (H0 : Bool → Matrix (Fin 1) (Fin 1) ℝ)
        (x1 : Bool → EuclideanSpace ℝ (Fin 1)),
        let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
        TauCeti.HasLipschitzHessian 0 f ∧
        f x0 - f 0 = F0 ∧
        (∀ ω, (H0 ω).IsSymm) ∧
        (∫ ω, (H0 ω - hessianMatrix f x0) ∂μ = 0) ∧
        (∀ ω, ‖H0 ω - hessianMatrix f x0‖ = 1) ∧
        (∀ ω, IsCubicStep M (gradient f x0) (H0 ω) x0 (x1 ω)) ∧
        paperBound < ∫ ω, accuracyMeasure f M (x1 ω) ∂μ := by
  set t : ℝ := 16 * C + 1
  have htpos : 0 < t := by linarith
  refine ⟨t ^ 4, pow_pos htpos 4, ?_⟩
  dsimp only
  have hsqrtF : Real.sqrt (t ^ 4) = t ^ 2 := by
    rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hM : max (100 * (0 : ℝ))
      (max 0 (max 0
        ((1 : ℝ) ^ ((9 : ℝ) / 10) * (1 : ℝ) ^ ((3 : ℝ) / 2) * (1 : ℝ) ^ ((1 : ℝ) / 5) /
          Real.sqrt (t ^ 4)))) = 1 / Real.sqrt (t ^ 4) := by simp
  have hF34 : (t ^ 4) ^ ((3 : ℝ) / 4) = t ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul htpos.le]; norm_num
  have hF12 : (t ^ 4) ^ ((1 : ℝ) / 2) = t ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul htpos.le]; norm_num
  have hterm : Real.sqrt (1 / Real.sqrt (t ^ 4)) * t ^ 4 / 1 = (t ^ 4) ^ ((3 : ℝ) / 4) := by
    rw [hsqrtF, ← one_div_pow, Real.sqrt_sq (by positivity), hF34,
      div_one, one_div, inv_mul_eq_div, div_eq_iff htpos.ne']
    ring
  have hbound_eq : C * ((1 : ℝ) ^ ((9 : ℝ) / 20) * (1 : ℝ) ^ ((3 : ℝ) / 4) *
      (t ^ 4) ^ ((1 : ℝ) / 2) / (1 : ℝ) ^ ((9 : ℝ) / 10)) = C * t ^ 2 := by rw [hF12]; simp
  refine ⟨hM, by rw [hM]; exact hterm,
    by rw [hM, hterm, hF34, hbound_eq]; nlinarith [sq_pos_of_pos htpos], ?_⟩
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he0 : ‖e0‖ = 1 := by simp [e0, EuclideanSpace.single, PiLp.norm_single]
  set x0s : ℝ := Real.sqrt 2 * t ^ 2
  let x0 : EuclideanSpace ℝ (Fin 1) := x0s • e0
  let H0 : Bool → Matrix (Fin 1) (Fin 1) ℝ := fun ω ↦ if ω then (2 : ℝ) • 1 else 0
  set aT : ℝ := Real.sqrt (4 * t ^ 4 + 2 * Real.sqrt 2 * t ^ 4) - 2 * t ^ 2
  set aF : ℝ := Real.sqrt (2 * Real.sqrt 2 * t ^ 4)
  let x1 : Bool → EuclideanSpace ℝ (Fin 1) :=
    fun ω ↦ if ω then (x0s - aT) • e0 else (x0s - aF) • e0
  have hH : hessianMatrix (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2 / 2) x0 = 1 := by
    apply (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin 1) (n := Fin 1)).injective
    rw [toEuclideanLin_hessianMatrix, PaperLib.Optimization.hessianOperator_half_norm_sq]
    ext v i; simp [Matrix.toEuclideanLin]
  refine ⟨x0, H0, x1, PaperLib.Optimization.hasLipschitzHessian_half_norm_sq,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [x0, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < x0s), he0,
      mul_one, norm_zero]
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
  · intro ω; dsimp only [H0]; split_ifs
    · exact Matrix.isSymm_one.smul 2
    · exact Matrix.isSymm_zero
  · rw [hH]; change ∫ ω, (H0 ω - 1) ∂unifBool = 0
    rw [integral_unifBool]; simp only [H0, ↓reduceIte, Bool.false_eq_true, zero_sub]
    rw [show (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - 1 = 1 by
      rw [two_smul, add_sub_cancel_right]]
    simp
  · intro ω; rw [hH]; cases ω
    · simp only [H0, Bool.false_eq_true, ↓reduceIte, zero_sub]
      rw [show (-1 : Matrix (Fin 1) (Fin 1) ℝ) = (-1 : ℝ) • 1 by simp, norm_smul_one_matrix]
      norm_num
    · simp only [H0, ↓reduceIte]
      rw [show (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - 1 = (1 : ℝ) • 1 by
        rw [two_smul, add_sub_cancel_right, one_smul]]
      rw [norm_smul_one_matrix]; norm_num
  · intro ω; rw [hM, hsqrtF, PaperLib.Optimization.gradient_half_norm_sq]; cases ω
    · simp only [H0, x1, Bool.false_eq_true, ↓reduceIte]
      have haF_eq : x0s = 0 * aF + (1 / t ^ 2 / 2) * aF ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]; field_simp [htpos.ne']; ring
      rw [← zero_smul ℝ (1 : Matrix (Fin 1) (Fin 1) ℝ)]
      exact isCubicStep_one_dim_quad (by positivity : 0 < 1 / t ^ 2) le_rfl
        (Real.sqrt_pos.mpr (by positivity)) haF_eq
    · simp only [H0, x1, ↓reduceIte]
      have haT_pos : 0 < aT := by
        have h1 : 2 * t ^ 2 < Real.sqrt (4 * t ^ 4 + 2 * Real.sqrt 2 * t ^ 4) := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * t ^ 2)]
          exact Real.sqrt_lt_sqrt (by positivity)
            (by nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2), pow_pos htpos 4])
        linarith
      have haT_eq : x0s = 2 * aT + (1 / t ^ 2 / 2) * aT ^ 2 := by
        have hsq : (aT + 2 * t ^ 2) ^ 2 = 4 * t ^ 4 + 2 * Real.sqrt 2 * t ^ 4 := by
          rw [show aT + 2 * t ^ 2 = Real.sqrt (4 * t ^ 4 + 2 * Real.sqrt 2 * t ^ 4) by ring,
            Real.sq_sqrt (by positivity)]
        field_simp [htpos.ne']; linarith
      exact isCubicStep_one_dim_quad (by positivity : 0 < 1 / t ^ 2) (by norm_num) haT_pos haT_eq
  · rw [hbound_eq]; change C * t ^ 2 < ∫ ω, accuracyMeasure _ _ (x1 ω) ∂unifBool
    rw [integral_unifBool]
    have haT_le : aT ≤ (1 / 2) * x0s := by
      have hsq : Real.sqrt (4 * t ^ 4 + 2 * Real.sqrt 2 * t ^ 4) ≤ 2 * t ^ 2 + (1 / 2) * x0s :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by
          dsimp only [x0s]; nlinarith [pow_pos htpos 4, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]⟩
      linarith
    have hrem : (1 / 2) * t ^ 2 ≤ x0s - aT := by
      dsimp only [x0s] at haT_le ⊢
      nlinarith [Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2), sq_pos_of_pos htpos]
    have htrue_lb : (1 / 4 : ℝ) * t ^ 3 ≤
        accuracyMeasure (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2 / 2)
          (max (100 * 0) (max 0 (max 0 ((1 : ℝ) ^ ((9 : ℝ) / 10) * (1 : ℝ) ^ ((3 : ℝ) / 2) *
            (1 : ℝ) ^ ((1 : ℝ) / 5) / Real.sqrt (t ^ 4))))) (x1 true) := by
      refine le_trans ?_
        (norm_grad_rpow_le_accuracyMeasure
          (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2 / 2)
          (max (100 * 0) (max 0 (max 0 ((1 : ℝ) ^ ((9 : ℝ) / 10) * (1 : ℝ) ^ ((3 : ℝ) / 2) *
            (1 : ℝ) ^ ((1 : ℝ) / 5) / Real.sqrt (t ^ 4))))) (x1 true))
      rw [PaperLib.Optimization.gradient_half_norm_sq]
      simp only [x1, ↓reduceIte, norm_smul, Real.norm_eq_abs, he0, mul_one,
        abs_of_pos (by linarith [sq_pos_of_pos htpos] : 0 < x0s - aT)]
      have h2 : (1 / 4 : ℝ) * t ^ 3 ≤ ((1 / 2 : ℝ) * t ^ 2) ^ ((3 : ℝ) / 2) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast t 2,
          ← Real.rpow_mul htpos.le]
        norm_num
        have hhalf : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) := by
          rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num]
          exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
        exact mul_le_mul_of_nonneg_right hhalf (by positivity)
      exact h2.trans (Real.rpow_le_rpow (by positivity) hrem (by norm_num))
    simp only [smul_eq_mul]
    nlinarith [accuracyMeasure_nonneg (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2 / 2)
      (max (100 * 0) (max 0 (max 0 ((1 : ℝ) ^ ((9 : ℝ) / 10) * (1 : ℝ) ^ ((3 : ℝ) / 2) *
        (1 : ℝ) ^ ((1 : ℝ) / 5) / Real.sqrt (t ^ 4))))) (x1 false), sq_pos_of_pos htpos]

/-! ### 5. Appendix C.4: Convex Telescoping Inequality and Abstract Recurrence -/

/-- Counterexample to the telescoping step in Appendix C.4 of `arXiv:2410.19644`: when `a_t` can
be negative, `F t ≥ ε > 0` does not imply
`-(1 / (2 * ε ^ (3 / 2))) * ∑ a_t ≤ ∑ (-a_t) / (2 * F_t * √(F_{t+1}))`. -/
theorem counterexample_convex_line1459_negative_at :
    let F : ℕ → ℝ := fun t ↦ if t = 0 then 100 else 1
    let a : ℕ → ℝ := fun t ↦ if t = 0 then -10 else 10
    let ε : ℝ := 1
    0 < ε ∧ (∀ t ≤ 2, ε ≤ F t) ∧ (∑ t ∈ Finset.range 2, a t = 0) ∧
      ∑ t ∈ Finset.range 2, (-a t) / (2 * F t * Real.sqrt (F (t + 1))) <
        -(1 / (2 * ε ^ ((3 : ℝ) / 2))) * ∑ t ∈ Finset.range 2, a t := by
  dsimp only
  refine ⟨by norm_num, fun t _ ↦ by split_ifs <;> norm_num,
    by simp [Finset.sum_range_succ], by simp [Finset.sum_range_succ]; norm_num⟩

/-- Counterexample to the abstract convex recurrence of Appendix C.4 of `arXiv:2410.19644` without
a nonnegativity condition on `a_t`: for every universal constant `K > 0`, even in the noiseless
regime (`∑ a_t ≤ 0`), the recurrence admits strictly positive sequences whose minimum over
`0 ≤ t < T` strictly exceeds `K * (M * D ^ 3 / T ^ 2 + F 0 * exp (-T / 3))`. -/
theorem counterexample_convex_recurrence_without_nonneg_at {K : ℝ} (hK : 0 < K) :
    ∃ (T : ℕ) (hT : 2 ≤ T) (L M D α : ℝ) (F r R a : ℕ → ℝ),
      0 < L ∧ 100 * L ≤ M ∧ D = 1 ∧ α = 10 * Real.sqrt (L / M) ∧ 0 < α ∧ α ≤ 1 ∧
      (∀ t, 0 < F t) ∧ (∀ t, 0 ≤ r t ∧ r t ≤ D) ∧
      R 0 = 0 ∧ (∀ t, R (t + 1) = (1 - α) * R t + r t ^ (3 : ℕ)) ∧
      (∀ t, a t = (M / 72) * α * R t - (M / 72) * r t ^ (3 : ℕ)) ∧
      (∀ t < T,
        (1 / (1008 * Real.sqrt M * D ^ ((3 : ℝ) / 2))) * (F (t + 1)) ^ ((3 : ℝ) / 2) - a t ≤
          F t - F (t + 1)) ∧
      ∑ t ∈ Finset.range T, a t ≤ 0 ∧
      K * (M * D ^ (3 : ℕ) / (T : ℝ) ^ (2 : ℕ) + F 0 * Real.exp (-(T : ℝ) / 3)) <
        (Finset.range T).inf' (Finset.nonempty_range_iff.mpr (by omega)) F := by
  set m : ℕ := Nat.ceil (37 * K) + 2
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
  have hm_gt : 37 * K < (m : ℝ) := by have := Nat.le_ceil (37 * K); push_cast [m]; linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  set T : ℕ := m ^ 3
  have hT : 2 ≤ T := le_trans (by norm_num : 2 ≤ 2 ^ 3) (Nat.pow_le_pow_left (by omega : 2 ≤ m) 3)
  have hT_cast : (T : ℝ) = (m : ℝ) ^ 3 := by dsimp only [T]; push_cast; rfl
  have hTpos : (0 : ℝ) < (T : ℝ) := by rw [hT_cast]; positivity
  set M : ℝ := 1
  set D : ℝ := 1
  set α : ℝ := 1 / (T : ℝ)
  set L : ℝ := α ^ 2 / 100
  set ε : ℝ := 1 / (m : ℝ) ^ 2
  let r : ℕ → ℝ := fun t ↦ if t = 0 then 1 else 0
  let R : ℕ → ℝ := fun t ↦ if t = 0 then 0 else (1 - α) ^ (t - 1)
  let a : ℕ → ℝ := fun t ↦ (M / 72) * α * R t - (M / 72) * r t ^ (3 : ℕ)
  let F : ℕ → ℝ := fun t ↦ if t = 0 then ε + (1 / 1008) * (1 / (T : ℝ)) + 1 / 72 else ε
  have hα_pos : 0 < α := by positivity
  have hα_le : α ≤ 1 := (div_le_one hTpos).mpr (by exact_mod_cast (by omega : 1 ≤ T))
  have hR_rec : ∀ t, R (t + 1) = (1 - α) * R t + r t ^ (3 : ℕ) := fun t ↦ by
    cases t <;> simp [R, r, pow_succ']
  have hε_rpow : ε ^ ((3 : ℝ) / 2) = 1 / (T : ℝ) := by
    dsimp only [ε]
    rw [show 1 / (m : ℝ) ^ 2 = (1 / (m : ℝ)) ^ (2 : ℕ) by ring, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), hT_cast]; norm_num
  have hpow_ge : (1 / 3 : ℝ) ≤ (1 - α) ^ (T - 1) := by
    have hTm1_pos : (0 : ℝ) < (T - 1 : ℕ) := by exact_mod_cast (by omega : 0 < T - 1)
    have hcast : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by
      exact_mod_cast Nat.cast_sub (by omega : 1 ≤ T)
    have h1a : 1 - α = (1 + 1 / ((T - 1 : ℕ) : ℝ))⁻¹ := by
      dsimp only [α]; rw [hcast]; field_simp [hTpos.ne', (show (T : ℝ) - 1 ≠ 0 by linarith)]; ring
    have hexp_ge : (1 + 1 / ((T - 1 : ℕ) : ℝ)) ^ (T - 1) ≤ Real.exp 1 := by
      have h1 := pow_le_pow_left₀ (by positivity)
        (by linarith [Real.add_one_le_exp (1 / ((T - 1 : ℕ) : ℝ))] :
          1 + 1 / ((T - 1 : ℕ) : ℝ) ≤ Real.exp (1 / ((T - 1 : ℕ) : ℝ))) (T - 1)
      rwa [← Real.exp_nat_mul, mul_one_div_cancel hTm1_pos.ne'] at h1
    rw [h1a, inv_pow, ← one_div, one_div_le_one_div (by norm_num) (by positivity)]
    exact hexp_ge.trans (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3)).le
  refine ⟨T, hT, L, M, D, α, F, r, R, a, by positivity, by dsimp only [L, M]; nlinarith, rfl,
    ?_, hα_pos, hα_le, fun t ↦ by dsimp only [F]; split_ifs <;> positivity,
    fun t ↦ by dsimp only [r, D]; split_ifs <;> constructor <;> norm_num,
    rfl, hR_rec, fun _ ↦ rfl, ?_, ?_, ?_⟩
  · dsimp only [L, M]
    rw [div_one, show α ^ 2 / 100 = (α / 10) ^ 2 by ring, Real.sqrt_sq (by positivity)]; ring
  · intro t ht
    rw [show 1 / (1008 * Real.sqrt M * D ^ ((3 : ℝ) / 2)) = 1 / 1008 by simp [M, D]]
    cases t with
    | zero =>
      simp only [F, a, R, r, M, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, hε_rpow]
      ring_nf; exact le_rfl
    | succ k =>
      have hdec : (1 - α) ^ (T - 1) ≤ (1 - α) ^ k :=
        pow_le_pow_of_le_one (sub_nonneg.mpr hα_le) (by linarith) (by omega)
      have ha_lb : (1 / 216 : ℝ) * (1 / (T : ℝ)) ≤ a (k + 1) := by
        simp only [a, R, r, M, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, zero_pow (by norm_num : (3 : ℕ) ≠ 0), mul_zero, sub_zero]
        dsimp only [α] at hpow_ge hdec ⊢; nlinarith [hpow_ge.trans hdec]
      simp only [F, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sub_self, hε_rpow]
      linarith
  · have ha_tele : ∀ t, a t = (M / 72) * (R t - R (t + 1)) := fun t ↦ by
      dsimp only [a]; rw [hR_rec t]; ring
    simp_rw [ha_tele, ← Finset.mul_sum, Finset.sum_range_sub' R T]
    have hRT : 0 ≤ R T := by
      dsimp only [R]; split_ifs
      · exact le_rfl
      · exact pow_nonneg (sub_nonneg.mpr hα_le) _
    dsimp only [R, M]; simp only [↓reduceIte, zero_sub]; nlinarith
  · have hinf : ε ≤ (Finset.range T).inf' (Finset.nonempty_range_iff.mpr (by omega)) F :=
      Finset.le_inf' _ _ fun t _ ↦ by
        dsimp only [F]; split_ifs
        · linarith [show 0 < (1 / 1008 : ℝ) * (1 / (T : ℝ)) + 1 / 72 by positivity]
        · exact le_rfl
    have hF0_le : F 0 ≤ 2 := by
      have hε1 : ε ≤ 1 / 4 := by
        dsimp only [ε]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      have hT1 : 1 / (T : ℝ) ≤ 1 := (div_le_one hTpos).mpr (by exact_mod_cast (by omega : 1 ≤ T))
      simp only [F, ↓reduceIte]; linarith
    have hexp_le : Real.exp (-(T : ℝ) / 3) ≤ 18 / (T : ℝ) ^ 2 := by
      have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ (T : ℝ) / 3 by positivity) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial] at hsum
      norm_num at hsum
      rw [show -(T : ℝ) / 3 = -((T : ℝ) / 3) by ring, Real.exp_neg]
      have h1 := inv_anti₀ (by positivity) (show ((T : ℝ) / 3) ^ 2 / 2 ≤ Real.exp ((T : ℝ) / 3)
        by linarith)
      have h2 : (((T : ℝ) / 3) ^ 2 / 2)⁻¹ = 18 / (T : ℝ) ^ 2 := by field_simp [hTpos.ne']; ring
      linarith
    have hbr : M * D ^ (3 : ℕ) / (T : ℝ) ^ (2 : ℕ) + F 0 * Real.exp (-(T : ℝ) / 3) ≤
        37 / (T : ℝ) ^ 2 := by
      have hF0e := mul_le_mul hF0_le hexp_le (Real.exp_pos _).le (by norm_num)
      dsimp only [M, D]; ring_nf at hF0e ⊢; linarith
    have hKlt : K * (37 / (T : ℝ) ^ 2) < ε := by
      dsimp only [ε]
      rw [hT_cast, show ((m : ℝ) ^ 3) ^ 2 = (m : ℝ) ^ 6 by ring,
        show K * (37 / (m : ℝ) ^ 6) = (37 * K) / (m : ℝ) ^ 6 by ring,
        div_lt_div_iff₀ (by positivity) (by positivity)]
      have hm3 : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ (by linarith)
      have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 := sq_pos_of_pos hm_pos
      nlinarith
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hbr hK.le) (lt_of_lt_of_le hKlt hinf)

/-! ### 6. Appendices D, E, F: SOM, HB, and MVR Counterexamples -/

/-- Counterexample to the geometric-sum inequality in Appendix D of `arXiv:2410.19644`: at
`α = β = 1 / 2` and `t = 3`, `∑_{i < 3} (1 - α)^i (1 - β)^{3 - i} = 3 / 8` strictly exceeds
`(1 - β) * (1 - min α β) ^ 3 / max α β = 1 / 8`. -/
theorem counterexample_som_geom_sum_equal_params :
    let α : ℝ := 1 / 2
    let β : ℝ := 1 / 2
    let t : ℕ := 3
    (1 - β) * (1 - min α β) ^ t / max α β <
      ∑ i ∈ Finset.range t, (1 - α) ^ i * (1 - β) ^ (t - i) := by
  dsimp only; simp [Finset.sum_range_succ]; norm_num

/-- Counterexample to the Heavy-Ball step-cancellation choice `α = 18 * L_g * γ / M` in
Appendix E of `arXiv:2410.19644`: retaining the factor `4 √3` from the HB lemma, at `L_g = 1`,
`γ = 1`, `M = 100`, and `α = 9 / 50`, the iterate-bias coefficient strictly exceeds
`M ^ (3 / 2) / 72`. -/
theorem counterexample_hb_alpha_cancellation :
    let L_g : ℝ := 1
    let γ : ℝ := 1
    let M : ℝ := 100
    let α : ℝ := 18 * L_g * γ / M
    0 < α ∧ α ≤ 1 ∧ γ ≤ M / (18 * L_g) ∧
      M ^ ((3 : ℝ) / 2) / 72 <
        4 * Real.sqrt 3 * (1 - α) ^ ((3 : ℝ) / 2) *
          (L_g ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2) / α ^ ((3 : ℝ) / 2)) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  have hM32 : (100 : ℝ) ^ ((3 : ℝ) / 2) = 1000 := by
    rw [show (100 : ℝ) = 10 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]; norm_num
  have hratio : (1 - 18 * (1 : ℝ) * 1 / 100) ^ ((3 : ℝ) / 2) *
      ((1 : ℝ) ^ ((3 : ℝ) / 2) * (1 : ℝ) ^ ((3 : ℝ) / 2) /
        (18 * (1 : ℝ) * 1 / 100) ^ ((3 : ℝ) / 2)) = (41 / 9 : ℝ) ^ ((3 : ℝ) / 2) := by
    simp only [Real.one_rpow, mul_one, one_div]
    rw [← div_eq_mul_inv, ← Real.div_rpow (by norm_num) (by norm_num)]; norm_num
  have h41 : (8 : ℝ) ≤ (41 / 9 : ℝ) ^ ((3 : ℝ) / 2) := by
    have h4 : (4 : ℝ) ^ ((3 : ℝ) / 2) = 8 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]; norm_num
    rw [← h4]; exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
  rw [hM32, mul_assoc, hratio]
  nlinarith [Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 3)]

/-- Counterexample to the MVR gradient momentum lemma in Appendix F of `arXiv:2410.19644`: for
`f = 0` on `ℝ^1` (`L_g = 0`), `α = 1 / 64`, `T = 128`, `σ_{g,0} = 0`, and independent unit
Rademacher gradient oracles on `Fin 128 → Bool`, the average `(3 / 2)`-moment error strictly
exceeds the literal `α ^ (3 / 2) * σ_g ^ (3 / 2)` right-hand side for every `γ > 0`. -/
theorem counterexample_mvr_alpha_exponent :
    let T : ℕ := 128
    let α : ℝ := 1 / 64
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
    let μ : Measure (Fin T → Bool) := Measure.pi fun _ ↦
      (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false
    let x : ℕ → (Fin T → Bool) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let gradOracle : ℕ → EuclideanSpace ℝ (Fin 1) → (Fin T → Bool) → EuclideanSpace ℝ (Fin 1) :=
      fun t _ ω ↦ if h : 0 < t ∧ t < T then (if ω ⟨t, h.2⟩ then (1 : ℝ) else -1) • e0 else 0
    let g : ℕ → (Fin T → Bool) → EuclideanSpace ℝ (Fin 1) :=
      fun t ω ↦ (∑ i : Fin T,
        (if 0 < i.1 ∧ i.1 ≤ t then α * (1 - α) ^ (t - i.1) else 0) *
          (if ω i then (1 : ℝ) else -1)) • e0
    IsProbabilityMeasure μ ∧
      (∀ t ω, TauCeti.HasLipschitzGrad 0 (fun y ↦ ⟪gradOracle t 0 ω, y⟫_ℝ) (gradOracle t · ω)) ∧
      IsMVRGradMomentum α x g gradOracle ∧
      iIndepFun (fun i : Fin T ↦ fun ω : Fin T → Bool ↦ gradOracle i.1 (x i.1 ω) ω) μ ∧
      (∀ t, ∫ ω, (gradOracle t (x t ω) ω - gradient f (x t ω)) ∂μ = 0) ∧
      (∫ ω, ‖gradOracle 0 (x 0 ω) ω - gradient f (x 0 ω)‖ ^ (2 : ℕ) ∂μ = 0) ∧
      (∀ t, ∫ ω, ‖gradOracle t (x t ω) ω - gradient f (x t ω)‖ ^ (2 : ℕ) ∂μ ≤ 1) ∧
      ∀ γ : ℝ, 0 < γ →
        (1 / (α * (T : ℝ))) * (0 : ℝ) ^ ((3 : ℝ) / 2) +
            α ^ ((3 : ℝ) / 2) * (1 : ℝ) ^ ((3 : ℝ) / 2) +
            8 * (1 - α) ^ ((3 : ℝ) / 2) * (0 : ℝ) ^ ((3 : ℝ) / 2) / (α * γ ^ ((3 : ℝ) / 2)) +
            8 * (1 - α) ^ ((3 : ℝ) / 2) * (0 : ℝ) ^ ((3 : ℝ) / 2) * γ ^ ((3 : ℝ) / 2) / α *
              ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ∂μ) <
          (1 / (T : ℝ)) *
            ∑ t ∈ Finset.range T, ∫ ω, ‖g t ω - gradient f (x t ω)‖ ^ ((3 : ℝ) / 2) ∂μ := by
  dsimp only
  have hpm : IsProbabilityMeasure (radMeasure 128) := isProbabilityMeasure_radMeasure 128
  have hpmU : IsProbabilityMeasure unifBool := isProbabilityMeasure_unifBool
  have he0_norm : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by
    simp [EuclideanSpace.single, PiLp.norm_single]
  refine ⟨hpm, fun t ω ↦ (TauCeti.hasLipschitzGrad_iff).mpr
    ⟨le_rfl, fun _ ↦ (innerSL ℝ _).hasFDerivAt, fun _ _ ↦ by simp⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isMVRGradMomentum_iff]
    refine ⟨fun ω ↦ ?_, fun t ω ↦ ?_⟩
    · have hz : ∀ i : Fin 128, ¬ (0 < i.1 ∧ i.1 ≤ 0) := fun i ↦ by omega
      have h0 : ¬ (0 < (0 : ℕ) ∧ (0 : ℕ) < 128) := by omega
      simp only [hz, ite_false, zero_mul, Finset.sum_const_zero, zero_smul]
      rw [dite_eq_right_of_eq_false (eq_false h0)]
    · simp only [add_sub_cancel_right]
      have hsplit : ∀ i : Fin 128,
          (if 0 < i.1 ∧ i.1 ≤ t + 1 then (1 / 64 : ℝ) * (1 - 1 / 64) ^ (t + 1 - i.1) else 0) *
              (if ω i then (1 : ℝ) else -1) =
            (1 - 1 / 64) *
              ((if 0 < i.1 ∧ i.1 ≤ t then (1 / 64 : ℝ) * (1 - 1 / 64) ^ (t - i.1) else 0) *
                (if ω i then (1 : ℝ) else -1)) +
              (if i.1 = t + 1 then
                (1 / 64 : ℝ) * (if ω i then (1 : ℝ) else -1) else 0) := fun i ↦ by
        rcases lt_trichotomy i.1 (t + 1) with hlt | heq | hgt
        · have hle1 : i.1 ≤ t + 1 := Nat.le_of_lt hlt
          have hle0 : i.1 ≤ t := Nat.lt_succ_iff.mp hlt
          have hne : i.1 ≠ t + 1 := Nat.ne_of_lt hlt
          by_cases hpos : 0 < i.1
          · simp only [hpos, hle1, hle0, hne, and_self, ite_true, ite_false]
            rw [show t + 1 - i.1 = (t - i.1) + 1 by omega, pow_succ']; ring
          · simp [hpos, hne]
        · rw [heq]
          have hpos : 0 < t + 1 := Nat.succ_pos t
          have hle1 : t + 1 ≤ t + 1 := le_rfl
          have hnle0 : ¬ t + 1 ≤ t := Nat.not_succ_le_self t
          simp only [hpos, hle1, hnle0, and_true, and_false, ite_true, ite_false,
            Nat.sub_self, pow_zero, mul_one]
          ring
        · have hnle1 : ¬ i.1 ≤ t + 1 := Nat.not_le_of_gt hgt
          have hnle0 : ¬ i.1 ≤ t := by omega
          have hne : i.1 ≠ t + 1 := Nat.ne_of_gt hgt
          simp [hnle1, hnle0, hne]
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, add_smul, smul_smul]
      congr 1
      by_cases ht : t + 1 < 128
      · have hpos : 0 < t + 1 ∧ t + 1 < 128 := ⟨Nat.succ_pos t, ht⟩
        rw [dite_eq_left_of_eq_true (eq_true hpos), Finset.sum_eq_single ⟨t + 1, ht⟩]
        · simp
        · intro b _ hb; rw [ite_eq_right_iff.mpr (fun h' ↦ absurd (Fin.ext h') hb)]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · have hneg : ¬ (0 < t + 1 ∧ t + 1 < 128) := fun h ↦ ht h.2
        rw [dite_eq_right_of_eq_false (eq_false hneg), smul_zero]
        have hz : ∀ i : Fin 128, (if i.1 = t + 1 then
            (1 / 64 : ℝ) * (if ω i then (1 : ℝ) else -1) else 0) = 0 := fun i ↦
          ite_eq_right_iff.mpr (fun h' ↦ by omega)
        simp only [hz, Finset.sum_const_zero, zero_smul]
  · let X : Fin 128 → Bool → EuclideanSpace ℝ (Fin 1) := fun i b ↦
      if 0 < i.1 then (if b then (1 : ℝ) else -1) • EuclideanSpace.single 0 1 else 0
    have hfun : (fun i : Fin 128 ↦ fun ω : Fin 128 → Bool ↦
        if h : 0 < i.1 ∧ i.1 < 128 then (if ω ⟨i.1, h.2⟩ then (1 : ℝ) else -1) •
          EuclideanSpace.single 0 1 else 0) = fun i ω ↦ X i (ω i) := by
      funext i ω
      by_cases hi : 0 < i.1
      · have hpos : 0 < i.1 ∧ i.1 < 128 := ⟨hi, i.2⟩
        rw [dite_eq_left_of_eq_true (eq_true hpos)]
        simp only [X, hi, ite_true]
      · have hneg : ¬ (0 < i.1 ∧ i.1 < 128) := fun h ↦ hi h.1
        rw [dite_eq_right_of_eq_false (eq_false hneg)]
        simp only [X, hi, ite_false]
    rw [hfun]
    change iIndepFun (fun i ω ↦ X i (ω i)) (Measure.pi fun _ : Fin 128 ↦ unifBool)
    exact ProbabilityTheory.iIndepFun_pi fun i ↦ (Measurable.of_discrete).aemeasurable
  · intro t; simp_rw [gradient_zero_fn, sub_zero]
    by_cases ht : 0 < t ∧ t < 128
    · change ∫ ω, (if h : 0 < t ∧ t < 128 then (rad ⟨t, h.2⟩ ω) •
        EuclideanSpace.single (0 : Fin 1) (1 : ℝ) else 0) ∂radMeasure 128 = 0
      simp_rw [dite_eq_left_of_eq_true (eq_true ht)]
      exact integral_rad_flip_neg ⟨t, ht.2⟩ fun u ↦ by simp [rad_flip_self]
    · simp [ht]
  · simp [gradient_zero_fn]
  · intro t; simp_rw [gradient_zero_fn, sub_zero]
    by_cases ht : 0 < t ∧ t < 128
    · change ∫ ω, ‖if h : 0 < t ∧ t < 128 then (rad ⟨t, h.2⟩ ω) •
        EuclideanSpace.single (0 : Fin 1) (1 : ℝ) else 0‖ ^ 2 ∂radMeasure 128 ≤ 1
      have h1 : ∀ ω, ‖if h : 0 < t ∧ t < 128 then (rad ⟨t, h.2⟩ ω) •
          EuclideanSpace.single (0 : Fin 1) (1 : ℝ) else 0‖ ^ (2 : ℕ) = 1 := fun ω ↦ by
        rw [dite_eq_left_of_eq_true (eq_true ht)]
        simp [norm_smul, Real.norm_eq_abs, he0_norm, sq_abs, rad_sq]
      simp_rw [h1, integral_const, probReal_univ, one_smul]; exact le_rfl
    · simp [ht]
  · intro γ _
    simp only [gradient_zero_fn, sub_zero, Real.zero_rpow (by norm_num : ((3 : ℝ) / 2) ≠ 0),
      Real.one_rpow, mul_zero, zero_mul, zero_div, zero_add, add_zero, mul_one]
    have hrhs_val : (1 / 64 : ℝ) ^ ((3 : ℝ) / 2) = 1 / 512 := by
      rw [show (1 / 64 : ℝ) = (1 / 8 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]; norm_num
    rw [hrhs_val]
    set q : ℝ := (1 - 1 / 64 : ℝ) ^ 2
    have hV_eq : ∀ t : ℕ, t < 128 →
        ∑ i : Fin 128, (if 0 < i.1 ∧ i.1 ≤ t then
            (1 / 64 : ℝ) * (1 - 1 / 64) ^ (t - i.1) else 0) ^ 2 =
          (1 / 64 : ℝ) ^ 2 * (1 - q ^ t) / (1 - q) := by
      intro t; induction t with
      | zero =>
        intro _; have hz : ∀ i : Fin 128, ¬ (0 < i.1 ∧ i.1 ≤ 0) := fun i ↦ by omega
        simp only [hz, ite_false, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Finset.sum_const_zero, pow_zero, sub_self, mul_zero, zero_div]
      | succ k ih =>
        intro hk
        have hsp : ∀ i : Fin 128,
            (if 0 < i.1 ∧ i.1 ≤ k + 1 then
              (1 / 64 : ℝ) * (1 - 1 / 64) ^ (k + 1 - i.1) else 0) ^ 2 =
              q * (if 0 < i.1 ∧ i.1 ≤ k then
                (1 / 64 : ℝ) * (1 - 1 / 64) ^ (k - i.1) else 0) ^ 2 +
                if i.1 = k + 1 then (1 / 64 : ℝ) ^ 2 else 0 := fun i ↦ by
          dsimp only [q]
          rcases lt_trichotomy i.1 (k + 1) with hlt | heq | hgt
          · have hle1 : i.1 ≤ k + 1 := Nat.le_of_lt hlt
            have hle0 : i.1 ≤ k := Nat.lt_succ_iff.mp hlt
            have hne : i.1 ≠ k + 1 := Nat.ne_of_lt hlt
            by_cases hpos : 0 < i.1
            · simp only [hpos, hle1, hle0, hne, and_self, ite_true, ite_false]
              rw [show k + 1 - i.1 = (k - i.1) + 1 by omega, pow_succ']; ring
            · simp [hpos, hne]
          · rw [heq]
            have hpos : 0 < k + 1 := Nat.succ_pos k
            have hle1 : k + 1 ≤ k + 1 := le_rfl
            have hnle0 : ¬ k + 1 ≤ k := Nat.not_succ_le_self k
            simp only [hpos, hle1, hnle0, and_true, and_false, ite_true, ite_false,
              Nat.sub_self, pow_zero, mul_one]
            ring
          · have hnle1 : ¬ i.1 ≤ k + 1 := Nat.not_le_of_gt hgt
            have hnle0 : ¬ i.1 ≤ k := by omega
            have hne : i.1 ≠ k + 1 := Nat.ne_of_gt hgt
            simp [hnle1, hnle0, hne]
        simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [ih (by omega), Finset.sum_eq_single ⟨k + 1, hk⟩]
        · simp only [↓reduceIte]; dsimp only [q]; field_simp; ring
        · intro b _ hb; rw [ite_eq_right_iff.mpr (fun h ↦ absurd (Fin.ext h) hb)]
        · intro hm; exact absurd (Finset.mem_univ _) hm
    have hterm_ge : ∀ t ∈ Finset.Ico 64 128, (1 / 128 : ℝ) ≤ ∫ ω,
        ‖(∑ i : Fin 128, (if 0 < i.1 ∧ i.1 ≤ t then
            (1 / 64 : ℝ) * (1 - 1 / 64) ^ (t - i.1) else 0) *
          rad i ω) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ ^ ((3 : ℝ) / 2)
          ∂radMeasure 128 := by
      intro t ht; rw [Finset.mem_Ico] at ht
      let w : Fin 128 → ℝ :=
        fun i ↦ if 0 < i.1 ∧ i.1 ≤ t then (1 / 64 : ℝ) * (1 - 1 / 64) ^ (t - i.1) else 0
      simp_rw [norm_smul, Real.norm_eq_abs, he0_norm, mul_one]
      have hkh := integral_abs_weighted_rad_rpow_ge w
      have hqt : q ^ t ≤ 1 / 2 := by
        have h1 : (1 - 1 / 64 : ℝ) ≤ Real.exp (-(1 / 64 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(1 / 64 : ℝ))]
        have h2 : q ^ t ≤ (Real.exp (-(1 / 64 : ℝ))) ^ (2 * t) := by
          dsimp only [q]; rw [← pow_mul]; exact pow_le_pow_left₀ (by norm_num) h1 (2 * t)
        have h3 : (Real.exp (-(1 / 64 : ℝ))) ^ (2 * t) ≤ Real.exp (-2) := by
          rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
          have : (64 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht.1
          push_cast; linarith
        have h4 : Real.exp (-2) ≤ 1 / 2 := by
          rw [Real.exp_neg]
          exact (inv_le_comm₀ (Real.exp_pos 2) (by norm_num)).mpr
            (by norm_num; linarith [Real.add_one_le_exp (2 : ℝ)])
        exact h2.trans (h3.trans h4)
      have hV_lb : (1 / 256 : ℝ) ≤ ∑ i : Fin 128, w i ^ 2 := by
        rw [hV_eq t ht.2, show 1 - q = 127 / 4096 by dsimp only [q]; norm_num]; linarith
      have hrp : (1 / 64 : ℝ) ≤ (∑ i : Fin 128, w i ^ 2) ^ ((3 : ℝ) / 4) := by
        rw [show (1 / 64 : ℝ) = (1 / 256 : ℝ) ^ ((3 : ℝ) / 4) by
          rw [show (1 / 256 : ℝ) = (1 / 4 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]; norm_num]
        exact Real.rpow_le_rpow (by norm_num) hV_lb (by norm_num)
      dsimp only [w] at hkh hrp; linarith
    have hsum_lb : (1 / 2 : ℝ) ≤ ∑ t ∈ Finset.range 128, ∫ ω,
        ‖(∑ i : Fin 128, (if 0 < i.1 ∧ i.1 ≤ t then
            (1 / 64 : ℝ) * (1 - 1 / 64) ^ (t - i.1) else 0) *
          rad i ω) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ ^ ((3 : ℝ) / 2)
          ∂radMeasure 128 := by
      calc (1 / 2 : ℝ) = ∑ _t ∈ Finset.Ico 64 128, (1 / 128 : ℝ) := by simp; norm_num
        _ ≤ _ := Finset.sum_le_sum hterm_ge
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
            (fun t ht ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2)
            fun _ _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    change 1 / 512 < (1 / 128 : ℝ) * ∑ t ∈ Finset.range 128, ∫ ω,
      ‖(∑ i : Fin 128, (if 0 < i.1 ∧ i.1 ≤ t then
          (1 / 64 : ℝ) * (1 - 1 / 64) ^ (t - i.1) else 0) *
        rad i ω) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ ^ ((3 : ℝ) / 2) ∂radMeasure 128
    linarith

/-- Counterexample to the initial-noise substitution in Appendix E of `arXiv:2410.19644`: when
the `α = 1` branch of `α = min 1 (18 * L_g ^ (4 / 5) / (M ^ (2 / 5) * σ_g ^ (2 / 5)))` is active,
`12 / (α * T) * σ_{g,0} ^ (3 / 2)` strictly exceeds
`12 * M ^ (2 / 5) * σ_g ^ (2 / 5) / (18 * L_g ^ (4 / 5) * T) * σ_{g,0} ^ (3 / 2)`. -/
theorem counterexample_hb_active_alpha_one_init_noise :
    let L_g : ℝ := 1
    let M : ℝ := 1
    let σ_g : ℝ := 1
    let σ_g0 : ℝ := 1
    let T : ℝ := 1
    let α : ℝ := min 1 (18 * L_g ^ ((4 : ℝ) / 5) / (M ^ ((2 : ℝ) / 5) * σ_g ^ ((2 : ℝ) / 5)))
    α = 1 ∧
      12 * M ^ ((2 : ℝ) / 5) * σ_g ^ ((2 : ℝ) / 5) / (18 * L_g ^ ((4 : ℝ) / 5) * T) *
          σ_g0 ^ ((3 : ℝ) / 2) <
        12 / (α * T) * σ_g0 ^ ((3 : ℝ) / 2) := by
  dsimp only; simp only [Real.one_rpow]; norm_num

/-- Counterexample to the third branch of `M` in Appendix C.4 (line 1472) of `arXiv:2410.19644`:
omitting `T ^ (2 / 3)` makes `L * D * σ̃_h ^ 2 / M ^ 2 = L ^ (1 / 3) * D ^ (7 / 3) * σ̃_h ^ (2 / 3)`
constant in `T`, strictly exceeding `C * L ^ (1 / 3) * D ^ (7 / 3) * σ̃_h ^ (2 / 3) / T ^ (4 / 3)`
for large `T`. -/
theorem counterexample_convex_optM_missing_T_branch {C : ℝ} (hC : 0 < C) :
    ∃ (T : ℕ), 1 ≤ T ∧
      let L : ℝ := 1
      let D : ℝ := 1
      let σhTilde : ℝ := 1000
      let M : ℝ := max (100 * L) (L ^ ((1 : ℝ) / 3) * σhTilde ^ ((2 : ℝ) / 3) / D ^ ((2 : ℝ) / 3))
      C * (L ^ ((1 : ℝ) / 3) * D ^ ((7 : ℝ) / 3) * σhTilde ^ ((2 : ℝ) / 3) /
          (T : ℝ) ^ ((4 : ℝ) / 3)) <
        L * D * σhTilde ^ (2 : ℕ) / M ^ (2 : ℕ) := by
  set n : ℕ := Nat.ceil C + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_gt : C < (n : ℝ) := by have := Nat.le_ceil C; push_cast [n]; linarith
  refine ⟨n ^ 3, Nat.one_le_pow 3 n (by omega), ?_⟩
  dsimp only
  have h1000 : (1000 : ℝ) ^ ((2 : ℝ) / 3) = 100 := by
    rw [show (1000 : ℝ) = (10 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]; norm_num
  have hT43 : ((n ^ 3 : ℕ) : ℝ) ^ ((4 : ℝ) / 3) = (n : ℝ) ^ 4 := by
    push_cast; rw [← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_mul hn_pos.le]; norm_num
  simp only [Real.one_rpow, h1000, hT43, mul_one, one_mul, div_one, max_self]
  rw [← mul_div_assoc, div_lt_iff₀ (pow_pos hn_pos 4)]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have h100 : (1000 : ℝ) ^ 2 / 100 ^ 2 = 100 := by norm_num
  rw [h100]; nlinarith [pow_le_pow_right₀ hn1 (show 1 ≤ 4 by omega)]

/-- Counterexample to the SOM `σ_g ^ (9 / 10)` exponent in Appendix D (line 1550) of
`arXiv:2410.19644`: at `M = 3175`, `σ_h = 1`, `γ = M ^ (3 / 5) * σ_h ^ (4 / 5) / σ_g ^ (2 / 5)`
satisfies `0 < γ ≤ M / 3175` for `σ_g = 3175 ^ 5`, yet
`(γ / M) ^ (3 / 4) * σ_g ^ (3 / 2) = σ_g ^ (6 / 5) * σ_h ^ (3 / 5) / M ^ (3 / 10)` strictly exceeds
`2 * σ_h ^ 3 / M ^ (3 / 2) + 2 * σ_g ^ (9 / 10) * σ_h ^ (3 / 5) / M ^ (3 / 10)`. -/
theorem counterexample_som_sigma_g_exponent :
    let M : ℝ := 3175
    let σ_h : ℝ := 1
    let σ_g : ℝ := (3175 : ℝ) ^ (5 : ℕ)
    let γ : ℝ := M ^ ((3 : ℝ) / 5) * σ_h ^ ((4 : ℝ) / 5) / σ_g ^ ((2 : ℝ) / 5)
    0 < γ ∧ γ ≤ M / 3175 ∧
      2 * σ_h ^ (3 : ℕ) / M ^ ((3 : ℝ) / 2) +
          2 * σ_g ^ ((9 : ℝ) / 10) * σ_h ^ ((3 : ℝ) / 5) / M ^ ((3 : ℝ) / 10) <
        (γ / M) ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2) := by
  dsimp only
  have h3175 : (0 : ℝ) < 3175 := by norm_num
  have hσ25 : ((3175 : ℝ) ^ (5 : ℕ)) ^ ((2 : ℝ) / 5) = 3175 ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h3175.le]; norm_num
  have hσ910 : ((3175 : ℝ) ^ (5 : ℕ)) ^ ((9 : ℝ) / 10) = (3175 : ℝ) ^ ((9 : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h3175.le]; norm_num
  have hσ32 : ((3175 : ℝ) ^ (5 : ℕ)) ^ ((3 : ℝ) / 2) = (3175 : ℝ) ^ ((15 : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h3175.le]; norm_num
  have hγ_eq : (3175 : ℝ) ^ ((3 : ℝ) / 5) * (1 : ℝ) ^ ((4 : ℝ) / 5) /
      ((3175 : ℝ) ^ (5 : ℕ)) ^ ((2 : ℝ) / 5) = (3175 : ℝ) ^ (-(7 : ℝ) / 5) := by
    rw [Real.one_rpow, mul_one, hσ25, ← Real.rpow_natCast (3175 : ℝ) 2, ← Real.rpow_sub h3175]
    norm_num
  rw [hγ_eq]
  refine ⟨Real.rpow_pos_of_pos h3175 _, ?_, ?_⟩
  · rw [div_self h3175.ne', ← Real.rpow_zero (3175 : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  · have hlhs : ((3175 : ℝ) ^ (-(7 : ℝ) / 5) / 3175) ^ ((3 : ℝ) / 4) *
        ((3175 : ℝ) ^ (5 : ℕ)) ^ ((3 : ℝ) / 2) = (3175 : ℝ) ^ ((57 : ℝ) / 10) := by
      rw [hσ32, show (3175 : ℝ) ^ (-(7 : ℝ) / 5) / 3175 = (3175 : ℝ) ^ (-(12 : ℝ) / 5) by
        nth_rw 2 [← Real.rpow_one (3175 : ℝ)]; rw [← Real.rpow_sub h3175]; norm_num,
        ← Real.rpow_mul h3175.le, ← Real.rpow_add h3175]; norm_num
    have hterm2 : 2 * ((3175 : ℝ) ^ (5 : ℕ)) ^ ((9 : ℝ) / 10) * (1 : ℝ) ^ ((3 : ℝ) / 5) /
        (3175 : ℝ) ^ ((3 : ℝ) / 10) = 2 * (3175 : ℝ) ^ ((21 : ℝ) / 5) := by
      rw [hσ910, Real.one_rpow, mul_one, mul_div_assoc, ← Real.rpow_sub h3175]; norm_num
    rw [hlhs, hterm2, one_pow, mul_one]
    have h1 : 2 / (3175 : ℝ) ^ ((3 : ℝ) / 2) ≤ 2 :=
      div_le_self (by norm_num) (Real.one_le_rpow (by norm_num) (by norm_num))
    have h2 : (3175 : ℝ) ^ ((21 : ℝ) / 5) * 3175 ≤ (3175 : ℝ) ^ ((57 : ℝ) / 10) := by
      nth_rw 2 [← Real.rpow_one (3175 : ℝ)]
      rw [← Real.rpow_add h3175]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h3 : (1 : ℝ) ≤ (3175 : ℝ) ^ ((21 : ℝ) / 5) :=
      Real.one_le_rpow (by norm_num) (by norm_num)
    linarith

/-- Counterexample to the `σ_h ^ 2 * T ^ (1 / 2) / F_0 ^ (1 / 2)` branch of `M` in Appendices D,
E, and F (lines 1566, 1646, 1723) of `arXiv:2410.19644`: setting `M = σ_h ^ 2 * √T / √F_0` yields
`√M * F_0 / T = σ_h * (F_0 / T) ^ (3 / 4)`, which strictly exceeds `C * (F_0 * σ_h / T) ^ (3 / 4)`
for large `σ_h` (the balanced branch is `σ_h ^ (3 / 2) * √T / √F_0`). -/
theorem counterexample_optM_sigma_h_sq_branch {C : ℝ} (hC : 0 < C) :
    ∃ (σ_h : ℝ), 0 < σ_h ∧
      let F0 : ℝ := 1
      let T : ℝ := 1
      let M : ℝ := σ_h ^ (2 : ℕ) * T ^ ((1 : ℝ) / 2) / F0 ^ ((1 : ℝ) / 2)
      C * (F0 * σ_h / T) ^ ((3 : ℝ) / 4) < Real.sqrt M * F0 / T := by
  set t : ℝ := C + 1
  have ht : 0 < t := by linarith
  refine ⟨t ^ 4, pow_pos ht 4, ?_⟩
  dsimp only
  simp only [Real.one_rpow, mul_one, one_mul, div_one]
  rw [Real.sqrt_sq (pow_nonneg ht.le 4), ← Real.rpow_natCast t 4, ← Real.rpow_mul ht.le]
  norm_num
  have h1 : C * t ^ 3 < t ^ 4 := by nlinarith [pow_pos ht 3]
  simpa only [Real.rpow_natCast] using h1

end Papers.arxiv_2410_19644
