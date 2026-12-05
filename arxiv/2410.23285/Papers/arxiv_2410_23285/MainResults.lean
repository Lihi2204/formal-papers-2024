module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gen Li, Changxiao Cai, "Provable
   Acceleration for Diffusion Models under Minimal Assumptions", arXiv:2410.23285 (v3),
   https://arxiv.org/abs/2410.23285. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Papers.arxiv_2410_23285.Schedule
public import Papers.arxiv_2410_23285.TailAndCondBounds
public import Papers.arxiv_2410_23285.TvCrude

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Sum
import Papers.arxiv_2410_23285.GaussianSmoothing
import Papers.arxiv_2410_23285.ScoreDerivatives
import Papers.arxiv_2410_23285.ProbabilityFlowInvariance
import Papers.arxiv_2410_23285.ScoreFlowExpr
import Papers.arxiv_2410_23285.DiscretizationMap
import Papers.arxiv_2410_23285.PosteriorComparison
import Papers.arxiv_2410_23285.AuxProcessKL
import Papers.arxiv_2410_23285.MainTheorem

/-!
# Main Convergence Guarantees (`thm:main`) and Non-Vacuity Witness

Formalizes Step 3 of the convergence proof (`analysis.tex:324-333`), the main total-variation
and KL convergence guarantee `thm:main` (`eq:TV-main`, `results.tex:86-95`) in both parametric
schedule and existential forms, an unconditional non-degenerate joint-hypothesis witness, and a
small-`T` KL disproof showing sharpness of the `C₁ log T / T ≤ 1 / 2` threshold in
`arXiv:2410.23285v3` under standard Lean axioms.

## Main declarations

* `theorem_main_of_schedule`: parametric-schedule KL divergence and Pinsker TV bound under
  `C₁ * Real.log T / T ≤ 1 / 2` (`thm:main`, `eq:TV-main`, `results.tex:86-95`).
* `theorem_main_tv`: unconditional TV bound for all `d` and `T ≥ 2` (`thm:main`, `eq:TV-main`,
  `results.tex:86-95`).
* `theorem_main`: existential-constants convergence theorem with schedule decay bound and KL
  regime `C₁ * Real.log T / T ≤ 1 / 2` (`thm:main`, `results.tex:86-95`).
* `theorem_main_nonvacuity`: unconditional non-degenerate witness on `d = 2`, `P₀ = N(0, I₂)`,
  with strictly positive score error `ε_score = 1 / 2`.
* `counterexample_thm_main_kl_small_T`: small-`T` (`d = 1`, `T = 2`) KL disproof showing that the
  KL guarantee of `theorem_main_of_schedule` and `theorem_main` fails without
  `C₁ * Real.log T / T ≤ 1 / 2`.

## Formalization notes

See `Papers/arxiv-2410.23285/README.md` (`## Formalization Notes`) for all minor source
discrepancies and repairs incorporated into the upstream bounds.
-/

public section

namespace Papers.arxiv_2410_23285

noncomputable section

open scoped ENNReal NNReal RealInnerProductSpace Topology
open MeasureTheory ProbabilityTheory Real

private lemma sum_Icc_two_score_sq_le {T : ℕ} (ε : ℕ → ℝ) (ε_score : ℝ)
    (h_sum : ε_score ^ 2 = (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, (ε t) ^ 2) :
    ∑ t ∈ Finset.Icc 2 T, ((ε (t - 1)) ^ 2 + (ε t) ^ 2) ≤ 2 * (T : ℝ) * ε_score ^ 2 := by
  have hsum_full : ∑ t ∈ Finset.Icc 1 T, (ε t) ^ 2 = (T : ℝ) * ε_score ^ 2 := by
    rcases eq_or_ne (T : ℝ) 0 with hT0 | hT0
    · obtain rfl : T = 0 := Nat.cast_eq_zero.mp hT0; simp [h_sum]
    · rw [h_sum]; field_simp [hT0]
  have hsub2 : ∑ t ∈ Finset.Icc 2 T, (ε t) ^ 2 ≤ ∑ t ∈ Finset.Icc 1 T, (ε t) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun t ht ↦ Finset.mem_Icc.mpr
      ⟨by have := (Finset.mem_Icc.mp ht).1; omega, (Finset.mem_Icc.mp ht).2⟩)
      (fun _ _ _ ↦ sq_nonneg _)
  have hsub1 : ∑ t ∈ Finset.Icc 2 T, (ε (t - 1)) ^ 2 ≤ ∑ t ∈ Finset.Icc 1 T, (ε t) ^ 2 := by
    rw [← Finset.sum_image (f := fun u ↦ (ε u) ^ 2) fun a ha b hb hab ↦ by
      have ha1 := (Finset.mem_Icc.mp ha).1; have hb1 := (Finset.mem_Icc.mp hb).1; omega]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu ↦ ?_) (fun _ _ _ ↦ sq_nonneg _)
    rcases Finset.mem_image.mp hu with ⟨t, ht, rfl⟩
    have ht' := Finset.mem_Icc.mp ht; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [Finset.sum_add_distrib]; linarith

private lemma sum_Icc_two_score_coarse_le {T : ℕ} (hT : 1 ≤ T) (ε : ℕ → ℝ) (ε_score : ℝ)
    (h_sum : ε_score ^ 2 = (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, (ε t) ^ 2) :
    ∑ t ∈ Finset.Icc 2 T, (ε t) ^ 2 ≤ (T : ℝ) * ε_score ^ 2 := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  rw [← show ∑ t ∈ Finset.Icc 1 T, (ε t) ^ 2 = (T : ℝ) * ε_score ^ 2 by
    rw [h_sum]; field_simp [hT_pos.ne']]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun t ht ↦ Finset.mem_Icc.mpr
    ⟨by have := (Finset.mem_Icc.mp ht).1; omega, (Finset.mem_Icc.mp ht).2⟩)
    (fun _ _ _ ↦ sq_nonneg _)

private lemma klDiv_forwardLaw_top_le_main {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {C_R C₀ C₁ : ℝ} (hd : 1 ≤ d) (hT : 2 ≤ T) (hCR_nn : 0 ≤ C_R) (hCR : C_R + 20 ≤ C₀)
    (hC₁ : 8 * C₀ + 8 ≤ C₁) (hStep2 : C₁ * Real.log T / T ≤ 1 / 2)
    (hMom : MomentAssumption P₀ T C_R) :
    InformationTheory.klDiv (forwardLaw P₀ (alpha T C₀ C₁) T)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
      ENNReal.ofReal (1024 * ((d : ℝ) ^ 5 * Real.log T ^ 10 / (T : ℝ) ^ 4)) := by
  have hMom' := (momentAssumption_iff P₀ T C_R).mp hMom
  have hC₀ : 1 ≤ C₀ := by linarith
  have hT_pos : (0 : ℝ) < T := by positivity
  have hT_ge1 : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog10 : (1 : ℝ) ≤ 1024 * Real.log T ^ 10 :=
    (one_le_pow₀ (n := 10) (by linarith [log_ge_half hT] : (1 : ℝ) ≤ 2 * Real.log T)).trans_eq
      (by ring)
  have hd5 : (1 : ℝ) ≤ (d : ℝ) ^ 5 := one_le_pow₀ hd_ge1
  have hT_inv4_le : (T : ℝ) ^ (-(20 : ℝ)) ≤ ((T : ℝ) ^ 4)⁻¹ := by
    rw [show -(20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg hT_pos.le,
      Real.rpow_natCast, inv_le_inv₀ (pow_pos hT_pos 20) (pow_pos hT_pos 4)]
    exact pow_le_pow_right₀ hT_ge1 (by omega)
  have hinv4_le : ((T : ℝ) ^ 4)⁻¹ ≤ 1024 * ((d : ℝ) ^ 5 * Real.log T ^ 10 / (T : ℝ) ^ 4) :=
    (by gcongr : 1 * 1 / (T : ℝ) ^ 4 ≤
      (d : ℝ) ^ 5 * (1024 * Real.log T ^ 10) / (T : ℝ) ^ 4).trans' (le_of_eq (by ring)) |>.trans_eq
      (by ring)
  have hterm1 : (1 / 2) * alphaBar T C₀ C₁ T * (∫ x₀, ‖x₀‖ ^ 2 ∂P₀) ≤
      512 * ((d : ℝ) ^ 5 * Real.log T ^ 10 / (T : ℝ) ^ 4) := by
    rw [alphaBar_top]
    have hmul : (T : ℝ) ^ (-C₀) * (∫ x₀, ‖x₀‖ ^ 2 ∂P₀) ≤ (T : ℝ) ^ (C_R - C₀) := by
      rw [show C_R - C₀ = -C₀ + C_R by ring, Real.rpow_add hT_pos]
      exact mul_le_mul_of_nonneg_left hMom'.2.le (by positivity)
    linarith [hmul.trans ((Real.rpow_le_rpow_of_exponent_le hT_ge1 (by linarith) :
      (T : ℝ) ^ (C_R - C₀) ≤ (T : ℝ) ^ (-(20 : ℝ))).trans (hT_inv4_le.trans hinv4_le))]
  have hterm2 : (d : ℝ) / 2 * alphaBar T C₀ C₁ T ^ 2 ≤
      512 * ((d : ℝ) ^ 5 * Real.log T ^ 10 / (T : ℝ) ^ 4) := by
    rw [alphaBar_top, show ((T : ℝ) ^ (-C₀)) ^ 2 = (T : ℝ) ^ (-2 * C₀) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; congr 1; ring]
    rcases le_or_gt d T with hdT | hTd
    · have hT_mul : (d : ℝ) * (T : ℝ) ^ (-2 * C₀) ≤ (T : ℝ) ^ (1 - 2 * C₀) := by
        rw [show 1 - 2 * C₀ = 1 + (-2 * C₀) by ring, Real.rpow_add hT_pos, Real.rpow_one]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdT) (by positivity)
      linarith [hT_mul.trans ((Real.rpow_le_rpow_of_exponent_le hT_ge1 (by linarith) :
        (T : ℝ) ^ (1 - 2 * C₀) ≤ (T : ℝ) ^ (-(20 : ℝ))).trans (hT_inv4_le.trans hinv4_le))]
    · have hrpow_le1 : (T : ℝ) ^ (-2 * C₀) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hT_ge1 (by linarith)
      have hratio : (1 : ℝ) ≤ ((d : ℝ) / (T : ℝ)) ^ 4 :=
        one_le_pow₀ ((one_le_div hT_pos).mpr (by exact_mod_cast hTd.le))
      have hd_le_d5 : (d : ℝ) ≤ (d : ℝ) ^ 5 / (T : ℝ) ^ 4 :=
        ((mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg d)).trans'
          (mul_one _).symm.le).trans_eq (by ring)
      have h1 := (mul_le_mul_of_nonneg_left hrpow_le1 (Nat.cast_nonneg d)).trans_eq (mul_one _)
      have h2 : (d : ℝ) ≤ ((d : ℝ) ^ 5 / (T : ℝ) ^ 4) * (1024 * Real.log T ^ 10) :=
        (by linarith : (d : ℝ) ≤ ((d : ℝ) ^ 5 / (T : ℝ) ^ 4) * 1).trans (by gcongr)
      linarith [(h1.trans h2).trans_eq (by ring :
        ((d : ℝ) ^ 5 / (T : ℝ) ^ 4) * (1024 * Real.log T ^ 10) =
          1024 * ((d : ℝ) ^ 5 * Real.log T ^ 10 / (T : ℝ) ^ 4))]
  exact (klDiv_forwardLaw_top_le P₀ hT hC₀ hC₁ hStep2 hMom'.1).trans
    (ENNReal.ofReal_le_ofReal (by linarith))

private lemma probLaw_eq_on_subsingleton {E : Type*} [MeasurableSpace E] [Subsingleton E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : μ = ν := by
  ext A _
  rcases Set.eq_empty_or_nonempty A with rfl | ⟨z, hz⟩
  · simp
  · rw [show A = Set.univ from Set.eq_univ_of_forall fun y ↦ Subsingleton.elim y z ▸ hz,
      measure_univ, measure_univ]

private lemma kl_toReal_sqrt_le (kl : ℝ≥0∞) (M a b e : ℝ) (hM : 0 < M) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (he : 0 ≤ e) (hkl : kl ≤ ENNReal.ofReal (M * (a ^ 2 + b ^ 2 + e ^ 2))) :
    kl ≠ ∞ ∧ kl.toReal / 2 ≤ kl.toReal ∧ √kl.toReal ≤ √M * (a + b + e) := by
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl,
    by linarith [ENNReal.toReal_nonneg (a := kl)], ?_⟩
  have h1 := ENNReal.toReal_le_of_le_ofReal (by positivity) hkl
  have h2 : a ^ 2 + b ^ 2 + e ^ 2 ≤ (a + b + e) ^ 2 := by nlinarith
  have h3 : kl.toReal ≤ (√M * (a + b + e)) ^ 2 :=
    (h1.trans (mul_le_mul_of_nonneg_left h2 hM.le)).trans_eq (by rw [mul_pow, Real.sq_sqrt hM.le])
  exact (Real.sqrt_le_sqrt h3).trans_eq (Real.sqrt_sq (by positivity))

private lemma intervalIntegral_sq_le {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    (∫ s in a..b, f s) ^ 2 ≤ (b - a) * ∫ s in a..b, (f s) ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · set I := ∫ s in a..b, f s; set L := b - a
    have hL : 0 < L := sub_pos.mpr hlt
    have hint1 : IntervalIntegrable f volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hf.integrableOn_Icc
    have hint2 : IntervalIntegrable (fun s ↦ (f s) ^ 2) volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hf.pow 2).integrableOn_Icc
    have hnn : 0 ≤ ∫ s in a..b, ((f s) ^ 2 - (2 * (I / L)) * f s + (I / L) ^ 2) :=
      intervalIntegral.integral_nonneg hab fun s _ ↦ by nlinarith [sq_nonneg (f s - I / L)]
    rw [intervalIntegral.integral_add (hint2.sub (hint1.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hint2 (hint1.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      show (∫ s in a..b, (f s) ^ 2) - 2 * (I / L) * I + L * (I / L) ^ 2 =
        (∫ s in a..b, (f s) ^ 2) - I ^ 2 / L by field_simp [hL.ne']; ring,
      sub_nonneg, div_le_iff₀ hL] at hnn; linarith

private lemma continuousOn_probFlow_prod {d : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioo 0 1) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ probFlow P₀ τ₀ p.1 p.2)
      (Set.Ioo 0 1 ×ˢ Set.univ) := by
  have hht : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ heatTime p.1)
      (Set.Ioo 0 1 ×ˢ Set.univ) :=
    (continuousOn_fst.div (by fun_prop : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      2 * (1 - p.1)).continuousOn fun p hp ↦ by linarith [hp.1.2]).congr
      fun p _ ↦ by dsimp only [Pi.div_apply]; exact heatTime_def p.1
  have hflow : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      probFlowHeat P₀ (heatTime τ₀) (heatTime p.1) ((√(1 - τ₀))⁻¹ • p.2))
      (Set.Ioo 0 1 ×ˢ Set.univ) :=
    (continuousOn_probFlowHeat P₀).comp
      (continuousOn_const.prodMk (hht.prodMk (by fun_prop)))
      fun p hp ↦ ⟨heatTime_pos hτ₀, heatTime_pos hp.1, Set.mem_univ _⟩
  exact ((by fun_prop : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ √(1 - p.1))
    (Set.Ioo 0 1 ×ˢ Set.univ)).smul hflow).congr fun p _ ↦ probFlow_def P₀ τ₀ p.1 p.2

private lemma tauPrev_rpow_lb_half {T : ℕ} {C₀ C₁ : ℝ} (hT : 2 ≤ T) (hC₀ : 1 ≤ C₀)
    (hC₁ : 8 * C₀ + 8 ≤ C₁) (hStep : C₁ * Real.log T / T ≤ 1 / 2) {t : ℕ} (ht : 2 ≤ t) :
    (T : ℝ) ^ (-(4 * C₁ + 2)) ≤ tauPrev T C₀ C₁ t := by
  have hC₀_pos : 0 < C₀ := by linarith
  have hT_pos : (0 : ℝ) < T := by positivity
  set τ₀ := tau T C₀ C₁ t
  have hτ₀_pos : 0 < τ₀ := tau_pos hT hC₀_pos hC₁ hStep t
  have h1a_div := one_sub_alpha_div_one_sub_alphaBar_le hT hC₀_pos hC₁ hStep ht
  rw [← tau_def, div_le_iff₀ hτ₀_pos] at h1a_div
  have h1a_le : 1 - alpha T C₀ C₁ t ≤ (1 / 2) * τ₀ := by nlinarith
  have hsub := tau_sub_tauPrev_eq T C₀ C₁ t
  have hbar_pos : 0 < alphaBar T C₀ C₁ t := alphaBar_pos hT hC₀_pos hC₁ hStep t
  have hbar_eq : alphaBar T C₀ C₁ t = 1 - τ₀ := by dsimp only [τ₀]; rw [tau_def, sub_sub_cancel]
  have hτ_sq : τ₀ * τ₀ ≤ tauPrev T C₀ C₁ t := by rw [hbar_eq] at hsub hbar_pos; nlinarith
  have hlb := tau_rpow_lb hT hC₀ hC₁ hStep t
  have hmul : (T : ℝ) ^ (-(4 * C₁ + 2)) ≤ τ₀ * τ₀ := by
    rw [show -(4 * C₁ + 2) = -(2 * C₁ + 1) + -(2 * C₁ + 1) by ring, Real.rpow_add hT_pos]
    exact mul_le_mul hlb hlb (by positivity) hτ₀_pos.le
  exact hmul.trans hτ_sq

private lemma lintegral_discretizationMap_sub_sq_le {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {C₀ C₁ : ℝ} (hT : 2 ≤ T) (hC₀ : 1 ≤ C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep2 : C₁ * Real.log T / T ≤ 1 / 2) {t : ℕ} (ht₁ : 2 ≤ t) (ht₂ : t ≤ T) :
    ∫⁻ x, ENNReal.ofReal (‖discretizationMap P₀ T C₀ C₁ t x - x‖ ^ 2)
        ∂(forwardLaw P₀ (alpha T C₀ C₁) t) ≤
      ENNReal.ofReal (4 * (1 - alpha T C₀ C₁ t) ^ 2 * (d : ℝ) *
        (T : ℝ) ^ (C₀ + 4 * C₁ + 2)) := by
  have hC₀_pos : 0 < C₀ := by linarith
  have hT_pos : (0 : ℝ) < T := by positivity
  set a := alpha T C₀ C₁ t
  set τ₀ := tau T C₀ C₁ t
  set τ₁ := tauPrev T C₀ C₁ t
  have hτ₀ : τ₀ ∈ Set.Ioo 0 1 :=
    ⟨tau_pos hT hC₀_pos hC₁ hStep2 t, tau_lt_one hT hC₀_pos hC₁ hStep2 t⟩
  have hτ₁_pos : 0 < τ₁ := tauPrev_pos hT hC₀_pos hC₁ hStep2 ht₁
  have hτ₁_lt : τ₁ < τ₀ := (tauPrev_lt_tauMid hT hC₀_pos hC₁ hStep2 ht₁ ht₂).trans
    (tauMid_lt_tau hT hC₀_pos hC₁ hStep2 ht₁ ht₂)
  have hsub : Set.Icc τ₁ τ₀ ⊆ Set.Ioo 0 1 :=
    fun _ hr ↦ ⟨hτ₁_pos.trans_le hr.1, hr.2.trans_lt hτ₀.2⟩
  have h1τ₀_eq : 1 - τ₀ = alphaBar T C₀ C₁ t := by dsimp only [τ₀]; rw [tau_def, sub_sub_cancel]
  have h1τ₀_pos : 0 < 1 - τ₀ := sub_pos.mpr hτ₀.2
  have h1a_nn : 0 ≤ 1 - a := sub_nonneg.mpr (alpha_le_one hT hC₀_pos hC₁ hStep2 t)
  have hdiff_eq : τ₀ - τ₁ = 2 * (1 - τ₀) * (1 - a) := by
    dsimp only [τ₀, τ₁]; rw [tau_sub_tauPrev_eq, h1τ₀_eq]
  have h1τ₀_lb : (T : ℝ) ^ (-C₀) ≤ 1 - τ₀ := by
    rw [h1τ₀_eq, ← alphaBar_top T C₀ C₁]; exact alphaBar_antitone hT hC₀_pos hC₁ hStep2 ht₂
  have h1τ₀_inv : (1 - τ₀)⁻¹ ≤ (T : ℝ) ^ C₀ :=
    (inv_anti₀ (by positivity) h1τ₀_lb).trans_eq (by rw [← Real.rpow_neg hT_pos.le, neg_neg])
  have hpt : ∀ x, ENNReal.ofReal (‖discretizationMap P₀ T C₀ C₁ t x - x‖ ^ 2) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * (1 - a) * (T : ℝ) ^ C₀) *
        ∫⁻ r in Set.Ioc τ₁ τ₀,
          ENNReal.ofReal (‖tildeScore P₀ r (probFlow P₀ τ₀ r x)‖ ^ 2) := fun x ↦ by
    have hs_cont : ContinuousOn (fun r ↦ ‖tildeScore P₀ r (probFlow P₀ τ₀ r x)‖)
        (Set.Icc τ₁ τ₀) :=
      (((continuousOn_tildeScore_prod P₀).comp
        (continuousOn_id.prodMk (continuousOn_probFlow_Ioo P₀ hτ₀ x))
        fun _ hr ↦ ⟨hr, Set.mem_univ _⟩).mono hsub).norm
    have hint_u0 : IntervalIntegrable (fun r ↦ ‖u0Expr P₀ r (probFlow P₀ τ₀ r x)‖) volume τ₁ τ₀ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hτ₁_lt.le).mpr
        (((continuousOn_u0Flow P₀ hτ₀ x).mono hsub).norm).integrableOn_Icc
    have hint_sc : IntervalIntegrable (fun r ↦ (1 - τ₀) ^ (-(3 : ℝ) / 2) *
        ‖tildeScore P₀ r (probFlow P₀ τ₀ r x)‖) volume τ₁ τ₀ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hτ₁_lt.le).mpr
        (continuousOn_const.mul hs_cont).integrableOn_Icc
    have hnorm_eq : ‖discretizationMap P₀ T C₀ C₁ t x - x‖ = (1 / 2 : ℝ) * √(1 - τ₀) *
        ‖∫ r in τ₁..τ₀, u0Expr P₀ r (probFlow P₀ τ₀ r x)‖ := by
      rw [discretizationMap_eq_sub_integral P₀ hT hC₀_pos hC₁ hStep2 ht₁ ht₂ x,
        sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity),
        intervalIntegral.integral_symm τ₁ τ₀, norm_neg]
    have hmono : ∫ r in τ₁..τ₀, ‖u0Expr P₀ r (probFlow P₀ τ₀ r x)‖ ≤
        (1 - τ₀) ^ (-(3 : ℝ) / 2) * ∫ r in τ₁..τ₀, ‖tildeScore P₀ r (probFlow P₀ τ₀ r x)‖ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hτ₁_lt.le hint_u0 hint_sc fun r hr ↦ ?_
      have hrpow := Real.rpow_le_rpow_of_nonpos h1τ₀_pos (by linarith [hr.2] : 1 - τ₀ ≤ 1 - r)
        (by norm_num : -(3 : ℝ) / 2 ≤ 0)
      rw [u0Expr_def, norm_smul,
        Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [(hsub hr).2]) _)]
      exact mul_le_mul_of_nonneg_right hrpow (norm_nonneg _)
    have hnorm_le : ‖discretizationMap P₀ T C₀ C₁ t x - x‖ ≤
        ((1 / 2 : ℝ) * √(1 - τ₀) * (1 - τ₀) ^ (-(3 : ℝ) / 2)) *
          ∫ r in τ₁..τ₀, ‖tildeScore P₀ r (probFlow P₀ τ₀ r x)‖ :=
      hnorm_eq ▸ (mul_le_mul_of_nonneg_left
        (intervalIntegral.norm_integral_le_integral_norm hτ₁_lt.le) (by positivity)).trans
        ((mul_le_mul_of_nonneg_left hmono (by positivity)).trans_eq (by ring))
    have hcoef_sq : ((1 / 2 : ℝ) * √(1 - τ₀) * (1 - τ₀) ^ (-(3 : ℝ) / 2)) ^ 2 * (τ₀ - τ₁) ≤
        (1 / 2 : ℝ) * (1 - a) * (T : ℝ) ^ C₀ := by
      have hrpow : (√(1 - τ₀) * (1 - τ₀) ^ (-(3 : ℝ) / 2)) ^ 2 * (1 - τ₀) = (1 - τ₀)⁻¹ := by
        rw [mul_pow, Real.sq_sqrt h1τ₀_pos.le, ← Real.rpow_natCast (_ ^ _),
          ← Real.rpow_mul h1τ₀_pos.le]
        conv_lhs => lhs; lhs; rw [← Real.rpow_one (1 - τ₀)]
        conv_lhs => rhs; rw [← Real.rpow_one (1 - τ₀)]
        rw [← Real.rpow_add h1τ₀_pos, ← Real.rpow_add h1τ₀_pos,
          show (1 : ℝ) + -(3 : ℝ) / 2 * (2 : ℕ) + 1 = -1 by norm_num, Real.rpow_neg_one]
      rw [hdiff_eq, show ((1 / 2 : ℝ) * √(1 - τ₀) * (1 - τ₀) ^ (-(3 : ℝ) / 2)) ^ 2 *
          (2 * (1 - τ₀) * (1 - a)) = (1 / 2 : ℝ) * (1 - a) *
          ((√(1 - τ₀) * (1 - τ₀) ^ (-(3 : ℝ) / 2)) ^ 2 * (1 - τ₀)) by ring, hrpow]
      exact mul_le_mul_of_nonneg_left h1τ₀_inv (by positivity)
    have hsq_pt : ‖discretizationMap P₀ T C₀ C₁ t x - x‖ ^ 2 ≤
        ((1 / 2 : ℝ) * (1 - a) * (T : ℝ) ^ C₀) *
          ∫ r in τ₁..τ₀, ‖tildeScore P₀ r (probFlow P₀ τ₀ r x)‖ ^ 2 := by
      have h1 := (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans_eq (by ring :
        (((1 / 2 : ℝ) * √(1 - τ₀) * (1 - τ₀) ^ (-(3 : ℝ) / 2)) *
          ∫ r in τ₁..τ₀, ‖tildeScore P₀ r (probFlow P₀ τ₀ r x)‖) ^ 2 =
        ((1 / 2 : ℝ) * √(1 - τ₀) * (1 - τ₀) ^ (-(3 : ℝ) / 2)) ^ 2 *
          (∫ r in τ₁..τ₀, ‖tildeScore P₀ r (probFlow P₀ τ₀ r x)‖) ^ 2)
      have h2 := (mul_le_mul_of_nonneg_left (intervalIntegral_sq_le hτ₁_lt.le hs_cont)
        (by positivity : 0 ≤ ((1 / 2 : ℝ) * √(1 - τ₀) *
          (1 - τ₀) ^ (-(3 : ℝ) / 2)) ^ 2)).trans_eq (by ring :
        ((1 / 2 : ℝ) * √(1 - τ₀) * (1 - τ₀) ^ (-(3 : ℝ) / 2)) ^ 2 * ((τ₀ - τ₁) *
          ∫ r in τ₁..τ₀, ‖tildeScore P₀ r (probFlow P₀ τ₀ r x)‖ ^ 2) =
        (((1 / 2 : ℝ) * √(1 - τ₀) * (1 - τ₀) ^ (-(3 : ℝ) / 2)) ^ 2 * (τ₀ - τ₁)) *
          ∫ r in τ₁..τ₀, ‖tildeScore P₀ r (probFlow P₀ τ₀ r x)‖ ^ 2)
      exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right hcoef_sq
        (intervalIntegral.integral_nonneg hτ₁_lt.le fun _ _ ↦ sq_nonneg _))
    have hint_Ioc : IntegrableOn (fun r ↦ ‖tildeScore P₀ r (probFlow P₀ τ₀ r x)‖ ^ 2)
        (Set.Ioc τ₁ τ₀) volume :=
      ((hs_cont.pow 2).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    refine (ENNReal.ofReal_le_ofReal hsq_pt).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), intervalIntegral.integral_of_le hτ₁_lt.le,
      ofReal_integral_eq_lintegral_ofReal hint_Ioc
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
  have haem : AEMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (‖tildeScore P₀ p.1 (probFlow P₀ τ₀ p.1 p.2)‖ ^ 2))
      ((volume.restrict (Set.Ioc τ₁ τ₀)).prod (tildeLaw P₀ τ₀)) := by
    have h1 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        tildeScore P₀ p.1 (probFlow P₀ τ₀ p.1 p.2)) (Set.Ioo 0 1 ×ˢ Set.univ) :=
      (continuousOn_tildeScore_prod P₀).comp
        (continuousOn_fst.prodMk (continuousOn_probFlow_prod P₀ hτ₀))
        fun p hp ↦ ⟨hp.1, Set.mem_univ _⟩
    rw [show (volume.restrict (Set.Ioc τ₁ τ₀)).prod (tildeLaw P₀ τ₀) =
        (volume.prod (tildeLaw P₀ τ₀)).restrict (Set.Ioc τ₁ τ₀ ×ˢ Set.univ) by
      rw [← Measure.prod_restrict, Measure.restrict_univ]]
    exact (ENNReal.continuous_ofReal.comp_continuousOn
      (((h1.mono (Set.prod_mono_left fun _ hr ↦ hsub (Set.Ioc_subset_Icc_self hr))).norm).pow 2)
      ).aemeasurable (measurableSet_Ioc.prod MeasurableSet.univ)
  set M_in : ℝ := 4 * (d : ℝ) * (T : ℝ) ^ (4 * C₁ + 2)
  have hM_in_nn : 0 ≤ M_in := by dsimp only [M_in]; positivity
  have hinner : ∀ r ∈ Set.Ioc τ₁ τ₀,
      ∫⁻ x, ENNReal.ofReal (‖tildeScore P₀ r (probFlow P₀ τ₀ r x)‖ ^ 2) ∂(tildeLaw P₀ τ₀) ≤
        ENNReal.ofReal M_in := fun r hr ↦ by
    have hr_icc : r ∈ Set.Icc τ₁ τ₀ := Set.Ioc_subset_Icc_self hr
    have hr_ioo : r ∈ Set.Ioo 0 1 := hsub hr_icc
    have hpush : ∫⁻ x, ENNReal.ofReal (‖tildeScore P₀ r (probFlow P₀ τ₀ r x)‖ ^ 2)
          ∂(tildeLaw P₀ τ₀) =
        ∫⁻ y, ENNReal.ofReal (‖tildeScore P₀ r y‖ ^ 2) ∂(tildeLaw P₀ r) := by
      rw [← tildeLaw_map_probFlow P₀ hτ₀ hr_ioo,
        lintegral_map (f := fun y ↦ ENNReal.ofReal (‖tildeScore P₀ r y‖ ^ 2))
          (ENNReal.measurable_ofReal.comp
            ((contDiff_tildeScore P₀ hr_ioo).continuous.norm.pow 2).measurable)
          (contDiff_probFlow P₀ hτ₀ hr_ioo).continuous.measurable]
    rw [hpush, ← ofReal_integral_eq_lintegral_ofReal (integrable_tildeScore_pow P₀ hr_ioo 2)
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h0 : ∫ y, ‖tildeScore P₀ r y‖ ^ 2 ∂(tildeLaw P₀ r) ≤ 4 * (d : ℝ) * r⁻¹ := by
      have hm := moment_tildeScore_le P₀ hr_ioo (k := 2) (by norm_num)
      rw [show (((2 : ℕ) : ℝ) / 2) = 1 by norm_num, Real.rpow_one, Real.rpow_one,
        div_eq_mul_inv] at hm
      exact hm.trans_eq (by norm_num; ring)
    exact h0.trans (mul_le_mul_of_nonneg_left ((inv_anti₀ (by positivity)
      ((tauPrev_rpow_lb_half hT hC₀ hC₁ hStep2 ht₁).trans hr_icc.1)).trans_eq
      (by rw [← Real.rpow_neg hT_pos.le, neg_neg])) (by positivity))
  have h1τ₀_lt1 : 1 - τ₀ ≤ 1 := by rw [h1τ₀_eq]; exact (alphaBar_lt_one hT hC₀_pos hC₁ hStep2 t).le
  have hdiff_le : τ₀ - τ₁ ≤ 2 * (1 - a) := by
    rw [hdiff_eq]
    exact (mul_le_mul_of_nonneg_right (by linarith only [h1τ₀_lt1] : 2 * (1 - τ₀) ≤ 2 * 1)
      h1a_nn).trans_eq (by ring)
  rw [forwardLaw_eq_tildeLaw P₀ hT hC₀_pos hC₁ hStep2 (by omega) ht₂]
  calc ∫⁻ x, ENNReal.ofReal (‖discretizationMap P₀ T C₀ C₁ t x - x‖ ^ 2) ∂(tildeLaw P₀ τ₀)
      ≤ ENNReal.ofReal ((1 / 2 : ℝ) * (1 - a) * (T : ℝ) ^ C₀) *
          ∫⁻ r in Set.Ioc τ₁ τ₀, ∫⁻ x,
            ENNReal.ofReal (‖tildeScore P₀ r (probFlow P₀ τ₀ r x)‖ ^ 2) ∂(tildeLaw P₀ τ₀) := by
        refine (lintegral_mono hpt).trans_eq ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, (lintegral_lintegral_swap haem).symm]
    _ ≤ ENNReal.ofReal (((1 / 2 : ℝ) * (1 - a) * (T : ℝ) ^ C₀) * (M_in * (τ₀ - τ₁))) := by
        refine (mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc hinner) _).trans_eq ?_
        rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul hM_in_nn,
          ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (4 * (1 - a) ^ 2 * (d : ℝ) * (T : ℝ) ^ (C₀ + 4 * C₁ + 2)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiff_le hM_in_nn)
          (by positivity)).trans_eq ?_
        dsimp only [M_in]
        rw [show ((1 / 2 : ℝ) * (1 - a) * (T : ℝ) ^ C₀) *
            (4 * (d : ℝ) * (T : ℝ) ^ (4 * C₁ + 2) * (2 * (1 - a))) =
          4 * (1 - a) ^ 2 * (d : ℝ) * ((T : ℝ) ^ C₀ * (T : ℝ) ^ (4 * C₁ + 2)) by ring,
          ← Real.rpow_add hT_pos, show C₀ + (4 * C₁ + 2) = C₀ + 4 * C₁ + 2 by ring]

private lemma norm_sub_sq_le_two_mul {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  nlinarith only [norm_sub_le a b, sq_nonneg (‖a‖ - ‖b‖), norm_nonneg (a - b),
    norm_nonneg a, norm_nonneg b]

private lemma band_T_lt {C₁ : ℝ} {T : ℕ} (hT : 1 ≤ T) (hC₁ : 0 < C₁)
    (hBand : 1 / 4 < C₁ * Real.log T / T) : (T : ℝ) < 64 * C₁ ^ 2 := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hlog_sqrt : Real.log T ≤ 2 * √(T : ℝ) := by
    linarith only [Real.log_le_rpow_div hT_pos.le (by norm_num : (0 : ℝ) < 1 / 2),
      Real.sqrt_eq_rpow (T : ℝ)]
  have hmul : (T : ℝ) < 4 * C₁ * Real.log T := by
    linarith only [mul_lt_mul_of_pos_left hBand hT_pos,
      show (T : ℝ) * (C₁ * Real.log T / T) = C₁ * Real.log T by field_simp [hT_pos.ne']]
  have h5 : (T : ℝ) < 8 * C₁ * √(T : ℝ) :=
    hmul.trans_le ((mul_le_mul_of_nonneg_left hlog_sqrt (by positivity)).trans_eq (by ring))
  have hsqrt_T : √(T : ℝ) < 8 * C₁ := by
    nlinarith only [Real.mul_self_sqrt hT_pos.le, h5, Real.sqrt_pos.mpr hT_pos]
  exact (Real.sq_sqrt hT_pos.le).symm ▸
    (pow_lt_pow_left₀ hsqrt_T (Real.sqrt_nonneg _) (by norm_num)).trans_eq (by ring)

private lemma lintegral_prod_fst_const_mul_ofReal {E : Type*} [MeasurableSpace E]
    (μ ν : Measure E) [IsProbabilityMeasure ν] {f : E → ℝ} (hf : Measurable f)
    {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ p : E × E, ENNReal.ofReal (c * f p.1) ∂(μ.prod ν) =
      ENNReal.ofReal c * ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  have hm : Measurable fun p : E × E ↦ ENNReal.ofReal (c * f p.1) :=
    ENNReal.measurable_ofReal.comp ((hf.const_mul c).comp measurable_fst)
  rw [lintegral_prod _ hm.aemeasurable]
  simp only [lintegral_const, measure_univ, mul_one,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun x ↦ ENNReal.ofReal_mul (q := f x) hc

private lemma lintegral_klDiv_step_le_band {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {C₀ C₁ C_clip : ℝ} {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ε : ℕ → ℝ} {ε_score : ℝ} {t : ℕ}
    (hd : 1 ≤ d) (hT : 2 ≤ T) (hC₀ : 1 ≤ C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁) (hC_clip : 0 < C_clip)
    (hStep2 : C₁ * Real.log T / T ≤ 1 / 2) (ht₁ : 2 ≤ t) (ht₂ : t ≤ T)
    (hScore : ScoreAssumption P₀ T C₀ C₁ s ε ε_score) :
    ∫⁻ x, InformationTheory.klDiv
        (auxStepKernel P₀ T C₀ C₁ t x) (samplerStepKernel T C₀ C₁ C_clip s t x)
        ∂(forwardLaw P₀ (alpha T C₀ C₁) t) ≤
      ENNReal.ofReal
        ((1280 + 20 * C_clip ^ 2) * (d : ℝ) ^ 3 * Real.log T ^ 3 * (T : ℝ) ^ (6 * C₁ + 3) +
          10 * C₁ * (Real.log T / (T : ℝ)) * (ε t) ^ 2) := by
  have hC₀_pos : 0 < C₀ := by linarith only [hC₀]
  have hT_pos : (0 : ℝ) < T := by positivity
  have hT_ge1 : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog_ge : 1 / 2 ≤ Real.log T := log_ge_half hT
  set a := alpha T C₀ C₁ t
  set τ₀ := tau T C₀ C₁ t
  set τ₁ := tauPrev T C₀ C₁ t
  set μ := forwardLaw P₀ (alpha T C₀ C₁) t
  set γ := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hτ₀ : τ₀ ∈ Set.Ioo 0 1 :=
    ⟨tau_pos hT hC₀_pos hC₁ hStep2 t, tau_lt_one hT hC₀_pos hC₁ hStep2 t⟩
  have hτ₁ : τ₁ ∈ Set.Ioo 0 1 :=
    ⟨tauPrev_pos hT hC₀_pos hC₁ hStep2 ht₁, ((tauPrev_lt_tauMid hT hC₀_pos hC₁ hStep2 ht₁
      ht₂).trans (tauMid_lt_tau hT hC₀_pos hC₁ hStep2 ht₁ ht₂)).trans hτ₀.2⟩
  have h1a_pos : 0 < 1 - a := sub_pos.mpr (alpha_lt_one hT hC₀_pos hC₁ hStep2 ht₂)
  have h1a_le : 1 - a ≤ C₁ * Real.log T / T := one_sub_alpha_le hT hC₀_pos hC₁ hStep2 t
  have h1a_half : 1 - a ≤ 1 / 2 := h1a_le.trans hStep2
  have hτ₀_inv : τ₀⁻¹ ≤ (T : ℝ) ^ (2 * C₁ + 1) :=
    (inv_anti₀ (by positivity) (tau_rpow_lb hT hC₀ hC₁ hStep2 t)).trans_eq
      (by rw [← Real.rpow_neg hT_pos.le, neg_neg])
  set R_clip : ℝ :=
    C_clip * (1 - a) * ((d : ℝ) * Real.log T / (1 - alphaBar T C₀ C₁ t)) ^ ((3 : ℝ) / 2)
  have hR_eq : R_clip = C_clip * (1 - a) * ((d : ℝ) * Real.log T / τ₀) ^ ((3 : ℝ) / 2) := by
    dsimp only [R_clip]; rw [← tau_def]
  have hR_sq : R_clip ^ 2 = C_clip ^ 2 * (1 - a) ^ 2 * ((d : ℝ) * Real.log T / τ₀) ^ 3 := by
    rw [hR_eq, mul_pow, mul_pow, ← Real.rpow_natCast (_ ^ _),
      ← Real.rpow_mul (div_nonneg (mul_nonneg (Nat.cast_nonneg d)
        (by linarith only [hlog_ge])) hτ₀.1.le)]; norm_num
  have hpt_clip : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (‖psiMap P₀ T C₀ C₁ t p.1 - clip T C₀ C₁ C_clip t (a ^ ((3 : ℝ) / 2) •
          s (t - 1) (samplerMid T C₀ C₁ s t p.1 p.2) - s t (p.1 + (1 - a) • p.2))‖ ^ 2) ≤
        ENNReal.ofReal (4 * (1 - a)⁻¹ ^ 2 * ‖discretizationMap P₀ T C₀ C₁ t p.1 - p.1‖ ^ 2) +
        ENNReal.ofReal (4 * ‖tildeScore P₀ τ₀ p.1‖ ^ 2) + ENNReal.ofReal (2 * R_clip ^ 2) :=
          fun p ↦ by
    set c_v := clip T C₀ C₁ C_clip t (a ^ ((3 : ℝ) / 2) •
      s (t - 1) (samplerMid T C₀ C₁ s t p.1 p.2) - s t (p.1 + (1 - a) • p.2))
    have hclip : ‖c_v‖ ≤ R_clip := by
      simpa only [R_clip, mul_assoc] using norm_clip_le hT hC₀_pos hC₁ hStep2 hC_clip.le t _
    have hpsi : psiMap P₀ T C₀ C₁ t p.1 =
        (1 - a)⁻¹ • (discretizationMap P₀ T C₀ C₁ t p.1 - p.1) - tildeScore P₀ τ₀ p.1 := by
      rw [psiMap_def, smul_sub, smul_smul, inv_mul_cancel₀ h1a_pos.ne', one_smul]
    have htri1 := norm_sub_sq_le_two_mul (psiMap P₀ T C₀ C₁ t p.1) c_v
    have htri2 : ‖psiMap P₀ T C₀ C₁ t p.1‖ ^ 2 ≤
        2 * ((1 - a)⁻¹ ^ 2 * ‖discretizationMap P₀ T C₀ C₁ t p.1 - p.1‖ ^ 2) +
          2 * ‖tildeScore P₀ τ₀ p.1‖ ^ 2 := by
      rw [hpsi]
      have hsub := norm_sub_sq_le_two_mul
        ((1 - a)⁻¹ • (discretizationMap P₀ T C₀ C₁ t p.1 - p.1)) (tildeScore P₀ τ₀ p.1)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1a_pos.le), mul_pow] at hsub
      linarith only [hsub]
    have hc2 := pow_le_pow_left₀ (norm_nonneg _) hclip 2
    have hbd : ‖psiMap P₀ T C₀ C₁ t p.1 - c_v‖ ^ 2 ≤
        4 * (1 - a)⁻¹ ^ 2 * ‖discretizationMap P₀ T C₀ C₁ t p.1 - p.1‖ ^ 2 +
          4 * ‖tildeScore P₀ τ₀ p.1‖ ^ 2 + 2 * R_clip ^ 2 := by
      linarith only [htri1, htri2, hc2]
    refine (ENNReal.ofReal_le_ofReal hbd).trans_eq ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
  have hm_disc : Measurable fun x ↦ ‖discretizationMap P₀ T C₀ C₁ t x - x‖ ^ 2 :=
    (((continuous_discretizationMap P₀ hτ₀ hτ₁).sub continuous_id).norm.pow 2).measurable
  have hm_sc : Measurable fun x ↦ ‖tildeScore P₀ τ₀ x‖ ^ 2 :=
    ((contDiff_tildeScore P₀ hτ₀).continuous.norm.pow 2).measurable
  have hsc_bd : ∫⁻ x, ENNReal.ofReal (‖tildeScore P₀ τ₀ x‖ ^ 2) ∂μ ≤
      ENNReal.ofReal (4 * (d : ℝ) * (T : ℝ) ^ (2 * C₁ + 1)) := by
    rw [show μ = tildeLaw P₀ τ₀ from forwardLaw_eq_tildeLaw P₀ hT hC₀_pos hC₁ hStep2
      (by omega) ht₂, ← ofReal_integral_eq_lintegral_ofReal (integrable_tildeScore_pow P₀ hτ₀ 2)
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h0 : ∫ x, ‖tildeScore P₀ τ₀ x‖ ^ 2 ∂(tildeLaw P₀ τ₀) ≤ 4 * (d : ℝ) * τ₀⁻¹ := by
      have hm := moment_tildeScore_le P₀ hτ₀ (k := 2) (by norm_num)
      rw [show (((2 : ℕ) : ℝ) / 2) = 1 by norm_num, Real.rpow_one, Real.rpow_one,
        div_eq_mul_inv] at hm
      exact hm.trans_eq (by norm_num; ring)
    exact h0.trans (mul_le_mul_of_nonneg_left hτ₀_inv (by positivity))
  have hI_clip : ∫⁻ p, ENNReal.ofReal (‖psiMap P₀ T C₀ C₁ t p.1 - clip T C₀ C₁ C_clip t
        (a ^ ((3 : ℝ) / 2) • s (t - 1) (samplerMid T C₀ C₁ s t p.1 p.2) -
          s t (p.1 + (1 - a) • p.2))‖ ^ 2) ∂(μ.prod γ) ≤
      ENNReal.ofReal (4 * (1 - a)⁻¹ ^ 2 * (4 * (1 - a) ^ 2 * (d : ℝ) *
          (T : ℝ) ^ (C₀ + 4 * C₁ + 2)) +
        4 * (4 * (d : ℝ) * (T : ℝ) ^ (2 * C₁ + 1)) + 2 * R_clip ^ 2) := by
    refine (lintegral_mono hpt_clip).trans ?_
    have hm_d1 : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (4 * (1 - a)⁻¹ ^ 2 * ‖discretizationMap P₀ T C₀ C₁ t p.1 - p.1‖ ^ 2) :=
      ENNReal.measurable_ofReal.comp ((hm_disc.const_mul _).comp measurable_fst)
    rw [lintegral_add_right _ measurable_const,
      lintegral_add_left hm_d1 fun p ↦ ENNReal.ofReal (4 * ‖tildeScore P₀ τ₀ p.1‖ ^ 2),
      lintegral_const, measure_univ, mul_one,
      lintegral_prod_fst_const_mul_ofReal μ γ hm_disc (by positivity),
      lintegral_prod_fst_const_mul_ofReal μ γ hm_sc (by norm_num)]
    have h1 := (mul_le_mul_right (lintegral_discretizationMap_sub_sq_le P₀ hT hC₀ hC₁ hStep2
      ht₁ ht₂) (ENNReal.ofReal (4 * (1 -
        a)⁻¹ ^ 2))).trans_eq (ENNReal.ofReal_mul (by positivity)).symm
    have h2 := (mul_le_mul_right hsc_bd (ENNReal.ofReal 4)).trans_eq
      (ENNReal.ofReal_mul (by norm_num)).symm
    refine (add_le_add (add_le_add h1 h2) le_rfl).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hfin_alg : 10 * (1 - a) * (4 * (1 - a)⁻¹ ^ 2 *
        (4 * (1 - a) ^ 2 * (d : ℝ) * (T : ℝ) ^ (C₀ + 4 * C₁ + 2)) +
        4 * (4 * (d : ℝ) * (T : ℝ) ^ (2 * C₁ + 1)) + 2 * R_clip ^ 2 + (ε t) ^ 2) ≤
      (1280 + 20 * C_clip ^ 2) * (d : ℝ) ^ 3 * Real.log T ^ 3 * (T : ℝ) ^ (6 * C₁ + 3) +
        10 * C₁ * (Real.log T / (T : ℝ)) * (ε t) ^ 2 := by
    have hd_le3 : (d : ℝ) ≤ (d : ℝ) ^ 3 := by
      simpa using pow_le_pow_right₀ hd_ge1 (by omega : 1 ≤ 3)
    have hlog3 : (1 : ℝ) ≤ 8 * Real.log T ^ 3 :=
      (one_le_pow₀ (n :=
        3) (by linarith only [hlog_ge] : (1 : ℝ) ≤ 2 * Real.log T)).trans_eq (by ring)
    have hexp1 : (T : ℝ) ^ (C₀ + 4 * C₁ + 2) ≤ (T : ℝ) ^ (6 * C₁ + 3) :=
      Real.rpow_le_rpow_of_exponent_le hT_ge1 (by linarith only [hC₀, hC₁])
    have hexp2 : (T : ℝ) ^ (2 * C₁ + 1) ≤ (T : ℝ) ^ (6 * C₁ + 3) :=
      Real.rpow_le_rpow_of_exponent_le hT_ge1 (by linarith only [hC₀, hC₁])
    have ht1 : 10 * (1 - a) * (4 * (1 - a)⁻¹ ^ 2 *
          (4 * (1 - a) ^ 2 * (d : ℝ) * (T : ℝ) ^ (C₀ + 4 * C₁ + 2))) ≤
        640 * (d : ℝ) ^ 3 * Real.log T ^ 3 * (T : ℝ) ^ (6 * C₁ + 3) := by
      rw [show 10 * (1 - a) * (4 * (1 - a)⁻¹ ^ 2 *
          (4 * (1 - a) ^ 2 * (d : ℝ) * (T : ℝ) ^ (C₀ + 4 * C₁ + 2))) =
        160 * (1 - a) * (d : ℝ) * (T : ℝ) ^ (C₀ + 4 * C₁ + 2) by field_simp [h1a_pos.ne']; ring]
      calc 160 * (1 - a) * (d : ℝ) * (T : ℝ) ^ (C₀ + 4 * C₁ + 2)
          ≤ 80 * (d : ℝ) ^ 3 * (8 * Real.log T ^ 3) * (T : ℝ) ^ (6 * C₁ + 3) := by
            calc _ ≤ 160 * (1 / 2) * (d : ℝ) ^ 3 * (T : ℝ) ^ (6 * C₁ + 3) := by gcongr
              _ ≤ 80 * (d : ℝ) ^ 3 * (8 * Real.log T ^ 3) * (T : ℝ) ^ (6 * C₁ + 3) := by
                rw [show 160 * (1 / 2 : ℝ) * (d : ℝ) ^ 3 * (T : ℝ) ^ (6 * C₁ + 3) =
                  80 * (d : ℝ) ^ 3 * 1 * (T : ℝ) ^ (6 * C₁ + 3) by ring]; gcongr
        _ = 640 * (d : ℝ) ^ 3 * Real.log T ^ 3 * (T : ℝ) ^ (6 * C₁ + 3) := by ring
    have ht2 : 10 * (1 - a) * (4 * (4 * (d : ℝ) * (T : ℝ) ^ (2 * C₁ + 1))) ≤
        640 * (d : ℝ) ^ 3 * Real.log T ^ 3 * (T : ℝ) ^ (6 * C₁ + 3) := by
      calc 10 * (1 - a) * (4 * (4 * (d : ℝ) * (T : ℝ) ^ (2 * C₁ + 1)))
          ≤ 10 * (1 / 2) * (4 * (4 * (d : ℝ) ^ 3 * (T : ℝ) ^ (6 * C₁ + 3))) := by gcongr
        _ ≤ 80 * (d : ℝ) ^ 3 * (8 * Real.log T ^ 3) * (T : ℝ) ^ (6 * C₁ + 3) := by
            rw [show 10 * (1 / 2 : ℝ) * (4 * (4 * (d : ℝ) ^ 3 * (T : ℝ) ^ (6 * C₁ + 3))) =
              80 * (d : ℝ) ^ 3 * 1 * (T : ℝ) ^ (6 * C₁ + 3) by ring]; gcongr
        _ = 640 * (d : ℝ) ^ 3 * Real.log T ^ 3 * (T : ℝ) ^ (6 * C₁ + 3) := by ring
    have ht3 : 10 * (1 - a) * (2 * R_clip ^ 2) ≤
        20 * C_clip ^ 2 * (d : ℝ) ^ 3 * Real.log T ^ 3 * (T : ℝ) ^ (6 * C₁ + 3) := by
      rw [hR_sq]
      have h1a3 : (1 - a) ^ 3 ≤ 1 := pow_le_one₀ h1a_pos.le (by linarith only [h1a_half])
      have hτ0_inv_nn : 0 ≤ τ₀⁻¹ := inv_nonneg.mpr hτ₀.1.le
      have hτ3 : τ₀⁻¹ ^ 3 ≤ (T : ℝ) ^ (6 * C₁ + 3) :=
        (pow_le_pow_left₀ hτ0_inv_nn hτ₀_inv 3).trans_eq
          (by rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hT_pos.le]; congr 1; ring)
      rw [show 10 * (1 - a) * (2 * (C_clip ^ 2 * (1 - a) ^ 2 * ((d : ℝ) * Real.log T / τ₀) ^ 3)) =
        20 * C_clip ^ 2 * (1 - a) ^ 3 * (d : ℝ) ^ 3 * Real.log T ^ 3 * τ₀⁻¹ ^ 3 by ring]
      exact (mul_le_mul (by gcongr : 20 * C_clip ^ 2 * (1 - a) ^ 3 * (d : ℝ) ^ 3 *
          Real.log T ^ 3 ≤ 20 * C_clip ^ 2 * 1 * (d : ℝ) ^ 3 * Real.log T ^ 3)
        hτ3 (pow_nonneg hτ0_inv_nn 3) (by positivity)).trans_eq (by ring)
    have ht4 : 10 * (1 - a) * (ε t) ^ 2 ≤ 10 * C₁ * (Real.log T / (T : ℝ)) * (ε t) ^ 2 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1a_le (by norm_num))
        (sq_nonneg _)).trans_eq (by ring)
    linarith only [ht1, ht2, ht3, ht4]
  refine (lintegral_klDiv_step_le P₀ hT hC₀_pos hC₁ hStep2 ht₁ ht₂ hScore).trans <|
    (mul_le_mul_of_nonneg_left (add_le_add hI_clip le_rfl) bot_le).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hfin_alg

private lemma klDiv_steps_sum_le_band {C_R C₀ C₁ C_clip : ℝ}
    (hCR_nn : 0 ≤ C_R) (hCR : C_R + 20 ≤ C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁) (hC_clip : 0 < C_clip) :
    ∃ M_band > 0, ∀ {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
      {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
      {ε : ℕ → ℝ} {ε_score : ℝ},
      1 ≤ d → 2 ≤ T → 1 / 4 < C₁ * Real.log T / T → C₁ * Real.log T / T ≤ 1 / 2 →
      ScoreAssumption P₀ T C₀ C₁ s ε ε_score →
      ∑ t ∈ Finset.Icc 2 T, ∫⁻ x, InformationTheory.klDiv
          (auxStepKernel P₀ T C₀ C₁ t x) (samplerStepKernel T C₀ C₁ C_clip s t x)
          ∂(forwardLaw P₀ (alpha T C₀ C₁) t) ≤
        ENNReal.ofReal (M_band *
          (((d : ℝ) ^ ((5 : ℝ) / 2) * Real.log T ^ 5 / (T : ℝ) ^ 2) ^ 2 +
            ((d : ℝ) ^ ((3 : ℝ) / 2) * Real.log T ^ 3 / (T : ℝ) *
              (ε_score * √(Real.log T))) ^ 2 +
            (ε_score * √(Real.log T)) ^ 2)) := by
  have hC₀ : 1 ≤ C₀ := by linarith only [hCR_nn, hCR]
  have hC₁_pos : 0 < C₁ := by linarith only [hC₀, hC₁]
  set M_band : ℝ := 128 * (1280 + 20 * C_clip ^ 2) * (64 * C₁ ^ 2) ^ (6 * C₁ + 8) + 10 * C₁
  refine ⟨M_band, by dsimp only [M_band]; positivity,
    fun {d T} P₀ _ {s ε ε_score} hd hT hBand hStep2 hScore ↦ ?_⟩
  have hε_sum := ((scoreAssumption_iff P₀ T C₀ C₁ s ε ε_score).mp hScore).2.2.2
  have hT_pos : (0 : ℝ) < T := by positivity
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog_ge : 1 / 2 ≤ Real.log T := log_ge_half hT
  have hT_lt : (T : ℝ) < 64 * C₁ ^ 2 := band_T_lt (by omega) hC₁_pos hBand
  set A : ℝ := (d : ℝ) ^ ((5 : ℝ) / 2) * Real.log T ^ 5 / (T : ℝ) ^ 2
  set E : ℝ := ε_score * √(Real.log T)
  have hA_sq : A ^ 2 = (d : ℝ) ^ 5 * Real.log T ^ 10 / (T : ℝ) ^ 4 := by
    have hd5 : ((d : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 = (d : ℝ) ^ 5 := by
      rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (Nat.cast_nonneg d)]; norm_num
    dsimp only [A]; rw [div_pow, mul_pow, hd5, ← pow_mul, ← pow_mul]
  have hE_sq : E ^ 2 = Real.log T * ε_score ^ 2 := by
    dsimp only [E]; rw [mul_pow, Real.sq_sqrt (by linarith only [hlog_ge])]; ring
  let term : ℕ → ℝ := fun t ↦
    (1280 + 20 * C_clip ^ 2) * (d : ℝ) ^ 3 * Real.log T ^ 3 * (T : ℝ) ^ (6 * C₁ + 3) +
      10 * C₁ * (Real.log T / (T : ℝ)) * (ε t) ^ 2
  have hterm_nn : ∀ t ∈ Finset.Icc 2 T, 0 ≤ term t := fun _ _ ↦ by dsimp only [term]; positivity
  refine (Finset.sum_le_sum fun t ht ↦ lintegral_klDiv_step_le_band P₀ hd hT hC₀ hC₁ hC_clip
    hStep2 (Finset.mem_Icc.mp ht).1 (Finset.mem_Icc.mp ht).2 hScore).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg hterm_nn]
  refine ENNReal.ofReal_le_ofReal ?_
  have hIcc_card : ((Finset.Icc 2 T).card : ℝ) ≤ T := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : T + 1 - 2 ≤ T)
  have hsum_term : ∑ t ∈ Finset.Icc 2 T, term t =
      ((Finset.Icc 2 T).card : ℝ) *
        ((1280 + 20 * C_clip ^ 2) * (d : ℝ) ^ 3 * Real.log T ^ 3 * (T : ℝ) ^ (6 * C₁ + 3)) +
      10 * C₁ * (Real.log T / (T : ℝ)) * ∑ t ∈ Finset.Icc 2 T, (ε t) ^ 2 := by
    dsimp only [term]; rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have hd3_le5 : (d : ℝ) ^ 3 ≤ (d : ℝ) ^ 5 := pow_le_pow_right₀ hd_ge1 (by omega)
  have hlog3_le10 : Real.log T ^ 3 ≤ 128 * Real.log T ^ 10 :=
    ((mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 7) (by linarith only [hlog_ge] :
      (1 : ℝ) ≤ 2 * Real.log T)) (by positivity)).trans' (mul_one _).symm.le).trans_eq (by ring)
  have hT_pow_bd : (T : ℝ) ^ (6 * C₁ + 8) ≤ (64 * C₁ ^ 2) ^ (6 * C₁ + 8) :=
    Real.rpow_le_rpow hT_pos.le hT_lt.le (by positivity)
  have hT_comb : (T : ℝ) * (T : ℝ) ^ (6 * C₁ + 3) * (T : ℝ) ^ 4 = (T : ℝ) ^ (6 * C₁ + 8) := by
    rw [show (T : ℝ) * (T : ℝ) ^ (6 * C₁ + 3) * (T : ℝ) ^ 4 =
      (T : ℝ) ^ (1 : ℝ) * (T : ℝ) ^ (6 * C₁ + 3) * (T : ℝ) ^ (4 : ℝ) by norm_num,
      ← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]; congr 1; ring
  have hpart1 : ((Finset.Icc 2 T).card : ℝ) *
        ((1280 + 20 * C_clip ^ 2) * (d : ℝ) ^ 3 * Real.log T ^ 3 * (T : ℝ) ^ (6 * C₁ + 3)) ≤
      128 * (1280 + 20 * C_clip ^ 2) * (64 * C₁ ^ 2) ^ (6 * C₁ + 8) * A ^ 2 := by
    calc ((Finset.Icc 2 T).card : ℝ) *
          ((1280 + 20 * C_clip ^ 2) * (d : ℝ) ^ 3 * Real.log T ^ 3 * (T : ℝ) ^ (6 * C₁ + 3))
        ≤ (1280 + 20 * C_clip ^ 2) * ((T : ℝ) * (T : ℝ) ^ (6 * C₁ + 3) * (T : ℝ) ^ 4) *
            ((d : ℝ) ^ 3 * Real.log T ^ 3 / (T : ℝ) ^ 4) :=
          (mul_le_mul_of_nonneg_right hIcc_card (by positivity)).trans_eq
            (by field_simp [hT_pos.ne'])
      _ ≤ (1280 + 20 * C_clip ^ 2) * (64 * C₁ ^ 2) ^ (6 * C₁ + 8) *
            ((d : ℝ) ^ 5 * (128 * Real.log T ^ 10) / (T : ℝ) ^ 4) := by rw [hT_comb]; gcongr
      _ = 128 * (1280 + 20 * C_clip ^ 2) * (64 * C₁ ^ 2) ^ (6 * C₁ + 8) * A ^ 2 := by
          rw [hA_sq]; ring
  have hpart2 : 10 * C₁ * (Real.log T / (T : ℝ)) * ∑ t ∈ Finset.Icc 2 T, (ε t) ^ 2 ≤
      10 * C₁ * E ^ 2 :=
    (mul_le_mul_of_nonneg_left (sum_Icc_two_score_coarse_le (by omega) ε ε_score hε_sum)
      (by positivity)).trans_eq (by rw [hE_sq]; field_simp [hT_pos.ne'])
  rw [hsum_term]
  set B : ℝ := (d : ℝ) ^ ((3 : ℝ) / 2) * Real.log T ^ 3 / (T : ℝ) * E
  have hnn1 : 0 ≤ 10 * C₁ * A ^ 2 +
      (128 * (1280 + 20 * C_clip ^ 2) * (64 * C₁ ^ 2) ^ (6 * C₁ + 8) + 10 * C₁) * B ^ 2 +
      (128 * (1280 + 20 * C_clip ^ 2) * (64 * C₁ ^ 2) ^ (6 * C₁ + 8)) * E ^ 2 := by positivity
  dsimp only [M_band]; linarith only [hpart1, hpart2, hnn1]

/-- **Theorem `thm:main` (parametric schedule KL and TV, `results.tex:86-95`, `eq:TV-main`)**:
for any fixed schedule constants `C_0 ≥ C_R + 20`, `C_1 ≥ 8 C_0 + 8` and large enough clipping
threshold `C_clip ≥ C_clip₀`, for all dimensions `d` and step counts `T ≥ 2` with well-posed
learning-rate schedule `C_1 \log T / T ≤ 1 / 2` satisfying `MomentAssumption P₀ T C_R` and
`ScoreAssumption P₀ T C₀ C₁ s ε ε_score`, the total variation distance `TV(p_{X_1}, p_{Y_1})` and
square-root KL divergence `√(KL(p_{X_1} ‖ p_{Y_1}))` satisfy
`TV(p_{X_1}, p_{Y_1}) ≤ √(KL(p_{X_1} ‖ p_{Y_1})) ≤
  C (d^{5/2} log^5 T / T^2 + (1 + d^{3/2} log^3 T / T) ε_score √(log T))`. -/
theorem theorem_main_of_schedule {C_R C₀ C₁ : ℝ} (hCR_nn : 0 ≤ C_R)
    (hCR : C_R + 20 ≤ C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁) :
    ∃ C_clip₀ > 0, ∀ C_clip : ℝ, C_clip₀ ≤ C_clip →
      ∃ C > 0, ∀ {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
        [IsProbabilityMeasure P₀]
        {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
        {ε : ℕ → ℝ} {ε_score : ℝ},
        2 ≤ T →
        C₁ * Real.log T / T ≤ 1 / 2 →
        MomentAssumption P₀ T C_R →
        ScoreAssumption P₀ T C₀ C₁ s ε ε_score →
        InformationTheory.klDiv (forwardLaw P₀ (alpha T C₀ C₁) 1)
            (samplerLaw T C₀ C₁ C_clip s 1) ≠ ∞ ∧
        probTvDist (forwardLaw P₀ (alpha T C₀ C₁) 1) (samplerLaw T C₀ C₁ C_clip s 1) ≤
          √((InformationTheory.klDiv (forwardLaw P₀ (alpha T C₀ C₁) 1)
              (samplerLaw T C₀ C₁ C_clip s 1)).toReal) ∧
        √((InformationTheory.klDiv (forwardLaw P₀ (alpha T C₀ C₁) 1)
            (samplerLaw T C₀ C₁ C_clip s 1)).toReal) ≤
          C * ((d : ℝ) ^ ((5 : ℝ) / 2) * Real.log T ^ 5 / (T : ℝ) ^ 2 +
            (1 + (d : ℝ) ^ ((3 : ℝ) / 2) * Real.log T ^ 3 / (T : ℝ)) * ε_score *
              √(Real.log T)) := by
  obtain ⟨C_clip₀, hC_clip₀, c_small, hc_small, K_step, _, hstep⟩ :=
    cond_klDiv_step_fine_and_coarse hCR_nn hCR hC₁
  have hC₀_pos : 0 < C₀ := by linarith
  have hC₁_pos : 0 < C₁ := by linarith
  refine ⟨C_clip₀, hC_clip₀, fun C_clip hC_clip ↦ ?_⟩
  obtain ⟨M_band, _, hband⟩ := klDiv_steps_sum_le_band hCR_nn hCR hC₁
    (lt_of_lt_of_le hC_clip₀ hC_clip)
  set c_thresh : ℝ := c_small / C₁
  have hc_thresh_pos : 0 < c_thresh := div_pos hc_small hC₁_pos
  set M_step : ℝ := max (2 * K_step * (1 + C_clip ^ 2) * (1 + c_thresh⁻¹ ^ 2)) M_band
  set M_kl : ℝ := 1024 + M_step
  have hM_kl_pos : 0 < M_kl := by dsimp only [M_kl, M_step]; positivity
  set C : ℝ := √M_kl
  have hC_pos : 0 < C := Real.sqrt_pos.mpr hM_kl_pos
  refine ⟨C, hC_pos, fun {d T} P₀ _ {s ε ε_score} hT hStep2 hMom hScore ↦ ?_⟩
  have hsc := (scoreAssumption_iff P₀ T C₀ C₁ s ε ε_score).mp hScore
  have hs_meas : ∀ k, 1 ≤ k → k ≤ T → Measurable (s k) := fun k hk1 hk2 ↦ (hsc.1 k hk1 hk2).1
  have hε_score_nn : 0 ≤ ε_score := hsc.2.1
  have hε_sum := hsc.2.2.2
  have hlog_ge : 1 / 2 ≤ Real.log T := log_ge_half hT
  have hlog_pos : 0 < Real.log T := by linarith
  have hT_pos : (0 : ℝ) < T := by positivity
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : IsProbabilityMeasure (samplerLaw T C₀ C₁ C_clip s 1) :=
      isProbabilityMeasure_samplerLaw T C₀ C₁ C_clip hs_meas le_rfl
    rw [probLaw_eq_on_subsingleton (forwardLaw P₀ (alpha T C₀ C₁) 1)
      (samplerLaw T C₀ C₁ C_clip s 1), InformationTheory.klDiv_self, ENNReal.toReal_zero,
      Real.sqrt_zero, probTvDist_self]
    exact ⟨ENNReal.zero_ne_top, le_rfl, mul_nonneg hC_pos.le (by positivity)⟩
  · set u : ℝ := (d : ℝ) * Real.log T ^ 2 / (T : ℝ)
    set A : ℝ := (d : ℝ) ^ ((5 : ℝ) / 2) * Real.log T ^ 5 / (T : ℝ) ^ 2
    set B : ℝ := (d : ℝ) ^ ((3 : ℝ) / 2) * Real.log T ^ 3 / (T : ℝ) * (ε_score * √(Real.log T))
    set E : ℝ := ε_score * √(Real.log T)
    have hA_nn : 0 ≤ A := by dsimp only [A]; positivity
    have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
    have hE_nn : 0 ≤ E := by dsimp only [E]; positivity
    have hd5_sq : ((d : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 = (d : ℝ) ^ 5 := by
      rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (Nat.cast_nonneg d)]; norm_num
    have hd3_sq : ((d : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (d : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (Nat.cast_nonneg d)]; norm_num
    have hA_sq : A ^ 2 = (T : ℝ) * u ^ 5 := by
      dsimp only [A, u]; rw [div_pow, mul_pow, hd5_sq, ← pow_mul, ← pow_mul]
      field_simp [hT_pos.ne']; ring
    have hB_sq : B ^ 2 = (T : ℝ) * u ^ 3 * Real.log T * ε_score ^ 2 := by
      dsimp only [B, u]; rw [mul_pow, mul_pow, div_pow, mul_pow, hd3_sq, ← pow_mul,
        Real.sq_sqrt hlog_pos.le]; field_simp [hT_pos.ne']; ring
    have hE_sq : E ^ 2 = Real.log T * ε_score ^ 2 := by
      dsimp only [E]; rw [mul_pow, Real.sq_sqrt hlog_pos.le]; ring
    have hTop : InformationTheory.klDiv (forwardLaw P₀ (alpha T C₀ C₁) T)
          (stdGaussian (EuclideanSpace ℝ (Fin d))) ≤ ENNReal.ofReal (1024 * A ^ 2) := by
      rw [← show (d : ℝ) ^ 5 * Real.log T ^ 10 / (T : ℝ) ^ 4 = A ^ 2 by
        rw [hA_sq]; dsimp only [u]; rw [div_pow, mul_pow, ← pow_mul]; field_simp [hT_pos.ne']]
      exact klDiv_forwardLaw_top_le_main P₀ hd hT hCR_nn hCR hC₁ hStep2 hMom
    have hIcc_card : ((Finset.Icc 2 T).card : ℝ) ≤ T := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : T + 1 - 2 ≤ T)
    have hSum_steps : ∑ t ∈ Finset.Icc 2 T, ∫⁻ x, InformationTheory.klDiv
          (auxStepKernel P₀ T C₀ C₁ t x) (samplerStepKernel T C₀ C₁ C_clip s t x)
          ∂(forwardLaw P₀ (alpha T C₀ C₁) t) ≤
        ENNReal.ofReal (M_step * (A ^ 2 + B ^ 2 + E ^ 2)) := by
      by_cases hStep4 : C₁ * Real.log T / T ≤ 1 / 4
      · refine le_trans ?_ (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
        have hcoef1 : (1 : ℝ) ≤ 1 + c_thresh⁻¹ ^ 2 := by linarith [sq_nonneg c_thresh⁻¹]
        by_cases hSmall : u ≤ c_thresh
        · have hC₁_u : C₁ * (d : ℝ) * Real.log T ^ 2 / T ≤ c_small :=
            (show C₁ * (d : ℝ) * Real.log T ^ 2 / T = C₁ * u by dsimp only [u]; ring) ▸
              (mul_le_mul_of_nonneg_left hSmall hC₁_pos.le).trans_eq (mul_div_cancel₀ _ hC₁_pos.ne')
          let f : ℕ → ℝ := fun t ↦ K_step * (1 + C_clip ^ 2) *
            (u ^ 5 + u ^ 3 * ((ε t) ^ 2 * Real.log T) +
              (Real.log T / T) * ((ε (t - 1)) ^ 2 + (ε t) ^ 2))
          refine (Finset.sum_le_sum (g := fun t ↦ ENNReal.ofReal (f t)) fun t ht ↦ ?_).trans ?_
          · have hm := Finset.mem_Icc.mp ht
            exact (hstep C_clip hC_clip P₀ hd hT hm.1 hm.2 hStep4 hMom hScore).1 hC₁_u
          rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by dsimp only [f]; positivity]
          refine ENNReal.ofReal_le_ofReal ?_
          have hsum_f : ∑ t ∈ Finset.Icc 2 T, f t = K_step * (1 + C_clip ^ 2) *
              (((Finset.Icc 2 T).card : ℝ) * u ^ 5 +
                u ^ 3 * Real.log T * ∑ t ∈ Finset.Icc 2 T, (ε t) ^ 2 +
                (Real.log T / T) * ∑ t ∈ Finset.Icc 2 T, ((ε (t - 1)) ^ 2 + (ε t) ^ 2)) := by
            dsimp only [f]; rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
              Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul,
              ← Finset.mul_sum]; ring
          have h_u5 : ((Finset.Icc 2 T).card : ℝ) * u ^ 5 ≤ A ^ 2 := by
            rw [hA_sq]; exact mul_le_mul_of_nonneg_right hIcc_card (by positivity)
          have h_u3 : u ^ 3 * Real.log T * ∑ t ∈ Finset.Icc 2 T, (ε t) ^ 2 ≤ B ^ 2 :=
            (mul_le_mul_of_nonneg_left (sum_Icc_two_score_coarse_le (by omega) ε ε_score hε_sum)
              (by positivity)).trans_eq (by rw [hB_sq]; ring)
          have h_sq : (Real.log T / T) * ∑ t ∈ Finset.Icc 2 T, ((ε (t - 1)) ^ 2 + (ε t) ^ 2) ≤
              2 * E ^ 2 :=
            (mul_le_mul_of_nonneg_left (sum_Icc_two_score_sq_le ε ε_score hε_sum)
              (by positivity)).trans_eq (by rw [hE_sq]; field_simp [hT_pos.ne'])
          have h_core : ((Finset.Icc 2 T).card : ℝ) * u ^ 5 +
                u ^ 3 * Real.log T * ∑ t ∈ Finset.Icc 2 T, (ε t) ^ 2 +
                (Real.log T / T) * ∑ t ∈ Finset.Icc 2 T, ((ε (t - 1)) ^ 2 + (ε t) ^ 2) ≤
              2 * (1 + c_thresh⁻¹ ^ 2) * (A ^ 2 + B ^ 2 + E ^ 2) := by
            have h1 : A ^ 2 + B ^ 2 + 2 * E ^ 2 ≤ 2 * (A ^ 2 + B ^ 2 + E ^ 2) := by
              linarith only [sq_nonneg A, sq_nonneg B, sq_nonneg E]
            have h2 := mul_le_mul_of_nonneg_right (by linarith only [hcoef1] :
              (2 : ℝ) ≤ 2 * (1 + c_thresh⁻¹ ^ 2)) (by positivity : 0 ≤ A ^ 2 + B ^ 2 + E ^ 2)
            linarith only [h_u5, h_u3, h_sq, h1, h2]
          rw [hsum_f]
          exact (mul_le_mul_of_nonneg_left h_core (by positivity)).trans_eq (by ring)
        · have hLarge : c_thresh < u := lt_of_not_ge hSmall
          let g : ℕ → ℝ := fun t ↦ K_step * (1 + C_clip ^ 2) *
            ((d : ℝ) ^ 3 * Real.log T ^ 6 / (T : ℝ) ^ 3 + (Real.log T / (T : ℝ)) * (ε t) ^ 2)
          refine (Finset.sum_le_sum (g := fun t ↦ ENNReal.ofReal (g t)) fun t ht ↦ ?_).trans ?_
          · have hm := Finset.mem_Icc.mp ht
            exact (hstep C_clip hC_clip P₀ hd hT hm.1 hm.2 hStep4 hMom hScore).2
          rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by dsimp only [g]; positivity]
          refine ENNReal.ofReal_le_ofReal ?_
          have hsum_g : ∑ t ∈ Finset.Icc 2 T, g t = K_step * (1 + C_clip ^ 2) *
              (((Finset.Icc 2 T).card : ℝ) * u ^ 3 +
                (Real.log T / T) * ∑ t ∈ Finset.Icc 2 T, (ε t) ^ 2) := by
            dsimp only [g]; simp_rw [show (d : ℝ) ^ 3 * Real.log T ^ 6 / (T : ℝ) ^ 3 = u ^ 3 by
              dsimp only [u]; ring, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
              nsmul_eq_mul, ← Finset.mul_sum]
          have h_one_le : (1 : ℝ) ≤ c_thresh⁻¹ ^ 2 * u ^ 2 := by
            have h1 : 1 ≤ c_thresh⁻¹ * u := by
              rw [inv_mul_eq_div, le_div_iff₀ hc_thresh_pos]; linarith only [hLarge]
            exact (one_le_pow₀ (n := 2) h1).trans_eq (by ring)
          have h_u3 : ((Finset.Icc 2 T).card : ℝ) * u ^ 3 ≤ c_thresh⁻¹ ^ 2 * A ^ 2 := by
            calc ((Finset.Icc 2 T).card : ℝ) * u ^ 3 ≤ T * u ^ 3 :=
                  mul_le_mul_of_nonneg_right hIcc_card (by positivity)
              _ ≤ (T * u ^ 3) * (c_thresh⁻¹ ^ 2 * u ^ 2) :=
                  (mul_le_mul_of_nonneg_left h_one_le (by positivity)).trans' (mul_one _).symm.le
              _ = c_thresh⁻¹ ^ 2 * A ^ 2 := by rw [hA_sq]; ring
          have h_sq : (Real.log T / T) * ∑ t ∈ Finset.Icc 2 T, (ε t) ^ 2 ≤ E ^ 2 :=
            (mul_le_mul_of_nonneg_left (sum_Icc_two_score_coarse_le (by omega) ε ε_score hε_sum)
              (by positivity)).trans_eq (by rw [hE_sq]; field_simp [hT_pos.ne'])
          have h_core : ((Finset.Icc 2 T).card : ℝ) * u ^ 3 +
                (Real.log T / T) * ∑ t ∈ Finset.Icc 2 T, (ε t) ^ 2 ≤
              2 * (1 + c_thresh⁻¹ ^ 2) * (A ^ 2 + B ^ 2 + E ^ 2) := by
            have hnn1 : 0 ≤ A ^ 2 + (1 + c_thresh⁻¹ ^ 2) * B ^ 2 + c_thresh⁻¹ ^ 2 * E ^ 2 := by
              positivity
            have hnn2 : 0 ≤ (1 + c_thresh⁻¹ ^ 2) * (A ^ 2 + B ^ 2 + E ^ 2) := by positivity
            linarith only [h_u3, h_sq, hnn1, hnn2]
          rw [hsum_g]
          exact (mul_le_mul_of_nonneg_left h_core (by positivity)).trans_eq (by ring)
      · exact (hband P₀ hd hT (lt_of_not_ge hStep4) hStep2 hScore).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    have hkl_le : InformationTheory.klDiv (forwardLaw P₀ (alpha T C₀ C₁) 1)
          (samplerLaw T C₀ C₁ C_clip s 1) ≤
        ENNReal.ofReal (M_kl * (A ^ 2 + B ^ 2 + E ^ 2)) := by
      refine (klDiv_forwardLaw_one_samplerLaw_one_le P₀ hT hC₀_pos hC₁ hStep2 hs_meas).trans
        ((add_le_add hTop hSum_steps).trans ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by
        dsimp only [M_kl]; linarith only [sq_nonneg B, sq_nonneg E])
    obtain ⟨hfin, hhalf, hsqrt⟩ :=
      kl_toReal_sqrt_le _ M_kl A B E hM_kl_pos hA_nn hB_nn hE_nn hkl_le
    rw [show A + B + E = (d : ℝ) ^ ((5 : ℝ) / 2) * Real.log T ^ 5 / (T : ℝ) ^ 2 +
        (1 + (d : ℝ) ^ ((3 : ℝ) / 2) * Real.log T ^ 3 / (T : ℝ)) * ε_score * √(Real.log T)
      by dsimp only [A, B, E]; ring] at hsqrt
    exact ⟨hfin, (probTvDist_forwardLaw_one_samplerLaw_one_le_sqrt_half_klDiv P₀ hs_meas hfin).trans
      (Real.sqrt_le_sqrt hhalf), hsqrt⟩

/-- **Theorem `thm:main` (unconditional TV version, `results.tex:86-95`, `eq:TV-main`)**:
for any fixed schedule constants `C_0 ≥ C_R + 20`, `C_1 ≥ 8 C_0 + 8` and large enough clipping
threshold `C_clip ≥ C_clip₀`, for all dimensions `d` and step counts `T ≥ 2` (without requiring
`C_1 \log T / T ≤ 1 / 2`), `TV(p_{X_1}, p_{Y_1})` satisfies the convergence bound
`C (d^{5/2} log^5 T / T^2 + (1 + d^{3/2} log^3 T / T) ε_score √(log T))` of `thm:main`. -/
theorem theorem_main_tv {C_R C₀ C₁ : ℝ} (hCR_nn : 0 ≤ C_R)
    (hCR : C_R + 20 ≤ C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁) :
    ∃ C_clip₀ > 0, ∀ C_clip : ℝ, C_clip₀ ≤ C_clip →
      ∃ C > 0, ∀ {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
        [IsProbabilityMeasure P₀]
        {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
        {ε : ℕ → ℝ} {ε_score : ℝ},
        2 ≤ T →
        MomentAssumption P₀ T C_R →
        ScoreAssumption P₀ T C₀ C₁ s ε ε_score →
        probTvDist (forwardLaw P₀ (alpha T C₀ C₁) 1) (samplerLaw T C₀ C₁ C_clip s 1) ≤
          C * ((d : ℝ) ^ ((5 : ℝ) / 2) * Real.log T ^ 5 / (T : ℝ) ^ 2 +
            (1 + (d : ℝ) ^ ((3 : ℝ) / 2) * Real.log T ^ 3 / (T : ℝ)) * ε_score *
              √(Real.log T)) := by
  obtain ⟨C_clip₀, hC_clip₀, hkl⟩ := theorem_main_of_schedule hCR_nn hCR hC₁
  have hC₁_pos : 0 < C₁ := by linarith
  refine ⟨C_clip₀, hC_clip₀, fun C_clip hC_clip ↦ ?_⟩
  obtain ⟨C_kl, _, hkl_bd⟩ := hkl C_clip hC_clip
  refine ⟨max C_kl (128 * C₁ ^ 2), by positivity, fun {d T} P₀ _ {s ε ε_score} hT hMom hScore ↦ ?_⟩
  have hsc := (scoreAssumption_iff P₀ T C₀ C₁ s ε ε_score).mp hScore
  have hs_meas : ∀ k, 1 ≤ k → k ≤ T → Measurable (s k) := fun k hk1 hk2 ↦ (hsc.1 k hk1 hk2).1
  have hε_score_nn : 0 ≤ ε_score := hsc.2.1
  have hlog_ge : 1 / 2 ≤ Real.log T := log_ge_half hT
  set rhs : ℝ := (d : ℝ) ^ ((5 : ℝ) / 2) * Real.log T ^ 5 / (T : ℝ) ^ 2 +
    (1 + (d : ℝ) ^ ((3 : ℝ) / 2) * Real.log T ^ 3 / (T : ℝ)) * ε_score * √(Real.log T)
  have hrhs_nn : 0 ≤ rhs := by dsimp only [rhs]; positivity
  by_cases hStep2 : C₁ * Real.log T / T ≤ 1 / 2
  · obtain ⟨_, hPinsker, hSqrt⟩ := hkl_bd P₀ hT hStep2 hMom hScore
    exact (hPinsker.trans hSqrt).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hrhs_nn)
  · have : IsProbabilityMeasure (samplerLaw T C₀ C₁ C_clip s 1) :=
      isProbabilityMeasure_samplerLaw T C₀ C₁ C_clip hs_meas le_rfl
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [probLaw_eq_on_subsingleton (forwardLaw P₀ (alpha T C₀ C₁) 1)
        (samplerLaw T C₀ C₁ C_clip s 1), probTvDist_self]; positivity
    · have hgt : 1 / 4 < C₁ * (Real.log T / T) := by
        have h1 := lt_of_not_ge hStep2; rw [mul_div_assoc] at h1; linarith
      have hlog_div : 1 / (4 * C₁) ≤ Real.log T / T :=
        ((div_le_div_of_nonneg_right hgt.le hC₁_pos.le).trans_eq' (by ring)).trans_eq
          (by field_simp [hC₁_pos.ne'])
      have hd_pow : (1 : ℝ) ≤ (d : ℝ) ^ ((5 : ℝ) / 2) :=
        Real.one_le_rpow (by exact_mod_cast hd) (by norm_num)
      have hlog3 : (1 / 8 : ℝ) ≤ Real.log T ^ 3 := by nlinarith [sq_nonneg (Real.log T)]
      have hsq : (1 / (4 * C₁)) ^ 2 ≤ (Real.log T / T) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlog_div 2
      have h1 : 1 / (128 * C₁ ^ 2) ≤ (d : ℝ) ^ ((5 : ℝ) / 2) * Real.log T ^ 5 / (T : ℝ) ^ 2 :=
        ((by gcongr : 1 * (1 / 8 : ℝ) * (1 / (4 * C₁)) ^ 2 ≤
          (d : ℝ) ^ ((5 : ℝ) / 2) * Real.log T ^ 3 * (Real.log T / T) ^ 2).trans_eq
          (by ring)).trans_eq' (by ring)
      have hrhs_lb : 1 / (128 * C₁ ^ 2) ≤ rhs := by
        dsimp only [rhs]; linarith [show 0 ≤ (1 + (d : ℝ) ^ ((3 : ℝ) / 2) * Real.log T ^ 3 /
          (T : ℝ)) * ε_score * √(Real.log T) by positivity]
      exact (probTvDist_le_one _ _).trans <| (le_of_eq (by field_simp [hC₁_pos.ne'] :
        (1 : ℝ) = (128 * C₁ ^ 2) * (1 / (128 * C₁ ^ 2)))).trans <|
        mul_le_mul (le_max_right _ _) hrhs_lb (by positivity) (by positivity)

/-- **Theorem `thm:main` (`results.tex:86-95`, `eq:TV-main`)**:
for any moment growth exponent `C_R ≥ 0`, there exist schedule constants `C_0, C_1 > 0`
satisfying `C_R + 20 ≤ C_0`, `8 C_0 + 8 ≤ C_1`, and `1 - α_1 ≤ T^{-C_1 / 4}` whenever
`C_1 \log T / T ≤ 1 / 2`, a clipping threshold `C_clip > 0`, and a universal constant `C > 0`
such that for every dimension `d`, step count `T ≥ 2`, data distribution `P₀`, and score
estimator `s` satisfying `MomentAssumption P₀ T C_R` and `ScoreAssumption P₀ T C₀ C₁ s ε ε_score`,
the total variation distance `TV(p_{X_1}, p_{Y_1})` satisfies
`TV(p_{X_1}, p_{Y_1}) ≤ C (d^{5/2} log^5 T / T^2 + (1 + d^{3/2} log^3 T / T) ε_score √(log T))`,
and whenever `C_1 \log T / T ≤ 1 / 2` (so the learning-rate schedule is well-posed), the KL
divergence is finite and `√(KL)` satisfies the same bound. -/
theorem theorem_main {C_R : ℝ} (hCR_nn : 0 ≤ C_R) :
    ∃ C₀ > 0, ∃ C₁ > 0, ∃ C_clip > 0, ∃ C > 0,
      C_R + 20 ≤ C₀ ∧ 8 * C₀ + 8 ≤ C₁ ∧
      (∀ T : ℕ, 2 ≤ T → C₁ * Real.log T / T ≤ 1 / 2 →
        1 - alpha T C₀ C₁ 1 ≤ (T : ℝ) ^ (-C₁ / 4)) ∧
      ∀ {d T : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
        [IsProbabilityMeasure P₀]
        {s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
        {ε : ℕ → ℝ} {ε_score : ℝ},
        2 ≤ T →
        MomentAssumption P₀ T C_R →
        ScoreAssumption P₀ T C₀ C₁ s ε ε_score →
        probTvDist (forwardLaw P₀ (alpha T C₀ C₁) 1) (samplerLaw T C₀ C₁ C_clip s 1) ≤
          C * ((d : ℝ) ^ ((5 : ℝ) / 2) * Real.log T ^ 5 / (T : ℝ) ^ 2 +
            (1 + (d : ℝ) ^ ((3 : ℝ) / 2) * Real.log T ^ 3 / (T : ℝ)) * ε_score *
              √(Real.log T)) ∧
        (C₁ * Real.log T / T ≤ 1 / 2 →
          InformationTheory.klDiv (forwardLaw P₀ (alpha T C₀ C₁) 1)
              (samplerLaw T C₀ C₁ C_clip s 1) ≠ ∞ ∧
          probTvDist (forwardLaw P₀ (alpha T C₀ C₁) 1) (samplerLaw T C₀ C₁ C_clip s 1) ≤
            √((InformationTheory.klDiv (forwardLaw P₀ (alpha T C₀ C₁) 1)
                (samplerLaw T C₀ C₁ C_clip s 1)).toReal) ∧
          √((InformationTheory.klDiv (forwardLaw P₀ (alpha T C₀ C₁) 1)
              (samplerLaw T C₀ C₁ C_clip s 1)).toReal) ≤
            C * ((d : ℝ) ^ ((5 : ℝ) / 2) * Real.log T ^ 5 / (T : ℝ) ^ 2 +
              (1 + (d : ℝ) ^ ((3 : ℝ) / 2) * Real.log T ^ 3 / (T : ℝ)) * ε_score *
                √(Real.log T))) := by
  set C₀ : ℝ := C_R + 20
  set C₁ : ℝ := 8 * C₀ + 8
  have hC₀_pos : 0 < C₀ := by dsimp only [C₀]; linarith
  have hC₁_pos : 0 < C₁ := by dsimp only [C₁]; linarith
  obtain ⟨C_clip_kl, hC_clip_kl, hkl_all⟩ := theorem_main_of_schedule hCR_nn le_rfl le_rfl
  obtain ⟨C_clip_tv, _, htv_all⟩ := theorem_main_tv hCR_nn le_rfl le_rfl
  set C_clip : ℝ := max C_clip_kl C_clip_tv
  obtain ⟨C_kl, hC_kl_pos, hkl⟩ := hkl_all C_clip (le_max_left _ _)
  obtain ⟨C_tv, _, htv⟩ := htv_all C_clip (le_max_right _ _)
  refine ⟨C₀, hC₀_pos, C₁, hC₁_pos, C_clip, lt_of_lt_of_le hC_clip_kl (le_max_left _ _),
    max C_kl C_tv, lt_of_lt_of_le hC_kl_pos (le_max_left _ _), le_rfl, le_rfl,
    fun T hT hStep2 ↦ (lemma_step_size hT hC₀_pos le_rfl hStep2).2,
    fun {d T} P₀ _ {s ε ε_score} hT hMom hScore ↦ ?_⟩
  have hε_nn : 0 ≤ ε_score := ((scoreAssumption_iff P₀ T C₀ C₁ s ε ε_score).mp hScore).2.1
  have hrhs_nn : 0 ≤ (d : ℝ) ^ ((5 : ℝ) / 2) * Real.log T ^ 5 / (T : ℝ) ^ 2 +
      (1 + (d : ℝ) ^ ((3 : ℝ) / 2) * Real.log T ^ 3 / (T : ℝ)) * ε_score * √(Real.log T) :=
    by positivity
  exact ⟨(htv P₀ hT hMom hScore).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hrhs_nn),
    fun hStep2 ↦ let ⟨hfin, hPin, hSq⟩ := hkl P₀ hT hStep2 hMom hScore
      ⟨hfin, hPin, hSq.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hrhs_nn)⟩⟩

private lemma map_smul_stdGaussian (d : ℕ) (c : ℝ) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun x ↦ c • x) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        ((c ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rw [← multivariateGaussian_zero_one]
  simpa only [smul_zero, zero_add] using TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin d)) Matrix.PosSemidef.one 0 c

private lemma tildeLaw_smul_stdGaussian (d : ℕ) (c : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    tildeLaw ((stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun x ↦ c • x)) τ =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        (((1 - τ) * c ^ 2 + τ) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  let E := EuclideanSpace ℝ (Fin d)
  have h1τ : 0 ≤ 1 - τ := sub_nonneg.mpr hτ.2.le
  have hmap : ((stdGaussian E).map (fun x ↦ c • x)).map (fun x ↦ √(1 - τ) • x) =
      multivariateGaussian (0 : E) (((1 - τ) * c ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    simpa only [Function.comp_def, smul_smul, mul_pow, Real.sq_sqrt h1τ] using
      map_smul_stdGaussian d (√(1 - τ) * c)
  rw [tildeLaw_def, hmap, TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian 0 0
    (Matrix.PosSemidef.one.smul (mul_nonneg h1τ (sq_nonneg c)))
    (Matrix.PosSemidef.one.smul hτ.1.le), add_zero, ← add_smul]

private lemma tildeScore_smul_stdGaussian (d : ℕ) (c : ℝ) {τ : ℝ}
    (hτ : τ ∈ Set.Ioo 0 1) (x : EuclideanSpace ℝ (Fin d)) :
    tildeScore ((stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z ↦ c • z)) τ x =
      -(((1 - τ) * c ^ 2 + τ)⁻¹) • x := by
  let E := EuclideanSpace ℝ (Fin d)
  let P₀ : Measure E := (stdGaussian E).map (fun z ↦ c • z)
  have : IsProbabilityMeasure P₀ :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  set v : ℝ := (1 - τ) * c ^ 2 + τ
  have hv : 0 < v :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hτ.2.le) (sq_nonneg c)) hτ.1
  let S : Matrix (Fin d) (Fin d) ℝ := v • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hS : S.PosDef := Matrix.PosDef.one.smul hv
  have hS_det_pos : 0 < S.det := hS.det_pos
  have hwith : volume.withDensity (fun y ↦ ENNReal.ofReal (tildeDensity P₀ τ y)) =
      volume.withDensity (fun y : E ↦
        ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal 0 S y)) := by
    rw [← tildeLaw_eq_withDensity P₀ hτ, tildeLaw_smul_stdGaussian d c hτ,
      TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0,
      TauCeti.Probability.multivariateGaussianPDF_def]
  have hdens_eq := continuous_eq_of_withDensity_ofReal_eq
    (contDiff_tildeDensity P₀ hτ).continuous
    (by rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; fun_prop)
    (fun y ↦ (tildeDensity_pos P₀ hτ y).le)
    (fun y ↦ by rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; positivity) hwith
  have hS_inv : Matrix.toEuclideanLin S⁻¹ = v⁻¹ • LinearMap.id := by
    let : Invertible v := invertibleOfNonzero hv.ne'
    have hinv : S⁻¹ = v⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      dsimp only [S]
      rw [Matrix.inv_smul (1 : Matrix (Fin d) (Fin d) ℝ) v
        (by rw [Matrix.det_one]; exact isUnit_one), inv_one, invOf_eq_inv]
    rw [hinv, map_smul]; congr 1; ext y i; simp [Matrix.toEuclideanLin]
  set C_d : ℝ := (2 * π) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hC_d_pos : 0 < C_d := by dsimp only [C_d]; positivity
  have hlog_eq : (fun y : E ↦ Real.log (tildeDensity P₀ τ y)) =
      fun y ↦ Real.log C_d - ((1 / 2 : ℝ) * v⁻¹) * ‖y‖ ^ 2 := funext fun y ↦ by
    rw [congrFun hdens_eq y, TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only
    rw [sub_zero, hS_inv, LinearMap.smul_apply, LinearMap.id_apply, inner_smul_right,
      real_inner_self_eq_norm_sq, Real.log_mul hC_d_pos.ne' (Real.exp_pos _).ne',
      Real.log_exp]; ring
  have hfderiv : HasFDerivAt (fun y : E ↦ Real.log (tildeDensity P₀ τ y))
      (-(v⁻¹ • innerSL ℝ x)) x := by
    rw [hlog_eq]
    have h1 := ((hasFDerivAt_id x).norm_sq).const_mul ((1 / 2 : ℝ) * v⁻¹)
    rw [ContinuousLinearMap.comp_id] at h1
    exact (h1.const_sub (Real.log C_d)).congr_fderiv (by ext w; simp [nsmul_eq_mul]; ring)
  rw [tildeScore_def, hfderiv.fderiv, map_neg, map_smul,
    show innerSL ℝ x = (InnerProductSpace.toDual ℝ E) x from by
      ext y; rw [innerSL_apply_apply, InnerProductSpace.toDual_apply_apply],
    LinearIsometryEquiv.symm_apply_apply, neg_smul]

/-- Unconditional non-degenerate joint-hypothesis witness for `theorem_main_of_schedule`,
`theorem_main_tv`, and `theorem_main`: on dimension `d = 2` with non-atomic data distribution
`P₀ = N(0, I₂)`, step count `T = 2^14`, schedule `(C_R, C₀, C₁) = (1, 21, 176)`, and
perturbed score estimator `s t x = -x + (1/2) e₀`, all schedule, moment, and score assumptions
hold jointly with strictly positive score error `ε_score = 1/2`. -/
theorem theorem_main_nonvacuity :
    ∃ (d T : ℕ) (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (_ : IsProbabilityMeasure P₀)
      (C_R C₀ C₁ : ℝ)
      (s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (ε : ℕ → ℝ) (ε_score : ℝ),
      1 ≤ d ∧ 2 ≤ T ∧ 0 ≤ C_R ∧ C_R + 20 ≤ C₀ ∧ 8 * C₀ + 8 ≤ C₁ ∧
      C₁ * Real.log T / T ≤ 1 / 4 ∧ 0 < ε_score ∧ P₀ ≠ Measure.dirac 0 ∧
      MomentAssumption P₀ T C_R ∧ ScoreAssumption P₀ T C₀ C₁ s ε ε_score := by
  let E := EuclideanSpace ℝ (Fin 2)
  let P₀ : Measure E := stdGaussian E
  let e₀ : E := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let s : ℕ → E → E := fun _ x ↦ -x + (1 / 2 : ℝ) • e₀
  let ε : ℕ → ℝ := fun _ ↦ 1 / 2
  let T : ℕ := 2 ^ 14
  have hT : 2 ≤ T := by norm_num [T]
  have hStep4 : (176 : ℝ) * Real.log T / T ≤ 1 / 4 := by
    have hlogT : Real.log T = 14 * Real.log 2 := by
      rw [show (T : ℝ) = (2 : ℝ) ^ (14 : ℕ) by norm_num [T], Real.log_pow]; norm_num
    rw [hlogT, show (T : ℝ) = 16384 by norm_num [T]]; linarith [Real.log_two_lt_d9]
  have hStep2 : (176 : ℝ) * Real.log T / T ≤ 1 / 2 := by linarith
  have hP₀_map : P₀ = (stdGaussian E).map (fun x ↦ (1 : ℝ) • x) := by simp [P₀]
  have hMom : MomentAssumption P₀ T 1 := by
    rw [momentAssumption_iff]
    refine ⟨integrable_norm_pow_stdGaussian 2 2, ?_⟩
    have hm := moment_norm_stdGaussian_le 2 (k := 2) (by norm_num)
    norm_num at hm; linarith [show (T : ℝ) ^ (1 : ℝ) = 16384 by norm_num [T]]
  have hScore : ScoreAssumption P₀ T 21 176 s ε (1 / 2) := by
    rw [scoreAssumption_iff]
    refine ⟨fun t ht₁ ht₂ ↦ ?_, by norm_num, fun _ ↦ by norm_num, ?_⟩
    · have hτ : tau T 21 176 t ∈ Set.Ioo 0 1 :=
        ⟨tau_pos hT (by norm_num) (by norm_num) hStep2 t,
         tau_lt_one hT (by norm_num) (by norm_num) hStep2 t⟩
      have hlaw : forwardLaw P₀ (alpha T 21 176) t = P₀ := by
        rw [forwardLaw_eq_tildeLaw P₀ hT (by norm_num) (by norm_num) hStep2 ht₁ ht₂, hP₀_map,
          tildeLaw_smul_stdGaussian 2 1 hτ]; simp [multivariateGaussian_zero_one]; rfl
      have hfn : (fun x : E ↦ ‖s t x - tildeScore P₀ (tau T 21 176 t) x‖ ^ 2) =
          fun _ ↦ (1 / 2 : ℝ) ^ 2 := funext fun x ↦ by
        rw [hP₀_map, tildeScore_smul_stdGaussian 2 1 hτ x,
          show -(((1 - tau T 21 176 t) * 1 ^ 2 + tau T 21 176 t)⁻¹) • x = -x by simp,
          show s t x - (-x) = (1 / 2 : ℝ) • e₀ by dsimp only [s]; abel, norm_smul,
          Real.norm_of_nonneg (by norm_num),
          show ‖e₀‖ = 1 by rw [show e₀ = PiLp.single (2 : ENNReal) (0 : Fin 2) (1 : ℝ) from rfl,
            PiLp.norm_single]; norm_num, mul_one]
      rw [hlaw, hfn]
      exact ⟨by change Measurable (fun x : E ↦ -x + (1 / 2 : ℝ) • e₀); fun_prop,
        integrable_const _, by
          change ∫ _ : E, (1 / 2 : ℝ) ^ 2 ∂(stdGaussian E) = ε t ^ 2
          simp only [integral_const, probReal_univ, one_smul, ε]⟩
    · simp only [ε, Finset.sum_const, nsmul_eq_mul,
        show ((Finset.Icc 1 T).card : ℝ) = T by rw [Nat.card_Icc]; simp]
      field_simp [show (T : ℝ) ≠ 0 by norm_num [T]]
  have hne_dirac : P₀ ≠ Measure.dirac 0 := fun heq ↦ one_ne_zero <| by
    have hwith : P₀ = volume.withDensity fun x : E ↦
        ENNReal.ofReal ((2 * π) ^ (-(2 : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)) := by
      simpa only [Fintype.card_fin, Nat.cast_ofNat] using
        TauCeti.Probability.stdGaussian_eq_withDensity (ι := Fin 2)
    have h0 : P₀ ({0} : Set E) = 0 := by
      rw [hwith, withDensity_apply _ (measurableSet_singleton 0),
        Measure.restrict_eq_zero.mpr (measure_singleton (0 : E)), lintegral_zero_measure]
    rwa [heq, show (Measure.dirac (0 : E)) ({0} : Set E) = 1 by simp] at h0
  exact ⟨2, T, P₀, inferInstance, 1, 21, 176, s, ε, 1 / 2, by norm_num, hT, by norm_num,
    by norm_num, by norm_num, hStep4, by norm_num, hne_dirac, hMom, hScore⟩

private lemma small_T_schedule_bounds {C_R C₀ C₁ : ℝ} (hCR_nn : 0 ≤ C_R)
    (hCR : C_R + 20 ≤ C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁) :
    0 < alpha 2 C₀ C₁ 1 ∧ alphaBar 2 C₀ C₁ 2 < 1 / 4 ∧ 0 < alphaBar 2 C₀ C₁ 2 ∧
      0 < alpha 2 C₀ C₁ 2 ∧ alpha 2 C₀ C₁ 2 < 1 / 2 ∧ √(sigmaSq 2 C₀ C₁ 2) = 0 := by
  have ha₂_bar_eq : alphaBar 2 C₀ C₁ 2 = (2 : ℝ) ^ (-C₀) := by rw [alphaBar_top]; norm_num
  have ha₂_bar_pos : 0 < alphaBar 2 C₀ C₁ 2 := by rw [ha₂_bar_eq]; positivity
  have ha₂_bar_lt : alphaBar 2 C₀ C₁ 2 < 1 / 4 := by
    rw [ha₂_bar_eq]; exact (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith only [hCR_nn, hCR] : -C₀ ≤ -(20 : ℝ))).trans_lt (by norm_num)
  have ha₁_bar_eq : alphaBar 2 C₀ C₁ 1 =
      alphaBar 2 C₀ C₁ 2 * (1 + C₁ * (Real.log 2 / 2) * (1 - alphaBar 2 C₀ C₁ 2)) := by
    have h := alphaBar_step C₀ C₁ (T := 2) (t := 2) (by norm_num) (by norm_num)
    simp only [Nat.reduceSub, Nat.cast_ofNat] at h; rw [h]; ring
  have hfac_gt : 2 < 1 + C₁ * (Real.log 2 / 2) * (1 - alphaBar 2 C₀ C₁ 2) := by
    have h12 : 42 < C₁ * (Real.log 2 / 2) :=
      by nlinarith only [show 168 ≤ C₁ by linarith only [hCR_nn, hCR, hC₁], Real.log_two_gt_d9]
    nlinarith only [h12, ha₂_bar_lt]
  have ha₁_bar_pos : 0 < alphaBar 2 C₀ C₁ 1 := by
    rw [ha₁_bar_eq]; nlinarith only [ha₂_bar_pos, hfac_gt]
  have ha₂_eq : alpha 2 C₀ C₁ 2 = alphaBar 2 C₀ C₁ 2 / alphaBar 2 C₀ C₁ 1 :=
    alpha_of_two_le 2 C₀ C₁ (by norm_num)
  have ha₂_pos : 0 < alpha 2 C₀ C₁ 2 := ha₂_eq ▸ div_pos ha₂_bar_pos ha₁_bar_pos
  have ha₂_lt : alpha 2 C₀ C₁ 2 < 1 / 2 := by
    rw [ha₂_eq, ha₁_bar_eq, div_mul_eq_div_div, div_self ha₂_bar_pos.ne', one_div,
      inv_lt_comm₀ (by linarith only [hfac_gt]) (by norm_num)]
    linarith only [hfac_gt]
  have hσ₂_le : sigmaSq 2 C₀ C₁ 2 ≤ 0 := by
    rw [sigmaSq_def]
    have h3 : 0 < 3 - 2 * alpha 2 C₀ C₁ 2 := by linarith only [ha₂_lt]
    rw [show alpha 2 C₀ C₁ 2 - (3 - 2 * alpha 2 C₀ C₁ 2)⁻¹ =
        (1 - alpha 2 C₀ C₁ 2) * (2 * alpha 2 C₀ C₁ 2 - 1) / (3 - 2 * alpha 2 C₀ C₁ 2) by
      rw [eq_div_iff h3.ne', sub_mul, inv_mul_cancel₀ h3.ne']; ring]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith only [ha₂_pos, ha₂_lt]) h3.le
  exact ⟨(alpha_one 2 C₀ C₁).symm ▸ ha₁_bar_pos, ha₂_bar_lt, ha₂_bar_pos, ha₂_pos, ha₂_lt,
    Real.sqrt_eq_zero_of_nonpos hσ₂_le⟩

private lemma small_T_forwardLaw (C₀ C₁ : ℝ)
    (ha₁_pos : 0 < alpha 2 C₀ C₁ 1) (ha₂_pos : 0 < alpha 2 C₀ C₁ 2)
    (ha₂_lt : alpha 2 C₀ C₁ 2 < 1 / 2) :
    let P₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      (stdGaussian (EuclideanSpace ℝ (Fin 1))).map (fun x ↦ (1 / 4 : ℝ) • x)
    (∃ v₁ : ℝ, 0 < v₁ ∧ forwardLaw P₀ (alpha 2 C₀ C₁) 1 =
      multivariateGaussian 0 (v₁ • (1 : Matrix (Fin 1) (Fin 1) ℝ))) ∧
    (∃ v₂ : ℝ, 0 < v₂ ∧ forwardLaw P₀ (alpha 2 C₀ C₁) 2 =
      multivariateGaussian 0 (v₂ • (1 : Matrix (Fin 1) (Fin 1) ℝ))) := by
  intro P₀
  have hmap_mg : ∀ (v a : ℝ), 0 ≤ v → 0 < a →
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
        (v • (1 : Matrix (Fin 1) (Fin 1) ℝ))).map (fun x ↦ √a • x) =
      multivariateGaussian 0 ((a * v) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := fun v a hv ha ↦ by
    simpa only [smul_zero, zero_add, smul_smul, Real.sq_sqrt ha.le] using
      TauCeti.Probability.map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
        (Matrix.PosSemidef.one.smul hv) 0 (√a)
  have hP₀_mg : P₀ = multivariateGaussian 0 ((1 / 16 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) :=
    (map_smul_stdGaussian 1 (1 / 4)).trans (by norm_num)
  have hfwd1 : ∃ v₁ : ℝ, 0 < v₁ ∧ forwardLaw P₀ (alpha 2 C₀ C₁) 1 =
      multivariateGaussian 0 (v₁ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    rw [forwardLaw_succ, forwardLaw_zero, hP₀_mg, hmap_mg _ _ (by norm_num) ha₁_pos,
      show alpha 2 C₀ C₁ 1 * (1 / 16 : ℝ) = alpha 2 C₀ C₁ 1 / 16 by ring]
    by_cases hle : alpha 2 C₀ C₁ 1 ≤ 1
    · refine ⟨alpha 2 C₀ C₁ 1 / 16 + (1 - alpha 2 C₀ C₁ 1), by linarith only [ha₁_pos, hle], ?_⟩
      rw [TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian 0 0
        (Matrix.PosSemidef.one.smul (by positivity))
        (Matrix.PosSemidef.one.smul (by linarith only [hle])), add_zero, ← add_smul]
    · have hnot : ¬ ((1 - alpha 2 C₀ C₁ 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef :=
      fun h ↦ by
        have hd := h.diag_nonneg (i := 0)
        simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hd
        linarith only [hle, hd]
      rw [multivariateGaussian_of_not_posSemidef 0 hnot, Measure.conv_dirac]
      exact ⟨alpha 2 C₀ C₁ 1 / 16, by positivity, by simp⟩
  rcases hfwd1 with ⟨v₁, hv₁_pos, hfwd1_eq⟩
  refine ⟨⟨v₁, hv₁_pos, hfwd1_eq⟩, ⟨alpha 2 C₀ C₁ 2 * v₁ + (1 - alpha 2 C₀ C₁ 2),
    by nlinarith only [ha₂_pos, ha₂_lt, hv₁_pos], ?_⟩⟩
  rw [forwardLaw_succ, hfwd1_eq, hmap_mg v₁ _ hv₁_pos.le ha₂_pos,
    TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian 0 0
      (Matrix.PosSemidef.one.smul (mul_nonneg ha₂_pos.le hv₁_pos.le))
      (Matrix.PosSemidef.one.smul (by linarith only [ha₂_lt])), add_zero, ← add_smul]

private lemma small_T_samplerLaw_eq_zero {C₀ C₁ C_clip : ℝ} (hC_clip : 0 < C_clip)
    (ha₂_lt : alpha 2 C₀ C₁ 2 < 1 / 2) (ha₂_bar_lt : alphaBar 2 C₀ C₁ 2 < 1)
    (hsqrt_σ₂ : √(sigmaSq 2 C₀ C₁ 2) = 0)
    {s : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hs_meas : ∀ k, Measurable (s k))
    (hs2 : ∀ y : EuclideanSpace ℝ (Fin 1), s 2 y = -(1 - alpha 2 C₀ C₁ 2)⁻¹ • y) :
    0 ≤ (√(alpha 2 C₀ C₁ 2))⁻¹ * (1 - alpha 2 C₀ C₁ 2) *
      (C_clip * (1 - alpha 2 C₀ C₁ 2) *
        ((1 : ℝ) * Real.log (2 : ℕ) / (1 - alphaBar 2 C₀ C₁ 2)) ^ ((3 : ℝ) / 2)) ∧
    (samplerLaw 2 C₀ C₁ C_clip s 1) {w : EuclideanSpace ℝ (Fin 1) |
      (√(alpha 2 C₀ C₁ 2))⁻¹ * (1 - alpha 2 C₀ C₁ 2) *
        (C_clip * (1 - alpha 2 C₀ C₁ 2) *
          ((1 : ℝ) * Real.log (2 : ℕ) / (1 - alphaBar 2 C₀ C₁ 2)) ^ ((3 : ℝ) / 2)) < ‖w‖} = 0 := by
  set R_c : ℝ := C_clip * (1 - alpha 2 C₀ C₁ 2) *
    ((1 : ℝ) * Real.log (2 : ℕ) / (1 - alphaBar 2 C₀ C₁ 2)) ^ ((3 : ℝ) / 2)
  set R : ℝ := (√(alpha 2 C₀ C₁ 2))⁻¹ * (1 - alpha 2 C₀ C₁ 2) * R_c
  have h1a₂_pos : 0 < 1 - alpha 2 C₀ C₁ 2 := by linarith only [ha₂_lt]
  have hR_c_nn : 0 ≤ R_c :=
    mul_nonneg (mul_nonneg hC_clip.le h1a₂_pos.le)
      (Real.rpow_nonneg (div_nonneg (mul_nonneg zero_le_one (Real.log_nonneg (by norm_num)))
        (by linarith only [ha₂_bar_lt])) _)
  refine ⟨mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) h1a₂_pos.le) hR_c_nn, ?_⟩
  have hfinal_bd : ∀ y zMid z : EuclideanSpace ℝ (Fin 1),
      ‖samplerFinal 2 C₀ C₁ C_clip s 2 y zMid z‖ ≤ R := fun y zMid z ↦ by
    rw [samplerFinal_def]
    set c_vec := clip 2 C₀ C₁ C_clip 2
      (alpha 2 C₀ C₁ 2 ^ ((3 : ℝ) / 2) • s (2 - 1) (samplerMid 2 C₀ C₁ s 2 y zMid) -
        s 2 (y + (1 - alpha 2 C₀ C₁ 2) • zMid))
    have hc_bd : ‖c_vec‖ ≤ R_c := by
      dsimp only [c_vec]; rw [clip_def]; split_ifs with h
      · simpa only [Nat.cast_one] using h
      · simpa using hR_c_nn
    rw [show y + (1 - alpha 2 C₀ C₁ 2) • (s 2 y + c_vec) + √(sigmaSq 2 C₀ C₁ 2) • z =
        (1 - alpha 2 C₀ C₁ 2) • c_vec by
      rw [hsqrt_σ₂, zero_smul, add_zero, hs2 y, smul_add, neg_smul, smul_neg,
        smul_smul, mul_inv_cancel₀ h1a₂_pos.ne', one_smul]; abel,
      smul_smul, norm_smul,
      Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) h1a₂_pos.le)]
    exact mul_le_mul_of_nonneg_left hc_bd (by positivity)
  have hA_meas : MeasurableSet {w : EuclideanSpace ℝ (Fin 1) | R < ‖w‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hrec := samplerLaw_step_lt 2 C₀ C₁ C_clip s (t := 1) (by norm_num)
  rw [show (1 : ℕ) + 1 = 2 by norm_num, samplerLaw_top] at hrec
  have _ : IsMarkovKernel (samplerStepKernel (d := 1) 2 C₀ C₁ C_clip s 2) :=
    isMarkovKernel_samplerStepKernel 2 C₀ C₁ C_clip (hs_meas 2) (hs_meas 1)
  rw [hrec, Measure.bind_apply hA_meas (Kernel.aemeasurable _)]
  have hkern0 : ∀ y : EuclideanSpace ℝ (Fin 1),
      samplerStepKernel 2 C₀ C₁ C_clip s 2 y {w | R < ‖w‖} = 0 := fun y ↦ by
    rw [samplerStepKernel_apply 2 C₀ C₁ C_clip (hs_meas 2) (hs_meas 1) y, Measure.map_apply
      (f := fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        samplerFinal 2 C₀ C₁ C_clip s 2 y p.1 p.2)
      ((measurable_samplerFinal_uncurry 2 C₀ C₁ C_clip (hs_meas 2) (hs_meas 1)).comp
        ((measurable_const (a := y)).prodMk measurable_id)) hA_meas,
      show (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          samplerFinal 2 C₀ C₁ C_clip s 2 y p.1 p.2) ⁻¹' {w | R < ‖w‖} = ∅ from
        Set.eq_empty_of_forall_notMem fun p ↦ by simp [not_lt, hfinal_bd y p.1 p.2],
      measure_empty]
  simp [hkern0]

/-- Small-`T` KL disproof showing sharpness of the `C₁ * Real.log T / T ≤ 1 / 2` hypothesis in
`theorem_main_of_schedule` and `theorem_main`: for `d = 1`, `T = 2`, and any schedule parameters
`C_R ≥ 0`, `C₀ ≥ C_R + 20`, `C₁ ≥ 8 C₀ + 8`, `C_clip > 0`, taking `P₀` as a scaled standard
Gaussian gives `sigmaSq 2 C₀ C₁ 2 < 0` and a linear score estimator `s` satisfying
`MomentAssumption` and `ScoreAssumption` for which the backward sampler collapses into a bounded
ball, yielding `klDiv (forwardLaw P₀ α 1) (samplerLaw 2 C₀ C₁ C_clip s 1) = ∞`. -/
theorem counterexample_thm_main_kl_small_T {C_R C₀ C₁ : ℝ} (hCR_nn : 0 ≤ C_R)
    (hCR : C_R + 20 ≤ C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁) {C_clip : ℝ} (hC_clip : 0 < C_clip) :
    ∃ (P₀ : Measure (EuclideanSpace ℝ (Fin 1))), IsProbabilityMeasure P₀ ∧
      ∃ (s : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
        (ε : ℕ → ℝ) (ε_score : ℝ),
        MomentAssumption P₀ 2 C_R ∧
        ScoreAssumption P₀ 2 C₀ C₁ s ε ε_score ∧
        InformationTheory.klDiv (forwardLaw P₀ (alpha 2 C₀ C₁) 1)
            (samplerLaw 2 C₀ C₁ C_clip s 1) = ∞ ∧
        ∀ C : ℝ, 0 < C → ¬ (InformationTheory.klDiv (forwardLaw P₀ (alpha 2 C₀ C₁) 1)
            (samplerLaw 2 C₀ C₁ C_clip s 1) ≠ ∞ ∧
          √((InformationTheory.klDiv (forwardLaw P₀ (alpha 2 C₀ C₁) 1)
              (samplerLaw 2 C₀ C₁ C_clip s 1)).toReal) ≤
            C * ((1 : ℝ) ^ ((5 : ℝ) / 2) * Real.log (2 : ℕ) ^ 5 / (2 : ℝ) ^ 2 +
              (1 + (1 : ℝ) ^ ((3 : ℝ) / 2) * Real.log (2 : ℕ) ^ 3 / (2 : ℝ)) * ε_score *
                √(Real.log (2 : ℕ)))) := by
  let E := EuclideanSpace ℝ (Fin 1)
  let φ₀ : E → E := fun x ↦ (1 / 4 : ℝ) • x
  let P₀ : Measure E := (stdGaussian E).map φ₀
  have hP₀_prob : IsProbabilityMeasure P₀ :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hm_sq : Measurable (fun x : E ↦ ‖x‖ ^ 2) := by fun_prop
  have hMom : MomentAssumption P₀ 2 C_R := by
    rw [momentAssumption_iff]
    have hfn : (fun z : E ↦ ‖φ₀ z‖ ^ 2) = fun z ↦ (1 / 16 : ℝ) * ‖z‖ ^ 2 := funext fun z ↦ by
      simp only [φ₀, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), mul_pow]
      norm_num
    refine ⟨(integrable_map_measure hm_sq.aestronglyMeasurable
      (by fun_prop : Measurable φ₀).aemeasurable).mpr (by
        rw [Function.comp_def, hfn]; exact (integrable_norm_pow_stdGaussian 1 2).const_mul _), ?_⟩
    have hm := moment_norm_stdGaussian_le 1 (k := 2) (by norm_num)
    norm_num at hm
    have hint_eq : ∫ x₀ : E, ‖x₀‖ ^ 2 ∂P₀ = (1 / 16 : ℝ) * ∫ z : E, ‖z‖ ^ 2 ∂(stdGaussian E) := by
      rw [show P₀ = (stdGaussian E).map φ₀ from rfl,
        integral_map (by fun_prop : Measurable φ₀).aemeasurable hm_sq.aestronglyMeasurable,
        hfn, integral_const_mul]
    linarith only [hint_eq, hm, Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ (2 : ℕ)) hCR_nn]
  obtain ⟨ha₁_pos, ha₂_bar_lt, ha₂_bar_pos, ha₂_pos, ha₂_lt, hsqrt_σ₂⟩ :=
    small_T_schedule_bounds hCR_nn hCR hC₁
  obtain ⟨⟨v₁, hv₁_pos, hfwd1_eq⟩, ⟨v₂, hv₂_pos, hfwd2_eq⟩⟩ :=
    small_T_forwardLaw C₀ C₁ ha₁_pos ha₂_pos ha₂_lt
  let s : ℕ → E → E := fun k x ↦
    if k = 2 then -(1 - alpha 2 C₀ C₁ 2)⁻¹ • x else tildeScore P₀ (tau 2 C₀ C₁ k) x
  have hs_meas : ∀ k, Measurable (s k) := fun k ↦ by
    by_cases hk : k = 2
    · subst hk; change Measurable (fun x : E ↦ -(1 - alpha 2 C₀ C₁ 2)⁻¹ • x); fun_prop
    · simp only [s, hk, ↓reduceIte]; rw [funext fun x ↦ tildeScore_def P₀ (tau 2 C₀ C₁ k) x]
      exact (InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp (measurable_fderiv ℝ _)
  have hτ₂ : tau 2 C₀ C₁ 2 ∈ Set.Ioo 0 1 := by
    rw [tau_def]; exact ⟨by linarith only [ha₂_bar_lt], by linarith only [ha₂_bar_pos]⟩
  let v_τ₂ : ℝ := (1 - tau 2 C₀ C₁ 2) * (1 / 4 : ℝ) ^ 2 + tau 2 C₀ C₁ 2
  have hdiff2 : ∀ x : E, ‖s 2 x - tildeScore P₀ (tau 2 C₀ C₁ 2) x‖ ^ 2 =
      (v_τ₂⁻¹ - (1 - alpha 2 C₀ C₁ 2)⁻¹) ^ 2 * ‖x‖ ^ 2 := fun x ↦ by
    dsimp only [s, P₀, φ₀]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), tildeScore_smul_stdGaussian 1 (1 / 4) hτ₂ x,
      show -(1 - alpha 2 C₀ C₁ 2)⁻¹ • x - (-v_τ₂⁻¹ • x) =
        (v_τ₂⁻¹ - (1 - alpha 2 C₀ C₁ 2)⁻¹) • x by
        rw [neg_smul, neg_smul, sub_neg_eq_add, sub_smul]; abel,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hint2 : Integrable (fun x : E ↦ ‖s 2 x - tildeScore P₀ (tau 2 C₀ C₁ 2) x‖ ^ 2)
      (forwardLaw P₀ (alpha 2 C₀ C₁) 2) := by
    simp_rw [hdiff2]; refine Integrable.const_mul ?_ _
    rw [hfwd2_eq, show multivariateGaussian (0 : E) (v₂ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
        (stdGaussian E).map (fun z : E ↦ √v₂ • z) by
      simpa only [Real.sq_sqrt hv₂_pos.le] using (map_smul_stdGaussian 1 (√v₂)).symm]
    refine (integrable_map_measure hm_sq.aestronglyMeasurable
      (by fun_prop : Measurable fun z : E ↦ √v₂ • z).aemeasurable).mpr ?_
    rw [Function.comp_def, show (fun z : E ↦ ‖√v₂ • z‖ ^ 2) = fun z ↦ v₂ * ‖z‖ ^ 2 from
      funext fun z ↦ by simp only [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt hv₂_pos.le]]
    exact (integrable_norm_pow_stdGaussian 1 2).const_mul v₂
  set I₂ : ℝ := ∫ x : E, ‖s 2 x - tildeScore P₀ (tau 2 C₀ C₁ 2) x‖ ^ 2
    ∂(forwardLaw P₀ (alpha 2 C₀ C₁) 2)
  have hI₂_nn : 0 ≤ I₂ := integral_nonneg fun _ ↦ sq_nonneg _
  let ε : ℕ → ℝ := fun t ↦ if t = 2 then √I₂ else 0
  let ε_score : ℝ := √(I₂ / 2)
  have hScore : ScoreAssumption P₀ 2 C₀ C₁ s ε ε_score := by
    rw [scoreAssumption_iff]
    refine ⟨fun t ht₁ ht₂ ↦ ?_, Real.sqrt_nonneg _, fun _ ↦ by
        dsimp only [ε]; split_ifs <;> positivity, ?_⟩
    · rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl
      · have h0 : (fun x : E ↦ ‖s 1 x - tildeScore P₀ (tau 2 C₀ C₁ 1) x‖ ^ 2) = fun _ ↦ 0 :=
          funext fun x ↦ by simp [s]
        exact ⟨hs_meas 1, h0 ▸ integrable_zero _ _ _, by rw [h0, integral_zero]; simp [ε]⟩
      · exact ⟨hs_meas 2, hint2,
          by dsimp only [ε]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Real.sq_sqrt hI₂_nn]⟩
    · rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
      dsimp only [ε]; simp [Real.sq_sqrt hI₂_nn, show ε_score ^ 2 = I₂ / 2 from
        Real.sq_sqrt (by positivity)]; ring
  set R_c : ℝ := C_clip * (1 - alpha 2 C₀ C₁ 2) *
    ((1 : ℝ) * Real.log (2 : ℕ) / (1 - alphaBar 2 C₀ C₁ 2)) ^ ((3 : ℝ) / 2)
  set R : ℝ := (√(alpha 2 C₀ C₁ 2))⁻¹ * (1 - alpha 2 C₀ C₁ 2) * R_c
  obtain ⟨_, hzero_samp⟩ := small_T_samplerLaw_eq_zero hC_clip ha₂_lt
    (by linarith only [ha₂_bar_lt]) hsqrt_σ₂ hs_meas (fun y ↦ by dsimp only [s]; simp)
  let A : Set E := {w : E | R < ‖w‖}
  have hA_open : IsOpen A := isOpen_lt continuous_const continuous_norm
  have hpos_fwd : (forwardLaw P₀ (alpha 2 C₀ C₁) 1) A ≠ 0 := by
    rw [hfwd1_eq, show multivariateGaussian (0 : E) (v₁ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
        (stdGaussian E).map (fun z : E ↦ √v₁ • z) by
      simpa only [Real.sq_sqrt hv₁_pos.le] using (map_smul_stdGaussian 1 (√v₁)).symm,
      Measure.map_apply (by fun_prop) hA_open.measurableSet]
    let y₀ : E := EuclideanSpace.single (0 : Fin 1) ((R + 1) / √v₁)
    have hy₀ : y₀ ∈ (fun z : E ↦ √v₁ • z) ⁻¹' A := by
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, A, norm_smul,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), show ‖y₀‖ = (R + 1) / √v₁ by
          rw [show y₀ = PiLp.single (2 : ENNReal) (0 : Fin 1) ((R + 1) / √v₁) from rfl,
            PiLp.norm_single, Real.norm_of_nonneg (by positivity)],
        mul_div_cancel₀ _ (Real.sqrt_pos.mpr hv₁_pos).ne']; linarith only
    exact ((Measure.mem_support_iff_forall y₀).mp (by
      rw [TauCeti.Probability.support_stdGaussian E]; trivial) _
      ((hA_open.preimage (by fun_prop)).mem_nhds hy₀)).ne'
  have hkl_top : InformationTheory.klDiv (forwardLaw P₀ (alpha 2 C₀ C₁) 1)
      (samplerLaw 2 C₀ C₁ C_clip s 1) = ∞ :=
    InformationTheory.klDiv_of_not_ac (fun hac ↦ hpos_fwd (hac hzero_samp))
  exact ⟨P₀, hP₀_prob, s, ε, ε_score, hMom, hScore, hkl_top, fun _ _ h ↦ h.1 hkl_top⟩

end

end Papers.arxiv_2410_23285
