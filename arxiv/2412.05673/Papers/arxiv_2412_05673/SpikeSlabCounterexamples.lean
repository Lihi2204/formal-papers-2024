module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saptarshi Chakraborty, Kshitij Khare,
   George Michailidis, "A generalized Bayesian approach for high-dimensional robust regression
   with serially correlated errors and predictors", arXiv:2412.05673 (v1),
   https://arxiv.org/abs/2412.05673. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05673.Assumptions

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2412_05673.GaussianProcesses
import Papers.arxiv_2412_05673.ObjectiveConvexity
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Counterexample to Theorem 3 Without Uniform Curvature Non-Degeneracy

Genuine-carrier counterexample demonstrating that without `ErrorUniformNonDegenerate`, a
deterministic triangular error array $\varepsilon_{i,n} = e^n$ satisfies `AssumptionB1`–
`AssumptionB4` and `trueSupport ∈ realisticPatterns` while strong selection consistency fails
(`arXiv:2412.05673v1`).

## Main declarations

* `Papers.arxiv_2412_05673.counterexample_thm_highDim_consistency_without_uniform_curvature`

## Source correspondence

* `paper_arxiv.tex` (`arXiv:2412.05673v1`): Theorem 3
  (`\label{thm:high-dim-consistency}`, lines 553–557) and Supplement S.3 curvature step
  (lines 1276–1284, 1922–1963).
-/

public section

noncomputable section

namespace Papers.arxiv_2412_05673

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

private instance instIsProbabilityMeasureGpMeasure : IsProbabilityMeasure gpMeasure :=
  isProbabilityMeasure_gpMeasure

private lemma gaussianReal_abs_ge_half :
    (1 / 2 : ℝ) ≤ (gaussianReal 0 1).real {x : ℝ | 1 / 2 ≤ |x|} := by
  have hm : MeasurableSet {x : ℝ | |x| < 1 / 2} :=
    measurableSet_lt continuous_abs.measurable measurable_const
  have hlt : (gaussianReal 0 1).real {x : ℝ | |x| < 1 / 2} < 1 / 2 := by
    rw [show {x : ℝ | |x| < 1 / 2} = Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) by ext x; simp [abs_lt],
      measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
        gaussianPDFReal_nonneg _ _ _)]
    have hmono : ∫ x in Set.Ioo (-(1 / 2 : ℝ)) (1 / 2), gaussianPDFReal 0 1 x ≤
        ∫ _ in Set.Ioo (-(1 / 2 : ℝ)) (1 / 2), (Real.sqrt (2 * Real.pi))⁻¹ :=
      setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
        (integrableOn_const (C := (Real.sqrt (2 * Real.pi))⁻¹)
          (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)) measurableSet_Ioo
        fun x _ ↦ by
          rw [TauCeti.Probability.gaussianPDFReal_zero_one]
          exact mul_le_of_le_one_right (by positivity)
            (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by norm_num),
      show (1 / 2 : ℝ) - -(1 / 2 : ℝ) = 1 by norm_num, one_mul] at hmono
    have hsqrt : (2 : ℝ) < Real.sqrt (2 * Real.pi) := by
      conv_lhs => rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq zero_le_two).symm]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.pi_gt_three])
    exact hmono.trans_lt ((inv_strictAnti₀ two_pos hsqrt).trans_eq (by norm_num))
  have hsub1 : (gaussianReal 0 1) {x : ℝ | |x| < 1 / 2} ≤ 1 :=
    (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  rw [show {x : ℝ | 1 / 2 ≤ |x|} = ({x : ℝ | |x| < 1 / 2})ᶜ by ext x; simp [not_lt],
    measureReal_def, measure_compl hm (measure_ne_top _ _), measure_univ,
    ENNReal.toReal_sub_of_le hsub1 ENNReal.one_ne_top, ENNReal.toReal_one]
  rw [measureReal_def] at hlt; linarith

private lemma integrable_exp_neg_add_sq {g : ℝ → ℝ} (hg : Continuous g) (hnn : ∀ x, 0 ≤ g x) :
    Integrable (fun x : ℝ ↦ Real.exp (-(g x + x ^ 2))) volume :=
  (integrable_exp_neg_mul_sq one_pos).mono' (by fun_prop : Continuous _).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (by linarith [hnn x]))

private lemma spikeSlab_s0_s1_integral_eq {n p : ℕ} (hn : 1 ≤ n) (hp2 : 2 ≤ p) {α q : ℝ}
    (hα : 0 < α) (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ) :
    let j₀ : Fin p := ⟨0, by omega⟩; let j₁ : Fin p := ⟨1, by omega⟩
    let s₀ : Finset (Fin p) := {j₀}; let s₁ : Finset (Fin p) := {j₀, j₁}
    let Φ₀ : ℝ → ℝ := fun b₀ ↦ (∑ i : Fin n, sphLoss α (Y i - b₀ * X i j₀)) + b₀ ^ 2
    let Φ₁ : ℝ → ℝ → ℝ := fun b₀ b₁ ↦
      (∑ i : Fin n, sphLoss α (Y i - b₀ * X i j₀ - b₁ * X i j₁)) + b₀ ^ 2 + b₁ ^ 2
    spikeSlabPatternWeight α 1 q X Y s₀ =
        (q * 1 / ((1 - q) * Real.sqrt (2 * Real.pi))) * ∫ b₀ : ℝ, Real.exp (-Φ₀ b₀) ∧
      spikeSlabPatternWeight α 1 q X Y s₁ =
        (q * 1 / ((1 - q) * Real.sqrt (2 * Real.pi))) ^ 2 *
          ∫ b₀ : ℝ, ∫ b₁ : ℝ, Real.exp (-Φ₁ b₀ b₁) ∧
      Integrable (fun b₀ : ℝ ↦ Real.exp (-Φ₀ b₀)) volume ∧
      Integrable (fun z : ℝ × ℝ ↦ Real.exp (-Φ₁ z.1 z.2)) (volume.prod volume) ∧
      (∀ b₀ : ℝ, Integrable (fun b₁ : ℝ ↦ Real.exp (-Φ₁ b₀ b₁)) volume) := by
  intro j₀ j₁ s₀ s₁ Φ₀ Φ₁
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hj₀₁ : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
  let instU : Unique ↥s₀ := ⟨⟨⟨j₀, Finset.mem_singleton_self j₀⟩⟩,
    fun ⟨_, hx⟩ ↦ Subtype.ext (Finset.mem_singleton.mp hx)⟩
  let φ₀ : EuclideanSpace ℝ ↥s₀ ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (↥s₀ → ℝ)).symm.trans (@MeasurableEquiv.funUnique ↥s₀ ℝ instU _)
  have hmp₀ : MeasurePreserving φ₀ volume volume :=
    (@volume_preserving_funUnique ↥s₀ ℝ instU _).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ↥s₀)
  have hsub₀ : (Finset.univ : Finset ↥s₀) = {⟨j₀, Finset.mem_singleton_self j₀⟩} := by
    ext ⟨_, hx⟩; exact ⟨fun _ ↦ Finset.mem_singleton.mpr (Subtype.ext (Finset.mem_singleton.mp hx)),
      fun _ ↦ Finset.mem_univ _⟩
  have hΦ₀_eq : ∀ b₀ : ℝ,
      (n : ℝ) * α * restrictedRidgeObjective α 1 X Y s₀ (φ₀.symm b₀) = Φ₀ b₀ := fun b₀ ↦ by
    rw [restrictedRidgeObjective_eq]
    have hinner : ∀ i : Fin n, ⟪subVec s₀ (X i), φ₀.symm b₀⟫ = b₀ * X i j₀ := fun i ↦ by
      rw [PiLp.inner_apply, hsub₀, Finset.sum_singleton]; simp [φ₀, instU, subVec_apply]
    have hnorm : ‖φ₀.symm b₀‖ ^ 2 = b₀ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, hsub₀, Finset.sum_singleton]
      change ‖b₀‖ ^ 2 = b₀ ^ 2; rw [Real.norm_eq_abs, sq_abs]
    simp_rw [hinner, hnorm]; field_simp [hn_pos.ne', hα.ne']; ring
  have hw₀_eq : spikeSlabPatternWeight α 1 q X Y s₀ =
      (q * 1 / ((1 - q) * Real.sqrt (2 * Real.pi))) * ∫ b₀ : ℝ, Real.exp (-Φ₀ b₀) := by
    rw [spikeSlabPatternWeight_def, Finset.card_singleton, pow_one]; congr 1
    rw [← hmp₀.symm.integral_comp φ₀.symm.measurableEmbedding]
    exact integral_congr_ae (ae_of_all _ fun b₀ ↦ by
      dsimp only [Function.comp_apply]; rw [one_pow]; congr 1; linarith [hΦ₀_eq b₀])
  let ι₁ : Fin 2 ≃ ↥s₁ :=
    { toFun := fun k ↦ if k = 0 then ⟨j₀, by simp [s₁]⟩ else ⟨j₁, by simp [s₁]⟩
      invFun := fun j ↦ if j.1 = j₀ then 0 else 1
      left_inv := fun k ↦ by fin_cases k <;> simp [hj₀₁.symm]
      right_inv := fun ⟨j, hj⟩ ↦ by
        simp only [s₁, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> simp [hj₀₁.symm] }
  let φ₁ : EuclideanSpace ℝ ↥s₁ ≃ᵐ ℝ × ℝ :=
    ((MeasurableEquiv.toLp 2 (↥s₁ → ℝ)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : ↥s₁ ↦ ℝ) ι₁).symm).trans
        (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ))
  have hmp₁ : MeasurePreserving φ₁ volume volume :=
    (volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)).comp
      ((volume_measurePreserving_piCongrLeft (fun _ : ↥s₁ ↦ ℝ) ι₁).symm.comp
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ↥s₁))
  have hφ₁_0 : ∀ b₀ b₁ : ℝ, (φ₁.symm (b₀, b₁)) (ι₁ 0) = b₀ := fun b₀ b₁ ↦
    Equiv.piCongrLeft_apply_apply (fun _ : ↥s₁ ↦ ℝ) ι₁
      ((MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm (b₀, b₁)) 0
  have hφ₁_1 : ∀ b₀ b₁ : ℝ, (φ₁.symm (b₀, b₁)) (ι₁ 1) = b₁ := fun b₀ b₁ ↦
    Equiv.piCongrLeft_apply_apply (fun _ : ↥s₁ ↦ ℝ) ι₁
      ((MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm (b₀, b₁)) 1
  have hΦ₁_eq : ∀ b₀ b₁ : ℝ,
      (n : ℝ) * α * restrictedRidgeObjective α 1 X Y s₁ (φ₁.symm (b₀, b₁)) = Φ₁ b₀ b₁ :=
    fun b₀ b₁ ↦ by
      rw [restrictedRidgeObjective_eq]
      have hsum_s₁ : ∀ f : ↥s₁ → ℝ, ∑ k : ↥s₁, f k = f (ι₁ 0) + f (ι₁ 1) := fun f ↦ by
        rw [← ι₁.sum_comp f, Fin.sum_univ_two]
      have hinner : ∀ i : Fin n, ⟪subVec s₁ (X i), φ₁.symm (b₀, b₁)⟫ =
          b₀ * X i j₀ + b₁ * X i j₁ := fun i ↦ by
        rw [PiLp.inner_apply, hsum_s₁, hφ₁_0, hφ₁_1]; simp [subVec_apply, ι₁]
      have hnorm : ‖φ₁.symm (b₀, b₁)‖ ^ 2 = b₀ ^ 2 + b₁ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, hsum_s₁, hφ₁_0, hφ₁_1, Real.norm_eq_abs, sq_abs,
          Real.norm_eq_abs, sq_abs]
      simp_rw [hinner, hnorm]; field_simp [hn_pos.ne', hα.ne']; dsimp [Φ₁]
      have hsum_eq : (∑ x : Fin n, sphLoss α (Y x - (b₀ * X x j₀ + b₁ * X x j₁))) =
          ∑ i : Fin n, sphLoss α (Y i - b₀ * X i j₀ - b₁ * X i j₁) :=
        Finset.sum_congr rfl fun _ _ ↦ congrArg (sphLoss α) (by ring)
      linarith
  have hint₁_prod : Integrable (fun z : ℝ × ℝ ↦ Real.exp (-Φ₁ z.1 z.2))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact ((hmp₁.symm.integrable_comp_emb φ₁.symm.measurableEmbedding).mpr
      (integrable_exp_neg_restrictedRidgeObjective hn hα one_pos X Y s₁)).congr
      (ae_of_all _ fun z ↦ by
        dsimp only [Function.comp_apply]
        rw [show -(n : ℝ) * α * restrictedRidgeObjective α 1 X Y s₁ (φ₁.symm z) = -Φ₁ z.1 z.2 by
          linarith [hΦ₁_eq z.1 z.2]])
  have hw₁_eq : spikeSlabPatternWeight α 1 q X Y s₁ =
      (q * 1 / ((1 - q) * Real.sqrt (2 * Real.pi))) ^ 2 *
        ∫ b₀ : ℝ, ∫ b₁ : ℝ, Real.exp (-Φ₁ b₀ b₁) := by
    rw [spikeSlabPatternWeight_def, Finset.card_pair hj₀₁]; congr 1
    rw [← hmp₁.symm.integral_comp φ₁.symm.measurableEmbedding, Measure.volume_eq_prod,
      ← integral_prod (fun z : ℝ × ℝ ↦ Real.exp (-Φ₁ z.1 z.2)) hint₁_prod]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by
      dsimp only [Function.comp_apply]; rw [one_pow]; congr 1; linarith [hΦ₁_eq z.1 z.2])
  have hloss : Continuous (sphLoss α) := (differentiable_sphLoss hα).continuous
  have hint₀ : Integrable (fun b₀ : ℝ ↦ Real.exp (-Φ₀ b₀)) volume :=
    integrable_exp_neg_add_sq (by fun_prop)
      fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sphLoss_nonneg hα.le _
  have hint₁_b₀ : ∀ b₀ : ℝ, Integrable (fun b₁ : ℝ ↦ Real.exp (-Φ₁ b₀ b₁)) volume := fun b₀ ↦ by
    simpa [Φ₁, add_assoc] using integrable_exp_neg_add_sq (g := fun b₁ ↦
      (∑ i : Fin n, sphLoss α (Y i - b₀ * X i j₀ - b₁ * X i j₁)) + b₀ ^ 2) (by fun_prop)
      fun _ ↦ add_nonneg (Finset.sum_nonneg fun _ _ ↦ sphLoss_nonneg hα.le _) (sq_nonneg _)
  exact ⟨hw₀_eq, hw₁_eq, hint₀, hint₁_prod, hint₁_b₀⟩

private lemma spikeSlab_s0_bulk_le {n p : ℕ} (hn4 : 4 ≤ n) (hp : 1 ≤ p) {α : ℝ} (hα1 : 1 ≤ α)
    (hαn : α ≤ n) (ha10240 : 10240 * (n : ℝ) ^ 4 ≤ Real.exp (n : ℝ))
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (hX0 : ∀ i : Fin n, |X i ⟨0, hp⟩| ≤ 8 * (n : ℝ)) :
    let j₀ : Fin p := ⟨0, hp⟩
    let a : ℝ := Real.exp (n : ℝ)
    let Φ₀ : ℝ → ℝ := fun b₀ ↦ (∑ i : Fin n, sphLoss α (a + X i j₀ - b₀ * X i j₀)) + b₀ ^ 2
    Integrable (fun b₀ : ℝ ↦ Real.exp (-Φ₀ b₀)) volume →
      ∫ b₀ : ℝ, Real.exp (-Φ₀ b₀) ≤ 2 * ∫ b₀ in Icc (-(a / (32 * (n : ℝ)))) (a / (32 * (n : ℝ))),
        Real.exp (-Φ₀ b₀) := by
  intro j₀ a Φ₀ hint₀
  have hα : 0 < α := zero_lt_one.trans_le hα1
  set R₀ : ℝ := a / (32 * (n : ℝ)); have ha_pos : 0 < a := Real.exp_pos _
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn4_r : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hR₀_ge : 1 ≤ R₀ := by
    rw [show R₀ = a / (32 * (n : ℝ)) from rfl, one_le_div (by positivity)]
    have hsq : 1 ≤ (n : ℝ) ^ 2 := by nlinarith
    nlinarith
  have htail_le : ∫ b₀ in (Icc (-R₀) R₀)ᶜ, Real.exp (-Φ₀ b₀) ≤ 3 * Real.exp (-R₀ ^ 2 / 2) := by
    have hg_int : Integrable (fun b₀ : ℝ ↦ Real.exp (-R₀ ^ 2 / 2) * Real.exp (-b₀ ^ 2 / 2))
        volume := ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).congr
      (ae_of_all _ fun x ↦ by ring_nf)).const_mul _
    have hm_le := setIntegral_mono_on hint₀.integrableOn hg_int.integrableOn
      measurableSet_Icc.compl fun b₀ hb₀ ↦ by
        rw [Set.mem_compl_iff, Set.mem_Icc, ← abs_le, not_le] at hb₀
        have hsq : R₀ ^ 2 ≤ b₀ ^ 2 := sq_le_sq.mpr
          (by rw [abs_of_pos (zero_lt_one.trans_le hR₀_ge)]; exact hb₀.le)
        have hloss_nn : 0 ≤ ∑ i : Fin n, sphLoss α (a + X i j₀ - b₀ * X i j₀) :=
          Finset.sum_nonneg fun _ _ ↦ sphLoss_nonneg hα.le _
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; dsimp [Φ₀]; linarith
    have hgauss : ∫ b₀ : ℝ, Real.exp (-b₀ ^ 2 / 2) = Real.sqrt (2 * Real.pi) := by
      have h := integral_gaussian (1 / 2 : ℝ)
      rwa [show (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2)) = fun x : ℝ ↦ Real.exp (-x ^ 2 / 2)
          from funext fun _ ↦ by ring_nf, show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring] at h
    have hsqrt3 : Real.sqrt (2 * Real.pi) ≤ 3 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
    have hfull := setIntegral_le_integral (s := (Icc (-R₀) R₀)ᶜ) hg_int
      (ae_of_all _ fun _ ↦ by positivity)
    simp_rw [integral_const_mul] at hm_le hfull; rw [hgauss] at hfull
    exact ((hm_le.trans hfull).trans
      (mul_le_mul_of_nonneg_left hsqrt3 (Real.exp_pos _).le)).trans_eq (mul_comm _ 3)
  have hlow_bulk : 3 * Real.exp (-R₀ ^ 2 / 2) ≤ ∫ b₀ in Icc (-R₀) R₀, Real.exp (-Φ₀ b₀) := by
    have hsub : Icc (0 : ℝ) 1 ⊆ Icc (-R₀) R₀ := fun _ ⟨hx0, hx1⟩ ↦ ⟨by linarith, hx1.trans hR₀_ge⟩
    have h8n_le : 8 * (n : ℝ) ≤ a := by
      have : 1 ≤ (n : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hL_le : Real.sqrt (1 + α ^ 2) ≤ 2 * α :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have hΦ_ub : ∀ b₀ ∈ Icc (0 : ℝ) 1, Φ₀ b₀ ≤ 4 * (n : ℝ) ^ 2 * a + 1 := fun b₀ ⟨hb0, hb1⟩ ↦ by
      have hsum : ∑ i : Fin n, sphLoss α (a + X i j₀ - b₀ * X i j₀) ≤
          ∑ _ : Fin n, 2 * α * (2 * a) :=
        Finset.sum_le_sum fun i _ ↦ (sphLoss_upper_linear hα _).trans (mul_le_mul hL_le (by
          rw [show a + X i j₀ - b₀ * X i j₀ = a + (1 - b₀) * X i j₀ by ring]
          refine (abs_add_le _ _).trans ?_
          rw [abs_of_pos ha_pos, abs_mul, abs_of_nonneg (by linarith)]
          nlinarith [hX0 i, abs_nonneg (X i j₀)]) (abs_nonneg _) (by positivity))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      have h1 : (n : ℝ) * (2 * α * (2 * a)) ≤ 4 * (n : ℝ) ^ 2 * a := by
        have := mul_le_mul_of_nonneg_left hαn (by positivity : 0 ≤ 4 * (n : ℝ) * a); linarith
      dsimp [Φ₀]; nlinarith [sq_nonneg b₀]
    have hI01 : Real.exp (-(4 * (n : ℝ) ^ 2 * a + 1)) ≤
        ∫ b₀ in Icc (0 : ℝ) 1, Real.exp (-Φ₀ b₀) := by
      simpa [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le zero_le_one] using
        setIntegral_mono_on (integrableOn_const (C := Real.exp (-(4 * (n : ℝ) ^ 2 * a + 1)))
          (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne))
          hint₀.integrableOn measurableSet_Icc fun b₀ hb ↦
            Real.exp_le_exp.mpr (neg_le_neg (hΦ_ub b₀ hb))
    have hset_mono : ∫ b₀ in Icc (0 : ℝ) 1, Real.exp (-Φ₀ b₀) ≤
        ∫ b₀ in Icc (-R₀) R₀, Real.exp (-Φ₀ b₀) :=
      setIntegral_mono_set hint₀.integrableOn (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
        (ae_of_all _ fun _ hx ↦ hsub hx)
    have hR_sq : 5 * (n : ℝ) ^ 2 * a ≤ R₀ ^ 2 / 2 := by
      rw [show R₀ ^ 2 / 2 = a * a / (2048 * (n : ℝ) ^ 2) by dsimp [R₀]; ring,
        le_div_iff₀ (by positivity)]
      exact (show 5 * (n : ℝ) ^ 2 * a * (2048 * (n : ℝ) ^ 2) =
          a * (10240 * (n : ℝ) ^ 4) by ring) ▸ mul_le_mul_of_nonneg_left ha10240 ha_pos.le
    have he3 : (3 : ℝ) ≤ Real.exp 2 := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℕ) := by norm_num
        _ ≤ (Real.exp 1) ^ (2 : ℕ) := pow_le_pow_left₀ (by norm_num) he1 2
        _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    calc 3 * Real.exp (-R₀ ^ 2 / 2) ≤ Real.exp 2 * Real.exp (-R₀ ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right he3 (Real.exp_pos _).le
      _ = Real.exp (2 - R₀ ^ 2 / 2) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(4 * (n : ℝ) ^ 2 * a + 1)) := Real.exp_le_exp.mpr (by nlinarith)
      _ ≤ ∫ b₀ in Icc (-R₀) R₀, Real.exp (-Φ₀ b₀) := hI01.trans hset_mono
  rw [← integral_add_compl measurableSet_Icc hint₀]; linarith

private lemma spikeSlab_s1_inner_ge {n p : ℕ} (hn4 : 4 ≤ n) (hp2 : 2 ≤ p) {α a R₀ : ℝ}
    (hα1 : 1 ≤ α) (hαn : α ≤ n) (ha32 : 32 * (n : ℝ) ^ 3 ≤ a) (ha512 : 512 * (n : ℝ) ^ 7 ≤ a ^ 2)
    (hR₀ : R₀ = a / (32 * (n : ℝ))) (X : Fin n → EuclideanSpace ℝ (Fin p)) (Y : Fin n → ℝ)
    (hY_eq : ∀ i : Fin n, Y i = a + X i ⟨0, by omega⟩)
    (hX_bd : ∀ i : Fin n, ∀ j : Fin p, |X i j| ≤ 8 * (n : ℝ))
    (hS1 : Real.sqrt (n : ℝ) / 2 ≤ |∑ i : Fin n, X i ⟨1, by omega⟩|)
    (hint₁_b₀ : ∀ b₀ : ℝ, Integrable (fun b₁ : ℝ ↦ Real.exp (-((∑ i : Fin n,
      sphLoss α (Y i - b₀ * X i ⟨0, by omega⟩ - b₁ * X i ⟨1, by omega⟩)) + b₀ ^ 2 + b₁ ^ 2)))
      volume) {b₀ : ℝ} (hb0 : b₀ ∈ Icc (-R₀) R₀) :
    (1 / 2 : ℝ) * Real.exp (α ^ 2 * (n : ℝ) / 64 - 3 / 2) *
        Real.exp (-((∑ i : Fin n, sphLoss α (Y i - b₀ * X i ⟨0, by omega⟩)) + b₀ ^ 2)) ≤
      ∫ b₁ : ℝ, Real.exp (-((∑ i : Fin n,
        sphLoss α (Y i - b₀ * X i ⟨0, by omega⟩ - b₁ * X i ⟨1, by omega⟩)) + b₀ ^ 2 + b₁ ^ 2)) := by
  have hn : 1 ≤ n := by omega
  have hp1 : 1 ≤ p := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hα_pos : 0 < α := zero_lt_one.trans_le hα1
  have hhn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have ha_pos : 0 < a := lt_of_lt_of_le (by positivity) ha32
  let j₀ : Fin p := ⟨0, hp1⟩; let j₁ : Fin p := ⟨1, hp2⟩
  set L : ℝ := Real.sqrt (1 + α ^ 2)
  have hL_ge : α ≤ L := Real.le_sqrt_of_sq_le (by linarith)
  have hL_le : L ≤ 2 * α := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hb0_abs : |b₀| ≤ R₀ := abs_le.mpr hb0
  let S₁ : ℝ := ∑ i : Fin n, X i j₁
  let σ_s : ℝ := if 0 ≤ S₁ then 1 else -1
  let b_star : ℝ := σ_s * α * Real.sqrt (n : ℝ) / 16
  let I_b1 : Set ℝ := if 0 ≤ S₁ then Icc b_star (b_star + 1 / 2) else Icc (b_star - 1 / 2) b_star
  have hI_b1_meas : MeasurableSet I_b1 := by dsimp [I_b1]; split_ifs <;> exact measurableSet_Icc
  have hI_b1_vol : volume.real I_b1 = 1 / 2 := by
    dsimp [I_b1]; split_ifs <;> rw [Real.volume_real_Icc_of_le (by linarith)] <;> ring
  have htail_14 := sphLoss_tail_bounds hα_pos (by positivity : 0 < a / 4)
  have hptwise : ∀ b₁ ∈ I_b1,
      Real.exp (α ^ 2 * (n : ℝ) / 64 - 3 / 2) *
          Real.exp (-((∑ i : Fin n, sphLoss α (Y i - b₀ * X i j₀)) + b₀ ^ 2)) ≤
        Real.exp (-((∑ i : Fin n, sphLoss α (Y i - b₀ * X i j₀ - b₁ * X i j₁)) +
          b₀ ^ 2 + b₁ ^ 2)) := fun b₁ hb₁ ↦ by
    have hb₁_abs : |b₁| ≤ α * Real.sqrt (n : ℝ) / 16 + 1 / 2 := by
      have hσ_abs : |σ_s| = 1 := by dsimp [σ_s]; split_ifs <;> norm_num
      have hstar_abs : |b_star| = α * Real.sqrt (n : ℝ) / 16 := by
        dsimp [b_star]; rw [abs_div, abs_mul, abs_mul, hσ_abs, one_mul, abs_of_pos hα_pos,
          abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (by norm_num : (0 : ℝ) < 16)]
      have hdiff : |b₁ - b_star| ≤ 1 / 2 := by
        dsimp [I_b1] at hb₁
        split_ifs at hb₁ <;> exact abs_le.mpr ⟨by linarith [hb₁.1], by linarith [hb₁.2]⟩
      linarith [abs_sub_abs_le_abs_sub b₁ b_star]
    have hb₁_S₁ : α * (n : ℝ) / 32 ≤ b₁ * S₁ := by
      have hS_ge : σ_s * S₁ = |S₁| := by
        dsimp [σ_s]; split_ifs with hS <;> [rw [one_mul, abs_of_nonneg hS];
          rw [neg_one_mul, abs_of_neg (not_le.mp hS)]]
      have hprod : b_star * S₁ = (α * Real.sqrt (n : ℝ) / 16) * |S₁| := by
        dsimp [b_star]; rw [← hS_ge]; ring
      have hS_prod : b_star * S₁ ≤ b₁ * S₁ := by
        dsimp [I_b1] at hb₁; split_ifs at hb₁ with hS
        · exact mul_le_mul_of_nonneg_right hb₁.1 hS
        · exact mul_le_mul_of_nonpos_right hb₁.2 (not_le.mp hS).le
      have hmid : α * (n : ℝ) / 32 ≤ (α * Real.sqrt (n : ℝ) / 16) * (Real.sqrt (n : ℝ) / 2) := by
        rw [show (α * Real.sqrt (n : ℝ) / 16) * (Real.sqrt (n : ℝ) / 2) =
            α * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) / 32 by ring,
          Real.mul_self_sqrt hn_pos.le]
      exact hmid.trans ((mul_le_mul_of_nonneg_left hS1 (by positivity)).trans (hprod ▸ hS_prod))
    have hb₁_le_n2 : |b₁| ≤ (n : ℝ) ^ 2 / 8 := by
      have hsn : Real.sqrt (n : ℝ) ≤ n := Real.sqrt_le_iff.mpr ⟨hn_pos.le, by nlinarith⟩
      have hmul : α * Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ 2 :=
        (mul_le_mul hαn hsn (Real.sqrt_nonneg _) hn_pos.le).trans_eq (sq (n : ℝ)).symm
      nlinarith
    have hstep : ∀ i : Fin n,
        sphLoss α (Y i - b₀ * X i j₀ - b₁ * X i j₁) - sphLoss α (Y i - b₀ * X i j₀) ≤
          -L * (b₁ * X i j₁) + 16 * L * α ^ 2 / a ^ 2 * (|b₁| * |X i j₁|) := fun i ↦ by
      have hX0 : |X i j₀| ≤ a / 4 := by
        have : (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith [sq_nonneg (n : ℝ)]
        exact (hX_bd i j₀).trans (by linarith)
      have hb0X : |b₀ * X i j₀| ≤ a / 4 := by
        rw [abs_mul]
        calc |b₀| * |X i j₀| ≤ R₀ * (8 * (n : ℝ)) :=
              mul_le_mul hb0_abs (hX_bd i j₀) (abs_nonneg _) (by rw [hR₀]; positivity)
          _ = a / 4 := by rw [hR₀]; field_simp [hn_pos.ne']; ring
      have hb1X : |b₁ * X i j₁| ≤ a / 4 := by
        rw [abs_mul]
        have h1 : |b₁| * |X i j₁| ≤ (n : ℝ) ^ 3 :=
          (mul_le_mul hb₁_le_n2 (hX_bd i j₁) (abs_nonneg _) (by positivity)).trans_eq (by ring)
        linarith
      have hu : a / 4 ≤ Y i - b₀ * X i j₀ := by
        rw [hY_eq i]; linarith [(abs_le.mp hX0).1, (abs_le.mp hb0X).2]
      have hv : a / 4 ≤ Y i - b₀ * X i j₀ - b₁ * X i j₁ := by
        rw [hY_eq i]; linarith [(abs_le.mp hX0).1, (abs_le.mp hb0X).2, (abs_le.mp hb1X).2]
      have hs := htail_14.1 (Y i - b₀ * X i j₀) (Y i - b₀ * X i j₀ - b₁ * X i j₁) hu hv
      rw [show (Y i - b₀ * X i j₀ - b₁ * X i j₁) - (Y i - b₀ * X i j₀) = -(b₁ * X i j₁) by ring,
        abs_neg, abs_mul, show Real.sqrt (1 + α ^ 2) * (α / (a / 4)) ^ 2 =
          16 * L * α ^ 2 / a ^ 2 by dsimp [L]; ring] at hs
      linarith
    have hlin : -L * (b₁ * S₁) ≤ -(α ^ 2 * (n : ℝ) / 32) := by
      have : α * (α * (n : ℝ) / 32) ≤ L * (b₁ * S₁) :=
        mul_le_mul hL_ge hb₁_S₁ (by positivity) (by positivity)
      linarith
    have herr_sum : ∑ i : Fin n, |b₁| * |X i j₁| ≤ (n : ℝ) ^ 4 := by
      rw [← Finset.mul_sum]
      have hxsum : ∑ i : Fin n, |X i j₁| ≤ 8 * (n : ℝ) ^ 2 :=
        (Finset.sum_le_card_nsmul Finset.univ _ (8 * (n : ℝ)) fun i _ ↦ hX_bd i j₁).trans_eq
          (by simp [nsmul_eq_mul]; ring)
      exact (mul_le_mul hb₁_le_n2 hxsum (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    have herr : 16 * L * α ^ 2 / a ^ 2 * ∑ i : Fin n, |b₁| * |X i j₁| ≤ 1 := by
      have hL2n : L ≤ 2 * (n : ℝ) := hL_le.trans (by linarith)
      have ha2n : α ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ hα_pos.le hαn 2
      have hnum : 16 * L * α ^ 2 * ∑ i : Fin n, |b₁| * |X i j₁| ≤ 32 * (n : ℝ) ^ 7 := by
        calc 16 * L * α ^ 2 * ∑ i : Fin n, |b₁| * |X i j₁|
            ≤ 16 * (2 * (n : ℝ)) * (n : ℝ) ^ 2 * (n : ℝ) ^ 4 := by gcongr
          _ = 32 * (n : ℝ) ^ 7 := by ring
      rw [div_mul_eq_mul_div, div_le_one (sq_pos_of_pos ha_pos)]
      exact hnum.trans (by linarith [show 0 ≤ (n : ℝ) ^ 7 by positivity])
    have hsum_step : ∑ i : Fin n, (sphLoss α (Y i - b₀ * X i j₀ - b₁ * X i j₁) -
        sphLoss α (Y i - b₀ * X i j₀)) ≤ -(α ^ 2 * (n : ℝ) / 32) + 1 :=
      (Finset.sum_le_sum fun i _ ↦ hstep i).trans_eq (by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, S₁]) |>.trans (add_le_add hlin herr)
    have hb1_sq : b₁ ^ 2 ≤ α ^ 2 * (n : ℝ) / 128 + 1 / 2 := by
      have h1 : b₁ ^ 2 ≤ (α * Real.sqrt (n : ℝ) / 16 + 1 / 2) ^ 2 := by
        rw [← sq_abs b₁]; exact pow_le_pow_left₀ (abs_nonneg _) hb₁_abs 2
      have h2 : (α * Real.sqrt (n : ℝ) / 16 + 1 / 2) ^ 2 ≤
          2 * (α * Real.sqrt (n : ℝ) / 16) ^ 2 + 2 * (1 / 2 : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (α * Real.sqrt (n : ℝ) / 16 - 1 / 2)]
      rw [div_pow, mul_pow, Real.sq_sqrt hn_pos.le] at h2; linarith
    have hdiff_Φ : ((∑ i : Fin n, sphLoss α (Y i - b₀ * X i j₀ - b₁ * X i j₁)) + b₀ ^ 2 + b₁ ^ 2) -
        ((∑ i : Fin n, sphLoss α (Y i - b₀ * X i j₀)) + b₀ ^ 2) ≤
        -(α ^ 2 * (n : ℝ) / 64) + 3 / 2 := by
      rw [show (∑ i : Fin n, sphLoss α (Y i - b₀ * X i j₀ - b₁ * X i j₁)) + b₀ ^ 2 + b₁ ^ 2 -
          ((∑ i : Fin n, sphLoss α (Y i - b₀ * X i j₀)) + b₀ ^ 2) =
          ∑ i : Fin n, (sphLoss α (Y i - b₀ * X i j₀ - b₁ * X i j₁) -
            sphLoss α (Y i - b₀ * X i j₀)) + b₁ ^ 2 by rw [Finset.sum_sub_distrib]; ring]
      have hnn : 0 ≤ α ^ 2 * (n : ℝ) := by positivity
      linarith
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hmono := setIntegral_mono_on
    (integrableOn_const (C := Real.exp (α ^ 2 * (n : ℝ) / 64 - 3 / 2) *
        Real.exp (-((∑ i : Fin n, sphLoss α (Y i - b₀ * X i j₀)) + b₀ ^ 2)))
      (by dsimp [I_b1]; split_ifs <;> rw [Real.volume_Icc] <;> exact ENNReal.ofReal_lt_top.ne))
    (hint₁_b₀ b₀).integrableOn hI_b1_meas hptwise
  rw [setIntegral_const, smul_eq_mul, hI_b1_vol, ← mul_assoc] at hmono
  exact hmono.trans
    (setIntegral_le_integral (hint₁_b₀ b₀) (ae_of_all _ fun _ ↦ (Real.exp_pos _).le))

private lemma spikeSlab_two_coord_weight_ratio {n p : ℕ} (hn4 : 4 ≤ n) (hn1024 : 1024 ≤ n)
    (hα1 : 1 ≤ alphaLog n) (hαn : alphaLog n ≤ n)
    (ha32 : 32 * (n : ℝ) ^ 3 ≤ Real.exp (n : ℝ))
    (ha10240 : 10240 * (n : ℝ) ^ 4 ≤ Real.exp (n : ℝ))
    (ha512 : 512 * (n : ℝ) ^ 7 ≤ Real.exp (2 * (n : ℝ)))
    (hq_bd : (alphaLog n) ^ (2 + (1 : ℝ)) * Real.log (p : ℝ) ≤ (n : ℝ) / 128)
    (hp2 : 2 ≤ p) (X : Fin n → EuclideanSpace ℝ (Fin p))
    (hX_bd : ∀ i : Fin n, ∀ j : Fin p, |X i j| ≤ 8 * (n : ℝ))
    (hS1 : Real.sqrt (n : ℝ) / 2 ≤ |∑ i : Fin n, X i ⟨1, by omega⟩|) :
    let α := alphaLog n
    let q := (p : ℝ) ^ (-α ^ (2 + (1 : ℝ)))
    let β₀ := embedTrueCoeffs eZeroSeq p
    let Y : Fin n → ℝ := fun i ↦ ⟪X i, β₀⟫ + Real.exp (n : ℝ)
    let s₀ : Finset (Fin p) := {⟨0, by omega⟩}
    let s₁ : Finset (Fin p) := {⟨0, by omega⟩, ⟨1, by omega⟩}
    2 * spikeSlabPatternWeight α 1 q X Y s₀ ≤ spikeSlabPatternWeight α 1 q X Y s₁ := by
  intro α q β₀ Y s₀ s₁
  have hn : 1 ≤ n := by omega
  have hp1 : 1 ≤ p := by omega
  have hα_pos : 0 < α := zero_lt_one.trans_le hα1
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp1
  have hq0 : 0 < q := Real.rpow_pos_of_pos hp_pos _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg
    (by exact_mod_cast (by omega : 1 < p)) (neg_neg_of_pos (Real.rpow_pos_of_pos hα_pos _))
  let j₀ : Fin p := ⟨0, hp1⟩; let j₁ : Fin p := ⟨1, hp2⟩
  set a : ℝ := Real.exp (n : ℝ)
  have ha512' : 512 * (n : ℝ) ^ 7 ≤ a ^ 2 := by
    rwa [show a ^ 2 = Real.exp (2 * (n : ℝ)) by dsimp [a]; rw [← Real.exp_nat_mul]; norm_num]
  have hY_eq : ∀ i : Fin n, Y i = a + X i j₀ := fun i ↦ by
    simp only [Y, β₀, a, j₀, inner_embedTrueCoeffs_eZero hp1]; ring
  rcases spikeSlab_s0_s1_integral_eq (q := q) hn hp2 hα_pos X Y with
    ⟨hw₀_eq, hw₁_eq, hint₀, hint₁_prod, hint₁_b₀⟩
  let Φ₀ : ℝ → ℝ := fun b₀ ↦ (∑ i : Fin n, sphLoss α (Y i - b₀ * X i j₀)) + b₀ ^ 2
  let Φ₀' : ℝ → ℝ := fun b₀ ↦ (∑ i : Fin n, sphLoss α (a + X i j₀ - b₀ * X i j₀)) + b₀ ^ 2
  have hΦ_eq : Φ₀ = Φ₀' := funext fun b₀ ↦ by simp [Φ₀, Φ₀', hY_eq]
  set R₀ : ℝ := a / (32 * (n : ℝ))
  have hbulk₀ : ∫ b₀ : ℝ, Real.exp (-Φ₀ b₀) ≤ 2 * ∫ b₀ in Icc (-R₀) R₀, Real.exp (-Φ₀ b₀) := by
    rw [hΦ_eq]
    exact spikeSlab_s0_bulk_le hn4 hp1 hα1 hαn ha10240 X (fun i ↦ hX_bd i j₀)
      (hint₀.congr (ae_of_all _ fun b₀ ↦ by dsimp only; simp_rw [hY_eq]; rfl))
  let Φ₁ : ℝ → ℝ → ℝ := fun b₀ b₁ ↦
    (∑ i : Fin n, sphLoss α (Y i - b₀ * X i j₀ - b₁ * X i j₁)) + b₀ ^ 2 + b₁ ^ 2
  have hint₁_left : Integrable (fun b₀ : ℝ ↦ ∫ b₁ : ℝ, Real.exp (-Φ₁ b₀ b₁)) volume :=
    hint₁_prod.integral_prod_left
  have hbulk_tot : (1 / 2 : ℝ) * Real.exp (α ^ 2 * (n : ℝ) / 64 - 3 / 2) *
        ∫ b₀ in Icc (-R₀) R₀, Real.exp (-Φ₀ b₀) ≤
      ∫ b₀ : ℝ, ∫ b₁ : ℝ, Real.exp (-Φ₁ b₀ b₁) := by
    have h1 := setIntegral_mono_on (hint₀.const_mul _).integrableOn hint₁_left.integrableOn
      measurableSet_Icc fun b₀ hb0 ↦ spikeSlab_s1_inner_ge hn4 hp2 hα1 hαn ha32 ha512' rfl X Y
        hY_eq hX_bd hS1 hint₁_b₀ hb0
    rw [integral_const_mul] at h1
    exact h1.trans (setIntegral_le_integral hint₁_left
      (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le))
  set C : ℝ := q * 1 / ((1 - q) * Real.sqrt (2 * Real.pi))
  have hC_pos : 0 < C := by positivity
  have hC_ge : 4 ≤ C * ((1 / 2 : ℝ) * Real.exp (α ^ 2 * (n : ℝ) / 64 - 3 / 2)) := by
    have hq_lb : Real.exp (-(n : ℝ) / 128) ≤ q := by
      dsimp [q]; rw [Real.rpow_def_of_pos hp_pos]; exact Real.exp_le_exp.mpr (by linarith)
    have hsqrt3 : Real.sqrt (2 * Real.pi) ≤ 3 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
    have hden_le : (1 - q) * Real.sqrt (2 * Real.pi) ≤ 3 := by
      have h1q : 0 ≤ 1 - q := by linarith
      nlinarith [Real.sqrt_nonneg (2 * Real.pi)]
    have hC_lb : Real.exp (-(n : ℝ) / 128) / 3 ≤ C :=
      (show Real.exp (-(n : ℝ) / 128) / 3 ≤ q * 1 / 3 by linarith).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le)
    have hexp_ge : Real.exp ((n : ℝ) / 64 - 3 / 2) ≤
        Real.exp (α ^ 2 * (n : ℝ) / 64 - 3 / 2) :=
      Real.exp_le_exp.mpr (by have := pow_le_pow_left₀ zero_le_one hα1 2; nlinarith)
    have hexp64 : (64 : ℝ) ≤ Real.exp ((n : ℝ) / 128 - 3 / 2) := by
      have hn1024_r : (1024 : ℝ) ≤ n := by exact_mod_cast hn1024
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
        _ ≤ (Real.exp 1) ^ (6 : ℕ) := pow_le_pow_left₀ (by norm_num) he1 6
        _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp ((n : ℝ) / 128 - 3 / 2) := Real.exp_le_exp.mpr (by linarith)
    have hmul := mul_le_mul hC_lb
      (mul_le_mul_of_nonneg_left hexp_ge (by norm_num : (0 : ℝ) ≤ 1 / 2))
      (by positivity) (by positivity)
    rw [show Real.exp (-(n : ℝ) / 128) / 3 * (1 / 2 * Real.exp ((n : ℝ) / 64 - 3 / 2)) =
        (1 / 6 : ℝ) * Real.exp ((n : ℝ) / 128 - 3 / 2) by
      rw [show Real.exp ((n : ℝ) / 128 - 3 / 2) =
        Real.exp (-(n : ℝ) / 128) * Real.exp ((n : ℝ) / 64 - 3 / 2) by
          rw [← Real.exp_add]; congr 1; ring]
      ring] at hmul
    linarith
  have hI0_pos : 0 ≤ ∫ b₀ in Icc (-R₀) R₀, Real.exp (-Φ₀ b₀) :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ (Real.exp_pos _).le
  rw [hw₀_eq, hw₁_eq]
  change 2 * (C * ∫ b₀ : ℝ, Real.exp (-Φ₀ b₀)) ≤ C ^ 2 * ∫ b₀ : ℝ, ∫ b₁ : ℝ, Real.exp (-Φ₁ b₀ b₁)
  calc 2 * (C * ∫ b₀ : ℝ, Real.exp (-Φ₀ b₀))
      ≤ (2 * C) * (2 * ∫ b₀ in Icc (-R₀) R₀, Real.exp (-Φ₀ b₀)) :=
        (mul_le_mul_of_nonneg_left hbulk₀ (by positivity)).trans_eq' (by ring)
    _ ≤ C * ((C * ((1 / 2 : ℝ) * Real.exp (α ^ 2 * (n : ℝ) / 64 - 3 / 2))) *
          ∫ b₀ in Icc (-R₀) R₀, Real.exp (-Φ₀ b₀)) :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC_ge hI0_pos) hC_pos.le).trans_eq'
          (by ring)
    _ ≤ C ^ 2 * ∫ b₀ : ℝ, ∫ b₁ : ℝ, Real.exp (-Φ₁ b₀ b₁) :=
        (mul_le_mul_of_nonneg_left hbulk_tot (sq_nonneg C)).trans_eq' (by ring)

/-- **Counterexample to Theorem 3 (`thm:high-dim-consistency`) without
`ErrorUniformNonDegenerate`**: on `(gpOmega, gpMeasure)` with i.i.d. `N(0, I_{p_n})` predictors
and deterministic triangular errors `ε_{i,n} = e^n`, `AssumptionB1`–`AssumptionB4` and
`s₀ ∈ realisticPatterns` (with `s₀` nonempty) all hold, yet `P₀(Π_{SS}(s₀ | Y) ≤ 1 / 3) ≥ 1 / 4`
eventually, so `P₀(Π_{SS}(s₀ | Y) > 1 / 2)` does not converge to `1`. -/
theorem counterexample_thm_highDim_consistency_without_uniform_curvature :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P₀ : Measure Ω) (_ : IsProbabilityMeasure P₀)
      (p : ℕ → ℕ) (α : ℕ → ℝ) (β₀_seq : ℕ → ℝ)
      (ε : ∀ n : ℕ, Fin n → Ω → ℝ)
      (X : ∀ n : ℕ, Fin n → Ω → EuclideanSpace ℝ (Fin (p n)))
      (Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ)
      (κ₁ κ₂ δ : ℝ) (q : ℕ → ℝ) (τ : ℝ),
      AssumptionB1 p α δ ∧ AssumptionB2 P₀ X ε Γ κ₁ κ₂ ∧ AssumptionB3 P₀ ε ∧
      AssumptionB4 p α δ q τ ∧
      (∀ᶠ n : ℕ in atTop,
        trueSupport (embedTrueCoeffs β₀_seq (p n)) ∈ realisticPatterns n (p n) δ ∧
          (trueSupport (embedTrueCoeffs β₀_seq (p n))).Nonempty) ∧
      ¬ Tendsto (fun n : ℕ ↦ P₀.real {ω | 1 / 2 <
        realisticSpikeSlabProb (α n) τ (q n) δ (fun i ↦ X n i ω)
          (fun i ↦ linearModelResponse (X n) (embedTrueCoeffs β₀_seq (p n)) (ε n) i ω)
          (trueSupport (embedTrueCoeffs β₀_seq (p n)))}) atTop (𝓝 1) := by
  let p := pLog; let α := alphaLog; let β₀_seq := eZeroSeq
  let Γ : ∀ n : ℕ, ℤ → Matrix (Fin (p n)) (Fin (p n)) ℝ := fun _ h ↦ if h = 0 then 1 else 0
  let q : ℕ → ℝ := fun n ↦ (p n : ℝ) ^ (-(α n) ^ (2 + (1 : ℝ)))
  rcases exp_array_assumptions with ⟨_, hA2, hB1, hB2, hB3⟩
  refine ⟨gpOmega, inferInstance, gpMeasure, inferInstance, p, α, β₀_seq, expArrEps, gpPred p,
    Γ, 1 / 2, 2, 1, q, 1, hB1, hB2, hB3,
    (assumptionB4_def p α 1 q 1).mpr ⟨one_pos, fun _ _ ↦ rfl⟩,
    pLog_two_cards_mem_realisticPatterns.mono (fun _ h ↦ h.1), fun htend ↦ ?_⟩
  let E₁ : ℕ → Set gpOmega := fun n ↦
    {ω | (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gpPred p n i ω‖ ^ 2 ≤ 8 * (p n : ℝ)}
  let E₃ : ℕ → Set gpOmega := fun n ↦
    {ω | Real.sqrt (n : ℝ) / 2 ≤ |∑ i : Fin n, ω (i.1, 1)|}
  have hq_bd_ev : ∀ᶠ n : ℕ in atTop,
      (α n) ^ (2 + (1 : ℝ)) * Real.log (p n : ℝ) ≤ (n : ℝ) / 128 := by
    filter_upwards [((assumptionB1_def p α 1).mp hB1).2.2.2.bound
        (by norm_num : (0 : ℝ) < 1 / 128), eventually_ge_atTop 1] with n h _
    have hp2 : (2 : ℝ) ≤ p n := by exact_mod_cast pLog_ge_two n
    have hlogp : 0 ≤ Real.log (p n : ℝ) := Real.log_nonneg (by linarith)
    have ha3_nn : 0 ≤ (α n) ^ (2 + (1 : ℝ)) :=
      Real.rpow_nonneg (zero_le_one.trans (alphaLog_ge_one n)) _
    rw [Real.norm_of_nonneg (mul_nonneg ha3_nn hlogp),
      Real.norm_of_nonneg (Nat.cast_nonneg n)] at h
    linarith
  have hev : ∀ᶠ n : ℕ in atTop, 1024 ≤ n ∧
      (32 * (n : ℝ) ^ 3 ≤ Real.exp (n : ℝ) ∧ 10240 * (n : ℝ) ^ 4 ≤ Real.exp (n : ℝ) ∧
        512 * (n : ℝ) ^ 7 ≤ Real.exp (2 * (n : ℝ))) ∧
      (α n) ^ (2 + (1 : ℝ)) * Real.log (p n : ℝ) ≤ (n : ℝ) / 128 ∧
      (trueSupport (embedTrueCoeffs β₀_seq (p n)) ∈ realisticPatterns n (p n) 1 ∧
        ({⟨0, by have := pLog_ge_two n; dsimp [p]; omega⟩,
          ⟨1, by dsimp [p]; exact pLog_ge_two n⟩} : Finset (Fin (p n))) ∈
            realisticPatterns n (p n) 1) ∧
      gpMeasure.real (E₁ n)ᶜ < 1 / 4 ∧
      3 / 4 < gpMeasure.real {ω | 1 / 2 <
        realisticSpikeSlabProb (α n) 1 (q n) 1 (fun i ↦ gpPred p n i ω)
          (fun i ↦ linearModelResponse (gpPred p n) (embedTrueCoeffs β₀_seq (p n))
            (expArrEps n) i ω) (trueSupport (embedTrueCoeffs β₀_seq (p n)))} := by
    filter_upwards [eventually_ge_atTop 1024, exp_array_tail_poly_bounds, hq_bd_ev,
      pLog_two_cards_mem_realisticPatterns,
      (eOne_compl_tendsto_zero hA2).eventually (gt_mem_nhds (by norm_num : (1 / 4 : ℝ) > 0)),
      htend.eventually (lt_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1))] with
        n hn hpoly hqb hpat he1 hp
    exact ⟨hn, hpoly, hqb, ⟨hpat.1.1, hpat.2⟩, he1, hp⟩
  rcases hev.exists with ⟨n, hn1024, ⟨ha32, ha10240, ha512⟩, hq_bd, ⟨hs₀_mem, hs₁_mem⟩,
    hE1_lt, hP_lt⟩
  have hn1 : 1 ≤ n := by omega
  have hn4 : 4 ≤ n := by omega
  have hn6 : 6 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hp2 : 2 ≤ p n := pLog_ge_two n; have hp1 : 1 ≤ p n := by omega
  have hE3_prob : 1 / 2 ≤ gpMeasure.real (E₃ n) := by
    let f : gpOmega → ℝ := fun z ↦ (Real.sqrt (n : ℝ))⁻¹ * ∑ i : Fin n, z (i.1, 1)
    have hf : Measurable f :=
      (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply (i.1, 1)).const_mul _
    have hpre : f ⁻¹' {x : ℝ | 1 / 2 ≤ |x|} = E₃ n := by
      ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, f, E₃]
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_mul_eq_div,
        le_div_iff₀ (Real.sqrt_pos.mpr hn_pos)]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [← hpre, measureReal_def,
      ← Measure.map_apply hf (measurableSet_le measurable_const continuous_abs.measurable),
      (xIID_hasLaw_sum_coord (p := p) hn1 hp2).map_eq, ← measureReal_def]
    exact gaussianReal_abs_ge_half
  have hgood_prob : 1 / 4 < gpMeasure.real (E₁ n ∩ E₃ n) := by
    have hsub : E₃ n ⊆ (E₁ n ∩ E₃ n) ∪ (E₁ n)ᶜ := fun ω h3 ↦ by
      by_cases h1 : ω ∈ E₁ n <;> [exact Or.inl ⟨h1, h3⟩; exact Or.inr h1]
    linarith [measureReal_mono (μ := gpMeasure) hsub (measure_ne_top gpMeasure _),
      measureReal_union_le (μ := gpMeasure) (E₁ n ∩ E₃ n) (E₁ n)ᶜ]
  set A : Set gpOmega := {ω | 1 / 2 < realisticSpikeSlabProb (α n) 1 (q n) 1
    (fun i ↦ gpPred p n i ω) (fun i ↦ linearModelResponse (gpPred p n)
      (embedTrueCoeffs β₀_seq (p n)) (expArrEps n) i ω)
    (trueSupport (embedTrueCoeffs β₀_seq (p n)))}
  have hdisj_bad : E₁ n ∩ E₃ n ⊆ Aᶜ := by
    intro ω ⟨hE1, hE3⟩ hgt
    rw [Set.mem_ofPred_eq] at hgt
    have hrat := spikeSlab_two_coord_weight_ratio hn4 hn1024 (alphaLog_ge_one n)
      (alphaLog_le_nat n hn4) ha32 ha10240 ha512 hq_bd hp2 (fun i ↦ gpPred p n i ω)
      (fun i j ↦ coord_le_eight_mul_of_eOne hn1 (pLog_le_four_nat hn6) hE1 i j)
      (by simp only [gpPred_apply]; exact hE3)
    let Xω : Fin n → EuclideanSpace ℝ (Fin (p n)) := fun i ↦ gpPred p n i ω
    let Yω : Fin n → ℝ := fun i ↦ ⟪Xω i, embedTrueCoeffs eZeroSeq (p n)⟫ + Real.exp (n : ℝ)
    have hY_eq : (fun i ↦ linearModelResponse (gpPred p n) (embedTrueCoeffs β₀_seq (p n))
        (expArrEps n) i ω) = Yω := funext fun i ↦ by
      rw [linearModelResponse_apply, expArrEps_apply]
    let s₀ : Finset (Fin (p n)) := {⟨0, hp1⟩}
    let s₁ : Finset (Fin (p n)) := {⟨0, hp1⟩, ⟨1, hp2⟩}
    have hs₀_eq : trueSupport (embedTrueCoeffs β₀_seq (p n)) = s₀ := trueSupport_eZero hp1
    have hs₀_mem' : s₀ ∈ realisticPatterns n (p n) 1 := hs₀_eq ▸ hs₀_mem
    have hne : s₀ ≠ s₁ := fun h ↦ by
      have hc := congrArg Finset.card h
      rw [Finset.card_singleton, Finset.card_pair (by simp [Fin.ext_iff])] at hc; omega
    have hα_pos : 0 < α n := zero_lt_one.trans_le (alphaLog_ge_one n)
    have hp_pos : (0 : ℝ) < p n := by exact_mod_cast hp1
    let w := spikeSlabPatternWeight (α n) 1 (q n) Xω Yω
    have hw_pos : ∀ s', 0 < w s' := fun s' ↦ spikeSlabPatternWeight_pos hn1 hα_pos one_pos
      (Real.rpow_pos_of_pos hp_pos _) (Real.rpow_lt_one_of_one_lt_of_neg
        (by exact_mod_cast hp2) (neg_neg_of_pos (Real.rpow_pos_of_pos hα_pos _))) Xω Yω s'
    have hsum_ge : w s₀ + w s₁ ≤ ∑ s' ∈ realisticPatterns n (p n) 1, w s' :=
      (Finset.sum_pair hne).symm.trans_le
        (Finset.sum_le_sum_of_subset_of_nonneg (fun s hs ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl <;> assumption) fun s' _ _ ↦ (hw_pos s').le)
    have hsum_pos : 0 < ∑ s' ∈ realisticPatterns n (p n) 1, w s' :=
      Finset.sum_pos (fun s' _ ↦ hw_pos s') ⟨s₀, hs₀_mem'⟩
    have hprob_le : realisticSpikeSlabProb (α n) 1 (q n) 1 Xω Yω s₀ ≤ 1 / 3 := by
      rw [realisticSpikeSlabProb_def, spikeSlabProbOn_def,
        ite_eq_left_iff.mpr fun h ↦ absurd hs₀_mem' h, div_le_iff₀ hsum_pos]
      linarith [hw_pos s₀]
    rw [hY_eq, hs₀_eq] at hgt; linarith
  have hE1_meas : MeasurableSet (E₁ n) := by
    simp_rw [E₁, gpPred_def]
    exact measurableSet_le
      ((Finset.measurable_sum Finset.univ fun i _ ↦
        ((PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun (j : Fin (p n)) ↦
          measurable_pi_apply (i.1, j.1))).norm.pow_const 2).const_mul _) measurable_const
  have hE3_meas : MeasurableSet (E₃ n) := measurableSet_le measurable_const
    (continuous_abs.measurable.comp
      (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply (i.1, 1)))
  have hcompl : gpMeasure.real (E₁ n ∩ E₃ n)ᶜ = 1 - gpMeasure.real (E₁ n ∩ E₃ n) := by
    have hle1 : gpMeasure (E₁ n ∩ E₃ n) ≤ 1 :=
      (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    rw [measureReal_def, measure_compl (hE1_meas.inter hE3_meas) (measure_ne_top _ _),
      measure_univ, ENNReal.toReal_sub_of_le hle1 ENNReal.one_ne_top, ENNReal.toReal_one,
      ← measureReal_def]
  have hA_le :=
    (measureReal_mono (Set.subset_compl_comm.mp hdisj_bad) (measure_ne_top gpMeasure _)).trans_eq
      hcompl
  linarith

end Papers.arxiv_2412_05673
