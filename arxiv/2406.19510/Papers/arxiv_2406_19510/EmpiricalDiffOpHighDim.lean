module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bernard Akwei, Bobita Atkins, Rachel Bailey, Ashka Dalal, Natalie Dinin, Jonathan Kerby-White,
Tess McGuinness, Tonya Patricks, Luke Rogers, Genevieve Romanelli, Yiheng Su, Alexander Teplyaev,
"Convergence, optimization and stability of singular eigenmaps", arXiv:2406.19510v2 (2024-08-06),
https://arxiv.org/abs/2406.19510. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Density
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2406_19510.Defs

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2406_19510.EmpiricalDiffOp

/-!
# Multidimensional Central Limit Theorem and Bias Expansion for Empirical Difference Operators

Formalization of the multidimensional empirical difference operator central limit theorem
(`\label{thm2.4}`, L1154–1167) and asymptotic bias expansion (`\label{thm0.4}`,
L1170–1183) of Akwei et al., *Convergence, optimization and stability of singular eigenmaps*
(`arXiv:2406.19510v2`), isolated in `namespace Papers.arxiv_2406_19510` and proved under standard
Lean axioms.

## Main declarations

- **Multidimensional empirical difference operator CLT** (`\label{thm2.4}`, L1154–1167):
  `empiricalDiffOp_asympVar_eq`, `empiricalDiffOp_asympVar_nonneg`,
  `empiricalDiffOp_tendstoInDistribution_euclid`.
- **Multidimensional bias expansion & undersmoothed CLT** (`\label{thm0.4}`,
  L1170–1183): `empiricalLimitLaplacian`, `empiricalLimitLaplacian_def`,
  `empiricalLimitLaplacian_apply`, `empiricalLimitLaplacian_const`,
  `abs_meanEmpiricalDiffOp_sub_empiricalLimitLaplacian_le`,
  `meanEmpiricalDiffOp_sub_empiricalLimitLaplacian_isBigO`,
  `empiricalDiffOp_sub_empiricalLimitLaplacian_tendstoInDistribution_euclid`.

## Source correspondence

- `\label{thm2.4}` (L1154–1167): `empiricalDiffOp_tendstoInDistribution_euclid` (generalizes by
  omitting the unused undersmoothing hypothesis `n ε^{d+4} → 0` when centering at `D_ε f(p)`).
- `\label{delta}` and `\label{thm0.4}` (L1170–1183): `empiricalLimitLaplacian`,
  `abs_meanEmpiricalDiffOp_sub_empiricalLimitLaplacian_le`,
  `meanEmpiricalDiffOp_sub_empiricalLimitLaplacian_isBigO`, and combined corollary
  `empiricalDiffOp_sub_empiricalLimitLaplacian_tendstoInDistribution_euclid`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_19510

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

/-! ### 1. Euclidean Taylor Bounds, Kernel Decay, and Multidimensional CLT -/

section MultiDimTaylorAndDecay

private lemma kernel_japanese_bound {d : ℕ} {K : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ}
    (hα : 0 ≤ α)
    (hloc : ∀ R : ℝ, ∃ M : ℝ, ∀ t : EuclideanSpace ℝ (Fin d), ‖t‖ ≤ R → |K t| ≤ M)
    (hdec : K =O[cocompact (EuclideanSpace ℝ (Fin d))] (fun t ↦ ‖t‖ ^ (-α))) :
    ∃ C ≥ 0, ∀ t : EuclideanSpace ℝ (Fin d), |K t| ≤ C * (1 + ‖t‖) ^ (-α) := by
  obtain ⟨C₁, hC₁⟩ := isBigO_iff.mp hdec
  rw [Filter.Eventually,
    Metric.mem_cocompact_iff_closedBall_compl_subset (0 : EuclideanSpace ℝ (Fin d))] at hC₁
  obtain ⟨R₀, hR₀⟩ := hC₁
  set R₁ : ℝ := max 1 R₀
  obtain ⟨M, hM⟩ := hloc R₁
  refine ⟨max (|C₁| * 2 ^ α) (max 0 M * (1 + R₁) ^ α), by positivity, fun t ↦ ?_⟩
  by_cases ht : ‖t‖ ≤ R₁
  · have hpow : (1 + ‖t‖) ^ α ≤ (1 + R₁) ^ α := Real.rpow_le_rpow (by positivity) (by linarith) hα
    have hinv : 1 ≤ (1 + R₁) ^ α * (1 + ‖t‖) ^ (-α) := by
      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv,
        one_le_div (Real.rpow_pos_of_pos (by positivity) α)]
      exact hpow
    calc |K t| ≤ max 0 M := (hM t ht).trans (le_max_right 0 M)
      _ = max 0 M * 1 := (mul_one _).symm
      _ ≤ max 0 M * ((1 + R₁) ^ α * (1 + ‖t‖) ^ (-α)) :=
          mul_le_mul_of_nonneg_left hinv (le_max_left 0 M)
      _ = (max 0 M * (1 + R₁) ^ α) * (1 + ‖t‖) ^ (-α) := by ring
      _ ≤ max (|C₁| * 2 ^ α) (max 0 M * (1 + R₁) ^ α) * (1 + ‖t‖) ^ (-α) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _)
  · push Not at ht
    have ht_out : t ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀)ᶜ := by
      simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
      exact lt_of_le_of_lt (le_max_right 1 R₀) ht
    have hbound := hR₀ ht_out
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg t) _)] at hbound
    have ht_gt1 : 1 < ‖t‖ := lt_of_le_of_lt (le_max_left 1 R₀) ht
    have ht_pos : 0 < ‖t‖ := lt_trans zero_lt_one ht_gt1
    have hpow : (1 + ‖t‖) ^ α ≤ 2 ^ α * ‖t‖ ^ α :=
      (Real.rpow_le_rpow (by positivity) (by linarith) hα).trans_eq
        (Real.mul_rpow (by norm_num) ht_pos.le)
    have hinv : ‖t‖ ^ (-α) ≤ 2 ^ α * (1 + ‖t‖) ^ (-α) := by
      rw [Real.rpow_neg ht_pos.le, Real.rpow_neg (by positivity), ← div_eq_mul_inv, inv_eq_one_div,
        div_le_div_iff₀ (Real.rpow_pos_of_pos ht_pos α) (Real.rpow_pos_of_pos (by positivity) α)]
      linarith
    calc |K t| ≤ C₁ * ‖t‖ ^ (-α) := hbound
      _ ≤ |C₁| * ‖t‖ ^ (-α) :=
          mul_le_mul_of_nonneg_right (le_abs_self C₁) (Real.rpow_nonneg (norm_nonneg t) _)
      _ ≤ |C₁| * (2 ^ α * (1 + ‖t‖) ^ (-α)) := mul_le_mul_of_nonneg_left hinv (abs_nonneg C₁)
      _ = (|C₁| * 2 ^ α) * (1 + ‖t‖) ^ (-α) := by ring
      _ ≤ max (|C₁| * 2 ^ α) (max 0 M * (1 + R₁) ^ α) * (1 + ‖t‖) ^ (-α) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _)

private lemma integrable_kernel_pow_mul_norm_pow {d : ℕ} {K : EuclideanSpace ℝ (Fin d) → ℝ}
    {α : ℝ} (hK_meas : Measurable K) (hα : 0 ≤ α)
    (hloc : ∀ R : ℝ, ∃ M : ℝ, ∀ t : EuclideanSpace ℝ (Fin d), ‖t‖ ≤ R → |K t| ≤ M)
    (hdec : K =O[cocompact (EuclideanSpace ℝ (Fin d))] (fun t ↦ ‖t‖ ^ (-α)))
    (m k : ℕ) (hmk : (d : ℝ) + (k : ℝ) < (m : ℝ) * α) :
    Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦ |K (-t)| ^ m * ‖t‖ ^ k) volume := by
  obtain ⟨C, hC_nn, hC⟩ := kernel_japanese_bound hα hloc hdec
  have hint : Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖t‖) ^ (-((m : ℝ) * α - k))) volume :=
    integrable_one_add_norm (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (r := (m : ℝ) * α - k) (by rw [finrank_euclideanSpace_fin]; linarith)
  have hmeas : Measurable (fun t : EuclideanSpace ℝ (Fin d) ↦ |K (-t)| ^ m * ‖t‖ ^ k) :=
    ((continuous_abs.measurable.comp (hK_meas.comp measurable_neg)).pow_const m).mul
      (continuous_norm.measurable.pow_const k)
  refine (hint.const_mul (C ^ m)).mono' hmeas.aestronglyMeasurable (.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hKt : |K (-t)| ≤ C * (1 + ‖t‖) ^ (-α) := by simpa only [norm_neg] using hC (-t)
  have htk : ‖t‖ ^ k ≤ (1 + ‖t‖) ^ k := pow_le_pow_left₀ (norm_nonneg t) (by linarith) k
  calc |K (-t)| ^ m * ‖t‖ ^ k
      ≤ (C * (1 + ‖t‖) ^ (-α)) ^ m * (1 + ‖t‖) ^ k :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hKt m) htk (by positivity) (by positivity)
    _ = C ^ m * (((1 + ‖t‖) ^ (-α)) ^ m * (1 + ‖t‖) ^ (k : ℝ)) := by
        rw [mul_pow, mul_assoc, Real.rpow_natCast]
    _ = C ^ m * (1 + ‖t‖) ^ (-((m : ℝ) * α - k)) := by
        rw [← Real.rpow_natCast ((1 + ‖t‖) ^ (-α)) m, ← Real.rpow_mul (by positivity),
          ← Real.rpow_add (by positivity)]
        congr 2; ring

private lemma euclideanSpace_sum_single {d : ℕ} (t : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, t i • EuclideanSpace.single i (1 : ℝ) = t := by
  simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
    (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr t

private lemma fderiv_euclideanSpace_eq_sum {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (p t : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ f p t = ∑ i : Fin d, fderiv ℝ f p (EuclideanSpace.single i 1) * t i := by
  conv_lhs => rw [← euclideanSpace_sum_single t]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

private lemma iteratedFDeriv_two_euclideanSpace_eq_sum {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (p t : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ 2 f p ![t, t] =
      ∑ i : Fin d, ∑ j : Fin d,
        iteratedFDeriv ℝ 2 f p ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] *
          (t i * t j) := by
  have hbil : ∀ u v : EuclideanSpace ℝ (Fin d),
      iteratedFDeriv ℝ 2 f p ![u, v] = fderiv ℝ (fderiv ℝ f) p u v := fun u v ↦ by
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using
      iteratedFDeriv_two_apply f p ![u, v]
  rw [hbil]
  conv_lhs => arg 1; rw [← euclideanSpace_sum_single t]; rw [map_sum]
  rw [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_apply, smul_eq_mul]
  conv_lhs => arg 2; rw [← euclideanSpace_sum_single t]
  rw [map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, ← hbil]; ring

private lemma sum_sum_mul_integral_eq {d : ℕ} {c : Fin d → Fin d → ℝ}
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hint : ∀ i j : Fin d, Integrable (fun t ↦ w t * (t i * t j))
      volume) :
    ∑ i : Fin d, ∑ j : Fin d, c i j * ∫ t : EuclideanSpace ℝ (Fin d), w t * (t i * t j) =
      ∫ t : EuclideanSpace ℝ (Fin d), ∑ i : Fin d, ∑ j : Fin d, c i j * (w t * (t i * t j)) := by
  rw [MeasureTheory.integral_finsetSum _ fun i _ ↦
    MeasureTheory.integrable_finsetSum _ fun j _ ↦ (hint i j).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ (hint i j).const_mul _]
  exact Finset.sum_congr rfl fun j _ ↦ (integral_const_mul _ _).symm

private lemma abs_fderiv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (p t : E) : |fderiv ℝ f p t| ≤ ‖fderiv ℝ f p‖ * ‖t‖ := by
  simpa only [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (fderiv ℝ f p) t

private lemma abs_iteratedFDeriv_two_diag_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (p t : E) :
    |iteratedFDeriv ℝ 2 f p ![t, t]| ≤ ‖iteratedFDeriv ℝ 2 f p‖ * ‖t‖ ^ 2 := by
  have := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ 2 f p) ![t, t]
  simp only [Real.norm_eq_abs, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    ← sq] at this
  exact this

private lemma abs_sub_le_of_fderiv_bdd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {M₁ : ℝ} (hg : ContDiff ℝ 1 g) (hbdd : ∀ x, ‖fderiv ℝ g x‖ ≤ M₁) (p v : E) :
    |g (p + v) - g p| ≤ M₁ * ‖v‖ := by
  simpa only [Real.norm_eq_abs, add_sub_cancel_left] using
    Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ ↦ (hg.differentiable one_ne_zero) x)
      (fun x _ ↦ hbdd x) convex_univ (Set.mem_univ p) (Set.mem_univ (p + v))

private lemma taylor_order2_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {M₂ : ℝ} (hg : ContDiff ℝ 2 g)
    (hbdd : ∀ x, ‖iteratedFDeriv ℝ 2 g x‖ ≤ M₂) (p v : E) :
    |g (p + v) - g p - fderiv ℝ g p v| ≤ (M₂ / 2) * ‖v‖ ^ 2 := by
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hd1 : Differentiable ℝ (iteratedFDeriv ℝ 1 g) :=
    hg.differentiable_iteratedFDeriv (by norm_num)
  have hdg_cont : Continuous (fun s : ℝ ↦ fderiv ℝ g (p + s • v) v - fderiv ℝ g p v) := by
    have hcont1 : Continuous (fun s : ℝ ↦ iteratedFDeriv ℝ 1 g (p + s • v) ![v]) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ E) ℝ ![v]).continuous.comp
        (hd1.continuous.comp (continuous_const.add (continuous_id.smul continuous_const)))
    have heq : (fun s : ℝ ↦ fderiv ℝ g (p + s • v) v) =
        fun s ↦ iteratedFDeriv ℝ 1 g (p + s • v) ![v] :=
      funext fun s ↦ by rw [iteratedFDeriv_one_apply]; rfl
    exact (heq ▸ hcont1).sub continuous_const
  let ψ : ℝ → ℝ := fun s ↦ g (p + s • v) - g p - s * fderiv ℝ g p v
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt ψ (fderiv ℝ g (p + s • v) v - fderiv ℝ g p v) s := fun s _ ↦
    (((hg1 _).hasFDerivAt.comp_hasDerivAt s
      (by simpa using ((hasDerivAt_id s).smul_const v).const_add p)).sub_const _).sub
      (by simpa using (hasDerivAt_id s).mul_const (fderiv ℝ g p v))
  have hint : IntervalIntegrable (fun s : ℝ ↦ fderiv ℝ g (p + s • v) v - fderiv ℝ g p v) volume
      0 1 := hdg_cont.intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [ψ, one_smul, one_mul, zero_smul, add_zero, zero_mul, sub_self, sub_zero] at hftc
  rw [← hftc]
  calc |∫ s in (0 : ℝ)..1, (fderiv ℝ g (p + s • v) v - fderiv ℝ g p v)|
      = ‖∫ s in (0 : ℝ)..1, (fderiv ℝ g (p + s • v) v - fderiv ℝ g p v)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ s in (0 : ℝ)..1, ‖fderiv ℝ g (p + s • v) v - fderiv ℝ g p v‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ s in (0 : ℝ)..1, M₂ * ‖v‖ ^ 2 * s :=
        intervalIntegral.integral_mono_on zero_le_one hint.norm
          ((continuous_const.mul continuous_id).intervalIntegrable 0 1) fun s hs ↦ by
            have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ ↦ hd1 x)
              (fun x _ ↦ by rw [norm_fderiv_iteratedFDeriv]; exact hbdd x)
              convex_univ (Set.mem_univ p) (Set.mem_univ (p + s • v))
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1] at hmv
            have hle := ContinuousMultilinearMap.le_opNorm
              (iteratedFDeriv ℝ 1 g (p + s • v) - iteratedFDeriv ℝ 1 g p) ![v]
            simp only [Fin.prod_univ_one, Matrix.cons_val_zero, sub_apply,
              iteratedFDeriv_one_apply] at hle
            calc ‖fderiv ℝ g (p + s • v) v - fderiv ℝ g p v‖
                ≤ ‖iteratedFDeriv ℝ 1 g (p + s • v) - iteratedFDeriv ℝ 1 g p‖ * ‖v‖ := hle
              _ ≤ (M₂ * (s * ‖v‖)) * ‖v‖ := mul_le_mul_of_nonneg_right hmv (norm_nonneg v)
              _ = M₂ * ‖v‖ ^ 2 * s := by ring
    _ = (M₂ / 2) * ‖v‖ ^ 2 := by rw [intervalIntegral.integral_const_mul, integral_id]; ring

private lemma taylor_order3_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {M₃ : ℝ} (hf : ContDiff ℝ 3 f)
    (hbdd : ∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ M₃) (p v : E) :
    |f (p + v) - f p - fderiv ℝ f p v - (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 f p ![v, v]| ≤
      (M₃ / 6) * ‖v‖ ^ 3 := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hdg : Differentiable ℝ (fderiv ℝ f) :=
    ((contDiff_succ_iff_fderiv.mp (hf.of_le (by norm_num))).2.2).differentiable one_ne_zero
  have hd2 : Differentiable ℝ (iteratedFDeriv ℝ 2 f) :=
    hf.differentiable_iteratedFDeriv (by norm_num)
  let ψ' : ℝ → ℝ := fun s ↦
    fderiv ℝ f (p + s • v) v - fderiv ℝ f p v - s * iteratedFDeriv ℝ 2 f p ![v, v]
  let ψ'' : ℝ → ℝ := fun s ↦
    iteratedFDeriv ℝ 2 f (p + s • v) ![v, v] - iteratedFDeriv ℝ 2 f p ![v, v]
  have hderiv_ψ' : ∀ s : ℝ, HasDerivAt ψ' (ψ'' s) s := fun s ↦ by
    have hγ : HasDerivAt (fun u : ℝ ↦ p + u • v) v s := by
      simpa using ((hasDerivAt_id s).smul_const v).const_add p
    have h1 := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt s
      ((hdg _).hasFDerivAt.comp_hasDerivAt s hγ)
    have h1_eq : fderiv ℝ (fderiv ℝ f) (p + s • v) v v =
        iteratedFDeriv ℝ 2 f (p + s • v) ![v, v] := by
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using
        (iteratedFDeriv_two_apply f (p + s • v) ![v, v]).symm
    simp only [Function.comp_def, ContinuousLinearMap.apply_apply, h1_eq] at h1
    have hlin : HasDerivAt (fun u : ℝ ↦ u * iteratedFDeriv ℝ 2 f p ![v, v])
        (iteratedFDeriv ℝ 2 f p ![v, v]) s := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id s).mul_const (iteratedFDeriv ℝ 2 f p ![v, v])
    exact (h1.sub_const _).sub hlin
  have hψ''_cont : Continuous ψ'' :=
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![v, v]).continuous.comp
      (hd2.continuous.comp (continuous_const.add (continuous_id.smul continuous_const)))).sub
      continuous_const
  have hψ'_bound : ∀ s ∈ Icc (0 : ℝ) 1, ‖ψ' s‖ ≤ (M₃ / 2) * ‖v‖ ^ 3 * s ^ 2 := fun s hs ↦ by
    have hint_ψ'' : IntervalIntegrable ψ'' volume 0 s := hψ''_cont.intervalIntegrable 0 s
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ hderiv_ψ' u) hint_ψ''
    simp only [ψ', zero_smul, add_zero, sub_self, zero_mul, sub_zero] at hftc
    dsimp only [ψ']; rw [← hftc]
    calc ‖∫ u in (0 : ℝ)..s, ψ'' u‖
        ≤ ∫ u in (0 : ℝ)..s, ‖ψ'' u‖ := intervalIntegral.norm_integral_le_integral_norm hs.1
      _ ≤ ∫ u in (0 : ℝ)..s, M₃ * ‖v‖ ^ 3 * u :=
          intervalIntegral.integral_mono_on hs.1 hint_ψ''.norm
            ((continuous_const.mul continuous_id).intervalIntegrable 0 s) fun u hu ↦ by
              have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ ↦ hd2 x)
                (fun x _ ↦ by rw [norm_fderiv_iteratedFDeriv]; exact hbdd x)
                convex_univ (Set.mem_univ p) (Set.mem_univ (p + u • v))
              rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hu.1] at hmv
              have hle := ContinuousMultilinearMap.le_opNorm
                (iteratedFDeriv ℝ 2 f (p + u • v) - iteratedFDeriv ℝ 2 f p) ![v, v]
              simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
                sub_apply] at hle
              calc ‖ψ'' u‖
                  ≤ ‖iteratedFDeriv ℝ 2 f (p + u • v) - iteratedFDeriv ℝ 2 f p‖ *
                      (‖v‖ * ‖v‖) := hle
                _ ≤ (M₃ * (u * ‖v‖)) * (‖v‖ * ‖v‖) :=
                    mul_le_mul_of_nonneg_right hmv (mul_nonneg (norm_nonneg v) (norm_nonneg v))
                _ = M₃ * ‖v‖ ^ 3 * u := by ring
      _ = (M₃ / 2) * ‖v‖ ^ 3 * s ^ 2 := by
          rw [intervalIntegral.integral_const_mul, integral_id]; ring
  let ψ : ℝ → ℝ := fun s ↦
    f (p + s • v) - f p - s * fderiv ℝ f p v - (s ^ 2 / 2) * iteratedFDeriv ℝ 2 f p ![v, v]
  have hderiv_ψ : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt ψ (ψ' s) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ f (p + u • v)) (fderiv ℝ f (p + s • v) v) s :=
      (hf1 _).hasFDerivAt.comp_hasDerivAt s
        (by simpa using ((hasDerivAt_id s).smul_const v).const_add p)
    have h2 : HasDerivAt (fun u : ℝ ↦ u * fderiv ℝ f p v) (fderiv ℝ f p v) s := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id s).mul_const (fderiv ℝ f p v)
    have h3 : HasDerivAt (fun u : ℝ ↦ (u ^ 2 / 2) * iteratedFDeriv ℝ 2 f p ![v, v])
        (s * iteratedFDeriv ℝ 2 f p ![v, v]) s :=
      (by simpa [show (2 : ℝ) * s ^ (2 - 1) / 2 = s by ring] using
        (hasDerivAt_pow 2 s).div_const (2 : ℝ) : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) s s).mul_const
        _
    exact ((h1.sub_const _).sub h2).sub h3
  have hψ'_cont : Continuous ψ' :=
    (((hdg.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
      continuous_const).sub continuous_const).sub (continuous_id.mul continuous_const)
  have hint_ψ' : IntervalIntegrable ψ' volume 0 1 := hψ'_cont.intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_ψ hint_ψ'
  simp only [ψ, one_smul, one_mul, one_pow, zero_smul, add_zero, zero_mul,
    zero_pow two_ne_zero, zero_div, sub_self, sub_zero] at hftc
  rw [← hftc]
  calc |∫ s in (0 : ℝ)..1, ψ' s|
      = ‖∫ s in (0 : ℝ)..1, ψ' s‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ s in (0 : ℝ)..1, ‖ψ' s‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ s in (0 : ℝ)..1, (M₃ / 2) * ‖v‖ ^ 3 * s ^ 2 :=
        intervalIntegral.integral_mono_on zero_le_one hint_ψ'.norm
          ((continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 1) hψ'_bound
    _ = (M₃ / 6) * ‖v‖ ^ 3 := by rw [intervalIntegral.integral_const_mul, integral_pow]; ring

private lemma abs_sub_le_poly3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {M₃ : ℝ} (hf : ContDiff ℝ 3 f)
    (hbdd : ∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ M₃) (p v : E) :
    |f (p + v) - f p| ≤
      ‖fderiv ℝ f p‖ * ‖v‖ + (‖iteratedFDeriv ℝ 2 f p‖ / 2) * ‖v‖ ^ 2 + (M₃ / 6) * ‖v‖ ^ 3 := by
  have hrem := taylor_order3_bound hf hbdd p v
  have h1 := abs_fderiv_le f p v
  have h2 := abs_iteratedFDeriv_two_diag_le f p v
  have htri := abs_add_le
    (f (p + v) - f p - fderiv ℝ f p v - (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 f p ![v, v])
    (fderiv ℝ f p v + (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 f p ![v, v])
  have heq : (f (p + v) - f p - fderiv ℝ f p v - (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 f p ![v, v]) +
      (fderiv ℝ f p v + (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 f p ![v, v]) = f (p + v) - f p := by ring
  rw [heq] at htri
  have htri2 := abs_add_le (fderiv ℝ f p v) ((1 / 2 : ℝ) * iteratedFDeriv ℝ 2 f p ![v, v])
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri2
  linarith

/-- Coordinate expansion identity for the multidimensional asymptotic variance of empirical
difference operators: `g(p) ∑_{i,j} ∂_i f(p) ∂_j f(p) ∫ K(-t)² t_i t_j dt =
g(p) ∫ K(-t)² (Df(p)(t))² dt`. -/
theorem empiricalDiffOp_asympVar_eq {d : ℕ} {K g f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK_meas : Measurable K)
    (hK_locBdd : ∀ R : ℝ, ∃ M : ℝ, ∀ t : EuclideanSpace ℝ (Fin d), ‖t‖ ≤ R → |K t| ≤ M)
    (hK_decay : K =O[cocompact (EuclideanSpace ℝ (Fin d))] (fun t ↦ ‖t‖ ^ (-((d : ℝ) + 4))))
    (p : EuclideanSpace ℝ (Fin d)) :
    g p * ∑ i : Fin d, ∑ j : Fin d,
        fderiv ℝ f p (EuclideanSpace.single i 1) * fderiv ℝ f p (EuclideanSpace.single j 1) *
          ∫ t : EuclideanSpace ℝ (Fin d), K (-t) ^ 2 * (t i * t j) =
      g p * ∫ t : EuclideanSpace ℝ (Fin d), K (-t) ^ 2 * (fderiv ℝ f p t) ^ 2 := by
  congr 1
  have hint_ij : ∀ i j : Fin d,
      Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦ K (-t) ^ 2 * (t i * t j)) volume := by
    intro i j
    have hdom := integrable_kernel_pow_mul_norm_pow hK_meas (by positivity) hK_locBdd hK_decay 2 2
      (by push_cast; linarith)
    have hmeas : Measurable (fun t : EuclideanSpace ℝ (Fin d) ↦ K (-t) ^ 2 * (t i * t j)) :=
      ((hK_meas.comp measurable_neg).pow_const 2).mul
        (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable))
    refine hdom.mono' hmeas.aestronglyMeasurable (.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), ← sq_abs (K (-t))]
    have hi : |t i| ≤ ‖t‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le t i
    have hj : |t j| ≤ ‖t‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le t j
    calc |K (-t)| ^ 2 * (|t i| * |t j|)
        ≤ |K (-t)| ^ 2 * (‖t‖ * ‖t‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hi hj (abs_nonneg _) (norm_nonneg t)) (sq_nonneg _)
      _ = |K (-t)| ^ 2 * ‖t‖ ^ 2 := by ring
  rw [sum_sum_mul_integral_eq hint_ij]
  congr 1; funext t
  rw [fderiv_euclideanSpace_eq_sum]
  conv_rhs => arg 2; rw [sq]
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Nonnegativity of the multidimensional asymptotic variance of empirical difference operators. -/
theorem empiricalDiffOp_asympVar_nonneg {d : ℕ} {K g f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_nn : ∀ x, 0 ≤ g x) (hK_meas : Measurable K)
    (hK_locBdd : ∀ R : ℝ, ∃ M : ℝ, ∀ t : EuclideanSpace ℝ (Fin d), ‖t‖ ≤ R → |K t| ≤ M)
    (hK_decay : K =O[cocompact (EuclideanSpace ℝ (Fin d))] (fun t ↦ ‖t‖ ^ (-((d : ℝ) + 4))))
    (p : EuclideanSpace ℝ (Fin d)) :
    0 ≤ g p * ∑ i : Fin d, ∑ j : Fin d,
        fderiv ℝ f p (EuclideanSpace.single i 1) * fderiv ℝ f p (EuclideanSpace.single j 1) *
          ∫ t : EuclideanSpace ℝ (Fin d), K (-t) ^ 2 * (t i * t j) := by
  rw [empiricalDiffOp_asympVar_eq hK_meas hK_locBdd hK_decay p]
  exact mul_nonneg (hg_nn p) (integral_nonneg fun _ ↦ by positivity)

/-- Multidimensional central limit theorem for empirical difference operators on
`EuclideanSpace ℝ (Fin d)` centered at `meanEmpiricalDiffOp`. -/
theorem empiricalDiffOp_tendstoInDistribution_euclid {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {d : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {Z : Ω' → ℝ}
    {g K f : EuclideanSpace ℝ (Fin d) → ℝ} {ε : ℕ → ℝ} {p : EuclideanSpace ℝ (Fin d)}
    (hg_nn : ∀ x, 0 ≤ g x) (hg_cont : Continuous g) (hg_bdd : ∃ Mg, ∀ x, g x ≤ Mg)
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ j, HasLaw (X j) (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) P)
    (hK_meas : Measurable K)
    (hK_locBdd : ∀ R : ℝ, ∃ M : ℝ, ∀ t : EuclideanSpace ℝ (Fin d), ‖t‖ ≤ R → |K t| ≤ M)
    (hK_decay : K =O[cocompact (EuclideanSpace ℝ (Fin d))] (fun t ↦ ‖t‖ ^ (-((d : ℝ) + 4))))
    (hf : ContDiff ℝ 3 f) (hf₃_bdd : ∃ M₃, ∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ M₃)
    (hε_pos : ∀ n, 0 < ε n) (hε_zero : Tendsto ε atTop (𝓝 0))
    (hnε : Tendsto (fun (n : ℕ) ↦ (n : ℝ) * ε n ^ d) atTop atTop)
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √((n : ℝ) * ε n ^ (d + 2)) *
        (empiricalDiffOp d K (fun j : Fin n ↦ X j) (ε n) f p ω -
          meanEmpiricalDiffOp P d K (X 0) (ε n) f p))
      atTop
      (fun ω' ↦ √(g p * ∑ i : Fin d, ∑ j : Fin d,
          fderiv ℝ f p (EuclideanSpace.single i 1) * fderiv ℝ f p (EuclideanSpace.single j 1) *
            ∫ t : EuclideanSpace ℝ (Fin d), K (-t) ^ 2 * (t i * t j)) * Z ω')
      (fun _ ↦ P) P' := by
  rcases eq_or_ne d 0 with rfl | hd
  · have hzero : (fun (n : ℕ) ω ↦ √((n : ℝ) * ε n ^ (0 + 2)) *
        (empiricalDiffOp 0 K (fun j : Fin n ↦ X j) (ε n) f p ω -
          meanEmpiricalDiffOp P 0 K (X 0) (ε n) f p)) =
        fun _ _ ↦ ∑ _j ∈ Finset.range 0, (0 : ℝ) := by
      funext n ω
      have hf0 : ∀ x : EuclideanSpace ℝ (Fin 0), f x - f p = 0 := fun x ↦ by
        rw [Subsingleton.elim x p, sub_self]
      simp [empiricalDiffOp_apply, meanEmpiricalDiffOp_apply, hf0]
    have hZ0 : HasLaw (fun ω' ↦ √(g p * ∑ i : Fin 0, ∑ j : Fin 0,
        fderiv ℝ f p (EuclideanSpace.single i 1) * fderiv ℝ f p (EuclideanSpace.single j 1) *
          ∫ t : EuclideanSpace ℝ (Fin 0), K (-t) ^ 2 * (t i * t j)) * Z ω')
        (gaussianReal 0 0) P' := by
      have h0 : (⟨(0 : ℝ) ^ 2, sq_nonneg 0⟩ : ℝ≥0) = 0 := by ext; simp
      have hfun : (fun ω' ↦ √(g p * ∑ i : Fin 0, ∑ j : Fin 0,
          fderiv ℝ f p (EuclideanSpace.single i 1) * fderiv ℝ f p (EuclideanSpace.single j 1) *
            ∫ t : EuclideanSpace ℝ (Fin 0), K (-t) ^ 2 * (t i * t j)) * Z ω') =
          fun ω' ↦ (0 : ℝ) * Z ω' := by
        funext ω'; simp
      have hlaw := hasLaw_const_mul_gaussianReal hZ 0
      rw [h0] at hlaw
      rwa [hfun]
    rw [hzero]
    refine tendstoInDistribution_sum_of_lyapunov (δ := 2) (by norm_num)
      (fun _ _ _ ↦ aestronglyMeasurable_const) (fun _ _ _ ↦ integrable_const _)
      (by simp) (fun _ ↦ ?_) (fun _ _ _ ↦ by simp) (by simp) hZ0
    have : Subsingleton ↥(Finset.range 0) :=
      ⟨fun a _ ↦ (Finset.notMem_empty a.1 (by simpa using a.2)).elim⟩
    exact iIndepFun.of_subsingleton
  obtain ⟨M₃, hM₃_le⟩ := hf₃_bdd
  have hM₃ : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃_le p)
  set A₁ : ℝ := ‖fderiv ℝ f p‖
  set A₂ : ℝ := ‖iteratedFDeriv ℝ 2 f p‖ / 2
  set A₃ : ℝ := M₃ / 6
  set B : ℝ := A₁ + A₂ + A₃
  have hA₁ : 0 ≤ A₁ := norm_nonneg _
  have hA₂ : 0 ≤ A₂ := by positivity
  have hA₃ : 0 ≤ A₃ := by positivity
  have hB : 0 ≤ B := by positivity
  have hpoly : ∀ (r : ℝ), 0 < r → ∀ t : EuclideanSpace ℝ (Fin d),
      |f (p + r • t) - f p| ≤ (r * A₁ + r ^ 2 * A₂ + r ^ 3 * A₃) * (‖t‖ + ‖t‖ ^ 2 + ‖t‖ ^ 3) := by
    intro r hr t
    have h := abs_sub_le_poly3 hf hM₃_le p (r • t)
    rw [norm_smul, Real.norm_of_nonneg hr.le, mul_pow, mul_pow] at h
    have hnt := norm_nonneg t
    have hnt2 : 0 ≤ ‖t‖ ^ 2 := sq_nonneg _
    have hnt3 : 0 ≤ ‖t‖ ^ 3 := pow_nonneg hnt 3
    have hr1 : 0 ≤ r * A₁ := mul_nonneg hr.le hA₁
    have hr2 : 0 ≤ r ^ 2 * A₂ := mul_nonneg (sq_nonneg r) hA₂
    have hr3 : 0 ≤ r ^ 3 * A₃ := mul_nonneg (pow_nonneg hr.le 3) hA₃
    have hcross : r * A₁ * ‖t‖ + r ^ 2 * A₂ * ‖t‖ ^ 2 + r ^ 3 * A₃ * ‖t‖ ^ 3 ≤
        (r * A₁ + r ^ 2 * A₂ + r ^ 3 * A₃) * (‖t‖ + ‖t‖ ^ 2 + ‖t‖ ^ 3) := by
      nlinarith [mul_nonneg hr1 hnt2, mul_nonneg hr1 hnt3, mul_nonneg hr2 hnt,
        mul_nonneg hr2 hnt3, mul_nonneg hr3 hnt, mul_nonneg hr3 hnt2]
    dsimp only [A₁, A₂, A₃] at hcross ⊢
    linarith
  have hK1 : ∀ k : ℕ, k ≤ 3 →
      Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦ |K (-t)| * ‖t‖ ^ k) volume := fun k hk ↦ by
    have hk' : (k : ℝ) ≤ 3 := by exact_mod_cast hk
    simpa only [pow_one] using integrable_kernel_pow_mul_norm_pow hK_meas (by positivity)
      hK_locBdd hK_decay 1 k (by push_cast; linarith)
  have hK2 : ∀ k : ℕ, k ≤ 6 →
      Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦ |K (-t)| ^ 2 * ‖t‖ ^ k) volume := fun k hk ↦ by
    have hk' : (k : ℝ) ≤ 6 := by exact_mod_cast hk
    exact integrable_kernel_pow_mul_norm_pow hK_meas (by positivity) hK_locBdd hK_decay 2 k
      (by push_cast; linarith)
  have hK4 : ∀ k : ℕ, k ≤ 12 →
      Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦ |K (-t)| ^ 4 * ‖t‖ ^ k) volume := fun k hk ↦ by
    have hk' : (k : ℝ) ≤ 12 := by exact_mod_cast hk
    exact integrable_kernel_pow_mul_norm_pow hK_meas (by positivity) hK_locBdd hK_decay 4 k
      (by push_cast; linarith)
  have hK1_sum : Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
      |K (-t)| * (‖t‖ + ‖t‖ ^ 2 + ‖t‖ ^ 3)) volume := by
    have heq : (fun t : EuclideanSpace ℝ (Fin d) ↦ |K (-t)| * (‖t‖ + ‖t‖ ^ 2 + ‖t‖ ^ 3)) =
        fun t ↦ (|K (-t)| * ‖t‖ ^ 1 + |K (-t)| * ‖t‖ ^ 2) + |K (-t)| * ‖t‖ ^ 3 :=
      funext fun t ↦ by ring
    rw [heq]; exact ((hK1 1 (by omega)).add (hK1 2 (by omega))).add (hK1 3 le_rfl)
  have hK2_sum : Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
      |K (-t)| ^ 2 * (‖t‖ + ‖t‖ ^ 2 + ‖t‖ ^ 3) ^ 2) volume := by
    have heq : (fun t : EuclideanSpace ℝ (Fin d) ↦ |K (-t)| ^ 2 * (‖t‖ + ‖t‖ ^ 2 + ‖t‖ ^ 3) ^ 2) =
        fun t ↦ |K (-t)| ^ 2 * ‖t‖ ^ 2 + 2 * (|K (-t)| ^ 2 * ‖t‖ ^ 3) +
          3 * (|K (-t)| ^ 2 * ‖t‖ ^ 4) + 2 * (|K (-t)| ^ 2 * ‖t‖ ^ 5) +
          |K (-t)| ^ 2 * ‖t‖ ^ 6 := funext fun t ↦ by ring
    rw [heq]
    exact ((((hK2 2 (by omega)).add ((hK2 3 (by omega)).const_mul 2)).add
      ((hK2 4 (by omega)).const_mul 3)).add ((hK2 5 (by omega)).const_mul 2)).add (hK2 6 le_rfl)
  have hK4_sum : Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
      |K (-t)| ^ 4 * (‖t‖ + ‖t‖ ^ 2 + ‖t‖ ^ 3) ^ 4) volume := by
    have hdom : Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
        27 * ((|K (-t)| ^ 4 * ‖t‖ ^ 4 + |K (-t)| ^ 4 * ‖t‖ ^ 8) + |K (-t)| ^ 4 * ‖t‖ ^ 12))
        volume := (((hK4 4 (by omega)).add (hK4 8 (by omega))).add (hK4 12 le_rfl)).const_mul 27
    have hmeas : Measurable (fun t : EuclideanSpace ℝ (Fin d) ↦
        |K (-t)| ^ 4 * (‖t‖ + ‖t‖ ^ 2 + ‖t‖ ^ 3) ^ 4) :=
      ((continuous_abs.measurable.comp (hK_meas.comp measurable_neg)).pow_const 4).mul
        (((continuous_norm.add (continuous_norm.pow 2)).add (continuous_norm.pow 3)).pow
          4).measurable
    refine hdom.mono' hmeas.aestronglyMeasurable (.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h34 : (‖t‖ + ‖t‖ ^ 2 + ‖t‖ ^ 3) ^ 4 ≤ 27 * (‖t‖ ^ 4 + ‖t‖ ^ 8 + ‖t‖ ^ 12) := by
      have h1 : (‖t‖ + ‖t‖ ^ 2 + ‖t‖ ^ 3) ^ 2 ≤ 3 * (‖t‖ ^ 2 + ‖t‖ ^ 4 + ‖t‖ ^ 6) := by
        nlinarith [sq_nonneg (‖t‖ - ‖t‖ ^ 2), sq_nonneg (‖t‖ ^ 2 - ‖t‖ ^ 3),
          sq_nonneg (‖t‖ ^ 3 - ‖t‖)]
      have h2 : (‖t‖ ^ 2 + ‖t‖ ^ 4 + ‖t‖ ^ 6) ^ 2 ≤ 3 * (‖t‖ ^ 4 + ‖t‖ ^ 8 + ‖t‖ ^ 12) := by
        nlinarith [sq_nonneg (‖t‖ ^ 2 - ‖t‖ ^ 4), sq_nonneg (‖t‖ ^ 4 - ‖t‖ ^ 6),
          sq_nonneg (‖t‖ ^ 6 - ‖t‖ ^ 2)]
      have h3 : (‖t‖ + ‖t‖ ^ 2 + ‖t‖ ^ 3) ^ 4 ≤ (3 * (‖t‖ ^ 2 + ‖t‖ ^ 4 + ‖t‖ ^ 6)) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) h1 2
      nlinarith
    calc |K (-t)| ^ 4 * (‖t‖ + ‖t‖ ^ 2 + ‖t‖ ^ 3) ^ 4
        ≤ |K (-t)| ^ 4 * (27 * (‖t‖ ^ 4 + ‖t‖ ^ 8 + ‖t‖ ^ 12)) :=
          mul_le_mul_of_nonneg_left h34 (by positivity)
      _ = 27 * ((|K (-t)| ^ 4 * ‖t‖ ^ 4 + |K (-t)| ^ 4 * ‖t‖ ^ 8) + |K (-t)| ^ 4 * ‖t‖ ^ 12) := by
          ring
  rw [empiricalDiffOp_asympVar_eq hK_meas hK_locBdd hK_decay p]
  refine empiricalDiffOp_tendstoInDistribution_of_dominating (finrank_euclideanSpace_fin) hd
    hg_nn hg_cont hg_bdd hX_indep hX_law hK_meas hf.continuous
    ((hf.differentiable (by norm_num)) p) hε_pos hε_zero hnε hZ
    (fun n ↦ ⟨ε n * A₁ + ε n ^ 2 * A₂ + ε n ^ 3 * A₃, by have := hε_pos n; positivity,
      hpoly (ε n) (hε_pos n)⟩)
    ⟨B, hB, ?_⟩ hK1_sum hK2_sum hK4_sum
  filter_upwards [hε_zero.eventually (Iic_mem_nhds zero_lt_one)] with n hn1 t
  have hεn := hε_pos n
  have hε2 : ε n ^ 2 ≤ ε n := by nlinarith
  have hε3 : ε n ^ 3 ≤ ε n := by nlinarith
  have hle : ε n * A₁ + ε n ^ 2 * A₂ + ε n ^ 3 * A₃ ≤ B * ε n := by
    dsimp only [B]
    nlinarith [mul_le_mul_of_nonneg_right hε2 hA₂, mul_le_mul_of_nonneg_right hε3 hA₃]
  calc |f (p + ε n • t) - f p|
      ≤ (ε n * A₁ + ε n ^ 2 * A₂ + ε n ^ 3 * A₃) * (‖t‖ + ‖t‖ ^ 2 + ‖t‖ ^ 3) := hpoly (ε n) hεn t
    _ ≤ B * ε n * (‖t‖ + ‖t‖ ^ 2 + ‖t‖ ^ 3) := mul_le_mul_of_nonneg_right hle (by positivity)

end MultiDimTaylorAndDecay

/-! ### 2. Bias Expansion and Undersmoothed CLT -/

section BiasExpansion

/-- Limiting weighted second-order differential operator associated with a sampling density `g` and
kernel `K`:
`∑_{i,j} ∂_i f(p) ∂_j g(p) ∫ K(-t) t_i t_j dt + (g(p)/2) ∑_{i,j} ∂²_{i,j} f(p) ∫ K(-t) t_i t_j dt`.
-/
def empiricalLimitLaplacian (d : ℕ) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (g f : EuclideanSpace ℝ (Fin d) → ℝ) (p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ i : Fin d, ∑ j : Fin d,
    fderiv ℝ f p (EuclideanSpace.single i 1) * fderiv ℝ g p (EuclideanSpace.single j 1) *
      ∫ t : EuclideanSpace ℝ (Fin d), K (-t) * (t i * t j)) +
  (g p / 2) * ∑ i : Fin d, ∑ j : Fin d,
    iteratedFDeriv ℝ 2 f p ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] *
      ∫ t : EuclideanSpace ℝ (Fin d), K (-t) * (t i * t j)

/-- Definitional formula for `empiricalLimitLaplacian` as a function of the evaluation point. -/
lemma empiricalLimitLaplacian_def (d : ℕ) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (g f : EuclideanSpace ℝ (Fin d) → ℝ) :
    empiricalLimitLaplacian d K g f = fun p ↦
      (∑ i : Fin d, ∑ j : Fin d,
        fderiv ℝ f p (EuclideanSpace.single i 1) * fderiv ℝ g p (EuclideanSpace.single j 1) *
          ∫ t : EuclideanSpace ℝ (Fin d), K (-t) * (t i * t j)) +
      (g p / 2) * ∑ i : Fin d, ∑ j : Fin d,
        iteratedFDeriv ℝ 2 f p ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] *
          ∫ t : EuclideanSpace ℝ (Fin d), K (-t) * (t i * t j) := rfl

/-- Pointwise evaluation formula for `empiricalLimitLaplacian`. -/
@[simp, grind =]
lemma empiricalLimitLaplacian_apply (d : ℕ) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (g f : EuclideanSpace ℝ (Fin d) → ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    empiricalLimitLaplacian d K g f p =
      (∑ i : Fin d, ∑ j : Fin d,
        fderiv ℝ f p (EuclideanSpace.single i 1) * fderiv ℝ g p (EuclideanSpace.single j 1) *
          ∫ t : EuclideanSpace ℝ (Fin d), K (-t) * (t i * t j)) +
      (g p / 2) * ∑ i : Fin d, ∑ j : Fin d,
        iteratedFDeriv ℝ 2 f p ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] *
          ∫ t : EuclideanSpace ℝ (Fin d), K (-t) * (t i * t j) := rfl

/-- Constant functions are annihilated by `empiricalLimitLaplacian`. -/
lemma empiricalLimitLaplacian_const (d : ℕ) (K g : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    empiricalLimitLaplacian d K g (fun _ ↦ c) p = 0 := by
  have h2 : iteratedFDeriv ℝ 2 (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) p = 0 := by
    ext m; rw [iteratedFDeriv_two_apply]; simp
  simp [h2]

private lemma integral_odd_eq_zero {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hodd : ∀ t, h (-t) = -h t) :
    ∫ t : EuclideanSpace ℝ (Fin d), h t ∂volume = 0 := by
  have hneg := integral_comp_neg_eq h
  simp_rw [hodd, integral_neg] at hneg
  linarith

private lemma continuous_iteratedFDeriv_two_diag {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun t : EuclideanSpace ℝ (Fin d) ↦ iteratedFDeriv ℝ 2 f p ![t, t]) := by
  have heq : (fun t : EuclideanSpace ℝ (Fin d) ↦ iteratedFDeriv ℝ 2 f p ![t, t]) =
      fun t ↦ fderiv ℝ (fderiv ℝ f) p t t := funext fun t ↦ by
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using
      iteratedFDeriv_two_apply f p ![t, t]
  rw [heq]; exact (fderiv ℝ (fderiv ℝ f) p).continuous.clm_apply continuous_id

private lemma empiricalLimitLaplacian_eq_integral {d : ℕ} {K g f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK_meas : Measurable K)
    (hK_locBdd : ∀ R : ℝ, ∃ M : ℝ, ∀ t : EuclideanSpace ℝ (Fin d), ‖t‖ ≤ R → |K t| ≤ M)
    (hK_decay : K =O[cocompact (EuclideanSpace ℝ (Fin d))] (fun t ↦ ‖t‖ ^ (-((d : ℝ) + 4))))
    (p : EuclideanSpace ℝ (Fin d)) :
    empiricalLimitLaplacian d K g f p =
      ∫ t : EuclideanSpace ℝ (Fin d),
        K (-t) * (fderiv ℝ f p t * fderiv ℝ g p t +
          (g p / 2) * iteratedFDeriv ℝ 2 f p ![t, t]) := by
  have hdom2 := integrable_kernel_pow_mul_norm_pow hK_meas (by positivity) hK_locBdd hK_decay 1 2
    (by push_cast; linarith)
  have hint_ij : ∀ i j : Fin d,
      Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦ K (-t) * (t i * t j)) volume := fun i j ↦ by
    have hmeas : Measurable (fun t : EuclideanSpace ℝ (Fin d) ↦ K (-t) * (t i * t j)) :=
      (hK_meas.comp measurable_neg).mul
        (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable))
    refine hdom2.mono' hmeas.aestronglyMeasurable (.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, pow_one]
    have hi : |t i| ≤ ‖t‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le t i
    have hj : |t j| ≤ ‖t‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le t j
    calc |K (-t)| * (|t i| * |t j|)
        ≤ |K (-t)| * (‖t‖ * ‖t‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hi hj (abs_nonneg _) (norm_nonneg t)) (abs_nonneg _)
      _ = |K (-t)| * ‖t‖ ^ 2 := by rw [sq]
  have h1 : (∑ i : Fin d, ∑ j : Fin d,
      fderiv ℝ f p (EuclideanSpace.single i 1) * fderiv ℝ g p (EuclideanSpace.single j 1) *
        ∫ t : EuclideanSpace ℝ (Fin d), K (-t) * (t i * t j)) =
      ∫ t : EuclideanSpace ℝ (Fin d), K (-t) * (fderiv ℝ f p t * fderiv ℝ g p t) := by
    rw [sum_sum_mul_integral_eq hint_ij]; congr 1; funext t
    rw [fderiv_euclideanSpace_eq_sum f, fderiv_euclideanSpace_eq_sum g, Finset.sum_mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : (g p / 2) * (∑ i : Fin d, ∑ j : Fin d,
      iteratedFDeriv ℝ 2 f p ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] *
        ∫ t : EuclideanSpace ℝ (Fin d), K (-t) * (t i * t j)) =
      ∫ t : EuclideanSpace ℝ (Fin d), K (-t) * ((g p / 2) * iteratedFDeriv ℝ 2 f p ![t, t]) := by
    rw [sum_sum_mul_integral_eq hint_ij, ← integral_const_mul]; congr 1; funext t
    rw [iteratedFDeriv_two_euclideanSpace_eq_sum, Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hint1 : Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
      K (-t) * (fderiv ℝ f p t * fderiv ℝ g p t)) volume :=
    (hdom2.const_mul (‖fderiv ℝ f p‖ * ‖fderiv ℝ g p‖)).mono'
      ((hK_meas.comp measurable_neg).mul
        ((fderiv ℝ f p).continuous.measurable.mul
          (fderiv ℝ g p).continuous.measurable)).aestronglyMeasurable (.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, pow_one]
        calc |K (-t)| * (|fderiv ℝ f p t| * |fderiv ℝ g p t|)
            ≤ |K (-t)| * ((‖fderiv ℝ f p‖ * ‖t‖) * (‖fderiv ℝ g p‖ * ‖t‖)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (abs_fderiv_le f p t) (abs_fderiv_le g p t) (abs_nonneg _)
                  (by positivity)) (abs_nonneg _)
          _ = ‖fderiv ℝ f p‖ * ‖fderiv ℝ g p‖ * (|K (-t)| * ‖t‖ ^ 2) := by ring)
  have hint2 : Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
      K (-t) * ((g p / 2) * iteratedFDeriv ℝ 2 f p ![t, t])) volume :=
    (hdom2.const_mul (|g p / 2| * ‖iteratedFDeriv ℝ 2 f p‖)).mono'
      ((hK_meas.comp measurable_neg).mul
        (measurable_const.mul (continuous_iteratedFDeriv_two_diag f p).measurable)
        |>.aestronglyMeasurable)
      (.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, pow_one]
        calc |K (-t)| * (|g p / 2| * |iteratedFDeriv ℝ 2 f p ![t, t]|)
            ≤ |K (-t)| * (|g p / 2| * (‖iteratedFDeriv ℝ 2 f p‖ * ‖t‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (abs_iteratedFDeriv_two_diag_le f p t) (abs_nonneg _))
                (abs_nonneg _)
          _ = |g p / 2| * ‖iteratedFDeriv ℝ 2 f p‖ * (|K (-t)| * ‖t‖ ^ 2) := by ring)
  rw [empiricalLimitLaplacian_apply, h1, h2, ← integral_add hint1 hint2]
  congr 1; funext t; ring

private lemma isBigO_rpow_neg_add_four_of_add_five {d : ℕ} {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : K =O[cocompact (EuclideanSpace ℝ (Fin d))] (fun t ↦ ‖t‖ ^ (-((d : ℝ) + 5)))) :
    K =O[cocompact (EuclideanSpace ℝ (Fin d))] (fun t ↦ ‖t‖ ^ (-((d : ℝ) + 4))) := by
  refine hK.trans (isBigO_iff.mpr ⟨1, ?_⟩)
  rw [Filter.Eventually,
    Metric.mem_cocompact_iff_closedBall_compl_subset (0 : EuclideanSpace ℝ (Fin d))]
  refine ⟨1, fun t ht ↦ ?_⟩
  simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at ht
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, one_mul,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg t) _)]
  exact Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)

/-- Quantitative `O(ε)` bias bound between `meanEmpiricalDiffOp` and `empiricalLimitLaplacian`
under an even locally bounded kernel `K(t) = O(‖t‖^{-(d+5)})`, `C²` density `g` bounded up to
second order, and `C³` function `f` with bounded third derivative. -/
theorem abs_meanEmpiricalDiffOp_sub_empiricalLimitLaplacian_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)}
    {g K f : EuclideanSpace ℝ (Fin d) → ℝ} {p : EuclideanSpace ℝ (Fin d)}
    (hg_nn : ∀ x, 0 ≤ g x) (hg : ContDiff ℝ 2 g)
    (hg_bdd : ∃ Mg₀ Mg₁ Mg₂, (∀ x, g x ≤ Mg₀) ∧ (∀ x, ‖fderiv ℝ g x‖ ≤ Mg₁) ∧
      (∀ x, ‖iteratedFDeriv ℝ 2 g x‖ ≤ Mg₂))
    (hX_law : HasLaw X (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) P)
    (hK_meas : Measurable K) (hK_even : ∀ t, K (-t) = K t)
    (hK_locBdd : ∀ R : ℝ, ∃ M : ℝ, ∀ t : EuclideanSpace ℝ (Fin d), ‖t‖ ≤ R → |K t| ≤ M)
    (hK_decay : K =O[cocompact (EuclideanSpace ℝ (Fin d))] (fun t ↦ ‖t‖ ^ (-((d : ℝ) + 5))))
    (hf : ContDiff ℝ 3 f) (hf₃_bdd : ∃ M₃, ∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ M₃) :
    ∃ C > 0, ∀ ε > 0,
      |meanEmpiricalDiffOp P d K X ε f p - empiricalLimitLaplacian d K g f p| ≤ C * ε := by
  obtain ⟨Mg₀, Mg₁, Mg₂, hMg₀_le, hMg₁_le, hMg₂_le⟩ := hg_bdd
  obtain ⟨M₃, hM₃_le⟩ := hf₃_bdd
  have hMg₀ : 0 ≤ Mg₀ := (hg_nn p).trans (hMg₀_le p)
  have hMg₁ : 0 ≤ Mg₁ := (norm_nonneg _).trans (hMg₁_le p)
  have hMg₂ : 0 ≤ Mg₂ := (norm_nonneg _).trans (hMg₂_le p)
  have hM₃ : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃_le p)
  have hK_dec4 := isBigO_rpow_neg_add_four_of_add_five hK_decay
  have hK1 : ∀ k : ℕ, k ≤ 3 →
      Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦ |K (-t)| * ‖t‖ ^ k) volume := fun k hk ↦ by
    have hk' : (k : ℝ) ≤ 3 := by exact_mod_cast hk
    simpa only [pow_one] using integrable_kernel_pow_mul_norm_pow hK_meas (by positivity)
      hK_locBdd hK_dec4 1 k (by push_cast; linarith)
  set K_coeff : ℝ :=
    ‖fderiv ℝ f p‖ * (Mg₂ / 2) + (‖iteratedFDeriv ℝ 2 f p‖ / 2) * Mg₁ + (M₃ / 6) * Mg₀
  set I₃ : ℝ := ∫ t : EuclideanSpace ℝ (Fin d), |K (-t)| * ‖t‖ ^ 3
  have hI₃_nn : 0 ≤ I₃ := integral_nonneg fun _ ↦ by positivity
  have hK_coeff_nn : 0 ≤ K_coeff := by positivity
  refine ⟨K_coeff * I₃ + 1, by positivity, fun ε hε ↦ ?_⟩
  have hmean_eq : meanEmpiricalDiffOp P d K X ε f p =
      ∫ t : EuclideanSpace ℝ (Fin d),
        K (-t) * ((f (p + ε • t) - f p) * g (p + ε • t) / ε ^ 2) := by
    rw [meanEmpiricalDiffOp_apply]
    have hφ_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
        K (ε⁻¹ • (p - x)) * (f x - f p)) :=
      (hK_meas.comp ((continuous_const_smul ε⁻¹).comp
        (continuous_const.sub continuous_id)).measurable).mul
        (hf.continuous.measurable.sub measurable_const)
    rw [integral_comp_withDensity hg.continuous.measurable.aemeasurable hg_nn hX_law hφ_meas]
    have hchg := integral_change_var_add p hε (fun t x ↦ g x * (K t * (f x - f p)))
    rw [finrank_euclideanSpace_fin] at hchg
    change (ε ^ (d + 2))⁻¹ *
      ∫ x, g x * (K (ε⁻¹ • (p - x)) * (f x - f p)) ∂volume = _
    rw [hchg, ← mul_assoc, ← integral_const_mul]
    congr 1; funext t; rw [pow_add]; field_simp [hε.ne']
  have hodd_zero : ∫ t : EuclideanSpace ℝ (Fin d),
      K (-t) * ((g p / ε) * fderiv ℝ f p t) ∂volume = 0 :=
    integral_odd_eq_zero fun t ↦ by rw [neg_neg, hK_even t, map_neg]; ring
  set rem : EuclideanSpace ℝ (Fin d) → ℝ := fun t ↦
    K (-t) * ((f (p + ε • t) - f p) * g (p + ε • t) / ε ^ 2 -
      (g p / ε) * fderiv ℝ f p t -
      (fderiv ℝ f p t * fderiv ℝ g p t + (g p / 2) * iteratedFDeriv ℝ 2 f p ![t, t]))
  have hrem_bound : ∀ t : EuclideanSpace ℝ (Fin d),
      |rem t| ≤ ε * K_coeff * (|K (-t)| * ‖t‖ ^ 3) := fun t ↦ by
    set Rf : ℝ := f (p + ε • t) - f p - ε * fderiv ℝ f p t -
      (ε ^ 2 / 2) * iteratedFDeriv ℝ 2 f p ![t, t]
    set Rg : ℝ := g (p + ε • t) - g p - ε * fderiv ℝ g p t
    have hRf : |Rf| ≤ (M₃ / 6) * ε ^ 3 * ‖t‖ ^ 3 := by
      have h := taylor_order3_bound hf hM₃_le p (ε • t)
      have hsm1 : fderiv ℝ f p (ε • t) = ε * fderiv ℝ f p t := by rw [map_smul, smul_eq_mul]
      have hsm2 : iteratedFDeriv ℝ 2 f p ![ε • t, ε • t] =
          ε ^ 2 * iteratedFDeriv ℝ 2 f p ![t, t] := by
        have h1 : (![ε • t, ε • t] : Fin 2 → EuclideanSpace ℝ (Fin d)) =
            fun i ↦ ε • (![t, t] i) := by ext i; fin_cases i <;> rfl
        rw [h1, ContinuousMultilinearMap.map_smul_univ]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [hsm1, hsm2, norm_smul, Real.norm_of_nonneg hε.le, mul_pow] at h
      have : Rf = f (p + ε • t) - f p - ε * fderiv ℝ f p t -
          (1 / 2 : ℝ) * (ε ^ 2 * iteratedFDeriv ℝ 2 f p ![t, t]) := by dsimp only [Rf]; ring
      rw [this]; linarith
    have hRg : |Rg| ≤ (Mg₂ / 2) * ε ^ 2 * ‖t‖ ^ 2 := by
      have h := taylor_order2_bound hg hMg₂_le p (ε • t)
      rw [map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg hε.le, mul_pow] at h; linarith
    have hgd : |g (p + ε • t) - g p| ≤ Mg₁ * ε * ‖t‖ := by
      have h := abs_sub_le_of_fderiv_bdd (hg.of_le (by norm_num)) hMg₁_le p (ε • t)
      rw [norm_smul, Real.norm_of_nonneg hε.le] at h; linarith
    have halg : (f (p + ε • t) - f p) * g (p + ε • t) / ε ^ 2 -
        (g p / ε) * fderiv ℝ f p t -
        (fderiv ℝ f p t * fderiv ℝ g p t + (g p / 2) * iteratedFDeriv ℝ 2 f p ![t, t]) =
        fderiv ℝ f p t * Rg / ε +
        (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 f p ![t, t] * (g (p + ε • t) - g p) +
        Rf * g (p + ε • t) / ε ^ 2 := by
      have hfeq : f (p + ε • t) - f p =
          ε * fderiv ℝ f p t + (ε ^ 2 / 2) * iteratedFDeriv ℝ 2 f p ![t, t] + Rf := by
        dsimp only [Rf]; ring
      have hgeq : g (p + ε • t) = g p + ε * fderiv ℝ g p t + Rg := by dsimp only [Rg]; ring
      rw [hfeq]
      have : (ε * fderiv ℝ f p t + (ε ^ 2 / 2) * iteratedFDeriv ℝ 2 f p ![t, t] + Rf) *
          g (p + ε • t) =
          ε * fderiv ℝ f p t * (g p + ε * fderiv ℝ g p t + Rg) +
          (ε ^ 2 / 2) * iteratedFDeriv ℝ 2 f p ![t, t] * (g p + (g (p + ε • t) - g p)) +
          Rf * g (p + ε • t) := by nth_rw 1 [hgeq]; ring
      rw [this]; field_simp [hε.ne']; ring
    dsimp only [rem]; rw [halg, abs_mul]
    have ht1 : |fderiv ℝ f p t * Rg / ε| ≤ ‖fderiv ℝ f p‖ * (Mg₂ / 2) * ε * ‖t‖ ^ 3 := by
      rw [abs_div, abs_mul, abs_of_pos hε, div_le_iff₀ hε]
      calc |fderiv ℝ f p t| * |Rg|
          ≤ (‖fderiv ℝ f p‖ * ‖t‖) * ((Mg₂ / 2) * ε ^ 2 * ‖t‖ ^ 2) :=
            mul_le_mul (abs_fderiv_le f p t) hRg (abs_nonneg _) (by positivity)
        _ = ‖fderiv ℝ f p‖ * (Mg₂ / 2) * ε * ‖t‖ ^ 3 * ε := by ring
    have ht2 : |(1 / 2 : ℝ) * iteratedFDeriv ℝ 2 f p ![t, t] * (g (p + ε • t) - g p)| ≤
        (‖iteratedFDeriv ℝ 2 f p‖ / 2) * Mg₁ * ε * ‖t‖ ^ 3 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      calc (1 / 2 : ℝ) * |iteratedFDeriv ℝ 2 f p ![t, t]| * |g (p + ε • t) - g p|
          ≤ (1 / 2 : ℝ) * (‖iteratedFDeriv ℝ 2 f p‖ * ‖t‖ ^ 2) * (Mg₁ * ε * ‖t‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (abs_iteratedFDeriv_two_diag_le f p t)
              (by norm_num)) hgd (abs_nonneg _) (by positivity)
        _ = (‖iteratedFDeriv ℝ 2 f p‖ / 2) * Mg₁ * ε * ‖t‖ ^ 3 := by ring
    have ht3 : |Rf * g (p + ε • t) / ε ^ 2| ≤ (M₃ / 6) * Mg₀ * ε * ‖t‖ ^ 3 := by
      rw [abs_div, abs_mul, abs_of_pos (pow_pos hε 2), abs_of_nonneg (hg_nn _),
        div_le_iff₀ (pow_pos hε 2)]
      calc |Rf| * g (p + ε • t) ≤ ((M₃ / 6) * ε ^ 3 * ‖t‖ ^ 3) * Mg₀ :=
            mul_le_mul hRf (hMg₀_le _) (hg_nn _) (by positivity)
        _ = (M₃ / 6) * Mg₀ * ε * ‖t‖ ^ 3 * ε ^ 2 := by ring
    set u₁ : ℝ := fderiv ℝ f p t * Rg / ε
    set u₂ : ℝ := (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 f p ![t, t] * (g (p + ε • t) - g p)
    set u₃ : ℝ := Rf * g (p + ε • t) / ε ^ 2
    have htri : |u₁ + u₂ + u₃| ≤ |u₁| + |u₂| + |u₃| :=
      (abs_add_le (u₁ + u₂) u₃).trans (add_le_add (abs_add_le u₁ u₂) le_rfl)
    calc |K (-t)| * |u₁ + u₂ + u₃|
        ≤ |K (-t)| * (‖fderiv ℝ f p‖ * (Mg₂ / 2) * ε * ‖t‖ ^ 3 +
            (‖iteratedFDeriv ℝ 2 f p‖ / 2) * Mg₁ * ε * ‖t‖ ^ 3 +
            (M₃ / 6) * Mg₀ * ε * ‖t‖ ^ 3) :=
          mul_le_mul_of_nonneg_left (htri.trans (by linarith)) (abs_nonneg _)
      _ = ε * K_coeff * (|K (-t)| * ‖t‖ ^ 3) := by dsimp only [K_coeff]; ring
  have hrem_meas : Measurable rem :=
    (hK_meas.comp measurable_neg).mul
      ((((((hf.continuous.comp (continuous_const.add (continuous_const_smul ε))).measurable.sub
        measurable_const).mul
        (hg.continuous.comp (continuous_const.add (continuous_const_smul ε))).measurable).div_const
          _).sub (measurable_const.mul (fderiv ℝ f p).continuous.measurable)).sub
        (((fderiv ℝ f p).continuous.measurable.mul (fderiv ℝ g p).continuous.measurable).add
          (measurable_const.mul (continuous_iteratedFDeriv_two_diag f p).measurable)))
  have hrem_int : Integrable rem volume :=
    ((hK1 3 le_rfl).const_mul _).mono' hrem_meas.aestronglyMeasurable
      (.of_forall fun t ↦ by rw [Real.norm_eq_abs]; exact hrem_bound t)
  have hlin_int : Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
      K (-t) * ((g p / ε) * fderiv ℝ f p t)) volume :=
    ((hK1 1 (by omega)).const_mul (|g p / ε| * ‖fderiv ℝ f p‖)).mono'
      ((hK_meas.comp measurable_neg).mul
        (measurable_const.mul (fderiv ℝ f p).continuous.measurable)).aestronglyMeasurable
      (.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, pow_one]
        calc |K (-t)| * (|g p / ε| * |fderiv ℝ f p t|)
            ≤ |K (-t)| * (|g p / ε| * (‖fderiv ℝ f p‖ * ‖t‖)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (abs_fderiv_le f p t) (abs_nonneg _)) (abs_nonneg _)
          _ = |g p / ε| * ‖fderiv ℝ f p‖ * (|K (-t)| * ‖t‖) := by ring)
  have hquad_int : Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
      K (-t) * (fderiv ℝ f p t * fderiv ℝ g p t +
        (g p / 2) * iteratedFDeriv ℝ 2 f p ![t, t])) volume :=
    ((hK1 2 (by omega)).const_mul
      (‖fderiv ℝ f p‖ * ‖fderiv ℝ g p‖ + |g p / 2| * ‖iteratedFDeriv ℝ 2 f p‖)).mono'
      ((hK_meas.comp measurable_neg).mul
        (((fderiv ℝ f p).continuous.measurable.mul (fderiv ℝ g p).continuous.measurable).add
          (measurable_const.mul (continuous_iteratedFDeriv_two_diag f p).measurable))
        |>.aestronglyMeasurable)
      (.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have htri := abs_add_le (fderiv ℝ f p t * fderiv ℝ g p t)
          ((g p / 2) * iteratedFDeriv ℝ 2 f p ![t, t])
        rw [abs_mul, abs_mul] at htri
        calc |K (-t)| * |fderiv ℝ f p t * fderiv ℝ g p t +
                (g p / 2) * iteratedFDeriv ℝ 2 f p ![t, t]|
            ≤ |K (-t)| * ((‖fderiv ℝ f p‖ * ‖t‖) * (‖fderiv ℝ g p‖ * ‖t‖) +
                |g p / 2| * (‖iteratedFDeriv ℝ 2 f p‖ * ‖t‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (htri.trans (add_le_add (mul_le_mul (abs_fderiv_le f p t) (abs_fderiv_le g p t)
                  (abs_nonneg _) (by positivity))
                  (mul_le_mul_of_nonneg_left (abs_iteratedFDeriv_two_diag_le f p t)
                    (abs_nonneg _)))) (abs_nonneg _)
          _ = (‖fderiv ℝ f p‖ * ‖fderiv ℝ g p‖ + |g p / 2| * ‖iteratedFDeriv ℝ 2 f p‖) *
                (|K (-t)| * ‖t‖ ^ 2) := by ring)
  have hsplit : meanEmpiricalDiffOp P d K X ε f p - empiricalLimitLaplacian d K g f p =
      ∫ t : EuclideanSpace ℝ (Fin d), rem t := by
    rw [hmean_eq, empiricalLimitLaplacian_eq_integral (g := g) (f := f)
      hK_meas hK_locBdd hK_dec4 p]
    have hfun : (fun t : EuclideanSpace ℝ (Fin d) ↦
          K (-t) * ((f (p + ε • t) - f p) * g (p + ε • t) / ε ^ 2)) =
        fun t ↦ (rem t + K (-t) * ((g p / ε) * fderiv ℝ f p t)) +
          K (-t) * (fderiv ℝ f p t * fderiv ℝ g p t +
            (g p / 2) * iteratedFDeriv ℝ 2 f p ![t, t]) := funext fun t ↦ by dsimp only [rem]; ring
    have h12 : Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
        rem t + K (-t) * ((g p / ε) * fderiv ℝ f p t)) volume := hrem_int.add hlin_int
    rw [hfun, integral_add h12 hquad_int, integral_add hrem_int hlin_int,
      hodd_zero, add_zero, add_sub_cancel_right]
  rw [hsplit]
  calc |∫ t : EuclideanSpace ℝ (Fin d), rem t|
      = ‖∫ t : EuclideanSpace ℝ (Fin d), rem t‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ t : EuclideanSpace ℝ (Fin d), ‖rem t‖ := norm_integral_le_integral_norm rem
    _ ≤ ∫ t : EuclideanSpace ℝ (Fin d), ε * K_coeff * (|K (-t)| * ‖t‖ ^ 3) :=
        integral_mono hrem_int.norm ((hK1 3 le_rfl).const_mul _) fun t ↦ by
          rw [Real.norm_eq_abs]; exact hrem_bound t
    _ = (K_coeff * I₃) * ε := by rw [integral_const_mul]; dsimp only [I₃]; ring
    _ ≤ (K_coeff * I₃ + 1) * ε := by linarith

/-- Asymptotic `O(ε)` bias expansion `D_ε f(p) - Δ f(p) = O(ε)` as `ε → 0⁺`. -/
theorem meanEmpiricalDiffOp_sub_empiricalLimitLaplacian_isBigO {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)}
    {g K f : EuclideanSpace ℝ (Fin d) → ℝ} {p : EuclideanSpace ℝ (Fin d)}
    (hg_nn : ∀ x, 0 ≤ g x) (hg : ContDiff ℝ 2 g)
    (hg_bdd : ∃ Mg₀ Mg₁ Mg₂, (∀ x, g x ≤ Mg₀) ∧ (∀ x, ‖fderiv ℝ g x‖ ≤ Mg₁) ∧
      (∀ x, ‖iteratedFDeriv ℝ 2 g x‖ ≤ Mg₂))
    (hX_law : HasLaw X (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) P)
    (hK_meas : Measurable K) (hK_even : ∀ t, K (-t) = K t)
    (hK_locBdd : ∀ R : ℝ, ∃ M : ℝ, ∀ t : EuclideanSpace ℝ (Fin d), ‖t‖ ≤ R → |K t| ≤ M)
    (hK_decay : K =O[cocompact (EuclideanSpace ℝ (Fin d))] (fun t ↦ ‖t‖ ^ (-((d : ℝ) + 5))))
    (hf : ContDiff ℝ 3 f) (hf₃_bdd : ∃ M₃, ∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ M₃) :
    (fun ε : ℝ ↦ meanEmpiricalDiffOp P d K X ε f p - empiricalLimitLaplacian d K g f p)
      =O[𝓝[>] (0 : ℝ)] id := by
  obtain ⟨C, _, hC⟩ := abs_meanEmpiricalDiffOp_sub_empiricalLimitLaplacian_le
    hg_nn hg hg_bdd hX_law hK_meas hK_even hK_locBdd hK_decay hf hf₃_bdd
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  simpa only [Real.norm_eq_abs, id_eq, abs_of_pos hε] using hC ε hε

/-- Undersmoothed multidimensional central limit theorem: when `n ε(n)^d → ∞` and
`n ε(n)^{d+4} → 0`, centering `D_{ε(n),n} f(p)` directly at `empiricalLimitLaplacian d K g f p`
preserves the Gaussian limit. -/
theorem empiricalDiffOp_sub_empiricalLimitLaplacian_tendstoInDistribution_euclid {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {d : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {Z : Ω' → ℝ}
    {g K f : EuclideanSpace ℝ (Fin d) → ℝ} {ε : ℕ → ℝ} {p : EuclideanSpace ℝ (Fin d)}
    (hg_nn : ∀ x, 0 ≤ g x) (hg : ContDiff ℝ 2 g)
    (hg_bdd : ∃ Mg₀ Mg₁ Mg₂, (∀ x, g x ≤ Mg₀) ∧ (∀ x, ‖fderiv ℝ g x‖ ≤ Mg₁) ∧
      (∀ x, ‖iteratedFDeriv ℝ 2 g x‖ ≤ Mg₂))
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ j, HasLaw (X j) (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) P)
    (hK_meas : Measurable K) (hK_even : ∀ t, K (-t) = K t)
    (hK_locBdd : ∀ R : ℝ, ∃ M : ℝ, ∀ t : EuclideanSpace ℝ (Fin d), ‖t‖ ≤ R → |K t| ≤ M)
    (hK_decay : K =O[cocompact (EuclideanSpace ℝ (Fin d))] (fun t ↦ ‖t‖ ^ (-((d : ℝ) + 5))))
    (hf : ContDiff ℝ 3 f) (hf₃_bdd : ∃ M₃, ∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ M₃)
    (hε_pos : ∀ n, 0 < ε n) (hε_zero : Tendsto ε atTop (𝓝 0))
    (hnε : Tendsto (fun (n : ℕ) ↦ (n : ℝ) * ε n ^ d) atTop atTop)
    (hnε4 : Tendsto (fun (n : ℕ) ↦ (n : ℝ) * ε n ^ (d + 4)) atTop (𝓝 0))
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √((n : ℝ) * ε n ^ (d + 2)) *
        (empiricalDiffOp d K (fun j : Fin n ↦ X j) (ε n) f p ω -
          empiricalLimitLaplacian d K g f p))
      atTop
      (fun ω' ↦ √(g p * ∑ i : Fin d, ∑ j : Fin d,
          fderiv ℝ f p (EuclideanSpace.single i 1) * fderiv ℝ f p (EuclideanSpace.single j 1) *
            ∫ t : EuclideanSpace ℝ (Fin d), K (-t) ^ 2 * (t i * t j)) * Z ω')
      (fun _ ↦ P) P' := by
  obtain ⟨Mg₀, Mg₁, Mg₂, hMg₀_le, hMg₁_le, hMg₂_le⟩ := hg_bdd
  have hclt := empiricalDiffOp_tendstoInDistribution_euclid (p := p) hg_nn hg.continuous
    ⟨Mg₀, hMg₀_le⟩ hX_indep hX_law hK_meas hK_locBdd
    (isBigO_rpow_neg_add_four_of_add_five hK_decay) hf hf₃_bdd hε_pos hε_zero hnε hZ
  obtain ⟨C, _, hC⟩ := abs_meanEmpiricalDiffOp_sub_empiricalLimitLaplacian_le (p := p) hg_nn hg
    ⟨Mg₀, Mg₁, Mg₂, hMg₀_le, hMg₁_le, hMg₂_le⟩ (hX_law 0) hK_meas hK_even hK_locBdd hK_decay
    hf hf₃_bdd
  have hY_meas : ∀ n : ℕ, AEMeasurable (fun ω ↦ √((n : ℝ) * ε n ^ (d + 2)) *
      (empiricalDiffOp d K (fun j : Fin n ↦ X j) (ε n) f p ω -
        empiricalLimitLaplacian d K g f p)) P := fun n ↦ by
    have heq : (fun ω ↦ √((n : ℝ) * ε n ^ (d + 2)) *
        (empiricalDiffOp d K (fun j : Fin n ↦ X j) (ε n) f p ω -
          empiricalLimitLaplacian d K g f p)) =
        fun ω ↦ √((n : ℝ) * ε n ^ (d + 2)) *
          (empiricalDiffOp d K (fun j : Fin n ↦ X j) (ε n) f p ω -
            meanEmpiricalDiffOp P d K (X 0) (ε n) f p) +
          √((n : ℝ) * ε n ^ (d + 2)) *
            (meanEmpiricalDiffOp P d K (X 0) (ε n) f p - empiricalLimitLaplacian d K g f p) :=
      funext fun ω ↦ by ring
    rw [heq]; exact (hclt.forall_aemeasurable n).add aemeasurable_const
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hclt hY_meas fun η hη ↦ ?_
  have hbias_lim : Tendsto (fun (n : ℕ) ↦ C * √((n : ℝ) * ε n ^ (d + 4))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using
      (Real.continuous_sqrt.tendsto 0 |>.comp hnε4).const_mul C
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hbias_lim.eventually (gt_mem_nhds hη)] with n hn
  have hset : {ω : Ω | η ≤ dist
      (√((n : ℝ) * ε n ^ (d + 2)) *
        (empiricalDiffOp d K (fun j : Fin n ↦ X j) (ε n) f p ω -
          empiricalLimitLaplacian d K g f p))
      (√((n : ℝ) * ε n ^ (d + 2)) *
        (empiricalDiffOp d K (fun j : Fin n ↦ X j) (ε n) f p ω -
          meanEmpiricalDiffOp P d K (X 0) (ε n) f p))} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, Real.dist_eq]
    have hsub : √((n : ℝ) * ε n ^ (d + 2)) *
          (empiricalDiffOp d K (fun j : Fin n ↦ X j) (ε n) f p ω -
            empiricalLimitLaplacian d K g f p) -
        √((n : ℝ) * ε n ^ (d + 2)) *
          (empiricalDiffOp d K (fun j : Fin n ↦ X j) (ε n) f p ω -
            meanEmpiricalDiffOp P d K (X 0) (ε n) f p) =
        √((n : ℝ) * ε n ^ (d + 2)) *
          (meanEmpiricalDiffOp P d K (X 0) (ε n) f p - empiricalLimitLaplacian d K g f p) := by
      ring
    rw [hsub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hεn := hε_pos n
    have hsq : √((n : ℝ) * ε n ^ (d + 2)) * ε n = √((n : ℝ) * ε n ^ (d + 4)) :=
      calc √((n : ℝ) * ε n ^ (d + 2)) * ε n
          = √((n : ℝ) * ε n ^ (d + 2)) * √(ε n ^ 2) := by rw [Real.sqrt_sq hεn.le]
        _ = √((n : ℝ) * ε n ^ (d + 2) * ε n ^ 2) := (Real.sqrt_mul (by positivity) _).symm
        _ = √((n : ℝ) * ε n ^ (d + 4)) := by rw [mul_assoc, ← pow_add]
    calc √((n : ℝ) * ε n ^ (d + 2)) *
          |meanEmpiricalDiffOp P d K (X 0) (ε n) f p - empiricalLimitLaplacian d K g f p|
        ≤ √((n : ℝ) * ε n ^ (d + 2)) * (C * ε n) :=
          mul_le_mul_of_nonneg_left (hC (ε n) hεn) (Real.sqrt_nonneg _)
      _ = C * √((n : ℝ) * ε n ^ (d + 4)) := by rw [← hsq]; ring
      _ < η := hn
  rw [hset, measureReal_empty]

end BiasExpansion

end Papers.arxiv_2406_19510

end
