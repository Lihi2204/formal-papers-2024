/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David M. Ambrose, Milton C. Lopes Filho,
   Helena J. Nussenzveig Lopes, "Improved regularity and analyticity of Cannone-Karch solutions
   of the three-dimensional Navier-Stokes equations on the torus", arXiv:2402.01038,
   https://arxiv.org/abs/2402.01038, DOI: https://doi.org/10.1007/s00605-024-02012-7. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_01038.Existence

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Exponential Fourier Multipliers and Weighted Heat Semigroups on $X$

Formalization under standard Lean axioms of Claims 1 and 2 and Subsection 4.1 of
David M. Ambrose, Milton C. Lopes Filho, and Helena J. Nussenzveig Lopes, *Improved regularity and
analyticity of Cannone-Karch solutions of the three-dimensional Navier-Stokes equations on the
torus* (`arXiv:2402.01038v1`,
`improved-regularity-ns-pm_-_Lopes2.tex`).

## Main declarations

* `Papers.arxiv_2402_01038.claim_one_sqrt`, `Papers.arxiv_2402_01038.claim_one_linear`,
  `Papers.arxiv_2402_01038.claim_two_sqrt`, `Papers.arxiv_2402_01038.claim_two_linear`:
  exponential Fourier multiplier estimates (Claims 1 and 2) for the time weights $b(t) = \sqrt{t}$
  and $b(t) = \alpha t$ ($\alpha \in (0, 1)$).
* `Papers.arxiv_2402_01038.backwardExpOp`, `Papers.arxiv_2402_01038.backwardExpSqrt`,
  `Papers.arxiv_2402_01038.backwardExpLinear`: backward exponential damping operators
  $e^{-\mu b(t)|D|} : X \toL[\mathbb{C}] X$ of operator norm at most $1$.
* `Papers.arxiv_2402_01038.weightedLinearConstSqrt`,
  `Papers.arxiv_2402_01038.weightedLinearConstSqrt_def`,
  `Papers.arxiv_2402_01038.weightedLinearConstLinear`,
  `Papers.arxiv_2402_01038.weightedLinearConstLinear_def`,
  `Papers.arxiv_2402_01038.weightedHeatSqrt`, `Papers.arxiv_2402_01038.weightedHeatLinear`,
  `Papers.arxiv_2402_01038.norm_weightedHeatSqrt_le`,
  `Papers.arxiv_2402_01038.norm_weightedHeatLinear_le`,
  `Papers.arxiv_2402_01038.backwardExpSqrt_weightedHeatSqrt`,
  `Papers.arxiv_2402_01038.backwardExpLinear_weightedHeatLinear`: exponentially weighted heat
  semigroups into $X = \mathcal{PM}^2 \cap \mathcal{Z}^4$ and recovery of `heatSemigroupX`.

## Source correspondence

Anchored to `improved-regularity-ns-pm_-_Lopes2.tex`
(`arXiv:2402.01038v1`):
* Claim 1 (lines 457–467): `Papers.arxiv_2402_01038.claim_one_sqrt`,
  `Papers.arxiv_2402_01038.claim_one_linear`.
* Subsection 4.1 (`\label{linestanalyticity}`, lines 471–506):
  `Papers.arxiv_2402_01038.weightedHeatSqrt`, `Papers.arxiv_2402_01038.weightedHeatLinear`,
  `Papers.arxiv_2402_01038.norm_weightedHeatSqrt_le`,
  `Papers.arxiv_2402_01038.norm_weightedHeatLinear_le`.
* Claim 2 (lines 525–537): `Papers.arxiv_2402_01038.claim_two_sqrt`,
  `Papers.arxiv_2402_01038.claim_two_linear`.

## Formalization Notes

None.
-/

public section
noncomputable section
open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal NNReal

namespace Papers.arxiv_2402_01038

private theorem real_exp_neg_triple_le_one {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Real.exp (-a * b * c) ≤ 1 := by
  have hmul : 0 ≤ a * b * c := mul_nonneg (mul_nonneg ha hb) hc
  exact Real.exp_le_one_iff.2 (by linarith)

/-! ### 1. Exponential Multiplier Estimates (Claims 1 and 2) -/

/-- **Claim 1 (i)**: for $\mu \ge 0$, $t \ge 0$, and $k \in \mathbb{Z}^3$,
$e^{\mu \sqrt{t} |k| - \mu t |k|^2} \le e^{\mu / 2} e^{-\mu t |k|^2 / 2}$. -/
theorem claim_one_sqrt {μ t : ℝ} (hμ : 0 ≤ μ) (ht : 0 ≤ t) (k : Fin 3 → ℤ) :
    Real.exp (μ * Real.sqrt t * ‖Fourier.intVec k‖ - μ * t * ‖Fourier.intVec k‖ ^ 2) ≤
      Real.exp (μ / 2) * Real.exp (-μ * t * ‖Fourier.intVec k‖ ^ 2 / 2) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have ht_sq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht
  have hsq : μ / 2 + -μ * t * ‖Fourier.intVec k‖ ^ 2 / 2 -
      (μ / 2) * (Real.sqrt t * ‖Fourier.intVec k‖ - 1) ^ 2 =
      μ * Real.sqrt t * ‖Fourier.intVec k‖ - μ * t * ‖Fourier.intVec k‖ ^ 2 := by
    calc μ / 2 + -μ * t * ‖Fourier.intVec k‖ ^ 2 / 2 -
          (μ / 2) * (Real.sqrt t * ‖Fourier.intVec k‖ - 1) ^ 2
        = μ * Real.sqrt t * ‖Fourier.intVec k‖ -
            (μ / 2) * (Real.sqrt t ^ 2 + t) * ‖Fourier.intVec k‖ ^ 2 := by ring
      _ = μ * Real.sqrt t * ‖Fourier.intVec k‖ - μ * t * ‖Fourier.intVec k‖ ^ 2 := by
          rw [ht_sq]; ring
  have hnonneg : 0 ≤ (μ / 2) * (Real.sqrt t * ‖Fourier.intVec k‖ - 1) ^ 2 :=
    mul_nonneg (div_nonneg hμ zero_le_two) (sq_nonneg _)
  linarith

/-- **Claim 1 (ii)**: for $\alpha \in (0, 1)$, $\mu \ge 0$, $t \ge 0$, and $k \in \mathbb{Z}^3$,
$e^{\mu (\alpha t) |k| - \mu t |k|^2} \le e^{-(1 - \alpha) \mu t |k|^2}$. -/
theorem claim_one_linear {α μ t : ℝ} (hα0 : 0 ≤ α) (hμ : 0 ≤ μ) (ht : 0 ≤ t)
    (k : Fin 3 → ℤ) :
    Real.exp (μ * (α * t) * ‖Fourier.intVec k‖ - μ * t * ‖Fourier.intVec k‖ ^ 2) ≤
      Real.exp (-(1 - α) * μ * t * ‖Fourier.intVec k‖ ^ 2) := by
  refine Real.exp_le_exp.2 ?_
  by_cases hk : k = 0
  · subst hk; simp
  · have h1 : 1 ≤ ‖Fourier.intVec k‖ := Fourier.one_le_norm_intVec_of_ne_zero hk
    have hle : ‖Fourier.intVec k‖ ≤ ‖Fourier.intVec k‖ ^ 2 := by
      nlinarith [norm_nonneg (Fourier.intVec k)]
    have hmul : μ * (α * t) * ‖Fourier.intVec k‖ ≤ μ * (α * t) * ‖Fourier.intVec k‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hle (mul_nonneg hμ (mul_nonneg hα0 ht))
    linarith [show μ * (α * t) * ‖Fourier.intVec k‖ ^ 2 - μ * t * ‖Fourier.intVec k‖ ^ 2 =
      -(1 - α) * μ * t * ‖Fourier.intVec k‖ ^ 2 by ring]

private theorem sqrt_sub_sqrt_le_sqrt_sub {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Real.sqrt t - Real.sqrt s ≤ Real.sqrt (t - s) := by
  have hts : 0 ≤ t - s := sub_nonneg.2 hst
  have hsq : Real.sqrt t ^ 2 ≤ (Real.sqrt s + Real.sqrt (t - s)) ^ 2 := by
    rw [Real.sq_sqrt (hs.trans hst), add_sq, Real.sq_sqrt hs, Real.sq_sqrt hts]
    nlinarith [Real.sqrt_nonneg s, Real.sqrt_nonneg (t - s)]
  linarith [(abs_le_of_sq_le_sq' hsq (by positivity)).2]

/-- **Claim 2 (i)**: for $\mu \ge 0$, $0 \le s \le t$, and $k \in \mathbb{Z}^3$,
$e^{\mu \sqrt{t} |k| - \mu \sqrt{s} |k| - \mu (t - s) |k|^2} \le
e^{\mu / 2} e^{-\mu (t - s) |k|^2 / 2}$. -/
theorem claim_two_sqrt {μ s t : ℝ} (hμ : 0 ≤ μ) (hs : 0 ≤ s) (hst : s ≤ t) (k : Fin 3 → ℤ) :
    Real.exp (μ * Real.sqrt t * ‖Fourier.intVec k‖ - μ * Real.sqrt s * ‖Fourier.intVec k‖ -
        μ * (t - s) * ‖Fourier.intVec k‖ ^ 2) ≤
      Real.exp (μ / 2) * Real.exp (-μ * (t - s) * ‖Fourier.intVec k‖ ^ 2 / 2) := by
  have hdiff : Real.sqrt t - Real.sqrt s ≤ Real.sqrt (t - s) := sqrt_sub_sqrt_le_sqrt_sub hs hst
  have hmul : μ * (Real.sqrt t - Real.sqrt s) * ‖Fourier.intVec k‖ ≤
      μ * Real.sqrt (t - s) * ‖Fourier.intVec k‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff hμ) (norm_nonneg _)
  have hsub : μ * Real.sqrt t * ‖Fourier.intVec k‖ - μ * Real.sqrt s * ‖Fourier.intVec k‖ -
      μ * (t - s) * ‖Fourier.intVec k‖ ^ 2 ≤
      μ * Real.sqrt (t - s) * ‖Fourier.intVec k‖ - μ * (t - s) * ‖Fourier.intVec k‖ ^ 2 := by
    linarith [show μ * Real.sqrt t * ‖Fourier.intVec k‖ - μ * Real.sqrt s * ‖Fourier.intVec k‖ =
      μ * (Real.sqrt t - Real.sqrt s) * ‖Fourier.intVec k‖ by ring]
  exact (Real.exp_le_exp.2 hsub).trans (claim_one_sqrt hμ (sub_nonneg.2 hst) k)

/-- **Claim 2 (ii)**: for $\alpha \in (0, 1)$, $\mu \ge 0$, $0 \le s \le t$, and
$k \in \mathbb{Z}^3$,
$e^{\mu (\alpha t) |k| - \mu (\alpha s) |k| - \mu (t - s) |k|^2} \le
e^{-(1 - \alpha) \mu (t - s) |k|^2}$. -/
theorem claim_two_linear {α μ s t : ℝ} (hα0 : 0 ≤ α) (hμ : 0 ≤ μ) (hst : s ≤ t)
    (k : Fin 3 → ℤ) :
    Real.exp (μ * (α * t) * ‖Fourier.intVec k‖ - μ * (α * s) * ‖Fourier.intVec k‖ -
        μ * (t - s) * ‖Fourier.intVec k‖ ^ 2) ≤
      Real.exp (-(1 - α) * μ * (t - s) * ‖Fourier.intVec k‖ ^ 2) := by
  have heq : μ * (α * t) * ‖Fourier.intVec k‖ - μ * (α * s) * ‖Fourier.intVec k‖ -
      μ * (t - s) * ‖Fourier.intVec k‖ ^ 2 =
      μ * (α * (t - s)) * ‖Fourier.intVec k‖ - μ * (t - s) * ‖Fourier.intVec k‖ ^ 2 := by ring
  rw [heq]
  exact claim_one_linear hα0 hμ (sub_nonneg.2 hst) k

/-! ### 2. Backward Exponential Multiplier Operators on $X = \mathcal{PM}^2 \cap \mathcal{Z}^4$ -/

private def backwardExpRaw (r : ℝ → ℝ) (hr : ∀ t : ℝ, 0 ≤ t → 0 ≤ r t)
    (hr_cont : Continuous r) (F : SolutionSpaceX) : SolutionSpaceX where
  toFun t := Fourier.periodicExpNegAbsDDist (hr (t : ℝ) t.2) (F t)
  mem_pm := by
    refine ⟨fun t ↦ by simp, fun k ↦ ?_, ‖F.toSpaceTimePM‖, ?_⟩
    · have hexp : Continuous fun t : ℝ ↦ Real.exp (-r t * ‖Fourier.intVec k‖) := by fun_prop
      have heq : (fun t : ℝ ↦ Fourier.fourierCoeffDist
          (Fourier.periodicExpNegAbsDDist (hr (Real.toNNReal t : ℝ) (Real.toNNReal t).2)
            (F (Real.toNNReal t))) k) =
          fun t : ℝ ↦ Real.exp (-r (Real.toNNReal t : ℝ) * ‖Fourier.intVec k‖) •
            Fourier.fourierCoeffDist (F (Real.toNNReal t)) k := funext fun t ↦ by simp
      rw [heq]
      exact (hexp.comp
        (NNReal.continuous_coe.comp continuous_real_toNNReal)).aestronglyMeasurable.smul
        (F.toSpaceTimePM.aestronglyMeasurable_fourierCoeffDist k)
    · rintro _ ⟨k, hk, t, rfl⟩
      rw [Fourier.fourierCoeffDist_periodicExpNegAbsDDist, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le, mul_left_comm]
      have hexp_le : Real.exp (-r (t : ℝ) * ‖Fourier.intVec k‖) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [hr (t : ℝ) t.2, norm_nonneg (Fourier.intVec k)])
      exact (mul_le_of_le_one_left (by positivity) hexp_le).trans
        (F.toSpaceTimePM.mul_norm_fourierCoeff_le_norm hk t)
  mem_z := by
    refine ⟨fun t ↦ by simp, fun k hk ↦ ?_, ‖F.toSpaceTimeZ‖, ?_⟩
    · have hexp : Continuous fun t : ℝ ↦ Real.exp (-r t * ‖Fourier.intVec k‖) := by fun_prop
      have heq : (fun t : ℝ ↦ Fourier.fourierCoeffDist
          (Fourier.periodicExpNegAbsDDist (hr (Real.toNNReal t : ℝ) (Real.toNNReal t).2)
            (F (Real.toNNReal t))) k) =
          fun t : ℝ ↦ Real.exp (-r (Real.toNNReal t : ℝ) * ‖Fourier.intVec k‖) •
            Fourier.fourierCoeffDist (F (Real.toNNReal t)) k := funext fun t ↦ by simp
      rw [heq]
      have haes : AEStronglyMeasurable
          (fun t : ℝ ↦ Real.exp (-r (Real.toNNReal t : ℝ) * ‖Fourier.intVec k‖) •
            Fourier.fourierCoeffDist (F (Real.toNNReal t)) k)
          (volume.restrict (Ioi 0)) :=
        (hexp.comp
          (NNReal.continuous_coe.comp continuous_real_toNNReal)).aestronglyMeasurable.smul
          (F.toSpaceTimeZ.integrableOn_fourierCoeffDist hk).aestronglyMeasurable
      refine (F.toSpaceTimeZ.integrableOn_fourierCoeffDist hk).norm.mono' haes
        (Eventually.of_forall fun t ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp_le : Real.exp (-r (Real.toNNReal t : ℝ) * ‖Fourier.intVec k‖) ≤ 1 :=
        Real.exp_le_one_iff.2
          (by nlinarith [hr (Real.toNNReal t : ℝ) (Real.toNNReal t).2,
            norm_nonneg (Fourier.intVec k)])
      exact mul_le_of_le_one_left (norm_nonneg _) hexp_le
    · rintro _ ⟨k, hk, rfl⟩
      have h1 : IntegrableOn
          (fun t : ℝ ↦ ‖Fourier.intVec k‖ ^ (4 : ℝ) *
            ‖Fourier.fourierCoeffDist (F (Real.toNNReal t)) k‖) (Ioi 0) volume :=
        ((F.toSpaceTimeZ.integrableOn_fourierCoeffDist hk).norm).const_mul _
      refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ by positivity) h1
        (Eventually.of_forall fun t ↦ ?_)).trans
        (Fourier.integral_mul_norm_fourierCoeff_le_norm F.toSpaceTimeZ hk)
      dsimp only
      rw [Fourier.fourierCoeffDist_periodicExpNegAbsDDist, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le, mul_left_comm]
      have hexp_le : Real.exp (-r (Real.toNNReal t : ℝ) * ‖Fourier.intVec k‖) ≤ 1 :=
        Real.exp_le_one_iff.2
          (by nlinarith [hr (Real.toNNReal t : ℝ) (Real.toNNReal t).2,
            norm_nonneg (Fourier.intVec k)])
      exact mul_le_of_le_one_left (by positivity) hexp_le

private theorem fourierCoeffDist_backwardExpRaw (r : ℝ → ℝ) (hr : ∀ t : ℝ, 0 ≤ t → 0 ≤ r t)
    (hr_cont : Continuous r) (F : SolutionSpaceX) (t : NNReal) (k : Fin 3 → ℤ) :
    Fourier.fourierCoeffDist (backwardExpRaw r hr hr_cont F t) k =
      Real.exp (-r (t : ℝ) * ‖Fourier.intVec k‖) • Fourier.fourierCoeffDist (F t) k := by
  dsimp [backwardExpRaw]
  exact Fourier.fourierCoeffDist_periodicExpNegAbsDDist (hr (t : ℝ) t.2) (F t) k

private theorem norm_backwardExpRaw_le (r : ℝ → ℝ) (hr : ∀ t : ℝ, 0 ≤ t → 0 ≤ r t)
    (hr_cont : Continuous r) (F : SolutionSpaceX) :
    ‖backwardExpRaw r hr hr_cont F‖ ≤ ‖F‖ := by
  rw [norm_solutionSpaceX_eq, norm_solutionSpaceX_eq]
  have hpm : ‖(backwardExpRaw r hr hr_cont F).toSpaceTimePM‖ ≤ ‖F.toSpaceTimePM‖ :=
    (Fourier.norm_spaceTimePM_le_iff (norm_nonneg _)).2 fun k hk t ↦ by
      rw [Fourier.SpaceTimePMZ.coe_toSpaceTimePM, fourierCoeffDist_backwardExpRaw, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le, mul_left_comm]
      have hexp_le : Real.exp (-r (t : ℝ) * ‖Fourier.intVec k‖) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [hr (t : ℝ) t.2, norm_nonneg (Fourier.intVec k)])
      exact (mul_le_of_le_one_left (by positivity) hexp_le).trans
        (F.toSpaceTimePM.mul_norm_fourierCoeff_le_norm hk t)
  have hz : ‖(backwardExpRaw r hr hr_cont F).toSpaceTimeZ‖ ≤ ‖F.toSpaceTimeZ‖ :=
    (Fourier.norm_spaceTimeZ_le_iff (norm_nonneg _)).2 fun k hk ↦ by
      rw [Fourier.SpaceTimePMZ.coe_toSpaceTimeZ]
      have h1 : IntegrableOn
          (fun t : ℝ ↦ ‖Fourier.intVec k‖ ^ (4 : ℝ) *
            ‖Fourier.fourierCoeffDist (F (Real.toNNReal t)) k‖) (Ioi 0) volume :=
        ((F.toSpaceTimeZ.integrableOn_fourierCoeffDist hk).norm).const_mul _
      refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ by positivity) h1
        (Eventually.of_forall fun t ↦ ?_)).trans
        (Fourier.integral_mul_norm_fourierCoeff_le_norm F.toSpaceTimeZ hk)
      dsimp only
      rw [fourierCoeffDist_backwardExpRaw, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le, mul_left_comm]
      have hexp_le : Real.exp (-r (Real.toNNReal t : ℝ) * ‖Fourier.intVec k‖) ≤ 1 :=
        Real.exp_le_one_iff.2
          (by nlinarith [hr (Real.toNNReal t : ℝ) (Real.toNNReal t).2,
            norm_nonneg (Fourier.intVec k)])
      exact mul_le_of_le_one_left (by positivity) hexp_le
  exact add_le_add hpm hz

/-- Continuous $\mathbb{C}$-linear backward exponential multiplier operator
$(E_r F)(t) = e^{-r(t)|D|} F(t)$ on `SolutionSpaceX` for any continuous weight $r(t) \ge 0$. -/
def backwardExpOp (r : ℝ → ℝ) (hr : ∀ t : ℝ, 0 ≤ t → 0 ≤ r t) (hr_cont : Continuous r) :
    SolutionSpaceX →L[ℂ] SolutionSpaceX :=
  LinearMap.mkContinuous
    { toFun := backwardExpRaw r hr hr_cont
      map_add' := fun F G ↦ Fourier.SpaceTimePMZ.ext <| funext fun t ↦
        Fourier.PeriodicDist.ext_fourierCoeff fun k ↦ by
          change Fourier.fourierCoeffDist (backwardExpRaw r hr hr_cont (F + G) t) k =
            Fourier.fourierCoeffDist ((backwardExpRaw r hr hr_cont F +
              backwardExpRaw r hr hr_cont G) t) k
          rw [Fourier.SpaceTimePMZ.add_apply, Fourier.fourierCoeffDist_add,
            fourierCoeffDist_backwardExpRaw, fourierCoeffDist_backwardExpRaw,
            fourierCoeffDist_backwardExpRaw, Fourier.SpaceTimePMZ.add_apply,
            Fourier.fourierCoeffDist_add, smul_add]
      map_smul' := fun c F ↦ Fourier.SpaceTimePMZ.ext <| funext fun t ↦
        Fourier.PeriodicDist.ext_fourierCoeff fun k ↦ by
          change Fourier.fourierCoeffDist (backwardExpRaw r hr hr_cont (c • F) t) k =
            Fourier.fourierCoeffDist ((c • backwardExpRaw r hr hr_cont F) t) k
          rw [Fourier.SpaceTimePMZ.smul_apply, Fourier.fourierCoeffDist_smul,
            fourierCoeffDist_backwardExpRaw, fourierCoeffDist_backwardExpRaw,
            Fourier.SpaceTimePMZ.smul_apply, Fourier.fourierCoeffDist_smul, smul_comm] }
    1 fun F ↦ by simpa using norm_backwardExpRaw_le r hr hr_cont F

/-- Fourier coefficient formula for `backwardExpOp`. -/
@[simp, grind =]
theorem fourierCoeffDist_backwardExpOp (r : ℝ → ℝ) (hr : ∀ t : ℝ, 0 ≤ t → 0 ≤ r t)
    (hr_cont : Continuous r) (F : SolutionSpaceX) (t : NNReal) (k : Fin 3 → ℤ) :
    Fourier.fourierCoeffDist (backwardExpOp r hr hr_cont F t) k =
      Real.exp (-r (t : ℝ) * ‖Fourier.intVec k‖) • Fourier.fourierCoeffDist (F t) k := by
  unfold backwardExpOp
  simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact fourierCoeffDist_backwardExpRaw r hr hr_cont F t k

/-- Norm contractivity `‖backwardExpOp ... F‖ ≤ ‖F‖`. -/
theorem norm_backwardExpOp_le (r : ℝ → ℝ) (hr : ∀ t : ℝ, 0 ≤ t → 0 ≤ r t)
    (hr_cont : Continuous r) (F : SolutionSpaceX) :
    ‖backwardExpOp r hr hr_cont F‖ ≤ ‖F‖ :=
  norm_backwardExpRaw_le r hr hr_cont F

/-- Backward exponential multiplier $e^{-\mu \sqrt{t} |D|}$ on `SolutionSpaceX`. -/
def backwardExpSqrt {μ : ℝ} (hμ : 0 ≤ μ) : SolutionSpaceX →L[ℂ] SolutionSpaceX :=
  backwardExpOp (fun t ↦ μ * Real.sqrt t)
    (fun _ _ ↦ mul_nonneg hμ (Real.sqrt_nonneg _)) (by fun_prop)

/-- Fourier coefficient formula for `backwardExpSqrt`. -/
@[simp, grind =]
theorem fourierCoeffDist_backwardExpSqrt {μ : ℝ} (hμ : 0 ≤ μ) (F : SolutionSpaceX)
    (t : NNReal) (k : Fin 3 → ℤ) :
    Fourier.fourierCoeffDist (backwardExpSqrt hμ F t) k =
      Real.exp (-(μ * Real.sqrt (t : ℝ)) * ‖Fourier.intVec k‖) •
        Fourier.fourierCoeffDist (F t) k :=
  fourierCoeffDist_backwardExpOp _ _ _ F t k

/-- Norm contractivity `‖backwardExpSqrt hμ F‖ ≤ ‖F‖`. -/
theorem norm_backwardExpSqrt_le {μ : ℝ} (hμ : 0 ≤ μ) (F : SolutionSpaceX) :
    ‖backwardExpSqrt hμ F‖ ≤ ‖F‖ :=
  norm_backwardExpOp_le _ _ _ F

/-- Backward exponential multiplier $e^{-\mu \alpha t |D|}$ on `SolutionSpaceX` ($\alpha \ge 0$). -/
def backwardExpLinear {μ α : ℝ} (hμ : 0 ≤ μ) (hα : 0 ≤ α) :
    SolutionSpaceX →L[ℂ] SolutionSpaceX :=
  backwardExpOp (fun t ↦ μ * (α * t))
    (fun _ ht ↦ mul_nonneg hμ (mul_nonneg hα ht)) (by fun_prop)

/-- Fourier coefficient formula for `backwardExpLinear`. -/
@[simp, grind =]
theorem fourierCoeffDist_backwardExpLinear {μ α : ℝ} (hμ : 0 ≤ μ) (hα : 0 ≤ α)
    (F : SolutionSpaceX) (t : NNReal) (k : Fin 3 → ℤ) :
    Fourier.fourierCoeffDist (backwardExpLinear hμ hα F t) k =
      Real.exp (-(μ * (α * (t : ℝ))) * ‖Fourier.intVec k‖) •
        Fourier.fourierCoeffDist (F t) k :=
  fourierCoeffDist_backwardExpOp _ _ _ F t k

/-- Norm contractivity `‖backwardExpLinear hμ hα F‖ ≤ ‖F‖`. -/
theorem norm_backwardExpLinear_le {μ α : ℝ} (hμ : 0 ≤ μ) (hα : 0 ≤ α) (F : SolutionSpaceX) :
    ‖backwardExpLinear hμ hα F‖ ≤ ‖F‖ :=
  norm_backwardExpOp_le _ _ _ F

/-! ### 3. Weighted Linear Heat Semigroup Operators on $X = \mathcal{PM}^2 \cap \mathcal{Z}^4$ -/

private def weightedHeatModeHat (μ : ℝ) (b : ℝ → ℝ) (v₀ : ZeroMeanVecPM3 2)
    (t : NNReal) (k : Fin 3 → ℤ) : Vec3C :=
  Real.exp (μ * b (t : ℝ) * ‖Fourier.intVec k‖ - μ * (t : ℝ) * ‖Fourier.intVec k‖ ^ 2) •
    Fourier.fourierCoeffDist v₀.toDist k

private theorem weightedHeat_pm_bound {μ C γ : ℝ} (hC : 0 < C) (hγ : 0 < γ) (b : ℝ → ℝ)
    (hdecay : ∀ (t : ℝ) (k : Fin 3 → ℤ), 0 ≤ t → k ≠ 0 →
      Real.exp (μ * b t * ‖Fourier.intVec k‖ - μ * t * ‖Fourier.intVec k‖ ^ 2) ≤
        C * Real.exp (-γ * t * ‖Fourier.intVec k‖ ^ 2))
    (v₀ : ZeroMeanVecPM3 2) {k : Fin 3 → ℤ} (hk : k ≠ 0) (t : NNReal) :
    ‖Fourier.intVec k‖ ^ (2 : ℝ) * ‖weightedHeatModeHat μ b v₀ t k‖ ≤ C * ‖v₀‖ := by
  dsimp [weightedHeatModeHat]
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_left_comm]
  have hexp_le : Real.exp (μ * b (t : ℝ) * ‖Fourier.intVec k‖ -
      μ * (t : ℝ) * ‖Fourier.intVec k‖ ^ 2) ≤ C :=
    (hdecay (t : ℝ) k t.2 hk).trans
      (mul_le_of_le_one_right hC.le (real_exp_neg_triple_le_one hγ.le t.2 (sq_nonneg _)))
  exact (mul_le_mul_of_nonneg_right hexp_le (by positivity)).trans
    (mul_le_mul_of_nonneg_left (Fourier.mul_norm_fourierCoeff_le_norm v₀ hk) hC.le)

private theorem weightedHeat_z4_bound {μ C γ : ℝ} (hC : 0 < C) (hγ : 0 < γ) (b : ℝ → ℝ)
    (hb_cont : Continuous b)
    (hdecay : ∀ (t : ℝ) (k : Fin 3 → ℤ), 0 ≤ t → k ≠ 0 →
      Real.exp (μ * b t * ‖Fourier.intVec k‖ - μ * t * ‖Fourier.intVec k‖ ^ 2) ≤
        C * Real.exp (-γ * t * ‖Fourier.intVec k‖ ^ 2))
    (v₀ : ZeroMeanVecPM3 2) {k : Fin 3 → ℤ} (hk : k ≠ 0) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖Fourier.intVec k‖ ^ (4 : ℝ) *
      ‖weightedHeatModeHat μ b v₀ (Real.toNNReal t) k‖) ≤
      Real.toNNReal ((C / γ) * ‖v₀‖) := by
  have hk_pos : 0 < ‖Fourier.intVec k‖ := Fourier.norm_intVec_pos_of_ne_zero hk
  have hk_sq : 0 < ‖Fourier.intVec k‖ ^ 2 := sq_pos_of_pos hk_pos
  have hneg : -(γ * ‖Fourier.intVec k‖ ^ 2) < 0 := neg_neg_of_pos (mul_pos hγ hk_sq)
  have hint_dom : IntegrableOn
      (fun t : ℝ ↦ (C * ‖Fourier.intVec k‖ ^ (4 : ℝ) * ‖Fourier.fourierCoeffDist v₀.toDist k‖) *
        Real.exp (-(γ * ‖Fourier.intVec k‖ ^ 2) * t)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi hneg 0).const_mul _
  have hmeas_lhs : AEStronglyMeasurable
      (fun t : ℝ ↦ ‖Fourier.intVec k‖ ^ (4 : ℝ) *
        ‖weightedHeatModeHat μ b v₀ (Real.toNNReal t) k‖) (volume.restrict (Ioi 0)) := by
    have hexp : Continuous fun t : ℝ ↦
        Real.exp (μ * b (Real.toNNReal t : ℝ) * ‖Fourier.intVec k‖ -
          μ * (Real.toNNReal t : ℝ) * ‖Fourier.intVec k‖ ^ 2) := by fun_prop
    exact ((hexp.smul continuous_const).norm.const_mul _).aestronglyMeasurable
  have hpt : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      ‖Fourier.intVec k‖ ^ (4 : ℝ) * ‖weightedHeatModeHat μ b v₀ (Real.toNNReal t) k‖ ≤
      (C * ‖Fourier.intVec k‖ ^ (4 : ℝ) * ‖Fourier.fourierCoeffDist v₀.toDist k‖) *
        Real.exp (-(γ * ‖Fourier.intVec k‖ ^ 2) * t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := mem_Ioi.1 ht
    dsimp [weightedHeatModeHat]
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, max_eq_left ht_pos.le]
    have hdec := hdecay t k ht_pos.le hk
    have hring : -(γ * ‖Fourier.intVec k‖ ^ 2) * t = -γ * t * ‖Fourier.intVec k‖ ^ 2 := by ring
    rw [hring]
    calc ‖Fourier.intVec k‖ ^ (4 : ℝ) *
          (Real.exp (μ * b t * ‖Fourier.intVec k‖ - μ * t * ‖Fourier.intVec k‖ ^ 2) *
            ‖Fourier.fourierCoeffDist v₀.toDist k‖)
        ≤ ‖Fourier.intVec k‖ ^ (4 : ℝ) *
            ((C * Real.exp (-γ * t * ‖Fourier.intVec k‖ ^ 2)) *
              ‖Fourier.fourierCoeffDist v₀.toDist k‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdec (norm_nonneg _))
            (by positivity)
      _ = _ := by ring
  have hint_lhs : IntegrableOn
      (fun t : ℝ ↦ ‖Fourier.intVec k‖ ^ (4 : ℝ) *
        ‖weightedHeatModeHat μ b v₀ (Real.toNNReal t) k‖) (Ioi 0) volume :=
    hint_dom.mono' hmeas_lhs (hpt.mono fun _ h ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact h)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_lhs
    (Eventually.of_forall fun _ ↦ by positivity), ← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ((integral_mono_ae hint_lhs hint_dom hpt).trans ?_)
  rw [integral_const_mul, integral_exp_mul_Ioi hneg 0, mul_zero, Real.exp_zero,
    show (4 : ℝ) = 2 + 2 by norm_num, Real.rpow_add hk_pos 2 2, Real.rpow_two]
  have hγ_ne : γ ≠ 0 := hγ.ne'; have hsq_ne : ‖Fourier.intVec k‖ ^ 2 ≠ 0 := hk_sq.ne'
  have heq_val : (C * (‖Fourier.intVec k‖ ^ 2 * ‖Fourier.intVec k‖ ^ 2) *
      ‖Fourier.fourierCoeffDist v₀.toDist k‖) * ((1 : ℝ) / (γ * ‖Fourier.intVec k‖ ^ 2)) =
      (C / γ) * (‖Fourier.intVec k‖ ^ 2 * ‖Fourier.fourierCoeffDist v₀.toDist k‖) := by
    field_simp [hγ_ne, hsq_ne]
  rw [show (-1 : ℝ) / -(γ * ‖Fourier.intVec k‖ ^ 2) = 1 / (γ * ‖Fourier.intVec k‖ ^ 2) by ring,
    heq_val, ← Real.rpow_two]
  exact (mul_le_mul_of_nonneg_left (Fourier.mul_norm_fourierCoeff_le_norm v₀ hk)
    (div_nonneg hC.le hγ.le)).trans (Real.le_coe_toNNReal _)

private def weightedHeatRaw {μ C γ : ℝ} (hC : 0 < C) (hγ : 0 < γ)
    (b : ℝ → ℝ) (hb_cont : Continuous b)
    (hdecay : ∀ (t : ℝ) (k : Fin 3 → ℤ), 0 ≤ t → k ≠ 0 →
      Real.exp (μ * b t * ‖Fourier.intVec k‖ - μ * t * ‖Fourier.intVec k‖ ^ 2) ≤
        C * Real.exp (-γ * t * ‖Fourier.intVec k‖ ^ 2))
    (v₀ : ZeroMeanVecPM3 2) : SolutionSpaceX :=
  Fourier.SpaceTimePMZ.ofModeTraj (by positivity : (0 : ℝ) ≤ 2) (weightedHeatModeHat μ b v₀)
    (fun t ↦ by simp [weightedHeatModeHat, v₀.mean_zero])
    (fun k ↦ by
      have hexp : Continuous fun t : ℝ ↦
          Real.exp (μ * b (Real.toNNReal t : ℝ) * ‖Fourier.intVec k‖ -
            μ * (Real.toNNReal t : ℝ) * ‖Fourier.intVec k‖ ^ 2) := by fun_prop
      exact (hexp.smul continuous_const).aestronglyMeasurable)
    ⟨C * ‖v₀‖, fun _ hk t ↦ weightedHeat_pm_bound hC hγ b hdecay v₀ hk t⟩
    ⟨Real.toNNReal ((C / γ) * ‖v₀‖), fun _ hk ↦ weightedHeat_z4_bound hC hγ b hb_cont hdecay v₀ hk⟩

private theorem fourierCoeffDist_weightedHeatRaw {μ C γ : ℝ} (hC : 0 < C) (hγ : 0 < γ)
    (b : ℝ → ℝ) (hb_cont : Continuous b)
    (hdecay : ∀ (t : ℝ) (k : Fin 3 → ℤ), 0 ≤ t → k ≠ 0 →
      Real.exp (μ * b t * ‖Fourier.intVec k‖ - μ * t * ‖Fourier.intVec k‖ ^ 2) ≤
        C * Real.exp (-γ * t * ‖Fourier.intVec k‖ ^ 2))
    (v₀ : ZeroMeanVecPM3 2) (t : NNReal) (k : Fin 3 → ℤ) :
    Fourier.fourierCoeffDist (weightedHeatRaw hC hγ b hb_cont hdecay v₀ t) k =
      weightedHeatModeHat μ b v₀ t k :=
  Fourier.SpaceTimePMZ.fourierCoeffDist_ofModeTraj _ _ _ _ _ _ t k

private theorem norm_weightedHeatRaw_le {μ C γ : ℝ} (hC : 0 < C) (hγ : 0 < γ)
    (b : ℝ → ℝ) (hb_cont : Continuous b)
    (hdecay : ∀ (t : ℝ) (k : Fin 3 → ℤ), 0 ≤ t → k ≠ 0 →
      Real.exp (μ * b t * ‖Fourier.intVec k‖ - μ * t * ‖Fourier.intVec k‖ ^ 2) ≤
        C * Real.exp (-γ * t * ‖Fourier.intVec k‖ ^ 2))
    (v₀ : ZeroMeanVecPM3 2) :
    ‖weightedHeatRaw hC hγ b hb_cont hdecay v₀‖ ≤ C * (1 + γ⁻¹) * ‖v₀‖ := by
  refine (Fourier.SpaceTimePMZ.norm_ofModeTraj_le
    (M₁ := C * ‖v₀‖) (M₂ := Real.toNNReal ((C / γ) * ‖v₀‖))
    (fun _ hk t ↦ weightedHeat_pm_bound hC hγ b hdecay v₀ hk t)
    (fun _ hk ↦ weightedHeat_z4_bound hC hγ b hb_cont hdecay v₀ hk)).trans ?_
  have hM₁_nn : 0 ≤ C * ‖v₀‖ := mul_nonneg hC.le (norm_nonneg v₀)
  have hM₂_nn : 0 ≤ (C / γ) * ‖v₀‖ := mul_nonneg (div_nonneg hC.le hγ.le) (norm_nonneg v₀)
  rw [max_eq_right hM₁_nn, Real.coe_toNNReal _ hM₂_nn, div_eq_mul_inv]
  linarith [show C * ‖v₀‖ + C * γ⁻¹ * ‖v₀‖ = C * (1 + γ⁻¹) * ‖v₀‖ by ring]

private def weightedHeatCLMOfDecay {μ C γ : ℝ} (hC : 0 < C) (hγ : 0 < γ)
    (b : ℝ → ℝ) (hb_cont : Continuous b)
    (hdecay : ∀ (t : ℝ) (k : Fin 3 → ℤ), 0 ≤ t → k ≠ 0 →
      Real.exp (μ * b t * ‖Fourier.intVec k‖ - μ * t * ‖Fourier.intVec k‖ ^ 2) ≤
        C * Real.exp (-γ * t * ‖Fourier.intVec k‖ ^ 2)) :
    ZeroMeanVecPM3 2 →L[ℂ] SolutionSpaceX :=
  LinearMap.mkContinuous
    { toFun := weightedHeatRaw hC hγ b hb_cont hdecay
      map_add' := fun u v ↦ Fourier.SpaceTimePMZ.ext <| funext fun t ↦
        Fourier.PeriodicDist.ext_fourierCoeff fun k ↦ by
          change Fourier.fourierCoeffDist (weightedHeatRaw hC hγ b hb_cont hdecay (u + v) t) k =
            Fourier.fourierCoeffDist ((weightedHeatRaw hC hγ b hb_cont hdecay u +
              weightedHeatRaw hC hγ b hb_cont hdecay v) t) k
          rw [Fourier.SpaceTimePMZ.add_apply, Fourier.fourierCoeffDist_add,
            fourierCoeffDist_weightedHeatRaw, fourierCoeffDist_weightedHeatRaw,
            fourierCoeffDist_weightedHeatRaw]
          simp [weightedHeatModeHat, smul_add]
      map_smul' := fun c u ↦ Fourier.SpaceTimePMZ.ext <| funext fun t ↦
        Fourier.PeriodicDist.ext_fourierCoeff fun k ↦ by
          change Fourier.fourierCoeffDist (weightedHeatRaw hC hγ b hb_cont hdecay (c • u) t) k =
            Fourier.fourierCoeffDist ((c • weightedHeatRaw hC hγ b hb_cont hdecay u) t) k
          rw [Fourier.SpaceTimePMZ.smul_apply, Fourier.fourierCoeffDist_smul,
            fourierCoeffDist_weightedHeatRaw, fourierCoeffDist_weightedHeatRaw]
          rw [weightedHeatModeHat, weightedHeatModeHat,
            show (c • u).toDist = c • u.toDist from rfl, Fourier.fourierCoeffDist_smul,
            smul_comm] }
    (C * (1 + γ⁻¹))
    (norm_weightedHeatRaw_le hC hγ b hb_cont hdecay)

/-- Linear norm constant $e^{\mu / 2} (1 + 2 \mu^{-1})$ for the $\sqrt{t}$-weighted heat
semigroup $e^{\mu \sqrt{t} |D|} e^{\mu t \Delta}$ on `ZeroMeanVecPM3 2 →L[ℂ] SolutionSpaceX`. -/
@[expose] def weightedLinearConstSqrt (μ : ℝ) : ℝ :=
  Real.exp (μ / 2) * (1 + (μ / 2)⁻¹)

/-- Unfolding formula for `weightedLinearConstSqrt`. -/
theorem weightedLinearConstSqrt_def (μ : ℝ) :
    weightedLinearConstSqrt μ = Real.exp (μ / 2) * (1 + (μ / 2)⁻¹) := rfl

/-- Positivity of `weightedLinearConstSqrt μ` for $\mu > 0$. -/
theorem weightedLinearConstSqrt_pos {μ : ℝ} (hμ : 0 < μ) : 0 < weightedLinearConstSqrt μ := by
  rw [weightedLinearConstSqrt_def]; positivity

/-- The $\sqrt{t}$-weighted periodic heat semigroup
$v_0 \mapsto (t \mapsto e^{\mu \sqrt{t} |D|} e^{\mu t \Delta} v_0)$ as a continuous
$\mathbb{C}$-linear operator `ZeroMeanVecPM3 2 →L[ℂ] SolutionSpaceX`. -/
def weightedHeatSqrt {μ : ℝ} (hμ : 0 < μ) : ZeroMeanVecPM3 2 →L[ℂ] SolutionSpaceX :=
  weightedHeatCLMOfDecay (Real.exp_pos _) (half_pos hμ) Real.sqrt Real.continuous_sqrt
    fun t k ht _ ↦ (claim_one_sqrt hμ.le ht k).trans_eq (by ring_nf)

/-- Fourier coefficient formula for `weightedHeatSqrt`. -/
@[simp, grind =]
theorem fourierCoeffDist_weightedHeatSqrt {μ : ℝ} (hμ : 0 < μ) (v₀ : ZeroMeanVecPM3 2)
    (t : NNReal) (k : Fin 3 → ℤ) :
    Fourier.fourierCoeffDist (weightedHeatSqrt hμ v₀ t) k =
      Real.exp (μ * Real.sqrt (t : ℝ) * ‖Fourier.intVec k‖ -
          μ * (t : ℝ) * ‖Fourier.intVec k‖ ^ 2) •
        Fourier.fourierCoeffDist v₀.toDist k := by
  unfold weightedHeatSqrt weightedHeatCLMOfDecay
  simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact fourierCoeffDist_weightedHeatRaw _ _ _ _ _ v₀ t k

/-- Combined $X$-norm bound $\vertiii{e^{\mu \sqrt{t} |D|} e^{\mu t \Delta} v_0} \le
e^{\mu / 2}(1 + 2 \mu^{-1}) \|v_0\|_{PM^2}$. -/
theorem norm_weightedHeatSqrt_le {μ : ℝ} (hμ : 0 < μ) (v₀ : ZeroMeanVecPM3 2) :
    ‖weightedHeatSqrt hμ v₀‖ ≤ weightedLinearConstSqrt μ * ‖v₀‖ := by
  unfold weightedHeatSqrt weightedHeatCLMOfDecay
  simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [weightedLinearConstSqrt_def]
  exact norm_weightedHeatRaw_le (Real.exp_pos (μ / 2)) (half_pos hμ)
    Real.sqrt Real.continuous_sqrt
    (fun t k ht _ ↦ (claim_one_sqrt hμ.le ht k).trans_eq (by ring_nf)) v₀

/-- Applying $e^{-\mu \sqrt{t} |D|}$ to `weightedHeatSqrt hμ v₀` recovers `heatSemigroupX hμ v₀`. -/
theorem backwardExpSqrt_weightedHeatSqrt {μ : ℝ} (hμ : 0 < μ) (v₀ : ZeroMeanVecPM3 2) :
    backwardExpSqrt hμ.le (weightedHeatSqrt hμ v₀) = heatSemigroupX hμ v₀ :=
  Fourier.SpaceTimePMZ.ext <| funext fun t ↦ Fourier.PeriodicDist.ext_fourierCoeff fun k ↦ by
    change Fourier.fourierCoeffDist (backwardExpSqrt hμ.le (weightedHeatSqrt hμ v₀) t) k =
      Fourier.fourierCoeffDist (heatSemigroupX hμ v₀ t) k
    rw [fourierCoeffDist_backwardExpSqrt, fourierCoeffDist_weightedHeatSqrt,
      fourierCoeffDist_heatSemigroupX, smul_smul, ← Real.exp_add]
    congr 2; ring

/-- Linear norm constant $1 + ((1 - \alpha) \mu)^{-1}$ for the $\alpha t$-weighted heat semigroup
$e^{\mu \alpha t |D|} e^{\mu t \Delta}$ on `ZeroMeanVecPM3 2 →L[ℂ] SolutionSpaceX`. -/
@[expose] def weightedLinearConstLinear (μ α : ℝ) : ℝ :=
  1 + ((1 - α) * μ)⁻¹

/-- Unfolding formula for `weightedLinearConstLinear`. -/
theorem weightedLinearConstLinear_def (μ α : ℝ) :
    weightedLinearConstLinear μ α = 1 + ((1 - α) * μ)⁻¹ := rfl

/-- Positivity of `weightedLinearConstLinear μ α` for $\mu > 0$ and $\alpha < 1$. -/
theorem weightedLinearConstLinear_pos {μ α : ℝ} (hμ : 0 < μ) (hα1 : α < 1) :
    0 < weightedLinearConstLinear μ α := by
  rw [weightedLinearConstLinear_def]
  have : 0 < (1 - α) * μ := mul_pos (sub_pos.2 hα1) hμ
  positivity

/-- The $\alpha t$-weighted periodic heat semigroup
$v_0 \mapsto (t \mapsto e^{\mu \alpha t |D|} e^{\mu t \Delta} v_0)$ as a continuous
$\mathbb{C}$-linear operator `ZeroMeanVecPM3 2 →L[ℂ] SolutionSpaceX`. -/
def weightedHeatLinear {μ α : ℝ} (hμ : 0 < μ) (hα0 : 0 < α) (hα1 : α < 1) :
    ZeroMeanVecPM3 2 →L[ℂ] SolutionSpaceX :=
  weightedHeatCLMOfDecay zero_lt_one (mul_pos (sub_pos.2 hα1) hμ)
    (fun t ↦ α * t) (by fun_prop)
    fun t k ht _ ↦ (claim_one_linear hα0.le hμ.le ht k).trans_eq (by ring_nf)

/-- Fourier coefficient formula for `weightedHeatLinear`. -/
@[simp, grind =]
theorem fourierCoeffDist_weightedHeatLinear {μ α : ℝ} (hμ : 0 < μ) (hα0 : 0 < α) (hα1 : α < 1)
    (v₀ : ZeroMeanVecPM3 2) (t : NNReal) (k : Fin 3 → ℤ) :
    Fourier.fourierCoeffDist (weightedHeatLinear hμ hα0 hα1 v₀ t) k =
      Real.exp (μ * (α * (t : ℝ)) * ‖Fourier.intVec k‖ -
          μ * (t : ℝ) * ‖Fourier.intVec k‖ ^ 2) •
        Fourier.fourierCoeffDist v₀.toDist k := by
  unfold weightedHeatLinear weightedHeatCLMOfDecay
  simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact Fourier.SpaceTimePMZ.fourierCoeffDist_ofModeTraj _ _ _ _ _ _ t k

/-- Combined $X$-norm bound $\vertiii{e^{\mu \alpha t |D|} e^{\mu t \Delta} v_0} \le
(1 + ((1 - \alpha)\mu)^{-1}) \|v_0\|_{PM^2}$. -/
theorem norm_weightedHeatLinear_le {μ α : ℝ} (hμ : 0 < μ) (hα0 : 0 < α) (hα1 : α < 1)
    (v₀ : ZeroMeanVecPM3 2) :
    ‖weightedHeatLinear hμ hα0 hα1 v₀‖ ≤ weightedLinearConstLinear μ α * ‖v₀‖ := by
  unfold weightedHeatLinear weightedHeatCLMOfDecay
  simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [weightedLinearConstLinear_def]
  exact (norm_weightedHeatRaw_le _ _ _ _ _ v₀).trans_eq (by ring)

/-- Applying $e^{-\mu \alpha t |D|}$ to `weightedHeatLinear hμ hα0 hα1 v₀` recovers
`heatSemigroupX hμ v₀`. -/
theorem backwardExpLinear_weightedHeatLinear {μ α : ℝ} (hμ : 0 < μ) (hα0 : 0 < α) (hα1 : α < 1)
    (v₀ : ZeroMeanVecPM3 2) :
    backwardExpLinear hμ.le hα0.le (weightedHeatLinear hμ hα0 hα1 v₀) = heatSemigroupX hμ v₀ :=
  Fourier.SpaceTimePMZ.ext <| funext fun t ↦ Fourier.PeriodicDist.ext_fourierCoeff fun k ↦ by
    change Fourier.fourierCoeffDist
      (backwardExpLinear hμ.le hα0.le (weightedHeatLinear hμ hα0 hα1 v₀) t) k =
      Fourier.fourierCoeffDist (heatSemigroupX hμ v₀ t) k
    rw [fourierCoeffDist_backwardExpLinear, fourierCoeffDist_weightedHeatLinear,
      fourierCoeffDist_heatSemigroupX, smul_smul, ← Real.exp_add]
    congr 2; ring

end Papers.arxiv_2402_01038
