module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaijiu Shang, Yang Xu, "The elliptical
   invariant tori of nearly integrable Hamiltonian system through symplectic algorithms",
   arXiv:2402.14517, https://arxiv.org/abs/2402.14517. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14517.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Sublevel Measure Refutations and Sharp Repairs (`arXiv:2402.14517`, §5)

Formal disproofs of the three literally-stated sublevel measure lemmas in Section 5 of
Shang–Xu (`arXiv:2402.14517`) under standard Lean axioms, together with sharp repairs of
Lemma 5.2 for orders `m = 1` and `m = 2`:

1. `refute_lemma_5_1` (`\label{l1}`, `main.tex:805-818`): omitting `v = u₀ + 1` in
   `max_{0 < v ≤ u₀} |D^v g|_ℬ` makes Lemma 5.1 false on `[0, 1]²` (`u₀ = 2, θ = β = 1`).
2. `refute_lemma_5_2_small_h`, `refute_lemma_5_2` (`\label{le001}`, `main.tex:918-920`), and
   sharp repairs `lemma_5_2_case_m_eq_one`, `lemma_5_2_repaired_m_eq_two`, and
   `lemma_5_2_repaired_m_eq_two_sharp`.
3. `refute_lemma_5_3_of_pos_bound` and `refute_lemma_5_3` (`\label{l2}`, `main.tex:926-945`):
   without a `t`-scaling or smallness condition on `‖θ^t‖_{C^L} ≤ σ`, `M(ξ)` can vanish
   identically on `[1, 2]`.
-/

namespace Papers.arxiv_2402_14517

public section

open scoped RealInnerProductSpace Matrix.Norms.Elementwise

/-! ### Section 1: Refutation of Literal Lemma 5.1 -/

private def unitSquare2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | y 0 ∈ Set.Icc (0 : ℝ) 1 ∧ y 1 ∈ Set.Icc (0 : ℝ) 1}

private lemma isCompact_unitSquare2 : IsCompact unitSquare2 := by
  have h : unitSquare2 =
      (EuclideanSpace.equiv (Fin 2) ℝ) ⁻¹' Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1) := by
    ext y
    simp only [unitSquare2, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_const, Fin.forall_fin_two]
    rfl
  rw [h]
  exact (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ => isCompact_Icc)

private lemma diam_unitSquare2_pos : 0 < Metric.diam unitSquare2 := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := 0
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hdist : 0 < dist x₀ x₁ := dist_pos.mpr fun h => by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    simp [x₀, x₁] at h0
  exact lt_of_lt_of_le hdist (Metric.dist_le_diam_of_mem isCompact_unitSquare2.isBounded
    (by simp [unitSquare2, x₀]) (by simp [unitSquare2, x₁]))

private lemma diam_unitSquare2_le : Metric.diam unitSquare2 ≤ 2 := by
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy => ?_
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hsq : ‖(x - y) 0‖ ^ 2 + ‖(x - y) 1‖ ^ 2 ≤ 4 := by
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2, hy.1.1, hy.1.2, hy.2.1, hy.2.2]
  calc
    Real.sqrt (‖(x - y) 0‖ ^ 2 + ‖(x - y) 1‖ ^ 2) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hsq
    _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma volume_unitSquare2 : MeasureTheory.volume unitSquare2 = 1 := by
  have hmeas : MeasurableSet unitSquare2 := isCompact_unitSquare2.measurableSet
  have hpre : (@WithLp.toLp 2 (Fin 2 → ℝ)) ⁻¹' unitSquare2 =
      Set.univ.pi (fun _ : Fin 2 => Set.Icc (0 : ℝ) 1) := by
    ext x
    simp only [Set.mem_preimage, unitSquare2, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
      forall_const, Fin.forall_fin_two]
  rw [← (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage hmeas.nullMeasurableSet,
    hpre, MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi]
  simp

private noncomputable def cosLinear (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.cos (L y)

private lemma contDiff_cosLinear (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (cosLinear L) :=
  L.contDiff.cos

private lemma fderiv_cosLinear (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (cosLinear L) y = (-Real.sin (L y)) • L :=
  ((Real.hasDerivAt_cos (L y)).comp_hasFDerivAt y L.hasFDerivAt).fderiv

private lemma fderiv_fderiv_cosLinear (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    (y u w : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fderiv ℝ (cosLinear L)) y u w = -Real.cos (L y) * L u * L w := by
  have hfun : fderiv ℝ (cosLinear L) = fun z => (-Real.sin (L z)) • L :=
    funext (fderiv_cosLinear L)
  have hsin : HasFDerivAt (fun z => -Real.sin (L z)) ((-Real.cos (L y)) • L) y :=
    (Real.hasDerivAt_sin (L y)).neg.comp_hasFDerivAt y L.hasFDerivAt
  have hd : HasFDerivAt (fderiv ℝ (cosLinear L)) (((-Real.cos (L y)) • L).smulRight L) y := by
    rw [hfun]; exact hsin.smul_const L
  simp only [hd.fderiv, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]

private noncomputable def lemma51Fn (δ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (8 * δ ^ 2) * (Real.cos (y 0 / δ) + Real.cos (y 1 / δ) + Real.cos ((y 0 + y 1) / δ))

private noncomputable def lemma51Lin0 (δ : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  δ⁻¹ • EuclideanSpace.proj (0 : Fin 2)

private noncomputable def lemma51Lin1 (δ : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  δ⁻¹ • EuclideanSpace.proj (1 : Fin 2)

private noncomputable def lemma51Lin2 (δ : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  δ⁻¹ • (EuclideanSpace.proj (0 : Fin 2) + EuclideanSpace.proj (1 : Fin 2))

private lemma lemma51Fn_eq (δ : ℝ) :
    lemma51Fn δ = (8 * δ ^ 2) •
      (cosLinear (lemma51Lin0 δ) + cosLinear (lemma51Lin1 δ) + cosLinear (lemma51Lin2 δ)) := by
  ext y
  have h0 : lemma51Lin0 δ y = y 0 / δ := by
    simp [lemma51Lin0, EuclideanSpace.proj, PiLp.proj_apply, div_eq_inv_mul]
  have h1 : lemma51Lin1 δ y = y 1 / δ := by
    simp [lemma51Lin1, EuclideanSpace.proj, PiLp.proj_apply, div_eq_inv_mul]
  have h2 : lemma51Lin2 δ y = (y 0 + y 1) / δ := by
    simp only [lemma51Lin2, smul_apply, add_apply, EuclideanSpace.proj, PiLp.proj_apply,
      smul_eq_mul]
    rw [div_eq_inv_mul]
  simp only [lemma51Fn, Pi.smul_apply, Pi.add_apply, cosLinear, h0, h1, h2, smul_eq_mul]

private lemma contDiff_lemma51Fn (δ : ℝ) : ContDiff ℝ (⊤ : WithTop ℕ∞) (lemma51Fn δ) := by
  rw [lemma51Fn_eq]
  exact (((contDiff_cosLinear _).add (contDiff_cosLinear _)).add
    (contDiff_cosLinear _)).const_smul (8 * δ ^ 2)

private lemma abs_lemma51Fn_le (δ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    |lemma51Fn δ y| ≤ 24 * δ ^ 2 := by
  have h1 := Real.abs_cos_le_one (y 0 / δ)
  have h2 := Real.abs_cos_le_one (y 1 / δ)
  have h3 := Real.abs_cos_le_one ((y 0 + y 1) / δ)
  rw [lemma51Fn, abs_mul, abs_of_nonneg (by positivity)]
  have hsum : |Real.cos (y 0 / δ) + Real.cos (y 1 / δ) + Real.cos ((y 0 + y 1) / δ)| ≤ 3 :=
    (abs_add_le _ _).trans (by linarith [abs_add_le (Real.cos (y 0 / δ)) (Real.cos (y 1 / δ))])
  nlinarith [sq_nonneg δ]

private lemma iteratedFDeriv_one_lemma51Fn_apply (δ : ℝ) (hδ : δ ≠ 0)
    (y u : EuclideanSpace ℝ (Fin 2)) :
    iteratedFDeriv ℝ 1 (lemma51Fn δ) y ![u] =
      -8 * δ * (Real.sin (y 0 / δ) * u 0 + Real.sin (y 1 / δ) * u 1 +
        Real.sin ((y 0 + y 1) / δ) * (u 0 + u 1)) := by
  have hc0 : ContDiffAt ℝ 1 (cosLinear (lemma51Lin0 δ)) y :=
    (contDiff_cosLinear _).contDiffAt.of_le le_top
  have hc1 : ContDiffAt ℝ 1 (cosLinear (lemma51Lin1 δ)) y :=
    (contDiff_cosLinear _).contDiffAt.of_le le_top
  have hc2 : ContDiffAt ℝ 1 (cosLinear (lemma51Lin2 δ)) y :=
    (contDiff_cosLinear _).contDiffAt.of_le le_top
  have h01 : ContDiffAt ℝ 1 (cosLinear (lemma51Lin0 δ) + cosLinear (lemma51Lin1 δ)) y :=
    hc0.add hc1
  have hsum : ContDiffAt ℝ 1
      (cosLinear (lemma51Lin0 δ) + cosLinear (lemma51Lin1 δ) + cosLinear (lemma51Lin2 δ)) y :=
    h01.add hc2
  rw [lemma51Fn_eq, iteratedFDeriv_const_smul_apply hsum,
    iteratedFDeriv_add_apply h01 hc2, iteratedFDeriv_add_apply hc0 hc1,
    smul_apply, add_apply, add_apply,
    iteratedFDeriv_one_apply, iteratedFDeriv_one_apply, iteratedFDeriv_one_apply,
    fderiv_cosLinear, fderiv_cosLinear, fderiv_cosLinear]
  simp only [Matrix.cons_val_zero, smul_apply, add_apply, smul_eq_mul, lemma51Lin0, lemma51Lin1,
    lemma51Lin2, EuclideanSpace.proj, PiLp.proj_apply]
  change 8 * δ ^ 2 * (-Real.sin (δ⁻¹ * y 0) * (δ⁻¹ * u 0) +
    -Real.sin (δ⁻¹ * y 1) * (δ⁻¹ * u 1) +
    -Real.sin (δ⁻¹ * (y 0 + y 1)) * (δ⁻¹ * (u 0 + u 1))) = _
  field_simp [hδ]
  ring

private lemma iteratedFDeriv_two_lemma51Fn_apply (δ : ℝ) (hδ : δ ≠ 0)
    (y u w : EuclideanSpace ℝ (Fin 2)) :
    iteratedFDeriv ℝ 2 (lemma51Fn δ) y ![u, w] =
      -8 * (Real.cos (y 0 / δ) * u 0 * w 0 + Real.cos (y 1 / δ) * u 1 * w 1 +
        Real.cos ((y 0 + y 1) / δ) * (u 0 + u 1) * (w 0 + w 1)) := by
  have hc0 : ContDiffAt ℝ 2 (cosLinear (lemma51Lin0 δ)) y :=
    (contDiff_cosLinear _).contDiffAt.of_le le_top
  have hc1 : ContDiffAt ℝ 2 (cosLinear (lemma51Lin1 δ)) y :=
    (contDiff_cosLinear _).contDiffAt.of_le le_top
  have hc2 : ContDiffAt ℝ 2 (cosLinear (lemma51Lin2 δ)) y :=
    (contDiff_cosLinear _).contDiffAt.of_le le_top
  have h01 : ContDiffAt ℝ 2 (cosLinear (lemma51Lin0 δ) + cosLinear (lemma51Lin1 δ)) y :=
    hc0.add hc1
  have hsum : ContDiffAt ℝ 2
      (cosLinear (lemma51Lin0 δ) + cosLinear (lemma51Lin1 δ) + cosLinear (lemma51Lin2 δ)) y :=
    h01.add hc2
  rw [lemma51Fn_eq, iteratedFDeriv_const_smul_apply hsum,
    iteratedFDeriv_add_apply h01 hc2, iteratedFDeriv_add_apply hc0 hc1,
    smul_apply, add_apply, add_apply,
    iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply,
    fderiv_fderiv_cosLinear, fderiv_fderiv_cosLinear, fderiv_fderiv_cosLinear]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, lemma51Lin0, lemma51Lin1, lemma51Lin2,
    smul_apply, add_apply, EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul]
  change 8 * δ ^ 2 * (-Real.cos (δ⁻¹ * y 0) * (δ⁻¹ * u 0) * (δ⁻¹ * w 0) +
    -Real.cos (δ⁻¹ * y 1) * (δ⁻¹ * u 1) * (δ⁻¹ * w 1) +
    -Real.cos (δ⁻¹ * (y 0 + y 1)) * (δ⁻¹ * (u 0 + u 1)) * (δ⁻¹ * (w 0 + w 1))) = _
  field_simp [hδ]
  ring

private lemma norm_iteratedFDeriv_one_lemma51Fn_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (y : EuclideanSpace ℝ (Fin 2)) :
    ‖iteratedFDeriv ℝ 1 (lemma51Fn δ) y‖ ≤ 32 := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
  have hm : m = ![m 0] := funext fun i => by fin_cases i; rfl
  rw [hm]
  simp only [Fin.prod_univ_one, Matrix.cons_val_zero]
  rw [iteratedFDeriv_one_lemma51Fn_apply δ hδ0.ne', Real.norm_eq_abs]
  have hu0 : |m 0 0| ≤ ‖m 0‖ := PiLp.norm_apply_le (m 0) 0
  have hu1 : |m 0 1| ≤ ‖m 0‖ := PiLp.norm_apply_le (m 0) 1
  have h1 : |Real.sin (y 0 / δ) * m 0 0| ≤ ‖m 0‖ := by
    rw [abs_mul]; nlinarith [Real.abs_sin_le_one (y 0 / δ), abs_nonneg (m 0 0), norm_nonneg (m 0)]
  have h2 : |Real.sin (y 1 / δ) * m 0 1| ≤ ‖m 0‖ := by
    rw [abs_mul]; nlinarith [Real.abs_sin_le_one (y 1 / δ), abs_nonneg (m 0 1), norm_nonneg (m 0)]
  have h3 : |Real.sin ((y 0 + y 1) / δ) * (m 0 0 + m 0 1)| ≤ 2 * ‖m 0‖ := by
    rw [abs_mul]
    have hsum : |m 0 0 + m 0 1| ≤ 2 * ‖m 0‖ := by linarith [abs_add_le (m 0 0) (m 0 1)]
    nlinarith [Real.abs_sin_le_one ((y 0 + y 1) / δ), abs_nonneg (m 0 0 + m 0 1), norm_nonneg (m 0)]
  have h12 := abs_add_le (Real.sin (y 0 / δ) * m 0 0) (Real.sin (y 1 / δ) * m 0 1)
  have h123 := abs_add_le (Real.sin (y 0 / δ) * m 0 0 + Real.sin (y 1 / δ) * m 0 1)
    (Real.sin ((y 0 + y 1) / δ) * (m 0 0 + m 0 1))
  have htot : |Real.sin (y 0 / δ) * m 0 0 + Real.sin (y 1 / δ) * m 0 1 +
      Real.sin ((y 0 + y 1) / δ) * (m 0 0 + m 0 1)| ≤ 4 * ‖m 0‖ := by linarith
  rw [abs_mul, abs_mul, show |(-8 : ℝ)| = 8 by norm_num, abs_of_pos hδ0]
  nlinarith [norm_nonneg (m 0)]

private lemma norm_iteratedFDeriv_two_lemma51Fn_le {δ : ℝ} (hδ : δ ≠ 0)
    (y : EuclideanSpace ℝ (Fin 2)) :
    ‖iteratedFDeriv ℝ 2 (lemma51Fn δ) y‖ ≤ 48 := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
  have hm : m = ![m 0, m 1] := funext fun i => by fin_cases i <;> rfl
  rw [hm]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [iteratedFDeriv_two_lemma51Fn_apply δ hδ, Real.norm_eq_abs]
  set u := m 0
  set w := m 1
  have hu0 : |u 0| ≤ ‖u‖ := PiLp.norm_apply_le u 0
  have hu1 : |u 1| ≤ ‖u‖ := PiLp.norm_apply_le u 1
  have hw0 : |w 0| ≤ ‖w‖ := PiLp.norm_apply_le w 0
  have hw1 : |w 1| ≤ ‖w‖ := PiLp.norm_apply_le w 1
  have h1 : |Real.cos (y 0 / δ) * u 0 * w 0| ≤ ‖u‖ * ‖w‖ := by
    calc |Real.cos (y 0 / δ) * u 0 * w 0|
      _ = |Real.cos (y 0 / δ)| * (|u 0| * |w 0|) := by rw [abs_mul, abs_mul, mul_assoc]
      _ ≤ 1 * (‖u‖ * ‖w‖) := mul_le_mul (Real.abs_cos_le_one _)
          (mul_le_mul hu0 hw0 (abs_nonneg _) (norm_nonneg _)) (by positivity) zero_le_one
      _ = ‖u‖ * ‖w‖ := one_mul _
  have h2 : |Real.cos (y 1 / δ) * u 1 * w 1| ≤ ‖u‖ * ‖w‖ := by
    calc |Real.cos (y 1 / δ) * u 1 * w 1|
      _ = |Real.cos (y 1 / δ)| * (|u 1| * |w 1|) := by rw [abs_mul, abs_mul, mul_assoc]
      _ ≤ 1 * (‖u‖ * ‖w‖) := mul_le_mul (Real.abs_cos_le_one _)
          (mul_le_mul hu1 hw1 (abs_nonneg _) (norm_nonneg _)) (by positivity) zero_le_one
      _ = ‖u‖ * ‖w‖ := one_mul _
  have h3 : |Real.cos ((y 0 + y 1) / δ) * (u 0 + u 1) * (w 0 + w 1)| ≤ 4 * (‖u‖ * ‖w‖) := by
    have hus : |u 0 + u 1| ≤ 2 * ‖u‖ := (abs_add_le _ _).trans (by linarith)
    have hws : |w 0 + w 1| ≤ 2 * ‖w‖ := (abs_add_le _ _).trans (by linarith)
    calc |Real.cos ((y 0 + y 1) / δ) * (u 0 + u 1) * (w 0 + w 1)|
      _ = |Real.cos ((y 0 + y 1) / δ)| * (|u 0 + u 1| * |w 0 + w 1|) := by
          rw [abs_mul, abs_mul, mul_assoc]
      _ ≤ 1 * ((2 * ‖u‖) * (2 * ‖w‖)) := mul_le_mul (Real.abs_cos_le_one _)
          (mul_le_mul hus hws (abs_nonneg _) (by positivity)) (by positivity) zero_le_one
      _ = 4 * (‖u‖ * ‖w‖) := by ring
  have h12 := abs_add_le (Real.cos (y 0 / δ) * u 0 * w 0) (Real.cos (y 1 / δ) * u 1 * w 1)
  have h123 := abs_add_le (Real.cos (y 0 / δ) * u 0 * w 0 + Real.cos (y 1 / δ) * u 1 * w 1)
    (Real.cos ((y 0 + y 1) / δ) * (u 0 + u 1) * (w 0 + w 1))
  have htot : |Real.cos (y 0 / δ) * u 0 * w 0 + Real.cos (y 1 / δ) * u 1 * w 1 +
      Real.cos ((y 0 + y 1) / δ) * (u 0 + u 1) * (w 0 + w 1)| ≤ 6 * (‖u‖ * ‖w‖) := by linarith
  rw [abs_mul, show |(-8 : ℝ)| = 8 by norm_num]
  linarith

private lemma one_le_norm_iteratedFDeriv_two_lemma51Fn {δ : ℝ} (hδ : δ ≠ 0)
    (y : EuclideanSpace ℝ (Fin 2)) :
    1 ≤ ‖iteratedFDeriv ℝ 2 (lemma51Fn δ) y‖ := by
  by_contra hlt
  push Not at hlt
  set M := iteratedFDeriv ℝ 2 (lemma51Fn δ) y
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2]
  have he₀ : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₁]
  have hv : ‖v‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [v, Real.norm_eq_abs, sq_abs, one_div, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hM0 : |M ![e₀, e₀]| < 1 := by
    have h := M.le_opNorm ![e₀, e₀]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, he₀, mul_one,
      Real.norm_eq_abs] at h
    exact lt_of_le_of_lt h hlt
  have hM1 : |M ![e₁, e₁]| < 1 := by
    have h := M.le_opNorm ![e₁, e₁]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, he₁, mul_one,
      Real.norm_eq_abs] at h
    exact lt_of_le_of_lt h hlt
  have hMv : |M ![v, v]| < 1 := by
    have h := M.le_opNorm ![v, v]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hv, mul_one,
      Real.norm_eq_abs] at h
    exact lt_of_le_of_lt h hlt
  set a := y 0 / δ
  set b := y 1 / δ
  have hsum_ab : (y 0 + y 1) / δ = a + b := add_div _ _ _
  have hE0 : M ![e₀, e₀] = -8 * (Real.cos a + Real.cos (a + b)) := by
    change iteratedFDeriv ℝ 2 (lemma51Fn δ) y ![e₀, e₀] = _
    rw [iteratedFDeriv_two_lemma51Fn_apply δ hδ, hsum_ab]; simp [e₀, a, b]
  have hE1 : M ![e₁, e₁] = -8 * (Real.cos b + Real.cos (a + b)) := by
    change iteratedFDeriv ℝ 2 (lemma51Fn δ) y ![e₁, e₁] = _
    rw [iteratedFDeriv_two_lemma51Fn_apply δ hδ, hsum_ab]; simp [e₁, a, b]
  have hEv : M ![v, v] = -4 * (Real.cos a + Real.cos b + 4 * Real.cos (a + b)) := by
    change iteratedFDeriv ℝ 2 (lemma51Fn δ) y ![v, v] = _
    rw [iteratedFDeriv_two_lemma51Fn_apply δ hδ, hsum_ab]
    have hv0 : v 0 = 1 / Real.sqrt 2 := rfl
    have hv1 : v 1 = 1 / Real.sqrt 2 := rfl
    rw [hv0, hv1]
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp
    rw [hsq2]; ring
  rw [hE0, abs_mul, show |(-8 : ℝ)| = 8 by norm_num] at hM0
  rw [hE1, abs_mul, show |(-8 : ℝ)| = 8 by norm_num] at hM1
  rw [hEv, abs_mul, show |(-4 : ℝ)| = 4 by norm_num] at hMv
  have h2cab : |2 * Real.cos (a + b)| < 1 / 2 := by
    have heq : 2 * Real.cos (a + b) = (Real.cos a + Real.cos b + 4 * Real.cos (a + b)) -
        (Real.cos a + Real.cos (a + b)) - (Real.cos b + Real.cos (a + b)) := by ring
    rw [heq]
    linarith [abs_sub ((Real.cos a + Real.cos b + 4 * Real.cos (a + b)) -
        (Real.cos a + Real.cos (a + b))) (Real.cos b + Real.cos (a + b)),
      abs_sub (Real.cos a + Real.cos b + 4 * Real.cos (a + b)) (Real.cos a + Real.cos (a + b))]
  have hcab : |Real.cos (a + b)| < 1 / 4 := by
    rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num] at h2cab; linarith
  have hca : |Real.cos a| < 3 / 8 := by
    have heq : Real.cos a = (Real.cos a + Real.cos (a + b)) - Real.cos (a + b) := by ring
    rw [heq]; linarith [abs_sub (Real.cos a + Real.cos (a + b)) (Real.cos (a + b))]
  have hcb : |Real.cos b| < 3 / 8 := by
    have heq : Real.cos b = (Real.cos b + Real.cos (a + b)) - Real.cos (a + b) := by ring
    rw [heq]; linarith [abs_sub (Real.cos b + Real.cos (a + b)) (Real.cos (a + b))]
  have hca2 : (Real.cos a) ^ 2 < 9 / 64 := by
    rw [← sq_abs (Real.cos a)]; nlinarith [abs_nonneg (Real.cos a)]
  have hcb2 : (Real.cos b) ^ 2 < 9 / 64 := by
    rw [← sq_abs (Real.cos b)]; nlinarith [abs_nonneg (Real.cos b)]
  have hsa2 : 49 / 64 < (Real.sin a) ^ 2 := by linarith [Real.sin_sq_add_cos_sq a]
  have hsb2 : 49 / 64 < (Real.sin b) ^ 2 := by linarith [Real.sin_sq_add_cos_sq b]
  have hsa : 7 / 8 < |Real.sin a| := by
    rw [← sq_abs (Real.sin a)] at hsa2; nlinarith [abs_nonneg (Real.sin a)]
  have hsb : 7 / 8 < |Real.sin b| := by
    rw [← sq_abs (Real.sin b)] at hsb2; nlinarith [abs_nonneg (Real.sin b)]
  have hsin_prod : 49 / 64 < |Real.sin a * Real.sin b| := by
    rw [abs_mul]; nlinarith [abs_nonneg (Real.sin a), abs_nonneg (Real.sin b)]
  have hcos_prod : |Real.cos a * Real.cos b| < 9 / 64 := by
    rw [abs_mul]; nlinarith [abs_nonneg (Real.cos a), abs_nonneg (Real.cos b)]
  have hcos_add : 5 / 8 < |Real.cos (a + b)| := by
    rw [Real.cos_add]
    have htri := abs_sub_abs_le_abs_sub (Real.sin a * Real.sin b) (Real.cos a * Real.cos b)
    rw [abs_sub_comm] at htri
    linarith
  linarith

/-- Disproof of the literal statement of Lemma 5.1 (`\label{l1}`, `main.tex:805-818`),
showing that omitting the `(u₀ + 1)`-st derivative in the upper bound makes the inequality
false even for smooth functions on `K = [0, 1]² ⊆ ℝ²` with `u₀ = 2`, `θ = 1`, `β = 1`,
and `gTilde = g`. -/
theorem refute_lemma_5_1 :
    ¬ (∀ (n : ℕ), 0 < n →
      ∀ (K : Set (EuclideanSpace ℝ (Fin n))),
        IsCompact K → 0 < Metric.diam K →
      ∀ (θ : ℝ), 0 < θ →
      ∀ (u₀ : ℕ) (hu₀ : 0 < u₀),
      ∀ (β : ℝ), 0 < β →
      ∀ (g gTilde : EuclideanSpace ℝ (Fin n) → ℝ),
        ContDiff ℝ (u₀ + 1 : ℕ) g →
        (∀ y ∈ K, ∃ v ≤ u₀, β ≤ ‖iteratedFDeriv ℝ v g y‖) →
        ContDiff ℝ (u₀ : ℕ) gTilde →
        (∀ y ∈ Metric.thickening θ K, ∀ v ≤ u₀,
          ‖iteratedFDeriv ℝ v (gTilde - g) y‖ ≤ β / 2) →
      ∀ (ε : ℝ), 0 < ε → ε < β / (2 * (u₀ : ℝ) + 2) →
        let d := Metric.diam K
        let ℬ := Metric.thickening θ K
        let B : ℝ := 3 * (2 * Real.pi * Real.exp 1) ^ ((n : ℝ) / 2) *
          ((u₀ : ℝ) + 1) ^ (u₀ + 2) / (Nat.factorial (u₀ + 1) : ℝ)
        let D_max : ℝ := Finset.sup' (Finset.Icc 1 u₀)
          ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hu₀⟩⟩
          (fun v => sSup ((fun y => ‖iteratedFDeriv ℝ v g y‖) '' ℬ))
        MeasureTheory.volume {y ∈ K | |gTilde y| ≤ ε} ≤
          ENNReal.ofReal (B * d ^ (n - 1 : ℕ) *
            ((n : ℝ) ^ (-(1 / 2 : ℝ)) + 2 * d + θ⁻¹ * d) *
            (ε / β) ^ (1 / (u₀ : ℝ)) * (1 / β) * D_max)) := by
  intro hclaim
  let δ : ℝ := (1 : ℝ) / 10 ^ 7
  let ε : ℝ := (1 : ℝ) / 10 ^ 12
  let g := lemma51Fn δ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by norm_num [δ]
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < (1 : ℝ) / (2 * (2 : ℝ) + 2) := by norm_num [ε]
  have hg_cd : ContDiff ℝ ((2 + 1 : ℕ) : WithTop ℕ∞) g := (contDiff_lemma51Fn δ).of_le le_top
  have hg_min : ∀ y ∈ unitSquare2, ∃ v ≤ 2, (1 : ℝ) ≤ ‖iteratedFDeriv ℝ v g y‖ :=
    fun y _ => ⟨2, le_rfl, one_le_norm_iteratedFDeriv_two_lemma51Fn hδ0.ne' y⟩
  have hg_cd2 : ContDiff ℝ ((2 : ℕ) : WithTop ℕ∞) g := (contDiff_lemma51Fn δ).of_le le_top
  have hg_diff : ∀ y ∈ Metric.thickening (1 : ℝ) unitSquare2, ∀ v ≤ 2,
      ‖iteratedFDeriv ℝ v (g - g) y‖ ≤ (1 : ℝ) / 2 := by
    intro y _ v _
    simp only [sub_self]
    rw [show (0 : EuclideanSpace ℝ (Fin 2) → ℝ) = fun _ => (0 : ℝ) from rfl]
    rcases v with _ | v
    · simp
    · rw [iteratedFDeriv_succ_const]; simp
  have hineq := hclaim 2 (by norm_num) unitSquare2 isCompact_unitSquare2 diam_unitSquare2_pos
    1 (by norm_num) 2 (by norm_num) 1 (by norm_num) g g hg_cd hg_min hg_cd2 hg_diff ε hε0 hε1
  have hsub : {y ∈ unitSquare2 | |g y| ≤ ε} = unitSquare2 := by
    ext y
    refine ⟨fun hy => hy.1, fun hy => ⟨hy, ?_⟩⟩
    exact (abs_lemma51Fn_le δ y).trans (by norm_num [δ, ε])
  rw [hsub, volume_unitSquare2] at hineq
  dsimp only at hineq
  have hd_pos := diam_unitSquare2_pos
  have hd_le := diam_unitSquare2_le
  set d := Metric.diam unitSquare2
  set ℬ := Metric.thickening (1 : ℝ) unitSquare2
  have hℬ_ne : ℬ.Nonempty :=
    ⟨0, Metric.mem_thickening_iff.mpr ⟨0, by simp [unitSquare2], by norm_num⟩⟩
  have hD_sup_le : Finset.sup' (Finset.Icc 1 2) ⟨1, by decide⟩
      (fun v => sSup ((fun y => ‖iteratedFDeriv ℝ v g y‖) '' ℬ)) ≤ 48 := by
    refine Finset.sup'_le _ _ fun v hv => csSup_le (hℬ_ne.image _) ?_
    rintro _ ⟨y, _, rfl⟩
    rcases Finset.mem_Icc.mp hv with ⟨hv1, hv2⟩
    interval_cases v
    · exact (norm_iteratedFDeriv_one_lemma51Fn_le hδ0 hδ1 y).trans (by norm_num)
    · exact norm_iteratedFDeriv_two_lemma51Fn_le hδ0.ne' y
  have hD_nonneg : 0 ≤ Finset.sup' (Finset.Icc 1 2) ⟨1, by decide⟩
      (fun v => sSup ((fun y => ‖iteratedFDeriv ℝ v g y‖) '' ℬ)) := by
    refine le_trans (Real.sSup_nonneg ?_)
      (Finset.le_sup' (fun v => sSup ((fun y => ‖iteratedFDeriv ℝ v g y‖) '' ℬ))
        (show 1 ∈ Finset.Icc 1 2 by decide))
    rintro _ ⟨y, _, rfl⟩; exact norm_nonneg _
  have hB_lt : 3 * (2 * Real.pi * Real.exp 1) ^ ((2 : ℝ) / 2) *
      ((2 : ℝ) + 1) ^ (2 + 2) / (Nat.factorial (2 + 1) : ℝ) < 972 := by
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    rw [show ((2 : ℝ) / 2) = 1 by norm_num, Real.rpow_one]
    have hprod : Real.pi * Real.exp 1 < 12 := by nlinarith [Real.pi_pos, Real.exp_pos 1]
    norm_num [Nat.factorial]; linarith
  have hrpow_n : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  have hrpow_n0 : 0 ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  have hrpow_eps : (ε / (1 : ℝ)) ^ (1 / (2 : ℝ)) = (1 : ℝ) / 10 ^ 6 := by
    rw [div_one, ← Real.sqrt_eq_rpow]
    norm_num [ε]
    rw [show (1000000000000 : ℝ) = 1000000 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), one_div]
  have hrhs_lt : (3 * (2 * Real.pi * Real.exp 1) ^ ((2 : ℝ) / 2) *
      ((2 : ℝ) + 1) ^ (2 + 2) / (Nat.factorial (2 + 1) : ℝ)) * d ^ (2 - 1 : ℕ) *
      ((2 : ℝ) ^ (-(1 / 2 : ℝ)) + 2 * d + (1 : ℝ)⁻¹ * d) *
      (ε / (1 : ℝ)) ^ (1 / (2 : ℝ)) * (1 / (1 : ℝ)) *
      Finset.sup' (Finset.Icc 1 2) ⟨1, by decide⟩
        (fun v => sSup ((fun y => ‖iteratedFDeriv ℝ v g y‖) '' ℬ)) < 1 := by
    rw [hrpow_eps]
    simp only [Nat.reduceSub, pow_one, inv_one, one_mul, div_one]
    have h1 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 2 * d + d ≤ 7 := by linarith
    have hB0 : 0 ≤ 3 * (2 * Real.pi * Real.exp 1) ^ ((2 : ℝ) / 2) *
        ((2 : ℝ) + 1) ^ (2 + 2) / (Nat.factorial (2 + 1) : ℝ) := by positivity
    have hterm1 : (3 * (2 * Real.pi * Real.exp 1) ^ ((2 : ℝ) / 2) *
        ((2 : ℝ) + 1) ^ (2 + 2) / (Nat.factorial (2 + 1) : ℝ)) * d ≤ 972 * 2 := by nlinarith
    have hterm2 : (3 * (2 * Real.pi * Real.exp 1) ^ ((2 : ℝ) / 2) *
        ((2 : ℝ) + 1) ^ (2 + 2) / (Nat.factorial (2 + 1) : ℝ)) * d *
        ((2 : ℝ) ^ (-(1 / 2 : ℝ)) + 2 * d + d) ≤ 972 * 2 * 7 := by
      nlinarith [mul_nonneg hB0 hd_pos.le]
    nlinarith
  have hlt1 : ENNReal.ofReal ((3 * (2 * Real.pi * Real.exp 1) ^ ((2 : ℝ) / 2) *
      ((2 : ℝ) + 1) ^ (2 + 2) / (Nat.factorial (2 + 1) : ℝ)) * d ^ (2 - 1 : ℕ) *
      ((2 : ℝ) ^ (-(1 / 2 : ℝ)) + 2 * d + (1 : ℝ)⁻¹ * d) *
      (ε / (1 : ℝ)) ^ (1 / (2 : ℝ)) * (1 / (1 : ℝ)) *
      Finset.sup' (Finset.Icc 1 2) ⟨1, by decide⟩
        (fun v => sSup ((fun y => ‖iteratedFDeriv ℝ v g y‖) '' ℬ))) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hrhs_lt
  exact not_le_of_gt hlt1 hineq

/-! ### Section 2: Refutation and Sharp Repairs of Lemma 5.2 -/

/-- For every `h > 0`, `g(x) = x² - h / 2` on `I = (-2√h, 2√h)` satisfies all hypotheses of
Lemma 5.2 (`\label{le001}`, `main.tex:918-920`) with `m = 2`, `d = 2`, yet the sublevel set
`{x ∈ I | |g x| < h}` has measure `2√(3h/2) > 2√h = 2 (2! h / 2)^{1/2}`. -/
theorem refute_lemma_5_2_small_h (h : ℝ) (hh : 0 < h) :
    let I := Set.Ioo (-2 * Real.sqrt h) (2 * Real.sqrt h)
    let g : ℝ → ℝ := fun x => x ^ 2 - h / 2
    Convex ℝ I ∧ I.Nonempty ∧ Bornology.IsBounded I ∧
      AnalyticOnNhd ℝ g (closure I) ∧
      (∀ x ∈ I, (2 : ℝ) ≤ |iteratedDeriv 2 g x|) ∧
      MeasureTheory.volume {x ∈ I | |g x| < h} = ENNReal.ofReal (2 * Real.sqrt (3 * h / 2)) ∧
      ENNReal.ofReal (2 * ((Nat.factorial 2 : ℝ) * h / 2) ^ (1 / (2 : ℝ))) <
        MeasureTheory.volume {x ∈ I | |g x| < h} := by
  intro I g
  have hvol : MeasureTheory.volume {x ∈ I | |g x| < h} =
      ENNReal.ofReal (2 * Real.sqrt (3 * h / 2)) := by
    have hset : {x ∈ I | |g x| < h} =
        Set.Ioo (-Real.sqrt (3 * h / 2)) (Real.sqrt (3 * h / 2)) := by
      ext x
      have hsq : Real.sqrt (3 * h / 2) < 2 * Real.sqrt h := by
        rw [show 2 * Real.sqrt h = Real.sqrt (4 * h) by
          rw [show (4 : ℝ) * h = 2 ^ 2 * h by ring, Real.sqrt_mul (by positivity),
            Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
      simp only [Set.mem_ofPred_eq, Set.mem_Ioo, I, g, abs_lt]
      have hiff : x ^ 2 < 3 * h / 2 ↔ -Real.sqrt (3 * h / 2) < x ∧ x < Real.sqrt (3 * h / 2) := by
        rw [← abs_lt]
        conv_lhs => rw [← sq_abs x, ← Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3 * h / 2)]
        rw [sq_lt_sq, abs_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      constructor
      · rintro ⟨_, _, hhi⟩; exact hiff.mp (by linarith)
      · rintro hx
        have hx2 := hiff.mpr hx
        exact ⟨⟨by linarith, by linarith⟩, by nlinarith [sq_nonneg x], by linarith⟩
    rw [hset, Real.volume_Ioo]
    congr 1; ring
  refine ⟨convex_Ioo _ _,
    ⟨(0 : ℝ), by dsimp [I]; constructor <;> nlinarith [Real.sqrt_pos.mpr hh]⟩,
    Metric.isBounded_Ioo _ _, ?_, ?_, hvol, ?_⟩
  · intro x _; exact (analyticAt_id.pow 2).sub analyticAt_const
  · intro x _
    have hd1 : deriv g = fun t => 2 * t := by
      ext t; exact ((hasDerivAt_pow 2 t).sub_const (h / 2)).deriv.trans (by ring)
    have hd2 : iteratedDeriv 2 g x = 2 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
      exact ((hasDerivAt_id x).const_mul 2).deriv.trans (by ring)
    rw [hd2]; norm_num
  · rw [hvol]
    have hrhs : 2 * ((Nat.factorial 2 : ℝ) * h / 2) ^ (1 / (2 : ℝ)) = 2 * Real.sqrt h := by
      norm_num [Nat.factorial]; rw [Real.sqrt_eq_rpow]
    rw [hrhs]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
    exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hh.le (by linarith)) (by norm_num)

/-- Disproof of the literal statement of Lemma 5.2 (`\label{le001}`, `main.tex:918-920`). -/
theorem refute_lemma_5_2 :
    ¬ (∀ (I : Set ℝ), Convex ℝ I → I.Nonempty → Bornology.IsBounded I →
      ∀ (g : ℝ → ℝ), AnalyticOnNhd ℝ g (closure I) →
      ∀ (m : ℕ), 0 < m → ∀ (d : ℝ), 0 < d →
      (∀ x ∈ I, d ≤ |iteratedDeriv m g x|) →
      ∀ (h : ℝ), 0 < h →
        MeasureTheory.volume {x ∈ I | |g x| < h} ≤
          ENNReal.ofReal (2 * ((Nat.factorial m : ℝ) * h / d) ^ (1 / (m : ℝ)))) := by
  intro hclaim
  obtain ⟨hconv, hne, hbd, han, hderiv, _, hlt⟩ := refute_lemma_5_2_small_h 1 zero_lt_one
  exact not_le_of_gt hlt (hclaim _ hconv hne hbd _ han 2 (by norm_num) 2 (by norm_num) hderiv 1
    zero_lt_one)

private lemma volume_diff_interior_eq_zero_of_convex {I : Set ℝ} (hI : Convex ℝ I) :
    MeasureTheory.volume (I \ interior I) = 0 := by
  have htriple : ∀ a ∈ I \ interior I, ∀ b ∈ I \ interior I, ∀ c ∈ I \ interior I,
      a < b → b < c → False := fun a ha b hb c hc hab hbc =>
    hb.2 (interior_maximal (Set.Ioo_subset_Icc_self.trans (hI.ordConnected.out ha.1 hc.1))
      isOpen_Ioo ⟨hab, hbc⟩)
  set J := I \ interior I
  have hfin : J.Finite := by
    rcases J.eq_empty_or_nonempty with hJ | ⟨a, ha⟩
    · simp [hJ]
    · have hlo : {x ∈ J | x < a}.Subsingleton := fun x hx y hy => by
        rcases lt_trichotomy x y with hxy | rfl | hyx
        · exact False.elim (htriple x hx.1 y hy.1 a ha hxy hy.2)
        · rfl
        · exact False.elim (htriple y hy.1 x hx.1 a ha hyx hx.2)
      have hhi : {x ∈ J | a < x}.Subsingleton := fun x hx y hy => by
        rcases lt_trichotomy x y with hxy | rfl | hyx
        · exact False.elim (htriple a ha x hx.1 y hy.1 hx.2 hxy)
        · rfl
        · exact False.elim (htriple a ha y hy.1 x hx.1 hy.2 hyx)
      have hcov : J ⊆ ({a} : Set ℝ) ∪ {x ∈ J | x < a} ∪ {x ∈ J | a < x} := fun x hx => by
        rcases lt_trichotomy x a with hxa | rfl | hax
        · exact Or.inl (Or.inr ⟨hx, hxa⟩)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨hx, hax⟩
      exact ((Set.finite_singleton a).union hlo.finite |>.union hhi.finite).subset hcov
  exact hfin.measure_zero _

private lemma volume_inter_interior_eq_of_convex {I S : Set ℝ} (hI : Convex ℝ I) (hS : S ⊆ I) :
    MeasureTheory.volume S = MeasureTheory.volume (S ∩ interior I) := by
  have hnull : MeasureTheory.volume (S \ interior I) = 0 :=
    MeasureTheory.measure_mono_null (t := I \ interior I) (fun x hx => ⟨hS hx.1, hx.2⟩)
      (volume_diff_interior_eq_zero_of_convex hI)
  have hunion : S ⊆ (S ∩ interior I) ∪ (S \ interior I) := fun x hx => by
    by_cases hxi : x ∈ interior I
    · exact Or.inl ⟨hx, hxi⟩
    · exact Or.inr ⟨hx, hxi⟩
  refine le_antisymm ?_ (MeasureTheory.measure_mono Set.inter_subset_left)
  calc
    MeasureTheory.volume S ≤ MeasureTheory.volume ((S ∩ interior I) ∪ (S \ interior I)) :=
      MeasureTheory.measure_mono hunion
    _ ≤ MeasureTheory.volume (S ∩ interior I) + MeasureTheory.volume (S \ interior I) :=
      MeasureTheory.measure_union_le _ _
    _ = MeasureTheory.volume (S ∩ interior I) := by rw [hnull, add_zero]

private lemma const_sign_of_continuousOn_convex {U : Set ℝ} (hU : Convex ℝ U) {f : ℝ → ℝ}
    (hf : ContinuousOn f U) {d : ℝ} (hd : 0 < d) (habs : ∀ x ∈ U, d ≤ |f x|) :
    (∀ x ∈ U, d ≤ f x) ∨ (∀ x ∈ U, f x ≤ -d) := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨⟨x₁, hx₁, h1⟩, ⟨x₂, hx₂, h2⟩⟩
  have h1' : f x₁ ≤ -d := by
    have := habs x₁ hx₁
    rcases le_or_gt 0 (f x₁) with hp | hn <;>
      [rw [abs_of_nonneg hp] at this; rw [abs_of_neg hn] at this] <;> linarith
  have h2' : d ≤ f x₂ := by
    have := habs x₂ hx₂
    rcases le_or_gt 0 (f x₂) with hp | hn <;>
      [rw [abs_of_nonneg hp] at this; rw [abs_of_neg hn] at this] <;> linarith
  have h0 : (0 : ℝ) ∈ f '' U :=
    hU.isPreconnected.intermediate_value hx₁ hx₂ hf ⟨by linarith, by linarith⟩
  obtain ⟨x₀, hx₀, hfx₀⟩ := h0
  have := habs x₀ hx₀
  rw [hfx₀, abs_zero] at this
  linarith

/-- Sharp repair of Lemma 5.2 in the `m = 1` case: on any convex set `I ⊆ ℝ`, if `g` is `C¹` on
`I` and `|g'(x)| ≥ d > 0` on `I`, then `volume {x ∈ I | |g x| < h} ≤ ENNReal.ofReal (2 * h / d)`. -/
theorem lemma_5_2_case_m_eq_one {I : Set ℝ} (hI : Convex ℝ I) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g I) {d h : ℝ} (hd : 0 < d) (hh : 0 < h)
    (hderiv : ∀ x ∈ I, d ≤ |deriv g x|) :
    MeasureTheory.volume {x ∈ I | |g x| < h} ≤ ENNReal.ofReal (2 * h / d) := by
  set S := {x ∈ I | |g x| < h}
  rw [volume_inter_interior_eq_of_convex hI (S := S) fun _ hx => hx.1]
  have hcont_d : ContinuousOn (deriv g) (interior I) :=
    ((hg.mono interior_subset).continuousOn_iteratedDerivWithin le_rfl
      isOpen_interior.uniqueDiffOn).congr fun x hx => by
      rw [iteratedDerivWithin_one, derivWithin_of_isOpen isOpen_interior hx]
  have hdiff : DifferentiableOn ℝ g (interior I) :=
    (hg.mono interior_subset).differentiableOn (by simp)
  have hsign := const_sign_of_continuousOn_convex hI.interior hcont_d hd
    fun x hx => hderiv x (interior_subset hx)
  refine le_trans (Real.volume_le_diam _) (Metric.ediam_le fun a ha b hb => ?_)
  rw [edist_dist, Real.dist_eq]
  suffices |a - b| ≤ 2 * h / d from ENNReal.ofReal_le_ofReal this
  have hpair : ∀ x ∈ S ∩ interior I, ∀ y ∈ S ∩ interior I, x < y → y - x ≤ 2 * h / d := by
    intro x hx y hy hxy
    have hsub : Set.Icc x y ⊆ interior I := hI.interior.ordConnected.out hx.2 hy.2
    have hsub_int : interior (Set.Icc x y) ⊆ interior I := by
      rw [interior_Icc]; exact Set.Ioo_subset_Icc_self.trans hsub
    have hcont : ContinuousOn g (Set.Icc x y) := hdiff.continuousOn.mono hsub
    have hdiff_oo : DifferentiableOn ℝ g (interior (Set.Icc x y)) := hdiff.mono hsub_int
    have hgap : d * (y - x) ≤ |g y - g x| := by
      rcases hsign with hpos | hneg
      · exact ((convex_Icc x y).mul_sub_le_image_sub_of_le_deriv hcont hdiff_oo
          (fun t ht => hpos t (hsub_int ht))
          x (Set.left_mem_Icc.mpr hxy.le) y (Set.right_mem_Icc.mpr hxy.le) hxy.le).trans
          (le_abs_self _)
      · have hle := (convex_Icc x y).image_sub_le_mul_sub_of_deriv_le hcont hdiff_oo
          (fun t ht => hneg t (hsub_int ht))
          x (Set.left_mem_Icc.mpr hxy.le) y (Set.right_mem_Icc.mpr hxy.le) hxy.le
        exact (show d * (y - x) ≤ -(g y - g x) by linarith).trans (neg_le_abs _)
    have hg_lt : |g y - g x| < 2 * h := by
      have hx1 : |g x| < h := hx.1.2
      have hy1 : |g y| < h := hy.1.2
      linarith [abs_sub (g y) (g x)]
    exact (le_div_iff₀ hd).mpr (by linarith)
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [abs_of_neg (sub_neg.mpr hab), neg_sub]; exact hpair a ha b hb hab
  · simp only [sub_self, abs_zero]; positivity
  · rw [abs_of_pos (sub_pos.mpr hba)]; exact hpair b hb a ha hba

private lemma volume_sublevel_convex_deriv_nonneg {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (interior I)) {d h : ℝ} (hd : 0 < d) (hh : 0 < h)
    (hf_ge : ∀ x ∈ interior I, d ≤ iteratedDeriv 2 f x) :
    MeasureTheory.volume ({x ∈ I | |f x| < h} ∩ interior I ∩ {x | 0 ≤ deriv f x}) ≤
      ENNReal.ofReal (2 * Real.sqrt (h / d)) := by
  have hf_diff : DifferentiableOn ℝ f (interior I) := hf.differentiableOn (by simp)
  have hf'_diff : DifferentiableOn ℝ (deriv f) (interior I) :=
    (hf.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num)
      isOpen_interior.uniqueDiffOn).congr fun x hx => by
      rw [iteratedDerivWithin_one, derivWithin_of_isOpen isOpen_interior hx]
  have hf'' : ∀ x ∈ interior I, d ≤ deriv (deriv f) x := fun x hx => by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hf_ge x hx
  refine le_trans (Real.volume_le_diam _) (Metric.ediam_le fun a ha b hb => ?_)
  rw [edist_dist, Real.dist_eq]
  suffices |a - b| ≤ 2 * Real.sqrt (h / d) from ENNReal.ofReal_le_ofReal this
  have hpair : ∀ x ∈ {x ∈ I | |f x| < h} ∩ interior I ∩ {x | 0 ≤ deriv f x},
      ∀ y ∈ {x ∈ I | |f x| < h} ∩ interior I ∩ {x | 0 ≤ deriv f x},
      x < y → y - x ≤ 2 * Real.sqrt (h / d) := by
    intro x hx y hy hxy
    have hsub : Set.Icc x y ⊆ interior I := hI.interior.ordConnected.out hx.1.2 hy.1.2
    have hsub_int : interior (Set.Icc x y) ⊆ interior I := by
      rw [interior_Icc]; exact Set.Ioo_subset_Icc_self.trans hsub
    let F : ℝ → ℝ := fun t => f t - (d / 2) * (t - x) ^ 2
    have hF_mono : MonotoneOn F (Set.Icc x y) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc x y) ?_ ?_ ?_
      · exact (hf_diff.continuousOn.mono hsub).sub
          ((continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).continuousOn)
      · exact (hf_diff.mono hsub_int).sub
          (((differentiable_fun_id.sub_const x).pow 2).const_mul (d / 2) |>.differentiableOn)
      · intro t ht
        have ht' : t ∈ Set.Ioo x y := by simpa [interior_Icc] using ht
        have htI : t ∈ interior I := hsub (Set.Ioo_subset_Icc_self ht')
        have hxt : Set.Icc x t ⊆ interior I := hI.interior.ordConnected.out hx.1.2 htI
        have hxt_int : interior (Set.Icc x t) ⊆ interior I := by
          rw [interior_Icc]; exact Set.Ioo_subset_Icc_self.trans hxt
        have hderiv_t : d * (t - x) ≤ deriv f t - deriv f x :=
          (convex_Icc x t).mul_sub_le_image_sub_of_le_deriv (hf'_diff.continuousOn.mono hxt)
            (hf'_diff.mono hxt_int) (fun s hs => hf'' s (hxt_int hs))
            x (Set.left_mem_Icc.mpr ht'.1.le) t (Set.right_mem_Icc.mpr ht'.1.le) ht'.1.le
        have hf_at : HasDerivAt f (deriv f t) t :=
          (hf_diff.differentiableAt (isOpen_interior.mem_nhds htI)).hasDerivAt
        have hquad : HasDerivAt (fun s => (d / 2) * (s - x) ^ 2) (d * (t - x)) t := by
          convert (((hasDerivAt_id t).sub_const x).fun_pow 2).const_mul (d / 2) using 1
          · rfl
          · norm_num; ring
        have hd_eq : deriv (fun s => f s - (d / 2) * (s - x) ^ 2) t = deriv f t - d * (t - x) :=
          (hf_at.fun_sub hquad).deriv
        rw [hd_eq]
        have hx0 : 0 ≤ deriv f x := hx.2
        linarith
    have hFab := hF_mono (Set.left_mem_Icc.mpr hxy.le) (Set.right_mem_Icc.mpr hxy.le) hxy.le
    simp only [F, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, sub_zero] at hFab
    have hfx_lt : |f x| < h := hx.1.1.2
    have hfy_lt : |f y| < h := hy.1.1.2
    have hsq : (y - x) ^ 2 < 4 * (h / d) := by
      rw [show 4 * (h / d) = (4 * h) / d by ring, lt_div_iff₀ hd]
      linarith [abs_lt.mp hfx_lt, abs_lt.mp hfy_lt]
    rw [← Real.sqrt_sq (sub_nonneg.mpr hxy.le)]
    calc
      Real.sqrt ((y - x) ^ 2) ≤ Real.sqrt (4 * (h / d)) := (Real.sqrt_lt_sqrt (sq_nonneg _) hsq).le
      _ = 2 * Real.sqrt (h / d) := by
        rw [show (4 : ℝ) * (h / d) = 2 ^ 2 * (h / d) by ring, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num)]
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [abs_of_neg (sub_neg.mpr hab), neg_sub]; exact hpair a ha b hb hab
  · simp only [sub_self, abs_zero]; positivity
  · rw [abs_of_pos (sub_pos.mpr hba)]; exact hpair b hb a ha hba

private lemma volume_sublevel_convex_deriv_nonpos {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (interior I)) {d h : ℝ} (hd : 0 < d) (hh : 0 < h)
    (hf_ge : ∀ x ∈ interior I, d ≤ iteratedDeriv 2 f x) :
    MeasureTheory.volume ({x ∈ I | |f x| < h} ∩ interior I ∩ {x | deriv f x ≤ 0}) ≤
      ENNReal.ofReal (2 * Real.sqrt (h / d)) := by
  have hf_diff : DifferentiableOn ℝ f (interior I) := hf.differentiableOn (by simp)
  have hf'_diff : DifferentiableOn ℝ (deriv f) (interior I) :=
    (hf.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num)
      isOpen_interior.uniqueDiffOn).congr fun x hx => by
      rw [iteratedDerivWithin_one, derivWithin_of_isOpen isOpen_interior hx]
  have hf'' : ∀ x ∈ interior I, d ≤ deriv (deriv f) x := fun x hx => by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hf_ge x hx
  refine le_trans (Real.volume_le_diam _) (Metric.ediam_le fun a ha b hb => ?_)
  rw [edist_dist, Real.dist_eq]
  suffices |a - b| ≤ 2 * Real.sqrt (h / d) from ENNReal.ofReal_le_ofReal this
  have hpair : ∀ x ∈ {x ∈ I | |f x| < h} ∩ interior I ∩ {x | deriv f x ≤ 0},
      ∀ y ∈ {x ∈ I | |f x| < h} ∩ interior I ∩ {x | deriv f x ≤ 0},
      x < y → y - x ≤ 2 * Real.sqrt (h / d) := by
    intro x hx y hy hxy
    have hsub : Set.Icc x y ⊆ interior I := hI.interior.ordConnected.out hx.1.2 hy.1.2
    have hsub_int : interior (Set.Icc x y) ⊆ interior I := by
      rw [interior_Icc]; exact Set.Ioo_subset_Icc_self.trans hsub
    let H : ℝ → ℝ := fun t => -f t + (d / 2) * (y - t) ^ 2
    have hH_mono : MonotoneOn H (Set.Icc x y) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc x y) ?_ ?_ ?_
      · exact (hf_diff.continuousOn.mono hsub).neg.add
          ((continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).continuousOn)
      · exact (hf_diff.mono hsub_int).neg.add
          (((((differentiable_const y).sub differentiable_fun_id).pow 2).const_mul
            (d / 2)).differentiableOn)
      · intro t ht
        have ht' : t ∈ Set.Ioo x y := by simpa [interior_Icc] using ht
        have htI : t ∈ interior I := hsub (Set.Ioo_subset_Icc_self ht')
        have hty : Set.Icc t y ⊆ interior I := hI.interior.ordConnected.out htI hy.1.2
        have hty_int : interior (Set.Icc t y) ⊆ interior I := by
          rw [interior_Icc]; exact Set.Ioo_subset_Icc_self.trans hty
        have hderiv_t : d * (y - t) ≤ deriv f y - deriv f t :=
          (convex_Icc t y).mul_sub_le_image_sub_of_le_deriv (hf'_diff.continuousOn.mono hty)
            (hf'_diff.mono hty_int) (fun s hs => hf'' s (hty_int hs))
            t (Set.left_mem_Icc.mpr ht'.2.le) y (Set.right_mem_Icc.mpr ht'.2.le) ht'.2.le
        have hf_at : HasDerivAt f (deriv f t) t :=
          (hf_diff.differentiableAt (isOpen_interior.mem_nhds htI)).hasDerivAt
        have hquad : HasDerivAt (fun s => (d / 2) * (y - s) ^ 2) (-d * (y - t)) t := by
          convert (((hasDerivAt_id t).const_sub y).fun_pow 2).const_mul (d / 2) using 1
          · rfl
          · norm_num; ring
        have hd_eq : deriv (fun s => -f s + (d / 2) * (y - s) ^ 2) t =
            -deriv f t + -d * (y - t) := (hf_at.fun_neg.fun_add hquad).deriv
        rw [hd_eq]
        have hy0 : deriv f y ≤ 0 := hy.2
        linarith
    have hHab := hH_mono (Set.left_mem_Icc.mpr hxy.le) (Set.right_mem_Icc.mpr hxy.le) hxy.le
    simp only [H, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero] at hHab
    have hfx_lt : |f x| < h := hx.1.1.2
    have hfy_lt : |f y| < h := hy.1.1.2
    have hsq : (y - x) ^ 2 < 4 * (h / d) := by
      rw [show 4 * (h / d) = (4 * h) / d by ring, lt_div_iff₀ hd]
      linarith [abs_lt.mp hfx_lt, abs_lt.mp hfy_lt]
    rw [← Real.sqrt_sq (sub_nonneg.mpr hxy.le)]
    calc
      Real.sqrt ((y - x) ^ 2) ≤ Real.sqrt (4 * (h / d)) := (Real.sqrt_lt_sqrt (sq_nonneg _) hsq).le
      _ = 2 * Real.sqrt (h / d) := by
        rw [show (4 : ℝ) * (h / d) = 2 ^ 2 * (h / d) by ring, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num)]
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [abs_of_neg (sub_neg.mpr hab), neg_sub]; exact hpair a ha b hb hab
  · simp only [sub_self, abs_zero]; positivity
  · rw [abs_of_pos (sub_pos.mpr hba)]; exact hpair b hb a ha hba

/-- Sharp repair of Lemma 5.2 in the `m = 2` case: on any convex set `I ⊆ ℝ`, if `g` is `C²` on
`I` and `|g''(x)| ≥ d > 0` on `I`, then `volume {x ∈ I | |g x| < h} ≤ ENNReal.ofReal (4 √(h / d))`.
This bound `4 √(h / d) = 2√2 · (2! h / d)^{1/2}` is optimal. -/
theorem lemma_5_2_repaired_m_eq_two {I : Set ℝ} (hI : Convex ℝ I) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g I) {d h : ℝ} (hd : 0 < d) (hh : 0 < h)
    (hderiv : ∀ x ∈ I, d ≤ |iteratedDeriv 2 g x|) :
    MeasureTheory.volume {x ∈ I | |g x| < h} ≤ ENNReal.ofReal (4 * Real.sqrt (h / d)) := by
  set S := {x ∈ I | |g x| < h}
  rw [volume_inter_interior_eq_of_convex hI (S := S) fun _ hx => hx.1]
  have hinner : ∀ (f : ℝ → ℝ), ContDiffOn ℝ 2 f (interior I) →
      (∀ x ∈ interior I, d ≤ iteratedDeriv 2 f x) →
      MeasureTheory.volume ({x ∈ I | |f x| < h} ∩ interior I) ≤
        ENNReal.ofReal (4 * Real.sqrt (h / d)) := fun f hf hf_ge => by
    set S₀ := {x ∈ I | |f x| < h} ∩ interior I
    calc
      MeasureTheory.volume S₀ ≤ MeasureTheory.volume
          ((S₀ ∩ {x | 0 ≤ deriv f x}) ∪ (S₀ ∩ {x | deriv f x ≤ 0})) :=
        MeasureTheory.measure_mono fun x hx => by
          rcases le_total 0 (deriv f x) with h0 | h0
          · exact Or.inl ⟨hx, h0⟩
          · exact Or.inr ⟨hx, h0⟩
      _ ≤ MeasureTheory.volume (S₀ ∩ {x | 0 ≤ deriv f x}) +
          MeasureTheory.volume (S₀ ∩ {x | deriv f x ≤ 0}) := MeasureTheory.measure_union_le _ _
      _ ≤ ENNReal.ofReal (2 * Real.sqrt (h / d)) + ENNReal.ofReal (2 * Real.sqrt (h / d)) :=
          add_le_add (volume_sublevel_convex_deriv_nonneg hI hf hd hh hf_ge)
            (volume_sublevel_convex_deriv_nonpos hI hf hd hh hf_ge)
      _ = ENNReal.ofReal (4 * Real.sqrt (h / d)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  have hcont2 : ContinuousOn (iteratedDeriv 2 g) (interior I) :=
    ((hg.mono interior_subset).continuousOn_iteratedDerivWithin le_rfl
      isOpen_interior.uniqueDiffOn).congr fun x hx =>
      (iteratedDerivWithin_eq_iteratedDeriv isOpen_interior.uniqueDiffOn
        ((isOpen_interior.contDiffOn_iff.mp (hg.mono interior_subset) hx).of_le le_rfl) hx).symm
  rcases const_sign_of_continuousOn_convex hI.interior hcont2 hd
      fun x hx => hderiv x (interior_subset hx) with hpos | hneg
  · exact hinner g (hg.mono interior_subset) hpos
  · have hneg_abs : S ∩ interior I = {x ∈ I | |(-g) x| < h} ∩ interior I := by
      ext x; simp [S, abs_neg]
    rw [hneg_abs]
    exact hinner (-g) (hg.mono interior_subset).neg
      fun x hx => by rw [iteratedDeriv_neg]; linarith [hneg x hx]

/-- Sharpness of `lemma_5_2_repaired_m_eq_two`: equality holds for `g(x) = x² - h` on
`I = (-2√h, 2√h)` with `d = 2`, achieving `4 √(h / 2) = 2 √(2 h)`. -/
theorem lemma_5_2_repaired_m_eq_two_sharp {h : ℝ} (hh : 0 < h) :
    let I := Set.Ioo (-2 * Real.sqrt h) (2 * Real.sqrt h)
    let g : ℝ → ℝ := fun x => x ^ 2 - h
    ContDiffOn ℝ 2 g I ∧ (∀ x ∈ I, (2 : ℝ) ≤ |iteratedDeriv 2 g x|) ∧
      MeasureTheory.volume {x ∈ I | |g x| < h} = ENNReal.ofReal (4 * Real.sqrt (h / 2)) := by
  intro I g
  refine ⟨(contDiff_fun_id.pow 2 |>.sub contDiff_const).contDiffOn, fun x _ => ?_, ?_⟩
  · have hd1 : deriv g = fun t => 2 * t := by
      ext t; exact ((hasDerivAt_pow 2 t).sub_const h).deriv.trans (by ring)
    have hd2 : iteratedDeriv 2 g x = 2 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
      exact ((hasDerivAt_id x).const_mul 2).deriv.trans (by ring)
    rw [hd2]; norm_num
  · have hset : {x ∈ I | |g x| < h} =
        Set.Ioo (-Real.sqrt (2 * h)) (Real.sqrt (2 * h)) \ {(0 : ℝ)} := by
      ext x
      have hsq : Real.sqrt (2 * h) < 2 * Real.sqrt h := by
        rw [show 2 * Real.sqrt h = Real.sqrt (4 * h) by
          rw [show (4 : ℝ) * h = 2 ^ 2 * h by ring, Real.sqrt_mul (by norm_num),
            Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_Ioo, Set.mem_singleton_iff, I, g, abs_lt]
      have hiff : x ^ 2 < 2 * h ↔ -Real.sqrt (2 * h) < x ∧ x < Real.sqrt (2 * h) := by
        rw [← abs_lt]
        conv_lhs => rw [← sq_abs x, ← Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * h)]
        rw [sq_lt_sq, abs_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      constructor
      · rintro ⟨_, hlo, hhi⟩
        have hx0 : x ≠ 0 := by rintro rfl; linarith
        exact ⟨hiff.mp (by linarith), hx0⟩
      · rintro ⟨hx, hx0⟩
        have hx2 := hiff.mpr hx
        have hxpos : 0 < x ^ 2 := sq_pos_iff.mpr hx0
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    rw [hset, MeasureTheory.measure_sdiff_null (MeasureTheory.measure_singleton (0 : ℝ)),
      Real.volume_Ioo]
    congr 1
    have hrt : 2 * Real.sqrt (h / 2) = Real.sqrt (2 * h) := by
      calc
        2 * Real.sqrt (h / 2) = Real.sqrt (2 ^ 2) * Real.sqrt (h / 2) := by
          rw [Real.sqrt_sq (by norm_num)]
        _ = Real.sqrt (2 ^ 2 * (h / 2)) :=
          (Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2) (h / 2)).symm
        _ = Real.sqrt (2 * h) := by congr 1; ring
    rw [sub_neg_eq_add, ← hrt]; ring

/-! ### Section 3: Refutation of Literal Lemma 5.3 -/

/-- The matrix $M(\xi) = \langle k, t \omega(\xi) \rangle I_N + \mathrm{diag}(\theta^t_1(\xi),
\dots, \theta^t_N(\xi)) + P_t(\xi)$ from Lemma 5.3 (`main.tex:929`). -/
def lemma53Matrix {n N : ℕ} (k : Fin n → ℤ) (t : ℝ)
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (θ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (P : EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : Matrix (Fin N) (Fin N) ℝ :=
  intDot k (t • ω ξ) • (1 : Matrix (Fin N) (Fin N) ℝ) +
    Matrix.diagonal (fun j => θ j ξ) + P ξ

lemma lemma53Matrix_def {n N : ℕ} (k : Fin n → ℤ) (t : ℝ)
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (θ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (P : EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    lemma53Matrix k t ω θ P ξ =
      intDot k (t • ω ξ) • (1 : Matrix (Fin N) (Fin N) ℝ) +
        Matrix.diagonal (fun j => θ j ξ) + P ξ := by
  rfl

/-- The singular/large-inverse set $R_k^t(\alpha) = \{\xi \in S : \neg \mathrm{IsUnit}(M(\xi))
\lor \|M(\xi)^{-1}\| > |k|^\tau / (t \alpha)\}$ from Lemma 5.3 (`main.tex:933`), guarding
Mathlib's totalized `0⁻¹ = 0` on non-invertible matrices. -/
noncomputable def lemma53BadSet {n N : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) (k : Fin n → ℤ)
    (t : ℝ) (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (θ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (P : EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ)
    (τ α : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {ξ ∈ S | ¬ IsUnit (lemma53Matrix k t ω θ P ξ) ∨
    (l1IntNorm k : ℝ) ^ τ / (t * α) < ‖(lemma53Matrix k t ω θ P ξ)⁻¹‖}

@[simp]
lemma mem_lemma53BadSet_iff {n N : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))} {k : Fin n → ℤ}
    {t τ α : ℝ} {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {θ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    {P : EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ}
    {ξ : EuclideanSpace ℝ (Fin n)} :
    ξ ∈ lemma53BadSet S k t ω θ P τ α ↔
      ξ ∈ S ∧ (¬ IsUnit (lemma53Matrix k t ω θ P ξ) ∨
        (l1IntNorm k : ℝ) ^ τ / (t * α) < ‖(lemma53Matrix k t ω θ P ξ)⁻¹‖) := by
  rfl

/-- The compact 1D interval domain `[1, 2] ⊆ EuclideanSpace ℝ (Fin 1)` used to refute literal
Lemma 5.3. -/
def unitIntervalShift1 : Set (EuclideanSpace ℝ (Fin 1)) :=
  {ξ | ξ 0 ∈ Set.Icc (1 : ℝ) 2}

lemma unitIntervalShift1_def :
    unitIntervalShift1 = {ξ : EuclideanSpace ℝ (Fin 1) | ξ 0 ∈ Set.Icc (1 : ℝ) 2} := by
  rfl

private lemma isCompact_unitIntervalShift1 : IsCompact unitIntervalShift1 := by
  have h : unitIntervalShift1 =
      (EuclideanSpace.equiv (Fin 1) ℝ) ⁻¹' Set.univ.pi (fun _ => Set.Icc (1 : ℝ) 2) := by
    ext ξ
    simp only [unitIntervalShift1_def, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi,
      Set.mem_univ, forall_const, Fin.forall_fin_one]
    rfl
  rw [h]
  exact (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ => isCompact_Icc)

private lemma isConnected_unitIntervalShift1 : IsConnected unitIntervalShift1 := by
  refine ⟨⟨WithLp.toLp 2 ![1], by simp [unitIntervalShift1_def]⟩, ?_⟩
  have hconv : Convex ℝ unitIntervalShift1 := fun x hx y hy a b ha hb hab => by
    simp only [unitIntervalShift1_def, Set.mem_ofPred_eq, Set.mem_Icc, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
  exact hconv.isPreconnected

private lemma diam_unitIntervalShift1_pos : 0 < Metric.diam unitIntervalShift1 := by
  let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let x₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
  have hdist : 0 < dist x₁ x₂ := dist_pos.mpr fun h => by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h
    norm_num [x₁, x₂] at h0
  exact lt_of_lt_of_le hdist (Metric.dist_le_diam_of_mem isCompact_unitIntervalShift1.isBounded
    (by simp [unitIntervalShift1_def, x₁]) (by simp [unitIntervalShift1_def, x₂]))

private lemma volume_unitIntervalShift1 : MeasureTheory.volume unitIntervalShift1 = 1 := by
  have hmeas : MeasurableSet unitIntervalShift1 := isCompact_unitIntervalShift1.measurableSet
  have hpre : (@WithLp.toLp 2 (Fin 1 → ℝ)) ⁻¹' unitIntervalShift1 =
      Set.univ.pi (fun _ : Fin 1 => Set.Icc (1 : ℝ) 2) := by
    ext x
    simp only [Set.mem_preimage, unitIntervalShift1_def, Set.mem_ofPred_eq, Set.mem_pi,
      Set.mem_univ, forall_const, Fin.forall_fin_one]
  rw [← (PiLp.volume_preserving_toLp (Fin 1)).measure_preimage hmeas.nullMeasurableSet,
    hpre, MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi]
  simp [show (2 : ℝ) - 1 = 1 by norm_num]

private lemma isRussmannNondegenerate_id_unitIntervalShift1 :
    IsRussmannNondegenerate (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      unitIntervalShift1 := by
  rw [isRussmannNondegenerate_def]
  intro y hy
  refine ⟨WithLp.toLp 2 ![1], by simp [unitIntervalShift1_def], ?_⟩
  simp only [id_eq, PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial]
  intro hzero
  have hy0 : y 0 = 0 := by simpa using hzero
  exact hy (PiLp.ext fun i => by fin_cases i; exact hy0)

/-- Disproof of literal Lemma 5.3 (`\label{l2}`, `main.tex:926-945`) for every fixed positive
bound `σ > 0`: even on `S = [1, 2] ⊆ ℝ¹`, `N = 1`, `ω = id` (real analytic and Rüssmann
non-degenerate), no choice of `L, K₀, c` (independent of `t, ε, α`) can validate the bound
without a `t`-dependent or smallness condition on `θ^t`. -/
theorem refute_lemma_5_3_of_pos_bound (σ : ℝ) (hσ : 0 < σ) :
    ¬ (∃ (L K₀ : ℕ), 0 < L ∧ 0 < K₀ ∧
      ∀ (τ : ℝ), (1 : ℝ) * L + 1 < τ →
      ∃ (c ε₀ α₀ : ℝ), 0 < ε₀ ∧ 0 < α₀ ∧
      ∀ (t : ℝ), 0 < t → t < 1 →
      ∀ (θ : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ),
        (∀ j, ContDiff ℝ (L : WithTop ℕ∞) (θ j) ∧
          ∀ ξ ∈ unitIntervalShift1, ∀ v ≤ L, ‖iteratedFDeriv ℝ v (θ j) ξ‖ ≤ σ) →
      ∀ (P : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ),
        ContDiff ℝ (L : WithTop ℕ∞) P →
        (∀ ξ ∈ unitIntervalShift1, ∀ v ≤ L, ‖iteratedFDeriv ℝ v P ξ‖ ≤ ε₀) →
      ∀ (α : ℝ), 0 < α → α < α₀ →
      ∀ (k : Fin 1 → ℤ), K₀ < l1IntNorm k →
        MeasureTheory.volume (lemma53BadSet unitIntervalShift1 k t id θ P τ α) ≤
          ENNReal.ofReal (c * t ^ (-((1 : ℝ) - 1) / (L : ℝ)) *
            (Metric.diam unitIntervalShift1) ^ (1 - 1 : ℕ) *
            (α / (l1IntNorm k : ℝ) ^ (τ - 1)) ^ (1 / (L : ℝ)))) := by
  rintro ⟨L, K₀, hL, hK₀, hτ_claim⟩
  let τ : ℝ := (L : ℝ) + 2
  obtain ⟨c, ε₀, α₀, hε₀, hα₀, hmain⟩ := hτ_claim τ (by dsimp [τ]; linarith)
  let k : Fin 1 → ℤ := fun _ => (K₀ + 1 : ℤ)
  have hk_norm : l1IntNorm k = K₀ + 1 := by
    rw [l1IntNorm_def, Fin.sum_univ_one]
    simp only [k]
    rw [show (K₀ : ℤ) + 1 = ((K₀ + 1 : ℕ) : ℤ) by push_cast; rfl, Int.natAbs_natCast]
  let t : ℝ := min (1 / 2 : ℝ) (σ / (4 * ((K₀ : ℝ) + 1)))
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let L_θ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (-(((K₀ : ℝ) + 1) * t)) • EuclideanSpace.proj (0 : Fin 1)
  let θ : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ξ => L_θ ξ
  have hθ_spec : ∀ j, ContDiff ℝ (L : WithTop ℕ∞) (θ j) ∧
      ∀ ξ ∈ unitIntervalShift1, ∀ v ≤ L, ‖iteratedFDeriv ℝ v (θ j) ξ‖ ≤ σ := by
    intro j
    have hfun : θ j = L_θ := rfl
    refine ⟨by rw [hfun]; exact L_θ.contDiff.of_le le_top, fun ξ hξ v _ => ?_⟩
    have hkt_le : ((K₀ : ℝ) + 1) * t ≤ σ / 4 := by
      have ht_le : t ≤ σ / (4 * ((K₀ : ℝ) + 1)) := min_le_right _ _
      calc ((K₀ : ℝ) + 1) * t ≤ ((K₀ : ℝ) + 1) * (σ / (4 * ((K₀ : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left ht_le (by positivity)
        _ = σ / 4 := by field_simp
    have hLθ_norm : ‖L_θ‖ ≤ σ / 4 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
      simp only [L_θ, smul_apply, EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul,
        Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_pos (show 0 < ((K₀ : ℝ) + 1) * t by positivity)]
      have hx0 : |x.ofLp 0| ≤ ‖x‖ := PiLp.norm_apply_le x 0
      exact mul_le_mul hkt_le hx0 (abs_nonneg _) (by positivity)
    rcases v with _ | _ | v
    · rw [hfun, norm_iteratedFDeriv_zero]
      simp only [L_θ, smul_apply, EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul,
        Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_pos (show 0 < ((K₀ : ℝ) + 1) * t by positivity)]
      have hξ0 : |ξ.ofLp 0| ≤ 2 := by
        have := hξ
        simp only [unitIntervalShift1_def, Set.mem_ofPred_eq, Set.mem_Icc] at this
        rw [abs_of_nonneg (by linarith [this.1])]; exact this.2
      exact (mul_le_mul hkt_le hξ0 (abs_nonneg _) (by positivity)).trans (by linarith)
    · rw [hfun, norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]; linarith
    · rw [hfun]
      have h1 : fderiv ℝ (⇑L_θ) = fun _ => L_θ := funext fun _ => L_θ.fderiv
      have h2 : fderiv ℝ (fderiv ℝ (⇑L_θ)) = 0 := by rw [h1]; ext x u; simp
      have hind : ∀ n : ℕ, iteratedFDeriv ℝ (n + 2) L_θ = 0 := by
        intro n; induction n with
        | zero =>
          ext x m; have hm : m = ![m 0, m 1] := funext fun i => by fin_cases i <;> rfl
          rw [hm, iteratedFDeriv_two_apply, h2]; simp
        | succ n ih => ext x m; rw [iteratedFDeriv_succ_apply_left, ih]; simp
      rw [hind v]; simp [hσ.le]
  let P : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ => 0
  have hP_bd : ∀ ξ ∈ unitIntervalShift1, ∀ v ≤ L, ‖iteratedFDeriv ℝ v P ξ‖ ≤ ε₀ := fun ξ _ v _ => by
    rcases v with _ | v
    · simp [P, hε₀.le]
    · simp only [P]; rw [iteratedFDeriv_succ_const]; simp [hε₀.le]
  let C : ℝ := max c 1
  let α : ℝ := min (α₀ / 2) (1 / (2 * C) ^ L)
  have hineq := hmain t ht0 ht1 θ hθ_spec P contDiff_const hP_bd α
    (lt_min (by positivity) (by positivity))
    (lt_of_le_of_lt (min_le_left _ _) (by linarith)) k (by omega)
  have hM_zero : ∀ ξ, lemma53Matrix k t id θ P ξ = 0 := fun ξ => by
    ext i j; fin_cases i; fin_cases j
    simp only [lemma53Matrix_def, intDot_def, Fin.sum_univ_one, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, PiLp.smul_apply,
      Matrix.diagonal_apply_eq, P, Matrix.zero_apply, add_zero, id_eq, θ, L_θ, smul_apply,
      EuclideanSpace.proj, PiLp.proj_apply, k, Int.cast_add, Int.cast_natCast, Int.cast_one]
    ring
  have hbad : lemma53BadSet unitIntervalShift1 k t id θ P τ α = unitIntervalShift1 := by
    ext ξ; refine ⟨fun h => h.1, fun h => ⟨h, Or.inl ?_⟩⟩
    rw [hM_zero ξ, isUnit_zero_iff]; exact zero_ne_one
  rw [hbad, volume_unitIntervalShift1] at hineq
  have hrhs_lt : c * t ^ (-((1 : ℝ) - 1) / (L : ℝ)) *
      (Metric.diam unitIntervalShift1) ^ (1 - 1 : ℕ) *
      (α / (l1IntNorm k : ℝ) ^ (τ - 1)) ^ (1 / (L : ℝ)) < 1 := by
    simp only [sub_self, neg_zero, zero_div, Real.rpow_zero, Nat.reduceSub, pow_zero, mul_one]
    rcases le_or_gt c 0 with hc0 | hc0
    · have : 0 ≤ (α / (l1IntNorm k : ℝ) ^ (τ - 1)) ^ (1 / (L : ℝ)) := by positivity
      nlinarith
    · have hk_ge : (1 : ℝ) ≤ (l1IntNorm k : ℝ) ^ (τ - 1) := by
        rw [hk_norm]; exact Real.one_le_rpow (by norm_cast; omega) (by dsimp [τ]; linarith)
      have hdiv_le : α / (l1IntNorm k : ℝ) ^ (τ - 1) ≤ 1 / (2 * C) ^ L :=
        (div_le_self (by positivity) hk_ge).trans (min_le_right _ _)
      have hrpow_le : (α / (l1IntNorm k : ℝ) ^ (τ - 1)) ^ (1 / (L : ℝ)) ≤ 1 / (2 * C) := by
        calc (α / (l1IntNorm k : ℝ) ^ (τ - 1)) ^ (1 / (L : ℝ))
          _ ≤ (1 / (2 * C) ^ L) ^ (1 / (L : ℝ)) :=
              Real.rpow_le_rpow (by positivity) hdiv_le (by positivity)
          _ = 1 / (2 * C) := by
              rw [one_div, one_div, ← Real.rpow_natCast (2 * C) L,
                Real.inv_rpow (by positivity), ← Real.rpow_mul (by positivity),
                mul_inv_cancel₀ (by positivity), Real.rpow_one, ← one_div]
      calc c * (α / (l1IntNorm k : ℝ) ^ (τ - 1)) ^ (1 / (L : ℝ))
        _ ≤ C * (1 / (2 * C)) :=
            mul_le_mul (le_max_left _ _) hrpow_le (by positivity) (by positivity)
        _ = 1 / 2 := by
            have hC0 : C ≠ 0 := by positivity
            field_simp
        _ < 1 := by norm_num
  have hlt1 : ENNReal.ofReal (c * t ^ (-((1 : ℝ) - 1) / (L : ℝ)) *
      (Metric.diam unitIntervalShift1) ^ (1 - 1 : ℕ) *
      (α / (l1IntNorm k : ℝ) ^ (τ - 1)) ^ (1 / (L : ℝ))) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hrhs_lt
  exact not_le_of_gt hlt1 hineq

/-- Disproof of the literal statement of Lemma 5.3 (`\label{l2}`, `main.tex:926-945`). -/
theorem refute_lemma_5_3 :
    ¬ (∀ (n N : ℕ), 0 < n → 0 < N →
      ∀ (S : Set (EuclideanSpace ℝ (Fin n))),
        IsCompact S → IsConnected S → 0 < Metric.diam S →
      ∀ (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        AnalyticOnNhd ℝ ω S → IsRussmannNondegenerate ω S →
      ∀ (σ : ℝ), 0 < σ →
      ∃ (L K₀ : ℕ), 0 < L ∧ 0 < K₀ ∧
      ∀ (τ : ℝ), (n : ℝ) * L + N < τ →
      ∃ (c ε₀ α₀ : ℝ), 0 < ε₀ ∧ 0 < α₀ ∧
      ∀ (t : ℝ), 0 < t → t < 1 →
      ∀ (θ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ),
        (∀ j, ContDiff ℝ (L : WithTop ℕ∞) (θ j) ∧
          ∀ ξ ∈ S, ∀ v ≤ L, ‖iteratedFDeriv ℝ v (θ j) ξ‖ ≤ σ) →
      ∀ (P : EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ),
        ContDiff ℝ (L : WithTop ℕ∞) P →
        (∀ ξ ∈ S, ∀ v ≤ L, ‖iteratedFDeriv ℝ v P ξ‖ ≤ ε₀) →
      ∀ (α : ℝ), 0 < α → α < α₀ →
      ∀ (k : Fin n → ℤ), K₀ < l1IntNorm k →
        MeasureTheory.volume (lemma53BadSet S k t ω θ P τ α) ≤
          ENNReal.ofReal (c * t ^ (-((N : ℝ) - 1) / (L : ℝ)) *
            (Metric.diam S) ^ (n - 1 : ℕ) *
            (α / (l1IntNorm k : ℝ) ^ (τ - (N : ℝ))) ^ (1 / (L : ℝ)))) := by
  intro hclaim
  obtain ⟨L, K₀, hL, hK₀, hτ⟩ := hclaim 1 1 (by norm_num) (by norm_num) unitIntervalShift1
    isCompact_unitIntervalShift1 isConnected_unitIntervalShift1
    diam_unitIntervalShift1_pos id (fun _ _ => analyticAt_id)
    isRussmannNondegenerate_id_unitIntervalShift1 1 zero_lt_one
  refine refute_lemma_5_3_of_pos_bound 1 zero_lt_one
    ⟨L, K₀, hL, hK₀, fun τ h => ?_⟩
  simpa only [Nat.cast_one] using hτ τ (by simpa only [Nat.cast_one] using h)

end

end Papers.arxiv_2402_14517
