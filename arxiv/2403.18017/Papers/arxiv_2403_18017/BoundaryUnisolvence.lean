module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Cavoretto, F. Dell'Accio, A. De Rossi,
   A. Sommariva, M. Vianello, "Nonsingularity of unsymmetric Kansa matrices: random collocation
   by MultiQuadrics and Inverse MultiQuadrics", arXiv:2403.18017 (v1),
   https://arxiv.org/abs/2403.18017. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.ScatteredData.MaternKernel
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Boundary Interpolation Unisolvence for MultiQuadrics and Inverse MultiQuadrics

This module formalizes under standard Lean axioms the deterministic $n = 0$ boundary
interpolation unisolvence for both Inverse MultiQuadric (IMQ) and MultiQuadric (MQ) radial basis
functions on arbitrary real inner-product spaces:

1. **Gaussian subordination integral identities**: half-line Gaussian Laplace-mixture
   representations for $u^{-1/2}$ (`inv_sqrt_eq_integral_gaussian`) and $u^{1/2}$
   (`sqrt_eq_integral_one_sub_gaussian`) for $u > 0$.
2. **Boundary collocation matrices**: the $m \times m$ MultiQuadric (`mqBoundaryMatrix`) and
   Inverse MultiQuadric (`imqBoundaryMatrix`) nodal interpolation matrices on any seminormed
   additive commutative group, together with diagonal normalization and symmetry.
3. **Inverse MultiQuadric strict positive definiteness and nonsingularity**: strict positive
   definiteness of the IMQ kernel for $\varepsilon > 0$ via Gaussian scale mixtures, yielding
   `Matrix.PosDef`, strictly positive determinant, and invertibility on pairwise distinct nodes.
4. **Micchelli's theorem for MultiQuadric nonsingularity**: strict conditional negative
   definiteness of order $1$ for the MQ kernel on zero-sum weight vectors, Micchelli's pure nodal
   invertibility lemma for symmetric positive-diagonal matrices strictly negative on the zero-sum
   hyperplane, unconditional invertibility of `mqBoundaryMatrix` on pairwise distinct nodes, and
   sharpness counterexamples when nodes collide (as well as indefiniteness at $m = 2$).

## Main declarations

* `Papers.arxiv_2403_18017.inv_sqrt_eq_integral_gaussian`,
  `Papers.arxiv_2403_18017.sqrt_eq_integral_one_sub_gaussian`
* `Papers.arxiv_2403_18017.mqBoundaryMatrix`,
  `Papers.arxiv_2403_18017.imqBoundaryMatrix`,
  `Papers.arxiv_2403_18017.isSymm_mqBoundaryMatrix`,
  `Papers.arxiv_2403_18017.isSymm_imqBoundaryMatrix`
* `Papers.arxiv_2403_18017.isStrictlyPosDefKernel_imqKernel`,
  `Papers.arxiv_2403_18017.posDef_imqBoundaryMatrix`,
  `Papers.arxiv_2403_18017.det_imqBoundaryMatrix_pos`,
  `Papers.arxiv_2403_18017.det_imqBoundaryMatrix_ne_zero`,
  `Papers.arxiv_2403_18017.isUnit_imqBoundaryMatrix`
* `Papers.arxiv_2403_18017.mq_quadraticForm_neg_of_sum_eq_zero`,
  `Papers.arxiv_2403_18017.isStrictlyCPD_neg_mqKernel`,
  `Papers.arxiv_2403_18017.isUnit_of_isSymm_diag_pos_and_neg_on_sum_zero`,
  `Papers.arxiv_2403_18017.det_ne_zero_of_isSymm_diag_pos_and_neg_on_sum_zero`,
  `Papers.arxiv_2403_18017.isUnit_mqBoundaryMatrix`,
  `Papers.arxiv_2403_18017.det_mqBoundaryMatrix_ne_zero`
* `Papers.arxiv_2403_18017.det_mqBoundaryMatrix_eq_zero_of_not_injective`,
  `Papers.arxiv_2403_18017.det_imqBoundaryMatrix_eq_zero_of_not_injective`,
  `Papers.arxiv_2403_18017.det_mqBoundaryMatrix_two_of_eq`,
  `Papers.arxiv_2403_18017.det_imqBoundaryMatrix_two_of_eq`,
  `Papers.arxiv_2403_18017.det_mqBoundaryMatrix_ne_zero_iff`,
  `Papers.arxiv_2403_18017.isUnit_mqBoundaryMatrix_iff`,
  `Papers.arxiv_2403_18017.det_imqBoundaryMatrix_ne_zero_iff`,
  `Papers.arxiv_2403_18017.isUnit_imqBoundaryMatrix_iff`,
  `Papers.arxiv_2403_18017.det_mqBoundaryMatrix_one_zero_one`,
  `Papers.arxiv_2403_18017.not_posDef_mqBoundaryMatrix_one_zero_one`

## Source correspondence

Corresponds to Section 2 of `arXiv:2403.18017v1` (lines 90--92 and the $n = 0$ base case in the
proof of Theorem 1, lines 198--201), proving deterministic nonsingularity of the boundary
interpolation block $\Psi$ for Inverse MultiQuadrics (Fasshauer 2007; Wendland 2005) and
MultiQuadrics (Micchelli 1986).
-/

public section

open MeasureTheory Set Filter Function Matrix
open scoped Topology Matrix

namespace Papers.arxiv_2403_18017

/-! ### 1. Gaussian Subordination Integral Identities -/

/-- **Gaussian subordination identity for $u^{-1/2}$**: for every $u > 0$,
$$u^{-1/2} = \frac{2}{\sqrt{\pi}} \int_0^\infty e^{-u t^2}\,\mathrm{d}t.$$ -/
theorem inv_sqrt_eq_integral_gaussian {u : ℝ} (hu : 0 < u) :
    (Real.sqrt u)⁻¹ =
      (2 / Real.sqrt Real.pi) * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(u * t ^ 2)) := by
  have hcongr : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(u * t ^ 2))) =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-u * t ^ 2) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [neg_mul]
  rw [hcongr, integral_gaussian_Ioi u, Real.sqrt_div Real.pi_pos.le u]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsu : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
  field_simp

private lemma one_sub_exp_neg_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ 1 - Real.exp (-x) :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx))

private lemma one_sub_exp_neg_le {x : ℝ} : 1 - Real.exp (-x) ≤ x := by
  linarith [Real.add_one_le_exp (-x)]

private lemma integrableOn_one_sub_exp_div_sq {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun t : ℝ ↦ (1 - Real.exp (-(u * t ^ 2))) / t ^ 2) (Set.Ioi 0) := by
  let f : ℝ → ℝ := fun t ↦ (1 - Real.exp (-(u * t ^ 2))) / t ^ 2
  have hf_cont : ContinuousOn f (Set.Ioi 0) := fun t ht ↦
    ((continuousAt_const.sub (Real.continuous_exp.continuousAt.comp
      ((continuousAt_const.mul (continuousAt_id.pow 2)).neg))).div
      (continuousAt_id.pow 2) (pow_ne_zero 2 (ne_of_gt ht))).continuousWithinAt
  have hmeas : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)) :=
    hf_cont.aestronglyMeasurable measurableSet_Ioi
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  refine ⟨?_, ?_⟩
  · have hconst : IntegrableOn (fun _ : ℝ ↦ u) (Set.Ioc 0 1) :=
      integrableOn_const (hs := by simp [Real.volume_Ioc])
    refine hconst.mono' (hmeas.mono_set Set.Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have htpos : 0 < t := ht.1
    have hnn : 0 ≤ f t := div_nonneg (one_sub_exp_neg_nonneg (by positivity)) (sq_nonneg t)
    rw [Real.norm_of_nonneg hnn]
    calc (1 - Real.exp (-(u * t ^ 2))) / t ^ 2
        ≤ (u * t ^ 2) / t ^ 2 := by gcongr; exact one_sub_exp_neg_le
      _ = u := mul_div_cancel_right₀ u (pow_ne_zero 2 htpos.ne')
  · have hrpow : IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℝ)) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one
    refine hrpow.mono' (hmeas.mono_set (Set.Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htpos : 0 < t := lt_trans zero_lt_one ht
    have hnn : 0 ≤ f t := div_nonneg (one_sub_exp_neg_nonneg (by positivity)) (sq_nonneg t)
    rw [Real.norm_of_nonneg hnn, Real.rpow_neg htpos.le, Real.rpow_two, ← one_div]
    exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-(u * t ^ 2))]) (sq_nonneg t)

/-- **Gaussian subordination identity for $u^{1/2}$**: for every $u > 0$,
$$\sqrt{u} = \frac{1}{\sqrt{\pi}} \int_0^\infty \frac{1 - e^{-u t^2}}{t^2}\,\mathrm{d}t.$$ -/
theorem sqrt_eq_integral_one_sub_gaussian {u : ℝ} (hu : 0 < u) :
    Real.sqrt u =
      (1 / Real.sqrt Real.pi) *
        ∫ t in Set.Ioi (0 : ℝ), (1 - Real.exp (-(u * t ^ 2))) / t ^ 2 := by
  let H : ℝ → ℝ := fun t ↦ if t = 0 then 0 else -(1 - Real.exp (-(u * t ^ 2))) / t
  let f₁ : ℝ → ℝ := fun t ↦ (1 - Real.exp (-(u * t ^ 2))) / t ^ 2
  let f₂ : ℝ → ℝ := fun t ↦ 2 * u * Real.exp (-(u * t ^ 2))
  have hH_zero : ContinuousWithinAt H (Set.Ici 0) 0 := by
    rw [ContinuousWithinAt, show H 0 = 0 by simp [H]]
    have hlin0 : Tendsto (fun t : ℝ ↦ u * t) (𝓝[Set.Ici 0] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ u * t) := by fun_prop
      simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ u * t) ?_ hlin0
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 ≤ t)
    by_cases ht0 : t = 0
    · simp [H, ht0]
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have hnn : 0 ≤ 1 - Real.exp (-(u * t ^ 2)) := one_sub_exp_neg_nonneg (by positivity)
      simp only [H, ht0, ↓reduceIte, Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg hnn,
        abs_of_pos htpos]
      calc (1 - Real.exp (-(u * t ^ 2))) / t
          ≤ (u * t ^ 2) / t := by gcongr; exact one_sub_exp_neg_le
        _ = u * t := by field_simp [ht0]
  have hH_top : Tendsto H atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ 1 / t) ?_ (tendsto_const_nhds.div_atTop tendsto_id)
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t (ht : 0 < t)
    have hnn : 0 ≤ 1 - Real.exp (-(u * t ^ 2)) := one_sub_exp_neg_nonneg (by positivity)
    simp only [H, ht.ne', ↓reduceIte, Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg hnn,
      abs_of_pos ht]
    exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-(u * t ^ 2))]) ht.le
  have hH_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt H (f₁ t - f₂ t) t := fun t ht ↦ by
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t :=
      (hasDerivAt_pow 2 t).congr_deriv (by norm_num)
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(u * s ^ 2)))
        (-(u * (2 * t)) * Real.exp (-(u * t ^ 2))) t := by
      simpa [mul_comm] using ((hpow.const_mul u).neg).exp
    have hnum : HasDerivAt (fun s : ℝ ↦ -(1 - Real.exp (-(u * s ^ 2))))
        (-(2 * u * t) * Real.exp (-(u * t ^ 2))) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub hexp).neg).congr_deriv (by ring)
    have hquot : HasDerivAt (fun s : ℝ ↦ -(1 - Real.exp (-(u * s ^ 2))) / s) (f₁ t - f₂ t) t :=
      (hnum.div (hasDerivAt_id t) ht0).congr_deriv (by dsimp only [f₁, f₂, id_eq]; field_simp; ring)
    refine hquot.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    simp [H, (Set.mem_Ioi.mp hs).ne']
  have hf₁_int : IntegrableOn f₁ (Set.Ioi 0) := integrableOn_one_sub_exp_div_sq hu
  have hgauss_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-(u * t ^ 2))) (Set.Ioi 0) := by
    simpa [neg_mul] using (integrableOn_Ioi_exp_neg_mul_sq_iff (b := u)).mpr hu
  have hf₂_int : IntegrableOn f₂ (Set.Ioi 0) := hgauss_int.const_mul (2 * u)
  have hftc : ∫ t in Set.Ioi (0 : ℝ), (f₁ t - f₂ t) = 0 := by
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hH_zero hH_deriv (hf₁_int.sub hf₂_int)
      hH_top]
    simp [H]
  have heq : ∫ t in Set.Ioi (0 : ℝ), f₁ t =
      2 * u * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(u * t ^ 2)) := by
    have hsub : ∫ t in Set.Ioi (0 : ℝ), (f₁ t - f₂ t) =
        (∫ t in Set.Ioi (0 : ℝ), f₁ t) - ∫ t in Set.Ioi (0 : ℝ), f₂ t :=
      integral_sub hf₁_int hf₂_int
    have hf12 : ∫ t in Set.Ioi (0 : ℝ), f₁ t = ∫ t in Set.Ioi (0 : ℝ), f₂ t := by linarith
    rw [hf12, show f₂ = fun t ↦ (2 * u) * Real.exp (-(u * t ^ 2)) from rfl, integral_const_mul]
  change Real.sqrt u = (1 / Real.sqrt Real.pi) * ∫ t in Set.Ioi (0 : ℝ), f₁ t
  rw [heq]
  have hinv := inv_sqrt_eq_integral_gaussian hu
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsu : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
  have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu.le
  -- Express the Gaussian integral from `hinv` and simplify.
  have hint_val : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(u * t ^ 2)) =
      Real.sqrt Real.pi / (2 * Real.sqrt u) := by
    field_simp at hinv ⊢
    linarith
  rw [hint_val]
  field_simp
  linarith

/-! ### 2. Boundary Interpolation Matrices -/

section BoundaryMatrices
variable {V : Type*} [SeminormedAddCommGroup V]

/-- The $m \times m$ MultiQuadric (MQ) boundary interpolation matrix
$\Psi_{h, k} = \sqrt{1 + (\varepsilon \|Q_h - Q_k\|)^2}$ at nodes $Q : \mathrm{Fin}\,m \to V$. -/
noncomputable def mqBoundaryMatrix (ε : ℝ) {m : ℕ} (Q : Fin m → V) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun h k ↦ Real.sqrt (1 + (ε * ‖Q h - Q k‖) ^ 2)

/-- Definitional formula for `mqBoundaryMatrix`. -/
theorem mqBoundaryMatrix_def (ε : ℝ) {m : ℕ} (Q : Fin m → V) :
    mqBoundaryMatrix ε Q = Matrix.of fun h k ↦ Real.sqrt (1 + (ε * ‖Q h - Q k‖) ^ 2) := by rfl

/-- Entrywise evaluation of `mqBoundaryMatrix`. -/
@[simp, grind =] theorem mqBoundaryMatrix_apply (ε : ℝ) {m : ℕ} (Q : Fin m → V) (h k : Fin m) :
    mqBoundaryMatrix ε Q h k = Real.sqrt (1 + (ε * ‖Q h - Q k‖) ^ 2) := by rfl

/-- Diagonal entries of `mqBoundaryMatrix` equal $1$. -/
theorem mqBoundaryMatrix_diag (ε : ℝ) {m : ℕ} (Q : Fin m → V) (h : Fin m) :
    mqBoundaryMatrix ε Q h h = 1 := by simp

/-- Symmetry of `mqBoundaryMatrix`. -/
theorem isSymm_mqBoundaryMatrix (ε : ℝ) {m : ℕ} (Q : Fin m → V) :
    (mqBoundaryMatrix ε Q).IsSymm :=
  Matrix.IsSymm.ext fun h k ↦ by simp [norm_sub_rev]

/-- The $m \times m$ Inverse MultiQuadric (IMQ) boundary interpolation matrix
$\Psi_{h, k} = (1 + (\varepsilon \|Q_h - Q_k\|)^2)^{-1/2}$ at nodes $Q : \mathrm{Fin}\,m \to V$. -/
noncomputable def imqBoundaryMatrix (ε : ℝ) {m : ℕ} (Q : Fin m → V) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun h k ↦ (Real.sqrt (1 + (ε * ‖Q h - Q k‖) ^ 2))⁻¹

/-- Definitional formula for `imqBoundaryMatrix`. -/
theorem imqBoundaryMatrix_def (ε : ℝ) {m : ℕ} (Q : Fin m → V) :
    imqBoundaryMatrix ε Q = Matrix.of fun h k ↦ (Real.sqrt (1 + (ε * ‖Q h - Q k‖) ^ 2))⁻¹ := by rfl

/-- Entrywise evaluation of `imqBoundaryMatrix`. -/
@[simp, grind =] theorem imqBoundaryMatrix_apply (ε : ℝ) {m : ℕ} (Q : Fin m → V) (h k : Fin m) :
    imqBoundaryMatrix ε Q h k = (Real.sqrt (1 + (ε * ‖Q h - Q k‖) ^ 2))⁻¹ := by rfl

/-- Diagonal entries of `imqBoundaryMatrix` equal $1$. -/
theorem imqBoundaryMatrix_diag (ε : ℝ) {m : ℕ} (Q : Fin m → V) (h : Fin m) :
    imqBoundaryMatrix ε Q h h = 1 := by simp

/-- Symmetry of `imqBoundaryMatrix`. -/
theorem isSymm_imqBoundaryMatrix (ε : ℝ) {m : ℕ} (Q : Fin m → V) :
    (imqBoundaryMatrix ε Q).IsSymm :=
  Matrix.IsSymm.ext fun h k ↦ by simp [norm_sub_rev]
end BoundaryMatrices

/-! ### 3. Inverse MultiQuadric Strict Positive Definiteness and Nonsingularity -/

section IMQPosDef

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma setIntegral_Ioi_pos_of_pos {F : ℝ → ℝ} (hF_int : IntegrableOn F (Set.Ioi 0))
    (hF_pos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < F t) :
    0 < ∫ t in Set.Ioi (0 : ℝ), F t := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ (hF_pos t ht).le) hF_int]
  exact (by simp [Real.volume_Ioo] : (0 : ENNReal) < volume (Set.Ioo (1 : ℝ) 2)).trans_le
    (measure_mono fun t ht ↦ ⟨(hF_pos t (lt_trans zero_lt_one ht.1)).ne',
      lt_trans zero_lt_one ht.1⟩)

/-- **Strict positive definiteness of the Inverse MultiQuadric kernel**: on any real inner-product
space $V$ and for every shape parameter $\varepsilon > 0$, the kernel
$(x, y) \mapsto (1 + (\varepsilon \|x - y\|)^2)^{-1/2}$ is unconditionally strictly positive
definite. -/
theorem isStrictlyPosDefKernel_imqKernel {ε : ℝ} (hε : 0 < ε) :
    Matrix.IsStrictlyPosDefKernel
      (fun x y : V ↦ (Real.sqrt (1 + (ε * ‖x - y‖) ^ 2))⁻¹) := by
  rw [Matrix.isStrictlyPosDefKernel_iff]
  refine ⟨fun x y ↦ by simp [norm_sub_rev], fun N x hx c hc ↦ ?_⟩
  let g : Fin (N + 1) → Fin (N + 1) → ℝ → ℝ := fun j k t ↦
    c j * c k * Real.exp (-((1 + (ε * ‖x j - x k‖) ^ 2) * t ^ 2))
  have hg_int : ∀ j k, IntegrableOn (g j k) (Set.Ioi 0) := fun j k ↦ by
    have hexp : IntegrableOn
        (fun t : ℝ ↦ Real.exp (-((1 + (ε * ‖x j - x k‖) ^ 2) * t ^ 2))) (Set.Ioi 0) := by
      simpa [neg_mul] using
        (integrableOn_Ioi_exp_neg_mul_sq_iff (b := 1 + (ε * ‖x j - x k‖) ^ 2)).mpr (by positivity)
    exact hexp.const_mul (c j * c k)
  let F : ℝ → ℝ := fun t ↦ ∑ j, ∑ k, g j k t
  have hF_int : IntegrableOn F (Set.Ioi 0) :=
    integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hg_int j k
  have hquad : (∑ j, ∑ k, c j * c k * (Real.sqrt (1 + (ε * ‖x j - x k‖) ^ 2))⁻¹) =
      (2 / Real.sqrt Real.pi) * ∫ t in Set.Ioi (0 : ℝ), F t := by
    calc ∑ j, ∑ k, c j * c k * (Real.sqrt (1 + (ε * ‖x j - x k‖) ^ 2))⁻¹
        = ∑ j, ∑ k, (2 / Real.sqrt Real.pi) * ∫ t in Set.Ioi (0 : ℝ), g j k t :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
            rw [inv_sqrt_eq_integral_gaussian (by positivity), show g j k = fun t ↦ (c j * c k) *
              Real.exp (-((1 + (ε * ‖x j - x k‖) ^ 2) * t ^ 2)) from rfl, integral_const_mul]
            ring
      _ = (2 / Real.sqrt Real.pi) * ∑ j, ∑ k, ∫ t in Set.Ioi (0 : ℝ), g j k t := by
          simp_rw [← Finset.mul_sum]
      _ = (2 / Real.sqrt Real.pi) * ∑ j, ∫ t in Set.Ioi (0 : ℝ), ∑ k, g j k t :=
          congrArg _ (Finset.sum_congr rfl fun j _ ↦
            (integral_finsetSum _ fun k _ ↦ hg_int j k).symm)
      _ = (2 / Real.sqrt Real.pi) * ∫ t in Set.Ioi (0 : ℝ), F t :=
          congrArg _ (integral_finsetSum _ fun j _ ↦
            integrable_finsetSum _ fun k _ ↦ hg_int j k).symm
  rw [hquad]
  refine mul_pos (by positivity) (setIntegral_Ioi_pos_of_pos hF_int fun t (ht : 0 < t) ↦ ?_)
  have hgauss_pos := (Matrix.isStrictlyPosDefKernel_iff.mp
    (RadialBasis.isStrictlyPosDefKernel_gaussianKernel (V := V) (t := (ε * t) ^ 2)
      (by positivity))).2 N x hx c hc
  have hF_eq : F t = Real.exp (-t ^ 2) *
      ∑ j, ∑ k, c j * c k * RadialBasis.gaussianKernel ((ε * t) ^ 2) (x j) (x k) := by
    simp only [F, g, RadialBasis.gaussianKernel_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp_eq : Real.exp (-((1 + (ε * ‖x j - x k‖) ^ 2) * t ^ 2)) =
        Real.exp (-t ^ 2) * Real.exp (-(ε * t) ^ 2 * ‖x j - x k‖ ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_eq]; ring
  rw [hF_eq]
  exact mul_pos (Real.exp_pos _) hgauss_pos

/-- For any $\varepsilon > 0$ and pairwise distinct boundary nodes $Q : \mathrm{Fin}\,m \to V$, the
Inverse MultiQuadric boundary matrix `imqBoundaryMatrix ε Q` is strictly positive definite. -/
theorem posDef_imqBoundaryMatrix {ε : ℝ} (hε : 0 < ε) {m : ℕ} {Q : Fin m → V}
    (hQ : Function.Injective Q) :
    (imqBoundaryMatrix ε Q).PosDef :=
  (isStrictlyPosDefKernel_imqKernel hε).posDef_of_injective hQ

/-- For any $\varepsilon > 0$ and pairwise distinct boundary nodes $Q : \mathrm{Fin}\,m \to V$, the
determinant of `imqBoundaryMatrix ε Q` is strictly positive. -/
theorem det_imqBoundaryMatrix_pos {ε : ℝ} (hε : 0 < ε) {m : ℕ} {Q : Fin m → V}
    (hQ : Function.Injective Q) :
    0 < (imqBoundaryMatrix ε Q).det :=
  (posDef_imqBoundaryMatrix hε hQ).det_pos

/-- For any $\varepsilon > 0$ and pairwise distinct boundary nodes $Q : \mathrm{Fin}\,m \to V$, the
determinant of `imqBoundaryMatrix ε Q` is nonzero. -/
theorem det_imqBoundaryMatrix_ne_zero {ε : ℝ} (hε : 0 < ε) {m : ℕ} {Q : Fin m → V}
    (hQ : Function.Injective Q) :
    (imqBoundaryMatrix ε Q).det ≠ 0 :=
  (det_imqBoundaryMatrix_pos hε hQ).ne'

/-- For any $\varepsilon > 0$ and pairwise distinct boundary nodes $Q : \mathrm{Fin}\,m \to V$, the
Inverse MultiQuadric boundary matrix `imqBoundaryMatrix ε Q` is invertible. -/
theorem isUnit_imqBoundaryMatrix {ε : ℝ} (hε : 0 < ε) {m : ℕ} {Q : Fin m → V}
    (hQ : Function.Injective Q) :
    IsUnit (imqBoundaryMatrix ε Q) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (det_imqBoundaryMatrix_ne_zero hε hQ).isUnit

end IMQPosDef

/-! ### 4. Micchelli's Theorem for MultiQuadric Nonsingularity -/

section MicchelliMQ

/-- **Order-1 strict conditional negative definiteness of MultiQuadrics**: on any real
inner-product space $V$, for $\varepsilon > 0$, pairwise distinct nodes $Q : \mathrm{Fin}\,m \to V$,
and any nonzero weight vector $c : \mathrm{Fin}\,m \to \mathbb{R}$ with $\sum_h c_h = 0$,
$$\sum_{h, k} c_h c_k \sqrt{1 + (\varepsilon \|Q_h - Q_k\|)^2} < 0.$$ -/
theorem mq_quadraticForm_neg_of_sum_eq_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ε : ℝ} (hε : 0 < ε) {m : ℕ} {Q : Fin m → V}
    (hQ : Function.Injective Q) {c : Fin m → ℝ} (hc : c ≠ 0) (hsum : ∑ h, c h = 0) :
    ∑ h, ∑ k, c h * c k * Real.sqrt (1 + (ε * ‖Q h - Q k‖) ^ 2) < 0 := by
  cases m with
  | zero => exact (hc (Subsingleton.elim c 0)).elim
  | succ N =>
    let g : Fin (N + 1) → Fin (N + 1) → ℝ → ℝ := fun h k t ↦
      c h * c k * ((1 - Real.exp (-((1 + (ε * ‖Q h - Q k‖) ^ 2) * t ^ 2))) / t ^ 2)
    have hg_int : ∀ h k, IntegrableOn (g h k) (Set.Ioi 0) := fun h k ↦
      (integrableOn_one_sub_exp_div_sq (by positivity)).const_mul (c h * c k)
    let S : ℝ → ℝ := fun t ↦ ∑ h, ∑ k, g h k t
    have hS_int : IntegrableOn S (Set.Ioi 0) :=
      integrable_finsetSum _ fun h _ ↦ integrable_finsetSum _ fun k _ ↦ hg_int h k
    have hquad : (∑ h, ∑ k, c h * c k * Real.sqrt (1 + (ε * ‖Q h - Q k‖) ^ 2)) =
        (1 / Real.sqrt Real.pi) * ∫ t in Set.Ioi (0 : ℝ), S t := by
      calc ∑ h, ∑ k, c h * c k * Real.sqrt (1 + (ε * ‖Q h - Q k‖) ^ 2)
          = ∑ h, ∑ k, (1 / Real.sqrt Real.pi) * ∫ t in Set.Ioi (0 : ℝ), g h k t :=
            Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun k _ ↦ by
              rw [sqrt_eq_integral_one_sub_gaussian (by positivity), show g h k = fun t ↦
                (c h * c k) * ((1 - Real.exp (-((1 + (ε * ‖Q h - Q k‖) ^ 2) * t ^ 2))) / t ^ 2)
                from rfl, integral_const_mul]
              ring
        _ = (1 / Real.sqrt Real.pi) * ∑ h, ∑ k, ∫ t in Set.Ioi (0 : ℝ), g h k t := by
            simp_rw [← Finset.mul_sum]
        _ = (1 / Real.sqrt Real.pi) * ∑ h, ∫ t in Set.Ioi (0 : ℝ), ∑ k, g h k t :=
            congrArg _ (Finset.sum_congr rfl fun h _ ↦
              (integral_finsetSum _ fun k _ ↦ hg_int h k).symm)
        _ = (1 / Real.sqrt Real.pi) * ∫ t in Set.Ioi (0 : ℝ), S t :=
            congrArg _ (integral_finsetSum _ fun h _ ↦
              integrable_finsetSum _ fun k _ ↦ hg_int h k).symm
    have hcc_zero : ∑ h, ∑ k, c h * c k = 0 := by
      have hsq : (∑ h, ∑ k, c h * c k) = (∑ h, c h) * ∑ k, c k := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun h _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hsq, hsum, zero_mul]
    have hneg_S_pos : 0 < ∫ t in Set.Ioi (0 : ℝ), -S t := by
      refine setIntegral_Ioi_pos_of_pos hS_int.neg fun t (ht : 0 < t) ↦ ?_
      have hgauss_pos := (Matrix.isStrictlyPosDefKernel_iff.mp
        (RadialBasis.isStrictlyPosDefKernel_gaussianKernel (V := V) (t := (ε * t) ^ 2)
          (by positivity))).2 N Q hQ c hc
      have hSt : -S t = (Real.exp (-t ^ 2) / t ^ 2) *
          ∑ h, ∑ k, c h * c k * RadialBasis.gaussianKernel ((ε * t) ^ 2) (Q h) (Q k) := by
        have hsplit : S t = (1 / t ^ 2) * (∑ h, ∑ k, c h * c k) -
            (Real.exp (-t ^ 2) / t ^ 2) *
              ∑ h, ∑ k, c h * c k * RadialBasis.gaussianKernel ((ε * t) ^ 2) (Q h) (Q k) := by
          simp only [S, g, RadialBasis.gaussianKernel_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          have hexp_eq : Real.exp (-((1 + (ε * ‖Q h - Q k‖) ^ 2) * t ^ 2)) =
              Real.exp (-t ^ 2) * Real.exp (-(ε * t) ^ 2 * ‖Q h - Q k‖ ^ 2) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp_eq]; ring
        rw [hsplit, hcc_zero, mul_zero, zero_sub, neg_neg]
      rw [hSt]
      exact mul_pos (by positivity) hgauss_pos
    rw [integral_neg] at hneg_S_pos
    have hS_neg : ∫ t in Set.Ioi (0 : ℝ), S t < 0 := neg_pos.mp hneg_S_pos
    rw [hquad]
    exact mul_neg_of_pos_of_neg (by positivity) hS_neg

/-- **Strict conditional positive definiteness of the negated MultiQuadric kernel**: on any real
inner-product space $V$ and for every $\varepsilon > 0$, $(x, y) \mapsto
-\sqrt{1 + (\varepsilon \|x - y\|)^2}$ is strictly conditionally positive definite with respect to
the subspace of constant functions $\mathrm{span}_{\mathbb{R}}\{1\}$. -/
theorem isStrictlyCPD_neg_mqKernel {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ε : ℝ} (hε : 0 < ε) :
    Matrix.IsStrictlyCPD (Submodule.span ℝ {(1 : V → ℝ)})
      (fun x y : V ↦ -Real.sqrt (1 + (ε * ‖x - y‖) ^ 2)) := by
  rw [Matrix.isStrictlyCPD_iff]
  refine ⟨fun x y ↦ by simp [norm_sub_rev], fun N x hx c hc hann ↦ ?_⟩
  have hsum : ∑ j, c j = 0 := by simpa using hann 1 (Submodule.subset_span rfl)
  have hneg := mq_quadraticForm_neg_of_sum_eq_zero hε hx hc hsum
  have heq : (∑ j, ∑ k, c j * c k * -Real.sqrt (1 + (ε * ‖x j - x k‖) ^ 2)) =
      -(∑ j, ∑ k, c j * c k * Real.sqrt (1 + (ε * ‖x j - x k‖) ^ 2)) := by
    simp_rw [mul_neg, Finset.sum_neg_distrib]
  rw [heq]
  exact neg_pos.mpr hneg

/-- **Micchelli's pure nodal invertibility lemma**: any real symmetric $m \times m$ matrix $A$ with
strictly positive diagonal entries that is strictly negative definite on the zero-sum hyperplane
$\{v \in \mathbb{R}^m \setminus \{0\} : \sum_i v_i = 0\}$ is invertible. -/
theorem isUnit_of_isSymm_diag_pos_and_neg_on_sum_zero {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hSymm : A.IsSymm) (hDiag : ∀ i : Fin m, 0 < A i i)
    (hNeg : ∀ v : Fin m → ℝ, v ≠ 0 → ∑ i, v i = 0 → dotProduct v (A *ᵥ v) < 0) :
    IsUnit A := by
  have hinj : Function.Injective (Matrix.mulVecLin A) := by
    refine (injective_iff_map_eq_zero _).mpr fun c hc0 ↦ ?_
    change A *ᵥ c = 0 at hc0
    by_cases hm : m = 0
    · subst hm; exact Subsingleton.elim c 0
    · by_contra hc
      let s : ℝ := ∑ i : Fin m, c i
      by_cases hs : s = 0
      · have hlt := hNeg c hc hs
        rw [hc0, dotProduct_zero] at hlt
        exact lt_irrefl 0 hlt
      · let i₀ : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
        let e₀ : Fin m → ℝ := Pi.single i₀ (1 : ℝ)
        let v : Fin m → ℝ := e₀ - s⁻¹ • c
        have he₀_sum : ∑ i : Fin m, e₀ i = 1 := by
          rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ Pi.single_eq_of_ne hj 1)
            (fun h ↦ (h (Finset.mem_univ i₀)).elim)]
          exact Pi.single_eq_same i₀ 1
        have hv_sum : ∑ i, v i = 0 := by
          simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
            ← Finset.mul_sum, he₀_sum, s, inv_mul_cancel₀ hs, sub_self]
        have hv_nonpos : dotProduct v (A *ᵥ v) ≤ 0 := by
          by_cases hv0 : v = 0
          · simp [hv0]
          · exact (hNeg v hv0 hv_sum).le
        have hAv : A *ᵥ v = A *ᵥ e₀ := by
          rw [show v = e₀ - s⁻¹ • c from rfl, Matrix.mulVec_sub, Matrix.mulVec_smul, hc0,
            smul_zero, sub_zero]
        have hcAe : dotProduct c (A *ᵥ e₀) = 0 := by
          calc dotProduct c (A *ᵥ e₀)
              = ∑ i, c i * ∑ j, A i j * e₀ j := rfl
            _ = ∑ j, e₀ j * ∑ i, A j i * c i := by
                simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
                rw [hSymm.apply i j]; ring
            _ = dotProduct e₀ (A *ᵥ c) := rfl
            _ = 0 := by rw [hc0, dotProduct_zero]
        have heAe : dotProduct e₀ (A *ᵥ e₀) = A i₀ i₀ := by
          change ∑ i, e₀ i * (∑ j, A i j * e₀ j) = A i₀ i₀
          rw [Finset.sum_eq_single i₀
            (fun i _ hi ↦ by rw [show e₀ i = 0 from Pi.single_eq_of_ne hi 1, zero_mul])
            (fun h ↦ (h (Finset.mem_univ i₀)).elim)]
          rw [Finset.sum_eq_single i₀
            (fun j _ hj ↦ by rw [show e₀ j = 0 from Pi.single_eq_of_ne hj 1, mul_zero])
            (fun h ↦ (h (Finset.mem_univ i₀)).elim)]
          have he0 : e₀ i₀ = 1 := Pi.single_eq_same i₀ 1
          rw [he0, one_mul, mul_one]
        have hvAv : dotProduct v (A *ᵥ v) = A i₀ i₀ := by
          rw [hAv, show v = e₀ - s⁻¹ • c from rfl, sub_dotProduct, smul_dotProduct, smul_eq_mul,
            hcAe, mul_zero, sub_zero, heAe]
        linarith [hDiag i₀]
  have hsurj : Function.Surjective (Matrix.mulVecLin A) :=
    LinearMap.injective_iff_surjective.mp hinj
  choose Bcol hBcol using fun j : Fin m ↦ hsurj (Pi.single j (1 : ℝ))
  let B : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ Bcol j i
  have hAB : A * B = 1 := by
    ext i j
    have hj : (A *ᵥ Bcol j) i = (Pi.single j (1 : ℝ) : Fin m → ℝ) i := by
      simpa only [Matrix.mulVecLin_apply] using congrFun (hBcol j) i
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, B, Matrix.of_apply,
      Matrix.one_apply, Pi.single_apply, eq_comm] using hj
  have hdet : A.det ≠ 0 := fun h0 ↦ by
    have h1 : A.det * B.det = 1 := by rw [← Matrix.det_mul, hAB, Matrix.det_one]
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  exact (Matrix.isUnit_iff_isUnit_det A).mpr hdet.isUnit

/-- Determinant form of Micchelli's pure nodal invertibility lemma. -/
theorem det_ne_zero_of_isSymm_diag_pos_and_neg_on_sum_zero {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hSymm : A.IsSymm) (hDiag : ∀ i : Fin m, 0 < A i i)
    (hNeg : ∀ v : Fin m → ℝ, v ≠ 0 → ∑ i, v i = 0 → dotProduct v (A *ᵥ v) < 0) :
    A.det ≠ 0 :=
  isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A).mp
    (isUnit_of_isSymm_diag_pos_and_neg_on_sum_zero hSymm hDiag hNeg))

/-- **Micchelli's MultiQuadric boundary interpolation theorem** (invertibility form): on any real
inner-product space $V$, for every $m \in \mathbb{N}$, every $\varepsilon > 0$, and every injective
node tuple $Q : \mathrm{Fin}\,m \to V$, the MultiQuadric boundary matrix `mqBoundaryMatrix ε Q` is
invertible. -/
theorem isUnit_mqBoundaryMatrix {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ε : ℝ} (hε : 0 < ε) {m : ℕ} {Q : Fin m → V} (hQ : Function.Injective Q) :
    IsUnit (mqBoundaryMatrix ε Q) := by
  refine isUnit_of_isSymm_diag_pos_and_neg_on_sum_zero (isSymm_mqBoundaryMatrix ε Q)
    (fun i ↦ by rw [mqBoundaryMatrix_diag]; exact zero_lt_one) fun v hv hsum ↦ ?_
  have hquad : dotProduct v (mqBoundaryMatrix ε Q *ᵥ v) =
      ∑ h, ∑ k, v h * v k * Real.sqrt (1 + (ε * ‖Q h - Q k‖) ^ 2) := by
    simp only [dotProduct, Matrix.mulVec, mqBoundaryMatrix_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hquad]
  exact mq_quadraticForm_neg_of_sum_eq_zero hε hQ hv hsum

/-- **Micchelli's MultiQuadric boundary interpolation theorem** (determinant form): on any real
inner-product space $V$, for every $m \in \mathbb{N}$, every $\varepsilon > 0$, and every injective
node tuple $Q : \mathrm{Fin}\,m \to V$, `(mqBoundaryMatrix ε Q).det ≠ 0`. -/
theorem det_mqBoundaryMatrix_ne_zero {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ε : ℝ} (hε : 0 < ε) {m : ℕ} {Q : Fin m → V} (hQ : Function.Injective Q) :
    (mqBoundaryMatrix ε Q).det ≠ 0 :=
  isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_mqBoundaryMatrix hε hQ))

end MicchelliMQ

/-! ### 5. Sharpness Witnesses: Coincident Nodes and Indefiniteness -/

section Sharpness

/-- Whenever two distinct indices share the same boundary node, `mqBoundaryMatrix ε Q` is
singular. -/
theorem det_mqBoundaryMatrix_eq_zero_of_not_injective {V : Type*} [SeminormedAddCommGroup V]
    (ε : ℝ) {m : ℕ} {Q : Fin m → V} (hQ : ¬ Function.Injective Q) :
    (mqBoundaryMatrix ε Q).det = 0 := by
  unfold Function.Injective at hQ
  push Not at hQ
  obtain ⟨h₁, h₂, heq, hne⟩ := hQ
  exact Matrix.det_zero_of_row_eq hne (funext fun k ↦ by simp [heq])

/-- Whenever two distinct indices share the same boundary node, `imqBoundaryMatrix ε Q` is
singular. -/
theorem det_imqBoundaryMatrix_eq_zero_of_not_injective {V : Type*} [SeminormedAddCommGroup V]
    (ε : ℝ) {m : ℕ} {Q : Fin m → V} (hQ : ¬ Function.Injective Q) :
    (imqBoundaryMatrix ε Q).det = 0 := by
  unfold Function.Injective at hQ
  push Not at hQ
  obtain ⟨h₁, h₂, heq, hne⟩ := hQ
  exact Matrix.det_zero_of_row_eq hne (funext fun k ↦ by simp [heq])

/-- Sharpness of node distinctness at $m = 2$ for MultiQuadrics: if $Q_0 = Q_1$, then
`(mqBoundaryMatrix ε Q).det = 0`. -/
theorem det_mqBoundaryMatrix_two_of_eq {V : Type*} [SeminormedAddCommGroup V]
    (ε : ℝ) {Q : Fin 2 → V} (hQ : Q 0 = Q 1) :
    (mqBoundaryMatrix ε Q).det = 0 :=
  det_mqBoundaryMatrix_eq_zero_of_not_injective ε fun hinj ↦ Fin.zero_ne_one (hinj hQ)

/-- Sharpness of node distinctness at $m = 2$ for Inverse MultiQuadrics: if $Q_0 = Q_1$, then
`(imqBoundaryMatrix ε Q).det = 0`. -/
theorem det_imqBoundaryMatrix_two_of_eq {V : Type*} [SeminormedAddCommGroup V]
    (ε : ℝ) {Q : Fin 2 → V} (hQ : Q 0 = Q 1) :
    (imqBoundaryMatrix ε Q).det = 0 :=
  det_imqBoundaryMatrix_eq_zero_of_not_injective ε fun hinj ↦ Fin.zero_ne_one (hinj hQ)

/-- Exact characterization of MultiQuadric boundary matrix nonsingularity for $\varepsilon > 0$. -/
theorem det_mqBoundaryMatrix_ne_zero_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ε : ℝ} (hε : 0 < ε) {m : ℕ} {Q : Fin m → V} :
    (mqBoundaryMatrix ε Q).det ≠ 0 ↔ Function.Injective Q :=
  ⟨fun hdet ↦ by_contra fun hnot ↦ hdet (det_mqBoundaryMatrix_eq_zero_of_not_injective ε hnot),
    det_mqBoundaryMatrix_ne_zero hε⟩

/-- Exact characterization of MultiQuadric boundary matrix invertibility for $\varepsilon > 0$. -/
theorem isUnit_mqBoundaryMatrix_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ε : ℝ} (hε : 0 < ε) {m : ℕ} {Q : Fin m → V} :
    IsUnit (mqBoundaryMatrix ε Q) ↔ Function.Injective Q := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_mqBoundaryMatrix_ne_zero_iff hε]

/-- Exact characterization of Inverse MultiQuadric boundary matrix nonsingularity for
$\varepsilon > 0$. -/
theorem det_imqBoundaryMatrix_ne_zero_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ε : ℝ} (hε : 0 < ε) {m : ℕ} {Q : Fin m → V} :
    (imqBoundaryMatrix ε Q).det ≠ 0 ↔ Function.Injective Q :=
  ⟨fun hdet ↦ by_contra fun hnot ↦ hdet (det_imqBoundaryMatrix_eq_zero_of_not_injective ε hnot),
    det_imqBoundaryMatrix_ne_zero hε⟩

/-- Exact characterization of Inverse MultiQuadric boundary matrix invertibility for
$\varepsilon > 0$. -/
theorem isUnit_imqBoundaryMatrix_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ε : ℝ} (hε : 0 < ε) {m : ℕ} {Q : Fin m → V} :
    IsUnit (imqBoundaryMatrix ε Q) ↔ Function.Injective Q := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_imqBoundaryMatrix_ne_zero_iff hε]

/-- Concrete $2 \times 2$ benchmark on $\mathbb{R}$: for $\varepsilon = 1$ and $Q = (0, 1)$,
`(mqBoundaryMatrix 1 ![(0 : ℝ), 1]).det = -1`, showing that nonsingular MultiQuadric boundary
matrices
need not be positive definite. -/
theorem det_mqBoundaryMatrix_one_zero_one :
    (mqBoundaryMatrix 1 ![(0 : ℝ), 1]).det = -1 := by
  rw [Matrix.det_fin_two]
  simp only [mqBoundaryMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self,
    norm_zero, mul_zero, sq, add_zero, Real.sqrt_one, zero_sub, norm_neg, norm_one, mul_one,
    sub_zero]
  rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- MultiQuadric boundary matrices need not be positive definite even on distinct nodes:
`mqBoundaryMatrix 1 ![(0 : ℝ), 1]` is not `Matrix.PosDef`. -/
theorem not_posDef_mqBoundaryMatrix_one_zero_one :
    ¬ (mqBoundaryMatrix 1 ![(0 : ℝ), 1]).PosDef := by
  intro hpd
  have hpos := hpd.det_pos
  rw [det_mqBoundaryMatrix_one_zero_one] at hpos
  linarith

end Sharpness

end Papers.arxiv_2403_18017
