module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Emeric Bouin, Jérôme Coville, Xi Zhang,
"Acceleration or finite speed propagation in integro-differential equations with logarithmic Allee
effect", arXiv:2412.06505 (v1), https://arxiv.org/abs/2412.06505.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2412.06505/README.md.
-/

public import PaperLib.Analysis.PDE.NonlocalPropagation.Kernel
public import Papers.arxiv_2412_06505.Preliminaries
public import Papers.arxiv_2412_06505.AlgUpperODE
public import Papers.arxiv_2412_06505.AlgUpperEstimates

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Algebraic-Acceleration Upper-Bound Dispersal Profile and Uniform Bound (`arXiv:2412.06505v1`)

This module formalizes the truncated super-solution profile `m(t, x)` (`\eqref{um}`), the uniform
dispersal upper bound (Lemma `\ref{fdm}`), and the concave potential `V₀` and tail-decay estimates
(`\eqref{asx-x_1}`) underlying Lemma `\ref{apld}` from Sections 3.1.1–3.1.2 of Emeric Bouin,
Jérôme Coville, and Xi Zhang, *Acceleration or finite speed propagation in integro-differential
equations with logarithmic Allee effect* (`arXiv:2412.06505v1`).

## Main declarations

- `Papers.«arxiv-2412.06505».AlgUpper.isSymmetricLevyKernel_of_isDecayKernelHyp`,
  `Papers.«arxiv-2412.06505».AlgUpper.w_scale`, `Papers.«arxiv-2412.06505».AlgUpper.xLevel_scale`,
  `Papers.«arxiv-2412.06505».AlgUpper.tendsto_xLevel_atTop`,
  `Papers.«arxiv-2412.06505».AlgUpper.tendsto_xLevel_sub_atTop`,
  `Papers.«arxiv-2412.06505».AlgUpper.contDiffOn_w_x`: Lévy-kernel bridge, time rescaling,
  level-set divergence, and spatial `C²` regularity of `w`.
- `Papers.«arxiv-2412.06505».AlgUpper.superM`: truncated super-solution profile `m(t, x)` equal to
  `1` for `x ≤ x₁(t)` and `w(t, x)` for `x > x₁(t)`, with full API (`superM_def`, `superM_of_le`,
  `superM_of_gt`, `superM_scale`, `superM_pos`, `superM_le_one`, `superM_eq_min_one`,
  `superM_le_w`, `antitone_superM_x`, `v0_le_superM`, `continuousOn_superM`, `continuous_superM_x`,
  `hasDerivAt_superM_t`, `deriv_superM_t_eq`, `contDiffOn_superM_x`).
- `Papers.«arxiv-2412.06505».AlgUpper.c1Const`,
  `Papers.«arxiv-2412.06505».AlgUpper.exists_nonlocalPVOp_superM_le_c1Const_uniform`,
  `Papers.«arxiv-2412.06505».AlgUpper.exists_nonlocalPVOp_superM_le_c1Const`: uniform dispersal
  bound `D[m](t, x) ≤ 𝒞₁` on `x > x₁(t)` for large `t` (Lemma `\ref{fdm}`).
- `Papers.«arxiv-2412.06505».AlgUpper.pTilde`,
  `Papers.«arxiv-2412.06505».AlgUpper.exists_v0Inv_w_le_x_sub_xLevel`,
  `Papers.«arxiv-2412.06505».AlgUpper.exists_x_sub_xLevel_rpow_exp_neg_le_w`: exponent
  `p̃ = 2 / (1 - β (α + 1))`, subadditive `V₀` lower bound `\eqref{asx-x_1}`, and unified
  sub-exponential tail comparison on `x ≥ x_ϱ(t)`.

## Source correspondence

- `\eqref{um}` (lines 764–770): `superM` and its API lemmas.
- Lemma `\ref{fdm}` (lines 811–850): `c1Const`, `exists_nonlocalPVOp_superM_le_c1Const_uniform`,
  `exists_nonlocalPVOp_superM_le_c1Const`.
- Lemma `\ref{apld}` potential and `\eqref{asx-x_1}` (lines 854, 885–933, 1053): `pTilde`,
  `exists_v0Inv_w_le_x_sub_xLevel`, `exists_x_sub_xLevel_rpow_exp_neg_le_w`.

## Formalization Notes

- **Sign typo in `\tilde p` in Lemma `\ref{apld}` (`arXiv:2412.06505v1`, line 854 vs. lines 1053
  and 1135)**: Line 854 prints `\tilde p := 2 / (β(α + 1) - 1)` (negative since `β(α + 1) < 1`),
  whereas lines 1053 and 1135 use the positive value `pTilde α β := 2 / (1 - β * (α + 1)) > 2`.
  See `AlgUpperSupersol.lean` for the corresponding counterexample to Proposition `\ref{apubp}` when
  `p < 1 - β`.
-/

public section

noncomputable section

open Filter MeasureTheory NonlocalPropagation Set
open scoped Topology

namespace Papers.arxiv_2412_06505.AlgUpper

/-! ### Section 1: Kernel Bridge, Rescaling, and Spatial Regularity of `w` -/

private lemma one_sub_log_two_pos : 0 < 1 - Real.log 2 := by
  have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (x := 1) one_ne_zero]
  linarith [(Real.log_lt_iff_lt_exp (by norm_num)).mpr h2]

private lemma one_mem_Ioc_two : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 2 := ⟨zero_lt_one, by norm_num⟩
private lemma two_mem_Ioc_two : (2 : ℝ) ∈ Set.Ioc (0 : ℝ) 2 := ⟨by norm_num, le_rfl⟩

/-- Any kernel satisfying `IsDecayKernelHyp` is a symmetric nonnegative Lévy kernel. -/
theorem isSymmetricLevyKernel_of_isDecayKernelHyp {J Z : ℝ → ℝ} {J₀ J₁ R₀ : ℝ}
    (hK : IsDecayKernelHyp J Z J₀ J₁ R₀) : IsSymmetricLevyKernel J :=
  isSymmetricLevyKernel_iff.mpr
    ⟨hK.measurable_J, hK.nonneg_J, hK.symm_J, hK.integrableOn_sq_Icc, hK.integrableOn_outer⟩

private lemma integral_outer_eq_two_mul_Ici {J : ℝ → ℝ} (hJ : IsSymmetricLevyKernel J) :
    ∫ y in {y : ℝ | 1 ≤ |y|}, J y = 2 * ∫ y in Set.Ici (1 : ℝ), J y := by
  have hmeas : MeasurableSet (Set.Ici (1 : ℝ)) := measurableSet_Ici
  have hunion : {y : ℝ | 1 ≤ |y|} = Set.Iic (-1 : ℝ) ∪ Set.Ici (1 : ℝ) := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iic, Set.mem_Ici, le_abs']
  have hdisj : Disjoint (Set.Iic (-1 : ℝ)) (Set.Ici (1 : ℝ)) :=
    Set.disjoint_iff.mpr fun y ⟨h1, h2⟩ ↦ by change y ≤ -1 at h1; change 1 ≤ y at h2; linarith
  have heq_neg : ∫ y in Set.Iic (-1 : ℝ), J y = ∫ y in Set.Ici (1 : ℝ), J y := by
    have hpre : Neg.neg ⁻¹' Set.Ici (1 : ℝ) = Set.Iic (-1 : ℝ) := by
      ext y; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    calc ∫ y in Set.Iic (-1 : ℝ), J y
        = ∫ y in Neg.neg ⁻¹' Set.Ici (1 : ℝ), J (-y) := by
          rw [hpre]; exact setIntegral_congr_fun measurableSet_Iic fun y _ ↦ (hJ.symm y).symm
      _ = ∫ y in Set.Ici (1 : ℝ), J y :=
          (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
            (MeasurableEquiv.neg ℝ).measurableEmbedding J (Set.Ici 1)
  rw [hunion, setIntegral_union hdisj hmeas (hJ.integrableOn_Iic_neg_of_pos zero_lt_one)
    (hJ.integrableOn_Ici_of_pos zero_lt_one), heq_neg, two_mul]

/-- Time-rescaling identity for `w`: `ρ` enters only through `ρ * t`. -/
theorem w_scale {α β r ρ p L t x : ℝ} (hr : r ≠ 0) :
    w α β ρ p L t x = w α β r p L (ρ / r * t) x := by
  rw [w_def, w_def]
  have hmul : ρ * (α + 1) * t = r * (α + 1) * (ρ / r * t) := by field_simp [hr]
  rw [hmul]

/-- Time-rescaling identity for `xLevel`: `ρ` enters only through `ρ * t`. -/
theorem xLevel_scale {α β r ρ p L Λ t : ℝ} (hr : r ≠ 0) :
    xLevel α β ρ p L Λ t = xLevel α β r p L Λ (ρ / r * t) := by
  rw [xLevel_def, xLevel_def]
  have hmul : ρ * (α + 1) * t = r * (α + 1) * (ρ / r * t) := by field_simp [hr]
  rw [hmul]

private lemma isAlgUpperAdmissible_base {α β r ρ p L : ℝ}
    (hP : IsAlgUpperAdmissible α β r ρ p L) : IsAlgUpperAdmissible α β r r p L :=
  (isAlgUpperAdmissible_iff _ _ _ _ _ _).mpr
    ⟨hP.alpha_pos, hP.beta_pos, hP.beta_lt, hP.r_pos, le_rfl, hP.p_pos, hP.one_le_L,
      hP.p_le_beta_one_sub_beta_L⟩

/-- Divergence `xLevel α β ρ p L Λ t → +∞` as `t → +∞` for `Λ ∈ (0, 2]`. -/
theorem tendsto_xLevel_atTop {α β r ρ p L Λ : ℝ}
    (hP : IsAlgUpperAdmissible α β r ρ p L) (hΛ : Λ ∈ Set.Ioc (0 : ℝ) 2) :
    Tendsto (fun t ↦ xLevel α β ρ p L Λ t) atTop atTop := by
  obtain ⟨c₁, hc₁, _, _, hAsym⟩ := xLevel_asymptotic hP hΛ
  have hexp : 0 < 1 / (β * (α + 1)) :=
    one_div_pos.mpr (mul_pos hP.beta_pos (by linarith [hP.alpha_pos]))
  refine tendsto_atTop_mono' atTop ?_ ((tendsto_rpow_atTop hexp).const_mul_atTop hc₁)
  filter_upwards [eventually_ge_atTop (tStar α r)] with t ht using (hAsym t ht).1

/-- Divergence of level-set separation `xLevel Λ₁ t - xLevel Λ₂ t → +∞` as `t → +∞` for
`0 < Λ₁ < Λ₂ ≤ 2`. -/
theorem tendsto_xLevel_sub_atTop {α β r ρ p L Λ₁ Λ₂ : ℝ}
    (hP : IsAlgUpperAdmissible α β r ρ p L) (hΛ₁ : 0 < Λ₁) (hΛ₁₂ : Λ₁ < Λ₂) (hΛ₂ : Λ₂ ≤ 2) :
    Tendsto (fun t ↦ xLevel α β ρ p L Λ₁ t - xLevel α β ρ p L Λ₂ t) atTop atTop := by
  obtain ⟨c, hc, hsub⟩ := xLevel_sub_lower hP hΛ₁ hΛ₁₂ hΛ₂
  have hexp : 0 < 1 / (β * (α + 1)) - 1 := by
    have hprod := mul_pos hP.beta_pos (by linarith [hP.alpha_pos] : 0 < α + 1)
    rw [sub_pos, one_lt_div hprod]; exact hP.beta_mul_add_one_lt_one
  refine tendsto_atTop_mono' atTop ?_ ((tendsto_rpow_atTop hexp).const_mul_atTop hc)
  filter_upwards [eventually_ge_atTop (tStar α r)] with t ht using hsub t ht

/-- Spatial `C²` regularity of `w(t, ·)` on `(x_Λ(t), +∞)` for `Λ ∈ (0, 2]` and `t ≥ t^⋆`. -/
theorem contDiffOn_w_x {α β r ρ p L Λ t : ℝ} (hP : IsAlgUpperAdmissible α β r ρ p L)
    (hΛ : Λ ∈ Set.Ioc (0 : ℝ) 2) (ht : tStar α r ≤ t) :
    ContDiffOn ℝ 2 (fun x ↦ w α β ρ p L t x) (Set.Ioi (xLevel α β ρ p L Λ t)) := by
  set s := Set.Ioi (xLevel α β ρ p L Λ t)
  have hopen : IsOpen s := isOpen_Ioi
  have hdiff1 : DifferentiableOn ℝ (fun x ↦ w α β ρ p L t x) s := fun x hx ↦
    (hasDerivAt_w_x hP hΛ ht (le_of_lt hx)).differentiableAt.differentiableWithinAt
  have hdiff2 : DifferentiableOn ℝ (deriv (fun x ↦ w α β ρ p L t x)) s := fun x hx ↦
    (hasDerivAt_w_xx hP hΛ ht (le_of_lt hx)).differentiableAt.differentiableWithinAt
  have hcont_w : ContinuousOn (fun x ↦ w α β ρ p L t x) s := hdiff1.continuousOn
  have hcont_d2 : ContinuousOn (deriv (deriv (fun x ↦ w α β ρ p L t x))) s := by
    intro x hx
    have hxL : L < x := lt_trans (L_lt_xLevel hP hΛ ht) hx
    have hxpos : 0 < x := lt_trans hP.L_pos hxL
    have h1logw : 0 < 1 - Real.log (w α β ρ p L t x) := one_sub_log_w_pos hP hΛ ht (le_of_lt hx)
    have h1phi : 0 < 1 + phi0 β p L x := one_add_phi0_pos hP.beta_pos hP.L_pos hP.p_le_beta_L x
    have hc_w : ContinuousAt (fun z ↦ w α β ρ p L t z) x :=
      (hasDerivAt_w_x hP hΛ ht (le_of_lt hx)).continuousAt
    have hc_S : ContinuousAt (fun z ↦ 1 - Real.log (w α β ρ p L t z)) x :=
      continuousAt_const.sub ((Real.continuousAt_log (w_pos α β ρ p L t x).ne').comp hc_w)
    have hc_P : ContinuousAt (fun z ↦ 1 + phi0 β p L z) x :=
      (hasDerivAt_phi0 (β := β) (p := p) hP.L_pos hxL).continuousAt.const_add 1
    have hc_dP : ContinuousAt (deriv (phi0 β p L)) x :=
      (hasDerivAt_deriv_phi0 (β := β) (p := p) hP.L_pos hxL).continuousAt
    have hc_ddP : ContinuousAt (fun z ↦ -β * (1 - β) * z ^ (β - 2) + p * z ^ (-2 : ℝ)) x :=
      (continuousAt_const.mul (Real.continuousAt_rpow_const x (β - 2) (Or.inl hxpos.ne'))).add
        (continuousAt_const.mul (Real.continuousAt_rpow_const x (-2 : ℝ) (Or.inl hxpos.ne')))
    have hc_expr : ContinuousAt (fun z ↦
        (w α β ρ p L t z / (1 - Real.log (w α β ρ p L t z)) ^ α) *
          ((deriv (phi0 β p L) z) ^ 2 * (1 + phi0 β p L z) ^ (2 * α) *
            ((1 - Real.log (w α β ρ p L t z)) ^ (-α) +
              α * (1 - Real.log (w α β ρ p L t z)) ^ (-(α + 1)) -
              α * (1 + phi0 β p L z) ^ (-(α + 1))) -
            (-β * (1 - β) * z ^ (β - 2) + p * z ^ (-2 : ℝ)) * (1 + phi0 β p L z) ^ α)) x := by
      refine (hc_w.div (hc_S.rpow_const (Or.inl h1logw.ne'))
        (Real.rpow_pos_of_pos h1logw α).ne').mul ?_
      refine (((hc_dP.pow 2).mul (hc_P.rpow_const (Or.inl h1phi.ne'))).mul ?_).sub
        (hc_ddP.mul (hc_P.rpow_const (Or.inl h1phi.ne')))
      exact ((hc_S.rpow_const (Or.inl h1logw.ne')).add
        (continuousAt_const.mul (hc_S.rpow_const (Or.inl h1logw.ne')))).sub
          (continuousAt_const.mul (hc_P.rpow_const (Or.inl h1phi.ne')))
    refine hc_expr.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hx)] with z (hz : xLevel α β ρ p L Λ t < z)
      have hzL : L < z := lt_trans (L_lt_xLevel hP hΛ ht) hz
      rw [(hasDerivAt_w_xx hP hΛ ht (le_of_lt hz)).deriv,
        (hasDerivAt_deriv_phi0 (β := β) (p := p) hP.L_pos hzL).deriv]
    · rw [(hasDerivAt_w_xx hP hΛ ht (le_of_lt hx)).deriv,
        (hasDerivAt_deriv_phi0 (β := β) (p := p) hP.L_pos hxL).deriv]
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen hopen]
  refine ⟨hdiff1, fun h ↦ by simp at h, ?_⟩
  rw [show ((1 : ℕ) : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen hopen]
  exact ⟨hdiff2, fun h ↦ by simp at h, contDiffOn_zero.mpr hcont_d2⟩

private lemma w_xx_decay_bound {α β r ρ p L Λ t x : ℝ}
    (hP : IsAlgUpperAdmissible α β r ρ p L) (hΛ : Λ ∈ Set.Ioc (0 : ℝ) 2)
    (ht : tStar α r ≤ t) (hx : xLevel α β ρ p L Λ t ≤ x) :
    deriv (deriv (fun z ↦ w α β ρ p L t z)) x ≤
      c0Const α β * x ^ (β * (α + 1) - 1) *
        (w α β ρ p L t x / (1 - Real.log (w α β ρ p L t x)) ^ α) := by
  have hxL := lt_of_lt_of_le (L_lt_xLevel hP hΛ ht) hx
  have hx1 := le_trans hP.one_le_L (le_of_lt hxL)
  have hxpos := lt_trans hP.L_pos hxL
  have h1logw := one_sub_log_w_pos hP hΛ ht hx
  have h1phi_pos := one_add_phi0_pos hP.beta_pos hP.L_pos hP.p_le_beta_L x
  have h1phi_le : 1 + phi0 β p L x ≤ x ^ β := by
    rw [one_add_phi0_eq]
    exact one_sub_log_v0_le_rpow hP.beta_pos hP.p_pos hP.one_le_L (le_of_lt hxL)
  rw [(hasDerivAt_w_xx hP hΛ ht hx).deriv]
  have h1logw_ge : 1 - Real.log 2 ≤ 1 - Real.log (w α β ρ p L t x) := by
    linarith [Real.log_le_log (w_pos α β ρ p L t x) (le_trans (w_le_level hP hΛ ht hx) hΛ.2)]
  have hw_ge_phi : 1 - Real.log (w α β ρ p L t x) ≤ 1 + phi0 β p L x := by
    rw [one_add_phi0_eq]; linarith [Real.log_le_log (v0_pos hP.L_pos x) (w_ge_v0 hP hΛ ht hx)]
  have ha1_nonpos : -(α + 1) ≤ 0 := by linarith [hP.alpha_pos]
  have hdiff_nonneg := sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos h1logw hw_ge_phi ha1_nonpos)
  have hbr_nonneg : 0 ≤ (1 - Real.log (w α β ρ p L t x)) ^ (-α) +
      α * (1 - Real.log (w α β ρ p L t x)) ^ (-(α + 1)) -
      α * (1 + phi0 β p L x) ^ (-(α + 1)) := by
    have h1 := Real.rpow_nonneg h1logw.le (-α)
    have h2 := mul_nonneg hP.alpha_pos.le hdiff_nonneg
    linarith
  have hbr_le : (1 - Real.log (w α β ρ p L t x)) ^ (-α) +
      α * (1 - Real.log (w α β ρ p L t x)) ^ (-(α + 1)) -
      α * (1 + phi0 β p L x) ^ (-(α + 1)) ≤ (1 + α) * (1 - Real.log 2) ^ (-(α + 1)) := by
    have hlog2_le_one : 1 - Real.log 2 ≤ 1 := by
      linarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
    have hS_neg_a : (1 - Real.log (w α β ρ p L t x)) ^ (-α) ≤ (1 - Real.log 2) ^ (-(α + 1)) :=
      (Real.rpow_le_rpow_of_nonpos one_sub_log_two_pos h1logw_ge (by linarith [hP.alpha_pos])).trans
        (Real.rpow_le_rpow_of_exponent_ge one_sub_log_two_pos hlog2_le_one (by linarith))
    have hS_neg_a1 := Real.rpow_le_rpow_of_nonpos one_sub_log_two_pos h1logw_ge ha1_nonpos
    have hP_nn := mul_nonneg hP.alpha_pos.le (Real.rpow_nonneg h1phi_pos.le (-(α + 1)))
    linarith [mul_le_mul_of_nonneg_left hS_neg_a1 hP.alpha_pos.le]
  have hdphi_sq : (deriv (phi0 β p L) x) ^ 2 * (1 + phi0 β p L x) ^ (2 * α) ≤
      β ^ 2 * x ^ (β * (α + 1) - 1) := by
    have hsq : (deriv (phi0 β p L) x) ^ 2 ≤ β ^ 2 * x ^ (2 * β - 2) := by
      have hd_ub : deriv (phi0 β p L) x ≤ β * x ^ (β - 1) := by
        rw [deriv_phi0_eq hP.L_pos hxL]
        linarith [mul_pos hP.p_pos (Real.rpow_pos_of_pos hxpos (-1 : ℝ))]
      calc (deriv (phi0 β p L) x) ^ 2 ≤ (β * x ^ (β - 1)) ^ 2 :=
            pow_le_pow_left₀ (deriv_phi0_pos hP.beta_pos hP.L_pos hP.p_le_beta_L hxL).le hd_ub 2
        _ = β ^ 2 * (x ^ (β - 1)) ^ (2 : ℝ) := by norm_cast; ring
        _ = β ^ 2 * x ^ (2 * β - 2) := by rw [← Real.rpow_mul hxpos.le]; congr 2; ring
    have hphi_2a : (1 + phi0 β p L x) ^ (2 * α) ≤ x ^ (2 * α * β) := by
      calc (1 + phi0 β p L x) ^ (2 * α) ≤ (x ^ β) ^ (2 * α) :=
            Real.rpow_le_rpow h1phi_pos.le h1phi_le (by linarith [hP.alpha_pos])
        _ = x ^ (2 * α * β) := by rw [← Real.rpow_mul hxpos.le]; congr 1; ring
    have hmul := mul_le_mul hsq hphi_2a (Real.rpow_nonneg h1phi_pos.le _)
      (mul_nonneg (sq_nonneg β) (Real.rpow_nonneg hxpos.le _))
    have hexp : 2 * β - 2 + 2 * α * β ≤ β * (α + 1) - 1 := by
      linarith [hP.beta_mul_add_one_lt_one]
    calc (deriv (phi0 β p L) x) ^ 2 * (1 + phi0 β p L x) ^ (2 * α)
        ≤ β ^ 2 * (x ^ (2 * β - 2) * x ^ (2 * α * β)) := by linarith
      _ = β ^ 2 * x ^ (2 * β - 2 + 2 * α * β) := by rw [← Real.rpow_add hxpos]
      _ ≤ β ^ 2 * x ^ (β * (α + 1) - 1) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 hexp) (sq_nonneg β)
  have hterm2 : -deriv (deriv (phi0 β p L)) x * (1 + phi0 β p L x) ^ α ≤
      β * (1 - β) * x ^ (β * (α + 1) - 1) := by
    have hddphi_ub : -deriv (deriv (phi0 β p L)) x ≤ β * (1 - β) * x ^ (β - 2) := by
      rw [(hasDerivAt_deriv_phi0 (β := β) (p := p) hP.L_pos hxL).deriv]
      linarith [mul_pos hP.p_pos (Real.rpow_pos_of_pos hxpos (-2 : ℝ))]
    have hphi_a : (1 + phi0 β p L x) ^ α ≤ x ^ (α * β) := by
      calc (1 + phi0 β p L x) ^ α ≤ (x ^ β) ^ α :=
            Real.rpow_le_rpow h1phi_pos.le h1phi_le hP.alpha_pos.le
        _ = x ^ (α * β) := by rw [← Real.rpow_mul hxpos.le]; congr 1; ring
    have hmul := mul_le_mul hddphi_ub hphi_a (Real.rpow_nonneg h1phi_pos.le _)
      (mul_nonneg (mul_nonneg hP.beta_pos.le hP.one_sub_beta_pos.le) (Real.rpow_nonneg hxpos.le _))
    have hexp : β - 2 + α * β ≤ β * (α + 1) - 1 := by linarith
    calc -deriv (deriv (phi0 β p L)) x * (1 + phi0 β p L x) ^ α
        ≤ β * (1 - β) * (x ^ (β - 2) * x ^ (α * β)) := by linarith
      _ = β * (1 - β) * x ^ (β - 2 + α * β) := by rw [← Real.rpow_add hxpos]
      _ ≤ β * (1 - β) * x ^ (β * (α + 1) - 1) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 hexp)
            (mul_nonneg hP.beta_pos.le hP.one_sub_beta_pos.le)
  have hm := mul_le_mul hdphi_sq hbr_le hbr_nonneg
    (mul_nonneg (sq_nonneg β) (Real.rpow_nonneg hxpos.le _))
  have hsum : (deriv (phi0 β p L) x) ^ 2 * (1 + phi0 β p L x) ^ (2 * α) *
      ((1 - Real.log (w α β ρ p L t x)) ^ (-α) +
        α * (1 - Real.log (w α β ρ p L t x)) ^ (-(α + 1)) -
        α * (1 + phi0 β p L x) ^ (-(α + 1))) -
      deriv (deriv (phi0 β p L)) x * (1 + phi0 β p L x) ^ α ≤
      c0Const α β * x ^ (β * (α + 1) - 1) := by
    rw [c0Const_def]; linarith
  have hpref_nn := div_nonneg (w_pos α β ρ p L t x).le (Real.rpow_nonneg h1logw.le α)
  calc (w α β ρ p L t x / (1 - Real.log (w α β ρ p L t x)) ^ α) * _
      ≤ (w α β ρ p L t x / (1 - Real.log (w α β ρ p L t x)) ^ α) *
          (c0Const α β * x ^ (β * (α + 1) - 1)) := mul_le_mul_of_nonneg_left hsum hpref_nn
    _ = c0Const α β * x ^ (β * (α + 1) - 1) *
          (w α β ρ p L t x / (1 - Real.log (w α β ρ p L t x)) ^ α) := by ring

/-! ### Section 2: Truncated Super-Solution `superM` (`\eqref{um}`) -/

/-- Truncated super-solution profile `m(t, x)` (`\eqref{um}`): `1` for `x ≤ x₁(t)` and `w(t, x)`
for `x > x₁(t)`. -/
def superM (α β ρ p L t x : ℝ) : ℝ :=
  if x ≤ xLevel α β ρ p L 1 t then 1 else w α β ρ p L t x

theorem superM_def (α β ρ p L t x : ℝ) :
    superM α β ρ p L t x = if x ≤ xLevel α β ρ p L 1 t then 1 else w α β ρ p L t x := by rfl

@[simp, grind =]
theorem superM_of_le {α β ρ p L t x : ℝ} (hx : x ≤ xLevel α β ρ p L 1 t) :
    superM α β ρ p L t x = 1 := by simp [superM_def, hx]

theorem superM_of_gt {α β ρ p L t x : ℝ} (hx : xLevel α β ρ p L 1 t < x) :
    superM α β ρ p L t x = w α β ρ p L t x := by simp [superM_def, not_le.mpr hx]

/-- Time-rescaling identity for `superM`: `ρ` enters only through `ρ * t`. -/
theorem superM_scale {α β r ρ p L t x : ℝ} (hr : r ≠ 0) :
    superM α β ρ p L t x = superM α β r p L (ρ / r * t) x := by
  rw [superM_def, superM_def, xLevel_scale hr, w_scale hr]

/-- Strict positivity `0 < superM α β ρ p L t x` for all `(t, x)`. -/
theorem superM_pos (α β ρ p L t x : ℝ) : 0 < superM α β ρ p L t x := by
  rw [superM_def]; split_ifs
  · exact zero_lt_one
  · exact w_pos α β ρ p L t x

/-- Global upper bound `superM α β ρ p L t x ≤ 1` for `t ≥ t^⋆`. -/
theorem superM_le_one {α β r ρ p L t : ℝ} (hP : IsAlgUpperAdmissible α β r ρ p L)
    (ht : tStar α r ≤ t) (x : ℝ) : superM α β ρ p L t x ≤ 1 := by
  rw [superM_def]; split_ifs with hx
  · exact le_rfl
  · exact w_le_level hP one_mem_Ioc_two ht (le_of_not_ge hx)

/-- Global `min 1 (w(t, x))` representation on `[x_Λ(t), +∞)` for `Λ ∈ (0, 2]`. -/
theorem superM_eq_min_one {α β r ρ p L Λ t x : ℝ} (hP : IsAlgUpperAdmissible α β r ρ p L)
    (hΛ : Λ ∈ Set.Ioc (0 : ℝ) 2) (ht : tStar α r ≤ t) (hx : xLevel α β ρ p L Λ t ≤ x) :
    superM α β ρ p L t x = min 1 (w α β ρ p L t x) := by
  by_cases h1 : x ≤ xLevel α β ρ p L 1 t
  · rw [superM_of_le h1]
    have hge : 1 ≤ w α β ρ p L t x := by
      have h1mem : xLevel α β ρ p L 1 t ∈ Set.Ici (xLevel α β ρ p L Λ t) := hx.trans h1
      rw [← w_xLevel_eq hP one_mem_Ioc_two ht]
      exact antitoneOn_w hP hΛ ht hx h1mem h1
    exact (min_eq_left hge).symm
  · push Not at h1
    rw [superM_of_gt h1]
    exact (min_eq_right (w_le_level hP one_mem_Ioc_two ht h1.le)).symm

/-- Comparison `superM(t, x) ≤ w(t, x)` on `[x_Λ(t), +∞)` for `Λ ∈ (0, 2]`. -/
theorem superM_le_w {α β r ρ p L Λ t x : ℝ} (hP : IsAlgUpperAdmissible α β r ρ p L)
    (hΛ : Λ ∈ Set.Ioc (0 : ℝ) 2) (ht : tStar α r ≤ t) (hx : xLevel α β ρ p L Λ t ≤ x) :
    superM α β ρ p L t x ≤ w α β ρ p L t x := by
  rw [superM_eq_min_one hP hΛ ht hx]; exact min_le_right _ _

/-- Global spatial antitonicity of `superM(t, ·)` on `ℝ` for `t ≥ t^⋆`. -/
theorem antitone_superM_x {α β r ρ p L t : ℝ} (hP : IsAlgUpperAdmissible α β r ρ p L)
    (ht : tStar α r ≤ t) : Antitone (fun x ↦ superM α β ρ p L t x) := by
  intro x y hxy; dsimp only
  by_cases hx : x ≤ xLevel α β ρ p L 1 t
  · rw [superM_of_le hx]; exact superM_le_one hP ht y
  · push Not at hx
    have hy : xLevel α β ρ p L 1 t < y := lt_of_lt_of_le hx hxy
    rw [superM_of_gt hx, superM_of_gt hy]
    exact antitoneOn_w hP one_mem_Ioc_two ht hx.le hy.le hxy

/-- Pointwise dominance `v₀(x) ≤ superM(t, x)` across `ℝ` for `t ≥ t^⋆`. -/
theorem v0_le_superM {α β r ρ p L t : ℝ} (hP : IsAlgUpperAdmissible α β r ρ p L)
    (ht : tStar α r ≤ t) (x : ℝ) : v0 β p L x ≤ superM α β ρ p L t x := by
  by_cases hx : x ≤ xLevel α β ρ p L 1 t
  · rw [superM_of_le hx]; exact v0_le_one hP.beta_pos hP.L_pos hP.p_le_beta_L x
  · push Not at hx
    rw [superM_of_gt hx]; exact w_ge_v0 hP one_mem_Ioc_two ht hx.le

/-- Global closed-form representation of `superM(t, x)` on `[t^⋆, ∞) × ℝ` via `max 1 (...)`. -/
private lemma superM_eq_exp_max {α β r ρ p L t x : ℝ} (hP : IsAlgUpperAdmissible α β r ρ p L)
    (ht : tStar α r ≤ t) :
    superM α β ρ p L t x =
      Real.exp (1 - (max 1 ((1 - Real.log (v0 β p L x)) ^ (α + 1) - ρ * (α + 1) * t)) ^
        (1 / (α + 1))) := by
  have ha1 : 0 < α + 1 := by linarith [hP.alpha_pos]
  have hx1_pow : (1 - Real.log (v0 β p L (xLevel α β ρ p L 1 t))) ^ (α + 1) =
      ρ * (α + 1) * t + 1 := by
    simpa [Real.log_one] using one_sub_log_v0_xLevel_rpow hP one_mem_Ioc_two ht
  by_cases hx : x ≤ xLevel α β ρ p L 1 t
  · rw [superM_of_le hx]
    have hlog := Real.log_le_log (v0_pos hP.L_pos _)
      (antitone_v0 hP.beta_pos hP.L_pos hP.p_le_beta_L hx)
    have h1_nn : 0 ≤ 1 - Real.log (v0 β p L x) := by
      linarith [one_le_one_sub_log_v0 hP.beta_pos hP.L_pos hP.p_le_beta_L x]
    have hpow := Real.rpow_le_rpow h1_nn (sub_le_sub_left hlog 1) ha1.le
    rw [max_eq_left (by linarith), Real.one_rpow, sub_self, Real.exp_zero]
  · push Not at hx
    rw [superM_of_gt hx, w_def]
    have hx1L := L_lt_xLevel hP one_mem_Ioc_two ht
    have hv_lt := strictAntiOn_v0 hP.beta_pos hP.L_pos hP.p_le_beta_L hx1L.le
      (hx1L.trans hx).le hx
    have hlog_lt := Real.log_lt_log (v0_pos hP.L_pos x) hv_lt
    have h1_nn : 0 ≤ 1 - Real.log (v0 β p L (xLevel α β ρ p L 1 t)) := by
      linarith [one_le_one_sub_log_v0 hP.beta_pos hP.L_pos hP.p_le_beta_L (xLevel α β ρ p L 1 t)]
    have hpow := Real.rpow_lt_rpow h1_nn (sub_lt_sub_left hlog_lt 1) ha1
    rw [max_eq_right (by linarith)]

/-- Joint continuity of `(t, x) ↦ superM α β ρ p L t x` on `[t^⋆, +∞) × ℝ`. -/
theorem continuousOn_superM {α β r ρ p L : ℝ} (hP : IsAlgUpperAdmissible α β r ρ p L) :
    ContinuousOn (fun q : ℝ × ℝ ↦ superM α β ρ p L q.1 q.2)
      (Set.Ici (tStar α r) ×ˢ Set.univ) := by
  let F : ℝ × ℝ → ℝ := fun q ↦
    Real.exp (1 - (max 1 ((1 - Real.log (v0 β p L q.2)) ^ (α + 1) - ρ * (α + 1) * q.1)) ^
      (1 / (α + 1)))
  have hF_cont : Continuous F := by
    have hv : Continuous (fun q : ℝ × ℝ ↦ v0 β p L q.2) :=
      (continuous_v0 hP.L_pos).comp continuous_snd
    have h1log : Continuous (fun q : ℝ × ℝ ↦ 1 - Real.log (v0 β p L q.2)) :=
      continuous_const.sub (hv.log fun q ↦ (v0_pos hP.L_pos q.2).ne')
    have hinner : Continuous (fun q : ℝ × ℝ ↦
        (1 - Real.log (v0 β p L q.2)) ^ (α + 1) - ρ * (α + 1) * q.1) :=
      (h1log.rpow_const fun q ↦ Or.inl (by
        linarith [one_le_one_sub_log_v0 hP.beta_pos hP.L_pos hP.p_le_beta_L q.2])).sub
        (continuous_const.mul continuous_fst)
    have hmax : Continuous (fun q : ℝ × ℝ ↦
        max 1 ((1 - Real.log (v0 β p L q.2)) ^ (α + 1) - ρ * (α + 1) * q.1)) :=
      continuous_const.max hinner
    have hrpow : Continuous (fun q : ℝ × ℝ ↦
        (max 1 ((1 - Real.log (v0 β p L q.2)) ^ (α + 1) - ρ * (α + 1) * q.1)) ^
          (1 / (α + 1))) :=
      hmax.rpow_const fun q ↦ Or.inl (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
    exact Real.continuous_exp.comp (continuous_const.sub hrpow)
  exact hF_cont.continuousOn.congr fun q hq ↦ superM_eq_exp_max hP hq.1

/-- Spatial continuity of `x ↦ superM α β ρ p L t x` on `ℝ` for `t ≥ t^⋆`. -/
theorem continuous_superM_x {α β r ρ p L t : ℝ} (hP : IsAlgUpperAdmissible α β r ρ p L)
    (ht : tStar α r ≤ t) : Continuous (fun x ↦ superM α β ρ p L t x) := by
  have hc : ContinuousOn (fun x ↦ superM α β ρ p L t x) Set.univ :=
    (continuousOn_superM hP).comp (continuous_const.prodMk continuous_id).continuousOn
      fun x _ ↦ ⟨ht, Set.mem_univ x⟩
  exact continuousOn_univ.mp hc

/-- Exact temporal derivative `∂_t m(t, x) = ρ * w(t, x) / (1 - log w(t, x)) ^ α` for
`t ≥ t^⋆` and `x > x₁(t)`. -/
theorem hasDerivAt_superM_t {α β r ρ p L t x : ℝ} (hP : IsAlgUpperAdmissible α β r ρ p L)
    (ht : tStar α r ≤ t) (hx : xLevel α β ρ p L 1 t < x) :
    HasDerivAt (fun s ↦ superM α β ρ p L s x)
      (ρ * w α β ρ p L t x / (1 - Real.log (w α β ρ p L t x)) ^ α) t := by
  have ha1 : 0 < α + 1 := by linarith [hP.alpha_pos]
  have hx1L := L_lt_xLevel hP one_mem_Ioc_two ht
  have hx1_pow : (1 - Real.log (v0 β p L (xLevel α β ρ p L 1 t))) ^ (α + 1) =
      ρ * (α + 1) * t + 1 := by
    simpa [Real.log_one] using one_sub_log_v0_xLevel_rpow hP one_mem_Ioc_two ht
  have hv_lt := strictAntiOn_v0 hP.beta_pos hP.L_pos hP.p_le_beta_L hx1L.le
    (hx1L.trans hx).le hx
  have h1_nn : 0 ≤ 1 - Real.log (v0 β p L (xLevel α β ρ p L 1 t)) := by
    linarith [one_le_one_sub_log_v0 hP.beta_pos hP.L_pos hP.p_le_beta_L (xLevel α β ρ p L 1 t)]
  have hU_gt : 1 < (1 - Real.log (v0 β p L x)) ^ (α + 1) - ρ * (α + 1) * t := by
    have hpow := Real.rpow_lt_rpow h1_nn
      (sub_lt_sub_left (Real.log_lt_log (v0_pos hP.L_pos x) hv_lt) 1) ha1
    linarith
  have hd_w := hasDerivAt_w_t hP.alpha_pos (lt_trans zero_lt_one hU_gt)
  refine hd_w.congr_of_eventuallyEq ?_
  have hcont_U : Continuous (fun s ↦ (1 - Real.log (v0 β p L x)) ^ (α + 1) - ρ * (α + 1) * s) :=
    continuous_const.sub (continuous_const.mul continuous_id)
  have hev_gt : ∀ᶠ s in nhds t, 1 < (1 - Real.log (v0 β p L x)) ^ (α + 1) - ρ * (α + 1) * s :=
    hcont_U.continuousAt.eventually (Ioi_mem_nhds hU_gt)
  have hev_pos : ∀ᶠ s in nhds t, 0 < ρ * (α + 1) * s := by
    have hpos : 0 < ρ * (α + 1) * t :=
      mul_pos (mul_pos hP.rho_pos ha1) (lt_of_lt_of_le (tStar_pos hP.alpha_pos hP.r_pos) ht)
    exact (continuous_const.mul continuous_id).continuousAt.eventually (Ioi_mem_nhds hpos)
  filter_upwards [hev_gt, hev_pos] with s hs_gt hs_pos
  have hx_gt_s : xLevel α β ρ p L 1 s < x := by
    have hys : Real.exp (1 - (ρ * (α + 1) * s + 1) ^ (1 / (α + 1))) ∈ Set.Ioc (0 : ℝ) 1 := by
      refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr ?_⟩
      have h1 : (1 : ℝ) ≤ (ρ * (α + 1) * s + 1) ^ (1 / (α + 1)) :=
        Real.one_le_rpow (by linarith) (one_div_pos.mpr ha1).le
      linarith
    have hv_x : v0 β p L x < Real.exp (1 - (ρ * (α + 1) * s + 1) ^ (1 / (α + 1))) := by
      rw [← Real.exp_log (v0_pos hP.L_pos x), Real.exp_lt_exp]
      have h1log_x : 0 ≤ 1 - Real.log (v0 β p L x) := by
        linarith [one_le_one_sub_log_v0 hP.beta_pos hP.L_pos hP.p_le_beta_L x]
      have hpow_lt := Real.rpow_lt_rpow (by linarith : (0 : ℝ) ≤ ρ * (α + 1) * s + 1)
        (by linarith : ρ * (α + 1) * s + 1 < (1 - Real.log (v0 β p L x)) ^ (α + 1))
        (one_div_pos.mpr ha1)
      rw [← Real.rpow_mul h1log_x, mul_one_div_cancel ha1.ne', Real.rpow_one] at hpow_lt
      linarith
    have hL_inv := L_le_v0Inv hP.beta_pos hP.L_pos hP.p_le_beta_L hys
    have h_v_inv := v0_v0Inv hP.beta_pos hP.L_pos hP.p_le_beta_L hys
    by_contra hle; push Not at hle
    have hle' : x ≤ v0Inv β p L (Real.exp (1 - (ρ * (α + 1) * s + 1) ^ (1 / (α + 1)))) := by
      simpa [xLevel_def, Real.log_one] using hle
    have := antitone_v0 hP.beta_pos hP.L_pos hP.p_le_beta_L hle'
    rw [h_v_inv] at this; linarith
  exact superM_of_gt hx_gt_s

theorem deriv_superM_t_eq {α β r ρ p L t x : ℝ} (hP : IsAlgUpperAdmissible α β r ρ p L)
    (ht : tStar α r ≤ t) (hx : xLevel α β ρ p L 1 t < x) :
    deriv (fun s ↦ superM α β ρ p L s x) t =
      ρ * w α β ρ p L t x / (1 - Real.log (w α β ρ p L t x)) ^ α :=
  (hasDerivAt_superM_t hP ht hx).deriv

/-- Spatial `C²` regularity of `superM(t, ·)` on `(x₁(t), +∞)` for `t ≥ t^⋆`. -/
theorem contDiffOn_superM_x {α β r ρ p L t : ℝ} (hP : IsAlgUpperAdmissible α β r ρ p L)
    (ht : tStar α r ≤ t) :
    ContDiffOn ℝ 2 (fun x ↦ superM α β ρ p L t x) (Set.Ioi (xLevel α β ρ p L 1 t)) :=
  (contDiffOn_w_x hP one_mem_Ioc_two ht).congr fun _ hx ↦ superM_of_gt hx

/-! ### Section 3: Uniform Dispersal Bound on `(x₁(t), +∞)` (Lemma `\ref{fdm}`) -/

/-- Explicit constant `𝒞₁ = max (2 J₁ 𝒞₀ / (1 - log 2) ^ α, 2 ∫_{|y| ≥ 1} J(y) dy)` from
Lemma `\ref{fdm}`. -/
def c1Const (α β J₁ : ℝ) (J : ℝ → ℝ) : ℝ :=
  max (2 * J₁ * c0Const α β / (1 - Real.log 2) ^ α) (2 * ∫ y in {y : ℝ | 1 ≤ |y|}, J y)

theorem c1Const_def (α β J₁ : ℝ) (J : ℝ → ℝ) :
    c1Const α β J₁ J =
      max (2 * J₁ * c0Const α β / (1 - Real.log 2) ^ α) (2 * ∫ y in {y : ℝ | 1 ≤ |y|}, J y) := by
  rfl

/-- Strict positivity of `c1Const α β J₁ J` when `0 < α`, `0 < β < 1`, and `0 < J₁`. -/
theorem c1Const_pos {α β J₁ : ℝ} {J : ℝ → ℝ} (hα : 0 < α) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hJ₁ : 0 < J₁) : 0 < c1Const α β J₁ J := by
  rw [c1Const_def]
  have h1 : 0 < 2 * J₁ * c0Const α β / (1 - Real.log 2) ^ α :=
    div_pos (mul_pos (mul_pos zero_lt_two hJ₁) (c0Const_pos hα hβ₀ hβ₁))
      (Real.rpow_pos_of_pos one_sub_log_two_pos α)
  exact lt_of_lt_of_le h1 (le_max_left _ _)

private lemma superM_bdd {α β r ρ p L t : ℝ} (hP : IsAlgUpperAdmissible α β r ρ p L)
    (ht : tStar α r ≤ t) : ∃ M, ∀ y, |superM α β ρ p L t y| ≤ M :=
  ⟨1, fun y ↦ by rw [abs_of_pos (superM_pos _ _ _ _ _ _ _)]; exact superM_le_one hP ht y⟩

private lemma nonlocalOuterOp_superM_le {α β r ρ p L t x : ℝ} {J Z : ℝ → ℝ} {J₀ J₁ R₀ : ℝ}
    (hP : IsAlgUpperAdmissible α β r ρ p L) (hK : IsDecayKernelHyp J Z J₀ J₁ R₀)
    (ht : tStar α r ≤ t) :
    nonlocalOuterOp J 1 (superM α β ρ p L t) x ≤ (1 / 2) * ∫ y in {y : ℝ | 1 ≤ |y|}, J y := by
  have hJ := isSymmetricLevyKernel_of_isDecayKernelHyp hK
  have hint := hJ.integrableOn_outer_diff x zero_lt_one
    (continuous_superM_x hP ht).aestronglyMeasurable (superM_bdd hP ht)
  rw [nonlocalOuterOp_eq_Iic_add_Ici zero_lt_one hint]
  have hleft : ∫ y in Set.Iic (-1 : ℝ),
      (superM α β ρ p L t (x - y) - superM α β ρ p L t x) * J y ≤ 0 :=
    setIntegral_nonpos measurableSet_Iic fun y (hy : y ≤ -1) ↦
      mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (antitone_superM_x hP ht (show x ≤ x - y by linarith))) (hJ.nonneg y)
  have hint_right : IntegrableOn
      (fun y ↦ (superM α β ρ p L t (x - y) - superM α β ρ p L t x) * J y)
      (Set.Ici (1 : ℝ)) volume :=
    hint.mono_set fun _ hy ↦ le_trans hy (le_abs_self _)
  have hright : ∫ y in Set.Ici (1 : ℝ),
      (superM α β ρ p L t (x - y) - superM α β ρ p L t x) * J y ≤
      ∫ y in Set.Ici (1 : ℝ), J y :=
    setIntegral_mono_on hint_right (hJ.integrableOn_Ici_of_pos zero_lt_one) measurableSet_Ici
      fun y _ ↦ by
        have hdiff : superM α β ρ p L t (x - y) - superM α β ρ p L t x ≤ 1 := by
          linarith [superM_le_one hP ht (x - y), superM_pos α β ρ p L t x]
        calc (superM α β ρ p L t (x - y) - superM α β ρ p L t x) * J y
            ≤ 1 * J y := mul_le_mul_of_nonneg_right hdiff (hJ.nonneg y)
          _ = J y := one_mul _
  rw [integral_outer_eq_two_mul_Ici hJ]; linarith

private lemma nonlocalInnerOp_superM_le_decay {α β r ρ p L t x : ℝ} {J Z : ℝ → ℝ}
    {J₀ J₁ R₀ : ℝ} (hP : IsAlgUpperAdmissible α β r ρ p L)
    (hK : IsDecayKernelHyp J Z J₀ J₁ R₀) (ht : tStar α r ≤ t)
    (hgap : 1 ≤ xLevel α β ρ p L 1 t - xLevel α β ρ p L 2 t)
    (hx : xLevel α β ρ p L 1 t < x) :
    nonlocalInnerOp J 1 (superM α β ρ p L t) x ≤
      2 * J₁ * c0Const α β / (1 - Real.log 2) ^ α *
        (xLevel α β ρ p L 2 t) ^ (β * (α + 1) - 1) := by
  have hJ := isSymmetricLevyKernel_of_isDecayKernelHyp hK
  set x₁ := xLevel α β ρ p L 1 t
  set x₂ := xLevel α β ρ p L 2 t
  have hx₂_pos : 0 < x₂ := lt_trans hP.L_pos (L_lt_xLevel hP two_mem_Ioc_two ht)
  have hsub_Icc : Set.Icc (x - 1) (x + 1) ⊆ Set.Ioi x₂ := fun z hz ↦ by
    change x₂ < z; linarith [hz.1]
  have hw_c2 : ContDiffOn ℝ 2 (w α β ρ p L t) (Set.Icc (x - 1) (x + 1)) :=
    (contDiffOn_w_x hP two_mem_Ioc_two ht).mono hsub_Icc
  have hη : 0 < (x - x₁) / 2 := half_pos (sub_pos.mpr hx)
  have hm_c2 : ContDiffOn ℝ 2 (superM α β ρ p L t)
      (Set.Icc (x - (x - x₁) / 2) (x + (x - x₁) / 2)) :=
    (contDiffOn_superM_x hP ht).mono fun z hz ↦ by change x₁ < z; linarith [hz.1]
  have hm_int := hJ.integrableOn_inner zero_lt_one hη
    (continuous_superM_x hP ht).aestronglyMeasurable (superM_bdd hP ht) hm_c2
  have hw_int := hJ.integrableOn_inner_of_contDiffOn_Icc zero_lt_one hw_c2
  have hle_w : nonlocalInnerOp J 1 (superM α β ρ p L t) x ≤
      nonlocalInnerOp J 1 (w α β ρ p L t) x :=
    nonlocalInnerOp_mono_of_contact hJ.nonneg hm_int hw_int
      (fun y hy ↦ ⟨superM_le_w hP two_mem_Ioc_two ht (by linarith [hy.1]),
        superM_le_w hP two_mem_Ioc_two ht (by linarith [hy.2])⟩)
      (superM_of_gt hx)
  set M := c0Const α β * x₂ ^ (β * (α + 1) - 1) * (2 / (1 - Real.log 2) ^ α)
  have hM_nn : 0 ≤ M := by
    have h1 := (c0Const_pos hP.alpha_pos hP.beta_pos hP.beta_lt_one).le
    have h2 := Real.rpow_nonneg hx₂_pos.le (β * (α + 1) - 1)
    have h3 := div_nonneg zero_le_two (Real.rpow_nonneg one_sub_log_two_pos.le α)
    positivity
  have hdiff : ∀ y ∈ Set.Ioo (-1 : ℝ) 1,
      w α β ρ p L t (x + y) + w α β ρ p L t (x - y) - 2 * w α β ρ p L t x ≤ M * y ^ 2 := by
    intro y hy
    have habs : |y| ≤ 1 := (abs_lt.mpr hy).le
    have hsub_y : Set.Icc (x - |y|) (x + |y|) ⊆ Set.Ioi x₂ := fun z hz ↦
      hsub_Icc ⟨by linarith [hz.1], by linarith [hz.2]⟩
    refine secondDiff_le_of_deriv_deriv_le
      ((contDiffOn_w_x hP two_mem_Ioc_two ht).continuousOn.mono hsub_y)
      (fun z hz ↦ (hasDerivAt_w_x hP two_mem_Ioc_two ht
        (le_of_lt (hsub_y (Set.Ioo_subset_Icc_self hz)))).differentiableAt)
      (fun z hz ↦ (hasDerivAt_w_xx hP two_mem_Ioc_two ht
        (le_of_lt (hsub_y (Set.Ioo_subset_Icc_self hz)))).differentiableAt)
      fun z hz ↦ ?_
    have hz_gt : x₂ < z := hsub_y (Set.Ioo_subset_Icc_self hz)
    have hd2 := w_xx_decay_bound hP two_mem_Ioc_two ht hz_gt.le
    have hpow_le : z ^ (β * (α + 1) - 1) ≤ x₂ ^ (β * (α + 1) - 1) :=
      Real.rpow_le_rpow_of_nonpos hx₂_pos hz_gt.le (by linarith [hP.beta_mul_add_one_lt_one])
    have hw_le2 : w α β ρ p L t z ≤ 2 := w_le_level hP two_mem_Ioc_two ht hz_gt.le
    have h1log_ge : 1 - Real.log 2 ≤ 1 - Real.log (w α β ρ p L t z) := by
      linarith [Real.log_le_log (w_pos α β ρ p L t z) hw_le2]
    have hden_le : (1 - Real.log 2) ^ α ≤ (1 - Real.log (w α β ρ p L t z)) ^ α :=
      Real.rpow_le_rpow one_sub_log_two_pos.le h1log_ge hP.alpha_pos.le
    have hfrac_le : w α β ρ p L t z / (1 - Real.log (w α β ρ p L t z)) ^ α ≤
        2 / (1 - Real.log 2) ^ α :=
      (div_le_div_of_nonneg_left (w_pos α β ρ p L t z).le
        (Real.rpow_pos_of_pos one_sub_log_two_pos α) hden_le).trans
        (div_le_div_of_nonneg_right hw_le2 (Real.rpow_nonneg one_sub_log_two_pos.le α))
    have hmul1 : c0Const α β * z ^ (β * (α + 1) - 1) ≤
        c0Const α β * x₂ ^ (β * (α + 1) - 1) :=
      mul_le_mul_of_nonneg_left hpow_le (c0Const_pos hP.alpha_pos hP.beta_pos hP.beta_lt_one).le
    have hmul2 := mul_le_mul hmul1 hfrac_le
      (div_nonneg (w_pos α β ρ p L t z).le
        (Real.rpow_nonneg (one_sub_log_w_pos hP two_mem_Ioc_two ht hz_gt.le).le α))
      (mul_nonneg (c0Const_pos hP.alpha_pos hP.beta_pos hP.beta_lt_one).le
        (Real.rpow_nonneg hx₂_pos.le _))
    exact hd2.trans hmul2
  have hinner_w := nonlocalInnerOp_le_of_secondDiff_le hJ zero_lt_one hw_int hdiff
  rw [← MeasureTheory.integral_Icc_eq_integral_Ioo] at hinner_w
  have hsq_le := mul_le_mul_of_nonneg_left hK.integral_sq_Icc_le (div_nonneg hM_nn zero_le_two)
  calc nonlocalInnerOp J 1 (superM α β ρ p L t) x
      ≤ nonlocalInnerOp J 1 (w α β ρ p L t) x := hle_w
    _ ≤ M / 2 * ∫ y in Set.Icc (-1 : ℝ) 1, y ^ 2 * J y := hinner_w
    _ ≤ M / 2 * (2 * J₁) := hsq_le
    _ = 2 * J₁ * c0Const α β / (1 - Real.log 2) ^ α * x₂ ^ (β * (α + 1) - 1) := by dsimp [M]; ring

/-- Uniform dispersal bound (Lemma `\ref{fdm}`), with threshold `t₀ ≥ t^⋆` and constant `c1Const`
both independent of `ρ ≥ r`. -/
theorem exists_nonlocalPVOp_superM_le_c1Const_uniform {α β r p L : ℝ} {J Z : ℝ → ℝ}
    {J₀ J₁ R₀ : ℝ} (hPr : IsAlgUpperAdmissible α β r r p L)
    (hK : IsDecayKernelHyp J Z J₀ J₁ R₀) :
    ∃ t₀ ≥ tStar α r, ∀ ρ ≥ r, ∀ t ≥ t₀, ∀ x > xLevel α β ρ p L 1 t,
      nonlocalPVOp J (superM α β ρ p L t) x ≤ c1Const α β J₁ J := by
  have hJ := isSymmetricLevyKernel_of_isDecayKernelHyp hK
  have hgap_tend := tendsto_xLevel_sub_atTop hPr zero_lt_one one_lt_two le_rfl
  obtain ⟨t_gap, ht_gap⟩ := eventually_atTop.mp (hgap_tend.eventually (eventually_ge_atTop (1 : ℝ)))
  set A := 2 * J₁ * c0Const α β / (1 - Real.log 2) ^ α
  set B := ∫ y in {y : ℝ | 1 ≤ |y|}, J y
  have hA_pos : 0 < A := div_pos (mul_pos (mul_pos zero_lt_two hK.J₁_pos)
    (c0Const_pos hPr.alpha_pos hPr.beta_pos hPr.beta_lt_one))
    (Real.rpow_pos_of_pos one_sub_log_two_pos α)
  have hB_nn : 0 ≤ B :=
    setIntegral_nonneg (measurableSet_le measurable_const continuous_abs.measurable)
      fun y _ ↦ hJ.nonneg y
  have hbase : ∃ t₀ ≥ tStar α r, ∀ t ≥ t₀, ∀ x > xLevel α β r p L 1 t,
      nonlocalPVOp J (superM α β r p L t) x ≤ c1Const α β J₁ J := by
    rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
    · refine ⟨max (tStar α r) t_gap, le_max_left _ _, fun t ht x hx ↦ ?_⟩
      have ht_star := le_trans (le_max_left _ _) ht
      have hgap := ht_gap t (le_trans (le_max_right _ _) ht)
      have hin := nonlocalInnerOp_superM_le_decay hPr hK ht_star hgap hx
      have hout := nonlocalOuterOp_superM_le (x := x) hPr hK ht_star
      have hx₂_ge1 : 1 ≤ xLevel α β r p L 2 t :=
        le_trans hPr.one_le_L (L_le_xLevel hPr two_mem_Ioc_two ht_star)
      have hpow_le1 : (xLevel α β r p L 2 t) ^ (β * (α + 1) - 1) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_exponent_le hx₂_ge1
          (by linarith [hPr.beta_mul_add_one_lt_one] : β * (α + 1) - 1 ≤ 0)
      have hin_le : nonlocalInnerOp J 1 (superM α β r p L t) x ≤ A :=
        hin.trans (mul_le_of_le_one_right hA_pos.le hpow_le1)
      rw [nonlocalPVOp_def, c1Const_def]
      have hB_eq : ∫ y in {y : ℝ | 1 ≤ |y|}, J y = 0 := hB0.symm
      rw [hB_eq] at hout
      exact (add_le_add hin_le hout).trans (by linarith [le_max_left A (2 * B)])
    · have hexp_neg : β * (α + 1) - 1 < 0 := sub_neg.mpr hPr.beta_mul_add_one_lt_one
      have htend_pow : Tendsto (fun t ↦ (xLevel α β r p L 2 t) ^ (β * (α + 1) - 1))
          atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop (neg_pos.mpr hexp_neg)).comp
          (tendsto_xLevel_atTop hPr two_mem_Ioc_two) |> fun h ↦ h.congr fun t ↦ by simp
      have htend_scaled : Tendsto (fun t ↦ A * (xLevel α β r p L 2 t) ^ (β * (α + 1) - 1))
          atTop (nhds 0) := by simpa using htend_pow.const_mul A
      obtain ⟨t_dec, ht_dec⟩ :=
        eventually_atTop.mp (htend_scaled.eventually (gt_mem_nhds (half_pos hB_pos)))
      refine ⟨max (max (tStar α r) t_gap) t_dec,
        le_trans (le_max_left _ _) (le_max_left _ _), fun t ht x hx ↦ ?_⟩
      have ht_star := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
      have hgap := ht_gap t (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht)
      have hdec := (ht_dec t (le_trans (le_max_right _ _) ht)).le
      have hin := (nonlocalInnerOp_superM_le_decay hPr hK ht_star hgap hx).trans hdec
      have hout := nonlocalOuterOp_superM_le (x := x) hPr hK ht_star
      rw [nonlocalPVOp_def, c1Const_def]
      have hsum : nonlocalInnerOp J 1 (superM α β r p L t) x +
          nonlocalOuterOp J 1 (superM α β r p L t) x ≤ B := by linarith
      exact hsum.trans (by linarith [le_max_right A (2 * B)])
  obtain ⟨t₀, ht₀, hbound⟩ := hbase
  refine ⟨t₀, ht₀, fun ρ hρ t ht x hx ↦ ?_⟩
  have hr_ne : r ≠ 0 := hPr.r_pos.ne'
  have hratio : 1 ≤ ρ / r := (one_le_div hPr.r_pos).mpr hρ
  have hτ_ge : t₀ ≤ ρ / r * t := by
    have ht0_pos : 0 < t₀ := lt_of_lt_of_le (tStar_pos hPr.alpha_pos hPr.r_pos) ht₀
    have ht_pos : 0 < t := lt_of_lt_of_le ht0_pos ht
    calc t₀ ≤ 1 * t := by linarith
      _ ≤ ρ / r * t := mul_le_mul_of_nonneg_right hratio ht_pos.le
  have hx' : xLevel α β r p L 1 (ρ / r * t) < x := by rwa [← xLevel_scale hr_ne]
  have hfun : superM α β ρ p L t = superM α β r p L (ρ / r * t) :=
    funext fun y ↦ superM_scale hr_ne
  rw [hfun]; exact hbound (ρ / r * t) hτ_ge x hx'

/-- Lemma `\ref{fdm}`: uniform dispersal bound `D[m](t, x) ≤ 𝒞₁` for all `t ≥ t₀` and
`x > x₁(t)`. -/
theorem exists_nonlocalPVOp_superM_le_c1Const {α β r ρ p L : ℝ} {J Z : ℝ → ℝ} {J₀ J₁ R₀ : ℝ}
    (hP : IsAlgUpperAdmissible α β r ρ p L) (hK : IsDecayKernelHyp J Z J₀ J₁ R₀) :
    ∃ t₀ ≥ tStar α r, ∀ t ≥ t₀, ∀ x > xLevel α β ρ p L 1 t,
      nonlocalPVOp J (superM α β ρ p L t) x ≤ c1Const α β J₁ J := by
  obtain ⟨t₀, ht₀, hunif⟩ := exists_nonlocalPVOp_superM_le_c1Const_uniform
    (isAlgUpperAdmissible_base hP) hK
  exact ⟨t₀, ht₀, hunif ρ hP.r_le_rho⟩

/-! ### Section 4: Exponent `p̃`, Concave Potential `V₀`, and Tail Comparison (`\eqref{asx-x_1}`) -/

/-- Positive exponent `p̃ = 2 / (1 - β (α + 1)) > 2` used in the proof of Lemma `\ref{apld}`
(line 1053) and Proposition `\ref{apubp}` (line 1135). -/
def pTilde (α β : ℝ) : ℝ := 2 / (1 - β * (α + 1))

theorem pTilde_def (α β : ℝ) : pTilde α β = 2 / (1 - β * (α + 1)) := by rfl

/-- Strict bound `2 < pTilde α β` whenever `0 < α` and `0 < β < 1 / (α + 1)`. -/
theorem two_lt_pTilde {α β : ℝ} (hα : 0 < α) (hβ₀ : 0 < β) (hβ : β < 1 / (α + 1)) :
    2 < pTilde α β := by
  have ha1 : 0 < α + 1 := by linarith
  have hprod_pos : 0 < β * (α + 1) := mul_pos hβ₀ ha1
  have hprod_lt : β * (α + 1) < 1 := (lt_div_iff₀ ha1).mp hβ
  rw [pTilde_def, lt_div_iff₀ (sub_pos.mpr hprod_lt)]
  linarith

/-- Strict positivity `0 < pTilde α β` whenever `0 < α` and `0 < β < 1 / (α + 1)`. -/
theorem pTilde_pos {α β : ℝ} (hα : 0 < α) (hβ₀ : 0 < β) (hβ : β < 1 / (α + 1)) :
    0 < pTilde α β := lt_trans zero_lt_two (two_lt_pTilde hα hβ₀ hβ)

private def V0 (α β p L x : ℝ) : ℝ := (1 - Real.log (v0 β p L x)) ^ (α + 1) - 1

private lemma hasDerivAt_V0 {α β p L x : ℝ} (hβ : 0 < β) (hL : 0 < L) (hLp : p ≤ β * L ^ β)
    (hx : L < x) :
    HasDerivAt (V0 α β p L) ((α + 1) * (1 + phi0 β p L x) ^ α * deriv (phi0 β p L) x) x := by
  have h1phi := one_add_phi0_pos hβ hL hLp x
  have hd_phi : HasDerivAt (fun z ↦ 1 + phi0 β p L z) (deriv (phi0 β p L) x) x := by
    simpa [deriv_phi0_eq hL hx] using (hasDerivAt_phi0 (β := β) (p := p) hL hx).const_add 1
  have h_ev : V0 α β p L =ᶠ[nhds x] fun z ↦ (1 + phi0 β p L z) ^ (α + 1) - 1 :=
    Eventually.of_forall fun z ↦ by dsimp [V0]; rw [one_add_phi0_eq]
  refine (((hd_phi.rpow_const (p := α + 1) (Or.inl h1phi.ne')).sub_const 1).congr_of_eventuallyEq
    h_ev.symm).congr_deriv ?_
  rw [add_sub_cancel_right]; ring

private lemma hasDerivAt_deriv_V0 {α β p L x : ℝ} (hβ : 0 < β) (hL : 0 < L)
    (hLp : p ≤ β * L ^ β) (hx : L < x) :
    HasDerivAt (deriv (V0 α β p L))
      ((α + 1) * (1 + phi0 β p L x) ^ (α - 1) *
        (α * (deriv (phi0 β p L) x) ^ 2 +
          (1 + phi0 β p L x) * deriv (deriv (phi0 β p L)) x)) x := by
  have h1phi := one_add_phi0_pos hβ hL hLp x
  have hd_1phi : HasDerivAt (fun z ↦ 1 + phi0 β p L z) (deriv (phi0 β p L) x) x := by
    simpa [deriv_phi0_eq hL hx] using (hasDerivAt_phi0 (β := β) (p := p) hL hx).const_add 1
  have hd_dphi : HasDerivAt (deriv (phi0 β p L)) (deriv (deriv (phi0 β p L)) x) x := by
    have hd2 := hasDerivAt_deriv_phi0 (β := β) (p := p) hL hx; rwa [← hd2.deriv] at hd2
  have hd_prod :=
    ((hd_1phi.rpow_const (p := α) (Or.inl h1phi.ne')).const_mul (α + 1)).fun_mul hd_dphi
  have h_ev : deriv (V0 α β p L) =ᶠ[nhds x]
      fun z ↦ (α + 1) * (1 + phi0 β p L z) ^ α * deriv (phi0 β p L) z := by
    filter_upwards [lt_mem_nhds hx] with z hz using (hasDerivAt_V0 (α := α) hβ hL hLp hz).deriv
  refine (hd_prod.congr_of_eventuallyEq h_ev).congr_deriv ?_
  have hpow : (1 + phi0 β p L x) ^ α = (1 + phi0 β p L x) ^ (α - 1) * (1 + phi0 β p L x) := by
    rw [← Real.rpow_add_one h1phi.ne', sub_add_cancel]
  rw [hpow]; ring

private lemma tendsto_one_add_phi0_div_rpow {β p L : ℝ} (hβ : 0 < β) (hL : 0 < L) :
    Tendsto (fun x : ℝ ↦ (1 + phi0 β p L x) / x ^ β) atTop (nhds 1) := by
  have h1 : Tendsto (fun x : ℝ ↦ p * (Real.log x / x ^ β)) atTop (nhds 0) := by
    simpa [mul_zero] using (tendsto_log_rpow_div_rpow_atTop 1 hβ).const_mul p |> fun h ↦
      h.congr' (by filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx; simp)
  have h2 : Tendsto (fun x : ℝ ↦ (1 - Real.log (cL β p L)) * x ^ (-β)) atTop (nhds 0) := by
    simpa [mul_zero] using (tendsto_rpow_neg_atTop hβ).const_mul (1 - Real.log (cL β p L))
  have hcomb : Tendsto (fun x : ℝ ↦ 1 - p * (Real.log x / x ^ β) +
      (1 - Real.log (cL β p L)) * x ^ (-β)) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds.sub h1).add h2
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop L] with x hx
  have hxpos : 0 < x := lt_of_lt_of_le hL hx
  rw [phi0_of_ge hL hx, Real.rpow_neg hxpos.le]
  have hxβ_ne : x ^ β ≠ 0 := (Real.rpow_pos_of_pos hxpos β).ne'
  field_simp [hxβ_ne]; ring

private lemma exists_V0_subadd {α β r ρ p L : ℝ} (hP : IsAlgUpperAdmissible α β r ρ p L) :
    ∃ Ltilde > L, ∀ a ≥ Ltilde, ∀ b ≥ Ltilde,
      V0 α β p L (a + b) ≤ V0 α β p L a + V0 α β p L b := by
  have ha1 : 0 < α + 1 := by linarith [hP.alpha_pos]
  have hba1_pos : 0 < β * (α + 1) := mul_pos hP.beta_pos ha1
  have hba1_lt1 : β * (α + 1) < 1 := hP.beta_mul_add_one_lt_one
  have ht_phi := tendsto_one_add_phi0_div_rpow (p := p) hP.beta_pos hP.L_pos
  have ht_V0 : Tendsto (fun x : ℝ ↦ V0 α β p L x / x ^ (β * (α + 1))) atTop (nhds 1) := by
    have hpow : Tendsto (fun x : ℝ ↦ ((1 + phi0 β p L x) / x ^ β) ^ (α + 1)) atTop (nhds 1) := by
      simpa [Real.one_rpow, Function.comp_def] using (Real.continuousAt_rpow_const (1 : ℝ) (α + 1)
        (Or.inl one_ne_zero)).tendsto.comp ht_phi
    have hsub := hpow.sub (tendsto_rpow_neg_atTop hba1_pos)
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp [V0]
    rw [← one_add_phi0_eq, Real.div_rpow (one_add_phi0_pos hP.beta_pos hP.L_pos hP.p_le_beta_L x).le
      (Real.rpow_nonneg hx.le β), ← Real.rpow_mul hx.le, Real.rpow_neg hx.le, sub_div,
      inv_eq_one_div]
  have ht_2V : Tendsto (fun x : ℝ ↦ (2 * V0 α β p L x - V0 α β p L (2 * x)) /
      x ^ (β * (α + 1))) atTop (nhds (2 - (2 : ℝ) ^ (β * (α + 1)))) := by
    have hV2x : Tendsto (fun x : ℝ ↦ V0 α β p L (2 * x) / (2 * x) ^ (β * (α + 1)))
        atTop (nhds 1) := ht_V0.comp (tendsto_id.const_mul_atTop zero_lt_two)
    have hscaled : Tendsto (fun x : ℝ ↦ 2 * (V0 α β p L x / x ^ (β * (α + 1))) -
        (2 : ℝ) ^ (β * (α + 1)) * (V0 α β p L (2 * x) / (2 * x) ^ (β * (α + 1))))
        atTop (nhds (2 - (2 : ℝ) ^ (β * (α + 1)))) := by
      simpa using (ht_V0.const_mul 2).sub (hV2x.const_mul ((2 : ℝ) ^ (β * (α + 1))))
    refine hscaled.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.mul_rpow zero_le_two hx.le]
    have h2ne : (2 : ℝ) ^ (β * (α + 1)) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
    have hxne : x ^ (β * (α + 1)) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
    field_simp [h2ne, hxne]
  have h2_gap : 0 < 2 - (2 : ℝ) ^ (β * (α + 1)) := by
    have hlt : (2 : ℝ) ^ (β * (α + 1)) < (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two hba1_lt1
    rw [Real.rpow_one] at hlt; linarith
  have hev_sub : ∀ᶠ x in atTop, V0 α β p L (2 * x) ≤ 2 * V0 α β p L x := by
    filter_upwards [ht_2V.eventually (Ioi_mem_nhds h2_gap), eventually_gt_atTop (0 : ℝ)]
      with x hpos hx
    have hnum := (div_pos_iff_of_pos_right (Real.rpow_pos_of_pos hx (β * (α + 1)))).mp hpos
    linarith
  have hev_conc : ∀ᶠ x in atTop, deriv (deriv (V0 α β p L)) x ≤ 0 := by
    have ht_fac : Tendsto (fun x : ℝ ↦ 1 - p / (β * (1 - β)) * x ^ (-β)) atTop (nhds 1) := by
      simpa [mul_zero, sub_zero] using tendsto_const_nhds.sub
        ((tendsto_rpow_neg_atTop hP.beta_pos).const_mul (p / (β * (1 - β))))
    have ht_br : Tendsto (fun x : ℝ ↦ α * β - (1 - β) * ((1 + phi0 β p L x) / x ^ β) *
        (1 - p / (β * (1 - β)) * x ^ (-β))) atTop (nhds (β * (α + 1) - 1)) := by
      have h := (tendsto_const_nhds (x := α * β)).sub (((ht_phi.const_mul (1 - β)).mul ht_fac))
      convert h using 2; ring
    filter_upwards [ht_br.eventually (Iio_mem_nhds (sub_neg.mpr hba1_lt1)),
      eventually_gt_atTop L] with x hbr hxL
    have hxpos : 0 < x := lt_trans hP.L_pos hxL
    have h1phi := one_add_phi0_pos hP.beta_pos hP.L_pos hP.p_le_beta_L x
    rw [(hasDerivAt_deriv_V0 (α := α) hP.beta_pos hP.L_pos hP.p_le_beta_L hxL).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg ha1.le (Real.rpow_nonneg h1phi.le _)) ?_
    have hdphi_sq : (deriv (phi0 β p L) x) ^ 2 ≤ β ^ 2 * x ^ (2 * β - 2) := by
      have hd_ub : deriv (phi0 β p L) x ≤ β * x ^ (β - 1) := by
        rw [deriv_phi0_eq hP.L_pos hxL]
        linarith [mul_pos hP.p_pos (Real.rpow_pos_of_pos hxpos (-1 : ℝ))]
      calc (deriv (phi0 β p L) x) ^ 2 ≤ (β * x ^ (β - 1)) ^ 2 :=
            pow_le_pow_left₀ (deriv_phi0_pos hP.beta_pos hP.L_pos hP.p_le_beta_L hxL).le hd_ub 2
        _ = β ^ 2 * (x ^ (β - 1)) ^ (2 : ℝ) := by norm_cast; ring
        _ = β ^ 2 * x ^ (2 * β - 2) := by rw [← Real.rpow_mul hxpos.le]; congr 2; ring
    have hddphi_eq : (1 + phi0 β p L x) * deriv (deriv (phi0 β p L)) x =
        -(β * x ^ (2 * β - 2)) * ((1 - β) * ((1 + phi0 β p L x) / x ^ β) *
          (1 - p / (β * (1 - β)) * x ^ (-β))) := by
      rw [(hasDerivAt_deriv_phi0 (β := β) (p := p) hP.L_pos hxL).deriv]
      have hxb_ne : x ^ β ≠ 0 := (Real.rpow_pos_of_pos hxpos β).ne'
      have hb_ne : β ≠ 0 := hP.beta_pos.ne'
      have h1b_ne : 1 - β ≠ 0 := hP.one_sub_beta_pos.ne'
      have hpow1 : x ^ (2 * β - 2) * x ^ (-β) = x ^ (β - 2) := by
        rw [← Real.rpow_add hxpos]; congr 1; ring
      have hpow2 : x ^ (2 * β - 2) = x ^ β * x ^ (β - 2) := by
        rw [← Real.rpow_add hxpos]; congr 1; ring
      have hpow3 : x ^ (β - 2) * x ^ (-β) = x ^ (-2 : ℝ) := by
        rw [← Real.rpow_add hxpos]; congr 1; ring
      rw [hpow2]
      calc (1 + phi0 β p L x) * (-β * (1 - β) * x ^ (β - 2) + p * x ^ (-2 : ℝ))
          = (1 + phi0 β p L x) * (-β * (1 - β) * x ^ (β - 2) +
              p * (x ^ (β - 2) * x ^ (-β))) := by rw [hpow3]
        _ = -(β * (x ^ β * x ^ (β - 2))) * ((1 - β) * ((1 + phi0 β p L x) / x ^ β) *
              (1 - p / (β * (1 - β)) * x ^ (-β))) := by field_simp [hxb_ne, hb_ne, h1b_ne]; ring
    have hinner_le : α * (deriv (phi0 β p L) x) ^ 2 +
        (1 + phi0 β p L x) * deriv (deriv (phi0 β p L)) x ≤
        β * x ^ (2 * β - 2) * (α * β - (1 - β) * ((1 + phi0 β p L x) / x ^ β) *
          (1 - p / (β * (1 - β)) * x ^ (-β))) := by
      rw [hddphi_eq]
      have hmul := mul_le_mul_of_nonneg_left hdphi_sq hP.alpha_pos.le
      linarith
    exact hinner_le.trans (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hP.beta_pos.le (Real.rpow_nonneg hxpos.le _)) hbr.le)
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.mp hev_sub
  obtain ⟨L₂, hL₂⟩ := eventually_atTop.mp hev_conc
  let Ltilde := max (L + 1) (max L₁ L₂)
  have hLt_gt : L < Ltilde := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hLt_L₁ : L₁ ≤ Ltilde := le_trans (le_max_left _ _) (le_max_right _ _)
  have hLt_L₂ : L₂ ≤ Ltilde := le_trans (le_max_right _ _) (le_max_right _ _)
  have hV0'_anti : AntitoneOn (deriv (V0 α β p L)) (Set.Ici Ltilde) := by
    have hd_V0' : DifferentiableOn ℝ (deriv (V0 α β p L)) (Set.Ici Ltilde) := fun z hz ↦
      (hasDerivAt_deriv_V0 (α := α) hP.beta_pos hP.L_pos hP.p_le_beta_L
        (lt_of_lt_of_le hLt_gt hz)).differentiableAt.differentiableWithinAt
    refine antitoneOn_of_deriv_nonpos (convex_Ici Ltilde) hd_V0'.continuousOn
      (hd_V0'.mono interior_subset) fun z hz ↦ hL₂ z (hLt_L₂.trans (interior_subset hz))
  have hshift_mono : ∀ c ≥ Ltilde, MonotoneOn (fun s ↦ V0 α β p L s - V0 α β p L (s + c))
      (Set.Ici Ltilde) := by
    intro c hc
    have hc_pos : 0 < c := lt_trans hP.L_pos (lt_of_lt_of_le hLt_gt hc)
    have hdiff : DifferentiableOn ℝ (fun s ↦ V0 α β p L s - V0 α β p L (s + c))
        (Set.Ici Ltilde) := fun s hs ↦ by
      have hd1 := hasDerivAt_V0 (α := α) hP.beta_pos hP.L_pos hP.p_le_beta_L
        (lt_of_lt_of_le hLt_gt hs)
      have hd2 : HasDerivAt (fun u ↦ V0 α β p L (u + c))
          ((α + 1) * (1 + phi0 β p L (s + c)) ^ α * deriv (phi0 β p L) (s + c) * 1) s := by
        simpa [Function.comp_def] using (hasDerivAt_V0 (α := α) hP.beta_pos hP.L_pos hP.p_le_beta_L
          (by linarith [hLt_gt, hs.out] : L < s + c)).comp s ((hasDerivAt_id s).add_const c)
      exact (hd1.fun_sub hd2).differentiableAt.differentiableWithinAt
    refine monotoneOn_of_deriv_nonneg (convex_Ici Ltilde) hdiff.continuousOn
      (hdiff.mono interior_subset) fun s hs ↦ ?_
    have hs_mem : s ∈ Set.Ici Ltilde := interior_subset hs
    have hd1 := hasDerivAt_V0 (α := α) hP.beta_pos hP.L_pos hP.p_le_beta_L
      (lt_of_lt_of_le hLt_gt hs_mem)
    have hd2 : HasDerivAt (fun u ↦ V0 α β p L (u + c))
        ((α + 1) * (1 + phi0 β p L (s + c)) ^ α * deriv (phi0 β p L) (s + c) * 1) s := by
      simpa [Function.comp_def] using (hasDerivAt_V0 (α := α) hP.beta_pos hP.L_pos hP.p_le_beta_L
        (by linarith [hLt_gt, hs_mem.out] : L < s + c)).comp s ((hasDerivAt_id s).add_const c)
    rw [(hd1.fun_sub hd2).deriv, mul_one, ← hd1.deriv,
      ← (hasDerivAt_V0 (α := α) hP.beta_pos hP.L_pos hP.p_le_beta_L
        (by linarith [hLt_gt, hs_mem.out] : L < s + c)).deriv]
    exact sub_nonneg.mpr (hV0'_anti hs_mem (by change Ltilde ≤ s + c; linarith [hs_mem.out])
      (by linarith))
  refine ⟨Ltilde, hLt_gt, fun a ha b hb ↦ ?_⟩
  have h1 := hshift_mono a ha (Set.mem_Ici.mpr le_rfl) hb hb
  have h2 := hshift_mono Ltilde le_rfl (Set.mem_Ici.mpr le_rfl) ha ha
  have h3 := hL₁ Ltilde hLt_L₁
  dsimp only at h1 h2
  rw [two_mul] at h3
  rw [add_comm b a, add_comm Ltilde a] at h1
  linarith

/-- Lower bound `\eqref{asx-x_1}`: for `ϱ ∈ (0, 1)` and large `t`, `v₀⁻¹(w(t, x)) ≤ x - x₁(t)`
for all `x ≥ x_ϱ(t)`. -/
theorem exists_v0Inv_w_le_x_sub_xLevel {α β r ρ p L ϱ : ℝ}
    (hP : IsAlgUpperAdmissible α β r ρ p L) (hϱ : ϱ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ tTil ≥ tStar α r, ∀ t ≥ tTil, ∀ x ≥ xLevel α β ρ p L ϱ t,
      v0Inv β p L (w α β ρ p L t x) ≤ x - xLevel α β ρ p L 1 t := by
  obtain ⟨Ltilde, hLt_gt, hsub⟩ := exists_V0_subadd hP
  obtain ⟨tA, htA⟩ := eventually_atTop.mp
    ((tendsto_xLevel_sub_atTop hP hϱ.1 hϱ.2 (by norm_num)).eventually (eventually_ge_atTop Ltilde))
  obtain ⟨tB, htB⟩ := eventually_atTop.mp
    ((tendsto_xLevel_atTop hP one_mem_Ioc_two).eventually (eventually_ge_atTop Ltilde))
  refine ⟨max (tStar α r) (max tA tB), le_max_left _ _, fun t ht x hx ↦ ?_⟩
  have ht_star := le_trans (le_max_left _ _) ht
  have hx1_ge : Ltilde ≤ xLevel α β ρ p L 1 t :=
    htB t (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht)
  have hdiff_ge : Ltilde ≤ x - xLevel α β ρ p L 1 t :=
    le_trans (htA t (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht)) (by linarith)
  have hV_sub : V0 α β p L x ≤ V0 α β p L (x - xLevel α β ρ p L 1 t) +
      V0 α β p L (xLevel α β ρ p L 1 t) := by
    simpa [sub_add_cancel] using
      hsub (x - xLevel α β ρ p L 1 t) hdiff_ge (xLevel α β ρ p L 1 t) hx1_ge
  have hV_x1 : V0 α β p L (xLevel α β ρ p L 1 t) = ρ * (α + 1) * t := by
    dsimp [V0]
    have h1 := one_sub_log_v0_xLevel_rpow hP one_mem_Ioc_two ht_star
    simp only [Real.log_one, sub_zero, Real.one_rpow] at h1; linarith
  have hϱ_mem : ϱ ∈ Set.Ioc (0 : ℝ) 2 := ⟨hϱ.1, hϱ.2.le.trans (by norm_num)⟩
  have hw_Ioc : w α β ρ p L t x ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨w_pos _ _ _ _ _ _ _, (w_le_level hP hϱ_mem ht_star hx).trans hϱ.2.le⟩
  have hV_inv : V0 α β p L (v0Inv β p L (w α β ρ p L t x)) = V0 α β p L x - ρ * (α + 1) * t := by
    dsimp [V0]
    rw [v0_v0Inv hP.beta_pos hP.L_pos hP.p_le_beta_L hw_Ioc, one_sub_log_w_eq,
      ← Real.rpow_mul (w_inner_pos hP hϱ_mem ht_star hx).le,
      one_div_mul_cancel (by linarith [hP.alpha_pos]), Real.rpow_one]
    ring
  have hV_le : V0 α β p L (v0Inv β p L (w α β ρ p L t x)) ≤
      V0 α β p L (x - xLevel α β ρ p L 1 t) := by linarith
  have hV_mono : StrictMonoOn (V0 α β p L) (Set.Ici L) := by
    intro u hu v hv huv
    dsimp [V0]
    have hphi := strictMonoOn_phi0 hP.beta_pos hP.L_pos hP.p_le_beta_L hu hv huv
    rw [← one_add_phi0_eq, ← one_add_phi0_eq]
    have h1u := one_add_phi0_pos hP.beta_pos hP.L_pos hP.p_le_beta_L u
    exact sub_lt_sub_right (Real.rpow_lt_rpow h1u.le (by linarith) (by linarith [hP.alpha_pos])) 1
  by_contra hgt; push Not at hgt
  have hlt := hV_mono (le_trans hLt_gt.le hdiff_ge)
    (L_le_v0Inv hP.beta_pos hP.L_pos hP.p_le_beta_L hw_Ioc) hgt
  linarith

private lemma antitoneOn_rpow_mul_exp_neg_rpow {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    AntitoneOn (fun u : ℝ ↦ u ^ γ * Real.exp (-u ^ β)) (Set.Ici ((γ / β) ^ (1 / β))) := by
  set M := (γ / β) ^ (1 / β)
  have hM_pos : 0 < M := Real.rpow_pos_of_pos (div_pos hγ hβ) _
  have hderiv : ∀ u ∈ Set.Ici M,
      HasDerivAt (fun z : ℝ ↦ z ^ γ * Real.exp (-z ^ β))
        (u ^ (γ - 1) * (γ - β * u ^ β) * Real.exp (-u ^ β)) u := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le hM_pos hu
    have hd1 := Real.hasDerivAt_rpow_const (x := u) (p := γ) (Or.inl hu_pos.ne')
    have hd2 := ((Real.hasDerivAt_rpow_const (x := u) (p := β) (Or.inl hu_pos.ne')).neg).exp
    refine (hd1.mul hd2).congr_deriv ?_
    have hpow : u ^ γ * u ^ (β - 1) = u ^ (γ - 1) * u ^ β := by
      rw [← Real.rpow_add hu_pos, ← Real.rpow_add hu_pos]; congr 1; ring
    calc γ * u ^ (γ - 1) * Real.exp (-u ^ β) + u ^ γ * (Real.exp (-u ^ β) * -(β * u ^ (β - 1)))
        = (γ * u ^ (γ - 1) - β * (u ^ γ * u ^ (β - 1))) * Real.exp (-u ^ β) := by ring
      _ = (γ * u ^ (γ - 1) - β * (u ^ (γ - 1) * u ^ β)) * Real.exp (-u ^ β) := by rw [hpow]
      _ = u ^ (γ - 1) * (γ - β * u ^ β) * Real.exp (-u ^ β) := by ring
  have hdiff : DifferentiableOn ℝ (fun z : ℝ ↦ z ^ γ * Real.exp (-z ^ β)) (Set.Ici M) :=
    fun u hu ↦ (hderiv u hu).differentiableAt.differentiableWithinAt
  refine antitoneOn_of_deriv_nonpos (convex_Ici M) hdiff.continuousOn
    (hdiff.mono interior_subset) fun u hu ↦ ?_
  have hu_mem : u ∈ Set.Ici M := interior_subset hu
  have hu_pos : 0 < u := lt_of_lt_of_le hM_pos hu_mem
  rw [(hderiv u hu_mem).deriv]
  have hpow_ge : γ / β ≤ u ^ β := by
    calc γ / β = M ^ β := by
          dsimp [M]; rw [← Real.rpow_mul (div_pos hγ hβ).le, one_div_mul_cancel hβ.ne',
            Real.rpow_one]
      _ ≤ u ^ β := Real.rpow_le_rpow hM_pos.le hu_mem hβ.le
  have hbr_le : γ - β * u ^ β ≤ 0 := by linarith [(div_le_iff₀ hβ).mp hpow_ge]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hu_pos.le _) hbr_le) (Real.exp_nonneg _)

/-- Unified sub-exponential tail comparison on `x ≥ x_ϱ(t)`: for any `γ > 0` and `ϱ ∈ (0, 1)`,
there exist `t_γ ≥ t^⋆` and `C > 0` such that
`(x - x₁(t)) ^ γ * exp (-(x - x₁(t)) ^ β) ≤ C * w(t, x) / (1 - log w(t, x)) ^ ((p - γ) / β)`.
Applied with `γ = 1 - β` (for `I₁`) and `γ = pTilde α β` (for `I₅`). -/
theorem exists_x_sub_xLevel_rpow_exp_neg_le_w {α β r ρ p L ϱ γ : ℝ}
    (hP : IsAlgUpperAdmissible α β r ρ p L) (hϱ : ϱ ∈ Set.Ioo (0 : ℝ) 1) (hγ : 0 < γ) :
    ∃ tγ ≥ tStar α r, ∃ C > 0, ∀ t ≥ tγ, ∀ x ≥ xLevel α β ρ p L ϱ t,
      (x - xLevel α β ρ p L 1 t) ^ γ * Real.exp (-(x - xLevel α β ρ p L 1 t) ^ β) ≤
        C * w α β ρ p L t x / (1 - Real.log (w α β ρ p L t x)) ^ ((p - γ) / β) := by
  obtain ⟨tTil, htTil, hinv_le⟩ := exists_v0Inv_w_le_x_sub_xLevel hP hϱ
  set M := max 1 ((γ / β) ^ (1 / β))
  have hM_ge1 : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
  obtain ⟨tM, htM⟩ := eventually_atTop.mp
    ((tendsto_xLevel_sub_atTop hP hϱ.1 hϱ.2 (by norm_num)).eventually (eventually_ge_atTop M))
  let C₁ : ℝ := ((1 + p / β) * L ^ β) ^ (γ / β) / cL β p L
  let Smax : ℝ := 1 + M ^ β + p * Real.log L
  let C₂ : ℝ := M ^ γ * Real.exp (-M ^ β) *
      max 1 (Smax ^ ((p - γ) / β)) / Real.exp (1 - Smax)
  have hC₁_pos : 0 < C₁ := div_pos (Real.rpow_pos_of_pos
    (mul_pos (by linarith [div_pos hP.p_pos hP.beta_pos])
      (Real.rpow_pos_of_pos hP.L_pos β)) _) (cL_pos hP.L_pos)
  have hC₂_pos : 0 < C₂ := div_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hM_pos γ)
    (Real.exp_pos _)) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))) (Real.exp_pos _)
  refine ⟨max tTil tM, le_trans htTil (le_max_left _ _), max C₁ C₂,
    lt_of_lt_of_le hC₁_pos (le_max_left _ _), fun t ht x hx ↦ ?_⟩
  have ht_til := le_trans (le_max_left _ _) ht
  have ht_star := le_trans htTil ht_til
  have hdiff_ge_M : M ≤ x - xLevel α β ρ p L 1 t :=
    le_trans (htM t (le_trans (le_max_right _ _) ht)) (by linarith)
  have hϱ_mem : ϱ ∈ Set.Ioc (0 : ℝ) 2 := ⟨hϱ.1, hϱ.2.le.trans (by norm_num)⟩
  set W := w α β ρ p L t x
  set S := 1 - Real.log W
  have hW_Ioo : W ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨w_pos _ _ _ _ _ _ _, lt_of_le_of_lt (w_le_level hP hϱ_mem ht_star hx) hϱ.2⟩
  have hS_ge1 : 1 ≤ S := one_le_one_sub_log hW_Ioo.1 hW_Ioo.2.le
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS_ge1
  have hLβ_ge1 : 1 ≤ L ^ β := Real.one_le_rpow hP.one_le_L hP.beta_pos.le
  have hlog_exp : Real.log (Real.exp (L ^ β) / W) = L ^ β - Real.log W := by
    rw [Real.log_div (Real.exp_pos _).ne' hW_Ioo.1.ne', Real.log_exp]
  have hlog_cL : Real.log (cL β p L / W) = L ^ β - p * Real.log L - Real.log W := by
    rw [Real.log_div (cL_pos hP.L_pos).ne' hW_Ioo.1.ne', log_cL hP.L_pos]
  set A := Real.log (cL β p L / W) + p / β * Real.log (Real.log (Real.exp (L ^ β) / W))
  have hLβ_sub_ge_S : S ≤ L ^ β - Real.log W := by dsimp [S]; linarith
  have hLβ_sub_ge1 : 1 ≤ L ^ β - Real.log W := le_trans hS_ge1 hLβ_sub_ge_S
  have hLβ_sub_pos : 0 < L ^ β - Real.log W := lt_of_lt_of_le zero_lt_one hLβ_sub_ge1
  have hLβ_sub_le : L ^ β - Real.log W ≤ L ^ β * S := by
    dsimp [S]
    have hneg_log : 0 ≤ -Real.log W := by linarith [Real.log_nonpos hW_Ioo.1.le hW_Ioo.2.le]
    nlinarith
  have hA_pos : 0 < A := by
    set z := v0Inv β p L W
    have hzL : L < z := L_lt_v0Inv hP.beta_pos hP.L_pos hP.p_le_beta_L hW_Ioo
    have hzW : v0 β p L z = W :=
      v0_v0Inv hP.beta_pos hP.L_pos hP.p_le_beta_L ⟨hW_Ioo.1, hW_Ioo.2.le⟩
    have hphi_gt : phi0 β p L L < phi0 β p L z :=
      strictMonoOn_phi0 hP.beta_pos hP.L_pos hP.p_le_beta_L (Set.mem_Ici.mpr le_rfl) hzL.le hzL
    rw [phi0_of_ge hP.L_pos le_rfl, phi0_of_ge hP.L_pos hzL.le, log_cL hP.L_pos] at hphi_gt
    have hlogW_eq : -Real.log W = z ^ β - p * Real.log z - (L ^ β - p * Real.log L) := by
      rw [← hzW, v0_eq_exp_of_ge hP.L_pos hzL.le, Real.log_exp]; ring
    have hinner_gt : L ^ β < L ^ β - Real.log W := by linarith
    have hlog_gt : β * Real.log L < Real.log (L ^ β - Real.log W) :=
      (Real.log_rpow hP.L_pos β).symm.trans_lt
        (Real.log_lt_log (Real.rpow_pos_of_pos hP.L_pos β) hinner_gt)
    have hmul_gt : p * Real.log L < p / β * Real.log (L ^ β - Real.log W) := by
      calc p * Real.log L = p / β * (β * Real.log L) := by field_simp [hP.beta_pos.ne']
        _ < p / β * Real.log (L ^ β - Real.log W) :=
          mul_lt_mul_of_pos_left hlog_gt (div_pos hP.p_pos hP.beta_pos)
    dsimp [A]; rw [hlog_exp, hlog_cL]; linarith
  have hy0_le : A ^ (1 / β) ≤ x - xLevel α β ρ p L 1 t :=
    (v0Inv_lower hP.beta_pos hP.p_pos hP.one_le_L hP.p_le_beta_L hW_Ioo).trans
      (hinv_le t ht_til x hx)
  have hanti := antitoneOn_rpow_mul_exp_neg_rpow hP.beta_pos hγ
  rcases le_or_gt M (A ^ (1 / β)) with hMy0 | hy0M
  · have hstep1 := hanti (le_trans (le_max_right _ _) hMy0)
      (le_trans (le_max_right _ _) hdiff_ge_M) hy0_le
    dsimp only at hstep1
    have hy0_pow_γ : (A ^ (1 / β)) ^ γ = A ^ (γ / β) := by
      rw [← Real.rpow_mul hA_pos.le, one_div_mul_eq_div]
    have hy0_pow_β : (A ^ (1 / β)) ^ β = A := by
      rw [← Real.rpow_mul hA_pos.le, one_div_mul_cancel hP.beta_pos.ne', Real.rpow_one]
    rw [hy0_pow_γ, hy0_pow_β] at hstep1
    have hA_le : A ≤ (1 + p / β) * L ^ β * S := by
      have h1 : Real.log (cL β p L / W) ≤ L ^ β * S := by
        rw [hlog_cL]
        linarith [mul_nonneg hP.p_pos.le (Real.log_nonneg hP.one_le_L)]
      have h2 : Real.log (L ^ β - Real.log W) ≤ L ^ β * S :=
        (Real.log_le_sub_one_of_pos hLβ_sub_pos).trans (by linarith)
      have h3 := mul_le_mul_of_nonneg_left h2 (div_pos hP.p_pos hP.beta_pos).le
      dsimp [A]; rw [hlog_exp]; linarith
    have hA_rpow : A ^ (γ / β) ≤ ((1 + p / β) * L ^ β) ^ (γ / β) * S ^ (γ / β) := by
      calc A ^ (γ / β) ≤ ((1 + p / β) * L ^ β * S) ^ (γ / β) :=
            Real.rpow_le_rpow hA_pos.le hA_le (div_pos hγ hP.beta_pos).le
        _ = ((1 + p / β) * L ^ β) ^ (γ / β) * S ^ (γ / β) :=
            Real.mul_rpow (mul_nonneg (by linarith [div_pos hP.p_pos hP.beta_pos])
              (Real.rpow_nonneg hP.L_pos.le β)) hS_pos.le
    have hexp_A : Real.exp (-A) ≤ (W / cL β p L) * S ^ (-p / β) := by
      have hexp_eq : Real.exp (-A) = (W / cL β p L) * (L ^ β - Real.log W) ^ (-p / β) := by
        dsimp [A]
        rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (div_pos (cL_pos hP.L_pos) hW_Ioo.1),
          inv_div, hlog_exp, Real.rpow_def_of_pos hLβ_sub_pos]
        congr 2; ring
      rw [hexp_eq]
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hW_Ioo.1.le (cL_pos hP.L_pos).le)
      exact Real.rpow_le_rpow_of_nonpos hS_pos hLβ_sub_ge_S
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hP.p_pos.le) hP.beta_pos.le)
    have hprod : A ^ (γ / β) * Real.exp (-A) ≤ C₁ * W / S ^ ((p - γ) / β) := by
      have hm := mul_le_mul hA_rpow hexp_A (Real.exp_nonneg _)
        (mul_nonneg (Real.rpow_nonneg (mul_nonneg (by linarith [div_pos hP.p_pos hP.beta_pos])
          (Real.rpow_nonneg hP.L_pos.le β)) _) (Real.rpow_nonneg hS_pos.le _))
      have hS_comb : S ^ (γ / β) * S ^ (-p / β) = (S ^ ((p - γ) / β))⁻¹ := by
        rw [← Real.rpow_add hS_pos, ← Real.rpow_neg hS_pos.le]; congr 1; ring
      calc A ^ (γ / β) * Real.exp (-A)
          ≤ ((1 + p / β) * L ^ β) ^ (γ / β) * S ^ (γ / β) * ((W / cL β p L) * S ^ (-p / β)) := hm
        _ = C₁ * W * (S ^ (γ / β) * S ^ (-p / β)) := by dsimp [C₁]; ring
        _ = C₁ * W / S ^ ((p - γ) / β) := by rw [hS_comb, ← div_eq_mul_inv]
    exact hstep1.trans (hprod.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hW_Ioo.1.le)
      (Real.rpow_nonneg hS_pos.le _)))
  · have hstep1 := hanti (le_max_right _ _) (le_trans (le_max_right _ _) hdiff_ge_M) hdiff_ge_M
    have hA_lt : A < M ^ β := by
      have h := Real.rpow_lt_rpow (Real.rpow_nonneg hA_pos.le _) hy0M hP.beta_pos
      rwa [← Real.rpow_mul hA_pos.le, one_div_mul_cancel hP.beta_pos.ne', Real.rpow_one] at h
    have hS_le_max : S ≤ Smax := by
      have hlog_nn : 0 ≤ p / β * Real.log (L ^ β - Real.log W) :=
        mul_nonneg (div_pos hP.p_pos hP.beta_pos).le (Real.log_nonneg hLβ_sub_ge1)
      dsimp [A] at hA_lt; rw [hlog_cL, hlog_exp] at hA_lt
      dsimp [S, Smax]; linarith
    have hW_ge : Real.exp (1 - Smax) ≤ W := by
      rw [← Real.exp_log hW_Ioo.1, Real.exp_le_exp]; dsimp [S] at hS_le_max; linarith
    have hS_pow_le : S ^ ((p - γ) / β) ≤ max 1 (Smax ^ ((p - γ) / β)) := by
      rcases le_or_gt 0 ((p - γ) / β) with hnn | hneg
      · exact (Real.rpow_le_rpow hS_pos.le hS_le_max hnn).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos zero_lt_one hS_ge1 hneg.le).trans
          (by rw [Real.one_rpow]; exact le_max_left _ _)
    have hbase_le : M ^ γ * Real.exp (-M ^ β) ≤ C₂ * W / S ^ ((p - γ) / β) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hS_pos _)]
      calc M ^ γ * Real.exp (-M ^ β) * S ^ ((p - γ) / β)
          ≤ M ^ γ * Real.exp (-M ^ β) * max 1 (Smax ^ ((p - γ) / β)) :=
            mul_le_mul_of_nonneg_left hS_pow_le (mul_nonneg (Real.rpow_nonneg hM_pos.le _)
              (Real.exp_nonneg _))
        _ = C₂ * Real.exp (1 - Smax) := by dsimp [C₂]; field_simp [(Real.exp_pos _).ne']
        _ ≤ C₂ * W := mul_le_mul_of_nonneg_left hW_ge hC₂_pos.le
    exact hstep1.trans (hbase_le.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hW_Ioo.1.le)
      (Real.rpow_nonneg hS_pos.le _)))

end Papers.arxiv_2412_06505.AlgUpper

