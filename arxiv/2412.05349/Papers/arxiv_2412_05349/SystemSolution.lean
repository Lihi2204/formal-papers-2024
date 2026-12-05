module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilyasse Lamrani, Hanaa Zitane, Delfim F. M.
   Torres, "Controllability and observability of tempered fractional differential systems",
   arXiv:2412.05349, https://arxiv.org/abs/2412.05349, DOI:
   https://doi.org/10.1016/j.cnsns.2024.108501. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05349.DuhamelKernel

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Well-Posedness of Linear Tempered Fractional Differential Systems

Formalizes the analytical solution characterization (`\label{tfs1}`, `\label{existh}`) from
Section 3 (`\label{Sec:3}`) of Ilyasse Lamrani, Hanaa Zitane, and Delfim F. M. Torres,
*Controllability and observability of tempered fractional differential systems*
(`arXiv:2412.05349`): Laplace-domain solution equation (`\label{ygalm}`), Volterra integral
equation, Picard uniqueness, and classical Caputo tempered ODE existence for $C^1$ control inputs.

## Main declarations

- `Papers.«arxiv-2412.05349».IsTemperedLinearSolution`,
  `Papers.«arxiv-2412.05349».isTemperedLinearSolution_iff`: solution predicate with
  $y \in C^0([0, T]) \cap W^{1,1}_{\mathrm{loc}}(0, T)$ satisfying $y(0) = y_0$ and
  ${}^T D_0^{\alpha, \rho} y(t) = A y(t) + B u(t)$ on $(0, T]$.
- `Papers.«arxiv-2412.05349».bochnerLaplaceTransform_eq_of_temperedLinearODE`: Laplace-transform
  algebraic solution formula (`\label{ygalm}`).
- `Papers.«arxiv-2412.05349».temperedVariationOfConstants_integralEq`: Volterra integral equation
  satisfied by `temperedVariationOfConstants`.
- `Papers.«arxiv-2412.05349».eqOn_temperedVariationOfConstants_of_integralEq`,
  `Papers.«arxiv-2412.05349».eqOn_temperedVariationOfConstants_of_isTemperedLinearSolution`:
  Picard-iteration uniqueness on $[0, T]$.
- `Papers.«arxiv-2412.05349».isTemperedLinearSolution_temperedVariationOfConstants`: classical
  existence on $[0, T]$ (with ODE holding on $(0, T]$) for $u \in C^1([0, T], \mathbb{R}^m)$
  (`\label{existh}`).

## Source correspondence

* `Lamrani-Zitane-Torres-rv.tex` (`\label{Sec:3}`):
  - `\label{tfs1}`, `\label{ygalm}`, `\label{existh}`: `IsTemperedLinearSolution`,
    `bochnerLaplaceTransform_eq_of_temperedLinearODE`, `temperedVariationOfConstants_integralEq`,
    `eqOn_temperedVariationOfConstants_of_integralEq`,
    `eqOn_temperedVariationOfConstants_of_isTemperedLinearSolution`,
    `isTemperedLinearSolution_temperedVariationOfConstants`.
-/

public section

namespace Papers.arxiv_2412_05349

open Filter MeasureTheory Set
open scoped ContDiff Matrix Topology

section Helpers

private noncomputable def mvL {n m : Type*} [Fintype m] (M : Matrix n m ℝ) :
    (m → ℝ) →L[ℝ] (n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := (M *ᵥ ·), map_add' := Matrix.mulVec_add M, map_smul' := Matrix.mulVec_smul M }

private lemma cont_exp (c : ℝ) : Continuous (fun t : ℝ ↦ Real.exp (c * t)) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_id)

private lemma cont_mv {n m : Type*} [Fintype m] :
    Continuous (fun p : Matrix n m ℝ × (m → ℝ) ↦ p.1 *ᵥ p.2) :=
  continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦
    ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst)).mul
      ((continuous_apply j).comp continuous_snd)

private lemma cont_mmv {n m : Type*} [Fintype n] [Fintype m] (B : Matrix n m ℝ) :
    Continuous (fun p : Matrix n n ℝ × (m → ℝ) ↦ (p.1 * B) *ᵥ p.2) := by
  have h : (fun p : Matrix n n ℝ × (m → ℝ) ↦ (p.1 * B) *ᵥ p.2) = fun p ↦ p.1 *ᵥ (B *ᵥ p.2) :=
    funext fun p ↦ (Matrix.mulVec_mulVec p.2 p.1 B).symm
  rw [h]; exact cont_mv.comp (continuous_fst.prodMk ((mvL B).continuous.comp continuous_snd))

private lemma cont_exp_mlOne {n : Type*} [Fintype n] [DecidableEq n] {α ρ T : ℝ} (hα : 0 < α)
    (A : Matrix n n ℝ) (w : n → ℝ) :
    ContinuousOn
      (fun t ↦ Real.exp (-ρ * t) • (NormedAlgebra.mittagLefflerOne α (t ^ α • A) *ᵥ w))
      (Icc 0 T) := by
  simp only [NormedAlgebra.mittagLefflerOne_def]
  exact (cont_exp (-ρ)).continuousOn.smul (cont_mv.comp_continuousOn
    (((Matrix.continuousOn_mittagLeffler_rpow_smul hα 1 A).mono
      fun _ (h : _ ∈ Icc 0 T) ↦ h.1).prodMk continuousOn_const))

private lemma int_rpow_Ioo {γ t : ℝ} (hγ : -1 < γ) (ht : 0 ≤ t) :
    IntegrableOn (fun s : ℝ ↦ s ^ γ) (Ioo 0 t) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mp
    (intervalIntegral.intervalIntegrable_rpow' hγ)

private lemma int_sub_rpow_Ioo {γ t : ℝ} (hγ : -1 < γ) (ht : 0 ≤ t) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ γ) (Ioo 0 t) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mp (by simpa [sub_self] using
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) hγ).comp_sub_left t).symm)

private lemma int_beta_Ioo {a b u v : ℝ} (hu : -1 < u) (hv : -1 < v) (hab : a ≤ b) :
    IntegrableOn (fun s : ℝ ↦ (b - s) ^ u * (s - a) ^ v) (Ioo a b) :=
  ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp
    (TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow (p := a) (q := b) hv hu)).congr_fun
    (fun _ hs ↦ by
      dsimp only; rw [abs_of_pos (sub_pos.mpr hs.1), abs_of_neg (sub_neg.mpr hs.2), neg_sub,
        mul_comm]) measurableSet_Ioo

private lemma int_rl_rpow {μ γ t : ℝ} (hμ : 0 < μ) (hγ : -1 < γ) (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ (μ - 1) / Real.Gamma μ * s ^ γ) (Ioo 0 t) ∧
      (∫ s in Ioo 0 t, (t - s) ^ (μ - 1) / Real.Gamma μ * s ^ γ) =
        Real.Gamma (γ + 1) / Real.Gamma (μ + γ + 1) * t ^ (μ + γ) :=
  ⟨IntegrableOn.congr_fun
    ((int_beta_Ioo (by linarith : -1 < μ - 1) hγ ht.le).const_mul (Real.Gamma μ)⁻¹)
    (fun _ _ ↦ by rw [sub_zero, div_eq_mul_inv]; ring) measurableSet_Ioo, by
    simpa only [MeasureTheory.riemannLiouvilleIntegral_def, sub_zero, smul_eq_mul] using
      MeasureTheory.riemannLiouvilleIntegral_sub_rpow hμ hγ ht⟩

private lemma int_Ioo_sub_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 ≤ r) (f : ℝ → E) :
    (∫ τ in Ioo 0 r, f (r - τ)) = ∫ w in Ioo 0 r, f w := by
  have hc := intervalIntegral.integral_comp_sub_left f r (a := 0) (b := r)
  simp only [sub_self, sub_zero] at hc
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr, hc,
    intervalIntegral.integral_of_le hr, integral_Ioc_eq_integral_Ioo]

private lemma int_ind_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : Set ℝ} (hA : MeasurableSet A) (hAB : A ⊆ B) (f : ℝ → E) :
    (∫ x in B, A.indicator f x) = ∫ x in A, f x := by
  rw [integral_indicator hA, Measure.restrict_restrict_of_subset hAB]

private lemma ml_comm {n : Type*} [Fintype n] [DecidableEq n] {α β r : ℝ} (hα : 0 < α) (hr : 0 < r)
    (A : Matrix n n ℝ) :
    A * NormedAlgebra.mittagLeffler α β (r ^ α • A) =
      NormedAlgebra.mittagLeffler α β (r ^ α • A) * A := by
  have hc := (Matrix.commute_self_mittagLeffler hα β (r ^ α • A)).eq
  rw [smul_mul_assoc, mul_smul_comm] at hc
  simpa [smul_smul, (Real.rpow_pos_of_pos hr α).ne'] using congrArg ((r ^ α)⁻¹ • ·) hc

private lemma exp_cancel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (ρ r : ℝ) (x : E) :
    Real.exp (ρ * r) • (Real.exp (-ρ * r) • x) = x := by
  rw [smul_smul, ← Real.exp_add, show ρ * r + -ρ * r = 0 by ring, Real.exp_zero, one_smul]

private lemma int_Ioo_swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] {t : ℝ} {f : ℝ → ℝ → E}
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) ({p | p.2 < p.1} ∩ (Ioo 0 t ×ˢ Ioo 0 t)))
    {g : ℝ → ℝ → ℝ} (hbd : ∀ s ∈ Ioo 0 t, ∀ τ ∈ Ioo 0 s, ‖f s τ‖ ≤ g s τ)
    (hsl : ∀ τ ∈ Ioo 0 t, IntegrableOn (fun s ↦ g s τ) (Ioo τ t))
    (hout : IntegrableOn (fun τ ↦ ∫ s in Ioo τ t, g s τ) (Ioo 0 t)) :
    (∫ s in Ioo 0 t, ∫ τ in Ioo 0 s, f s τ) = ∫ τ in Ioo 0 t, ∫ s in Ioo τ t, f s τ := by
  let μ₀ : Measure ℝ := volume.restrict (Ioo 0 t)
  let T : Set (ℝ × ℝ) := {p | p.2 < p.1} ∩ (Ioo 0 t ×ˢ Ioo 0 t)
  have hT : MeasurableSet T :=
    ((isOpen_lt continuous_snd continuous_fst).inter (isOpen_Ioo.prod isOpen_Ioo)).measurableSet
  let K : ℝ × ℝ → E := T.indicator fun p ↦ f p.1 p.2
  have hKm : AEStronglyMeasurable K (μ₀.prod μ₀) :=
    (aestronglyMeasurable_indicator_iff hT).mpr (hf.aestronglyMeasurable hT)
  have hcol : ∀ τ ∈ Ioo 0 t, ∀ s ∈ Ioo 0 t, K (s, τ) = (Ioo τ t).indicator (fun s ↦ f s τ) s :=
    fun τ hτ s hs ↦ by by_cases h : τ < s <;> simp [K, T, h, hs, hτ, hs.2]
  have hrow : ∀ s ∈ Ioo 0 t, ∀ τ ∈ Ioo 0 t, K (s, τ) = (Ioo 0 s).indicator (fun τ ↦ f s τ) τ :=
    fun s hs τ hτ ↦ by by_cases h : τ < s <;> simp [K, T, h, hs, hτ, hτ.1]
  have hfsl : ∀ τ ∈ Ioo 0 t, IntegrableOn (fun s ↦ f s τ) (Ioo τ t) := fun τ hτ ↦
    (hsl τ hτ).mono' ((hf.comp (continuousOn_id.prodMk continuousOn_const) fun s (hs : s ∈ Ioo τ t)
      ↦ ⟨hs.1, ⟨hτ.1.trans hs.1, hs.2⟩, hτ⟩).aestronglyMeasurable measurableSet_Ioo)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          exact hbd s ⟨hτ.1.trans hs.1, hs.2⟩ τ ⟨hτ.1, hs.1⟩)
  have hKi : Integrable K (μ₀.prod μ₀) := by
    rw [integrable_prod_iff' hKm]; refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      have hi : Integrable ((Ioo τ t).indicator fun s ↦ f s τ) μ₀ := by
        rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
          Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hτ.1.le)]; exact hfsl τ hτ
      exact hi.congr (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
                         exact (hcol τ hτ s hs).symm)
    · refine hout.mono' hKm.prod_swap.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
        setIntegral_congr_fun measurableSet_Ioo (fun s hs ↦ by
          rw [hcol τ hτ s hs, norm_indicator_eq_indicator_norm]),
        int_ind_sub measurableSet_Ioo (Ioo_subset_Ioo_left hτ.1.le)]
      exact setIntegral_mono_on (hfsl τ hτ).norm (hsl τ hτ) measurableSet_Ioo
        fun s hs ↦ hbd s ⟨hτ.1.trans hs.1, hs.2⟩ τ ⟨hτ.1, hs.1⟩
  have hl : (∫ s in Ioo 0 t, ∫ τ in Ioo 0 s, f s τ) = ∫ s, ∫ τ, K (s, τ) ∂μ₀ ∂μ₀ :=
    setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      rw [setIntegral_congr_fun measurableSet_Ioo (hrow s hs),
        int_ind_sub measurableSet_Ioo (Ioo_subset_Ioo_right hs.2.le)]
  have hr : (∫ τ, ∫ s, K (s, τ) ∂μ₀ ∂μ₀) = ∫ τ in Ioo 0 t, ∫ s in Ioo τ t, f s τ :=
    setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by
      rw [setIntegral_congr_fun measurableSet_Ioo (hcol τ hτ),
        int_ind_sub measurableSet_Ioo (Ioo_subset_Ioo_left hτ.1.le)]
  rw [hl, integral_integral_swap (f := fun s τ ↦ K (s, τ)) hKi, hr]

section L2Helpers
open scoped Matrix.Norms.L2Operator

private lemma norm_mv_le {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) (v : n → ℝ) :
    ‖M *ᵥ v‖ ≤ (Fintype.card n : ℝ) * ‖M‖ * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro i
  calc |∑ j : n, M i j * v j| ≤ ∑ j : n, |M i j| * |v j| := by
        simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun j ↦ M i j * v j) Finset.univ
    _ ≤ ∑ _j : n, ‖M‖ * ‖v‖ := Finset.sum_le_sum fun j _ ↦ mul_le_mul
        (Matrix.norm_apply_le_l2_opNorm M i j) (norm_le_pi_norm v j) (abs_nonneg _) (norm_nonneg M)
    _ = (Fintype.card n : ℝ) * ‖M‖ * ‖v‖ := by simp [mul_assoc]

end L2Helpers
end Helpers

section SystemWellPosedness

section SolutionPredicate
variable {n m : Type*} [Fintype n] [Fintype m]

/-- Solution predicate for the linear Caputo tempered fractional system: $y \in C^0([0, T])$ with
$y' \in L^1(0, T)$, $y(0) = y_0$, and ${}^T D_0^{\alpha, \rho} y(t) = A y(t) + B u(t)$
on $(0, T]$. -/
def IsTemperedLinearSolution (α ρ : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (y₀ : n → ℝ) (u : ℝ → m → ℝ) (T : ℝ) (y : ℝ → n → ℝ) : Prop :=
  ContinuousOn y (Icc 0 T) ∧ (∀ t ∈ Ioo 0 T, DifferentiableAt ℝ y t) ∧
    IntegrableOn (deriv y) (Ioo 0 T) ∧ y 0 = y₀ ∧
    ∀ t ∈ Ioc 0 T, caputoTemperedDeriv α ρ 0 y t = A *ᵥ y t + B *ᵥ u t

/-- Unfolding equivalence for `IsTemperedLinearSolution`. -/
@[simp, grind =] theorem isTemperedLinearSolution_iff (α ρ : ℝ) (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (y₀ : n → ℝ) (u : ℝ → m → ℝ) (T : ℝ) (y : ℝ → n → ℝ) :
    IsTemperedLinearSolution α ρ A B y₀ u T y ↔
      ContinuousOn y (Icc 0 T) ∧ (∀ t ∈ Ioo 0 T, DifferentiableAt ℝ y t) ∧
        IntegrableOn (deriv y) (Ioo 0 T) ∧ y 0 = y₀ ∧
        ∀ t ∈ Ioc 0 T, caputoTemperedDeriv α ρ 0 y t = A *ᵥ y t + B *ᵥ u t := by rfl

end SolutionPredicate

private lemma laplace_mv {n p : Type*} [Fintype n] [Fintype p] {s : ℝ} (M : Matrix n p ℝ)
    {w : ℝ → p → ℝ} (hw : IntegrableOn (fun t ↦ Real.exp (-s * t) • w t) (Ioi 0)) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) • (M *ᵥ w t)) (Ioi 0) ∧
      bochnerLaplaceTransform (fun t ↦ M *ᵥ w t) s = M *ᵥ bochnerLaplaceTransform w s := by
  refine ⟨IntegrableOn.congr_fun ((mvL M).integrable_comp hw)
    (fun _ _ ↦ Matrix.mulVec_smul M _ _) measurableSet_Ioi, ?_⟩
  have hc : (∫ t in Ioi (0 : ℝ), M *ᵥ (Real.exp (-s * t) • w t)) =
      M *ᵥ ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) • w t := (mvL M).integral_comp_comm hw
  rw [bochnerLaplaceTransform_def, bochnerLaplaceTransform_def, ← hc]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ (Matrix.mulVec_smul M _ _).symm

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- **Global Laplace-transform characterization of linear tempered fractional ODE solutions**. -/
theorem bochnerLaplaceTransform_eq_of_temperedLinearODE {α ρ s : ℝ} (hα1 : α < 1)
    (hsρ : 0 < s + ρ) {A : Matrix n n ℝ} {B : Matrix n m ℝ} {u : ℝ → m → ℝ} {y : ℝ → n → ℝ}
    (hy_diff : ∀ t > 0, DifferentiableAt ℝ y t) (hy_tend : Tendsto y (𝓝[>] 0) (𝓝 (y 0)))
    (hy_int : IntegrableOn (fun t ↦ Real.exp (-s * t) • y t) (Ioi 0))
    (hy'_int : IntegrableOn (fun t ↦ Real.exp (-s * t) • deriv y t) (Ioi 0))
    (hu_int : IntegrableOn (fun t ↦ Real.exp (-s * t) • u t) (Ioi 0))
    (hode : ∀ t > 0, caputoTemperedDeriv α ρ 0 y t = A *ᵥ y t + B *ᵥ u t)
    (hdet : ((s + ρ) ^ α • (1 : Matrix n n ℝ) - A).det ≠ 0) :
    bochnerLaplaceTransform y s =
      (s + ρ) ^ (α - 1) • (((s + ρ) ^ α • (1 : Matrix n n ℝ) - A)⁻¹ *ᵥ y 0) +
        ((s + ρ) ^ α • (1 : Matrix n n ℝ) - A)⁻¹ *ᵥ (B *ᵥ bochnerLaplaceTransform u s) := by
  have hcongr := (bochnerLaplaceTransform_caputoTemperedDeriv hα1 hsρ hy_diff hy_tend hy_int
    hy'_int).symm.trans (bochnerLaplaceTransform_congr fun t ht ↦ hode t ht)
  obtain ⟨hAy_i, hAy_v⟩ := laplace_mv A hy_int; obtain ⟨hBu_i, hBu_v⟩ := laplace_mv B hu_int
  rw [show (fun t ↦ A *ᵥ y t + B *ᵥ u t) = (fun t ↦ A *ᵥ y t) + fun t ↦ B *ᵥ u t from rfl,
    bochnerLaplaceTransform_add hAy_i hBu_i, hAy_v, hBu_v] at hcongr
  have hlin : ((s + ρ) ^ α • (1 : Matrix n n ℝ) - A) *ᵥ bochnerLaplaceTransform y s =
      (s + ρ) ^ (α - 1) • y 0 + B *ᵥ bochnerLaplaceTransform u s := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add]
    rw [sub_eq_iff_eq_add] at hcongr; rw [hcongr]; abel
  simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul] using
    congrArg (((s + ρ) ^ α • (1 : Matrix n n ℝ) - A)⁻¹ *ᵥ ·) hlin

private lemma ti_A_duhamel {α ρ t : ℝ} (hα : 0 < α) (ht : 0 < t)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {g : ℝ → m → ℝ} (hg : ContinuousOn g (Icc 0 t)) :
    temperedIntegral α ρ 0 (fun s ↦ A *ᵥ temperedDuhamelConvolution α ρ A B g s) t =
      ∫ τ in Ioo 0 t, (Real.exp (-ρ * (t - τ)) * (t - τ) ^ (α + α - 1)) •
        ((A * NormedAlgebra.mittagLeffler α (α + α) ((t - τ) ^ α • A) * B) *ᵥ g τ) := by
  open scoped Matrix.Norms.L2Operator in
  let f : ℝ → ℝ → (n → ℝ) := fun s τ ↦
    (((t - s) ^ (α - 1) / Real.Gamma α) * Real.exp (-ρ * (t - s))) •
      (A *ᵥ ((temperedDuhamelKernel α ρ A (s - τ) * B) *ᵥ g τ))
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hMg_nn : 0 ≤ Mg := (norm_nonneg (g 0)).trans (hMg 0 ⟨le_rfl, ht.le⟩)
  obtain ⟨C, hC_nn, hC⟩ :=
    exists_norm_temperedDuhamelKernel_mul_mulVec_le (ρ := ρ) hα ht.le A B
  let C₀ : ℝ := Real.exp (|ρ| * t) * ((Fintype.card n : ℝ) * ‖A‖ * (C * Mg))
  have hGα := Real.Gamma_pos_of_pos hα
  let D := {p : ℝ × ℝ | p.2 < p.1} ∩ (Ioo 0 t ×ˢ Ioo 0 t)
  have hf_c : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) D :=
    (((ContinuousOn.rpow_const (continuousOn_const.sub continuous_fst.continuousOn)
      fun _ (hp : _ ∈ D) ↦ Or.inl (sub_pos.mpr hp.2.1.2).ne').div_const _).mul
      ((cont_exp (-ρ)).comp (continuous_const.sub continuous_fst)).continuousOn).smul
      ((mvL A).continuous.comp_continuousOn ((cont_mmv B).comp_continuousOn
        (f := fun p : ℝ × ℝ ↦ (temperedDuhamelKernel α ρ A (p.1 - p.2), g p.2))
        (((continuousOn_temperedDuhamelKernel hα ρ A).comp
          (continuous_fst.continuousOn.sub continuous_snd.continuousOn)
          fun _ (hp : _ ∈ D) ↦ sub_pos.mpr hp.1).prodMk
          (hg.comp continuous_snd.continuousOn fun _ hp ↦ Ioo_subset_Icc_self hp.2.2))))
  have hg_bd : ∀ s ∈ Ioo 0 t, ∀ τ ∈ Ioo 0 s,
      ‖f s τ‖ ≤ C₀ * (((t - s) ^ (α - 1) / Real.Gamma α) * (s - τ) ^ (α - 1)) := fun s hs τ hτ ↦ by
    have hts : 0 < t - s := sub_pos.mpr hs.2; have hst : 0 < s - τ := sub_pos.mpr hτ.2
    have hexp : Real.exp (-ρ * (t - s)) ≤ Real.exp (|ρ| * t) := Real.exp_le_exp.mpr
      ((mul_le_mul_of_nonneg_right (neg_le_abs ρ) hts.le).trans
        (mul_le_mul_of_nonneg_left (by linarith [hs.1]) (abs_nonneg ρ)))
    have hmv : ‖A *ᵥ ((temperedDuhamelKernel α ρ A (s - τ) * B) *ᵥ g τ)‖ ≤
        (Fintype.card n : ℝ) * ‖A‖ * (C * (s - τ) ^ (α - 1) * Mg) :=
      (norm_mv_le _ _).trans (mul_le_mul_of_nonneg_left
        ((hC (s - τ) ⟨hst, by linarith [hτ.1, hs.2]⟩ (g τ)).trans (mul_le_mul_of_nonneg_left
          (hMg τ ⟨hτ.1.le, (hτ.2.trans hs.2).le⟩) (mul_nonneg hC_nn (Real.rpow_nonneg hst.le _))))
        (by positivity))
    dsimp only [f]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc ((t - s) ^ (α - 1) / Real.Gamma α * Real.exp (-ρ * (t - s))) * ‖_‖
        ≤ ((t - s) ^ (α - 1) / Real.Gamma α * Real.exp (|ρ| * t)) *
            ((Fintype.card n : ℝ) * ‖A‖ * (C * (s - τ) ^ (α - 1) * Mg)) := by
          have : 0 ≤ (t - s) ^ (α - 1) / Real.Gamma α := by positivity
          gcongr
      _ = C₀ * (((t - s) ^ (α - 1) / Real.Gamma α) * (s - τ) ^ (α - 1)) := by dsimp [C₀]; ring
  have hk_in : ∀ τ ∈ Ioo 0 t, IntegrableOn
      (fun s ↦ C₀ * (((t - s) ^ (α - 1) / Real.Gamma α) * (s - τ) ^ (α - 1))) (Ioo τ t) :=
    fun τ hτ ↦ IntegrableOn.congr_fun ((int_beta_Ioo (by linarith : -1 < α - 1)
      (by linarith : -1 < α - 1) hτ.2.le).const_mul (C₀ * (Real.Gamma α)⁻¹))
      (fun _ _ ↦ by rw [div_eq_mul_inv]; ring) measurableSet_Ioo
  have hk_out : IntegrableOn (fun τ ↦ ∫ s in Ioo τ t,
      C₀ * (((t - s) ^ (α - 1) / Real.Gamma α) * (s - τ) ^ (α - 1))) (Ioo 0 t) :=
    IntegrableOn.congr_fun ((int_sub_rpow_Ioo (by linarith : -1 < α + α - 1) ht.le).const_mul
      (C₀ * (Real.Gamma α / Real.Gamma (α + α)))) (fun τ hτ ↦ by
        have hrl := MeasureTheory.riemannLiouvilleIntegral_sub_rpow hα (by linarith : -1 < α - 1)
          hτ.2
        rw [MeasureTheory.riemannLiouvilleIntegral_def] at hrl; simp only [smul_eq_mul] at hrl
        rw [integral_const_mul, hrl, show (α - 1) + 1 = α by ring,
          show α + (α - 1) + 1 = α + α by ring, show α + (α - 1) = α + α - 1 by ring]; ring)
      measurableSet_Ioo
  have hlhs : temperedIntegral α ρ 0 (fun s ↦ A *ᵥ temperedDuhamelConvolution α ρ A B g s) t =
      ∫ s in Ioo 0 t, ∫ τ in Ioo 0 s, f s τ := by
    rw [temperedIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hc := (mvL A).integral_comp_comm
      (integrableOn_temperedDuhamelKernel_mulVec_of_continuousOn (ρ := ρ) hα A B hs.1.le
        (hg.mono (Icc_subset_Icc_right hs.2.le)))
    rw [← temperedDuhamelConvolution_def] at hc
    change (∫ τ in Ioo 0 s, A *ᵥ ((temperedDuhamelKernel α ρ A (s - τ) * B) *ᵥ g τ)) =
      A *ᵥ temperedDuhamelConvolution α ρ A B g s at hc
    rw [← hc, ← integral_smul, ← integral_smul, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
    dsimp only [f]; rw [smul_smul, smul_smul]; congr 1
    have hexp : Real.exp (-ρ * t) * Real.exp (ρ * s) = Real.exp (-ρ * (t - s)) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination (t - s) ^ (α - 1) / Real.Gamma α * hexp
  have hrhs : (∫ τ in Ioo 0 t, ∫ s in Ioo τ t, f s τ) =
      ∫ τ in Ioo 0 t, (Real.exp (-ρ * (t - τ)) * (t - τ) ^ (α + α - 1)) •
        ((A * NormedAlgebra.mittagLeffler α (α + α) ((t - τ) ^ α • A) * B) *ᵥ g τ) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    have hsh := MeasureTheory.riemannLiouvilleIntegral_comp_sub_right α 0 τ
      (fun w ↦ w ^ (α - 1) •
        (NormedAlgebra.mittagLeffler α α (w ^ α • A) *ᵥ (A *ᵥ (B *ᵥ g τ)))) (t - τ)
    rw [zero_add, sub_add_cancel] at hsh
    have hrew : (∫ s in Ioo τ t, f s τ) = Real.exp (-ρ * (t - τ)) •
        MeasureTheory.riemannLiouvilleIntegral α τ (fun s ↦ (s - τ) ^ (α - 1) •
          (NormedAlgebra.mittagLeffler α α ((s - τ) ^ α • A) *ᵥ (A *ᵥ (B *ᵥ g τ)))) t := by
      rw [MeasureTheory.riemannLiouvilleIntegral_def, ← integral_smul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      dsimp only [f]; rw [temperedDuhamelKernel_def, Matrix.smul_mul, Matrix.smul_mulVec,
        Matrix.mulVec_smul, smul_smul, smul_smul, smul_smul]; congr 1
      · have hexp : Real.exp (-ρ * (t - s)) * Real.exp (-ρ * (s - τ)) =
            Real.exp (-ρ * (t - τ)) := by rw [← Real.exp_add]; congr 1; ring
        linear_combination (t - s) ^ (α - 1) / Real.Gamma α * (s - τ) ^ (α - 1) * hexp
      · rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ml_comm hα (sub_pos.mpr hs.1) A,
          Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [hrew, hsh,
      riemannLiouvilleIntegral_rpow_smul_mittagLeffler_mulVec hα hα hα (sub_pos.mpr hτ.2) A
        (A *ᵥ (B *ᵥ g τ)),
      smul_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ← ml_comm hα (sub_pos.mpr hτ.2) A, Matrix.mul_assoc]
  rw [hlhs, int_Ioo_swap hf_c hg_bd hk_in hk_out, hrhs]

/-- **Volterra integral equation for `temperedVariationOfConstants`**. -/
theorem temperedVariationOfConstants_integralEq {α ρ T : ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (y₀ : n → ℝ) {u : ℝ → m → ℝ}
    (hu : ContinuousOn u (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    temperedVariationOfConstants α ρ A B y₀ u t = Real.exp (-ρ * t) • y₀ +
      temperedIntegral α ρ 0
        (fun s ↦ A *ᵥ temperedVariationOfConstants α ρ A B y₀ u s + B *ᵥ u s) t := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp [hα.ne']
  · let yhom : ℝ → n → ℝ :=
      fun s ↦ Real.exp (-ρ * s) • (NormedAlgebra.mittagLefflerOne α (s ^ α • A) *ᵥ y₀)
    have h1i : TemperedIntegrable α ρ 0 (fun s ↦ A *ᵥ yhom s) t :=
      ContinuousOn.temperedIntegrable (ρ := ρ) hα
        ((mvL A).continuous.comp_continuousOn (cont_exp_mlOne (ρ := ρ) hα A y₀))
    have h2i : TemperedIntegrable α ρ 0 (fun s ↦ A *ᵥ temperedDuhamelConvolution α ρ A B u s) t :=
      ContinuousOn.temperedIntegrable (ρ := ρ) hα ((mvL A).continuous.comp_continuousOn
        ((continuousOn_temperedDuhamelConvolution (ρ := ρ) hα A B hT hu).mono
          (Icc_subset_Icc_right ht.2)))
    have h3i : TemperedIntegrable α ρ 0 (fun s ↦ B *ᵥ u s) t :=
      ContinuousOn.temperedIntegrable (ρ := ρ) hα
        ((mvL B).continuous.comp_continuousOn (hu.mono (Icc_subset_Icc_right ht.2)))
    have hhom : Real.exp (-ρ * t) • y₀ + temperedIntegral α ρ 0 (fun s ↦ A *ᵥ yhom s) t =
        yhom t := by
      have hc : MeasureTheory.riemannLiouvilleIntegral α 0
            (fun r ↦ Real.exp (ρ * r) • (A *ᵥ yhom r)) t =
          MeasureTheory.riemannLiouvilleIntegral α 0
            (fun r ↦ r ^ ((1 : ℝ) - 1) •
              (NormedAlgebra.mittagLeffler α 1 (r ^ α • A) *ᵥ (A *ᵥ y₀))) t :=
        MeasureTheory.riemannLiouvilleIntegral_congr fun r hr ↦ by
          dsimp only [yhom]; rw [Matrix.mulVec_smul, exp_cancel, sub_self, Real.rpow_zero, one_smul,
            NormedAlgebra.mittagLefflerOne_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
            ml_comm hα hr.1 A]
      rw [temperedIntegral_def, hc,
        riemannLiouvilleIntegral_rpow_smul_mittagLeffler_mulVec hα hα zero_lt_one ht0 A (A *ᵥ y₀),
        show α + 1 - 1 = α by ring, Matrix.mulVec_mulVec, ← ml_comm hα ht0 A, ← Matrix.smul_mulVec,
        ← Matrix.smul_mul, Matrix.mul_mittagLeffler_add_left hα 1 (t ^ α • A), Real.Gamma_one,
        inv_one, one_smul, Matrix.sub_mulVec, Matrix.one_mulVec, smul_sub,
        ← NormedAlgebra.mittagLefflerOne_def]; abel
    have hconv : temperedIntegral α ρ 0 (fun s ↦ A *ᵥ temperedDuhamelConvolution α ρ A B u s) t =
        temperedDuhamelConvolution α ρ A B u t - temperedIntegral α ρ 0 (fun s ↦ B *ᵥ u s) t := by
      have hint1 := integrableOn_temperedDuhamelKernel_mulVec_of_continuousOn (ρ := ρ) hα A B ht0.le
        (hu.mono (Icc_subset_Icc_right ht.2))
      have hint2 : IntegrableOn (fun τ ↦ ((Real.Gamma α)⁻¹ * (Real.exp (-ρ * (t - τ)) *
          (t - τ) ^ (α - 1))) • (B *ᵥ u τ)) (Ioo 0 t) := by
        rw [temperedIntegrable_iff, MeasureTheory.riemannLiouvilleIntegrable_iff] at h3i
        refine IntegrableOn.congr_fun (h3i.smul (Real.exp (-ρ * t))) (fun τ _ ↦ ?_)
          measurableSet_Ioo
        dsimp only [Pi.smul_apply]; rw [smul_smul, smul_smul]; congr 1
        have hexp : Real.exp (-ρ * t) * Real.exp (ρ * τ) = Real.exp (-ρ * (t - τ)) := by
          rw [← Real.exp_add]; congr 1; ring
        linear_combination (t - τ) ^ (α - 1) * (Real.Gamma α)⁻¹ * hexp
      rw [ti_A_duhamel hα ht0 A B (hu.mono (Icc_subset_Icc_right ht.2)),
        temperedDuhamelConvolution_def, temperedIntegral_eq_integral, ← integral_smul,
        setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ smul_smul _ _ _,
        ← integral_sub hint1 hint2]
      refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
      have hsh := Matrix.mul_mittagLeffler_add_left hα α ((t - τ) ^ α • A)
      rw [Matrix.smul_mul] at hsh
      rw [temperedDuhamelKernel_def, show α + α - 1 = (α - 1) + α by ring,
        Real.rpow_add (sub_pos.mpr hτ.2), ← mul_assoc (Real.exp (-ρ * (t - τ))), mul_smul,
        ← Matrix.smul_mulVec, ← Matrix.smul_mul, hsh, Matrix.sub_mul, Matrix.smul_mul,
        Matrix.one_mul, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mul,
        Matrix.smul_mulVec, smul_sub, smul_smul]; congr 1; rw [mul_comm (Real.Gamma α)⁻¹]
    rw [show (fun s ↦ A *ᵥ temperedVariationOfConstants α ρ A B y₀ u s + B *ᵥ u s) =
        ((fun s ↦ A *ᵥ yhom s) + fun s ↦ A *ᵥ temperedDuhamelConvolution α ρ A B u s) +
          fun s ↦ B *ᵥ u s from funext fun s ↦ by
            simp [yhom, temperedVariationOfConstants_def, Matrix.mulVec_add],
      temperedIntegral_add (h1i.add h2i) h3i, temperedIntegral_add h1i h2i, hconv,
      temperedVariationOfConstants_def]
    change yhom t + temperedDuhamelConvolution α ρ A B u t = _; rw [← hhom]; abel

/-- **Uniqueness of Volterra integral solutions**. -/
theorem eqOn_temperedVariationOfConstants_of_integralEq {α ρ T : ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (y₀ : n → ℝ) {u : ℝ → m → ℝ} {y : ℝ → n → ℝ}
    (hu : ContinuousOn u (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T))
    (hvol : ∀ t ∈ Icc 0 T, y t = Real.exp (-ρ * t) • y₀ +
      temperedIntegral α ρ 0 (fun s ↦ A *ᵥ y s + B *ᵥ u s) t) :
    EqOn y (temperedVariationOfConstants α ρ A B y₀ u) (Icc 0 T) := by
  open scoped Matrix.Norms.L2Operator in
  let v : ℝ → n → ℝ :=
    fun t ↦ Real.exp (ρ * t) • (y t - temperedVariationOfConstants α ρ A B y₀ u t)
  have hy_voc := continuousOn_temperedVariationOfConstants (ρ := ρ) hα A B y₀ hT hu
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((cont_exp ρ).continuousOn.smul (hy.sub hy_voc))
  have hv_eq : ∀ t ∈ Icc 0 T,
      v t = MeasureTheory.riemannLiouvilleIntegral α 0 (fun s ↦ A *ᵥ v s) t := fun t ht ↦ by
    have hti : ∀ w : ℝ → n → ℝ, ContinuousOn w (Icc 0 T) →
        TemperedIntegrable α ρ 0 (fun s ↦ A *ᵥ w s + B *ᵥ u s) t := fun w hw ↦
      ContinuousOn.temperedIntegrable (ρ := ρ) hα
        (((mvL A).continuous.comp_continuousOn (hw.mono (Icc_subset_Icc_right ht.2))).add
          ((mvL B).continuous.comp_continuousOn (hu.mono (Icc_subset_Icc_right ht.2))))
    have hdiff : y t - temperedVariationOfConstants α ρ A B y₀ u t =
        temperedIntegral α ρ 0
          (fun s ↦ A *ᵥ (y s - temperedVariationOfConstants α ρ A B y₀ u s)) t := by
      rw [hvol t ht, temperedVariationOfConstants_integralEq (ρ := ρ) hα hT A B y₀ hu ht,
        add_sub_add_left_eq_sub, ← temperedIntegral_sub (hti y hy) (hti _ hy_voc)]
      exact temperedIntegral_congr fun s _ ↦ by
        simp only [Pi.sub_apply, add_sub_add_right_eq_sub, Matrix.mulVec_sub]
    rw [show v t = Real.exp (ρ * t) • (y t - temperedVariationOfConstants α ρ A B y₀ u t) from rfl,
      hdiff, temperedIntegral_def, exp_cancel]
    exact MeasureTheory.riemannLiouvilleIntegral_congr fun s _ ↦ (Matrix.mulVec_smul A _ _).symm
  let C : ℝ := (Fintype.card n : ℝ) * ‖A‖
  have hiter : ∀ k : ℕ, ∀ t ∈ Icc 0 T, ‖v t‖ ≤ M * (C * t ^ α) ^ k / Real.Gamma (α * k + 1) := by
    intro k; induction k with
    | zero => intro t ht; simpa using hM t ht
    | succ k ih =>
      intro t ht; rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · rw [hv_eq 0 ht, MeasureTheory.riemannLiouvilleIntegral_same, norm_zero]
        have hM_nn : 0 ≤ M := (norm_nonneg (v 0)).trans (hM 0 ⟨le_rfl, hT⟩)
        have := Real.Gamma_pos_of_pos (by positivity : 0 < α * ((k + 1 : ℕ) : ℝ) + 1); positivity
      · have hGα := Real.Gamma_pos_of_pos hα
        have hGk : 0 < Real.Gamma (α * (k : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
        obtain ⟨hker, hval⟩ := int_rl_rpow hα
          (by linarith [mul_nonneg hα.le (Nat.cast_nonneg (α := ℝ) k)] : -1 < α * k) ht0
        rw [hv_eq t ht, MeasureTheory.riemannLiouvilleIntegral_def]
        refine (norm_integral_le_of_norm_le
          (hker.const_mul (M * C ^ (k + 1) / Real.Gamma (α * k + 1))) ?_).trans_eq ?_
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hts : 0 < t - s := sub_pos.mpr hs.2
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hts.le _) hGα.le)]
          have hAv := (norm_mv_le A (v s)).trans
            (mul_le_mul_of_nonneg_left (ih s ⟨hs.1.le, hs.2.le.trans ht.2⟩) (by positivity))
          calc ((t - s) ^ (α - 1) / Real.Gamma α) * ‖A *ᵥ v s‖
              ≤ ((t - s) ^ (α - 1) / Real.Gamma α) *
                  (C * (M * (C * s ^ α) ^ k / Real.Gamma (α * k + 1))) := by gcongr
            _ = (M * C ^ (k + 1) / Real.Gamma (α * k + 1)) *
                  (((t - s) ^ (α - 1) / Real.Gamma α) * s ^ (α * k)) := by
                rw [mul_pow, ← Real.rpow_natCast (s ^ α), ← Real.rpow_mul hs.1.le]; ring
        · rw [integral_const_mul, hval, mul_pow C (t ^ α), ← Real.rpow_natCast (t ^ α),
            ← Real.rpow_mul ht0.le, show α + α * (k : ℝ) + 1 = α * ((k + 1 : ℕ) : ℝ) + 1 by
              push_cast; ring, show α + α * (k : ℝ) = α * ((k + 1 : ℕ) : ℝ) by push_cast; ring]
          field_simp [hGk.ne']
  intro t ht
  have hlim :=
    ((Real.hasSum_mittagLeffler hα 1 (C * t ^ α)).summable.tendsto_atTop_zero).const_mul M
  rw [mul_zero] at hlim
  have hvt : v t = 0 := norm_le_zero_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    (Eventually.of_forall fun k ↦ by simpa [mul_div_assoc] using hiter k t ht))
  exact sub_eq_zero.mp (by
    simpa [v, smul_smul, ← Real.exp_add, show -ρ * t + ρ * t = 0 by ring] using
      congrArg (Real.exp (-ρ * t) • ·) hvt)

/-- **Uniqueness of `IsTemperedLinearSolution`**. -/
theorem eqOn_temperedVariationOfConstants_of_isTemperedLinearSolution {α ρ T : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (y₀ : n → ℝ) {u : ℝ → m → ℝ} {y : ℝ → n → ℝ}
    (hu : ContinuousOn u (Icc 0 T)) (hy : IsTemperedLinearSolution α ρ A B y₀ u T y) :
    EqOn y (temperedVariationOfConstants α ρ A B y₀ u) (Icc 0 T) := by
  refine eqOn_temperedVariationOfConstants_of_integralEq hα0 hT A B y₀ hu hy.1 fun t ht ↦ ?_
  have hcv := temperedIntegral_caputoTemperedDeriv_of_integrableOn (ρ := ρ) hα0 hα1 hy.1 hy.2.1
    hy.2.2.1 ht
  rw [sub_zero, hy.2.2.2.1, eq_sub_iff_add_eq] at hcv
  rw [← hcv, add_comm,
    temperedIntegral_congr fun s hs ↦ hy.2.2.2.2 s ⟨hs.1, hs.2.le.trans ht.2⟩]

private lemma ti_one_sub_ker {α ρ t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t)
    (A : Matrix n n ℝ) (w : n → ℝ) :
    TemperedIntegrable (1 - α) ρ 0 (fun s ↦ temperedDuhamelKernel α ρ A s *ᵥ w) t ∧
      temperedIntegral (1 - α) ρ 0 (fun s ↦ temperedDuhamelKernel α ρ A s *ᵥ w) t =
        Real.exp (-ρ * t) • (NormedAlgebra.mittagLefflerOne α (t ^ α • A) *ᵥ w) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hml_c :
      ContinuousOn (fun s ↦ NormedAlgebra.mittagLeffler α α (s ^ α • A) *ᵥ w) (Icc 0 t) :=
    (cont_mv.comp (continuous_id.prodMk continuous_const)).comp_continuousOn
      ((Matrix.continuousOn_mittagLeffler_rpow_smul hα0 α A).mono fun _ h ↦ h.1)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hml_c
  refine ⟨?_, ?_⟩
  · rw [temperedIntegrable_iff, MeasureTheory.riemannLiouvilleIntegrable_iff]
    have hcont : ContinuousOn (fun s ↦ ((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) •
        (Real.exp (ρ * s) • (temperedDuhamelKernel α ρ A s *ᵥ w))) (Ioo 0 t) :=
      (((ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        fun _ (hs : _ ∈ Ioo 0 t) ↦ Or.inl (sub_pos.mpr hs.2).ne').div_const _).smul
        ((cont_exp ρ).continuousOn.smul ((cont_mv.comp (continuous_id.prodMk
          continuous_const)).comp_continuousOn
            ((continuousOn_temperedDuhamelKernel hα0 ρ A).mono Ioo_subset_Ioi_self))))
    refine ((int_rl_rpow h1α (by linarith : -1 < α - 1) ht).1.const_mul M).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hnn : 0 ≤ (t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α) * s ^ (α - 1) :=
      mul_nonneg (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
        (Real.Gamma_pos_of_pos h1α).le) (Real.rpow_nonneg hs.1.le _)
    rw [temperedDuhamelKernel_def, Matrix.smul_mulVec, ← smul_smul, exp_cancel, smul_smul,
      norm_smul, Real.norm_of_nonneg hnn]
    linarith [mul_le_mul_of_nonneg_left (hM s (Ioo_subset_Icc_self hs)) hnn]
  · rw [temperedIntegral_def, MeasureTheory.riemannLiouvilleIntegral_congr
        (g := fun s ↦ s ^ (α - 1) • (NormedAlgebra.mittagLeffler α α (s ^ α • A) *ᵥ w))
        (fun s _ ↦ by
          rw [temperedDuhamelKernel_def, Matrix.smul_mulVec, ← smul_smul, exp_cancel]),
      riemannLiouvilleIntegral_rpow_smul_mittagLeffler_mulVec h1α hα0 hα0 ht A w,
      show (1 - α) + α - 1 = 0 by ring,
      show (1 - α) + α = 1 by ring, Real.rpow_zero, one_smul, NormedAlgebra.mittagLefflerOne_def]

private lemma int_ker_const {p : Type*} [Fintype p] {α ρ T : ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    (A : Matrix n n ℝ) (M : Matrix n p ℝ) (w : p → ℝ) :
    IntegrableOn (fun t ↦ (temperedDuhamelKernel α ρ A t * M) *ᵥ w) (Ioo 0 T) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mp (by simpa [sub_self] using
    (((intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mpr
      (integrableOn_temperedDuhamelKernel_mulVec_of_continuousOn (ρ := ρ) hα A M hT
        (continuousOn_const (c := w)))).comp_sub_left T).symm)

private lemma hasDerivAt_duhamel {α ρ T : ℝ} (hα : 0 < α) (hT : 0 < T) (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) {u : ℝ → m → ℝ} (hu : ContDiffOn ℝ 1 u (Icc 0 T)) :
    let w : ℝ → n → ℝ := fun t ↦ (temperedDuhamelKernel α ρ A t * B) *ᵥ u 0 +
      temperedDuhamelConvolution α ρ A B (derivWithin u (Icc 0 T)) t
    IntegrableOn w (Ioo 0 T) ∧
      ∀ t ∈ Ioo 0 T, HasDerivAt (temperedDuhamelConvolution α ρ A B u) (w t) t := by
  intro w; let u' := derivWithin u (Icc 0 T)
  have hu'_c : ContinuousOn u' (Icc 0 T) := hu.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl
  have hw_i : IntegrableOn w (Ioo 0 T) := (int_ker_const (ρ := ρ) hα hT.le A B (u 0)).add
    ((continuousOn_temperedDuhamelConvolution hα A B hT.le hu'_c).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self)
  have hw_c : ContinuousOn w (Ioo 0 T) :=
    ((cont_mmv B).comp_continuousOn (f := fun t ↦ (temperedDuhamelKernel α ρ A t, u 0))
      (((continuousOn_temperedDuhamelKernel hα ρ A).mono Ioo_subset_Ioi_self).prodMk
        continuousOn_const)).add
      ((continuousOn_temperedDuhamelConvolution hα A B hT.le hu'_c).mono Ioo_subset_Icc_self)
  have hw_int : ∀ t ∈ Ioo 0 T, (∫ r in Ioo 0 t, w r) = temperedDuhamelConvolution α ρ A B u t := by
    intro t ht
    obtain ⟨M', hM'⟩ := isCompact_Icc.exists_bound_of_continuousOn hu'_c
    have hM'_nn : 0 ≤ M' := (norm_nonneg (u' 0)).trans (hM' 0 ⟨le_rfl, hT.le⟩)
    obtain ⟨C, hC_nn, hC⟩ :=
      exists_norm_temperedDuhamelKernel_mul_mulVec_le (ρ := ρ) hα ht.1.le A B
    let D := {p : ℝ × ℝ | p.2 < p.1} ∩ (Ioo 0 t ×ˢ Ioo 0 t)
    have hf_c : ContinuousOn (fun p : ℝ × ℝ ↦
        (temperedDuhamelKernel α ρ A p.2 * B) *ᵥ u' (p.1 - p.2)) D :=
      (cont_mmv B).comp_continuousOn
        (f := fun p : ℝ × ℝ ↦ (temperedDuhamelKernel α ρ A p.2, u' (p.1 - p.2)))
        (((continuousOn_temperedDuhamelKernel hα ρ A).comp continuous_snd.continuousOn
          fun _ (hp : _ ∈ D) ↦ hp.2.2.1).prodMk (hu'_c.comp
            (continuous_fst.continuousOn.sub continuous_snd.continuousOn) fun _ (hp : _ ∈ D) ↦
              ⟨(sub_pos.mpr hp.1).le, by linarith [hp.2.1.2, hp.2.2.1, ht.2]⟩))
    have hg_bd : ∀ r ∈ Ioo 0 t, ∀ s ∈ Ioo 0 r,
        ‖(temperedDuhamelKernel α ρ A s * B) *ᵥ u' (r - s)‖ ≤ C * M' * s ^ (α - 1) :=
      fun r hr s hs ↦ by
        linarith [hC s ⟨hs.1, hs.2.le.trans hr.2.le⟩ (u' (r - s)), mul_le_mul_of_nonneg_left
          (hM' (r - s) ⟨(sub_pos.mpr hs.2).le, by linarith [hr.2, hs.1, ht.2]⟩)
          (mul_nonneg hC_nn (Real.rpow_nonneg hs.1.le (α - 1)))]
    have hce : ∀ s ∈ Ioo 0 t,
        (∫ _ in Ioo s t, C * M' * s ^ (α - 1)) = (t - s) * (C * M' * s ^ (α - 1)) := fun s hs ↦ by
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hs.2.le), smul_eq_mul]
    have hg_out : IntegrableOn (fun s ↦ ∫ _ in Ioo s t, C * M' * s ^ (α - 1)) (Ioo 0 t) := by
      refine ((int_rpow_Ioo (by linarith : -1 < α - 1) ht.1.le).const_mul (t * (C * M'))).mono'
        ((((continuousOn_const.sub continuousOn_id).mul (continuousOn_const.mul
          (ContinuousOn.rpow_const continuousOn_id fun _ hs ↦ Or.inl (mem_Ioo.mp hs).1.ne')))
          |>.congr hce).aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hnn : 0 ≤ C * M' * s ^ (α - 1) :=
        mul_nonneg (mul_nonneg hC_nn hM'_nn) (Real.rpow_nonneg hs.1.le (α - 1))
      rw [hce s hs, Real.norm_of_nonneg (mul_nonneg (sub_pos.mpr hs.2).le hnn)]
      linarith [mul_le_mul_of_nonneg_right (show t - s ≤ t by linarith [hs.1]) hnn]
    have h3 : (∫ r in Ioo 0 t, temperedDuhamelConvolution α ρ A B u' r) =
        ∫ s in Ioo 0 t, (temperedDuhamelKernel α ρ A s * B) *ᵥ (u (t - s) - u 0) := by
      rw [setIntegral_congr_fun measurableSet_Ioo
            (g := fun r ↦ ∫ s in Ioo 0 r, (temperedDuhamelKernel α ρ A s * B) *ᵥ u' (r - s))
            (fun r hr ↦ by
              dsimp only; rw [temperedDuhamelConvolution_def, ← int_Ioo_sub_left hr.1.le
                (fun s ↦ (temperedDuhamelKernel α ρ A s * B) *ᵥ u' (r - s))]
              exact setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ by rw [sub_sub_cancel]),
        int_Ioo_swap hf_c hg_bd (fun _ _ ↦ integrableOn_const (hs := measure_Ioo_lt_top.ne)) hg_out]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hu'_int : IntegrableOn (fun r ↦ u' (r - s)) (Ioo s t) :=
        ((hu'_c.comp (continuousOn_id.sub continuousOn_const) fun r (hr : r ∈ Icc s t) ↦
          ⟨sub_nonneg.mpr hr.1, show r - s ≤ T by linarith [hr.2, hs.1, ht.2]⟩).integrableOn_Icc)
          |>.mono_set Ioo_subset_Icc_self
      have hc : (∫ r in Ioo s t, (temperedDuhamelKernel α ρ A s * B) *ᵥ u' (r - s)) =
          (temperedDuhamelKernel α ρ A s * B) *ᵥ ∫ r in Ioo s t, u' (r - s) :=
        (mvL (temperedDuhamelKernel α ρ A s * B)).integral_comp_comm hu'_int
      have htr := intervalIntegral.integral_comp_sub_right u' s (a := s) (b := t)
      rw [sub_self, intervalIntegral.integral_of_le (sub_pos.mpr hs.2).le,
        integral_Ioc_eq_integral_Ioo] at htr
      rw [hc, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.2.le, htr,
        setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ derivWithin_of_mem_nhds
          (Icc_mem_nhds hτ.1 (by linarith [hτ.2, hs.1, ht.2])),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (sub_pos.mpr hs.2).le,
        intervalIntegral.integral_deriv_of_contDiffOn_Icc
          (hu.mono (Icc_subset_Icc_right (by linarith [hs.1, ht.2]))) (sub_pos.mpr hs.2).le]
    have hi2 : IntegrableOn (fun s ↦ (temperedDuhamelKernel α ρ A s * B) *ᵥ (u (t - s) - u 0))
        (Ioo 0 t) := (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mp (by
      simpa [sub_self] using (((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mpr
        (integrableOn_temperedDuhamelKernel_mulVec_of_continuousOn (ρ := ρ) hα A B ht.1.le
          ((hu.continuousOn.sub (continuousOn_const (c := u 0))).mono
            (Icc_subset_Icc_right ht.2.le)))).comp_sub_left t).symm)
    have hi0 := (int_ker_const (ρ := ρ) hα hT.le A B (u 0)).mono_set (Ioo_subset_Ioo_right ht.2.le)
    rw [integral_add hi0 ((continuousOn_temperedDuhamelConvolution hα A B hT.le hu'_c)
        |>.integrableOn_Icc.mono_set (Ioo_subset_Icc_self.trans' (Ioo_subset_Ioo_right ht.2.le))),
      h3, ← integral_add hi0 hi2,
      setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by rw [← Matrix.mulVec_add, add_sub_cancel],
      ← int_Ioo_sub_left ht.1.le (fun s ↦ (temperedDuhamelKernel α ρ A s * B) *ᵥ u (t - s)),
      temperedDuhamelConvolution_def]
    exact setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ by rw [sub_sub_cancel]
  refine ⟨hw_i, fun t ht ↦ ?_⟩
  exact (intervalIntegral.integral_hasDerivAt_right
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mpr
      (hw_i.mono_set (Ioo_subset_Ioo_right ht.2.le)))
    ((hw_c.stronglyMeasurableAtFilter isOpen_Ioo) t ht)
    (hw_c.continuousAt (isOpen_Ioo.mem_nhds ht))).congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
      rw [intervalIntegral.integral_of_le hr.1.le, integral_Ioc_eq_integral_Ioo, hw_int r hr])

/-- **Existence for `IsTemperedLinearSolution`**: for $0 < \alpha < 1$, $T \ge 0$, and
$u \in C^1([0, T], \mathbb{R}^m)$, `temperedVariationOfConstants α ρ A B y₀ u` solves the linear
Caputo tempered fractional ODE on $(0, T]$ with initial condition $y(0) = y_0$. -/
theorem isTemperedLinearSolution_temperedVariationOfConstants {α ρ T : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hT : 0 ≤ T) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (y₀ : n → ℝ)
    {u : ℝ → m → ℝ} (hu : ContDiffOn ℝ 1 u (Icc 0 T)) :
    IsTemperedLinearSolution α ρ A B y₀ u T (temperedVariationOfConstants α ρ A B y₀ u) := by
  let y := temperedVariationOfConstants α ρ A B y₀ u
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · exact ⟨continuousOn_temperedVariationOfConstants hα0 A B y₀ le_rfl hu.continuousOn,
      fun _ ht ↦ by simp at ht, by simp, temperedVariationOfConstants_zero hα0.ne' ρ A B y₀ u,
      fun _ ht ↦ by simp at ht⟩
  · let yhom : ℝ → n → ℝ :=
      fun t ↦ Real.exp (-ρ * t) • (NormedAlgebra.mittagLefflerOne α (t ^ α • A) *ᵥ y₀)
    let v₁ : ℝ → n → ℝ := fun t ↦ (-ρ) • yhom t + (temperedDuhamelKernel α ρ A t * A) *ᵥ y₀
    have hv₁_d : ∀ t > 0, HasDerivAt yhom (v₁ t) t := fun t ht ↦ by
      open scoped Matrix.Norms.L2Operator in
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-ρ * s)) (Real.exp (-ρ * t) * (-ρ)) t := by
        simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-ρ)).exp
      refine (hexp.smul
        (Matrix.hasDerivAt_mittagLefflerOne_smul_rpow_mulVec hα0 A y₀ ht)).congr_deriv ?_
      dsimp only [v₁, yhom]; rw [add_comm, mul_comm (Real.exp _), ← smul_smul,
        temperedDuhamelKernel_def, Matrix.smul_mul, Matrix.smul_mulVec, smul_smul,
        Matrix.smul_mulVec, smul_smul]
    obtain ⟨hw_i, hw_d⟩ := hasDerivAt_duhamel (ρ := ρ) hα0 hT_pos A B hu
    have hy_d : ∀ t ∈ Ioo 0 T, HasDerivAt y (v₁ t + ((temperedDuhamelKernel α ρ A t * B) *ᵥ u 0 +
        temperedDuhamelConvolution α ρ A B (derivWithin u (Icc 0 T)) t)) t := fun t ht ↦
      ((hv₁_d t ht.1).add (hw_d t ht)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ temperedVariationOfConstants_def α ρ A B y₀ u s)
    have hy_c := continuousOn_temperedVariationOfConstants (ρ := ρ) hα0 A B y₀ hT_pos.le
      hu.continuousOn
    have hy_di : IntegrableOn (deriv y) (Ioo 0 T) :=
      (((((cont_exp_mlOne (ρ := ρ) hα0 A y₀).const_smul (-ρ)).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self).add (int_ker_const (ρ := ρ) hα0 hT_pos.le A A y₀)).add hw_i).congr_fun
        (fun t ht ↦ (hy_d t ht).deriv.symm) measurableSet_Ioo
    refine ⟨hy_c, fun t ht ↦ (hy_d t ht).differentiableAt, hy_di,
      temperedVariationOfConstants_zero hα0.ne' ρ A B y₀ u, ?_⟩
    let u' := derivWithin u (Icc 0 T)
    have hu'_c : ContinuousOn u' (Icc 0 T) :=
      hu.continuousOn_derivWithin (uniqueDiffOn_Icc hT_pos) le_rfl
    let w₀ : n → ℝ := A *ᵥ y₀ + B *ᵥ u 0; let g : ℝ → m → ℝ := ρ • u + u'
    have hg_c : ContinuousOn g (Icc 0 T) := (hu.continuousOn.const_smul ρ).add hu'_c
    let F : ℝ → n → ℝ := fun t ↦
      Real.exp (-ρ * t) • (NormedAlgebra.mittagLefflerOne α (t ^ α • A) *ᵥ w₀) +
        temperedIntegral (1 - α) ρ 0 (temperedDuhamelConvolution α ρ A B g) t
    have hF_c : ContinuousOn F (Icc 0 T) := (cont_exp_mlOne (ρ := ρ) hα0 A w₀).add
      (continuousOn_temperedIntegral (sub_pos.mpr hα1) hT_pos.le
        (continuousOn_temperedDuhamelConvolution hα0 A B hT_pos.le hg_c))
    have hcap : ∀ t ∈ Ioc 0 T, caputoTemperedDeriv α ρ 0 y t = F t := fun t ht ↦ by
      have hf_eq : EqOn (firstTemperedDeriv ρ y) (fun s ↦ temperedDuhamelKernel α ρ A s *ᵥ w₀ +
          temperedDuhamelConvolution α ρ A B g s) (Ioo 0 t) := fun s hs ↦ by
        have hadd := temperedDuhamelConvolution_add (ρ := ρ) (A := A) (B := B)
          (integrableOn_temperedDuhamelKernel_mulVec_of_continuousOn hα0 A B hs.1.le
            ((hu.continuousOn.const_smul ρ).mono (Icc_subset_Icc_right (hs.2.le.trans ht.2))))
          (integrableOn_temperedDuhamelKernel_mulVec_of_continuousOn hα0 A B hs.1.le
            (hu'_c.mono (Icc_subset_Icc_right (hs.2.le.trans ht.2))))
        rw [firstTemperedDeriv_def, (hy_d s ⟨hs.1, hs.2.trans_le ht.2⟩).deriv,
          show y s = yhom s + temperedDuhamelConvolution α ρ A B u s from
            temperedVariationOfConstants_def α ρ A B y₀ u s]
        change ρ • (yhom s + temperedDuhamelConvolution α ρ A B u s) +
          (((-ρ) • yhom s + (temperedDuhamelKernel α ρ A s * A) *ᵥ y₀) +
            ((temperedDuhamelKernel α ρ A s * B) *ᵥ u 0 +
              temperedDuhamelConvolution α ρ A B u' s)) =
          temperedDuhamelKernel α ρ A s *ᵥ w₀ + temperedDuhamelConvolution α ρ A B (ρ • u + u') s
        rw [smul_add, ← temperedDuhamelConvolution_smul, neg_smul, hadd,
          Matrix.mulVec_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; abel
      obtain ⟨hk_i, hk_v⟩ := ti_one_sub_ker (ρ := ρ) hα0 hα1 ht.1 A w₀
      have hg_i : TemperedIntegrable (1 - α) ρ 0 (temperedDuhamelConvolution α ρ A B g) t :=
        ContinuousOn.temperedIntegrable (ρ := ρ) (sub_pos.mpr hα1)
          ((continuousOn_temperedDuhamelConvolution hα0 A B hT_pos.le hg_c).mono
            (Icc_subset_Icc_right ht.2))
      rw [caputoTemperedDeriv_def, temperedIntegral_congr hf_eq,
        show (fun s ↦ temperedDuhamelKernel α ρ A s *ᵥ w₀ +
            temperedDuhamelConvolution α ρ A B g s) =
          (fun s ↦ temperedDuhamelKernel α ρ A s *ᵥ w₀) + temperedDuhamelConvolution α ρ A B g
          from rfl, temperedIntegral_add hk_i hg_i, hk_v]
    let G : ℝ → n → ℝ := fun t ↦ A *ᵥ y t + B *ᵥ u t
    have hG_c : ContinuousOn G (Icc 0 T) := ((mvL A).continuous.comp_continuousOn hy_c).add
      ((mvL B).continuous.comp_continuousOn hu.continuousOn)
    let h : ℝ → n → ℝ := fun s ↦ Real.exp (ρ * s) • (F s - G s)
    have hh_c : ContinuousOn h (Icc 0 T) := (cont_exp ρ).continuousOn.smul (hF_c.sub hG_c)
    have hh_rl : ∀ t ∈ Icc 0 T, MeasureTheory.riemannLiouvilleIntegral α 0 h t = 0 := fun t ht ↦ by
      have hcv := temperedIntegral_caputoTemperedDeriv_of_integrableOn (ρ := ρ) hα0 hα1 hy_c
        (fun s hs ↦ (hy_d s hs).differentiableAt) hy_di ht
      rw [sub_zero, temperedVariationOfConstants_zero hα0.ne' ρ A B y₀ u] at hcv
      have hsub : temperedIntegral α ρ 0 (F - G) t = 0 := by
        rw [temperedIntegral_sub
          (ContinuousOn.temperedIntegrable (ρ := ρ) hα0 (hF_c.mono (Icc_subset_Icc_right ht.2)))
          (ContinuousOn.temperedIntegrable (ρ := ρ) hα0 (hG_c.mono (Icc_subset_Icc_right ht.2))),
          temperedIntegral_congr fun s hs ↦ (hcap s ⟨hs.1, hs.2.le.trans ht.2⟩).symm, hcv,
          temperedVariationOfConstants_integralEq (ρ := ρ) hα0 hT_pos.le A B y₀ hu.continuousOn ht,
          add_sub_cancel_left, sub_self]
      rw [temperedIntegral_def] at hsub
      exact (smul_eq_zero.mp hsub).resolve_left (Real.exp_pos _).ne'
    have hFG_oo : EqOn F G (Ioo 0 T) := fun t ht ↦ by
      have hev : MeasureTheory.riemannLiouvilleIntegral (1 - α) 0
          (MeasureTheory.riemannLiouvilleIntegral α 0 h) =ᶠ[𝓝 t] fun _ ↦ (0 : n → ℝ) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
        rw [MeasureTheory.riemannLiouvilleIntegral_congr (g := (0 : ℝ → n → ℝ))
          fun s hs ↦ hh_rl s ⟨hs.1.le, hs.2.le.trans hr.2.le⟩,
          MeasureTheory.riemannLiouvilleIntegral_zero]
      have hht : h t = 0 := by
        rw [← MeasureTheory.riemannLiouvilleDeriv_riemannLiouvilleIntegral hα0 hα1 hh_c ht,
          MeasureTheory.riemannLiouvilleDeriv_def, hev.deriv_eq, deriv_const]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hht).resolve_left (Real.exp_pos _).ne')
    intro t ht
    have : (𝓝[Ioo 0 T] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo hT_pos.ne]; exact Ioc_subset_Icc_self ht)
    exact (hcap t ht).trans (tendsto_nhds_unique
      ((hF_c t (Ioc_subset_Icc_self ht)).mono Ioo_subset_Icc_self)
      (((hG_c t (Ioc_subset_Icc_self ht)).mono Ioo_subset_Icc_self).congr'
        (eventually_nhdsWithin_of_forall fun s hs ↦ (hFG_oo hs).symm)))

end SystemWellPosedness
end Papers.arxiv_2412_05349
