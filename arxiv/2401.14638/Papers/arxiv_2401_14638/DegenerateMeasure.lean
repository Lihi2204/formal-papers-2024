module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Héctor A. Chang-Lara, "A Visual Approach to
   the Regularity Theory for Fully Nonlinear Elliptic Equations", arXiv:2401.14638 (v2),
   https://arxiv.org/abs/2401.14638. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import PaperLib.Analysis.NonlinearParabolicRegularity.FullyNonlinear.Pucci
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import Papers.arxiv_2401_14638.Defs
public import Papers.arxiv_2401_14638.Aleksandrov
public import Papers.arxiv_2401_14638.Covering
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative


/-!
# Degenerate Measure Estimates (Mooney's Dyadic Selection Proof)

This module formalizes the degenerate ABP-type measure estimates from Section 4 of Héctor A.
Chang-Lara, *A Visual Approach to the Regularity Theory for Fully Nonlinear Elliptic Equations*
(`arXiv:2401.14638v2`), under standard Lean axioms:

- `measure_estimate_deg_large_grad_pucci`, `measure_estimate_deg_large_grad`, and
  `measure_estimate_deg_large_grad_literal_counterexample`: Lemma 4.3 (`lem:abp_deg2`), measure
  estimate when a unit paraboloid touches from below in `\overline{B_{1-\mu}} \setminus B_\mu`,
  and counterexample to the literal `contactSet` formulation without exact touching.
- `localization_deg_small_grad_explicit`, `localization_deg_small_grad`, and
  `localization_deg_small_grad_literal_counterexample`: Lemma 4.4 (`lem:abp_deg3`), localization of
  the double-opening paraboloid contact set near the origin, and counterexample to the literal
  `contactSet` formulation without exact touching.
- `measure_estimate_deg_one_twelfth_pucci`, `measure_estimate_deg_one_twelfth`,
  `measure_estimate_deg_pucci`, and `measure_estimate_deg`: Lemma 4.2 (`lem:abp_deg1`), Mooney's
  dyadic cube selection proof of the ABP-type measure estimate for equations holding only where
  `|\nabla u| > \gamma` (with explicit threshold `γ ∈ [0, 1 / 12]`).
-/

public section

namespace Papers.arxiv_2401_14638

open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder Matrix Topology Pointwise
open Filter MeasureTheory Metric Set TauCeti.PDE

/-! ### Calculus, Measure, and Affine Rescaling Helpers -/

section Helpers

variable {n : ℕ}

private noncomputable def degStdE0 [NeZero n] : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single (0 : Fin n) (1 : ℝ)

private lemma norm_degStdE0 [NeZero n] : ‖(degStdE0 : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  simp [degStdE0]


private lemma nontrivial_euc [NeZero n] : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  ⟨⟨degStdE0, 0, fun h => by have := congr_arg norm h; simp [norm_degStdE0] at this⟩⟩

private lemma continuousOn_gradient_of_contDiffOn {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U) :
    ContinuousOn (gradient u) U :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp_continuousOn
    (hu.continuousOn_fderiv_of_isOpen hU (by decide : (1 : WithTop ℕ∞) ≤ 1))

theorem isOpen_lt_on_open {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hg : ContinuousOn g U) (c : ℝ) :
    IsOpen {x ∈ U | c < g x} :=
  hg.isOpen_inter_preimage hU isOpen_Ioi

theorem isOpen_grad_gt {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U) (γ : ℝ) :
    IsOpen {x ∈ U | γ < ‖gradient u x‖} :=
  isOpen_lt_on_open hU (continuousOn_gradient_of_contDiffOn hU hu).norm γ

theorem measurableSet_le_on_open {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hg : ContinuousOn g U) (c : ℝ) :
    MeasurableSet {x ∈ U | g x ≤ c} := by
  have hcomp : {x ∈ U | g x ≤ c} = U \ {x ∈ U | c < g x} := by
    ext x; simp only [mem_ofPred_eq, Set.mem_sdiff, not_and, not_lt]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun _ => h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2 h1⟩⟩
  rw [hcomp]
  exact hU.measurableSet.diff (isOpen_lt_on_open hU hg c).measurableSet

private lemma inner_fderiv_gradient_single_deg {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) (i j : Fin n) :
    ⟪fderiv ℝ (gradient u) x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫ =
      hessianMatrix u x i j := by
  have hgrad_eq : gradient u = fun y =>
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ u y) := by
    ext y; rfl
  have hL : HasFDerivAt (gradient u)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ u) x)) x := by
    rw [hgrad_eq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap
      |>.hasFDerivAt.comp x (hu.hasFDerivAt_fderiv (by decide))
  rw [hL.fderiv, ContinuousLinearMap.comp_apply, hessianMatrix_apply]
  change ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
    (fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)), EuclideanSpace.single j 1⟫ = _
  rw [InnerProductSpace.toDual_symm_apply]

private lemma det_id_add_smul_fderiv_gradient {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) (c : ℝ) :
    ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) +
        c • fderiv ℝ (gradient u) x).toLinearMap).det =
      (1 + c • hessianMatrix u x).det := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [← LinearMap.det_toMatrix b.toBasis]
  have hmat : LinearMap.toMatrix b.toBasis b.toBasis
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) +
        c • fderiv ℝ (gradient u) x).toLinearMap = 1 + c • hessianMatrix u x := by
    ext i j
    rw [LinearMap.toMatrix_apply, b.coe_toBasis, Matrix.add_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul]
    have hbj : b j = EuclideanSpace.single j (1 : ℝ) := by simp [b]
    have hrepr : ∀ v : EuclideanSpace ℝ (Fin n),
        b.toBasis.repr v i = ⟪v, EuclideanSpace.single i 1⟫ := fun v => by
      have h1 : b.toBasis.repr v i = (b.repr v).ofLp i := by simp [OrthonormalBasis.toBasis]
      rw [h1, b.repr_apply_apply]
      simp [b, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
    rw [hrepr, hbj]
    simp only [ContinuousLinearMap.coe_coe, add_apply, ContinuousLinearMap.id_apply, smul_apply,
      inner_add_left, inner_smul_left, RCLike.conj_to_real,
      inner_fderiv_gradient_single_deg hu j i, EuclideanSpace.inner_single_left]
    rw [(hessianMatrix_isSymm hu).apply i j]
    by_cases hij : i = j <;> simp [hij]
  rw [hmat]

theorem volume_ball_eq_pow_mul [NeZero n] (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : 0 ≤ r) :
    volume (ball x₀ r) =
      ENNReal.ofReal (r ^ n) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have := nontrivial_euc (n := n)
  rw [Measure.addHaar_ball volume x₀ hr, finrank_euclideanSpace_fin]

theorem unitBall_vol_pos_and_eq :
    0 < (volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 : ℝ))).toReal ∧
      volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 : ℝ)) =
        ENNReal.ofReal (volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 : ℝ))).toReal := by
  have hvol := volume_ball_pos_and_lt_top (0 : EuclideanSpace ℝ (Fin n)) one_pos
  exact ⟨ENNReal.toReal_pos hvol.1.ne' hvol.2.ne, (ENNReal.ofReal_toReal hvol.2.ne).symm⟩

private lemma volume_closedBall_mul_deg [NeZero n] (x₀ : EuclideanSpace ℝ (Fin n)) {c r : ℝ}
    (hc : 0 ≤ c) :
    volume (closedBall x₀ (c * r)) = ENNReal.ofReal (c ^ n) * volume (ball x₀ r) := by
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  rw [EuclideanSpace.volume_closedBall, EuclideanSpace.volume_ball, Fintype.card_fin,
    ENNReal.ofReal_mul hc, mul_pow, ENNReal.ofReal_pow hc, mul_assoc]

theorem volume_image_affine (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r)
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    volume ((fun z : EuclideanSpace ℝ (Fin n) => r • z + x₀) '' S) =
      ENNReal.ofReal (r ^ n) * volume S := by
  have htr : (fun z : EuclideanSpace ℝ (Fin n) => r • z + x₀) '' S =
      (fun w => w + x₀) '' (r • S) := by
    ext y; simp only [Set.mem_image, Set.mem_smul_set]
    exact ⟨fun ⟨w, hw, h⟩ => ⟨r • w, ⟨w, hw, rfl⟩, h⟩, fun ⟨_, ⟨w, hw, rfl⟩, h⟩ => ⟨w, hw, h⟩⟩
  rw [htr, image_add_right, measure_preimage_add_right, Measure.addHaar_smul volume r,
    finrank_euclideanSpace_fin, abs_of_pos (pow_pos hr n)]

theorem gradient_comp_affine_scale {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ z : EuclideanSpace ℝ (Fin n)} {a r m : ℝ}
    (hu : DifferentiableAt ℝ u (r • z + x₀)) :
    gradient (fun w => a * (u (r • w + x₀) - m)) z = (a * r) • gradient u (r • z + x₀) := by
  have hφ : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) => r • w + x₀)
      (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) z :=
    ((hasFDerivAt_id z).const_smul r).add_const x₀
  have hfull : HasFDerivAt (fun w => a * (u (r • w + x₀) - m))
      (a • ((fderiv ℝ u (r • z + x₀)).comp
        (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))) z :=
    ((hu.hasFDerivAt.comp z hφ).sub_const m).const_mul a
  have hgrad : HasGradientAt (fun w => a * (u (r • w + x₀) - m))
      ((a * r) • gradient u (r • z + x₀)) z := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hfull using 1
    ext v
    change ⟪(a * r) • gradient u (r • z + x₀), v⟫ =
      a * fderiv ℝ u (r • z + x₀) (r • v)
    rw [inner_smul_left, RCLike.conj_to_real, map_smul, smul_eq_mul]
    have hv : fderiv ℝ u (r • z + x₀) v = ⟪gradient u (r • z + x₀), v⟫ := by
      rw [hu.hasGradientAt.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply]
    rw [hv]; ring
  exact hgrad.gradient

theorem hessianMatrix_comp_affine_scale {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ z : EuclideanSpace ℝ (Fin n)} {a r m : ℝ}
    (hu : ContDiffAt ℝ 2 u (r • z + x₀)) :
    hessianMatrix (fun w => a * (u (r • w + x₀) - m)) z =
      (a * r ^ 2) • hessianMatrix u (r • z + x₀) := by
  have hφ : ContDiff ℝ 2 (fun w : EuclideanSpace ℝ (Fin n) => r • w + x₀) :=
    (contDiff_id.const_smul r).add contDiff_const
  have hcomp : ContDiffAt ℝ 2 (fun w => u (r • w + x₀)) z := hu.comp z hφ.contDiffAt
  have hfd1 : fderiv ℝ (fun w => a * (u (r • w + x₀) - m)) =ᶠ[𝓝 z]
      fun w => a • fderiv ℝ (fun t => u (r • t + x₀)) w := by
    filter_upwards [hcomp.eventually (by simp)] with w hw
    exact (((hw.differentiableAt (by decide)).hasFDerivAt.sub_const m).const_mul a).fderiv
  have hfd2 : fderiv ℝ (fderiv ℝ (fun w => a * (u (r • w + x₀) - m))) z =
      a • fderiv ℝ (fderiv ℝ (fun w => u (r • w + x₀))) z := by
    rw [hfd1.fderiv_eq]
    exact fderiv_const_smul
      ((hcomp.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero) a
  have h1 : hessianMatrix (fun w => a * (u (r • w + x₀) - m)) z =
      a • hessianMatrix (fun w => u (r • w + x₀)) z := by
    ext i j; simp [hessianMatrix_apply, hfd2]
  rw [h1, hessianMatrix_comp_affine hu, smul_smul]

/-- `L^n` rescaling inequality under `φ(z) = r • z + x₀`: if `0 ≤ h z ≤ c * g (φ z)` on `U₁`
and `φ '' U₁ ⊆ U₂`, then `‖h‖_{L^n(U₁)} ≤ (c * r⁻¹) * ‖g‖_{L^n(U₂)}`. -/
theorem eLpNorm_le_of_comp_affine [NeZero n]
    {h g : EuclideanSpace ℝ (Fin n) → ℝ}
    {U₁ U₂ : Set (EuclideanSpace ℝ (Fin n))} (hU₁ : MeasurableSet U₁) (hU₂ : MeasurableSet U₂)
    {x₀ : EuclideanSpace ℝ (Fin n)} {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c)
    (himg : (fun z => r • z + x₀) '' U₁ ⊆ U₂)
    (hh_meas : AEStronglyMeasurable h (volume.restrict U₁))
    (hg_meas : AEStronglyMeasurable g (volume.restrict U₂))
    (hh_nn : ∀ z ∈ U₁, 0 ≤ h z) (hg_nn : ∀ y ∈ U₂, 0 ≤ g y)
    (hle : ∀ z ∈ U₁, h z ≤ c * g (r • z + x₀)) :
    eLpNorm h (ENNReal.ofReal n) (volume.restrict U₁) ≤
      ENNReal.ofReal (c * r⁻¹) * eLpNorm g (ENNReal.ofReal n) (volume.restrict U₂) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (NeZero.pos n)
  have hp_eq : ENNReal.ofReal (n : ℝ) = (n : ℝ≥0∞) := ENNReal.ofReal_natCast n
  have hp0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hptop : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
  let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z => r • z + x₀
  have hφ_fd : ∀ z ∈ U₁, HasFDerivWithinAt φ (r • ContinuousLinearMap.id ℝ _) U₁ z := fun z _ =>
    (((hasFDerivAt_id z).const_smul r).add_const x₀).hasFDerivWithinAt
  have hφ_inj : Set.InjOn φ U₁ := fun z₁ _ z₂ _ heq =>
    smul_right_injective _ hr.ne' (add_right_cancel heq)
  have hdet_φ : |((r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).toLinearMap).det| =
      r ^ n := by
    change |(LinearMap.det (r • LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin n))))| = _
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin,
      abs_of_pos (pow_pos hr n)]
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    hU₁ hφ_fd hφ_inj (fun y => ENNReal.ofReal (g y) ^ n)
  have hcov' : ENNReal.ofReal (r ^ n) * ∫⁻ z in U₁, ENNReal.ofReal (g (φ z)) ^ n ∂volume =
      ∫⁻ y in φ '' U₁, ENNReal.ofReal (g y) ^ n ∂volume := by
    rw [hcov, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_congr_fun hU₁ fun z _ => by rw [hdet_φ]
  have hint_h : ∫⁻ z in U₁, ENNReal.ofReal (h z) ^ n ∂volume ≤
      ENNReal.ofReal ((c * r⁻¹) ^ n) *
        (eLpNorm g (ENNReal.ofReal n) (volume.restrict U₂)) ^ n := by
    have hstep1 : ∫⁻ z in U₁, ENNReal.ofReal (h z) ^ n ∂volume ≤
        ENNReal.ofReal (c ^ n) * ∫⁻ z in U₁, ENNReal.ofReal (g (φ z)) ^ n ∂volume := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono_ae' hU₁ (Filter.Eventually.of_forall fun z hz => ?_)
      rw [ENNReal.ofReal_pow hc n, ← mul_pow, ← ENNReal.ofReal_mul hc]
      exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (hle z hz)) n
    have hsplit : c ^ n = (c * r⁻¹) ^ n * r ^ n := by
      rw [← mul_pow]; congr 1; field_simp [hr.ne']
    calc ∫⁻ z in U₁, ENNReal.ofReal (h z) ^ n ∂volume
        ≤ ENNReal.ofReal ((c * r⁻¹) ^ n * r ^ n) *
            ∫⁻ z in U₁, ENNReal.ofReal (g (φ z)) ^ n ∂volume := by rwa [← hsplit]
      _ = ENNReal.ofReal ((c * r⁻¹) ^ n) *
            (ENNReal.ofReal (r ^ n) * ∫⁻ z in U₁, ENNReal.ofReal (g (φ z)) ^ n ∂volume) := by
          rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
      _ = ENNReal.ofReal ((c * r⁻¹) ^ n) * ∫⁻ y in φ '' U₁, ENNReal.ofReal (g y) ^ n ∂volume := by
          rw [hcov']
      _ ≤ ENNReal.ofReal ((c * r⁻¹) ^ n) *
            (eLpNorm g (ENNReal.ofReal n) (volume.restrict U₂)) ^ n := by
          gcongr; exact setLIntegral_pow_le_eLpNorm_pow hU₂ himg hg_nn hg_meas
  rw [show eLpNorm h (ENNReal.ofReal n) (volume.restrict U₁) =
        (∫⁻ z in U₁, ‖h z‖ₑ ^ (n : ℝ) ∂volume) ^ (n : ℝ)⁻¹ by
      rw [hp_eq, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hh_meas]
      simp only [ENNReal.toReal_natCast, one_div]]
  have hcongr_e : ∫⁻ z in U₁, ‖h z‖ₑ ^ (n : ℝ) ∂volume =
      ∫⁻ z in U₁, ENNReal.ofReal (h z) ^ n ∂volume :=
    setLIntegral_congr_fun hU₁ fun z hz => by
      rw [ENNReal.rpow_natCast, Real.eNorm_eq_ofReal (hh_nn z hz)]
  rw [hcongr_e]
  calc (∫⁻ z in U₁, ENNReal.ofReal (h z) ^ n ∂volume) ^ (n : ℝ)⁻¹
      ≤ (ENNReal.ofReal ((c * r⁻¹) ^ n) *
          (eLpNorm g (ENNReal.ofReal n) (volume.restrict U₂)) ^ n) ^ (n : ℝ)⁻¹ :=
        ENNReal.rpow_le_rpow hint_h (by positivity)
    _ = ENNReal.ofReal ((c * r⁻¹) ^ n) ^ (n : ℝ)⁻¹ *
          ((eLpNorm g (ENNReal.ofReal n) (volume.restrict U₂)) ^ n) ^ (n : ℝ)⁻¹ :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = ENNReal.ofReal (c * r⁻¹) * eLpNorm g (ENNReal.ofReal n) (volume.restrict U₂) := by
        rw [ENNReal.ofReal_pow (by positivity) n, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_inv_cancel₀ hn_pos.ne',
          ENNReal.rpow_one, ENNReal.rpow_one]

/-- Shared affine rescaling bundle for `v(z) = a * (u(r • z + x₀) - c)` with `a > 0`. -/
theorem rescale_deg_pucci [NeZero n] {lam Lam R S r a c γ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hr : 0 < r) (ha : 0 < a)
    (hsub : ball x₀ (r * S) ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) R)
    (hu_c1 : ContDiffOn ℝ 1 u (ball 0 R))
    (hu_c2 : ContDiffOn ℝ 2 u ({x ∈ ball 0 R | γ < ‖gradient u x‖})) :
    let v : EuclideanSpace ℝ (Fin n) → ℝ := fun z => a * (u (r • z + x₀) - c)
    ContDiffOn ℝ 1 v (ball 0 S) ∧
    ContDiffOn ℝ 2 v ({z ∈ ball 0 S | (a * r * γ) < ‖gradient v z‖}) ∧
    eLpNorm (fun z => max (pucciMin lam Lam (hessianMatrix v z)) 0) (ENNReal.ofReal n)
        (volume.restrict ({z ∈ ball 0 S | (a * r * γ) < ‖gradient v z‖})) ≤
      ENNReal.ofReal (a * r) *
        eLpNorm (fun x => max (pucciMin lam Lam (hessianMatrix u x)) 0) (ENNReal.ofReal n)
          (volume.restrict ({x ∈ ball 0 R | γ < ‖gradient u x‖})) := by
  intro v
  let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z => r • z + x₀
  have hφ_maps : MapsTo φ (ball 0 S) (ball 0 R) := fun z hz =>
    hsub ((image_affine_ball x₀ hr S) ▸ ⟨z, hz, rfl⟩)
  have hφ_c : ContDiff ℝ 2 φ := (contDiff_id.const_smul r).add contDiff_const
  have hv_c1 : ContDiffOn ℝ 1 v (ball 0 S) :=
    contDiffOn_const.mul ((hu_c1.comp (hφ_c.of_le (by decide)).contDiffOn hφ_maps).sub
      contDiffOn_const)
  let Uu := {x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R | γ < ‖gradient u x‖}
  let Uv := {z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) S | (a * r * γ) < ‖gradient v z‖}
  have hUu_open : IsOpen Uu := isOpen_grad_gt isOpen_ball hu_c1 γ
  have hUv_open : IsOpen Uv := isOpen_grad_gt isOpen_ball hv_c1 (a * r * γ)
  have hUv_maps : MapsTo φ Uv Uu := fun z hz => by
    refine ⟨hφ_maps hz.1, ?_⟩
    have hg := gradient_comp_affine_scale (a := a) (m := c)
      ((hu_c1.contDiffAt (isOpen_ball.mem_nhds (hφ_maps hz.1))).differentiableAt one_ne_zero)
    have hgt := hz.2
    rw [show gradient v z = (a * r) • gradient u (φ z) from hg, norm_smul,
      Real.norm_of_nonneg (by positivity)] at hgt
    exact (mul_lt_mul_iff_right₀ (by positivity : 0 < a * r)).1 hgt
  have hv_c2 : ContDiffOn ℝ 2 v Uv :=
    contDiffOn_const.mul ((hu_c2.comp hφ_c.contDiffOn hUv_maps).sub contDiffOn_const)
  have hv_meas : AEStronglyMeasurable
      (fun z => max (pucciMin lam Lam (hessianMatrix v z)) 0) (volume.restrict Uv) :=
    ((continuousOn_pucciMin_hessian hlam hlamLam hUv_open hv_c2).sup
      continuousOn_const).aestronglyMeasurable hUv_open.measurableSet
  have hu_meas : AEStronglyMeasurable
      (fun x => max (pucciMin lam Lam (hessianMatrix u x)) 0) (volume.restrict Uu) :=
    ((continuousOn_pucciMin_hessian hlam hlamLam hUu_open hu_c2).sup
      continuousOn_const).aestronglyMeasurable hUu_open.measurableSet
  have hle : ∀ z ∈ Uv, max (pucciMin lam Lam (hessianMatrix v z)) 0 ≤
      (a * r ^ 2) * max (pucciMin lam Lam (hessianMatrix u (φ z))) 0 := fun z hz => by
    have hu_at : ContDiffAt ℝ 2 u (φ z) := hu_c2.contDiffAt (hUu_open.mem_nhds (hUv_maps hz))
    rw [show v = fun t => a * (u (r • t + x₀) - c) from rfl, hessianMatrix_comp_affine_scale hu_at,
      pucciMin_smul_of_nonneg hlamLam (by positivity),
      mul_max_of_nonneg _ _ (by positivity), mul_zero]
  have himg : φ '' Uv ⊆ Uu := by rintro _ ⟨z, hz, rfl⟩; exact hUv_maps hz
  have hlp := eLpNorm_le_of_comp_affine hUv_open.measurableSet hUu_open.measurableSet
    hr (by positivity) himg hv_meas hu_meas (fun _ _ => le_max_right _ _)
    (fun _ _ => le_max_right _ _) hle
  have hcoef : a * r ^ 2 * r⁻¹ = a * r := by field_simp [hr.ne']
  rw [hcoef] at hlp
  exact ⟨hv_c1, hv_c2, hlp⟩


private lemma paraboloid_sum_identity (y₀ x : EuclideanSpace ℝ (Fin n)) :
    paraboloid 1 0 x + paraboloid 1 y₀ x =
      paraboloid 2 ((1 / 2 : ℝ) • y₀) x - (1 / 4 : ℝ) * ‖y₀‖ ^ 2 := by
  simp only [paraboloid_def, sub_zero]
  rw [norm_sub_sq_real x y₀, norm_sub_sq_real x ((1 / 2 : ℝ) • y₀),
    norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), inner_smul_right]
  ring

private lemma paraboloid_sub_identity (x₀ x : EuclideanSpace ℝ (Fin n)) :
    paraboloid 1 0 x - paraboloid 2 x₀ x =
      (1 / 2 : ℝ) * ‖x - (2 : ℝ) • x₀‖ ^ 2 - ‖x₀‖ ^ 2 := by
  simp only [paraboloid_def, sub_zero]
  rw [norm_sub_sq_real x x₀, norm_sub_sq_real x ((2 : ℝ) • x₀),
    norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), inner_smul_right]
  ring

/-- Relating `‖(𝒫⁻_{λ,Λ}(D²u))₊‖_{L^n({|∇u| > γ} ∩ B₁)}` to `‖f‖_{L^n(B₁)}` when `f ≥ 0`
and `𝒫⁻_{λ,Λ}(D²u) ≤ f` on `{|∇u| > γ} ∩ B₁`. -/
private lemma eLpNorm_pucciMin_pos_le_of_f {lam Lam γ δ : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    {u f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_c1 : ContDiffOn ℝ 1 u (ball 0 1))
    (hu_c2 : ContDiffOn ℝ 2 u ({x ∈ ball 0 1 | γ < ‖gradient u x‖}))
    (hf_nn : ∀ x ∈ ball 0 1, 0 ≤ f x)
    (hf_lp : eLpNorm f (ENNReal.ofReal n) (volume.restrict (ball 0 1)) ≤ ENNReal.ofReal δ)
    (hpucci : ∀ x ∈ ball 0 1, γ < ‖gradient u x‖ →
      pucciMin lam Lam (hessianMatrix u x) ≤ f x) :
    eLpNorm (fun x => max (pucciMin lam Lam (hessianMatrix u x)) 0)
      (ENNReal.ofReal n)
      (volume.restrict ({x ∈ ball 0 1 | γ < ‖gradient u x‖})) ≤ ENNReal.ofReal δ := by
  let Uγ : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ ball 0 1 | γ < ‖gradient u x‖}
  have hUγ_open : IsOpen Uγ := isOpen_grad_gt isOpen_ball hu_c1 γ
  have hmeas : AEStronglyMeasurable
      (fun x => max (pucciMin lam Lam (hessianMatrix u x)) 0) (volume.restrict Uγ) :=
    ((continuousOn_pucciMin_hessian hlam hlamLam hUγ_open hu_c2).sup
      continuousOn_const).aestronglyMeasurable hUγ_open.measurableSet
  have h1 : eLpNorm (fun x => max (pucciMin lam Lam (hessianMatrix u x)) 0)
      (ENNReal.ofReal n) (volume.restrict Uγ) ≤
      eLpNorm f (ENNReal.ofReal n) (volume.restrict Uγ) := by
    refine eLpNorm_mono_ae hmeas ?_
    filter_upwards [ae_restrict_mem hUγ_open.measurableSet] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _),
      abs_of_nonneg (hf_nn x hx.1)]
    exact max_le (hpucci x hx.1 hx.2) (hf_nn x hx.1)
  have hsub : Uγ ⊆ ball 0 1 := fun _ hx => hx.1
  exact h1.trans ((eLpNorm_mono_measure f (Measure.restrict_mono hsub le_rfl)).trans hf_lp)

end Helpers

/-! ### Lemma 4.3: Measure Estimate When Contact Occurs in the Large-Gradient Annulus -/

section Lemma43

variable {n : ℕ}

/-- **`(𝒫⁻_{λ,Λ}(D²u))₊` form of Lemma 4.3 (`lem:abp_deg2`)**: Given ellipticity constants
`0 < λ ≤ Λ` and `μ ∈ (0, 1/2)`, there exist `δ, η ∈ (0, 1)` such that for any `γ ∈ [0, μ/2]`
and `u ∈ C¹(B₁) ∩ C²({|∇u| > γ} ∩ B₁)` satisfying `u ≥ φ₀¹` on `B₁`,
`‖(𝒫⁻_{λ,Λ}(D²u))₊‖_{L^n({|∇u| > γ} ∩ B₁)} ≤ δ`, and touching `φ₀¹` at some point in the annulus
`\overline{B_{1-μ}} \setminus B_μ`, we have `|{u ≤ 1} ∩ B₁| ≥ η`. -/
theorem measure_estimate_deg_large_grad_pucci [NeZero n] {lam Lam μ : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hμ0 : 0 < μ) (hμ1 : μ < 1 / 2) :
    ∃ δ η : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < η ∧ η < 1 ∧
      ∀ γ ∈ Set.Icc (0 : ℝ) (μ / 2),
        ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
          ContDiffOn ℝ 1 u (ball 0 1) →
          ContDiffOn ℝ 2 u ({x ∈ ball 0 1 | γ < ‖gradient u x‖}) →
          (∀ x ∈ ball 0 1, paraboloid 1 0 x ≤ u x) →
          eLpNorm (fun x => max (pucciMin lam Lam (hessianMatrix u x)) 0)
            (ENNReal.ofReal n)
            (volume.restrict ({x ∈ ball 0 1 | γ < ‖gradient u x‖})) ≤ ENNReal.ofReal δ →
          (∃ x₀ ∈ closedBall 0 (1 - μ) \ ball 0 μ, u x₀ = paraboloid 1 0 x₀) →
          ENNReal.ofReal η ≤ volume ({x ∈ ball 0 1 | u x ≤ 1}) := by
  have hLam_pos : 0 < Lam := hlam.trans_le hlamLam
  have hμ20_pos : 0 < μ / 20 := by positivity
  set V : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin n)) (μ / 20))).toReal
  have hV_vol := volume_ball_pos_and_lt_top (0 : EuclideanSpace ℝ (Fin n)) hμ20_pos
  have hV_pos : 0 < V := ENNReal.toReal_pos hV_vol.1.ne' hV_vol.2.ne
  have hV_eq : volume (ball (0 : EuclideanSpace ℝ (Fin n)) (μ / 20)) = ENNReal.ofReal V :=
    (ENNReal.ofReal_toReal hV_vol.2.ne).symm
  set C₁ : ℝ := (2 * (1 + (n : ℝ) * Lam / lam)) ^ n
  set C₂ : ℝ := (2 * (1 / 2 : ℝ) / lam) ^ n
  have hC₁_pos : 0 < C₁ := pow_pos (by positivity) n
  have hC₂_pos : 0 < C₂ := pow_pos (by positivity) n
  set δ : ℝ := min (1 / 2) ((V / (2 * C₂)) ^ ((n : ℝ)⁻¹))
  set η : ℝ := min (1 / 2) (V / (2 * C₁))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_lt1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨δ, η, hδ_pos, hδ_lt1, hη_pos, hη_lt1, ?_⟩
  intro γ hγ u hu_c1 hu_c2 hu_ge hlp ⟨x₀, hx₀_ann, hux₀⟩
  have hx₀_le : ‖x₀‖ ≤ 1 - μ := mem_closedBall_zero_iff.1 hx₀_ann.1
  have hx₀_ge : μ ≤ ‖x₀‖ := not_lt.1 (by simpa [mem_ball_zero_iff] using hx₀_ann.2)
  have hcb_sub : closedBall x₀ (μ / 5) ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    intro x hx; rw [mem_closedBall, dist_eq_norm] at hx; rw [mem_ball_zero_iff]
    calc ‖x‖ = ‖(x - x₀) + x₀‖ := by abel_nf
      _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ ≤ μ / 5 + (1 - μ) := add_le_add hx hx₀_le
      _ < 1 := by linarith
  let Uγ := {x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 | γ < ‖gradient u x‖}
  have hUγ_open : IsOpen Uγ := isOpen_grad_gt isOpen_ball hu_c1 γ
  let T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x => x + (1 / 2 : ℝ) • gradient u x
  let A' : Set (EuclideanSpace ℝ (Fin n)) :=
    {x ∈ Uγ | u x ≤ 1 ∧ (-2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ hessianMatrix u x}
  have hA'_meas : MeasurableSet A' := by
    have hA'_eq : A' = {x ∈ Uγ | u x ≤ 1} ∩
        {x ∈ Uγ | (-2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ hessianMatrix u x} := by
      ext x; simp [A']
    rw [hA'_eq]
    exact (measurableSet_le_on_open hUγ_open (hu_c1.continuousOn.mono fun _ hx => hx.1) 1).inter
      (measurableSet_loewner_ge hUγ_open hu_c2 2)
  have hsurj : ball ((1 / 2 : ℝ) • x₀) (μ / 20) ⊆ T '' A' := by
    intro z₀ hz₀; rw [mem_ball, dist_eq_norm] at hz₀
    let y₀ : EuclideanSpace ℝ (Fin n) := (2 : ℝ) • z₀
    have hz₀_eq : z₀ = (1 / 2 : ℝ) • y₀ := by simp [y₀, smul_smul]
    have hy₀_dist : ‖y₀ - x₀‖ < μ / 10 := by
      have heq : y₀ - x₀ = (2 : ℝ) • (z₀ - (1 / 2 : ℝ) • x₀) := by simp [y₀, smul_sub, smul_smul]
      rw [heq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
    have hcont : ContinuousOn (fun x => u x - paraboloid 2 z₀ x) (closedBall x₀ (μ / 5)) :=
      (hu_c1.continuousOn.mono hcb_sub).sub (contDiff_paraboloid 2 z₀).continuous.continuousOn
    obtain ⟨x₁, hx₁_cb, hx₁_min⟩ :=
      (isCompact_closedBall x₀ (μ / 5)).exists_isMinOn
        (nonempty_closedBall.2 (by positivity)) hcont
    have hx₁_B1 : x₁ ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := hcb_sub hx₁_cb
    have hval_x₀ : u x₀ - paraboloid 2 z₀ x₀ < -(1 / 4 : ℝ) * ‖y₀‖ ^ 2 + μ ^ 2 / 200 := by
      have hid := paraboloid_sum_identity y₀ x₀; rw [← hz₀_eq] at hid
      have hsq : ‖x₀ - y₀‖ ^ 2 < (μ / 10) ^ 2 := by
        rw [norm_sub_rev]; nlinarith [norm_nonneg (y₀ - x₀)]
      rw [hux₀]; linarith [paraboloid_def 1 y₀ x₀]
    have hval_x₁ : u x₁ - paraboloid 2 z₀ x₁ < -(1 / 4 : ℝ) * ‖y₀‖ ^ 2 + μ ^ 2 / 200 :=
      lt_of_le_of_lt (hx₁_min (mem_closedBall_self (by positivity))) hval_x₀
    have hlo_x₁ : -(1 / 4 : ℝ) * ‖y₀‖ ^ 2 + (1 / 2 : ℝ) * ‖x₁ - y₀‖ ^ 2 ≤
        u x₁ - paraboloid 2 z₀ x₁ := by
      have hid := paraboloid_sum_identity y₀ x₁; rw [← hz₀_eq] at hid
      linarith [hu_ge x₁ hx₁_B1, paraboloid_def 1 y₀ x₁]
    have hx₁_y₀ : ‖x₁ - y₀‖ < μ / 10 := by
      have hsq : ‖x₁ - y₀‖ ^ 2 < (μ / 10) ^ 2 := by linarith
      nlinarith [norm_nonneg (x₁ - y₀)]
    have hx₁_x₀ : ‖x₁ - x₀‖ < μ / 5 :=
      calc ‖x₁ - x₀‖ = ‖(x₁ - y₀) + (y₀ - x₀)‖ := by abel_nf
        _ ≤ ‖x₁ - y₀‖ + ‖y₀ - x₀‖ := norm_add_le _ _
        _ < μ / 10 + μ / 10 := add_lt_add hx₁_y₀ hy₀_dist
        _ = μ / 5 := by ring
    have hux₁_le1 : u x₁ ≤ 1 := by
      have hpar_np : paraboloid 2 z₀ x₁ ≤ 0 := by
        rw [paraboloid_def]; nlinarith [sq_nonneg ‖x₁ - z₀‖]
      nlinarith [sq_nonneg ‖y₀‖]
    have hloc : IsLocalMin (fun x => u x - paraboloid 2 z₀ x) x₁ := by
      filter_upwards [isOpen_ball.mem_nhds (by rwa [mem_ball, dist_eq_norm])] with z hz
      exact hx₁_min (ball_subset_closedBall hz)
    have hux₁_c1 : ContDiffAt ℝ 1 u x₁ := hu_c1.contDiffAt (isOpen_ball.mem_nhds hx₁_B1)
    have hgrad_x₁ : gradient u x₁ = (-2 : ℝ) • (x₁ - z₀) := by
      have hfd_sub : HasFDerivAt (fun z => u z - paraboloid 2 z₀ z)
          (InnerProductSpace.toDual ℝ _ (gradient u x₁ - (-2 : ℝ) • (x₁ - z₀))) x₁ := by
        rw [map_sub]
        exact (hux₁_c1.differentiableAt one_ne_zero).hasGradientAt.hasFDerivAt.sub
          (hasGradientAt_paraboloid 2 z₀ x₁).hasFDerivAt
      have hfd := hloc.fderiv_eq_zero; rw [hfd_sub.fderiv] at hfd
      exact sub_eq_zero.1 ((InnerProductSpace.toDual ℝ _).injective (by simpa using hfd))
    have hnorm_grad : γ < ‖gradient u x₁‖ := by
      have heq : (1 / 2 : ℝ) • x₀ = ((x₁ - z₀) - (x₁ - x₀)) + (z₀ - (1 / 2 : ℝ) • x₀) := by module
      have htri : ‖(1 / 2 : ℝ) • x₀‖ ≤
          ‖x₁ - z₀‖ + ‖x₁ - x₀‖ + ‖z₀ - (1 / 2 : ℝ) • x₀‖ :=
        calc ‖(1 / 2 : ℝ) • x₀‖
            = ‖((x₁ - z₀) - (x₁ - x₀)) + (z₀ - (1 / 2 : ℝ) • x₀)‖ := congr_arg norm heq
          _ ≤ ‖(x₁ - z₀) - (x₁ - x₀)‖ + ‖z₀ - (1 / 2 : ℝ) • x₀‖ := norm_add_le _ _
          _ ≤ (‖x₁ - z₀‖ + ‖x₁ - x₀‖) + ‖z₀ - (1 / 2 : ℝ) • x₀‖ := by
              gcongr; exact norm_sub_le _ _
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at htri
      rw [hgrad_x₁, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [hγ.2]
    have hx₁_Uγ : x₁ ∈ Uγ := ⟨hx₁_B1, hnorm_grad⟩
    have hux₁_c2 : ContDiffAt ℝ 2 u x₁ := hu_c2.contDiffAt (hUγ_open.mem_nhds hx₁_Uγ)
    have hhess_le : (-2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ hessianMatrix u x₁ := by
      have h1 := hessianMatrix_le_of_isLocalMin hux₁_c2
        ((contDiff_paraboloid 2 z₀).contDiffAt.of_le le_top) hloc
      rwa [hessianMatrix_paraboloid] at h1
    have hTx₁ : T x₁ = z₀ := by simp only [T, hgrad_x₁, smul_smul]; norm_num
    exact ⟨x₁, ⟨hx₁_Uγ, hux₁_le1, hhess_le⟩, hTx₁⟩
  have hT_fderiv : ∀ x ∈ A', HasFDerivWithinAt T
      (ContinuousLinearMap.id ℝ _ + (1 / 2 : ℝ) • fderiv ℝ (gradient u) x) A' x := fun x hx => by
    have hux : ContDiffAt ℝ 2 u x := hu_c2.contDiffAt (hUγ_open.mem_nhds hx.1)
    exact ((hasFDerivAt_id x).add
      ((((hux.gradient_right (m := 1) (by decide)).differentiableAt
        one_ne_zero).hasFDerivAt).const_smul (1 / 2 : ℝ))).hasFDerivWithinAt
  have hball_vol : volume (ball ((1 / 2 : ℝ) • x₀) (μ / 20)) = ENNReal.ofReal V := by
    have := nontrivial_euc (n := n)
    rw [Measure.addHaar_ball volume ((1 / 2 : ℝ) • x₀) hμ20_pos.le,
      ← Measure.addHaar_ball volume (0 : EuclideanSpace ℝ (Fin n)) hμ20_pos.le, hV_eq]
  have harea : ENNReal.ofReal V ≤ ∫⁻ x in A', (ENNReal.ofReal C₁ + ENNReal.ofReal C₂ *
      ENNReal.ofReal (max (pucciMin lam Lam (hessianMatrix u x)) 0) ^ n) ∂volume :=
    calc ENNReal.ofReal V = volume (ball ((1 / 2 : ℝ) • x₀) (μ / 20)) := hball_vol.symm
      _ ≤ volume (T '' A') := measure_mono hsurj
      _ ≤ ∫⁻ x in A', ENNReal.ofReal |((ContinuousLinearMap.id ℝ _ +
            (1 / 2 : ℝ) • fderiv ℝ (gradient u) x).toLinearMap).det| ∂volume :=
          addHaar_image_le_lintegral_abs_det_fderiv volume hA'_meas hT_fderiv
      _ ≤ ∫⁻ x in A', (ENNReal.ofReal C₁ + ENNReal.ofReal C₂ *
            ENNReal.ofReal (max (pucciMin lam Lam (hessianMatrix u x)) 0) ^ n) ∂volume := by
          refine setLIntegral_mono_ae' hA'_meas (Filter.Eventually.of_forall fun x hx => ?_)
          have hux : ContDiffAt ℝ 2 u x := hu_c2.contDiffAt (hUγ_open.mem_nhds hx.1)
          have hM : (hessianMatrix u x).IsHermitian := by
            simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
              (hessianMatrix_isSymm hux).eq
          have hlo : ∀ k : Fin n, -((1 / 2 : ℝ)⁻¹) ≤ hM.eigenvalues k := fun k => by
            norm_num; exact eigenvalues_ge_of_neg_smul_one_le hM hx.2.2 k
          have hdet_bnd := det_one_add_smul_le_of_pucciMin hlam hlamLam
            (by norm_num : (0 : ℝ) < 1 / 2) hM hlo
          rw [det_id_add_smul_fderiv_gradient hux (1 / 2 : ℝ), abs_of_nonneg hdet_bnd.1,
            ← ENNReal.ofReal_pow (le_max_right _ _) n, ← ENNReal.ofReal_mul hC₂_pos.le,
            ← ENNReal.ofReal_add hC₁_pos.le (by positivity)]
          exact ENNReal.ofReal_le_ofReal hdet_bnd.2
  have hmeas_pucci : AEStronglyMeasurable
      (fun x => max (pucciMin lam Lam (hessianMatrix u x)) 0) (volume.restrict Uγ) :=
    ((continuousOn_pucciMin_hessian hlam hlamLam hUγ_open hu_c2).sup
      continuousOn_const).aestronglyMeasurable hUγ_open.measurableSet
  have hrhs_split : ∫⁻ x in A', (ENNReal.ofReal C₁ + ENNReal.ofReal C₂ *
      ENNReal.ofReal (max (pucciMin lam Lam (hessianMatrix u x)) 0) ^ n) ∂volume ≤
      ENNReal.ofReal C₁ * volume ({x ∈ ball 0 1 | u x ≤ 1}) +
        ENNReal.ofReal C₂ * ENNReal.ofReal (δ ^ n) := by
    rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hlp_pow : ∫⁻ x in A',
        ENNReal.ofReal (max (pucciMin lam Lam (hessianMatrix u x)) 0) ^ n ∂volume ≤
        ENNReal.ofReal (δ ^ n) :=
      calc _ ≤ (eLpNorm (fun x => max (pucciMin lam Lam (hessianMatrix u x)) 0)
                (ENNReal.ofReal (n : ℝ)) (volume.restrict Uγ)) ^ n :=
            setLIntegral_pow_le_eLpNorm_pow hUγ_open.measurableSet (fun _ hx => hx.1 : A' ⊆ Uγ)
              (fun _ _ => le_max_right _ _) hmeas_pucci
        _ ≤ (ENNReal.ofReal δ) ^ n := pow_le_pow_left' hlp n
        _ = ENNReal.ofReal (δ ^ n) := (ENNReal.ofReal_pow hδ_pos.le n).symm
    exact add_le_add (by gcongr; exact fun _ hx => ⟨hx.1.1, hx.2.1⟩) (by gcongr)
  have hδ_pow : C₂ * δ ^ n ≤ V / 2 := by
    have hpow : δ ^ n ≤ V / (2 * C₂) :=
      calc δ ^ n ≤ ((V / (2 * C₂)) ^ ((n : ℝ)⁻¹)) ^ n :=
            pow_le_pow_left₀ hδ_pos.le (min_le_right _ _) n
        _ = ((V / (2 * C₂)) ^ ((n : ℝ)⁻¹)) ^ (n : ℝ) := (Real.rpow_natCast _ n).symm
        _ = (V / (2 * C₂)) ^ ((n : ℝ)⁻¹ * (n : ℝ)) := (Real.rpow_mul (by positivity) _ _).symm
        _ = V / (2 * C₂) := by
            rw [inv_mul_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne n)), Real.rpow_one]
    calc C₂ * δ ^ n ≤ C₂ * (V / (2 * C₂)) := mul_le_mul_of_nonneg_left hpow hC₂_pos.le
      _ = V / 2 := by field_simp [hC₂_pos.ne']
  have hcomb : ENNReal.ofReal V ≤
      ENNReal.ofReal C₁ * volume ({x ∈ ball 0 1 | u x ≤ 1}) + ENNReal.ofReal (V / 2) :=
    calc ENNReal.ofReal V
        ≤ ENNReal.ofReal C₁ * volume ({x ∈ ball 0 1 | u x ≤ 1}) +
            ENNReal.ofReal C₂ * ENNReal.ofReal (δ ^ n) := harea.trans hrhs_split
      _ = ENNReal.ofReal C₁ * volume ({x ∈ ball 0 1 | u x ≤ 1}) +
            ENNReal.ofReal (C₂ * δ ^ n) := by rw [← ENNReal.ofReal_mul hC₂_pos.le]
      _ ≤ ENNReal.ofReal C₁ * volume ({x ∈ ball 0 1 | u x ≤ 1}) +
            ENNReal.ofReal (V / 2) := by gcongr
  have hhalf : ENNReal.ofReal (V / 2) ≤ ENNReal.ofReal C₁ * volume ({x ∈ ball 0 1 | u x ≤ 1}) := by
    have hV_split : ENNReal.ofReal V = ENNReal.ofReal (V / 2) + ENNReal.ofReal (V / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    rw [hV_split] at hcomb
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 hcomb
  have hfinal : ENNReal.ofReal (V / (2 * C₁)) ≤ volume ({x ∈ ball 0 1 | u x ≤ 1}) := by
    rw [← ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hC₁_pos).ne' ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal C₁ * ENNReal.ofReal (V / (2 * C₁))
        = ENNReal.ofReal (C₁ * (V / (2 * C₁))) := (ENNReal.ofReal_mul hC₁_pos.le).symm
      _ = ENNReal.ofReal (V / 2) := by congr 1; field_simp [hC₁_pos.ne']
      _ ≤ ENNReal.ofReal C₁ * volume ({x ∈ ball 0 1 | u x ≤ 1}) := hhalf
  exact le_trans (ENNReal.ofReal_le_ofReal (min_le_right _ _)) hfinal

/-- **Lemma 4.3 (`lem:abp_deg2`)**: Given `0 < λ ≤ Λ` and `μ ∈ (0, 1/2)`, there exist
`δ, η ∈ (0, 1)` such that for `γ ∈ [0, μ/2]`, `u ∈ C¹(B₁) ∩ C²({|∇u| > γ} ∩ B₁)` with
`u ≥ φ₀¹` on `B₁`, and nonnegative `f : B₁ → ℝ` with `‖f‖_{L^n(B₁)} ≤ δ` and `𝒫⁻_{λ,Λ}(D²u) ≤ f`
on `{|∇u| > γ} ∩ B₁`, touching `φ₀¹` in `\overline{B_{1-μ}} \setminus B_μ` gives
`|{u ≤ 1} ∩ B₁| ≥ η`. -/
theorem measure_estimate_deg_large_grad [NeZero n] {lam Lam μ : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hμ0 : 0 < μ) (hμ1 : μ < 1 / 2) :
    ∃ δ η : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < η ∧ η < 1 ∧
      ∀ γ ∈ Set.Icc (0 : ℝ) (μ / 2), ∀ u f : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ 1 u (ball 0 1) → ContDiffOn ℝ 2 u ({x ∈ ball 0 1 | γ < ‖gradient u x‖}) →
        (∀ x ∈ ball 0 1, paraboloid 1 0 x ≤ u x) → (∀ x ∈ ball 0 1, 0 ≤ f x) →
        eLpNorm f (ENNReal.ofReal n) (volume.restrict (ball 0 1)) ≤ ENNReal.ofReal δ →
        (∀ x ∈ ball 0 1, γ < ‖gradient u x‖ → pucciMin lam Lam (hessianMatrix u x) ≤ f x) →
        (∃ x₀ ∈ closedBall 0 (1 - μ) \ ball 0 μ, u x₀ = paraboloid 1 0 x₀) →
        ENNReal.ofReal η ≤ volume ({x ∈ ball 0 1 | u x ≤ 1}) := by
  obtain ⟨δ, η, hδ0, hδ1, hη0, hη1, hdeg⟩ :=
    measure_estimate_deg_large_grad_pucci (n := n) hlam hlamLam hμ0 hμ1
  exact ⟨δ, η, hδ0, hδ1, hη0, hη1,
    fun γ hγ u f hu_c1 hu_c2 hu_ge hf_nn hf_lp hpucci htouch =>
      hdeg γ hγ u hu_c1 hu_c2 hu_ge
        (eLpNorm_pucciMin_pos_le_of_f hlam hlamLam hu_c1 hu_c2 hf_nn hf_lp hpucci) htouch⟩

/-- **Counterexample to literal Lemma 4.3 (`lem:abp_deg2`)**: Reading
`A_{\{0\}}^1 \cap (\overline{B_{1-\mu}} \setminus B_\mu) \neq \emptyset` literally with
`u ≥ φ₀¹` (without exact touching `\inf_{B₁}(u - φ₀¹) = 0`) fails for every valid parameter
tuple, as witnessed by `u(x) = φ₀¹(x) + 2` and `f ≡ 0`. -/
theorem measure_estimate_deg_large_grad_literal_counterexample [NeZero n]
    {lam Lam μ δ η γ : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hμ0 : 0 < μ) (hμ1 : μ < 1 / 2) (_hδ : 0 ≤ δ) (hη : 0 < η)
    (_hγ0 : 0 ≤ γ) (_hγ : γ ≤ μ / 2) :
    ∃ u f : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 1 u (ball 0 1) ∧
      ContDiffOn ℝ 2 u ({x ∈ ball 0 1 | γ < ‖gradient u x‖}) ∧
      (∀ x ∈ ball 0 1, paraboloid 1 0 x ≤ u x) ∧
      (∀ x ∈ ball 0 1, 0 ≤ f x) ∧
      eLpNorm f (ENNReal.ofReal n) (volume.restrict (ball 0 1)) ≤ ENNReal.ofReal δ ∧
      (∀ x ∈ ball 0 1, pucciMin lam Lam (hessianMatrix u x) ≤ f x) ∧
      (contactSet u 1 {0} ∩ (closedBall 0 (1 - μ) \ ball 0 μ)).Nonempty ∧
      volume ({x ∈ ball 0 1 | u x ≤ 1}) < ENNReal.ofReal η := by
  let u : EuclideanSpace ℝ (Fin n) → ℝ := fun x => paraboloid 1 0 x + 2
  let f : EuclideanSpace ℝ (Fin n) → ℝ := 0
  have hu_smooth : ContDiff ℝ ⊤ u := (contDiff_paraboloid 1 0).add contDiff_const
  have hu_c1 : ContDiffOn ℝ 1 u (ball 0 1) := (hu_smooth.of_le le_top).contDiffOn
  have hu_c2 : ContDiffOn ℝ 2 u ({x ∈ ball 0 1 | γ < ‖gradient u x‖}) :=
    (hu_smooth.of_le le_top).contDiffOn
  have hhess : ∀ x : EuclideanSpace ℝ (Fin n),
      hessianMatrix u x = (-1 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := fun x => by
    have hfd : fderiv ℝ u = fderiv ℝ (paraboloid 1 0) :=
      funext fun z => fderiv_add_const 2
    rw [← hessianMatrix_paraboloid 1 0 x]
    ext i j; simp [hessianMatrix_apply, hfd]
  have hpucci_le : pucciMin lam Lam ((-1 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) ≤ 0 := by
    have hsymm : ((-1 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).IsSymm := Matrix.isSymm_one.smul (-1)
    have hle0 : (-1 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ 0 := by
      rw [Matrix.le_iff, zero_sub, neg_smul, neg_neg, one_smul]
      exact Matrix.PosSemidef.one
    calc pucciMin lam Lam ((-1 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
        ≤ pucciMin lam Lam 0 := by
            refine pucciMin_mono_of_le hlam.le hlamLam ?_
            rw [coefficientSymmetricPart_eq_self_of_isSymm hsymm,
              coefficientSymmetricPart_eq_self_of_isSymm Matrix.isSymm_zero]
            exact hle0
      _ = 0 := pucciMin_zero lam Lam
  let x_ann : EuclideanSpace ℝ (Fin n) := μ • degStdE0
  have hx_norm : ‖x_ann‖ = μ := by
    simp [x_ann, norm_smul, norm_degStdE0, Real.norm_of_nonneg hμ0.le]
  have hx_ball : x_ann ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [mem_ball_zero_iff, hx_norm]; linarith
  have hx_ann : x_ann ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 - μ) \ ball 0 μ := by
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff, hx_norm]; linarith
    · rw [mem_ball_zero_iff, hx_norm, not_lt]
  have hx_contact : x_ann ∈ contactSet u 1 {0} := by
    rw [mem_contactSet_iff]
    refine ⟨0, mem_singleton 0, hx_ball, fun z _ => ?_⟩
    dsimp only [u]; linarith
  have hempty : {x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 | u x ≤ 1} = ∅ := by
    ext x
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
    intro hx
    rw [mem_ball_zero_iff] at hx
    have hsq : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
    dsimp only [u]; rw [paraboloid_def, sub_zero]; linarith
  refine ⟨u, f, hu_c1, hu_c2, fun x _ => by dsimp only [u]; linarith, fun _ _ => le_rfl,
    ?_, ?_, ⟨x_ann, hx_contact, hx_ann⟩, ?_⟩
  · rw [show eLpNorm f (ENNReal.ofReal n) (volume.restrict (ball 0 1)) = 0 from eLpNorm_zero]
    exact zero_le
  · intro x _
    rw [hhess x]; exact hpucci_le
  · rw [hempty, measure_empty]
    exact ENNReal.ofReal_pos.2 hη

end Lemma43

/-! ### Lemma 4.4: Localization When Contact Occurs in the Small-Gradient Region -/

section Lemma44

variable {n : ℕ}

/-- Explicit quantitative form of Lemma 4.4 (`lem:abp_deg3`) with `μ = 1 / 6` and `r = 1 / 12`. -/
theorem localization_deg_small_grad_explicit {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : ContinuousOn u (ball 0 1))
    (hu_ge : ∀ x ∈ ball 0 1, paraboloid 1 0 x ≤ u x)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : ‖x₀‖ = 1 / 12)
    (htouch : ∃ x₁ ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 6),
      u x₁ = paraboloid 1 0 x₁) :
    (∃ x ∈ contactSet u 2 {x₀},
      x ∈ closedBall x₀ (5 / 12) ∧ u x - paraboloid 2 x₀ x ≤ 7 / 144) ∧
    contactSet u 2 {x₀} ⊆ {x ∈ ball 0 1 | u x ≤ 1} ∩ closedBall x₀ (5 / 12) := by
  obtain ⟨x₁, hx₁_cb, hux₁⟩ := htouch
  have hx₁_norm : ‖x₁‖ ≤ 1 / 6 := mem_closedBall_zero_iff.1 hx₁_cb
  have hcb_sub : closedBall x₀ (5 / 12) ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    intro x hx; rw [mem_closedBall, dist_eq_norm] at hx; rw [mem_ball_zero_iff]
    calc ‖x‖ = ‖(x - x₀) + x₀‖ := by abel_nf
      _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ ≤ 5 / 12 + 1 / 12 := by linarith
      _ < 1 := by norm_num
  have hx₁_in_cb : x₁ ∈ closedBall x₀ (5 / 12) := by
    rw [mem_closedBall, dist_eq_norm]
    calc ‖x₁ - x₀‖ ≤ ‖x₁‖ + ‖x₀‖ := norm_sub_le _ _
      _ ≤ 1 / 6 + 1 / 12 := by linarith
      _ ≤ 5 / 12 := by norm_num
  have hval_x₁ : u x₁ - paraboloid 2 x₀ x₁ ≤ 7 / 144 := by
    rw [hux₁, paraboloid_sub_identity, hx₀]
    have hnorm : ‖x₁ - (2 : ℝ) • x₀‖ ≤ 1 / 3 :=
      calc ‖x₁ - (2 : ℝ) • x₀‖ ≤ ‖x₁‖ + ‖(2 : ℝ) • x₀‖ := norm_sub_le _ _
        _ = ‖x₁‖ + 2 * ‖x₀‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        _ ≤ 1 / 6 + 2 * (1 / 12) := by linarith
        _ = 1 / 3 := by norm_num
    nlinarith [norm_nonneg (x₁ - (2 : ℝ) • x₀)]
  have hout : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      z ∉ closedBall x₀ (5 / 12) → 7 / 144 < u z - paraboloid 2 x₀ z := by
    intro z hz hnot
    have hdz : 5 / 12 < ‖z - x₀‖ := by rw [mem_closedBall, dist_eq_norm, not_le] at hnot; exact hnot
    have hnorm : 1 / 3 < ‖z - (2 : ℝ) • x₀‖ := by
      have heq : z - x₀ = (z - (2 : ℝ) • x₀) + x₀ := by module
      have htri : ‖z - x₀‖ ≤ ‖z - (2 : ℝ) • x₀‖ + ‖x₀‖ :=
        calc ‖z - x₀‖ = ‖(z - (2 : ℝ) • x₀) + x₀‖ := congr_arg norm heq
          _ ≤ ‖z - (2 : ℝ) • x₀‖ + ‖x₀‖ := norm_add_le _ _
      linarith
    have hpar : 7 / 144 < paraboloid 1 0 z - paraboloid 2 x₀ z := by
      rw [paraboloid_sub_identity, hx₀]; nlinarith [norm_nonneg (z - (2 : ℝ) • x₀)]
    linarith [hu_ge z hz]
  have hcont : ContinuousOn (fun z => u z - paraboloid 2 x₀ z) (closedBall x₀ (5 / 12)) :=
    (hu_cont.mono hcb_sub).sub (contDiff_paraboloid 2 x₀).continuous.continuousOn
  obtain ⟨x_star, hx_star_cb, hx_star_min⟩ :=
    (isCompact_closedBall x₀ (5 / 12)).exists_isMinOn (nonempty_closedBall.2 (by norm_num)) hcont
  have hx_star_val : u x_star - paraboloid 2 x₀ x_star ≤ 7 / 144 :=
    (hx_star_min hx₁_in_cb).trans hval_x₁
  have hx_star_mem : x_star ∈ contactSet u 2 {x₀} := by
    rw [mem_contactSet_iff]
    refine ⟨x₀, mem_singleton x₀, hcb_sub hx_star_cb, fun z hz => ?_⟩
    by_cases hz_cb : z ∈ closedBall x₀ (5 / 12)
    · exact hx_star_min hz_cb
    · exact hx_star_val.trans (hout z hz hz_cb).le
  refine ⟨⟨x_star, hx_star_mem, hx_star_cb, hx_star_val⟩, ?_⟩
  intro x hx
  rw [mem_contactSet_iff] at hx
  rcases hx with ⟨y₀, hy₀, hx_B1, hx_min⟩
  rw [mem_singleton_iff] at hy₀; subst y₀
  have hval_x : u x - paraboloid 2 x₀ x ≤ 7 / 144 :=
    (hx_min x₁ (hcb_sub hx₁_in_cb)).trans hval_x₁
  have hx_cb : x ∈ closedBall x₀ (5 / 12) := by
    by_contra hnot; linarith [hout x hx_B1 hnot]
  have hux_le1 : u x ≤ 1 := by
    have hpar_np : paraboloid 2 x₀ x ≤ 0 := by rw [paraboloid_def]; nlinarith [sq_nonneg ‖x - x₀‖]
    linarith
  exact ⟨⟨hx_B1, hux_le1⟩, hx_cb⟩

/-- **Lemma 4.4 (`lem:abp_deg3`)**: There exist `μ, r ∈ (0, 1)` with `r + (1 - μ)/2 < 1` such that
for any `u ∈ C(B₁)` with `u ≥ φ₀¹` on `B₁` touching `φ₀¹` in `\overline{B_μ}` and any `x₀` with
`‖x₀‖ = r`, the contact set `A^2_{\{x_0\}}` is nonempty and contained in
`{u ≤ 1} ∩ \overline{B_{(1-μ)/2}(x₀)}`. -/
theorem localization_deg_small_grad :
    ∃ μ r : ℝ, 0 < μ ∧ μ < 1 ∧ 0 < r ∧ r < 1 ∧ r + (1 - μ) / 2 < 1 ∧
      ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
        ContinuousOn u (ball 0 1) →
        (∀ x ∈ ball 0 1, paraboloid 1 0 x ≤ u x) →
        ∀ x₀ : EuclideanSpace ℝ (Fin n), ‖x₀‖ = r →
        (∃ x₁ ∈ closedBall 0 μ, u x₁ = paraboloid 1 0 x₁) →
        (contactSet u 2 {x₀}).Nonempty ∧
          contactSet u 2 {x₀} ⊆ {x ∈ ball 0 1 | u x ≤ 1} ∩ closedBall x₀ ((1 - μ) / 2) := by
  refine ⟨1 / 6, 1 / 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro u hu_cont hu_ge x₀ hx₀ htouch
  have h := localization_deg_small_grad_explicit hu_cont hu_ge hx₀ htouch
  rw [show (1 - (1 / 6 : ℝ)) / 2 = 5 / 12 by norm_num]
  exact ⟨let ⟨x, hx, _⟩ := h.1; ⟨x, hx⟩, h.2⟩

/-- **Counterexample to literal Lemma 4.4 (`lem:abp_deg3`)**: Reading
`A_{\{0\}}^1 \cap \overline{B_\mu} \neq \emptyset` literally with `u ≥ φ₀¹` (without requiring
exact touching `\inf_{B₁}(u - φ₀¹) = 0`) fails for `μ = 1/6`, `r = 1/12`, as witnessed by
`u(x) = φ₀¹(x) + 2`. -/
theorem localization_deg_small_grad_literal_counterexample
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : ‖x₀‖ = 1 / 12) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContinuousOn u (ball 0 1) ∧
      (∀ x ∈ ball 0 1, paraboloid 1 0 x ≤ u x) ∧
      (contactSet u 1 {0} ∩ closedBall 0 (1 / 6)).Nonempty ∧
      (contactSet u 2 {x₀}).Nonempty ∧
      ¬ contactSet u 2 {x₀} ⊆
        {x ∈ ball 0 1 | u x ≤ 1} ∩ closedBall x₀ ((1 - (1 / 6 : ℝ)) / 2) := by
  let u : EuclideanSpace ℝ (Fin n) → ℝ := fun x => paraboloid 1 0 x + 2
  have hu_cont : ContinuousOn u (ball 0 1) :=
    ((contDiff_paraboloid 1 0).continuous.add continuous_const).continuousOn
  have h0_contact : (0 : EuclideanSpace ℝ (Fin n)) ∈ contactSet u 1 {0} := by
    rw [mem_contactSet_iff]
    refine ⟨0, mem_singleton 0, mem_ball_self one_pos, fun z _ => ?_⟩
    dsimp only [u]; linarith
  let p : EuclideanSpace ℝ (Fin n) := (2 : ℝ) • x₀
  have hp_ball : p ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [mem_ball_zero_iff]
    simp only [p, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hx₀]
    norm_num
  have hp_contact : p ∈ contactSet u 2 {x₀} := by
    rw [mem_contactSet_iff]
    refine ⟨x₀, mem_singleton x₀, hp_ball, fun z _ => ?_⟩
    dsimp only [u]
    have hp_sub : paraboloid 1 0 p - paraboloid 2 x₀ p = -‖x₀‖ ^ 2 := by
      rw [paraboloid_sub_identity]; simp [p]
    have hz_sub := paraboloid_sub_identity x₀ z
    have hsq : 0 ≤ (1 / 2 : ℝ) * ‖z - (2 : ℝ) • x₀‖ ^ 2 := by positivity
    linarith
  have hp_gt : 1 < u p := by
    dsimp only [u, p]; rw [paraboloid_def, sub_zero, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hx₀]
    norm_num
  refine ⟨u, hu_cont, fun x _ => by dsimp only [u]; linarith,
    ⟨0, h0_contact, mem_closedBall_self (by norm_num)⟩, ⟨p, hp_contact⟩, ?_⟩
  intro hsub
  exact not_le_of_gt hp_gt (hsub hp_contact).1.2

end Lemma44

/-! ### Lemma 4.2: Mooney's Dyadic Selection Proof of the Degenerate Measure Estimate -/

section Lemma42

variable {n : ℕ}

private noncomputable def dyadicIndexOf (x : EuclideanSpace ℝ (Fin n)) (k : ℕ) : Fin n → ℕ :=
  fun i => ⌊(x.ofLp i + 1 / 2) * (2 : ℝ) ^ k⌋₊

private lemma dyadicIndexOf_lt {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ openCube 0 1) (k : ℕ)
    (i : Fin n) : dyadicIndexOf x k i < 2 ^ k := by
  rw [mem_openCube_iff] at hx
  have hi := abs_lt.1 (by simpa using hx i)
  have hpos_i : 0 ≤ x.ofLp i + 1 / 2 := by linarith [hi.1]
  have hlt : (x.ofLp i + 1 / 2) * (2 : ℝ) ^ k < ((2 ^ k : ℕ) : ℝ) := by
    push_cast; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
  exact (Nat.floor_lt (by positivity)).2 hlt

private lemma mem_dyadicClosedCube_dyadicIndexOf {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ openCube 0 1) (k : ℕ) : x ∈ dyadicClosedCube k (dyadicIndexOf x k) := by
  rw [mem_openCube_iff] at hx; rw [mem_dyadicClosedCube_iff]
  intro i
  have hi := abs_lt.1 (by simpa using hx i)
  have hpos_i : 0 ≤ x.ofLp i + 1 / 2 := by linarith [hi.1]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hfl := Nat.floor_le (mul_nonneg hpos_i h2pos.le)
  have hlt := Nat.lt_floor_add_one ((x.ofLp i + 1 / 2) * (2 : ℝ) ^ k)
  dsimp only [dyadicIndexOf]
  exact ⟨by linarith [(div_le_iff₀ h2pos).2 hfl], by linarith [(le_div_iff₀ h2pos).2 hlt.le]⟩

private lemma dyadicParent_dyadicIndexOf {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ openCube 0 1)
    (k : ℕ) : dyadicParent (dyadicIndexOf x (k + 1)) = dyadicIndexOf x k := by
  rw [mem_openCube_iff] at hx
  ext i; rw [dyadicParent_apply]
  have hi := abs_lt.1 (by simpa using hx i)
  have hpos_i : 0 ≤ x.ofLp i + 1 / 2 := by linarith [hi.1]
  set a : ℝ := (x.ofLp i + 1 / 2) * (2 : ℝ) ^ k
  have ha : 0 ≤ a := mul_nonneg hpos_i (by positivity)
  change ⌊(x.ofLp i + 1 / 2) * (2 : ℝ) ^ (k + 1)⌋₊ / 2 = ⌊a⌋₊
  rw [show (x.ofLp i + 1 / 2) * (2 : ℝ) ^ (k + 1) = 2 * a by rw [pow_succ]; ring]
  have hlo : 2 * ⌊a⌋₊ ≤ ⌊2 * a⌋₊ := Nat.le_floor (by push_cast; linarith [Nat.floor_le ha])
  have hhi : ⌊2 * a⌋₊ < 2 * ⌊a⌋₊ + 2 :=
    (Nat.floor_lt (by positivity)).2 (by push_cast; linarith [Nat.lt_floor_add_one a])
  omega

/-- Inductive step of Mooney's dyadic selection on `B_{3√n}`: if a generation-`k` cube has a
paraboloid contact in `\overline{B_{5/6 R_k}}` and is not selected in the annulus, every child
cube inherits a contact point at generation `k + 1`. -/
private lemma mooney_contact_step [NeZero n] {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv_cont : ContinuousOn v (ball 0 (3 * Real.sqrt n)))
    {k : ℕ} {m : Fin n → ℕ} (hm : ∀ i, m i < 2 ^ (k + 1))
    {c : ℝ} (hc_le : c ≤ 1 / 2 + (7 * (n : ℝ) / 8) * (1 - (1 / 2 : ℝ) ^ k))
    (hge : ∀ y ∈ ball (dyadicCenter k (dyadicParent m)) (3 * Real.sqrt n / (2 : ℝ) ^ k),
      paraboloid ((2 : ℝ) ^ k) (dyadicCenter k (dyadicParent m)) y + c ≤ v y)
    {y₀ : EuclideanSpace ℝ (Fin n)}
    (hy₀_in : y₀ ∈ ball (dyadicCenter k (dyadicParent m))
      (1 / 6 * (3 * Real.sqrt n / (2 : ℝ) ^ k)))
    (hvy₀ : v y₀ = paraboloid ((2 : ℝ) ^ k) (dyadicCenter k (dyadicParent m)) y₀ + c) :
    ∃ c' : ℝ, c' ≤ 1 / 2 + (7 * (n : ℝ) / 8) * (1 - (1 / 2 : ℝ) ^ (k + 1)) ∧
      (∀ y ∈ ball (dyadicCenter (k + 1) m) (3 * Real.sqrt n / (2 : ℝ) ^ (k + 1)),
        paraboloid ((2 : ℝ) ^ (k + 1)) (dyadicCenter (k + 1) m) y + c' ≤ v y) ∧
      ∃ y₁ ∈ closedBall (dyadicCenter (k + 1) m)
        (5 / 6 * (3 * Real.sqrt n / (2 : ℝ) ^ (k + 1))),
        v y₁ = paraboloid ((2 : ℝ) ^ (k + 1)) (dyadicCenter (k + 1) m) y₁ + c' := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (NeZero.pos n)
  set R₀ : ℝ := 3 * Real.sqrt n
  set x_k := dyadicCenter k (dyadicParent m)
  set x_next := dyadicCenter (k + 1) m
  set r_k : ℝ := R₀ / (2 : ℝ) ^ k
  set r_next : ℝ := R₀ / (2 : ℝ) ^ (k + 1)
  have hrk_pos : 0 < r_k := by positivity
  have hrnext_eq : r_next = r_k / 2 := by dsimp only [r_next, r_k]; rw [pow_succ]; ring
  set a_k : ℝ := ((2 : ℝ) ^ k * r_k ^ 2)⁻¹
  have hpos_2kr : 0 < (2 : ℝ) ^ k * r_k ^ 2 := by positivity
  let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z => r_k • z + x_k
  have hφ_ball : φ '' ball 0 1 = ball x_k r_k := by simpa [φ] using image_affine_ball x_k hrk_pos 1
  have hball_sub_R₀ : ball x_k r_k ⊆ ball 0 R₀ := by
    have heq : r_k = 3 * (1 / (2 : ℝ) ^ k) * Real.sqrt n := by dsimp only [r_k, R₀]; ring
    rw [heq]; exact dyadic_ball_subset_big_ball (dyadicParent_lt hm)
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun z => a_k * (v (φ z) - c)
  have hw_cont : ContinuousOn w (ball 0 1) :=
    continuousOn_const.mul ((hv_cont.comp ((continuous_id.const_smul r_k).add
      continuous_const).continuousOn (fun z hz => hball_sub_R₀ (hφ_ball ▸ ⟨z, hz, rfl⟩))).sub
      continuousOn_const)
  have hw_ge : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, paraboloid 1 0 z ≤ w z := fun z hz => by
    have hy := hge (φ z) (hφ_ball ▸ ⟨z, hz, rfl⟩)
    have hpar : paraboloid ((2 : ℝ) ^ k) x_k (φ z) =
        ((2 : ℝ) ^ k * r_k ^ 2) * paraboloid 1 0 z := by
      simp only [paraboloid_def, φ, add_sub_cancel_right, sub_zero, norm_smul,
        Real.norm_of_nonneg hrk_pos.le, mul_pow]; ring
    rw [hpar] at hy
    have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right hy c) (inv_nonneg.2 hpos_2kr.le)
    rw [add_sub_cancel_right, inv_mul_cancel_left₀ hpos_2kr.ne'] at hmul
    exact hmul
  let z₀ : EuclideanSpace ℝ (Fin n) := r_k⁻¹ • (x_next - x_k)
  have hz₀_norm : ‖z₀‖ = 1 / 12 := by
    dsimp only [z₀]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hrk_pos.le), ← dist_eq_norm,
      dyadicCenter_child_dist k m]
    dsimp only [r_k, R₀]
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    have hsq : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 hn_pos).ne'
    rw [pow_add]; field_simp [h2k, hsq]; norm_num
  have htouch_w : ∃ z₁ ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 6),
      w z₁ = paraboloid 1 0 z₁ := by
    refine ⟨r_k⁻¹ • (y₀ - x_k), ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hrk_pos.le)]
      have hy_lt : ‖y₀ - x_k‖ < 1 / 6 * r_k := by simpa [mem_ball, dist_eq_norm] using hy₀_in
      calc r_k⁻¹ * ‖y₀ - x_k‖ ≤ r_k⁻¹ * (1 / 6 * r_k) :=
            mul_le_mul_of_nonneg_left hy_lt.le (inv_nonneg.2 hrk_pos.le)
        _ = 1 / 6 := by field_simp [hrk_pos.ne']
    · have hφz : φ (r_k⁻¹ • (y₀ - x_k)) = y₀ := by simp [φ, smul_smul, hrk_pos.ne']
      dsimp only [w]; rw [hφz, hvy₀, add_sub_cancel_right]
      simp only [paraboloid_def, sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hrk_pos.le),
        mul_pow, a_k]
      have hpos : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [hrk_pos.ne', hpos]
  obtain ⟨⟨z_star, hz_star_mem, hz_star_cb, hz_star_val⟩, _⟩ :=
    localization_deg_small_grad_explicit hw_cont hw_ge hz₀_norm htouch_w
  rw [mem_contactSet_iff] at hz_star_mem
  rcases hz_star_mem with ⟨y', hy', _, hz_star_min⟩
  rw [mem_singleton_iff] at hy'; rcases hy' with rfl
  set m_star : ℝ := w z_star - paraboloid 2 z₀ z_star
  set c_next : ℝ := c + ((2 : ℝ) ^ k * r_k ^ 2) * m_star
  have h2krk2 : (2 : ℝ) ^ k * r_k ^ 2 = 9 * (n : ℝ) / (2 : ℝ) ^ k := by
    dsimp only [r_k, R₀]; rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; field_simp; ring
  have hc_next_le : c_next ≤ 1 / 2 + (7 * (n : ℝ) / 8) * (1 - (1 / 2 : ℝ) ^ (k + 1)) := by
    have hbump : ((2 : ℝ) ^ k * r_k ^ 2) * m_star ≤ (7 * (n : ℝ) / 8) * (1 / 2 : ℝ) ^ (k + 1) := by
      rw [h2krk2, one_div_pow, pow_succ, one_div]
      have h1 := mul_le_mul_of_nonneg_left hz_star_val
        (by positivity : 0 ≤ 9 * (n : ℝ) / (2 : ℝ) ^ k)
      have h2 : (9 * (n : ℝ) / (2 : ℝ) ^ k) * (7 / 144) =
          (7 * (n : ℝ) / 8) * (((2 : ℝ) ^ k * 2)⁻¹) := by
        have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
        field_simp [h2k]; ring
      linarith
    have hgeom : (1 - (1 / 2 : ℝ) ^ k) + (1 / 2 : ℝ) ^ (k + 1) = 1 - (1 / 2 : ℝ) ^ (k + 1) := by
      rw [pow_succ]; ring
    dsimp only [c_next]; nlinarith
  have hpar_next : ∀ z : EuclideanSpace ℝ (Fin n),
      paraboloid ((2 : ℝ) ^ (k + 1)) x_next (φ z) =
        ((2 : ℝ) ^ k * r_k ^ 2) * paraboloid 2 z₀ z := fun z => by
    have hdiff : φ z - x_next = r_k • (z - z₀) := by
      simp only [φ, z₀, smul_sub, smul_smul, mul_inv_cancel₀ hrk_pos.ne', one_smul]; abel
    simp only [paraboloid_def, hdiff, norm_smul, Real.norm_of_nonneg hrk_pos.le, mul_pow, pow_succ]
    ring
  have hball_sub_parent : ball x_next r_next ⊆ ball x_k r_k := fun y hy => by
    rw [mem_ball, dist_eq_norm] at hy ⊢
    have hdist : ‖x_next - x_k‖ = r_k / 12 := by
      rw [← dist_eq_norm, dyadicCenter_child_dist k m]; dsimp only [r_k, R₀]
      rw [pow_add]; field_simp; norm_num
    calc ‖y - x_k‖ = ‖(y - x_next) + (x_next - x_k)‖ := by abel_nf
      _ ≤ ‖y - x_next‖ + ‖x_next - x_k‖ := norm_add_le _ _
      _ < r_next + r_k / 12 := by linarith
      _ < r_k := by linarith
  refine ⟨c_next, hc_next_le, fun y hy => ?_, φ z_star, ?_, ?_⟩
  · have hy_p := hball_sub_parent hy
    have hz_mem : r_k⁻¹ • (y - x_k) ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hrk_pos.le)]
      rw [mem_ball, dist_eq_norm] at hy_p
      calc r_k⁻¹ * ‖y - x_k‖ < r_k⁻¹ * r_k := mul_lt_mul_of_pos_left hy_p (inv_pos.2 hrk_pos)
        _ = 1 := inv_mul_cancel₀ hrk_pos.ne'
    have hφz : φ (r_k⁻¹ • (y - x_k)) = y := by simp [φ, smul_smul, hrk_pos.ne']
    have hmul := mul_le_mul_of_nonneg_left (hz_star_min _ hz_mem) hpos_2kr.le
    have hw_mul : ((2 : ℝ) ^ k * r_k ^ 2) * w (r_k⁻¹ • (y - x_k)) = v y - c := by
      dsimp only [w, a_k]; rw [hφz, mul_inv_cancel_left₀ hpos_2kr.ne']
    have hpar_y : paraboloid ((2 : ℝ) ^ (k + 1)) x_next y =
        ((2 : ℝ) ^ k * r_k ^ 2) * paraboloid 2 z₀ (r_k⁻¹ • (y - x_k)) := by
      have := hpar_next (r_k⁻¹ • (y - x_k)); rwa [hφz] at this
    dsimp only [c_next, m_star]; rw [hpar_y]; linarith
  · rw [mem_closedBall, dist_eq_norm]
    have hdiff : φ z_star - x_next = r_k • (z_star - z₀) := by
      simp only [φ, z₀, smul_sub, smul_smul, mul_inv_cancel₀ hrk_pos.ne', one_smul]; abel
    rw [hdiff, norm_smul, Real.norm_of_nonneg hrk_pos.le]
    have hz_le : ‖z_star - z₀‖ ≤ 5 / 12 := by simpa [mem_closedBall, dist_eq_norm] using hz_star_cb
    calc r_k * ‖z_star - z₀‖ ≤ r_k * (5 / 12) := mul_le_mul_of_nonneg_left hz_le hrk_pos.le
      _ = 5 / 6 * r_next := by rw [hrnext_eq]; ring
  · have hw_mul : ((2 : ℝ) ^ k * r_k ^ 2) * w z_star = v (φ z_star) - c := by
      dsimp only [w, a_k]; rw [mul_inv_cancel_left₀ hpos_2kr.ne']
    rw [hpar_next z_star]; dsimp only [c_next, m_star]; linarith

/-- Selected-cube density estimate inside Mooney's proof of Lemma 4.2 via rescaled Lemma 4.3. -/
private lemma mooney_selected_density [NeZero n] {lam Lam δ₀ η₀ γ_v c : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (_hδ₀0 : 0 < δ₀) (hη₀0 : 0 < η₀)
    (h43 : ∀ γ ∈ Set.Icc (0 : ℝ) ((1 / 6 : ℝ) / 2), ∀ w : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 1 w (ball 0 1) → ContDiffOn ℝ 2 w ({x ∈ ball 0 1 | γ < ‖gradient w x‖}) →
      (∀ x ∈ ball 0 1, paraboloid 1 0 x ≤ w x) →
      eLpNorm (fun x => max (pucciMin lam Lam (hessianMatrix w x)) 0) (ENNReal.ofReal n)
        (volume.restrict ({x ∈ ball 0 1 | γ < ‖gradient w x‖})) ≤ ENNReal.ofReal δ₀ →
      (∃ x₀ ∈ closedBall 0 (1 - 1 / 6) \ ball 0 (1 / 6), w x₀ = paraboloid 1 0 x₀) →
      ENNReal.ofReal η₀ ≤ volume ({x ∈ ball 0 1 | w x ≤ 1}))
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hγv0 : 0 ≤ γ_v) (hγv_le : γ_v ≤ 3 * Real.sqrt n / 12)
    (hv_c1 : ContDiffOn ℝ 1 v (ball 0 (3 * Real.sqrt n)))
    (hv_c2 : ContDiffOn ℝ 2 v ({y ∈ ball 0 (3 * Real.sqrt n) | γ_v < ‖gradient v y‖}))
    (hv_lp : eLpNorm (fun y => max (pucciMin lam Lam (hessianMatrix v y)) 0) (ENNReal.ofReal n)
      (volume.restrict ({y ∈ ball 0 (3 * Real.sqrt n) | γ_v < ‖gradient v y‖})) ≤
      ENNReal.ofReal (3 * Real.sqrt n * δ₀))
    {k : ℕ} {m : Fin n → ℕ} (hm : ∀ i, m i < 2 ^ k)
    (hc_le : c ≤ 1 / 2 + 7 * (n : ℝ) / 8)
    (hge : ∀ y ∈ ball (dyadicCenter k m) (3 * Real.sqrt n / (2 : ℝ) ^ k),
      paraboloid ((2 : ℝ) ^ k) (dyadicCenter k m) y + c ≤ v y)
    {y₀ : EuclideanSpace ℝ (Fin n)}
    (hy₀_ann : y₀ ∈ closedBall (dyadicCenter k m) (5 / 6 * (3 * Real.sqrt n / (2 : ℝ) ^ k)) \
      ball (dyadicCenter k m) (1 / 6 * (3 * Real.sqrt n / (2 : ℝ) ^ k)))
    (hvy₀ : v y₀ = paraboloid ((2 : ℝ) ^ k) (dyadicCenter k m) y₀ + c) :
    ENNReal.ofReal (η₀ / (volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 : ℝ))).toReal) *
        volume (ball (dyadicCenter k m) (3 * Real.sqrt n / (2 : ℝ) ^ k)) ≤
      volume ({y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (3 * Real.sqrt n) |
        v y ≤ 1 / 2 + 79 * (n : ℝ) / 8} ∩
        ball (dyadicCenter k m) (3 * Real.sqrt n / (2 : ℝ) ^ k)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (NeZero.pos n)
  set R₀ : ℝ := 3 * Real.sqrt n
  have hR₀_pos : 0 < R₀ := by positivity
  set V₁ : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 : ℝ))).toReal
  obtain ⟨hV₁_pos, hV₁_eq⟩ := unitBall_vol_pos_and_eq (n := n)
  change 0 < V₁ at hV₁_pos
  set x_k := dyadicCenter k m
  set r_k : ℝ := R₀ / (2 : ℝ) ^ k
  have hrk_pos : 0 < r_k := by positivity
  set a_k : ℝ := ((2 : ℝ) ^ k * r_k ^ 2)⁻¹
  have hak_pos : 0 < a_k := by positivity
  have hak_rk : a_k * r_k = R₀⁻¹ := by
    dsimp only [a_k, r_k]; have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp [hR₀_pos.ne', h2k]
  have h2krk2 : (2 : ℝ) ^ k * r_k ^ 2 = 9 * (n : ℝ) / (2 : ℝ) ^ k := by
    dsimp only [r_k, R₀]; rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; field_simp; ring
  have hball_sub : ball x_k (r_k * 1) ⊆ ball 0 R₀ := by
    rw [mul_one, show r_k = 3 * (1 / (2 : ℝ) ^ k) * Real.sqrt n by dsimp only [r_k, R₀]; ring]
    exact dyadic_ball_subset_big_ball hm
  obtain ⟨hw_c1, hw_c2, hw_lp0⟩ :=
    rescale_deg_pucci (c := c) hlam hlamLam hrk_pos hak_pos hball_sub hv_c1 hv_c2
  let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z => r_k • z + x_k
  have hφ_ball : φ '' ball 0 1 = ball x_k r_k := by simpa [φ] using image_affine_ball x_k hrk_pos 1
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun z => a_k * (v (φ z) - c)
  have hw_ge : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, paraboloid 1 0 z ≤ w z := fun z hz => by
    have hy := hge (φ z) (hφ_ball ▸ ⟨z, hz, rfl⟩)
    have hpar : paraboloid ((2 : ℝ) ^ k) x_k (φ z) =
        ((2 : ℝ) ^ k * r_k ^ 2) * paraboloid 1 0 z := by
      simp only [paraboloid_def, φ, add_sub_cancel_right, sub_zero, norm_smul,
        Real.norm_of_nonneg hrk_pos.le, mul_pow]; ring
    rw [hpar] at hy
    have hpos : 0 < (2 : ℝ) ^ k * r_k ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right hy c) (inv_nonneg.2 hpos.le)
    rw [add_sub_cancel_right, inv_mul_cancel_left₀ hpos.ne'] at hmul; exact hmul
  have hw_lp : eLpNorm (fun z => max (pucciMin lam Lam (hessianMatrix w z)) 0) (ENNReal.ofReal n)
      (volume.restrict ({z ∈ ball 0 1 | (a_k * r_k * γ_v) < ‖gradient w z‖})) ≤ ENNReal.ofReal δ₀ :=
    calc _ ≤ ENNReal.ofReal (a_k * r_k) * ENNReal.ofReal (R₀ * δ₀) :=
            hw_lp0.trans (by gcongr)
      _ = ENNReal.ofReal δ₀ := by
            rw [hak_rk, ← ENNReal.ofReal_mul (inv_nonneg.2 hR₀_pos.le)]
            congr 1; field_simp [hR₀_pos.ne']
  have hγw_mem : a_k * r_k * γ_v ∈ Set.Icc (0 : ℝ) ((1 / 6 : ℝ) / 2) := by
    rw [hak_rk]
    refine ⟨mul_nonneg (inv_nonneg.2 hR₀_pos.le) hγv0, ?_⟩
    calc R₀⁻¹ * γ_v ≤ R₀⁻¹ * (R₀ / 12) := mul_le_mul_of_nonneg_left hγv_le (inv_nonneg.2 hR₀_pos.le)
      _ = (1 / 6 : ℝ) / 2 := by field_simp [hR₀_pos.ne']; norm_num
  have htouch_w : ∃ z₀ ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 - 1 / 6) \ ball 0 (1 / 6),
      w z₀ = paraboloid 1 0 z₀ := by
    refine ⟨r_k⁻¹ • (y₀ - x_k), ⟨?_, ?_⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hrk_pos.le)]
      have hy_le : ‖y₀ - x_k‖ ≤ 5 / 6 * r_k := by
        simpa [mem_closedBall, dist_eq_norm] using hy₀_ann.1
      calc r_k⁻¹ * ‖y₀ - x_k‖ ≤ r_k⁻¹ * (5 / 6 * r_k) :=
            mul_le_mul_of_nonneg_left hy_le (inv_nonneg.2 hrk_pos.le)
        _ = 1 - 1 / 6 := by field_simp [hrk_pos.ne']; ring
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hrk_pos.le), not_lt]
      have hy_ge : 1 / 6 * r_k ≤ ‖y₀ - x_k‖ :=
        not_lt.1 (by simpa [mem_ball, dist_eq_norm] using hy₀_ann.2)
      calc (1 / 6 : ℝ) = r_k⁻¹ * (1 / 6 * r_k) := by field_simp [hrk_pos.ne']
        _ ≤ r_k⁻¹ * ‖y₀ - x_k‖ := mul_le_mul_of_nonneg_left hy_ge (inv_nonneg.2 hrk_pos.le)
    · have hφz : φ (r_k⁻¹ • (y₀ - x_k)) = y₀ := by simp [φ, smul_smul, hrk_pos.ne']
      dsimp only [w]; rw [hφz, hvy₀, add_sub_cancel_right]
      simp only [paraboloid_def, sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hrk_pos.le),
        mul_pow, a_k]
      have hpos : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [hrk_pos.ne', hpos]
  have hw_vol := h43 _ hγw_mem w hw_c1 hw_c2 hw_ge hw_lp htouch_w
  have hpush_sub : φ '' {z ∈ ball 0 1 | w z ≤ 1} ⊆
      {y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R₀ |
        v y ≤ 1 / 2 + 79 * (n : ℝ) / 8} ∩ ball x_k r_k := by
    rintro _ ⟨z, ⟨hz, hwz⟩, rfl⟩
    have hφz_ball : φ z ∈ ball x_k r_k := hφ_ball ▸ ⟨z, hz, rfl⟩
    refine ⟨⟨hball_sub (by simpa using hφz_ball), ?_⟩, hφz_ball⟩
    have hpos : 0 < (2 : ℝ) ^ k * r_k ^ 2 := by positivity
    have hle_c := mul_le_mul_of_nonneg_left hwz hpos.le
    dsimp only [w, a_k] at hle_c; rw [mul_inv_cancel_left₀ hpos.ne', mul_one] at hle_c
    have hterm : 9 * (n : ℝ) / (2 : ℝ) ^ k ≤ 9 * (n : ℝ) :=
      div_le_self (by positivity) (one_le_pow₀ (by norm_num))
    linarith [h2krk2]
  calc ENNReal.ofReal (η₀ / V₁) * volume (ball x_k r_k)
      = ENNReal.ofReal (η₀ / V₁) * (ENNReal.ofReal (r_k ^ n) * ENNReal.ofReal V₁) := by
          rw [volume_ball_eq_pow_mul x_k hrk_pos.le, hV₁_eq]
    _ = ENNReal.ofReal (r_k ^ n) * ENNReal.ofReal η₀ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp [hV₁_pos.ne']
    _ ≤ ENNReal.ofReal (r_k ^ n) * volume ({z ∈ ball 0 1 | w z ≤ 1}) := by gcongr
    _ = volume (φ '' {z ∈ ball 0 1 | w z ≤ 1}) := (volume_image_affine x_k hrk_pos _).symm
    _ ≤ _ := measure_mono hpush_sub

/-- **`(𝒫⁻_{λ,Λ}(D²u))₊` form of Lemma 4.2 (`lem:abp_deg1`, explicit threshold `1 / 12`)**: Given
`0 < λ ≤ Λ`, there exist `δ, θ, η ∈ (0, 1)` and `M ≥ 1` such that any nonnegative
`u ∈ C¹(B₁) ∩ C²({|∇u| > γ} ∩ B₁)` with `γ ∈ [0, 1 / 12]`,
`‖(𝒫⁻_{λ,Λ}(D²u))₊‖_{L^n({|∇u| > γ} ∩ B₁)} ≤ δ`, and `u(0) ≤ θ` satisfies
`|{u ≤ M} ∩ B₁| ≥ η`. -/
theorem measure_estimate_deg_one_twelfth_pucci [NeZero n] {lam Lam : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ δ θ η M : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < θ ∧ θ < 1 ∧ 0 < η ∧ η < 1 ∧ 1 ≤ M ∧
      ∀ γ ∈ Set.Icc (0 : ℝ) (1 / 12 : ℝ),
        ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
          ContDiffOn ℝ 1 u (ball 0 1) →
          ContDiffOn ℝ 2 u ({x ∈ ball 0 1 | γ < ‖gradient u x‖}) →
          (∀ x ∈ ball 0 1, 0 ≤ u x) →
          eLpNorm (fun x => max (pucciMin lam Lam (hessianMatrix u x)) 0)
            (ENNReal.ofReal n)
            (volume.restrict ({x ∈ ball 0 1 | γ < ‖gradient u x‖})) ≤ ENNReal.ofReal δ →
          u 0 ≤ θ →
          ENNReal.ofReal η ≤ volume ({x ∈ ball 0 1 | u x ≤ M}) := by
  obtain ⟨δ₀, η₀, hδ₀0, hδ₀1, hη₀0, _, h43⟩ :=
    measure_estimate_deg_large_grad_pucci (n := n) (μ := 1 / 6) hlam hlamLam
      (by norm_num) (by norm_num)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (NeZero.pos n)
  have hsqn_ge1 : (1 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast NeZero.pos n)
  set R₀ : ℝ := 3 * Real.sqrt n
  have hR₀_ge3 : 3 ≤ R₀ := by dsimp only [R₀]; linarith
  have hR₀_pos : 0 < R₀ := by linarith
  set V₁ : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 : ℝ))).toReal
  have hV₁_vol := volume_ball_pos_and_lt_top (0 : EuclideanSpace ℝ (Fin n)) one_pos
  have hV₁_pos : 0 < V₁ := ENNReal.toReal_pos hV₁_vol.1.ne' hV₁_vol.2.ne
  set M : ℝ := 1 / 2 + 79 * (n : ℝ) / 8
  have hM_ge1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast NeZero.pos n
    dsimp only [M]; linarith
  set η_big : ℝ := min (1 / 2) ((5 : ℝ)⁻¹ ^ n * (η₀ / V₁) / 2)
  have hη_big_pos : 0 < η_big := lt_min (by norm_num) (by positivity)
  set η : ℝ := min (1 / 2) (R₀⁻¹ ^ n * η_big)
  refine ⟨δ₀, 1 / 2, η, M, hδ₀0, hδ₀1, by norm_num, by norm_num,
    lt_min (by norm_num) (by positivity), lt_of_le_of_lt (min_le_left _ _) (by norm_num),
    hM_ge1, ?_⟩
  intro γ hγ u hu_c1 hu_c2 hu_nn hlp hu0
  -- Rescale `u` on `B₁` to `v(y) = 1 * (u (R₀⁻¹ • y + 0) - 0)` on `B_{R₀}`.
  have hball_eq : ball (0 : EuclideanSpace ℝ (Fin n)) (R₀⁻¹ * R₀) ⊆ ball 0 1 := by
    rw [inv_mul_cancel₀ hR₀_pos.ne']
  obtain ⟨hv_c1, hv_c2, hv_lp0⟩ := rescale_deg_pucci (c := 0) hlam hlamLam (inv_pos.2 hR₀_pos)
    one_pos hball_eq hu_c1 hu_c2
  let v : EuclideanSpace ℝ (Fin n) → ℝ := fun y => 1 * (u (R₀⁻¹ • y + 0) - 0)
  let γ_v : ℝ := 1 * R₀⁻¹ * γ
  have hv_nn : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R₀, 0 ≤ v y := fun y hy => by
    simp only [v, one_mul, add_zero, sub_zero]
    exact hu_nn _ (by
      rw [mem_ball_zero_iff] at hy ⊢; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR₀_pos.le)]
      calc R₀⁻¹ * ‖y‖ < R₀⁻¹ * R₀ := mul_lt_mul_of_pos_left hy (inv_pos.2 hR₀_pos)
        _ = 1 := inv_mul_cancel₀ hR₀_pos.ne')
  have hv_lp : eLpNorm (fun y => max (pucciMin lam Lam (hessianMatrix v y)) 0) (ENNReal.ofReal n)
      (volume.restrict ({y ∈ ball 0 R₀ | γ_v < ‖gradient v y‖})) ≤ ENNReal.ofReal (R₀ * δ₀) := by
    calc _ ≤ ENNReal.ofReal (1 * R₀⁻¹) * ENNReal.ofReal δ₀ := hv_lp0.trans (by gcongr)
      _ = ENNReal.ofReal (R₀⁻¹ * δ₀) := by rw [one_mul, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (R₀ * δ₀) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : R₀⁻¹ ≤ R₀ := (inv_le_one_of_one_le₀ (by linarith)).trans (by linarith)
          nlinarith
  have hγv_le : γ_v ≤ R₀ / 12 := by
    dsimp only [γ_v]; rw [one_mul]
    have h1 : R₀⁻¹ ≤ R₀ := (inv_le_one_of_one_le₀ (by linarith)).trans (by linarith)
    nlinarith [hγ.1, hγ.2]
  -- Mooney's dyadic selection on `B_{R₀}`.
  let Idx := Σ k : ℕ, {m : Fin n → ℕ // ∀ i, m i < 2 ^ k}
  let HasContact (k : ℕ) (m : Fin n → ℕ) : Prop :=
    ∃ c ≤ 1 / 2 + (7 * (n : ℝ) / 8) * (1 - (1 / 2 : ℝ) ^ k),
      (∀ y ∈ ball (dyadicCenter k m) (R₀ / (2 : ℝ) ^ k),
        paraboloid ((2 : ℝ) ^ k) (dyadicCenter k m) y + c ≤ v y) ∧
      ∃ y₀ ∈ closedBall (dyadicCenter k m) (5 / 6 * (R₀ / (2 : ℝ) ^ k)),
        v y₀ = paraboloid ((2 : ℝ) ^ k) (dyadicCenter k m) y₀ + c
  let Sel : Set Idx :=
    {p | ∃ c ≤ 1 / 2 + 7 * (n : ℝ) / 8,
      (∀ y ∈ ball (dyadicCenter p.1 p.2.1) (R₀ / (2 : ℝ) ^ p.1),
        paraboloid ((2 : ℝ) ^ p.1) (dyadicCenter p.1 p.2.1) y + c ≤ v y) ∧
      ∃ y₀ ∈ closedBall (dyadicCenter p.1 p.2.1) (5 / 6 * (R₀ / (2 : ℝ) ^ p.1)) \
          ball (dyadicCenter p.1 p.2.1) (1 / 6 * (R₀ / (2 : ℝ) ^ p.1)),
        v y₀ = paraboloid ((2 : ℝ) ^ p.1) (dyadicCenter p.1 p.2.1) y₀ + c}
  have hbase : ∀ m : Fin n → ℕ, (∀ i, m i < 2 ^ 0) → HasContact 0 m := fun m hm => by
    have hctr := dyadicCenter_zero m hm
    have hcb_sub : closedBall (0 : EuclideanSpace ℝ (Fin n)) (5 / 6 * R₀) ⊆ ball 0 R₀ :=
      closedBall_subset_ball (by linarith)
    obtain ⟨y₀, hy₀_cb, hy₀_min⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (5 / 6 * R₀)).exists_isMinOn
        (nonempty_closedBall.2 (by positivity))
        ((hv_c1.continuousOn.mono hcb_sub).sub (contDiff_paraboloid 1 0).continuous.continuousOn)
    set c₀ : ℝ := v y₀ - paraboloid 1 0 y₀
    have hc₀_le : c₀ ≤ 1 / 2 :=
      (hy₀_min (mem_closedBall_self (by positivity))).trans
        (by simpa [v, paraboloid_def] using hu0)
    refine ⟨c₀, by rw [pow_zero, sub_self, mul_zero, add_zero]; exact hc₀_le, ?_, ?_⟩
    · rw [hctr, pow_zero, div_one]; intro y hy
      by_cases hy_cb : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (5 / 6 * R₀)
      · have hmin : v y₀ - paraboloid 1 0 y₀ ≤ v y - paraboloid 1 0 y := hy₀_min hy_cb
        dsimp only [c₀]; linarith
      · rw [mem_closedBall_zero_iff, not_le] at hy_cb
        have hpar : paraboloid 1 0 y < -(1 / 2) := by
          rw [paraboloid_def, sub_zero]
          have hsq : (5 / 6 * R₀) ^ 2 < ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
          nlinarith
        linarith [hv_nn y hy]
    · rw [hctr, pow_zero, div_one]; exact ⟨y₀, hy₀_cb, by dsimp only [c₀]; ring⟩
  let U_cov : Set (EuclideanSpace ℝ (Fin n)) := ⋃ p ∈ Sel, dyadicClosedCube p.1 p.2.1
  have hQ1_sub_R₀ : openCube (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ ball 0 R₀ := fun x hx => by
    have h1 := closedCube_subset_closedBall (0 : EuclideanSpace ℝ (Fin n)) zero_le_one
      (openCube_subset_closedCube 0 1 hx)
    rw [mem_closedBall_zero_iff] at h1; rw [mem_ball_zero_iff]
    dsimp only [R₀]; linarith [Real.sqrt_pos.2 hn_pos]
  have huncov_sub : openCube (0 : EuclideanSpace ℝ (Fin n)) 1 \ U_cov ⊆
      {y ∈ ball 0 R₀ | v y ≤ M} := by
    intro x ⟨hxQ, hxnot⟩
    refine ⟨hQ1_sub_R₀ hxQ, ?_⟩
    have hcontact : ∀ k : ℕ, HasContact k (dyadicIndexOf x k) := fun k => by
      induction k with
      | zero => exact hbase _ (dyadicIndexOf_lt hxQ 0)
      | succ k ih =>
        have hpar := dyadicParent_dyadicIndexOf hxQ k
        have ih' : HasContact k (dyadicParent (dyadicIndexOf x (k + 1))) := hpar.symm ▸ ih
        rcases ih' with ⟨c, hc_le, hge, y₀, hy₀_cb, hvy₀⟩
        have hc_ub : c ≤ 1 / 2 + 7 * (n : ℝ) / 8 := by
          have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
          nlinarith
        have hy₀_in : y₀ ∈ ball (dyadicCenter k (dyadicParent (dyadicIndexOf x (k + 1))))
            (1 / 6 * (R₀ / (2 : ℝ) ^ k)) := by
          by_contra hnot
          apply hxnot
          refine mem_iUnion₂.2 ⟨⟨k, ⟨dyadicParent (dyadicIndexOf x (k + 1)),
            dyadicParent_lt (dyadicIndexOf_lt hxQ (k + 1))⟩⟩,
            ⟨c, hc_ub, hge, y₀, ⟨hy₀_cb, hnot⟩, hvy₀⟩, ?_⟩
          change x ∈ dyadicClosedCube k (dyadicParent (dyadicIndexOf x (k + 1)))
          rw [hpar]; exact mem_dyadicClosedCube_dyadicIndexOf hxQ k
        exact mooney_contact_step hv_c1.continuousOn (dyadicIndexOf_lt hxQ (k + 1))
          hc_le hge hy₀_in hvy₀
    have hex_seq : ∀ k : ℕ, ∃ y : EuclideanSpace ℝ (Fin n),
        dist y x ≤ R₀ / (2 : ℝ) ^ k ∧ v y ≤ M := fun k => by
      obtain ⟨c, hc_le, _, y_k, hyk_cb, hvyk⟩ := hcontact k
      refine ⟨y_k, ?_, ?_⟩
      · have hd1 : dist y_k (dyadicCenter k (dyadicIndexOf x k)) ≤ 5 / 6 * (R₀ / (2 : ℝ) ^ k) :=
          mem_closedBall.1 hyk_cb
        have hd2 : dist (dyadicCenter k (dyadicIndexOf x k)) x ≤
            (1 / (2 : ℝ) ^ k) * Real.sqrt n / 2 := by
          rw [dist_comm]
          exact mem_closedBall.1 (closedCube_subset_closedBall _ (by positivity)
            (by rw [← dyadicClosedCube_def]; exact mem_dyadicClosedCube_dyadicIndexOf hxQ k))
        have hsum : 5 / 6 * (R₀ / (2 : ℝ) ^ k) + (1 / (2 : ℝ) ^ k) * Real.sqrt n / 2 =
            R₀ / (2 : ℝ) ^ k := by dsimp only [R₀]; ring
        linarith [dist_triangle y_k (dyadicCenter k (dyadicIndexOf x k)) x]
      · have hpar_np : paraboloid ((2 : ℝ) ^ k) (dyadicCenter k (dyadicIndexOf x k)) y_k ≤ 0 := by
          rw [paraboloid_def]; have : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
          nlinarith [sq_nonneg ‖y_k - dyadicCenter k (dyadicIndexOf x k)‖]
        have h1m : 1 - (1 / 2 : ℝ) ^ k ≤ 1 := sub_le_self 1 (by positivity)
        have hc_ub : c ≤ 1 / 2 + 7 * (n : ℝ) / 8 := by nlinarith
        dsimp only [M]; linarith
    choose yseq hyseq_dist hyseq_le using hex_seq
    have htend : Tendsto yseq atTop (𝓝 x) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      have h0 : Tendsto (fun k : ℕ => R₀ * (1 / 2 : ℝ) ^ k) atTop (𝓝 (R₀ * 0)) :=
        tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      rw [mul_zero] at h0
      rcases (Metric.tendsto_atTop.1 h0) ε hε with ⟨N, hN⟩
      refine ⟨N, fun k hk => ?_⟩
      have hlt := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
      have heq : R₀ / (2 : ℝ) ^ k = R₀ * (1 / 2 : ℝ) ^ k := by rw [one_div, inv_pow, div_eq_mul_inv]
      exact lt_of_le_of_lt (hyseq_dist k) (heq ▸ hlt)
    exact le_of_tendsto ((hv_c1.continuousOn.continuousAt
      (isOpen_ball.mem_nhds (hQ1_sub_R₀ hxQ))).tendsto.comp htend) (Eventually.of_forall hyseq_le)
  -- Combine uncovered set and Vitali covering on selected cubes.
  have hv_big_vol : ENNReal.ofReal η_big ≤
      volume ({y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R₀ | v y ≤ M}) := by
    by_cases hcase : ENNReal.ofReal (1 / 2 : ℝ) ≤
        volume (openCube (0 : EuclideanSpace ℝ (Fin n)) 1 \ U_cov)
    · exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans
        (hcase.trans (measure_mono huncov_sub))
    · push Not at hcase
      have hcov_ge : ENNReal.ofReal (1 / 2 : ℝ) ≤
          volume (openCube (0 : EuclideanSpace ℝ (Fin n)) 1 ∩ U_cov) := by
        have hsplit : openCube (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆
            (openCube 0 1 \ U_cov) ∪ (openCube 0 1 ∩ U_cov) := fun x hx => by
          by_cases h : x ∈ U_cov <;> [exact Or.inr ⟨hx, h⟩; exact Or.inl ⟨hx, h⟩]
        have hsum : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) ≤
            ENNReal.ofReal (1 / 2) +
              volume (openCube (0 : EuclideanSpace ℝ (Fin n)) 1 ∩ U_cov) := by
          have h1 : ENNReal.ofReal (1 / 2 : ℝ) + ENNReal.ofReal (1 / 2) =
              volume (openCube (0 : EuclideanSpace ℝ (Fin n)) 1) := by
            rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), volume_openCube 0 zero_le_one]
            norm_num
          rw [h1]
          exact ((measure_mono hsplit).trans (measure_union_le _ _)).trans
            (add_le_add hcase.le le_rfl)
        exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1 hsum
      let ctr : Idx → EuclideanSpace ℝ (Fin n) := fun p => dyadicCenter p.1 p.2.1
      let rfn : Idx → ℝ := fun p => R₀ / (2 : ℝ) ^ p.1
      have hrfn_le : ∀ p ∈ Sel, rfn p ≤ R₀ := fun p _ =>
        div_le_self hR₀_pos.le (one_le_pow₀ (by norm_num))
      rcases Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
          Sel ctr rfn R₀ hrfn_le 5 (by norm_num) with ⟨u_sub, hu_sub, hu_disj, hu_cov⟩
      have hu_ball_disj : u_sub.PairwiseDisjoint (fun p => ball (ctr p) (rfn p)) :=
        hu_disj.mono fun _ => ball_subset_closedBall
      have : Countable u_sub :=
        (hu_ball_disj.countable_of_isOpen (fun _ _ => isOpen_ball)
          (fun p _ => Metric.nonempty_ball.2 (by dsimp only [rfn]; positivity))).to_subtype
      have hUcov_sub : U_cov ⊆ ⋃ p : u_sub, closedBall (ctr p.1) (5 * rfn p.1) := by
        intro x hx; rcases mem_iUnion₂.1 hx with ⟨p, hpSel, hxp⟩
        rcases hu_cov p hpSel with ⟨q, hq, hsub⟩
        have hcube_cb : dyadicClosedCube p.1 p.2.1 ⊆ closedBall (ctr p) (rfn p) := by
          rw [dyadicClosedCube_def]
          refine (closedCube_subset_closedBall (ctr p) (by positivity)).trans
            (closedBall_subset_closedBall ?_)
          dsimp only [rfn, R₀]
          have h2k : (0 : ℝ) < (2 : ℝ) ^ p.1 := by positivity
          rw [div_le_div_iff₀ (by norm_num) h2k]
          have hrew : 1 / (2 : ℝ) ^ p.1 * Real.sqrt n * (2 : ℝ) ^ p.1 = Real.sqrt n := by
            field_simp [h2k.ne']
          linarith [Real.sqrt_nonneg n]
        exact mem_iUnion.2 ⟨⟨q, hq⟩, hsub (hcube_cb hxp)⟩
      let E_v : Set (EuclideanSpace ℝ (Fin n)) := {y ∈ ball 0 R₀ | v y ≤ M}
      have hEv_meas : MeasurableSet E_v :=
        measurableSet_le_on_open isOpen_ball hv_c1.continuousOn M
      have hdisj_Eu :
          Pairwise (Function.onFun Disjoint fun p : u_sub => E_v ∩ ball (ctr p.1) (rfn p.1)) :=
        fun a b hab => (hu_ball_disj a.2 b.2 fun h => hab (Subtype.ext h)).mono
          inter_subset_right inter_subset_right
      have hvit : ENNReal.ofReal ((5 : ℝ)⁻¹ ^ n * (η₀ / V₁) / 2) ≤ volume E_v :=
        calc ENNReal.ofReal ((5 : ℝ)⁻¹ ^ n * (η₀ / V₁) / 2)
            = ENNReal.ofReal ((5 : ℝ)⁻¹ ^ n * (η₀ / V₁)) * ENNReal.ofReal (1 / 2) := by
              rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
          _ ≤ ENNReal.ofReal ((5 : ℝ)⁻¹ ^ n * (η₀ / V₁)) *
                volume (⋃ p : u_sub, closedBall (ctr p.1) (5 * rfn p.1)) := by
              gcongr; exact hcov_ge.trans (measure_mono (inter_subset_right.trans hUcov_sub))
          _ ≤ ENNReal.ofReal ((5 : ℝ)⁻¹ ^ n * (η₀ / V₁)) *
                ∑' p : u_sub, volume (closedBall (ctr p.1) (5 * rfn p.1)) := by
              gcongr; exact measure_iUnion_le _
          _ = ∑' p : u_sub, ENNReal.ofReal (η₀ / V₁) * volume (ball (ctr p.1) (rfn p.1)) := by
              rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun p => ?_
              rw [volume_closedBall_mul_deg (ctr p.1) (by norm_num), ← mul_assoc,
                ← ENNReal.ofReal_mul (by positivity)]
              have hcanc : (5 : ℝ)⁻¹ ^ n * (η₀ / V₁) * 5 ^ n = η₀ / V₁ := by
                rw [mul_right_comm, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, one_mul]
              rw [hcanc]
          _ ≤ ∑' p : u_sub, volume (E_v ∩ ball (ctr p.1) (rfn p.1)) := tsum_le_tsum fun p => by
              rcases hu_sub p.2 with ⟨c, hc_le, hge, y₀, hy₀_ann, hvy₀⟩
              exact mooney_selected_density hlam hlamLam hδ₀0 hη₀0 h43
                (mul_nonneg (mul_nonneg zero_le_one (inv_nonneg.2 hR₀_pos.le)) hγ.1)
                hγv_le hv_c1 hv_c2 hv_lp p.1.2.2 hc_le hge hy₀_ann hvy₀
          _ = volume (⋃ p : u_sub, E_v ∩ ball (ctr p.1) (rfn p.1)) :=
              (measure_iUnion hdisj_Eu fun _ => hEv_meas.inter measurableSet_ball).symm
          _ ≤ volume E_v := measure_mono (iUnion_subset fun _ => inter_subset_left)
      exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans hvit
  have hpush_back : (fun y : EuclideanSpace ℝ (Fin n) => R₀⁻¹ • y + 0) ''
      {y ∈ ball 0 R₀ | v y ≤ M} ⊆ {x ∈ ball 0 1 | u x ≤ M} := by
    rintro _ ⟨y, ⟨hy, hvy⟩, rfl⟩
    simp only [v, one_mul, add_zero, sub_zero] at hvy ⊢
    refine ⟨?_, hvy⟩
    rw [mem_ball_zero_iff] at hy ⊢; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR₀_pos.le)]
    calc R₀⁻¹ * ‖y‖ < R₀⁻¹ * R₀ := mul_lt_mul_of_pos_left hy (inv_pos.2 hR₀_pos)
      _ = 1 := inv_mul_cancel₀ hR₀_pos.ne'
  calc ENNReal.ofReal η
      ≤ ENNReal.ofReal (R₀⁻¹ ^ n) * ENNReal.ofReal η_big := by
        rw [← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
    _ ≤ ENNReal.ofReal (R₀⁻¹ ^ n) *
          volume ({y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R₀ | v y ≤ M}) := by gcongr
    _ = volume ((fun y : EuclideanSpace ℝ (Fin n) => R₀⁻¹ • y + 0) ''
          {y ∈ ball 0 R₀ | v y ≤ M}) := (volume_image_affine 0 (inv_pos.2 hR₀_pos) _).symm
    _ ≤ volume ({x ∈ ball 0 1 | u x ≤ M}) := measure_mono hpush_back

/-- **Lemma 4.2 (`lem:abp_deg1`, explicit threshold `1 / 12`)**: Given `0 < λ ≤ Λ`, there exist
`δ, θ, η ∈ (0, 1)` and `M ≥ 1` such that for `γ ∈ [0, 1 / 12]`, nonnegative
`u ∈ C¹(B₁) ∩ C²({|∇u| > γ} ∩ B₁)`, and nonnegative `f : B₁ → ℝ` with `‖f‖_{L^n(B₁)} ≤ δ` and
`𝒫⁻_{λ,Λ}(D²u) ≤ f` on `{|∇u| > γ} ∩ B₁`, `u(0) ≤ θ` implies `|{u ≤ M} ∩ B₁| ≥ η`. -/
theorem measure_estimate_deg_one_twelfth [NeZero n] {lam Lam : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ δ θ η M : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < θ ∧ θ < 1 ∧ 0 < η ∧ η < 1 ∧ 1 ≤ M ∧
      ∀ γ ∈ Set.Icc (0 : ℝ) (1 / 12 : ℝ), ∀ u f : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ 1 u (ball 0 1) → ContDiffOn ℝ 2 u ({x ∈ ball 0 1 | γ < ‖gradient u x‖}) →
        (∀ x ∈ ball 0 1, 0 ≤ u x) → (∀ x ∈ ball 0 1, 0 ≤ f x) →
        eLpNorm f (ENNReal.ofReal n) (volume.restrict (ball 0 1)) ≤ ENNReal.ofReal δ →
        (∀ x ∈ ball 0 1, γ < ‖gradient u x‖ → pucciMin lam Lam (hessianMatrix u x) ≤ f x) →
        u 0 ≤ θ → ENNReal.ofReal η ≤ volume ({x ∈ ball 0 1 | u x ≤ M}) := by
  obtain ⟨δ, θ, η, M, hδ0, hδ1, hθ0, hθ1, hη0, hη1, hM, hdeg⟩ :=
    measure_estimate_deg_one_twelfth_pucci (n := n) hlam hlamLam
  exact ⟨δ, θ, η, M, hδ0, hδ1, hθ0, hθ1, hη0, hη1, hM,
    fun γ hγ u f hu_c1 hu_c2 hu_nn hf_nn hf_lp hpucci hu0 =>
      hdeg γ hγ u hu_c1 hu_c2 hu_nn
        (eLpNorm_pucciMin_pos_le_of_f hlam hlamLam hu_c1 hu_c2 hf_nn hf_lp hpucci) hu0⟩

/-- **`(𝒫⁻_{λ,Λ}(D²u))₊` form of Lemma 4.2 (`lem:abp_deg1`)**: There exists a universal
threshold `γ₀ > 0` (independent of `λ, Λ`) such that for any `0 < λ ≤ Λ`, there exist
`δ, θ, η ∈ (0, 1)` and `M ≥ 1` such that any nonnegative `u ∈ C¹(B₁) ∩ C²({|∇u| > γ} ∩ B₁)` with
`γ ∈ [0, γ₀]`, `‖(𝒫⁻_{λ,Λ}(D²u))₊‖_{L^n({|∇u| > γ} ∩ B₁)} ≤ δ`, and `u(0) ≤ θ` satisfies
`|{u ≤ M} ∩ B₁| ≥ η`. -/
theorem measure_estimate_deg_pucci [NeZero n] :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ {lam Lam : ℝ}, 0 < lam → lam ≤ Lam →
      ∃ δ θ η M : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < θ ∧ θ < 1 ∧ 0 < η ∧ η < 1 ∧ 1 ≤ M ∧
        ∀ γ ∈ Set.Icc (0 : ℝ) γ₀, ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
          ContDiffOn ℝ 1 u (ball 0 1) → ContDiffOn ℝ 2 u ({x ∈ ball 0 1 | γ < ‖gradient u x‖}) →
          (∀ x ∈ ball 0 1, 0 ≤ u x) →
          eLpNorm (fun x => max (pucciMin lam Lam (hessianMatrix u x)) 0) (ENNReal.ofReal n)
            (volume.restrict ({x ∈ ball 0 1 | γ < ‖gradient u x‖})) ≤ ENNReal.ofReal δ →
          u 0 ≤ θ → ENNReal.ofReal η ≤ volume ({x ∈ ball 0 1 | u x ≤ M}) :=
  ⟨1 / 12, by norm_num, fun hlam hlamLam => measure_estimate_deg_one_twelfth_pucci hlam hlamLam⟩

/-- **Lemma 4.2 (`lem:abp_deg1`)**: There exists a universal threshold `γ₀ > 0` (independent of
`λ, Λ`) such that for any `0 < λ ≤ Λ`, there exist `δ, θ, η ∈ (0, 1)` and `M ≥ 1` such that for
`γ ∈ [0, γ₀]`, nonnegative `u ∈ C¹(B₁) ∩ C²({|∇u| > γ} ∩ B₁)`, and nonnegative `f : B₁ → ℝ` with
`‖f‖_{L^n(B₁)} ≤ δ` and `𝒫⁻_{λ,Λ}(D²u) ≤ f` on `{|∇u| > γ} ∩ B₁`, `u(0) ≤ θ` implies
`|{u ≤ M} ∩ B₁| ≥ η`. -/
theorem measure_estimate_deg [NeZero n] :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ {lam Lam : ℝ}, 0 < lam → lam ≤ Lam →
      ∃ δ θ η M : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < θ ∧ θ < 1 ∧ 0 < η ∧ η < 1 ∧ 1 ≤ M ∧
        ∀ γ ∈ Set.Icc (0 : ℝ) γ₀, ∀ u f : EuclideanSpace ℝ (Fin n) → ℝ,
          ContDiffOn ℝ 1 u (ball 0 1) → ContDiffOn ℝ 2 u ({x ∈ ball 0 1 | γ < ‖gradient u x‖}) →
          (∀ x ∈ ball 0 1, 0 ≤ u x) → (∀ x ∈ ball 0 1, 0 ≤ f x) →
          eLpNorm f (ENNReal.ofReal n) (volume.restrict (ball 0 1)) ≤ ENNReal.ofReal δ →
          (∀ x ∈ ball 0 1, γ < ‖gradient u x‖ → pucciMin lam Lam (hessianMatrix u x) ≤ f x) →
          u 0 ≤ θ → ENNReal.ofReal η ≤ volume ({x ∈ ball 0 1 | u x ≤ M}) :=
  ⟨1 / 12, by norm_num, fun hlam hlamLam => measure_estimate_deg_one_twelfth hlam hlamLam⟩

end Lemma42

end Papers.arxiv_2401_14638
