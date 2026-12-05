module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Ciarlet, Axel Modave, "Analysis of
   time-harmonic electromagnetic problems with elliptic material coefficients",
   arXiv:2407.09834, https://arxiv.org/abs/2407.09834. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LipschitzMaxwellRegularity.BoundaryTraces
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2407_09834.TensorFields

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Time-Harmonic Maxwell Reduction, Function Spaces, and Tangential Parseval Frames

Formalizes the first-order-to-second-order time-harmonic Maxwell reduction, geometric hypotheses,
complex Hilbert spaces $\mathbf{H}(\mathrm{curl}, \Omega)$, $\mathbf{H}_0(\mathrm{curl}, \Omega)$,
and $\mathbf{H}^+(\mathrm{curl}, \Omega)$, and measurable tangent frames with pointwise and $L^2$
Parseval identities. All results are proved in Lean with standard axioms.

## Source correspondence

Corresponds to `2_model.tex` and Section 4.1 of `4_problems.tex`:
* Section 2: `IsFirstOrderMaxwellPointwise`, `eFormulation_of_firstOrderMaxwell_pointwise`,
  `maxwell_firstOrder_to_weakEFormulation`, `tangentProjMatrix3`,
  `tangentProjMatrix3_mulVec_eq_cross`, `robinBC_of_impedanceBC`.
* Section 4.1: `IsDomainGeomI`, `IsDomainGeomC2`, `HCurlSpace`, `H0CurlSpace`, `HPlusCurlSpace`,
  `h0CurlToHPlusCurl`, `canonicalTangentVec1`, `canonicalTangentVec2`, `tangentCoords`,
  `norm_tangentCoords_eq_of_orthonormal_of_inner_zero`, `norm_boundaryTangentCoordsCLM_apply`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2407_09834

open MeasureTheory Filter Set Metric
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal Topology

section FirstOrderMaxwellElimination

/-- Pointwise first-order time-harmonic Maxwell system at angular frequency `ω`. -/
def IsFirstOrderMaxwellPointwise (ω : ℝ) (ε μ : Euclid3 → Matrix (Fin 3) (Fin 3) ℂ)
    (e h curl_e curl_h j : Euclid3 → Vec3C) (x : Euclid3) : Prop :=
  -(Complex.I * (ω : ℂ)) • toVecC (μ x *ᵥ (h x).ofLp) + curl_e x = 0 ∧
  -(Complex.I * (ω : ℂ)) • toVecC (ε x *ᵥ (e x).ofLp) - curl_h x = -j x

@[simp, grind =] lemma isFirstOrderMaxwellPointwise_iff {ω : ℝ}
    {ε μ : Euclid3 → Matrix (Fin 3) (Fin 3) ℂ}
    {e h curl_e curl_h j : Euclid3 → Vec3C} {x : Euclid3} :
    IsFirstOrderMaxwellPointwise ω ε μ e h curl_e curl_h j x ↔
      -(Complex.I * (ω : ℂ)) • toVecC (μ x *ᵥ (h x).ofLp) + curl_e x = 0 ∧
      -(Complex.I * (ω : ℂ)) • toVecC (ε x *ᵥ (e x).ofLp) - curl_h x = -j x := Iff.rfl

private lemma eliminate_h_pointwise {ω : ℝ} (hω : ω ≠ 0) {μ : Matrix (Fin 3) (Fin 3) ℂ}
    (hunit : IsUnit μ) {h curl_e : Vec3C}
    (hm1 : -(Complex.I * (ω : ℂ)) • toVecC (μ *ᵥ h.ofLp) + curl_e = 0) :
    (Complex.I * (ω : ℂ)) • h = toVecC (μ⁻¹ *ᵥ curl_e.ofLp) := by
  have hiω : Complex.I * (ω : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  have hinv : μ⁻¹ * μ = 1 := by
    cases hunit.nonempty_invertible; exact Matrix.inv_mul_of_invertible μ
  have heq : (Complex.I * (ω : ℂ)) • toVecC (μ *ᵥ h.ofLp) = curl_e := by
    rw [neg_smul, neg_add_eq_zero] at hm1; exact hm1
  have h1 := congrArg ((Complex.I * (ω : ℂ))⁻¹ • ·) heq
  rw [inv_smul_smul₀ hiω] at h1
  have hm1_of : μ *ᵥ h.ofLp = (Complex.I * (ω : ℂ))⁻¹ • curl_e.ofLp := congrArg WithLp.ofLp h1
  apply WithLp.ofLp_injective
  calc ((Complex.I * (ω : ℂ)) • h).ofLp
    _ = (Complex.I * (ω : ℂ)) • (μ⁻¹ *ᵥ (μ *ᵥ h.ofLp)) := by
        rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]; rfl
    _ = (Complex.I * (ω : ℂ)) • (μ⁻¹ *ᵥ ((Complex.I * (ω : ℂ))⁻¹ • curl_e.ofLp)) := by
        rw [hm1_of]
    _ = μ⁻¹ *ᵥ curl_e.ofLp := by rw [Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hiω, one_smul]

/-- Pointwise algebraic elimination of `h` from the first-order Maxwell equations. -/
lemma eFormulation_of_firstOrderMaxwell_pointwise {ω : ℝ} (hω : ω ≠ 0)
    {ε μ : Euclid3 → Matrix (Fin 3) (Fin 3) ℂ}
    {e h curl_e curl_h j : Euclid3 → Vec3C} {x : Euclid3} (hunit : IsUnit (μ x))
    (hmax : IsFirstOrderMaxwellPointwise ω ε μ e h curl_e curl_h j x) :
    (Complex.I * (ω : ℂ)) • h x = toVecC ((μ x)⁻¹ *ᵥ (curl_e x).ofLp) ∧
    (Complex.I * (ω : ℂ)) • curl_h x =
      ((ω ^ 2 : ℝ) : ℂ) • toVecC (ε x *ᵥ (e x).ofLp) + (Complex.I * (ω : ℂ)) • j x := by
  refine ⟨eliminate_h_pointwise hω hunit hmax.1, ?_⟩
  have h2 := congrArg Neg.neg hmax.2
  rw [neg_sub, neg_neg, neg_smul, sub_neg_eq_add] at h2
  have hch : curl_h x = j x - (Complex.I * (ω : ℂ)) • toVecC (ε x *ᵥ (e x).ofLp) :=
    eq_sub_of_add_eq h2
  have hiω2 : -((Complex.I * (ω : ℂ)) * (Complex.I * (ω : ℂ))) = ((ω ^ 2 : ℝ) : ℂ) := by
    push_cast; rw [show (Complex.I * (ω : ℂ)) * (Complex.I * (ω : ℂ)) =
      Complex.I ^ 2 * (ω : ℂ) ^ 2 by ring, Complex.I_sq]; ring
  rw [hch, smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul, hiω2, add_comm]

/-- Weak elimination of `h` from the first-order Maxwell equations on $\Omega$. -/
theorem maxwell_firstOrder_to_weakEFormulation {Ω : Set Euclid3} {ω : ℝ} (hω : ω ≠ 0)
    {ε μ : Euclid3 → Matrix (Fin 3) (Fin 3) ℂ}
    (hε : MemTensorLInf Ω ε) (hμinv : MemTensorLInf Ω (fun x ↦ (μ x)⁻¹))
    (hunit : ∀ᵐ x ∂(volume.restrict Ω), IsUnit (μ x))
    {e h curl_e curl_h j : Euclid3 → Vec3C}
    (he_lp : MemLp e 2 (volume.restrict Ω)) (hce_lp : MemLp curl_e 2 (volume.restrict Ω))
    (hj_loc : LocallyIntegrableOn j Ω volume)
    (hwh : HasWeakCurlOn Ω h curl_h)
    (hmax : ∀ᵐ x ∂(volume.restrict Ω),
      IsFirstOrderMaxwellPointwise ω ε μ e h curl_e curl_h j x) :
    HasWeakCurlOn Ω (fun x ↦ toVecC ((μ x)⁻¹ *ᵥ (curl_e x).ofLp))
      (fun x ↦ ((ω ^ 2 : ℝ) : ℂ) • toVecC (ε x *ᵥ (e x).ofLp) + (Complex.I * (ω : ℂ)) • j x) := by
  let c : ℂ := Complex.I * (ω : ℂ)
  let rhs1 : Euclid3 → Vec3C := fun x ↦ toVecC ((μ x)⁻¹ *ᵥ (curl_e x).ofLp)
  let rhs2 : Euclid3 → Vec3C :=
    fun x ↦ ((ω ^ 2 : ℝ) : ℂ) • toVecC (ε x *ᵥ (e x).ofLp) + c • j x
  have hae1 : (fun x ↦ c • h x) =ᵐ[volume.restrict Ω] rhs1 :=
    (hunit.and hmax).mono fun _ ⟨hu, hm⟩ ↦ (eFormulation_of_firstOrderMaxwell_pointwise hω hu hm).1
  have hae2 : (fun x ↦ c • curl_h x) =ᵐ[volume.restrict Ω] rhs2 :=
    (hunit.and hmax).mono fun _ ⟨hu, hm⟩ ↦ (eFormulation_of_firstOrderMaxwell_pointwise hω hu hm).2
  have h1_lp : MemLp rhs1 2 (volume.restrict Ω) :=
    ((memLp_toVecC_mulVec_of_memTensorLInfOn hμinv (hce_lp.toLp curl_e)).1).ae_eq
      (hce_lp.coeFn_toLp.mono fun _ hx ↦ by simp only [rhs1, hx])
  have h2_loc : LocallyIntegrableOn rhs2 Ω volume := by
    have hε_lp := (memLp_toVecC_mulVec_of_memTensorLInfOn hε (he_lp.toLp e)).1.const_smul
      ((ω ^ 2 : ℝ) : ℂ)
    exact (locallyIntegrableOn_of_locallyIntegrable_restrict
      ((hε_lp.ae_eq (he_lp.coeFn_toLp.symm.mono fun _ hx ↦ by
        simp only [Pi.smul_apply, hx])).locallyIntegrable one_le_two)).add (hj_loc.smul c)
  refine ⟨locallyIntegrableOn_of_locallyIntegrable_restrict (h1_lp.locallyIntegrable one_le_two),
    h2_loc, fun Φ hΦ ↦ ?_⟩
  have hint_l : (∫ x in Ω, ⟪rhs1 x, classicalCurlVec3C Φ x⟫_ℂ) =
      star c * ∫ x in Ω, ⟪h x, classicalCurlVec3C Φ x⟫_ℂ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (hae1.symm.mono fun _ hx ↦ by
      dsimp only; rw [hx, inner_smul_left, RCLike.star_def])
  have hint_r : (∫ x in Ω, ⟪rhs2 x, Φ x⟫_ℂ) = star c * ∫ x in Ω, ⟪curl_h x, Φ x⟫_ℂ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (hae2.symm.mono fun _ hx ↦ by
      dsimp only; rw [hx, inner_smul_left, RCLike.star_def])
  rw [hint_l, hint_r, hwh.2.2 Φ hΦ]

/-- Three-dimensional tangential plane projector $I_3 - n \otimes n$. -/
def tangentProjMatrix3 (n : Euclid3) : Matrix (Fin 3) (Fin 3) ℂ :=
  1 - Matrix.of fun i j ↦ ((n i * n j : ℝ) : ℂ)

lemma tangentProjMatrix3_def (n : Euclid3) :
    tangentProjMatrix3 n = 1 - Matrix.of fun i j ↦ ((n i * n j : ℝ) : ℂ) := rfl

@[simp, grind =] lemma tangentProjMatrix3_apply (n : Euclid3) (i j : Fin 3) :
    tangentProjMatrix3 n i j = (if i = j then 1 else 0) - ((n i * n j : ℝ) : ℂ) := by
  simp [tangentProjMatrix3, Matrix.one_apply]

lemma cross_cross_eq_sub_inner_smul {n : Euclid3} (hn : ‖n‖ = 1) (v : Vec3C) :
    crossVec3C (realToVec3C n) (crossVec3C v (realToVec3C n)) =
      v - ⟪realToVec3C n, v⟫_ℂ • realToVec3C n := by
  have hn2 : (n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2 = 1 := by
    have hsq : ‖n‖ ^ 2 = 1 := by rw [hn, one_pow]
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hsq
  have hn2_c : ((n 0 : ℂ) ^ 2 + (n 1 : ℂ) ^ 2 + (n 2 : ℂ) ^ 2) = 1 := by exact_mod_cast hn2
  ext j; fin_cases j <;>
    simp only [crossVec3C_apply_zero, crossVec3C_apply_one, crossVec3C_apply_two,
      realToVec3C_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
      Fin.sum_univ_three, RCLike.inner_apply, Complex.conj_ofReal, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk]
  · linear_combination (v 0) * hn2_c
  · linear_combination (v 1) * hn2_c
  · linear_combination (v 2) * hn2_c

/-- When `‖n‖ = 1`, `tangentProjMatrix3 n` computes `n × (v × n)`. -/
lemma tangentProjMatrix3_mulVec_eq_cross {n : Euclid3} (hn : ‖n‖ = 1) (v : Vec3C) :
    toVecC (tangentProjMatrix3 n *ᵥ v.ofLp) =
      crossVec3C (realToVec3C n) (crossVec3C v (realToVec3C n)) := by
  rw [cross_cross_eq_sub_inner_smul hn v]
  ext i; fin_cases i <;>
    simp [toVecC_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, tangentProjMatrix3_apply,
      PiLp.inner_apply, RCLike.inner_apply, realToVec3C_apply] <;> ring

/-- Equivalence between the first-order impedance and second-order Robin boundary conditions. -/
lemma robinBC_of_impedanceBC {ω : ℝ} (hω : ω ≠ 0)
    {μ : Matrix (Fin 3) (Fin 3) ℂ} (hunit : IsUnit μ)
    {α_imp α : Matrix (Fin 3) (Fin 3) ℂ} (hα : α = (Complex.I * (ω : ℂ)) • α_imp)
    {n : Euclid3} {e h curl_e g_imp g_R : Vec3C} (hg : g_R = (Complex.I * (ω : ℂ)) • g_imp)
    (hmax1 : -(Complex.I * (ω : ℂ)) • toVecC (μ *ᵥ h.ofLp) + curl_e = 0)
    (himp : crossVec3C (realToVec3C n) (crossVec3C h (realToVec3C n)) +
      toVecC (α_imp *ᵥ (crossVec3C e (realToVec3C n)).ofLp) = g_imp) :
    crossVec3C (realToVec3C n)
        (crossVec3C (toVecC (μ⁻¹ *ᵥ curl_e.ofLp)) (realToVec3C n)) +
      toVecC (α *ᵥ (crossVec3C e (realToVec3C n)).ofLp) = g_R := by
  have hsol := eliminate_h_pointwise hω hunit hmax1
  have hcross_smul :
      crossVec3C (realToVec3C n) (crossVec3C ((Complex.I * (ω : ℂ)) • h) (realToVec3C n)) =
        (Complex.I * (ω : ℂ)) • crossVec3C (realToVec3C n) (crossVec3C h (realToVec3C n)) := by
    ext i; fin_cases i <;>
      simp only [crossVec3C_apply_zero, crossVec3C_apply_one, crossVec3C_apply_two,
        PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring
  rw [← hsol, hcross_smul, hα, hg, Matrix.smul_mulVec, toVecC_smul, ← smul_add, himp]

end FirstOrderMaxwellElimination

section GeometricHypothesesAndMaxwellSpaces

/-- Geometric Hypothesis I: $\Omega \subset \mathbb{R}^3$ is open, preconnected, bounded, and has
a uniform Lipschitz boundary. -/
def IsDomainGeomI (Ω : Set Euclid3) : Prop :=
  IsOpen Ω ∧ IsPreconnected Ω ∧ Bornology.IsBounded Ω ∧
    ∃ r₀ M : ℝ, HasLipschitzBoundary r₀ M Ω

lemma isDomainGeomI_def (Ω : Set Euclid3) :
    IsDomainGeomI Ω ↔ IsOpen Ω ∧ IsPreconnected Ω ∧ Bornology.IsBounded Ω ∧
      ∃ r₀ M : ℝ, HasLipschitzBoundary r₀ M Ω := Iff.rfl
@[simp, grind =] lemma isDomainGeomI_iff {Ω : Set Euclid3} :
    IsDomainGeomI Ω ↔ IsOpen Ω ∧ IsPreconnected Ω ∧ Bornology.IsBounded Ω ∧
      ∃ r₀ M : ℝ, HasLipschitzBoundary r₀ M Ω := Iff.rfl
lemma IsDomainGeomI.isOpen {Ω : Set Euclid3} (h : IsDomainGeomI Ω) : IsOpen Ω := h.1
lemma IsDomainGeomI.isBounded {Ω : Set Euclid3} (h : IsDomainGeomI Ω) : Bornology.IsBounded Ω :=
  h.2.2.1
lemma IsDomainGeomI.isBoundedLipschitzDomain {Ω : Set Euclid3} (h : IsDomainGeomI Ω) :
    IsBoundedLipschitzDomain Ω := isBoundedLipschitzDomain_iff.mpr ⟨h.2.2.1, h.2.2.2⟩
/-- Every open Euclidean ball of positive radius satisfies `IsDomainGeomI`. -/
theorem isDomainGeomI_ball3 (x₀ : Euclid3) {R : ℝ} (hR : 0 < R) : IsDomainGeomI (ball x₀ R) :=
  ⟨isOpen_ball, (convex_ball x₀ R).isPreconnected, isBounded_ball,
    (isBoundedLipschitzDomain_iff.mp (isBoundedLipschitzDomain_ball3 x₀ hR)).2⟩

/-- Smooth $C^2$ boundary condition (the $C^2$ branch of Geometric Hypothesis II). -/
def IsDomainGeomC2 (Ω : Set Euclid3) : Prop := ∃ r₀ M : ℝ, HasCkHolderBoundary 2 0 r₀ M Ω
@[simp, grind =] lemma isDomainGeomC2_iff {Ω : Set Euclid3} :
    IsDomainGeomC2 Ω ↔ ∃ r₀ M : ℝ, HasCkHolderBoundary 2 0 r₀ M Ω := Iff.rfl
lemma IsDomainGeomC2.hasLipschitzBoundary {Ω : Set Euclid3} (h : IsDomainGeomC2 Ω) :
    ∃ r₀ M : ℝ, HasLipschitzBoundary r₀ M Ω :=
  let ⟨r₀, M, hC2⟩ := h; ⟨r₀, M, hC2.hasLipschitzBoundary⟩
/-- Every open Euclidean ball of positive radius satisfies `IsDomainGeomC2`. -/
theorem isDomainGeomC2_ball3 (x₀ : Euclid3) {R : ℝ} (hR : 0 < R) : IsDomainGeomC2 (ball x₀ R) :=
  exists_hasCkHolderBoundary_ball3 (k := 2) (γ := 0) (by norm_num) le_rfl zero_le_one hR x₀

/-- The complex Hilbert space $\mathbf{H}(\mathrm{curl}, \Omega)$. -/
abbrev HCurlSpace (Ω : Set Euclid3) : Type := ↥(hcurlGraphSubmodule Ω)

/-- Continuous linear projection from $\mathbf{H}(\mathrm{curl}, \Omega)$ onto the $L^2$ field. -/
def hcurlValCLM (Ω : Set Euclid3) : HCurlSpace Ω →L[ℂ] Lp Vec3C 2 (volume.restrict Ω) :=
  (PiLp.proj (p := 2) (𝕜 := ℂ) (β := fun _ : Fin 2 ↦ Lp Vec3C 2 (volume.restrict Ω)) 0).comp
    (hcurlGraphSubmodule Ω).subtypeL
/-- Continuous linear projection from $\mathbf{H}(\mathrm{curl}, \Omega)$ onto the weak curl. -/
def hcurlCurlCLM (Ω : Set Euclid3) : HCurlSpace Ω →L[ℂ] Lp Vec3C 2 (volume.restrict Ω) :=
  (PiLp.proj (p := 2) (𝕜 := ℂ) (β := fun _ : Fin 2 ↦ Lp Vec3C 2 (volume.restrict Ω)) 1).comp
    (hcurlGraphSubmodule Ω).subtypeL
/-- Underlying $L^2(\Omega)$ field component of $u \in \mathbf{H}(\mathrm{curl}, \Omega)$. -/
def hcurlVal {Ω : Set Euclid3} (u : HCurlSpace Ω) : Lp Vec3C 2 (volume.restrict Ω) :=
  hcurlValCLM Ω u
/-- Underlying $L^2(\Omega)$ weak curl of $u \in \mathbf{H}(\mathrm{curl}, \Omega)$. -/
def hcurlCurl {Ω : Set Euclid3} (u : HCurlSpace Ω) : Lp Vec3C 2 (volume.restrict Ω) :=
  hcurlCurlCLM Ω u
@[simp, grind =] lemma hcurlVal_def {Ω : Set Euclid3} (u : HCurlSpace Ω) :
    hcurlVal u = u.1 0 := rfl
@[simp, grind =] lemma hcurlCurl_def {Ω : Set Euclid3} (u : HCurlSpace Ω) :
    hcurlCurl u = u.1 1 := rfl
@[simp] lemma hcurlValCLM_apply {Ω : Set Euclid3} (u : HCurlSpace Ω) :
    hcurlValCLM Ω u = hcurlVal u := rfl
@[simp] lemma hcurlCurlCLM_apply {Ω : Set Euclid3} (u : HCurlSpace Ω) :
    hcurlCurlCLM Ω u = hcurlCurl u := rfl

lemma hcurlSpace_inner_eq {Ω : Set Euclid3} (u v : HCurlSpace Ω) :
    ⟪u, v⟫_ℂ = ⟪hcurlVal u, hcurlVal v⟫_ℂ + ⟪hcurlCurl u, hcurlCurl v⟫_ℂ := by
  change ⟪(u : HCurlGraphAmbient Ω), (v : HCurlGraphAmbient Ω)⟫_ℂ = _
  rw [PiLp.inner_apply, Fin.sum_univ_two]; rfl
lemma hcurlSpace_norm_sq_eq {Ω : Set Euclid3} (u : HCurlSpace Ω) :
    ‖u‖ ^ 2 = ‖hcurlVal u‖ ^ 2 + ‖hcurlCurl u‖ ^ 2 := by
  change ‖(u : HCurlGraphAmbient Ω)‖ ^ 2 = _
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; rfl

private lemma memLp_contDiff_on_bounded' {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    {Φ : Euclid3 → Vec3C} (hΦ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ) :
    MemLp Φ 2 (volume.restrict Ω) ∧ MemLp (classicalCurlVec3C Φ) 2 (volume.restrict Ω) :=
  ⟨memLp_two_of_continuous_on_bounded hbdd hΦ.continuous,
    memLp_two_of_continuous_on_bounded hbdd (contDiff_classicalCurlVec3C hΦ).continuous⟩

/-- Closed submodule $\mathbf{H}_0(\mathrm{curl}, \Omega) \subseteq
\mathrm{HCurlGraphAmbient}\,\Omega$. -/
def h0CurlSubmodule {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω) :
    Submodule ℂ (HCurlGraphAmbient Ω) where
  carrier := {p | MemH0CurlOn Ω (p 0) (p 1)}
  zero_mem' := ⟨Lp.memLp _, Lp.memLp _, fun Φ hΦ ↦ by
    obtain ⟨hmΦ, hmc⟩ := memLp_contDiff_on_bounded' hbdd hΦ
    rw [(L2.inner_toLp _ hmc).symm, (L2.inner_toLp _ hmΦ).symm]
    change ⟪(0 : Lp Vec3C 2 _), hmc.toLp _⟫_ℂ = ⟪(0 : Lp Vec3C 2 _), hmΦ.toLp _⟫_ℂ; simp⟩
  add_mem' {P Q} hP hQ := ⟨Lp.memLp _, Lp.memLp _, fun Φ hΦ ↦ by
    obtain ⟨hmΦ, hmc⟩ := memLp_contDiff_on_bounded' hbdd hΦ
    have h1 := hP.2.2 Φ hΦ; have h2 := hQ.2.2 Φ hΦ
    rw [← L2.inner_toLp _ hmc, ← L2.inner_toLp _ hmΦ] at h1 h2 ⊢
    change ⟪P 0 + Q 0, hmc.toLp _⟫_ℂ = ⟪P 1 + Q 1, hmΦ.toLp _⟫_ℂ
    rw [inner_add_left, inner_add_left, h1, h2]⟩
  smul_mem' c {P} hP := ⟨Lp.memLp _, Lp.memLp _, fun Φ hΦ ↦ by
    obtain ⟨hmΦ, hmc⟩ := memLp_contDiff_on_bounded' hbdd hΦ
    have h1 := hP.2.2 Φ hΦ
    rw [← L2.inner_toLp _ hmc, ← L2.inner_toLp _ hmΦ] at h1 ⊢
    change ⟪c • P 0, hmc.toLp _⟫_ℂ = ⟪c • P 1, hmΦ.toLp _⟫_ℂ
    rw [inner_smul_left, inner_smul_left, h1]⟩

lemma h0CurlSubmodule_def {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω) :
    (h0CurlSubmodule hbdd : Set (HCurlGraphAmbient Ω)) = {p | MemH0CurlOn Ω (p 0) (p 1)} := rfl
@[simp, grind =] lemma mem_h0CurlSubmodule_iff {Ω : Set Euclid3}
    {hbdd : Bornology.IsBounded Ω} {p : HCurlGraphAmbient Ω} :
    p ∈ h0CurlSubmodule hbdd ↔ MemH0CurlOn Ω (p 0) (p 1) := Iff.rfl

/-- $\mathbf{H}_0(\mathrm{curl}, \Omega)$ is closed in the graph ambient space. -/
theorem isClosed_h0CurlSubmodule {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω) :
    IsClosed (h0CurlSubmodule hbdd : Set (HCurlGraphAmbient Ω)) := by
  have heq : (h0CurlSubmodule hbdd : Set (HCurlGraphAmbient Ω)) =
      ⋂ Φ : {Φ : Euclid3 → Vec3C // ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ},
        {p : HCurlGraphAmbient Ω |
          ∫ x in Ω, ⟪(p 0) x, classicalCurlVec3C Φ.1 x⟫_ℂ = ∫ x in Ω, ⟪(p 1) x, Φ.1 x⟫_ℂ} := by
    ext p; simp only [SetLike.mem_coe, mem_h0CurlSubmodule_iff, mem_iInter, mem_ofPred_eq,
      memH0CurlOn_iff]
    exact ⟨fun h Φ ↦ h.2.2 Φ.1 Φ.2, fun h ↦ ⟨Lp.memLp _, Lp.memLp _, fun Φ hΦ ↦ h ⟨Φ, hΦ⟩⟩⟩
  rw [heq]; refine isClosed_iInter fun Φ ↦ ?_
  obtain ⟨hmΦ, hmc⟩ := memLp_contDiff_on_bounded' hbdd Φ.2
  have h1 : (fun p : HCurlGraphAmbient Ω ↦ ∫ x in Ω, ⟪(p 0) x, classicalCurlVec3C Φ.1 x⟫_ℂ) =
      fun p ↦ ⟪p 0, hmc.toLp _⟫_ℂ := funext fun p ↦ (L2.inner_toLp (p 0) hmc).symm
  have h2 : (fun p : HCurlGraphAmbient Ω ↦ ∫ x in Ω, ⟪(p 1) x, Φ.1 x⟫_ℂ) =
      fun p ↦ ⟪p 1, hmΦ.toLp _⟫_ℂ := funext fun p ↦ (L2.inner_toLp (p 1) hmΦ).symm
  change IsClosed {p : HCurlGraphAmbient Ω |
    (fun q : HCurlGraphAmbient Ω ↦ ∫ x in Ω, ⟪(q 0) x, classicalCurlVec3C Φ.1 x⟫_ℂ) p =
    (fun q : HCurlGraphAmbient Ω ↦ ∫ x in Ω, ⟪(q 1) x, Φ.1 x⟫_ℂ) p}
  rw [h1, h2]
  exact isClosed_eq ((PiLp.continuous_apply 2 _ 0).inner continuous_const)
    ((PiLp.continuous_apply 2 _ 1).inner continuous_const)

/-- Completeness of $\mathbf{H}_0(\mathrm{curl}, \Omega)$ for bounded $\Omega$. -/
instance instCompleteSpaceH0CurlSubmodule {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω) :
    CompleteSpace (h0CurlSubmodule hbdd) := (isClosed_h0CurlSubmodule hbdd).completeSpace_coe

/-- The complex Hilbert space $\mathbf{H}_0(\mathrm{curl}, \Omega)$. -/
abbrev H0CurlSpace {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω) : Type :=
  ↥(h0CurlSubmodule hbdd)

lemma h0CurlSubmodule_le_hcurlGraphSubmodule {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω) :
    h0CurlSubmodule hbdd ≤ hcurlGraphSubmodule Ω :=
  fun _ hp ↦ (hp.hasTangentialTraceOn_zero 0).2.2.1

/-- Continuous inclusion $\mathbf{H}_0(\mathrm{curl}, \Omega) \hookrightarrow
\mathbf{H}(\mathrm{curl}, \Omega)$. -/
def h0CurlToHCurl {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω) :
    H0CurlSpace hbdd →L[ℂ] HCurlSpace Ω :=
  (h0CurlSubmodule hbdd).subtypeL.codRestrict (hcurlGraphSubmodule Ω) fun u ↦
    h0CurlSubmodule_le_hcurlGraphSubmodule hbdd u.2
@[simp, grind =] lemma h0CurlToHCurl_apply {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    (u : H0CurlSpace hbdd) : ((h0CurlToHCurl hbdd u : HCurlSpace Ω) : HCurlGraphAmbient Ω) = u.1 :=
  rfl
/-- Underlying $L^2(\Omega)$ field component of $u \in \mathbf{H}_0(\mathrm{curl}, \Omega)$. -/
def h0Val {Ω : Set Euclid3} {hbdd : Bornology.IsBounded Ω} (u : H0CurlSpace hbdd) :
    Lp Vec3C 2 (volume.restrict Ω) := hcurlVal (h0CurlToHCurl hbdd u)
/-- Underlying $L^2(\Omega)$ weak curl of $u \in \mathbf{H}_0(\mathrm{curl}, \Omega)$. -/
def h0Curl {Ω : Set Euclid3} {hbdd : Bornology.IsBounded Ω} (u : H0CurlSpace hbdd) :
    Lp Vec3C 2 (volume.restrict Ω) := hcurlCurl (h0CurlToHCurl hbdd u)
@[simp, grind =] lemma h0Val_def {Ω : Set Euclid3} {hbdd : Bornology.IsBounded Ω}
    (u : H0CurlSpace hbdd) : h0Val u = u.1 0 := rfl
@[simp, grind =] lemma h0Curl_def {Ω : Set Euclid3} {hbdd : Bornology.IsBounded Ω}
    (u : H0CurlSpace hbdd) : h0Curl u = u.1 1 := rfl
@[simp] lemma norm_h0CurlToHCurl {Ω : Set Euclid3} (hbdd : Bornology.IsBounded Ω)
    (u : H0CurlSpace hbdd) : ‖h0CurlToHCurl hbdd u‖ = ‖u‖ := rfl
lemma h0CurlSpace_norm_sq_eq {Ω : Set Euclid3} {hbdd : Bornology.IsBounded Ω}
    (u : H0CurlSpace hbdd) : ‖u‖ ^ 2 = ‖h0Val u‖ ^ 2 + ‖h0Curl u‖ ^ 2 := by
  rw [← norm_h0CurlToHCurl hbdd u, hcurlSpace_norm_sq_eq]; rfl

/-- Ambient $\ell^2$ product space for $\mathbf{H}^+(\mathrm{curl}, \Omega)$. -/
abbrev HPlusCurlAmbient (Ω : Set Euclid3) (G : GaussGreenBundle 3) : Type :=
  WithLp 2 (HCurlGraphAmbient Ω × Lp Vec3C 2 (G.boundaryMeasure.restrict (frontier Ω)))

private lemma memLp_boundary_contDiff_on_bounded {Ω : Set Euclid3} {G : GaussGreenBundle 3}
    (hbdd : Bornology.IsBounded Ω) (hGG : IsGaussGreenBoundaryDomain Ω G)
    {Φ : Euclid3 → Vec3C} (hΦ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ) :
    MemLp Φ 2 (G.boundaryMeasure.restrict (frontier Ω)) := by
  have : IsFiniteMeasure G.boundaryMeasure := (isGaussGreenBoundaryDomain_iff.mp hGG).2.2.2.1
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : Euclid3)
  have hfr : frontier Ω ⊆ closedBall (0 : Euclid3) R :=
    frontier_subset_closure.trans (closure_minimal hR isClosed_closedBall)
  obtain ⟨C, hC⟩ := (ProperSpace.isCompact_closedBall (0 : Euclid3) R).exists_bound_of_continuousOn
    hΦ.continuous.continuousOn
  refine MemLp.of_bound hΦ.continuous.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx; exact hC x (hfr hx)

lemma measurable_realToVec3C' : Measurable (realToVec3C : Euclid3 → Vec3C) :=
  ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℂ)).comp
    (continuous_pi fun j ↦ Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ j))).measurable

private lemma memLp_normal_dot_on_frontier {Ω : Set Euclid3} {G : GaussGreenBundle 3}
    (hGG : IsGaussGreenBoundaryDomain Ω G)
    (q : Lp Vec3C 2 (G.boundaryMeasure.restrict (frontier Ω))) :
    MemLp (fun x ↦ ⟪realToVec3C (G.outwardNormal x), q x⟫_ℂ) 2
      (G.boundaryMeasure.restrict (frontier Ω)) ∧
      eLpNorm (fun x ↦ ⟪realToVec3C (G.outwardNormal x), q x⟫_ℂ) 2
          (G.boundaryMeasure.restrict (frontier Ω)) ≤
        eLpNorm q 2 (G.boundaryMeasure.restrict (frontier Ω)) := by
  let σ := G.boundaryMeasure.restrict (frontier Ω)
  have hgg := isGaussGreenBoundaryDomain_iff.mp hGG
  have haes : AEStronglyMeasurable (fun x ↦ ⟪realToVec3C (G.outwardNormal x), q x⟫_ℂ) σ :=
    (measurable_realToVec3C'.comp hgg.2.2.2.2.2.1).aestronglyMeasurable.inner
      (Lp.aestronglyMeasurable q)
  have hae : ∀ᵐ x ∂σ, ‖⟪realToVec3C (G.outwardNormal x), q x⟫_ℂ‖₊ ≤ (1 : ℝ≥0) * ‖q x‖₊ := by
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
    change ‖⟪realToVec3C (G.outwardNormal x), q x⟫_ℂ‖ ≤ 1 * ‖q x‖
    calc ‖⟪realToVec3C (G.outwardNormal x), q x⟫_ℂ‖
      _ ≤ ‖realToVec3C (G.outwardNormal x)‖ * ‖q x‖ := norm_inner_le_norm _ _
      _ = 1 * ‖q x‖ := by rw [norm_realToVec3C, hgg.2.2.2.2.2.2.1 x hx]
  have hle : eLpNorm (fun x ↦ ⟪realToVec3C (G.outwardNormal x), q x⟫_ℂ) 2 σ ≤ eLpNorm q 2 σ := by
    simpa using eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul haes hae 2
  exact ⟨hle.trans_lt (Lp.eLpNorm_lt_top q), hle⟩

private def normalDotBoundaryCLM {Ω : Set Euclid3} {G : GaussGreenBundle 3}
    (hGG : IsGaussGreenBoundaryDomain Ω G) :
    Lp Vec3C 2 (G.boundaryMeasure.restrict (frontier Ω)) →L[ℂ]
      Lp ℂ 2 (G.boundaryMeasure.restrict (frontier Ω)) :=
  LinearMap.mkContinuous
    { toFun := fun q ↦ (memLp_normal_dot_on_frontier hGG q).1.toLp _
      map_add' := fun q₁ q₂ ↦ by
        ext1
        filter_upwards [(memLp_normal_dot_on_frontier hGG (q₁ + q₂)).1.coeFn_toLp,
          Lp.coeFn_add ((memLp_normal_dot_on_frontier hGG q₁).1.toLp _)
            ((memLp_normal_dot_on_frontier hGG q₂).1.toLp _),
          (memLp_normal_dot_on_frontier hGG q₁).1.coeFn_toLp,
          (memLp_normal_dot_on_frontier hGG q₂).1.coeFn_toLp, Lp.coeFn_add q₁ q₂]
          with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, inner_add_right]
      map_smul' := fun c q ↦ by
        ext1
        filter_upwards [(memLp_normal_dot_on_frontier hGG (c • q)).1.coeFn_toLp,
          Lp.coeFn_smul c ((memLp_normal_dot_on_frontier hGG q).1.toLp _),
          (memLp_normal_dot_on_frontier hGG q).1.coeFn_toLp, Lp.coeFn_smul c q]
          with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply,
          inner_smul_right, smul_eq_mul] }
    1 fun q ↦ by
      rw [one_mul]; change ‖(memLp_normal_dot_on_frontier hGG q).1.toLp _‖ ≤ ‖q‖
      rw [Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top q) (memLp_normal_dot_on_frontier hGG q).2

private lemma normalDotBoundaryCLM_eq_zero_iff {Ω : Set Euclid3} {G : GaussGreenBundle 3}
    (hGG : IsGaussGreenBoundaryDomain Ω G)
    (q : Lp Vec3C 2 (G.boundaryMeasure.restrict (frontier Ω))) :
    normalDotBoundaryCLM hGG q = 0 ↔
      ∀ᵐ x ∂(G.boundaryMeasure.restrict (frontier Ω)),
        ⟪realToVec3C (G.outwardNormal x), q x⟫_ℂ = 0 := by
  let σ := G.boundaryMeasure.restrict (frontier Ω)
  refine ⟨fun h0 ↦ ?_, fun hae ↦ ?_⟩
  · have h' : (normalDotBoundaryCLM hGG q : Euclid3 → ℂ) =ᵐ[σ] 0 :=
      h0 ▸ Lp.coeFn_zero ℂ 2 σ
    exact (memLp_normal_dot_on_frontier hGG q).1.coeFn_toLp.symm.trans h'
  · ext1
    exact ((memLp_normal_dot_on_frontier hGG q).1.coeFn_toLp.trans hae).trans
      (Lp.coeFn_zero ℂ 2 σ).symm

/-- Closed submodule $\mathbf{H}^+(\mathrm{curl}, \Omega) \subseteq
\mathrm{HPlusCurlAmbient}\,\Omega\,G$. -/
def hPlusCurlSubmodule {Ω : Set Euclid3} {G : GaussGreenBundle 3}
    (hbdd : Bornology.IsBounded Ω) (hGG : IsGaussGreenBoundaryDomain Ω G) :
    Submodule ℂ (HPlusCurlAmbient Ω G) where
  carrier := {p | p.fst ∈ hcurlGraphSubmodule Ω ∧
    HasTangentialTraceOn Ω G.boundaryMeasure (p.fst 0) (p.fst 1) p.snd ∧
    ∀ᵐ x ∂(G.boundaryMeasure.restrict (frontier Ω)),
      ⟪realToVec3C (G.outwardNormal x), p.snd x⟫_ℂ = 0}
  zero_mem' := by
    have : IsFiniteMeasure G.boundaryMeasure := (isGaussGreenBoundaryDomain_iff.mp hGG).2.2.2.1
    have h0 := Submodule.zero_mem (hcurlGraphSubmodule Ω)
    refine ⟨h0, ⟨Lp.memLp _, Lp.memLp _, h0, (Lp.memLp _).integrable one_le_two,
      fun Φ hΦ ↦ ?_⟩, ?_⟩
    · obtain ⟨hmΦ, hmc⟩ := memLp_contDiff_on_bounded' hbdd hΦ
      have hmΦ_bd := memLp_boundary_contDiff_on_bounded hbdd hGG hΦ
      rw [← L2.inner_toLp _ hmc, ← L2.inner_toLp _ hmΦ, ← L2.inner_toLp _ hmΦ_bd]
      change ⟪(0 : Lp Vec3C 2 _), hmc.toLp _⟫_ℂ - ⟪(0 : Lp Vec3C 2 _), hmΦ.toLp _⟫_ℂ =
        ⟪(0 : Lp Vec3C 2 _), hmΦ_bd.toLp _⟫_ℂ; simp
    · filter_upwards [Lp.coeFn_zero Vec3C 2 (G.boundaryMeasure.restrict (frontier Ω))] with x hx
      change ⟪realToVec3C (G.outwardNormal x), (0 : Lp Vec3C 2 _) x⟫_ℂ = 0
      rw [hx, Pi.zero_apply, inner_zero_right]
  add_mem' {P Q} hP hQ := by
    have : IsFiniteMeasure G.boundaryMeasure := (isGaussGreenBoundaryDomain_iff.mp hGG).2.2.2.1
    have hfst := Submodule.add_mem _ hP.1 hQ.1
    refine ⟨hfst, ⟨Lp.memLp _, Lp.memLp _, hfst, (Lp.memLp _).integrable one_le_two,
      fun Φ hΦ ↦ ?_⟩, ?_⟩
    · obtain ⟨hmΦ, hmc⟩ := memLp_contDiff_on_bounded' hbdd hΦ
      have hmΦ_bd := memLp_boundary_contDiff_on_bounded hbdd hGG hΦ
      have h1 := hP.2.1.2.2.2.2 Φ hΦ; have h2 := hQ.2.1.2.2.2.2 Φ hΦ
      rw [← L2.inner_toLp _ hmc, ← L2.inner_toLp _ hmΦ, ← L2.inner_toLp _ hmΦ_bd] at h1 h2 ⊢
      change ⟪P.fst 0 + Q.fst 0, hmc.toLp _⟫_ℂ - ⟪P.fst 1 + Q.fst 1, hmΦ.toLp _⟫_ℂ =
        ⟪P.snd + Q.snd, hmΦ_bd.toLp _⟫_ℂ
      rw [inner_add_left, inner_add_left, inner_add_left]; linear_combination h1 + h2
    · rw [← normalDotBoundaryCLM_eq_zero_iff hGG]
      change normalDotBoundaryCLM hGG (P.snd + Q.snd) = 0
      rw [map_add, (normalDotBoundaryCLM_eq_zero_iff hGG P.snd).mpr hP.2.2,
        (normalDotBoundaryCLM_eq_zero_iff hGG Q.snd).mpr hQ.2.2, add_zero]
  smul_mem' c {P} hP := by
    have : IsFiniteMeasure G.boundaryMeasure := (isGaussGreenBoundaryDomain_iff.mp hGG).2.2.2.1
    have hfst := Submodule.smul_mem _ c hP.1
    refine ⟨hfst, ⟨Lp.memLp _, Lp.memLp _, hfst, (Lp.memLp _).integrable one_le_two,
      fun Φ hΦ ↦ ?_⟩, ?_⟩
    · obtain ⟨hmΦ, hmc⟩ := memLp_contDiff_on_bounded' hbdd hΦ
      have hmΦ_bd := memLp_boundary_contDiff_on_bounded hbdd hGG hΦ
      have h1 := hP.2.1.2.2.2.2 Φ hΦ
      rw [← L2.inner_toLp _ hmc, ← L2.inner_toLp _ hmΦ, ← L2.inner_toLp _ hmΦ_bd] at h1 ⊢
      change ⟪c • P.fst 0, hmc.toLp _⟫_ℂ - ⟪c • P.fst 1, hmΦ.toLp _⟫_ℂ =
        ⟪c • P.snd, hmΦ_bd.toLp _⟫_ℂ
      rw [inner_smul_left, inner_smul_left, inner_smul_left, ← mul_sub, h1]
    · rw [← normalDotBoundaryCLM_eq_zero_iff hGG]
      change normalDotBoundaryCLM hGG (c • P.snd) = 0
      rw [map_smul, (normalDotBoundaryCLM_eq_zero_iff hGG P.snd).mpr hP.2.2, smul_zero]

lemma hPlusCurlSubmodule_def {Ω : Set Euclid3} {G : GaussGreenBundle 3}
    (hbdd : Bornology.IsBounded Ω) (hGG : IsGaussGreenBoundaryDomain Ω G) :
    (hPlusCurlSubmodule hbdd hGG : Set (HPlusCurlAmbient Ω G)) =
      {p | p.fst ∈ hcurlGraphSubmodule Ω ∧
        HasTangentialTraceOn Ω G.boundaryMeasure (p.fst 0) (p.fst 1) p.snd ∧
        ∀ᵐ x ∂(G.boundaryMeasure.restrict (frontier Ω)),
          ⟪realToVec3C (G.outwardNormal x), p.snd x⟫_ℂ = 0} := rfl
@[simp, grind =] lemma mem_hPlusCurlSubmodule_iff {Ω : Set Euclid3} {G : GaussGreenBundle 3}
    {hbdd : Bornology.IsBounded Ω} {hGG : IsGaussGreenBoundaryDomain Ω G}
    {p : HPlusCurlAmbient Ω G} :
    p ∈ hPlusCurlSubmodule hbdd hGG ↔
      p.fst ∈ hcurlGraphSubmodule Ω ∧
      HasTangentialTraceOn Ω G.boundaryMeasure (p.fst 0) (p.fst 1) p.snd ∧
      ∀ᵐ x ∂(G.boundaryMeasure.restrict (frontier Ω)),
        ⟪realToVec3C (G.outwardNormal x), p.snd x⟫_ℂ = 0 := Iff.rfl

/-- $\mathbf{H}^+(\mathrm{curl}, \Omega)$ is closed in its ambient $\ell^2$ product space. -/
theorem isClosed_hPlusCurlSubmodule {Ω : Set Euclid3} {G : GaussGreenBundle 3}
    (hbdd : Bornology.IsBounded Ω) (hGG : IsGaussGreenBoundaryDomain Ω G) :
    IsClosed (hPlusCurlSubmodule hbdd hGG : Set (HPlusCurlAmbient Ω G)) := by
  have : IsFiniteMeasure G.boundaryMeasure := (isGaussGreenBoundaryDomain_iff.mp hGG).2.2.2.1
  have heq : (hPlusCurlSubmodule hbdd hGG : Set (HPlusCurlAmbient Ω G)) =
      (WithLp.fstL 2 ℂ (HCurlGraphAmbient Ω) _ ⁻¹' (hcurlGraphSubmodule Ω : Set _)) ∩
      (⋂ Φ : {Φ : Euclid3 → Vec3C // ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ},
        {p : HPlusCurlAmbient Ω G |
          (∫ x in Ω, ⟪(p.fst 0) x, classicalCurlVec3C Φ.1 x⟫_ℂ) -
              (∫ x in Ω, ⟪(p.fst 1) x, Φ.1 x⟫_ℂ) =
            ∫ x in frontier Ω, ⟪p.snd x, Φ.1 x⟫_ℂ ∂G.boundaryMeasure}) ∩
      ((normalDotBoundaryCLM hGG).comp (WithLp.sndL 2 ℂ (HCurlGraphAmbient Ω) _)).ker := by
    ext p
    simp only [SetLike.mem_coe, mem_hPlusCurlSubmodule_iff, mem_inter_iff, mem_preimage,
      WithLp.fstL_apply, mem_iInter, mem_ofPred_eq, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, WithLp.sndL_apply,
      normalDotBoundaryCLM_eq_zero_iff hGG]
    refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, fun Φ ↦ h2.2.2.2.2 Φ.1 Φ.2⟩, h3⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, ⟨Lp.memLp _, Lp.memLp _, h1,
        (Lp.memLp _).integrable one_le_two, fun Φ hΦ ↦ h2 ⟨Φ, hΦ⟩⟩, h3⟩⟩
  rw [heq]
  have hcf := (WithLp.fstL 2 ℂ (HCurlGraphAmbient Ω)
    (Lp Vec3C 2 (G.boundaryMeasure.restrict (frontier Ω)))).continuous
  have hcs := (WithLp.sndL 2 ℂ (HCurlGraphAmbient Ω)
    (Lp Vec3C 2 (G.boundaryMeasure.restrict (frontier Ω)))).continuous
  refine (IsClosed.inter ((isClosed_hcurlGraphSubmodule Ω).preimage hcf) ?_).inter
    (ContinuousLinearMap.isClosed_ker _)
  refine isClosed_iInter fun Φ ↦ ?_
  obtain ⟨hmΦ, hmc⟩ := memLp_contDiff_on_bounded' hbdd Φ.2
  have hmΦ_bd := memLp_boundary_contDiff_on_bounded hbdd hGG Φ.2
  have h1 : (fun p : HPlusCurlAmbient Ω G ↦
      (∫ x in Ω, ⟪(p.fst 0) x, classicalCurlVec3C Φ.1 x⟫_ℂ) -
        (∫ x in Ω, ⟪(p.fst 1) x, Φ.1 x⟫_ℂ)) =
      fun p ↦ ⟪p.fst 0, hmc.toLp _⟫_ℂ - ⟪p.fst 1, hmΦ.toLp _⟫_ℂ :=
    funext fun p ↦ by rw [← L2.inner_toLp _ hmc, ← L2.inner_toLp _ hmΦ]
  have h2 : (fun p : HPlusCurlAmbient Ω G ↦
      ∫ x in frontier Ω, ⟪p.snd x, Φ.1 x⟫_ℂ ∂G.boundaryMeasure) =
      fun p ↦ ⟪p.snd, hmΦ_bd.toLp _⟫_ℂ := funext fun p ↦ (L2.inner_toLp (p.snd) hmΦ_bd).symm
  change IsClosed {p : HPlusCurlAmbient Ω G |
    (fun q : HPlusCurlAmbient Ω G ↦
      (∫ x in Ω, ⟪(q.fst 0) x, classicalCurlVec3C Φ.1 x⟫_ℂ) -
        (∫ x in Ω, ⟪(q.fst 1) x, Φ.1 x⟫_ℂ)) p =
    (fun q : HPlusCurlAmbient Ω G ↦
      ∫ x in frontier Ω, ⟪q.snd x, Φ.1 x⟫_ℂ ∂G.boundaryMeasure) p}
  rw [h1, h2]
  exact isClosed_eq
    ((((PiLp.continuous_apply 2 _ 0).comp hcf).inner continuous_const).sub
      (((PiLp.continuous_apply 2 _ 1).comp hcf).inner continuous_const))
    (hcs.inner continuous_const)

/-- Completeness of $\mathbf{H}^+(\mathrm{curl}, \Omega)$ on bounded Gauss–Green domains. -/
instance instCompleteSpaceHPlusCurlSubmodule {Ω : Set Euclid3} {G : GaussGreenBundle 3}
    (hbdd : Bornology.IsBounded Ω) (hGG : IsGaussGreenBoundaryDomain Ω G) :
    CompleteSpace (hPlusCurlSubmodule hbdd hGG) :=
  (isClosed_hPlusCurlSubmodule hbdd hGG).completeSpace_coe

/-- The complex Hilbert space $\mathbf{H}^+(\mathrm{curl}, \Omega)$. -/
abbrev HPlusCurlSpace {Ω : Set Euclid3} {G : GaussGreenBundle 3}
    (hbdd : Bornology.IsBounded Ω) (hGG : IsGaussGreenBoundaryDomain Ω G) : Type :=
  ↥(hPlusCurlSubmodule hbdd hGG)

/-- Continuous inclusion $\mathbf{H}^+(\mathrm{curl}, \Omega) \hookrightarrow
\mathbf{H}(\mathrm{curl}, \Omega)$. -/
def hplusCurlToHCurl {Ω : Set Euclid3} {G : GaussGreenBundle 3}
    (hbdd : Bornology.IsBounded Ω) (hGG : IsGaussGreenBoundaryDomain Ω G) :
    HPlusCurlSpace hbdd hGG →L[ℂ] HCurlSpace Ω :=
  ((WithLp.fstL 2 ℂ (HCurlGraphAmbient Ω) _).comp
    (hPlusCurlSubmodule hbdd hGG).subtypeL).codRestrict
      (hcurlGraphSubmodule Ω) fun u ↦ (mem_hPlusCurlSubmodule_iff.mp u.2).1
/-- Continuous linear trace map from $\mathbf{H}^+(\mathrm{curl}, \Omega)$ onto $L^2(\Gamma)$. -/
def hplusTraceCLM {Ω : Set Euclid3} {G : GaussGreenBundle 3}
    (hbdd : Bornology.IsBounded Ω) (hGG : IsGaussGreenBoundaryDomain Ω G) :
    HPlusCurlSpace hbdd hGG →L[ℂ] Lp Vec3C 2 (G.boundaryMeasure.restrict (frontier Ω)) :=
  (WithLp.sndL 2 ℂ (HCurlGraphAmbient Ω) _).comp (hPlusCurlSubmodule hbdd hGG).subtypeL
/-- Underlying $L^2(\Omega)$ field component of $u \in \mathbf{H}^+(\mathrm{curl}, \Omega)$. -/
def hplusVal {Ω : Set Euclid3} {G : GaussGreenBundle 3}
    {hbdd : Bornology.IsBounded Ω} {hGG : IsGaussGreenBoundaryDomain Ω G}
    (u : HPlusCurlSpace hbdd hGG) : Lp Vec3C 2 (volume.restrict Ω) :=
  hcurlVal (hplusCurlToHCurl hbdd hGG u)
/-- Underlying $L^2(\Omega)$ weak curl of $u \in \mathbf{H}^+(\mathrm{curl}, \Omega)$. -/
def hplusCurl {Ω : Set Euclid3} {G : GaussGreenBundle 3}
    {hbdd : Bornology.IsBounded Ω} {hGG : IsGaussGreenBoundaryDomain Ω G}
    (u : HPlusCurlSpace hbdd hGG) : Lp Vec3C 2 (volume.restrict Ω) :=
  hcurlCurl (hplusCurlToHCurl hbdd hGG u)
/-- Tangential trace $\gamma^T u \in L^2_t(\Gamma)$ of
$u \in \mathbf{H}^+(\mathrm{curl}, \Omega)$. -/
def hplusTrace {Ω : Set Euclid3} {G : GaussGreenBundle 3}
    {hbdd : Bornology.IsBounded Ω} {hGG : IsGaussGreenBoundaryDomain Ω G}
    (u : HPlusCurlSpace hbdd hGG) : Lp Vec3C 2 (G.boundaryMeasure.restrict (frontier Ω)) :=
  hplusTraceCLM hbdd hGG u
@[simp, grind =] lemma hplusVal_def {Ω : Set Euclid3} {G : GaussGreenBundle 3}
    {hbdd : Bornology.IsBounded Ω} {hGG : IsGaussGreenBoundaryDomain Ω G}
    (u : HPlusCurlSpace hbdd hGG) : hplusVal u = u.1.fst 0 := rfl
@[simp, grind =] lemma hplusCurl_def {Ω : Set Euclid3} {G : GaussGreenBundle 3}
    {hbdd : Bornology.IsBounded Ω} {hGG : IsGaussGreenBoundaryDomain Ω G}
    (u : HPlusCurlSpace hbdd hGG) : hplusCurl u = u.1.fst 1 := rfl
@[simp, grind =] lemma hplusTrace_def {Ω : Set Euclid3} {G : GaussGreenBundle 3}
    {hbdd : Bornology.IsBounded Ω} {hGG : IsGaussGreenBoundaryDomain Ω G}
    (u : HPlusCurlSpace hbdd hGG) : hplusTrace u = u.1.snd := rfl
@[simp] lemma hplusTraceCLM_apply {Ω : Set Euclid3} {G : GaussGreenBundle 3}
    {hbdd : Bornology.IsBounded Ω} {hGG : IsGaussGreenBoundaryDomain Ω G}
    (u : HPlusCurlSpace hbdd hGG) : hplusTraceCLM hbdd hGG u = hplusTrace u := rfl
@[grind =] lemma hcurlVal_hplusCurlToHCurl {Ω : Set Euclid3} {G : GaussGreenBundle 3}
    {hbdd : Bornology.IsBounded Ω} {hGG : IsGaussGreenBoundaryDomain Ω G}
    (u : HPlusCurlSpace hbdd hGG) : hcurlVal (hplusCurlToHCurl hbdd hGG u) = hplusVal u := rfl
@[grind =] lemma hcurlCurl_hplusCurlToHCurl {Ω : Set Euclid3} {G : GaussGreenBundle 3}
    {hbdd : Bornology.IsBounded Ω} {hGG : IsGaussGreenBoundaryDomain Ω G}
    (u : HPlusCurlSpace hbdd hGG) : hcurlCurl (hplusCurlToHCurl hbdd hGG u) = hplusCurl u := rfl

lemma hplusCurlSpace_inner_eq {Ω : Set Euclid3} {G : GaussGreenBundle 3}
    {hbdd : Bornology.IsBounded Ω} {hGG : IsGaussGreenBoundaryDomain Ω G}
    (u v : HPlusCurlSpace hbdd hGG) :
    ⟪u, v⟫_ℂ = ⟪hplusVal u, hplusVal v⟫_ℂ + ⟪hplusCurl u, hplusCurl v⟫_ℂ +
        ⟪hplusTrace u, hplusTrace v⟫_ℂ := by
  change ⟪(u : HPlusCurlAmbient Ω G), (v : HPlusCurlAmbient Ω G)⟫_ℂ = _
  rw [WithLp.prod_inner_apply, PiLp.inner_apply, Fin.sum_univ_two]; rfl
lemma hplusCurlSpace_norm_sq_eq {Ω : Set Euclid3} {G : GaussGreenBundle 3}
    {hbdd : Bornology.IsBounded Ω} {hGG : IsGaussGreenBoundaryDomain Ω G}
    (u : HPlusCurlSpace hbdd hGG) :
    ‖u‖ ^ 2 = ‖hplusVal u‖ ^ 2 + ‖hplusCurl u‖ ^ 2 + ‖hplusTrace u‖ ^ 2 := by
  change ‖(u : HPlusCurlAmbient Ω G)‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; rfl

/-- Isometric embedding $\mathbf{H}_0(\mathrm{curl}, \Omega) \hookrightarrow
\mathbf{H}^+(\mathrm{curl}, \Omega)$. -/
def h0CurlToHPlusCurl {Ω : Set Euclid3} {G : GaussGreenBundle 3}
    (hbdd : Bornology.IsBounded Ω) (hGG : IsGaussGreenBoundaryDomain Ω G) :
    H0CurlSpace hbdd →L[ℂ] HPlusCurlSpace hbdd hGG :=
  (((WithLp.prodContinuousLinearEquiv 2 ℂ (HCurlGraphAmbient Ω) _).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℂ (HCurlGraphAmbient Ω) _)).comp
    (h0CurlSubmodule hbdd).subtypeL).codRestrict (hPlusCurlSubmodule hbdd hGG) fun u ↦ by
    have : IsFiniteMeasure G.boundaryMeasure := (isGaussGreenBoundaryDomain_iff.mp hGG).2.2.2.1
    rw [mem_hPlusCurlSubmodule_iff]
    have htr := u.2.hasTangentialTraceOn_zero G.boundaryMeasure
    refine ⟨h0CurlSubmodule_le_hcurlGraphSubmodule hbdd u.2,
      ⟨htr.1, htr.2.1, htr.2.2.1, (Lp.memLp _).integrable one_le_two, fun Φ hΦ ↦ ?_⟩, ?_⟩
    · have hbd : ∫ x in frontier Ω,
          ⟪(0 : Lp Vec3C 2 (G.boundaryMeasure.restrict (frontier Ω))) x, Φ x⟫_ℂ
            ∂G.boundaryMeasure = 0 :=
        integral_eq_zero_of_ae ((Lp.coeFn_zero Vec3C 2 _).mono fun _ hx ↦ by
          dsimp only; rw [hx]; change ⟪(0 : Vec3C), _⟫_ℂ = 0; simp)
      change (∫ x in Ω, ⟪(u.1 0) x, classicalCurlVec3C Φ x⟫_ℂ) -
          (∫ x in Ω, ⟪(u.1 1) x, Φ x⟫_ℂ) =
        ∫ x in frontier Ω,
          ⟪(0 : Lp Vec3C 2 (G.boundaryMeasure.restrict (frontier Ω))) x, Φ x⟫_ℂ
            ∂G.boundaryMeasure
      rw [hbd]; simpa using htr.2.2.2.2 Φ hΦ
    · filter_upwards [Lp.coeFn_zero Vec3C 2 (G.boundaryMeasure.restrict (frontier Ω))] with x hx
      change ⟪realToVec3C (G.outwardNormal x), (0 : Lp Vec3C 2 _) x⟫_ℂ = 0
      rw [hx, Pi.zero_apply, inner_zero_right]

@[simp, grind =] lemma h0CurlToHPlusCurl_fst {Ω : Set Euclid3} {G : GaussGreenBundle 3}
    (hbdd : Bornology.IsBounded Ω) (hGG : IsGaussGreenBoundaryDomain Ω G)
    (u : H0CurlSpace hbdd) :
    (h0CurlToHPlusCurl hbdd hGG u).1.fst = u.1 := rfl

@[simp, grind =] lemma h0CurlToHPlusCurl_snd {Ω : Set Euclid3} {G : GaussGreenBundle 3}
    (hbdd : Bornology.IsBounded Ω) (hGG : IsGaussGreenBoundaryDomain Ω G)
    (u : H0CurlSpace hbdd) :
    (h0CurlToHPlusCurl hbdd hGG u).1.snd = 0 := rfl

@[grind =] lemma hplusVal_h0CurlToHPlusCurl {Ω : Set Euclid3} {G : GaussGreenBundle 3}
    (hbdd : Bornology.IsBounded Ω) (hGG : IsGaussGreenBoundaryDomain Ω G)
    (u : H0CurlSpace hbdd) :
    hplusVal (h0CurlToHPlusCurl hbdd hGG u) = h0Val u := rfl

@[grind =] lemma hplusCurl_h0CurlToHPlusCurl {Ω : Set Euclid3} {G : GaussGreenBundle 3}
    (hbdd : Bornology.IsBounded Ω) (hGG : IsGaussGreenBoundaryDomain Ω G)
    (u : H0CurlSpace hbdd) :
    hplusCurl (h0CurlToHPlusCurl hbdd hGG u) = h0Curl u := rfl

@[grind =] lemma hplusTrace_h0CurlToHPlusCurl {Ω : Set Euclid3} {G : GaussGreenBundle 3}
    (hbdd : Bornology.IsBounded Ω) (hGG : IsGaussGreenBoundaryDomain Ω G)
    (u : H0CurlSpace hbdd) :
    hplusTrace (h0CurlToHPlusCurl hbdd hGG u) = 0 := rfl

end GeometricHypothesesAndMaxwellSpaces

section MeasurableTangentFrameAndParseval

/-- Explicit Borel-measurable unit first tangent vector field on $\mathbb{R}^3$. -/
def canonicalTangentVec1 (ν : Euclid3) : Euclid3 :=
  let e : Euclid3 := if |ν 0| ≤ 3 / 4 then EuclideanSpace.single 0 1 else EuclideanSpace.single 1 1
  let w : Euclid3 := e - ⟪ν, e⟫_ℝ • ν
  ‖w‖⁻¹ • w

/-- Explicit Borel-measurable second tangent vector field $ν \times τ_1(ν)$ on $\mathbb{R}^3$. -/
def canonicalTangentVec2 (ν : Euclid3) : Euclid3 :=
  WithLp.toLp 2 (ν.ofLp ⨯₃ (canonicalTangentVec1 ν).ofLp)

lemma measurable_canonicalTangentVec1 : Measurable canonicalTangentVec1 := by
  have hs : MeasurableSet {ν : Euclid3 | |ν 0| ≤ (3 / 4 : ℝ)} :=
    (isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 _ 0)) continuous_const).measurableSet
  let e : Euclid3 → Euclid3 := fun ν ↦
    if |ν 0| ≤ 3 / 4 then EuclideanSpace.single 0 1 else EuclideanSpace.single 1 1
  have he : Measurable e := Measurable.ite hs measurable_const measurable_const
  have hw : Measurable (fun ν : Euclid3 ↦ e ν - ⟪ν, e ν⟫_ℝ • ν) :=
    he.sub (((continuous_inner (𝕜 := ℝ)).measurable.comp (measurable_id.prodMk he)).smul
      measurable_id)
  exact hw.norm.inv.smul hw

lemma measurable_canonicalTangentVec2 : Measurable canonicalTangentVec2 := by
  have h0 : Measurable (fun ν : Euclid3 ↦ ν.ofLp) := (PiLp.continuous_ofLp 2 _).measurable
  have h1 : Measurable (fun ν : Euclid3 ↦ (canonicalTangentVec1 ν).ofLp) :=
    (PiLp.continuous_ofLp 2 _).measurable.comp measurable_canonicalTangentVec1
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun j ↦ ?_)
  have hc (m : Fin 3) (f : Euclid3 → Fin 3 → ℝ) (hf : Measurable f) :
      Measurable (fun ν ↦ f ν m) := (continuous_apply m).measurable.comp hf
  fin_cases j
  · exact ((hc 1 _ h0).mul (hc 2 _ h1)).sub ((hc 2 _ h0).mul (hc 1 _ h1))
  · exact ((hc 2 _ h0).mul (hc 0 _ h1)).sub ((hc 0 _ h0).mul (hc 2 _ h1))
  · exact ((hc 0 _ h0).mul (hc 1 _ h1)).sub ((hc 1 _ h0).mul (hc 0 _ h1))

/-- Whenever `‖ν‖ = 1`, `{ν, canonicalTangentVec1 ν, canonicalTangentVec2 ν}` is orthonormal. -/
lemma canonicalTangentFrame_orthonormal_of_norm_eq_one {ν : Euclid3} (hν : ‖ν‖ = 1) :
    ‖canonicalTangentVec1 ν‖ = 1 ∧ ‖canonicalTangentVec2 ν‖ = 1 ∧
      ⟪ν, canonicalTangentVec1 ν⟫_ℝ = 0 ∧ ⟪ν, canonicalTangentVec2 ν⟫_ℝ = 0 ∧
      ⟪canonicalTangentVec1 ν, canonicalTangentVec2 ν⟫_ℝ = 0 := by
  let e : Euclid3 := if |ν 0| ≤ 3 / 4 then EuclideanSpace.single 0 1 else EuclideanSpace.single 1 1
  let w : Euclid3 := e - ⟪ν, e⟫_ℝ • ν
  have he_norm : ‖e‖ = 1 := by dsimp only [e]; split_ifs <;> simp [PiLp.norm_single]
  have hnn : ⟪ν, ν⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he_norm, one_pow]
  have hw_dot : ⟪ν, w⟫_ℝ = 0 := by
    dsimp only [w]; rw [inner_sub_right, inner_smul_right, hnn, mul_one, sub_self]
  have hν_sq : (ν 0) ^ 2 + (ν 1) ^ 2 + (ν 2) ^ 2 = 1 := by
    have hsq : ‖ν‖ ^ 2 = 1 := by rw [hν, one_pow]
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hsq
  have hproj_lt : ⟪ν, e⟫_ℝ ^ 2 < 1 := by
    by_cases h0 : |ν 0| ≤ 3 / 4
    · have hin : ⟪ν, e⟫_ℝ = ν 0 := by
        rw [show e = EuclideanSpace.single 0 1 from ite_eq_left h0,
          EuclideanSpace.inner_single_right, conj_trivial, one_mul]
      rw [hin, ← sq_abs]; nlinarith [abs_nonneg (ν 0)]
    · have hin : ⟪ν, e⟫_ℝ = ν 1 := by
        rw [show e = EuclideanSpace.single 1 1 from ite_eq_right h0,
          EuclideanSpace.inner_single_right, conj_trivial, one_mul]
      have h0_gt : 3 / 4 < |ν 0| := lt_of_not_ge h0
      have h0_sq : (9 / 16 : ℝ) < (ν 0) ^ 2 := by rw [← sq_abs (ν 0)]; nlinarith
      rw [hin]; nlinarith [sq_nonneg (ν 2)]
  have hw_sq : ‖w‖ ^ 2 = 1 - ⟪ν, e⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]; dsimp only [w]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hee, inner_smul_left,
      inner_smul_right, inner_smul_left, inner_smul_right, hnn, real_inner_comm e ν]; ring
  have hw_pos : 0 < ‖w‖ := by
    have hsq : 0 < ‖w‖ ^ 2 := by linarith
    exact lt_of_le_of_ne (norm_nonneg w) fun h0 ↦ by rw [← h0, sq, mul_zero] at hsq; exact hsq.false
  have ht1_norm : ‖canonicalTangentVec1 ν‖ = 1 := by
    change ‖‖w‖⁻¹ • w‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
  have ht1_ortho : ⟪ν, canonicalTangentVec1 ν⟫_ℝ = 0 := by
    change ⟪ν, ‖w‖⁻¹ • w⟫_ℝ = 0; rw [inner_smul_right, hw_dot, mul_zero]
  have hν_t2 : ⟪ν, canonicalTangentVec2 ν⟫_ℝ = 0 := by
    change (canonicalTangentVec2 ν).ofLp ⬝ᵥ ν.ofLp = 0
    rw [dotProduct_comm]; exact dot_self_cross ν.ofLp (canonicalTangentVec1 ν).ofLp
  have ht1_t2 : ⟪canonicalTangentVec1 ν, canonicalTangentVec2 ν⟫_ℝ = 0 := by
    change (canonicalTangentVec2 ν).ofLp ⬝ᵥ (canonicalTangentVec1 ν).ofLp = 0
    rw [dotProduct_comm]; exact dot_cross_self ν.ofLp (canonicalTangentVec1 ν).ofLp
  have ht2_norm : ‖canonicalTangentVec2 ν‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq]
    change (ν.ofLp ⨯₃ (canonicalTangentVec1 ν).ofLp) ⬝ᵥ
        (ν.ofLp ⨯₃ (canonicalTangentVec1 ν).ofLp) = 1
    rw [cross_dot_cross]
    have hdot (a b : Euclid3) : a.ofLp ⬝ᵥ b.ofLp = ⟪a, b⟫_ℝ := by
      rw [PiLp.inner_apply, dotProduct]; exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
    rw [hdot ν ν, hdot (canonicalTangentVec1 ν) (canonicalTangentVec1 ν),
      hdot ν (canonicalTangentVec1 ν), hnn, real_inner_self_eq_norm_sq, ht1_norm, one_pow,
      ht1_ortho]; ring
  exact ⟨ht1_norm, ht2_norm, ht1_ortho, hν_t2, ht1_t2⟩

/-- Pointwise tangential coordinate projection into $\mathbb{C}^2$. -/
def tangentCoords (τ₁ τ₂ : Euclid3 → Euclid3) (x : Euclid3) (v : Vec3C) :
    EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ ⟪realToVec3C (if i = 0 then τ₁ x else τ₂ x), v⟫_ℂ

lemma tangentCoords_def (τ₁ τ₂ : Euclid3 → Euclid3) (x : Euclid3) (v : Vec3C) :
    tangentCoords τ₁ τ₂ x v =
      WithLp.toLp 2 fun i : Fin 2 ↦ ⟪realToVec3C (if i = 0 then τ₁ x else τ₂ x), v⟫_ℂ := rfl
@[simp, grind =] lemma tangentCoords_apply (τ₁ τ₂ : Euclid3 → Euclid3) (x : Euclid3) (v : Vec3C)
    (i : Fin 2) :
    tangentCoords τ₁ τ₂ x v i = ⟪realToVec3C (if i = 0 then τ₁ x else τ₂ x), v⟫_ℂ := rfl
@[simp] lemma tangentCoords_zero (τ₁ τ₂ : Euclid3 → Euclid3) (x : Euclid3) :
    tangentCoords τ₁ τ₂ x 0 = 0 := by ext i; simp
@[simp] lemma tangentCoords_add (τ₁ τ₂ : Euclid3 → Euclid3) (x : Euclid3) (u v : Vec3C) :
    tangentCoords τ₁ τ₂ x (u + v) = tangentCoords τ₁ τ₂ x u + tangentCoords τ₁ τ₂ x v := by
  ext i; simp [inner_add_right]
@[simp] lemma tangentCoords_smul (τ₁ τ₂ : Euclid3 → Euclid3) (x : Euclid3) (c : ℂ) (v : Vec3C) :
    tangentCoords τ₁ τ₂ x (c • v) = c • tangentCoords τ₁ τ₂ x v := by
  ext i; simp [inner_smul_right]

lemma norm_tangentCoords_le {τ₁ τ₂ : Euclid3 → Euclid3} {x : Euclid3}
    (ht1 : ‖τ₁ x‖ ≤ 1) (ht2 : ‖τ₂ x‖ ≤ 1) (v : Vec3C) :
    ‖tangentCoords τ₁ τ₂ x v‖ ≤ Real.sqrt 2 * ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt (by norm_num),
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have h1 : ‖⟪realToVec3C (τ₁ x), v⟫_ℂ‖ ≤ ‖v‖ := (norm_inner_le_norm _ _).trans
    (by simpa [norm_realToVec3C] using mul_le_mul_of_nonneg_right ht1 (norm_nonneg v))
  have h2 : ‖⟪realToVec3C (τ₂ x), v⟫_ℂ‖ ≤ ‖v‖ := (norm_inner_le_norm _ _).trans
    (by simpa [norm_realToVec3C] using mul_le_mul_of_nonneg_right ht2 (norm_nonneg v))
  have h1sq := sq_le_sq₀ (norm_nonneg _) (norm_nonneg v) |>.mpr h1
  have h2sq := sq_le_sq₀ (norm_nonneg _) (norm_nonneg v) |>.mpr h2
  simp only [tangentCoords_apply, ite_true, ite_eq_right (by decide : ¬ (1 : Fin 2) = 0)]
  linarith

private lemma inner_realToVec3C (a b : Euclid3) :
    ⟪realToVec3C a, realToVec3C b⟫_ℂ = (⟪a, b⟫_ℝ : ℂ) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]; push_cast
  exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply, mul_comm]

/-- **Parseval identity on the tangent plane**. -/
theorem norm_tangentCoords_eq_of_orthonormal_of_inner_zero
    {n₀ : Euclid3} {τ₁ τ₂ : Euclid3 → Euclid3} {x : Euclid3}
    (hn₀ : ‖n₀‖ = 1) (ht1 : ‖τ₁ x‖ = 1) (ht2 : ‖τ₂ x‖ = 1)
    (h01 : ⟪n₀, τ₁ x⟫_ℝ = 0) (h02 : ⟪n₀, τ₂ x⟫_ℝ = 0) (h12 : ⟪τ₁ x, τ₂ x⟫_ℝ = 0)
    {v : Vec3C} (hv : ⟪realToVec3C n₀, v⟫_ℂ = 0) :
    ‖tangentCoords τ₁ τ₂ x v‖ = ‖v‖ := by
  let b : Fin 3 → Vec3C := ![realToVec3C n₀, realToVec3C (τ₁ x), realToVec3C (τ₂ x)]
  have hon : Orthonormal ℂ b :=
    ⟨fun i ↦ by fin_cases i <;> simp [b, norm_realToVec3C, hn₀, ht1, ht2], fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
      · simp [b, inner_realToVec3C, h01]
      · simp [b, inner_realToVec3C, h02]
      · exact (inner_realToVec3C _ _).trans
          (congrArg Complex.ofReal ((real_inner_comm _ _).trans h01))
      · simp [b, inner_realToVec3C, h12]
      · exact (inner_realToVec3C _ _).trans
          (congrArg Complex.ofReal ((real_inner_comm _ _).trans h02))
      · exact (inner_realToVec3C _ _).trans
          (congrArg Complex.ofReal ((real_inner_comm _ _).trans h12))⟩
  let bas := basisOfLinearIndependentOfCardEqFinrank hon.linearIndependent (by simp)
  let ob : OrthonormalBasis (Fin 3) ℂ Vec3C := bas.toOrthonormalBasis (by simpa [bas] using hon)
  have hparseval := ob.sum_sq_norm_inner_right v
  have hob_eq (i : Fin 3) : ob i = b i := by
    simp [ob, bas, coe_basisOfLinearIndependentOfCardEqFinrank]
  simp_rw [hob_eq, Fin.sum_univ_three] at hparseval
  have h0_zero : ‖⟪b 0, v⟫_ℂ‖ ^ 2 = 0 := by simp [b, hv]
  rw [h0_zero, zero_add] at hparseval
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simpa [b] using hparseval

lemma memLp_tangentCoords_boundary {Ω : Set Euclid3} {G : GaussGreenBundle 3}
    (hGG : IsGaussGreenBoundaryDomain Ω G)
    (γ : Lp Vec3C 2 (G.boundaryMeasure.restrict (frontier Ω))) :
    MemLp (fun x ↦ tangentCoords (fun y ↦ canonicalTangentVec1 (G.outwardNormal y))
        (fun y ↦ canonicalTangentVec2 (G.outwardNormal y)) x (γ x)) 2
        (G.boundaryMeasure.restrict (frontier Ω)) ∧
      eLpNorm (fun x ↦ tangentCoords (fun y ↦ canonicalTangentVec1 (G.outwardNormal y))
        (fun y ↦ canonicalTangentVec2 (G.outwardNormal y)) x (γ x)) 2
        (G.boundaryMeasure.restrict (frontier Ω)) ≤
        ENNReal.ofReal (Real.sqrt 2) * eLpNorm γ 2 (G.boundaryMeasure.restrict (frontier Ω)) := by
  let σ := G.boundaryMeasure.restrict (frontier Ω)
  have hgg := isGaussGreenBoundaryDomain_iff.mp hGG
  let τ₁ : Euclid3 → Euclid3 := fun y ↦ canonicalTangentVec1 (G.outwardNormal y)
  let τ₂ : Euclid3 → Euclid3 := fun y ↦ canonicalTangentVec2 (G.outwardNormal y)
  have hmeas1 := measurable_realToVec3C'.comp (measurable_canonicalTangentVec1.comp hgg.2.2.2.2.2.1)
  have hmeas2 := measurable_realToVec3C'.comp (measurable_canonicalTangentVec2.comp hgg.2.2.2.2.2.1)
  have haes : AEStronglyMeasurable (fun x ↦ tangentCoords τ₁ τ₂ x (γ x)) σ := by
    have hc1 := AEStronglyMeasurable.inner (𝕜 := ℂ) hmeas1.aestronglyMeasurable
      (Lp.aestronglyMeasurable γ)
    have hc2 := AEStronglyMeasurable.inner (𝕜 := ℂ) hmeas2.aestronglyMeasurable
      (Lp.aestronglyMeasurable γ)
    have hcont : Continuous (fun p : ℂ × ℂ ↦ WithLp.toLp 2 ![p.1, p.2]) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℂ)).comp (continuous_pi fun i ↦ by
        fin_cases i <;> [exact continuous_fst; exact continuous_snd])
    exact (hcont.comp_aestronglyMeasurable (hc1.prodMk hc2)).congr
      (ae_of_all _ fun x ↦ by ext i; fin_cases i <;> rfl)
  let c : ℝ≥0 := ⟨Real.sqrt 2, Real.sqrt_nonneg 2⟩
  have hae_nn : ∀ᵐ x ∂σ, ‖tangentCoords τ₁ τ₂ x (γ x)‖₊ ≤ c * ‖γ x‖₊ := by
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
    have horth := canonicalTangentFrame_orthonormal_of_norm_eq_one (hgg.2.2.2.2.2.2.1 x hx)
    exact norm_tangentCoords_le horth.1.le horth.2.1.le (γ x)
  have hle : eLpNorm (fun x ↦ tangentCoords τ₁ τ₂ x (γ x)) 2 σ ≤
      ENNReal.ofReal (Real.sqrt 2) * eLpNorm γ 2 σ := by
    have hmul := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul haes hae_nn 2
    rw [ENNReal.smul_def, ← ENNReal.ofReal_coe_nnreal] at hmul; exact hmul
  exact ⟨hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top γ)), hle⟩

/-- Bounded linear map extracting local tangential coordinates on $\Gamma$ from $L^2(\Gamma)$. -/
def vecTangentCoordsCLM {Ω : Set Euclid3} {G : GaussGreenBundle 3}
    (hGG : IsGaussGreenBoundaryDomain Ω G) :
    Lp Vec3C 2 (G.boundaryMeasure.restrict (frontier Ω)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Fin 2)) 2 (G.boundaryMeasure.restrict (frontier Ω)) :=
  LinearMap.mkContinuous
    { toFun := fun γ ↦ (memLp_tangentCoords_boundary hGG γ).1.toLp _
      map_add' := fun γ₁ γ₂ ↦ by
        ext1
        filter_upwards [(memLp_tangentCoords_boundary hGG (γ₁ + γ₂)).1.coeFn_toLp,
          Lp.coeFn_add ((memLp_tangentCoords_boundary hGG γ₁).1.toLp _)
            ((memLp_tangentCoords_boundary hGG γ₂).1.toLp _),
          (memLp_tangentCoords_boundary hGG γ₁).1.coeFn_toLp,
          (memLp_tangentCoords_boundary hGG γ₂).1.coeFn_toLp, Lp.coeFn_add γ₁ γ₂]
          with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, tangentCoords_add]
      map_smul' := fun c γ ↦ by
        ext1
        filter_upwards [(memLp_tangentCoords_boundary hGG (c • γ)).1.coeFn_toLp,
          Lp.coeFn_smul c ((memLp_tangentCoords_boundary hGG γ).1.toLp _),
          (memLp_tangentCoords_boundary hGG γ).1.coeFn_toLp, Lp.coeFn_smul c γ]
          with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, tangentCoords_smul] }
    (Real.sqrt 2) fun γ ↦ by
      change ‖(memLp_tangentCoords_boundary hGG γ).1.toLp _‖ ≤ Real.sqrt 2 * ‖γ‖
      rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_ofReal (Real.sqrt_nonneg 2),
        ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top γ))
        (memLp_tangentCoords_boundary hGG γ).2

lemma vecTangentCoordsCLM_apply {Ω : Set Euclid3} {G : GaussGreenBundle 3}
    (hGG : IsGaussGreenBoundaryDomain Ω G)
    (γ : Lp Vec3C 2 (G.boundaryMeasure.restrict (frontier Ω))) :
    vecTangentCoordsCLM hGG γ = (memLp_tangentCoords_boundary hGG γ).1.toLp _ := rfl

lemma vecTangentCoordsCLM_ae_apply {Ω : Set Euclid3} {G : GaussGreenBundle 3}
    (hGG : IsGaussGreenBoundaryDomain Ω G)
    (γ : Lp Vec3C 2 (G.boundaryMeasure.restrict (frontier Ω))) :
    ∀ᵐ x ∂(G.boundaryMeasure.restrict (frontier Ω)),
      (vecTangentCoordsCLM hGG γ) x =
        tangentCoords (fun y ↦ canonicalTangentVec1 (G.outwardNormal y))
          (fun y ↦ canonicalTangentVec2 (G.outwardNormal y)) x (γ x) :=
  (memLp_tangentCoords_boundary hGG γ).1.coeFn_toLp

/-- Bounded linear map sending $u \in \mathbf{H}^+(\mathrm{curl}, \Omega)$ to tangential
coordinates on $\Gamma$. -/
def boundaryTangentCoordsCLM {Ω : Set Euclid3} {G : GaussGreenBundle 3}
    (hbdd : Bornology.IsBounded Ω) (hGG : IsGaussGreenBoundaryDomain Ω G) :
    HPlusCurlSpace hbdd hGG →L[ℂ]
      Lp (EuclideanSpace ℂ (Fin 2)) 2 (G.boundaryMeasure.restrict (frontier Ω)) :=
  (vecTangentCoordsCLM hGG).comp (hplusTraceCLM hbdd hGG)

lemma boundaryTangentCoordsCLM_apply {Ω : Set Euclid3} {G : GaussGreenBundle 3}
    (hbdd : Bornology.IsBounded Ω) (hGG : IsGaussGreenBoundaryDomain Ω G)
    (u : HPlusCurlSpace hbdd hGG) :
    boundaryTangentCoordsCLM hbdd hGG u = vecTangentCoordsCLM hGG (hplusTrace u) := rfl

/-- The boundary tangential coordinate map is an $L^2(\Gamma)$-isometry on tangential traces. -/
theorem norm_boundaryTangentCoordsCLM_apply {Ω : Set Euclid3} {G : GaussGreenBundle 3}
    (hbdd : Bornology.IsBounded Ω) (hGG : IsGaussGreenBoundaryDomain Ω G)
    (u : HPlusCurlSpace hbdd hGG) :
    ‖boundaryTangentCoordsCLM hbdd hGG u‖ = ‖hplusTrace u‖ := by
  let σ := G.boundaryMeasure.restrict (frontier Ω)
  have hgg := isGaussGreenBoundaryDomain_iff.mp hGG
  have hae_norm : ∀ᵐ x ∂σ, ‖(boundaryTangentCoordsCLM hbdd hGG u) x‖ = ‖hplusTrace u x‖ := by
    have hmem := (memLp_tangentCoords_boundary hGG (hplusTrace u)).1
    filter_upwards [hmem.coeFn_toLp, ae_restrict_mem isClosed_frontier.measurableSet,
      (mem_hPlusCurlSubmodule_iff.mp u.2).2.2] with x hto hx htan
    have hval : (boundaryTangentCoordsCLM hbdd hGG u) x = (hmem.toLp _) x := rfl
    rw [hval, hto]
    have horth := canonicalTangentFrame_orthonormal_of_norm_eq_one (hgg.2.2.2.2.2.2.1 x hx)
    exact norm_tangentCoords_eq_of_orthonormal_of_inner_zero (hgg.2.2.2.2.2.2.1 x hx)
      horth.1 horth.2.1 horth.2.2.1 horth.2.2.2.1 horth.2.2.2.2 htan
  rw [Lp.norm_def, Lp.norm_def]; congr 1
  exact eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) hae_norm

end MeasurableTangentFrameAndParseval

end Papers.arxiv_2407_09834

end
