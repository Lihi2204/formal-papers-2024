module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baiyu Liu, Wenlong Yang, "Asymptotic
   symmetry of solutions for reaction-diffusion equations via elliptic geometry",
   arXiv:2409.05366 (v1), https://arxiv.org/abs/2409.05366. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_05366.EllipticGeometry
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Elliptic comparison identities and boundary normal derivatives

This module proves the conformal Laplace-Beltrami equation for the weighted solution `v`, the
Kelvin-transform invariance of `Δ_g` under elliptic reflection (Lemma 5.2), the parabolic
inequality for the compared solution `z_λ` (Lemma 2.1), and the boundary normal derivative
identity on `T_λ` (Lemma 2.2) of Liu and Yang (`arXiv:2409.05366v1`), proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2409_05366.ellipticLaplaceBeltrami_conformalWeight_mul` and
  `Papers.arxiv_2409_05366.ellipticLaplaceBeltrami_weightedSol_eq`: Equation (2.14) for the
  weighted solution `v`.
* `Papers.arxiv_2409_05366.kelvin_laplacian_eq` and
  `Papers.arxiv_2409_05366.ellipticLaplaceBeltrami_comp_ellipticReflect`: the Kelvin
  transform Laplacian identity and invariance of `Δ_g` under `ellipticReflect` (Lemma 5.2).
* `Papers.arxiv_2409_05366.abs_secantCoeff_le`,
  `Papers.arxiv_2409_05366.parabolic_ineq_comparedSol_on`, and
  `Papers.arxiv_2409_05366.parabolic_ineq_comparedSol`: uniform Lipschitz secant bounds
  and the parabolic comparison inequality for `z_λ` (Lemma 2.1).
* `Papers.arxiv_2409_05366.normalDeriv_comparedSol_on_geodesicPlane` and
  `Papers.arxiv_2409_05366.normalDeriv_weightedSol_pos_of_normalDeriv_comparedSol_neg`:
  the boundary normal-derivative identity on `T_λ` (Lemma 2.2).

## Source correspondence

* `ellipticLaplaceBeltrami_weightedSol_eq`: `\label{v_equation}` in `arXiv:2409.05366v1`.
* `parabolic_ineq_comparedSol`: `\label{lemma_zlambda_inequality}` in `arXiv:2409.05366v1`.
* `normalDeriv_weightedSol_pos_of_normalDeriv_comparedSol_neg`:
  `\label{lemma_unit_outer_normal}` in `arXiv:2409.05366v1`.
* `ellipticLaplaceBeltrami_comp_ellipticReflect`:
  `\label{proof_of_operater_identity}` in `arXiv:2409.05366v1`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2409_05366

open Filter InnerProductSpace Laplacian Metric Set Topology
open scoped Gradient RealInnerProductSpace

/-! ### Equation (2.14) and Lemma 5.2 (Kelvin transform & invariance of `Δ_g`) -/

/-- Spatial identity for Equation (2.14). -/
theorem ellipticLaplaceBeltrami_conformalWeight_mul {N : ℕ}
    {g : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hg : ContDiffAt ℝ 2 g x) :
    ellipticLaplaceBeltrami (fun y ↦ conformalWeight N y * g y) x =
      (1 + ‖x‖ ^ 2) ^ (((N : ℝ) + 2) / 2) / 4 * Δ g x +
        (N : ℝ) * ((N : ℝ) - 2) / 4 * (conformalWeight N x * g x) := by
  set p : ℝ := ((N : ℝ) - 2) / 2
  set r2 : ℝ := 1 + ‖x‖ ^ 2
  have hr2_pos : 0 < r2 := by positivity
  have hw_cd : ContDiffAt ℝ 2 (conformalWeight N) x := (contDiff_conformalWeight N 2).contDiffAt
  have hF_cd : ContDiffAt ℝ 2 (fun s : ℝ ↦ (1 + s) ^ p) (‖x‖ ^ 2) :=
    (Real.contDiffAt_rpow_const_of_ne hr2_pos.ne').comp (‖x‖ ^ 2)
      (contDiffAt_const.add contDiffAt_id)
  have hF_d1 : deriv (fun s : ℝ ↦ (1 + s) ^ p) =ᶠ[𝓝 (‖x‖ ^ 2)]
      fun s ↦ p * (1 + s) ^ (p - 1) := by
    have hnhds : {s : ℝ | 0 < 1 + s} ∈ 𝓝 (‖x‖ ^ 2) :=
      (isOpen_lt continuous_const (continuous_const.add continuous_id)).mem_nhds
        (by positivity : 0 < 1 + ‖x‖ ^ 2)
    filter_upwards [hnhds] with s (hs : 0 < 1 + s)
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 s :=
      ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).congr_deriv (by ring)
    exact (((Real.hasStrictDerivAt_rpow_const_of_ne hs.ne' p).hasDerivAt.comp s h1).congr_deriv
      (mul_one _)).deriv
  have hF_d2 : deriv (deriv (fun s : ℝ ↦ (1 + s) ^ p)) (‖x‖ ^ 2) =
      p * (p - 1) * r2 ^ (p - 2) := by
    rw [hF_d1.deriv_eq]
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 (‖x‖ ^ 2) :=
      ((hasDerivAt_const (‖x‖ ^ 2) (1 : ℝ)).add (hasDerivAt_id (‖x‖ ^ 2))).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ p * (1 + s) ^ (p - 1))
        (p * ((p - 1) * (1 + ‖x‖ ^ 2) ^ (p - 1 - 1) * 1)) (‖x‖ ^ 2) :=
      ((Real.hasStrictDerivAt_rpow_const_of_ne hr2_pos.ne' (p - 1)).hasDerivAt.comp
        (‖x‖ ^ 2) h1).const_mul p
    rw [h2.deriv]
    dsimp [r2]
    ring_nf
  have hw_grad : ∇ (conformalWeight N) x = (2 * p * r2 ^ (p - 1)) • x := by
    have h1 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin N) ↦ 1 + ‖y‖ ^ 2) ((2 : ℝ) • x) x := by
      convert TauCeti.hasGradientAt_mul_norm_sq_add (E := EuclideanSpace ℝ (Fin N)) 2 1 x using 1
      ext y; ring
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ p) (p * r2 ^ (p - 1))
        ((fun y : EuclideanSpace ℝ (Fin N) ↦ 1 + ‖y‖ ^ 2) x) :=
      (Real.hasStrictDerivAt_rpow_const_of_ne hr2_pos.ne' p).hasDerivAt
    have h3 : HasGradientAt (conformalWeight N) ((p * r2 ^ (p - 1)) • ((2 : ℝ) • x)) x :=
      HasDerivAt.comp_hasGradientAt
        (g := fun y : EuclideanSpace ℝ (Fin N) ↦ 1 + ‖y‖ ^ 2) h2 h1
    rw [h3.gradient, smul_smul]
    congr 1; ring
  have hw_lap : Δ (conformalWeight N) x =
      4 * p * (p - 1) * ‖x‖ ^ 2 * r2 ^ (p - 2) + 2 * (N : ℝ) * p * r2 ^ (p - 1) := by
    have hcomp : conformalWeight N =
        (fun s : ℝ ↦ (1 + s) ^ p) ∘ fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ 2 := by
      ext y; rfl
    have hnormsq_cd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ 2) x :=
      (contDiff_norm_sq ℝ).contDiffAt
    have hgrad_q : ∇ (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ 2) x = (2 : ℝ) • x := by
      convert TauCeti.gradient_mul_norm_sq_add (E := EuclideanSpace ℝ (Fin N)) 2 0 x using 2
      ext y; ring
    rw [hcomp, ContDiffAt.laplacian_comp (F := fun s : ℝ ↦ (1 + s) ^ p)
      (q := fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ 2) hF_cd hnormsq_cd, hF_d2,
      hF_d1.eq_of_nhds, TauCeti.laplacian_norm_sq, hgrad_q, norm_smul]
    simp only [finrank_euclideanSpace_fin, Real.norm_ofNat]
    ring
  have hv_grad : ∇ (fun y ↦ conformalWeight N y * g y) x =
      conformalWeight N x • ∇ g x + g x • ∇ (conformalWeight N) x := by
    have hf1 : DifferentiableAt ℝ (conformalWeight N) x := hw_cd.differentiableAt (by norm_num)
    have hg1 : DifferentiableAt ℝ g x := hg.differentiableAt (by norm_num)
    apply (toDual ℝ (EuclideanSpace ℝ (Fin N))).injective
    rw [toDual_gradient, show (fun y ↦ conformalWeight N y * g y) = conformalWeight N * g from rfl,
      fderiv_mul hf1 hg1]
    simp only [map_add, map_smul, toDual_gradient]
  have hv_lap : Δ (fun y ↦ conformalWeight N y * g y) x =
      conformalWeight N x * Δ g x + 2 * ⟪∇ (conformalWeight N) x, ∇ g x⟫_ℝ +
        g x * Δ (conformalWeight N) x :=
    hw_cd.laplacian_fun_mul hg
  have hpow1 : r2 ^ (p - 1) * r2 = r2 ^ p := by
    rw [← Real.rpow_add_one hr2_pos.ne']; congr 1; ring
  have hpow2 : r2 ^ (p - 2) * r2 ^ 2 = r2 ^ p := by
    rw [← Real.rpow_natCast r2 2, ← Real.rpow_add hr2_pos]; congr 1; ring
  have hpow_hi : r2 ^ 2 * r2 ^ p = r2 ^ (((N : ℝ) + 2) / 2) := by
    rw [← Real.rpow_natCast r2 2, ← Real.rpow_add hr2_pos]; congr 1; dsimp [p]; ring
  have hinner_v : ⟪x, ∇ (fun y ↦ conformalWeight N y * g y) x⟫_ℝ =
      r2 ^ p * ⟪x, ∇ g x⟫_ℝ + 2 * p * r2 ^ (p - 1) * ‖x‖ ^ 2 * g x := by
    rw [hv_grad, inner_add_right, inner_smul_right, inner_smul_right, hw_grad, inner_smul_right,
      real_inner_self_eq_norm_sq, conformalWeight_def]
    change r2 ^ p * ⟪x, ∇ g x⟫_ℝ + g x * (2 * p * r2 ^ (p - 1) * ‖x‖ ^ 2) = _
    ring
  rw [ellipticLaplaceBeltrami_def, hv_lap, hinner_v, hw_lap, hw_grad, real_inner_smul_left]
  change (r2 / 2) ^ 2 * (r2 ^ p * Δ g x + 2 * (2 * p * r2 ^ (p - 1) * ⟪x, ∇ g x⟫_ℝ) +
      g x * (4 * p * (p - 1) * ‖x‖ ^ 2 * r2 ^ (p - 2) + 2 * (N : ℝ) * p * r2 ^ (p - 1)) -
    2 * ((N : ℝ) - 2) / r2 * (r2 ^ p * ⟪x, ∇ g x⟫_ℝ + 2 * p * r2 ^ (p - 1) * ‖x‖ ^ 2 * g x)) =
    r2 ^ (((N : ℝ) + 2) / 2) / 4 * Δ g x + (N : ℝ) * ((N : ℝ) - 2) / 4 * (r2 ^ p * g x)
  have hgrad_cancel :
      2 * (2 * p * r2 ^ (p - 1) * ⟪x, ∇ g x⟫_ℝ) -
        2 * ((N : ℝ) - 2) / r2 * (r2 ^ p * ⟪x, ∇ g x⟫_ℝ) = 0 := by
    rw [← hpow1]
    have hr20 : r2 ≠ 0 := hr2_pos.ne'
    dsimp [p]; field_simp [hr20]; ring
  have hg_term :
      (r2 / 2) ^ 2 * (g x * (4 * p * (p - 1) * ‖x‖ ^ 2 * r2 ^ (p - 2) +
          2 * (N : ℝ) * p * r2 ^ (p - 1)) -
        2 * ((N : ℝ) - 2) / r2 * (2 * p * r2 ^ (p - 1) * ‖x‖ ^ 2 * g x)) =
      (N : ℝ) * ((N : ℝ) - 2) / 4 * (r2 ^ p * g x) := by
    have hA : r2 ^ 2 * (g x * (4 * p * (p - 1) * ‖x‖ ^ 2 * r2 ^ (p - 2))) =
        4 * p * (p - 1) * ‖x‖ ^ 2 * g x * r2 ^ p := by
      calc _ = 4 * p * (p - 1) * ‖x‖ ^ 2 * g x * (r2 ^ (p - 2) * r2 ^ 2) := by ring
        _ = _ := by rw [hpow2]
    have hB : r2 ^ 2 * (g x * (2 * (N : ℝ) * p * r2 ^ (p - 1))) =
        2 * (N : ℝ) * p * r2 * g x * r2 ^ p := by
      calc _ = 2 * (N : ℝ) * p * r2 * g x * (r2 ^ (p - 1) * r2) := by ring
        _ = _ := by rw [hpow1]
    have hC : r2 ^ 2 * (2 * ((N : ℝ) - 2) / r2 * (2 * p * r2 ^ (p - 1) * ‖x‖ ^ 2 * g x)) =
        4 * p * (2 * ((N : ℝ) - 2) / 2) * ‖x‖ ^ 2 * g x * r2 ^ p := by
      have hr20 : r2 ≠ 0 := hr2_pos.ne'
      calc _ = 4 * p * (2 * ((N : ℝ) - 2) / 2) * ‖x‖ ^ 2 * g x * (r2 ^ (p - 1) * r2) := by
            field_simp [hr20]; ring
        _ = _ := by rw [hpow1]
    have hr2_eq : ‖x‖ ^ 2 = r2 - 1 := by dsimp [r2]; ring
    calc (r2 / 2) ^ 2 * (g x * (4 * p * (p - 1) * ‖x‖ ^ 2 * r2 ^ (p - 2) +
            2 * (N : ℝ) * p * r2 ^ (p - 1)) -
          2 * ((N : ℝ) - 2) / r2 * (2 * p * r2 ^ (p - 1) * ‖x‖ ^ 2 * g x))
        = (r2 ^ 2 * (g x * (4 * p * (p - 1) * ‖x‖ ^ 2 * r2 ^ (p - 2))) +
            r2 ^ 2 * (g x * (2 * (N : ℝ) * p * r2 ^ (p - 1))) -
            r2 ^ 2 * (2 * ((N : ℝ) - 2) / r2 * (2 * p * r2 ^ (p - 1) * ‖x‖ ^ 2 * g x))) / 4 := by
          ring
      _ = (4 * p * (p - 1) * ‖x‖ ^ 2 * g x * r2 ^ p + 2 * (N : ℝ) * p * r2 * g x * r2 ^ p -
            4 * p * (2 * ((N : ℝ) - 2) / 2) * ‖x‖ ^ 2 * g x * r2 ^ p) / 4 := by
          rw [hA, hB, hC]
      _ = (N : ℝ) * ((N : ℝ) - 2) / 4 * (r2 ^ p * g x) := by
          rw [hr2_eq]; dsimp [p]; ring
  calc (r2 / 2) ^ 2 * (r2 ^ p * Δ g x + 2 * (2 * p * r2 ^ (p - 1) * ⟪x, ∇ g x⟫_ℝ) +
        g x * (4 * p * (p - 1) * ‖x‖ ^ 2 * r2 ^ (p - 2) + 2 * (N : ℝ) * p * r2 ^ (p - 1)) -
        2 * ((N : ℝ) - 2) / r2 * (r2 ^ p * ⟪x, ∇ g x⟫_ℝ + 2 * p * r2 ^ (p - 1) * ‖x‖ ^ 2 * g x))
      = (r2 ^ 2 * r2 ^ p) / 4 * Δ g x + (r2 / 2) ^ 2 *
          (2 * (2 * p * r2 ^ (p - 1) * ⟪x, ∇ g x⟫_ℝ) -
            2 * ((N : ℝ) - 2) / r2 * (r2 ^ p * ⟪x, ∇ g x⟫_ℝ)) +
          (r2 / 2) ^ 2 * (g x * (4 * p * (p - 1) * ‖x‖ ^ 2 * r2 ^ (p - 2) +
              2 * (N : ℝ) * p * r2 ^ (p - 1)) -
            2 * ((N : ℝ) - 2) / r2 * (2 * p * r2 ^ (p - 1) * ‖x‖ ^ 2 * g x)) := by ring
    _ = r2 ^ (((N : ℝ) + 2) / 2) / 4 * Δ g x + (N : ℝ) * ((N : ℝ) - 2) / 4 * (r2 ^ p * g x) := by
        rw [hpow_hi, hgrad_cancel, mul_zero, add_zero, hg_term]

/-- Parabolic equation for `v`. -/
theorem ellipticLaplaceBeltrami_weightedSol_eq {N : ℕ} {f : ℝ → ℝ → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hu_x : ContDiffAt ℝ 2 (fun y ↦ u y t) x) (hu_t : DifferentiableAt ℝ (u x) t)
    (hpde : deriv (u x) t - Δ (fun y ↦ u y t) x = f ‖x‖ (u x t) t) :
    ellipticLaplaceBeltrami (fun y ↦ weightedSol N u y t) x =
      ((1 + ‖x‖ ^ 2) / 2) ^ 2 * deriv (weightedSol N u x) t -
        (1 + ‖x‖ ^ 2) ^ (((N : ℝ) + 2) / 2) / 4 *
          f ‖x‖ ((conformalWeight N x)⁻¹ * weightedSol N u x t) t +
        (N : ℝ) * ((N : ℝ) - 2) / 4 * weightedSol N u x t := by
  have h1 := ellipticLaplaceBeltrami_conformalWeight_mul hu_x
  have hwt : deriv (weightedSol N u x) t = conformalWeight N x * deriv (u x) t := by
    change deriv (fun s ↦ conformalWeight N x * u x s) t = _
    exact deriv_const_mul (conformalWeight N x) hu_t
  have hlap : Δ (fun y ↦ u y t) x = deriv (u x) t - f ‖x‖ (u x t) t := by linarith
  have hw_inv : (conformalWeight N x)⁻¹ * weightedSol N u x t = u x t := by
    rw [weightedSol, inv_mul_cancel_left₀ (conformalWeight_ne_zero N x)]
  have hpow : (1 + ‖x‖ ^ 2) ^ (((N : ℝ) + 2) / 2) / 4 =
      ((1 + ‖x‖ ^ 2) / 2) ^ 2 * conformalWeight N x := by
    have hr2 : 0 < 1 + ‖x‖ ^ 2 := by positivity
    have h2 : ((1 + ‖x‖ ^ 2) / 2) ^ 2 = (1 + ‖x‖ ^ 2) ^ (2 : ℝ) / 4 := by
      rw [div_pow, Real.rpow_two]; norm_num
    rw [h2, conformalWeight_def]
    calc (1 + ‖x‖ ^ 2) ^ (((N : ℝ) + 2) / 2) / 4
        = (1 + ‖x‖ ^ 2) ^ (2 + (((N : ℝ) - 2) / 2)) / 4 := by congr 2; ring
      _ = ((1 + ‖x‖ ^ 2) ^ (2 : ℝ) * (1 + ‖x‖ ^ 2) ^ (((N : ℝ) - 2) / 2)) / 4 := by
          rw [Real.rpow_add hr2]
      _ = (1 + ‖x‖ ^ 2) ^ (2 : ℝ) / 4 * (1 + ‖x‖ ^ 2) ^ (((N : ℝ) - 2) / 2) := by ring
  change ellipticLaplaceBeltrami (fun y ↦ conformalWeight N y * u y t) x = _
  rw [h1, hlap, hw_inv, hwt, hpow]
  simp only [weightedSol]
  ring

/-- **Kelvin transform Laplacian identity**. -/
theorem kelvin_laplacian_eq {N : ℕ} {R : ℝ} (hR : 0 < R)
    {U : EuclideanSpace ℝ (Fin N) → ℝ} {X : EuclideanSpace ℝ (Fin N)} (hX : X ≠ 0)
    (hU : ContDiffAt ℝ 2 U ((R ^ 2 / ‖X‖ ^ 2) • X)) :
    Δ (fun Z ↦ (‖Z‖ / R) ^ (2 - (N : ℝ)) * U ((R ^ 2 / ‖Z‖ ^ 2) • Z)) X =
      (‖X‖ / R) ^ (-(N : ℝ) - 2) * Δ U ((R ^ 2 / ‖X‖ ^ 2) • X) := by
  have hX_pos : 0 < ‖X‖ := norm_pos_iff.2 hX
  set J : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun Z ↦ (R ^ 2 / ‖Z‖ ^ 2) • Z
  set Y := J X
  set ϕ : EuclideanSpace ℝ (Fin N) → ℝ := fun Z ↦ (‖Z‖ / R) ^ (2 - (N : ℝ))
  set W : EuclideanSpace ℝ (Fin N) → ℝ := fun Z ↦ U (J Z)
  have hϕ_eq : ϕ = fun Z ↦ R ^ ((N : ℝ) - 2) * ‖Z‖ ^ (2 - (N : ℝ)) := by
    ext Z
    dsimp [ϕ]
    rw [div_eq_mul_inv, Real.mul_rpow (norm_nonneg Z) (inv_nonneg.2 hR.le),
      ← Real.rpow_neg_one R, ← Real.rpow_mul hR.le]
    ring_nf
  have hϕ_cd : ContDiffAt ℝ 2 ϕ X := by
    rw [hϕ_eq]
    exact contDiffAt_const.mul ((contDiffAt_norm ℝ hX).rpow_const_of_ne hX_pos.ne')
  have hJ_cd : ContDiffAt ℝ 2 J X :=
    (contDiffAt_const.div (contDiff_norm_sq ℝ).contDiffAt (pow_ne_zero 2 hX_pos.ne')).smul
      contDiffAt_id
  have hW_cd : ContDiffAt ℝ 2 W X := ContDiffAt.comp (g := U) X hU hJ_cd
  -- `ϕ` is harmonic away from `0`.
  have hϕ_harm : Δ ϕ X = 0 := by
    have hsm : (fun Z : EuclideanSpace ℝ (Fin N) ↦ R ^ ((N : ℝ) - 2) * ‖Z‖ ^ (2 - (N : ℝ))) =
        R ^ ((N : ℝ) - 2) • (fun Z : EuclideanSpace ℝ (Fin N) ↦ ‖Z‖ ^ (2 - (N : ℝ))) := rfl
    rw [hϕ_eq, hsm, laplacian_smul (R ^ ((N : ℝ) - 2))
      ((contDiffAt_norm ℝ hX).rpow_const_of_ne hX_pos.ne'),
      TauCeti.laplacian_norm_rpow_of_ne (2 - (N : ℝ)) hX, finrank_euclideanSpace_fin,
      smul_eq_mul]
    ring
  -- Compute `∇ ϕ X` and `fderiv ℝ J X` using the Householder reflection across `Xᗮ`.
  have hϕ_grad : ∇ ϕ X = ((2 - (N : ℝ)) * R ^ ((N : ℝ) - 2) * ‖X‖ ^ (-(N : ℝ))) • X := by
    have hf : HasFDerivAt ϕ (((2 - (N : ℝ)) * R ^ ((N : ℝ) - 2) * ‖X‖ ^ (-(N : ℝ))) •
        innerSL ℝ X) X := by
      rw [hϕ_eq]
      convert (TauCeti.hasFDerivAt_norm_rpow_of_ne (2 - (N : ℝ)) hX).const_mul
        (R ^ ((N : ℝ) - 2)) using 1
      ext v
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
      ring_nf
    apply (toDual ℝ (EuclideanSpace ℝ (Fin N))).injective
    rw [toDual_gradient, hf.fderiv]
    ext v; simp [smul_eq_mul]
  set c : ℝ := R ^ 2 / ‖X‖ ^ 2
  set S : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) :=
    (ℝ ∙ X)ᗮ.reflection
  have hS_apply : ∀ v, S v = v - ((2 / ‖X‖ ^ 2) * ⟪X, v⟫_ℝ) • X := by
    intro v
    have h1 : (ℝ ∙ X)ᗮ.reflection v = -(ℝ ∙ X).reflection v :=
      Submodule.reflection_orthogonal_apply (𝕜 := ℝ) (K := ℝ ∙ X) v
    rw [h1, Submodule.reflection_singleton_apply]
    simp only [neg_sub, two_smul, RCLike.ofReal_real_eq_id, id_eq]
    rw [← add_smul]
    congr 1; congr 1; ring
  have hSsym : ∀ a b, ⟪S a, b⟫_ℝ = ⟪a, S b⟫_ℝ := by
    intro a b
    have h := S.inner_map_eq_flip a b
    have hsymm : S.symm = S := Submodule.reflection_symm
    rwa [hsymm] at h
  have hJ_fderiv : fderiv ℝ J X = c • (S : EuclideanSpace ℝ (Fin N) →L[ℝ]
      EuclideanSpace ℝ (Fin N)) := by
    have hcoeff_fd : HasFDerivAt (fun Z : EuclideanSpace ℝ (Fin N) ↦ R ^ 2 * ‖Z‖ ^ (-2 : ℝ))
        ((-2 * R ^ 2 * ‖X‖ ^ (-4 : ℝ)) • innerSL ℝ X) X := by
      convert (TauCeti.hasFDerivAt_norm_rpow_of_ne (-2 : ℝ) hX).const_mul (R ^ 2) using 1
      ext v
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
      ring_nf
    have hJ_eq : J = (fun Z : EuclideanSpace ℝ (Fin N) ↦ R ^ 2 * ‖Z‖ ^ (-2 : ℝ)) • id := by
      ext Z i
      have : ‖Z‖ ^ (-2 : ℝ) = (‖Z‖ ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (norm_nonneg _),
          Real.rpow_natCast]
      change (R ^ 2 / ‖Z‖ ^ 2) * Z.ofLp i = (R ^ 2 * ‖Z‖ ^ (-2 : ℝ)) * Z.ofLp i
      rw [this, div_eq_mul_inv]
    have hJ_fd := hcoeff_fd.smul (hasFDerivAt_id X)
    rw [← hJ_eq] at hJ_fd
    rw [hJ_fd.fderiv]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hpow4 : ‖X‖ ^ (-4 : ℝ) = (‖X‖ ^ 2)⁻¹ ^ 2 := by
      rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (norm_nonneg _),
        Real.rpow_natCast]
      ring
    have hpow2 : ‖X‖ ^ (-2 : ℝ) = (‖X‖ ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (norm_nonneg _),
        Real.rpow_natCast]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, innerSL_apply_apply, ContinuousLinearMap.id_apply, id_eq, hpow4, hpow2]
    change (R ^ 2 * (‖X‖ ^ 2)⁻¹) • v + (-2 * R ^ 2 * (‖X‖ ^ 2)⁻¹ ^ 2 * ⟪X, v⟫_ℝ) • X =
      (R ^ 2 / ‖X‖ ^ 2) • S v
    rw [hS_apply v, smul_sub, smul_smul, sub_eq_add_neg]
    congr 1
    rw [← neg_smul]
    apply congrArg (· • X)
    field_simp [hX_pos.ne']
  -- Gradient of `W = U ∘ J` at `X`.
  have hW_grad : ∇ W X = c • S (∇ U Y) := by
    have hUd : DifferentiableAt ℝ U Y := hU.differentiableAt (by norm_num)
    have hJd : DifferentiableAt ℝ J X := hJ_cd.differentiableAt (by norm_num)
    apply (toDual ℝ (EuclideanSpace ℝ (Fin N))).injective
    rw [toDual_gradient, show W = U ∘ J from rfl, fderiv_comp X hUd hJd, hJ_fderiv]
    ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      toDual_apply_apply, real_inner_smul_left, ← inner_gradient_left]
    rw [real_inner_smul_right]
    change c * ⟪∇ U Y, S v⟫_ℝ = c * ⟪S (∇ U Y), v⟫_ℝ
    rw [hSsym (∇ U Y) v]
  -- Laplacian of `J` at `X`.
  have hJ_lap : Δ J X = ((-2 * ((N : ℝ) - 2) * R ^ 2) / ‖X‖ ^ 4) • X := by
    have hJ_eq : J = fun Z ↦ (R ^ 2 * ‖Z‖ ^ (-2 : ℝ)) • id Z := by
      ext Z i
      have : ‖Z‖ ^ (-2 : ℝ) = (‖Z‖ ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (norm_nonneg _),
          Real.rpow_natCast]
      change (R ^ 2 / ‖Z‖ ^ 2) * Z.ofLp i = (R ^ 2 * ‖Z‖ ^ (-2 : ℝ)) * Z.ofLp i
      rw [this, div_eq_mul_inv]
    set ρ : EuclideanSpace ℝ (Fin N) → ℝ := fun Z ↦ R ^ 2 * ‖Z‖ ^ (-2 : ℝ)
    have hρ_cd : ContDiffAt ℝ 2 ρ X :=
      contDiffAt_const.mul ((contDiffAt_norm ℝ hX).rpow_const_of_ne hX_pos.ne')
    have hρ_lap : Δ ρ X = (2 * (4 - (N : ℝ)) * R ^ 2) / ‖X‖ ^ 4 := by
      have hsm : ρ = R ^ 2 • (fun Z : EuclideanSpace ℝ (Fin N) ↦ ‖Z‖ ^ (-2 : ℝ)) := rfl
      rw [hsm, laplacian_smul (R ^ 2) ((contDiffAt_norm ℝ hX).rpow_const_of_ne hX_pos.ne'),
        TauCeti.laplacian_norm_rpow_of_ne (-2 : ℝ) hX, finrank_euclideanSpace_fin]
      have hpow4 : ‖X‖ ^ (-2 - 2 : ℝ) = (‖X‖ ^ 4)⁻¹ := by
        rw [show (-2 - 2 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (norm_nonneg _),
          Real.rpow_natCast]
      rw [smul_eq_mul, hpow4]
      ring
    have hρ_grad : ∇ ρ X = (-2 * R ^ 2 / ‖X‖ ^ 4) • X := by
      have hf : HasFDerivAt ρ ((-2 * R ^ 2 * ‖X‖ ^ (-4 : ℝ)) • innerSL ℝ X) X := by
        convert (TauCeti.hasFDerivAt_norm_rpow_of_ne (-2 : ℝ) hX).const_mul (R ^ 2) using 1
        ext v
        simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
        ring_nf
      apply (toDual ℝ (EuclideanSpace ℝ (Fin N))).injective
      rw [toDual_gradient, hf.fderiv]
      ext v
      have hpow4 : ‖X‖ ^ (-4 : ℝ) = (‖X‖ ^ 4)⁻¹ := by
        rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (norm_nonneg _),
          Real.rpow_natCast]
      simp [hpow4, div_eq_mul_inv, smul_eq_mul]
    have hid_lap : Δ (fun Z : EuclideanSpace ℝ (Fin N) ↦ Z) X = 0 := by
      rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis
        (fun Z : EuclideanSpace ℝ (Fin N) ↦ Z) (stdOrthonormalBasis ℝ _)) X]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [iteratedFDeriv_two_apply]
      have hid1 : fderiv ℝ (fun Z : EuclideanSpace ℝ (Fin N) ↦ Z) =
          Function.const (EuclideanSpace ℝ (Fin N)) (ContinuousLinearMap.id ℝ _) :=
        funext fun _ ↦ fderiv_fun_id
      rw [hid1, fderiv_const]
      simp
    have hsm_lap : Δ (fun Z : EuclideanSpace ℝ (Fin N) ↦ ρ Z • id Z) X =
        ρ X • Δ (id : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) X +
          (2 : ℝ) • fderiv ℝ (id : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) X (∇ ρ X) +
          Δ ρ X • id X :=
      hρ_cd.laplacian_fun_smul contDiffAt_id
    rw [hJ_eq, hsm_lap]
    change ρ X • Δ (fun Z : EuclideanSpace ℝ (Fin N) ↦ Z) X +
        (2 : ℝ) • fderiv ℝ (fun Z : EuclideanSpace ℝ (Fin N) ↦ Z) X (∇ ρ X) + Δ ρ X • X = _
    rw [hid_lap, smul_zero, zero_add, fderiv_fun_id, ContinuousLinearMap.id_apply, hρ_grad,
      hρ_lap, smul_smul, ← add_smul]
    congr 1
    ring
  -- Laplacian of `W = U ∘ J` at `X`.
  have hW_lap : Δ W X = c ^ 2 * Δ U Y + fderiv ℝ U Y (Δ J X) := by
    set b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin N))
    set b' := b.map S
    set compL₁ := ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin N))
      (EuclideanSpace ℝ (Fin N)) ℝ
    have hev : fderiv ℝ W =ᶠ[𝓝 X] fun Z ↦ compL₁ (fderiv ℝ U (J Z)) (fderiv ℝ J Z) := by
      filter_upwards [(hJ_cd.eventually (by simp)),
        (hJ_cd.continuousAt.eventually (hU.eventually (by simp)))] with Z hJZ hUZ
      exact fderiv_comp Z (hUZ.differentiableAt (by norm_num)) (hJZ.differentiableAt (by norm_num))
    have hdU : DifferentiableAt ℝ (fderiv ℝ U) Y :=
      ((hU.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
    have hdJ1 : DifferentiableAt ℝ J X := hJ_cd.differentiableAt (by norm_num)
    have hdJ2 : DifferentiableAt ℝ (fderiv ℝ J) X :=
      ((hJ_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
    have hcomp_dU : HasFDerivAt (fun Z ↦ fderiv ℝ U (J Z))
        ((fderiv ℝ (fderiv ℝ U) Y).comp (fderiv ℝ J X)) X :=
      hdU.hasFDerivAt.comp X hdJ1.hasFDerivAt
    have hcomp_prod := compL₁.hasFDerivAt_of_bilinear hcomp_dU hdJ2.hasFDerivAt
    have hterm : ∀ i, iteratedFDeriv ℝ 2 W X ![b i, b i] =
        c ^ 2 * iteratedFDeriv ℝ 2 U Y ![b' i, b' i] +
          fderiv ℝ U Y (iteratedFDeriv ℝ 2 J X ![b i, b i]) := by
      intro i
      rw [iteratedFDeriv_two_apply, hev.fderiv_eq, hcomp_prod.fderiv, iteratedFDeriv_two_apply,
        iteratedFDeriv_two_apply]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.compL_apply, ContinuousLinearMap.precompR_apply,
        ContinuousLinearMap.precompL_apply, compL₁, hJ_fderiv, smul_apply,
        b', OrthonormalBasis.map_apply, ContinuousLinearMap.map_smul, smul_eq_mul]
      change (fderiv ℝ U Y) (((fderiv ℝ (fderiv ℝ J) X) (b i)) (b i)) +
          c * (c * ((fderiv ℝ (fderiv ℝ U) Y) (S (b i))) (S (b i))) =
          c ^ 2 * ((fderiv ℝ (fderiv ℝ U) Y) (S (b i))) (S (b i)) +
            (fderiv ℝ U Y) (((fderiv ℝ (fderiv ℝ J) X) (b i)) (b i))
      ring
    rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis W b) X,
      congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis U b') Y,
      congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis J b) X]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← map_sum (fderiv ℝ U Y)]
  -- Assemble the product rule `Δ (ϕ * W) X`.
  change Δ (fun Z ↦ ϕ Z * W Z) X = _
  rw [hϕ_cd.laplacian_fun_mul hW_cd, hϕ_harm, mul_zero, add_zero, hW_lap]
  have hS_X : S X = -X := by
    rw [hS_apply, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ (pow_ne_zero 2 hX_pos.ne'),
      two_smul, sub_add_cancel_left]
  have hmix : 2 * ⟪∇ ϕ X, ∇ W X⟫_ℝ + ϕ X * fderiv ℝ U Y (Δ J X) = 0 := by
    have hinner1 : ⟪∇ ϕ X, ∇ W X⟫_ℝ =
        -((2 - (N : ℝ)) * R ^ ((N : ℝ) - 2) * ‖X‖ ^ (-(N : ℝ)) * c) * fderiv ℝ U Y X := by
      rw [hϕ_grad, hW_grad, real_inner_smul_left, real_inner_smul_right, ← hSsym, hS_X,
        inner_neg_left, inner_gradient_right, RCLike.conj_to_real]
      ring
    have hinner2 : fderiv ℝ U Y (Δ J X) =
        ((-2 * ((N : ℝ) - 2) * R ^ 2) / ‖X‖ ^ 4) * fderiv ℝ U Y X := by
      rw [hJ_lap, map_smul, smul_eq_mul]
    have hϕX : ϕ X = R ^ ((N : ℝ) - 2) * ‖X‖ ^ (2 - (N : ℝ)) := congrFun hϕ_eq X
    rw [hinner1, hinner2, hϕX]
    have hpow_a : ‖X‖ ^ (-(N : ℝ)) * (‖X‖ ^ 2)⁻¹ = ‖X‖ ^ (2 - (N : ℝ)) / ‖X‖ ^ 4 := by
      have h2 : (‖X‖ ^ 2)⁻¹ = ‖X‖ ^ (-2 : ℝ) := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hX_pos.le, Real.rpow_natCast]
      have h4 : ‖X‖ ^ 4 = ‖X‖ ^ (4 : ℝ) := (Real.rpow_natCast ‖X‖ 4).symm
      rw [h2, ← Real.rpow_add hX_pos, h4, ← Real.rpow_sub hX_pos]
      congr 1; ring
    calc 2 * (-((2 - (N : ℝ)) * R ^ ((N : ℝ) - 2) * ‖X‖ ^ (-(N : ℝ)) * c) * fderiv ℝ U Y X) +
          R ^ ((N : ℝ) - 2) * ‖X‖ ^ (2 - (N : ℝ)) *
            (-2 * ((N : ℝ) - 2) * R ^ 2 / ‖X‖ ^ 4 * fderiv ℝ U Y X)
        = (2 * ((N : ℝ) - 2) * R ^ (N : ℝ) * (‖X‖ ^ (-(N : ℝ)) * (‖X‖ ^ 2)⁻¹) -
            2 * ((N : ℝ) - 2) * R ^ (N : ℝ) * (‖X‖ ^ (2 - (N : ℝ)) / ‖X‖ ^ 4)) *
            fderiv ℝ U Y X := by
          have hRN : R ^ ((N : ℝ) - 2) * R ^ 2 = R ^ (N : ℝ) := by
            rw [← Real.rpow_natCast R 2, ← Real.rpow_add hR]; congr 1; ring
          dsimp [c]
          calc _ = (2 * ((N : ℝ) - 2) * (R ^ ((N : ℝ) - 2) * R ^ 2) *
                  (‖X‖ ^ (-(N : ℝ)) * (‖X‖ ^ 2)⁻¹) -
                2 * ((N : ℝ) - 2) * (R ^ ((N : ℝ) - 2) * R ^ 2) *
                  (‖X‖ ^ (2 - (N : ℝ)) / ‖X‖ ^ 4)) * fderiv ℝ U Y X := by ring
            _ = _ := by rw [hRN]
      _ = 0 := by rw [hpow_a, sub_self, zero_mul]
  calc ϕ X * (c ^ 2 * Δ U Y + fderiv ℝ U Y (Δ J X)) + 2 * ⟪∇ ϕ X, ∇ W X⟫_ℝ
      = (ϕ X * c ^ 2) * Δ U Y + (2 * ⟪∇ ϕ X, ∇ W X⟫_ℝ + ϕ X * fderiv ℝ U Y (Δ J X)) := by ring
    _ = (ϕ X * c ^ 2) * Δ U Y := by rw [hmix, add_zero]
    _ = (‖X‖ / R) ^ (-(N : ℝ) - 2) * Δ U Y := by
        congr 1
        dsimp [ϕ, c]
        rw [div_pow, Real.div_rpow hX_pos.le hR.le, div_mul_div_comm, ← Real.rpow_natCast (R ^ 2) 2,
          ← Real.rpow_natCast (‖X‖ ^ 2) 2, ← Real.rpow_natCast R 2, ← Real.rpow_natCast ‖X‖ 2,
          ← Real.rpow_mul hR.le, ← Real.rpow_mul hX_pos.le,
          Real.div_rpow hX_pos.le hR.le]
        push_cast
        rw [div_eq_mul_inv (‖X‖ ^ (2 - (N : ℝ)) * R ^ (2 * (2 : ℝ)))
            (R ^ (2 - (N : ℝ)) * ‖X‖ ^ (2 * (2 : ℝ))),
          mul_inv, mul_comm (R ^ (2 - (N : ℝ)))⁻¹ (‖X‖ ^ (2 * (2 : ℝ)))⁻¹]
        have hx_p : ‖X‖ ^ (2 - (N : ℝ)) * (‖X‖ ^ (2 * (2 : ℝ)))⁻¹ =
            ‖X‖ ^ (-(N : ℝ) - 2) := by
          rw [← Real.rpow_neg hX_pos.le, ← Real.rpow_add hX_pos]; congr 1; ring
        have hr_p : R ^ (2 * (2 : ℝ)) * (R ^ (2 - (N : ℝ)))⁻¹ =
            (R ^ (-(N : ℝ) - 2))⁻¹ := by
          rw [← Real.rpow_neg hR.le, ← Real.rpow_add hR, ← Real.rpow_neg hR.le]; congr 1; ring
        calc (‖X‖ ^ (2 - (N : ℝ)) * R ^ (2 * (2 : ℝ))) *
              ((‖X‖ ^ (2 * (2 : ℝ)))⁻¹ * (R ^ (2 - (N : ℝ)))⁻¹)
            = (‖X‖ ^ (2 - (N : ℝ)) * (‖X‖ ^ (2 * (2 : ℝ)))⁻¹) *
                (R ^ (2 * (2 : ℝ)) * (R ^ (2 - (N : ℝ)))⁻¹) := by ring
          _ = ‖X‖ ^ (-(N : ℝ) - 2) * (R ^ (-(N : ℝ) - 2))⁻¹ := by rw [hx_p, hr_p]
          _ = ‖X‖ ^ (-(N : ℝ) - 2) / R ^ (-(N : ℝ) - 2) := (div_eq_mul_inv _ _).symm

/-- **Lemma 5.2**: conformal invariance of `Δ_g` under
elliptic reflection `ellipticReflect lam`. -/
theorem ellipticLaplaceBeltrami_comp_ellipticReflect {N : ℕ} (hN : 2 ≤ N) {lam : ℝ}
    (hlam : lam ∈ Set.Ioo 0 1) {v : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ ellipticCap N lam)
    (hv : ContDiffAt ℝ 2 v (ellipticReflect lam x)) :
    ellipticLaplaceBeltrami (fun z ↦ v (ellipticReflect lam z)) x =
      ellipticLaplaceBeltrami v (ellipticReflect lam x) := by
  set y := ellipticReflect lam x
  set R := ellipticRadius lam
  have hR_pos : 0 < R := ellipticRadius_pos hlam.1
  have hx_ne : x ≠ ellipticCenter N lam := ne_ellipticCenter_of_mem_ellipticCap hlam.1 hx
  have hy_ne : y ≠ ellipticCenter N lam := by
    intro hy0
    have hnorm := norm_ellipticReflect_sub_ellipticCenter hlam.1 hx_ne
    have hnorm0 : ‖y - ellipticCenter N lam‖ = 0 := by rw [hy0, sub_self, norm_zero]
    have hpos : 0 < R ^ 2 / ‖x - ellipticCenter N lam‖ :=
      div_pos (pow_pos hR_pos 2) (norm_pos_iff.2 (sub_ne_zero.2 hx_ne))
    change ‖y - ellipticCenter N lam‖ = R ^ 2 / ‖x - ellipticCenter N lam‖ at hnorm
    linarith
  set u : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ (conformalWeight N z)⁻¹ * v z
  set u_lam : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun z ↦ (conformalWeight N z)⁻¹ * v (ellipticReflect lam z)
  have hu_cd : ContDiffAt ℝ 2 u y :=
    ((contDiff_conformalWeight N 2).contDiffAt.inv (conformalWeight_ne_zero N y)).mul hv
  have href_cd : ContDiffAt ℝ 2 (ellipticReflect lam) x := by
    have hsub : x - ellipticCenter N lam ≠ 0 := sub_ne_zero.2 hx_ne
    exact contDiffAt_const.add ((contDiffAt_const.div
      ((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ)
      (pow_ne_zero 2 (norm_ne_zero_iff.2 hsub))).smul (contDiffAt_id.sub contDiffAt_const))
  have hv_comp_cd : ContDiffAt ℝ 2 (fun z ↦ v (ellipticReflect lam z)) x := hv.comp x href_cd
  have hu_lam_cd : ContDiffAt ℝ 2 u_lam x :=
    ((contDiff_conformalWeight N 2).contDiffAt.inv (conformalWeight_ne_zero N x)).mul hv_comp_cd
  have h_v_eq : (fun z ↦ conformalWeight N z * u z) = v := by
    ext z; simp [u]
  have h_vlam_eq : (fun z ↦ conformalWeight N z * u_lam z) =
      fun z ↦ v (ellipticReflect lam z) := by
    ext z; simp [u_lam]
  have h_eq1 := ellipticLaplaceBeltrami_conformalWeight_mul hu_cd
  have h_eq2 := ellipticLaplaceBeltrami_conformalWeight_mul hu_lam_cd
  rw [h_v_eq] at h_eq1
  rw [h_vlam_eq] at h_eq2
  -- Set up the shifted Kelvin transform `U(Z) = u(Z + e_λ)`.
  set U : EuclideanSpace ℝ (Fin N) → ℝ := fun Z ↦ u (Z + ellipticCenter N lam)
  set X := x - ellipticCenter N lam
  have hX : X ≠ 0 := sub_ne_zero.2 hx_ne
  have hJ_X : (R ^ 2 / ‖X‖ ^ 2) • X = y - ellipticCenter N lam := by
    simp [y, ellipticReflect_def, R, X]
  have hU_cd : ContDiffAt ℝ 2 U ((R ^ 2 / ‖X‖ ^ 2) • X) := by
    have hadd_cd : ContDiffAt ℝ 2 (fun Z : EuclideanSpace ℝ (Fin N) ↦ Z + ellipticCenter N lam)
        ((R ^ 2 / ‖X‖ ^ 2) • X) := contDiffAt_id.add contDiffAt_const
    have hu_cd' : ContDiffAt ℝ 2 u
        ((fun Z : EuclideanSpace ℝ (Fin N) ↦ Z + ellipticCenter N lam)
          ((R ^ 2 / ‖X‖ ^ 2) • X)) := by
      simpa only [hJ_X, sub_add_cancel] using hu_cd
    exact hu_cd'.comp ((R ^ 2 / ‖X‖ ^ 2) • X) hadd_cd
  have hkelvin := kelvin_laplacian_eq hR_pos hX hU_cd
  have hU_lap : Δ U ((R ^ 2 / ‖X‖ ^ 2) • X) = Δ u y := by
    rw [hJ_X, congrFun (TauCeti.laplacian_comp_add_right u (ellipticCenter N lam))
      (y - ellipticCenter N lam)]
    simp
  -- Show `(‖Z‖/R)^(2-N) * U((R^2/‖Z‖^2) • Z)` agrees with `z ↦ u_lam (Z + e_λ)` near `X`.
  have h_inv_eq : (fun Z ↦ (‖Z‖ / R) ^ (2 - (N : ℝ)) * U ((R ^ 2 / ‖Z‖ ^ 2) • Z)) =ᶠ[𝓝 X]
      fun Z ↦ u_lam (Z + ellipticCenter N lam) := by
    filter_upwards [eventually_ne_nhds hX] with Z hZ
    have hZc : Z + ellipticCenter N lam ≠ ellipticCenter N lam := by simpa using hZ
    have h1 := one_add_norm_sq_div_one_add_norm_ellipticReflect_sq hN hlam hZc
    have hratio : (1 + ‖ellipticReflect lam (Z + ellipticCenter N lam)‖ ^ 2) /
        (1 + ‖Z + ellipticCenter N lam‖ ^ 2) = (R / ‖Z‖) ^ 2 := by
      have hZc_sub : Z + ellipticCenter N lam - ellipticCenter N lam = Z := add_sub_cancel_right _ _
      rw [hZc_sub] at h1
      have hR_eq : (2 * lam / (1 + lam ^ 2)) = R⁻¹ := by
        dsimp [R]; rw [ellipticRadius_def]; field_simp [hlam.1.ne']
      rw [hR_eq] at h1
      have ha_pos : 0 < 1 + ‖Z + ellipticCenter N lam‖ ^ 2 := by positivity
      have hb_pos : 0 < 1 + ‖ellipticReflect lam (Z + ellipticCenter N lam)‖ ^ 2 := by positivity
      have hZ_ne : ‖Z‖ ≠ 0 := norm_ne_zero_iff.2 hZ
      rw [div_eq_iff ha_pos.ne']
      have h1' : (1 + ‖Z + ellipticCenter N lam‖ ^ 2) =
          (R⁻¹ ^ 2 * ‖Z‖ ^ 2) * (1 + ‖ellipticReflect lam (Z + ellipticCenter N lam)‖ ^ 2) :=
        (div_eq_iff hb_pos.ne').1 h1
      rw [h1', inv_pow, div_pow]
      field_simp [hR_pos.ne', hZ_ne]
    have hU_val : U ((R ^ 2 / ‖Z‖ ^ 2) • Z) =
        u (ellipticReflect lam (Z + ellipticCenter N lam)) := by
      simp [U, ellipticReflect_def, R, add_comm]
    have hw_ratio : (‖Z‖ / R) ^ (2 - (N : ℝ)) *
        (conformalWeight N (ellipticReflect lam (Z + ellipticCenter N lam)))⁻¹ =
        (conformalWeight N (Z + ellipticCenter N lam))⁻¹ := by
      have hZ_pos : 0 < ‖Z‖ := norm_pos_iff.2 hZ
      have hr2_1 : 0 < 1 + ‖Z + ellipticCenter N lam‖ ^ 2 := by positivity
      have hr2_2 : 0 < 1 + ‖ellipticReflect lam (Z + ellipticCenter N lam)‖ ^ 2 := by positivity
      have hpow_z : (‖Z‖ / R) ^ (2 - (N : ℝ)) =
          ((R / ‖Z‖) ^ 2) ^ (((N : ℝ) - 2) / 2) := by
        rw [← Real.rpow_natCast (R / ‖Z‖) 2, ← Real.rpow_mul (div_pos hR_pos hZ_pos).le,
          ← inv_div R ‖Z‖, Real.inv_rpow (div_pos hR_pos hZ_pos).le,
          ← Real.rpow_neg (div_pos hR_pos hZ_pos).le]
        congr 1; ring
      rw [hpow_z, ← hratio, Real.div_rpow hr2_2.le hr2_1.le, conformalWeight_def,
        conformalWeight_def]
      have ha : 0 < (1 + ‖ellipticReflect lam (Z + ellipticCenter N lam)‖ ^ 2) ^
          (((N : ℝ) - 2) / 2) := by positivity
      have hb : 0 < (1 + ‖Z + ellipticCenter N lam‖ ^ 2) ^ (((N : ℝ) - 2) / 2) := by positivity
      field_simp [ha.ne', hb.ne']
    rw [hU_val]
    dsimp [u, u_lam]
    calc (‖Z‖ / R) ^ (2 - (N : ℝ)) *
          ((conformalWeight N (ellipticReflect lam (Z + ellipticCenter N lam)))⁻¹ *
            v (ellipticReflect lam (Z + ellipticCenter N lam)))
        = ((‖Z‖ / R) ^ (2 - (N : ℝ)) *
            (conformalWeight N (ellipticReflect lam (Z + ellipticCenter N lam)))⁻¹) *
            v (ellipticReflect lam (Z + ellipticCenter N lam)) := by ring
      _ = (conformalWeight N (Z + ellipticCenter N lam))⁻¹ *
            v (ellipticReflect lam (Z + ellipticCenter N lam)) := by rw [hw_ratio]
  have h_lap_lhs : Δ (fun Z ↦ (‖Z‖ / R) ^ (2 - (N : ℝ)) * U ((R ^ 2 / ‖Z‖ ^ 2) • Z)) X =
      Δ u_lam x := by
    rw [(laplacian_congr_nhds h_inv_eq).eq_of_nhds,
      congrFun (TauCeti.laplacian_comp_add_right u_lam (ellipticCenter N lam)) X]
    simp [X]
  rw [h_lap_lhs, hU_lap] at hkelvin
  have hscale_eq : (1 + ‖x‖ ^ 2) ^ (((N : ℝ) + 2) / 2) * Δ u_lam x =
      (1 + ‖y‖ ^ 2) ^ (((N : ℝ) + 2) / 2) * Δ u y := by
    have h1 := one_add_norm_sq_div_one_add_norm_ellipticReflect_sq hN hlam hx_ne
    have hX_pos : 0 < ‖X‖ := norm_pos_iff.2 hX
    have hrat : (1 + ‖x‖ ^ 2) / (1 + ‖y‖ ^ 2) = (‖X‖ / R) ^ 2 := by
      rw [h1]
      dsimp [R, X]; rw [ellipticRadius_def]
      field_simp [hlam.1.ne']
    have hr1 : 0 < 1 + ‖x‖ ^ 2 := by positivity
    have hr2 : 0 < 1 + ‖y‖ ^ 2 := by positivity
    have hpow_xy : (1 + ‖x‖ ^ 2) ^ (((N : ℝ) + 2) / 2) /
        (1 + ‖y‖ ^ 2) ^ (((N : ℝ) + 2) / 2) = (‖X‖ / R) ^ ((N : ℝ) + 2) := by
      rw [← Real.div_rpow hr1.le hr2.le, hrat, ← Real.rpow_natCast (‖X‖ / R) 2,
        ← Real.rpow_mul (div_pos hX_pos hR_pos).le]
      congr 1; ring
    rw [hkelvin]
    have hp2 : 0 < (1 + ‖y‖ ^ 2) ^ (((N : ℝ) + 2) / 2) := by positivity
    have hneg : (‖X‖ / R) ^ (-(N : ℝ) - 2) = ((‖X‖ / R) ^ ((N : ℝ) + 2))⁻¹ := by
      rw [← Real.rpow_neg (div_pos hX_pos hR_pos).le]; congr 1; ring
    calc (1 + ‖x‖ ^ 2) ^ (((N : ℝ) + 2) / 2) * ((‖X‖ / R) ^ (-(N : ℝ) - 2) * Δ u y)
        = ((1 + ‖x‖ ^ 2) ^ (((N : ℝ) + 2) / 2) * ((‖X‖ / R) ^ ((N : ℝ) + 2))⁻¹) * Δ u y := by
          rw [hneg]; ring
      _ = (1 + ‖y‖ ^ 2) ^ (((N : ℝ) + 2) / 2) * Δ u y := by
          rw [← hpow_xy]; field_simp [hp2.ne']
  have hcw_u : conformalWeight N x * u_lam x = v y := by
    simp [u_lam, y]
  have hcw_uy : conformalWeight N y * u y = v y := by
    simp [u]
  rw [h_eq2, h_eq1, hcw_u, hcw_uy]
  linarith

/-! ### Lemma 2.1 (parabolic inequality for `z_λ`) and `secantCoeff` bounds -/

/-- Uniform Lipschitz bound on `secantCoeff` when `|u|` is bounded by `M`. -/
theorem abs_secantCoeff_le {N : ℕ} (hN : 2 ≤ N) {lam : ℝ} (hlam : lam ∈ Set.Ioo 0 1)
    {f : ℝ → ℝ → ℝ → ℝ} {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {M L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ r ∈ Set.Ioo 0 1, ∀ u₁ ∈ Set.Icc (-M) M, ∀ u₂ ∈ Set.Icc (-M) M, ∀ t ≥ 0,
      |f r u₁ t - f r u₂ t| ≤ L * |u₁ - u₂|)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ ellipticCap N lam)
    {t : ℝ} (ht : 0 ≤ t)
    (hux : |u x t| ≤ M) (huy : |u (ellipticReflect lam x) t| ≤ M) :
    |secantCoeff N f u lam x t| ≤ L := by
  have hx0 : x ≠ 0 := ne_zero_of_mem_ellipticCap hN hlam hx
  have hx_norm : ‖x‖ ∈ Set.Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.2 hx0, mem_ball_zero_iff.1 hx.1⟩
  have hratio_lt : (1 + ‖ellipticReflect lam x‖ ^ 2) / (1 + ‖x‖ ^ 2) < 1 := by
    rw [div_lt_one (by positivity)]
    have hlt := (norm_ellipticReflect_lt_norm hN hlam hx).1
    nlinarith [norm_nonneg (ellipticReflect lam x), norm_nonneg x]
  have hratio_pos : 0 < (1 + ‖ellipticReflect lam x‖ ^ 2) / (1 + ‖x‖ ^ 2) := by positivity
  have hpow_le : ((1 + ‖ellipticReflect lam x‖ ^ 2) / (1 + ‖x‖ ^ 2)) ^ (((N : ℝ) - 2) / 2) ≤ 1 :=
    Real.rpow_le_one hratio_pos.le hratio_lt.le (by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      linarith)
  have hpow_nonneg : 0 ≤ ((1 + ‖ellipticReflect lam x‖ ^ 2) / (1 + ‖x‖ ^ 2)) ^
      (((N : ℝ) - 2) / 2) := Real.rpow_nonneg hratio_pos.le _
  set s₁ := ((1 + ‖ellipticReflect lam x‖ ^ 2) / (1 + ‖x‖ ^ 2)) ^ (((N : ℝ) - 2) / 2) *
    u (ellipticReflect lam x) t
  set s₂ := u x t
  have hs₁_M : |s₁| ≤ M := by
    rw [abs_mul, abs_of_nonneg hpow_nonneg]
    calc ((1 + ‖ellipticReflect lam x‖ ^ 2) / (1 + ‖x‖ ^ 2)) ^ (((N : ℝ) - 2) / 2) *
          |u (ellipticReflect lam x) t|
        ≤ 1 * |u (ellipticReflect lam x) t| := by gcongr
      _ ≤ M := by simpa using huy
  have hs₁_mem : s₁ ∈ Set.Icc (-M) M := abs_le.1 hs₁_M
  have hs₂_mem : s₂ ∈ Set.Icc (-M) M := abs_le.1 hux
  rw [secantCoeff_def]
  dsimp only
  split_ifs with heq
  · simpa using hL
  · have hdiff : |s₁ - s₂| > 0 := abs_pos.2 (sub_ne_zero.2 heq)
    rw [abs_div, div_le_iff₀ hdiff]
    exact hLip ‖x‖ hx_norm s₁ hs₁_mem s₂ hs₂_mem t ht

theorem abs_secantCoeff_le_of_satisfiesF1 {N : ℕ} (hN : 2 ≤ N) {lam : ℝ}
    (hlam : lam ∈ Set.Ioo 0 1) {f : ℝ → ℝ → ℝ → ℝ} (hf1 : SatisfiesF1 f)
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} {M : ℝ} (hM : 0 < M)
    (hu_bdd : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t ≥ 0, |u x t| ≤ M) :
    ∃ L ≥ 0, ∀ x ∈ ellipticCap N lam, ∀ t ≥ 0, |secantCoeff N f u lam x t| ≤ L := by
  obtain ⟨L, hL0, hLip⟩ := hf1 M hM
  refine ⟨L, hL0, fun x hx t ht ↦ ?_⟩
  exact abs_secantCoeff_le hN hlam hL0 hLip hx ht
    (hu_bdd x hx.1 t ht) (hu_bdd _ (norm_ellipticReflect_lt_norm hN hlam hx).2 t ht)

theorem IsParabolicC21On.weightedSol {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} (hu : IsParabolicC21On Ω I u) :
    IsParabolicC21On Ω I (weightedSol N u) :=
  hu.mul_spatial fun _ _ ↦ (contDiff_conformalWeight N 2).contDiffAt

theorem IsParabolicC21On.comp_ellipticReflect {N : ℕ} (hN : 2 ≤ N) {lam : ℝ}
    (hlam : lam ∈ Set.Ioo 0 1) {I : Set ℝ} {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hu : IsParabolicC21On (Metric.ball 0 1) I u) :
    IsParabolicC21On (ellipticCap N lam) I (fun x t ↦ u (ellipticReflect lam x) t) :=
  hu.comp_spatial
    (fun _ hx ↦ contDiffAt_const.add ((contDiffAt_const.div
      ((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ)
      (pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2
        (ne_ellipticCenter_of_mem_ellipticCap hlam.1 hx))))).smul
      (contDiffAt_id.sub contDiffAt_const)))
    (fun _ hx ↦ (norm_ellipticReflect_lt_norm hN hlam hx).2)

theorem IsParabolicC21On.reflectedDiff {N : ℕ} (hN : 2 ≤ N) {lam : ℝ}
    (hlam : lam ∈ Set.Ioo 0 1) {I : Set ℝ} {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hu : IsParabolicC21On (Metric.ball 0 1) I u) :
    IsParabolicC21On (ellipticCap N lam) I (reflectedDiff N lam u) := by
  have h1 : IsParabolicC21On (ellipticCap N lam) I
      (fun x t ↦ conformalWeight N (ellipticReflect lam x) * u (ellipticReflect lam x) t) :=
    (hu.comp_ellipticReflect hN hlam).mul_spatial fun x hx ↦
      (contDiff_conformalWeight N 2).contDiffAt.comp x (contDiffAt_const.add
        ((contDiffAt_const.div ((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ)
          (pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2
            (ne_ellipticCenter_of_mem_ellipticCap hlam.1 hx))))).smul
          (contDiffAt_id.sub contDiffAt_const)))
  have hsub_cap : ellipticCap N lam ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 :=
    fun _ hx ↦ hx.1
  exact h1.sub ((hu.mono hsub_cap Subset.rfl).weightedSol)

theorem IsParabolicC21On.comparedSol {N : ℕ} (hN : 2 ≤ N) {lam : ℝ}
    (hlam : lam ∈ Set.Ioo 0 1) {I : Set ℝ} {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hu : IsParabolicC21On (Metric.ball 0 1) I u) :
    IsParabolicC21On (ellipticCap N lam) I (comparedSol N lam u) :=
  (hu.reflectedDiff hN hlam).mul_spatial fun _ _ ↦
    (contDiff_conformalWeight N 2).contDiffAt.inv (conformalWeight_ne_zero N _)

/-- **Lemma 2.1 on a general time set `I`**. -/
theorem parabolic_ineq_comparedSol_on {N : ℕ} (hN : 2 ≤ N) {lam : ℝ}
    (hlam : lam ∈ Set.Ioo 0 1) {I : Set ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hu_reg : IsParabolicC21On (Metric.ball 0 1) I u)
    (hu_pos : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t ∈ I, 0 < u x t)
    (hut_nonneg : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t ∈ I, 0 ≤ deriv (u x) t)
    (hpde : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t ∈ I,
      deriv (u x) t - Δ (fun y ↦ u y t) x = f ‖x‖ (u x t) t)
    (hf_cont : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ I, ContinuousOn (fun s ↦ f r s t) (Set.Ioi 0))
    (hf_mono : ∀ t ∈ I, ∀ s > 0, ∀ r₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ r₂ ∈ Set.Ioo (0 : ℝ) 1, r₁ ≤ r₂ →
      (1 + r₂ ^ 2) ^ (((N : ℝ) + 2) / 2) *
        f r₂ ((1 + r₂ ^ 2) ^ (-(((N : ℝ) - 2) / 2)) * s) t ≤
        (1 + r₁ ^ 2) ^ (((N : ℝ) + 2) / 2) *
          f r₁ ((1 + r₁ ^ 2) ^ (-(((N : ℝ) - 2) / 2)) * s) t) :
    ∀ x ∈ ellipticCap N lam, ∀ t ∈ I,
      secantCoeff N f u lam x t * comparedSol N lam u x t ≤
        deriv (comparedSol N lam u x) t - Δ (fun y ↦ comparedSol N lam u y t) x := by
  have hpos : 0 < N := lt_of_lt_of_le (by norm_num) hN
  -- Prove the inequality first at any `x ∈ ellipticCap N lam` with `ellipticReflect lam x ≠ 0`.
  have h_nonzero : ∀ x ∈ ellipticCap N lam, ellipticReflect lam x ≠ 0 → ∀ t ∈ I,
      secantCoeff N f u lam x t * comparedSol N lam u x t ≤
        deriv (comparedSol N lam u x) t - Δ (fun y ↦ comparedSol N lam u y t) x := by
    intro x hx hy_ne t ht
    set y := ellipticReflect lam x
    have hy_ball : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 :=
      (norm_ellipticReflect_lt_norm hN hlam hx).2
    have hx_ball : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 := hx.1
    have hx_ne : x ≠ 0 := ne_zero_of_mem_ellipticCap hN hlam hx
    have hrx : ‖x‖ ∈ Set.Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.2 hx_ne, mem_ball_zero_iff.1 hx_ball⟩
    have hry : ‖y‖ ∈ Set.Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.2 hy_ne, mem_ball_zero_iff.1 hy_ball⟩
    have hry_lt : ‖y‖ < ‖x‖ := (norm_ellipticReflect_lt_norm hN hlam hx).1
    have hv_eq_y := ellipticLaplaceBeltrami_weightedSol_eq (hu_reg.contDiffAt hy_ball ht)
      (hu_reg.differentiableAt_time hy_ball ht) (hpde y hy_ball t ht)
    have hv_eq_x := ellipticLaplaceBeltrami_weightedSol_eq (hu_reg.contDiffAt hx_ball ht)
      (hu_reg.differentiableAt_time hx_ball ht) (hpde x hx_ball t ht)
    have hv_cd : ContDiffAt ℝ 2 (fun z ↦ weightedSol N u z t) y :=
      (contDiff_conformalWeight N 2).contDiffAt.mul (hu_reg.contDiffAt hy_ball ht)
    have h_inv : ellipticLaplaceBeltrami (fun z ↦ weightedSol N u (ellipticReflect lam z) t) x =
        ellipticLaplaceBeltrami (fun z ↦ weightedSol N u z t) y :=
      ellipticLaplaceBeltrami_comp_ellipticReflect (v := fun z ↦ weightedSol N u z t)
        hN hlam hx hv_cd
    have hw_cd_x : ContDiffAt ℝ 2 (fun z ↦ weightedSol N u z t) x :=
      (contDiff_conformalWeight N 2).contDiffAt.mul (hu_reg.contDiffAt hx_ball ht)
    have href_cd : ContDiffAt ℝ 2 (ellipticReflect lam) x :=
      contDiffAt_const.add ((contDiffAt_const.div
        ((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ)
        (pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2
          (ne_ellipticCenter_of_mem_ellipticCap hlam.1 hx))))).smul
        (contDiffAt_id.sub contDiffAt_const))
    have hw_cd_y : ContDiffAt ℝ 2 (fun z ↦ weightedSol N u (ellipticReflect lam z) t) x :=
      ContDiffAt.comp (g := fun z ↦ weightedSol N u z t) x hv_cd href_cd
    -- Linearity of `Δ_g` on `w_λ = v(·^λ) - v`.
    have hw_lap_g : ellipticLaplaceBeltrami (fun z ↦ reflectedDiff N lam u z t) x =
        ellipticLaplaceBeltrami (fun z ↦ weightedSol N u (ellipticReflect lam z) t) x -
          ellipticLaplaceBeltrami (fun z ↦ weightedSol N u z t) x := by
      have hsub_eq : (fun z ↦ reflectedDiff N lam u z t) =
          (fun z ↦ weightedSol N u (ellipticReflect lam z) t) -
            (fun z ↦ weightedSol N u z t) := rfl
      have hgrad_sub : ∇ (fun z ↦ reflectedDiff N lam u z t) x =
          ∇ (fun z ↦ weightedSol N u (ellipticReflect lam z) t) x -
            ∇ (fun z ↦ weightedSol N u z t) x :=
        TauCeti.gradient_sub (hw_cd_y.differentiableAt (by norm_num))
          (hw_cd_x.differentiableAt (by norm_num))
      rw [ellipticLaplaceBeltrami_def, ellipticLaplaceBeltrami_def, ellipticLaplaceBeltrami_def,
        hsub_eq, hw_cd_y.laplacian_sub hw_cd_x, ← hsub_eq, hgrad_sub, inner_sub_right]
      ring
    -- Apply `(F3)` at `s = v(y, t) > 0`.
    have hv_y_pos : 0 < weightedSol N u y t :=
      mul_pos (conformalWeight_pos N y) (hu_pos y hy_ball t ht)
    have hF3 := hf_mono t ht (weightedSol N u y t) hv_y_pos ‖y‖ hry ‖x‖ hrx hry_lt.le
    -- Nonnegativity of `∂_t v(y, t)` and `(1 + |x|^2)^2 - (1 + |y|^2)^2`.
    have hvt_nonneg : 0 ≤ deriv (weightedSol N u y) t := by
      change 0 ≤ deriv (fun r ↦ conformalWeight N y * u y r) t
      rw [deriv_const_mul _ (hu_reg.differentiableAt_time hy_ball ht)]
      exact mul_nonneg (conformalWeight_pos N y).le (hut_nonneg y hy_ball t ht)
    have hdiff_sq_pos : 0 ≤ ((1 + ‖x‖ ^ 2) / 2) ^ 2 - ((1 + ‖y‖ ^ 2) / 2) ^ 2 := by
      have hsq_xy : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [hry_lt, norm_nonneg y, norm_nonneg x]
      nlinarith [hsq_xy, sq_nonneg ‖y‖, sq_nonneg ‖x‖]
    have hwt_sub : deriv (reflectedDiff N lam u x) t =
        deriv (weightedSol N u y) t - deriv (weightedSol N u x) t := by
      change deriv (fun r ↦ weightedSol N u y r - weightedSol N u x r) t = _
      exact deriv_sub ((hu_reg.differentiableAt_time hy_ball ht).const_mul _)
        ((hu_reg.differentiableAt_time hx_ball ht).const_mul _)
    have hcw_wx : (conformalWeight N x)⁻¹ * weightedSol N u x t = u x t := by
      rw [weightedSol, inv_mul_cancel_left₀ (conformalWeight_ne_zero N x)]
    have hcw_inv_x : (conformalWeight N x)⁻¹ = (1 + ‖x‖ ^ 2) ^ (-(((N : ℝ) - 2) / 2)) := by
      rw [conformalWeight_def, Real.rpow_neg (by positivity)]
    have hcw_inv_y : (conformalWeight N y)⁻¹ = (1 + ‖y‖ ^ 2) ^ (-(((N : ℝ) - 2) / 2)) := by
      rw [conformalWeight_def, Real.rpow_neg (by positivity)]
    rw [← hcw_inv_x, ← hcw_inv_y] at hF3
    have h_f_sec : f ‖x‖ ((conformalWeight N x)⁻¹ * weightedSol N u y t) t -
        f ‖x‖ ((conformalWeight N x)⁻¹ * weightedSol N u x t) t =
        secantCoeff N f u lam x t * comparedSol N lam u x t := by
      rw [secantCoeff_mul_comparedSol, hcw_wx]
      congr 2
      have h1 : 0 ≤ 1 + ‖y‖ ^ 2 := by positivity
      have h2 : 0 ≤ 1 + ‖x‖ ^ 2 := by positivity
      rw [weightedSol, conformalWeight_def, conformalWeight_def, Real.div_rpow h1 h2]
      have hx0' : (1 + ‖x‖ ^ 2) ^ (((N : ℝ) - 2) / 2) ≠ 0 := by positivity
      dsimp [y] at hx0' ⊢
      field_simp [hx0']
    have hpow_x4 : (1 + ‖x‖ ^ 2) ^ (((N : ℝ) + 2) / 2) / 4 =
        ((1 + ‖x‖ ^ 2) / 2) ^ 2 * conformalWeight N x := by
      have hr : 0 < 1 + ‖x‖ ^ 2 := by positivity
      have h2 : ((1 + ‖x‖ ^ 2) / 2) ^ 2 = (1 + ‖x‖ ^ 2) ^ (2 : ℝ) / 4 := by
        rw [div_pow, Real.rpow_two]; norm_num
      rw [h2, conformalWeight_def]
      calc (1 + ‖x‖ ^ 2) ^ (((N : ℝ) + 2) / 2) / 4
          = (1 + ‖x‖ ^ 2) ^ (2 + (((N : ℝ) - 2) / 2)) / 4 := by congr 2; ring
        _ = ((1 + ‖x‖ ^ 2) ^ (2 : ℝ) * (1 + ‖x‖ ^ 2) ^ (((N : ℝ) - 2) / 2)) / 4 := by
            rw [Real.rpow_add hr]
        _ = (1 + ‖x‖ ^ 2) ^ (2 : ℝ) / 4 * (1 + ‖x‖ ^ 2) ^ (((N : ℝ) - 2) / 2) := by ring
    -- Combine Equation (2.14) for `y` and `x` to get the PDE inequality for `w_λ`.
    have hw_ineq :
        ((1 + ‖x‖ ^ 2) / 2) ^ 2 *
          (secantCoeff N f u lam x t * reflectedDiff N lam u x t) ≤
        ((1 + ‖x‖ ^ 2) / 2) ^ 2 * deriv (reflectedDiff N lam u x) t -
          ellipticLaplaceBeltrami (fun z ↦ reflectedDiff N lam u z t) x +
          (N : ℝ) * ((N : ℝ) - 2) / 4 * reflectedDiff N lam u x t := by
      have h0 :
          ((1 + ‖x‖ ^ 2) / 2) ^ 2 * deriv (reflectedDiff N lam u x) t -
            ellipticLaplaceBeltrami (fun z ↦ reflectedDiff N lam u z t) x +
            (N : ℝ) * ((N : ℝ) - 2) / 4 * reflectedDiff N lam u x t -
            ((1 + ‖x‖ ^ 2) / 2) ^ 2 * (secantCoeff N f u lam x t * reflectedDiff N lam u x t) =
          ((((1 + ‖x‖ ^ 2) / 2) ^ 2 - ((1 + ‖y‖ ^ 2) / 2) ^ 2) * deriv (weightedSol N u y) t) +
            ((1 + ‖y‖ ^ 2) ^ (((N : ℝ) + 2) / 2) *
                f ‖y‖ ((conformalWeight N y)⁻¹ * weightedSol N u y t) t -
              (1 + ‖x‖ ^ 2) ^ (((N : ℝ) + 2) / 2) *
                f ‖x‖ ((conformalWeight N x)⁻¹ * weightedSol N u y t) t) / 4 := by
        have hsec_w : conformalWeight N x * (secantCoeff N f u lam x t * comparedSol N lam u x t) =
            secantCoeff N f u lam x t * reflectedDiff N lam u x t := by
          rw [comparedSol, mul_left_comm, mul_inv_cancel_left₀ (conformalWeight_ne_zero N x)]
        rw [hw_lap_g, h_inv, hv_eq_y, hv_eq_x, hwt_sub, reflectedDiff]
        have h_f_mul : ((1 + ‖x‖ ^ 2) / 2) ^ 2 *
            (secantCoeff N f u lam x t * (weightedSol N u y t - weightedSol N u x t)) =
            (1 + ‖x‖ ^ 2) ^ (((N : ℝ) + 2) / 2) / 4 *
              (f ‖x‖ ((conformalWeight N x)⁻¹ * weightedSol N u y t) t -
                f ‖x‖ ((conformalWeight N x)⁻¹ * weightedSol N u x t) t) := by
          rw [h_f_sec, ← reflectedDiff, hpow_x4, mul_assoc, hsec_w]
        rw [h_f_mul]
        dsimp [y]
        ring
      have h_rhs_nonneg : 0 ≤
          ((((1 + ‖x‖ ^ 2) / 2) ^ 2 - ((1 + ‖y‖ ^ 2) / 2) ^ 2) * deriv (weightedSol N u y) t) +
            ((1 + ‖y‖ ^ 2) ^ (((N : ℝ) + 2) / 2) *
                f ‖y‖ ((conformalWeight N y)⁻¹ * weightedSol N u y t) t -
              (1 + ‖x‖ ^ 2) ^ (((N : ℝ) + 2) / 2) *
                f ‖x‖ ((conformalWeight N x)⁻¹ * weightedSol N u y t) t) / 4 :=
        add_nonneg (mul_nonneg hdiff_sq_pos hvt_nonneg)
          (div_nonneg (sub_nonneg.2 hF3) (by norm_num))
      linarith
    -- Relate `Δ_g w_λ` to `Δ z_λ` via Equation (2.14) for `w_λ = conformalWeight * z_λ`.
    have hz_cd_x : ContDiffAt ℝ 2 (fun z ↦ comparedSol N lam u z t) x :=
      ((contDiff_conformalWeight N 2).contDiffAt.inv (conformalWeight_ne_zero N x)).mul
        (hw_cd_y.sub hw_cd_x)
    have h_eq_z := ellipticLaplaceBeltrami_conformalWeight_mul hz_cd_x
    have h_cw_z : (fun z ↦ conformalWeight N z * comparedSol N lam u z t) =
        fun z ↦ reflectedDiff N lam u z t := by
      ext z; simp [comparedSol]
    rw [h_cw_z] at h_eq_z
    have hzt_eq : deriv (reflectedDiff N lam u x) t =
        conformalWeight N x * deriv (comparedSol N lam u x) t := by
      have h_cw_t : reflectedDiff N lam u x =
          fun r ↦ conformalWeight N x * comparedSol N lam u x r := by
        ext r; simp [comparedSol]
      rw [h_cw_t]
      exact deriv_const_mul (conformalWeight N x)
        (((hu_reg.differentiableAt_time hy_ball ht).const_mul _).sub
          ((hu_reg.differentiableAt_time hx_ball ht).const_mul _) |>.const_mul _)
    have h_pos_fac : 0 < ((1 + ‖x‖ ^ 2) / 2) ^ 2 * conformalWeight N x :=
      mul_pos (by positivity) (conformalWeight_pos N x)
    rw [h_eq_z, hpow_x4, hzt_eq] at hw_ineq
    have h_scaled :
        ((1 + ‖x‖ ^ 2) / 2) ^ 2 * conformalWeight N x *
          (secantCoeff N f u lam x t * comparedSol N lam u x t) ≤
        ((1 + ‖x‖ ^ 2) / 2) ^ 2 * conformalWeight N x *
          (deriv (comparedSol N lam u x) t - Δ (fun z ↦ comparedSol N lam u z t) x) := by
      have hrw_left : ((1 + ‖x‖ ^ 2) / 2) ^ 2 * conformalWeight N x *
          (secantCoeff N f u lam x t * comparedSol N lam u x t) =
          ((1 + ‖x‖ ^ 2) / 2) ^ 2 * (secantCoeff N f u lam x t * reflectedDiff N lam u x t) := by
        rw [comparedSol]; field_simp [conformalWeight_ne_zero N x]
      have hrw_right : ((1 + ‖x‖ ^ 2) / 2) ^ 2 * conformalWeight N x *
          (deriv (comparedSol N lam u x) t - Δ (fun z ↦ comparedSol N lam u z t) x) =
          ((1 + ‖x‖ ^ 2) / 2) ^ 2 * (conformalWeight N x * deriv (comparedSol N lam u x) t) -
            (((1 + ‖x‖ ^ 2) / 2) ^ 2 * conformalWeight N x *
              Δ (fun z ↦ comparedSol N lam u z t) x +
              (N : ℝ) * ((N : ℝ) - 2) / 4 * (conformalWeight N x * comparedSol N lam u x t)) +
            (N : ℝ) * ((N : ℝ) - 2) / 4 * reflectedDiff N lam u x t := by
        have hcw_z' :
            conformalWeight N x * comparedSol N lam u x t = reflectedDiff N lam u x t := by
          rw [comparedSol, mul_inv_cancel_left₀ (conformalWeight_ne_zero N x)]
        rw [hcw_z']; ring
      linarith
    exact le_of_mul_le_mul_left h_scaled h_pos_fac
  -- Handle `ellipticReflect lam x = 0` by continuity along points `z_θ → x` with `‖z_θ‖ = ‖x‖`.
  intro x hx t ht
  by_cases hy0 : ellipticReflect lam x = 0
  · have hx0 : x ≠ 0 := ne_zero_of_mem_ellipticCap hN hlam hx
    have h0_lt : 0 < N := hpos
    have h1_lt : 1 < N := by omega
    set e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, h0_lt⟩ 1
    set e₁ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨1, h1_lt⟩ 1
    have he01 : ⟪e₀, e₁⟫_ℝ = 0 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin N)).inner_eq_zero (by simp)
    have he1_norm : ‖e₁‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin N)).norm_eq_one ⟨1, h1_lt⟩
    set v₀ : EuclideanSpace ℝ (Fin N) := ⟪x, e₁⟫_ℝ • e₀ - ⟪x, e₀⟫_ℝ • e₁
    have hv₀_ne : v₀ ≠ 0 := by
      intro hv0
      have hi : ⟪v₀, e₁⟫_ℝ = 0 := by simp [hv0]
      simp only [v₀, inner_sub_left, inner_smul_left, he01, mul_zero, zero_sub,
        real_inner_self_eq_norm_sq, he1_norm, one_pow, mul_one, neg_eq_zero,
        RCLike.conj_to_real] at hi
      have hc0 : 0 < coord0 x := coord0_pos_of_mem_ellipticCap hN hlam hx
      have he0_eq : e₀ = firstBasis N := (firstBasis_of_pos hpos).symm
      rw [coord0_def, ← he0_eq] at hc0
      linarith
    set v : EuclideanSpace ℝ (Fin N) := ‖v₀‖⁻¹ • v₀
    have hv_norm : ‖v‖ = 1 := by
      simp [v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv₀_ne)]
    have hxv : ⟪x, v⟫_ℝ = 0 := by
      have hxv₀ : ⟪x, v₀⟫_ℝ = 0 := by
        simp [v₀, inner_sub_right, inner_smul_right]
        ring
      simp [v, inner_smul_right, hxv₀]
    set z : ℝ → EuclideanSpace ℝ (Fin N) := fun θ ↦ Real.cos θ • x + Real.sin θ • (‖x‖ • v)
    have hz_norm : ∀ θ, ‖z θ‖ = ‖x‖ := by
      intro θ
      have horth : ⟪Real.cos θ • x, Real.sin θ • (‖x‖ • v)⟫_ℝ = 0 := by
        simp [inner_smul_left, inner_smul_right, hxv]
      have hsq : ‖z θ‖ ^ 2 = ‖x‖ ^ 2 := by
        dsimp only [z]
        rw [norm_add_sq_real, horth, mul_zero, add_zero]
        calc ‖Real.cos θ • x‖ ^ 2 + ‖Real.sin θ • (‖x‖ • v)‖ ^ 2
            = (Real.cos θ) ^ 2 * ‖x‖ ^ 2 + (Real.sin θ) ^ 2 * ‖x‖ ^ 2 := by
              rw [norm_smul, norm_smul, norm_smul, hv_norm, mul_one, Real.norm_eq_abs,
                Real.norm_eq_abs, Real.norm_of_nonneg (norm_nonneg x), mul_pow, sq_abs, mul_pow,
                sq_abs]
          _ = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * ‖x‖ ^ 2 := by ring
          _ = ‖x‖ ^ 2 := by rw [Real.cos_sq_add_sin_sq, one_mul]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
    have hz_cont : Continuous z :=
      (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
    have hz0 : z 0 = x := by simp [z]
    have hz_cap : ∀ᶠ θ in 𝓝[>] (0 : ℝ), z θ ∈ ellipticCap N lam :=
      (hz_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
        ((isOpen_ellipticCap N lam).mem_nhds (by simpa [hz0] using hx))
    have hz_ne_x : ∀ᶠ θ in 𝓝[>] (0 : ℝ), z θ ≠ x := by
      refine Filter.mem_of_superset (Ioo_mem_nhdsGT Real.pi_pos) fun θ hθ heq ↦ ?_
      have hinner : ⟪z θ, v⟫_ℝ = Real.sin θ * ‖x‖ := by
        simp [z, inner_add_left, inner_smul_left, hxv, hv_norm]
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
      have hpos_prod : 0 < Real.sin θ * ‖x‖ := mul_pos hsin_pos (norm_pos_iff.2 hx0)
      rw [heq, hxv] at hinner
      linarith
    have hz_ref_ne : ∀ᶠ θ in 𝓝[>] (0 : ℝ), ellipticReflect lam (z θ) ≠ 0 := by
      filter_upwards [hz_cap, hz_ne_x] with θ hθ_cap hθ_ne heq
      have h1 : ellipticReflect lam (z θ) = ellipticReflect lam x := heq.trans hy0.symm
      have h2 := congrArg (ellipticReflect lam) h1
      rw [ellipticReflect_involutive hlam.1.ne'
          (ne_ellipticCenter_of_mem_ellipticCap hlam.1 hθ_cap),
        ellipticReflect_involutive hlam.1.ne'
          (ne_ellipticCenter_of_mem_ellipticCap hlam.1 hx)] at h2
      exact hθ_ne h2
    have h_ineq_ev : ∀ᶠ θ in 𝓝[>] (0 : ℝ),
        secantCoeff N f u lam (z θ) t * comparedSol N lam u (z θ) t ≤
          deriv (comparedSol N lam u (z θ)) t - Δ (fun y ↦ comparedSol N lam u y t) (z θ) := by
      filter_upwards [hz_cap, hz_ref_ne] with θ hθ_cap hθ_ref
      exact h_nonzero (z θ) hθ_cap hθ_ref t ht
    have h_tend_z : Tendsto z (𝓝[>] 0) (𝓝 x) := by
      rw [← hz0]
      exact hz_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h_ref_cont : ContinuousAt (ellipticReflect lam) x := by
      have hx_ne_c : x ≠ ellipticCenter N lam := ne_ellipticCenter_of_mem_ellipticCap hlam.1 hx
      exact continuousAt_const.add ((continuousAt_const.div
        ((continuousAt_id.sub continuousAt_const).norm.pow 2)
        (pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hx_ne_c)))).smul
        (continuousAt_id.sub continuousAt_const))
    have h_tend_ref : Tendsto (fun θ ↦ ellipticReflect lam (z θ)) (𝓝[>] 0)
        (𝓝 (ellipticReflect lam x)) :=
      h_ref_cont.tendsto.comp h_tend_z
    have hy_ball : ellipticReflect lam x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 :=
      (norm_ellipticReflect_lt_norm hN hlam hx).2
    have hu_cont_x : ContinuousAt (fun w ↦ u w t) x :=
      (hu_reg.contDiffAt hx.1 ht).continuousAt
    have hu_cont_y : ContinuousAt (fun w ↦ u w t) (ellipticReflect lam x) :=
      (hu_reg.contDiffAt hy_ball ht).continuousAt
    set s₁ : EuclideanSpace ℝ (Fin N) → ℝ := fun w ↦
      ((1 + ‖ellipticReflect lam w‖ ^ 2) / (1 + ‖w‖ ^ 2)) ^ (((N : ℝ) - 2) / 2) *
        u (ellipticReflect lam w) t
    have hs₁_tend : Tendsto (fun θ ↦ s₁ (z θ)) (𝓝[>] 0) (𝓝 (s₁ x)) := by
      have hden_ne : (1 : ℝ) + ‖x‖ ^ 2 ≠ 0 := by positivity
      have hrat_ne : ((1 : ℝ) + ‖ellipticReflect lam x‖ ^ 2) / (1 + ‖x‖ ^ 2) ≠ 0 := by positivity
      have hrat_cont : ContinuousAt (fun w : EuclideanSpace ℝ (Fin N) ↦
          ((1 + ‖ellipticReflect lam w‖ ^ 2) / (1 + ‖w‖ ^ 2)) ^ (((N : ℝ) - 2) / 2)) x := by
        refine ((continuousAt_const.add (h_ref_cont.norm.pow 2)).div
          (continuousAt_const.add (continuousAt_id.norm.pow 2)) hden_ne).rpow_const
          (Or.inl hrat_ne)
      exact (hrat_cont.tendsto.comp h_tend_z).mul (hu_cont_y.tendsto.comp h_tend_ref)
    have hs₁_pos : 0 < s₁ x := by
      have hu_y_pos : 0 < u (ellipticReflect lam x) t := hu_pos _ hy_ball t ht
      dsimp [s₁]
      positivity
    have hf_cont_s₁ : ContinuousAt (fun s ↦ f ‖x‖ s t) (s₁ x) :=
      (hf_cont ‖x‖ ⟨norm_pos_iff.2 hx0, mem_ball_zero_iff.1 hx.1⟩ t ht).continuousAt
        (isOpen_Ioi.mem_nhds hs₁_pos)
    have hf_cont_s₂ : ContinuousAt (fun s ↦ f ‖x‖ s t) (u x t) :=
      (hf_cont ‖x‖ ⟨norm_pos_iff.2 hx0, mem_ball_zero_iff.1 hx.1⟩ t ht).continuousAt
        (isOpen_Ioi.mem_nhds (hu_pos x hx.1 t ht))
    have h_lhs_tend : Tendsto
        (fun θ ↦ secantCoeff N f u lam (z θ) t * comparedSol N lam u (z θ) t)
        (𝓝[>] 0) (𝓝 (secantCoeff N f u lam x t * comparedSol N lam u x t)) := by
      have h_eq_fn : (fun θ ↦ secantCoeff N f u lam (z θ) t * comparedSol N lam u (z θ) t) =
          fun θ ↦ f ‖x‖ (s₁ (z θ)) t - f ‖x‖ (u (z θ) t) t := by
        ext θ
        rw [secantCoeff_mul_comparedSol]
        dsimp only [s₁]
        rw [hz_norm θ]
      rw [h_eq_fn, secantCoeff_mul_comparedSol]
      exact (hf_cont_s₁.tendsto.comp hs₁_tend).sub
        (hf_cont_s₂.tendsto.comp (hu_cont_x.tendsto.comp h_tend_z))
    have hz_reg : IsParabolicC21On (ellipticCap N lam) I (comparedSol N lam u) :=
      hu_reg.comparedSol hN hlam
    have h_rhs_cont : ContinuousAt
        (fun w ↦ deriv (comparedSol N lam u w) t - Δ (fun y ↦ comparedSol N lam u y t) w) x := by
      have hmap : ContinuousOn (fun w : EuclideanSpace ℝ (Fin N) ↦ (w, t)) (ellipticCap N lam) :=
        continuousOn_id.prodMk continuousOn_const
      have hmaps : MapsTo (fun w : EuclideanSpace ℝ (Fin N) ↦ (w, t))
          (ellipticCap N lam) (ellipticCap N lam ×ˢ I) := fun w hw ↦ ⟨hw, ht⟩
      have h1 : ContinuousAt (fun w ↦ deriv (comparedSol N lam u w) t) x :=
        ((hz_reg.continuousOn_deriv_time.comp hmap hmaps).continuousAt
          ((isOpen_ellipticCap N lam).mem_nhds hx))
      have h2 : ContinuousAt (fun w ↦ Δ (fun y ↦ comparedSol N lam u y t) w) x :=
        ((hz_reg.continuousOn_laplacian.comp hmap hmaps).continuousAt
          ((isOpen_ellipticCap N lam).mem_nhds hx))
      exact h1.sub h2
    exact le_of_tendsto_of_tendsto h_lhs_tend (h_rhs_cont.tendsto.comp h_tend_z) h_ineq_ev
  · exact h_nonzero x hx hy0 t ht

/-- **Lemma 2.1 on `(0, ∞)`**. -/
theorem parabolic_ineq_comparedSol {N : ℕ} (hN : 2 ≤ N) {lam : ℝ}
    (hlam : lam ∈ Set.Ioo 0 1) {f : ℝ → ℝ → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hu_sol : IsReactionDiffusionSolution f u)
    (hu_pos : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0, 0 < u x t)
    (hut_nonneg : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0, 0 ≤ deriv (u x) t)
    (hf1 : SatisfiesF1 f) (hf3 : SatisfiesF3 N f) :
    ∀ x ∈ ellipticCap N lam, ∀ t > 0,
      secantCoeff N f u lam x t * comparedSol N lam u x t ≤
        deriv (comparedSol N lam u x) t - Δ (fun y ↦ comparedSol N lam u y t) x :=
  parabolic_ineq_comparedSol_on hN hlam hu_sol.parabolicC21On hu_pos hut_nonneg
    (fun _ hx _ ht ↦ hu_sol.pde_eq hx ht)
    (fun _ hr _ ht ↦ (hf1.continuousOn_u hr ht.le).continuousOn)
    (fun t ht ↦ hf3 t ht.le)

/-! ### Lemma 2.2 (outer normal derivative on `T_λ`) -/

/-- Outer normal derivative identity along `T_λ`. -/
theorem normalDeriv_comparedSol_on_geodesicPlane {N : ℕ} (_hN : 2 ≤ N) {lam : ℝ}
    (hlam : lam ∈ Set.Ioo 0 1) {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ geodesicPlane N lam)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : DifferentiableAt ℝ φ x₀) :
    DifferentiableAt ℝ (psiLambda N lam φ) x₀ ∧
      DifferentiableAt ℝ (fun x ↦ conformalWeight N x * φ x) x₀ ∧
      conformalWeight N x₀ * normalDeriv (psiLambda N lam φ) (unitOuterNormal lam x₀) x₀ =
        -2 * normalDeriv (fun x ↦ conformalWeight N x * φ x) (unitOuterNormal lam x₀) x₀ := by
  set R := ellipticRadius lam
  set c := ellipticCenter N lam
  set n := unitOuterNormal lam x₀
  have hR_pos : 0 < R := ellipticRadius_pos hlam.1
  have hx₀_norm : ‖x₀ - c‖ = R := hx₀.2
  have hx₀_ne : x₀ ≠ c := fun h ↦ by rw [h, sub_self, norm_zero] at hx₀_norm; linarith
  have hn_eq : n = -R⁻¹ • (x₀ - c) := by simp [n, unitOuterNormal_def, hx₀_norm, R, c]
  have hxc_eq : x₀ - c = -R • n := by
    rw [hn_eq, neg_smul, neg_smul, smul_neg, smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul,
      neg_neg]
  set v : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ conformalWeight N x * φ x
  have hv_diff : DifferentiableAt ℝ v x₀ :=
    ((contDiff_conformalWeight N 1).contDiffAt.differentiableAt one_ne_zero).mul hφ
  have href_diff : DifferentiableAt ℝ (ellipticReflect lam) x₀ := by
    have hcd : ContDiffAt ℝ 1 (ellipticReflect lam) x₀ :=
      contDiffAt_const.add ((contDiffAt_const.div
        ((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ)
        (pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hx₀_ne)))).smul
        (contDiffAt_id.sub contDiffAt_const))
    exact hcd.differentiableAt one_ne_zero
  have href_x₀ : ellipticReflect lam x₀ = x₀ :=
    ellipticReflect_eq_self_of_mem_geodesicPlane hlam.1 hx₀
  have hv_ref_diff : DifferentiableAt ℝ (fun x ↦ v (ellipticReflect lam x)) x₀ :=
    (href_x₀ ▸ hv_diff).comp x₀ href_diff
  have hcw_inv_diff : DifferentiableAt ℝ (fun x ↦ (conformalWeight N x)⁻¹) x₀ :=
    ((contDiff_conformalWeight N 1).contDiffAt.inv (conformalWeight_ne_zero N x₀)).differentiableAt
      one_ne_zero
  have hpsi_eq : psiLambda N lam φ =
      fun x ↦ (conformalWeight N x)⁻¹ * (v (ellipticReflect lam x) - v x) := by
    ext x; exact psiLambda_eq_conformalWeight N lam φ x
  have hpsi_diff : DifferentiableAt ℝ (psiLambda N lam φ) x₀ := by
    rw [hpsi_eq]
    exact hcw_inv_diff.mul (hv_ref_diff.sub hv_diff)
  refine ⟨hpsi_diff, hv_diff, ?_⟩
  -- Compute `normalDeriv (v ∘ ellipticReflect lam) n x₀ = - normalDeriv v n x₀`.
  have h_ref_line : (fun s : ℝ ↦ ellipticReflect lam (x₀ + s • n)) =ᶠ[𝓝 (0 : ℝ)]
      fun s : ℝ ↦ x₀ + (-R * s / (R - s)) • n := by
    filter_upwards [isOpen_Iio.mem_nhds (by linarith : (0 : ℝ) < R)] with s (hs : s < R)
    have hRs : 0 < R - s := sub_pos.2 hs
    have hsub : x₀ + s • n - c = -(R - s) • n := by
      rw [show x₀ + s • n - c = (x₀ - c) + s • n by abel, hxc_eq, neg_smul, neg_smul, sub_smul]
      abel
    have hn_norm : ‖n‖ = 1 := by
      rw [hn_eq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.2 hR_pos),
        hx₀_norm, inv_mul_cancel₀ hR_pos.ne']
    have hnorm_s : ‖x₀ + s • n - c‖ = R - s := by
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hRs, hn_norm, mul_one]
    rw [ellipticReflect_def]
    change c + (R ^ 2 / ‖x₀ + s • n - c‖ ^ 2) • (x₀ + s • n - c) = _
    rw [hnorm_s, hsub, smul_smul]
    have hc_eq : c = x₀ + R • n := by
      have : x₀ - c + c = -R • n + c := congrArg (· + c) hxc_eq
      rw [sub_add_cancel] at this
      have : x₀ + R • n = -R • n + c + R • n := congrArg (· + R • n) this
      simpa using this.symm
    have hcoeff : R ^ 2 / (R - s) ^ 2 * -(R - s) = -(R ^ 2 / (R - s)) := by
      field_simp [hRs.ne']
    rw [hcoeff, hc_eq, add_assoc, ← add_smul]
    congr 2
    field_simp [hRs.ne']
    ring
  have hq_deriv : HasDerivAt (fun s : ℝ ↦ -R * s / (R - s)) (-1) 0 := by
    have hnum : HasDerivAt (fun s : ℝ ↦ -R * s) (-R) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-R)
    have hden : HasDerivAt (fun s : ℝ ↦ R - s) (-1) 0 :=
      ((hasDerivAt_const (0 : ℝ) R).sub (hasDerivAt_id (0 : ℝ))).congr_deriv (by ring)
    refine (hnum.div hden (by simp [hR_pos.ne'])).congr_deriv ?_
    simp; field_simp [hR_pos.ne']
  have hv_line : HasDerivAt (fun s : ℝ ↦ v (x₀ + s • n)) (normalDeriv v n x₀) 0 := by
    have hline : HasDerivAt (fun s : ℝ ↦ x₀ + s • n) n 0 :=
      ((hasDerivAt_const (0 : ℝ) x₀).add ((hasDerivAt_id (0 : ℝ)).smul_const n)).congr_deriv
        (by simp)
    have hvf : HasFDerivAt v (fderiv ℝ v x₀) ((fun s : ℝ ↦ x₀ + s • n) 0) := by
      simpa only [zero_smul, add_zero] using hv_diff.hasFDerivAt
    have hcomp : HasDerivAt (v ∘ fun s : ℝ ↦ x₀ + s • n) ((fderiv ℝ v x₀) n) 0 :=
      hvf.comp_hasDerivAt 0 hline
    rw [normalDeriv_eq_fderiv_of_differentiableAt hv_diff]
    exact hcomp
  have hv_q : HasDerivAt (fun s : ℝ ↦ v (x₀ + (-R * s / (R - s)) • n))
      (-normalDeriv v n x₀) 0 := by
    have hq0 : (-R * (0 : ℝ) / (R - 0)) = 0 := by simp
    have hc : HasDerivAt ((fun s : ℝ ↦ v (x₀ + s • n)) ∘ fun s : ℝ ↦ -R * s / (R - s))
        (normalDeriv v n x₀ * -1) 0 := (hq0 ▸ hv_line).comp (0 : ℝ) hq_deriv
    exact hc.congr_deriv (by ring)
  have hv_ref_line : HasDerivAt (fun s : ℝ ↦ v (ellipticReflect lam (x₀ + s • n)))
      (-normalDeriv v n x₀) 0 := by
    refine hv_q.congr_of_eventuallyEq (h_ref_line.mono fun s hs ↦ ?_)
    simp [hs]
  have hw_line : HasDerivAt (fun s : ℝ ↦ v (ellipticReflect lam (x₀ + s • n)) - v (x₀ + s • n))
      (-2 * normalDeriv v n x₀) 0 :=
    (hv_ref_line.sub hv_line).congr_deriv (by ring)
  have hcw_line : DifferentiableAt ℝ (fun s : ℝ ↦ (conformalWeight N (x₀ + s • n))⁻¹) 0 := by
    have hline : DifferentiableAt ℝ (fun s : ℝ ↦ x₀ + s • n) 0 :=
      (differentiableAt_const _).add ((differentiableAt_id).smul_const n)
    have hcwf : DifferentiableAt ℝ (conformalWeight N) ((fun s : ℝ ↦ x₀ + s • n) 0) :=
      (contDiff_conformalWeight N 1).contDiffAt.differentiableAt one_ne_zero
    exact (DifferentiableAt.comp (g := conformalWeight N) 0 hcwf hline).inv
      (conformalWeight_ne_zero N _)
  have hpsi_line : HasDerivAt (fun s : ℝ ↦ psiLambda N lam φ (x₀ + s • n))
      ((conformalWeight N x₀)⁻¹ * (-2 * normalDeriv v n x₀)) 0 := by
    have hmul := hcw_line.hasDerivAt.mul hw_line
    have h0 : v (ellipticReflect lam (x₀ + (0 : ℝ) • n)) - v (x₀ + (0 : ℝ) • n) = 0 := by
      simp [href_x₀]
    have hmul0 : deriv (fun s : ℝ ↦ (conformalWeight N (x₀ + s • n))⁻¹) 0 *
        (v (ellipticReflect lam (x₀ + (0 : ℝ) • n)) - v (x₀ + (0 : ℝ) • n)) +
        (conformalWeight N (x₀ + (0 : ℝ) • n))⁻¹ * (-2 * normalDeriv v n x₀) =
        (conformalWeight N x₀)⁻¹ * (-2 * normalDeriv v n x₀) := by
      rw [h0, mul_zero, zero_add, zero_smul, add_zero]
    rw [hmul0] at hmul
    convert hmul using 1
    · ext s; exact psiLambda_eq_conformalWeight N lam φ (x₀ + s • n)
  rw [normalDeriv_eq_deriv_of_differentiableAt hpsi_diff, hpsi_line.deriv,
    mul_inv_cancel_left₀ (conformalWeight_ne_zero N x₀)]

theorem normalDeriv_conformalWeight_mul_pos_of_normalDeriv_psiLambda_neg {N : ℕ} (hN : 2 ≤ N)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo 0 1) {x₀ : EuclideanSpace ℝ (Fin N)}
    (hx₀ : x₀ ∈ geodesicPlane N lam) {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : DifferentiableAt ℝ φ x₀)
    (hneg : normalDeriv (psiLambda N lam φ) (unitOuterNormal lam x₀) x₀ < 0) :
    0 < normalDeriv (fun x ↦ conformalWeight N x * φ x) (unitOuterNormal lam x₀) x₀ := by
  have hid := (normalDeriv_comparedSol_on_geodesicPlane hN hlam hx₀ hφ).2.2
  have hpos := mul_neg_of_pos_of_neg (conformalWeight_pos N x₀) hneg
  linarith

/-- **Lemma 2.2**: time-dependent outer normal derivative
positivity on `T_λ`. -/
theorem normalDeriv_weightedSol_pos_of_normalDeriv_comparedSol_neg {N : ℕ} (hN : 2 ≤ N)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo 0 1) {x₀ : EuclideanSpace ℝ (Fin N)}
    (hx₀ : x₀ ∈ geodesicPlane N lam) {t₀ : ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hu : DifferentiableAt ℝ (fun x ↦ u x t₀) x₀)
    (hneg : normalDeriv (fun x ↦ comparedSol N lam u x t₀) (unitOuterNormal lam x₀) x₀ < 0) :
    0 < normalDeriv (fun x ↦ weightedSol N u x t₀) (unitOuterNormal lam x₀) x₀ := by
  have hcomp : (fun x ↦ comparedSol N lam u x t₀) = psiLambda N lam (fun x ↦ u x t₀) := by
    ext x; exact comparedSol_eq_psiLambda N lam u x t₀
  rw [hcomp] at hneg
  exact normalDeriv_conformalWeight_mul_pos_of_normalDeriv_psiLambda_neg hN hlam hx₀ hu hneg

end Papers.arxiv_2409_05366
