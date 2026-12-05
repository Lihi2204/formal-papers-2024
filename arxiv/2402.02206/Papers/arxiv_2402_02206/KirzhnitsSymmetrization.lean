module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. M. Farrell, D. Eaton, P. Chitnelawong,
   K. Bencheikh, B. P. van Zyl, "Preserving the Hermiticity of the One-Body Density Matrix for a
   Non-Interacting Fermi Gas", arXiv:2402.02206v1, https://arxiv.org/abs/2402.02206, DOI:
   https://doi.org/10.1088/1751-8121/ad74be. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02206.DensityMatrixDefs

import PaperLib.Analysis.SpecialFunctions.Bessel
import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
import Papers.arxiv_2402_02206.KirzhnitsNonSymmetric
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Symmetrization of the Kirzhnits One-Body Density Matrix into the Grammaticos--Voros Form

Center-of-mass/relative coordinate transformation $(\mathbf{r}, \mathbf{r}') \mapsto
(\mathbf{R}, \mathbf{s})$ of the $d$-dimensional Kirzhnits one-body density matrix prior to causal
inverse Laplace inversion in `arXiv:2402.02206v1`, formalized under standard Lean axioms.

## Source correspondence (`section_KODM.tex` & `section_AppendixA.tex`)

* `\label{invLap1}`, `\label{Bessel3}` (`section_AppendixA.tex:61, 68-74, 93`):
  `shiftedBesselInvLaplace`, `shiftedBesselInvLaplace_of_le`,
  `shiftedBesselInvLaplace_eq_besselJ`, `fderiv_shiftedBesselInvLaplace`.
* `\label{Vseries}`, `\label{X1term}`--`\label{X3term}`, `\label{A0term4}`
  (`section_KODM.tex:66-88`): `isBigO_cexp_neg_mul_leftEndpoint_sub`, `symmBloch0Kernel`,
  `causalInvLaplace_symmBloch0Kernel`, `causalInvLaplace_symmBloch0Kernel_eq_kodmA0Symm`,
  `isBigO_blochC0NonSymm_div_sub_symmBloch0Kernel`, `symmXa`, `symmXb`, `symmXc`, `symmXa_eq`,
  `symmXb_eq`, `symmXc_eq`, `symmXa_add_symmXb_add_symmXc_eq_kodmA0Symm`.
* `\label{A1term3}`, `\label{Y1term}`--`\label{Y3term}`, `\label{A1term4}`
  (`section_KODM.tex:103-117`): `symmBloch1Kernel`, `hasCausalInvLaplace_symmBloch1Kernel`,
  `causalInvLaplace_symmBloch1Kernel`, `causalInvLaplace_symmBloch1Kernel_eq_kodmA1Symm`,
  `isLittleO_blochC1NonSymm_div_sub_symmBloch1Kernel`,
  `isBigO_blochC1NonSymm_div_sub_symmBloch1Kernel`, `symmYa`, `symmYb`, `symmYc`, `symmYa_eq`,
  `symmYb_eq`, `symmYc_eq`, `symmYa_add_symmYb_add_symmYc_eq_kodmA1Symm`.
* `\label{A2term3}` (`section_KODM.tex:123-138`, `section_AppendixA.tex:41-44`):
  `symmBloch2Kernel`, `causalInvLaplace_symmBloch2Kernel`,
  `causalInvLaplace_symmBloch2Kernel_eq_kodmA2Symm`,
  `isBigO_blochC2NonSymm_div_sub_symmBloch2Kernel`, `symmA2InvLaplace`,
  `symmA2InvLaplace_eq_kodmA2Symm`, `kodmA2Symm_eq_directionalHessian`,
  `isBigO_kodmA2_leftEndpoint_sub_kodmA2Symm`,
  `fermiWavenumberSq_coeff_leftEndpoint_eq_of_quadratic` (with exactness of the Laplacian and
  directional-Hessian coefficients for quadratic potentials via
  `laplacian_leftEndpoint_eq_of_quadratic` and `directionalHessian_leftEndpoint_eq_of_quadratic`).
* `\label{GVODM}` (`section_KODM.tex:139-151`): `symmInvLaplace_sum_eq_kodmSymm`,
  `symmInvLaplace_sum_eq_gvodm`.

## Formalization Notes

* `\label{Y3term}` (`section_KODM.tex:108`): prints $m^{d/2}$ instead of $m^{d/2 - 1}$; formalized
  as `symmYcPrinted`, related via `symmYcPrinted_eq_mul_symmYc`, and refuted in
  `symmYa_add_symmYb_add_symmYcPrinted_ne_kodmA1Symm_harmonic`.
* `section_AppendixA.tex:43`: omits the square on $(\nabla V \cdot \mathbf{s})^2$ present in
  `\label{X3term}` and `section_AppendixA.tex:48`; `symmA2InvLaplace` includes the square.
* `\label{GVODM}` (`section_KODM.tex:145-147`): prints derivatives of $k_F$ rather than $k_F^2$ in
  the three $\hbar^2$ gradient terms; formalized as `gvodmPrinted` and refuted in
  `gvodmPrinted_ne_kodmSymm_harmonic`.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_02206

open Asymptotics ContinuousLinearMap Filter InnerProductSpace Laplacian
open scoped ContDiff Gradient Real RealInnerProductSpace Topology

/-! ### 1. Shifted Bessel--Laplace Radial Profile and Radial Gradient -/

/-- Shifted causal inverse Laplace profile $\mathcal{L}_\mu^{-1}\bigl\{\beta^{-(d / 2 + \xi)}
\mathrm{e}^{-m \|\mathbf{s}\|^2 / (2 \hbar^2 \beta) - \beta V(\mathbf{R})}\bigr\}$. -/
def shiftedBesselInvLaplace (d : ℕ) (ξ m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) : ℂ :=
  causalInvLaplace (V R) (fun β : ℂ ↦ β ^ (-((d : ℂ) / 2 + ξ)) *
    Complex.exp (-((m * ‖s‖ ^ 2 / (2 * ħ ^ 2) : ℝ) : ℂ) / β - β * (V R : ℂ))) μ

theorem shiftedBesselInvLaplace_def (d : ℕ) (ξ m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    shiftedBesselInvLaplace d ξ m ħ μ V = fun R s ↦ causalInvLaplace (V R)
      (fun β : ℂ ↦ β ^ (-((d : ℂ) / 2 + ξ)) *
        Complex.exp (-((m * ‖s‖ ^ 2 / (2 * ħ ^ 2) : ℝ) : ℂ) / β - β * (V R : ℂ))) μ := by rfl

@[simp, grind =] theorem shiftedBesselInvLaplace_apply (d : ℕ) (ξ m ħ μ : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (R s : EuclideanSpace ℝ (Fin d)) :
    shiftedBesselInvLaplace d ξ m ħ μ V R s = causalInvLaplace (V R)
      (fun β : ℂ ↦ β ^ (-((d : ℂ) / 2 + ξ)) *
        Complex.exp (-((m * ‖s‖ ^ 2 / (2 * ħ ^ 2) : ℝ) : ℂ) / β - β * (V R : ℂ))) μ := by rfl

/-- Outside the classically allowed region ($\mu \le V(\mathbf{R})$), `shiftedBesselInvLaplace`
vanishes identically. -/
theorem shiftedBesselInvLaplace_of_le (d : ℕ) (ξ m ħ : ℝ) {μ : ℝ}
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (R s : EuclideanSpace ℝ (Fin d)) (hμ : μ ≤ V R) :
    shiftedBesselInvLaplace d ξ m ħ μ V R s = 0 := causalInvLaplace_of_le _ hμ

/-- Closed-form Bessel evaluation of `shiftedBesselInvLaplace` inside the classically allowed
region ($m > 0$, $\hbar > 0$, $\mathbf{s} \ne 0$, $V(\mathbf{R}) < \mu$). -/
theorem shiftedBesselInvLaplace_eq_besselJ (d : ℕ) (ξ : ℝ) {m ħ μ : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {R s : EuclideanSpace ℝ (Fin d)} (hm : 0 < m)
    (hħ : 0 < ħ) (hs : s ≠ 0) (hV : V R < μ) :
    shiftedBesselInvLaplace d ξ m ħ μ V R s =
      (((ħ ^ 2 * fermiWavenumber m ħ μ V R / (m * ‖s‖)) ^ ((d : ℝ) / 2 + ξ - 1) *
          Real.besselJ ((d : ℝ) / 2 + ξ - 1) (fermiWavenumber m ħ μ V R * ‖s‖) : ℝ) : ℂ) := by
  rw [shiftedBesselInvLaplace_apply, causalInvLaplace_bessel d ξ hm hħ hs (V R) μ,
    ite_eq_left_iff.mpr fun h ↦ (h hV).elim]; congr 1
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have hkF_pos := fermiWavenumber_pos hm hħ hV
  have hbase : 2 * ħ ^ 2 * (μ - V R) / (m * ‖s‖ ^ 2) =
      (ħ ^ 2 * fermiWavenumber m ħ μ V R / (m * ‖s‖)) ^ 2 := by
    rw [div_pow, mul_pow, mul_pow, sq_fermiWavenumber hm.le hV.le, fermiWavenumberSq_apply]
    field_simp
  have harg : Real.sqrt (2 * m * (μ - V R)) * ‖s‖ / ħ = fermiWavenumber m ħ μ V R * ‖s‖ := by
    rw [fermiWavenumber_apply, fermiWavenumberSq_apply,
      show (2 * m / ħ ^ 2) * (μ - V R) = (2 * m * (μ - V R)) / ħ ^ 2 by ring,
      Real.sqrt_div (by positivity : 0 ≤ 2 * m * (μ - V R)), Real.sqrt_sq hħ.le,
      div_mul_eq_mul_div]
  rw [hbase, harg, ← Real.rpow_natCast (_ / _) 2,
    ← Real.rpow_mul (by positivity : 0 ≤ ħ ^ 2 * fermiWavenumber m ħ μ V R / (m * ‖s‖))]
  congr 2; push_cast; ring

/-- Directional derivative of `shiftedBesselInvLaplace d ξ m ħ μ V R` at $\mathbf{s} \ne 0$ along
$\mathbf{v} \in \mathbb{R}^d$ inside the classically allowed region ($V(\mathbf{R}) < \mu$). -/
theorem fderiv_shiftedBesselInvLaplace (d : ℕ) (ξ : ℝ) {m ħ μ : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {R s : EuclideanSpace ℝ (Fin d)} (hm : 0 < m)
    (hħ : 0 < ħ) (hs : s ≠ 0) (hV : V R < μ) (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun s' ↦ shiftedBesselInvLaplace d ξ m ħ μ V R s') s v =
      (((-fermiWavenumber m ħ μ V R * ⟪v, ‖s‖⁻¹ • s⟫_ℝ *
          (ħ ^ 2 * fermiWavenumber m ħ μ V R / (m * ‖s‖)) ^ ((d : ℝ) / 2 + ξ - 1) *
          Real.besselJ ((d : ℝ) / 2 + ξ) (fermiWavenumber m ħ μ V R * ‖s‖) : ℝ) : ℂ)) := by
  let kF := fermiWavenumber m ħ μ V R; let ν : ℝ := (d : ℝ) / 2 + ξ - 1
  have hkF := fermiWavenumber_pos hm hħ hV; have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs
  let c : ℝ := (ħ ^ 2 * kF ^ 2 / m) ^ ν
  let h : ℝ → ℂ := fun r ↦ ((c * ((kF * r) ^ (-ν) * Real.besselJ ν (kF * r)) : ℝ) : ℂ)
  have hrpow : ∀ {r : ℝ}, 0 < r → (ħ ^ 2 * kF / (m * r)) ^ ν = c * (kF * r) ^ (-ν) :=
    fun {r} hr ↦ by
      rw [show ħ ^ 2 * kF / (m * r) = (ħ ^ 2 * kF ^ 2 / m) * (kF * r)⁻¹ by field_simp,
        Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity),
        ← Real.rpow_neg (by positivity)]
  have hev : (fun s' ↦ shiftedBesselInvLaplace d ξ m ħ μ V R s') =ᶠ[𝓝 s] fun s' ↦ h ‖s'‖ := by
    filter_upwards [isOpen_ne.mem_nhds hs] with s' hs'
    rw [shiftedBesselInvLaplace_eq_besselJ d ξ hm hħ hs' hV]
    dsimp only [h, kF, ν]; rw [hrpow (norm_pos_iff.mpr hs'), mul_assoc]
  have hh_d : HasDerivAt h
      ((c * (-(kF * ‖s‖) ^ (-ν) * Real.besselJ (ν + 1) (kF * ‖s‖) * kF) : ℝ) : ℂ) ‖s‖ :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt ‖s‖
      (((hasDerivAt_rpow_neg_mul_besselJ_of_pos ν (mul_pos hkF hs_pos)).comp ‖s‖
        (((hasDerivAt_id ‖s‖).const_mul kF).congr_deriv (mul_one kF))).const_mul c)
  rw [hev.fderiv_eq, fderiv_comp_norm hs hh_d.differentiableAt v, hh_d.deriv,
    Complex.real_smul, ← Complex.ofReal_mul]; congr 1
  rw [show ⟪s, v⟫_ℝ / ‖s‖ = ⟪v, ‖s‖⁻¹ • s⟫_ℝ by
      rw [real_inner_smul_right, real_inner_comm, div_eq_inv_mul],
    show ν + 1 = (d : ℝ) / 2 + ξ by dsimp only [ν]; ring, hrpow hs_pos]
  change _ = -kF * ⟪v, ‖s‖⁻¹ • s⟫_ℝ * (c * (kF * ‖s‖) ^ (-ν)) *
    Real.besselJ ((d : ℝ) / 2 + ξ) (kF * ‖s‖); ring

/-! #### Radial Prefactor Bridge Helpers -/

private lemma shifted_rpow_eq (d n : ℕ) {ξ m ħ kF sNorm : ℝ} (hξ : ξ = 1 - (n : ℝ)) (hm : 0 < m)
    (hħ : 0 < ħ) (hkF : 0 < kF) (hs : 0 < sNorm) :
    (ħ ^ 2 * kF / (m * sNorm)) ^ ((d : ℝ) / 2 + ξ - 1) =
      ((m / (2 * π * ħ ^ 2)) ^ ((d : ℝ) / 2))⁻¹ *
        (kF ^ d / (2 * π * (kF * sNorm)) ^ ((d : ℝ) / 2)) * (m * sNorm / (ħ ^ 2 * kF)) ^ n := by
  have hbase_pos : 0 < ħ ^ 2 * kF / (m * sNorm) := by positivity
  have hsub : (ħ ^ 2 * kF / (m * sNorm)) ^ ((d : ℝ) / 2 + ξ - 1) =
      (ħ ^ 2 * kF / (m * sNorm)) ^ ((d : ℝ) / 2) * (m * sNorm / (ħ ^ 2 * kF)) ^ n := by
    rw [show (d : ℝ) / 2 + ξ - 1 = (d : ℝ) / 2 - (n : ℝ) by rw [hξ]; ring,
      Real.rpow_sub hbase_pos, Real.rpow_natCast, div_eq_mul_inv, ← inv_pow, inv_div]
  have hprod : (m / (2 * π * ħ ^ 2)) ^ ((d : ℝ) / 2) *
      (ħ ^ 2 * kF / (m * sNorm)) ^ ((d : ℝ) / 2) =
      kF ^ d / (2 * π * (kF * sNorm)) ^ ((d : ℝ) / 2) := by
    rw [← Real.mul_rpow (by positivity) hbase_pos.le,
      show (m / (2 * π * ħ ^ 2)) * (ħ ^ 2 * kF / (m * sNorm)) = kF ^ 2 / (2 * π * (kF * sNorm))
        by field_simp,
      Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast kF 2,
      ← Real.rpow_mul hkF.le, show ((2 : ℕ) : ℝ) * ((d : ℝ) / 2) = (d : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  rw [hsub, ← hprod, inv_mul_cancel_left₀ (by positivity)]

private lemma mass_planck_div_prefactor_eq (d : ℕ) (a b : ℝ) {m ħ : ℝ} (hm : 0 < m)
    (hħ : 0 < ħ) :
    a * m ^ ((d : ℝ) / 2) / (b * (2 * π) ^ ((d : ℝ) / 2) * ħ ^ (d : ℝ)) =
      (a / b) * (m / (2 * π * ħ ^ 2)) ^ ((d : ℝ) / 2) := by
  rcases eq_or_ne b 0 with rfl | hb; · simp
  rw [show ħ ^ (d : ℝ) = (ħ ^ 2) ^ ((d : ℝ) / 2) by
      rw [← Real.rpow_natCast ħ 2, ← Real.rpow_mul hħ.le]; congr 1; push_cast; ring,
    mul_assoc b, ← Real.mul_rpow (x := 2 * π) (y := ħ ^ 2) (by positivity) (by positivity),
    Real.div_rpow hm.le (by positivity)]; field_simp

private lemma mass_planck_prefactor_sub_one_eq (d : ℕ) (a b : ℝ) {m ħ : ℝ} (hm : 0 < m)
    (hħ : 0 < ħ) :
    a * m ^ ((d : ℝ) / 2 - 1) * ħ ^ ((2 : ℝ) - (d : ℝ)) / (b * (2 * π) ^ ((d : ℝ) / 2)) =
      (a / b) * (ħ ^ 2 / m) * (m / (2 * π * ħ ^ 2)) ^ ((d : ℝ) / 2) := by
  have h1 := mass_planck_div_prefactor_eq d 1 1 hm hħ; simp only [one_mul, div_one] at h1
  rw [← h1, Real.rpow_sub_one hm.ne', Real.rpow_sub hħ,
    show ħ ^ (2 : ℝ) = ħ ^ 2 by exact_mod_cast Real.rpow_natCast ħ 2]
  rcases eq_or_ne b 0 with rfl | hb <;> [simp; field_simp]

private lemma mass_planck_div_prefactor_sub_one_eq (d : ℕ) (a b : ℝ) {m ħ : ℝ} (hm : 0 < m)
    (hħ : 0 < ħ) :
    a * m ^ ((d : ℝ) / 2 - 1) / (b * (2 * π) ^ ((d : ℝ) / 2) * ħ ^ ((d : ℝ) - 2)) =
      (a / b) * (ħ ^ 2 / m) * (m / (2 * π * ħ ^ 2)) ^ ((d : ℝ) / 2) := by
  rw [← mass_planck_prefactor_sub_one_eq d a b hm hħ,
    show (2 : ℝ) - (d : ℝ) = -((d : ℝ) - 2) by ring, Real.rpow_neg hħ.le]; field_simp

private lemma besselPrefactor_zpow_eq {d : ℕ} (p : ℤ) (pn : ℕ) (hp : p = pn) (q : ℕ)
    {c ν g kF : ℝ} (hkF : 0 < kF) {sNorm : ℝ} :
    besselPrefactor d p q c ν g kF sNorm =
      (g * kF ^ d * (kF * sNorm) ^ q / (kF ^ pn * c * (2 * π * (kF * sNorm)) ^ ((d : ℝ) / 2))) *
        Real.besselJ ν (kF * sNorm) := by
  rw [hp, besselPrefactor_apply, zpow_sub₀ hkF.ne', zpow_natCast, zpow_natCast]; field_simp

private lemma inner_grad_fermiWavenumberSq_unit {d : ℕ} {m ħ μ : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {R : EuclideanSpace ℝ (Fin d)}
    (hV : DifferentiableAt ℝ V R) (s : EuclideanSpace ℝ (Fin d)) :
    ⟪∇ (fermiWavenumberSq m ħ μ V) R, ‖s‖⁻¹ • s⟫_ℝ = -(2 * m / ħ ^ 2) * ‖s‖⁻¹ * ⟪∇ V R, s⟫_ℝ := by
  rw [gradient_fermiWavenumberSq hV, real_inner_smul_left, real_inner_smul_right]; ring

private lemma inner_grad_inner_grad_fermiWavenumberSq_unit {d : ℕ} {m ħ μ : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {R : EuclideanSpace ℝ (Fin d)} (hV : ContDiffAt ℝ 2 V R)
    (s : EuclideanSpace ℝ (Fin d)) :
    ⟪∇ (fun R' ↦ ⟪∇ (fermiWavenumberSq m ħ μ V) R', ‖s‖⁻¹ • s⟫_ℝ) R, ‖s‖⁻¹ • s⟫_ℝ =
      -(2 * m / ħ ^ 2) * (‖s‖⁻¹) ^ 2 * directionalHessian V R s := by
  have hkF2 : ContDiffAt ℝ 2 (fermiWavenumberSq m ħ μ V) R := by
    rw [fermiWavenumberSq_def]; exact contDiffAt_const.mul (contDiffAt_const.sub hV)
  rw [inner_gradient_inner_gradient_const_eq_directionalHessian hkF2,
    directionalHessian_smul_right, directionalHessian_fermiWavenumberSq hV]; ring

private lemma tendsto_leftEndpoint_zero {d : ℕ} (R : EuclideanSpace ℝ (Fin d)) :
    Tendsto (leftEndpoint R) (𝓝 0) (𝓝 R) := by
  simpa only [leftEndpoint_zero_right] using
    (hasFDerivAt_leftEndpoint_rel R 0).continuousAt.tendsto

private lemma continuousAt_isBigO_one {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContinuousAt f 0) :
    f =O[𝓝 0] (fun _ ↦ (1 : ℝ)) := by
  refine IsBigO.of_bound (‖f 0‖ + 1) ?_
  filter_upwards [hf.norm.eventually_lt continuousAt_const (lt_add_one (‖f 0‖))] with s hs
  simpa using hs.le

private lemma isBigO_pow_ge_nhds_zero {d m n : ℕ} (h : n ≤ m) :
    (fun s : EuclideanSpace ℝ (Fin d) ↦ ‖s‖ ^ m) =O[𝓝 0] fun s ↦ ‖s‖ ^ n :=
  IsBigO.of_bound 1 (Filter.Eventually.mono
    (Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin d)) one_pos) fun s hs ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, abs_norm, one_mul]
      exact pow_le_pow_of_le_one (norm_nonneg s) (mem_ball_zero_iff.mp hs).le h)

private lemma isBigO_pow_one_nhds_zero {d : ℕ} (m : ℕ) :
    (fun s : EuclideanSpace ℝ (Fin d) ↦ ‖s‖ ^ m) =O[𝓝 0] fun _ ↦ (1 : ℝ) := by
  simpa only [pow_zero] using isBigO_pow_ge_nhds_zero (Nat.zero_le m)

private lemma isBigO_pow_norm_nhds_zero {d : ℕ} (m : ℕ) (hm : 1 ≤ m := by norm_num) :
    (fun s : EuclideanSpace ℝ (Fin d) ↦ ‖s‖ ^ m) =O[𝓝 0] fun s ↦ ‖s‖ := by
  simpa only [pow_one] using isBigO_pow_ge_nhds_zero hm

private lemma const_isBigO_one {d : ℕ} {F : Type*} [NormedAddCommGroup F] (c : F) :
    (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) =O[𝓝 0] (fun _ ↦ (1 : ℝ)) :=
  continuousAt_isBigO_one continuousAt_const

private lemma prod_sub_isBigO_nhds_zero {d : ℕ} {R : Type*} [NormedCommRing R]
    {P₁ P₂ f₁ f₂ : EuclideanSpace ℝ (Fin d) → R}
    (hP_sub : (fun s ↦ P₁ s - P₂ s) =O[𝓝 0] (fun s ↦ ‖s‖))
    (hP_O : P₁ =O[𝓝 0] (fun _ ↦ (1 : ℝ)))
    (hf_sub : (fun s ↦ f₁ s - f₂ s) =O[𝓝 0] (fun s ↦ ‖s‖))
    (hf_O : f₂ =O[𝓝 0] (fun _ ↦ (1 : ℝ))) :
    (fun s ↦ P₁ s * f₁ s - P₂ s * f₂ s) =O[𝓝 0] (fun s ↦ ‖s‖) := by
  have h1 := hP_sub.mul hf_O; have h2 := hP_O.mul hf_sub
  simp only [mul_one] at h1; simp only [one_mul] at h2
  exact (h1.add h2).congr' (Eventually.of_forall fun _ ↦ by ring)
    (Eventually.of_forall fun _ ↦ rfl)

private lemma inner_self_bound {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    (fun s ↦ ⟪f s, s⟫_ℝ) =O[𝓝 0] (fun s ↦ ‖f s‖ * ‖s‖) :=
  IsBigO.of_bound 1 (Eventually.of_forall fun s ↦ by
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), one_mul]
    exact abs_real_inner_le_norm (f s) s)

private lemma inner_self_isBigO {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f =O[𝓝 0] g) :
    (fun s ↦ ⟪f s, s⟫_ℝ) =O[𝓝 0] (fun s ↦ g s * ‖s‖) :=
  (inner_self_bound f).trans (hf.norm_left.mul (isBigO_refl _ _))

private lemma inner_self_isLittleO {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f =o[𝓝 0] g) :
    (fun s ↦ ⟪f s, s⟫_ℝ) =o[𝓝 0] (fun s ↦ g s * ‖s‖) :=
  (inner_self_bound f).trans_isLittleO (hf.norm_left.mul_isBigO (isBigO_refl _ _))

private lemma freeBlochFactor_isBigO_one (d : ℕ) {m ħ : ℝ} {β : ℂ}
    (hm : 0 < m) (hħ : 0 < ħ) (hβ : 0 < β.re) :
    freeBlochFactor d m ħ β =O[𝓝 (0 : EuclideanSpace ℝ (Fin d))] (fun _ ↦ (1 : ℝ)) := by
  let C : ℂ := ((m / (2 * π * ħ ^ 2) : ℝ) : ℂ) ^ ((d : ℂ) / 2) * β ^ (-((d : ℂ) / 2))
  refine IsBigO.of_bound ‖C‖ (Eventually.of_forall fun s ↦ ?_)
  rw [freeBlochFactor_apply, norm_mul, norm_one, mul_one]
  refine mul_le_of_le_one_right (norm_nonneg C) ?_
  rw [Complex.norm_exp, Real.exp_le_one_iff, neg_div, div_eq_mul_inv, Complex.neg_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.inv_re,
    neg_nonpos]
  exact mul_nonneg (by positivity) (div_nonneg hβ.le (Complex.normSq_nonneg β))

private lemma hasCausalInvLaplace_freeBlochMode (d : ℕ) (c ξ : ℝ) {m ħ : ℝ}
    (V : EuclideanSpace ℝ (Fin d) → ℝ) {R s : EuclideanSpace ℝ (Fin d)}
    (hm : 0 < m) (hħ : 0 < ħ) (hs : s ≠ 0) :
    HasCausalInvLaplace (V R)
      (fun β ↦ (c : ℂ) * freeBlochFactor d m ħ β s * Complex.exp (-β * (V R : ℂ)) *
        β ^ (-(ξ : ℂ)))
      (fun μ ↦ ((c * (m / (2 * π * ħ ^ 2)) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
        shiftedBesselInvLaplace d ξ m ħ μ V R s) := by
  let K : ℂ := ((c * (m / (2 * π * ħ ^ 2)) ^ ((d : ℝ) / 2) : ℝ) : ℂ)
  have hb := (hasCausalInvLaplace_bessel d ξ hm hħ hs (V R)).const_mul K
  rw [show (fun μ ↦ K * if V R < μ then _ else 0) =
      fun μ ↦ K * shiftedBesselInvLaplace d ξ m ħ μ V R s from funext fun μ ↦ by
    rw [shiftedBesselInvLaplace_apply, causalInvLaplace_bessel d ξ hm hħ hs (V R) μ]] at hb
  refine (HasCausalInvLaplace.congr_re_pos fun β hβ ↦ ?_).mpr hb
  have hβ0 : β ≠ 0 := by contrapose! hβ; simp [hβ]
  rw [freeBlochFactor_apply, show ((m / (2 * π * ħ ^ 2) : ℝ) : ℂ) ^ ((d : ℂ) / 2) =
      (((m / (2 * π * ħ ^ 2)) ^ ((d : ℝ) / 2) : ℝ) : ℂ) by
      rw [show ((d : ℂ) / 2) = (((d : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (by positivity)],
    show -((d : ℂ) / 2 + (ξ : ℂ)) = -((d : ℂ) / 2) + -(ξ : ℂ) by ring,
    Complex.cpow_add _ _ hβ0, sub_eq_add_neg (-((m * ‖s‖ ^ 2 / (2 * ħ ^ 2) : ℝ) : ℂ) / β),
    Complex.exp_add, neg_mul]; dsimp only [K]; push_cast; ring

private lemma hasFDerivAt_cexp_neg_mul_leftEndpoint {d : ℕ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {R : EuclideanSpace ℝ (Fin d)} (hVd : DifferentiableAt ℝ V R) (β : ℂ) :
    HasFDerivAt (fun s ↦ Complex.exp (-β * (V (leftEndpoint R s) : ℂ)))
      (Complex.exp (-β * (V R : ℂ)) • ((-(β / 2)) •
        (Complex.ofRealCLM.comp (toDual ℝ (EuclideanSpace ℝ (Fin d)) (∇ V R))))) 0 := by
  have h1 : HasFDerivAt (fun s ↦ V (leftEndpoint R s))
      ((1 / 2 : ℝ) • toDual ℝ (EuclideanSpace ℝ (Fin d)) (∇ V R)) 0 :=
    (((leftEndpoint_zero_right R ▸ hVd.hasGradientAt.hasFDerivAt).comp 0
      (hasFDerivAt_leftEndpoint_rel R 0)).congr_fderiv (by ext u; simp))
  refine ((Complex.ofRealCLM.hasFDerivAt.comp 0 h1).const_mul (-β)).cexp.congr_fderiv ?_
  dsimp only [Function.comp_def]; rw [leftEndpoint_zero_right]; ext u; simp [smul_eq_mul]; ring

private lemma directionalHessian_self_isBigO {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R : EuclideanSpace ℝ (Fin d)) :
    (fun s ↦ directionalHessian V R s) =O[𝓝 0] (fun s ↦ ‖s‖ ^ 2) := by
  let B := fderiv ℝ (fderiv ℝ V) R
  refine IsBigO.of_bound ‖B‖ (Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_norm, directionalHessian_apply,
    bilinearIteratedFDerivTwo_eq_iteratedFDeriv, iteratedFDeriv_two_apply, ← Real.norm_eq_abs]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact B.le_opNorm₂ s s |>.trans_eq (by ring)

/-! ### 2. $A_0$ Change of Variables -/

/-- Third-order remainder bound for the exponential potential expansion around $\mathbf{R}$: for
$V \in C^3$ at $\mathbf{R}$ and any $\beta \in \mathbb{C}$,
$\mathrm{e}^{-\beta V(\mathbf{R} + \frac{1}{2}\mathbf{s})} - \mathrm{e}^{-\beta V(\mathbf{R})}
\bigl(1 - \beta\bigl(\frac{1}{2}\langle \nabla V(\mathbf{R}), \mathbf{s}\rangle +
\frac{1}{8} D^2 V(\mathbf{R})(\mathbf{s}, \mathbf{s})\bigr) +
\frac{\beta^2}{8}\langle \nabla V(\mathbf{R}), \mathbf{s}\rangle^2\bigr)
= O(\|\mathbf{s}\|^3)$. -/
theorem isBigO_cexp_neg_mul_leftEndpoint_sub {d : ℕ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {R : EuclideanSpace ℝ (Fin d)} (hV : ContDiffAt ℝ 3 V R) (β : ℂ) :
    (fun s ↦ Complex.exp (-β * (V (leftEndpoint R s) : ℂ)) - Complex.exp (-β * (V R : ℂ)) *
        (1 - β * (((1 / 2 : ℝ) * ⟪∇ V R, s⟫_ℝ + (1 / 8 : ℝ) * directionalHessian V R s : ℝ) : ℂ) +
          (β ^ 2 / 8) * (⟪∇ V R, s⟫_ℝ : ℂ) ^ 2)) =O[𝓝 0] (fun s ↦ ‖s‖ ^ 3) := by
  let L : EuclideanSpace ℝ (Fin d) → ℝ := fun s ↦ (1 / 2 : ℝ) * ⟪∇ V R, s⟫_ℝ
  let Q : EuclideanSpace ℝ (Fin d) → ℝ := fun s ↦ (1 / 8 : ℝ) * directionalHessian V R s
  let rem := fun s ↦ V (leftEndpoint R s) - potentialQuadApprox V R s
  let δ := fun s ↦ V (leftEndpoint R s) - V R
  let w : EuclideanSpace ℝ (Fin d) → ℂ := fun s ↦ -β * (δ s : ℂ)
  have hrem : rem =O[𝓝 0] fun s ↦ ‖s‖ ^ 3 := isBigO_leftEndpoint_sub_potentialQuadApprox hV
  have hL : L =O[𝓝 0] fun s ↦ ‖s‖ := (((1 / 2 : ℝ) • innerSL ℝ (∇ V R)).isBigO_id _).norm_right
  have hQ : Q =O[𝓝 0] fun s ↦ ‖s‖ ^ 2 := (directionalHessian_self_isBigO V R).const_mul_left _
  have hδ_decomp : ∀ s, δ s = L s + Q s + rem s := fun s ↦ by
    dsimp only [δ, L, Q, rem]; rw [potentialQuadApprox_apply]; ring
  have hQR : (fun s ↦ Q s + rem s) =O[𝓝 0] fun s ↦ ‖s‖ ^ 2 :=
    hQ.add (hrem.trans (isBigO_pow_ge_nhds_zero (by norm_num : 2 ≤ 3)))
  have hδ_O : δ =O[𝓝 0] fun s ↦ ‖s‖ :=
    (hL.add (hQR.trans (isBigO_pow_norm_nhds_zero 2))).congr'
      (Eventually.of_forall fun s ↦ by dsimp only; rw [hδ_decomp]; ring)
      (Eventually.of_forall fun _ ↦ rfl)
  have hw_O : w =O[𝓝 0] fun s ↦ ‖s‖ := (Complex.isBigO_ofReal_left.mpr hδ_O).const_mul_left (-β)
  have hexp_w : (fun s ↦ Complex.exp (w s) - (1 + w s + (w s) ^ 2 / 2)) =O[𝓝 0] fun s ↦ ‖s‖ ^ 3 :=
    have hexp_z : (fun z : ℂ ↦ Complex.exp z - (1 + z + z ^ 2 / 2)) =O[𝓝 (0 : ℂ)]
        fun z ↦ ‖z‖ ^ 3 := by
      simpa [Complex.exp_eq_exp_ℂ, div_eq_inv_mul] using
        (NormedSpace.isBigO_exp_sub_quadratic (𝕂 := ℂ) (A := ℂ))
    (hexp_z.comp_tendsto (hw_O.trans_tendsto tendsto_norm_zero)).trans
      (by simpa [Function.comp_def] using hw_O.norm_left.pow 3)
  have hpoly : (fun s ↦ (1 + w s + (w s) ^ 2 / 2) -
      (1 - β * ((L s + Q s : ℝ) : ℂ) + (β ^ 2 / 8) * (⟪∇ V R, s⟫_ℝ : ℂ) ^ 2)) =O[𝓝 0]
      fun s ↦ ‖s‖ ^ 3 :=
    (((Complex.isBigO_ofReal_left.mpr hrem).const_mul_left (-β)).add
      ((Complex.isBigO_ofReal_left.mpr (by simpa [pow_succ] using hQR.mul (hδ_O.add hL))
        ).const_mul_left (β ^ 2 / 2))).congr'
      (Eventually.of_forall fun s ↦ by
        dsimp only [w]; rw [hδ_decomp s]; dsimp only [L]; push_cast; ring)
      (Eventually.of_forall fun _ ↦ rfl)
  refine ((hexp_w.add hpoly).const_mul_left (Complex.exp (-β * (V R : ℂ)))).congr'
    (Eventually.of_forall fun s ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only [L, Q]
  rw [show Complex.exp (-β * (V (leftEndpoint R s) : ℂ)) =
      Complex.exp (-β * (V R : ℂ)) * Complex.exp (w s) by
    dsimp only [w, δ]; rw [← Complex.exp_add]; congr 1; push_cast; ring]; push_cast; ring

/-- Zeroth-order contribution $X_a(\mathbf{R}, \mathbf{s})$ in the symmetrization of $A_0$. -/
def symmXa (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((g * (m / (2 * π * ħ ^ 2)) ^ ((d : ℝ) / 2) : ℝ) : ℂ) * shiftedBesselInvLaplace d 1 m ħ μ V R s

theorem symmXa_def (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    symmXa d g m ħ μ V = fun R s ↦ ((g * (m / (2 * π * ħ ^ 2)) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
      shiftedBesselInvLaplace d 1 m ħ μ V R s := by rfl

@[simp, grind =] theorem symmXa_apply (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) : symmXa d g m ħ μ V R s =
      ((g * (m / (2 * π * ħ ^ 2)) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
        shiftedBesselInvLaplace d 1 m ħ μ V R s := by rfl

/-- Linear-and-Hessian contribution $X_b(\mathbf{R}, \mathbf{s})$ in the symmetrization of
$A_0$. -/
def symmXb (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((-g * (m / (2 * π * ħ ^ 2)) ^ ((d : ℝ) / 2) *
      ((1 / 2 : ℝ) * ⟪∇ V R, s⟫_ℝ + (1 / 8 : ℝ) * directionalHessian V R s) : ℝ) : ℂ) *
    shiftedBesselInvLaplace d 0 m ħ μ V R s

theorem symmXb_def (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    symmXb d g m ħ μ V = fun R s ↦ ((-g * (m / (2 * π * ħ ^ 2)) ^ ((d : ℝ) / 2) *
        ((1 / 2 : ℝ) * ⟪∇ V R, s⟫_ℝ + (1 / 8 : ℝ) * directionalHessian V R s) : ℝ) : ℂ) *
      shiftedBesselInvLaplace d 0 m ħ μ V R s := by rfl

@[simp, grind =] theorem symmXb_apply (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) : symmXb d g m ħ μ V R s =
      ((-g * (m / (2 * π * ħ ^ 2)) ^ ((d : ℝ) / 2) *
          ((1 / 2 : ℝ) * ⟪∇ V R, s⟫_ℝ + (1 / 8 : ℝ) * directionalHessian V R s) : ℝ) : ℂ) *
        shiftedBesselInvLaplace d 0 m ħ μ V R s := by rfl

/-- Squared-gradient contribution $X_c(\mathbf{R}, \mathbf{s})$ in the symmetrization of $A_0$. -/
def symmXc (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (((g / 8) * (m / (2 * π * ħ ^ 2)) ^ ((d : ℝ) / 2) * ⟪∇ V R, s⟫_ℝ ^ 2 : ℝ) : ℂ) *
    shiftedBesselInvLaplace d (-1) m ħ μ V R s

theorem symmXc_def (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    symmXc d g m ħ μ V = fun R s ↦ (((g / 8) * (m / (2 * π * ħ ^ 2)) ^ ((d : ℝ) / 2) *
      ⟪∇ V R, s⟫_ℝ ^ 2 : ℝ) : ℂ) * shiftedBesselInvLaplace d (-1) m ħ μ V R s := by rfl

@[simp, grind =] theorem symmXc_apply (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) : symmXc d g m ħ μ V R s =
      (((g / 8) * (m / (2 * π * ħ ^ 2)) ^ ((d : ℝ) / 2) *
        ⟪∇ V R, s⟫_ℝ ^ 2 : ℝ) : ℂ) * shiftedBesselInvLaplace d (-1) m ħ μ V R s := by rfl

/-- Closed-form evaluation of `symmXa` inside the classically allowed region. -/
theorem symmXa_eq (d : ℕ) (g : ℝ) {m ħ μ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {R s : EuclideanSpace ℝ (Fin d)} (hm : 0 < m) (hħ : 0 < ħ) (hs : s ≠ 0) (hV : V R < μ) :
    symmXa d g m ħ μ V R s = (((g * fermiWavenumber m ħ μ V R ^ d /
        (2 * π * (fermiWavenumber m ħ μ V R * ‖s‖)) ^ ((d : ℝ) / 2)) *
      Real.besselJ ((d : ℝ) / 2) (fermiWavenumber m ħ μ V R * ‖s‖) : ℝ) : ℂ) := by
  rw [symmXa_apply, shiftedBesselInvLaplace_eq_besselJ d 1 hm hħ hs hV, ← Complex.ofReal_mul]
  congr 1
  have hkF : 0 < fermiWavenumber m ħ μ V R := fermiWavenumber_pos hm hħ hV
  rw [shifted_rpow_eq d 0 (by norm_num) hm hħ hkF (norm_pos_iff.mpr hs),
    show (d : ℝ) / 2 + 1 - 1 = (d : ℝ) / 2 by ring]
  simp only [pow_zero, mul_one]; field_simp

/-- Closed-form evaluation of `symmXb` inside the classically allowed region for $V \in C^2$. -/
theorem symmXb_eq (d : ℕ) (g : ℝ) {m ħ μ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {R s : EuclideanSpace ℝ (Fin d)} (hm : 0 < m) (hħ : 0 < ħ) (hs : s ≠ 0) (hV_lt : V R < μ)
    (hV : ContDiffAt ℝ 2 V R) :
    symmXb d g m ħ μ V R s =
      (((besselPrefactor d 3 2 4 ((d : ℝ) / 2 - 1) g (fermiWavenumber m ħ μ V R) ‖s‖ *
          ⟪∇ (fermiWavenumberSq m ħ μ V) R, ‖s‖⁻¹ • s⟫_ℝ +
        besselPrefactor d 4 3 16 ((d : ℝ) / 2 - 1) g (fermiWavenumber m ħ μ V R) ‖s‖ *
          ⟪∇ (fun R' ↦ ⟪∇ (fermiWavenumberSq m ħ μ V) R', ‖s‖⁻¹ • s⟫_ℝ) R,
            ‖s‖⁻¹ • s⟫_ℝ : ℝ)) : ℂ) := by
  rw [symmXb_apply, shiftedBesselInvLaplace_eq_besselJ d 0 hm hħ hs hV_lt, ← Complex.ofReal_mul]
  congr 1
  have hkF : 0 < fermiWavenumber m ħ μ V R := fermiWavenumber_pos hm hħ hV_lt
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs
  rw [shifted_rpow_eq d 1 (by norm_num) hm hħ hkF hs_pos,
    show (d : ℝ) / 2 + 0 - 1 = (d : ℝ) / 2 - 1 by ring,
    inner_grad_fermiWavenumberSq_unit (hV.differentiableAt two_ne_zero) s,
    inner_grad_inner_grad_fermiWavenumberSq_unit hV s, besselPrefactor_zpow_eq 3 3 rfl 2 hkF,
    besselPrefactor_zpow_eq 4 4 rfl 3 hkF]; field_simp; ring

/-- Closed-form evaluation of `symmXc` in the classically allowed region for differentiable
$V$. -/
theorem symmXc_eq (d : ℕ) (g : ℝ) {m ħ μ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {R s : EuclideanSpace ℝ (Fin d)} (hm : 0 < m) (hħ : 0 < ħ) (hs : s ≠ 0) (hV_lt : V R < μ)
    (hV : DifferentiableAt ℝ V R) :
    symmXc d g m ħ μ V R s =
      (((besselPrefactor d 6 4 32 ((d : ℝ) / 2 - 2) g (fermiWavenumber m ħ μ V R) ‖s‖ *
          ⟪∇ (fermiWavenumberSq m ħ μ V) R, ‖s‖⁻¹ • s⟫_ℝ ^ 2 : ℝ)) : ℂ) := by
  rw [symmXc_apply, shiftedBesselInvLaplace_eq_besselJ d (-1) hm hħ hs hV_lt,
    ← Complex.ofReal_mul]
  congr 1
  have hkF : 0 < fermiWavenumber m ħ μ V R := fermiWavenumber_pos hm hħ hV_lt
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs
  rw [shifted_rpow_eq d 2 (by norm_num) hm hħ hkF hs_pos,
    show (d : ℝ) / 2 + -1 - 1 = (d : ℝ) / 2 - 2 by ring, inner_grad_fermiWavenumberSq_unit hV s,
    besselPrefactor_zpow_eq 6 6 rfl 4 hkF]; field_simp; ring

/-- Summing $X_a + X_b + X_c$ in symmetric coordinates yields `kodmA0Symm`. -/
theorem symmXa_add_symmXb_add_symmXc_eq_kodmA0Symm (d : ℕ) (g : ℝ) {m ħ μ : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {R s : EuclideanSpace ℝ (Fin d)} (hm : 0 < m)
    (hħ : 0 < ħ) (hs : s ≠ 0) (hV_lt : V R < μ) (hV : ContDiffAt ℝ 2 V R) :
    symmXa d g m ħ μ V R s + symmXb d g m ħ μ V R s + symmXc d g m ħ μ V R s =
      (kodmA0Symm d g m ħ μ V R s : ℂ) := by
  rw [symmXa_eq d g hm hħ hs hV_lt, symmXb_eq d g hm hħ hs hV_lt hV,
    symmXc_eq d g hm hħ hs hV_lt (hV.differentiableAt two_ne_zero), kodmA0Symm_apply]
  push_cast; ring

/-- Truncated symmetric-coordinate zeroth-order Bloch kernel matching
$C_0(\mathbf{R} + \frac{1}{2}\mathbf{s}, \mathbf{R} - \frac{1}{2}\mathbf{s}; \beta) / \beta$
up to $O(\|\mathbf{s}\|^3)$ around $\mathbf{R}$. -/
def symmBloch0Kernel (d : ℕ) (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) (β : ℂ) : ℂ :=
  (g : ℂ) * freeBlochFactor d m ħ β s * Complex.exp (-β * (V R : ℂ)) * (β⁻¹ -
    (((1 / 2 : ℝ) * ⟪∇ V R, s⟫_ℝ + (1 / 8 : ℝ) * directionalHessian V R s : ℝ) : ℂ) +
    (β / 8) * (⟪∇ V R, s⟫_ℝ : ℂ) ^ 2)

theorem symmBloch0Kernel_def (d : ℕ) (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    symmBloch0Kernel d g m ħ V = fun R s β ↦ (g : ℂ) * freeBlochFactor d m ħ β s *
      Complex.exp (-β * (V R : ℂ)) * (β⁻¹ - (((1 / 2 : ℝ) * ⟪∇ V R, s⟫_ℝ +
        (1 / 8 : ℝ) * directionalHessian V R s : ℝ) : ℂ) +
      (β / 8) * (⟪∇ V R, s⟫_ℝ : ℂ) ^ 2) := by rfl

@[simp, grind =] theorem symmBloch0Kernel_apply (d : ℕ) (g m ħ : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (R s : EuclideanSpace ℝ (Fin d)) (β : ℂ) :
    symmBloch0Kernel d g m ħ V R s β = (g : ℂ) * freeBlochFactor d m ħ β s *
      Complex.exp (-β * (V R : ℂ)) * (β⁻¹ - (((1 / 2 : ℝ) * ⟪∇ V R, s⟫_ℝ +
        (1 / 8 : ℝ) * directionalHessian V R s : ℝ) : ℂ) +
      (β / 8) * (⟪∇ V R, s⟫_ℝ : ℂ) ^ 2) := by rfl

private lemma hasCausalInvLaplace_symmBloch0Kernel (d : ℕ) (g : ℝ) {m ħ : ℝ}
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (R : EuclideanSpace ℝ (Fin d))
    {s : EuclideanSpace ℝ (Fin d)} (hm : 0 < m) (hħ : 0 < ħ) (hs : s ≠ 0) :
    HasCausalInvLaplace (V R) (fun β ↦ symmBloch0Kernel d g m ħ V R s β)
      (fun μ ↦ symmXa d g m ħ μ V R s + symmXb d g m ħ μ V R s + symmXc d g m ħ μ V R s) := by
  let c₁ : ℝ := -g * ((1 / 2 : ℝ) * ⟪∇ V R, s⟫_ℝ + (1 / 8 : ℝ) * directionalHessian V R s)
  have hsum := (HasCausalInvLaplace.congr_re_pos (F₁ := fun β ↦ symmBloch0Kernel d g m ħ V R s β)
    fun β _ ↦ by
      rw [symmBloch0Kernel_apply, show β ^ (-((1 : ℝ) : ℂ)) = β⁻¹ by simp [Complex.cpow_neg_one],
        show β ^ (-((0 : ℝ) : ℂ)) = 1 by simp, show β ^ (-((-1 : ℝ) : ℂ)) = β by simp]
      dsimp only [c₁]; push_cast; ring).mpr
    (((hasCausalInvLaplace_freeBlochMode d g 1 V (R := R) hm hħ hs).add
      (hasCausalInvLaplace_freeBlochMode d c₁ 0 V (R := R) hm hħ hs)).add
      (hasCausalInvLaplace_freeBlochMode d ((g / 8) * ⟪∇ V R, s⟫_ℝ ^ 2) (-1) V hm hħ hs))
  convert hsum using 1; ext μ
  simp only [symmXa_apply, symmXb_apply, symmXc_apply, c₁]; push_cast; ring

/-- Causal inverse Laplace evaluation of `symmBloch0Kernel`, recovering
`symmXa + symmXb + symmXc`. -/
theorem causalInvLaplace_symmBloch0Kernel (d : ℕ) (g : ℝ) {m ħ μ : ℝ}
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (R : EuclideanSpace ℝ (Fin d))
    {s : EuclideanSpace ℝ (Fin d)} (hm : 0 < m) (hħ : 0 < ħ) (hs : s ≠ 0) :
    causalInvLaplace (V R) (fun β ↦ symmBloch0Kernel d g m ħ V R s β) μ =
      symmXa d g m ħ μ V R s + symmXb d g m ħ μ V R s + symmXc d g m ħ μ V R s :=
  (hasCausalInvLaplace_symmBloch0Kernel d g V R hm hħ hs).causalInvLaplace_apply μ

/-- Inside the classically allowed region ($V(\mathbf{R}) < \mu$) for $V \in C^2$, the causal
inverse Laplace transform of `symmBloch0Kernel` equals `kodmA0Symm`. -/
theorem causalInvLaplace_symmBloch0Kernel_eq_kodmA0Symm (d : ℕ) (g : ℝ) {m ħ μ : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {R s : EuclideanSpace ℝ (Fin d)} (hm : 0 < m)
    (hħ : 0 < ħ) (hs : s ≠ 0) (hV_lt : V R < μ) (hV : ContDiffAt ℝ 2 V R) :
    causalInvLaplace (V R) (fun β ↦ symmBloch0Kernel d g m ħ V R s β) μ =
      (kodmA0Symm d g m ħ μ V R s : ℂ) := by
  rw [causalInvLaplace_symmBloch0Kernel d g V R hm hħ hs,
    symmXa_add_symmXb_add_symmXc_eq_kodmA0Symm d g hm hħ hs hV_lt hV]

/-- Third-order asymptotic equivalence between the non-symmetric zeroth-order Bloch kernel
$C_0(\mathbf{R} + \frac{1}{2}\mathbf{s}, \mathbf{R} - \frac{1}{2}\mathbf{s}; \beta) / \beta$
and its symmetric expansion `symmBloch0Kernel` as $\mathbf{s} \to 0$. -/
theorem isBigO_blochC0NonSymm_div_sub_symmBloch0Kernel {d : ℕ} (g : ℝ) {m ħ : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {R : EuclideanSpace ℝ (Fin d)} {β : ℂ}
    (hV : ContDiffAt ℝ 3 V R) (hm : 0 < m) (hħ : 0 < ħ) (hβ : 0 < β.re) :
    (fun s ↦ blochC0NonSymm g m ħ V (leftEndpoint R s) (rightEndpoint R s) β / β -
        symmBloch0Kernel d g m ħ V R s β) =O[𝓝 0] (fun s ↦ ‖s‖ ^ 3) := by
  have hβ0 : β ≠ 0 := by contrapose! hβ; simp [hβ]
  have hF : (fun s ↦ (g : ℂ) * β⁻¹ * freeBlochFactor d m ħ β s) =O[𝓝 0] (fun _ ↦ (1 : ℝ)) :=
    (freeBlochFactor_isBigO_one d hm hħ hβ).const_mul_left ((g : ℂ) * β⁻¹)
  refine (hF.mul (isBigO_cexp_neg_mul_leftEndpoint_sub hV β)).congr'
    (Eventually.of_forall fun s ↦ ?_) (Eventually.of_forall fun _ ↦ by ring)
  dsimp only
  rw [blochC0NonSymm_eq_freeBlochFactor g V (leftEndpoint R s) (rightEndpoint R s) hm hħ hβ,
    symmRel_leftEndpoint_rightEndpoint, symmBloch0Kernel_apply]; field_simp [hβ0]

/-! ### 3. $A_1$ Change of Variables and Mass-Exponent Disproof -/

/-- Zeroth-order contribution $Y_a(\mathbf{R}, \mathbf{s})$ in the symmetrization of $A_1$. -/
def symmYa (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((-g * m ^ ((d : ℝ) / 2 - 1) * ħ ^ ((2 : ℝ) - d) / (2 * (2 * π) ^ ((d : ℝ) / 2)) : ℝ) : ℂ) *
    fderiv ℝ (fun s' ↦ shiftedBesselInvLaplace d (-1) m ħ μ V R s') s (∇ V R)

theorem symmYa_def (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    symmYa d g m ħ μ V = fun R s ↦ ((-g * m ^ ((d : ℝ) / 2 - 1) * ħ ^ ((2 : ℝ) - d) /
      (2 * (2 * π) ^ ((d : ℝ) / 2)) : ℝ) : ℂ) *
        fderiv ℝ (fun s' ↦ shiftedBesselInvLaplace d (-1) m ħ μ V R s') s (∇ V R) := by rfl

@[simp, grind =] theorem symmYa_apply (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) : symmYa d g m ħ μ V R s =
      ((-g * m ^ ((d : ℝ) / 2 - 1) * ħ ^ ((2 : ℝ) - d) / (2 * (2 * π) ^ ((d : ℝ) / 2)) : ℝ) : ℂ) *
        fderiv ℝ (fun s' ↦ shiftedBesselInvLaplace d (-1) m ħ μ V R s') s (∇ V R) := by rfl

/-- First-order contribution $Y_b(\mathbf{R}, \mathbf{s})$ in the symmetrization of $A_1$. -/
def symmYb (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (((g * m ^ ((d : ℝ) / 2 - 1) * ħ ^ ((2 : ℝ) - d) / (4 * (2 * π) ^ ((d : ℝ) / 2))) *
      ⟪∇ V R, s⟫_ℝ : ℝ) : ℂ) *
    fderiv ℝ (fun s' ↦ shiftedBesselInvLaplace d (-2) m ħ μ V R s') s (∇ V R)

theorem symmYb_def (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    symmYb d g m ħ μ V = fun R s ↦ (((g * m ^ ((d : ℝ) / 2 - 1) * ħ ^ ((2 : ℝ) - d) /
      (4 * (2 * π) ^ ((d : ℝ) / 2))) * ⟪∇ V R, s⟫_ℝ : ℝ) : ℂ) *
        fderiv ℝ (fun s' ↦ shiftedBesselInvLaplace d (-2) m ħ μ V R s') s (∇ V R) := by rfl

@[simp, grind =] theorem symmYb_apply (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) : symmYb d g m ħ μ V R s =
      (((g * m ^ ((d : ℝ) / 2 - 1) * ħ ^ ((2 : ℝ) - d) / (4 * (2 * π) ^ ((d : ℝ) / 2))) *
        ⟪∇ V R, s⟫_ℝ : ℝ) : ℂ) *
          fderiv ℝ (fun s' ↦ shiftedBesselInvLaplace d (-2) m ħ μ V R s') s (∇ V R) := by rfl

/-- Gradient-shift contribution $Y_c(\mathbf{R}, \mathbf{s})$ in the symmetrization of $A_1$, with
mass exponent $m^{d / 2 - 1}$. -/
def symmYc (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((-g * m ^ ((d : ℝ) / 2 - 1) * ħ ^ ((2 : ℝ) - d) / (4 * (2 * π) ^ ((d : ℝ) / 2)) : ℝ) : ℂ) *
    fderiv ℝ (fun s' ↦ shiftedBesselInvLaplace d (-1) m ħ μ V R s') s
      (∇ (fun R' ↦ ⟪∇ V R', s⟫_ℝ) R)

theorem symmYc_def (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    symmYc d g m ħ μ V = fun R s ↦ ((-g * m ^ ((d : ℝ) / 2 - 1) * ħ ^ ((2 : ℝ) - d) /
      (4 * (2 * π) ^ ((d : ℝ) / 2)) : ℝ) : ℂ) * fderiv ℝ (fun s' ↦
        shiftedBesselInvLaplace d (-1) m ħ μ V R s') s (∇ (fun R' ↦ ⟪∇ V R', s⟫_ℝ) R) := by rfl

@[simp, grind =] theorem symmYc_apply (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) : symmYc d g m ħ μ V R s = ((-g * m ^ ((d : ℝ) / 2 - 1) *
      ħ ^ ((2 : ℝ) - d) / (4 * (2 * π) ^ ((d : ℝ) / 2)) : ℝ) : ℂ) * fderiv ℝ (fun s' ↦
        shiftedBesselInvLaplace d (-1) m ħ μ V R s') s (∇ (fun R' ↦ ⟪∇ V R', s⟫_ℝ) R) := by rfl

/-- Closed-form evaluation of `symmYa` in the classically allowed region for differentiable
$V$. -/
theorem symmYa_eq (d : ℕ) (g : ℝ) {m ħ μ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {R s : EuclideanSpace ℝ (Fin d)} (hm : 0 < m) (hħ : 0 < ħ) (hs : s ≠ 0) (hV_lt : V R < μ)
    (hV : DifferentiableAt ℝ V R) :
    symmYa d g m ħ μ V R s =
      (((-besselPrefactor d 3 2 4 ((d : ℝ) / 2 - 1) g (fermiWavenumber m ħ μ V R) ‖s‖ *
          ⟪∇ (fermiWavenumberSq m ħ μ V) R, ‖s‖⁻¹ • s⟫_ℝ : ℝ)) : ℂ) := by
  rw [symmYa_apply, fderiv_shiftedBesselInvLaplace d (-1) hm hħ hs hV_lt, ← Complex.ofReal_mul]
  congr 1
  have hkF : 0 < fermiWavenumber m ħ μ V R := fermiWavenumber_pos hm hħ hV_lt
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs
  rw [mass_planck_prefactor_sub_one_eq d (-g) 2 hm hħ,
    shifted_rpow_eq d 2 (by norm_num) hm hħ hkF hs_pos, show (d : ℝ) / 2 + -1 = (d : ℝ) / 2 - 1
      by ring, real_inner_smul_right, inner_grad_fermiWavenumberSq_unit hV s,
    besselPrefactor_zpow_eq 3 3 rfl 2 hkF]; field_simp; ring

/-- Closed-form evaluation of `symmYb` in the classically allowed region for differentiable
$V$. -/
theorem symmYb_eq (d : ℕ) (g : ℝ) {m ħ μ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {R s : EuclideanSpace ℝ (Fin d)} (hm : 0 < m) (hħ : 0 < ħ) (hs : s ≠ 0) (hV_lt : V R < μ)
    (hV : DifferentiableAt ℝ V R) :
    symmYb d g m ħ μ V R s =
      (((-besselPrefactor d 6 4 16 ((d : ℝ) / 2 - 2) g (fermiWavenumber m ħ μ V R) ‖s‖ *
          ⟪∇ (fermiWavenumberSq m ħ μ V) R, ‖s‖⁻¹ • s⟫_ℝ ^ 2 : ℝ)) : ℂ) := by
  rw [symmYb_apply, fderiv_shiftedBesselInvLaplace d (-2) hm hħ hs hV_lt, ← Complex.ofReal_mul]
  congr 1
  have hkF : 0 < fermiWavenumber m ħ μ V R := fermiWavenumber_pos hm hħ hV_lt
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs
  rw [mass_planck_prefactor_sub_one_eq d g 4 hm hħ,
    shifted_rpow_eq d 3 (by norm_num) hm hħ hkF hs_pos, show (d : ℝ) / 2 + -2 = (d : ℝ) / 2 - 2
      by ring, real_inner_smul_right, inner_grad_fermiWavenumberSq_unit hV s,
    besselPrefactor_zpow_eq 6 6 rfl 4 hkF]; field_simp; ring

/-- Closed-form evaluation of `symmYc` inside the classically allowed region for $V \in C^2$. -/
theorem symmYc_eq (d : ℕ) (g : ℝ) {m ħ μ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {R s : EuclideanSpace ℝ (Fin d)} (hm : 0 < m) (hħ : 0 < ħ) (hs : s ≠ 0) (hV_lt : V R < μ)
    (hV : ContDiffAt ℝ 2 V R) :
    symmYc d g m ħ μ V R s =
      (((-besselPrefactor d 4 3 8 ((d : ℝ) / 2 - 1) g (fermiWavenumber m ħ μ V R) ‖s‖ *
          ⟪∇ (fun R' ↦ ⟪∇ (fermiWavenumberSq m ħ μ V) R', ‖s‖⁻¹ • s⟫_ℝ) R,
            ‖s‖⁻¹ • s⟫_ℝ : ℝ)) : ℂ) := by
  rw [symmYc_apply, fderiv_shiftedBesselInvLaplace d (-1) hm hħ hs hV_lt, ← Complex.ofReal_mul]
  congr 1
  have hkF : 0 < fermiWavenumber m ħ μ V R := fermiWavenumber_pos hm hħ hV_lt
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs
  rw [mass_planck_prefactor_sub_one_eq d (-g) 4 hm hħ,
    shifted_rpow_eq d 2 (by norm_num) hm hħ hkF hs_pos,
    show (d : ℝ) / 2 + -1 = (d : ℝ) / 2 - 1 by ring, real_inner_smul_right,
    inner_gradient_inner_gradient_const_eq_directionalHessian hV s,
    inner_grad_inner_grad_fermiWavenumberSq_unit hV s, besselPrefactor_zpow_eq 4 4 rfl 3 hkF]
  field_simp; ring

/-- Summing $Y_a + Y_b + Y_c$ in symmetric coordinates yields `kodmA1Symm`. -/
theorem symmYa_add_symmYb_add_symmYc_eq_kodmA1Symm (d : ℕ) (g : ℝ) {m ħ μ : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {R s : EuclideanSpace ℝ (Fin d)} (hm : 0 < m)
    (hħ : 0 < ħ) (hs : s ≠ 0) (hV_lt : V R < μ) (hV : ContDiffAt ℝ 2 V R) :
    symmYa d g m ħ μ V R s + symmYb d g m ħ μ V R s + symmYc d g m ħ μ V R s =
      (kodmA1Symm d g m ħ μ V R s : ℂ) := by
  have hVd : DifferentiableAt ℝ V R := hV.differentiableAt two_ne_zero
  rw [symmYa_eq d g hm hħ hs hV_lt hVd, symmYb_eq d g hm hħ hs hV_lt hVd,
    symmYc_eq d g hm hħ hs hV_lt hV, kodmA1Symm_apply]; push_cast; ring

/-- Truncated symmetric-coordinate first-order Bloch kernel matching
$C_1(\mathbf{R} + \frac{1}{2}\mathbf{s}, \mathbf{R} - \frac{1}{2}\mathbf{s}; \beta) / \beta$
up to $O(\|\mathbf{s}\|^3)$ around $\mathbf{R}$. -/
def symmBloch1Kernel (d : ℕ) (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) (β : ℂ) : ℂ :=
  (g : ℂ) * freeBlochFactor d m ħ β s * Complex.exp (-β * (V R : ℂ)) *
    ((1 / 2 : ℂ) * (⟪∇ V R, s⟫_ℝ : ℂ) + (1 / 4 : ℂ) * (directionalHessian V R s : ℂ) -
      (β / 4) * (⟪∇ V R, s⟫_ℝ : ℂ) ^ 2)

theorem symmBloch1Kernel_def (d : ℕ) (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    symmBloch1Kernel d g m ħ V = fun R s β ↦ (g : ℂ) * freeBlochFactor d m ħ β s *
      Complex.exp (-β * (V R : ℂ)) * ((1 / 2 : ℂ) * (⟪∇ V R, s⟫_ℝ : ℂ) + (1 / 4 : ℂ) *
        (directionalHessian V R s : ℂ) - (β / 4) * (⟪∇ V R, s⟫_ℝ : ℂ) ^ 2) := by rfl

@[simp, grind =] theorem symmBloch1Kernel_apply (d : ℕ) (g m ħ : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (R s : EuclideanSpace ℝ (Fin d)) (β : ℂ) :
    symmBloch1Kernel d g m ħ V R s β = (g : ℂ) * freeBlochFactor d m ħ β s *
      Complex.exp (-β * (V R : ℂ)) * ((1 / 2 : ℂ) * (⟪∇ V R, s⟫_ℝ : ℂ) + (1 / 4 : ℂ) *
        (directionalHessian V R s : ℂ) - (β / 4) * (⟪∇ V R, s⟫_ℝ : ℂ) ^ 2) := by rfl

/-- Distributional causal inverse Laplace relation for `symmBloch1Kernel`, recovering `kodmA1Symm`
for $\mu > V(\mathbf{R})$ and $0$ for $\mu \le V(\mathbf{R})$ when $V \in C^2$ at $\mathbf{R}$. -/
theorem hasCausalInvLaplace_symmBloch1Kernel (d : ℕ) (g : ℝ) {m ħ : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {R s : EuclideanSpace ℝ (Fin d)} (hm : 0 < m)
    (hħ : 0 < ħ) (hs : s ≠ 0) (hV : ContDiffAt ℝ 2 V R) :
    HasCausalInvLaplace (V R) (fun β ↦ symmBloch1Kernel d g m ħ V R s β)
      (fun μ ↦ if V R < μ then (kodmA1Symm d g m ħ μ V R s : ℂ) else 0) := by
  let c₁ : ℝ := g * ((1 / 2 : ℝ) * ⟪∇ V R, s⟫_ℝ + (1 / 4 : ℝ) * directionalHessian V R s)
  have h1 := hasCausalInvLaplace_freeBlochMode d c₁ 0 V (R := R) hm hħ hs
  have h2 := hasCausalInvLaplace_freeBlochMode d (-(g / 4) * ⟪∇ V R, s⟫_ℝ ^ 2) (-1) V
    (R := R) hm hħ hs
  have hsum := (HasCausalInvLaplace.congr_re_pos (F₁ := fun β ↦ symmBloch1Kernel d g m ħ V R s β)
    fun β _ ↦ by
      rw [symmBloch1Kernel_apply, show β ^ (-((0 : ℝ) : ℂ)) = 1 by simp,
        show β ^ (-((-1 : ℝ) : ℂ)) = β by simp]; dsimp only [c₁]; push_cast; ring).mpr (h1.add h2)
  convert hsum using 1; ext μ; by_cases hV_lt : V R < μ
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hV_lt).elim,
      shiftedBesselInvLaplace_eq_besselJ d 0 hm hħ hs hV_lt,
      shiftedBesselInvLaplace_eq_besselJ d (-1) hm hħ hs hV_lt, kodmA1Symm_apply]
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_add]; congr 1
    have hkF := fermiWavenumber_pos hm hħ hV_lt
    rw [shifted_rpow_eq d 1 (by norm_num) hm hħ hkF (norm_pos_iff.mpr hs),
      shifted_rpow_eq d 2 (by norm_num) hm hħ hkF (norm_pos_iff.mpr hs),
      show (d : ℝ) / 2 + 0 - 1 = (d : ℝ) / 2 - 1 by ring,
      show (d : ℝ) / 2 + -1 - 1 = (d : ℝ) / 2 - 2 by ring,
      inner_grad_fermiWavenumberSq_unit (hV.differentiableAt two_ne_zero) s,
      inner_grad_inner_grad_fermiWavenumberSq_unit hV s, besselPrefactor_zpow_eq 3 3 rfl 2 hkF,
      besselPrefactor_zpow_eq 6 6 rfl 4 hkF, besselPrefactor_zpow_eq 4 4 rfl 3 hkF]
    dsimp only [c₁]; field_simp; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ (hV_lt h).elim,
      shiftedBesselInvLaplace_of_le d 0 m ħ V R s (not_lt.mp hV_lt),
      shiftedBesselInvLaplace_of_le d (-1) m ħ V R s (not_lt.mp hV_lt),
      mul_zero, mul_zero, add_zero]

/-- Inside the classically allowed region ($V(\mathbf{R}) < \mu$) for $V \in C^2$, the causal
inverse Laplace transform of `symmBloch1Kernel` equals `kodmA1Symm`. -/
theorem causalInvLaplace_symmBloch1Kernel_eq_kodmA1Symm (d : ℕ) (g : ℝ) {m ħ μ : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {R s : EuclideanSpace ℝ (Fin d)} (hm : 0 < m)
    (hħ : 0 < ħ) (hs : s ≠ 0) (hV_lt : V R < μ) (hV : ContDiffAt ℝ 2 V R) :
    causalInvLaplace (V R) (fun β ↦ symmBloch1Kernel d g m ħ V R s β) μ =
      (kodmA1Symm d g m ħ μ V R s : ℂ) := by
  rw [(hasCausalInvLaplace_symmBloch1Kernel d g hm hħ hs hV).causalInvLaplace_apply μ,
    ite_eq_left_iff.mpr fun h ↦ (h hV_lt).elim]

/-- Causal inverse Laplace evaluation of `symmBloch1Kernel`, recovering
`symmYa + symmYb + symmYc` inside the classically allowed region for $V \in C^2$. -/
theorem causalInvLaplace_symmBloch1Kernel (d : ℕ) (g : ℝ) {m ħ μ : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {R s : EuclideanSpace ℝ (Fin d)} (hm : 0 < m)
    (hħ : 0 < ħ) (hs : s ≠ 0) (hV_lt : V R < μ) (hV : ContDiffAt ℝ 2 V R) :
    causalInvLaplace (V R) (fun β ↦ symmBloch1Kernel d g m ħ V R s β) μ =
      symmYa d g m ħ μ V R s + symmYb d g m ħ μ V R s + symmYc d g m ħ μ V R s := by
  rw [causalInvLaplace_symmBloch1Kernel_eq_kodmA1Symm d g hm hħ hs hV_lt hV,
    symmYa_add_symmYb_add_symmYc_eq_kodmA1Symm d g hm hħ hs hV_lt hV]

private lemma blochC1NonSymm_sub_symmBloch1Kernel_eq {d : ℕ} (g : ℝ) {m ħ : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {R s : EuclideanSpace ℝ (Fin d)} {β : ℂ}
    (hV : ContDiffAt ℝ 2 V R) (hm : 0 < m) (hħ : 0 < ħ) (hβ : 0 < β.re) :
    blochC1NonSymm g m ħ V (leftEndpoint R s) (rightEndpoint R s) β / β -
        symmBloch1Kernel d g m ħ V R s β =
      (g : ℂ) * freeBlochFactor d m ħ β s *
        ((1 / 2 : ℂ) * Complex.exp (-β * (V (leftEndpoint R s) : ℂ)) *
            (⟪∇ V (leftEndpoint R s) -
                (∇ V R + (1 / 2 : ℝ) • ∇ (fun R' ↦ ⟪∇ V R', s⟫_ℝ) R), s⟫_ℝ : ℂ) +
          (Complex.exp (-β * (V (leftEndpoint R s) : ℂ)) - Complex.exp (-β * (V R : ℂ)) *
              (1 - β * (((1 / 2 : ℝ) * ⟪∇ V R, s⟫_ℝ : ℝ) : ℂ))) *
            (((1 / 2 : ℝ) * ⟪∇ V R, s⟫_ℝ + (1 / 4 : ℝ) * directionalHessian V R s : ℝ) : ℂ) -
          Complex.exp (-β * (V R : ℂ)) * β * (((1 / 2 : ℝ) * ⟪∇ V R, s⟫_ℝ : ℝ) : ℂ) *
            (((1 / 4 : ℝ) * directionalHessian V R s : ℝ) : ℂ)) := by
  have hβ0 : β ≠ 0 := by contrapose! hβ; simp [hβ]
  rw [blochC1NonSymm_eq_freeBlochFactor g V (leftEndpoint R s) (rightEndpoint R s) hm hħ hβ,
    symmRel_leftEndpoint_rightEndpoint, symmBloch1Kernel_apply,
    show ⟪∇ V (leftEndpoint R s), s⟫_ℝ = ⟪∇ V R, s⟫_ℝ + (1 / 2 : ℝ) * directionalHessian V R s +
        ⟪∇ V (leftEndpoint R s) - (∇ V R + (1 / 2 : ℝ) • ∇ (fun R' ↦ ⟪∇ V R', s⟫_ℝ) R), s⟫_ℝ by
      rw [inner_sub_left, inner_add_left, real_inner_smul_left,
        inner_gradient_inner_gradient_const_eq_directionalHessian hV s]; ring]
  push_cast; field_simp [hβ0]; ring

/-- Second-order Peano asymptotic equivalence between the non-symmetric first-order Bloch kernel
$C_1(\mathbf{R} + \frac{1}{2}\mathbf{s}, \mathbf{R} - \frac{1}{2}\mathbf{s}; \beta) / \beta$
and `symmBloch1Kernel` for $V \in C^2$ at $\mathbf{R}$ as $\mathbf{s} \to 0$. -/
theorem isLittleO_blochC1NonSymm_div_sub_symmBloch1Kernel {d : ℕ} (g : ℝ) {m ħ : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {R : EuclideanSpace ℝ (Fin d)} {β : ℂ}
    (hV : ContDiffAt ℝ 2 V R) (hm : 0 < m) (hħ : 0 < ħ) (hβ : 0 < β.re) :
    (fun s ↦ blochC1NonSymm g m ħ V (leftEndpoint R s) (rightEndpoint R s) β / β -
        symmBloch1Kernel d g m ħ V R s β) =o[𝓝 0] (fun s ↦ ‖s‖ ^ 2) := by
  let E : EuclideanSpace ℝ (Fin d) → ℂ := fun s ↦ Complex.exp (-β * (V (leftEndpoint R s) : ℂ))
  let E₀ : ℂ := Complex.exp (-β * (V R : ℂ))
  let A : EuclideanSpace ℝ (Fin d) → ℝ := fun s ↦ (1 / 2 : ℝ) * ⟪∇ V R, s⟫_ℝ
  let B : EuclideanSpace ℝ (Fin d) → ℝ := fun s ↦ (1 / 4 : ℝ) * directionalHessian V R s
  have hgradRem : (fun s ↦ ⟪∇ V (leftEndpoint R s) -
      (∇ V R + (1 / 2 : ℝ) • ∇ (fun R' ↦ ⟪∇ V R', s⟫_ℝ) R), s⟫_ℝ) =o[𝓝 0] fun s ↦ ‖s‖ ^ 2 := by
    simpa only [sq] using inner_self_isLittleO (isLittleO_gradient_leftEndpoint_sub hV)
  have hEd := hasFDerivAt_cexp_neg_mul_leftEndpoint (hV.differentiableAt two_ne_zero) β
  have hexpRem : (fun s ↦ E s - E₀ * (1 - β * (A s : ℂ))) =o[𝓝 0] fun s ↦ ‖s‖ :=
    ((hasFDerivAt_iff_isLittleO_nhds_zero.mp hEd).norm_right).congr'
      (Eventually.of_forall fun s ↦ by
        dsimp only [E, E₀, A]; rw [zero_add, leftEndpoint_zero_right]; simp [smul_eq_mul]; ring)
      (Eventually.of_forall fun _ ↦ rfl)
  have hA : A =O[𝓝 0] fun s ↦ ‖s‖ := (((1 / 2 : ℝ) • innerSL ℝ (∇ V R)).isBigO_id _).norm_right
  have hB : B =O[𝓝 0] fun s ↦ ‖s‖ ^ 2 := (directionalHessian_self_isBigO V R).const_mul_left _
  have hAB : (fun s ↦ (A s : ℂ) * (B s : ℂ)) =o[𝓝 0] fun s ↦ ‖s‖ ^ 2 := by
    simpa only [one_mul] using ((Complex.isBigO_ofReal_left.mpr hA).trans_isLittleO
      ((Asymptotics.isLittleO_one_iff ℝ).mpr tendsto_norm_zero)).mul_isBigO
      (Complex.isBigO_ofReal_left.mpr hB)
  have h1 :=
    ((continuousAt_isBigO_one hEd.continuousAt).const_mul_left (1 / 2 : ℂ)).mul_isLittleO
      (Complex.isLittleO_ofReal_left.mpr hgradRem)
  have h2 := hexpRem.mul_isBigO
    (Complex.isBigO_ofReal_left.mpr (hA.add (hB.trans (isBigO_pow_norm_nhds_zero 2))))
  have h3 := hAB.const_mul_left (E₀ * β)
  simp only [one_mul] at h1; simp only [← sq] at h2; simp only [← mul_assoc] at h3
  refine (((freeBlochFactor_isBigO_one d hm hħ hβ).const_mul_left (g : ℂ)).mul_isLittleO
    ((h1.add h2).sub h3)).congr' (Eventually.of_forall fun s ↦ ?_)
    (Eventually.of_forall fun _ ↦ one_mul _)
  dsimp only [E, E₀, A, B]; exact (blochC1NonSymm_sub_symmBloch1Kernel_eq g hV hm hħ hβ).symm

/-- Third-order asymptotic equivalence between the non-symmetric first-order Bloch kernel
$C_1(\mathbf{R} + \frac{1}{2}\mathbf{s}, \mathbf{R} - \frac{1}{2}\mathbf{s}; \beta) / \beta$
and `symmBloch1Kernel` for $V \in C^3$ at $\mathbf{R}$ as $\mathbf{s} \to 0$. -/
theorem isBigO_blochC1NonSymm_div_sub_symmBloch1Kernel {d : ℕ} (g : ℝ) {m ħ : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {R : EuclideanSpace ℝ (Fin d)} {β : ℂ}
    (hV : ContDiffAt ℝ 3 V R) (hm : 0 < m) (hħ : 0 < ħ) (hβ : 0 < β.re) :
    (fun s ↦ blochC1NonSymm g m ħ V (leftEndpoint R s) (rightEndpoint R s) β / β -
        symmBloch1Kernel d g m ħ V R s β) =O[𝓝 0] (fun s ↦ ‖s‖ ^ 3) := by
  have hV2 : ContDiffAt ℝ 2 V R := hV.of_le (by norm_num)
  let E : EuclideanSpace ℝ (Fin d) → ℂ := fun s ↦ Complex.exp (-β * (V (leftEndpoint R s) : ℂ))
  let E₀ : ℂ := Complex.exp (-β * (V R : ℂ))
  let A : EuclideanSpace ℝ (Fin d) → ℝ := fun s ↦ (1 / 2 : ℝ) * ⟪∇ V R, s⟫_ℝ
  let B : EuclideanSpace ℝ (Fin d) → ℝ := fun s ↦ (1 / 4 : ℝ) * directionalHessian V R s
  have hgradRem : (fun s ↦ ⟪∇ V (leftEndpoint R s) -
      (∇ V R + (1 / 2 : ℝ) • ∇ (fun R' ↦ ⟪∇ V R', s⟫_ℝ) R), s⟫_ℝ) =O[𝓝 0] fun s ↦ ‖s‖ ^ 3 := by
    simpa only [pow_succ] using inner_self_isBigO (isBigO_gradient_leftEndpoint_sub hV)
  have hA : A =O[𝓝 0] fun s ↦ ‖s‖ := (((1 / 2 : ℝ) • innerSL ℝ (∇ V R)).isBigO_id _).norm_right
  have hB : B =O[𝓝 0] fun s ↦ ‖s‖ ^ 2 := (directionalHessian_self_isBigO V R).const_mul_left _
  have hexpRem : (fun s ↦ E s - E₀ * (1 - β * (A s : ℂ))) =O[𝓝 0] fun s ↦ ‖s‖ ^ 2 :=
    (((isBigO_cexp_neg_mul_leftEndpoint_sub hV β).trans
        (isBigO_pow_ge_nhds_zero (by norm_num : 2 ≤ 3))).add
      ((((Complex.isBigO_ofReal_left.mpr hB).const_mul_left (-(β / 2))).add
        (((Complex.isBigO_ofReal_left.mpr hA).pow 2).const_mul_left (β ^ 2 / 2))).const_mul_left
        E₀)).congr' (Eventually.of_forall fun s ↦ by dsimp only [E, E₀, A, B]; push_cast; ring)
      (Eventually.of_forall fun _ ↦ rfl)
  have hE_O := continuousAt_isBigO_one
    (hasFDerivAt_cexp_neg_mul_leftEndpoint (hV2.differentiableAt two_ne_zero) β).continuousAt
  have h1 := (hE_O.const_mul_left (1 / 2 : ℂ)).mul (Complex.isBigO_ofReal_left.mpr hgradRem)
  have h2 := hexpRem.mul
    (Complex.isBigO_ofReal_left.mpr (hA.add (hB.trans (isBigO_pow_norm_nhds_zero 2))))
  have h3 := ((Complex.isBigO_ofReal_left.mpr hA).mul
    (Complex.isBigO_ofReal_left.mpr hB)).const_mul_left (E₀ * β)
  simp only [one_mul] at h1
  simp only [show ∀ x : ℝ, x ^ 2 * x = x ^ 3 from fun _ ↦ by ring] at h2
  simp only [← mul_assoc, show ∀ x : ℝ, x * x ^ 2 = x ^ 3 from fun _ ↦ by ring] at h3
  refine (((freeBlochFactor_isBigO_one d hm hħ hβ).const_mul_left (g : ℂ)).mul
    ((h1.add h2).sub h3)).congr' (Eventually.of_forall fun s ↦ ?_)
    (Eventually.of_forall fun _ ↦ one_mul _)
  dsimp only [E, E₀, A, B]; exact (blochC1NonSymm_sub_symmBloch1Kernel_eq g hV2 hm hħ hβ).symm

/-- The unedited $Y_c$ expression with mass factor $m^{d / 2}$ in place of $m^{d / 2 - 1}$. -/
def symmYcPrinted (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((-g * m ^ ((d : ℝ) / 2) * ħ ^ ((2 : ℝ) - d) / (4 * (2 * π) ^ ((d : ℝ) / 2)) : ℝ) : ℂ) *
    fderiv ℝ (fun s' ↦ shiftedBesselInvLaplace d (-1) m ħ μ V R s') s
      (∇ (fun R' ↦ ⟪∇ V R', s⟫_ℝ) R)

theorem symmYcPrinted_def (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    symmYcPrinted d g m ħ μ V = fun R s ↦ ((-g * m ^ ((d : ℝ) / 2) * ħ ^ ((2 : ℝ) - d) /
      (4 * (2 * π) ^ ((d : ℝ) / 2)) : ℝ) : ℂ) * fderiv ℝ (fun s' ↦
        shiftedBesselInvLaplace d (-1) m ħ μ V R s') s (∇ (fun R' ↦ ⟪∇ V R', s⟫_ℝ) R) := by rfl

@[simp, grind =] theorem symmYcPrinted_apply (d : ℕ) (g m ħ μ : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (R s : EuclideanSpace ℝ (Fin d)) :
    symmYcPrinted d g m ħ μ V R s = ((-g * m ^ ((d : ℝ) / 2) * ħ ^ ((2 : ℝ) - d) /
      (4 * (2 * π) ^ ((d : ℝ) / 2)) : ℝ) : ℂ) * fderiv ℝ (fun s' ↦
        shiftedBesselInvLaplace d (-1) m ħ μ V R s') s (∇ (fun R' ↦ ⟪∇ V R', s⟫_ℝ) R) := by rfl

/-- For $m > 0$, `symmYcPrinted` exceeds `symmYc` by an extra factor of $m$. -/
theorem symmYcPrinted_eq_mul_symmYc (d : ℕ) (g : ℝ) {m : ℝ} (hm : 0 < m) (ħ μ : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (R s : EuclideanSpace ℝ (Fin d)) :
    symmYcPrinted d g m ħ μ V R s = (m : ℂ) * symmYc d g m ħ μ V R s := by
  rw [symmYcPrinted_apply, symmYc_apply, ← mul_assoc]; congr 1
  rw [← Complex.ofReal_mul]; congr 1; rw [Real.rpow_sub_one hm.ne']; field_simp

/-- **Disproof of the $m^{d / 2}$ prefactor in `symmYcPrinted`**: for the smooth 3D harmonic
potential $V(\mathbf{x}) = \frac{1}{4}\|\mathbf{x}\|^2$ with $g = 1$, $m = 2$, $\hbar = 1$,
$\mu = 1$ at $\mathbf{R} = 0$ and $\mathbf{s} = \frac{\pi}{4}\mathbf{e}_0$,
`symmYa + symmYb + symmYcPrinted` strictly disagrees with `kodmA1Symm`. -/
theorem symmYa_add_symmYb_add_symmYcPrinted_ne_kodmA1Symm_harmonic :
    let V : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ (1 / 4 : ℝ) * ‖x‖ ^ 2
    let s : EuclideanSpace ℝ (Fin 3) := (π / 4) • EuclideanSpace.single 0 1
    ContDiff ℝ ∞ V ∧ s ≠ 0 ∧ V 0 < 1 ∧
      symmYa 3 1 2 1 1 V 0 s + symmYb 3 1 2 1 1 V 0 s + symmYcPrinted 3 1 2 1 1 V 0 s ≠
        (kodmA1Symm 3 1 2 1 1 V 0 s : ℂ) := by
  intro V s
  have hV_smooth : ContDiff ℝ ∞ V := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hV2 : ContDiffAt ℝ 2 V 0 := (hV_smooth.of_le (by simp)).contDiffAt
  have hs_norm : ‖s‖ = π / 4 := by simp [s, norm_smul, abs_of_pos Real.pi_pos]
  have hs_ne : s ≠ 0 := norm_pos_iff.mp (by rw [hs_norm]; positivity)
  have hm2 : (0 : ℝ) < 2 := by norm_num
  refine ⟨hV_smooth, hs_ne, by simp [V], fun heq ↦ ?_⟩
  have htrue := symmYa_add_symmYb_add_symmYc_eq_kodmA1Symm 3 1 hm2 (one_pos : (0 : ℝ) < 1) hs_ne
    (by simp [V] : V 0 < 1) hV2
  rw [symmYcPrinted_eq_mul_symmYc 3 1 hm2] at heq; push_cast at heq
  have hYc_eval := (symmYc_eq 3 1 hm2 (one_pos : (0 : ℝ) < 1) hs_ne
    (by simp [V] : V 0 < 1) hV2).symm
  rw [show symmYc 3 1 2 1 1 V 0 s = 0 by linear_combination heq - htrue,
    Complex.ofReal_eq_zero] at hYc_eval
  have hkF0 : fermiWavenumber 2 1 1 V 0 = 2 := by
    rw [fermiWavenumber_apply, fermiWavenumberSq_apply]; simp [V]
  have hdir :
      ⟪∇ (fun R' ↦ ⟪∇ (fermiWavenumberSq 2 1 1 V) R', ‖s‖⁻¹ • s⟫_ℝ) 0, ‖s‖⁻¹ • s⟫_ℝ = -2 := by
    rw [show (fun R' ↦ ⟪∇ (fermiWavenumberSq 2 1 1 V) R', ‖s‖⁻¹ • s⟫_ℝ) =
        innerSL ℝ ((-2 : ℝ) • (‖s‖⁻¹ • s)) from funext fun R' ↦ by
      rw [gradient_fermiWavenumberSq ((hV_smooth.of_le (by simp)).differentiable one_ne_zero R'),
        show V = fun y ↦ (1 / 2 : ℝ) / 2 * ‖y‖ ^ 2 + 0 from
          funext fun y ↦ by dsimp only [V]; ring,
        TauCeti.gradient_mul_norm_sq_add]
      simp [real_inner_smul_left, real_inner_smul_right, real_inner_comm]; ring,
      inner_gradient_left, (innerSL ℝ ((-2 : ℝ) • (‖s‖⁻¹ • s))).fderiv]
    simp; field_simp
  have hbessel : Real.besselJ (((3 : ℕ) : ℝ) / 2 - 1) (2 * (π / 4)) ≠ 0 := by
    rw [show ((3 : ℕ) : ℝ) / 2 - 1 = 1 / 2 by norm_num, show 2 * (π / 4) = π / 2 by ring,
      Real.besselJ_one_half (by positivity), Real.sin_pi_div_two, mul_one]; positivity
  rw [hdir, besselPrefactor_apply, hkF0, hs_norm] at hYc_eval
  exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by positivity) hbessel)) (by norm_num) hYc_eval

/-! ### 4. $A_2$ Change of Variables -/

/-- Inverse-Laplace representation of the symmetrized second-order term
$A_2^{\mathrm{sym}}(\mathbf{R}, \mathbf{s})$ at the center of mass $\mathbf{R}$. -/
def symmA2InvLaplace (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((-(g * m ^ ((d : ℝ) / 2 - 1) / (12 * (2 * π) ^ ((d : ℝ) / 2) * ħ ^ ((d : ℝ) - 2))) *
      Δ V R : ℝ) : ℂ) * shiftedBesselInvLaplace d (-1) m ħ μ V R s +
    (((g * m ^ ((d : ℝ) / 2 - 1) / (24 * (2 * π) ^ ((d : ℝ) / 2) * ħ ^ ((d : ℝ) - 2))) *
      ‖∇ V R‖ ^ 2 : ℝ) : ℂ) * shiftedBesselInvLaplace d (-2) m ħ μ V R s +
    (((g * m ^ ((d : ℝ) / 2) / (8 * (2 * π) ^ ((d : ℝ) / 2) * ħ ^ (d : ℝ))) *
      ⟪∇ V R, s⟫_ℝ ^ 2 : ℝ) : ℂ) * shiftedBesselInvLaplace d (-1) m ħ μ V R s -
    (((g * m ^ ((d : ℝ) / 2) / (6 * (2 * π) ^ ((d : ℝ) / 2) * ħ ^ (d : ℝ))) *
      directionalHessian V R s : ℝ) : ℂ) * shiftedBesselInvLaplace d 0 m ħ μ V R s

theorem symmA2InvLaplace_def (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    symmA2InvLaplace d g m ħ μ V = fun R s ↦
      ((-(g * m ^ ((d : ℝ) / 2 - 1) / (12 * (2 * π) ^ ((d : ℝ) / 2) * ħ ^ ((d : ℝ) - 2))) *
        Δ V R : ℝ) : ℂ) * shiftedBesselInvLaplace d (-1) m ħ μ V R s +
      (((g * m ^ ((d : ℝ) / 2 - 1) / (24 * (2 * π) ^ ((d : ℝ) / 2) * ħ ^ ((d : ℝ) - 2))) *
        ‖∇ V R‖ ^ 2 : ℝ) : ℂ) * shiftedBesselInvLaplace d (-2) m ħ μ V R s +
      (((g * m ^ ((d : ℝ) / 2) / (8 * (2 * π) ^ ((d : ℝ) / 2) * ħ ^ (d : ℝ))) *
        ⟪∇ V R, s⟫_ℝ ^ 2 : ℝ) : ℂ) * shiftedBesselInvLaplace d (-1) m ħ μ V R s -
      (((g * m ^ ((d : ℝ) / 2) / (6 * (2 * π) ^ ((d : ℝ) / 2) * ħ ^ (d : ℝ))) *
        directionalHessian V R s : ℝ) : ℂ) * shiftedBesselInvLaplace d 0 m ħ μ V R s := by rfl

@[simp, grind =] theorem symmA2InvLaplace_apply (d : ℕ) (g m ħ μ : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (R s : EuclideanSpace ℝ (Fin d)) :
    symmA2InvLaplace d g m ħ μ V R s =
      ((-(g * m ^ ((d : ℝ) / 2 - 1) / (12 * (2 * π) ^ ((d : ℝ) / 2) * ħ ^ ((d : ℝ) - 2))) *
        Δ V R : ℝ) : ℂ) * shiftedBesselInvLaplace d (-1) m ħ μ V R s +
      (((g * m ^ ((d : ℝ) / 2 - 1) / (24 * (2 * π) ^ ((d : ℝ) / 2) * ħ ^ ((d : ℝ) - 2))) *
        ‖∇ V R‖ ^ 2 : ℝ) : ℂ) * shiftedBesselInvLaplace d (-2) m ħ μ V R s +
      (((g * m ^ ((d : ℝ) / 2) / (8 * (2 * π) ^ ((d : ℝ) / 2) * ħ ^ (d : ℝ))) *
        ⟪∇ V R, s⟫_ℝ ^ 2 : ℝ) : ℂ) * shiftedBesselInvLaplace d (-1) m ħ μ V R s -
      (((g * m ^ ((d : ℝ) / 2) / (6 * (2 * π) ^ ((d : ℝ) / 2) * ħ ^ (d : ℝ))) *
        directionalHessian V R s : ℝ) : ℂ) * shiftedBesselInvLaplace d 0 m ħ μ V R s := by rfl

/-- Inside the classically allowed region for $V \in C^2$ at $\mathbf{R}$, `symmA2InvLaplace`
evaluates to `kodmA2Symm`. -/
theorem symmA2InvLaplace_eq_kodmA2Symm (d : ℕ) (g : ℝ) {m ħ μ : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {R s : EuclideanSpace ℝ (Fin d)} (hm : 0 < m)
    (hħ : 0 < ħ) (hs : s ≠ 0) (hV_lt : V R < μ) (hV : ContDiffAt ℝ 2 V R) :
    symmA2InvLaplace d g m ħ μ V R s = (kodmA2Symm d g m ħ μ V R s : ℂ) := by
  have hkF := fermiWavenumber_pos hm hħ hV_lt
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have hVd : DifferentiableAt ℝ V R := hV.differentiableAt two_ne_zero
  rw [symmA2InvLaplace_apply, shiftedBesselInvLaplace_eq_besselJ d (-1) hm hħ hs hV_lt,
    shiftedBesselInvLaplace_eq_besselJ d (-2) hm hħ hs hV_lt,
    shiftedBesselInvLaplace_eq_besselJ d 0 hm hħ hs hV_lt, kodmA2Symm_apply]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_sub]; congr 1
  rw [mass_planck_div_prefactor_sub_one_eq d g 12 hm hħ,
    mass_planck_div_prefactor_sub_one_eq d g 24 hm hħ, mass_planck_div_prefactor_eq d g 8 hm hħ,
    mass_planck_div_prefactor_eq d g 6 hm hħ, shifted_rpow_eq d 2 (by norm_num) hm hħ hkF hs_pos,
    shifted_rpow_eq d 3 (by norm_num) hm hħ hkF hs_pos,
    shifted_rpow_eq d 1 (by norm_num) hm hħ hkF hs_pos,
    show (d : ℝ) / 2 + -1 - 1 = (d : ℝ) / 2 - 2 by ring,
    show (d : ℝ) / 2 + -2 - 1 = (d : ℝ) / 2 - 3 by ring,
    show (d : ℝ) / 2 + 0 - 1 = (d : ℝ) / 2 - 1 by ring, laplacian_fermiWavenumberSq hV,
    show ‖∇ (fermiWavenumberSq m ħ μ V) R‖ ^ 2 = (2 * m / ħ ^ 2) ^ 2 * ‖∇ V R‖ ^ 2 by
      rw [gradient_fermiWavenumberSq hVd, norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs],
    inner_grad_fermiWavenumberSq_unit hVd s, inner_grad_inner_grad_fermiWavenumberSq_unit hV s,
    besselPrefactor_zpow_eq 4 4 rfl 2 hkF, besselPrefactor_zpow_eq 6 6 rfl 3 hkF,
    besselPrefactor_zpow_eq 6 6 rfl 4 hkF, besselPrefactor_zpow_eq 4 4 rfl 3 hkF]
  field_simp; ring

/-- Rewriting the fourth term of `kodmA2Symm` via `directionalHessian` when $V \in C^2$. -/
theorem kodmA2Symm_eq_directionalHessian (d : ℕ) (g m ħ μ : ℝ)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {R : EuclideanSpace ℝ (Fin d)} (hV : ContDiffAt ℝ 2 V R)
    (s : EuclideanSpace ℝ (Fin d)) :
    kodmA2Symm d g m ħ μ V R s =
      besselPrefactor d 4 2 24 ((d : ℝ) / 2 - 2) g (fermiWavenumber m ħ μ V R) ‖s‖ *
          Δ (fermiWavenumberSq m ħ μ V) R +
        besselPrefactor d 6 3 96 ((d : ℝ) / 2 - 3) g (fermiWavenumber m ħ μ V R) ‖s‖ *
          ‖∇ (fermiWavenumberSq m ħ μ V) R‖ ^ 2 +
        besselPrefactor d 6 4 32 ((d : ℝ) / 2 - 2) g (fermiWavenumber m ħ μ V R) ‖s‖ *
          ⟪∇ (fermiWavenumberSq m ħ μ V) R, ‖s‖⁻¹ • s⟫_ℝ ^ 2 +
        besselPrefactor d 4 3 12 ((d : ℝ) / 2 - 1) g (fermiWavenumber m ħ μ V R) ‖s‖ *
          directionalHessian (fermiWavenumberSq m ħ μ V) R (‖s‖⁻¹ • s) := by
  have hkF2 : ContDiffAt ℝ 2 (fermiWavenumberSq m ħ μ V) R := by
    rw [fermiWavenumberSq_def]; exact contDiffAt_const.mul (contDiffAt_const.sub hV)
  rw [kodmA2Symm_apply, inner_gradient_inner_gradient_const_eq_directionalHessian hkF2]

/-- Truncated symmetric-coordinate second-order Bloch kernel matching
$C_2(\mathbf{R} + \frac{1}{2}\mathbf{s}, \mathbf{R} - \frac{1}{2}\mathbf{s}; \beta) / \beta$
up to $O(\|\mathbf{s}\|)$ around $\mathbf{R}$. -/
def symmBloch2Kernel (d : ℕ) (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) (β : ℂ) : ℂ :=
  (g : ℂ) * freeBlochFactor d m ħ β s * Complex.exp (-β * (V R : ℂ)) *
    (-((ħ : ℂ) ^ 2 * β / (12 * m)) * (Δ V R : ℂ) + ((ħ : ℂ) ^ 2 * β ^ 2 / (24 * m)) *
      ((‖∇ V R‖ ^ 2 : ℝ) : ℂ) + (β / 8) * (⟪∇ V R, s⟫_ℝ : ℂ) ^ 2 -
        (1 / 6 : ℂ) * (directionalHessian V R s : ℂ))

theorem symmBloch2Kernel_def (d : ℕ) (g m ħ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    symmBloch2Kernel d g m ħ V = fun R s β ↦ (g : ℂ) * freeBlochFactor d m ħ β s *
      Complex.exp (-β * (V R : ℂ)) * (-((ħ : ℂ) ^ 2 * β / (12 * m)) * (Δ V R : ℂ) +
        ((ħ : ℂ) ^ 2 * β ^ 2 / (24 * m)) * ((‖∇ V R‖ ^ 2 : ℝ) : ℂ) + (β / 8) *
        (⟪∇ V R, s⟫_ℝ : ℂ) ^ 2 - (1 / 6 : ℂ) * (directionalHessian V R s : ℂ)) := by rfl

@[simp, grind =] theorem symmBloch2Kernel_apply (d : ℕ) (g m ħ : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (R s : EuclideanSpace ℝ (Fin d)) (β : ℂ) :
    symmBloch2Kernel d g m ħ V R s β = (g : ℂ) * freeBlochFactor d m ħ β s *
      Complex.exp (-β * (V R : ℂ)) * (-((ħ : ℂ) ^ 2 * β / (12 * m)) * (Δ V R : ℂ) +
        ((ħ : ℂ) ^ 2 * β ^ 2 / (24 * m)) * ((‖∇ V R‖ ^ 2 : ℝ) : ℂ) + (β / 8) *
        (⟪∇ V R, s⟫_ℝ : ℂ) ^ 2 - (1 / 6 : ℂ) * (directionalHessian V R s : ℂ)) := by rfl

private lemma hasCausalInvLaplace_symmBloch2Kernel (d : ℕ) (g : ℝ) {m ħ : ℝ}
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (R : EuclideanSpace ℝ (Fin d))
    {s : EuclideanSpace ℝ (Fin d)} (hm : 0 < m) (hħ : 0 < ħ) (hs : s ≠ 0) :
    HasCausalInvLaplace (V R) (fun β ↦ symmBloch2Kernel d g m ħ V R s β)
      (fun μ ↦ symmA2InvLaplace d g m ħ μ V R s) := by
  let c₁ : ℝ := -(g * ħ ^ 2 / (12 * m)) * Δ V R + (g / 8) * ⟪∇ V R, s⟫_ℝ ^ 2
  have hsum := (HasCausalInvLaplace.congr_re_pos (F₁ := fun β ↦ symmBloch2Kernel d g m ħ V R s β)
    fun β _ ↦ by
      rw [symmBloch2Kernel_apply, show β ^ (-((-1 : ℝ) : ℂ)) = β by simp,
        show β ^ (-((-2 : ℝ) : ℂ)) = β ^ 2 by
          rw [show (-((-2 : ℝ) : ℂ)) = ((2 : ℕ) : ℂ) by push_cast; ring, Complex.cpow_natCast],
        show β ^ (-((0 : ℝ) : ℂ)) = 1 by simp]; dsimp only [c₁]; push_cast; field_simp; ring).mpr
    (((hasCausalInvLaplace_freeBlochMode d c₁ (-1) V hm hħ hs).add
      (hasCausalInvLaplace_freeBlochMode d ((g * ħ ^ 2 / (24 * m)) * ‖∇ V R‖ ^ 2) (-2) V
        hm hħ hs)).add
      (hasCausalInvLaplace_freeBlochMode d (-(g / 6) * directionalHessian V R s) 0 V hm hħ hs))
  convert hsum using 1; ext μ
  rw [symmA2InvLaplace_apply, mass_planck_div_prefactor_sub_one_eq d g 12 hm hħ,
    mass_planck_div_prefactor_sub_one_eq d g 24 hm hħ, mass_planck_div_prefactor_eq d g 8 hm hħ,
    mass_planck_div_prefactor_eq d g 6 hm hħ]
  dsimp only [c₁]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hm.ne']; ring

/-- Causal inverse Laplace evaluation of `symmBloch2Kernel`, recovering `symmA2InvLaplace`. -/
theorem causalInvLaplace_symmBloch2Kernel (d : ℕ) (g : ℝ) {m ħ μ : ℝ}
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (R : EuclideanSpace ℝ (Fin d))
    {s : EuclideanSpace ℝ (Fin d)} (hm : 0 < m) (hħ : 0 < ħ) (hs : s ≠ 0) :
    causalInvLaplace (V R) (fun β ↦ symmBloch2Kernel d g m ħ V R s β) μ =
      symmA2InvLaplace d g m ħ μ V R s :=
  (hasCausalInvLaplace_symmBloch2Kernel d g V R hm hħ hs).causalInvLaplace_apply μ

/-- Inside the classically allowed region ($V(\mathbf{R}) < \mu$) for $V \in C^2$, the causal
inverse Laplace transform of `symmBloch2Kernel` equals `kodmA2Symm`. -/
theorem causalInvLaplace_symmBloch2Kernel_eq_kodmA2Symm (d : ℕ) (g : ℝ) {m ħ μ : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {R s : EuclideanSpace ℝ (Fin d)} (hm : 0 < m)
    (hħ : 0 < ħ) (hs : s ≠ 0) (hV_lt : V R < μ) (hV : ContDiffAt ℝ 2 V R) :
    causalInvLaplace (V R) (fun β ↦ symmBloch2Kernel d g m ħ V R s β) μ =
      (kodmA2Symm d g m ħ μ V R s : ℂ) := by
  rw [causalInvLaplace_symmBloch2Kernel d g V R hm hħ hs,
    symmA2InvLaplace_eq_kodmA2Symm d g hm hħ hs hV_lt hV]

private lemma isBigO_directionalHessian_leftEndpoint_sub_self {d : ℕ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {R : EuclideanSpace ℝ (Fin d)} (hV : ContDiffAt ℝ 3 V R) :
    (fun s ↦ directionalHessian V (leftEndpoint R s) s - directionalHessian V R s) =O[𝓝 0]
      (fun s ↦ ‖s‖ ^ 3) := by
  obtain ⟨C, _, hbd⟩ := exists_directionalHessian_leftEndpoint_sub_bound hV
  refine IsBigO.of_bound C (hbd.mono fun s hs ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_norm]
  rcases eq_or_ne s 0 with rfl | hs0; · simp [directionalHessian_apply]
  have hsn := norm_ne_zero_iff.mpr hs0
  have hunit : ‖‖s‖⁻¹ • s‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hsn]
  have hsmul : ∀ x, directionalHessian V x s = ‖s‖ ^ 2 * directionalHessian V x (‖s‖⁻¹ • s) :=
    fun x ↦ by
      conv_lhs =>
        rw [show s = ‖s‖ • (‖s‖⁻¹ • s) by rw [smul_smul, mul_inv_cancel₀ hsn, one_smul]]
      exact directionalHessian_smul_right V x (‖s‖⁻¹ • s) ‖s‖
  rw [hsmul (leftEndpoint R s), hsmul R, ← mul_sub, abs_mul, abs_sq]
  nlinarith [hs (‖s‖⁻¹ • s) hunit, sq_nonneg ‖s‖]

private lemma isBigO_inner_sq_gradient_leftEndpoint_sub {d : ℕ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {R : EuclideanSpace ℝ (Fin d)} (hV : ContDiffAt ℝ 2 V R) :
    (fun s ↦ ⟪∇ V (leftEndpoint R s), s⟫_ℝ ^ 2 - ⟪∇ V R, s⟫_ℝ ^ 2) =O[𝓝 0]
      (fun s ↦ ‖s‖ ^ 3) := by
  have hdiff : (fun s ↦ ⟪∇ V (leftEndpoint R s) - ∇ V R, s⟫_ℝ) =O[𝓝 0] (fun s ↦ ‖s‖ ^ 2) := by
    simpa only [sq] using inner_self_isBigO (isBigO_gradient_leftEndpoint_sub_self hV)
  have h1 : (fun s ↦ ⟪∇ V R, s⟫_ℝ) =O[𝓝 0] fun s ↦ ‖s‖ :=
    ((innerSL ℝ (∇ V R)).isBigO_id _).norm_right
  have hL : (fun s ↦ ⟪∇ V (leftEndpoint R s), s⟫_ℝ) =O[𝓝 0] fun s ↦ ‖s‖ := by
    simpa only [inner_sub_left, sub_add_cancel] using
      (hdiff.trans (isBigO_pow_norm_nhds_zero 2)).add h1
  exact (hdiff.mul (hL.add h1)).congr'
    (Eventually.of_forall fun s ↦ by dsimp only; rw [inner_sub_left]; ring)
    (Eventually.of_forall fun _ ↦ by ring)

/-- First-order asymptotic equivalence between the non-symmetric second-order Bloch kernel
$C_2(\mathbf{R} + \frac{1}{2}\mathbf{s}, \mathbf{R} - \frac{1}{2}\mathbf{s}; \beta) / \beta$
and `symmBloch2Kernel` for $V \in C^3$ at $\mathbf{R}$ as $\mathbf{s} \to 0$. -/
theorem isBigO_blochC2NonSymm_div_sub_symmBloch2Kernel {d : ℕ} (g : ℝ) {m ħ : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {R : EuclideanSpace ℝ (Fin d)} {β : ℂ}
    (hV : ContDiffAt ℝ 3 V R) (hm : 0 < m) (hħ : 0 < ħ) (hβ : 0 < β.re) :
    (fun s ↦ blochC2NonSymm g m ħ V (leftEndpoint R s) (rightEndpoint R s) β / β -
        symmBloch2Kernel d g m ħ V R s β) =O[𝓝 0] (fun s ↦ ‖s‖) := by
  have hβ0 : β ≠ 0 := by contrapose! hβ; simp [hβ]
  have hV2 : ContDiffAt ℝ 2 V R := hV.of_le (by norm_num)
  let E : EuclideanSpace ℝ (Fin d) → ℂ := fun s ↦ Complex.exp (-β * (V (leftEndpoint R s) : ℂ))
  let Q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ := fun x s ↦
    -((ħ : ℂ) ^ 2 * β / (12 * m)) * (Δ V x : ℂ) +
      ((ħ : ℂ) ^ 2 * β ^ 2 / (24 * m)) * ((‖∇ V x‖ ^ 2 : ℝ) : ℂ) +
      (β / 8) * (⟪∇ V x, s⟫_ℝ : ℂ) ^ 2 - (1 / 6 : ℂ) * (directionalHessian V x s : ℂ)
  have hEd := hasFDerivAt_cexp_neg_mul_leftEndpoint (hV2.differentiableAt two_ne_zero) β
  have hE_sub : (fun s ↦ E s - Complex.exp (-β * (V R : ℂ))) =O[𝓝 0] fun s ↦ ‖s‖ := by
    simpa only [E, leftEndpoint_zero_right, sub_zero] using hEd.isBigO_sub.norm_right
  have hQR_O : (fun s ↦ Q R s) =O[𝓝 0] fun _ ↦ (1 : ℝ) :=
    (((const_isBigO_one _).add (const_isBigO_one _)).add
      ((((Complex.isBigO_ofReal_left.mpr ((innerSL ℝ (∇ V R)).isBigO_id _).norm_right).pow
        2).trans (isBigO_pow_one_nhds_zero 2)).const_mul_left (β / 8))).sub
      (((Complex.isBigO_ofReal_left.mpr (directionalHessian_self_isBigO V R)).trans
        (isBigO_pow_one_nhds_zero 2)).const_mul_left (1 / 6 : ℂ))
  have hQ_sub : (fun s ↦ Q (leftEndpoint R s) s - Q R s) =O[𝓝 0] fun s ↦ ‖s‖ :=
    ((((Complex.isBigO_ofReal_left.mpr (isBigO_laplacian_leftEndpoint_sub hV)).const_mul_left
        (-((ħ : ℂ) ^ 2 * β / (12 * m)))).add
      ((Complex.isBigO_ofReal_left.mpr (isBigO_norm_sq_gradient_leftEndpoint_sub hV2)
        ).const_mul_left ((ħ : ℂ) ^ 2 * β ^ 2 / (24 * m)))).add
      (((Complex.isBigO_ofReal_left.mpr (isBigO_inner_sq_gradient_leftEndpoint_sub hV2)).trans
        (isBigO_pow_norm_nhds_zero 3)).const_mul_left (β / 8))).sub
      (((Complex.isBigO_ofReal_left.mpr (isBigO_directionalHessian_leftEndpoint_sub_self hV)
        ).trans (isBigO_pow_norm_nhds_zero 3)).const_mul_left (1 / 6 : ℂ)) |>.congr'
      (Eventually.of_forall fun _ ↦ by dsimp only [Q]; push_cast; ring)
      (Eventually.of_forall fun _ ↦ rfl)
  refine (((freeBlochFactor_isBigO_one d hm hħ hβ).const_mul_left (g : ℂ)).mul
    (prod_sub_isBigO_nhds_zero hE_sub (continuousAt_isBigO_one hEd.continuousAt)
      hQ_sub hQR_O)).congr' ?_ (Eventually.of_forall fun _ ↦ one_mul _)
  filter_upwards [(tendsto_leftEndpoint_zero R).eventually (hV2.eventually (by simp))] with s hs
  rw [blochC2NonSymm_eq_freeBlochFactor g (rightEndpoint R s) hs hm hħ hβ,
    symmRel_leftEndpoint_rightEndpoint, symmBloch2Kernel_apply]; dsimp only [E, Q]
  field_simp [hβ0, Complex.ofReal_ne_zero.mpr hm.ne', Complex.ofReal_ne_zero.mpr hħ.ne']

private def besselSmoothProfile (d : ℕ) (c ν α g m ħ μ : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (x s : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (g / (c * 2 ^ ((d : ℝ) / 2 + ν) * π ^ ((d : ℝ) / 2))) * (fermiWavenumber m ħ μ V x) ^ α *
    Real.besselJOrderReduced ν (fermiWavenumberSq m ħ μ V x * ‖s‖ ^ 2)

private lemma besselPrefactor_eq_besselSmoothProfile {d : ℕ} {p : ℤ} {q r : ℕ} {c ν g m ħ μ : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {x s : EuclideanSpace ℝ (Fin d)} (hm : 0 < m)
    (hħ : 0 < ħ) (hV : V x < μ) (hs : s ≠ 0) (hqν : (q : ℝ) + ν - (d : ℝ) / 2 = (r : ℝ)) :
    besselPrefactor d p q c ν g (fermiWavenumber m ħ μ V x) ‖s‖ =
      besselSmoothProfile d c ν ((((d : ℤ) - p : ℤ) : ℝ) + (r : ℝ)) g m ħ μ V x s * ‖s‖ ^ r := by
  set kF := fermiWavenumber m ħ μ V x
  have hkF := fermiWavenumber_pos hm hħ hV; have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs
  rcases eq_or_ne c 0 with rfl | hc; · simp [besselPrefactor_apply, besselSmoothProfile]
  rw [besselPrefactor_apply, besselSmoothProfile, Real.besselJ_eq_rpow_mul_besselJOrderReduced,
    mul_pow, mul_pow, show kF ^ 2 = fermiWavenumberSq m ħ μ V x from
      sq_fermiWavenumber hm.le hV.le,
    Real.div_rpow (mul_nonneg hkF.le hs_pos.le) zero_le_two, Real.mul_rpow hkF.le hs_pos.le,
    Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 * π) (mul_nonneg hkF.le hs_pos.le),
    Real.mul_rpow zero_le_two Real.pi_pos.le, Real.mul_rpow hkF.le hs_pos.le,
    ← Real.rpow_intCast kF ((d : ℤ) - p), ← Real.rpow_natCast kF q,
    ← Real.rpow_natCast ‖s‖ q, ← Real.rpow_natCast ‖s‖ r,
    show kF ^ ((((d : ℤ) - p : ℤ) : ℝ) + (r : ℝ)) =
        kF ^ (((d : ℤ) - p : ℤ) : ℝ) * kF ^ (q : ℝ) * kF ^ ν / kF ^ ((d : ℝ) / 2) by
      rw [← Real.rpow_add hkF, ← Real.rpow_add hkF, ← Real.rpow_sub hkF, ← hqν]; congr 1; ring,
    show ‖s‖ ^ (r : ℝ) = ‖s‖ ^ (q : ℝ) * ‖s‖ ^ ν / ‖s‖ ^ ((d : ℝ) / 2) by
      rw [← Real.rpow_add hs_pos, ← Real.rpow_sub hs_pos, hqν], Real.rpow_add two_pos]
  dsimp only [kF]; field_simp [hc, (Real.rpow_pos_of_pos hkF _).ne',
    (Real.rpow_pos_of_pos hs_pos _).ne', (Real.rpow_pos_of_pos two_pos _).ne',
    (Real.rpow_pos_of_pos Real.pi_pos _).ne']

private lemma besselSmoothProfile_prod_isBigO {d : ℕ} (c ν α g : ℝ) {m ħ μ : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {R : EuclideanSpace ℝ (Fin d)} (hm : 0 < m)
    (hħ : 0 < ħ) (hV : V R < μ) (hVd : DifferentiableAt ℝ V R)
    {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_sub : (fun s ↦ f₁ s - f₂ s) =O[𝓝 0] (fun s ↦ ‖s‖))
    (hf_O : f₂ =O[𝓝 0] (fun _ ↦ (1 : ℝ))) :
    (fun s ↦ besselSmoothProfile d c ν α g m ħ μ V (leftEndpoint R s) s * f₁ s -
        besselSmoothProfile d c ν α g m ħ μ V R s * f₂ s) =O[𝓝 0] (fun s ↦ ‖s‖) := by
  have hkFR := fermiWavenumber_pos hm hħ hV
  have hqR : 0 < fermiWavenumberSq m ħ μ V R :=
    sq_fermiWavenumber hm.le hV.le ▸ sq_pos_of_pos hkFR
  have hqL : DifferentiableAt ℝ (fun s ↦ fermiWavenumberSq m ħ μ V (leftEndpoint R s)) 0 := by
    have hqd : DifferentiableAt ℝ (fermiWavenumberSq m ħ μ V) R := by
      rw [fermiWavenumberSq_def]; exact ((differentiableAt_const μ).sub hVd).const_mul _
    exact (leftEndpoint_zero_right R ▸ hqd).comp 0
      (hasFDerivAt_leftEndpoint_rel R 0).differentiableAt
  have hnsq := ((contDiff_norm_sq ℝ (n := 1)).differentiable one_ne_zero).differentiableAt
    (x := (0 : EuclideanSpace ℝ (Fin d)))
  have hJ := (Real.contDiff_besselJOrderReduced ν).differentiable (by simp)
  have hprofL : DifferentiableAt ℝ
      (fun s ↦ besselSmoothProfile d c ν α g m ħ μ V (leftEndpoint R s) s) 0 := by
    simp only [besselSmoothProfile, fermiWavenumber_apply]
    exact ((((hqL.sqrt (by simpa [leftEndpoint_zero_right] using hqR.ne')).rpow_const
      (Or.inl (by simpa [fermiWavenumber_def, leftEndpoint_zero_right] using hkFR.ne'))).const_mul
      _).mul (hJ.differentiableAt.comp 0 (hqL.mul hnsq)))
  have hprofR : DifferentiableAt ℝ (fun s ↦ besselSmoothProfile d c ν α g m ħ μ V R s) 0 := by
    simp only [besselSmoothProfile]
    exact (differentiableAt_const _).mul
      (hJ.differentiableAt.comp 0 ((differentiableAt_const _).mul hnsq))
  let P₀ := besselSmoothProfile d c ν α g m ħ μ V R 0
  have hsubL : (fun s ↦ besselSmoothProfile d c ν α g m ħ μ V (leftEndpoint R s) s - P₀) =O[𝓝 0]
      fun s ↦ ‖s‖ := by
    simpa only [P₀, leftEndpoint_zero_right, sub_zero] using
      hprofL.hasFDerivAt.isBigO_sub.norm_right
  have hsubR : (fun s ↦ besselSmoothProfile d c ν α g m ħ μ V R s - P₀) =O[𝓝 0] fun s ↦ ‖s‖ :=
    by simpa only [P₀, sub_zero] using hprofR.hasFDerivAt.isBigO_sub.norm_right
  exact prod_sub_isBigO_nhds_zero ((hsubL.sub hsubR).congr'
    (Eventually.of_forall fun _ ↦ by ring) (Eventually.of_forall fun _ ↦ rfl))
    (continuousAt_isBigO_one hprofL.continuousAt) hf_sub hf_O

/-- First-order off-diagonal asymptotic equivalence between the non-symmetric second-order
Kirzhnits density-matrix term $A_2(\mathbf{R} + \frac{1}{2}\mathbf{s},
\mathbf{R} - \frac{1}{2}\mathbf{s})$ and `kodmA2Symm` around $\mathbf{s} = 0$. -/
theorem isBigO_kodmA2_leftEndpoint_sub_kodmA2Symm {d : ℕ} (g : ℝ) {m ħ μ : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {R : EuclideanSpace ℝ (Fin d)}
    (hm : 0 < m) (hħ : 0 < ħ) (hV : V R < μ) (hV_cd : ContDiffAt ℝ 3 V R) :
    (fun s ↦ kodmA2 d g m ħ μ V (leftEndpoint R s) (rightEndpoint R s) -
        kodmA2Symm d g m ħ μ V R s) =O[𝓝[≠] (0 : EuclideanSpace ℝ (Fin d))] (fun s ↦ ‖s‖) := by
  let q := fermiWavenumberSq m ħ μ V
  have hV2 : ContDiffAt ℝ 2 V R := hV_cd.of_le (by norm_num)
  have hVd := hV2.differentiableAt two_ne_zero
  have hq3 : ContDiffAt ℝ 3 q R := by
    dsimp only [q]; rw [fermiWavenumberSq_def]
    exact contDiffAt_const.mul (contDiffAt_const.sub hV_cd)
  have hq2 : ContDiffAt ℝ 2 q R := hq3.of_le (by norm_num)
  have bp (c ν α : ℝ) {f₁ f₂} :=
    @besselSmoothProfile_prod_isBigO d c ν α g m ħ μ V R hm hħ hV hVd f₁ f₂
  have ht1 := bp 24 ((d : ℝ) / 2 - 2) ((((d : ℤ) - 4 : ℤ) : ℝ) + (0 : ℕ))
    (isBigO_laplacian_leftEndpoint_sub hq3) (const_isBigO_one (Δ q R))
  have ht2 := bp 96 ((d : ℝ) / 2 - 3) ((((d : ℤ) - 6 : ℤ) : ℝ) + (0 : ℕ))
    (isBigO_norm_sq_gradient_leftEndpoint_sub hq2) (const_isBigO_one _)
  have ht3 := bp 32 ((d : ℝ) / 2 - 2) ((((d : ℤ) - 6 : ℤ) : ℝ) + (2 : ℕ))
    ((isBigO_inner_sq_gradient_leftEndpoint_sub hq2).trans (isBigO_pow_norm_nhds_zero 3))
    ((((innerSL ℝ (∇ q R)).isBigO_id _).norm_right.pow 2).trans (isBigO_pow_one_nhds_zero 2))
  have ht4 := bp 12 ((d : ℝ) / 2 - 1) ((((d : ℤ) - 4 : ℤ) : ℝ) + (2 : ℕ))
    ((isBigO_directionalHessian_leftEndpoint_sub_self hq3).trans (isBigO_pow_norm_nhds_zero 3))
    ((directionalHessian_self_isBigO q R).trans (isBigO_pow_one_nhds_zero 2))
  refine ((((ht1.add ht2).add ht3).add ht4).mono (nhdsWithin_le_nhds (s := {0}ᶜ))).congr' ?_
    (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((tendsto_leftEndpoint_zero R).eventually
      (hV2.continuousAt.eventually_lt continuousAt_const hV)),
    nhdsWithin_le_nhds ((tendsto_leftEndpoint_zero R).eventually (hV2.eventually (by simp)))]
    with s hs hsV hsV2
  have hlr : leftEndpoint R s ≠ rightEndpoint R s := fun heq ↦ hs (Set.mem_singleton_iff.mpr (by
    rw [← symmRel_leftEndpoint_rightEndpoint R s, heq, symmRel_self]))
  have hsn : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs
  have hunit_sq : ∀ x, ‖s‖ ^ 2 * ⟪∇ (fermiWavenumberSq m ħ μ V) x, ‖s‖⁻¹ • s⟫_ℝ ^ 2 =
      ⟪∇ (fermiWavenumberSq m ħ μ V) x, s⟫_ℝ ^ 2 := fun x ↦ by
    rw [real_inner_smul_right, mul_pow, inv_pow]; field_simp [hsn]
  have hunit_hess : ∀ x, ‖s‖ ^ 2 * directionalHessian (fermiWavenumberSq m ħ μ V) x
      (‖s‖⁻¹ • s) = directionalHessian (fermiWavenumberSq m ħ μ V) x s := fun x ↦ by
    conv_rhs => rw [show s = ‖s‖ • (‖s‖⁻¹ • s) by rw [smul_smul, mul_inv_cancel₀ hsn, one_smul]]
    exact (directionalHessian_smul_right _ x (‖s‖⁻¹ • s) ‖s‖).symm
  rw [kodmA2_eq_directionalHessian g m ħ μ hlr hsV2,
    kodmA2Symm_eq_directionalHessian d g m ħ μ hV2 s, symmRel_leftEndpoint_rightEndpoint,
    besselPrefactor_eq_besselSmoothProfile hm hħ hsV hs (by ring : (2 : ℝ) + _ - _ = (0 : ℕ)),
    besselPrefactor_eq_besselSmoothProfile hm hħ hV hs (by ring : (2 : ℝ) + _ - _ = (0 : ℕ)),
    besselPrefactor_eq_besselSmoothProfile hm hħ hsV hs (by ring : (3 : ℝ) + _ - _ = (0 : ℕ)),
    besselPrefactor_eq_besselSmoothProfile hm hħ hV hs (by ring : (3 : ℝ) + _ - _ = (0 : ℕ)),
    besselPrefactor_eq_besselSmoothProfile hm hħ hsV hs (by ring : (4 : ℝ) + _ - _ = (2 : ℕ)),
    besselPrefactor_eq_besselSmoothProfile hm hħ hV hs (by ring : (4 : ℝ) + _ - _ = (2 : ℕ)),
    besselPrefactor_eq_besselSmoothProfile hm hħ hsV hs (by ring : (3 : ℝ) + _ - _ = (2 : ℕ)),
    besselPrefactor_eq_besselSmoothProfile hm hħ hV hs (by ring : (3 : ℝ) + _ - _ = (2 : ℕ))]
  dsimp only [q]; simp only [pow_zero, mul_one, mul_assoc, hunit_sq, hunit_hess]; ring

/-- For any quadratic potential $V(\mathbf{x}) = c + \langle \mathbf{b}, \mathbf{x} \rangle +
\frac{1}{2} B(\mathbf{x}, \mathbf{x})$, the Laplacian and directional-Hessian coefficients of
`fermiWavenumberSq` at `leftEndpoint R s` equal their values at $\mathbf{R}$ identically. -/
theorem fermiWavenumberSq_coeff_leftEndpoint_eq_of_quadratic {d : ℕ} (m ħ μ : ℝ)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ} {b : EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hV : ∀ x, V x = c + ⟪b, x⟫_ℝ + (1 / 2 : ℝ) * B x x) (R s u : EuclideanSpace ℝ (Fin d)) :
    Δ (fermiWavenumberSq m ħ μ V) (leftEndpoint R s) = Δ (fermiWavenumberSq m ħ μ V) R ∧
      directionalHessian (fermiWavenumberSq m ħ μ V) (leftEndpoint R s) u =
        directionalHessian (fermiWavenumberSq m ħ μ V) R u := by
  have hV_cd : ∀ x, ContDiffAt ℝ 2 V x := fun x ↦ by
    rw [show V = fun y ↦ c + innerSL ℝ b y + (1 / 2 : ℝ) * B y y from funext hV]
    exact ((contDiff_const.add (innerSL ℝ b).contDiff).add (contDiff_const.mul
      (B.isBoundedBilinearMap.contDiff.comp (contDiff_id.prodMk contDiff_id)))).contDiffAt
  exact ⟨by rw [laplacian_fermiWavenumberSq (hV_cd _), laplacian_fermiWavenumberSq (hV_cd R),
      laplacian_leftEndpoint_eq_of_quadratic hV R s],
    by rw [directionalHessian_fermiWavenumberSq (hV_cd _),
      directionalHessian_fermiWavenumberSq (hV_cd R),
      directionalHessian_leftEndpoint_eq_of_quadratic hV R s u]⟩

/-! ### 5. Symmetrized Kirzhnits ODM = Grammaticos--Voros ODM and Boxed-Formula Disproof -/

/-- Summing $(X_a + X_b + X_c) + (Y_a + Y_b + Y_c) + A_2^{\mathrm{sym}}$ inside the classically
allowed region recovers `kodmSymm`. -/
theorem symmInvLaplace_sum_eq_kodmSymm (d : ℕ) (g : ℝ) {m ħ μ : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {R s : EuclideanSpace ℝ (Fin d)} (hm : 0 < m)
    (hħ : 0 < ħ) (hs : s ≠ 0) (hV_lt : V R < μ) (hV : ContDiffAt ℝ 2 V R) :
    (symmXa d g m ħ μ V R s + symmXb d g m ħ μ V R s + symmXc d g m ħ μ V R s) +
        (symmYa d g m ħ μ V R s + symmYb d g m ħ μ V R s + symmYc d g m ħ μ V R s) +
        symmA2InvLaplace d g m ħ μ V R s = (kodmSymm d g m ħ μ V R s : ℂ) := by
  rw [symmXa_add_symmXb_add_symmXc_eq_kodmA0Symm d g hm hħ hs hV_lt hV,
    symmYa_add_symmYb_add_symmYc_eq_kodmA1Symm d g hm hħ hs hV_lt hV,
    symmA2InvLaplace_eq_kodmA2Symm d g hm hħ hs hV_lt hV, kodmSymm_apply]; push_cast; rfl

/-- **Main Kirzhnits Symmetrization Theorem**: summing $(X_a + X_b + X_c) + (Y_a + Y_b + Y_c) +
A_2^{\mathrm{sym}}$ inside the classically allowed region recovers `gvodm`. -/
theorem symmInvLaplace_sum_eq_gvodm (d : ℕ) (g : ℝ) {m ħ μ : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {R s : EuclideanSpace ℝ (Fin d)} (hm : 0 < m)
    (hħ : 0 < ħ) (hs : s ≠ 0) (hV_lt : V R < μ) (hV : ContDiffAt ℝ 2 V R) :
    (symmXa d g m ħ μ V R s + symmXb d g m ħ μ V R s + symmXc d g m ħ μ V R s) +
        (symmYa d g m ħ μ V R s + symmYb d g m ħ μ V R s + symmYc d g m ħ μ V R s) +
        symmA2InvLaplace d g m ħ μ V R s = (gvodm d g m ħ μ V R s : ℂ) := by
  rw [symmInvLaplace_sum_eq_kodmSymm d g hm hħ hs hV_lt hV, kodmSymm_eq_gvodm]

/-- The unedited boxed formula replacing `fermiWavenumberSq` by `fermiWavenumber` inside the
Laplacian, squared gradient norm, and directional second derivative. -/
def gvodmPrinted (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (g * fermiWavenumber m ħ μ V R ^ d /
      (2 * π * (fermiWavenumber m ħ μ V R * ‖s‖)) ^ ((d : ℝ) / 2)) *
    Real.besselJ ((d : ℝ) / 2) (fermiWavenumber m ħ μ V R * ‖s‖) +
    besselPrefactor d 4 2 24 ((d : ℝ) / 2 - 2) g (fermiWavenumber m ħ μ V R) ‖s‖ *
      Δ (fermiWavenumber m ħ μ V) R +
    besselPrefactor d 6 3 96 ((d : ℝ) / 2 - 3) g (fermiWavenumber m ħ μ V R) ‖s‖ *
      ‖∇ (fermiWavenumber m ħ μ V) R‖ ^ 2 +
    besselPrefactor d 4 3 48 ((d : ℝ) / 2 - 1) g (fermiWavenumber m ħ μ V R) ‖s‖ *
      ⟪∇ (fun R' ↦ ⟪∇ (fermiWavenumber m ħ μ V) R', ‖s‖⁻¹ • s⟫_ℝ) R, ‖s‖⁻¹ • s⟫_ℝ

theorem gvodmPrinted_def (d : ℕ) (g m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    gvodmPrinted d g m ħ μ V = fun R s ↦ (g * fermiWavenumber m ħ μ V R ^ d /
        (2 * π * (fermiWavenumber m ħ μ V R * ‖s‖)) ^ ((d : ℝ) / 2)) *
      Real.besselJ ((d : ℝ) / 2) (fermiWavenumber m ħ μ V R * ‖s‖) +
      besselPrefactor d 4 2 24 ((d : ℝ) / 2 - 2) g (fermiWavenumber m ħ μ V R) ‖s‖ *
        Δ (fermiWavenumber m ħ μ V) R +
      besselPrefactor d 6 3 96 ((d : ℝ) / 2 - 3) g (fermiWavenumber m ħ μ V R) ‖s‖ *
        ‖∇ (fermiWavenumber m ħ μ V) R‖ ^ 2 +
      besselPrefactor d 4 3 48 ((d : ℝ) / 2 - 1) g (fermiWavenumber m ħ μ V R) ‖s‖ *
        ⟪∇ (fun R' ↦ ⟪∇ (fermiWavenumber m ħ μ V) R', ‖s‖⁻¹ • s⟫_ℝ) R, ‖s‖⁻¹ • s⟫_ℝ := by rfl

@[simp, grind =] theorem gvodmPrinted_apply (d : ℕ) (g m ħ μ : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (R s : EuclideanSpace ℝ (Fin d)) :
    gvodmPrinted d g m ħ μ V R s = (g * fermiWavenumber m ħ μ V R ^ d /
        (2 * π * (fermiWavenumber m ħ μ V R * ‖s‖)) ^ ((d : ℝ) / 2)) *
      Real.besselJ ((d : ℝ) / 2) (fermiWavenumber m ħ μ V R * ‖s‖) +
      besselPrefactor d 4 2 24 ((d : ℝ) / 2 - 2) g (fermiWavenumber m ħ μ V R) ‖s‖ *
        Δ (fermiWavenumber m ħ μ V) R +
      besselPrefactor d 6 3 96 ((d : ℝ) / 2 - 3) g (fermiWavenumber m ħ μ V R) ‖s‖ *
        ‖∇ (fermiWavenumber m ħ μ V) R‖ ^ 2 +
      besselPrefactor d 4 3 48 ((d : ℝ) / 2 - 1) g (fermiWavenumber m ħ μ V R) ‖s‖ *
        ⟪∇ (fun R' ↦ ⟪∇ (fermiWavenumber m ħ μ V) R', ‖s‖⁻¹ • s⟫_ℝ) R, ‖s‖⁻¹ • s⟫_ℝ := by rfl

/-- **Disproof of `gvodmPrinted` (linear $k_F$ vs. quadratic $k_F^2$ derivatives)**: on the smooth
3D harmonic potential $V(\mathbf{x}) = \frac{1}{2}\|\mathbf{x}\|^2$ with $g = 1$,
$m = \frac{1}{2}$, $\hbar = 1$, $\mu = 4$ at $\mathbf{R} = 0$ and
$\mathbf{s} = \frac{\pi}{2}\mathbf{e}_0$, `gvodmPrinted` strictly disagrees with `kodmSymm`. -/
theorem gvodmPrinted_ne_kodmSymm_harmonic :
    let V : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let s : EuclideanSpace ℝ (Fin 3) := (π / 2) • EuclideanSpace.single 0 1
    ContDiff ℝ ∞ V ∧ s ≠ 0 ∧ V 0 < 4 ∧
      gvodmPrinted 3 1 (1 / 2) 1 4 V 0 s ≠ kodmSymm 3 1 (1 / 2) 1 4 V 0 s := by
  intro V s
  have hnorm2 : ContDiffAt ℝ 2 (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2) 0 :=
    (contDiff_norm_sq ℝ (n := 2)).contDiffAt
  have hs_norm : ‖s‖ = π / 2 := by simp [s, norm_smul, abs_of_pos Real.pi_pos]
  have hsqrt4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; simp
  refine ⟨contDiff_const.mul (contDiff_norm_sq ℝ),
    norm_pos_iff.mp (by rw [hs_norm]; positivity), by simp [V], fun heq ↦ ?_⟩
  let q := fermiWavenumberSq (1 / 2) 1 4 V
  have hq_eq : q = fun x : EuclideanSpace ℝ (Fin 3) ↦ 4 - (1 / 2 : ℝ) * ‖x‖ ^ 2 :=
    funext fun x ↦ by simp [q, fermiWavenumberSq_apply, V]
  have hq0 : q 0 = 4 := by simp [hq_eq]
  have hkF_eq : fermiWavenumber (1 / 2) 1 4 V = Real.sqrt ∘ q :=
    funext fun x ↦ fermiWavenumber_apply _ _ _ _ x
  have hkF0 : fermiWavenumber (1 / 2) 1 4 V 0 = 2 := by
    rw [hkF_eq, Function.comp_apply, hq0, hsqrt4]
  have hz : fermiWavenumber (1 / 2) 1 4 V 0 * ‖s‖ = π := by rw [hkF0, hs_norm]; ring
  have hgrad_q0 : ∇ q 0 = 0 := by
    rw [show q = fun y ↦ (-1 : ℝ) / 2 * ‖y‖ ^ 2 + 4 from funext fun y ↦ by rw [hq_eq]; ring,
      TauCeti.gradient_mul_norm_sq_add]; simp
  have hq2 : ContDiffAt ℝ 2 q 0 := by
    rw [hq_eq]; exact contDiffAt_const.sub (contDiffAt_const.mul hnorm2)
  have hgrad_kF0 : ∇ (fermiWavenumber (1 / 2) 1 4 V) 0 = 0 := by
    have hsq := (Real.deriv_sqrt_aux (x := q 0) (by rw [hq0]; norm_num)).1.hasDerivAt
    rw [hkF_eq, (hsq.comp_hasGradientAt
      (hq2.differentiableAt two_ne_zero).hasGradientAt).gradient, hgrad_q0, smul_zero]
  have hΔ_q0 : Δ q 0 = -3 := by
    change Δ (fermiWavenumberSq (1 / 2) 1 4 V) 0 = -3
    rw [laplacian_fermiWavenumberSq (contDiffAt_const.mul hnorm2),
      show (fun x : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) =
        (1 / 2 : ℝ) • fun x ↦ ‖x‖ ^ 2 from rfl,
      InnerProductSpace.laplacian_smul (1 / 2 : ℝ) hnorm2, TauCeti.laplacian_norm_sq,
      finrank_euclideanSpace_fin]; norm_num
  have hΔ_kF0 : Δ (fermiWavenumber (1 / 2) 1 4 V) 0 = -3 / 4 := by
    rw [hkF_eq, ContDiffAt.laplacian_comp (Real.contDiffAt_sqrt (by rw [hq0]; norm_num)) hq2,
      hgrad_q0, hq0, show deriv Real.sqrt 4 = 1 / 4 by
        rw [(Real.deriv_sqrt_aux (by norm_num : (4 : ℝ) ≠ 0)).1.hasDerivAt.deriv, hsqrt4]
        norm_num, hΔ_q0]; simp; ring
  have hb4_zero : besselPrefactor 3 4 3 48 (((3 : ℕ) : ℝ) / 2 - 1) 1
      (fermiWavenumber (1 / 2) 1 4 V 0) ‖s‖ = 0 := by
    rw [besselPrefactor_apply, hz, show ((3 : ℕ) : ℝ) / 2 - 1 = 1 / 2 by norm_num,
      Real.besselJ_one_half Real.pi_pos, Real.sin_pi, mul_zero, mul_zero]
  have hb2_ne : besselPrefactor 3 4 2 24 (((3 : ℕ) : ℝ) / 2 - 2) 1
      (fermiWavenumber (1 / 2) 1 4 V 0) ‖s‖ ≠ 0 := by
    rw [besselPrefactor_apply, hz, hkF0, show ((3 : ℕ) : ℝ) / 2 - 2 = -1 / 2 by norm_num,
      Real.besselJ_neg_one_half Real.pi_pos, Real.cos_pi]
    exact mul_ne_zero (by positivity) (mul_ne_zero (by positivity) (by norm_num))
  rw [kodmSymm_eq_gvodm, gvodmPrinted_apply, gvodm_apply, hb4_zero, hgrad_kF0,
    show ∇ (fermiWavenumberSq (1 / 2) 1 4 V) 0 = 0 from hgrad_q0,
    show Δ (fermiWavenumberSq (1 / 2) 1 4 V) 0 = -3 from hΔ_q0, hΔ_kF0] at heq
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero] at heq; exact mul_ne_zero hb2_ne (by norm_num : (9 / 4 : ℝ) ≠ 0) (by linarith)

end Papers.arxiv_2402_02206

end
