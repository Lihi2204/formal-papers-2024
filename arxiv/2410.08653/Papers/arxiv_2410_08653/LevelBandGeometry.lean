module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adan Moran-MacDonald, Manfredi Maggiore,
   Xingbo Wang, "From gymnastics to virtual nonholonomic constraints: energy injection,
   dissipation, and regulation for the acrobot", arXiv:2410.08653 (v1),
   https://arxiv.org/abs/2410.08653, DOI: https://doi.org/10.1109/TCST.2023.3294065. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Data.EReal.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Papers.arxiv_2410_08653.Defs
public import Papers.arxiv_2410_08653.ConstrainedDynamics
public import Papers.arxiv_2410_08653.CylinderTransform

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Nominal Energy Level Bands, Connectedness, and Discrete Poincaré Crossings

Formalizes radial nominal energy (`radialEnergy`, `nominalEnergy_symm_eq_radialEnergy`,
`contDiffOn_radialEnergy`, `deriv_radialEnergy_ne_zero`), level-band monotonicity
(`level_band_properties`), connectedness and unique Poincaré section points for oscillation and
rotation levels (`isConnected_energyLevel_osc`, `isConnected_energyLevel_rot_sign`), lifted
section angles (`exists_lifted_section_angle`), and discrete crossing enumeration
(`discrete_crossings_of_lifted_phase`) for Section 7 of Moran-MacDonald, Maggiore, and Wang
(`arXiv:2410.08653v1`). All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2410_08653

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Manifold NNReal Topology

local instance instLBTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 3. Radial Nominal Energy and Level-Band Structure -/

/-- Radial nominal energy along a cylindrical chart `T` on `openRadialInterval rLow rHigh`. -/
noncomputable def radialEnergy (P : Acrobot) {U : TopologicalSpace.Opens TorsoPhase}
    {rLow rHigh : EReal} {n : ℕ∞ω}
    (T : U ≃ₘ^n⟮𝓘(ℝ).prod 𝓘(ℝ), 𝓘(ℝ).prod 𝓘(ℝ)⟯ cylinderSet rLow rHigh) (r : ℝ) : ℝ :=
  by classical exact
    if hr : r ∈ openRadialInterval rLow rHigh then
      nominalEnergy P (T.symm ⟨(r, 0), mem_cylinderSet_iff.mpr hr⟩).1
    else 0

theorem nominalEnergy_symm_eq_radialEnergy {P : Acrobot} {qBar : ℝ}
    {U : TopologicalSpace.Opens TorsoPhase} {rLow rHigh : EReal} {n : ℕ∞ω} (hn : 1 ≤ n)
    {T : U ≃ₘ^n⟮𝓘(ℝ).prod 𝓘(ℝ), 𝓘(ℝ).prod 𝓘(ℝ)⟯ cylinderSet rLow rHigh}
    {f_r f_θ : ℝ → ℝ → ℝ → ℝ}
    (hT_dyn : TransformsConstrainedDynamics P qBar U rLow rHigh T f_r f_θ)
    (hf_r_zero : ∀ r ∈ openRadialInterval rLow rHigh, ∀ θ : ℝ, f_r r θ 0 = 0)
    (hf_θ_pos : ∀ r ∈ openRadialInterval rLow rHigh, ∀ θ : ℝ, 0 < f_θ r θ 0)
    {r : ℝ} (hr : r ∈ openRadialInterval rLow rHigh) (Θ : AddCircle (2 * Real.pi)) :
    nominalEnergy P (T.symm ⟨(r, Θ), mem_cylinderSet_iff.mpr hr⟩).1 = radialEnergy P T r := by
  let φ : ℝ → ℝ := fun θ ↦
    nominalEnergy P (T.symm ⟨(r, (θ : AddCircle (2 * Real.pi))), mem_cylinderSet_iff.mpr hr⟩).1
  have hφ0 : φ 0 = radialEnergy P T r := by
    have h0eq : ((0 : ℝ) : AddCircle (2 * Real.pi)) = (0 : AddCircle (2 * Real.pi)) :=
      Real.Angle.coe_zero
    dsimp only [φ, radialEnergy]; rw [dite_eq_left hr, h0eq]
  have hφ_deriv : ∀ θ₀ : ℝ, HasDerivAt φ 0 θ₀ := fun θ₀ ↦ by
    obtain ⟨W, W', Ψ_loc, Φ_loc, hW_sub, hW_open, hy₀_W, hW'_open, hΨ_maps, _, hΨ_cd, hΦ_cd,
        hΦΨ_id, hΨΦ_id, hΨ_lift, hΦ_fderiv⟩ := exists_local_euclidean_lift hn T hr θ₀
    have hW_slice : {θ : ℝ | (r, θ) ∈ W} ∈ 𝓝 θ₀ :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (hW_open.mem_nhds hy₀_W)
    have hφ_ev : φ =ᶠ[𝓝 θ₀] fun θ ↦ nominalEnergyLift P (Ψ_loc (r, θ)) := by
      filter_upwards [hW_slice] with θ hθ
      change nominalEnergy P _ = _
      rw [← hΨ_lift (r, θ) hθ, nominalEnergy_liftToTorsoPhase]
    have hΨ_d : DifferentiableAt ℝ Ψ_loc (r, θ₀) :=
      ((hΨ_cd.contDiffAt (hW_open.mem_nhds hy₀_W)).of_le hn).differentiableAt one_ne_zero
    have hΦ_d : DifferentiableAt ℝ Φ_loc (Ψ_loc (r, θ₀)) :=
      ((hΦ_cd.contDiffAt (hW'_open.mem_nhds (hΨ_maps hy₀_W))).of_le hn).differentiableAt
        one_ne_zero
    have hE_cd : ContDiff ℝ 1 (nominalEnergyLift P) :=
      (contDiff_nominalEnergyLift P).of_le (by simp)
    have hφ_diff : DifferentiableAt ℝ φ θ₀ :=
      ((hE_cd.differentiable one_ne_zero _).comp θ₀
        (hΨ_d.comp θ₀ ((differentiableAt_const r).prodMk
          differentiableAt_id))).congr_of_eventuallyEq hφ_ev
    have hcomp_id : Ψ_loc ∘ Φ_loc =ᶠ[𝓝 (Ψ_loc (r, θ₀))] id := by
      filter_upwards [hW'_open.mem_nhds (hΨ_maps hy₀_W)] with x hx; exact hΨΦ_id x hx
    have hΨΦ_fd : (fderiv ℝ Ψ_loc (r, θ₀)).comp (fderiv ℝ Φ_loc (Ψ_loc (r, θ₀))) =
        ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
      have hc := fderiv_comp (Ψ_loc (r, θ₀)) ((hΦΨ_id (r, θ₀) hy₀_W).symm ▸ hΨ_d) hΦ_d
      rw [hcomp_id.fderiv_eq, fderiv_id, hΦΨ_id (r, θ₀) hy₀_W] at hc; exact hc.symm
    let v : cylinderSet rLow rHigh :=
      ⟨(r, (θ₀ : AddCircle (2 * Real.pi))), mem_cylinderSet_iff.mpr hr⟩
    have hTu : T (T.symm v) = v := T.apply_symm_apply v
    have hsys := (transformsConstrainedDynamics_iff.mp hT_dyn) (T.symm v) θ₀ 0 (by rw [hTu])
    rw [show (T (T.symm v)).1.1 = r by rw [hTu], hf_r_zero r hr θ₀] at hsys
    have hΦ_vec : fderiv ℝ Φ_loc (Ψ_loc (r, θ₀))
        (acrobotConstrainedFieldLift P qBar 0 (Ψ_loc (r, θ₀))) = (0, f_θ r θ₀ 0) := by
      rw [hΦ_fderiv (r, θ₀) hy₀_W, ← acrobotConstrainedField_liftToTorsoPhase,
        hΨ_lift (r, θ₀) hy₀_W]
      exact hsys
    have hΨ_vec : fderiv ℝ Ψ_loc (r, θ₀) (0, f_θ r θ₀ 0) =
        acrobotConstrainedFieldLift P qBar 0 (Ψ_loc (r, θ₀)) := by
      have happ := DFunLike.congr_fun hΨΦ_fd
        (acrobotConstrainedFieldLift P qBar 0 (Ψ_loc (r, θ₀)))
      change fderiv ℝ Ψ_loc (r, θ₀) (fderiv ℝ Φ_loc (Ψ_loc (r, θ₀))
        (acrobotConstrainedFieldLift P qBar 0 (Ψ_loc (r, θ₀)))) =
        acrobotConstrainedFieldLift P qBar 0 (Ψ_loc (r, θ₀)) at happ
      rwa [hΦ_vec] at happ
    set c := f_θ r θ₀ 0
    have hc_pos : 0 < c := hf_θ_pos r hr θ₀
    let γ : ℝ → ℝ × ℝ := fun τ ↦ Ψ_loc (r, θ₀ + τ * c)
    have hlin : HasDerivAt (fun τ : ℝ ↦ θ₀ + τ * c) c 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add θ₀
    have hγ_d : HasDerivAt γ (acrobotConstrainedFieldLift P qBar 0 (γ 0)) 0 := by
      have hy_d : HasDerivAt (fun τ : ℝ ↦ (r, θ₀ + τ * c)) (0, c) 0 :=
        (hasDerivAt_const (0 : ℝ) r).prodMk hlin
      have h0pt : (r, θ₀ + (0 : ℝ) * c) = (r, θ₀) := by simp
      have hΨ_d0 : HasFDerivAt Ψ_loc (fderiv ℝ Ψ_loc (r, θ₀)) (r, θ₀ + (0 : ℝ) * c) :=
        h0pt.symm ▸ hΨ_d.hasFDerivAt
      simpa [γ, h0pt, hΨ_vec, Function.comp_def] using hΨ_d0.comp_hasDerivAt (0 : ℝ) hy_d
    have hE_zero := hasDerivAt_nominalEnergyLift_I_zero P qBar hγ_d
    have hφ_comp_ev :
        (fun τ ↦ φ (θ₀ + τ * c)) =ᶠ[𝓝 0] fun τ ↦ nominalEnergyLift P (γ τ) := by
      have h0eq : θ₀ + (0 : ℝ) * c = θ₀ := by ring
      exact hlin.continuousAt.eventually (h0eq.symm ▸ hφ_ev)
    have hφ_comp_d1 : HasDerivAt (fun τ ↦ φ (θ₀ + τ * c)) 0 0 :=
      hE_zero.congr_of_eventuallyEq hφ_comp_ev
    have hφ_comp_d2 : HasDerivAt (fun τ ↦ φ (θ₀ + τ * c)) (deriv φ θ₀ * c) 0 := by
      have hφ0_d : HasDerivAt φ (deriv φ θ₀) (θ₀ + 0 * c) := by
        simpa [mul_zero, add_zero] using hφ_diff.hasDerivAt
      simpa [Function.comp_def, mul_comm] using hφ0_d.scomp (0 : ℝ) hlin
    have hd0 : deriv φ θ₀ = 0 :=
      (mul_eq_zero.mp (hφ_comp_d2.unique hφ_comp_d1)).resolve_right hc_pos.ne'
    exact hd0 ▸ hφ_diff.hasDerivAt
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective Θ
  exact (is_const_of_deriv_eq_zero (fun s ↦ (hφ_deriv s).differentiableAt)
    (fun s ↦ (hφ_deriv s).deriv) θ 0).trans hφ0

theorem contDiffOn_radialEnergy {P : Acrobot} {U : TopologicalSpace.Opens TorsoPhase}
    {rLow rHigh : EReal} {n : ℕ∞ω} (hn : 1 ≤ n)
    (T : U ≃ₘ^n⟮𝓘(ℝ).prod 𝓘(ℝ), 𝓘(ℝ).prod 𝓘(ℝ)⟯ cylinderSet rLow rHigh) :
    ContDiffOn ℝ 1 (radialEnergy P T) (openRadialInterval rLow rHigh) := by
  intro r₀ hr₀
  obtain ⟨W, _, Ψ_loc, _, hW_sub, hW_open, hy₀_W, _, _, _, hΨ_cd, _, _, _, hΨ_lift, _⟩ :=
    exists_local_euclidean_lift hn T hr₀ 0
  have hslice : {r : ℝ | (r, (0 : ℝ)) ∈ W} ∈ 𝓝 r₀ :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hW_open.mem_nhds hy₀_W)
  have hev : radialEnergy P T =ᶠ[𝓝 r₀] fun r ↦ nominalEnergyLift P (Ψ_loc (r, 0)) := by
    filter_upwards [hslice] with r hr
    have hr_int : r ∈ openRadialInterval rLow rHigh := (hW_sub hr).1
    dsimp only [radialEnergy]; rw [dite_eq_left hr_int]
    have hv : (⟨(r, 0), mem_cylinderSet_iff.mpr hr_int⟩ : cylinderSet rLow rHigh) =
        ⟨(r, ((0 : ℝ) : AddCircle (2 * Real.pi))), mem_cylinderSet_iff.mpr hr_int⟩ :=
      Subtype.ext (Prod.ext rfl Real.Angle.coe_zero.symm)
    rw [hv, ← hΨ_lift (r, 0) hr, nominalEnergy_liftToTorsoPhase]
  have hE_cd : ContDiff ℝ 1 (nominalEnergyLift P) :=
    (contDiff_nominalEnergyLift P).of_le (by simp)
  have hcd : ContDiffAt ℝ 1 (fun r : ℝ ↦ nominalEnergyLift P (Ψ_loc (r, 0))) r₀ :=
    hE_cd.contDiffAt.comp r₀
      (((hΨ_cd.contDiffAt (hW_open.mem_nhds hy₀_W)).of_le hn).comp r₀
        (contDiffAt_id.prodMk contDiffAt_const))
  exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt

theorem deriv_radialEnergy_ne_zero {P : Acrobot} {qBar : ℝ}
    {U : TopologicalSpace.Opens TorsoPhase} {rLow rHigh : EReal} {n : ℕ∞ω} (hn : 1 ≤ n)
    {T : U ≃ₘ^n⟮𝓘(ℝ).prod 𝓘(ℝ), 𝓘(ℝ).prod 𝓘(ℝ)⟯ cylinderSet rLow rHigh}
    {f_r f_θ : ℝ → ℝ → ℝ → ℝ}
    (hT_dyn : TransformsConstrainedDynamics P qBar U rLow rHigh T f_r f_θ)
    (hf_r_zero : ∀ r ∈ openRadialInterval rLow rHigh, ∀ θ : ℝ, f_r r θ 0 = 0)
    (hf_θ_pos : ∀ r ∈ openRadialInterval rLow rHigh, ∀ θ : ℝ, 0 < f_θ r θ 0)
    {r₀ : ℝ} (hr₀ : r₀ ∈ openRadialInterval rLow rHigh)
    (hne0 : radialEnergy P T r₀ ≠ 0) (hneRbar : radialEnergy P T r₀ ≠ Rbar P) :
    deriv (radialEnergy P T) r₀ ≠ 0 := by
  intro hderiv0
  obtain ⟨W, W', Ψ_loc, Φ_loc, hW_sub, _, hy₀_W, hW'_open, hΨ_maps, hΦ_maps, _, hΦ_cd,
      hΦΨ_id, hΨΦ_id, hΨ_lift, _⟩ := exists_local_euclidean_lift hn T hr₀ 0
  set x₀ := Ψ_loc (r₀, 0)
  have hx₀_W' : x₀ ∈ W' := hΨ_maps hy₀_W
  have hΦ_at₀ : Φ_loc x₀ = (r₀, 0) := hΦΨ_id (r₀, 0) hy₀_W
  have hEx₀ : nominalEnergyLift P x₀ = radialEnergy P T r₀ := by
    rw [← nominalEnergy_liftToTorsoPhase, hΨ_lift (r₀, 0) hy₀_W]
    exact nominalEnergy_symm_eq_radialEnergy hn hT_dyn hf_r_zero hf_θ_pos hr₀ _
  have hE_eq_on : ∀ x ∈ W',
      nominalEnergyLift P x = radialEnergy P T (Φ_loc x).1 := fun x hx ↦ by
    have hΦx_W : Φ_loc x ∈ W := hΦ_maps hx
    conv_lhs => rw [← hΨΦ_id x hx]
    rw [← nominalEnergy_liftToTorsoPhase, hΨ_lift (Φ_loc x) hΦx_W]
    exact nominalEnergy_symm_eq_radialEnergy hn hT_dyn hf_r_zero hf_θ_pos (hW_sub hΦx_W).1 _
  have hE_diff : DifferentiableAt ℝ (radialEnergy P T) r₀ :=
    ((contDiffOn_radialEnergy hn T).contDiffAt
      ((isOpen_openRadialInterval rLow rHigh).mem_nhds hr₀)).differentiableAt one_ne_zero
  have hE_hd0 : HasDerivAt (radialEnergy P T) 0 r₀ := hderiv0 ▸ hE_diff.hasDerivAt
  have hΦ1_diff : DifferentiableAt ℝ (fun x : ℝ × ℝ ↦ (Φ_loc x).1) x₀ :=
    differentiableAt_fst.comp x₀
      (((hΦ_cd.contDiffAt (hW'_open.mem_nhds hx₀_W')).of_le hn).differentiableAt one_ne_zero)
  have hdir_zero : ∀ {c : ℝ → ℝ × ℝ} {c' : ℝ × ℝ}, c 0 = x₀ → HasDerivAt c c' 0 →
      HasDerivAt (fun t ↦ nominalEnergyLift P (c t)) 0 0 := fun {c} {c'} hc0 hc_d ↦ by
    have hE_at : HasDerivAt (radialEnergy P T) 0 (Φ_loc (c 0)).1 := by
      simpa [hc0, hΦ_at₀] using hE_hd0
    have hΦ_fd : HasFDerivAt (fun x : ℝ × ℝ ↦ (Φ_loc x).1)
        (fderiv ℝ (fun x : ℝ × ℝ ↦ (Φ_loc x).1) x₀) (c 0) := hc0.symm ▸ hΦ1_diff.hasFDerivAt
    have hrhs_d : HasDerivAt (fun t ↦ radialEnergy P T (Φ_loc (c t)).1) 0 0 := by
      simpa [Function.comp_def] using hE_at.comp (0 : ℝ) (hΦ_fd.comp_hasDerivAt (0 : ℝ) hc_d)
    have hev : (fun t ↦ nominalEnergyLift P (c t)) =ᶠ[𝓝 0]
        fun t ↦ radialEnergy P T (Φ_loc (c t)).1 := by
      filter_upwards [hc_d.continuousAt.preimage_mem_nhds
        (hc0.symm ▸ hW'_open.mem_nhds hx₀_W')] with t ht
      exact hE_eq_on (c t) ht
    exact hrhs_d.congr_of_eventuallyEq hev
  have hq_zero : 3 * P.m * P.g * P.l * Real.sin x₀.1 = 0 := by
    have hcq1 : HasDerivAt (fun t : ℝ ↦ x₀.1 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add x₀.1
    have hcos_d : HasDerivAt (fun t ↦ Real.cos (x₀.1 + t)) (-Real.sin x₀.1) 0 := by
      have hc : HasDerivAt Real.cos (-Real.sin x₀.1) (x₀.1 + 0) := by
        simpa only [add_zero] using Real.hasDerivAt_cos x₀.1
      simpa [Function.comp_def] using hc.comp (0 : ℝ) hcq1
    have hlhs : HasDerivAt (fun t ↦ nominalEnergyLift P (x₀.1 + t, x₀.2))
        (3 * P.m * P.g * P.l * Real.sin x₀.1) 0 := by
      simp only [nominalEnergyLift_def]
      exact ((hasDerivAt_const (0 : ℝ) (x₀.2 ^ 2 / (10 * P.m * P.l ^ 2))).add
        (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hcos_d).const_mul
          (3 * P.m * P.g * P.l))).congr_deriv (by ring)
    exact hlhs.unique (hdir_zero (Prod.ext (add_zero _) rfl)
      (hcq1.prodMk (hasDerivAt_const (0 : ℝ) x₀.2)))
  have hp_zero : 2 * x₀.2 / (10 * P.m * P.l ^ 2) = 0 := by
    have hcp2 : HasDerivAt (fun t : ℝ ↦ x₀.2 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add x₀.2
    have hsq : HasDerivAt (fun t ↦ (x₀.2 + t) ^ 2) (2 * x₀.2) 0 := by
      have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * (x₀.2 + 0)) (x₀.2 + 0) := by
        simpa using hasDerivAt_pow 2 (x₀.2 + 0)
      simpa [Function.comp_def, add_zero] using h1.comp (0 : ℝ) hcp2
    have hlhs : HasDerivAt (fun t ↦ nominalEnergyLift P (x₀.1, x₀.2 + t))
        (2 * x₀.2 / (10 * P.m * P.l ^ 2)) 0 := by
      rw [nominalEnergyLift_def]
      exact ((hsq.div_const (10 * P.m * P.l ^ 2)).add
        (hasDerivAt_const (0 : ℝ) (3 * P.m * P.g * P.l * (1 - Real.cos x₀.1)))).congr_deriv
        (by ring)
    exact hlhs.unique (hdir_zero (Prod.ext rfl (add_zero _))
      ((hasDerivAt_const (0 : ℝ) x₀.1).prodMk hcp2))
  have hm := P.hm; have hl := P.hl; have hg := P.hg
  have hsin : Real.sin x₀.1 = 0 := (mul_eq_zero.mp hq_zero).resolve_left (by positivity)
  have hx₀2 : x₀.2 = 0 := by
    have hnum : 2 * x₀.2 = 0 := (div_eq_zero_iff.mp hp_zero).resolve_right (by positivity)
    linarith
  have hcos_sq : Real.cos x₀.1 ^ 2 = 1 := by
    linarith [Real.cos_sq_add_sin_sq x₀.1, show Real.sin x₀.1 ^ 2 = 0 by simp [hsin]]
  rcases sq_eq_one_iff.mp hcos_sq with hcos1 | hcos_neg1
  · apply hne0; rw [← hEx₀, nominalEnergyLift_apply, hx₀2, hcos1]; ring
  · apply hneRbar; rw [← hEx₀, nominalEnergyLift_apply, hx₀2, hcos_neg1, Rbar_apply]; ring

theorem strictMonoOn_of_contDiffOn_deriv_ne_zero {f : ℝ → ℝ} {a b r₁ r₂ : ℝ}
    (hcd : ContDiffOn ℝ 1 f (Icc a b)) (hr₁ : r₁ ∈ Icc a b) (hr₂ : r₂ ∈ Icc a b)
    (hr₁₂ : r₁ < r₂) (hf₁₂ : f r₁ < f r₂)
    (hne : ∀ r ∈ Ioo a b, deriv f r ≠ 0)
    (hderiv_cont : ContinuousOn (deriv f) (Ioo a b)) :
    StrictMonoOn f (Icc a b) := by
  have hint : interior (Icc a b) = Ioo a b := interior_Icc
  have hnot_all_neg : ¬ ∀ r ∈ Ioo a b, deriv f r < 0 := fun hall ↦ by
    have hanti := strictAntiOn_of_deriv_neg (convex_Icc a b) hcd.continuousOn
      (by rw [hint]; exact hall)
    exact lt_asymm hf₁₂ (hanti hr₁ hr₂ hr₁₂)
  push Not at hnot_all_neg
  obtain ⟨r₀, hr₀_mem, hr₀_nonneg⟩ := hnot_all_neg
  have hr₀_pos : 0 < deriv f r₀ := lt_of_le_of_ne hr₀_nonneg (hne r₀ hr₀_mem).symm
  have hall_pos : ∀ r ∈ Ioo a b, 0 < deriv f r := fun r hr ↦
    isPreconnected_Ioo.lt_of_ne hderiv_cont hne ⟨r₀, hr₀_mem, hr₀_pos⟩ hr
  exact strictMonoOn_of_deriv_pos (convex_Icc a b) hcd.continuousOn (by rw [hint]; exact hall_pos)

theorem level_band_properties {P : Acrobot} {qBar R₁ R₂ : ℝ} (hR₁₂ : R₁ < R₂)
    {U : TopologicalSpace.Opens TorsoPhase} {rLow rHigh : EReal} {n : ℕ∞ω} (hn : 1 ≤ n)
    {T : U ≃ₘ^n⟮𝓘(ℝ).prod 𝓘(ℝ), 𝓘(ℝ).prod 𝓘(ℝ)⟯ cylinderSet rLow rHigh}
    {s : ℝ → ℝ} (hs_mem : ∀ R ∈ Icc R₁ R₂, s R ∈ openRadialInterval rLow rHigh)
    (hs_mono : MonotoneOn s (Icc R₁ R₂))
    (hT_level : ∀ R ∈ Icc R₁ R₂,
      Subtype.val '' (T '' {u : U | (u : TorsoPhase) ∈ energyLevel P R}) =
        {v : ℝ × AddCircle (2 * Real.pi) | v ∈ (cylinderSet rLow rHigh : Set _) ∧ v.1 = s R})
    {f_r f_θ : ℝ → ℝ → ℝ → ℝ}
    (hT_dyn : TransformsConstrainedDynamics P qBar U rLow rHigh T f_r f_θ)
    (hf_r_zero : ∀ r ∈ openRadialInterval rLow rHigh, ∀ θ : ℝ, f_r r θ 0 = 0)
    (hf_θ_pos : ∀ r ∈ openRadialInterval rLow rHigh, ∀ θ : ℝ, 0 < f_θ r θ 0) :
    (∀ R ∈ Icc R₁ R₂, radialEnergy P T (s R) = R) ∧
    (∀ R ∈ Icc R₁ R₂, ∀ u : U, (u : TorsoPhase) ∈ energyLevel P R ↔ (T u).1.1 = s R) ∧
    StrictMonoOn s (Icc R₁ R₂) ∧ s R₁ < s R₂ ∧
    (∀ u : U, (u : TorsoPhase) ∈ energyBand P R₁ R₂ → (T u).1.1 ∈ Icc (s R₁) (s R₂)) ∧
    (∀ r ∈ Icc (s R₁) (s R₂), radialEnergy P T r ∈ Icc R₁ R₂ ∧ s (radialEnergy P T r) = r) := by
  have hiff : ∀ R ∈ Icc R₁ R₂, ∀ u : U, (u : TorsoPhase) ∈ energyLevel P R ↔ (T u).1.1 = s R := by
    intro R hR u; have hset := hT_level R hR
    refine ⟨fun hu ↦ ?_, fun hr ↦ ?_⟩
    · have hmem : (T u).1 ∈
          Subtype.val '' (T '' {u' : U | (u' : TorsoPhase) ∈ energyLevel P R}) :=
        ⟨T u, ⟨u, hu, rfl⟩, rfl⟩
      rw [hset] at hmem; exact hmem.2
    · have hmem : (T u).1 ∈ {v : ℝ × AddCircle (2 * Real.pi) |
          v ∈ (cylinderSet rLow rHigh : Set _) ∧ v.1 = s R} := ⟨(T u).2, hr⟩
      rw [← hset] at hmem; obtain ⟨v', ⟨u', hu', hv'⟩, hval⟩ := hmem
      exact (T.injective (hv'.trans (Subtype.ext hval))) ▸ hu'
  have hrad_s : ∀ R ∈ Icc R₁ R₂, radialEnergy P T (s R) = R := fun R hR ↦ by
    let v : cylinderSet rLow rHigh := ⟨(s R, 0), mem_cylinderSet_iff.mpr (hs_mem R hR)⟩
    have hu : (T.symm v).1 ∈ energyLevel P R := by rw [hiff R hR (T.symm v), T.apply_symm_apply]
    exact (nominalEnergy_symm_eq_radialEnergy hn hT_dyn hf_r_zero hf_θ_pos
      (hs_mem R hR) 0).symm.trans (mem_energyLevel_iff.mp hu)
  have hs_strict : StrictMonoOn s (Icc R₁ R₂) := fun a ha b hb hab ↦
    lt_of_le_of_ne (hs_mono ha hb hab.le) fun heq ↦
      hab.ne (by rw [← hrad_s a ha, ← hrad_s b hb, heq])
  have hs12 : s R₁ < s R₂ := hs_strict ⟨le_rfl, hR₁₂.le⟩ ⟨hR₁₂.le, le_rfl⟩ hR₁₂
  have hband : ∀ u : U, (u : TorsoPhase) ∈ energyBand P R₁ R₂ →
      (T u).1.1 ∈ Icc (s R₁) (s R₂) := fun u hu ↦ by
    have hR : nominalEnergy P u.1 ∈ Icc R₁ R₂ := mem_energyBand_iff.mp hu
    rw [(hiff _ hR u).mp (mem_energyLevel_iff.mpr rfl)]
    exact ⟨hs_mono ⟨le_rfl, hR₁₂.le⟩ hR hR.1, hs_mono hR ⟨hR₁₂.le, le_rfl⟩ hR.2⟩
  have hIcc_sub : Icc (s R₁) (s R₂) ⊆ openRadialInterval rLow rHigh :=
    (ordConnected_openRadialInterval rLow rHigh).out
      (hs_mem R₁ ⟨le_rfl, hR₁₂.le⟩) (hs_mem R₂ ⟨hR₁₂.le, le_rfl⟩)
  have hE_cont : ContinuousOn (radialEnergy P T) (openRadialInterval rLow rHigh) :=
    (contDiffOn_radialEnergy hn T).continuousOn
  have hinv : ∀ r ∈ Icc (s R₁) (s R₂),
      radialEnergy P T r ∈ Icc R₁ R₂ ∧ s (radialEnergy P T r) = r := fun r hr ↦ by
    have hER₁ : radialEnergy P T (s R₁) = R₁ := hrad_s R₁ ⟨le_rfl, hR₁₂.le⟩
    have hER₂ : radialEnergy P T (s R₂) = R₂ := hrad_s R₂ ⟨hR₁₂.le, le_rfl⟩
    have hhit : ∀ {r' R : ℝ}, R ∈ Icc R₁ R₂ → r' ∈ Icc (s R₁) (s R₂) →
        radialEnergy P T r' = R → r' = s R := fun {r' R} hR hr' hEq ↦ by
      have hr'_int : r' ∈ openRadialInterval rLow rHigh := hIcc_sub hr'
      let v' : cylinderSet rLow rHigh := ⟨(r', 0), mem_cylinderSet_iff.mpr hr'_int⟩
      have hu' : (T.symm v').1 ∈ energyLevel P R := by
        rw [mem_energyLevel_iff,
          nominalEnergy_symm_eq_radialEnergy hn hT_dyn hf_r_zero hf_θ_pos hr'_int 0, hEq]
      have h1 := (hiff R hR (T.symm v')).mp hu'; rwa [T.apply_symm_apply] at h1
    have hge : R₁ ≤ radialEnergy P T r := by
      by_contra hlt; push Not at hlt
      obtain ⟨r', hr'_mem, hr'_eq⟩ := intermediate_value_Icc hr.2
        (hE_cont.mono fun x hx ↦ hIcc_sub ⟨hr.1.trans hx.1, hx.2⟩) ⟨hlt.le, hER₂.symm ▸ hR₁₂.le⟩
      have hreq : r = s R₁ := le_antisymm
        (by linarith [hr'_mem.1, hhit ⟨le_rfl, hR₁₂.le⟩ ⟨hr.1.trans hr'_mem.1, hr'_mem.2⟩ hr'_eq])
        hr.1
      rw [hreq, hER₁] at hlt; exact lt_irrefl _ hlt
    have hle : radialEnergy P T r ≤ R₂ := by
      by_contra hgt; push Not at hgt
      obtain ⟨r', hr'_mem, hr'_eq⟩ := intermediate_value_Icc hr.1
        (hE_cont.mono fun x hx ↦ hIcc_sub ⟨hx.1, hx.2.trans hr.2⟩) ⟨hER₁.symm ▸ hR₁₂.le, hgt.le⟩
      have hreq : r = s R₂ := le_antisymm hr.2
        (by linarith [hr'_mem.2, hhit ⟨hR₁₂.le, le_rfl⟩ ⟨hr'_mem.1, hr'_mem.2.trans hr.2⟩ hr'_eq])
      rw [hreq, hER₂] at hgt; exact lt_irrefl _ hgt
    exact ⟨⟨hge, hle⟩, (hhit ⟨hge, hle⟩ hr rfl).symm⟩
  exact ⟨hrad_s, hiff, hs_strict, hs12, hband, hinv⟩

/-! ### 4. Connected Energy Components, Smooth Section Angle Lift, and Discrete Crossings -/

theorem isConnected_addCircle : IsConnected (univ : Set (AddCircle (2 * Real.pi))) := by
  rw [← image_univ_of_surjective QuotientAddGroup.mk_surjective]
  exact isConnected_univ.image _ Real.Angle.continuous_coe.continuousOn

theorem circleImage_eq_of_isConnected {P : Acrobot} {qBar : ℝ}
    {U : TopologicalSpace.Opens TorsoPhase} {rLow rHigh : EReal} {n : ℕ∞ω} (hn : 1 ≤ n)
    {T : U ≃ₘ^n⟮𝓘(ℝ).prod 𝓘(ℝ), 𝓘(ℝ).prod 𝓘(ℝ)⟯ cylinderSet rLow rHigh}
    {f_r f_θ : ℝ → ℝ → ℝ → ℝ}
    (hT_dyn : TransformsConstrainedDynamics P qBar U rLow rHigh T f_r f_θ)
    (hf_r_zero : ∀ r ∈ openRadialInterval rLow rHigh, ∀ θ : ℝ, f_r r θ 0 = 0)
    (hf_θ_pos : ∀ r ∈ openRadialInterval rLow rHigh, ∀ θ : ℝ, 0 < f_θ r θ 0)
    {J : Set ℝ} (hJ_open : IsOpen J) (hJ_sub : J ⊆ openRadialInterval rLow rHigh)
    (hE_inj : InjOn (radialEnergy P T) J) {r : ℝ} (hr : r ∈ J)
    {S : Set TorsoPhase} (hS_conn : IsConnected S)
    (hS_level : S ⊆ energyLevel P (radialEnergy P T r))
    (hC_sub : (fun Θ : AddCircle (2 * Real.pi) ↦
      (T.symm ⟨(r, Θ), mem_cylinderSet_iff.mpr (hJ_sub hr)⟩).1) '' univ ⊆ S) :
    (fun Θ : AddCircle (2 * Real.pi) ↦
      (T.symm ⟨(r, Θ), mem_cylinderSet_iff.mpr (hJ_sub hr)⟩).1) '' univ = S := by
  classical
  set C := (fun Θ : AddCircle (2 * Real.pi) ↦
    (T.symm ⟨(r, Θ), mem_cylinderSet_iff.mpr (hJ_sub hr)⟩).1) '' univ
  have hC_closed : IsClosed C :=
    (isCompact_univ.image (continuous_subtype_val.comp (T.symm.continuous.comp
      ((continuous_const.prodMk continuous_id).subtype_mk _)))).isClosed
  obtain ⟨W_amb, hW_amb_open, hW_amb_eq⟩ := isOpen_induced_iff.mp
    (hJ_open.preimage (continuous_fst.comp (continuous_subtype_val.comp T.continuous)))
  let O_r : Set TorsoPhase := W_amb ∩ (U : Set TorsoPhase)
  have hO_open : IsOpen O_r := hW_amb_open.inter U.isOpen
  have hO_iff : ∀ x : TorsoPhase, x ∈ O_r ↔ ∃ hx : x ∈ U, (T ⟨x, hx⟩).1.1 ∈ J := fun x ↦
    ⟨fun ⟨hxW, hxU⟩ ↦ ⟨hxU, (congrArg (fun S : Set U ↦ (⟨x, hxU⟩ : U) ∈ S) hW_amb_eq).mp hxW⟩,
     fun ⟨hxU, hxJ⟩ ↦ ⟨(congrArg (fun S : Set U ↦ (⟨x, hxU⟩ : U) ∈ S) hW_amb_eq).mpr hxJ, hxU⟩⟩
  have hC_sub_O : C ⊆ O_r := by
    rintro _ ⟨Θ, _, rfl⟩
    rw [hO_iff]; refine ⟨(T.symm _).2, ?_⟩; rw [Subtype.eta, T.apply_symm_apply]; exact hr
  have hSO_sub_C : S ∩ O_r ⊆ C := by
    rintro x ⟨hxS, hxO⟩
    obtain ⟨hxU, hr'_mem⟩ := (hO_iff x).mp hxO
    set u : U := ⟨x, hxU⟩
    set r' := (T u).1.1
    have hr'_int : r' ∈ openRadialInterval rLow rHigh := hJ_sub hr'_mem
    have hEx : nominalEnergy P x = radialEnergy P T r' := by
      let v' : cylinderSet rLow rHigh := ⟨(r', (T u).1.2), mem_cylinderSet_iff.mpr hr'_int⟩
      have hv : v' = T u := Subtype.ext (Prod.ext rfl rfl)
      have hx_eq : x = (T.symm v').1 := by rw [hv, T.symm_apply_apply]
      rw [hx_eq]; exact nominalEnergy_symm_eq_radialEnergy hn hT_dyn hf_r_zero hf_θ_pos hr'_int _
    have hr'_eq : r' = r :=
      hE_inj hr'_mem hr (hEx.symm.trans (mem_energyLevel_iff.mp (hS_level hxS)))
    refine ⟨(T u).1.2, mem_univ _, ?_⟩
    have hv_eq : (⟨(r, (T u).1.2), mem_cylinderSet_iff.mpr (hJ_sub hr)⟩ :
        cylinderSet rLow rHigh) = T u := Subtype.ext (Prod.ext hr'_eq.symm rfl)
    dsimp only; rw [hv_eq, T.symm_apply_apply]
  refine Subset.antisymm hC_sub fun x hxS ↦ ?_
  by_contra hxC
  have hx0_C : (T.symm ⟨(r, 0), mem_cylinderSet_iff.mpr (hJ_sub hr)⟩).1 ∈ C :=
    ⟨0, mem_univ _, rfl⟩
  obtain ⟨y, hyS, hyO, hyC⟩ := hS_conn.2 O_r Cᶜ hO_open hC_closed.isOpen_compl
    (fun y _ ↦ if hy : y ∈ C then Or.inl (hC_sub_O hy) else Or.inr hy)
    ⟨_, hC_sub hx0_C, hC_sub_O hx0_C⟩ ⟨x, hxS, hxC⟩
  exact hyC (hSO_sub_C ⟨hyS, hyO⟩)

theorem isConnected_energyLevel_osc (P : Acrobot) {R : ℝ} (hR_pos : 0 < R)
    (hR_lt : R < Rbar P) :
    let q_R := Real.arccos (1 - R / (3 * P.m * P.g * P.l))
    IsConnected (energyLevel P R) ∧
    liftToTorsoPhase (q_R, 0) ∈ energyLevel P R ∩ poincareOsc P ∧
    (∀ x ∈ energyLevel P R, x ∈ poincareOsc P ↔ x = liftToTorsoPhase (q_R, 0)) := by
  intro q_R; have hm := P.hm; have hl := P.hl; have hg := P.hg
  have h3mgl : 0 < 3 * P.m * P.g * P.l := by positivity
  have h10ml2 : 0 < 10 * P.m * P.l ^ 2 := by positivity
  set c := 1 - R / (3 * P.m * P.g * P.l)
  have hc_lt1 : c < 1 := by dsimp [c]; linarith [div_pos hR_pos h3mgl]
  have hc_gt_neg1 : -1 < c := by
    dsimp [c]
    have hdiv : R / (3 * P.m * P.g * P.l) < 2 := by
      rw [div_lt_iff₀ h3mgl]; rw [Rbar_apply] at hR_lt; linarith
    linarith
  have hqR_pos : 0 < q_R := Real.arccos_pos.mpr hc_lt1
  have hqR_lt_pi : q_R < Real.pi := Real.arccos_lt_pi.mpr hc_gt_neg1
  have hcos_qR : Real.cos q_R = c := Real.cos_arccos hc_gt_neg1.le hc_lt1.le
  let rad : ℝ → ℝ := fun q ↦ 10 * P.m * P.l ^ 2 * (R - 3 * P.m * P.g * P.l * (1 - Real.cos q))
  let γp : ℝ → TorsoPhase := fun q ↦ ((q : AddCircle (2 * Real.pi)), Real.sqrt (rad q))
  let γn : ℝ → TorsoPhase := fun q ↦ ((q : AddCircle (2 * Real.pi)), -Real.sqrt (rad q))
  have hrad_cont : Continuous rad :=
    continuous_const.mul (continuous_const.sub (continuous_const.mul
      (continuous_const.sub Real.continuous_cos)))
  have hrad_nonneg : ∀ q ∈ Icc (-q_R) q_R, 0 ≤ rad q := fun q hq ↦ by
    have hcos_ge : c ≤ Real.cos q := by
      rw [← Real.cos_abs, ← hcos_qR]
      exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg q, (abs_le.mpr hq).trans hqR_lt_pi.le⟩
        ⟨hqR_pos.le, hqR_lt_pi.le⟩ (abs_le.mpr hq)
    have hsub : 3 * P.m * P.g * P.l * (1 - Real.cos q) ≤ R := by
      have h2 := mul_le_mul_of_nonneg_left (show 1 - Real.cos q ≤ R / (3 * P.m * P.g * P.l) by
        dsimp [c] at hcos_ge; linarith) h3mgl.le
      rwa [mul_div_cancel₀ _ h3mgl.ne'] at h2
    exact mul_nonneg h10ml2.le (sub_nonneg.mpr hsub)
  have hlevel_eq : energyLevel P R = γp '' Icc (-q_R) q_R ∪ γn '' Icc (-q_R) q_R := by
    ext x; constructor
    · intro hx; set q := angleToReal x.1
      have hEx : x.2 ^ 2 / (10 * P.m * P.l ^ 2) + 3 * P.m * P.g * P.l * (1 - Real.cos q) = R := by
        simpa [q, mem_energyLevel_iff, nominalEnergy_apply, cos_angleToReal] using hx
      have hpot_le : 3 * P.m * P.g * P.l * (1 - Real.cos q) ≤ R := by
        linarith [div_nonneg (sq_nonneg x.2) h10ml2.le]
      have hcos_ge : c ≤ Real.cos q := by
        dsimp [c]; rw [sub_le_comm, le_div_iff₀ h3mgl, mul_comm]; exact hpot_le
      have habs_lt_pi : |q| < Real.pi := abs_lt.mpr ⟨(angleToReal_mem_Ioc x.1).1,
        lt_of_le_of_ne (angleToReal_mem_Ioc x.1).2 fun hpi ↦ by
          rw [hpi, Real.cos_pi] at hcos_ge; linarith⟩
      have habs_le_qR : |q| ≤ q_R := by
        by_contra hgt; push Not at hgt
        have hlt := Real.strictAntiOn_cos ⟨hqR_pos.le, hqR_lt_pi.le⟩
          ⟨abs_nonneg q, habs_lt_pi.le⟩ hgt
        rw [Real.cos_abs, hcos_qR] at hlt; linarith
      have hp_sq : x.2 ^ 2 = rad q := by dsimp [rad]; field_simp [h10ml2.ne'] at hEx; linarith
      have habs_p : |x.2| = Real.sqrt (rad q) := by rw [← Real.sqrt_sq_eq_abs, hp_sq]
      rcases le_or_gt 0 x.2 with hp0 | hp0
      · left; exact ⟨q, abs_le.mp habs_le_qR, Prod.ext (coe_angleToReal x.1)
          (by rw [abs_of_nonneg hp0] at habs_p; exact habs_p.symm)⟩
      · right; exact ⟨q, abs_le.mp habs_le_qR, Prod.ext (coe_angleToReal x.1)
          (by rw [abs_of_neg hp0] at habs_p; linarith)⟩
    · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) <;>
      · rw [mem_energyLevel_iff, nominalEnergy_apply]; dsimp only [γp, γn]
        first | rw [Real.sq_sqrt (hrad_nonneg q hq), angleCos_coe]
              | rw [neg_sq, Real.sq_sqrt (hrad_nonneg q hq), angleCos_coe]
        dsimp [rad]; field_simp [h10ml2.ne']; ring
  have hrad_qR : rad q_R = 0 := by
    dsimp [rad]; rw [hcos_qR]; dsimp [c]; field_simp [h3mgl.ne']; ring
  have hconn : IsConnected (energyLevel P R) := by
    rw [hlevel_eq]
    exact IsConnected.union ⟨γp q_R, ⟨q_R, ⟨by linarith, le_rfl⟩, rfl⟩,
        ⟨q_R, ⟨by linarith, le_rfl⟩, by dsimp [γp, γn]; rw [hrad_qR, Real.sqrt_zero, neg_zero]⟩⟩
      ((isConnected_Icc (by linarith)).image γp
        (Real.Angle.continuous_coe.prodMk (Real.continuous_sqrt.comp hrad_cont)).continuousOn)
      ((isConnected_Icc (by linarith)).image γn
        (Real.Angle.continuous_coe.prodMk (Real.continuous_sqrt.comp hrad_cont).neg).continuousOn)
  have hx0_level : liftToTorsoPhase (q_R, 0) ∈ energyLevel P R := by
    rw [mem_energyLevel_iff, nominalEnergy_liftToTorsoPhase, nominalEnergyLift_apply, hcos_qR]
    dsimp [c]; field_simp [h3mgl.ne']; ring
  have htoReal_qR : angleToReal (q_R : AddCircle (2 * Real.pi)) = q_R :=
    angleToReal_coe_eq_self_iff.mpr ⟨by linarith [Real.pi_pos], hqR_lt_pi.le⟩
  have hx0_osc : liftToTorsoPhase (q_R, 0) ∈ poincareOsc P := by
    rw [mem_poincareOsc_iff]
    refine ⟨(mem_energyLevel_iff.mp hx0_level).symm ▸ hR_lt, ?_, by simp [liftToTorsoPhase_apply]⟩
    rw [liftToTorsoPhase_apply, htoReal_qR]; exact hqR_pos
  refine ⟨hconn, ⟨hx0_level, hx0_osc⟩, fun x hx ↦ ⟨fun hx_p ↦ ?_, fun h ↦ h ▸ hx0_osc⟩⟩
  rw [mem_poincareOsc_iff] at hx_p
  have hq_Ioo := angleToReal_mem_Ioo_of_mem_poincareOsc (mem_poincareOsc_iff.mpr hx_p)
  have hEx := mem_energyLevel_iff.mp hx
  rw [nominalEnergy_apply, hx_p.2.2, zero_pow two_ne_zero, zero_div, zero_add,
    ← cos_angleToReal] at hEx
  have hcos_eq : Real.cos (angleToReal x.1) = c := by
    dsimp [c]; field_simp [h3mgl.ne'] at hEx ⊢; linarith
  have hq_eq : angleToReal x.1 = q_R := by
    rw [← Real.arccos_cos hq_Ioo.1.le hq_Ioo.2.le, hcos_eq]
  rw [liftToTorsoPhase_apply]
  exact Prod.ext (by rw [← coe_angleToReal x.1, hq_eq]) hx_p.2.2

theorem isConnected_energyLevel_rot_sign (P : Acrobot) {R σ : ℝ} (hR_gt : Rbar P < R)
    (hσ : σ ^ 2 = 1) :
    let p_R := σ * Real.sqrt (10 * P.m * P.l ^ 2 * R)
    IsConnected {x ∈ energyLevel P R | 0 < σ * x.2} ∧
    liftToTorsoPhase (0, p_R) ∈ {x ∈ energyLevel P R | 0 < σ * x.2} ∩ poincareRot P ∧
    (∀ x ∈ {x ∈ energyLevel P R | 0 < σ * x.2},
      x ∈ poincareRot P ↔ x = liftToTorsoPhase (0, p_R)) := by
  intro p_R; have hm := P.hm; have hl := P.hl; have hg := P.hg
  have h10ml2 : 0 < 10 * P.m * P.l ^ 2 := by positivity
  let rad : AddCircle (2 * Real.pi) → ℝ := fun Θ ↦
    10 * P.m * P.l ^ 2 * (R - 3 * P.m * P.g * P.l * (1 - angleCos Θ))
  have hrad_pos : ∀ Θ, 0 < rad Θ := fun Θ ↦ by
    have hc : -1 ≤ angleCos Θ := (abs_le.mp (abs_angleCos_le_one Θ)).1
    have hsub : 3 * P.m * P.g * P.l * (1 - angleCos Θ) ≤ Rbar P := by
      rw [Rbar_apply]; nlinarith [mul_pos (mul_pos hm hg) hl]
    exact mul_pos h10ml2 (by linarith)
  let γ : AddCircle (2 * Real.pi) → TorsoPhase := fun Θ ↦ (Θ, σ * Real.sqrt (rad Θ))
  have hγ_cont : Continuous γ :=
    continuous_id.prodMk (continuous_const.mul
      (Real.continuous_sqrt.comp (continuous_const.mul (continuous_const.sub
        (continuous_const.mul (continuous_const.sub continuous_angleCos))))))
  have hset_eq : {x ∈ energyLevel P R | 0 < σ * x.2} = γ '' univ := by
    ext x; constructor
    · rintro ⟨hxE, hxσ⟩; refine ⟨x.1, mem_univ _, Prod.ext rfl ?_⟩
      dsimp only [γ]; rw [mem_energyLevel_iff, nominalEnergy_apply] at hxE
      have hp_sq : x.2 ^ 2 = rad x.1 := by dsimp [rad]; field_simp [h10ml2.ne'] at hxE; linarith
      have hσx : σ * x.2 = Real.sqrt (rad x.1) := by
        rw [← Real.sqrt_sq hxσ.le, mul_pow, hσ, one_mul, hp_sq]
      calc σ * Real.sqrt (rad x.1) = σ * (σ * x.2) := by rw [hσx]
        _ = σ ^ 2 * x.2 := by ring
        _ = x.2 := by rw [hσ, one_mul]
    · rintro ⟨Θ, _, rfl⟩; refine ⟨?_, ?_⟩
      · rw [mem_energyLevel_iff, nominalEnergy_apply]; dsimp only [γ]
        rw [mul_pow, hσ, one_mul, Real.sq_sqrt (hrad_pos Θ).le]
        dsimp [rad]; field_simp [h10ml2.ne']; ring
      · dsimp only [γ]; rw [← mul_assoc, ← sq, hσ, one_mul]; exact Real.sqrt_pos.mpr (hrad_pos Θ)
  have hconn : IsConnected {x ∈ energyLevel P R | 0 < σ * x.2} := by
    rw [hset_eq]; exact isConnected_addCircle.image γ hγ_cont.continuousOn
  have hx0_mem : liftToTorsoPhase (0, p_R) ∈ {x ∈ energyLevel P R | 0 < σ * x.2} := by
    rw [hset_eq]; refine ⟨0, mem_univ _, ?_⟩
    rw [liftToTorsoPhase_apply]; ext
    · exact Real.Angle.coe_zero
    · dsimp [γ, rad, p_R]; rw [angleCos_zero, sub_self, mul_zero, sub_zero]
  have hx0_rot : liftToTorsoPhase (0, p_R) ∈ poincareRot P := by
    rw [mem_poincareRot_iff]
    exact ⟨(mem_energyLevel_iff.mp hx0_mem.1).symm ▸ hR_gt, by simp [liftToTorsoPhase_apply]⟩
  refine ⟨hconn, ⟨hx0_mem, hx0_rot⟩, fun x hx ↦ ⟨fun hx_r ↦ ?_, fun h ↦ h ▸ hx0_rot⟩⟩
  rw [hset_eq] at hx; obtain ⟨Θ, _, rfl⟩ := hx
  have hΘ0 : Θ = 0 := (mem_poincareRot_iff.mp hx_r).2
  subst hΘ0; rw [liftToTorsoPhase_apply]; ext
  · exact Real.Angle.coe_zero.symm
  · dsimp [γ, rad, p_R]; rw [angleCos_zero, sub_self, mul_zero, sub_zero]

theorem exists_lifted_section_angle {U : TopologicalSpace.Opens TorsoPhase}
    {rLow rHigh : EReal} {n : ℕ∞ω} (hn : 1 ≤ n)
    (T : U ≃ₘ^n⟮𝓘(ℝ).prod 𝓘(ℝ), 𝓘(ℝ).prod 𝓘(ℝ)⟯ cylinderSet rLow rHigh)
    {a b α β r_ref : ℝ} (haα : a < α) (hαr : α < r_ref) (hrβ : r_ref < β) (hβb : β < b)
    (hab_sub : Icc a b ⊆ openRadialInterval rLow rHigh)
    {ξ : ℝ → ℝ × ℝ} (hξ_cd : ContDiffOn ℝ 1 ξ (Ioo a b))
    (hξ_mem : ∀ r (hr : r ∈ Ioo a b),
      liftToTorsoPhase (ξ r) ∈
        (fun Θ : AddCircle (2 * Real.pi) ↦
          (T.symm ⟨(r, Θ), mem_cylinderSet_iff.mpr (hab_sub ⟨hr.1.le, hr.2.le⟩)⟩).1) '' univ) :
    ∃ (θTilde ω_ext : ℝ → ℝ),
      Continuous ω_ext ∧ (∀ r : ℝ, HasDerivAt θTilde (ω_ext r) r) ∧
      (∀ r (hr : r ∈ Ioo α β) (θ : ℝ),
        (T.symm ⟨(r, (θ : AddCircle (2 * Real.pi))),
          mem_cylinderSet_iff.mpr (hab_sub ⟨(haα.trans hr.1).le, (hr.2.trans hβb).le⟩)⟩).1 =
          liftToTorsoPhase (ξ r) ↔
        ∃ k : ℤ, θ - θTilde r = k * (2 * Real.pi)) := by
  classical
  have hαβ : α < β := hαr.trans hrβ
  have hr_ref_ab : r_ref ∈ Ioo a b := ⟨haα.trans hαr, hrβ.trans hβb⟩
  have hξ_in_U : ∀ r ∈ Ioo a b, liftToTorsoPhase (ξ r) ∈ U := fun r hr ↦ by
    obtain ⟨Θ, _, hΘ⟩ := hξ_mem r hr; rw [← hΘ]; exact (T.symm _).2
  let u₀ : U := ⟨liftToTorsoPhase (ξ r_ref), hξ_in_U r_ref hr_ref_ab⟩
  let uSec : ℝ → U :=
    fun r ↦ if hr : r ∈ Ioo a b then ⟨liftToTorsoPhase (ξ r), hξ_in_U r hr⟩ else u₀
  let ΘSec : ℝ → AddCircle (2 * Real.pi) := fun r ↦ (T (uSec r)).1.2
  have huSec_cmd : ∀ r ∈ Ioo a b, ContMDiffAt 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) 1 uSec r := fun r hr ↦ by
    change ChartedSpace.LiftPropWithinAt (ContDiffWithinAtProp 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) 1)
      uSec univ r
    rw [← ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff]
    have hξ_cmd : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) (1 : ℕ∞ω) ξ r :=
      (hξ_cd.contDiffAt (isOpen_Ioo.mem_nhds hr)).contMDiffAt
    refine (contMDiff_liftToTorsoPhase.contMDiffAt.comp r hξ_cmd).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hr] with r' hr'
    change (uSec r').1 = liftToTorsoPhase (ξ r'); dsimp only [uSec]; rw [dite_eq_left hr']
  have hTΘ_cmd : ∀ r ∈ Ioo a b, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) 1 ΘSec r := fun r hr ↦
    (contMDiff_snd.comp contMDiff_subtype_val).contMDiffAt.comp r
      ((T.contMDiff.of_le hn).contMDiffAt.comp r (huSec_cmd r hr))
  have hΘ_contOn : ContinuousOn ΘSec (Ioo a b) :=
    fun r hr ↦ (hTΘ_cmd r hr).continuousAt.continuousWithinAt
  let angDeriv : ℝ → ℝ := fun r ↦ (mfderiv 𝓘(ℝ) 𝓘(ℝ) ΘSec r : ℝ →L[ℝ] ℝ) (1 : ℝ)
  have hchart_loc : ∀ r₀ ∈ Ioo a b,
      let c := extChartAt 𝓘(ℝ) (ΘSec r₀)
      let V := Ioo a b ∩ ΘSec ⁻¹' c.source
      IsOpen V ∧ r₀ ∈ V ∧
      (∀ r ∈ V, ((c (ΘSec r) : ℝ) : AddCircle (2 * Real.pi)) = ΘSec r ∧
        HasDerivAt (c ∘ ΘSec) (angDeriv r) r) ∧ ContinuousAt angDeriv r₀ := fun r₀ hr₀ ↦ by
    intro c V
    have hV_open : IsOpen V :=
      hΘ_contOn.isOpen_inter_preimage isOpen_Ioo
        (by rw [extChartAt_source]; exact (chartAt ℝ (ΘSec r₀)).open_source)
    have hr₀_V : r₀ ∈ V := ⟨hr₀, mem_extChartAt_source (ΘSec r₀)⟩
    have hcΘ_cd : ∀ r ∈ V, ContDiffAt ℝ 1 (c ∘ ΘSec) r := fun r hr ↦ by
      have hr_ch : ΘSec r ∈ (chartAt ℝ (ΘSec r₀)).source := by
        simpa [c, extChartAt_source] using hr.2
      exact contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_extChartAt' (n := 1) hr_ch).comp r (hTΘ_cmd r hr.1))
    have hcΘ_hd : ∀ r ∈ V, HasDerivAt (c ∘ ΘSec) (angDeriv r) r := fun r hr ↦ by
      have hΘ_md : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) ΘSec r :=
        (hTΘ_cmd r hr.1).mdifferentiableAt one_ne_zero
      have hmf1 := (hasMFDerivAt_extChartAt_addCircle (ΘSec r₀) (ΘSec r) hr.2).comp r
        hΘ_md.hasMFDerivAt
      have hdiff : DifferentiableAt ℝ (c ∘ ΘSec) r := (hcΘ_cd r hr).differentiableAt one_ne_zero
      have heq1 := DFunLike.congr_fun
        (hdiff.hasFDerivAt.hasMFDerivAt.mfderiv.symm.trans hmf1.mfderiv) (1 : ℝ)
      change fderiv ℝ (c ∘ ΘSec) r 1 = angDeriv r at heq1
      rw [fderiv_eq_smul_deriv, smul_eq_mul, one_mul] at heq1
      exact heq1 ▸ hdiff.hasDerivAt
    have hcΘ_cdOn : ContDiffOn ℝ 1 (c ∘ ΘSec) V := fun r hr ↦ (hcΘ_cd r hr).contDiffWithinAt
    have hfd_cont : ContinuousOn (fun r ↦ fderiv ℝ (c ∘ ΘSec) r 1) V :=
      (hcΘ_cdOn.continuousOn_fderiv_of_isOpen hV_open le_rfl).clm_apply continuousOn_const
    have hω_ev : angDeriv =ᶠ[𝓝 r₀] fun r ↦ fderiv ℝ (c ∘ ΘSec) r 1 := by
      filter_upwards [hV_open.mem_nhds hr₀_V] with r hr
      rw [fderiv_eq_smul_deriv, smul_eq_mul, one_mul, (hcΘ_hd r hr).deriv]
    exact ⟨hV_open, hr₀_V,
      fun r hr ↦ ⟨AddCircle.coe_extChartAt_apply (ΘSec r₀) hr.2, hcΘ_hd r hr⟩,
      (hfd_cont.continuousAt (hV_open.mem_nhds hr₀_V)).congr hω_ev.symm⟩
  have hω_contOn : ContinuousOn angDeriv (Ioo a b) :=
    fun r₀ hr₀ ↦ (hchart_loc r₀ hr₀).2.2.2.continuousWithinAt
  let clamp : ℝ → ℝ := fun r ↦ max α (min β r)
  let angDerivExt : ℝ → ℝ := fun r ↦ angDeriv (clamp r)
  have hω_ext_cont : Continuous angDerivExt := hω_contOn.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id))
    fun r ↦ ⟨lt_of_lt_of_le haα (le_max_left α (min β r)),
      lt_of_le_of_lt (max_le hαβ.le (min_le_left β r)) hβb⟩
  let θTilde : ℝ → ℝ := fun r ↦ angleToReal (ΘSec r_ref) + ∫ ρ in r_ref..r, angDerivExt ρ
  have hθTilde_hd : ∀ r : ℝ, HasDerivAt θTilde (angDerivExt r) r := fun r ↦ by
    have hint := intervalIntegral.integral_hasDerivAt_right
      (hω_ext_cont.intervalIntegrable r_ref r)
      hω_ext_cont.stronglyMeasurable.stronglyMeasurableAtFilter hω_ext_cont.continuousAt
    simpa [θTilde] using hint.const_add (angleToReal (ΘSec r_ref))
  let S_ang : Set (Ioo α β) :=
    {r : Ioo α β | ((θTilde r.1 : ℝ) : Real.Angle) = ΘSec r.1}
  have hr_ref_mem : (⟨r_ref, ⟨hαr, hrβ⟩⟩ : Ioo α β) ∈ S_ang := by
    change ((θTilde r_ref : ℝ) : AddCircle (2 * Real.pi)) = ΘSec r_ref
    dsimp only [θTilde]; rw [intervalIntegral.integral_same, add_zero, coe_angleToReal]
  have hS_closed : IsClosed S_ang :=
    isClosed_eq (Real.Angle.continuous_coe.comp
      ((continuous_iff_continuousAt.mpr fun x ↦ (hθTilde_hd x).continuousAt).comp
        continuous_subtype_val))
      (continuousOn_iff_continuous_domRestrict.mp
        (hΘ_contOn.mono fun r (hr : r ∈ Ioo α β) ↦ ⟨haα.trans hr.1, hr.2.trans hβb⟩))
  have hS_open : IsOpen S_ang := by
    rw [Metric.isOpen_iff]; intro r₀ hr₀
    obtain ⟨hV_open, hr₀_V, hV_prop, _⟩ := hchart_loc r₀.1 ⟨haα.trans r₀.2.1, r₀.2.2.trans hβb⟩
    set c := extChartAt 𝓘(ℝ) (ΘSec r₀.1)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (isOpen_Ioo.mem_nhds r₀.2) (hV_open.mem_nhds hr₀_V))
    refine ⟨ε, hε, fun r₁ hr₁ ↦ ?_⟩
    have hI_sub : Ioo (r₀.1 - ε) (r₀.1 + ε) ⊆ Ioo α β ∩ (Ioo a b ∩ ΘSec ⁻¹' c.source) := by
      simpa [Real.ball_eq_Ioo] using hball
    let d : ℝ → ℝ := fun r ↦ θTilde r - c (ΘSec r)
    have hd_zero : ∀ r ∈ Ioo (r₀.1 - ε) (r₀.1 + ε), HasDerivAt d 0 r := fun r hr ↦ by
      obtain ⟨hr_αβ, hr_V⟩ := hI_sub hr
      have hωeq : angDerivExt r = angDeriv r := by
        dsimp only [angDerivExt, clamp]; rw [min_eq_right hr_αβ.2.le, max_eq_right hr_αβ.1.le]
      have hd1 := (hωeq ▸ hθTilde_hd r).sub (hV_prop r hr_V).2
      change HasDerivAt d (angDeriv r - angDeriv r) r at hd1
      rwa [sub_self] at hd1
    have hr₀_I : r₀.1 ∈ Ioo (r₀.1 - ε) (r₀.1 + ε) := ⟨by linarith [hε], by linarith [hε]⟩
    have hr₁_I : r₁.1 ∈ Ioo (r₀.1 - ε) (r₀.1 + ε) := by
      have hdist : |r₁.1 - r₀.1| < ε := by simpa [Subtype.dist_eq, Real.dist_eq] using hr₁
      exact ⟨by linarith [(abs_lt.mp hdist).1], by linarith [(abs_lt.mp hdist).2]⟩
    have hd_eq : d r₁.1 = d r₀.1 := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun r hr ↦ (hd_zero r hr).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ (hd_zero r hr).deriv) hr₁_I hr₀_I
    have hc_r₁ := (hV_prop r₁.1 (hI_sub hr₁_I).2).1
    have hc_r₀ := (hV_prop r₀.1 hr₀_V).1
    have hr₀_eq : ((θTilde r₀.1 : ℝ) : AddCircle (2 * Real.pi)) = ΘSec r₀.1 := hr₀
    change ((θTilde r₁.1 : ℝ) : AddCircle (2 * Real.pi)) = ΘSec r₁.1
    rw [show θTilde r₁.1 = (θTilde r₀.1 - c (ΘSec r₀.1)) + c (ΘSec r₁.1) by
      dsimp [d] at hd_eq; linarith, AddCircle.coe_add (2 * Real.pi),
      AddCircle.coe_sub (2 * Real.pi), hc_r₁, hc_r₀, hr₀_eq, sub_self, zero_add]
  have hconn : PreconnectedSpace (Ioo α β) := Subtype.preconnectedSpace isPreconnected_Ioo
  have hS_univ : S_ang = univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨_, hr_ref_mem⟩
  refine ⟨θTilde, angDerivExt, hω_ext_cont, hθTilde_hd, fun r hr θ ↦ ?_⟩
  have hr_ab : r ∈ Ioo a b := ⟨haα.trans hr.1, hr.2.trans hβb⟩
  have hr_int : r ∈ openRadialInterval rLow rHigh := hab_sub ⟨hr_ab.1.le, hr_ab.2.le⟩
  obtain ⟨Θ₀, _, hΘ₀⟩ := hξ_mem r hr_ab
  have hTuSec_r : T (uSec r) = ⟨(r, Θ₀), mem_cylinderSet_iff.mpr hr_int⟩ := by
    rw [show uSec r = T.symm ⟨(r, Θ₀), mem_cylinderSet_iff.mpr hr_int⟩ from
      Subtype.ext (by dsimp only [uSec]; rw [dite_eq_left hr_ab]; exact hΘ₀.symm),
      T.apply_symm_apply]
  have hΘ₀_eq : Θ₀ = ΘSec r := by dsimp [ΘSec]; rw [hTuSec_r]
  have hsymm_iff :
      (T.symm ⟨(r, (θ : AddCircle (2 * Real.pi))), mem_cylinderSet_iff.mpr hr_int⟩).1 =
        liftToTorsoPhase (ξ r) ↔ (θ : AddCircle (2 * Real.pi)) = ΘSec r := by
    rw [← hΘ₀, hΘ₀_eq]
    refine ⟨fun h ↦ (Prod.mk.inj (congrArg Subtype.val (T.symm.injective (Subtype.ext h)))).2,
      fun h ↦ by rw [h]⟩
  have hΘ_eq : ((θTilde r : ℝ) : AddCircle (2 * Real.pi)) = ΘSec r :=
    show (⟨r, hr⟩ : Ioo α β) ∈ S_ang by rw [hS_univ]; exact mem_univ _
  rw [hsymm_iff, ← hΘ_eq]
  change (θ : Real.Angle) = ((θTilde r : ℝ) : Real.Angle) ↔ _
  rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  simp only [mul_comm (2 * Real.pi)]

theorem strictMono_fin_of_lt_succ {N : ℕ} {f : Fin N → ℝ}
    (hstep : ∀ (i : ℕ) (hi : i + 1 < N), f ⟨i, Nat.lt_of_succ_lt hi⟩ < f ⟨i + 1, hi⟩) :
    StrictMono f := by
  intro a b hab
  have haux : ∀ d : ℕ, ∀ (hd : a.1 + (d + 1) < N), f a < f ⟨a.1 + (d + 1), hd⟩ := by
    intro d; induction d with
    | zero => intro hd; simpa using hstep a.1 hd
    | succ d ih =>
      intro hd; have hd' : a.1 + (d + 1) < N := by omega
      exact lt_trans (ih hd') (by simpa [Nat.add_assoc] using hstep (a.1 + (d + 1)) hd)
  obtain ⟨d, hd_eq⟩ : ∃ d : ℕ, b.1 = a.1 + (d + 1) := ⟨b.1 - a.1 - 1, by omega⟩
  rw [show b = ⟨a.1 + (d + 1), hd_eq ▸ b.2⟩ from Fin.ext hd_eq]
  exact haux d (hd_eq ▸ b.2)

theorem strictAnti_fin_of_gt_succ {N : ℕ} {f : Fin N → ℝ}
    (hstep : ∀ (i : ℕ) (hi : i + 1 < N), f ⟨i + 1, hi⟩ < f ⟨i, Nat.lt_of_succ_lt hi⟩) :
    StrictAnti f := fun _ _ hab ↦
  neg_lt_neg_iff.mp (strictMono_fin_of_lt_succ (f := fun i ↦ -f i)
    (fun i hi ↦ neg_lt_neg (hstep i hi)) hab)

theorem discrete_crossings_of_lifted_phase {Psec : Set TorsoPhase} {x : ℝ → TorsoPhase}
    {tBar : ℝ} {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Icc 0 tBar))
    (hψ_mono : StrictMonoOn ψ (Icc 0 tBar))
    (hcross_iff : ∀ t ∈ Icc 0 tBar, x t ∈ Psec ↔ ∃ k : ℤ, ψ t = k * (2 * Real.pi)) :
    ∃ (N : ℕ) (ts : Fin N → ℝ),
      StrictMono ts ∧ (∀ i, ts i ∈ Icc 0 tBar) ∧ range ts = {t ∈ Icc 0 tBar | x t ∈ Psec} ∧
      ∀ (i : ℕ) (hi : i + 1 < N),
        ψ (ts ⟨i + 1, hi⟩) - ψ (ts ⟨i, Nat.lt_of_succ_lt hi⟩) = 2 * Real.pi := by
  classical
  have hfin : ({t ∈ Icc 0 tBar | x t ∈ Psec}).Finite := by
    rcases lt_or_ge tBar 0 with hneg | htBar0
    · have hempty : {t ∈ Icc 0 tBar | x t ∈ Psec} = ∅ := by
        ext t; simp only [mem_ofPred_eq, mem_Icc, mem_empty_iff_false, iff_false, not_and]
        intro ht _; linarith [ht.1, ht.2]
      rw [hempty]; exact finite_empty
    · let kMin : ℤ := ⌊ψ 0 / (2 * Real.pi)⌋ - 1
      let kMax : ℤ := ⌈ψ tBar / (2 * Real.pi)⌉ + 1
      let idx : {t ∈ Icc 0 tBar | x t ∈ Psec} → Icc kMin kMax := fun t ↦
        let k := Classical.choose ((hcross_iff t.1 t.2.1).mp t.2.2)
        ⟨k, by
          have hk : ψ t.1 = k * (2 * Real.pi) :=
            Classical.choose_spec ((hcross_iff t.1 t.2.1).mp t.2.2)
          have hlo : ψ 0 ≤ ψ t.1 := hψ_mono.monotoneOn ⟨le_rfl, htBar0⟩ t.2.1 t.2.1.1
          have hhi : ψ t.1 ≤ ψ tBar := hψ_mono.monotoneOn t.2.1 ⟨htBar0, le_rfl⟩ t.2.1.2
          have hfl : ⌊ψ 0 / (2 * Real.pi)⌋ ≤ k :=
            (Int.floor_mono ((div_le_iff₀ Real.two_pi_pos).mpr (hk ▸ hlo))).trans_eq
              (Int.floor_intCast k)
          have hcl : k ≤ ⌈ψ tBar / (2 * Real.pi)⌉ :=
            (Int.ceil_intCast k).symm.trans_le
              (Int.ceil_mono ((le_div_iff₀ Real.two_pi_pos).mpr (hk ▸ hhi)))
          exact ⟨by dsimp [kMin]; omega, by dsimp [kMax]; omega⟩⟩
      have hidx_inj : Function.Injective idx := fun t₁ t₂ h ↦ by
        have hk1 : ψ t₁.1 = (idx t₁).1 * (2 * Real.pi) :=
          Classical.choose_spec ((hcross_iff t₁.1 t₁.2.1).mp t₁.2.2)
        have hk2 : ψ t₂.1 = (idx t₂).1 * (2 * Real.pi) :=
          Classical.choose_spec ((hcross_iff t₂.1 t₂.2.1).mp t₂.2.2)
        exact Subtype.ext (hψ_mono.injOn t₁.2.1 t₂.2.1 (by rw [hk1, hk2, congrArg Subtype.val h]))
      have : Finite (Icc kMin kMax) := Set.finite_Icc kMin kMax
      exact Set.finite_coe_iff.mp (Finite.of_injective idx hidx_inj)
  obtain ⟨N, ts, hts_mono, hts_mem, hts_range⟩ :=
    isDiscreteCrossings_iff.mp (isDiscreteCrossings_iff_finite.mpr hfin)
  refine ⟨N, ts, hts_mono, hts_mem, hts_range, fun i hi ↦ ?_⟩
  let i₀ : Fin N := ⟨i, Nat.lt_of_succ_lt hi⟩
  let i₁ : Fin N := ⟨i + 1, hi⟩
  have ht01 : ts i₀ < ts i₁ := hts_mono (by change i < i + 1; omega)
  have hmem0 : ts i₀ ∈ {t ∈ Icc 0 tBar | x t ∈ Psec} := by rw [← hts_range]; exact ⟨i₀, rfl⟩
  have hmem1 : ts i₁ ∈ {t ∈ Icc 0 tBar | x t ∈ Psec} := by rw [← hts_range]; exact ⟨i₁, rfl⟩
  obtain ⟨k₀, hk₀⟩ := (hcross_iff (ts i₀) hmem0.1).mp hmem0.2
  obtain ⟨k₁, hk₁⟩ := (hcross_iff (ts i₁) hmem1.1).mp hmem1.2
  have hψ01 : ψ (ts i₀) < ψ (ts i₁) := hψ_mono hmem0.1 hmem1.1 ht01
  have hk_lt : k₀ < k₁ := by
    have hmul : (k₀ : ℝ) * (2 * Real.pi) < (k₁ : ℝ) * (2 * Real.pi) := by
      rw [← hk₀, ← hk₁]; exact hψ01
    exact_mod_cast (mul_lt_mul_iff_left₀ Real.two_pi_pos).mp hmul
  have hk_eq : k₁ = k₀ + 1 := by
    by_contra hne
    have hk_gt : k₀ + 1 < k₁ := by omega
    let val : ℝ := ((k₀ + 1 : ℤ) : ℝ) * (2 * Real.pi)
    have hval_gt : ψ (ts i₀) < val := by
      rw [hk₀]; exact mul_lt_mul_of_pos_right (by exact_mod_cast Int.lt_succ k₀) Real.two_pi_pos
    have hval_lt : val < ψ (ts i₁) := by
      rw [hk₁]; exact mul_lt_mul_of_pos_right (by exact_mod_cast hk_gt) Real.two_pi_pos
    have hsub_Icc : Icc (ts i₀) (ts i₁) ⊆ Icc 0 tBar :=
      fun s hs ↦ ⟨hmem0.1.1.trans hs.1, hs.2.trans hmem1.1.2⟩
    obtain ⟨t_mid, ht_mid_Icc, ht_mid_eq⟩ :=
      intermediate_value_Icc ht01.le (hψ_cont.mono hsub_Icc) ⟨hval_gt.le, hval_lt.le⟩
    have ht_mid_mem : t_mid ∈ {t ∈ Icc 0 tBar | x t ∈ Psec} :=
      ⟨hsub_Icc ht_mid_Icc, (hcross_iff t_mid (hsub_Icc ht_mid_Icc)).mpr ⟨k₀ + 1, ht_mid_eq⟩⟩
    rw [← hts_range] at ht_mid_mem; obtain ⟨m, rfl⟩ := ht_mid_mem
    have hi_lt_m : i₀ < m :=
      hts_mono.lt_iff_lt.mp (lt_of_le_of_ne ht_mid_Icc.1 fun h ↦ hval_gt.ne (h ▸ ht_mid_eq))
    have hm_lt_i1 : m < i₁ :=
      hts_mono.lt_iff_lt.mp (lt_of_le_of_ne ht_mid_Icc.2 fun h ↦ hval_lt.ne (h ▸ ht_mid_eq).symm)
    change i < m.1 at hi_lt_m; change m.1 < i + 1 at hm_lt_i1; omega
  rw [hk₁, hk₀, hk_eq]; push_cast; ring


end Papers.arxiv_2410_08653
