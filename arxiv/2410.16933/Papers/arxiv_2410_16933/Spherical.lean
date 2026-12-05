module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Fortunati, Massimiliano
   d'Aquino, Claudio Serpico, "Analytical solutions for ultra-fast precessional switching in
   inertial magnetization dynamics", arXiv:2410.16933, https://arxiv.org/abs/2410.16933.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_16933.Coordinates
public import Papers.arxiv_2410_16933.Model

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Spherical Coordinates and Smooth Pole-Free iLLG Dynamics

Formalization of the physical-to-rotated iLLG ODE bridge and Sections 4.1–4.2 (,
equations  through ,
) of Fortunati–d'Aquino–Serpico,
*Analytical solutions for ultra-fast precessional switching in inertial magnetization dynamics*
(`main.tex`).

## Main declarations

* `isILLGSolOn_const_iff_isPhysicalRescaledILLGPointwise`, `isILLGSixDSol_to_rotILLG`,
  `rotILLG_eqOn_globalForward_illgSixD`: bidirectional link between 6D / physical iLLG solutions
  in `Model` and rotated time-rescaled trajectories in `Coordinates`.
* `sphericalMap`, `sphericalFrameTheta`, `sphericalFramePhi`, `sphericalMapDeriv`,
  `sphericalMapSecondDeriv`, `exists_sphericalMap_eq_of_abs_lt_one`, `polesLessSphere`,
  `polesFreeStrip`: Section 4 spherical coordinate map , pole-free domains
  , and local orthonormal frame.
* `sphericalRHS₁`, `sphericalRHS₂`, `sphericalRHS₁_def`, `sphericalRHS₂_def`,
  `IsSphericalILLGPointwise`, `sphericalVecField`, `contDiffOn_sphericalVecField`,
  `isRotILLGMatrixPointwise_spherical_iff`, `isRotILLGPointwise_spherical_iff`,
  `isRotILLGPointwise_spherical_iff_on`, `hasDerivWithinAt_sphericalVecField_iff`,
  `sphericalVecField_eqOn_globalForward_illgSixD`: spherical equivalence and smooth 4D ODE
  formulation on `polesFreeStrip`.

## Source correspondence

* `main.tex`, Section 4 (, lines 498–532):
   (`sphericalMap`),  (`polesLessSphere`),
   /  /
  (`sphericalRHS₁`, `sphericalRHS₂`, `IsSphericalILLGPointwise`,
  `isRotILLGMatrixPointwise_spherical_iff`, `isRotILLGPointwise_spherical_iff`,
  `isRotILLGPointwise_spherical_iff_on`), plus smooth first-order lifting to `polesFreeStrip`
  (`sphericalVecField`, `contDiffOn_sphericalVecField`, `hasDerivWithinAt_sphericalVecField_iff`,
  `sphericalVecField_eqOn_globalForward_illgSixD`).

## Formalization Notes

None in this module (Section 4 `(\chi, \xi)` and variation-of-constants errata are formalized
with witnesses in `Papers.arxiv_2410_16933.VariationOfConstants`).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ContDiff InnerProductSpace Matrix

namespace Dynamics.InertialLLG

/-! ### 1. Bridge Between Physical iLLG (`Model`) and Rotated Time-Rescaled iLLG (`Coordinates`) -/

section ModelCoordinatesBridge

private lemma norm_toLp_mulVec_of_orth {S : Matrix (Fin 3) (Fin 3) ℝ}
    (hS : S ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖WithLp.toLp 2 (S *ᵥ WithLp.ofLp x)‖ = ‖x‖ := by
  simpa only [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply] using
    (Matrix.UnitaryGroup.toLinearIsometryEquiv
      (⟨S, hS⟩ : Matrix.unitaryGroup (Fin 3) ℝ)).norm_map x

private lemma inner_toLp_mulVec_of_orth {S : Matrix (Fin 3) (Fin 3) ℝ}
    (hS : S ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪WithLp.toLp 2 (S *ᵥ WithLp.ofLp x), WithLp.toLp 2 (S *ᵥ WithLp.ofLp y)⟫_ℝ = ⟪x, y⟫_ℝ := by
  simpa only [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply] using
    (Matrix.UnitaryGroup.toLinearIsometryEquiv
      (⟨S, hS⟩ : Matrix.unitaryGroup (Fin 3) ℝ)).inner_map_map x y

private lemma hasDerivAt_toLp_fun {f : ℝ → Fin 3 → ℝ} {f' : Fin 3 → ℝ} {t : ℝ}
    (hf : ∀ i, HasDerivAt (fun s ↦ f s i) (f' i) t) :
    HasDerivAt (fun s ↦ (WithLp.toLp 2 (f s) : EuclideanSpace ℝ (Fin 3)))
      (WithLp.toLp 2 f') t :=
  (PiLp.hasFDerivAt_toLp 2 (f t)).comp_hasDerivAt t (hasDerivAt_pi.2 hf)

private lemma continuousOn_toLp_fun {f : ℝ → Fin 3 → ℝ} {s : Set ℝ}
    (hf : ∀ i, ContinuousOn (fun r ↦ f r i) s) :
    ContinuousOn (fun r ↦ (WithLp.toLp 2 (f r) : EuclideanSpace ℝ (Fin 3))) s :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp_continuousOn (continuousOn_pi.mpr hf)

/-- Pointwise equivalence between the constant-field physical iLLG equation `IsILLGSolOn` and the
rescaled physical equation `IsPhysicalRescaledILLGPointwise` under Hypotheses 3.1 and 3.2. -/
theorem isILLGSolOn_const_iff_isPhysicalRescaledILLGPointwise
    {ha hHat : EuclideanSpace ℝ (Fin 3)} {D : Fin 3 → ℝ} {α η αHat ηHat ε : ℝ}
    (h1 : IsHypOne ha hHat ε) (h2 : IsHypTwo α η αHat ηHat ε)
    {m v a : ℝ → EuclideanSpace ℝ (Fin 3)} {s : Set ℝ} :
    IsILLGSolOn (fun _ ↦ ha) D α η m v a s ↔
      ∀ t ∈ s,
        HasDerivWithinAt m (v t) s t ∧
        HasDerivWithinAt v (a t) s t ∧
        IsPhysicalRescaledILLGPointwise hHat D αHat ηHat ε (m t) (v t) (a t) := by
  rcases h1 with ⟨hε_pos, rfl, -⟩
  rcases h2 with ⟨rfl, rfl⟩
  have hε_ne : ε ≠ 0 := hε_pos.ne'
  refine forall₂_congr fun t _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [isPhysicalRescaledILLGPointwise_iff]
  have heff :
      effectiveField (ε⁻¹ • hHat) D (m t) - (ε ^ 2 * αHat) • v t - (ε ^ 2 * ηHat) • a t =
        ε⁻¹ • hHat - WithLp.toLp 2 (Matrix.diagonal D *ᵥ WithLp.ofLp (m t)) -
          (ε ^ 2 * αHat) • v t - (ε ^ 2 * ηHat) • a t := rfl
  have hcross_scale :
      -(ε • (m t).cross (effectiveField (ε⁻¹ • hHat) D (m t) -
          (ε ^ 2 * αHat) • v t - (ε ^ 2 * ηHat) • a t)) =
        hHat.cross (m t) +
          ε • (m t).cross (WithLp.toLp 2 (Matrix.diagonal D *ᵥ WithLp.ofLp (m t))) +
          (ε ^ 3 * αHat) • (m t).cross (v t) +
          (ε ^ 3 * ηHat) • (m t).cross (a t) := by
    rw [heff]
    have hneg_cross (w : EuclideanSpace ℝ (Fin 3)) : (m t).cross (-w) = -((m t).cross w) := by
      simpa only [neg_one_smul] using EuclideanSpace.cross_smul_right (-1 : ℝ) (m t) w
    simp only [sub_eq_add_neg, EuclideanSpace.cross_add_right, hneg_cross,
      EuclideanSpace.cross_smul_right, smul_add, smul_neg, neg_add_rev, neg_neg]
    have h1_mul : ε • (ε⁻¹ • (m t).cross hHat) = (m t).cross hHat := by
      rw [smul_smul, mul_inv_cancel₀ hε_ne, one_smul]
    have h3_mul : ε • ((ε ^ 2 * αHat) • (m t).cross (v t)) =
        (ε ^ 3 * αHat) • (m t).cross (v t) := by
      rw [smul_smul, show ε * (ε ^ 2 * αHat) = ε ^ 3 * αHat by ring]
    have h4_mul : ε • ((ε ^ 2 * ηHat) • (m t).cross (a t)) =
        (ε ^ 3 * ηHat) • (m t).cross (a t) := by
      rw [smul_smul, show ε * (ε ^ 2 * ηHat) = ε ^ 3 * ηHat by ring]
    rw [h1_mul, h3_mul, h4_mul, EuclideanSpace.cross_anticomm hHat (m t)]
    module
  constructor
  · intro hv
    dsimp only at hv
    have hmul : ε • v t = -(ε • (m t).cross (effectiveField (ε⁻¹ • hHat) D (m t) -
        (ε ^ 2 * αHat) • v t - (ε ^ 2 * ηHat) • a t)) := by
      simpa [smul_neg] using congrArg (ε • ·) hv
    exact hmul.trans hcross_scale
  · intro hphys
    have hmul : ε • v t =
        -(ε • (m t).cross (effectiveField (ε⁻¹ • hHat) D (m t) -
          (ε ^ 2 * αHat) • v t - (ε ^ 2 * ηHat) • a t)) :=
      hphys.trans hcross_scale.symm
    have hsm : ε • v t =
        ε • (-((m t).cross (effectiveField (ε⁻¹ • hHat) D (m t) -
          (ε ^ 2 * αHat) • v t - (ε ^ 2 * ηHat) • a t))) := by
      simpa [smul_neg] using hmul
    exact smul_right_injective _ hε_ne hsm

/-- Push forward the unique global 6D iLLG solution under Hypotheses 3.1
and 3.2 to a twice-differentiable rotated solution `x(τ) = Cᵀ m(η̂ ε² τ)` of
 on `[0, ∞)`. -/
theorem isILLGSixDSol_to_rotILLG
    {ha hHat : EuclideanSpace ℝ (Fin 3)} {D : Fin 3 → ℝ} {α η αHat ηHat ε : ℝ}
    (h1 : IsHypOne ha hHat ε) (h2 : IsHypTwo α η αHat ηHat ε)
    (hαHat : 0 < αHat) (hηHat : 0 < ηHat)
    {z : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hz0 : z 0 ∈ tangentSphere)
    (hz : ∀ t ∈ Ici (0 : ℝ), z t ∈ tangentSphere ∧ HasDerivAt z (illgSixDRHS ha D α η (z t)) t) :
    let scale := ηHat * ε ^ 2
    let x : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun τ ↦ WithLp.toLp 2 ((rotC hHat)ᵀ *ᵥ WithLp.ofLp (z (scale * τ)).1)
    let x' : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun τ ↦ WithLp.toLp 2 ((rotC hHat)ᵀ *ᵥ WithLp.ofLp (scale • (z (scale * τ)).2))
    let x'' : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun τ ↦ WithLp.toLp 2 ((rotC hHat)ᵀ *ᵥ
        WithLp.ofLp (scale ^ 2 • (illgSixDRHS ha D α η (z (scale * τ))).2))
    ∀ τ ∈ Ici (0 : ℝ),
      ‖x τ‖ = 1 ∧ HasDerivAt x (x' τ) τ ∧ HasDerivAt x' (x'' τ) τ ∧
        IsRotILLGPointwise αHat ηHat hHat D (muParam αHat ε) (x τ) (x' τ) (x'' τ) := by
  intro scale x x' x'' τ hτ
  rcases h1 with ⟨hε_pos, ha_eq, hnd⟩
  rcases h2 with ⟨hα_eq, hη_eq⟩
  have hσ : rotSigma hHat ≠ 0 := rotSigma_ne_zero hnd
  have hη_pos : 0 < η := hη_eq ▸ mul_pos (sq_pos_of_pos hε_pos) hηHat
  have hscale_pos : 0 < scale := mul_pos hηHat (sq_pos_of_pos hε_pos)
  have ht_mem : scale * τ ∈ Ici (0 : ℝ) := mul_nonneg hscale_pos.le (mem_Ici.mp hτ)
  have hzd : HasDerivAt z (illgSixDRHS ha D α η (z (scale * τ))) (scale * τ) :=
    (hz (scale * τ) ht_mem).2
  have hm : HasDerivAt (fun s ↦ (z s).1) (z (scale * τ)).2 (scale * τ) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3))).hasFDerivAt.comp_hasDerivAt (scale * τ) hzd
  have hv : HasDerivAt (fun s ↦ (z s).2) (illgSixDRHS ha D α η (z (scale * τ))).2 (scale * τ) :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3))).hasFDerivAt.comp_hasDerivAt (scale * τ) hzd
  have hsol : IsILLGSixDSol (fun _ ↦ ha) D α η z :=
    ⟨fun s hs ↦ (hz s hs).2.continuousAt.continuousWithinAt,
     fun s hs ↦ (hz s hs).2.hasDerivWithinAt⟩
  have hright := isILLGRightSol_of_isILLGSixDSol hη_pos.ne' hz0 hsol
  have hphys : IsPhysicalRescaledILLGPointwise hHat D αHat ηHat ε (z (scale * τ)).1
      (z (scale * τ)).2 (illgSixDRHS ha D α η (z (scale * τ))).2 := by
    have hiff := isILLGSolOn_const_iff_isPhysicalRescaledILLGPointwise (ha := ha) (hHat := hHat)
      (D := D) (m := fun s ↦ (z s).1) (v := fun s ↦ (z s).2)
      (a := fun s ↦ (illgSixDRHS ha D α η (z s)).2) (s := Ici (0 : ℝ))
      ⟨hε_pos, ha_eq, hnd⟩ ⟨hα_eq, hη_eq⟩
    have hm_i : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun r ↦ (z r).1) (z s).2 (Ici 0) s :=
      fun s hs ↦ (hasDerivWithinAt_Ici_zero_of_isILLGSixDSol_const hsol s hs).fst
    have hv_i : ∀ s ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun r ↦ (z r).2) (illgSixDRHS ha D α η (z s)).2 (Ici 0) s :=
      fun s hs ↦ (hasDerivWithinAt_Ici_zero_of_isILLGSixDSol_const hsol s hs).snd
    have hsol_illg : IsILLGSolOn (fun _ ↦ ha) D α η (fun s ↦ (z s).1) (fun s ↦ (z s).2)
        (fun s ↦ (illgSixDRHS ha D α η (z s)).2) (Ici 0) :=
      fun s hs ↦ ⟨hm_i s hs, hv_i s hs, (hright.2.2 s hs).2.2⟩
    exact (hiff.mp hsol_illg (scale * τ) ht_mem).2.2
  have hequiv := ode_physical_rescaled_rotated_equiv (hHat := hHat) (D := D) hσ hαHat
    hηHat.ne' hε_pos.ne' (τ := τ) (hm := hm) (hv := hv)
  have hC_orth : (rotC hHat)ᵀ ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
    exact rotC_transpose_mul_self hσ
  have hnorm_x : ‖x τ‖ = 1 := by
    change ‖WithLp.toLp 2 ((rotC hHat)ᵀ *ᵥ WithLp.ofLp (z (scale * τ)).1)‖ = 1
    rw [norm_toLp_mulVec_of_orth hC_orth, (mem_tangentSphere_iff.mp (hz (scale * τ) ht_mem).1).1]
  have hx_d : HasDerivAt x (x' τ) τ := by
    simpa [x, x', scale, physicalTimeOfTau_def] using hequiv.2.2.1
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (rotC hHat)ᵀ
  have hx'_d : HasDerivAt x' (x'' τ) τ := by
    have hc := L.hasFDerivAt.comp_hasDerivAt τ hequiv.2.1
    refine (hc.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ rfl)).congr_deriv ?_
    dsimp only [x'', L, physicalTimeOfTau_def, scale]
    rw [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]
  refine ⟨hnorm_x, hx_d, hx'_d, (hequiv.2.2.2.2).mp ((hequiv.2.2.2.1).mp ?_)⟩
  simpa [scale, physicalTimeOfTau_def] using hphys

/-- Given a trajectory `(x, x', x'')` solving `IsRotILLGPointwise` on `[0, T]` with `‖x τ‖ = 1`,
pushing forward to physical time `t = η̂ ε² τ` matches the unique global `IsILLGSixDSol` on
`[0, η̂ ε² T]`. -/
theorem rotILLG_eqOn_globalForward_illgSixD
    {ha hHat : EuclideanSpace ℝ (Fin 3)} {D : Fin 3 → ℝ} {α η αHat ηHat ε T : ℝ}
    (h1 : IsHypOne ha hHat ε) (h2 : IsHypTwo α η αHat ηHat ε)
    (hαHat : 0 < αHat) (hηHat : 0 < ηHat)
    {x x' x'' : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx_cont : ContinuousOn x (Icc 0 T)) (hx'_cont : ContinuousOn x' (Icc 0 T))
    (hx_d : ∀ τ ∈ Ico 0 T, HasDerivWithinAt x (x' τ) (Ici τ) τ)
    (hx'_d : ∀ τ ∈ Ico 0 T, HasDerivWithinAt x' (x'' τ) (Ici τ) τ)
    (hx_norm : ∀ τ ∈ Icc 0 T, ‖x τ‖ = 1)
    (hx_ode : ∀ τ ∈ Icc 0 T,
      IsRotILLGPointwise αHat ηHat hHat D (muParam αHat ε) (x τ) (x' τ) (x'' τ))
    {z : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hz : IsILLGSixDSol (fun _ ↦ ha) D α η z)
    (hz0 : z 0 = (WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (x 0)),
      (ηHat * ε ^ 2)⁻¹ • WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (x' 0)))) :
    let scale := ηHat * ε ^ 2
    ∀ t ∈ Icc 0 (scale * T),
      z t = (WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (x (scale⁻¹ * t))),
        scale⁻¹ • WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (x' (scale⁻¹ * t)))) := by
  intro scale t ht
  rcases h1 with ⟨hε_pos, ha_eq, hnd⟩
  rcases h2 with ⟨hα_eq, hη_eq⟩
  have hσ : rotSigma hHat ≠ 0 := rotSigma_ne_zero hnd
  have hscale_pos : 0 < scale := mul_pos hηHat (sq_pos_of_pos hε_pos)
  have hη_pos : 0 < η := hη_eq ▸ mul_pos (sq_pos_of_pos hε_pos) hηHat
  let Cclm : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (rotC hHat)
  let mPush : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ Cclm (x (scale⁻¹ * s))
  let vPush : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ scale⁻¹ • Cclm (x' (scale⁻¹ * s))
  let aPush : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ (scale⁻¹) ^ 2 • Cclm (x'' (scale⁻¹ * s))
  let wPush : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) := fun s ↦ (mPush s, vPush s)
  have hs_map : MapsTo (fun s : ℝ ↦ scale⁻¹ * s) (Icc 0 (scale * T)) (Icc 0 T) := fun s hs ↦ by
    refine ⟨mul_nonneg (inv_nonneg.mpr hscale_pos.le) hs.1, ?_⟩
    calc scale⁻¹ * s ≤ scale⁻¹ * (scale * T) :=
          mul_le_mul_of_nonneg_left hs.2 (inv_nonneg.mpr hscale_pos.le)
      _ = T := by field_simp [hscale_pos.ne']
  have hlin_cont : Continuous (fun s : ℝ ↦ scale⁻¹ * s) := continuous_const.mul continuous_id
  have hm_cont : ContinuousOn mPush (Icc 0 (scale * T)) :=
    Cclm.continuous.comp_continuousOn (hx_cont.comp hlin_cont.continuousOn hs_map)
  have hv_cont : ContinuousOn vPush (Icc 0 (scale * T)) :=
    ContinuousOn.const_smul
      (Cclm.continuous.comp_continuousOn (hx'_cont.comp hlin_cont.continuousOn hs_map)) scale⁻¹
  have hw_cont : ContinuousOn wPush (Icc 0 (scale * T)) := hm_cont.prodMk hv_cont
  have hC_orth : rotC hHat ∈ Matrix.orthogonalGroup (Fin 3) ℝ := rotC_mem_orthogonalGroup hσ
  have hw_d : ∀ s ∈ Ico 0 (scale * T),
      HasDerivWithinAt wPush (illgSixDRHS ha D α η (wPush s)) (Ici s) s := by
    intro s hs
    have hτ_mem : scale⁻¹ * s ∈ Ico 0 T := by
      refine ⟨mul_nonneg (inv_nonneg.mpr hscale_pos.le) hs.1, ?_⟩
      calc scale⁻¹ * s < scale⁻¹ * (scale * T) :=
            mul_lt_mul_of_pos_left hs.2 (inv_pos.mpr hscale_pos)
        _ = T := by field_simp [hscale_pos.ne']
    have hlin : HasDerivAt (fun r : ℝ ↦ scale⁻¹ * r) scale⁻¹ s := by
      simpa using (hasDerivAt_id s).const_mul scale⁻¹
    have hmap_ici : MapsTo (fun r : ℝ ↦ scale⁻¹ * r) (Ici s) (Ici (scale⁻¹ * s)) := fun r hr ↦
      mul_le_mul_of_nonneg_left (mem_Ici.mp hr) (inv_nonneg.mpr hscale_pos.le)
    have hxm := (hx_d (scale⁻¹ * s) hτ_mem).scomp s hlin.hasDerivWithinAt hmap_ici
    have hxv := (hx'_d (scale⁻¹ * s) hτ_mem).scomp s hlin.hasDerivWithinAt hmap_ici
    have hm_d : HasDerivWithinAt mPush (vPush s) (Ici s) s := by
      have hc := Cclm.hasFDerivAt.comp_hasDerivWithinAt s hxm
      exact hc.congr_deriv (by dsimp only [vPush]; rw [map_smul])
    have hv_d : HasDerivWithinAt vPush (aPush s) (Ici s) s := by
      have hc := (Cclm.hasFDerivAt.comp_hasDerivWithinAt s hxv).const_smul scale⁻¹
      exact hc.congr_deriv (by dsimp only [aPush]; rw [map_smul, smul_smul, sq])
    have hτ_icc : scale⁻¹ * s ∈ Icc 0 T := Ico_subset_Icc_self hτ_mem
    have hrot := hx_ode (scale⁻¹ * s) hτ_icc
    have hm_norm : ‖mPush s‖ = 1 := by
      change ‖WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (x (scale⁻¹ * s)))‖ = 1
      rw [norm_toLp_mulVec_of_orth hC_orth, hx_norm _ hτ_icc]
    have hx_norm_d : ∀ τ ∈ Ico 0 T,
        HasDerivWithinAt (fun u ↦ ‖x u‖ ^ 2) 0 (Ici τ) τ := fun τ hτ ↦ by
      have hsubτ : Ico τ T ∈ 𝓝[Ici τ] τ := Ico_mem_nhdsGE hτ.2
      refine (hasDerivWithinAt_const τ (Ici τ) (1 : ℝ)).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [hsubτ] with u hu
        rw [hx_norm u ⟨hτ.1.trans hu.1, hu.2.le⟩, one_pow]
      · rw [hx_norm τ (Ico_subset_Icc_self hτ), one_pow]
    have hx_orth : ⟪x (scale⁻¹ * s), x' (scale⁻¹ * s)⟫_ℝ = 0 := by
      have heq := ((hx_norm_d _ hτ_mem).derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
        (((hx_d _ hτ_mem).norm_sq).derivWithin (uniqueDiffWithinAt_Ici _))
      linarith
    have hmv_orth : ⟪mPush s, vPush s⟫_ℝ = 0 := by
      change ⟪WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (x (scale⁻¹ * s))),
        scale⁻¹ • WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (x' (scale⁻¹ * s)))⟫_ℝ = 0
      rw [inner_smul_right, inner_toLp_mulVec_of_orth hC_orth, hx_orth, mul_zero]
    have hrescaled := (rotC_cross_rescaled_illg_iff (D := D) (αHat := αHat) (ηHat := ηHat)
      (ε := ε) hσ hαHat (m := Cclm (x (scale⁻¹ * s))) (m' := Cclm (x' (scale⁻¹ * s)))
      (m'' := Cclm (x'' (scale⁻¹ * s))) rfl rfl rfl).mpr hrot
    have hphys := (physicalRescaled_iff_rescaledILLG (hHat := hHat) (D := D) (αHat := αHat)
      hηHat.ne' hε_pos.ne' (Cclm (x (scale⁻¹ * s))) (Cclm (x' (scale⁻¹ * s)))
      (Cclm (x'' (scale⁻¹ * s)))).mpr hrescaled
    have hiff := isILLGSolOn_const_iff_isPhysicalRescaledILLGPointwise (D := D) (s := {s})
      ⟨hε_pos, ha_eq, hnd⟩ ⟨hα_eq, hη_eq⟩ (m := mPush) (v := vPush) (a := aPush)
    have hsol_pt : IsILLGSolOn (fun _ ↦ ha) D α η mPush vPush aPush {s} := hiff.mpr fun r hr ↦ by
      rcases mem_singleton_iff.mp hr with rfl
      refine ⟨hm_d.mono (singleton_subset_iff.mpr (mem_Ici.mpr le_rfl)),
        hv_d.mono (singleton_subset_iff.mpr (mem_Ici.mpr le_rfl)), ?_⟩
      simpa [mPush, vPush, aPush, scale] using hphys
    have hillg_cross : vPush s = -((mPush s).cross
        (effectiveField ha D (mPush s) - α • vPush s - η • aPush s)) :=
      (hsol_pt s (mem_singleton s)).2.2
    have hm_acc : ⟪mPush s, aPush s⟫_ℝ = -(‖vPush s‖ ^ 2) := by
      have h0 : HasDerivWithinAt (fun r ↦ ⟪mPush r, vPush r⟫_ℝ) 0 (Ici s) s := by
        have hsub : Ico s (scale * T) ∈ 𝓝[Ici s] s := Ico_mem_nhdsGE hs.2
        refine (hasDerivWithinAt_const s (Ici s) (0 : ℝ)).congr_of_eventuallyEq ?_ hmv_orth
        filter_upwards [hsub] with r hr
        have hr_co : scale⁻¹ * r ∈ Ico 0 T := by
          refine ⟨mul_nonneg (inv_nonneg.mpr hscale_pos.le) (hs.1.trans hr.1), ?_⟩
          calc scale⁻¹ * r < scale⁻¹ * (scale * T) :=
                mul_lt_mul_of_pos_left hr.2 (inv_pos.mpr hscale_pos)
            _ = T := by field_simp [hscale_pos.ne']
        have hx_orth_r : ⟪x (scale⁻¹ * r), x' (scale⁻¹ * r)⟫_ℝ = 0 := by
          have heq := ((hx_norm_d _ hr_co).derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
            (((hx_d _ hr_co).norm_sq).derivWithin (uniqueDiffWithinAt_Ici _))
          linarith
        change ⟪WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (x (scale⁻¹ * r))),
          scale⁻¹ • WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (x' (scale⁻¹ * r)))⟫_ℝ = 0
        rw [inner_smul_right, inner_toLp_mulVec_of_orth hC_orth, hx_orth_r, mul_zero]
      have heq := (h0.derivWithin (uniqueDiffWithinAt_Ici s)).symm.trans
        ((hm_d.inner ℝ hv_d).derivWithin (uniqueDiffWithinAt_Ici s))
      rw [real_inner_self_eq_norm_sq] at heq
      linarith
    have hmm : ⟪mPush s, mPush s⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hm_norm, one_pow]
    have hmc_v : (mPush s).cross ((mPush s).cross (vPush s)) = -(vPush s) := by
      rw [EuclideanSpace.cross_cross_right, hmv_orth, hmm, zero_smul, one_smul, zero_sub]
    have hmc_a : (mPush s).cross ((mPush s).cross (aPush s)) =
        -(‖vPush s‖ ^ 2) • (mPush s) - aPush s := by
      rw [EuclideanSpace.cross_cross_right, hm_acc, hmm, one_smul]
    have hneg_cross (w : EuclideanSpace ℝ (Fin 3)) :
        (mPush s).cross (-w) = -((mPush s).cross w) := by
      simpa only [neg_one_smul] using EuclideanSpace.cross_smul_right (-1 : ℝ) (mPush s) w
    have hcross := congrArg ((mPush s).cross ·) hillg_cross
    rw [hneg_cross] at hcross
    simp only [sub_eq_add_neg, EuclideanSpace.cross_add_right, EuclideanSpace.cross_smul_right,
      hneg_cross, hmc_v, hmc_a] at hcross
    have hηa : η • aPush s = -(η * ‖vPush s‖ ^ 2) • mPush s -
        ((mPush s).cross (vPush s) +
          (mPush s).cross ((mPush s).cross (effectiveField ha D (mPush s))) + α • vPush s) := by
      have h1_zero : (mPush s).cross (vPush s) +
          (mPush s).cross ((mPush s).cross (effectiveField ha D (mPush s))) +
          α • vPush s + η • aPush s + (η * ‖vPush s‖ ^ 2) • mPush s = 0 := by
        rw [hcross]; module
      calc η • aPush s = η • aPush s - ((mPush s).cross (vPush s) +
            (mPush s).cross ((mPush s).cross (effectiveField ha D (mPush s))) +
            α • vPush s + η • aPush s + (η * ‖vPush s‖ ^ 2) • mPush s) := by rw [h1_zero, sub_zero]
        _ = _ := by module
    have ha_eq_rhs : aPush s = (illgSixDRHS ha D α η (wPush s)).2 := by
      have hdiv := congrArg (η⁻¹ • ·) hηa
      rw [smul_smul, inv_mul_cancel₀ hη_pos.ne', one_smul] at hdiv
      rw [hdiv, illgSixDRHS_snd, smul_sub, smul_smul]
      simp only [mul_neg, inv_mul_cancel_left₀ hη_pos.ne', neg_smul]
      rfl
    have hrhs : (vPush s, aPush s) = illgSixDRHS ha D α η (wPush s) :=
      Prod.ext rfl ha_eq_rhs
    rw [← hrhs]
    exact hm_d.prodMk hv_d
  have hcomp : IsCompact ((z '' Icc 0 (scale * T)) ∪ (wPush '' Icc 0 (scale * T))) :=
    (isCompact_Icc.image_of_continuousOn (hz.1.mono Icc_subset_Ici_self)).union
      (isCompact_Icc.image_of_continuousOn hw_cont)
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall 0
  obtain ⟨K, hLip⟩ :=
    ((contDiff_illgSixDRHS ha D α η).contDiffOn.of_le le_top :
      ContDiffOn ℝ 1 (illgSixDRHS ha D α η) (closedBall 0 R)).exists_lipschitzOnWith
      one_ne_zero (convex_closedBall 0 R) (isCompact_closedBall 0 R)
  have h0_eq : z 0 = wPush 0 := by
    rw [hz0]
    dsimp only [wPush, mPush, vPush, Cclm, scale]
    rw [mul_zero, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply,
      Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]
  have hdist := dist_le_of_trajectories_ODE_of_mem (a := 0) (b := scale * T) (δ := 0)
    (v := fun _ ↦ illgSixDRHS ha D α η) (s := fun _ ↦ closedBall 0 R)
    (fun _ _ ↦ hLip) (hz.1.mono Icc_subset_Ici_self)
    (fun r hr ↦ hz.2 r (mem_Ici.mpr hr.1))
    (fun r hr ↦ hR (Or.inl ⟨r, Ico_subset_Icc_self hr, rfl⟩))
    hw_cont hw_d (fun r hr ↦ hR (Or.inr ⟨r, Ico_subset_Icc_self hr, rfl⟩)) (by simp [h0_eq])
  have hle := hdist t ht
  rw [zero_mul] at hle
  exact dist_le_zero.mp hle

end ModelCoordinatesBridge

/-! ### 2. Spherical Coordinates, Poles-Less Sphere, and Spherical ODE Equivalence -/

section SphericalCoordinates

/-- Standard spherical coordinate map `S(r, θ, φ)` (, `main.tex:501`):
`S(r, θ, φ) = (r sin θ cos φ, r sin θ sin φ, r cos θ)`. -/
noncomputable def sphericalMap (r θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![r * Real.sin θ * Real.cos φ, r * Real.sin θ * Real.sin φ, r * Real.cos θ]

lemma sphericalMap_def (r θ φ : ℝ) :
    sphericalMap r θ φ =
      WithLp.toLp 2 ![r * Real.sin θ * Real.cos φ, r * Real.sin θ * Real.sin φ, r * Real.cos θ] :=
  rfl

@[simp, grind =]
theorem sphericalMap_zero_apply (r θ φ : ℝ) :
    sphericalMap r θ φ 0 = r * Real.sin θ * Real.cos φ := rfl

@[simp, grind =]
theorem sphericalMap_one_apply (r θ φ : ℝ) :
    sphericalMap r θ φ 1 = r * Real.sin θ * Real.sin φ := rfl

@[simp, grind =]
theorem sphericalMap_two_apply (r θ φ : ℝ) :
    sphericalMap r θ φ 2 = r * Real.cos θ := rfl

/-- Unit radial vector `sphericalMap 1 θ φ` has norm `1`. -/
@[simp]
theorem norm_sphericalMap_unit (θ φ : ℝ) : ‖sphericalMap 1 θ φ‖ = 1 := by
  have hsq : ‖sphericalMap 1 θ φ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [sphericalMap_zero_apply, sphericalMap_one_apply, sphericalMap_two_apply, one_mul]
    have hsc1 := Real.sin_sq_add_cos_sq φ
    have hsc2 := Real.sin_sq_add_cos_sq θ
    calc (Real.sin θ * Real.cos φ) ^ 2 + (Real.sin θ * Real.sin φ) ^ 2 + Real.cos θ ^ 2
        = Real.sin θ ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) + Real.cos θ ^ 2 := by ring
      _ = 1 := by rw [hsc1, mul_one, hsc2]
  nlinarith [norm_nonneg (sphericalMap 1 θ φ)]

/-- Orthonormal colatitudinal frame vector `e_θ(θ, φ) = ∂_θ S(1, θ, φ)`. -/
noncomputable def sphericalFrameTheta (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ]

@[simp, grind =]
theorem sphericalFrameTheta_zero_apply (θ φ : ℝ) :
    sphericalFrameTheta θ φ 0 = Real.cos θ * Real.cos φ := rfl

@[simp, grind =]
theorem sphericalFrameTheta_one_apply (θ φ : ℝ) :
    sphericalFrameTheta θ φ 1 = Real.cos θ * Real.sin φ := rfl

@[simp, grind =]
theorem sphericalFrameTheta_two_apply (θ φ : ℝ) :
    sphericalFrameTheta θ φ 2 = -Real.sin θ := rfl

/-- Orthonormal azimuthal frame vector `e_φ(φ) = (-sin φ, cos φ, 0)`. -/
noncomputable def sphericalFramePhi (φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-Real.sin φ, Real.cos φ, 0]

@[simp, grind =]
theorem sphericalFramePhi_zero_apply (φ : ℝ) :
    sphericalFramePhi φ 0 = -Real.sin φ := rfl

@[simp, grind =]
theorem sphericalFramePhi_one_apply (φ : ℝ) :
    sphericalFramePhi φ 1 = Real.cos φ := rfl

@[simp, grind =]
theorem sphericalFramePhi_two_apply (φ : ℝ) :
    sphericalFramePhi φ 2 = 0 := rfl

/-- First time derivative formula for `sphericalMap 1 (θ t) (φ t)`. -/
noncomputable def sphericalMapDeriv (θ θ' φ φ' : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![Real.cos θ * Real.cos φ * θ' - Real.sin θ * Real.sin φ * φ',
      Real.cos θ * Real.sin φ * θ' + Real.sin θ * Real.cos φ * φ',
      -(Real.sin θ * θ')]

/-- Second time derivative formula for `sphericalMap 1 (θ t) (φ t)`. -/
noncomputable def sphericalMapSecondDeriv (θ θ' θ'' φ φ' φ'' : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![Real.cos θ * Real.cos φ * θ'' - Real.sin θ * Real.sin φ * φ'' -
        2 * Real.cos θ * Real.sin φ * θ' * φ' - Real.sin θ * Real.cos φ * (θ' ^ 2 + φ' ^ 2),
      Real.cos θ * Real.sin φ * θ'' + Real.sin θ * Real.cos φ * φ'' +
        2 * Real.cos θ * Real.cos φ * θ' * φ' - Real.sin θ * Real.sin φ * (θ' ^ 2 + φ' ^ 2),
      -(Real.cos θ * θ' ^ 2 + Real.sin θ * θ'')]

/-- Chain-rule first derivative of `t ↦ sphericalMap 1 (θ t) (φ t)`. -/
theorem hasDerivAt_sphericalMap {θ φ : ℝ → ℝ} {θ' φ' t : ℝ}
    (hθ : HasDerivAt θ θ' t) (hφ : HasDerivAt φ φ' t) :
    HasDerivAt (fun s ↦ sphericalMap 1 (θ s) (φ s))
      (sphericalMapDeriv (θ t) θ' (φ t) φ') t := by
  refine hasDerivAt_toLp_fun (f := fun s ↦
    ![1 * Real.sin (θ s) * Real.cos (φ s),
      1 * Real.sin (θ s) * Real.sin (φ s),
      1 * Real.cos (θ s)]) fun i ↦ ?_
  fin_cases i
  · simpa using (hθ.sin.fun_mul hφ.cos).congr_deriv (by ring)
  · simpa using (hθ.sin.fun_mul hφ.sin).congr_deriv (by ring)
  · simpa using hθ.cos.congr_deriv (by ring)

/-- Chain-rule second derivative of `sphericalMapDeriv (θ t) (θ' t) (φ t) (φ' t)`. -/
theorem hasDerivAt_sphericalMapDeriv {θ θ' φ φ' : ℝ → ℝ} {θ'' φ'' t : ℝ}
    (hθ : HasDerivAt θ (θ' t) t) (hθ' : HasDerivAt θ' θ'' t)
    (hφ : HasDerivAt φ (φ' t) t) (hφ' : HasDerivAt φ' φ'' t) :
    HasDerivAt (fun s ↦ sphericalMapDeriv (θ s) (θ' s) (φ s) (φ' s))
      (sphericalMapSecondDeriv (θ t) (θ' t) θ'' (φ t) (φ' t) φ'') t := by
  refine hasDerivAt_toLp_fun (f := fun s ↦
    ![Real.cos (θ s) * Real.cos (φ s) * θ' s - Real.sin (θ s) * Real.sin (φ s) * φ' s,
      Real.cos (θ s) * Real.sin (φ s) * θ' s + Real.sin (θ s) * Real.cos (φ s) * φ' s,
      -(Real.sin (θ s) * θ' s)]) fun i ↦ ?_
  fin_cases i
  · simpa using (((hθ.cos.fun_mul hφ.cos).fun_mul hθ').fun_sub
      ((hθ.sin.fun_mul hφ.sin).fun_mul hφ')).congr_deriv (by ring)
  · simpa using (((hθ.cos.fun_mul hφ.sin).fun_mul hθ').fun_add
      ((hθ.sin.fun_mul hφ.cos).fun_mul hφ')).congr_deriv (by ring)
  · simpa using (hθ.sin.fun_mul hθ').fun_neg.congr_deriv (by ring)

/-- Every unit vector `x : EuclideanSpace ℝ (Fin 3)` away from the poles `|x 2| < 1` is realized by
`sphericalMap 1 θ φ` with `θ ∈ Ioo 0 π` and `φ ∈ Ico 0 (2 * π)`. -/
theorem exists_sphericalMap_eq_of_abs_lt_one {x : EuclideanSpace ℝ (Fin 3)}
    (hx : ‖x‖ = 1) (hpole : |x 2| < 1) :
    ∃ φ ∈ Ico 0 (2 * Real.pi), ∃ θ ∈ Ioo 0 Real.pi, sphericalMap 1 θ φ = x := by
  have hx_sum : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq x
    rw [hx, one_pow, Fin.sum_univ_three] at h
    linarith
  have hx2_lt : -1 < x 2 ∧ x 2 < 1 := abs_lt.mp hpole
  let θ := Real.arccos (x 2)
  have hθ_mem : θ ∈ Ioo 0 Real.pi :=
    ⟨Real.arccos_pos.mpr hx2_lt.2, Real.arccos_lt_pi.mpr hx2_lt.1⟩
  have hcosθ : Real.cos θ = x 2 := Real.cos_arccos hx2_lt.1.le hx2_lt.2.le
  have hsinθ : Real.sin θ = Real.sqrt (1 - x 2 ^ 2) := Real.sin_arccos (x 2)
  have hsinθ_sq : Real.sin θ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [hsinθ, Real.sq_sqrt (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])]
    linarith
  have hsinθ_pos : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo hθ_mem
  let u := x 0 / Real.sin θ
  let v := x 1 / Real.sin θ
  have huv : u ^ 2 + v ^ 2 = 1 := by
    dsimp [u, v]
    field_simp [hsinθ_pos.ne']
    linarith
  have hu_le : |u| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    linarith [sq_nonneg v]
  have hu_bnd : -1 ≤ u ∧ u ≤ 1 := abs_le.mp hu_le
  by_cases hv0 : 0 ≤ v
  · let φ := Real.arccos u
    have hφ_mem : φ ∈ Ico 0 (2 * Real.pi) :=
      ⟨Real.arccos_nonneg u, (Real.arccos_le_pi u).trans_lt (by linarith [Real.pi_pos])⟩
    have hcosφ : Real.cos φ = u := Real.cos_arccos hu_bnd.1 hu_bnd.2
    have hsinφ : Real.sin φ = v := by
      rw [Real.sin_arccos, show 1 - u ^ 2 = v ^ 2 by linarith, Real.sqrt_sq hv0]
    refine ⟨φ, hφ_mem, θ, hθ_mem, ?_⟩
    refine PiLp.ext fun i ↦ ?_
    fin_cases i
    · change 1 * Real.sin θ * Real.cos φ = x 0
      rw [one_mul, hcosφ]; dsimp [u]; field_simp [hsinθ_pos.ne']
    · change 1 * Real.sin θ * Real.sin φ = x 1
      rw [one_mul, hsinφ]; dsimp [v]; field_simp [hsinθ_pos.ne']
    · change 1 * Real.cos θ = x 2
      rw [one_mul, hcosθ]
  · push Not at hv0
    let φ := 2 * Real.pi - Real.arccos u
    have harc_nonneg : 0 ≤ Real.arccos u := Real.arccos_nonneg u
    have hφ_mem : φ ∈ Ico 0 (2 * Real.pi) := by
      have harc_le : Real.arccos u ≤ Real.pi := Real.arccos_le_pi u
      refine ⟨by linarith [Real.pi_pos], ?_⟩
      by_cases harc0 : Real.arccos u = 0
      · exfalso
        have hu1 : u = 1 := by
          have := congrArg Real.cos harc0
          rwa [Real.cos_zero, Real.cos_arccos hu_bnd.1 hu_bnd.2] at this
        rw [hu1] at huv
        nlinarith [sq_pos_of_ne_zero hv0.ne]
      · have harc_pos : 0 < Real.arccos u := lt_of_le_of_ne harc_nonneg (Ne.symm harc0)
        linarith
    have hcosφ : Real.cos φ = u := by
      change Real.cos (2 * Real.pi - Real.arccos u) = u
      rw [Real.cos_two_pi_sub, Real.cos_arccos hu_bnd.1 hu_bnd.2]
    have hsinφ : Real.sin φ = v := by
      change Real.sin (2 * Real.pi - Real.arccos u) = v
      rw [Real.sin_two_pi_sub, Real.sin_arccos, show 1 - u ^ 2 = v ^ 2 by linarith,
        Real.sqrt_sq_eq_abs, abs_of_neg hv0, neg_neg]
    refine ⟨φ, hφ_mem, θ, hθ_mem, ?_⟩
    refine PiLp.ext fun i ↦ ?_
    fin_cases i
    · change 1 * Real.sin θ * Real.cos φ = x 0
      rw [one_mul, hcosφ]; dsimp [u]; field_simp [hsinθ_pos.ne']
    · change 1 * Real.sin θ * Real.sin φ = x 1
      rw [one_mul, hsinφ]; dsimp [v]; field_simp [hsinθ_pos.ne']
    · change 1 * Real.cos θ = x 2
      rw [one_mul, hcosθ]

/-- Poles-less sphere `S²_δ := [0, 2π] × [δ, π - δ]` (, ordered `(φ, θ)`). -/
noncomputable def polesLessSphere (δ : ℝ) : Set (ℝ × ℝ) :=
  Icc 0 (2 * Real.pi) ×ˢ Icc δ (Real.pi - δ)

lemma polesLessSphere_def (δ : ℝ) :
    polesLessSphere δ = Icc 0 (2 * Real.pi) ×ˢ Icc δ (Real.pi - δ) := rfl

@[simp, grind =]
theorem mem_polesLessSphere_iff {δ : ℝ} {p : ℝ × ℝ} :
    p ∈ polesLessSphere δ ↔ (0 ≤ p.1 ∧ p.1 ≤ 2 * Real.pi) ∧ (δ ≤ p.2 ∧ p.2 ≤ Real.pi - δ) :=
  Iff.rfl

/-- Every point `(φ, θ) ∈ polesLessSphere δ` with `0 < δ` satisfies `0 < sin θ`. -/
theorem sin_pos_of_mem_polesLessSphere {δ : ℝ} (hδ : 0 < δ) {p : ℝ × ℝ}
    (hp : p ∈ polesLessSphere δ) : 0 < Real.sin p.2 :=
  Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hδ hp.2.1) (by linarith [hp.2.2])

/-- First spherical RHS `\mathcal{F}_1` (, `main.tex:521–522`). -/
noncomputable def sphericalRHS₁ (EHat : Matrix (Fin 3) (Fin 3) ℝ) (φ φ' θ : ℝ) : ℝ :=
  ((EHat 0 0 - EHat 1 1) * Real.cos φ * Real.sin φ - 2 * EHat 0 1 * Real.cos φ ^ 2 +
      EHat 0 1 - φ') * Real.sin θ +
    (EHat 0 2 * Real.sin φ - EHat 1 2 * Real.cos φ) * Real.cos θ

/-- Second spherical RHS `\mathcal{F}_2` (, `main.tex:523–525`). -/
noncomputable def sphericalRHS₂ (EHat : Matrix (Fin 3) (Fin 3) ℝ) (φ θ θ' : ℝ) : ℝ :=
  ((EHat 1 1 - EHat 0 0) * Real.cos φ ^ 2 - 2 * EHat 0 1 * Real.cos φ * Real.sin φ +
      EHat 2 2 - EHat 1 1) * Real.sin θ * Real.cos θ +
    (EHat 1 2 * Real.sin φ + EHat 0 2 * Real.cos φ) * (2 * Real.sin θ ^ 2 - 1) - θ'

lemma sphericalRHS₁_def (EHat : Matrix (Fin 3) (Fin 3) ℝ) (φ φ' θ : ℝ) :
    sphericalRHS₁ EHat φ φ' θ =
      ((EHat 0 0 - EHat 1 1) * Real.cos φ * Real.sin φ - 2 * EHat 0 1 * Real.cos φ ^ 2 +
          EHat 0 1 - φ') * Real.sin θ +
        (EHat 0 2 * Real.sin φ - EHat 1 2 * Real.cos φ) * Real.cos θ := rfl

lemma sphericalRHS₂_def (EHat : Matrix (Fin 3) (Fin 3) ℝ) (φ θ θ' : ℝ) :
    sphericalRHS₂ EHat φ θ θ' =
      ((EHat 1 1 - EHat 0 0) * Real.cos φ ^ 2 - 2 * EHat 0 1 * Real.cos φ * Real.sin φ +
          EHat 2 2 - EHat 1 1) * Real.sin θ * Real.cos θ +
        (EHat 1 2 * Real.sin φ + EHat 0 2 * Real.cos φ) * (2 * Real.sin θ ^ 2 - 1) - θ' := rfl

/-- Pointwise spherical iLLG system (, `main.tex:512–513`). -/
def IsSphericalILLGPointwise (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ) (μ : ℝ)
    (φ φ' φ'' θ θ' θ'' : ℝ) : Prop :=
  Real.sin θ * φ'' + 2 * Real.cos θ * φ' * θ' + θ' = μ ^ 2 * sphericalRHS₁ EHat φ φ' θ ∧
  θ'' - Real.cos θ * Real.sin θ * φ' ^ 2 - Real.sin θ * φ' + μ * ωHat * Real.sin θ =
    μ ^ 2 * sphericalRHS₂ EHat φ θ θ'

lemma isSphericalILLGPointwise_def (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ) (μ : ℝ)
    (φ φ' φ'' θ θ' θ'' : ℝ) :
    IsSphericalILLGPointwise ωHat EHat μ φ φ' φ'' θ θ' θ'' =
      (Real.sin θ * φ'' + 2 * Real.cos θ * φ' * θ' + θ' = μ ^ 2 * sphericalRHS₁ EHat φ φ' θ ∧
       θ'' - Real.cos θ * Real.sin θ * φ' ^ 2 - Real.sin θ * φ' + μ * ωHat * Real.sin θ =
         μ ^ 2 * sphericalRHS₂ EHat φ θ θ') := rfl

@[simp, grind =]
theorem isSphericalILLGPointwise_iff (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ) (μ : ℝ)
    (φ φ' φ'' θ θ' θ'' : ℝ) :
    IsSphericalILLGPointwise ωHat EHat μ φ φ' φ'' θ θ' θ'' ↔
      Real.sin θ * φ'' + 2 * Real.cos θ * φ' * θ' + θ' = μ ^ 2 * sphericalRHS₁ EHat φ φ' θ ∧
      θ'' - Real.cos θ * Real.sin θ * φ' ^ 2 - Real.sin θ * φ' + μ * ωHat * Real.sin θ =
        μ ^ 2 * sphericalRHS₂ EHat φ θ θ' := Iff.rfl

private lemma spherical_frame_cross (θ φ : ℝ) :
    (sphericalMap 1 θ φ).cross (sphericalFrameTheta θ φ) = sphericalFramePhi φ ∧
    (sphericalFrameTheta θ φ).cross (sphericalFramePhi φ) = sphericalMap 1 θ φ ∧
    (sphericalFramePhi φ).cross (sphericalMap 1 θ φ) = sphericalFrameTheta θ φ := by
  have hφ : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  have hθ : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  refine ⟨?_, ?_, ?_⟩
  · ext i
    fin_cases i
    · simp [EuclideanSpace.ofLp_cross, cross_apply, sphericalMap, sphericalFrameTheta,
        sphericalFramePhi]
      linear_combination -(Real.sin φ * hθ)
    · simp [EuclideanSpace.ofLp_cross, cross_apply, sphericalMap, sphericalFrameTheta,
        sphericalFramePhi]
      linear_combination Real.cos φ * hθ
    · simp [EuclideanSpace.ofLp_cross, cross_apply, sphericalMap, sphericalFrameTheta,
        sphericalFramePhi]
      ring
  · ext i
    fin_cases i
    · simp [EuclideanSpace.ofLp_cross, cross_apply, sphericalMap, sphericalFrameTheta,
        sphericalFramePhi]
    · simp [EuclideanSpace.ofLp_cross, cross_apply, sphericalMap, sphericalFrameTheta,
        sphericalFramePhi]
    · simp [EuclideanSpace.ofLp_cross, cross_apply, sphericalMap, sphericalFrameTheta,
        sphericalFramePhi]
      linear_combination Real.cos θ * hφ
  · ext i
    fin_cases i
    · simp [EuclideanSpace.ofLp_cross, cross_apply, sphericalMap, sphericalFrameTheta,
        sphericalFramePhi]
      ring
    · simp [EuclideanSpace.ofLp_cross, cross_apply, sphericalMap, sphericalFrameTheta,
        sphericalFramePhi]
      ring
    · simp [EuclideanSpace.ofLp_cross, cross_apply, sphericalMap, sphericalFrameTheta,
        sphericalFramePhi]
      linear_combination -(Real.sin θ * hφ)

private lemma spherical_frame_orthonormal (θ φ : ℝ) :
    ⟪sphericalMap 1 θ φ, sphericalFrameTheta θ φ⟫_ℝ = 0 ∧
    ⟪sphericalMap 1 θ φ, sphericalFramePhi φ⟫_ℝ = 0 ∧
    ⟪sphericalFrameTheta θ φ, sphericalFramePhi φ⟫_ℝ = 0 ∧
    ⟪sphericalMap 1 θ φ, sphericalMap 1 θ φ⟫_ℝ = 1 ∧
    ⟪sphericalFrameTheta θ φ, sphericalFrameTheta θ φ⟫_ℝ = 1 ∧
    ⟪sphericalFramePhi φ, sphericalFramePhi φ⟫_ℝ = 1 := by
  have hφ : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  have hθ : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [PiLp.inner_apply]
    simp [Fin.sum_univ_three, sphericalMap, sphericalFrameTheta]
    linear_combination Real.sin θ * Real.cos θ * hφ
  · rw [PiLp.inner_apply]
    simp [Fin.sum_univ_three, sphericalMap, sphericalFramePhi]
    ring
  · rw [PiLp.inner_apply]
    simp [Fin.sum_univ_three, sphericalFrameTheta, sphericalFramePhi]
    ring
  · rw [PiLp.inner_apply]
    simp [Fin.sum_univ_three, sphericalMap]
    linear_combination Real.sin θ ^ 2 * hφ + hθ
  · rw [PiLp.inner_apply]
    simp [Fin.sum_univ_three, sphericalFrameTheta]
    linear_combination Real.cos θ ^ 2 * hφ + hθ
  · rw [PiLp.inner_apply]
    simp [Fin.sum_univ_three, sphericalFramePhi]

private lemma spherical_basis_decomp (w : EuclideanSpace ℝ (Fin 3)) (θ φ : ℝ) :
    w = ⟪sphericalMap 1 θ φ, w⟫_ℝ • sphericalMap 1 θ φ +
      ⟪sphericalFrameTheta θ φ, w⟫_ℝ • sphericalFrameTheta θ φ +
      ⟪sphericalFramePhi φ, w⟫_ℝ • sphericalFramePhi φ := by
  have hφ : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  have hθ : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  · change w 0 = _
    simp [PiLp.inner_apply, Fin.sum_univ_three, sphericalMap, sphericalFrameTheta,
      sphericalFramePhi]
    linear_combination -(w 0) * hφ - (w 0 * Real.cos φ + w 1 * Real.sin φ) * Real.cos φ * hθ
  · change w 1 = _
    simp [PiLp.inner_apply, Fin.sum_univ_three, sphericalMap, sphericalFrameTheta,
      sphericalFramePhi]
    linear_combination -(w 1) * hφ - (w 0 * Real.cos φ + w 1 * Real.sin φ) * Real.sin φ * hθ
  · change w 2 = _
    simp [PiLp.inner_apply, Fin.sum_univ_three, sphericalMap, sphericalFrameTheta,
      sphericalFramePhi]
    linear_combination -(w 2) * hθ

private lemma spherical_eq_zero_iff {θ φ : ℝ} {w : EuclideanSpace ℝ (Fin 3)} :
    w = 0 ↔
      ⟪sphericalMap 1 θ φ, w⟫_ℝ = 0 ∧
      ⟪sphericalFrameTheta θ φ, w⟫_ℝ = 0 ∧
      ⟪sphericalFramePhi φ, w⟫_ℝ = 0 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨hr, ht, hp⟩
    rw [spherical_basis_decomp w θ φ, hr, ht, hp, zero_smul, zero_smul, zero_smul, add_zero,
      add_zero]

private lemma sphericalMapDeriv_eq (θ θ' φ φ' : ℝ) :
    sphericalMapDeriv θ θ' φ φ' =
      θ' • sphericalFrameTheta θ φ + (Real.sin θ * φ') • sphericalFramePhi φ := by
  ext i
  fin_cases i <;>
    simp [sphericalMapDeriv, sphericalFrameTheta, sphericalFramePhi] <;> ring

private lemma sphericalMapSecondDeriv_eq (θ θ' θ'' φ φ' φ'' : ℝ) :
    sphericalMapSecondDeriv θ θ' θ'' φ φ' φ'' =
      -(θ' ^ 2 + Real.sin θ ^ 2 * φ' ^ 2) • sphericalMap 1 θ φ +
      (θ'' - Real.cos θ * Real.sin θ * φ' ^ 2) • sphericalFrameTheta θ φ +
      (Real.sin θ * φ'' + 2 * Real.cos θ * φ' * θ') • sphericalFramePhi φ := by
  have hθ : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  · change (sphericalMapSecondDeriv θ θ' θ'' φ φ' φ'') 0 = _
    simp [sphericalMapSecondDeriv, sphericalMap, sphericalFrameTheta, sphericalFramePhi]
    linear_combination Real.sin θ * Real.cos φ * φ' ^ 2 * hθ
  · change (sphericalMapSecondDeriv θ θ' θ'' φ φ' φ'') 1 = _
    simp [sphericalMapSecondDeriv, sphericalMap, sphericalFrameTheta, sphericalFramePhi]
    linear_combination Real.sin θ * Real.sin φ * φ' ^ 2 * hθ
  · change (sphericalMapSecondDeriv θ θ' θ'' φ φ' φ'') 2 = _
    simp [sphericalMapSecondDeriv, sphericalMap, sphericalFrameTheta, sphericalFramePhi]
    ring

private lemma lambdaMatrix_mulVec_sphericalMap (ωHat θ φ : ℝ) :
    WithLp.toLp 2 (lambdaMatrix ωHat *ᵥ WithLp.ofLp (sphericalMap 1 θ φ)) =
      (ωHat * Real.sin θ) • sphericalFramePhi φ := by
  ext i
  fin_cases i <;>
    simp [lambdaMatrix_def, sphericalMap_zero_apply, sphericalMap_one_apply,
      sphericalMap_two_apply, sphericalFramePhi, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring

private lemma sphericalMap_cross_eq (θ φ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    (sphericalMap 1 θ φ).cross w =
      ⟪sphericalFrameTheta θ φ, w⟫_ℝ • sphericalFramePhi φ -
      ⟪sphericalFramePhi φ, w⟫_ℝ • sphericalFrameTheta θ φ := by
  obtain ⟨hc1, _, hc3⟩ := spherical_frame_cross θ φ
  have hcb : (sphericalMap 1 θ φ).cross (sphericalFramePhi φ) = -(sphericalFrameTheta θ φ) := by
    rw [EuclideanSpace.cross_anticomm, hc3]
  conv_lhs => rw [spherical_basis_decomp w θ φ]
  simp only [EuclideanSpace.cross_add_right, EuclideanSpace.cross_smul_right,
    EuclideanSpace.cross_self, smul_zero, zero_add, hc1, hcb, smul_neg, sub_eq_add_neg]

private lemma spherical_inner_eHat_eq {EHat : Matrix (Fin 3) (Fin 3) ℝ} (hEsym : EHat.IsSymm)
    (θ φ : ℝ) :
    let w := WithLp.toLp 2 (EHat *ᵥ WithLp.ofLp (sphericalMap 1 θ φ));
    -⟪sphericalFramePhi φ, w⟫_ℝ =
      ((EHat 0 0 - EHat 1 1) * Real.cos φ * Real.sin φ - 2 * EHat 0 1 * Real.cos φ ^ 2 +
          EHat 0 1) * Real.sin θ +
        (EHat 0 2 * Real.sin φ - EHat 1 2 * Real.cos φ) * Real.cos θ ∧
    -⟪sphericalFrameTheta θ φ, w⟫_ℝ =
      ((EHat 1 1 - EHat 0 0) * Real.cos φ ^ 2 - 2 * EHat 0 1 * Real.cos φ * Real.sin φ +
          EHat 2 2 - EHat 1 1) * Real.sin θ * Real.cos θ +
        (EHat 1 2 * Real.sin φ + EHat 0 2 * Real.cos φ) * (2 * Real.sin θ ^ 2 - 1) := by
  have h10 : EHat 1 0 = EHat 0 1 := (hEsym.apply 1 0).symm
  have h20 : EHat 2 0 = EHat 0 2 := (hEsym.apply 2 0).symm
  have h21 : EHat 2 1 = EHat 1 2 := (hEsym.apply 2 1).symm
  have hφ : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  have hθ : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  dsimp only
  constructor
  · rw [PiLp.inner_apply]
    simp [Fin.sum_univ_three, sphericalFramePhi, Matrix.mulVec, dotProduct, sphericalMap, h10]
    linear_combination EHat 0 1 * Real.sin θ * hφ
  · rw [PiLp.inner_apply]
    simp [Fin.sum_univ_three, sphericalFrameTheta, Matrix.mulVec, dotProduct,
      sphericalMap, h10, h20, h21]
    linear_combination -(EHat 1 1 * Real.sin θ * Real.cos θ * hφ) -
      (EHat 0 2 * Real.cos φ + EHat 1 2 * Real.sin φ) * hθ

/-- **Spherical ODE equivalence**: for any symmetric `EHat`
(`EHatᵀ = EHat`), `IsRotILLGMatrixPointwise` along `(sphericalMap 1 θ φ, sphericalMapDeriv,
sphericalMapSecondDeriv)` is equivalent to `IsSphericalILLGPointwise`. -/
theorem isRotILLGMatrixPointwise_spherical_iff {ωHat : ℝ} {EHat : Matrix (Fin 3) (Fin 3) ℝ}
    (hEsym : EHat.IsSymm) (μ φ φ' φ'' θ θ' θ'' : ℝ) :
    IsRotILLGMatrixPointwise ωHat EHat μ (sphericalMap 1 θ φ)
        (sphericalMapDeriv θ θ' φ φ') (sphericalMapSecondDeriv θ θ' θ'' φ φ' φ'') ↔
      IsSphericalILLGPointwise ωHat EHat μ φ φ' φ'' θ θ' θ'' := by
  let eR := sphericalMap 1 θ φ
  let eT := sphericalFrameTheta θ φ
  let eP := sphericalFramePhi φ
  obtain ⟨hrT, hrP, hTP, _, hTT, hPP⟩ := spherical_frame_orthonormal θ φ
  have hPT : ⟪sphericalFramePhi φ, sphericalFrameTheta θ φ⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact hTP
  obtain ⟨hc1, _, hc3⟩ := spherical_frame_cross θ φ
  have hTR : eT.cross eR = -eP := by rw [EuclideanSpace.cross_anticomm]; exact congrArg Neg.neg hc1
  have hPR : eP.cross eR = eT := hc3
  have hx' : sphericalMapDeriv θ θ' φ φ' = θ' • eT + (Real.sin θ * φ') • eP :=
    sphericalMapDeriv_eq θ θ' φ φ'
  have hx'' : sphericalMapSecondDeriv θ θ' θ'' φ φ' φ'' =
      -(θ' ^ 2 + Real.sin θ ^ 2 * φ' ^ 2) • eR +
      (θ'' - Real.cos θ * Real.sin θ * φ' ^ 2) • eT +
      (Real.sin θ * φ'' + 2 * Real.cos θ * φ' * θ') • eP :=
    sphericalMapSecondDeriv_eq θ θ' θ'' φ φ' φ''
  have hlhs_vec :
      (sphericalMapSecondDeriv θ θ' θ'' φ φ' φ'').cross eR + sphericalMapDeriv θ θ' φ φ' =
        (Real.sin θ * φ'' + 2 * Real.cos θ * φ' * θ' + θ') • eT -
        (θ'' - Real.cos θ * Real.sin θ * φ' ^ 2 - Real.sin θ * φ') • eP := by
    rw [hx'', hx']
    simp only [EuclideanSpace.cross_add_left, EuclideanSpace.cross_smul_left,
      EuclideanSpace.cross_self, smul_zero, zero_add, hTR, hPR, smul_neg]
    module
  have hlam : WithLp.toLp 2 (lambdaMatrix ωHat *ᵥ WithLp.ofLp eR) =
      (ωHat * Real.sin θ) • eP :=
    lambdaMatrix_mulVec_sphericalMap ωHat θ φ
  have hcross_x' : eR.cross (sphericalMapDeriv θ θ' φ φ') =
      θ' • eP - (Real.sin θ * φ') • eT := by
    rw [hx', sphericalMap_cross_eq]
    dsimp only [eT, eP]
    simp only [inner_add_right, inner_smul_right, hTT, hTP, hPT, hPP]
    module
  let wE := WithLp.toLp 2 (EHat *ᵥ WithLp.ofLp eR)
  obtain ⟨hwE_P, hwE_T⟩ := spherical_inner_eHat_eq hEsym θ φ
  have hcross_E : eR.cross wE = ⟪eT, wE⟫_ℝ • eP - ⟪eP, wE⟫_ℝ • eT :=
    sphericalMap_cross_eq θ φ wE
  let Lvec := (sphericalMapSecondDeriv θ θ' θ'' φ φ' φ'').cross eR +
    sphericalMapDeriv θ θ' φ φ'
  let Rvec := μ • WithLp.toLp 2 (lambdaMatrix ωHat *ᵥ WithLp.ofLp eR) +
    μ ^ 2 • (eR.cross wE + eR.cross (sphericalMapDeriv θ θ' φ φ'))
  have hRvec : Rvec =
      (μ ^ 2 * (-⟪eP, wE⟫_ℝ - Real.sin θ * φ')) • eT +
      (μ * ωHat * Real.sin θ + μ ^ 2 * (⟪eT, wE⟫_ℝ + θ')) • eP := by
    dsimp only [Rvec]
    rw [hlam, hcross_E, hcross_x']
    module
  have hD_R : ⟪eR, Lvec - Rvec⟫_ℝ = 0 := by
    dsimp only [Lvec]
    rw [hlhs_vec, hRvec, inner_sub_right, inner_sub_right, inner_add_right]
    dsimp only [eR, eT, eP]
    simp only [inner_smul_right, hrT, hrP, mul_zero, sub_zero, add_zero]
  have hD_T : ⟪eT, Lvec - Rvec⟫_ℝ = 0 ↔
      Real.sin θ * φ'' + 2 * Real.cos θ * φ' * θ' + θ' =
        μ ^ 2 * sphericalRHS₁ EHat φ φ' θ := by
    dsimp only [Lvec]
    rw [hlhs_vec, hRvec, inner_sub_right, inner_sub_right, inner_add_right]
    dsimp only [eT, eP]
    simp only [inner_smul_right, hTT, hTP, mul_one, mul_zero, sub_zero, add_zero]
    rw [sub_eq_zero]
    have hw : -⟪eP, wE⟫_ℝ - Real.sin θ * φ' = sphericalRHS₁ EHat φ φ' θ := by
      dsimp only [wE, eR, eP] at hwE_P ⊢
      rw [hwE_P, sphericalRHS₁_def]; ring
    rw [hw]
  have hD_P : ⟪eP, Lvec - Rvec⟫_ℝ = 0 ↔
      θ'' - Real.cos θ * Real.sin θ * φ' ^ 2 - Real.sin θ * φ' + μ * ωHat * Real.sin θ =
        μ ^ 2 * sphericalRHS₂ EHat φ θ θ' := by
    dsimp only [Lvec]
    rw [hlhs_vec, hRvec, inner_sub_right, inner_sub_right, inner_add_right]
    dsimp only [eP, eT]
    simp only [inner_smul_right, hPT, hPP, mul_zero, mul_one, zero_sub, zero_add]
    have hw : -⟪eT, wE⟫_ℝ - θ' = sphericalRHS₂ EHat φ θ θ' := by
      dsimp only [wE, eR, eT] at hwE_T ⊢
      rw [hwE_T, sphericalRHS₂_def]
    have hrew : ⟪eT, wE⟫_ℝ + θ' = -sphericalRHS₂ EHat φ θ θ' := by linarith [hw]
    rw [hrew]
    constructor <;> intro h <;> linarith
  rw [isRotILLGMatrixPointwise_iff, isSphericalILLGPointwise_iff, ← sub_eq_zero]
  change Lvec - Rvec = 0 ↔ _
  rw [spherical_eq_zero_iff (θ := θ) (φ := φ)]
  exact ⟨fun ⟨_, hT, hP⟩ ↦ ⟨hD_T.mp hT, hD_P.mp hP⟩,
    fun ⟨hT, hP⟩ ↦ ⟨hD_R, hD_T.mpr hT, hD_P.mpr hP⟩⟩

/-- **Spherical ODE equivalence specialized to `(αHat, ηHat, hHat, D)`**: pointwise equivalence
between `IsRotILLGPointwise` and `IsSphericalILLGPointwise` with `ωHat = omegaHat αHat ηHat hHat`
and `EHat = eHatMatrix αHat ηHat hHat D`. -/
theorem isRotILLGPointwise_spherical_iff {αHat ηHat : ℝ} {hHat : EuclideanSpace ℝ (Fin 3)}
    {D : Fin 3 → ℝ} (μ φ φ' φ'' θ θ' θ'' : ℝ) :
    IsRotILLGPointwise αHat ηHat hHat D μ (sphericalMap 1 θ φ)
        (sphericalMapDeriv θ θ' φ φ') (sphericalMapSecondDeriv θ θ' θ'' φ φ' φ'') ↔
      IsSphericalILLGPointwise (omegaHat αHat ηHat hHat) (eHatMatrix αHat ηHat hHat D)
        μ φ φ' φ'' θ θ' θ'' :=
  isRotILLGMatrixPointwise_spherical_iff (eHatMatrix_isSymm αHat ηHat hHat D) μ φ φ' φ'' θ θ' θ''

/-- **Spherical ODE equivalence on curves in `polesLessSphere δ`** (`main.tex:508–529`): whenever
`(φ τ, θ τ) ∈ polesLessSphere δ` (`δ > 0`) on `[0, T]` and `φ, θ` are twice differentiable,
`x τ = sphericalMap 1 (θ τ) (φ τ)` satisfies `IsRotILLGPointwise` on `[0, T]` iff `(φ, θ)`
satisfies `IsSphericalILLGPointwise` on `[0, T]`. -/
theorem isRotILLGPointwise_spherical_iff_on {αHat ηHat : ℝ} {hHat : EuclideanSpace ℝ (Fin 3)}
    {D : Fin 3 → ℝ} {μ T δ : ℝ} (hδ : 0 < δ) {φ φ' φ'' θ θ' θ'' : ℝ → ℝ}
    (hpole : ∀ τ ∈ Icc 0 T, (φ τ, θ τ) ∈ polesLessSphere δ) :
    (∀ τ ∈ Icc 0 T, 0 < Real.sin (θ τ)) ∧
      ((∀ τ ∈ Icc 0 T,
        IsRotILLGPointwise αHat ηHat hHat D μ (sphericalMap 1 (θ τ) (φ τ))
          (sphericalMapDeriv (θ τ) (θ' τ) (φ τ) (φ' τ))
          (sphericalMapSecondDeriv (θ τ) (θ' τ) (θ'' τ) (φ τ) (φ' τ) (φ'' τ))) ↔
      ∀ τ ∈ Icc 0 T,
        IsSphericalILLGPointwise (omegaHat αHat ηHat hHat) (eHatMatrix αHat ηHat hHat D) μ
          (φ τ) (φ' τ) (φ'' τ) (θ τ) (θ' τ) (θ'' τ)) := by
  refine ⟨fun τ hτ ↦ sin_pos_of_mem_polesLessSphere hδ (hpole τ hτ), ?_⟩
  exact forall₂_congr fun τ _ ↦
    isRotILLGPointwise_spherical_iff μ (φ τ) (φ' τ) (φ'' τ) (θ τ) (θ' τ) (θ'' τ)

end SphericalCoordinates

/-! ### 3. Smooth First-Order Spherical ODE on the Pole-Free Strip -/

section SphericalODE

/-- Open pole-free strip in 4D state coordinates `u = ![φ, φ', θ, θ']` where `0 < θ < π`. -/
def polesFreeStrip : Set (Fin 4 → ℝ) :=
  {u | 0 < u 2 ∧ u 2 < Real.pi}

lemma polesFreeStrip_def : polesFreeStrip = {u : Fin 4 → ℝ | 0 < u 2 ∧ u 2 < Real.pi} := rfl

@[simp, grind =]
theorem mem_polesFreeStrip_iff {u : Fin 4 → ℝ} :
    u ∈ polesFreeStrip ↔ 0 < u 2 ∧ u 2 < Real.pi := Iff.rfl

/-- `polesFreeStrip` is open in `Fin 4 → ℝ`. -/
theorem isOpen_polesFreeStrip : IsOpen polesFreeStrip :=
  (isOpen_lt continuous_const (continuous_apply 2)).inter
    (isOpen_lt (continuous_apply 2) continuous_const)

/-- Every point of `polesFreeStrip` has `0 < sin (u 2)`. -/
theorem sin_pos_of_mem_polesFreeStrip {u : Fin 4 → ℝ} (hu : u ∈ polesFreeStrip) :
    0 < Real.sin (u 2) :=
  Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2

/-- Every pair `(φ, θ) ∈ polesLessSphere δ` (`δ > 0`) lifts into `polesFreeStrip`. -/
theorem vec_mem_polesFreeStrip_of_mem_polesLessSphere {δ : ℝ} (hδ : 0 < δ) {φ θ : ℝ}
    (hp : (φ, θ) ∈ polesLessSphere δ) (φ' θ' : ℝ) :
    (![φ, φ', θ, θ'] : Fin 4 → ℝ) ∈ polesFreeStrip := by
  rw [mem_polesFreeStrip_iff]
  change 0 < θ ∧ θ < Real.pi
  exact ⟨lt_of_lt_of_le hδ hp.2.1, by linarith [hp.2.2]⟩

/-- First-order 4D vector field on `polesFreeStrip` for ,
in state ordering `u = ![φ, φ', θ, θ']`. -/
noncomputable def sphericalVecField (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ) (μ : ℝ)
    (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![u 1,
    (μ ^ 2 * sphericalRHS₁ EHat (u 0) (u 1) (u 2) - 2 * Real.cos (u 2) * u 1 * u 3 - u 3) /
      Real.sin (u 2),
    u 3,
    Real.cos (u 2) * Real.sin (u 2) * u 1 ^ 2 + Real.sin (u 2) * u 1 -
      μ * ωHat * Real.sin (u 2) + μ ^ 2 * sphericalRHS₂ EHat (u 0) (u 2) (u 3)]

lemma sphericalVecField_def (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ) (μ : ℝ)
    (u : Fin 4 → ℝ) :
    sphericalVecField ωHat EHat μ u =
      ![u 1,
        (μ ^ 2 * sphericalRHS₁ EHat (u 0) (u 1) (u 2) - 2 * Real.cos (u 2) * u 1 * u 3 - u 3) /
          Real.sin (u 2),
        u 3,
        Real.cos (u 2) * Real.sin (u 2) * u 1 ^ 2 + Real.sin (u 2) * u 1 -
          μ * ωHat * Real.sin (u 2) + μ ^ 2 * sphericalRHS₂ EHat (u 0) (u 2) (u 3)] := rfl

private lemma contDiff_coord (i : Fin 4) : ContDiff ℝ ⊤ (fun u : Fin 4 → ℝ ↦ u i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).contDiff

/-- `sphericalVecField ωHat EHat μ` is `C^∞` on `polesFreeStrip`. -/
theorem contDiffOn_sphericalVecField (ωHat : ℝ) (EHat : Matrix (Fin 3) (Fin 3) ℝ) (μ : ℝ) :
    ContDiffOn ℝ ⊤ (sphericalVecField ωHat EHat μ) polesFreeStrip := by
  have kc (c : ℝ) : ContDiff ℝ ⊤ (fun _ : Fin 4 → ℝ ↦ c) := contDiff_const
  have hc0 : ContDiff ℝ ⊤ (fun u : Fin 4 → ℝ ↦ u 0) := contDiff_coord 0
  have hc1 : ContDiff ℝ ⊤ (fun u : Fin 4 → ℝ ↦ u 1) := contDiff_coord 1
  have hc2 : ContDiff ℝ ⊤ (fun u : Fin 4 → ℝ ↦ u 2) := contDiff_coord 2
  have hc3 : ContDiff ℝ ⊤ (fun u : Fin 4 → ℝ ↦ u 3) := contDiff_coord 3
  have hsin0 : ContDiff ℝ ⊤ (fun u : Fin 4 → ℝ ↦ Real.sin (u 0)) := Real.contDiff_sin.comp hc0
  have hcos0 : ContDiff ℝ ⊤ (fun u : Fin 4 → ℝ ↦ Real.cos (u 0)) := Real.contDiff_cos.comp hc0
  have hsin2 : ContDiff ℝ ⊤ (fun u : Fin 4 → ℝ ↦ Real.sin (u 2)) := Real.contDiff_sin.comp hc2
  have hcos2 : ContDiff ℝ ⊤ (fun u : Fin 4 → ℝ ↦ Real.cos (u 2)) := Real.contDiff_cos.comp hc2
  have hrhs1 : ContDiff ℝ ⊤ (fun u : Fin 4 → ℝ ↦ sphericalRHS₁ EHat (u 0) (u 1) (u 2)) := by
    unfold sphericalRHS₁
    refine (((((((kc (EHat 0 0 - EHat 1 1)).mul hcos0).mul hsin0).sub
      ((kc (2 * EHat 0 1)).mul (hcos0.pow 2))).add (kc (EHat 0 1))).sub hc1).mul hsin2).add
      ((((kc (EHat 0 2)).mul hsin0).sub ((kc (EHat 1 2)).mul hcos0)).mul hcos2)
  have hrhs2 : ContDiff ℝ ⊤ (fun u : Fin 4 → ℝ ↦ sphericalRHS₂ EHat (u 0) (u 2) (u 3)) := by
    unfold sphericalRHS₂
    refine ((((((((kc (EHat 1 1 - EHat 0 0)).mul (hcos0.pow 2)).sub
      (((kc (2 * EHat 0 1)).mul hcos0).mul hsin0)).add (kc (EHat 2 2))).sub
      (kc (EHat 1 1))).mul hsin2).mul hcos2).add
      ((((kc (EHat 1 2)).mul hsin0).add ((kc (EHat 0 2)).mul hcos0)).mul
        (((kc 2).mul (hsin2.pow 2)).sub (kc 1)))).sub hc3
  rw [contDiffOn_pi]
  intro i
  fin_cases i
  · exact hc1.contDiffOn
  · refine ContDiffOn.div ?_ hsin2.contDiffOn fun u hu ↦ (sin_pos_of_mem_polesFreeStrip hu).ne'
    exact ((((kc (μ ^ 2)).mul hrhs1).sub ((((kc 2).mul hcos2).mul hc1).mul hc3)).sub hc3).contDiffOn
  · exact hc3.contDiffOn
  · refine ((((((hcos2.mul hsin2).mul (hc1.pow 2)).add (hsin2.mul hc1)).sub
      ((kc (μ * ωHat)).mul hsin2)).add ((kc (μ ^ 2)).mul hrhs2))).contDiffOn

/-- Pointwise equivalence between `IsSphericalILLGPointwise` and the second-order components of
`sphericalVecField` whenever `Real.sin (u 2) ≠ 0`. -/
theorem isSphericalILLGPointwise_iff_vecField {ωHat : ℝ} {EHat : Matrix (Fin 3) (Fin 3) ℝ}
    {μ : ℝ} {u : Fin 4 → ℝ} (hs : Real.sin (u 2) ≠ 0) (φ'' θ'' : ℝ) :
    IsSphericalILLGPointwise ωHat EHat μ (u 0) (u 1) φ'' (u 2) (u 3) θ'' ↔
      φ'' = sphericalVecField ωHat EHat μ u 1 ∧
      θ'' = sphericalVecField ωHat EHat μ u 3 := by
  rw [isSphericalILLGPointwise_iff]
  change _ ↔ φ'' = (μ ^ 2 * sphericalRHS₁ EHat (u 0) (u 1) (u 2) -
        2 * Real.cos (u 2) * u 1 * u 3 - u 3) / Real.sin (u 2) ∧
      θ'' = Real.cos (u 2) * Real.sin (u 2) * u 1 ^ 2 + Real.sin (u 2) * u 1 -
        μ * ωHat * Real.sin (u 2) + μ ^ 2 * sphericalRHS₂ EHat (u 0) (u 2) (u 3)
  refine and_congr ?_ ?_
  · constructor
    · intro h; field_simp [hs]; linarith
    · intro h; rw [h]; field_simp [hs]; ring
  · constructor <;> intro h <;> linarith

/-- Equivalence between `HasDerivWithinAt u (sphericalVecField ωHat EHat μ (u τ)) s τ` inside
`polesFreeStrip` and second-order `IsSphericalILLGPointwise` in the component coordinates. -/
theorem hasDerivWithinAt_sphericalVecField_iff {ωHat : ℝ} {EHat : Matrix (Fin 3) (Fin 3) ℝ}
    {μ : ℝ} {u : ℝ → Fin 4 → ℝ} {s : Set ℝ} {τ : ℝ} (hu : u τ ∈ polesFreeStrip) :
    HasDerivWithinAt u (sphericalVecField ωHat EHat μ (u τ)) s τ ↔
      HasDerivWithinAt (fun r ↦ u r 0) (u τ 1) s τ ∧
      HasDerivWithinAt (fun r ↦ u r 2) (u τ 3) s τ ∧
      ∃ φ'' θ'',
        HasDerivWithinAt (fun r ↦ u r 1) φ'' s τ ∧
        HasDerivWithinAt (fun r ↦ u r 3) θ'' s τ ∧
        IsSphericalILLGPointwise ωHat EHat μ (u τ 0) (u τ 1) φ'' (u τ 2) (u τ 3) θ'' := by
  have hs : Real.sin (u τ 2) ≠ 0 := (sin_pos_of_mem_polesFreeStrip hu).ne'
  constructor
  · intro hd
    rw [hasDerivWithinAt_pi] at hd
    refine ⟨by simpa [sphericalVecField_def] using hd 0,
      by simpa [sphericalVecField_def] using hd 2,
      sphericalVecField ωHat EHat μ (u τ) 1, sphericalVecField ωHat EHat μ (u τ) 3,
      hd 1, hd 3, (isSphericalILLGPointwise_iff_vecField hs _ _).mpr ⟨rfl, rfl⟩⟩
  · rintro ⟨hd0, hd2, φ'', θ'', hd1, hd3, his⟩
    obtain ⟨rfl, rfl⟩ := (isSphericalILLGPointwise_iff_vecField hs φ'' θ'').mp his
    rw [hasDerivWithinAt_pi]
    intro i
    fin_cases i
    · simpa [sphericalVecField_def] using hd0
    · exact hd1
    · simpa [sphericalVecField_def] using hd2
    · exact hd3

/-- Push forward a solution `u` of `u' = sphericalVecField` in `polesFreeStrip` on `[0, T]` to a
rotated iLLG trajectory `x τ = sphericalMap 1 (u τ 2) (u τ 0)`, and equate its pushforward to
the unique global 6D iLLG solution `z` of `Model`. -/
theorem sphericalVecField_eqOn_globalForward_illgSixD
    {ha hHat : EuclideanSpace ℝ (Fin 3)} {D : Fin 3 → ℝ} {α η αHat ηHat ε T : ℝ}
    (h1 : IsHypOne ha hHat ε) (h2 : IsHypTwo α η αHat ηHat ε)
    (hαHat : 0 < αHat) (hηHat : 0 < ηHat)
    {u : ℝ → Fin 4 → ℝ} (hu_cont : ContinuousOn u (Icc 0 T))
    (hu_mem : ∀ τ ∈ Icc 0 T, u τ ∈ polesFreeStrip)
    (hu_d : ∀ τ ∈ Ico 0 T,
      HasDerivAt u
        (sphericalVecField (omegaHat αHat ηHat hHat) (eHatMatrix αHat ηHat hHat D)
          (muParam αHat ε) (u τ)) τ)
    {z : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (hz : IsILLGSixDSol (fun _ ↦ ha) D α η z)
    (hz0 : z 0 = (WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (sphericalMap 1 (u 0 2) (u 0 0))),
      (ηHat * ε ^ 2)⁻¹ • WithLp.toLp 2 (rotC hHat *ᵥ
        WithLp.ofLp (sphericalMapDeriv (u 0 2) (u 0 3) (u 0 0) (u 0 1))))) :
    let scale := ηHat * ε ^ 2
    ∀ t ∈ Icc 0 (scale * T),
      z t =
        (WithLp.toLp 2 (rotC hHat *ᵥ
            WithLp.ofLp (sphericalMap 1 (u (scale⁻¹ * t) 2) (u (scale⁻¹ * t) 0))),
          scale⁻¹ • WithLp.toLp 2 (rotC hHat *ᵥ
            WithLp.ofLp (sphericalMapDeriv (u (scale⁻¹ * t) 2) (u (scale⁻¹ * t) 3)
              (u (scale⁻¹ * t) 0) (u (scale⁻¹ * t) 1)))) := by
  let x : ℝ → EuclideanSpace ℝ (Fin 3) := fun τ ↦ sphericalMap 1 (u τ 2) (u τ 0)
  let x' : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun τ ↦ sphericalMapDeriv (u τ 2) (u τ 3) (u τ 0) (u τ 1)
  let x'' : ℝ → EuclideanSpace ℝ (Fin 3) := fun τ ↦
    sphericalMapSecondDeriv (u τ 2) (u τ 3)
      (sphericalVecField (omegaHat αHat ηHat hHat) (eHatMatrix αHat ηHat hHat D)
        (muParam αHat ε) (u τ) 3)
      (u τ 0) (u τ 1)
      (sphericalVecField (omegaHat αHat ηHat hHat) (eHatMatrix αHat ηHat hHat D)
        (muParam αHat ε) (u τ) 1)
  have hc (i : Fin 4) : ContinuousOn (fun τ ↦ u τ i) (Icc 0 T) :=
    (continuous_apply i).comp_continuousOn hu_cont
  have hx_cont : ContinuousOn x (Icc 0 T) := by
    refine continuousOn_toLp_fun (f := fun τ ↦
      ![1 * Real.sin (u τ 2) * Real.cos (u τ 0),
        1 * Real.sin (u τ 2) * Real.sin (u τ 0),
        1 * Real.cos (u τ 2)]) fun i ↦ ?_
    fin_cases i
    · exact ((continuousOn_const.mul (Real.continuous_sin.comp_continuousOn (hc 2))).mul
        (Real.continuous_cos.comp_continuousOn (hc 0)))
    · exact ((continuousOn_const.mul (Real.continuous_sin.comp_continuousOn (hc 2))).mul
        (Real.continuous_sin.comp_continuousOn (hc 0)))
    · exact continuousOn_const.mul (Real.continuous_cos.comp_continuousOn (hc 2))
  have hx'_cont : ContinuousOn x' (Icc 0 T) := by
    refine continuousOn_toLp_fun (f := fun τ ↦
      ![Real.cos (u τ 2) * Real.cos (u τ 0) * u τ 3 -
          Real.sin (u τ 2) * Real.sin (u τ 0) * u τ 1,
        Real.cos (u τ 2) * Real.sin (u τ 0) * u τ 3 +
          Real.sin (u τ 2) * Real.cos (u τ 0) * u τ 1,
        -(Real.sin (u τ 2) * u τ 3)]) fun i ↦ ?_
    fin_cases i
    · exact (((Real.continuous_cos.comp_continuousOn (hc 2)).mul
        (Real.continuous_cos.comp_continuousOn (hc 0))).mul (hc 3)).sub
        (((Real.continuous_sin.comp_continuousOn (hc 2)).mul
          (Real.continuous_sin.comp_continuousOn (hc 0))).mul (hc 1))
    · exact (((Real.continuous_cos.comp_continuousOn (hc 2)).mul
        (Real.continuous_sin.comp_continuousOn (hc 0))).mul (hc 3)).add
        (((Real.continuous_sin.comp_continuousOn (hc 2)).mul
          (Real.continuous_cos.comp_continuousOn (hc 0))).mul (hc 1))
    · exact ((Real.continuous_sin.comp_continuousOn (hc 2)).mul (hc 3)).neg
  have hx_d : ∀ τ ∈ Ico 0 T, HasDerivWithinAt x (x' τ) (Ici τ) τ := fun τ hτ ↦ by
    have hd := hasDerivAt_pi.mp (hu_d τ hτ)
    have h0 : HasDerivAt (fun r ↦ u r 0) (u τ 1) τ := by
      simpa [sphericalVecField_def] using hd 0
    have h2 : HasDerivAt (fun r ↦ u r 2) (u τ 3) τ := by
      simpa [sphericalVecField_def] using hd 2
    exact (hasDerivAt_sphericalMap h2 h0).hasDerivWithinAt
  have hx'_d : ∀ τ ∈ Ico 0 T, HasDerivWithinAt x' (x'' τ) (Ici τ) τ := fun τ hτ ↦ by
    have hd := hasDerivAt_pi.mp (hu_d τ hτ)
    have h0 : HasDerivAt (fun r ↦ u r 0) (u τ 1) τ := by
      simpa [sphericalVecField_def] using hd 0
    have h2 : HasDerivAt (fun r ↦ u r 2) (u τ 3) τ := by
      simpa [sphericalVecField_def] using hd 2
    exact (hasDerivAt_sphericalMapDeriv h2 (hd 3) h0 (hd 1)).hasDerivWithinAt
  have hx_norm : ∀ τ ∈ Icc 0 T, ‖x τ‖ = 1 := fun τ _ ↦ norm_sphericalMap_unit _ _
  have hx_ode : ∀ τ ∈ Icc 0 T,
      IsRotILLGPointwise αHat ηHat hHat D (muParam αHat ε) (x τ) (x' τ) (x'' τ) := fun τ hτ ↦ by
    rw [isRotILLGPointwise_spherical_iff]
    exact (isSphericalILLGPointwise_iff_vecField
      (sin_pos_of_mem_polesFreeStrip (hu_mem τ hτ)).ne' _ _).mpr ⟨rfl, rfl⟩
  exact rotILLG_eqOn_globalForward_illgSixD h1 h2 hαHat hηHat hx_cont hx'_cont hx_d hx'_d
    hx_norm hx_ode hz hz0

end SphericalODE

end Dynamics.InertialLLG
