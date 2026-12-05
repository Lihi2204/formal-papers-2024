module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renata Kallosh, Andrei Linde, "Landscape of
   Modular Cosmology", arXiv:2411.07552 (v1), https://arxiv.org/abs/2411.07552. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07552.KillingFamilies

import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold

/-!
# Saddle-Point Geometry at the Origin of New Killing Coordinate Families

Formalization of Summary Bullet 3 of Section 7.1 (`MM01111.tex`, lines 887–888):

* Centering at `g • i`: `killingFamilyPos_origin` and `killingFamilyNeg_origin`.
* Vanishing gradient at `(0, 0)`: `fderiv_alphaAttractorPotential_killingFamilyPos_origin` and
  `fderiv_alphaAttractorPotential_killingFamilyNeg_origin`.
* Principal orthonormal directions `saddleMinDir` and `saddleMaxDir` and strict non-degenerate
  saddle-point theorems `deriv_alphaAttractorPotential_killingFamilyPos_saddleMinDir`,
  `deriv_alphaAttractorPotential_killingFamilyPos_saddleMaxDir`, and
  `strictSaddle_alphaAttractorPotential_killingFamilyPos_origin`.

All proofs use only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_07552

open Bundle Complex Filter Manifold ModularForm Real Set Topology UpperHalfPlane
open scoped ContDiff Manifold MatrixGroups

section SummaryBulletThree

/-- **Summary Bullet 3 (Centering Pos)**: at the origin `(0, 0)`, `killingFamilyPos` is centered
at the saddle point `g • i`. -/
theorem killingFamilyPos_origin (g : SL(2, ℤ)) (α : ℝ) (hα : 0 < α) :
    killingFamilyPos g α hα ⟨(0, 0), (mem_killingStrip_iff α (0, 0)).mpr (by simp [Real.pi_pos])⟩ =
      g • UpperHalfPlane.I := by
  have hkd : killingDiffeo α hα ⟨(0, 0), (mem_killingStrip_iff α (0, 0)).mpr
      (by simp [Real.pi_pos])⟩ = UpperHalfPlane.I := by
    apply UpperHalfPlane.ext
    rw [killingDiffeo_coe, killingComplex_apply]
    simp
  rw [killingFamilyPos_apply, hkd, restrictedUpperMatrix_smul_I]

/-- **Summary Bullet 3 (Centering Neg)**: at the origin `(0, 0)`, `killingFamilyNeg` is also
centered at the saddle point `g • i`. -/
theorem killingFamilyNeg_origin (g : SL(2, ℤ)) (α : ℝ) (hα : 0 < α) :
    killingFamilyNeg g α hα ⟨(0, 0), (mem_killingStrip_iff α (0, 0)).mpr (by simp [Real.pi_pos])⟩ =
      g • UpperHalfPlane.I := by
  rw [killingFamilyNeg_eq_killingFamilyPos_neg]
  have h0 : (⟨(-(0 : ℝ), -(0 : ℝ)), neg_mem_killingStrip
      ((mem_killingStrip_iff α (0, 0)).mpr (by simp [Real.pi_pos]))⟩ : ↥(killingStrip α)) =
      ⟨(0, 0), (mem_killingStrip_iff α (0, 0)).mpr (by simp [Real.pi_pos])⟩ := by
    apply Subtype.ext; simp
  rw [h0, killingFamilyPos_origin]

private theorem differentiableAt_alphaAttractorPotential_comp (V₀ : ℝ) (z : ℍ) :
    DifferentiableAt ℝ (fun w : ℂ ↦ alphaAttractorPotential V₀ (UpperHalfPlane.ofComplex w))
      (z : ℂ) := by
  have hj_at : DifferentiableAt ℂ (TauCeti.ModularForm.j ∘ UpperHalfPlane.ofComplex) (z : ℂ) :=
    (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex TauCeti.ModularForm.j_mdifferentiable
      z.im_pos).differentiableAt
  have hj_r : DifferentiableAt ℝ (TauCeti.ModularForm.j ∘ UpperHalfPlane.ofComplex) (z : ℂ) :=
    hj_at.restrictScalars ℝ
  have hnsq_d : Differentiable ℝ (fun w : ℂ ↦ Complex.normSq w + jISq) := by
    have heq : (fun w : ℂ ↦ Complex.normSq w + jISq) =
        fun w : ℂ ↦ w.re * w.re + w.im * w.im + jISq := by
      ext w; rw [Complex.normSq_apply]
    rw [heq]
    exact ((Complex.reCLM.differentiable.mul Complex.reCLM.differentiable).add
      (Complex.imCLM.differentiable.mul Complex.imCLM.differentiable)).add_const _
  have hgt : 0 < Complex.normSq (TauCeti.ModularForm.j z) + jISq := by
    have h1 : (1 : ℝ) < jISq := by rw [jISq_eq]; norm_num
    linarith [Complex.normSq_nonneg (TauCeti.ModularForm.j z)]
  have hlog_d : DifferentiableAt ℝ Real.log (Complex.normSq (TauCeti.ModularForm.j z) + jISq) :=
    Real.differentiableAt_log hgt.ne'
  have hlog_ne : Real.log (Complex.normSq (TauCeti.ModularForm.j z) + jISq) ≠ 0 :=
    (log_normSq_j_add_jISq_pos z).ne'
  let Φ : ℝ → ℝ := fun s ↦ V₀ * (1 - Real.log jISq / Real.log s)
  have hΦ_d : DifferentiableAt ℝ Φ (Complex.normSq (TauCeti.ModularForm.j z) + jISq) :=
    (differentiableAt_const V₀).mul
      ((differentiableAt_const (1 : ℝ)).sub
        ((differentiableAt_const (Real.log jISq)).div hlog_d hlog_ne))
  have hz_eq : (TauCeti.ModularForm.j ∘ UpperHalfPlane.ofComplex) (z : ℂ) =
      TauCeti.ModularForm.j z := by
    simp [UpperHalfPlane.ofComplex_apply_of_im_pos z.im_pos]
  have hcomp_nsq : DifferentiableAt ℝ
      (fun w : ℂ ↦ Complex.normSq ((TauCeti.ModularForm.j ∘ UpperHalfPlane.ofComplex) w) + jISq)
      (z : ℂ) :=
    hnsq_d.differentiableAt.comp (z : ℂ) hj_r
  have heq_pot : (fun w : ℂ ↦ alphaAttractorPotential V₀ (UpperHalfPlane.ofComplex w)) =
      Φ ∘ fun w : ℂ ↦
        Complex.normSq ((TauCeti.ModularForm.j ∘ UpperHalfPlane.ofComplex) w) + jISq := by
    ext w
    simp [Φ, alphaAttractorPotential_apply]
  rw [← hz_eq] at hΦ_d
  rw [heq_pot]
  exact hΦ_d.comp (z : ℂ) hcomp_nsq

/-- **Summary Bullet 3 (Critical Point at Origin, Pos)**: `(0, 0)` is a critical point of the
potential in `killingFamilyPos`. -/
theorem fderiv_alphaAttractorPotential_killingFamilyPos_origin (g : SL(2, ℤ)) (V₀ α : ℝ)
    (hα : 0 < α) :
    fderiv ℝ (fun x : ℝ × ℝ ↦
      if hx : |kappa α * x.2| < Real.pi / 2 then
        alphaAttractorPotential V₀ (killingFamilyPos g α hα ⟨x, (mem_killingStrip_iff α x).mpr hx⟩)
      else 0) (0, 0) = 0 := by
  let F : ℝ × ℝ → ℂ := fun x ↦
    killingComplex α x / (bottomSqSum g : ℂ) + (crossDot g : ℂ) / (bottomSqSum g : ℂ)
  have hstrip : ∀ᶠ x in 𝓝 ((0 : ℝ), (0 : ℝ)), |kappa α * x.2| < Real.pi / 2 :=
    ((continuous_const.mul continuous_snd).abs).continuousAt.eventually
      (Iio_mem_nhds (by simp [Real.pi_pos]))
  have hev : (fun x : ℝ × ℝ ↦ if hx : |kappa α * x.2| < Real.pi / 2 then
        alphaAttractorPotential V₀
          (killingFamilyPos g α hα ⟨x, (mem_killingStrip_iff α x).mpr hx⟩) else 0) =ᶠ[𝓝 (0, 0)]
      (fun z : ℂ ↦ alphaAttractorPotential V₀ (UpperHalfPlane.ofComplex z)) ∘ F := by
    filter_upwards [hstrip] with x hx
    rw [dite_eq_left hx, Function.comp_apply]
    have hx' : x ∈ killingStrip α := (mem_killingStrip_iff α x).mpr hx
    have hcoe : ((killingFamilyPos g α hα ⟨x, hx'⟩ : ℍ) : ℂ) = F x := by
      rw [killingFamilyPos_coe g α hα]
      simp [F, killingComplex_apply]
    have hof : UpperHalfPlane.ofComplex (F x) = killingFamilyPos g α hα ⟨x, hx'⟩ := by
      rw [← hcoe, UpperHalfPlane.ofComplex_apply_of_im_pos
        (killingFamilyPos g α hα ⟨x, hx'⟩).im_pos]
    rw [hof]
  have hF0 : F (0, 0) = ((g • UpperHalfPlane.I : ℍ) : ℂ) := by
    have h0 : (0, 0) ∈ killingStrip α := (mem_killingStrip_iff α (0, 0)).mpr (by simp [Real.pi_pos])
    have hk := killingFamilyPos_coe g α hα ⟨(0, 0), h0⟩
    rw [killingFamilyPos_origin] at hk
    simpa [F, killingComplex_apply] using hk.symm
  have hF_diff : DifferentiableAt ℝ F (0, 0) := by
    have hlin : ContDiff ℝ ∞ (fun x : ℝ × ℝ ↦ (kappa α : ℂ) * ((x.1 : ℂ) - Complex.I * x.2)) :=
      contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp contDiff_fst).sub
        (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)))
    have hkc : ContDiff ℝ ∞ (killingComplex α) := by
      have hkeq : killingComplex α =
          fun x : ℝ × ℝ ↦ Complex.I * Complex.exp ((kappa α : ℂ) * ((x.1 : ℂ) - Complex.I * x.2)) :=
        funext (killingComplex_apply α)
      rw [hkeq]
      exact contDiff_const.mul hlin.cexp
    have hF_cd : ContDiff ℝ ∞ F := (hkc.div_const (bottomSqSum g : ℂ)).add contDiff_const
    exact hF_cd.differentiable (by simp) (0, 0)
  have hV_diff : DifferentiableAt ℝ
      (fun z : ℂ ↦ alphaAttractorPotential V₀ (UpperHalfPlane.ofComplex z)) (F (0, 0)) := by
    rw [hF0]; exact differentiableAt_alphaAttractorPotential_comp V₀ (g • UpperHalfPlane.I)
  rw [hev.fderiv_eq, fderiv_comp (0, 0) hV_diff hF_diff, hF0,
    fderiv_alphaAttractorPotential_smul_I V₀ g, ContinuousLinearMap.zero_comp]

/-- **Summary Bullet 3 (Critical Point at Origin, Neg)**: `(0, 0)` is a critical point of the
potential in `killingFamilyNeg`. -/
theorem fderiv_alphaAttractorPotential_killingFamilyNeg_origin (g : SL(2, ℤ)) (V₀ α : ℝ)
    (hα : 0 < α) :
    fderiv ℝ (fun x : ℝ × ℝ ↦
      if hx : |kappa α * x.2| < Real.pi / 2 then
        alphaAttractorPotential V₀ (killingFamilyNeg g α hα ⟨x, (mem_killingStrip_iff α x).mpr hx⟩)
      else 0) (0, 0) = 0 := by
  have heq : (fun x : ℝ × ℝ ↦ if hx : |kappa α * x.2| < Real.pi / 2 then
        alphaAttractorPotential V₀
          (killingFamilyNeg g α hα ⟨x, (mem_killingStrip_iff α x).mpr hx⟩) else 0) =
      fun x : ℝ × ℝ ↦ if hx : |kappa α * x.2| < Real.pi / 2 then
        alphaAttractorPotential V₀
          (killingFamilyPos g α hα ⟨x, (mem_killingStrip_iff α x).mpr hx⟩) else 0 := by
    ext x
    split_ifs with hx
    · rw [killingFamilyNeg_eq_smul, alphaAttractorPotential_smul_SL2Z]
    · rfl
  rw [heq]
  exact fderiv_alphaAttractorPotential_killingFamilyPos_origin g V₀ α hα

/-- Orthonormal principal direction in `(φ̃, ϑ)`-space along which `killingFamilyPos` has a strict
local minimum at `(0, 0)`: `((d² - c²) / (c² + d²), 2 c d / (c² + d²))`. -/
def saddleMinDir (g : SL(2, ℤ)) : ℝ × ℝ :=
  (((g 1 1 : ℝ) ^ 2 - (g 1 0 : ℝ) ^ 2) / bottomSqSum g,
    2 * (g 1 0 : ℝ) * (g 1 1 : ℝ) / bottomSqSum g)

/-- Orthonormal principal direction in `(φ̃, ϑ)`-space along which `killingFamilyPos` has a strict
local maximum at `(0, 0)`: `(-2 c d / (c² + d²), (d² - c²) / (c² + d²))`. -/
def saddleMaxDir (g : SL(2, ℤ)) : ℝ × ℝ :=
  (-(2 * (g 1 0 : ℝ) * (g 1 1 : ℝ) / bottomSqSum g),
    ((g 1 1 : ℝ) ^ 2 - (g 1 0 : ℝ) ^ 2) / bottomSqSum g)

theorem saddleMinDir_orthonormal (g : SL(2, ℤ)) :
    (saddleMinDir g).1 ^ 2 + (saddleMinDir g).2 ^ 2 = 1 ∧
      (saddleMaxDir g).1 ^ 2 + (saddleMaxDir g).2 ^ 2 = 1 ∧
      (saddleMinDir g).1 * (saddleMaxDir g).1 + (saddleMinDir g).2 * (saddleMaxDir g).2 = 0 := by
  have hb : bottomSqSum g ≠ 0 := bottomSqSum_ne_zero g
  simp only [saddleMinDir, saddleMaxDir]
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hb]
    rw [bottomSqSum_apply]
    ring
  · field_simp [hb]
    rw [bottomSqSum_apply]
    ring
  · ring

private theorem analyticAt_j_ofComplex' {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    AnalyticAt ℂ (TauCeti.ModularForm.j ∘ UpperHalfPlane.ofComplex) z :=
  TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex TauCeti.ModularForm.j_mdifferentiable hz

private theorem secondDeriv_potential_along_curve_I {V₀ : ℝ} {γ : ℝ → ℂ} (hγ0 : γ 0 = Complex.I)
    (hγ_cd : ContDiffAt ℝ 2 γ 0) :
    deriv (fun t : ℝ ↦ alphaAttractorPotential V₀ (UpperHalfPlane.ofComplex (γ t))) 0 = 0 ∧
      deriv (deriv (fun t : ℝ ↦ alphaAttractorPotential V₀ (UpperHalfPlane.ofComplex (γ t)))) 0 =
        2 * 1728 * (V₀ * Real.log jISq / (2 * jISq * Real.log (2 * jISq) ^ 2)) *
          (deriv γ 0 ^ 2 *
            deriv (deriv (TauCeti.ModularForm.j ∘ UpperHalfPlane.ofComplex)) Complex.I).re := by
  let u : ℂ → ℂ := TauCeti.ModularForm.j ∘ UpperHalfPlane.ofComplex
  let w : ℝ → ℂ := u ∘ γ
  let g : ℝ → ℝ := fun t ↦ Complex.normSq (w t) + jISq
  let Φ : ℝ → ℝ := fun s ↦ V₀ * (1 - Real.log jISq / Real.log s)
  let ssf : ℝ := V₀ * Real.log jISq / (2 * jISq * Real.log (2 * jISq) ^ 2)
  have hγ_mem : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ UpperHalfPlane.upperHalfPlaneSet :=
    hγ_cd.continuousAt.preimage_mem_nhds
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (by rw [hγ0]; simp))
  have hderiv_ev : deriv w =ᶠ[𝓝 (0 : ℝ)] fun t ↦ deriv γ t * deriv u (γ t) := by
    filter_upwards [hγ_mem, hγ_cd.eventually_differentiableAt (by norm_num)] with t ht hγt
    have hfd : HasFDerivAt u
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv u (γ t))).restrictScalars ℝ) (γ t) :=
      (analyticAt_j_ofComplex' ht).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have hdw : HasDerivAt w (deriv u (γ t) * deriv γ t) t := by
      simpa [smul_eq_mul, mul_comm] using hfd.comp_hasDerivAt t hγt.hasDerivAt
    rw [hdw.deriv, mul_comm]
  have hw_d0 : deriv w 0 = 0 := by rw [hderiv_ev.eq_of_nhds, hγ0, deriv_j_ofComplex_I, mul_zero]
  have hduI : AnalyticAt ℂ u Complex.I := analyticAt_j_ofComplex' (z := Complex.I) (by simp)
  have hw_dd0 : deriv (deriv w) 0 = deriv γ 0 ^ 2 * deriv (deriv u) Complex.I := by
    have hfd : HasFDerivAt (deriv u)
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv (deriv u) Complex.I)).restrictScalars ℝ)
        Complex.I := hduI.deriv.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    rw [← hγ0] at hfd
    have hdu_comp := hfd.comp_hasDerivAt 0 (hγ_cd.differentiableAt (by norm_num)).hasDerivAt
    rw [hγ0] at hdu_comp
    have hdu_γ : HasDerivAt (deriv u ∘ γ) (deriv (deriv u) Complex.I * deriv γ 0) 0 := by
      refine hdu_comp.congr_deriv ?_
      simp [smul_eq_mul, mul_comm]
    have hd_prod := hγ_cd.differentiableAt_deriv_two.hasDerivAt.mul hdu_γ
    rw [hderiv_ev.deriv_eq]
    change deriv (deriv γ * (deriv u ∘ γ)) 0 = _
    rw [hd_prod.deriv, Function.comp_apply, hγ0, deriv_j_ofComplex_I, mul_zero, zero_add]; ring
  have hw_cd : ContDiffAt ℝ 2 w 0 := by
    have hu_cd : ContDiffAt ℝ 2 u Complex.I :=
      (hduI.contDiffAt (n := (2 : ℕ∞))).restrict_scalars ℝ
    rw [← hγ0] at hu_cd; exact hu_cd.comp 0 hγ_cd
  have hw0 : w 0 = 1728 := by
    simp [w, u, hγ0, ← UpperHalfPlane.coe_I, UpperHalfPlane.ofComplex_apply_of_im_pos]
  let wre : ℝ → ℝ := fun t ↦ (w t).re
  let wim : ℝ → ℝ := fun t ↦ (w t).im
  have hwre_cd : ContDiffAt ℝ 2 wre 0 := Complex.reCLM.contDiff.contDiffAt.comp 0 hw_cd
  have hwim_cd : ContDiffAt ℝ 2 wim 0 := Complex.imCLM.contDiff.contDiffAt.comp 0 hw_cd
  have hre_deriv : deriv wre =ᶠ[𝓝 (0 : ℝ)] fun t ↦ (deriv w t).re := by
    filter_upwards [hw_cd.eventually_differentiableAt (by norm_num)] with t ht
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt).deriv
  have h1lt : (1 : ℝ) < jISq := by rw [jISq_eq]; norm_num
  have hg_cd : ContDiffAt ℝ 2 g 0 :=
    ((hwre_cd.mul hwre_cd).add (hwim_cd.mul hwim_cd)).add contDiffAt_const
  have hg_deriv_ev : deriv g =ᶠ[𝓝 (0 : ℝ)]
      fun t ↦ 2 * wre t * deriv wre t + 2 * wim t * deriv wim t := by
    filter_upwards [hwre_cd.eventually_differentiableAt (by norm_num),
      hwim_cd.eventually_differentiableAt (by norm_num)] with t hrt hit
    have hg_t : HasDerivAt (fun s ↦ wre s * wre s + wim s * wim s + jISq)
        ((deriv wre t * wre t + wre t * deriv wre t) +
          (deriv wim t * wim t + wim t * deriv wim t) + 0) t :=
      ((hrt.hasDerivAt.mul hrt.hasDerivAt).add
        (hit.hasDerivAt.mul hit.hasDerivAt)).add (hasDerivAt_const t jISq)
    have hge : g = fun s ↦ wre s * wre s + wim s * wim s + jISq := by
      ext s; simp only [g, wre, wim, Complex.normSq_apply]
    rw [hge, hg_t.deriv]; ring
  have hdwre0 : deriv wre 0 = 0 := by rw [hre_deriv.eq_of_nhds, hw_d0, Complex.zero_re]
  have hdwim0 : deriv wim 0 = 0 := by
    change deriv (Complex.imCLM ∘ w) 0 = 0
    rw [(Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0
      (hw_cd.differentiableAt (by norm_num)).hasDerivAt).deriv, hw_d0]; simp
  have hdg0 : deriv g 0 = 0 := by rw [hg_deriv_ev.eq_of_nhds, hdwre0, hdwim0]; ring
  have hddwre0 : deriv (deriv wre) 0 = (deriv (deriv w) 0).re := by
    rw [hre_deriv.deriv_eq]
    change deriv (Complex.reCLM ∘ deriv w) 0 = (deriv (deriv w) 0).re
    rw [(Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
      hw_cd.differentiableAt_deriv_two.hasDerivAt).deriv]; rfl
  have hddg0 : deriv (deriv g) 0 = 2 * 1728 * (deriv (deriv w) 0).re := by
    have h1 : HasDerivAt (fun t ↦ 2 * wre t) (2 * deriv wre 0) 0 :=
      (hwre_cd.differentiableAt (by norm_num)).hasDerivAt.const_mul 2
    have h3 : HasDerivAt (fun t ↦ 2 * wim t) (2 * deriv wim 0) 0 :=
      (hwim_cd.differentiableAt (by norm_num)).hasDerivAt.const_mul 2
    have hsum := (h1.mul hwre_cd.differentiableAt_deriv_two.hasDerivAt).add
      (h3.mul hwim_cd.differentiableAt_deriv_two.hasDerivAt)
    rw [hg_deriv_ev.deriv_eq]
    change deriv ((fun t ↦ 2 * wre t) * deriv wre + (fun t ↦ 2 * wim t) * deriv wim) 0 = _
    rw [hsum.deriv]; simp only [wre, wim, hw0] at hdwre0 hdwim0 ⊢; rw [hdwre0, hdwim0, hddwre0]
    norm_num
  let M : ℝ → ℝ := fun s ↦ V₀ * Real.log jISq / (s * Real.log s ^ 2)
  have hΦ_deriv_ev : deriv (Φ ∘ g) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ M (g t) * deriv g t := by
    filter_upwards [hg_cd.eventually_differentiableAt (by norm_num)] with t hgt
    have hg_gt1 : 1 < g t := by dsimp only [g]; linarith [h1lt, Complex.normSq_nonneg (w t)]
    have hlog_ne : Real.log (g t) ≠ 0 := (Real.log_pos hg_gt1).ne'
    have hinv_hd : HasDerivAt (fun s ↦ (Real.log s)⁻¹) (-(Real.log (g t) ^ 2)⁻¹ * (g t)⁻¹)
        (g t) :=
      (hasDerivAt_inv hlog_ne).comp (g t) (Real.hasDerivAt_log (by linarith))
    have hΦ_hd : HasDerivAt Φ (M (g t)) (g t) := by
      refine (((hasDerivAt_const (g t) (1 : ℝ)).sub
        (by simpa [div_eq_mul_inv] using hinv_hd.const_mul (Real.log jISq))).const_mul
          V₀).congr_deriv ?_
      simp only [M]; field_simp [show g t ≠ 0 by linarith, hlog_ne]; ring
    exact (hΦ_hd.comp t hgt.hasDerivAt).deriv
  have heq_V :
      (fun t : ℝ ↦ alphaAttractorPotential V₀ (UpperHalfPlane.ofComplex (γ t))) = Φ ∘ g := by
    funext t
    rw [Function.comp_apply, alphaAttractorPotential_apply]
    simp only [Φ, g, w, u, Function.comp_apply]
  rw [heq_V]
  refine ⟨by rw [hΦ_deriv_ev.eq_of_nhds, hdg0, mul_zero], ?_⟩
  have hg0 : g 0 = 2 * jISq := by
    dsimp only [g]; rw [hw0, jISq_eq]; norm_num [Complex.normSq_apply]
  have hM_diff : DifferentiableAt ℝ (fun t ↦ M (g t)) 0 := by
    have hg0_gt1 : 1 < g 0 := by rw [hg0]; linarith [h1lt]
    have hM_at : DifferentiableAt ℝ M (g 0) := (differentiableAt_const _).div
      (differentiableAt_id.mul ((Real.differentiableAt_log (by linarith)).pow 2))
      (mul_ne_zero (by linarith) (pow_ne_zero 2 (Real.log_pos hg0_gt1).ne'))
    exact hM_at.comp 0 (hg_cd.differentiableAt (by norm_num))
  have hprod := hM_diff.hasDerivAt.mul hg_cd.differentiableAt_deriv_two.hasDerivAt
  rw [hΦ_deriv_ev.deriv_eq]
  change deriv ((fun t ↦ M (g t)) * deriv g) 0 = _
  rw [hprod.deriv, hdg0, mul_zero, zero_add, hg0, hddg0, hw_dd0]
  dsimp only [M, ssf]; ring

private theorem strictLocalMin_of_deriv_zero_secondDeriv_pos' {f : ℝ → ℝ}
    (hf_cd : ContDiffAt ℝ 2 f 0) (hd : deriv f 0 = 0) (hdd : 0 < deriv (deriv f) 0) :
    ∀ᶠ t in nhdsWithin 0 {0}ᶜ, f 0 < f t := by
  have hdd_pos : ∀ᶠ t in 𝓝 (0 : ℝ), (0 < t → 0 < deriv f t) ∧ (t < 0 → deriv f t < 0) := by
    have htend := hf_cd.differentiableAt_deriv_two.hasDerivAt.tendsto_slope_zero
    rw [hd] at htend
    filter_upwards [eventually_nhdsWithin_iff.mp (htend (Ioi_mem_nhds hdd))] with t ht
    simp only [smul_eq_mul, sub_zero, mem_Ioi, zero_add] at ht
    refine ⟨fun htp ↦ ?_, fun htn ↦ ?_⟩
    · have := mul_pos htp (ht htp.ne'); rwa [mul_inv_cancel_left₀ htp.ne'] at this
    · have := mul_neg_of_neg_of_pos htn (ht htn.ne); rwa [mul_inv_cancel_left₀ htn.ne] at this
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp
    ((hf_cd.eventually_differentiableAt (by norm_num)).and hdd_pos)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds 0 hδ_pos] with t ht hne
  have hcont_on : ContinuousOn f (Metric.ball 0 δ) :=
    fun s hs ↦ (hδ hs).1.continuousAt.continuousWithinAt
  have hball : ∀ {a b}, a ∈ Metric.ball (0 : ℝ) δ → b ∈ Metric.ball (0 : ℝ) δ →
      Set.Icc a b ⊆ Metric.ball 0 δ := fun ha hb s hs ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at ha hb ⊢
    constructor <;> linarith [hs.1, hs.2]
  rcases lt_trichotomy t 0 with htn | rfl | htp
  · have hsub := hball ht (Metric.mem_ball_self hδ_pos)
    refine strictAntiOn_of_deriv_neg (convex_Icc t 0) (hcont_on.mono hsub) (fun s hs ↦ ?_)
      (Set.left_mem_Icc.mpr htn.le) (Set.right_mem_Icc.mpr htn.le) htn
    rw [interior_Icc] at hs; exact (hδ (hsub (Ioo_subset_Icc_self hs))).2.2 hs.2
  · exact False.elim (hne rfl)
  · have hsub := hball (Metric.mem_ball_self hδ_pos) ht
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 t) (hcont_on.mono hsub) (fun s hs ↦ ?_)
      (Set.left_mem_Icc.mpr htp.le) (Set.right_mem_Icc.mpr htp.le) htp
    rw [interior_Icc] at hs; exact (hδ (hsub (Ioo_subset_Icc_self hs))).2.1 hs.1

private theorem killingFamilyPos_ray_deriv (g : SL(2, ℤ)) (V₀ α : ℝ) (hα : 0 < α)
    (u : ℝ × ℝ) :
    let f : ℝ → ℝ := fun t ↦
      if ht : |kappa α * (t * u.2)| < Real.pi / 2 then
        alphaAttractorPotential V₀
          (killingFamilyPos g α hα ⟨(t * u.1, t * u.2), (mem_killingStrip_iff α _).mpr ht⟩)
      else 0
    let w₀ : ℂ := ((g 1 0 : ℂ) * Complex.I + g 1 1) ^ 2 *
      (Complex.I * kappa α * ((u.1 : ℂ) - Complex.I * u.2) / (bottomSqSum g : ℂ))
    deriv f 0 = 0 ∧
      deriv (deriv f) 0 =
        2 * 1728 * (V₀ * Real.log jISq / (2 * jISq * Real.log (2 * jISq) ^ 2)) *
          (w₀ ^ 2 *
            deriv (deriv (TauCeti.ModularForm.j ∘ UpperHalfPlane.ofComplex)) Complex.I).re ∧
      ContDiffAt ℝ 2 f 0 := by
  intro f w₀
  let γ : ℝ → ℂ := fun t ↦
    Complex.I * Complex.exp ((kappa α : ℂ) * ((t : ℂ) * u.1 - Complex.I * (t * u.2))) /
      (bottomSqSum g : ℂ) + (crossDot g : ℂ) / (bottomSqSum g : ℂ)
  let z₀ : ℍ := g • UpperHalfPlane.I
  let φ : ℂ → ℂ := fun z ↦ ((g⁻¹ 0 0 : ℂ) * z + g⁻¹ 0 1) / ((g⁻¹ 1 0 : ℂ) * z + g⁻¹ 1 1)
  have hden : (g⁻¹ 1 0 : ℂ) * (z₀ : ℂ) + g⁻¹ 1 1 ≠ 0 := by
    have hnz := UpperHalfPlane.denom_ne_zero ((g⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℝ) z₀
    simp only [UpperHalfPlane.denom] at hnz
    exact_mod_cast hnz
  have hφa : AnalyticAt ℂ φ (z₀ : ℂ) :=
    ((analyticAt_const.mul analyticAt_id).add analyticAt_const).div
      ((analyticAt_const.mul analyticAt_id).add analyticAt_const) hden
  have hφ_all : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
      φ z = ((g⁻¹ • UpperHalfPlane.ofComplex z : ℍ) : ℂ) := fun z hz ↦ by
    rw [ModularGroup.sl_moeb, UpperHalfPlane.coe_smul_of_det_pos (by simp)]
    simp only [φ, UpperHalfPlane.num, UpperHalfPlane.denom,
      UpperHalfPlane.ofComplex_apply_of_im_pos hz, UpperHalfPlane.coe_mk]
    norm_cast
  have hφ_z₀ : φ (z₀ : ℂ) = Complex.I := by
    rw [hφ_all (z₀ : ℂ) z₀.im_pos, UpperHalfPlane.ofComplex_apply_of_im_pos z₀.im_pos,
      UpperHalfPlane.mk_coe, inv_smul_smul, UpperHalfPlane.coe_I]
  have hγ_cd : ContDiff ℝ 2 γ := by
    have hlin : ContDiff ℝ 2 (fun t : ℝ ↦
        (kappa α : ℂ) * ((t : ℂ) * u.1 - Complex.I * (t * u.2))) :=
      contDiff_const.mul
        (((Complex.ofRealCLM.contDiff.comp contDiff_id).mul contDiff_const).sub
          (contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp contDiff_id).mul contDiff_const)))
    exact ((contDiff_const.mul hlin.cexp).div_const (bottomSqSum g : ℂ)).add contDiff_const
  have hγ0 : γ 0 = (z₀ : ℂ) := by
    have h0 : (0, 0) ∈ killingStrip α := (mem_killingStrip_iff α (0, 0)).mpr (by simp [Real.pi_pos])
    have hk := killingFamilyPos_coe g α hα ⟨(0, 0), h0⟩
    rw [killingFamilyPos_origin] at hk
    simpa [γ, z₀] using hk.symm
  have hstrip : ∀ᶠ t in 𝓝 (0 : ℝ), |kappa α * (t * u.2)| < Real.pi / 2 :=
    ((continuous_const.mul (continuous_id.mul continuous_const)).abs).continuousAt.eventually
      (Iio_mem_nhds (by simp [Real.pi_pos]))
  let ψ : ℝ → ℂ := φ ∘ γ
  have hψ0 : ψ 0 = Complex.I := by
    change φ (γ 0) = Complex.I
    rw [hγ0, hφ_z₀]
  have hψ_cd : ContDiffAt ℝ 2 ψ 0 := by
    have hφ_r : ContDiffAt ℝ 2 φ (z₀ : ℂ) := (hφa.contDiffAt (n := (2 : ℕ∞))).restrict_scalars ℝ
    rw [← hγ0] at hφ_r
    exact hφ_r.comp 0 hγ_cd.contDiffAt
  have hev_f : f =ᶠ[𝓝 (0 : ℝ)]
      fun t ↦ alphaAttractorPotential V₀ (UpperHalfPlane.ofComplex (ψ t)) := by
    filter_upwards [hstrip] with t ht
    have hx' : (t * u.1, t * u.2) ∈ killingStrip α := (mem_killingStrip_iff α _).mpr ht
    have hγ_coe : ((killingFamilyPos g α hα ⟨(t * u.1, t * u.2), hx'⟩ : ℍ) : ℂ) = γ t := by
      rw [killingFamilyPos_coe g α hα]
      simp [γ]
    have hγ_im : γ t ∈ UpperHalfPlane.upperHalfPlaneSet := by
      rw [← hγ_coe]; exact (killingFamilyPos g α hα ⟨(t * u.1, t * u.2), hx'⟩).im_pos
    have hψ_coe : ψ t = ((g⁻¹ • killingFamilyPos g α hα ⟨(t * u.1, t * u.2), hx'⟩ : ℍ) : ℂ) := by
      change φ (γ t) = _
      rw [hφ_all (γ t) hγ_im, ← hγ_coe,
        UpperHalfPlane.ofComplex_apply_of_im_pos (killingFamilyPos g α hα ⟨(t * u.1, t * u.2),
          hx'⟩).im_pos, UpperHalfPlane.mk_coe]
    have hψ_im : 0 < (ψ t).im := by
      rw [hψ_coe]; exact (g⁻¹ • killingFamilyPos g α hα ⟨(t * u.1, t * u.2), hx'⟩).im_pos
    have hof : UpperHalfPlane.ofComplex (ψ t) =
        g⁻¹ • killingFamilyPos g α hα ⟨(t * u.1, t * u.2), hx'⟩ := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos hψ_im]
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.coe_mk, hψ_coe]
    have hft : f t =
        alphaAttractorPotential V₀ (killingFamilyPos g α hα ⟨(t * u.1, t * u.2), hx'⟩) :=
      dite_eq_left ht
    rw [hft, hof, alphaAttractorPotential_smul_SL2Z]
  have hγ_deriv : deriv γ 0 =
      Complex.I * kappa α * ((u.1 : ℂ) - Complex.I * u.2) / (bottomSqSum g : ℂ) := by
    have hlin_d : HasDerivAt (fun t : ℝ ↦
        (kappa α : ℂ) * ((t : ℂ) * u.1 - Complex.I * (t * u.2)))
        ((kappa α : ℂ) * ((u.1 : ℂ) - Complex.I * u.2)) 0 := by
      have hid := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id 0))
      have hd1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * u.1) (u.1 : ℂ) 0 := by
        simpa using hid.mul_const (u.1 : ℂ)
      have hd2 : HasDerivAt (fun t : ℝ ↦ Complex.I * ((t : ℂ) * u.2)) (Complex.I * u.2) 0 := by
        simpa using (hid.mul_const (u.2 : ℂ)).const_mul Complex.I
      simpa [mul_assoc] using (hd1.sub hd2).const_mul (kappa α : ℂ)
    have hγ_d := (((hlin_d.cexp).const_mul Complex.I).div_const (bottomSqSum g : ℂ)).add_const
      ((crossDot g : ℂ) / (bottomSqSum g : ℂ))
    simpa [γ, mul_zero, sub_zero, Complex.exp_zero, mul_one, mul_assoc] using hγ_d.deriv
  have hφ_deriv : deriv φ (z₀ : ℂ) = ((g 1 0 : ℂ) * Complex.I + g 1 1) ^ 2 := by
    have hnum_d : HasDerivAt (fun z : ℂ ↦ (g⁻¹ 0 0 : ℂ) * z + g⁻¹ 0 1) (g⁻¹ 0 0 : ℂ) (z₀ : ℂ) := by
      simpa using ((hasDerivAt_id (z₀ : ℂ)).const_mul (g⁻¹ 0 0 : ℂ)).add_const (g⁻¹ 0 1 : ℂ)
    have hden_d : HasDerivAt (fun z : ℂ ↦ (g⁻¹ 1 0 : ℂ) * z + g⁻¹ 1 1) (g⁻¹ 1 0 : ℂ) (z₀ : ℂ) := by
      simpa using ((hasDerivAt_id (z₀ : ℂ)).const_mul (g⁻¹ 1 0 : ℂ)).add_const (g⁻¹ 1 1 : ℂ)
    have hdiv := hnum_d.div hden_d hden
    have hd := g⁻¹.2; rw [Matrix.det_fin_two] at hd
    have hdc : ((g⁻¹ 0 0 : ℂ) * g⁻¹ 1 1 - g⁻¹ 0 1 * g⁻¹ 1 0) = 1 := by exact_mod_cast hd
    have hdet : ((g⁻¹ 0 0 : ℂ) * ((g⁻¹ 1 0 : ℂ) * (z₀ : ℂ) + g⁻¹ 1 1) -
        ((g⁻¹ 0 0 : ℂ) * (z₀ : ℂ) + g⁻¹ 0 1) * (g⁻¹ 1 0 : ℂ)) = 1 := by linear_combination hdc
    have hinv_m : ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
        !![g 1 1, -g 0 1; -g 1 0, g 0 0] := by
      rw [Matrix.SpecialLinearGroup.coe_inv g, Matrix.adjugate_fin_two]
    have hinv10 : g⁻¹ 1 0 = -g 1 0 := congrFun (congrFun hinv_m 1) 0
    have hinv11 : g⁻¹ 1 1 = g 0 0 := congrFun (congrFun hinv_m 1) 1
    have hden_ci : (g 1 0 : ℂ) * Complex.I + g 1 1 ≠ 0 := by
      intro h0
      have hsq : Complex.normSq ((g 1 0 : ℂ) * Complex.I + g 1 1) = (bottomSqSum g : ℝ) := by
        simp [Complex.normSq_apply, bottomSqSum_apply, add_comm, sq]
      rw [h0, Complex.normSq_zero] at hsq
      exact (bottomSqSum_ne_zero g) hsq.symm
    have hdet_g : (g 0 0 : ℂ) * g 1 1 - g 0 1 * g 1 0 = 1 := by
      have h := g.det_coe; rw [Matrix.det_fin_two] at h; exact_mod_cast h
    have hz₀_eq :
        (z₀ : ℂ) = ((g 0 0 : ℂ) * Complex.I + g 0 1) / ((g 1 0 : ℂ) * Complex.I + g 1 1) := by
      rw [show z₀ = g • UpperHalfPlane.I from rfl, sl2Z_smul_I_div g]
      ring
    have hden_eq : (g⁻¹ 1 0 : ℂ) * (z₀ : ℂ) + g⁻¹ 1 1 = 1 / ((g 1 0 : ℂ) * Complex.I + g 1 1) := by
      rw [hinv10, hinv11, hz₀_eq]
      push_cast
      field_simp [hden_ci]
      linear_combination hdet_g
    change deriv ((fun z ↦ (g⁻¹ 0 0 : ℂ) * z + g⁻¹ 0 1) /
      fun z ↦ (g⁻¹ 1 0 : ℂ) * z + g⁻¹ 1 1) (z₀ : ℂ) = _
    rw [hdiv.deriv, hdet, hden_eq]
    field_simp [hden_ci]
  have hψ_deriv : deriv ψ 0 = w₀ := by
    have hφ_hd : HasDerivAt φ (deriv φ (γ 0)) (γ 0) := by
      rw [hγ0]
      exact hφa.differentiableAt.hasDerivAt
    have hcomp := hφ_hd.comp 0 (hγ_cd.differentiable (by norm_num) 0).hasDerivAt
    change deriv (φ ∘ γ) 0 = w₀
    rw [hcomp.deriv, hγ0, hφ_deriv, hγ_deriv]
  obtain ⟨hd, hdd⟩ := secondDeriv_potential_along_curve_I hψ0 hψ_cd
  have hf_cd : ContDiffAt ℝ 2 f 0 := by
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev_f
    have hV_cd : ContDiffAt ℝ 2
        (fun z : ℂ ↦ alphaAttractorPotential V₀ (UpperHalfPlane.ofComplex z)) Complex.I := by
      let u' : ℂ → ℂ := TauCeti.ModularForm.j ∘ UpperHalfPlane.ofComplex
      let Φ' : ℝ → ℝ := fun s ↦ V₀ * (1 - Real.log jISq / Real.log s)
      have hu_cd : ContDiffAt ℝ 2 u' Complex.I :=
        ((analyticAt_j_ofComplex' (z := Complex.I) (by simp)).contDiffAt
          (n := (2 : ℕ∞))).restrict_scalars ℝ
      have hnsq_cd : ContDiffAt ℝ 2 (fun w : ℂ ↦ Complex.normSq w + jISq) (u' Complex.I) := by
        have heq : (fun w : ℂ ↦ Complex.normSq w + jISq) =
            fun w : ℂ ↦ w.re * w.re + w.im * w.im + jISq := by ext w; rw [Complex.normSq_apply]
        rw [heq]
        exact (((Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
          (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)).add contDiff_const).contDiffAt
      have h1lt : (1 : ℝ) < jISq := by rw [jISq_eq]; norm_num
      have hgt : 1 < Complex.normSq (u' Complex.I) + jISq :=
        lt_add_of_nonneg_of_lt (Complex.normSq_nonneg _) h1lt
      have hlog_cd : ContDiffAt ℝ 2 Real.log (Complex.normSq (u' Complex.I) + jISq) :=
        (Real.contDiffAt_log (n := (2 : ℕ∞ω))).mpr (zero_lt_one.trans hgt).ne'
      have hΦ_cd : ContDiffAt ℝ 2 Φ' (Complex.normSq (u' Complex.I) + jISq) :=
        contDiffAt_const.mul (contDiffAt_const.sub (contDiffAt_const.div hlog_cd
          (Real.log_pos hgt).ne'))
      have hV_eq : (fun z : ℂ ↦ alphaAttractorPotential V₀ (UpperHalfPlane.ofComplex z)) =
          Φ' ∘ ((fun w : ℂ ↦ Complex.normSq w + jISq) ∘ u') := by
        ext z; simp [Φ', u', alphaAttractorPotential_apply]
      rw [hV_eq]
      exact hΦ_cd.comp Complex.I (hnsq_cd.comp Complex.I hu_cd)
    rw [← hψ0] at hV_cd
    exact hV_cd.comp 0 hψ_cd
  refine ⟨by rw [hev_f.deriv_eq, hd], ?_, hf_cd⟩
  rw [(Filter.EventuallyEq.deriv hev_f).deriv_eq, hdd, hψ_deriv]

private theorem saddle_rot_sq (g : SL(2, ℤ)) :
    ((g 1 0 : ℂ) * Complex.I + g 1 1) ^ 2 *
      (((g 1 1 : ℂ) ^ 2 - (g 1 0 : ℂ) ^ 2) - 2 * (g 1 0 : ℂ) * (g 1 1 : ℂ) * Complex.I) =
      (bottomSqSum g : ℂ) ^ 2 := by
  let c : ℂ := g 1 0
  let d : ℂ := g 1 1
  have hsq1 : (c * Complex.I + d) ^ 2 = (d ^ 2 - c ^ 2) + 2 * c * d * Complex.I := by
    calc
      (c * Complex.I + d) ^ 2 = c ^ 2 * Complex.I ^ 2 + 2 * c * d * Complex.I + d ^ 2 := by ring
      _ = (d ^ 2 - c ^ 2) + 2 * c * d * Complex.I := by rw [Complex.I_sq]; ring
  calc
    (c * Complex.I + d) ^ 2 * ((d ^ 2 - c ^ 2) - 2 * c * d * Complex.I)
      = ((d ^ 2 - c ^ 2) + 2 * c * d * Complex.I) * ((d ^ 2 - c ^ 2) - 2 * c * d * Complex.I) := by
          rw [hsq1]
    _ = (d ^ 2 - c ^ 2) ^ 2 - 4 * c ^ 2 * d ^ 2 * Complex.I ^ 2 := by ring
    _ = (c ^ 2 + d ^ 2) ^ 2 := by rw [Complex.I_sq]; ring
    _ = (bottomSqSum g : ℂ) ^ 2 := by rw [bottomSqSum_apply]; push_cast; rfl

/-- Along `saddleMinDir g`, `(0, 0)` has zero first derivative and strictly positive second
derivative (`> 0` for `0 < V₀`) in `killingFamilyPos g α hα`. -/
theorem deriv_alphaAttractorPotential_killingFamilyPos_saddleMinDir (g : SL(2, ℤ))
    (V₀ α : ℝ) (hα : 0 < α) :
    let u := saddleMinDir g
    let f : ℝ → ℝ := fun t ↦
      if ht : |kappa α * (t * u.2)| < Real.pi / 2 then
        alphaAttractorPotential V₀
          (killingFamilyPos g α hα ⟨(t * u.1, t * u.2), (mem_killingStrip_iff α _).mpr ht⟩)
      else 0
    deriv f 0 = 0 ∧
      deriv (deriv f) 0 =
        4 * V₀ * Real.pi ^ 2 * Real.log jISq * (ModularForm.E₄ UpperHalfPlane.I).re /
          (3 * α * Real.log (2 * jISq) ^ 2) := by
  intro u f
  obtain ⟨hd, hdd, _⟩ := killingFamilyPos_ray_deriv g V₀ α hα u
  refine ⟨hd, ?_⟩
  rw [hdd]
  have hb_c : (bottomSqSum g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (bottomSqSum_ne_zero g)
  have hw0 : ((g 1 0 : ℂ) * Complex.I + g 1 1) ^ 2 *
      (Complex.I * kappa α * ((u.1 : ℂ) - Complex.I * u.2) / (bottomSqSum g : ℂ)) =
      Complex.I * kappa α := by
    have hu : ((u.1 : ℂ) - Complex.I * u.2) =
        (((g 1 1 : ℂ) ^ 2 - (g 1 0 : ℂ) ^ 2) - 2 * (g 1 0 : ℂ) * (g 1 1 : ℂ) * Complex.I) /
          (bottomSqSum g : ℂ) := by
      simp only [u, saddleMinDir]
      push_cast; ring
    calc
      ((g 1 0 : ℂ) * Complex.I + g 1 1) ^ 2 *
          (Complex.I * kappa α * ((u.1 : ℂ) - Complex.I * u.2) / (bottomSqSum g : ℂ))
        = (Complex.I * kappa α) * (((g 1 0 : ℂ) * Complex.I + g 1 1) ^ 2 *
            (((g 1 1 : ℂ) ^ 2 - (g 1 0 : ℂ) ^ 2) -
              2 * (g 1 0 : ℂ) * (g 1 1 : ℂ) * Complex.I)) / (bottomSqSum g : ℂ) ^ 2 := by
            rw [hu]; ring
      _ = (Complex.I * kappa α) * (bottomSqSum g : ℂ) ^ 2 / (bottomSqSum g : ℂ) ^ 2 := by
            rw [saddle_rot_sq g]
      _ = Complex.I * kappa α := by field_simp [hb_c]
  rw [hw0, second_deriv_j_ofComplex_I]
  have hsq : (Complex.I * (kappa α : ℂ)) ^ 2 *
      (-(3456 : ℂ) * Real.pi ^ 2 * ModularForm.E₄ UpperHalfPlane.I) =
      ((3456 * Real.pi ^ 2 * kappa α ^ 2 : ℝ) : ℂ) * ModularForm.E₄ UpperHalfPlane.I := by
    rw [mul_pow, Complex.I_sq]; push_cast; ring
  rw [hsq, Complex.re_ofReal_mul, kappa_sq hα]
  have h1lt : (1 : ℝ) < jISq := by rw [jISq_eq]; norm_num
  have hlog : Real.log (2 * jISq) ≠ 0 := (Real.log_pos (by linarith)).ne'
  rw [jISq_eq]; field_simp [hα.ne', hlog]; ring

/-- Along `saddleMaxDir g`, `(0, 0)` has zero first derivative and strictly negative second
derivative (`< 0` for `0 < V₀`) in `killingFamilyPos g α hα`. -/
theorem deriv_alphaAttractorPotential_killingFamilyPos_saddleMaxDir (g : SL(2, ℤ))
    (V₀ α : ℝ) (hα : 0 < α) :
    let v := saddleMaxDir g
    let f : ℝ → ℝ := fun t ↦
      if ht : |kappa α * (t * v.2)| < Real.pi / 2 then
        alphaAttractorPotential V₀
          (killingFamilyPos g α hα ⟨(t * v.1, t * v.2), (mem_killingStrip_iff α _).mpr ht⟩)
      else 0
    deriv f 0 = 0 ∧
      deriv (deriv f) 0 =
        -(4 * V₀ * Real.pi ^ 2 * Real.log jISq * (ModularForm.E₄ UpperHalfPlane.I).re /
          (3 * α * Real.log (2 * jISq) ^ 2)) := by
  intro v f
  obtain ⟨hd, hdd, _⟩ := killingFamilyPos_ray_deriv g V₀ α hα v
  refine ⟨hd, ?_⟩
  rw [hdd]
  have hb_c : (bottomSqSum g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (bottomSqSum_ne_zero g)
  have hw0 : ((g 1 0 : ℂ) * Complex.I + g 1 1) ^ 2 *
      (Complex.I * kappa α * ((v.1 : ℂ) - Complex.I * v.2) / (bottomSqSum g : ℂ)) =
      kappa α := by
    have hv : ((v.1 : ℂ) - Complex.I * v.2) =
        (-Complex.I) *
          ((((g 1 1 : ℂ) ^ 2 - (g 1 0 : ℂ) ^ 2) - 2 * (g 1 0 : ℂ) * (g 1 1 : ℂ) * Complex.I) /
            (bottomSqSum g : ℂ)) := by
      simp only [v, saddleMaxDir]
      push_cast
      calc
        (-(2 * (g 1 0 : ℂ) * (g 1 1 : ℂ) / (bottomSqSum g : ℂ)) -
            Complex.I * (((g 1 1 : ℂ) ^ 2 - (g 1 0 : ℂ) ^ 2) / (bottomSqSum g : ℂ)))
          = (-Complex.I) * ((g 1 1 : ℂ) ^ 2 - (g 1 0 : ℂ) ^ 2) / (bottomSqSum g : ℂ) +
              (Complex.I * Complex.I) * (2 * (g 1 0 : ℂ) * (g 1 1 : ℂ)) /
                (bottomSqSum g : ℂ) := by
              rw [Complex.I_mul_I]; ring
        _ = (-Complex.I) * ((((g 1 1 : ℂ) ^ 2 - (g 1 0 : ℂ) ^ 2) -
              2 * (g 1 0 : ℂ) * (g 1 1 : ℂ) * Complex.I) / (bottomSqSum g : ℂ)) := by ring
    calc
      ((g 1 0 : ℂ) * Complex.I + g 1 1) ^ 2 *
          (Complex.I * kappa α * ((v.1 : ℂ) - Complex.I * v.2) / (bottomSqSum g : ℂ))
        = (Complex.I * (-Complex.I)) * (kappa α : ℂ) *
            (((g 1 0 : ℂ) * Complex.I + g 1 1) ^ 2 *
              (((g 1 1 : ℂ) ^ 2 - (g 1 0 : ℂ) ^ 2) -
                2 * (g 1 0 : ℂ) * (g 1 1 : ℂ) * Complex.I)) / (bottomSqSum g : ℂ) ^ 2 := by
            rw [hv]; ring
      _ = (kappa α : ℂ) * (bottomSqSum g : ℂ) ^ 2 / (bottomSqSum g : ℂ) ^ 2 := by
            rw [mul_neg, Complex.I_mul_I, neg_neg, one_mul, saddle_rot_sq g]
      _ = kappa α := by field_simp [hb_c]
  rw [hw0, second_deriv_j_ofComplex_I]
  have hsq : (kappa α : ℂ) ^ 2 * (-(3456 : ℂ) * Real.pi ^ 2 * ModularForm.E₄ UpperHalfPlane.I) =
      ((-(3456 * Real.pi ^ 2 * kappa α ^ 2) : ℝ) : ℂ) * ModularForm.E₄ UpperHalfPlane.I := by
    push_cast; ring
  rw [hsq, Complex.re_ofReal_mul, kappa_sq hα]
  have h1lt : (1 : ℝ) < jISq := by rw [jISq_eq]; norm_num
  have hlog : Real.log (2 * jISq) ≠ 0 := (Real.log_pos (by linarith)).ne'
  rw [jISq_eq]; field_simp [hα.ne', hlog]; ring

/-- **Summary Bullet 3 (Strict Saddle Point at Origin)**: for every `g : SL(2, ℤ)` and `V₀, α > 0`,
`(0, 0)` is a strict non-degenerate saddle point of `alphaAttractorPotential V₀ ∘ killingFamilyPos`,
achieving a strict local minimum along `saddleMinDir g` and a strict local maximum along the
orthogonal direction `saddleMaxDir g`. -/
theorem strictSaddle_alphaAttractorPotential_killingFamilyPos_origin (g : SL(2, ℤ))
    {V₀ α : ℝ} (hV₀ : 0 < V₀) (hα : 0 < α) :
    let u := saddleMinDir g
    let v := saddleMaxDir g
    (∀ᶠ t in nhdsWithin 0 {0}ᶜ,
      alphaAttractorPotential V₀ (g • UpperHalfPlane.I) <
        if ht : |kappa α * (t * u.2)| < Real.pi / 2 then
          alphaAttractorPotential V₀
            (killingFamilyPos g α hα ⟨(t * u.1, t * u.2), (mem_killingStrip_iff α _).mpr ht⟩)
        else 0) ∧
    (∀ᶠ t in nhdsWithin 0 {0}ᶜ,
      (if ht : |kappa α * (t * v.2)| < Real.pi / 2 then
        alphaAttractorPotential V₀
          (killingFamilyPos g α hα ⟨(t * v.1, t * v.2), (mem_killingStrip_iff α _).mpr ht⟩)
      else 0) < alphaAttractorPotential V₀ (g • UpperHalfPlane.I)) := by
  intro u v
  let f₁ : ℝ → ℝ := fun t ↦
    if ht : |kappa α * (t * u.2)| < Real.pi / 2 then
      alphaAttractorPotential V₀
        (killingFamilyPos g α hα ⟨(t * u.1, t * u.2), (mem_killingStrip_iff α _).mpr ht⟩)
    else 0
  let f₂ : ℝ → ℝ := fun t ↦
    if ht : |kappa α * (t * v.2)| < Real.pi / 2 then
      alphaAttractorPotential V₀
        (killingFamilyPos g α hα ⟨(t * v.1, t * v.2), (mem_killingStrip_iff α _).mpr ht⟩)
    else 0
  have h1lt : (1 : ℝ) < jISq := by rw [jISq_eq]; norm_num
  have hcurv_pos : 0 < 4 * V₀ * Real.pi ^ 2 * Real.log jISq * (ModularForm.E₄ UpperHalfPlane.I).re /
      (3 * α * Real.log (2 * jISq) ^ 2) := by
    have hE4 : 0 < (ModularForm.E₄ UpperHalfPlane.I).re := by linarith [E₄_I_real_pos.2]
    have hlog2 : 0 < Real.log (2 * jISq) := Real.log_pos (by linarith)
    exact div_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hV₀)
      (pow_pos Real.pi_pos 2)) log_jISq_pos) hE4)
      (mul_pos (mul_pos (by norm_num) hα) (pow_pos hlog2 2))
  have hf1_0 : f₁ 0 = alphaAttractorPotential V₀ (g • UpperHalfPlane.I) := by
    have h0 : |kappa α * ((0 : ℝ) * u.2)| < Real.pi / 2 := by simp [Real.pi_pos]
    dsimp only [f₁]
    rw [dite_eq_left h0]
    have hpt : (⟨((0 : ℝ) * u.1, (0 : ℝ) * u.2), (mem_killingStrip_iff α _).mpr h0⟩ :
        ↥(killingStrip α)) =
        ⟨(0, 0), (mem_killingStrip_iff α (0, 0)).mpr (by simp [Real.pi_pos])⟩ := by
      apply Subtype.ext; simp
    rw [hpt, killingFamilyPos_origin]
  have hf2_0 : f₂ 0 = alphaAttractorPotential V₀ (g • UpperHalfPlane.I) := by
    have h0 : |kappa α * ((0 : ℝ) * v.2)| < Real.pi / 2 := by simp [Real.pi_pos]
    dsimp only [f₂]
    rw [dite_eq_left h0]
    have hpt : (⟨((0 : ℝ) * v.1, (0 : ℝ) * v.2), (mem_killingStrip_iff α _).mpr h0⟩ :
        ↥(killingStrip α)) =
        ⟨(0, 0), (mem_killingStrip_iff α (0, 0)).mpr (by simp [Real.pi_pos])⟩ := by
      apply Subtype.ext; simp
    rw [hpt, killingFamilyPos_origin]
  refine ⟨?_, ?_⟩
  · have hcd1 := (killingFamilyPos_ray_deriv g V₀ α hα u).2.2
    obtain ⟨hd1, hdd1⟩ := deriv_alphaAttractorPotential_killingFamilyPos_saddleMinDir g V₀ α hα
    have hmin := strictLocalMin_of_deriv_zero_secondDeriv_pos' hcd1 hd1 (hdd1 ▸ hcurv_pos)
    filter_upwards [hmin] with t ht
    change f₁ 0 < f₁ t at ht
    rwa [hf1_0] at ht
  · have hcd2 := ((killingFamilyPos_ray_deriv g V₀ α hα v).2.2).neg
    obtain ⟨hd2, hdd2⟩ := deriv_alphaAttractorPotential_killingFamilyPos_saddleMaxDir g V₀ α hα
    have hneg_d : deriv (-f₂) = -deriv f₂ := by ext t; exact deriv.fun_neg
    have hneg_hd : deriv (-f₂) 0 = 0 := by rw [hneg_d, Pi.neg_apply, hd2, neg_zero]
    have hneg_hdd : 0 < deriv (deriv (-f₂)) 0 := by
      rw [hneg_d, deriv.neg, hdd2, neg_neg]; exact hcurv_pos
    have hmin := strictLocalMin_of_deriv_zero_secondDeriv_pos' hcd2 hneg_hd hneg_hdd
    filter_upwards [hmin] with t ht
    change (-f₂) 0 < (-f₂) t at ht
    have ht' : f₂ t < f₂ 0 := neg_lt_neg_iff.mp ht
    rwa [hf2_0] at ht'

end SummaryBulletThree

end Papers.arxiv_2411_07552
