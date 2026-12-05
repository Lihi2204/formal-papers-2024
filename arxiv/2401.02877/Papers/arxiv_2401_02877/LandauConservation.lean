module

public import Papers.arxiv_2401_02877.Defs
public import Papers.arxiv_2401_02877.KernelCalculus

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient

/-!
# Landau Operator Conservation Laws, Entropy Dissipation Identity, and Non-Vacuity Witness

Formalization of the formal conservation laws, entropy dissipation identity, and intended-domain
non-vacuity check for the hard-potential Landau operator in Laurent Desvillettes,
*Some remarks about the Link between the Fisher information and Landau or Landau-Fermi-Dirac
entropy dissipation* (`arXiv:2401.02877`):

1. **Formal conservation of mass, momentum, and kinetic energy** (`\eqref{conserv}`):
   `Papers.arxiv_2401_02877.integral_landauOperator_eq_zero`,
   `Papers.arxiv_2401_02877.integral_coord_mul_landauOperator_eq_zero`,
   `Papers.arxiv_2401_02877.integral_half_norm_sq_mul_landauOperator_eq_zero`.
2. **Formal entropy dissipation identity** (`\eqref{mded}`):
   `Papers.arxiv_2401_02877.neg_integral_landauOperator_mul_log_eq_landauDissipation`.
3. **Intended-domain non-vacuity check**:
   `Papers.arxiv_2401_02877.anisoGaussian`, `Papers.arxiv_2401_02877.anisoGaussian_def`,
   `Papers.arxiv_2401_02877.anisoGaussian_nonvacuity`.

## Source correspondence & errata

- `main.tex` (`arXiv:2401.02877`), Section 1 (`\eqref{conserv}`,
  `\eqref{mded}`) and Section 2.
- Source discrepancies: None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped Gradient InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2401_02877

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private lemma grad_coord_eq_fderiv (g : E3 → ℝ) (w : E3) (j : Fin 3) :
    ∇ g w j = fderiv ℝ g w (EuclideanSpace.single j 1) := by
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right, one_mul,
    starRingEnd_apply, star_trivial]

private lemma grad_coord_proj (k l : Fin 3) (w : E3) :
    ∇ (fun u : E3 ↦ u k) w l = if l = k then 1 else 0 := by
  have h : (fun u : E3 ↦ u k) = (EuclideanSpace.proj (𝕜 := ℝ) k : E3 →L[ℝ] ℝ) := rfl
  rw [grad_coord_eq_fderiv, h, ContinuousLinearMap.fderiv, EuclideanSpace.coe_proj]
  simp [PiLp.single_apply, eq_comm]

/-! ### 1. Formal Conservation and Entropy Dissipation Identities (`\eqref{conserv}`,
`\eqref{mded}`) -/

section ConservationAndEntropyDissipation

private lemma orthProjPerp_neg (z u : E3) : orthProjPerp (-z) u = orthProjPerp z u := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [orthProjPerp_of_ne_zero (neg_ne_zero.mpr hz), orthProjPerp_of_ne_zero hz,
      inner_neg_left, norm_neg, neg_div, neg_smul_neg]

private lemma integral_landauOperator_mul_eq_weakForm {γ : ℝ} {f φ : E3 → ℝ}
    (hflux_cd : ContDiff ℝ 1 (landauFlux γ f)) (hφ : ContDiff ℝ 1 φ)
    (hflux_int : ∀ i : Fin 3, Integrable (fun v ↦ landauFlux γ f v i * φ v) volume)
    (hdflux_int : ∀ i : Fin 3,
      Integrable (fun v ↦ fderiv ℝ (fun u ↦ landauFlux γ f u i) v
        (EuclideanSpace.single i 1) * φ v) volume)
    (hflux_dφ : ∀ i : Fin 3, Integrable (fun v ↦ landauFlux γ f v i * ∇ φ v i) volume)
    (hflux_slice : ∀ v : E3,
      Integrable (fun w ↦ ‖v - w‖ ^ (2 + γ) •
        orthProjPerp (v - w) (f w • ∇ f v - f v • ∇ f w)) volume)
    (hker_int : Integrable (fun p : E3 × E3 ↦
      ⟪‖p.1 - p.2‖ ^ (2 + γ) •
        orthProjPerp (p.1 - p.2) (f p.2 • ∇ f p.1 - f p.1 • ∇ f p.2),
        ∇ φ p.1⟫_ℝ) (volume.prod volume)) :
    ∫ v, landauOperator γ f v * φ v =
      -(1 / 2 : ℝ) * ∫ p : E3 × E3,
        ⟪‖p.1 - p.2‖ ^ (2 + γ) •
          orthProjPerp (p.1 - p.2) (f p.2 • ∇ f p.1 - f p.1 • ∇ f p.2),
          ∇ φ p.1 - ∇ φ p.2⟫_ℝ ∂(volume.prod volume) := by
  let K : E3 → E3 → E3 := fun v w ↦
    ‖v - w‖ ^ (2 + γ) • orthProjPerp (v - w) (f w • ∇ f v - f v • ∇ f w)
  have hK_anti : ∀ v w : E3, K w v = -K v w := fun v w ↦ by
    dsimp only [K]; rw [norm_sub_rev, show w - v = -(v - w) from (neg_sub v w).symm,
      orthProjPerp_neg, ← neg_sub (f w • ∇ f v), map_neg, smul_neg]
  rw [show (fun v ↦ landauOperator γ f v * φ v) =
        fun v ↦ (∑ i : Fin 3, fderiv ℝ (fun u ↦ landauFlux γ f u i) v
          (EuclideanSpace.single i 1)) * φ v by
      funext v; rw [landauOperator_def, velDivergence_def],
    integral_sum_fderiv_mul_eq_neg_inner_grad hflux_cd hφ hflux_int hdflux_int hflux_dφ,
    show (fun v : E3 ↦ ⟪landauFlux γ f v, ∇ φ v⟫_ℝ) = fun v ↦ ∫ w, ⟪K v w, ∇ φ v⟫_ℝ by
      funext v
      rw [real_inner_comm, landauFlux_def,
        ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (x := ∇ φ v),
        ← (InnerProductSpace.toDual ℝ E3 (∇ φ v)).integral_comp_comm (hflux_slice v)]
      congr 1; funext w; rw [InnerProductSpace.toDual_apply_apply, real_inner_comm],
    ← integral_prod _ hker_int]
  have hmp : MeasurePreserving (MeasurableEquiv.prodComm : E3 × E3 ≃ᵐ E3 × E3)
      (volume.prod volume) (volume.prod volume) :=
    Measure.measurePreserving_swap
  have hswap : ∫ p : E3 × E3, ⟪K p.1 p.2, ∇ φ p.1⟫_ℝ ∂(volume.prod volume) =
      -∫ p : E3 × E3, ⟪K p.1 p.2, ∇ φ p.2⟫_ℝ ∂(volume.prod volume) := by
    rw [← hmp.integral_comp' (fun p : E3 × E3 ↦ ⟪K p.1 p.2, ∇ φ p.1⟫_ℝ), ← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun p ↦ by
      change ⟪K p.2 p.1, ∇ φ p.2⟫_ℝ = -⟪K p.1 p.2, ∇ φ p.2⟫_ℝ
      rw [hK_anti p.1 p.2, inner_neg_left])
  have hswap_int : Integrable (fun p : E3 × E3 ↦ ⟪K p.1 p.2, ∇ φ p.2⟫_ℝ) (volume.prod volume) :=
    ((hmp.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr
      hker_int).neg.congr (ae_of_all _ fun p ↦ by
        change -⟪K p.2 p.1, ∇ φ p.2⟫_ℝ = ⟪K p.1 p.2, ∇ φ p.2⟫_ℝ
        rw [hK_anti p.1 p.2, inner_neg_left, neg_neg])
  simp_rw [inner_sub_right]; rw [integral_sub hker_int hswap_int]; linarith

/-- Conservation of mass (`\eqref{conserv}`): `∫ v, landauOperator γ f v = 0`. -/
theorem integral_landauOperator_eq_zero {γ : ℝ} {f : E3 → ℝ}
    (hflux_cd : ContDiff ℝ 1 (landauFlux γ f))
    (hflux_int : ∀ i : Fin 3, Integrable (fun v ↦ landauFlux γ f v i) volume)
    (hdflux_int : ∀ i : Fin 3,
      Integrable (fun v ↦ fderiv ℝ (fun u ↦ landauFlux γ f u i) v
        (EuclideanSpace.single i 1)) volume) :
    ∫ v, landauOperator γ f v = 0 := by
  have h1 := integral_sum_fderiv_mul_eq_neg_inner_grad hflux_cd (contDiff_const (c := (1 : ℝ)))
    (fun i ↦ by simpa only [mul_one] using hflux_int i)
    (fun i ↦ by simpa only [mul_one] using hdflux_int i) (fun i ↦ by simp)
  simpa [landauOperator_def, velDivergence_def] using h1

/-- Conservation of momentum (`\eqref{conserv}`): `∫ v, v i * landauOperator γ f v = 0`. -/
theorem integral_coord_mul_landauOperator_eq_zero {γ : ℝ} {f : E3 → ℝ} (i : Fin 3)
    (hflux_cd : ContDiff ℝ 1 (landauFlux γ f))
    (hflux_int : ∀ k : Fin 3, Integrable (fun v ↦ landauFlux γ f v k * v i) volume)
    (hdflux_int : ∀ k : Fin 3,
      Integrable (fun v ↦ fderiv ℝ (fun u ↦ landauFlux γ f u k) v
        (EuclideanSpace.single k 1) * v i) volume)
    (hflux_unit : ∀ k : Fin 3, Integrable (fun v ↦ landauFlux γ f v k) volume)
    (hflux_slice : ∀ v : E3,
      Integrable (fun w ↦ ‖v - w‖ ^ (2 + γ) •
        orthProjPerp (v - w) (f w • ∇ f v - f v • ∇ f w)) volume)
    (hker_int : Integrable (fun p : E3 × E3 ↦
      ⟪‖p.1 - p.2‖ ^ (2 + γ) •
        orthProjPerp (p.1 - p.2) (f p.2 • ∇ f p.1 - f p.1 • ∇ f p.2),
        EuclideanSpace.single i 1⟫_ℝ) (volume.prod volume)) :
    ∫ v, v i * landauOperator γ f v = 0 := by
  have hgrad : ∀ v : E3, ∇ (EuclideanSpace.proj (𝕜 := ℝ) i) v = EuclideanSpace.single i 1 :=
    fun v ↦ by
      ext k
      change (∇ (fun u : E3 ↦ u i) v) k = (EuclideanSpace.single i 1) k
      rw [grad_coord_proj]; simp [PiLp.single_apply, eq_comm]
  have hw := integral_landauOperator_mul_eq_weakForm hflux_cd
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff hflux_int hdflux_int
    (fun k ↦ by
      simp_rw [hgrad]
      by_cases hki : k = i
      · subst hki; simpa [PiLp.single_apply] using hflux_unit k
      · simp [hki])
    hflux_slice (by simp_rw [hgrad]; exact hker_int)
  simp_rw [hgrad, sub_self, inner_zero_right, integral_zero, EuclideanSpace.coe_proj] at hw
  linarith [show ∫ v, v i * landauOperator γ f v =
    ∫ v, landauOperator γ f v * v i from integral_congr_ae (ae_of_all _ fun v ↦ mul_comm _ _)]

/-- Conservation of kinetic energy (`\eqref{conserv}`):
`∫ v, (‖v‖ ^ 2 / 2) * landauOperator γ f v = 0`. -/
theorem integral_half_norm_sq_mul_landauOperator_eq_zero {γ : ℝ} {f : E3 → ℝ}
    (hflux_cd : ContDiff ℝ 1 (landauFlux γ f))
    (hflux_int : ∀ k : Fin 3, Integrable (fun v ↦ landauFlux γ f v k * (‖v‖ ^ 2 / 2)) volume)
    (hdflux_int : ∀ k : Fin 3,
      Integrable (fun v ↦ fderiv ℝ (fun u ↦ landauFlux γ f u k) v
        (EuclideanSpace.single k 1) * (‖v‖ ^ 2 / 2)) volume)
    (hflux_v : ∀ k : Fin 3, Integrable (fun v ↦ landauFlux γ f v k * v k) volume)
    (hflux_slice : ∀ v : E3,
      Integrable (fun w ↦ ‖v - w‖ ^ (2 + γ) •
        orthProjPerp (v - w) (f w • ∇ f v - f v • ∇ f w)) volume)
    (hker_int : Integrable (fun p : E3 × E3 ↦
      ⟪‖p.1 - p.2‖ ^ (2 + γ) •
        orthProjPerp (p.1 - p.2) (f p.2 • ∇ f p.1 - f p.1 • ∇ f p.2),
        p.1⟫_ℝ) (volume.prod volume)) :
    ∫ v, (‖v‖ ^ 2 / 2) * landauOperator γ f v = 0 := by
  have hφ_eq : (fun u : E3 ↦ ‖u‖ ^ 2 / 2) = fun u : E3 ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 :=
    funext fun u ↦ by ring
  have hgrad : ∀ v : E3, ∇ (fun u : E3 ↦ ‖u‖ ^ 2 / 2) v = v := fun v ↦ by
    rw [← (InnerProductSpace.toDual ℝ E3).injective.eq_iff, toDual_gradient, hφ_eq]
    ext h
    have hd : HasFDerivAt (fun u : E3 ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2)
        ((1 / 2 : ℝ) • (2 • innerSL ℝ v)) v :=
      ((hasFDerivAt_id v).norm_sq).const_mul (1 / 2 : ℝ)
    rw [hd.fderiv]
    simp
  have hφ_cd : ContDiff ℝ 1 (fun u : E3 ↦ ‖u‖ ^ 2 / 2) := by
    rw [hφ_eq]; exact (contDiff_const (c := (1 / 2 : ℝ))).mul (contDiff_norm_sq (n := 1) ℝ)
  have hw := integral_landauOperator_mul_eq_weakForm hflux_cd
    hφ_cd hflux_int hdflux_int
    (fun k ↦ by simpa [hgrad] using hflux_v k) hflux_slice (by simpa [hgrad] using hker_int)
  have hzero : ∀ p : E3 × E3,
      ⟪‖p.1 - p.2‖ ^ (2 + γ) •
        orthProjPerp (p.1 - p.2) (f p.2 • ∇ f p.1 - f p.1 • ∇ f p.2),
        ∇ (fun u : E3 ↦ ‖u‖ ^ 2 / 2) p.1 - ∇ (fun u : E3 ↦ ‖u‖ ^ 2 / 2) p.2⟫_ℝ = 0 := fun p ↦ by
    rw [hgrad, hgrad, inner_smul_left, starRingEnd_apply, star_trivial, inner_orthProjPerp_left]
    by_cases hp : p.1 - p.2 = 0 <;> simp [hp, orthProjPerp_self_of_ne_zero]
  simp_rw [hzero, integral_zero] at hw
  linarith [show ∫ v, (‖v‖ ^ 2 / 2) * landauOperator γ f v =
    ∫ v, landauOperator γ f v * (‖v‖ ^ 2 / 2) from
      integral_congr_ae (ae_of_all _ fun v ↦ mul_comm _ _)]

/-- Entropy dissipation identity (`\eqref{mded}`):
`-∫ v, landauOperator γ f v * Real.log (f v) = landauDissipation γ f`. -/
theorem neg_integral_landauOperator_mul_log_eq_landauDissipation {γ : ℝ} {f : E3 → ℝ}
    (hf_pos : ∀ v, 0 < f v) (hf_cd : ContDiff ℝ 1 f)
    (hflux_cd : ContDiff ℝ 1 (landauFlux γ f))
    (hflux_int : ∀ k : Fin 3, Integrable (fun v ↦ landauFlux γ f v k * Real.log (f v)) volume)
    (hdflux_int : ∀ k : Fin 3,
      Integrable (fun v ↦ fderiv ℝ (fun u ↦ landauFlux γ f u k) v
        (EuclideanSpace.single k 1) * Real.log (f v)) volume)
    (hflux_dlog : ∀ k : Fin 3,
      Integrable (fun v ↦ landauFlux γ f v k * ((f v)⁻¹ * ∇ f v k)) volume)
    (hflux_slice : ∀ v : E3,
      Integrable (fun w ↦ ‖v - w‖ ^ (2 + γ) •
        orthProjPerp (v - w) (f w • ∇ f v - f v • ∇ f w)) volume)
    (hker_int : Integrable (fun p : E3 × E3 ↦
      ⟪‖p.1 - p.2‖ ^ (2 + γ) •
        orthProjPerp (p.1 - p.2) (f p.2 • ∇ f p.1 - f p.1 • ∇ f p.2),
        (f p.1)⁻¹ • ∇ f p.1⟫_ℝ) (volume.prod volume)) :
    -∫ v, landauOperator γ f v * Real.log (f v) = landauDissipation γ f := by
  have hgrad : ∀ v : E3, ∇ (fun u : E3 ↦ Real.log (f u)) v = (f v)⁻¹ • ∇ f v := fun v ↦ by
    rw [← (InnerProductSpace.toDual ℝ E3).injective.eq_iff, toDual_gradient]
    ext h; rw [((hf_cd.differentiable one_ne_zero v).hasFDerivAt.log (hf_pos v).ne').fderiv]
    simp [toDual_gradient]
  have hw := integral_landauOperator_mul_eq_weakForm hflux_cd
    (hf_cd.log fun v ↦ (hf_pos v).ne') hflux_int hdflux_int
    (fun k ↦ by simpa [hgrad] using hflux_dlog k) hflux_slice (by simpa [hgrad] using hker_int)
  rw [hw, landauDissipation_def]
  have hcongr : ∫ p : E3 × E3,
      ⟪‖p.1 - p.2‖ ^ (2 + γ) •
        orthProjPerp (p.1 - p.2) (f p.2 • ∇ f p.1 - f p.1 • ∇ f p.2),
        ∇ (fun u : E3 ↦ Real.log (f u)) p.1 - ∇ (fun u : E3 ↦ Real.log (f u)) p.2⟫_ℝ
        ∂(volume.prod volume) =
      ∫ p : E3 × E3, 2 * landauDissipationIntegrand γ f p ∂(volume.prod volume) := by
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    have h1 : f p.2 • ∇ f p.1 - f p.1 • ∇ f p.2 =
        (f p.1 * f p.2) • ((f p.1)⁻¹ • ∇ f p.1 - (f p.2)⁻¹ • ∇ f p.2) := by
      rw [smul_sub, smul_smul, smul_smul]
      congr 1 <;> congr 1 <;> field_simp [(hf_pos p.1).ne', (hf_pos p.2).ne']
    simp_rw [hgrad]
    rw [h1, map_smul, smul_comm, inner_smul_left, starRingEnd_apply, star_trivial,
      inner_smul_left, starRingEnd_apply, star_trivial, landauDissipationIntegrand_def]
    simp only [one_div]; ring
  rw [hcongr, integral_const_mul]; ring

end ConservationAndEntropyDissipation

/-! ### 2. Intended-Domain Non-Vacuity Check on an Anisotropic Gaussian -/

section NonVacuity

/-- Normalized anisotropic centered Gaussian on `ℝ³` with inverse directional temperatures
`a : Fin 3 → ℝ`: `Z(a) * exp(-(a₀ v₀² + a₁ v₁² + a₂ v₂²) / 2)`. -/
def anisoGaussian (a : Fin 3 → ℝ) (v : E3) : ℝ :=
  (√(a 0) * √(a 1) * √(a 2) / (2 * Real.pi) ^ ((3 : ℝ) / 2)) *
    Real.exp (-(a 0 * v 0 ^ 2 + a 1 * v 1 ^ 2 + a 2 * v 2 ^ 2) / 2)

/-- Unfolding lemma for `anisoGaussian`. -/
theorem anisoGaussian_def (a : Fin 3 → ℝ) (v : E3) :
    anisoGaussian a v =
      (√(a 0) * √(a 1) * √(a 2) / (2 * Real.pi) ^ ((3 : ℝ) / 2)) *
        Real.exp (-(a 0 * v 0 ^ 2 + a 1 * v 1 ^ 2 + a 2 * v 2 ^ 2) / 2) := rfl

private lemma integral_prod_three {g : Fin 3 → ℝ → ℝ} (hg : ∀ i, Integrable (g i) volume) :
    Integrable (fun v : E3 ↦ ∏ i : Fin 3, g i (v i)) volume ∧
      ∫ v : E3, ∏ i : Fin 3, g i (v i) = ∏ i : Fin 3, ∫ x : ℝ, g i x := by
  let e : (Fin 3 → ℝ) ≃ᵐ E3 := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  have he := PiLp.volume_preserving_toLp (Fin 3)
  refine ⟨(he.integrable_comp_emb e.measurableEmbedding).mp (Integrable.fintype_prod hg), ?_⟩
  rw [← he.integral_comp e.measurableEmbedding (fun v : E3 ↦ ∏ i : Fin 3, g i (v i)),
    integral_fintype_prod_volume_eq_prod]

private lemma integrable_aniso_monom {a : Fin 3 → ℝ} (ha : ∀ i, 0 < a i)
    (e : Fin 3 → ℕ) (he : ∀ i, e i ≤ 4) :
    Integrable (fun v : E3 ↦ (∏ i : Fin 3, (v i) ^ (e i)) * anisoGaussian a v) volume ∧
      ∫ v : E3, (∏ i : Fin 3, (v i) ^ (e i)) * anisoGaussian a v =
        (∏ i : Fin 3, √(a i) / √(2 * Real.pi)) *
          ∏ i : Fin 3, ∫ x : ℝ, x ^ (e i) * Real.exp (-(a i / 2) * x ^ 2) := by
  let Z : ℝ := √(a 0) * √(a 1) * √(a 2) / (2 * Real.pi) ^ ((3 : ℝ) / 2)
  have hZ_eq : Z = ∏ i : Fin 3, √(a i) / √(2 * Real.pi) := by
    dsimp only [Z]
    rw [Fin.prod_univ_three, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
      Real.rpow_add (by positivity), Real.rpow_one, ← Real.sqrt_eq_rpow,
      div_mul_div_comm, div_mul_div_comm, Real.mul_self_sqrt (by positivity)]
  have hg_int : ∀ i : Fin 3,
      Integrable (fun x : ℝ ↦ x ^ (e i) * Real.exp (-(a i / 2) * x ^ 2)) volume := fun i ↦ by
    have h4 : Integrable (fun x : ℝ ↦ x ^ 4 * Real.exp (-(a i / 2) * x ^ 2)) volume :=
      (integrable_rpow_mul_exp_neg_mul_sq (half_pos (ha i))
        (by norm_num : (-1 : ℝ) < (4 : ℕ))).congr
        (ae_of_all _ fun x ↦ by dsimp only; rw [Real.rpow_natCast])
    refine ((integrable_exp_neg_mul_sq (half_pos (ha i))).add h4).mono'
      (Continuous.aestronglyMeasurable (by continuity)) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _), Pi.add_apply]
    have hxm : |x| ^ e i ≤ 1 + x ^ 4 := by
      rcases le_or_gt |x| 1 with h1 | h1
      · linarith [pow_le_one₀ (abs_nonneg x) h1 (n := e i), pow_nonneg (sq_nonneg x) 2]
      · have hle := pow_le_pow_right₀ h1.le (he i)
        rw [show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs] at hle; linarith
    exact (mul_le_mul_of_nonneg_right hxm (Real.exp_pos _).le).trans_eq (by ring)
  rw [show (fun v : E3 ↦ (∏ i : Fin 3, (v i) ^ (e i)) * anisoGaussian a v) =
      fun v ↦ Z * ∏ i : Fin 3, ((v i) ^ (e i) * Real.exp (-(a i / 2) * (v i) ^ 2)) by
    funext v; dsimp only [Z]; rw [anisoGaussian_def, Fin.prod_univ_three, Fin.prod_univ_three,
      show -(a 0 * v 0 ^ 2 + a 1 * v 1 ^ 2 + a 2 * v 2 ^ 2) / 2 =
        (-(a 0 / 2) * v 0 ^ 2 + -(a 1 / 2) * v 1 ^ 2) + -(a 2 / 2) * v 2 ^ 2 by ring,
      Real.exp_add, Real.exp_add]; ring]
  exact ⟨(integral_prod_three hg_int).1.const_mul Z,
    by rw [integral_const_mul, (integral_prod_three hg_int).2, hZ_eq]⟩

private lemma anisoGaussian_regularity_and_moments {a : Fin 3 → ℝ}
    (ha_pos : ∀ i : Fin 3, 0 < a i) :
    let f : E3 → ℝ := anisoGaussian a
    (∀ v, 0 < f v) ∧ ContDiff ℝ 1 f ∧
      (∀ v i, ∇ f v i = -(a i * v i) * f v) ∧
      Integrable f volume ∧ ∫ v, f v = 1 ∧
      (∀ n ≤ 4, ∀ i : Fin 3, Integrable (fun v ↦ (v i) ^ n * f v) volume) ∧
      Integrable (fun v ↦ ‖v‖ ^ 2 * f v) volume ∧
      Integrable (fun v ↦ ‖v‖ ^ 4 * f v) volume ∧
      (∀ (p : E3 → ℝ), ContDiff ℝ 1 p → ∀ j : Fin 3, (∀ v, ∇ p v j = 0) →
        Integrable (fun v ↦ p v * f v) volume → Integrable (fun v ↦ p v * v j * f v) volume →
        ∫ v, p v * v j * f v = 0) ∧
      (∀ i : Fin 3, ∫ v, v i * f v = 0) ∧
      ∫ v, f v • v = 0 ∧
      (∀ i : Fin 3, ∫ v, (v i) ^ 2 * f v = (a i)⁻¹) ∧
      ∫ v, ‖v‖ ^ 4 * f v ≤ 3 * (3 * (a 0)⁻¹ ^ 2 + 3 * (a 1)⁻¹ ^ 2 + 3 * (a 2)⁻¹ ^ 2) := by
  intro f
  have hf_pos : ∀ v : E3, 0 < f v := fun v ↦ mul_pos (div_pos (mul_pos
    (mul_pos (Real.sqrt_pos.mpr (ha_pos 0)) (Real.sqrt_pos.mpr (ha_pos 1)))
    (Real.sqrt_pos.mpr (ha_pos 2))) (Real.rpow_pos_of_pos (by positivity) _)) (Real.exp_pos _)
  have hf_cd : ContDiff ℝ 1 f := by
    have hp : ∀ k : Fin 3, ContDiff ℝ 1 (fun v : E3 ↦ v k) := fun k ↦
      (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
    exact contDiff_const.mul ((((contDiff_const.mul ((hp 0).pow 2)).add
      (contDiff_const.mul ((hp 1).pow 2))).add
      (contDiff_const.mul ((hp 2).pow 2))).neg.div_const 2).exp
  have hgrad_f : ∀ v : E3, ∀ i : Fin 3, ∇ f v i = -(a i * v i) * f v := fun v i ↦ by
    rw [grad_coord_eq_fderiv]
    let γ : ℝ → E3 := fun t ↦ v + t • EuclideanSpace.single i (1 : ℝ)
    have hγ0 : γ 0 = v := by simp [γ]
    have hγ_d : HasDerivAt γ (EuclideanSpace.single i (1 : ℝ)) 0 := by
      simpa [γ] using
        ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add v
    have hline : ∀ k : Fin 3, HasDerivAt (fun t : ℝ ↦ γ t k) (if k = i then 1 else 0) 0 :=
      fun k ↦ by
        have hval : (EuclideanSpace.proj (𝕜 := ℝ) k) (EuclideanSpace.single i (1 : ℝ)) =
            if k = i then 1 else 0 := by
          simp [PiLp.single_apply, eq_comm]
        rw [← hval]
        exact (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt 0 hγ_d
    have hcomp : HasDerivAt (f ∘ γ) (-(a i * v i) * f v) 0 := by
      have hraw :=
        (((((hline 0).pow 2).const_mul (a 0)).add (((hline 1).pow 2).const_mul (a 1))).add
          (((hline 2).pow 2).const_mul (a 2))).neg.div_const 2 |>.exp.const_mul
          (√(a 0) * √(a 1) * √(a 2) / (2 * Real.pi) ^ ((3 : ℝ) / 2))
      dsimp only [Pi.neg_apply, Pi.add_apply, Pi.pow_apply] at hraw
      have hval : (√(a 0) * √(a 1) * √(a 2) / (2 * Real.pi) ^ ((3 : ℝ) / 2)) *
          (Real.exp (-(a 0 * γ 0 0 ^ 2 + a 1 * γ 0 1 ^ 2 + a 2 * γ 0 2 ^ 2) / 2) *
            (-((a 0 * (↑(2 : ℕ) * γ 0 0 ^ (2 - 1) * if (0 : Fin 3) = i then 1 else 0) +
              a 1 * (↑(2 : ℕ) * γ 0 1 ^ (2 - 1) * if (1 : Fin 3) = i then 1 else 0)) +
              a 2 * (↑(2 : ℕ) * γ 0 2 ^ (2 - 1) * if (2 : Fin 3) = i then 1 else 0)) / 2)) =
          -(a i * v i) * f v := by
        rw [hγ0]; norm_num; fin_cases i <;> simp [f, anisoGaussian_def] <;> ring
      rw [hval] at hraw; exact hraw
    have hf_at : HasFDerivAt f (fderiv ℝ f v) (γ 0) := by
      rw [hγ0]; exact (hf_cd.differentiable one_ne_zero v).hasFDerivAt
    simpa [hγ0] using (hf_at.comp_hasDerivAt 0 hγ_d).unique hcomp
  have hm0 := integrable_aniso_monom ha_pos (fun _ ↦ 0) (fun _ ↦ by decide)
  have hint_f : Integrable f volume := by simpa [f] using hm0.1
  have h_int_f : ∫ v, f v = 1 := by
    have hm := hm0.2
    simp only [pow_zero, one_mul, Finset.prod_const_one, integral_gaussian] at hm
    rw [hm, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [show Real.pi / (a i / 2) = 2 * Real.pi / a i by ring, Real.sqrt_div (by positivity)]
    have h1 : 0 < √(a i) := Real.sqrt_pos.mpr (ha_pos i)
    have h2 : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    field_simp [h1.ne', h2.ne']
  have hint_pow : ∀ (n : ℕ) (hn : n ≤ 4) (i : Fin 3),
      Integrable (fun v : E3 ↦ (v i) ^ n * f v) volume := fun n hn i ↦ by
    refine (integrable_aniso_monom ha_pos (Pi.single i n)
      (fun k ↦ by by_cases hki : k = i <;> simp [hki]; omega)).1.congr (ae_of_all _ fun v ↦ ?_)
    dsimp only [f]; fin_cases i <;> simp [Fin.prod_univ_three]
  have hint_v2f : Integrable (fun v ↦ ‖v‖ ^ 2 * f v) volume := by
    rw [show (fun v : E3 ↦ ‖v‖ ^ 2 * f v) =
        fun v ↦ (v 0) ^ 2 * f v + (v 1) ^ 2 * f v + (v 2) ^ 2 * f v by
      funext v; rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs]; ring]
    exact ((hint_pow 2 (by decide) 0).add (hint_pow 2 (by decide) 1)).add (hint_pow 2 (by decide) 2)
  have hv4_le : ∀ v : E3, ‖v‖ ^ 4 ≤ 3 * ((v 0) ^ 4 + (v 1) ^ 4 + (v 2) ^ 4) := fun v ↦ by
    rw [show ‖v‖ ^ 4 = (‖v‖ ^ 2) ^ 2 by ring, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (v 0 ^ 2 - v 1 ^ 2), sq_nonneg (v 1 ^ 2 - v 2 ^ 2),
      sq_nonneg (v 2 ^ 2 - v 0 ^ 2)]
  have hint_v4f : Integrable (fun v ↦ ‖v‖ ^ 4 * f v) volume :=
    ((((hint_pow 4 (by decide) 0).add (hint_pow 4 (by decide) 1)).add
      (hint_pow 4 (by decide) 2)).const_mul 3).mono'
      ((continuous_norm.pow 4).mul hf_cd.continuous).aestronglyMeasurable (ae_of_all _ fun v ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg v) 4) (hf_pos v).le)]
        dsimp only [Pi.add_apply]
        nlinarith [hv4_le v, hf_pos v])
  have hint_fv : Integrable (fun v : E3 ↦ f v • v) volume :=
    (hint_f.add hint_v2f).mono' (hf_cd.continuous.smul continuous_id).aestronglyMeasurable
      (ae_of_all _ fun v ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hf_pos v).le, Pi.add_apply]
        nlinarith [sq_nonneg (‖v‖ - 1), hf_pos v])
  have h_int_odd_j : ∀ (p : E3 → ℝ) (hp : ContDiff ℝ 1 p) (j : Fin 3),
      (∀ v, ∇ p v j = 0) → Integrable (fun v ↦ p v * f v) volume →
      Integrable (fun v ↦ p v * v j * f v) volume → ∫ v, p v * v j * f v = 0 := by
    intro p hp j hp0 hpf hpvf
    have hgrad_int : Integrable (fun v ↦ p v * ∇ f v j) volume := by
      have heq : (fun v ↦ p v * ∇ f v j) = fun v ↦ -(a j) * (p v * v j * f v) := by
        funext v; rw [hgrad_f]; ring
      rw [heq]; exact hpvf.const_mul (-(a j))
    have h0 := integral_mul_coord_grad_eq_neg hp hf_cd j hpf
      (by simp_rw [hp0, zero_mul]; exact integrable_zero E3 ℝ volume) hgrad_int
    simp_rw [hgrad_f, hp0, zero_mul, integral_zero, neg_zero] at h0
    have h1 : -(a j) * ∫ v : E3, p v * v j * f v = 0 := by
      rw [← integral_const_mul]; simpa [show ∀ v : E3, -(a j) * (p v * v j * f v) =
        p v * (-(a j * v j) * f v) by intro v; ring] using h0
    exact (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr (ha_pos j).ne')
  have h_int_vi : ∀ i : Fin 3, ∫ v : E3, v i * f v = 0 := fun i ↦ by
    simpa using h_int_odd_j (fun _ ↦ 1) contDiff_const i (fun _ ↦ by simp)
      (by simpa using hint_f) (by simpa using hint_pow 1 (by decide) i)
  have h_int_v : ∫ v : E3, f v • v = 0 := by
    ext i
    have hcomm :=
      ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj (𝕜 := ℝ) i : E3 →L[ℝ] ℝ) hint_fv
    have heq : (fun v : E3 ↦ (EuclideanSpace.proj (𝕜 := ℝ) i : E3 →L[ℝ] ℝ) (f v • v)) =
        fun v ↦ v i * f v := funext fun v ↦ by simp [smul_eq_mul, mul_comm]
    rw [heq, h_int_vi i] at hcomm
    simpa [EuclideanSpace.coe_proj] using hcomm.symm
  have h_int_step : ∀ (m : ℕ) (hm : m + 2 ≤ 4) (i : Fin 3),
      ∫ v : E3, (v i) ^ (m + 2) * f v =
        ((m + 1 : ℕ) : ℝ) * (a i)⁻¹ * ∫ v : E3, (v i) ^ m * f v := by
    intro m hm i
    have hgrad_p : ∀ v : E3, ∇ (fun u : E3 ↦ (u i) ^ (m + 1)) v i =
        ((m + 1 : ℕ) : ℝ) * (v i) ^ m := fun v ↦ by
      rw [grad_coord_eq_fderiv]
      change (fderiv ℝ (fun u : E3 ↦ (EuclideanSpace.proj (𝕜 := ℝ) i u) ^ (m + 1)) v)
        (EuclideanSpace.single i 1) = ((m + 1 : ℕ) : ℝ) * (v i) ^ m
      rw [(((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := v)).pow (m + 1)).fderiv]
      simp
    have hgrad_p_int : Integrable (fun v ↦ ∇ (fun u : E3 ↦ (u i) ^ (m + 1)) v i * f v) volume := by
      have heq : (fun v ↦ ∇ (fun u : E3 ↦ (u i) ^ (m + 1)) v i * f v) =
          fun v ↦ ((m + 1 : ℕ) : ℝ) * ((v i) ^ m * f v) := funext fun v ↦ by rw [hgrad_p]; ring
      rw [heq]; exact (hint_pow m (by omega) i).const_mul _
    have hgrad_f_int : Integrable (fun v ↦ (v i) ^ (m + 1) * ∇ f v i) volume := by
      have heq : (fun v ↦ (v i) ^ (m + 1) * ∇ f v i) =
          fun v ↦ -(a i) * ((v i) ^ (m + 2) * f v) := funext fun v ↦ by rw [hgrad_f]; ring
      rw [heq]; exact (hint_pow (m + 2) hm i).const_mul (-(a i))
    have h0 := integral_mul_coord_grad_eq_neg (φ := fun u : E3 ↦ (u i) ^ (m + 1))
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.pow (m + 1)) hf_cd i
      (hint_pow (m + 1) (by omega) i) hgrad_p_int hgrad_f_int
    simp_rw [hgrad_f, hgrad_p] at h0
    have h1 : -(a i) * ∫ v : E3, (v i) ^ (m + 2) * f v =
        -((m + 1 : ℕ) : ℝ) * ∫ v : E3, (v i) ^ m * f v := by
      rw [show (fun v : E3 ↦ (v i) ^ (m + 1) * (-(a i * v i) * f v)) =
          fun v ↦ -(a i) * ((v i) ^ (m + 2) * f v) by funext v; ring,
        show (fun v : E3 ↦ ((m + 1 : ℕ) : ℝ) * (v i) ^ m * f v) =
          fun v ↦ ((m + 1 : ℕ) : ℝ) * ((v i) ^ m * f v) by funext v; ring,
        integral_const_mul, integral_const_mul] at h0
      linarith
    have hane : a i ≠ 0 := (ha_pos i).ne'
    field_simp [hane] at h1 ⊢; linarith
  have h_int_vi2 : ∀ i : Fin 3, ∫ v : E3, (v i) ^ 2 * f v = (a i)⁻¹ := fun i ↦ by
    simpa [h_int_f] using h_int_step 0 (by decide) i
  have h_int_vi4 : ∀ i : Fin 3, ∫ v : E3, (v i) ^ 4 * f v = 3 * (a i)⁻¹ ^ 2 := fun i ↦ by
    have h4 := h_int_step 2 (by decide) i; rw [h_int_vi2 i] at h4; norm_num at h4
    linarith [show 3 * (a i)⁻¹ * (a i)⁻¹ = 3 * (a i)⁻¹ ^ 2 by ring]
  have h_int_v4f_le : ∫ v : E3, ‖v‖ ^ 4 * f v ≤
      3 * (3 * (a 0)⁻¹ ^ 2 + 3 * (a 1)⁻¹ ^ 2 + 3 * (a 2)⁻¹ ^ 2) := by
    have h01 : Integrable (fun v : E3 ↦ (v 0) ^ 4 * f v + (v 1) ^ 4 * f v) volume :=
      (hint_pow 4 (by decide) 0).add (hint_pow 4 (by decide) 1)
    have h012 : Integrable (fun v : E3 ↦
        (v 0) ^ 4 * f v + (v 1) ^ 4 * f v + (v 2) ^ 4 * f v) volume :=
      h01.add (hint_pow 4 (by decide) 2)
    refine (integral_mono hint_v4f (h012.const_mul 3) fun v ↦ by
      dsimp only
      nlinarith [hv4_le v, hf_pos v]).trans ?_
    rw [integral_const_mul, integral_add h01 (hint_pow 4 (by decide) 2),
      integral_add (hint_pow 4 (by decide) 0) (hint_pow 4 (by decide) 1),
      h_int_vi4 0, h_int_vi4 1, h_int_vi4 2]
  exact ⟨hf_pos, hf_cd, hgrad_f, hint_f, h_int_f, hint_pow, hint_v2f, hint_v4f,
    h_int_odd_j, h_int_vi, h_int_v, h_int_vi2, h_int_v4f_le⟩

/-- General regularity, moment, L2, gradient, relative Fisher information, and Landau dissipation
identities for an anisotropic centered Gaussian `anisoGaussian a` with `0 < a i ≤ 3 / 2`. -/
theorem anisoGaussian_nonvacuity_general {a : Fin 3 → ℝ}
    (ha_pos : ∀ i : Fin 3, 0 < a i) (ha_le : ∀ i : Fin 3, a i ≤ 3 / 2) :
    let f : E3 → ℝ := anisoGaussian a
    ∫ v, f v = 1 ∧ ∫ v, f v • v = 0 ∧
      ∫ v, ‖v‖ ^ 2 * f v = (a 0)⁻¹ + (a 1)⁻¹ + (a 2)⁻¹ ∧
      (∀ v, 0 < f v) ∧ ContDiff ℝ 1 f ∧
      Integrable (fun v ↦ ‖v‖ ^ 4 * f v) volume ∧ MemLp f 2 volume ∧
      MemLp (fun v ↦ ‖v‖ ^ 2 * f v) 2 volume ∧
      Integrable (fun v ↦ ‖∇ f v‖) volume ∧ Integrable (fun v ↦ ‖v‖ ^ 3 * ‖∇ f v‖) volume ∧
      Integrable (fun v ↦ ‖(f v)⁻¹ • ∇ f v + v‖ ^ 2 * f v) volume ∧
      Integrable (landauDissipationIntegrand 0 f) (volume.prod volume) ∧
      (∫ v, ‖v‖ ^ 4 * f v) ≤ 3 * (3 * (a 0)⁻¹ ^ 2 + 3 * (a 1)⁻¹ ^ 2 + 3 * (a 2)⁻¹ ^ 2) ∧
      (eLpNorm f 2 volume).toReal ≤ 1 ∧
      (∀ v, f v ≤ 1) ∧ (∀ v i, ∇ f v i = -(a i * v i) * f v) ∧
      relFisherInfo f =
        (1 - a 0) ^ 2 * (a 0)⁻¹ + (1 - a 1) ^ 2 * (a 1)⁻¹ + (1 - a 2) ^ 2 * (a 2)⁻¹ ∧
      landauDissipation 0 f =
        (1 / 2) * (a 0 - a 1) ^ 2 * (4 * (a 0)⁻¹ * (a 1)⁻¹) +
        (1 / 2) * (a 1 - a 2) ^ 2 * (4 * (a 1)⁻¹ * (a 2)⁻¹) +
        (1 / 2) * (a 2 - a 0) ^ 2 * (4 * (a 2)⁻¹ * (a 0)⁻¹) := by
  intro f
  obtain ⟨hf_pos, hf_cd, hgrad_f, hint_f, h_int_f, hint_pow, hint_v2f, hint_v4f,
    h_int_odd_j, h_int_vi, h_int_v, h_int_vi2, h_int_v4f_le⟩ :=
    anisoGaussian_regularity_and_moments ha_pos
  have hf_le1 : ∀ v : E3, f v ≤ 1 := fun v ↦ by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h1 : (6 : ℝ) ≤ (2 * Real.pi) ^ ((3 : ℝ) / 2) := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity),
        Real.rpow_one, ← Real.sqrt_eq_rpow]
      have hsq : (1 : ℝ) ≤ √(2 * Real.pi) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
      nlinarith
    have hs : ∀ i : Fin 3, √(a i) ≤ 3 / 2 := fun i ↦ by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Real.sqrt_le_sqrt ((ha_le i).trans (by norm_num))
    have hZ1 : √(a 0) * √(a 1) * √(a 2) / (2 * Real.pi) ^ ((3 : ℝ) / 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hprod : √(a 0) * √(a 1) * √(a 2) ≤ 27 / 8 :=
        (mul_le_mul (mul_le_mul (hs 0) (hs 1) (Real.sqrt_nonneg _) (by norm_num))
          (hs 2) (Real.sqrt_nonneg _) (by norm_num)).trans (by norm_num)
      linarith
    dsimp only [f]; rw [anisoGaussian_def]
    refine (mul_le_of_le_one_left (Real.exp_pos _).le hZ1).trans (Real.exp_le_one_iff.mpr (by
      have h0 : 0 ≤ a 0 * v 0 ^ 2 + a 1 * v 1 ^ 2 + a 2 * v 2 ^ 2 := by
        nlinarith [ha_pos 0, ha_pos 1, ha_pos 2, sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      linarith))
  have hf_L2 : MemLp f 2 volume := by
    rw [memLp_two_iff_integrable_sq hint_f.aestronglyMeasurable]
    exact hint_f.mono' (hf_cd.continuous.pow 2).aestronglyMeasurable (ae_of_all _ fun v ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [hf_pos v, hf_le1 v])
  have hlp2_le1 : (eLpNorm f 2 volume).toReal ≤ 1 := by
    rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
      hf_L2.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs]
    refine Real.rpow_le_one (integral_nonneg fun v ↦ sq_nonneg _) ?_ (by norm_num)
    rw [← h_int_f]
    exact integral_mono ((memLp_two_iff_integrable_sq hint_f.aestronglyMeasurable).mp hf_L2)
      hint_f fun v ↦ by nlinarith [hf_pos v, hf_le1 v]
  have hg_L2 : MemLp (fun v ↦ ‖v‖ ^ 2 * f v) 2 volume := by
    rw [memLp_two_iff_integrable_sq hint_v2f.aestronglyMeasurable]
    exact hint_v4f.mono'
      (((continuous_norm.pow 2).mul hf_cd.continuous).pow 2).aestronglyMeasurable
      (ae_of_all _ fun v ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _),
          show (‖v‖ ^ 2 * f v) ^ 2 = (‖v‖ ^ 4 * f v) * f v by ring]
        nlinarith [hf_pos v, hf_le1 v, mul_nonneg (pow_nonneg (norm_nonneg v) 4) (hf_pos v).le])
  have hgrad_norm : ∀ v : E3, ‖∇ f v‖ ≤ 2 * ‖v‖ * f v := fun v ↦ by
    have hn2 : ‖∇ f v‖ ^ 2 ≤ (2 * ‖v‖ * f v) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      rw [hgrad_f, hgrad_f, hgrad_f]
      have ha0 := (ha_pos 0).le; have ha1 := (ha_pos 1).le; have ha2 := (ha_pos 2).le
      have hb0 : a 0 ≤ 2 := (ha_le 0).trans (by norm_num)
      have hb1 : a 1 ≤ 2 := (ha_le 1).trans (by norm_num)
      have hb2 : a 2 ≤ 2 := (ha_le 2).trans (by norm_num)
      have ha0sq : a 0 ^ 2 ≤ 4 := by nlinarith
      have ha1sq : a 1 ^ 2 ≤ 4 := by nlinarith
      have ha2sq : a 2 ^ 2 ≤ 4 := by nlinarith
      have h0 : (-(a 0 * v 0) * f v) ^ 2 ≤ 4 * (v 0 ^ 2 * f v ^ 2) := by
        calc (-(a 0 * v 0) * f v) ^ 2 = a 0 ^ 2 * (v 0 ^ 2 * f v ^ 2) := by ring
          _ ≤ 4 * (v 0 ^ 2 * f v ^ 2) :=
              mul_le_mul_of_nonneg_right ha0sq (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      have h1 : (-(a 1 * v 1) * f v) ^ 2 ≤ 4 * (v 1 ^ 2 * f v ^ 2) := by
        calc (-(a 1 * v 1) * f v) ^ 2 = a 1 ^ 2 * (v 1 ^ 2 * f v ^ 2) := by ring
          _ ≤ 4 * (v 1 ^ 2 * f v ^ 2) :=
              mul_le_mul_of_nonneg_right ha1sq (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      have h2 : (-(a 2 * v 2) * f v) ^ 2 ≤ 4 * (v 2 ^ 2 * f v ^ 2) := by
        calc (-(a 2 * v 2) * f v) ^ 2 = a 2 ^ 2 * (v 2 ^ 2 * f v ^ 2) := by ring
          _ ≤ 4 * (v 2 ^ 2 * f v ^ 2) :=
              mul_le_mul_of_nonneg_right ha2sq (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      have hnorm : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      calc (-(a 0 * v 0) * f v) ^ 2 + (-(a 1 * v 1) * f v) ^ 2 + (-(a 2 * v 2) * f v) ^ 2
          ≤ 4 * (v 0 ^ 2 * f v ^ 2) + 4 * (v 1 ^ 2 * f v ^ 2) + 4 * (v 2 ^ 2 * f v ^ 2) := by
            linarith
        _ = (2 * ‖v‖ * f v) ^ 2 := by
            rw [show (2 * ‖v‖ * f v) ^ 2 = 4 * ‖v‖ ^ 2 * f v ^ 2 by ring, hnorm]; ring
    have hnn : 0 ≤ 2 * ‖v‖ * f v := by
      dsimp only [f]; exact mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg v)) (hf_pos v).le
    nlinarith [norm_nonneg (∇ f v)]
  have hd : Integrable (fun v ↦ ‖∇ f v‖) volume :=
    ((hint_f.add hint_v2f).const_mul 2).mono'
      (TauCeti.measurable_gradient f).norm.aestronglyMeasurable (ae_of_all _ fun v ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        dsimp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply]
        nlinarith [hgrad_norm v, sq_nonneg (‖v‖ - 1), hf_pos v])
  have hv3d : Integrable (fun v ↦ ‖v‖ ^ 3 * ‖∇ f v‖) volume :=
    (hint_v4f.const_mul 2).mono'
      ((continuous_norm.aestronglyMeasurable.pow 3).mul hd.aestronglyMeasurable)
      (ae_of_all _ fun v ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        calc ‖v‖ ^ 3 * ‖∇ f v‖ ≤ ‖v‖ ^ 3 * (2 * ‖v‖ * f v) :=
              mul_le_mul_of_nonneg_left (hgrad_norm v) (by positivity)
          _ = 2 * (‖v‖ ^ 4 * f v) := by ring)
  have hfisher_pt : ∀ v : E3, ‖(f v)⁻¹ • ∇ f v + v‖ ^ 2 * f v =
      ∑ i : Fin 3, (1 - a i) ^ 2 * ((v i) ^ 2 * f v) := fun v ↦ by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    rw [hgrad_f]
    dsimp only [f]
    field_simp [(hf_pos v).ne']; ring
  have hfisher_fn : (fun v ↦ ‖(f v)⁻¹ • ∇ f v + v‖ ^ 2 * f v) =
      fun v ↦ (1 - a 0) ^ 2 * ((v 0) ^ 2 * f v) +
        (1 - a 1) ^ 2 * ((v 1) ^ 2 * f v) +
        (1 - a 2) ^ 2 * ((v 2) ^ 2 * f v) := by
    funext v; rw [hfisher_pt, Fin.sum_univ_three]
  have hf0 : Integrable (fun v : E3 ↦ (1 - a 0) ^ 2 * ((v 0) ^ 2 * f v)) volume :=
    (hint_pow 2 (by decide) 0).const_mul _
  have hf1 : Integrable (fun v : E3 ↦ (1 - a 1) ^ 2 * ((v 1) ^ 2 * f v)) volume :=
    (hint_pow 2 (by decide) 1).const_mul _
  have hf2 : Integrable (fun v : E3 ↦ (1 - a 2) ^ 2 * ((v 2) ^ 2 * f v)) volume :=
    (hint_pow 2 (by decide) 2).const_mul _
  have hf01 : Integrable (fun v : E3 ↦
      (1 - a 0) ^ 2 * ((v 0) ^ 2 * f v) + (1 - a 1) ^ 2 * ((v 1) ^ 2 * f v)) volume := hf0.add hf1
  have hfisher : Integrable (fun v ↦ ‖(f v)⁻¹ • ∇ f v + v‖ ^ 2 * f v) volume := by
    rw [hfisher_fn]; exact hf01.add hf2
  have hfisher_eq : relFisherInfo f =
      (1 - a 0) ^ 2 * (a 0)⁻¹ + (1 - a 1) ^ 2 * (a 1)⁻¹ + (1 - a 2) ^ 2 * (a 2)⁻¹ := by
    rw [relFisherInfo_def, hfisher_fn, integral_add hf01 hf2, integral_add hf0 hf1,
      integral_const_mul, integral_const_mul, integral_const_mul]
    dsimp only [f]
    rw [h_int_vi2 0, h_int_vi2 1, h_int_vi2 2]
  have hint_m2 : ∀ (m n : ℕ) (hm : m ≤ 2) (hn : n ≤ 2) {i j : Fin 3}, i ≠ j →
      Integrable (fun v : E3 ↦ (v i) ^ m * (v j) ^ n * f v) volume := by
    intro m n hm hn i j hij
    refine (integrable_aniso_monom ha_pos (Pi.single i m + Pi.single j n)
      (fun k ↦ by
        simp only [Pi.add_apply, Pi.single_apply]
        by_cases hki : k = i
        · subst hki; simp [hij]; omega
        · by_cases hkj : k = j
          · subst hkj; simp [hij.symm]; omega
          · simp [hki, hkj])).1.congr
      (ae_of_all _ fun v ↦ ?_)
    dsimp only [f]
    congr 1
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      simp [Fin.prod_univ_three, Pi.add_apply, Pi.single_apply] <;>
      ring
  have hcov_ne : ∀ {i j : Fin 3}, i ≠ j → ∫ v : E3, v i * v j * f v = 0 := fun {i j} hij ↦
    h_int_odd_j (fun u ↦ u i) (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff j
      (fun v ↦ by simp [grad_coord_proj, hij.symm])
      (by simpa using hint_pow 1 (by decide) i)
      (by simpa using hint_m2 1 1 (by decide) (by decide) hij)
  have hi2j_0 : ∀ {i j : Fin 3}, i ≠ j → ∫ w : E3, (w i) ^ 2 * w j * f w = 0 := fun {i j} hij ↦
    h_int_odd_j (fun u ↦ (u i) ^ 2) ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.pow 2) j
      (fun v ↦ by
        rw [grad_coord_eq_fderiv]
        change (fderiv ℝ (fun u : E3 ↦ (EuclideanSpace.proj (𝕜 := ℝ) i u) ^ 2) v)
          (EuclideanSpace.single j 1) = 0
        rw [(((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := v)).pow 2).fderiv]; simp [hij])
      (hint_pow 2 (by decide) i) (by simpa using hint_m2 2 1 (by decide) (by decide) hij)
  have hprod_coord : ∀ {i j : Fin 3}, i ≠ j →
      Integrable (fun p : E3 × E3 ↦
        f p.1 * f p.2 * (p.1 i - p.2 i) ^ 2 * (p.1 j - p.2 j) ^ 2) (volume.prod volume) ∧
      ∫ p : E3 × E3, f p.1 * f p.2 * (p.1 i - p.2 i) ^ 2 * (p.1 j - p.2 j) ^ 2
        ∂(volume.prod volume) = 4 * (a i)⁻¹ * (a j)⁻¹ := by
    intro i j hij
    have hint_i2j2 : Integrable (fun v : E3 ↦ (v i) ^ 2 * (v j) ^ 2 * f v) volume ∧
        ∫ v : E3, (v i) ^ 2 * (v j) ^ 2 * f v = (a i)⁻¹ * (a j)⁻¹ := by
      refine ⟨hint_m2 2 2 (by decide) (by decide) hij, ?_⟩
      have hdφ : ∀ v : E3, ∇ (fun u : E3 ↦ (u i) ^ 2 * u j) v j = (v i) ^ 2 := fun v ↦ by
        rw [grad_coord_eq_fderiv]
        change (fderiv ℝ ((fun u : E3 ↦ (EuclideanSpace.proj (𝕜 := ℝ) i u) ^ 2) *
          (fun u : E3 ↦ EuclideanSpace.proj (𝕜 := ℝ) j u)) v)
          (EuclideanSpace.single j 1) = (v i) ^ 2
        rw [((((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := v)).pow 2).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt (x := v))).fderiv]
        simp [hij]
      have h0 := integral_mul_coord_grad_eq_neg (φ := fun u : E3 ↦ (u i) ^ 2 * u j)
        (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.pow 2).mul
          (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff) hf_cd j
        ((hint_m2 2 1 (by decide) (by decide) hij).congr (ae_of_all _ fun v ↦ by dsimp only; ring))
        (by simp_rw [hdφ]; exact hint_pow 2 (by decide) i)
        (by simp_rw [hgrad_f]; exact ((hint_m2 2 2 (by decide) (by decide) hij).const_mul
          (-(a j))).congr (ae_of_all _ fun v ↦ by dsimp only; ring))
      simp_rw [hgrad_f, hdφ, h_int_vi2 i] at h0
      have h1 : -(a j) * ∫ v : E3, (v i) ^ 2 * (v j) ^ 2 * f v = -((a i)⁻¹) := by
        rw [← integral_const_mul,
          show (fun v : E3 ↦ -(a j) * ((v i) ^ 2 * (v j) ^ 2 * f v)) =
            fun v ↦ (v i) ^ 2 * v j * (-(a j * v j) * f v) by funext v; ring]
        exact h0
      have hane : a j ≠ 0 := (ha_pos j).ne'
      field_simp [hane] at h1 ⊢; linarith
    have hint_p : Integrable (fun p : E3 × E3 ↦
        f p.1 * f p.2 * (p.1 i - p.2 i) ^ 2 * (p.1 j - p.2 j) ^ 2) (volume.prod volume) := by
      have haesm : AEStronglyMeasurable (fun p : E3 × E3 ↦
          f p.1 * f p.2 * (p.1 i - p.2 i) ^ 2 * (p.1 j - p.2 j) ^ 2) (volume.prod volume) :=
        ((((hf_cd.continuous.comp continuous_fst).mul (hf_cd.continuous.comp continuous_snd)).mul
          ((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_fst).sub
            ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd)).pow 2)).mul
          ((((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_fst).sub
            ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
              continuous_snd)).pow 2)).aestronglyMeasurable
      refine (((((hint_m2 2 2 (by decide) (by decide) hij).mul_prod hint_f).add
        ((hint_pow 2 (by decide) i).mul_prod (hint_pow 2 (by decide) j))).add
        (((hint_pow 2 (by decide) j).mul_prod (hint_pow 2 (by decide) i)).add
          (hint_f.mul_prod (hint_m2 2 2 (by decide) (by decide) hij)))).const_mul 4).mono'
        haesm (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hf_pos p.1).le (hf_pos p.2).le)
        (sq_nonneg _)) (sq_nonneg _))]
      dsimp only [Pi.add_apply]
      have h1 : (p.1 i - p.2 i) ^ 2 ≤ 2 * (p.1 i ^ 2 + p.2 i ^ 2) := by
        nlinarith [sq_nonneg (p.1 i + p.2 i)]
      have h2 : (p.1 j - p.2 j) ^ 2 ≤ 2 * (p.1 j ^ 2 + p.2 j ^ 2) := by
        nlinarith [sq_nonneg (p.1 j + p.2 j)]
      have hprod_nn := mul_nonneg (hf_pos p.1).le (hf_pos p.2).le
      calc f p.1 * f p.2 * (p.1 i - p.2 i) ^ 2 * (p.1 j - p.2 j) ^ 2
          ≤ (f p.1 * f p.2) * (2 * (p.1 i ^ 2 + p.2 i ^ 2) * (2 * (p.1 j ^ 2 + p.2 j ^ 2))) := by
            rw [mul_assoc (f p.1 * f p.2)]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul h1 h2 (sq_nonneg _) (by positivity)) hprod_nn
        _ = 4 * ((p.1 i ^ 2 * p.1 j ^ 2 * f p.1 * f p.2 + p.1 i ^ 2 * f p.1 * (p.2 j ^ 2 * f p.2)) +
              (p.1 j ^ 2 * f p.1 * (p.2 i ^ 2 * f p.2) +
                f p.1 * (p.2 i ^ 2 * p.2 j ^ 2 * f p.2))) := by
            ring
    refine ⟨hint_p, ?_⟩
    rw [integral_prod _ hint_p]
    have hinner : ∀ v : E3, ∫ w : E3, f v * f w * (v i - w i) ^ 2 * (v j - w j) ^ 2 =
        f v * (((v i) ^ 2 + (a i)⁻¹) * ((v j) ^ 2 + (a j)⁻¹)) := fun v ↦ by
      have ht00 : Integrable (fun w : E3 ↦ f v * ((w i) ^ 2 * (w j) ^ 2 * f w)) volume :=
        (hint_m2 2 2 (by decide) (by decide) hij).const_mul (f v)
      have ht01 : Integrable (fun w : E3 ↦ (-2 * f v * v j) * ((w i) ^ 2 * w j * f w)) volume :=
        ((hint_m2 2 1 (by decide) (by decide) hij).const_mul (-2 * f v * v j)).congr
          (ae_of_all _ fun w ↦ by dsimp only; ring)
      have ht02 : Integrable (fun w : E3 ↦ (f v * (v j) ^ 2) * ((w i) ^ 2 * f w)) volume :=
        (hint_pow 2 (by decide) i).const_mul (f v * (v j) ^ 2)
      have ht001 : Integrable (fun w : E3 ↦
          f v * ((w i) ^ 2 * (w j) ^ 2 * f w) +
            (-2 * f v * v j) * ((w i) ^ 2 * w j * f w)) volume :=
        ht00.add ht01
      have ht0 : Integrable (fun w : E3 ↦
          f v * ((w i) ^ 2 * (w j) ^ 2 * f w) + (-2 * f v * v j) * ((w i) ^ 2 * w j * f w) +
          (f v * (v j) ^ 2) * ((w i) ^ 2 * f w)) volume := ht001.add ht02
      have ht10 : Integrable (fun w : E3 ↦ (-2 * f v * v i) * (w i * (w j) ^ 2 * f w)) volume :=
        ((hint_m2 1 2 (by decide) (by decide) hij).const_mul (-2 * f v * v i)).congr
          (ae_of_all _ fun w ↦ by dsimp only; ring)
      have ht11 : Integrable (fun w : E3 ↦ (4 * f v * v i * v j) * (w i * w j * f w)) volume :=
        ((hint_m2 1 1 (by decide) (by decide) hij).const_mul (4 * f v * v i * v j)).congr
          (ae_of_all _ fun w ↦ by dsimp only; ring)
      have ht12 : Integrable (fun w : E3 ↦ (-2 * f v * v i * (v j) ^ 2) * (w i * f w)) volume :=
        ((hint_pow 1 (by decide) i).const_mul (-2 * f v * v i * (v j) ^ 2)).congr
          (ae_of_all _ fun w ↦ by dsimp only; ring)
      have ht101 : Integrable (fun w : E3 ↦
          (-2 * f v * v i) * (w i * (w j) ^ 2 * f w) +
          (4 * f v * v i * v j) * (w i * w j * f w)) volume := ht10.add ht11
      have ht1 : Integrable (fun w : E3 ↦
          (-2 * f v * v i) * (w i * (w j) ^ 2 * f w) + (4 * f v * v i * v j) * (w i * w j * f w) +
          (-2 * f v * v i * (v j) ^ 2) * (w i * f w)) volume := ht101.add ht12
      have ht20 : Integrable (fun w : E3 ↦ (f v * (v i) ^ 2) * ((w j) ^ 2 * f w)) volume :=
        (hint_pow 2 (by decide) j).const_mul (f v * (v i) ^ 2)
      have ht21 : Integrable (fun w : E3 ↦ (-2 * f v * (v i) ^ 2 * v j) * (w j * f w)) volume :=
        ((hint_pow 1 (by decide) j).const_mul (-2 * f v * (v i) ^ 2 * v j)).congr
          (ae_of_all _ fun w ↦ by dsimp only; ring)
      have ht22 : Integrable (fun w : E3 ↦ (f v * (v i) ^ 2 * (v j) ^ 2) * f w) volume :=
        hint_f.const_mul (f v * (v i) ^ 2 * (v j) ^ 2)
      have ht201 : Integrable (fun w : E3 ↦
          (f v * (v i) ^ 2) * ((w j) ^ 2 * f w) +
          (-2 * f v * (v i) ^ 2 * v j) * (w j * f w)) volume := ht20.add ht21
      have ht2 : Integrable (fun w : E3 ↦
          (f v * (v i) ^ 2) * ((w j) ^ 2 * f w) + (-2 * f v * (v i) ^ 2 * v j) * (w j * f w) +
          (f v * (v i) ^ 2 * (v j) ^ 2) * f w) volume := ht201.add ht22
      have ht01_all : Integrable (fun w : E3 ↦
          (f v * ((w i) ^ 2 * (w j) ^ 2 * f w) + (-2 * f v * v j) * ((w i) ^ 2 * w j * f w) +
            (f v * (v j) ^ 2) * ((w i) ^ 2 * f w)) +
          ((-2 * f v * v i) * (w i * (w j) ^ 2 * f w) + (4 * f v * v i * v j) * (w i * w j * f w) +
            (-2 * f v * v i * (v j) ^ 2) * (w i * f w))) volume := ht0.add ht1
      have hi0 : ∫ w : E3, (f v * ((w i) ^ 2 * (w j) ^ 2 * f w) +
          (-2 * f v * v j) * ((w i) ^ 2 * w j * f w) +
          (f v * (v j) ^ 2) * ((w i) ^ 2 * f w)) =
          f v * ((a i)⁻¹ * (a j)⁻¹) + (f v * (v j) ^ 2) * (a i)⁻¹ := by
        rw [integral_add ht001 ht02, integral_add ht00 ht01,
          integral_const_mul, integral_const_mul, integral_const_mul,
          hint_i2j2.2, hi2j_0 hij, h_int_vi2 i]; ring
      have hi1 : ∫ w : E3, ((-2 * f v * v i) * (w i * (w j) ^ 2 * f w) +
          (4 * f v * v i * v j) * (w i * w j * f w) +
          (-2 * f v * v i * (v j) ^ 2) * (w i * f w)) = 0 := by
        have hwij2 : ∫ w : E3, w i * (w j) ^ 2 * f w = 0 := by
          simpa [mul_comm, mul_left_comm] using hi2j_0 hij.symm
        rw [integral_add ht101 ht12, integral_add ht10 ht11,
          integral_const_mul, integral_const_mul, integral_const_mul,
          hwij2, hcov_ne hij, h_int_vi i]; ring
      have hi2 : ∫ w : E3, ((f v * (v i) ^ 2) * ((w j) ^ 2 * f w) +
          (-2 * f v * (v i) ^ 2 * v j) * (w j * f w) +
          (f v * (v i) ^ 2 * (v j) ^ 2) * f w) =
          (f v * (v i) ^ 2) * (a j)⁻¹ + f v * (v i) ^ 2 * (v j) ^ 2 := by
        rw [integral_add ht201 ht22, integral_add ht20 ht21,
          integral_const_mul, integral_const_mul, integral_const_mul,
          h_int_vi2 j, h_int_vi j, h_int_f]; ring
      rw [show (fun w : E3 ↦ f v * f w * (v i - w i) ^ 2 * (v j - w j) ^ 2) =
          fun w ↦ (f v * ((w i) ^ 2 * (w j) ^ 2 * f w) +
              (-2 * f v * v j) * ((w i) ^ 2 * w j * f w) +
            (f v * (v j) ^ 2) * ((w i) ^ 2 * f w)) +
            ((-2 * f v * v i) * (w i * (w j) ^ 2 * f w) +
              (4 * f v * v i * v j) * (w i * w j * f w) +
            (-2 * f v * v i * (v j) ^ 2) * (w i * f w)) +
            ((f v * (v i) ^ 2) * ((w j) ^ 2 * f w) + (-2 * f v * (v i) ^ 2 * v j) * (w j * f w) +
            (f v * (v i) ^ 2 * (v j) ^ 2) * f w) by funext w; ring,
        integral_add ht01_all ht2, integral_add ht0 ht1, hi0, hi1, hi2]
      ring
    simp_rw [hinner]
    have hvi : Integrable (fun v : E3 ↦ (a j)⁻¹ * ((v i) ^ 2 * f v)) volume :=
      (hint_pow 2 (by decide) i).const_mul _
    have hvj : Integrable (fun v : E3 ↦ (a i)⁻¹ * ((v j) ^ 2 * f v)) volume :=
      (hint_pow 2 (by decide) j).const_mul _
    have hvf : Integrable (fun v : E3 ↦ ((a i)⁻¹ * (a j)⁻¹) * f v) volume :=
      hint_f.const_mul _
    have hvjf : Integrable (fun v : E3 ↦
        (a i)⁻¹ * ((v j) ^ 2 * f v) + ((a i)⁻¹ * (a j)⁻¹) * f v) volume := hvj.add hvf
    have hvijf : Integrable (fun v : E3 ↦
        (a j)⁻¹ * ((v i) ^ 2 * f v) +
          ((a i)⁻¹ * ((v j) ^ 2 * f v) + ((a i)⁻¹ * (a j)⁻¹) * f v)) volume := hvi.add hvjf
    rw [show (fun v : E3 ↦ f v * (((v i) ^ 2 + (a i)⁻¹) * ((v j) ^ 2 + (a j)⁻¹))) =
        fun v ↦ (v i) ^ 2 * (v j) ^ 2 * f v + ((a j)⁻¹ * ((v i) ^ 2 * f v) +
          ((a i)⁻¹ * ((v j) ^ 2 * f v) + ((a i)⁻¹ * (a j)⁻¹) * f v)) by funext v; ring,
      integral_add hint_i2j2.1 hvijf, integral_add hvi hvjf, integral_add hvj hvf,
      integral_const_mul, integral_const_mul, integral_const_mul,
      hint_i2j2.2, h_int_vi2 i, h_int_vi2 j, h_int_f]; ring
  have hd0 : Integrable (fun p : E3 × E3 ↦ (1 / 2 : ℝ) * (a 0 - a 1) ^ 2 *
      (f p.1 * f p.2 * (p.1 0 - p.2 0) ^ 2 * (p.1 1 - p.2 1) ^ 2)) (volume.prod volume) :=
    (hprod_coord (by decide : (0 : Fin 3) ≠ 1)).1.const_mul _
  have hd1 : Integrable (fun p : E3 × E3 ↦ (1 / 2 : ℝ) * (a 1 - a 2) ^ 2 *
      (f p.1 * f p.2 * (p.1 1 - p.2 1) ^ 2 * (p.1 2 - p.2 2) ^ 2)) (volume.prod volume) :=
    (hprod_coord (by decide : (1 : Fin 3) ≠ 2)).1.const_mul _
  have hd2 : Integrable (fun p : E3 × E3 ↦ (1 / 2 : ℝ) * (a 2 - a 0) ^ 2 *
      (f p.1 * f p.2 * (p.1 2 - p.2 2) ^ 2 * (p.1 0 - p.2 0) ^ 2)) (volume.prod volume) :=
    (hprod_coord (by decide : (2 : Fin 3) ≠ 0)).1.const_mul _
  have hd01 : Integrable (fun p : E3 × E3 ↦
      (1 / 2 : ℝ) * (a 0 - a 1) ^ 2 *
        (f p.1 * f p.2 * (p.1 0 - p.2 0) ^ 2 * (p.1 1 - p.2 1) ^ 2) +
      (1 / 2 : ℝ) * (a 1 - a 2) ^ 2 *
        (f p.1 * f p.2 * (p.1 1 - p.2 1) ^ 2 * (p.1 2 - p.2 2) ^ 2)) (volume.prod volume) :=
    hd0.add hd1
  have hdiss_eq : (fun p : E3 × E3 ↦ landauDissipationIntegrand 0 f p) =
      fun p ↦ (1 / 2 : ℝ) * (a 0 - a 1) ^ 2 *
          (f p.1 * f p.2 * (p.1 0 - p.2 0) ^ 2 * (p.1 1 - p.2 1) ^ 2) +
        (1 / 2 : ℝ) * (a 1 - a 2) ^ 2 *
          (f p.1 * f p.2 * (p.1 1 - p.2 1) ^ 2 * (p.1 2 - p.2 2) ^ 2) +
        (1 / 2 : ℝ) * (a 2 - a 0) ^ 2 *
          (f p.1 * f p.2 * (p.1 2 - p.2 2) ^ 2 * (p.1 0 - p.2 0) ^ 2) := funext fun p ↦ by
    rw [landauDissipationIntegrand_eq_crossTerm le_rfl, Real.rpow_zero, mul_one,
      Fin.sum_univ_three]
    simp only [Fin.isValue, Fin.reduceAdd]
    rw [landauCrossTerm_def, landauCrossTerm_def, landauCrossTerm_def]
    simp only [f]
    rw [hgrad_f p.1 0, hgrad_f p.1 1, hgrad_f p.1 2, hgrad_f p.2 0, hgrad_f p.2 1, hgrad_f p.2 2]
    field_simp [(hf_pos p.1).ne', (hf_pos p.2).ne']; ring
  have hdiss_int : Integrable (landauDissipationIntegrand 0 f) (volume.prod volume) := by
    change Integrable (fun p : E3 × E3 ↦ landauDissipationIntegrand 0 f p) (volume.prod volume)
    rw [hdiss_eq]
    exact hd01.add hd2
  have hdiss_eq_val : landauDissipation 0 f =
      (1 / 2) * (a 0 - a 1) ^ 2 * (4 * (a 0)⁻¹ * (a 1)⁻¹) +
      (1 / 2) * (a 1 - a 2) ^ 2 * (4 * (a 1)⁻¹ * (a 2)⁻¹) +
      (1 / 2) * (a 2 - a 0) ^ 2 * (4 * (a 2)⁻¹ * (a 0)⁻¹) := by
    rw [landauDissipation_def]
    change ∫ p : E3 × E3, (fun p : E3 × E3 ↦ landauDissipationIntegrand 0 f p) p
      ∂(volume.prod volume) = _
    rw [hdiss_eq, integral_add hd01 hd2, integral_add hd0 hd1,
      integral_const_mul, integral_const_mul, integral_const_mul,
      (hprod_coord (by decide : (0 : Fin 3) ≠ 1)).2,
      (hprod_coord (by decide : (1 : Fin 3) ≠ 2)).2,
      (hprod_coord (by decide : (2 : Fin 3) ≠ 0)).2]
  have h_int_v2f_eq : ∫ v : E3, ‖v‖ ^ 2 * f v = (a 0)⁻¹ + (a 1)⁻¹ + (a 2)⁻¹ := by
    have h01 : Integrable (fun v : E3 ↦ (v 0) ^ 2 * f v + (v 1) ^ 2 * f v) volume :=
      (hint_pow 2 (by decide) 0).add (hint_pow 2 (by decide) 1)
    rw [show (fun v : E3 ↦ ‖v‖ ^ 2 * f v) =
        fun v ↦ (v 0) ^ 2 * f v + (v 1) ^ 2 * f v + (v 2) ^ 2 * f v by
      funext v; rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs]; ring,
      integral_add h01 (hint_pow 2 (by decide) 2),
      integral_add (hint_pow 2 (by decide) 0) (hint_pow 2 (by decide) 1),
      h_int_vi2 0, h_int_vi2 1, h_int_vi2 2]
  exact ⟨h_int_f, h_int_v, h_int_v2f_eq, hf_pos, hf_cd, hint_v4f, hf_L2, hg_L2, hd, hv3d,
    hfisher, hdiss_int, h_int_v4f_le, hlp2_le1, hf_le1, hgrad_f, hfisher_eq, hdiss_eq_val⟩

/-- **Non-vacuity check** for Theorem 1 (`relFisherInfo_le_landauDissipation`): for `γ = 0` and
the anisotropic Gaussian `f = anisoGaussian ![50 / 51, 50 / 49, 1]`, every hypothesis of Theorem 1
holds and both `relFisherInfo f > 0` and `landauDissipation 0 f > 0` are strictly positive. -/
theorem anisoGaussian_nonvacuity :
    let a : Fin 3 → ℝ := ![50 / 51, 50 / 49, 1]
    let f : E3 → ℝ := anisoGaussian a
    IsNormalizedDensity f ∧ (∀ v, 0 < f v) ∧ ContDiff ℝ 1 f ∧
      Integrable (fun v ↦ ‖v‖ ^ 4 * f v) volume ∧ MemLp f 2 volume ∧
      MemLp (fun v ↦ ‖v‖ ^ 2 * f v) 2 volume ∧
      Integrable (fun v ↦ ‖∇ f v‖) volume ∧ Integrable (fun v ↦ ‖v‖ ^ 3 * ‖∇ f v‖) volume ∧
      Integrable (fun v ↦ ‖(f v)⁻¹ • ∇ f v + v‖ ^ 2 * f v) volume ∧
      Integrable (landauDissipationIntegrand 0 f) (volume.prod volume) ∧
      (∫ v, ‖v‖ ^ 4 * f v) * (1 + 2 * √Real.pi * (eLpNorm f 2 volume).toReal) *
        landauDissipation 0 f ≤ 27 / 32 ∧
      0 < relFisherInfo f ∧ 0 < landauDissipation 0 f := by
  intro a f
  have ha_pos : ∀ i : Fin 3, 0 < a i := fun i ↦ by fin_cases i <;> norm_num [a]
  have ha_le : ∀ i : Fin 3, a i ≤ 3 / 2 := fun i ↦ by fin_cases i <;> norm_num [a]
  obtain ⟨hmass, hmom, henerg, hpos, hcd, hv4, hf2, hg2, hd, hv3d, hfisher, hdiss_int,
    hv4_le, hlp2_le1, _, _, hfisher_eq, hdiss_eq⟩ := anisoGaussian_nonvacuity_general ha_pos ha_le
  have hnorm : IsNormalizedDensity f := ⟨hmass, hmom, by rw [henerg]; norm_num [a]⟩
  have hv4_28 : ∫ v, ‖v‖ ^ 4 * f v ≤ 28 := by
    refine hv4_le.trans ?_; norm_num [a]
  have hfisher_pos : 0 < relFisherInfo f := by
    rw [hfisher_eq]; norm_num [a]
  have hdiss_val : landauDissipation 0 f = 4 / 833 := by
    rw [hdiss_eq]; norm_num [a]
  refine ⟨hnorm, hpos, hcd, hv4, hf2, hg2, hd, hv3d, hfisher, hdiss_int, ?_, hfisher_pos,
    by rw [hdiss_val]; norm_num⟩
  have h1_le : 1 + 2 * √Real.pi * (eLpNorm f 2 volume).toReal ≤ 5 := by
    have hpi_lt : Real.pi < 4 := by linarith [Real.pi_lt_d4]
    have hsq : √Real.pi ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by linarith)
    nlinarith [Real.sqrt_nonneg Real.pi, ENNReal.toReal_nonneg (a := eLpNorm f 2 volume)]
  rw [hdiss_val]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul hv4_28 h1_le (by positivity) (by norm_num)) (by norm_num)).trans
    (by norm_num)

end NonVacuity

end Papers.arxiv_2401_02877
