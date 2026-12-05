module

public import Papers.arxiv_2401_02877.Defs
public import Papers.arxiv_2401_02877.KernelCalculus
public import Papers.arxiv_2401_02877.LandauConservation

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient

/-!
# Landau--Fermi--Dirac Conservation Laws, Entropy Dissipation Identity, and Non-Vacuity Witness

Formalization of the formal conservation laws (`\eqref{conserv_lfd}`), the quantum entropy
dissipation identity (`\eqref{mded}` in Section 4), and an intended-domain non-vacuity check for
Proposition 2 in Laurent Desvillettes,
*Some remarks about the Link between the Fisher information and Landau or Landau-Fermi-Dirac
entropy dissipation* (`arXiv:2401.02877`):

1. **Formal conservation of mass, momentum, and kinetic energy** (`\eqref{conserv_lfd}`):
   `Papers.arxiv_2401_02877.integral_lfdOperator_eq_zero`,
   `Papers.arxiv_2401_02877.integral_coord_mul_lfdOperator_eq_zero`,
   `Papers.arxiv_2401_02877.integral_half_norm_sq_mul_lfdOperator_eq_zero`.
2. **Formal LFD entropy dissipation identity** (`\eqref{mded}` in Section 4):
   `Papers.arxiv_2401_02877.neg_integral_lfdOperator_mul_log_div_eq_lfdDissipation`.
3. **Intended-domain non-vacuity check for Proposition 2**:
   `Papers.arxiv_2401_02877.lfd_anisoGaussian_nonvacuity`.

## Source correspondence & errata

- `main.tex` (`arXiv:2401.02877`), Section 4 (`\eqref{conserv_lfd}`,
  `\eqref{mded}`).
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

/-! ### 1. Formal LFD Conservation Laws (`\eqref{conserv_lfd}`) and Entropy Dissipation Identity -/

section LfdConservationAndDissipation

private lemma orthProjPerp_neg (z u : E3) : orthProjPerp (-z) u = orthProjPerp z u := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [orthProjPerp_of_ne_zero (neg_ne_zero.mpr hz), orthProjPerp_of_ne_zero hz,
      inner_neg_left, norm_neg, neg_div, neg_smul_neg]

private lemma integral_lfdOperator_mul_eq_weakForm {γ ε : ℝ} {f φ : E3 → ℝ}
    (hflux_cd : ContDiff ℝ 1 (lfdFlux γ ε f)) (hφ : ContDiff ℝ 1 φ)
    (hflux_int : ∀ i : Fin 3, Integrable (fun v ↦ lfdFlux γ ε f v i * φ v) volume)
    (hdflux_int : ∀ i : Fin 3,
      Integrable (fun v ↦ fderiv ℝ (fun u ↦ lfdFlux γ ε f u i) v
        (EuclideanSpace.single i 1) * φ v) volume)
    (hflux_dφ : ∀ i : Fin 3, Integrable (fun v ↦ lfdFlux γ ε f v i * ∇ φ v i) volume)
    (hflux_slice : ∀ v : E3,
      Integrable (fun w ↦ ‖v - w‖ ^ (2 + γ) •
        orthProjPerp (v - w)
          ((f w * (1 - ε * f w)) • ∇ f v - (f v * (1 - ε * f v)) • ∇ f w)) volume)
    (hker_int : Integrable (fun p : E3 × E3 ↦
      ⟪‖p.1 - p.2‖ ^ (2 + γ) •
        orthProjPerp (p.1 - p.2)
          ((f p.2 * (1 - ε * f p.2)) • ∇ f p.1 - (f p.1 * (1 - ε * f p.1)) • ∇ f p.2),
        ∇ φ p.1⟫_ℝ) (volume.prod volume)) :
    ∫ v, lfdOperator γ ε f v * φ v =
      -(1 / 2 : ℝ) * ∫ p : E3 × E3,
        ⟪‖p.1 - p.2‖ ^ (2 + γ) •
          orthProjPerp (p.1 - p.2)
            ((f p.2 * (1 - ε * f p.2)) • ∇ f p.1 - (f p.1 * (1 - ε * f p.1)) • ∇ f p.2),
          ∇ φ p.1 - ∇ φ p.2⟫_ℝ ∂(volume.prod volume) := by
  let K : E3 → E3 → E3 := fun v w ↦
    ‖v - w‖ ^ (2 + γ) • orthProjPerp (v - w)
      ((f w * (1 - ε * f w)) • ∇ f v - (f v * (1 - ε * f v)) • ∇ f w)
  have hK_anti : ∀ v w : E3, K w v = -K v w := fun v w ↦ by
    dsimp only [K]; rw [norm_sub_rev, show w - v = -(v - w) from (neg_sub v w).symm,
      orthProjPerp_neg, ← neg_sub ((f w * (1 - ε * f w)) • ∇ f v), map_neg, smul_neg]
  rw [show (fun v ↦ lfdOperator γ ε f v * φ v) =
        fun v ↦ (∑ i : Fin 3, fderiv ℝ (fun u ↦ lfdFlux γ ε f u i) v
          (EuclideanSpace.single i 1)) * φ v by
      funext v; rw [lfdOperator_def, velDivergence_def],
    integral_sum_fderiv_mul_eq_neg_inner_grad hflux_cd hφ hflux_int hdflux_int hflux_dφ,
    show (fun v : E3 ↦ ⟪lfdFlux γ ε f v, ∇ φ v⟫_ℝ) = fun v ↦ ∫ w, ⟪K v w, ∇ φ v⟫_ℝ by
      funext v
      rw [real_inner_comm, lfdFlux_def,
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

/-- Conservation of mass for the LFD operator (`\eqref{conserv_lfd}`):
`∫ v, lfdOperator γ ε f v = 0`. -/
theorem integral_lfdOperator_eq_zero {γ ε : ℝ} {f : E3 → ℝ}
    (hflux_cd : ContDiff ℝ 1 (lfdFlux γ ε f))
    (hflux_int : ∀ i : Fin 3, Integrable (fun v ↦ lfdFlux γ ε f v i) volume)
    (hdflux_int : ∀ i : Fin 3,
      Integrable (fun v ↦ fderiv ℝ (fun u ↦ lfdFlux γ ε f u i) v
        (EuclideanSpace.single i 1)) volume) :
    ∫ v, lfdOperator γ ε f v = 0 := by
  have h1 := integral_sum_fderiv_mul_eq_neg_inner_grad hflux_cd (contDiff_const (c := (1 : ℝ)))
    (fun i ↦ by simpa only [mul_one] using hflux_int i)
    (fun i ↦ by simpa only [mul_one] using hdflux_int i) (fun i ↦ by simp)
  simpa [lfdOperator_def, velDivergence_def] using h1

/-- Conservation of momentum for the LFD operator (`\eqref{conserv_lfd}`):
`∫ v, v i * lfdOperator γ ε f v = 0`. -/
theorem integral_coord_mul_lfdOperator_eq_zero {γ ε : ℝ} {f : E3 → ℝ} (i : Fin 3)
    (hflux_cd : ContDiff ℝ 1 (lfdFlux γ ε f))
    (hflux_int : ∀ k : Fin 3, Integrable (fun v ↦ lfdFlux γ ε f v k * v i) volume)
    (hdflux_int : ∀ k : Fin 3,
      Integrable (fun v ↦ fderiv ℝ (fun u ↦ lfdFlux γ ε f u k) v
        (EuclideanSpace.single k 1) * v i) volume)
    (hflux_unit : ∀ k : Fin 3, Integrable (fun v ↦ lfdFlux γ ε f v k) volume)
    (hflux_slice : ∀ v : E3,
      Integrable (fun w ↦ ‖v - w‖ ^ (2 + γ) •
        orthProjPerp (v - w)
          ((f w * (1 - ε * f w)) • ∇ f v - (f v * (1 - ε * f v)) • ∇ f w)) volume)
    (hker_int : Integrable (fun p : E3 × E3 ↦
      ⟪‖p.1 - p.2‖ ^ (2 + γ) •
        orthProjPerp (p.1 - p.2)
          ((f p.2 * (1 - ε * f p.2)) • ∇ f p.1 - (f p.1 * (1 - ε * f p.1)) • ∇ f p.2),
        EuclideanSpace.single i 1⟫_ℝ) (volume.prod volume)) :
    ∫ v, v i * lfdOperator γ ε f v = 0 := by
  have hgrad : ∀ v : E3, ∇ (EuclideanSpace.proj (𝕜 := ℝ) i) v = EuclideanSpace.single i 1 :=
    fun v ↦ by
      ext k
      change (∇ (fun u : E3 ↦ u i) v) k = (EuclideanSpace.single i 1) k
      rw [grad_coord_proj]; simp [PiLp.single_apply, eq_comm]
  have hw := integral_lfdOperator_mul_eq_weakForm hflux_cd
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff hflux_int hdflux_int
    (fun k ↦ by
      simp_rw [hgrad]
      by_cases hki : k = i
      · subst hki; simpa [PiLp.single_apply] using hflux_unit k
      · simp [hki])
    hflux_slice (by simp_rw [hgrad]; exact hker_int)
  simp_rw [hgrad, sub_self, inner_zero_right, integral_zero, EuclideanSpace.coe_proj] at hw
  linarith [show ∫ v, v i * lfdOperator γ ε f v =
    ∫ v, lfdOperator γ ε f v * v i from integral_congr_ae (ae_of_all _ fun v ↦ mul_comm _ _)]

/-- Conservation of kinetic energy for the LFD operator (`\eqref{conserv_lfd}`):
`∫ v, (‖v‖ ^ 2 / 2) * lfdOperator γ ε f v = 0`. -/
theorem integral_half_norm_sq_mul_lfdOperator_eq_zero {γ ε : ℝ} {f : E3 → ℝ}
    (hflux_cd : ContDiff ℝ 1 (lfdFlux γ ε f))
    (hflux_int : ∀ k : Fin 3, Integrable (fun v ↦ lfdFlux γ ε f v k * (‖v‖ ^ 2 / 2)) volume)
    (hdflux_int : ∀ k : Fin 3,
      Integrable (fun v ↦ fderiv ℝ (fun u ↦ lfdFlux γ ε f u k) v
        (EuclideanSpace.single k 1) * (‖v‖ ^ 2 / 2)) volume)
    (hflux_v : ∀ k : Fin 3, Integrable (fun v ↦ lfdFlux γ ε f v k * v k) volume)
    (hflux_slice : ∀ v : E3,
      Integrable (fun w ↦ ‖v - w‖ ^ (2 + γ) •
        orthProjPerp (v - w)
          ((f w * (1 - ε * f w)) • ∇ f v - (f v * (1 - ε * f v)) • ∇ f w)) volume)
    (hker_int : Integrable (fun p : E3 × E3 ↦
      ⟪‖p.1 - p.2‖ ^ (2 + γ) •
        orthProjPerp (p.1 - p.2)
          ((f p.2 * (1 - ε * f p.2)) • ∇ f p.1 - (f p.1 * (1 - ε * f p.1)) • ∇ f p.2),
        p.1⟫_ℝ) (volume.prod volume)) :
    ∫ v, (‖v‖ ^ 2 / 2) * lfdOperator γ ε f v = 0 := by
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
  have hw := integral_lfdOperator_mul_eq_weakForm hflux_cd
    hφ_cd hflux_int hdflux_int
    (fun k ↦ by simpa [hgrad] using hflux_v k) hflux_slice (by simpa [hgrad] using hker_int)
  have hzero : ∀ p : E3 × E3,
      ⟪‖p.1 - p.2‖ ^ (2 + γ) •
        orthProjPerp (p.1 - p.2)
          ((f p.2 * (1 - ε * f p.2)) • ∇ f p.1 - (f p.1 * (1 - ε * f p.1)) • ∇ f p.2),
        ∇ (fun u : E3 ↦ ‖u‖ ^ 2 / 2) p.1 - ∇ (fun u : E3 ↦ ‖u‖ ^ 2 / 2) p.2⟫_ℝ = 0 := fun p ↦ by
    rw [hgrad, hgrad, inner_smul_left, starRingEnd_apply, star_trivial, inner_orthProjPerp_left]
    by_cases hp : p.1 - p.2 = 0 <;> simp [hp, orthProjPerp_self_of_ne_zero]
  simp_rw [hzero, integral_zero] at hw
  linarith [show ∫ v, (‖v‖ ^ 2 / 2) * lfdOperator γ ε f v =
    ∫ v, lfdOperator γ ε f v * (‖v‖ ^ 2 / 2) from
      integral_congr_ae (ae_of_all _ fun v ↦ mul_comm _ _)]

/-- LFD entropy dissipation identity (`\eqref{mded}` in Section 4):
`-∫ v, lfdOperator γ ε f v * (Real.log (f v) - Real.log (1 - ε * f v)) =
lfdDissipation γ ε f`. -/
theorem neg_integral_lfdOperator_mul_log_div_eq_lfdDissipation {γ ε : ℝ} {f : E3 → ℝ}
    (hf_pos : ∀ v, 0 < f v) (hf1_pos : ∀ v, 0 < 1 - ε * f v) (hf_cd : ContDiff ℝ 1 f)
    (hflux_cd : ContDiff ℝ 1 (lfdFlux γ ε f))
    (hflux_int : ∀ k : Fin 3,
      Integrable (fun v ↦ lfdFlux γ ε f v k * (Real.log (f v) - Real.log (1 - ε * f v))) volume)
    (hdflux_int : ∀ k : Fin 3,
      Integrable (fun v ↦ fderiv ℝ (fun u ↦ lfdFlux γ ε f u k) v
        (EuclideanSpace.single k 1) * (Real.log (f v) - Real.log (1 - ε * f v))) volume)
    (hflux_dlog : ∀ k : Fin 3,
      Integrable (fun v ↦ lfdFlux γ ε f v k * ((f v * (1 - ε * f v))⁻¹ * ∇ f v k)) volume)
    (hflux_slice : ∀ v : E3,
      Integrable (fun w ↦ ‖v - w‖ ^ (2 + γ) •
        orthProjPerp (v - w)
          ((f w * (1 - ε * f w)) • ∇ f v - (f v * (1 - ε * f v)) • ∇ f w)) volume)
    (hker_int : Integrable (fun p : E3 × E3 ↦
      ⟪‖p.1 - p.2‖ ^ (2 + γ) •
        orthProjPerp (p.1 - p.2)
          ((f p.2 * (1 - ε * f p.2)) • ∇ f p.1 - (f p.1 * (1 - ε * f p.1)) • ∇ f p.2),
        (f p.1 * (1 - ε * f p.1))⁻¹ • ∇ f p.1⟫_ℝ) (volume.prod volume)) :
    -∫ v, lfdOperator γ ε f v * (Real.log (f v) - Real.log (1 - ε * f v)) =
      lfdDissipation γ ε f := by
  have hgrad : ∀ v : E3,
      ∇ (fun u : E3 ↦ Real.log (f u) - Real.log (1 - ε * f u)) v =
        (f v * (1 - ε * f v))⁻¹ • ∇ f v := fun v ↦ by
    rw [← (InnerProductSpace.toDual ℝ E3).injective.eq_iff, toDual_gradient]
    ext h
    have hd1 : HasFDerivAt (fun x : E3 ↦ Real.log (f x)) ((f v)⁻¹ • fderiv ℝ f v) v :=
      (Real.hasDerivAt_log (hf_pos v).ne').comp_hasFDerivAt v
        (hf_cd.differentiable one_ne_zero v).hasFDerivAt
    have hd2_in : HasFDerivAt (fun u : E3 ↦ 1 - ε * f u) ((-ε) • fderiv ℝ f v) v := by
      have hsub : ((fun _ : E3 ↦ (1 : ℝ)) - fun y ↦ ε * f y) = fun u ↦ 1 - ε * f u := rfl
      rw [← hsub]
      simpa [neg_smul] using
        (hasFDerivAt_const (1 : ℝ) v).sub
          ((hf_cd.differentiable one_ne_zero v).hasFDerivAt.const_mul ε)
    have hd2 := (Real.hasDerivAt_log (hf1_pos v).ne').comp_hasFDerivAt v hd2_in
    have hd12 : HasFDerivAt (fun u : E3 ↦ Real.log (f u) - Real.log (1 - ε * f u))
        ((f v)⁻¹ • fderiv ℝ f v - (1 - ε * f v)⁻¹ • ((-ε) • fderiv ℝ f v)) v := hd1.sub hd2
    rw [hd12.fderiv]
    simp only [sub_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hfv : f v ≠ 0 := (hf_pos v).ne'
    have h1v : 1 - ε * f v ≠ 0 := (hf1_pos v).ne'
    have h1v' : 1 - f v * ε ≠ 0 := by linarith [hf1_pos v]
    have hinner : (fderiv ℝ f v) h = ⟪∇ f v, h⟫_ℝ := by
      rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply]
    rw [InnerProductSpace.toDual_apply_apply, inner_smul_left, starRingEnd_apply, star_trivial,
      hinner]
    field_simp [hfv, h1v, h1v']; ring
  have hw := integral_lfdOperator_mul_eq_weakForm hflux_cd
    ((Real.contDiffOn_log.comp_contDiff hf_cd fun v ↦ (hf_pos v).ne').sub
      (Real.contDiffOn_log.comp_contDiff (contDiff_const.sub (contDiff_const.mul hf_cd))
        fun v ↦ (hf1_pos v).ne'))
    hflux_int hdflux_int
    (fun k ↦ by simpa [hgrad] using hflux_dlog k) hflux_slice (by simpa [hgrad] using hker_int)
  dsimp only [Function.comp_apply] at hw
  rw [hw, lfdDissipation_def]
  have hcongr : ∫ p : E3 × E3,
      ⟪‖p.1 - p.2‖ ^ (2 + γ) •
        orthProjPerp (p.1 - p.2)
          ((f p.2 * (1 - ε * f p.2)) • ∇ f p.1 - (f p.1 * (1 - ε * f p.1)) • ∇ f p.2),
        ∇ (fun u : E3 ↦ Real.log (f u) - Real.log (1 - ε * f u)) p.1 -
          ∇ (fun u : E3 ↦ Real.log (f u) - Real.log (1 - ε * f u)) p.2⟫_ℝ
        ∂(volume.prod volume) =
      ∫ p : E3 × E3, 2 * lfdDissipationIntegrand γ ε f p ∂(volume.prod volume) := by
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    have h1 : (f p.2 * (1 - ε * f p.2)) • ∇ f p.1 - (f p.1 * (1 - ε * f p.1)) • ∇ f p.2 =
        (f p.1 * (1 - ε * f p.1) * (f p.2 * (1 - ε * f p.2))) •
          ((f p.1 * (1 - ε * f p.1))⁻¹ • ∇ f p.1 - (f p.2 * (1 - ε * f p.2))⁻¹ • ∇ f p.2) := by
      rw [smul_sub, smul_smul, smul_smul]
      congr 1 <;> congr 1 <;>
        field_simp [(hf_pos p.1).ne', (hf_pos p.2).ne', (hf1_pos p.1).ne', (hf1_pos p.2).ne']
    simp_rw [hgrad]
    rw [h1, map_smul, smul_comm, inner_smul_left, starRingEnd_apply, star_trivial,
      inner_smul_left, starRingEnd_apply, star_trivial, lfdDissipationIntegrand_def]
    simp only [one_div]; ring
  rw [hcongr, integral_const_mul]; ring

end LfdConservationAndDissipation

/-! ### 2. Intended-Domain Non-Vacuity Check for Proposition 2 -/

section LfdNonVacuity

private lemma lfd_anisoGaussian_dissipation_bounds {g : E3 → ℝ}
    (hf_pos : ∀ v, 0 < g v) (hf_le1 : ∀ v, g v ≤ 1) (hf_cont : Continuous g)
    (hint_f : Integrable g volume) (h_int_f : ∫ v, g v = 1)
    (hint_v4f : Integrable (fun v ↦ ‖v‖ ^ 4 * g v) volume)
    (h_int_v4f_le : ∫ v, ‖v‖ ^ 4 * g v ≤ 28)
    (hkap : ∀ v, (1 / 2 : ℝ) ≤ 1 - (1 / 1000000 : ℝ) * g v)
    (hgrad_f : ∀ (v : E3) (i : Fin 3),
      ∇ g v i = -((![1000000 / 1000001, 1000000 / 999999, 1] : Fin 3 → ℝ) i * v i) * g v) :
    Integrable (lfdDissipationIntegrand 0 (1 / 1000000) g) (volume.prod volume) ∧
      lfdDissipation 0 (1 / 1000000) g ≤ 56 / 50000 ∧
      0 < lfdDissipation 0 (1 / 1000000) g := by
  let a : Fin 3 → ℝ := ![1000000 / 1000001, 1000000 / 999999, 1]
  have ha_pos : ∀ i : Fin 3, 0 < a i := fun i ↦ by fin_cases i <;> norm_num [a]
  have ha_le2 : ∀ i : Fin 3, a i ≤ 2 := fun i ↦ by fin_cases i <;> norm_num [a]
  let maj : E3 × E3 → ℝ := fun p ↦ (‖p.1‖ ^ 4 * g p.1) * g p.2 + g p.1 * (‖p.2‖ ^ 4 * g p.2)
  have hmaj_int : Integrable maj (volume.prod volume) :=
    (hint_v4f.mul_prod hint_f).add (hint_f.mul_prod hint_v4f)
  have hmaj_val : ∫ p : E3 × E3, maj p ∂(volume.prod volume) ≤ 56 := by
    dsimp only [maj]
    have hi1 : ∫ p : E3 × E3, (‖p.1‖ ^ 4 * g p.1) * g p.2 ∂(volume.prod volume) =
        (∫ v, ‖v‖ ^ 4 * g v) * ∫ w, g w :=
      integral_prod_mul (fun v ↦ ‖v‖ ^ 4 * g v) g
    have hi2 : ∫ p : E3 × E3, g p.1 * (‖p.2‖ ^ 4 * g p.2) ∂(volume.prod volume) =
        (∫ v, g v) * ∫ w, ‖w‖ ^ 4 * g w :=
      integral_prod_mul g (fun w ↦ ‖w‖ ^ 4 * g w)
    rw [integral_add (hint_v4f.mul_prod hint_f) (hint_f.mul_prod hint_v4f), hi1, hi2, h_int_f]
    linarith
  have hdiss_pt_le : ∀ p : E3 × E3,
      lfdDissipationIntegrand 0 (1 / 1000000) g p ≤ (1 / 50000 : ℝ) * maj p := by
    intro p
    rw [lfdDissipationIntegrand_eq_crossTerm le_rfl, Real.rpow_zero, mul_one]
    have h1_le1 : ∀ v : E3, 1 - (1 / 1000000 : ℝ) * g v ≤ 1 := fun v ↦ by linarith [hf_pos v]
    have hadiff : ∀ k : Fin 3, |a k - a (k + 1)| ≤ 1 / 40000 := fun k ↦ by
      fin_cases k <;> norm_num [a]
    have hq_pt : ∀ k : Fin 3,
        lfdCrossTerm (1 / 1000000) g k (k + 1) p.1 p.2 ^ 2 ≤
          (1 / 1000000 : ℝ) * (‖p.1‖ + ‖p.2‖) ^ 2 * ‖p.1 - p.2‖ ^ 2 := by
      intro k
      rw [lfdCrossTerm_def, hgrad_f p.1 k, hgrad_f p.1 (k + 1), hgrad_f p.2 k, hgrad_f p.2 (k + 1)]
      let rem : Fin 3 → ℝ := fun m ↦
        (1 / 1000000 : ℝ) * (-a m * p.1 m * g p.1 / (1 - (1 / 1000000 : ℝ) * g p.1) +
          a m * p.2 m * g p.2 / (1 - (1 / 1000000 : ℝ) * g p.2))
      have hcoord_split : ∀ (m : Fin 3),
          -(a m * p.1 m) * g p.1 / (g p.1 * (1 - (1 / 1000000 : ℝ) * g p.1)) -
            -(a m * p.2 m) * g p.2 / (g p.2 * (1 - (1 / 1000000 : ℝ) * g p.2)) =
          -a m * (p.1 m - p.2 m) + rem m := by
        intro m
        have hfv1 := (hf_pos p.1).ne'
        have hfv2 := (hf_pos p.2).ne'
        have hk1 := hkap p.1
        have hk2 := hkap p.2
        have h1v1 : 1 - (1 / 1000000 : ℝ) * g p.1 ≠ 0 := by linarith
        have h1v2 : 1 - (1 / 1000000 : ℝ) * g p.2 ≠ 0 := by linarith
        have h1v1' : (1000000 : ℝ) - g p.1 ≠ 0 := by linarith
        have h1v2' : (1000000 : ℝ) - g p.2 ≠ 0 := by linarith
        dsimp only [rem]; field_simp [hfv1, hfv2, h1v1, h1v2, h1v1', h1v2']; ring
      have hrem_abs : ∀ m : Fin 3, |rem m| ≤ (1 / 100000 : ℝ) * (‖p.1‖ + ‖p.2‖) := by
        intro m
        have ha0 := (ha_pos m).le
        have hab2 := ha_le2 m
        have hk1 := hkap p.1
        have hk2 := hkap p.2
        have hpos1 : 0 < 1 - (1 / 1000000 : ℝ) * g p.1 := by linarith
        have hpos2 : 0 < 1 - (1 / 1000000 : ℝ) * g p.2 := by linarith
        have hpm1 : |p.1 m| ≤ ‖p.1‖ + ‖p.2‖ := by
          have := PiLp.norm_apply_le p.1 m; rw [← Real.norm_eq_abs]; linarith [norm_nonneg p.2]
        have hpm2 : |p.2 m| ≤ ‖p.1‖ + ‖p.2‖ := by
          have := PiLp.norm_apply_le p.2 m; rw [← Real.norm_eq_abs]; linarith [norm_nonneg p.1]
        have ht1 : |-a m * p.1 m * g p.1 / (1 - (1 / 1000000 : ℝ) * g p.1)| ≤
            4 * (‖p.1‖ + ‖p.2‖) := by
          rw [abs_div, abs_mul, abs_mul, abs_neg, abs_of_nonneg ha0,
            abs_of_pos (hf_pos p.1), abs_of_pos hpos1, div_le_iff₀ hpos1]
          calc a m * |p.1 m| * g p.1 ≤ 2 * (‖p.1‖ + ‖p.2‖) * 1 := by
                have hf1 := hf_le1 p.1; have hf0 := (hf_pos p.1).le; gcongr
            _ = (‖p.1‖ + ‖p.2‖) * 2 := by ring
            _ ≤ (‖p.1‖ + ‖p.2‖) * (4 * (1 - (1 / 1000000 : ℝ) * g p.1)) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = 4 * (‖p.1‖ + ‖p.2‖) * (1 - (1 / 1000000 : ℝ) * g p.1) := by ring
        have ht2 : |a m * p.2 m * g p.2 / (1 - (1 / 1000000 : ℝ) * g p.2)| ≤
            4 * (‖p.1‖ + ‖p.2‖) := by
          rw [abs_div, abs_mul, abs_mul, abs_of_nonneg ha0,
            abs_of_pos (hf_pos p.2), abs_of_pos hpos2, div_le_iff₀ hpos2]
          calc a m * |p.2 m| * g p.2 ≤ 2 * (‖p.1‖ + ‖p.2‖) * 1 := by
                have hf1 := hf_le1 p.2; have hf0 := (hf_pos p.2).le; gcongr
            _ = (‖p.1‖ + ‖p.2‖) * 2 := by ring
            _ ≤ (‖p.1‖ + ‖p.2‖) * (4 * (1 - (1 / 1000000 : ℝ) * g p.2)) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = 4 * (‖p.1‖ + ‖p.2‖) * (1 - (1 / 1000000 : ℝ) * g p.2) := by ring
        dsimp only [rem]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 1000000)]
        have htri := (abs_add_le _ _).trans (add_le_add ht1 ht2)
        calc (1 / 1000000 : ℝ) *
              |-a m * p.1 m * g p.1 / (1 - (1 / 1000000 : ℝ) * g p.1) +
                a m * p.2 m * g p.2 / (1 - (1 / 1000000 : ℝ) * g p.2)|
            ≤ (1 / 1000000 : ℝ) * (4 * (‖p.1‖ + ‖p.2‖) + 4 * (‖p.1‖ + ‖p.2‖)) :=
              mul_le_mul_of_nonneg_left htri (by norm_num)
          _ ≤ (1 / 100000 : ℝ) * (‖p.1‖ + ‖p.2‖) := by
              linarith [norm_nonneg p.1, norm_nonneg p.2]
      have hvm1 : |p.1 k - p.2 k| ≤ ‖p.1 - p.2‖ := by
        rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (p.1 - p.2) k
      have hvm2 : |p.1 (k + 1) - p.2 (k + 1)| ≤ ‖p.1 - p.2‖ := by
        rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (p.1 - p.2) (k + 1)
      have htri_n : ‖p.1 - p.2‖ ≤ ‖p.1‖ + ‖p.2‖ := norm_sub_le p.1 p.2
      rw [hcoord_split (k + 1), hcoord_split k]
      have halg : (p.1 k - p.2 k) * (-a (k + 1) * (p.1 (k + 1) - p.2 (k + 1)) + rem (k + 1)) -
          (p.1 (k + 1) - p.2 (k + 1)) * (-a k * (p.1 k - p.2 k) + rem k) =
          (a k - a (k + 1)) * (p.1 k - p.2 k) * (p.1 (k + 1) - p.2 (k + 1)) +
          ((p.1 k - p.2 k) * rem (k + 1) - (p.1 (k + 1) - p.2 (k + 1)) * rem k) := by ring
      rw [halg]
      have h1_term : |(a k - a (k + 1)) * (p.1 k - p.2 k) * (p.1 (k + 1) - p.2 (k + 1))| ≤
          (1 / 40000 : ℝ) * (‖p.1‖ + ‖p.2‖) * ‖p.1 - p.2‖ := by
        rw [abs_mul, abs_mul]
        calc |a k - a (k + 1)| * |p.1 k - p.2 k| * |p.1 (k + 1) - p.2 (k + 1)|
            ≤ (1 / 40000 : ℝ) * ‖p.1 - p.2‖ * ‖p.1 - p.2‖ := by gcongr; exact hadiff k
          _ ≤ (1 / 40000 : ℝ) * (‖p.1‖ + ‖p.2‖) * ‖p.1 - p.2‖ := by gcongr
      have h2_term : |(p.1 k - p.2 k) * rem (k + 1) - (p.1 (k + 1) - p.2 (k + 1)) * rem k| ≤
          (1 / 50000 : ℝ) * (‖p.1‖ + ‖p.2‖) * ‖p.1 - p.2‖ := by
        have ht_a : |(p.1 k - p.2 k) * rem (k + 1)| ≤
            ‖p.1 - p.2‖ * ((1 / 100000 : ℝ) * (‖p.1‖ + ‖p.2‖)) := by
          rw [abs_mul]
          exact mul_le_mul hvm1 (hrem_abs (k + 1)) (abs_nonneg _) (norm_nonneg _)
        have ht_b : |(p.1 (k + 1) - p.2 (k + 1)) * rem k| ≤
            ‖p.1 - p.2‖ * ((1 / 100000 : ℝ) * (‖p.1‖ + ‖p.2‖)) := by
          rw [abs_mul]
          exact mul_le_mul hvm2 (hrem_abs k) (abs_nonneg _) (norm_nonneg _)
        calc |(p.1 k - p.2 k) * rem (k + 1) - (p.1 (k + 1) - p.2 (k + 1)) * rem k|
            ≤ |(p.1 k - p.2 k) * rem (k + 1)| + |(p.1 (k + 1) - p.2 (k + 1)) * rem k| :=
              abs_sub _ _
          _ ≤ ‖p.1 - p.2‖ * ((1 / 100000 : ℝ) * (‖p.1‖ + ‖p.2‖)) +
                ‖p.1 - p.2‖ * ((1 / 100000 : ℝ) * (‖p.1‖ + ‖p.2‖)) := add_le_add ht_a ht_b
          _ = (1 / 50000 : ℝ) * (‖p.1‖ + ‖p.2‖) * ‖p.1 - p.2‖ := by ring
      have habs : |(a k - a (k + 1)) * (p.1 k - p.2 k) * (p.1 (k + 1) - p.2 (k + 1)) +
          ((p.1 k - p.2 k) * rem (k + 1) - (p.1 (k + 1) - p.2 (k + 1)) * rem k)| ≤
          (1 / 1000 : ℝ) * (‖p.1‖ + ‖p.2‖) * ‖p.1 - p.2‖ := by
        calc |(a k - a (k + 1)) * (p.1 k - p.2 k) * (p.1 (k + 1) - p.2 (k + 1)) +
              ((p.1 k - p.2 k) * rem (k + 1) - (p.1 (k + 1) - p.2 (k + 1)) * rem k)|
            ≤ |(a k - a (k + 1)) * (p.1 k - p.2 k) * (p.1 (k + 1) - p.2 (k + 1))| +
              |(p.1 k - p.2 k) * rem (k + 1) - (p.1 (k + 1) - p.2 (k + 1)) * rem k| :=
              abs_add_le _ _
          _ ≤ (1 / 40000 : ℝ) * (‖p.1‖ + ‖p.2‖) * ‖p.1 - p.2‖ +
              (1 / 50000 : ℝ) * (‖p.1‖ + ‖p.2‖) * ‖p.1 - p.2‖ := add_le_add h1_term h2_term
          _ ≤ (1 / 1000 : ℝ) * (‖p.1‖ + ‖p.2‖) * ‖p.1 - p.2‖ := by
              linarith [mul_nonneg (add_nonneg (norm_nonneg p.1) (norm_nonneg p.2))
                (norm_nonneg (p.1 - p.2))]
      rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans ?_
      have hsq_nn : 0 ≤ (‖p.1‖ + ‖p.2‖) ^ 2 * ‖p.1 - p.2‖ ^ 2 := by positivity
      linarith [show ((1 / 1000 : ℝ) * (‖p.1‖ + ‖p.2‖) * ‖p.1 - p.2‖) ^ 2 =
        (1 / 1000000 : ℝ) * ((‖p.1‖ + ‖p.2‖) ^ 2 * ‖p.1 - p.2‖ ^ 2) by ring]
    have hprod_nn : 0 ≤ g p.1 * g p.2 := mul_nonneg (hf_pos p.1).le (hf_pos p.2).le
    have hsum_le : ∑ k : Fin 3, lfdCrossTerm (1 / 1000000) g k (k + 1) p.1 p.2 ^ 2 ≤
        (3 / 1000000 : ℝ) * (‖p.1‖ + ‖p.2‖) ^ 2 * ‖p.1 - p.2‖ ^ 2 := by
      simp only [Fin.sum_univ_three]; linarith [hq_pt 0, hq_pt 1, hq_pt 2]
    have hgeom : (‖p.1‖ + ‖p.2‖) ^ 2 * ‖p.1 - p.2‖ ^ 2 ≤ 8 * (‖p.1‖ ^ 4 + ‖p.2‖ ^ 4) := by
      have h1 : (‖p.1‖ + ‖p.2‖) ^ 2 ≤ 2 * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
        nlinarith [sq_nonneg (‖p.1‖ - ‖p.2‖)]
      have h2 : ‖p.1 - p.2‖ ^ 2 ≤ 2 * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
        have htri := norm_sub_le p.1 p.2
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        linarith
      have h3 : (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ^ 2 ≤ 2 * (‖p.1‖ ^ 4 + ‖p.2‖ ^ 4) := by
        nlinarith [sq_nonneg (‖p.1‖ ^ 2 - ‖p.2‖ ^ 2)]
      nlinarith [sq_nonneg (‖p.1‖ + ‖p.2‖), sq_nonneg ‖p.1 - p.2‖]
    have hkap1_nn : 0 ≤ 1 - (1 / 1000000 : ℝ) * g p.1 := by linarith [hkap p.1]
    have hkap2_nn : 0 ≤ 1 - (1 / 1000000 : ℝ) * g p.2 := by linarith [hkap p.2]
    have hpre_le : (1 / 2 : ℝ) * g p.1 * (1 - (1 / 1000000 : ℝ) * g p.1) * g p.2 *
          (1 - (1 / 1000000 : ℝ) * g p.2) ≤ (1 / 2 : ℝ) * g p.1 * 1 * g p.2 * 1 := by
      have hk1' := h1_le1 p.1
      have hk2' := h1_le1 p.2
      have hg1 := (hf_pos p.1).le
      have hg2 := (hf_pos p.2).le
      have h1 : (1 - (1 / 1000000 : ℝ) * g p.1) * (1 - (1 / 1000000 : ℝ) * g p.2) ≤ 1 * 1 :=
        mul_le_mul hk1' hk2' hkap2_nn zero_le_one
      calc (1 / 2 : ℝ) * g p.1 * (1 - (1 / 1000000 : ℝ) * g p.1) * g p.2 *
            (1 - (1 / 1000000 : ℝ) * g p.2)
          = ((1 / 2 : ℝ) * g p.1 * g p.2) *
              ((1 - (1 / 1000000 : ℝ) * g p.1) * (1 - (1 / 1000000 : ℝ) * g p.2)) := by ring
        _ ≤ ((1 / 2 : ℝ) * g p.1 * g p.2) * (1 * 1) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (1 / 2 : ℝ) * g p.1 * 1 * g p.2 * 1 := by ring
    have hpre_nn : 0 ≤ (1 / 2 : ℝ) * g p.1 * 1 * g p.2 * 1 := by
      have hg1 := (hf_pos p.1).le
      have hg2 := (hf_pos p.2).le
      positivity
    have hmaj_eq : (1 / 50000 : ℝ) * maj p =
        (20 / 1000000 : ℝ) * (g p.1 * g p.2 * (‖p.1‖ ^ 4 + ‖p.2‖ ^ 4)) := by
      dsimp only [maj]; ring
    have hnn_term : 0 ≤ g p.1 * g p.2 * (‖p.1‖ ^ 4 + ‖p.2‖ ^ 4) := by
      have hg1 := (hf_pos p.1).le
      have hg2 := (hf_pos p.2).le
      positivity
    calc (1 / 2 : ℝ) * g p.1 * (1 - (1 / 1000000 : ℝ) * g p.1) * g p.2 *
          (1 - (1 / 1000000 : ℝ) * g p.2) *
          ∑ k : Fin 3, lfdCrossTerm (1 / 1000000) g k (k + 1) p.1 p.2 ^ 2
        ≤ (1 / 2 : ℝ) * g p.1 * 1 * g p.2 * 1 *
            ((3 / 1000000 : ℝ) * (‖p.1‖ + ‖p.2‖) ^ 2 * ‖p.1 - p.2‖ ^ 2) :=
          mul_le_mul hpre_le (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hpre_nn
      _ ≤ (1 / 2 : ℝ) * g p.1 * 1 * g p.2 * 1 *
            ((3 / 1000000 : ℝ) * (8 * (‖p.1‖ ^ 4 + ‖p.2‖ ^ 4))) := by
          refine mul_le_mul_of_nonneg_left ?_ hpre_nn
          calc (3 / 1000000 : ℝ) * (‖p.1‖ + ‖p.2‖) ^ 2 * ‖p.1 - p.2‖ ^ 2
              = (3 / 1000000 : ℝ) * ((‖p.1‖ + ‖p.2‖) ^ 2 * ‖p.1 - p.2‖ ^ 2) := by ring
            _ ≤ (3 / 1000000 : ℝ) * (8 * (‖p.1‖ ^ 4 + ‖p.2‖ ^ 4)) :=
              mul_le_mul_of_nonneg_left hgeom (by norm_num)
      _ = (12 / 1000000 : ℝ) * (g p.1 * g p.2 * (‖p.1‖ ^ 4 + ‖p.2‖ ^ 4)) := by ring
      _ ≤ (20 / 1000000 : ℝ) * (g p.1 * g p.2 * (‖p.1‖ ^ 4 + ‖p.2‖ ^ 4)) := by linarith
      _ = (1 / 50000 : ℝ) * maj p := hmaj_eq.symm
  have hdiss_cont : Continuous (lfdDissipationIntegrand 0 (1 / 1000000) g) := by
    rw [show lfdDissipationIntegrand 0 (1 / 1000000) g = fun p ↦
        (1 / 2 : ℝ) * g p.1 * (1 - (1 / 1000000 : ℝ) * g p.1) * g p.2 *
          (1 - (1 / 1000000 : ℝ) * g p.2) *
          ∑ k : Fin 3, lfdCrossTerm (1 / 1000000) g k (k + 1) p.1 p.2 ^ 2 by
      funext p; rw [lfdDissipationIntegrand_eq_crossTerm le_rfl, Real.rpow_zero, mul_one]]
    refine (((((continuous_const.mul (hf_cont.comp continuous_fst)).mul
      (continuous_const.sub (continuous_const.mul (hf_cont.comp continuous_fst)))).mul
      (hf_cont.comp continuous_snd)).mul
      (continuous_const.sub (continuous_const.mul (hf_cont.comp continuous_snd)))).mul ?_)
    have hterm_cont : ∀ k : Fin 3, Continuous fun p : E3 × E3 ↦
        lfdCrossTerm (1 / 1000000) g k (k + 1) p.1 p.2 ^ 2 := by
      intro k
      simp_rw [lfdCrossTerm_def]
      have hgk : ∀ m : Fin 3, Continuous (fun v : E3 ↦ ∇ g v m) := fun m ↦ by
        have heq : (fun v : E3 ↦ (∇ g v).ofLp m) = fun v : E3 ↦ -(a m * v m) * g v :=
          funext fun v ↦ hgrad_f v m
        rw [heq]
        exact ((continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) m).continuous).neg).mul hf_cont
      have hck : ∀ m : Fin 3, Continuous (fun v : E3 ↦ v m) := fun m ↦
        (EuclideanSpace.proj (𝕜 := ℝ) m).continuous
      have hne1 : ∀ p : E3 × E3, 1 - (1 / 1000000 : ℝ) * g p.1 ≠ 0 := fun p ↦ by linarith [hkap p.1]
      have hne2 : ∀ p : E3 × E3, 1 - (1 / 1000000 : ℝ) * g p.2 ≠ 0 := fun p ↦ by linarith [hkap p.2]
      exact (((((hck k).comp continuous_fst).sub ((hck k).comp continuous_snd)).mul
        ((((hgk (k + 1)).comp continuous_fst).div
          ((hf_cont.comp continuous_fst).mul
            (continuous_const.sub (continuous_const.mul (hf_cont.comp continuous_fst))))
          (fun p ↦ mul_ne_zero (hf_pos p.1).ne' (hne1 p))).sub
        (((hgk (k + 1)).comp continuous_snd).div
          ((hf_cont.comp continuous_snd).mul
            (continuous_const.sub (continuous_const.mul (hf_cont.comp continuous_snd))))
          (fun p ↦ mul_ne_zero (hf_pos p.2).ne' (hne2 p))))).sub
        ((((hck (k + 1)).comp continuous_fst).sub ((hck (k + 1)).comp continuous_snd)).mul
        ((((hgk k).comp continuous_fst).div
          ((hf_cont.comp continuous_fst).mul
            (continuous_const.sub (continuous_const.mul (hf_cont.comp continuous_fst))))
          (fun p ↦ mul_ne_zero (hf_pos p.1).ne' (hne1 p))).sub
        (((hgk k).comp continuous_snd).div
          ((hf_cont.comp continuous_snd).mul
            (continuous_const.sub (continuous_const.mul (hf_cont.comp continuous_snd))))
          (fun p ↦ mul_ne_zero (hf_pos p.2).ne' (hne2 p)))))).pow 2
    rw [show (fun p : E3 × E3 ↦ ∑ k : Fin 3,
          lfdCrossTerm (1 / 1000000) g k (k + 1) p.1 p.2 ^ 2) =
        fun p ↦ lfdCrossTerm (1 / 1000000) g 0 (0 + 1) p.1 p.2 ^ 2 +
          lfdCrossTerm (1 / 1000000) g 1 (1 + 1) p.1 p.2 ^ 2 +
          lfdCrossTerm (1 / 1000000) g 2 (2 + 1) p.1 p.2 ^ 2 by
      funext p; rw [Fin.sum_univ_three]]
    exact ((hterm_cont 0).add (hterm_cont 1)).add (hterm_cont 2)
  have hdiss_int : Integrable (lfdDissipationIntegrand 0 (1 / 1000000) g) (volume.prod volume) := by
    refine (hmaj_int.const_mul (1 / 50000 : ℝ)).mono' hdiss_cont.aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (lfdDissipationIntegrand_nonneg (fun v ↦ (hf_pos v).le)
      (fun v ↦ le_trans (by norm_num) (hkap v)) p)]
    exact hdiss_pt_le p
  have hdiss_le : lfdDissipation 0 (1 / 1000000) g ≤ 56 / 50000 := by
    rw [lfdDissipation_def]
    refine (integral_mono hdiss_int (hmaj_int.const_mul (1 / 50000 : ℝ)) hdiss_pt_le).trans ?_
    rw [integral_const_mul]; linarith
  have hdiss_pos : 0 < lfdDissipation 0 (1 / 1000000) g := by
    rw [lfdDissipation_def]
    let p₀ : E3 × E3 := (EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 1 (1 : ℝ))
    have hne0 : lfdDissipationIntegrand 0 (1 / 1000000) g p₀ ≠ 0 := by
      rw [lfdDissipationIntegrand_eq_crossTerm le_rfl, Real.rpow_zero, mul_one]
      have hpos1 : 0 < 1 - (1 / 1000000 : ℝ) * g p₀.1 :=
        (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hkap p₀.1)
      have hpos2 : 0 < 1 - (1 / 1000000 : ℝ) * g p₀.2 :=
        (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hkap p₀.2)
      have h1v1 : 1 - (1 / 1000000 : ℝ) * g p₀.1 ≠ 0 := hpos1.ne'
      have h1v2 : 1 - (1 / 1000000 : ℝ) * g p₀.2 ≠ 0 := hpos2.ne'
      have hpref : (1 / 2 : ℝ) * g p₀.1 * (1 - (1 / 1000000 : ℝ) * g p₀.1) * g p₀.2 *
          (1 - (1 / 1000000 : ℝ) * g p₀.2) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hf_pos p₀.1).ne') h1v1)
          (hf_pos p₀.2).ne') h1v2
      have hq0 : lfdCrossTerm (1 / 1000000) g 0 (0 + 1) p₀.1 p₀.2 ≠ 0 := by
        rw [lfdCrossTerm_def, hgrad_f p₀.1 0, hgrad_f p₀.1 (0 + 1),
          hgrad_f p₀.2 0, hgrad_f p₀.2 (0 + 1)]
        have hp10 : p₀.1 0 = 1 := by simp [p₀]
        have hp11 : p₀.1 (0 + 1) = 0 := by simp [p₀]
        have hp20 : p₀.2 0 = 0 := by simp [p₀]
        have hp21 : p₀.2 (0 + 1) = 1 := by simp [p₀]
        rw [hp10, hp11, hp20, hp21]
        have hfv1 := (hf_pos p₀.1).ne'
        have hfv2 := (hf_pos p₀.2).ne'
        have hrew : (1 - 0) * (-(a (0 + 1) * 0) * g p₀.1 /
              (g p₀.1 * (1 - (1 / 1000000 : ℝ) * g p₀.1)) -
              -(a (0 + 1) * 1) * g p₀.2 / (g p₀.2 * (1 - (1 / 1000000 : ℝ) * g p₀.2))) -
            (0 - 1) * (-(a 0 * 1) * g p₀.1 / (g p₀.1 * (1 - (1 / 1000000 : ℝ) * g p₀.1)) -
              -(a 0 * 0) * g p₀.2 / (g p₀.2 * (1 - (1 / 1000000 : ℝ) * g p₀.2))) =
            a 1 / (1 - (1 / 1000000 : ℝ) * g p₀.2) - a 0 / (1 - (1 / 1000000 : ℝ) * g p₀.1) := by
          have : (0 : Fin 3) + 1 = 1 := rfl
          rw [this]; field_simp [hfv1, hfv2, h1v1, h1v2]; ring
        rw [hrew, sub_ne_zero]
        have ha1 : a 1 = 1000000 / 999999 := rfl
        have ha0 : a 0 = 1000000 / 1000001 := rfl
        have hgt : (1000000 / 999999 : ℝ) < a 1 / (1 - (1 / 1000000 : ℝ) * g p₀.2) := by
          rw [lt_div_iff₀ hpos2, ha1]
          have hsub_lt : 1 - (1 / 1000000 : ℝ) * g p₀.2 < 1 :=
            sub_lt_self 1 (mul_pos (by norm_num) (hf_pos p₀.2))
          calc (1000000 / 999999 : ℝ) * (1 - (1 / 1000000 : ℝ) * g p₀.2)
              < (1000000 / 999999 : ℝ) * 1 :=
                mul_lt_mul_of_pos_left hsub_lt (by norm_num)
            _ = 1000000 / 999999 := mul_one _
        have hlt : a 0 / (1 - (1 / 1000000 : ℝ) * g p₀.1) ≤ 1000000000000 / 999999999999 := by
          rw [div_le_iff₀ hpos1, ha0]
          have hsub_ge : 1 - (1 / 1000000 : ℝ) * 1 ≤ 1 - (1 / 1000000 : ℝ) * g p₀.1 :=
            sub_le_sub_left (mul_le_mul_of_nonneg_left (hf_le1 p₀.1) (by norm_num)) 1
          calc (1000000 / 1000001 : ℝ)
              ≤ (1000000000000 / 999999999999 : ℝ) * (1 - (1 / 1000000 : ℝ) * 1) := by norm_num
            _ ≤ (1000000000000 / 999999999999 : ℝ) * (1 - (1 / 1000000 : ℝ) * g p₀.1) :=
                mul_le_mul_of_nonneg_left hsub_ge (by norm_num)
        exact ne_of_gt ((hlt.trans_lt (by norm_num)).trans hgt)
      have hsum_pos : 0 < ∑ k : Fin 3, lfdCrossTerm (1 / 1000000) g k (k + 1) p₀.1 p₀.2 ^ 2 := by
        rw [Fin.sum_univ_three]
        exact add_pos_of_pos_of_nonneg
          (add_pos_of_pos_of_nonneg (sq_pos_iff.mpr hq0) (sq_nonneg _)) (sq_nonneg _)
      exact mul_ne_zero hpref hsum_pos.ne'
    exact integral_pos_of_integrable_nonneg_ne_zero hdiss_cont hdiss_int
      (lfdDissipationIntegrand_nonneg (fun v ↦ (hf_pos v).le)
        (fun v ↦ le_trans (by norm_num) (hkap v))) hne0
  exact ⟨hdiss_int, hdiss_le, hdiss_pos⟩

/-- **Non-vacuity check** for Proposition 2 (`lfdFisherFunctional_le_lfdDissipation`): for `γ = 0`,
`ε = 1 / 1000000`, `κ₀ = 1 / 2`, and `f = anisoGaussian ![1000000 / 1000001, 1000000 / 999999, 1]`,
every hypothesis of Proposition 2 holds and `0 < lfdDissipation 0 (1 / 1000000) f`. -/
theorem lfd_anisoGaussian_nonvacuity :
    let a : Fin 3 → ℝ := ![1000000 / 1000001, 1000000 / 999999, 1]
    IsNormalizedDensity (anisoGaussian a) ∧ (∀ v, 0 < anisoGaussian a v) ∧
      ContDiff ℝ 1 (anisoGaussian a) ∧
      (∀ v, (1 / 2 : ℝ) ≤ 1 - (1 / 1000000 : ℝ) * anisoGaussian a v) ∧
      Integrable (fun v ↦ ‖v‖ ^ 4 * anisoGaussian a v) volume ∧
      MemLp (anisoGaussian a) 2 volume ∧
      MemLp (fun v ↦ ‖v‖ ^ 2 * anisoGaussian a v) 2 volume ∧
      Integrable (fun v ↦ ‖∇ (anisoGaussian a) v‖) volume ∧
      Integrable (fun v ↦ ‖v‖ ^ 3 * ‖∇ (anisoGaussian a) v‖) volume ∧
      Integrable
        (fun v ↦ ‖(anisoGaussian a v * (1 - (1 / 1000000 : ℝ) * anisoGaussian a v))⁻¹ •
            ∇ (anisoGaussian a) v -
          lfdLogIntegral (1 / 1000000) (anisoGaussian a) • v‖ ^ 2 * anisoGaussian a v) volume ∧
      Integrable (lfdDissipationIntegrand 0 (1 / 1000000) (anisoGaussian a))
        (volume.prod volume) ∧
      (∫ v, ‖v‖ ^ 4 * anisoGaussian a v) *
          (1 + 2 * √Real.pi * (eLpNorm (anisoGaussian a) 2 volume).toReal) *
          (1 / 2 : ℝ)⁻¹ * lfdDissipation 0 (1 / 1000000) (anisoGaussian a) ≤ 27 / 32 ∧
      0 < lfdDissipation 0 (1 / 1000000) (anisoGaussian a) := by
  intro a
  have ha_pos : ∀ i : Fin 3, 0 < a i := fun i ↦ by fin_cases i <;> norm_num [a]
  have ha_le : ∀ i : Fin 3, a i ≤ 3 / 2 := fun i ↦ by fin_cases i <;> norm_num [a]
  have ha_le2 : ∀ i : Fin 3, a i ≤ 2 := fun i ↦ (ha_le i).trans (by norm_num)
  obtain ⟨h_int_f, h_int_v, h_int_v2f_eq, hf_pos, hf_cd, hint_v4f, hf_L2, hg_L2, hd, hv3d,
    h_u1, h_u2, hv4_le_gen, hlp2_le1, hf_le1, hgrad_f, h_u3, h_u4⟩ :=
    anisoGaussian_nonvacuity_general ha_pos ha_le
  generalize hfg : anisoGaussian a = g
  rw [hfg] at h_int_f h_int_v h_int_v2f_eq hf_pos hf_cd hint_v4f hf_L2 hg_L2 hd hv3d
  rw [hfg] at hv4_le_gen hlp2_le1 hf_le1 hgrad_f
  clear h_u1 h_u2 h_u3 h_u4 hfg
  have hf_cont : Continuous g := hf_cd.continuous
  have hind_int : Integrable ((Metric.closedBall (0 : E3) 1).indicator (fun _ ↦ (1 : ℝ))) volume :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  have hint_f : Integrable g volume := by
    refine (hind_int.add hint_v4f).mono' hf_cont.aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
    rw [Real.norm_of_nonneg (hf_pos v).le, Pi.add_apply]
    by_cases hv : v ∈ Metric.closedBall (0 : E3) 1
    · rw [Set.indicator_of_mem hv]
      have h1 := hf_le1 v
      have h4 : 0 ≤ ‖v‖ ^ 4 * g v := mul_nonneg (pow_nonneg (norm_nonneg v) 4) (hf_pos v).le
      linarith
    · rw [Set.indicator_of_notMem hv, zero_add]
      have hv1 : (1 : ℝ) ≤ ‖v‖ := le_of_not_ge (by simpa [Metric.mem_closedBall] using hv)
      have hv4 : (1 : ℝ) ≤ ‖v‖ ^ 4 := one_le_pow₀ hv1
      simpa [one_mul] using mul_le_mul_of_nonneg_right hv4 (hf_pos v).le
  have hint_v2f : Integrable (fun v ↦ ‖v‖ ^ 2 * g v) volume := by
    refine (hind_int.add hint_v4f).mono'
      ((continuous_norm.pow 2 |>.mul hf_cont).aestronglyMeasurable) (ae_of_all _ fun v ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hf_pos v).le), Pi.add_apply]
    by_cases hv : v ∈ Metric.closedBall (0 : E3) 1
    · rw [Set.indicator_of_mem hv]
      have hv1 : ‖v‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hv
      have h1 := hf_le1 v
      have h4 : 0 ≤ ‖v‖ ^ 4 * g v := mul_nonneg (pow_nonneg (norm_nonneg v) 4) (hf_pos v).le
      nlinarith [sq_nonneg ‖v‖, norm_nonneg v, (hf_pos v).le]
    · rw [Set.indicator_of_notMem hv, zero_add]
      have hv1 : (1 : ℝ) ≤ ‖v‖ := le_of_not_ge (by simpa [Metric.mem_closedBall] using hv)
      have hv23 : ‖v‖ ^ 2 ≤ ‖v‖ ^ 3 := by nlinarith [sq_nonneg ‖v‖]
      have hv34 : ‖v‖ ^ 3 ≤ ‖v‖ ^ 4 := by nlinarith [sq_nonneg ‖v‖, pow_nonneg (norm_nonneg v) 3]
      exact mul_le_mul_of_nonneg_right (hv23.trans hv34) (hf_pos v).le
  have h_int_v4f_le : ∫ v : E3, ‖v‖ ^ 4 * g v ≤ 28 := by
    refine hv4_le_gen.trans ?_; norm_num [a]
  have hkap : ∀ v : E3, (1 / 2 : ℝ) ≤ 1 - (1 / 1000000 : ℝ) * g v := fun v ↦ by
    linarith [hf_le1 v]
  have hgrad_norm : ∀ v : E3, ‖∇ g v‖ ≤ 2 * ‖v‖ * g v := fun v ↦ by
    have hn2 : ‖∇ g v‖ ^ 2 ≤ (2 * ‖v‖ * g v) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      rw [hgrad_f, hgrad_f, hgrad_f]
      have ha0 := (ha_pos 0).le; have ha1 := (ha_pos 1).le; have ha2 := (ha_pos 2).le
      have hb0 := ha_le2 0; have hb1 := ha_le2 1; have hb2 := ha_le2 2
      have ha0sq : a 0 ^ 2 ≤ 4 := by nlinarith
      have ha1sq : a 1 ^ 2 ≤ 4 := by nlinarith
      have ha2sq : a 2 ^ 2 ≤ 4 := by nlinarith
      have h0 : (-(a 0 * v 0) * g v) ^ 2 ≤ 4 * (v 0 ^ 2 * g v ^ 2) := by
        calc (-(a 0 * v 0) * g v) ^ 2 = a 0 ^ 2 * (v 0 ^ 2 * g v ^ 2) := by ring
          _ ≤ 4 * (v 0 ^ 2 * g v ^ 2) :=
              mul_le_mul_of_nonneg_right ha0sq (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      have h1 : (-(a 1 * v 1) * g v) ^ 2 ≤ 4 * (v 1 ^ 2 * g v ^ 2) := by
        calc (-(a 1 * v 1) * g v) ^ 2 = a 1 ^ 2 * (v 1 ^ 2 * g v ^ 2) := by ring
          _ ≤ 4 * (v 1 ^ 2 * g v ^ 2) :=
              mul_le_mul_of_nonneg_right ha1sq (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      have h2 : (-(a 2 * v 2) * g v) ^ 2 ≤ 4 * (v 2 ^ 2 * g v ^ 2) := by
        calc (-(a 2 * v 2) * g v) ^ 2 = a 2 ^ 2 * (v 2 ^ 2 * g v ^ 2) := by ring
          _ ≤ 4 * (v 2 ^ 2 * g v ^ 2) :=
              mul_le_mul_of_nonneg_right ha2sq (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      have hnorm : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      calc (-(a 0 * v 0) * g v) ^ 2 + (-(a 1 * v 1) * g v) ^ 2 + (-(a 2 * v 2) * g v) ^ 2
          ≤ 4 * (v 0 ^ 2 * g v ^ 2) + 4 * (v 1 ^ 2 * g v ^ 2) + 4 * (v 2 ^ 2 * g v ^ 2) := by
            linarith
        _ = (2 * ‖v‖ * g v) ^ 2 := by
            rw [show (2 * ‖v‖ * g v) ^ 2 = 4 * ‖v‖ ^ 2 * g v ^ 2 by ring, hnorm]; ring
    have hnn : 0 ≤ 2 * ‖v‖ * g v :=
      mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg v)) (hf_pos v).le
    nlinarith [norm_nonneg (∇ g v)]
  have hfisher : Integrable
      (fun v ↦ ‖(g v * (1 - (1 / 1000000 : ℝ) * g v))⁻¹ • ∇ g v -
        lfdLogIntegral (1 / 1000000) g • v‖ ^ 2 * g v) volume := by
    generalize lfdLogIntegral (1 / 1000000) g = K
    have hf_meas : AEStronglyMeasurable g volume := hf_cont.aestronglyMeasurable
    have hgrad_meas : AEStronglyMeasurable (∇ g) volume :=
      (TauCeti.measurable_gradient g).aestronglyMeasurable
    have hdenom_meas : AEStronglyMeasurable
        (fun v : E3 ↦ g v * (1 - (1 / 1000000 : ℝ) * g v)) volume :=
      hf_meas.mul (aestronglyMeasurable_const.sub (hf_meas.const_mul _))
    have haesm : AEStronglyMeasurable
        (fun v : E3 ↦ ‖(g v * (1 - (1 / 1000000 : ℝ) * g v))⁻¹ • ∇ g v - K • v‖ ^ 2 * g v)
        volume := by
      exact (((hdenom_meas.aemeasurable.inv.aestronglyMeasurable.smul hgrad_meas).sub
        (continuous_id.aestronglyMeasurable.const_smul K)).norm.pow 2).mul hf_meas
    refine ((hint_v2f.const_mul (32 + 2 * K ^ 2)).mono' haesm (ae_of_all _ fun v ↦ ?_))
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hf_pos v).le)]
    have hvec_norm : ‖(g v * (1 - (1 / 1000000 : ℝ) * g v))⁻¹ • ∇ g v - K • v‖ ≤
        4 * ‖v‖ + |K| * ‖v‖ := by
      have h1 : ‖(g v * (1 - (1 / 1000000 : ℝ) * g v))⁻¹ • ∇ g v‖ ≤ 4 * ‖v‖ := by
        have hk := hkap v
        have hfv : 0 < g v := hf_pos v
        rw [norm_smul, Real.norm_of_nonneg
          (inv_nonneg.mpr (mul_nonneg hfv.le (by linarith)))]
        have hinv : (g v * (1 - (1 / 1000000 : ℝ) * g v))⁻¹ ≤ 2 * (g v)⁻¹ := by
          rw [mul_inv, mul_comm]
          exact mul_le_mul_of_nonneg_right
            (by linarith [inv_anti₀ (by positivity : (0 : ℝ) < 1 / 2) hk])
            (inv_nonneg.mpr hfv.le)
        calc (g v * (1 - (1 / 1000000 : ℝ) * g v))⁻¹ * ‖∇ g v‖
            ≤ (2 * (g v)⁻¹) * (2 * ‖v‖ * g v) :=
              mul_le_mul hinv (hgrad_norm v) (norm_nonneg _) (by positivity)
          _ = 4 * ‖v‖ := by field_simp [hfv.ne']; ring
      have h2 : ‖K • v‖ = |K| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
      exact (norm_sub_le _ _).trans (add_le_add h1 h2.le)
    have hsq_le : ‖(g v * (1 - (1 / 1000000 : ℝ) * g v))⁻¹ • ∇ g v - K • v‖ ^ 2 ≤
        2 * (16 + K ^ 2) * ‖v‖ ^ 2 := by
      have hnn := norm_nonneg ((g v * (1 - (1 / 1000000 : ℝ) * g v))⁻¹ • ∇ g v - K • v)
      have h1 := pow_le_pow_left₀ hnn hvec_norm 2
      have h2 : (4 * ‖v‖ + |K| * ‖v‖) ^ 2 ≤ 2 * (16 + K ^ 2) * ‖v‖ ^ 2 := by
        have hnn_sub : 0 ≤ (4 * ‖v‖ - |K| * ‖v‖) ^ 2 := sq_nonneg _
        have hid : (4 * ‖v‖ + |K| * ‖v‖) ^ 2 + (4 * ‖v‖ - |K| * ‖v‖) ^ 2 =
            2 * (16 + K ^ 2) * ‖v‖ ^ 2 := by
          calc (4 * ‖v‖ + |K| * ‖v‖) ^ 2 + (4 * ‖v‖ - |K| * ‖v‖) ^ 2
              = 2 * (16 + |K| ^ 2) * ‖v‖ ^ 2 := by ring
            _ = 2 * (16 + K ^ 2) * ‖v‖ ^ 2 := by rw [sq_abs]
        linarith
      exact h1.trans h2
    have hmul := mul_le_mul_of_nonneg_right hsq_le (hf_pos v).le
    have h32 : 2 * (16 + K ^ 2) * ‖v‖ ^ 2 * g v = (32 + 2 * K ^ 2) * (‖v‖ ^ 2 * g v) := by ring
    exact hmul.trans_eq h32
  obtain ⟨hdiss_int, hdiss_le, hdiss_pos⟩ :=
    lfd_anisoGaussian_dissipation_bounds hf_pos hf_le1 hf_cont hint_f h_int_f hint_v4f
      h_int_v4f_le hkap hgrad_f
  refine ⟨⟨h_int_f, h_int_v, by rw [h_int_v2f_eq]; norm_num [a]⟩, hf_pos, hf_cd, hkap,
    hint_v4f, hf_L2, hg_L2, hd, hv3d, hfisher, hdiss_int, ?_, hdiss_pos⟩
  have h1_le : 1 + 2 * √Real.pi * (eLpNorm g 2 volume).toReal ≤ 5 := by
    have hpi_lt : Real.pi < 4 := by linarith [Real.pi_lt_d4]
    have hsq : √Real.pi ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by linarith)
    nlinarith [Real.sqrt_nonneg Real.pi, ENNReal.toReal_nonneg (a := eLpNorm g 2 volume)]
  have hdiss_nn := lfdDissipation_nonneg (γ := 0) (ε := 1 / 1000000)
    (fun v ↦ (hf_pos v).le) (fun v ↦ le_trans (by norm_num) (hkap v))
  have hv4_nn : 0 ≤ ∫ v, ‖v‖ ^ 4 * g v :=
    integral_nonneg fun v ↦ mul_nonneg (pow_nonneg (norm_nonneg v) 4) (hf_pos v).le
  have hinv2 : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
  rw [hinv2]
  calc (∫ v, ‖v‖ ^ 4 * g v) * (1 + 2 * √Real.pi * (eLpNorm g 2 volume).toReal) *
        2 * lfdDissipation 0 (1 / 1000000) g
      ≤ 28 * 5 * 2 * (56 / 50000) := by gcongr
    _ ≤ 27 / 32 := by norm_num

end LfdNonVacuity

end Papers.arxiv_2401_02877
