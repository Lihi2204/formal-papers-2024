module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anders Melander, Wojciech Laskowski,
   Spencer J. Sherwin, and Allan P. Engsig-Karup, "A p-Multigrid Accelerated Nodal Spectral
   Element Method for Free-Surface Incompressible Navier-Stokes Model of Nonlinear Water
   Waves", arXiv:2411.14977 (2024-11-22), https://arxiv.org/abs/2411.14977v1. Original paper
   copyright (c) 2024 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and derivations translated and formalized in Lean 4 (licensed under Apache-2.0);
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14977.SigmaTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Dynamic-Pressure $\sigma$-Momentum System, ALE Equivalence, and Section 2–3 Errata

Formalization of the dynamic-pressure $\sigma$-transformed momentum equations (`Subsection 2.2`,
`Eqs. 11b–c`, `Eq. 13b` / `\label{eq:sigmom1}`, lines 214–242), the Arbitrary Lagrangian–Eulerian
(ALE) formulation and its specialization to the $\sigma$-coordinate transformation
(`Subsection 2.3`, `Eqs. 17–25` / `\label{eq:ALEdt2}`–`\label{eq:ALEsig}`, lines 256–304), and the
compiling counterexample witnesses for Errata 1–3 (`Eq. 11c`, `Eq. 13b`, and `Eq. 32`) of Anders
Melander, Wojciech Laskowski, Spencer J. Sherwin, and Allan P. Engsig-Karup (`arXiv:2411.14977v1`,
2024-11-22).

## Main declarations (in `Papers.arxiv_2411_14977`)

- **Dynamic-Pressure $\sigma$-Momentum System (`Subsection 2.2`, `Eqs. 11b–c, 13b`)**:
  `IsSigmaMomentumDynamic`, `isMomentumINSE2D_iff_isSigmaMomentumDynamic`.
- **Arbitrary Lagrangian–Eulerian (ALE) Formulation (`Subsection 2.3`, `Eqs. 17–25`)**:
  `aleDomainVel`, `dtScalar_ale_forward_pullback`, `IsAleMomentumForward`,
  `isMomentumINSE2D_iff_isAleMomentumForward`, `dtScalar_ale_inverse_pullback`,
  `IsAleMomentumInverse`, `isMomentumINSE2D_iff_isAleMomentumInverse`, `IsAleSigmaMomentum`,
  `isSigmaMomentum_iff_aleSigma`.
- **Compiled-Source Discrepancy Counterexamples (`Eqs. 11c, 13b, 32`)**:
  `IsSigmaMomentumLiteralEq11c`, `erratum_eq11c_fails_on_hydrostatic_witness`,
  `IsSigmaMomentumLiteralEq13b`, `erratum_eq13b_fails_on_hydrostatic_witness`,
  `erratum_eq32_mixedStageLaplacian_mismatch`.
-/

@[expose] public section

namespace Papers.arxiv_2411_14977

/-! ### 1. Dynamic-Pressure $\sigma$-Momentum Formulation and Physical Equivalence -/

section SigmaMomentum

/-- Dynamic-pressure $\sigma$-transformed 2D incompressible Navier–Stokes momentum equations
(`sn-article.tex`, Subsection 2.2, repaired Eqs. 11b–c and 13b / `\label{eq:sigmom1}`) on
reference domain `Ω_ref t`:
- horizontal: $\partial_{t^*} u + u \partial_{x^*} u + w_\sigma \partial_\sigma u =
  -\frac{1}{\rho}(\partial_{x^*} p_D + \sigma_x \partial_\sigma p_D + \rho g_z \partial_{x^*}\eta) +
  \nu \nabla_\sigma^2 u$,
- vertical: $\partial_{t^*} w + u \partial_{x^*} w + w_\sigma \partial_\sigma w =
  -\frac{1}{\rho}(\sigma_z \partial_\sigma p_D) + \nu \nabla_\sigma^2 w$,
where hydrostatic vertical balance $-\rho^{-1}\partial_z p_S - g_z = 0$ has cancelled $-g_z$. -/
def IsSigmaMomentumDynamic (T : Set ℝ) (Ω_ref : ℝ → Set (EuclideanSpace ℝ (Fin 2)))
    (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ)
    (u_ref w_ref pD_ref : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρ g_z ν : ℝ) : Prop :=
  ρ ≠ 0 ∧ ∀ t ∈ T, ∀ ξ ∈ Ω_ref t,
    sigmaConvective h η u_ref w_ref u_ref t ξ =
      -(1 / ρ) * (sigmaGrad h η pD_ref t ξ 0 + ρ * g_z * deriv (η t) (ξ 0)) +
        ν * sigmaLaplacian h η u_ref t ξ ∧
    sigmaConvective h η u_ref w_ref w_ref t ξ =
      -(1 / ρ) * sigmaGrad h η pD_ref t ξ 1 +
        ν * sigmaLaplacian h η w_ref t ξ

lemma isSigmaMomentumDynamic_iff (T : Set ℝ) (Ω_ref : ℝ → Set (EuclideanSpace ℝ (Fin 2)))
    (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ)
    (u_ref w_ref pD_ref : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρ g_z ν : ℝ) :
    IsSigmaMomentumDynamic T Ω_ref h η u_ref w_ref pD_ref ρ g_z ν ↔
      ρ ≠ 0 ∧ ∀ t ∈ T, ∀ ξ ∈ Ω_ref t,
        sigmaConvective h η u_ref w_ref u_ref t ξ =
          -(1 / ρ) * (sigmaGrad h η pD_ref t ξ 0 + ρ * g_z * deriv (η t) (ξ 0)) +
            ν * sigmaLaplacian h η u_ref t ξ ∧
        sigmaConvective h η u_ref w_ref w_ref t ξ =
          -(1 / ρ) * sigmaGrad h η pD_ref t ξ 1 +
            ν * sigmaLaplacian h η w_ref t ξ :=
  Iff.rfl

/-- Exact equivalence between the physical Eulerian momentum equations `IsMomentumINSE2D`
(`Eq. 1b`) and the dynamic-pressure $\sigma$-transformed momentum equations
`IsSigmaMomentumDynamic` (`Eqs. 11b–c, 13b`) under `p = p_S + p_D` and `ξ = sigmaCoordMap h η t y`.
-/
theorem isMomentumINSE2D_iff_isSigmaMomentumDynamic
    {T : Set ℝ} {Ω : ℝ → Set (EuclideanSpace ℝ (Fin 2))}
    {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ}
    {u w p u_ref w_ref pD_ref : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {ρ g_z ν : ℝ}
    (hh : ∀ t ∈ T, ∀ y ∈ Ω t, ContDiffAt ℝ 2 h (y 0))
    (hη : ∀ t ∈ T, ∀ y ∈ Ω t, ContDiffAt ℝ 2 (η t) (y 0))
    (hη_t : ∀ t ∈ T, ∀ y ∈ Ω t, DifferentiableAt ℝ (fun τ ↦ η τ (y 0)) t)
    (hd : ∀ t ∈ T, ∀ y ∈ Ω t, waterDepth h η t (y 0) ≠ 0)
    (hu_uncurry : ∀ t ∈ T, ∀ y ∈ Ω t,
      DifferentiableAt ℝ (Function.uncurry u_ref) (t, sigmaCoordMap h η t y))
    (hw_uncurry : ∀ t ∈ T, ∀ y ∈ Ω t,
      DifferentiableAt ℝ (Function.uncurry w_ref) (t, sigmaCoordMap h η t y))
    (hu_c2 : ∀ t ∈ T, ∀ y ∈ Ω t, ContDiffAt ℝ 2 (u_ref t) (sigmaCoordMap h η t y))
    (hw_c2 : ∀ t ∈ T, ∀ y ∈ Ω t, ContDiffAt ℝ 2 (w_ref t) (sigmaCoordMap h η t y))
    (hpD_diff : ∀ t ∈ T, ∀ y ∈ Ω t,
      DifferentiableAt ℝ (pD_ref t) (sigmaCoordMap h η t y))
    (hu_t_eq : ∀ t ∈ T, ∀ y ∈ Ω t,
      ∀ᶠ τ in nhds t, u τ y = u_ref τ (sigmaCoordMap h η τ y))
    (hw_t_eq : ∀ t ∈ T, ∀ y ∈ Ω t,
      ∀ᶠ τ in nhds t, w τ y = w_ref τ (sigmaCoordMap h η τ y))
    (hu_x_eq : ∀ t ∈ T, ∀ y ∈ Ω t,
      u t =ᶠ[nhds y] fun z ↦ u_ref t (sigmaCoordMap h η t z))
    (hw_x_eq : ∀ t ∈ T, ∀ y ∈ Ω t,
      w t =ᶠ[nhds y] fun z ↦ w_ref t (sigmaCoordMap h η t z))
    (hp_eq : ∀ t ∈ T, ∀ y ∈ Ω t,
      p t =ᶠ[nhds y] fun z ↦
        hydrostaticPressure ρ g_z η t z + pD_ref t (sigmaCoordMap h η t z)) :
    IsMomentumINSE2D T Ω ρ g_z ν u w p ↔
      IsSigmaMomentumDynamic T (fun t ↦ sigmaCoordMap h η t '' Ω t)
        h η u_ref w_ref pD_ref ρ g_z ν := by
  have hpD_eq : ∀ t ∈ T, ∀ y ∈ Ω t,
      dynamicPressure p ρ g_z η t =ᶠ[nhds y] fun z ↦ pD_ref t (sigmaCoordMap h η t z) := by
    intro t ht y hy
    filter_upwards [hp_eq t ht y hy] with z hz
    simp only [dynamicPressure_apply, hz, add_sub_cancel_left]
  have hp_diff : ∀ t ∈ T, ∀ y ∈ Ω t, DifferentiableAt ℝ (p t) y := by
    intro t ht y hy
    have hη_d := (hη t ht y hy).differentiableAt (by norm_num)
    have hmap_d := (contDiffAt_sigmaCoordMap (hh t ht y hy) (hη t ht y hy)
      (hd t ht y hy)).differentiableAt (by norm_num)
    have hps_d : DifferentiableAt ℝ (hydrostaticPressure ρ g_z η t) y := by
      have h0 : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ η t (z 0)) y :=
        hη_d.comp y (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
      have h1 : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 1 : ℝ)) y :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt
      change DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ ρ * g_z * (η t (z 0) - z 1)) y
      exact (differentiableAt_const _).fun_mul (h0.fun_sub h1)
    have hsum_d := hps_d.fun_add ((hpD_diff t ht y hy).comp y hmap_d)
    exact hsum_d.congr_of_eventuallyEq (hp_eq t ht y hy)
  have hη_diff : ∀ t ∈ T, ∀ y ∈ Ω t, DifferentiableAt ℝ (η t) (y 0) :=
    fun t ht y hy ↦ (hη t ht y hy).differentiableAt (by norm_num)
  constructor
  · intro hmom
    have hρ : ρ ≠ 0 := hmom.1
    rw [isMomentumINSE2D_dynamicPressure_iff hρ hη_diff hp_diff] at hmom
    refine ⟨hρ, fun t ht ξ hξ ↦ ?_⟩
    rcases hξ with ⟨y, hy, rfl⟩
    have hh_d := (hh t ht y hy).differentiableAt (by norm_num)
    have hη_d := hη_diff t ht y hy
    have hd_y := hd t ht y hy
    have hu_pt : u t y = u_ref t (sigmaCoordMap h η t y) := (hu_t_eq t ht y hy).self_of_nhds
    have hw_pt : w t y = w_ref t (sigmaCoordMap h η t y) := (hw_t_eq t ht y hy).self_of_nhds
    have hconv_u := (physConvective_sigma_pullback (hu_uncurry t ht y hy) (hη_t t ht y hy)
      hh_d hη_d hd_y (hu_t_eq t ht y hy) (hu_x_eq t ht y hy) hu_pt hw_pt).1
    have hconv_w := (physConvective_sigma_pullback (hw_uncurry t ht y hy) (hη_t t ht y hy)
      hh_d hη_d hd_y (hw_t_eq t ht y hy) (hw_x_eq t ht y hy) hu_pt hw_pt).1
    have hlap_u := physLaplacian_sigma_pullback (hu_c2 t ht y hy) (hh t ht y hy)
      (hη t ht y hy) hd_y (hu_x_eq t ht y hy)
    have hlap_w := physLaplacian_sigma_pullback (hw_c2 t ht y hy) (hh t ht y hy)
      (hη t ht y hy) hd_y (hw_x_eq t ht y hy)
    have hdx_p := dxScalar_sigma_pullback (hpD_diff t ht y hy) hh_d hη_d hd_y (hpD_eq t ht y hy)
    have hdz_p := dzScalar_sigma_pullback (hpD_diff t ht y hy) hh_d hη_d hd_y (hpD_eq t ht y hy)
    obtain ⟨hm_u, hm_w⟩ := hmom t ht y hy
    constructor
    · rw [← hconv_u, hm_u, hdx_p, hlap_u, sigmaGrad_zero, sigmaCoordMap_apply_zero]
      field_simp [hρ]; ring
    · rw [← hconv_w, hm_w, hdz_p, hlap_w, sigmaGrad_one]
      field_simp [hρ]; ring
  · intro hsig
    rcases hsig with ⟨hρ, hsig_pt⟩
    rw [isMomentumINSE2D_dynamicPressure_iff hρ hη_diff hp_diff]
    intro t ht y hy
    have hh_d := (hh t ht y hy).differentiableAt (by norm_num)
    have hη_d := hη_diff t ht y hy
    have hd_y := hd t ht y hy
    have hu_pt : u t y = u_ref t (sigmaCoordMap h η t y) := (hu_t_eq t ht y hy).self_of_nhds
    have hw_pt : w t y = w_ref t (sigmaCoordMap h η t y) := (hw_t_eq t ht y hy).self_of_nhds
    have hconv_u := (physConvective_sigma_pullback (hu_uncurry t ht y hy) (hη_t t ht y hy)
      hh_d hη_d hd_y (hu_t_eq t ht y hy) (hu_x_eq t ht y hy) hu_pt hw_pt).1
    have hconv_w := (physConvective_sigma_pullback (hw_uncurry t ht y hy) (hη_t t ht y hy)
      hh_d hη_d hd_y (hw_t_eq t ht y hy) (hw_x_eq t ht y hy) hu_pt hw_pt).1
    have hlap_u := physLaplacian_sigma_pullback (hu_c2 t ht y hy) (hh t ht y hy)
      (hη t ht y hy) hd_y (hu_x_eq t ht y hy)
    have hlap_w := physLaplacian_sigma_pullback (hw_c2 t ht y hy) (hh t ht y hy)
      (hη t ht y hy) hd_y (hw_x_eq t ht y hy)
    have hdx_p := dxScalar_sigma_pullback (hpD_diff t ht y hy) hh_d hη_d hd_y (hpD_eq t ht y hy)
    have hdz_p := dzScalar_sigma_pullback (hpD_diff t ht y hy) hh_d hη_d hd_y (hpD_eq t ht y hy)
    obtain ⟨hs_u, hs_w⟩ := hsig_pt t ht (sigmaCoordMap h η t y) ⟨y, hy, rfl⟩
    constructor
    · have h1 : dtScalar u t y + physConvective u w u t y =
          -(1 / ρ) * (sigmaGrad h η pD_ref t (sigmaCoordMap h η t y) 0 +
            ρ * g_z * deriv (η t) (y 0)) +
          ν * physLaplacian u t y := by
        rw [hconv_u, hs_u, hlap_u]; rfl
      rw [sigmaGrad_zero, ← hdx_p] at h1
      have h2 : dtScalar u t y =
          -(1 / ρ) * (dxScalar (dynamicPressure p ρ g_z η) t y + ρ * g_z * deriv (η t) (y 0)) +
          ν * physLaplacian u t y - physConvective u w u t y := by linarith
      rw [h2]; field_simp [hρ]; ring
    · have h1 : dtScalar w t y + physConvective u w w t y =
          -(1 / ρ) * sigmaGrad h η pD_ref t (sigmaCoordMap h η t y) 1 +
          ν * physLaplacian w t y := by
        rw [hconv_w, hs_w, hlap_w]
      rw [sigmaGrad_one, ← hdz_p] at h1
      linarith

end SigmaMomentum

/-! ### 2. Arbitrary Lagrangian–Eulerian (ALE) Formulation and $\sigma$-Equivalence -/

section AleEquivalence

/-- ALE domain velocity $\mathbf{v}_f = \partial_{\hat{t}} f(\hat{t}, \hat{\mathbf{x}})$ for a
forward ALE mesh motion $\mathbf{x} = f(\hat{t}, \hat{\mathbf{x}})$ (`sn-article.tex`,
Subsection 2.3, line 265). -/
noncomputable def aleDomainVel (f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (t : ℝ) (x_hat : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  deriv (fun τ ↦ f τ x_hat) t

lemma aleDomainVel_def (f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (t : ℝ) (x_hat : EuclideanSpace ℝ (Fin 2)) :
    aleDomainVel f t x_hat = deriv (fun τ ↦ f τ x_hat) t := rfl

/-- Forward ALE time-derivative pullback law (`sn-article.tex`, Eq. 17):
for $u_{\mathrm{phys}}(t, f(\hat{t}, \hat{\mathbf{x}})) =
u_{\mathrm{ale}}(\hat{t}, \hat{\mathbf{x}})$,
$\partial_t u_{\mathrm{phys}} = \partial_{\hat{t}} u_{\mathrm{ale}} -
(\mathbf{v}_f \cdot \nabla_{\mathbf{x}}) u_{\mathrm{phys}}$. -/
theorem dtScalar_ale_forward_pullback
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {u_phys u_ale : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {t : ℝ} {x_hat : EuclideanSpace ℝ (Fin 2)}
    (hu_phys : DifferentiableAt ℝ (Function.uncurry u_phys) (t, f t x_hat))
    (hf_t : DifferentiableAt ℝ (fun τ ↦ f τ x_hat) t)
    (hu_eq : ∀ᶠ τ in nhds t, u_phys τ (f τ x_hat) = u_ale τ x_hat) :
    dtScalar u_phys t (f t x_hat) =
      dtScalar u_ale t x_hat -
        (aleDomainVel f t x_hat 0 * dxScalar u_phys t (f t x_hat) +
          aleDomainVel f t x_hat 1 * dzScalar u_phys t (f t x_hat)) := by
  have hcomp := hu_phys.hasFDerivAt.comp_hasDerivAt t
    (((hasDerivAt_id t).hasFDerivAt).prodMk hf_t.hasDerivAt).hasDerivAt
  have hdt_ale : dtScalar u_ale t x_hat =
      fderiv ℝ (Function.uncurry u_phys) (t, f t x_hat) (1, aleDomainVel f t x_hat) := by
    have hfun : Function.uncurry u_phys ∘ (fun τ ↦ (id τ, f τ x_hat)) =
        fun τ ↦ u_phys τ (f τ x_hat) := rfl
    rw [dtScalar_def, ← Filter.EventuallyEq.deriv_eq hu_eq, ← hfun, hcomp.deriv]
    simp [aleDomainVel_def]
  have hvec : ((1 : ℝ), aleDomainVel f t x_hat) =
      ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) +
        ((0 : ℝ), aleDomainVel f t x_hat) := by ext <;> simp
  have hsplit : fderiv ℝ (Function.uncurry u_phys) (t, f t x_hat) (1, aleDomainVel f t x_hat) =
      fderiv ℝ (Function.uncurry u_phys) (t, f t x_hat) (1, 0) +
        fderiv ℝ (Function.uncurry u_phys) (t, f t x_hat) (0, aleDomainVel f t x_hat) := by
    rw [hvec, map_add]
  have ht_part : fderiv ℝ (Function.uncurry u_phys) (t, f t x_hat) (1, 0) =
      dtScalar u_phys t (f t x_hat) := by
    have hgt := hu_phys.hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).hasFDerivAt).prodMk
        (hasDerivAt_const t (f t x_hat)).hasFDerivAt).hasDerivAt
    have hfun : Function.uncurry u_phys ∘ (fun τ ↦ (id τ, f t x_hat)) =
        fun τ ↦ u_phys τ (f t x_hat) := rfl
    rw [dtScalar_def, ← hfun, hgt.deriv]; simp
  have hx_part : fderiv ℝ (Function.uncurry u_phys) (t, f t x_hat) (0, aleDomainVel f t x_hat) =
      aleDomainVel f t x_hat 0 * dxScalar u_phys t (f t x_hat) +
        aleDomainVel f t x_hat 1 * dzScalar u_phys t (f t x_hat) := by
    have hinj : HasFDerivAt (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ (t, ζ))
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 2))) (f t x_hat) :=
      (hasFDerivAt_const t (f t x_hat)).prodMk (hasFDerivAt_id (f t x_hat))
    have hgx := hu_phys.hasFDerivAt.comp (f t x_hat) hinj
    have hfun : Function.uncurry u_phys ∘ (fun ζ ↦ (t, ζ)) = u_phys t := rfl
    have hpair : ((0 : ℝ), aleDomainVel f t x_hat) =
        aleDomainVel f t x_hat 0 • ((0 : ℝ), EuclideanSpace.single 0 1) +
          aleDomainVel f t x_hat 1 • ((0 : ℝ), EuclideanSpace.single 1 1) := by
      ext i
      · simp only [Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk_add_mk, add_zero]
      · simp only [Prod.smul_mk, Prod.mk_add_mk, PiLp.add_apply, PiLp.smul_apply,
          PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
        fin_cases i <;> simp
    rw [hpair, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have he0 : fderiv ℝ (Function.uncurry u_phys) (t, f t x_hat) (0, EuclideanSpace.single 0 1) =
        dxScalar u_phys t (f t x_hat) := by
      rw [dxScalar_def, ← hfun, hgx.fderiv]; simp
    have he1 : fderiv ℝ (Function.uncurry u_phys) (t, f t x_hat) (0, EuclideanSpace.single 1 1) =
        dzScalar u_phys t (f t x_hat) := by
      rw [dzScalar_def, ← hfun, hgx.fderiv]; simp
    rw [he0, he1]
  linarith [hdt_ale, hsplit, ht_part, hx_part]

/-- Forward ALE momentum equations (`sn-article.tex`, Eq. 18):
$\partial_{\hat{t}} \mathbf{u}_{\mathrm{ale}} +
((\mathbf{u}_{\mathrm{ale}} - \mathbf{v}_f) \cdot \nabla_{\mathbf{x}}) \mathbf{u} =
-\frac{1}{\rho}\nabla p + \mathbf{g} + \nu \nabla^2 \mathbf{u}$. -/
def IsAleMomentumForward (T : Set ℝ) (Ω_hat : ℝ → Set (EuclideanSpace ℝ (Fin 2)))
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (u_phys w_phys u_ale w_ale p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρ g_z ν : ℝ) : Prop :=
  ρ ≠ 0 ∧ ∀ t ∈ T, ∀ x_hat ∈ Ω_hat t,
    let y := f t x_hat
    let vf := aleDomainVel f t x_hat
    dtScalar u_ale t x_hat +
      ((u_ale t x_hat - vf 0) * dxScalar u_phys t y +
        (w_ale t x_hat - vf 1) * dzScalar u_phys t y) =
      -(1 / ρ) * dxScalar p t y + ν * physLaplacian u_phys t y ∧
    dtScalar w_ale t x_hat +
      ((u_ale t x_hat - vf 0) * dxScalar w_phys t y +
        (w_ale t x_hat - vf 1) * dzScalar w_phys t y) =
      -(1 / ρ) * dzScalar p t y - g_z + ν * physLaplacian w_phys t y

/-- Exact equivalence between `IsMomentumINSE2D` and the forward ALE momentum system
`IsAleMomentumForward` (`Eq. 1b ↔ Eq. 18`). -/
theorem isMomentumINSE2D_iff_isAleMomentumForward
    {T : Set ℝ} {Ω_hat : ℝ → Set (EuclideanSpace ℝ (Fin 2))}
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {u_phys w_phys u_ale w_ale p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {ρ g_z ν : ℝ}
    (hu_phys : ∀ t ∈ T, ∀ x_hat ∈ Ω_hat t,
      DifferentiableAt ℝ (Function.uncurry u_phys) (t, f t x_hat))
    (hw_phys : ∀ t ∈ T, ∀ x_hat ∈ Ω_hat t,
      DifferentiableAt ℝ (Function.uncurry w_phys) (t, f t x_hat))
    (hf_t : ∀ t ∈ T, ∀ x_hat ∈ Ω_hat t, DifferentiableAt ℝ (fun τ ↦ f τ x_hat) t)
    (hu_eq : ∀ t ∈ T, ∀ x_hat ∈ Ω_hat t,
      ∀ᶠ τ in nhds t, u_phys τ (f τ x_hat) = u_ale τ x_hat)
    (hw_eq : ∀ t ∈ T, ∀ x_hat ∈ Ω_hat t,
      ∀ᶠ τ in nhds t, w_phys τ (f τ x_hat) = w_ale τ x_hat) :
    IsMomentumINSE2D T (fun t ↦ f t '' Ω_hat t) ρ g_z ν u_phys w_phys p ↔
      IsAleMomentumForward T Ω_hat f u_phys w_phys u_ale w_ale p ρ g_z ν := by
  constructor
  · intro ⟨hρ, hmom⟩
    refine ⟨hρ, fun t ht x_hat hx ↦ ?_⟩
    obtain ⟨hm_u, hm_w⟩ := hmom t ht (f t x_hat) ⟨x_hat, hx, rfl⟩
    have hdt_u := dtScalar_ale_forward_pullback (hu_phys t ht x_hat hx)
      (hf_t t ht x_hat hx) (hu_eq t ht x_hat hx)
    have hdt_w := dtScalar_ale_forward_pullback (hw_phys t ht x_hat hx)
      (hf_t t ht x_hat hx) (hw_eq t ht x_hat hx)
    have hu_pt : u_phys t (f t x_hat) = u_ale t x_hat := (hu_eq t ht x_hat hx).self_of_nhds
    have hw_pt : w_phys t (f t x_hat) = w_ale t x_hat := (hw_eq t ht x_hat hx).self_of_nhds
    dsimp only
    rw [physConvective_def, hu_pt, hw_pt] at hm_u hm_w
    constructor <;> linarith
  · intro ⟨hρ, hale⟩
    refine ⟨hρ, fun t ht y hy ↦ ?_⟩
    rcases hy with ⟨x_hat, hx, rfl⟩
    obtain ⟨ha_u, ha_w⟩ := hale t ht x_hat hx
    dsimp only at ha_u ha_w
    have hdt_u := dtScalar_ale_forward_pullback (hu_phys t ht x_hat hx)
      (hf_t t ht x_hat hx) (hu_eq t ht x_hat hx)
    have hdt_w := dtScalar_ale_forward_pullback (hw_phys t ht x_hat hx)
      (hf_t t ht x_hat hx) (hw_eq t ht x_hat hx)
    have hu_pt : u_phys t (f t x_hat) = u_ale t x_hat := (hu_eq t ht x_hat hx).self_of_nhds
    have hw_pt : w_phys t (f t x_hat) = w_ale t x_hat := (hw_eq t ht x_hat hx).self_of_nhds
    rw [physConvective_def, physConvective_def, hu_pt, hw_pt]
    constructor
    · linear_combination ha_u + hdt_u
    · linear_combination ha_w + hdt_w

/-- Inverse ALE time-derivative pullback law (`sn-article.tex`, Eq. 19):
for $\hat{\mathbf{x}} = g(t, \mathbf{x})$ and
$u_{\mathrm{phys}}(t, \mathbf{x}) = u_{\mathrm{ale}}(t, g(t, \mathbf{x}))$,
$\partial_t u_{\mathrm{phys}} = \partial_{\hat{t}} u_{\mathrm{ale}} +
\partial_t g \cdot \nabla_{\hat{\mathbf{x}}} u_{\mathrm{ale}}$. -/
theorem dtScalar_ale_inverse_pullback
    {g : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {u_phys u_ale : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {t : ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hu_ale : DifferentiableAt ℝ (Function.uncurry u_ale) (t, g t y))
    (hg_t : DifferentiableAt ℝ (fun τ ↦ g τ y) t)
    (hu_eq : ∀ᶠ τ in nhds t, u_phys τ y = u_ale τ (g τ y)) :
    dtScalar u_phys t y =
      dtScalar u_ale t (g t y) +
        (deriv (fun τ ↦ g τ y) t 0 * dxScalar u_ale t (g t y) +
          deriv (fun τ ↦ g τ y) t 1 * dzScalar u_ale t (g t y)) := by
  have hcomp := hu_ale.hasFDerivAt.comp_hasDerivAt t
    (((hasDerivAt_id t).hasFDerivAt).prodMk hg_t.hasDerivAt).hasDerivAt
  have hdt_phys : dtScalar u_phys t y =
      fderiv ℝ (Function.uncurry u_ale) (t, g t y) (1, deriv (fun τ ↦ g τ y) t) := by
    have hfun : Function.uncurry u_ale ∘ (fun τ ↦ (id τ, g τ y)) =
        fun τ ↦ u_ale τ (g τ y) := rfl
    rw [dtScalar_def, Filter.EventuallyEq.deriv_eq hu_eq, ← hfun, hcomp.deriv]
    simp
  have hvec : ((1 : ℝ), deriv (fun τ ↦ g τ y) t) =
      ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) +
        ((0 : ℝ), deriv (fun τ ↦ g τ y) t) := by ext <;> simp
  have hsplit : fderiv ℝ (Function.uncurry u_ale) (t, g t y) (1, deriv (fun τ ↦ g τ y) t) =
      fderiv ℝ (Function.uncurry u_ale) (t, g t y) (1, 0) +
        fderiv ℝ (Function.uncurry u_ale) (t, g t y) (0, deriv (fun τ ↦ g τ y) t) := by
    rw [hvec, map_add]
  have ht_part : fderiv ℝ (Function.uncurry u_ale) (t, g t y) (1, 0) =
      dtScalar u_ale t (g t y) := by
    have hgt := hu_ale.hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).hasFDerivAt).prodMk
        (hasDerivAt_const t (g t y)).hasFDerivAt).hasDerivAt
    have hfun : Function.uncurry u_ale ∘ (fun τ ↦ (id τ, g t y)) =
        fun τ ↦ u_ale τ (g t y) := rfl
    rw [dtScalar_def, ← hfun, hgt.deriv]; simp
  have hx_part : fderiv ℝ (Function.uncurry u_ale) (t, g t y) (0, deriv (fun τ ↦ g τ y) t) =
      deriv (fun τ ↦ g τ y) t 0 * dxScalar u_ale t (g t y) +
        deriv (fun τ ↦ g τ y) t 1 * dzScalar u_ale t (g t y) := by
    have hinj : HasFDerivAt (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ (t, ζ))
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 2))) (g t y) :=
      (hasFDerivAt_const t (g t y)).prodMk (hasFDerivAt_id (g t y))
    have hgx := hu_ale.hasFDerivAt.comp (g t y) hinj
    have hfun : Function.uncurry u_ale ∘ (fun ζ ↦ (t, ζ)) = u_ale t := rfl
    have hpair : ((0 : ℝ), deriv (fun τ ↦ g τ y) t) =
        deriv (fun τ ↦ g τ y) t 0 • ((0 : ℝ), EuclideanSpace.single 0 1) +
          deriv (fun τ ↦ g τ y) t 1 • ((0 : ℝ), EuclideanSpace.single 1 1) := by
      ext i
      · simp only [Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk_add_mk, add_zero]
      · simp only [Prod.smul_mk, Prod.mk_add_mk, PiLp.add_apply, PiLp.smul_apply,
          PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
        fin_cases i <;> simp
    rw [hpair, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have he0 : fderiv ℝ (Function.uncurry u_ale) (t, g t y) (0, EuclideanSpace.single 0 1) =
        dxScalar u_ale t (g t y) := by
      rw [dxScalar_def, ← hfun, hgx.fderiv]; simp
    have he1 : fderiv ℝ (Function.uncurry u_ale) (t, g t y) (0, EuclideanSpace.single 1 1) =
        dzScalar u_ale t (g t y) := by
      rw [dzScalar_def, ← hfun, hgx.fderiv]; simp
    rw [he0, he1]
  rw [hdt_phys, hsplit, ht_part, hx_part]

/-- Inverse ALE momentum equations (`sn-article.tex`, Eq. 20):
$\partial_{\hat{t}} \mathbf{u}_{\mathrm{ale}} +
(\partial_t g \cdot \nabla_{\hat{\mathbf{x}}}) \mathbf{u}_{\mathrm{ale}} +
(\mathbf{u} \cdot \nabla) \mathbf{u} =
-\frac{1}{\rho}\nabla p + \mathbf{g} + \nu \nabla^2 \mathbf{u}$. -/
def IsAleMomentumInverse (T : Set ℝ) (Ω : ℝ → Set (EuclideanSpace ℝ (Fin 2)))
    (g : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (u_phys w_phys u_ale w_ale p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρ g_z ν : ℝ) : Prop :=
  ρ ≠ 0 ∧ ∀ t ∈ T, ∀ y ∈ Ω t,
    let ξ := g t y
    let gt := deriv (fun τ ↦ g τ y) t
    dtScalar u_ale t ξ +
      (gt 0 * dxScalar u_ale t ξ + gt 1 * dzScalar u_ale t ξ) +
      physConvective u_phys w_phys u_phys t y =
      -(1 / ρ) * dxScalar p t y + ν * physLaplacian u_phys t y ∧
    dtScalar w_ale t ξ +
      (gt 0 * dxScalar w_ale t ξ + gt 1 * dzScalar w_ale t ξ) +
      physConvective u_phys w_phys w_phys t y =
      -(1 / ρ) * dzScalar p t y - g_z + ν * physLaplacian w_phys t y

/-- Exact equivalence between `IsMomentumINSE2D` and the inverse ALE momentum system
`IsAleMomentumInverse` (`Eq. 1b ↔ Eq. 20`). -/
theorem isMomentumINSE2D_iff_isAleMomentumInverse
    {T : Set ℝ} {Ω : ℝ → Set (EuclideanSpace ℝ (Fin 2))}
    {g : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {u_phys w_phys u_ale w_ale p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {ρ g_z ν : ℝ}
    (hu_ale : ∀ t ∈ T, ∀ y ∈ Ω t,
      DifferentiableAt ℝ (Function.uncurry u_ale) (t, g t y))
    (hw_ale : ∀ t ∈ T, ∀ y ∈ Ω t,
      DifferentiableAt ℝ (Function.uncurry w_ale) (t, g t y))
    (hg_t : ∀ t ∈ T, ∀ y ∈ Ω t, DifferentiableAt ℝ (fun τ ↦ g τ y) t)
    (hu_eq : ∀ t ∈ T, ∀ y ∈ Ω t,
      ∀ᶠ τ in nhds t, u_phys τ y = u_ale τ (g τ y))
    (hw_eq : ∀ t ∈ T, ∀ y ∈ Ω t,
      ∀ᶠ τ in nhds t, w_phys τ y = w_ale τ (g τ y)) :
    IsMomentumINSE2D T Ω ρ g_z ν u_phys w_phys p ↔
      IsAleMomentumInverse T Ω g u_phys w_phys u_ale w_ale p ρ g_z ν := by
  constructor
  · intro ⟨hρ, hmom⟩
    refine ⟨hρ, fun t ht y hy ↦ ?_⟩
    obtain ⟨hm_u, hm_w⟩ := hmom t ht y hy
    have hdt_u := dtScalar_ale_inverse_pullback (hu_ale t ht y hy)
      (hg_t t ht y hy) (hu_eq t ht y hy)
    have hdt_w := dtScalar_ale_inverse_pullback (hw_ale t ht y hy)
      (hg_t t ht y hy) (hw_eq t ht y hy)
    dsimp only
    constructor <;> linarith
  · intro ⟨hρ, hale⟩
    refine ⟨hρ, fun t ht y hy ↦ ?_⟩
    obtain ⟨ha_u, ha_w⟩ := hale t ht y hy
    dsimp only at ha_u ha_w
    have hdt_u := dtScalar_ale_inverse_pullback (hu_ale t ht y hy)
      (hg_t t ht y hy) (hu_eq t ht y hy)
    have hdt_w := dtScalar_ale_inverse_pullback (hw_ale t ht y hy)
      (hg_t t ht y hy) (hw_eq t ht y hy)
    constructor <;> linarith

/-- ALE-$\sigma$ momentum equations (`sn-article.tex`, Eq. 24), obtained
from the inverse ALE system (`Eq. 20`) by specializing $g(x, z, t) = (x^*, \sigma(x, z, t))^T$
(`Eqs. 21–23`):
$\partial_{t^*} \mathbf{u} + \partial_t \sigma\,\partial_\sigma \mathbf{u} +
\mathbf{u} \cdot \nabla_\sigma \mathbf{u} =
-\frac{1}{\rho}(\nabla_\sigma p_D + \nabla_\sigma p_S) + \mathbf{g} +
\nu \nabla_\sigma^2 \mathbf{u}$,
where $p_S(t, x^*, \sigma) = \rho g_z d(t, x^*)(1 - \sigma)$. -/
def IsAleSigmaMomentum (T : Set ℝ) (Ω_ref : ℝ → Set (EuclideanSpace ℝ (Fin 2)))
    (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ)
    (u_ref w_ref pD_ref : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρ g_z ν : ℝ) : Prop :=
  let pS_ref : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun t ξ ↦ ρ * g_z * waterDepth h η t (ξ 0) * (1 - ξ 1)
  ρ ≠ 0 ∧ ∀ t ∈ T, ∀ ξ ∈ Ω_ref t,
    dtScalar u_ref t ξ +
      sigmaDerivT h η t (ξ 0) (ξ 1) * dzScalar u_ref t ξ +
      (u_ref t ξ * sigmaGrad h η u_ref t ξ 0 + w_ref t ξ * sigmaGrad h η u_ref t ξ 1) =
      -(1 / ρ) * (sigmaGrad h η pD_ref t ξ 0 + sigmaGrad h η pS_ref t ξ 0) +
        ν * sigmaLaplacian h η u_ref t ξ ∧
    dtScalar w_ref t ξ +
      sigmaDerivT h η t (ξ 0) (ξ 1) * dzScalar w_ref t ξ +
      (u_ref t ξ * sigmaGrad h η w_ref t ξ 0 + w_ref t ξ * sigmaGrad h η w_ref t ξ 1) =
      -(1 / ρ) * (sigmaGrad h η pD_ref t ξ 1 + sigmaGrad h η pS_ref t ξ 1) - g_z +
        ν * sigmaLaplacian h η w_ref t ξ

/-- Exact equivalence (`sn-article.tex`, Subsection 2.3, Eq. 25, lines 295–303):
the $\sigma$-transformed momentum system `IsSigmaMomentumDynamic` (`Eq. 13b`) is equivalent to
the ALE-$\sigma$ momentum system `IsAleSigmaMomentum` (`Eq. 24`). -/
theorem isSigmaMomentum_iff_aleSigma
    {T : Set ℝ} {Ω_ref : ℝ → Set (EuclideanSpace ℝ (Fin 2))}
    {h : ℝ → ℝ} {η : ℝ → ℝ → ℝ}
    {u_ref w_ref pD_ref : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {ρ g_z ν : ℝ}
    (hh : ∀ t ∈ T, ∀ ξ ∈ Ω_ref t, DifferentiableAt ℝ h (ξ 0))
    (hη : ∀ t ∈ T, ∀ ξ ∈ Ω_ref t, DifferentiableAt ℝ (η t) (ξ 0))
    (hd : ∀ t ∈ T, ∀ ξ ∈ Ω_ref t, waterDepth h η t (ξ 0) ≠ 0) :
    IsSigmaMomentumDynamic T Ω_ref h η u_ref w_ref pD_ref ρ g_z ν ↔
      IsAleSigmaMomentum T Ω_ref h η u_ref w_ref pD_ref ρ g_z ν := by
  let pS_ref : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun t ξ ↦ ρ * g_z * waterDepth h η t (ξ 0) * (1 - ξ 1)
  have hpS_grad : ∀ t ∈ T, ∀ ξ ∈ Ω_ref t,
      sigmaGrad h η pS_ref t ξ 0 = ρ * g_z * deriv (η t) (ξ 0) ∧
      sigmaGrad h η pS_ref t ξ 1 = -(ρ * g_z) := by
    intro t ht ξ hξ
    have hh_d := hh t ht ξ hξ
    have hη_d := hη t ht ξ hξ
    have hd_ne := hd t ht ξ hξ
    have hdx_pS : dxScalar pS_ref t ξ =
        ρ * g_z * (deriv (η t) (ξ 0) + deriv h (ξ 0)) * (1 - ξ 1) := by
      have hf : HasFDerivAt (pS_ref t)
          ((ρ * g_z) • ((1 - ξ 1) • ((deriv (η t) (ξ 0) + deriv h (ξ 0)) •
            EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
            waterDepth h η t (ξ 0) • (-(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))))) ξ := by
        have hd0 : HasFDerivAt (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ waterDepth h η t (ζ 0))
            ((deriv (η t) (ξ 0) + deriv h (ξ 0)) •
              EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ξ := by
          have hc := ((hη_d.hasDerivAt.add hh_d.hasDerivAt).hasFDerivAt).comp ξ
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
          refine hc.congr_fderiv ?_
          ext v; simp [mul_comm]
        have h1m : HasFDerivAt (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ (1 - (ζ 1 : ℝ)))
            (-(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) ξ := by
          have h1 : HasFDerivAt (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ (ζ 1 : ℝ))
              (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ξ :=
            (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
          convert (hasFDerivAt_const (1 : ℝ) ξ).sub h1 using 1
          ext v; simp
        have hprod := (hd0.mul h1m).const_smul (ρ * g_z)
        convert hprod using 1
        · ext ζ; simp [pS_ref, mul_assoc]
        · ext v; simp [add_comm]
      rw [dxScalar_def, hf.fderiv]
      simp [smul_eq_mul]; ring
    have hdz_pS : dzScalar pS_ref t ξ = -(ρ * g_z * waterDepth h η t (ξ 0)) := by
      have hf : HasFDerivAt (pS_ref t)
          ((ρ * g_z) • ((1 - ξ 1) • ((deriv (η t) (ξ 0) + deriv h (ξ 0)) •
            EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
            waterDepth h η t (ξ 0) • (-(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))))) ξ := by
        have hd0 : HasFDerivAt (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ waterDepth h η t (ζ 0))
            ((deriv (η t) (ξ 0) + deriv h (ξ 0)) •
              EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ξ := by
          have hc := ((hη_d.hasDerivAt.add hh_d.hasDerivAt).hasFDerivAt).comp ξ
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
          refine hc.congr_fderiv ?_
          ext v; simp [mul_comm]
        have h1m : HasFDerivAt (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ (1 - (ζ 1 : ℝ)))
            (-(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) ξ := by
          have h1 : HasFDerivAt (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ (ζ 1 : ℝ))
              (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ξ :=
            (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
          convert (hasFDerivAt_const (1 : ℝ) ξ).sub h1 using 1
          ext v; simp
        have hprod := (hd0.mul h1m).const_smul (ρ * g_z)
        convert hprod using 1
        · ext ζ; simp [pS_ref, mul_assoc]
        · ext v; simp [add_comm]
      rw [dzScalar_def, hf.fderiv]
      simp [smul_eq_mul]
    constructor
    · rw [sigmaGrad_zero, hdx_pS, hdz_pS, sigmaDerivX_def, deriv_waterDepth_x hh_d hη_d]
      field_simp [hd_ne]; ring
    · rw [sigmaGrad_one, hdz_pS, sigmaDerivZ_def]
      field_simp [hd_ne]
  have hconv_u : ∀ t ξ,
      sigmaConvective h η u_ref w_ref u_ref t ξ =
        dtScalar u_ref t ξ + sigmaDerivT h η t (ξ 0) (ξ 1) * dzScalar u_ref t ξ +
          (u_ref t ξ * sigmaGrad h η u_ref t ξ 0 +
            w_ref t ξ * sigmaGrad h η u_ref t ξ 1) := fun t ξ ↦ by
    rw [sigmaConvective_eq_dt_add_sigmaConvectiveRef,
      sigmaConvectiveRef_eq_sigmaDerivT_add_dot_sigmaGrad, add_assoc]
  have hconv_w : ∀ t ξ,
      sigmaConvective h η u_ref w_ref w_ref t ξ =
        dtScalar w_ref t ξ + sigmaDerivT h η t (ξ 0) (ξ 1) * dzScalar w_ref t ξ +
          (u_ref t ξ * sigmaGrad h η w_ref t ξ 0 +
            w_ref t ξ * sigmaGrad h η w_ref t ξ 1) := fun t ξ ↦ by
    rw [sigmaConvective_eq_dt_add_sigmaConvectiveRef,
      sigmaConvectiveRef_eq_sigmaDerivT_add_dot_sigmaGrad, add_assoc]
  constructor
  · intro ⟨hρ, hsig⟩
    refine ⟨hρ, fun t ht ξ hξ ↦ ?_⟩
    obtain ⟨hs_u, hs_w⟩ := hsig t ht ξ hξ
    obtain ⟨hpS0, hpS1⟩ := hpS_grad t ht ξ hξ
    rw [← hconv_u t ξ, ← hconv_w t ξ, hs_u, hs_w]
    dsimp only [pS_ref]
    rw [hpS0, hpS1]
    constructor
    · rfl
    · field_simp [hρ]; ring
  · intro ⟨hρ, hale⟩
    refine ⟨hρ, fun t ht ξ hξ ↦ ?_⟩
    obtain ⟨ha_u, ha_w⟩ := hale t ht ξ hξ
    obtain ⟨hpS0, hpS1⟩ := hpS_grad t ht ξ hξ
    change dtScalar u_ref t ξ + sigmaDerivT h η t (ξ 0) (ξ 1) * dzScalar u_ref t ξ +
        (u_ref t ξ * sigmaGrad h η u_ref t ξ 0 + w_ref t ξ * sigmaGrad h η u_ref t ξ 1) =
      -(1 / ρ) * (sigmaGrad h η pD_ref t ξ 0 + sigmaGrad h η pS_ref t ξ 0) +
        ν * sigmaLaplacian h η u_ref t ξ at ha_u
    change dtScalar w_ref t ξ + sigmaDerivT h η t (ξ 0) (ξ 1) * dzScalar w_ref t ξ +
        (u_ref t ξ * sigmaGrad h η w_ref t ξ 0 + w_ref t ξ * sigmaGrad h η w_ref t ξ 1) =
      -(1 / ρ) * (sigmaGrad h η pD_ref t ξ 1 + sigmaGrad h η pS_ref t ξ 1) - g_z +
        ν * sigmaLaplacian h η w_ref t ξ at ha_w
    rw [← hconv_u t ξ, hpS0] at ha_u
    rw [← hconv_w t ξ, hpS1] at ha_w
    refine ⟨ha_u, ?_⟩
    rw [ha_w]; field_simp [hρ]; ring

end AleEquivalence

/-! ### 3. Compiled-Source Discrepancy Counterexample Witnesses (`Eqs. 11c, 13b, 32`) -/

section Section2And3Errata

/-- Literal compiled Eq. (11c) (`sn-article.tex:219–220`), which retains the vertical body force
`-g_z` alongside `p_D` after substituting `p = p_S + p_D`. -/
def IsSigmaMomentumLiteralEq11c (T : Set ℝ) (Ω_ref : ℝ → Set (EuclideanSpace ℝ (Fin 2)))
    (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ)
    (u_ref w_ref pD_ref : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρ g_z ν : ℝ) : Prop :=
  ρ ≠ 0 ∧ ∀ t ∈ T, ∀ ξ ∈ Ω_ref t,
    sigmaConvective h η u_ref w_ref u_ref t ξ =
      -(1 / ρ) * (sigmaGrad h η pD_ref t ξ 0 + ρ * g_z * deriv (η t) (ξ 0)) +
        ν * sigmaLaplacian h η u_ref t ξ ∧
    sigmaConvective h η u_ref w_ref w_ref t ξ =
      -(1 / ρ) * sigmaGrad h η pD_ref t ξ 1 - g_z +
        ν * sigmaLaplacian h η w_ref t ξ

private lemma sigmaLaplacian_zero (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    sigmaLaplacian h η (fun _ _ ↦ 0) t ξ = 0 := by
  have hdxx : dxxScalar (fun _ _ ↦ (0 : ℝ)) t ξ = 0 := by
    rw [dxxScalar_def]; change dxScalar (fun τ z ↦ dxScalar (fun _ _ ↦ (0 : ℝ)) τ z) t ξ = 0
    simp_rw [dxScalar_const]
  have hdzz : dzzScalar (fun _ _ ↦ (0 : ℝ)) t ξ = 0 := by
    rw [dzzScalar_def]; change dzScalar (fun τ z ↦ dzScalar (fun _ _ ↦ (0 : ℝ)) τ z) t ξ = 0
    simp_rw [dzScalar_const]
  have hdzx : dzxScalar (fun _ _ ↦ (0 : ℝ)) t ξ = 0 := by
    rw [dzxScalar_def]; change dzScalar (fun τ z ↦ dxScalar (fun _ _ ↦ (0 : ℝ)) τ z) t ξ = 0
    simp_rw [dxScalar_const]; exact dzScalar_const 0 t ξ
  rw [sigmaLaplacian_def, hdxx, hdzz, hdzx, dzScalar_const]; ring

/-- **Erratum 1 witness (`sn-article.tex:219–220`, Eq. 11c)**: on the curved-bathymetry
hydrostatic solution `witness_hydrostatic_curvedBathymetry` (`u = w = 0`, `η = 0`, `p = p_S`,
`p_D = 0`, `ρ = 999.70`, `g_z = 9.81`, `ν = 1e-6`), `IsFreeSurfaceINSE2D` and
`IsSigmaMomentumDynamic` hold, whereas literal Eq. (11c) yields `0 = -9.81` and fails. -/
theorem erratum_eq11c_fails_on_hydrostatic_witness :
    let T : Set ℝ := Set.Icc 0 1
    let h : ℝ → ℝ := fun x ↦ 2 + Real.cos x
    let η : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 0
    let w : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 0
    let p := hydrostaticPressure 999.70 9.81 η
    let pD : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 0
    let Ω_ref : ℝ → Set (EuclideanSpace ℝ (Fin 2)) :=
      fun _ ↦ {ξ | ξ 0 ∈ Set.Icc 0 (2 * Real.pi) ∧ ξ 1 ∈ Set.Icc 0 1}
    IsFreeSurfaceINSE2D T 0 (2 * Real.pi) 999.70 9.81 1e-6 h η u w p ∧
      IsSigmaMomentumDynamic T Ω_ref h η u w pD 999.70 9.81 1e-6 ∧
      ¬ IsSigmaMomentumLiteralEq11c T Ω_ref h η u w pD 999.70 9.81 1e-6 := by
  intro T h η u w p pD Ω_ref
  refine ⟨witness_hydrostatic_curvedBathymetry.2.2.2.2, ?_, ?_⟩
  · refine ⟨by norm_num, fun t _ ξ _ ↦ ?_⟩
    simp [u, w, pD, η, sigmaConvective_def, sigmaVelWRef_def, sigmaDerivT_def,
      sigmaGrad_def, sigmaLaplacian_zero, dtScalar_const, dxScalar_const, dzScalar_const]
  · intro hlit
    rcases hlit with ⟨_, hpt⟩
    have hmem : toPhys2D 0 (1 / 2) ∈ Ω_ref 0 := by
      refine ⟨⟨le_rfl, by positivity⟩, by norm_num, by norm_num⟩
    have hv := (hpt 0 (by simp [T]) (toPhys2D 0 (1 / 2)) hmem).2
    simp [u, w, pD, η, sigmaConvective_def, sigmaVelWRef_def, sigmaDerivT_def,
      sigmaGrad_def, sigmaLaplacian_zero, dtScalar_const, dxScalar_const, dzScalar_const] at hv
    norm_num at hv

/-- Literal compiled Eq. (13b) (`sn-article.tex:236`), which applies the
unmetriced reference gradient $\hat{\nabla}_\sigma$ rather than $\nabla_\sigma$ to $p_S$. -/
def IsSigmaMomentumLiteralEq13b (T : Set ℝ) (Ω_ref : ℝ → Set (EuclideanSpace ℝ (Fin 2)))
    (h : ℝ → ℝ) (η : ℝ → ℝ → ℝ)
    (u_ref w_ref pD_ref : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρ g_z ν : ℝ) : Prop :=
  let pS_ref : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun t ξ ↦ ρ * g_z * waterDepth h η t (ξ 0) * (1 - ξ 1)
  ρ ≠ 0 ∧ ∀ t ∈ T, ∀ ξ ∈ Ω_ref t,
    sigmaConvective h η u_ref w_ref u_ref t ξ =
      -(1 / ρ) * (sigmaGrad h η pD_ref t ξ 0 + sigmaHatGrad pS_ref t ξ 0) +
        ν * sigmaLaplacian h η u_ref t ξ ∧
    sigmaConvective h η u_ref w_ref w_ref t ξ =
      -(1 / ρ) * (sigmaGrad h η pD_ref t ξ 1 + sigmaHatGrad pS_ref t ξ 1) - g_z +
        ν * sigmaLaplacian h η w_ref t ξ

/-- **Erratum 2 witness (`sn-article.tex:236`, Eq. 13b / `\label{eq:sigmom1}`)**: on the same
curved-bathymetry hydrostatic solution `witness_hydrostatic_curvedBathymetry`
(`h(x) = 2 + cos x`, `η = 0`, `p = p_S`, `p_D = 0`), `IsFreeSurfaceINSE2D` and
`IsSigmaMomentumDynamic` hold, whereas literal Eq. (13b) fails at `x* = π / 2, σ = 1 / 2`
(where `d = 2 ≠ 1` and `h'(π / 2) = -1 ≠ 0`). -/
theorem erratum_eq13b_fails_on_hydrostatic_witness :
    let T : Set ℝ := Set.Icc 0 1
    let h : ℝ → ℝ := fun x ↦ 2 + Real.cos x
    let η : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 0
    let w : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 0
    let p := hydrostaticPressure 999.70 9.81 η
    let pD : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 0
    let Ω_ref : ℝ → Set (EuclideanSpace ℝ (Fin 2)) :=
      fun _ ↦ {ξ | ξ 0 ∈ Set.Icc 0 (2 * Real.pi) ∧ ξ 1 ∈ Set.Icc 0 1}
    IsFreeSurfaceINSE2D T 0 (2 * Real.pi) 999.70 9.81 1e-6 h η u w p ∧
      IsSigmaMomentumDynamic T Ω_ref h η u w pD 999.70 9.81 1e-6 ∧
      ¬ IsSigmaMomentumLiteralEq13b T Ω_ref h η u w pD 999.70 9.81 1e-6 := by
  intro T h η u w p pD Ω_ref
  refine ⟨witness_hydrostatic_curvedBathymetry.2.2.2.2, ?_, ?_⟩
  · refine ⟨by norm_num, fun t _ ξ _ ↦ ?_⟩
    simp [u, w, pD, η, sigmaConvective_def, sigmaVelWRef_def, sigmaDerivT_def,
      sigmaGrad_def, sigmaLaplacian_zero, dtScalar_const, dxScalar_const, dzScalar_const]
  · intro hlit
    rcases hlit with ⟨_, hpt⟩
    let ξ₀ := toPhys2D (Real.pi / 2) (1 / 2)
    have hmem : ξ₀ ∈ Ω_ref 0 := by
      simp only [Ω_ref, ξ₀, toPhys2D_zero, toPhys2D_one, Set.mem_ofPred_eq, Set.mem_Icc]
      refine ⟨⟨by positivity, by linarith [Real.pi_pos]⟩, by norm_num, by norm_num⟩
    have hv := (hpt 0 (by simp [T]) ξ₀ hmem).2
    have hdz_pS : dzScalar
        (fun t ξ ↦ (999.70 : ℝ) * 9.81 * waterDepth h η t (ξ 0) * (1 - ξ 1))
        0 ξ₀ = -(999.70 * 9.81 * 2) := by
      have hdiff : DifferentiableAt ℝ
          (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
            (999.70 : ℝ) * 9.81 * waterDepth h η 0 (ξ 0) * (1 - ξ 1)) ξ₀ := by
        have h0 : DifferentiableAt ℝ (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (ξ 0 : ℝ)) ξ₀ :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
        have h1 : DifferentiableAt ℝ (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (ξ 1 : ℝ)) ξ₀ :=
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt
        have hd0 : DifferentiableAt ℝ (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
            waterDepth h η 0 (ξ 0)) ξ₀ := by
          change DifferentiableAt ℝ (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ 0 + (2 + Real.cos (ξ 0))) ξ₀
          exact (differentiableAt_const _).fun_add
            ((differentiableAt_const _).fun_add h0.cos)
        exact ((differentiableAt_const _).fun_mul hd0).fun_mul
          ((differentiableAt_const _).fun_sub h1)
      rw [dzScalar_eq_deriv_toPhys2D hdiff]
      have hslice : (fun z : ℝ ↦ (999.70 : ℝ) * 9.81 *
          waterDepth h η 0 (toPhys2D (ξ₀ 0) z 0) * (1 - toPhys2D (ξ₀ 0) z 1)) =
          fun z : ℝ ↦ 999.70 * 9.81 * 2 * (1 - z) := by
        ext z; simp [waterDepth_def, h, η, ξ₀, Real.cos_pi_div_two]
      rw [hslice]
      have hg : HasDerivAt (fun z : ℝ ↦ (999.70 : ℝ) * 9.81 * 2 * (1 - z))
          (-(999.70 * 9.81 * 2)) (ξ₀ 1) := by
        simpa using ((hasDerivAt_const (ξ₀ 1) (1 : ℝ)).sub (hasDerivAt_id (ξ₀ 1))).const_mul
          ((999.70 : ℝ) * 9.81 * 2)
      exact hg.deriv
    simp only [u, w, pD, sigmaConvective_def, sigmaVelWRef_def, sigmaDerivT_def,
      sigmaGrad_one, sigmaHatGrad_one, sigmaLaplacian_zero, dtScalar_const, dxScalar_const,
      dzScalar_const, zero_mul, add_zero, zero_add, mul_zero] at hv
    rw [hdz_pS] at hv
    norm_num at hv

/-- **Erratum 3 witness (`sn-article.tex:348–353`, Eq. 32)**: for positive-depth surfaces
`h(x) = 1`, `η₀(x) = x`, `η₁(x) = 0`, and test field `f(x*, σ) = σ` at `ξ = (0, 1)`,
the exact mixed-stage $\sigma$-Laplacian evaluates to `1`, whereas the literal formula
`twoStageSigmaLaplacianLiteral` (using $\sigma_{xx}^{(0)} \partial_\sigma f$) evaluates to `2`. -/
theorem erratum_eq32_mixedStageLaplacian_mismatch :
    let h : ℝ → ℝ := fun _ ↦ 1
    let η₀ : ℝ → ℝ := fun x ↦ x
    let η₁ : ℝ → ℝ := fun _ ↦ 0
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun ζ ↦ ζ 1
    let ξ : EuclideanSpace ℝ (Fin 2) := toPhys2D 0 1
    0 < waterDepth h (fun _ ↦ η₀) 0 (ξ 0) ∧
      0 < waterDepth h (fun _ ↦ η₁) 0 (ξ 0) ∧
      twoStageSigmaLaplacian h η₀ η₁ f ξ = 1 ∧
      twoStageSigmaLaplacianLiteral h η₀ η₁ f ξ = 2 ∧
      twoStageSigmaLaplacianLiteral h η₀ η₁ f ξ ≠ twoStageSigmaLaplacian h η₀ η₁ f ξ := by
  intro h η₀ η₁ f ξ
  have hd0 : waterDepth h (fun _ ↦ η₀) 0 (ξ 0) = 1 := by simp [waterDepth_def, h, η₀, ξ]
  have hd1 : waterDepth h (fun _ ↦ η₁) 0 (ξ 0) = 1 := by simp [waterDepth_def, h, η₁, ξ]
  have hdz1 : dzScalar (fun _ ↦ f) 0 ξ = 1 := by
    rw [dzScalar_def, ← Curvilinear.partialDeriv_eq_fderiv]
    simpa [f] using Curvilinear.partialDeriv_coord 1 1 ξ
  have hdxx0 : dxxScalar (fun _ ↦ f) 0 ξ = 0 := by
    have hconst : (fun w : EuclideanSpace ℝ (Fin 2) ↦
        fderiv ℝ f w (EuclideanSpace.single 0 1)) = fun _ ↦ (0 : ℝ) := by
      ext w; rw [← Curvilinear.partialDeriv_eq_fderiv]
      simpa [f] using Curvilinear.partialDeriv_coord 0 1 w
    change (fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦
      fderiv ℝ f w (EuclideanSpace.single 0 1)) ξ) (EuclideanSpace.single 0 1) = 0
    rw [hconst, fderiv_const_apply]; simp
  have hdzz0 : dzzScalar (fun _ ↦ f) 0 ξ = 0 := by
    have hconst : (fun w : EuclideanSpace ℝ (Fin 2) ↦
        fderiv ℝ f w (EuclideanSpace.single 1 1)) = fun _ ↦ (1 : ℝ) := by
      ext w; rw [← Curvilinear.partialDeriv_eq_fderiv]
      simpa [f] using Curvilinear.partialDeriv_coord 1 1 w
    change (fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦
      fderiv ℝ f w (EuclideanSpace.single 1 1)) ξ) (EuclideanSpace.single 1 1) = 0
    rw [hconst, fderiv_const_apply]; simp
  have hdzx0 : dzxScalar (fun _ ↦ f) 0 ξ = 0 := by
    have hconst : (fun w : EuclideanSpace ℝ (Fin 2) ↦
        fderiv ℝ f w (EuclideanSpace.single 0 1)) = fun _ ↦ (0 : ℝ) := by
      ext w; rw [← Curvilinear.partialDeriv_eq_fderiv]
      simpa [f] using Curvilinear.partialDeriv_coord 0 1 w
    change (fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦
      fderiv ℝ f w (EuclideanSpace.single 0 1)) ξ) (EuclideanSpace.single 1 1) = 0
    rw [hconst, fderiv_const_apply]; simp
  have hsx1 : sigmaDerivX h (fun _ ↦ η₁) 0 (ξ 0) (ξ 1) = 0 := by
    rw [sigmaDerivX_def]
    have hder : deriv (waterDepth h (fun _ ↦ η₁) 0) (ξ 0) = 0 := by
      rw [show waterDepth h (fun _ ↦ η₁) 0 = fun _ ↦ (1 : ℝ) by
        ext x; simp [waterDepth_def, h, η₁]]
      simp
    simp [h, hder]
  have hsx0_val : sigmaDerivX h (fun _ ↦ η₀) 0 (ξ 0) (ξ 1) = -1 := by
    rw [sigmaDerivX_def]
    have hder : deriv (waterDepth h (fun _ ↦ η₀) 0) (ξ 0) = 1 := by
      rw [show waterDepth h (fun _ ↦ η₀) 0 = fun x : ℝ ↦ x + 1 by
        ext x; simp [waterDepth_def, h, η₀]]
      simp
    rw [hder, hd0]
    simp [h, ξ]
  have hfn : (fun ζ : EuclideanSpace ℝ (Fin 2) ↦
      sigmaDerivX h (fun _ ↦ η₀) 0 (ζ 0) (ζ 1)) =
      fun ζ ↦ -(ζ 1) / (ζ 0 + 1) := by
    ext ζ; rw [sigmaDerivX_def]
    have hder : deriv (waterDepth h (fun _ ↦ η₀) 0) (ζ 0) = 1 := by
      rw [show waterDepth h (fun _ ↦ η₀) 0 = fun x : ℝ ↦ x + 1 by
        ext x; simp [waterDepth_def, h, η₀]]
      simp
    have hdζ : waterDepth h (fun _ ↦ η₀) 0 (ζ 0) = ζ 0 + 1 := by
      simp [waterDepth_def, h, η₀]
    simp [h, hder, hdζ, div_eq_inv_mul]
  have h0_proj : DifferentiableAt ℝ (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ (ζ 0 : ℝ)) ξ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
  have h1_proj : DifferentiableAt ℝ (fun ζ : EuclideanSpace ℝ (Fin 2) ↦ (ζ 1 : ℝ)) ξ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt
  have hden_ne : (ξ 0 : ℝ) + 1 ≠ 0 := by simp [ξ]
  have hpd0_sx0 :
      Curvilinear.partialDeriv 0 (fun ζ ↦ sigmaDerivX h (fun _ ↦ η₀) 0 (ζ 0) (ζ 1)) ξ = 1 := by
    rw [hfn,
      Curvilinear.partialDeriv_div h1_proj.fun_neg (h0_proj.fun_add (differentiableAt_const 1))
        hden_ne 0,
      Curvilinear.partialDeriv_neg (i := 0) (x := ξ),
      Curvilinear.partialDeriv_add h0_proj (differentiableAt_const 1) 0,
      Curvilinear.partialDeriv_coord 0 1 ξ, Curvilinear.partialDeriv_coord 0 0 ξ,
      Curvilinear.partialDeriv_const]
    simp [ξ]
  have hsxx0 : sigmaDerivXX h (fun _ ↦ η₀) 0 (ξ 0) (ξ 1) = 2 := by
    rw [sigmaDerivXX_def, hsx0_val, hd0]
    have hd2 : deriv (deriv (waterDepth h (fun _ ↦ η₀) 0)) (ξ 0) = 0 := by
      have h1 : deriv (waterDepth h (fun _ ↦ η₀) 0) = fun _ ↦ (1 : ℝ) := by
        ext x; rw [show waterDepth h (fun _ ↦ η₀) 0 = fun z : ℝ ↦ z + 1 by
          ext z; simp [waterDepth_def, h, η₀]]; simp
      rw [h1]; simp
    have hd1 : deriv (waterDepth h (fun _ ↦ η₀) 0) (ξ 0) = 1 := by
      rw [show waterDepth h (fun _ ↦ η₀) 0 = fun z : ℝ ↦ z + 1 by
        ext z; simp [waterDepth_def, h, η₀]]; simp
    have hh2 : deriv (deriv h) (ξ 0) = 0 := by
      have h1 : deriv h = fun _ ↦ (0 : ℝ) := by ext x; simp [h]
      rw [h1]; simp
    rw [hh2, hd2, hd1]
    norm_num
  have htwo_val : twoStageSigmaLaplacian h η₀ η₁ f ξ = 1 := by
    rw [twoStageSigmaLaplacian_def]
    dsimp only
    rw [hdxx0, hdzz0, hdzx0, hdz1, hsx1, hpd0_sx0]
    ring
  have hlit_val : twoStageSigmaLaplacianLiteral h η₀ η₁ f ξ = 2 := by
    rw [twoStageSigmaLaplacianLiteral_def]
    dsimp only
    rw [hdxx0, hdzz0, hdzx0, hdz1, hsxx0]
    ring
  refine ⟨by linarith, by linarith, htwo_val, hlit_val, ?_⟩
  rw [htwo_val, hlit_val]
  norm_num

end Section2And3Errata

end Papers.arxiv_2411_14977

end
