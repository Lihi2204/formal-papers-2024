module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Kirisits, Kemal Raik, Otmar
   Scherzer, Christina Strohmenger, Jikai Yan, "Using the Transport of Intensity and the
   Transport of Phase Equation for Phase Retrieval", arXiv:2406.14143,
   https://arxiv.org/abs/2406.14143. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2406_14143.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Derivation of the Paraxial Helmholtz Equation, TIE, TPE, and Modeling Errors

Formalization of the PDE derivations and modeling-error formulas for `arXiv:2406.14143`:

1. **Wave equation to Helmholtz equation**: `solvesWaveEqAt_timeHarmonic` reduces the scalar wave
   equation for a monochromatic wave $u(\vx, z, t) = u_0(\vx, z) e^{i\omega_0 t}$ to the
   Helmholtz equation $\Delta u_0 + k^2 u_0 = 0$ with $k = n \omega_0 / c$.
2. **Paraxial reduction**: `helmholtz_paraxialAnsatz_eq` and `solvesHelmholtzAt_paraxialAnsatz_iff`
   transform the Helmholtz equation for $u_0(\vx, z) = A(\vx, z) e^{-ikz}$ into the exact reduced
   equation $\Delta_{\vx} A + A_{zz} - 2 i k A_z = 0$; `paraxial_approximation_error_eq` and
   `norm_paraxial_error_le` express and bound the paraxial residual $-A_{zz}$.
3. **Polar representation, TIE, and TPE**: `intensityHat_eq_laplacian_sub_sq_grad`,
   `intensityHat_const_mul`, `two_mul_I_mul_derivZ_polar`, `laplacianXY_polar`, and
   `solvesParaxialHelmholtzAt_polar_iff` derive the Transport of Intensity Equation (TIE) and
   Transport of Phase Equation (TPE) from the paraxial Helmholtz equation for
   $A = \sqrt{I} e^{i\phi}$ ($I > 0$).
4. **Teague's Poisson trick**: `teague_poisson_iff_solvesTIEAt` (alongside
   `divXY_intensity_smul_gradient` and `solvesTIEAt_iff_expanded`) equates Teague's auxiliary
   Poisson equation $\Delta_{\vx} \psi = k I_z$ with the TIE when
   $\nabla_{\vx} \psi = I \nabla_{\vx} \phi$.
5. **Modeling errors**: `modelingErrorTPE`, `modelingErrorTIE`, `derivZZ_polar_eq`,
   `modelingErrorTIE_of_derivZ_intensity_eq_zero`, and
   `modelingErrorTPE_of_derivZ_derivZZ_intensity_eq_zero` decompose $A_{zz}$ into its phase-aligned
   real and imaginary modeling-error components $M_{\mathrm{TPE}}$ and $M_{\mathrm{TIE}}$.

## Main declarations

* `Papers.arxiv_2406_14143.solvesWaveEqAt_timeHarmonic`
* `Papers.arxiv_2406_14143.helmholtz_paraxialAnsatz_eq`,
  `Papers.arxiv_2406_14143.solvesHelmholtzAt_paraxialAnsatz_iff`
* `Papers.arxiv_2406_14143.paraxial_approximation_error_eq`,
  `Papers.arxiv_2406_14143.norm_paraxial_error_le`
* `Papers.arxiv_2406_14143.intensityHat_eq_laplacian_sub_sq_grad`,
  `Papers.arxiv_2406_14143.intensityHat_const_mul`
* `Papers.arxiv_2406_14143.two_mul_I_mul_derivZ_polar`,
  `Papers.arxiv_2406_14143.laplacianXY_polar`,
  `Papers.arxiv_2406_14143.divXY_intensity_smul_gradient`,
  `Papers.arxiv_2406_14143.solvesParaxialHelmholtzAt_polar_iff`
* `Papers.arxiv_2406_14143.teague_poisson_iff_solvesTIEAt`,
  `Papers.arxiv_2406_14143.solvesTIEAt_iff_expanded`
* `Papers.arxiv_2406_14143.modelingErrorTPE`, `Papers.arxiv_2406_14143.modelingErrorTIE`,
  `Papers.arxiv_2406_14143.derivZZ_polar_eq`,
  `Papers.arxiv_2406_14143.modelingErrorTIE_of_derivZ_intensity_eq_zero`,
  `Papers.arxiv_2406_14143.modelingErrorTPE_of_derivZ_derivZZ_intensity_eq_zero`

## Source correspondence

- `\label{eq:poissontrick}`: `teague_poisson_iff_solvesTIEAt`
- `\label{eq:wave}`, `\label{eq:helmholtz}`:
  `solvesWaveEqAt_timeHarmonic`
- `\label{eq:paraxansatz}`, `\label{eq:Afull}`: `helmholtz_paraxialAnsatz_eq`,
  `solvesHelmholtzAt_paraxialAnsatz_iff`
- `\label{eq:parax1}`, `\label{eq:A}`: `paraxial_approximation_error_eq`,
  `norm_paraxial_error_le`
- `\label{eq:dervergleich}`: `two_mul_I_mul_derivZ_polar`
- `\label{eq:tietpe}`: `laplacianXY_polar`, `intensityHat_eq_laplacian_sub_sq_grad`
- `\label{eq:TIE}`, `\label{eq:TPE}`: `solvesParaxialHelmholtzAt_polar_iff`
- Section 2.3 ($M_{\mathrm{TPE}}$, $M_{\mathrm{TIE}}$): `modelingErrorTPE`, `modelingErrorTIE`,
  `derivZZ_polar_eq`, `modelingErrorTIE_of_derivZ_intensity_eq_zero`,
  `modelingErrorTPE_of_derivZ_derivZZ_intensity_eq_zero`

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_14143

open Complex Filter InnerProductSpace Laplacian Set Topology
open scoped ContDiff Gradient RealInnerProductSpace

/-! ### 1. Auxiliary Linear & Calculus Helpers -/

section Helpers

private def mulRightCLE (w : ℂ) (hw : w ≠ 0) : ℂ ≃L[ℝ] ℂ where
  toFun z := z * w
  invFun z := z * w⁻¹
  map_add' x y := add_mul x y w
  map_smul' r z := by simp [Complex.real_smul, mul_assoc]
  left_inv z := by simp [mul_assoc, mul_inv_cancel₀ hw]
  right_inv z := by simp [mul_assoc, inv_mul_cancel₀ hw]
  continuous_toFun := continuous_id.mul continuous_const
  continuous_invFun := continuous_id.mul continuous_const

private lemma mulRightCLE_apply (w : ℂ) (hw : w ≠ 0) (z : ℂ) :
    mulRightCLE w hw z = z * w := rfl

private lemma hasDerivAt_cexp_I_mul_real (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (c * s : ℝ)))
      (Complex.exp (Complex.I * (c * t : ℝ)) * (Complex.I * (c : ℂ))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * ((c * s : ℝ) : ℂ))
      (Complex.I * (c : ℂ)) t := by
    have hs : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    simpa [Complex.ofReal_mul, mul_assoc] using hs.const_mul (Complex.I * (c : ℂ))
  exact hlin.cexp

private lemma sqrt_mul_self_eq_rpow_three_halves {r : ℝ} (hr : 0 < r) :
    Real.sqrt r * r = r ^ (3 / 2 : ℝ) := by
  have hpow : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
  rw [hpow, Real.rpow_add hr, Real.rpow_one, Real.sqrt_eq_rpow]

private lemma contDiffAt_cexp_I_ofReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : E → ℝ} {x : E} {n : WithTop ℕ∞} (hψ : ContDiffAt ℝ n ψ x) :
    ContDiffAt ℝ n (fun y ↦ Complex.exp (Complex.I * (ψ y : ℂ))) x := by
  have hreal : ContDiffAt ℝ n (fun y ↦ (ψ y : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hψ
  exact (contDiffAt_const.mul hreal).cexp

private lemma hasFDerivAt_cexp_I_ofReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : E → ℝ} {y : E} (hψ : DifferentiableAt ℝ ψ y) :
    HasFDerivAt (fun w ↦ Complex.exp (Complex.I * (ψ w : ℂ)))
      ((Complex.I * Complex.exp (Complex.I * (ψ y : ℂ))) •
        (Complex.ofRealCLM.comp (fderiv ℝ ψ y))) y := by
  have hreal : HasFDerivAt (fun w ↦ (ψ w : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ ψ y)) y :=
    Complex.ofRealCLM.hasFDerivAt.comp y hψ.hasFDerivAt
  have harg : HasFDerivAt (fun w ↦ Complex.I * (ψ w : ℂ))
      (Complex.I • (Complex.ofRealCLM.comp (fderiv ℝ ψ y))) y :=
    hreal.const_mul Complex.I
  simpa [smul_smul, mul_comm] using harg.cexp

private lemma laplacian_sqrt_comp {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hfpos : 0 < f x) (hf : ContDiffAt ℝ 2 f x) :
    Δ (fun y ↦ Real.sqrt (f y)) x =
      Δ f x / (2 * Real.sqrt (f x)) - ‖∇ f x‖ ^ 2 / (4 * f x ^ (3 / 2 : ℝ)) := by
  have hchain : Δ (Real.sqrt ∘ f) x =
      deriv (deriv Real.sqrt) (f x) * ‖∇ f x‖ ^ 2 + deriv Real.sqrt (f x) * Δ f x :=
    (Real.contDiffAt_sqrt hfpos.ne').laplacian_comp hf
  have hd1 : deriv Real.sqrt (f x) = 1 / (2 * Real.sqrt (f x)) :=
    (Real.hasDerivAt_sqrt hfpos.ne').deriv
  have hd2 : deriv (deriv Real.sqrt) (f x) = -(1 / (4 * f x ^ (3 / 2 : ℝ))) := by
    have hev : deriv Real.sqrt =ᶠ[𝓝 (f x)] fun t ↦ (2 * Real.sqrt t)⁻¹ := by
      filter_upwards [Ioi_mem_nhds hfpos] with t ht
      simpa [one_div] using (Real.hasDerivAt_sqrt (ne_of_gt ht)).deriv
    have h2s : HasDerivAt (fun t ↦ 2 * Real.sqrt t)
        (2 * (1 / (2 * Real.sqrt (f x)))) (f x) :=
      (Real.hasDerivAt_sqrt hfpos.ne').const_mul 2
    have hinv := h2s.inv (by positivity : 2 * Real.sqrt (f x) ≠ 0)
    have hinv_deriv : deriv (fun t ↦ (2 * Real.sqrt t)⁻¹) (f x) =
        -(2 * (1 / (2 * Real.sqrt (f x)))) / (2 * Real.sqrt (f x)) ^ 2 := hinv.deriv
    rw [hev.deriv_eq, hinv_deriv, ← sqrt_mul_self_eq_rpow_three_halves hfpos]
    have hsqrt_ne : Real.sqrt (f x) ≠ 0 := (Real.sqrt_pos.mpr hfpos).ne'
    have hsq : Real.sqrt (f x) ^ 2 = f x := Real.sq_sqrt hfpos.le
    field_simp [hsqrt_ne]
    rw [hsq]
    ring
  change Δ (Real.sqrt ∘ f) x = _
  rw [hchain, hd1, hd2]
  ring

private lemma laplacian_cexp_I_ofReal {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hψ : ContDiffAt ℝ 2 ψ x) :
    Δ (fun y ↦ Complex.exp (Complex.I * (ψ y : ℂ))) x =
      Complex.exp (Complex.I * (ψ x : ℂ)) *
        (Complex.I * (Δ ψ x : ℂ) - ((‖∇ ψ x‖ ^ 2 : ℝ) : ℂ)) := by
  let e : EuclideanSpace ℝ (Fin 2) → ℂ := fun y ↦ Complex.exp (Complex.I * (ψ y : ℂ))
  have he : ContDiffAt ℝ 2 e x := contDiffAt_cexp_I_ofReal hψ
  have hψ_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ ψ y :=
    (hψ.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by simp)
  have hψx : DifferentiableAt ℝ ψ x := hψ_ev.self_of_nhds
  have hex : DifferentiableAt ℝ e x := he.differentiableAt (by norm_num)
  have hpart : ∀ i : Fin 2, partialXY i (partialXY i e) x =
      e x * (Complex.I * ((partialXY i (partialXY i ψ) x : ℝ) : ℂ) -
        ((partialXY i ψ x ^ 2 : ℝ) : ℂ)) := by
    intro i
    let dψi : EuclideanSpace ℝ (Fin 2) → ℝ := partialXY i ψ
    have hpi : DifferentiableAt ℝ dψi x :=
      (contDiffAt_partialXY hψ (m := 1) (by norm_num) i).differentiableAt (by norm_num)
    have hev : partialXY i e =ᶠ[𝓝 x]
        fun y ↦ (Complex.I * e y) * (dψi y : ℂ) := by
      filter_upwards [hψ_ev] with y hy
      rw [partialXY_apply, (hasFDerivAt_cexp_I_ofReal hy).fderiv]
      simp only [e, dψi, partialXY_apply, smul_apply,
        ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
      ring
    have hd_prod : HasFDerivAt (fun y ↦ (Complex.I * e y) * (dψi y : ℂ))
        ((Complex.I * e x) • (Complex.ofRealCLM.comp (fderiv ℝ dψi x)) +
          ((dψi x : ℂ) •
            ((Complex.I : ℂ) • (fderiv ℝ e x)))) x := by
      have h1 : HasFDerivAt (fun y ↦ Complex.I * e y)
          ((Complex.I : ℂ) • fderiv ℝ e x) x :=
        hex.hasFDerivAt.const_mul Complex.I
      have h2 : HasFDerivAt (fun y ↦ (dψi y : ℂ))
          (Complex.ofRealCLM.comp (fderiv ℝ dψi x)) x :=
        Complex.ofRealCLM.hasFDerivAt.comp x hpi.hasFDerivAt
      convert h1.fun_mul h2 using 1
    rw [partialXY_congr_nhds i hev, partialXY_apply, hd_prod.fderiv]
    have hfe : fderiv ℝ e x (EuclideanSpace.single i 1) =
        Complex.I * e x * (dψi x : ℂ) := by
      rw [(hasFDerivAt_cexp_I_ofReal hψx).fderiv]
      simp only [e, dψi, partialXY_apply, smul_apply,
        ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
      ring
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, hfe]
    change (Complex.I * e x) * (partialXY (F := ℝ) i dψi x : ℂ) +
      (dψi x : ℂ) * (Complex.I * (Complex.I * e x * (dψi x : ℂ))) = _
    dsimp only [dψi]
    have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
    push_cast
    linear_combination (e x * ((partialXY (F := ℝ) i ψ x : ℝ) : ℂ) ^ 2) * hI2
  have hgrad_sq : partialXY 0 ψ x ^ 2 + partialXY 1 ψ x ^ 2 = ‖∇ ψ x‖ ^ 2 := by
    have hsum := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_sq_inner_left (∇ ψ x)
    rw [Fin.sum_univ_two] at hsum
    simpa [EuclideanSpace.basisFun_apply, inner_gradient_left, partialXY_apply] using hsum
  rw [laplacian_eq_sum_partialXY he, hpart 0, hpart 1, laplacian_eq_sum_partialXY hψ, ← hgrad_sq]
  push_cast
  ring

private lemma hasDerivAt_polarWave
    {I φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hIpos : 0 < I x s) (hIs : DifferentiableAt ℝ (I x) s)
    (hφs : DifferentiableAt ℝ (φ x) s) :
    HasDerivAt (polarWave I φ x)
      (Complex.exp (Complex.I * (φ x s : ℂ)) *
        (((deriv (I x) s / (2 * Real.sqrt (I x s)) : ℝ) : ℂ) +
          Complex.I * ((Real.sqrt (I x s) * deriv (φ x) s : ℝ) : ℂ))) s := by
  have hfun : polarWave I φ x =
      fun t ↦ (Real.sqrt (I x t) : ℂ) * Complex.exp (Complex.I * (φ x t : ℂ)) := by
    ext t
    rw [polarWave_def]
  rw [hfun]
  have hr : HasDerivAt (fun t ↦ (Real.sqrt (I x t) : ℂ))
      ((deriv (I x) s / (2 * Real.sqrt (I x s)) : ℝ) : ℂ) s :=
    (hIs.hasDerivAt.sqrt hIpos.ne').ofReal_comp
  have hφc : HasDerivAt (fun t ↦ (φ x t : ℂ)) ((deriv (φ x) s : ℝ) : ℂ) s :=
    hφs.hasDerivAt.ofReal_comp
  have hexp : HasDerivAt (fun t ↦ Complex.exp (Complex.I * (φ x t : ℂ)))
      (Complex.exp (Complex.I * (φ x s : ℂ)) * (Complex.I * ((deriv (φ x) s : ℝ) : ℂ))) s :=
    (hφc.const_mul Complex.I).cexp
  convert hr.mul hexp using 1
  push_cast
  ring

end Helpers

/-! ### 2. Wave Equation to Helmholtz Equation -/

section WaveToHelmholtz

/-- A monochromatic wave `timeHarmonicWave ω₀ u₀` solves the scalar wave equation
$\frac{n^2}{c^2} u_{tt} - \Delta u = 0$ at `(p, t)` whenever `c ≠ 0`, `k = n * ω₀ / c`, and `u₀`
solves the Helmholtz equation $\Delta u_0 + k^2 u_0 = 0$ at `p`. -/
theorem solvesWaveEqAt_timeHarmonic {n c ω₀ k : ℝ} {u₀ : EuclideanSpace ℝ (Fin 3) → ℂ}
    {p : EuclideanSpace ℝ (Fin 3)} (t : ℝ) (hc : c ≠ 0) (hk : k = n * ω₀ / c)
    (hu : SolvesHelmholtzAt k u₀ p) :
    SolvesWaveEqAt n c (timeHarmonicWave ω₀ u₀) p t := by
  rw [solvesWaveEqAt_iff]
  rw [solvesHelmholtzAt_iff] at hu
  set w : ℂ := Complex.exp (Complex.I * (ω₀ * t : ℝ))
  have hw : w ≠ 0 := Complex.exp_ne_zero _
  have hlap : Δ (fun q ↦ timeHarmonicWave ω₀ u₀ q t) p = Δ u₀ p * w := by
    have hfun : (fun q ↦ timeHarmonicWave ω₀ u₀ q t) = mulRightCLE w hw ∘ u₀ := by
      ext q
      simp [timeHarmonicWave_def, mulRightCLE_apply, w]
    rw [hfun, laplacian_CLE_comp_left, Function.comp_apply, mulRightCLE_apply]
  have hderiv1 : ∀ s : ℝ, deriv (timeHarmonicWave ω₀ u₀ p) s =
      (u₀ p * (Complex.I * (ω₀ : ℂ))) * Complex.exp (Complex.I * (ω₀ * s : ℝ)) := by
    intro s
    have hfun : timeHarmonicWave ω₀ u₀ p =
        fun r ↦ u₀ p * Complex.exp (Complex.I * (ω₀ * r : ℝ)) := by
      ext r
      rw [timeHarmonicWave_def]
    rw [hfun, ((hasDerivAt_cexp_I_mul_real ω₀ s).const_mul (u₀ p)).deriv]
    ring
  have hderiv2 : deriv (fun s ↦ deriv (timeHarmonicWave ω₀ u₀ p) s) t =
      -((ω₀ ^ 2 : ℝ) : ℂ) * u₀ p * w := by
    have hfun : (fun s ↦ deriv (timeHarmonicWave ω₀ u₀ p) s) =
        fun s ↦ (u₀ p * (Complex.I * (ω₀ : ℂ))) * Complex.exp (Complex.I * (ω₀ * s : ℝ)) :=
      funext hderiv1
    rw [hfun, ((hasDerivAt_cexp_I_mul_real ω₀ t).const_mul (u₀ p * (Complex.I * (ω₀ : ℂ)))).deriv]
    dsimp only [w]
    rw [Complex.ofReal_mul, ← mul_assoc]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hderiv2, hlap]
  have hk_sq : ((n ^ 2 / c ^ 2 : ℝ) : ℂ) * ((ω₀ ^ 2 : ℝ) : ℂ) = ((k ^ 2 : ℝ) : ℂ) := by
    rw [hk]
    have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
    push_cast
    field_simp [hcC]
  calc
    ((n ^ 2 / c ^ 2 : ℝ) : ℂ) * (-((ω₀ ^ 2 : ℝ) : ℂ) * u₀ p * w) - Δ u₀ p * w
      = -(Δ u₀ p + (((n ^ 2 / c ^ 2 : ℝ) : ℂ) * ((ω₀ ^ 2 : ℝ) : ℂ)) * u₀ p) * w := by ring
    _ = -(Δ u₀ p + ((k ^ 2 : ℝ) : ℂ) * u₀ p) * w := by rw [hk_sq]
    _ = 0 := by rw [hu, neg_zero, zero_mul]

end WaveToHelmholtz

/-! ### 3. Paraxial Ansatz and Reduced Helmholtz Equation -/

section ParaxialReduction

/-- Exact Helmholtz identity for the paraxial ansatz $u_0(\vx, z) = A(\vx, z) e^{-ikz}$:
$$\Delta u_0 + k^2 u_0 = e^{-ikz} (\Delta_{\vx} A + A_{zz} - 2 i k A_z).$$ -/
theorem helmholtz_paraxialAnsatz_eq {k : ℝ} {A : EuclideanSpace ℝ (Fin 2) → ℝ → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (hA : ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ A q.1 q.2) (x, z)) :
    Δ (paraxialAnsatz k A) (joinSpace3 x z) +
        ((k ^ 2 : ℝ) : ℂ) * paraxialAnsatz k A (joinSpace3 x z) =
      Complex.exp (-Complex.I * (k * z : ℝ)) *
        (Δ (fun y ↦ A y z) x + derivZZ A x z - 2 * Complex.I * (k : ℂ) * derivZ A x z) := by
  have hu_reg : ContDiffAt ℝ 2 (paraxialAnsatz k A) (joinSpace3 x z) := by
    have hfun : paraxialAnsatz k A =
        fun p ↦ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ A q.1 q.2) (joinSpace3Equiv.symm p) *
          Complex.exp (Complex.I * ((-(k * p 2) : ℝ) : ℂ)) := by
      ext p
      rw [paraxialAnsatz_def, joinSpace3Equiv_symm_apply]
      congr 2
      push_cast
      ring
    rw [hfun]
    have hAcomp : ContDiffAt ℝ 2
        (fun p ↦ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ A q.1 q.2) (joinSpace3Equiv.symm p))
        (joinSpace3 x z) := by
      have heq : joinSpace3Equiv.symm (joinSpace3 x z) = (x, z) := by simp
      exact (heq ▸ hA).comp (joinSpace3 x z) joinSpace3Equiv.symm.contDiff.contDiffAt
    have hcoord : ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin 3) ↦ -(k * p 2))
        (joinSpace3 x z) :=
      (contDiffAt_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) 2).contDiff.contDiffAt (x := joinSpace3 x z))).neg
    exact hAcomp.mul (contDiffAt_cexp_I_ofReal hcoord)
  have hxy : Δ (fun y ↦ paraxialAnsatz k A (joinSpace3 y z)) x =
      Δ (fun y ↦ A y z) x * Complex.exp (-Complex.I * (k * z : ℝ)) := by
    set w : ℂ := Complex.exp (-Complex.I * (k * z : ℝ))
    have hw : w ≠ 0 := Complex.exp_ne_zero _
    have hfun : (fun y ↦ paraxialAnsatz k A (joinSpace3 y z)) =
        mulRightCLE w hw ∘ (fun y ↦ A y z) := by
      ext y
      rw [paraxialAnsatz_joinSpace3, Function.comp_apply, mulRightCLE_apply]
    rw [hfun, laplacian_CLE_comp_left, Function.comp_apply, mulRightCLE_apply]
  have ha : ContDiffAt ℝ 2 (A x) z :=
    hA.comp z (contDiffAt_const.prodMk contDiffAt_id)
  have ha_ev : ∀ᶠ s in 𝓝 z, DifferentiableAt ℝ (A x) s :=
    (ha.eventually (by simp)).mono fun _ hs ↦ hs.differentiableAt (by simp)
  have ha' : DifferentiableAt ℝ (deriv (A x)) z :=
    (ha.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hexp_deriv : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ Complex.exp (-Complex.I * (k * t : ℝ)))
      (Complex.exp (-Complex.I * (k * s : ℝ)) * (-Complex.I * (k : ℂ))) s := by
    intro s
    have hfn : (fun t : ℝ ↦ Complex.exp (-Complex.I * (k * t : ℝ))) =
        fun t : ℝ ↦ Complex.exp (Complex.I * ((-k * t : ℝ) : ℂ)) := by
      ext t
      congr 1
      push_cast
      ring
    rw [hfn]
    convert hasDerivAt_cexp_I_mul_real (-k) s using 1
    congr 1
    · congr 1
      push_cast
      ring
    · push_cast
      ring
  have hderiv1 : (fun s ↦ deriv (fun t ↦ paraxialAnsatz k A (joinSpace3 x t)) s) =ᶠ[𝓝 z]
      fun s ↦ (deriv (A x) s + A x s * (-Complex.I * (k : ℂ))) *
        Complex.exp (-Complex.I * (k * s : ℝ)) := by
    filter_upwards [ha_ev] with s hs
    have hfun : (fun t ↦ paraxialAnsatz k A (joinSpace3 x t)) =
        fun t ↦ A x t * Complex.exp (-Complex.I * (k * t : ℝ)) := by
      ext t
      rw [paraxialAnsatz_joinSpace3]
    rw [hfun, (hs.hasDerivAt.fun_mul (hexp_deriv s)).deriv]
    ring
  have hzz : deriv (fun s ↦ deriv (fun t ↦ paraxialAnsatz k A (joinSpace3 x t)) s) z =
      (derivZZ A x z - 2 * Complex.I * (k : ℂ) * derivZ A x z - ((k ^ 2 : ℝ) : ℂ) * A x z) *
        Complex.exp (-Complex.I * (k * z : ℝ)) := by
    have hprod : HasDerivAt
        (fun s ↦ (deriv (A x) s + A x s * (-Complex.I * (k : ℂ))) *
          Complex.exp (-Complex.I * (k * s : ℝ)))
        (((deriv (deriv (A x)) z + deriv (A x) z * (-Complex.I * (k : ℂ))) *
            Complex.exp (-Complex.I * (k * z : ℝ))) +
          (deriv (A x) z + A x z * (-Complex.I * (k : ℂ))) *
            (Complex.exp (-Complex.I * (k * z : ℝ)) * (-Complex.I * (k : ℂ)))) z :=
      (ha'.hasDerivAt.add (ha_ev.self_of_nhds.hasDerivAt.mul_const (-Complex.I * (k : ℂ)))).fun_mul
        (hexp_deriv z)
    rw [hderiv1.deriv_eq, hprod.deriv, ← derivZ_apply, ← derivZZ_apply]
    rw [Complex.ofReal_mul, ← mul_assoc]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [laplacian_joinSpace3 hu_reg, hxy, hzz, paraxialAnsatz_joinSpace3]
  ring

/-- The paraxial ansatz `paraxialAnsatz k A` solves the Helmholtz equation at `joinSpace3 x z`
if and only if `A` satisfies the exact reduced paraxial equation `SolvesFullParaxialAt k A x z`. -/
theorem solvesHelmholtzAt_paraxialAnsatz_iff {k : ℝ}
    {A : EuclideanSpace ℝ (Fin 2) → ℝ → ℂ} {x : EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (hA : ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ A q.1 q.2) (x, z)) :
    SolvesHelmholtzAt k (paraxialAnsatz k A) (joinSpace3 x z) ↔
      SolvesFullParaxialAt k A x z := by
  rw [solvesHelmholtzAt_iff, helmholtz_paraxialAnsatz_eq hA, mul_eq_zero,
    or_iff_right (Complex.exp_ne_zero _), solvesFullParaxialAt_iff]

/-- Exact residual of the paraxial Helmholtz operator for a solution of `SolvesFullParaxialAt`:
$\Delta_{\vx} A - 2 i k A_z = -A_{zz}$. -/
theorem paraxial_approximation_error_eq {k : ℝ} {A : EuclideanSpace ℝ (Fin 2) → ℝ → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} {z : ℝ} (hfull : SolvesFullParaxialAt k A x z) :
    Δ (fun y ↦ A y z) x - 2 * Complex.I * (k : ℂ) * derivZ A x z = -derivZZ A x z := by
  rw [solvesFullParaxialAt_iff] at hfull
  linear_combination hfull

/-- Quantitative paraxial error bound: if `A` satisfies the exact reduced paraxial equation and
$\|A_z\| \le \delta_1 |k| \|A\|$, $\|A_{zz}\| \le \delta_2 |k| \|A_z\|$ with $\delta_2 \ge 0$,
then $\|\Delta_{\vx} A - 2 i k A_z\| \le \delta_1 \delta_2 |k|^2 \|A\|$. -/
theorem norm_paraxial_error_le {k δ₁ δ₂ : ℝ} {A : EuclideanSpace ℝ (Fin 2) → ℝ → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} {z : ℝ} (hfull : SolvesFullParaxialAt k A x z)
    (hδ₂ : 0 ≤ δ₂) (h₁ : ‖derivZ A x z‖ ≤ δ₁ * |k| * ‖A x z‖)
    (h₂ : ‖derivZZ A x z‖ ≤ δ₂ * |k| * ‖derivZ A x z‖) :
    ‖Δ (fun y ↦ A y z) x - 2 * Complex.I * (k : ℂ) * derivZ A x z‖ ≤
      δ₁ * δ₂ * |k| ^ 2 * ‖A x z‖ := by
  rw [paraxial_approximation_error_eq hfull, norm_neg]
  calc
    ‖derivZZ A x z‖ ≤ δ₂ * |k| * ‖derivZ A x z‖ := h₂
    _ ≤ δ₂ * |k| * (δ₁ * |k| * ‖A x z‖) :=
      mul_le_mul_of_nonneg_left h₁ (mul_nonneg hδ₂ (abs_nonneg k))
    _ = δ₁ * δ₂ * |k| ^ 2 * ‖A x z‖ := by ring

end ParaxialReduction

/-! ### 4. Normalized Amplitude Laplacian and Polar Derivatives -/

section PolarDerivatives

/-- Expanded formula for $\hat{I} = \frac{\Delta_{\vx} \sqrt{I}}{\sqrt{I}}$ when $I(\vx, z) > 0$:
$$\hat{I} = \frac{\Delta_{\vx} I}{2 I} - \frac{\|\nabla_{\vx} I\|^2}{4 I^2}.$$ -/
theorem intensityHat_eq_laplacian_sub_sq_grad {I : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {z : ℝ} (hIpos : 0 < I x z)
    (hI : ContDiffAt ℝ 2 (fun y ↦ I y z) x) :
    intensityHat I x z =
      Δ (fun y ↦ I y z) x / (2 * I x z) - ‖∇ (fun y ↦ I y z) x‖ ^ 2 / (4 * I x z ^ 2) := by
  rw [intensityHat_def, laplacian_sqrt_comp hIpos hI,
    ← sqrt_mul_self_eq_rpow_three_halves hIpos]
  have hsqrt_ne : Real.sqrt (I x z) ≠ 0 := (Real.sqrt_pos.mpr hIpos).ne'
  have hI_ne : I x z ≠ 0 := hIpos.ne'
  field_simp [hsqrt_ne, hI_ne]
  rw [Real.sq_sqrt hIpos.le]

/-- Scale invariance of $\hat{I}$ under positive constant rescaling of the intensity:
$\widehat{c I} = \hat{I}$ for $c > 0$. -/
theorem intensityHat_const_mul {c : ℝ} (hc : 0 < c)
    (I : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    intensityHat (fun y s ↦ c * I y s) x z = intensityHat I x z := by
  have ha : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  let l : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 (Real.sqrt c) ha)
  have hfun : (fun y ↦ Real.sqrt (c * I y z)) = l ∘ (fun y ↦ Real.sqrt (I y z)) := by
    ext y
    simp [l, Real.sqrt_mul hc.le]
  rw [intensityHat_def, hfun, laplacian_CLE_comp_left, Function.comp_apply,
    Real.sqrt_mul hc.le, intensityHat_def]
  simp [l, mul_div_mul_left _ _ ha]

/-- Longitudinal derivative term $2 i k A_z$ in polar coordinates $A = \sqrt{I} e^{i\phi}$
($I > 0$):
$$2 i k A_z = k e^{i\phi} \left( -2 \sqrt{I} \phi_z + i \frac{I_z}{\sqrt{I}} \right).$$ -/
theorem two_mul_I_mul_derivZ_polar (k : ℝ) {I φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {z : ℝ} (hIpos : 0 < I x z)
    (hIz : DifferentiableAt ℝ (I x) z) (hφz : DifferentiableAt ℝ (φ x) z) :
    2 * Complex.I * (k : ℂ) * derivZ (polarWave I φ) x z =
      (k : ℂ) * Complex.exp (Complex.I * (φ x z : ℂ)) *
        (((-2 * Real.sqrt (I x z) * derivZ φ x z : ℝ) : ℂ) +
          Complex.I * ((derivZ I x z / Real.sqrt (I x z) : ℝ) : ℂ)) := by
  rw [derivZ_apply, (hasDerivAt_polarWave hIpos hIz hφz).deriv, ← derivZ_apply, ← derivZ_apply]
  have hI2 : (Complex.I : ℂ) * Complex.I = -1 := Complex.I_mul_I
  push_cast
  linear_combination (2 * (k : ℂ) * Complex.exp (Complex.I * (φ x z : ℂ)) *
    (Real.sqrt (I x z) : ℂ) * ((derivZ φ x z : ℝ) : ℂ)) * hI2

/-- Transverse Laplacian $\Delta_{\vx} A$ in polar coordinates $A = \sqrt{I} e^{i\phi}$ ($I > 0$):
$$\Delta_{\vx} A = e^{i\phi}\left(-\frac{\|\nabla_{\vx} I\|^2}{4 I^{3/2}} +
\frac{\Delta_{\vx} I}{2\sqrt{I}} - \sqrt{I}\|\nabla_{\vx} \phi\|^2 +
i\sqrt{I}\Delta_{\vx}\phi + i \frac{\nabla_{\vx} I \cdot \nabla_{\vx} \phi}{\sqrt{I}}\right).$$ -/
theorem laplacianXY_polar {I φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {z : ℝ} (hIpos : 0 < I x z)
    (hI : ContDiffAt ℝ 2 (fun y ↦ I y z) x) (hφ : ContDiffAt ℝ 2 (fun y ↦ φ y z) x) :
    Δ (fun y ↦ polarWave I φ y z) x =
      Complex.exp (Complex.I * (φ x z : ℂ)) *
        (((-‖∇ (fun y ↦ I y z) x‖ ^ 2 / (4 * I x z ^ (3 / 2 : ℝ)) +
            Δ (fun y ↦ I y z) x / (2 * Real.sqrt (I x z)) -
            Real.sqrt (I x z) * ‖∇ (fun y ↦ φ y z) x‖ ^ 2 : ℝ) : ℂ) +
          Complex.I * ((Real.sqrt (I x z) * Δ (fun y ↦ φ y z) x +
            ⟪∇ (fun y ↦ I y z) x, ∇ (fun y ↦ φ y z) x⟫_ℝ / Real.sqrt (I x z) : ℝ) : ℂ)) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ Real.sqrt (I y z)
  let g : EuclideanSpace ℝ (Fin 2) → ℂ := fun y ↦ Complex.exp (Complex.I * (φ y z : ℂ))
  have hf : ContDiffAt ℝ 2 f x := hI.sqrt hIpos.ne'
  have hg : ContDiffAt ℝ 2 g x := contDiffAt_cexp_I_ofReal hφ
  have hfun : (fun y ↦ polarWave I φ y z) = fun y ↦ f y • g y := by
    ext y
    rw [polarWave_def, Complex.real_smul]
  have hgrad_f : ∇ f x = (1 / (2 * Real.sqrt (I x z))) • ∇ (fun y ↦ I y z) x :=
    ((Real.hasDerivAt_sqrt hIpos.ne').comp_hasGradientAt (g := fun y ↦ I y z)
      ((hI.differentiableAt (by norm_num)).hasGradientAt)).gradient
  have hfderiv_g : fderiv ℝ g x (∇ f x) =
      Complex.I * g x *
        ((⟪∇ (fun y ↦ I y z) x, ∇ (fun y ↦ φ y z) x⟫_ℝ / (2 * Real.sqrt (I x z)) : ℝ) : ℂ) := by
    rw [(hasFDerivAt_cexp_I_ofReal (hφ.differentiableAt (by norm_num))).fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, hgrad_f, map_smul, smul_eq_mul, Complex.real_smul]
    rw [real_inner_comm, inner_gradient_left]
    push_cast
    ring
  rw [hfun, hf.laplacian_fun_smul hg, laplacian_sqrt_comp hIpos hI, laplacian_cexp_I_ofReal hφ,
    hfderiv_g]
  simp only [f, g, Complex.real_smul]
  push_cast
  ring

end PolarDerivatives

/-! ### 5. Equivalence with TIE/TPE and Teague's Trick -/

section EquivalenceAndTeague

/-- Product expansion of the TIE divergence term:
$\nabla_{\vx} \cdot (I \nabla_{\vx} \phi) = I \Delta_{\vx} \phi +
\nabla_{\vx} I \cdot \nabla_{\vx} \phi$. -/
theorem divXY_intensity_smul_gradient {I φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (hI : DifferentiableAt ℝ (fun y ↦ I y z) x)
    (hφ : ContDiffAt ℝ 2 (fun y ↦ φ y z) x) :
    divXY (fun y ↦ I y z • ∇ (fun w ↦ φ w z) y) x =
      I x z * Δ (fun y ↦ φ y z) x + ⟪∇ (fun y ↦ I y z) x, ∇ (fun y ↦ φ y z) x⟫_ℝ := by
  have hgrad_diff : DifferentiableAt ℝ (∇ (fun w ↦ φ w z)) x :=
    (hφ.gradient_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [divXY_smul hI hgrad_diff, divXY_gradient_eq_laplacian hφ]

/-- Expanded form of the TIE predicate under regularity on $I$ and $\phi$:
`SolvesTIEAt k I φ x z` iff
$I \Delta_{\vx}\phi + \nabla_{\vx} I \cdot \nabla_{\vx} \phi = k I_z$. -/
theorem solvesTIEAt_iff_expanded (k : ℝ) {I φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (hI : DifferentiableAt ℝ (fun y ↦ I y z) x)
    (hφ : ContDiffAt ℝ 2 (fun y ↦ φ y z) x) :
    SolvesTIEAt k I φ x z ↔
      I x z * Δ (fun y ↦ φ y z) x + ⟪∇ (fun y ↦ I y z) x, ∇ (fun y ↦ φ y z) x⟫_ℝ =
        k * derivZ I x z := by
  rw [solvesTIEAt_iff, divXY_intensity_smul_gradient hI hφ]

/-- Equivalence between the paraxial Helmholtz equation for $A = \sqrt{I} e^{i\phi}$ ($I > 0$)
and the simultaneous system consisting of the Transport of Intensity Equation (TIE) and the
Transport of Phase Equation (TPE). -/
theorem solvesParaxialHelmholtzAt_polar_iff (k : ℝ)
    {I φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (hIpos : 0 < I x z)
    (hIxy : ContDiffAt ℝ 2 (fun y ↦ I y z) x) (hφxy : ContDiffAt ℝ 2 (fun y ↦ φ y z) x)
    (hIz : DifferentiableAt ℝ (I x) z) (hφz : DifferentiableAt ℝ (φ x) z) :
    SolvesParaxialHelmholtzAt k (polarWave I φ) x z ↔
      SolvesTIEAt k I φ x z ∧ SolvesTPEAt k I φ x z := by
  rw [solvesParaxialHelmholtzAt_iff, laplacianXY_polar hIpos hIxy hφxy,
    two_mul_I_mul_derivZ_polar k hIpos hIz hφz]
  set rePart : ℝ :=
    -‖∇ (fun y ↦ I y z) x‖ ^ 2 / (4 * I x z ^ (3 / 2 : ℝ)) +
      Δ (fun y ↦ I y z) x / (2 * Real.sqrt (I x z)) -
      Real.sqrt (I x z) * ‖∇ (fun y ↦ φ y z) x‖ ^ 2 +
      2 * k * Real.sqrt (I x z) * derivZ φ x z
  set imPart : ℝ :=
    Real.sqrt (I x z) * Δ (fun y ↦ φ y z) x +
      ⟪∇ (fun y ↦ I y z) x, ∇ (fun y ↦ φ y z) x⟫_ℝ / Real.sqrt (I x z) -
      k * derivZ I x z / Real.sqrt (I x z)
  have hsplit :
      Complex.exp (Complex.I * (φ x z : ℂ)) *
          (((-‖∇ (fun y ↦ I y z) x‖ ^ 2 / (4 * I x z ^ (3 / 2 : ℝ)) +
              Δ (fun y ↦ I y z) x / (2 * Real.sqrt (I x z)) -
              Real.sqrt (I x z) * ‖∇ (fun y ↦ φ y z) x‖ ^ 2 : ℝ) : ℂ) +
            Complex.I * ((Real.sqrt (I x z) * Δ (fun y ↦ φ y z) x +
              ⟪∇ (fun y ↦ I y z) x, ∇ (fun y ↦ φ y z) x⟫_ℝ / Real.sqrt (I x z) : ℝ) : ℂ)) -
        (k : ℂ) * Complex.exp (Complex.I * (φ x z : ℂ)) *
          (((-2 * Real.sqrt (I x z) * derivZ φ x z : ℝ) : ℂ) +
            Complex.I * ((derivZ I x z / Real.sqrt (I x z) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (φ x z : ℂ)) * ((rePart : ℂ) + Complex.I * (imPart : ℂ)) := by
    simp only [rePart, imPart]
    push_cast
    ring
  rw [hsplit, mul_eq_zero, or_iff_right (Complex.exp_ne_zero _)]
  have hcmplx : (rePart : ℂ) + Complex.I * (imPart : ℂ) = 0 ↔ rePart = 0 ∧ imPart = 0 := by
    rw [Complex.ext_iff]
    simp
  have hsqrt_pos : 0 < Real.sqrt (I x z) := Real.sqrt_pos.mpr hIpos
  have hsqrt_ne : Real.sqrt (I x z) ≠ 0 := hsqrt_pos.ne'
  have him : imPart = 0 ↔ SolvesTIEAt k I φ x z := by
    rw [solvesTIEAt_iff_expanded k (hIxy.differentiableAt (by norm_num)) hφxy]
    have him_eq : imPart * Real.sqrt (I x z) =
        I x z * Δ (fun y ↦ φ y z) x +
          ⟪∇ (fun y ↦ I y z) x, ∇ (fun y ↦ φ y z) x⟫_ℝ - k * derivZ I x z := by
      simp only [imPart]
      field_simp [hsqrt_ne]
      rw [Real.sq_sqrt hIpos.le]
      ring
    rw [← mul_eq_zero_iff_right hsqrt_ne, him_eq, sub_eq_zero]
  have hre : rePart = 0 ↔ SolvesTPEAt k I φ x z := by
    rw [solvesTPEAt_iff, intensityHat_eq_laplacian_sub_sq_grad hIpos hIxy]
    have hre_eq : rePart =
        Real.sqrt (I x z) *
          (2 * k * derivZ φ x z - ‖∇ (fun y ↦ φ y z) x‖ ^ 2 +
            (Δ (fun y ↦ I y z) x / (2 * I x z) -
              ‖∇ (fun y ↦ I y z) x‖ ^ 2 / (4 * I x z ^ 2))) := by
      simp only [rePart]
      rw [← sqrt_mul_self_eq_rpow_three_halves hIpos]
      have hI_ne : I x z ≠ 0 := hIpos.ne'
      field_simp [hsqrt_ne, hI_ne]
      rw [Real.sq_sqrt hIpos.le]
      ring
    rw [hre_eq, mul_eq_zero, or_iff_right hsqrt_ne]
    constructor <;> intro h <;> linarith
  rw [hcmplx, hre, him, and_comm]

/-- Teague's Poisson trick: if $\nabla_{\vx} \psi = I \nabla_{\vx} \phi$ holds on a neighborhood
of `x` and $\psi(\cdot, z)$ is $C^2$ at `x`, then Teague's auxiliary Poisson equation
$\Delta_{\vx} \psi = k I_z$ is equivalent to the TIE at `(x, z)`. -/
theorem teague_poisson_iff_solvesTIEAt (k : ℝ)
    {I φ ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (hgrad : ∀ᶠ y in 𝓝 x, ∇ (fun w ↦ ψ w z) y = I y z • ∇ (fun w ↦ φ w z) y)
    (hψ : ContDiffAt ℝ 2 (fun y ↦ ψ y z) x) :
    SolvesTeaguePoissonAt k I ψ x z ↔ SolvesTIEAt k I φ x z := by
  rw [solvesTeaguePoissonAt_iff, solvesTIEAt_iff, ← divXY_gradient_eq_laplacian hψ,
    divXY_def, Filter.EventuallyEq.fderiv_eq hgrad, ← divXY_def]

/-- Teague's second Poisson equation: when $I > 0$ and
$\nabla_{\vx} \psi = I \nabla_{\vx} \phi$ holds on a neighborhood of `x` with $\phi(\cdot, z)$
$C^2$ at `x`, recovering $\phi$ from $\psi$ satisfies
$\Delta_{\vx} \phi = \nabla_{\vx} \cdot \bigl(\frac{1}{I} \nabla_{\vx} \psi\bigr)$. -/
theorem teague_second_poisson_eq
    {I φ ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (hIpos : ∀ᶠ y in 𝓝 x, I y z ≠ 0)
    (hgrad : ∀ᶠ y in 𝓝 x, ∇ (fun w ↦ ψ w z) y = I y z • ∇ (fun w ↦ φ w z) y)
    (hφ : ContDiffAt ℝ 2 (fun y ↦ φ y z) x) :
    Δ (fun y ↦ φ y z) x = divXY (fun y ↦ (I y z)⁻¹ • ∇ (fun w ↦ ψ w z) y) x := by
  have hev : (fun y ↦ (I y z)⁻¹ • ∇ (fun w ↦ ψ w z) y) =ᶠ[𝓝 x] ∇ (fun y ↦ φ y z) := by
    filter_upwards [hIpos, hgrad] with y hyI hyG
    rw [hyG, inv_smul_smul₀ hyI]
  rw [divXY_def, Filter.EventuallyEq.fderiv_eq hev, ← divXY_def, divXY_gradient_eq_laplacian hφ]

end EquivalenceAndTeague

/-! ### 6. Second-Order Modeling Errors of the TIE and TPE -/

section ModelingErrors

/-- Modeling error $M_{\mathrm{TPE}} = -\frac{I_z^2}{4 I^{3/2}} + \frac{I_{zz}}{2\sqrt{I}} -
\sqrt{I} \phi_z^2$ omitted from the TPE in the paraxial approximation.
Outside `{I > 0}`, division by zero is totalized to `0`; callers require `0 < I x z`. -/
def modelingErrorTPE (I φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : ℝ :=
  -(derivZ I x z ^ 2) / (4 * I x z ^ (3 / 2 : ℝ)) +
    derivZZ I x z / (2 * Real.sqrt (I x z)) -
    Real.sqrt (I x z) * derivZ φ x z ^ 2

theorem modelingErrorTPE_def (I φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    modelingErrorTPE I φ x z =
      -(derivZ I x z ^ 2) / (4 * I x z ^ (3 / 2 : ℝ)) +
        derivZZ I x z / (2 * Real.sqrt (I x z)) -
        Real.sqrt (I x z) * derivZ φ x z ^ 2 := rfl

/-- Modeling error $M_{\mathrm{TIE}} = \frac{I_z}{\sqrt{I}} \phi_z + \sqrt{I} \phi_{zz}$
omitted from the TIE in the paraxial approximation.
Outside `{I > 0}`, division by zero is totalized to `0`; callers require `0 < I x z`. -/
def modelingErrorTIE (I φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : ℝ :=
  derivZ I x z / Real.sqrt (I x z) * derivZ φ x z + Real.sqrt (I x z) * derivZZ φ x z

theorem modelingErrorTIE_def (I φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    modelingErrorTIE I φ x z =
      derivZ I x z / Real.sqrt (I x z) * derivZ φ x z +
        Real.sqrt (I x z) * derivZZ φ x z := rfl

/-- Exact second longitudinal derivative decomposition for $A = \sqrt{I} e^{i\phi}$ ($I > 0$):
$$A_{zz} = e^{i\phi} (M_{\mathrm{TPE}} + i M_{\mathrm{TIE}}).$$ -/
theorem derivZZ_polar_eq {I φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {z : ℝ} (hIpos : 0 < I x z)
    (hI : ContDiffAt ℝ 2 (I x) z) (hφ : ContDiffAt ℝ 2 (φ x) z) :
    derivZZ (polarWave I φ) x z =
      Complex.exp (Complex.I * (φ x z : ℂ)) *
        ((modelingErrorTPE I φ x z : ℂ) + Complex.I * (modelingErrorTIE I φ x z : ℂ)) := by
  have hI_cont : ContinuousAt (I x) z := hI.continuousAt
  have hIpos_ev : ∀ᶠ s in 𝓝 z, 0 < I x s := hI_cont.eventually (Ioi_mem_nhds hIpos)
  have hI_ev : ∀ᶠ s in 𝓝 z, DifferentiableAt ℝ (I x) s :=
    (hI.eventually (by simp)).mono fun _ hs ↦ hs.differentiableAt (by simp)
  have hφ_ev : ∀ᶠ s in 𝓝 z, DifferentiableAt ℝ (φ x) s :=
    (hφ.eventually (by simp)).mono fun _ hs ↦ hs.differentiableAt (by simp)
  have hderiv1 : deriv (polarWave I φ x) =ᶠ[𝓝 z]
      fun s ↦ Complex.exp (Complex.I * (φ x s : ℂ)) *
        (((deriv (I x) s / (2 * Real.sqrt (I x s)) : ℝ) : ℂ) +
          Complex.I * ((Real.sqrt (I x s) * deriv (φ x) s : ℝ) : ℂ)) := by
    filter_upwards [hIpos_ev, hI_ev, hφ_ev] with s hpos hsI hsφ
    exact (hasDerivAt_polarWave hpos hsI hsφ).deriv
  have hIz' : DifferentiableAt ℝ (deriv (I x)) z :=
    (hI.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hφz' : DifferentiableAt ℝ (deriv (φ x)) z :=
    (hφ.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hIz : DifferentiableAt ℝ (I x) z := hI_ev.self_of_nhds
  have hφz : DifferentiableAt ℝ (φ x) z := hφ_ev.self_of_nhds
  have hsqrt : HasDerivAt (fun s ↦ Real.sqrt (I x s))
      (deriv (I x) z / (2 * Real.sqrt (I x z))) z :=
    hIz.hasDerivAt.sqrt hIpos.ne'
  have hre_term : HasDerivAt (fun s ↦ deriv (I x) s / (2 * Real.sqrt (I x s)))
      ((deriv (deriv (I x)) z * (2 * Real.sqrt (I x z)) -
          deriv (I x) z * (2 * (deriv (I x) z / (2 * Real.sqrt (I x z))))) /
        (2 * Real.sqrt (I x z)) ^ 2) z :=
    hIz'.hasDerivAt.div (hsqrt.const_mul 2) (by positivity)
  have him_term : HasDerivAt (fun s ↦ Real.sqrt (I x s) * deriv (φ x) s)
      (deriv (I x) z / (2 * Real.sqrt (I x z)) * deriv (φ x) z +
        Real.sqrt (I x z) * deriv (deriv (φ x)) z) z :=
    hsqrt.mul hφz'.hasDerivAt
  have hφc : HasDerivAt (fun s ↦ (φ x s : ℂ)) ((deriv (φ x) z : ℝ) : ℂ) z :=
    hφz.hasDerivAt.ofReal_comp
  have hexp : HasDerivAt (fun s ↦ Complex.exp (Complex.I * (φ x s : ℂ)))
      (Complex.exp (Complex.I * (φ x z : ℂ)) * (Complex.I * ((deriv (φ x) z : ℝ) : ℂ))) z :=
    (hφc.const_mul Complex.I).cexp
  have hbracket : HasDerivAt
      (fun s ↦ ((deriv (I x) s / (2 * Real.sqrt (I x s)) : ℝ) : ℂ) +
        Complex.I * ((Real.sqrt (I x s) * deriv (φ x) s : ℝ) : ℂ))
      ((((deriv (deriv (I x)) z * (2 * Real.sqrt (I x z)) -
            deriv (I x) z * (2 * (deriv (I x) z / (2 * Real.sqrt (I x z))))) /
          (2 * Real.sqrt (I x z)) ^ 2 : ℝ) : ℂ) +
        Complex.I * ((deriv (I x) z / (2 * Real.sqrt (I x z)) * deriv (φ x) z +
          Real.sqrt (I x z) * deriv (deriv (φ x)) z : ℝ) : ℂ)) z :=
    hre_term.ofReal_comp.add (him_term.ofReal_comp.const_mul Complex.I)
  rw [derivZZ_apply, hderiv1.deriv_eq, (hexp.fun_mul hbracket).deriv]
  simp only [modelingErrorTPE_def, modelingErrorTIE_def, derivZ_apply, derivZZ_apply]
  have hsqrt_ne : Real.sqrt (I x z) ≠ 0 := (Real.sqrt_pos.mpr hIpos).ne'
  rw [← sqrt_mul_self_eq_rpow_three_halves hIpos]
  have hre_frac :
      (deriv (deriv (I x)) z * (2 * Real.sqrt (I x z)) -
          deriv (I x) z * (2 * (deriv (I x) z / (2 * Real.sqrt (I x z))))) /
        (2 * Real.sqrt (I x z)) ^ 2 =
      -(deriv (I x) z ^ 2) / (4 * (Real.sqrt (I x z) * I x z)) +
        deriv (deriv (I x)) z / (2 * Real.sqrt (I x z)) := by
    field_simp [hsqrt_ne]
    rw [Real.sq_sqrt hIpos.le]
    ring
  have him_id :
      deriv (I x) z / (2 * Real.sqrt (I x z)) * deriv (φ x) z +
          Real.sqrt (I x z) * deriv (deriv (φ x)) z +
        deriv (I x) z / (2 * Real.sqrt (I x z)) * deriv (φ x) z =
      deriv (I x) z / Real.sqrt (I x z) * deriv (φ x) z +
        Real.sqrt (I x z) * deriv (deriv (φ x)) z := by
    ring
  have hdI : deriv (fun s ↦ deriv (I x) s) z = deriv (deriv (I x)) z := rfl
  have hdφ : deriv (fun s ↦ deriv (φ x) s) z = deriv (deriv (φ x)) z := rfl
  rw [hdI, hdφ, hre_frac]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- When the intensity has vanishing longitudinal derivative $I_z = 0$ at `(x, z)`, the
first-order phase term drops out of the TIE modeling error:
$M_{\mathrm{TIE}} = \sqrt{I} \phi_{zz}$. -/
theorem modelingErrorTIE_of_derivZ_intensity_eq_zero
    {I φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (hIz : derivZ I x z = 0) :
    modelingErrorTIE I φ x z = Real.sqrt (I x z) * derivZZ φ x z := by
  rw [modelingErrorTIE_def, hIz]
  ring

/-- When $I_z = 0$ and $I_{zz} = 0$ at `(x, z)`, the TPE modeling error retains the quadratic
first-order phase term $-\sqrt{I} \phi_z^2$. -/
theorem modelingErrorTPE_of_derivZ_derivZZ_intensity_eq_zero
    {I φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (hIz : derivZ I x z = 0) (hIzz : derivZZ I x z = 0) :
    modelingErrorTPE I φ x z = -(Real.sqrt (I x z) * derivZ φ x z ^ 2) := by
  rw [modelingErrorTPE_def, hIz, hIzz]
  ring

end ModelingErrors

end Papers.arxiv_2406_14143
