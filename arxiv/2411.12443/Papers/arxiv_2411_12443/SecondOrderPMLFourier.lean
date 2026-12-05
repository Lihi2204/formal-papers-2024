module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Yu, Tailong Jin, Yanfeng Shen, Lei
   Zhang, "Local interaction simulation approach for the acoustic wave equation with perfectly
   matched layer", arXiv:2411.12443, https://arxiv.org/abs/2411.12443. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_12443.SecondOrderPML

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Second-Order PML Fourier Equivalence and First-to-Second-Order Coupling (`arXiv:2411.12443`)

Formalization of the time-domain / frequency-domain Fourier equivalence and the structural
first-order-to-second-order PML coupling from Sections 3.1 and 3.2 (lines 304–360) of
`main.tex` (`arXiv:2411.12443`):

1. **Forward Fourier derivation** (`isSecondOrderPMLC_implies_isSecondOrderPMLFreq`): passing
   from the time-domain second-order PML system `IsSecondOrderPMLC` to the
   stretched-coordinate frequency equations (eqs. (228), (313), (341)).
2. **Inverse Fourier recovery** (`isSecondOrderPMLC_of_isSecondOrderPMLFreq`): recovering
   `IsSecondOrderPMLC` from `IsSecondOrderPMLFreq` via Fourier uniqueness.
3. **First-order to second-order PML coupling** (`isSecondOrderPML_of_isFirstOrderPML`): proving
   that every jointly $C^2$ solution $(u, \psi_1, v)$ of the first-order PML system
   `\label{1orderpml}` solves the second-order PML system `\label{2orderpml}` with auxiliary
   variable $\psi_2 = \mu (\lambda_y \partial_x v_x + \lambda_x \partial_y v_y)$.

## Main declarations

* `Papers.arxiv_2411_12443.isSecondOrderPMLC_implies_isSecondOrderPMLFreq`,
  `Papers.arxiv_2411_12443.isSecondOrderPMLC_of_isSecondOrderPMLFreq`,
  `Papers.arxiv_2411_12443.isSecondOrderPML_of_isFirstOrderPML`.

## Source correspondence

* `main.tex` (`arXiv:2411.12443`), Sections 3.1–3.2
  (`\label{1orderpml}`, `\label{deformation-equation}`–`\label{2orderpml}`, lines 278–360):
  `isSecondOrderPMLC_implies_isSecondOrderPMLFreq`, `isSecondOrderPMLC_of_isSecondOrderPMLFreq`,
  `isSecondOrderPML_of_isFirstOrderPML`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_12443

open Complex Filter InnerProductSpace MeasureTheory Real Set
open scoped Gradient Laplacian Topology

noncomputable section

section Helpers

private theorem deriv_coord_space2D {v : ℝ → Space2D} {t : ℝ} (hv : DifferentiableAt ℝ v t)
    (i : Fin 2) :
    deriv (fun s ↦ v s i) t = deriv v t i :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).hasFDerivAt.comp_hasDerivAt t
    hv.hasDerivAt).deriv

private theorem contDiff_one_continuous_deriv {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) :
    Continuous (deriv f) := by
  have heq : deriv f = fun x ↦ fderiv ℝ f x 1 := funext fun x ↦ (fderiv_apply_one_eq_deriv).symm
  rw [heq]
  exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem integrable_mul_mul_left (a b : ℂ) {f : ℝ → ℂ} (hf : Integrable f) :
    Integrable (fun t ↦ a * b * f t) :=
  hf.const_mul (a * b)

private theorem pml_vel_freq_of_time {c : ℂ} {d : ℝ} {v du : ℝ → ℂ}
    (heq : ∀ t, deriv v t = c * du t - (d : ℂ) * v t)
    (hv_t : Differentiable ℝ v) (hv_int : Integrable v) (hdv_int : Integrable (deriv v))
    (hdu_int : Integrable du) {duStar : ℝ → ℂ} (hcomm : ∀ ω, duStar ω = timeFourier du ω) (ω : ℝ) :
    -(Complex.I * ω) * timeFourier v ω = c * duStar ω - (d : ℂ) * timeFourier v ω := by
  have hF : timeFourier (deriv v) ω = timeFourier (fun t ↦ c * du t - (d : ℂ) * v t) ω :=
    congrArg (fun g ↦ timeFourier g ω) (funext heq)
  rw [timeFourier_deriv hv_int hv_t hdv_int,
    timeFourier_sub (f := fun t ↦ c * du t) (g := fun t ↦ (d : ℂ) * v t)
      (hdu_int.const_mul c) (hv_int.const_mul (d : ℂ)),
    timeFourier_const_mul, timeFourier_const_mul, ← hcomm ω] at hF
  exact hF

private theorem pml_vel_time_of_freq {c : ℂ} {d : ℝ} {v du : ℝ → ℂ}
    (hfreq : ∀ ω, ω ≠ 0 → -(Complex.I * ω) * timeFourier v ω = c * timeFourier du ω -
      (d : ℂ) * timeFourier v ω)
    (hv_t : ContDiff ℝ 1 v) (hv_int : Integrable v) (hdv_int : Integrable (deriv v))
    (hdu_cont : Continuous du) (hdu_int : Integrable du) :
    ∀ t, deriv v t = c * du t - (d : ℂ) * v t := by
  have hsub_int : Integrable (fun s ↦ c * du s - (d : ℂ) * v s) :=
    Integrable.sub (f := fun s ↦ c * du s) (g := fun s ↦ (d : ℂ) * v s)
      (hdu_int.const_mul c) (hv_int.const_mul (d : ℂ))
  have hres : (fun s ↦ deriv v s - (c * du s - (d : ℂ) * v s)) = 0 := by
    refine eq_zero_of_timeFourier_ne_zero
      ((contDiff_one_continuous_deriv hv_t).sub
        ((continuous_const.mul hdu_cont).sub (continuous_const.mul hv_t.continuous)))
      (Integrable.sub hdv_int hsub_int) fun ω hω ↦ ?_
    rw [timeFourier_sub (f := deriv v) (g := fun s ↦ c * du s - (d : ℂ) * v s) hdv_int hsub_int,
      timeFourier_deriv hv_int (hv_t.differentiable one_ne_zero) hdv_int,
      timeFourier_sub (f := fun s ↦ c * du s) (g := fun s ↦ (d : ℂ) * v s)
        (hdu_int.const_mul c) (hv_int.const_mul (d : ℂ)),
      timeFourier_const_mul, timeFourier_const_mul]
    exact sub_eq_zero.mpr (hfreq ω hω)
  intro t
  exact sub_eq_zero.mp (congrFun hres t)

private theorem pml2_psi_rhs_tf {μ ρ d0 d1 : ℝ}
    {uxx uyy lvx lvy : ℝ → ℂ} {uxxS uyyS lvxS lvyS : ℝ → ℂ}
    (hxx_i : Integrable uxx) (hyy_i : Integrable uyy)
    (hlx_i : Integrable lvx) (hly_i : Integrable lvy)
    (hxx_c : ∀ ω, uxxS ω = timeFourier uxx ω) (hyy_c : ∀ ω, uyyS ω = timeFourier uyy ω)
    (hlx_c : ∀ ω, lvxS ω = timeFourier lvx ω) (hly_c : ∀ ω, lvyS ω = timeFourier lvy ω) (ω : ℝ) :
    timeFourier (fun s ↦ (μ : ℂ) * (((((d1 : ℂ) / (ρ : ℂ)) * uxx s +
        ((d0 : ℂ) / (ρ : ℂ)) * uyy s) - (d1 : ℂ) * lvx s) - (d0 : ℂ) * lvy s)) ω =
      (μ : ℂ) * (((((d1 : ℂ) / (ρ : ℂ)) * uxxS ω +
        ((d0 : ℂ) / (ρ : ℂ)) * uyyS ω) - (d1 : ℂ) * lvxS ω) - (d0 : ℂ) * lvyS ω) := by
  have hi1 : Integrable (fun s ↦ ((d1 : ℂ) / (ρ : ℂ)) * uxx s) := hxx_i.const_mul _
  have hi2 : Integrable (fun s ↦ ((d0 : ℂ) / (ρ : ℂ)) * uyy s) := hyy_i.const_mul _
  have hi3 : Integrable (fun s ↦ (d1 : ℂ) * lvx s) := hlx_i.const_mul _
  have hi4 : Integrable (fun s ↦ (d0 : ℂ) * lvy s) := hly_i.const_mul _
  have hi12 : Integrable (fun s ↦ ((d1 : ℂ) / (ρ : ℂ)) * uxx s +
      ((d0 : ℂ) / (ρ : ℂ)) * uyy s) := hi1.add hi2
  have hi123 : Integrable (fun s ↦ (((d1 : ℂ) / (ρ : ℂ)) * uxx s +
      ((d0 : ℂ) / (ρ : ℂ)) * uyy s) - (d1 : ℂ) * lvx s) := hi12.sub hi3
  rw [timeFourier_const_mul, timeFourier_sub hi123 hi4, timeFourier_sub hi12 hi3,
    timeFourier_add hi1 hi2, timeFourier_const_mul, timeFourier_const_mul,
    timeFourier_const_mul, timeFourier_const_mul, ← hxx_c, ← hyy_c, ← hlx_c, ← hly_c]

private theorem pml2_u_lhs_tf {d0 d1 : ℝ} {u : ℝ → ℂ} (hu_t : ContDiff ℝ 2 u)
    (hu_i : Integrable u) (hdu_i : Integrable (deriv u))
    (hddu_i : Integrable (iteratedDeriv 2 u)) (ω : ℝ) :
    timeFourier (fun s ↦ (iteratedDeriv 2 u s + ((d0 : ℂ) + (d1 : ℂ)) * deriv u s) +
        (d0 : ℂ) * (d1 : ℂ) * u s) ω =
      -((ω : ℂ) ^ 2) * timeFourier u ω +
        ((d0 : ℂ) + (d1 : ℂ)) * (-(Complex.I * ω) * timeFourier u ω) +
        (d0 : ℂ) * (d1 : ℂ) * timeFourier u ω := by
  let l0 : ℝ → ℂ := iteratedDeriv 2 u
  let l1 : ℝ → ℂ := fun s ↦ ((d0 : ℂ) + (d1 : ℂ)) * deriv u s
  let l2 : ℝ → ℂ := fun s ↦ (d0 : ℂ) * (d1 : ℂ) * u s
  have hl1 : Integrable l1 := hdu_i.const_mul _
  have hl2 : Integrable l2 := integrable_mul_mul_left _ _ hu_i
  change timeFourier (fun s ↦ (l0 s + l1 s) + l2 s) ω = _
  rw [timeFourier_add (f := fun s ↦ l0 s + l1 s) (g := l2) (hddu_i.add hl1) hl2,
    timeFourier_add (f := l0) (g := l1) hddu_i hl1]
  dsimp only [l0, l1, l2]
  rw [timeFourier_iteratedDeriv_two hu_t hu_i hdu_i hddu_i, timeFourier_const_mul,
    timeFourier_deriv hu_i (hu_t.differentiable (by norm_num)) hdu_i, timeFourier_const_mul]

private theorem pml2_u_rhs_tf {μ ρ : ℝ} {uxx uyy lvx lvy ψ : ℝ → ℂ}
    {uxxS uyyS lvxS lvyS : ℝ → ℂ}
    (hxx_i : Integrable uxx) (hyy_i : Integrable uyy) (hlx_i : Integrable lvx)
    (hly_i : Integrable lvy) (hψ_i : Integrable ψ)
    (hxx_c : ∀ ω, uxxS ω = timeFourier uxx ω) (hyy_c : ∀ ω, uyyS ω = timeFourier uyy ω)
    (hlx_c : ∀ ω, lvxS ω = timeFourier lvx ω) (hly_c : ∀ ω, lvyS ω = timeFourier lvy ω) (ω : ℝ) :
    timeFourier (fun s ↦ (((μ : ℂ) / (ρ : ℂ)) * (uxx s + uyy s) -
        (μ : ℂ) * (lvx s + lvy s)) + ψ s) ω =
      ((μ : ℂ) / (ρ : ℂ)) * (uxxS ω + uyyS ω) -
        (μ : ℂ) * (lvxS ω + lvyS ω) + timeFourier ψ ω := by
  let r1 : ℝ → ℂ := fun s ↦ ((μ : ℂ) / (ρ : ℂ)) * (uxx s + uyy s)
  let r2 : ℝ → ℂ := fun s ↦ (μ : ℂ) * (lvx s + lvy s)
  have hr1 : Integrable r1 := (hxx_i.add hyy_i).const_mul _
  have hr2 : Integrable r2 := (hlx_i.add hly_i).const_mul _
  change timeFourier (fun s ↦ (r1 s - r2 s) + ψ s) ω = _
  rw [timeFourier_add (f := fun s ↦ r1 s - r2 s) (g := ψ) (hr1.sub hr2) hψ_i,
    timeFourier_sub (f := r1) (g := r2) hr1 hr2]
  dsimp only [r1, r2]
  rw [timeFourier_const_mul, timeFourier_const_mul,
    timeFourier_add (f := uxx) (g := uyy) hxx_i hyy_i,
    timeFourier_add (f := lvx) (g := lvy) hlx_i hly_i, ← hxx_c, ← hyy_c, ← hlx_c, ← hly_c]

end Helpers

section SecondOrderPMLFourierAndCoupling

private theorem pml2_dom_comm {lam : PMLDamping} {u vx vy : ℝ → Space2D → ℂ}
    (hlamX : ContDiff ℝ 1 lam.dampX) (hlamY : ContDiff ℝ 1 lam.dampY)
    (hu_int : ∀ p, Integrable (fun t ↦ u t p))
    (hvx_int : ∀ p, Integrable (fun t ↦ vx t p))
    (hvy_int : ∀ p, Integrable (fun t ↦ vy t p))
    (hu_sp : ∀ t, ContDiff ℝ 2 (u t))
    (hvx_sp : ∀ t, Differentiable ℝ (vx t))
    (hvy_sp : ∀ t, Differentiable ℝ (vy t))
    (hu_dom1 : ∀ q₀, ∃ s ∈ 𝓝 q₀, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ t, ∀ p ∈ s, ‖fderiv ℝ (u t) p‖ ≤ bound t)
    (hu_dom2x : ∀ q₀, ∃ s ∈ 𝓝 q₀, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ t, ∀ p ∈ s, ‖fderiv ℝ (partialXC (u t)) p‖ ≤ bound t)
    (hu_dom2y : ∀ q₀, ∃ s ∈ 𝓝 q₀, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ t, ∀ p ∈ s, ‖fderiv ℝ (partialYC (u t)) p‖ ≤ bound t)
    (hvx_dom : ∀ q₀, ∃ s ∈ 𝓝 q₀, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ t, ∀ p ∈ s, ‖fderiv ℝ (vx t) p‖ ≤ bound t)
    (hvy_dom : ∀ q₀, ∃ s ∈ 𝓝 q₀, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ t, ∀ p ∈ s, ‖fderiv ℝ (vy t) p‖ ≤ bound t) :
    ((∀ p, Integrable (fun t ↦ partialXC (u t) p)) ∧
      (∀ p, Integrable (fun t ↦ partialYC (u t) p))) ∧
    ((∀ p, Integrable (fun t ↦ secondPartialXC (u t) p)) ∧
      (∀ p, Integrable (fun t ↦ secondPartialYC (u t) p))) ∧
    ((∀ p, Integrable (fun t ↦ partialXC (fun q ↦ (lam.dampX (q 0) : ℂ) * vx t q) p)) ∧
      (∀ p, Integrable (fun t ↦ partialYC (fun q ↦ (lam.dampY (q 1) : ℂ) * vy t q) p))) ∧
    ((∀ ω p, DifferentiableAt ℝ (partialXC (fun q ↦ timeFourier (fun t ↦ u t q) ω)) p) ∧
      (∀ ω p, DifferentiableAt ℝ (partialYC (fun q ↦ timeFourier (fun t ↦ u t q) ω)) p)) ∧
    ((∀ ω p, DifferentiableAt ℝ (fun q ↦ (lam.dampX (q 0) : ℂ) *
        timeFourier (fun t ↦ vx t q) ω) p) ∧
      (∀ ω p, DifferentiableAt ℝ (fun q ↦ (lam.dampY (q 1) : ℂ) *
        timeFourier (fun t ↦ vy t q) ω) p)) ∧
    ((∀ ω p, partialXC (fun q ↦ timeFourier (fun t ↦ u t q) ω) p =
        timeFourier (fun t ↦ partialXC (u t) p) ω) ∧
      (∀ ω p, partialYC (fun q ↦ timeFourier (fun t ↦ u t q) ω) p =
        timeFourier (fun t ↦ partialYC (u t) p) ω)) ∧
    ((∀ ω p, secondPartialXC (fun q ↦ timeFourier (fun t ↦ u t q) ω) p =
        timeFourier (fun t ↦ secondPartialXC (u t) p) ω) ∧
      (∀ ω p, secondPartialYC (fun q ↦ timeFourier (fun t ↦ u t q) ω) p =
        timeFourier (fun t ↦ secondPartialYC (u t) p) ω)) ∧
    ((∀ ω p, partialXC (fun q ↦ (lam.dampX (q 0) : ℂ) * timeFourier (fun t ↦ vx t q) ω) p =
        timeFourier (fun t ↦ partialXC (fun q ↦ (lam.dampX (q 0) : ℂ) * vx t q) p) ω) ∧
      (∀ ω p, partialYC (fun q ↦ (lam.dampY (q 1) : ℂ) * timeFourier (fun t ↦ vy t q) ω) p =
        timeFourier (fun t ↦ partialYC (fun q ↦ (lam.dampY (q 1) : ℂ) * vy t q) p) ω)) := by
  have hu_meas : ∀ q, AEStronglyMeasurable (fun t ↦ u t q) :=
    fun q ↦ (hu_int q).aestronglyMeasurable
  have hvx_meas : ∀ q, AEStronglyMeasurable (fun t ↦ vx t q) :=
    fun q ↦ (hvx_int q).aestronglyMeasurable
  have hvy_meas : ∀ q, AEStronglyMeasurable (fun t ↦ vy t q) :=
    fun q ↦ (hvy_int q).aestronglyMeasurable
  have hu_diff : ∀ t, Differentiable ℝ (u t) := fun t ↦ (hu_sp t).differentiable (by norm_num)
  exact ⟨⟨fun p ↦ integrable_partialXC_of_dom p hu_meas hu_diff hu_dom1,
      fun p ↦ integrable_partialYC_of_dom p hu_meas hu_diff hu_dom1⟩,
    ⟨fun p ↦ integrable_secondPartialXC_of_dom p hu_sp hu_meas hu_dom2x,
      fun p ↦ integrable_secondPartialYC_of_dom p hu_sp hu_meas hu_dom2y⟩,
    ⟨fun p ↦ integrable_partialXC_ofReal_mul hlamX p hvx_meas (hvx_int p) hvx_sp hvx_dom,
      fun p ↦ integrable_partialYC_ofReal_mul hlamY p hvy_meas (hvy_int p) hvy_sp hvy_dom⟩,
    ⟨fun ω p ↦ differentiableAt_partialXC_timeFourier ω p hu_sp hu_meas hu_int hu_dom1 hu_dom2x,
      fun ω p ↦ differentiableAt_partialYC_timeFourier ω p hu_sp hu_meas hu_int hu_dom1 hu_dom2y⟩,
    ⟨fun ω p ↦ differentiableAt_ofReal_mul_timeFourier_x hlamX ω p hvx_meas (hvx_int p) hvx_sp
        hvx_dom,
      fun ω p ↦ differentiableAt_ofReal_mul_timeFourier_y hlamY ω p hvy_meas (hvy_int p) hvy_sp
        hvy_dom⟩,
    ⟨fun ω p ↦ partialXC_timeFourier ω p hu_meas (hu_int p) hu_diff hu_dom1,
      fun ω p ↦ partialYC_timeFourier ω p hu_meas (hu_int p) hu_diff hu_dom1⟩,
    ⟨fun ω p ↦ secondPartialXC_timeFourier ω p hu_sp hu_meas hu_int hu_dom1 hu_dom2x,
      fun ω p ↦ secondPartialYC_timeFourier ω p hu_sp hu_meas hu_int hu_dom1 hu_dom2y⟩,
    ⟨fun ω p ↦ partialXC_ofReal_mul_timeFourier hlamX ω p hvx_meas (hvx_int p) hvx_sp hvx_dom,
      fun ω p ↦ partialYC_ofReal_mul_timeFourier hlamY ω p hvy_meas (hvy_int p) hvy_sp hvy_dom⟩⟩

/-- Forward Fourier derivation of the second-order PML frequency system (eqs. (228), (313), (341))
from the time-domain second-order PML system `IsSecondOrderPMLC`. -/
theorem isSecondOrderPMLC_implies_isSecondOrderPMLFreq {μ ρ : ℝ} {lam : PMLDamping}
    {u ψ vx vy : ℝ → Space2D → ℂ}
    (hpml : IsSecondOrderPMLC μ ρ lam u ψ vx vy)
    (hlamX : ContDiff ℝ 1 lam.dampX)
    (hlamY : ContDiff ℝ 1 lam.dampY)
    (hu_t : ∀ p, ContDiff ℝ 2 (fun t ↦ u t p))
    (hψ_t : ∀ p, Differentiable ℝ (fun t ↦ ψ t p))
    (hvx_t : ∀ p, Differentiable ℝ (fun t ↦ vx t p))
    (hvy_t : ∀ p, Differentiable ℝ (fun t ↦ vy t p))
    (hu_int : ∀ p, Integrable (fun t ↦ u t p))
    (hdu_int : ∀ p, Integrable (deriv (fun t ↦ u t p)))
    (hddu_int : ∀ p, Integrable (iteratedDeriv 2 (fun t ↦ u t p)))
    (hψ_int : ∀ p, Integrable (fun t ↦ ψ t p))
    (hvx_int : ∀ p, Integrable (fun t ↦ vx t p))
    (hvy_int : ∀ p, Integrable (fun t ↦ vy t p))
    (hdψ_int : ∀ p, Integrable (deriv (fun t ↦ ψ t p)))
    (hdvx_int : ∀ p, Integrable (deriv (fun t ↦ vx t p)))
    (hdvy_int : ∀ p, Integrable (deriv (fun t ↦ vy t p)))
    (hu_sp : ∀ t, ContDiff ℝ 2 (u t))
    (hvx_sp : ∀ t, Differentiable ℝ (vx t))
    (hvy_sp : ∀ t, Differentiable ℝ (vy t))
    (hu_dom1 : ∀ q₀, ∃ s ∈ 𝓝 q₀, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ t, ∀ p ∈ s, ‖fderiv ℝ (u t) p‖ ≤ bound t)
    (hu_dom2x : ∀ q₀, ∃ s ∈ 𝓝 q₀, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ t, ∀ p ∈ s, ‖fderiv ℝ (partialXC (u t)) p‖ ≤ bound t)
    (hu_dom2y : ∀ q₀, ∃ s ∈ 𝓝 q₀, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ t, ∀ p ∈ s, ‖fderiv ℝ (partialYC (u t)) p‖ ≤ bound t)
    (hvx_dom : ∀ q₀, ∃ s ∈ 𝓝 q₀, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ t, ∀ p ∈ s, ‖fderiv ℝ (vx t) p‖ ≤ bound t)
    (hvy_dom : ∀ q₀, ∃ s ∈ 𝓝 q₀, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ t, ∀ p ∈ s, ‖fderiv ℝ (vy t) p‖ ≤ bound t) :
    IsSecondOrderPMLFreq μ ρ lam
      (fun ω p ↦ timeFourier (fun t ↦ u t p) ω)
      (fun ω p ↦ timeFourier (fun t ↦ ψ t p) ω)
      (fun ω p ↦ timeFourier (fun t ↦ vx t p) ω)
      (fun ω p ↦ timeFourier (fun t ↦ vy t p) ω) := by
  obtain ⟨⟨hpxu_int, hpyu_int⟩, ⟨hxxu_int, hyyu_int⟩, ⟨hpxlvx_int, hpylvy_int⟩,
    ⟨hux_diff, huy_diff⟩, ⟨hvx_diff, hvy_diff⟩, ⟨hux_comm, huy_comm⟩,
    ⟨hxx_comm, hyy_comm⟩, ⟨hlvx_comm, hlvy_comm⟩⟩ :=
    pml2_dom_comm hlamX hlamY hu_int hvx_int hvy_int hu_sp hvx_sp hvy_sp
      hu_dom1 hu_dom2x hu_dom2y hvx_dom hvy_dom
  rw [isSecondOrderPMLFreq_iff_algebraic hux_diff huy_diff hvx_diff hvy_diff]
  intro ω _ p
  refine ⟨pml_vel_freq_of_time (fun t ↦ (hpml t p).1) (hvx_t p) (hvx_int p) (hdvx_int p)
      (hpxu_int p) (fun ξ ↦ hux_comm ξ p) ω,
    pml_vel_freq_of_time (fun t ↦ (hpml t p).2.1) (hvy_t p) (hvy_int p) (hdvy_int p)
      (hpyu_int p) (fun ξ ↦ huy_comm ξ p) ω, ?_, ?_⟩
  · have eq_ψ : deriv (fun t ↦ ψ t p) = fun t ↦ (μ : ℂ) *
        ((((lam.dampY (p 1) : ℂ) / (ρ : ℂ)) * secondPartialXC (u t) p +
          ((lam.dampX (p 0) : ℂ) / (ρ : ℂ)) * secondPartialYC (u t) p -
          (lam.dampY (p 1) : ℂ) * partialXC (fun q ↦ (lam.dampX (q 0) : ℂ) * vx t q) p) -
          (lam.dampX (p 0) : ℂ) * partialYC (fun q ↦ (lam.dampY (q 1) : ℂ) * vy t q) p) :=
      funext fun t ↦ (hpml t p).2.2.1
    have hF := congrArg (fun g ↦ timeFourier g ω) eq_ψ
    dsimp only at hF
    rw [timeFourier_deriv (hψ_int p) (hψ_t p) (hdψ_int p), pml2_psi_rhs_tf (hxxu_int p)
      (hyyu_int p) (hpxlvx_int p) (hpylvy_int p) (fun ξ ↦ hxx_comm ξ p) (fun ξ ↦ hyy_comm ξ p)
      (fun ξ ↦ hlvx_comm ξ p) (fun ξ ↦ hlvy_comm ξ p)] at hF
    exact hF
  · have eq_u : (fun t ↦ (iteratedDeriv 2 (fun s ↦ u s p) t +
        ((lam.dampX (p 0) : ℂ) + (lam.dampY (p 1) : ℂ)) * deriv (fun s ↦ u s p) t) +
        (lam.dampX (p 0) : ℂ) * (lam.dampY (p 1) : ℂ) * u t p) =
        fun t ↦ (((μ : ℂ) / (ρ : ℂ)) * (secondPartialXC (u t) p + secondPartialYC (u t) p) -
          (μ : ℂ) * (partialXC (fun q ↦ (lam.dampX (q 0) : ℂ) * vx t q) p +
            partialYC (fun q ↦ (lam.dampY (q 1) : ℂ) * vy t q) p)) + ψ t p :=
      funext fun t ↦ by rw [← laplacianC_def, ← divergence2DC_def]; exact (hpml t p).2.2.2
    have hF := congrArg (fun g ↦ timeFourier g ω) eq_u
    dsimp only at hF
    rw [pml2_u_lhs_tf (hu_t p) (hu_int p) (hdu_int p) (hddu_int p), pml2_u_rhs_tf (hxxu_int p)
      (hyyu_int p) (hpxlvx_int p) (hpylvy_int p) (hψ_int p) (fun ξ ↦ hxx_comm ξ p)
      (fun ξ ↦ hyy_comm ξ p) (fun ξ ↦ hlvx_comm ξ p) (fun ξ ↦ hlvy_comm ξ p),
      ← laplacianC_def, ← divergence2DC_def] at hF
    exact hF

/-- Inverse Fourier recovery of the time-domain second-order PML system `\label{2orderpml}` from
the frequency-domain stretched-coordinate equations. -/
theorem isSecondOrderPMLC_of_isSecondOrderPMLFreq {μ ρ : ℝ} {lam : PMLDamping}
    {u ψ vx vy : ℝ → Space2D → ℂ}
    (hfreq : IsSecondOrderPMLFreq μ ρ lam
      (fun ω p ↦ timeFourier (fun t ↦ u t p) ω)
      (fun ω p ↦ timeFourier (fun t ↦ ψ t p) ω)
      (fun ω p ↦ timeFourier (fun t ↦ vx t p) ω)
      (fun ω p ↦ timeFourier (fun t ↦ vy t p) ω))
    (hlamX : ContDiff ℝ 1 lam.dampX)
    (hlamY : ContDiff ℝ 1 lam.dampY)
    (hu_t : ∀ p, ContDiff ℝ 2 (fun t ↦ u t p))
    (hψ_t : ∀ p, ContDiff ℝ 1 (fun t ↦ ψ t p))
    (hvx_t : ∀ p, ContDiff ℝ 1 (fun t ↦ vx t p))
    (hvy_t : ∀ p, ContDiff ℝ 1 (fun t ↦ vy t p))
    (hu_int : ∀ p, Integrable (fun t ↦ u t p))
    (hdu_int : ∀ p, Integrable (deriv (fun t ↦ u t p)))
    (hddu_int : ∀ p, Integrable (iteratedDeriv 2 (fun t ↦ u t p)))
    (hψ_int : ∀ p, Integrable (fun t ↦ ψ t p))
    (hvx_int : ∀ p, Integrable (fun t ↦ vx t p))
    (hvy_int : ∀ p, Integrable (fun t ↦ vy t p))
    (hdψ_int : ∀ p, Integrable (deriv (fun t ↦ ψ t p)))
    (hdvx_int : ∀ p, Integrable (deriv (fun t ↦ vx t p)))
    (hdvy_int : ∀ p, Integrable (deriv (fun t ↦ vy t p)))
    (hpxu_cont : ∀ p, Continuous (fun t ↦ partialXC (u t) p))
    (hpyu_cont : ∀ p, Continuous (fun t ↦ partialYC (u t) p))
    (hxxu_cont : ∀ p, Continuous (fun t ↦ secondPartialXC (u t) p))
    (hyyu_cont : ∀ p, Continuous (fun t ↦ secondPartialYC (u t) p))
    (hpxlvx_cont : ∀ p, Continuous (fun t ↦ partialXC (fun q ↦ (lam.dampX (q 0) : ℂ) * vx t q) p))
    (hpylvy_cont : ∀ p, Continuous (fun t ↦ partialYC (fun q ↦ (lam.dampY (q 1) : ℂ) * vy t q) p))
    (hu_sp : ∀ t, ContDiff ℝ 2 (u t))
    (hvx_sp : ∀ t, Differentiable ℝ (vx t))
    (hvy_sp : ∀ t, Differentiable ℝ (vy t))
    (hu_dom1 : ∀ q₀, ∃ s ∈ 𝓝 q₀, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ t, ∀ p ∈ s, ‖fderiv ℝ (u t) p‖ ≤ bound t)
    (hu_dom2x : ∀ q₀, ∃ s ∈ 𝓝 q₀, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ t, ∀ p ∈ s, ‖fderiv ℝ (partialXC (u t)) p‖ ≤ bound t)
    (hu_dom2y : ∀ q₀, ∃ s ∈ 𝓝 q₀, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ t, ∀ p ∈ s, ‖fderiv ℝ (partialYC (u t)) p‖ ≤ bound t)
    (hvx_dom : ∀ q₀, ∃ s ∈ 𝓝 q₀, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ t, ∀ p ∈ s, ‖fderiv ℝ (vx t) p‖ ≤ bound t)
    (hvy_dom : ∀ q₀, ∃ s ∈ 𝓝 q₀, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ t, ∀ p ∈ s, ‖fderiv ℝ (vy t) p‖ ≤ bound t) :
    IsSecondOrderPMLC μ ρ lam u ψ vx vy := by
  obtain ⟨⟨hpxu_int, hpyu_int⟩, ⟨hxxu_int, hyyu_int⟩, ⟨hpxlvx_int, hpylvy_int⟩,
    ⟨hux_diff, huy_diff⟩, ⟨hvx_diff, hvy_diff⟩, ⟨hux_comm, huy_comm⟩,
    ⟨hxx_comm, hyy_comm⟩, ⟨hlvx_comm, hlvy_comm⟩⟩ :=
    pml2_dom_comm hlamX hlamY hu_int hvx_int hvy_int hu_sp hvx_sp hvy_sp
      hu_dom1 hu_dom2x hu_dom2y hvx_dom hvy_dom
  have halg := (isSecondOrderPMLFreq_iff_algebraic hux_diff huy_diff hvx_diff hvy_diff).mp hfreq
  intro t p
  have hvx := pml_vel_time_of_freq (fun ω hω ↦ by rw [← hux_comm]; exact (halg ω hω p).1)
    (hvx_t p) (hvx_int p) (hdvx_int p) (hpxu_cont p) (hpxu_int p) t
  have hvy := pml_vel_time_of_freq (fun ω hω ↦ by rw [← huy_comm]; exact (halg ω hω p).2.1)
    (hvy_t p) (hvy_int p) (hdvy_int p) (hpyu_cont p) (hpyu_int p) t
  let rhsψ : ℝ → ℂ := fun s ↦ (μ : ℂ) *
    ((((lam.dampY (p 1) : ℂ) / (ρ : ℂ)) * secondPartialXC (u s) p +
      ((lam.dampX (p 0) : ℂ) / (ρ : ℂ)) * secondPartialYC (u s) p -
      (lam.dampY (p 1) : ℂ) * partialXC (fun q ↦ (lam.dampX (q 0) : ℂ) * vx s q) p) -
      (lam.dampX (p 0) : ℂ) * partialYC (fun q ↦ (lam.dampY (q 1) : ℂ) * vy s q) p)
  have hψ_res : (fun s ↦ deriv (fun r ↦ ψ r p) s - rhsψ s) = 0 := by
    have hrhs_int : Integrable rhsψ :=
      ((((hxxu_int p).const_mul _).add ((hyyu_int p).const_mul _)).sub
        ((hpxlvx_int p).const_mul _)).sub ((hpylvy_int p).const_mul _) |>.const_mul _
    refine eq_zero_of_timeFourier_ne_zero
      ((contDiff_one_continuous_deriv (hψ_t p)).sub (continuous_const.mul
        ((((continuous_const.mul (hxxu_cont p)).add (continuous_const.mul (hyyu_cont p))).sub
          (continuous_const.mul (hpxlvx_cont p))).sub (continuous_const.mul (hpylvy_cont p)))))
      (Integrable.sub (hdψ_int p) hrhs_int) fun ω hω ↦ ?_
    rw [timeFourier_sub (f := deriv fun r ↦ ψ r p) (g := rhsψ) (hdψ_int p) hrhs_int,
      timeFourier_deriv (hψ_int p) ((hψ_t p).differentiable one_ne_zero) (hdψ_int p)]
    dsimp only [rhsψ]
    rw [pml2_psi_rhs_tf (hxxu_int p) (hyyu_int p) (hpxlvx_int p) (hpylvy_int p)
      (fun ξ ↦ hxx_comm ξ p) (fun ξ ↦ hyy_comm ξ p) (fun ξ ↦ hlvx_comm ξ p)
      (fun ξ ↦ hlvy_comm ξ p)]
    exact sub_eq_zero.mpr (halg ω hω p).2.2.1
  let lhsU : ℝ → ℂ := fun s ↦ (iteratedDeriv 2 (fun r ↦ u r p) s +
    ((lam.dampX (p 0) : ℂ) + (lam.dampY (p 1) : ℂ)) * deriv (fun r ↦ u r p) s) +
    (lam.dampX (p 0) : ℂ) * (lam.dampY (p 1) : ℂ) * u s p
  let rhsU : ℝ → ℂ := fun s ↦ (((μ : ℂ) / (ρ : ℂ)) *
      (secondPartialXC (u s) p + secondPartialYC (u s) p) -
    (μ : ℂ) * (partialXC (fun q ↦ (lam.dampX (q 0) : ℂ) * vx s q) p +
      partialYC (fun q ↦ (lam.dampY (q 1) : ℂ) * vy s q) p)) + ψ s p
  have hu_res : (fun s ↦ lhsU s - rhsU s) = 0 := by
    have hlhs_int : Integrable lhsU :=
      ((hddu_int p).add ((hdu_int p).const_mul _)).add (integrable_mul_mul_left _ _ (hu_int p))
    have hrhs_int : Integrable rhsU :=
      ((((hxxu_int p).add (hyyu_int p)).const_mul _).sub
        (((hpxlvx_int p).add (hpylvy_int p)).const_mul _)).add (hψ_int p)
    have hcl : Continuous lhsU :=
      (((hu_t p).continuous_iteratedDeriv 2 le_rfl).add
        (continuous_const.mul (contDiff_one_continuous_deriv ((hu_t p).of_le one_le_two)))).add
        (continuous_const.mul (hu_t p).continuous)
    have hcr : Continuous rhsU :=
      ((continuous_const.mul ((hxxu_cont p).add (hyyu_cont p))).sub
        (continuous_const.mul ((hpxlvx_cont p).add (hpylvy_cont p)))).add (hψ_t p).continuous
    refine eq_zero_of_timeFourier_ne_zero (hcl.sub hcr) (Integrable.sub hlhs_int hrhs_int)
      fun ω hω ↦ ?_
    rw [timeFourier_sub (f := lhsU) (g := rhsU) hlhs_int hrhs_int]
    dsimp only [lhsU, rhsU]
    rw [pml2_u_lhs_tf (hu_t p) (hu_int p) (hdu_int p) (hddu_int p), pml2_u_rhs_tf (hxxu_int p)
      (hyyu_int p) (hpxlvx_int p) (hpylvy_int p) (hψ_int p) (fun ξ ↦ hxx_comm ξ p)
      (fun ξ ↦ hyy_comm ξ p) (fun ξ ↦ hlvx_comm ξ p) (fun ξ ↦ hlvy_comm ξ p),
      ← laplacianC_def, ← divergence2DC_def]
    exact sub_eq_zero.mpr (halg ω hω p).2.2.2
  refine ⟨hvx, hvy, sub_eq_zero.mp (congrFun hψ_res t), ?_⟩
  have hu_pt := sub_eq_zero.mp (congrFun hu_res t)
  simpa only [lhsU, rhsU, ← laplacianC_def, ← divergence2DC_def] using hu_pt

private theorem hasDerivAt_partialDir_coord {v : ℝ → Space2D → Space2D}
    (hv : ContDiff ℝ 2 (Function.uncurry v)) (i : Fin 2) (dir : Space2D) (t : ℝ) (p : Space2D) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun q ↦ v s q i) p dir)
      (fderiv ℝ (fun q ↦ deriv (fun s ↦ v s q i) t) p dir) t := by
  have hvc : ContDiff ℝ 2 (fun x : ℝ × Space2D ↦ v x.1 x.2 i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).contDiff.comp hv
  have hvc_min : ContDiffAt ℝ (minSmoothness ℝ 2) (fun x : ℝ × Space2D ↦ v x.1 x.2 i) (t, p) := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using
      (hvc.contDiffAt : ContDiffAt ℝ 2 (fun x : ℝ × Space2D ↦ v x.1 x.2 i) (t, p))
  have hsp := (hasDerivAt_spatialFDeriv hvc_min).clm_apply (hasDerivAt_const t dir)
  have hsp0 := hsp.congr_deriv (by rw [map_zero, add_zero])
  have hev : (fun s ↦ spatialFDeriv (fun x : ℝ × Space2D ↦ v x.1 x.2 i) p s dir) =
      fun s ↦ fderiv ℝ (fun q ↦ v s q i) p dir := funext fun s ↦ by
    have hs : DifferentiableAt ℝ (fun x : ℝ × Space2D ↦ v x.1 x.2 i) (s, p) :=
      (hvc.differentiable (by norm_num)).differentiableAt
    rw [fderiv_timeSlice hs]
  have hcur : timeFDeriv (fun x : ℝ × Space2D ↦ v x.1 x.2 i) t =ᶠ[𝓝 p]
      fun q ↦ deriv (fun s ↦ v s q i) t := by
    filter_upwards with q
    have hq : DifferentiableAt ℝ (fun x : ℝ × Space2D ↦ v x.1 x.2 i) (t, q) :=
      (hvc.differentiable (by norm_num)).differentiableAt
    exact (hasDerivAt_parameterCurve hq).deriv.symm
  rw [hev] at hsp0
  exact hsp0.congr_deriv (by rw [hcur.fderiv_eq])

/-- Coupling theorem from Section 3.1–3.2: every sufficiently smooth (`C²` in space-time) solution
`(u, ψ₁, v)` of the first-order PML system `\label{1orderpml}` solves the second-order PML system
`\label{2orderpml}` with auxiliary variable
`ψ₂(t, p) = μ (λ_y(y) ∂_x v_x(t, p) + λ_x(x) ∂_y v_y(t, p))`. -/
theorem isSecondOrderPML_of_isFirstOrderPML {μ ρ : ℝ} (hρ : ρ ≠ 0) {lam : PMLDamping}
    {u ψ₁ : ℝ → Space2D → ℝ} {v : ℝ → Space2D → Space2D}
    (hpml : IsFirstOrderPML μ ρ lam u ψ₁ v)
    (hlamX : ContDiff ℝ 1 lam.dampX) (hlamY : ContDiff ℝ 1 lam.dampY)
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (hv : ContDiff ℝ 2 (Function.uncurry v)) :
    let ψ₂ : ℝ → Space2D → ℝ := fun t p ↦
      μ * (lam.dampY (p 1) * partialX (fun q ↦ v t q 0) p +
        lam.dampX (p 0) * partialY (fun q ↦ v t q 1) p)
    IsSecondOrderPML μ ρ lam u ψ₂ v := by
  intro ψ₂ t p
  have h1 := (hpml t p).1
  have hu_sp : ContDiff ℝ 2 (u t) := (hu.comp (contDiff_const.prodMk contDiff_id)).of_le le_rfl
  let gvx : Space2D → ℝ := fun q ↦ lam.dampX (q 0) * v t q 0
  let gvy : Space2D → ℝ := fun q ↦ lam.dampY (q 1) * v t q 1
  have hgvx_diff : DifferentiableAt ℝ gvx p :=
    ((hlamX.differentiable one_ne_zero (p 0)).comp p
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).differentiableAt).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).differentiableAt.comp p
        ((hv.differentiable (by norm_num)).differentiableAt.comp p
          ((differentiableAt_const t).prodMk differentiableAt_id)))
  have hgvy_diff : DifferentiableAt ℝ gvy p :=
    ((hlamY.differentiable one_ne_zero (p 1)).comp p
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).differentiableAt).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).differentiableAt.comp p
        ((hv.differentiable (by norm_num)).differentiableAt.comp p
          ((differentiableAt_const t).prodMk differentiableAt_id)))
  refine ⟨h1, ?_, ?_⟩
  · have hspX : HasDerivAt (fun s ↦ partialX (fun q ↦ v s q 0) p)
        (partialX (fun q ↦ deriv (fun s ↦ v s q 0) t) p) t :=
      hasDerivAt_partialDir_coord hv 0 eX t p
    have hspY : HasDerivAt (fun s ↦ partialY (fun q ↦ v s q 1) p)
        (partialY (fun q ↦ deriv (fun s ↦ v s q 1) t) p) t :=
      hasDerivAt_partialDir_coord hv 1 eY t p
    have hψ_deriv : deriv (fun s ↦ ψ₂ s p) t =
        μ * (lam.dampY (p 1) * partialX (fun q ↦ deriv (fun s ↦ v s q 0) t) p +
          lam.dampX (p 0) * partialY (fun q ↦ deriv (fun s ↦ v s q 1) t) p) :=
      (((hspX.const_mul (lam.dampY (p 1))).add
        (hspY.const_mul (lam.dampX (p 0)))).const_mul μ).deriv
    have hev0 : (fun q ↦ deriv (fun s ↦ v s q 0) t) =
        fun q ↦ ρ⁻¹ * partialX (u t) q - lam.dampX (q 0) * v t q 0 := funext fun q ↦ by
      have hv_q : DifferentiableAt ℝ (fun s ↦ v s q) t :=
        ((hv.differentiable (by norm_num)).differentiableAt).comp t
          (differentiableAt_id.prodMk (differentiableAt_const q))
      rw [deriv_coord_space2D hv_q 0, (hpml t q).1, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        ← partialX_eq_gradient (u t) q, hadamardPML_def, pt2D_zero]
    have hev1 : (fun q ↦ deriv (fun s ↦ v s q 1) t) =
        fun q ↦ ρ⁻¹ * partialY (u t) q - lam.dampY (q 1) * v t q 1 := funext fun q ↦ by
      have hv_q : DifferentiableAt ℝ (fun s ↦ v s q) t :=
        ((hv.differentiable (by norm_num)).differentiableAt).comp t
          (differentiableAt_id.prodMk (differentiableAt_const q))
      rw [deriv_coord_space2D hv_q 1, (hpml t q).1, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        ← partialY_eq_gradient (u t) q, hadamardPML_def, pt2D_one]
    have hu_px_diff : DifferentiableAt ℝ (fun q ↦ ρ⁻¹ * partialX (u t) q) p :=
      (((hu_sp.fderiv_right (by norm_num)).clm_apply contDiff_const).differentiable
        one_ne_zero p).const_mul ρ⁻¹
    have hu_py_diff : DifferentiableAt ℝ (fun q ↦ ρ⁻¹ * partialY (u t) q) p :=
      (((hu_sp.fderiv_right (by norm_num)).clm_apply contDiff_const).differentiable
        one_ne_zero p).const_mul ρ⁻¹
    have hpx_eq : partialX (fun q ↦ ρ⁻¹ * partialX (u t) q - lam.dampX (q 0) * v t q 0) p =
        ρ⁻¹ * secondPartialX (u t) p - partialX gvx p := by
      have hsub : (fun q ↦ ρ⁻¹ * partialX (u t) q - lam.dampX (q 0) * v t q 0) =
          fun q ↦ (ρ⁻¹ * partialX (u t) q) + (-gvx) q := funext fun q ↦ sub_eq_add_neg _ _
      have hsec : partialX (partialX (u t)) p = secondPartialX (u t) p := rfl
      rw [hsub, partialX_add hu_px_diff hgvx_diff.neg, partialX_const_mul, hsec,
        partialX_def (-gvx), fderiv_neg, neg_apply, ← partialX_def gvx, sub_eq_add_neg]
    have hpy_eq : partialY (fun q ↦ ρ⁻¹ * partialY (u t) q - lam.dampY (q 1) * v t q 1) p =
        ρ⁻¹ * secondPartialY (u t) p - partialY gvy p := by
      have hsub : (fun q ↦ ρ⁻¹ * partialY (u t) q - lam.dampY (q 1) * v t q 1) =
          fun q ↦ (ρ⁻¹ * partialY (u t) q) + (-gvy) q := funext fun q ↦ sub_eq_add_neg _ _
      have hsec : partialY (partialY (u t)) p = secondPartialY (u t) p := rfl
      rw [hsub, partialY_add hu_py_diff hgvy_diff.neg, partialY_const_mul, hsec,
        partialY_def (-gvy), fderiv_neg, neg_apply, ← partialY_def gvy, sub_eq_add_neg]
    rw [hψ_deriv, hev0, hev1, hpx_eq, hpy_eq]
    dsimp only [gvx, gvy]
    ring
  · have hv_min : ContDiffAt ℝ (minSmoothness ℝ 2) (Function.uncurry v) (t, p) := by
      simpa only [minSmoothness_of_isRCLikeNormedField] using
        (hv.contDiffAt : ContDiffAt ℝ 2 (Function.uncurry v) (t, p))
    have hsp := hasDerivAt_spatialFDeriv hv_min
    have hdiv_der : HasDerivAt (fun s ↦ divergence2D (v s) p)
        (divergence2D (fun q ↦ deriv (fun s ↦ v s q) t) p) t := by
      have hev_s : (fun s ↦ spatialFDeriv (Function.uncurry v) p s) =
          fun s ↦ fderiv ℝ (v s) p := funext fun s ↦
        (fderiv_timeSlice ((hv.differentiable (by norm_num)).differentiableAt (x := (s, p)))).symm
      have hcur : timeFDeriv (Function.uncurry v) t =ᶠ[𝓝 p] fun q ↦ deriv (fun s ↦ v s q) t := by
        filter_upwards with q
        exact (hasDerivAt_parameterCurve
          ((hv.differentiable (by norm_num)).differentiableAt (x := (t, q)))).deriv.symm
      have hspX := (hsp.clm_apply (hasDerivAt_const t eX)).congr_deriv (by rw [map_zero])
      have hspY := (hsp.clm_apply (hasDerivAt_const t eY)).congr_deriv (by rw [map_zero])
      have hx := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt.comp_hasDerivAt t hspX
      have hy := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt.comp_hasDerivAt t hspY
      simp_rw [hev_s, Function.comp_def] at hx hy
      have hsum := hx.fun_add hy
      have hfun : (fun s ↦ (fderiv ℝ (v s) p eX) 0 + (fderiv ℝ (v s) p eY) 1) =
          fun s ↦ divergence2D (v s) p := rfl
      rw [PiLp.proj_apply, PiLp.proj_apply] at hsum
      exact (hfun ▸ hsum).congr_deriv (by simp only [divergence2D_def, hcur.fderiv_eq, add_zero])
    have hu_t : ContDiff ℝ 2 (fun s ↦ u s p) := hu.comp (contDiff_id.prodMk contDiff_const)
    have h3_eq : deriv (fun s ↦ u s p) = fun s ↦
        μ * divergence2D (v s) p - (lam.dampX (p 0) + lam.dampY (p 1)) * u s p + ψ₁ s p :=
      funext fun s ↦ (hpml s p).2.2
    have hψ_diff_t : DifferentiableAt ℝ (fun s ↦ ψ₁ s p) t := by
      have hψ_eq : (fun s ↦ ψ₁ s p) = fun s ↦ deriv (fun r ↦ u r p) s -
          (μ * divergence2D (v s) p - (lam.dampX (p 0) + lam.dampY (p 1)) * u s p) :=
        funext fun s ↦ by rw [congrFun h3_eq s]; ring
      have hd1 : DifferentiableAt ℝ (deriv fun r ↦ u r p) t := by
        have heq : (deriv fun r ↦ u r p) = fun r ↦ fderiv ℝ (fun s ↦ u s p) r 1 :=
          funext fun r ↦ (fderiv_apply_one_eq_deriv).symm
        rw [heq]
        exact ((hu_t.fderiv_right (by norm_num)).clm_apply contDiff_const).differentiable
          one_ne_zero t
      rw [hψ_eq]
      exact hd1.sub ((hdiv_der.differentiableAt.const_mul μ).sub
        (((hu_t.differentiable (by norm_num)) t).const_mul _))
    have hd_all : HasDerivAt (fun s ↦ μ * divergence2D (v s) p -
          (lam.dampX (p 0) + lam.dampY (p 1)) * u s p + ψ₁ s p)
        (μ * divergence2D (fun q ↦ deriv (fun s ↦ v s q) t) p -
          (lam.dampX (p 0) + lam.dampY (p 1)) * deriv (fun s ↦ u s p) t +
          deriv (fun s ↦ ψ₁ s p) t) t :=
      (((hdiv_der.const_mul μ).sub
        (((hu_t.differentiable (by norm_num)) t).hasDerivAt.const_mul _)).add hψ_diff_t.hasDerivAt)
    have hutt : iteratedDeriv 2 (fun s ↦ u s p) t =
        μ * divergence2D (fun q ↦ deriv (fun s ↦ v s q) t) p -
          (lam.dampX (p 0) + lam.dampY (p 1)) * deriv (fun s ↦ u s p) t +
          deriv (fun s ↦ ψ₁ s p) t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hd_all.congr_of_eventuallyEq (Filter.Eventually.of_forall (congrFun h3_eq))).deriv
    have hv_eq : (fun q ↦ deriv (fun s ↦ v s q) t) =
        fun q ↦ ρ⁻¹ • ∇ (u t) q - hadamardPML lam (v t) q := funext fun q ↦ (hpml t q).1
    have hdiv_split : divergence2D (fun q ↦ ρ⁻¹ • ∇ (u t) q - hadamardPML lam (v t) q) p =
        ρ⁻¹ * Δ (u t) p - divergence2D (hadamardPML lam (v t)) p := by
      have hgrad_cd : ContDiff ℝ 1 (∇ (u t)) :=
        (toDual ℝ Space2D).symm.contDiff.comp (hu_sp.fderiv_right (by norm_num))
      have hgrad_diff : DifferentiableAt ℝ (fun q ↦ ρ⁻¹ • ∇ (u t) q) p :=
        (hgrad_cd.differentiable one_ne_zero p).const_smul ρ⁻¹
      let ghad : Space2D → Space2D := hadamardPML lam (v t)
      have hghad_diff : DifferentiableAt ℝ ghad p := by
        have hpt : ghad = fun q ↦ gvx q • eX + gvy q • eY :=
          funext fun q ↦ by ext i; fin_cases i <;> simp [ghad, gvx, gvy, hadamardPML_def]
        rw [hpt]; exact (hgvx_diff.smul_const eX).add (hgvy_diff.smul_const eY)
      have hsub_fun : (fun q ↦ ρ⁻¹ • ∇ (u t) q - hadamardPML lam (v t) q) =
          fun q ↦ ρ⁻¹ • ∇ (u t) q + (-ghad) q := funext fun q ↦ sub_eq_add_neg _ _
      have hdiv_grad : divergence2D (∇ (u t)) p = Δ (u t) p := by
        rw [divergence2D_eq_add_partial (hgrad_cd.differentiable one_ne_zero p),
          laplacian_eq_secondPartialX_add_secondPartialY hu_sp.contDiffAt,
          secondPartialX_def, secondPartialY_def]
        congr 1
        · congr 1; ext q; exact (partialX_eq_gradient (u t) q).symm
        · congr 1; ext q; exact (partialY_eq_gradient (u t) q).symm
      have hdiv_neg : divergence2D (-ghad) p = -divergence2D ghad p := by
        rw [divergence2D_def (-ghad), divergence2D_def ghad, fderiv_neg, neg_apply, neg_apply,
          PiLp.neg_apply, PiLp.neg_apply]
        ring
      rw [hsub_fun, divergence2D_add hgrad_diff hghad_diff.neg, divergence2D_const_smul,
        hdiv_grad, hdiv_neg]
      dsimp only [ghad]
      ring
    rw [hutt, hv_eq, hdiv_split, (hpml t p).2.1]
    have h_mul : μ * (ρ⁻¹ * Δ (u t) p) = (μ / ρ) * Δ (u t) p := by field_simp [hρ]
    dsimp only [ψ₂]
    linarith [h_mul]

end SecondOrderPMLFourierAndCoupling

end

end Papers.arxiv_2411_12443
