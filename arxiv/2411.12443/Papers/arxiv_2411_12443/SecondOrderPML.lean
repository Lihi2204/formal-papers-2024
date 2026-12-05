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

public import Papers.arxiv_2411_12443.FirstOrderPML

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Second-Order PML PDE Systems and Algebraic Frequency Equivalence (`arXiv:2411.12443`)

Formalization of the second-order perfectly matched layer (PML) partial differential equations
from Section 3.2 (`\label{deformation-equation}`–`\label{2orderpml}`, lines 304–360) of
`main.tex` (`arXiv:2411.12443`):

1. **Second-order PML systems**: real-valued time-domain system `IsSecondOrderPML`,
complex-valued time-domain system `IsSecondOrderPMLC`, and
   stretched-coordinate frequency-domain system `IsSecondOrderPMLFreq` (eqs. (228), (313), (341)).
2. **Undamped interior reduction and real-to-complex embedding**:
   `isSecondOrderPML_zero_implies_isAcousticWaveSol` and `isSecondOrderPMLC_ofReal_iff`.
3. **Algebraic stretched-coordinate equivalence**: `isSecondOrderPMLFreq_iff_algebraic` proving
   equivalence of eqs. (228), (313), and (341) with their cleared-denominator transforms
   (lines 317–349).

## Main declarations

* `Papers.arxiv_2411_12443.IsSecondOrderPML`,
  `Papers.arxiv_2411_12443.isSecondOrderPML_iff`,
  `Papers.arxiv_2411_12443.IsSecondOrderPMLC`,
  `Papers.arxiv_2411_12443.isSecondOrderPMLC_iff`,
  `Papers.arxiv_2411_12443.IsSecondOrderPMLFreq`,
  `Papers.arxiv_2411_12443.isSecondOrderPMLFreq_iff`,
  `Papers.arxiv_2411_12443.isSecondOrderPML_zero_implies_isAcousticWaveSol`,
  `Papers.arxiv_2411_12443.isSecondOrderPMLC_ofReal_iff`,
  `Papers.arxiv_2411_12443.isSecondOrderPMLFreq_iff_algebraic`.

## Source correspondence

* `main.tex` (`arXiv:2411.12443`), Section 3.2
  (`\label{deformation-equation}`–`\label{2orderpml}`, lines 304–360):
  `IsSecondOrderPML`, `IsSecondOrderPMLC`, `IsSecondOrderPMLFreq`,
  `isSecondOrderPMLFreq_iff_algebraic`.

## Formalization Notes

None. (Note: line 318 prints `v_y` without its Fourier star superscript `v_y^*`; eq. (318) is
formalized faithfully with `vyStar`.)
-/

@[expose] public section

namespace Papers.arxiv_2411_12443

open Complex Filter InnerProductSpace MeasureTheory Real Set
open scoped Gradient Laplacian Topology

noncomputable section

section Helpers

private theorem partialDir_ofReal_eq {f : Space2D → ℝ} {p v : Space2D}
    (hf : DifferentiableAt ℝ f p) :
    ((fderiv ℝ f p v : ℝ) : ℂ) = fderiv ℝ (fun q ↦ (f q : ℂ)) p v := by
  have hc : HasFDerivAt (fun q ↦ (f q : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ f p)) p :=
    Complex.ofRealCLM.hasFDerivAt.comp p hf.hasFDerivAt
  rw [hc.fderiv, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]

private theorem partialX_ofReal_eq_partialXC {f : Space2D → ℝ} {p : Space2D}
    (hf : DifferentiableAt ℝ f p) :
    (partialX f p : ℂ) = partialXC (fun q ↦ (f q : ℂ)) p :=
  partialDir_ofReal_eq hf

private theorem partialY_ofReal_eq_partialYC {f : Space2D → ℝ} {p : Space2D}
    (hf : DifferentiableAt ℝ f p) :
    (partialY f p : ℂ) = partialYC (fun q ↦ (f q : ℂ)) p :=
  partialDir_ofReal_eq hf

private theorem secondPartialDir_ofReal_eq {f : Space2D → ℝ} {p dir : Space2D}
    (hf : ContDiffAt ℝ 2 f p) :
    ((fderiv ℝ (fun q ↦ fderiv ℝ f q dir) p dir : ℝ) : ℂ) =
      fderiv ℝ (fun q ↦ fderiv ℝ (fun r ↦ (f r : ℂ)) q dir) p dir := by
  have hpx_diff : DifferentiableAt ℝ (fun q ↦ fderiv ℝ f q dir) p := by
    have hfd : DifferentiableAt ℝ (fderiv ℝ f) p :=
      (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
    exact (ContinuousLinearMap.apply ℝ ℝ dir).differentiableAt.comp p hfd
  have hnear : (fun q ↦ fderiv ℝ (fun r ↦ (f r : ℂ)) q dir) =ᶠ[𝓝 p]
      fun q ↦ ((fderiv ℝ f q dir : ℝ) : ℂ) := by
    have hcd : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 1 f q := (hf.of_le one_le_two).eventually (by norm_num)
    filter_upwards [hcd] with q hq
    exact (partialDir_ofReal_eq (hq.differentiableAt one_ne_zero)).symm
  rw [hnear.fderiv_eq, ← partialDir_ofReal_eq hpx_diff]

private theorem secondPartialX_ofReal_eq_secondPartialXC {f : Space2D → ℝ} {p : Space2D}
    (hf : ContDiffAt ℝ 2 f p) :
    (secondPartialX f p : ℂ) = secondPartialXC (fun q ↦ (f q : ℂ)) p :=
  secondPartialDir_ofReal_eq hf

private theorem secondPartialY_ofReal_eq_secondPartialYC {f : Space2D → ℝ} {p : Space2D}
    (hf : ContDiffAt ℝ 2 f p) :
    (secondPartialY f p : ℂ) = secondPartialYC (fun q ↦ (f q : ℂ)) p :=
  secondPartialDir_ofReal_eq hf

private theorem deriv_ofReal_eq {f : ℝ → ℝ} {t : ℝ} (hf : DifferentiableAt ℝ f t) :
    ((deriv f t : ℝ) : ℂ) = deriv (fun s ↦ (f s : ℂ)) t := by
  have hc : HasDerivAt (fun s ↦ (f s : ℂ)) ((deriv f t : ℝ) : ℂ) t := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt
  exact hc.deriv.symm

private theorem deriv_coord_space2D {v : ℝ → Space2D} {t : ℝ} (hv : DifferentiableAt ℝ v t)
    (i : Fin 2) :
    deriv (fun s ↦ v s i) t = deriv v t i :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).hasFDerivAt.comp_hasDerivAt t
    hv.hasDerivAt).deriv

private theorem vec_eq_coord_iff (a b : Space2D) :
    a = b ↔ a 0 = b 0 ∧ a 1 = b 1 := by
  constructor
  · intro h; rw [h]; exact ⟨rfl, rfl⟩
  · intro ⟨h0, h1⟩; ext i; fin_cases i <;> assumption

private theorem deriv_vec_ofReal_iff {ρ : ℝ} {lam : PMLDamping} {u : ℝ → Space2D → ℝ}
    {v : ℝ → Space2D → Space2D} {t : ℝ} {p : Space2D}
    (hu_x : DifferentiableAt ℝ (u t) p) (hv_t : DifferentiableAt ℝ (fun s ↦ v s p) t) :
    deriv (fun s ↦ v s p) t = ρ⁻¹ • ∇ (u t) p - hadamardPML lam (v t) p ↔
      (deriv (fun s ↦ (v s p 0 : ℂ)) t =
          (ρ : ℂ)⁻¹ * partialXC (fun q ↦ (u t q : ℂ)) p -
          (lam.dampX (p 0) : ℂ) * (v t p 0 : ℂ) ∧
       deriv (fun s ↦ (v s p 1 : ℂ)) t =
          (ρ : ℂ)⁻¹ * partialYC (fun q ↦ (u t q : ℂ)) p -
          (lam.dampY (p 1) : ℂ) * (v t p 1 : ℂ)) := by
  have hdv0 : DifferentiableAt ℝ (fun s ↦ v s p 0) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).differentiableAt.comp t hv_t
  have hdv1 : DifferentiableAt ℝ (fun s ↦ v s p 1) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).differentiableAt.comp t hv_t
  rw [← deriv_ofReal_eq hdv0, ← deriv_ofReal_eq hdv1,
    deriv_coord_space2D hv_t 0, deriv_coord_space2D hv_t 1,
    ← partialX_ofReal_eq_partialXC hu_x, ← partialY_ofReal_eq_partialYC hu_x, vec_eq_coord_iff]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hadamardPML_def, pt2D_zero,
    pt2D_one, ← partialX_eq_gradient, ← partialY_eq_gradient]
  exact and_congr
    (by rw [← Complex.ofReal_inj]; push_cast; rfl)
    (by rw [← Complex.ofReal_inj]; push_cast; rfl)

private theorem stretch_mul_neg_I_mul_iff {lam ω : ℝ} (hω : ω ≠ 0) (v rhs : ℂ) :
    -(Complex.I * ω) * v = (pmlStretchFactor lam ω)⁻¹ * rhs ↔
      -(Complex.I * ω) * v = rhs - (lam : ℂ) * v := by
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hs := pmlStretchFactor_ne_zero lam ω
  have hmul_id : pmlStretchFactor lam ω * (-(Complex.I * ω) * v) =
      -(Complex.I * ω) * v + (lam : ℂ) * v := by
    rw [pmlStretchFactor_def]
    field_simp [hωc]
    linear_combination (lam : ℂ) * v * (-(Complex.I_sq))
  constructor
  · intro h
    have h1 : pmlStretchFactor lam ω * (-(Complex.I * ω) * v) =
        pmlStretchFactor lam ω * ((pmlStretchFactor lam ω)⁻¹ * rhs) :=
      congrArg (fun z ↦ pmlStretchFactor lam ω * z) h
    rw [hmul_id, ← mul_assoc, mul_inv_cancel₀ hs, one_mul] at h1
    linear_combination h1
  · intro h
    have h1 : pmlStretchFactor lam ω * (-(Complex.I * ω) * v) = rhs := by
      rw [hmul_id]; linear_combination h
    have h2 : (pmlStretchFactor lam ω)⁻¹ * (pmlStretchFactor lam ω * (-(Complex.I * ω) * v)) =
        (pmlStretchFactor lam ω)⁻¹ * rhs :=
      congrArg (fun z ↦ (pmlStretchFactor lam ω)⁻¹ * z) h1
    rwa [← mul_assoc, inv_mul_cancel₀ hs, one_mul] at h2

end Helpers

section SecondOrderPML

/-- Second-order PML time-domain system (`\label{2orderpml}`, lines 352–360) for real-valued
fields `(u, ψ, v)` and constant layer parameters `(μ, ρ)`. -/
def IsSecondOrderPML (μ ρ : ℝ) (lam : PMLDamping) (u ψ : ℝ → Space2D → ℝ)
    (v : ℝ → Space2D → Space2D) : Prop :=
  ∀ t p,
    deriv (fun s ↦ v s p) t = ρ⁻¹ • ∇ (u t) p - hadamardPML lam (v t) p ∧
    deriv (fun s ↦ ψ s p) t =
      μ * ((lam.dampY (p 1) / ρ) * secondPartialX (u t) p +
        (lam.dampX (p 0) / ρ) * secondPartialY (u t) p -
        lam.dampY (p 1) * partialX (fun q ↦ lam.dampX (q 0) * v t q 0) p -
        lam.dampX (p 0) * partialY (fun q ↦ lam.dampY (q 1) * v t q 1) p) ∧
    iteratedDeriv 2 (fun s ↦ u s p) t + (lam.dampX (p 0) + lam.dampY (p 1)) *
        deriv (fun s ↦ u s p) t + lam.dampX (p 0) * lam.dampY (p 1) * u t p =
      (μ / ρ) * Δ (u t) p - μ * divergence2D (hadamardPML lam (v t)) p + ψ t p

/-- Definitional unfolding of `IsSecondOrderPML`. -/
@[simp, grind =]
theorem isSecondOrderPML_iff (μ ρ : ℝ) (lam : PMLDamping) (u ψ : ℝ → Space2D → ℝ)
    (v : ℝ → Space2D → Space2D) :
    IsSecondOrderPML μ ρ lam u ψ v ↔
      ∀ t p,
        deriv (fun s ↦ v s p) t = ρ⁻¹ • ∇ (u t) p - hadamardPML lam (v t) p ∧
        deriv (fun s ↦ ψ s p) t =
          μ * ((lam.dampY (p 1) / ρ) * secondPartialX (u t) p +
            (lam.dampX (p 0) / ρ) * secondPartialY (u t) p -
            lam.dampY (p 1) * partialX (fun q ↦ lam.dampX (q 0) * v t q 0) p -
            lam.dampX (p 0) * partialY (fun q ↦ lam.dampY (q 1) * v t q 1) p) ∧
        iteratedDeriv 2 (fun s ↦ u s p) t + (lam.dampX (p 0) + lam.dampY (p 1)) *
            deriv (fun s ↦ u s p) t + lam.dampX (p 0) * lam.dampY (p 1) * u t p =
          (μ / ρ) * Δ (u t) p - μ * divergence2D (hadamardPML lam (v t)) p + ψ t p := Iff.rfl

/-- Complex-valued time-domain second-order PML system. -/
def IsSecondOrderPMLC (μ ρ : ℝ) (lam : PMLDamping) (u ψ vx vy : ℝ → Space2D → ℂ) : Prop :=
  ∀ t p,
    deriv (fun s ↦ vx s p) t = (ρ : ℂ)⁻¹ * partialXC (u t) p - (lam.dampX (p 0) : ℂ) * vx t p ∧
    deriv (fun s ↦ vy s p) t = (ρ : ℂ)⁻¹ * partialYC (u t) p - (lam.dampY (p 1) : ℂ) * vy t p ∧
    deriv (fun s ↦ ψ s p) t =
      (μ : ℂ) * (((lam.dampY (p 1) : ℂ) / (ρ : ℂ)) * secondPartialXC (u t) p +
        ((lam.dampX (p 0) : ℂ) / (ρ : ℂ)) * secondPartialYC (u t) p -
        (lam.dampY (p 1) : ℂ) * partialXC (fun q ↦ (lam.dampX (q 0) : ℂ) * vx t q) p -
        (lam.dampX (p 0) : ℂ) * partialYC (fun q ↦ (lam.dampY (q 1) : ℂ) * vy t q) p) ∧
    iteratedDeriv 2 (fun s ↦ u s p) t +
        ((lam.dampX (p 0) : ℂ) + (lam.dampY (p 1) : ℂ)) * deriv (fun s ↦ u s p) t +
        (lam.dampX (p 0) : ℂ) * (lam.dampY (p 1) : ℂ) * u t p =
      ((μ : ℂ) / (ρ : ℂ)) * laplacianC (u t) p -
        (μ : ℂ) * divergence2DC (fun q ↦ (lam.dampX (q 0) : ℂ) * vx t q)
          (fun q ↦ (lam.dampY (q 1) : ℂ) * vy t q) p + ψ t p

/-- Definitional unfolding of `IsSecondOrderPMLC`. -/
@[simp, grind =]
theorem isSecondOrderPMLC_iff (μ ρ : ℝ) (lam : PMLDamping) (u ψ vx vy : ℝ → Space2D → ℂ) :
    IsSecondOrderPMLC μ ρ lam u ψ vx vy ↔
      ∀ t p,
        deriv (fun s ↦ vx s p) t = (ρ : ℂ)⁻¹ * partialXC (u t) p - (lam.dampX (p 0) : ℂ) * vx t p ∧
        deriv (fun s ↦ vy s p) t = (ρ : ℂ)⁻¹ * partialYC (u t) p - (lam.dampY (p 1) : ℂ) * vy t p ∧
        deriv (fun s ↦ ψ s p) t =
          (μ : ℂ) * (((lam.dampY (p 1) : ℂ) / (ρ : ℂ)) * secondPartialXC (u t) p +
            ((lam.dampX (p 0) : ℂ) / (ρ : ℂ)) * secondPartialYC (u t) p -
            (lam.dampY (p 1) : ℂ) * partialXC (fun q ↦ (lam.dampX (q 0) : ℂ) * vx t q) p -
            (lam.dampX (p 0) : ℂ) * partialYC (fun q ↦ (lam.dampY (q 1) : ℂ) * vy t q) p) ∧
        iteratedDeriv 2 (fun s ↦ u s p) t +
            ((lam.dampX (p 0) : ℂ) + (lam.dampY (p 1) : ℂ)) * deriv (fun s ↦ u s p) t +
            (lam.dampX (p 0) : ℂ) * (lam.dampY (p 1) : ℂ) * u t p =
          ((μ : ℂ) / (ρ : ℂ)) * laplacianC (u t) p -
            (μ : ℂ) * divergence2DC (fun q ↦ (lam.dampX (q 0) : ℂ) * vx t q)
              (fun q ↦ (lam.dampY (q 1) : ℂ) * vy t q) p + ψ t p := Iff.rfl

/-- Frequency-domain stretched-coordinate second-order PML equations (eqs. (228), (313), and
(341)) at `ω ≠ 0`. -/
def IsSecondOrderPMLFreq (μ ρ : ℝ) (lam : PMLDamping)
    (uStar ψStar vxStar vyStar : ℝ → Space2D → ℂ) : Prop :=
  ∀ ω, ω ≠ 0 → ∀ p,
    -(Complex.I * ω) * vxStar ω p =
      (pmlStretchFactor (lam.dampX (p 0)) ω)⁻¹ * (ρ : ℂ)⁻¹ * partialXC (uStar ω) p ∧
    -(Complex.I * ω) * vyStar ω p =
      (pmlStretchFactor (lam.dampY (p 1)) ω)⁻¹ * (ρ : ℂ)⁻¹ * partialYC (uStar ω) p ∧
    -((ω : ℂ) ^ 2) * uStar ω p =
      (μ : ℂ) * ((pmlStretchFactor (lam.dampX (p 0)) ω)⁻¹ *
          partialXC (fun q ↦ -(lam.dampX (q 0) : ℂ) * vxStar ω q +
            (ρ : ℂ)⁻¹ * partialXC (uStar ω) q) p +
        (pmlStretchFactor (lam.dampY (p 1)) ω)⁻¹ *
          partialYC (fun q ↦ -(lam.dampY (q 1) : ℂ) * vyStar ω q +
            (ρ : ℂ)⁻¹ * partialYC (uStar ω) q) p) ∧
    -(Complex.I * ω) * ψStar ω p =
      (μ : ℂ) * (((lam.dampY (p 1) : ℂ) / (ρ : ℂ)) * secondPartialXC (uStar ω) p +
        ((lam.dampX (p 0) : ℂ) / (ρ : ℂ)) * secondPartialYC (uStar ω) p -
        (lam.dampY (p 1) : ℂ) * partialXC (fun q ↦ (lam.dampX (q 0) : ℂ) * vxStar ω q) p -
        (lam.dampX (p 0) : ℂ) * partialYC (fun q ↦ (lam.dampY (q 1) : ℂ) * vyStar ω q) p)

/-- Definitional unfolding of `IsSecondOrderPMLFreq`. -/
@[simp, grind =]
theorem isSecondOrderPMLFreq_iff (μ ρ : ℝ) (lam : PMLDamping)
    (uStar ψStar vxStar vyStar : ℝ → Space2D → ℂ) :
    IsSecondOrderPMLFreq μ ρ lam uStar ψStar vxStar vyStar ↔
      ∀ ω, ω ≠ 0 → ∀ p,
        -(Complex.I * ω) * vxStar ω p =
          (pmlStretchFactor (lam.dampX (p 0)) ω)⁻¹ * (ρ : ℂ)⁻¹ * partialXC (uStar ω) p ∧
        -(Complex.I * ω) * vyStar ω p =
          (pmlStretchFactor (lam.dampY (p 1)) ω)⁻¹ * (ρ : ℂ)⁻¹ * partialYC (uStar ω) p ∧
        -((ω : ℂ) ^ 2) * uStar ω p =
          (μ : ℂ) * ((pmlStretchFactor (lam.dampX (p 0)) ω)⁻¹ *
              partialXC (fun q ↦ -(lam.dampX (q 0) : ℂ) * vxStar ω q +
                (ρ : ℂ)⁻¹ * partialXC (uStar ω) q) p +
            (pmlStretchFactor (lam.dampY (p 1)) ω)⁻¹ *
              partialYC (fun q ↦ -(lam.dampY (q 1) : ℂ) * vyStar ω q +
                (ρ : ℂ)⁻¹ * partialYC (uStar ω) q) p) ∧
        -(Complex.I * ω) * ψStar ω p =
          (μ : ℂ) * (((lam.dampY (p 1) : ℂ) / (ρ : ℂ)) * secondPartialXC (uStar ω) p +
            ((lam.dampX (p 0) : ℂ) / (ρ : ℂ)) * secondPartialYC (uStar ω) p -
            (lam.dampY (p 1) : ℂ) * partialXC (fun q ↦ (lam.dampX (q 0) : ℂ) * vxStar ω q) p -
            (lam.dampX (p 0) : ℂ) * partialYC (fun q ↦ (lam.dampY (q 1) : ℂ) * vyStar ω q) p) :=
  Iff.rfl

/-- Reduction of the undamped second-order PML system (`lam = PMLDamping.zero`, `ψ = 0`) to the
classical constant-coefficient acoustic wave equation `IsAcousticWaveSol c u` (`c² = μ / ρ`). -/
theorem isSecondOrderPML_zero_implies_isAcousticWaveSol {μ ρ c : ℝ} (hc : c ^ 2 = μ / ρ)
    {u : ℝ → Space2D → ℝ} {v : ℝ → Space2D → Space2D}
    (hpml : IsSecondOrderPML μ ρ PMLDamping.zero u (fun _ _ ↦ 0) v) :
    IsAcousticWaveSol c u := by
  intro t p
  have h3 := (hpml t p).2.2
  have hhad : hadamardPML PMLDamping.zero (v t) = fun _ ↦ (0 : Space2D) :=
    funext (hadamardPML_zero (v t))
  rw [hhad, divergence2D_const] at h3
  simp only [PMLDamping.zero_dampX, PMLDamping.zero_dampY, add_zero, zero_mul, mul_zero,
    sub_zero] at h3
  rw [h3, hc]

/-- Exact equivalence between a real-valued `IsSecondOrderPML` solution and its complexified
`IsSecondOrderPMLC` embedding under `C²` regularity. -/
theorem isSecondOrderPMLC_ofReal_iff {μ ρ : ℝ} {lam : PMLDamping} {u ψ : ℝ → Space2D → ℝ}
    {v : ℝ → Space2D → Space2D}
    (hu_x : ∀ t p, ContDiffAt ℝ 2 (u t) p) (hv_x : ∀ t p, DifferentiableAt ℝ (v t) p)
    (hlamX : ∀ x, DifferentiableAt ℝ lam.dampX x) (hlamY : ∀ y, DifferentiableAt ℝ lam.dampY y)
    (hu_t : ∀ p, Differentiable ℝ (fun s ↦ u s p))
    (hdu_t : ∀ p, Differentiable ℝ (deriv fun s ↦ u s p))
    (hψ_t : ∀ t p, DifferentiableAt ℝ (fun s ↦ ψ s p) t)
    (hv_t : ∀ t p, DifferentiableAt ℝ (fun s ↦ v s p) t) :
    IsSecondOrderPML μ ρ lam u ψ v ↔
      IsSecondOrderPMLC μ ρ lam (fun t p ↦ (u t p : ℂ)) (fun t p ↦ (ψ t p : ℂ))
        (fun t p ↦ (v t p 0 : ℂ)) (fun t p ↦ (v t p 1 : ℂ)) := by
  rw [isSecondOrderPML_iff, isSecondOrderPMLC_iff]
  refine forall₂_congr fun t p ↦ ?_
  have hu_dx := (hu_x t p).differentiableAt (by norm_num)
  have hv0_x : DifferentiableAt ℝ (fun q ↦ v t q 0) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).differentiableAt.comp p (hv_x t p)
  have hv1_x : DifferentiableAt ℝ (fun q ↦ v t q 1) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).differentiableAt.comp p (hv_x t p)
  have hlx : DifferentiableAt ℝ (fun q ↦ lam.dampX (q 0) * v t q 0) p :=
    ((hlamX (p 0)).comp p (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).differentiableAt).mul hv0_x
  have hly : DifferentiableAt ℝ (fun q ↦ lam.dampY (q 1) * v t q 1) p :=
    ((hlamY (p 1)).comp p (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).differentiableAt).mul hv1_x
  have hhad_diff : DifferentiableAt ℝ (hadamardPML lam (v t)) p := by
    have heq : hadamardPML lam (v t) = fun q ↦
        (lam.dampX (q 0) * v t q 0) • eX + (lam.dampY (q 1) * v t q 1) • eY :=
      funext fun q ↦ by ext i; fin_cases i <;> simp [hadamardPML_def]
    rw [heq]
    exact (hlx.smul_const eX).add (hly.smul_const eY)
  have h0 : (fun q ↦ ((lam.dampX (q 0) * v t q 0 : ℝ) : ℂ)) =
      fun q ↦ (lam.dampX (q 0) : ℂ) * (v t q 0 : ℂ) := funext fun q ↦ by push_cast; rfl
  have h1 : (fun q ↦ ((lam.dampY (q 1) * v t q 1 : ℝ) : ℂ)) =
      fun q ↦ (lam.dampY (q 1) : ℂ) * (v t q 1 : ℂ) := funext fun q ↦ by push_cast; rfl
  have hpx_l : (partialX (fun q ↦ lam.dampX (q 0) * v t q 0) p : ℂ) =
      partialXC (fun q ↦ (lam.dampX (q 0) : ℂ) * (v t q 0 : ℂ)) p := by
    rw [partialX_ofReal_eq_partialXC hlx, h0]
  have hpy_l : (partialY (fun q ↦ lam.dampY (q 1) * v t q 1) p : ℂ) =
      partialYC (fun q ↦ (lam.dampY (q 1) : ℂ) * (v t q 1 : ℂ)) p := by
    rw [partialY_ofReal_eq_partialYC hly, h1]
  have hdiv_had : (divergence2D (hadamardPML lam (v t)) p : ℂ) =
      divergence2DC (fun q ↦ (lam.dampX (q 0) : ℂ) * (v t q 0 : ℂ))
        (fun q ↦ (lam.dampY (q 1) : ℂ) * (v t q 1 : ℂ)) p := by
    rw [divergence2D_eq_add_partial hhad_diff, divergence2DC_def, Complex.ofReal_add]
    simp only [hadamardPML_def, pt2D_zero, pt2D_one, hpx_l, hpy_l]
  have hlap : (Δ (u t) p : ℂ) = laplacianC (fun q ↦ (u t q : ℂ)) p := by
    rw [laplacian_eq_secondPartialX_add_secondPartialY (hu_x t p), laplacianC_def,
      Complex.ofReal_add, secondPartialX_ofReal_eq_secondPartialXC (hu_x t p),
      secondPartialY_ofReal_eq_secondPartialYC (hu_x t p)]
  have hdd_u : ((iteratedDeriv 2 (fun s ↦ u s p) t : ℝ) : ℂ) =
      iteratedDeriv 2 (fun s ↦ (u s p : ℂ)) t := by
    have hd_eq : deriv (fun r ↦ (u r p : ℂ)) =
        fun s ↦ ((deriv (fun r ↦ u r p) s : ℝ) : ℂ) :=
      funext fun s ↦ (deriv_ofReal_eq (hu_t p s)).symm
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one, hd_eq,
      ← deriv_ofReal_eq (hdu_t p t)]
  rw [deriv_vec_ofReal_iff hu_dx (hv_t t p), and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  rw [← deriv_ofReal_eq (hψ_t t p), ← secondPartialX_ofReal_eq_secondPartialXC (hu_x t p),
    ← secondPartialY_ofReal_eq_secondPartialYC (hu_x t p), ← hpx_l, ← hpy_l, ← hdd_u,
    ← deriv_ofReal_eq (hu_t p t), ← hlap, ← hdiv_had]
  exact and_congr
    (by rw [← Complex.ofReal_inj]; push_cast; rfl)
    (by rw [← Complex.ofReal_inj]; push_cast; rfl)

/-- Algebraic equivalence between the stretched-coordinate second-order PML equations (eqs. (228),
(313), (341)) and their cleared-denominator frequency equations (lines 317–349) under spatial
differentiability of `vx*`, `vy*`, and `∂u*`. -/
theorem isSecondOrderPMLFreq_iff_algebraic {μ ρ : ℝ} {lam : PMLDamping}
    {uStar ψStar vxStar vyStar : ℝ → Space2D → ℂ}
    (hux : ∀ ω p, DifferentiableAt ℝ (partialXC (uStar ω)) p)
    (huy : ∀ ω p, DifferentiableAt ℝ (partialYC (uStar ω)) p)
    (hvx : ∀ ω p, DifferentiableAt ℝ (fun q ↦ (lam.dampX (q 0) : ℂ) * vxStar ω q) p)
    (hvy : ∀ ω p, DifferentiableAt ℝ (fun q ↦ (lam.dampY (q 1) : ℂ) * vyStar ω q) p) :
    IsSecondOrderPMLFreq μ ρ lam uStar ψStar vxStar vyStar ↔
      ∀ ω, ω ≠ 0 → ∀ p,
        -(Complex.I * ω) * vxStar ω p =
          (ρ : ℂ)⁻¹ * partialXC (uStar ω) p - (lam.dampX (p 0) : ℂ) * vxStar ω p ∧
        -(Complex.I * ω) * vyStar ω p =
          (ρ : ℂ)⁻¹ * partialYC (uStar ω) p - (lam.dampY (p 1) : ℂ) * vyStar ω p ∧
        -(Complex.I * ω) * ψStar ω p =
          (μ : ℂ) * (((lam.dampY (p 1) : ℂ) / (ρ : ℂ)) * secondPartialXC (uStar ω) p +
            ((lam.dampX (p 0) : ℂ) / (ρ : ℂ)) * secondPartialYC (uStar ω) p -
            (lam.dampY (p 1) : ℂ) * partialXC (fun q ↦ (lam.dampX (q 0) : ℂ) * vxStar ω q) p -
            (lam.dampX (p 0) : ℂ) * partialYC (fun q ↦ (lam.dampY (q 1) : ℂ) * vyStar ω q) p) ∧
        -((ω : ℂ) ^ 2) * uStar ω p +
            ((lam.dampX (p 0) : ℂ) + (lam.dampY (p 1) : ℂ)) * (-(Complex.I * ω) * uStar ω p) +
            (lam.dampX (p 0) : ℂ) * (lam.dampY (p 1) : ℂ) * uStar ω p =
          ((μ : ℂ) / (ρ : ℂ)) * laplacianC (uStar ω) p -
            (μ : ℂ) * divergence2DC (fun q ↦ (lam.dampX (q 0) : ℂ) * vxStar ω q)
              (fun q ↦ (lam.dampY (q 1) : ℂ) * vyStar ω q) p + ψStar ω p := by
  rw [isSecondOrderPMLFreq_iff]
  refine forall₃_congr fun ω hω p ↦ ?_
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hsx := pmlStretchFactor_ne_zero (lam.dampX (p 0)) ω
  have hsy := pmlStretchFactor_ne_zero (lam.dampY (p 1)) ω
  have hsplitX : partialXC (fun q ↦ -(lam.dampX (q 0) : ℂ) * vxStar ω q +
        (ρ : ℂ)⁻¹ * partialXC (uStar ω) q) p =
      -partialXC (fun q ↦ (lam.dampX (q 0) : ℂ) * vxStar ω q) p +
        (ρ : ℂ)⁻¹ * secondPartialXC (uStar ω) p := by
    let fx : Space2D → ℂ := fun q ↦ (lam.dampX (q 0) : ℂ) * vxStar ω q
    have hadd : (fun q ↦ -(lam.dampX (q 0) : ℂ) * vxStar ω q +
        (ρ : ℂ)⁻¹ * partialXC (uStar ω) q) = -fx + ((ρ : ℂ)⁻¹ • partialXC (uStar ω)) :=
      funext fun q ↦ by simp [fx]
    rw [partialXC_def, hadd, fderiv_add (hvx ω p).neg ((hux ω p).const_smul _),
      add_apply, fderiv_neg, neg_apply, fderiv_const_smul_field, Pi.smul_apply,
      smul_apply, smul_eq_mul, ← partialXC_def, ← secondPartialXC_def]
  have hsplitY : partialYC (fun q ↦ -(lam.dampY (q 1) : ℂ) * vyStar ω q +
        (ρ : ℂ)⁻¹ * partialYC (uStar ω) q) p =
      -partialYC (fun q ↦ (lam.dampY (q 1) : ℂ) * vyStar ω q) p +
        (ρ : ℂ)⁻¹ * secondPartialYC (uStar ω) p := by
    let fy : Space2D → ℂ := fun q ↦ (lam.dampY (q 1) : ℂ) * vyStar ω q
    have hadd : (fun q ↦ -(lam.dampY (q 1) : ℂ) * vyStar ω q +
        (ρ : ℂ)⁻¹ * partialYC (uStar ω) q) = -fy + ((ρ : ℂ)⁻¹ • partialYC (uStar ω)) :=
      funext fun q ↦ by simp [fy]
    rw [partialYC_def, hadd, fderiv_add (hvy ω p).neg ((huy ω p).const_smul _),
      add_apply, fderiv_neg, neg_apply, fderiv_const_smul_field, Pi.smul_apply,
      smul_apply, smul_eq_mul, ← partialYC_def, ← secondPartialYC_def]
  have hvx_eq : (-(Complex.I * ω) * vxStar ω p =
        (pmlStretchFactor (lam.dampX (p 0)) ω)⁻¹ * (ρ : ℂ)⁻¹ * partialXC (uStar ω) p) ↔
      (-(Complex.I * ω) * vxStar ω p =
        (ρ : ℂ)⁻¹ * partialXC (uStar ω) p - (lam.dampX (p 0) : ℂ) * vxStar ω p) := by
    rw [mul_assoc ((pmlStretchFactor (lam.dampX (p 0)) ω)⁻¹)]
    exact stretch_mul_neg_I_mul_iff hω (vxStar ω p) ((ρ : ℂ)⁻¹ * partialXC (uStar ω) p)
  have hvy_eq : (-(Complex.I * ω) * vyStar ω p =
        (pmlStretchFactor (lam.dampY (p 1)) ω)⁻¹ * (ρ : ℂ)⁻¹ * partialYC (uStar ω) p) ↔
      (-(Complex.I * ω) * vyStar ω p =
        (ρ : ℂ)⁻¹ * partialYC (uStar ω) p - (lam.dampY (p 1) : ℂ) * vyStar ω p) := by
    rw [mul_assoc ((pmlStretchFactor (lam.dampY (p 1)) ω)⁻¹)]
    exact stretch_mul_neg_I_mul_iff hω (vyStar ω p) ((ρ : ℂ)⁻¹ * partialYC (uStar ω) p)
  refine and_congr hvx_eq (and_congr hvy_eq ?_)
  have hlhs : pmlStretchFactor (lam.dampX (p 0)) ω * pmlStretchFactor (lam.dampY (p 1)) ω *
      (-((ω : ℂ) ^ 2) * uStar ω p) =
      -((ω : ℂ) ^ 2) * uStar ω p +
        ((lam.dampX (p 0) : ℂ) + (lam.dampY (p 1) : ℂ)) * (-(Complex.I * ω) * uStar ω p) +
        (lam.dampX (p 0) : ℂ) * (lam.dampY (p 1) : ℂ) * uStar ω p := by
    rw [pmlStretchFactor_def, pmlStretchFactor_def]
    field_simp [hωc]
    linear_combination -((lam.dampX (p 0) : ℂ) * (lam.dampY (p 1) : ℂ) * uStar ω p) * Complex.I_sq
  have hrhs_pre : pmlStretchFactor (lam.dampX (p 0)) ω * pmlStretchFactor (lam.dampY (p 1)) ω *
      ((μ : ℂ) * ((pmlStretchFactor (lam.dampX (p 0)) ω)⁻¹ *
          (-partialXC (fun q ↦ (lam.dampX (q 0) : ℂ) * vxStar ω q) p +
            (ρ : ℂ)⁻¹ * secondPartialXC (uStar ω) p) +
        (pmlStretchFactor (lam.dampY (p 1)) ω)⁻¹ *
          (-partialYC (fun q ↦ (lam.dampY (q 1) : ℂ) * vyStar ω q) p +
            (ρ : ℂ)⁻¹ * secondPartialYC (uStar ω) p))) =
      ((μ : ℂ) / (ρ : ℂ)) * laplacianC (uStar ω) p -
        (μ : ℂ) * divergence2DC (fun q ↦ (lam.dampX (q 0) : ℂ) * vxStar ω q)
          (fun q ↦ (lam.dampY (q 1) : ℂ) * vyStar ω q) p +
        (Complex.I / (ω : ℂ)) * ((μ : ℂ) *
          (((lam.dampY (p 1) : ℂ) / (ρ : ℂ)) * secondPartialXC (uStar ω) p +
            ((lam.dampX (p 0) : ℂ) / (ρ : ℂ)) * secondPartialYC (uStar ω) p -
            (lam.dampY (p 1) : ℂ) *
              partialXC (fun q ↦ (lam.dampX (q 0) : ℂ) * vxStar ω q) p -
            (lam.dampX (p 0) : ℂ) *
              partialYC (fun q ↦ (lam.dampY (q 1) : ℂ) * vyStar ω q) p)) := by
    have hstep1 : pmlStretchFactor (lam.dampX (p 0)) ω * pmlStretchFactor (lam.dampY (p 1)) ω *
        ((μ : ℂ) * ((pmlStretchFactor (lam.dampX (p 0)) ω)⁻¹ *
            (-partialXC (fun q ↦ (lam.dampX (q 0) : ℂ) * vxStar ω q) p +
              (ρ : ℂ)⁻¹ * secondPartialXC (uStar ω) p) +
          (pmlStretchFactor (lam.dampY (p 1)) ω)⁻¹ *
            (-partialYC (fun q ↦ (lam.dampY (q 1) : ℂ) * vyStar ω q) p +
              (ρ : ℂ)⁻¹ * secondPartialYC (uStar ω) p))) =
        (μ : ℂ) * (pmlStretchFactor (lam.dampY (p 1)) ω *
            (-partialXC (fun q ↦ (lam.dampX (q 0) : ℂ) * vxStar ω q) p +
              (ρ : ℂ)⁻¹ * secondPartialXC (uStar ω) p) +
          pmlStretchFactor (lam.dampX (p 0)) ω *
            (-partialYC (fun q ↦ (lam.dampY (q 1) : ℂ) * vyStar ω q) p +
              (ρ : ℂ)⁻¹ * secondPartialYC (uStar ω) p)) := by
      field_simp [hsx, hsy]
    rw [hstep1, pmlStretchFactor_def, pmlStretchFactor_def, laplacianC_def, divergence2DC_def]
    field_simp [hωc]
    ring
  have hψ_aux : -(Complex.I * ω) * ψStar ω p =
        (μ : ℂ) * (((lam.dampY (p 1) : ℂ) / (ρ : ℂ)) * secondPartialXC (uStar ω) p +
          ((lam.dampX (p 0) : ℂ) / (ρ : ℂ)) * secondPartialYC (uStar ω) p -
          (lam.dampY (p 1) : ℂ) * partialXC (fun q ↦ (lam.dampX (q 0) : ℂ) * vxStar ω q) p -
          (lam.dampX (p 0) : ℂ) * partialYC (fun q ↦ (lam.dampY (q 1) : ℂ) * vyStar ω q) p) →
      ψStar ω p = (Complex.I / (ω : ℂ)) * ((μ : ℂ) *
        (((lam.dampY (p 1) : ℂ) / (ρ : ℂ)) * secondPartialXC (uStar ω) p +
          ((lam.dampX (p 0) : ℂ) / (ρ : ℂ)) * secondPartialYC (uStar ω) p -
          (lam.dampY (p 1) : ℂ) * partialXC (fun q ↦ (lam.dampX (q 0) : ℂ) * vxStar ω q) p -
          (lam.dampX (p 0) : ℂ) * partialYC (fun q ↦ (lam.dampY (q 1) : ℂ) * vyStar ω q) p)) := by
    intro hψ
    have hψ' := congrArg (fun z ↦ (Complex.I / (ω : ℂ)) * z) hψ
    dsimp only at hψ'
    have hcoeff : (Complex.I / (ω : ℂ)) * (-(Complex.I * ω) * ψStar ω p) = ψStar ω p := by
      field_simp [hωc]
      linear_combination ψStar ω p * (-(Complex.I_sq))
    rwa [hcoeff] at hψ'
  constructor
  · intro ⟨hu, hψ⟩
    refine ⟨hψ, ?_⟩
    rw [hsplitX, hsplitY] at hu
    have hu2 := congrArg
      (fun z ↦ pmlStretchFactor (lam.dampX (p 0)) ω * pmlStretchFactor (lam.dampY (p 1)) ω * z)
      hu
    dsimp only at hu2
    rwa [hlhs, hrhs_pre, ← hψ_aux hψ] at hu2
  · intro ⟨hψ, hu⟩
    refine ⟨?_, hψ⟩
    have hcomb : pmlStretchFactor (lam.dampX (p 0)) ω * pmlStretchFactor (lam.dampY (p 1)) ω *
        (-((ω : ℂ) ^ 2) * uStar ω p) =
        pmlStretchFactor (lam.dampX (p 0)) ω * pmlStretchFactor (lam.dampY (p 1)) ω *
          ((μ : ℂ) * ((pmlStretchFactor (lam.dampX (p 0)) ω)⁻¹ *
              (-partialXC (fun q ↦ (lam.dampX (q 0) : ℂ) * vxStar ω q) p +
                (ρ : ℂ)⁻¹ * secondPartialXC (uStar ω) p) +
            (pmlStretchFactor (lam.dampY (p 1)) ω)⁻¹ *
              (-partialYC (fun q ↦ (lam.dampY (q 1) : ℂ) * vyStar ω q) p +
                (ρ : ℂ)⁻¹ * secondPartialYC (uStar ω) p))) := by
      rw [hlhs, hrhs_pre, ← hψ_aux hψ]
      exact hu
    have hdiv_step := congrArg
      (fun z ↦ (pmlStretchFactor (lam.dampX (p 0)) ω * pmlStretchFactor (lam.dampY (p 1)) ω)⁻¹ * z)
      hcomb
    dsimp only at hdiv_step
    rw [← mul_assoc, inv_mul_cancel₀ (mul_ne_zero hsx hsy), one_mul,
      ← mul_assoc, inv_mul_cancel₀ (mul_ne_zero hsx hsy), one_mul] at hdiv_step
    rwa [hsplitX, hsplitY]

end SecondOrderPML

end

end Papers.arxiv_2411_12443
