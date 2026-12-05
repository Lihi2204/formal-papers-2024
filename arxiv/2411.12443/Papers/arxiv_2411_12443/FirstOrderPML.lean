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

public import Papers.arxiv_2411_12443.TimeFourier
public import Papers.arxiv_2411_12443.WaveEquations

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# First-Order PML System and Frequency-Domain Equivalence (`arXiv:2411.12443`)

Formalization of the first-order perfectly matched layer (PML) partial differential system from
Section 3.1 (`\label{complex coordinates equation}`–`\label{1orderpml}`, lines 226–287) of
`main.tex` (`arXiv:2411.12443`):

1. **Hadamard damping product and first-order PML systems**: `hadamardPML`,
   `IsFirstOrderPML`, complex-valued embedding `IsFirstOrderPMLC`, and
   stretched-coordinate frequency system `IsFirstOrderPMLFreq` (eqs. (228), (250), (267)).
2. **Undamped interior reduction and real-to-complex embedding**:
   `isFirstOrderPML_zero_iff_isFirstOrderAcoustic` and `isFirstOrderPMLC_ofReal_iff`.
3. **Algebraic stretched-coordinate equivalence and two-way Fourier derivation**:
   `isFirstOrderPMLFreq_iff_algebraic`, `isFirstOrderPMLC_implies_isFirstOrderPMLFreq`, and
   `isFirstOrderPMLC_of_isFirstOrderPMLFreq`.

## Main declarations

* `Papers.arxiv_2411_12443.hadamardPML`,
  `Papers.arxiv_2411_12443.hadamardPML_def`,
  `Papers.arxiv_2411_12443.hadamardPML_zero`,
  `Papers.arxiv_2411_12443.IsFirstOrderPML`,
  `Papers.arxiv_2411_12443.IsFirstOrderPMLC`,
  `Papers.arxiv_2411_12443.IsFirstOrderPMLFreq`,
  `Papers.arxiv_2411_12443.isFirstOrderPML_zero_iff_isFirstOrderAcoustic`,
  `Papers.arxiv_2411_12443.isFirstOrderPMLC_ofReal_iff`,
  `Papers.arxiv_2411_12443.isFirstOrderPMLFreq_iff_algebraic`,
  `Papers.arxiv_2411_12443.isFirstOrderPMLC_implies_isFirstOrderPMLFreq`,
  `Papers.arxiv_2411_12443.isFirstOrderPMLC_of_isFirstOrderPMLFreq`.

## Source correspondence

* `main.tex` (`arXiv:2411.12443`), Section 3.1
  (`\label{complex coordinates equation}`–`\label{1orderpml}`, lines 226–287):
  `hadamardPML`, `IsFirstOrderPML`, `IsFirstOrderPMLC`, `IsFirstOrderPMLFreq`,
  `isFirstOrderPMLFreq_iff_algebraic`, `isFirstOrderPMLC_implies_isFirstOrderPMLFreq`,
  `isFirstOrderPMLC_of_isFirstOrderPMLFreq`.

## Formalization Notes

None.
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

end Helpers

section FirstOrderPML

/-- Componentwise Hadamard product `λ ⊙ v = (λ_x(x) v_x, λ_y(y) v_y)` from Section 3.1
(eq. (242)). -/
def hadamardPML (lam : PMLDamping) (v : Space2D → Space2D) (p : Space2D) : Space2D :=
  pt2D (lam.dampX (p 0) * v p 0) (lam.dampY (p 1) * v p 1)

/-- Definitional unfolding of `hadamardPML`. -/
theorem hadamardPML_def (lam : PMLDamping) (v : Space2D → Space2D) (p : Space2D) :
    hadamardPML lam v p = pt2D (lam.dampX (p 0) * v p 0) (lam.dampY (p 1) * v p 1) := rfl

/-- When `lam = PMLDamping.zero`, `hadamardPML` vanishes identically. -/
@[simp]
theorem hadamardPML_zero (v : Space2D → Space2D) (p : Space2D) :
    hadamardPML PMLDamping.zero v p = 0 := by
  ext i
  fin_cases i <;> simp [hadamardPML_def]

/-- First-order PML time-domain system (`\label{1orderpml}`, lines 280–286) for real-valued
fields `(u, ψ, v)` and constant layer parameters `(μ, ρ)`. -/
def IsFirstOrderPML (μ ρ : ℝ) (lam : PMLDamping) (u ψ : ℝ → Space2D → ℝ)
    (v : ℝ → Space2D → Space2D) : Prop :=
  ∀ t p,
    deriv (fun s ↦ v s p) t = ρ⁻¹ • ∇ (u t) p - hadamardPML lam (v t) p ∧
    deriv (fun s ↦ ψ s p) t =
      μ * lam.dampY (p 1) * partialX (fun q ↦ v t q 0) p +
      μ * lam.dampX (p 0) * partialY (fun q ↦ v t q 1) p -
      lam.dampX (p 0) * lam.dampY (p 1) * u t p ∧
    deriv (fun s ↦ u s p) t =
      μ * divergence2D (v t) p - (lam.dampX (p 0) + lam.dampY (p 1)) * u t p + ψ t p

/-- Definitional unfolding of `IsFirstOrderPML`. -/
@[simp, grind =]
theorem isFirstOrderPML_iff (μ ρ : ℝ) (lam : PMLDamping) (u ψ : ℝ → Space2D → ℝ)
    (v : ℝ → Space2D → Space2D) :
    IsFirstOrderPML μ ρ lam u ψ v ↔
      ∀ t p,
        deriv (fun s ↦ v s p) t = ρ⁻¹ • ∇ (u t) p - hadamardPML lam (v t) p ∧
        deriv (fun s ↦ ψ s p) t =
          μ * lam.dampY (p 1) * partialX (fun q ↦ v t q 0) p +
          μ * lam.dampX (p 0) * partialY (fun q ↦ v t q 1) p -
          lam.dampX (p 0) * lam.dampY (p 1) * u t p ∧
        deriv (fun s ↦ u s p) t =
          μ * divergence2D (v t) p - (lam.dampX (p 0) + lam.dampY (p 1)) * u t p + ψ t p :=
  Iff.rfl

/-- Complex-valued time-domain first-order PML system for Fourier
analysis of `(u, ψ, v_x, v_y)`. -/
def IsFirstOrderPMLC (μ ρ : ℝ) (lam : PMLDamping) (u ψ vx vy : ℝ → Space2D → ℂ) : Prop :=
  ∀ t p,
    deriv (fun s ↦ vx s p) t = (ρ : ℂ)⁻¹ * partialXC (u t) p - (lam.dampX (p 0) : ℂ) * vx t p ∧
    deriv (fun s ↦ vy s p) t = (ρ : ℂ)⁻¹ * partialYC (u t) p - (lam.dampY (p 1) : ℂ) * vy t p ∧
    deriv (fun s ↦ ψ s p) t =
      (μ : ℂ) * (lam.dampY (p 1) : ℂ) * partialXC (vx t) p +
      (μ : ℂ) * (lam.dampX (p 0) : ℂ) * partialYC (vy t) p -
      (lam.dampX (p 0) : ℂ) * (lam.dampY (p 1) : ℂ) * u t p ∧
    deriv (fun s ↦ u s p) t =
      (μ : ℂ) * divergence2DC (vx t) (vy t) p -
      ((lam.dampX (p 0) : ℂ) + (lam.dampY (p 1) : ℂ)) * u t p + ψ t p

/-- Definitional unfolding of `IsFirstOrderPMLC`. -/
@[simp, grind =]
theorem isFirstOrderPMLC_iff (μ ρ : ℝ) (lam : PMLDamping)
    (u ψ vx vy : ℝ → Space2D → ℂ) :
    IsFirstOrderPMLC μ ρ lam u ψ vx vy ↔
      ∀ t p,
        deriv (fun s ↦ vx s p) t =
          (ρ : ℂ)⁻¹ * partialXC (u t) p - (lam.dampX (p 0) : ℂ) * vx t p ∧
        deriv (fun s ↦ vy s p) t =
          (ρ : ℂ)⁻¹ * partialYC (u t) p - (lam.dampY (p 1) : ℂ) * vy t p ∧
        deriv (fun s ↦ ψ s p) t =
          (μ : ℂ) * (lam.dampY (p 1) : ℂ) * partialXC (vx t) p +
          (μ : ℂ) * (lam.dampX (p 0) : ℂ) * partialYC (vy t) p -
          (lam.dampX (p 0) : ℂ) * (lam.dampY (p 1) : ℂ) * u t p ∧
        deriv (fun s ↦ u s p) t =
          (μ : ℂ) * divergence2DC (vx t) (vy t) p -
          ((lam.dampX (p 0) : ℂ) + (lam.dampY (p 1) : ℂ)) * u t p + ψ t p :=
  Iff.rfl

/-- Frequency-domain stretched-coordinate first-order PML equations (eqs. (228), (250), and
(267)) at circular frequency `ω ≠ 0`. -/
def IsFirstOrderPMLFreq (μ ρ : ℝ) (lam : PMLDamping)
    (uStar ψStar vxStar vyStar : ℝ → Space2D → ℂ) : Prop :=
  ∀ ω, ω ≠ 0 → ∀ p,
    -(Complex.I * ω) * vxStar ω p =
      (pmlStretchFactor (lam.dampX (p 0)) ω)⁻¹ * (ρ : ℂ)⁻¹ * partialXC (uStar ω) p ∧
    -(Complex.I * ω) * vyStar ω p =
      (pmlStretchFactor (lam.dampY (p 1)) ω)⁻¹ * (ρ : ℂ)⁻¹ * partialYC (uStar ω) p ∧
    -(Complex.I * ω) * uStar ω p =
      (μ : ℂ) * ((pmlStretchFactor (lam.dampX (p 0)) ω)⁻¹ * partialXC (vxStar ω) p +
        (pmlStretchFactor (lam.dampY (p 1)) ω)⁻¹ * partialYC (vyStar ω) p) ∧
    -(Complex.I * ω) * ψStar ω p =
      (μ : ℂ) * (lam.dampY (p 1) : ℂ) * partialXC (vxStar ω) p +
      (μ : ℂ) * (lam.dampX (p 0) : ℂ) * partialYC (vyStar ω) p -
      (lam.dampX (p 0) : ℂ) * (lam.dampY (p 1) : ℂ) * uStar ω p

/-- Definitional unfolding of `IsFirstOrderPMLFreq`. -/
@[simp, grind =]
theorem isFirstOrderPMLFreq_iff (μ ρ : ℝ) (lam : PMLDamping)
    (uStar ψStar vxStar vyStar : ℝ → Space2D → ℂ) :
    IsFirstOrderPMLFreq μ ρ lam uStar ψStar vxStar vyStar ↔
      ∀ ω, ω ≠ 0 → ∀ p,
        -(Complex.I * ω) * vxStar ω p =
          (pmlStretchFactor (lam.dampX (p 0)) ω)⁻¹ * (ρ : ℂ)⁻¹ * partialXC (uStar ω) p ∧
        -(Complex.I * ω) * vyStar ω p =
          (pmlStretchFactor (lam.dampY (p 1)) ω)⁻¹ * (ρ : ℂ)⁻¹ * partialYC (uStar ω) p ∧
        -(Complex.I * ω) * uStar ω p =
          (μ : ℂ) * ((pmlStretchFactor (lam.dampX (p 0)) ω)⁻¹ * partialXC (vxStar ω) p +
            (pmlStretchFactor (lam.dampY (p 1)) ω)⁻¹ * partialYC (vyStar ω) p) ∧
        -(Complex.I * ω) * ψStar ω p =
          (μ : ℂ) * (lam.dampY (p 1) : ℂ) * partialXC (vxStar ω) p +
          (μ : ℂ) * (lam.dampX (p 0) : ℂ) * partialYC (vyStar ω) p -
          (lam.dampX (p 0) : ℂ) * (lam.dampY (p 1) : ℂ) * uStar ω p :=
  Iff.rfl

/-- Reduction of the undamped first-order PML system (`lam = PMLDamping.zero`, `ψ = 0`) to the
original first-order acoustic system `IsFirstOrderAcoustic`. -/
theorem isFirstOrderPML_zero_iff_isFirstOrderAcoustic (μ ρ : ℝ) (u : ℝ → Space2D → ℝ)
    (v : ℝ → Space2D → Space2D) :
    IsFirstOrderPML μ ρ PMLDamping.zero u (fun _ _ ↦ 0) v ↔
      IsFirstOrderAcoustic (fun _ ↦ μ) (fun _ ↦ ρ) u v := by
  rw [isFirstOrderPML_iff, isFirstOrderAcoustic_iff]
  refine forall₂_congr fun t p ↦ ?_
  simp only [hadamardPML_zero, sub_zero, PMLDamping.zero_dampX, PMLDamping.zero_dampY,
    mul_zero, zero_mul, add_zero, sub_self, deriv_const', true_and]
  exact and_comm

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

/-- Exact equivalence between a real-valued `IsFirstOrderPML` solution and its complexified
`IsFirstOrderPMLC` embedding under `C¹` regularity. -/
theorem isFirstOrderPMLC_ofReal_iff {μ ρ : ℝ} {lam : PMLDamping} {u ψ : ℝ → Space2D → ℝ}
    {v : ℝ → Space2D → Space2D}
    (hu_x : ∀ t p, DifferentiableAt ℝ (u t) p) (hv_x : ∀ t p, DifferentiableAt ℝ (v t) p)
    (hu_t : ∀ t p, DifferentiableAt ℝ (fun s ↦ u s p) t)
    (hψ_t : ∀ t p, DifferentiableAt ℝ (fun s ↦ ψ s p) t)
    (hv_t : ∀ t p, DifferentiableAt ℝ (fun s ↦ v s p) t) :
    IsFirstOrderPML μ ρ lam u ψ v ↔
      IsFirstOrderPMLC μ ρ lam (fun t p ↦ (u t p : ℂ)) (fun t p ↦ (ψ t p : ℂ))
        (fun t p ↦ (v t p 0 : ℂ)) (fun t p ↦ (v t p 1 : ℂ)) := by
  rw [isFirstOrderPML_iff, isFirstOrderPMLC_iff]
  refine forall₂_congr fun t p ↦ ?_
  have hv0_x : DifferentiableAt ℝ (fun q ↦ v t q 0) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).differentiableAt.comp p (hv_x t p)
  have hv1_x : DifferentiableAt ℝ (fun q ↦ v t q 1) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).differentiableAt.comp p (hv_x t p)
  have hdiv : (divergence2D (v t) p : ℂ) =
      divergence2DC (fun q ↦ (v t q 0 : ℂ)) (fun q ↦ (v t q 1 : ℂ)) p := by
    rw [divergence2D_eq_add_partial (hv_x t p), divergence2DC_def, Complex.ofReal_add,
      partialX_ofReal_eq_partialXC hv0_x, partialY_ofReal_eq_partialYC hv1_x]
  rw [deriv_vec_ofReal_iff (hu_x t p) (hv_t t p), and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  rw [← deriv_ofReal_eq (hψ_t t p), ← deriv_ofReal_eq (hu_t t p),
    ← partialX_ofReal_eq_partialXC hv0_x, ← partialY_ofReal_eq_partialYC hv1_x, ← hdiv]
  exact and_congr
    (by rw [← Complex.ofReal_inj]; push_cast; rfl)
    (by rw [← Complex.ofReal_inj]; push_cast; rfl)

/-- Algebraic equivalence between the stretched-coordinate first-order PML frequency equations
(eqs. (228), (250), (267)) and their cleared-denominator transforms. -/
theorem isFirstOrderPMLFreq_iff_algebraic (μ ρ : ℝ) (lam : PMLDamping)
    (uStar ψStar vxStar vyStar : ℝ → Space2D → ℂ) :
    IsFirstOrderPMLFreq μ ρ lam uStar ψStar vxStar vyStar ↔
      ∀ ω, ω ≠ 0 → ∀ p,
        -(Complex.I * ω) * vxStar ω p =
          (ρ : ℂ)⁻¹ * partialXC (uStar ω) p - (lam.dampX (p 0) : ℂ) * vxStar ω p ∧
        -(Complex.I * ω) * vyStar ω p =
          (ρ : ℂ)⁻¹ * partialYC (uStar ω) p - (lam.dampY (p 1) : ℂ) * vyStar ω p ∧
        -(Complex.I * ω) * ψStar ω p =
          (μ : ℂ) * (lam.dampY (p 1) : ℂ) * partialXC (vxStar ω) p +
          (μ : ℂ) * (lam.dampX (p 0) : ℂ) * partialYC (vyStar ω) p -
          (lam.dampX (p 0) : ℂ) * (lam.dampY (p 1) : ℂ) * uStar ω p ∧
        -(Complex.I * ω) * uStar ω p =
          (μ : ℂ) * divergence2DC (vxStar ω) (vyStar ω) p -
          ((lam.dampX (p 0) : ℂ) + (lam.dampY (p 1) : ℂ)) * uStar ω p + ψStar ω p := by
  rw [isFirstOrderPMLFreq_iff]
  refine forall₃_congr fun ω hω p ↦ ?_
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hsx := pmlStretchFactor_ne_zero (lam.dampX (p 0)) ω
  have hsy := pmlStretchFactor_ne_zero (lam.dampY (p 1)) ω
  have hvx : (-(Complex.I * ω) * vxStar ω p =
        (pmlStretchFactor (lam.dampX (p 0)) ω)⁻¹ * (ρ : ℂ)⁻¹ * partialXC (uStar ω) p) ↔
      (-(Complex.I * ω) * vxStar ω p =
        (ρ : ℂ)⁻¹ * partialXC (uStar ω) p - (lam.dampX (p 0) : ℂ) * vxStar ω p) := by
    rw [mul_assoc ((pmlStretchFactor (lam.dampX (p 0)) ω)⁻¹)]
    exact stretch_mul_neg_I_mul_iff hω (vxStar ω p) ((ρ : ℂ)⁻¹ * partialXC (uStar ω) p)
  have hvy : (-(Complex.I * ω) * vyStar ω p =
        (pmlStretchFactor (lam.dampY (p 1)) ω)⁻¹ * (ρ : ℂ)⁻¹ * partialYC (uStar ω) p) ↔
      (-(Complex.I * ω) * vyStar ω p =
        (ρ : ℂ)⁻¹ * partialYC (uStar ω) p - (lam.dampY (p 1) : ℂ) * vyStar ω p) := by
    rw [mul_assoc ((pmlStretchFactor (lam.dampY (p 1)) ω)⁻¹)]
    exact stretch_mul_neg_I_mul_iff hω (vyStar ω p) ((ρ : ℂ)⁻¹ * partialYC (uStar ω) p)
  refine and_congr hvx (and_congr hvy ?_)
  have hψ_aux : -(Complex.I * ω) * ψStar ω p =
        (μ : ℂ) * (lam.dampY (p 1) : ℂ) * partialXC (vxStar ω) p +
        (μ : ℂ) * (lam.dampX (p 0) : ℂ) * partialYC (vyStar ω) p -
        (lam.dampX (p 0) : ℂ) * (lam.dampY (p 1) : ℂ) * uStar ω p →
      ψStar ω p = (Complex.I / (ω : ℂ)) *
        ((μ : ℂ) * (lam.dampY (p 1) : ℂ) * partialXC (vxStar ω) p +
         (μ : ℂ) * (lam.dampX (p 0) : ℂ) * partialYC (vyStar ω) p -
         (lam.dampX (p 0) : ℂ) * (lam.dampY (p 1) : ℂ) * uStar ω p) := by
    intro hψ
    have hψ' := congrArg (fun z ↦ (Complex.I / (ω : ℂ)) * z) hψ
    dsimp only at hψ'
    have hcoeff : (Complex.I / (ω : ℂ)) * (-(Complex.I * ω) * ψStar ω p) = ψStar ω p := by
      field_simp [hωc]
      linear_combination ψStar ω p * (-(Complex.I_sq))
    rwa [hcoeff] at hψ'
  have hlhs : pmlStretchFactor (lam.dampX (p 0)) ω * pmlStretchFactor (lam.dampY (p 1)) ω *
      (-(Complex.I * ω) * uStar ω p) =
      -(Complex.I * ω) * uStar ω p +
        ((lam.dampX (p 0) : ℂ) + (lam.dampY (p 1) : ℂ)) * uStar ω p +
        (Complex.I / (ω : ℂ)) * ((lam.dampX (p 0) : ℂ) * (lam.dampY (p 1) : ℂ) * uStar ω p) := by
    apply mul_right_cancel₀ hωc
    rw [pmlStretchFactor_def, pmlStretchFactor_def]
    field_simp [hωc]
    linear_combination
      -((lam.dampX (p 0) : ℂ) + (lam.dampY (p 1) : ℂ)) * (ω : ℂ) * uStar ω p * Complex.I_sq -
        Complex.I * (lam.dampX (p 0) : ℂ) * (lam.dampY (p 1) : ℂ) * uStar ω p * Complex.I_sq
  have hrhs : (μ : ℂ) * (pmlStretchFactor (lam.dampY (p 1)) ω * partialXC (vxStar ω) p +
        pmlStretchFactor (lam.dampX (p 0)) ω * partialYC (vyStar ω) p) =
      (μ : ℂ) * divergence2DC (vxStar ω) (vyStar ω) p +
        (Complex.I / (ω : ℂ)) * ((μ : ℂ) * (lam.dampY (p 1) : ℂ) * partialXC (vxStar ω) p +
          (μ : ℂ) * (lam.dampX (p 0) : ℂ) * partialYC (vyStar ω) p) := by
    rw [pmlStretchFactor_def, pmlStretchFactor_def, divergence2DC_def]
    field_simp [hωc]
    ring
  constructor
  · intro ⟨hu, hψ⟩
    refine ⟨hψ, ?_⟩
    have hu2 := congrArg
      (fun z ↦ pmlStretchFactor (lam.dampX (p 0)) ω * pmlStretchFactor (lam.dampY (p 1)) ω * z)
      hu
    dsimp only at hu2
    have hdx_r : pmlStretchFactor (lam.dampX (p 0)) ω * pmlStretchFactor (lam.dampY (p 1)) ω *
        ((μ : ℂ) * ((pmlStretchFactor (lam.dampX (p 0)) ω)⁻¹ * partialXC (vxStar ω) p +
          (pmlStretchFactor (lam.dampY (p 1)) ω)⁻¹ * partialYC (vyStar ω) p)) =
        (μ : ℂ) * (pmlStretchFactor (lam.dampY (p 1)) ω * partialXC (vxStar ω) p +
          pmlStretchFactor (lam.dampX (p 0)) ω * partialYC (vyStar ω) p) := by
      field_simp [hsx, hsy]
    rw [hdx_r, hlhs, hrhs] at hu2
    linear_combination hu2 - hψ_aux hψ
  · intro ⟨hψ, hu⟩
    refine ⟨?_, hψ⟩
    have hcomb : pmlStretchFactor (lam.dampX (p 0)) ω * pmlStretchFactor (lam.dampY (p 1)) ω *
        (-(Complex.I * ω) * uStar ω p) =
        (μ : ℂ) * (pmlStretchFactor (lam.dampY (p 1)) ω * partialXC (vxStar ω) p +
          pmlStretchFactor (lam.dampX (p 0)) ω * partialYC (vyStar ω) p) := by
      rw [hlhs, hrhs]
      linear_combination hu + hψ_aux hψ
    have hdiv_step := congrArg
      (fun z ↦ (pmlStretchFactor (lam.dampX (p 0)) ω * pmlStretchFactor (lam.dampY (p 1)) ω)⁻¹ * z)
      hcomb
    dsimp only at hdiv_step
    rw [← mul_assoc, inv_mul_cancel₀ (mul_ne_zero hsx hsy), one_mul] at hdiv_step
    rw [hdiv_step]
    field_simp [hsx, hsy]

private theorem pml1_psi_rhs_tf {μ : ℝ} {d0 d1 : ℝ} {vxX vyY u : ℝ → ℂ} {vxXS vyYS : ℝ → ℂ}
    (hvx_i : Integrable vxX) (hvy_i : Integrable vyY) (hu_i : Integrable u)
    (hvx_c : ∀ ω, vxXS ω = timeFourier vxX ω) (hvy_c : ∀ ω, vyYS ω = timeFourier vyY ω) (ω : ℝ) :
    timeFourier (fun s ↦ ((μ : ℂ) * (d1 : ℂ) * vxX s + (μ : ℂ) * (d0 : ℂ) * vyY s) -
        (d0 : ℂ) * (d1 : ℂ) * u s) ω =
      (μ : ℂ) * (d1 : ℂ) * vxXS ω + (μ : ℂ) * (d0 : ℂ) * vyYS ω -
        (d0 : ℂ) * (d1 : ℂ) * timeFourier u ω := by
  let f1 : ℝ → ℂ := fun s ↦ (μ : ℂ) * (d1 : ℂ) * vxX s
  let f2 : ℝ → ℂ := fun s ↦ (μ : ℂ) * (d0 : ℂ) * vyY s
  let f3 : ℝ → ℂ := fun s ↦ (d0 : ℂ) * (d1 : ℂ) * u s
  have hi1 : Integrable f1 := integrable_mul_mul_left _ _ hvx_i
  have hi2 : Integrable f2 := integrable_mul_mul_left _ _ hvy_i
  have hi3 : Integrable f3 := integrable_mul_mul_left _ _ hu_i
  change timeFourier (fun s ↦ (f1 s + f2 s) - f3 s) ω = _
  rw [timeFourier_sub (f := fun s ↦ f1 s + f2 s) (g := f3) (hi1.add hi2) hi3,
    timeFourier_add (f := f1) (g := f2) hi1 hi2]
  dsimp only [f1, f2, f3]
  rw [timeFourier_const_mul, timeFourier_const_mul, timeFourier_const_mul, ← hvx_c, ← hvy_c]

private theorem pml1_u_rhs_tf {μ d0 d1 : ℝ} {vxX vyY u ψ : ℝ → ℂ} {vxXS vyYS : ℝ → ℂ}
    (hvx_i : Integrable vxX) (hvy_i : Integrable vyY) (hu_i : Integrable u) (hψ_i : Integrable ψ)
    (hvx_c : ∀ ω, vxXS ω = timeFourier vxX ω) (hvy_c : ∀ ω, vyYS ω = timeFourier vyY ω) (ω : ℝ) :
    timeFourier (fun s ↦ ((μ : ℂ) * (vxX s + vyY s) - ((d0 : ℂ) + (d1 : ℂ)) * u s) + ψ s) ω =
      (μ : ℂ) * (vxXS ω + vyYS ω) - ((d0 : ℂ) + (d1 : ℂ)) * timeFourier u ω + timeFourier ψ ω := by
  let g1 : ℝ → ℂ := fun s ↦ (μ : ℂ) * (vxX s + vyY s)
  let g2 : ℝ → ℂ := fun s ↦ ((d0 : ℂ) + (d1 : ℂ)) * u s
  have hi1 : Integrable g1 := (hvx_i.add hvy_i).const_mul _
  have hi2 : Integrable g2 := hu_i.const_mul _
  change timeFourier (fun s ↦ (g1 s - g2 s) + ψ s) ω = _
  rw [timeFourier_add (f := fun s ↦ g1 s - g2 s) (g := ψ) (hi1.sub hi2) hψ_i,
    timeFourier_sub (f := g1) (g := g2) hi1 hi2]
  dsimp only [g1, g2]
  rw [timeFourier_const_mul, timeFourier_add (f := vxX) (g := vyY) hvx_i hvy_i,
    timeFourier_const_mul, ← hvx_c, ← hvy_c]

private theorem pml1_dom_comm {u vx vy : ℝ → Space2D → ℂ}
    (hu_int : ∀ p, Integrable (fun t ↦ u t p))
    (hvx_int : ∀ p, Integrable (fun t ↦ vx t p))
    (hvy_int : ∀ p, Integrable (fun t ↦ vy t p))
    (hu_sp : ∀ t, Differentiable ℝ (u t))
    (hvx_sp : ∀ t, Differentiable ℝ (vx t))
    (hvy_sp : ∀ t, Differentiable ℝ (vy t))
    (hu_dom : ∀ q₀, ∃ s ∈ 𝓝 q₀, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ t, ∀ p ∈ s, ‖fderiv ℝ (u t) p‖ ≤ bound t)
    (hvx_dom : ∀ q₀, ∃ s ∈ 𝓝 q₀, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ t, ∀ p ∈ s, ‖fderiv ℝ (vx t) p‖ ≤ bound t)
    (hvy_dom : ∀ q₀, ∃ s ∈ 𝓝 q₀, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ t, ∀ p ∈ s, ‖fderiv ℝ (vy t) p‖ ≤ bound t) :
    ((∀ p, Integrable (fun t ↦ partialXC (u t) p)) ∧
      (∀ p, Integrable (fun t ↦ partialYC (u t) p))) ∧
    ((∀ p, Integrable (fun t ↦ partialXC (vx t) p)) ∧
      (∀ p, Integrable (fun t ↦ partialYC (vy t) p))) ∧
    ((∀ ω p, partialXC (fun q ↦ timeFourier (fun t ↦ u t q) ω) p =
        timeFourier (fun t ↦ partialXC (u t) p) ω) ∧
      (∀ ω p, partialYC (fun q ↦ timeFourier (fun t ↦ u t q) ω) p =
        timeFourier (fun t ↦ partialYC (u t) p) ω)) ∧
    ((∀ ω p, partialXC (fun q ↦ timeFourier (fun t ↦ vx t q) ω) p =
        timeFourier (fun t ↦ partialXC (vx t) p) ω) ∧
      (∀ ω p, partialYC (fun q ↦ timeFourier (fun t ↦ vy t q) ω) p =
        timeFourier (fun t ↦ partialYC (vy t) p) ω)) := by
  have hu_meas : ∀ q, AEStronglyMeasurable (fun t ↦ u t q) :=
    fun q ↦ (hu_int q).aestronglyMeasurable
  have hvx_meas : ∀ q, AEStronglyMeasurable (fun t ↦ vx t q) :=
    fun q ↦ (hvx_int q).aestronglyMeasurable
  have hvy_meas : ∀ q, AEStronglyMeasurable (fun t ↦ vy t q) :=
    fun q ↦ (hvy_int q).aestronglyMeasurable
  exact ⟨⟨fun p ↦ integrable_partialXC_of_dom p hu_meas hu_sp hu_dom,
      fun p ↦ integrable_partialYC_of_dom p hu_meas hu_sp hu_dom⟩,
    ⟨fun p ↦ integrable_partialXC_of_dom p hvx_meas hvx_sp hvx_dom,
      fun p ↦ integrable_partialYC_of_dom p hvy_meas hvy_sp hvy_dom⟩,
    ⟨fun ω p ↦ partialXC_timeFourier ω p hu_meas (hu_int p) hu_sp hu_dom,
      fun ω p ↦ partialYC_timeFourier ω p hu_meas (hu_int p) hu_sp hu_dom⟩,
    ⟨fun ω p ↦ partialXC_timeFourier ω p hvx_meas (hvx_int p) hvx_sp hvx_dom,
      fun ω p ↦ partialYC_timeFourier ω p hvy_meas (hvy_int p) hvy_sp hvy_dom⟩⟩

/-- Forward Fourier derivation of the first-order PML frequency system (eqs. (228), (250), (267))
from the time-domain system `IsFirstOrderPMLC`. -/
theorem isFirstOrderPMLC_implies_isFirstOrderPMLFreq {μ ρ : ℝ} {lam : PMLDamping}
    {u ψ vx vy : ℝ → Space2D → ℂ}
    (hpml : IsFirstOrderPMLC μ ρ lam u ψ vx vy)
    (hu_t : ∀ p, Differentiable ℝ (fun t ↦ u t p))
    (hψ_t : ∀ p, Differentiable ℝ (fun t ↦ ψ t p))
    (hvx_t : ∀ p, Differentiable ℝ (fun t ↦ vx t p))
    (hvy_t : ∀ p, Differentiable ℝ (fun t ↦ vy t p))
    (hu_int : ∀ p, Integrable (fun t ↦ u t p))
    (hψ_int : ∀ p, Integrable (fun t ↦ ψ t p))
    (hvx_int : ∀ p, Integrable (fun t ↦ vx t p))
    (hvy_int : ∀ p, Integrable (fun t ↦ vy t p))
    (hdu_int : ∀ p, Integrable (deriv (fun t ↦ u t p)))
    (hdψ_int : ∀ p, Integrable (deriv (fun t ↦ ψ t p)))
    (hdvx_int : ∀ p, Integrable (deriv (fun t ↦ vx t p)))
    (hdvy_int : ∀ p, Integrable (deriv (fun t ↦ vy t p)))
    (hu_sp : ∀ t, Differentiable ℝ (u t))
    (hvx_sp : ∀ t, Differentiable ℝ (vx t))
    (hvy_sp : ∀ t, Differentiable ℝ (vy t))
    (hu_dom : ∀ q₀, ∃ s ∈ 𝓝 q₀, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ t, ∀ p ∈ s, ‖fderiv ℝ (u t) p‖ ≤ bound t)
    (hvx_dom : ∀ q₀, ∃ s ∈ 𝓝 q₀, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ t, ∀ p ∈ s, ‖fderiv ℝ (vx t) p‖ ≤ bound t)
    (hvy_dom : ∀ q₀, ∃ s ∈ 𝓝 q₀, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ t, ∀ p ∈ s, ‖fderiv ℝ (vy t) p‖ ≤ bound t) :
    IsFirstOrderPMLFreq μ ρ lam
      (fun ω p ↦ timeFourier (fun t ↦ u t p) ω)
      (fun ω p ↦ timeFourier (fun t ↦ ψ t p) ω)
      (fun ω p ↦ timeFourier (fun t ↦ vx t p) ω)
      (fun ω p ↦ timeFourier (fun t ↦ vy t p) ω) := by
  obtain ⟨⟨hpxu_int, hpyu_int⟩, ⟨hpxv_int, hpyv_int⟩,
    ⟨hux_comm, huy_comm⟩, ⟨hvx_comm, hvy_comm⟩⟩ :=
    pml1_dom_comm hu_int hvx_int hvy_int hu_sp hvx_sp hvy_sp hu_dom hvx_dom hvy_dom
  rw [isFirstOrderPMLFreq_iff_algebraic]
  intro ω _ p
  refine ⟨pml_vel_freq_of_time (fun t ↦ (hpml t p).1) (hvx_t p) (hvx_int p) (hdvx_int p)
      (hpxu_int p) (fun ξ ↦ hux_comm ξ p) ω,
    pml_vel_freq_of_time (fun t ↦ (hpml t p).2.1) (hvy_t p) (hvy_int p) (hdvy_int p)
      (hpyu_int p) (fun ξ ↦ huy_comm ξ p) ω, ?_, ?_⟩
  · have eq_ψ : deriv (fun t ↦ ψ t p) = fun t ↦
        ((μ : ℂ) * (lam.dampY (p 1) : ℂ) * partialXC (vx t) p +
          (μ : ℂ) * (lam.dampX (p 0) : ℂ) * partialYC (vy t) p) -
        (lam.dampX (p 0) : ℂ) * (lam.dampY (p 1) : ℂ) * u t p :=
      funext fun t ↦ (hpml t p).2.2.1
    have hF := congrArg (fun g ↦ timeFourier g ω) eq_ψ
    dsimp only at hF
    rw [timeFourier_deriv (hψ_int p) (hψ_t p) (hdψ_int p), pml1_psi_rhs_tf (hpxv_int p)
      (hpyv_int p) (hu_int p) (fun ξ ↦ hvx_comm ξ p) (fun ξ ↦ hvy_comm ξ p)] at hF
    exact hF
  · have eq_u : deriv (fun t ↦ u t p) = fun t ↦
        ((μ : ℂ) * (partialXC (vx t) p + partialYC (vy t) p) -
          ((lam.dampX (p 0) : ℂ) + (lam.dampY (p 1) : ℂ)) * u t p) + ψ t p :=
      funext fun t ↦ by rw [← divergence2DC_def]; exact (hpml t p).2.2.2
    have hF := congrArg (fun g ↦ timeFourier g ω) eq_u
    dsimp only at hF
    rw [timeFourier_deriv (hu_int p) (hu_t p) (hdu_int p), pml1_u_rhs_tf (hpxv_int p)
      (hpyv_int p) (hu_int p) (hψ_int p) (fun ξ ↦ hvx_comm ξ p) (fun ξ ↦ hvy_comm ξ p),
      ← divergence2DC_def] at hF
    exact hF

/-- Inverse Fourier recovery of the time-domain first-order PML system `\label{1orderpml}` from
the frequency-domain stretched-coordinate equations. -/
theorem isFirstOrderPMLC_of_isFirstOrderPMLFreq {μ ρ : ℝ} {lam : PMLDamping}
    {u ψ vx vy : ℝ → Space2D → ℂ}
    (hfreq : IsFirstOrderPMLFreq μ ρ lam
      (fun ω p ↦ timeFourier (fun t ↦ u t p) ω)
      (fun ω p ↦ timeFourier (fun t ↦ ψ t p) ω)
      (fun ω p ↦ timeFourier (fun t ↦ vx t p) ω)
      (fun ω p ↦ timeFourier (fun t ↦ vy t p) ω))
    (hu_t : ∀ p, ContDiff ℝ 1 (fun t ↦ u t p))
    (hψ_t : ∀ p, ContDiff ℝ 1 (fun t ↦ ψ t p))
    (hvx_t : ∀ p, ContDiff ℝ 1 (fun t ↦ vx t p))
    (hvy_t : ∀ p, ContDiff ℝ 1 (fun t ↦ vy t p))
    (hu_int : ∀ p, Integrable (fun t ↦ u t p))
    (hψ_int : ∀ p, Integrable (fun t ↦ ψ t p))
    (hvx_int : ∀ p, Integrable (fun t ↦ vx t p))
    (hvy_int : ∀ p, Integrable (fun t ↦ vy t p))
    (hdu_int : ∀ p, Integrable (deriv (fun t ↦ u t p)))
    (hdψ_int : ∀ p, Integrable (deriv (fun t ↦ ψ t p)))
    (hdvx_int : ∀ p, Integrable (deriv (fun t ↦ vx t p)))
    (hdvy_int : ∀ p, Integrable (deriv (fun t ↦ vy t p)))
    (hpxu_cont : ∀ p, Continuous (fun t ↦ partialXC (u t) p))
    (hpyu_cont : ∀ p, Continuous (fun t ↦ partialYC (u t) p))
    (hpxv_cont : ∀ p, Continuous (fun t ↦ partialXC (vx t) p))
    (hpyv_cont : ∀ p, Continuous (fun t ↦ partialYC (vy t) p))
    (hu_sp : ∀ t, Differentiable ℝ (u t))
    (hvx_sp : ∀ t, Differentiable ℝ (vx t))
    (hvy_sp : ∀ t, Differentiable ℝ (vy t))
    (hu_dom : ∀ q₀, ∃ s ∈ 𝓝 q₀, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ t, ∀ p ∈ s, ‖fderiv ℝ (u t) p‖ ≤ bound t)
    (hvx_dom : ∀ q₀, ∃ s ∈ 𝓝 q₀, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ t, ∀ p ∈ s, ‖fderiv ℝ (vx t) p‖ ≤ bound t)
    (hvy_dom : ∀ q₀, ∃ s ∈ 𝓝 q₀, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ t, ∀ p ∈ s, ‖fderiv ℝ (vy t) p‖ ≤ bound t) :
    IsFirstOrderPMLC μ ρ lam u ψ vx vy := by
  obtain ⟨⟨hpxu_int, hpyu_int⟩, ⟨hpxv_int, hpyv_int⟩,
    ⟨hux_comm, huy_comm⟩, ⟨hvx_comm, hvy_comm⟩⟩ :=
    pml1_dom_comm hu_int hvx_int hvy_int hu_sp hvx_sp hvy_sp hu_dom hvx_dom hvy_dom
  have halg := (isFirstOrderPMLFreq_iff_algebraic μ ρ lam _ _ _ _).mp hfreq
  intro t p
  have hvx := pml_vel_time_of_freq (fun ω hω ↦ by rw [← hux_comm]; exact (halg ω hω p).1)
    (hvx_t p) (hvx_int p) (hdvx_int p) (hpxu_cont p) (hpxu_int p) t
  have hvy := pml_vel_time_of_freq (fun ω hω ↦ by rw [← huy_comm]; exact (halg ω hω p).2.1)
    (hvy_t p) (hvy_int p) (hdvy_int p) (hpyu_cont p) (hpyu_int p) t
  let rhsψ : ℝ → ℂ := fun s ↦ ((μ : ℂ) * (lam.dampY (p 1) : ℂ) * partialXC (vx s) p +
      (μ : ℂ) * (lam.dampX (p 0) : ℂ) * partialYC (vy s) p) -
    (lam.dampX (p 0) : ℂ) * (lam.dampY (p 1) : ℂ) * u s p
  have hψ_res : (fun s ↦ deriv (fun r ↦ ψ r p) s - rhsψ s) = 0 := by
    have hrhs_int : Integrable rhsψ :=
      ((integrable_mul_mul_left _ _ (hpxv_int p)).add
        (integrable_mul_mul_left _ _ (hpyv_int p))).sub (integrable_mul_mul_left _ _ (hu_int p))
    have hc_rhs : Continuous rhsψ :=
      ((continuous_const.mul (hpxv_cont p)).add (continuous_const.mul (hpyv_cont p))).sub
        (continuous_const.mul (hu_t p).continuous)
    refine eq_zero_of_timeFourier_ne_zero ((contDiff_one_continuous_deriv (hψ_t p)).sub hc_rhs)
      (Integrable.sub (hdψ_int p) hrhs_int) fun ω hω ↦ ?_
    rw [timeFourier_sub (f := deriv fun r ↦ ψ r p) (g := rhsψ) (hdψ_int p) hrhs_int,
      timeFourier_deriv (hψ_int p) ((hψ_t p).differentiable one_ne_zero) (hdψ_int p)]
    dsimp only [rhsψ]
    rw [pml1_psi_rhs_tf (hpxv_int p) (hpyv_int p) (hu_int p)
      (fun ξ ↦ hvx_comm ξ p) (fun ξ ↦ hvy_comm ξ p)]
    exact sub_eq_zero.mpr (halg ω hω p).2.2.1
  let rhsu : ℝ → ℂ := fun s ↦ ((μ : ℂ) * (partialXC (vx s) p + partialYC (vy s) p) -
      ((lam.dampX (p 0) : ℂ) + (lam.dampY (p 1) : ℂ)) * u s p) + ψ s p
  have hu_res : (fun s ↦ deriv (fun r ↦ u r p) s - rhsu s) = 0 := by
    have hrhs_int : Integrable rhsu :=
      ((((hpxv_int p).add (hpyv_int p)).const_mul _).sub
        ((hu_int p).const_mul _)).add (hψ_int p)
    have hc_rhs : Continuous rhsu :=
      ((continuous_const.mul ((hpxv_cont p).add (hpyv_cont p))).sub
        (continuous_const.mul (hu_t p).continuous)).add (hψ_t p).continuous
    refine eq_zero_of_timeFourier_ne_zero ((contDiff_one_continuous_deriv (hu_t p)).sub hc_rhs)
      (Integrable.sub (hdu_int p) hrhs_int) fun ω hω ↦ ?_
    rw [timeFourier_sub (f := deriv fun r ↦ u r p) (g := rhsu) (hdu_int p) hrhs_int,
      timeFourier_deriv (hu_int p) ((hu_t p).differentiable one_ne_zero) (hdu_int p)]
    dsimp only [rhsu]
    rw [pml1_u_rhs_tf (hpxv_int p) (hpyv_int p) (hu_int p) (hψ_int p)
      (fun ξ ↦ hvx_comm ξ p) (fun ξ ↦ hvy_comm ξ p), ← divergence2DC_def]
    exact sub_eq_zero.mpr (halg ω hω p).2.2.2
  refine ⟨hvx, hvy, sub_eq_zero.mp (congrFun hψ_res t), ?_⟩
  have hu_pt := sub_eq_zero.mp (congrFun hu_res t)
  simpa only [rhsu, ← divergence2DC_def] using hu_pt

end FirstOrderPML

end

end Papers.arxiv_2411_12443
