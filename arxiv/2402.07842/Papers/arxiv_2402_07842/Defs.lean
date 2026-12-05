module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yamen Hamdouni, "Exact lower bound of the
   uncertainty principle product for the harmonic oscillator with position-momentum coupling",
   arXiv:2402.07842 (v1), https://arxiv.org/abs/2402.07842v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import PaperLib.LinearAlgebra.QuantumInformation.RobertsonSchrodinger
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Canonical Operators, Schwartz-L² Bridge, and Uncertainty Setup

This module defines the physical parameters, canonical Schwartz-space position, momentum,
coupled-oscillator Hamiltonian, and ladder operators on $\mathcal{S}(\mathbb{R}, \mathbb{C})$,
bridges them cleanly to the $L^2(\mathbb{R}, \mathbb{C})$ inner product space via
`SchwartzMap.toLpCLM ℂ ℂ 2 volume`, proves symmetry and canonical commutation relations, and
connects directly to `QuantumInformation.robertson_schrodinger_uncertainty`.

## Main declarations

- `Papers.arxiv_2402_07842.effFreq`: effective oscillator frequency
  $\Omega = \sqrt{\omega^2 - \mu^2}$.
- `Papers.arxiv_2402_07842.SchwartzL2`, `toSchwartzL2`: canonical $L^2(\mathbb{R}, \mathbb{C})$
  subspace of Schwartz states, inheriting `InnerProductSpace ℂ SchwartzL2`.
- `Papers.arxiv_2402_07842.schwartzEnd`: linear endomorphism on `SchwartzL2` induced by a
  `ℂ`-linear operator on $\mathcal{S}(\mathbb{R}, \mathbb{C})$.
- `Papers.arxiv_2402_07842.xOp`, `pOp`, `hamiltonianOp`, `annihilationOp`, `creationOp`:
  position, momentum, coupled-oscillator Hamiltonian, and ladder operators on
  $\mathcal{S}(\mathbb{R}, \mathbb{C})$.
- `Papers.arxiv_2402_07842.commutator_xOp_pOp`, `commutator_annihilation_creation`,
  `hamiltonianOp_eq_ladder`: CCRs and algebraic factorization of the Hamiltonian.
- `Papers.arxiv_2402_07842.heisenberg_xOp_pOp`, `robertson_schrodinger_xOp_pOp`: Heisenberg and
  Robertson–Schrödinger uncertainty bounds from `QuantumInformation`.

## Source correspondence

- `main.tex` (arXiv:2402.07842v1):
  - Eq. (1) (`main.tex` L25): `heisenberg_xOp_pOp`
  - Eq. (2) (`\label{ham}`, `main.tex` L29): `hamiltonianOp`
  - Eq. (3) (`\label{shro1}`, `main.tex` L33): `hamiltonianOp_apply_apply`
  - Eq. (22)–(23) (`main.tex` L118–119): `annihilationOp`, `creationOp`

## Formalization Notes

- Standing condition `|μ| < ω` replaces the one-sided paper condition `μ < ω` (`main.tex` L16,
  L56, L58), because `μ ≤ -ω` yields `ω² - μ² ≤ 0`. See `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory SchwartzMap ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2402_07842

/-! ### 1. Effective Frequency and Parameter Lemmas -/

/-- Effective frequency $\Omega = \sqrt{\omega^2 - \mu^2}$ of the coupled harmonic oscillator. -/
def effFreq (ω μ : ℝ) : ℝ :=
  Real.sqrt (ω ^ 2 - μ ^ 2)

theorem effFreq_def (ω μ : ℝ) : effFreq ω μ = Real.sqrt (ω ^ 2 - μ ^ 2) :=
  effFreq.eq_1 ω μ

lemma effFreq_sq {ω μ : ℝ} (hμ : |μ| < ω) : effFreq ω μ ^ 2 = ω ^ 2 - μ ^ 2 := by
  have hωμ : 0 < ω ^ 2 - μ ^ 2 := by nlinarith [abs_lt.mp hμ]
  rw [effFreq_def, Real.sq_sqrt hωμ.le]

lemma effFreq_pos {ω μ : ℝ} (hμ : |μ| < ω) : 0 < effFreq ω μ := by
  have hωμ : 0 < ω ^ 2 - μ ^ 2 := by nlinarith [abs_lt.mp hμ]
  rw [effFreq_def]
  exact Real.sqrt_pos.mpr hωμ

lemma effFreq_ne_zero {ω μ : ℝ} (hμ : |μ| < ω) : effFreq ω μ ≠ 0 :=
  (effFreq_pos hμ).ne'

lemma effFreq_le_omega {ω μ : ℝ} (hμ : |μ| < ω) : effFreq ω μ ≤ ω := by
  have hω : 0 < ω := lt_of_le_of_lt (abs_nonneg μ) hμ
  rw [effFreq_def, Real.sqrt_le_iff]
  exact ⟨hω.le, by nlinarith [sq_nonneg μ]⟩

lemma omega_pos_of_abs_lt {ω μ : ℝ} (hμ : |μ| < ω) : 0 < ω :=
  lt_of_le_of_lt (abs_nonneg μ) hμ

/-! ### 2. Canonical L² Subspace of Schwartz States -/

/-- Canonical embedding of $\mathcal{S}(\mathbb{R}, \mathbb{C})$ into $L^2(\mathbb{R}, \mathbb{C})$
as a continuous linear map. -/
def schwartzToL2 : 𝓢(ℝ, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  SchwartzMap.toLpCLM ℂ ℂ 2 volume

lemma schwartzToL2_def :
    schwartzToL2 = SchwartzMap.toLpCLM ℂ ℂ 2 volume :=
  schwartzToL2.eq_1

@[simp]
lemma schwartzToL2_apply (f : 𝓢(ℝ, ℂ)) : schwartzToL2 f = f.toLp 2 volume := by
  rw [schwartzToL2_def, SchwartzMap.toLpCLM_apply]

lemma schwartzToL2_injective : Function.Injective schwartzToL2 := by
  intro f g h
  simp only [schwartzToL2_apply] at h
  exact SchwartzMap.injective_toLp 2 volume h

/-- The image of $\mathcal{S}(\mathbb{R}, \mathbb{C})$ in $L^2(\mathbb{R}, \mathbb{C})$, equipped
with the inherited `NormedAddCommGroup` and `InnerProductSpace ℂ` instances from `Lp ℂ 2 volume`.
-/
abbrev SchwartzL2 : Type :=
  ↥(LinearMap.range schwartzToL2.toLinearMap)

/-- Linear equivalence between $\mathcal{S}(\mathbb{R}, \mathbb{C})$ and `SchwartzL2`. -/
def schwartzEquivSchwartzL2 : 𝓢(ℝ, ℂ) ≃ₗ[ℂ] SchwartzL2 :=
  LinearEquiv.ofInjective schwartzToL2.toLinearMap schwartzToL2_injective

/-- Inject a Schwartz function into the $L^2$-inner-product subspace `SchwartzL2`. -/
def toSchwartzL2 (f : 𝓢(ℝ, ℂ)) : SchwartzL2 :=
  schwartzEquivSchwartzL2 f

lemma toSchwartzL2_def (f : 𝓢(ℝ, ℂ)) :
    toSchwartzL2 f = schwartzEquivSchwartzL2 f :=
  toSchwartzL2.eq_1 f

@[simp]
lemma toSchwartzL2_coe (f : 𝓢(ℝ, ℂ)) : (toSchwartzL2 f : Lp ℂ 2 volume) = f.toLp 2 volume := by
  rw [toSchwartzL2_def, schwartzEquivSchwartzL2.eq_1]
  simp [schwartzToL2_apply]

lemma toSchwartzL2_injective : Function.Injective toSchwartzL2 := by
  intro f g h
  rw [toSchwartzL2_def, toSchwartzL2_def] at h
  exact schwartzEquivSchwartzL2.injective h

@[simp]
lemma toSchwartzL2_add (f g : 𝓢(ℝ, ℂ)) :
    toSchwartzL2 (f + g) = toSchwartzL2 f + toSchwartzL2 g := by
  simp only [toSchwartzL2_def, map_add]

@[simp]
lemma toSchwartzL2_smul (c : ℂ) (f : 𝓢(ℝ, ℂ)) :
    toSchwartzL2 (c • f) = c • toSchwartzL2 f := by
  simp only [toSchwartzL2_def, map_smul]

@[simp]
lemma toSchwartzL2_sub (f g : 𝓢(ℝ, ℂ)) :
    toSchwartzL2 (f - g) = toSchwartzL2 f - toSchwartzL2 g := by
  simp only [toSchwartzL2_def, map_sub]

@[simp]
lemma toSchwartzL2_neg (f : 𝓢(ℝ, ℂ)) :
    toSchwartzL2 (-f) = -toSchwartzL2 f := by
  simp only [toSchwartzL2_def, map_neg]

/-- The $L^2$ inner product of two Schwartz states as an integral over $\mathbb{R}$. -/
lemma inner_toSchwartzL2 (f g : 𝓢(ℝ, ℂ)) :
    ⟪toSchwartzL2 f, toSchwartzL2 g⟫_ℂ = ∫ x : ℝ, starRingEnd ℂ (f x) * g x := by
  have hcoe :=
    Submodule.coe_inner (LinearMap.range schwartzToL2.toLinearMap) (toSchwartzL2 f) (toSchwartzL2 g)
  rw [hcoe, toSchwartzL2_coe, toSchwartzL2_coe, SchwartzMap.inner_toL2_toL2_eq f g volume]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [mul_comm]

/-- The squared norm of `toSchwartzL2 f` is the $L^2$ integral of $\|f(x)\|^2$. -/
lemma norm_sq_toSchwartzL2 (f : 𝓢(ℝ, ℂ)) :
    ‖toSchwartzL2 f‖ ^ 2 = ∫ x : ℝ, ‖f x‖ ^ 2 := by
  have h1 : (‖toSchwartzL2 f‖ ^ 2 : ℂ) = ⟪toSchwartzL2 f, toSchwartzL2 f⟫_ℂ :=
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (toSchwartzL2 f)).symm
  rw [inner_toSchwartzL2] at h1
  have hpt : ∀ x : ℝ, starRingEnd ℂ (f x) * f x = ((‖f x‖ ^ 2 : ℝ) : ℂ) := fun x ↦ by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hpt] at h1
  have hint : ∫ x : ℝ, ((‖f x‖ ^ 2 : ℝ) : ℂ) = ((∫ x : ℝ, ‖f x‖ ^ 2 : ℝ) : ℂ) :=
    integral_ofReal
  rw [hint] at h1
  exact_mod_cast h1

@[simp]
lemma schwartzEquivSchwartzL2_symm_toSchwartzL2 (f : 𝓢(ℝ, ℂ)) :
    schwartzEquivSchwartzL2.symm (toSchwartzL2 f) = f := by
  rw [toSchwartzL2_def]
  exact schwartzEquivSchwartzL2.symm_apply_apply f

lemma schwartzEquivSchwartzL2_surjective (ψ : SchwartzL2) :
    ∃ f : 𝓢(ℝ, ℂ), toSchwartzL2 f = ψ := by
  obtain ⟨f, hf⟩ := schwartzEquivSchwartzL2.surjective ψ
  exact ⟨f, by rwa [toSchwartzL2_def]⟩

/-- Transport a `ℂ`-linear operator on $\mathcal{S}(\mathbb{R}, \mathbb{C})$ to a linear
endomorphism on the inner-product space `SchwartzL2`. -/
def schwartzEnd (T : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ)) : SchwartzL2 →ₗ[ℂ] SchwartzL2 :=
  schwartzEquivSchwartzL2.toLinearMap ∘ₗ T ∘ₗ schwartzEquivSchwartzL2.symm.toLinearMap

lemma schwartzEnd_def (T : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ)) :
    schwartzEnd T =
      schwartzEquivSchwartzL2.toLinearMap ∘ₗ T ∘ₗ schwartzEquivSchwartzL2.symm.toLinearMap :=
  schwartzEnd.eq_1 T

@[simp]
lemma schwartzEnd_apply (T : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ)) (f : 𝓢(ℝ, ℂ)) :
    schwartzEnd T (toSchwartzL2 f) = toSchwartzL2 (T f) := by
  rw [schwartzEnd_def, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
    schwartzEquivSchwartzL2_symm_toSchwartzL2, toSchwartzL2_def]

@[simp]
lemma schwartzEnd_comp (T S : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ)) :
    schwartzEnd (T ∘ₗ S) = schwartzEnd T ∘ₗ schwartzEnd S := by
  ext ψ
  obtain ⟨f, rfl⟩ := schwartzEquivSchwartzL2_surjective ψ
  simp

@[simp]
lemma schwartzEnd_add (T S : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ)) :
    schwartzEnd (T + S) = schwartzEnd T + schwartzEnd S := by
  ext ψ
  obtain ⟨f, rfl⟩ := schwartzEquivSchwartzL2_surjective ψ
  simp

@[simp]
lemma schwartzEnd_sub (T S : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ)) :
    schwartzEnd (T - S) = schwartzEnd T - schwartzEnd S := by
  ext ψ
  obtain ⟨f, rfl⟩ := schwartzEquivSchwartzL2_surjective ψ
  simp

@[simp]
lemma schwartzEnd_smul (c : ℂ) (T : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ)) :
    schwartzEnd (c • T) = c • schwartzEnd T := by
  ext ψ
  obtain ⟨f, rfl⟩ := schwartzEquivSchwartzL2_surjective ψ
  simp

@[simp]
lemma schwartzEnd_id :
    schwartzEnd (LinearMap.id : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ)) = LinearMap.id := by
  ext ψ
  obtain ⟨f, rfl⟩ := schwartzEquivSchwartzL2_surjective ψ
  simp

lemma schwartzEnd_isSymmetric_iff (T : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ)) :
    (schwartzEnd T).IsSymmetric ↔
      ∀ f g : 𝓢(ℝ, ℂ),
        ∫ x : ℝ, starRingEnd ℂ (T f x) * g x = ∫ x : ℝ, starRingEnd ℂ (f x) * T g x := by
  constructor
  · intro h f g
    have hfg := h (toSchwartzL2 f) (toSchwartzL2 g)
    simpa only [schwartzEnd_apply, inner_toSchwartzL2] using hfg
  · intro h ψ φ
    obtain ⟨f, rfl⟩ := schwartzEquivSchwartzL2_surjective ψ
    obtain ⟨g, rfl⟩ := schwartzEquivSchwartzL2_surjective φ
    simpa only [schwartzEnd_apply, inner_toSchwartzL2] using h f g

/-! ### 3. Position, Momentum, Hamiltonian, and Ladder Operators on 𝓢(ℝ, ℂ) -/

private lemma hasTemperateGrowth_ofReal_id :
    (fun x : ℝ ↦ (x : ℂ)).HasTemperateGrowth :=
  Complex.hasTemperateGrowth_ofReal.comp Function.HasTemperateGrowth.id'

/-- Position operator $\hat{x} f(x) = x f(x)$ on $\mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
def xOp : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ))

lemma xOp_def : xOp = SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ)) :=
  xOp.eq_1

@[simp]
lemma xOp_apply_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) : xOp f x = (x : ℂ) * f x := by
  rw [xOp_def, SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_ofReal_id, smul_eq_mul]

/-- Canonical momentum operator $\hat{p} f(x) = -i \hbar f'(x)$ on
$\mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
def pOp (ħ : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  (-Complex.I * (ħ : ℂ)) • SchwartzMap.derivCLM ℂ ℂ

lemma pOp_def (ħ : ℝ) :
    pOp ħ = (-Complex.I * (ħ : ℂ)) • SchwartzMap.derivCLM ℂ ℂ :=
  pOp.eq_1 ħ

@[simp]
lemma pOp_apply_apply (ħ : ℝ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    pOp ħ f x = -Complex.I * (ħ : ℂ) * deriv f x := by
  rw [pOp_def, smul_apply, smul_apply, SchwartzMap.derivCLM_apply, smul_eq_mul, mul_assoc]

/-- Position-squared operator $\hat{x}^2$ on $\mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
def xSqOp : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) := xOp.comp xOp

lemma xSqOp_def : xSqOp = xOp.comp xOp :=
  xSqOp.eq_1

@[simp]
lemma xSqOp_apply_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    xSqOp f x = (x : ℂ) ^ 2 * f x := by
  rw [xSqOp_def, comp_apply, xOp_apply_apply, xOp_apply_apply]
  ring

/-- Momentum-squared operator $\hat{p}^2$ on $\mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
def pSqOp (ħ : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) := (pOp ħ).comp (pOp ħ)

lemma pSqOp_def (ħ : ℝ) : pSqOp ħ = (pOp ħ).comp (pOp ħ) :=
  pSqOp.eq_1 ħ

@[simp]
lemma pSqOp_apply_apply (ħ : ℝ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    pSqOp ħ f x = -((ħ : ℂ) ^ 2) * deriv (deriv f) x := by
  rw [pSqOp_def, comp_apply, pOp_apply_apply]
  have hd : ⇑(pOp ħ f) = fun y : ℝ ↦ -Complex.I * (ħ : ℂ) * deriv f y :=
    funext (pOp_apply_apply ħ f)
  have hderiv_coe : ⇑(SchwartzMap.derivCLM ℂ ℂ f) = deriv ⇑f :=
    funext (SchwartzMap.derivCLM_apply ℂ f)
  have hdiff : DifferentiableAt ℝ (deriv f) x := by
    rw [← hderiv_coe]
    exact (SchwartzMap.derivCLM ℂ ℂ f).differentiableAt
  rw [hd, deriv_const_mul _ hdiff]
  calc
    -Complex.I * (ħ : ℂ) * (-Complex.I * (ħ : ℂ) * deriv (deriv f) x)
      = (Complex.I * Complex.I) * (ħ : ℂ) ^ 2 * deriv (deriv f) x := by ring
    _ = -((ħ : ℂ) ^ 2) * deriv (deriv f) x := by rw [Complex.I_mul_I]; ring

/-- Coupled harmonic oscillator Hamiltonian
$\hat{H} = \frac{\hat{p}^2}{2m} + \frac{1}{2} m \omega^2 \hat{x}^2 +
\frac{\mu}{2}(\hat{x}\hat{p} + \hat{p}\hat{x})$ on $\mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
def hamiltonianOp (m ω μ ħ : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  ((1 / (2 * m) : ℝ) : ℂ) • pSqOp ħ +
    ((m * ω ^ 2 / 2 : ℝ) : ℂ) • xSqOp +
    ((μ / 2 : ℝ) : ℂ) • (xOp.comp (pOp ħ) + (pOp ħ).comp xOp)

lemma hamiltonianOp_def (m ω μ ħ : ℝ) :
    hamiltonianOp m ω μ ħ =
      ((1 / (2 * m) : ℝ) : ℂ) • pSqOp ħ +
        ((m * ω ^ 2 / 2 : ℝ) : ℂ) • xSqOp +
        ((μ / 2 : ℝ) : ℂ) • (xOp.comp (pOp ħ) + (pOp ħ).comp xOp) :=
  hamiltonianOp.eq_1 m ω μ ħ

private lemma hasDerivAt_ofReal_mul (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (y : ℂ) * f y) (f x + (x : ℂ) * deriv f x) x := by
  have hfun : (fun y : ℝ ↦ (y : ℂ) * f y) = (fun y : ℝ ↦ (y : ℂ)) * ⇑f := rfl
  rw [hfun]
  have h1 : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  simpa [mul_comm, add_comm] using h1.mul (f.hasDerivAt x)

private lemma hasDerivAt_deriv_schwartz (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    HasDerivAt (deriv f) (deriv (deriv f) x) x := by
  have hderiv_coe : ⇑(SchwartzMap.derivCLM ℂ ℂ f) = deriv ⇑f :=
    funext (SchwartzMap.derivCLM_apply ℂ f)
  have h := (SchwartzMap.derivCLM ℂ ℂ f).hasDerivAt x
  rwa [hderiv_coe] at h

/-- Explicit differential action of $\hat{H}$ on $\mathcal{S}(\mathbb{R}, \mathbb{C})$:
$-\frac{\hbar^2}{2m}\psi''(x) + \frac{1}{2}m\omega^2 x^2 \psi(x)
- \frac{i\hbar\mu}{2}(2 x \psi'(x) + \psi(x))$. -/
@[simp]
lemma hamiltonianOp_apply_apply (m ω μ ħ : ℝ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    hamiltonianOp m ω μ ħ f x =
      -((ħ : ℂ) ^ 2 / (2 * (m : ℂ))) * deriv (deriv f) x +
        ((1 / 2 : ℂ) * (m : ℂ) * (ω : ℂ) ^ 2) * (x : ℂ) ^ 2 * f x -
        (Complex.I * (ħ : ℂ) * (μ : ℂ) / 2) * (2 * (x : ℂ) * deriv f x + f x) := by
  have hmul : ⇑(xOp f) = fun y : ℝ ↦ (y : ℂ) * f y := funext (xOp_apply_apply f)
  have hxp_deriv : deriv (xOp f) x = f x + (x : ℂ) * deriv f x := by
    rw [hmul, (hasDerivAt_ofReal_mul f x).deriv]
  rw [hamiltonianOp_def]
  simp only [add_apply, smul_apply, comp_apply, pSqOp_apply_apply, xSqOp_apply_apply,
    xOp_apply_apply, pOp_apply_apply, hxp_deriv, smul_eq_mul]
  push_cast
  ring

/-- Normalization denominator identity
$\sqrt{2m\hbar\Omega} = \sqrt{2m\hbar}(\omega^2 - \mu^2)^{1/4}$ for
$\Omega = \sqrt{\omega^2 - \mu^2}$. -/
lemma sqrt_ladder_denom_eq {m ω μ ħ : ℝ} (hm : 0 ≤ m) (hħ : 0 ≤ ħ) (hμ : |μ| ≤ ω) :
    Real.sqrt (2 * m * ħ * effFreq ω μ) =
      Real.sqrt (2 * m * ħ) * (ω ^ 2 - μ ^ 2) ^ (1 / 4 : ℝ) := by
  have hωμ : 0 ≤ ω ^ 2 - μ ^ 2 := by nlinarith [abs_le.mp hμ]
  rw [Real.sqrt_mul (by positivity), effFreq_def, Real.sqrt_eq_rpow (Real.sqrt (ω ^ 2 - μ ^ 2)),
    Real.sqrt_eq_rpow (ω ^ 2 - μ ^ 2), ← Real.rpow_mul hωμ]
  norm_num

/-- Annihilation operator
$\hat{a} = \frac{1}{\sqrt{2m\hbar\Omega}}\bigl[m(i\mu + \Omega)\hat{x} + i\hat{p}\bigr]$
on $\mathcal{S}(\mathbb{R}, \mathbb{C})$, where $\Omega = \sqrt{\omega^2 - \mu^2}$. -/
def annihilationOp (m ω μ ħ : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  ((Real.sqrt (2 * m * ħ * effFreq ω μ))⁻¹ : ℂ) •
    (((m : ℂ) * (Complex.I * (μ : ℂ) + (effFreq ω μ : ℂ))) • xOp + Complex.I • pOp ħ)

lemma annihilationOp_def (m ω μ ħ : ℝ) :
    annihilationOp m ω μ ħ =
      ((Real.sqrt (2 * m * ħ * effFreq ω μ))⁻¹ : ℂ) •
        (((m : ℂ) * (Complex.I * (μ : ℂ) + (effFreq ω μ : ℂ))) • xOp + Complex.I • pOp ħ) :=
  annihilationOp.eq_1 m ω μ ħ

/-- Creation operator
$\hat{a}^\dagger = \frac{1}{\sqrt{2m\hbar\Omega}}\bigl[m(-i\mu + \Omega)\hat{x} - i\hat{p}\bigr]$
on $\mathcal{S}(\mathbb{R}, \mathbb{C})$, where $\Omega = \sqrt{\omega^2 - \mu^2}$. -/
def creationOp (m ω μ ħ : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  ((Real.sqrt (2 * m * ħ * effFreq ω μ))⁻¹ : ℂ) •
    (((m : ℂ) * (-Complex.I * (μ : ℂ) + (effFreq ω μ : ℂ))) • xOp - Complex.I • pOp ħ)

lemma creationOp_def (m ω μ ħ : ℝ) :
    creationOp m ω μ ħ =
      ((Real.sqrt (2 * m * ħ * effFreq ω μ))⁻¹ : ℂ) •
        (((m : ℂ) * (-Complex.I * (μ : ℂ) + (effFreq ω μ : ℂ))) • xOp - Complex.I • pOp ħ) :=
  creationOp.eq_1 m ω μ ħ

@[simp]
lemma annihilationOp_apply_apply (m ω μ ħ : ℝ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    annihilationOp m ω μ ħ f x =
      ((Real.sqrt (2 * m * ħ * effFreq ω μ))⁻¹ : ℂ) *
        ((m : ℂ) * (Complex.I * (μ : ℂ) + (effFreq ω μ : ℂ)) * ((x : ℂ) * f x) +
          (ħ : ℂ) * deriv f x) := by
  rw [annihilationOp_def]
  simp only [smul_apply, add_apply, xOp_apply_apply, pOp_apply_apply, smul_eq_mul]
  have hi2 : Complex.I * (-Complex.I * (ħ : ℂ) * deriv f x) = (ħ : ℂ) * deriv f x := by
    calc
      Complex.I * (-Complex.I * (ħ : ℂ) * deriv f x)
        = -(Complex.I * Complex.I) * (ħ : ℂ) * deriv f x := by ring
      _ = (ħ : ℂ) * deriv f x := by rw [Complex.I_mul_I]; ring
  linear_combination ((Real.sqrt (2 * m * ħ * effFreq ω μ) : ℂ)⁻¹) * hi2

@[simp]
lemma creationOp_apply_apply (m ω μ ħ : ℝ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    creationOp m ω μ ħ f x =
      ((Real.sqrt (2 * m * ħ * effFreq ω μ))⁻¹ : ℂ) *
        ((m : ℂ) * (-Complex.I * (μ : ℂ) + (effFreq ω μ : ℂ)) * ((x : ℂ) * f x) -
          (ħ : ℂ) * deriv f x) := by
  rw [creationOp_def]
  simp only [smul_apply, sub_apply, xOp_apply_apply, pOp_apply_apply, smul_eq_mul]
  have hi2 : Complex.I * (-Complex.I * (ħ : ℂ) * deriv f x) = (ħ : ℂ) * deriv f x := by
    calc
      Complex.I * (-Complex.I * (ħ : ℂ) * deriv f x)
        = -(Complex.I * Complex.I) * (ħ : ℂ) * deriv f x := by ring
      _ = (ħ : ℂ) * deriv f x := by rw [Complex.I_mul_I]; ring
  linear_combination -((Real.sqrt (2 * m * ħ * effFreq ω μ) : ℂ)⁻¹) * hi2

/-! ### 4. Canonical Commutation Relations and Factorization -/

/-- Canonical commutation relation $[\hat{x}, \hat{p}] = i \hbar\,\mathrm{id}$ on
$\mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
lemma commutator_xOp_pOp (ħ : ℝ) :
    xOp.comp (pOp ħ) - (pOp ħ).comp xOp =
      (Complex.I * (ħ : ℂ)) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) := by
  ext f x
  simp only [sub_apply, comp_apply, smul_apply, id_apply, xOp_apply_apply, pOp_apply_apply,
    smul_eq_mul]
  have hmul : ⇑(xOp f) = fun y : ℝ ↦ (y : ℂ) * f y := funext (xOp_apply_apply f)
  have hxp_deriv : deriv (xOp f) x = f x + (x : ℂ) * deriv f x := by
    rw [hmul, (hasDerivAt_ofReal_mul f x).deriv]
  rw [hxp_deriv]
  ring

/-- Canonical commutation relation $[\hat{a}, \hat{a}^\dagger] = \mathrm{id}$ on
$\mathcal{S}(\mathbb{R}, \mathbb{C})$ whenever $m > 0$, $\hbar > 0$, $|\mu| < \omega$. -/
theorem commutator_annihilation_creation {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) :
    (annihilationOp m ω μ ħ).comp (creationOp m ω μ ħ) -
        (creationOp m ω μ ħ).comp (annihilationOp m ω μ ħ) =
      ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) := by
  have hΩ : 0 < effFreq ω μ := effFreq_pos hμ
  have hc_pos : 0 < Real.sqrt (2 * m * ħ * effFreq ω μ) := Real.sqrt_pos.mpr (by positivity)
  have hc_sq : (Real.sqrt (2 * m * ħ * effFreq ω μ) : ℂ) ^ 2 =
      2 * (m : ℂ) * (ħ : ℂ) * (effFreq ω μ : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ 2 * m * ħ * effFreq ω μ)
  ext f x
  simp only [sub_apply, comp_apply, id_apply, annihilationOp_apply_apply,
    creationOp_apply_apply]
  have hf_ad : ⇑(creationOp m ω μ ħ f) = fun y : ℝ ↦
      ((Real.sqrt (2 * m * ħ * effFreq ω μ))⁻¹ : ℂ) *
        ((m : ℂ) * (-Complex.I * (μ : ℂ) + (effFreq ω μ : ℂ)) * ((y : ℂ) * f y) -
          (ħ : ℂ) * deriv f y) :=
    funext (creationOp_apply_apply m ω μ ħ f)
  have hf_a : ⇑(annihilationOp m ω μ ħ f) = fun y : ℝ ↦
      ((Real.sqrt (2 * m * ħ * effFreq ω μ))⁻¹ : ℂ) *
        ((m : ℂ) * (Complex.I * (μ : ℂ) + (effFreq ω μ : ℂ)) * ((y : ℂ) * f y) +
          (ħ : ℂ) * deriv f y) :=
    funext (annihilationOp_apply_apply m ω μ ħ f)
  have hdx := hasDerivAt_ofReal_mul f x
  have hd2 := hasDerivAt_deriv_schwartz f x
  have hderiv_ad : deriv (creationOp m ω μ ħ f) x =
      ((Real.sqrt (2 * m * ħ * effFreq ω μ))⁻¹ : ℂ) *
        ((m : ℂ) * (-Complex.I * (μ : ℂ) + (effFreq ω μ : ℂ)) * (f x + (x : ℂ) * deriv f x) -
          (ħ : ℂ) * deriv (deriv f) x) := by
    rw [hf_ad]
    exact ((hdx.const_mul _).sub (hd2.const_mul _)).const_mul _ |>.deriv
  have hderiv_a : deriv (annihilationOp m ω μ ħ f) x =
      ((Real.sqrt (2 * m * ħ * effFreq ω μ))⁻¹ : ℂ) *
        ((m : ℂ) * (Complex.I * (μ : ℂ) + (effFreq ω μ : ℂ)) * (f x + (x : ℂ) * deriv f x) +
          (ħ : ℂ) * deriv (deriv f) x) := by
    rw [hf_a]
    exact ((hdx.const_mul _).add (hd2.const_mul _)).const_mul _ |>.deriv
  rw [hderiv_ad, hderiv_a]
  have hc_ne : (Real.sqrt (2 * m * ħ * effFreq ω μ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hc_pos.ne'
  field_simp [hc_ne]
  rw [hc_sq]
  ring

/-- Factorization of the coupled harmonic oscillator Hamiltonian in terms of the ladder
operators:
$\hat{H} = \hbar\Omega\bigl(\hat{a}^\dagger \hat{a} + \frac{1}{2}\mathrm{id}\bigr)$
on $\mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
theorem hamiltonianOp_eq_ladder {m ω μ ħ : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hμ : |μ| < ω) :
    ((ħ * effFreq ω μ : ℝ) : ℂ) •
        ((creationOp m ω μ ħ).comp (annihilationOp m ω μ ħ) +
          (1 / 2 : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) =
      hamiltonianOp m ω μ ħ := by
  have hΩ : 0 < effFreq ω μ := effFreq_pos hμ
  have hΩ_sq : (effFreq ω μ : ℂ) ^ 2 = (ω : ℂ) ^ 2 - (μ : ℂ) ^ 2 := by
    exact_mod_cast effFreq_sq hμ
  have hc_pos : 0 < Real.sqrt (2 * m * ħ * effFreq ω μ) := Real.sqrt_pos.mpr (by positivity)
  have hc_sq : (Real.sqrt (2 * m * ħ * effFreq ω μ) : ℂ) ^ 2 =
      2 * (m : ℂ) * (ħ : ℂ) * (effFreq ω μ : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ 2 * m * ħ * effFreq ω μ)
  ext f x
  simp only [smul_apply, add_apply, comp_apply, id_apply, creationOp_apply_apply,
    annihilationOp_apply_apply, hamiltonianOp_apply_apply, smul_eq_mul]
  have hf_a : ⇑(annihilationOp m ω μ ħ f) = fun y : ℝ ↦
      ((Real.sqrt (2 * m * ħ * effFreq ω μ))⁻¹ : ℂ) *
        ((m : ℂ) * (Complex.I * (μ : ℂ) + (effFreq ω μ : ℂ)) * ((y : ℂ) * f y) +
          (ħ : ℂ) * deriv f y) :=
    funext (annihilationOp_apply_apply m ω μ ħ f)
  have hdx := hasDerivAt_ofReal_mul f x
  have hd2 := hasDerivAt_deriv_schwartz f x
  have hderiv_a : deriv (annihilationOp m ω μ ħ f) x =
      ((Real.sqrt (2 * m * ħ * effFreq ω μ))⁻¹ : ℂ) *
        ((m : ℂ) * (Complex.I * (μ : ℂ) + (effFreq ω μ : ℂ)) * (f x + (x : ℂ) * deriv f x) +
          (ħ : ℂ) * deriv (deriv f) x) := by
    rw [hf_a]
    exact ((hdx.const_mul _).add (hd2.const_mul _)).const_mul _ |>.deriv
  rw [hderiv_a]
  have hc_ne : (Real.sqrt (2 * m * ħ * effFreq ω μ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hc_pos.ne'
  have hm_ne : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hΩ_ne : (effFreq ω μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΩ.ne'
  have hω_c : (ω : ℂ) ^ 2 = (effFreq ω μ : ℂ) ^ 2 + (μ : ℂ) ^ 2 := by
    rw [hΩ_sq]; ring
  push_cast
  field_simp [hc_ne, hm_ne, hΩ_ne]
  rw [hc_sq, hω_c]
  ring_nf
  rw [Complex.I_sq]
  ring

/-! ### 5. Symmetry on SchwartzL2, Adjoint Identities, and Uncertainty Bounds -/

private lemma deriv_starRingEnd_comp (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    deriv (fun y : ℝ ↦ starRingEnd ℂ (f y)) x = starRingEnd ℂ (deriv f x) := by
  have hf : HasDerivAt f (deriv f x) x := f.hasDerivAt x
  have hc : HasDerivAt (fun y : ℝ ↦ starRingEnd ℂ (f y)) (starRingEnd ℂ (deriv f x)) x :=
    (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hf)
  exact hc.deriv

private noncomputable def conjSchwartz (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  f.postcompCLM (Complex.conjCLE.toContinuousLinearMap)

@[simp]
private lemma conjSchwartz_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    conjSchwartz f x = starRingEnd ℂ (f x) := by
  rw [conjSchwartz.eq_1, SchwartzMap.postcompCLM_apply]
  rfl

/-- Formal $L^2$-symmetry identity $\langle f, \hat{x} g \rangle = \langle \hat{x} f, g \rangle$
on $\mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
lemma inner_xOp_toSchwartzL2 (f g : 𝓢(ℝ, ℂ)) :
    ⟪toSchwartzL2 f, toSchwartzL2 (xOp g)⟫_ℂ =
      ⟪toSchwartzL2 (xOp f), toSchwartzL2 g⟫_ℂ := by
  simp only [inner_toSchwartzL2, xOp_apply_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [map_mul, Complex.conj_ofReal]
  ring

/-- Formal $L^2$-symmetry identity $\langle f, \hat{p} g \rangle = \langle \hat{p} f, g \rangle$
on $\mathcal{S}(\mathbb{R}, \mathbb{C})$ via integration by parts. -/
lemma inner_pOp_toSchwartzL2 (ħ : ℝ) (f g : 𝓢(ℝ, ℂ)) :
    ⟪toSchwartzL2 f, toSchwartzL2 (pOp ħ g)⟫_ℂ =
      ⟪toSchwartzL2 (pOp ħ f), toSchwartzL2 g⟫_ℂ := by
  simp only [inner_toSchwartzL2, pOp_apply_apply]
  have hibp : ∫ x : ℝ, starRingEnd ℂ (f x) * deriv g x =
      -∫ x : ℝ, deriv (conjSchwartz f) x * g x := by
    simpa [conjSchwartz_apply] using
      SchwartzMap.integral_mul_deriv_eq_neg_deriv_mul (conjSchwartz f) g
  have hconj_deriv : (fun x : ℝ ↦ deriv (conjSchwartz f) x) =
      fun x : ℝ ↦ starRingEnd ℂ (deriv f x) := by
    ext x
    exact deriv_starRingEnd_comp f x
  rw [show (fun x : ℝ ↦ starRingEnd ℂ (f x) * (-Complex.I * (ħ : ℂ) * deriv g x)) =
      fun x : ℝ ↦ (-Complex.I * (ħ : ℂ)) * (starRingEnd ℂ (f x) * deriv g x) by
        ext x; ring,
    integral_const_mul, hibp]
  simp_rw [hconj_deriv]
  rw [show (fun x : ℝ ↦ starRingEnd ℂ (-Complex.I * (ħ : ℂ) * deriv f x) * g x) =
      fun x : ℝ ↦ (Complex.I * (ħ : ℂ)) * (starRingEnd ℂ (deriv f x) * g x) by
        ext x; simp [map_mul, Complex.conj_ofReal]; ring,
    integral_const_mul]
  ring

/-- Symmetry of the position operator `schwartzEnd xOp.toLinearMap` on `SchwartzL2`. -/
lemma isSymmetric_xOp : (schwartzEnd xOp.toLinearMap).IsSymmetric := by
  rw [schwartzEnd_isSymmetric_iff]
  intro f g
  simpa only [inner_toSchwartzL2, ContinuousLinearMap.coe_coe] using
    (inner_xOp_toSchwartzL2 f g).symm

/-- Symmetry of the momentum operator `schwartzEnd (pOp ħ).toLinearMap` on `SchwartzL2`. -/
lemma isSymmetric_pOp (ħ : ℝ) : (schwartzEnd (pOp ħ).toLinearMap).IsSymmetric := by
  rw [schwartzEnd_isSymmetric_iff]
  intro f g
  simpa only [inner_toSchwartzL2, ContinuousLinearMap.coe_coe] using
    (inner_pOp_toSchwartzL2 ħ f g).symm

/-- Symmetry of the Hamiltonian `schwartzEnd (hamiltonianOp m ω μ ħ).toLinearMap` on
`SchwartzL2`. -/
lemma isSymmetric_hamiltonianOp (m ω μ ħ : ℝ) :
    (schwartzEnd (hamiltonianOp m ω μ ħ).toLinearMap).IsSymmetric := by
  intro ψ φ
  obtain ⟨f, rfl⟩ := schwartzEquivSchwartzL2_surjective ψ
  obtain ⟨g, rfl⟩ := schwartzEquivSchwartzL2_surjective φ
  have h1 : (schwartzEnd (xSqOp.toLinearMap)).IsSymmetric := by
    rw [xSqOp_def]; change (schwartzEnd (xOp.toLinearMap ∘ₗ xOp.toLinearMap)).IsSymmetric
    rw [schwartzEnd_comp]
    intro u v
    calc
      ⟪(schwartzEnd xOp.toLinearMap ∘ₗ schwartzEnd xOp.toLinearMap) u, v⟫_ℂ
        = ⟪schwartzEnd xOp.toLinearMap u, schwartzEnd xOp.toLinearMap v⟫_ℂ :=
            isSymmetric_xOp _ _
      _ = ⟪u, (schwartzEnd xOp.toLinearMap ∘ₗ schwartzEnd xOp.toLinearMap) v⟫_ℂ :=
            isSymmetric_xOp _ _
  have h2 : (schwartzEnd ((pSqOp ħ).toLinearMap)).IsSymmetric := by
    rw [pSqOp_def]
    change (schwartzEnd ((pOp ħ).toLinearMap ∘ₗ (pOp ħ).toLinearMap)).IsSymmetric
    rw [schwartzEnd_comp]
    intro u v
    calc
      ⟪(schwartzEnd (pOp ħ).toLinearMap ∘ₗ schwartzEnd (pOp ħ).toLinearMap) u, v⟫_ℂ
        = ⟪schwartzEnd (pOp ħ).toLinearMap u, schwartzEnd (pOp ħ).toLinearMap v⟫_ℂ :=
            isSymmetric_pOp ħ _ _
      _ = ⟪u, (schwartzEnd (pOp ħ).toLinearMap ∘ₗ schwartzEnd (pOp ħ).toLinearMap) v⟫_ℂ :=
            isSymmetric_pOp ħ _ _
  have hxp : (schwartzEnd (xOp.toLinearMap ∘ₗ (pOp ħ).toLinearMap) +
      schwartzEnd ((pOp ħ).toLinearMap ∘ₗ xOp.toLinearMap)).IsSymmetric := by
    intro u v
    rw [schwartzEnd_comp, schwartzEnd_comp]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, inner_add_left, inner_add_right]
    rw [isSymmetric_xOp _ v, isSymmetric_pOp ħ u _,
      isSymmetric_pOp ħ _ v, isSymmetric_xOp u _]
    ring
  rw [hamiltonianOp_def]
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.toLinearMap_comp, schwartzEnd_add, schwartzEnd_smul,
    LinearMap.add_apply, LinearMap.smul_apply, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  have hxp_fg := hxp (toSchwartzL2 f) (toSchwartzL2 g)
  simp only [LinearMap.add_apply, inner_add_left, inner_add_right] at hxp_fg
  rw [h2 (toSchwartzL2 f) (toSchwartzL2 g), h1 (toSchwartzL2 f) (toSchwartzL2 g), hxp_fg]

/-- Formal $L^2$-adjoint identity between $\hat{a}$ and $\hat{a}^\dagger$:
$\langle f, \hat{a} g \rangle = \langle \hat{a}^\dagger f, g \rangle$ on
$\mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
lemma inner_annihilationOp_toSchwartzL2 {m ω μ ħ : ℝ} (f g : 𝓢(ℝ, ℂ)) :
    ⟪toSchwartzL2 f, toSchwartzL2 (annihilationOp m ω μ ħ g)⟫_ℂ =
      ⟪toSchwartzL2 (creationOp m ω μ ħ f), toSchwartzL2 g⟫_ℂ := by
  rw [annihilationOp_def, creationOp_def]
  simp only [smul_apply, add_apply, sub_apply, toSchwartzL2_smul, toSchwartzL2_add,
    toSchwartzL2_sub, inner_smul_right, inner_smul_left, inner_add_right, inner_sub_left,
    map_inv₀, Complex.conj_ofReal, map_mul, Complex.conj_I, map_add, map_neg]
  rw [inner_xOp_toSchwartzL2 f g, inner_pOp_toSchwartzL2 ħ f g]
  ring

/-- Formal $L^2$-adjoint identity $\langle f, \hat{a}^\dagger g \rangle = \langle \hat{a} f, g
\rangle$ on $\mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
lemma inner_creationOp_toSchwartzL2 {m ω μ ħ : ℝ} (f g : 𝓢(ℝ, ℂ)) :
    ⟪toSchwartzL2 f, toSchwartzL2 (creationOp m ω μ ħ g)⟫_ℂ =
      ⟪toSchwartzL2 (annihilationOp m ω μ ħ f), toSchwartzL2 g⟫_ℂ := by
  rw [← inner_conj_symm (toSchwartzL2 (annihilationOp m ω μ ħ f)),
    inner_annihilationOp_toSchwartzL2 g f, inner_conj_symm]

/-- Canonical position-momentum commutator on `SchwartzL2`. -/
lemma commutatorOp_xOp_pOp (ħ : ℝ) (f : 𝓢(ℝ, ℂ)) :
    QuantumInformation.commutatorOp (schwartzEnd xOp.toLinearMap)
        (schwartzEnd (pOp ħ).toLinearMap) (toSchwartzL2 f) =
      ((ħ : ℂ) * Complex.I) • toSchwartzL2 f := by
  rw [QuantumInformation.commutatorOp_apply]
  simp only [schwartzEnd_apply, ContinuousLinearMap.coe_coe, ← toSchwartzL2_sub]
  have h : xOp (pOp ħ f) - pOp ħ (xOp f) = ((ħ : ℂ) * Complex.I) • f := by
    have hc := congrArg (fun T ↦ T f) (commutator_xOp_pOp ħ)
    simpa [sub_apply, comp_apply, smul_apply, id_apply, mul_comm] using hc
  rw [h, toSchwartzL2_smul]

/-- Heisenberg uncertainty principle for position and momentum: for every $L^2$-normalized
Schwartz state $f$, $\Delta x \Delta p \ge \frac{|\hbar|}{2}$ (and $\ge \frac{\hbar}{2}$ for
$\hbar > 0$). -/
theorem heisenberg_xOp_pOp {ħ : ℝ} {f : 𝓢(ℝ, ℂ)}
    (hf : QuantumInformation.IsNormalizedState (toSchwartzL2 f)) :
    |ħ| / 2 ≤ QuantumInformation.stdDev (schwartzEnd xOp.toLinearMap) (toSchwartzL2 f) *
      QuantumInformation.stdDev (schwartzEnd (pOp ħ).toLinearMap) (toSchwartzL2 f) :=
  QuantumInformation.heisenberg_stdDev_uncertainty_of_commutatorOp_eq_smul
    hf isSymmetric_xOp (isSymmetric_pOp ħ) (commutatorOp_xOp_pOp ħ f)

/-- **Robertson–Schrödinger uncertainty inequality** for position and momentum on $L^2$-normalized
Schwartz states:
$\mathrm{Cov}_\psi(\hat{x}, \hat{p})^2 + \frac{\hbar^2}{4} \le
\mathrm{Var}_\psi(\hat{x})\,\mathrm{Var}_\psi(\hat{p})$. -/
theorem robertson_schrodinger_xOp_pOp {ħ : ℝ} {f : 𝓢(ℝ, ℂ)}
    (hf : QuantumInformation.IsNormalizedState (toSchwartzL2 f)) :
    QuantumInformation.covariance (schwartzEnd xOp.toLinearMap)
        (schwartzEnd (pOp ħ).toLinearMap) (toSchwartzL2 f) ^ 2 + ħ ^ 2 / 4 ≤
      QuantumInformation.variance (schwartzEnd xOp.toLinearMap) (toSchwartzL2 f) *
        QuantumInformation.variance (schwartzEnd (pOp ħ).toLinearMap) (toSchwartzL2 f) :=
  QuantumInformation.robertson_schrodinger_uncertainty_of_commutatorOp_eq_smul
    hf isSymmetric_xOp (isSymmetric_pOp ħ) (commutatorOp_xOp_pOp ħ f)

/-! ### 6. Non-Vacuity Check on Canonical Domain Objects -/

/-- Non-vacuity check: standard normalized Gaussian Schwartz state is normalized in
`SchwartzL2` and satisfies the joint physical assumptions `(m = 1, ω = 2, μ = 1, ħ = 1)`
and the Heisenberg bound. -/
lemma nonvacuity_defs_gaussian :
    ∃ (f : 𝓢(ℝ, ℂ)), QuantumInformation.IsNormalizedState (toSchwartzL2 f) ∧
      |(1 : ℝ)| < (2 : ℝ) ∧ (1 : ℝ) / 2 ≤
        QuantumInformation.stdDev (schwartzEnd xOp.toLinearMap) (toSchwartzL2 f) *
          QuantumInformation.stdDev (schwartzEnd (pOp 1).toLinearMap) (toSchwartzL2 f) := by
  let g : 𝓢(ℝ, ℂ) := ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) •
    SchwartzMap.gaussian (V := ℝ) (b := (1 / 2 : ℂ)) (by norm_num)
  have hg_norm : QuantumInformation.IsNormalizedState (toSchwartzL2 g) := by
    rw [QuantumInformation.isNormalizedState_iff, ← Real.sqrt_sq (norm_nonneg _)]
    have hsq : ‖toSchwartzL2 g‖ ^ 2 = 1 := by
      rw [norm_sq_toSchwartzL2]
      have hpt : ∀ x : ℝ, ‖g x‖ ^ 2 = (Real.pi ^ (-(1 / 2 : ℝ))) * Real.exp (-(x ^ 2)) := by
        intro x
        have hgx : g x = ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
            Complex.exp (-(1 / 2 : ℂ) * ((x ^ 2 : ℝ) : ℂ)) := by
          simp only [g, smul_apply, SchwartzMap.gaussian_apply, smul_eq_mul]
          congr 2
          rw [Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs]
        rw [hgx, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.rpow_pos_of_pos Real.pi_pos _), Complex.norm_exp, mul_pow]
        have hre : (-(1 / 2 : ℂ) * ((x ^ 2 : ℝ) : ℂ)).re = -(x ^ 2 / 2) := by
          rw [show (-(1 / 2 : ℂ) * ((x ^ 2 : ℝ) : ℂ)) = ((-(x ^ 2 / 2) : ℝ) : ℂ) by
            push_cast; ring, Complex.ofReal_re]
        rw [hre, sq (Real.exp _), ← Real.exp_add]
        have hp : (Real.pi ^ (-(1 / 4 : ℝ))) ^ 2 = Real.pi ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul Real.pi_pos.le]; norm_num
        rw [hp, show -(x ^ 2 / 2) + -(x ^ 2 / 2) = -(x ^ 2) by ring]
      simp_rw [hpt, integral_const_mul, show (fun x : ℝ ↦ Real.exp (-(x ^ 2))) =
          fun x : ℝ ↦ Real.exp (-1 * x ^ 2) by ext x; congr 1; ring, integral_gaussian]
      rw [div_one, Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]
      norm_num
    rw [hsq, Real.sqrt_one]
  have hbd := heisenberg_xOp_pOp (ħ := 1) hg_norm
  rw [show |(1 : ℝ)| / 2 = 1 / 2 by norm_num] at hbd
  exact ⟨g, hg_norm, by norm_num, hbd⟩

end Papers.arxiv_2402_07842
