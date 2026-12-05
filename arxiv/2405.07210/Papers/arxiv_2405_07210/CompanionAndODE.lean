module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. G. Kurbatov, I. V. Kurbatova, "A
   complete pair of solvents of a quadratic matrix pencil", arXiv:2405.07210 (v1),
   https://arxiv.org/abs/2405.07210. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HolomorphicMatrix.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2405_07210.Basic
public import TauCeti.Analysis.Contour.Cycle.Basic
public import TauCeti.Analysis.Contour.Cycle.Circle

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.ODE.Inhomogeneous

/-!
# Holomorphic Functional Calculus, Propagators, and Second-Order ODEs for Quadratic Pencils

This module develops the analytic functional calculus, fundamental propagators $U(t)$ and $U'(t)$,
companion-matrix exponential representation, initial-value problem solution formula, and
complete-pair splitting theorems for quadratic matrix pencils
$L(\lambda) = \lambda^2 \mathbf{1} + \lambda B + C$ over $\mathbb{C}$ from Kurbatov and
Kurbatova (`arXiv:2405.07210v1`):

1. **Contour integrals and holomorphic functional calculus**: definitions and unfolding laws for
   `psiCycle`, `chiCycle`, `psi`, `chi`, `propagatorU`, and `propagatorU'`, the four-block
   decomposition `holoCalc_companionMatrix_blocks` of $f(\mathcal{C}_1)$, and contour-independence
   identities `psi_eq_psiCycle` and `chi_eq_chiCycle`.
2. **Asymptotics at infinity and initial values**: cocompact resolvent limits
   `tendsto_pencilResolvent_cocompact`, `tendsto_smul_pencilResolvent_cocompact`,
   `tendsto_sq_smul_pencilResolvent_cocompact`, and propagator initial values
   `propagatorU_zero` ($U(0) = \mathbf{0}$) and `propagatorU'_zero` ($U'(0) = \mathbf{1}$).
3. **Companion matrix exponential and second-order initial value problem**: block formula
   `exp_smul_companionMatrix_eq` for $\exp(t \mathcal{C}_1)$, equivalence
   `secondOrder_ode_iff_companion_ode` between $x''(t) + B x'(t) + C x(t) = f(t)$ and the
   first-order companion system, and global unique existence with variation-of-constants
   representation `existsUnique_secondOrder_ode_solution`.
4. **Complete-pair functional calculus and Perov's formulas**: reduction of $\psi(f)$, $\chi(f)$,
   $U(t)$, and $U'(t)$ to the difference of matrix functions at $X$ and $Z$ in
   `psi_eq_of_isCompletePair`, `chi_eq_of_isCompletePair`, `propagatorU_eq_of_isCompletePair`, and
   `propagatorU'_eq_of_isCompletePair`, together with a concrete hyperbolic witness.

## Main declarations

* `Papers.arxiv_2405_07210.psiCycle`, `Papers.arxiv_2405_07210.chiCycle`,
  `Papers.arxiv_2405_07210.psi`, `Papers.arxiv_2405_07210.chi`,
  `Papers.arxiv_2405_07210.propagatorU`, `Papers.arxiv_2405_07210.propagatorU'`.
* `Papers.arxiv_2405_07210.holoCalc_companionMatrix_blocks`,
  `Papers.arxiv_2405_07210.psi_eq_psiCycle`, `Papers.arxiv_2405_07210.chi_eq_chiCycle`.
* `Papers.arxiv_2405_07210.tendsto_pencilResolvent_cocompact`,
  `Papers.arxiv_2405_07210.tendsto_smul_pencilResolvent_cocompact`,
  `Papers.arxiv_2405_07210.tendsto_sq_smul_pencilResolvent_cocompact`,
  `Papers.arxiv_2405_07210.propagatorU_zero`,
  `Papers.arxiv_2405_07210.propagatorU'_zero`.
* `Papers.arxiv_2405_07210.exp_smul_companionMatrix_eq`,
  `Papers.arxiv_2405_07210.secondOrder_ode_iff_companion_ode`,
  `Papers.arxiv_2405_07210.existsUnique_secondOrder_ode_solution`.
* `Papers.arxiv_2405_07210.psi_eq_of_isCompletePair`,
  `Papers.arxiv_2405_07210.chi_eq_of_isCompletePair`,
  `Papers.arxiv_2405_07210.propagatorU_eq_of_isCompletePair`,
  `Papers.arxiv_2405_07210.propagatorU'_eq_of_isCompletePair`.

## Source correspondence

Formalizes Section 1 (equations for $\psi(f)$, $\chi(f)$, $U(t)$, $U'(t)$, initial values,
initial-value problem representation, and complete-pair formulas) and the companion-system remark of
Section 2 of V. G. Kurbatov and I. V. Kurbatova, *A complete pair of solvents of a quadratic matrix
pencil*, `arXiv:2405.07210v1`, under standard Lean axioms.

## Formalization Notes

None in this module.
-/

@[expose] public section

open Complex Filter Metric Set Topology TauCeti.Contour PaperLib
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2405_07210

section HolomorphicPencilCalculus

variable {n : ℕ}

/-- Contour integral $\psi_\Gamma(f) = \frac{1}{2\pi i} \int_\Gamma f(\lambda)
(\lambda^2 \mathbf{1} + \lambda B + C)^{-1} \, d\lambda$ for a quadratic matrix pencil. -/
noncomputable def psiCycle (Γ : TauCeti.Contour.Cycle) (f : ℂ → ℂ)
    (B C : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
    TauCeti.Contour.Cycle.integral (fun lam ↦ f lam • pencilResolvent B C lam) Γ

/-- Unfolding lemma for `psiCycle`. -/
theorem psiCycle_def (Γ : TauCeti.Contour.Cycle) (f : ℂ → ℂ)
    (B C : Matrix (Fin n) (Fin n) ℂ) :
    psiCycle Γ f B C = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      TauCeti.Contour.Cycle.integral (fun lam ↦ f lam • pencilResolvent B C lam) Γ :=
  rfl

/-- Contour integral $\chi_\Gamma(f) = \frac{1}{2\pi i} \int_\Gamma \lambda f(\lambda)
(\lambda^2 \mathbf{1} + \lambda B + C)^{-1} \, d\lambda$ for a quadratic matrix pencil. -/
noncomputable def chiCycle (Γ : TauCeti.Contour.Cycle) (f : ℂ → ℂ)
    (B C : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
    TauCeti.Contour.Cycle.integral (fun lam ↦ (lam * f lam) • pencilResolvent B C lam) Γ

/-- Unfolding lemma for `chiCycle`. -/
theorem chiCycle_def (Γ : TauCeti.Contour.Cycle) (f : ℂ → ℂ)
    (B C : Matrix (Fin n) (Fin n) ℂ) :
    chiCycle Γ f B C = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      TauCeti.Contour.Cycle.integral (fun lam ↦ (lam * f lam) • pencilResolvent B C lam) Γ :=
  rfl

/-- Holomorphic functional calculus $\psi(f)$ of a quadratic matrix pencil on an open neighborhood
$U \supseteq \sigma(B, C)$, defined via the upper-right $n \times n$ block of $f(\mathcal{C}_1)$. -/
noncomputable def psi (U : Set ℂ) (f : ℂ → ℂ) (B C : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (Matrix.holoCalc U f (companionMatrix B C)).toBlocks₁₂

/-- Unfolding lemma for `psi`. -/
theorem psi_def (U : Set ℂ) (f : ℂ → ℂ) (B C : Matrix (Fin n) (Fin n) ℂ) :
    psi U f B C = (Matrix.holoCalc U f (companionMatrix B C)).toBlocks₁₂ :=
  rfl

/-- Holomorphic functional calculus $\chi(f)$ of a quadratic matrix pencil on an open neighborhood
$U \supseteq \sigma(B, C)$, defined via the upper-right $n \times n$ block of
$(\mathrm{id} \cdot f)(\mathcal{C}_1)$. -/
noncomputable def chi (U : Set ℂ) (f : ℂ → ℂ) (B C : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (Matrix.holoCalc U (fun z ↦ z * f z) (companionMatrix B C)).toBlocks₁₂

/-- Unfolding lemma for `chi`. -/
theorem chi_def (U : Set ℂ) (f : ℂ → ℂ) (B C : Matrix (Fin n) (Fin n) ℂ) :
    chi U f B C =
      (Matrix.holoCalc U (fun z ↦ z * f z) (companionMatrix B C)).toBlocks₁₂ :=
  rfl

/-- The fundamental propagator $U(t) = \psi(\exp_t)$ of the quadratic pencil, where
$\exp_t(\lambda) = e^{\lambda t}$. -/
noncomputable def propagatorU (B C : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  psi Set.univ (fun lam ↦ Complex.exp (lam * (t : ℂ))) B C

/-- Unfolding lemma for `propagatorU`. -/
theorem propagatorU_def (B C : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    propagatorU B C t = psi Set.univ (fun lam ↦ Complex.exp (lam * (t : ℂ))) B C :=
  rfl

/-- The derivative propagator $U'(t) = \chi(\exp_t)$ of the quadratic pencil, where
$\exp_t(\lambda) = e^{\lambda t}$. -/
noncomputable def propagatorU' (B C : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  chi Set.univ (fun lam ↦ Complex.exp (lam * (t : ℂ))) B C

/-- Unfolding lemma for `propagatorU'`. -/
theorem propagatorU'_def (B C : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    propagatorU' B C t = chi Set.univ (fun lam ↦ Complex.exp (lam * (t : ℂ))) B C :=
  rfl

private noncomputable def toEuclideanCLMSymmCLM (m : Type*) [Fintype m] [DecidableEq m] :
    (EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ m) →L[ℂ] Matrix m m ℂ :=
  let f : (EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ m) →ₗ[ℂ] Matrix m m ℂ :=
    (Matrix.toEuclideanCLM (n := m) (𝕜 := ℂ)).symm.toAlgEquiv.toLinearEquiv.toLinearMap
  ⟨f, LinearMap.continuous_of_finiteDimensional f⟩

@[simp]
private lemma toEuclideanCLMSymmCLM_apply (m : Type*) [Fintype m] [DecidableEq m]
    (T : EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ m) :
    toEuclideanCLMSymmCLM m T = (Matrix.toEuclideanCLM (n := m) (𝕜 := ℂ)).symm T :=
  rfl

private noncomputable def toBlocks₁₁CLM (n : ℕ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ →L[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  let f : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := Matrix.toBlocks₁₁
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  ⟨f, LinearMap.continuous_of_finiteDimensional f⟩

@[simp]
private lemma toBlocks₁₁CLM_apply (n : ℕ) (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :
    toBlocks₁₁CLM n M = M.toBlocks₁₁ :=
  rfl

private noncomputable def toBlocks₁₂CLM (n : ℕ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ →L[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  let f : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := Matrix.toBlocks₁₂
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  ⟨f, LinearMap.continuous_of_finiteDimensional f⟩

@[simp]
private lemma toBlocks₁₂CLM_apply (n : ℕ) (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :
    toBlocks₁₂CLM n M = M.toBlocks₁₂ :=
  rfl

private noncomputable def toBlocks₂₁CLM (n : ℕ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ →L[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  let f : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := Matrix.toBlocks₂₁
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  ⟨f, LinearMap.continuous_of_finiteDimensional f⟩

@[simp]
private lemma toBlocks₂₁CLM_apply (n : ℕ) (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :
    toBlocks₂₁CLM n M = M.toBlocks₂₁ :=
  rfl

private noncomputable def toBlocks₂₂CLM (n : ℕ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ →L[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  let f : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := Matrix.toBlocks₂₂
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  ⟨f, LinearMap.continuous_of_finiteDimensional f⟩

@[simp]
private lemma toBlocks₂₂CLM_apply (n : ℕ) (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :
    toBlocks₂₂CLM n M = M.toBlocks₂₂ :=
  rfl

private noncomputable def mulRightCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ →L[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  let f : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun M ↦ M * A
      map_add' := fun M₁ M₂ ↦ Matrix.add_mul M₁ M₂ A
      map_smul' := fun c M ↦ Matrix.smul_mul c M A }
  ⟨f, LinearMap.continuous_of_finiteDimensional f⟩

@[simp]
private lemma mulRightCLM_apply {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℂ) :
    mulRightCLM A M = M * A :=
  rfl

private noncomputable def negMatrixCLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →L[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  let f : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := Neg.neg
      map_add' := neg_add
      map_smul' := fun c M ↦ (smul_neg c M).symm }
  ⟨f, LinearMap.continuous_of_finiteDimensional f⟩

@[simp]
private lemma negMatrixCLM_apply (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) :
    negMatrixCLM n M = -M :=
  rfl

private lemma spectrum_toEuclideanCLM_eq {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℂ) :
    spectrum ℂ (Matrix.toEuclideanCLM (n := m) (𝕜 := ℂ) M) = spectrum ℂ M :=
  AlgEquiv.spectrum_eq (Matrix.toEuclideanCLM (n := m) (𝕜 := ℂ)).toAlgEquiv M

/-- The spectrum of the Euclidean operator induced by the companion matrix equals
$\sigma(B, C)$. -/
theorem spectrum_toEuclideanCLM_companionMatrix (B C : Matrix (Fin n) (Fin n) ℂ) :
    spectrum ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) (companionMatrix B C)) = pencilSpectrum B C :=
  (spectrum_toEuclideanCLM_eq (companionMatrix B C)).trans (spectrum_companionMatrix B C)

private lemma symm_toEuclideanCLM_resolvent {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℂ) {s : ℂ}
    (hs : s ∈ ((Matrix.toEuclideanCLM (n := m) (𝕜 := ℂ) M).toLinearMap.toPMap ⊤).resolventSet) :
    (Matrix.toEuclideanCLM (n := m) (𝕜 := ℂ)).symm
      (((Matrix.toEuclideanCLM (n := m) (𝕜 := ℂ) M).toLinearMap.toPMap ⊤).resolvent s) =
      (s • (1 : Matrix m m ℂ) - M)⁻¹ := by
  let e := Matrix.toEuclideanCLM (n := m) (𝕜 := ℂ)
  let T := e M
  have hsR : s ∈ _root_.resolventSet ℂ T := (T.mem_resolventSet_toPMap_top_iff s).mp hs
  have huT : IsUnit (s • (1 : EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ m) - T) := by
    simpa [Algebra.algebraMap_eq_smul_one] using _root_.spectrum.mem_resolventSet_iff.mp hsR
  have huM : IsUnit (s • (1 : Matrix m m ℂ) - M) := by
    have h1 := huT.map e.symm.toRingEquiv.toMonoidHom
    have h2 : e.symm.toRingEquiv.toMonoidHom (s • 1 - T) =
        e.symm (e (s • (1 : Matrix m m ℂ) - M)) := by
      change e.symm (s • 1 - e M) = _
      rw [← map_one e, ← map_smul e, ← map_sub e]
    rw [h2, StarAlgEquiv.symm_apply_apply] at h1
    exact h1
  have hudet : IsUnit (s • (1 : Matrix m m ℂ) - M).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp huM
  rw [T.resolvent_toPMap_top hsR, _root_.resolvent, Algebra.algebraMap_eq_smul_one]
  apply EquivLike.injective e
  rw [StarAlgEquiv.apply_symm_apply]
  have hmul : (s • (1 : EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ m) - T) *
      e ((s • (1 : Matrix m m ℂ) - M)⁻¹) = 1 := by
    have hsub : s • (1 : EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ m) - T =
        e (s • (1 : Matrix m m ℂ) - M) := by
      rw [map_sub, map_smul, map_one]
    rw [hsub, ← map_mul, Matrix.mul_nonsing_inv _ hudet, map_one]
  calc
    Ring.inverse (s • (1 : EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ m) - T)
        = Ring.inverse (s • (1 : EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ m) - T) * 1 :=
          (mul_one _).symm
    _ = Ring.inverse (s • (1 : EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ m) - T) *
          ((s • (1 : EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ m) - T) *
            e ((s • (1 : Matrix m m ℂ) - M)⁻¹)) := by rw [hmul]
    _ = (Ring.inverse (s • (1 : EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ m) - T) *
          (s • (1 : EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ m) - T)) *
          e ((s • (1 : Matrix m m ℂ) - M)⁻¹) := (mul_assoc _ _ _).symm
    _ = e ((s • (1 : Matrix m m ℂ) - M)⁻¹) := by
          rw [Ring.inverse_mul_cancel _ huT, one_mul]

private lemma continuousOn_smul_matrix_resolvent {m : Type*} [Fintype m] [DecidableEq m]
    {U : Set ℂ} {φ : ℂ → ℂ} (M : Matrix m m ℂ) {Γ : TauCeti.Contour.Cycle}
    (hφ : DifferentiableOn ℂ φ U)
    (hΓ : ((Matrix.toEuclideanCLM (n := m) (𝕜 := ℂ) M).toLinearMap.toPMap ⊤).IsSpectralCycle
      (spectrum ℂ (Matrix.toEuclideanCLM (n := m) (𝕜 := ℂ) M)) Γ)
    (hΓU : Γ.IsIn U) :
    ContinuousOn (fun s ↦ φ s • (s • (1 : Matrix m m ℂ) - M)⁻¹) Γ.trace := by
  let T := Matrix.toEuclideanCLM (n := m) (𝕜 := ℂ) M
  have hres_cont : ContinuousOn (fun s ↦ (s • (1 : Matrix m m ℂ) - M)⁻¹) Γ.trace := by
    refine ((toEuclideanCLMSymmCLM m).continuous.comp_continuousOn
      ((T.toLinearMap.toPMap ⊤).analyticOnNhd_resolvent.continuousOn.mono
        (Cycle.isIn_iff.mp hΓ.isIn_resolventSet))).congr fun s hs ↦ ?_
    exact (symm_toEuclideanCLM_resolvent M (Cycle.isIn_iff.mp hΓ.isIn_resolventSet hs)).symm
  exact (hφ.continuousOn.mono (Cycle.isIn_iff.mp hΓU)).smul hres_cont

private lemma matrix_holoCalc_eq_cycleIntegral {m : Type*} [Fintype m] [DecidableEq m]
    {U : Set ℂ} {φ : ℂ → ℂ} (M : Matrix m m ℂ) {Γ : TauCeti.Contour.Cycle}
    (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U)
    (hΓ : ((Matrix.toEuclideanCLM (n := m) (𝕜 := ℂ) M).toLinearMap.toPMap ⊤).IsSpectralCycle
      (spectrum ℂ (Matrix.toEuclideanCLM (n := m) (𝕜 := ℂ) M)) Γ)
    (hΓU : Γ.IsIn U) (hnull : Γ.IsNullHomologous U) :
    Matrix.holoCalc U φ M =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        TauCeti.Contour.Cycle.integral (fun s ↦ φ s • (s • (1 : Matrix m m ℂ) - M)⁻¹) Γ := by
  let T := Matrix.toEuclideanCLM (n := m) (𝕜 := ℂ) M
  have hcalc := ContinuousLinearMap.holoCalc_eq_rieszIntegral hU hφ hΓ hΓU hnull
  rw [Matrix.holoCalc_def, hcalc, LinearPMap.rieszIntegral_def,
    ← toEuclideanCLMSymmCLM_apply m, map_smul]
  congr 1
  have hcont : ContinuousOn (fun s ↦ φ s • (T.toLinearMap.toPMap ⊤).resolvent s) Γ.trace :=
    (hφ.continuousOn.mono (Cycle.isIn_iff.mp hΓU)).smul
      ((T.toLinearMap.toPMap ⊤).analyticOnNhd_resolvent.continuousOn.mono
        (Cycle.isIn_iff.mp hΓ.isIn_resolventSet))
  have hcomm := Cycle.integral_comp_comm
    (f := fun s ↦ φ s • (T.toLinearMap.toPMap ⊤).resolvent s)
    (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcont hγ) (toEuclideanCLMSymmCLM m)
  rw [← hcomm]
  refine Cycle.integral_congr fun s hs ↦ ?_
  rw [toEuclideanCLMSymmCLM_apply, map_smul,
    symm_toEuclideanCLM_resolvent M (Cycle.isIn_iff.mp hΓ.isIn_resolventSet hs)]

private lemma notMem_pencilSpectrum_of_mem_trace {B C : Matrix (Fin n) (Fin n) ℂ}
    {Γ : TauCeti.Contour.Cycle}
    (hΓ : ((Matrix.toEuclideanCLM (𝕜 := ℂ)
        (companionMatrix B C)).toLinearMap.toPMap ⊤).IsSpectralCycle
      (spectrum ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) (companionMatrix B C))) Γ)
    {s : ℂ} (hs : s ∈ Γ.trace) :
    s ∉ pencilSpectrum B C := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℂ) (companionMatrix B C)
  have hsR : s ∈ _root_.resolventSet ℂ T :=
    (T.mem_resolventSet_toPMap_top_iff s).mp (Cycle.isIn_iff.mp hΓ.isIn_resolventSet hs)
  rw [← spectrum_toEuclideanCLM_companionMatrix B C]
  exact _root_.spectrum.notMem_iff.mpr hsR

private lemma continuousOn_smul_pencilResolvent {U : Set ℂ} {φ : ℂ → ℂ}
    {B C : Matrix (Fin n) (Fin n) ℂ} {Γ : TauCeti.Contour.Cycle}
    (hφ : DifferentiableOn ℂ φ U)
    (hΓ : ((Matrix.toEuclideanCLM (𝕜 := ℂ)
        (companionMatrix B C)).toLinearMap.toPMap ⊤).IsSpectralCycle
      (spectrum ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) (companionMatrix B C))) Γ)
    (hΓU : Γ.IsIn U) :
    ContinuousOn (fun s ↦ φ s • pencilResolvent B C s) Γ.trace := by
  have hcomp : ContinuousOn
      (fun s ↦ toBlocks₁₂CLM n (φ s • (s • 1 - companionMatrix B C)⁻¹)) Γ.trace :=
    (toBlocks₁₂CLM n).continuous.comp_continuousOn
      (continuousOn_smul_matrix_resolvent (companionMatrix B C) hφ hΓ hΓU)
  refine hcomp.congr fun s hs ↦ ?_
  have hs_not : s ∉ pencilSpectrum B C := notMem_pencilSpectrum_of_mem_trace hΓ hs
  dsimp only
  rw [map_smul, toBlocks₁₂CLM_apply]
  exact congrArg (φ s • ·) (pencilResolvent_eq_corner_resolvent_companionMatrix hs_not)

private lemma holoCalc_companionMatrix_blocks_cycle {U : Set ℂ} {f : ℂ → ℂ}
    {B C : Matrix (Fin n) (Fin n) ℂ} {Γ : TauCeti.Contour.Cycle}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hΓ : ((Matrix.toEuclideanCLM (𝕜 := ℂ)
        (companionMatrix B C)).toLinearMap.toPMap ⊤).IsSpectralCycle
      (spectrum ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) (companionMatrix B C))) Γ)
    (hΓU : Γ.IsIn U) (hnull : Γ.IsNullHomologous U) :
    (Matrix.holoCalc U f (companionMatrix B C)).toBlocks₁₁ =
        chiCycle Γ f B C + psiCycle Γ f B C * B ∧
      (Matrix.holoCalc U f (companionMatrix B C)).toBlocks₁₂ = psiCycle Γ f B C ∧
      (Matrix.holoCalc U f (companionMatrix B C)).toBlocks₂₁ = -(psiCycle Γ f B C * C) ∧
      (Matrix.holoCalc U f (companionMatrix B C)).toBlocks₂₂ = chiCycle Γ f B C := by
  have hholo := matrix_holoCalc_eq_cycleIntegral (companionMatrix B C) hU hf hΓ hΓU hnull
  have hcont_full :
      ContinuousOn (fun s ↦ f s • (s • 1 - companionMatrix B C)⁻¹) Γ.trace :=
    continuousOn_smul_matrix_resolvent (companionMatrix B C) hf hΓ hΓU
  have hcont_psi : ContinuousOn (fun s ↦ f s • pencilResolvent B C s) Γ.trace :=
    continuousOn_smul_pencilResolvent hf hΓ hΓU
  have hcont_chi : ContinuousOn (fun s ↦ (s * f s) • pencilResolvent B C s) Γ.trace :=
    continuousOn_smul_pencilResolvent (differentiableOn_id.fun_mul hf) hΓ hΓU
  have h12 : (Matrix.holoCalc U f (companionMatrix B C)).toBlocks₁₂ = psiCycle Γ f B C := by
    have hcomm := Cycle.integral_comp_comm
      (f := fun s ↦ f s • (s • 1 - companionMatrix B C)⁻¹)
      (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcont_full hγ) (toBlocks₁₂CLM n)
    rw [hholo, ← toBlocks₁₂CLM_apply n, map_smul, ← hcomm, psiCycle_def]
    congr 1
    refine Cycle.integral_congr fun s hs ↦ ?_
    have hs_not := notMem_pencilSpectrum_of_mem_trace hΓ hs
    rw [map_smul, toBlocks₁₂CLM_apply]
    exact congrArg (f s • ·) (pencilResolvent_eq_corner_resolvent_companionMatrix hs_not).symm
  have h22 : (Matrix.holoCalc U f (companionMatrix B C)).toBlocks₂₂ = chiCycle Γ f B C := by
    have hcomm := Cycle.integral_comp_comm
      (f := fun s ↦ f s • (s • 1 - companionMatrix B C)⁻¹)
      (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcont_full hγ) (toBlocks₂₂CLM n)
    rw [hholo, ← toBlocks₂₂CLM_apply n, map_smul, ← hcomm, chiCycle_def]
    congr 1
    refine Cycle.integral_congr fun s hs ↦ ?_
    have hs_not := notMem_pencilSpectrum_of_mem_trace hΓ hs
    rw [map_smul, toBlocks₂₂CLM_apply,
      (resolvent_companionMatrix_eq hs_not).2, Matrix.toBlocks_fromBlocks₂₂, smul_smul,
      mul_comm]
  have h21 :
      (Matrix.holoCalc U f (companionMatrix B C)).toBlocks₂₁ = -(psiCycle Γ f B C * C) := by
    have hcomm := Cycle.integral_comp_comm
      (f := fun s ↦ f s • (s • 1 - companionMatrix B C)⁻¹)
      (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcont_full hγ) (toBlocks₂₁CLM n)
    rw [hholo, ← toBlocks₂₁CLM_apply n, map_smul, ← hcomm]
    have hint_eq :
        Cycle.integral (fun s ↦ toBlocks₂₁CLM n (f s • (s • 1 - companionMatrix B C)⁻¹)) Γ =
          -((Cycle.integral (fun s ↦ f s • pencilResolvent B C s) Γ) * C) := by
      have hcomp :
          Cycle.integral (fun s ↦ -((f s • pencilResolvent B C s) * C)) Γ =
            -((Cycle.integral (fun s ↦ f s • pencilResolvent B C s) Γ) * C) := by
        have hcont_mul : ContinuousOn (fun s ↦ (f s • pencilResolvent B C s) * C) Γ.trace :=
          (mulRightCLM C).continuous.comp_continuousOn hcont_psi
        have h1 := Cycle.integral_comp_comm
          (f := fun s ↦ (f s • pencilResolvent B C s) * C)
          (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcont_mul hγ) (negMatrixCLM n)
        have h2 := Cycle.integral_comp_comm
          (f := fun s ↦ f s • pencilResolvent B C s)
          (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcont_psi hγ) (mulRightCLM C)
        simp only [negMatrixCLM_apply] at h1
        simp only [mulRightCLM_apply] at h2
        exact h1.trans (congrArg Neg.neg h2)
      rw [← hcomp]
      refine Cycle.integral_congr fun s hs ↦ ?_
      have hs_not := notMem_pencilSpectrum_of_mem_trace hΓ hs
      rw [map_smul, toBlocks₂₁CLM_apply,
        (resolvent_companionMatrix_eq hs_not).2, Matrix.toBlocks_fromBlocks₂₁, smul_neg,
        Matrix.smul_mul]
    rw [hint_eq, smul_neg, ← smul_mul_assoc, psiCycle_def]
  have h11 :
      (Matrix.holoCalc U f (companionMatrix B C)).toBlocks₁₁ =
        chiCycle Γ f B C + psiCycle Γ f B C * B := by
    have hcomm := Cycle.integral_comp_comm
      (f := fun s ↦ f s • (s • 1 - companionMatrix B C)⁻¹)
      (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcont_full hγ) (toBlocks₁₁CLM n)
    rw [hholo, ← toBlocks₁₁CLM_apply n, map_smul, ← hcomm]
    have hcont_mulB : ContinuousOn (fun s ↦ (f s • pencilResolvent B C s) * B) Γ.trace :=
      (mulRightCLM B).continuous.comp_continuousOn hcont_psi
    have hint_eq :
        Cycle.integral (fun s ↦ toBlocks₁₁CLM n (f s • (s • 1 - companionMatrix B C)⁻¹)) Γ =
          Cycle.integral (fun s ↦ (s * f s) • pencilResolvent B C s) Γ +
            (Cycle.integral (fun s ↦ f s • pencilResolvent B C s) Γ) * B := by
      have hcommB := Cycle.integral_comp_comm
        (f := fun s ↦ f s • pencilResolvent B C s)
        (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcont_psi hγ) (mulRightCLM B)
      simp only [mulRightCLM_apply] at hcommB
      rw [← hcommB, ← Cycle.integral_add hcont_chi hcont_mulB]
      refine Cycle.integral_congr fun s hs ↦ ?_
      have hs_not := notMem_pencilSpectrum_of_mem_trace hΓ hs
      rw [map_smul, toBlocks₁₁CLM_apply,
        (resolvent_companionMatrix_eq hs_not).2, Matrix.toBlocks_fromBlocks₁₁, Matrix.mul_add,
        smul_add, mul_smul_comm, Matrix.mul_one, smul_smul, mul_comm (f s) s, Matrix.smul_mul]
    rw [hint_eq, smul_add, ← smul_mul_assoc, chiCycle_def, psiCycle_def]
  exact ⟨h11, h12, h21, h22⟩

/-- Contour-integral representation $\psi(f) = \psi_\Gamma(f)$ for any spectral cycle $\Gamma$ of
the companion matrix inside $U$ that is null-homologous in $U$. -/
theorem psi_eq_psiCycle {U : Set ℂ} {f : ℂ → ℂ} {B C : Matrix (Fin n) (Fin n) ℂ}
    {Γ : TauCeti.Contour.Cycle} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hΓ : ((Matrix.toEuclideanCLM (𝕜 := ℂ)
        (companionMatrix B C)).toLinearMap.toPMap ⊤).IsSpectralCycle
      (spectrum ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) (companionMatrix B C))) Γ)
    (hΓU : Γ.IsIn U) (hnull : Γ.IsNullHomologous U) :
    psi U f B C = psiCycle Γ f B C := by
  rw [psi_def]
  exact (holoCalc_companionMatrix_blocks_cycle hU hf hΓ hΓU hnull).2.1

/-- Contour-integral representation $\chi(f) = \chi_\Gamma(f)$ for any spectral cycle $\Gamma$ of
the companion matrix inside $U$ that is null-homologous in $U$. -/
theorem chi_eq_chiCycle {U : Set ℂ} {f : ℂ → ℂ} {B C : Matrix (Fin n) (Fin n) ℂ}
    {Γ : TauCeti.Contour.Cycle} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hΓ : ((Matrix.toEuclideanCLM (𝕜 := ℂ)
        (companionMatrix B C)).toLinearMap.toPMap ⊤).IsSpectralCycle
      (spectrum ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) (companionMatrix B C))) Γ)
    (hΓU : Γ.IsIn U) (hnull : Γ.IsNullHomologous U) :
    chi U f B C = chiCycle Γ f B C := by
  have hzf : DifferentiableOn ℂ (fun z ↦ z * f z) U := differentiableOn_id.fun_mul hf
  rw [chi_def, ← psi_def U (fun z ↦ z * f z) B C,
    psi_eq_psiCycle hU hzf hΓ hΓU hnull, psiCycle_def, chiCycle_def]

/-- Four-block decomposition of the holomorphic functional calculus $f(\mathcal{C}_1)$ of the
companion matrix:
$$f(\mathcal{C}_1) = \begin{pmatrix} \chi(f) + \psi(f) B & \psi(f) \\
-\psi(f) C & \chi(f) \end{pmatrix}.$$ -/
theorem holoCalc_companionMatrix_blocks {U : Set ℂ} {f : ℂ → ℂ}
    {B C : Matrix (Fin n) (Fin n) ℂ} (hU : IsOpen U) (hsub : pencilSpectrum B C ⊆ U)
    (hf : DifferentiableOn ℂ f U) :
    (Matrix.holoCalc U f (companionMatrix B C)).toBlocks₁₁ =
        chi U f B C + psi U f B C * B ∧
      (Matrix.holoCalc U f (companionMatrix B C)).toBlocks₁₂ = psi U f B C ∧
      (Matrix.holoCalc U f (companionMatrix B C)).toBlocks₂₁ = -(psi U f B C * C) ∧
      (Matrix.holoCalc U f (companionMatrix B C)).toBlocks₂₂ = chi U f B C := by
  have hTU : spectrum ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) (companionMatrix B C)) ⊆ U := by
    rwa [spectrum_toEuclideanCLM_companionMatrix]
  obtain ⟨Γ, hΓ, hΓU, hnull⟩ := ContinuousLinearMap.exists_isSpectralCycle_spectrum hU hTU
  obtain ⟨h11, h12, h21, h22⟩ :=
    holoCalc_companionMatrix_blocks_cycle hU hf hΓ hΓU hnull
  have hp := psi_eq_psiCycle hU hf hΓ hΓU hnull
  have hc := chi_eq_chiCycle hU hf hΓ hΓU hnull
  rw [← hp, ← hc] at h11
  rw [← hp] at h12 h21
  rw [← hc] at h22
  exact ⟨h11, h12, h21, h22⟩

/-- Circle-contour representation of $\psi(f)$ and $\chi(f)$ for a large circle around the
origin. -/
theorem psi_and_chi_eq_circleCycle {f : ℂ → ℂ} {B C : Matrix (Fin n) (Fin n) ℂ}
    (hf : DifferentiableOn ℂ f Set.univ) {R : ℝ} (hR : ‖companionMatrix B C‖ < R) :
    psi Set.univ f B C = psiCycle (circleCycle 0 R) f B C ∧
      chi Set.univ f B C = chiCycle (circleCycle 0 R) f B C := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℂ) (companionMatrix B C)
  have hnorm : ∀ z ∈ spectrum ℂ T, ‖z‖ ≤ ‖T‖ := fun z hz ↦
    (_root_.spectrum.norm_le_norm_mul_of_mem hz).trans
      (mul_le_of_le_one_right (norm_nonneg T) ContinuousLinearMap.norm_id_le)
  have hR' : ‖T‖ < R := by simpa [T, Matrix.l2_opNorm_toEuclideanCLM] using hR
  have hR0 : 0 < R := (norm_nonneg T).trans_lt hR'
  have hΓ : (T.toLinearMap.toPMap ⊤).IsSpectralCycle (spectrum ℂ T) (circleCycle 0 R) :=
    { isIn_resolventSet := by
        rw [Cycle.isIn_iff, Cycle.trace_circleCycle, abs_of_pos hR0]
        intro z hz
        rw [T.mem_resolventSet_toPMap_top_iff, _root_.spectrum.mem_resolventSet_iff,
          ← _root_.spectrum.notMem_iff]
        intro hz_spec
        have := hnorm z hz_spec
        rw [mem_sphere, dist_zero_right] at hz
        linarith
      subset_spectrum := by rw [T.spectrum_toPMap_top]
      isCompact := _root_.spectrum.isCompact T
      isClosed_sdiff := by rw [T.spectrum_toPMap_top, Set.sdiff_self]; exact isClosed_empty
      windingNumber_eq_one := fun z hz ↦
        Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
          (by simpa [dist_zero_right] using (hnorm z hz).trans_lt hR')
      windingNumber_eq_zero := fun s hs ↦ by
        rw [T.spectrum_toPMap_top, Set.sdiff_self] at hs
        exact hs.elim }
  exact ⟨psi_eq_psiCycle isOpen_univ hf hΓ (Cycle.isIn_iff.mpr (subset_univ _))
      (Cycle.isNullHomologous_univ _),
    chi_eq_chiCycle isOpen_univ hf hΓ (Cycle.isIn_iff.mpr (subset_univ _))
      (Cycle.isNullHomologous_univ _)⟩

end HolomorphicPencilCalculus

section AsymptoticsAndInitialValues

variable {n : ℕ}

private lemma tendsto_matrix_resolvent_cocompact_general {m : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] (M : Matrix m m ℂ) :
    Tendsto (fun lam : ℂ ↦ (lam • (1 : Matrix m m ℂ) - M)⁻¹)
      (cocompact ℂ) (𝓝 (0 : Matrix m m ℂ)) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsub_tend : Tendsto (fun lam : ℂ ↦ ‖lam‖ - ‖M‖) (cocompact ℂ) atTop := by
    simpa only [sub_eq_add_neg] using
      Filter.tendsto_atTop_add_const_right (cocompact ℂ) (-‖M‖) tendsto_norm_cocompact_atTop
  have hnorm_tend : Tendsto (fun lam : ℂ ↦ (‖lam‖ - ‖M‖)⁻¹) (cocompact ℂ) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsub_tend
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hnorm_tend
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop ‖M‖] with lam hlam
  let e := Matrix.toEuclideanCLM (n := m) (𝕜 := ℂ)
  have huT : IsUnit (lam • (1 : EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ m) - e M) := by
    have hlt : ‖e M‖ * ‖(1 : EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ m)‖ < ‖lam‖ := by
      have h1 : ‖e M‖ * ‖(1 : EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ m)‖ ≤ ‖e M‖ * 1 :=
        mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)
      rw [Matrix.l2_opNorm_toEuclideanCLM, mul_one] at h1
      exact h1.trans_lt hlam
    simpa [Algebra.algebraMap_eq_smul_one] using
      _root_.spectrum.mem_resolventSet_iff.mp (_root_.spectrum.mem_resolventSet_of_norm_lt_mul hlt)
  have hu : IsUnit (lam • (1 : Matrix m m ℂ) - M) := by
    have h1 := huT.map e.symm.toRingEquiv.toMonoidHom
    have h2 : e.symm.toRingEquiv.toMonoidHom (lam • 1 - e M) =
        e.symm (e (lam • (1 : Matrix m m ℂ) - M)) := by
      change e.symm (lam • 1 - e M) = _
      rw [← map_one e, ← map_smul e, ← map_sub e]
    rw [h2, StarAlgEquiv.symm_apply_apply] at h1
    exact h1
  have hudet : IsUnit (lam • (1 : Matrix m m ℂ) - M).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hu
  set R := (lam • (1 : Matrix m m ℂ) - M)⁻¹
  have hmul : (lam • (1 : Matrix m m ℂ) - M) * R = 1 :=
    Matrix.mul_nonsing_inv _ hudet
  have hsmul : lam • R = 1 + M * R := by
    rw [sub_mul, smul_mul_assoc, one_mul, sub_eq_iff_eq_add] at hmul
    exact hmul
  have hnorm_le : ‖lam‖ * ‖R‖ ≤ 1 + ‖M‖ * ‖R‖ := by
    rw [← norm_smul, hsmul]
    exact (norm_add_le _ _).trans (add_le_add norm_one.le (norm_mul_le _ _))
  rw [inv_eq_one_div, le_div_iff₀ (sub_pos.mpr hlam)]
  linarith

private lemma eventually_notMem_pencilSpectrum_cocompact (B C : Matrix (Fin n) (Fin n) ℂ) :
    ∀ᶠ lam : ℂ in cocompact ℂ, lam ∉ pencilSpectrum B C := by
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop ‖companionMatrix B C‖]
    with lam hlam
  let e := Matrix.toEuclideanCLM (𝕜 := ℂ) (companionMatrix B C)
  have hlt : ‖e‖ *
      ‖(1 : EuclideanSpace ℂ (Fin n ⊕ Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n ⊕ Fin n))‖ <
      ‖lam‖ := by
    have h1 : ‖e‖ *
        ‖(1 : EuclideanSpace ℂ (Fin n ⊕ Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n ⊕ Fin n))‖ ≤
        ‖e‖ * 1 :=
      mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)
    rw [Matrix.l2_opNorm_toEuclideanCLM, mul_one] at h1
    exact h1.trans_lt hlam
  have hsR : lam ∈ _root_.resolventSet ℂ e :=
    _root_.spectrum.mem_resolventSet_of_norm_lt_mul hlt
  rw [← spectrum_toEuclideanCLM_companionMatrix B C]
  exact _root_.spectrum.notMem_iff.mpr hsR

/-- Resolvent decay at infinity: $\lim_{\lambda \to \infty} R_\lambda = \mathbf{0}$. -/
theorem tendsto_pencilResolvent_cocompact [NeZero n] (B C : Matrix (Fin n) (Fin n) ℂ) :
    Tendsto (fun lam : ℂ ↦ pencilResolvent B C lam) (cocompact ℂ)
      (𝓝 (0 : Matrix (Fin n) (Fin n) ℂ)) := by
  have ht := ((toBlocks₁₂CLM n).continuous.continuousAt.tendsto.comp
    (tendsto_matrix_resolvent_cocompact_general (companionMatrix B C)))
  rw [map_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_notMem_pencilSpectrum_cocompact B C] with lam hlam
  simp only [Function.comp_apply, toBlocks₁₂CLM_apply]
  exact (pencilResolvent_eq_corner_resolvent_companionMatrix hlam).symm

/-- Weighted resolvent decay at infinity:
$\lim_{\lambda \to \infty} \lambda R_\lambda = \mathbf{0}$. -/
theorem tendsto_smul_pencilResolvent_cocompact [NeZero n] (B C : Matrix (Fin n) (Fin n) ℂ) :
    Tendsto (fun lam : ℂ ↦ lam • pencilResolvent B C lam) (cocompact ℂ)
      (𝓝 (0 : Matrix (Fin n) (Fin n) ℂ)) := by
  have ht := ((toBlocks₂₂CLM n).continuous.continuousAt.tendsto.comp
    (tendsto_matrix_resolvent_cocompact_general (companionMatrix B C)))
  rw [map_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_notMem_pencilSpectrum_cocompact B C] with lam hlam
  simp only [Function.comp_apply, toBlocks₂₂CLM_apply]
  rw [(resolvent_companionMatrix_eq hlam).2, Matrix.toBlocks_fromBlocks₂₂]

/-- Quadratic resolvent limit at infinity:
$\lim_{\lambda \to \infty} \lambda^2 R_\lambda = \mathbf{1}$. -/
theorem tendsto_sq_smul_pencilResolvent_cocompact [NeZero n] (B C : Matrix (Fin n) (Fin n) ℂ) :
    Tendsto (fun lam : ℂ ↦ (lam ^ 2) • pencilResolvent B C lam) (cocompact ℂ)
      (𝓝 (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  have ht0 := tendsto_pencilResolvent_cocompact B C
  have ht1 := tendsto_smul_pencilResolvent_cocompact B C
  have hlim : Tendsto
      (fun lam : ℂ ↦ (1 : Matrix (Fin n) (Fin n) ℂ) -
        B * (lam • pencilResolvent B C lam) - C * pencilResolvent B C lam)
      (cocompact ℂ) (𝓝 (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    have hsub1 : Tendsto (fun lam : ℂ ↦ (1 : Matrix (Fin n) (Fin n) ℂ) -
        B * (lam • pencilResolvent B C lam)) (cocompact ℂ) (𝓝 1) := by
      simpa only [mul_zero, sub_zero] using
        tendsto_const_nhds.sub (tendsto_const_nhds.mul ht1)
    simpa only [mul_zero, sub_zero] using hsub1.sub (tendsto_const_nhds.mul ht0)
  refine hlim.congr' ?_
  filter_upwards [eventually_notMem_pencilSpectrum_cocompact B C] with lam hlam
  have hrho : lam ∈ pencilResolventSet B C := by
    rwa [← compl_pencilSpectrum, Set.mem_compl_iff]
  have hmul := quadPencil_mul_pencilResolvent hrho
  rw [quadPencil_def, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.smul_mul, ← Matrix.mul_smul] at hmul
  rw [← hmul]
  abel

/-- Initial value $U(0) = \mathbf{0}$ of the fundamental propagator. -/
theorem propagatorU_zero (B C : Matrix (Fin n) (Fin n) ℂ) :
    propagatorU B C 0 = 0 := by
  rw [propagatorU_def, psi_def]
  have hfn : (fun lam : ℂ ↦ Complex.exp (lam * ((0 : ℝ) : ℂ))) = fun _ ↦ (1 : ℂ) := by
    ext lam
    simp
  rw [hfn, Matrix.holoCalc_one isOpen_univ (Set.subset_univ _), ← Matrix.fromBlocks_one,
    Matrix.toBlocks_fromBlocks₁₂]

/-- Initial value $U'(0) = \mathbf{1}$ of the derivative propagator. -/
theorem propagatorU'_zero (B C : Matrix (Fin n) (Fin n) ℂ) :
    propagatorU' B C 0 = 1 := by
  rw [propagatorU'_def, chi_def]
  have hfn : (fun z : ℂ ↦ z * Complex.exp (z * ((0 : ℝ) : ℂ))) = id := by
    ext z
    simp
  rw [hfn, Matrix.holoCalc_id isOpen_univ (Set.subset_univ _), companionMatrix_toBlocks₁₂]

end AsymptoticsAndInitialValues

section CompanionExponentialAndODE

variable {n : ℕ}

private lemma exp_smul_eq_holoCalc {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℂ) (t : ℂ) :
    NormedSpace.exp (t • M) = Matrix.holoCalc Set.univ (fun z ↦ Complex.exp (z * t)) M := by
  rcases subsingleton_or_nontrivial (Matrix m m ℂ) with hsub | hnontriv
  · exact Subsingleton.elim _ _
  have : Nontrivial (Matrix m m ℂ) := hnontriv
  let R : ℝ := ‖M‖ + 1
  have hMR : spectrum ℂ M ⊆ Metric.ball (0 : ℂ) R := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right]
    have hz_op : z ∈ spectrum ℂ (Matrix.toEuclideanCLM (n := m) (𝕜 := ℂ) M) := by
      rwa [spectrum_toEuclideanCLM_eq]
    have hnontriv_op : Nontrivial (EuclideanSpace ℂ m →L[ℂ] EuclideanSpace ℂ m) :=
      (Matrix.toEuclideanCLM (n := m) (𝕜 := ℂ)).injective.nontrivial
    have hle := _root_.spectrum.norm_le_norm_mul_of_mem hz_op
    rw [Matrix.l2_opNorm_toEuclideanCLM, norm_one, mul_one] at hle
    linarith
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ Complex.exp (z * t)) Set.univ :=
    (Complex.differentiable_exp.comp (differentiable_id.mul_const t)).differentiableOn
  have hsum_fn : ∀ z ∈ Metric.ball (0 : ℂ) R,
      HasSum (fun k : ℕ ↦ ((Nat.factorial k : ℂ)⁻¹ * t ^ k) * z ^ k)
        (Complex.exp (z * t)) := by
    intro z _
    have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z * t)
    rw [← Complex.exp_eq_exp_ℂ] at hs
    refine hs.congr_fun fun k ↦ ?_
    rw [smul_eq_mul, mul_pow]
    ring
  have hholo := Matrix.holoCalc_hasSum_pow isOpen_univ (Set.subset_univ _) hMR hdiff hsum_fn
  have hexp := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (t • M)
  have heq_terms :
      (fun k : ℕ ↦ (Nat.factorial k : ℂ)⁻¹ • (t • M) ^ k) =
        (fun k : ℕ ↦ ((Nat.factorial k : ℂ)⁻¹ * t ^ k) • M ^ k) := by
    ext k
    rw [smul_pow, smul_smul]
  rw [heq_terms] at hexp
  exact hexp.unique hholo

/-- Block formula for the exponential of the companion matrix $\mathcal{C}_1$:
$$\exp(t \mathcal{C}_1) =
\begin{pmatrix} U'(t) + U(t) B & U(t) \\ -U(t) C & U'(t) \end{pmatrix}.$$ -/
theorem exp_smul_companionMatrix_eq (B C : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • companionMatrix B C) =
      Matrix.fromBlocks
        (propagatorU' B C t + propagatorU B C t * B)
        (propagatorU B C t)
        (-(propagatorU B C t * C))
        (propagatorU' B C t) := by
  rw [exp_smul_eq_holoCalc]
  have hdiff : DifferentiableOn ℂ (fun lam : ℂ ↦ Complex.exp (lam * (t : ℂ))) Set.univ :=
    (Complex.differentiable_exp.comp (differentiable_id.mul_const (t : ℂ))).differentiableOn
  obtain ⟨h11, h12, h21, h22⟩ :=
    holoCalc_companionMatrix_blocks isOpen_univ (Set.subset_univ _) hdiff
  simp only [← propagatorU_def, ← propagatorU'_def] at h11 h12 h21 h22
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks
    (Matrix.holoCalc Set.univ (fun lam : ℂ ↦ Complex.exp (lam * (t : ℂ))) (companionMatrix B C))]
  rw [h11, h12, h21, h22]

private lemma mulVec_fromBlocks_sumElim
    (A₁₁ A₁₂ A₂₁ A₂₂ : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℂ) :
    Matrix.mulVec (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) (Sum.elim u v) =
      Sum.elim (Matrix.mulVec A₁₁ u + Matrix.mulVec A₁₂ v)
        (Matrix.mulVec A₂₁ u + Matrix.mulVec A₂₂ v) := by
  ext k
  rcases k with i | i
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks]
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks]

private lemma mulVec_companionMatrix_add_sumElim (B C : Matrix (Fin n) (Fin n) ℂ)
    (u v w : Fin n → ℂ) :
    Matrix.mulVec (companionMatrix B C) (Sum.elim u v) + Sum.elim (0 : Fin n → ℂ) w =
      Sum.elim v (-Matrix.mulVec B v - Matrix.mulVec C u + w) := by
  rw [companionMatrix_def, mulVec_fromBlocks_sumElim]
  ext k
  rcases k with i | i
  · simp
  · simp only [Sum.elim_inr, Pi.add_apply, Matrix.neg_mulVec, Pi.neg_apply, Pi.sub_apply]
    ring

private noncomputable def sumElimCLE (n : ℕ) :
    ((Fin n → ℂ) × (Fin n → ℂ)) ≃L[ℝ] (Fin n ⊕ Fin n → ℂ) :=
  let f : ((Fin n → ℂ) × (Fin n → ℂ)) →ₗ[ℝ] (Fin n ⊕ Fin n → ℂ) :=
    { toFun := fun p ↦ Sum.elim p.1 p.2
      map_add' := fun _ _ ↦ funext fun k ↦ by rcases k with i | i <;> rfl
      map_smul' := fun _ _ ↦ funext fun k ↦ by rcases k with i | i <;> rfl }
  let g : (Fin n ⊕ Fin n → ℂ) →ₗ[ℝ] ((Fin n → ℂ) × (Fin n → ℂ)) :=
    { toFun := fun y ↦ (y ∘ Sum.inl, y ∘ Sum.inr)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  { toFun := f
    invFun := g
    left_inv := fun _ ↦ Prod.ext rfl rfl
    right_inv := fun _ ↦ funext fun k ↦ by rcases k with i | i <;> rfl
    map_add' := f.map_add'
    map_smul' := f.map_smul'
    continuous_toFun := LinearMap.continuous_of_finiteDimensional f
    continuous_invFun := LinearMap.continuous_of_finiteDimensional g }

/-- Pointwise derivative equivalence between the second-order system and the first-order
companion system. -/
theorem hasDerivAt_sumElim_iff_companionMatrix (B C : Matrix (Fin n) (Fin n) ℂ)
    (f : ℝ → (Fin n → ℂ)) (x x' : ℝ → (Fin n → ℂ)) (t : ℝ) :
    (HasDerivAt x (x' t) t ∧
      HasDerivAt x' (-Matrix.mulVec B (x' t) - Matrix.mulVec C (x t) + f t) t) ↔
    HasDerivAt (fun s ↦ Sum.elim (x s) (x' s))
      (Matrix.mulVec (companionMatrix B C) (Sum.elim (x t) (x' t)) +
        Sum.elim (0 : Fin n → ℂ) (f t)) t := by
  rw [mulVec_companionMatrix_add_sumElim]
  constructor
  · rintro ⟨hx, hx'⟩
    exact (sumElimCLE n).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hx.prodMk hx')
  · intro hy
    have hprod := (sumElimCLE n).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (by convert hy)
    exact ⟨hprod.fst, hprod.snd⟩

/-- Equivalence between the second-order linear differential initial-value problem
$x''(t) + B x'(t) + C x(t) = f(t)$, $x(0) = u_0$, $x'(0) = u_1$, and the first-order system
$y'(t) = \mathcal{C}_1 y(t) + \begin{pmatrix} 0 \\ f(t) \end{pmatrix}$ for
$y(t) = \begin{pmatrix} x(t) \\ x'(t) \end{pmatrix}$. -/
theorem secondOrder_ode_iff_companion_ode (B C : Matrix (Fin n) (Fin n) ℂ)
    (f : ℝ → (Fin n → ℂ)) (u₀ u₁ : Fin n → ℂ) (x x' : ℝ → (Fin n → ℂ)) :
    (x 0 = u₀ ∧ x' 0 = u₁ ∧ (∀ t : ℝ, HasDerivAt x (x' t) t) ∧
      (∀ t : ℝ, HasDerivAt x'
        (-Matrix.mulVec B (x' t) - Matrix.mulVec C (x t) + f t) t)) ↔
    (let y : ℝ → (Fin n ⊕ Fin n → ℂ) := fun t ↦ Sum.elim (x t) (x' t)
     y 0 = Sum.elim u₀ u₁ ∧
     ∀ t : ℝ, HasDerivAt y
       (Matrix.mulVec (companionMatrix B C) (y t) + Sum.elim (0 : Fin n → ℂ) (f t)) t) := by
  dsimp only
  have hinit : (x 0 = u₀ ∧ x' 0 = u₁) ↔ Sum.elim (x 0) (x' 0) = Sum.elim u₀ u₁ := by
    constructor
    · rintro ⟨h1, h2⟩
      ext k
      rcases k with i | i <;> simp [h1, h2]
    · intro h
      exact ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun i ↦ congrFun h (Sum.inr i)⟩
  have hderiv :
      ((∀ t : ℝ, HasDerivAt x (x' t) t) ∧
        (∀ t : ℝ, HasDerivAt x'
          (-Matrix.mulVec B (x' t) - Matrix.mulVec C (x t) + f t) t)) ↔
      (∀ t : ℝ, HasDerivAt (fun s ↦ Sum.elim (x s) (x' s))
        (Matrix.mulVec (companionMatrix B C) (Sum.elim (x t) (x' t)) +
          Sum.elim (0 : Fin n → ℂ) (f t)) t) := by
    rw [← forall_and]
    exact forall_congr' fun t ↦ hasDerivAt_sumElim_iff_companionMatrix B C f x x' t
  tauto

private noncomputable def mulVecRealCLM (m : Type*) [Fintype m] :
    Matrix m m ℂ →L[ℝ] ((m → ℂ) →L[ℝ] (m → ℂ)) :=
  let f : Matrix m m ℂ →ₗ[ℝ] ((m → ℂ) →L[ℝ] (m → ℂ)) :=
    { toFun := fun M ↦ (M.mulVecLin.restrictScalars ℝ).toContinuousLinearMap
      map_add' := fun M₁ M₂ ↦ by ext v i; simp
      map_smul' := fun r M ↦ by ext v i; simp }
  ⟨f, LinearMap.continuous_of_finiteDimensional f⟩

@[simp]
private lemma mulVecRealCLM_apply (m : Type*) [Fintype m] (M : Matrix m m ℂ) (v : m → ℂ) :
    mulVecRealCLM m M v = Matrix.mulVec M v :=
  rfl

private noncomputable def projInlCLM (n : ℕ) : (Fin n ⊕ Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
  let f : (Fin n ⊕ Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ) :=
    { toFun := fun w ↦ w ∘ Sum.inl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  ⟨f, LinearMap.continuous_of_finiteDimensional f⟩

@[simp]
private lemma projInlCLM_apply (n : ℕ) (w : Fin n ⊕ Fin n → ℂ) :
    projInlCLM n w = w ∘ Sum.inl :=
  rfl

private noncomputable def projInrCLM (n : ℕ) : (Fin n ⊕ Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
  let f : (Fin n ⊕ Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ) :=
    { toFun := fun w ↦ w ∘ Sum.inr
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  ⟨f, LinearMap.continuous_of_finiteDimensional f⟩

@[simp]
private lemma projInrCLM_apply (n : ℕ) (w : Fin n ⊕ Fin n → ℂ) :
    projInrCLM n w = w ∘ Sum.inr :=
  rfl

private lemma hasDerivAt_exp_ofReal_smul {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℂ) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((r : ℂ) • M))
      (M * NormedSpace.exp ((t : ℂ) • M)) t := by
  have hc := hasDerivAt_exp_smul_const' M (t : ℂ)
  have hf := (hc.hasFDerivAt.restrictScalars ℝ).comp t Complex.ofRealCLM.hasFDerivAt
  simpa [Function.comp_def] using hf.hasDerivAt

private lemma continuous_sumElim {α : Type*} [TopologicalSpace α] {g₁ g₂ : α → (Fin n → ℂ)}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    Continuous (fun a ↦ Sum.elim (g₁ a) (g₂ a)) := by
  rw [continuous_pi_iff]
  intro k
  rcases k with i | i
  · exact (continuous_apply i).comp hg₁
  · exact (continuous_apply i).comp hg₂

private lemma continuous_mulVec_comp {α m : Type*} [TopologicalSpace α] [Fintype m]
    {M : α → Matrix m m ℂ} {v : α → (m → ℂ)} (hM : Continuous M) (hv : Continuous v) :
    Continuous (fun a ↦ Matrix.mulVec (M a) (v a)) := by
  rw [continuous_pi_iff]
  intro i
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

/-- Global existence, uniqueness, and variation-of-constants representation for the second-order
linear differential initial-value problem $x''(t) + B x'(t) + C x(t) = f(t)$ with $x(0) = u_0$
and $x'(0) = u_1$:
$$x(t) = U'(t) u_0 + U(t)(u_1 + B u_0) + \int_0^t U(t - s) f(s) \, ds,$$
$$x'(t) = U'(t) u_1 - U(t) C u_0 + \int_0^t U'(t - s) f(s) \, ds.$$ -/
theorem existsUnique_secondOrder_ode_solution (B C : Matrix (Fin n) (Fin n) ℂ)
    {f : ℝ → (Fin n → ℂ)} (hf : Continuous f) (u₀ u₁ : Fin n → ℂ) :
    (∃! sol : (ℝ → (Fin n → ℂ)) × (ℝ → (Fin n → ℂ)),
      sol.1 0 = u₀ ∧ sol.2 0 = u₁ ∧
      (∀ t : ℝ, HasDerivAt sol.1 (sol.2 t) t) ∧
      (∀ t : ℝ, HasDerivAt sol.2
        (-Matrix.mulVec B (sol.2 t) - Matrix.mulVec C (sol.1 t) + f t) t)) ∧
    (∀ x x' : ℝ → (Fin n → ℂ),
      x 0 = u₀ → x' 0 = u₁ →
      (∀ t : ℝ, HasDerivAt x (x' t) t) →
      (∀ t : ℝ, HasDerivAt x'
        (-Matrix.mulVec B (x' t) - Matrix.mulVec C (x t) + f t) t) →
      ∀ t : ℝ,
        x t = Matrix.mulVec (propagatorU' B C t) u₀ +
          Matrix.mulVec (propagatorU B C t) (u₁ + Matrix.mulVec B u₀) +
          ∫ s in (0 : ℝ)..t, Matrix.mulVec (propagatorU B C (t - s)) (f s) ∧
        x' t = Matrix.mulVec (propagatorU' B C t) u₁ -
          Matrix.mulVec (propagatorU B C t) (Matrix.mulVec C u₀) +
          ∫ s in (0 : ℝ)..t, Matrix.mulVec (propagatorU' B C (t - s)) (f s)) := by
  let C₁Op : (Fin n ⊕ Fin n → ℂ) →L[ℝ] (Fin n ⊕ Fin n → ℂ) :=
    mulVecRealCLM (Fin n ⊕ Fin n) (companionMatrix B C)
  let F : ℝ → (Fin n ⊕ Fin n → ℂ) := fun t ↦ Sum.elim (0 : Fin n → ℂ) (f t)
  have hF : Continuous F := continuous_sumElim continuous_const hf
  have hEU := ContinuousLinearMap.existsUnique_hasDerivAt_add C₁Op hF (Sum.elim u₀ u₁) 0
  let pairEquiv : ((ℝ → (Fin n → ℂ)) × (ℝ → (Fin n → ℂ))) ≃
      (ℝ → (Fin n ⊕ Fin n → ℂ)) :=
    { toFun := fun p t ↦ Sum.elim (p.1 t) (p.2 t)
      invFun := fun y ↦ (fun t ↦ y t ∘ Sum.inl, fun t ↦ y t ∘ Sum.inr)
      left_inv := fun _ ↦ Prod.ext rfl rfl
      right_inv := fun _ ↦ funext fun _ ↦ funext fun k ↦ by rcases k with i | i <;> rfl }
  have ha :
      ∃! sol : (ℝ → (Fin n → ℂ)) × (ℝ → (Fin n → ℂ)),
        sol.1 0 = u₀ ∧ sol.2 0 = u₁ ∧
        (∀ t : ℝ, HasDerivAt sol.1 (sol.2 t) t) ∧
        (∀ t : ℝ, HasDerivAt sol.2
          (-Matrix.mulVec B (sol.2 t) - Matrix.mulVec C (sol.1 t) + f t) t) := by
    refine pairEquiv.existsUnique_congr (fun sol ↦ ?_) |>.mpr hEU
    exact secondOrder_ode_iff_companion_ode B C f u₀ u₁ sol.1 sol.2
  refine ⟨ha, fun x x' hx0 hx'0 hdx hdx' t ↦ ?_⟩
  let +nondep : NormedAlgebra ℚ (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :=
    .restrictScalars ℚ ℂ _
  let E : ℝ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    fun r ↦ NormedSpace.exp ((r : ℂ) • companionMatrix B C)
  have hE_cont : Continuous E :=
    NormedSpace.exp_continuous.comp (Complex.continuous_ofReal.smul continuous_const)
  have hE_add : ∀ r₁ r₂ : ℝ, E (r₁ + r₂) = E r₁ * E r₂ := fun r₁ r₂ ↦ by
    dsimp only [E]
    rw [Complex.ofReal_add, add_smul]
    exact NormedSpace.exp_add_of_commute
      (((Commute.refl (companionMatrix B C)).smul_left (r₁ : ℂ)).smul_right (r₂ : ℂ))
  have hE_zero : E 0 = 1 := by
    dsimp only [E]
    rw [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero]
  let g : ℝ → (Fin n ⊕ Fin n → ℂ) := fun s ↦ Matrix.mulVec (E (-s)) (F s)
  have hg_cont : Continuous g :=
    continuous_mulVec_comp (hE_cont.comp continuous_neg) hF
  let z : ℝ → (Fin n ⊕ Fin n → ℂ) :=
    fun r ↦ Sum.elim u₀ u₁ + ∫ s in (0 : ℝ)..r, g s
  let y_rep : ℝ → (Fin n ⊕ Fin n → ℂ) := fun r ↦ Matrix.mulVec (E r) (z r)
  have hy_rep0 : y_rep 0 = Sum.elim u₀ u₁ := by
    simp [y_rep, z, hE_zero]
  have hy_rep_deriv : ∀ r : ℝ, HasDerivAt y_rep (C₁Op (y_rep r) + F r) r := by
    intro r
    have hEr : HasDerivAt (fun u : ℝ ↦ mulVecRealCLM (Fin n ⊕ Fin n) (E u))
        (mulVecRealCLM (Fin n ⊕ Fin n) (companionMatrix B C * E r)) r :=
      (mulVecRealCLM (Fin n ⊕ Fin n)).hasFDerivAt.comp_hasDerivAt r
        (hasDerivAt_exp_ofReal_smul (companionMatrix B C) r)
    have hzr : HasDerivAt z (g r) r := by
      have hi := intervalIntegral.integral_hasDerivAt_right
        (hg_cont.intervalIntegrable 0 r)
        hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
      convert (hasDerivAt_const r (Sum.elim u₀ u₁)).add hi using 1
      simp
    have happ := hEr.clm_apply hzr
    convert happ using 1
    · rfl
    · have h1 : (mulVecRealCLM (Fin n ⊕ Fin n) (companionMatrix B C * E r)) (z r) =
          C₁Op (y_rep r) := by
        simp only [C₁Op, y_rep, mulVecRealCLM_apply, ← Matrix.mulVec_mulVec]
      have h2 : (mulVecRealCLM (Fin n ⊕ Fin n) (E r)) (g r) = F r := by
        simp only [g, mulVecRealCLM_apply, Matrix.mulVec_mulVec, ← hE_add r (-r), add_neg_cancel,
          hE_zero, Matrix.one_mulVec]
      rw [h1, h2]
  have hy_sol :
      (fun s ↦ Sum.elim (x s) (x' s)) 0 = Sum.elim u₀ u₁ ∧
      ∀ s : ℝ, HasDerivAt (fun u ↦ Sum.elim (x u) (x' u))
        (C₁Op (Sum.elim (x s) (x' s)) + F s) s :=
    (secondOrder_ode_iff_companion_ode B C f u₀ u₁ x x').mp ⟨hx0, hx'0, hdx, hdx'⟩
  have hy_eq : (fun s ↦ Sum.elim (x s) (x' s)) = y_rep :=
    hEU.unique hy_sol ⟨hy_rep0, hy_rep_deriv⟩
  have hyt : Sum.elim (x t) (x' t) =
      Matrix.mulVec (E t) (Sum.elim u₀ u₁) +
        ∫ s in (0 : ℝ)..t, Matrix.mulVec (E (t - s)) (F s) := by
    have h1 := congrFun hy_eq t
    dsimp only [y_rep, z] at h1
    rw [Matrix.mulVec_add] at h1
    have hint : Matrix.mulVec (E t) (∫ s in (0 : ℝ)..t, g s) =
        ∫ s in (0 : ℝ)..t, Matrix.mulVec (E (t - s)) (F s) := by
      have hcomm := (mulVecRealCLM (Fin n ⊕ Fin n) (E t)).intervalIntegral_comp_comm
        (μ := MeasureTheory.volume) (hg_cont.intervalIntegrable 0 t)
      rw [← mulVecRealCLM_apply (Fin n ⊕ Fin n) (E t), ← hcomm]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp only [g, mulVecRealCLM_apply, Matrix.mulVec_mulVec, ← hE_add t (-s), ← sub_eq_add_neg]
    rwa [hint] at h1
  have hcont_int : Continuous (fun s : ℝ ↦ Matrix.mulVec (E (t - s)) (F s)) :=
    continuous_mulVec_comp (hE_cont.comp (continuous_const.sub continuous_id)) hF
  have hE_mulVec_init : Matrix.mulVec (E t) (Sum.elim u₀ u₁) =
      Sum.elim
        (Matrix.mulVec (propagatorU' B C t) u₀ +
          Matrix.mulVec (propagatorU B C t) (u₁ + Matrix.mulVec B u₀))
        (Matrix.mulVec (propagatorU' B C t) u₁ -
          Matrix.mulVec (propagatorU B C t) (Matrix.mulVec C u₀)) := by
    dsimp only [E]
    rw [exp_smul_companionMatrix_eq, mulVec_fromBlocks_sumElim]
    congr 1
    · rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_add]
      abel
    · rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]
      abel
  have hE_mulVec_force : ∀ s : ℝ, Matrix.mulVec (E (t - s)) (F s) =
      Sum.elim (Matrix.mulVec (propagatorU B C (t - s)) (f s))
        (Matrix.mulVec (propagatorU' B C (t - s)) (f s)) := fun s ↦ by
    dsimp only [E, F]
    rw [exp_smul_companionMatrix_eq, mulVec_fromBlocks_sumElim]
    simp
  have hx_eq : x t =
      Matrix.mulVec (propagatorU' B C t) u₀ +
        Matrix.mulVec (propagatorU B C t) (u₁ + Matrix.mulVec B u₀) +
        ∫ s in (0 : ℝ)..t, Matrix.mulVec (propagatorU B C (t - s)) (f s) := by
    have hL := congrArg (projInlCLM n) hyt
    have hcommL := (projInlCLM n).intervalIntegral_comp_comm
      (μ := MeasureTheory.volume) (hcont_int.intervalIntegrable 0 t)
    rw [map_add, ← hcommL] at hL
    have hL_lhs : projInlCLM n (Sum.elim (x t) (x' t)) = x t := rfl
    have hL_init : projInlCLM n (Matrix.mulVec (E t) (Sum.elim u₀ u₁)) =
        Matrix.mulVec (propagatorU' B C t) u₀ +
          Matrix.mulVec (propagatorU B C t) (u₁ + Matrix.mulVec B u₀) := by
      rw [hE_mulVec_init]
      rfl
    have hL_int :
        (∫ s in (0 : ℝ)..t, projInlCLM n (Matrix.mulVec (E (t - s)) (F s))) =
          ∫ s in (0 : ℝ)..t, Matrix.mulVec (propagatorU B C (t - s)) (f s) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [hE_mulVec_force s]
      rfl
    rwa [hL_lhs, hL_init, hL_int] at hL
  have hx'_eq : x' t =
      Matrix.mulVec (propagatorU' B C t) u₁ -
        Matrix.mulVec (propagatorU B C t) (Matrix.mulVec C u₀) +
        ∫ s in (0 : ℝ)..t, Matrix.mulVec (propagatorU' B C (t - s)) (f s) := by
    have hR := congrArg (projInrCLM n) hyt
    have hcommR := (projInrCLM n).intervalIntegral_comp_comm
      (μ := MeasureTheory.volume) (hcont_int.intervalIntegrable 0 t)
    rw [map_add, ← hcommR] at hR
    have hR_lhs : projInrCLM n (Sum.elim (x t) (x' t)) = x' t := rfl
    have hR_init : projInrCLM n (Matrix.mulVec (E t) (Sum.elim u₀ u₁)) =
        Matrix.mulVec (propagatorU' B C t) u₁ -
          Matrix.mulVec (propagatorU B C t) (Matrix.mulVec C u₀) := by
      rw [hE_mulVec_init]
      rfl
    have hR_int :
        (∫ s in (0 : ℝ)..t, projInrCLM n (Matrix.mulVec (E (t - s)) (F s))) =
          ∫ s in (0 : ℝ)..t, Matrix.mulVec (propagatorU' B C (t - s)) (f s) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [hE_mulVec_force s]
      rfl
    rwa [hR_lhs, hR_init, hR_int] at hR
  exact ⟨hx_eq, hx'_eq⟩

end CompanionExponentialAndODE

section CompletePairAndPerov

variable {n : ℕ}

private lemma isSpectralCycle_of_subset_spectrum {B C M : Matrix (Fin n) (Fin n) ℂ}
    (hspec_sub : spectrum ℂ M ⊆ pencilSpectrum B C)
    {Γ : TauCeti.Contour.Cycle}
    (hΓ : ((Matrix.toEuclideanCLM (𝕜 := ℂ)
        (companionMatrix B C)).toLinearMap.toPMap ⊤).IsSpectralCycle
      (spectrum ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) (companionMatrix B C))) Γ) :
    ((Matrix.toEuclideanCLM (𝕜 := ℂ) M).toLinearMap.toPMap ⊤).IsSpectralCycle
      (spectrum ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) M)) Γ := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℂ) M
  have hspec_eq : spectrum ℂ T = spectrum ℂ M := spectrum_toEuclideanCLM_eq M
  refine
    { isIn_resolventSet := Cycle.isIn_iff.mpr fun s hs ↦ ?_
      subset_spectrum := by rw [T.spectrum_toPMap_top]
      isCompact := _root_.spectrum.isCompact T
      isClosed_sdiff := by rw [T.spectrum_toPMap_top, Set.sdiff_self]; exact isClosed_empty
      windingNumber_eq_one := fun s hs ↦ ?_
      windingNumber_eq_zero := fun s hs ↦ ?_ }
  · rw [T.mem_resolventSet_toPMap_top_iff, _root_.spectrum.mem_resolventSet_iff,
      ← _root_.spectrum.notMem_iff, hspec_eq]
    intro hsM
    exact notMem_pencilSpectrum_of_mem_trace hΓ hs (hspec_sub hsM)
  · rw [hspec_eq] at hs
    have hs_comp : s ∈ spectrum ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) (companionMatrix B C)) := by
      rw [spectrum_toEuclideanCLM_companionMatrix]
      exact hspec_sub hs
    exact hΓ.windingNumber_eq_one s hs_comp
  · rw [T.spectrum_toPMap_top, Set.sdiff_self] at hs
    exact hs.elim

/-- Contour-integral form of Perov's splitting formula for $\psi_\Gamma(f)$ given a complete pair
of right solvents $(X, Z)$. -/
theorem psiCycle_eq_of_isCompletePair {U : Set ℂ} {f : ℂ → ℂ}
    {B C X Z : Matrix (Fin n) (Fin n) ℂ} {Γ : TauCeti.Contour.Cycle}
    (hXZ : IsCompletePair B C X Z) (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hΓ : ((Matrix.toEuclideanCLM (𝕜 := ℂ)
        (companionMatrix B C)).toLinearMap.toPMap ⊤).IsSpectralCycle
      (spectrum ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) (companionMatrix B C))) Γ)
    (hΓU : Γ.IsIn U) (hnull : Γ.IsNullHomologous U) :
    psiCycle Γ f B C =
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        TauCeti.Contour.Cycle.integral
          (fun lam ↦ f lam • (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - X)⁻¹) Γ -
       (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        TauCeti.Contour.Cycle.integral
          (fun lam ↦ f lam • (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - Z)⁻¹) Γ) * (X - Z)⁻¹ ∧
    psiCycle Γ f B C =
      (Matrix.holoCalc U f X - Matrix.holoCalc U f Z) * (X - Z)⁻¹ := by
  obtain ⟨_, _, hspec, _, hres_eq⟩ := perov_factorization_and_resolvent hXZ
  have hsubX : spectrum ℂ X ⊆ pencilSpectrum B C := by rw [hspec]; exact Set.subset_union_left
  have hsubZ : spectrum ℂ Z ⊆ pencilSpectrum B C := by rw [hspec]; exact Set.subset_union_right
  have hΓX := isSpectralCycle_of_subset_spectrum hsubX hΓ
  have hΓZ := isSpectralCycle_of_subset_spectrum hsubZ hΓ
  have hcontX := continuousOn_smul_matrix_resolvent X hf hΓX hΓU
  have hcontZ := continuousOn_smul_matrix_resolvent Z hf hΓZ hΓU
  have hcont_sub :
      ContinuousOn (fun lam ↦ f lam • (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - X)⁻¹ -
        f lam • (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - Z)⁻¹) Γ.trace :=
    hcontX.sub hcontZ
  have hcycle_eq :
      psiCycle Γ f B C =
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
          Cycle.integral (fun lam ↦ f lam • (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - X)⁻¹) Γ -
         (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
          Cycle.integral (fun lam ↦ f lam • (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - Z)⁻¹) Γ) *
          (X - Z)⁻¹ := by
    have hcomm := Cycle.integral_comp_comm
      (f := fun lam ↦ f lam • (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - X)⁻¹ -
        f lam • (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - Z)⁻¹)
      (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcont_sub hγ)
      (mulRightCLM (X - Z)⁻¹)
    rw [psiCycle_def, ← smul_sub, ← Cycle.integral_sub hcontX hcontZ, smul_mul_assoc,
      ← mulRightCLM_apply (X - Z)⁻¹, ← hcomm]
    congr 1
    refine Cycle.integral_congr fun lam hlam ↦ ?_
    have hlam_not := notMem_pencilSpectrum_of_mem_trace hΓ hlam
    have hlam_rho : lam ∈ pencilResolventSet B C := by
      rwa [← compl_pencilSpectrum, Set.mem_compl_iff]
    rw [mulRightCLM_apply, hres_eq lam hlam_rho, ← smul_sub, Matrix.smul_mul]
  refine ⟨hcycle_eq, ?_⟩
  rw [hcycle_eq, matrix_holoCalc_eq_cycleIntegral X hU hf hΓX hΓU hnull,
    matrix_holoCalc_eq_cycleIntegral Z hU hf hΓZ hΓU hnull]

/-- Contour-integral form of Perov's splitting formula for $\chi_\Gamma(f)$ given a complete pair
of right solvents $(X, Z)$. -/
theorem chiCycle_eq_of_isCompletePair {U : Set ℂ} {f : ℂ → ℂ}
    {B C X Z : Matrix (Fin n) (Fin n) ℂ} {Γ : TauCeti.Contour.Cycle}
    (hXZ : IsCompletePair B C X Z) (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hΓ : ((Matrix.toEuclideanCLM (𝕜 := ℂ)
        (companionMatrix B C)).toLinearMap.toPMap ⊤).IsSpectralCycle
      (spectrum ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) (companionMatrix B C))) Γ)
    (hΓU : Γ.IsIn U) (hnull : Γ.IsNullHomologous U) :
    chiCycle Γ f B C =
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        TauCeti.Contour.Cycle.integral
          (fun lam ↦ (lam * f lam) • (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - X)⁻¹) Γ -
       (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        TauCeti.Contour.Cycle.integral
          (fun lam ↦ (lam * f lam) • (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - Z)⁻¹) Γ) *
          (X - Z)⁻¹ ∧
    chiCycle Γ f B C =
      (Matrix.holoCalc U (fun z ↦ z * f z) X -
        Matrix.holoCalc U (fun z ↦ z * f z) Z) * (X - Z)⁻¹ := by
  have hzf : DifferentiableOn ℂ (fun z ↦ z * f z) U := differentiableOn_id.fun_mul hf
  simpa only [chiCycle_def, psiCycle_def] using
    psiCycle_eq_of_isCompletePair hXZ hU hzf hΓ hΓU hnull

/-- Perov's splitting formula for $\psi(f)$: if $(X, Z)$ is a complete pair of right solvents of
$L(\lambda)$ and $f$ is holomorphic on an open neighborhood $U \supseteq \sigma(B, C)$, then
$$\psi(f) = (f(X) - f(Z))(X - Z)^{-1}.$$ -/
theorem psi_eq_of_isCompletePair {U : Set ℂ} {f : ℂ → ℂ}
    {B C X Z : Matrix (Fin n) (Fin n) ℂ} (hXZ : IsCompletePair B C X Z)
    (hU : IsOpen U) (hsub : pencilSpectrum B C ⊆ U) (hf : DifferentiableOn ℂ f U) :
    psi U f B C = (Matrix.holoCalc U f X - Matrix.holoCalc U f Z) * (X - Z)⁻¹ := by
  have hTU : spectrum ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) (companionMatrix B C)) ⊆ U := by
    rwa [spectrum_toEuclideanCLM_companionMatrix]
  obtain ⟨Γ, hΓ, hΓU, hnull⟩ := ContinuousLinearMap.exists_isSpectralCycle_spectrum hU hTU
  rw [psi_eq_psiCycle hU hf hΓ hΓU hnull]
  exact (psiCycle_eq_of_isCompletePair hXZ hU hf hΓ hΓU hnull).2

/-- Perov's splitting formula for $\chi(f)$: if $(X, Z)$ is a complete pair of right solvents of
$L(\lambda)$ and $f$ is holomorphic on an open neighborhood $U \supseteq \sigma(B, C)$, then
$$\chi(f) = (X f(X) - Z f(Z))(X - Z)^{-1}.$$ -/
theorem chi_eq_of_isCompletePair {U : Set ℂ} {f : ℂ → ℂ}
    {B C X Z : Matrix (Fin n) (Fin n) ℂ} (hXZ : IsCompletePair B C X Z)
    (hU : IsOpen U) (hsub : pencilSpectrum B C ⊆ U) (hf : DifferentiableOn ℂ f U) :
    chi U f B C =
      (Matrix.holoCalc U (fun z ↦ z * f z) X -
        Matrix.holoCalc U (fun z ↦ z * f z) Z) * (X - Z)⁻¹ := by
  have hzf : DifferentiableOn ℂ (fun z ↦ z * f z) U := differentiableOn_id.fun_mul hf
  rw [chi_def, ← psi_def U (fun z ↦ z * f z) B C]
  exact psi_eq_of_isCompletePair hXZ hU hsub hzf

/-- Perov's representation of the fundamental propagator $U(t)$ for a complete pair $(X, Z)$:
$$U(t) = (e^{t X} - e^{t Z})(X - Z)^{-1}.$$ -/
theorem propagatorU_eq_of_isCompletePair {B C X Z : Matrix (Fin n) (Fin n) ℂ}
    (hXZ : IsCompletePair B C X Z) (t : ℝ) :
    propagatorU B C t =
      (NormedSpace.exp ((t : ℂ) • X) - NormedSpace.exp ((t : ℂ) • Z)) * (X - Z)⁻¹ := by
  have hdiff : DifferentiableOn ℂ (fun lam : ℂ ↦ Complex.exp (lam * (t : ℂ))) Set.univ :=
    (Complex.differentiable_exp.comp (differentiable_id.mul_const (t : ℂ))).differentiableOn
  rw [propagatorU_def, psi_eq_of_isCompletePair hXZ isOpen_univ (Set.subset_univ _) hdiff,
    exp_smul_eq_holoCalc X (t : ℂ), exp_smul_eq_holoCalc Z (t : ℂ)]

/-- Perov's representation of the derivative propagator $U'(t)$ for a complete pair $(X, Z)$:
$$U'(t) = (X e^{t X} - Z e^{t Z})(X - Z)^{-1}.$$ -/
theorem propagatorU'_eq_of_isCompletePair {B C X Z : Matrix (Fin n) (Fin n) ℂ}
    (hXZ : IsCompletePair B C X Z) (t : ℝ) :
    propagatorU' B C t =
      (X * NormedSpace.exp ((t : ℂ) • X) - Z * NormedSpace.exp ((t : ℂ) • Z)) * (X - Z)⁻¹ := by
  have hdiff : DifferentiableOn ℂ (fun lam : ℂ ↦ Complex.exp (lam * (t : ℂ))) Set.univ :=
    (Complex.differentiable_exp.comp (differentiable_id.mul_const (t : ℂ))).differentiableOn
  have hid : (fun z : ℂ ↦ z * Complex.exp (z * (t : ℂ))) =
      fun z : ℂ ↦ id z * Complex.exp (z * (t : ℂ)) :=
    rfl
  rw [propagatorU'_def, chi_eq_of_isCompletePair hXZ isOpen_univ (Set.subset_univ _) hdiff, hid,
    Matrix.holoCalc_mul isOpen_univ (Set.subset_univ _) differentiableOn_id hdiff,
    Matrix.holoCalc_mul isOpen_univ (Set.subset_univ _) differentiableOn_id hdiff]
  simp only [Matrix.holoCalc_id isOpen_univ (Set.subset_univ _)]
  rw [exp_smul_eq_holoCalc X (t : ℂ), exp_smul_eq_holoCalc Z (t : ℂ)]

/-- Concrete benchmark witness on $2 \times 2$ matrices: for $B = \mathbf{0}$ and
$C = -\mathbf{1}$, $(X, Z) = (\mathbf{1}, -\mathbf{1})$ is a complete pair of right solvents,
and Perov's formulas yield $U(t) = \frac{e^t - e^{-t}}{2} \mathbf{1}$ and
$U'(t) = \frac{e^t + e^{-t}}{2} \mathbf{1}$. -/
theorem propagator_hyperbolic_witness (t : ℝ) :
    let B : Matrix (Fin 2) (Fin 2) ℂ := 0
    let C : Matrix (Fin 2) (Fin 2) ℂ := -1
    let X : Matrix (Fin 2) (Fin 2) ℂ := 1
    let Z : Matrix (Fin 2) (Fin 2) ℂ := -1
    IsCompletePair B C X Z ∧
      propagatorU B C t = ((Complex.exp (t : ℂ) - Complex.exp (-(t : ℂ))) / 2) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      propagatorU' B C t = ((Complex.exp (t : ℂ) + Complex.exp (-(t : ℂ))) / 2) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro B C X Z
  have hX : IsRightSolvent B C X := by
    rw [isRightSolvent_def]
    simp [B, C, X]
  have hZ : IsRightSolvent B C Z := by
    rw [isRightSolvent_def]
    simp [B, C, Z]
  have hsub : X - Z = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp only [X, Z, sub_neg_eq_add]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hu : IsUnit (X - Z) := by
    rw [hsub, Matrix.isUnit_iff_isUnit_det]
    simp
  have hXZ : IsCompletePair B C X Z := ⟨hX, hZ, hu⟩
  have hinv : (X - Z)⁻¹ = ((2 : ℂ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hsub, smul_mul_smul_comm, mul_inv_cancel₀ (by norm_num), one_smul, one_mul]
  have hexp_one : ∀ c : ℂ,
      NormedSpace.exp (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
        Complex.exp c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro c
    have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ Complex.exp (z * c)) Set.univ :=
      (Complex.differentiable_exp.comp (differentiable_id.mul_const c)).differentiableOn
    rw [exp_smul_eq_holoCalc, ← Matrix.diagonal_one,
      Matrix.holoCalc_diagonal isOpen_univ (fun _ ↦ Set.mem_univ _) hdiff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hexpX : NormedSpace.exp ((t : ℂ) • X) =
      Complex.exp (t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    hexp_one (t : ℂ)
  have hexpZ : NormedSpace.exp ((t : ℂ) • Z) =
      Complex.exp (-(t : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hsmul : (t : ℂ) • Z = (-(t : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      simp only [Z, smul_neg, neg_smul]
    rw [hsmul]
    exact hexp_one (-(t : ℂ))
  refine ⟨hXZ, ?_, ?_⟩
  · rw [propagatorU_eq_of_isCompletePair hXZ t, hexpX, hexpZ, hinv, ← sub_smul,
      smul_mul_smul_comm, one_mul, div_eq_mul_inv]
  · rw [propagatorU'_eq_of_isCompletePair hXZ t, hexpX, hexpZ, hinv]
    simp only [X, Z, one_mul, neg_mul, sub_neg_eq_add, ← add_smul, smul_mul_smul_comm,
      one_mul, div_eq_mul_inv]

end CompletePairAndPerov

end Papers.arxiv_2405_07210
