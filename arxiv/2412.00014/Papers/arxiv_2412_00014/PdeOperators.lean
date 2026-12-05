module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamas Vaszary, "Carleman Linearization of
   Partial Differential Equations", arXiv:2412.00014 (v1), https://arxiv.org/abs/2412.00014v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Projection

/-!
# Continuous Kronecker Powers, Variable Change Operators, and Infinite PDE Carleman System

This module formalizes the continuous Kronecker powers, variable-replacement operators
$\overrightarrow{\big|}$, tridiagonal PDE Carleman operators $A_{i-1}^i, A_i^i, A_{i+1}^i$,
and the infinite tridiagonal linear PDE system of Section 3.1 of Tamás Á. Vaszary,
*Carleman Linearization of Partial Differential Equations* (`arXiv:2412.00014v1`).

## Main declarations

- `contKroneckerPower`, `contKroneckerPowerT`, `hasDerivAt_contKroneckerPowerT`: continuous
  Kronecker powers $\mathbf{y}_i(\mathbf{x}_1, \dots, \mathbf{x}_i) = \mathbf{u}(\mathbf{x}_1)
  \otimes \dots \otimes \mathbf{u}(\mathbf{x}_i)$ and their time derivatives via the Leibniz
  rule.
- `varReplace`, `varReplaceLM`, `integral_dirac_varReplace`, `varSubstOp`, `varShiftAboveOp`,
  `varAssignSuccOp`, `varShiftBelowOp`, `varShiftBelowOp_comp_varAssignSuccOp`: linear
  variable-change operators $\overrightarrow{\big|}$ and their Dirac delta integral
  representation.
- `pdeSubOp`, `pdeDiagOp`, `pdeSuperOp`, `pdeDiagOp_apply_of_mem`, `pdeSuperOp_apply_of_mem`:
  tridiagonal PDE Carleman operators $A_{i-1}^i, A_i^i, A_{i+1}^i$ and their linearity and domain
  evaluation lemmas.
- `pdeSubOp_contKroneckerPower`, `pdeDiagOp_contKroneckerPower`, `pdeSuperOp_contKroneckerPower`,
  `pde_carleman_infinite_system`, `pde_carleman_level_one`: exact action on continuous Kronecker
  powers and the infinite tridiagonal linear PDE Carleman system.

## Source correspondence

- Formulation of quadratic PDEs, continuous Kronecker powers $\mathbf{y}_i$, variable-change
  operators $\overrightarrow{\big|}$, Dirac delta representation, block operators
  $A_{i-1}^i, A_i^i, A_{i+1}^i$, and Proposition in Section 3.1 (`sec:formulation_pde`) of
  `arxiv.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_00014

open scoped BigOperators

/-! ### Continuous Kronecker Powers -/

/-- The `i`-th continuous Kronecker power of an `n`-component vector field `u : X → Fin n → ℝ`
evaluated at spatial points `χ : Fin i → X` and component multi-index `α : Fin i → Fin n`:
$$\mathbf{y}_i(\mathbf{x}_1, \dots, \mathbf{x}_i)_\alpha
  = \prod_{k=1}^i u_{\alpha_k}(\mathbf{x}_k).$$ -/
def contKroneckerPower {X : Type*} (n : ℕ) (u : X → Fin n → ℝ) (i : ℕ)
    (χ : Fin i → X) (α : Fin i → Fin n) : ℝ :=
  ∏ k : Fin i, u (χ k) (α k)

/-- Definitional equation for `contKroneckerPower`. -/
theorem contKroneckerPower_def {X : Type*} (n : ℕ) (u : X → Fin n → ℝ) (i : ℕ)
    (χ : Fin i → X) (α : Fin i → Fin n) :
    contKroneckerPower n u i χ α = ∏ k : Fin i, u (χ k) (α k) := rfl

/-- Time-dependent `i`-th continuous Kronecker power of `u : X → ℝ → Fin n → ℝ` at time `t`. -/
def contKroneckerPowerT {X : Type*} (n : ℕ) (u : X → ℝ → Fin n → ℝ) (i : ℕ)
    (χ : Fin i → X) (t : ℝ) (α : Fin i → Fin n) : ℝ :=
  contKroneckerPower n (fun x ↦ u x t) i χ α

/-- Definitional equation for `contKroneckerPowerT`. -/
theorem contKroneckerPowerT_def {X : Type*} (n : ℕ) (u : X → ℝ → Fin n → ℝ) (i : ℕ)
    (χ : Fin i → X) (t : ℝ) (α : Fin i → Fin n) :
    contKroneckerPowerT n u i χ t α = contKroneckerPower n (fun x ↦ u x t) i χ α := rfl

/-- The `0`-th continuous Kronecker power equals `1`. -/
@[simp]
theorem contKroneckerPower_zero {X : Type*} (n : ℕ) (u : X → Fin n → ℝ)
    (χ : Fin 0 → X) (α : Fin 0 → Fin n) :
    contKroneckerPower n u 0 χ α = 1 := by
  simp [contKroneckerPower]

/-- The `1`-st continuous Kronecker power evaluates the field at `χ 0` and component `α 0`. -/
@[simp]
theorem contKroneckerPower_one {X : Type*} (n : ℕ) (u : X → Fin n → ℝ)
    (χ : Fin 1 → X) (α : Fin 1 → Fin n) :
    contKroneckerPower n u 1 χ α = u (χ 0) (α 0) := by
  simp [contKroneckerPower]

/-- The `2`-nd continuous Kronecker power is the product `u (χ 0) (α 0) * u (χ 1) (α 1)`. -/
@[simp]
theorem contKroneckerPower_two {X : Type*} (n : ℕ) (u : X → Fin n → ℝ)
    (χ : Fin 2 → X) (α : Fin 2 → Fin n) :
    contKroneckerPower n u 2 χ α = u (χ 0) (α 0) * u (χ 1) (α 1) := by
  simp [contKroneckerPower, Fin.prod_univ_two]

/-- Time derivative of the `i`-th continuous Kronecker power via the Leibniz product rule. -/
theorem hasDerivAt_contKroneckerPowerT {X : Type*} (n : ℕ)
    (u : X → ℝ → Fin n → ℝ) (ut : X → Fin n → ℝ) (t : ℝ)
    (hu : ∀ x a, HasDerivAt (fun s ↦ u x s a) (ut x a) t)
    (i : ℕ) (χ : Fin i → X) (α : Fin i → Fin n) :
    HasDerivAt (fun s ↦ contKroneckerPowerT n u i χ s α)
      (∑ ν : Fin i, (∏ k ∈ Finset.univ.erase ν, u (χ k) t (α k)) * ut (χ ν) (α ν)) t := by
  unfold contKroneckerPowerT contKroneckerPower
  simpa using
    HasDerivAt.fun_finsetProd (u := Finset.univ)
      (fun k (_ : k ∈ Finset.univ) ↦ hu (χ k) (α k))

private theorem prod_erase_eq_prod_succAbove {M : Type*} [CommMonoid M] {r : ℕ}
    (f : Fin (r + 1) → M) (ν : Fin (r + 1)) :
    (∏ k ∈ Finset.univ.erase ν, f k) = ∏ j : Fin r, f (ν.succAbove j) := by
  refine (Finset.prod_bij (fun (j : Fin r) _ ↦ ν.succAbove j)
    (fun j _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne ν j, Finset.mem_univ _⟩)
    (fun j₁ _ j₂ _ h ↦ Fin.succAbove_right_injective h)
    (fun k hk ↦ ?_) (fun _ _ ↦ rfl)).symm
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hk).1
  exact ⟨j, Finset.mem_univ j, rfl⟩

/-! ### Variable Change Operators -/

/-- Variable replacement $\overrightarrow{\big|}_{a = b} f(a, b) := f(b, b)$. -/
def varReplace {X W : Type*} (f : X → X → W) : X → W :=
  fun b ↦ f b b

@[simp]
theorem varReplace_apply {X W : Type*} (f : X → X → W) (b : X) :
    varReplace f b = f b b :=
  rfl

/-- Variable replacement $\overrightarrow{\big|}_{a = b}$ as an `ℝ`-linear map. -/
def varReplaceLM (X W : Type*) [AddCommGroup W] [Module ℝ W] :
    (X → X → W) →ₗ[ℝ] (X → W) where
  toFun := varReplace
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem varReplaceLM_apply {X W : Type*} [AddCommGroup W] [Module ℝ W]
    (f : X → X → W) (b : X) :
    varReplaceLM X W f b = f b b :=
  rfl

/-- Dirac delta integral representation of the variable change operator:
$$\overrightarrow{\big|}_{\mathbf{a}=\mathbf{b}}\,\mathbf{f}(\mathbf{a})
  = \int_X \delta(\mathbf{a} - \mathbf{b})\,\mathbf{f}(\mathbf{a})\,\mathrm{d}\mathbf{a}
  = \mathbf{f}(\mathbf{b}).$$ -/
theorem integral_dirac_varReplace {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (f : X → ℝ) (b : X) :
    (∫ a, f a ∂(MeasureTheory.Measure.dirac b)) = f b :=
  MeasureTheory.integral_dirac f b

/-- General coordinate reindexing operator `(varSubstOp σ f) χ = f (χ ∘ σ)`. -/
def varSubstOp {X W : Type*} [AddCommGroup W] [Module ℝ W] {k ℓ : ℕ}
    (σ : Fin k → Fin ℓ) : ((Fin k → X) → W) →ₗ[ℝ] ((Fin ℓ → X) → W) where
  toFun f χ := f (χ ∘ σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem varSubstOp_apply {X W : Type*} [AddCommGroup W] [Module ℝ W] {k ℓ : ℕ}
    (σ : Fin k → Fin ℓ) (f : (Fin k → X) → W) (χ : Fin ℓ → X) :
    varSubstOp σ f χ = f (χ ∘ σ) :=
  rfl

/-- Upward coordinate shift operator $\overrightarrow{\big|}_{x_j = x_{j+1}\,\forall\, j \ge \nu}$,
mapping functions of `r` spatial arguments to functions of `r + 1` spatial arguments by omitting
index `ν`. -/
def varShiftAboveOp {X W : Type*} [AddCommGroup W] [Module ℝ W] {r : ℕ}
    (ν : Fin (r + 1)) : ((Fin r → X) → W) →ₗ[ℝ] ((Fin (r + 1) → X) → W) :=
  varSubstOp ν.succAbove

@[simp]
theorem varShiftAboveOp_apply {X W : Type*} [AddCommGroup W] [Module ℝ W] {r : ℕ}
    (ν : Fin (r + 1)) (f : (Fin r → X) → W) (χ : Fin (r + 1) → X) :
    varShiftAboveOp ν f χ = f (χ ∘ ν.succAbove) :=
  rfl

/-- For indices `j < ν`, `varShiftAboveOp ν` leaves the coordinate `x_j` unchanged. -/
theorem varShiftAboveOp_apply_lt {X : Type*} [AddCommGroup X] [Module ℝ X] {r : ℕ}
    (ν : Fin (r + 1)) (χ : Fin (r + 1) → X) (j : Fin r) (hj : (j : ℕ) < ν) :
    varShiftAboveOp ν id χ j = χ j.castSucc := by
  simp [varShiftAboveOp, Fin.succAbove_of_castSucc_lt ν j hj]

/-- For indices `j ≥ ν`, `varShiftAboveOp ν` shifts `x_j` to `x_{j+1}`. -/
theorem varShiftAboveOp_apply_ge {X : Type*} [AddCommGroup X] [Module ℝ X] {r : ℕ}
    (ν : Fin (r + 1)) (χ : Fin (r + 1) → X) (j : Fin r) (hj : (ν : ℕ) ≤ j) :
    varShiftAboveOp ν id χ j = χ j.succ := by
  simp [varShiftAboveOp, Fin.succAbove_of_le_castSucc ν j hj]

/-- Piecewise form of `varShiftAboveOp` on arbitrary target modules. -/
theorem varShiftAboveOp_eq_ite {X W : Type*} [AddCommGroup W] [Module ℝ W] {r : ℕ}
    (ν : Fin (r + 1)) (Φ : (Fin r → X) → W) (χ : Fin (r + 1) → X) :
    varShiftAboveOp ν Φ χ =
      Φ (fun j : Fin r ↦ if (j : ℕ) < ν then χ j.castSucc else χ j.succ) := by
  refine congrArg Φ (funext fun j ↦ ?_)
  by_cases hj : (j : ℕ) < ν
  · simp [hj, Fin.succAbove_of_castSucc_lt ν j hj]
  · simp [hj, Fin.succAbove_of_le_castSucc ν j (Nat.le_of_not_lt hj)]

/-- Substitution operator $\overrightarrow{\big|}_{x_{\nu+1} = w_i}$ replacing slot `ν.succ`
in an `(r + 2)`-tuple by `w`. -/
def varAssignSuccOp {X W : Type*} [AddCommGroup W] [Module ℝ W] {r : ℕ}
    (ν : Fin (r + 1)) :
    ((Fin (r + 2) → X) → W) →ₗ[ℝ] ((Fin (r + 2) → X) × X → W) where
  toFun Ψ p := Ψ (Function.update p.1 ν.succ p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem varAssignSuccOp_apply {X W : Type*} [AddCommGroup W] [Module ℝ W] {r : ℕ}
    (ν : Fin (r + 1)) (Ψ : (Fin (r + 2) → X) → W) (χ : Fin (r + 2) → X) (w : X) :
    varAssignSuccOp ν Ψ (χ, w) = Ψ (Function.update χ ν.succ w) :=
  rfl

/-- Downward coordinate shift operator
$\overrightarrow{\big|}_{x_j = x_{j-1}\,\forall\, j \ge \nu+2}$ acting after `varAssignSuccOp`,
shifting coordinates above `ν + 1` down by one while preserving slot `ν + 1`. -/
def varShiftBelowOp {X W : Type*} [AddCommGroup W] [Module ℝ W] {r : ℕ}
    (ν : Fin (r + 1)) :
    ((Fin (r + 2) → X) × X → W) →ₗ[ℝ] ((Fin (r + 1) → X) × X → W) where
  toFun Φ p := Φ (Fin.insertNth ν.succ (p.1 ν) p.1, p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem varShiftBelowOp_apply {X W : Type*} [AddCommGroup W] [Module ℝ W] {r : ℕ}
    (ν : Fin (r + 1)) (Φ : (Fin (r + 2) → X) × X → W) (χ : Fin (r + 1) → X) (w : X) :
    varShiftBelowOp ν Φ (χ, w) = Φ (Fin.insertNth ν.succ (χ ν) χ, w) :=
  rfl

/-- Composition identity for the superdiagonal variable change:
$$\overrightarrow{\Big|}_{\mathbf{x}_j = \mathbf{x}_{j-1}\,\forall\, j \ge \nu+2}
  \overrightarrow{\Big|}_{\mathbf{x}_{\nu+1} = \mathbf{w}} \Psi
  = \Psi(\mathbf{x}_0, \dots, \mathbf{x}_\nu, \mathbf{w},
      \mathbf{x}_{\nu+1}, \dots, \mathbf{x}_r).$$ -/
theorem varShiftBelowOp_comp_varAssignSuccOp {X W : Type*} [AddCommGroup W] [Module ℝ W]
    {r : ℕ} (ν : Fin (r + 1)) (Ψ : (Fin (r + 2) → X) → W)
    (χ : Fin (r + 1) → X) (w : X) :
    (varShiftBelowOp ν (varAssignSuccOp ν Ψ)) (χ, w) = Ψ (Fin.insertNth ν.succ w χ) := by
  simp only [varShiftBelowOp_apply, varAssignSuccOp_apply]
  refine congrArg Ψ (funext fun k ↦ ?_)
  rcases eq_or_ne k ν.succ with rfl | hne
  · simp
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
    simp [Fin.succAbove_ne ν.succ j]

/-! ### PDE Carleman Operators and Infinite Tridiagonal System -/

private theorem comp_projectionOnto_apply_of_mem {E W : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup W] [Module ℝ W] (V : Submodule ℝ E) (T : V →ₗ[ℝ] W)
    {x : E} (hx : x ∈ V) :
    (T.comp (V.projectionOnto V.exists_isCompl.choose V.exists_isCompl.choose_spec)) x =
      T ⟨x, hx⟩ := by
  simp [Submodule.projectionOnto_apply_of_mem_left V.exists_isCompl.choose_spec hx]

/-- Subdiagonal Carleman operator $A_{r}^{r+1}(\mathbfcal{X}_{r+1})$ mapping level `r` to
level `r + 1` (for `r ≥ 1` in the truncated system, and `r ≥ 0` in the infinite system):
$$A_{r}^{r+1}(\mathbfcal{X}_{r+1}) \Phi
  = \sum_{\nu=0}^{r} (\mathbb{I}_n \otimes \dots \otimes F_0(\mathbf{x}_\nu) \otimes \dots
      \otimes \mathbb{I}_n)
    \overrightarrow{\Big|}_{\mathbf{x}_j = \mathbf{x}_{j+1}\,\forall\, j \ge \nu} \Phi.$$ -/
def pdeSubOp {X : Type*} {n : ℕ} (F₀ : X → Fin n → ℝ) (r : ℕ)
    (Φ : (Fin r → X) → (Fin r → Fin n) → ℝ)
    (χ : Fin (r + 1) → X) (α : Fin (r + 1) → Fin n) : ℝ :=
  ∑ ν : Fin (r + 1), F₀ (χ ν) (α ν) * varShiftAboveOp ν Φ χ (α ∘ ν.succAbove)

/-- Definitional equation for `pdeSubOp`. -/
theorem pdeSubOp_def {X : Type*} {n : ℕ} (F₀ : X → Fin n → ℝ) (r : ℕ)
    (Φ : (Fin r → X) → (Fin r → Fin n) → ℝ) :
    pdeSubOp F₀ r Φ = fun χ α ↦
      ∑ ν : Fin (r + 1), F₀ (χ ν) (α ν) * varShiftAboveOp ν Φ χ (α ∘ ν.succAbove) := rfl

/-- Additivity of `pdeSubOp`. -/
theorem pdeSubOp_add {X : Type*} {n : ℕ} (F₀ : X → Fin n → ℝ) (r : ℕ)
    (Φ₁ Φ₂ : (Fin r → X) → (Fin r → Fin n) → ℝ) :
    pdeSubOp F₀ r (Φ₁ + Φ₂) = pdeSubOp F₀ r Φ₁ + pdeSubOp F₀ r Φ₂ := by
  ext χ α
  simp [pdeSubOp, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `pdeSubOp`. -/
theorem pdeSubOp_smul {X : Type*} {n : ℕ} (F₀ : X → Fin n → ℝ) (r : ℕ) (c : ℝ)
    (Φ : (Fin r → X) → (Fin r → Fin n) → ℝ) :
    pdeSubOp F₀ r (c • Φ) = c • pdeSubOp F₀ r Φ := by
  ext χ α
  simp [pdeSubOp, Finset.mul_sum, mul_left_comm]

@[simp]
theorem pdeSubOp_zero_coeff {X : Type*} {n : ℕ} (r : ℕ)
    (Φ : (Fin r → X) → (Fin r → Fin n) → ℝ)
    (χ : Fin (r + 1) → X) (α : Fin (r + 1) → Fin n) :
    pdeSubOp (0 : X → Fin n → ℝ) r Φ χ α = 0 := by
  simp [pdeSubOp]

/-- Diagonal Carleman operator $A_{r+1}^{r+1}(\mathbfcal{X}_{r+1})$ acting on level `r + 1`:
$$A_{r+1}^{r+1}(\mathbfcal{X}_{r+1}) \Phi
  = \sum_{\nu=0}^{r} (\mathbb{I}_n \otimes \dots \otimes F_1(\mathbf{x}_\nu) \otimes \dots
      \otimes \mathbb{I}_n) \Phi.$$ -/
noncomputable def pdeDiagOp {X : Type*} {n : ℕ} {V₁ : Submodule ℝ (X → ℝ)}
    (F₁ : Matrix (Fin n) (Fin n) (V₁ →ₗ[ℝ] (X → ℝ))) (r : ℕ)
    (Φ : (Fin (r + 1) → X) → (Fin (r + 1) → Fin n) → ℝ)
    (χ : Fin (r + 1) → X) (α : Fin (r + 1) → Fin n) : ℝ :=
  ∑ ν : Fin (r + 1), ∑ b : Fin n,
    ((F₁ (α ν) b).comp (V₁.projectionOnto V₁.exists_isCompl.choose V₁.exists_isCompl.choose_spec))
      (fun y ↦ Φ (Function.update χ ν y) (Function.update α ν b)) (χ ν)

/-- Additivity of `pdeDiagOp`. -/
theorem pdeDiagOp_add {X : Type*} {n : ℕ} {V₁ : Submodule ℝ (X → ℝ)}
    (F₁ : Matrix (Fin n) (Fin n) (V₁ →ₗ[ℝ] (X → ℝ))) (r : ℕ)
    (Φ₁ Φ₂ : (Fin (r + 1) → X) → (Fin (r + 1) → Fin n) → ℝ) :
    pdeDiagOp F₁ r (Φ₁ + Φ₂) = pdeDiagOp F₁ r Φ₁ + pdeDiagOp F₁ r Φ₂ := by
  ext χ α
  simp only [pdeDiagOp, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hfun : (fun y ↦ Φ₁ (Function.update χ ν y) (Function.update α ν b) +
      Φ₂ (Function.update χ ν y) (Function.update α ν b)) =
      (fun y ↦ Φ₁ (Function.update χ ν y) (Function.update α ν b)) +
      (fun y ↦ Φ₂ (Function.update χ ν y) (Function.update α ν b)) := rfl
  rw [hfun, map_add, Pi.add_apply]

/-- Scalar homogeneity of `pdeDiagOp`. -/
theorem pdeDiagOp_smul {X : Type*} {n : ℕ} {V₁ : Submodule ℝ (X → ℝ)}
    (F₁ : Matrix (Fin n) (Fin n) (V₁ →ₗ[ℝ] (X → ℝ))) (r : ℕ) (c : ℝ)
    (Φ : (Fin (r + 1) → X) → (Fin (r + 1) → Fin n) → ℝ) :
    pdeDiagOp F₁ r (c • Φ) = c • pdeDiagOp F₁ r Φ := by
  ext χ α
  simp only [pdeDiagOp, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hfun : (fun y ↦ c * Φ (Function.update χ ν y) (Function.update α ν b)) =
      c • (fun y ↦ Φ (Function.update χ ν y) (Function.update α ν b)) := rfl
  rw [hfun, map_smul, Pi.smul_apply, smul_eq_mul]

@[simp]
theorem pdeDiagOp_zero_coeff {X : Type*} {n : ℕ} {V₁ : Submodule ℝ (X → ℝ)} (r : ℕ)
    (Φ : (Fin (r + 1) → X) → (Fin (r + 1) → Fin n) → ℝ)
    (χ : Fin (r + 1) → X) (α : Fin (r + 1) → Fin n) :
    pdeDiagOp (0 : Matrix (Fin n) (Fin n) (V₁ →ₗ[ℝ] (X → ℝ))) r Φ χ α = 0 := by
  simp [pdeDiagOp]

/-- Exact evaluation of `pdeDiagOp` when every coordinate slice lies in the operator domain `V₁`. -/
theorem pdeDiagOp_apply_of_mem {X : Type*} {n : ℕ} {V₁ : Submodule ℝ (X → ℝ)}
    (F₁ : Matrix (Fin n) (Fin n) (V₁ →ₗ[ℝ] (X → ℝ))) (r : ℕ)
    (Φ : (Fin (r + 1) → X) → (Fin (r + 1) → Fin n) → ℝ)
    (χ : Fin (r + 1) → X) (α : Fin (r + 1) → Fin n)
    (hmem : ∀ (ν : Fin (r + 1)) (b : Fin n),
      (fun y ↦ Φ (Function.update χ ν y) (Function.update α ν b)) ∈ V₁) :
    pdeDiagOp F₁ r Φ χ α =
      ∑ ν : Fin (r + 1), ∑ b : Fin n,
        F₁ (α ν) b ⟨fun y ↦ Φ (Function.update χ ν y) (Function.update α ν b), hmem ν b⟩ (χ ν) := by
  refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  exact congrArg (· (χ ν)) (comp_projectionOnto_apply_of_mem V₁ (F₁ (α ν) b) (hmem ν b))

/-- Superdiagonal Carleman operator $A_{r+2}^{r+1}(\mathbfcal{X}_{r+1}; \mathbf{x}_{r+2})$
mapping level `r + 2` to level `r + 1`:
$$A_{r+2}^{r+1}(\mathbfcal{X}_{r+1}; \mathbf{x}_{r+2}) \Psi
  = \sum_{\nu=0}^{r} (\mathbb{I}_n \otimes \dots \otimes F_2(\mathbf{x}_\nu; \mathbf{w}_r)
      \otimes \dots \otimes \mathbb{I}_n)
    \overrightarrow{\Big|}_{\mathbf{x}_j = \mathbf{x}_{j-1}\,\forall\, j \ge \nu+2}
    \overrightarrow{\Big|}_{\mathbf{x}_{\nu+1} = \mathbf{w}_r} \Psi.$$ -/
noncomputable def pdeSuperOp {X : Type*} {n : ℕ} {V₂ : Submodule ℝ (X × X → ℝ)}
    (F₂ : Matrix (Fin n) (Fin n × Fin n) (V₂ →ₗ[ℝ] (X → ℝ))) (r : ℕ)
    (Ψ : (Fin (r + 2) → X) → (Fin (r + 2) → Fin n) → ℝ)
    (χ : Fin (r + 1) → X) (α : Fin (r + 1) → Fin n) : ℝ :=
  ∑ ν : Fin (r + 1), ∑ b : Fin n, ∑ c : Fin n,
    ((F₂ (α ν) (b, c)).comp
      (V₂.projectionOnto V₂.exists_isCompl.choose V₂.exists_isCompl.choose_spec))
      (fun p : X × X ↦
        varShiftBelowOp ν
          (varAssignSuccOp ν (fun χ' ↦ Ψ χ' (Fin.insertNth ν.succ c (Function.update α ν b))))
          (Function.update χ ν p.1, p.2)) (χ ν)

/-- Additivity of `pdeSuperOp`. -/
theorem pdeSuperOp_add {X : Type*} {n : ℕ} {V₂ : Submodule ℝ (X × X → ℝ)}
    (F₂ : Matrix (Fin n) (Fin n × Fin n) (V₂ →ₗ[ℝ] (X → ℝ))) (r : ℕ)
    (Ψ₁ Ψ₂ : (Fin (r + 2) → X) → (Fin (r + 2) → Fin n) → ℝ) :
    pdeSuperOp F₂ r (Ψ₁ + Ψ₂) = pdeSuperOp F₂ r Ψ₁ + pdeSuperOp F₂ r Ψ₂ := by
  ext χ α
  simp only [pdeSuperOp, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hfun : (fun p : X × X ↦
      varShiftBelowOp ν
        (varAssignSuccOp ν
          (fun χ' ↦ Ψ₁ χ' (Fin.insertNth ν.succ c (Function.update α ν b)) +
            Ψ₂ χ' (Fin.insertNth ν.succ c (Function.update α ν b))))
        (Function.update χ ν p.1, p.2)) =
      (fun p : X × X ↦
        varShiftBelowOp ν
          (varAssignSuccOp ν
            (fun χ' ↦ Ψ₁ χ' (Fin.insertNth ν.succ c (Function.update α ν b))))
          (Function.update χ ν p.1, p.2)) +
      (fun p : X × X ↦
        varShiftBelowOp ν
          (varAssignSuccOp ν
            (fun χ' ↦ Ψ₂ χ' (Fin.insertNth ν.succ c (Function.update α ν b))))
          (Function.update χ ν p.1, p.2)) := by
    ext p
    simp
  rw [hfun, map_add, Pi.add_apply]

/-- Scalar homogeneity of `pdeSuperOp`. -/
theorem pdeSuperOp_smul {X : Type*} {n : ℕ} {V₂ : Submodule ℝ (X × X → ℝ)}
    (F₂ : Matrix (Fin n) (Fin n × Fin n) (V₂ →ₗ[ℝ] (X → ℝ))) (r : ℕ) (s : ℝ)
    (Ψ : (Fin (r + 2) → X) → (Fin (r + 2) → Fin n) → ℝ) :
    pdeSuperOp F₂ r (s • Ψ) = s • pdeSuperOp F₂ r Ψ := by
  ext χ α
  simp only [pdeSuperOp, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hfun : (fun p : X × X ↦
      varShiftBelowOp ν
        (varAssignSuccOp ν
          (fun χ' ↦ s * Ψ χ' (Fin.insertNth ν.succ c (Function.update α ν b))))
        (Function.update χ ν p.1, p.2)) =
      s • (fun p : X × X ↦
        varShiftBelowOp ν
          (varAssignSuccOp ν
            (fun χ' ↦ Ψ χ' (Fin.insertNth ν.succ c (Function.update α ν b))))
          (Function.update χ ν p.1, p.2)) := by
    ext p
    simp
  rw [hfun, map_smul, Pi.smul_apply, smul_eq_mul]

@[simp]
theorem pdeSuperOp_zero {X : Type*} {n : ℕ} {V₂ : Submodule ℝ (X × X → ℝ)}
    (F₂ : Matrix (Fin n) (Fin n × Fin n) (V₂ →ₗ[ℝ] (X → ℝ))) (r : ℕ) :
    pdeSuperOp F₂ r 0 = 0 := by
  have h := pdeSuperOp_smul F₂ r 0 0
  simpa using h

/-- Exact evaluation of `pdeSuperOp` when every contracted two-point slice lies in `V₂`. -/
theorem pdeSuperOp_apply_of_mem {X : Type*} {n : ℕ} {V₂ : Submodule ℝ (X × X → ℝ)}
    (F₂ : Matrix (Fin n) (Fin n × Fin n) (V₂ →ₗ[ℝ] (X → ℝ))) (r : ℕ)
    (Ψ : (Fin (r + 2) → X) → (Fin (r + 2) → Fin n) → ℝ)
    (χ : Fin (r + 1) → X) (α : Fin (r + 1) → Fin n)
    (hmem : ∀ (ν : Fin (r + 1)) (b c : Fin n),
      (fun p : X × X ↦
        Ψ (Fin.insertNth ν.succ p.2 (Function.update χ ν p.1))
          (Fin.insertNth ν.succ c (Function.update α ν b))) ∈ V₂) :
    pdeSuperOp F₂ r Ψ χ α =
      ∑ ν : Fin (r + 1), ∑ b : Fin n, ∑ c : Fin n,
        F₂ (α ν) (b, c)
          ⟨fun p : X × X ↦
            Ψ (Fin.insertNth ν.succ p.2 (Function.update χ ν p.1))
              (Fin.insertNth ν.succ c (Function.update α ν b)),
            hmem ν b c⟩ (χ ν) := by
  refine Finset.sum_congr rfl fun ν _ ↦
    Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  have hslice : (fun p : X × X ↦
      varShiftBelowOp ν
        (varAssignSuccOp ν (fun χ' ↦ Ψ χ' (Fin.insertNth ν.succ c (Function.update α ν b))))
        (Function.update χ ν p.1, p.2)) =
      (fun p : X × X ↦
        Ψ (Fin.insertNth ν.succ p.2 (Function.update χ ν p.1))
          (Fin.insertNth ν.succ c (Function.update α ν b))) := by
    ext p
    exact varShiftBelowOp_comp_varAssignSuccOp ν
      (fun χ' ↦ Ψ χ' (Fin.insertNth ν.succ c (Function.update α ν b)))
      (Function.update χ ν p.1) p.2
  simp_rw [hslice]
  exact congrArg (· (χ ν)) (comp_projectionOnto_apply_of_mem V₂ (F₂ (α ν) (b, c)) (hmem ν b c))

/-- Action of the subdiagonal operator $A_r^{r+1}$ on the `r`-th continuous Kronecker power. -/
theorem pdeSubOp_contKroneckerPower {X : Type*} (n : ℕ) (F₀ : X → Fin n → ℝ)
    (u : X → Fin n → ℝ) (r : ℕ) (χ : Fin (r + 1) → X) (α : Fin (r + 1) → Fin n) :
    pdeSubOp F₀ r (contKroneckerPower n u r) χ α =
      ∑ ν : Fin (r + 1),
        (∏ k ∈ Finset.univ.erase ν, u (χ k) (α k)) * F₀ (χ ν) (α ν) := by
  unfold pdeSubOp contKroneckerPower
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  simp only [varShiftAboveOp_apply, Function.comp_apply]
  rw [prod_erase_eq_prod_succAbove (fun k ↦ u (χ k) (α k)) ν, mul_comm]

/-- Action of the diagonal operator $A_{r+1}^{r+1}$ on the `(r + 1)`-st continuous Kronecker
power. -/
theorem pdeDiagOp_contKroneckerPower {X : Type*} (n : ℕ) {V₁ : Submodule ℝ (X → ℝ)}
    (F₁ : Matrix (Fin n) (Fin n) (V₁ →ₗ[ℝ] (X → ℝ)))
    (u : X → Fin n → ℝ) (hu_mem : ∀ a, (fun x ↦ u x a) ∈ V₁)
    (r : ℕ) (χ : Fin (r + 1) → X) (α : Fin (r + 1) → Fin n) :
    pdeDiagOp F₁ r (contKroneckerPower n u (r + 1)) χ α =
      ∑ ν : Fin (r + 1),
        (∏ k ∈ Finset.univ.erase ν, u (χ k) (α k)) *
          ∑ b : Fin n, F₁ (α ν) b ⟨fun y ↦ u y b, hu_mem b⟩ (χ ν) := by
  have hslice : ∀ (ν : Fin (r + 1)) (b : Fin n),
      (fun y ↦ contKroneckerPower n u (r + 1) (Function.update χ ν y) (Function.update α ν b)) =
        (∏ k ∈ Finset.univ.erase ν, u (χ k) (α k)) • (fun y ↦ u y b) := by
    intro ν b
    ext y
    unfold contKroneckerPower
    rw [Fin.prod_univ_succAbove _ ν, Function.update_self, Function.update_self]
    have hrest : (∏ j : Fin r, u (Function.update χ ν y (ν.succAbove j))
        (Function.update α ν b (ν.succAbove j))) =
        ∏ k ∈ Finset.univ.erase ν, u (χ k) (α k) := by
      rw [prod_erase_eq_prod_succAbove (fun k ↦ u (χ k) (α k)) ν]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [Fin.succAbove_ne ν j]
    rw [hrest, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hmem : ∀ (ν : Fin (r + 1)) (b : Fin n),
      (fun y ↦ contKroneckerPower n u (r + 1) (Function.update χ ν y) (Function.update α ν b)) ∈
        V₁ := fun ν b ↦ by
    rw [hslice ν b]
    exact V₁.smul_mem _ (hu_mem b)
  rw [pdeDiagOp_apply_of_mem F₁ r (contKroneckerPower n u (r + 1)) χ α hmem]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hsub : (⟨fun y ↦ contKroneckerPower n u (r + 1)
      (Function.update χ ν y) (Function.update α ν b), hmem ν b⟩ : V₁) =
      (∏ k ∈ Finset.univ.erase ν, u (χ k) (α k)) • ⟨fun y ↦ u y b, hu_mem b⟩ :=
    Subtype.ext (hslice ν b)
  rw [hsub, map_smul, Pi.smul_apply, smul_eq_mul]

/-- Action of the superdiagonal operator $A_{r+2}^{r+1}$ on the `(r + 2)`-nd continuous Kronecker
power. -/
theorem pdeSuperOp_contKroneckerPower {X : Type*} (n : ℕ)
    {V₁ : Submodule ℝ (X → ℝ)} {V₂ : Submodule ℝ (X × X → ℝ)}
    (hV₂ : ∀ f ∈ V₁, ∀ g ∈ V₁, (fun p : X × X ↦ f p.1 * g p.2) ∈ V₂)
    (F₂ : Matrix (Fin n) (Fin n × Fin n) (V₂ →ₗ[ℝ] (X → ℝ)))
    (u : X → Fin n → ℝ) (hu_mem : ∀ a, (fun x ↦ u x a) ∈ V₁)
    (r : ℕ) (χ : Fin (r + 1) → X) (α : Fin (r + 1) → Fin n) :
    pdeSuperOp F₂ r (contKroneckerPower n u (r + 2)) χ α =
      ∑ ν : Fin (r + 1),
        (∏ k ∈ Finset.univ.erase ν, u (χ k) (α k)) *
          ∑ b : Fin n, ∑ c : Fin n,
            F₂ (α ν) (b, c)
              ⟨fun p : X × X ↦ u p.1 b * u p.2 c, hV₂ _ (hu_mem b) _ (hu_mem c)⟩ (χ ν) := by
  have hslice : ∀ (ν : Fin (r + 1)) (b c : Fin n),
      (fun p : X × X ↦
        contKroneckerPower n u (r + 2)
          (Fin.insertNth ν.succ p.2 (Function.update χ ν p.1))
          (Fin.insertNth ν.succ c (Function.update α ν b))) =
        (∏ k ∈ Finset.univ.erase ν, u (χ k) (α k)) • (fun p : X × X ↦ u p.1 b * u p.2 c) := by
    intro ν b c
    ext p
    unfold contKroneckerPower
    rw [Fin.prod_univ_succAbove _ ν.succ, Fin.insertNth_apply_same, Fin.insertNth_apply_same]
    have hmid : (∏ j : Fin (r + 1),
        u (Fin.insertNth (α := fun _ ↦ X) ν.succ p.2 (Function.update χ ν p.1)
            (ν.succ.succAbove j))
          (Fin.insertNth (α := fun _ ↦ Fin n) ν.succ c (Function.update α ν b)
            (ν.succ.succAbove j))) =
        u p.1 b * ∏ k ∈ Finset.univ.erase ν, u (χ k) (α k) := by
      have hsimp : (∏ j : Fin (r + 1),
          u (Fin.insertNth (α := fun _ ↦ X) ν.succ p.2 (Function.update χ ν p.1)
              (ν.succ.succAbove j))
            (Fin.insertNth (α := fun _ ↦ Fin n) ν.succ c (Function.update α ν b)
              (ν.succ.succAbove j))) =
          ∏ j : Fin (r + 1), u (Function.update χ ν p.1 j) (Function.update α ν b j) := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        congr 1
        · exact Fin.insertNth_apply_succAbove (α := fun _ ↦ X)
            ν.succ p.2 (Function.update χ ν p.1) j
        · exact Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin n)
            ν.succ c (Function.update α ν b) j
      rw [hsimp, Fin.prod_univ_succAbove _ ν, Function.update_self, Function.update_self,
        prod_erase_eq_prod_succAbove (fun k ↦ u (χ k) (α k)) ν]
      congr 1
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      simp [Fin.succAbove_ne ν m]
    rw [hmid, Pi.smul_apply, smul_eq_mul]
    ring
  have hmem : ∀ (ν : Fin (r + 1)) (b c : Fin n),
      (fun p : X × X ↦
        contKroneckerPower n u (r + 2)
          (Fin.insertNth ν.succ p.2 (Function.update χ ν p.1))
          (Fin.insertNth ν.succ c (Function.update α ν b))) ∈ V₂ := fun ν b c ↦ by
    rw [hslice ν b c]
    exact V₂.smul_mem _ (hV₂ _ (hu_mem b) _ (hu_mem c))
  rw [pdeSuperOp_apply_of_mem F₂ r (contKroneckerPower n u (r + 2)) χ α hmem]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hsub : (⟨fun p : X × X ↦
      contKroneckerPower n u (r + 2)
        (Fin.insertNth ν.succ p.2 (Function.update χ ν p.1))
        (Fin.insertNth ν.succ c (Function.update α ν b)), hmem ν b c⟩ : V₂) =
      (∏ k ∈ Finset.univ.erase ν, u (χ k) (α k)) •
        ⟨fun p : X × X ↦ u p.1 b * u p.2 c, hV₂ _ (hu_mem b) _ (hu_mem c)⟩ :=
    Subtype.ext (hslice ν b c)
  rw [hsub, map_smul, Pi.smul_apply, smul_eq_mul]

/-- Infinite tridiagonal PDE Carleman system: if `u` solves the quadratic PDE
$$\frac{\partial \mathbf{u}(\mathbf{x})}{\partial t}
  = F_0(\mathbf{x}) + F_1(\mathbf{x})\mathbf{u}(\mathbf{x})
    + F_2(\mathbf{x}; \mathbf{w})[\mathbf{u}(\mathbf{x}) \otimes \mathbf{u}(\mathbf{w})]$$
at time `t`, then at every order $i = r + 1 \ge 1$, the continuous Kronecker power
$\mathbf{y}_{r+1}(t)$ satisfies
$$\frac{\partial \mathbf{y}_{r+1}}{\partial t}
  = A_r^{r+1}(\mathbfcal{X}_{r+1})\mathbf{y}_r
    + A_{r+1}^{r+1}(\mathbfcal{X}_{r+1})\mathbf{y}_{r+1}
    + A_{r+2}^{r+1}(\mathbfcal{X}_{r+1}; \mathbf{x}_{r+2})\mathbf{y}_{r+2}.$$ -/
theorem pde_carleman_infinite_system {X : Type*} {n : ℕ}
    {V₁ : Submodule ℝ (X → ℝ)} {V₂ : Submodule ℝ (X × X → ℝ)}
    (hV₂ : ∀ f ∈ V₁, ∀ g ∈ V₁, (fun p : X × X ↦ f p.1 * g p.2) ∈ V₂)
    (F₀ : X → Fin n → ℝ)
    (F₁ : Matrix (Fin n) (Fin n) (V₁ →ₗ[ℝ] (X → ℝ)))
    (F₂ : Matrix (Fin n) (Fin n × Fin n) (V₂ →ₗ[ℝ] (X → ℝ)))
    (u : X → ℝ → Fin n → ℝ) (ut : X → Fin n → ℝ) (t : ℝ)
    (hu_mem : ∀ a, (fun x ↦ u x t a) ∈ V₁)
    (hu_deriv : ∀ x a, HasDerivAt (fun s ↦ u x s a) (ut x a) t)
    (hpde : ∀ x a,
      ut x a = F₀ x a +
        ∑ b : Fin n, F₁ a b ⟨fun y ↦ u y t b, hu_mem b⟩ x +
        ∑ b : Fin n, ∑ c : Fin n,
          F₂ a (b, c) ⟨fun p : X × X ↦ u p.1 t b * u p.2 t c,
            hV₂ _ (hu_mem b) _ (hu_mem c)⟩ x)
    (r : ℕ) (χ : Fin (r + 1) → X) (α : Fin (r + 1) → Fin n) :
    HasDerivAt (fun s ↦ contKroneckerPowerT n u (r + 1) χ s α)
      (pdeSubOp F₀ r (contKroneckerPower n (fun x ↦ u x t) r) χ α +
        pdeDiagOp F₁ r (contKroneckerPower n (fun x ↦ u x t) (r + 1)) χ α +
        pdeSuperOp F₂ r (contKroneckerPower n (fun x ↦ u x t) (r + 2)) χ α) t := by
  have hderiv := hasDerivAt_contKroneckerPowerT n u ut t hu_deriv (r + 1) χ α
  have hrhs :
      pdeSubOp F₀ r (contKroneckerPower n (fun x ↦ u x t) r) χ α +
        pdeDiagOp F₁ r (contKroneckerPower n (fun x ↦ u x t) (r + 1)) χ α +
        pdeSuperOp F₂ r (contKroneckerPower n (fun x ↦ u x t) (r + 2)) χ α =
      ∑ ν : Fin (r + 1),
        (∏ k ∈ Finset.univ.erase ν, u (χ k) t (α k)) * ut (χ ν) (α ν) := by
    rw [pdeSubOp_contKroneckerPower n F₀ (fun x ↦ u x t) r χ α,
      pdeDiagOp_contKroneckerPower n F₁ (fun x ↦ u x t) hu_mem r χ α,
      pdeSuperOp_contKroneckerPower n hV₂ F₂ (fun x ↦ u x t) hu_mem r χ α]
    simp_rw [← Finset.sum_add_distrib, ← mul_add, ← hpde (χ _) (α _)]
  rwa [hrhs]

/-- Level-1 (`r = 0`, `i = 1`) right-hand side identity matching the original quadratic PDE. -/
theorem pde_carleman_level_one {X : Type*} {n : ℕ}
    {V₁ : Submodule ℝ (X → ℝ)} {V₂ : Submodule ℝ (X × X → ℝ)}
    (hV₂ : ∀ f ∈ V₁, ∀ g ∈ V₁, (fun p : X × X ↦ f p.1 * g p.2) ∈ V₂)
    (F₀ : X → Fin n → ℝ)
    (F₁ : Matrix (Fin n) (Fin n) (V₁ →ₗ[ℝ] (X → ℝ)))
    (F₂ : Matrix (Fin n) (Fin n × Fin n) (V₂ →ₗ[ℝ] (X → ℝ)))
    (u : X → Fin n → ℝ) (hu_mem : ∀ a, (fun x ↦ u x a) ∈ V₁)
    (x : X) (a : Fin n) :
    pdeSubOp F₀ 0 (contKroneckerPower n u 0) (fun _ ↦ x) (fun _ ↦ a) +
      pdeDiagOp F₁ 0 (contKroneckerPower n u 1) (fun _ ↦ x) (fun _ ↦ a) +
      pdeSuperOp F₂ 0 (contKroneckerPower n u 2) (fun _ ↦ x) (fun _ ↦ a) =
      F₀ x a + ∑ b : Fin n, F₁ a b ⟨fun y ↦ u y b, hu_mem b⟩ x +
        ∑ b : Fin n, ∑ c : Fin n,
          F₂ a (b, c) ⟨fun p : X × X ↦ u p.1 b * u p.2 c,
            hV₂ _ (hu_mem b) _ (hu_mem c)⟩ x := by
  rw [pdeSubOp_contKroneckerPower n F₀ u 0 (fun _ ↦ x) (fun _ ↦ a),
    pdeDiagOp_contKroneckerPower n F₁ u hu_mem 0 (fun _ ↦ x) (fun _ ↦ a),
    pdeSuperOp_contKroneckerPower n hV₂ F₂ u hu_mem 0 (fun _ ↦ x) (fun _ ↦ a)]
  simp

end Papers.arxiv_2412_00014
