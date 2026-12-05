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

public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.Nilpotent.Exp
public import Papers.arxiv_2412_00014.PdeCarleman
public import Papers.arxiv_2412_00014.PdeOperators

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Carleman Linearization of Burgers' Equation

This module formalizes the application of PDE Carleman linearization to the one-dimensional
viscous and inviscid Burgers' equations:
$$\frac{\partial u}{\partial t} = \mu \frac{\partial^2 u}{\partial x^2}
  - u \frac{\partial u}{\partial x}, \quad u(x, 0) = u_0(x),$$
following Section 4.1 of Tamás Á. Vaszary, *Carleman Linearization of Partial Differential
Equations* (`arXiv:2412.00014v1`).

## Main declarations

- `burgersV₁`, `burgersV₂`, `burgersV₂Alt`, `burgersV₂_mul_mem`: canonical $C^2$ and
  first-slot/second-slot differentiable operator domains for Burgers' equation.
- `burgersF₀`, `burgersF₁`, `burgersF₂`, `burgersF₂Alt`: the Carleman generator operators
  $F_0 = 0$, $F_1(x) = \mu \frac{\partial^2}{\partial x^2}$, and
  $F_2(x; w) = -\overrightarrow{|}_{w=x}\frac{\partial}{\partial x}$ (together with the
  alternative form $-\overrightarrow{|}_{w=x}\frac{\partial}{\partial w}$), plus proofs of their
  agreement on $u(x)u(w)$, non-uniqueness on general $u(x)v(w)$, and recovery of Burgers' PDE.
- `burgers_pdeSubOp_eq_zero`, `burgers_pdeDiagOp_apply`, `burgers_pdeSuperOp_apply`,
  `burgers_carleman_infinite_system`: explicit tridiagonal operators $A_{i-1}^i, A_i^i, A_{i+1}^i$
  and infinite Carleman PDE system for Burgers' equation.
- `inviscidBurgersStep`, `inviscidBurgersIter`, `iteratedSuperOp_burgersF₂_eq_inviscidBurgersIter`,
  `inviscidBurgersExp_apply_block`, `inviscidBurgersSol_level_one`,
  `inviscidBurgersSol_level_one_order_two`: nilpotency at $\mu = 0$, explicit upper-triangular
  matrix exponential, pure-calculus evaluation of the iterated superdiagonal operators on smooth
  data, level-1 Taylor-series solution, and non-vacuity witness.

## Source correspondence

- Burgers' equation, operator identifications $F_0, F_1, F_2$, non-uniqueness of $F_2$,
  block operators $A_{i-1}^i, A_i^i, A_{i+1}^i$, and inviscid ($\mu = 0$) exponential and
  Taylor-series solution: Section 4.1 (eqs. (22)–(30)) of
  `arxiv.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_00014

open scoped BigOperators

/-! ### Operator Domains and Generators for Burgers' Equation -/

/-- Twice continuously differentiable real functions on `ℝ`, serving as the spatial domain `V₁`
for viscous Burgers' equation. -/
def burgersV₁ : Submodule ℝ (ℝ → ℝ) where
  carrier := {f : ℝ → ℝ | ContDiff ℝ 2 f}
  add_mem' {f g} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) := ContDiff.add hf hg
  zero_mem' := (contDiff_const : ContDiff ℝ 2 (0 : ℝ → ℝ))
  smul_mem' c {f} (hf : ContDiff ℝ 2 f) :=
    ContDiff.smul (contDiff_const : ContDiff ℝ 2 (fun _ : ℝ ↦ c)) hf

@[simp]
theorem mem_burgersV₁ {f : ℝ → ℝ} : f ∈ burgersV₁ ↔ ContDiff ℝ 2 f := Iff.rfl

/-- Domain `V₂` of bivariate functions `(x, w) ↦ f (x, w)` differentiable in the first slot
`x`, for $F_2(x; w) = -\overrightarrow{|}_{w=x}\frac{\partial}{\partial x}$. -/
def burgersV₂ : Submodule ℝ (ℝ × ℝ → ℝ) where
  carrier := {f : ℝ × ℝ → ℝ | ∀ x w : ℝ, DifferentiableAt ℝ (fun y ↦ f (y, w)) x}
  add_mem' hf hg x w := (hf x w).add (hg x w)
  zero_mem' _ _ := differentiableAt_const 0
  smul_mem' c _ hf x w := (hf x w).const_smul c

@[simp]
theorem mem_burgersV₂ {f : ℝ × ℝ → ℝ} :
    f ∈ burgersV₂ ↔ ∀ x w : ℝ, DifferentiableAt ℝ (fun y ↦ f (y, w)) x := Iff.rfl

/-- Alternative domain `V₂` of bivariate functions `(x, w) ↦ f (x, w)` differentiable in the
second slot `w`, for
$F_2^{\mathrm{alt}}(x; w) = -\overrightarrow{|}_{w=x}\frac{\partial}{\partial w}$. -/
def burgersV₂Alt : Submodule ℝ (ℝ × ℝ → ℝ) where
  carrier := {f : ℝ × ℝ → ℝ | ∀ x w : ℝ, DifferentiableAt ℝ (fun w' ↦ f (x, w')) w}
  add_mem' hf hg x w := (hf x w).add (hg x w)
  zero_mem' _ _ := differentiableAt_const 0
  smul_mem' c _ hf x w := (hf x w).const_smul c

@[simp]
theorem mem_burgersV₂Alt {f : ℝ × ℝ → ℝ} :
    f ∈ burgersV₂Alt ↔ ∀ x w : ℝ, DifferentiableAt ℝ (fun w' ↦ f (x, w')) w := Iff.rfl

/-- Two-point products of `burgersV₁` functions lie in `burgersV₂`. -/
theorem burgersV₂_mul_mem {f g : ℝ → ℝ} (hf : f ∈ burgersV₁) (_hg : g ∈ burgersV₁) :
    (fun p : ℝ × ℝ ↦ f p.1 * g p.2) ∈ burgersV₂ := by
  intro x w
  exact (((mem_burgersV₁.mp hf).differentiable (by decide) x).mul_const (g w))

/-- Two-point products of `burgersV₁` functions lie in `burgersV₂Alt`. -/
theorem burgersV₂Alt_mul_mem {f g : ℝ → ℝ} (_hf : f ∈ burgersV₁) (hg : g ∈ burgersV₁) :
    (fun p : ℝ × ℝ ↦ f p.1 * g p.2) ∈ burgersV₂Alt := by
  intro x w
  exact (((mem_burgersV₁.mp hg).differentiable (by decide) w).const_mul (f x))

/-- Inhomogeneous forcing $F_0(x) = 0$ for Burgers' equation. -/
def burgersF₀ : ℝ → Fin 1 → ℝ := 0

@[simp]
theorem burgersF₀_apply (x : ℝ) (a : Fin 1) : burgersF₀ x a = 0 := rfl

/-- Linear second-derivative operator $f \mapsto \mu \frac{\partial^2 f}{\partial x^2}$ on
`burgersV₁`. -/
noncomputable def burgersLaplacianLM (μ : ℝ) : burgersV₁ →ₗ[ℝ] (ℝ → ℝ) where
  toFun f x := μ * iteratedDeriv 2 f.1 x
  map_add' f g := by
    ext x
    have hf : ContDiffAt ℝ 2 f.1 x := (mem_burgersV₁.mp f.2).contDiffAt
    have hg : ContDiffAt ℝ 2 g.1 x := (mem_burgersV₁.mp g.2).contDiffAt
    simp only [Submodule.coe_add, Pi.add_apply, iteratedDeriv_add hf hg]
    ring
  map_smul' c f := by
    ext x
    have hsmul : (c • f).1 = fun y ↦ c * f.1 y := rfl
    rw [hsmul, iteratedDeriv_const_mul_field]
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

@[simp]
theorem burgersLaplacianLM_apply (μ : ℝ) (f : burgersV₁) (x : ℝ) :
    burgersLaplacianLM μ f x = μ * iteratedDeriv 2 f.1 x := rfl

/-- Diagonal Carleman operator $F_1(x) = \mu \frac{\partial^2}{\partial x^2}$ for Burgers'
equation. -/
noncomputable def burgersF₁ (μ : ℝ) :
    Matrix (Fin 1) (Fin 1) (burgersV₁ →ₗ[ℝ] (ℝ → ℝ)) :=
  Matrix.of fun _ _ ↦ burgersLaplacianLM μ

@[simp]
theorem burgersF₁_apply (μ : ℝ) (a b : Fin 1) (f : burgersV₁) (x : ℝ) :
    burgersF₁ μ a b f x = μ * iteratedDeriv 2 f.1 x := rfl

@[simp]
theorem burgersF₁_zero : burgersF₁ 0 = 0 := by
  ext a b f x
  simp [burgersF₁]

/-- Quadratic operator $f \mapsto -\overrightarrow{|}_{w=x}\frac{\partial}{\partial x} f(x, w)$ on
`burgersV₂`. -/
noncomputable def burgersQuadLM : burgersV₂ →ₗ[ℝ] (ℝ → ℝ) where
  toFun f x := - deriv (fun y ↦ f.1 (y, x)) x
  map_add' f g := by
    ext x
    have hf : DifferentiableAt ℝ (fun y ↦ f.1 (y, x)) x := (mem_burgersV₂.mp f.2) x x
    have hg : DifferentiableAt ℝ (fun y ↦ g.1 (y, x)) x := (mem_burgersV₂.mp g.2) x x
    have hsum : (fun y ↦ (f + g).1 (y, x)) =
        (fun y ↦ f.1 (y, x)) + (fun y ↦ g.1 (y, x)) := rfl
    rw [hsum, deriv_add hf hg]
    simp only [Pi.add_apply]
    ring
  map_smul' c f := by
    ext x
    have hsmul : (fun y ↦ (c • f).1 (y, x)) = c • (fun y ↦ f.1 (y, x)) := rfl
    rw [hsmul, deriv_const_smul_field]
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    ring

@[simp]
theorem burgersQuadLM_apply (f : burgersV₂) (x : ℝ) :
    burgersQuadLM f x = - deriv (fun y ↦ f.1 (y, x)) x := rfl

/-- Superdiagonal Carleman operator
$F_2(x; w) = -\overrightarrow{|}_{w=x}\frac{\partial}{\partial x}$ for Burgers' equation. -/
noncomputable def burgersF₂ :
    Matrix (Fin 1) (Fin 1 × Fin 1) (burgersV₂ →ₗ[ℝ] (ℝ → ℝ)) :=
  Matrix.of fun _ _ ↦ burgersQuadLM

@[simp]
theorem burgersF₂_apply (a : Fin 1) (p : Fin 1 × Fin 1) (f : burgersV₂) (x : ℝ) :
    burgersF₂ a p f x = - deriv (fun y ↦ f.1 (y, x)) x := rfl

/-- Alternative quadratic operator
$f \mapsto -\overrightarrow{|}_{w=x}\frac{\partial}{\partial w} f(x, w)$ on `burgersV₂Alt`. -/
noncomputable def burgersQuadAltLM : burgersV₂Alt →ₗ[ℝ] (ℝ → ℝ) where
  toFun f x := - deriv (fun w ↦ f.1 (x, w)) x
  map_add' f g := by
    ext x
    have hf : DifferentiableAt ℝ (fun w ↦ f.1 (x, w)) x := (mem_burgersV₂Alt.mp f.2) x x
    have hg : DifferentiableAt ℝ (fun w ↦ g.1 (x, w)) x := (mem_burgersV₂Alt.mp g.2) x x
    have hsum : (fun w ↦ (f + g).1 (x, w)) =
        (fun w ↦ f.1 (x, w)) + (fun w ↦ g.1 (x, w)) := rfl
    rw [hsum, deriv_add hf hg]
    simp only [Pi.add_apply]
    ring
  map_smul' c f := by
    ext x
    have hsmul : (fun w ↦ (c • f).1 (x, w)) = c • (fun w ↦ f.1 (x, w)) := rfl
    rw [hsmul, deriv_const_smul_field]
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    ring

/-- Alternative superdiagonal operator
$F_2^{\mathrm{alt}}(x; w) = -\overrightarrow{|}_{w=x}\frac{\partial}{\partial w}$ for Burgers'
equation. -/
noncomputable def burgersF₂Alt :
    Matrix (Fin 1) (Fin 1 × Fin 1) (burgersV₂Alt →ₗ[ℝ] (ℝ → ℝ)) :=
  Matrix.of fun _ _ ↦ burgersQuadAltLM

@[simp]
theorem burgersF₂Alt_apply (a : Fin 1) (p : Fin 1 × Fin 1) (f : burgersV₂Alt) (x : ℝ) :
    burgersF₂Alt a p f x = - deriv (fun w ↦ f.1 (x, w)) x := rfl

/-- Action of `burgersF₂` on a tensor product $u(x)v(w)$ yields $-u'(x)v(x)$. -/
theorem burgersF₂_mul_apply {u v : ℝ → ℝ} (hu : u ∈ burgersV₁) (hv : v ∈ burgersV₁) (x : ℝ) :
    burgersF₂ 0 (0, 0) ⟨fun p : ℝ × ℝ ↦ u p.1 * v p.2, burgersV₂_mul_mem hu hv⟩ x =
      - (deriv u x * v x) := by
  have hud : DifferentiableAt ℝ u x := (mem_burgersV₁.mp hu).differentiable (by decide) x
  simp [burgersF₂_apply, deriv_mul_const hud]

/-- Action of `burgersF₂Alt` on a tensor product $u(x)v(w)$ yields $-u(x)v'(x)$. -/
theorem burgersF₂Alt_mul_apply {u v : ℝ → ℝ} (hu : u ∈ burgersV₁) (hv : v ∈ burgersV₁) (x : ℝ) :
    burgersF₂Alt 0 (0, 0) ⟨fun p : ℝ × ℝ ↦ u p.1 * v p.2, burgersV₂Alt_mul_mem hu hv⟩ x =
      - (u x * deriv v x) := by
  have hvd : DifferentiableAt ℝ v x := (mem_burgersV₁.mp hv).differentiable (by decide) x
  simp [burgersF₂Alt_apply, deriv_const_mul _ hvd]

/-- Both `burgersF₂` and `burgersF₂Alt` produce $-u(x)\frac{\partial u(x)}{\partial x}$ on
the symmetric Kronecker product $u(x)u(w)$. -/
theorem burgersF₂_mul_self_eq_burgersF₂Alt_mul_self {u : ℝ → ℝ} (hu : u ∈ burgersV₁) (x : ℝ) :
    burgersF₂ 0 (0, 0) ⟨fun p : ℝ × ℝ ↦ u p.1 * u p.2, burgersV₂_mul_mem hu hu⟩ x =
      burgersF₂Alt 0 (0, 0) ⟨fun p : ℝ × ℝ ↦ u p.1 * u p.2, burgersV₂Alt_mul_mem hu hu⟩ x ∧
    burgersF₂ 0 (0, 0) ⟨fun p : ℝ × ℝ ↦ u p.1 * u p.2, burgersV₂_mul_mem hu hu⟩ x =
      - (u x * deriv u x) := by
  rw [burgersF₂_mul_apply hu hu x, burgersF₂Alt_mul_apply hu hu x]
  exact ⟨by ring, by ring⟩

/-- Non-uniqueness of $F_2$: `burgersF₂` and `burgersF₂Alt` differ on asymmetric products
$u(x)v(w)$ (witnessed by $u(x) = x$, $v(w) = 1$). -/
theorem burgersF₂_ne_burgersF₂Alt_on_asym :
    ∃ (u v : ℝ → ℝ) (hu : u ∈ burgersV₁) (hv : v ∈ burgersV₁) (x : ℝ),
      burgersF₂ 0 (0, 0) ⟨fun p : ℝ × ℝ ↦ u p.1 * v p.2, burgersV₂_mul_mem hu hv⟩ x ≠
        burgersF₂Alt 0 (0, 0) ⟨fun p : ℝ × ℝ ↦ u p.1 * v p.2, burgersV₂Alt_mul_mem hu hv⟩ x := by
  have hu : (id : ℝ → ℝ) ∈ burgersV₁ := mem_burgersV₁.mpr contDiff_id
  have hv : (fun _ : ℝ ↦ (1 : ℝ)) ∈ burgersV₁ := mem_burgersV₁.mpr contDiff_const
  refine ⟨id, (fun _ ↦ 1), hu, hv, 0, ?_⟩
  rw [burgersF₂_mul_apply hu hv 0, burgersF₂Alt_mul_apply hu hv 0]
  simp

/-- The Carleman operator sum recovers the exact right-hand side of viscous Burgers' equation:
$F_0(x) + F_1(x) u(x) + F_2(x; w)[u(x)u(w)] = \mu u''(x) - u(x)u'(x)$. -/
theorem burgers_pde_rhs_eq (μ : ℝ) (u : ℝ → Fin 1 → ℝ)
    (hu : (fun x ↦ u x 0) ∈ burgersV₁) (x : ℝ) :
    burgersF₀ x 0 +
      ∑ b : Fin 1, burgersF₁ μ 0 b
        (⟨fun y ↦ u y b, by fin_cases b; exact hu⟩ : burgersV₁) x +
      ∑ b : Fin 1, ∑ c : Fin 1,
        burgersF₂ 0 (b, c)
          (⟨fun p : ℝ × ℝ ↦ u p.1 b * u p.2 c,
            burgersV₂_mul_mem
              (f := fun y ↦ u y b) (g := fun y ↦ u y c)
              (by fin_cases b; exact hu) (by fin_cases c; exact hu)⟩ :
            burgersV₂) x =
      μ * iteratedDeriv 2 (fun y ↦ u y 0) x - u x 0 * deriv (fun y ↦ u y 0) x := by
  simp only [Fin.sum_univ_one, Fin.isValue, burgersF₀_apply, burgersF₁_apply, zero_add]
  have h2 := burgersF₂_mul_self_eq_burgersF₂Alt_mul_self hu x
  change _ + burgersF₂ 0 (0, 0) ⟨fun p : ℝ × ℝ ↦ u p.1 0 * u p.2 0, _⟩ x = _
  rw [h2.2]
  ring

/-! ### Explicit Tridiagonal Burgers Operators and Infinite Carleman System -/

/-- For Burgers' equation, the subdiagonal Carleman operator $A_{r}^{r+1}$ vanishes identically. -/
@[simp]
theorem burgers_pdeSubOp_eq_zero (r : ℕ)
    (Φ : (Fin r → ℝ) → (Fin r → Fin 1) → ℝ)
    (χ : Fin (r + 1) → ℝ) (α : Fin (r + 1) → Fin 1) :
    pdeSubOp burgersF₀ r Φ χ α = 0 := by
  simp [burgersF₀]

/-- Explicit form of the diagonal Burgers operator
$A_{r+1}^{r+1}(\mathbfcal{X}_{r+1}) = \mu \sum_{\nu=0}^r \frac{\partial^2}{\partial x_\nu^2}$
when every coordinate slice lies in `burgersV₁`. -/
theorem burgers_pdeDiagOp_apply (μ : ℝ) (r : ℕ)
    (Φ : (Fin (r + 1) → ℝ) → (Fin (r + 1) → Fin 1) → ℝ)
    (χ : Fin (r + 1) → ℝ) (α : Fin (r + 1) → Fin 1)
    (hmem : ∀ ν : Fin (r + 1), (fun y ↦ Φ (Function.update χ ν y) α) ∈ burgersV₁) :
    pdeDiagOp (burgersF₁ μ) r Φ χ α =
      μ * ∑ ν : Fin (r + 1), iteratedDeriv 2 (fun y ↦ Φ (Function.update χ ν y) α) (χ ν) := by
  have hmem' : ∀ (ν : Fin (r + 1)) (b : Fin 1),
      (fun y ↦ Φ (Function.update χ ν y) (Function.update α ν b)) ∈ burgersV₁ := by
    intro ν b
    have hb : b = α ν := Subsingleton.elim _ _
    have hupd : Function.update α ν b = α := by rw [hb, Function.update_eq_self]
    simpa [hupd] using hmem ν
  rw [pdeDiagOp_apply_of_mem (burgersF₁ μ) r Φ χ α hmem', Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [Fin.sum_univ_one]
  have h0 : Function.update α ν 0 = α := by
    rw [show (0 : Fin 1) = α ν from Subsingleton.elim _ _, Function.update_eq_self]
  simp [burgersF₁_apply, h0]

/-- Explicit form of the superdiagonal Burgers operator
$A_{r+2}^{r+1}(\mathbfcal{X}_{r+1}; x_{r+2}) =
-\sum_{\nu=0}^r \overrightarrow{|}_{w_r = x_\nu}\frac{\partial}{\partial x_\nu}
\overrightarrow{|}_{x_j = x_{j-1}\,\forall\, j \ge \nu+2}
\overrightarrow{|}_{x_{\nu+1} = w_r}$
when every contracted slice lies in `burgersV₂`. -/
theorem burgers_pdeSuperOp_apply (r : ℕ)
    (Ψ : (Fin (r + 2) → ℝ) → (Fin (r + 2) → Fin 1) → ℝ)
    (χ : Fin (r + 1) → ℝ) (α : Fin (r + 1) → Fin 1)
    (hmem : ∀ ν : Fin (r + 1),
      (fun p : ℝ × ℝ ↦ Ψ (Fin.insertNth ν.succ p.2 (Function.update χ ν p.1)) 0) ∈ burgersV₂) :
    pdeSuperOp burgersF₂ r Ψ χ α =
      - ∑ ν : Fin (r + 1),
          deriv (fun y ↦ Ψ (Fin.insertNth ν.succ (χ ν) (Function.update χ ν y)) 0) (χ ν) := by
  have hmem' : ∀ (ν : Fin (r + 1)) (b c : Fin 1),
      (fun p : ℝ × ℝ ↦
        Ψ (Fin.insertNth ν.succ p.2 (Function.update χ ν p.1))
          (Fin.insertNth ν.succ c (Function.update α ν b))) ∈ burgersV₂ := by
    intro ν b c
    have hidx : Fin.insertNth ν.succ c (Function.update α ν b) = (0 : Fin (r + 2) → Fin 1) :=
      Subsingleton.elim _ _
    simpa [hidx] using hmem ν
  rw [pdeSuperOp_apply_of_mem burgersF₂ r Ψ χ α hmem', ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  simp only [Fin.sum_univ_one, burgersF₂_apply]
  have hidx : Fin.insertNth ν.succ (0 : Fin 1) (Function.update α ν 0) =
      (0 : Fin (r + 2) → Fin 1) := Subsingleton.elim _ _
  simp [hidx]

/-- Infinite tridiagonal PDE Carleman system for any $C^2$-in-space solution `u` of Burgers'
equation $\frac{\partial u}{\partial t} = \mu \frac{\partial^2 u}{\partial x^2} -
u \frac{\partial u}{\partial x}$. -/
theorem burgers_carleman_infinite_system (μ : ℝ) (u : ℝ → ℝ → Fin 1 → ℝ)
    (ut : ℝ → Fin 1 → ℝ) (t : ℝ)
    (hu_mem : (fun x ↦ u x t 0) ∈ burgersV₁)
    (hu_deriv : ∀ x a, HasDerivAt (fun s ↦ u x s a) (ut x a) t)
    (hpde : ∀ x, ut x 0 =
      μ * iteratedDeriv 2 (fun y ↦ u y t 0) x - u x t 0 * deriv (fun y ↦ u y t 0) x)
    (r : ℕ) (χ : Fin (r + 1) → ℝ) (α : Fin (r + 1) → Fin 1) :
    HasDerivAt (fun s ↦ contKroneckerPowerT 1 u (r + 1) χ s α)
      (pdeSubOp burgersF₀ r (contKroneckerPower 1 (fun x ↦ u x t) r) χ α +
        pdeDiagOp (burgersF₁ μ) r (contKroneckerPower 1 (fun x ↦ u x t) (r + 1)) χ α +
        pdeSuperOp burgersF₂ r (contKroneckerPower 1 (fun x ↦ u x t) (r + 2)) χ α) t := by
  refine pde_carleman_infinite_system (fun _ hf _ hg ↦ burgersV₂_mul_mem hf hg)
    burgersF₀ (burgersF₁ μ) burgersF₂
    u ut t (fun a ↦ by fin_cases a; exact hu_mem) hu_deriv (fun x a ↦ ?_) r χ α
  fin_cases a
  change ut x 0 =
    burgersF₀ x 0 +
      ∑ b : Fin 1, burgersF₁ μ 0 b
        (⟨fun y ↦ u y t b, by fin_cases b; exact hu_mem⟩ : burgersV₁) x +
      ∑ b : Fin 1, ∑ c : Fin 1,
        burgersF₂ 0 (b, c)
          (⟨fun p : ℝ × ℝ ↦ u p.1 t b * u p.2 t c,
            burgersV₂_mul_mem
              (f := fun y ↦ u y t b) (g := fun y ↦ u y t c)
              (by fin_cases b; exact hu_mem) (by fin_cases c; exact hu_mem)⟩ :
            burgersV₂) x
  rw [hpde x]
  exact (burgers_pde_rhs_eq μ (fun y ↦ u y t) hu_mem x).symm

/-! ### Inviscid Burgers ($\mu = 0$): Nilpotency and Explicit Taylor Expansion -/

/-- Pure-calculus single superdiagonal step for inviscid Burgers' equation without projection
choices. -/
noncomputable def inviscidBurgersStep (r : ℕ)
    (Ψ : (Fin (r + 2) → ℝ) → (Fin (r + 2) → Fin 1) → ℝ) :
    (Fin (r + 1) → ℝ) → (Fin (r + 1) → Fin 1) → ℝ :=
  fun χ _ ↦ - ∑ ν : Fin (r + 1),
    deriv (fun y ↦ Ψ (Fin.insertNth ν.succ (χ ν) (Function.update χ ν y)) 0) (χ ν)

/-- `d`-fold iteration of `inviscidBurgersStep` mapping level `r + d + 1` down to level `r + 1`.
-/
noncomputable def inviscidBurgersIter :
    ∀ (r d : ℕ),
      ((Fin (r + d + 1) → ℝ) → (Fin (r + d + 1) → Fin 1) → ℝ) →
      ((Fin (r + 1) → ℝ) → (Fin (r + 1) → Fin 1) → ℝ)
  | _, 0, Φ => Φ
  | r, d + 1, Φ => inviscidBurgersIter r d (inviscidBurgersStep (r + d) Φ)

private theorem contDiff_inviscidBurgersStep_aux {r : ℕ} {f : (Fin (r + 2) → ℝ) → ℝ}
    (hf : ContDiff ℝ ⊤ f) (ν : Fin (r + 1)) :
    ContDiff ℝ ⊤ (fun χ : Fin (r + 1) → ℝ ↦
      deriv (fun y : ℝ ↦ f (Fin.insertNth ν.succ (χ ν) (Function.update χ ν y))) (χ ν)) := by
  let L : (Fin (r + 1) → ℝ) × ℝ →ₗ[ℝ] (Fin (r + 2) → ℝ) :=
    { toFun := fun p ↦ Fin.insertNth ν.succ (p.1 ν) (Function.update p.1 ν p.2)
      map_add' := fun p q ↦ by
        ext k
        rcases eq_or_ne k ν.succ with rfl | hne
        · simp only [Pi.add_apply, Prod.fst_add, Fin.insertNth_apply_same]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
          simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, Fin.insertNth_apply_succAbove]
          rcases eq_or_ne j ν with rfl | hjn
          · simp
          · simp [hjn]
      map_smul' := fun c p ↦ by
        ext k
        rcases eq_or_ne k ν.succ with rfl | hne
        · simp only [Pi.smul_apply, Prod.smul_fst, RingHom.id_apply, Fin.insertNth_apply_same]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
          simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply,
            Fin.insertNth_apply_succAbove]
          rcases eq_or_ne j ν with rfl | hjn
          · simp
          · simp [hjn] }
  let g : (Fin (r + 1) → ℝ) × ℝ → ℝ := fun p ↦ f (L.toContinuousLinearMap p)
  have hg : ContDiff ℝ ⊤ g := hf.comp L.toContinuousLinearMap.contDiff
  have hderiv_eq : ∀ χ : Fin (r + 1) → ℝ,
      deriv (fun y : ℝ ↦ f (Fin.insertNth ν.succ (χ ν) (Function.update χ ν y))) (χ ν) =
        fderiv ℝ g (χ, χ ν) (0, 1) := by
    intro χ
    have hpt : HasDerivAt (fun y : ℝ ↦ (χ, y)) ((0 : Fin (r + 1) → ℝ), (1 : ℝ)) (χ ν) :=
      (hasDerivAt_const (χ ν) χ).prodMk (hasDerivAt_id (χ ν))
    have hcomp := (hg.differentiable (by decide)).differentiableAt.hasFDerivAt.comp_hasDerivAt
      (χ ν) hpt
    exact hcomp.deriv
  simp_rw [hderiv_eq]
  have hfderiv : ContDiff ℝ ⊤ (fderiv ℝ g) := hg.fderiv_right (le_refl ⊤)
  have hdiag : ContDiff ℝ ⊤ (fun χ : Fin (r + 1) → ℝ ↦ (χ, χ ν)) :=
    contDiff_id.prodMk (ContinuousLinearMap.proj (R := ℝ) (ι := Fin (r + 1))
      (φ := fun _ ↦ ℝ) ν |>.contDiff)
  exact ((hfderiv.comp hdiag).clm_apply contDiff_const)

private theorem contDiff_inviscidBurgersStep {r : ℕ}
    {Ψ : (Fin (r + 2) → ℝ) → (Fin (r + 2) → Fin 1) → ℝ}
    (hΨ : ContDiff ℝ ⊤ (fun χ ↦ Ψ χ 0)) :
    ContDiff ℝ ⊤ (fun χ ↦ inviscidBurgersStep r Ψ χ 0) := by
  change ContDiff ℝ ⊤ (fun χ ↦ - ∑ ν : Fin (r + 1),
    deriv (fun y ↦ Ψ (Fin.insertNth ν.succ (χ ν) (Function.update χ ν y)) 0) (χ ν))
  exact (ContDiff.sum fun ν _ ↦ contDiff_inviscidBurgersStep_aux hΨ ν).neg

private theorem burgers_pdeSuperOp_eq_inviscidBurgersStep {r : ℕ}
    {Ψ : (Fin (r + 2) → ℝ) → (Fin (r + 2) → Fin 1) → ℝ}
    (hΨ : ContDiff ℝ ⊤ (fun χ ↦ Ψ χ 0))
    (χ : Fin (r + 1) → ℝ) (α : Fin (r + 1) → Fin 1) :
    pdeSuperOp burgersF₂ r Ψ χ α = inviscidBurgersStep r Ψ χ α := by
  have hα : α = 0 := Subsingleton.elim _ _
  subst hα
  refine burgers_pdeSuperOp_apply r Ψ χ 0 fun ν x w ↦ ?_
  have hline : ContDiff ℝ ⊤ (fun y : ℝ ↦
      Ψ (Fin.insertNth ν.succ w (Function.update χ ν y)) 0) := by
    let L : ℝ →ₗ[ℝ] (Fin (r + 2) → ℝ) :=
      { toFun := fun y ↦ Fin.insertNth ν.succ 0 (Function.update 0 ν y)
        map_add' := fun y₁ y₂ ↦ by
          ext k
          rcases eq_or_ne k ν.succ with rfl | hne
          · simp only [Pi.add_apply, Fin.insertNth_apply_same, add_zero]
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
            simp only [Pi.add_apply, Fin.insertNth_apply_succAbove]
            rcases eq_or_ne j ν with rfl | hjn
            · simp
            · simp [hjn]
        map_smul' := fun c y ↦ by
          ext k
          rcases eq_or_ne k ν.succ with rfl | hne
          · simp only [Pi.smul_apply, RingHom.id_apply, Fin.insertNth_apply_same, smul_zero]
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
            simp only [Pi.smul_apply, RingHom.id_apply, Fin.insertNth_apply_succAbove]
            rcases eq_or_ne j ν with rfl | hjn
            · simp
            · simp [hjn] }
    have hfun : ∀ y : ℝ, Fin.insertNth ν.succ w (Function.update χ ν y) =
        L.toContinuousLinearMap y +
          Fin.insertNth ν.succ w (Function.update χ ν 0) := by
      intro y
      ext k
      rcases eq_or_ne k ν.succ with rfl | hne
      · simp only [LinearMap.coe_toContinuousLinearMap', L, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.add_apply, Fin.insertNth_apply_same, zero_add]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
        simp only [LinearMap.coe_toContinuousLinearMap', L, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.add_apply, Fin.insertNth_apply_succAbove]
        rcases eq_or_ne j ν with rfl | hjn
        · simp
        · simp [hjn]
    have hcomp : (fun y : ℝ ↦ Ψ (Fin.insertNth ν.succ w (Function.update χ ν y)) 0) =
        fun y : ℝ ↦ Ψ (L.toContinuousLinearMap y +
          Fin.insertNth ν.succ w (Function.update χ ν 0)) 0 :=
      funext fun y ↦ by rw [hfun y]
    rw [hcomp]
    exact hΨ.comp (L.toContinuousLinearMap.contDiff.add contDiff_const)
  exact (hline.differentiable (by decide)).differentiableAt

private theorem iteratedSuperOp_succ_eq (r d : ℕ)
    (Φ : (Fin (r + (d + 1) + 1) → ℝ) → (Fin (r + (d + 1) + 1) → Fin 1) → ℝ) :
    iteratedSuperOp burgersF₂ r (d + 1) Φ =
      iteratedSuperOp burgersF₂ r d (pdeSuperOp burgersF₂ (r + d) Φ) := rfl

/-- On $C^\infty$ initial functions (and hence on all smooth `r + d + 1`-point fields),
`iteratedSuperOp burgersF₂` coincides with the pure-calculus iteration `inviscidBurgersIter`,
independent of any submodule complement choice. -/
theorem iteratedSuperOp_burgersF₂_eq_inviscidBurgersIter :
    ∀ (r d : ℕ) (Φ : (Fin (r + d + 1) → ℝ) → (Fin (r + d + 1) → Fin 1) → ℝ),
      ContDiff ℝ ⊤ (fun χ ↦ Φ χ 0) →
      iteratedSuperOp burgersF₂ r d Φ = inviscidBurgersIter r d Φ
  | _, 0, _, _ => rfl
  | r, d + 1, Φ, hΦ => by
    have hstep : pdeSuperOp burgersF₂ (r + d) Φ = inviscidBurgersStep (r + d) Φ := by
      ext χ α
      exact burgers_pdeSuperOp_eq_inviscidBurgersStep hΦ χ α
    rw [iteratedSuperOp_succ_eq, inviscidBurgersIter, hstep]
    exact iteratedSuperOp_burgersF₂_eq_inviscidBurgersIter r d
      (inviscidBurgersStep (r + d) Φ) (contDiff_inviscidBurgersStep hΦ)

private theorem contDiff_cast_fin {m n : ℕ} (h : m = n)
    {Φ : (Fin m → ℝ) → (Fin m → Fin 1) → ℝ}
    (hΦ : ContDiff ℝ ⊤ (fun χ ↦ Φ χ 0)) :
    ContDiff ℝ ⊤ (fun χ ↦ (h ▸ Φ) χ 0) := by
  subst h
  exact hΦ

/-- Nilpotency of the truncated Carleman operator for inviscid Burgers' equation ($\mu = 0$). -/
theorem burgersOp_inviscid_nilpotent (N : ℕ) :
    IsNilpotent (pdeCarlemanOp burgersF₀ (burgersF₁ 0) burgersF₂ N) :=
  pdeCarlemanOp_nilpotent_of_eq_zero burgersF₂ N rfl burgersF₁_zero

/-- Explicit upper-triangular block exponential formula for inviscid Burgers' equation ($\mu = 0$),
matching Section 4.1 (`eq:ddv`) of `arXiv:2412.00014v1`. -/
theorem inviscidBurgersExp_apply_block (N : ℕ) (t : ℝ)
    (z : PdeCarlemanState ℝ 1 N) (i j : Fin N) :
    (IsNilpotent.exp (t • pdeCarlemanOp burgersF₀ (burgersF₁ 0) burgersF₂ N)
      (pdeSingleBlockState j (z j))) i =
      if hlt : j.1 < i.1 then 0
      else if _heq : j.1 = i.1 then z i
      else (t ^ (j.1 - i.1) / ((j.1 - i.1).factorial : ℝ)) •
        iteratedSuperOp burgersF₂ i.1 (j.1 - i.1)
          (fun χ α ↦ z j (χ ∘ Fin.cast (show j.1 + 1 = i.1 + (j.1 - i.1) + 1 by omega))
            (α ∘ Fin.cast (show j.1 + 1 = i.1 + (j.1 - i.1) + 1 by omega))) :=
  pdeCarlemanNilpotentExp_apply_block burgersF₂ N rfl burgersF₁_zero t z i j

/-- Formal truncated Carleman solution at level 1 for inviscid Burgers' equation ($\mu = 0$),
expressed as a finite Taylor series in `t`. -/
theorem inviscidBurgersSol_level_one (N : ℕ) (hN : 1 ≤ N) (u₀ : ℝ → ℝ)
    (hu₀ : ContDiff ℝ ⊤ u₀) (t x₁ : ℝ) :
    (IsNilpotent.exp (t • pdeCarlemanOp burgersF₀ (burgersF₁ 0) burgersF₂ N)
      (pdeCarlemanInit (fun x _ ↦ u₀ x) N)) ⟨0, hN⟩ (fun _ ↦ x₁) 0 =
      u₀ x₁ + ∑ j ∈ Finset.Ico 1 N,
        (t ^ j / (j.factorial : ℝ)) *
          inviscidBurgersIter 0 j
            (congrArg (· + 1) (Nat.zero_add j).symm ▸
              contKroneckerPower 1 (fun x _ ↦ u₀ x) (j + 1))
            (fun _ ↦ x₁) 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  rw [pdeCarlemanNilpotentExp_apply (F₀ := burgersF₀) burgersF₂ (m + 1) rfl burgersF₁_zero]
  simp only [Finset.sum_apply]
  rw [Fin.sum_univ_succ]
  congr 1
  · simp [pdeCarlemanInit_apply]
  · have hsum : (∑ k : Fin m,
        (if hlt : (k.succ : ℕ) < 0 then 0
          else if _heq : (k.succ : ℕ) = 0 then
            pdeCarlemanInit (fun x _ ↦ u₀ x) (m + 1) ⟨0, hN⟩
          else (t ^ ((k.succ : ℕ) - 0) / (((k.succ : ℕ) - 0).factorial : ℝ)) •
            iteratedSuperOp burgersF₂ 0 ((k.succ : ℕ) - 0)
              (fun χ α ↦ pdeCarlemanInit (fun x _ ↦ u₀ x) (m + 1) k.succ
                (χ ∘ Fin.cast (show (k.succ : ℕ) + 1 = 0 + ((k.succ : ℕ) - 0) + 1 by omega))
                (α ∘ Fin.cast (show (k.succ : ℕ) + 1 = 0 + ((k.succ : ℕ) - 0) + 1 by omega))))
        (fun _ ↦ x₁) 0) =
        ∑ k : Fin m,
          (t ^ (k.1 + 1) / ((k.1 + 1).factorial : ℝ)) *
            inviscidBurgersIter 0 (k.1 + 1)
              (congrArg (· + 1) (Nat.zero_add (k.1 + 1)).symm ▸
                contKroneckerPower 1 (fun x _ ↦ u₀ x) (k.1 + 2)) (fun _ ↦ x₁) 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hne0 : (k.succ : ℕ) ≠ 0 := Nat.succ_ne_zero k.1
      have hnotlt : ¬ ((k.succ : ℕ) < 0) := Nat.not_lt_zero _
      simp only [hnotlt, ↓reduceDIte, hne0, Nat.sub_zero, Pi.smul_apply, smul_eq_mul,
        pdeCarlemanInit_apply]
      have h0k : k.1 + 2 = 0 + (k.1 + 1) + 1 :=
        congrArg (· + 1) (Nat.zero_add (k.1 + 1)).symm
      have hfn : (fun χ (α : Fin (0 + (k.1 + 1) + 1) → Fin 1) ↦
          contKroneckerPower 1 (fun x _ ↦ u₀ x) ((k.succ : ℕ) + 1)
            (χ ∘ Fin.cast (show (k.succ : ℕ) + 1 = 0 + (k.1 + 1) + 1 by
              simp only [Fin.val_succ]; omega))
            (α ∘ Fin.cast (show (k.succ : ℕ) + 1 = 0 + (k.1 + 1) + 1 by
              simp only [Fin.val_succ]; omega))) =
          (h0k ▸ contKroneckerPower 1 (fun x _ ↦ u₀ x) (k.1 + 2)) := by
        generalize 0 + (k.1 + 1) + 1 = n at h0k ⊢
        subst h0k
        ext χ α
        rfl
      have hΦ : ContDiff ℝ ⊤
          (fun χ : Fin (k.1 + 2) → ℝ ↦
            contKroneckerPower 1 (fun x _ ↦ u₀ x) (k.1 + 2) χ 0) := by
        have hprod : ContDiff ℝ ⊤
            (∏ i : Fin (k.1 + 2), fun χ : Fin (k.1 + 2) → ℝ ↦ u₀ (χ i)) :=
          Finset.prod_induction _ (fun g ↦ ContDiff ℝ ⊤ g)
            (fun _ _ ha hb ↦ ha.mul hb) contDiff_const fun i _ ↦
            hu₀.comp (ContinuousLinearMap.proj (R := ℝ) (ι := Fin (k.1 + 2))
              (φ := fun _ ↦ ℝ) i |>.contDiff)
        have hfun : (fun χ : Fin (k.1 + 2) → ℝ ↦
            contKroneckerPower 1 (fun x _ ↦ u₀ x) (k.1 + 2) χ 0) =
            (∏ i : Fin (k.1 + 2), fun χ : Fin (k.1 + 2) → ℝ ↦ u₀ (χ i)) := by
          ext χ
          simp [contKroneckerPower_def, Finset.prod_apply]
        rw [hfun]
        exact hprod
      have hiter := iteratedSuperOp_burgersF₂_eq_inviscidBurgersIter 0 (k.1 + 1)
        (h0k ▸ contKroneckerPower 1 (fun x _ ↦ u₀ x) (k.1 + 2))
        (contDiff_cast_fin h0k hΦ)
      have hstep_eq :
          iteratedSuperOp burgersF₂ 0 (k.1 + 1)
            (fun χ α ↦ contKroneckerPower 1 (fun x _ ↦ u₀ x) ((k.succ : ℕ) + 1)
              (χ ∘ Fin.cast (show (k.succ : ℕ) + 1 = 0 + ((k.succ : ℕ) - 0) + 1 by omega))
              (α ∘ Fin.cast (show (k.succ : ℕ) + 1 = 0 + ((k.succ : ℕ) - 0) + 1 by omega))) =
          inviscidBurgersIter 0 (k.1 + 1)
            (h0k ▸ contKroneckerPower 1 (fun x _ ↦ u₀ x) (k.1 + 2)) := by
        convert hiter using 1
        exact congrArg (iteratedSuperOp burgersF₂ 0 (k.1 + 1)) hfn
      exact congrArg (fun F ↦ (t ^ (k.1 + 1) / ((k.1 + 1).factorial : ℝ)) *
        F (fun _ ↦ x₁) 0) hstep_eq
    rw [hsum, Finset.sum_Ico_eq_sum_range, Nat.succ_sub_one,
      Fin.sum_univ_eq_sum_range (fun j ↦
        (t ^ (j + 1) / ((j + 1).factorial : ℝ)) *
          inviscidBurgersIter 0 (j + 1)
            (congrArg (· + 1) (Nat.zero_add (j + 1)).symm ▸
              contKroneckerPower 1 (fun x _ ↦ u₀ x) (j + 2)) (fun _ ↦ x₁) 0)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    · rw [Nat.add_comm j 1]
    · refine congrArg (fun F : (Fin 1 → ℝ) → (Fin 1 → Fin 1) → ℝ ↦ F (fun _ ↦ x₁) 0) ?_
      generalize hb : 1 + j = b
      have hab : j + 1 = b := by omega
      subst hab
      rfl

/-- Explicit order-2 ($N = 2$) Taylor expansion for inviscid Burgers' equation:
$u_2(x_1, t) = u_0(x_1) - t\, u_0(x_1)\, u_0'(x_1)$. -/
theorem inviscidBurgersSol_level_one_order_two (u₀ : ℝ → ℝ) (hu₀ : ContDiff ℝ ⊤ u₀)
    (t x₁ : ℝ) :
    (IsNilpotent.exp (t • pdeCarlemanOp burgersF₀ (burgersF₁ 0) burgersF₂ 2)
      (pdeCarlemanInit (fun x _ ↦ u₀ x) 2)) ⟨0, by decide⟩ (fun _ ↦ x₁) 0 =
      u₀ x₁ - t * (u₀ x₁ * deriv u₀ x₁) := by
  rw [inviscidBurgersSol_level_one 2 (by decide) u₀ hu₀ t x₁]
  have hico : Finset.Ico 1 2 = {1} := by decide
  rw [hico, Finset.sum_singleton, inviscidBurgersIter, inviscidBurgersIter, inviscidBurgersStep,
    Fin.sum_univ_succ]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Nat.factorial_one, Nat.cast_one,
    pow_one, div_one]
  have hprod : (fun y : ℝ ↦ contKroneckerPower 1 (fun x _ ↦ u₀ x) 2
      (Fin.insertNth (0 : Fin 1).succ x₁ (Function.update (fun _ : Fin 1 ↦ x₁) 0 y)) 0) =
      fun y : ℝ ↦ u₀ y * u₀ x₁ := by
    ext y
    rw [contKroneckerPower_two]
    simp [Fin.insertNth]
  rw [hprod, deriv_mul_const ((hu₀.differentiable (by decide)) x₁)]
  ring

/-- Non-vacuity witness for Burgers' equation Carleman linearization: $u_0(x) = \sin x$ lies in
`burgersV₁` and produces the exact order-2 inviscid Burgers expansion $\sin x - t \sin x \cos x$.
-/
theorem burgers_carleman_nonvacuity_witness (t x : ℝ) :
    Real.sin ∈ burgersV₁ ∧
    (IsNilpotent.exp (t • pdeCarlemanOp burgersF₀ (burgersF₁ 0) burgersF₂ 2)
      (pdeCarlemanInit (fun y _ ↦ Real.sin y) 2)) ⟨0, by decide⟩ (fun _ ↦ x) 0 =
      Real.sin x - t * (Real.sin x * Real.cos x) := by
  refine ⟨mem_burgersV₁.mpr Real.contDiff_sin, ?_⟩
  rw [inviscidBurgersSol_level_one_order_two Real.sin Real.contDiff_sin t x, Real.deriv_sin]

end Papers.arxiv_2412_00014
