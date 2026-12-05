module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurij Salmaniw, Alexander P Browning,
   "Structural identifiability of linear-in-parameter parabolic PDEs through auxiliary elliptic
   operators", arXiv:2411.17553, https://arxiv.org/abs/2411.17553. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17553.GeneralFramework

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unified 1D Interval Geometry, Boundary Bridges, and Parabolic Maximum Principle

This module provides the shared one-dimensional spatial interval, boundary, outward/co-oriented
normal, parameter, and profile-lifting carriers together with boundary bridges, global $C^2$
kernel extensions, and classical 1D linear parabolic uniqueness under standard Lean axioms:

1. **Unified 1D spatial and parameter carriers**: `openInterval1D`, `boundary1D`,
   `outwardNormal1D`, `coOrientedNormal1D`, `param1D`, `lift1D`, and `unlift1D`.
2. **Operator and boundary bridges**: `ellipticOp_param1D_lift1D`, `dirichletBC_lift1D_iff`,
   `neumannBC_lift1D_iff`, `robinBC_outward_lift1D_iff`, `robinBC_coOriented_lift1D_iff`, and
   `periodicBC_lift1D_iff`.
3. **1D parabolic construction, $C^2$ extension, and maximum-principle uniqueness**:
   `interval1D_isLinearParabolicSol_sep`, `memEllipticKer_openInterval1D_eqOn_contDiff`, and
   `eq_of_isLinearParabolicSol_interval1D` for Dirichlet, outward Neumann, and outward Robin
   ($\sigma \ge 0$) boundary conditions with diffusivity $d > 0$.

## Main declarations

* `Papers.«arxiv-2411.17553».openInterval1D`, `Papers.«arxiv-2411.17553».boundary1D`,
  `Papers.«arxiv-2411.17553».outwardNormal1D`, `Papers.«arxiv-2411.17553».coOrientedNormal1D`,
  `Papers.«arxiv-2411.17553».param1D`, `Papers.«arxiv-2411.17553».lift1D`,
  `Papers.«arxiv-2411.17553».unlift1D`.
* `Papers.«arxiv-2411.17553».ellipticOp_param1D_lift1D`,
  `Papers.«arxiv-2411.17553».dirichletBC_lift1D_iff`,
  `Papers.«arxiv-2411.17553».neumannBC_lift1D_iff`,
  `Papers.«arxiv-2411.17553».robinBC_outward_lift1D_iff`,
  `Papers.«arxiv-2411.17553».robinBC_coOriented_lift1D_iff`,
  `Papers.«arxiv-2411.17553».periodicBC_lift1D_iff`.
* `Papers.«arxiv-2411.17553».interval1D_isLinearParabolicSol_sep`,
  `Papers.«arxiv-2411.17553».memEllipticKer_openInterval1D_eqOn_contDiff`,
  `Papers.«arxiv-2411.17553».eq_of_isLinearParabolicSol_interval1D`.

## Source correspondence

Supports Sections 3.1--3.4, 4.1--4.2, and 5--6 of `arXiv:2411.17553`
(`main.tex`).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_17553

open InnerProductSpace Laplacian Filter
open scoped RealInnerProductSpace Gradient Topology

/-! ### Unified 1D Interval Geometry, Boundary Bridges, and Parabolic Maximum Principle -/

/-- Open 1D spatial interval $(0, \ell) \subseteq \mathbb{R}^1$ in `EuclideanSpace ℝ (Fin 1)`. -/
def openInterval1D (ℓ : ℝ) : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Ioo 0 ℓ}

theorem openInterval1D_def (ℓ : ℝ) :
    openInterval1D ℓ = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioo 0 ℓ} := by rfl

@[simp, grind =]
theorem mem_openInterval1D_iff {ℓ : ℝ} {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ openInterval1D ℓ ↔ x 0 ∈ Set.Ioo 0 ℓ := by exact Iff.rfl

/-- Openness of `openInterval1D ℓ`. -/
theorem isOpen_openInterval1D (ℓ : ℝ) : IsOpen (openInterval1D ℓ) := by
  rw [openInterval1D_def, show {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioo 0 ℓ} =
    euclideanFin1EquivReal ⁻¹' Set.Ioo 0 ℓ by ext x; simp]
  exact isOpen_Ioo.preimage euclideanFin1EquivReal.continuous

/-- Closure of `openInterval1D ℓ` for $\ell > 0$ equals $\{x \mid x_0 \in [0, \ell]\}$. -/
theorem closure_openInterval1D {ℓ : ℝ} (hℓ : 0 < ℓ) :
    closure (openInterval1D ℓ) = {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc 0 ℓ} := by
  have hpre :
      openInterval1D ℓ = euclideanFin1EquivReal.toContinuousLinearEquiv ⁻¹' Set.Ioo 0 ℓ := by
    ext x
    simp [openInterval1D]
  rw [hpre, ← ContinuousLinearEquiv.preimage_closure, closure_Ioo hℓ.ne]
  ext x
  simp

/-- Two-point boundary $\{0, \ell\} \subseteq \mathbb{R}^1$ of $(0, \ell)$. -/
def boundary1D (ℓ : ℝ) : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 = 0 ∨ x 0 = ℓ}

theorem boundary1D_def (ℓ : ℝ) :
    boundary1D ℓ = {x : EuclideanSpace ℝ (Fin 1) | x 0 = 0 ∨ x 0 = ℓ} := by rfl

@[simp, grind =]
theorem mem_boundary1D_iff {ℓ : ℝ} {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ boundary1D ℓ ↔ x 0 = 0 ∨ x 0 = ℓ := by exact Iff.rfl

/-- Outward unit normal on $(0, \ell)$: $-e_0$ for $x_0 \le \ell / 2$ and $+e_0$ for
$x_0 > \ell / 2$. -/
def outwardNormal1D (ℓ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  if x 0 ≤ ℓ / 2 then -EuclideanSpace.single 0 1 else EuclideanSpace.single 0 1

theorem outwardNormal1D_def (ℓ : ℝ) :
    outwardNormal1D ℓ = fun x ↦
      if x 0 ≤ ℓ / 2 then -EuclideanSpace.single 0 1 else EuclideanSpace.single 0 1 := by rfl

@[simp, grind =]
theorem outwardNormal1D_apply (ℓ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    outwardNormal1D ℓ x =
      if x 0 ≤ ℓ / 2 then -EuclideanSpace.single 0 1 else EuclideanSpace.single 0 1 := by rfl

/-- Co-oriented unit vector field $+e_0$ along $(0, \ell)$. -/
def coOrientedNormal1D : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun _ ↦ EuclideanSpace.single 0 1

theorem coOrientedNormal1D_def :
    coOrientedNormal1D = fun _ : EuclideanSpace ℝ (Fin 1) ↦ EuclideanSpace.single 0 1 := by rfl

@[simp, grind =]
theorem coOrientedNormal1D_apply (x : EuclideanSpace ℝ (Fin 1)) :
    coOrientedNormal1D x = EuclideanSpace.single 0 1 := by rfl

/-- Canonical 1D parameter embedding $(d, b, c) \mapsto (d, b e_0, c)$. -/
def param1D (d b c : ℝ) : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
  (d, euclideanFin1EquivReal.symm b, c)

theorem param1D_def (d b c : ℝ) :
    param1D d b c = (d, euclideanFin1EquivReal.symm b, c) := by rfl

@[simp, grind =]
theorem param1D_fst (d b c : ℝ) : (param1D d b c).1 = d := by rfl

@[simp, grind =]
theorem param1D_drift_zero (d b c : ℝ) (i : Fin 1) : (param1D d b c).2.1 i = b :=
  euclideanFin1EquivReal_symm_apply b i

@[simp, grind =]
theorem param1D_growth (d b c : ℝ) : (param1D d b c).2.2 = c := by rfl

/-- Coordinatewise subtraction for `param1D`. -/
theorem param1D_sub (d₁ b₁ c₁ d₂ b₂ c₂ : ℝ) :
    param1D d₁ b₁ c₁ - param1D d₂ b₂ c₂ = param1D (d₁ - d₂) (b₁ - b₂) (c₁ - c₂) :=
  Prod.ext rfl (Prod.ext (euclideanFin1EquivReal.symm.map_sub b₁ b₂).symm rfl)

@[simp]
theorem param1D_inj {d₁ b₁ c₁ d₂ b₂ c₂ : ℝ} :
    param1D d₁ b₁ c₁ = param1D d₂ b₂ c₂ ↔ d₁ = d₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  refine ⟨fun h ↦ ⟨congrArg Prod.fst h, ?_, congrArg (fun p ↦ p.2.2) h⟩, ?_⟩
  · simpa using congrArg (fun p : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ ↦ p.2.1 0) h
  · rintro ⟨rfl, rfl, rfl⟩; rfl

/-- Scalar-to-1D-Euclidean profile lift $\varphi \mapsto (x \mapsto \varphi(x_0))$. -/
def lift1D (φ : ℝ → ℝ) : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ φ (x 0)

theorem lift1D_def (φ : ℝ → ℝ) :
    lift1D φ = fun x : EuclideanSpace ℝ (Fin 1) ↦ φ (x 0) := by rfl

@[simp, grind =]
theorem lift1D_apply (φ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    lift1D φ x = φ (x 0) := by rfl

/-- Unlifting map sending $\psi : \mathbb{R}^1 \to \mathbb{R}$ to $t \mapsto \psi(t e_0)$. -/
def unlift1D (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) (t : ℝ) : ℝ :=
  ψ (euclideanFin1EquivReal.symm t)

theorem unlift1D_def (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) :
    unlift1D ψ = fun t ↦ ψ (euclideanFin1EquivReal.symm t) := by rfl

@[simp, grind =]
theorem unlift1D_apply (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) (t : ℝ) :
    unlift1D ψ t = ψ (euclideanFin1EquivReal.symm t) := by rfl

theorem lift1D_unlift1D (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) : lift1D (unlift1D ψ) = ψ := by
  ext x
  rw [lift1D_apply, unlift1D_apply, ← euclideanFin1EquivReal_apply x,
    euclideanFin1EquivReal.symm_apply_apply]

theorem unlift1D_lift1D (φ : ℝ → ℝ) : unlift1D (lift1D φ) = φ := by
  ext t; simp

/-- Equivalence of $C^n$ regularity across `lift1D`. -/
theorem contDiff_lift1D_iff {n : WithTop ℕ∞} {φ : ℝ → ℝ} :
    ContDiff ℝ n (lift1D φ) ↔ ContDiff ℝ n φ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [show φ = lift1D φ ∘ euclideanFin1EquivReal.symm from funext fun _ ↦ by simp]
    exact h.comp euclideanFin1EquivReal.symm.contDiff
  · rw [show lift1D φ = φ ∘ euclideanFin1EquivReal from funext fun _ ↦ by simp]
    exact h.comp euclideanFin1EquivReal.contDiff

theorem contDiffOn_lift1D {n : WithTop ℕ∞} {φ : ℝ → ℝ} (hφ : ContDiff ℝ n φ)
    (Ω : Set (EuclideanSpace ℝ (Fin 1))) : ContDiffOn ℝ n (lift1D φ) Ω :=
  (contDiff_lift1D_iff.mpr hφ).contDiffOn

/-- Evaluation of `ellipticOp (param1D d b c) (lift1D φ)` via `SturmLiouville.advDiffOp1D`. -/
theorem ellipticOp_param1D_lift1D (d b c : ℝ) (φ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    ellipticOp (param1D d b c) (lift1D φ) x = SturmLiouville.advDiffOp1D d b c φ (x 0) := by
  rw [lift1D_def, ellipticOp_oneDim_eq_advDiffOp1D, param1D_fst, param1D_drift_zero,
    param1D_growth]

private lemma inner_grad_lift1D (φ : ℝ → ℝ) (x v : EuclideanSpace ℝ (Fin 1)) :
    ⟪∇ (lift1D φ) x, v⟫_ℝ = v 0 * deriv φ (x 0) := by
  let eL := euclideanFin1EquivReal.toContinuousLinearEquiv
  have hcomp : lift1D φ = φ ∘ eL :=
    funext fun y ↦ (congrArg φ (euclideanFin1EquivReal_apply y)).symm
  have heLv : (eL : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) v = v 0 • (1 : ℝ) := by
    change euclideanFin1EquivReal v = v 0 • (1 : ℝ); simp
  rw [real_inner_comm, inner_gradient_right, RCLike.conj_to_real, hcomp, eL.comp_right_fderiv,
    ContinuousLinearMap.comp_apply, show eL x = x 0 from euclideanFin1EquivReal_apply x,
    heLv, map_smul, smul_eq_mul]
  rfl

private lemma differentiableAt_lift1D_iff (φ : ℝ → ℝ) (r : ℝ) :
    DifferentiableAt ℝ (lift1D φ) (euclideanFin1EquivReal.symm r) ↔ DifferentiableAt ℝ φ r := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hcomp : φ = lift1D φ ∘ euclideanFin1EquivReal.symm := funext fun _ ↦ by simp
    rw [hcomp]
    exact h.comp r euclideanFin1EquivReal.symm.differentiableAt
  · have hcomp : lift1D φ = φ ∘ euclideanFin1EquivReal := funext fun _ ↦ by simp
    rw [hcomp]
    have h' : DifferentiableAt ℝ φ (euclideanFin1EquivReal (euclideanFin1EquivReal.symm r)) := by
      simpa using h
    exact h'.comp _ euclideanFin1EquivReal.differentiableAt

private lemma differentiableAt_lift1D_at (φ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    DifferentiableAt ℝ (lift1D φ) x ↔ DifferentiableAt ℝ φ (x 0) := by
  have hx_eq : x = euclideanFin1EquivReal.symm (x 0) := by
    rw [← euclideanFin1EquivReal_apply x, euclideanFin1EquivReal.symm_apply_apply]
  conv_lhs => rw [hx_eq]
  exact differentiableAt_lift1D_iff φ (x 0)

private lemma boundary1D_iff {ℓ : ℝ} {q : ℝ → Prop} :
    (∀ x ∈ boundary1D ℓ, q (x 0)) ↔ q 0 ∧ q ℓ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h0, hℓ⟩ x hx ↦ hx.elim (fun h ↦ h ▸ h0) (fun h ↦ h ▸ hℓ)⟩
  · simpa using h (euclideanFin1EquivReal.symm 0) (by simp)
  · simpa using h (euclideanFin1EquivReal.symm ℓ) (by simp)

/-- Homogeneous 1D Dirichlet BC bridge across `lift1D`. -/
theorem dirichletBC_lift1D_iff (ℓ : ℝ) (φ : ℝ → ℝ) :
    dirichletBC (boundary1D ℓ) (lift1D φ) ↔ φ 0 = 0 ∧ φ ℓ = 0 := by
  rw [dirichletBC_iff]; exact boundary1D_iff (q := fun r ↦ φ r = 0)

/-- Homogeneous 1D outward-normal Neumann BC bridge across `lift1D` for $\ell > 0$. -/
theorem neumannBC_lift1D_iff {ℓ : ℝ} (hℓ : 0 < ℓ) (φ : ℝ → ℝ) :
    neumannBC (boundary1D ℓ) (outwardNormal1D ℓ) (lift1D φ) ↔
      (DifferentiableAt ℝ φ 0 ∧ deriv φ 0 = 0) ∧
        (DifferentiableAt ℝ φ ℓ ∧ deriv φ ℓ = 0) := by
  rw [neumannBC_iff]
  have hneg1 : (-EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = -1 := by simp
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 1),
      (DifferentiableAt ℝ (lift1D φ) x ∧ ⟪∇ (lift1D φ) x, outwardNormal1D ℓ x⟫_ℝ = 0) ↔
        DifferentiableAt ℝ φ (x 0) ∧
          (if x 0 ≤ ℓ / 2 then -1 else 1) * deriv φ (x 0) = 0 := fun x ↦ by
    rw [differentiableAt_lift1D_at φ x, inner_grad_lift1D, outwardNormal1D_apply]
    split_ifs <;> simp [hneg1]
  simp_rw [hpt]
  rw [boundary1D_iff (q := fun r ↦ DifferentiableAt ℝ φ r ∧
      (if r ≤ ℓ / 2 then (-1 : ℝ) else 1) * deriv φ r = 0),
    ite_eq_left (by linarith : (0 : ℝ) ≤ ℓ / 2), ite_eq_right (by linarith : ¬ ℓ ≤ ℓ / 2)]
  exact ⟨fun ⟨⟨d0, h0⟩, ⟨dℓ, hℓ'⟩⟩ ↦ ⟨⟨d0, by linarith⟩, ⟨dℓ, by linarith⟩⟩,
    fun ⟨⟨d0, h0⟩, ⟨dℓ, hℓ'⟩⟩ ↦ ⟨⟨d0, by linarith⟩, ⟨dℓ, by linarith⟩⟩⟩

theorem neumannBC_lift1D_iff_of_diff {ℓ : ℝ} (hℓ : 0 < ℓ) {φ : ℝ → ℝ}
    (h0 : DifferentiableAt ℝ φ 0) (hℓd : DifferentiableAt ℝ φ ℓ) :
    neumannBC (boundary1D ℓ) (outwardNormal1D ℓ) (lift1D φ) ↔
      deriv φ 0 = 0 ∧ deriv φ ℓ = 0 := by
  rw [neumannBC_lift1D_iff hℓ]
  exact ⟨fun ⟨a, b⟩ ↦ ⟨a.2, b.2⟩, fun ⟨a, b⟩ ↦ ⟨⟨h0, a⟩, ⟨hℓd, b⟩⟩⟩

/-- Homogeneous 1D outward-normal Robin BC bridge across `lift1D` for $\ell > 0$. -/
theorem robinBC_outward_lift1D_iff {ℓ : ℝ} (hℓ : 0 < ℓ) (σ : ℝ) (φ : ℝ → ℝ) :
    robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ (lift1D φ) ↔
      ((σ ≠ 0 → DifferentiableAt ℝ φ 0) ∧ φ 0 - σ * deriv φ 0 = 0) ∧
        ((σ ≠ 0 → DifferentiableAt ℝ φ ℓ) ∧ φ ℓ + σ * deriv φ ℓ = 0) := by
  rw [robinBC_iff]
  have hneg1 : (-EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = -1 := by simp
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 1),
      ((σ ≠ 0 → DifferentiableAt ℝ (lift1D φ) x) ∧
        lift1D φ x + σ * ⟪∇ (lift1D φ) x, outwardNormal1D ℓ x⟫_ℝ = 0) ↔
        (σ ≠ 0 → DifferentiableAt ℝ φ (x 0)) ∧
          φ (x 0) + σ * ((if x 0 ≤ ℓ / 2 then -1 else 1) * deriv φ (x 0)) = 0 := fun x ↦ by
    rw [differentiableAt_lift1D_at φ x, lift1D_apply, inner_grad_lift1D, outwardNormal1D_apply]
    split_ifs <;> simp [hneg1]
  simp_rw [hpt]
  rw [boundary1D_iff (q := fun r ↦ (σ ≠ 0 → DifferentiableAt ℝ φ r) ∧
      φ r + σ * ((if r ≤ ℓ / 2 then (-1 : ℝ) else 1) * deriv φ r) = 0),
    ite_eq_left (by linarith : (0 : ℝ) ≤ ℓ / 2), ite_eq_right (by linarith : ¬ ℓ ≤ ℓ / 2)]
  exact ⟨fun ⟨⟨d0, h0⟩, ⟨dℓ, hℓ'⟩⟩ ↦ ⟨⟨d0, by linarith⟩, ⟨dℓ, by linarith⟩⟩,
    fun ⟨⟨d0, h0⟩, ⟨dℓ, hℓ'⟩⟩ ↦ ⟨⟨d0, by linarith⟩, ⟨dℓ, by linarith⟩⟩⟩

theorem robinBC_outward_lift1D_iff_of_diff {ℓ : ℝ} (hℓ : 0 < ℓ) (σ : ℝ) {φ : ℝ → ℝ}
    (h0 : DifferentiableAt ℝ φ 0) (hℓd : DifferentiableAt ℝ φ ℓ) :
    robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ (lift1D φ) ↔
      φ 0 - σ * deriv φ 0 = 0 ∧ φ ℓ + σ * deriv φ ℓ = 0 := by
  rw [robinBC_outward_lift1D_iff hℓ]
  exact ⟨fun ⟨a, b⟩ ↦ ⟨a.2, b.2⟩, fun ⟨a, b⟩ ↦ ⟨⟨fun _ ↦ h0, a⟩, ⟨fun _ ↦ hℓd, b⟩⟩⟩

/-- Homogeneous 1D co-oriented Robin BC bridge across `lift1D`. -/
theorem robinBC_coOriented_lift1D_iff {ℓ : ℝ} (σ : ℝ) (φ : ℝ → ℝ) :
    robinBC (boundary1D ℓ) coOrientedNormal1D σ (lift1D φ) ↔
      ((σ ≠ 0 → DifferentiableAt ℝ φ 0) ∧ φ 0 + σ * deriv φ 0 = 0) ∧
        ((σ ≠ 0 → DifferentiableAt ℝ φ ℓ) ∧ φ ℓ + σ * deriv φ ℓ = 0) := by
  rw [robinBC_iff]
  have hpos1 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1 := by simp
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 1),
      ((σ ≠ 0 → DifferentiableAt ℝ (lift1D φ) x) ∧
        lift1D φ x + σ * ⟪∇ (lift1D φ) x, coOrientedNormal1D x⟫_ℝ = 0) ↔
        (σ ≠ 0 → DifferentiableAt ℝ φ (x 0)) ∧ φ (x 0) + σ * deriv φ (x 0) = 0 := fun x ↦ by
    rw [differentiableAt_lift1D_at φ x, lift1D_apply, inner_grad_lift1D, coOrientedNormal1D_apply,
      hpos1, one_mul]
  simp_rw [hpt]
  exact boundary1D_iff (q := fun r ↦ (σ ≠ 0 → DifferentiableAt ℝ φ r) ∧ φ r + σ * deriv φ r = 0)

/-- Homogeneous 1D periodic BC bridge across `lift1D`. -/
theorem periodicBC_lift1D_iff (P : ℝ) (φ : ℝ → ℝ) :
    periodicBC (fun _ : Fin 1 ↦ P) (lift1D φ) ↔ Function.Periodic φ P := by
  rw [periodicBC_iff]
  refine ⟨fun h t ↦ by simpa using h 0 (euclideanFin1EquivReal.symm t), fun hper i x ↦ ?_⟩
  fin_cases i
  have h1 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) 0 = 1 := by simp
  change φ (x 0 + P * (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0) = φ (x 0)
  rw [h1, mul_one]; exact hper (x 0)

private lemma hasDerivAt_rexp_mul_gf (μ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (μ * s)) (μ * Real.exp (μ * t)) t :=
  (((hasDerivAt_id' t).const_mul μ).congr_deriv (mul_one μ)).exp.congr_deriv (mul_comm _ _)

/-- General separated 1D parabolic solution constructor for `IsLinearParabolicSol` on any spatial
set `Ω ⊆ ℝ¹`. -/
theorem interval1D_isLinearParabolicSol_sep {Ω : Set (EuclideanSpace ℝ (Fin 1))} {T : ℝ}
    {bc : (EuclideanSpace ℝ (Fin 1) → ℝ) → Prop} {d b c c₀ μ : ℝ} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hbc : ∀ a : ℝ, bc (lift1D (fun s ↦ a * (c₀ * φ s))))
    (hode : ∀ x ∈ Ω, SturmLiouville.advDiffOp1D d b c φ (x 0) = μ * φ (x 0)) :
    IsLinearParabolicSol Ω T bc (param1D d b c) (lift1D (fun s ↦ c₀ * φ s))
      (fun x t ↦ c₀ * Real.exp (μ * t) * φ (x 0)) := by
  rw [isLinearParabolicSol_iff]
  have hcont_u : Continuous (Function.uncurry fun (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) ↦
      c₀ * Real.exp (μ * t) * φ (x 0)) := by
    rw [show (Function.uncurry fun (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) ↦
        c₀ * Real.exp (μ * t) * φ (x 0)) =
        fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦
          c₀ * Real.exp (μ * q.2) * φ (euclideanFin1EquivReal q.1) from
        funext fun q ↦ by rw [Function.uncurry_apply_pair, euclideanFin1EquivReal_apply]]
    exact (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_snd))).mul
      (hφ.continuous.comp (euclideanFin1EquivReal.continuous.comp continuous_fst))
  have hslice_cd : ContDiff ℝ 2 (lift1D φ) := contDiff_lift1D_iff.mpr hφ
  refine ⟨hcont_u.continuousOn, fun t _ ↦ ⟨(continuous_const.mul hslice_cd.continuous).continuousOn,
      (hslice_cd.const_smul (c₀ * Real.exp (μ * t))).contDiffOn⟩,
    fun x hx t _ ↦ ?_, fun t _ ↦ ?_, fun _ _ ↦ ⟨by simp, ?_⟩⟩
  · have hsp : ellipticOp (param1D d b c) (fun y ↦ c₀ * Real.exp (μ * t) * φ (y 0)) x =
        c₀ * (μ * Real.exp (μ * t)) * φ (x 0) := by
      change ellipticOp (param1D d b c) (lift1D ((c₀ * Real.exp (μ * t)) • φ)) x = _
      rw [ellipticOp_param1D_lift1D, SturmLiouville.advDiffOp1D_fun_smul d b c _ hφ.contDiffAt,
        hode x hx]
      ring
    rw [hsp]
    exact ((hasDerivAt_rexp_mul_gf μ t).const_mul c₀).mul_const (φ (x 0))
  · have heq_fn : (fun x : EuclideanSpace ℝ (Fin 1) ↦ c₀ * Real.exp (μ * t) * φ (x 0)) =
        lift1D (fun s ↦ Real.exp (μ * t) * (c₀ * φ s)) := by
      ext x; simp only [lift1D_apply]; ring
    rw [heq_fn]
    exact hbc (Real.exp (μ * t))
  · exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul c₀).mul
      continuous_const).continuousAt.continuousWithinAt

/-- Derivative agreement at $0$ for functions coinciding on $[0, \ell]$ ($\ell > 0$). -/
theorem deriv_eq_of_eqOn_Icc_left {ℓ : ℝ} (hℓ : 0 < ℓ) {φ g : ℝ → ℝ}
    (heq : Set.EqOn φ g (Set.Icc 0 ℓ)) (hφ : DifferentiableAt ℝ φ 0)
    (hg : DifferentiableAt ℝ g 0) : deriv φ 0 = deriv g 0 := by
  have h1 : HasDerivWithinAt φ (deriv φ 0) (Set.Icc 0 ℓ) 0 := hφ.hasDerivAt.hasDerivWithinAt
  have h2 : HasDerivWithinAt φ (deriv g 0) (Set.Icc 0 ℓ) 0 :=
    hg.hasDerivAt.hasDerivWithinAt.congr (fun y hy ↦ heq hy) (heq ⟨le_rfl, hℓ.le⟩)
  have hu := uniqueDiffOn_Icc hℓ 0 ⟨le_rfl, hℓ.le⟩
  exact (h1.derivWithin hu).symm.trans (h2.derivWithin hu)

/-- Derivative agreement at $\ell$ for functions coinciding on $[0, \ell]$ ($\ell > 0$). -/
theorem deriv_eq_of_eqOn_Icc_right {ℓ : ℝ} (hℓ : 0 < ℓ) {φ g : ℝ → ℝ}
    (heq : Set.EqOn φ g (Set.Icc 0 ℓ)) (hφ : DifferentiableAt ℝ φ ℓ)
    (hg : DifferentiableAt ℝ g ℓ) : deriv φ ℓ = deriv g ℓ := by
  have h1 : HasDerivWithinAt φ (deriv φ ℓ) (Set.Icc 0 ℓ) ℓ := hφ.hasDerivAt.hasDerivWithinAt
  have h2 : HasDerivWithinAt φ (deriv g ℓ) (Set.Icc 0 ℓ) ℓ :=
    hg.hasDerivAt.hasDerivWithinAt.congr (fun y hy ↦ heq hy) (heq ⟨hℓ.le, le_rfl⟩)
  have hu := uniqueDiffOn_Icc hℓ ℓ ⟨hℓ.le, le_rfl⟩
  exact (h1.derivWithin hu).symm.trans (h2.derivWithin hu)

/-- Any classical kernel element on `openInterval1D ℓ` for a nonzero parameter `param1D d b c`
agrees on $[0, \ell]$ with a global $C^2(\mathbb{R})$ solution $g$ of `advDiffOp1D d b c g = 0`.
-/
theorem memEllipticKer_openInterval1D_eqOn_contDiff {ℓ d b c : ℝ} (hℓ : 0 < ℓ)
    (hne : d ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) {bc : (EuclideanSpace ℝ (Fin 1) → ℝ) → Prop}
    {ψ : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hker : MemEllipticKer (openInterval1D ℓ) bc (param1D d b c) ψ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ Set.EqOn (unlift1D ψ) g (Set.Icc 0 ℓ) ∧
      ∀ s : ℝ, SturmLiouville.advDiffOp1D d b c g s = 0 := by
  rw [memEllipticKer_iff] at hker
  obtain ⟨hcont, hcd, _, hode⟩ := hker
  have hcont_Icc : ContinuousOn (unlift1D ψ) (Set.Icc 0 ℓ) :=
    hcont.comp euclideanFin1EquivReal.symm.continuous.continuousOn fun s hs ↦ by
      rw [closure_openInterval1D hℓ]; simpa using hs
  have hcd_Ioo : ContDiffOn ℝ 2 (unlift1D ψ) (Set.Ioo 0 ℓ) :=
    hcd.comp euclideanFin1EquivReal.symm.toContinuousLinearEquiv.contDiff.contDiffOn
      fun s hs ↦ by simpa using hs
  have hode_Ioo : ∀ s ∈ Set.Ioo 0 ℓ, SturmLiouville.advDiffOp1D d b c (unlift1D ψ) s = 0 := by
    intro s hs
    have hx := hode (euclideanFin1EquivReal.symm s) (by simpa using hs)
    rw [← lift1D_unlift1D ψ, ellipticOp_param1D_lift1D, euclideanFin1EquivReal_symm_apply] at hx
    exact hx
  rcases ne_or_eq d 0 with hd | rfl
  · exact SturmLiouville.exists_contDiff_eqOn_Icc_of_advDiffOp1D_eq_zero_Ioo hd hℓ hcont_Icc
      hcd_Ioo hode_Ioo
  · rcases ne_or_eq b 0 with hb | rfl
    · obtain ⟨g, hg_cd, hg_eq, hg_ode⟩ :=
        SturmLiouville.exists_contDiff_eqOn_Icc_of_zero_diff_ode_Ioo hb hℓ hcont_Icc
          (hcd_Ioo.of_le (by norm_num)) fun s hs ↦ by
        have h := hode_Ioo s hs; rwa [SturmLiouville.advDiffOp1D_apply, zero_mul, zero_add] at h
      exact ⟨g, hg_cd, hg_eq, fun s ↦ by
        rw [SturmLiouville.advDiffOp1D_apply, zero_mul, zero_add]; exact hg_ode s⟩
    · have hc : c ≠ 0 := hne.elim (fun h ↦ False.elim (h rfl)) (·.resolve_left (not_not.mpr rfl))
      have hzero_Ioo : Set.EqOn (unlift1D ψ) 0 (Set.Ioo 0 ℓ) := fun s hs ↦ by
        have h := hode_Ioo s hs
        rw [SturmLiouville.advDiffOp1D_apply, zero_mul, zero_mul, add_zero, zero_add] at h
        exact (mul_eq_zero.mp h).resolve_left hc
      exact ⟨0, contDiff_const, hzero_Ioo.of_subset_closure hcont_Icc continuousOn_const
        Set.Ioo_subset_Icc_self (closure_Ioo hℓ.ne).ge, fun s ↦ by
        simp [SturmLiouville.advDiffOp1D_apply]⟩

private lemma isMaxOn_Icc_left_deriv_nonpos {ℓ d₀ : ℝ} (hℓ : 0 < ℓ) {h : ℝ → ℝ}
    (hmax : IsMaxOn h (Set.Icc 0 ℓ) 0) (hd : HasDerivAt h d₀ 0) : d₀ ≤ 0 := by
  by_contra! hd_pos
  have hcl : (0 : ℝ) ∈ closure (Set.Ioo 0 ℓ) := by
    rw [closure_Ioo hℓ.ne]; exact ⟨le_rfl, hℓ.le⟩
  have : NeBot (nhdsWithin (0 : ℝ) (Set.Ioo 0 ℓ)) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have htend : Tendsto (slope h 0) (nhdsWithin 0 (Set.Ioo 0 ℓ)) (nhds d₀) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hd.hasDerivWithinAt).mono_left
      (nhdsWithin_mono 0 fun _ hx ↦ ⟨hx, hx.1.ne'⟩)
  obtain ⟨s, hs_pos, hs⟩ :=
    ((htend.eventually (isOpen_Ioi.mem_nhds hd_pos)).and self_mem_nhdsWithin).exists
  have hmul : 0 < s * ((h s - h 0) / s) := mul_pos hs.1 (by simpa [slope_def_field] using hs_pos)
  rw [mul_div_cancel₀ _ hs.1.ne'] at hmul
  have hle : h s ≤ h 0 := hmax ⟨hs.1.le, hs.2.le⟩
  linarith

private lemma isMaxOn_Icc_right_deriv_nonneg {ℓ dℓ : ℝ} (hℓ : 0 < ℓ) {h : ℝ → ℝ}
    (hmax : IsMaxOn h (Set.Icc 0 ℓ) ℓ) (hd : HasDerivAt h dℓ ℓ) : 0 ≤ dℓ := by
  by_contra! hd_neg
  have hcl : ℓ ∈ closure (Set.Ioo 0 ℓ) := by rw [closure_Ioo hℓ.ne]; exact ⟨hℓ.le, le_rfl⟩
  have : NeBot (nhdsWithin ℓ (Set.Ioo 0 ℓ)) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have htend : Tendsto (slope h ℓ) (nhdsWithin ℓ (Set.Ioo 0 ℓ)) (nhds dℓ) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hd.hasDerivWithinAt).mono_left
      (nhdsWithin_mono ℓ fun _ hx ↦ ⟨hx, hx.2.ne⟩)
  obtain ⟨s, hs_neg, hs⟩ :=
    ((htend.eventually (isOpen_Iio.mem_nhds hd_neg)).and self_mem_nhdsWithin).exists
  have hlt : s - ℓ < 0 := sub_neg.mpr hs.2
  have hmul : 0 < (s - ℓ) * ((h s - h ℓ) / (s - ℓ)) :=
    mul_pos_of_neg_of_neg hlt (by simpa [slope_def_field] using hs_neg)
  rw [mul_div_cancel₀ _ hlt.ne] at hmul
  have hle : h s ≤ h ℓ := hmax ⟨hs.1.le, hs.2.le⟩
  linarith

private lemma isMaxOn_Ioc_deriv_nonneg {t₁ tm dt : ℝ} (htm : tm ∈ Set.Ioc 0 t₁) {f : ℝ → ℝ}
    (hmax : IsMaxOn f (Set.Icc 0 t₁) tm) (hd : HasDerivAt f dt tm) : 0 ≤ dt := by
  have hcl : tm ∈ closure (Set.Ioo 0 tm) := by
    rw [closure_Ioo htm.1.ne]; exact ⟨htm.1.le, le_rfl⟩
  have : NeBot (nhdsWithin tm (Set.Ioo 0 tm)) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have htend : Tendsto (slope f tm) (nhdsWithin tm (Set.Ioo 0 tm)) (nhds dt) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hd.hasDerivWithinAt).mono_left
      (nhdsWithin_mono tm fun _ hx ↦ ⟨hx, hx.2.ne⟩)
  refine ge_of_tendsto htend (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_)
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmax ⟨ht.1.le, ht.2.le.trans htm.2⟩))
    (sub_nonpos.mpr ht.2.le)

private lemma isMaxOn_Ioo_second_deriv_nonpos {ℓ s : ℝ} {h : ℝ → ℝ} (hs : s ∈ Set.Ioo 0 ℓ)
    (hcd : ContDiffOn ℝ 2 h (Set.Ioo 0 ℓ)) (hmax : IsMaxOn h (Set.Ioo 0 ℓ) s) :
    deriv h s = 0 ∧ iteratedDeriv 2 h s ≤ 0 := by
  have hd0 : deriv h s = 0 :=
    IsLocalMax.deriv_eq_zero (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hmax)
  refine ⟨hd0, ?_⟩
  by_contra! hpos
  have hcd_at : ContDiffAt ℝ 2 h s := hcd.contDiffAt (isOpen_Ioo.mem_nhds hs)
  have hd2 : HasDerivAt (deriv h) (iteratedDeriv 2 h s) s := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hcd_at.derivWithin le_rfl).differentiableAt one_ne_zero |>.hasDerivAt
  have hcl : s ∈ closure (Set.Ioo s ℓ) := by rw [closure_Ioo hs.2.ne]; exact ⟨le_rfl, hs.2.le⟩
  have : NeBot (nhdsWithin s (Set.Ioo s ℓ)) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have htend :
      Tendsto (slope (deriv h) s) (nhdsWithin s (Set.Ioo s ℓ)) (nhds (iteratedDeriv 2 h s)) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hd2.hasDerivWithinAt).mono_left
      (nhdsWithin_mono s fun _ hx ↦ ⟨hx, hx.1.ne'⟩)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp
    (htend.eventually (isOpen_Ioi.mem_nhds hpos))
  let y₀ : ℝ := min (s + δ / 2) ((s + ℓ) / 2)
  have hy₀_gt : s < y₀ := lt_min (by linarith) (by linarith [hs.2])
  have hy₀_lt_ℓ : y₀ < ℓ := (min_le_right _ _).trans_lt (by linarith [hs.2])
  have hsub : Set.Icc s y₀ ⊆ Set.Ioo 0 ℓ := fun y hy ↦ ⟨hs.1.trans_le hy.1, hy.2.trans_lt hy₀_lt_ℓ⟩
  have hcont : ContinuousOn h (Set.Icc s y₀) := (hcd.mono hsub).continuousOn
  have hmvt := exists_hasDerivAt_eq_slope h (deriv h) hy₀_gt hcont fun y hy ↦
    ((hcd.contDiffAt (isOpen_Ioo.mem_nhds (hsub (Set.Ioo_subset_Icc_self hy)))).differentiableAt
      (by norm_num)).hasDerivAt
  obtain ⟨c, hc, hslope⟩ := hmvt
  have hc_ball : c ∈ Metric.ball s δ ∩ Set.Ioo s ℓ := by
    refine ⟨?_, hc.1, lt_trans hc.2 hy₀_lt_ℓ⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hc.1)]
    have hc_le : c < s + δ / 2 := lt_of_lt_of_le hc.2 (min_le_left _ _)
    linarith
  have hpos_slope : 0 < slope (deriv h) s c := hδ hc_ball
  rw [slope_def_field, hd0, sub_zero] at hpos_slope
  have hdc_pos : 0 < deriv h c := by
    have hmul := mul_pos (sub_pos.mpr hc.1) hpos_slope
    rwa [mul_div_cancel₀ _ (sub_pos.mpr hc.1).ne'] at hmul
  have hdiff_pos : 0 < (y₀ - s) * ((h y₀ - h s) / (y₀ - s)) :=
    mul_pos (sub_pos.mpr hy₀_gt) (hslope ▸ hdc_pos)
  rw [mul_div_cancel₀ _ (sub_pos.mpr hy₀_gt).ne'] at hdiff_pos
  have hle : h y₀ ≤ h s := hmax (hsub ⟨hy₀_gt.le, le_rfl⟩)
  linarith

private lemma le_of_isLinearParabolicSol_interval1D {ℓ T : ℝ} (hℓ : 0 < ℓ)
    {bc : (EuclideanSpace ℝ (Fin 1) → ℝ) → Prop}
    (hbc : bc = dirichletBC (boundary1D ℓ) ∨
      bc = neumannBC (boundary1D ℓ) (outwardNormal1D ℓ) ∨
      ∃ σ : ℝ, 0 < σ ∧ bc = robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ)
    {A : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ} (hd : 0 < A.1)
    {u₀ : EuclideanSpace ℝ (Fin 1) → ℝ} {u₁ u₂ : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ}
    (h₁ : IsLinearParabolicSol (openInterval1D ℓ) T bc A u₀ u₁)
    (h₂ : IsLinearParabolicSol (openInterval1D ℓ) T bc A u₀ u₂) :
    ∀ x ∈ closure (openInterval1D ℓ), ∀ t ∈ Set.Ico 0 T, u₁ x t ≤ u₂ x t := by
  rw [isLinearParabolicSol_iff] at h₁ h₂
  intro x₀ hx₀ t₀ ht₀
  rcases eq_or_lt_of_le ht₀.1 with rfl | ht₀_pos
  · exact le_of_eq ((h₁.2.2.2.2 x₀ hx₀).1.trans (h₂.2.2.2.2 x₀ hx₀).1.symm)
  by_contra! hgt
  let d : ℝ := A.1; let b : ℝ := A.2.1 0; let c : ℝ := A.2.2
  let α : ℝ := 2 * d + |b| * ℓ + c + 1
  let p : ℝ → ℝ := fun s ↦ (s - ℓ / 2) ^ 2 + 1
  let v : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun x t ↦ u₁ x t - u₂ x t
  let ε : ℝ := v x₀ t₀ / (2 * Real.exp (α * t₀) * p (x₀ 0))
  have hp_ge : ∀ s : ℝ, 1 ≤ p s := fun s ↦ by dsimp [p]; linarith [sq_nonneg (s - ℓ / 2)]
  have hε_pos : 0 < ε := div_pos (sub_pos.mpr hgt)
    (mul_pos (mul_pos two_pos (Real.exp_pos _)) (by linarith [hp_ge (x₀ 0)]))
  let w : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ :=
    fun q ↦ Real.exp (-α * q.2) * v q.1 q.2 - ε * p (q.1 0)
  let K : Set (EuclideanSpace ℝ (Fin 1) × ℝ) := closure (openInterval1D ℓ) ×ˢ Set.Icc 0 t₀
  have hcl_eq : closure (openInterval1D ℓ) = euclideanFin1EquivReal.symm '' Set.Icc 0 ℓ := by
    rw [closure_openInterval1D hℓ]; ext x
    refine ⟨fun hx ↦ ⟨x 0, hx, ?_⟩, ?_⟩
    · rw [← euclideanFin1EquivReal_apply x, euclideanFin1EquivReal.symm_apply_apply]
    · rintro ⟨s, hs, rfl⟩; simpa using hs
  have hK_cpt : IsCompact K :=
    (hcl_eq ▸ isCompact_Icc.image euclideanFin1EquivReal.symm.continuous).prod isCompact_Icc
  have hw_cont : ContinuousOn w K := by
    have hv_cont : ContinuousOn (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦ v q.1 q.2) K :=
      (h₁.1.sub h₂.1).mono (Set.prod_mono subset_rfl fun _ ht ↦ ⟨ht.1, ht.2.trans_lt ht₀.2⟩)
    have hexp_cont : ContinuousOn (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦ Real.exp (-α * q.2)) K :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn
    have hp_cont : ContinuousOn (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦ ε * p (q.1 0)) K := by
      rw [show (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦ ε * p (q.1 0)) =
          fun q ↦ ε * ((euclideanFin1EquivReal q.1 - ℓ / 2) ^ 2 + 1) from
          funext fun q ↦ by simp [p]]
      exact (continuous_const.mul (((euclideanFin1EquivReal.continuous.comp continuous_fst).sub
        continuous_const).pow 2 |>.add continuous_const)).continuousOn
    exact (hexp_cont.mul hv_cont).sub hp_cont
  obtain ⟨⟨xm, tm⟩, hmem, hmax⟩ := hK_cpt.exists_isMaxOn ⟨(x₀, t₀), hx₀, ht₀_pos.le, le_rfl⟩ hw_cont
  have hw0_pos : 0 < w (x₀, t₀) := by
    dsimp [w, ε]
    have hp0 : p (x₀ 0) ≠ 0 := by linarith [hp_ge (x₀ 0)]
    have hden : 2 * Real.exp (α * t₀) * p (x₀ 0) ≠ 0 :=
      (mul_pos (mul_pos two_pos (Real.exp_pos _)) (by linarith [hp_ge (x₀ 0)])).ne'
    have hexp_inv : Real.exp (-α * t₀) = (Real.exp (α * t₀))⁻¹ := by
      rw [neg_mul, Real.exp_neg]
    calc
      Real.exp (-α * t₀) * v x₀ t₀ - v x₀ t₀ / (2 * Real.exp (α * t₀) * p (x₀ 0)) * p (x₀ 0)
          = (v x₀ t₀ * (Real.exp (α * t₀))⁻¹) / 2 := by
            rw [hexp_inv]; field_simp [hden, hp0]; ring
      _ > 0 := div_pos (mul_pos (sub_pos.mpr hgt) (inv_pos.mpr (Real.exp_pos _))) two_pos
  have hwm_pos : 0 < w (xm, tm) := hw0_pos.trans_le (hmax ⟨hx₀, ht₀_pos.le, le_rfl⟩)
  have htm_pos : 0 < tm := by
    by_contra! hle
    have htm0 : tm = 0 := le_antisymm hle hmem.2.1
    have hv0 : v xm tm = 0 := by
      rw [htm0]
      exact sub_eq_zero.mpr ((h₁.2.2.2.2 xm hmem.1).1.trans (h₂.2.2.2.2 xm hmem.1).1.symm)
    have hwm_neg : w (xm, tm) < 0 := by
      dsimp [w]; rw [hv0, mul_zero, zero_sub]
      linarith [mul_pos hε_pos (by linarith [hp_ge (xm 0)] : 0 < p (xm 0))]
    linarith
  have htm_oo : tm ∈ Set.Ioo 0 T := ⟨htm_pos, hmem.2.2.trans_lt ht₀.2⟩
  let g : ℝ → ℝ := fun s ↦ v (euclideanFin1EquivReal.symm s) tm
  let h : ℝ → ℝ := fun s ↦ Real.exp (-α * tm) * g s - ε * p s
  let sm : ℝ := xm 0
  have hsm_cc : sm ∈ Set.Icc 0 ℓ := by
    have hxm_cl : xm ∈ closure (openInterval1D ℓ) := hmem.1
    rw [closure_openInterval1D hℓ] at hxm_cl
    exact hxm_cl
  have hxm_symm : euclideanFin1EquivReal.symm (xm 0) = xm := by
    rw [← euclideanFin1EquivReal_apply xm, euclideanFin1EquivReal.symm_apply_apply]
  have hh_max : IsMaxOn h (Set.Icc 0 ℓ) sm := fun s hs ↦ by
    have hmem_s : (euclideanFin1EquivReal.symm s, tm) ∈ K :=
      ⟨by rw [closure_openInterval1D hℓ]; simpa using hs, hmem.2⟩
    have hle : w (euclideanFin1EquivReal.symm s, tm) ≤ w (xm, tm) := hmax hmem_s
    dsimp only [w] at hle
    rw [euclideanFin1EquivReal_symm_apply] at hle
    simpa only [Set.mem_ofPred_eq, h, g, sm, hxm_symm] using hle
  have hh_pos : 0 < h sm := by
    dsimp only [h, g, sm]
    rw [hxm_symm]
    exact hwm_pos
  have hp_d : ∀ s : ℝ, HasDerivAt p (2 * (s - ℓ / 2)) s := fun s ↦ by
    have h1 := (((hasDerivAt_id' s).sub_const (ℓ / 2)).pow 2).add_const 1
    simpa [p] using h1
  rcases eq_or_lt_of_le hsm_cc.1 with h0_eq | h0_lt
  · rw [← h0_eq] at hh_max hh_pos
    rcases hbc with rfl | rfl | ⟨σ, hσ, rfl⟩
    · have hg0 : g 0 = 0 := by
        have hb1 := (dirichletBC_iff _ _).mp (h₁.2.2.2.1 tm htm_oo)
          (euclideanFin1EquivReal.symm 0) (by simp)
        have hb2 := (dirichletBC_iff _ _).mp (h₂.2.2.2.1 tm htm_oo)
          (euclideanFin1EquivReal.symm 0) (by simp)
        exact sub_eq_zero.mpr (hb1.trans hb2.symm)
      have hh0 : h 0 < 0 := by
        dsimp [h]; rw [hg0, mul_zero, zero_sub]
        linarith [mul_pos hε_pos (by linarith [hp_ge 0] : 0 < p 0)]
      linarith
    · have hb1 := (neumannBC_iff _ _ _).mp (h₁.2.2.2.1 tm htm_oo)
        (euclideanFin1EquivReal.symm 0) (by simp)
      have hb2 := (neumannBC_iff _ _ _).mp (h₂.2.2.2.1 tm htm_oo)
        (euclideanFin1EquivReal.symm 0) (by simp)
      have hd_g : HasDerivAt g 0 0 := by
        have hd1 : DifferentiableAt ℝ (unlift1D fun x ↦ u₁ x tm) 0 :=
          (differentiableAt_lift1D_iff _ 0).mp (by simpa [lift1D_unlift1D] using hb1.1)
        have hd2 : DifferentiableAt ℝ (unlift1D fun x ↦ u₂ x tm) 0 :=
          (differentiableAt_lift1D_iff _ 0).mp (by simpa [lift1D_unlift1D] using hb2.1)
        have hg_diff : HasDerivAt g (deriv (unlift1D fun x ↦ u₁ x tm) 0 -
            deriv (unlift1D fun x ↦ u₂ x tm) 0) 0 := hd1.hasDerivAt.sub hd2.hasDerivAt
        have hneg1 : (-EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = -1 := by simp
        have hdn1 : deriv (unlift1D fun x ↦ u₁ x tm) 0 = 0 := by
          have hi := hb1.2
          rw [← lift1D_unlift1D (fun x ↦ u₁ x tm), inner_grad_lift1D, outwardNormal1D_apply,
            euclideanFin1EquivReal_symm_apply, ite_eq_left (by linarith : (0 : ℝ) ≤ ℓ / 2),
            hneg1, neg_one_mul, neg_eq_zero] at hi
          exact hi
        have hdn2 : deriv (unlift1D fun x ↦ u₂ x tm) 0 = 0 := by
          have hi := hb2.2
          rw [← lift1D_unlift1D (fun x ↦ u₂ x tm), inner_grad_lift1D, outwardNormal1D_apply,
            euclideanFin1EquivReal_symm_apply, ite_eq_left (by linarith : (0 : ℝ) ≤ ℓ / 2),
            hneg1, neg_one_mul, neg_eq_zero] at hi
          exact hi
        rwa [hdn1, hdn2, sub_zero] at hg_diff
      have hdh : HasDerivAt h (ε * ℓ) 0 := by
        convert (hd_g.const_mul (Real.exp (-α * tm))).sub ((hp_d 0).const_mul ε) using 1; ring
      linarith [isMaxOn_Icc_left_deriv_nonpos hℓ hh_max hdh, mul_pos hε_pos hℓ]
    · have hb1 := (robinBC_iff _ _ _ _).mp (h₁.2.2.2.1 tm htm_oo)
        (euclideanFin1EquivReal.symm 0) (by simp)
      have hb2 := (robinBC_iff _ _ _ _).mp (h₂.2.2.2.1 tm htm_oo)
        (euclideanFin1EquivReal.symm 0) (by simp)
      have hd1 : DifferentiableAt ℝ (unlift1D fun x ↦ u₁ x tm) 0 :=
        (differentiableAt_lift1D_iff _ 0).mp (by simpa [lift1D_unlift1D] using hb1.1 hσ.ne')
      have hd2 : DifferentiableAt ℝ (unlift1D fun x ↦ u₂ x tm) 0 :=
        (differentiableAt_lift1D_iff _ 0).mp (by simpa [lift1D_unlift1D] using hb2.1 hσ.ne')
      have hneg1 : (-EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = -1 := by simp
      have hbc_g : g 0 - σ * (deriv (unlift1D fun x ↦ u₁ x tm) 0 -
          deriv (unlift1D fun x ↦ u₂ x tm) 0) = 0 := by
        have hi1 : lift1D (unlift1D fun x ↦ u₁ x tm) (euclideanFin1EquivReal.symm 0) +
            σ * ⟪∇ (lift1D (unlift1D fun x ↦ u₁ x tm)) (euclideanFin1EquivReal.symm 0),
              outwardNormal1D ℓ (euclideanFin1EquivReal.symm 0)⟫_ℝ = 0 := by
          simpa only [lift1D_unlift1D] using hb1.2
        have hi2 : lift1D (unlift1D fun x ↦ u₂ x tm) (euclideanFin1EquivReal.symm 0) +
            σ * ⟪∇ (lift1D (unlift1D fun x ↦ u₂ x tm)) (euclideanFin1EquivReal.symm 0),
              outwardNormal1D ℓ (euclideanFin1EquivReal.symm 0)⟫_ℝ = 0 := by
          simpa only [lift1D_unlift1D] using hb2.2
        rw [lift1D_apply, inner_grad_lift1D, outwardNormal1D_apply,
          euclideanFin1EquivReal_symm_apply, ite_eq_left (by linarith : (0 : ℝ) ≤ ℓ / 2),
          hneg1, neg_one_mul] at hi1 hi2
        simp only [unlift1D_apply] at hi1 hi2
        dsimp only [g, v]
        linarith
      have hg0_pos : 0 < g 0 := by
        have := hh_pos; dsimp [h] at this
        have hp0 : 0 < ε * p 0 := mul_pos hε_pos (by linarith [hp_ge 0])
        exact pos_of_mul_pos_right (by linarith) (Real.exp_pos _).le
      have hdg_pos : 0 < deriv (unlift1D fun x ↦ u₁ x tm) 0 -
          deriv (unlift1D fun x ↦ u₂ x tm) 0 :=
        pos_of_mul_pos_right (by linarith) hσ.le
      have hdh : HasDerivAt h (Real.exp (-α * tm) *
          (deriv (unlift1D fun x ↦ u₁ x tm) 0 - deriv (unlift1D fun x ↦ u₂ x tm) 0) + ε * ℓ) 0 := by
        have hbase := ((hd1.hasDerivAt.sub hd2.hasDerivAt).const_mul
          (Real.exp (-α * tm))).sub ((hp_d 0).const_mul ε)
        exact (hbase.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
          (by ring)
      have hdp : 0 < Real.exp (-α * tm) * (deriv (unlift1D fun x ↦ u₁ x tm) 0 -
          deriv (unlift1D fun x ↦ u₂ x tm) 0) + ε * ℓ :=
        add_pos (mul_pos (Real.exp_pos _) hdg_pos) (mul_pos hε_pos hℓ)
      linarith [isMaxOn_Icc_left_deriv_nonpos hℓ hh_max hdh]
  rcases eq_or_lt_of_le hsm_cc.2 with hℓ_eq | hℓ_lt
  · rw [hℓ_eq] at hh_max hh_pos
    rcases hbc with rfl | rfl | ⟨σ, hσ, rfl⟩
    · have hgℓ : g ℓ = 0 := by
        have hb1 := (dirichletBC_iff _ _).mp (h₁.2.2.2.1 tm htm_oo)
          (euclideanFin1EquivReal.symm ℓ) (by simp)
        have hb2 := (dirichletBC_iff _ _).mp (h₂.2.2.2.1 tm htm_oo)
          (euclideanFin1EquivReal.symm ℓ) (by simp)
        exact sub_eq_zero.mpr (hb1.trans hb2.symm)
      have hhℓ : h ℓ < 0 := by
        dsimp [h]; rw [hgℓ, mul_zero, zero_sub]
        linarith [mul_pos hε_pos (by linarith [hp_ge ℓ] : 0 < p ℓ)]
      linarith
    · have hb1 := (neumannBC_iff _ _ _).mp (h₁.2.2.2.1 tm htm_oo)
        (euclideanFin1EquivReal.symm ℓ) (by simp)
      have hb2 := (neumannBC_iff _ _ _).mp (h₂.2.2.2.1 tm htm_oo)
        (euclideanFin1EquivReal.symm ℓ) (by simp)
      have hd_g : HasDerivAt g 0 ℓ := by
        have hd1 : DifferentiableAt ℝ (unlift1D fun x ↦ u₁ x tm) ℓ :=
          (differentiableAt_lift1D_iff _ ℓ).mp (by simpa [lift1D_unlift1D] using hb1.1)
        have hd2 : DifferentiableAt ℝ (unlift1D fun x ↦ u₂ x tm) ℓ :=
          (differentiableAt_lift1D_iff _ ℓ).mp (by simpa [lift1D_unlift1D] using hb2.1)
        have hpos1 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1 := by simp
        have hdn1 : deriv (unlift1D fun x ↦ u₁ x tm) ℓ = 0 := by
          have hi := hb1.2
          rw [← lift1D_unlift1D (fun x ↦ u₁ x tm), inner_grad_lift1D, outwardNormal1D_apply,
            euclideanFin1EquivReal_symm_apply, ite_eq_right (by linarith : ¬ ℓ ≤ ℓ / 2),
            hpos1, one_mul] at hi
          exact hi
        have hdn2 : deriv (unlift1D fun x ↦ u₂ x tm) ℓ = 0 := by
          have hi := hb2.2
          rw [← lift1D_unlift1D (fun x ↦ u₂ x tm), inner_grad_lift1D, outwardNormal1D_apply,
            euclideanFin1EquivReal_symm_apply, ite_eq_right (by linarith : ¬ ℓ ≤ ℓ / 2),
            hpos1, one_mul] at hi
          exact hi
        have hg_diff := hd1.hasDerivAt.sub hd2.hasDerivAt
        rwa [hdn1, hdn2, sub_zero] at hg_diff
      have hdh : HasDerivAt h (-(ε * ℓ)) ℓ := by
        convert (hd_g.const_mul (Real.exp (-α * tm))).sub ((hp_d ℓ).const_mul ε) using 1; ring
      linarith [isMaxOn_Icc_right_deriv_nonneg hℓ hh_max hdh, mul_pos hε_pos hℓ]
    · have hb1 := (robinBC_iff _ _ _ _).mp (h₁.2.2.2.1 tm htm_oo)
        (euclideanFin1EquivReal.symm ℓ) (by simp)
      have hb2 := (robinBC_iff _ _ _ _).mp (h₂.2.2.2.1 tm htm_oo)
        (euclideanFin1EquivReal.symm ℓ) (by simp)
      have hd1 : DifferentiableAt ℝ (unlift1D fun x ↦ u₁ x tm) ℓ :=
        (differentiableAt_lift1D_iff _ ℓ).mp (by simpa [lift1D_unlift1D] using hb1.1 hσ.ne')
      have hd2 : DifferentiableAt ℝ (unlift1D fun x ↦ u₂ x tm) ℓ :=
        (differentiableAt_lift1D_iff _ ℓ).mp (by simpa [lift1D_unlift1D] using hb2.1 hσ.ne')
      have hpos1 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1 := by simp
      have hbc_g : g ℓ + σ * (deriv (unlift1D fun x ↦ u₁ x tm) ℓ -
          deriv (unlift1D fun x ↦ u₂ x tm) ℓ) = 0 := by
        have hi1 : lift1D (unlift1D fun x ↦ u₁ x tm) (euclideanFin1EquivReal.symm ℓ) +
            σ * ⟪∇ (lift1D (unlift1D fun x ↦ u₁ x tm)) (euclideanFin1EquivReal.symm ℓ),
              outwardNormal1D ℓ (euclideanFin1EquivReal.symm ℓ)⟫_ℝ = 0 := by
          simpa only [lift1D_unlift1D] using hb1.2
        have hi2 : lift1D (unlift1D fun x ↦ u₂ x tm) (euclideanFin1EquivReal.symm ℓ) +
            σ * ⟪∇ (lift1D (unlift1D fun x ↦ u₂ x tm)) (euclideanFin1EquivReal.symm ℓ),
              outwardNormal1D ℓ (euclideanFin1EquivReal.symm ℓ)⟫_ℝ = 0 := by
          simpa only [lift1D_unlift1D] using hb2.2
        rw [lift1D_apply, inner_grad_lift1D, outwardNormal1D_apply,
          euclideanFin1EquivReal_symm_apply, ite_eq_right (by linarith : ¬ ℓ ≤ ℓ / 2),
          hpos1, one_mul] at hi1 hi2
        simp only [unlift1D_apply] at hi1 hi2
        dsimp only [g, v]
        linarith
      have hgℓ_pos : 0 < g ℓ := by
        have := hh_pos; dsimp [h] at this
        have hpℓ : 0 < ε * p ℓ := mul_pos hε_pos (by linarith [hp_ge ℓ])
        exact pos_of_mul_pos_right (by linarith) (Real.exp_pos _).le
      have hdg_neg : deriv (unlift1D fun x ↦ u₁ x tm) ℓ -
          deriv (unlift1D fun x ↦ u₂ x tm) ℓ < 0 := by
        have hpos : 0 < -(deriv (unlift1D fun x ↦ u₁ x tm) ℓ -
            deriv (unlift1D fun x ↦ u₂ x tm) ℓ) :=
          pos_of_mul_pos_right (by linarith) hσ.le
        linarith
      have hdh : HasDerivAt h (Real.exp (-α * tm) *
          (deriv (unlift1D fun x ↦ u₁ x tm) ℓ - deriv (unlift1D fun x ↦ u₂ x tm) ℓ) - ε * ℓ) ℓ := by
        have hbase := ((hd1.hasDerivAt.sub hd2.hasDerivAt).const_mul
          (Real.exp (-α * tm))).sub ((hp_d ℓ).const_mul ε)
        exact (hbase.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
          (by ring)
      have hdn : Real.exp (-α * tm) * (deriv (unlift1D fun x ↦ u₁ x tm) ℓ -
          deriv (unlift1D fun x ↦ u₂ x tm) ℓ) - ε * ℓ < 0 := by
        linarith [mul_pos (Real.exp_pos (-α * tm)) (neg_pos.mpr hdg_neg), mul_pos hε_pos hℓ]
      linarith [isMaxOn_Icc_right_deriv_nonneg hℓ hh_max hdh]
  have hsm_oo : sm ∈ Set.Ioo 0 ℓ := ⟨h0_lt, hℓ_lt⟩
  have hxm_oo : xm ∈ openInterval1D ℓ := hsm_oo
  have h1_cd : ContDiffOn ℝ 2 (unlift1D fun x ↦ u₁ x tm) (Set.Ioo 0 ℓ) :=
    (h₁.2.1 tm htm_oo).2.comp
      euclideanFin1EquivReal.symm.toContinuousLinearEquiv.contDiff.contDiffOn
      fun s hs ↦ by simpa using hs
  have h2_cd : ContDiffOn ℝ 2 (unlift1D fun x ↦ u₂ x tm) (Set.Ioo 0 ℓ) :=
    (h₂.2.1 tm htm_oo).2.comp
      euclideanFin1EquivReal.symm.toContinuousLinearEquiv.contDiff.contDiffOn
      fun s hs ↦ by simpa using hs
  have hg_cd : ContDiffOn ℝ 2 g (Set.Ioo 0 ℓ) := h1_cd.sub h2_cd
  have hp_cd : ContDiff ℝ 2 p :=
    ((contDiff_id.sub contDiff_const).pow 2).add contDiff_const
  have hh_cd : ContDiffOn ℝ 2 h (Set.Ioo 0 ℓ) :=
    (contDiffOn_const.mul hg_cd).sub (contDiffOn_const.mul hp_cd.contDiffOn)
  obtain ⟨hh_d1, hh_d2⟩ := isMaxOn_Ioo_second_deriv_nonpos hsm_oo hh_cd
    fun s hs ↦ hh_max (Set.Ioo_subset_Icc_self hs)
  have ht_max : IsMaxOn (fun t ↦ w (xm, t)) (Set.Icc 0 t₀) tm :=
    fun t ht ↦ hmax ⟨hmem.1, ht⟩
  have hv_der : HasDerivAt (v xm) (ellipticOp A (fun y ↦ v y tm) xm) tm := by
    have h1x := (h₁.2.1 tm htm_oo).2.contDiffAt ((isOpen_openInterval1D ℓ).mem_nhds hxm_oo)
    have h2x := (h₂.2.1 tm htm_oo).2.contDiffAt ((isOpen_openInterval1D ℓ).mem_nhds hxm_oo)
    have hsub := (h₁.2.2.1 xm hxm_oo tm htm_oo).sub (h₂.2.2.1 xm hxm_oo tm htm_oo)
    rwa [← ellipticOp_fun_sub A h1x h2x] at hsub
  have hw_t_der : HasDerivAt (fun t ↦ w (xm, t))
      (Real.exp (-α * tm) * (ellipticOp A (fun y ↦ v y tm) xm - α * v xm tm)) tm := by
    have hexp_t : HasDerivAt (fun t ↦ Real.exp (-α * t)) (-α * Real.exp (-α * tm)) tm :=
      hasDerivAt_rexp_mul_gf (-α) tm
    exact ((hexp_t.fun_mul hv_der).sub_const (ε * p sm)).congr_deriv (by ring)
  have hwt_nn := isMaxOn_Ioc_deriv_nonneg ⟨htm_pos, hmem.2.2⟩ ht_max hw_t_der
  have hop_eq : ellipticOp A (fun y ↦ v y tm) xm = SturmLiouville.advDiffOp1D d b c g sm := by
    rw [show (fun y ↦ v y tm) = lift1D g from (lift1D_unlift1D (fun y ↦ v y tm)).symm]
    exact ellipticOp_oneDim_eq_advDiffOp1D A g xm
  have hgx : v xm tm = g sm := by
    dsimp [g, sm]
    rw [← euclideanFin1EquivReal_apply xm, euclideanFin1EquivReal.symm_apply_apply]
  have hrel_g : Set.EqOn g (fun s ↦ Real.exp (α * tm) * (h s + ε * p s)) (Set.Ioo 0 ℓ) := by
    intro s _
    dsimp [h]
    rw [sub_add_cancel, ← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero,
      one_mul]
  have hnhds : Set.Ioo 0 ℓ ∈ nhds sm := isOpen_Ioo.mem_nhds hsm_oo
  have hfev : g =ᶠ[nhds sm] fun s ↦ Real.exp (α * tm) * (h s + ε * p s) :=
    Filter.eventually_of_mem hnhds hrel_g
  have hh_at : ContDiffAt ℝ 2 h sm := hh_cd.contDiffAt hnhds
  have hp_at : ContDiffAt ℝ 2 p sm := hp_cd.contDiffAt
  have hsum_at : ContDiffAt ℝ 2 (fun s ↦ h s + ε * p s) sm := hh_at.add (hp_at.const_smul ε)
  have hd1_sum : deriv (fun s ↦ h s + ε * p s) sm = deriv h sm + ε * deriv p sm := by
    have hhd := (hh_at.differentiableAt (by norm_num)).hasDerivAt
    have hpd := (hp_at.differentiableAt (by norm_num)).hasDerivAt
    exact (hhd.add (hpd.const_mul ε)).deriv
  have hd2_sum : iteratedDeriv 2 (fun s ↦ h s + ε * p s) sm =
      iteratedDeriv 2 h sm + ε * iteratedDeriv 2 p sm := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
      iteratedDeriv_succ, iteratedDeriv_one]
    have hev_d1 : deriv (fun s ↦ h s + ε * p s) =ᶠ[nhds sm]
        fun s ↦ deriv h s + ε * deriv p s := by
      filter_upwards [hnhds] with s hs
      have h1a := (hh_cd.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by norm_num)
      have h2a := (hp_cd.contDiffAt (x := s)).differentiableAt (by norm_num)
      exact (h1a.hasDerivAt.add (h2a.hasDerivAt.const_mul ε)).deriv
    rw [hev_d1.deriv_eq]
    have hhd' := (hh_at.derivWithin le_rfl).differentiableAt one_ne_zero |>.hasDerivAt
    have hpd' := (hp_at.derivWithin le_rfl).differentiableAt one_ne_zero |>.hasDerivAt
    exact (hhd'.add (hpd'.const_mul ε)).deriv
  have hg_d1 : deriv g sm = Real.exp (α * tm) * (deriv h sm + ε * deriv p sm) := by
    rw [hfev.deriv_eq, ← hd1_sum]
    exact ((hsum_at.differentiableAt (by norm_num)).hasDerivAt.const_mul (Real.exp (α * tm))).deriv
  have hg_d2 : iteratedDeriv 2 g sm =
      Real.exp (α * tm) * (iteratedDeriv 2 h sm + ε * iteratedDeriv 2 p sm) := by
    have hev_g' : deriv g =ᶠ[nhds sm]
        fun s ↦ Real.exp (α * tm) * deriv (fun r ↦ h r + ε * p r) s := by
      filter_upwards [hnhds] with s hs
      have hs_eq : g =ᶠ[nhds s] fun r ↦ Real.exp (α * tm) * (h r + ε * p r) :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hrel_g
      have hhs_at := hh_cd.contDiffAt (isOpen_Ioo.mem_nhds hs)
      have hsum_s : ContDiffAt ℝ 2 (fun r ↦ h r + ε * p r) s :=
        hhs_at.add (hp_cd.contDiffAt.const_smul ε)
      rw [hs_eq.deriv_eq]
      exact ((hsum_s.differentiableAt (by norm_num)).hasDerivAt.const_mul
        (Real.exp (α * tm))).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev_g'.deriv_eq]
    have hsum_d1 := (hsum_at.derivWithin le_rfl).differentiableAt one_ne_zero |>.hasDerivAt
    rw [(hsum_d1.const_mul (Real.exp (α * tm))).deriv, ← iteratedDeriv_one,
      ← iteratedDeriv_succ', hd2_sum]
  have hp_d1 : deriv p sm = 2 * (sm - ℓ / 2) := (hp_d sm).deriv
  have hp_d2 : iteratedDeriv 2 p sm = 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv p = fun s ↦ 2 * (s - ℓ / 2) from funext fun s ↦ (hp_d s).deriv]
    have hd_lin : HasDerivAt (fun s : ℝ ↦ 2 * (s - ℓ / 2)) 2 sm := by
      convert ((hasDerivAt_id' sm).sub_const (ℓ / 2)).const_mul (2 : ℝ) using 1; ring
    exact hd_lin.deriv
  have hbd_p : b * deriv p sm ≤ |b| * ℓ := by
    rw [hp_d1]
    have habs : |2 * (sm - ℓ / 2)| ≤ ℓ := by
      rw [abs_le]; constructor <;> linarith [hsm_oo.1, hsm_oo.2]
    exact (le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left habs (abs_nonneg b))
  have hca_neg : c - α ≤ 0 := by
    have hbl : 0 ≤ |b| * ℓ := mul_nonneg (abs_nonneg b) hℓ.le
    dsimp [α]; linarith [hd]
  have hca_p : (c - α) * p sm ≤ c - α := by
    calc
      (c - α) * p sm = -((α - c) * p sm) := by ring
      _ ≤ -((α - c) * 1) := neg_le_neg (mul_le_mul_of_nonneg_left (hp_ge sm) (by linarith))
      _ = c - α := by ring
  have hwt_val : Real.exp (-α * tm) * (ellipticOp A (fun y ↦ v y tm) xm - α * v xm tm) ≤ -ε := by
    rw [hop_eq, hgx, SturmLiouville.advDiffOp1D_apply, hg_d1, hg_d2, hrel_g hsm_oo]
    have hcancel : Real.exp (-α * tm) * (d * (Real.exp (α * tm) *
        (iteratedDeriv 2 h sm + ε * iteratedDeriv 2 p sm)) +
        b * (Real.exp (α * tm) * (deriv h sm + ε * deriv p sm)) +
        c * (Real.exp (α * tm) * (h sm + ε * p sm)) -
        α * (Real.exp (α * tm) * (h sm + ε * p sm))) =
        d * iteratedDeriv 2 h sm + b * deriv h sm + (c - α) * h sm +
          ε * (d * iteratedDeriv 2 p sm + b * deriv p sm + (c - α) * p sm) := by
      have hexp : Real.exp (-α * tm) * Real.exp (α * tm) = 1 := by
        rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
      linear_combination (d * (iteratedDeriv 2 h sm + ε * iteratedDeriv 2 p sm) +
        b * (deriv h sm + ε * deriv p sm) + (c - α) * (h sm + ε * p sm)) * hexp
    rw [hcancel, hh_d1, mul_zero, add_zero, hp_d2]
    have h1 : d * iteratedDeriv 2 h sm ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd.le hh_d2
    have h2 : (c - α) * h sm ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hca_neg hh_pos.le
    have h3 : d * 2 + b * deriv p sm + (c - α) * p sm ≤ -1 := by
      dsimp [α] at hca_p ⊢; linarith
    have h4 : ε * (d * 2 + b * deriv p sm + (c - α) * p sm) ≤ ε * (-1) :=
      mul_le_mul_of_nonneg_left h3 hε_pos.le
    linarith [h1, h2, h4]
  linarith

/-- Classical parabolic IBVP uniqueness on the 1D interval `openInterval1D ℓ` ($\ell > 0$)
for $d > 0$ under Dirichlet, outward-normal Neumann, and outward-normal Robin ($\sigma \ge 0$)
boundary conditions via the linear parabolic maximum principle. -/
theorem eq_of_isLinearParabolicSol_interval1D {ℓ T : ℝ} (hℓ : 0 < ℓ)
    {bc : (EuclideanSpace ℝ (Fin 1) → ℝ) → Prop}
    (hbc : bc = dirichletBC (boundary1D ℓ) ∨
      bc = neumannBC (boundary1D ℓ) (outwardNormal1D ℓ) ∨
      ∃ σ : ℝ, 0 ≤ σ ∧ bc = robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ)
    {A : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ} (hd : 0 < A.1)
    {u₀ : EuclideanSpace ℝ (Fin 1) → ℝ} {u₁ u₂ : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ}
    (h₁ : IsLinearParabolicSol (openInterval1D ℓ) T bc A u₀ u₁)
    (h₂ : IsLinearParabolicSol (openInterval1D ℓ) T bc A u₀ u₂) :
    ∀ x ∈ closure (openInterval1D ℓ), ∀ t ∈ Set.Ico 0 T, u₁ x t = u₂ x t := by
  have hbc' : bc = dirichletBC (boundary1D ℓ) ∨
      bc = neumannBC (boundary1D ℓ) (outwardNormal1D ℓ) ∨
      ∃ σ : ℝ, 0 < σ ∧ bc = robinBC (boundary1D ℓ) (outwardNormal1D ℓ) σ := by
    rcases hbc with rfl | rfl | ⟨σ, hσ, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · rcases eq_or_lt_of_le hσ with rfl | hσ_pos
      · exact Or.inl (funext fun φ ↦ propext (robinBC_zero_iff_dirichletBC _ _ φ))
      · exact Or.inr (Or.inr ⟨σ, hσ_pos, rfl⟩)
  intro x hx t ht
  exact le_antisymm
    (le_of_isLinearParabolicSol_interval1D hℓ hbc' hd h₁ h₂ x hx t ht)
    (le_of_isLinearParabolicSol_interval1D hℓ hbc' hd h₂ h₁ x hx t ht)

end Papers.arxiv_2411_17553

end
