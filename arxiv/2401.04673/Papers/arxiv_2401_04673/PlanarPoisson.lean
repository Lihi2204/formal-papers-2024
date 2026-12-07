module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Blaszak, Krzysztof Marciniak,
   "Algebraic curves as a source of separable multi-Hamiltonian systems", arXiv:2401.04673 (v2),
   https://arxiv.org/abs/2401.04673, DOI: https://doi.org/10.46298/ocnmp.12861. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_04673.NoncanonicalPoisson
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Poisson Tensors on $2$-Dimensional Phase Space

Formalization of Section 1 of Błaszak–Marciniak (`arXiv:2401.04673v2`), covering
general $2$-dimensional Poisson tensors, coordinate pushforwards to Darboux (canonical) charts,
monomial Poisson tensors $c(\lambda, \mu) = \lambda^\alpha \mu^\beta$, the one-parameter families
of monomial Darboux transformations, the logarithmic Darboux charts for
$(\alpha, \beta) = (1, 1)$ (`nonZeroAxes`, `isPlanarDarbouxChart_log_one_one`,
`isPlanarDarbouxChart_log_abs_one_one`), the canonical specialization $(\alpha, \beta) = (0, 0)$,
and the canonical transition maps between distinct monomial Darboux charts.

All results are proven under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2401_04673

open Dynamics

/-! ### 1. Planar Poisson matrix and Lemma 1 (`\label{1.1}`–`\label{1.4}`) -/

section PlanarPoissonMatrix

/-- The $2 \times 2$ skew-symmetric matrix field
$\begin{pmatrix} 0 & c(x) \\ -c(x) & 0 \end{pmatrix}$
representing a planar bivector $\pi = c(\lambda, \mu)\,\partial_\lambda \wedge \partial_\mu$. -/
def planarPoissonMatrix (c : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then c x else if i = 1 ∧ j = 0 then -c x else 0

theorem planarPoissonMatrix_def (c : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    planarPoissonMatrix c x =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then c x else if i = 1 ∧ j = 0 then -c x else 0 := by
  rfl

@[simp, grind =] theorem planarPoissonMatrix_apply (c : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ)
    (i j : Fin 2) :
    planarPoissonMatrix c x i j =
      if i = 0 ∧ j = 1 then c x else if i = 1 ∧ j = 0 then -c x else 0 := by rfl

/-- Every planar bivector matrix field `planarPoissonMatrix c` is pointwise skew-symmetric. -/
theorem planarPoissonMatrix_isSkewSymmetric (c : (Fin 2 → ℝ) → ℝ) :
    IsSkewSymmetricOperatorField (planarPoissonMatrix c) := by
  intro x; ext i j; fin_cases i <;> fin_cases j <;> simp [planarPoissonMatrix_apply]

/-- Lemma 1 (skew-symmetric form): every skew-symmetric $2 \times 2$ operator field
`J` on `Fin 2 → ℝ` equals `planarPoissonMatrix (fun x ↦ J x 0 1)`. -/
theorem skewSymmetric_eq_planarPoissonMatrix {J : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hJ : IsSkewSymmetricOperatorField J) :
    J = planarPoissonMatrix (fun x ↦ J x 0 1) := by
  funext x; ext i j
  have h00 : J x 0 0 = -J x 0 0 := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (hJ x) 0) 0
  have h10 : J x 1 0 = -J x 0 1 := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (hJ x) 0) 1
  have h11 : J x 1 1 = -J x 1 1 := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (hJ x) 1) 1
  fin_cases i <;> fin_cases j <;> simp [planarPoissonMatrix_apply] <;> linarith

/-- Explicit planar Poisson bracket formula:
$\{f, g\}_\pi = (\partial_0 f\,\partial_1 g - \partial_1 f\,\partial_0 g)\,c$. -/
theorem noncanonicalBracket_planarPoissonMatrix (c f g : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    noncanonicalBracket (planarPoissonMatrix c) f g x =
      (partialDeriv 0 f x * partialDeriv 1 g x -
        partialDeriv 1 f x * partialDeriv 0 g x) * c x := by
  rw [noncanonicalBracket_apply, dotProduct, Fin.sum_univ_two]
  simp [Matrix.mulVec, dotProduct, grad_apply, planarPoissonMatrix_apply]
  ring

private lemma partialDeriv_bracket2D_const_part {c g h : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (hc : DifferentiableAt ℝ c x) (hg : ContDiffAt ℝ 2 g x) (hh : ContDiffAt ℝ 2 h x)
    (k : Fin 2) :
    partialDeriv k (noncanonicalBracket (planarPoissonMatrix c) g h) x =
      (partialDeriv k (partialDeriv 0 g) x * partialDeriv 1 h x +
        partialDeriv 0 g x * partialDeriv k (partialDeriv 1 h) x -
        partialDeriv k (partialDeriv 1 g) x * partialDeriv 0 h x -
        partialDeriv 1 g x * partialDeriv k (partialDeriv 0 h) x) * c x +
      (partialDeriv 0 g x * partialDeriv 1 h x - partialDeriv 1 g x * partialDeriv 0 h x) *
        partialDeriv k c x := by
  have hfn : noncanonicalBracket (planarPoissonMatrix c) g h =
      fun y ↦ (partialDeriv 0 g y * partialDeriv 1 h y -
        partialDeriv 1 g y * partialDeriv 0 h y) * c y :=
    funext fun y ↦ noncanonicalBracket_planarPoissonMatrix c g h y
  have hg0 := differentiableAt_partialDeriv hg 0
  have hg1 := differentiableAt_partialDeriv hg 1
  have hh0 := differentiableAt_partialDeriv hh 0
  have hh1 := differentiableAt_partialDeriv hh 1
  have hdet : DifferentiableAt ℝ
      (fun y ↦ partialDeriv 0 g y * partialDeriv 1 h y -
        partialDeriv 1 g y * partialDeriv 0 h y) x :=
    (hg0.fun_mul hh1).fun_sub (hg1.fun_mul hh0)
  rw [hfn, partialDeriv_mul k hdet hc, partialDeriv_sub k (hg0.fun_mul hh1) (hg1.fun_mul hh0),
    partialDeriv_mul k hg0 hh1, partialDeriv_mul k hg1 hh0]
  ring

private lemma planar_jacobi_expand {c f g h : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (hc : DifferentiableAt ℝ c x) (hg : ContDiffAt ℝ 2 g x) (hh : ContDiffAt ℝ 2 h x) :
    noncanonicalBracket (planarPoissonMatrix c) f
      (noncanonicalBracket (planarPoissonMatrix c) g h) x =
      (partialDeriv 0 f x *
          (partialDeriv 1 (partialDeriv 0 g) x * partialDeriv 1 h x +
            partialDeriv 0 g x * partialDeriv 1 (partialDeriv 1 h) x -
            partialDeriv 1 (partialDeriv 1 g) x * partialDeriv 0 h x -
            partialDeriv 1 g x * partialDeriv 1 (partialDeriv 0 h) x) -
        partialDeriv 1 f x *
          (partialDeriv 0 (partialDeriv 0 g) x * partialDeriv 1 h x +
            partialDeriv 0 g x * partialDeriv 0 (partialDeriv 1 h) x -
            partialDeriv 0 (partialDeriv 1 g) x * partialDeriv 0 h x -
            partialDeriv 1 g x * partialDeriv 0 (partialDeriv 0 h) x)) * c x * c x +
      (partialDeriv 0 f x * partialDeriv 1 c x - partialDeriv 1 f x * partialDeriv 0 c x) *
        (partialDeriv 0 g x * partialDeriv 1 h x - partialDeriv 1 g x * partialDeriv 0 h x) *
        c x := by
  rw [noncanonicalBracket_planarPoissonMatrix, partialDeriv_bracket2D_const_part hc hg hh 1,
    partialDeriv_bracket2D_const_part hc hg hh 0]
  ring

/-- Lemma 1 (Jacobi identity): every $2 \times 2$ skew-symmetric operator field
with $C^1$ (in particular $C^2$) coefficient function $c$ satisfies the Jacobi identity at `x`. -/
theorem jacobiator_planarPoissonMatrix_eq_zero {c f g h : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (hc : ContDiffAt ℝ 1 c x) (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) (hh : ContDiffAt ℝ 2 h x) :
    jacobiator (planarPoissonMatrix c) f g h x = 0 := by
  have hc1 := hc.differentiableAt one_ne_zero
  rw [jacobiator_apply, planar_jacobi_expand hc1 hg hh, planar_jacobi_expand hc1 hh hf,
    planar_jacobi_expand hc1 hf hg, partialDeriv_comm hf 0 1, partialDeriv_comm hg 0 1,
    partialDeriv_comm hh 0 1]
  ring

/-- Lemma 1: for any `c` with `ContDiff ℝ 1 c` (hence in particular
`ContDiff ℝ 2 c`), `planarPoissonMatrix c` is a Poisson operator field on `Fin 2 → ℝ`. -/
theorem isPoissonOperatorField_planarPoissonMatrix {c : (Fin 2 → ℝ) → ℝ} (hc : ContDiff ℝ 1 c) :
    IsPoissonOperatorField (planarPoissonMatrix c) :=
  ⟨planarPoissonMatrix_isSkewSymmetric c,
    fun _ _ _ hf hg hh _ ↦ jacobiator_planarPoissonMatrix_eq_zero
      hc.contDiffAt hf.contDiffAt hg.contDiffAt hh.contDiffAt⟩

end PlanarPoissonMatrix

/-! ### 2. Planar coordinate change and Darboux condition (`\label{1.5}`–`\label{1.6}`) -/

section PlanarDarboux

/-- The coefficient function of the pushforward of `planarPoissonMatrix c` under the planar
coordinate transformation $(\lambda, \mu) \mapsto (a(\lambda, \mu), b(\lambda, \mu))$. -/
noncomputable def planarPushforwardCoeff (c a b : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  (partialDeriv 0 a x * partialDeriv 1 b x - partialDeriv 1 a x * partialDeriv 0 b x) * c x

theorem planarPushforwardCoeff_def (c a b : (Fin 2 → ℝ) → ℝ) :
    planarPushforwardCoeff c a b =
      fun x ↦ (partialDeriv 0 a x * partialDeriv 1 b x -
        partialDeriv 1 a x * partialDeriv 0 b x) * c x := by rfl

@[simp, grind =] theorem planarPushforwardCoeff_apply (c a b : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    planarPushforwardCoeff c a b x =
      (partialDeriv 0 a x * partialDeriv 1 b x -
        partialDeriv 1 a x * partialDeriv 0 b x) * c x := by rfl

/-- The pushforward coefficient coincides with the Poisson bracket $\{a, b\}_\pi$. -/
theorem planarPushforwardCoeff_eq_noncanonicalBracket (c a b : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    planarPushforwardCoeff c a b x = noncanonicalBracket (planarPoissonMatrix c) a b x :=
  (noncanonicalBracket_planarPoissonMatrix c a b x).symm

/-- Matrix pushforward law: conjugating `planarPoissonMatrix c x` by the Jacobian
matrix of $\Phi(x) = (a(x), b(x))$ yields `planarPoissonMatrix (planarPushforwardCoeff c a b) x`. -/
theorem coordJacobianMatrix_mul_planarPoissonMatrix_mul_transpose
    (c a b : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    coordJacobianMatrix (fun y ↦ ![a y, b y]) x * planarPoissonMatrix c x *
        (coordJacobianMatrix (fun y ↦ ![a y, b y]) x).transpose =
      planarPoissonMatrix (planarPushforwardCoeff c a b) x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, coordJacobianMatrix_apply,
      planarPoissonMatrix_apply, planarPushforwardCoeff_apply] <;>
    ring

/-- Predicate stating that $(a, b)$ are Darboux (canonical) coordinates for
`planarPoissonMatrix c` on `U`:
$(\partial_0 a\,\partial_1 b - \partial_1 a\,\partial_0 b)\,c = 1$ on `U`. -/
def IsPlanarDarbouxChart (c a b : (Fin 2 → ℝ) → ℝ) (U : Set (Fin 2 → ℝ)) : Prop :=
  ∀ x ∈ U, planarPushforwardCoeff c a b x = 1

theorem isPlanarDarbouxChart_def (c a b : (Fin 2 → ℝ) → ℝ) (U : Set (Fin 2 → ℝ)) :
    IsPlanarDarbouxChart c a b U = (∀ x ∈ U, planarPushforwardCoeff c a b x = 1) := by rfl

@[simp, grind =] theorem isPlanarDarbouxChart_iff {c a b : (Fin 2 → ℝ) → ℝ}
    {U : Set (Fin 2 → ℝ)} :
    IsPlanarDarbouxChart c a b U ↔ ∀ x ∈ U, planarPushforwardCoeff c a b x = 1 := Iff.rfl

end PlanarDarboux

/-! ### 3. Monomial Poisson tensors and Darboux ansatz (`\label{1.7}`–`\label{rnka}`) -/

section MonomialAnsatz

/-- The open positive quadrant
$\{(\lambda, \mu) \in \mathbb{R}^2 \mid \lambda > 0 \land \mu > 0\}$. -/
def posQuadrant : Set (Fin 2 → ℝ) :=
  {x | 0 < x 0 ∧ 0 < x 1}

theorem posQuadrant_def : posQuadrant = {x : Fin 2 → ℝ | 0 < x 0 ∧ 0 < x 1} := by rfl

@[simp, grind =] theorem mem_posQuadrant_iff {x : Fin 2 → ℝ} :
    x ∈ posQuadrant ↔ 0 < x 0 ∧ 0 < x 1 := Iff.rfl

/-- The monomial Poisson coefficient $c(\lambda, \mu) = \lambda^\alpha \mu^\beta$. -/
noncomputable def monomialCoeff (α β : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  x 0 ^ α * x 1 ^ β

theorem monomialCoeff_def (α β : ℝ) :
    monomialCoeff α β = fun x ↦ x 0 ^ α * x 1 ^ β := by rfl

@[simp, grind =] theorem monomialCoeff_apply (α β : ℝ) (x : Fin 2 → ℝ) :
    monomialCoeff α β x = x 0 ^ α * x 1 ^ β := by rfl

/-- The planar monomial transformation:
$(\lambda, \mu) \mapsto (\lambda^{a_1}\mu^{a_2}, \lambda^{b_1}\mu^{b_2})$. -/
noncomputable def monomialTransform (a₁ a₂ b₁ b₂ : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 0 ^ a₁ * x 1 ^ a₂, x 0 ^ b₁ * x 1 ^ b₂]

theorem monomialTransform_def (a₁ a₂ b₁ b₂ : ℝ) :
    monomialTransform a₁ a₂ b₁ b₂ = fun x ↦ ![x 0 ^ a₁ * x 1 ^ a₂, x 0 ^ b₁ * x 1 ^ b₂] := by rfl

@[simp, grind =] theorem monomialTransform_apply (a₁ a₂ b₁ b₂ : ℝ) (x : Fin 2 → ℝ) :
    monomialTransform a₁ a₂ b₁ b₂ x = ![x 0 ^ a₁ * x 1 ^ a₂, x 0 ^ b₁ * x 1 ^ b₂] := by rfl

/-- Every `monomialTransform` maps `posQuadrant` into `posQuadrant`. -/
theorem monomialTransform_mem_posQuadrant (a₁ a₂ b₁ b₂ : ℝ) {x : Fin 2 → ℝ}
    (hx : x ∈ posQuadrant) :
    monomialTransform a₁ a₂ b₁ b₂ x ∈ posQuadrant := by
  simp only [mem_posQuadrant_iff, monomialTransform_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hx ⊢
  exact ⟨mul_pos (Real.rpow_pos_of_pos hx.1 _) (Real.rpow_pos_of_pos hx.2 _),
    mul_pos (Real.rpow_pos_of_pos hx.1 _) (Real.rpow_pos_of_pos hx.2 _)⟩

private lemma rpow_monomial_eval {p q p' q' u v : ℝ} (hu : 0 < u) (hv : 0 < v) (c d : ℝ) :
    (u ^ p * v ^ q) ^ c * (u ^ p' * v ^ q') ^ d =
      u ^ (p * c + p' * d) * v ^ (q * c + q' * d) := by
  rw [Real.mul_rpow (le_of_lt (Real.rpow_pos_of_pos hu _)) (le_of_lt (Real.rpow_pos_of_pos hv _)),
    Real.mul_rpow (le_of_lt (Real.rpow_pos_of_pos hu _)) (le_of_lt (Real.rpow_pos_of_pos hv _)),
    ← Real.rpow_mul (le_of_lt hu), ← Real.rpow_mul (le_of_lt hv),
    ← Real.rpow_mul (le_of_lt hu), ← Real.rpow_mul (le_of_lt hv),
    Real.rpow_add hu, Real.rpow_add hv]
  ring

/-- Composition of two monomial transformations on `posQuadrant` multiplies their exponent
matrices. -/
theorem monomialTransform_comp_of_mem_posQuadrant (c₁ c₂ d₁ d₂ a₁ a₂ b₁ b₂ : ℝ)
    {x : Fin 2 → ℝ} (hx : x ∈ posQuadrant) :
    monomialTransform c₁ c₂ d₁ d₂ (monomialTransform a₁ a₂ b₁ b₂ x) =
      monomialTransform (a₁ * c₁ + b₁ * c₂) (a₂ * c₁ + b₂ * c₂)
        (a₁ * d₁ + b₁ * d₂) (a₂ * d₁ + b₂ * d₂) x := by
  ext i
  fin_cases i
  · simp only [monomialTransform_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact rpow_monomial_eval hx.1 hx.2 c₁ c₂
  · simp only [monomialTransform_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact rpow_monomial_eval hx.1 hx.2 d₁ d₂

/-- The identity exponent matrix gives the identity map on `Fin 2 → ℝ`. -/
theorem monomialTransform_id (x : Fin 2 → ℝ) :
    monomialTransform 1 0 0 1 x = x := by
  ext i
  fin_cases i <;> simp [monomialTransform_apply, Real.rpow_one, Real.rpow_zero]

/-- Explicit inverse of a nondegenerate monomial transformation:
when $\Delta = a_1 b_2 - a_2 b_1 \neq 0$, `monomialTransform (b₂ / Δ) (-a₂ / Δ) (-b₁ / Δ) (a₁ / Δ)`
is a left inverse on `posQuadrant`. -/
theorem monomialTransform_left_inv {a₁ a₂ b₁ b₂ : ℝ} (hΔ : a₁ * b₂ - a₂ * b₁ ≠ 0)
    {x : Fin 2 → ℝ} (hx : x ∈ posQuadrant) :
    monomialTransform (b₂ / (a₁ * b₂ - a₂ * b₁)) (-a₂ / (a₁ * b₂ - a₂ * b₁))
      (-b₁ / (a₁ * b₂ - a₂ * b₁)) (a₁ / (a₁ * b₂ - a₂ * b₁))
      (monomialTransform a₁ a₂ b₁ b₂ x) = x := by
  rw [monomialTransform_comp_of_mem_posQuadrant _ _ _ _ _ _ _ _ hx]
  have he1 : a₁ * (b₂ / (a₁ * b₂ - a₂ * b₁)) + b₁ * (-a₂ / (a₁ * b₂ - a₂ * b₁)) = 1 := by
    calc a₁ * (b₂ / (a₁ * b₂ - a₂ * b₁)) + b₁ * (-a₂ / (a₁ * b₂ - a₂ * b₁))
        = (a₁ * b₂ - a₂ * b₁) / (a₁ * b₂ - a₂ * b₁) := by ring
      _ = 1 := div_self hΔ
  have he2 : a₂ * (b₂ / (a₁ * b₂ - a₂ * b₁)) + b₂ * (-a₂ / (a₁ * b₂ - a₂ * b₁)) = 0 := by ring
  have he3 : a₁ * (-b₁ / (a₁ * b₂ - a₂ * b₁)) + b₁ * (a₁ / (a₁ * b₂ - a₂ * b₁)) = 0 := by ring
  have he4 : a₂ * (-b₁ / (a₁ * b₂ - a₂ * b₁)) + b₂ * (a₁ / (a₁ * b₂ - a₂ * b₁)) = 1 := by
    calc a₂ * (-b₁ / (a₁ * b₂ - a₂ * b₁)) + b₂ * (a₁ / (a₁ * b₂ - a₂ * b₁))
        = (a₁ * b₂ - a₂ * b₁) / (a₁ * b₂ - a₂ * b₁) := by ring
      _ = 1 := div_self hΔ
  rw [he1, he2, he3, he4, monomialTransform_id]

/-- Right inverse of a nondegenerate monomial transformation on `posQuadrant`. -/
theorem monomialTransform_right_inv {a₁ a₂ b₁ b₂ : ℝ} (hΔ : a₁ * b₂ - a₂ * b₁ ≠ 0)
    {x : Fin 2 → ℝ} (hx : x ∈ posQuadrant) :
    monomialTransform a₁ a₂ b₁ b₂
      (monomialTransform (b₂ / (a₁ * b₂ - a₂ * b₁)) (-a₂ / (a₁ * b₂ - a₂ * b₁))
        (-b₁ / (a₁ * b₂ - a₂ * b₁)) (a₁ / (a₁ * b₂ - a₂ * b₁)) x) = x := by
  rw [monomialTransform_comp_of_mem_posQuadrant _ _ _ _ _ _ _ _ hx]
  have he1 : b₂ / (a₁ * b₂ - a₂ * b₁) * a₁ + -b₁ / (a₁ * b₂ - a₂ * b₁) * a₂ = 1 := by
    calc b₂ / (a₁ * b₂ - a₂ * b₁) * a₁ + -b₁ / (a₁ * b₂ - a₂ * b₁) * a₂
        = (a₁ * b₂ - a₂ * b₁) / (a₁ * b₂ - a₂ * b₁) := by ring
      _ = 1 := div_self hΔ
  have he2 : -a₂ / (a₁ * b₂ - a₂ * b₁) * a₁ + a₁ / (a₁ * b₂ - a₂ * b₁) * a₂ = 0 := by ring
  have he3 : b₂ / (a₁ * b₂ - a₂ * b₁) * b₁ + -b₁ / (a₁ * b₂ - a₂ * b₁) * b₂ = 0 := by ring
  have he4 : -a₂ / (a₁ * b₂ - a₂ * b₁) * b₁ + a₁ / (a₁ * b₂ - a₂ * b₁) * b₂ = 1 := by
    calc -a₂ / (a₁ * b₂ - a₂ * b₁) * b₁ + a₁ / (a₁ * b₂ - a₂ * b₁) * b₂
        = (a₁ * b₂ - a₂ * b₁) / (a₁ * b₂ - a₂ * b₁) := by ring
      _ = 1 := div_self hΔ
  rw [he1, he2, he3, he4, monomialTransform_id]

private lemma differentiableAt_coord_rpow {x : Fin 2 → ℝ} (i : Fin 2) (hx : 0 < x i) (p : ℝ) :
    DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ y i ^ p) x := by
  have hcomp : (fun y : Fin 2 → ℝ ↦ y i ^ p) =
      (fun t : ℝ ↦ t ^ p) ∘ (fun y : Fin 2 → ℝ ↦ y i) := rfl
  rw [hcomp]
  exact ((Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))).comp_hasFDerivAt x
    (differentiableAt_apply i x).hasFDerivAt).differentiableAt

private lemma partialDeriv_coord_rpow_self {x : Fin 2 → ℝ} (i : Fin 2) (hx : 0 < x i) (p : ℝ) :
    partialDeriv i (fun y : Fin 2 → ℝ ↦ y i ^ p) x = p * x i ^ (p - 1) := by
  have hd := Real.hasDerivAt_rpow_const (x := x i) (p := p) (Or.inl (ne_of_gt hx))
  have hcomp : (fun y : Fin 2 → ℝ ↦ y i ^ p) =
      (fun t : ℝ ↦ t ^ p) ∘ (fun y : Fin 2 → ℝ ↦ y i) := rfl
  rw [hcomp, partialDeriv_comp_real i hd.differentiableAt (differentiableAt_apply i x),
    hd.deriv, partialDeriv_coord_self, mul_one]

private lemma partialDeriv_coord_rpow_of_ne {x : Fin 2 → ℝ} {i j : Fin 2} (hij : i ≠ j)
    (hx : 0 < x j) (p : ℝ) :
    partialDeriv i (fun y : Fin 2 → ℝ ↦ y j ^ p) x = 0 := by
  have hd := Real.hasDerivAt_rpow_const (x := x j) (p := p) (Or.inl (ne_of_gt hx))
  have hcomp : (fun y : Fin 2 → ℝ ↦ y j ^ p) =
      (fun t : ℝ ↦ t ^ p) ∘ (fun y : Fin 2 → ℝ ↦ y j) := rfl
  rw [hcomp, partialDeriv_comp_real i hd.differentiableAt (differentiableAt_apply j x),
    partialDeriv_coord_of_ne hij, mul_zero]

private lemma partialDeriv_zero_monomial (p q : ℝ) {x : Fin 2 → ℝ} (hx : x ∈ posQuadrant) :
    partialDeriv 0 (fun y : Fin 2 → ℝ ↦ y 0 ^ p * y 1 ^ q) x = p * x 0 ^ (p - 1) * x 1 ^ q := by
  rw [partialDeriv_mul 0 (differentiableAt_coord_rpow 0 hx.1 p)
      (differentiableAt_coord_rpow 1 hx.2 q),
    partialDeriv_coord_rpow_self 0 hx.1 p,
    partialDeriv_coord_rpow_of_ne (by decide) hx.2 q]
  ring

private lemma partialDeriv_one_monomial (p q : ℝ) {x : Fin 2 → ℝ} (hx : x ∈ posQuadrant) :
    partialDeriv 1 (fun y : Fin 2 → ℝ ↦ y 0 ^ p * y 1 ^ q) x = q * x 0 ^ p * x 1 ^ (q - 1) := by
  rw [partialDeriv_mul 1 (differentiableAt_coord_rpow 0 hx.1 p)
      (differentiableAt_coord_rpow 1 hx.2 q),
    partialDeriv_coord_rpow_of_ne (by decide) hx.1 p,
    partialDeriv_coord_rpow_self 1 hx.2 q]
  ring

/-- Pushforward of `monomialCoeff α β` under a monomial ansatz on `posQuadrant`:
$(\partial_0(x_0^{a_1}x_1^{a_2})\,\partial_1(x_0^{b_1}x_1^{b_2}) -
\partial_1(x_0^{a_1}x_1^{a_2})\,\partial_0(x_0^{b_1}x_1^{b_2}))\,x_0^\alpha x_1^\beta =
(a_1 b_2 - a_2 b_1)\,x_0^{a_1 + b_1 + \alpha - 1}\,x_1^{a_2 + b_2 + \beta - 1}$. -/
theorem planarPushforwardCoeff_monomial (α β a₁ a₂ b₁ b₂ : ℝ) {x : Fin 2 → ℝ}
    (hx : x ∈ posQuadrant) :
    planarPushforwardCoeff (monomialCoeff α β)
      (fun y ↦ y 0 ^ a₁ * y 1 ^ a₂) (fun y ↦ y 0 ^ b₁ * y 1 ^ b₂) x =
      (a₁ * b₂ - a₂ * b₁) * x 0 ^ (a₁ + b₁ + α - 1) * x 1 ^ (a₂ + b₂ + β - 1) := by
  rw [planarPushforwardCoeff_apply, monomialCoeff_apply,
    partialDeriv_zero_monomial a₁ a₂ hx, partialDeriv_one_monomial b₁ b₂ hx,
    partialDeriv_one_monomial a₁ a₂ hx, partialDeriv_zero_monomial b₁ b₂ hx]
  have h1 : x 0 ^ (a₁ - 1) * x 0 ^ b₁ * x 0 ^ α = x 0 ^ (a₁ + b₁ + α - 1) := by
    rw [← Real.rpow_add hx.1, ← Real.rpow_add hx.1]; congr 1; ring
  have h2 : x 1 ^ a₂ * x 1 ^ (b₂ - 1) * x 1 ^ β = x 1 ^ (a₂ + b₂ + β - 1) := by
    rw [← Real.rpow_add hx.2, ← Real.rpow_add hx.2]; congr 1; ring
  have h3 : x 0 ^ a₁ * x 0 ^ (b₁ - 1) * x 0 ^ α = x 0 ^ (a₁ + b₁ + α - 1) := by
    rw [← Real.rpow_add hx.1, ← Real.rpow_add hx.1]; congr 1; ring
  have h4 : x 1 ^ (a₂ - 1) * x 1 ^ b₂ * x 1 ^ β = x 1 ^ (a₂ + b₂ + β - 1) := by
    rw [← Real.rpow_add hx.2, ← Real.rpow_add hx.2]; congr 1; ring
  calc ((a₁ * x 0 ^ (a₁ - 1) * x 1 ^ a₂) * (b₂ * x 0 ^ b₁ * x 1 ^ (b₂ - 1)) -
          (a₂ * x 0 ^ a₁ * x 1 ^ (a₂ - 1)) * (b₁ * x 0 ^ (b₁ - 1) * x 1 ^ b₂)) *
        (x 0 ^ α * x 1 ^ β)
      = a₁ * b₂ * (x 0 ^ (a₁ - 1) * x 0 ^ b₁ * x 0 ^ α) *
          (x 1 ^ a₂ * x 1 ^ (b₂ - 1) * x 1 ^ β) -
        a₂ * b₁ * (x 0 ^ a₁ * x 0 ^ (b₁ - 1) * x 0 ^ α) *
          (x 1 ^ (a₂ - 1) * x 1 ^ b₂ * x 1 ^ β) := by ring
    _ = (a₁ * b₂ - a₂ * b₁) * x 0 ^ (a₁ + b₁ + α - 1) * x 1 ^ (a₂ + b₂ + β - 1) := by
        rw [h1, h2, h3, h4]; ring

private lemma two_rpow_eq_one_iff (r : ℝ) : (2 : ℝ) ^ r = 1 ↔ r = 0 := by
  constructor
  · intro h
    have hlog := congrArg Real.log h
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_one, mul_eq_zero] at hlog
    exact hlog.resolve_right (ne_of_gt (Real.log_pos (by norm_num)))
  · rintro rfl; exact Real.rpow_zero 2

/-- Algebraic Darboux system: a monomial transformation defines
Darboux coordinates on `posQuadrant` for $c = \lambda^\alpha \mu^\beta$ if and only if
$a_1 + b_1 + \alpha = 1$, $a_2 + b_2 + \beta = 1$, and $a_1 b_2 - a_2 b_1 = 1$. -/
theorem isPlanarDarbouxChart_monomial_iff (α β a₁ a₂ b₁ b₂ : ℝ) :
    IsPlanarDarbouxChart (monomialCoeff α β)
        (fun x ↦ x 0 ^ a₁ * x 1 ^ a₂) (fun x ↦ x 0 ^ b₁ * x 1 ^ b₂) posQuadrant ↔
      a₁ + b₁ + α = 1 ∧ a₂ + b₂ + β = 1 ∧ a₁ * b₂ - a₂ * b₁ = 1 := by
  constructor
  · intro h
    have h11 : (![1, 1] : Fin 2 → ℝ) ∈ posQuadrant := by
      simp [mem_posQuadrant_iff]
    have h21 : (![2, 1] : Fin 2 → ℝ) ∈ posQuadrant := by
      simp [mem_posQuadrant_iff]
    have h12 : (![1, 2] : Fin 2 → ℝ) ∈ posQuadrant := by
      simp [mem_posQuadrant_iff]
    have e11 := h ![1, 1] h11
    rw [planarPushforwardCoeff_monomial α β a₁ a₂ b₁ b₂ h11] at e11
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.one_rpow, mul_one] at e11
    have e21 := h ![2, 1] h21
    rw [planarPushforwardCoeff_monomial α β a₁ a₂ b₁ b₂ h21] at e21
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.one_rpow, mul_one, e11,
      one_mul] at e21
    have e12 := h ![1, 2] h12
    rw [planarPushforwardCoeff_monomial α β a₁ a₂ b₁ b₂ h12] at e12
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.one_rpow, mul_one, e11,
      one_mul] at e12
    have ha : a₁ + b₁ + α = 1 := by linarith [(two_rpow_eq_one_iff _).mp e21]
    have hb : a₂ + b₂ + β = 1 := by linarith [(two_rpow_eq_one_iff _).mp e12]
    exact ⟨ha, hb, e11⟩
  · rintro ⟨ha, hb, hdet⟩ x hx
    rw [planarPushforwardCoeff_monomial α β a₁ a₂ b₁ b₂ hx, hdet]
    have ha0 : a₁ + b₁ + α - 1 = 0 := by linarith
    have hb0 : a₂ + b₂ + β - 1 = 0 := by linarith
    rw [ha0, hb0, Real.rpow_zero, Real.rpow_zero, mul_one, mul_one]

end MonomialAnsatz

/-! ### 4. Lemma 2, logarithmic case $(\alpha, \beta) = (1, 1)$, and
$(\alpha, \beta) = (0, 0)$ -/

section Lemma2AndSpecializations

/-- First one-parameter family of monomial Darboux transformations (`\label{1.8}`, for
$\alpha \neq 1$), parametrized by `a₁`. -/
noncomputable def monomialDarboux1 (α β a₁ : ℝ) : (Fin 2 → ℝ) → Fin 2 → ℝ :=
  monomialTransform a₁ ((a₁ * (1 - β) - 1) / (1 - α))
    (1 - α - a₁) (((1 - β) * (1 - α - a₁) + 1) / (1 - α))

theorem monomialDarboux1_def (α β a₁ : ℝ) :
    monomialDarboux1 α β a₁ =
      monomialTransform a₁ ((a₁ * (1 - β) - 1) / (1 - α))
        (1 - α - a₁) (((1 - β) * (1 - α - a₁) + 1) / (1 - α)) := by rfl

@[simp, grind =] theorem monomialDarboux1_apply (α β a₁ : ℝ) (x : Fin 2 → ℝ) :
    monomialDarboux1 α β a₁ x =
      ![x 0 ^ a₁ * x 1 ^ ((a₁ * (1 - β) - 1) / (1 - α)),
        x 0 ^ (1 - α - a₁) * x 1 ^ (((1 - β) * (1 - α - a₁) + 1) / (1 - α))] := by rfl

/-- Second one-parameter family of monomial Darboux transformations (`\label{1.9}`, for
$\beta \neq 1$), parametrized by `b₂`. -/
noncomputable def monomialDarboux2 (α β b₂ : ℝ) : (Fin 2 → ℝ) → Fin 2 → ℝ :=
  monomialTransform (((1 - α) * (1 - β - b₂) + 1) / (1 - β))
    (1 - β - b₂) ((b₂ * (1 - α) - 1) / (1 - β)) b₂

theorem monomialDarboux2_def (α β b₂ : ℝ) :
    monomialDarboux2 α β b₂ =
      monomialTransform (((1 - α) * (1 - β - b₂) + 1) / (1 - β))
        (1 - β - b₂) ((b₂ * (1 - α) - 1) / (1 - β)) b₂ := by rfl

@[simp, grind =] theorem monomialDarboux2_apply (α β b₂ : ℝ) (x : Fin 2 → ℝ) :
    monomialDarboux2 α β b₂ x =
      ![x 0 ^ (((1 - α) * (1 - β - b₂) + 1) / (1 - β)) * x 1 ^ (1 - β - b₂),
        x 0 ^ ((b₂ * (1 - α) - 1) / (1 - β)) * x 1 ^ b₂] := by rfl

/-- Lemma 2 (`\label{D}`, branch `\label{1.8}`): for $\alpha \neq 1$, the monomial transformation
(`1.7`) defines Darboux coordinates on `posQuadrant` for $c = \lambda^\alpha \mu^\beta$ iff
$a_2, b_1, b_2$ satisfy (`1.8`). -/
theorem isPlanarDarbouxChart_monomial_iff_of_ne_one_left {α : ℝ} (hα : α ≠ 1)
    (β a₁ a₂ b₁ b₂ : ℝ) :
    IsPlanarDarbouxChart (monomialCoeff α β)
        (fun x ↦ x 0 ^ a₁ * x 1 ^ a₂) (fun x ↦ x 0 ^ b₁ * x 1 ^ b₂) posQuadrant ↔
      a₂ = (a₁ * (1 - β) - 1) / (1 - α) ∧
        b₁ = 1 - α - a₁ ∧
        b₂ = ((1 - β) * (1 - α - a₁) + 1) / (1 - α) := by
  rw [isPlanarDarbouxChart_monomial_iff]
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  constructor
  · rintro ⟨ha, hb, hdet⟩
    have hb1 : b₁ = 1 - α - a₁ := by linarith
    have hb2 : b₂ = 1 - β - a₂ := by linarith
    have ha2 : a₂ = (a₁ * (1 - β) - 1) / (1 - α) := by
      rw [hb1, hb2] at hdet
      have hlin : a₁ * (1 - β) - a₂ * (1 - α) = 1 := by linarith [show a₁ * (1 - β - a₂) -
        a₂ * (1 - α - a₁) = a₁ * (1 - β) - a₂ * (1 - α) by ring]
      field_simp [h1α]
      linarith
    refine ⟨ha2, hb1, ?_⟩
    rw [hb2, ha2]
    field_simp [h1α]
    ring
  · rintro ⟨ha2, hb1, hb2⟩
    refine ⟨by linarith, ?_, ?_⟩
    · rw [ha2, hb2]; field_simp [h1α]; ring
    · rw [ha2, hb1, hb2]; field_simp [h1α]; ring

/-- Lemma 2 (`\label{D}`, branch `\label{1.9}`): for $\beta \neq 1$, the monomial transformation
(`1.7`) defines Darboux coordinates on `posQuadrant` for $c = \lambda^\alpha \mu^\beta$ iff
$a_1, a_2, b_1$ satisfy (`1.9`). -/
theorem isPlanarDarbouxChart_monomial_iff_of_ne_one_right {β : ℝ} (hβ : β ≠ 1)
    (α a₁ a₂ b₁ b₂ : ℝ) :
    IsPlanarDarbouxChart (monomialCoeff α β)
        (fun x ↦ x 0 ^ a₁ * x 1 ^ a₂) (fun x ↦ x 0 ^ b₁ * x 1 ^ b₂) posQuadrant ↔
      a₁ = ((1 - α) * (1 - β - b₂) + 1) / (1 - β) ∧
        a₂ = 1 - β - b₂ ∧
        b₁ = (b₂ * (1 - α) - 1) / (1 - β) := by
  rw [isPlanarDarbouxChart_monomial_iff]
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ.symm
  constructor
  · rintro ⟨ha, hb, hdet⟩
    have ha1 : a₁ = 1 - α - b₁ := by linarith
    have ha2 : a₂ = 1 - β - b₂ := by linarith
    have hb1 : b₁ = (b₂ * (1 - α) - 1) / (1 - β) := by
      rw [ha1, ha2] at hdet
      have hlin : b₂ * (1 - α) - b₁ * (1 - β) = 1 := by linarith [show (1 - α - b₁) * b₂ -
        (1 - β - b₂) * b₁ = b₂ * (1 - α) - b₁ * (1 - β) by ring]
      field_simp [h1β]
      linarith
    refine ⟨?_, ha2, hb1⟩
    rw [ha1, hb1]
    field_simp [h1β]
    ring
  · rintro ⟨ha1, ha2, hb1⟩
    refine ⟨?_, by linarith, ?_⟩
    · rw [ha1, hb1]; field_simp [h1β]; ring
    · rw [ha1, ha2, hb1]; field_simp [h1β]; ring

/-- In particular, `monomialDarboux1 α β a₁` is a planar Darboux chart on `posQuadrant` whenever
$\alpha \neq 1$. -/
theorem isPlanarDarbouxChart_monomialDarboux1 {α : ℝ} (hα : α ≠ 1) (β a₁ : ℝ) :
    IsPlanarDarbouxChart (monomialCoeff α β)
      (fun x ↦ monomialDarboux1 α β a₁ x 0) (fun x ↦ monomialDarboux1 α β a₁ x 1) posQuadrant := by
  simpa [monomialDarboux1_apply] using
    (isPlanarDarbouxChart_monomial_iff_of_ne_one_left hα β a₁
      ((a₁ * (1 - β) - 1) / (1 - α)) (1 - α - a₁)
      (((1 - β) * (1 - α - a₁) + 1) / (1 - α))).mpr ⟨rfl, rfl, rfl⟩

/-- In particular, `monomialDarboux2 α β b₂` is a planar Darboux chart on `posQuadrant` whenever
$\beta \neq 1$. -/
theorem isPlanarDarbouxChart_monomialDarboux2 {β : ℝ} (hβ : β ≠ 1) (α b₂ : ℝ) :
    IsPlanarDarbouxChart (monomialCoeff α β)
      (fun x ↦ monomialDarboux2 α β b₂ x 0) (fun x ↦ monomialDarboux2 α β b₂ x 1) posQuadrant := by
  simpa [monomialDarboux2_apply] using
    (isPlanarDarbouxChart_monomial_iff_of_ne_one_right hβ α
      (((1 - α) * (1 - β - b₂) + 1) / (1 - β)) (1 - β - b₂)
      ((b₂ * (1 - α) - 1) / (1 - β)) b₂).mpr ⟨rfl, rfl, rfl⟩

/-- Non-existence of monomial Darboux transformations for $(\alpha, \beta) = (1, 1)$ (L447–448):
no exponents `(a₁, a₂, b₁, b₂)` satisfy the Darboux condition. -/
theorem not_exists_monomialDarboux_one_one :
    ¬ ∃ a₁ a₂ b₁ b₂ : ℝ, IsPlanarDarbouxChart (monomialCoeff 1 1)
      (fun x ↦ x 0 ^ a₁ * x 1 ^ a₂) (fun x ↦ x 0 ^ b₁ * x 1 ^ b₂) posQuadrant := by
  rintro ⟨a₁, a₂, b₁, b₂, h⟩
  obtain ⟨ha, hb, hdet⟩ := (isPlanarDarbouxChart_monomial_iff 1 1 a₁ a₂ b₁ b₂).mp h
  have hb1 : b₁ = -a₁ := by linarith
  have hb2 : b₂ = -a₂ := by linarith
  rw [hb1, hb2] at hdet
  linarith [show a₁ * -a₂ - a₂ * -a₁ = 0 by ring]

/-- The logarithmic coordinate transformation $(\lambda, \mu) \mapsto (\ln \lambda, \ln \mu)$ on
`posQuadrant`. -/
noncomputable def logTransform (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![Real.log (x 0), Real.log (x 1)]

theorem logTransform_def : logTransform = fun x ↦ ![Real.log (x 0), Real.log (x 1)] := by rfl

@[simp, grind =] theorem logTransform_apply (x : Fin 2 → ℝ) :
    logTransform x = ![Real.log (x 0), Real.log (x 1)] := by rfl

/-- Logarithmic Darboux chart for $(\alpha, \beta) = (1, 1)$ (L449–450):
$\bar{\lambda} = \ln \lambda$, $\bar{\mu} = \ln \mu$ defines Darboux coordinates on `posQuadrant`
for $c(\lambda, \mu) = \lambda \mu$. -/
theorem isPlanarDarbouxChart_log_one_one :
    IsPlanarDarbouxChart (monomialCoeff 1 1)
      (fun x ↦ Real.log (x 0)) (fun x ↦ Real.log (x 1)) posQuadrant := by
  intro x hx
  have hd0 : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ y 0) x := differentiableAt_apply 0 x
  have hd1 : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ y 1) x := differentiableAt_apply 1 x
  have hlog0 : DifferentiableAt ℝ Real.log (x 0) := Real.differentiableAt_log (ne_of_gt hx.1)
  have hlog1 : DifferentiableAt ℝ Real.log (x 1) := Real.differentiableAt_log (ne_of_gt hx.2)
  have hp00 : partialDeriv 0 (fun y : Fin 2 → ℝ ↦ Real.log (y 0)) x = (x 0)⁻¹ := by
    change partialDeriv 0 (Real.log ∘ fun y : Fin 2 → ℝ ↦ y 0) x = (x 0)⁻¹
    rw [partialDeriv_comp_real 0 hlog0 hd0, Real.deriv_log, partialDeriv_coord_self, mul_one]
  have hp10 : partialDeriv 1 (fun y : Fin 2 → ℝ ↦ Real.log (y 0)) x = 0 := by
    change partialDeriv 1 (Real.log ∘ fun y : Fin 2 → ℝ ↦ y 0) x = 0
    rw [partialDeriv_comp_real 1 hlog0 hd0, partialDeriv_coord_of_ne (by decide), mul_zero]
  have hp01 : partialDeriv 0 (fun y : Fin 2 → ℝ ↦ Real.log (y 1)) x = 0 := by
    change partialDeriv 0 (Real.log ∘ fun y : Fin 2 → ℝ ↦ y 1) x = 0
    rw [partialDeriv_comp_real 0 hlog1 hd1, partialDeriv_coord_of_ne (by decide), mul_zero]
  have hp11 : partialDeriv 1 (fun y : Fin 2 → ℝ ↦ Real.log (y 1)) x = (x 1)⁻¹ := by
    change partialDeriv 1 (Real.log ∘ fun y : Fin 2 → ℝ ↦ y 1) x = (x 1)⁻¹
    rw [partialDeriv_comp_real 1 hlog1 hd1, Real.deriv_log, partialDeriv_coord_self, mul_one]
  rw [planarPushforwardCoeff_apply, monomialCoeff_apply, hp00, hp11, hp10, hp01,
    Real.rpow_one, Real.rpow_one]
  field_simp [ne_of_gt hx.1, ne_of_gt hx.2]
  ring

/-- The open axes-complement $\{(\lambda, \mu) \in \mathbb{R}^2 \mid \lambda \neq 0 \land
\mu \neq 0\}$. -/
def nonZeroAxes : Set (Fin 2 → ℝ) :=
  {x | x 0 ≠ 0 ∧ x 1 ≠ 0}

theorem nonZeroAxes_def : nonZeroAxes = {x : Fin 2 → ℝ | x 0 ≠ 0 ∧ x 1 ≠ 0} := by rfl

@[simp, grind =] theorem mem_nonZeroAxes_iff {x : Fin 2 → ℝ} :
    x ∈ nonZeroAxes ↔ x 0 ≠ 0 ∧ x 1 ≠ 0 := Iff.rfl

/-- Logarithmic Darboux chart on `nonZeroAxes` for $(\alpha, \beta) = (1, 1)$:
$\bar{\lambda} = \ln|\lambda|$, $\bar{\mu} = \ln|\mu|$ defines Darboux coordinates on
`nonZeroAxes` for $c(\lambda, \mu) = \lambda \mu$. -/
theorem isPlanarDarbouxChart_log_abs_one_one :
    IsPlanarDarbouxChart (monomialCoeff 1 1)
      (fun x ↦ Real.log |x 0|) (fun x ↦ Real.log |x 1|) nonZeroAxes := by
  intro x hx
  have hd0 : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ y 0) x := differentiableAt_apply 0 x
  have hd1 : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ y 1) x := differentiableAt_apply 1 x
  have hlog0 : DifferentiableAt ℝ Real.log (x 0) := Real.differentiableAt_log hx.1
  have hlog1 : DifferentiableAt ℝ Real.log (x 1) := Real.differentiableAt_log hx.2
  have heq0 : (fun y : Fin 2 → ℝ ↦ Real.log |y 0|) = Real.log ∘ (fun y : Fin 2 → ℝ ↦ y 0) :=
    funext fun y ↦ Real.log_abs (y 0)
  have heq1 : (fun y : Fin 2 → ℝ ↦ Real.log |y 1|) = Real.log ∘ (fun y : Fin 2 → ℝ ↦ y 1) :=
    funext fun y ↦ Real.log_abs (y 1)
  have hp00 : partialDeriv 0 (fun y : Fin 2 → ℝ ↦ Real.log |y 0|) x = (x 0)⁻¹ := by
    rw [heq0, partialDeriv_comp_real 0 hlog0 hd0, Real.deriv_log, partialDeriv_coord_self, mul_one]
  have hp10 : partialDeriv 1 (fun y : Fin 2 → ℝ ↦ Real.log |y 0|) x = 0 := by
    rw [heq0, partialDeriv_comp_real 1 hlog0 hd0, partialDeriv_coord_of_ne (by decide), mul_zero]
  have hp01 : partialDeriv 0 (fun y : Fin 2 → ℝ ↦ Real.log |y 1|) x = 0 := by
    rw [heq1, partialDeriv_comp_real 0 hlog1 hd1, partialDeriv_coord_of_ne (by decide), mul_zero]
  have hp11 : partialDeriv 1 (fun y : Fin 2 → ℝ ↦ Real.log |y 1|) x = (x 1)⁻¹ := by
    rw [heq1, partialDeriv_comp_real 1 hlog1 hd1, Real.deriv_log, partialDeriv_coord_self, mul_one]
  rw [planarPushforwardCoeff_apply, monomialCoeff_apply, hp00, hp11, hp10, hp01,
    Real.rpow_one, Real.rpow_one]
  field_simp [hx.1, hx.2]
  ring

/-- The one-parameter canonical monomial transformation:
$(\lambda, \mu) \mapsto (\lambda^{\alpha_1} \mu^{\alpha_1 - 1},
\lambda^{1 - \alpha_1} \mu^{2 - \alpha_1})$. -/
noncomputable def canonicalMonomialTransform (α₁ : ℝ) : (Fin 2 → ℝ) → Fin 2 → ℝ :=
  monomialTransform α₁ (α₁ - 1) (1 - α₁) (2 - α₁)

theorem canonicalMonomialTransform_def (α₁ : ℝ) :
    canonicalMonomialTransform α₁ = monomialTransform α₁ (α₁ - 1) (1 - α₁) (2 - α₁) := by rfl

@[simp, grind =] theorem canonicalMonomialTransform_apply (α₁ : ℝ) (x : Fin 2 → ℝ) :
    canonicalMonomialTransform α₁ x =
      ![x 0 ^ α₁ * x 1 ^ (α₁ - 1), x 0 ^ (1 - α₁) * x 1 ^ (2 - α₁)] := by rfl

/-- Specialization of (`1.8`) to $(\alpha, \beta) = (0, 0)$ yields (`1.11`). -/
theorem monomialDarboux1_zero_zero (a₁ : ℝ) :
    monomialDarboux1 0 0 a₁ = canonicalMonomialTransform a₁ := by
  rw [monomialDarboux1_def, canonicalMonomialTransform_def]
  congr 1 <;> ring

/-- Every `canonicalMonomialTransform a₁` is canonical (`IsPlanarDarbouxChart (fun _ ↦ 1)`) on
`posQuadrant`. -/
theorem isPlanarDarbouxChart_canonicalMonomialTransform (a₁ : ℝ) :
    IsPlanarDarbouxChart (fun _ ↦ 1)
      (fun x ↦ canonicalMonomialTransform a₁ x 0)
      (fun x ↦ canonicalMonomialTransform a₁ x 1) posQuadrant := by
  have h00 : monomialCoeff 0 0 = fun _ : Fin 2 → ℝ ↦ 1 := funext fun x ↦ by
    simp [monomialCoeff_apply, Real.rpow_zero]
  have h := isPlanarDarbouxChart_monomialDarboux1 (zero_ne_one : (0 : ℝ) ≠ 1) 0 a₁
  rwa [h00, monomialDarboux1_zero_zero] at h

/-- Left inverse of `canonicalMonomialTransform a₁` on `posQuadrant`:
$(\bar{\lambda}, \bar{\mu}) \mapsto (\bar{\lambda}^{2 - a_1}\bar{\mu}^{1 - a_1},
\bar{\lambda}^{a_1 - 1}\bar{\mu}^{a_1})$. -/
theorem canonicalMonomialTransform_left_inv (a₁ : ℝ) {x : Fin 2 → ℝ} (hx : x ∈ posQuadrant) :
    monomialTransform (2 - a₁) (1 - a₁) (a₁ - 1) a₁ (canonicalMonomialTransform a₁ x) = x := by
  have hΔ : a₁ * (2 - a₁) - (a₁ - 1) * (1 - a₁) = 1 := by ring
  have hne : a₁ * (2 - a₁) - (a₁ - 1) * (1 - a₁) ≠ 0 := by rw [hΔ]; exact one_ne_zero
  have hinv := monomialTransform_left_inv hne hx
  simpa [canonicalMonomialTransform_def, hΔ] using hinv

/-- Right inverse of `canonicalMonomialTransform a₁` on `posQuadrant`. -/
theorem canonicalMonomialTransform_right_inv (a₁ : ℝ) {x : Fin 2 → ℝ} (hx : x ∈ posQuadrant) :
    canonicalMonomialTransform a₁ (monomialTransform (2 - a₁) (1 - a₁) (a₁ - 1) a₁ x) = x := by
  have hΔ : a₁ * (2 - a₁) - (a₁ - 1) * (1 - a₁) = 1 := by ring
  have hne : a₁ * (2 - a₁) - (a₁ - 1) * (1 - a₁) ≠ 0 := by rw [hΔ]; exact one_ne_zero
  have hinv := monomialTransform_right_inv hne hx
  simpa [canonicalMonomialTransform_def, hΔ] using hinv

end Lemma2AndSpecializations

/-! ### 5. Lemma 3 -/

section Lemma3

private lemma monomialDarboux1_det {α : ℝ} (hα : α ≠ 1) (β a₁ : ℝ) :
    a₁ * (((1 - β) * (1 - α - a₁) + 1) / (1 - α)) -
      ((a₁ * (1 - β) - 1) / (1 - α)) * (1 - α - a₁) = 1 := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  field_simp [h1α]; ring

private lemma monomialDarboux2_det {β : ℝ} (hβ : β ≠ 1) (α b₂ : ℝ) :
    (((1 - α) * (1 - β - b₂) + 1) / (1 - β)) * b₂ -
      (1 - β - b₂) * ((b₂ * (1 - α) - 1) / (1 - β)) = 1 := by
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ.symm
  field_simp [h1β]; ring

/-- Explicit inverse of `monomialDarboux1 α β a₁` on `posQuadrant` when $\alpha \neq 1$. -/
noncomputable def monomialDarboux1Inv (α β a₁ : ℝ) : (Fin 2 → ℝ) → Fin 2 → ℝ :=
  monomialTransform (((1 - β) * (1 - α - a₁) + 1) / (1 - α))
    (-((a₁ * (1 - β) - 1) / (1 - α))) (-(1 - α - a₁)) a₁

theorem monomialDarboux1Inv_def (α β a₁ : ℝ) :
    monomialDarboux1Inv α β a₁ =
      monomialTransform (((1 - β) * (1 - α - a₁) + 1) / (1 - α))
        (-((a₁ * (1 - β) - 1) / (1 - α))) (-(1 - α - a₁)) a₁ := by rfl

@[simp, grind =] theorem monomialDarboux1Inv_apply (α β a₁ : ℝ) (x : Fin 2 → ℝ) :
    monomialDarboux1Inv α β a₁ x =
      ![x 0 ^ (((1 - β) * (1 - α - a₁) + 1) / (1 - α)) *
          x 1 ^ (-((a₁ * (1 - β) - 1) / (1 - α))),
        x 0 ^ (-(1 - α - a₁)) * x 1 ^ a₁] := by rfl

theorem monomialDarboux1_left_inv {α : ℝ} (hα : α ≠ 1) (β a₁ : ℝ) {x : Fin 2 → ℝ}
    (hx : x ∈ posQuadrant) :
    monomialDarboux1Inv α β a₁ (monomialDarboux1 α β a₁ x) = x := by
  have hΔ := monomialDarboux1_det hα β a₁
  have hne : a₁ * (((1 - β) * (1 - α - a₁) + 1) / (1 - α)) -
      ((a₁ * (1 - β) - 1) / (1 - α)) * (1 - α - a₁) ≠ 0 := by rw [hΔ]; exact one_ne_zero
  simpa [monomialDarboux1_def, monomialDarboux1Inv_def, hΔ] using
    monomialTransform_left_inv hne hx

theorem monomialDarboux1_right_inv {α : ℝ} (hα : α ≠ 1) (β a₁ : ℝ) {x : Fin 2 → ℝ}
    (hx : x ∈ posQuadrant) :
    monomialDarboux1 α β a₁ (monomialDarboux1Inv α β a₁ x) = x := by
  have hΔ := monomialDarboux1_det hα β a₁
  have hne : a₁ * (((1 - β) * (1 - α - a₁) + 1) / (1 - α)) -
      ((a₁ * (1 - β) - 1) / (1 - α)) * (1 - α - a₁) ≠ 0 := by rw [hΔ]; exact one_ne_zero
  simpa [monomialDarboux1_def, monomialDarboux1Inv_def, hΔ] using
    monomialTransform_right_inv hne hx

/-- Explicit inverse of `monomialDarboux2 α β b₂` on `posQuadrant` when $\beta \neq 1$. -/
noncomputable def monomialDarboux2Inv (α β b₂ : ℝ) : (Fin 2 → ℝ) → Fin 2 → ℝ :=
  monomialTransform b₂ (-(1 - β - b₂)) (-((b₂ * (1 - α) - 1) / (1 - β)))
    (((1 - α) * (1 - β - b₂) + 1) / (1 - β))

theorem monomialDarboux2Inv_def (α β b₂ : ℝ) :
    monomialDarboux2Inv α β b₂ =
      monomialTransform b₂ (-(1 - β - b₂)) (-((b₂ * (1 - α) - 1) / (1 - β)))
        (((1 - α) * (1 - β - b₂) + 1) / (1 - β)) := by rfl

@[simp, grind =] theorem monomialDarboux2Inv_apply (α β b₂ : ℝ) (x : Fin 2 → ℝ) :
    monomialDarboux2Inv α β b₂ x =
      ![x 0 ^ b₂ * x 1 ^ (-(1 - β - b₂)),
        x 0 ^ (-((b₂ * (1 - α) - 1) / (1 - β))) *
          x 1 ^ (((1 - α) * (1 - β - b₂) + 1) / (1 - β))] := by rfl

theorem monomialDarboux2_left_inv {β : ℝ} (hβ : β ≠ 1) (α b₂ : ℝ) {x : Fin 2 → ℝ}
    (hx : x ∈ posQuadrant) :
    monomialDarboux2Inv α β b₂ (monomialDarboux2 α β b₂ x) = x := by
  have hΔ := monomialDarboux2_det hβ α b₂
  have hne : (((1 - α) * (1 - β - b₂) + 1) / (1 - β)) * b₂ -
      (1 - β - b₂) * ((b₂ * (1 - α) - 1) / (1 - β)) ≠ 0 := by rw [hΔ]; exact one_ne_zero
  simpa [monomialDarboux2_def, monomialDarboux2Inv_def, hΔ] using
    monomialTransform_left_inv hne hx

theorem monomialDarboux2_right_inv {β : ℝ} (hβ : β ≠ 1) (α b₂ : ℝ) {x : Fin 2 → ℝ}
    (hx : x ∈ posQuadrant) :
    monomialDarboux2 α β b₂ (monomialDarboux2Inv α β b₂ x) = x := by
  have hΔ := monomialDarboux2_det hβ α b₂
  have hne : (((1 - α) * (1 - β - b₂) + 1) / (1 - β)) * b₂ -
      (1 - β - b₂) * ((b₂ * (1 - α) - 1) / (1 - β)) ≠ 0 := by rw [hΔ]; exact one_ne_zero
  simpa [monomialDarboux2_def, monomialDarboux2Inv_def, hΔ] using
    monomialTransform_right_inv hne hx

/-- Lemma 3 (`\label{DD}`, transition map `\label{1.12}` for $\alpha \neq 1$):
relating two Darboux charts `monomialDarboux1 α β a₁_bar` and `monomialDarboux1 α β a₁_tilde` on
`posQuadrant` produces the canonical monomial transformation `canonicalMonomialTransform α₁` with
$\alpha_1 = 1 + (\bar{a}_1 - \tilde{a}_1)/(1 - \alpha)$. -/
theorem monomialDarboux1_transition {α : ℝ} (hα : α ≠ 1) (β a₁_bar a₁_tilde : ℝ)
    {y : Fin 2 → ℝ} (hy : y ∈ posQuadrant) :
    monomialDarboux1 α β a₁_bar (monomialDarboux1Inv α β a₁_tilde y) =
      canonicalMonomialTransform (1 + (a₁_bar - a₁_tilde) / (1 - α)) y := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  rw [monomialDarboux1_def, monomialDarboux1Inv_def,
    monomialTransform_comp_of_mem_posQuadrant _ _ _ _ _ _ _ _ hy, canonicalMonomialTransform_def]
  have he1 : (((1 - β) * (1 - α - a₁_tilde) + 1) / (1 - α)) * a₁_bar +
      (-(1 - α - a₁_tilde)) * ((a₁_bar * (1 - β) - 1) / (1 - α)) =
      1 + (a₁_bar - a₁_tilde) / (1 - α) := by field_simp [h1α]; ring
  have he2 : (-((a₁_tilde * (1 - β) - 1) / (1 - α))) * a₁_bar +
      a₁_tilde * ((a₁_bar * (1 - β) - 1) / (1 - α)) =
      1 + (a₁_bar - a₁_tilde) / (1 - α) - 1 := by field_simp [h1α]; ring
  have he3 : (((1 - β) * (1 - α - a₁_tilde) + 1) / (1 - α)) * (1 - α - a₁_bar) +
      (-(1 - α - a₁_tilde)) * (((1 - β) * (1 - α - a₁_bar) + 1) / (1 - α)) =
      1 - (1 + (a₁_bar - a₁_tilde) / (1 - α)) := by field_simp [h1α]; ring
  have he4 : (-((a₁_tilde * (1 - β) - 1) / (1 - α))) * (1 - α - a₁_bar) +
      a₁_tilde * (((1 - β) * (1 - α - a₁_bar) + 1) / (1 - α)) =
      2 - (1 + (a₁_bar - a₁_tilde) / (1 - α)) := by field_simp [h1α]; ring
  rw [he1, he2, he3, he4]

/-- The transition map (`1.12`) between two `monomialDarboux1` charts is canonical on
`posQuadrant`. -/
theorem isPlanarDarbouxChart_monomialDarboux1_transition (α a₁_bar a₁_tilde : ℝ) :
    IsPlanarDarbouxChart (fun _ ↦ 1)
      (fun y ↦ canonicalMonomialTransform (1 + (a₁_bar - a₁_tilde) / (1 - α)) y 0)
      (fun y ↦ canonicalMonomialTransform (1 + (a₁_bar - a₁_tilde) / (1 - α)) y 1)
      posQuadrant :=
  isPlanarDarbouxChart_canonicalMonomialTransform _

/-- Inverse of the transition map (`1.12`) on `posQuadrant`. -/
theorem monomialDarboux1_transition_inv (α a₁_bar a₁_tilde : ℝ)
    {y : Fin 2 → ℝ} (hy : y ∈ posQuadrant) :
    let α₁ := 1 + (a₁_bar - a₁_tilde) / (1 - α)
    monomialTransform (2 - α₁) (1 - α₁) (α₁ - 1) α₁
      (canonicalMonomialTransform α₁ y) = y :=
  canonicalMonomialTransform_left_inv _ hy

/-- Lemma 3 (`\label{DD}`, transition map `\label{1.121}` for $\beta \neq 1$):
relating two Darboux charts `monomialDarboux2 α β b₂_bar` and `monomialDarboux2 α β b₂_tilde` on
`posQuadrant` produces the canonical monomial transformation `canonicalMonomialTransform α₂` with
$\alpha_2 = 1 + (\bar{a}_2 - \tilde{a}_2)/(1 - \beta) = 1 - (\bar{b}_2 - \tilde{b}_2)/(1 - \beta)$,
where $\bar{a}_2 = 1 - \beta - \bar{b}_2$ and $\tilde{a}_2 = 1 - \beta - \tilde{b}_2$. -/
theorem monomialDarboux2_transition {β : ℝ} (hβ : β ≠ 1) (α b₂_bar b₂_tilde : ℝ)
    {y : Fin 2 → ℝ} (hy : y ∈ posQuadrant) :
    let a₂_bar := 1 - β - b₂_bar
    let a₂_tilde := 1 - β - b₂_tilde
    monomialDarboux2 α β b₂_bar (monomialDarboux2Inv α β b₂_tilde y) =
      canonicalMonomialTransform (1 + (a₂_bar - a₂_tilde) / (1 - β)) y := by
  dsimp only
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ.symm
  rw [monomialDarboux2_def, monomialDarboux2Inv_def,
    monomialTransform_comp_of_mem_posQuadrant _ _ _ _ _ _ _ _ hy, canonicalMonomialTransform_def]
  have he1 : b₂_tilde * (((1 - α) * (1 - β - b₂_bar) + 1) / (1 - β)) +
      (-((b₂_tilde * (1 - α) - 1) / (1 - β))) * (1 - β - b₂_bar) =
      1 + ((1 - β - b₂_bar) - (1 - β - b₂_tilde)) / (1 - β) := by field_simp [h1β]; ring
  have he2 : (-(1 - β - b₂_tilde)) * (((1 - α) * (1 - β - b₂_bar) + 1) / (1 - β)) +
      (((1 - α) * (1 - β - b₂_tilde) + 1) / (1 - β)) * (1 - β - b₂_bar) =
      1 + ((1 - β - b₂_bar) - (1 - β - b₂_tilde)) / (1 - β) - 1 := by field_simp [h1β]; ring
  have he3 : b₂_tilde * ((b₂_bar * (1 - α) - 1) / (1 - β)) +
      (-((b₂_tilde * (1 - α) - 1) / (1 - β))) * b₂_bar =
      1 - (1 + ((1 - β - b₂_bar) - (1 - β - b₂_tilde)) / (1 - β)) := by field_simp [h1β]; ring
  have he4 : (-(1 - β - b₂_tilde)) * ((b₂_bar * (1 - α) - 1) / (1 - β)) +
      (((1 - α) * (1 - β - b₂_tilde) + 1) / (1 - β)) * b₂_bar =
      2 - (1 + ((1 - β - b₂_bar) - (1 - β - b₂_tilde)) / (1 - β)) := by field_simp [h1β]; ring
  rw [he1, he2, he3, he4]

/-- The transition map (`1.121`) between two `monomialDarboux2` charts is canonical on
`posQuadrant`. -/
theorem isPlanarDarbouxChart_monomialDarboux2_transition (β b₂_bar b₂_tilde : ℝ) :
    let a₂_bar := 1 - β - b₂_bar
    let a₂_tilde := 1 - β - b₂_tilde
    IsPlanarDarbouxChart (fun _ ↦ 1)
      (fun y ↦ canonicalMonomialTransform (1 + (a₂_bar - a₂_tilde) / (1 - β)) y 0)
      (fun y ↦ canonicalMonomialTransform (1 + (a₂_bar - a₂_tilde) / (1 - β)) y 1)
      posQuadrant :=
  isPlanarDarbouxChart_canonicalMonomialTransform _

/-- Inverse of the transition map (`1.121`) on `posQuadrant`. -/
theorem monomialDarboux2_transition_inv (β b₂_bar b₂_tilde : ℝ)
    {y : Fin 2 → ℝ} (hy : y ∈ posQuadrant) :
    let a₂_bar := 1 - β - b₂_bar
    let a₂_tilde := 1 - β - b₂_tilde
    let α₂ := 1 + (a₂_bar - a₂_tilde) / (1 - β)
    monomialTransform (2 - α₂) (1 - α₂) (α₂ - 1) α₂
      (canonicalMonomialTransform α₂ y) = y :=
  canonicalMonomialTransform_left_inv _ hy

end Lemma3

end Papers.arxiv_2401_04673
