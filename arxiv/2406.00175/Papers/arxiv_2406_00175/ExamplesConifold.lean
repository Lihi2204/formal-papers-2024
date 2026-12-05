module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Del Monte, Pietro Longhi,
   "Monodromies of Second Order $q$-difference Equations from the WKB Approximation",
   arXiv:2406.00175 (v1), https://arxiv.org/abs/2406.00175. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2406_00175.Basic
public import Papers.arxiv_2406_00175.StokesData
public import Papers.arxiv_2406_00175.VorosFockGoncharov

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Examples: The $q$-Hypergeometric Equation and Resolved Conifold

Formalization of the resolved-conifold $q$-hypergeometric equation from Del Monte and Longhi,
*Monodromies of Second Order $q$-difference Equations from the WKB Approximation*
(`arXiv:2406.00175v1`), under standard Lean axioms:

1. Scalar equation `IsQHypergeometricSolution`, companion matrix `qHypergeomCompanionMatrix`,
   and equivalence with the shifted $2 \times 2$ linear system.
2. Universal-cover gauge factor `conifoldGaugeFactor`, shift identities, and exact involutive
   reduction `conifold_involutive_reduction`.
3. Double-cover WKB potential `conifoldPotential`, classical mirror curve identification
   `conifold_mirrorCurve_iff` ($Q' = 4/Q^2$), $\mathbb{Z}_2 \times \mathbb{Z}_2$ symmetries,
   and branch-point roots on the $w$- and $x = w^2$-planes.
4. Half-monodromy `conifoldHalfMonodromy` and full monodromy `conifoldFullMonodromy` over
   $\mathbb{C}$ and $\mathbb{C}[T, T^{-1}]$, unit determinants, traces, four-term and one-term
   equivariant traces, and block decomposition of `toInfiniteMonodromy`.
5. Cluster coordinates, exponential D-brane charge identities, and a concrete non-vacuity
   witness.
-/

namespace Papers.arxiv_2406_00175

public section

open Complex Matrix

/-! ### 1. The $q$-Hypergeometric Equation and Companion Linear System -/

/-- A function `φ : ℂ → ℂ` solves the conifold $q$-hypergeometric equation if
`φ (q * x) + (x / Q) * φ (q⁻¹ * x) = (1 + q⁻¹ * x) * φ x` for all `x`. -/
def IsQHypergeometricSolution (q Q : ℂ) (φ : ℂ → ℂ) : Prop :=
  ∀ x : ℂ, φ (q * x) + (x / Q) * φ (q⁻¹ * x) = (1 + q⁻¹ * x) * φ x
@[simp] theorem isQHypergeometricSolution_iff (q Q : ℂ) (φ : ℂ → ℂ) :
    IsQHypergeometricSolution q Q φ ↔
      ∀ x : ℂ, φ (q * x) + (x / Q) * φ (q⁻¹ * x) = (1 + q⁻¹ * x) * φ x := by rfl

/-- The $2 \times 2$ companion matrix
$A(x) = \begin{pmatrix} 0 & 1 \\ -x/Q & 1 + q^{-1}x \end{pmatrix}$. -/
noncomputable def qHypergeomCompanionMatrix (q Q x : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -x / Q else 1 + q⁻¹ * x)
theorem qHypergeomCompanionMatrix_def (q Q : ℂ) :
    qHypergeomCompanionMatrix q Q = fun x ↦ Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -x / Q else 1 + q⁻¹ * x) := by
  rfl
@[simp] theorem qHypergeomCompanionMatrix_apply (q Q x : ℂ) (i j : Fin 2) :
    qHypergeomCompanionMatrix q Q x i j =
      if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -x / Q else 1 + q⁻¹ * x) := by
  rfl

/-- The determinant of `qHypergeomCompanionMatrix q Q x` is `x / Q`. -/
@[simp] theorem det_qHypergeomCompanionMatrix (q Q x : ℂ) :
    (qHypergeomCompanionMatrix q Q x).det = x / Q := by
  rw [Matrix.det_fin_two]; simp [neg_div]

/-- The trace of `qHypergeomCompanionMatrix q Q x` is `1 + q⁻¹ * x`. -/
@[simp] theorem trace_qHypergeomCompanionMatrix (q Q x : ℂ) :
    (qHypergeomCompanionMatrix q Q x).trace = 1 + q⁻¹ * x := by
  rw [Matrix.trace_fin_two]; simp

/-- Equivalence between `IsQHypergeometricSolution` and the shifted vector system
`[φ x, φ (q * x)]ᵀ = A(x) [φ (q⁻¹ * x), φ x]ᵀ`. -/
theorem isQHypergeometricSolution_iff_mulVec (q Q : ℂ) (φ : ℂ → ℂ) :
    IsQHypergeometricSolution q Q φ ↔
      ∀ x : ℂ, (qHypergeomCompanionMatrix q Q x).mulVec ![φ (q⁻¹ * x), φ x] =
        ![φ x, φ (q * x)] := by
  simp only [isQHypergeometricSolution_iff]
  refine forall_congr' fun x ↦ ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ ?_⟩
  · match i with
    | 0 => simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    | 1 =>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        qHypergeomCompanionMatrix_apply, one_ne_zero, ↓reduceIte, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_div]
      linear_combination -h
  · have h1 := congrFun h 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      qHypergeomCompanionMatrix_apply, one_ne_zero, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_div] at h1
    linear_combination -h1

/-- When `q ≠ 0`, the shifted $2 \times 2$ fundamental matrix system `Ψ x = A x * Ψ (q⁻¹ * x)`
is equivalent to both columns solving the conifold $q$-hypergeometric equation. -/
theorem fundamentalMatrix_qHypergeom_iff {q : ℂ} (hq : q ≠ 0) (Q : ℂ) (φ₁ φ₂ : ℂ → ℂ) :
    (∀ x : ℂ, fundamentalMatrix q φ₁ φ₂ x =
        qHypergeomCompanionMatrix q Q x * fundamentalMatrix q φ₁ φ₂ (q⁻¹ * x)) ↔
      IsQHypergeometricSolution q Q φ₁ ∧ IsQHypergeometricSolution q Q φ₂ := by
  have hA : ∀ x : ℂ, qHypergeomCompanionMatrix q Q (q * x) =
      qDECompanionMatrix q (fun y ↦ -(1 + q⁻¹ * y)) (fun y ↦ y / Q) x := fun x ↦ by
    refine Matrix.ext fun i j ↦ ?_
    match i, j with | 0, 0 | 0, 1 | 1, 1 => simp | 1, 0 => simp [neg_div]
  have hQDE : ∀ φ : ℂ → ℂ, IsQHypergeometricSolution q Q φ ↔
      IsSecondOrderQDE q (fun y ↦ -(1 + q⁻¹ * y)) (fun y ↦ y / Q) φ := fun φ ↦ by
    simp only [isQHypergeometricSolution_iff, isSecondOrderQDE_iff]
    exact forall_congr' fun x ↦ ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  rw [hQDE φ₁, hQDE φ₂, ← fundamentalMatrix_shift_eq_iff hq]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · have hx := h (q * x); rw [inv_mul_cancel_left₀ hq, hA] at hx; exact hx
  · have hx := h (q⁻¹ * x)
    rw [mul_inv_cancel_left₀ hq, ← hA, mul_inv_cancel_left₀ hq] at hx; exact hx

/-! ### 2. Exact Involutive Gauge Reduction on the Universal Cover -/

/-- Centered scalar gauge factor
$F(u) = \exp\!\left(-\frac{\log Q}{2\hbar} u + \frac{u^2}{4\hbar}\right)$ on the universal
cover ($x = e^u$, $q = e^\hbar$). -/
noncomputable def conifoldGaugeFactor (ħ Q u : ℂ) : ℂ :=
  Complex.exp (-(Complex.log Q) / (2 * ħ) * u + u ^ 2 / (4 * ħ))
theorem conifoldGaugeFactor_def (ħ Q : ℂ) :
    conifoldGaugeFactor ħ Q =
      fun u ↦ Complex.exp (-(Complex.log Q) / (2 * ħ) * u + u ^ 2 / (4 * ħ)) := by rfl
@[simp] theorem conifoldGaugeFactor_apply (ħ Q u : ℂ) :
    conifoldGaugeFactor ħ Q u =
      Complex.exp (-(Complex.log Q) / (2 * ħ) * u + u ^ 2 / (4 * ħ)) := by rfl

/-- `conifoldGaugeFactor` is nowhere vanishing. -/
theorem conifoldGaugeFactor_ne_zero (ħ Q u : ℂ) : conifoldGaugeFactor ħ Q u ≠ 0 := by
  rw [conifoldGaugeFactor_apply]; exact Complex.exp_ne_zero _

/-- Factorization of `conifoldGaugeFactor` via `constGaugeFactor` and `zeroRootGaugeFactor`. -/
theorem conifoldGaugeFactor_eq_inv_const_mul_zeroRoot (ħ Q u : ℂ) :
    conifoldGaugeFactor ħ Q u = (constGaugeFactor ħ Q u)⁻¹ * zeroRootGaugeFactor ħ u := by
  simp only [conifoldGaugeFactor_apply, constGaugeFactor_apply, zeroRootGaugeFactor_apply,
    ← Complex.exp_neg, ← Complex.exp_add]
  congr 1; ring

/-- Single-step shift identity `F (u + ħ) = exp (-log Q / 2 + u / 2 + ħ / 4) * F u`. -/
theorem conifoldGaugeFactor_single_shift {ħ : ℂ} (hħ : ħ ≠ 0) (Q u : ℂ) :
    conifoldGaugeFactor ħ Q (u + ħ) =
      Complex.exp (-(Complex.log Q) / 2 + u / 2 + ħ / 4) * conifoldGaugeFactor ħ Q u := by
  simp only [conifoldGaugeFactor_apply, ← Complex.exp_add]
  congr 1; field_simp [hħ]; ring

/-- Centered shift identity `F (u + ħ) = (exp u / Q) * F (u - ħ)`. -/
theorem conifoldGaugeFactor_centered_shift {ħ Q : ℂ} (hħ : ħ ≠ 0) (hQ : Q ≠ 0) (u : ℂ) :
    conifoldGaugeFactor ħ Q (u + ħ) =
      (Complex.exp u / Q) * conifoldGaugeFactor ħ Q (u - ħ) := by
  simp only [conifoldGaugeFactor_apply]
  have harg : -(Complex.log Q) / (2 * ħ) * (u + ħ) + (u + ħ) ^ 2 / (4 * ħ) =
      (u - Complex.log Q) + (-(Complex.log Q) / (2 * ħ) * (u - ħ) + (u - ħ) ^ 2 / (4 * ħ)) := by
    field_simp [hħ]; ring
  rw [harg, Complex.exp_add, Complex.exp_sub, Complex.exp_log hQ]

/-- Double-step shift identity `F (u + 2 * ħ) = (exp (u + ħ) / Q) * F u`. -/
theorem conifoldGaugeFactor_double_shift {ħ Q : ℂ} (hħ : ħ ≠ 0) (hQ : Q ≠ 0) (u : ℂ) :
    conifoldGaugeFactor ħ Q (u + 2 * ħ) =
      (Complex.exp (u + ħ) / Q) * conifoldGaugeFactor ħ Q u := by
  simpa [show u + ħ + ħ = u + 2 * ħ by ring, add_sub_cancel_right] using
    conifoldGaugeFactor_centered_shift hħ hQ (u + ħ)

/-- Exact involutive reduction of the conifold $q$-hypergeometric equation on the universal
cover under `φ v = conifoldGaugeFactor ħ Q v * ψ v`. -/
theorem conifold_involutive_reduction {ħ Q : ℂ} (hħ : ħ ≠ 0) (hQ : Q ≠ 0) {φ ψ : ℂ → ℂ}
    (hφ : ∀ v, φ v = conifoldGaugeFactor ħ Q v * ψ v) :
    (∀ u : ℂ, φ (u + ħ) + (Complex.exp u / Q) * φ (u - ħ) = (1 + Complex.exp (u - ħ)) * φ u) ↔
      (∀ u : ℂ, ψ (u + ħ) + ψ (u - ħ) =
        Complex.exp (Complex.log Q / 2 - ħ / 4) *
          (Complex.exp (-ħ) * Complex.exp (u / 2) + Complex.exp (-u / 2)) * ψ u) := by
  refine forall_congr' fun u ↦ ?_
  have hred := involutive_of_cover_gauge_factor
    (a₁ := fun z ↦ -(1 + Complex.exp (-ħ) * z)) (a₂ := fun z ↦ z / Q)
    (conifoldGaugeFactor_centered_shift hħ hQ u) (conifoldGaugeFactor_ne_zero ħ Q (u + ħ)) hφ
  have hcoeff :
      2 * (-(-(1 + Complex.exp (-ħ) * Complex.exp u) * conifoldGaugeFactor ħ Q u) /
          (2 * conifoldGaugeFactor ħ Q (u + ħ))) =
        Complex.exp (Complex.log Q / 2 - ħ / 4) *
          (Complex.exp (-ħ) * Complex.exp (u / 2) + Complex.exp (-u / 2)) := by
    rw [conifoldGaugeFactor_single_shift hħ Q u, neg_mul, neg_neg, eq_comm, ← mul_div_assoc,
      mul_div_mul_left _ _ two_ne_zero, mul_div_mul_right _ _ (conifoldGaugeFactor_ne_zero ħ Q u),
      eq_div_iff (Complex.exp_ne_zero _), mul_add, add_mul, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    have e1 : Complex.log Q / 2 - ħ / 4 + (-ħ + u / 2) +
        (-(Complex.log Q) / 2 + u / 2 + ħ / 4) = -ħ + u := by ring
    have e2 : Complex.log Q / 2 - ħ / 4 + -u / 2 +
        (-(Complex.log Q) / 2 + u / 2 + ħ / 4) = 0 := by ring
    rw [e1, e2, Complex.exp_zero, add_comm, Complex.exp_add]
  have hlhs :
      φ (u + ħ) + (Complex.exp u / Q) * φ (u - ħ) = (1 + Complex.exp (u - ħ)) * φ u ↔
        φ (u + ħ) + -(1 + Complex.exp (-ħ) * Complex.exp u) * φ u +
          (Complex.exp u / Q) * φ (u - ħ) = 0 := by
    rw [show Complex.exp (u - ħ) = Complex.exp (-ħ) * Complex.exp u by
      rw [← Complex.exp_add, show -ħ + u = u - ħ by ring]]
    exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  rw [hlhs, hred, hcoeff]

/-- Every solution of `IsQHypergeometricSolution (Complex.exp ħ) Q` pulls back via
`conifoldGaugeFactor` to a solution of the involutive equation on the universal cover. -/
theorem isQHypergeometricSolution_cover_involutive {ħ Q : ℂ} (hħ : ħ ≠ 0) (hQ : Q ≠ 0)
    {φ : ℂ → ℂ} (hφ : IsQHypergeometricSolution (Complex.exp ħ) Q φ) (u : ℂ) :
    let ψ : ℂ → ℂ := fun v ↦ (conifoldGaugeFactor ħ Q v)⁻¹ * φ (Complex.exp v)
    ψ (u + ħ) + ψ (u - ħ) =
      Complex.exp (Complex.log Q / 2 - ħ / 4) *
        (Complex.exp (-ħ) * Complex.exp (u / 2) + Complex.exp (-u / 2)) * ψ u := by
  dsimp only
  have hrel : ∀ v : ℂ, φ (exp v) =
      conifoldGaugeFactor ħ Q v * ((conifoldGaugeFactor ħ Q v)⁻¹ * φ (exp v)) := fun v ↦ by
    rw [← mul_assoc, mul_inv_cancel₀ (conifoldGaugeFactor_ne_zero ħ Q v), one_mul]
  refine (conifold_involutive_reduction hħ hQ hrel).mp (fun v ↦ ?_) u
  have h1 : exp (v + ħ) = exp ħ * exp v := by rw [Complex.exp_add, mul_comm]
  have h2 : exp (v - ħ) = (exp ħ)⁻¹ * exp v := by
    rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, mul_comm]
  simpa only [h1, h2] using hφ (Complex.exp v)

/-! ### 3. Involutive WKB Curve, Mirror Curve Identification, Symmetries, and Branch Points -/

/-- The involutive WKB potential $T_0(w) = Q^{-1}(w + w^{-1})$ on the double cover $w^2 = x$. -/
noncomputable def conifoldPotential (Q w : ℂ) : ℂ := Q⁻¹ * (w + w⁻¹)
theorem conifoldPotential_def (Q : ℂ) : conifoldPotential Q = fun w ↦ Q⁻¹ * (w + w⁻¹) := by rfl
@[simp] theorem conifoldPotential_apply (Q w : ℂ) :
    conifoldPotential Q w = Q⁻¹ * (w + w⁻¹) := by rfl

/-- Classical mirror curve identification: for `Q' = 4 / Q^2`, `x = w^2`, and
`y' = (Q / 2) * w * y`, `y' + x / (Q' * y') = 1 + x` holds if and only if
`(w, y) ∈ wkbCurve (conifoldPotential Q)`. -/
theorem conifold_mirrorCurve_iff {Q w y : ℂ} (hQ : Q ≠ 0) (hw : w ≠ 0) (hy : y ≠ 0) :
    (Q / 2) * w * y + w ^ 2 / ((4 / Q ^ 2) * ((Q / 2) * w * y)) = 1 + w ^ 2 ↔
      (w, y) ∈ wkbCurve (conifoldPotential Q) := by
  simp only [mem_wkbCurve, conifoldPotential_apply, hw, hy, ne_eq, not_false_eq_true, true_and]
  have hterm : w ^ 2 / ((4 / Q ^ 2) * ((Q / 2) * w * y)) = (Q / 2) * w * y⁻¹ := by
    field_simp [hQ, hw, hy]; ring
  have hrhs : (Q / 2) * w * (2 * (Q⁻¹ * (w + w⁻¹))) = 1 + w ^ 2 := by field_simp [hQ, hw]; ring
  have hfac : (Q / 2) * w ≠ 0 := mul_ne_zero (div_ne_zero hQ two_ne_zero) hw
  rw [hterm]
  refine ⟨fun h ↦ mul_left_cancel₀ hfac (by rw [hrhs]; linear_combination h), fun h ↦ ?_⟩
  have hmul := congrArg ((Q / 2) * w * ·) h
  rw [hrhs] at hmul; linear_combination hmul

/-- Inversion symmetry `w ↦ w⁻¹` on the conifold WKB curve. -/
theorem conifold_wkbCurve_inv_symm {Q w y : ℂ} (h : (w, y) ∈ wkbCurve (conifoldPotential Q)) :
    (w⁻¹, y) ∈ wkbCurve (conifoldPotential Q) := by
  rw [mem_wkbCurve] at h ⊢
  exact ⟨inv_ne_zero h.1, h.2.1,
    by simpa only [conifoldPotential_apply, inv_inv, add_comm] using h.2.2⟩

/-- Sign-flip symmetry `(w, y) ↦ (-w, -y)` on the conifold WKB curve. -/
theorem conifold_wkbCurve_neg_symm {Q w y : ℂ} (h : (w, y) ∈ wkbCurve (conifoldPotential Q)) :
    (-w, -y) ∈ wkbCurve (conifoldPotential Q) := by
  rw [mem_wkbCurve] at h ⊢
  refine ⟨neg_ne_zero.mpr h.1, neg_ne_zero.mpr h.2.1, ?_⟩
  have heq := h.2.2; simp only [conifoldPotential_apply, inv_neg] at heq ⊢
  linear_combination -heq

/-- Sheet-exchange involution `(w, y) ↦ (w, y⁻¹)` on the conifold WKB curve. -/
theorem conifold_wkbCurve_sheet_involution {Q w y : ℂ}
    (h : (w, y) ∈ wkbCurve (conifoldPotential Q)) :
    (w, y⁻¹) ∈ wkbCurve (conifoldPotential Q) :=
  wkbCurve_involution h

/-- Exact branch-point characterization on the $w$-plane: `y = y⁻¹ ↔ w + w⁻¹ = ±Q`. -/
theorem conifold_wkbCurve_branchPoint_iff {Q w y : ℂ} (hQ : Q ≠ 0)
    (h : (w, y) ∈ wkbCurve (conifoldPotential Q)) :
    y = y⁻¹ ↔ w + w⁻¹ = Q ∨ w + w⁻¹ = -Q := by
  rw [wkbCurve_branchPoint_iff h, conifoldPotential_apply]
  have h1 : Q⁻¹ * (w + w⁻¹) = 1 ↔ w + w⁻¹ = Q :=
    ⟨fun heq ↦ by simpa [← mul_assoc, mul_inv_cancel₀ hQ] using congrArg (Q * ·) heq,
     fun heq ↦ by rw [heq, inv_mul_cancel₀ hQ]⟩
  have h2 : Q⁻¹ * (w + w⁻¹) = -1 ↔ w + w⁻¹ = -Q :=
    ⟨fun heq ↦ by simpa [← mul_assoc, mul_inv_cancel₀ hQ] using congrArg (Q * ·) heq,
     fun heq ↦ by rw [heq, mul_neg, inv_mul_cancel₀ hQ]⟩
  rw [h1, h2]

/-- Exact branch-point characterization on $x = w^2$: `w + w⁻¹ = ±Q ↔ x + x⁻¹ = Q^2 - 2`. -/
theorem conifold_branchPoint_x_iff {Q w : ℂ} (hw : w ≠ 0) :
    (w + w⁻¹ = Q ∨ w + w⁻¹ = -Q) ↔ w ^ 2 + (w ^ 2)⁻¹ = Q ^ 2 - 2 := by
  have hsq : (w + w⁻¹) ^ 2 = w ^ 2 + (w ^ 2)⁻¹ + 2 := by
    rw [← inv_pow]; linear_combination 2 * mul_inv_cancel₀ hw
  rw [← sq_eq_sq_iff_eq_or_eq_neg, hsq]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- Explicit quadratic root formula on the $x$-plane: whenever `s ^ 2 = Q ^ 2 * (Q ^ 2 - 4)`,
`x + x⁻¹ = Q ^ 2 - 2 ↔ x = (Q ^ 2 - 2 ± s) / 2` (and the two roots have product `1`). -/
theorem conifold_branchPoint_x_roots {Q x s : ℂ} (hx : x ≠ 0)
    (hs : s ^ 2 = Q ^ 2 * (Q ^ 2 - 4)) :
    (x + x⁻¹ = Q ^ 2 - 2 ↔ x = (Q ^ 2 - 2 + s) / 2 ∨ x = (Q ^ 2 - 2 - s) / 2) ∧
      ((Q ^ 2 - 2 + s) / 2) * ((Q ^ 2 - 2 - s) / 2) = 1 := by
  have hquad : x + x⁻¹ = Q ^ 2 - 2 ↔ x ^ 2 - (Q ^ 2 - 2) * x + 1 = 0 := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hm := congrArg (x * ·) h; rw [mul_add, mul_inv_cancel₀ hx] at hm; linear_combination hm
    · have hm : x * (x + x⁻¹ - (Q ^ 2 - 2)) = 0 := by
        rw [mul_sub, mul_add, mul_inv_cancel₀ hx]; linear_combination h
      exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hx)
  have hfac : 4 * (x ^ 2 - (Q ^ 2 - 2) * x + 1) =
      (2 * x - (Q ^ 2 - 2) - s) * (2 * x - (Q ^ 2 - 2) + s) := by linear_combination hs
  refine ⟨?_, by linear_combination -(1 / 4 : ℂ) * hs⟩
  rw [hquad]
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases mul_eq_zero.mp (by rw [← hfac, h, mul_zero]) with h1 | h2
    · exact Or.inl (by linear_combination (1 / 2 : ℂ) * h1)
    · exact Or.inr (by linear_combination (1 / 2 : ℂ) * h2)
  · rintro (rfl | rfl) <;> linear_combination (1 / 4 : ℂ) * hs

/-- Dual parametrization (`Q ↦ Q⁻¹`) of the branch-point roots: whenever `r ^ 2 = 1 - 4 * Q ^ 2`,
`x + x⁻¹ = Q⁻¹ ^ 2 - 2 ↔ x = (1 - 2 * Q ^ 2 ± r) / (2 * Q ^ 2)`. -/
theorem conifold_branchPoint_dual_roots {Q x r : ℂ} (hQ : Q ≠ 0) (hx : x ≠ 0)
    (hr : r ^ 2 = 1 - 4 * Q ^ 2) :
    x + x⁻¹ = Q⁻¹ ^ 2 - 2 ↔
      x = (1 - 2 * Q ^ 2 + r) / (2 * Q ^ 2) ∨ x = (1 - 2 * Q ^ 2 - r) / (2 * Q ^ 2) := by
  have hs : (r / Q ^ 2) ^ 2 = Q⁻¹ ^ 2 * (Q⁻¹ ^ 2 - 4) := by rw [div_pow, hr]; field_simp [hQ]
  rw [(conifold_branchPoint_x_roots hx hs).1,
    show (Q⁻¹ ^ 2 - 2 + r / Q ^ 2) / 2 = (1 - 2 * Q ^ 2 + r) / (2 * Q ^ 2) by field_simp [hQ],
    show (Q⁻¹ ^ 2 - 2 - r / Q ^ 2) / 2 = (1 - 2 * Q ^ 2 - r) / (2 * Q ^ 2) by field_simp [hQ]]

/-! ### 4. Half-Monodromy $M_{\mathcal{P}}$ and Full Monodromy $M_{\mathcal{P}\mathcal{P}'}$ -/

/-- The half-monodromy matrix $M_{\mathcal{P}}$ along the lower-half-plane path $\mathcal{P}$. -/
noncomputable def conifoldHalfMonodromy (ξ₁ XA XB : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  stokesMatrixInv ξ₁ (-1) * (transportDiag XB)⁻¹ * stokesMatrix 1 0 * (transportOffDiag XA)⁻¹
theorem conifoldHalfMonodromy_def (ξ₁ XA XB : ℂ) :
    conifoldHalfMonodromy ξ₁ XA XB =
      stokesMatrixInv ξ₁ (-1) * (transportDiag XB)⁻¹ * stokesMatrix 1 0 *
        (transportOffDiag XA)⁻¹ := by rfl

/-- Exact entry-by-entry evaluation of the half-monodromy matrix $M_{\mathcal{P}}$. -/
theorem conifoldHalfMonodromy_eq {XA XB : ℂ} (hXA : XA ≠ 0) (hXB : XB ≠ 0) (ξ₁ : ℂ) :
    conifoldHalfMonodromy ξ₁ XA XB =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 0 else -I * XA * XB)
        else (if j = 0 then -I / (XA * XB) else XA / XB * (1 - ξ₁⁻¹ * XB ^ 2)) := by
  rw [conifoldHalfMonodromy_def, transportDiag_inv_eq hXB, transportOffDiag_inv_eq hXA]
  refine Matrix.ext fun i j ↦ ?_
  match i, j with
  | 0, 0 => simp [Matrix.mul_apply, Fin.sum_univ_two]
  | 0, 1 => simp [Matrix.mul_apply, Fin.sum_univ_two]; linear_combination I * XA * XB * I_sq
  | 1, 0 => simp [Matrix.mul_apply, Fin.sum_univ_two]; field_simp [hXA, hXB]; exact I_sq
  | 1, 1 => simp [Matrix.mul_apply, Fin.sum_univ_two]; field_simp [hXB]; rw [I_sq]; ring

/-- The half-monodromy matrix $M_{\mathcal{P}}$ has determinant `1`. -/
theorem det_conifoldHalfMonodromy {XA XB : ℂ} (hXA : XA ≠ 0) (hXB : XB ≠ 0) (ξ₁ : ℂ) :
    (conifoldHalfMonodromy ξ₁ XA XB).det = 1 := by
  rw [conifoldHalfMonodromy_def, transportDiag_inv_eq hXB, transportOffDiag_inv_eq hXA]
  simp only [Matrix.det_mul, Matrix.det_neg, Fintype.card_fin, det_stokesMatrixInv,
    det_transportDiag (inv_ne_zero hXB), det_stokesMatrix, det_transportOffDiag hXA]; norm_num

/-- Exact trace $\mathrm{tr}\,M_{\mathcal{P}} =
\mathcal{X}_A / \mathcal{X}_B - \mathcal{X}_A \mathcal{X}_B / \xi_1$. -/
theorem trace_conifoldHalfMonodromy {XA XB : ℂ} (hXA : XA ≠ 0) (hXB : XB ≠ 0) (ξ₁ : ℂ) :
    (conifoldHalfMonodromy ξ₁ XA XB).trace = XA / XB - XA * XB / ξ₁ := by
  rw [conifoldHalfMonodromy_eq hXA hXB ξ₁, Matrix.trace_fin_two]
  simp only [Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero, zero_add]
  rw [div_eq_mul_inv (XA * XB) ξ₁]; field_simp [hXB]

/-- Full WKB monodromy matrix $M_{\mathcal{P}\mathcal{P}'}$ around $\mathcal{P}\mathcal{P}'$. -/
noncomputable def conifoldFullMonodromy (ξ₁ ξ₂ XA XB : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  stokesMatrixInv ξ₁ (-1) * (transportDiag XB)⁻¹ * stokesMatrix 1 0 * (transportOffDiag XA)⁻¹ *
    stokesMatrixInv 1 0 * transportDiag XB * stokesMatrix ξ₂ 1 * transportOffDiag XA
theorem conifoldFullMonodromy_def (ξ₁ ξ₂ XA XB : ℂ) :
    conifoldFullMonodromy ξ₁ ξ₂ XA XB =
      stokesMatrixInv ξ₁ (-1) * (transportDiag XB)⁻¹ * stokesMatrix 1 0 *
        (transportOffDiag XA)⁻¹ * stokesMatrixInv 1 0 * transportDiag XB *
        stokesMatrix ξ₂ 1 * transportOffDiag XA := by rfl

/-- Factorization of `conifoldFullMonodromy` into `conifoldHalfMonodromy` and return path. -/
theorem conifoldFullMonodromy_eq_half_mul (ξ₁ ξ₂ XA XB : ℂ) :
    conifoldFullMonodromy ξ₁ ξ₂ XA XB =
      conifoldHalfMonodromy ξ₁ XA XB *
        (stokesMatrixInv 1 0 * transportDiag XB * stokesMatrix ξ₂ 1 * transportOffDiag XA) := by
  simp only [conifoldFullMonodromy_def, conifoldHalfMonodromy_def, Matrix.mul_assoc]

private theorem conifold_second_half_eq (ξ₂ XA XB : ℂ) :
    stokesMatrixInv 1 0 * transportDiag XB * stokesMatrix ξ₂ 1 * transportOffDiag XA =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 0 else I * XA * XB⁻¹)
        else (if j = 0 then I * XA⁻¹ * XB else XA * (XB⁻¹ - ξ₂ * XB)) := by
  refine Matrix.ext fun i j ↦ ?_
  match i, j with
  | 0, 0 => simp [Matrix.mul_apply, Fin.sum_univ_two]
  | 0, 1 => simp [Matrix.mul_apply, Fin.sum_univ_two]; linear_combination -(I * XA * XB⁻¹) * I_sq
  | 1, 0 => simp [Matrix.mul_apply, Fin.sum_univ_two]; linear_combination -(I * XA⁻¹ * XB) * I_sq
  | 1, 1 =>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (ξ₂ * XA * XB - XA * XB⁻¹) * I_mul_I

/-- Exact entry-by-entry evaluation of the full monodromy matrix $M_{\mathcal{P}\mathcal{P}'}$. -/
theorem conifoldFullMonodromy_eq {XA XB : ℂ} (hXA : XA ≠ 0) (hXB : XB ≠ 0) (ξ₁ ξ₂ : ℂ) :
    conifoldFullMonodromy ξ₁ ξ₂ XA XB =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then XB ^ 2 else -I * XA ^ 2 * (1 - ξ₂ * XB ^ 2))
        else (if j = 0 then I * (1 - ξ₁⁻¹ * XB ^ 2)
          else XB⁻¹ ^ 2 * (1 + XA ^ 2 * (1 - ξ₂ * XB ^ 2) * (1 - ξ₁⁻¹ * XB ^ 2))) := by
  rw [conifoldFullMonodromy_eq_half_mul, conifoldHalfMonodromy_eq hXA hXB ξ₁,
    conifold_second_half_eq ξ₂ XA XB]
  refine Matrix.ext fun i j ↦ ?_
  match i, j with
  | 0, 0 => simp [Matrix.mul_apply, Fin.sum_univ_two]; field_simp [hXA]; rw [I_sq]; norm_num
  | 0, 1 => simp [Matrix.mul_apply, Fin.sum_univ_two]; field_simp [hXB]
  | 1, 0 => simp [Matrix.mul_apply, Fin.sum_univ_two]; field_simp [hXA, hXB]
  | 1, 1 =>
    simp [Matrix.mul_apply, Fin.sum_univ_two]; field_simp [hXA, hXB]; linear_combination -I_mul_I

/-- The full monodromy matrix $M_{\mathcal{P}\mathcal{P}'}$ has determinant `1`. -/
theorem det_conifoldFullMonodromy {XA XB : ℂ} (hXA : XA ≠ 0) (hXB : XB ≠ 0) (ξ₁ ξ₂ : ℂ) :
    (conifoldFullMonodromy ξ₁ ξ₂ XA XB).det = 1 := by
  rw [conifoldFullMonodromy_def, transportDiag_inv_eq hXB, transportOffDiag_inv_eq hXA]
  simp only [Matrix.det_mul, Matrix.det_neg, Fintype.card_fin, det_stokesMatrixInv,
    det_transportDiag hXB, det_transportDiag (inv_ne_zero hXB), det_stokesMatrix,
    det_transportOffDiag hXA]; norm_num

/-- Six-term $q$-periodic trace of the full monodromy matrix $M_{\mathcal{P}\mathcal{P}'}$. -/
theorem trace_conifoldFullMonodromy {XA XB : ℂ} (hXA : XA ≠ 0) (hXB : XB ≠ 0) (ξ₁ ξ₂ : ℂ) :
    (conifoldFullMonodromy ξ₁ ξ₂ XA XB).trace =
      XB ^ 2 + XB⁻¹ ^ 2 + XA ^ 2 * XB⁻¹ ^ 2 - ξ₂ * XA ^ 2 - ξ₁⁻¹ * XA ^ 2 +
        ξ₁⁻¹ * ξ₂ * XA ^ 2 * XB ^ 2 := by
  rw [conifoldFullMonodromy_eq hXA hXB ξ₁ ξ₂, Matrix.trace_fin_two]
  simp only [Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]; field_simp [hXB]; ring

/-! ### 5. Laurent-Polynomial Lifts, Equivariant Traces, and Infinite Shift Matrix -/

private theorem coeff_laurentC (a : ℂ) (n : ℤ) :
    (LaurentPolynomial.C a).coeff n = if n = 0 then a else 0 := by
  have h := coeff_C_mul_T a 0 n; rwa [LaurentPolynomial.T_zero, mul_one] at h

private theorem coeff_laurent_add (p q : LaurentPolynomial ℂ) (n : ℤ) :
    (p + q).coeff n = p.coeff n + q.coeff n := by simp [AddMonoidAlgebra.coeff_add]

/-- Laurent-polynomial lift of the half-monodromy matrix $M_{\mathcal{P}}$. -/
noncomputable def conifoldHalfMonodromyLaurent (c₁ XA XB : ℂ) :
    Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℂ) :=
  stokesMatrixLaurentInv c₁ (-1) * (transportDiagLaurent XB)⁻¹ * stokesMatrixLaurent 1 0 *
    (transportOffDiagLaurent XA)⁻¹
theorem conifoldHalfMonodromyLaurent_def (c₁ XA XB : ℂ) :
    conifoldHalfMonodromyLaurent c₁ XA XB =
      stokesMatrixLaurentInv c₁ (-1) * (transportDiagLaurent XB)⁻¹ * stokesMatrixLaurent 1 0 *
        (transportOffDiagLaurent XA)⁻¹ := by rfl

/-- Exact entry-by-entry Laurent-polynomial evaluation of the half-monodromy matrix. -/
theorem conifoldHalfMonodromyLaurent_eq {XA XB : ℂ} (hXA : XA ≠ 0) (hXB : XB ≠ 0) (c₁ : ℂ) :
    conifoldHalfMonodromyLaurent c₁ XA XB =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 0 else LaurentPolynomial.C (-I * XA * XB))
        else (if j = 0 then LaurentPolynomial.C (-I / (XA * XB))
          else LaurentPolynomial.C (XA / XB) +
            LaurentPolynomial.C (-c₁⁻¹ * XA * XB) * LaurentPolynomial.T (-1)) := by
  rw [conifoldHalfMonodromyLaurent_def, transportDiagLaurent_inv_eq hXB,
    transportOffDiagLaurent_inv_eq hXA]
  refine Matrix.ext fun i j ↦ ?_
  match i, j with
  | 0, 0 => simp [Matrix.mul_apply, Fin.sum_univ_two]
  | 0, 1 =>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ← map_mul, ← map_neg]
    congr 1; linear_combination I * XA * XB * I_sq
  | 1, 0 =>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ← map_mul, ← map_neg]
    congr 1; field_simp [hXA, hXB]; exact I_sq
  | 1, 1 =>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
      Matrix.neg_apply, stokesMatrixLaurentInv_apply, transportDiagLaurent_apply,
      stokesMatrixLaurent_apply, transportOffDiagLaurent_apply, transportDiag_apply,
      transportOffDiag_apply, ↓reduceIte, zero_ne_one, one_ne_zero, _root_.zpow_neg_one,
      zpow_zero, LaurentPolynomial.T_zero, inv_inv, map_zero, map_one, mul_zero, zero_add,
      mul_neg, neg_mul, mul_one]
    have h1 : -(-I * XB⁻¹ * -(I * XA)) = XA / XB := by field_simp [hXB]; rw [I_sq]; ring
    have h2 : c₁⁻¹ * XB * I * (I * XA) = -(c₁⁻¹ * XA * XB) := by
      linear_combination (c₁⁻¹ * XA * XB) * I_mul_I
    rw [← h1, ← h2]; simp only [map_neg, map_mul]; ring

/-- The Laurent-polynomial half-monodromy matrix has unit determinant. -/
theorem det_conifoldHalfMonodromyLaurent {XA XB : ℂ} (hXA : XA ≠ 0) (hXB : XB ≠ 0) (c₁ : ℂ) :
    (conifoldHalfMonodromyLaurent c₁ XA XB).det = 1 := by
  rw [conifoldHalfMonodromyLaurent_def, transportDiagLaurent_inv_eq hXB,
    transportOffDiagLaurent_inv_eq hXA]
  simp only [Matrix.det_mul, Matrix.det_neg, Fintype.card_fin, det_stokesMatrixLaurentInv,
    det_transportDiagLaurent (inv_ne_zero hXB), det_stokesMatrixLaurent,
    det_transportOffDiagLaurent hXA]; norm_num

/-- Equivariant trace $\mathrm{tr}\,\mathbb{M}_{\mathcal{P}} = \mathcal{X}_A / \mathcal{X}_B$. -/
theorem equivariantTrace_conifoldHalfMonodromyLaurent {XA XB : ℂ} (hXA : XA ≠ 0) (hXB : XB ≠ 0)
    (c₁ : ℂ) : equivariantTrace (conifoldHalfMonodromyLaurent c₁ XA XB) = XA / XB := by
  rw [equivariantTrace_eq_sum, conifoldHalfMonodromyLaurent_eq hXA hXB c₁]
  simp only [Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero, coeff_laurent_add,
    coeff_laurentC, coeff_C_mul_T_zero, neg_eq_zero, add_zero]
  simp

/-- Exact infinite-dimensional $\mathbb{Z} \times \mathbb{Z}$ block matrix decomposition of
$\mathbb{M}_{\mathcal{P}}$: `m = n` gives the diagonal block, `m = n - 1` gives the shift
block, and all other blocks vanish. -/
theorem toInfiniteMonodromy_conifoldHalfMonodromyLaurent {XA XB : ℂ} (hXA : XA ≠ 0)
    (hXB : XB ≠ 0) (c₁ : ℂ) (m n : ℤ) :
    toInfiniteMonodromy (conifoldHalfMonodromyLaurent c₁ XA XB) m n =
      (if m = n then Matrix.of fun i j ↦
          if i = 0 then (if j = 0 then 0 else -I * XA * XB)
          else (if j = 0 then -I / (XA * XB) else XA / XB) else 0) +
      (if m = n - 1 then Matrix.of fun i j ↦
          if i = 0 then 0 else (if j = 0 then 0 else -c₁⁻¹ * XA * XB) else 0) := by
  rw [conifoldHalfMonodromyLaurent_eq hXA hXB c₁]
  have hsub0 : m - n = 0 ↔ m = n := sub_eq_zero
  have hsub1 : m - n = -1 ↔ m = n - 1 := ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  refine Matrix.ext fun i j ↦ ?_
  match i, j with
  | 0, 0 =>
    simp only [toInfiniteMonodromy_apply, Matrix.add_apply, Matrix.of_apply, Fin.isValue,
      ↓reduceIte]; split_ifs <;> simp
  | 0, 1 | 1, 0 =>
    simp only [toInfiniteMonodromy_apply, Matrix.add_apply, Matrix.of_apply, Fin.isValue,
      ↓reduceIte, one_ne_zero, coeff_laurentC, hsub0]; split_ifs <;> simp
  | 1, 1 =>
    simp only [toInfiniteMonodromy_apply, Matrix.add_apply, Matrix.of_apply, Fin.isValue,
      ↓reduceIte, one_ne_zero, coeff_laurent_add, coeff_laurentC, coeff_C_mul_T, hsub0, hsub1]
    split_ifs <;> simp

/-- Diagonal (`m = n`), subdiagonal (`m = n - 1`), and off-band blocks of the
infinite-dimensional half-monodromy matrix. -/
theorem toInfiniteMonodromy_conifoldHalfMonodromyLaurent_cases {XA XB : ℂ} (hXA : XA ≠ 0)
    (hXB : XB ≠ 0) (c₁ : ℂ) (n : ℤ) :
    toInfiniteMonodromy (conifoldHalfMonodromyLaurent c₁ XA XB) n n =
        (Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else -I * XA * XB)
          else (if j = 0 then -I / (XA * XB) else XA / XB)) ∧
      toInfiniteMonodromy (conifoldHalfMonodromyLaurent c₁ XA XB) (n - 1) n =
        (Matrix.of fun i j ↦ if i = 0 then 0 else (if j = 0 then 0 else -c₁⁻¹ * XA * XB)) ∧
      ∀ m : ℤ, m ≠ n → m ≠ n - 1 →
        toInfiniteMonodromy (conifoldHalfMonodromyLaurent c₁ XA XB) m n = 0 := by
  refine ⟨?_, ?_, fun m h0 h1 ↦ ?_⟩
  · rw [toInfiniteMonodromy_conifoldHalfMonodromyLaurent hXA hXB c₁ n n]
    simp [show n ≠ n - 1 by omega]
  · rw [toInfiniteMonodromy_conifoldHalfMonodromyLaurent hXA hXB c₁ (n - 1) n]
    simp [show n - 1 ≠ n by omega]
  · rw [toInfiniteMonodromy_conifoldHalfMonodromyLaurent hXA hXB c₁ m n]; simp [h0, h1]

/-- Laurent-polynomial lift of the full monodromy matrix $M_{\mathcal{P}\mathcal{P}'}$ over
$\mathbb{C}[T, T^{-1}]$, encoding $\xi_1 = c_1 T$ and $\xi_2 = c_2 T$. -/
noncomputable def conifoldFullMonodromyLaurent (c₁ c₂ XA XB : ℂ) :
    Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℂ) :=
  stokesMatrixLaurentInv c₁ (-1) * (transportDiagLaurent XB)⁻¹ * stokesMatrixLaurent 1 0 *
    (transportOffDiagLaurent XA)⁻¹ * stokesMatrixLaurentInv 1 0 * transportDiagLaurent XB *
    stokesMatrixLaurent c₂ 1 * transportOffDiagLaurent XA
theorem conifoldFullMonodromyLaurent_def (c₁ c₂ XA XB : ℂ) :
    conifoldFullMonodromyLaurent c₁ c₂ XA XB =
      stokesMatrixLaurentInv c₁ (-1) * (transportDiagLaurent XB)⁻¹ * stokesMatrixLaurent 1 0 *
        (transportOffDiagLaurent XA)⁻¹ * stokesMatrixLaurentInv 1 0 * transportDiagLaurent XB *
        stokesMatrixLaurent c₂ 1 * transportOffDiagLaurent XA := by rfl

private theorem conifold_second_half_laurent_eq (c₂ XA XB : ℂ) :
    stokesMatrixLaurentInv 1 0 * transportDiagLaurent XB * stokesMatrixLaurent c₂ 1 *
        transportOffDiagLaurent XA =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 0 else LaurentPolynomial.C (I * XA * XB⁻¹))
        else (if j = 0 then LaurentPolynomial.C (I * XA⁻¹ * XB)
          else LaurentPolynomial.C (XA * XB⁻¹) +
            LaurentPolynomial.C (-c₂ * XA * XB) * LaurentPolynomial.T 1) := by
  refine Matrix.ext fun i j ↦ ?_
  match i, j with
  | 0, 0 => simp [Matrix.mul_apply, Fin.sum_univ_two]
  | 0, 1 =>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ← map_mul, -map_neg]
    congr 1; linear_combination -(I * XA * XB⁻¹) * I_sq
  | 1, 0 =>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ← map_mul, ← map_neg]
    congr 1; linear_combination -(I * XA⁻¹ * XB) * I_sq
  | 1, 1 =>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
      stokesMatrixLaurentInv_apply, transportDiagLaurent_apply, stokesMatrixLaurent_apply,
      transportOffDiagLaurent_apply, transportDiag_apply, transportOffDiag_apply, ↓reduceIte,
      zero_ne_one, one_ne_zero, zpow_zero, zpow_one, LaurentPolynomial.T_zero, map_zero, map_one,
      mul_zero, add_zero, zero_add, mul_neg, neg_mul, mul_one, one_mul]
    have h1 : -(XB⁻¹ * I * (I * XA)) = XA * XB⁻¹ := by
      linear_combination -(XA * XB⁻¹) * I_mul_I
    have h2 : -((-I) * XB * c₂ * (I * XA)) = -(c₂ * XA * XB) := by
      linear_combination (c₂ * XA * XB) * I_mul_I
    rw [← h1, ← h2]; simp only [map_neg, map_mul]; ring

/-- The Laurent-polynomial full monodromy matrix has unit determinant. -/
theorem det_conifoldFullMonodromyLaurent {XA XB : ℂ} (hXA : XA ≠ 0) (hXB : XB ≠ 0) (c₁ c₂ : ℂ) :
    (conifoldFullMonodromyLaurent c₁ c₂ XA XB).det = 1 := by
  rw [conifoldFullMonodromyLaurent_def, transportDiagLaurent_inv_eq hXB,
    transportOffDiagLaurent_inv_eq hXA]
  simp only [Matrix.det_mul, Matrix.det_neg, Fintype.card_fin, det_stokesMatrixLaurentInv,
    det_transportDiagLaurent hXB, det_transportDiagLaurent (inv_ne_zero hXB),
    det_stokesMatrixLaurent, det_transportOffDiagLaurent hXA]; norm_num

/-- Exact entry-by-entry Laurent-polynomial evaluation of the full monodromy matrix. -/
theorem conifoldFullMonodromyLaurent_eq {XA XB : ℂ} (hXA : XA ≠ 0) (hXB : XB ≠ 0) (c₁ c₂ : ℂ) :
    conifoldFullMonodromyLaurent c₁ c₂ XA XB =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then LaurentPolynomial.C (XB ^ 2)
          else LaurentPolynomial.C (-I * XA ^ 2) +
            LaurentPolynomial.C (I * c₂ * XA ^ 2 * XB ^ 2) * LaurentPolynomial.T 1)
        else (if j = 0 then LaurentPolynomial.C I +
            LaurentPolynomial.C (-I * c₁⁻¹ * XB ^ 2) * LaurentPolynomial.T (-1)
          else LaurentPolynomial.C (XB⁻¹ ^ 2 + XA ^ 2 * XB⁻¹ ^ 2 + c₁⁻¹ * c₂ * XA ^ 2 * XB ^ 2) +
            LaurentPolynomial.C (-c₂ * XA ^ 2) * LaurentPolynomial.T 1 +
            LaurentPolynomial.C (-c₁⁻¹ * XA ^ 2) * LaurentPolynomial.T (-1)) := by
  have hsplit : conifoldFullMonodromyLaurent c₁ c₂ XA XB =
      conifoldHalfMonodromyLaurent c₁ XA XB *
        (stokesMatrixLaurentInv 1 0 * transportDiagLaurent XB * stokesMatrixLaurent c₂ 1 *
          transportOffDiagLaurent XA) := by
    simp only [conifoldFullMonodromyLaurent_def, conifoldHalfMonodromyLaurent_def, mul_assoc]
  rw [hsplit, conifoldHalfMonodromyLaurent_eq hXA hXB, conifold_second_half_laurent_eq]
  refine Matrix.ext fun i j ↦ ?_
  match i, j with
  | 0, 0 =>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue, ↓reduceIte,
      one_ne_zero, zero_mul, zero_add, ← map_mul]
    congr 1; field_simp [hXA]; rw [I_sq]; ring
  | 0, 1 =>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue, ↓reduceIte,
      one_ne_zero, zero_mul, zero_add]
    rw [← show -I * XA * XB * (XA * XB⁻¹) = -I * XA ^ 2 by field_simp [hXB],
      ← show -I * XA * XB * (-c₂ * XA * XB) = I * c₂ * XA ^ 2 * XB ^ 2 by ring]
    simp only [map_mul]; ring
  | 1, 0 =>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue, ↓reduceIte,
      one_ne_zero, mul_zero, zero_add]
    rw [add_mul, ← map_mul, show XA / XB * (I * XA⁻¹ * XB) = I by field_simp [hXA, hXB],
      show LaurentPolynomial.C (-c₁⁻¹ * XA * XB) * LaurentPolynomial.T (-1) *
        LaurentPolynomial.C (I * XA⁻¹ * XB) =
        LaurentPolynomial.C (-c₁⁻¹ * XA * XB * (I * XA⁻¹ * XB)) * LaurentPolynomial.T (-1) by
          simp only [map_mul]; ring,
      show -c₁⁻¹ * XA * XB * (I * XA⁻¹ * XB) = -I * c₁⁻¹ * XB ^ 2 by field_simp [hXA]]
  | 1, 1 =>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue, ↓reduceIte,
      one_ne_zero]
    have hTT : LaurentPolynomial.T (-1 : ℤ) * LaurentPolynomial.T (1 : ℤ) =
        (1 : LaurentPolynomial ℂ) := by
      rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
    have h0 : -I / (XA * XB) * (I * XA * XB⁻¹) + XA / XB * (XA * XB⁻¹) +
        -c₁⁻¹ * XA * XB * (-c₂ * XA * XB) =
        XB⁻¹ ^ 2 + XA ^ 2 * XB⁻¹ ^ 2 + c₁⁻¹ * c₂ * XA ^ 2 * XB ^ 2 := by
      field_simp [hXA, hXB]; linear_combination -I_mul_I
    rw [← h0, ← show XA / XB * (-c₂ * XA * XB) = -c₂ * XA ^ 2 by field_simp [hXB],
      ← show -c₁⁻¹ * XA * XB * (XA * XB⁻¹) = -c₁⁻¹ * XA ^ 2 by field_simp [hXB]]
    simp only [map_add, map_mul]
    linear_combination LaurentPolynomial.C (-c₁⁻¹) * LaurentPolynomial.C XA *
      LaurentPolynomial.C XB * (LaurentPolynomial.C (-c₂) * LaurentPolynomial.C XA *
      LaurentPolynomial.C XB) * hTT

/-- Exact four-term equivariant trace of the full monodromy matrix, retaining the
$x$-independent ratio `c₁⁻¹ * c₂ * XA ^ 2 * XB ^ 2`. -/
theorem equivariantTrace_conifoldFullMonodromyLaurent {XA XB : ℂ} (hXA : XA ≠ 0) (hXB : XB ≠ 0)
    (c₁ c₂ : ℂ) :
    equivariantTrace (conifoldFullMonodromyLaurent c₁ c₂ XA XB) =
      XB ^ 2 + XB⁻¹ ^ 2 + XA ^ 2 * XB⁻¹ ^ 2 + c₁⁻¹ * c₂ * XA ^ 2 * XB ^ 2 := by
  rw [equivariantTrace_eq_sum, conifoldFullMonodromyLaurent_eq hXA hXB c₁ c₂]
  simp only [Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero, coeff_laurent_add,
    coeff_laurentC, coeff_C_mul_T_zero, neg_eq_zero, add_zero]
  ring

/-! ### 6. Cluster Coordinates, D-Brane Charge Identifications, and Non-Vacuity Witness -/

/-- Algebraic cluster relations for $X_{\gamma_1} = \mathcal{X}_B^4 / \mathcal{X}_A^2$ and
$X_{\gamma_2} = \mathcal{X}_A^{-2}$: `Xγ₁ * Xγ₂ = (XB / XA)^4`,
`(XA / XB)^4 = (Xγ₁ * Xγ₂)⁻¹`, and (for `XA ≠ 0`) `Xγ₁ / Xγ₂ = XB^4`. -/
theorem conifoldCluster_algebraic {XA : ℂ} (hXA : XA ≠ 0) (XB : ℂ) :
    (XB ^ 4 / XA ^ 2) * (XA⁻¹ ^ 2) = (XB / XA) ^ 4 ∧
      (XA / XB) ^ 4 = ((XB ^ 4 / XA ^ 2) * (XA⁻¹ ^ 2))⁻¹ ∧
      (XB ^ 4 / XA ^ 2) / (XA⁻¹ ^ 2) = XB ^ 4 := by
  have hmul : (XB ^ 4 / XA ^ 2) * (XA⁻¹ ^ 2) = (XB / XA) ^ 4 := by
    simp only [div_eq_mul_inv, inv_pow]; ring
  refine ⟨hmul, by rw [hmul, ← inv_pow, inv_div], by field_simp [hXA]⟩

/-- Exponential parametrization $X_{\gamma_1} = e^{-(2\pi i / \hbar)\log\tau}$. -/
noncomputable def conifoldXGamma1 (ħ logτ : ℂ) : ℂ :=
  Complex.exp (-(2 * Real.pi * I / ħ) * logτ)
theorem conifoldXGamma1_def :
    conifoldXGamma1 = fun ħ logτ ↦ Complex.exp (-(2 * Real.pi * I / ħ) * logτ) := by rfl
@[simp] theorem conifoldXGamma1_apply (ħ logτ : ℂ) :
    conifoldXGamma1 ħ logτ = Complex.exp (-(2 * Real.pi * I / ħ) * logτ) := by rfl

/-- Exponential parametrization $X_{\gamma_2} = e^{2\pi^2 / \hbar - (2\pi i / \hbar)\log\tau}$. -/
noncomputable def conifoldXGamma2 (ħ logτ : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi ^ 2 / ħ - (2 * Real.pi * I / ħ) * logτ)
theorem conifoldXGamma2_def : conifoldXGamma2 =
    fun ħ logτ ↦ Complex.exp (2 * Real.pi ^ 2 / ħ - (2 * Real.pi * I / ħ) * logτ) := by rfl
@[simp] theorem conifoldXGamma2_apply (ħ logτ : ℂ) :
    conifoldXGamma2 ħ logτ =
      Complex.exp (2 * Real.pi ^ 2 / ħ - (2 * Real.pi * I / ħ) * logτ) := by rfl

/-- D0-brane exponential coordinate $X_{D0} = e^{-4\pi^2 / \hbar}$. -/
noncomputable def conifoldXD0 (ħ : ℂ) : ℂ := Complex.exp (-(4 * Real.pi ^ 2 / ħ))
theorem conifoldXD0_def : conifoldXD0 = fun ħ ↦ Complex.exp (-(4 * Real.pi ^ 2 / ħ)) := by rfl
@[simp] theorem conifoldXD0_apply (ħ : ℂ) :
    conifoldXD0 ħ = Complex.exp (-(4 * Real.pi ^ 2 / ħ)) := by rfl

/-- Fiber D2-brane exponential coordinate $X_{D2_f} = e^{2\pi^2 / \hbar}$. -/
noncomputable def conifoldXD2f (ħ : ℂ) : ℂ := Complex.exp (2 * Real.pi ^ 2 / ħ)
theorem conifoldXD2f_def : conifoldXD2f = fun ħ ↦ Complex.exp (2 * Real.pi ^ 2 / ħ) := by rfl
@[simp] theorem conifoldXD2f_apply (ħ : ℂ) :
    conifoldXD2f ħ = Complex.exp (2 * Real.pi ^ 2 / ħ) := by rfl

/-- Base D2-brane coordinate $X_{D2_b} = e^{2\pi^2 / \hbar + (4\pi i / \hbar)\log\tau}$. -/
noncomputable def conifoldXD2b (ħ logτ : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi ^ 2 / ħ + (4 * Real.pi * I / ħ) * logτ)
theorem conifoldXD2b_def : conifoldXD2b =
    fun ħ logτ ↦ Complex.exp (2 * Real.pi ^ 2 / ħ + (4 * Real.pi * I / ħ) * logτ) := by rfl
@[simp] theorem conifoldXD2b_apply (ħ logτ : ℂ) :
    conifoldXD2b ħ logτ =
      Complex.exp (2 * Real.pi ^ 2 / ħ + (4 * Real.pi * I / ħ) * logτ) := by rfl

/-- Exact D-brane exponential identities for `conifoldXGamma1`, `conifoldXGamma2`,
`conifoldXD0`, `conifoldXD2f`, and `conifoldXD2b`, including the fourth-root relation and the
distinction between `X_{D0}⁻¹ * X_{D2_b}⁻¹ = Xγ₁ * Xγ₂` and `X_{D0} * X_{D2_b}⁻¹`. -/
theorem conifoldDBrane_identities (ħ logτ : ℂ) :
    conifoldXD2f ħ ^ 2 = (conifoldXD0 ħ)⁻¹ ∧
      conifoldXGamma1 ħ logτ ^ 2 = conifoldXD2f ħ * (conifoldXD2b ħ logτ)⁻¹ ∧
      conifoldXGamma2 ħ logτ ^ 2 =
        (conifoldXD0 ħ)⁻¹ * conifoldXD2f ħ * (conifoldXD2b ħ logτ)⁻¹ ∧
      conifoldXGamma1 ħ logτ * conifoldXGamma2 ħ logτ =
        Complex.exp (2 * Real.pi ^ 2 / ħ - (4 * Real.pi * I / ħ) * logτ) ∧
      Complex.exp (Real.pi ^ 2 / (2 * ħ) - (Real.pi * I / ħ) * logτ) ^ 4 =
        conifoldXGamma1 ħ logτ * conifoldXGamma2 ħ logτ ∧
      (conifoldXD0 ħ)⁻¹ * (conifoldXD2b ħ logτ)⁻¹ =
        conifoldXGamma1 ħ logτ * conifoldXGamma2 ħ logτ ∧
      conifoldXD0 ħ * (conifoldXD2b ħ logτ)⁻¹ =
        Complex.exp (-(6 * Real.pi ^ 2 / ħ) - (4 * Real.pi * I / ħ) * logτ) := by
  have hprod : conifoldXGamma1 ħ logτ * conifoldXGamma2 ħ logτ =
      Complex.exp (2 * Real.pi ^ 2 / ħ - (4 * Real.pi * I / ħ) * logτ) := by
    simp only [conifoldXGamma1_apply, conifoldXGamma2_apply, ← Complex.exp_add]; congr 1; ring
  refine ⟨?_, ?_, ?_, hprod, ?_, ?_, ?_⟩
  · simp only [conifoldXD2f_apply, conifoldXD0_apply, sq, ← Complex.exp_add, ← Complex.exp_neg]
    congr 1; ring
  · simp only [conifoldXGamma1_apply, conifoldXD2f_apply, conifoldXD2b_apply, sq,
      ← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring
  · simp only [conifoldXGamma2_apply, conifoldXD0_apply, conifoldXD2f_apply, conifoldXD2b_apply,
      sq, ← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring
  · rw [hprod, ← Complex.exp_nat_mul]; congr 1; rw [div_mul_eq_div_div]; push_cast; ring
  · rw [hprod]; simp only [conifoldXD0_apply, conifoldXD2b_apply, ← Complex.exp_neg,
      ← Complex.exp_add]; congr 1; ring
  · simp only [conifoldXD0_apply, conifoldXD2b_apply, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1; ring

/-- Combining the cluster and D-brane identifications gives
`(XB / XA) ^ 4 = X_{D0}⁻¹ * X_{D2_b}⁻¹` and `(XA / XB) ^ 4 = X_{D0} * X_{D2_b}`. -/
theorem conifoldCluster_fourth_eq_D0_D2b {XA XB ħ logτ : ℂ}
    (h1 : XB ^ 4 / XA ^ 2 = conifoldXGamma1 ħ logτ)
    (h2 : XA⁻¹ ^ 2 = conifoldXGamma2 ħ logτ) :
    (XB / XA) ^ 4 = (conifoldXD0 ħ)⁻¹ * (conifoldXD2b ħ logτ)⁻¹ ∧
      (XA / XB) ^ 4 = conifoldXD0 ħ * conifoldXD2b ħ logτ := by
  have hmul : (XB ^ 4 / XA ^ 2) * (XA⁻¹ ^ 2) = (XB / XA) ^ 4 := by
    simp only [div_eq_mul_inv, inv_pow]; ring
  have hB : (XB / XA) ^ 4 = (conifoldXD0 ħ)⁻¹ * (conifoldXD2b ħ logτ)⁻¹ := by
    rw [← hmul, h1, h2, (conifoldDBrane_identities ħ logτ).2.2.2.2.2.1]
  refine ⟨hB, ?_⟩
  rw [show (XA / XB) ^ 4 = ((XB / XA) ^ 4)⁻¹ by rw [← inv_pow, inv_div], hB, mul_inv,
    inv_inv, inv_inv]

/-- Concrete non-vacuity witness on `Q = 3`, `XA = 2`, `XB = 3`, `c₁ = 2`, `c₂ = 5`:
the mirror curve holds at `(w, y) = (2, (5 + i√11)/6)`, both Laurent monodromy matrices have
determinant `1`, and their equivariant traces evaluate to `896 / 9` and `2 / 3`. -/
theorem conifold_nonvacuity_witness :
    let y : ℂ := (5 + I * (Real.sqrt 11 : ℂ)) / 6
    ((2 : ℂ), y) ∈ wkbCurve (conifoldPotential 3) ∧
      ((3 : ℂ) / 2) * 2 * y + (2 : ℂ) ^ 2 / ((4 / (3 : ℂ) ^ 2) * (((3 : ℂ) / 2) * 2 * y)) =
        1 + (2 : ℂ) ^ 2 ∧
      (conifoldFullMonodromyLaurent 2 5 2 3).det = 1 ∧
      equivariantTrace (conifoldFullMonodromyLaurent 2 5 2 3) = 896 / 9 ∧
      (conifoldHalfMonodromyLaurent 2 2 3).det = 1 ∧
      equivariantTrace (conifoldHalfMonodromyLaurent 2 2 3) = 2 / 3 := by
  dsimp only
  have h3 : (3 : ℂ) ≠ 0 := by norm_num
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  set y : ℂ := (5 + I * (Real.sqrt 11 : ℂ)) / 6
  set y' : ℂ := (5 - I * (Real.sqrt 11 : ℂ)) / 6
  have hsq11 : ((Real.sqrt 11 : ℂ)) ^ 2 = 11 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11)
  have hprod : y * y' = 1 := by
    simp only [y, y']; field_simp; linear_combination -((Real.sqrt 11 : ℂ) ^ 2) * I_sq + hsq11
  have hy : y ≠ 0 := left_ne_zero_of_mul_eq_one hprod
  have hwkb : ((2 : ℂ), y) ∈ wkbCurve (conifoldPotential 3) := by
    rw [mem_wkbCurve]
    exact ⟨h2, hy, by
      rw [(eq_inv_of_mul_eq_one_right hprod).symm, conifoldPotential_apply]
      simp only [y, y']; ring⟩
  refine ⟨hwkb, (conifold_mirrorCurve_iff h3 h2 hy).mpr hwkb,
    det_conifoldFullMonodromyLaurent h2 h3 2 5,
    by rw [equivariantTrace_conifoldFullMonodromyLaurent h2 h3 2 5]; norm_num,
    det_conifoldHalfMonodromyLaurent h2 h3 2,
    by rw [equivariantTrace_conifoldHalfMonodromyLaurent h2 h3 2]⟩

end

end Papers.arxiv_2406_00175
