module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Baradaran, L. M. Nieto, S. Zarrinkamar,
   "Dirac Equation with Space Contributions Embedded in a Quantum-Corrected Gravitational
   Field", arXiv:2408.10598 (v3), https://arxiv.org/abs/2408.10598v3, DOI:
   https://doi.org/10.1016/j.aop.2025.170033. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import PaperLib.Analysis.LaplaceTransform.Quadrant.GreenIdentity
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2408_10598.ZhangPolynomial

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Tactic.FinCases

/-!
# Appendix A: Doubly Confluent Heun Reduction, `sl(2)` QES Obstruction, and Laplace Transforms

This module formalizes Appendix A of Baradaran, Nieto, and Zarrinkamar (`arXiv:2408.10598v3`,
Ann. Phys. 478, 170033 (2025)), establishing why standard analytical approaches do not solve
the quantum-corrected curved-spacetime Dirac problem ($w \neq 0$) without the Bethe ansatz:

* **Appendix A.1 (`IsDoublyConfluentHeunEq`,
  `isQuantumDiracEq_w_zero_iff_isDoublyConfluentHeunEq`,
  `isReducedDiracEq_w_zero_iff_isDoublyConfluentHeunEq`)**: when $w = 0$, the reduced radial
  Dirac ODE reduces to the doubly confluent Heun equation (Eq. A.1).
* **Appendix A.2 (`qesJPlus`, `qesJ0`, `qesJMinus`, `isSl2Triple_qes`, `qesOperator`,
  `qesJPlus_sq_apply`, `zhangPolyEnd_eq_qesOperator_obstruction`,
  `zhangPolyEnd_ne_qesOperator_of_boundState`)**: the differential operators (Eq. A.3) form a
  genuine `IsSl2Triple` on $\mathbb{R}[X]$ for every $n \in \mathbb{N}$, and Zhang's operator
  (Eq. 3.7) cannot be expressed as a quadratic `sl(2)` QES operator (Eq. A.2) whenever
  $\lambda \neq 0$ or $\xi_2 \neq 0$, in particular for every bound state $|\varepsilon| < 1$.
* **Appendix A.3 (`laplaceTransform_iteratedDeriv`, `laplaceTransform_pow_mul`,
  `laplaceTransform_zhang_order_three`)**: the derivative and power-multiplication laws of the
  canonical unilateral real Laplace transform `LaplaceTransform.realLaplaceTransform` (Eqs. A.5–A.6,
  with the finite boundary sum $\sum_{k=1}^n$) and the resulting order escalation of Zhang's
  Eq. (3.7) from second order in $r$ to third order in $s$.

## Source correspondence

* `main.tex` (`arXiv:2408.10598v3`):
  - Appendix `\label{appendix}`: Eq. (A.1) in Section A.1; Eqs. `\label{QESLie}` (A.2),
    `\label{GenerJJJ}` (A.3), and `\label{cplusplus}` (A.4) in Section A.2;
    Eqs. `\label{TL}` (A.5)–(A.6) and order escalation in Section A.3.

## Formalization Notes

* Eq. (A.6) in `main.tex` prints an infinite upper limit
  $\sum_{k=1}^{\infty}$ in the Laplace derivative formula instead of the finite sum
  $\sum_{k=1}^{n} s^{n-k} f^{(k-1)}(0^+)$; `laplaceTransform_iteratedDeriv` formalizes the
  exact finite sum over `Finset.Icc 1 n`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2408_10598

open Filter MeasureTheory Polynomial Real Set
open scoped Topology

/-! ### 1. Appendix A.1: Doubly Confluent Heun Reduction (`w = 0`, Eq. A.1) -/

/-- The doubly confluent Heun differential equation (Eq. A.1) on `I`:
$R''(r) + (a/r + b/r^2 + c/r^3 + d/r^4 + k) R(r) = 0$. -/
def IsDoublyConfluentHeunEq (a b c d k : ℝ) (R : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ r ∈ I, DifferentiableAt ℝ R r ∧ DifferentiableAt ℝ (deriv R) r ∧
    deriv (deriv R) r + (a / r + b / r ^ 2 + c / r ^ 3 + d / r ^ 4 + k) * R r = 0

theorem isDoublyConfluentHeunEq_def (a b c d k : ℝ) (R : ℝ → ℝ) (I : Set ℝ) :
    IsDoublyConfluentHeunEq a b c d k R I =
      (∀ r ∈ I, DifferentiableAt ℝ R r ∧ DifferentiableAt ℝ (deriv R) r ∧
        deriv (deriv R) r + (a / r + b / r ^ 2 + c / r ^ 3 + d / r ^ 4 + k) * R r = 0) := rfl

theorem isDoublyConfluentHeunEq_iff {a b c d k : ℝ} {R : ℝ → ℝ} {I : Set ℝ} :
    IsDoublyConfluentHeunEq a b c d k R I ↔
      ∀ r ∈ I, DifferentiableAt ℝ R r ∧ DifferentiableAt ℝ (deriv R) r ∧
        deriv (deriv R) r + (a / r + b / r ^ 2 + c / r ^ 3 + d / r ^ 4 + k) * R r = 0 :=
  Iff.rfl

/-- Specialization of Eq. (3.2) to $w = 0$ (no inverse-cube quantum correction) gives the
doubly confluent Heun equation (Eq. A.1). -/
theorem isQuantumDiracEq_w_zero_iff_isDoublyConfluentHeunEq (α C S ε a b u v : ℝ)
    (ρ₁ : ℝ → ℝ) (I : Set ℝ) :
    IsQuantumDiracEq α C S ε a b u v 0 ρ₁ I ↔
      IsDoublyConfluentHeunEq (-2 * u * (a * ε + b))
        (diracLambda2 α C S ε a b u v / S ^ 2)
        (diracLambda3 α C S ε a b u v 0 / S ^ 2)
        (diracLambda4 α C S a b u v 0 / S ^ 2)
        ((ε ^ 2 - 1) / α ^ 2) ρ₁ I := by
  simp only [isQuantumDiracEq_iff, isDoublyConfluentHeunEq_iff, diracEffectiveCoeff_apply]
  refine forall₂_congr fun r _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [show deriv (deriv ρ₁) r + ((ε ^ 2 - 1) / α ^ 2 - 2 * u * (a * ε + b) / r +
        (diracLambda2 α C S ε a b u v / r ^ 2 + diracLambda3 α C S ε a b u v 0 / r ^ 3 +
          diracLambda4 α C S a b u v 0 / r ^ 4) / S ^ 2 -
        α ^ 2 * (b - a * C) ^ 2 / S ^ 2 * (0 ^ 2 / r ^ 6 + 2 * v * 0 / r ^ 5)) * ρ₁ r =
      deriv (deriv ρ₁) r + (-2 * u * (a * ε + b) / r +
        (diracLambda2 α C S ε a b u v / S ^ 2) / r ^ 2 +
        (diracLambda3 α C S ε a b u v 0 / S ^ 2) / r ^ 3 +
        (diracLambda4 α C S a b u v 0 / S ^ 2) / r ^ 4 +
        (ε ^ 2 - 1) / α ^ 2) * ρ₁ r by ring]

/-- Direct reduction from the reduced Dirac equation (Eq. 2.10) with post-Newtonian potential
$z(r) = u/r + v/r^2$ ($w = 0$) to the doubly confluent Heun equation (Eq. A.1). -/
theorem isReducedDiracEq_w_zero_iff_isDoublyConfluentHeunEq (α η ε a b u v : ℝ)
    (ρ₁ : ℝ → ℝ) (I : Set ℝ) (hS : Real.sin (2 * η) ≠ 0) (hI : ∀ r ∈ I, r ≠ 0) :
    IsReducedDiracEq α η ε a b (quantumCorrectedPotential u v 0) ρ₁ I ↔
      IsDoublyConfluentHeunEq (-2 * u * (a * ε + b))
        (diracLambda2 α (Real.cos (2 * η)) (Real.sin (2 * η)) ε a b u v /
          Real.sin (2 * η) ^ 2)
        (diracLambda3 α (Real.cos (2 * η)) (Real.sin (2 * η)) ε a b u v 0 /
          Real.sin (2 * η) ^ 2)
        (diracLambda4 α (Real.cos (2 * η)) (Real.sin (2 * η)) a b u v 0 /
          Real.sin (2 * η) ^ 2)
        ((ε ^ 2 - 1) / α ^ 2) ρ₁ I :=
  (isQuantumDiracEq_iff_isReducedDiracEq α η ε a b u v 0 ρ₁ I hS hI).symm.trans
    (isQuantumDiracEq_w_zero_iff_isDoublyConfluentHeunEq α (Real.cos (2 * η))
      (Real.sin (2 * η)) ε a b u v ρ₁ I)

/-! ### 2. Appendix A.2: `sl(2)` Lie-Algebraic QES Obstruction (Eqs. A.2–A.4) -/

/-- Raising generator $\mathcal{J}_n^+ = r^2 \frac{d}{dr} - n r$ (Eq. A.3)
acting as an $\mathbb{R}$-linear endomorphism on $\mathbb{R}[X]$. -/
def qesJPlus (n : ℕ) : Module.End ℝ (ℝ[X]) where
  toFun P := Polynomial.X ^ 2 * P.derivative - (n : ℝ) • (Polynomial.X * P)
  map_add' P Q := by rw [Polynomial.derivative_add, mul_add, mul_add, smul_add]; abel
  map_smul' c P := by
    simp only [RingHom.id_apply, Polynomial.smul_eq_C_mul, Polynomial.derivative_C_mul]
    ring

theorem qesJPlus_def (n : ℕ) :
    (qesJPlus n : ℝ[X] → ℝ[X]) =
      fun P ↦ Polynomial.X ^ 2 * P.derivative - (n : ℝ) • (Polynomial.X * P) := rfl

@[simp]
theorem qesJPlus_apply (n : ℕ) (P : ℝ[X]) :
    qesJPlus n P = Polynomial.X ^ 2 * P.derivative - (n : ℝ) • (Polynomial.X * P) := rfl

/-- Cartan generator $\mathcal{J}_n^0 = r \frac{d}{dr} - \frac{n}{2}$ (Eq. A.3) acting as an
$\mathbb{R}$-linear endomorphism on $\mathbb{R}[X]$. -/
def qesJ0 (n : ℕ) : Module.End ℝ (ℝ[X]) where
  toFun P := Polynomial.X * P.derivative - ((n : ℝ) / 2) • P
  map_add' P Q := by rw [Polynomial.derivative_add, mul_add, smul_add]; abel
  map_smul' c P := by
    simp only [RingHom.id_apply, Polynomial.smul_eq_C_mul, Polynomial.derivative_C_mul]
    ring

theorem qesJ0_def (n : ℕ) :
    (qesJ0 n : ℝ[X] → ℝ[X]) =
      fun P ↦ Polynomial.X * P.derivative - ((n : ℝ) / 2) • P := rfl

@[simp]
theorem qesJ0_apply (n : ℕ) (P : ℝ[X]) :
    qesJ0 n P = Polynomial.X * P.derivative - ((n : ℝ) / 2) • P := rfl

/-- Lowering generator $\mathcal{J}_n^- = \frac{d}{dr}$ (Eq. A.3)
acting as an $\mathbb{R}$-linear endomorphism on $\mathbb{R}[X]$. -/
def qesJMinus : Module.End ℝ (ℝ[X]) := Polynomial.derivative

theorem qesJMinus_def : (qesJMinus : ℝ[X] → ℝ[X]) = fun P ↦ P.derivative := rfl

@[simp]
theorem qesJMinus_apply (P : ℝ[X]) : qesJMinus P = P.derivative := rfl

/-- Commutator $[\mathcal{J}_n^+, \mathcal{J}_n^-] = -2 \mathcal{J}_n^0$ in `Module.End ℝ (ℝ[X])`.
-/
theorem lie_qesJPlus_qesJMinus (n : ℕ) : ⁅qesJPlus n, qesJMinus⁆ = -((2 : ℝ) • qesJ0 n) := by
  refine LinearMap.ext fun P ↦ ?_
  have h2 : (2 : ℝ[X]) * Polynomial.C ((n : ℝ) / 2) = Polynomial.C (n : ℝ) := by
    rw [← Polynomial.C_ofNat 2, ← Polynomial.C_mul]; congr 1; ring
  simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, LinearMap.neg_apply,
    LinearMap.smul_apply, mul_apply_eq_comp, qesJPlus_apply, qesJMinus_apply, qesJ0_apply,
    Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_X_sq,
    Polynomial.derivative_X, Polynomial.smul_eq_C_mul, Polynomial.derivative_C, map_ofNat]
  rw [show 2 * (Polynomial.X * P.derivative - Polynomial.C ((n : ℝ) / 2) * P) =
    2 * Polynomial.X * P.derivative - (2 * Polynomial.C ((n : ℝ) / 2)) * P by ring, h2]
  ring

/-- Commutator $[\mathcal{J}_n^+, \mathcal{J}_n^0] = -\mathcal{J}_n^+$ in `Module.End ℝ (ℝ[X])`.
-/
theorem lie_qesJPlus_qesJ0 (n : ℕ) : ⁅qesJPlus n, qesJ0 n⁆ = -qesJPlus n := by
  refine LinearMap.ext fun P ↦ ?_
  simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, LinearMap.neg_apply,
    mul_apply_eq_comp, qesJPlus_apply, qesJ0_apply, Polynomial.derivative_sub,
    Polynomial.derivative_mul, Polynomial.derivative_X_sq, Polynomial.derivative_X,
    Polynomial.smul_eq_C_mul, Polynomial.derivative_C, map_ofNat]
  ring

/-- Commutator $[\mathcal{J}_n^-, \mathcal{J}_n^0] = \mathcal{J}_n^-$ in `Module.End ℝ (ℝ[X])`.
-/
theorem lie_qesJMinus_qesJ0 (n : ℕ) : ⁅qesJMinus, qesJ0 n⁆ = qesJMinus := by
  refine LinearMap.ext fun P ↦ ?_
  simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, mul_apply_eq_comp,
    qesJMinus_apply, qesJ0_apply, Polynomial.derivative_sub, Polynomial.derivative_mul,
    Polynomial.derivative_X, Polynomial.smul_eq_C_mul, Polynomial.derivative_C]
  ring

private lemma qesJPlus_X_pow (n k : ℕ) :
    qesJPlus n (Polynomial.X ^ k) =
      Polynomial.C ((k : ℝ) - (n : ℝ)) * Polynomial.X ^ (k + 1) := by
  rw [qesJPlus_apply, Polynomial.derivative_X_pow, Polynomial.smul_eq_C_mul]
  cases k with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_sub, map_add, map_one]; ring

private lemma qesJ0_X_pow (n k : ℕ) :
    qesJ0 n (Polynomial.X ^ k) = Polynomial.C ((k : ℝ) - (n : ℝ) / 2) * Polynomial.X ^ k := by
  rw [qesJ0_apply, Polynomial.derivative_X_pow, Polynomial.smul_eq_C_mul]
  cases k with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_sub, map_add, map_one]; ring

private lemma qesJMinus_X_pow (k : ℕ) :
    qesJMinus (Polynomial.X ^ k) = Polynomial.C (k : ℝ) * Polynomial.X ^ (k - 1) := by
  rw [qesJMinus_apply, Polynomial.derivative_X_pow]

section
attribute [local instance 100] LieRing.ofAssociativeRing

/-- For every $n \in \mathbb{N}$, the triple
$(2 \mathcal{J}_n^0, \mathcal{J}_n^+, -\mathcal{J}_n^-)$ in `Module.End ℝ (ℝ[X])` satisfies
Mathlib's `IsSl2Triple`. -/
theorem isSl2Triple_qes (n : ℕ) :
    IsSl2Triple ((2 : ℝ) • qesJ0 n) (qesJPlus n) (-qesJMinus) where
  h_ne_zero := by
    intro hzero
    have hval : (((2 : ℝ) • qesJ0 n) (Polynomial.X ^ (n + 1))).coeff (n + 1) = 0 := by
      rw [hzero, LinearMap.zero_apply, Polynomial.coeff_zero]
    rw [LinearMap.smul_apply, qesJ0_X_pow, Polynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul,
      Polynomial.coeff_C_mul_X_pow, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hval
    have hpos : (0 : ℝ) < (2 : ℝ) * (((n + 1 : ℕ) : ℝ) - (n : ℝ) / 2) := by
      push_cast; linarith
    exact hpos.ne' hval
  lie_e_f := by rw [lie_neg, lie_qesJPlus_qesJMinus, neg_neg]
  lie_h_e_nsmul := by
    rw [smul_lie, ← lie_skew (qesJ0 n) (qesJPlus n), lie_qesJPlus_qesJ0, neg_neg,
      two_smul ℝ, two_smul ℕ]
  lie_h_f_nsmul := by
    rw [lie_neg, smul_lie, ← lie_skew (qesJ0 n) qesJMinus, lie_qesJMinus_qesJ0,
      two_smul ℝ, two_smul ℕ]

end

/-- Indexing map for the three $\mathfrak{sl}(2)$ generators $(\mathcal{J}_n^+, \mathcal{J}_n^0,
\mathcal{J}_n^-)$ in Eq. (A.2). -/
def qesGen (n : ℕ) : Fin 3 → Module.End ℝ (ℝ[X])
  | 0 => qesJPlus n
  | 1 => qesJ0 n
  | 2 => qesJMinus

theorem qesGen_def (n : ℕ) :
    qesGen n = fun i : Fin 3 ↦ match i with | 0 => qesJPlus n | 1 => qesJ0 n | 2 => qesJMinus :=
  rfl

@[simp] theorem qesGen_zero (n : ℕ) : qesGen n 0 = qesJPlus n := rfl
@[simp] theorem qesGen_one (n : ℕ) : qesGen n 1 = qesJ0 n := rfl
@[simp] theorem qesGen_two (n : ℕ) : qesGen n 2 = qesJMinus := rfl

/-- General quadratic $\mathfrak{sl}(2)$ quasi-exactly solvable operator $H_{\mathrm{qes}}$ from
Eq. (A.2):
$\sum_{a,b} C_{ab} \mathcal{J}_n^a \mathcal{J}_n^b + \sum_a C_a \mathcal{J}_n^a + C_0$. -/
def qesOperator (n : ℕ) (C₂ : Fin 3 → Fin 3 → ℝ) (C₁ : Fin 3 → ℝ) (C₀ : ℝ) :
    Module.End ℝ (ℝ[X]) :=
  (∑ a : Fin 3, ∑ b : Fin 3, C₂ a b • (qesGen n a * qesGen n b)) +
    (∑ a : Fin 3, C₁ a • qesGen n a) + C₀ • 1

theorem qesOperator_def (n : ℕ) (C₂ : Fin 3 → Fin 3 → ℝ) (C₁ : Fin 3 → ℝ) (C₀ : ℝ) :
    qesOperator n C₂ C₁ C₀ =
      (∑ a : Fin 3, ∑ b : Fin 3, C₂ a b • (qesGen n a * qesGen n b)) +
        (∑ a : Fin 3, C₁ a • qesGen n a) + C₀ • 1 := rfl

@[simp]
theorem qesOperator_apply (n : ℕ) (C₂ : Fin 3 → Fin 3 → ℝ) (C₁ : Fin 3 → ℝ) (C₀ : ℝ)
    (P : ℝ[X]) :
    qesOperator n C₂ C₁ C₀ P =
      (∑ a : Fin 3, ∑ b : Fin 3, C₂ a b • (qesGen n a (qesGen n b P))) +
        (∑ a : Fin 3, C₁ a • qesGen n a P) + C₀ • P := by
  simp only [qesOperator_def, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    mul_apply_eq_comp, one_apply_eq_self]

/-- Explicit expansion of $(\mathcal{J}_n^+)^2$ on $\mathbb{R}[X]$ (Eq. A.4):
$(\mathcal{J}_n^+)^2 P = X^4 P'' + 2(1 - n) X^3 P' + n(n - 1) X^2 P$. -/
theorem qesJPlus_sq_apply (n : ℕ) (P : ℝ[X]) :
    (qesJPlus n * qesJPlus n) P =
      Polynomial.X ^ 4 * P.derivative.derivative +
        Polynomial.C (2 * (1 - (n : ℝ))) * Polynomial.X ^ 3 * P.derivative +
        Polynomial.C ((n : ℝ) * ((n : ℝ) - 1)) * Polynomial.X ^ 2 * P := by
  simp only [mul_apply_eq_comp, qesJPlus_apply, Polynomial.derivative_mul,
    Polynomial.derivative_X_sq, Polynomial.derivative_X, Polynomial.smul_eq_C_mul,
    Polynomial.derivative_C, map_mul, map_sub, map_one, map_ofNat]
  ring

/-- Zhang's differential operator `zhangPolyOp` packaged as an $\mathbb{R}$-linear endomorphism
`Module.End ℝ (ℝ[X])`. -/
def zhangPolyEnd (S ξ₀ ξ₁ ξ₂ δ lam γ β : ℝ) : Module.End ℝ (ℝ[X]) where
  toFun := zhangPolyOp S ξ₀ ξ₁ ξ₂ δ lam γ β
  map_add' P Q := by simp only [zhangPolyOp_def, Polynomial.derivative_add]; ring
  map_smul' c P := by
    simp only [RingHom.id_apply, zhangPolyOp_def, Polynomial.smul_eq_C_mul,
      Polynomial.derivative_C_mul]
    ring

theorem zhangPolyEnd_def (S ξ₀ ξ₁ ξ₂ δ lam γ β : ℝ) :
    (zhangPolyEnd S ξ₀ ξ₁ ξ₂ δ lam γ β : ℝ[X] → ℝ[X]) =
      zhangPolyOp S ξ₀ ξ₁ ξ₂ δ lam γ β := rfl

@[simp]
theorem zhangPolyEnd_apply (S ξ₀ ξ₁ ξ₂ δ lam γ β : ℝ) (P : ℝ[X]) :
    zhangPolyEnd S ξ₀ ξ₁ ξ₂ δ lam γ β P = zhangPolyOp S ξ₀ ξ₁ ξ₂ δ lam γ β P := rfl

private lemma end_map_C_mul (T : Module.End ℝ (ℝ[X])) (c : ℝ) (P : ℝ[X]) :
    T (Polynomial.C c * P) = Polynomial.C c * T P := by
  rw [← Polynomial.smul_eq_C_mul, LinearMap.map_smul, Polynomial.smul_eq_C_mul]

private lemma qesGen_X_pow_coeff_gt (n k m : ℕ) (hm : k + 1 < m) (a : Fin 3) :
    (qesGen n a (Polynomial.X ^ k)).coeff m = 0 := by
  fin_cases a
  · rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, qesGen_zero, qesJPlus_X_pow,
      Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr (fun h ↦ by omega)]
  · rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, qesGen_one, qesJ0_X_pow,
      Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr (fun h ↦ by omega)]
  · rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, qesGen_two, qesJMinus_X_pow,
      Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr (fun h ↦ by omega)]

private lemma qesGen_pair_X_pow_coeff_add_two (n k : ℕ) (a b : Fin 3) :
    (qesGen n a (qesGen n b (Polynomial.X ^ k))).coeff (k + 2) =
      if a = 0 ∧ b = 0 then ((k : ℝ) - (n : ℝ)) * ((k : ℝ) + 1 - (n : ℝ)) else 0 := by
  fin_cases b
  · rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, qesGen_zero, qesJPlus_X_pow, end_map_C_mul]
    fin_cases a
    · rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, qesGen_zero, qesJPlus_X_pow, ← mul_assoc,
        ← map_mul, Polynomial.coeff_C_mul_X_pow, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      simp
    · rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, qesGen_one, qesJ0_X_pow, ← mul_assoc,
        ← map_mul, Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr (fun h ↦ by omega)]
      simp
    · rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, qesGen_two, qesJMinus_X_pow, ← mul_assoc,
        ← map_mul, Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr (fun h ↦ by omega)]
      simp
  · rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, qesGen_one, qesJ0_X_pow, end_map_C_mul,
      Polynomial.coeff_C_mul, qesGen_X_pow_coeff_gt n k (k + 2) (by omega) a, mul_zero]
    simp
  · rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, qesGen_two, qesJMinus_X_pow, end_map_C_mul,
      Polynomial.coeff_C_mul, qesGen_X_pow_coeff_gt n (k - 1) (k + 2) (by omega) a, mul_zero]
    simp

private lemma qesOperator_X_pow_coeff_add_two (n k : ℕ) (C₂ : Fin 3 → Fin 3 → ℝ)
    (C₁ : Fin 3 → ℝ) (C₀ : ℝ) :
    (qesOperator n C₂ C₁ C₀ (Polynomial.X ^ k)).coeff (k + 2) =
      C₂ 0 0 * ((k : ℝ) - (n : ℝ)) * ((k : ℝ) + 1 - (n : ℝ)) := by
  rw [qesOperator_apply]
  simp only [Polynomial.coeff_add, Polynomial.finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply,
    smul_eq_mul, Polynomial.coeff_X_pow, qesGen_pair_X_pow_coeff_add_two,
    qesGen_X_pow_coeff_gt n k (k + 2) (by omega), mul_zero, Finset.sum_const_zero, add_zero]
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp [mul_assoc]

private lemma qesOperator_X_pow_n_coeff_succ (n : ℕ) (C₂ : Fin 3 → Fin 3 → ℝ)
    (C₁ : Fin 3 → ℝ) (C₀ : ℝ) :
    (qesOperator n C₂ C₁ C₀ (Polynomial.X ^ n)).coeff (n + 1) = 0 := by
  have hplus_n : qesJPlus n (Polynomial.X ^ n) = 0 := by
    rw [qesJPlus_X_pow, sub_self, map_zero, zero_mul]
  have hlin : ∀ (a : Fin 3), (qesGen n a (Polynomial.X ^ n)).coeff (n + 1) = 0 := by
    intro a; fin_cases a
    · rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, qesGen_zero, hplus_n,
        Polynomial.coeff_zero]
    · rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, qesGen_one, qesJ0_X_pow,
        Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr (fun h ↦ by omega)]
    · rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, qesGen_two, qesJMinus_X_pow,
        Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr (fun h ↦ by omega)]
  have hterm : ∀ (a b : Fin 3),
      (qesGen n a (qesGen n b (Polynomial.X ^ n))).coeff (n + 1) = 0 := by
    intro a b; fin_cases b
    · rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, qesGen_zero, hplus_n, map_zero,
        Polynomial.coeff_zero]
    · rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, qesGen_one, qesJ0_X_pow, end_map_C_mul,
        Polynomial.coeff_C_mul, hlin a, mul_zero]
    · rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, qesGen_two, qesJMinus_X_pow,
        end_map_C_mul, Polynomial.coeff_C_mul]
      cases n with
      | zero => simp
      | succ m =>
        rw [Nat.add_sub_cancel, qesGen_X_pow_coeff_gt (m + 1) m (m + 2) (by omega) a, mul_zero]
  rw [qesOperator_apply]
  simp only [Polynomial.coeff_add, Polynomial.finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply,
    smul_eq_mul, Polynomial.coeff_X_pow, hterm, hlin, mul_zero, Finset.sum_const_zero, add_zero]
  simp

private lemma zhangPolyOp_X_pow (S ξ₀ ξ₁ ξ₂ δ lam γ β : ℝ) (k : ℕ) :
    zhangPolyOp S ξ₀ ξ₁ ξ₂ δ lam γ β (Polynomial.X ^ k) =
      Polynomial.C (2 * lam * (k : ℝ) + ξ₂) * Polynomial.X ^ (k + 2) +
        Polynomial.C ((k : ℝ) * ((k : ℝ) - 1) + 2 * (k : ℝ) * δ + ξ₁ / S ^ 2) *
          Polynomial.X ^ (k + 1) +
        Polynomial.C (-2 * β * (k : ℝ) + ξ₀ / S ^ 2) * Polynomial.X ^ k -
        Polynomial.C (4 * γ * (k : ℝ)) * Polynomial.X ^ (k - 1) := by
  rw [zhangPolyOp_def, Polynomial.derivative_X_pow, Polynomial.derivative_C_mul_X_pow]
  rcases k with _ | _ | m
  · simp
  · simp; ring
  · have hm1 : m + 2 - 1 - 1 = m := rfl
    have hm2 : ((m + 2 - 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have hm3 : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
    rw [hm1, hm2, hm3]
    simp only [Nat.add_sub_cancel, map_add, map_sub, map_mul, map_neg, map_one, map_ofNat]
    ring

private lemma zhangPolyEnd_X_pow_coeff_add_two (S ξ₀ ξ₁ ξ₂ δ lam γ β : ℝ) (k : ℕ) :
    (zhangPolyEnd S ξ₀ ξ₁ ξ₂ δ lam γ β (Polynomial.X ^ k)).coeff (k + 2) =
      2 * lam * (k : ℝ) + ξ₂ := by
  rw [zhangPolyEnd_apply, zhangPolyOp_X_pow]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]
  split_ifs <;> first | omega | ring

private lemma zhangPolyEnd_X_pow_coeff_succ (S ξ₀ ξ₁ ξ₂ δ lam γ β : ℝ) (n : ℕ) :
    (zhangPolyEnd S ξ₀ ξ₁ ξ₂ δ lam γ β (Polynomial.X ^ n)).coeff (n + 1) =
      (n : ℝ) * ((n : ℝ) - 1) + 2 * (n : ℝ) * δ + ξ₁ / S ^ 2 := by
  rw [zhangPolyEnd_apply, zhangPolyOp_X_pow]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]
  split_ifs <;> first | omega | ring

/-- Lie-algebraic QES obstruction (Appendix A.2): if Zhang's operator (Eq. 3.7) equals a quadratic
$\mathfrak{sl}(2)$ QES operator `qesOperator n C₂ C₁ C₀` (Eq. A.2), then the highest-order
coefficient $C_{++}$ (`C₂ 0 0`), $\lambda$, and $\xi_2$ all vanish, and the polynomial
constraint $n(n - 1) + 2 n \delta + \xi_1 / S^2 = 0$ is forced. -/
theorem zhangPolyEnd_eq_qesOperator_obstruction (S ξ₀ ξ₁ ξ₂ δ lam γ β : ℝ) (n : ℕ)
    (C₂ : Fin 3 → Fin 3 → ℝ) (C₁ : Fin 3 → ℝ) (C₀ : ℝ)
    (h : zhangPolyEnd S ξ₀ ξ₁ ξ₂ δ lam γ β = qesOperator n C₂ C₁ C₀) :
    C₂ 0 0 = 0 ∧ lam = 0 ∧ ξ₂ = 0 ∧
      (n : ℝ) * ((n : ℝ) - 1) + 2 * (n : ℝ) * δ + ξ₁ / S ^ 2 = 0 := by
  have hc0 : 2 * lam * (n : ℝ) + ξ₂ = 0 := by
    have he := congr_arg (fun T ↦ (T (Polynomial.X ^ n)).coeff (n + 2)) h
    rw [zhangPolyEnd_X_pow_coeff_add_two, qesOperator_X_pow_coeff_add_two] at he; simpa using he
  have hc1 : 2 * lam * ((n : ℝ) + 1) + ξ₂ = 2 * C₂ 0 0 := by
    have he := congr_arg (fun T ↦ (T (Polynomial.X ^ (n + 1))).coeff (n + 3)) h
    rw [zhangPolyEnd_X_pow_coeff_add_two, qesOperator_X_pow_coeff_add_two] at he
    push_cast at he; linarith
  have hc2 : 2 * lam * ((n : ℝ) + 2) + ξ₂ = 6 * C₂ 0 0 := by
    have he := congr_arg (fun T ↦ (T (Polynomial.X ^ (n + 2))).coeff (n + 4)) h
    rw [zhangPolyEnd_X_pow_coeff_add_two, qesOperator_X_pow_coeff_add_two] at he
    push_cast at he; linarith
  have h1 : (n : ℝ) * ((n : ℝ) - 1) + 2 * (n : ℝ) * δ + ξ₁ / S ^ 2 = 0 := by
    have he := congr_arg (fun T ↦ (T (Polynomial.X ^ n)).coeff (n + 1)) h
    rwa [zhangPolyEnd_X_pow_coeff_succ, qesOperator_X_pow_n_coeff_succ] at he
  have hC00 : C₂ 0 0 = 0 := by linarith
  have hlam : lam = 0 := by linarith
  have hxi2 : ξ₂ = 0 := by rw [hlam] at hc0; linarith
  exact ⟨hC00, hlam, hxi2, h1⟩

/-- Non-expressibility of Zhang's operator as a quadratic $\mathfrak{sl}(2)$ QES operator
whenever $\lambda \neq 0$ or $\xi_2 \neq 0$. -/
theorem zhangPolyEnd_ne_qesOperator (S ξ₀ ξ₁ ξ₂ δ lam γ β : ℝ) (h : lam ≠ 0 ∨ ξ₂ ≠ 0)
    (n : ℕ) (C₂ : Fin 3 → Fin 3 → ℝ) (C₁ : Fin 3 → ℝ) (C₀ : ℝ) :
    zhangPolyEnd S ξ₀ ξ₁ ξ₂ δ lam γ β ≠ qesOperator n C₂ C₁ C₀ := by
  intro heq
  rcases zhangPolyEnd_eq_qesOperator_obstruction S ξ₀ ξ₁ ξ₂ δ lam γ β n C₂ C₁ C₀ heq with
    ⟨_, hlam, hxi2, _⟩
  exact h.elim (fun hne ↦ hne hlam) (fun hne ↦ hne hxi2)

/-- Bound-state QES obstruction (Appendix A.2): for all bound-state energies $|\varepsilon| < 1$
and $\alpha \neq 0$, Zhang's differential operator (Eq. 3.7) with $\lambda = -\sqrt{(1 -
\varepsilon^2)/\alpha^2}$ is never expressible as an $\mathfrak{sl}(2)$ QES operator (Eq. A.2)
for any $n \in \mathbb{N}$ and any coefficients $C_{ab}, C_a, C_0$. -/
theorem zhangPolyEnd_ne_qesOperator_of_boundState {α ε : ℝ} (hα : α ≠ 0) (hε : |ε| < 1)
    (S ξ₀ ξ₁ ξ₂ δ γ β : ℝ) (n : ℕ) (C₂ : Fin 3 → Fin 3 → ℝ) (C₁ : Fin 3 → ℝ) (C₀ : ℝ) :
    zhangPolyEnd S ξ₀ ξ₁ ξ₂ δ (ansatzLam α ε) γ β ≠ qesOperator n C₂ C₁ C₀ :=
  zhangPolyEnd_ne_qesOperator S ξ₀ ξ₁ ξ₂ δ (ansatzLam α ε) γ β
    (Or.inl (ansatzLam_neg hα hε).ne) n C₂ C₁ C₀

/-! ### 3. Appendix A.3: Laplace Transform Laws (Eqs. A.5–A.6) and ODE Order Escalation -/

/-- Laplace transform of the $n$-th derivative (corrected Eq. A.6 with the finite boundary sum
$\sum_{k=1}^n s^{n-k} f^{(k-1)}(0^+)$), proved by induction from `integral_exp_neg_mul_deriv_Ioi`.
-/
theorem laplaceTransform_iteratedDeriv (f : ℝ → ℝ) (n : ℕ) (s : ℝ)
    (hcont : ∀ k < n, ContinuousWithinAt (iteratedDeriv k f) (Set.Ici 0) 0)
    (hdiff : ∀ k < n, ∀ t ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ (iteratedDeriv k f) t)
    (hint : ∀ k ≤ n, IntegrableOn (fun t ↦ Real.exp (-s * t) * iteratedDeriv k f t)
      (Set.Ioi 0)) :
    LaplaceTransform.realLaplaceTransform (iteratedDeriv n f) s =
      s ^ n * LaplaceTransform.realLaplaceTransform f s -
        ∑ k ∈ Finset.Icc 1 n, s ^ (n - k) * iteratedDeriv (k - 1) f 0 := by
  induction n with
  | zero => simp [LaplaceTransform.realLaplaceTransform_def]
  | succ n ih =>
    have h1 := integral_exp_neg_mul_deriv_Ioi (ψ' := iteratedDeriv (n + 1) f)
      (hcont n (Nat.lt_succ_self n))
      (fun t ht ↦ (hdiff n (Nat.lt_succ_self n) t ht).hasDerivAt.congr_deriv
        (by rw [iteratedDeriv_succ]))
      (by simpa [smul_eq_mul, neg_mul] using hint n (Nat.le_succ n))
      (by simpa [smul_eq_mul, neg_mul] using hint (n + 1) le_rfl)
    have h1' : LaplaceTransform.realLaplaceTransform (iteratedDeriv (n + 1) f) s =
        s * LaplaceTransform.realLaplaceTransform (iteratedDeriv n f) s -
          iteratedDeriv n f 0 := by
      simpa [LaplaceTransform.realLaplaceTransform_def, smul_eq_mul, neg_mul] using h1
    have ihn := ih (fun k hk ↦ hcont k (Nat.lt_succ_of_lt hk))
      (fun k hk t ht ↦ hdiff k (Nat.lt_succ_of_lt hk) t ht)
      (fun k hk ↦ hint k (Nat.le_succ_of_le hk))
    have hsum : ∑ k ∈ Finset.Icc 1 (n + 1), s ^ (n + 1 - k) * iteratedDeriv (k - 1) f 0 =
        (∑ k ∈ Finset.Icc 1 n, s * (s ^ (n - k) * iteratedDeriv (k - 1) f 0)) +
          iteratedDeriv n f 0 := by
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos n)]
      simp only [Nat.sub_self, pow_zero, one_mul, Nat.add_sub_cancel]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ n := (Finset.mem_Icc.mp hk).2
      rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ']; ring
    rw [h1', ihn, hsum, mul_sub, Finset.mul_sum]; ring

private lemma integrableOn_pow_mul_exp_neg_of_pos (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun t : ℝ ↦ t ^ k * Real.exp (-δ * t)) (Set.Ioi 0) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ k * Real.exp (-δ * t)) (Set.Ici 0) :=
    Continuous.continuousOn (by fun_prop)
  have hbig : (fun t : ℝ ↦ t ^ k * Real.exp (-δ * t)) =O[atTop]
      fun t ↦ Real.exp (-(δ / 2) * t) := by
    have hmul := (isLittleO_pow_exp_pos_mul_atTop k (half_pos hδ)).isBigO.mul
      (Asymptotics.isBigO_refl (fun t : ℝ ↦ Real.exp (-δ * t)) atTop)
    refine hmul.congr_right fun t ↦ ?_
    rw [← Real.exp_add]; congr 1; ring
  exact integrable_of_isBigO_exp_neg (half_pos hδ) hcont hbig

/-- Weighted exponential integrability of $e^{-s t} t^k f(t)$ on $(0, \infty)$ for all $k \in
\mathbb{N}$ and $s > a$ whenever $|f(t)| \le C e^{a t}$. -/
theorem integrableOn_pow_mul_exp_neg_mul {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Ioi 0)))
    {a C : ℝ} (hf_bound : ∀ t ∈ Set.Ioi (0 : ℝ), |f t| ≤ C * Real.exp (a * t))
    (k : ℕ) {s : ℝ} (has : a < s) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * (t ^ k * f t)) (Set.Ioi 0) := by
  have hdom : IntegrableOn (fun t : ℝ ↦ C * (t ^ k * Real.exp (-(s - a) * t))) (Set.Ioi 0) :=
    (integrableOn_pow_mul_exp_neg_of_pos k (sub_pos.mpr has)).const_mul C
  have hmeas : AEStronglyMeasurable (fun t ↦ Real.exp (-s * t) * (t ^ k * f t))
      (MeasureTheory.volume.restrict (Set.Ioi 0)) := by
    rw [show (fun t ↦ Real.exp (-s * t) * (t ^ k * f t)) =
      fun t ↦ (Real.exp (-s * t) * t ^ k) * f t from funext fun t ↦ by ring]
    exact (by fun_prop : Continuous fun t : ℝ ↦
      Real.exp (-s * t) * t ^ k).aestronglyMeasurable.mul hf_meas
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hexp_eq : Real.exp (-s * t) * Real.exp (a * t) = Real.exp (-(s - a) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ‖Real.exp (-s * t) * (t ^ k * f t)‖
      = Real.exp (-s * t) * t ^ k * |f t| := by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_nonneg (pow_nonneg (le_of_lt ht) _)]; ring
    _ ≤ Real.exp (-s * t) * t ^ k * (C * Real.exp (a * t)) :=
        mul_le_mul_of_nonneg_left (hf_bound t ht)
          (mul_nonneg (Real.exp_pos _).le (pow_nonneg (le_of_lt ht) _))
    _ = C * (t ^ k * Real.exp (-(s - a) * t)) := by rw [← hexp_eq]; ring

/-- Differentiation under the Laplace integral sign on `Metric.ball s ((s - a) / 2)`:
$\frac{d}{ds} \mathcal{L}(t^k f(t))(s) = -\mathcal{L}(t^{k+1} f(t))(s)$. -/
theorem hasDerivAt_laplaceTransform_pow {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Ioi 0)))
    {a C : ℝ} (hf_bound : ∀ t ∈ Set.Ioi (0 : ℝ), |f t| ≤ C * Real.exp (a * t))
    (k : ℕ) {s : ℝ} (has : a < s) :
    HasDerivAt (fun x ↦ LaplaceTransform.realLaplaceTransform (fun t ↦ t ^ k * f t) x)
      (-LaplaceTransform.realLaplaceTransform (fun t ↦ t ^ (k + 1) * f t) s) s := by
  let μ := MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun x t ↦ Real.exp (-x * t) * (t ^ k * f t)
  let F' : ℝ → ℝ → ℝ := fun x t ↦ -(Real.exp (-x * t) * (t ^ (k + 1) * f t))
  let r : ℝ := (s - a) / 2
  let sMid : ℝ := (s + a) / 2
  let bound : ℝ → ℝ := fun t ↦ C * (t ^ (k + 1) * Real.exp (-(sMid - a) * t))
  have hsMid_gt : a < sMid := by dsimp [sMid]; linarith
  have hF_meas : ∀ᶠ x in 𝓝 s, AEStronglyMeasurable (F x) μ :=
    Filter.Eventually.of_forall fun x ↦ by
      rw [show F x = fun t ↦ (Real.exp (-x * t) * t ^ k) * f t from funext fun t ↦ by
        dsimp [F]; ring]
      exact (by fun_prop : Continuous fun t : ℝ ↦
        Real.exp (-x * t) * t ^ k).aestronglyMeasurable.mul hf_meas
  have hF'_meas : AEStronglyMeasurable (F' s) μ := by
    rw [show F' s = fun t ↦ -(Real.exp (-s * t) * t ^ (k + 1)) * f t from funext fun t ↦ by
      dsimp [F']; ring]
    exact (by fun_prop : Continuous fun t : ℝ ↦
      -(Real.exp (-s * t) * t ^ (k + 1))).aestronglyMeasurable.mul hf_meas
  have h_bound : ∀ᵐ t ∂μ, ∀ x ∈ Metric.ball s r, ‖F' x t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht x hx
    have hx_gt : sMid ≤ x := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx; dsimp [sMid, r] at hx ⊢; linarith
    have hexp_le : Real.exp (-x * t) ≤ Real.exp (-sMid * t) :=
      Real.exp_le_exp.mpr (by nlinarith [show 0 < t from ht])
    have hexp_eq : Real.exp (-sMid * t) * Real.exp (a * t) =
        Real.exp (-(sMid - a) * t) := by rw [← Real.exp_add]; congr 1; ring
    calc ‖F' x t‖
        = Real.exp (-x * t) * t ^ (k + 1) * |f t| := by
          rw [Real.norm_eq_abs]; dsimp [F']
          rw [abs_neg, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
            abs_of_nonneg (pow_nonneg (le_of_lt ht) _)]; ring
      _ ≤ Real.exp (-sMid * t) * t ^ (k + 1) * (C * Real.exp (a * t)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hexp_le
            (pow_nonneg (le_of_lt ht) _)) (hf_bound t ht) (abs_nonneg _)
            (mul_nonneg (Real.exp_pos _).le (pow_nonneg (le_of_lt ht) _))
      _ = bound t := by dsimp [bound]; rw [← hexp_eq]; ring
  have h_diff : ∀ᵐ t ∂μ, ∀ x ∈ Metric.ball s r, HasDerivAt (F · t) (F' x t) x :=
    Filter.Eventually.of_forall fun t x _ ↦
      (((hasDerivAt_id' x).neg.mul_const t).exp.mul_const
        (t ^ k * f t)).congr_deriv (by dsimp [F']; ring)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds s (half_pos (sub_pos.mpr has)))
    hF_meas (integrableOn_pow_mul_exp_neg_mul hf_meas hf_bound k has) hF'_meas h_bound
    ((integrableOn_pow_mul_exp_neg_of_pos (k + 1) (sub_pos.mpr hsMid_gt)).const_mul C)
    h_diff).2
  have hint_neg : (∫ t in Set.Ioi (0 : ℝ), F' s t) =
      -LaplaceTransform.realLaplaceTransform (fun t ↦ t ^ (k + 1) * f t) s := by
    dsimp only [F']; rw [LaplaceTransform.realLaplaceTransform_def, ← integral_neg]
  simpa only [LaplaceTransform.realLaplaceTransform_def, F, μ, hint_neg] using hmain

/-- Power-multiplication law (Eq. A.6):
$\mathcal{L}(t^n f(t))(s) = (-1)^n F^{(n)}(s)$ for all $n \in \mathbb{N}$ and $s > a$. -/
theorem laplaceTransform_pow_mul {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Ioi 0)))
    {a C : ℝ} (hf_bound : ∀ t ∈ Set.Ioi (0 : ℝ), |f t| ≤ C * Real.exp (a * t))
    (n : ℕ) {s : ℝ} (has : a < s) :
    LaplaceTransform.realLaplaceTransform (fun t ↦ t ^ n * f t) s =
      (-1 : ℝ) ^ n * iteratedDeriv n (LaplaceTransform.realLaplaceTransform f) s := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    have hsq : ((-1 : ℝ) ^ n) * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
    have hev : iteratedDeriv n (LaplaceTransform.realLaplaceTransform f) =ᶠ[𝓝 s]
        fun x ↦ (-1 : ℝ) ^ n *
          LaplaceTransform.realLaplaceTransform (fun t ↦ t ^ n * f t) x := by
      filter_upwards [isOpen_Ioi.mem_nhds has] with x hx
      symm; rw [ih hx, ← mul_assoc, hsq, one_mul]
    have hd := (hasDerivAt_laplaceTransform_pow hf_meas hf_bound n has).const_mul ((-1 : ℝ) ^ n)
    have hder : iteratedDeriv (n + 1) (LaplaceTransform.realLaplaceTransform f) s =
        (-1 : ℝ) ^ n * (-LaplaceTransform.realLaplaceTransform (fun t ↦ t ^ (n + 1) * f t) s) :=
      by rw [iteratedDeriv_succ, hev.deriv_eq, hd.deriv]
    have hsq1 : ((-1 : ℝ) ^ (n + 1)) * (-1 : ℝ) ^ n = -1 := by
      rw [pow_succ]
      calc (-1 : ℝ) ^ n * (-1) * (-1 : ℝ) ^ n
          = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (-1) := by ring
        _ = -1 := by rw [hsq, one_mul]
    calc LaplaceTransform.realLaplaceTransform (fun t ↦ t ^ (n + 1) * f t) s
        = -(((-1 : ℝ) ^ (n + 1)) * (-1 : ℝ) ^ n) *
            LaplaceTransform.realLaplaceTransform (fun t ↦ t ^ (n + 1) * f t) s := by
          rw [hsq1]; ring
      _ = (-1 : ℝ) ^ (n + 1) *
            ((-1 : ℝ) ^ n *
              (-LaplaceTransform.realLaplaceTransform (fun t ↦ t ^ (n + 1) * f t) s)) := by
          ring
      _ = (-1 : ℝ) ^ (n + 1) *
            iteratedDeriv (n + 1) (LaplaceTransform.realLaplaceTransform f) s := by rw [← hder]

/-- Smoothness of the Laplace transform on $(a, \infty)$: every iterated derivative
`iteratedDeriv n (LaplaceTransform.realLaplaceTransform f)` is differentiable at every $s > a$. -/
theorem differentiableAt_iteratedDeriv_laplaceTransform {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Ioi 0)))
    {a C : ℝ} (hf_bound : ∀ t ∈ Set.Ioi (0 : ℝ), |f t| ≤ C * Real.exp (a * t))
    (n : ℕ) {s : ℝ} (has : a < s) :
    DifferentiableAt ℝ (iteratedDeriv n (LaplaceTransform.realLaplaceTransform f)) s := by
  have hev : iteratedDeriv n (LaplaceTransform.realLaplaceTransform f) =ᶠ[𝓝 s]
      fun x ↦ (-1 : ℝ) ^ n *
        LaplaceTransform.realLaplaceTransform (fun t ↦ t ^ n * f t) x := by
    filter_upwards [isOpen_Ioi.mem_nhds has] with x hx
    have hsq : ((-1 : ℝ) ^ n) * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
    symm; rw [laplaceTransform_pow_mul hf_meas hf_bound n hx, ← mul_assoc, hsq, one_mul]
  exact ((hasDerivAt_laplaceTransform_pow hf_meas hf_bound n has).const_mul
    ((-1 : ℝ) ^ n)).differentiableAt.congr_of_eventuallyEq hev

private lemma zhang_deriv_laplace_rel1 (F : ℝ → ℝ) (c a s : ℝ) (has : a < s)
    (hd0 : ∀ x > a, DifferentiableAt ℝ F x)
    (hd1 : ∀ x > a, DifferentiableAt ℝ (iteratedDeriv 1 F) x)
    (hd2 : ∀ x > a, DifferentiableAt ℝ (iteratedDeriv 2 F) x) :
    let G : ℝ → ℝ := fun x ↦ x * F x - c
    iteratedDeriv 1 G s = F s + s * iteratedDeriv 1 F s ∧
      iteratedDeriv 2 G s = 2 * iteratedDeriv 1 F s + s * iteratedDeriv 2 F s ∧
      iteratedDeriv 3 G s = 3 * iteratedDeriv 2 F s + s * iteratedDeriv 3 F s := by
  intro G
  have hG1 : ∀ x > a, HasDerivAt G (F x + x * iteratedDeriv 1 F x) x := fun x hx ↦
    (((hasDerivAt_id' x).mul (hd0 x hx).hasDerivAt).sub (hasDerivAt_const x c)).congr_deriv
      (by rw [iteratedDeriv_one]; ring)
  have hev1 : iteratedDeriv 1 G =ᶠ[𝓝 s] fun x ↦ F x + x * iteratedDeriv 1 F x := by
    filter_upwards [isOpen_Ioi.mem_nhds has] with x hx; rw [iteratedDeriv_one, (hG1 x hx).deriv]
  have hG2 : ∀ x > a, HasDerivAt (fun y ↦ F y + y * iteratedDeriv 1 F y)
      (2 * iteratedDeriv 1 F x + x * iteratedDeriv 2 F x) x := fun x hx ↦
    ((hd0 x hx).hasDerivAt.add ((hasDerivAt_id' x).mul (hd1 x hx).hasDerivAt)).congr_deriv
      (by simp only [iteratedDeriv_succ, iteratedDeriv_zero]; ring)
  have hev2 : iteratedDeriv 2 G =ᶠ[𝓝 s]
      fun x ↦ 2 * iteratedDeriv 1 F x + x * iteratedDeriv 2 F x := by
    filter_upwards [isOpen_Ioi.mem_nhds has] with x hx
    have hx_ev : iteratedDeriv 1 G =ᶠ[𝓝 x] fun y ↦ F y + y * iteratedDeriv 1 F y := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      rw [iteratedDeriv_one, (hG1 y hy).deriv]
    rw [iteratedDeriv_succ, hx_ev.deriv_eq, (hG2 x hx).deriv]
  have hG3 : HasDerivAt (fun y ↦ 2 * iteratedDeriv 1 F y + y * iteratedDeriv 2 F y)
      (3 * iteratedDeriv 2 F s + s * iteratedDeriv 3 F s) s :=
    (((hd1 s has).hasDerivAt.const_mul 2).add
      ((hasDerivAt_id' s).mul (hd2 s has).hasDerivAt)).congr_deriv
      (by simp only [iteratedDeriv_succ, iteratedDeriv_zero]; ring)
  exact ⟨hev1.eq_of_nhds, hev2.eq_of_nhds, by rw [iteratedDeriv_succ, hev2.deriv_eq, hG3.deriv]⟩

private lemma zhang_deriv_laplace_rel2 (F : ℝ → ℝ) (c₁ c₀ a s : ℝ) (has : a < s)
    (hd0 : ∀ x > a, DifferentiableAt ℝ F x)
    (hd1 : ∀ x > a, DifferentiableAt ℝ (iteratedDeriv 1 F) x)
    (hd2 : ∀ x > a, DifferentiableAt ℝ (iteratedDeriv 2 F) x) :
    let G : ℝ → ℝ := fun x ↦ x ^ 2 * F x - x * c₁ - c₀
    iteratedDeriv 3 G s =
      6 * iteratedDeriv 1 F s + 6 * s * iteratedDeriv 2 F s + s ^ 2 * iteratedDeriv 3 F s := by
  intro G
  have hG1 : ∀ x > a, HasDerivAt G (2 * x * F x + x ^ 2 * iteratedDeriv 1 F x - c₁) x :=
      fun x hx ↦ by
    have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    exact (((hsq.mul (hd0 x hx).hasDerivAt).sub ((hasDerivAt_id' x).mul_const c₁)).sub
      (hasDerivAt_const x c₀)).congr_deriv (by rw [iteratedDeriv_one]; ring)
  have hG2 : ∀ x > a, HasDerivAt (fun y ↦ 2 * y * F y + y ^ 2 * iteratedDeriv 1 F y - c₁)
      (2 * F x + 4 * x * iteratedDeriv 1 F x + x ^ 2 * iteratedDeriv 2 F x) x := fun x hx ↦ by
    have h1 := ((hasDerivAt_id' x).const_mul 2).mul (hd0 x hx).hasDerivAt
    have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    exact ((h1.add (hsq.mul (hd1 x hx).hasDerivAt)).sub (hasDerivAt_const x c₁)).congr_deriv
      (by simp only [iteratedDeriv_succ, iteratedDeriv_zero]; ring)
  have hev2 : iteratedDeriv 2 G =ᶠ[𝓝 s]
      fun x ↦ 2 * F x + 4 * x * iteratedDeriv 1 F x + x ^ 2 * iteratedDeriv 2 F x := by
    filter_upwards [isOpen_Ioi.mem_nhds has] with x hx
    have hx_ev : iteratedDeriv 1 G =ᶠ[𝓝 x]
        fun y ↦ 2 * y * F y + y ^ 2 * iteratedDeriv 1 F y - c₁ := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      rw [iteratedDeriv_one, (hG1 y hy).deriv]
    rw [iteratedDeriv_succ, hx_ev.deriv_eq, (hG2 x hx).deriv]
  have hG3 : HasDerivAt
      (fun y ↦ 2 * F y + 4 * y * iteratedDeriv 1 F y + y ^ 2 * iteratedDeriv 2 F y)
      (6 * iteratedDeriv 1 F s + 6 * s * iteratedDeriv 2 F s +
        s ^ 2 * iteratedDeriv 3 F s) s := by
    have h1 := (hd0 s has).hasDerivAt.const_mul 2
    have h2 := ((hasDerivAt_id' s).const_mul 4).mul (hd1 s has).hasDerivAt
    have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
    exact ((h1.add h2).add (hsq.mul (hd2 s has).hasDerivAt)).congr_deriv
      (by simp only [iteratedDeriv_succ, iteratedDeriv_zero]; ring)
  rw [iteratedDeriv_succ, hev2.deriv_eq, hG3.deriv]

/-- ODE order escalation under the Laplace transform (Appendix A.3): transforming Zhang's
second-order polynomial differential equation (Eq. 3.7) for $R$ on $(0, \infty)$ into $s$-space
for $F = \mathcal{L}(R)$ yields a third-order linear differential equation in $F(s)$ with leading
coefficient $-(s^2 + 2 \lambda s)$, because Eq. (3.7) carries degree-3 polynomial coefficients in
$r$. -/
theorem laplaceTransform_zhang_order_three (S ξ₀ ξ₁ ξ₂ δ lam γ β : ℝ) (R : ℝ → ℝ)
    (hR : IsZhangPolynomialEq S ξ₀ ξ₁ ξ₂ δ lam γ β R (Set.Ioi 0))
    (hcont : ∀ m < 2, ContinuousWithinAt (iteratedDeriv m R) (Set.Ici 0) 0)
    {a C s : ℝ}
    (hbound : ∀ m ≤ 2, ∀ t ∈ Set.Ioi (0 : ℝ), |iteratedDeriv m R t| ≤ C * Real.exp (a * t))
    (has : a < s) :
    let F := LaplaceTransform.realLaplaceTransform R;
    -(s ^ 2 + 2 * lam * s) * iteratedDeriv 3 F s +
      ((2 * δ - 6) * s + ξ₂ - 6 * lam) * iteratedDeriv 2 F s +
      (2 * β * s + 4 * δ - 6 - ξ₁ / S ^ 2) * iteratedDeriv 1 F s +
      (-4 * γ * s + 2 * β + ξ₀ / S ^ 2) * F s +
      4 * γ * R 0 = 0 := by
  intro F
  have hdiff_k : ∀ k < 2, ∀ t ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ (iteratedDeriv k R) t := by
    intro k hk t ht
    rcases show k = 0 ∨ k = 1 by omega with rfl | rfl
    · simpa using (hR t ht).1
    · simpa [iteratedDeriv_one] using (hR t ht).2.1
  have hcont0 : ContinuousOn R (Set.Ioi 0) :=
    fun t ht ↦ (hR t ht).1.continuousAt.continuousWithinAt
  have hcont1 : ContinuousOn (deriv R) (Set.Ioi 0) :=
    fun t ht ↦ (hR t ht).2.1.continuousAt.continuousWithinAt
  have hm0 : AEStronglyMeasurable (iteratedDeriv 0 R)
      (MeasureTheory.volume.restrict (Set.Ioi 0)) := by
    simpa using hcont0.aestronglyMeasurable measurableSet_Ioi
  have hm1 : AEStronglyMeasurable (iteratedDeriv 1 R)
      (MeasureTheory.volume.restrict (Set.Ioi 0)) := by
    simpa [iteratedDeriv_one] using hcont1.aestronglyMeasurable measurableSet_Ioi
  have hm2 :
      AEStronglyMeasurable (iteratedDeriv 2 R) (MeasureTheory.volume.restrict (Set.Ioi 0)) := by
    let rhs : ℝ → ℝ := fun t ↦
      -((2 * lam * t ^ 3 + 2 * δ * t ^ 2 - 2 * β * t - 4 * γ) * deriv R t +
        (ξ₂ * t ^ 2 + ξ₁ / S ^ 2 * t + ξ₀ / S ^ 2) * R t) / t ^ 3
    have hrhs_cont : ContinuousOn rhs (Set.Ioi 0) := ContinuousOn.div
      (ContinuousOn.neg (((Continuous.continuousOn (by fun_prop)).mul hcont1).add
        ((Continuous.continuousOn (by fun_prop)).mul hcont0)))
      (Continuous.continuousOn (by fun_prop)) (fun t ht ↦ pow_ne_zero 3 ht.ne')
    have heq_ae : iteratedDeriv 2 R =ᵐ[MeasureTheory.volume.restrict (Set.Ioi 0)] rhs := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      dsimp only [rhs]
      rw [eq_div_iff (pow_ne_zero 3 ht.ne')]
      linear_combination (hR t ht).2.2
    exact (hrhs_cont.aestronglyMeasurable measurableSet_Ioi).congr heq_ae.symm
  have hm_all : ∀ m ≤ 2,
      AEStronglyMeasurable (iteratedDeriv m R) (MeasureTheory.volume.restrict (Set.Ioi 0)) := by
    intro m hm
    rcases show m = 0 ∨ m = 1 ∨ m = 2 by omega with rfl | rfl | rfl <;> assumption
  have hint : ∀ m ≤ 2, ∀ (k : ℕ) (x : ℝ), a < x →
      IntegrableOn (fun t ↦ Real.exp (-x * t) * (t ^ k * iteratedDeriv m R t)) (Set.Ioi 0) :=
    fun m hm k x hax ↦ integrableOn_pow_mul_exp_neg_mul (hm_all m hm) (hbound m hm) k hax
  have hint0 : ∀ k ≤ 2, ∀ x, a < x →
      IntegrableOn (fun t ↦ Real.exp (-x * t) * iteratedDeriv k R t) (Set.Ioi 0) :=
    fun k hk x hax ↦ by simpa using hint k hk 0 x hax
  have hIoi_eq : ∀ x, a < x →
      LaplaceTransform.realLaplaceTransform (iteratedDeriv 1 R) x = x * F x - R 0 ∧
      LaplaceTransform.realLaplaceTransform (iteratedDeriv 2 R) x =
        x ^ 2 * F x - x * R 0 - deriv R 0 := by
    intro x hax
    have hL1 := laplaceTransform_iteratedDeriv R 1 x (fun k hk ↦ hcont k (by omega))
      (fun k hk ↦ hdiff_k k (by omega)) (fun k hk ↦ hint0 k (by omega) x hax)
    have hL2 := laplaceTransform_iteratedDeriv R 2 x hcont hdiff_k (fun k hk ↦ hint0 k hk x hax)
    have hs2 : (∑ k ∈ Finset.Icc 1 2, x ^ (2 - k) * iteratedDeriv (k - 1) R 0) =
        x * R 0 + deriv R 0 := by
      rw [Finset.sum_Icc_succ_top (by decide), Finset.sum_Icc_succ_top (by decide)]
      simp [iteratedDeriv_one]
    simp only [Finset.Icc_self, Finset.sum_singleton, tsub_self, pow_zero, one_mul,
      iteratedDeriv_zero, pow_one] at hL1
    rw [hs2] at hL2
    exact ⟨hL1, by linarith⟩
  have hdF : ∀ k : ℕ, ∀ x > a, DifferentiableAt ℝ (iteratedDeriv k F) x := fun k x hx ↦
    differentiableAt_iteratedDeriv_laplaceTransform hm0 (hbound 0 (by decide)) k hx
  have hevL1 : LaplaceTransform.realLaplaceTransform (iteratedDeriv 1 R) =ᶠ[𝓝 s]
      fun x ↦ x * F x - R 0 := by
    filter_upwards [isOpen_Ioi.mem_nhds has] with x hx; exact (hIoi_eq x hx).1
  have hevL2 : LaplaceTransform.realLaplaceTransform (iteratedDeriv 2 R) =ᶠ[𝓝 s]
      fun x ↦ x ^ 2 * F x - x * R 0 - deriv R 0 := by
    filter_upwards [isOpen_Ioi.mem_nhds has] with x hx; exact (hIoi_eq x hx).2
  have hrel1 := zhang_deriv_laplace_rel1 F (R 0) a s has
    (by simpa using hdF 0) (hdF 1) (hdF 2)
  have hrel2 := zhang_deriv_laplace_rel2 F (R 0) (deriv R 0) a s has
    (by simpa using hdF 0) (hdF 1) (hdF 2)
  have hL_pow : ∀ m ≤ 2, ∀ k : ℕ,
      LaplaceTransform.realLaplaceTransform (fun t ↦ t ^ k * iteratedDeriv m R t) s =
        (-1 : ℝ) ^ k *
          iteratedDeriv k (LaplaceTransform.realLaplaceTransform (iteratedDeriv m R)) s :=
    fun m hm k ↦ laplaceTransform_pow_mul (hm_all m hm) (hbound m hm) k has
  have hT_32 : LaplaceTransform.realLaplaceTransform (fun t ↦ t ^ 3 * iteratedDeriv 2 R t) s =
      -(s ^ 2 * iteratedDeriv 3 F s + 6 * s * iteratedDeriv 2 F s +
        6 * iteratedDeriv 1 F s) := by
    rw [hL_pow 2 (by decide) 3, Filter.EventuallyEq.iteratedDeriv_eq 3 hevL2, hrel2]; ring
  have hT_31 : LaplaceTransform.realLaplaceTransform (fun t ↦ t ^ 3 * iteratedDeriv 1 R t) s =
      -(3 * iteratedDeriv 2 F s + s * iteratedDeriv 3 F s) := by
    rw [hL_pow 1 (by decide) 3, Filter.EventuallyEq.iteratedDeriv_eq 3 hevL1, hrel1.2.2]; ring
  have hT_21 : LaplaceTransform.realLaplaceTransform (fun t ↦ t ^ 2 * iteratedDeriv 1 R t) s =
      2 * iteratedDeriv 1 F s + s * iteratedDeriv 2 F s := by
    rw [hL_pow 1 (by decide) 2, Filter.EventuallyEq.iteratedDeriv_eq 2 hevL1, hrel1.2.1]; ring
  have hT_11 : LaplaceTransform.realLaplaceTransform (fun t ↦ t ^ 1 * iteratedDeriv 1 R t) s =
      -(F s + s * iteratedDeriv 1 F s) := by
    rw [hL_pow 1 (by decide) 1, Filter.EventuallyEq.iteratedDeriv_eq 1 hevL1, hrel1.1]; ring
  have hT_01 : LaplaceTransform.realLaplaceTransform (iteratedDeriv 1 R) s = s * F s - R 0 :=
    (hIoi_eq s has).1
  have hT_20 : LaplaceTransform.realLaplaceTransform (fun t ↦ t ^ 2 * R t) s =
      iteratedDeriv 2 F s := by
    simpa [F] using hL_pow 0 (by decide) 2
  have hT_10 : LaplaceTransform.realLaplaceTransform (fun t ↦ t ^ 1 * R t) s =
      -iteratedDeriv 1 F s := by
    simpa [F] using hL_pow 0 (by decide) 1
  let q : Fin 8 → ℝ → ℝ := fun i t ↦ match i with
    | 0 => Real.exp (-s * t) * (t ^ 3 * iteratedDeriv 2 R t)
    | 1 => (2 * lam) * (Real.exp (-s * t) * (t ^ 3 * iteratedDeriv 1 R t))
    | 2 => (2 * δ) * (Real.exp (-s * t) * (t ^ 2 * iteratedDeriv 1 R t))
    | 3 => (-2 * β) * (Real.exp (-s * t) * (t ^ 1 * iteratedDeriv 1 R t))
    | 4 => (-4 * γ) * (Real.exp (-s * t) * (t ^ 0 * iteratedDeriv 1 R t))
    | 5 => ξ₂ * (Real.exp (-s * t) * (t ^ 2 * iteratedDeriv 0 R t))
    | 6 => (ξ₁ / S ^ 2) * (Real.exp (-s * t) * (t ^ 1 * iteratedDeriv 0 R t))
    | 7 => (ξ₀ / S ^ 2) * (Real.exp (-s * t) * (t ^ 0 * iteratedDeriv 0 R t))
  have hq : ∀ i : Fin 8, IntegrableOn (q i) (Set.Ioi 0) := by
    intro i
    fin_cases i <;> first
      | exact hint 2 (by decide) 3 s has
      | exact (hint _ (by decide) _ s has).const_mul _
  have hzero_sum : (∑ i : Fin 8, ∫ t in Set.Ioi (0 : ℝ), q i t) = 0 := by
    rw [← integral_finsetSum Finset.univ (fun i _ ↦ hq i)]
    have heq_on : Set.EqOn (fun t ↦ ∑ i : Fin 8, q i t) (fun _ ↦ 0) (Set.Ioi 0) := by
      intro t ht
      dsimp only
      rw [Fin.sum_univ_eight]
      dsimp [q]
      rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero, pow_zero, pow_one]
      linear_combination Real.exp (-s * t) * (hR t ht).2.2
    rw [setIntegral_congr_fun measurableSet_Ioi heq_on, integral_zero]
  rw [Fin.sum_univ_eight] at hzero_sum
  dsimp [q] at hzero_sum
  simp only [integral_const_mul, iteratedDeriv_zero, pow_zero, one_mul] at hzero_sum
  change LaplaceTransform.realLaplaceTransform (fun t ↦ t ^ 3 * iteratedDeriv 2 R t) s +
    (2 * lam) * LaplaceTransform.realLaplaceTransform (fun t ↦ t ^ 3 * iteratedDeriv 1 R t) s +
    (2 * δ) * LaplaceTransform.realLaplaceTransform (fun t ↦ t ^ 2 * iteratedDeriv 1 R t) s +
    (-2 * β) * LaplaceTransform.realLaplaceTransform (fun t ↦ t ^ 1 * iteratedDeriv 1 R t) s +
    (-4 * γ) * LaplaceTransform.realLaplaceTransform (iteratedDeriv 1 R) s +
    ξ₂ * LaplaceTransform.realLaplaceTransform (fun t ↦ t ^ 2 * R t) s +
    (ξ₁ / S ^ 2) * LaplaceTransform.realLaplaceTransform (fun t ↦ t ^ 1 * R t) s +
    (ξ₀ / S ^ 2) * F s = 0 at hzero_sum
  rw [hT_32, hT_31, hT_21, hT_11, hT_01, hT_20, hT_10] at hzero_sum
  linear_combination hzero_sum

end Papers.arxiv_2408_10598
