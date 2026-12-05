module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ya-xiang Yuan, Yi Zhang, "A Symplectic
   Discretization Based Proximal Point Algorithm for Convex Minimization", arXiv:2412.09077,
   https://arxiv.org/abs/2412.09077. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_09077.PrecondProx

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Proximal Point Algorithms, Symplectic ODE, and Smooth–Nonsmooth SPPA Equivalence

This module formalizes the preconditioned PPA (`ppaSeq`), Güler's accelerated PPA (`gulerState`),
the continuous-time symplectic phase-space ODE (`IsSymplecticODESol`), the Symplectic Proximal
Point Algorithm (`sppaState`, `sppaX`, `sppaZ`, `sppaXtilde`, `sppaSubgrad`), and its equivalence
with the smooth Symplectic Euler discretization (`IsSmoothSPPASeq`) for `arXiv:2412.09077v1`.

## Main declarations

* `Papers.arxiv_2412_09077.ppaSeq`, `Papers.arxiv_2412_09077.gulerAlpha`,
  `Papers.arxiv_2412_09077.gulerState`, `Papers.arxiv_2412_09077.gulerX`,
  `Papers.arxiv_2412_09077.gulerV`, `Papers.arxiv_2412_09077.gulerA`,
  `Papers.arxiv_2412_09077.gulerY`: preconditioned PPA and Güler's accelerated PPA.
* `Papers.arxiv_2412_09077.IsSymplecticODESol`: continuous-time phase-space ODE and interior
  derivative API.
* `Papers.arxiv_2412_09077.IsSmoothSPPASeq`, `Papers.arxiv_2412_09077.sppaState`,
  `Papers.arxiv_2412_09077.sppaX`, `Papers.arxiv_2412_09077.sppaZ`,
  `Papers.arxiv_2412_09077.sppaXtilde`, `Papers.arxiv_2412_09077.sppaSubgrad`,
  `Papers.arxiv_2412_09077.isSmoothSPPASeq_sppa`,
  `Papers.arxiv_2412_09077.eq_sppa_of_isSmoothSPPASeq`: SPPA and smooth–nonsmooth consistency.

## Source correspondence

* Section 1.1 (`Manuscript.tex`, lines 98–125, `\eqref{eq:ppa}`):
  `Papers.arxiv_2412_09077.ppaSeq`, `Papers.arxiv_2412_09077.gulerState`,
  `Papers.arxiv_2412_09077.gulerX`, `Papers.arxiv_2412_09077.gulerV`,
  `Papers.arxiv_2412_09077.gulerA`, `Papers.arxiv_2412_09077.gulerY`.
* Section 1.2 (`Manuscript.tex`, lines 136–146, 180–206, `\eqref{eq:continuousmain}`,
  `\eqref{eq:discretemain}`) and Section 3 (line 429):
  `Papers.arxiv_2412_09077.IsSymplecticODESol`, `Papers.arxiv_2412_09077.IsSmoothSPPASeq`,
  `Papers.arxiv_2412_09077.sppaState`, `Papers.arxiv_2412_09077.sppaX`,
  `Papers.arxiv_2412_09077.sppaZ`, `Papers.arxiv_2412_09077.sppaXtilde`,
  `Papers.arxiv_2412_09077.sppaSubgrad`, `Papers.arxiv_2412_09077.isSmoothSPPASeq_sppa`,
  `Papers.arxiv_2412_09077.eq_sppa_of_isSmoothSPPASeq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology PaperLib.Optimization.FirstOrder
open scoped ENNReal InnerProductSpace Gradient

namespace Papers.arxiv_2412_09077

section DiscreteAlgorithms

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Iterate sequence `x_k` of the `L`-preconditioned proximal point algorithm with step sizes
`ρ : ℕ → ℝ` starting from `x₀`. -/
def ppaSeq (L : H →L[ℝ] H) (f : H → EReal) (ρ : ℕ → ℝ) (x₀ : H) : ℕ → H
  | 0 => x₀
  | k + 1 => precondProx L f (ρ k) (ppaSeq L f ρ x₀ k)

@[simp, grind =]
theorem ppaSeq_zero (L : H →L[ℝ] H) (f : H → EReal) (ρ : ℕ → ℝ) (x₀ : H) :
    ppaSeq L f ρ x₀ 0 = x₀ := (rfl)

@[simp, grind =]
theorem ppaSeq_succ (L : H →L[ℝ] H) (f : H → EReal) (ρ : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    ppaSeq L f ρ x₀ (k + 1) = precondProx L f (ρ k) (ppaSeq L f ρ x₀ k) := (rfl)

/-- Extrapolation weight `α_k = (√((A_k ρ_k)² + 4 A_k ρ_k) - A_k ρ_k) / 2` in Güler's accelerated
proximal point method. -/
def gulerAlpha (A_k ρ_k : ℝ) : ℝ :=
  (Real.sqrt ((A_k * ρ_k) ^ 2 + 4 * A_k * ρ_k) - A_k * ρ_k) / 2

/-- Definitional formula for `gulerAlpha`. -/
theorem gulerAlpha_def (A_k ρ_k : ℝ) :
    gulerAlpha A_k ρ_k = (Real.sqrt ((A_k * ρ_k) ^ 2 + 4 * A_k * ρ_k) - A_k * ρ_k) / 2 := (rfl)

/-- Quadratic recurrence identity `α_k ^ 2 = (1 - α_k) * A_k * ρ_k` for `0 ≤ A_k * ρ_k`. -/
theorem gulerAlpha_sq {A_k ρ_k : ℝ} (h : 0 ≤ A_k * ρ_k) :
    gulerAlpha A_k ρ_k ^ 2 = (1 - gulerAlpha A_k ρ_k) * A_k * ρ_k := by
  have hrad : 0 ≤ (A_k * ρ_k) ^ 2 + 4 * A_k * ρ_k := by nlinarith
  have hlin : 2 * gulerAlpha A_k ρ_k + A_k * ρ_k =
      Real.sqrt ((A_k * ρ_k) ^ 2 + 4 * A_k * ρ_k) := by rw [gulerAlpha_def]; ring
  have h2 : (2 * gulerAlpha A_k ρ_k + A_k * ρ_k) ^ 2 = (A_k * ρ_k) ^ 2 + 4 * A_k * ρ_k := by
    rw [hlin, Real.sq_sqrt hrad]
  linarith

/-- Combined state sequence `(x_k, v_k, A_k)` of Güler's accelerated proximal point method. -/
def gulerState (f : H → EReal) (ρ : ℕ → ℝ) (x₀ : H) (A : ℝ) : ℕ → H × H × ℝ
  | 0 => (x₀, x₀, A)
  | k + 1 =>
    let s := gulerState f ρ x₀ A k
    let α := gulerAlpha s.2.2 (ρ k)
    let y := (1 - α) • s.1 + α • s.2.1
    let xNext := precondProx (ContinuousLinearMap.id ℝ H) f (ρ k) y
    (xNext, s.2.1 + α⁻¹ • (xNext - y), (1 - α) * s.2.2)

/-- Primal iterate `x_k` of Güler's accelerated proximal point method. -/
def gulerX (f : H → EReal) (ρ : ℕ → ℝ) (x₀ : H) (A : ℝ) (k : ℕ) : H := (gulerState f ρ x₀ A k).1

/-- Auxiliary sequence `v_k` of Güler's accelerated proximal point method. -/
def gulerV (f : H → EReal) (ρ : ℕ → ℝ) (x₀ : H) (A : ℝ) (k : ℕ) : H :=
  (gulerState f ρ x₀ A k).2.1

/-- Estimate-sequence weight `A_k` of Güler's accelerated proximal point method. -/
def gulerA (f : H → EReal) (ρ : ℕ → ℝ) (x₀ : H) (A : ℝ) (k : ℕ) : ℝ :=
  (gulerState f ρ x₀ A k).2.2

/-- Coupling point `y_k = (1 - α_k) • x_k + α_k • v_k` in Güler's accelerated proximal point
method. -/
def gulerY (f : H → EReal) (ρ : ℕ → ℝ) (x₀ : H) (A : ℝ) (k : ℕ) : H :=
  let α := gulerAlpha (gulerA f ρ x₀ A k) (ρ k)
  (1 - α) • gulerX f ρ x₀ A k + α • gulerV f ρ x₀ A k

/-- Definitional formula for `gulerY`. -/
theorem gulerY_def (f : H → EReal) (ρ : ℕ → ℝ) (x₀ : H) (A : ℝ) (k : ℕ) :
    gulerY f ρ x₀ A k =
      (1 - gulerAlpha (gulerA f ρ x₀ A k) (ρ k)) • gulerX f ρ x₀ A k +
        gulerAlpha (gulerA f ρ x₀ A k) (ρ k) • gulerV f ρ x₀ A k := (rfl)

@[simp, grind =]
theorem gulerState_zero (f : H → EReal) (ρ : ℕ → ℝ) (x₀ : H) (A : ℝ) :
    gulerState f ρ x₀ A 0 = (x₀, x₀, A) := (rfl)

@[simp, grind =]
theorem gulerX_zero (f : H → EReal) (ρ : ℕ → ℝ) (x₀ : H) (A : ℝ) : gulerX f ρ x₀ A 0 = x₀ := (rfl)

@[simp, grind =]
theorem gulerV_zero (f : H → EReal) (ρ : ℕ → ℝ) (x₀ : H) (A : ℝ) : gulerV f ρ x₀ A 0 = x₀ := (rfl)

@[simp, grind =]
theorem gulerA_zero (f : H → EReal) (ρ : ℕ → ℝ) (x₀ : H) (A : ℝ) : gulerA f ρ x₀ A 0 = A := (rfl)

@[simp, grind =]
theorem gulerX_succ (f : H → EReal) (ρ : ℕ → ℝ) (x₀ : H) (A : ℝ) (k : ℕ) :
    gulerX f ρ x₀ A (k + 1) =
      precondProx (ContinuousLinearMap.id ℝ H) f (ρ k) (gulerY f ρ x₀ A k) := (rfl)

@[simp, grind =]
theorem gulerV_succ (f : H → EReal) (ρ : ℕ → ℝ) (x₀ : H) (A : ℝ) (k : ℕ) :
    gulerV f ρ x₀ A (k + 1) =
      gulerV f ρ x₀ A k +
        (gulerAlpha (gulerA f ρ x₀ A k) (ρ k))⁻¹ •
          (gulerX f ρ x₀ A (k + 1) - gulerY f ρ x₀ A k) := (rfl)

@[simp, grind =]
theorem gulerA_succ (f : H → EReal) (ρ : ℕ → ℝ) (x₀ : H) (A : ℝ) (k : ℕ) :
    gulerA f ρ x₀ A (k + 1) =
      (1 - gulerAlpha (gulerA f ρ x₀ A k) (ρ k)) * gulerA f ρ x₀ A k := (rfl)

/-- Combined primal–auxiliary state sequence `(x_k, z_k)` of the Symplectic Proximal Point
Algorithm (SPPA) starting from `(x₀, x₀)`. -/
def sppaState (L : H →L[ℝ] H) (f : H → EReal) (a b c : ℕ → ℝ) (x₀ : H) : ℕ → H × H
  | 0 => (x₀, x₀)
  | k + 1 =>
    let s := sppaState L f a b c x₀ k
    let xTilde := (1 / (b k + 1)) • s.2 + (b k / (b k + 1)) • s.1
    let xNext := precondProx L f (c k / (b k + 1)) xTilde
    let zNext := s.2 + (a k * (b k + 1) / c k) • (xNext - xTilde)
    (xNext, zNext)

/-- Primal iterate sequence `x_k` of SPPA. -/
def sppaX (L : H →L[ℝ] H) (f : H → EReal) (a b c : ℕ → ℝ) (x₀ : H) (k : ℕ) : H :=
  (sppaState L f a b c x₀ k).1

/-- Auxiliary phase-space iterate sequence `z_k` of SPPA. -/
def sppaZ (L : H →L[ℝ] H) (f : H → EReal) (a b c : ℕ → ℝ) (x₀ : H) (k : ℕ) : H :=
  (sppaState L f a b c x₀ k).2

/-- Convex combination center `x̃_{k+1} = (1 / (b_k + 1)) • z_k + (b_k / (b_k + 1)) • x_k` at step
`k` of SPPA. -/
def sppaXtilde (L : H →L[ℝ] H) (f : H → EReal) (a b c : ℕ → ℝ) (x₀ : H) (k : ℕ) : H :=
  (1 / (b k + 1)) • sppaZ L f a b c x₀ k + (b k / (b k + 1)) • sppaX L f a b c x₀ k

/-- Proximal subgradient certificate `∇̃f(x_{k+1}) = ((b_k + 1) / c_k) • L (x̃_{k+1} - x_{k+1})`
produced at step `k` of SPPA. -/
def sppaSubgrad (L : H →L[ℝ] H) (f : H → EReal) (a b c : ℕ → ℝ) (x₀ : H) (k : ℕ) : H :=
  ((b k + 1) / c k) • L (sppaXtilde L f a b c x₀ k - sppaX L f a b c x₀ (k + 1))

/-- Definitional formula for `sppaXtilde`. -/
theorem sppaXtilde_def (L : H →L[ℝ] H) (f : H → EReal) (a b c : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    sppaXtilde L f a b c x₀ k =
      (1 / (b k + 1)) • sppaZ L f a b c x₀ k + (b k / (b k + 1)) • sppaX L f a b c x₀ k := (rfl)

/-- Definitional formula for `sppaSubgrad`. -/
theorem sppaSubgrad_def (L : H →L[ℝ] H) (f : H → EReal) (a b c : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    sppaSubgrad L f a b c x₀ k =
      ((b k + 1) / c k) • L (sppaXtilde L f a b c x₀ k - sppaX L f a b c x₀ (k + 1)) := (rfl)

@[simp, grind =]
theorem sppaState_zero (L : H →L[ℝ] H) (f : H → EReal) (a b c : ℕ → ℝ) (x₀ : H) :
    sppaState L f a b c x₀ 0 = (x₀, x₀) := (rfl)

@[simp, grind =]
theorem sppaX_zero (L : H →L[ℝ] H) (f : H → EReal) (a b c : ℕ → ℝ) (x₀ : H) :
    sppaX L f a b c x₀ 0 = x₀ := (rfl)

@[simp, grind =]
theorem sppaZ_zero (L : H →L[ℝ] H) (f : H → EReal) (a b c : ℕ → ℝ) (x₀ : H) :
    sppaZ L f a b c x₀ 0 = x₀ := (rfl)

@[simp, grind =]
theorem sppaX_succ (L : H →L[ℝ] H) (f : H → EReal) (a b c : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    sppaX L f a b c x₀ (k + 1) =
      precondProx L f (c k / (b k + 1)) (sppaXtilde L f a b c x₀ k) := (rfl)

@[simp, grind =]
theorem sppaZ_succ (L : H →L[ℝ] H) (f : H → EReal) (a b c : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    sppaZ L f a b c x₀ (k + 1) =
      sppaZ L f a b c x₀ k +
        (a k * (b k + 1) / c k) • (sppaX L f a b c x₀ (k + 1) - sppaXtilde L f a b c x₀ k) := (rfl)

/-- Non-`⊥` property of `f` at `sppaX L f a b c x₀ (k + 1)`. -/
theorem apply_sppaX_succ_ne_bot {L : H →L[ℝ] H} {f : H → EReal} {a b c : ℕ → ℝ}
    (hf : IsClosedProperConvex f) (x₀ : H) (k : ℕ) :
    f (sppaX L f a b c x₀ (k + 1)) ≠ ⊥ := hf.isProper.ne_bot _

end DiscreteAlgorithms

/-! ### Continuous-time symplectic phase-space ODE and SPPA structural identities -/

section SymplecticODEAndSPPA

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Solution predicate for the continuous-time first-order phase-space ODE system on `[0, ∞)`:
`Z(t) = b_t X'(t) + c_t L⁻¹ ∇f(X(t)) + X(t)`, `Z'(t) = -a_t L⁻¹ ∇f(X(t))`, `X(0) = Z(0) = x₀`,
with `a, b, c > 0` on `(0, ∞)`, `a 0, b 0, c 0 ≥ 0`, and `a * b`, `X`, `Z` differentiable on
`[0, ∞)`. -/
def IsSymplecticODESol (L : H →L[ℝ] H) (hL : IsPosDefOp L) (f : H → ℝ) (a b c : ℝ → ℝ)
    (x₀ : H) (X Z : ℝ → H) : Prop :=
  (∀ t > 0, 0 < a t ∧ 0 < b t ∧ 0 < c t) ∧ (0 ≤ a 0 ∧ 0 ≤ b 0 ∧ 0 ≤ c 0) ∧
    DifferentiableOn ℝ (fun t ↦ a t * b t) (Ici 0) ∧
    DifferentiableOn ℝ X (Ici 0) ∧ DifferentiableOn ℝ Z (Ici 0) ∧
    X 0 = x₀ ∧ Z 0 = x₀ ∧
    (∀ t ≥ 0, Z t = b t • derivWithin X (Ici 0) t +
      c t • posDefInv L hL (gradient f (X t)) + X t) ∧
    (∀ t ≥ 0, derivWithin Z (Ici 0) t = -(a t) • posDefInv L hL (gradient f (X t)))

/-- Definitional formula for `IsSymplecticODESol`. -/
theorem isSymplecticODESol_def (L : H →L[ℝ] H) (hL : IsPosDefOp L) (f : H → ℝ) (a b c : ℝ → ℝ)
    (x₀ : H) (X Z : ℝ → H) :
    IsSymplecticODESol L hL f a b c x₀ X Z ↔
      (∀ t > 0, 0 < a t ∧ 0 < b t ∧ 0 < c t) ∧ (0 ≤ a 0 ∧ 0 ≤ b 0 ∧ 0 ≤ c 0) ∧
        DifferentiableOn ℝ (fun t ↦ a t * b t) (Ici 0) ∧
        DifferentiableOn ℝ X (Ici 0) ∧ DifferentiableOn ℝ Z (Ici 0) ∧
        X 0 = x₀ ∧ Z 0 = x₀ ∧
        (∀ t ≥ 0, Z t = b t • derivWithin X (Ici 0) t +
          c t • posDefInv L hL (gradient f (X t)) + X t) ∧
        (∀ t ≥ 0, derivWithin Z (Ici 0) t = -(a t) • posDefInv L hL (gradient f (X t))) :=
  (Iff.rfl)

@[simp, grind =]
theorem isSymplecticODESol_iff {L : H →L[ℝ] H} {hL : IsPosDefOp L} {f : H → ℝ} {a b c : ℝ → ℝ}
    {x₀ : H} {X Z : ℝ → H} :
    IsSymplecticODESol L hL f a b c x₀ X Z ↔
      (∀ t > 0, 0 < a t ∧ 0 < b t ∧ 0 < c t) ∧ (0 ≤ a 0 ∧ 0 ≤ b 0 ∧ 0 ≤ c 0) ∧
        DifferentiableOn ℝ (fun t ↦ a t * b t) (Ici 0) ∧
        DifferentiableOn ℝ X (Ici 0) ∧ DifferentiableOn ℝ Z (Ici 0) ∧
        X 0 = x₀ ∧ Z 0 = x₀ ∧
        (∀ t ≥ 0, Z t = b t • derivWithin X (Ici 0) t +
          c t • posDefInv L hL (gradient f (X t)) + X t) ∧
        (∀ t ≥ 0, derivWithin Z (Ici 0) t = -(a t) • posDefInv L hL (gradient f (X t))) :=
  (Iff.rfl)

namespace IsSymplecticODESol

variable {L : H →L[ℝ] H} {hL : IsPosDefOp L} {f : H → ℝ} {a b c : ℝ → ℝ} {x₀ : H} {X Z : ℝ → H}

/-- Positivity of `a t` for `t > 0`. -/
theorem a_pos (h : IsSymplecticODESol L hL f a b c x₀ X Z) {t : ℝ} (ht : 0 < t) : 0 < a t :=
  (h.1 t ht).1

/-- Positivity of `b t` for `t > 0`. -/
theorem b_pos (h : IsSymplecticODESol L hL f a b c x₀ X Z) {t : ℝ} (ht : 0 < t) : 0 < b t :=
  (h.1 t ht).2.1

/-- Positivity of `c t` for `t > 0`. -/
theorem c_pos (h : IsSymplecticODESol L hL f a b c x₀ X Z) {t : ℝ} (ht : 0 < t) : 0 < c t :=
  (h.1 t ht).2.2

/-- Nonnegativity of `a t` on `[0, ∞)`. -/
theorem a_nonneg (h : IsSymplecticODESol L hL f a b c x₀ X Z) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ a t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact h.2.1.1
  · exact (h.a_pos ht_pos).le

/-- Nonnegativity of `b t` on `[0, ∞)`. -/
theorem b_nonneg (h : IsSymplecticODESol L hL f a b c x₀ X Z) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ b t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact h.2.1.2.1
  · exact (h.b_pos ht_pos).le

/-- Nonnegativity of `c t` on `[0, ∞)`. -/
theorem c_nonneg (h : IsSymplecticODESol L hL f a b c x₀ X Z) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ c t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact h.2.1.2.2
  · exact (h.c_pos ht_pos).le

/-- Differentiability of `t ↦ a t * b t` on `[0, ∞)`. -/
theorem differentiableOn_mul_ab (h : IsSymplecticODESol L hL f a b c x₀ X Z) :
    DifferentiableOn ℝ (fun t ↦ a t * b t) (Ici 0) := h.2.2.1

/-- Differentiability of `X` on `[0, ∞)`. -/
theorem differentiableOn_X (h : IsSymplecticODESol L hL f a b c x₀ X Z) :
    DifferentiableOn ℝ X (Ici 0) := h.2.2.2.1

/-- Differentiability of `Z` on `[0, ∞)`. -/
theorem differentiableOn_Z (h : IsSymplecticODESol L hL f a b c x₀ X Z) :
    DifferentiableOn ℝ Z (Ici 0) := h.2.2.2.2.1

/-- Initial condition `X 0 = x₀`. -/
theorem X_zero (h : IsSymplecticODESol L hL f a b c x₀ X Z) : X 0 = x₀ := h.2.2.2.2.2.1

/-- Initial condition `Z 0 = x₀`. -/
theorem Z_zero (h : IsSymplecticODESol L hL f a b c x₀ X Z) : Z 0 = x₀ := h.2.2.2.2.2.2.1

/-- First phase-space equation `Z t = b t • derivWithin X (Ici 0) t + c t • L⁻¹ ∇f(X t) + X t`
for `t ≥ 0`. -/
theorem Z_eq (h : IsSymplecticODESol L hL f a b c x₀ X Z) {t : ℝ} (ht : 0 ≤ t) :
    Z t = b t • derivWithin X (Ici 0) t + c t • posDefInv L hL (gradient f (X t)) + X t :=
  h.2.2.2.2.2.2.2.1 t ht

/-- Second phase-space equation `derivWithin Z (Ici 0) t = -(a t) • L⁻¹ ∇f(X t)` for `t ≥ 0`. -/
theorem derivWithin_Z_eq (h : IsSymplecticODESol L hL f a b c x₀ X Z) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin Z (Ici 0) t = -(a t) • posDefInv L hL (gradient f (X t)) :=
  h.2.2.2.2.2.2.2.2 t ht

/-- Continuity of `X` on `[0, ∞)`. -/
theorem continuousOn_X (h : IsSymplecticODESol L hL f a b c x₀ X Z) : ContinuousOn X (Ici 0) :=
  h.differentiableOn_X.continuousOn

/-- Continuity of `Z` on `[0, ∞)`. -/
theorem continuousOn_Z (h : IsSymplecticODESol L hL f a b c x₀ X Z) : ContinuousOn Z (Ici 0) :=
  h.differentiableOn_Z.continuousOn

/-- Continuity of `t ↦ a t * b t` on `[0, ∞)`. -/
theorem continuousOn_mul_ab (h : IsSymplecticODESol L hL f a b c x₀ X Z) :
    ContinuousOn (fun t ↦ a t * b t) (Ici 0) := h.differentiableOn_mul_ab.continuousOn

private lemma ici_mem_nhds_of_pos {t : ℝ} (ht : 0 < t) : Ici (0 : ℝ) ∈ 𝓝 t :=
  Filter.mem_of_superset (isOpen_Ioi.mem_nhds ht) Ioi_subset_Ici_self

/-- Interior differentiability of `X` at any `t > 0`. -/
theorem differentiableAt_X (h : IsSymplecticODESol L hL f a b c x₀ X Z) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ X t := h.differentiableOn_X.differentiableAt (ici_mem_nhds_of_pos ht)

/-- Interior differentiability of `Z` at any `t > 0`. -/
theorem differentiableAt_Z (h : IsSymplecticODESol L hL f a b c x₀ X Z) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ Z t := h.differentiableOn_Z.differentiableAt (ici_mem_nhds_of_pos ht)

/-- Interior differentiability of `s ↦ a s * b s` at any `t > 0`. -/
theorem differentiableAt_mul_ab (h : IsSymplecticODESol L hL f a b c x₀ X Z) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ (fun s ↦ a s * b s) t :=
  h.differentiableOn_mul_ab.differentiableAt (ici_mem_nhds_of_pos ht)

/-- `HasDerivAt` for `X` at any interior point `t > 0`. -/
theorem hasDerivAt_X (h : IsSymplecticODESol L hL f a b c x₀ X Z) {t : ℝ} (ht : 0 < t) :
    HasDerivAt X (deriv X t) t := (h.differentiableAt_X ht).hasDerivAt

/-- `HasDerivAt` for `Z` at any interior point `t > 0`. -/
theorem hasDerivAt_Z (h : IsSymplecticODESol L hL f a b c x₀ X Z) {t : ℝ} (ht : 0 < t) :
    HasDerivAt Z (deriv Z t) t := (h.differentiableAt_Z ht).hasDerivAt

/-- `HasDerivAt` for `s ↦ a s * b s` at any interior point `t > 0`. -/
theorem hasDerivAt_mul_ab (h : IsSymplecticODESol L hL f a b c x₀ X Z) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ a s * b s) (deriv (fun s ↦ a s * b s) t) t :=
  (h.differentiableAt_mul_ab ht).hasDerivAt

/-- On `(0, ∞)`, `derivWithin X (Ici 0) t = deriv X t`. -/
theorem derivWithin_X_eq_deriv (h : IsSymplecticODESol L hL f a b c x₀ X Z) {t : ℝ} (ht : 0 < t) :
    derivWithin X (Ici 0) t = deriv X t :=
  (h.hasDerivAt_X ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht.le)

/-- On `(0, ∞)`, `derivWithin Z (Ici 0) t = deriv Z t`. -/
theorem derivWithin_Z_eq_deriv (h : IsSymplecticODESol L hL f a b c x₀ X Z) {t : ℝ} (ht : 0 < t) :
    derivWithin Z (Ici 0) t = deriv Z t :=
  (h.hasDerivAt_Z ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht.le)

/-- On `(0, ∞)`, `derivWithin (fun s ↦ a s * b s) (Ici 0) t = deriv (fun s ↦ a s * b s) t`. -/
theorem derivWithin_mul_ab_eq_deriv (h : IsSymplecticODESol L hL f a b c x₀ X Z) {t : ℝ}
    (ht : 0 < t) :
    derivWithin (fun s ↦ a s * b s) (Ici 0) t = deriv (fun s ↦ a s * b s) t :=
  (h.hasDerivAt_mul_ab ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht.le)

/-- Interior form of the `Z` coupling equation for `t > 0` using `deriv X t`. -/
theorem Z_eq_of_pos (h : IsSymplecticODESol L hL f a b c x₀ X Z) {t : ℝ} (ht : 0 < t) :
    Z t = b t • deriv X t + c t • posDefInv L hL (gradient f (X t)) + X t := by
  rw [h.Z_eq ht.le, h.derivWithin_X_eq_deriv ht]

/-- Interior form of the `Z'` equation for `t > 0` using `deriv Z t`. -/
theorem deriv_Z_eq_of_pos (h : IsSymplecticODESol L hL f a b c x₀ X Z) {t : ℝ} (ht : 0 < t) :
    deriv Z t = -(a t) • posDefInv L hL (gradient f (X t)) := by
  rw [← h.derivWithin_Z_eq_deriv ht, h.derivWithin_Z_eq ht.le]

end IsSymplecticODESol

/-- Symplectic Euler discretization of the continuous-time ODE for a smooth objective `f : H → ℝ`:
`x 0 = z 0 = x₀`, `z_k = b_k • (x_{k+1} - x_k) + c_k • L⁻¹ ∇f(x_{k+1}) + x_{k+1}`, and
`z_{k+1} = z_k - a_k • L⁻¹ ∇f(x_{k+1})`. -/
def IsSmoothSPPASeq (L : H →L[ℝ] H) (hL : IsPosDefOp L) (f : H → ℝ) (a b c : ℕ → ℝ)
    (x₀ : H) (x z : ℕ → H) : Prop :=
  (∀ k ≥ 1, 0 < a k ∧ 0 < b k ∧ 0 < c k) ∧ (0 ≤ a 0 ∧ 0 ≤ b 0 ∧ 0 ≤ c 0) ∧
    x 0 = x₀ ∧ z 0 = x₀ ∧
    (∀ k : ℕ, z k = b k • (x (k + 1) - x k) + c k • posDefInv L hL (gradient f (x (k + 1))) +
      x (k + 1)) ∧
    (∀ k : ℕ, z (k + 1) = z k - a k • posDefInv L hL (gradient f (x (k + 1))))

/-- Definitional formula for `IsSmoothSPPASeq`. -/
theorem isSmoothSPPASeq_def (L : H →L[ℝ] H) (hL : IsPosDefOp L) (f : H → ℝ) (a b c : ℕ → ℝ)
    (x₀ : H) (x z : ℕ → H) :
    IsSmoothSPPASeq L hL f a b c x₀ x z ↔
      (∀ k ≥ 1, 0 < a k ∧ 0 < b k ∧ 0 < c k) ∧ (0 ≤ a 0 ∧ 0 ≤ b 0 ∧ 0 ≤ c 0) ∧
        x 0 = x₀ ∧ z 0 = x₀ ∧
        (∀ k : ℕ, z k = b k • (x (k + 1) - x k) +
          c k • posDefInv L hL (gradient f (x (k + 1))) + x (k + 1)) ∧
        (∀ k : ℕ, z (k + 1) = z k - a k • posDefInv L hL (gradient f (x (k + 1)))) := (Iff.rfl)

@[simp, grind =]
theorem isSmoothSPPASeq_iff {L : H →L[ℝ] H} {hL : IsPosDefOp L} {f : H → ℝ} {a b c : ℕ → ℝ}
    {x₀ : H} {x z : ℕ → H} :
    IsSmoothSPPASeq L hL f a b c x₀ x z ↔
      (∀ k ≥ 1, 0 < a k ∧ 0 < b k ∧ 0 < c k) ∧ (0 ≤ a 0 ∧ 0 ≤ b 0 ∧ 0 ≤ c 0) ∧
        x 0 = x₀ ∧ z 0 = x₀ ∧
        (∀ k : ℕ, z k = b k • (x (k + 1) - x k) +
          c k • posDefInv L hL (gradient f (x (k + 1))) + x (k + 1)) ∧
        (∀ k : ℕ, z (k + 1) = z k - a k • posDefInv L hL (gradient f (x (k + 1)))) := (Iff.rfl)

/-- Subgradient optimality of SPPA: for `hL : IsPosDefOp L`, `hf : IsClosedProperConvex f`,
`0 ≤ b k`, and `0 < c k`, `sppaSubgrad L f a b c x₀ k` lies in
`TauCeti.subdifferential (innerₗ H) f (sppaX L f a b c x₀ (k + 1))`. -/
theorem sppaSubgrad_mem_subdifferential {L : H →L[ℝ] H} {f : H → EReal} {a b c : ℕ → ℝ}
    (hL : IsPosDefOp L) (hf : IsClosedProperConvex f) (x₀ : H) {k : ℕ}
    (hb : 0 ≤ b k) (hc : 0 < c k) :
    sppaSubgrad L f a b c x₀ k ∈
      TauCeti.subdifferential (innerₗ H) f (sppaX L f a b c x₀ (k + 1)) := by
  have hb1 : 0 < b k + 1 := by linarith
  have hτ : 0 < c k / (b k + 1) := div_pos hc hb1
  have hmem := subgrad_precondProx_mem_subdifferential hL hf hτ (sppaXtilde L f a b c x₀ k)
  simpa only [sppaSubgrad_def, sppaX_succ, inv_div] using hmem

/-- Finiteness (not `⊤`) of `f` at the next SPPA iterate `sppaX L f a b c x₀ (k + 1)`. -/
theorem apply_sppaX_succ_ne_top {L : H →L[ℝ] H} {f : H → EReal} {a b c : ℕ → ℝ}
    (hL : IsPosDefOp L) (hf : IsClosedProperConvex f) (x₀ : H) {k : ℕ}
    (hb : 0 ≤ b k) (hc : 0 < c k) :
    f (sppaX L f a b c x₀ (k + 1)) ≠ ⊤ :=
  TauCeti.ne_top_of_mem_subdifferential (innerₗ H)
    (sppaSubgrad_mem_subdifferential hL hf x₀ hb hc)

/-- Action of `posDefInv L hL` on `sppaSubgrad`. -/
@[simp, grind =]
theorem posDefInv_sppaSubgrad {L : H →L[ℝ] H} (hL : IsPosDefOp L) (f : H → EReal)
    (a b c : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    posDefInv L hL (sppaSubgrad L f a b c x₀ k) =
      ((b k + 1) / c k) • (sppaXtilde L f a b c x₀ k - sppaX L f a b c x₀ (k + 1)) := by
  rw [sppaSubgrad_def, ContinuousLinearMap.map_smul, posDefInv_apply]

/-- Discrete coupling identity of SPPA: for `0 ≤ b k` and `0 < c k`,
`z_k = b_k • (x_{k+1} - x_k) + c_k • L⁻¹ (sppaSubgrad k) + x_{k+1}`. -/
theorem sppaZ_eq {L : H →L[ℝ] H} (hL : IsPosDefOp L) (f : H → EReal) (a b c : ℕ → ℝ)
    (x₀ : H) {k : ℕ} (hb : 0 ≤ b k) (hc : 0 < c k) :
    sppaZ L f a b c x₀ k =
      b k • (sppaX L f a b c x₀ (k + 1) - sppaX L f a b c x₀ k) +
        c k • posDefInv L hL (sppaSubgrad L f a b c x₀ k) + sppaX L f a b c x₀ (k + 1) := by
  have hb1 : b k + 1 ≠ 0 := by linarith
  have hc0 : c k ≠ 0 := hc.ne'
  rw [posDefInv_sppaSubgrad, smul_smul, mul_div_cancel₀ _ hc0, sppaXtilde_def]
  set z_k := sppaZ L f a b c x₀ k
  set x_k := sppaX L f a b c x₀ k
  set x_next := sppaX L f a b c x₀ (k + 1)
  have hz : (b k + 1) * (1 / (b k + 1)) = 1 := mul_one_div_cancel hb1
  have hx : (b k + 1) * (b k / (b k + 1)) = b k := mul_div_cancel₀ _ hb1
  calc z_k = (1 : ℝ) • z_k + (b k - b k) • x_k := by simp
    _ = ((b k + 1) * (1 / (b k + 1))) • z_k +
          ((b k + 1) * (b k / (b k + 1)) - b k) • x_k := by rw [hz, hx]
    _ = b k • (x_next - x_k) +
          (b k + 1) • ((1 / (b k + 1)) • z_k + (b k / (b k + 1)) • x_k - x_next) + x_next := by
        module

/-- Discrete Euler step identity of SPPA: `z_{k+1} - z_k = -(a_k) • L⁻¹ (sppaSubgrad k)`. -/
theorem sppaZ_succ_sub_eq {L : H →L[ℝ] H} (hL : IsPosDefOp L) (f : H → EReal)
    (a b c : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    sppaZ L f a b c x₀ (k + 1) - sppaZ L f a b c x₀ k =
      -(a k) • posDefInv L hL (sppaSubgrad L f a b c x₀ k) := by
  rw [sppaZ_succ, add_sub_cancel_left, posDefInv_sppaSubgrad, neg_smul, smul_smul, ← smul_neg,
    neg_sub, mul_div_assoc]

/-- At any point `x` where `f : H → ℝ` is Fréchet differentiable, every convex subgradient of
`fun z ↦ (f z : EReal)` equals `gradient f x`. -/
theorem eq_gradient_of_mem_subdifferential_coe {f : H → ℝ} {x g : H} (hd : DifferentiableAt ℝ f x)
    (hg : g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x) :
    g = gradient f x := by
  have hmin : IsMinOn (fun z ↦ f z - innerₗ H z g) univ x :=
    (TauCeti.mem_subdifferential_coe_iff_isMinOn_sub (innerₗ H) f).1 hg
  have hloc : IsLocalMin (fun z ↦ f z - (InnerProductSpace.toDual ℝ H g) z) x :=
    Eventually.of_forall fun z ↦ by
      simpa [innerₗ_apply_apply, real_inner_comm] using hmin (mem_univ z)
  have hfderiv : HasFDerivAt (fun z ↦ f z - (InnerProductSpace.toDual ℝ H g) z)
      (InnerProductSpace.toDual ℝ H (gradient f x) - InnerProductSpace.toDual ℝ H g) x :=
    hd.hasGradientAt.hasFDerivAt.sub (InnerProductSpace.toDual ℝ H g).hasFDerivAt
  have hzero := hloc.hasFDerivAt_eq_zero hfderiv
  exact ((InnerProductSpace.toDual ℝ H).injective (sub_eq_zero.1 hzero)).symm

/-- For a differentiable convex function `f : H → ℝ`, `gradient f x` belongs to
`TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x`. -/
theorem gradient_mem_subdifferential_coe {f : H → ℝ} (hd : Differentiable ℝ f)
    (hconv : ConvexOn ℝ univ f) (x : H) :
    gradient f x ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  intro z
  have htan := (convexOn_iff_tangent_le_of_hasGradientAt convex_univ
    (fun u _ ↦ (hd u).hasGradientAt)).1 hconv x (mem_univ x) z (mem_univ z)
  simpa [innerₗ_apply_apply, real_inner_comm] using htan

/-- When `f : H → ℝ` is differentiable and convex on `H`, the SPPA subgradient certificate
`sppaSubgrad` coincides with `gradient f (x_{k+1})`. -/
theorem sppaSubgrad_coe_eq_gradient {L : H →L[ℝ] H} {f : H → ℝ} {a b c : ℕ → ℝ}
    (hL : IsPosDefOp L) (hd : Differentiable ℝ f) (hconv : ConvexOn ℝ univ f)
    (x₀ : H) {k : ℕ} (hb : 0 ≤ b k) (hc : 0 < c k) :
    sppaSubgrad L (fun z ↦ (f z : EReal)) a b c x₀ k =
      gradient f (sppaX L (fun z ↦ (f z : EReal)) a b c x₀ (k + 1)) :=
  eq_gradient_of_mem_subdifferential_coe (hd _)
    (sppaSubgrad_mem_subdifferential hL (isClosedProperConvex_coe hd.continuous hconv) x₀ hb hc)

/-- **Smooth-to-proximal consistency of SPPA.** When `f : H → ℝ` is differentiable and convex on
`H` and `(a, b, c)` satisfy the SPPA positivity conditions (with `0 < c 0` so the initial proximal
step is well-posed), the SPPA sequences `(sppaX, sppaZ)` satisfy `IsSmoothSPPASeq`. -/
theorem isSmoothSPPASeq_sppa {L : H →L[ℝ] H} {f : H → ℝ} {a b c : ℕ → ℝ}
    (hL : IsPosDefOp L) (hd : Differentiable ℝ f) (hconv : ConvexOn ℝ univ f)
    (hpos : ∀ k ≥ 1, 0 < a k ∧ 0 < b k ∧ 0 < c k) (h0 : 0 ≤ a 0 ∧ 0 ≤ b 0 ∧ 0 < c 0)
    (x₀ : H) :
    IsSmoothSPPASeq L hL f a b c x₀
      (sppaX L (fun z ↦ (f z : EReal)) a b c x₀)
      (sppaZ L (fun z ↦ (f z : EReal)) a b c x₀) := by
  have hb (k : ℕ) : 0 ≤ b k := by
    rcases k with _ | k
    · exact h0.2.1
    · exact (hpos (k + 1) (Nat.succ_le_succ (Nat.zero_le k))).2.1.le
  have hc (k : ℕ) : 0 < c k := by
    rcases k with _ | k
    · exact h0.2.2
    · exact (hpos (k + 1) (Nat.succ_le_succ (Nat.zero_le k))).2.2
  refine ⟨hpos, ⟨h0.1, h0.2.1, h0.2.2.le⟩, rfl, rfl, fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [← sppaSubgrad_coe_eq_gradient hL hd hconv x₀ (hb k) (hc k)]
    exact sppaZ_eq hL _ a b c x₀ (hb k) (hc k)
  · have hstep := sppaZ_succ_sub_eq hL (fun z ↦ (f z : EReal)) a b c x₀ k
    rw [sppaSubgrad_coe_eq_gradient hL hd hconv x₀ (hb k) (hc k), neg_smul] at hstep
    calc sppaZ L (fun z ↦ (f z : EReal)) a b c x₀ (k + 1)
        = sppaZ L (fun z ↦ (f z : EReal)) a b c x₀ k +
            (sppaZ L (fun z ↦ (f z : EReal)) a b c x₀ (k + 1) -
              sppaZ L (fun z ↦ (f z : EReal)) a b c x₀ k) := by abel
      _ = sppaZ L (fun z ↦ (f z : EReal)) a b c x₀ k -
            a k • posDefInv L hL
              (gradient f (sppaX L (fun z ↦ (f z : EReal)) a b c x₀ (k + 1))) := by
          rw [hstep, sub_eq_add_neg]

/-- **Uniqueness and equivalence of the smooth Symplectic Euler recursion with SPPA.** Any pair of
sequences `(x, z)` satisfying `IsSmoothSPPASeq L hL f a b c x₀ x z` for a differentiable convex
`f : H → ℝ` with `0 < c 0` coincides at every iterate with `(sppaX, sppaZ)`. -/
theorem eq_sppa_of_isSmoothSPPASeq {L : H →L[ℝ] H} {hL : IsPosDefOp L} {f : H → ℝ}
    {a b c : ℕ → ℝ} {x₀ : H} {x z : ℕ → H}
    (hs : IsSmoothSPPASeq L hL f a b c x₀ x z) (hd : Differentiable ℝ f)
    (hconv : ConvexOn ℝ univ f) (hc0 : 0 < c 0) (k : ℕ) :
    x k = sppaX L (fun u ↦ (f u : EReal)) a b c x₀ k ∧
      z k = sppaZ L (fun u ↦ (f u : EReal)) a b c x₀ k := by
  have hf : IsClosedProperConvex (fun u ↦ (f u : EReal)) :=
    isClosedProperConvex_coe hd.continuous hconv
  induction k with
  | zero => exact ⟨hs.2.2.1, hs.2.2.2.1⟩
  | succ k ih =>
    obtain ⟨ihx, ihz⟩ := ih
    have hb : 0 ≤ b k := by
      rcases k with _ | k
      · exact hs.2.1.2.1
      · exact (hs.1 (k + 1) (Nat.succ_le_succ (Nat.zero_le k))).2.1.le
    have hc : 0 < c k := by
      rcases k with _ | k
      · exact hc0
      · exact (hs.1 (k + 1) (Nat.succ_le_succ (Nat.zero_le k))).2.2
    have hb1 : 0 < b k + 1 := by linarith
    have hτ : 0 < c k / (b k + 1) := div_pos hc hb1
    have hzk := hs.2.2.2.2.1 k
    rw [ihx, ihz] at hzk
    set xTilde := sppaXtilde L (fun u ↦ (f u : EReal)) a b c x₀ k
    have hxt : (b k + 1) • xTilde =
        sppaZ L (fun u ↦ (f u : EReal)) a b c x₀ k +
          b k • sppaX L (fun u ↦ (f u : EReal)) a b c x₀ k := by
      simp only [xTilde, sppaXtilde_def, smul_add, smul_smul]
      rw [mul_one_div_cancel hb1.ne', mul_div_cancel₀ _ hb1.ne', one_smul]
    have hdiff : c k • posDefInv L hL (gradient f (x (k + 1))) =
        (b k + 1) • (xTilde - x (k + 1)) := by
      calc c k • posDefInv L hL (gradient f (x (k + 1)))
          = sppaZ L (fun u ↦ (f u : EReal)) a b c x₀ k -
              b k • (x (k + 1) - sppaX L (fun u ↦ (f u : EReal)) a b c x₀ k) - x (k + 1) := by
            rw [hzk]; abel
        _ = (sppaZ L (fun u ↦ (f u : EReal)) a b c x₀ k +
              b k • sppaX L (fun u ↦ (f u : EReal)) a b c x₀ k) - (b k + 1) • x (k + 1) := by
            module
        _ = (b k + 1) • (xTilde - x (k + 1)) := by rw [← hxt, smul_sub]
    have hgrad_eq : (c k / (b k + 1))⁻¹ • L (xTilde - x (k + 1)) = gradient f (x (k + 1)) := by
      have hL_eq := congrArg L hdiff
      rw [ContinuousLinearMap.map_smul, apply_posDefInv, ContinuousLinearMap.map_smul] at hL_eq
      rw [inv_div, div_eq_inv_mul, mul_smul, ← hL_eq, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    have hx_next : x (k + 1) = sppaX L (fun u ↦ (f u : EReal)) a b c x₀ (k + 1) := by
      rw [sppaX_succ, eq_precondProx_iff_mem_subdifferential hL hf hτ, hgrad_eq]
      exact gradient_mem_subdifferential_coe hd hconv (x (k + 1))
    refine ⟨hx_next, ?_⟩
    rw [hs.2.2.2.2.2 k, ihz, hx_next,
      ← sppaSubgrad_coe_eq_gradient hL hd hconv x₀ hb hc, sub_eq_add_neg, ← neg_smul,
      ← sppaZ_succ_sub_eq hL (fun u ↦ (f u : EReal)) a b c x₀ k, add_sub_cancel]

end SymplecticODEAndSPPA

end Papers.arxiv_2412_09077
