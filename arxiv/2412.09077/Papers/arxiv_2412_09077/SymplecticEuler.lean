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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Symplectic Euler Method and Figure 1 Harmonic Oscillator Structure Preservation

This module formalizes the Symplectic Euler, Explicit Euler, and Implicit Euler discretizations
for general Hamiltonian systems (`\eqref{eq:hamitonian}`, `\eqref{eq:symplecticeuler}`) and the
Figure 1 harmonic oscillator comparison from Section 1.2 of `arXiv:2412.09077v1`.

## Main declarations

* `Papers.arxiv_2412_09077.IsSymplecticEulerExplicitP`,
  `Papers.arxiv_2412_09077.IsSymplecticEulerImplicitP`,
  `Papers.arxiv_2412_09077.IsExplicitEulerStep`,
  `Papers.arxiv_2412_09077.IsImplicitEulerStep`: general Hamiltonian Euler step predicates.
* `Papers.arxiv_2412_09077.harmonicOscHam`,
  `Papers.arxiv_2412_09077.harmonicOsc_continuous_solution`,
  `Papers.arxiv_2412_09077.harmonicSympStep`,
  `Papers.arxiv_2412_09077.harmonicSympSeq`,
  `Papers.arxiv_2412_09077.harmonicSympStep_invariant`,
  `Papers.arxiv_2412_09077.harmonicSympSeq_invariant`,
  `Papers.arxiv_2412_09077.harmonicSympStep_det_eq_one`,
  `Papers.arxiv_2412_09077.harmonicExplicitEuler_norm_sq`,
  `Papers.arxiv_2412_09077.harmonicImplicitEuler_norm_sq`: Figure 1 harmonic oscillator.

## Source correspondence

* Section 1.2 of `arXiv:2412.09077v1` (`Manuscript.tex`, lines 150–177, `\eqref{eq:hamitonian}`,
  `\eqref{eq:symplecticeuler}`, Figure 1): with the sign convention
  `p' = -∂H/∂q`, `q' = ∂H/∂p`, the harmonic oscillator `p' = q`, `q' = -p` corresponds to
  `H(p, q) = -(p² + q²) / 2` (`Papers.arxiv_2412_09077.harmonicOscHam`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace Gradient

namespace Papers.arxiv_2412_09077

section SymplecticEuler

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- First Symplectic Euler step predicate (`p` explicit, `q` implicit) for a differentiable
Hamiltonian `Ham : H × H → ℝ` with step size `s > 0`:
`p_{k+1} = p_k - s • ∇_q Ham(p_k, q_{k+1})` and `q_{k+1} = q_k + s • ∇_p Ham(p_k, q_{k+1})`. -/
def IsSymplecticEulerExplicitP (Ham : H × H → ℝ) (s : ℝ) (pq pqNext : H × H) : Prop :=
  0 < s ∧ Differentiable ℝ Ham ∧
    pqNext.1 = pq.1 - s • gradient (fun q' ↦ Ham (pq.1, q')) pqNext.2 ∧
    pqNext.2 = pq.2 + s • gradient (fun p' ↦ Ham (p', pqNext.2)) pq.1

/-- Definitional characterization of `IsSymplecticEulerExplicitP`. -/
theorem isSymplecticEulerExplicitP_def (Ham : H × H → ℝ) (s : ℝ) (pq pqNext : H × H) :
    IsSymplecticEulerExplicitP Ham s pq pqNext ↔
      0 < s ∧ Differentiable ℝ Ham ∧
        pqNext.1 = pq.1 - s • gradient (fun q' ↦ Ham (pq.1, q')) pqNext.2 ∧
        pqNext.2 = pq.2 + s • gradient (fun p' ↦ Ham (p', pqNext.2)) pq.1 := (Iff.rfl)

@[simp, grind =]
theorem isSymplecticEulerExplicitP_iff {Ham : H × H → ℝ} {s : ℝ} {pq pqNext : H × H} :
    IsSymplecticEulerExplicitP Ham s pq pqNext ↔
      0 < s ∧ Differentiable ℝ Ham ∧
        pqNext.1 = pq.1 - s • gradient (fun q' ↦ Ham (pq.1, q')) pqNext.2 ∧
        pqNext.2 = pq.2 + s • gradient (fun p' ↦ Ham (p', pqNext.2)) pq.1 := (Iff.rfl)

/-- Second Symplectic Euler step predicate (`p` implicit, `q` explicit) for a differentiable
Hamiltonian `Ham : H × H → ℝ` with step size `s > 0`:
`p_{k+1} = p_k - s • ∇_q Ham(p_{k+1}, q_k)` and `q_{k+1} = q_k + s • ∇_p Ham(p_{k+1}, q_k)`. -/
def IsSymplecticEulerImplicitP (Ham : H × H → ℝ) (s : ℝ) (pq pqNext : H × H) : Prop :=
  0 < s ∧ Differentiable ℝ Ham ∧
    pqNext.1 = pq.1 - s • gradient (fun q' ↦ Ham (pqNext.1, q')) pq.2 ∧
    pqNext.2 = pq.2 + s • gradient (fun p' ↦ Ham (p', pq.2)) pqNext.1

/-- Definitional characterization of `IsSymplecticEulerImplicitP`. -/
theorem isSymplecticEulerImplicitP_def (Ham : H × H → ℝ) (s : ℝ) (pq pqNext : H × H) :
    IsSymplecticEulerImplicitP Ham s pq pqNext ↔
      0 < s ∧ Differentiable ℝ Ham ∧
        pqNext.1 = pq.1 - s • gradient (fun q' ↦ Ham (pqNext.1, q')) pq.2 ∧
        pqNext.2 = pq.2 + s • gradient (fun p' ↦ Ham (p', pq.2)) pqNext.1 := (Iff.rfl)

@[simp, grind =]
theorem isSymplecticEulerImplicitP_iff {Ham : H × H → ℝ} {s : ℝ} {pq pqNext : H × H} :
    IsSymplecticEulerImplicitP Ham s pq pqNext ↔
      0 < s ∧ Differentiable ℝ Ham ∧
        pqNext.1 = pq.1 - s • gradient (fun q' ↦ Ham (pqNext.1, q')) pq.2 ∧
        pqNext.2 = pq.2 + s • gradient (fun p' ↦ Ham (p', pq.2)) pqNext.1 := (Iff.rfl)

/-- Explicit Euler step predicate for a differentiable Hamiltonian `Ham : H × H → ℝ` with step
size `s > 0`. -/
def IsExplicitEulerStep (Ham : H × H → ℝ) (s : ℝ) (pq pqNext : H × H) : Prop :=
  0 < s ∧ Differentiable ℝ Ham ∧
    pqNext.1 = pq.1 - s • gradient (fun q' ↦ Ham (pq.1, q')) pq.2 ∧
    pqNext.2 = pq.2 + s • gradient (fun p' ↦ Ham (p', pq.2)) pq.1

/-- Definitional characterization of `IsExplicitEulerStep`. -/
theorem isExplicitEulerStep_def (Ham : H × H → ℝ) (s : ℝ) (pq pqNext : H × H) :
    IsExplicitEulerStep Ham s pq pqNext ↔
      0 < s ∧ Differentiable ℝ Ham ∧
        pqNext.1 = pq.1 - s • gradient (fun q' ↦ Ham (pq.1, q')) pq.2 ∧
        pqNext.2 = pq.2 + s • gradient (fun p' ↦ Ham (p', pq.2)) pq.1 := (Iff.rfl)

@[simp, grind =]
theorem isExplicitEulerStep_iff {Ham : H × H → ℝ} {s : ℝ} {pq pqNext : H × H} :
    IsExplicitEulerStep Ham s pq pqNext ↔
      0 < s ∧ Differentiable ℝ Ham ∧
        pqNext.1 = pq.1 - s • gradient (fun q' ↦ Ham (pq.1, q')) pq.2 ∧
        pqNext.2 = pq.2 + s • gradient (fun p' ↦ Ham (p', pq.2)) pq.1 := (Iff.rfl)

/-- Implicit Euler step predicate for a differentiable Hamiltonian `Ham : H × H → ℝ` with step
size `s > 0`. -/
def IsImplicitEulerStep (Ham : H × H → ℝ) (s : ℝ) (pq pqNext : H × H) : Prop :=
  0 < s ∧ Differentiable ℝ Ham ∧
    pqNext.1 = pq.1 - s • gradient (fun q' ↦ Ham (pqNext.1, q')) pqNext.2 ∧
    pqNext.2 = pq.2 + s • gradient (fun p' ↦ Ham (p', pqNext.2)) pqNext.1

/-- Definitional characterization of `IsImplicitEulerStep`. -/
theorem isImplicitEulerStep_def (Ham : H × H → ℝ) (s : ℝ) (pq pqNext : H × H) :
    IsImplicitEulerStep Ham s pq pqNext ↔
      0 < s ∧ Differentiable ℝ Ham ∧
        pqNext.1 = pq.1 - s • gradient (fun q' ↦ Ham (pqNext.1, q')) pqNext.2 ∧
        pqNext.2 = pq.2 + s • gradient (fun p' ↦ Ham (p', pqNext.2)) pqNext.1 := (Iff.rfl)

@[simp, grind =]
theorem isImplicitEulerStep_iff {Ham : H × H → ℝ} {s : ℝ} {pq pqNext : H × H} :
    IsImplicitEulerStep Ham s pq pqNext ↔
      0 < s ∧ Differentiable ℝ Ham ∧
        pqNext.1 = pq.1 - s • gradient (fun q' ↦ Ham (pqNext.1, q')) pqNext.2 ∧
        pqNext.2 = pq.2 + s • gradient (fun p' ↦ Ham (p', pqNext.2)) pqNext.1 := (Iff.rfl)

end SymplecticEuler

section HarmonicOscillator

/-- Harmonic oscillator Hamiltonian `H(p, q) = -(p² + q²) / 2` corresponding to the system
`p' = -∂H/∂q = q` and `q' = ∂H/∂p = -p`. -/
def harmonicOscHam (pq : ℝ × ℝ) : ℝ := -(pq.1 ^ 2 + pq.2 ^ 2) / 2

/-- Definitional formula for `harmonicOscHam`. -/
theorem harmonicOscHam_def (pq : ℝ × ℝ) : harmonicOscHam pq = -(pq.1 ^ 2 + pq.2 ^ 2) / 2 := (rfl)

/-- `harmonicOscHam` is differentiable everywhere on `ℝ × ℝ`. -/
theorem differentiable_harmonicOscHam : Differentiable ℝ harmonicOscHam := by
  have heq : harmonicOscHam = fun pq : ℝ × ℝ ↦ -(pq.1 ^ 2 + pq.2 ^ 2) * (1 / 2 : ℝ) := by
    ext pq
    simp [harmonicOscHam_def, div_eq_mul_inv]
  rw [heq]
  exact (((differentiable_fst.pow 2).add (differentiable_snd.pow 2)).neg).mul_const (1 / 2 : ℝ)

/-- Partial gradient of `harmonicOscHam` with respect to `p`. -/
@[simp]
theorem gradient_harmonicOscHam_fst (p q : ℝ) :
    gradient (fun p' ↦ harmonicOscHam (p', q)) p = -p := by
  have h : HasDerivAt (fun p' : ℝ ↦ harmonicOscHam (p', q)) (-p) p := by
    have hp := (((hasDerivAt_pow 2 p).add_const (q ^ 2)).neg).div_const (2 : ℝ)
    convert hp using 1
    · ext p'; simp [harmonicOscHam_def]
    · ring
  exact h.hasGradientAt'.gradient

/-- Partial gradient of `harmonicOscHam` with respect to `q`. -/
@[simp]
theorem gradient_harmonicOscHam_snd (p q : ℝ) :
    gradient (fun q' ↦ harmonicOscHam (p, q')) q = -q := by
  have h : HasDerivAt (fun q' : ℝ ↦ harmonicOscHam (p, q')) (-q) q := by
    have hq := (((hasDerivAt_pow 2 q).const_add (p ^ 2)).neg).div_const (2 : ℝ)
    convert hq using 1
    · ext q'; simp [harmonicOscHam_def]
    · ring
  exact h.hasGradientAt'.gradient

/-- Continuous exact solution `(sin t, cos t)` to the harmonic oscillator `p' = q`, `q' = -p`
with initial state `(0, 1)` and constant invariant `p² + q² = 1`. -/
theorem harmonicOsc_continuous_solution :
    (Real.sin 0 = 0 ∧ Real.cos 0 = 1) ∧
      (∀ t : ℝ,
        deriv Real.sin t = -gradient (fun q' ↦ harmonicOscHam (Real.sin t, q')) (Real.cos t) ∧
          deriv Real.cos t = gradient (fun p' ↦ harmonicOscHam (p', Real.cos t)) (Real.sin t)) ∧
      (∀ t : ℝ, Real.sin t ^ 2 + Real.cos t ^ 2 = 1) := by
  refine ⟨⟨Real.sin_zero, Real.cos_zero⟩, fun t ↦ ⟨?_, ?_⟩, Real.sin_sq_add_cos_sq⟩
  · simp [(Real.hasDerivAt_sin t).deriv]
  · simp [(Real.hasDerivAt_cos t).deriv]

/-- Closed-form Symplectic Euler step map `(p, q) ↦ ((1 - s²) p + s q, q - s p)` for the
harmonic oscillator. -/
def harmonicSympStep (s : ℝ) (pq : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - s ^ 2) * pq.1 + s * pq.2, pq.2 - s * pq.1)

/-- Definitional formula for `harmonicSympStep`. -/
theorem harmonicSympStep_def (s : ℝ) (pq : ℝ × ℝ) :
    harmonicSympStep s pq = ((1 - s ^ 2) * pq.1 + s * pq.2, pq.2 - s * pq.1) := (rfl)

/-- Exact characterization of the first Symplectic Euler step for `harmonicOscHam`. -/
theorem isSymplecticEulerExplicitP_harmonicOscHam_iff {s : ℝ} {pq pqNext : ℝ × ℝ} :
    IsSymplecticEulerExplicitP harmonicOscHam s pq pqNext ↔
      0 < s ∧ pqNext = harmonicSympStep s pq := by
  simp only [isSymplecticEulerExplicitP_iff, differentiable_harmonicOscHam, true_and,
    gradient_harmonicOscHam_snd, gradient_harmonicOscHam_fst, smul_eq_mul, harmonicSympStep_def]
  constructor
  · rintro ⟨hs, hp, hq⟩
    refine ⟨hs, Prod.ext ?_ ?_⟩
    · rw [hp, hq]; ring
    · rw [hq]; ring
  · rintro ⟨hs, rfl⟩
    refine ⟨hs, ?_, ?_⟩ <;> ring

/-- Exact preservation of the modified quadratic invariant `p² + q² - s p q` under the
Symplectic Euler map for the harmonic oscillator. -/
theorem harmonicSympStep_invariant (s : ℝ) (pq : ℝ × ℝ) :
    let pq' := harmonicSympStep s pq
    pq'.1 ^ 2 + pq'.2 ^ 2 - s * pq'.1 * pq'.2 = pq.1 ^ 2 + pq.2 ^ 2 - s * pq.1 * pq.2 := by
  dsimp only
  rw [harmonicSympStep_def]
  ring

/-- The Symplectic Euler transition matrix for the harmonic oscillator has determinant `1`
(area preservation). -/
theorem harmonicSympStep_det_eq_one (s : ℝ) :
    Matrix.det (Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => 1 - s ^ 2
      | 0, 1 => s
      | 1, 0 => -s
      | 1, 1 => (1 : ℝ)) = 1 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply]
  ring

/-- Coercivity and upper bound of the modified quadratic form `p² + q² - s p q` for `0 < s`. -/
theorem harmonicSymp_invariant_coercive {s : ℝ} (hs₀ : 0 < s) (p q : ℝ) :
    (1 - s / 2) * (p ^ 2 + q ^ 2) ≤ p ^ 2 + q ^ 2 - s * p * q ∧
      p ^ 2 + q ^ 2 - s * p * q ≤ (1 + s / 2) * (p ^ 2 + q ^ 2) := by
  have h1 : 0 ≤ (s / 2) * (p - q) ^ 2 := mul_nonneg (half_pos hs₀).le (sq_nonneg _)
  have h2 : 0 ≤ (s / 2) * (p + q) ^ 2 := mul_nonneg (half_pos hs₀).le (sq_nonneg _)
  constructor <;> linarith

/-- Iterated Symplectic Euler trajectory for the harmonic oscillator starting at `(0, 1)`. -/
def harmonicSympSeq (s : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 1)
  | k + 1 => harmonicSympStep s (harmonicSympSeq s k)

@[simp, grind =]
theorem harmonicSympSeq_zero (s : ℝ) : harmonicSympSeq s 0 = (0, 1) := (rfl)

@[simp, grind =]
theorem harmonicSympSeq_succ (s : ℝ) (k : ℕ) :
    harmonicSympSeq s (k + 1) = harmonicSympStep s (harmonicSympSeq s k) := (rfl)

/-- For `0 < s < 2`, the Symplectic Euler trajectory starting from `(0, 1)` satisfies the
Symplectic Euler step predicate at every step, preserves the modified quadratic invariant
`p_k² + q_k² - s p_k q_k = 1`, and stays bounded in an invariant ellipse. -/
theorem harmonicSympSeq_invariant {s : ℝ} (hs₀ : 0 < s) (hs₂ : s < 2) (k : ℕ) :
    IsSymplecticEulerExplicitP harmonicOscHam s (harmonicSympSeq s k) (harmonicSympSeq s (k + 1)) ∧
      (harmonicSympSeq s k).1 ^ 2 + (harmonicSympSeq s k).2 ^ 2 -
          s * (harmonicSympSeq s k).1 * (harmonicSympSeq s k).2 = 1 ∧
      (harmonicSympSeq s k).1 ^ 2 + (harmonicSympSeq s k).2 ^ 2 ≤ (1 - s / 2)⁻¹ := by
  have hinv : ∀ n : ℕ, (harmonicSympSeq s n).1 ^ 2 + (harmonicSympSeq s n).2 ^ 2 -
      s * (harmonicSympSeq s n).1 * (harmonicSympSeq s n).2 = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [harmonicSympSeq_succ, harmonicSympStep_invariant, ih]
  refine ⟨isSymplecticEulerExplicitP_harmonicOscHam_iff.mpr ⟨hs₀, rfl⟩, hinv k, ?_⟩
  have hc := (harmonicSymp_invariant_coercive hs₀
    (harmonicSympSeq s k).1 (harmonicSympSeq s k).2).1
  rw [hinv k] at hc
  have hpos : 0 < 1 - s / 2 := by linarith
  exact (le_inv_mul_iff₀ hpos).mpr (by simpa [mul_comm] using hc) |>.trans_eq (mul_one _)

/-- Exact characterization of the Explicit Euler step for `harmonicOscHam`. -/
theorem isExplicitEulerStep_harmonicOscHam_iff {s : ℝ} {pq pqNext : ℝ × ℝ} :
    IsExplicitEulerStep harmonicOscHam s pq pqNext ↔
      0 < s ∧ pqNext = (pq.1 + s * pq.2, pq.2 - s * pq.1) := by
  simp only [isExplicitEulerStep_iff, differentiable_harmonicOscHam, true_and,
    gradient_harmonicOscHam_snd, gradient_harmonicOscHam_fst, smul_eq_mul]
  constructor
  · rintro ⟨hs, hp, hq⟩
    refine ⟨hs, Prod.ext ?_ ?_⟩ <;> linarith
  · rintro ⟨hs, rfl⟩
    refine ⟨hs, ?_, ?_⟩ <;> ring

/-- Explicit Euler strictly inflates `p² + q²` by the factor `1 + s²` at every nonzero state. -/
theorem harmonicExplicitEuler_norm_sq {s : ℝ} {pq pqNext : ℝ × ℝ}
    (hstep : IsExplicitEulerStep harmonicOscHam s pq pqNext) :
    pqNext.1 ^ 2 + pqNext.2 ^ 2 = (1 + s ^ 2) * (pq.1 ^ 2 + pq.2 ^ 2) ∧
      (pq ≠ 0 → pq.1 ^ 2 + pq.2 ^ 2 < pqNext.1 ^ 2 + pqNext.2 ^ 2) := by
  obtain ⟨hs, rfl⟩ := isExplicitEulerStep_harmonicOscHam_iff.1 hstep
  have hid : (pq.1 + s * pq.2) ^ 2 + (pq.2 - s * pq.1) ^ 2 =
      (1 + s ^ 2) * (pq.1 ^ 2 + pq.2 ^ 2) := by ring
  refine ⟨hid, fun hpq ↦ ?_⟩
  rw [hid]
  have hnorm_pos : 0 < pq.1 ^ 2 + pq.2 ^ 2 := by
    by_contra hle
    push Not at hle
    have hp0 : pq.1 = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg pq.2]) (sq_nonneg _))
    have hq0 : pq.2 = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg pq.1]) (sq_nonneg _))
    exact hpq (Prod.ext hp0 hq0)
  nlinarith [sq_pos_of_pos hs]

/-- Exact characterization of the Implicit Euler step for `harmonicOscHam`. -/
theorem isImplicitEulerStep_harmonicOscHam_iff {s : ℝ} {pq pqNext : ℝ × ℝ} :
    IsImplicitEulerStep harmonicOscHam s pq pqNext ↔
      0 < s ∧ pqNext = ((pq.1 + s * pq.2) / (1 + s ^ 2), (pq.2 - s * pq.1) / (1 + s ^ 2)) := by
  simp only [isImplicitEulerStep_iff, differentiable_harmonicOscHam, true_and,
    gradient_harmonicOscHam_snd, gradient_harmonicOscHam_fst, smul_eq_mul]
  constructor
  · rintro ⟨hs, hp, hq⟩
    have hden : (1 + s ^ 2 : ℝ) ≠ 0 := by positivity
    refine ⟨hs, Prod.ext ?_ ?_⟩
    · apply eq_div_of_mul_eq hden; linear_combination hp + s * hq
    · apply eq_div_of_mul_eq hden; linear_combination hq - s * hp
  · rintro ⟨hs, rfl⟩
    have hden : (1 + s ^ 2 : ℝ) ≠ 0 := by positivity
    refine ⟨hs, ?_, ?_⟩ <;> · field_simp; ring

/-- Implicit Euler strictly shrinks `p² + q²` by `(1 + s²)⁻¹` at every nonzero state. -/
theorem harmonicImplicitEuler_norm_sq {s : ℝ} {pq pqNext : ℝ × ℝ}
    (hstep : IsImplicitEulerStep harmonicOscHam s pq pqNext) :
    pqNext.1 ^ 2 + pqNext.2 ^ 2 = (1 + s ^ 2)⁻¹ * (pq.1 ^ 2 + pq.2 ^ 2) ∧
      (pq ≠ 0 → pqNext.1 ^ 2 + pqNext.2 ^ 2 < pq.1 ^ 2 + pq.2 ^ 2) := by
  obtain ⟨hs, rfl⟩ := isImplicitEulerStep_harmonicOscHam_iff.1 hstep
  have hden : (1 + s ^ 2 : ℝ) ≠ 0 := by positivity
  have hid : ((pq.1 + s * pq.2) / (1 + s ^ 2)) ^ 2 + ((pq.2 - s * pq.1) / (1 + s ^ 2)) ^ 2 =
      (1 + s ^ 2)⁻¹ * (pq.1 ^ 2 + pq.2 ^ 2) := by
    field_simp
    ring
  refine ⟨hid, fun hpq ↦ ?_⟩
  rw [hid]
  have hnorm_pos : 0 < pq.1 ^ 2 + pq.2 ^ 2 := by
    by_contra hle
    push Not at hle
    have hp0 : pq.1 = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg pq.2]) (sq_nonneg _))
    have hq0 : pq.2 = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg pq.1]) (sq_nonneg _))
    exact hpq (Prod.ext hp0 hq0)
  have hinv_lt : (1 + s ^ 2 : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith [sq_pos_of_pos hs])
  nlinarith

/-- Exact characterization of the second Symplectic Euler step (`(p_{k+1}, q_k)`) for
`harmonicOscHam`. -/
theorem isSymplecticEulerImplicitP_harmonicOscHam_iff {s : ℝ} {pq pqNext : ℝ × ℝ} :
    IsSymplecticEulerImplicitP harmonicOscHam s pq pqNext ↔
      0 < s ∧ pqNext = (pq.1 + s * pq.2, (1 - s ^ 2) * pq.2 - s * pq.1) := by
  simp only [isSymplecticEulerImplicitP_iff, differentiable_harmonicOscHam, true_and,
    gradient_harmonicOscHam_snd, gradient_harmonicOscHam_fst, smul_eq_mul]
  constructor
  · rintro ⟨hs, hp, hq⟩
    refine ⟨hs, Prod.ext ?_ ?_⟩
    · linarith
    · rw [hq, hp]; ring
  · rintro ⟨hs, rfl⟩
    refine ⟨hs, ?_, ?_⟩ <;> ring

/-- Exact preservation of the modified quadratic invariant `p² + q² + s p q` under the second
Symplectic Euler variant for the harmonic oscillator. -/
theorem harmonicSympImplicitP_invariant {s : ℝ} {pq pqNext : ℝ × ℝ}
    (hstep : IsSymplecticEulerImplicitP harmonicOscHam s pq pqNext) :
    pqNext.1 ^ 2 + pqNext.2 ^ 2 + s * pqNext.1 * pqNext.2 =
      pq.1 ^ 2 + pq.2 ^ 2 + s * pq.1 * pq.2 := by
  obtain ⟨_, rfl⟩ := isSymplecticEulerImplicitP_harmonicOscHam_iff.1 hstep
  ring

end HarmonicOscillator

end Papers.arxiv_2412_09077
