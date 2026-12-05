module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rostyslav Kozhan, Marcus Vaktnäs,
   "Angelesco and AT systems on the Unit Circle", arXiv:2410.12094,
   https://arxiv.org/abs/2410.12094. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2410_12094.Defs
public import Papers.arxiv_2410_12094.PhiVsPhi

import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Normality, Moment Matrices, Heine Formulas, and Type I/II Duality

Section 2 normality characterizations, determinantal representations, and Type I / Type II
equivalences for Laurent multiple orthogonal functions on the unit circle `Circle`, publicly
re-exporting the polynomial-vs-Laurent equivalence and sign-erratum counterexample from
`Papers.arxiv_2410_12094.PhiVsPhi`.

## Main declarations

* Linear system and normality characterization: `momentRhs`,
  `orthog_halfSpanEval_iff_mulVec_eq_zero`, `isMonicPhi_monicPhiAnsatz_iff_mulVec_eq`,
  `isPhiNormal_iff_det_momentMatrix_ne_zero`,
  `eq_zero_of_orthog_halfSpanEval_of_isPhiNormal`.
* Heine determinantal representation for `φ_n`: `heineMatrixPhi`, `heinePhi`,
  `heinePhi_isMonicPhi`, `eq_heinePhi_of_isMonicPhi`.
* Reversed Type II `φ_n^\sharp` normality and Heine formula:
  `isPhiNormal_iff_existsUnique_isMonicPhiSharp`, `heineMatrixPhiSharp`, `heinePhiSharp`,
  `heinePhiSharp_eq_sharp_heinePhi`, `heinePhiSharp_isMonicPhiSharp`,
  `eq_heinePhiSharp_of_isMonicPhiSharp`.
* Type I `ξ_n` and `ξ_n^\sharp` characterization: `typeIVectorOfCoeff`,
  `isPhiNormal_iff_existsUnique_isTypeIVector`, `isPhiNormal_iff_existsUnique_isTypeISharpVector`,
  `eq_zero_of_homog_typeI_of_isPhiNormal`.
* Polynomial vs Laurent normality (via `PhiVsPhi`): `IsMonicPhiWithWeight`, `IsWeightedPhiNormal`,
  `capPhiWeight`, `isCapPhiNormal_iff_weightedPhiNormal`,
  `isCapPhiNormal_iff_isPhiNormal_of_r_eq_one`, `remark_phi_vs_phi_sign_discrepancy`.
* Intended-domain witness: `exists_nondegenerate_isPhiNormal`.

## Source correspondence

`main.tex` (Section 2):
* `\label{normality condition}`: `isMonicPhi_monicPhiAnsatz_iff_mulVec_eq`,
  `isPhiNormal_iff_det_momentMatrix_ne_zero`.
* `\label{rem:Phi-vs-phi}`: `PhiVsPhi.lean`.
* `\label{eq:HeineII}`, `\label{eq:H1 tilde}`: `heineMatrixPhi`, `heinePhi`, `heinePhi_isMonicPhi`,
  `eq_heinePhi_of_isMonicPhi`.
* `\label{eq:monic type II mod sharp}`,
  `\label{eq:HeineII star}`: `isPhiNormal_iff_existsUnique_isMonicPhiSharp`,
  `heineMatrixPhiSharp`, `heinePhiSharp`, `heinePhiSharp_eq_sharp_heinePhi`,
  `heinePhiSharp_isMonicPhiSharp`.
* `\label{prop:typeI}`: `isPhiNormal_iff_existsUnique_isTypeIVector`,
  `isPhiNormal_iff_existsUnique_isTypeISharpVector`.
-/

@[expose] public section
noncomputable section

open Complex Finset MeasureTheory
open scoped ComplexConjugate Matrix Real

namespace Papers.arxiv_2410_12094

/-! ### Subsection 1: Linear-System Characterization and Moment-Matrix Criterion -/

/-- Right-hand side moment vector `b` for the monic Type II linear system `M_n c = -b`, with
`row = blockIndexEquiv n ⟨j, s⟩` entry `∫ z^{|n|/2} z^{(n_j - 2s)/2} dμ_j(z)`. -/
def momentRhs (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ)
    (row : Fin (multiIndexNorm n)) : ℂ :=
  let p := (blockIndexEquiv n).symm row
  ∫ z : Circle,
    halfPow t₀ (z : ℂ) (multiIndexNorm n : ℤ) *
      halfPow t₀ (z : ℂ) ((n p.1 : ℤ) - 2 * (p.2 : ℤ)) ∂(μ p.1)

theorem momentRhs_def (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ)
    (row : Fin (multiIndexNorm n)) :
    momentRhs t₀ μ n row =
      let p := (blockIndexEquiv n).symm row
      ∫ z : Circle,
        halfPow t₀ (z : ℂ) (multiIndexNorm n : ℤ) *
          halfPow t₀ (z : ℂ) ((n p.1 : ℤ) - 2 * (p.2 : ℤ)) ∂(μ p.1) := rfl

@[simp, grind =]
theorem momentRhs_apply (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ)
    (row : Fin (multiIndexNorm n)) :
    momentRhs t₀ μ n row =
      ∫ z : Circle,
        halfPow t₀ (z : ℂ) (multiIndexNorm n : ℤ) *
          halfPow t₀ (z : ℂ)
            ((n ((blockIndexEquiv n).symm row).1 : ℤ) -
              2 * (((blockIndexEquiv n).symm row).2 : ℤ)) ∂(μ ((blockIndexEquiv n).symm row).1) :=
  rfl

/-- Block-indexed evaluation of `momentRhs` along `blockIndexEquiv`. -/
theorem momentRhs_blockIndexEquiv (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ)
    (j : Fin r) (s : Fin (n j)) :
    momentRhs t₀ μ n (blockIndexEquiv n ⟨j, s⟩) =
      ∫ z : Circle,
        halfPow t₀ (z : ℂ) (multiIndexNorm n : ℤ) *
          halfPow t₀ (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ)) ∂(μ j) := by
  rw [momentRhs_def, Equiv.symm_apply_apply]

/-- Each entry of `momentRhs` matches the final column of `extMomentBlock`. -/
theorem momentRhs_blockIndexEquiv_eq_extMomentBlock_last (t₀ : ℝ) {r : ℕ}
    (μ : Fin r → Measure Circle) (n : Fin r → ℕ) (j : Fin r) (s : Fin (n j)) :
    momentRhs t₀ μ n (blockIndexEquiv n ⟨j, s⟩) =
      extMomentBlock t₀ μ n j s (Fin.last (multiIndexNorm n)) := by
  rw [momentRhs_blockIndexEquiv, extMomentBlock_last]

/-- Product of two half-integer powers on `Circle` is integrable for any finite Borel measure. -/
theorem integrable_halfPow_mul_halfPow_circle (t₀ : ℝ) (μ : Measure Circle) [IsFiniteMeasure μ]
    (a b : ℤ) :
    Integrable (fun z : Circle ↦ halfPow t₀ (z : ℂ) a * halfPow t₀ (z : ℂ) b) μ := by
  simpa only [← halfPow_add_circle] using integrable_halfPow_circle t₀ μ (a + b)

/-- Product of `halfSpanEval` and a half-integer power on `Circle` is integrable for any finite
Borel measure. -/
theorem integrable_halfSpanEval_mul_halfPow_circle (t₀ : ℝ) (start : ℤ) {d : ℕ} (c : Fin d → ℂ)
    (μ : Measure Circle) [IsFiniteMeasure μ] (m : ℤ) :
    Integrable (fun z : Circle ↦ halfSpanEval t₀ start c (z : ℂ) * halfPow t₀ (z : ℂ) m) μ := by
  simp only [halfSpanEval_def, Finset.sum_mul]
  refine integrable_finsetSum _ fun s _ ↦ ?_
  simpa only [mul_assoc] using (integrable_halfPow_mul_halfPow_circle t₀ μ _ m).const_mul (c s)

/-- Product of `monicPhiAnsatz` and a half-integer power on `Circle` is integrable for any finite
Borel measure. -/
theorem integrable_monicPhiAnsatz_mul_halfPow_circle (t₀ : ℝ) (N : ℕ) (c : Fin N → ℂ)
    (μ : Measure Circle) [IsFiniteMeasure μ] (m : ℤ) :
    Integrable (fun z : Circle ↦ monicPhiAnsatz t₀ N c (z : ℂ) * halfPow t₀ (z : ℂ) m) μ := by
  simp only [monicPhiAnsatz_def, add_mul]
  exact (integrable_halfPow_mul_halfPow_circle t₀ μ (N : ℤ) m).add
    (integrable_halfSpanEval_mul_halfPow_circle t₀ (-(N : ℤ)) c μ m)

/-- Integrating `halfSpanEval t₀ (-|n|) c` against the `(j, s)` test monomial computes the
`(blockIndexEquiv n ⟨j, s⟩)` entry of `momentMatrix t₀ μ n *ᵥ c`. -/
theorem integral_halfSpanEval_mul_halfPow_eq_mulVec (t₀ : ℝ) {r : ℕ}
    (μ : Fin r → Measure Circle) [∀ j, IsFiniteMeasure (μ j)] (n : Fin r → ℕ)
    (c : Fin (multiIndexNorm n) → ℂ) (j : Fin r) (s : Fin (n j)) :
    ∫ z : Circle,
      halfSpanEval t₀ (-(multiIndexNorm n : ℤ)) c (z : ℂ) *
        halfPow t₀ (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ)) ∂(μ j) =
      (momentMatrix t₀ μ n *ᵥ c) (blockIndexEquiv n ⟨j, s⟩) := by
  simp only [halfSpanEval_def, Finset.sum_mul, Matrix.mulVec, dotProduct,
    momentMatrix_blockIndexEquiv, momentBlock_apply]
  rw [integral_finsetSum _ fun l _ ↦ by
    simpa only [mul_assoc] using
      (integrable_halfPow_mul_halfPow_circle t₀ (μ j) _ _).const_mul (c l)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp_rw [mul_assoc]
  rw [integral_const_mul, mul_comm (c l)]

/-- Homogeneous orthogonality of `halfSpanEval t₀ (-|n|) c` is equivalent to `M_n *ᵥ c = 0`. -/
theorem orthog_halfSpanEval_iff_mulVec_eq_zero (t₀ : ℝ) {r : ℕ}
    (μ : Fin r → Measure Circle) [∀ j, IsFiniteMeasure (μ j)] (n : Fin r → ℕ)
    (c : Fin (multiIndexNorm n) → ℂ) :
    (∀ (j : Fin r) (s : Fin (n j)),
      ∫ z : Circle,
        halfSpanEval t₀ (-(multiIndexNorm n : ℤ)) c (z : ℂ) *
          halfPow t₀ (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ)) ∂(μ j) = 0) ↔
      momentMatrix t₀ μ n *ᵥ c = 0 := by
  constructor
  · intro h
    ext row
    obtain ⟨⟨j, s⟩, rfl⟩ := (blockIndexEquiv n).surjective row
    rw [Pi.zero_apply, ← integral_halfSpanEval_mul_halfPow_eq_mulVec t₀ μ n c j s, h j s]
  · intro h j s
    rw [integral_halfSpanEval_mul_halfPow_eq_mulVec t₀ μ n c j s, h, Pi.zero_apply]

/-- Integrating `monicPhiAnsatz t₀ |n| c` against the `(j, s)` test monomial computes the
`(blockIndexEquiv n ⟨j, s⟩)` entry of `M_n *ᵥ c + momentRhs t₀ μ n`. -/
theorem integral_monicPhiAnsatz_mul_halfPow_eq_mulVec_add_momentRhs (t₀ : ℝ) {r : ℕ}
    (μ : Fin r → Measure Circle) [∀ j, IsFiniteMeasure (μ j)] (n : Fin r → ℕ)
    (c : Fin (multiIndexNorm n) → ℂ) (j : Fin r) (s : Fin (n j)) :
    ∫ z : Circle,
      monicPhiAnsatz t₀ (multiIndexNorm n) c (z : ℂ) *
        halfPow t₀ (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ)) ∂(μ j) =
      (momentMatrix t₀ μ n *ᵥ c + momentRhs t₀ μ n) (blockIndexEquiv n ⟨j, s⟩) := by
  simp only [monicPhiAnsatz_def, add_mul, Pi.add_apply, momentRhs_blockIndexEquiv]
  rw [integral_add
    (integrable_halfPow_mul_halfPow_circle t₀ (μ j) _ _)
    (integrable_halfSpanEval_mul_halfPow_circle t₀ (-(multiIndexNorm n : ℤ)) c (μ j) _),
    integral_halfSpanEval_mul_halfPow_eq_mulVec t₀ μ n c j s, add_comm]

/-- A `monicPhiAnsatz` satisfies `IsMonicPhi` if and only if its coefficient vector solves the
linear system `M_n *ᵥ c = -momentRhs t₀ μ n`. -/
theorem isMonicPhi_monicPhiAnsatz_iff_mulVec_eq (t₀ : ℝ) {r : ℕ}
    (μ : Fin r → Measure Circle) [∀ j, IsFiniteMeasure (μ j)] (n : Fin r → ℕ)
    (c : Fin (multiIndexNorm n) → ℂ) :
    IsMonicPhi t₀ μ n (monicPhiAnsatz t₀ (multiIndexNorm n) c) ↔
      momentMatrix t₀ μ n *ᵥ c = -momentRhs t₀ μ n := by
  rw [isMonicPhi_def, and_iff_right ⟨c, rfl⟩]
  constructor
  · intro h
    ext row
    obtain ⟨⟨j, s⟩, rfl⟩ := (blockIndexEquiv n).surjective row
    have hjs := h j s
    rw [integral_monicPhiAnsatz_mul_halfPow_eq_mulVec_add_momentRhs t₀ μ n c j s,
      Pi.add_apply] at hjs
    rw [Pi.neg_apply, eq_neg_iff_add_eq_zero]
    exact hjs
  · intro h j s
    rw [integral_monicPhiAnsatz_mul_halfPow_eq_mulVec_add_momentRhs t₀ μ n c j s, Pi.add_apply, h,
      Pi.neg_apply, neg_add_cancel]

private lemma existsUnique_mulVec_eq_iff_det_ne_zero {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℂ) (b : m → ℂ) :
    (∃! c : m → ℂ, M *ᵥ c = b) ↔ M.det ≠ 0 := by
  constructor
  · rintro ⟨c, hc, huniq⟩ hdet
    obtain ⟨v, hv0, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    have hsum : M *ᵥ (c + v) = b := by rw [Matrix.mulVec_add, hc, hMv, add_zero]
    exact hv0 (add_eq_left.1 (huniq (c + v) hsum))
  · intro hdet
    have hunit : IsUnit M.det := Ne.isUnit hdet
    refine ⟨M⁻¹ *ᵥ b, ?_, fun c hc ↦ ?_⟩
    · dsimp only
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit, Matrix.one_mulVec]
    · rw [← hc, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec]

/-- Moment-matrix criterion for `φ`-normality, valid for every multi-index `n : Fin r → ℕ`
(including `n = 0`, where `det M_0 = 1 ≠ 0`). -/
theorem isPhiNormal_iff_det_momentMatrix_ne_zero (t₀ : ℝ) {r : ℕ}
    (μ : Fin r → Measure Circle) [∀ j, IsFiniteMeasure (μ j)] (n : Fin r → ℕ) :
    IsPhiNormal t₀ μ n ↔ (momentMatrix t₀ μ n).det ≠ 0 := by
  rw [← existsUnique_mulVec_eq_iff_det_ne_zero (momentMatrix t₀ μ n) (-momentRhs t₀ μ n)]
  constructor
  · rintro ⟨φ, ⟨⟨c, rfl⟩, horth⟩, huniq⟩
    refine ⟨c, (isMonicPhi_monicPhiAnsatz_iff_mulVec_eq t₀ μ n c).1 ⟨⟨c, rfl⟩, horth⟩,
      fun c' hc' ↦ monicPhiAnsatz_injective t₀ (multiIndexNorm n) ?_⟩
    exact huniq _ ((isMonicPhi_monicPhiAnsatz_iff_mulVec_eq t₀ μ n c').2 hc')
  · rintro ⟨c, hc, huniq⟩
    refine ⟨monicPhiAnsatz t₀ (multiIndexNorm n) c,
      (isMonicPhi_monicPhiAnsatz_iff_mulVec_eq t₀ μ n c).2 hc, fun φ hφ ↦ ?_⟩
    obtain ⟨c', rfl⟩ := hφ.1
    rw [huniq c' ((isMonicPhi_monicPhiAnsatz_iff_mulVec_eq t₀ μ n c').1 hφ)]

/-- If `n` is `φ`-normal, then `det (momentMatrix t₀ μ n) ≠ 0`. -/
theorem det_momentMatrix_ne_zero_of_isPhiNormal (t₀ : ℝ) {r : ℕ}
    (μ : Fin r → Measure Circle) [∀ j, IsFiniteMeasure (μ j)] {n : Fin r → ℕ}
    (hn : IsPhiNormal t₀ μ n) :
    (momentMatrix t₀ μ n).det ≠ 0 :=
  (isPhiNormal_iff_det_momentMatrix_ne_zero t₀ μ n).1 hn

/-- If `det (momentMatrix t₀ μ n) ≠ 0`, any coefficient vector `c` whose `halfSpanEval` function
satisfies all Type II orthogonality conditions must vanish. -/
theorem coeff_eq_zero_of_orthog_halfSpanEval_of_det_ne_zero (t₀ : ℝ) {r : ℕ}
    (μ : Fin r → Measure Circle) [∀ j, IsFiniteMeasure (μ j)] {n : Fin r → ℕ}
    (hdet : (momentMatrix t₀ μ n).det ≠ 0) {c : Fin (multiIndexNorm n) → ℂ}
    (horth : ∀ (j : Fin r) (s : Fin (n j)),
      ∫ z : Circle,
        halfSpanEval t₀ (-(multiIndexNorm n : ℤ)) c (z : ℂ) *
          halfPow t₀ (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ)) ∂(μ j) = 0) :
    c = 0 :=
  Matrix.eq_zero_of_mulVec_eq_zero hdet
    ((orthog_halfSpanEval_iff_mulVec_eq_zero t₀ μ n c).1 horth)

/-- If `n` is `φ`-normal, any coefficient vector `c` whose `halfSpanEval` function satisfies all
Type II orthogonality conditions must vanish. -/
theorem coeff_eq_zero_of_orthog_halfSpanEval_of_isPhiNormal (t₀ : ℝ) {r : ℕ}
    (μ : Fin r → Measure Circle) [∀ j, IsFiniteMeasure (μ j)] {n : Fin r → ℕ}
    (hnorm : IsPhiNormal t₀ μ n) {c : Fin (multiIndexNorm n) → ℂ}
    (horth : ∀ (j : Fin r) (s : Fin (n j)),
      ∫ z : Circle,
        halfSpanEval t₀ (-(multiIndexNorm n : ℤ)) c (z : ℂ) *
          halfPow t₀ (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ)) ∂(μ j) = 0) :
    c = 0 :=
  coeff_eq_zero_of_orthog_halfSpanEval_of_det_ne_zero t₀ μ
    (det_momentMatrix_ne_zero_of_isPhiNormal t₀ μ hnorm) horth

/-- If `n` is `φ`-normal, there is no nonzero `halfSpanEval t₀ (-|n|) c` satisfying all Type II
orthogonality conditions. -/
theorem eq_zero_of_orthog_halfSpanEval_of_isPhiNormal (t₀ : ℝ) {r : ℕ}
    (μ : Fin r → Measure Circle) [∀ j, IsFiniteMeasure (μ j)] {n : Fin r → ℕ}
    (hnorm : IsPhiNormal t₀ μ n) {c : Fin (multiIndexNorm n) → ℂ}
    (horth : ∀ (j : Fin r) (s : Fin (n j)),
      ∫ z : Circle,
        halfSpanEval t₀ (-(multiIndexNorm n : ℤ)) c (z : ℂ) *
          halfPow t₀ (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ)) ∂(μ j) = 0) :
    halfSpanEval t₀ (-(multiIndexNorm n : ℤ)) c = 0 := by
  rw [coeff_eq_zero_of_orthog_halfSpanEval_of_isPhiNormal t₀ μ hnorm horth]
  funext z
  exact halfSpanEval_zero_coeff t₀ (-(multiIndexNorm n : ℤ)) z

/-- Failure of `φ`-normality is equivalent to the existence of a nonzero `c` whose `halfSpanEval`
satisfies all homogeneous Type II orthogonality conditions. -/
theorem not_isPhiNormal_iff_exists_ne_zero_orthog_halfSpanEval (t₀ : ℝ) {r : ℕ}
    (μ : Fin r → Measure Circle) [∀ j, IsFiniteMeasure (μ j)] (n : Fin r → ℕ) :
    ¬ IsPhiNormal t₀ μ n ↔
      ∃ c : Fin (multiIndexNorm n) → ℂ, c ≠ 0 ∧
        ∀ (j : Fin r) (s : Fin (n j)),
          ∫ z : Circle,
            halfSpanEval t₀ (-(multiIndexNorm n : ℤ)) c (z : ℂ) *
              halfPow t₀ (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ)) ∂(μ j) = 0 := by
  rw [isPhiNormal_iff_det_momentMatrix_ne_zero, not_not, ← Matrix.exists_mulVec_eq_zero_iff]
  simp_rw [← orthog_halfSpanEval_iff_mulVec_eq_zero]

/-! ### Subsection 2: Heine Determinantal Representation for `φ_n` -/

/-- The `(|n| + 1) × (|n| + 1)` matrix appearing in the Heine determinantal formula for `φ_n`,
formed by stacking the extended moment blocks `\tilde{T}^{(j)}_{n_j, |n|}` above the half-power
row `(z^{-|n|/2}, …, z^{|n|/2})`. -/
def heineMatrixPhi (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ) (z : ℂ) :
    Matrix (Fin (multiIndexNorm n + 1)) (Fin (multiIndexNorm n + 1)) ℂ :=
  Matrix.of <|
    Fin.lastCases
      (fun col : Fin (multiIndexNorm n + 1) ↦
        halfPow t₀ z (-(multiIndexNorm n : ℤ) + 2 * (col : ℤ)))
      (fun (row : Fin (multiIndexNorm n)) (col : Fin (multiIndexNorm n + 1)) ↦
        let p := (blockIndexEquiv n).symm row
        extMomentBlock t₀ μ n p.1 p.2 col)

theorem heineMatrixPhi_def (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ) (z : ℂ) :
    heineMatrixPhi t₀ μ n z =
      Matrix.of
        (Fin.lastCases
          (fun col : Fin (multiIndexNorm n + 1) ↦
            halfPow t₀ z (-(multiIndexNorm n : ℤ) + 2 * (col : ℤ)))
          (fun (row : Fin (multiIndexNorm n)) (col : Fin (multiIndexNorm n + 1)) ↦
            let p := (blockIndexEquiv n).symm row
            extMomentBlock t₀ μ n p.1 p.2 col)) := rfl

@[simp, grind =]
theorem heineMatrixPhi_castSucc (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ)
    (z : ℂ) (row : Fin (multiIndexNorm n)) (col : Fin (multiIndexNorm n + 1)) :
    heineMatrixPhi t₀ μ n z (Fin.castSucc row) col =
      extMomentBlock t₀ μ n ((blockIndexEquiv n).symm row).1
        ((blockIndexEquiv n).symm row).2 col := by
  rw [heineMatrixPhi_def, Matrix.of_apply, Fin.lastCases_castSucc]

@[simp, grind =]
theorem heineMatrixPhi_last (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ)
    (z : ℂ) (col : Fin (multiIndexNorm n + 1)) :
    heineMatrixPhi t₀ μ n z (Fin.last (multiIndexNorm n)) col =
      halfPow t₀ z (-(multiIndexNorm n : ℤ) + 2 * (col : ℤ)) := by
  rw [heineMatrixPhi_def, Matrix.of_apply, Fin.lastCases_last]

/-- Deleting the last row and column of `heineMatrixPhi` recovers `momentMatrix`. -/
theorem heineMatrixPhi_submatrix_last_last (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    (n : Fin r → ℕ) (z : ℂ) :
    (heineMatrixPhi t₀ μ n z).submatrix
        (Fin.last (multiIndexNorm n)).succAbove (Fin.last (multiIndexNorm n)).succAbove =
      momentMatrix t₀ μ n := by
  ext row col
  simp

/-- Heine determinantal representation `φ_n(z) = (det M_n)⁻¹ det(heineMatrixPhi t₀ μ n z)` for the
monic Type II Laurent multiple orthogonal function. -/
def heinePhi (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ) (z : ℂ) : ℂ :=
  ((momentMatrix t₀ μ n).det)⁻¹ * (heineMatrixPhi t₀ μ n z).det

theorem heinePhi_def (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ) (z : ℂ) :
    heinePhi t₀ μ n z = ((momentMatrix t₀ μ n).det)⁻¹ * (heineMatrixPhi t₀ μ n z).det := rfl

@[simp, grind =]
theorem heinePhi_zero (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (z : ℂ) :
    heinePhi t₀ μ 0 z = 1 := by
  have h0 : multiIndexNorm (0 : Fin r → ℕ) = 0 := multiIndexNorm_zero
  have hM0 : (momentMatrix t₀ μ 0).det = 1 := by
    have : IsEmpty (Fin (multiIndexNorm (0 : Fin r → ℕ))) := by
      rw [h0]; exact Fin.isEmpty
    exact Matrix.det_isEmpty
  rw [heinePhi_def, hM0, inv_one, one_mul]
  let e : Fin (multiIndexNorm (0 : Fin r → ℕ) + 1) ≃ Fin 1 :=
    (Fin.castOrderIso (by simp [h0])).toEquiv
  rw [← Matrix.det_reindex_self e (heineMatrixPhi t₀ μ 0 z), Matrix.det_fin_one]
  have he0 : e.symm 0 = Fin.last (multiIndexNorm (0 : Fin r → ℕ)) := Fin.ext (by simp [e, h0])
  simp [he0, h0]

private def heineMinor (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ)
    (col : Fin (multiIndexNorm n + 1)) : ℂ :=
  ((heineMatrixPhi t₀ μ n 0).submatrix
    (Fin.last (multiIndexNorm n)).succAbove col.succAbove).det

private lemma heineMatrixPhi_submatrix_succAbove_eq (t₀ : ℝ) {r : ℕ}
    (μ : Fin r → Measure Circle) (n : Fin r → ℕ) (z : ℂ) (col : Fin (multiIndexNorm n + 1)) :
    (heineMatrixPhi t₀ μ n z).submatrix (Fin.last (multiIndexNorm n)).succAbove col.succAbove =
      (heineMatrixPhi t₀ μ n 0).submatrix
        (Fin.last (multiIndexNorm n)).succAbove col.succAbove := by
  ext row j
  simp

private lemma heineMatrixPhi_det_expand (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    (n : Fin r → ℕ) (z : ℂ) :
    (heineMatrixPhi t₀ μ n z).det =
      ∑ col : Fin (multiIndexNorm n + 1),
        (-1 : ℂ) ^ (multiIndexNorm n + (col : ℕ)) *
          halfPow t₀ z (-(multiIndexNorm n : ℤ) + 2 * (col : ℤ)) *
          heineMinor t₀ μ n col := by
  rw [Matrix.det_succ_row (heineMatrixPhi t₀ μ n z) (Fin.last (multiIndexNorm n))]
  refine Finset.sum_congr rfl fun col _ ↦ ?_
  rw [Fin.val_last, heineMatrixPhi_last, heineMinor, heineMatrixPhi_submatrix_succAbove_eq]

/-- When `(momentMatrix t₀ μ n).det ≠ 0`, `heinePhi t₀ μ n` belongs to the monic Type II span
`monicPhiAnsatz t₀ |n| c`. -/
theorem heinePhi_eq_monicPhiAnsatz (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ)
    (hdet : (momentMatrix t₀ μ n).det ≠ 0) :
    ∃ c : Fin (multiIndexNorm n) → ℂ, heinePhi t₀ μ n = monicPhiAnsatz t₀ (multiIndexNorm n) c := by
  let c : Fin (multiIndexNorm n) → ℂ := fun l ↦
    ((momentMatrix t₀ μ n).det)⁻¹ *
      ((-1 : ℂ) ^ (multiIndexNorm n + (l : ℕ)) * heineMinor t₀ μ n (Fin.castSucc l))
  refine ⟨c, funext fun z ↦ ?_⟩
  rw [heinePhi_def, heineMatrixPhi_det_expand, Fin.sum_univ_castSucc, mul_add, add_comm]
  have hlast :
      ((momentMatrix t₀ μ n).det)⁻¹ *
        ((-1 : ℂ) ^ (multiIndexNorm n + (Fin.last (multiIndexNorm n) : ℕ)) *
          halfPow t₀ z
            (-(multiIndexNorm n : ℤ) + 2 * ((Fin.last (multiIndexNorm n) : Fin _) : ℤ)) *
          heineMinor t₀ μ n (Fin.last (multiIndexNorm n))) =
        halfPow t₀ z (multiIndexNorm n : ℤ) := by
    have hpow : (-1 : ℂ) ^ (multiIndexNorm n + multiIndexNorm n) = 1 := by
      rw [← two_mul, pow_mul, neg_one_sq, one_pow]
    have hexp : -(multiIndexNorm n : ℤ) + 2 * (multiIndexNorm n : ℤ) = (multiIndexNorm n : ℤ) :=
      by ring
    have hmin : heineMinor t₀ μ n (Fin.last (multiIndexNorm n)) = (momentMatrix t₀ μ n).det := by
      rw [heineMinor, heineMatrixPhi_submatrix_last_last]
    rw [Fin.val_last, hpow, one_mul, hexp, hmin, mul_comm (halfPow t₀ z (multiIndexNorm n : ℤ)),
      ← mul_assoc, inv_mul_cancel₀ hdet, one_mul]
  rw [hlast, monicPhiAnsatz_def, halfSpanEval_def, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  dsimp only [c]
  rw [Fin.val_castSucc]
  ring

/-- When `(momentMatrix t₀ μ n).det ≠ 0`, `heinePhi t₀ μ n` satisfies `IsMonicPhi t₀ μ n`. -/
theorem heinePhi_isMonicPhi (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    [∀ j, IsFiniteMeasure (μ j)] (n : Fin r → ℕ) (hdet : (momentMatrix t₀ μ n).det ≠ 0) :
    IsMonicPhi t₀ μ n (heinePhi t₀ μ n) := by
  refine ⟨heinePhi_eq_monicPhiAnsatz t₀ μ n hdet, fun j s ↦ ?_⟩
  let M : Matrix (Fin (multiIndexNorm n + 1)) (Fin (multiIndexNorm n + 1)) ℂ :=
    (heineMatrixPhi t₀ μ n 0).updateRow (Fin.last (multiIndexNorm n)) (extMomentBlock t₀ μ n j s)
  have hsub : ∀ col : Fin (multiIndexNorm n + 1),
      (M.submatrix (Fin.last (multiIndexNorm n)).succAbove col.succAbove).det =
        heineMinor t₀ μ n col := by
    intro col
    rw [heineMinor]
    congr 1
    ext row j'
    simp [M]
  have hrow_eq : M (Fin.castSucc (blockIndexEquiv n ⟨j, s⟩)) =
      M (Fin.last (multiIndexNorm n)) := by
    ext col
    simp only [M, Matrix.updateRow_ne (Fin.castSucc_ne_last _), Matrix.updateRow_self,
      heineMatrixPhi_castSucc]
    have hp : (blockIndexEquiv n).symm (blockIndexEquiv n ⟨j, s⟩) = ⟨j, s⟩ :=
      Equiv.symm_apply_apply _ _
    rw [hp]
  have hMdet : M.det = 0 := Matrix.det_zero_of_row_eq (Fin.castSucc_ne_last _) hrow_eq
  have hdet_sum :
      ∑ col : Fin (multiIndexNorm n + 1),
        (-1 : ℂ) ^ (multiIndexNorm n + (col : ℕ)) *
          extMomentBlock t₀ μ n j s col * heineMinor t₀ μ n col = 0 := by
    calc
      ∑ col : Fin (multiIndexNorm n + 1),
          (-1 : ℂ) ^ (multiIndexNorm n + (col : ℕ)) *
            extMomentBlock t₀ μ n j s col * heineMinor t₀ μ n col
          = ∑ col : Fin (multiIndexNorm n + 1),
              (-1 : ℂ) ^ ((Fin.last (multiIndexNorm n) : ℕ) + (col : ℕ)) *
                M (Fin.last (multiIndexNorm n)) col *
                (M.submatrix (Fin.last (multiIndexNorm n)).succAbove col.succAbove).det := by
            refine Finset.sum_congr rfl fun col _ ↦ ?_
            rw [Fin.val_last, hsub col]
            simp [M]
      _ = M.det := (Matrix.det_succ_row M (Fin.last (multiIndexNorm n))).symm
      _ = 0 := hMdet
  have hrew : ∀ (col : Fin (multiIndexNorm n + 1)),
      (fun z : Circle ↦
        ((momentMatrix t₀ μ n).det)⁻¹ *
          ((-1 : ℂ) ^ (multiIndexNorm n + (col : ℕ)) *
            halfPow t₀ (z : ℂ) (-(multiIndexNorm n : ℤ) + 2 * (col : ℤ)) *
            heineMinor t₀ μ n col) *
          halfPow t₀ (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ))) =
        fun z : Circle ↦
          (((momentMatrix t₀ μ n).det)⁻¹ * (-1 : ℂ) ^ (multiIndexNorm n + (col : ℕ)) *
            heineMinor t₀ μ n col) *
            (halfPow t₀ (z : ℂ) (-(multiIndexNorm n : ℤ) + 2 * (col : ℤ)) *
              halfPow t₀ (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ))) :=
    fun col ↦ funext fun z ↦ by ring
  have hint : ∀ col ∈ (Finset.univ : Finset (Fin (multiIndexNorm n + 1))),
      Integrable (fun z : Circle ↦
        ((momentMatrix t₀ μ n).det)⁻¹ *
          ((-1 : ℂ) ^ (multiIndexNorm n + (col : ℕ)) *
            halfPow t₀ (z : ℂ) (-(multiIndexNorm n : ℤ) + 2 * (col : ℤ)) *
            heineMinor t₀ μ n col) *
          halfPow t₀ (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ))) (μ j) := fun col _ ↦ by
    rw [hrew col]
    exact (integrable_halfPow_mul_halfPow_circle t₀ (μ j) _ _).const_mul _
  simp_rw [heinePhi_def, heineMatrixPhi_det_expand, Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum _ hint]
  have hterm : ∀ col : Fin (multiIndexNorm n + 1),
      (∫ z : Circle,
        ((momentMatrix t₀ μ n).det)⁻¹ *
          ((-1 : ℂ) ^ (multiIndexNorm n + (col : ℕ)) *
            halfPow t₀ (z : ℂ) (-(multiIndexNorm n : ℤ) + 2 * (col : ℤ)) *
            heineMinor t₀ μ n col) *
          halfPow t₀ (z : ℂ) ((n j : ℤ) - 2 * (s : ℤ)) ∂(μ j)) =
        ((momentMatrix t₀ μ n).det)⁻¹ *
          ((-1 : ℂ) ^ (multiIndexNorm n + (col : ℕ)) * extMomentBlock t₀ μ n j s col *
            heineMinor t₀ μ n col) := fun col ↦ by
    rw [hrew col, integral_const_mul, ← extMomentBlock_apply]; ring
  simp_rw [hterm, ← Finset.mul_sum, hdet_sum, mul_zero]

/-- Uniqueness of the Type II function: whenever `det M_n ≠ 0`, any `φ` satisfying
`IsMonicPhi t₀ μ n φ` coincides with `heinePhi t₀ μ n`. -/
theorem eq_heinePhi_of_isMonicPhi (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    [∀ j, IsFiniteMeasure (μ j)] {n : Fin r → ℕ} (hdet : (momentMatrix t₀ μ n).det ≠ 0)
    {φ : ℂ → ℂ} (hφ : IsMonicPhi t₀ μ n φ) :
    φ = heinePhi t₀ μ n := by
  obtain ⟨_, _, huniq⟩ := (isPhiNormal_iff_det_momentMatrix_ne_zero t₀ μ n).2 hdet
  exact (huniq φ hφ).trans (huniq (heinePhi t₀ μ n) (heinePhi_isMonicPhi t₀ μ n hdet)).symm

/-- If `n` is `φ`-normal, then `heinePhi t₀ μ n` satisfies `IsMonicPhi t₀ μ n`. -/
theorem isPhiNormal_heinePhi (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    [∀ j, IsFiniteMeasure (μ j)] {n : Fin r → ℕ} (hnorm : IsPhiNormal t₀ μ n) :
    IsMonicPhi t₀ μ n (heinePhi t₀ μ n) :=
  heinePhi_isMonicPhi t₀ μ n (det_momentMatrix_ne_zero_of_isPhiNormal t₀ μ hnorm)

/-! ### Subsection 3: Reversed Type II `φ_n^\sharp` Normality and Heine Formula -/

/-- A multi-index `n` is `φ`-normal if and only if there exists a unique reversed monic Type II
function `φ_n^\sharp` satisfying `IsMonicPhiSharp t₀ μ n`. -/
theorem isPhiNormal_iff_existsUnique_isMonicPhiSharp (t₀ : ℝ) {r : ℕ}
    (μ : Fin r → Measure Circle) (n : Fin r → ℕ) :
    IsPhiNormal t₀ μ n ↔ ∃! ψ : ℂ → ℂ, IsMonicPhiSharp t₀ μ n ψ := by
  constructor
  · rintro ⟨φ, hφ, huniq⟩
    refine ⟨sharp φ, (isMonicPhiSharp_sharp_iff t₀ μ n φ).2 hφ, fun ψ hψ ↦ ?_⟩
    rw [← sharp_sharp ψ] at hψ
    have h := huniq (sharp ψ) ((isMonicPhiSharp_sharp_iff t₀ μ n (sharp ψ)).1 hψ)
    rw [← h, sharp_sharp]
  · rintro ⟨ψ, hψ, huniq⟩
    refine ⟨sharp ψ, ?_, fun φ hφ ↦ ?_⟩
    · rw [← sharp_sharp ψ] at hψ
      exact (isMonicPhiSharp_sharp_iff t₀ μ n (sharp ψ)).1 hψ
    · have h := huniq (sharp φ) ((isMonicPhiSharp_sharp_iff t₀ μ n φ).2 hφ)
      rw [← sharp_sharp φ, h]

/-- The `(|n| + 1) × (|n| + 1)` matrix appearing in the Heine determinantal formula for
`φ_n^\sharp`, formed by stacking the conjugated extended moment blocks
`\overline{\tilde{T}^{(j)}_{n_j, |n|}}` above `(z^{|n|/2}, …, z^{-|n|/2})`. -/
def heineMatrixPhiSharp (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ) (z : ℂ) :
    Matrix (Fin (multiIndexNorm n + 1)) (Fin (multiIndexNorm n + 1)) ℂ :=
  Matrix.of <|
    Fin.lastCases
      (fun col : Fin (multiIndexNorm n + 1) ↦
        halfPow t₀ z ((multiIndexNorm n : ℤ) - 2 * (col : ℤ)))
      (fun (row : Fin (multiIndexNorm n)) (col : Fin (multiIndexNorm n + 1)) ↦
        let p := (blockIndexEquiv n).symm row
        starRingEnd ℂ (extMomentBlock t₀ μ n p.1 p.2 col))

theorem heineMatrixPhiSharp_def (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ)
    (z : ℂ) :
    heineMatrixPhiSharp t₀ μ n z =
      Matrix.of
        (Fin.lastCases
          (fun col : Fin (multiIndexNorm n + 1) ↦
            halfPow t₀ z ((multiIndexNorm n : ℤ) - 2 * (col : ℤ)))
          (fun (row : Fin (multiIndexNorm n)) (col : Fin (multiIndexNorm n + 1)) ↦
            let p := (blockIndexEquiv n).symm row
            starRingEnd ℂ (extMomentBlock t₀ μ n p.1 p.2 col))) := rfl

@[simp, grind =]
theorem heineMatrixPhiSharp_castSucc (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    (n : Fin r → ℕ) (z : ℂ) (row : Fin (multiIndexNorm n)) (col : Fin (multiIndexNorm n + 1)) :
    heineMatrixPhiSharp t₀ μ n z (Fin.castSucc row) col =
      starRingEnd ℂ
        (extMomentBlock t₀ μ n ((blockIndexEquiv n).symm row).1
          ((blockIndexEquiv n).symm row).2 col) := by
  rw [heineMatrixPhiSharp_def, Matrix.of_apply, Fin.lastCases_castSucc]

@[simp, grind =]
theorem heineMatrixPhiSharp_last (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ)
    (z : ℂ) (col : Fin (multiIndexNorm n + 1)) :
    heineMatrixPhiSharp t₀ μ n z (Fin.last (multiIndexNorm n)) col =
      halfPow t₀ z ((multiIndexNorm n : ℤ) - 2 * (col : ℤ)) := by
  rw [heineMatrixPhiSharp_def, Matrix.of_apply, Fin.lastCases_last]

/-- Entrywise conjugation of `heineMatrixPhi t₀ μ n (conj z)⁻¹` equals
`heineMatrixPhiSharp t₀ μ n z`. -/
theorem heineMatrixPhiSharp_eq_map_conj (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    (n : Fin r → ℕ) (z : ℂ) :
    heineMatrixPhiSharp t₀ μ n z =
      (heineMatrixPhi t₀ μ n (starRingEnd ℂ z)⁻¹).map (starRingEnd ℂ) := by
  ext row col
  refine Fin.lastCases ?_ (fun r0 ↦ ?_) row
  · simp only [Matrix.map_apply, heineMatrixPhiSharp_last, heineMatrixPhi_last]
    have hs :
        starRingEnd ℂ (halfPow t₀ (starRingEnd ℂ z)⁻¹ (-(multiIndexNorm n : ℤ) + 2 * (col : ℤ))) =
          sharp (fun w ↦ halfPow t₀ w (-(multiIndexNorm n : ℤ) + 2 * (col : ℤ))) z := rfl
    rw [hs, sharp_halfPow]
    congr 1
    ring
  · simp

/-- Heine determinantal representation for the reversed Type II function `φ_n^\sharp`. -/
def heinePhiSharp (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ) (z : ℂ) : ℂ :=
  (((momentMatrix t₀ μ n).map (starRingEnd ℂ)).det)⁻¹ * (heineMatrixPhiSharp t₀ μ n z).det

theorem heinePhiSharp_def (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ) (z : ℂ) :
    heinePhiSharp t₀ μ n z =
      (((momentMatrix t₀ μ n).map (starRingEnd ℂ)).det)⁻¹ *
        (heineMatrixPhiSharp t₀ μ n z).det := rfl

/-- The Heine representation `heinePhiSharp` equals `sharp (heinePhi t₀ μ n)` identically. -/
theorem heinePhiSharp_eq_sharp_heinePhi (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    (n : Fin r → ℕ) :
    heinePhiSharp t₀ μ n = sharp (heinePhi t₀ μ n) := by
  funext z
  rw [heinePhiSharp_def, heineMatrixPhiSharp_eq_map_conj, sharp_apply, heinePhi_def, map_mul,
    map_inv₀]
  have h1 : ((momentMatrix t₀ μ n).map (starRingEnd ℂ)).det =
      starRingEnd ℂ (momentMatrix t₀ μ n).det :=
    (RingHom.map_det (starRingEnd ℂ) (momentMatrix t₀ μ n)).symm
  have h2 :
      ((heineMatrixPhi t₀ μ n (starRingEnd ℂ z)⁻¹).map (starRingEnd ℂ)).det =
        starRingEnd ℂ (heineMatrixPhi t₀ μ n (starRingEnd ℂ z)⁻¹).det :=
    (RingHom.map_det (starRingEnd ℂ) (heineMatrixPhi t₀ μ n (starRingEnd ℂ z)⁻¹)).symm
  rw [h1, h2]

@[simp, grind =]
theorem heinePhiSharp_zero (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (z : ℂ) :
    heinePhiSharp t₀ μ 0 z = 1 := by
  rw [heinePhiSharp_eq_sharp_heinePhi, sharp_apply, heinePhi_zero, map_one]

/-- When `(momentMatrix t₀ μ n).det ≠ 0`, `heinePhiSharp t₀ μ n` satisfies
`IsMonicPhiSharp t₀ μ n`. -/
theorem heinePhiSharp_isMonicPhiSharp (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    [∀ j, IsFiniteMeasure (μ j)] (n : Fin r → ℕ) (hdet : (momentMatrix t₀ μ n).det ≠ 0) :
    IsMonicPhiSharp t₀ μ n (heinePhiSharp t₀ μ n) := by
  rw [heinePhiSharp_eq_sharp_heinePhi, isMonicPhiSharp_sharp_iff]
  exact heinePhi_isMonicPhi t₀ μ n hdet

/-- Uniqueness of the reversed Type II function: whenever `det M_n ≠ 0`, any `ψ` satisfying
`IsMonicPhiSharp t₀ μ n ψ` coincides with `heinePhiSharp t₀ μ n`. -/
theorem eq_heinePhiSharp_of_isMonicPhiSharp (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    [∀ j, IsFiniteMeasure (μ j)] {n : Fin r → ℕ} (hdet : (momentMatrix t₀ μ n).det ≠ 0)
    {ψ : ℂ → ℂ} (hψ : IsMonicPhiSharp t₀ μ n ψ) :
    ψ = heinePhiSharp t₀ μ n := by
  rw [← sharp_sharp ψ] at hψ
  have hphi := eq_heinePhi_of_isMonicPhi t₀ μ hdet ((isMonicPhiSharp_sharp_iff t₀ μ n _).1 hψ)
  rw [heinePhiSharp_eq_sharp_heinePhi, ← hphi, sharp_sharp]

/-! ### Subsection 4: Type I `ξ_n` and `ξ_n^\sharp` Characterization -/

/-- Type I vector `ξ` built from a global coefficient vector `d : Fin |n| → ℂ`, reversing each
block's coefficient order so that the Type I equations match `(momentMatrix t₀ μ n)ᵀ *ᵥ d`. -/
def typeIVectorOfCoeff (t₀ : ℝ) {r : ℕ} (n : Fin r → ℕ) (d : Fin (multiIndexNorm n) → ℂ)
    (j : Fin r) : ℂ → ℂ :=
  halfSpanEval t₀ (-(n j : ℤ)) (fun s : Fin (n j) ↦ d (blockIndexEquiv n ⟨j, Fin.rev s⟩))

theorem typeIVectorOfCoeff_def (t₀ : ℝ) {r : ℕ} (n : Fin r → ℕ) (d : Fin (multiIndexNorm n) → ℂ)
    (j : Fin r) :
    typeIVectorOfCoeff t₀ n d j =
      halfSpanEval t₀ (-(n j : ℤ)) (fun s : Fin (n j) ↦ d (blockIndexEquiv n ⟨j, Fin.rev s⟩)) :=
  rfl

/-- `typeIVectorOfCoeff t₀ n` is injective on `Fin |n| → ℂ`. -/
theorem typeIVectorOfCoeff_injective (t₀ : ℝ) {r : ℕ} (n : Fin r → ℕ) :
    Function.Injective (typeIVectorOfCoeff t₀ n) := by
  intro d₁ d₂ h
  ext row
  obtain ⟨⟨j, s⟩, rfl⟩ := (blockIndexEquiv n).surjective row
  have hj := halfSpanEval_injective t₀ (-(n j : ℤ)) (n j) (congrFun h j)
  simpa using congrFun hj (Fin.rev s)

private def coeffOfBlock {r : ℕ} {n : Fin r → ℕ} (c : ∀ j : Fin r, Fin (n j) → ℂ)
    (row : Fin (multiIndexNorm n)) : ℂ :=
  let p := (blockIndexEquiv n).symm row
  c p.1 (Fin.rev p.2)

private lemma coeffOfBlock_blockIndexEquiv {r : ℕ} {n : Fin r → ℕ}
    (c : ∀ j : Fin r, Fin (n j) → ℂ) (j : Fin r) (s : Fin (n j)) :
    coeffOfBlock c (blockIndexEquiv n ⟨j, s⟩) = c j (Fin.rev s) := by
  have hp : (blockIndexEquiv n).symm (blockIndexEquiv n ⟨j, s⟩) = ⟨j, s⟩ :=
    Equiv.symm_apply_apply _ _
  simp only [coeffOfBlock]
  rw [hp]

/-- A vector `ξ : Fin r → ℂ → ℂ` lies componentwise in `\mathrm{span}\{z^{-n_j/2}, …,
z^{n_j/2 - 1}\}` if and only if `ξ = typeIVectorOfCoeff t₀ n d` for some `d`. -/
theorem exists_typeIVectorOfCoeff_iff (t₀ : ℝ) {r : ℕ} (n : Fin r → ℕ) (ξ : Fin r → ℂ → ℂ) :
    (∀ j : Fin r, ∃ c : Fin (n j) → ℂ, ξ j = halfSpanEval t₀ (-(n j : ℤ)) c) ↔
      ∃ d : Fin (multiIndexNorm n) → ℂ, ξ = typeIVectorOfCoeff t₀ n d := by
  constructor
  · intro h
    choose c hc using h
    refine ⟨coeffOfBlock c, funext fun j ↦ ?_⟩
    rw [hc j, typeIVectorOfCoeff_def]
    congr 1
    funext s
    rw [coeffOfBlock_blockIndexEquiv, Fin.rev_rev]
  · rintro ⟨d, rfl⟩ j
    exact ⟨_, rfl⟩

private lemma fin_rev_typeI_exp {r : ℕ} (n : Fin r → ℕ) (j : Fin r) (s' : Fin (n j))
    (l' : Fin (multiIndexNorm n)) :
    (-(n j : ℤ) + 2 * ((Fin.rev s' : Fin (n j)) : ℤ)) +
        ((multiIndexNorm n : ℤ) - 2 * ((Fin.rev l' : Fin (multiIndexNorm n)) : ℤ)) =
      (-(multiIndexNorm n : ℤ) + 2 * (l' : ℤ)) + ((n j : ℤ) - 2 * (s' : ℤ)) := by
  have hs : ((Fin.rev s' : Fin (n j)) : ℕ) = n j - ((s' : ℕ) + 1) := Fin.val_rev s'
  have hl : ((Fin.rev l' : Fin (multiIndexNorm n)) : ℕ) =
      multiIndexNorm n - ((l' : ℕ) + 1) := Fin.val_rev l'
  change (-(n j : ℤ) + 2 * (((Fin.rev s' : Fin (n j)) : ℕ) : ℤ)) +
      ((multiIndexNorm n : ℤ) - 2 * (((Fin.rev l' : Fin (multiIndexNorm n)) : ℕ) : ℤ)) = _
  rw [hs, hl, Nat.cast_sub s'.isLt, Nat.cast_sub l'.isLt]
  push_cast
  ring

/-- The Type I orthogonality pairings for `typeIVectorOfCoeff t₀ n d` compute
`((momentMatrix t₀ μ n)ᵀ *ᵥ d)`. -/
theorem integral_typeIVectorOfCoeff_eq_transpose_mulVec (t₀ : ℝ) {r : ℕ}
    (μ : Fin r → Measure Circle) [∀ j, IsFiniteMeasure (μ j)] (n : Fin r → ℕ)
    (d : Fin (multiIndexNorm n) → ℂ) (l' : Fin (multiIndexNorm n)) :
    ∑ j : Fin r, ∫ z : Circle,
      typeIVectorOfCoeff t₀ n d j (z : ℂ) *
        halfPow t₀ (z : ℂ)
          ((multiIndexNorm n : ℤ) - 2 * ((Fin.rev l' : Fin (multiIndexNorm n)) : ℤ)) ∂(μ j) =
      ((momentMatrix t₀ μ n)ᵀ *ᵥ d) l' := by
  have hterm : ∀ j : Fin r,
      (∫ z : Circle,
        typeIVectorOfCoeff t₀ n d j (z : ℂ) *
          halfPow t₀ (z : ℂ)
            ((multiIndexNorm n : ℤ) - 2 * ((Fin.rev l' : Fin (multiIndexNorm n)) : ℤ)) ∂(μ j)) =
        ∑ s' : Fin (n j),
          d (blockIndexEquiv n ⟨j, s'⟩) * momentBlock t₀ μ n j s' l' := by
    intro j
    simp only [typeIVectorOfCoeff_def, halfSpanEval_def, Finset.sum_mul]
    rw [integral_finsetSum _ fun s _ ↦ by
      simpa only [mul_assoc] using
        (integrable_halfPow_mul_halfPow_circle t₀ (μ j) _ _).const_mul _]
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    simp only [Fin.revPerm_apply, Fin.rev_rev, mul_assoc]
    rw [integral_const_mul, momentBlock_apply]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [← halfPow_add_circle, ← halfPow_add_circle, fin_rev_typeI_exp]
  simp_rw [hterm]
  rw [← Fintype.sum_sigma (f := fun p : Σ j : Fin r, Fin (n j) ↦
      d (blockIndexEquiv n p) * momentBlock t₀ μ n p.1 p.2 l'),
    ← Equiv.sum_comp (blockIndexEquiv n).symm]
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun row _ ↦ ?_
  rw [Matrix.transpose_apply, momentMatrix_apply, Equiv.apply_symm_apply, mul_comm]

/-- For `n ≠ 0`, `typeIVectorOfCoeff t₀ n d` satisfies `IsTypeIVector t₀ μ n` if and only if
`d` solves `(momentMatrix t₀ μ n)ᵀ *ᵥ d = e_{|n| - 1}`. -/
theorem isTypeIVector_typeIVectorOfCoeff_iff (t₀ : ℝ) {r : ℕ}
    (μ : Fin r → Measure Circle) [∀ j, IsFiniteMeasure (μ j)] {n : Fin r → ℕ} (hn : n ≠ 0)
    (d : Fin (multiIndexNorm n) → ℂ) :
    IsTypeIVector t₀ μ n (typeIVectorOfCoeff t₀ n d) ↔
      (momentMatrix t₀ μ n)ᵀ *ᵥ d =
        Pi.single (Fin.rev ⟨0, multiIndexNorm_pos_iff.2 hn⟩) 1 := by
  have hpos : 0 < multiIndexNorm n := multiIndexNorm_pos_iff.2 hn
  rw [isTypeIVector_def, and_iff_right (fun j ↦ ⟨_, rfl⟩)]
  constructor
  · rintro ⟨horth, hnorm⟩
    ext l'
    have hl0 : (Fin.rev l' : ℕ) < multiIndexNorm n := (Fin.rev l').isLt
    by_cases hzero : (Fin.rev l' : ℕ) = 0
    · have hl'_eq : l' = Fin.rev ⟨0, hpos⟩ := by
        apply Fin.rev_injective
        rw [Fin.rev_rev]
        exact Fin.ext hzero
      rw [hl'_eq, Pi.single_eq_same]
      have h0 : (Fin.rev (Fin.rev ⟨0, hpos⟩) : ℕ) = 0 := by simp
      rw [← integral_typeIVectorOfCoeff_eq_transpose_mulVec t₀ μ n d, h0]
      simpa only [Int.ofNat_zero, mul_zero, sub_zero] using hnorm
    · have hne : l' ≠ Fin.rev ⟨0, hpos⟩ := fun heq ↦ hzero (by simp [heq])
      rw [Pi.single_eq_of_ne hne, ← integral_typeIVectorOfCoeff_eq_transpose_mulVec t₀ μ n d]
      exact horth (Fin.rev l' : ℕ) (Nat.pos_of_ne_zero hzero) hl0
  · intro hmul
    refine ⟨fun l hl1 hl2 ↦ ?_, ?_⟩
    · let lFin : Fin (multiIndexNorm n) := ⟨l, by omega⟩
      have hne : Fin.rev lFin ≠ Fin.rev ⟨0, hpos⟩ := fun heq ↦ by
        have := congrArg Fin.val (Fin.rev_injective heq)
        simp [lFin] at this
        omega
      have h := congrFun hmul (Fin.rev lFin)
      rw [Pi.single_eq_of_ne hne, ← integral_typeIVectorOfCoeff_eq_transpose_mulVec t₀ μ n d,
        Fin.rev_rev] at h
      exact h
    · have h := congrFun hmul (Fin.rev ⟨0, hpos⟩)
      rw [Pi.single_eq_same, ← integral_typeIVectorOfCoeff_eq_transpose_mulVec t₀ μ n d,
        Fin.rev_rev] at h
      simpa using h

/-- Type I existence and uniqueness equivalence (`ξ_n`): for `n ≠ 0`, `n` is `φ`-normal if and
only if there exists a unique Type I vector `ξ` satisfying `IsTypeIVector t₀ μ n ξ`. -/
theorem isPhiNormal_iff_existsUnique_isTypeIVector (t₀ : ℝ) {r : ℕ}
    (μ : Fin r → Measure Circle) [∀ j, IsFiniteMeasure (μ j)] {n : Fin r → ℕ} (hn : n ≠ 0) :
    IsPhiNormal t₀ μ n ↔ ∃! ξ : Fin r → ℂ → ℂ, IsTypeIVector t₀ μ n ξ := by
  have hpos : 0 < multiIndexNorm n := multiIndexNorm_pos_iff.2 hn
  let e0 : Fin (multiIndexNorm n) → ℂ := Pi.single (Fin.rev ⟨0, hpos⟩) 1
  rw [isPhiNormal_iff_det_momentMatrix_ne_zero t₀ μ n,
    ← Matrix.det_transpose (momentMatrix t₀ μ n),
    ← existsUnique_mulVec_eq_iff_det_ne_zero (momentMatrix t₀ μ n)ᵀ e0]
  constructor
  · rintro ⟨d, hd, huniq⟩
    refine ⟨typeIVectorOfCoeff t₀ n d,
      (isTypeIVector_typeIVectorOfCoeff_iff t₀ μ hn d).2 hd, fun ξ hξ ↦ ?_⟩
    obtain ⟨d', rfl⟩ := (exists_typeIVectorOfCoeff_iff t₀ n ξ).1 hξ.1
    rw [huniq d' ((isTypeIVector_typeIVectorOfCoeff_iff t₀ μ hn d').1 hξ)]
  · rintro ⟨ξ, hξ, huniq⟩
    obtain ⟨d, rfl⟩ := (exists_typeIVectorOfCoeff_iff t₀ n ξ).1 hξ.1
    refine ⟨d, (isTypeIVector_typeIVectorOfCoeff_iff t₀ μ hn d).1 hξ,
      fun d' hd' ↦ typeIVectorOfCoeff_injective t₀ n ?_⟩
    exact huniq _ ((isTypeIVector_typeIVectorOfCoeff_iff t₀ μ hn d').2 hd')

/-- Reversed Type I existence and uniqueness equivalence (`ξ_n^\sharp`): for `n ≠ 0`, `n` is
`φ`-normal if and only if there exists a unique `ξ^\sharp` satisfying
`IsTypeISharpVector t₀ μ n ξ^\sharp`. -/
theorem isPhiNormal_iff_existsUnique_isTypeISharpVector (t₀ : ℝ) {r : ℕ}
    (μ : Fin r → Measure Circle) [∀ j, IsFiniteMeasure (μ j)] {n : Fin r → ℕ} (hn : n ≠ 0) :
    IsPhiNormal t₀ μ n ↔ ∃! ξs : Fin r → ℂ → ℂ, IsTypeISharpVector t₀ μ n ξs := by
  rw [isPhiNormal_iff_existsUnique_isTypeIVector t₀ μ hn]
  have hrev_inv : ∀ (ξs : Fin r → ℂ → ℂ), (fun j ↦ sharp (sharp (ξs j))) = ξs := fun ξs ↦ by
    funext j; rw [sharp_sharp]
  constructor
  · rintro ⟨ξ, hξ, huniq⟩
    refine ⟨fun j ↦ sharp (ξ j), (isTypeISharpVector_sharp_iff t₀ μ n ξ).2 hξ, fun ξs hξs ↦ ?_⟩
    have hξs' : IsTypeISharpVector t₀ μ n (fun j ↦ sharp (sharp (ξs j))) := by rwa [hrev_inv]
    have h := huniq (fun j ↦ sharp (ξs j)) ((isTypeISharpVector_sharp_iff t₀ μ n _).1 hξs')
    rw [← h]; funext j; rw [sharp_sharp]
  · rintro ⟨ξs, hξs, huniq⟩
    have hξs' : IsTypeISharpVector t₀ μ n (fun j ↦ sharp (sharp (ξs j))) := by rwa [hrev_inv]
    refine ⟨fun j ↦ sharp (ξs j), (isTypeISharpVector_sharp_iff t₀ μ n _).1 hξs', fun ξ hξ ↦ ?_⟩
    have h := huniq (fun j ↦ sharp (ξ j)) ((isTypeISharpVector_sharp_iff t₀ μ n ξ).2 hξ)
    rw [← h]; funext j; rw [sharp_sharp]

/-- Homogeneous non-existence for Type I spans: if `n` is `φ`-normal, then the only vector `ξ`
with `ξ j ∈ \mathrm{span}\{z^{-n_j/2}, …, z^{n_j/2 - 1}\}` orthogonal to all test powers
`z^{-k}` (`k = -|n|/2, …, |n|/2 - 1`) is `ξ = 0`. -/
theorem eq_zero_of_homog_typeI_of_isPhiNormal (t₀ : ℝ) {r : ℕ}
    (μ : Fin r → Measure Circle) [∀ j, IsFiniteMeasure (μ j)] {n : Fin r → ℕ}
    (hnorm : IsPhiNormal t₀ μ n) {ξ : Fin r → ℂ → ℂ}
    (hspan : ∀ j : Fin r, ∃ c : Fin (n j) → ℂ, ξ j = halfSpanEval t₀ (-(n j : ℤ)) c)
    (horth : ∀ l : Fin (multiIndexNorm n),
      ∑ j : Fin r, ∫ z : Circle,
        ξ j (z : ℂ) * halfPow t₀ (z : ℂ) ((multiIndexNorm n : ℤ) - 2 * (l : ℤ)) ∂(μ j) = 0) :
    ξ = 0 := by
  obtain ⟨d, rfl⟩ := (exists_typeIVectorOfCoeff_iff t₀ n ξ).1 hspan
  have hdetT : ((momentMatrix t₀ μ n)ᵀ).det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact det_momentMatrix_ne_zero_of_isPhiNormal t₀ μ hnorm
  have hmul : (momentMatrix t₀ μ n)ᵀ *ᵥ d = 0 := by
    ext l'
    rw [Pi.zero_apply, ← integral_typeIVectorOfCoeff_eq_transpose_mulVec t₀ μ n d l']
    exact horth (Fin.rev l')
  have hd0 : d = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdetT hmul
  subst hd0
  funext j z
  change halfSpanEval t₀ (-(n j : ℤ)) (0 : Fin (n j) → ℂ) z = 0
  exact halfSpanEval_zero_coeff t₀ (-(n j : ℤ)) z

/-! ### Subsection 5: Concrete Intended-Domain Witness -/

/-- Concrete non-degenerate intended-domain witness of `φ`-normality on `Circle`: for the
two-point discrete Angelesco system `(δ_1, δ_{-1})` and `n = ![1, 1]`, the moment matrix has
nonzero determinant `2i`, `IsPhiNormal 0 μ ![1, 1]` holds, `heinePhi` and `heinePhiSharp` give
the unique Type II functions, and Type I vectors `ξ` and `ξ^\sharp` exist uniquely. -/
theorem exists_nondegenerate_isPhiNormal :
    ∃ (μ : Fin 2 → Measure Circle) (_ : ∀ j, IsProbabilityMeasure (μ j)),
      μ 0 ≠ μ 1 ∧ (momentMatrix 0 μ ![1, 1]).det ≠ 0 ∧ IsPhiNormal 0 μ ![1, 1] ∧
      IsMonicPhi 0 μ ![1, 1] (heinePhi 0 μ ![1, 1]) ∧
      IsMonicPhiSharp 0 μ ![1, 1] (heinePhiSharp 0 μ ![1, 1]) ∧
      (∃! ξ : Fin 2 → ℂ → ℂ, IsTypeIVector 0 μ ![1, 1] ξ) ∧
      (∃! ξs : Fin 2 → ℂ → ℂ, IsTypeISharpVector 0 μ ![1, 1] ξs) := by
  let z0 : Circle := Circle.exp 0
  let z1 : Circle := Circle.exp π
  let μ : Fin 2 → Measure Circle := ![Measure.dirac z0, Measure.dirac z1]
  have hprob : ∀ j, IsProbabilityMeasure (μ j) := fun j ↦ by
    fin_cases j <;> dsimp [μ] <;> infer_instance
  have hfin : ∀ j, IsFiniteMeasure (μ j) := fun j ↦ by
    fin_cases j <;> dsimp [μ] <;> infer_instance
  have hz_ne : z0 ≠ z1 := fun heq ↦ by
    have hc := congrArg (fun z : Circle ↦ (z : ℂ)) heq
    simp [z0, z1, Circle.coe_exp, Complex.exp_pi_mul_I] at hc; norm_num at hc
  have hμ_ne : μ 0 ≠ μ 1 := fun heq ↦ by
    have hval := congrArg (fun ν : Measure Circle ↦ ν {z0}) heq
    dsimp [μ] at hval
    rw [Measure.dirac_apply_of_mem (Set.mem_singleton z0),
      Measure.dirac_apply' _ (MeasurableSet.singleton _),
      Set.indicator_of_notMem (by simp [hz_ne.symm])] at hval
    exact one_ne_zero hval
  have hn_norm : multiIndexNorm (![1, 1] : Fin 2 → ℕ) = 2 := by rw [multiIndexNorm_def]; simp
  have hn_ne : (![1, 1] : Fin 2 → ℕ) ≠ 0 := fun h0 ↦ by simpa using congrFun h0 0
  have hb0 : branchSqrt 0 (z0 : ℂ) = 1 := by
    rw [branchSqrt_circleExp ⟨le_rfl, by linarith [Real.two_pi_pos]⟩]; simp
  have hb1 : branchSqrt 0 (z1 : ℂ) = Complex.I := by
    rw [branchSqrt_circleExp (⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩ :
      π ∈ Set.Ico (0 : ℝ) (0 + 2 * π))]
    have hexp : Complex.I * (π : ℂ) / 2 = (π : ℂ) / 2 * Complex.I := by ring
    rw [hexp, Complex.exp_pi_div_two_mul_I]
  have hdet : (momentMatrix 0 μ ![1, 1]).det ≠ 0 := by
    let M : Matrix (Fin 2) (Fin 2) ℂ :=
      (momentMatrix 0 μ ![1, 1]).reindex (finCongr hn_norm) (finCongr hn_norm)
    have hdetM : M.det = (momentMatrix 0 μ ![1, 1]).det :=
      Matrix.det_reindex_self (finCongr hn_norm) (momentMatrix 0 μ ![1, 1])
    have hp0 : (blockIndexEquiv ![1, 1]).symm ((finCongr hn_norm).symm 0) =
        ⟨0, ⟨0, by decide⟩⟩ :=
      (blockIndexEquiv ![1, 1]).injective (by
        rw [Equiv.apply_symm_apply]; apply Fin.ext
        dsimp [finCongr]; simp only [blockIndexEquiv_def]; decide)
    have hp1 : (blockIndexEquiv ![1, 1]).symm ((finCongr hn_norm).symm 1) =
        ⟨1, ⟨0, by decide⟩⟩ :=
      (blockIndexEquiv ![1, 1]).injective (by
        rw [Equiv.apply_symm_apply]; apply Fin.ext
        dsimp [finCongr]; simp only [blockIndexEquiv_def]; decide)
    have hM00 : M 0 0 = 1 := by
      dsimp only [M, Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [momentMatrix_apply, hp0, momentBlock_apply]; simp [μ, integral_dirac, halfPow_def, hb0]
    have hM01 : M 0 1 = 1 := by
      dsimp only [M, Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [momentMatrix_apply, hp0, momentBlock_apply]; simp [μ, integral_dirac, halfPow_def, hb0]
    have hM10 : M 1 0 = -Complex.I := by
      dsimp only [M, Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [momentMatrix_apply, hp1, momentBlock_apply]
      simp [μ, integral_dirac, halfPow_def, hb1, hn_norm]
      simp [z1, Circle.coe_exp, Complex.exp_pi_mul_I]
    have hM11 : M 1 1 = Complex.I := by
      dsimp only [M, Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [momentMatrix_apply, hp1, momentBlock_apply]
      simp [μ, integral_dirac, halfPow_def, hb1, hn_norm]
    rw [← hdetM, Matrix.det_fin_two M, hM00, hM01, hM10, hM11]
    intro h0; exact Complex.I_ne_zero ((mul_eq_zero.1 (by linear_combination h0 :
      2 * Complex.I = 0)).resolve_left two_ne_zero)
  have hnorm : IsPhiNormal 0 μ ![1, 1] :=
    (isPhiNormal_iff_det_momentMatrix_ne_zero 0 μ ![1, 1]).2 hdet
  exact ⟨μ, hprob, hμ_ne, hdet, hnorm, heinePhi_isMonicPhi 0 μ ![1, 1] hdet,
    heinePhiSharp_isMonicPhiSharp 0 μ ![1, 1] hdet,
    (isPhiNormal_iff_existsUnique_isTypeIVector 0 μ hn_ne).1 hnorm,
    (isPhiNormal_iff_existsUnique_isTypeISharpVector 0 μ hn_ne).1 hnorm⟩

end Papers.arxiv_2410_12094
