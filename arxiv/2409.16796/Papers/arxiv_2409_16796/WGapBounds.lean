module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Claire Carson, Jakub Hercík, "The
   Detection and Correction of Silent Errors in Pipelined Krylov Subspace Methods",
   arXiv:2409.16796, https://arxiv.org/abs/2409.16796. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16796.ExactArithmetic
public import Papers.arxiv_2409_16796.VectorRounding

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Floating-Point Rounding Error Analysis for the w-Gap

This module formalizes the rounding-error analysis for the `w`-gap detection criterion in
Section 4.2 (and Algorithms 4 and 5) of Carson and Hercík (`arXiv:2409.16796`), including exact
finite-precision bounds with explicit second-order coefficients and $O(\epsilon^2)$ asymptotic
forms as $\epsilon \to 0^+$ (see `WTildeGapBounds` for the preconditioned `w̃`-gap analysis in
Section 4.5).

## Main declarations

- `Papers.arxiv_2409_16796.wGap`, `Papers.arxiv_2409_16796.wGapBound`,
  `Papers.arxiv_2409_16796.wGapAlgBound`.
- `Papers.arxiv_2409_16796.wGap_identity`, `Papers.arxiv_2409_16796.wGap_le_sum_deltas`,
  `Papers.arxiv_2409_16796.norm_sPrev_le`.
- `Papers.arxiv_2409_16796.norm_flMatVec_sub_le_quarter`,
  `Papers.arxiv_2409_16796.norm_flMatVec_le_quarter`,
  `Papers.arxiv_2409_16796.delta_rTilde_flAxpySub_le`,
  `Papers.arxiv_2409_16796.smul_norm_sPrev_eps_bounds`,
  `Papers.arxiv_2409_16796.norm_flAxpySub_le_quarter`.
- `Papers.arxiv_2409_16796.wGapAlgQuadCoeff`, `Papers.arxiv_2409_16796.wGapQuadCoeff`,
  `Papers.arxiv_2409_16796.wGap_flStep_le_algBound`,
  `Papers.arxiv_2409_16796.isBigO_wGap_flStep_algBound`,
  `Papers.arxiv_2409_16796.wGap_flStep_le`,
  `Papers.arxiv_2409_16796.isBigO_wGap_flStep`.

## Source correspondence

- Carson & Hercík (`arXiv:2409.16796`), Section `\ref{sec:detection}`:
  - Section 4.2 (`\eqref{413}`–`\eqref{419}`, `\eqref{46}`, `\eqref{wboundpred}`):
    `wGap`, `wGapBound`, `wGap_identity`, `wGap_le_sum_deltas`, `norm_sPrev_le`,
    `wGap_flStep_le`, `isBigO_wGap_flStep`.
  - Algorithms `\ref{FT-Pipe-PRCG}` and `\ref{AFT-Pipe-PRCG}`:
    `wGapAlgBound`, `wGap_flStep_le_algBound`, `isBigO_wGap_flStep_algBound`.

## Formalization Notes

None.
-/

public section

open Filter Topology
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2409_16796

/-! ### Definitions of the w-gap, w̃-gap, and rounding bounds -/

section GapDefinitions

/-- Euclidean gap `‖w - wPrime‖` between recomputed and predicted `w` (or `w̃`) vectors. -/
noncomputable def wGap {n : ℕ} (w wPrime : EuclideanSpace ℝ (Fin n)) : ℝ := ‖w - wPrime‖

/-- Definitional expansion of `wGap`. -/
theorem wGap_def {n : ℕ} (w wPrime : EuclideanSpace ℝ (Fin n)) :
    wGap w wPrime = ‖w - wPrime‖ := by rfl

/-- Nonnegativity of `wGap`. -/
theorem wGap_nonneg {n : ℕ} (w wPrime : EuclideanSpace ℝ (Fin n)) : 0 ≤ wGap w wPrime :=
  norm_nonneg _

/-- The `w`-gap vanishes when the predicted and recomputed vectors agree. -/
@[simp, grind =] theorem wGap_self {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) : wGap w w = 0 := by
  rw [wGap_def, sub_self, norm_zero]

/-- Symmetry of `wGap`. -/
theorem wGap_comm {n : ℕ} (w wPrime : EuclideanSpace ℝ (Fin n)) :
    wGap w wPrime = wGap wPrime w := by rw [wGap_def, wGap_def, norm_sub_rev]

/-- Vanishing characterization for `wGap`. -/
@[simp, grind =] theorem wGap_eq_zero_iff {n : ℕ} (w wPrime : EuclideanSpace ℝ (Fin n)) :
    wGap w wPrime = 0 ↔ w = wPrime := by rw [wGap_def, norm_eq_zero, sub_eq_zero]

/-- Eliminated first-order `w`-gap bound `2 (c + 3) ε ‖A‖ (‖r_{k-1}‖ + ‖r_k‖)` (used with `‖r‖`
in the unpreconditioned case and `‖r̃‖` in the preconditioned case). -/
def wGapBound (c ε normA rPrevNorm rCurrNorm : ℝ) : ℝ :=
  2 * (c + 3) * ε * normA * (rPrevNorm + rCurrNorm)

/-- Definitional expansion of `wGapBound`. -/
theorem wGapBound_def (c ε normA rPrevNorm rCurrNorm : ℝ) :
    wGapBound c ε normA rPrevNorm rCurrNorm =
      2 * (c + 3) * ε * normA * (rPrevNorm + rCurrNorm) := by rfl

/-- `wGapBound` vanishes at `ε = 0`. -/
@[simp, grind =] theorem wGapBound_zero_eps (c normA rPrevNorm rCurrNorm : ℝ) :
    wGapBound c 0 normA rPrevNorm rCurrNorm = 0 := by simp [wGapBound_def]

/-- Nonnegativity of `wGapBound` under nonnegative parameters. -/
theorem wGapBound_nonneg {c ε normA rPrevNorm rCurrNorm : ℝ}
    (hc : 0 ≤ c) (hε : 0 ≤ ε) (hA : 0 ≤ normA) (hrP : 0 ≤ rPrevNorm) (hrC : 0 ≤ rCurrNorm) :
    0 ≤ wGapBound c ε normA rPrevNorm rCurrNorm := by rw [wGapBound_def]; positivity

/-- Uneliminated first-order `w`-gap bound
`ε ‖A‖ ((c + 3) ‖r_k‖ + (c + 4) ‖r_{k-1}‖ + (c + 2) |α_{k-1}| ‖s_{k-1}‖)` for pipelined CG
updates before eliminating `s_{k-1}`. -/
def wGapAlgBound (c ε normA rCurrNorm rPrevNorm alphaPrev sPrevNorm : ℝ) : ℝ :=
  ε * normA * ((c + 3) * rCurrNorm + (c + 4) * rPrevNorm + (c + 2) * |alphaPrev| * sPrevNorm)

/-- Definitional expansion of `wGapAlgBound`. -/
theorem wGapAlgBound_def (c ε normA rCurrNorm rPrevNorm alphaPrev sPrevNorm : ℝ) :
    wGapAlgBound c ε normA rCurrNorm rPrevNorm alphaPrev sPrevNorm =
      ε * normA *
        ((c + 3) * rCurrNorm + (c + 4) * rPrevNorm + (c + 2) * |alphaPrev| * sPrevNorm) := by rfl

/-- `wGapAlgBound` vanishes at `ε = 0`. -/
@[simp, grind =] theorem wGapAlgBound_zero_eps
    (c normA rCurrNorm rPrevNorm alphaPrev sPrevNorm : ℝ) :
    wGapAlgBound c 0 normA rCurrNorm rPrevNorm alphaPrev sPrevNorm = 0 := by simp [wGapAlgBound_def]

/-- Nonnegativity of `wGapAlgBound` under nonnegative parameters. -/
theorem wGapAlgBound_nonneg {c ε normA rCurrNorm rPrevNorm alphaPrev sPrevNorm : ℝ}
    (hc : 0 ≤ c) (hε : 0 ≤ ε) (hA : 0 ≤ normA)
    (hrC : 0 ≤ rCurrNorm) (hrP : 0 ≤ rPrevNorm) (hsP : 0 ≤ sPrevNorm) :
    0 ≤ wGapAlgBound c ε normA rCurrNorm rPrevNorm alphaPrev sPrevNorm := by
  rw [wGapAlgBound_def]; positivity

end GapDefinitions

/-! ### Exact algebraic identities and norm inequalities for the w-gap -/

section AlgebraicIdentities

private lemma norm_toEuclideanLin_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (v : EuclideanSpace ℝ n) :
    ‖A.toEuclideanLin v‖ ≤ ‖A‖ * ‖v‖ := by
  have h := A.l2_opNorm_mulVec v
  have heq : (EuclideanSpace.equiv m ℝ).symm (A.mulVec v.ofLp) = A.toEuclideanLin v := rfl
  rwa [heq] at h

/-- Exact algebraic identity for `w_k - w'_k` in finite precision: given the recurrence relations
with rounding perturbations `δrTilde, δwCurr, δwPrev, δwPrime, δuPrev`,
`wCurr - wCurrPrime = -δwPrev + δwCurr + αPrev • δuPrev + A δrTilde - δwPrime`. -/
theorem wGap_identity {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (rTildeCurr rTildePrev sTildePrev wCurr wPrev wCurrPrime uPrev
      δrTilde δwCurr δwPrev δwPrime δuPrev : EuclideanSpace ℝ (Fin n))
    (αPrev : ℝ)
    (hr : rTildeCurr = rTildePrev - αPrev • sTildePrev + δrTilde)
    (hwp : wCurrPrime = wPrev - αPrev • uPrev + δwPrime)
    (hu : uPrev = A.toEuclideanLin sTildePrev + δuPrev)
    (hwpv : wPrev = A.toEuclideanLin rTildePrev + δwPrev)
    (hwc : wCurr = A.toEuclideanLin rTildeCurr + δwCurr) :
    wCurr - wCurrPrime =
      -δwPrev + δwCurr + αPrev • δuPrev + A.toEuclideanLin δrTilde - δwPrime := by
  rw [hwc, hr, hwp, hwpv, hu]
  simp only [map_add, map_sub, map_smul]
  module

/-- Triangle-inequality bound on the `w`-gap in terms of individual rounding perturbations. -/
theorem wGap_le_sum_deltas {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (rTildeCurr rTildePrev sTildePrev wCurr wPrev wCurrPrime uPrev
      δrTilde δwCurr δwPrev δwPrime δuPrev : EuclideanSpace ℝ (Fin n))
    (αPrev : ℝ)
    (hr : rTildeCurr = rTildePrev - αPrev • sTildePrev + δrTilde)
    (hwp : wCurrPrime = wPrev - αPrev • uPrev + δwPrime)
    (hu : uPrev = A.toEuclideanLin sTildePrev + δuPrev)
    (hwpv : wPrev = A.toEuclideanLin rTildePrev + δwPrev)
    (hwc : wCurr = A.toEuclideanLin rTildeCurr + δwCurr) :
    ‖wCurr - wCurrPrime‖ ≤
      ‖δwPrev‖ + ‖δwCurr‖ + |αPrev| * ‖δuPrev‖ + ‖A‖ * ‖δrTilde‖ + ‖δwPrime‖ := by
  rw [wGap_identity A rTildeCurr rTildePrev sTildePrev wCurr wPrev wCurrPrime uPrev
    δrTilde δwCurr δwPrev δwPrime δuPrev αPrev hr hwp hu hwpv hwc]
  have h1 := norm_sub_le (-δwPrev + δwCurr + αPrev • δuPrev + A.toEuclideanLin δrTilde) δwPrime
  have h2 := norm_add_le (-δwPrev + δwCurr + αPrev • δuPrev) (A.toEuclideanLin δrTilde)
  have h3 := norm_add_le (-δwPrev + δwCurr) (αPrev • δuPrev)
  have h4 := norm_add_le (-δwPrev) δwCurr
  have h5 : ‖-δwPrev‖ = ‖δwPrev‖ := norm_neg _
  have h6 : ‖αPrev • δuPrev‖ = |αPrev| * ‖δuPrev‖ := by rw [norm_smul, Real.norm_eq_abs]
  have h7 := norm_toEuclideanLin_le A δrTilde
  linarith

/-- Elimination bound for `‖s_{k-1}‖` (or `‖s̃_{k-1}‖`) when `α_{k-1} ≠ 0`:
`‖sTildePrev‖ ≤ (1 / |αPrev|) * (‖rTildePrev‖ + ‖rTildeCurr‖ + ‖δrTilde‖)`. -/
theorem norm_sPrev_le {n : ℕ} (rTildeCurr rTildePrev sTildePrev δrTilde : EuclideanSpace ℝ (Fin n))
    {αPrev : ℝ} (hα : αPrev ≠ 0)
    (hr : rTildeCurr = rTildePrev - αPrev • sTildePrev + δrTilde) :
    ‖sTildePrev‖ ≤ (1 / |αPrev|) * (‖rTildePrev‖ + ‖rTildeCurr‖ + ‖δrTilde‖) := by
  have hscaled : αPrev • sTildePrev = rTildePrev - rTildeCurr + δrTilde := by rw [hr]; abel
  have hnorm : |αPrev| * ‖sTildePrev‖ ≤ ‖rTildePrev‖ + ‖rTildeCurr‖ + ‖δrTilde‖ := by
    rw [← Real.norm_eq_abs, ← norm_smul, hscaled]
    exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  have hpos : 0 < |αPrev| := abs_pos.mpr hα
  calc ‖sTildePrev‖
      = (1 / |αPrev|) * (|αPrev| * ‖sTildePrev‖) := by
        rw [one_div, inv_mul_cancel_left₀ hpos.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (by positivity)

end AlgebraicIdentities

/-! ### Concrete floating-point w-gap bounds (eliminated and Algorithm 4/5 forms) -/

section ConcreteWGapBounds

/-- Explicit nonnegative quadratic-order coefficient `C_alg(m, n)` in the uneliminated
pipelined floating-point `w`-gap bound. -/
noncomputable def wGapAlgQuadCoeff (m n : ℕ) : ℝ :=
  3 * ((m : ℝ) * Real.sqrt n) +
    2 * (Real.sqrt n * FloatingPoint.binomQuadCoeff m (1 / 4)) + 20

/-- Definitional expansion of `wGapAlgQuadCoeff`. -/
theorem wGapAlgQuadCoeff_def (m n : ℕ) :
    wGapAlgQuadCoeff m n =
      3 * ((m : ℝ) * Real.sqrt n) +
        2 * (Real.sqrt n * FloatingPoint.binomQuadCoeff m (1 / 4)) + 20 := by rfl

/-- Nonnegativity of `wGapAlgQuadCoeff`. -/
theorem wGapAlgQuadCoeff_nonneg (m n : ℕ) : 0 ≤ wGapAlgQuadCoeff m n := by
  rw [wGapAlgQuadCoeff_def]
  have := FloatingPoint.binomQuadCoeff_nonneg m (by norm_num : (0 : ℝ) ≤ 1 / 4)
  positivity

/-- Explicit nonnegative quadratic-order coefficient `C_w(m, n)` in the eliminated
floating-point `w`-gap bound. -/
noncomputable def wGapQuadCoeff (m n : ℕ) : ℝ :=
  20 * ((m : ℝ) * Real.sqrt n) +
    8 * (Real.sqrt n * FloatingPoint.binomQuadCoeff m (1 / 4)) + 96

/-- Definitional expansion of `wGapQuadCoeff`. -/
theorem wGapQuadCoeff_def (m n : ℕ) :
    wGapQuadCoeff m n =
      20 * ((m : ℝ) * Real.sqrt n) +
        8 * (Real.sqrt n * FloatingPoint.binomQuadCoeff m (1 / 4)) + 96 := by rfl

/-- Nonnegativity of `wGapQuadCoeff`. -/
theorem wGapQuadCoeff_nonneg (m n : ℕ) : 0 ≤ wGapQuadCoeff m n := by
  rw [wGapQuadCoeff_def]
  have := FloatingPoint.binomQuadCoeff_nonneg m (by norm_num : (0 : ℝ) ≤ 1 / 4)
  positivity

private lemma isBigO_mul_sq_of_nonneg_of_le_quarter {f : ℝ → ℝ} {C : ℝ}
    (hf : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 4 → |f u| ≤ C * u ^ 2) :
    f =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2 := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  have hmem : Set.Icc (0 : ℝ) (1 / 4) ∈ 𝓝[≥] (0 : ℝ) := by
    rw [mem_nhdsWithin]
    exact ⟨Set.Iio (1 / 4 : ℝ), isOpen_Iio, by norm_num, fun _ hx ↦ ⟨hx.2, le_of_lt hx.1⟩⟩
  filter_upwards [hmem] with u hu
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg u)]
  exact hf u hu.1 hu.2

/-- Sparse matrix-vector floating-point error bound specialized to `0 ≤ ε ≤ 1 / 4`. -/
theorem norm_flMatVec_sub_le_quarter {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (δ η : Fin n → Fin n → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (hεq : ε ≤ 1 / 4) (hm : ∀ i, (rowSupport A i).card ≤ m)
    (hδ : ∀ i j, |δ i j| ≤ ε) (hη : ∀ i j, |η i j| ≤ ε) :
    ‖flMatVec A x δ η - A.toEuclideanLin x‖ ≤
      ((m : ℝ) * Real.sqrt n * ε +
        Real.sqrt n * FloatingPoint.binomQuadCoeff m (1 / 4) * ε ^ 2) * ‖A‖ * ‖x‖ := by
  have hmv := norm_flMatVec_sub_le_linear_quad A x δ η hε hm hδ hη
  rw [FloatingPoint.binomQuadRem_eq_binomQuadCoeff_mul_sq] at hmv
  have hmono := FloatingPoint.binomQuadCoeff_mono_right m hε hεq
  have hlin : (m : ℝ) * Real.sqrt n * ε +
        Real.sqrt n * (FloatingPoint.binomQuadCoeff m ε * ε ^ 2) ≤
      (m : ℝ) * Real.sqrt n * ε +
        Real.sqrt n * FloatingPoint.binomQuadCoeff m (1 / 4) * ε ^ 2 := by
    have hmul : Real.sqrt n * (FloatingPoint.binomQuadCoeff m ε * ε ^ 2) ≤
        Real.sqrt n * FloatingPoint.binomQuadCoeff m (1 / 4) * ε ^ 2 := by
      calc _ = Real.sqrt n * FloatingPoint.binomQuadCoeff m ε * ε ^ 2 := by ring
        _ ≤ _ := by gcongr
    linarith
  exact hmv.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hlin (norm_nonneg A)) (norm_nonneg x))

/-- Magnitude bound on `flMatVec A x δ η` when `0 ≤ ε ≤ 1 / 4`. -/
theorem norm_flMatVec_le_quarter {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (δ η : Fin n → Fin n → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (hεq : ε ≤ 1 / 4) (hm : ∀ i, (rowSupport A i).card ≤ m)
    (hδ : ∀ i j, |δ i j| ≤ ε) (hη : ∀ i j, |η i j| ≤ ε) :
    ‖flMatVec A x δ η‖ ≤
      (1 + ((m : ℝ) * Real.sqrt n +
        Real.sqrt n * FloatingPoint.binomQuadCoeff m (1 / 4) / 4) * ε) * ‖A‖ * ‖x‖ := by
  set c : ℝ := (m : ℝ) * Real.sqrt n
  set q : ℝ := Real.sqrt n * FloatingPoint.binomQuadCoeff m (1 / 4)
  have hq : 0 ≤ q := mul_nonneg (Real.sqrt_nonneg _)
    (FloatingPoint.binomQuadCoeff_nonneg m (by norm_num : (0 : ℝ) ≤ 1 / 4))
  have herr := norm_flMatVec_sub_le_quarter A x δ η hε hεq hm hδ hη
  have htri := norm_le_norm_sub_add (flMatVec A x δ η) (A.toEuclideanLin x)
  have hlin := norm_toEuclideanLin_le A x
  have hq_sq : q * ε ^ 2 ≤ (q / 4) * ε := by
    have : q * ε * ε ≤ q * (1 / 4) * ε := by gcongr
    linarith
  have hbound : (c * ε + q * ε ^ 2) * ‖A‖ * ‖x‖ ≤ (c + q / 4) * ε * ‖A‖ * ‖x‖ := by
    have hcomb : c * ε + q * ε ^ 2 ≤ (c + q / 4) * ε := by linarith
    gcongr
  linarith

private lemma smul_norm_sPrev_le_add_delta {n : ℕ}
    (rTildeCurr rTildePrev sTildePrev δrTilde : EuclideanSpace ℝ (Fin n)) (αPrev : ℝ)
    (hr : rTildeCurr = rTildePrev - αPrev • sTildePrev + δrTilde) :
    |αPrev| * ‖sTildePrev‖ ≤ ‖rTildePrev‖ + ‖rTildeCurr‖ + ‖δrTilde‖ := by
  by_cases hα : αPrev = 0
  · simp only [hα, abs_zero, zero_mul]; positivity
  · have hs := norm_sPrev_le rTildeCurr rTildePrev sTildePrev δrTilde hα hr
    have hpos : 0 < |αPrev| := abs_pos.mpr hα
    calc |αPrev| * ‖sTildePrev‖
        ≤ |αPrev| * ((1 / |αPrev|) * (‖rTildePrev‖ + ‖rTildeCurr‖ + ‖δrTilde‖)) :=
          mul_le_mul_of_nonneg_left hs hpos.le
      _ = _ := by rw [← mul_assoc, mul_one_div_cancel hpos.ne', one_mul]

/-- Residual-update rounding-error bound in terms of `‖r̃_{k-1}‖ + ‖r̃_k‖` for `0 ≤ ε ≤ 1 / 4`. -/
theorem delta_rTilde_flAxpySub_le {n : ℕ}
    (rTildePrev sTildePrev : EuclideanSpace ℝ (Fin n)) (αPrev : ℝ)
    (δr₁ δr₂ : Fin n → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (hεq : ε ≤ 1 / 4)
    (hδr₁ : ∀ i, |δr₁ i| ≤ ε) (hδr₂ : ∀ i, |δr₂ i| ≤ ε) :
    let rTildeCurr := flAxpySub rTildePrev αPrev sTildePrev δr₁ δr₂
    ‖rTildeCurr - (rTildePrev - αPrev • sTildePrev)‖ ≤
      (3 * ε + 20 * ε ^ 2) * (‖rTildePrev‖ + ‖rTildeCurr‖) := by
  intro rTildeCurr
  set δrTilde := rTildeCurr - (rTildePrev - αPrev • sTildePrev)
  have hs := smul_norm_sPrev_le_add_delta rTildeCurr rTildePrev sTildePrev δrTilde αPrev
    (by simp [δrTilde])
  have hax := norm_flAxpySub_sub_le rTildePrev αPrev sTildePrev δr₁ δr₂ hε hδr₁ hδr₂
  change ‖δrTilde‖ ≤ ε * (‖rTildePrev‖ + 2 * |αPrev| * ‖sTildePrev‖) +
      ε ^ 2 * |αPrev| * ‖sTildePrev‖ at hax
  have hstep1 : ‖δrTilde‖ ≤
      ε * ‖rTildePrev‖ + (2 * ε + ε ^ 2) * (‖rTildePrev‖ + ‖rTildeCurr‖ + ‖δrTilde‖) := by
    have := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2 * ε + ε ^ 2)
    linarith
  have hstep2 : (1 - 2 * ε - ε ^ 2) * ‖δrTilde‖ ≤
      (3 * ε + ε ^ 2) * (‖rTildePrev‖ + ‖rTildeCurr‖) := by
    have : 0 ≤ ε * ‖rTildeCurr‖ := mul_nonneg hε (norm_nonneg _)
    nlinarith
  have hden_pos : 0 < 1 - 2 * ε - ε ^ 2 := by nlinarith
  have hpoly : 3 * ε + ε ^ 2 ≤ (3 * ε + 20 * ε ^ 2) * (1 - 2 * ε - ε ^ 2) := by
    have : (3 * ε + 20 * ε ^ 2) * (1 - 2 * ε - ε ^ 2) - (3 * ε + ε ^ 2) =
        ε ^ 2 * (13 - 43 * ε - 20 * ε ^ 2) := by ring
    have : 0 ≤ ε ^ 2 * (13 - 43 * ε - 20 * ε ^ 2) :=
      mul_nonneg (sq_nonneg _) (by nlinarith)
    linarith
  have hR : 0 ≤ ‖rTildePrev‖ + ‖rTildeCurr‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hstep3 : (1 - 2 * ε - ε ^ 2) * ‖δrTilde‖ ≤
      (1 - 2 * ε - ε ^ 2) * ((3 * ε + 20 * ε ^ 2) * (‖rTildePrev‖ + ‖rTildeCurr‖)) :=
    hstep2.trans ((mul_le_mul_of_nonneg_right hpoly hR).trans_eq (by ring))
  exact le_of_mul_le_mul_left hstep3 hden_pos

/-- Elimination bounds on `|α_{k-1}| ‖s̃_{k-1}‖` and `ε |α_{k-1}| ‖s̃_{k-1}‖` in terms of
`‖r̃_{k-1}‖ + ‖r̃_k‖` when `0 ≤ ε ≤ 1 / 4`. -/
theorem smul_norm_sPrev_eps_bounds {n : ℕ}
    (rTildePrev sTildePrev : EuclideanSpace ℝ (Fin n)) (αPrev : ℝ)
    (δr₁ δr₂ : Fin n → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (hεq : ε ≤ 1 / 4)
    (hδr₁ : ∀ i, |δr₁ i| ≤ ε) (hδr₂ : ∀ i, |δr₂ i| ≤ ε) :
    let rTildeCurr := flAxpySub rTildePrev αPrev sTildePrev δr₁ δr₂
    ε * (|αPrev| * ‖sTildePrev‖) ≤ (ε + 8 * ε ^ 2) * (‖rTildePrev‖ + ‖rTildeCurr‖) ∧
      |αPrev| * ‖sTildePrev‖ ≤ 3 * (‖rTildePrev‖ + ‖rTildeCurr‖) := by
  intro rTildeCurr
  set δrTilde := rTildeCurr - (rTildePrev - αPrev • sTildePrev)
  have hs := smul_norm_sPrev_le_add_delta rTildeCurr rTildePrev sTildePrev δrTilde αPrev
    (by simp [δrTilde])
  have hr_err := delta_rTilde_flAxpySub_le rTildePrev sTildePrev αPrev δr₁ δr₂ hε hεq hδr₁ hδr₂
  have hR : 0 ≤ ‖rTildePrev‖ + ‖rTildeCurr‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  refine ⟨?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_left hs hε
    have hpoly : ε * (3 * ε + 20 * ε ^ 2) ≤ 8 * ε ^ 2 := by nlinarith
    have hdr : ε * ‖δrTilde‖ ≤ 8 * ε ^ 2 * (‖rTildePrev‖ + ‖rTildeCurr‖) :=
      (mul_le_mul_of_nonneg_left hr_err hε).trans
        (by nlinarith [mul_le_mul_of_nonneg_right hpoly hR])
    linarith
  · have htwo : 3 * ε + 20 * ε ^ 2 ≤ 2 := by nlinarith
    linarith [hr_err.trans (mul_le_mul_of_nonneg_right htwo hR)]

/-- Magnitude bound on `flAxpySub x a y δMul δAdd` when `0 ≤ ε ≤ 1 / 4`. -/
theorem norm_flAxpySub_le_quarter {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) (a : ℝ) (y : EuclideanSpace ℝ (Fin n))
    (δMul δAdd : Fin n → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (hεq : ε ≤ 1 / 4)
    (hMul : ∀ i, |δMul i| ≤ ε) (hAdd : ∀ i, |δAdd i| ≤ ε) :
    ‖flAxpySub x a y δMul δAdd‖ ≤ (5 / 4 : ℝ) * ‖x‖ + (25 / 16 : ℝ) * |a| * ‖y‖ := by
  have herr := norm_flAxpySub_sub_le x a y δMul δAdd hε hMul hAdd
  have htri := norm_le_norm_sub_add (flAxpySub x a y δMul δAdd) (x - a • y)
  have hxy : ‖x - a • y‖ ≤ ‖x‖ + |a| * ‖y‖ :=
    (norm_sub_le x (a • y)).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
  have heps1 : (1 + ε) ≤ 5 / 4 := by linarith
  have heps2 : (1 + ε) ^ 2 ≤ 25 / 16 := by nlinarith
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
  have hy0 : 0 ≤ |a| * ‖y‖ := by positivity
  nlinarith

private lemma wGap_algBound_scalar_le {c q ε nA rP rC asP dwP dwC du dr wP uP dwp : ℝ}
    (hc : 0 ≤ c) (hq : 0 ≤ q) (hε : 0 ≤ ε) (hεq : ε ≤ 1 / 4)
    (hA : 0 ≤ nA) (hrP : 0 ≤ rP) (hrC : 0 ≤ rC) (hasP : 0 ≤ asP)
    (hdwP : dwP ≤ (c * ε + q * ε ^ 2) * nA * rP)
    (hdwC : dwC ≤ (c * ε + q * ε ^ 2) * nA * rC)
    (hdu : du ≤ (c * ε + q * ε ^ 2) * nA * asP)
    (hdr : dr ≤ (3 * ε + 20 * ε ^ 2) * (rP + rC))
    (hwP : wP ≤ (1 + (c + q / 4) * ε) * nA * rP)
    (huP : uP ≤ (1 + (c + q / 4) * ε) * nA * asP)
    (hdwp : dwp ≤ ε * (wP + 2 * uP) + ε ^ 2 * uP) :
    dwP + dwC + du + nA * dr + dwp ≤
      ε * nA * ((c + 3) * rC + (c + 4) * rP + (c + 2) * asP) +
        (3 * c + 2 * q + 20) * nA * (rP + rC + asP) * ε ^ 2 := by
  have hwp1 : ε * wP ≤ (ε + (c + q / 4) * ε ^ 2) * nA * rP :=
    (mul_le_mul_of_nonneg_left hwP hε).trans_eq (by ring)
  have hpoly : (2 * ε + ε ^ 2) * (1 + (c + q / 4) * ε) ≤
      2 * ε + (1 + 9 / 4 * (c + q / 4)) * ε ^ 2 := by
    have hdiff : 2 * ε + (1 + 9 / 4 * (c + q / 4)) * ε ^ 2 -
        (2 * ε + ε ^ 2) * (1 + (c + q / 4) * ε) = ε ^ 2 * (c + q / 4) * (1 / 4 - ε) := by ring
    have hnn : 0 ≤ ε ^ 2 * (c + q / 4) * (1 / 4 - ε) := by
      have : 0 ≤ c + q / 4 := by linarith
      have : 0 ≤ 1 / 4 - ε := by linarith
      positivity
    linarith
  have hwp2 : (2 * ε + ε ^ 2) * uP ≤
      (2 * ε + (1 + 9 / 4 * (c + q / 4)) * ε ^ 2) * nA * asP := by
    have hm1 := mul_le_mul_of_nonneg_left huP (by positivity : 0 ≤ 2 * ε + ε ^ 2)
    have hm2 := mul_le_mul_of_nonneg_right hpoly (mul_nonneg hA hasP)
    exact (hm1.trans_eq (by ring)).trans (hm2.trans_eq (by ring))
  have hdwp' : dwp ≤ (ε + (c + q / 4) * ε ^ 2) * nA * rP +
      (2 * ε + (1 + 9 / 4 * (c + q / 4)) * ε ^ 2) * nA * asP := by
    have : ε * (wP + 2 * uP) + ε ^ 2 * uP = ε * wP + (2 * ε + ε ^ 2) * uP := by ring
    linarith
  have hAdr : nA * dr ≤ (3 * ε + 20 * ε ^ 2) * nA * (rP + rC) :=
    (mul_le_mul_of_nonneg_left hdr hA).trans_eq (by ring)
  have hqC : (q + 20) * nA * rC * ε ^ 2 ≤ (3 * c + 2 * q + 20) * nA * rC * ε ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) hA) hrC) (sq_nonneg ε)
  have hqP : (c + 5 / 4 * q + 20) * nA * rP * ε ^ 2 ≤
      (3 * c + 2 * q + 20) * nA * rP * ε ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) hA) hrP) (sq_nonneg ε)
  have hqS : (9 / 4 * c + 25 / 16 * q + 1) * nA * asP * ε ^ 2 ≤
      (3 * c + 2 * q + 20) * nA * asP * ε ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) hA) hasP) (sq_nonneg ε)
  have hdecomp :
      (c * ε + q * ε ^ 2) * nA * rP + (c * ε + q * ε ^ 2) * nA * rC +
        (c * ε + q * ε ^ 2) * nA * asP + (3 * ε + 20 * ε ^ 2) * nA * (rP + rC) +
        ((ε + (c + q / 4) * ε ^ 2) * nA * rP +
          (2 * ε + (1 + 9 / 4 * (c + q / 4)) * ε ^ 2) * nA * asP) =
      ε * nA * ((c + 3) * rC + (c + 4) * rP + (c + 2) * asP) +
        (q + 20) * nA * rC * ε ^ 2 + (c + 5 / 4 * q + 20) * nA * rP * ε ^ 2 +
        (9 / 4 * c + 25 / 16 * q + 1) * nA * asP * ε ^ 2 := by ring
  have hRHS : (3 * c + 2 * q + 20) * nA * (rP + rC + asP) * ε ^ 2 =
      (3 * c + 2 * q + 20) * nA * rC * ε ^ 2 + (3 * c + 2 * q + 20) * nA * rP * ε ^ 2 +
        (3 * c + 2 * q + 20) * nA * asP * ε ^ 2 := by ring
  linarith

/-- Uneliminated pipelined floating-point `w`-gap bound with explicit second-order remainder
`wGapAlgQuadCoeff m n`:
`wGap wCurr wCurrPrime ≤ wGapAlgBound c ε ‖A‖ ‖rTildeCurr‖ ‖rTildePrev‖ αPrev ‖sTildePrev‖ +`
`  wGapAlgQuadCoeff m n * ‖A‖ * (‖rTildePrev‖ + ‖rTildeCurr‖ + |αPrev| * ‖sTildePrev‖) * ε ^ 2`. -/
theorem wGap_flStep_le_algBound {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hm : ∀ i, (rowSupport A i).card ≤ m)
    (rTildePrev sTildePrev : EuclideanSpace ℝ (Fin n)) (αPrev : ℝ)
    (δr₁ δr₂ δwp₁ δwp₂ : Fin n → ℝ)
    (δw₁ ηw₁ δu₁ ηu₁ δw₂ ηw₂ : Fin n → Fin n → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (hεq : ε ≤ 1 / 4)
    (hδr₁ : ∀ i, |δr₁ i| ≤ ε) (hδr₂ : ∀ i, |δr₂ i| ≤ ε)
    (hδwp₁ : ∀ i, |δwp₁ i| ≤ ε) (hδwp₂ : ∀ i, |δwp₂ i| ≤ ε)
    (hδw₁ : ∀ i j, |δw₁ i j| ≤ ε) (hηw₁ : ∀ i j, |ηw₁ i j| ≤ ε)
    (hδu₁ : ∀ i j, |δu₁ i j| ≤ ε) (hηu₁ : ∀ i j, |ηu₁ i j| ≤ ε)
    (hδw₂ : ∀ i j, |δw₂ i j| ≤ ε) (hηw₂ : ∀ i j, |ηw₂ i j| ≤ ε) :
    let rTildeCurr := flAxpySub rTildePrev αPrev sTildePrev δr₁ δr₂
    let wPrev := flMatVec A rTildePrev δw₁ ηw₁
    let uPrev := flMatVec A sTildePrev δu₁ ηu₁
    let wCurr := flMatVec A rTildeCurr δw₂ ηw₂
    let wCurrPrime := flAxpySub wPrev αPrev uPrev δwp₁ δwp₂
    wGap wCurr wCurrPrime ≤
      wGapAlgBound ((m : ℝ) * Real.sqrt n) ε ‖A‖ ‖rTildeCurr‖ ‖rTildePrev‖ αPrev ‖sTildePrev‖ +
        wGapAlgQuadCoeff m n * ‖A‖ * (‖rTildePrev‖ + ‖rTildeCurr‖ + |αPrev| * ‖sTildePrev‖) *
          ε ^ 2 := by
  intro rTildeCurr wPrev uPrev wCurr wCurrPrime
  set c : ℝ := (m : ℝ) * Real.sqrt n
  set q : ℝ := Real.sqrt n * FloatingPoint.binomQuadCoeff m (1 / 4)
  set δrTilde := rTildeCurr - (rTildePrev - αPrev • sTildePrev)
  set δwPrev := wPrev - A.toEuclideanLin rTildePrev
  set δuPrev := uPrev - A.toEuclideanLin sTildePrev
  set δwCurr := wCurr - A.toEuclideanLin rTildeCurr
  set δwPrime := wCurrPrime - (wPrev - αPrev • uPrev)
  have hsum := wGap_le_sum_deltas A rTildeCurr rTildePrev sTildePrev wCurr wPrev wCurrPrime uPrev
    δrTilde δwCurr δwPrev δwPrime δuPrev αPrev (by simp [δrTilde]) (by simp [δwPrime])
    (by simp [δuPrev]) (by simp [δwPrev]) (by simp [δwCurr])
  have hu_err : |αPrev| * ‖δuPrev‖ ≤ (c * ε + q * ε ^ 2) * ‖A‖ * (|αPrev| * ‖sTildePrev‖) :=
    (mul_le_mul_of_nonneg_left (norm_flMatVec_sub_le_quarter A sTildePrev δu₁ ηu₁ hε hεq hm
      hδu₁ hηu₁) (abs_nonneg αPrev)).trans_eq (by ring)
  have hu_mag : |αPrev| * ‖uPrev‖ ≤ (1 + (c + q / 4) * ε) * ‖A‖ * (|αPrev| * ‖sTildePrev‖) :=
    (mul_le_mul_of_nonneg_left (norm_flMatVec_le_quarter A sTildePrev δu₁ ηu₁ hε hεq hm
      hδu₁ hηu₁) (abs_nonneg αPrev)).trans_eq (by ring)
  have hwp_ax : ‖δwPrime‖ ≤ ε * (‖wPrev‖ + 2 * (|αPrev| * ‖uPrev‖)) +
      ε ^ 2 * (|αPrev| * ‖uPrev‖) :=
    (norm_flAxpySub_sub_le wPrev αPrev uPrev δwp₁ δwp₂ hε hδwp₁ hδwp₂).trans_eq (by ring)
  have hq : 0 ≤ q := mul_nonneg (Real.sqrt_nonneg _)
    (FloatingPoint.binomQuadCoeff_nonneg m (by norm_num : (0 : ℝ) ≤ 1 / 4))
  have hsc := wGap_algBound_scalar_le (by positivity) hq hε hεq (norm_nonneg A) (norm_nonneg _)
    (norm_nonneg _) (by positivity)
    (norm_flMatVec_sub_le_quarter A rTildePrev δw₁ ηw₁ hε hεq hm hδw₁ hηw₁)
    (norm_flMatVec_sub_le_quarter A rTildeCurr δw₂ ηw₂ hε hεq hm hδw₂ hηw₂)
    hu_err (delta_rTilde_flAxpySub_le rTildePrev sTildePrev αPrev δr₁ δr₂ hε hεq hδr₁ hδr₂)
    (norm_flMatVec_le_quarter A rTildePrev δw₁ ηw₁ hε hεq hm hδw₁ hηw₁)
    hu_mag hwp_ax
  rw [wGap_def, wGapAlgBound_def, wGapAlgQuadCoeff_def]
  change ‖wCurr - wCurrPrime‖ ≤
    ε * ‖A‖ * ((c + 3) * ‖rTildeCurr‖ + (c + 4) * ‖rTildePrev‖ +
      (c + 2) * |αPrev| * ‖sTildePrev‖) +
    (3 * c + 2 * q + 20) * ‖A‖ * (‖rTildePrev‖ + ‖rTildeCurr‖ + |αPrev| * ‖sTildePrev‖) * ε ^ 2
  linarith [show (c + 2) * |αPrev| * ‖sTildePrev‖ = (c + 2) * (|αPrev| * ‖sTildePrev‖) by ring]

/-- Asymptotic $O(\epsilon^2)$ remainder bound for the uneliminated pipelined `w`-gap:
the excess of `wGap (wCurr ε) (wCurrPrime ε)` above `wGapAlgBound` is `O(ε^2)` as `ε → 0⁺`. -/
theorem isBigO_wGap_flStep_algBound {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hm : ∀ i, (rowSupport A i).card ≤ m)
    (rTildePrev sTildePrev : EuclideanSpace ℝ (Fin n)) (αPrev : ℝ)
    (δr₁ δr₂ δwp₁ δwp₂ : ℝ → Fin n → ℝ)
    (δw₁ ηw₁ δu₁ ηu₁ δw₂ ηw₂ : ℝ → Fin n → Fin n → ℝ)
    (hδr₁ : ∀ ε : ℝ, 0 ≤ ε → ∀ i, |δr₁ ε i| ≤ ε)
    (hδr₂ : ∀ ε : ℝ, 0 ≤ ε → ∀ i, |δr₂ ε i| ≤ ε)
    (hδwp₁ : ∀ ε : ℝ, 0 ≤ ε → ∀ i, |δwp₁ ε i| ≤ ε)
    (hδwp₂ : ∀ ε : ℝ, 0 ≤ ε → ∀ i, |δwp₂ ε i| ≤ ε)
    (hδw₁ : ∀ ε : ℝ, 0 ≤ ε → ∀ i j, |δw₁ ε i j| ≤ ε)
    (hηw₁ : ∀ ε : ℝ, 0 ≤ ε → ∀ i j, |ηw₁ ε i j| ≤ ε)
    (hδu₁ : ∀ ε : ℝ, 0 ≤ ε → ∀ i j, |δu₁ ε i j| ≤ ε)
    (hηu₁ : ∀ ε : ℝ, 0 ≤ ε → ∀ i j, |ηu₁ ε i j| ≤ ε)
    (hδw₂ : ∀ ε : ℝ, 0 ≤ ε → ∀ i j, |δw₂ ε i j| ≤ ε)
    (hηw₂ : ∀ ε : ℝ, 0 ≤ ε → ∀ i j, |ηw₂ ε i j| ≤ ε) :
    let rTildeCurr := fun ε : ℝ ↦ flAxpySub rTildePrev αPrev sTildePrev (δr₁ ε) (δr₂ ε)
    let wPrev := fun ε : ℝ ↦ flMatVec A rTildePrev (δw₁ ε) (ηw₁ ε)
    let uPrev := fun ε : ℝ ↦ flMatVec A sTildePrev (δu₁ ε) (ηu₁ ε)
    let wCurr := fun ε : ℝ ↦ flMatVec A (rTildeCurr ε) (δw₂ ε) (ηw₂ ε)
    let wCurrPrime := fun ε : ℝ ↦ flAxpySub (wPrev ε) αPrev (uPrev ε) (δwp₁ ε) (δwp₂ ε)
    (fun ε : ℝ ↦ max 0
      (wGap (wCurr ε) (wCurrPrime ε) -
        wGapAlgBound ((m : ℝ) * Real.sqrt n) ε ‖A‖
          ‖rTildeCurr ε‖ ‖rTildePrev‖ αPrev ‖sTildePrev‖))
      =O[𝓝[≥] (0 : ℝ)] fun ε : ℝ ↦ ε ^ 2 := by
  intro rTildeCurr wPrev uPrev wCurr wCurrPrime
  set R_max : ℝ := ‖rTildePrev‖ + (5 / 4 : ℝ) * ‖rTildePrev‖ +
    (25 / 16 : ℝ) * |αPrev| * ‖sTildePrev‖ + |αPrev| * ‖sTildePrev‖
  set C : ℝ := wGapAlgQuadCoeff m n * ‖A‖ * R_max
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (wGapAlgQuadCoeff_nonneg m n) (norm_nonneg A))
    (by positivity)
  refine isBigO_mul_sq_of_nonneg_of_le_quarter (C := C) fun ε hε hεq ↦ ?_
  rw [abs_of_nonneg (le_max_left _ _)]
  refine max_le (mul_nonneg hC (sq_nonneg ε)) ?_
  have hstep := wGap_flStep_le_algBound A hm rTildePrev sTildePrev αPrev
    (δr₁ ε) (δr₂ ε) (δwp₁ ε) (δwp₂ ε) (δw₁ ε) (ηw₁ ε) (δu₁ ε) (ηu₁ ε) (δw₂ ε) (ηw₂ ε)
    hε hεq (hδr₁ ε hε) (hδr₂ ε hε) (hδwp₁ ε hε) (hδwp₂ ε hε)
    (hδw₁ ε hε) (hηw₁ ε hε) (hδu₁ ε hε) (hηu₁ ε hε) (hδw₂ ε hε) (hηw₂ ε hε)
  have hrC_bound := norm_flAxpySub_le_quarter rTildePrev αPrev sTildePrev (δr₁ ε) (δr₂ ε)
    hε hεq (hδr₁ ε hε) (hδr₂ ε hε)
  have hR_le : ‖rTildePrev‖ + ‖rTildeCurr ε‖ + |αPrev| * ‖sTildePrev‖ ≤ R_max := by
    simp only [R_max]; linarith
  have hquad_le : wGapAlgQuadCoeff m n * ‖A‖ *
      (‖rTildePrev‖ + ‖rTildeCurr ε‖ + |αPrev| * ‖sTildePrev‖) * ε ^ 2 ≤ C * ε ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR_le
      (mul_nonneg (wGapAlgQuadCoeff_nonneg m n) (norm_nonneg A))) (sq_nonneg ε)
  linarith

/-- Eliminated floating-point `w`-gap bound with explicit second-order remainder
`wGapQuadCoeff m n`:
`wGap wCurr wCurrPrime ≤ wGapBound ((m : ℝ) * Real.sqrt n) ε ‖A‖ ‖rTildePrev‖ ‖rTildeCurr‖ +`
`  wGapQuadCoeff m n * ‖A‖ * (‖rTildePrev‖ + ‖rTildeCurr‖) * ε ^ 2`. -/
theorem wGap_flStep_le {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hm : ∀ i, (rowSupport A i).card ≤ m)
    (rTildePrev sTildePrev : EuclideanSpace ℝ (Fin n)) (αPrev : ℝ)
    (δr₁ δr₂ δwp₁ δwp₂ : Fin n → ℝ)
    (δw₁ ηw₁ δu₁ ηu₁ δw₂ ηw₂ : Fin n → Fin n → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (hεq : ε ≤ 1 / 4)
    (hδr₁ : ∀ i, |δr₁ i| ≤ ε) (hδr₂ : ∀ i, |δr₂ i| ≤ ε)
    (hδwp₁ : ∀ i, |δwp₁ i| ≤ ε) (hδwp₂ : ∀ i, |δwp₂ i| ≤ ε)
    (hδw₁ : ∀ i j, |δw₁ i j| ≤ ε) (hηw₁ : ∀ i j, |ηw₁ i j| ≤ ε)
    (hδu₁ : ∀ i j, |δu₁ i j| ≤ ε) (hηu₁ : ∀ i j, |ηu₁ i j| ≤ ε)
    (hδw₂ : ∀ i j, |δw₂ i j| ≤ ε) (hηw₂ : ∀ i j, |ηw₂ i j| ≤ ε) :
    let rTildeCurr := flAxpySub rTildePrev αPrev sTildePrev δr₁ δr₂
    let wPrev := flMatVec A rTildePrev δw₁ ηw₁
    let uPrev := flMatVec A sTildePrev δu₁ ηu₁
    let wCurr := flMatVec A rTildeCurr δw₂ ηw₂
    let wCurrPrime := flAxpySub wPrev αPrev uPrev δwp₁ δwp₂
    wGap wCurr wCurrPrime ≤
      wGapBound ((m : ℝ) * Real.sqrt n) ε ‖A‖ ‖rTildePrev‖ ‖rTildeCurr‖ +
        wGapQuadCoeff m n * ‖A‖ * (‖rTildePrev‖ + ‖rTildeCurr‖) * ε ^ 2 := by
  intro rTildeCurr wPrev uPrev wCurr wCurrPrime
  set c : ℝ := (m : ℝ) * Real.sqrt n
  set q : ℝ := Real.sqrt n * FloatingPoint.binomQuadCoeff m (1 / 4)
  have halg := wGap_flStep_le_algBound A hm rTildePrev sTildePrev αPrev
    δr₁ δr₂ δwp₁ δwp₂ δw₁ ηw₁ δu₁ ηu₁ δw₂ ηw₂ hε hεq
    hδr₁ hδr₂ hδwp₁ hδwp₂ hδw₁ hηw₁ hδu₁ hηu₁ hδw₂ hηw₂
  dsimp only at halg
  obtain ⟨hs_lin, hs_three⟩ := smul_norm_sPrev_eps_bounds rTildePrev sTildePrev αPrev
    δr₁ δr₂ hε hεq hδr₁ hδr₂
  have hc : 0 ≤ c := by positivity
  have hA : 0 ≤ ‖A‖ := norm_nonneg A
  have hrC : 0 ≤ ‖rTildeCurr‖ := norm_nonneg _
  have hfirst : wGapAlgBound c ε ‖A‖ ‖rTildeCurr‖ ‖rTildePrev‖ αPrev ‖sTildePrev‖ ≤
      wGapBound c ε ‖A‖ ‖rTildePrev‖ ‖rTildeCurr‖ +
        8 * (c + 2) * ‖A‖ * (‖rTildePrev‖ + ‖rTildeCurr‖) * ε ^ 2 := by
    rw [wGapAlgBound_def, wGapBound_def]
    have hterm_s := mul_le_mul_of_nonneg_left hs_lin (by positivity : 0 ≤ (c + 2) * ‖A‖)
    have hnn : 0 ≤ ε * ‖A‖ * ‖rTildeCurr‖ := by positivity
    have : ε * ‖A‖ * ((c + 3) * ‖rTildeCurr‖ + (c + 4) * ‖rTildePrev‖ +
        (c + 2) * |αPrev| * ‖sTildePrev‖) =
        ε * ‖A‖ * ((c + 3) * ‖rTildeCurr‖ + (c + 4) * ‖rTildePrev‖) +
          (c + 2) * ‖A‖ * (ε * (|αPrev| * ‖sTildePrev‖)) := by ring
    have : 2 * (c + 3) * ε * ‖A‖ * (‖rTildePrev‖ + ‖rTildeCurr‖) -
        (ε * ‖A‖ * ((c + 3) * ‖rTildeCurr‖ + (c + 4) * ‖rTildePrev‖) +
          (c + 2) * ‖A‖ * (ε * (‖rTildePrev‖ + ‖rTildeCurr‖))) = ε * ‖A‖ * ‖rTildeCurr‖ := by ring
    have : (c + 2) * ‖A‖ * ((ε + 8 * ε ^ 2) * (‖rTildePrev‖ + ‖rTildeCurr‖)) =
        (c + 2) * ‖A‖ * (ε * (‖rTildePrev‖ + ‖rTildeCurr‖)) +
          8 * (c + 2) * ‖A‖ * (‖rTildePrev‖ + ‖rTildeCurr‖) * ε ^ 2 := by ring
    linarith
  have hsecond : wGapAlgQuadCoeff m n * ‖A‖ *
      (‖rTildePrev‖ + ‖rTildeCurr‖ + |αPrev| * ‖sTildePrev‖) * ε ^ 2 ≤
      4 * wGapAlgQuadCoeff m n * ‖A‖ * (‖rTildePrev‖ + ‖rTildeCurr‖) * ε ^ 2 := by
    have hsum4 : ‖rTildePrev‖ + ‖rTildeCurr‖ + |αPrev| * ‖sTildePrev‖ ≤
        4 * (‖rTildePrev‖ + ‖rTildeCurr‖) := by linarith
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum4
      (mul_nonneg (wGapAlgQuadCoeff_nonneg m n) hA)) (sq_nonneg ε)).trans_eq (by ring)
  have hcomb : 4 * wGapAlgQuadCoeff m n + 8 * (c + 2) = wGapQuadCoeff m n := by
    rw [wGapAlgQuadCoeff_def, wGapQuadCoeff_def]
    change 4 * (3 * c + 2 * q + 20) + 8 * (c + 2) = 20 * c + 8 * q + 96; ring
  have hquad_eq : 4 * wGapAlgQuadCoeff m n * ‖A‖ * (‖rTildePrev‖ + ‖rTildeCurr‖) * ε ^ 2 +
      8 * (c + 2) * ‖A‖ * (‖rTildePrev‖ + ‖rTildeCurr‖) * ε ^ 2 =
      wGapQuadCoeff m n * ‖A‖ * (‖rTildePrev‖ + ‖rTildeCurr‖) * ε ^ 2 := by
    calc _ = (4 * wGapAlgQuadCoeff m n + 8 * (c + 2)) * ‖A‖ *
          (‖rTildePrev‖ + ‖rTildeCurr‖) * ε ^ 2 := by ring
      _ = _ := by rw [hcomb]
  linarith

/-- Asymptotic $O(\epsilon^2)$ remainder bound for the eliminated `w`-gap:
the excess of `wGap (wCurr ε) (wCurrPrime ε)` above `wGapBound` is `O(ε^2)` as `ε → 0⁺`. -/
theorem isBigO_wGap_flStep {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hm : ∀ i, (rowSupport A i).card ≤ m)
    (rTildePrev sTildePrev : EuclideanSpace ℝ (Fin n)) (αPrev : ℝ)
    (δr₁ δr₂ δwp₁ δwp₂ : ℝ → Fin n → ℝ)
    (δw₁ ηw₁ δu₁ ηu₁ δw₂ ηw₂ : ℝ → Fin n → Fin n → ℝ)
    (hδr₁ : ∀ ε : ℝ, 0 ≤ ε → ∀ i, |δr₁ ε i| ≤ ε)
    (hδr₂ : ∀ ε : ℝ, 0 ≤ ε → ∀ i, |δr₂ ε i| ≤ ε)
    (hδwp₁ : ∀ ε : ℝ, 0 ≤ ε → ∀ i, |δwp₁ ε i| ≤ ε)
    (hδwp₂ : ∀ ε : ℝ, 0 ≤ ε → ∀ i, |δwp₂ ε i| ≤ ε)
    (hδw₁ : ∀ ε : ℝ, 0 ≤ ε → ∀ i j, |δw₁ ε i j| ≤ ε)
    (hηw₁ : ∀ ε : ℝ, 0 ≤ ε → ∀ i j, |ηw₁ ε i j| ≤ ε)
    (hδu₁ : ∀ ε : ℝ, 0 ≤ ε → ∀ i j, |δu₁ ε i j| ≤ ε)
    (hηu₁ : ∀ ε : ℝ, 0 ≤ ε → ∀ i j, |ηu₁ ε i j| ≤ ε)
    (hδw₂ : ∀ ε : ℝ, 0 ≤ ε → ∀ i j, |δw₂ ε i j| ≤ ε)
    (hηw₂ : ∀ ε : ℝ, 0 ≤ ε → ∀ i j, |ηw₂ ε i j| ≤ ε) :
    let rTildeCurr := fun ε : ℝ ↦ flAxpySub rTildePrev αPrev sTildePrev (δr₁ ε) (δr₂ ε)
    let wPrev := fun ε : ℝ ↦ flMatVec A rTildePrev (δw₁ ε) (ηw₁ ε)
    let uPrev := fun ε : ℝ ↦ flMatVec A sTildePrev (δu₁ ε) (ηu₁ ε)
    let wCurr := fun ε : ℝ ↦ flMatVec A (rTildeCurr ε) (δw₂ ε) (ηw₂ ε)
    let wCurrPrime := fun ε : ℝ ↦ flAxpySub (wPrev ε) αPrev (uPrev ε) (δwp₁ ε) (δwp₂ ε)
    (fun ε : ℝ ↦ max 0
      (wGap (wCurr ε) (wCurrPrime ε) -
        wGapBound ((m : ℝ) * Real.sqrt n) ε ‖A‖ ‖rTildePrev‖ ‖rTildeCurr ε‖))
      =O[𝓝[≥] (0 : ℝ)] fun ε : ℝ ↦ ε ^ 2 := by
  intro rTildeCurr wPrev uPrev wCurr wCurrPrime
  set R_max : ℝ := ‖rTildePrev‖ + (5 / 4 : ℝ) * ‖rTildePrev‖ +
    (25 / 16 : ℝ) * |αPrev| * ‖sTildePrev‖
  set C : ℝ := wGapQuadCoeff m n * ‖A‖ * R_max
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (wGapQuadCoeff_nonneg m n) (norm_nonneg A))
    (by positivity)
  refine isBigO_mul_sq_of_nonneg_of_le_quarter (C := C) fun ε hε hεq ↦ ?_
  rw [abs_of_nonneg (le_max_left _ _)]
  refine max_le (mul_nonneg hC (sq_nonneg ε)) ?_
  have hstep := wGap_flStep_le A hm rTildePrev sTildePrev αPrev
    (δr₁ ε) (δr₂ ε) (δwp₁ ε) (δwp₂ ε) (δw₁ ε) (ηw₁ ε) (δu₁ ε) (ηu₁ ε) (δw₂ ε) (ηw₂ ε)
    hε hεq (hδr₁ ε hε) (hδr₂ ε hε) (hδwp₁ ε hε) (hδwp₂ ε hε)
    (hδw₁ ε hε) (hηw₁ ε hε) (hδu₁ ε hε) (hηu₁ ε hε) (hδw₂ ε hε) (hηw₂ ε hε)
  have hrC_bound := norm_flAxpySub_le_quarter rTildePrev αPrev sTildePrev (δr₁ ε) (δr₂ ε)
    hε hεq (hδr₁ ε hε) (hδr₂ ε hε)
  have hR_le : ‖rTildePrev‖ + ‖rTildeCurr ε‖ ≤ R_max := by simp only [R_max]; linarith
  have hquad_le : wGapQuadCoeff m n * ‖A‖ * (‖rTildePrev‖ + ‖rTildeCurr ε‖) * ε ^ 2 ≤
      C * ε ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR_le
      (mul_nonneg (wGapQuadCoeff_nonneg m n) (norm_nonneg A))) (sq_nonneg ε)
  linarith

end ConcreteWGapBounds

end Papers.arxiv_2409_16796
