module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fahimeh Arabyani Neyshaburi, Ali Akbar
   Arefijamaal, Ghadir Sadeghi, "Topological structure of projective Hilbert spaces associated
   with phase retrieval vectors", arXiv:2408.05317, https://arxiv.org/abs/2408.05317. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05317.MetricStructure
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Metric Examples and Completeness on the Projective Phase Quotient

This module formalizes the second half of Section 3 of Arabyani Neyshaburi, Arefijamaal, and
Sadeghi (`arXiv:2408.05317`):

- Explicit computation of $D$, $d_\Phi$, and $\mathfrak{D}$ for the four-vector phase retrieval
  frame $\{(1,0), (0,1), (1,1), (1,i)\}$ in $\mathbb{C}^2$ (Example 3.3).
- Completeness of $(\hat{\mathcal{H}}_n, d_\Phi)$ in finite dimensions (Theorem 3.4).
- Incompleteness of $(\hat{\ell}^2(\mathbb{N}), d_\Phi)$ in infinite dimensions (Example 3.5).

## Main declarations

- `example33Frame`, `example33Frame_isFrame`, `example33Frame_doesPhaseRetrieval`,
  `example33_buresWassersteinDist`, `example33_frameQuotientDist`,
  `example33_buresWassersteinDist_sq_le`, `example33_uniformFrameQuotientDist`:
  explicit verification of Example 3.3 in $\mathbb{C}^2$.
- `completeSpace_frameQuotientDist_of_finiteDimensional`:
  Theorem 3.4 (completeness of $(\hat{\mathcal{H}}_n, d_\Phi)$).
- `stdBasisL2`, `incompleteSeqL2`, `incompleteSeqL2_dist_eq`,
  `not_completeSpace_frameQuotientDist_l2`:
  Example 3.5 (incompleteness in $\ell^2(\mathbb{N})$).

## Source correspondence

- Example 3.3: `example33Frame`, `example33_buresWassersteinDist`, `example33_frameQuotientDist`,
  `example33_buresWassersteinDist_sq_le`, `example33_uniformFrameQuotientDist`.
- Theorem : `completeSpace_frameQuotientDist_of_finiteDimensional`.
- Section 3 infinite-dimensional counterexample: `not_completeSpace_frameQuotientDist_l2`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Set Submodule Topology
open scoped ENNReal InnerProductSpace lp RealInnerProductSpace

namespace Papers.arxiv_2408_05317

open scoped Papers.arxiv_2408_05317

/-! ### Example 3.3: Explicit computations for a phase retrieval frame in $\mathbb{C}^2$ -/

section Example33

/-- The four-vector phase retrieval frame $\Phi = \{(1,0), (0,1), (1,1), (1,i)\}$ in
$\mathbb{C}^2$. -/
noncomputable def example33Frame : Fin 4 → EuclideanSpace ℂ (Fin 2)
  | 0 => !₂[1, 0]
  | 1 => !₂[0, 1]
  | 2 => !₂[1, 1]
  | 3 => !₂[1, Complex.I]

private lemma inner_example33Frame_zero (z : EuclideanSpace ℂ (Fin 2)) :
    ⟪z, example33Frame 0⟫_ℂ = starRingEnd ℂ (z 0) := by
  simp [example33Frame, PiLp.inner_apply, Fin.sum_univ_two]

private lemma inner_example33Frame_one (z : EuclideanSpace ℂ (Fin 2)) :
    ⟪z, example33Frame 1⟫_ℂ = starRingEnd ℂ (z 1) := by
  simp [example33Frame, PiLp.inner_apply, Fin.sum_univ_two]

private lemma inner_example33Frame_two (z : EuclideanSpace ℂ (Fin 2)) :
    ⟪z, example33Frame 2⟫_ℂ = starRingEnd ℂ (z 0) + starRingEnd ℂ (z 1) := by
  simp [example33Frame, PiLp.inner_apply, Fin.sum_univ_two]

private lemma inner_example33Frame_three (z : EuclideanSpace ℂ (Fin 2)) :
    ⟪z, example33Frame 3⟫_ℂ = starRingEnd ℂ (z 0) + starRingEnd ℂ (z 1) * Complex.I := by
  simp [example33Frame, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- $\Phi = \{(1,0), (0,1), (1,1), (1,i)\}$ is a frame for $\mathbb{C}^2$ with bounds
$A = 1$ and $B = 5$. -/
theorem example33Frame_isFrame : IsFrame ℂ example33Frame 1 5 := by
  refine ⟨zero_lt_one, by norm_num, fun z ↦ ⟨Summable.of_finite, ?_, ?_⟩⟩
  · rw [tsum_fintype, Fin.sum_univ_four, one_mul, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h0 : 0 ≤ ‖⟪z, example33Frame 2⟫_ℂ‖ ^ 2 := sq_nonneg _
    have h1 : 0 ≤ ‖⟪z, example33Frame 3⟫_ℂ‖ ^ 2 := sq_nonneg _
    rw [inner_example33Frame_zero, inner_example33Frame_one, RCLike.norm_conj, RCLike.norm_conj]
    linarith
  · rw [tsum_fintype, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    rw [inner_example33Frame_zero, inner_example33Frame_one, inner_example33Frame_two,
      inner_example33Frame_three, RCLike.norm_conj, RCLike.norm_conj]
    have hcross : ‖starRingEnd ℂ (z 0) + starRingEnd ℂ (z 1)‖ ^ 2 +
        ‖starRingEnd ℂ (z 0) + starRingEnd ℂ (z 1) * Complex.I‖ ^ 2 ≤
        4 * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2) := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_add, Complex.normSq_add]
      simp only [starRingEnd_self_apply, ← Complex.sq_norm, RCLike.norm_conj, norm_mul,
        Complex.norm_I, mul_one]
      have hconj_b : starRingEnd ℂ (starRingEnd ℂ (z 1) * Complex.I) =
          z 1 * (-Complex.I) := by
        rw [map_mul, starRingEnd_self_apply, Complex.conj_I]
      rw [hconj_b]
      have him_le : ((starRingEnd ℂ) (z.ofLp 0) * z.ofLp 1).re +
          ((starRingEnd ℂ) (z.ofLp 0) * z.ofLp 1).im ≤
          ‖z.ofLp 0‖ ^ 2 + ‖z.ofLp 1‖ ^ 2 := by
        have hre_le : ((starRingEnd ℂ) (z.ofLp 0) * z.ofLp 1).re ≤ ‖z.ofLp 0‖ * ‖z.ofLp 1‖ := by
          calc ((starRingEnd ℂ) (z.ofLp 0) * z.ofLp 1).re
              ≤ ‖(starRingEnd ℂ) (z.ofLp 0) * z.ofLp 1‖ := Complex.re_le_norm _
            _ = ‖z.ofLp 0‖ * ‖z.ofLp 1‖ := by rw [norm_mul, RCLike.norm_conj]
        have him_le' : ((starRingEnd ℂ) (z.ofLp 0) * z.ofLp 1).im ≤ ‖z.ofLp 0‖ * ‖z.ofLp 1‖ := by
          calc ((starRingEnd ℂ) (z.ofLp 0) * z.ofLp 1).im
              ≤ ‖(starRingEnd ℂ) (z.ofLp 0) * z.ofLp 1‖ := Complex.im_le_norm _
            _ = ‖z.ofLp 0‖ * ‖z.ofLp 1‖ := by rw [norm_mul, RCLike.norm_conj]
        nlinarith [sq_nonneg (‖z.ofLp 0‖ - ‖z.ofLp 1‖)]
      have hre' : ((starRingEnd ℂ) (z.ofLp 0) * (z.ofLp 1 * -Complex.I)).re =
          ((starRingEnd ℂ) (z.ofLp 0) * z.ofLp 1).im := by
        have hmul' : (starRingEnd ℂ) (z.ofLp 0) * (z.ofLp 1 * -Complex.I) =
            ((starRingEnd ℂ) (z.ofLp 0) * z.ofLp 1) * (-Complex.I) := by ring
        rw [hmul']
        simp [Complex.mul_re]
      linarith
    linarith

/-- $\Phi = \{(1,0), (0,1), (1,1), (1,i)\}$ does phase retrieval in $\mathbb{C}^2$. -/
theorem example33Frame_doesPhaseRetrieval : DoesPhaseRetrieval ℂ example33Frame := by
  intro z w hzw
  have h0 : ‖z 0‖ = ‖w 0‖ := by
    simpa [inner_example33Frame_zero, RCLike.norm_conj] using hzw 0
  have h1 : ‖z 1‖ = ‖w 1‖ := by
    simpa [inner_example33Frame_one, RCLike.norm_conj] using hzw 1
  have h2 : ‖starRingEnd ℂ (z 0) + starRingEnd ℂ (z 1)‖ ^ 2 =
      ‖starRingEnd ℂ (w 0) + starRingEnd ℂ (w 1)‖ ^ 2 := by
    have := hzw 2
    rw [inner_example33Frame_two, inner_example33Frame_two] at this
    exact congrArg (fun t : ℝ ↦ t ^ 2) this
  have h3 : ‖starRingEnd ℂ (z 0) + starRingEnd ℂ (z 1) * Complex.I‖ ^ 2 =
      ‖starRingEnd ℂ (w 0) + starRingEnd ℂ (w 1) * Complex.I‖ ^ 2 := by
    have := hzw 3
    rw [inner_example33Frame_three, inner_example33Frame_three] at this
    exact congrArg (fun t : ℝ ↦ t ^ 2) this
  have hre : (starRingEnd ℂ (z 0) * z 1).re = (starRingEnd ℂ (w 0) * w 1).re := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_add, Complex.normSq_add] at h2
    simp only [Complex.normSq_conj, starRingEnd_self_apply] at h2
    have h0sq : Complex.normSq (z 0) = Complex.normSq (w 0) := by
      rw [← Complex.sq_norm, ← Complex.sq_norm, h0]
    have h1sq : Complex.normSq (z 1) = Complex.normSq (w 1) := by
      rw [← Complex.sq_norm, ← Complex.sq_norm, h1]
    linarith
  have him : (starRingEnd ℂ (z 0) * z 1).im = (starRingEnd ℂ (w 0) * w 1).im := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_add, Complex.normSq_add] at h3
    simp only [Complex.normSq_conj, Complex.normSq_mul, Complex.normSq_I, mul_one] at h3
    have hconj_z : starRingEnd ℂ (starRingEnd ℂ (z 1) * Complex.I) = z 1 * (-Complex.I) := by
      rw [map_mul, starRingEnd_self_apply, Complex.conj_I]
    have hconj_w : starRingEnd ℂ (starRingEnd ℂ (w 1) * Complex.I) = w 1 * (-Complex.I) := by
      rw [map_mul, starRingEnd_self_apply, Complex.conj_I]
    rw [hconj_z, hconj_w] at h3
    have h0sq : Complex.normSq (z 0) = Complex.normSq (w 0) := by
      rw [← Complex.sq_norm, ← Complex.sq_norm, h0]
    have h1sq : Complex.normSq (z 1) = Complex.normSq (w 1) := by
      rw [← Complex.sq_norm, ← Complex.sq_norm, h1]
    have hmul_z : (starRingEnd ℂ (z 0) * (z 1 * (-Complex.I))).re =
        (starRingEnd ℂ (z 0) * z 1).im := by
      have : starRingEnd ℂ (z 0) * (z 1 * (-Complex.I)) =
          (starRingEnd ℂ (z 0) * z 1) * (-Complex.I) := by ring
      rw [this]; simp [Complex.mul_re]
    have hmul_w : (starRingEnd ℂ (w 0) * (w 1 * (-Complex.I))).re =
        (starRingEnd ℂ (w 0) * w 1).im := by
      have : starRingEnd ℂ (w 0) * (w 1 * (-Complex.I)) =
          (starRingEnd ℂ (w 0) * w 1) * (-Complex.I) := by ring
      rw [this]; simp [Complex.mul_re]
    linarith
  have hprod : starRingEnd ℂ (z 0) * z 1 = starRingEnd ℂ (w 0) * w 1 :=
    Complex.ext hre him
  by_cases hw0 : w 0 = 0
  · have hz0 : z 0 = 0 := norm_eq_zero.mp (by rw [h0, hw0, norm_zero])
    by_cases hw1 : w 1 = 0
    · have hz1 : z 1 = 0 := norm_eq_zero.mp (by rw [h1, hw1, norm_zero])
      refine ⟨1, norm_one, ?_⟩
      ext i
      fin_cases i <;> simp [hz0, hz1, hw0, hw1]
    · refine ⟨z 1 / w 1, ?_, ?_⟩
      · rw [norm_div, h1, div_self (norm_ne_zero_iff.mpr hw1)]
      · ext i
        fin_cases i
        · simp [hz0, hw0]
        · simp [div_mul_cancel₀ _ hw1]
  · let c : ℂ := z 0 / w 0
    have hc : ‖c‖ = 1 := by
      dsimp only [c]
      rw [norm_div, h0, div_self (norm_ne_zero_iff.mpr hw0)]
    refine ⟨c, hc, ?_⟩
    ext i
    fin_cases i
    · simp [c, div_mul_cancel₀ _ hw0]
    · simp only [PiLp.smul_apply, smul_eq_mul]
      have hconj_c : starRingEnd ℂ c * c = 1 := by
        rw [RCLike.conj_mul]
        norm_cast
        rw [hc, one_pow]
        simp
      have hw0_star : starRingEnd ℂ (w 0) ≠ 0 := star_ne_zero.mpr hw0
      have hz0_eq : z 0 = c * w 0 := (div_mul_cancel₀ _ hw0).symm
      have hprod' : starRingEnd ℂ (w 0) * (starRingEnd ℂ c * z 1) =
          starRingEnd ℂ (w 0) * w 1 := by
        calc starRingEnd ℂ (w 0) * (starRingEnd ℂ c * z 1)
            = starRingEnd ℂ (c * w 0) * z 1 := by rw [map_mul]; ring
          _ = starRingEnd ℂ (z 0) * z 1 := by rw [← hz0_eq]
          _ = starRingEnd ℂ (w 0) * w 1 := hprod
      have hsc : starRingEnd ℂ c * z 1 = w 1 := mul_left_cancel₀ hw0_star hprod'
      calc z 1 = (c * starRingEnd ℂ c) * z 1 := by
            rw [mul_comm c, hconj_c, one_mul]
        _ = c * (starRingEnd ℂ c * z 1) := by ring
        _ = c * w 1 := by rw [hsc]

/-- In Example 3.3, for $x = (n, 0)$ and $y = (0, m)$,
$D(\hat{x}, \hat{y}) = \sqrt{n^2 + m^2}$. -/
theorem example33_buresWassersteinDist (n m : ℕ) :
    buresWassersteinDist
      (phaseMk (𝕜 := ℂ) (!₂[(n : ℂ), 0]))
      (phaseMk (!₂[0, (m : ℂ)])) =
      Real.sqrt ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) := by
  rw [buresWassersteinDist_eq_sqrt]
  have hxy : ⟪(!₂[(n : ℂ), 0] : EuclideanSpace ℂ (Fin 2)), !₂[0, (m : ℂ)]⟫_ℂ = 0 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two]
  have hnx : ‖(!₂[(n : ℂ), 0] : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = (n : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp
  have hny : ‖(!₂[0, (m : ℂ)] : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = (m : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp
  rw [hxy, norm_zero, mul_zero, sub_zero, hnx, hny]

/-- In Example 3.3, for $x = (n, 0)$ and $y = (0, m)$,
$d_\Phi(\hat{x}, \hat{y}) = \max(n, m)$. -/
theorem example33_frameQuotientDist (n m : ℕ) :
    frameQuotientDist example33Frame
      (phaseMk (𝕜 := ℂ) (!₂[(n : ℂ), 0]))
      (phaseMk (!₂[0, (m : ℂ)])) =
      max (n : ℝ) (m : ℝ) := by
  rw [frameQuotientDist_eq_iSup_abs_sub]
  have h0 : |‖⟪(!₂[(n : ℂ), 0] : EuclideanSpace ℂ (Fin 2)), example33Frame 0⟫_ℂ‖ -
      ‖⟪(!₂[0, (m : ℂ)] : EuclideanSpace ℂ (Fin 2)), example33Frame 0⟫_ℂ‖| = (n : ℝ) := by
    simp [inner_example33Frame_zero]
  have h1 : |‖⟪(!₂[(n : ℂ), 0] : EuclideanSpace ℂ (Fin 2)), example33Frame 1⟫_ℂ‖ -
      ‖⟪(!₂[0, (m : ℂ)] : EuclideanSpace ℂ (Fin 2)), example33Frame 1⟫_ℂ‖| = (m : ℝ) := by
    simp [inner_example33Frame_one]
  have h2 : |‖⟪(!₂[(n : ℂ), 0] : EuclideanSpace ℂ (Fin 2)), example33Frame 2⟫_ℂ‖ -
      ‖⟪(!₂[0, (m : ℂ)] : EuclideanSpace ℂ (Fin 2)), example33Frame 2⟫_ℂ‖| =
      |(n : ℝ) - (m : ℝ)| := by
    simp [inner_example33Frame_two]
  have h3 : |‖⟪(!₂[(n : ℂ), 0] : EuclideanSpace ℂ (Fin 2)), example33Frame 3⟫_ℂ‖ -
      ‖⟪(!₂[0, (m : ℂ)] : EuclideanSpace ℂ (Fin 2)), example33Frame 3⟫_ℂ‖| =
      |(n : ℝ) - (m : ℝ)| := by
    simp [inner_example33Frame_three]
  apply le_antisymm
  · refine ciSup_le fun j ↦ ?_
    fin_cases j
    · change |‖⟪(!₂[(n : ℂ), 0] : EuclideanSpace ℂ (Fin 2)), example33Frame 0⟫_ℂ‖ -
          ‖⟪(!₂[0, (m : ℂ)] : EuclideanSpace ℂ (Fin 2)), example33Frame 0⟫_ℂ‖| ≤
        max (n : ℝ) (m : ℝ)
      rw [h0]; exact le_max_left _ _
    · change |‖⟪(!₂[(n : ℂ), 0] : EuclideanSpace ℂ (Fin 2)), example33Frame 1⟫_ℂ‖ -
          ‖⟪(!₂[0, (m : ℂ)] : EuclideanSpace ℂ (Fin 2)), example33Frame 1⟫_ℂ‖| ≤
        max (n : ℝ) (m : ℝ)
      rw [h1]; exact le_max_right _ _
    · change |‖⟪(!₂[(n : ℂ), 0] : EuclideanSpace ℂ (Fin 2)), example33Frame 2⟫_ℂ‖ -
          ‖⟪(!₂[0, (m : ℂ)] : EuclideanSpace ℂ (Fin 2)), example33Frame 2⟫_ℂ‖| ≤
        max (n : ℝ) (m : ℝ)
      rw [h2, abs_sub_le_iff]
      constructor <;> linarith [le_max_left (n : ℝ) (m : ℝ), le_max_right (n : ℝ) (m : ℝ),
        (Nat.cast_nonneg n : (0 : ℝ) ≤ n), (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    · change |‖⟪(!₂[(n : ℂ), 0] : EuclideanSpace ℂ (Fin 2)), example33Frame 3⟫_ℂ‖ -
          ‖⟪(!₂[0, (m : ℂ)] : EuclideanSpace ℂ (Fin 2)), example33Frame 3⟫_ℂ‖| ≤
        max (n : ℝ) (m : ℝ)
      rw [h3, abs_sub_le_iff]
      constructor <;> linarith [le_max_left (n : ℝ) (m : ℝ), le_max_right (n : ℝ) (m : ℝ),
        (Nat.cast_nonneg n : (0 : ℝ) ≤ n), (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  · let f : Fin 4 → ℝ := fun j ↦
      |‖⟪(!₂[(n : ℂ), 0] : EuclideanSpace ℂ (Fin 2)), example33Frame j⟫_ℂ‖ -
        ‖⟪(!₂[0, (m : ℂ)] : EuclideanSpace ℂ (Fin 2)), example33Frame j⟫_ℂ‖|
    change max (n : ℝ) (m : ℝ) ≤ ⨆ j, f j
    apply max_le
    · rw [← h0]; exact le_ciSup (Set.finite_range f).bddAbove (0 : Fin 4)
    · rw [← h1]; exact le_ciSup (Set.finite_range f).bddAbove (1 : Fin 4)

/-- In Example 3.3, $D^2(\hat{x}, \hat{y}) \le 2\, d_\Phi^2(\hat{x}, \hat{y})$. -/
theorem example33_buresWassersteinDist_sq_le (n m : ℕ) :
    buresWassersteinDist
      (phaseMk (𝕜 := ℂ) (!₂[(n : ℂ), 0]))
      (phaseMk (!₂[0, (m : ℂ)])) ^ 2 ≤
      2 * frameQuotientDist example33Frame
        (phaseMk (𝕜 := ℂ) (!₂[(n : ℂ), 0]))
        (phaseMk (!₂[0, (m : ℂ)])) ^ 2 := by
  rw [example33_buresWassersteinDist, example33_frameQuotientDist,
    Real.sq_sqrt (by positivity)]
  have hn : (n : ℝ) ≤ max (n : ℝ) (m : ℝ) := le_max_left _ _
  have hm : (m : ℝ) ≤ max (n : ℝ) (m : ℝ) := le_max_right _ _
  have hmax_nonneg : 0 ≤ max (n : ℝ) (m : ℝ) := le_max_of_le_left (Nat.cast_nonneg n)
  nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]

/-- In Example 3.3, for $x = (n, 0)$ and $y = (0, m)$,
$\mathfrak{D}(\hat{x}, \hat{y}) = \max(n, m) = d_\Phi(\hat{x}, \hat{y})$. -/
theorem example33_uniformFrameQuotientDist (n m : ℕ) :
    uniformFrameQuotientDist example33Frame
      (phaseMk (𝕜 := ℂ) (!₂[(n : ℂ), 0]))
      (phaseMk (!₂[0, (m : ℂ)])) =
      max (n : ℝ) (m : ℝ) := by
  obtain ⟨M, _, hM⟩ := example33Frame_isFrame.toIsBesselSequence.exists_norm_le
  apply le_antisymm
  · rw [uniformFrameQuotientDist_mk]
    let c₀ : ℂ := Complex.exp (↑(Real.pi / 4) * Complex.I)
    have hc₀ : ‖c₀‖ = 1 := Complex.norm_exp_ofReal_mul_I (Real.pi / 4)
    refine (csInf_le
      (s := Set.range fun c : UnitScalar ℂ ↦
        ⨆ j : Fin 4, ‖⟪(!₂[(n : ℂ), 0] : EuclideanSpace ℂ (Fin 2)) - (c : ℂ) • !₂[0, (m : ℂ)],
          example33Frame j⟫_ℂ‖)
      ⟨0, by rintro _ ⟨c, rfl⟩; exact Real.iSup_nonneg fun _ ↦ norm_nonneg _⟩
      ⟨⟨c₀, mem_sphere_zero_iff_norm.mpr hc₀⟩, rfl⟩).trans ?_
    refine ciSup_le fun j ↦ ?_
    have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hmax_nonneg : 0 ≤ max (n : ℝ) (m : ℝ) := le_max_of_le_left hn_nonneg
    have hnm_le : (n : ℝ) ^ 2 + (m : ℝ) ^ 2 - (n : ℝ) * (m : ℝ) ≤ max (n : ℝ) (m : ℝ) ^ 2 := by
      rcases le_total (n : ℝ) (m : ℝ) with hle | hge
      · rw [max_eq_right hle]; nlinarith
      · rw [max_eq_left hge]; nlinarith
    have hsin_eq : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
    have hcos_eq : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
    have hsqrt2 : 1 ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    fin_cases j
    · change ‖⟪(!₂[(n : ℂ), 0] : EuclideanSpace ℂ (Fin 2)) - c₀ • !₂[0, (m : ℂ)],
          example33Frame 0⟫_ℂ‖ ≤ max (n : ℝ) (m : ℝ)
      simp only [inner_example33Frame_zero, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, mul_zero, sub_zero, RCLike.norm_conj, Complex.norm_natCast]
      exact le_max_left _ _
    · change ‖⟪(!₂[(n : ℂ), 0] : EuclideanSpace ℂ (Fin 2)) - c₀ • !₂[0, (m : ℂ)],
          example33Frame 1⟫_ℂ‖ ≤ max (n : ℝ) (m : ℝ)
      simp only [inner_example33Frame_one, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_one, Matrix.cons_val_zero, RCLike.norm_conj,
        norm_mul, hc₀, one_mul, Complex.norm_natCast, zero_sub, norm_neg]
      exact le_max_right (n : ℝ) (m : ℝ)
    · change ‖⟪(!₂[(n : ℂ), 0] : EuclideanSpace ℂ (Fin 2)) - c₀ • !₂[0, (m : ℂ)],
          example33Frame 2⟫_ℂ‖ ≤ max (n : ℝ) (m : ℝ)
      apply le_of_sq_le_sq _ hmax_nonneg
      simp only [inner_example33Frame_two, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero, zero_sub]
      rw [Complex.sq_norm, Complex.normSq_add]
      simp only [← Complex.sq_norm, starRingEnd_self_apply, norm_neg, norm_mul, RCLike.norm_conj,
        Complex.norm_natCast, hc₀, one_mul]
      have hre2 : (starRingEnd ℂ (n : ℂ) * (-(c₀ * (m : ℂ)))).re =
          -(n : ℝ) * (m : ℝ) * (Real.sqrt 2 / 2) := by
        have hc₀_re : c₀.re = Real.sqrt 2 / 2 := by
          dsimp only [c₀]; rw [Complex.exp_ofReal_mul_I_re, hcos_eq]
        simp [Complex.mul_re, hc₀_re]
        ring
      rw [hre2]
      nlinarith [mul_nonneg hn_nonneg hm_nonneg]
    · change ‖⟪(!₂[(n : ℂ), 0] : EuclideanSpace ℂ (Fin 2)) - c₀ • !₂[0, (m : ℂ)],
          example33Frame 3⟫_ℂ‖ ≤ max (n : ℝ) (m : ℝ)
      apply le_of_sq_le_sq _ hmax_nonneg
      simp only [inner_example33Frame_three, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero, zero_sub]
      rw [Complex.sq_norm, Complex.normSq_add]
      simp only [← Complex.sq_norm, norm_neg, norm_mul, Complex.norm_I,
        RCLike.norm_conj, Complex.norm_natCast, hc₀, one_mul, mul_one]
      have hre3 : (starRingEnd ℂ (n : ℂ) *
          starRingEnd ℂ (starRingEnd ℂ (-(c₀ * (m : ℂ))) * Complex.I)).re =
          -(n : ℝ) * (m : ℝ) * (Real.sqrt 2 / 2) := by
        rw [map_mul, starRingEnd_self_apply, Complex.conj_I]
        have hc₀_im : c₀.im = Real.sqrt 2 / 2 := by
          dsimp only [c₀]; rw [Complex.exp_ofReal_mul_I_im, hsin_eq]
        simp [Complex.mul_re, hc₀_im]
        ring
      rw [hre3]
      nlinarith [mul_nonneg hn_nonneg hm_nonneg]
  · rw [← example33_frameQuotientDist]
    exact frameQuotientDist_le_uniformFrameQuotientDist hM _ _

end Example33

/-! ### Theorem 3.4: Completeness in finite dimensions -/

section CompletenessFiniteDim

variable {𝕜 : Type*} {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Theorem 3.4: If $\Phi = \{\phi_i\}_{i \in I_m}$ is a phase retrieval
frame for a finite-dimensional Hilbert space $\mathcal{H}_n$, then $(\hat{\mathcal{H}}_n, d_\Phi)$
is a complete metric space. -/
theorem completeSpace_frameQuotientDist_of_finiteDimensional
    [FiniteDimensional 𝕜 H]
    {m : ℕ} {Φ : Fin m → H} {A B : ℝ}
    (hframe : IsFrame 𝕜 Φ A B) (hPR : DoesPhaseRetrieval 𝕜 Φ) :
    let msp : MetricSpace (PhaseQuotient 𝕜 H) :=
      frameQuotientMetricSpace hframe.toIsBesselSequence.norm_le_sqrt hPR
    @CompleteSpace (PhaseQuotient 𝕜 H) msp.toUniformSpace := by
  let msp : MetricSpace (PhaseQuotient 𝕜 H) :=
    frameQuotientMetricSpace hframe.toIsBesselSequence.norm_le_sqrt hPR
  let : MetricSpace (PhaseQuotient 𝕜 H) := msp
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  choose x hx using fun k : ℕ ↦ phaseMk_surjective (𝕜 := 𝕜) (H := H) (u k)
  have hM := hframe.toIsBesselSequence.norm_le_sqrt
  have hmod_cauchy : ∀ j : Fin m, CauchySeq (fun k : ℕ ↦ ‖⟪x k, Φ j⟫_𝕜‖) := by
    intro j
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun a ha b hb ↦ ?_⟩
    rw [Real.dist_eq]
    have hle := abs_phaseModulus_sub_le_frameQuotientDist hM (u a) (u b) j
    rw [← hx a, ← hx b, phaseModulus_mk, phaseModulus_mk] at hle
    have hN_ab : frameQuotientDist Φ (u a) (u b) < ε := hN a ha b hb
    rw [← hx a, ← hx b] at hN_ab
    exact hle.trans_lt hN_ab
  choose a ha using fun j : Fin m ↦ cauchySeq_tendsto_of_complete (hmod_cauchy j)
  have hex_phase : ∀ (k : ℕ) (j : Fin m),
      ∃ w : UnitScalar 𝕜, ⟪x k, Φ j⟫_𝕜 = (‖⟪x k, Φ j⟫_𝕜‖ : 𝕜) * (w : 𝕜) := by
    intro k j
    by_cases h0 : ⟪x k, Φ j⟫_𝕜 = 0
    · exact ⟨1, by simp [h0]⟩
    · have hpos : 0 < ‖⟪x k, Φ j⟫_𝕜‖ := norm_pos_iff.mpr h0
      let w : 𝕜 := ⟪x k, Φ j⟫_𝕜 / (‖⟪x k, Φ j⟫_𝕜‖ : 𝕜)
      have hw : ‖w‖ = 1 := by
        dsimp only [w]
        rw [norm_div, RCLike.norm_ofReal, abs_of_pos hpos, div_self hpos.ne']
      refine ⟨⟨w, mem_sphere_zero_iff_norm.mpr hw⟩, ?_⟩
      dsimp only [w]
      have hne : (‖⟪x k, Φ j⟫_𝕜‖ : 𝕜) ≠ 0 := (RCLike.ofReal_ne_zero).mpr hpos.ne'
      rw [mul_div_cancel₀ _ hne]
  choose w hw using hex_phase
  obtain ⟨wlim, _, φ, hφ_mono, hφ_lim⟩ :=
    isCompact_univ.tendsto_subseq (x := fun k : ℕ ↦ fun j : Fin m ↦ w k j)
      (fun _ ↦ Set.mem_univ _)
  let T : H →ₗ[𝕜] (Fin m → 𝕜) :=
    { toFun := fun v j ↦ ⟪Φ j, v⟫_𝕜
      map_add' := fun v₁ v₂ ↦ by ext j; exact inner_add_right (Φ j) v₁ v₂
      map_smul' := fun r v ↦ by
        ext j
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        exact inner_smul_right (Φ j) v r }
  let y_target : Fin m → 𝕜 := fun j ↦ starRingEnd 𝕜 ((a j : 𝕜) * (wlim j : 𝕜))
  have hT_tendsto : Tendsto (fun n : ℕ ↦ T (x (φ n))) atTop (nhds y_target) := by
    rw [tendsto_pi_nhds]
    intro j
    have ha_sub : Tendsto (fun n : ℕ ↦ ((‖⟪x (φ n), Φ j⟫_𝕜‖ : ℝ) : 𝕜)) atTop
        (nhds ((a j : ℝ) : 𝕜)) :=
      (RCLike.continuous_ofReal.tendsto (a j)).comp ((ha j).comp hφ_mono.tendsto_atTop)
    have hw_sub : Tendsto (fun n : ℕ ↦ ((w (φ n) j : UnitScalar 𝕜) : 𝕜)) atTop
        (nhds ((wlim j : UnitScalar 𝕜) : 𝕜)) :=
      (continuous_subtype_val.tendsto (wlim j)).comp ((tendsto_pi_nhds.mp hφ_lim) j)
    have hprod_sub : Tendsto
        (fun n : ℕ ↦ starRingEnd 𝕜 (((‖⟪x (φ n), Φ j⟫_𝕜‖ : ℝ) : 𝕜) * (w (φ n) j : 𝕜)))
        atTop (nhds (y_target j)) :=
      (RCLike.continuous_conj.tendsto _).comp (ha_sub.mul hw_sub)
    refine hprod_sub.congr fun n ↦ ?_
    dsimp only [T, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← hw (φ n) j, inner_conj_symm]
  have hy_mem : y_target ∈ LinearMap.range T :=
    (LinearMap.range T).isClosed_of_finiteDimensional.mem_of_tendsto hT_tendsto
      (Eventually.of_forall fun n ↦ ⟨x (φ n), rfl⟩)
  obtain ⟨x_lim, hx_lim⟩ := hy_mem
  refine ⟨phaseMk x_lim, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have ha_lim : ∀ j : Fin m, ‖⟪x_lim, Φ j⟫_𝕜‖ = a j := by
    intro j
    have hj : ⟪Φ j, x_lim⟫_𝕜 = y_target j := congrFun hx_lim j
    rw [← inner_conj_symm, hj]
    dsimp only [y_target]
    rw [starRingEnd_self_apply, norm_mul, RCLike.norm_ofReal,
      abs_of_nonneg (ge_of_tendsto' (ha j) fun _ ↦ norm_nonneg _), unitScalar_norm, mul_one]
  have hfin : ∀ j : Fin m, ∃ N : ℕ, ∀ n ≥ N, |‖⟪x n, Φ j⟫_𝕜‖ - a j| < ε := by
    intro j
    have := Metric.tendsto_atTop.mp (ha j) ε hε
    simpa only [Real.dist_eq] using this
  choose N hN using hfin
  refine ⟨Finset.univ.sup N, fun n hn ↦ ?_⟩
  change frameQuotientDist Φ (u n) (phaseMk x_lim) < ε
  rw [← hx n, frameQuotientDist_eq_iSup_abs_sub]
  by_cases hm0 : m = 0
  · subst hm0
    rw [Real.iSup_of_isEmpty]
    exact hε
  · have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm0⟩⟩
    simp_rw [ha_lim]
    obtain ⟨j₀, hj₀⟩ := Finite.exists_max (fun j : Fin m ↦ |‖⟪x n, Φ j⟫_𝕜‖ - a j|)
    exact (ciSup_le hj₀).trans_lt (hN j₀ n ((Finset.le_sup (Finset.mem_univ j₀)).trans hn))

end CompletenessFiniteDim

/-! ### Example 3.5: Incompleteness in $\ell^2(\mathbb{N})$ -/

section IncompletenessInfiniteDim

variable (𝕜 : Type*) [RCLike 𝕜]

/-- The canonical orthonormal basis $\{e_j\}_{j \in \mathbb{N}}$ in
$\ell^2(\mathbb{N}, \mathbb{K})$. -/
noncomputable def stdBasisL2 (j : ℕ) : lp (fun _ : ℕ ↦ 𝕜) 2 :=
  lp.single 2 j 1

@[simp]
theorem stdBasisL2_apply (j k : ℕ) :
    stdBasisL2 𝕜 j k = if k = j then 1 else 0 := by
  classical
  simp [stdBasisL2, lp.single_apply, Pi.single_apply]

theorem inner_stdBasisL2 (f : lp (fun _ : ℕ ↦ 𝕜) 2) (j : ℕ) :
    ⟪f, stdBasisL2 𝕜 j⟫_𝕜 = starRingEnd 𝕜 (f j) := by
  change (∑' k : ℕ, ⟪f k, stdBasisL2 𝕜 j k⟫_𝕜) = starRingEnd 𝕜 (f j)
  have hsingle : ∀ k : ℕ, ⟪f k, stdBasisL2 𝕜 j k⟫_𝕜 =
      if k = j then starRingEnd 𝕜 (f j) else 0 := by
    intro k
    by_cases hkj : k = j
    · subst hkj
      simp [stdBasisL2_apply, RCLike.inner_apply]
    · simp [stdBasisL2_apply, hkj]
  simp_rw [hsingle]
  rw [tsum_eq_single j (fun k hkj ↦ by simp [hkj])]
  simp

theorem norm_stdBasisL2 (j : ℕ) : ‖stdBasisL2 𝕜 j‖ = 1 := by
  simp [stdBasisL2, lp.norm_single]

/-- The partial sum sequence $x_n = \sum_{k=0}^{n-1} \frac{1}{\sqrt{k+1}} e_k$ in
$\ell^2(\mathbb{N}, \mathbb{K})$. -/
noncomputable def incompleteSeqL2 (n : ℕ) : lp (fun _ : ℕ ↦ 𝕜) 2 :=
  ∑ k ∈ Finset.range n, ((1 / Real.sqrt (k + 1) : ℝ) : 𝕜) • stdBasisL2 𝕜 k

theorem incompleteSeqL2_apply (n j : ℕ) :
    incompleteSeqL2 𝕜 n j = if j < n then ((1 / Real.sqrt (j + 1) : ℝ) : 𝕜) else 0 := by
  simp only [incompleteSeqL2, lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply,
    stdBasisL2_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hjn : j < n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hjn h), Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      exact ite_eq_right_iff.mpr (fun h ↦ absurd h (Ne.symm hkj))
    · intro hnot
      exact absurd (Finset.mem_range.mpr hjn) hnot
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjn)]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkn : k < n := Finset.mem_range.mp hk
    exact ite_eq_right_iff.mpr (fun h ↦ by omega)

/-- Example 3.5: For the orthonormal basis $\Phi = \{e_j\}_{j \in \mathbb{N}}$ of
$\ell^2(\mathbb{N}, \mathbb{K})$, the sequence $\{\hat{x}_n\}$ with
$x_n = \sum_{k=0}^{n-1} \frac{1}{\sqrt{k+1}} e_k$ is $d_\Phi$-Cauchy with
$d_\Phi(\hat{x}_n, \hat{x}_m) = \frac{1}{\sqrt{\min(n, m) + 1}}$ for $n \ne m$, yet fails to
converge to any point of $\hat{\ell}^2(\mathbb{N}, \mathbb{K})$. -/
theorem incompleteSeqL2_dist_eq {n m : ℕ} (hnm : n ≠ m) :
    frameQuotientDist (stdBasisL2 𝕜)
      (phaseMk (𝕜 := 𝕜) (incompleteSeqL2 𝕜 n))
      (phaseMk (incompleteSeqL2 𝕜 m)) =
      1 / Real.sqrt ((min n m : ℕ) + 1) := by
  rw [frameQuotientDist_eq_iSup_abs_sub]
  have hterm : ∀ j : ℕ,
      |‖⟪incompleteSeqL2 𝕜 n, stdBasisL2 𝕜 j⟫_𝕜‖ -
        ‖⟪incompleteSeqL2 𝕜 m, stdBasisL2 𝕜 j⟫_𝕜‖| =
      if min n m ≤ j ∧ j < max n m then 1 / Real.sqrt ((j : ℝ) + 1) else 0 := by
    intro j
    rw [inner_stdBasisL2, inner_stdBasisL2, RCLike.norm_conj, RCLike.norm_conj,
      incompleteSeqL2_apply, incompleteSeqL2_apply]
    by_cases h1 : j < n <;> by_cases h2 : j < m
    · have hnot : ¬ (min n m ≤ j ∧ j < max n m) := by omega
      simp [h1, h2]
    · have hyes : min n m ≤ j ∧ j < max n m := by omega
      simp [h1, h2, hyes]
    · have hyes : min n m ≤ j ∧ j < max n m := by omega
      simp [h1, h2, hyes]
    · have hnot : ¬ (min n m ≤ j ∧ j < max n m) := by omega
      simp [h1, h2]
  simp_rw [hterm]
  have hbdd : BddAbove (Set.range fun j : ℕ ↦
      if min n m ≤ j ∧ j < max n m then 1 / Real.sqrt ((j : ℝ) + 1) else 0) := by
    refine ⟨1 / Real.sqrt ((min n m : ℕ) + 1), ?_⟩
    rintro _ ⟨j, rfl⟩
    dsimp only
    by_cases h : min n m ≤ j ∧ j < max n m
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
      refine one_div_le_one_div_of_le (by positivity) ?_
      apply Real.sqrt_le_sqrt
      exact_mod_cast Nat.succ_le_succ h.1
    · rw [ite_eq_right_iff.mpr (fun hy ↦ absurd hy h)]
      positivity
  apply le_antisymm
  · refine ciSup_le fun j ↦ ?_
    by_cases h : min n m ≤ j ∧ j < max n m
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
      refine one_div_le_one_div_of_le (by positivity) ?_
      apply Real.sqrt_le_sqrt
      exact_mod_cast Nat.succ_le_succ h.1
    · rw [ite_eq_right_iff.mpr (fun hy ↦ absurd hy h)]
      positivity
  · have hmin_lt_max : min n m < max n m := by omega
    have hmem : min n m ≤ min n m ∧ min n m < max n m := ⟨le_rfl, hmin_lt_max⟩
    have hval : (if min n m ≤ min n m ∧ min n m < max n m then 1 / Real.sqrt ((min n m : ℕ) + 1)
        else 0) = 1 / Real.sqrt ((min n m : ℕ) + 1) := by
      simp [hmem]
    rw [← hval]
    exact le_ciSup hbdd (min n m)

theorem not_completeSpace_frameQuotientDist_l2 :
    let pmsp : PseudoMetricSpace (PhaseQuotient 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) :=
      frameQuotientPseudoMetricSpace (Φ := stdBasisL2 𝕜) (M := 1)
        (fun j ↦ (norm_stdBasisL2 𝕜 j).le)
    (let : PseudoMetricSpace (PhaseQuotient 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) := pmsp
     CauchySeq (fun n : ℕ ↦ phaseMk (𝕜 := 𝕜) (incompleteSeqL2 𝕜 n))) ∧
      ¬ ∃ p : PhaseQuotient 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2),
        @Tendsto ℕ (PhaseQuotient 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2))
          (fun n : ℕ ↦ phaseMk (𝕜 := 𝕜) (incompleteSeqL2 𝕜 n)) atTop
          (@nhds _ pmsp.toUniformSpace.toTopologicalSpace p) := by
  let pmsp : PseudoMetricSpace (PhaseQuotient 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) :=
    frameQuotientPseudoMetricSpace (Φ := stdBasisL2 𝕜) (M := 1)
      (fun j ↦ (norm_stdBasisL2 𝕜 j).le)
  have hM : ∀ j : ℕ, ‖stdBasisL2 𝕜 j‖ ≤ (1 : ℝ) := fun j ↦ (norm_stdBasisL2 𝕜 j).le
  refine ⟨?_, ?_⟩
  · let : PseudoMetricSpace (PhaseQuotient 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) := pmsp
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε ^ 2)
    refine ⟨N, fun a ha b hb ↦ ?_⟩
    by_cases hab : a = b
    · subst hab; simpa using hε
    · change frameQuotientDist (stdBasisL2 𝕜)
        (phaseMk (𝕜 := 𝕜) (incompleteSeqL2 𝕜 a))
        (phaseMk (𝕜 := 𝕜) (incompleteSeqL2 𝕜 b)) < ε
      rw [incompleteSeqL2_dist_eq 𝕜 hab]
      have hmin : N ≤ min a b := le_min ha hb
      have hpos : 0 < Real.sqrt ((min a b : ℕ) + 1) := by positivity
      rw [div_lt_iff₀ hpos]
      apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hN_lt : 1 / ε ^ 2 < ((min a b : ℕ) : ℝ) + 1 := by
        have : (N : ℝ) ≤ ((min a b : ℕ) : ℝ) := Nat.cast_le.mpr hmin
        linarith
      rw [div_lt_iff₀ (sq_pos_of_pos hε)] at hN_lt
      nlinarith
  · rintro ⟨p, hp⟩
    revert hp
    refine Quotient.inductionOn p fun x hp ↦ ?_
    have hp_dist : Tendsto
        (fun n : ℕ ↦ frameQuotientDist (stdBasisL2 𝕜)
          (phaseMk (𝕜 := 𝕜) (incompleteSeqL2 𝕜 n)) (phaseMk (𝕜 := 𝕜) x))
        atTop (nhds 0) := by
      change Tendsto (fun n : ℕ ↦ @dist _ pmsp.toDist
          (phaseMk (𝕜 := 𝕜) (incompleteSeqL2 𝕜 n)) (phaseMk (𝕜 := 𝕜) x)) atTop (nhds 0)
      exact (@tendsto_iff_dist_tendsto_zero _ _ pmsp _ _ _).mp hp
    have hcoord : ∀ j : ℕ, ‖x j‖ ^ 2 = 1 / ((j : ℝ) + 1) := by
      intro j
      have htend_j : Tendsto
          (fun n : ℕ ↦ |phaseModulus (stdBasisL2 𝕜 j)
            (phaseMk (𝕜 := 𝕜) (incompleteSeqL2 𝕜 n)) -
            phaseModulus (stdBasisL2 𝕜 j) (phaseMk (𝕜 := 𝕜) x)|)
          atTop (nhds 0) :=
        squeeze_zero (fun _ ↦ abs_nonneg _)
          (fun n ↦ abs_phaseModulus_sub_le_frameQuotientDist hM _ _ j) hp_dist
      have hlim_j : Tendsto
          (fun n : ℕ ↦ ‖⟪incompleteSeqL2 𝕜 n, stdBasisL2 𝕜 j⟫_𝕜‖)
          atTop (nhds ‖⟪x, stdBasisL2 𝕜 j⟫_𝕜‖) :=
        tendsto_iff_norm_sub_tendsto_zero.mpr
          (by simpa [Real.norm_eq_abs, phaseModulus_mk] using htend_j)
      have hevent : ∀ᶠ n : ℕ in atTop,
          ‖⟪incompleteSeqL2 𝕜 n, stdBasisL2 𝕜 j⟫_𝕜‖ = 1 / Real.sqrt ((j : ℝ) + 1) := by
        rw [eventually_atTop]
        refine ⟨j + 1, fun n hn ↦ ?_⟩
        rw [inner_stdBasisL2, RCLike.norm_conj, incompleteSeqL2_apply,
          ite_eq_left_iff.mpr (fun hnot ↦ absurd (Nat.lt_of_succ_le hn) hnot),
          RCLike.norm_ofReal, abs_of_pos (one_div_pos.mpr (Real.sqrt_pos.mpr (by positivity)))]
      have heq : ‖⟪x, stdBasisL2 𝕜 j⟫_𝕜‖ = 1 / Real.sqrt ((j : ℝ) + 1) :=
        tendsto_nhds_unique (hlim_j.congr' hevent) tendsto_const_nhds
      rw [inner_stdBasisL2, RCLike.norm_conj] at heq
      calc ‖x j‖ ^ 2 = (1 / Real.sqrt ((j : ℝ) + 1)) ^ 2 := by rw [heq]
        _ = 1 / ((j : ℝ) + 1) := by
            rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    have hsum_x : Summable (fun j : ℕ ↦ ‖x j‖ ^ 2) := by
      have hmem := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp x)
      simpa using hmem
    simp_rw [hcoord] at hsum_x
    have hnot : ¬ Summable (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 1)) := by
      intro hs
      have hs' : Summable (fun n : ℕ ↦ ((n : ℝ))⁻¹) := by
        rw [← summable_nat_add_iff 1]
        simpa [one_div] using hs
      exact Real.not_summable_natCast_inv hs'
    exact hnot hsum_x

end IncompletenessInfiniteDim

end Papers.arxiv_2408_05317
