module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Sluchak, "Estimations of Fourier
   Coefficients For Controlled Distortion of a Periodic Function", arXiv:2412.10376 (v1),
   https://arxiv.org/abs/2412.10376v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.EndpointCorrection.Basic
public import PaperLib.Order.Interval.Subdivision
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Measure
import Papers.arxiv_2412_10376.TrigonometricBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Chebyshev First-Kind Expansion Bounds and General Orthogonal Basis Estimate

This module formalizes the Chebyshev polynomial (first kind) Fourier coefficient representation,
trigonometric substitution `x = cos θ`, alternating quarter-wave decomposition, total variation
invariance `V_0^π(f ∘ cos) = V_{-1}^1(f)`, the Chebyshev coefficient bound
`|a_j(f)| ≤ 2 V_{-1}^1(f) / (π j)`, and the general weighted orthogonal basis variation bound
`|a_j| ≤ V^{ort}(f) / (j ‖N‖²)` for systems admitting the alternating-subinterval decomposition.

## Main declarations

- `Papers.arxiv_2412_10376.chebyshevCosCoeff`: `j`-th Chebyshev first-kind expansion
  coefficient `a_j(f) = (2 / π) ∫ f(x) T_j(x) dμ_T(x)`.
- `Papers.arxiv_2412_10376.chebyshevCosCoeff_eq_intervalIntegral`: explicit weighted interval
  integral formula `(2 / π) ∫_{-1}^1 f(x) cos(j arccos x) / √(1 - x²) dx`.
- `Papers.arxiv_2412_10376.chebyshevCosCoeff_eq_integral_cos`: trigonometric substitution
  formula `a_j(f) = (2 / π) ∫_0^π f(cos θ) cos(j θ) dθ`.
- `Papers.arxiv_2412_10376.exists_chebyshevCosCoeff_eq_sum_sign`: alternating-sign sum
  representation over `2j` subintervals `[π k / (2j), π (k + 1) / (2j)]`.
- `Papers.arxiv_2412_10376.exists_abs_chebyshevCosCoeff_le_sum_abs_diff`: paired-difference
  upper bound over `j` subintervals `[π m / j, π (m + 1) / j]`.
- `Papers.arxiv_2412_10376.eVariationOn_comp_cos_Icc_zero_pi`: invariance of total variation
  `eVariationOn (f ∘ Real.cos) (Icc 0 π) = eVariationOn f (Icc (-1) 1)`.
- `Papers.arxiv_2412_10376.abs_chebyshevCosCoeff_le_two_mul_eVariationOn_div`: total variation
  bound `|a_j(f)| ≤ 2 V_{-1}^1(f) / (π j)`.
- `Papers.arxiv_2412_10376.abs_orthogonalCoeff_le_eVariationOn_div`: general weighted orthogonal
  basis estimate `|a_j| ≤ V_a^b(f) / (j ‖N‖²)` with `‖N‖² = ∫_a^b φ(x)^2 w(x) dx` for
  alternating-half-wave systems, specialized to Chebyshev (`‖N‖² = π / 2` in
  `abs_chebyshevCosCoeff_via_orthogonal`) and trigonometric (`‖N‖² = π` in
  `abs_realFourierCosCoeff_via_orthogonal`) systems.
- `Papers.arxiv_2412_10376.not_abs_orthogonalCoeff_le_eVariationOn_div_of_rescaled`: explicit
  rescaling counterexample `φ(x) = 2 cos x`, `f(x) = cos x` showing why Eq. (19) requires a
  cell-mass normalization bound.

## Source correspondence

Formalizes equations `(13)`--`(19)` from `FourierEstimate0.tex`
(`arXiv:2412.10376v1`, lines 216--282).

## Formalization Notes

- Unrestricted Eq. (19) (`|a_j| ≤ V^{ort}(f) / (j ‖N‖²)`) is not invariant under basis rescaling
  `φ ↦ c φ` (`a_j` scales by `1 / c` whereas `1 / ‖N‖²` scales by `1 / c²`), as proved by
  `not_abs_orthogonalCoeff_le_eVariationOn_div_of_rescaled`. Accordingly,
  `abs_orthogonalCoeff_le_eVariationOn_div` couples `‖N‖² = ∫_a^b φ(x)^2 w(x) dx > 0` and
  formalizes the paper's proof-path `(2)→(6)` condition via a `2m`-cell subdivision on which
  `φ · w` has constant sign on each cell (`h_sign`), zero integral on each consecutive cell pair
  (`h_cancel`), and cell integral magnitude at most `1 / j` (`h_cell_le`).
-/

public section

namespace Papers.arxiv_2412_10376

open MeasureTheory Set
open scoped Interval

/-- The `j`-th Fourier--Chebyshev expansion coefficient of `f : ℝ → ℝ` with respect to the
Chebyshev polynomials of the first kind `T_j` and orthogonality measure `measureT` on `[-1, 1]`. -/
@[expose] noncomputable def chebyshevCosCoeff (f : ℝ → ℝ) (j : ℕ) : ℝ :=
  (2 / Real.pi) * ∫ x, f x * (Polynomial.Chebyshev.T ℝ j).eval x ∂Polynomial.Chebyshev.measureT

lemma chebyshevCosCoeff_def (f : ℝ → ℝ) (j : ℕ) :
    chebyshevCosCoeff f j =
      (2 / Real.pi) *
        ∫ x, f x * (Polynomial.Chebyshev.T ℝ j).eval x ∂Polynomial.Chebyshev.measureT := rfl

/-- Explicit weighted interval integral expression for the `j`-th Chebyshev first-kind
coefficient: `a_j(f) = (2 / π) ∫_{-1}^1 f(x) cos(j arccos x) / √(1 - x²) dx`. -/
theorem chebyshevCosCoeff_eq_intervalIntegral (f : ℝ → ℝ) (j : ℕ) :
    chebyshevCosCoeff f j =
      (2 / Real.pi) *
        ∫ x in (-1 : ℝ)..(1 : ℝ),
          f x * Real.cos ((j : ℝ) * Real.arccos x) / Real.sqrt (1 - x ^ 2) := by
  rw [chebyshevCosCoeff_def, Polynomial.Chebyshev.integral_measureT]
  congr 1
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le (by norm_num)] at hx
  have hT : (Polynomial.Chebyshev.T ℝ j).eval x = Real.cos ((j : ℝ) * Real.arccos x) := by
    calc
      (Polynomial.Chebyshev.T ℝ j).eval x =
          (Polynomial.Chebyshev.T ℝ j).eval (Real.cos (Real.arccos x)) := by
        rw [Real.cos_arccos hx.1 hx.2]
      _ = Real.cos ((j : ℝ) * Real.arccos x) := by
        simp
  rw [hT, div_eq_mul_inv, Real.sqrt_inv]

/-- Trigonometric substitution `x = cos θ` for the `j`-th Chebyshev first-kind coefficient:
`a_j(f) = (2 / π) ∫_0^π f(cos θ) cos(j θ) dθ`. -/
theorem chebyshevCosCoeff_eq_integral_cos (f : ℝ → ℝ) (j : ℕ) :
    chebyshevCosCoeff f j =
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ) * Real.cos ((j : ℝ) * θ) := by
  rw [chebyshevCosCoeff_def, Polynomial.Chebyshev.integral_measureT_eq_integral_cos]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hT : (Polynomial.Chebyshev.T ℝ j).eval (Real.cos θ) = Real.cos ((j : ℝ) * θ) := by
    simp
  rw [hT]

private noncomputable def chebQuarterNode (j k : ℕ) : ℝ :=
  Real.pi * (k : ℝ) / (2 * (j : ℝ))

private lemma chebQuarterNode_zero (j : ℕ) : chebQuarterNode j 0 = 0 := by
  simp [chebQuarterNode]

private lemma chebQuarterNode_two_mul {j : ℕ} (hj : j ≠ 0) :
    chebQuarterNode j (2 * j) = Real.pi := by
  have hjr : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj
  simp only [chebQuarterNode, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

private lemma chebQuarterNode_le_succ (j k : ℕ) :
    chebQuarterNode j k ≤ chebQuarterNode j (k + 1) := by
  unfold chebQuarterNode
  gcongr
  exact Nat.cast_le.mpr (Nat.le_succ k)

private lemma chebQuarterNode_mem_Icc_pi {j : ℕ} (hj : j ≠ 0) {k : ℕ} (hk : k ≤ 2 * j) :
    chebQuarterNode j k ∈ Icc (0 : ℝ) Real.pi := by
  constructor
  · unfold chebQuarterNode; positivity
  · rw [← chebQuarterNode_two_mul hj]
    unfold chebQuarterNode
    gcongr

private lemma cos_mul_chebQuarterNode_const_sign {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    (∀ θ ∈ Icc (chebQuarterNode j k) (chebQuarterNode j (k + 1)), 0 ≤ Real.cos ((j : ℝ) * θ)) ∨
    (∀ θ ∈ Icc (chebQuarterNode j k) (chebQuarterNode j (k + 1)), Real.cos ((j : ℝ) * θ) ≤ 0) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have h_arg : ∀ θ ∈ Icc (chebQuarterNode j k) (chebQuarterNode j (k + 1)),
      (j : ℝ) * θ ∈ Icc ((k : ℝ) * (Real.pi / 2)) (((k : ℝ) + 1) * (Real.pi / 2)) := by
    intro θ hθ
    unfold chebQuarterNode at hθ
    constructor
    · have h1 := mul_le_mul_of_nonneg_left hθ.1 hj_pos.le
      have h2 : (j : ℝ) * (Real.pi * (k : ℝ) / (2 * (j : ℝ))) = (k : ℝ) * (Real.pi / 2) := by
        field_simp
      linarith
    · have h1 := mul_le_mul_of_nonneg_left hθ.2 hj_pos.le
      have h2 : (j : ℝ) * (Real.pi * ((k + 1 : ℕ) : ℝ) / (2 * (j : ℝ))) =
          ((k : ℝ) + 1) * (Real.pi / 2) := by
        push_cast; field_simp
      linarith
  have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · left
    intro θ hθ
    obtain ⟨m, rfl⟩ : ∃ m, k = 4 * m := ⟨k / 4, by omega⟩
    have hy := h_arg θ hθ
    have hlo : ((4 * m : ℕ) : ℝ) * (Real.pi / 2) = (m : ℝ) * (2 * Real.pi) := by push_cast; ring
    have hhi : (((4 * m : ℕ) : ℝ) + 1) * (Real.pi / 2) =
        Real.pi / 2 + (m : ℝ) * (2 * Real.pi) := by push_cast; ring
    have hper : Real.cos ((j : ℝ) * θ) = Real.cos ((j : ℝ) * θ - (m : ℝ) * (2 * Real.pi)) := by
      simp
    rw [hper]
    exact Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [hy.1, hlo, Real.pi_pos], by linarith [hy.2, hhi]⟩
  · right
    intro θ hθ
    obtain ⟨m, rfl⟩ : ∃ m, k = 4 * m + 1 := ⟨k / 4, by omega⟩
    have hy := h_arg θ hθ
    have hlo : ((4 * m + 1 : ℕ) : ℝ) * (Real.pi / 2) =
        Real.pi / 2 + (m : ℝ) * (2 * Real.pi) := by push_cast; ring
    have hhi : (((4 * m + 1 : ℕ) : ℝ) + 1) * (Real.pi / 2) =
        Real.pi + (m : ℝ) * (2 * Real.pi) := by push_cast; ring
    have hper : Real.cos ((j : ℝ) * θ) = Real.cos ((j : ℝ) * θ - (m : ℝ) * (2 * Real.pi)) := by
      simp
    rw [hper]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le
      (by linarith [hy.1, hlo]) (by linarith [hy.2, hhi, Real.pi_pos])
  · right
    intro θ hθ
    obtain ⟨m, rfl⟩ : ∃ m, k = 4 * m + 2 := ⟨k / 4, by omega⟩
    have hy := h_arg θ hθ
    have hlo : ((4 * m + 2 : ℕ) : ℝ) * (Real.pi / 2) =
        Real.pi + (m : ℝ) * (2 * Real.pi) := by push_cast; ring
    have hhi : (((4 * m + 2 : ℕ) : ℝ) + 1) * (Real.pi / 2) =
        3 * Real.pi / 2 + (m : ℝ) * (2 * Real.pi) := by push_cast; ring
    have hper : Real.cos ((j : ℝ) * θ) = Real.cos ((j : ℝ) * θ - (m : ℝ) * (2 * Real.pi)) := by
      simp
    rw [hper]
    have hcos_neg : Real.cos ((j : ℝ) * θ - (m : ℝ) * (2 * Real.pi)) =
        -Real.cos ((j : ℝ) * θ - (m : ℝ) * (2 * Real.pi) - Real.pi) := by
      rw [Real.cos_sub_pi, neg_neg]
    rw [hcos_neg, Right.neg_nonpos_iff]
    exact Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [hy.1, hlo, Real.pi_pos], by linarith [hy.2, hhi]⟩
  · left
    intro θ hθ
    obtain ⟨m, rfl⟩ : ∃ m, k = 4 * m + 3 := ⟨k / 4, by omega⟩
    have hy := h_arg θ hθ
    have hlo : ((4 * m + 3 : ℕ) : ℝ) * (Real.pi / 2) =
        -(Real.pi / 2) + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    have hhi : (((4 * m + 3 : ℕ) : ℝ) + 1) * (Real.pi / 2) =
        ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    have hper : Real.cos ((j : ℝ) * θ) =
        Real.cos ((j : ℝ) * θ - ((m + 1 : ℕ) : ℝ) * (2 * Real.pi)) := by
      have h := Real.cos_add_int_mul_two_pi
        ((j : ℝ) * θ - ((m + 1 : ℕ) : ℝ) * (2 * Real.pi)) (m + 1)
      push_cast at h
      simpa using h
    rw [hper]
    exact Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [hy.1, hlo], by linarith [hy.2, hhi, Real.pi_pos]⟩

private lemma sin_int_mul_two_pi_cheb (m : ℤ) : Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 := by
  simpa using Real.sin_add_int_mul_two_pi 0 m

private lemma integral_cos_chebQuarter {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    ∫ θ in chebQuarterNode j k..chebQuarterNode j (k + 1), Real.cos ((j : ℝ) * θ) =
      (-1 : ℝ) ^ ((k + 1) / 2) / (j : ℝ) := by
  have hjr : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hderiv : ∀ θ ∈ uIcc (chebQuarterNode j k) (chebQuarterNode j (k + 1)),
      HasDerivAt (fun t ↦ Real.sin ((j : ℝ) * t) / (j : ℝ)) (Real.cos ((j : ℝ) * θ)) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t ↦ (j : ℝ) * t) (j : ℝ) θ := by
      simpa using (hasDerivAt_id θ).const_mul (j : ℝ)
    have h2 : HasDerivAt (fun t ↦ Real.sin ((j : ℝ) * t))
        (Real.cos ((j : ℝ) * θ) * (j : ℝ)) θ :=
      Real.hasDerivAt_sin ((j : ℝ) * θ) |>.comp θ h1
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm, hjr] using h2.div_const (j : ℝ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have h_upper : (j : ℝ) * chebQuarterNode j (k + 1) = ((k + 1 : ℕ) : ℝ) * (Real.pi / 2) := by
    unfold chebQuarterNode; field_simp
  have h_lower : (j : ℝ) * chebQuarterNode j k = (k : ℝ) * (Real.pi / 2) := by
    unfold chebQuarterNode; field_simp
  rw [h_upper, h_lower, ← sub_div]
  have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · obtain ⟨m, rfl⟩ : ∃ m, k = 4 * m := ⟨k / 4, by omega⟩
    have hpow : (4 * m + 1) / 2 = 2 * m := by omega
    have ha1 : ((4 * m + 1 : ℕ) : ℝ) * (Real.pi / 2) =
        Real.pi / 2 + ((m : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    have ha0 : ((4 * m : ℕ) : ℝ) * (Real.pi / 2) = ((m : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [ha1, ha0, hpow, Real.sin_add_int_mul_two_pi, sin_int_mul_two_pi_cheb,
      Real.sin_pi_div_two, sub_zero, pow_mul]
    norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, k = 4 * m + 1 := ⟨k / 4, by omega⟩
    have hpow : (4 * m + 1 + 1) / 2 = 2 * m + 1 := by omega
    have ha1 : ((4 * m + 1 + 1 : ℕ) : ℝ) * (Real.pi / 2) =
        Real.pi + ((m : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    have ha0 : ((4 * m + 1 : ℕ) : ℝ) * (Real.pi / 2) =
        Real.pi / 2 + ((m : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [ha1, ha0, hpow, Real.sin_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
      Real.sin_pi, Real.sin_pi_div_two, zero_sub, pow_add, pow_mul]
    norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, k = 4 * m + 2 := ⟨k / 4, by omega⟩
    have hpow : (4 * m + 2 + 1) / 2 = 2 * m + 1 := by omega
    have ha1 : ((4 * m + 2 + 1 : ℕ) : ℝ) * (Real.pi / 2) =
        -(Real.pi / 2) + ((m + 1 : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    have ha0 : ((4 * m + 2 : ℕ) : ℝ) * (Real.pi / 2) =
        Real.pi + ((m : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [ha1, ha0, hpow, Real.sin_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
      Real.sin_neg, Real.sin_pi_div_two, Real.sin_pi, sub_zero, pow_add, pow_mul]
    norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, k = 4 * m + 3 := ⟨k / 4, by omega⟩
    have hpow : (4 * m + 3 + 1) / 2 = 2 * (m + 1) := by omega
    have ha1 : ((4 * m + 3 + 1 : ℕ) : ℝ) * (Real.pi / 2) =
        ((m + 1 : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    have ha0 : ((4 * m + 3 : ℕ) : ℝ) * (Real.pi / 2) =
        -(Real.pi / 2) + ((m + 1 : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [ha1, ha0, hpow, sin_int_mul_two_pi_cheb, Real.sin_add_int_mul_two_pi,
      Real.sin_neg, Real.sin_pi_div_two, sub_neg_eq_add, zero_add, pow_mul]
    norm_num

private lemma sum_range_two_mul_cheb (g : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m), g k = ∑ i ∈ Finset.range m, (g (2 * i) + g (2 * i + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]

/-- Alternating-sign sample representation of the `j`-th Chebyshev first-kind coefficient over
`2j` subintervals `[π k / (2j), π (k + 1) / (2j)]` of `[0, π]`. -/
theorem exists_chebyshevCosCoeff_eq_sum_sign {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) {j : ℕ} (hj : 1 ≤ j) :
    ∃ θ : ℕ → ℝ,
      (∀ k < 2 * j, θ k ∈ Icc (Real.pi * (k : ℝ) / (2 * (j : ℝ)))
        (Real.pi * ((k + 1 : ℕ) : ℝ) / (2 * (j : ℝ)))) ∧
      chebyshevCosCoeff f j =
        (2 / (Real.pi * (j : ℝ))) * ∑ k ∈ Finset.range (2 * j),
          (-1 : ℝ) ^ ((k + 1) / 2) * f (Real.cos (θ k)) := by
  have hf_cos : ContinuousOn (fun t ↦ f (Real.cos t)) (Icc (0 : ℝ) Real.pi) :=
    hf.comp Real.continuous_cos.continuousOn fun t _ ↦
      ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩
  have h_int : IntervalIntegrable (fun t ↦ f (Real.cos t) * Real.cos ((j : ℝ) * t))
      volume 0 Real.pi := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le Real.pi_pos.le]
    exact hf_cos.mul (Continuous.continuousOn (by fun_prop))
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun t ↦ f (Real.cos t) * Real.cos ((j : ℝ) * t)) (a := chebQuarterNode j) (n := 2 * j)
    (fun k hk ↦ by
      refine h_int.mono_set ?_
      rw [uIcc_of_le (chebQuarterNode_le_succ j k), uIcc_of_le Real.pi_pos.le]
      exact Icc_subset_Icc (chebQuarterNode_mem_Icc_pi (by omega) (by omega)).1
        (chebQuarterNode_mem_Icc_pi (by omega) (by omega)).2)
  rw [chebQuarterNode_zero, chebQuarterNode_two_mul (by omega)] at hsplit
  have hstep : ∀ k < 2 * j, ∃ θk ∈ Icc (chebQuarterNode j k) (chebQuarterNode j (k + 1)),
      ∫ t in chebQuarterNode j k..chebQuarterNode j (k + 1),
        f (Real.cos t) * Real.cos ((j : ℝ) * t) =
        (-1 : ℝ) ^ ((k + 1) / 2) * f (Real.cos θk) / (j : ℝ) := by
    intro k hk
    have hsub : Icc (chebQuarterNode j k) (chebQuarterNode j (k + 1)) ⊆ Icc (0 : ℝ) Real.pi :=
      Icc_subset_Icc (chebQuarterNode_mem_Icc_pi (by omega) (by omega)).1
        (chebQuarterNode_mem_Icc_pi (by omega) (by omega)).2
    obtain ⟨θk, hθk, hmv⟩ := integral_mul_eq_mul_integral_of_const_sign
      (chebQuarterNode_le_succ j k) (hf_cos.mono hsub)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (cos_mul_chebQuarterNode_const_sign hj k)
    refine ⟨θk, hθk, ?_⟩
    rw [hmv, integral_cos_chebQuarter hj k]
    ring
  choose θ hθ_mem hθ_eq using fun k (hk : k < 2 * j) ↦ hstep k hk
  refine ⟨fun k ↦ if hk : k < 2 * j then θ k hk else 0, ?_, ?_⟩
  · intro k hk
    simpa [hk, chebQuarterNode] using hθ_mem k hk
  · rw [chebyshevCosCoeff_eq_integral_cos, ← hsplit]
    have hsum : ∑ k ∈ Finset.range (2 * j),
        ∫ t in chebQuarterNode j k..chebQuarterNode j (k + 1),
          f (Real.cos t) * Real.cos ((j : ℝ) * t) =
        (∑ k ∈ Finset.range (2 * j),
          (-1 : ℝ) ^ ((k + 1) / 2) * f (Real.cos (if hk : k < 2 * j then θ k hk else 0))) /
            (j : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k < 2 * j := Finset.mem_range.mp hk
      simp only [hk', ↓reduceDIte]
      exact hθ_eq k hk'
    rw [hsum]
    ring

/-- Paired-difference upper bound on the `j`-th Chebyshev first-kind coefficient over `j`
non-overlapping subintervals `[π m / j, π (m + 1) / j]` of `[0, π]`. -/
theorem exists_abs_chebyshevCosCoeff_le_sum_abs_diff {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) {j : ℕ} (hj : 1 ≤ j) :
    ∃ θ : ℕ → ℝ,
      (∀ k < 2 * j, θ k ∈ Icc (0 : ℝ) Real.pi) ∧
      MonotoneOn θ {k | k < 2 * j} ∧
      (∀ m < j,
        θ (2 * m) ∈ Icc (Real.pi * (m : ℝ) / (j : ℝ))
          (Real.pi * ((m + 1 : ℕ) : ℝ) / (j : ℝ)) ∧
        θ (2 * m + 1) ∈ Icc (Real.pi * (m : ℝ) / (j : ℝ))
          (Real.pi * ((m + 1 : ℕ) : ℝ) / (j : ℝ))) ∧
      |chebyshevCosCoeff f j| ≤
        (2 / (Real.pi * (j : ℝ))) * ∑ m ∈ Finset.range j,
          |f (Real.cos (θ (2 * m))) - f (Real.cos (θ (2 * m + 1)))| := by
  obtain ⟨θ, hθ_mem, hcoeff⟩ := exists_chebyshevCosCoeff_eq_sum_sign hf hj
  have hθ_mem' : ∀ k < 2 * j, θ k ∈ Icc (chebQuarterNode j k) (chebQuarterNode j (k + 1)) := hθ_mem
  have hθ_mono : MonotoneOn θ {k | k < 2 * j} := by
    have hstep_le : ∀ n, n + 1 < 2 * j → θ n ≤ θ (n + 1) := fun n hn ↦
      (hθ_mem' n (by omega)).2.trans (hθ_mem' (n + 1) hn).1
    have hle_all : ∀ b < 2 * j, ∀ a ≤ b, θ a ≤ θ b := by
      intro b
      induction b with
      | zero =>
        intro _ a ha
        have ha0 : a = 0 := by omega
        subst ha0; exact le_rfl
      | succ b ih =>
        intro hb a hab
        by_cases hab' : a ≤ b
        · exact (ih (by omega) a hab').trans (hstep_le b hb)
        · have hab1 : a = b + 1 := by omega
          subst hab1; exact le_rfl
    intro a _ b hb hab
    exact hle_all b hb a hab
  refine ⟨θ, ?_, hθ_mono, ?_, ?_⟩
  · intro k hk
    exact Icc_subset_Icc (chebQuarterNode_mem_Icc_pi (by omega) (by omega)).1
      (chebQuarterNode_mem_Icc_pi (by omega) (by omega)).2 (hθ_mem' k hk)
  · intro m hm
    have hjr : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlow : Real.pi * (m : ℝ) / (j : ℝ) = chebQuarterNode j (2 * m) := by
      unfold chebQuarterNode; push_cast; field_simp
    have hhigh : Real.pi * ((m + 1 : ℕ) : ℝ) / (j : ℝ) = chebQuarterNode j (2 * m + 1 + 1) := by
      unfold chebQuarterNode; push_cast; field_simp; ring
    rw [hlow, hhigh]
    exact ⟨⟨(hθ_mem' (2 * m) (by omega)).1,
        (hθ_mem' (2 * m) (by omega)).2.trans (chebQuarterNode_le_succ j (2 * m + 1))⟩,
      ⟨(chebQuarterNode_le_succ j (2 * m)).trans (hθ_mem' (2 * m + 1) (by omega)).1,
        (hθ_mem' (2 * m + 1) (by omega)).2⟩⟩
  · rw [hcoeff, abs_mul, abs_of_pos (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [sum_range_two_mul_cheb]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    have hev : (2 * m + 1) / 2 = m := by omega
    have hodd : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [hev, hodd, pow_succ]
    have hdiff : (-1 : ℝ) ^ m * f (Real.cos (θ (2 * m))) +
        (-1 : ℝ) ^ m * -1 * f (Real.cos (θ (2 * m + 1))) =
        (-1 : ℝ) ^ m * (f (Real.cos (θ (2 * m))) - f (Real.cos (θ (2 * m + 1)))) := by ring
    rw [hdiff, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- Total variation invariance under cosine substitution `x = cos θ`:
`V_0^π(f ∘ cos) = V_{-1}^1(f)`. -/
theorem eVariationOn_comp_cos_Icc_zero_pi (f : ℝ → ℝ) :
    eVariationOn (f ∘ Real.cos) (Icc (0 : ℝ) Real.pi) = eVariationOn f (Icc (-1 : ℝ) 1) := by
  have h_anti : AntitoneOn Real.cos (Icc (0 : ℝ) Real.pi) :=
    fun _ hx _ hy hxy ↦ Real.cos_le_cos_of_nonneg_of_le_pi hx.1 hy.2 hxy
  have himg : Real.cos '' Icc (0 : ℝ) Real.pi = Icc (-1 : ℝ) 1 := by
    ext x
    simp only [mem_image, mem_Icc]
    constructor
    · rintro ⟨θ, _, rfl⟩; exact ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
    · intro hx; exact ⟨Real.arccos x, ⟨Real.arccos_nonneg x, Real.arccos_le_pi x⟩,
        Real.cos_arccos hx.1 hx.2⟩
  have hcomp := eVariationOn.comp_inter_Icc_eq_of_antitoneOn f Real.cos h_anti
    (left_mem_Icc.mpr Real.pi_pos.le) (right_mem_Icc.mpr Real.pi_pos.le)
  rw [Real.cos_pi, Real.cos_zero, himg, inter_self, inter_self] at hcomp
  exact hcomp

/-- Total variation bound for the `j`-th Chebyshev first-kind expansion coefficient:
`|a_j(f)| ≤ 2 V_{-1}^1(f) / (π j)`. -/
theorem abs_chebyshevCosCoeff_le_two_mul_eVariationOn_div {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hbv : BoundedVariationOn f (Icc (-1 : ℝ) 1)) {j : ℕ} (hj : 1 ≤ j) :
    |chebyshevCosCoeff f j| ≤
      2 * (eVariationOn f (Icc (-1 : ℝ) 1)).toReal / (Real.pi * (j : ℝ)) := by
  obtain ⟨θ, hθ_mem, hθ_mono, _, hbound⟩ := exists_abs_chebyshevCosCoeff_le_sum_abs_diff hf hj
  have hsum_edist : (∑ m ∈ Finset.range j,
      edist ((f ∘ Real.cos) (θ (2 * m + 1))) ((f ∘ Real.cos) (θ (2 * m)))) ≤
      eVariationOn (f ∘ Real.cos) (Icc (0 : ℝ) Real.pi) := by
    have hfull := eVariationOn.sum_le_of_monotoneOn_Iic (f := f ∘ Real.cos)
      (s := Icc (0 : ℝ) Real.pi) (n := 2 * j - 1) (u := θ)
      (fun a (ha : a ≤ 2 * j - 1) b (hb : b ≤ 2 * j - 1) hab ↦
        hθ_mono (Set.mem_ofPred.mpr (by omega)) (Set.mem_ofPred.mpr (by omega)) hab)
      (fun i (hi : i ≤ 2 * j - 1) ↦ hθ_mem i (by omega))
    have hsub_sum : (∑ m ∈ Finset.range j,
        edist ((f ∘ Real.cos) (θ (2 * m + 1))) ((f ∘ Real.cos) (θ (2 * m)))) ≤
        ∑ i ∈ Finset.range (2 * j - 1),
          edist ((f ∘ Real.cos) (θ (i + 1))) ((f ∘ Real.cos) (θ i)) := by
      calc
        ∑ m ∈ Finset.range j,
            edist ((f ∘ Real.cos) (θ (2 * m + 1))) ((f ∘ Real.cos) (θ (2 * m))) =
            ∑ i ∈ (Finset.range j).image (fun m ↦ 2 * m),
              edist ((f ∘ Real.cos) (θ (i + 1))) ((f ∘ Real.cos) (θ i)) := by
          rw [Finset.sum_image]
          intro a _ b _ hab
          dsimp only at hab
          omega
        _ ≤ ∑ i ∈ Finset.range (2 * j - 1),
              edist ((f ∘ Real.cos) (θ (i + 1))) ((f ∘ Real.cos) (θ i)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ bot_le
          intro i hi
          rcases Finset.mem_image.mp hi with ⟨m, hm, rfl⟩
          rw [Finset.mem_range] at hm ⊢
          omega
    exact hsub_sum.trans hfull
  rw [eVariationOn_comp_cos_Icc_zero_pi] at hsum_edist
  have hreal := ENNReal.toReal_mono hbv hsum_edist
  rw [ENNReal.toReal_sum (fun _ _ ↦ edist_ne_top _ _)] at hreal
  have hreal' : ∑ m ∈ Finset.range j, |f (Real.cos (θ (2 * m))) - f (Real.cos (θ (2 * m + 1)))| ≤
      (eVariationOn f (Icc (-1 : ℝ) 1)).toReal := by
    simpa only [Function.comp_apply, edist_dist, Real.dist_eq,
      ENNReal.toReal_ofReal (abs_nonneg _), abs_sub_comm] using hreal
  calc
    |chebyshevCosCoeff f j| ≤
        (2 / (Real.pi * (j : ℝ))) * ∑ m ∈ Finset.range j,
          |f (Real.cos (θ (2 * m))) - f (Real.cos (θ (2 * m + 1)))| := hbound
    _ ≤ (2 / (Real.pi * (j : ℝ))) * (eVariationOn f (Icc (-1 : ℝ) 1)).toReal :=
      mul_le_mul_of_nonneg_left hreal' (by positivity)
    _ = 2 * (eVariationOn f (Icc (-1 : ℝ) 1)).toReal / (Real.pi * (j : ℝ)) := by ring

private lemma integral_cos_sq_zero_pi {j : ℕ} (hj : 1 ≤ j) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((j : ℝ) * θ) ^ 2 = Real.pi / 2 := by
  have hjr : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcos_sq : ∀ θ : ℝ, Real.cos ((j : ℝ) * θ) ^ 2 =
      1 / 2 + (1 / 2) * Real.cos (((2 * j : ℕ) : ℝ) * θ) := by
    intro θ
    have h := Real.cos_two_mul ((j : ℝ) * θ)
    have harg : 2 * ((j : ℝ) * θ) = ((2 * j : ℕ) : ℝ) * θ := by push_cast; ring
    rw [harg] at h
    linarith
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun t ↦ Real.sin (((2 * j : ℕ) : ℝ) * t) / ((2 * j : ℕ) : ℝ))
        (Real.cos (((2 * j : ℕ) : ℝ) * θ)) θ := by
    intro θ _
    have h2jr : (((2 * j : ℕ) : ℝ)) ≠ 0 := by positivity
    have h1 : HasDerivAt (fun t ↦ ((2 * j : ℕ) : ℝ) * t) ((2 * j : ℕ) : ℝ) θ := by
      simpa using (hasDerivAt_id θ).const_mul ((2 * j : ℕ) : ℝ)
    have h2 : HasDerivAt (fun t ↦ Real.sin (((2 * j : ℕ) : ℝ) * t))
        (Real.cos (((2 * j : ℕ) : ℝ) * θ) * ((2 * j : ℕ) : ℝ)) θ :=
      Real.hasDerivAt_sin (((2 * j : ℕ) : ℝ) * θ) |>.comp θ h1
    have h2' := h2.div_const ((2 * j : ℕ) : ℝ)
    rwa [mul_div_cancel_right₀ _ h2jr] at h2'
  have hcos_int : ∫ θ in (0 : ℝ)..Real.pi, Real.cos (((2 * j : ℕ) : ℝ) * θ) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hpi_mul : ((2 * j : ℕ) : ℝ) * Real.pi = 0 + ((j : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [mul_zero, Real.sin_zero, hpi_mul, Real.sin_add_int_mul_two_pi, Real.sin_zero]
    ring
  simp_rw [hcos_sq]
  rw [intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, hcos_int]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_zero, add_zero]
  ring

private lemma integral_cos_sq_zero_two_pi {j : ℕ} (hj : 1 ≤ j) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos ((j : ℝ) * x) ^ 2 = Real.pi := by
  have hjr : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcos_sq : ∀ x : ℝ, Real.cos ((j : ℝ) * x) ^ 2 =
      1 / 2 + (1 / 2) * Real.cos (((2 * j : ℕ) : ℝ) * x) := by
    intro x
    have h := Real.cos_two_mul ((j : ℝ) * x)
    have harg : 2 * ((j : ℝ) * x) = ((2 * j : ℕ) : ℝ) * x := by push_cast; ring
    rw [harg] at h
    linarith
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t ↦ Real.sin (((2 * j : ℕ) : ℝ) * t) / ((2 * j : ℕ) : ℝ))
        (Real.cos (((2 * j : ℕ) : ℝ) * x)) x := by
    intro x _
    have h2jr : (((2 * j : ℕ) : ℝ)) ≠ 0 := by positivity
    have h1 : HasDerivAt (fun t ↦ ((2 * j : ℕ) : ℝ) * t) ((2 * j : ℕ) : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul ((2 * j : ℕ) : ℝ)
    have h2 : HasDerivAt (fun t ↦ Real.sin (((2 * j : ℕ) : ℝ) * t))
        (Real.cos (((2 * j : ℕ) : ℝ) * x) * ((2 * j : ℕ) : ℝ)) x :=
      Real.hasDerivAt_sin (((2 * j : ℕ) : ℝ) * x) |>.comp x h1
    have h2' := h2.div_const ((2 * j : ℕ) : ℝ)
    rwa [mul_div_cancel_right₀ _ h2jr] at h2'
  have hcos_int : ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos (((2 * j : ℕ) : ℝ) * x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hpi_mul : ((2 * j : ℕ) : ℝ) * (2 * Real.pi) = 0 + (((2 * j : ℕ) : ℤ) : ℝ) *
        (2 * Real.pi) := by
      push_cast; ring
    rw [mul_zero, Real.sin_zero, hpi_mul, Real.sin_add_int_mul_two_pi, Real.sin_zero]
    ring
  simp_rw [hcos_sq]
  rw [intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, hcos_int]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_zero, add_zero]
  ring

/-- General weighted orthogonal basis total-variation estimate for systems admitting the
alternating-subinterval decomposition on `[a, b]`: if `‖N‖² = ∫_a^b φ(x)^2 w(x) dx > 0` and
`s : Fin (2 * m + 1) → ℝ` subdivides `[a, b]` into `2m` cells on which `φ(x) w(x)` has constant
sign (`h_sign`), consecutive cell pairs have zero weighted integral (`h_cancel`), and each cell
integral has magnitude at most `1 / j` (`h_cell_le`), then
`|(1 / ‖N‖²) ∫_a^b f(x) φ(x) w(x) dx| ≤ V_a^b(f) / (j * ‖N‖²)`. -/
theorem abs_orthogonalCoeff_le_eVariationOn_div {m j : ℕ} {f φ w : ℝ → ℝ} {a b : ℝ}
    {s : Fin (2 * m + 1) → ℝ} (hj : 1 ≤ j)
    (hnorm : 0 < ∫ x in a..b, φ x ^ 2 * w x)
    (hf : ContinuousOn f (Icc a b)) (hbv : BoundedVariationOn f (Icc a b))
    (hs : Order.IsIntervalSubdivision s a b)
    (hw_int : IntervalIntegrable (fun x ↦ φ x * w x) volume a b)
    (h_sign : ∀ k : Fin (2 * m),
      (∀ x ∈ Icc (s k.castSucc) (s k.succ), 0 ≤ φ x * w x) ∨
      (∀ x ∈ Icc (s k.castSucc) (s k.succ), φ x * w x ≤ 0))
    (h_cancel : ∀ i : Fin m,
      ∫ x in s ⟨2 * i.val, by omega⟩..s ⟨2 * i.val + 2, by omega⟩, φ x * w x = 0)
    (h_cell_le : ∀ k : Fin (2 * m),
      |∫ x in s k.castSucc..s k.succ, φ x * w x| ≤ 1 / (j : ℝ)) :
    |(1 / ∫ x in a..b, φ x ^ 2 * w x) * ∫ x in a..b, f x * φ x * w x| ≤
      (eVariationOn f (Icc a b)).toReal / ((j : ℝ) * ∫ x in a..b, φ x ^ 2 * w x) := by
  by_cases hm : m = 0
  · subst hm
    have hab : a = b := by
      have h0 : s 0 = a := hs.apply_zero
      have h1 : s 0 = b := hs.apply_last
      exact h0.symm.trans h1
    rw [hab, intervalIntegral.integral_same] at hnorm
    exact absurd hnorm (lt_irrefl 0)
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsplit : ∫ x in a..b, f x * φ x * w x =
      ∑ k : Fin (2 * m), ∫ x in s k.castSucc..s k.succ, f x * (φ x * w x) := by
    have h := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun x ↦ f x * (φ x * w x))
      (a := fun k ↦ if hk : k < 2 * m + 1 then s ⟨k, hk⟩ else b)
      (n := 2 * m) fun k hk ↦ by
        simp only [Nat.lt_succ_of_lt hk, show k + 1 < 2 * m + 1 by omega, ↓reduceDIte]
        have hsub : Icc (s (⟨k, hk⟩ : Fin (2 * m)).castSucc)
            (s (⟨k, hk⟩ : Fin (2 * m)).succ) ⊆ Icc a b :=
          Icc_subset_Icc (hs.mem_Icc _).1 (hs.mem_Icc _).2
        refine (hw_int.mono_set ?_).continuousOn_mul ?_
        · change [[s (⟨k, hk⟩ : Fin (2 * m)).castSucc,
              s (⟨k, hk⟩ : Fin (2 * m)).succ]] ⊆ [[a, b]]
          rw [uIcc_of_le (hs.apply_castSucc_le_succ ⟨k, hk⟩), uIcc_of_le hs.le]
          exact hsub
        · change ContinuousOn f
              [[s (⟨k, hk⟩ : Fin (2 * m)).castSucc, s (⟨k, hk⟩ : Fin (2 * m)).succ]]
          rw [uIcc_of_le (hs.apply_castSucc_le_succ ⟨k, hk⟩)]
          exact hf.mono hsub
    have h0 : (if hk : 0 < 2 * m + 1 then s ⟨0, hk⟩ else b) = a := by
      simp [hs.apply_zero]
    have hlast : (if hk : 2 * m < 2 * m + 1 then s ⟨2 * m, hk⟩ else b) = b := by
      simp [show (⟨2 * m, Nat.lt_succ_self (2 * m)⟩ : Fin (2 * m + 1)) = Fin.last (2 * m) from rfl,
        hs.apply_last]
    rw [h0, hlast] at h
    have h_fin_range : (∑ k : Fin (2 * m), ∫ x in s k.castSucc..s k.succ, f x * (φ x * w x)) =
        ∑ k ∈ Finset.range (2 * m),
          ∫ x in (if hk : k < 2 * m + 1 then s ⟨k, hk⟩ else b)..
            (if hk : k + 1 < 2 * m + 1 then s ⟨k + 1, hk⟩ else b), f x * (φ x * w x) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Nat.lt_succ_of_lt k.isLt, Nat.lt_succ_iff.mpr (Nat.succ_le_of_lt k.isLt),
        ↓reduceDIte]
      rfl
    rw [h_fin_range]
    simpa only [mul_assoc] using h.symm
  let c : Fin (2 * m) → ℝ := fun k ↦ ∫ x in s k.castSucc..s k.succ, φ x * w x
  have hstep : ∀ k : Fin (2 * m), ∃ xk ∈ Icc (s k.castSucc) (s k.succ),
      ∫ x in s k.castSucc..s k.succ, f x * (φ x * w x) = f xk * c k := by
    intro k
    have hsub : Icc (s k.castSucc) (s k.succ) ⊆ Icc a b :=
      Icc_subset_Icc (hs.mem_Icc _).1 (hs.mem_Icc _).2
    have hcell_int : IntervalIntegrable (fun x ↦ φ x * w x) volume (s k.castSucc) (s k.succ) := by
      refine hw_int.mono_set ?_
      rw [uIcc_of_le (hs.apply_castSucc_le_succ _), uIcc_of_le hs.le]
      exact hsub
    exact integral_mul_eq_mul_integral_of_const_sign
      (hs.apply_castSucc_le_succ k) (hf.mono hsub) hcell_int (h_sign k)
  choose x hx_mem hx_eq using hstep
  have hc_cancel : ∀ i : Fin m,
      c ⟨2 * i.val + 1, by omega⟩ = -c ⟨2 * i.val, by omega⟩ := by
    intro i
    have hsub0 : Icc (s ⟨2 * i.val, by omega⟩) (s ⟨2 * i.val + 1, by omega⟩) ⊆ Icc a b :=
      Icc_subset_Icc (hs.mem_Icc _).1 (hs.mem_Icc _).2
    have hsub1 : Icc (s ⟨2 * i.val + 1, by omega⟩) (s ⟨2 * i.val + 2, by omega⟩) ⊆ Icc a b :=
      Icc_subset_Icc (hs.mem_Icc _).1 (hs.mem_Icc _).2
    have hint0 : IntervalIntegrable (fun x ↦ φ x * w x) volume
        (s ⟨2 * i.val, by omega⟩) (s ⟨2 * i.val + 1, by omega⟩) := by
      refine hw_int.mono_set ?_
      rw [uIcc_of_le (hs.monotone (by simp [Fin.le_def])), uIcc_of_le hs.le]
      exact hsub0
    have hint1 : IntervalIntegrable (fun x ↦ φ x * w x) volume
        (s ⟨2 * i.val + 1, by omega⟩) (s ⟨2 * i.val + 2, by omega⟩) := by
      refine hw_int.mono_set ?_
      rw [uIcc_of_le (hs.monotone (by simp [Fin.le_def])), uIcc_of_le hs.le]
      exact hsub1
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint0 hint1
    rw [h_cancel i] at hadd
    have hc0 : c ⟨2 * i.val, by omega⟩ =
        ∫ x in s ⟨2 * i.val, by omega⟩..s ⟨2 * i.val + 1, by omega⟩, φ x * w x := rfl
    have hc1 : c ⟨2 * i.val + 1, by omega⟩ =
        ∫ x in s ⟨2 * i.val + 1, by omega⟩..s ⟨2 * i.val + 2, by omega⟩, φ x * w x := rfl
    linarith
  have hcoeff_sum : ∫ x in a..b, f x * φ x * w x =
      ∑ i : Fin m, c ⟨2 * i.val, by omega⟩ *
        (f (x ⟨2 * i.val, by omega⟩) - f (x ⟨2 * i.val + 1, by omega⟩)) := by
    rw [hsplit]
    have h_range : ∑ k : Fin (2 * m), ∫ t in s k.castSucc..s k.succ, f t * (φ t * w t) =
        ∑ k ∈ Finset.range (2 * m),
          if hk : k < 2 * m then f (x ⟨k, hk⟩) * c ⟨k, hk⟩ else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [k.isLt, ↓reduceDIte]
      exact hx_eq k
    rw [h_range, sum_range_two_mul_cheb, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : 2 * i.val < 2 * m := by omega
    have h2 : 2 * i.val + 1 < 2 * m := by omega
    simp only [h1, h2, ↓reduceDIte]
    rw [hc_cancel i]
    ring
  rw [abs_mul, abs_of_pos (by positivity), hcoeff_sum]
  have h_abs_le : |∑ i : Fin m, c ⟨2 * i.val, by omega⟩ *
        (f (x ⟨2 * i.val, by omega⟩) - f (x ⟨2 * i.val + 1, by omega⟩))| ≤
      (1 / (j : ℝ)) * ∑ i : Fin m,
        |f (x ⟨2 * i.val, by omega⟩) - f (x ⟨2 * i.val + 1, by omega⟩)| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (h_cell_le ⟨2 * i.val, by omega⟩) (abs_nonneg _)
  have hmul_bound : (1 / ∫ x in a..b, φ x ^ 2 * w x) *
      |∑ i : Fin m, c ⟨2 * i.val, by omega⟩ *
        (f (x ⟨2 * i.val, by omega⟩) - f (x ⟨2 * i.val + 1, by omega⟩))| ≤
      (∑ i : Fin m, |f (x ⟨2 * i.val, by omega⟩) - f (x ⟨2 * i.val + 1, by omega⟩)|) /
        ((j : ℝ) * ∫ x in a..b, φ x ^ 2 * w x) := by
    calc
      (1 / ∫ x in a..b, φ x ^ 2 * w x) *
          |∑ i : Fin m, c ⟨2 * i.val, by omega⟩ *
            (f (x ⟨2 * i.val, by omega⟩) - f (x ⟨2 * i.val + 1, by omega⟩))| ≤
          (1 / ∫ x in a..b, φ x ^ 2 * w x) * ((1 / (j : ℝ)) * ∑ i : Fin m,
            |f (x ⟨2 * i.val, by omega⟩) - f (x ⟨2 * i.val + 1, by omega⟩)|) :=
        mul_le_mul_of_nonneg_left h_abs_le (by positivity)
      _ = (∑ i : Fin m, |f (x ⟨2 * i.val, by omega⟩) - f (x ⟨2 * i.val + 1, by omega⟩)|) /
            ((j : ℝ) * ∫ x in a..b, φ x ^ 2 * w x) := by
        ring
  refine hmul_bound.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  let u : ℕ → ℝ := fun k ↦ if hk : k < 2 * m then x ⟨k, hk⟩ else b
  have hu_mono : MonotoneOn u {k | k < 2 * m} := by
    have hstep_le : ∀ n, n + 1 < 2 * m → u n ≤ u (n + 1) := fun n hn ↦ by
      dsimp [u]
      simp only [show n < 2 * m by omega, hn, ↓reduceDIte]
      have h1 := (hx_mem ⟨n, by omega⟩).2
      have h2 := (hx_mem ⟨n + 1, hn⟩).1
      have hsucc : (⟨n, by omega⟩ : Fin (2 * m)).succ = (⟨n + 1, hn⟩ : Fin (2 * m)).castSucc :=
        Fin.ext rfl
      rw [hsucc] at h1
      exact h1.trans h2
    have hle_all : ∀ q < 2 * m, ∀ p ≤ q, u p ≤ u q := by
      intro q
      induction q with
      | zero =>
        intro _ p hp
        have hp0 : p = 0 := by omega
        subst hp0; exact le_rfl
      | succ q ih =>
        intro hq p hpq
        by_cases hpq' : p ≤ q
        · exact (ih (by omega) p hpq').trans (hstep_le q hq)
        · have hpq1 : p = q + 1 := by omega
          subst hpq1; exact le_rfl
    intro p _ q hq hpq
    exact hle_all q hq p hpq
  have hu_mem : ∀ k < 2 * m, u k ∈ Icc a b := by
    intro k hk
    dsimp [u]
    simp only [hk, ↓reduceDIte]
    exact Icc_subset_Icc (hs.mem_Icc _).1 (hs.mem_Icc _).2 (hx_mem ⟨k, hk⟩)
  have hsum_edist : (∑ i : Fin m, edist (f (u (2 * i.val + 1))) (f (u (2 * i.val)))) ≤
      eVariationOn f (Icc a b) := by
    have h_fin_range : (∑ i : Fin m, edist (f (u (2 * i.val + 1))) (f (u (2 * i.val)))) =
        ∑ i ∈ Finset.range m, edist (f (u (2 * i + 1))) (f (u (2 * i))) :=
      Fin.sum_univ_eq_sum_range (fun i ↦ edist (f (u (2 * i + 1))) (f (u (2 * i)))) m
    rw [h_fin_range]
    have hfull := eVariationOn.sum_le_of_monotoneOn_Iic (f := f) (s := Icc a b)
      (n := 2 * m - 1) (u := u)
      (fun p (hp : p ≤ 2 * m - 1) q (hq : q ≤ 2 * m - 1) hpq ↦
        hu_mono (Set.mem_ofPred.mpr (by omega)) (Set.mem_ofPred.mpr (by omega)) hpq)
      (fun i (hi : i ≤ 2 * m - 1) ↦ hu_mem i (by omega))
    have hsub_sum : (∑ i ∈ Finset.range m, edist (f (u (2 * i + 1))) (f (u (2 * i)))) ≤
        ∑ k ∈ Finset.range (2 * m - 1), edist (f (u (k + 1))) (f (u k)) := by
      calc
        ∑ i ∈ Finset.range m, edist (f (u (2 * i + 1))) (f (u (2 * i))) =
            ∑ k ∈ (Finset.range m).image (fun i ↦ 2 * i), edist (f (u (k + 1))) (f (u k)) := by
          rw [Finset.sum_image]
          intro p _ q _ hpq
          dsimp only at hpq
          omega
        _ ≤ ∑ k ∈ Finset.range (2 * m - 1), edist (f (u (k + 1))) (f (u k)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ bot_le
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
          rw [Finset.mem_range] at hi ⊢
          omega
    exact hsub_sum.trans hfull
  have hreal := ENNReal.toReal_mono hbv hsum_edist
  rw [ENNReal.toReal_sum (fun _ _ ↦ edist_ne_top _ _)] at hreal
  refine le_trans ?_ hreal
  refine Finset.sum_le_sum fun i _ ↦ ?_
  dsimp [u]
  simp only [show 2 * i.val < 2 * m by omega, show 2 * i.val + 1 < 2 * m by omega, ↓reduceDIte,
    edist_dist, Real.dist_eq, ENNReal.toReal_ofReal (abs_nonneg _), abs_sub_comm, le_rfl]

/-- Specialization of the general orthogonal basis estimate to the Chebyshev first-kind system on
`[0, π]` with squared norm `TauCeti.chebyshevTNormSq j = π / 2` (`j ≥ 1`), recovering
`|a_j(f)| ≤ 2 V_{-1}^1(f) / (π j)`. -/
theorem abs_chebyshevCosCoeff_via_orthogonal {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hbv : BoundedVariationOn f (Icc (-1 : ℝ) 1)) {j : ℕ} (hj : 1 ≤ j) :
    |chebyshevCosCoeff f j| ≤
      (eVariationOn f (Icc (-1 : ℝ) 1)).toReal / ((j : ℝ) * TauCeti.chebyshevTNormSq j) := by
  have hnorm_eq : ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((j : ℝ) * θ) ^ 2 * 1 =
      TauCeti.chebyshevTNormSq j := by
    rw [TauCeti.chebyshevTNormSq_of_ne_zero (by omega)]
    simp only [mul_one, integral_cos_sq_zero_pi hj]
  have hnorm_pos : 0 < ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((j : ℝ) * θ) ^ 2 * 1 := by
    rw [hnorm_eq, TauCeti.chebyshevTNormSq_of_ne_zero (by omega)]
    positivity
  have hf_cos : ContinuousOn (fun θ ↦ f (Real.cos θ)) (Icc (0 : ℝ) Real.pi) :=
    hf.comp Real.continuous_cos.continuousOn fun θ _ ↦
      ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  have hbv_cos : BoundedVariationOn (fun θ ↦ f (Real.cos θ)) (Icc (0 : ℝ) Real.pi) := by
    rw [BoundedVariationOn]
    change eVariationOn (f ∘ Real.cos) (Icc (0 : ℝ) Real.pi) ≠ ⊤
    rw [eVariationOn_comp_cos_Icc_zero_pi]
    exact hbv
  let s : Fin (2 * j + 1) → ℝ := fun k ↦ chebQuarterNode j k.val
  have hs : Order.IsIntervalSubdivision s 0 Real.pi := by
    refine Order.isIntervalSubdivision_iff.mpr ⟨?_, ?_, ?_⟩
    · intro a b hab
      unfold s chebQuarterNode
      gcongr
      exact Nat.cast_le.mpr hab
    · simp [s, chebQuarterNode_zero]
    · simp [s, chebQuarterNode_two_mul (by omega : j ≠ 0)]
  have h_cancel : ∀ i : Fin j,
      ∫ θ in s ⟨2 * i.val, by omega⟩..s ⟨2 * i.val + 2, by omega⟩,
        Real.cos ((j : ℝ) * θ) * 1 = 0 := by
    intro i
    simp only [mul_one, s]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (f := fun θ ↦ Real.cos ((j : ℝ) * θ))
      (a := chebQuarterNode j (2 * i.val))
      (b := chebQuarterNode j (2 * i.val + 1))
      (c := chebQuarterNode j (2 * i.val + 2))
      (Continuous.intervalIntegrable (μ := volume) (by fun_prop) _ _)
      (Continuous.intervalIntegrable (μ := volume) (by fun_prop) _ _)
    rw [← hsplit, integral_cos_chebQuarter hj (2 * i.val),
      integral_cos_chebQuarter hj (2 * i.val + 1)]
    have hev : (2 * i.val + 1) / 2 = i.val := by omega
    have hodd : (2 * i.val + 1 + 1) / 2 = i.val + 1 := by omega
    rw [hev, hodd, pow_succ]
    ring
  have h_cell_le : ∀ k : Fin (2 * j),
      |∫ θ in s k.castSucc..s k.succ, Real.cos ((j : ℝ) * θ) * 1| ≤ 1 / (j : ℝ) := by
    intro k
    simp only [mul_one, s]
    change |∫ θ in chebQuarterNode j k.val..chebQuarterNode j (k.val + 1),
      Real.cos ((j : ℝ) * θ)| ≤ 1 / (j : ℝ)
    rw [integral_cos_chebQuarter hj k.val, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (Nat.cast_pos.mpr (by omega))]
  have horth := abs_orthogonalCoeff_le_eVariationOn_div (m := j) (j := j)
    (f := fun θ ↦ f (Real.cos θ)) (φ := fun θ ↦ Real.cos ((j : ℝ) * θ)) (w := fun _ ↦ 1)
    (a := 0) (b := Real.pi) (s := s) hj hnorm_pos hf_cos hbv_cos hs
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (fun k ↦ by simpa [s] using cos_mul_chebQuarterNode_const_sign hj k.val)
    h_cancel h_cell_le
  rw [hnorm_eq, TauCeti.chebyshevTNormSq_of_ne_zero (by omega)] at horth
  have hcoeff_eq : chebyshevCosCoeff f j =
      (1 / (Real.pi / 2)) *
        ∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ) * Real.cos ((j : ℝ) * θ) * 1 := by
    rw [chebyshevCosCoeff_eq_integral_cos]
    simp only [mul_one, one_div, inv_div]
  rw [hcoeff_eq, TauCeti.chebyshevTNormSq_of_ne_zero (by omega)]
  refine horth.trans ?_
  change (eVariationOn (f ∘ Real.cos) (Icc (0 : ℝ) Real.pi)).toReal / ((j : ℝ) * (Real.pi / 2)) ≤ _
  rw [eVariationOn_comp_cos_Icc_zero_pi]

/-- Specialization of the general orthogonal basis estimate to the trigonometric cosine system on
`[0, 2π]` with squared norm `∫_0^{2π} cos(j x)^2 dx = π` (`j ≥ 1`), recovering
`|a_j(f)| ≤ V_0^{2π}(f) / (π j)`. -/
theorem abs_realFourierCosCoeff_via_orthogonal {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) (2 * Real.pi)))
    (hbv : BoundedVariationOn f (Icc (0 : ℝ) (2 * Real.pi))) {j : ℕ} (hj : 1 ≤ j) :
    |FourierSeries.realFourierCosCoeff (2 * Real.pi) f j| ≤
      (eVariationOn f (Icc (0 : ℝ) (2 * Real.pi))).toReal / ((j : ℝ) * Real.pi) := by
  have hnorm_eq : ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos ((j : ℝ) * x) ^ 2 * 1 = Real.pi := by
    simp only [mul_one, integral_cos_sq_zero_two_pi hj]
  have hnorm_pos : 0 < ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos ((j : ℝ) * x) ^ 2 * 1 := by
    rw [hnorm_eq]
    exact Real.pi_pos
  let s : Fin (2 * (2 * j) + 1) → ℝ := fun k ↦ chebQuarterNode j k.val
  have hs : Order.IsIntervalSubdivision s 0 (2 * Real.pi) := by
    refine Order.isIntervalSubdivision_iff.mpr ⟨?_, ?_, ?_⟩
    · intro a b hab
      unfold s chebQuarterNode
      gcongr
      exact Nat.cast_le.mpr hab
    · simp [s, chebQuarterNode_zero]
    · simp only [s, Fin.val_last, chebQuarterNode]
      have hjr : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp
  have h_cancel : ∀ i : Fin (2 * j),
      ∫ x in s ⟨2 * i.val, by omega⟩..s ⟨2 * i.val + 2, by omega⟩,
        Real.cos ((j : ℝ) * x) * 1 = 0 := by
    intro i
    simp only [mul_one, s]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (f := fun x ↦ Real.cos ((j : ℝ) * x))
      (a := chebQuarterNode j (2 * i.val))
      (b := chebQuarterNode j (2 * i.val + 1))
      (c := chebQuarterNode j (2 * i.val + 2))
      (Continuous.intervalIntegrable (μ := volume) (by fun_prop) _ _)
      (Continuous.intervalIntegrable (μ := volume) (by fun_prop) _ _)
    rw [← hsplit, integral_cos_chebQuarter hj (2 * i.val),
      integral_cos_chebQuarter hj (2 * i.val + 1)]
    have hev : (2 * i.val + 1) / 2 = i.val := by omega
    have hodd : (2 * i.val + 1 + 1) / 2 = i.val + 1 := by omega
    rw [hev, hodd, pow_succ]
    ring
  have h_cell_le : ∀ k : Fin (2 * (2 * j)),
      |∫ x in s k.castSucc..s k.succ, Real.cos ((j : ℝ) * x) * 1| ≤ 1 / (j : ℝ) := by
    intro k
    simp only [mul_one, s]
    change |∫ x in chebQuarterNode j k.val..chebQuarterNode j (k.val + 1),
      Real.cos ((j : ℝ) * x)| ≤ 1 / (j : ℝ)
    rw [integral_cos_chebQuarter hj k.val, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (Nat.cast_pos.mpr (by omega))]
  have horth := abs_orthogonalCoeff_le_eVariationOn_div (m := 2 * j) (j := j)
    (f := f) (φ := fun x ↦ Real.cos ((j : ℝ) * x)) (w := fun _ ↦ 1)
    (a := 0) (b := 2 * Real.pi) (s := s) hj hnorm_pos hf hbv hs
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (fun k ↦ by simpa [s] using cos_mul_chebQuarterNode_const_sign hj k.val)
    h_cancel h_cell_le
  rw [hnorm_eq] at horth
  have hcoeff_eq : FourierSeries.realFourierCosCoeff (2 * Real.pi) f j =
      (1 / Real.pi) *
        ∫ x in (0 : ℝ)..(2 * Real.pi), f x * Real.cos ((j : ℝ) * x) * 1 := by
    rw [FourierSeries.realFourierCosCoeff_def, FourierSeries.fourierFreq_def]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hfreq : 2 * Real.pi * (j : ℝ) / (2 * Real.pi) = (j : ℝ) := by field_simp
    simp only [hfreq, mul_one]
    congr 1
    field_simp
  rwa [hcoeff_eq]

/-- Basis-rescaling counterexample showing why Eq. `(19)` (`|a_j| ≤ V^{ort}(f) / (j ‖N‖²)`)
cannot hold unconditionally without a normalization hypothesis such as `h_cell_le`: rescaling the
trigonometric basis element `cos x` to `φ(x) = 2 cos x` on `[0, 2π]` scales `‖N‖²` by `4` while
scaling `a_1` by `1 / 2`, so for `f(x) = cos x` (with the standard `4`-cell subdivision
`s k = π k / 2` satisfying `Order.IsIntervalSubdivision`, `hw_int`, `h_sign`, and `h_cancel`) one
has `|a_1| = 1 / 2 > 1 / π = V_0^{2π}(f) / ‖N‖²`. -/
theorem not_abs_orthogonalCoeff_le_eVariationOn_div_of_rescaled :
    0 < ∫ x in (0 : ℝ)..(2 * Real.pi), (2 * Real.cos x) ^ 2 * 1 ∧
    ContinuousOn Real.cos (Icc (0 : ℝ) (2 * Real.pi)) ∧
    BoundedVariationOn Real.cos (Icc (0 : ℝ) (2 * Real.pi)) ∧
    IntervalIntegrable (fun x ↦ (2 * Real.cos x) * 1) volume 0 (2 * Real.pi) ∧
    (∃ s : Fin (2 * 2 + 1) → ℝ,
      (∀ k : Fin (2 * 2 + 1), s k = Real.pi * (k.val : ℝ) / 2) ∧
      Order.IsIntervalSubdivision s 0 (2 * Real.pi) ∧
      (∀ k : Fin (2 * 2),
        (∀ x ∈ Icc (s k.castSucc) (s k.succ), 0 ≤ (2 * Real.cos x) * 1) ∨
        (∀ x ∈ Icc (s k.castSucc) (s k.succ), (2 * Real.cos x) * 1 ≤ 0)) ∧
      (∀ i : Fin 2,
        ∫ x in s ⟨2 * i.val, by omega⟩..s ⟨2 * i.val + 2, by omega⟩,
          (2 * Real.cos x) * 1 = 0)) ∧
    (eVariationOn Real.cos (Icc (0 : ℝ) (2 * Real.pi))).toReal /
        ((1 : ℕ) * ∫ x in (0 : ℝ)..(2 * Real.pi), (2 * Real.cos x) ^ 2 * 1) =
      1 / Real.pi ∧
    |(1 / ∫ x in (0 : ℝ)..(2 * Real.pi), (2 * Real.cos x) ^ 2 * 1) *
        ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos x * (2 * Real.cos x) * 1| =
      1 / 2 ∧
    (eVariationOn Real.cos (Icc (0 : ℝ) (2 * Real.pi))).toReal /
        ((1 : ℕ) * ∫ x in (0 : ℝ)..(2 * Real.pi), (2 * Real.cos x) ^ 2 * 1) <
      |(1 / ∫ x in (0 : ℝ)..(2 * Real.pi), (2 * Real.cos x) ^ 2 * 1) *
        ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos x * (2 * Real.cos x) * 1| := by
  have hvar1 : eVariationOn Real.cos (Icc (0 : ℝ) Real.pi) = 2 := by
    have h := (eVariationOn_comp_cos_Icc_zero_pi id).trans (eVariationOn_id_Icc (-1 : ℝ) 1)
    norm_num at h
    exact h
  have hvar2 : eVariationOn Real.cos (Icc Real.pi (2 * Real.pi)) = 2 := by
    have hmono : MonotoneOn Real.cos (Icc Real.pi (2 * Real.pi)) := by
      intro x hx y hy hxy
      have h1 : Real.cos x = Real.cos (2 * Real.pi - x) := (Real.cos_two_pi_sub x).symm
      have h2 : Real.cos y = Real.cos (2 * Real.pi - y) := (Real.cos_two_pi_sub y).symm
      rw [h1, h2]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hy.2]) (by linarith [hx.1])
        (by linarith)
    have heq := hmono.eVariationOn_eq (left_mem_Icc.mpr (by linarith [Real.pi_pos]))
      (right_mem_Icc.mpr (by linarith [Real.pi_pos]))
    rw [inter_self, Real.cos_two_pi, Real.cos_pi] at heq
    norm_num at heq
    exact heq
  have hvar_eq : eVariationOn Real.cos (Icc (0 : ℝ) (2 * Real.pi)) = 4 := by
    have hadd := eVariationOn.Icc_add_Icc Real.cos (s := univ) (a := (0 : ℝ))
      (b := Real.pi) (c := 2 * Real.pi) Real.pi_pos.le (by linarith [Real.pi_pos])
      (mem_univ Real.pi)
    simp only [univ_inter, hvar1, hvar2] at hadd
    norm_num [← hadd]
  have hnorm : ∫ x in (0 : ℝ)..(2 * Real.pi), (2 * Real.cos x) ^ 2 * 1 = 4 * Real.pi := by
    have hsq : ∀ x : ℝ, (2 * Real.cos x) ^ 2 * 1 = 4 * Real.cos ((1 : ℕ) * x) ^ 2 := by
      intro x; simp; ring
    simp_rw [hsq, intervalIntegral.integral_const_mul, integral_cos_sq_zero_two_pi le_rfl]
  have hcoeff : ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos x * (2 * Real.cos x) * 1 =
      2 * Real.pi := by
    have hsq : ∀ x : ℝ, Real.cos x * (2 * Real.cos x) * 1 =
        2 * Real.cos ((1 : ℕ) * x) ^ 2 := by
      intro x; simp; ring
    simp_rw [hsq, intervalIntegral.integral_const_mul, integral_cos_sq_zero_two_pi le_rfl]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hlhs : ((4 : ENNReal)).toReal / ((1 : ℕ) * (4 * Real.pi)) = 1 / Real.pi := by
    simp only [ENNReal.toReal_ofNat, Nat.cast_one, one_mul]
    field_simp
  have hrhs : |(1 / (4 * Real.pi)) * (2 * Real.pi)| = 1 / 2 := by
    have heq : (1 / (4 * Real.pi)) * (2 * Real.pi) = 1 / 2 := by field_simp; ring
    rw [heq]
    norm_num
  refine ⟨?_, Real.continuous_cos.continuousOn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hnorm]; positivity
  · rw [BoundedVariationOn, hvar_eq]; exact ENNReal.ofNat_ne_top
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · let s : Fin (2 * 2 + 1) → ℝ := fun k ↦ chebQuarterNode 1 k.val
    refine ⟨s, ?_, ?_, ?_, ?_⟩
    · intro k
      simp [s, chebQuarterNode]
    · refine Order.isIntervalSubdivision_iff.mpr ⟨?_, ?_, ?_⟩
      · intro a b hab
        unfold s chebQuarterNode
        gcongr
        exact Nat.cast_le.mpr hab
      · simp [s, chebQuarterNode_zero]
      · simp [s, chebQuarterNode]
        ring
    · intro k
      rcases cos_mul_chebQuarterNode_const_sign (j := 1) le_rfl k.val with hpos | hneg
      · left
        intro x hx
        have hx' := hpos x (by simpa [s] using hx)
        simp only [Nat.cast_one, one_mul] at hx'
        linarith
      · right
        intro x hx
        have hx' := hneg x (by simpa [s] using hx)
        simp only [Nat.cast_one, one_mul] at hx'
        linarith
    · intro i
      simp only [mul_one, s]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (f := fun x ↦ 2 * Real.cos x)
        (a := chebQuarterNode 1 (2 * i.val))
        (b := chebQuarterNode 1 (2 * i.val + 1))
        (c := chebQuarterNode 1 (2 * i.val + 2))
        (Continuous.intervalIntegrable (μ := volume) (by fun_prop) _ _)
        (Continuous.intervalIntegrable (μ := volume) (by fun_prop) _ _)
      rw [← hsplit, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have h0 := integral_cos_chebQuarter (j := 1) le_rfl (2 * i.val)
      have h1 := integral_cos_chebQuarter (j := 1) le_rfl (2 * i.val + 1)
      simp only [Nat.cast_one, one_mul, div_one] at h0 h1
      rw [h0, h1]
      have hev : (2 * i.val + 1) / 2 = i.val := by omega
      have hodd : (2 * i.val + 1 + 1) / 2 = i.val + 1 := by omega
      rw [hev, hodd, pow_succ]
      ring
  · rw [hnorm, hvar_eq, hlhs]
  · rw [hnorm, hcoeff, hrhs]
  · rw [hnorm, hcoeff, hvar_eq, hlhs, hrhs, one_div, one_div]
    exact inv_strictAnti₀ (by positivity) (by linarith)

end Papers.arxiv_2412_10376
