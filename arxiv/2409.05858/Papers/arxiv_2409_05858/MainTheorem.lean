module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arijit Chakrabarty, Rajat Subhra Hazra,
   Moumanti Podder, "Largest eigenvalue of positive mean Gaussian matrices", arXiv:2409.05858,
   https://arxiv.org/abs/2409.05858. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_05858.OperatorNormTightness
public import Papers.arxiv_2409_05858.QuadraticFormLimits

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Main Asymptotic Theorem and Spectral Remarks

This module assembles the operator-norm tightness and Neumann expansion results from
`OperatorNormTightness` with the quadratic-form Gaussian and in-probability limits from
`QuadraticFormLimits` to formalize the main weak-convergence theorem and accompanying spectral
remarks of Arijit Chakrabarty, Rajat Subhra Hazra, and Moumanti Podder, *"Largest eigenvalue of
positive mean Gaussian matrices"* (`arXiv:2409.05858v2`), under standard Lean axioms:

1. **Canonical top eigenvector and intermediate stochastic asymptotics**:
   the canonical Euclidean unit top eigenvector `canonicalTopEigenvector` and its API; convergence
   in probability `N⁻¹ ‖W_N‖ → 0` and high-probability norm dominance `P(‖W_N‖ < cN) → 1`;
   asymptotic limits `N⁻¹ λ_1(A_N) → 2θ`, `2Nθ λ_1(A_N)⁻¹ → 1`, and `λ_1(A_N)⁻¹ ‖W_N‖ → 0`;
   high-probability invertibility of `λ_1(A_N) I - W_N`; unit top-eigenvector overlap
   `N⁻¹ (1_N' v)² → 1`, `N^{-1/2} |1_N' v| → 1`, and `P(1_N' v ≠ 0) → 1`; weak convergence
   `2θ λ_1(A_N)⁻¹ (1_N' W_N 1_N) ⇒ N(0, σ²)` via Slutsky's theorem; convergence in probability
   `2θ λ_1(A_N)⁻² (1_N' W_N² 1_N) → α`; and vanishing of the cubic Neumann remainder. All of
   these intermediate limits are proved without assuming `∑_{i, j} R(i, j) ≠ 0`.
2. **Main weak-convergence theorem and `ℕ+`-indexed corollary**:
   `λ_1(A_N) - 2Nθ ⇒ N(α, σ²)` (`tendstoInDistribution_largestEigenvalue_sub`), together with the
   `ℕ+`-indexed `eigenvalues₀` formulation `tendsto_probabilityMeasure_eigenvalues₀_zero_sub`.
3. **Degenerate-sum, independent Wigner, and generalized growth remarks**:
   repaired degenerate limit `λ_1(A_N) - 2Nθ → α` in probability when `∑_{i, j} R(i, j) = 0`
   (matching `0` iff `α = 0`); specialization to the independent Wigner covariance kernel
   `R(0, 0) = η² / 2` with `α = (2θ)⁻¹ η²` and `σ² = 2η²`; and general `(n + 1)`-th order
   Neumann remainder vanishing under `‖W_N‖ = O_P(N^{1 - ε})` for `ε > 0` and `n = ⌊1 / ε⌋`.

## Main declarations

* `canonicalTopEigenvector`, `canonicalTopEigenvector_def`, `canonicalTopEigenvector_zero`,
  `norm_canonicalTopEigenvector`, `mulVec_canonicalTopEigenvector`:
  canonical Euclidean unit top eigenvector of `symmGaussianMatrix` for `0 < N`.
* `tendstoInMeasure_inv_mul_opNorm_centeredMatrix`, `tendsto_measure_opNorm_lt_mul`,
  `tendstoInMeasure_inv_mul_largestEigenvalue`,
  `tendstoInMeasure_two_mul_mul_inv_largestEigenvalue`,
  `tendstoInMeasure_inv_largestEigenvalue_mul_opNorm`,
  `tendsto_measure_isUnit_largestEigenvalue_sub_centeredMatrix`:
  operator-norm and top-eigenvalue stochastic asymptotics and high-probability resolvent
  invertibility.
* `tendstoInMeasure_inv_mul_sq_onesVec_dotProduct`,
  `tendstoInMeasure_inv_sqrt_mul_abs_onesVec_dotProduct`,
  `tendsto_measure_onesVec_dotProduct_ne_zero`:
  repaired asymptotic overlap between `1_N` and arbitrary unit top-eigenvector families `v_N`.
* `tendstoInDistribution_two_mul_inv_largestEigenvalue_mul_linear`,
  `tendstoInMeasure_two_mul_inv_sq_largestEigenvalue_mul_sq`,
  `tendstoInMeasure_cubic_neumann_remainder`:
  asymptotic limits of the linear, quadratic, and cubic remainder terms in the Neumann expansion.
* `tendstoInDistribution_largestEigenvalue_sub`,
  `tendsto_probabilityMeasure_eigenvalues₀_zero_sub`:
  the main normal weak-convergence theorem and its `ℕ+`-indexed `eigenvalues₀` corollary.
* `tendstoInMeasure_largestEigenvalue_sub_of_tsum_covKernel_eq_zero`,
  `tendstoInMeasure_largestEigenvalue_sub_zero_iff_of_tsum_covKernel_eq_zero`,
  `asymptoticMean_eq_of_iid_covKernel`, `asymptoticVar_eq_of_iid_covKernel`,
  `tendstoInDistribution_largestEigenvalue_of_iid_covKernel`,
  `tendstoInMeasure_neumann_remainder_of_isTightFamily_rpow`:
  repaired degenerate remark, independent Wigner specialization, and generalized Neumann remainder
  remark.

## Source correspondence

* `main.tex`:
  * Section 2 (lines 134–156): Theorem 2.1, Remark 2.1 (degenerate covariance sum; see
    `tendstoInMeasure_largestEigenvalue_sub_of_tsum_covKernel_eq_zero` for the nonzero-shift limit
    `α`), and Remark 2.2 (independent Wigner specialization).
  * Section 3 (lines 337–424): intermediate stochastic limits `(3.11)`, `(3.15)`, `(3.17)`,
    `(3.18)`, high-probability invertibility (line 371), eigenvector overlap `(3.14)` (line 363),
    cubic Neumann remainder (lines 403–405), conclusion of Theorem 2.1 (lines 407–411), and
    Remark 3.1 (lines 414–424, generalized `O_P(N^{1-ε})` remainder).
-/

public section

open Asymptotics Filter Matrix MeasureTheory ProbabilityTheory Topology WithLp
open scoped Asymptotics BigOperators ENNReal NNReal ProbabilityTheory Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2409_05858

/-! ### 1. Canonical top eigenvector -/

section CanonicalEigenvector

variable {Ω : Type*}

/-- Canonical Euclidean unit top eigenvector of `symmGaussianMatrix Z N ω` for `0 < N`, and `0`
at `N = 0`. -/
noncomputable def canonicalTopEigenvector (Z : ℤ × ℤ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin N) :=
  if hN : 0 < N then
    (exists_unit_top_eigenvector hN (isHermitian_symmGaussianMatrix Z N ω)).choose
  else 0

/-- Definitional unfolding of `canonicalTopEigenvector`. -/
theorem canonicalTopEigenvector_def (Z : ℤ × ℤ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    canonicalTopEigenvector Z N ω =
      if hN : 0 < N then
        (exists_unit_top_eigenvector hN (isHermitian_symmGaussianMatrix Z N ω)).choose
      else 0 := by rfl

/-- At dimension `N = 0`, `canonicalTopEigenvector` is `0`. -/
@[simp]
theorem canonicalTopEigenvector_zero (Z : ℤ × ℤ → Ω → ℝ) (ω : Ω) :
    canonicalTopEigenvector Z 0 ω = 0 := by
  rw [canonicalTopEigenvector_def]
  exact dite_eq_right (Nat.not_lt_zero 0)

/-- For `0 < N`, `canonicalTopEigenvector Z N ω` has Euclidean norm `1`. -/
theorem norm_canonicalTopEigenvector (Z : ℤ × ℤ → Ω → ℝ) {N : ℕ} (hN : 0 < N) (ω : Ω) :
    ‖canonicalTopEigenvector Z N ω‖ = 1 := by
  rw [canonicalTopEigenvector_def, dite_eq_left hN]
  exact (exists_unit_top_eigenvector hN (isHermitian_symmGaussianMatrix Z N ω)).choose_spec.1

/-- For `0 < N`, `canonicalTopEigenvector Z N ω` is an eigenvector of `symmGaussianMatrix Z N ω`
for the eigenvalue `largestEigenvalue Z N ω`. -/
theorem mulVec_canonicalTopEigenvector (Z : ℤ × ℤ → Ω → ℝ) {N : ℕ} (hN : 0 < N) (ω : Ω) :
    symmGaussianMatrix Z N ω *ᵥ (canonicalTopEigenvector Z N ω).ofLp =
      largestEigenvalue Z N ω • (canonicalTopEigenvector Z N ω).ofLp := by
  rw [canonicalTopEigenvector_def, dite_eq_left hN, largestEigenvalue_def]
  exact (exists_unit_top_eigenvector hN (isHermitian_symmGaussianMatrix Z N ω)).choose_spec.2

end CanonicalEigenvector

/-! ### 2. Private probability and Neumann-remainder helpers -/

section Helpers

variable {Ω : Type*} [MeasurableSpace Ω] {Z : ℤ × ℤ → Ω → ℝ} {P : Measure Ω}

private lemma largestEigenvalue_eq_rankOne_add {θ : ℝ} (hZ : IsGaussianProcess Z P)
    (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ) (N : ℕ) (ω : Ω) :
    largestEigenvalue Z N ω =
      (((isHermitian_allOnesMatrix N).smul (.all (2 * θ))).add
        (isHermitian_centeredMatrix Z P N ω)).nthEigenvalue 0 := by
  rw [largestEigenvalue_def]
  exact (isHermitian_symmGaussianMatrix Z N ω).nthEigenvalue_eq_of_charpoly_eq
    (((isHermitian_allOnesMatrix N).smul (.all (2 * θ))).add (isHermitian_centeredMatrix Z P N ω))
    (congrArg Matrix.charpoly
      (symmGaussianMatrix_eq_smul_allOnesMatrix_add_centeredMatrix hZ hmean N ω)) 0

private lemma tendsto_measure_one_of_compl_le [IsProbabilityMeasure P]
    {s t : ℕ → Set Ω} (ht : Tendsto (fun N ↦ P (t N)) atTop (𝓝 0))
    (hsub : ∀ᶠ N in atTop, (s N)ᶜ ⊆ t N) :
    Tendsto (fun N ↦ P (s N)) atTop (𝓝 1) := by
  have hlow : ∀ᶠ N in atTop, (1 : ℝ≥0∞) - P (t N) ≤ P (s N) := by
    refine hsub.mono fun N hN ↦ tsub_le_iff_right.mpr ?_
    have huniv : Set.univ ⊆ s N ∪ t N := fun ω _ ↦
      (em (ω ∈ s N)).imp_right fun hnot ↦ hN hnot
    calc
      (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
      _ ≤ P (s N ∪ t N) := measure_mono huniv
      _ ≤ P (s N) + P (t N) := measure_union_le _ _
  have h1 : Tendsto (fun N ↦ (1 : ℝ≥0∞) - P (t N)) atTop (𝓝 1) := by
    simpa using ENNReal.Tendsto.sub tendsto_const_nhds ht (Or.inl ENNReal.one_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds hlow
    (Eventually.of_forall fun N ↦ prob_le_one)

private lemma tendsto_measure_one_mono [IsProbabilityMeasure P]
    {s t : ℕ → Set Ω} (hs : Tendsto (fun N ↦ P (s N)) atTop (𝓝 1))
    (hsub : ∀ᶠ N in atTop, s N ⊆ t N) :
    Tendsto (fun N ↦ P (t N)) atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' hs tendsto_const_nhds
    (hsub.mono fun _ h ↦ measure_mono h) (Eventually.of_forall fun _ ↦ prob_le_one)

private lemma tendstoInMeasure_const_congr_eventually {X Y : ℕ → Ω → ℝ} {c : ℝ}
    (hX : TendstoInMeasure P X atTop (fun _ ↦ c)) (heq : ∀ᶠ N in atTop, X N = Y N) :
    TendstoInMeasure P Y atTop (fun _ ↦ c) := by
  rw [tendstoInMeasure_iff_norm] at hX ⊢
  intro ε hε
  refine (hX ε hε).congr' (heq.mono fun N hN ↦ ?_)
  rw [hN]

private lemma tendstoInMeasure_const_of_eventually_le_nonneg {X : ℕ → Ω → ℝ} {c : ℝ}
    {g : ℕ → Ω → ℝ} (hg : TendstoInMeasure P g atTop 0)
    (hle : ∀ᶠ N in atTop, ∀ ω, |X N ω - c| ≤ g N ω) :
    TendstoInMeasure P X atTop (fun _ ↦ c) := by
  rw [tendstoInMeasure_iff_norm] at hg ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hg ε hε)
    (Eventually.of_forall fun _ ↦ zero_le) (hle.mono fun N hN ↦ measure_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hω ⊢
  have hle_ω := hN ω
  exact (hω.trans hle_ω).trans (le_abs_self _)

private lemma tendstoInMeasure_const_add {X Y : ℕ → Ω → ℝ} {a b : ℝ}
    (hX : TendstoInMeasure P X atTop (fun _ ↦ a))
    (hY : TendstoInMeasure P Y atTop (fun _ ↦ b)) :
    TendstoInMeasure P (fun N ω ↦ X N ω + Y N ω) atTop (fun _ ↦ a + b) := by
  rw [tendstoInMeasure_iff_norm] at hX hY ⊢
  intro ε hε
  have hsum : Tendsto (fun N ↦ P {ω | ε / 2 ≤ ‖X N ω - a‖} + P {ω | ε / 2 ≤ ‖Y N ω - b‖})
      atTop (𝓝 0) := by
    simpa using (hX (ε / 2) (half_pos hε)).add (hY (ε / 2) (half_pos hε))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
    fun N ↦ ?_
  have hsub : {ω | ε ≤ ‖(X N ω + Y N ω) - (a + b)‖} ⊆
      {ω | ε / 2 ≤ ‖X N ω - a‖} ∪ {ω | ε / 2 ≤ ‖Y N ω - b‖} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, Set.mem_union] at hω ⊢
    by_contra hnot
    push Not at hnot
    have heq : (X N ω + Y N ω) - (a + b) = (X N ω - a) + (Y N ω - b) := by ring
    rw [heq] at hω
    linarith [abs_add_le (X N ω - a) (Y N ω - b)]
  exact (measure_mono hsub).trans (measure_union_le _ _)

private lemma tendstoInMeasure_const_mul_left (c : ℝ) {X : ℕ → Ω → ℝ} {a : ℝ}
    (hX : TendstoInMeasure P X atTop (fun _ ↦ a)) :
    TendstoInMeasure P (fun N ω ↦ c * X N ω) atTop (fun _ ↦ c * a) := by
  rw [tendstoInMeasure_iff_norm] at hX ⊢
  intro ε hε
  by_cases hc : c = 0
  · subst hc
    simp only [zero_mul, sub_zero, norm_zero]
    exact tendsto_const_nhds.congr fun N ↦ by
      rw [show {ω : Ω | ε ≤ (0 : ℝ)} = ∅ from by ext _; simp [not_le.mpr hε], measure_empty]
  · refine (hX (ε / |c|) (div_pos hε (abs_pos.mpr hc))).congr fun N ↦ congrArg P ?_
    ext ω
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, ← mul_sub, abs_mul]
    exact div_le_iff₀' (abs_pos.mpr hc)

private lemma tendstoInMeasure_const_mul_const {X Y : ℕ → Ω → ℝ} {a b : ℝ}
    (hX : TendstoInMeasure P X atTop (fun _ ↦ a))
    (hY : TendstoInMeasure P Y atTop (fun _ ↦ b)) :
    TendstoInMeasure P (fun N ω ↦ X N ω * Y N ω) atTop (fun _ ↦ a * b) := by
  rw [tendstoInMeasure_iff_norm] at hX hY ⊢
  intro ε hε
  let δ : ℝ := min 1 (min (ε / 3) (min (ε / (3 * (|a| + 1))) (ε / (3 * (|b| + 1)))))
  have hδ : 0 < δ := lt_min zero_lt_one
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hsum : Tendsto (fun N ↦ P {ω | δ ≤ ‖X N ω - a‖} + P {ω | δ ≤ ‖Y N ω - b‖})
      atTop (𝓝 0) := by
    simpa using (hX δ hδ).add (hY δ hδ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
    fun N ↦ ?_
  have hsub : {ω | ε ≤ ‖X N ω * Y N ω - a * b‖} ⊆
      {ω | δ ≤ ‖X N ω - a‖} ∪ {ω | δ ≤ ‖Y N ω - b‖} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, Set.mem_union] at hω ⊢
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hx_lt, hy_lt⟩
    have hx1 : |X N ω - a| ≤ 1 := hx_lt.le.trans (min_le_left _ _)
    have hyε : |Y N ω - b| < ε / 3 :=
      hy_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hxε : |X N ω - a| < ε / (3 * (|b| + 1)) :=
      hx_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hyεa : |Y N ω - b| < ε / (3 * (|a| + 1)) :=
      hy_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h1 : |X N ω - a| * |Y N ω - b| < ε / 3 := by
      calc
        |X N ω - a| * |Y N ω - b| ≤ 1 * |Y N ω - b| :=
          mul_le_mul_of_nonneg_right hx1 (abs_nonneg _)
        _ < ε / 3 := by rwa [one_mul]
    have h2 : |a| * |Y N ω - b| ≤ ε / 3 := by
      calc
        |a| * |Y N ω - b| ≤ |a| * (ε / (3 * (|a| + 1))) :=
          mul_le_mul_of_nonneg_left hyεa.le (abs_nonneg _)
        _ ≤ (|a| + 1) * (ε / (3 * (|a| + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε / 3 := by field_simp [show |a| + 1 ≠ 0 by positivity]
    have h3 : |X N ω - a| * |b| ≤ ε / 3 := by
      calc
        |X N ω - a| * |b| ≤ (ε / (3 * (|b| + 1))) * |b| :=
          mul_le_mul_of_nonneg_right hxε.le (abs_nonneg _)
        _ ≤ (ε / (3 * (|b| + 1))) * (|b| + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = ε / 3 := by field_simp [show |b| + 1 ≠ 0 by positivity]
    have hsplit : X N ω * Y N ω - a * b =
        (X N ω - a) * (Y N ω - b) + a * (Y N ω - b) + (X N ω - a) * b := by ring
    have htri : |X N ω * Y N ω - a * b| ≤
        |X N ω - a| * |Y N ω - b| + |a| * |Y N ω - b| + |X N ω - a| * |b| := by
      rw [hsplit]
      have h12 := abs_add_le ((X N ω - a) * (Y N ω - b) + a * (Y N ω - b)) ((X N ω - a) * b)
      have h11 := abs_add_le ((X N ω - a) * (Y N ω - b)) (a * (Y N ω - b))
      simp only [abs_mul] at h11 h12
      linarith
    linarith
  exact (measure_mono hsub).trans (measure_union_le _ _)

private lemma tendstoInMeasure_const_pow {X : ℕ → Ω → ℝ} {a : ℝ}
    (hX : TendstoInMeasure P X atTop (fun _ ↦ a)) (k : ℕ) :
    TendstoInMeasure P (fun N ω ↦ X N ω ^ k) atTop (fun _ ↦ a ^ k) := by
  induction k with
  | zero =>
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    refine tendsto_const_nhds.congr fun N ↦ ?_
    simp only [pow_zero, sub_self, norm_zero]
    rw [show {ω : Ω | ε ≤ (0 : ℝ)} = ∅ from by ext _; simp [not_le.mpr hε], measure_empty]
  | succ k ih =>
    simpa [pow_succ] using tendstoInMeasure_const_mul_const ih hX

private lemma tendstoInMeasure_const_div_of_pos {X : ℕ → Ω → ℝ} {c : ℝ}
    (hc : 0 < c) (hX : TendstoInMeasure P X atTop (fun _ ↦ c)) :
    TendstoInMeasure P (fun N ω ↦ c * (X N ω)⁻¹) atTop (fun _ ↦ 1) := by
  rw [tendstoInMeasure_iff_norm] at hX ⊢
  intro ε hε
  let δ : ℝ := min (c / 2) ((c / 2) * ε)
  have hδ : 0 < δ := lt_min (half_pos hc) (mul_pos (half_pos hc) hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hX δ hδ)
    (fun _ ↦ zero_le) fun N ↦ measure_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
  by_contra hlt
  push Not at hlt
  have hx_diff : |X N ω - c| < c / 2 := hlt.trans_le (min_le_left _ _)
  have hx_eps : |X N ω - c| < (c / 2) * ε := hlt.trans_le (min_le_right _ _)
  have hx_pos : c / 2 < X N ω := by linarith [(abs_lt.mp hx_diff).1]
  have hpos : 0 < X N ω := by linarith
  have hratio : |c * (X N ω)⁻¹ - 1| = |X N ω - c| / X N ω := by
    rw [show c * (X N ω)⁻¹ - 1 = -(X N ω - c) / X N ω by field_simp [hpos.ne']; ring,
      abs_div, abs_neg, abs_of_pos hpos]
  have hlt_eps : |X N ω - c| / X N ω < ε := by
    rw [div_lt_iff₀ hpos]
    calc
      |X N ω - c| < (c / 2) * ε := hx_eps
      _ = ε * (c / 2) := mul_comm _ _
      _ < ε * X N ω := mul_lt_mul_of_pos_left hx_pos hε
  linarith

private lemma isTightFamily_pow_norm {X : ℕ → Ω → ℝ}
    (hX : IsTightFamily P atTop X) (k : ℕ) :
    IsTightFamily P atTop (fun N ω ↦ ‖X N ω‖ ^ k) := by
  intro ε hε
  obtain ⟨M, hM, hEv⟩ := hX ε hε
  refine ⟨M ^ k, pow_nonneg hM k, hEv.mono fun N hN ↦ (measure_mono fun ω hω ↦ ?_).trans hN⟩
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_abs, abs_pow] at hω ⊢
  by_contra hle
  push Not at hle
  exact not_lt_of_ge (pow_le_pow_left₀ (abs_nonneg _) hle k) hω

private lemma tendstoInMeasure_zero_of_tight_mul {X : ℕ → Ω → ℝ} {c : ℕ → ℝ}
    (hX : IsTightFamily P atTop X) (hc : Tendsto c atTop (𝓝 0)) (k : ℕ) :
    TendstoInMeasure P (fun N ω ↦ c N * ‖X N ω‖ ^ k) atTop 0 := by
  simpa only [smul_eq_mul] using (isTightFamily_pow_norm hX k).tendstoInMeasure_smul_zero hc

private lemma tendsto_measure_le_inv_mul_opNorm_zero
    (h : TendstoInMeasure P (fun (N : ℕ) ω ↦ (N : ℝ)⁻¹ * ‖centeredMatrix Z P N ω‖) atTop 0)
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ ↦ P {ω | c ≤ (N : ℝ)⁻¹ * ‖centeredMatrix Z P N ω‖}) atTop (𝓝 0) := by
  refine ((tendstoInMeasure_iff_norm.mp h) c hc).congr fun N ↦ congrArg P ?_
  ext ω
  simp

private lemma tendstoInMeasure_zero_of_bound_on_opNorm_lt {f g : ℕ → Ω → ℝ} {c : ℝ}
    (hop : Tendsto (fun N : ℕ ↦ P {ω | c ≤ (N : ℝ)⁻¹ * ‖centeredMatrix Z P N ω‖})
      atTop (𝓝 0))
    (hg : TendstoInMeasure P g atTop 0)
    (hbound : ∀ᶠ N in atTop, ∀ ω,
      ‖centeredMatrix Z P N ω‖ < c * (N : ℝ) → |f N ω| ≤ |g N ω|) :
    TendstoInMeasure P f atTop 0 := by
  rw [tendstoInMeasure_iff_norm] at hg ⊢
  intro ε hε
  have hsum : Tendsto (fun N : ℕ ↦ P {ω | ε ≤ ‖g N ω - 0‖} +
      P {ω | c ≤ (N : ℝ)⁻¹ * ‖centeredMatrix Z P N ω‖}) atTop (𝓝 0) := by
    simpa using (hg ε hε).add hop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  refine (hbound.and (eventually_gt_atTop 0)).mono fun N ⟨hb, hN⟩ ↦ ?_
  have hsub : {ω | ε ≤ ‖f N ω - 0‖} ⊆
      {ω | ε ≤ ‖g N ω - 0‖} ∪ {ω | c ≤ (N : ℝ)⁻¹ * ‖centeredMatrix Z P N ω‖} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs, Set.mem_union] at hω ⊢
    by_cases hlt : ‖centeredMatrix Z P N ω‖ < c * (N : ℝ)
    · exact Or.inl (hω.trans (hb ω hlt))
    · push Not at hlt
      refine Or.inr ?_
      have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
      rw [inv_mul_eq_div, le_div_iff₀ hNR]
      exact hlt
  exact (measure_mono hsub).trans (measure_union_le _ _)

private lemma abs_neumann_remainder_le_of_opNorm_lt {θ : ℝ} (hZ : IsGaussianProcess Z P)
    (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ) {N : ℕ} (hN : 0 < N) (hθ : 0 < θ)
    (ω : Ω) (hsmall : ‖centeredMatrix Z P N ω‖ < (θ / 2) * (N : ℝ)) (k : ℕ) :
    |2 * θ * (largestEigenvalue Z N ω)⁻¹ ^ k *
        (onesVec N ⬝ᵥ ((centeredMatrix Z P N ω ^ k * ((1 : Matrix (Fin N) (Fin N) ℝ) -
          (largestEigenvalue Z N ω)⁻¹ • centeredMatrix Z P N ω)⁻¹) *ᵥ onesVec N))| ≤
      4 * θ * θ⁻¹ ^ k * ((N : ℝ) * (N : ℝ)⁻¹ ^ k * ‖centeredMatrix Z P N ω‖ ^ k) := by
  have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNθ : 0 < (N : ℝ) * θ := mul_pos hNR hθ
  have hsmall_Nθ : ‖centeredMatrix Z P N ω‖ < (N : ℝ) * θ :=
    hsmall.trans (by nlinarith [hNR, hθ])
  have hW : (centeredMatrix Z P N ω).IsHermitian := isHermitian_centeredMatrix Z P N ω
  rw [largestEigenvalue_eq_rankOne_add hZ hmean N ω]
  set lam := (((isHermitian_allOnesMatrix N).smul (.all (2 * θ))).add hW).nthEigenvalue 0
  have hlam_gt : (N : ℝ) * θ < lam := lt_nthEigenvalue_zero_of_opNorm_lt hN hθ hW hsmall_Nθ
  have hlam_pos : 0 < lam := hNθ.trans hlam_gt
  have hlam_inv_le : lam⁻¹ ≤ (N : ℝ)⁻¹ * θ⁻¹ := by
    rw [← mul_inv]
    exact (inv_anti₀ hNθ hlam_gt.le).trans_eq (by rw [_root_.mul_inv_rev, mul_comm])
  have hratio_lt : lam⁻¹ * ‖centeredMatrix Z P N ω‖ < 1 / 2 := by
    calc
      lam⁻¹ * ‖centeredMatrix Z P N ω‖ ≤ ((N : ℝ) * θ)⁻¹ * ‖centeredMatrix Z P N ω‖ :=
        mul_le_mul_of_nonneg_right (inv_anti₀ hNθ hlam_gt.le) (norm_nonneg _)
      _ < ((N : ℝ) * θ)⁻¹ * ((θ / 2) * (N : ℝ)) :=
        mul_lt_mul_of_pos_left hsmall (inv_pos.mpr hNθ)
      _ = 1 / 2 := by field_simp [hNR.ne', hθ.ne']
  have hden_pos : 0 < 1 - lam⁻¹ * ‖centeredMatrix Z P N ω‖ := by linarith
  have hinv_le_two : (1 - lam⁻¹ * ‖centeredMatrix Z P N ω‖)⁻¹ ≤ 2 := by
    rw [← one_div, div_le_iff₀ hden_pos]
    linarith
  have hq := abs_onesVec_pow_mul_inv_one_sub_le hN hθ hW hsmall_Nθ k
  change |onesVec N ⬝ᵥ ((centeredMatrix Z P N ω ^ k *
      ((1 : Matrix (Fin N) (Fin N) ℝ) - lam⁻¹ • centeredMatrix Z P N ω)⁻¹) *ᵥ onesVec N)| ≤
    (N : ℝ) * ‖centeredMatrix Z P N ω‖ ^ k * (1 - lam⁻¹ * ‖centeredMatrix Z P N ω‖)⁻¹ at hq
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
    abs_of_nonneg hθ.le, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hlam_pos.le) k)]
  calc
    2 * θ * lam⁻¹ ^ k *
        |onesVec N ⬝ᵥ ((centeredMatrix Z P N ω ^ k *
          ((1 : Matrix (Fin N) (Fin N) ℝ) - lam⁻¹ • centeredMatrix Z P N ω)⁻¹) *ᵥ onesVec N)| ≤
      2 * θ * ((N : ℝ)⁻¹ * θ⁻¹) ^ k *
        ((N : ℝ) * ‖centeredMatrix Z P N ω‖ ^ k * (1 - lam⁻¹ * ‖centeredMatrix Z P N ω‖)⁻¹) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (inv_nonneg.mpr hlam_pos.le) hlam_inv_le k) (by positivity))
            hq (abs_nonneg _) (by positivity)
    _ ≤ 2 * θ * ((N : ℝ)⁻¹ * θ⁻¹) ^ k * ((N : ℝ) * ‖centeredMatrix Z P N ω‖ ^ k * 2) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv_le_two (by positivity))
            (by positivity)
    _ = 4 * θ * θ⁻¹ ^ k * ((N : ℝ) * (N : ℝ)⁻¹ ^ k * ‖centeredMatrix Z P N ω‖ ^ k) := by
          rw [mul_pow]; ring

end Helpers

/-! ### 3. Intermediate stochastic asymptotics -/

section IntermediateAsymptotics

variable {Ω : Type*} [MeasurableSpace Ω] {Z : ℤ × ℤ → Ω → ℝ} {P : Measure Ω}

/-- Convergence in probability `N⁻¹ ‖W_N‖ → 0` for any stationary Gaussian field with constant
mean and absolutely summable covariance kernel. -/
theorem tendstoInMeasure_inv_mul_opNorm_centeredMatrix {θ : ℝ}
    (hZ : IsGaussianProcess Z P) (hstat : IsStationaryProcess Z P)
    (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ)
    (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|)) :
    TendstoInMeasure P (fun (N : ℕ) ω ↦ (N : ℝ)⁻¹ * ‖centeredMatrix Z P N ω‖) atTop 0 := by
  have htight := isTightFamily_inv_sqrt_mul_opNorm_centeredMatrix hZ hstat hmean hsum
  have hc : Tendsto (fun N : ℕ ↦ (Real.sqrt (N : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hzero := htight.tendstoInMeasure_smul_zero hc
  refine hzero.congr_left fun N ↦ Eventually.of_forall fun ω ↦ ?_
  simp only [smul_eq_mul, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg N)]

/-- High-probability operator-norm domination: for any `c > 0`, `P(‖W_N‖ < c N) → 1`. -/
theorem tendsto_measure_opNorm_lt_mul {θ : ℝ}
    (hZ : IsGaussianProcess Z P) (hstat : IsStationaryProcess Z P)
    (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ)
    (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|))
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ ↦ P {ω | ‖centeredMatrix Z P N ω‖ < c * (N : ℝ)}) atTop (𝓝 1) := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hinv := (tendstoInMeasure_iff_norm.mp
    (tendstoInMeasure_inv_mul_opNorm_centeredMatrix hZ hstat hmean hsum)) c hc
  refine tendsto_measure_one_of_compl_le (t := fun N ↦
      {ω | c ≤ ‖(N : ℝ)⁻¹ * ‖centeredMatrix Z P N ω‖ - 0‖}) hinv ?_
  filter_upwards [eventually_gt_atTop 0] with N hN ω hω
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, sub_zero, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (norm_nonneg _))] at hω ⊢
  have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [inv_mul_eq_div, le_div_iff₀ hNR]
  exact hω

/-- First-order law of large numbers for the largest eigenvalue: `N⁻¹ λ_1(A_N) → 2θ` in
`P`-probability. -/
theorem tendstoInMeasure_inv_mul_largestEigenvalue {θ : ℝ}
    (hZ : IsGaussianProcess Z P) (hstat : IsStationaryProcess Z P) (hθ : 0 < θ)
    (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ)
    (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|)) :
    TendstoInMeasure P (fun (N : ℕ) ω ↦ (N : ℝ)⁻¹ * largestEigenvalue Z N ω) atTop
      (fun _ ↦ 2 * θ) := by
  refine tendstoInMeasure_const_of_eventually_le_nonneg
    (tendstoInMeasure_inv_mul_opNorm_centeredMatrix hZ hstat hmean hsum) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN ω
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hweyl := abs_largestEigenvalue_sub_two_mul_le_opNorm hZ hmean hN hθ.le ω
  have hid : (N : ℝ)⁻¹ * largestEigenvalue Z N ω - 2 * θ =
      (N : ℝ)⁻¹ * (largestEigenvalue Z N ω - 2 * (N : ℝ) * θ) := by
    field_simp [hNR]
  rw [hid, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
  exact mul_le_mul_of_nonneg_left hweyl (inv_nonneg.mpr (Nat.cast_nonneg N))

/-- Inverse eigenvalue ratio limit: `2 N θ λ_1(A_N)⁻¹ → 1` in `P`-probability. -/
theorem tendstoInMeasure_two_mul_mul_inv_largestEigenvalue {θ : ℝ}
    (hZ : IsGaussianProcess Z P) (hstat : IsStationaryProcess Z P) (hθ : 0 < θ)
    (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ)
    (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|)) :
    TendstoInMeasure P
      (fun (N : ℕ) ω ↦ 2 * (N : ℝ) * θ * (largestEigenvalue Z N ω)⁻¹) atTop (fun _ ↦ 1) := by
  have hratio := tendstoInMeasure_const_div_of_pos (by positivity : 0 < 2 * θ)
    (tendstoInMeasure_inv_mul_largestEigenvalue hZ hstat hθ hmean hsum)
  refine hratio.congr_left fun N ↦ Eventually.of_forall fun ω ↦ ?_
  rw [mul_inv, inv_inv]
  ring

/-- Spectral-radius ratio limit: `λ_1(A_N)⁻¹ ‖W_N‖ → 0` in `P`-probability. -/
theorem tendstoInMeasure_inv_largestEigenvalue_mul_opNorm {θ : ℝ}
    (hZ : IsGaussianProcess Z P) (hstat : IsStationaryProcess Z P) (hθ : 0 < θ)
    (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ)
    (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|)) :
    TendstoInMeasure P
      (fun (N : ℕ) ω ↦ (largestEigenvalue Z N ω)⁻¹ * ‖centeredMatrix Z P N ω‖) atTop 0 := by
  have hop' := tendsto_measure_le_inv_mul_opNorm_zero
    (tendstoInMeasure_inv_mul_opNorm_centeredMatrix hZ hstat hmean hsum) hθ
  have hg : TendstoInMeasure P
      (fun (N : ℕ) ω ↦ θ⁻¹ * ((N : ℝ)⁻¹ * ‖centeredMatrix Z P N ω‖)) atTop 0 := by
    convert tendstoInMeasure_const_mul_left θ⁻¹ (a := (0 : ℝ))
      (tendstoInMeasure_inv_mul_opNorm_centeredMatrix hZ hstat hmean hsum)
    simp
  refine tendstoInMeasure_zero_of_bound_on_opNorm_lt hop' hg ?_
  filter_upwards [eventually_gt_atTop 0] with N hN ω hsmall
  have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlam_gt : (N : ℝ) * θ < largestEigenvalue Z N ω := by
    rw [largestEigenvalue_eq_rankOne_add hZ hmean N ω]
    exact lt_nthEigenvalue_zero_of_opNorm_lt hN hθ (isHermitian_centeredMatrix Z P N ω)
      (by linarith)
  have hlam_pos : 0 < largestEigenvalue Z N ω := (mul_pos hNR hθ).trans hlam_gt
  rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hlam_pos.le) (norm_nonneg _)),
    abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hθ.le)
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (norm_nonneg _)))]
  calc
    (largestEigenvalue Z N ω)⁻¹ * ‖centeredMatrix Z P N ω‖ ≤
        ((N : ℝ) * θ)⁻¹ * ‖centeredMatrix Z P N ω‖ :=
      mul_le_mul_of_nonneg_right (inv_anti₀ (mul_pos hNR hθ) hlam_gt.le) (norm_nonneg _)
    _ = θ⁻¹ * ((N : ℝ)⁻¹ * ‖centeredMatrix Z P N ω‖) := by rw [mul_inv]; ring

/-- High-probability invertibility of the shifted resolvent `λ_1(A_N) I - W_N`. -/
theorem tendsto_measure_isUnit_largestEigenvalue_sub_centeredMatrix {θ : ℝ}
    (hZ : IsGaussianProcess Z P) (hstat : IsStationaryProcess Z P) (hθ : 0 < θ)
    (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ)
    (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|)) :
    Tendsto
      (fun N : ℕ ↦ P {ω | IsUnit (largestEigenvalue Z N ω • (1 : Matrix (Fin N) (Fin N) ℝ) -
        centeredMatrix Z P N ω)})
      atTop (𝓝 1) := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  refine tendsto_measure_one_mono (tendsto_measure_opNorm_lt_mul hZ hstat hmean hsum hθ) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [largestEigenvalue_eq_rankOne_add hZ hmean N ω]
  exact isUnit_smul_one_sub_of_opNorm_lt hN hθ (isHermitian_centeredMatrix Z P N ω) (by linarith)

/-- Convergence in probability of the squared normalized top-eigenvector overlap
`N⁻¹ (1_N' v_N)² → 1` for any unit top-eigenvector family `v_N`. -/
theorem tendstoInMeasure_inv_mul_sq_onesVec_dotProduct {θ : ℝ}
    (hZ : IsGaussianProcess Z P) (hstat : IsStationaryProcess Z P) (hθ : 0 < θ)
    (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ)
    (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|))
    {v : (N : ℕ) → Ω → EuclideanSpace ℝ (Fin N)}
    (hv : ∀ N, 0 < N → ∀ ω, ‖v N ω‖ = 1 ∧
      symmGaussianMatrix Z N ω *ᵥ (v N ω).ofLp = largestEigenvalue Z N ω • (v N ω).ofLp) :
    TendstoInMeasure P (fun (N : ℕ) ω ↦ (N : ℝ)⁻¹ * (onesVec N ⬝ᵥ (v N ω).ofLp) ^ 2)
      atTop (fun _ ↦ 1) := by
  have hop : TendstoInMeasure P
      (fun (N : ℕ) ω ↦ θ⁻¹ * ((N : ℝ)⁻¹ * ‖centeredMatrix Z P N ω‖)) atTop 0 := by
    convert tendstoInMeasure_const_mul_left θ⁻¹ (a := (0 : ℝ))
      (tendstoInMeasure_inv_mul_opNorm_centeredMatrix hZ hstat hmean hsum)
    simp
  refine tendstoInMeasure_const_of_eventually_le_nonneg hop ?_
  filter_upwards [eventually_gt_atTop 0] with N hN ω
  obtain ⟨hv_norm, hv_eig⟩ := hv N hN ω
  rw [symmGaussianMatrix_eq_smul_allOnesMatrix_add_centeredMatrix hZ hmean N ω,
    largestEigenvalue_eq_rankOne_add hZ hmean N ω] at hv_eig
  have hover := abs_inv_mul_sq_onesVec_dotProduct_sub_one_le hN hθ
    (isHermitian_centeredMatrix Z P N ω) hv_norm hv_eig
  exact hover.trans_eq (by field_simp [hθ.ne'])

/-- Repaired unit top-eigenvector overlap: `N^{-1/2} |1_N' v_N| → 1` in `P`-probability for any
unit top-eigenvector family `v_N`. -/
theorem tendstoInMeasure_inv_sqrt_mul_abs_onesVec_dotProduct {θ : ℝ}
    (hZ : IsGaussianProcess Z P) (hstat : IsStationaryProcess Z P) (hθ : 0 < θ)
    (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ)
    (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|))
    {v : (N : ℕ) → Ω → EuclideanSpace ℝ (Fin N)}
    (hv : ∀ N, 0 < N → ∀ ω, ‖v N ω‖ = 1 ∧
      symmGaussianMatrix Z N ω *ᵥ (v N ω).ofLp = largestEigenvalue Z N ω • (v N ω).ofLp) :
    TendstoInMeasure P
      (fun (N : ℕ) ω ↦ (Real.sqrt (N : ℝ))⁻¹ * |onesVec N ⬝ᵥ (v N ω).ofLp|)
      atTop (fun _ ↦ 1) := by
  have hsq := tendstoInMeasure_inv_mul_sq_onesVec_dotProduct hZ hstat hθ hmean hsum hv
  have hsqrt := tendstoInMeasure_sqrt_of_nonneg
    (fun N ↦ Eventually.of_forall fun ω ↦
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (sq_nonneg _))
    (Eventually.of_forall fun _ ↦ zero_le_one) hsq
  refine hsqrt.congr (fun N ↦ Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun _ ↦ ?_)
  · rw [Real.sqrt_mul (inv_nonneg.mpr (Nat.cast_nonneg N)), Real.sqrt_inv, Real.sqrt_sq_eq_abs]
  · simp

/-- High-probability nonvanishing of the top-eigenvector overlap `1_N' v_N ≠ 0`. -/
theorem tendsto_measure_onesVec_dotProduct_ne_zero {θ : ℝ}
    (hZ : IsGaussianProcess Z P) (hstat : IsStationaryProcess Z P) (hθ : 0 < θ)
    (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ)
    (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|))
    {v : (N : ℕ) → Ω → EuclideanSpace ℝ (Fin N)}
    (hv : ∀ N, 0 < N → ∀ ω, ‖v N ω‖ = 1 ∧
      symmGaussianMatrix Z N ω *ᵥ (v N ω).ofLp = largestEigenvalue Z N ω • (v N ω).ofLp) :
    Tendsto (fun N : ℕ ↦ P {ω | onesVec N ⬝ᵥ (v N ω).ofLp ≠ 0}) atTop (𝓝 1) := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  refine tendsto_measure_one_mono (tendsto_measure_opNorm_lt_mul hZ hstat hmean hsum hθ) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  obtain ⟨hv_norm, hv_eig⟩ := hv N hN ω
  rw [symmGaussianMatrix_eq_smul_allOnesMatrix_add_centeredMatrix hZ hmean N ω,
    largestEigenvalue_eq_rankOne_add hZ hmean N ω] at hv_eig
  exact onesVec_dotProduct_ne_zero_of_opNorm_lt hN hθ (isHermitian_centeredMatrix Z P N ω)
    (by linarith) hv_norm hv_eig

private lemma tendstoInDistribution_two_mul_inv_largestEigenvalue_mul_linear_of_base
    [IsProbabilityMeasure P] {θ : ℝ} (hZ : IsGaussianProcess Z P) (hstat : IsStationaryProcess Z P)
    (hθ : 0 < θ) (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ)
    (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|))
    (hbase : TendstoInDistribution
      (fun (N : ℕ) (ω : Ω) ↦ (N : ℝ)⁻¹ * (onesVec N ⬝ᵥ (centeredMatrix Z P N ω *ᵥ onesVec N)))
      atTop id (fun _ ↦ P) (gaussianReal 0 (asymptoticVar Z P).toNNReal)) :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ 2 * θ * (largestEigenvalue Z N ω)⁻¹ *
        (onesVec N ⬝ᵥ (centeredMatrix Z P N ω *ᵥ onesVec N)))
      atTop id (fun _ ↦ P) (gaussianReal 0 (asymptoticVar Z P).toNNReal) := by
  have hratio := tendstoInMeasure_two_mul_mul_inv_largestEigenvalue hZ hstat hθ hmean hsum
  have hratio_meas : ∀ N : ℕ, AEMeasurable
      (fun ω ↦ 2 * (N : ℝ) * θ * (largestEigenvalue Z N ω)⁻¹) P :=
    fun N ↦ ((aemeasurable_largestEigenvalue hZ N).inv).const_mul _
  have hslutsky := hbase.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ ↦ p.2 * p.1) (by fun_prop) hratio hratio_meas
  have hprod_eq :
      (fun (N : ℕ) ω ↦ (2 * (N : ℝ) * θ * (largestEigenvalue Z N ω)⁻¹) *
        ((N : ℝ)⁻¹ * (onesVec N ⬝ᵥ (centeredMatrix Z P N ω *ᵥ onesVec N)))) =
      fun (N : ℕ) ω ↦ 2 * θ * (largestEigenvalue Z N ω)⁻¹ *
        (onesVec N ⬝ᵥ (centeredMatrix Z P N ω *ᵥ onesVec N)) := by
    ext N ω
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp only [dotProduct, Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    · have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      field_simp [hNR]
  simpa only [Function.comp_def, one_mul, hprod_eq] using hslutsky

/-- Weak Gaussian convergence of the linear Neumann term
`2θ λ_1(A_N)⁻¹ (1_N' W_N 1_N) ⇒ N(0, σ²)`. -/
theorem tendstoInDistribution_two_mul_inv_largestEigenvalue_mul_linear [IsProbabilityMeasure P]
    {θ : ℝ} (hZ : IsGaussianProcess Z P) (hstat : IsStationaryProcess Z P) (hθ : 0 < θ)
    (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ)
    (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|)) :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ 2 * θ * (largestEigenvalue Z N ω)⁻¹ *
        (onesVec N ⬝ᵥ (centeredMatrix Z P N ω *ᵥ onesVec N)))
      atTop id (fun _ ↦ P) (gaussianReal 0 (asymptoticVar Z P).toNNReal) :=
  tendstoInDistribution_two_mul_inv_largestEigenvalue_mul_linear_of_base hZ hstat hθ hmean hsum
    (tendstoInDistribution_inv_mul_onesVec_centeredMatrix hZ hstat hmean hsum)

/-- Convergence in probability of the quadratic Neumann term
`2θ λ_1(A_N)⁻² (1_N' W_N² 1_N) → α`. -/
theorem tendstoInMeasure_two_mul_inv_sq_largestEigenvalue_mul_sq {θ : ℝ}
    (hZ : IsGaussianProcess Z P) (hstat : IsStationaryProcess Z P) (hθ : 0 < θ)
    (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ)
    (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|)) :
    TendstoInMeasure P
      (fun (N : ℕ) ω ↦ 2 * θ * (largestEigenvalue Z N ω)⁻¹ ^ 2 *
        (onesVec N ⬝ᵥ ((centeredMatrix Z P N ω ^ 2) *ᵥ onesVec N)))
      atTop (fun _ ↦ asymptoticMean Z P θ) := by
  have hratio_sq := tendstoInMeasure_const_pow
    (tendstoInMeasure_two_mul_mul_inv_largestEigenvalue hZ hstat hθ hmean hsum) 2
  have hquad := tendstoInMeasure_inv_sq_mul_onesVec_centeredMatrix_sq hZ hstat hθ hmean hsum
  have hprod := tendstoInMeasure_const_mul_left (2 * θ)⁻¹
    (tendstoInMeasure_const_mul_const hratio_sq hquad)
  have hlim_eq : (2 * θ)⁻¹ * (1 ^ 2 * (2 * asymptoticMean Z P θ * θ)) = asymptoticMean Z P θ := by
    field_simp [hθ.ne']
  rw [hlim_eq] at hprod
  refine tendstoInMeasure_const_congr_eventually hprod ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  ext ω
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp [hNR, hθ.ne']

/-- Vanishing in probability of the cubic Neumann remainder term
`2θ λ_1(A_N)⁻³ (1_N' W_N³ (I - λ_1(A_N)⁻¹ W_N)⁻¹ 1_N) → 0`. -/
theorem tendstoInMeasure_cubic_neumann_remainder {θ : ℝ}
    (hZ : IsGaussianProcess Z P) (hstat : IsStationaryProcess Z P) (hθ : 0 < θ)
    (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ)
    (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|)) :
    TendstoInMeasure P
      (fun (N : ℕ) ω ↦ 2 * θ * (largestEigenvalue Z N ω)⁻¹ ^ 3 *
        (onesVec N ⬝ᵥ ((centeredMatrix Z P N ω ^ 3 * ((1 : Matrix (Fin N) (Fin N) ℝ) -
          (largestEigenvalue Z N ω)⁻¹ • centeredMatrix Z P N ω)⁻¹) *ᵥ onesVec N)))
      atTop 0 := by
  have htight := isTightFamily_inv_sqrt_mul_opNorm_centeredMatrix hZ hstat hmean hsum
  have hc : Tendsto (fun N : ℕ ↦ (4 * θ * θ⁻¹ ^ 3) * (Real.sqrt (N : ℝ))⁻¹) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun N : ℕ ↦ (Real.sqrt (N : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa only [mul_zero] using hsqrt.const_mul (4 * θ * θ⁻¹ ^ 3)
  have hg := tendstoInMeasure_zero_of_tight_mul htight hc 3
  have hop' := tendsto_measure_le_inv_mul_opNorm_zero
    (tendstoInMeasure_inv_mul_opNorm_centeredMatrix hZ hstat hmean hsum) (half_pos hθ)
  refine tendstoInMeasure_zero_of_bound_on_opNorm_lt hop' hg ?_
  filter_upwards [eventually_gt_atTop 0] with N hN ω hsmall
  have hrem := abs_neumann_remainder_le_of_opNorm_lt hZ hmean hN hθ ω hsmall 3
  have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hpow : ((N : ℝ) * (N : ℝ)⁻¹ ^ 3 * ‖centeredMatrix Z P N ω‖ ^ 3) =
      (Real.sqrt (N : ℝ))⁻¹ *
        ‖(Real.sqrt (N : ℝ))⁻¹ * ‖centeredMatrix Z P N ω‖‖ ^ 3 := by
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _)),
      mul_pow]
    have hsqrt_sq : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) := Real.sq_sqrt hNR.le
    calc
      (N : ℝ) * (N : ℝ)⁻¹ ^ 3 * ‖centeredMatrix Z P N ω‖ ^ 3 =
          ((N : ℝ) ^ 2)⁻¹ * ‖centeredMatrix Z P N ω‖ ^ 3 := by field_simp [hNR.ne']
      _ = ((Real.sqrt (N : ℝ) ^ 2) ^ 2)⁻¹ * ‖centeredMatrix Z P N ω‖ ^ 3 := by rw [hsqrt_sq]
      _ = (Real.sqrt (N : ℝ))⁻¹ * ((Real.sqrt (N : ℝ))⁻¹ ^ 3 * ‖centeredMatrix Z P N ω‖ ^ 3) := by
          ring
  refine hrem.trans ?_
  rw [hpow, ← mul_assoc]
  exact le_abs_self _

end IntermediateAsymptotics

/-! ### 4. Main theorem and `ℕ+`-indexed `eigenvalues₀` corollary -/

section MainTheorem

variable {Ω : Type*} [MeasurableSpace Ω] {Z : ℤ × ℤ → Ω → ℝ} {P : Measure Ω}

private lemma tendstoInDistribution_inv_mul_onesVec_of_tendsto_var [IsProbabilityMeasure P]
    {θ : ℝ} (hZ : IsGaussianProcess Z P) (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ)
    (hσ_nonneg : 0 ≤ asymptoticVar Z P)
    (hv_tendsto : Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ 2)⁻¹ *
      Var[fun ω ↦ onesVec N ⬝ᵥ (centeredMatrix Z P N ω *ᵥ onesVec N); P])
      atTop (𝓝 (asymptoticVar Z P))) :
    TendstoInDistribution
      (fun (N : ℕ) (ω : Ω) ↦ (N : ℝ)⁻¹ * (onesVec N ⬝ᵥ (centeredMatrix Z P N ω *ᵥ onesVec N)))
      atTop id (fun _ ↦ P) (gaussianReal 0 (asymptoticVar Z P).toNNReal) := by
  let Y : ℕ → Ω → ℝ :=
    fun N ω ↦ (N : ℝ)⁻¹ * (onesVec N ⬝ᵥ (centeredMatrix Z P N ω *ᵥ onesVec N))
  let v : ℕ → ℝ := fun N ↦ Var[Y N; P]
  let σ2 : ℝ := asymptoticVar Z P
  have hLaw (N : ℕ) : HasLaw (Y N) (gaussianReal 0 (v N).toNNReal) P := by
    have hq := gaussianReal_const_mul
      (hasLaw_quadForm_centeredMatrix hZ hmean N (WithLp.toLp 2 (onesVec N))) (N : ℝ)⁻¹
    have hv_eq :
        NNReal.mk ((N : ℝ)⁻¹ ^ 2) (sq_nonneg _) *
          (Var[fun ω ↦ onesVec N ⬝ᵥ (centeredMatrix Z P N ω *ᵥ onesVec N); P]).toNNReal =
        (v N).toNNReal := by
      apply NNReal.coe_injective
      simp only [NNReal.coe_mul, NNReal.coe_mk, v, Y, variance_const_mul]
      rw [Real.coe_toNNReal _ (variance_nonneg _ _),
        Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) (variance_nonneg _ _))]
    rw [mul_zero, hv_eq] at hq
    exact hq
  have hv_lim : Tendsto v atTop (𝓝 σ2) := by
    have hv_eq : v = fun N : ℕ ↦ ((N : ℝ) ^ 2)⁻¹ *
        Var[fun ω ↦ onesVec N ⬝ᵥ (centeredMatrix Z P N ω *ᵥ onesVec N); P] := by
      ext N; simp [v, Y, variance_const_mul, inv_pow]
    rwa [hv_eq]
  let ν : Measure ℝ := gaussianReal 0 1
  have hscale_map {r : ℝ} (hr : 0 ≤ r) :
      ν.map (fun z : ℝ ↦ Real.sqrt r * z) = gaussianReal 0 r.toNNReal := by
    have h := gaussianReal_map_const_mul (μ := 0) (v := 1) (Real.sqrt r)
    simp only [mul_zero, mul_one] at h
    refine h.trans (congrArg (gaussianReal 0) ?_)
    ext; simp [Real.sq_sqrt hr, Real.coe_toNNReal r hr]
  have hmodel :
      TendstoInDistribution (fun (N : ℕ) (z : ℝ) ↦ Real.sqrt (v N) * z) atTop
        (fun z : ℝ ↦ Real.sqrt σ2 * z) (fun _ ↦ ν) ν :=
    tendstoInDistribution_of_ae_tendsto (fun _ ↦ by fun_prop) (by fun_prop)
      (Eventually.of_forall fun z ↦
        (Real.continuous_sqrt.continuousAt.tendsto.comp hv_lim).mul tendsto_const_nhds)
  refine ⟨fun N ↦ (hLaw N).aemeasurable, measurable_id.aemeasurable, ?_⟩
  have hlim_eq :
      (⟨ν.map (fun z : ℝ ↦ Real.sqrt σ2 * z), inferInstance⟩ : ProbabilityMeasure ℝ) =
        ⟨(gaussianReal 0 σ2.toNNReal).map id, inferInstance⟩ := by
    apply Subtype.ext
    change ν.map (fun z : ℝ ↦ Real.sqrt σ2 * z) = (gaussianReal 0 σ2.toNNReal).map id
    rw [hscale_map hσ_nonneg, Measure.map_id]
  rw [← hlim_eq]
  refine hmodel.tendsto.congr fun N ↦ Subtype.ext ?_
  change ν.map (fun z : ℝ ↦ Real.sqrt (v N) * z) = P.map (Y N)
  rw [hscale_map (variance_nonneg _ _), (hLaw N).map_eq]

private lemma tendstoInDistribution_largestEigenvalue_sub_of_linear [IsProbabilityMeasure P]
    {θ : ℝ} (hZ : IsGaussianProcess Z P) (hstat : IsStationaryProcess Z P) (hθ : 0 < θ)
    (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ)
    (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|))
    (hlin : TendstoInDistribution
      (fun (N : ℕ) ω ↦ 2 * θ * (largestEigenvalue Z N ω)⁻¹ *
        (onesVec N ⬝ᵥ (centeredMatrix Z P N ω *ᵥ onesVec N)))
      atTop id (fun _ ↦ P) (gaussianReal 0 (asymptoticVar Z P).toNNReal)) :
    TendstoInDistribution
      (fun (N : ℕ) (ω : Ω) ↦ largestEigenvalue Z N ω - 2 * (N : ℝ) * θ)
      atTop id (fun _ ↦ P)
      (gaussianReal (asymptoticMean Z P θ) (asymptoticVar Z P).toNNReal) := by
  let L : ℕ → Ω → ℝ := fun N ω ↦ 2 * θ * (largestEigenvalue Z N ω)⁻¹ *
    (onesVec N ⬝ᵥ (centeredMatrix Z P N ω *ᵥ onesVec N))
  let Q₂ : ℕ → Ω → ℝ := fun N ω ↦ 2 * θ * (largestEigenvalue Z N ω)⁻¹ ^ 2 *
    (onesVec N ⬝ᵥ ((centeredMatrix Z P N ω ^ 2) *ᵥ onesVec N))
  let R₃ : ℕ → Ω → ℝ := fun N ω ↦ 2 * θ * (largestEigenvalue Z N ω)⁻¹ ^ 3 *
    (onesVec N ⬝ᵥ ((centeredMatrix Z P N ω ^ 3 * ((1 : Matrix (Fin N) (Fin N) ℝ) -
      (largestEigenvalue Z N ω)⁻¹ • centeredMatrix Z P N ω)⁻¹) *ᵥ onesVec N))
  have hQ₂_lim := tendstoInMeasure_two_mul_inv_sq_largestEigenvalue_mul_sq hZ hstat hθ hmean hsum
  have hQ₂_meas : ∀ N, AEMeasurable (Q₂ N) P := fun N ↦
    (((aemeasurable_largestEigenvalue hZ N).inv.pow_const 2).const_mul (2 * θ)).mul
      (aemeasurable_onesVec_centeredMatrix_pow hZ N 2)
  have hLQ₂_shift := hlin.add_of_tendstoInMeasure_const hQ₂_lim hQ₂_meas
  have hLQ₂_tend := hLQ₂_shift.tendsto
  have hlim_eq :
      (⟨(gaussianReal 0 (asymptoticVar Z P).toNNReal).map
          (fun x ↦ id x + asymptoticMean Z P θ), inferInstance⟩ : ProbabilityMeasure ℝ) =
        ⟨(gaussianReal (asymptoticMean Z P θ) (asymptoticVar Z P).toNNReal).map id,
          inferInstance⟩ := by
    apply Subtype.ext
    change (gaussianReal 0 (asymptoticVar Z P).toNNReal).map
        (fun x ↦ id x + asymptoticMean Z P θ) =
      (gaussianReal (asymptoticMean Z P θ) (asymptoticVar Z P).toNNReal).map id
    simp only [Measure.map_id, id_eq, gaussianReal_map_add_const, zero_add]
  rw [hlim_eq] at hLQ₂_tend
  have hLQ₂ :
      TendstoInDistribution (fun N ω ↦ L N ω + Q₂ N ω) atTop id (fun _ ↦ P)
        (gaussianReal (asymptoticMean Z P θ) (asymptoticVar Z P).toNNReal) :=
    ⟨hLQ₂_shift.forall_aemeasurable, measurable_id.aemeasurable, hLQ₂_tend⟩
  have hR₃ := tendstoInMeasure_cubic_neumann_remainder hZ hstat hθ hmean hsum
  have hop' := tendsto_measure_le_inv_mul_opNorm_zero
    (tendstoInMeasure_inv_mul_opNorm_centeredMatrix hZ hstat hmean hsum) hθ
  have hdiff_zero :
      TendstoInMeasure P
        ((fun (N : ℕ) (ω : Ω) ↦ largestEigenvalue Z N ω - 2 * (N : ℝ) * θ) -
          fun N ω ↦ L N ω + Q₂ N ω) atTop 0 := by
    refine tendstoInMeasure_zero_of_bound_on_opNorm_lt hop' hR₃ ?_
    filter_upwards [eventually_gt_atTop 0] with N hN ω hsmall
    have hexp := nthEigenvalue_zero_neumann_expansion_cubic hN hθ
      (isHermitian_centeredMatrix Z P N ω) (by linarith)
    rw [← largestEigenvalue_eq_rankOne_add hZ hmean N ω] at hexp
    have heq : (largestEigenvalue Z N ω - 2 * (N : ℝ) * θ) - (L N ω + Q₂ N ω) = R₃ N ω := by
      dsimp only [L, Q₂, R₃]
      linarith
    simp only [Pi.sub_apply, heq]
    exact le_rfl
  exact tendstoInDistribution_of_tendstoInMeasure_sub
    (fun N ω ↦ largestEigenvalue Z N ω - 2 * (N : ℝ) * θ) id hLQ₂ hdiff_zero
    fun N ↦ (aemeasurable_largestEigenvalue hZ N).sub_const _

/-- **Main Weak-Convergence Theorem**: for a stationary Gaussian field `Z` on `ℤ × ℤ` with
positive mean `θ > 0` and absolutely summable covariance kernel having nonzero total sum,
`λ_1(A_N) - 2 N θ` converges in distribution to `N(α, σ²)`. -/
theorem tendstoInDistribution_largestEigenvalue_sub [IsProbabilityMeasure P] {θ : ℝ}
    (hZ : IsGaussianProcess Z P) (hstat : IsStationaryProcess Z P) (hθ : 0 < θ)
    (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ)
    (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|))
    (hsum_ne : (∑' i : ℤ, ∑' j : ℤ, covKernel Z P i j) ≠ 0) :
    TendstoInDistribution
      (fun (N : ℕ) (ω : Ω) ↦ largestEigenvalue Z N ω - 2 * (N : ℝ) * θ)
      atTop id (fun _ ↦ P)
      (gaussianReal (asymptoticMean Z P θ) (asymptoticVar Z P).toNNReal) := by
  have hσ_pos : 0 < asymptoticVar Z P := asymptoticVar_pos hZ hstat hsum hsum_ne
  have hequiv := isEquivalent_variance_onesVec_centeredMatrix hZ hstat hmean hsum hsum_ne
  have hdiv := (isEquivalent_iff_tendsto_one
    (eventually_gt_atTop 0 |>.mono fun N hN ↦ mul_ne_zero
      (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hN.ne')) hσ_pos.ne')).mp hequiv
  have hv_tendsto :
      Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ 2)⁻¹ *
        Var[fun ω ↦ onesVec N ⬝ᵥ (centeredMatrix Z P N ω *ᵥ onesVec N); P])
        atTop (𝓝 (asymptoticVar Z P)) := by
    refine (hdiv.mul_const (asymptoticVar Z P)).congr' ?_ |>.trans (by rw [one_mul])
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    simp only [Pi.div_apply]
    field_simp [hNR, hσ_pos.ne']
  have hbase := tendstoInDistribution_inv_mul_onesVec_of_tendsto_var hZ hmean hσ_pos.le hv_tendsto
  have hlin := tendstoInDistribution_two_mul_inv_largestEigenvalue_mul_linear_of_base
    hZ hstat hθ hmean hsum hbase
  exact tendstoInDistribution_largestEigenvalue_sub_of_linear hZ hstat hθ hmean hsum hlin

/-- Pure-`eigenvalues₀` `ℕ+`-indexed corollary of the main weak-convergence theorem: the pushforward
laws of `(symmGaussianMatrix Z N ω).eigenvalues₀ 0 - 2 N θ` converge weakly in
`ProbabilityMeasure ℝ` to `N(α, σ²)`. -/
theorem tendsto_probabilityMeasure_eigenvalues₀_zero_sub [IsProbabilityMeasure P] {θ : ℝ}
    (hZ : IsGaussianProcess Z P) (hstat : IsStationaryProcess Z P) (hθ : 0 < θ)
    (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ)
    (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|))
    (hsum_ne : (∑' i : ℤ, ∑' j : ℤ, covKernel Z P i j) ≠ 0) :
    Tendsto
      (fun N : ℕ+ ↦
        (P.map (fun ω ↦
            (isHermitian_symmGaussianMatrix Z (N : ℕ) ω).eigenvalues₀
              ⟨0, by simp [N.pos]⟩ - 2 * ((N : ℕ) : ℝ) * θ)).toProbabilityMeasure)
      atTop
      (𝓝 (gaussianReal (asymptoticMean Z P θ)
        (asymptoticVar Z P).toNNReal).toProbabilityMeasure) := by
  have hmain := (tendstoInDistribution_largestEigenvalue_sub hZ hstat hθ hmean hsum hsum_ne).tendsto
  have hcoe : Tendsto (fun N : ℕ+ ↦ (N : ℕ)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun n ↦
      ⟨⟨max n 1, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right n 1)⟩,
        fun k hk ↦ le_trans (le_max_left _ _) hk⟩
  have hcomp := hmain.comp hcoe
  have hlim_eq :
      (⟨(gaussianReal (asymptoticMean Z P θ) (asymptoticVar Z P).toNNReal).map id,
          inferInstance⟩ : ProbabilityMeasure ℝ) =
        (gaussianReal (asymptoticMean Z P θ)
          (asymptoticVar Z P).toNNReal).toProbabilityMeasure := by
    apply Subtype.ext
    exact Measure.map_id
  rw [hlim_eq] at hcomp
  refine hcomp.congr fun N ↦ Subtype.ext ?_
  change P.map (fun ω ↦ largestEigenvalue Z (N : ℕ) ω - 2 * ((N : ℕ) : ℝ) * θ) =
    P.map (fun ω ↦
      (isHermitian_symmGaussianMatrix Z (N : ℕ) ω).eigenvalues₀ ⟨0, by simp [N.pos]⟩ -
        2 * ((N : ℕ) : ℝ) * θ)
  congr 1 with ω
  rw [largestEigenvalue_eq_eigenvalues₀ Z N.pos ω]

end MainTheorem

/-! ### 5. Degenerate-sum, independent Wigner, and generalized growth remarks -/

section Remarks

variable {Ω : Type*} [MeasurableSpace Ω] {Z : ℤ × ℤ → Ω → ℝ} {P : Measure Ω}

/-- **Repaired Degenerate-Sum Limit**: when the total covariance sum vanishes
(`∑' i, ∑' j, R(i, j) = 0`), `λ_1(A_N) - 2 N θ` converges in `P`-probability to `α` (rather than
identically to `0`). -/
theorem tendstoInMeasure_largestEigenvalue_sub_of_tsum_covKernel_eq_zero {θ : ℝ}
    (hZ : IsGaussianProcess Z P) (hstat : IsStationaryProcess Z P) (hθ : 0 < θ)
    (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ)
    (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|))
    (htsum_zero : (∑' i : ℤ, ∑' j : ℤ, covKernel Z P i j) = 0) :
    TendstoInMeasure P (fun (N : ℕ) (ω : Ω) ↦ largestEigenvalue Z N ω - 2 * (N : ℝ) * θ)
      atTop (fun _ ↦ asymptoticMean Z P θ) := by
  let L : ℕ → Ω → ℝ := fun N ω ↦ 2 * θ * (largestEigenvalue Z N ω)⁻¹ *
    (onesVec N ⬝ᵥ (centeredMatrix Z P N ω *ᵥ onesVec N))
  let Q₂ : ℕ → Ω → ℝ := fun N ω ↦ 2 * θ * (largestEigenvalue Z N ω)⁻¹ ^ 2 *
    (onesVec N ⬝ᵥ ((centeredMatrix Z P N ω ^ 2) *ᵥ onesVec N))
  let R₃ : ℕ → Ω → ℝ := fun N ω ↦ 2 * θ * (largestEigenvalue Z N ω)⁻¹ ^ 3 *
    (onesVec N ⬝ᵥ ((centeredMatrix Z P N ω ^ 3 * ((1 : Matrix (Fin N) (Fin N) ℝ) -
      (largestEigenvalue Z N ω)⁻¹ • centeredMatrix Z P N ω)⁻¹) *ᵥ onesVec N))
  have hratio := tendstoInMeasure_two_mul_mul_inv_largestEigenvalue hZ hstat hθ hmean hsum
  have hlin_zero := tendstoInMeasure_inv_mul_onesVec_centeredMatrix_zero_of_tsum_eq_zero
    hZ hstat hmean hsum htsum_zero
  have hL : TendstoInMeasure P L atTop 0 := by
    have hprod :
        TendstoInMeasure P
          (fun (N : ℕ) ω ↦ (2 * (N : ℝ) * θ * (largestEigenvalue Z N ω)⁻¹) *
            ((N : ℝ)⁻¹ * (onesVec N ⬝ᵥ (centeredMatrix Z P N ω *ᵥ onesVec N))))
          atTop 0 := by
      convert tendstoInMeasure_const_mul_const (b := (0 : ℝ)) hratio hlin_zero
      simp
    refine hprod.congr_left fun N ↦ Eventually.of_forall fun ω ↦ ?_
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp only [L, dotProduct, Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    · have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      dsimp only [L]
      field_simp [hNR]
  have hQ₂ := tendstoInMeasure_two_mul_inv_sq_largestEigenvalue_mul_sq hZ hstat hθ hmean hsum
  have hR₃ := tendstoInMeasure_cubic_neumann_remainder hZ hstat hθ hmean hsum
  have hsum_lim :
      TendstoInMeasure P (fun N ω ↦ L N ω + Q₂ N ω + R₃ N ω) atTop
        (fun _ ↦ asymptoticMean Z P θ) := by
    have h1 : TendstoInMeasure P (fun N ω ↦ L N ω + Q₂ N ω) atTop
        (fun _ ↦ asymptoticMean Z P θ) := by
      convert tendstoInMeasure_const_add (a := (0 : ℝ)) hL hQ₂
      simp
    convert tendstoInMeasure_const_add (b := (0 : ℝ)) h1 hR₃
    simp
  have hop := (tendstoInMeasure_iff_norm.mp
    (tendstoInMeasure_inv_mul_opNorm_centeredMatrix hZ hstat hmean hsum)) θ hθ
  have hsub :
      TendstoInMeasure P
        (fun N ω ↦ (largestEigenvalue Z N ω - 2 * (N : ℝ) * θ) - (L N ω + Q₂ N ω + R₃ N ω))
        atTop 0 := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hop
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    refine measure_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (norm_nonneg _))] at hω ⊢
    by_contra hlt
    push Not at hlt
    have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
    have hsmall : ‖centeredMatrix Z P N ω‖ < (N : ℝ) * θ := by
      have hmul := mul_lt_mul_of_pos_left hlt hNR
      rwa [← mul_assoc, mul_inv_cancel₀ hNR.ne', one_mul] at hmul
    have hexp := nthEigenvalue_zero_neumann_expansion_cubic hN hθ
      (isHermitian_centeredMatrix Z P N ω) hsmall
    rw [← largestEigenvalue_eq_rankOne_add hZ hmean N ω] at hexp
    have hzero : (largestEigenvalue Z N ω - 2 * (N : ℝ) * θ) - (L N ω + Q₂ N ω + R₃ N ω) = 0 := by
      dsimp only [L, Q₂, R₃]
      linarith
    rw [hzero, abs_zero] at hω
    exact not_lt_of_ge hω hε
  convert tendstoInMeasure_const_add (b := (0 : ℝ)) hsum_lim hsub using 2
  · simp
  · simp

/-- When `∑' i, ∑' j, R(i, j) = 0`, `λ_1(A_N) - 2 N θ` converges in `P`-probability to `0` if and
only if `asymptoticMean Z P θ = 0`. -/
theorem tendstoInMeasure_largestEigenvalue_sub_zero_iff_of_tsum_covKernel_eq_zero {θ : ℝ}
    (hZ : IsGaussianProcess Z P) (hstat : IsStationaryProcess Z P) (hθ : 0 < θ)
    (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ)
    (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|))
    (htsum_zero : (∑' i : ℤ, ∑' j : ℤ, covKernel Z P i j) = 0) :
    TendstoInMeasure P (fun (N : ℕ) (ω : Ω) ↦ largestEigenvalue Z N ω - 2 * (N : ℝ) * θ)
      atTop 0 ↔ asymptoticMean Z P θ = 0 := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hlim := tendstoInMeasure_largestEigenvalue_sub_of_tsum_covKernel_eq_zero
    hZ hstat hθ hmean hsum htsum_zero
  constructor
  · intro hzero
    obtain ⟨_, hω⟩ := (tendstoInMeasure_ae_unique hzero hlim).exists
    exact hω.symm
  · intro hα
    rw [hα] at hlim
    exact hlim

/-- Asymptotic mean formula `α = (2θ)⁻¹ η²` for an uncorrelated stationary Gaussian kernel with
`R(0, 0) = η² / 2` and `R(i, j) = 0` off `(0, 0)`. -/
theorem asymptoticMean_eq_of_iid_covKernel (Z : ℤ × ℤ → Ω → ℝ) (P : Measure Ω) (θ η : ℝ)
    (hR0 : covKernel Z P 0 0 = η ^ 2 / 2)
    (hR_off : ∀ i j : ℤ, (i ≠ 0 ∨ j ≠ 0) → covKernel Z P i j = 0) :
    asymptoticMean Z P θ = (2 * θ)⁻¹ * η ^ 2 := by
  rw [asymptoticMean_def, tsum_eq_single (0 : ℤ)]
  · rw [hR0]; ring
  · intro i hi
    rw [hR_off i 0 (Or.inl hi), hR_off 0 i (Or.inr hi), add_zero]

/-- Asymptotic variance formula `σ² = 2 η²` for an uncorrelated stationary Gaussian kernel with
`R(0, 0) = η² / 2` and `R(i, j) = 0` off `(0, 0)`. -/
theorem asymptoticVar_eq_of_iid_covKernel (Z : ℤ × ℤ → Ω → ℝ) (P : Measure Ω) (η : ℝ)
    (hR0 : covKernel Z P 0 0 = η ^ 2 / 2)
    (hR_off : ∀ i j : ℤ, (i ≠ 0 ∨ j ≠ 0) → covKernel Z P i j = 0) :
    asymptoticVar Z P = 2 * η ^ 2 := by
  rw [asymptoticVar_def, tsum_eq_single (0 : ℤ)]
  · rw [tsum_eq_single (0 : ℤ)]
    · rw [hR0]; ring
    · intro j hj; exact hR_off 0 j (Or.inr hj)
  · intro i hi
    simp [fun j ↦ hR_off i j (Or.inl hi)]

/-- **Independent Wigner Specialization**: for any stationary Gaussian field with mean `θ > 0` and
uncorrelated kernel `R(0, 0) = η² / 2` (`η ≠ 0`, `R(i, j) = 0` otherwise),
`λ_1(A_N) - 2 N θ` converges in distribution to `N((2θ)⁻¹ η², 2η²)`. -/
theorem tendstoInDistribution_largestEigenvalue_of_iid_covKernel [IsProbabilityMeasure P] {θ : ℝ}
    (hZ : IsGaussianProcess Z P) (hstat : IsStationaryProcess Z P) (hθ : 0 < θ)
    (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ) {η : ℝ} (hη : η ≠ 0)
    (hR0 : covKernel Z P 0 0 = η ^ 2 / 2)
    (hR_off : ∀ i j : ℤ, (i ≠ 0 ∨ j ≠ 0) → covKernel Z P i j = 0) :
    TendstoInDistribution
      (fun (N : ℕ) (ω : Ω) ↦ largestEigenvalue Z N ω - 2 * (N : ℝ) * θ)
      atTop id (fun _ ↦ P)
      (gaussianReal ((2 * θ)⁻¹ * η ^ 2)
        (NNReal.mk (2 * η ^ 2) (mul_nonneg zero_le_two (sq_nonneg η)))) := by
  have hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|) := by
    refine summable_of_ne_finset_zero (s := {(0, 0)}) fun p hp ↦ ?_
    have hp0 : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hp (by simp [Prod.ext_iff, h.1, h.2])
    rw [hR_off p.1 p.2 hp0, abs_zero]
  have hα := asymptoticMean_eq_of_iid_covKernel Z P θ η hR0 hR_off
  have hσ := asymptoticVar_eq_of_iid_covKernel Z P η hR0 hR_off
  have hsum_ne : (∑' i : ℤ, ∑' j : ℤ, covKernel Z P i j) ≠ 0 := by
    intro hzero
    have hvar_zero : asymptoticVar Z P = 0 := by rw [asymptoticVar_def, hzero, mul_zero]
    rw [hσ] at hvar_zero
    exact (by positivity : 0 < 2 * η ^ 2).ne' hvar_zero
  have hmain := tendstoInDistribution_largestEigenvalue_sub hZ hstat hθ hmean hsum hsum_ne
  have hnn :
      (asymptoticVar Z P).toNNReal =
        NNReal.mk (2 * η ^ 2) (mul_nonneg zero_le_two (sq_nonneg η)) := by
    apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ (asymptoticVar_nonneg hZ hstat hsum), hσ]
    rfl
  rwa [hα, hnn] at hmain

/-- **Generalized Slow-Growth Neumann Remainder**: whenever `‖W_N‖ = O_P(N^{1 - ε})` for some
`ε > 0`, the `(n + 1)`-th order Neumann remainder with `n = ⌊1 / ε⌋` vanishes in
`P`-probability. -/
theorem tendstoInMeasure_neumann_remainder_of_isTightFamily_rpow {θ : ℝ}
    (hZ : IsGaussianProcess Z P) (hθ : 0 < θ)
    (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ) {ε : ℝ} (hε₀ : 0 < ε)
    (htight : IsTightFamily P atTop
      (fun (N : ℕ) ω ↦ ((N : ℝ) ^ (1 - ε))⁻¹ * ‖centeredMatrix Z P N ω‖)) :
    TendstoInMeasure P
      (fun (N : ℕ) ω ↦ largestEigenvalue Z N ω -
        2 * θ * ∑ i ∈ Finset.range (Nat.floor (1 / ε) + 1),
          (largestEigenvalue Z N ω)⁻¹ ^ i *
            (onesVec N ⬝ᵥ ((centeredMatrix Z P N ω ^ i) *ᵥ onesVec N)))
      atTop 0 := by
  let n : ℕ := Nat.floor (1 / ε)
  let k : ℕ := n + 1
  have hinv_op :
      TendstoInMeasure P (fun (N : ℕ) ω ↦ (N : ℝ)⁻¹ * ‖centeredMatrix Z P N ω‖) atTop 0 := by
    have hc_op : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-ε)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hε₀).comp tendsto_natCast_atTop_atTop
    have hz := htight.tendstoInMeasure_smul_zero hc_op
    refine hz.congr_left fun N ↦ Eventually.of_forall fun ω ↦ ?_
    simp only [smul_eq_mul]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [Real.zero_rpow (neg_ne_zero.mpr hε₀.ne')]
    · have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
      have hrpow_inv : (N : ℝ) ^ (-ε) * ((N : ℝ) ^ (1 - ε))⁻¹ = (N : ℝ)⁻¹ := by
        rw [← Real.rpow_neg hNR.le, ← Real.rpow_add hNR]
        have hexp : -ε + -(1 - ε) = -1 := by ring
        rw [hexp, Real.rpow_neg_one]
      rw [← mul_assoc, hrpow_inv]
  have hop' := tendsto_measure_le_inv_mul_opNorm_zero hinv_op (half_pos hθ)
  have hk_gt : 1 / ε < (k : ℝ) := by
    simpa [k, n, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (1 / ε)
  have hexp_pos : 0 < (k : ℝ) * ε - 1 := by
    have h1 : 1 < (k : ℝ) * ε := (div_lt_iff₀ hε₀).mp hk_gt
    linarith
  have hc_rem : Tendsto (fun N : ℕ ↦ (4 * θ * θ⁻¹ ^ k) * (N : ℝ) ^ (1 - (k : ℝ) * ε))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-((k : ℝ) * ε - 1))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hexp_pos).comp tendsto_natCast_atTop_atTop
    simpa [neg_sub, mul_zero] using h1.const_mul (4 * θ * θ⁻¹ ^ k)
  have hg := tendstoInMeasure_zero_of_tight_mul htight hc_rem k
  refine tendstoInMeasure_zero_of_bound_on_opNorm_lt hop' hg ?_
  filter_upwards [eventually_gt_atTop 0] with N hN ω hsmall
  have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsmall_Nθ : ‖centeredMatrix Z P N ω‖ < (N : ℝ) * θ :=
    hsmall.trans (by nlinarith [hNR, hθ])
  have hW : (centeredMatrix Z P N ω).IsHermitian := isHermitian_centeredMatrix Z P N ω
  have hexp := nthEigenvalue_zero_neumann_expansion_nth_order hN hθ hW hsmall_Nθ n
  rw [← largestEigenvalue_eq_rankOne_add hZ hmean N ω] at hexp
  have hdiff_eq :
      largestEigenvalue Z N ω -
        2 * θ * ∑ i ∈ Finset.range k, (largestEigenvalue Z N ω)⁻¹ ^ i *
          (onesVec N ⬝ᵥ ((centeredMatrix Z P N ω ^ i) *ᵥ onesVec N)) =
      2 * θ * (largestEigenvalue Z N ω)⁻¹ ^ k *
        (onesVec N ⬝ᵥ ((centeredMatrix Z P N ω ^ k * ((1 : Matrix (Fin N) (Fin N) ℝ) -
          (largestEigenvalue Z N ω)⁻¹ • centeredMatrix Z P N ω)⁻¹) *ᵥ onesVec N)) := by
    dsimp only [k]
    linarith
  rw [hdiff_eq]
  have hrem := abs_neumann_remainder_le_of_opNorm_lt hZ hmean hN hθ ω hsmall k
  have hpow :
      ((N : ℝ) * (N : ℝ)⁻¹ ^ k * ‖centeredMatrix Z P N ω‖ ^ k) =
        (N : ℝ) ^ (1 - (k : ℝ) * ε) *
          ‖((N : ℝ) ^ (1 - ε))⁻¹ * ‖centeredMatrix Z P N ω‖‖ ^ k := by
    have hnorm_nonneg : 0 ≤ ((N : ℝ) ^ (1 - ε))⁻¹ * ‖centeredMatrix Z P N ω‖ :=
      mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hNR.le _)) (norm_nonneg _)
    rw [Real.norm_of_nonneg hnorm_nonneg, mul_pow,
      ← Real.rpow_natCast (((N : ℝ) ^ (1 - ε))⁻¹) k,
      ← Real.rpow_neg hNR.le, ← Real.rpow_mul hNR.le, ← mul_assoc, ← Real.rpow_add hNR]
    have hexp_eq : (1 - (k : ℝ) * ε) + -(1 - ε) * (k : ℝ) = 1 + -(k : ℝ) := by ring
    rw [hexp_eq, Real.rpow_add hNR, Real.rpow_one, Real.rpow_neg hNR.le,
      Real.rpow_natCast, inv_pow]
  refine hrem.trans ?_
  rw [hpow, ← mul_assoc]
  exact le_abs_self _

end Remarks

end Papers.arxiv_2409_05858
