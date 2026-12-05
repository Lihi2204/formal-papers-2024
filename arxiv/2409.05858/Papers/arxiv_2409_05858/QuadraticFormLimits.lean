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

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2409_05858.Setup

import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Moments.Variance

/-!
# Asymptotic Variance and Quadratic-Form Limits for Centered Gaussian Matrices

This module formalizes the asymptotic variance, Gaussian weak convergence, and quadratic-form law
of large numbers for the centered symmetric random matrix `W_N = A_N - E(A_N)` in Arijit
Chakrabarty, Rajat Subhra Hazra, and Moumanti Podder, *"Largest eigenvalue of positive mean
Gaussian matrices"* (`arXiv:2409.05858v2`), under standard Lean axioms:

1. **Discrete difference convolutions and Cesàro-Bartlett summation**:
   the finite triangular-weight identity `sum_fin_sub_eq_sum_Icc` for double sums over `Fin N` and
   dominated series convergence for Bartlett-weighted lattice sums.
2. **Asymptotic variance and Gaussian weak limit of `N⁻¹ 1_N' W_N 1_N`**:
   the exact variance identity `variance_onesVec_centeredMatrix_eq`, the repaired quantitative
   remainder bound `abs_inv_sq_mul_variance_sub_asymptoticVar_le` together with a genuine
   stationary-Gaussian counterexample `exists_stationary_gaussian_product_bound_lt_abs_sub` to the
   unedited product weight, limit convergence `tendsto_inv_sq_mul_variance_onesVec_centeredMatrix`,
   nonnegativity and positivity of `σ²` (`asymptoticVar_nonneg`, `asymptoticVar_pos`), asymptotic
   equivalence `isEquivalent_variance_onesVec_centeredMatrix`, weak convergence
   `tendstoInDistribution_inv_mul_onesVec_centeredMatrix` for all `σ² ≥ 0`, and convergence in
   probability to `0` (`tendstoInMeasure_inv_mul_onesVec_centeredMatrix_zero_of_tsum_eq_zero`) when
   the covariance sum vanishes.
3. **Convergence in probability of `N⁻² 1_N' W_N² 1_N`**:
   the algebraic three-sum decomposition `onesVec_centeredMatrix_sq_eq`, normalized expectation
   convergence `tendsto_inv_sq_mul_integral_onesVec_centeredMatrix_sq`, an explicit `O(N³)`
   four-point Wick variance bound `variance_onesVec_centeredMatrix_sq_le` and `o(N⁴)` corollary
   `isLittleO_variance_onesVec_centeredMatrix_sq`, and convergence in probability
   `tendstoInMeasure_inv_sq_mul_onesVec_centeredMatrix_sq` to `2 α θ`.

## Main declarations

* `Papers.«arxiv-2409.05858».sum_fin_sub_eq_sum_Icc`:
  discrete triangular-weight identity rewriting `∑_{i, k < N} f(i - k)` over
  `Finset.Icc (1 - N) (N - 1)`.
* `Papers.«arxiv-2409.05858».variance_onesVec_centeredMatrix_eq`,
  `Papers.«arxiv-2409.05858».abs_inv_sq_mul_variance_sub_asymptoticVar_le`,
  `Papers.«arxiv-2409.05858».tendsto_inv_sq_mul_variance_onesVec_centeredMatrix`:
  finite-`N` variance formula, repaired remainder bound, and `N⁻²` variance limit.
* `Papers.«arxiv-2409.05858».asymptoticVar_nonneg`,
  `Papers.«arxiv-2409.05858».asymptoticVar_pos`,
  `Papers.«arxiv-2409.05858».coe_toNNReal_asymptoticVar`,
  `Papers.«arxiv-2409.05858».toNNReal_asymptoticVar_ne_zero`,
  `Papers.«arxiv-2409.05858».isEquivalent_variance_onesVec_centeredMatrix`:
  sign properties of `σ²` and asymptotic equivalence `Var(1_N' W_N 1_N) ~ N² σ²`.
* `Papers.«arxiv-2409.05858».tendstoInDistribution_inv_mul_onesVec_centeredMatrix`,
  `Papers.«arxiv-2409.05858».tendstoInMeasure_inv_mul_onesVec_centeredMatrix_zero_of_tsum_eq_zero`:
  Gaussian weak convergence of `N⁻¹ 1_N' W_N 1_N` to `N(0, σ²)` and degenerate in-probability limit
  at `σ² = 0`.
* `Papers.«arxiv-2409.05858».exists_stationary_gaussian_product_bound_lt_abs_sub`:
  stationary Gaussian process satisfying all standing paper assumptions for which the unedited
  product weight in `(3.7)` vanishes at `N = 2` while `|N⁻² Var(1_N' W_N 1_N) - σ²| > 0`.
* `Papers.«arxiv-2409.05858».onesVec_centeredMatrix_sq_eq`,
  `Papers.«arxiv-2409.05858».tendsto_inv_sq_mul_integral_onesVec_centeredMatrix_sq`,
  `Papers.«arxiv-2409.05858».variance_onesVec_centeredMatrix_sq_le`,
  `Papers.«arxiv-2409.05858».isLittleO_variance_onesVec_centeredMatrix_sq`,
  `Papers.«arxiv-2409.05858».tendstoInMeasure_inv_sq_mul_onesVec_centeredMatrix_sq`:
  quadratic-square decomposition, mean and variance asymptotics, and convergence in probability of
  `N⁻² 1_N' W_N² 1_N` to `2 α θ`.

## Source correspondence

* `main.tex`, Section 2 (lines 149–153, degenerate `σ² = 0` remark) and Section 3 (lines 246–334):
  Lemma 3.2 (`(3.6)`, `(3.7)`, line 273 positivity of `σ²`; note that `(3.7)` writes the product
  weight `(|u| / N ∧ 1)(|v| / N ∧ 1)` instead of the additive weight `(|u| / N ∧ 1 + |v| / N ∧ 1)`
  used in `abs_inv_sq_mul_variance_sub_asymptoticVar_le`), Gaussian limit of `N⁻¹ 1_N' W_N 1_N` used
  in `(3.17)`, and Lemma 3.3 (`(3.8)`–`(3.10)`).
-/

public section

open Asymptotics Filter Matrix MeasureTheory ProbabilityTheory Topology
open scoped Asymptotics BigOperators ENNReal NNReal ProbabilityTheory Matrix

namespace Papers.arxiv_2409_05858

/-! ### 1. Discrete difference-sum convolutions and dominated Cesàro limits -/

section DiscreteConvolutions

/-- Discrete triangular-weight convolution identity: for `0 < N`, summing `f (i - k)` over all
pairs `(i, k) ∈ Fin N × Fin N` groups fibers by `u = i - k ∈ [1 - N, N - 1]` with multiplicity
`N - |u|`. -/
theorem sum_fin_sub_eq_sum_Icc (N : ℕ) (hN : 0 < N) (f : ℤ → ℝ) :
    (∑ i : Fin N, ∑ k : Fin N, f ((i : ℤ) - (k : ℤ))) =
      ∑ u ∈ Finset.Icc (1 - (N : ℤ)) ((N : ℤ) - 1), ((N : ℝ) - |(u : ℝ)|) * f u := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  clear hN
  induction m with
  | zero =>
    simp
  | succ m ih =>
    let M : ℤ := ((m + 1 : ℕ) : ℤ)
    rw [Fin.sum_univ_castSucc]
    conv_lhs =>
      arg 1; arg 2; ext x
      rw [Fin.sum_univ_castSucc]
    conv_lhs =>
      arg 2
      rw [Fin.sum_univ_castSucc]
    rw [Finset.sum_add_distrib]
    simp only [Fin.val_castSucc, Fin.val_last, sub_self]
    rw [ih]
    have hleft :
        (∑ x : Fin (m + 1), f ((x : ℤ) - M)) = ∑ u ∈ Finset.Icc (-M) (-1), f u := by
      refine Finset.sum_bij (fun (x : Fin (m + 1)) _ ↦ (x : ℤ) - M) ?_ ?_ ?_ ?_
      · intro x _; simp only [Finset.mem_Icc, M]; omega
      · intro x₁ _ x₂ _ h; ext; omega
      · intro u hu
        simp only [Finset.mem_Icc, M] at hu
        refine ⟨⟨(u + M).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
        dsimp only [M]
        have hnn : 0 ≤ u + ((m + 1 : ℕ) : ℤ) := by omega
        rw [Int.toNat_of_nonneg hnn]
        omega
      · intro _ _; rfl
    have hright :
        (∑ x : Fin (m + 1), f (M - (x : ℤ))) = ∑ u ∈ Finset.Icc 1 M, f u := by
      refine Finset.sum_bij (fun (x : Fin (m + 1)) _ ↦ M - (x : ℤ)) ?_ ?_ ?_ ?_
      · intro x _; simp only [Finset.mem_Icc, M]; omega
      · intro x₁ _ x₂ _ h; ext; omega
      · intro u hu
        simp only [Finset.mem_Icc, M] at hu
        refine ⟨⟨(M - u).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
        dsimp only [M]
        have hnn : 0 ≤ ((m + 1 : ℕ) : ℤ) - u := by omega
        rw [Int.toNat_of_nonneg hnn]
        omega
      · intro _ _; rfl
    have hext_prev :
        (∑ u ∈ Finset.Icc (1 - M) (M - 1), (((m + 1 : ℕ) : ℝ) - |(u : ℝ)|) * f u) =
          ∑ u ∈ Finset.Icc (-M) M, (((m + 1 : ℕ) : ℝ) - |(u : ℝ)|) * f u := by
      refine Finset.sum_subset (fun u hu ↦ ?_) (fun u hu hnot ↦ ?_)
      · simp only [Finset.mem_Icc] at hu ⊢; omega
      · simp only [Finset.mem_Icc] at hu hnot
        have habs : |u| = M := by
          rcases le_or_gt 0 u with hu0 | hu0
          · rw [abs_of_nonneg hu0]; omega
          · rw [abs_of_neg hu0]; omega
        have habsR : |(u : ℝ)| = ((m + 1 : ℕ) : ℝ) := by exact_mod_cast habs
        rw [habsR, sub_self, zero_mul]
    have hpart :
        (∑ u ∈ Finset.Icc (-M) (-1), f u) + ((∑ u ∈ Finset.Icc 1 M, f u) + f 0) =
          ∑ u ∈ Finset.Icc (-M) M, f u := by
      have hdisj₁ : Disjoint (Finset.Icc (-M) (-1)) ({0} : Finset ℤ) := by
        rw [Finset.disjoint_left]
        intro u hu₁ hu₂; simp only [Finset.mem_Icc, Finset.mem_singleton] at hu₁ hu₂; omega
      have hdisj₂ : Disjoint (Finset.Icc (-M) (-1) ∪ {0}) (Finset.Icc 1 M) := by
        rw [Finset.disjoint_left]
        intro u hu₁ hu₂
        simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at hu₁ hu₂
        omega
      have hunion : (Finset.Icc (-M) (-1) ∪ {0}) ∪ Finset.Icc 1 M = Finset.Icc (-M) M := by
        ext u; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]; omega
      rw [← hunion, Finset.sum_union hdisj₂, Finset.sum_union hdisj₁, Finset.sum_singleton]
      ring
    change (∑ u ∈ Finset.Icc (1 - M) (M - 1), (((m + 1 : ℕ) : ℝ) - |(u : ℝ)|) * f u) +
        (∑ x : Fin (m + 1), f ((x : ℤ) - M)) +
        ((∑ x : Fin (m + 1), f (M - (x : ℤ))) + f 0) =
      ∑ u ∈ Finset.Icc (1 - ((m + 1 + 1 : ℕ) : ℤ)) (((m + 1 + 1 : ℕ) : ℤ) - 1),
        (((m + 1 + 1 : ℕ) : ℝ) - |(u : ℝ)|) * f u
    have hIcc_eq :
        Finset.Icc (1 - ((m + 1 + 1 : ℕ) : ℤ)) (((m + 1 + 1 : ℕ) : ℤ) - 1) =
          Finset.Icc (-M) M := by
      ext u; simp only [Finset.mem_Icc, M]; omega
    rw [hext_prev, hleft, hright, add_assoc, hpart, hIcc_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    push_cast
    ring

private noncomputable def bartlettWeight (N : ℕ) (u : ℤ) : ℝ :=
  1 - min (|(u : ℝ)| / (N : ℝ)) 1

private theorem bartlettWeight_nonneg (N : ℕ) (u : ℤ) : 0 ≤ bartlettWeight N u := by
  simp only [bartlettWeight, sub_nonneg]
  exact min_le_right _ _

private theorem bartlettWeight_le_one (N : ℕ) (u : ℤ) : bartlettWeight N u ≤ 1 := by
  simp only [bartlettWeight, sub_le_self_iff]
  exact le_min (div_nonneg (abs_nonneg _) (Nat.cast_nonneg N)) zero_le_one

private theorem bartlettWeight_of_mem_Icc {N : ℕ} (hN : 0 < N) {u : ℤ}
    (hu : u ∈ Finset.Icc (1 - (N : ℤ)) ((N : ℤ) - 1)) :
    bartlettWeight N u = ((N : ℝ) - |(u : ℝ)|) / (N : ℝ) := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  simp only [Finset.mem_Icc] at hu
  have habs_le : |u| ≤ (N : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
  have habsR_le : |(u : ℝ)| ≤ (N : ℝ) := by exact_mod_cast habs_le
  have hdiv_le : |(u : ℝ)| / (N : ℝ) ≤ 1 := (div_le_one hNR).mpr habsR_le
  rw [bartlettWeight, min_eq_left hdiv_le, sub_div' hNR.ne', one_mul]

private theorem bartlettWeight_of_notMem_Icc {N : ℕ} (hN : 0 < N) {u : ℤ}
    (hu : u ∉ Finset.Icc (1 - (N : ℤ)) ((N : ℤ) - 1)) :
    bartlettWeight N u = 0 := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  simp only [Finset.mem_Icc] at hu
  have habs_ge : (N : ℤ) ≤ |u| := by
    rcases le_or_gt 0 u with hu0 | hu0
    · rw [abs_of_nonneg hu0]; omega
    · rw [abs_of_neg hu0]; omega
  have habsR_ge : (N : ℝ) ≤ |(u : ℝ)| := by exact_mod_cast habs_ge
  have hdiv_ge : 1 ≤ |(u : ℝ)| / (N : ℝ) := (one_le_div hNR).mpr habsR_ge
  rw [bartlettWeight, min_eq_right hdiv_ge, sub_self]

private theorem tendsto_min_abs_div_natCast_zero (u : ℤ) :
    Tendsto (fun N : ℕ ↦ min (|(u : ℝ)| / (N : ℝ)) 1) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun N : ℕ ↦ |(u : ℝ)| / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa using hdiv.min (tendsto_const_nhds (x := (1 : ℝ)))

private theorem tendsto_inv_mul_sum_fin_sub {g : ℤ → ℝ} (hg : Summable (fun u : ℤ ↦ |g u|)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ k : Fin N, g ((i : ℤ) - (k : ℤ)))
      atTop (𝓝 (∑' u : ℤ, g u)) := by
  have hlim :
      Tendsto (fun N : ℕ ↦ ∑' u : ℤ, bartlettWeight N u * g u) atTop (𝓝 (∑' u : ℤ, g u)) := by
    refine tendsto_tsum_of_dominated_convergence hg (fun u ↦ ?_) (Eventually.of_forall fun N u ↦ ?_)
    · have hw : Tendsto (fun N : ℕ ↦ bartlettWeight N u) atTop (𝓝 1) := by
        simpa [bartlettWeight] using
          (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_min_abs_div_natCast_zero u)
      simpa using hw.mul (tendsto_const_nhds (x := g u))
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bartlettWeight_nonneg N u)]
      exact mul_le_of_le_one_left (abs_nonneg _) (bartlettWeight_le_one N u)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [tsum_eq_sum (s := Finset.Icc (1 - (N : ℤ)) ((N : ℤ) - 1))
    (fun u hu ↦ by rw [bartlettWeight_of_notMem_Icc hN hu, zero_mul]),
    sum_fin_sub_eq_sum_Icc N hN g, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [bartlettWeight_of_mem_Icc hN hu]
  field_simp [hNR]

private theorem sum_comp_le_tsum_of_injective {α β : Type*} [Fintype α] {g : β → ℝ}
    (hg_nonneg : ∀ b, 0 ≤ g b) (hg_sum : Summable g) {φ : α → β} (hφ : Function.Injective φ) :
    (∑ a : α, g (φ a)) ≤ ∑' b : β, g b := by
  classical
  rw [← Finset.sum_image (f := g) (s := Finset.univ) (fun _ _ _ _ h ↦ hφ h)]
  exact hg_sum.sum_le_tsum _ (fun b _ ↦ hg_nonneg b)

private theorem tendstoInMeasure_const_of_tendsto_integral_and_variance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {Y : ℕ → Ω → ℝ} {c : ℝ}
    (hLp : ∀ N, MemLp (Y N) 2 P)
    (hmean_lim : Tendsto (fun N ↦ ∫ ω, Y N ω ∂P) atTop (𝓝 c))
    (hvar_lim : Tendsto (fun N ↦ Var[Y N; P]) atTop (𝓝 0)) :
    TendstoInMeasure P Y atTop (fun _ ↦ c) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hub : Tendsto (fun N ↦ ENNReal.ofReal (Var[Y N; P] / (ε / 2) ^ 2)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (hvar_lim.div_const ((ε / 2) ^ 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [Metric.tendsto_nhds.mp hmean_lim (ε / 2) hε2] with N hN_mean
  rw [Real.dist_eq] at hN_mean
  refine (measure_mono fun ω hω ↦ ?_).trans (meas_ge_le_variance_div_sq (hLp N) hε2)
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
  have htri := abs_sub_le (Y N ω) (∫ ω', Y N ω' ∂P) c
  linarith

end DiscreteConvolutions

/-! ### 2. Asymptotic variance and Gaussian weak limit of `N⁻¹ 1_N' W_N 1_N` -/

section LinearQuadraticForm

variable {Ω : Type*} [MeasurableSpace Ω] {Z : ℤ × ℤ → Ω → ℝ} {P : Measure Ω}

private def boxFinset (N : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc 1 (N : ℤ) ×ˢ Finset.Icc 1 (N : ℤ)

private theorem sum_fin_eq_sum_Icc_one (N : ℕ) (f : ℤ → ℝ) :
    (∑ i : Fin N, f ((i : ℤ) + 1)) = ∑ u ∈ Finset.Icc 1 (N : ℤ), f u := by
  refine Finset.sum_bij (fun (i : Fin N) _ ↦ (i : ℤ) + 1) ?_ ?_ ?_ ?_
  · intro i _; simp only [Finset.mem_Icc]; omega
  · intro i₁ _ i₂ _ h; ext; omega
  · intro u hu
    simp only [Finset.mem_Icc] at hu
    refine ⟨⟨(u - 1).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
    dsimp only
    have hnn : 0 ≤ u - 1 := by omega
    rw [Int.toNat_of_nonneg hnn]
    omega
  · intro _ _; rfl

private theorem sum_fin_prod_eq_sum_boxFinset (N : ℕ) (g : ℤ × ℤ → ℝ) :
    (∑ i : Fin N, ∑ j : Fin N, g ((i : ℤ) + 1, (j : ℤ) + 1)) = ∑ p ∈ boxFinset N, g p := by
  simp only [boxFinset, Finset.sum_product]
  rw [← sum_fin_eq_sum_Icc_one]
  exact Finset.sum_congr rfl fun i _ ↦ sum_fin_eq_sum_Icc_one N (fun v ↦ g ((i : ℤ) + 1, v))

private theorem mul_onesVec_centeredMatrix_eq_sum_boxFinset {θ : ℝ}
    (hZ : IsGaussianProcess Z P) (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ)
    (c : ℝ) (N : ℕ) (ω : Ω) :
    c * (onesVec N ⬝ᵥ (centeredMatrix Z P N ω *ᵥ onesVec N)) =
      ∑ p ∈ boxFinset N, (2 * c) * centeredProcess Z θ p ω := by
  rw [onesVec_centeredMatrix_onesVec_eq hZ hmean N ω,
    sum_fin_prod_eq_sum_boxFinset N (fun p ↦ centeredProcess Z θ p ω),
    ← mul_assoc, mul_comm c 2, Finset.mul_sum]

/-- Exact finite-`N` variance of the quadratic form `1_N' W_N 1_N` in terms of the covariance
kernel `R(u, v)` weighted by `(N - |u|)(N - |v|)` on `[1 - N, N - 1]²`. -/
theorem variance_onesVec_centeredMatrix_eq {θ : ℝ} (hZ : IsGaussianProcess Z P)
    (hstat : IsStationaryProcess Z P) (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ)
    {N : ℕ} (hN : 0 < N) :
    Var[fun ω ↦ onesVec N ⬝ᵥ (centeredMatrix Z P N ω *ᵥ onesVec N); P] =
      4 * ∑ u ∈ Finset.Icc (1 - (N : ℤ)) ((N : ℤ) - 1),
        ∑ v ∈ Finset.Icc (1 - (N : ℤ)) ((N : ℤ) - 1),
          ((N : ℝ) - |(u : ℝ)|) * ((N : ℝ) - |(v : ℝ)|) * covKernel Z P u v := by
  have hfun :
      (fun ω ↦ onesVec N ⬝ᵥ (centeredMatrix Z P N ω *ᵥ onesVec N)) =
        fun ω ↦ ∑ p ∈ boxFinset N, (2 : ℝ) * centeredProcess Z θ p ω := by
    ext ω
    simpa using mul_onesVec_centeredMatrix_eq_sum_boxFinset hZ hmean 1 N ω
  rw [hfun, variance_sum_mul_centeredProcess_eq hZ hstat θ (boxFinset N) (fun _ ↦ 2)]
  simp_rw [← sum_fin_prod_eq_sum_boxFinset]
  have hsub :
      (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
          (2 : ℝ) * 2 * covKernel Z P (((i : ℤ) + 1) - ((k : ℤ) + 1))
            (((j : ℤ) + 1) - ((l : ℤ) + 1))) =
        4 * ∑ i : Fin N, ∑ k : Fin N,
          (∑ j : Fin N, ∑ l : Fin N, covKernel Z P ((i : ℤ) - (k : ℤ)) ((j : ℤ) - (l : ℤ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hik : ((i : ℤ) + 1) - ((k : ℤ) + 1) = (i : ℤ) - (k : ℤ) := by omega
    have hjl : ((j : ℤ) + 1) - ((l : ℤ) + 1) = (j : ℤ) - (l : ℤ) := by omega
    rw [hik, hjl]
    ring
  rw [hsub]
  congr 1
  have hinner (i k : Fin N) :
      (∑ j : Fin N, ∑ l : Fin N, covKernel Z P ((i : ℤ) - (k : ℤ)) ((j : ℤ) - (l : ℤ))) =
        ∑ v ∈ Finset.Icc (1 - (N : ℤ)) ((N : ℤ) - 1),
          ((N : ℝ) - |(v : ℝ)|) * covKernel Z P ((i : ℤ) - (k : ℤ)) v :=
    sum_fin_sub_eq_sum_Icc N hN (fun v ↦ covKernel Z P ((i : ℤ) - (k : ℤ)) v)
  simp_rw [hinner]
  trans (∑ v ∈ Finset.Icc (1 - (N : ℤ)) ((N : ℤ) - 1),
    ∑ i : Fin N, ∑ k : Fin N,
      ((N : ℝ) - |(v : ℝ)|) * covKernel Z P ((i : ℤ) - (k : ℤ)) v)
  · trans (∑ i : Fin N, ∑ v ∈ Finset.Icc (1 - (N : ℤ)) ((N : ℤ) - 1),
        ∑ k : Fin N, ((N : ℝ) - |(v : ℝ)|) * covKernel Z P ((i : ℤ) - (k : ℤ)) v)
    · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    · exact Finset.sum_comm
  · conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [sum_fin_sub_eq_sum_Icc N hN (fun u ↦ ((N : ℝ) - |(v : ℝ)|) * covKernel Z P u v)]
    exact Finset.sum_congr rfl fun u _ ↦ by ring

/-- Quantitative remainder bound between `N⁻² Var(1_N' W_N 1_N)` and the asymptotic variance `σ²`,
controlled by the additive truncated-ratio weight `(min (|u| / N) 1 + min (|v| / N) 1) |R(u, v)|`
summed over `ℤ × ℤ`. -/
theorem abs_inv_sq_mul_variance_sub_asymptoticVar_le {θ : ℝ} (hZ : IsGaussianProcess Z P)
    (hstat : IsStationaryProcess Z P) (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ)
    (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|)) {N : ℕ} (hN : 0 < N) :
    |((N : ℝ) ^ 2)⁻¹ * Var[fun ω ↦ onesVec N ⬝ᵥ (centeredMatrix Z P N ω *ᵥ onesVec N); P] -
        asymptoticVar Z P| ≤
      4 * ∑' p : ℤ × ℤ,
        (min (|(p.1 : ℝ)| / (N : ℝ)) 1 + min (|(p.2 : ℝ)| / (N : ℝ)) 1) *
          |covKernel Z P p.1 p.2| := by
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let S : Finset ℤ := Finset.Icc (1 - (N : ℤ)) ((N : ℤ) - 1)
  have hvar_tsum :
      ((N : ℝ) ^ 2)⁻¹ * Var[fun ω ↦ onesVec N ⬝ᵥ (centeredMatrix Z P N ω *ᵥ onesVec N); P] =
        4 * ∑' p : ℤ × ℤ,
          bartlettWeight N p.1 * bartlettWeight N p.2 * covKernel Z P p.1 p.2 := by
    rw [variance_onesVec_centeredMatrix_eq hZ hstat hmean hN,
      tsum_eq_sum (s := S ×ˢ S) (fun p hp ↦ by
        simp only [Finset.mem_product, not_and_or] at hp
        rcases hp with hp1 | hp2
        · rw [bartlettWeight_of_notMem_Icc hN hp1, zero_mul, zero_mul]
        · rw [bartlettWeight_of_notMem_Icc hN hp2, mul_zero, zero_mul])]
    rw [Finset.sum_product]
    calc
      ((N : ℝ) ^ 2)⁻¹ * (4 * ∑ u ∈ S, ∑ v ∈ S,
          ((N : ℝ) - |(u : ℝ)|) * ((N : ℝ) - |(v : ℝ)|) * covKernel Z P u v) =
        4 * ∑ u ∈ S, ∑ v ∈ S,
          ((N : ℝ) ^ 2)⁻¹ * (((N : ℝ) - |(u : ℝ)|) * ((N : ℝ) - |(v : ℝ)|) *
            covKernel Z P u v) := by
          rw [← mul_assoc, mul_comm (((N : ℝ) ^ 2)⁻¹) 4, mul_assoc, Finset.mul_sum]
          exact congrArg (4 * ·) (Finset.sum_congr rfl fun u _ ↦ Finset.mul_sum _ _ _)
      _ = 4 * ∑ u ∈ S, ∑ v ∈ S,
          bartlettWeight N u * bartlettWeight N v * covKernel Z P u v := by
          congr 1
          refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ ?_
          rw [bartlettWeight_of_mem_Icc hN hu, bartlettWeight_of_mem_Icc hN hv]
          field_simp [hNR]
  have hprod_sum :
      Summable (fun p : ℤ × ℤ ↦
        bartlettWeight N p.1 * bartlettWeight N p.2 * covKernel Z P p.1 p.2) := by
    refine Summable.of_norm_bounded hsum fun p ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (bartlettWeight_nonneg N p.1),
      abs_of_nonneg (bartlettWeight_nonneg N p.2)]
    have hw : bartlettWeight N p.1 * bartlettWeight N p.2 ≤ 1 := by
      nlinarith [bartlettWeight_nonneg N p.1, bartlettWeight_nonneg N p.2,
        bartlettWeight_le_one N p.1, bartlettWeight_le_one N p.2]
    exact mul_le_of_le_one_left (abs_nonneg _) hw
  have hrhs_sum :
      Summable (fun p : ℤ × ℤ ↦
        (min (|(p.1 : ℝ)| / (N : ℝ)) 1 + min (|(p.2 : ℝ)| / (N : ℝ)) 1) *
          |covKernel Z P p.1 p.2|) := by
    refine Summable.of_norm_bounded (hsum.mul_left 2) fun p ↦ ?_
    have ha0 : 0 ≤ min (|(p.1 : ℝ)| / (N : ℝ)) 1 :=
      le_min (div_nonneg (abs_nonneg _) (Nat.cast_nonneg N)) zero_le_one
    have hb0 : 0 ≤ min (|(p.2 : ℝ)| / (N : ℝ)) 1 :=
      le_min (div_nonneg (abs_nonneg _) (Nat.cast_nonneg N)) zero_le_one
    have ha1 : min (|(p.1 : ℝ)| / (N : ℝ)) 1 ≤ 1 := min_le_right _ _
    have hb1 : min (|(p.2 : ℝ)| / (N : ℝ)) 1 ≤ 1 := min_le_right _ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (add_nonneg ha0 hb0), abs_abs]
    nlinarith [abs_nonneg (covKernel Z P p.1 p.2)]
  rw [hvar_tsum, asymptoticVar_eq_four_mul_tsum_prod hsum, ← mul_sub, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
    ← hprod_sum.tsum_sub (summable_covKernel_prod hsum)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hsub_sum :
      Summable (fun p : ℤ × ℤ ↦
        ‖bartlettWeight N p.1 * bartlettWeight N p.2 * covKernel Z P p.1 p.2 -
          covKernel Z P p.1 p.2‖) :=
    (hprod_sum.sub (summable_covKernel_prod hsum)).norm
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hsub_sum).trans (hsub_sum.tsum_le_tsum (fun p ↦ ?_) hrhs_sum)
  let a : ℝ := min (|(p.1 : ℝ)| / (N : ℝ)) 1
  let b : ℝ := min (|(p.2 : ℝ)| / (N : ℝ)) 1
  have ha0 : 0 ≤ a := le_min (div_nonneg (abs_nonneg _) (Nat.cast_nonneg N)) zero_le_one
  have hb0 : 0 ≤ b := le_min (div_nonneg (abs_nonneg _) (Nat.cast_nonneg N)) zero_le_one
  have ha1 : a ≤ 1 := min_le_right _ _
  have hb1 : b ≤ 1 := min_le_right _ _
  have hfactor :
      bartlettWeight N p.1 * bartlettWeight N p.2 * covKernel Z P p.1 p.2 -
        covKernel Z P p.1 p.2 = -((a + b - a * b) * covKernel Z P p.1 p.2) := by
    simp only [bartlettWeight, a, b]; ring
  have hnonneg : 0 ≤ a + b - a * b := by nlinarith
  have hle : a + b - a * b ≤ a + b := by nlinarith
  rw [hfactor, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg hnonneg]
  exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)

/-- **Genuine-Carrier Counterexample to the Product Remainder Weight**: there exists a nontrivial
probability space carrying a stationary Gaussian process `Z` on `ℤ × ℤ` with positive mean `θ = 1`,
absolutely summable covariance kernel, and nonzero total covariance sum such that at `N = 2` the
product-weighted sum `4 ∑_{p} min(|p_1|/2, 1) min(|p_2|/2, 1) |R(p_1, p_2)|` vanishes while
`|2⁻² Var(1_2' W_2 1_2) - σ²| = 2 > 0`. -/
theorem exists_stationary_gaussian_product_bound_lt_abs_sub :
    ∃ (Ω' : Type) (_ : Nontrivial Ω') (_ : MeasurableSpace Ω') (P' : Measure Ω')
      (_ : IsProbabilityMeasure P') (Z' : ℤ × ℤ → Ω' → ℝ) (θ : ℝ),
      0 < θ ∧ IsGaussianProcess Z' P' ∧ IsStationaryProcess Z' P' ∧
      (∀ p : ℤ × ℤ, ∫ ω, Z' p ω ∂P' = θ) ∧
      Summable (fun p : ℤ × ℤ ↦ |covKernel Z' P' p.1 p.2|) ∧
      (∑' i : ℤ, ∑' j : ℤ, covKernel Z' P' i j) ≠ 0 ∧
      4 * (∑' p : ℤ × ℤ,
          min (|(p.1 : ℝ)| / (2 : ℝ)) 1 * min (|(p.2 : ℝ)| / (2 : ℝ)) 1 *
            |covKernel Z' P' p.1 p.2|) <
        |(((2 : ℕ) : ℝ) ^ 2)⁻¹ *
            Var[fun ω ↦ onesVec 2 ⬝ᵥ (centeredMatrix Z' P' 2 ω *ᵥ onesVec 2); P'] -
          asymptoticVar Z' P'| := by
  let P₀ : Measure ((ℤ × ℤ) → ℝ) := iidBenchmarkLaw 0 1
  have hG₀ : IsGaussianProcess (fun p (ω : (ℤ × ℤ) → ℝ) ↦ ω p) P₀ :=
    isGaussianProcess_eval_iidBenchmarkLaw 0 1
  let Y : ℤ × ℤ → ((ℤ × ℤ) → ℝ) → ℝ := fun p ω ↦ ω p + ω (p - (1, 0))
  have hYLp : ∀ p : ℤ × ℤ, MemLp (Y p) 2 P₀ := fun p ↦
    (hG₀.hasGaussianLaw_eval p).memLp_two.add (hG₀.hasGaussianLaw_eval (p - (1, 0))).memLp_two
  let K : (ℤ × ℤ) → (ℤ × ℤ) → ℝ := fun p q ↦ cov[Y p, Y q; P₀]
  have hK : IsCovarianceKernel K := isCovarianceKernel_covariance P₀ hYLp
  let P' : Measure ((ℤ × ℤ) → ℝ) := gaussianProcessLaw (fun _ : ℤ × ℤ ↦ (1 : ℝ)) K hK
  let Z' : ℤ × ℤ → ((ℤ × ℤ) → ℝ) → ℝ := fun p ω ↦ ω p
  have hZ' : IsGaussianProcess Z' P' := isGaussianProcess_eval_gaussianProcessLaw _ _ _
  have hmean' : ∀ p : ℤ × ℤ, ∫ ω, Z' p ω ∂P' = 1 := integral_eval_gaussianProcessLaw _ _ _
  have hcov₀ (a b : ℤ × ℤ) :
      cov[fun ω : (ℤ × ℤ) → ℝ ↦ ω a, fun ω : (ℤ × ℤ) → ℝ ↦ ω b; P₀] =
        if a = b then 1 / 2 else 0 := by
    rw [cov_eq_covKernel_sub_right hG₀ (isStationaryProcess_eval_iidBenchmarkLaw 0 1) a b,
      covKernel_eval_iidBenchmarkLaw]
    have hab : (b.1 - a.1 = 0 ∧ b.2 - a.2 = 0) ↔ a = b := by
      simp [Prod.ext_iff, sub_eq_zero, eq_comm]
    simp [hab]
  have hK_formula (p q : ℤ × ℤ) :
      K p q =
        (if q - p = (0, 0) then (1 : ℝ) else 0) +
        (if q - p = (1, 0) then (1 / 2 : ℝ) else 0) +
        (if q - p = (-1, 0) then (1 / 2 : ℝ) else 0) := by
    have hp1 := (hG₀.hasGaussianLaw_eval p).memLp_two
    have hp2 := (hG₀.hasGaussianLaw_eval (p - (1, 0))).memLp_two
    have hq1 := (hG₀.hasGaussianLaw_eval q).memLp_two
    have hq2 := (hG₀.hasGaussianLaw_eval (q - (1, 0))).memLp_two
    change cov[(fun ω ↦ ω p) + (fun ω ↦ ω (p - (1, 0))),
      (fun ω ↦ ω q) + (fun ω ↦ ω (q - (1, 0))); P₀] = _
    rw [covariance_add_left hp1 hp2 (hq1.add hq2), covariance_add_right hp1 hq1 hq2,
      covariance_add_right hp2 hq1 hq2, hcov₀, hcov₀, hcov₀, hcov₀]
    have e1 : (p = q) ↔ (q - p = (0, 0)) := by simp [Prod.ext_iff]; omega
    have e2 : (p = q - (1, 0)) ↔ (q - p = (1, 0)) := by simp [Prod.ext_iff]; omega
    have e3 : (p - (1, 0) = q) ↔ (q - p = (-1, 0)) := by simp [Prod.ext_iff]; omega
    have e4 : (p - (1, 0) = q - (1, 0)) ↔ (q - p = (0, 0)) := by simp [Prod.ext_iff]; omega
    simp only [e1, e2, e3, e4]
    by_cases h0 : q - p = (0, 0) <;> simp [h0]; ring
  have hstat' : IsStationaryProcess Z' P' := by
    rw [isStationaryProcess_iff_of_isGaussianProcess hZ']
    refine ⟨fun p ↦ by rw [hmean', hmean'], fun p q ↦ ?_⟩
    simp only [Z', P', covariance_eval_gaussianProcessLaw, hK_formula, sub_zero]
  have hR_formula (u v : ℤ) :
      covKernel Z' P' u v =
        (if (u, v) = (0, 0) then (1 : ℝ) else 0) +
        (if (u, v) = (1, 0) then (1 / 2 : ℝ) else 0) +
        (if (u, v) = (-1, 0) then (1 / 2 : ℝ) else 0) := by
    rw [covKernel_def]
    simpa [Z', P', covariance_eval_gaussianProcessLaw, sub_zero] using hK_formula (0, 0) (u, v)
  let supp : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (-1, 0)}
  have hR_zero (p : ℤ × ℤ) (hp : p ∉ supp) : covKernel Z' P' p.1 p.2 = 0 := by
    simp only [supp, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    rcases hp with ⟨h0, h1, hm1⟩
    rw [hR_formula]
    simp [Prod.mk.eta, h0, h1, hm1]
  have hsum' : Summable (fun p : ℤ × ℤ ↦ |covKernel Z' P' p.1 p.2|) :=
    summable_of_ne_finset_zero (s := supp) fun p hp ↦ by rw [hR_zero p hp, abs_zero]
  have hR00 : covKernel Z' P' 0 0 = 1 := by rw [hR_formula]; norm_num
  have hR10 : covKernel Z' P' 1 0 = 1 / 2 := by rw [hR_formula]; norm_num
  have hRm10 : covKernel Z' P' (-1) 0 = 1 / 2 := by rw [hR_formula]; norm_num
  have htsum_eq : (∑' p : ℤ × ℤ, covKernel Z' P' p.1 p.2) = 2 := by
    rw [tsum_eq_sum (s := supp) hR_zero]
    have hd1 : ((0 : ℤ), (0 : ℤ)) ∉ ({(1, 0), (-1, 0)} : Finset (ℤ × ℤ)) := by decide
    have hd2 : ((1 : ℤ), (0 : ℤ)) ∉ ({(-1, 0)} : Finset (ℤ × ℤ)) := by decide
    simp only [supp, Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_singleton,
      hR00, hR10, hRm10]
    norm_num
  have htsum_iter : (∑' i : ℤ, ∑' j : ℤ, covKernel Z' P' i j) = 2 := by
    rw [tsum_covKernel_eq_tsum_prod hsum', htsum_eq]
  have hprod_zero :
      (∑' p : ℤ × ℤ,
        min (|(p.1 : ℝ)| / (2 : ℝ)) 1 * min (|(p.2 : ℝ)| / (2 : ℝ)) 1 *
          |covKernel Z' P' p.1 p.2|) = 0 := by
    have hterm_zero :
        (fun p : ℤ × ℤ ↦
          min (|(p.1 : ℝ)| / (2 : ℝ)) 1 * min (|(p.2 : ℝ)| / (2 : ℝ)) 1 *
            |covKernel Z' P' p.1 p.2|) = fun _ ↦ 0 := by
      ext p
      by_cases hp : p.2 = 0
      · simp [hp]
      · have hp_not : p ∉ supp := by
          simp only [supp, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
          omega
        simp [hR_zero p hp_not]
    rw [hterm_zero, tsum_zero]
  have hvar2 :
      Var[fun ω ↦ onesVec 2 ⬝ᵥ (centeredMatrix Z' P' 2 ω *ᵥ onesVec 2); P'] = 24 := by
    rw [variance_onesVec_centeredMatrix_eq hZ' hstat' hmean' (by decide : 0 < 2)]
    have hIcc2 : Finset.Icc (1 - ((2 : ℕ) : ℤ)) (((2 : ℕ) : ℤ) - 1) = {-1, 0, 1} := by decide
    rw [hIcc2]
    have h1 : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ) := by decide
    have h2 : (0 : ℤ) ∉ ({1} : Finset ℤ) := by decide
    have hR_v1 (u : ℤ) : covKernel Z' P' u 1 = 0 := hR_zero (u, 1) (by simp [supp])
    have hR_vm1 (u : ℤ) : covKernel Z' P' u (-1) = 0 := hR_zero (u, -1) (by simp [supp])
    simp only [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton,
      hR00, hR10, hRm10, hR_v1, hR_vm1]
    norm_num
  have hasymp : asymptoticVar Z' P' = 8 := by
    rw [asymptoticVar_def, htsum_iter]; norm_num
  refine ⟨(ℤ × ℤ) → ℝ, inferInstance, inferInstance, P', inferInstance, Z', 1, zero_lt_one,
    hZ', hstat', hmean', hsum', by rw [htsum_iter]; norm_num, ?_⟩
  rw [hprod_zero, hvar2, hasymp]
  norm_num

/-- For any stationary Gaussian field `Z` on `ℤ × ℤ` with constant mean `θ` and absolutely summable
covariance kernel (allowing `σ² = 0`), `N⁻² Var(1_N' W_N 1_N)` converges to `asymptoticVar Z P`. -/
theorem tendsto_inv_sq_mul_variance_onesVec_centeredMatrix {θ : ℝ}
    (hZ : IsGaussianProcess Z P) (hstat : IsStationaryProcess Z P)
    (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ)
    (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|)) :
    Tendsto
      (fun N : ℕ ↦ ((N : ℝ) ^ 2)⁻¹ *
        Var[fun ω ↦ onesVec N ⬝ᵥ (centeredMatrix Z P N ω *ᵥ onesVec N); P])
      atTop (𝓝 (asymptoticVar Z P)) := by
  have hrhs :
      Tendsto
        (fun N : ℕ ↦ 4 * ∑' p : ℤ × ℤ,
          (min (|(p.1 : ℝ)| / (N : ℝ)) 1 + min (|(p.2 : ℝ)| / (N : ℝ)) 1) *
            |covKernel Z P p.1 p.2|)
        atTop (𝓝 0) := by
    have htsum :
        Tendsto
          (fun N : ℕ ↦ ∑' p : ℤ × ℤ,
            (min (|(p.1 : ℝ)| / (N : ℝ)) 1 + min (|(p.2 : ℝ)| / (N : ℝ)) 1) *
              |covKernel Z P p.1 p.2|)
          atTop (𝓝 (∑' _ : ℤ × ℤ, (0 : ℝ))) := by
      refine tendsto_tsum_of_dominated_convergence (hsum.mul_left 2) (fun p ↦ ?_)
        (Eventually.of_forall fun N p ↦ ?_)
      · have h1 := tendsto_min_abs_div_natCast_zero p.1
        have h2 := tendsto_min_abs_div_natCast_zero p.2
        simpa using (h1.add h2).mul (tendsto_const_nhds (x := |covKernel Z P p.1 p.2|))
      · have ha0 : 0 ≤ min (|(p.1 : ℝ)| / (N : ℝ)) 1 :=
          le_min (div_nonneg (abs_nonneg _) (Nat.cast_nonneg N)) zero_le_one
        have hb0 : 0 ≤ min (|(p.2 : ℝ)| / (N : ℝ)) 1 :=
          le_min (div_nonneg (abs_nonneg _) (Nat.cast_nonneg N)) zero_le_one
        have ha1 : min (|(p.1 : ℝ)| / (N : ℝ)) 1 ≤ 1 := min_le_right _ _
        have hb1 : min (|(p.2 : ℝ)| / (N : ℝ)) 1 ≤ 1 := min_le_right _ _
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (add_nonneg ha0 hb0), abs_abs]
        nlinarith [abs_nonneg (covKernel Z P p.1 p.2)]
    simpa using htsum.const_mul 4
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrhs
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [Real.norm_eq_abs]
  exact abs_inv_sq_mul_variance_sub_asymptoticVar_le hZ hstat hmean hsum hN

/-- The asymptotic variance `σ² = 4 ∑_{i, j} R(i, j)` of a stationary Gaussian process on `ℤ × ℤ`
with absolutely summable covariance kernel is always nonnegative. -/
theorem asymptoticVar_nonneg (hZ : IsGaussianProcess Z P) (hstat : IsStationaryProcess Z P)
    (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|)) :
    0 ≤ asymptoticVar Z P := by
  let θ₀ : ℝ := ∫ ω, Z (0, 0) ω ∂P
  have hmean₀ : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ₀ :=
    (integral_eq_of_isStationaryProcess hZ hstat).mpr rfl
  refine ge_of_tendsto'
    (tendsto_inv_sq_mul_variance_onesVec_centeredMatrix hZ hstat hmean₀ hsum) fun N ↦ ?_
  exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (variance_nonneg _ _)

/-- Coercing `(asymptoticVar Z P).toNNReal` back to `ℝ` recovers `asymptoticVar Z P`. -/
theorem coe_toNNReal_asymptoticVar (hZ : IsGaussianProcess Z P) (hstat : IsStationaryProcess Z P)
    (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|)) :
    ((asymptoticVar Z P).toNNReal : ℝ) = asymptoticVar Z P :=
  Real.coe_toNNReal _ (asymptoticVar_nonneg hZ hstat hsum)

/-- When the absolutely summable covariance kernel has nonzero total sum, the asymptotic variance
`σ² = 4 ∑_{i, j} R(i, j)` is strictly positive. -/
theorem asymptoticVar_pos (hZ : IsGaussianProcess Z P) (hstat : IsStationaryProcess Z P)
    (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|))
    (hsum_ne : (∑' i : ℤ, ∑' j : ℤ, covKernel Z P i j) ≠ 0) :
    0 < asymptoticVar Z P := by
  have hne : asymptoticVar Z P ≠ 0 := by
    rw [asymptoticVar_def]
    exact mul_ne_zero (by norm_num) hsum_ne
  exact (asymptoticVar_nonneg hZ hstat hsum).lt_of_ne' hne

/-- Under nonzero total covariance sum, `(asymptoticVar Z P).toNNReal` is nonzero. -/
theorem toNNReal_asymptoticVar_ne_zero (hZ : IsGaussianProcess Z P)
    (hstat : IsStationaryProcess Z P)
    (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|))
    (hsum_ne : (∑' i : ℤ, ∑' j : ℤ, covKernel Z P i j) ≠ 0) :
    (asymptoticVar Z P).toNNReal ≠ 0 :=
  (Real.toNNReal_pos.mpr (asymptoticVar_pos hZ hstat hsum hsum_ne)).ne'

/-- **Asymptotic Variance Equivalence**: when `R` is absolutely summable and its double sum is
nonzero, `Var(1_N' W_N 1_N)` is asymptotically equivalent to `N² σ²` as `N → ∞`. -/
theorem isEquivalent_variance_onesVec_centeredMatrix {θ : ℝ}
    (hZ : IsGaussianProcess Z P) (hstat : IsStationaryProcess Z P)
    (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ)
    (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|))
    (hsum_ne : (∑' i : ℤ, ∑' j : ℤ, covKernel Z P i j) ≠ 0) :
    (fun N : ℕ ↦ Var[fun ω ↦ onesVec N ⬝ᵥ (centeredMatrix Z P N ω *ᵥ onesVec N); P]) ~[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ 2 * asymptoticVar Z P) := by
  have hpos : 0 < asymptoticVar Z P := asymptoticVar_pos hZ hstat hsum hsum_ne
  refine isEquivalent_of_tendsto_one ?_
  have hlim :=
    (tendsto_inv_sq_mul_variance_onesVec_centeredMatrix hZ hstat hmean hsum).div_const
      (asymptoticVar Z P)
  rw [div_self hpos.ne'] at hlim
  refine hlim.congr fun N ↦ ?_
  simp only [Pi.div_apply]
  ring

/-- **Gaussian Weak Convergence of `N⁻¹ 1_N' W_N 1_N`**: for any stationary Gaussian field `Z` on
`ℤ × ℤ` with constant mean `θ` and absolutely summable covariance kernel (including the degenerate
case `σ² = 0`), `N⁻¹ (1_N' W_N 1_N)` converges in distribution to `N(0, σ²)`. -/
theorem tendstoInDistribution_inv_mul_onesVec_centeredMatrix [IsProbabilityMeasure P] {θ : ℝ}
    (hZ : IsGaussianProcess Z P) (hstat : IsStationaryProcess Z P)
    (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ)
    (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|)) :
    TendstoInDistribution
      (fun (N : ℕ) (ω : Ω) ↦ (N : ℝ)⁻¹ * (onesVec N ⬝ᵥ (centeredMatrix Z P N ω *ᵥ onesVec N)))
      atTop id (fun _ ↦ P) (gaussianReal 0 (asymptoticVar Z P).toNNReal) := by
  let Y : ℕ → Ω → ℝ :=
    fun N ω ↦ (N : ℝ)⁻¹ * (onesVec N ⬝ᵥ (centeredMatrix Z P N ω *ᵥ onesVec N))
  let v : ℕ → ℝ := fun N ↦ Var[Y N; P]
  let σ2 : ℝ := asymptoticVar Z P
  have hY_eq (N : ℕ) :
      Y N = fun ω ↦ ∑ p ∈ boxFinset N, (2 * (N : ℝ)⁻¹) * centeredProcess Z θ p ω := by
    ext ω
    exact mul_onesVec_centeredMatrix_eq_sum_boxFinset hZ hmean (N : ℝ)⁻¹ N ω
  have hLaw (N : ℕ) : HasLaw (Y N) (gaussianReal 0 (v N).toNNReal) P := by
    have h := hasLaw_sum_mul_centeredProcess hZ hmean (boxFinset N) (fun _ ↦ 2 * (N : ℝ)⁻¹)
    simpa only [← hY_eq N] using h
  have hv_tendsto : Tendsto v atTop (𝓝 σ2) := by
    have hv_eq :
        v = fun N : ℕ ↦
          ((N : ℝ) ^ 2)⁻¹ *
            Var[fun ω ↦ onesVec N ⬝ᵥ (centeredMatrix Z P N ω *ᵥ onesVec N); P] := by
      ext N
      simp only [v, Y, variance_const_mul, inv_pow]
    rw [hv_eq]
    exact tendsto_inv_sq_mul_variance_onesVec_centeredMatrix hZ hstat hmean hsum
  let ν : Measure ℝ := gaussianReal 0 1
  have hscale_map {r : ℝ} (hr : 0 ≤ r) :
      ν.map (fun z : ℝ ↦ Real.sqrt r * z) = gaussianReal 0 r.toNNReal := by
    have h := gaussianReal_map_const_mul (μ := 0) (v := 1) (Real.sqrt r)
    simp only [mul_zero, mul_one] at h
    refine h.trans (congrArg (gaussianReal 0) ?_)
    ext
    simp [Real.sq_sqrt hr, Real.coe_toNNReal r hr]
  have hmodel :
      TendstoInDistribution (fun (N : ℕ) (z : ℝ) ↦ Real.sqrt (v N) * z) atTop
        (fun z : ℝ ↦ Real.sqrt σ2 * z) (fun _ ↦ ν) ν := by
    refine tendstoInDistribution_of_ae_tendsto (fun _ ↦ by fun_prop) (by fun_prop)
      (Eventually.of_forall fun z ↦ ?_)
    exact (Real.continuous_sqrt.continuousAt.tendsto.comp hv_tendsto).mul tendsto_const_nhds
  refine ⟨fun N ↦ (hLaw N).aemeasurable, measurable_id.aemeasurable, ?_⟩
  have hlim_eq :
      (⟨ν.map (fun z : ℝ ↦ Real.sqrt σ2 * z), inferInstance⟩ : ProbabilityMeasure ℝ) =
        ⟨(gaussianReal 0 σ2.toNNReal).map id, inferInstance⟩ := by
    apply Subtype.ext
    change ν.map (fun z : ℝ ↦ Real.sqrt σ2 * z) = (gaussianReal 0 σ2.toNNReal).map id
    rw [hscale_map (asymptoticVar_nonneg hZ hstat hsum), Measure.map_id]
  rw [← hlim_eq]
  refine hmodel.tendsto.congr fun N ↦ ?_
  apply Subtype.ext
  change ν.map (fun z : ℝ ↦ Real.sqrt (v N) * z) = P.map (Y N)
  rw [hscale_map (variance_nonneg _ _), (hLaw N).map_eq]

/-- When the covariance kernel sum vanishes (`∑' i, ∑' j, R(i, j) = 0`), `N⁻¹ (1_N' W_N 1_N)`
converges to `0` in `P`-probability. -/
theorem tendstoInMeasure_inv_mul_onesVec_centeredMatrix_zero_of_tsum_eq_zero {θ : ℝ}
    (hZ : IsGaussianProcess Z P) (hstat : IsStationaryProcess Z P)
    (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ)
    (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|))
    (htsum_zero : (∑' i : ℤ, ∑' j : ℤ, covKernel Z P i j) = 0) :
    TendstoInMeasure P
      (fun (N : ℕ) (ω : Ω) ↦ (N : ℝ)⁻¹ * (onesVec N ⬝ᵥ (centeredMatrix Z P N ω *ᵥ onesVec N)))
      atTop 0 := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  let Y : ℕ → Ω → ℝ :=
    fun N ω ↦ (N : ℝ)⁻¹ * (onesVec N ⬝ᵥ (centeredMatrix Z P N ω *ᵥ onesVec N))
  have hY_eq (N : ℕ) :
      Y N = fun ω ↦ ∑ p ∈ boxFinset N, (2 * (N : ℝ)⁻¹) * centeredProcess Z θ p ω := by
    ext ω
    exact mul_onesVec_centeredMatrix_eq_sum_boxFinset hZ hmean (N : ℝ)⁻¹ N ω
  refine tendstoInMeasure_const_of_tendsto_integral_and_variance (Y := Y)
    (fun N ↦ ?_) ?_ ?_
  · rw [hY_eq N]
    exact (hasGaussianLaw_sum_mul_centeredProcess hZ θ (boxFinset N) _).memLp_two
  · have hint_zero : (fun N ↦ ∫ ω, Y N ω ∂P) = fun _ ↦ (0 : ℝ) := by
      ext N
      rw [hY_eq N]
      exact integral_sum_mul_centeredProcess_eq_zero hZ hmean (boxFinset N) _
    rw [hint_zero]
    exact tendsto_const_nhds
  · have hσ2 : asymptoticVar Z P = 0 := by rw [asymptoticVar_def, htsum_zero, mul_zero]
    have hv_eq :
        (fun N ↦ Var[Y N; P]) = fun N : ℕ ↦
          ((N : ℝ) ^ 2)⁻¹ *
            Var[fun ω ↦ onesVec N ⬝ᵥ (centeredMatrix Z P N ω *ᵥ onesVec N); P] := by
      ext N
      simp only [Y, variance_const_mul, inv_pow]
    rw [hv_eq, ← hσ2]
    exact tendsto_inv_sq_mul_variance_onesVec_centeredMatrix hZ hstat hmean hsum

end LinearQuadraticForm

/-! ### 3. Expectation, Wick variance bound, and in-probability limit of `N⁻² 1_N' W_N² 1_N` -/

section SquaredQuadraticForm

variable {Ω : Type*} [MeasurableSpace Ω] {Z : ℤ × ℤ → Ω → ℝ} {P : Measure Ω}

private def quadSqTerm1 (Z : ℤ × ℤ → Ω → ℝ) (θ : ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
    centeredProcess Z θ ((i : ℤ) + 1, (j : ℤ) + 1) ω *
      centeredProcess Z θ ((k : ℤ) + 1, (j : ℤ) + 1) ω

private def quadSqTerm2 (Z : ℤ × ℤ → Ω → ℝ) (θ : ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
    centeredProcess Z θ ((j : ℤ) + 1, (i : ℤ) + 1) ω *
      centeredProcess Z θ ((j : ℤ) + 1, (k : ℤ) + 1) ω

private def quadSqTerm3 (Z : ℤ × ℤ → Ω → ℝ) (θ : ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
    centeredProcess Z θ ((i : ℤ) + 1, (j : ℤ) + 1) ω *
      centeredProcess Z θ ((j : ℤ) + 1, (k : ℤ) + 1) ω

/-- Samplewise expansion of `1_N' W_N² 1_N` into three triple sums of products of `centeredProcess`
entries. -/
theorem onesVec_centeredMatrix_sq_eq {θ : ℝ} (hZ : IsGaussianProcess Z P)
    (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ) (N : ℕ) (ω : Ω) :
    onesVec N ⬝ᵥ ((centeredMatrix Z P N ω ^ 2) *ᵥ onesVec N) =
      (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        centeredProcess Z θ ((i : ℤ) + 1, (j : ℤ) + 1) ω *
          centeredProcess Z θ ((k : ℤ) + 1, (j : ℤ) + 1) ω) +
      (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        centeredProcess Z θ ((j : ℤ) + 1, (i : ℤ) + 1) ω *
          centeredProcess Z θ ((j : ℤ) + 1, (k : ℤ) + 1) ω) +
      2 * ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        centeredProcess Z θ ((i : ℤ) + 1, (j : ℤ) + 1) ω *
          centeredProcess Z θ ((j : ℤ) + 1, (k : ℤ) + 1) ω := by
  rw [sq]
  simp only [dotProduct, mulVec, Matrix.mul_apply, onesVec_apply, one_mul, mul_one]
  have hcomm_jk :
      (∑ i : Fin N, ∑ k : Fin N, ∑ j : Fin N,
          centeredMatrix Z P N ω i j * centeredMatrix Z P N ω j k) =
        ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          centeredMatrix Z P N ω i j * centeredMatrix Z P N ω j k :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hcomm_jk]
  simp only [centeredMatrix_apply_eq_centeredProcess_add hZ hmean]
  simp_rw [add_mul, mul_add, Finset.sum_add_distrib]
  have hswap4 :
      (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          centeredProcess Z θ ((j : ℤ) + 1, (i : ℤ) + 1) ω *
            centeredProcess Z θ ((k : ℤ) + 1, (j : ℤ) + 1) ω) =
        ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          centeredProcess Z θ ((i : ℤ) + 1, (j : ℤ) + 1) ω *
            centeredProcess Z θ ((j : ℤ) + 1, (k : ℤ) + 1) ω := by
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext j
      rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hswap4]
  ring

private theorem onesVec_centeredMatrix_sq_eq_terms {θ : ℝ} (hZ : IsGaussianProcess Z P)
    (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ) (N : ℕ) (ω : Ω) :
    onesVec N ⬝ᵥ ((centeredMatrix Z P N ω ^ 2) *ᵥ onesVec N) =
      quadSqTerm1 Z θ N ω + quadSqTerm2 Z θ N ω + 2 * quadSqTerm3 Z θ N ω :=
  onesVec_centeredMatrix_sq_eq hZ hmean N ω

private theorem memLp_two_triple_sum (hZ : IsGaussianProcess Z P) (θ : ℝ) (N : ℕ)
    (α₁ α₂ : Fin N → Fin N → Fin N → ℤ × ℤ) :
    MemLp (fun ω ↦ ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
      centeredProcess Z θ (α₁ i j k) ω * centeredProcess Z θ (α₂ i j k) ω) 2 P := by
  refine memLp_finsetSum Finset.univ fun i _ ↦ memLp_finsetSum Finset.univ fun j _ ↦
    memLp_finsetSum Finset.univ fun k _ ↦ memLp_two_mul_centeredProcess hZ θ _ _

private theorem memLp_two_quadSqTerm1 (hZ : IsGaussianProcess Z P) (θ : ℝ) (N : ℕ) :
    MemLp (quadSqTerm1 Z θ N) 2 P :=
  memLp_two_triple_sum hZ θ N _ _

private theorem memLp_two_quadSqTerm2 (hZ : IsGaussianProcess Z P) (θ : ℝ) (N : ℕ) :
    MemLp (quadSqTerm2 Z θ N) 2 P :=
  memLp_two_triple_sum hZ θ N _ _

private theorem memLp_two_quadSqTerm3 (hZ : IsGaussianProcess Z P) (θ : ℝ) (N : ℕ) :
    MemLp (quadSqTerm3 Z θ N) 2 P :=
  memLp_two_triple_sum hZ θ N _ _

private theorem integral_triple_sum_eq {θ : ℝ} (hZ : IsGaussianProcess Z P)
    (hstat : IsStationaryProcess Z P) (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ) (N : ℕ)
    (α₁ α₂ : Fin N → Fin N → Fin N → ℤ × ℤ) :
    (∫ ω, (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        centeredProcess Z θ (α₁ i j k) ω * centeredProcess Z θ (α₂ i j k) ω) ∂P) =
      ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        covKernel Z P ((α₁ i j k).1 - (α₂ i j k).1) ((α₁ i j k).2 - (α₂ i j k).2) := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  rw [integral_finsetSum Finset.univ fun i _ ↦
    (memLp_finsetSum Finset.univ fun j _ ↦ memLp_finsetSum Finset.univ fun k _ ↦
      memLp_two_mul_centeredProcess hZ θ _ _).integrable one_le_two]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦
    (memLp_finsetSum Finset.univ fun k _ ↦
      memLp_two_mul_centeredProcess hZ θ _ _).integrable one_le_two]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun k _ ↦
    (memLp_two_mul_centeredProcess hZ θ _ _).integrable one_le_two]
  exact Finset.sum_congr rfl fun k _ ↦ integral_mul_centeredProcess_eq_covKernel hZ hstat hmean _ _

/-- Normalized expectation limit of `1_N' W_N² 1_N`: as `N → ∞`, `N⁻² E[1_N' W_N² 1_N]` converges
to `∑' i : ℤ, (R(i, 0) + R(0, i))`. -/
theorem tendsto_inv_sq_mul_integral_onesVec_centeredMatrix_sq {θ : ℝ}
    (hZ : IsGaussianProcess Z P) (hstat : IsStationaryProcess Z P)
    (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ)
    (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|)) :
    Tendsto
      (fun N : ℕ ↦ ((N : ℝ) ^ 2)⁻¹ *
        ∫ ω, (onesVec N ⬝ᵥ ((centeredMatrix Z P N ω ^ 2) *ᵥ onesVec N)) ∂P)
      atTop (𝓝 (∑' i : ℤ, (covKernel Z P i 0 + covKernel Z P 0 i))) := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have h1 :
      Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ 2)⁻¹ * ∫ ω, quadSqTerm1 Z θ N ω ∂P)
        atTop (𝓝 (∑' i : ℤ, covKernel Z P i 0)) := by
    refine (tendsto_inv_mul_sum_fin_sub (summable_abs_covKernel_fst hsum 0)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    dsimp only [quadSqTerm1]
    rw [integral_triple_sum_eq hZ hstat hmean N]
    have hsum_j :
        (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
            covKernel Z P (((i : ℤ) + 1) - ((k : ℤ) + 1)) (((j : ℤ) + 1) - ((j : ℤ) + 1))) =
          (N : ℝ) * ∑ i : Fin N, ∑ k : Fin N, covKernel Z P ((i : ℤ) - (k : ℤ)) 0 := by
      rw [Finset.sum_comm]
      trans (∑ _j : Fin N, ∑ i : Fin N, ∑ k : Fin N, covKernel Z P ((i : ℤ) - (k : ℤ)) 0)
      · exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun k _ ↦ by
            rw [(by omega : ((i : ℤ) + 1) - ((k : ℤ) + 1) = (i : ℤ) - (k : ℤ)), sub_self]
      · simp [Finset.sum_const, nsmul_eq_mul]
    rw [hsum_j]
    field_simp [hNR]
  have h2 :
      Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ 2)⁻¹ * ∫ ω, quadSqTerm2 Z θ N ω ∂P)
        atTop (𝓝 (∑' i : ℤ, covKernel Z P 0 i)) := by
    refine (tendsto_inv_mul_sum_fin_sub (summable_abs_covKernel_snd hsum 0)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    dsimp only [quadSqTerm2]
    rw [integral_triple_sum_eq hZ hstat hmean N]
    have hsum_j :
        (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
            covKernel Z P (((j : ℤ) + 1) - ((j : ℤ) + 1)) (((i : ℤ) + 1) - ((k : ℤ) + 1))) =
          (N : ℝ) * ∑ i : Fin N, ∑ k : Fin N, covKernel Z P 0 ((i : ℤ) - (k : ℤ)) := by
      rw [Finset.sum_comm]
      trans (∑ _j : Fin N, ∑ i : Fin N, ∑ k : Fin N, covKernel Z P 0 ((i : ℤ) - (k : ℤ)))
      · exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun k _ ↦ by
            rw [sub_self, (by omega : ((i : ℤ) + 1) - ((k : ℤ) + 1) = (i : ℤ) - (k : ℤ))]
      · simp [Finset.sum_const, nsmul_eq_mul]
    rw [hsum_j]
    field_simp [hNR]
  have h3 :
      Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ 2)⁻¹ * (2 * ∫ ω, quadSqTerm3 Z θ N ω ∂P))
        atTop (𝓝 0) := by
    let C : ℝ := ∑' p : ℤ × ℤ, |covKernel Z P p.1 p.2|
    have hub : Tendsto (fun N : ℕ ↦ 2 * C * (N : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (2 * C)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hub
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    dsimp only [quadSqTerm3]
    rw [sub_zero, Real.norm_eq_abs, integral_triple_sum_eq hZ hstat hmean N]
    have habs_S3 :
        |∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
            covKernel Z P (((i : ℤ) + 1) - ((j : ℤ) + 1)) (((j : ℤ) + 1) - ((k : ℤ) + 1))| ≤
          (N : ℝ) * C := by
      rw [Finset.sum_comm]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h_inner (j : Fin N) :
          |∑ i : Fin N, ∑ k : Fin N,
              covKernel Z P (((i : ℤ) + 1) - ((j : ℤ) + 1)) (((j : ℤ) + 1) - ((k : ℤ) + 1))| ≤
            C := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans <|
          (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [← Fintype.sum_prod_type']
        have hinj : Function.Injective (fun p : Fin N × Fin N ↦
            (((p.1 : ℤ) - (j : ℤ), (j : ℤ) - (p.2 : ℤ)) : ℤ × ℤ)) := by
          intro p₁ p₂ h; simp only [Prod.ext_iff] at h; ext <;> omega
        refine (le_of_eq <| Fintype.sum_congr _ _ fun p ↦ ?_).trans
          (sum_comp_le_tsum_of_injective (fun _ ↦ abs_nonneg _) hsum hinj)
        rw [(by omega : ((p.1 : ℤ) + 1) - ((j : ℤ) + 1) = (p.1 : ℤ) - (j : ℤ)),
          (by omega : ((j : ℤ) + 1) - ((p.2 : ℤ) + 1) = (j : ℤ) - (p.2 : ℤ))]
      exact (Finset.sum_le_sum fun j _ ↦ h_inner j).trans (by simp [C])
    rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left habs_S3 (by norm_num))
      (inv_nonneg.mpr (sq_nonneg _))).trans_eq (by field_simp [hNR.ne'])
  have hlim := (h1.add h2).add h3
  rw [add_zero, ← (summable_covKernel_fst hsum 0).tsum_add (summable_covKernel_snd hsum 0)] at hlim
  refine hlim.congr fun N ↦ ?_
  have hLp1 := (memLp_two_quadSqTerm1 hZ θ N).integrable one_le_two
  have hLp2 := (memLp_two_quadSqTerm2 hZ θ N).integrable one_le_two
  have hLp3 := (memLp_two_quadSqTerm3 hZ θ N).integrable one_le_two
  have heq_int :
      (∫ ω, (onesVec N ⬝ᵥ ((centeredMatrix Z P N ω ^ 2) *ᵥ onesVec N)) ∂P) =
        (∫ ω, quadSqTerm1 Z θ N ω ∂P) + (∫ ω, quadSqTerm2 Z θ N ω ∂P) +
          2 * (∫ ω, quadSqTerm3 Z θ N ω ∂P) := by
    simp_rw [onesVec_centeredMatrix_sq_eq_terms hZ hmean N]
    rw [integral_add (f := fun ω ↦ quadSqTerm1 Z θ N ω + quadSqTerm2 Z θ N ω) (hLp1.add hLp2)
      (hLp3.const_mul 2), integral_add hLp1 hLp2, integral_const_mul]
  change ((N : ℝ) ^ 2)⁻¹ * ∫ ω, quadSqTerm1 Z θ N ω ∂P +
      ((N : ℝ) ^ 2)⁻¹ * ∫ ω, quadSqTerm2 Z θ N ω ∂P +
      ((N : ℝ) ^ 2)⁻¹ * (2 * ∫ ω, quadSqTerm3 Z θ N ω ∂P) = _
  rw [heq_int]
  ring

private theorem variance_add_add_two_mul_le [IsProbabilityMeasure P] {A B D : Ω → ℝ}
    (hA : MemLp A 2 P) (hB : MemLp B 2 P) (hD : MemLp D 2 P) :
    Var[fun ω ↦ A ω + B ω + 2 * D ω; P] ≤ 6 * (Var[A; P] + Var[B; P] + Var[D; P]) := by
  let U : Ω → ℝ := fun ω ↦ A ω + B ω + 2 * D ω
  have hU : MemLp U 2 P := (hA.add hB).add (hD.const_mul 2)
  have hAi := hA.integrable one_le_two
  have hBi := hB.integrable one_le_two
  have hDi := hD.integrable one_le_two
  have hU_mean : ∫ ω, U ω ∂P = (∫ ω, A ω ∂P) + (∫ ω, B ω ∂P) + 2 * (∫ ω, D ω ∂P) := by
    simp only [U]
    rw [integral_add (f := fun ω ↦ A ω + B ω) (hAi.add hBi) (hDi.const_mul 2),
      integral_add hAi hBi, integral_const_mul]
  have hAsq : Integrable (fun ω ↦ (A ω - P[A]) ^ 2) P := (hA.sub (memLp_const _)).integrable_sq
  have hBsq : Integrable (fun ω ↦ (B ω - P[B]) ^ 2) P := (hB.sub (memLp_const _)).integrable_sq
  have hDsq : Integrable (fun ω ↦ (D ω - P[D]) ^ 2) P := (hD.sub (memLp_const _)).integrable_sq
  have hUsq : Integrable (fun ω ↦ (U ω - P[U]) ^ 2) P := (hU.sub (memLp_const _)).integrable_sq
  have hrhs_int :
      6 * (Var[A; P] + Var[B; P] + Var[D; P]) =
        ∫ ω, 6 * (((A ω - P[A]) ^ 2 + (B ω - P[B]) ^ 2) + (D ω - P[D]) ^ 2) ∂P := by
    rw [integral_const_mul,
      integral_add (f := fun ω ↦ (A ω - P[A]) ^ 2 + (B ω - P[B]) ^ 2) (hAsq.add hBsq) hDsq,
      integral_add hAsq hBsq, ← variance_eq_integral hA.aemeasurable,
      ← variance_eq_integral hB.aemeasurable, ← variance_eq_integral hD.aemeasurable]
  rw [variance_eq_integral hU.aemeasurable, hrhs_int]
  refine integral_mono hUsq (((hAsq.add hBsq).add hDsq).const_mul 6) fun ω ↦ ?_
  change (U ω - ∫ ω', U ω' ∂P) ^ 2 ≤
    6 * (((A ω - P[A]) ^ 2 + (B ω - P[B]) ^ 2) + (D ω - P[D]) ^ 2)
  rw [hU_mean]
  let a : ℝ := A ω - P[A]; let b : ℝ := B ω - P[B]; let d : ℝ := D ω - P[D]
  have hlin : U ω - (P[A] + P[B] + 2 * P[D]) = a + b + 2 * d := by simp only [U, a, b, d]; ring
  rw [hlin]
  nlinarith [sq_nonneg (a - b), sq_nonneg (2 * a - d), sq_nonneg (2 * b - d)]

private theorem variance_triple_sum_le_sum_abs_cov {θ : ℝ} (hZ : IsGaussianProcess Z P)
    (hstat : IsStationaryProcess Z P) (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ) (N : ℕ)
    (α₁ α₂ : Fin N × Fin N × Fin N → ℤ × ℤ) :
    Var[fun ω ↦ ∑ t : Fin N × Fin N × Fin N,
        centeredProcess Z θ (α₁ t) ω * centeredProcess Z θ (α₂ t) ω; P] ≤
      ∑ t₁ : Fin N × Fin N × Fin N, ∑ t₂ : Fin N × Fin N × Fin N,
        (|covKernel Z P ((α₁ t₁).1 - (α₁ t₂).1) ((α₁ t₁).2 - (α₁ t₂).2)| *
            |covKernel Z P ((α₂ t₁).1 - (α₂ t₂).1) ((α₂ t₁).2 - (α₂ t₂).2)| +
          |covKernel Z P ((α₁ t₁).1 - (α₂ t₂).1) ((α₁ t₁).2 - (α₂ t₂).2)| *
            |covKernel Z P ((α₂ t₁).1 - (α₁ t₂).1) ((α₂ t₁).2 - (α₁ t₂).2)|) := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hvar := variance_fun_sum (μ := P)
    (X := fun t : Fin N × Fin N × Fin N ↦ fun ω ↦
      centeredProcess Z θ (α₁ t) ω * centeredProcess Z θ (α₂ t) ω)
    (fun t ↦ memLp_two_mul_centeredProcess hZ θ (α₁ t) (α₂ t))
  rw [← abs_of_nonneg (variance_nonneg _ _), hvar]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t₁ _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t₂ _ ↦ ?_)
  rw [cov_mul_centeredProcess_mul_centeredProcess hZ hstat hmean]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])

private theorem sum_sub_abs_covKernel_fst_le
    (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|)) (N : ℕ) (v : ℤ) :
    (∑ i : Fin N, ∑ i' : Fin N, |covKernel Z P ((i : ℤ) - (i' : ℤ)) v|) ≤
      (N : ℝ) * ∑' u : ℤ, |covKernel Z P u v| := by
  refine (Finset.sum_le_sum fun i _ ↦ sum_comp_le_tsum_of_injective
    (fun u ↦ abs_nonneg (covKernel Z P u v)) (summable_abs_covKernel_fst hsum v)
    (fun x₁ x₂ h ↦ by ext; omega)).trans (by simp)

private theorem sum_sub_abs_covKernel_snd_le
    (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|)) (N : ℕ) (u : ℤ) :
    (∑ k : Fin N, ∑ k' : Fin N, |covKernel Z P u ((k : ℤ) - (k' : ℤ))|) ≤
      (N : ℝ) * ∑' v : ℤ, |covKernel Z P u v| := by
  refine (Finset.sum_le_sum fun k _ ↦ sum_comp_le_tsum_of_injective
    (fun v ↦ abs_nonneg (covKernel Z P u v)) (summable_abs_covKernel_snd hsum u)
    (fun x₁ x₂ h ↦ by ext; omega)).trans (by simp)

private theorem tsum_col_abs_covKernel_eq
    (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|)) :
    (∑' v : ℤ, ∑' u : ℤ, |covKernel Z P u v|) =
      ∑' p : ℤ × ℤ, |covKernel Z P p.1 p.2| := by
  have h1 : (∑' v : ℤ, ∑' u : ℤ, |covKernel Z P u v|) = ∑' p : ℤ × ℤ, |covKernel Z P p.2 p.1| :=
    (hsum.prod_symm).tsum_prod.symm
  exact h1.trans (Equiv.tsum_eq (Equiv.prodComm ℤ ℤ) fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|)

private theorem sum_prod3_diag_eq {N : ℕ}
    (F G : Fin N → Fin N → Fin N → Fin N → ℝ) :
    (∑ t₁ : Fin N × Fin N × Fin N, ∑ t₂ : Fin N × Fin N × Fin N,
        F t₁.2.1 t₂.2.1 t₁.1 t₂.1 * G t₁.2.1 t₂.2.1 t₁.2.2 t₂.2.2) =
      ∑ j : Fin N, ∑ j' : Fin N,
        (∑ i : Fin N, ∑ i' : Fin N, F j j' i i') *
        (∑ k : Fin N, ∑ k' : Fin N, G j j' k k') := by
  let e : (Fin N × Fin N × Fin N) × (Fin N × Fin N × Fin N) ≃
      (Fin N × Fin N) × (Fin N × Fin N) × (Fin N × Fin N) :=
    { toFun := fun ⟨⟨i, j, k⟩, ⟨i', j', k'⟩⟩ ↦ ⟨⟨j, j'⟩, ⟨i, i'⟩, ⟨k, k'⟩⟩
      invFun := fun ⟨⟨j, j'⟩, ⟨i, i'⟩, ⟨k, k'⟩⟩ ↦ ⟨⟨i, j, k⟩, ⟨i', j', k'⟩⟩
      left_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e.symm]
  simp only [e, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  simp_rw [← Finset.mul_sum]

private theorem sum_prod3_cross_eq {N : ℕ}
    (F G : Fin N → Fin N → Fin N → Fin N → ℝ) :
    (∑ t₁ : Fin N × Fin N × Fin N, ∑ t₂ : Fin N × Fin N × Fin N,
        F t₁.2.1 t₂.2.1 t₁.1 t₂.2.2 * G t₁.2.1 t₂.2.1 t₂.1 t₁.2.2) =
      ∑ j : Fin N, ∑ j' : Fin N,
        (∑ i : Fin N, ∑ k' : Fin N, F j j' i k') *
        (∑ i' : Fin N, ∑ k : Fin N, G j j' i' k) := by
  let e : (Fin N × Fin N × Fin N) × (Fin N × Fin N × Fin N) ≃
      (Fin N × Fin N) × (Fin N × Fin N) × (Fin N × Fin N) :=
    { toFun := fun ⟨⟨i, j, k⟩, ⟨i', j', k'⟩⟩ ↦ ⟨⟨j, j'⟩, ⟨i, k'⟩, ⟨i', k⟩⟩
      invFun := fun ⟨⟨j, j'⟩, ⟨i, k'⟩, ⟨i', k⟩⟩ ↦ ⟨⟨i, j, k⟩, ⟨i', j', k'⟩⟩
      left_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e.symm]
  simp only [e, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k' _ ↦ ?_
  simp_rw [← Finset.mul_sum]

private theorem sum_two_mul_sq_slice_le {g : ℤ → ℤ → ℝ} (hg0 : ∀ u v, 0 ≤ g u v)
    (hg_sum : Summable (fun p : ℤ × ℤ ↦ g p.1 p.2)) (N : ℕ) :
    (∑ j : Fin N, ∑ j' : Fin N,
        2 * (∑ i : Fin N, ∑ i' : Fin N, g ((i : ℤ) - (i' : ℤ)) ((j : ℤ) - (j' : ℤ))) ^ 2) ≤
      2 * (∑' p : ℤ × ℤ, g p.1 p.2) ^ 2 * (N : ℝ) ^ 3 := by
  let C : ℝ := ∑' p : ℤ × ℤ, g p.1 p.2
  let a : ℤ → ℝ := fun v ↦ ∑' u : ℤ, g u v
  have ha0 (v : ℤ) : 0 ≤ a v := tsum_nonneg fun u ↦ hg0 u v
  have ha_sum : Summable a := (hg_sum.prod_symm).prod
  have ha_tsum : (∑' v : ℤ, a v) = C :=
    (hg_sum.prod_symm).tsum_prod.symm.trans
      (Equiv.tsum_eq (Equiv.prodComm ℤ ℤ) fun p : ℤ × ℤ ↦ g p.1 p.2)
  have ha_le (v : ℤ) : a v ≤ C := by
    rw [← ha_tsum]; simpa using ha_sum.sum_le_tsum {v} (fun w _ ↦ ha0 w)
  have hper_pair (j j' : Fin N) :
      2 * (∑ i : Fin N, ∑ i' : Fin N, g ((i : ℤ) - (i' : ℤ)) ((j : ℤ) - (j' : ℤ))) ^ 2 ≤
        2 * (N : ℝ) ^ 2 * C * a ((j : ℤ) - (j' : ℤ)) := by
    let S := ∑ i : Fin N, ∑ i' : Fin N, g ((i : ℤ) - (i' : ℤ)) ((j : ℤ) - (j' : ℤ))
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hg0 _ _
    have hSle : S ≤ (N : ℝ) * a ((j : ℤ) - (j' : ℤ)) := by
      refine (Finset.sum_le_sum fun i _ ↦ sum_comp_le_tsum_of_injective (fun u ↦ hg0 u _)
        (hg_sum.prod_symm.prod_factor _) (fun x₁ x₂ h ↦ by ext; omega)).trans (by simp [a])
    have hsq : S ^ 2 ≤ ((N : ℝ) * a ((j : ℤ) - (j' : ℤ))) ^ 2 := pow_le_pow_left₀ hS0 hSle 2
    have hsq2 : ((N : ℝ) * a ((j : ℤ) - (j' : ℤ))) ^ 2 ≤
        (N : ℝ) ^ 2 * C * a ((j : ℤ) - (j' : ℤ)) := by
      have hrew : ((N : ℝ) * a ((j : ℤ) - (j' : ℤ))) ^ 2 =
          (N : ℝ) ^ 2 * a ((j : ℤ) - (j' : ℤ)) * a ((j : ℤ) - (j' : ℤ)) := by ring
      have hrew2 : (N : ℝ) ^ 2 * C * a ((j : ℤ) - (j' : ℤ)) =
          ((N : ℝ) ^ 2 * a ((j : ℤ) - (j' : ℤ))) * C := by ring
      rw [hrew, hrew2]
      exact mul_le_mul_of_nonneg_left (ha_le _) (mul_nonneg (sq_nonneg _) (ha0 _))
    change 2 * S ^ 2 ≤ 2 * (N : ℝ) ^ 2 * C * a ((j : ℤ) - (j' : ℤ))
    linarith
  refine (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun j' _ ↦ hper_pair j j').trans ?_
  have hper_j (j : Fin N) :
      (∑ j' : Fin N, 2 * (N : ℝ) ^ 2 * C * a ((j : ℤ) - (j' : ℤ))) ≤ 2 * (N : ℝ) ^ 2 * C * C := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by
      have hC0 : 0 ≤ C := tsum_nonneg fun p ↦ hg0 p.1 p.2
      positivity)
    rw [← ha_tsum]
    exact sum_comp_le_tsum_of_injective ha0 ha_sum (fun x₁ x₂ h ↦ by ext; omega)
  refine (Finset.sum_le_sum fun j _ ↦ hper_j j).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, C]
  ring

private theorem variance_quadSqTerm1_le {θ : ℝ} (hZ : IsGaussianProcess Z P)
    (hstat : IsStationaryProcess Z P) (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ)
    (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|)) (N : ℕ) :
    Var[quadSqTerm1 Z θ N; P] ≤
      2 * (∑' p : ℤ × ℤ, |covKernel Z P p.1 p.2|) ^ 2 * (N : ℝ) ^ 3 := by
  have heq :
      quadSqTerm1 Z θ N = fun ω ↦ ∑ t : Fin N × Fin N × Fin N,
        centeredProcess Z θ ((t.1 : ℤ) + 1, (t.2.1 : ℤ) + 1) ω *
          centeredProcess Z θ ((t.2.2 : ℤ) + 1, (t.2.1 : ℤ) + 1) ω := by
    ext ω; simp only [quadSqTerm1, Fintype.sum_prod_type]
  rw [heq]
  refine (variance_triple_sum_le_sum_abs_cov hZ hstat hmean N _ _).trans ?_
  simp only [add_sub_add_right_eq_sub, Finset.sum_add_distrib]
  let F : Fin N → Fin N → Fin N → Fin N → ℝ :=
    fun j j' i i' ↦ |covKernel Z P ((i : ℤ) - (i' : ℤ)) ((j : ℤ) - (j' : ℤ))|
  have hp1 :
      (∑ t₁ : Fin N × Fin N × Fin N, ∑ t₂ : Fin N × Fin N × Fin N,
          |covKernel Z P ((t₁.1 : ℤ) - (t₂.1 : ℤ)) ((t₁.2.1 : ℤ) - (t₂.2.1 : ℤ))| *
            |covKernel Z P ((t₁.2.2 : ℤ) - (t₂.2.2 : ℤ)) ((t₁.2.1 : ℤ) - (t₂.2.1 : ℤ))|) =
        ∑ j : Fin N, ∑ j' : Fin N,
          (∑ i : Fin N, ∑ i' : Fin N, F j j' i i') *
            (∑ k : Fin N, ∑ k' : Fin N, F j j' k k') := sum_prod3_diag_eq F F
  have hp2 :
      (∑ t₁ : Fin N × Fin N × Fin N, ∑ t₂ : Fin N × Fin N × Fin N,
          |covKernel Z P ((t₁.1 : ℤ) - (t₂.2.2 : ℤ)) ((t₁.2.1 : ℤ) - (t₂.2.1 : ℤ))| *
            |covKernel Z P ((t₁.2.2 : ℤ) - (t₂.1 : ℤ)) ((t₁.2.1 : ℤ) - (t₂.2.1 : ℤ))|) =
        ∑ j : Fin N, ∑ j' : Fin N,
          (∑ i : Fin N, ∑ k' : Fin N, F j j' i k') *
            (∑ i' : Fin N, ∑ k : Fin N, F j j' k i') :=
    sum_prod3_cross_eq F (fun j j' i' k ↦ F j j' k i')
  rw [hp1, hp2, ← Finset.sum_add_distrib]
  have hcombine :
      (∑ j : Fin N,
        ((∑ j' : Fin N, (∑ i : Fin N, ∑ i' : Fin N, F j j' i i') *
            (∑ k : Fin N, ∑ k' : Fin N, F j j' k k')) +
          ∑ j' : Fin N, (∑ i : Fin N, ∑ k' : Fin N, F j j' i k') *
            (∑ i' : Fin N, ∑ k : Fin N, F j j' k i'))) =
        ∑ j : Fin N, ∑ j' : Fin N, 2 * (∑ i : Fin N, ∑ i' : Fin N, F j j' i i') ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    have hsw : (∑ i' : Fin N, ∑ k : Fin N, F j j' k i') = ∑ i : Fin N, ∑ i' : Fin N, F j j' i i' :=
      Finset.sum_comm
    rw [hsw]; ring
  rw [hcombine]
  exact sum_two_mul_sq_slice_le (fun _ _ ↦ abs_nonneg _) hsum N

private theorem variance_quadSqTerm2_le {θ : ℝ} (hZ : IsGaussianProcess Z P)
    (hstat : IsStationaryProcess Z P) (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ)
    (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|)) (N : ℕ) :
    Var[quadSqTerm2 Z θ N; P] ≤
      2 * (∑' p : ℤ × ℤ, |covKernel Z P p.1 p.2|) ^ 2 * (N : ℝ) ^ 3 := by
  have heq :
      quadSqTerm2 Z θ N = fun ω ↦ ∑ t : Fin N × Fin N × Fin N,
        centeredProcess Z θ ((t.2.1 : ℤ) + 1, (t.1 : ℤ) + 1) ω *
          centeredProcess Z θ ((t.2.1 : ℤ) + 1, (t.2.2 : ℤ) + 1) ω := by
    ext ω; simp only [quadSqTerm2, Fintype.sum_prod_type]
  rw [heq]
  refine (variance_triple_sum_le_sum_abs_cov hZ hstat hmean N _ _).trans ?_
  simp only [add_sub_add_right_eq_sub, Finset.sum_add_distrib]
  let F : Fin N → Fin N → Fin N → Fin N → ℝ :=
    fun j j' i i' ↦ |covKernel Z P ((j : ℤ) - (j' : ℤ)) ((i : ℤ) - (i' : ℤ))|
  have hp1 :
      (∑ t₁ : Fin N × Fin N × Fin N, ∑ t₂ : Fin N × Fin N × Fin N,
          |covKernel Z P ((t₁.2.1 : ℤ) - (t₂.2.1 : ℤ)) ((t₁.1 : ℤ) - (t₂.1 : ℤ))| *
            |covKernel Z P ((t₁.2.1 : ℤ) - (t₂.2.1 : ℤ)) ((t₁.2.2 : ℤ) - (t₂.2.2 : ℤ))|) =
        ∑ j : Fin N, ∑ j' : Fin N,
          (∑ i : Fin N, ∑ i' : Fin N, F j j' i i') *
            (∑ k : Fin N, ∑ k' : Fin N, F j j' k k') := sum_prod3_diag_eq F F
  have hp2 :
      (∑ t₁ : Fin N × Fin N × Fin N, ∑ t₂ : Fin N × Fin N × Fin N,
          |covKernel Z P ((t₁.2.1 : ℤ) - (t₂.2.1 : ℤ)) ((t₁.1 : ℤ) - (t₂.2.2 : ℤ))| *
            |covKernel Z P ((t₁.2.1 : ℤ) - (t₂.2.1 : ℤ)) ((t₁.2.2 : ℤ) - (t₂.1 : ℤ))|) =
        ∑ j : Fin N, ∑ j' : Fin N,
          (∑ i : Fin N, ∑ k' : Fin N, F j j' i k') *
            (∑ i' : Fin N, ∑ k : Fin N, F j j' k i') :=
    sum_prod3_cross_eq F (fun j j' i' k ↦ F j j' k i')
  rw [hp1, hp2, ← Finset.sum_add_distrib]
  have hcombine :
      (∑ j : Fin N,
        ((∑ j' : Fin N, (∑ i : Fin N, ∑ i' : Fin N, F j j' i i') *
            (∑ k : Fin N, ∑ k' : Fin N, F j j' k k')) +
          ∑ j' : Fin N, (∑ i : Fin N, ∑ k' : Fin N, F j j' i k') *
            (∑ i' : Fin N, ∑ k : Fin N, F j j' k i'))) =
        ∑ j : Fin N, ∑ j' : Fin N, 2 * (∑ i : Fin N, ∑ i' : Fin N, F j j' i i') ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    have hsw : (∑ i' : Fin N, ∑ k : Fin N, F j j' k i') = ∑ i : Fin N, ∑ i' : Fin N, F j j' i i' :=
      Finset.sum_comm
    rw [hsw]; ring
  rw [hcombine]
  have htsum_swap :
      (∑' p : ℤ × ℤ, |covKernel Z P p.2 p.1|) = ∑' p : ℤ × ℤ, |covKernel Z P p.1 p.2| :=
    Equiv.tsum_eq (Equiv.prodComm ℤ ℤ) (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|)
  rw [← htsum_swap]
  exact sum_two_mul_sq_slice_le (g := fun u v ↦ |covKernel Z P v u|)
    (fun _ _ ↦ abs_nonneg _) hsum.prod_symm N

private theorem variance_quadSqTerm3_le {θ : ℝ} (hZ : IsGaussianProcess Z P)
    (hstat : IsStationaryProcess Z P) (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ)
    (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|)) (N : ℕ) :
    Var[quadSqTerm3 Z θ N; P] ≤
      2 * (∑' p : ℤ × ℤ, |covKernel Z P p.1 p.2|) ^ 2 * (N : ℝ) ^ 3 := by
  let C : ℝ := ∑' p : ℤ × ℤ, |covKernel Z P p.1 p.2|
  let a : ℤ → ℝ := fun v ↦ ∑' u : ℤ, |covKernel Z P u v|
  let b : ℤ → ℝ := fun u ↦ ∑' v : ℤ, |covKernel Z P u v|
  have ha0 (v : ℤ) : 0 ≤ a v := tsum_nonneg fun _ ↦ abs_nonneg _
  have hb0 (u : ℤ) : 0 ≤ b u := tsum_nonneg fun _ ↦ abs_nonneg _
  have ha_sum : Summable a := (hsum.prod_symm).prod
  have hb_sum : Summable b := summable_tsum_abs_covKernel hsum
  have ha_tsum : (∑' v : ℤ, a v) = C := tsum_col_abs_covKernel_eq hsum
  have hb_tsum : (∑' u : ℤ, b u) = C := tsum_abs_covKernel_eq_tsum_prod hsum
  have ha_le (v : ℤ) : a v ≤ C := by
    rw [← ha_tsum]; simpa using ha_sum.sum_le_tsum {v} (fun w _ ↦ ha0 w)
  have hC0 : 0 ≤ C := tsum_nonneg fun _ ↦ abs_nonneg _
  have heq :
      quadSqTerm3 Z θ N = fun ω ↦ ∑ t : Fin N × Fin N × Fin N,
        centeredProcess Z θ ((t.1 : ℤ) + 1, (t.2.1 : ℤ) + 1) ω *
          centeredProcess Z θ ((t.2.1 : ℤ) + 1, (t.2.2 : ℤ) + 1) ω := by
    ext ω; simp only [quadSqTerm3, Fintype.sum_prod_type]
  rw [heq]
  refine (variance_triple_sum_le_sum_abs_cov hZ hstat hmean N _ _).trans ?_
  simp only [add_sub_add_right_eq_sub, Finset.sum_add_distrib]
  have hpair1 :
      (∑ t₁ : Fin N × Fin N × Fin N, ∑ t₂ : Fin N × Fin N × Fin N,
          |covKernel Z P ((t₁.1 : ℤ) - (t₂.1 : ℤ)) ((t₁.2.1 : ℤ) - (t₂.2.1 : ℤ))| *
            |covKernel Z P ((t₁.2.1 : ℤ) - (t₂.2.1 : ℤ)) ((t₁.2.2 : ℤ) - (t₂.2.2 : ℤ))|) ≤
        C ^ 2 * (N : ℝ) ^ 3 := by
    have hfac1 := sum_prod3_diag_eq
      (fun j j' i i' : Fin N ↦ |covKernel Z P ((i : ℤ) - (i' : ℤ)) ((j : ℤ) - (j' : ℤ))|)
      (fun j j' k k' : Fin N ↦ |covKernel Z P ((j : ℤ) - (j' : ℤ)) ((k : ℤ) - (k' : ℤ))|)
    rw [hfac1]
    have hper_pair (j j' : Fin N) :
        (∑ i : Fin N, ∑ i' : Fin N,
            |covKernel Z P ((i : ℤ) - (i' : ℤ)) ((j : ℤ) - (j' : ℤ))|) *
          (∑ k : Fin N, ∑ k' : Fin N,
            |covKernel Z P ((j : ℤ) - (j' : ℤ)) ((k : ℤ) - (k' : ℤ))|) ≤
          (N : ℝ) ^ 2 * C * b ((j : ℤ) - (j' : ℤ)) := by
      have hA := sum_sub_abs_covKernel_fst_le hsum N ((j : ℤ) - (j' : ℤ))
      have hB := sum_sub_abs_covKernel_snd_le hsum N ((j : ℤ) - (j' : ℤ))
      have hB0' : 0 ≤ ∑ k : Fin N, ∑ k' : Fin N,
          |covKernel Z P ((j : ℤ) - (j' : ℤ)) ((k : ℤ) - (k' : ℤ))| :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hA_max : (N : ℝ) * a ((j : ℤ) - (j' : ℤ)) ≤ (N : ℝ) * C :=
        mul_le_mul_of_nonneg_left (ha_le _) (Nat.cast_nonneg N)
      exact (mul_le_mul hA hB hB0' (mul_nonneg (Nat.cast_nonneg N) (ha0 _))).trans <|
        (mul_le_mul_of_nonneg_right hA_max (mul_nonneg (Nat.cast_nonneg N) (hb0 _))).trans
          (by ring_nf; rfl)
    refine (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun j' _ ↦ hper_pair j j').trans ?_
    have hper_j (j : Fin N) :
        (∑ j' : Fin N, (N : ℝ) ^ 2 * C * b ((j : ℤ) - (j' : ℤ))) ≤ (N : ℝ) ^ 2 * C * C := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← hb_tsum]
      exact sum_comp_le_tsum_of_injective hb0 hb_sum (fun x₁ x₂ h ↦ by ext; omega)
    refine (Finset.sum_le_sum fun j _ ↦ hper_j j).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hpair2 :
      (∑ t₁ : Fin N × Fin N × Fin N, ∑ t₂ : Fin N × Fin N × Fin N,
          |covKernel Z P ((t₁.1 : ℤ) - (t₂.2.1 : ℤ)) ((t₁.2.1 : ℤ) - (t₂.2.2 : ℤ))| *
            |covKernel Z P ((t₁.2.1 : ℤ) - (t₂.1 : ℤ)) ((t₁.2.2 : ℤ) - (t₂.2.1 : ℤ))|) ≤
        C ^ 2 * (N : ℝ) ^ 3 := by
    let F₂ : Fin N → Fin N → Fin N → Fin N → ℝ :=
      fun j j' i k' ↦ |covKernel Z P ((i : ℤ) - (j' : ℤ)) ((j : ℤ) - (k' : ℤ))|
    let G₂ : Fin N → Fin N → Fin N → Fin N → ℝ :=
      fun j j' i' k ↦ |covKernel Z P ((j : ℤ) - (i' : ℤ)) ((k : ℤ) - (j' : ℤ))|
    have hfac2 :
        (∑ t₁ : Fin N × Fin N × Fin N, ∑ t₂ : Fin N × Fin N × Fin N,
            |covKernel Z P ((t₁.1 : ℤ) - (t₂.2.1 : ℤ)) ((t₁.2.1 : ℤ) - (t₂.2.2 : ℤ))| *
              |covKernel Z P ((t₁.2.1 : ℤ) - (t₂.1 : ℤ)) ((t₁.2.2 : ℤ) - (t₂.2.1 : ℤ))|) =
          ∑ j : Fin N, ∑ j' : Fin N,
            (∑ i : Fin N, ∑ k' : Fin N, F₂ j j' i k') *
              (∑ i' : Fin N, ∑ k : Fin N, G₂ j j' i' k) := sum_prod3_cross_eq F₂ G₂
    rw [hfac2]
    have hper_jj (j j' : Fin N) :
        (∑ i : Fin N, ∑ k' : Fin N, F₂ j j' i k') *
          (∑ i' : Fin N, ∑ k : Fin N, G₂ j j' i' k) ≤ C * C := by
      simp_rw [← Fintype.sum_prod_type']
      have hinj₁ : Function.Injective (fun p : Fin N × Fin N ↦
          (((p.1 : ℤ) - (j' : ℤ), (j : ℤ) - (p.2 : ℤ)) : ℤ × ℤ)) := by
        intro p₁ p₂ h; simp only [Prod.ext_iff] at h; ext <;> omega
      have hinj₂ : Function.Injective (fun q : Fin N × Fin N ↦
          (((j : ℤ) - (q.1 : ℤ), (q.2 : ℤ) - (j' : ℤ)) : ℤ × ℤ)) := by
        intro q₁ q₂ h; simp only [Prod.ext_iff] at h; ext <;> omega
      have hb1 : (∑ p : Fin N × Fin N, F₂ j j' p.1 p.2) ≤ C :=
        sum_comp_le_tsum_of_injective (g := fun r : ℤ × ℤ ↦ |covKernel Z P r.1 r.2|)
          (fun _ ↦ abs_nonneg _) hsum hinj₁
      have hb2 : (∑ q : Fin N × Fin N, G₂ j j' q.1 q.2) ≤ C :=
        sum_comp_le_tsum_of_injective (g := fun r : ℤ × ℤ ↦ |covKernel Z P r.1 r.2|)
          (fun _ ↦ abs_nonneg _) hsum hinj₂
      exact mul_le_mul hb1 hb2 (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hC0
    have hsum_jj :
        (∑ j : Fin N, ∑ j' : Fin N,
          (∑ i : Fin N, ∑ k' : Fin N, F₂ j j' i k') *
            (∑ i' : Fin N, ∑ k : Fin N, G₂ j j' i' k)) ≤ C ^ 2 * (N : ℝ) ^ 2 := by
      refine (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun j' _ ↦ hper_jj j j').trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring_nf; rfl
    refine hsum_jj.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg C))
    rcases Nat.eq_zero_or_pos N with rfl | hN_pos
    · norm_num
    · have h1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN_pos
      nlinarith [sq_nonneg (N : ℝ)]
  linarith

/-- Quantitative `O(N³)` variance bound for `1_N' W_N² 1_N` obtained from four-point Gaussian Wick
covariances and absolute summability of `covKernel`. -/
theorem variance_onesVec_centeredMatrix_sq_le {θ : ℝ}
    (hZ : IsGaussianProcess Z P) (hstat : IsStationaryProcess Z P)
    (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ)
    (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|)) (N : ℕ) :
    Var[fun ω ↦ onesVec N ⬝ᵥ ((centeredMatrix Z P N ω ^ 2) *ᵥ onesVec N); P] ≤
      36 * (∑' p : ℤ × ℤ, |covKernel Z P p.1 p.2|) ^ 2 * (N : ℝ) ^ 3 := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hfun :
      (fun ω ↦ onesVec N ⬝ᵥ ((centeredMatrix Z P N ω ^ 2) *ᵥ onesVec N)) =
        fun ω ↦ quadSqTerm1 Z θ N ω + quadSqTerm2 Z θ N ω + 2 * quadSqTerm3 Z θ N ω := by
    ext ω
    exact onesVec_centeredMatrix_sq_eq_terms hZ hmean N ω
  rw [hfun]
  have hcs := variance_add_add_two_mul_le (P := P)
    (memLp_two_quadSqTerm1 hZ θ N)
    (memLp_two_quadSqTerm2 hZ θ N)
    (memLp_two_quadSqTerm3 hZ θ N)
  have hv1 := variance_quadSqTerm1_le hZ hstat hmean hsum N
  have hv2 := variance_quadSqTerm2_le hZ hstat hmean hsum N
  have hv3 := variance_quadSqTerm3_le hZ hstat hmean hsum N
  linarith

/-- Asymptotic `o(N⁴)` bound on the variance of `1_N' W_N² 1_N`. -/
theorem isLittleO_variance_onesVec_centeredMatrix_sq {θ : ℝ}
    (hZ : IsGaussianProcess Z P) (hstat : IsStationaryProcess Z P)
    (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ)
    (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|)) :
    (fun N : ℕ ↦ Var[fun ω ↦ onesVec N ⬝ᵥ ((centeredMatrix Z P N ω ^ 2) *ᵥ onesVec N); P])
      =o[atTop] (fun N : ℕ ↦ (N : ℝ) ^ 4) := by
  let K : ℝ := 36 * (∑' p : ℤ × ℤ, |covKernel Z P p.1 p.2|) ^ 2
  have hBigO :
      (fun N : ℕ ↦ Var[fun ω ↦ onesVec N ⬝ᵥ ((centeredMatrix Z P N ω ^ 2) *ᵥ onesVec N); P])
        =O[atTop] (fun N : ℕ ↦ (N : ℝ) ^ 3) := by
    refine IsBigO.of_bound K (Eventually.of_forall fun N ↦ ?_)
    rw [Real.norm_of_nonneg (variance_nonneg _ _), Real.norm_of_nonneg (by positivity)]
    exact variance_onesVec_centeredMatrix_sq_le hZ hstat hmean hsum N
  have hpow : (fun N : ℕ ↦ (N : ℝ) ^ 3) =o[atTop] (fun N : ℕ ↦ (N : ℝ) ^ 4) :=
    (isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) (by norm_num : 3 < 4)).comp_tendsto
      tendsto_natCast_atTop_atTop
  exact hBigO.trans_isLittleO hpow

/-- **Convergence in Probability of `N⁻² 1_N' W_N² 1_N`**: for any stationary Gaussian field `Z` on
`ℤ × ℤ` with positive mean `θ > 0` and absolutely summable covariance kernel (without requiring the
total covariance sum to be nonzero), `N⁻² (1_N' W_N² 1_N)` converges in `P`-probability to `2 α θ`.
-/
theorem tendstoInMeasure_inv_sq_mul_onesVec_centeredMatrix_sq {θ : ℝ}
    (hZ : IsGaussianProcess Z P) (hstat : IsStationaryProcess Z P) (hθ : 0 < θ)
    (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ)
    (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|)) :
    TendstoInMeasure P
      (fun (N : ℕ) (ω : Ω) ↦
        ((N : ℝ) ^ 2)⁻¹ * (onesVec N ⬝ᵥ ((centeredMatrix Z P N ω ^ 2) *ᵥ onesVec N)))
      atTop (fun _ ↦ 2 * asymptoticMean Z P θ * θ) := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  let Q : ℕ → Ω → ℝ :=
    fun N ω ↦ ((N : ℝ) ^ 2)⁻¹ * (onesVec N ⬝ᵥ ((centeredMatrix Z P N ω ^ 2) *ᵥ onesVec N))
  refine tendstoInMeasure_const_of_tendsto_integral_and_variance (Y := Q)
    (fun N ↦ ?_) ?_ ?_
  · have hfun :
        Q N = fun ω ↦ ((N : ℝ) ^ 2)⁻¹ *
          (quadSqTerm1 Z θ N ω + quadSqTerm2 Z θ N ω + 2 * quadSqTerm3 Z θ N ω) := by
      ext ω
      exact congrArg (((N : ℝ) ^ 2)⁻¹ * ·) (onesVec_centeredMatrix_sq_eq_terms hZ hmean N ω)
    rw [hfun]
    exact (((memLp_two_quadSqTerm1 hZ θ N).add (memLp_two_quadSqTerm2 hZ θ N)).add
      ((memLp_two_quadSqTerm3 hZ θ N).const_mul 2)).const_mul _
  · dsimp only [Q]
    simp_rw [integral_const_mul]
    rw [two_mul_asymptoticMean_mul_eq Z P hθ.ne']
    exact tendsto_inv_sq_mul_integral_onesVec_centeredMatrix_sq hZ hstat hmean hsum
  · have hdiv :=
      (isLittleO_variance_onesVec_centeredMatrix_sq hZ hstat hmean hsum).tendsto_div_nhds_zero
    refine hdiv.congr fun N ↦ ?_
    dsimp only [Q]
    rw [variance_const_mul]
    ring

end SquaredQuadraticForm

end Papers.arxiv_2409_05858
