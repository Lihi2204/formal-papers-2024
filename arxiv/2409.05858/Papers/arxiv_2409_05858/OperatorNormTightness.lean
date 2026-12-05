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

public import PaperLib.Probability.Tightness
public import Papers.arxiv_2409_05858.Setup

import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.Analysis.InnerProductSpace.QuadraticForm.Net
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Operator-Norm Tightness and Rank-One Perturbation Neumann Expansion

This module formalizes the stochastic tightness of the centered operator norm `N^{-1/2} ‖W_N‖`
and the deterministic rank-one perturbation, top-eigenvector overlap, and Neumann resolvent
expansion for Arijit Chakrabarty, Rajat Subhra Hazra, and Moumanti Podder, *"Largest eigenvalue
of positive mean Gaussian matrices"* (`arXiv:2409.05858v2`), under standard Lean axioms:

1. **Quadratic forms, squared-Gaussian moment-generating function, and operator-norm tightness**:
   centered Gaussian law of `x' W_N x`, uniform variance bound `Var(x' W_N x) ≤ 4 ∑ |R(u, v)|` over
   the unit sphere, exact and `√2`-bounded exponential quadratic moments, quantitative quarter-net
   tail estimate, and stochastic tightness of `{N^{-1/2} ‖W_N‖}` over `{N | 1 ≤ N}` and `atTop`.
2. **Deterministic rank-one perturbation, top-eigenvector overlap, and Neumann expansion**:
   top eigenvalue `2Nθ` of `(2θ) 1_N 1_N'`, Weyl's perturbation bound, unit top-eigenvector overlap
   `|(N : ℝ)⁻¹ (1_N' v)² - 1| ≤ ‖W‖ / (Nθ)`, secular resolvent identities, general `n`-th order and
   cubic (`n = 2`) Neumann expansions, and submultiplicative remainder bounds.

## Main declarations

* `Papers.«arxiv-2409.05858».hasLaw_quadForm_centeredMatrix`,
  `Papers.«arxiv-2409.05858».variance_quadForm_centeredMatrix_le`:
  mean-zero Gaussian law and uniform variance upper bound for unit-vector quadratic forms of
  `centeredMatrix`.
* `Papers.«arxiv-2409.05858».integrable_exp_sq_quadForm`,
  `Papers.«arxiv-2409.05858».integral_exp_sq_quadForm_eq`,
  `Papers.«arxiv-2409.05858».integral_exp_sq_quadForm_le_sqrt_two`:
  squared-Gaussian exponential integrability and exact / `√2`-bounded moment formulas.
* `Papers.«arxiv-2409.05858».measureReal_inv_sqrt_mul_opNorm_centeredMatrix_gt_le`,
  `Papers.«arxiv-2409.05858».isTightFamily_principal_inv_sqrt_mul_opNorm_centeredMatrix`,
  `Papers.«arxiv-2409.05858».isTightFamily_inv_sqrt_mul_opNorm_centeredMatrix`,
  `Papers.«arxiv-2409.05858».isTightFamily_inv_sqrt_mul_opNorm_centeredMatrix_iidBenchmarkLaw`:
  quarter-net operator-norm tail bound and `O_P(√N)` tightness of `‖W_N‖`.
* `Papers.«arxiv-2409.05858».isHermitian_smul_allOnesMatrix`,
  `Papers.«arxiv-2409.05858».nthEigenvalue_zero_smul_allOnesMatrix`,
  `Papers.«arxiv-2409.05858».abs_nthEigenvalue_zero_add_sub_le_opNorm`,
  `Papers.«arxiv-2409.05858».abs_largestEigenvalue_sub_two_mul_le_opNorm`,
  `Papers.«arxiv-2409.05858».exists_unit_top_eigenvector`,
  `Papers.«arxiv-2409.05858».abs_inv_mul_sq_onesVec_dotProduct_sub_one_le`:
  rank-one unperturbed top eigenvalue, Weyl perturbation bounds, and top-eigenvector overlap with
  `onesVec N`.
* `Papers.«arxiv-2409.05858».lt_nthEigenvalue_zero_of_opNorm_lt`,
  `Papers.«arxiv-2409.05858».opNorm_lt_nthEigenvalue_zero`,
  `Papers.«arxiv-2409.05858».norm_inv_smul_lt_one_of_opNorm_lt`,
  `Papers.«arxiv-2409.05858».onesVec_dotProduct_ne_zero_of_opNorm_lt`,
  `Papers.«arxiv-2409.05858».isUnit_smul_one_sub_of_opNorm_lt`,
  `Papers.«arxiv-2409.05858».isUnit_one_sub_inv_smul_of_opNorm_lt`,
  `Papers.«arxiv-2409.05858».one_eq_two_mul_onesVec_resolvent`,
  `Papers.«arxiv-2409.05858».nthEigenvalue_zero_eq_two_mul_onesVec_inv_one_sub`,
  `Papers.«arxiv-2409.05858».nthEigenvalue_zero_neumann_expansion_nth_order`,
  `Papers.«arxiv-2409.05858».nthEigenvalue_zero_neumann_expansion_cubic`,
  `Papers.«arxiv-2409.05858».abs_onesVec_pow_mul_inv_one_sub_le`,
  `Papers.«arxiv-2409.05858».exists_nontrivial_rankOne_neumann_perturbation`:
  resolvent invertibility, secular identities, `n`-th order and cubic Neumann expansions, and
  submultiplicative remainder bound.

## Source correspondence

* `main.tex`, Section 3:
  * Lemma 3.1 (lines 166–245): `(3.2)`–`(3.5)`, volumetric sphere net, quadratic-form variance
    bound, squared-Gaussian moment-generating function, and tightness of
    `{N^{-1/2} ‖W_N‖ : N = 1, 2, ...}`.
  * Proof of Theorem 2.1 (lines 337–405) and Remark 3.1 (lines 414–424): Weyl bound
    `|λ_1 - 2Nθ| ≤ ‖W‖`, unit top-eigenvector overlap with `1_N`, resolvent equation
    `λ_1 = 2θ 1_N' (I - λ_1^{-1} W)^{-1} 1_N`, general `n`-th order Neumann expansion (line 421),
    cubic expansion `(3.16)` (line 389), and operator-norm remainder inequality (lines 402–403).
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory Topology WithLp
open scoped BigOperators ENNReal NNReal ProbabilityTheory Matrix Matrix.Norms.L2Operator
open scoped RealInnerProductSpace

namespace Papers.arxiv_2409_05858

/-! ### 1. Quadratic forms, squared-Gaussian MGF, tail bound, and operator-norm tightness -/

section OperatorNormTightness

private def gridBox (N : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (1 : ℤ) N ×ˢ Finset.Icc (1 : ℤ) N

private def extVec (N : ℕ) (x : Fin N → ℝ) (i : ℤ) : ℝ :=
  if h : 1 ≤ i ∧ i ≤ N then x ⟨(i - 1).toNat, by omega⟩ else 0

private lemma extVec_coe_add_one (N : ℕ) (x : Fin N → ℝ) (i : Fin N) :
    extVec N x ((i : ℤ) + 1) = x i := by
  have hi : 1 ≤ (i : ℤ) + 1 ∧ (i : ℤ) + 1 ≤ N := ⟨by omega, by omega⟩
  rw [extVec, dite_eq_left hi]; congr 1; ext; simp

private lemma extVec_eq_zero_of_notMem_Icc {N : ℕ} (x : Fin N → ℝ) {i : ℤ}
    (hi : i ∉ Finset.Icc (1 : ℤ) N) : extVec N x i = 0 :=
  dite_eq_right (Finset.mem_Icc.not.mp hi)

private lemma sum_fin_eq_sum_Icc (N : ℕ) (f : ℤ → ℝ) :
    (∑ i : Fin N, f ((i : ℤ) + 1)) = ∑ u ∈ Finset.Icc (1 : ℤ) N, f u := by
  refine Finset.sum_bij (fun (i : Fin N) _ ↦ (i : ℤ) + 1)
    (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun _ _ _ _ hij ↦ Fin.ext (by omega)) (fun u hu ↦ ?_) (fun _ _ ↦ rfl)
  rw [Finset.mem_Icc] at hu
  refine ⟨⟨(u - 1).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
  dsimp only; rw [Int.toNat_of_nonneg (by omega)]; ring

private lemma sum_sq_extVec_eq (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    (∑ u ∈ Finset.Icc (1 : ℤ) N, (extVec N x.ofLp u) ^ 2) = ‖x‖ ^ 2 := by
  rw [← sum_fin_eq_sum_Icc N (fun u ↦ (extVec N x.ofLp u) ^ 2)]
  simp_rw [extVec_coe_add_one]; rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]

private lemma sum_abs_mul_shift_extVec_le (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) (hx : ‖x‖ = 1)
    (u : ℤ) :
    (∑ i ∈ Finset.Icc (1 : ℤ) N, |extVec N x.ofLp i| * |extVec N x.ofLp (i - u)|) ≤ 1 := by
  let S : Finset ℤ := Finset.Icc (1 : ℤ) N
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt S
    (fun i ↦ |extVec N x.ofLp i|) (fun i ↦ |extVec N x.ofLp (i - u)|)
  have hsq₁ : (∑ i ∈ S, |extVec N x.ofLp i| ^ 2) = 1 := by
    simp_rw [sq_abs]; rw [sum_sq_extVec_eq N x, hx, one_pow]
  have hsq₂ : (∑ i ∈ S, |extVec N x.ofLp (i - u)| ^ 2) ≤ 1 := by
    simp_rw [sq_abs]
    have hinj : Set.InjOn (fun i : ℤ ↦ i - u) S := fun a _ b _ (hab : a - u = b - u) ↦ by omega
    rw [← Finset.sum_image (f := fun m ↦ (extVec N x.ofLp m) ^ 2) hinj]
    calc
      (∑ m ∈ S.image (fun i ↦ i - u), (extVec N x.ofLp m) ^ 2) =
          ∑ m ∈ (S.image (fun i ↦ i - u)) ∩ S, (extVec N x.ofLp m) ^ 2 := by
        refine (Finset.sum_subset Finset.inter_subset_left fun m hm hnot ↦ ?_).symm
        have hmS : m ∉ S := fun hs ↦ hnot (Finset.mem_inter.mpr ⟨hm, hs⟩)
        rw [extVec_eq_zero_of_notMem_Icc x.ofLp hmS, zero_pow two_ne_zero]
      _ ≤ ∑ m ∈ S, (extVec N x.ofLp m) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ ↦ sq_nonneg _
      _ = 1 := by rw [sum_sq_extVec_eq N x, hx, one_pow]
  calc
    (∑ i ∈ S, |extVec N x.ofLp i| * |extVec N x.ofLp (i - u)|) ≤
        Real.sqrt (∑ i ∈ S, |extVec N x.ofLp i| ^ 2) *
          Real.sqrt (∑ i ∈ S, |extVec N x.ofLp (i - u)| ^ 2) := hcs
    _ ≤ Real.sqrt 1 * Real.sqrt 1 := by
      rw [hsq₁]; exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq₂) (Real.sqrt_nonneg _)
    _ = 1 := by simp

private lemma sum_Icc_abs_extVec_sub_eq (N : ℕ) (x : Fin N → ℝ) (g : ℤ → ℝ) :
    (∑ i ∈ Finset.Icc (1 : ℤ) N, ∑ k ∈ Finset.Icc (1 : ℤ) N,
        |extVec N x i| * |extVec N x k| * g (i - k)) =
      ∑ u ∈ Finset.Icc (1 - (N : ℤ)) ((N : ℤ) - 1),
        (∑ i ∈ Finset.Icc (1 : ℤ) N, |extVec N x i| * |extVec N x (i - u)|) * g u := by
  let S : Finset ℤ := Finset.Icc (1 : ℤ) N
  let U : Finset ℤ := Finset.Icc (1 - (N : ℤ)) ((N : ℤ) - 1)
  have dinner (i : ℤ) (hi : i ∈ S) :
      (∑ k ∈ S, |extVec N x i| * |extVec N x k| * g (i - k)) =
        ∑ u ∈ U, |extVec N x i| * |extVec N x (i - u)| * g u := by
    rw [Finset.mem_Icc] at hi
    have hinj : Set.InjOn (fun k : ℤ ↦ i - k) S := fun a _ b _ (hab : i - a = i - b) ↦ by omega
    have himg : (∑ k ∈ S, |extVec N x i| * |extVec N x k| * g (i - k)) =
        ∑ u ∈ S.image (fun k ↦ i - k), |extVec N x i| * |extVec N x (i - u)| * g u := by
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [show i - (i - k) = k by ring]
    rw [himg]
    refine Finset.sum_subset (fun u hu ↦ ?_) (fun u _ hnot ↦ ?_)
    · rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩
      rw [Finset.mem_Icc] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · have hk_not : i - u ∉ S := fun hkS ↦ hnot (Finset.mem_image.mpr ⟨i - u, hkS, by ring⟩)
      rw [extVec_eq_zero_of_notMem_Icc x hk_not, abs_zero, mul_zero, zero_mul]
  calc
    (∑ i ∈ S, ∑ k ∈ S, |extVec N x i| * |extVec N x k| * g (i - k)) =
        ∑ i ∈ S, ∑ u ∈ U, |extVec N x i| * |extVec N x (i - u)| * g u :=
      Finset.sum_congr rfl fun i hi ↦ dinner i hi
    _ = ∑ u ∈ U, ∑ i ∈ S, |extVec N x i| * |extVec N x (i - u)| * g u := Finset.sum_comm
    _ = ∑ u ∈ U, (∑ i ∈ S, |extVec N x i| * |extVec N x (i - u)|) * g u :=
      Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul ..).symm

private lemma quadForm_centeredMatrix_eq_sum_gridBox {Ω : Type*} [MeasurableSpace Ω]
    {Z : ℤ × ℤ → Ω → ℝ} {P : Measure Ω} {θ : ℝ} (hZ : IsGaussianProcess Z P)
    (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ) (N : ℕ) (x : Fin N → ℝ) (ω : Ω) :
    x ⬝ᵥ (centeredMatrix Z P N ω *ᵥ x) =
      ∑ p ∈ gridBox N, (2 * extVec N x p.1 * extVec N x p.2) * centeredProcess Z θ p ω := by
  rw [quadForm_centeredMatrix_eq hZ hmean N x ω, gridBox, Finset.sum_product, Finset.mul_sum,
    ← sum_fin_eq_sum_Icc]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, ← sum_fin_eq_sum_Icc]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [extVec_coe_add_one]; ring

variable {Ω : Type*} [MeasurableSpace Ω] {Z : ℤ × ℤ → Ω → ℝ} {P : Measure Ω}

/-- For a Gaussian process `Z` with constant mean `θ`, every deterministic quadratic form
`ω ↦ x' W_N(ω) x` has a mean-zero normal distribution with variance `Var(x' W_N x)`. -/
theorem hasLaw_quadForm_centeredMatrix {θ : ℝ} (hZ : IsGaussianProcess Z P)
    (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ) (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    HasLaw (fun ω ↦ x.ofLp ⬝ᵥ (centeredMatrix Z P N ω *ᵥ x.ofLp))
      (gaussianReal 0
        (Var[fun ω ↦ x.ofLp ⬝ᵥ (centeredMatrix Z P N ω *ᵥ x.ofLp); P]).toNNReal) P := by
  let c : ℤ × ℤ → ℝ := fun p ↦ 2 * extVec N x.ofLp p.1 * extVec N x.ofLp p.2
  have hfun : (fun ω ↦ x.ofLp ⬝ᵥ (centeredMatrix Z P N ω *ᵥ x.ofLp)) =
      fun ω ↦ ∑ p ∈ gridBox N, c p * centeredProcess Z θ p ω :=
    funext fun ω ↦ quadForm_centeredMatrix_eq_sum_gridBox hZ hmean N x.ofLp ω
  rw [hfun]
  exact hasLaw_sum_mul_centeredProcess hZ hmean (gridBox N) c

/-- For a stationary Gaussian process `Z` with constant mean `θ` and absolutely summable covariance
kernel `R`, the variance of `x' W_N x` is uniformly bounded by `4 ∑_{p ∈ ℤ × ℤ} |R(p)|` over all
unit vectors `x ∈ S^{N-1}`. -/
theorem variance_quadForm_centeredMatrix_le {θ : ℝ} (hZ : IsGaussianProcess Z P)
    (hstat : IsStationaryProcess Z P) (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ)
    (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|))
    (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) (hx : ‖x‖ = 1) :
    Var[fun ω ↦ x.ofLp ⬝ᵥ (centeredMatrix Z P N ω *ᵥ x.ofLp); P] ≤
      4 * ∑' p : ℤ × ℤ, |covKernel Z P p.1 p.2| := by
  let S : Finset ℤ := Finset.Icc (1 : ℤ) N
  let U : Finset ℤ := Finset.Icc (1 - (N : ℤ)) ((N : ℤ) - 1)
  let y : ℤ → ℝ := extVec N x.ofLp
  let c : ℤ × ℤ → ℝ := fun p ↦ 2 * y p.1 * y p.2
  have hfun : (fun ω ↦ x.ofLp ⬝ᵥ (centeredMatrix Z P N ω *ᵥ x.ofLp)) =
      fun ω ↦ ∑ p ∈ gridBox N, c p * centeredProcess Z θ p ω :=
    funext fun ω ↦ quadForm_centeredMatrix_eq_sum_gridBox hZ hmean N x.ofLp ω
  rw [hfun, variance_sum_mul_centeredProcess_eq hZ hstat θ (gridBox N) c]
  have habs_le :
      (∑ p ∈ gridBox N, ∑ q ∈ gridBox N, c p * c q * covKernel Z P (p.1 - q.1) (p.2 - q.2)) ≤
        4 * ∑ i ∈ S, ∑ k ∈ S, |y i| * |y k| *
          (∑ j ∈ S, ∑ l ∈ S, |y j| * |y l| * |covKernel Z P (i - k) (j - l)|) := by
    refine (Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ le_abs_self _).trans_eq ?_
    simp only [gridBox, Finset.sum_product, c, abs_mul, Nat.abs_ofNat]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  refine habs_le.trans ?_
  have hfact :
      (∑ i ∈ S, ∑ k ∈ S, |y i| * |y k| *
          (∑ j ∈ S, ∑ l ∈ S, |y j| * |y l| * |covKernel Z P (i - k) (j - l)|)) =
        ∑ u ∈ U, ∑ v ∈ U,
          (∑ i ∈ S, |y i| * |y (i - u)|) * (∑ j ∈ S, |y j| * |y (j - v)|) *
            |covKernel Z P u v| := by
    have h1 := sum_Icc_abs_extVec_sub_eq N x.ofLp
      (fun u ↦ ∑ j ∈ S, ∑ l ∈ S, |y j| * |y l| * |covKernel Z P u (j - l)|)
    change (∑ i ∈ S, ∑ k ∈ S, |y i| * |y k| *
        (∑ j ∈ S, ∑ l ∈ S, |y j| * |y l| * |covKernel Z P (i - k) (j - l)|)) = _ at h1
    rw [h1]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    have h2 := sum_Icc_abs_extVec_sub_eq N x.ofLp (fun v ↦ |covKernel Z P u v|)
    change (∑ j ∈ S, ∑ l ∈ S, |y j| * |y l| * |covKernel Z P u (j - l)|) =
      ∑ v ∈ U, (∑ j ∈ S, |y j| * |y (j - v)|) * |covKernel Z P u v| at h2
    rw [h2, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfact]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    (∑ u ∈ U, ∑ v ∈ U,
        (∑ i ∈ S, |y i| * |y (i - u)|) * (∑ j ∈ S, |y j| * |y (j - v)|) *
          |covKernel Z P u v|) ≤ ∑ u ∈ U, ∑ v ∈ U, 1 * 1 * |covKernel Z P u v| :=
      Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
        mul_le_mul_of_nonneg_right
          (mul_le_mul (sum_abs_mul_shift_extVec_le N x hx u)
            (sum_abs_mul_shift_extVec_le N x hx v)
            (Finset.sum_nonneg fun _ _ ↦ by positivity) zero_le_one) (abs_nonneg _)
    _ = ∑ p ∈ U ×ˢ U, |covKernel Z P p.1 p.2| := by simp [Finset.sum_product]
    _ ≤ ∑' p : ℤ × ℤ, |covKernel Z P p.1 p.2| :=
      hsum.sum_le_tsum (U ×ˢ U) fun _ _ ↦ abs_nonneg _

private lemma map_quadForm_eq_map_stdGaussian {θ : ℝ} (hZ : IsGaussianProcess Z P)
    (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ) (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    P.map (fun ω ↦ x.ofLp ⬝ᵥ (centeredMatrix Z P N ω *ᵥ x.ofLp)) =
      (gaussianReal 0 1).map
        (fun z : ℝ ↦ Real.sqrt (Var[fun ω ↦ x.ofLp ⬝ᵥ (centeredMatrix Z P N ω *ᵥ x.ofLp); P]) *
          z) := by
  let Q : Ω → ℝ := fun ω ↦ x.ofLp ⬝ᵥ (centeredMatrix Z P N ω *ᵥ x.ofLp)
  have hV : 0 ≤ Var[Q; P] := variance_nonneg Q P
  rw [(hasLaw_quadForm_centeredMatrix hZ hmean N x).map_eq, gaussianReal_map_const_mul,
    mul_zero, mul_one]
  congr 1; apply NNReal.coe_injective; simp only [NNReal.coe_mk]
  rw [Real.coe_toNNReal _ hV, Real.sq_sqrt hV]

/-- Exponential integrability of `δ * (x' W_N x)²` when `2 * δ * Var(x' W_N x) < 1`. -/
theorem integrable_exp_sq_quadForm {θ : ℝ} (hZ : IsGaussianProcess Z P)
    (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ) (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) {δ : ℝ}
    (hδ : 2 * δ * Var[fun ω ↦ x.ofLp ⬝ᵥ (centeredMatrix Z P N ω *ᵥ x.ofLp); P] < 1) :
    Integrable (fun ω ↦ Real.exp (δ * (x.ofLp ⬝ᵥ (centeredMatrix Z P N ω *ᵥ x.ofLp)) ^ 2)) P := by
  let Q : Ω → ℝ := fun ω ↦ x.ofLp ⬝ᵥ (centeredMatrix Z P N ω *ᵥ x.ofLp)
  let V : ℝ := Var[Q; P]
  have hV : 0 ≤ V := variance_nonneg Q P
  have hmem : δ ∈ integrableExpSet (fun z : ℝ ↦ V * z ^ 2) (gaussianReal 0 1) :=
    (TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff V δ).mpr hδ
  have hint_std : Integrable (fun z : ℝ ↦ Real.exp (δ * (Real.sqrt V * z) ^ 2))
      (gaussianReal 0 1) :=
    hmem.congr (Eventually.of_forall fun z ↦ by simp only; rw [mul_pow, Real.sq_sqrt hV])
  have hcont₁ : Continuous (fun y : ℝ ↦ Real.exp (δ * y ^ 2)) := by fun_prop
  have hmeas₂ : AEMeasurable (fun z : ℝ ↦ Real.sqrt V * z) (gaussianReal 0 1) := by fun_prop
  have hint_map : Integrable (fun y : ℝ ↦ Real.exp (δ * y ^ 2)) (P.map Q) := by
    rw [map_quadForm_eq_map_stdGaussian hZ hmean N x]
    exact (integrable_map_measure hcont₁.aestronglyMeasurable hmeas₂).mpr hint_std
  exact (integrable_map_measure hcont₁.aestronglyMeasurable
    (aemeasurable_quadForm_centeredMatrix hZ N x.ofLp)).mp hint_map

/-- Exact moment-generating function of the squared Gaussian quadratic form `(x' W_N x)²` for
`2 * δ * Var(x' W_N x) < 1`. -/
theorem integral_exp_sq_quadForm_eq {θ : ℝ} (hZ : IsGaussianProcess Z P)
    (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ) (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) {δ : ℝ}
    (hδ : 2 * δ * Var[fun ω ↦ x.ofLp ⬝ᵥ (centeredMatrix Z P N ω *ᵥ x.ofLp); P] < 1) :
    (∫ ω, Real.exp (δ * (x.ofLp ⬝ᵥ (centeredMatrix Z P N ω *ᵥ x.ofLp)) ^ 2) ∂P) =
      (1 - 2 * δ * Var[fun ω ↦ x.ofLp ⬝ᵥ (centeredMatrix Z P N ω *ᵥ x.ofLp); P]) ^
        (-1 / 2 : ℝ) := by
  let Q : Ω → ℝ := fun ω ↦ x.ofLp ⬝ᵥ (centeredMatrix Z P N ω *ᵥ x.ofLp)
  let V : ℝ := Var[Q; P]
  have hV : 0 ≤ V := variance_nonneg Q P
  have hcont₁ : Continuous (fun y : ℝ ↦ Real.exp (δ * y ^ 2)) := by fun_prop
  have hmeas₂ : AEMeasurable (fun z : ℝ ↦ Real.sqrt V * z) (gaussianReal 0 1) := by fun_prop
  have hmap₁ := integral_map (aemeasurable_quadForm_centeredMatrix hZ N x.ofLp)
    hcont₁.aestronglyMeasurable
  simp only at hmap₁
  rw [← hmap₁, map_quadForm_eq_map_stdGaussian hZ hmean N x,
    integral_map hmeas₂ hcont₁.aestronglyMeasurable]
  have heq : (∫ z : ℝ, Real.exp (δ * (Real.sqrt V * z) ^ 2) ∂gaussianReal 0 1) =
      mgf (fun z : ℝ ↦ V * z ^ 2) (gaussianReal 0 1) δ := by
    rw [mgf]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by
      dsimp only; rw [mul_pow, Real.sq_sqrt hV])
  rw [heq, TauCeti.Probability.mgf_mul_sq_gaussianReal hδ]

/-- Whenever `2 * δ * Var(x' W_N x) ≤ 1 / 2`, the exponential quadratic moment
`E[exp(δ (x' W_N x)²)]` is bounded above by `√2`. -/
theorem integral_exp_sq_quadForm_le_sqrt_two {θ : ℝ} (hZ : IsGaussianProcess Z P)
    (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ) (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) {δ : ℝ}
    (hδ : 2 * δ * Var[fun ω ↦ x.ofLp ⬝ᵥ (centeredMatrix Z P N ω *ᵥ x.ofLp); P] ≤ 1 / 2) :
    (∫ ω, Real.exp (δ * (x.ofLp ⬝ᵥ (centeredMatrix Z P N ω *ᵥ x.ofLp)) ^ 2) ∂P) ≤
      Real.sqrt 2 := by
  let V : ℝ := Var[fun ω ↦ x.ofLp ⬝ᵥ (centeredMatrix Z P N ω *ᵥ x.ofLp); P]
  rw [integral_exp_sq_quadForm_eq hZ hmean N x (by linarith)]
  change (1 - 2 * δ * V) ^ (-1 / 2 : ℝ) ≤ Real.sqrt 2
  have ha : 1 / 2 ≤ 1 - 2 * δ * V := by linarith
  have ha_pos : 0 < 1 - 2 * δ * V := by linarith
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg ha_pos.le, ← Real.sqrt_eq_rpow]
  have hsqrt : (Real.sqrt 2)⁻¹ ≤ Real.sqrt (1 - 2 * δ * V) := by
    rw [show (Real.sqrt 2)⁻¹ = Real.sqrt (1 / 2) by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div]]
    exact Real.sqrt_le_sqrt ha
  simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr (Real.sqrt_pos.mpr two_pos)) hsqrt

private lemma inner_toEuclideanCLM_self_eq_dotProduct {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    RCLike.re (Inner.inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) M x) x) =
      x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) := by
  simp [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, PiLp.inner_apply, dotProduct]

private lemma opNorm_hermitian_le_two_mul_of_isCover {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsHermitian) {net : Finset (EuclideanSpace ℝ (Fin N))}
    (hnet_sub : (net : Set (EuclideanSpace ℝ (Fin N))) ⊆ Metric.sphere 0 1)
    (hnet_cov : Metric.IsCover (1 / 4 : ℝ≥0) (Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) net)
    {u : ℝ} (hu : 0 ≤ u) (hquad : ∀ x ∈ net, |x.ofLp ⬝ᵥ (M *ᵥ x.ofLp)| ≤ u) :
    ‖M‖ ≤ 2 * u := by
  let T : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) M
  have hTsym : T.IsSymmetric := by
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    exact Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  have hbound := T.norm_le_of_isSymmetric_of_abs_re_inner_map_self_le_of_isCover
    hTsym (by norm_num : (1 / 4 : ℝ≥0) < 1 / 2) hu
    (hnet_sub.trans Metric.sphere_subset_closedBall)
    (fun x hx ↦ by rw [inner_toEuclideanCLM_self_eq_dotProduct]; exact hquad x hx) hnet_cov
  have hcoef : (1 - 2 * ((1 / 4 : ℝ≥0) : ℝ))⁻¹ = 2 := by norm_num
  rwa [hcoef, Matrix.l2_opNorm_toEuclideanCLM] at hbound

/-- Quantitative quarter-net tail bound for the scaled operator norm `N^{-1/2} ‖W_N‖`: whenever
`0 ≤ δ`, `2 * δ * (4 * ∑' p, |R(p)|) ≤ 1 / 2`, `1 ≤ N`, and `0 ≤ t`,
`P.real {ω | t < (√N)⁻¹ * ‖W_N(ω)‖} ≤ √2 * (9 * exp(-δ * (t / 2)²)) ^ N`. -/
theorem measureReal_inv_sqrt_mul_opNorm_centeredMatrix_gt_le {θ : ℝ}
    (hZ : IsGaussianProcess Z P) (hstat : IsStationaryProcess Z P)
    (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ)
    (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|))
    {δ : ℝ} (hδ₀ : 0 ≤ δ)
    (hδ : 2 * δ * (4 * ∑' p : ℤ × ℤ, |covKernel Z P p.1 p.2|) ≤ 1 / 2)
    {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < (Real.sqrt (N : ℝ))⁻¹ * ‖centeredMatrix Z P N ω‖} ≤
      Real.sqrt 2 * (9 * Real.exp (-δ * (t / 2) ^ 2)) ^ N := by
  classical
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hN)
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  obtain ⟨net, hnet_sub, hnet_cov, hnet_card⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin N))
      (η := (1 / 4 : ℝ≥0)) (by norm_num)
  have hcard : (net.card : ℝ) ≤ 9 ^ N := by
    rw [finrank_euclideanSpace_fin] at hnet_card; norm_num at hnet_card; exact hnet_card
  let u : ℝ := (t / 2) * Real.sqrt (N : ℝ)
  have hu : 0 ≤ u := by positivity
  have hsub : {ω | t < (Real.sqrt (N : ℝ))⁻¹ * ‖centeredMatrix Z P N ω‖} ⊆
      ⋃ x ∈ net, {ω | u ≤ |x.ofLp ⬝ᵥ (centeredMatrix Z P N ω *ᵥ x.ofLp)|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    have hgt : 2 * u < ‖centeredMatrix Z P N ω‖ := by
      have hmul := mul_lt_mul_of_pos_left hω hsqrtN_pos
      rw [← mul_assoc, mul_inv_cancel₀ hsqrtN_pos.ne', one_mul] at hmul
      linarith [show 2 * u = Real.sqrt (N : ℝ) * t by dsimp [u]; ring]
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    exact not_lt_of_ge (opNorm_hermitian_le_two_mul_of_isCover
      (isHermitian_centeredMatrix Z P N ω) hnet_sub hnet_cov hu fun x hx ↦ (hnot x hx).le) hgt
  have hsingle : ∀ x ∈ net,
      P.real {ω | u ≤ |x.ofLp ⬝ᵥ (centeredMatrix Z P N ω *ᵥ x.ofLp)|} ≤
        Real.sqrt 2 * (Real.exp (-δ * (t / 2) ^ 2)) ^ N := by
    intro x hx
    have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp (hnet_sub hx)
    have hvar := variance_quadForm_centeredMatrix_le hZ hstat hmean hsum N x hx_norm
    have hδ_var :
        2 * δ * Var[fun ω ↦ x.ofLp ⬝ᵥ (centeredMatrix Z P N ω *ᵥ x.ofLp); P] ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hvar (by positivity)).trans hδ
    let Q : Ω → ℝ := fun ω ↦ x.ofLp ⬝ᵥ (centeredMatrix Z P N ω *ᵥ x.ofLp)
    have hint : Integrable (fun ω ↦ Real.exp (δ * (Q ω) ^ 2)) P :=
      integrable_exp_sq_quadForm hZ hmean N x (by linarith)
    have hmgf : (∫ ω, Real.exp (δ * (Q ω) ^ 2) ∂P) ≤ Real.sqrt 2 :=
      integral_exp_sq_quadForm_le_sqrt_two hZ hmean N x hδ_var
    have hsub_exp : {ω | u ≤ |Q ω|} ⊆ {ω | Real.exp (δ * u ^ 2) ≤ Real.exp (δ * (Q ω) ^ 2)} :=
      fun ω hω ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (sq_abs (Q ω) ▸ pow_le_pow_left₀ hu hω 2) hδ₀)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hint (Real.exp (δ * u ^ 2))
    have hprob_exp : P.real {ω | Real.exp (δ * u ^ 2) ≤ Real.exp (δ * (Q ω) ^ 2)} ≤
        Real.sqrt 2 * Real.exp (-(δ * u ^ 2)) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
      exact hmarkov.trans hmgf
    have hexp_pow : Real.exp (-(δ * u ^ 2)) = (Real.exp (-δ * (t / 2) ^ 2)) ^ N := by
      rw [← Real.exp_nat_mul]; congr 1; dsimp [u]; rw [mul_pow, Real.sq_sqrt hN_pos.le]; ring
    exact (measureReal_mono hsub_exp (measure_ne_top P _)).trans (hexp_pow ▸ hprob_exp)
  calc
    P.real {ω | t < (Real.sqrt (N : ℝ))⁻¹ * ‖centeredMatrix Z P N ω‖} ≤
        P.real (⋃ x ∈ net, {ω | u ≤ |x.ofLp ⬝ᵥ (centeredMatrix Z P N ω *ᵥ x.ofLp)|}) :=
      measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ x ∈ net, P.real {ω | u ≤ |x.ofLp ⬝ᵥ (centeredMatrix Z P N ω *ᵥ x.ofLp)|} :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _x ∈ net, Real.sqrt 2 * (Real.exp (-δ * (t / 2) ^ 2)) ^ N :=
      Finset.sum_le_sum fun x hx ↦ hsingle x hx
    _ = (net.card : ℝ) * (Real.sqrt 2 * (Real.exp (-δ * (t / 2) ^ 2)) ^ N) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 9 ^ N * (Real.sqrt 2 * (Real.exp (-δ * (t / 2) ^ 2)) ^ N) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = Real.sqrt 2 * (9 * Real.exp (-δ * (t / 2) ^ 2)) ^ N := by rw [mul_pow]; ring

/-- Uniform stochastic tightness of `{N^{-1/2} ‖W_N‖ : 1 ≤ N}` under `P` for any stationary
Gaussian field `Z` on `ℤ × ℤ` with constant mean `θ` and absolutely summable covariance kernel. -/
theorem isTightFamily_principal_inv_sqrt_mul_opNorm_centeredMatrix {θ : ℝ}
    (hZ : IsGaussianProcess Z P) (hstat : IsStationaryProcess Z P)
    (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ)
    (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|)) :
    IsTightFamily P (𝓟 {N : ℕ | 1 ≤ N})
      (fun (N : ℕ) ω ↦ (Real.sqrt (N : ℝ))⁻¹ * ‖centeredMatrix Z P N ω‖) := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  intro ε hε
  let C : ℝ := ∑' p : ℤ × ℤ, |covKernel Z P p.1 p.2|
  have hC_nonneg : 0 ≤ C := tsum_nonneg fun _ ↦ abs_nonneg _
  let δ : ℝ := (16 * (C + 1))⁻¹
  have hδ_pos : 0 < δ := by positivity
  have hδ_bound : 2 * δ * (4 * C) ≤ 1 / 2 := by
    have hden : (0 : ℝ) < 16 * (C + 1) := by positivity
    rw [show 2 * δ * (4 * C) = (8 * C) / (16 * (C + 1)) by dsimp [δ]; ring, div_le_iff₀ hden]
    linarith
  let η : ℝ := min (1 / 2) (ε / 2)
  have hη_pos : 0 < η := lt_min (by norm_num) (half_pos hε)
  have hη_half : η ≤ 1 / 2 := min_le_left _ _
  have hη_eps : η ≤ ε / 2 := min_le_right _ _
  have hlog_nonneg : 0 ≤ Real.log (9 / η) :=
    Real.log_nonneg (by rw [le_div_iff₀ hη_pos]; linarith)
  let M : ℝ := 2 * Real.sqrt (Real.log (9 / η) / δ)
  have hM_nonneg : 0 ≤ M := by positivity
  refine ⟨M, hM_nonneg, Filter.eventually_principal.mpr fun N hN ↦ ?_⟩
  have hN_ne : N ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le zero_lt_one hN)
  have hset : {ω | M < ‖(Real.sqrt (N : ℝ))⁻¹ * ‖centeredMatrix Z P N ω‖‖} =
      {ω | M < (Real.sqrt (N : ℝ))⁻¹ * ‖centeredMatrix Z P N ω‖} := by
    ext ω; simp only [Set.mem_ofPred_eq]; rw [Real.norm_of_nonneg (by positivity)]
  rw [hset, ← MeasureTheory.ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  have htail := measureReal_inv_sqrt_mul_opNorm_centeredMatrix_gt_le
    hZ hstat hmean hsum hδ_pos.le hδ_bound hN hM_nonneg
  have hM_sq : -δ * (M / 2) ^ 2 = -Real.log (9 / η) := by
    dsimp [M]
    rw [show 2 * Real.sqrt (Real.log (9 / η) / δ) / 2 = Real.sqrt (Real.log (9 / η) / δ) by ring,
      Real.sq_sqrt (div_nonneg hlog_nonneg hδ_pos.le)]
    field_simp [hδ_pos.ne']
  have hbase : 9 * Real.exp (-δ * (M / 2) ^ 2) = η := by
    rw [hM_sq, Real.exp_neg, Real.exp_log (div_pos (by positivity) hη_pos)]
    field_simp [hη_pos.ne']
  have hpow : η ^ N ≤ η := pow_le_of_le_one hη_pos.le (by linarith) hN_ne
  have hsqrt2_le : Real.sqrt 2 ≤ 2 :=
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2) ▸ Real.sqrt_le_sqrt (by norm_num)
  calc
    P.real {ω | M < (Real.sqrt (N : ℝ))⁻¹ * ‖centeredMatrix Z P N ω‖} ≤
        Real.sqrt 2 * (9 * Real.exp (-δ * (M / 2) ^ 2)) ^ N := htail
    _ = Real.sqrt 2 * η ^ N := by rw [hbase]
    _ ≤ 2 * η := mul_le_mul hsqrt2_le hpow (by positivity) zero_le_two
    _ ≤ ε := by linarith

/-- Asymptotic stochastic tightness of `N^{-1/2} ‖W_N‖` along `atTop` (`‖W_N‖ = O_P(√N)`). -/
theorem isTightFamily_inv_sqrt_mul_opNorm_centeredMatrix {θ : ℝ}
    (hZ : IsGaussianProcess Z P) (hstat : IsStationaryProcess Z P)
    (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ)
    (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|)) :
    IsTightFamily P atTop
      (fun (N : ℕ) ω ↦ (Real.sqrt (N : ℝ))⁻¹ * ‖centeredMatrix Z P N ω‖) :=
  (isTightFamily_principal_inv_sqrt_mul_opNorm_centeredMatrix hZ hstat hmean hsum).mono_filter
    (Filter.le_principal_iff.mpr (eventually_ge_atTop 1))

end OperatorNormTightness

/-! ### 2. Deterministic rank-one perturbation, eigenvector overlap, and Neumann expansion -/

section RankOnePerturbationAndNeumann

/-- Scalar multiples of `allOnesMatrix N` by real scalars are Hermitian. -/
theorem isHermitian_smul_allOnesMatrix (N : ℕ) (c : ℝ) :
    (c • allOnesMatrix N).IsHermitian :=
  (isHermitian_allOnesMatrix N).smul (.all c)

private lemma norm_toLp_onesVec_sq (N : ℕ) :
    ‖(WithLp.toLp 2 (onesVec N) : EuclideanSpace ℝ (Fin N))‖ ^ 2 = (N : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simp

private lemma norm_toLp_onesVec (N : ℕ) :
    ‖(WithLp.toLp 2 (onesVec N) : EuclideanSpace ℝ (Fin N))‖ = Real.sqrt (N : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_toLp_onesVec_sq]

private lemma abs_dotProduct_mulVec_le_opNorm {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (x y : EuclideanSpace ℝ (Fin N)) :
    |x.ofLp ⬝ᵥ (M *ᵥ y.ofLp)| ≤ ‖M‖ * ‖x‖ * ‖y‖ := by
  let T : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) M
  have hinner : x.ofLp ⬝ᵥ (M *ᵥ y.ofLp) = ⟪x, T y⟫ := by
    simp [T, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, PiLp.inner_apply, dotProduct,
      mul_comm]
  rw [hinner]
  calc
    |⟪x, T y⟫| ≤ ‖x‖ * ‖T y‖ := abs_real_inner_le_norm x (T y)
    _ ≤ ‖x‖ * (‖T‖ * ‖y‖) := mul_le_mul_of_nonneg_left (T.le_opNorm y) (norm_nonneg x)
    _ = ‖M‖ * ‖x‖ * ‖y‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]; ring

private lemma abs_onesVec_dotProduct_mulVec_le {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    |onesVec N ⬝ᵥ (M *ᵥ onesVec N)| ≤ (N : ℝ) * ‖M‖ := by
  let u : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (onesVec N)
  have hu : ‖u‖ * ‖u‖ = (N : ℝ) := by rw [← sq, norm_toLp_onesVec_sq]
  exact (abs_dotProduct_mulVec_le_opNorm M u u).trans_eq (by rw [mul_assoc, hu, mul_comm])

private lemma posSemidef_smul_allOnesMatrix (N : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    (c • allOnesMatrix N).PosSemidef := by
  rw [allOnesMatrix_eq_vecMulVec_onesVec]
  exact (posSemidef_vecMulVec_self_star (onesVec N)).smul hc

private lemma opNorm_allOnesMatrix {N : ℕ} (hN : 0 < N) :
    ‖allOnesMatrix N‖ = (N : ℝ) := by
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  let T : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (allOnesMatrix N)
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply le_antisymm
  · refine T.opNorm_le_bound hN_pos.le fun x ↦ ?_
    let u : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (onesVec N)
    have hTx : T x = (onesVec N ⬝ᵥ x.ofLp) • u :=
      WithLp.ofLp_injective 2 (by simpa [T, u] using allOnesMatrix_mulVec N x.ofLp)
    have hdot : |onesVec N ⬝ᵥ x.ofLp| ≤ Real.sqrt (N : ℝ) * ‖x‖ := by
      rw [show onesVec N ⬝ᵥ x.ofLp = ⟪u, x⟫ by
        simp [u, PiLp.inner_apply, dotProduct, mul_comm], ← norm_toLp_onesVec N]
      exact abs_real_inner_le_norm u x
    rw [hTx, norm_smul, Real.norm_eq_abs, norm_toLp_onesVec]
    calc
      |onesVec N ⬝ᵥ x.ofLp| * Real.sqrt (N : ℝ) ≤
          (Real.sqrt (N : ℝ) * ‖x‖) * Real.sqrt (N : ℝ) :=
        mul_le_mul_of_nonneg_right hdot hsqrt_pos.le
      _ = (N : ℝ) * ‖x‖ := by
        rw [show (Real.sqrt (N : ℝ) * ‖x‖) * Real.sqrt (N : ℝ) =
          (Real.sqrt (N : ℝ)) ^ 2 * ‖x‖ by ring, Real.sq_sqrt hN_pos.le]
  · let e : EuclideanSpace ℝ (Fin N) := (Real.sqrt (N : ℝ))⁻¹ • WithLp.toLp 2 (onesVec N)
    have he_norm : ‖e‖ = 1 := by
      simp only [e, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le),
        norm_toLp_onesVec, inv_mul_cancel₀ hsqrt_pos.ne']
    have hTe : T e = (N : ℝ) • e := by
      apply WithLp.ofLp_injective 2
      simp only [T, e, map_smul, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply,
        WithLp.ofLp_smul, allOnesMatrix_mulVec_onesVec]
      exact smul_comm _ _ _
    have hle := T.le_opNorm e
    rwa [hTe, norm_smul, Real.norm_of_nonneg hN_pos.le, he_norm, mul_one, mul_one] at hle

/-- For `0 < N` and `0 ≤ θ`, the largest eigenvalue (`0`-th zero-padded eigenvalue) of the
rank-one matrix `(2 * θ) • allOnesMatrix N` equals `2 * N * θ`. -/
theorem nthEigenvalue_zero_smul_allOnesMatrix {N : ℕ} (hN : 0 < N) {θ : ℝ} (hθ₀ : 0 ≤ θ) :
    ((isHermitian_allOnesMatrix N).smul (.all (2 * θ))).nthEigenvalue 0 = 2 * (N : ℝ) * θ := by
  have h2θ : 0 ≤ 2 * θ := by positivity
  have hpsd : ((2 * θ) • allOnesMatrix N).PosSemidef := posSemidef_smul_allOnesMatrix N h2θ
  have heq : ((isHermitian_allOnesMatrix N).smul (.all (2 * θ))).nthEigenvalue 0 =
      hpsd.isHermitian.nthEigenvalue 0 := rfl
  rw [heq, ← hpsd.l2_opNorm_eq_nthEigenvalue_zero, norm_smul, Real.norm_of_nonneg h2θ,
    opNorm_allOnesMatrix hN]; ring

/-- Weyl perturbation bound for the top eigenvalue of `(2 * θ) • allOnesMatrix N + W` around
`2 * N * θ`: for `0 < N`, `0 ≤ θ`, and Hermitian `W`, the deviation is at most `‖W‖`. -/
theorem abs_nthEigenvalue_zero_add_sub_le_opNorm {N : ℕ} (hN : 0 < N) {θ : ℝ} (hθ₀ : 0 ≤ θ)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W.IsHermitian) :
    |(((isHermitian_allOnesMatrix N).smul (.all (2 * θ))).add hW).nthEigenvalue 0 -
        2 * (N : ℝ) * θ| ≤ ‖W‖ := by
  let hM₀ := (isHermitian_allOnesMatrix N).smul (.all (2 * θ))
  have hcard : 0 < Fintype.card (Fin N) := by simp [hN]
  rw [← nthEigenvalue_zero_smul_allOnesMatrix hN hθ₀,
    (hM₀.add hW).nthEigenvalue_of_lt hcard, hM₀.nthEigenvalue_of_lt hcard]
  simpa only [add_sub_cancel_left] using (hM₀.add hW).abs_eigenvalues₀_sub_le_norm hM₀ ⟨0, hcard⟩

/-- Samplewise Weyl perturbation bound for `largestEigenvalue`: when `Z` is a Gaussian process with
constant mean `θ ≥ 0` and `0 < N`, `|λ_1(A_N(ω)) - 2 N θ| ≤ ‖W_N(ω)‖`. -/
theorem abs_largestEigenvalue_sub_two_mul_le_opNorm {Ω : Type*} [MeasurableSpace Ω]
    {Z : ℤ × ℤ → Ω → ℝ} {P : Measure Ω} {θ : ℝ} (hZ : IsGaussianProcess Z P)
    (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ) {N : ℕ} (hN : 0 < N) (hθ₀ : 0 ≤ θ) (ω : Ω) :
    |largestEigenvalue Z N ω - 2 * (N : ℝ) * θ| ≤ ‖centeredMatrix Z P N ω‖ := by
  rw [largestEigenvalue_def]
  have hdecomp := symmGaussianMatrix_eq_smul_allOnesMatrix_add_centeredMatrix hZ hmean N ω
  rw [(isHermitian_symmGaussianMatrix Z N ω).nthEigenvalue_eq_of_charpoly_eq
    (((isHermitian_allOnesMatrix N).smul (.all (2 * θ))).add (isHermitian_centeredMatrix Z P N ω))
    (congrArg Matrix.charpoly hdecomp) 0]
  exact abs_nthEigenvalue_zero_add_sub_le_opNorm hN hθ₀ (isHermitian_centeredMatrix Z P N ω)

/-- Every real Hermitian `N × N` matrix (`0 < N`) admits a Euclidean unit eigenvector associated
with its largest eigenvalue `hM.nthEigenvalue 0`. -/
theorem exists_unit_top_eigenvector {N : ℕ} (hN : 0 < N) {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.IsHermitian) :
    ∃ v : EuclideanSpace ℝ (Fin N), ‖v‖ = 1 ∧ M *ᵥ v.ofLp = (hM.nthEigenvalue 0) • v.ofLp := by
  have hcard : 0 < Fintype.card (Fin N) := by simp [hN]
  let k₀ : Fin (Fintype.card (Fin N)) := ⟨0, hcard⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  refine ⟨hM.eigenvectorBasis (e k₀), hM.eigenvectorBasis.norm_eq_one (e k₀), ?_⟩
  have hmul := hM.mulVec_eigenvectorBasis (e k₀)
  rwa [hM.eigenvalues_apply_equivOfCardEq k₀, ← hM.nthEigenvalue_of_lt hcard] at hmul

/-- Quantitative overlap bound between any unit top eigenvector `v` of
`(2 * θ) • allOnesMatrix N + W` and `onesVec N`: for `0 < N`, `0 < θ`, and Hermitian `W`,
`|(N : ℝ)⁻¹ * (onesVec N ⬝ᵥ v.ofLp)² - 1| ≤ ‖W‖ / (N * θ)`. -/
theorem abs_inv_mul_sq_onesVec_dotProduct_sub_one_le {N : ℕ} (hN : 0 < N) {θ : ℝ} (hθ : 0 < θ)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W.IsHermitian) {v : EuclideanSpace ℝ (Fin N)}
    (hv_norm : ‖v‖ = 1)
    (hv_eig : ((2 * θ) • allOnesMatrix N + W) *ᵥ v.ofLp =
      ((((isHermitian_allOnesMatrix N).smul (.all (2 * θ))).add hW).nthEigenvalue 0) • v.ofLp) :
    |(N : ℝ)⁻¹ * (onesVec N ⬝ᵥ v.ofLp) ^ 2 - 1| ≤ ‖W‖ / ((N : ℝ) * θ) := by
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNθ_pos : 0 < (N : ℝ) * θ := mul_pos hN_pos hθ
  let lam := (((isHermitian_allOnesMatrix N).smul (.all (2 * θ))).add hW).nthEigenvalue 0
  have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
    have hsq : ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simp [dotProduct, sq]
    rw [← hsq, hv_norm, one_pow]
  have hrayleigh : lam = 2 * θ * (onesVec N ⬝ᵥ v.ofLp) ^ 2 + v.ofLp ⬝ᵥ (W *ᵥ v.ofLp) := by
    have hdot := congrArg (fun w : Fin N → ℝ ↦ v.ofLp ⬝ᵥ w) hv_eig
    simp only [add_mulVec, smul_mulVec, allOnesMatrix_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul] at hdot
    rw [hv_dot, mul_one, dotProduct_comm v.ofLp (onesVec N)] at hdot; linarith
  have hlam_bound : |lam - 2 * (N : ℝ) * θ| ≤ ‖W‖ :=
    abs_nthEigenvalue_zero_add_sub_le_opNorm hN hθ.le hW
  have hquad_bound : |v.ofLp ⬝ᵥ (W *ᵥ v.ofLp)| ≤ ‖W‖ := by
    simpa only [hv_norm, mul_one] using abs_dotProduct_mulVec_le_opNorm W v v
  have hdiff : (2 * (N : ℝ) * θ) * ((N : ℝ)⁻¹ * (onesVec N ⬝ᵥ v.ofLp) ^ 2 - 1) =
      (lam - 2 * (N : ℝ) * θ) - v.ofLp ⬝ᵥ (W *ᵥ v.ofLp) := by
    rw [show (2 * (N : ℝ) * θ) * ((N : ℝ)⁻¹ * (onesVec N ⬝ᵥ v.ofLp) ^ 2 - 1) =
      2 * θ * (onesVec N ⬝ᵥ v.ofLp) ^ 2 - 2 * (N : ℝ) * θ by field_simp [hN_pos.ne'], hrayleigh]
    ring
  have habs_two :
      (2 * (N : ℝ) * θ) * |(N : ℝ)⁻¹ * (onesVec N ⬝ᵥ v.ofLp) ^ 2 - 1| ≤ 2 * ‖W‖ := by
    rw [← abs_of_pos (by positivity : 0 < 2 * (N : ℝ) * θ), ← abs_mul, hdiff]
    exact (abs_sub _ _).trans ((add_le_add hlam_bound hquad_bound).trans_eq (by ring))
  rw [le_div_iff₀ hNθ_pos]; linarith

/-- When `‖W‖ < N * θ` (`0 < N`, `0 < θ`), the largest eigenvalue of `(2 * θ) • allOnesMatrix N + W`
strictly exceeds `N * θ`. -/
theorem lt_nthEigenvalue_zero_of_opNorm_lt {N : ℕ} (hN : 0 < N) {θ : ℝ} (hθ : 0 < θ)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W.IsHermitian) (hsmall : ‖W‖ < (N : ℝ) * θ) :
    (N : ℝ) * θ <
      (((isHermitian_allOnesMatrix N).smul (.all (2 * θ))).add hW).nthEigenvalue 0 := by
  linarith [(abs_le.mp (abs_nthEigenvalue_zero_add_sub_le_opNorm hN hθ.le hW)).1]

/-- When `‖W‖ < N * θ` (`0 < N`, `0 < θ`), `‖W‖` is strictly smaller than the largest eigenvalue
of `(2 * θ) • allOnesMatrix N + W`. -/
theorem opNorm_lt_nthEigenvalue_zero {N : ℕ} (hN : 0 < N) {θ : ℝ} (hθ : 0 < θ)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W.IsHermitian) (hsmall : ‖W‖ < (N : ℝ) * θ) :
    ‖W‖ < (((isHermitian_allOnesMatrix N).smul (.all (2 * θ))).add hW).nthEigenvalue 0 :=
  hsmall.trans (lt_nthEigenvalue_zero_of_opNorm_lt hN hθ hW hsmall)

/-- When `‖W‖ < N * θ` (`0 < N`, `0 < θ`), the rescaled perturbation `lam⁻¹ • W` has Euclidean
operator norm strictly below `1`. -/
theorem norm_inv_smul_lt_one_of_opNorm_lt {N : ℕ} (hN : 0 < N) {θ : ℝ} (hθ : 0 < θ)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W.IsHermitian) (hsmall : ‖W‖ < (N : ℝ) * θ) :
    ‖((((isHermitian_allOnesMatrix N).smul (.all (2 * θ))).add hW).nthEigenvalue 0)⁻¹ • W‖ < 1 := by
  have hlam_pos :
      0 < (((isHermitian_allOnesMatrix N).smul (.all (2 * θ))).add hW).nthEigenvalue 0 :=
    (mul_pos (Nat.cast_pos.mpr hN) hθ).trans (lt_nthEigenvalue_zero_of_opNorm_lt hN hθ hW hsmall)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam_pos.le), ← div_eq_inv_mul,
    div_lt_one hlam_pos]
  exact opNorm_lt_nthEigenvalue_zero hN hθ hW hsmall

/-- When `‖W‖ < N * θ` (`0 < N`, `0 < θ`), every unit top eigenvector `v` of
`(2 * θ) • allOnesMatrix N + W` has nonzero inner product `onesVec N ⬝ᵥ v.ofLp ≠ 0`. -/
theorem onesVec_dotProduct_ne_zero_of_opNorm_lt {N : ℕ} (hN : 0 < N) {θ : ℝ} (hθ : 0 < θ)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W.IsHermitian) (hsmall : ‖W‖ < (N : ℝ) * θ)
    {v : EuclideanSpace ℝ (Fin N)} (hv_norm : ‖v‖ = 1)
    (hv_eig : ((2 * θ) • allOnesMatrix N + W) *ᵥ v.ofLp =
      ((((isHermitian_allOnesMatrix N).smul (.all (2 * θ))).add hW).nthEigenvalue 0) • v.ofLp) :
    onesVec N ⬝ᵥ v.ofLp ≠ 0 := by
  intro hzero
  have hover := abs_inv_mul_sq_onesVec_dotProduct_sub_one_le hN hθ hW hv_norm hv_eig
  rw [hzero, zero_pow two_ne_zero, mul_zero, zero_sub, abs_neg, abs_one] at hover
  exact not_lt_of_ge hover ((div_lt_one (mul_pos (Nat.cast_pos.mpr hN) hθ)).mpr hsmall)

/-- When `‖W‖ < N * θ` (`0 < N`, `0 < θ`), `1 - lam⁻¹ • W` is invertible in the matrix ring. -/
theorem isUnit_one_sub_inv_smul_of_opNorm_lt {N : ℕ} (hN : 0 < N) {θ : ℝ} (hθ : 0 < θ)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W.IsHermitian) (hsmall : ‖W‖ < (N : ℝ) * θ) :
    IsUnit ((1 : Matrix (Fin N) (Fin N) ℝ) -
      ((((isHermitian_allOnesMatrix N).smul (.all (2 * θ))).add hW).nthEigenvalue 0)⁻¹ • W) :=
  (Units.oneSub _ (norm_inv_smul_lt_one_of_opNorm_lt hN hθ hW hsmall)).isUnit

/-- When `‖W‖ < N * θ` (`0 < N`, `0 < θ`), the shifted resolvent matrix `lam • 1 - W` is
invertible. -/
theorem isUnit_smul_one_sub_of_opNorm_lt {N : ℕ} (hN : 0 < N) {θ : ℝ} (hθ : 0 < θ)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W.IsHermitian) (hsmall : ‖W‖ < (N : ℝ) * θ) :
    IsUnit (((((isHermitian_allOnesMatrix N).smul (.all (2 * θ))).add hW).nthEigenvalue 0) •
      (1 : Matrix (Fin N) (Fin N) ℝ) - W) := by
  let lam := (((isHermitian_allOnesMatrix N).smul (.all (2 * θ))).add hW).nthEigenvalue 0
  have hlam_pos : 0 < lam :=
    (mul_pos (Nat.cast_pos.mpr hN) hθ).trans (lt_nthEigenvalue_zero_of_opNorm_lt hN hθ hW hsmall)
  rw [show lam • (1 : Matrix (Fin N) (Fin N) ℝ) - W =
    (algebraMap ℝ (Matrix (Fin N) (Fin N) ℝ) lam) * ((1 : Matrix (Fin N) (Fin N) ℝ) - lam⁻¹ • W) by
      rw [← Algebra.smul_def, smul_sub, smul_smul, mul_inv_cancel₀ hlam_pos.ne', one_smul]]
  exact ((isUnit_iff_ne_zero.mpr hlam_pos.ne').map (algebraMap ℝ _)).mul
    (isUnit_one_sub_inv_smul_of_opNorm_lt hN hθ hW hsmall)

/-- Rank-one secular resolvent identity: when `‖W‖ < N * θ` (`0 < N`, `0 < θ`), the top eigenvalue
`lam` of `(2 * θ) • allOnesMatrix N + W` satisfies
`1 = 2 * θ * (onesVec N ⬝ᵥ ((lam • 1 - W)⁻¹ *ᵥ onesVec N))`. -/
theorem one_eq_two_mul_onesVec_resolvent {N : ℕ} (hN : 0 < N) {θ : ℝ} (hθ : 0 < θ)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W.IsHermitian) (hsmall : ‖W‖ < (N : ℝ) * θ) :
    1 = 2 * θ * (onesVec N ⬝ᵥ ((((((isHermitian_allOnesMatrix N).smul (.all (2 * θ))).add
      hW).nthEigenvalue 0) • (1 : Matrix (Fin N) (Fin N) ℝ) - W)⁻¹ *ᵥ onesVec N)) := by
  let hM := ((isHermitian_allOnesMatrix N).smul (.all (2 * θ))).add hW
  let lam := hM.nthEigenvalue 0
  obtain ⟨v, hv_norm, hv_eig⟩ := exists_unit_top_eigenvector hN hM
  have hv_ne : onesVec N ⬝ᵥ v.ofLp ≠ 0 :=
    onesVec_dotProduct_ne_zero_of_opNorm_lt hN hθ hW hsmall hv_norm hv_eig
  let R : Matrix (Fin N) (Fin N) ℝ := lam • (1 : Matrix (Fin N) (Fin N) ℝ) - W
  have hR_unit : IsUnit R.det :=
    (Matrix.isUnit_iff_isUnit_det R).mp (isUnit_smul_one_sub_of_opNorm_lt hN hθ hW hsmall)
  have hR_vec : R *ᵥ v.ofLp = (2 * θ * (onesVec N ⬝ᵥ v.ofLp)) • onesVec N := by
    ext i; have hi := congrFun hv_eig i
    simp only [add_mulVec, smul_mulVec, allOnesMatrix_mulVec, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hi
    simp only [R, sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hv_sol : v.ofLp = (2 * θ * (onesVec N ⬝ᵥ v.ofLp)) • (R⁻¹ *ᵥ onesVec N) := by
    calc
      v.ofLp = (R⁻¹ * R) *ᵥ v.ofLp := by rw [Matrix.nonsing_inv_mul R hR_unit, one_mulVec]
      _ = (2 * θ * (onesVec N ⬝ᵥ v.ofLp)) • (R⁻¹ *ᵥ onesVec N) := by
        rw [← mulVec_mulVec, hR_vec, mulVec_smul]
  have hdot := congrArg (fun w : Fin N → ℝ ↦ onesVec N ⬝ᵥ w) hv_sol
  simp only [dotProduct_smul, smul_eq_mul] at hdot
  exact mul_left_cancel₀ hv_ne (by linarith)

/-- Rescaled secular fixed-point equation: when `‖W‖ < N * θ` (`0 < N`, `0 < θ`), the top
eigenvalue `lam` of `(2 * θ) • allOnesMatrix N + W` satisfies
`lam = 2 * θ * (onesVec N ⬝ᵥ ((1 - lam⁻¹ • W)⁻¹ *ᵥ onesVec N))`. -/
theorem nthEigenvalue_zero_eq_two_mul_onesVec_inv_one_sub {N : ℕ} (hN : 0 < N) {θ : ℝ}
    (hθ : 0 < θ) {W : Matrix (Fin N) (Fin N) ℝ} (hW : W.IsHermitian)
    (hsmall : ‖W‖ < (N : ℝ) * θ) :
    (((isHermitian_allOnesMatrix N).smul (.all (2 * θ))).add hW).nthEigenvalue 0 =
      2 * θ * (onesVec N ⬝ᵥ (((1 : Matrix (Fin N) (Fin N) ℝ) -
        ((((isHermitian_allOnesMatrix N).smul (.all (2 * θ))).add hW).nthEigenvalue 0)⁻¹ •
          W)⁻¹ *ᵥ onesVec N)) := by
  let lam := (((isHermitian_allOnesMatrix N).smul (.all (2 * θ))).add hW).nthEigenvalue 0
  have hlam_pos : 0 < lam :=
    (mul_pos (Nat.cast_pos.mpr hN) hθ).trans (lt_nthEigenvalue_zero_of_opNorm_lt hN hθ hW hsmall)
  let B : Matrix (Fin N) (Fin N) ℝ := (1 : Matrix (Fin N) (Fin N) ℝ) - lam⁻¹ • W
  let R : Matrix (Fin N) (Fin N) ℝ := lam • (1 : Matrix (Fin N) (Fin N) ℝ) - W
  have hB_det : IsUnit B.det :=
    (Matrix.isUnit_iff_isUnit_det B).mp (isUnit_one_sub_inv_smul_of_opNorm_lt hN hθ hW hsmall)
  have hRB : R = lam • B := by
    simp only [R, B, smul_sub, smul_smul, mul_inv_cancel₀ hlam_pos.ne', one_smul]
  have hR_inv : R⁻¹ = lam⁻¹ • B⁻¹ := Matrix.inv_eq_right_inv <| by
    rw [hRB, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hlam_pos.ne',
      Matrix.mul_nonsing_inv B hB_det, one_smul]
  have hone := one_eq_two_mul_onesVec_resolvent hN hθ hW hsmall
  change 1 = 2 * θ * (onesVec N ⬝ᵥ (R⁻¹ *ᵥ onesVec N)) at hone
  rw [hR_inv, smul_mulVec, dotProduct_smul, smul_eq_mul] at hone
  have hmul := congrArg (lam * ·) hone
  calc
    lam = lam * (2 * θ * (lam⁻¹ * (onesVec N ⬝ᵥ (B⁻¹ *ᵥ onesVec N)))) :=
      (mul_one lam).symm.trans hmul
    _ = (lam * lam⁻¹) * (2 * θ * (onesVec N ⬝ᵥ (B⁻¹ *ᵥ onesVec N))) := by ring
    _ = 2 * θ * (onesVec N ⬝ᵥ (B⁻¹ *ᵥ onesVec N)) := by rw [mul_inv_cancel₀ hlam_pos.ne', one_mul]

private lemma sum_matrix_mulVec {ι : Type*} {N : ℕ} (s : Finset ι)
    (f : ι → Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) :
    (∑ i ∈ s, f i) *ᵥ v = ∑ i ∈ s, (f i *ᵥ v) := by
  ext j; simp only [mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- Exact `n`-th order Neumann resolvent expansion for the top eigenvalue `lam` of
`(2 * θ) • allOnesMatrix N + W` when `‖W‖ < N * θ` (`0 < N`, `0 < θ`):
`lam = 2θ ∑_{i=0}^n lam⁻ⁱ (1_N' Wⁱ 1_N) + 2θ lam⁻⁽ⁿ⁺¹⁾ (1_N' Wⁿ⁺¹ (I - lam⁻¹ W)⁻¹ 1_N)`. -/
theorem nthEigenvalue_zero_neumann_expansion_nth_order {N : ℕ} (hN : 0 < N) {θ : ℝ} (hθ : 0 < θ)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W.IsHermitian) (hsmall : ‖W‖ < (N : ℝ) * θ) (n : ℕ) :
    (((isHermitian_allOnesMatrix N).smul (.all (2 * θ))).add hW).nthEigenvalue 0 =
      2 * θ * (∑ i ∈ Finset.range (n + 1),
        ((((isHermitian_allOnesMatrix N).smul (.all (2 * θ))).add hW).nthEigenvalue 0)⁻¹ ^ i *
          (onesVec N ⬝ᵥ ((W ^ i) *ᵥ onesVec N))) +
      2 * θ *
        ((((isHermitian_allOnesMatrix N).smul (.all (2 * θ))).add hW).nthEigenvalue 0)⁻¹ ^ (n + 1) *
        (onesVec N ⬝ᵥ ((W ^ (n + 1) * ((1 : Matrix (Fin N) (Fin N) ℝ) -
          ((((isHermitian_allOnesMatrix N).smul (.all (2 * θ))).add hW).nthEigenvalue 0)⁻¹ •
            W)⁻¹) *ᵥ onesVec N)) := by
  let lam := (((isHermitian_allOnesMatrix N).smul (.all (2 * θ))).add hW).nthEigenvalue 0
  let t : Matrix (Fin N) (Fin N) ℝ := lam⁻¹ • W
  have ht : ‖t‖ < 1 := norm_inv_smul_lt_one_of_opNorm_lt hN hθ hW hsmall
  have hinv := NormedRing.inverse_one_sub_nth_order' (n + 1) ht
  rw [← Matrix.nonsing_inv_eq_ringInverse] at hinv
  have hsec := nthEigenvalue_zero_eq_two_mul_onesVec_inv_one_sub hN hθ hW hsmall
  change lam = 2 * θ * (onesVec N ⬝ᵥ (((1 : Matrix (Fin N) (Fin N) ℝ) - t)⁻¹ *ᵥ onesVec N)) at hsec
  rw [hinv, add_mulVec, dotProduct_add, sum_matrix_mulVec, dotProduct_sum] at hsec
  have hsum_eq : (∑ i ∈ Finset.range (n + 1), onesVec N ⬝ᵥ ((t ^ i) *ᵥ onesVec N)) =
      ∑ i ∈ Finset.range (n + 1), lam⁻¹ ^ i * (onesVec N ⬝ᵥ ((W ^ i) *ᵥ onesVec N)) :=
    Finset.sum_congr rfl fun i _ ↦ by
      simp only [t, smul_pow, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hrem_eq :
      onesVec N ⬝ᵥ ((t ^ (n + 1) * ((1 : Matrix (Fin N) (Fin N) ℝ) - t)⁻¹) *ᵥ onesVec N) =
        lam⁻¹ ^ (n + 1) *
          (onesVec N ⬝ᵥ ((W ^ (n + 1) * ((1 : Matrix (Fin N) (Fin N) ℝ) - t)⁻¹) *ᵥ onesVec N)) := by
    simp only [t, smul_pow, Matrix.smul_mul, smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [hsum_eq, hrem_eq] at hsec; linarith

/-- Cubic (`n = 2`) Neumann resolvent expansion for the top eigenvalue `lam` of
`(2 * θ) • allOnesMatrix N + W` when `‖W‖ < N * θ` (`0 < N`, `0 < θ`). -/
theorem nthEigenvalue_zero_neumann_expansion_cubic {N : ℕ} (hN : 0 < N) {θ : ℝ} (hθ : 0 < θ)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W.IsHermitian) (hsmall : ‖W‖ < (N : ℝ) * θ) :
    (((isHermitian_allOnesMatrix N).smul (.all (2 * θ))).add hW).nthEigenvalue 0 =
      2 * (N : ℝ) * θ +
      2 * θ * ((((isHermitian_allOnesMatrix N).smul (.all (2 * θ))).add hW).nthEigenvalue 0)⁻¹ *
        (onesVec N ⬝ᵥ (W *ᵥ onesVec N)) +
      2 * θ * ((((isHermitian_allOnesMatrix N).smul (.all (2 * θ))).add hW).nthEigenvalue 0)⁻¹ ^ 2 *
        (onesVec N ⬝ᵥ ((W ^ 2) *ᵥ onesVec N)) +
      2 * θ * ((((isHermitian_allOnesMatrix N).smul (.all (2 * θ))).add hW).nthEigenvalue 0)⁻¹ ^ 3 *
        (onesVec N ⬝ᵥ ((W ^ 3 * ((1 : Matrix (Fin N) (Fin N) ℝ) -
          ((((isHermitian_allOnesMatrix N).smul (.all (2 * θ))).add hW).nthEigenvalue 0)⁻¹ •
            W)⁻¹) *ᵥ onesVec N)) := by
  have hexp := nthEigenvalue_zero_neumann_expansion_nth_order hN hθ hW hsmall 2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hexp
  simp only [pow_zero, one_mul, one_mulVec, onesVec_dotProduct_onesVec, pow_one] at hexp
  linarith

/-- Submultiplicative operator-norm bound for the `k`-th order Neumann remainder quadratic form
`1_N' W^k (I - lam⁻¹ W)⁻¹ 1_N` when `‖W‖ < N * θ` (`0 < N`, `0 < θ`). -/
theorem abs_onesVec_pow_mul_inv_one_sub_le {N : ℕ} (hN : 0 < N) {θ : ℝ} (hθ : 0 < θ)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W.IsHermitian) (hsmall : ‖W‖ < (N : ℝ) * θ) (k : ℕ) :
    |onesVec N ⬝ᵥ ((W ^ k * ((1 : Matrix (Fin N) (Fin N) ℝ) -
        ((((isHermitian_allOnesMatrix N).smul (.all (2 * θ))).add hW).nthEigenvalue 0)⁻¹ •
          W)⁻¹) *ᵥ onesVec N)| ≤
      (N : ℝ) * ‖W‖ ^ k * (1 -
        ((((isHermitian_allOnesMatrix N).smul (.all (2 * θ))).add hW).nthEigenvalue 0)⁻¹ *
          ‖W‖)⁻¹ := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  let lam := (((isHermitian_allOnesMatrix N).smul (.all (2 * θ))).add hW).nthEigenvalue 0
  have hlam_pos : 0 < lam :=
    (mul_pos (Nat.cast_pos.mpr hN) hθ).trans (lt_nthEigenvalue_zero_of_opNorm_lt hN hθ hW hsmall)
  let B : Matrix (Fin N) (Fin N) ℝ := ((1 : Matrix (Fin N) (Fin N) ℝ) - (lam⁻¹ • W))⁻¹
  have ht_norm : ‖lam⁻¹ • W‖ = lam⁻¹ * ‖W‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam_pos.le)]
  have ht : ‖lam⁻¹ • W‖ < 1 := norm_inv_smul_lt_one_of_opNorm_lt hN hθ hW hsmall
  have hinv_eq : B = 1 + (lam⁻¹ • W) * B := by
    have h1 := NormedRing.inverse_one_sub_nth_order' 1 ht
    rwa [← Matrix.nonsing_inv_eq_ringInverse, Finset.sum_range_one, pow_zero, pow_one] at h1
  have hres_norm : ‖B‖ ≤ (1 - lam⁻¹ * ‖W‖)⁻¹ := by
    have hstep : ‖B‖ ≤ 1 + (lam⁻¹ * ‖W‖) * ‖B‖ := by
      calc
        ‖B‖ = ‖(1 : Matrix (Fin N) (Fin N) ℝ) + (lam⁻¹ • W) * B‖ := congrArg norm hinv_eq
        _ ≤ ‖(1 : Matrix (Fin N) (Fin N) ℝ)‖ + ‖(lam⁻¹ • W) * B‖ := norm_add_le _ _
        _ ≤ 1 + ‖lam⁻¹ • W‖ * ‖B‖ := by rw [norm_one]; linarith [norm_mul_le (lam⁻¹ • W) B]
        _ = 1 + (lam⁻¹ * ‖W‖) * ‖B‖ := by rw [ht_norm]
    have hden : 0 < 1 - lam⁻¹ * ‖W‖ := by linarith [ht, ht_norm]
    rw [show (1 - lam⁻¹ * ‖W‖)⁻¹ = 1 / (1 - lam⁻¹ * ‖W‖) by ring, le_div_iff₀ hden]; linarith
  calc
    |onesVec N ⬝ᵥ ((W ^ k * B) *ᵥ onesVec N)| ≤ (N : ℝ) * ‖W ^ k * B‖ :=
      abs_onesVec_dotProduct_mulVec_le _
    _ ≤ (N : ℝ) * (‖W ^ k‖ * ‖B‖) :=
      mul_le_mul_of_nonneg_left (norm_mul_le (W ^ k) B) (Nat.cast_nonneg N)
    _ ≤ (N : ℝ) * (‖W‖ ^ k * (1 - lam⁻¹ * ‖W‖)⁻¹) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (norm_pow_le W k) hres_norm (norm_nonneg _) (by positivity))
        (Nat.cast_nonneg N)
    _ = (N : ℝ) * ‖W‖ ^ k * (1 - lam⁻¹ * ‖W‖)⁻¹ := by ring

end RankOnePerturbationAndNeumann

/-! ### 3. Joint non-vacuity witnesses for tightness and rank-one Neumann expansion -/

section BenchmarkWitness

/-- In the independent Gaussian benchmark `iidBenchmarkLaw θ η`, the scaled centered operator norms
`N^{-1/2} ‖W_N‖` form a tight family along `atTop`. -/
theorem isTightFamily_inv_sqrt_mul_opNorm_centeredMatrix_iidBenchmarkLaw (θ η : ℝ) :
    IsTightFamily (iidBenchmarkLaw θ η) atTop
      (fun (N : ℕ) ω ↦
        (Real.sqrt (N : ℝ))⁻¹ *
          ‖centeredMatrix (fun p (ω' : (ℤ × ℤ) → ℝ) ↦ ω' p) (iidBenchmarkLaw θ η) N ω‖) :=
  isTightFamily_inv_sqrt_mul_opNorm_centeredMatrix (isGaussianProcess_eval_iidBenchmarkLaw θ η)
    (isStationaryProcess_eval_iidBenchmarkLaw θ η) (integral_eval_iidBenchmarkLaw θ η)
    (summable_abs_covKernel_iidBenchmarkLaw θ η)

/-- Joint non-vacuity witness for the deterministic rank-one perturbation and cubic Neumann
expansion on dimension `N = 2` with a nonzero symmetric perturbation `W ≠ 0`. -/
theorem exists_nontrivial_rankOne_neumann_perturbation {θ : ℝ} (hθ : 0 < θ) :
    ∃ W : Matrix (Fin 2) (Fin 2) ℝ, W ≠ 0 ∧ ∃ hW : W.IsHermitian,
      ‖W‖ < (2 : ℝ) * θ ∧
      (2 : ℝ) * θ < (((isHermitian_allOnesMatrix 2).smul (.all (2 * θ))).add hW).nthEigenvalue 0 ∧
      IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℝ) -
        ((((isHermitian_allOnesMatrix 2).smul (.all (2 * θ))).add hW).nthEigenvalue 0)⁻¹ • W) := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := θ • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hW_ne : W ≠ 0 := by
    intro h0
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0
    simp [W, hθ.ne'] at h00
  have hW : W.IsHermitian := (Matrix.isHermitian_one (n := Fin 2) (α := ℝ)).smul (.all θ)
  have hsmall : ‖W‖ < (2 : ℝ) * θ := by
    rw [norm_smul, Real.norm_of_nonneg hθ.le, norm_one]; linarith
  exact ⟨W, hW_ne, hW, hsmall,
    by simpa using lt_nthEigenvalue_zero_of_opNorm_lt (by decide : 0 < 2) hθ hW (by simpa),
    isUnit_one_sub_inv_smul_of_opNorm_lt (by decide : 0 < 2) hθ hW (by simpa)⟩

end BenchmarkWitness

end Papers.arxiv_2409_05858
