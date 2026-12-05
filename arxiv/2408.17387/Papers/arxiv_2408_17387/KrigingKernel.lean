module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack M. Buckingham, Ivo Couckuyt, Juergen
   Branke, "Bayesian Optimization for Non-Convex Two-Stage Stochastic Optimization Problems",
   arXiv:2408.17387 (v1), https://arxiv.org/abs/2408.17387. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticProcess.ContinuousGaussianMoments
public import Papers.arxiv_2408_17387.Model

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Symmetric Positive Semidefinite Kernels and Recursive Kriging Updates

This module develops deterministic symmetric positive semidefinite (PSD) continuous kernels on
topological and compact metric spaces, rank-1 Schur/kriging mean and covariance updates (including
the Gaussian reparameterization form), Borel measurability of the update maps, and the recursive
posterior mean and covariance processes `(krigingMean, krigingCov)` along the sequential
observation filtration `seqFiltration`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2408_17387

open MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology ProbabilityTheory

section PrivateHelpers

private lemma sum_insert_lin {T : Type*} [DecidableEq T] (I : Finset T) (ξ : I → ℝ)
    (a : T) (η : ℝ) (g : T → ℝ) :
    ∑ u : ↥(insert a I),
        ((if h : u.1 ∈ I then ξ ⟨u.1, h⟩ else 0) + (if u.1 = a then η else 0)) * g u.1 =
      η * g a + ∑ t : I, ξ t * g t.1 := by
  have h1 : ∑ u : ↥(insert a I), (if h : u.1 ∈ I then ξ ⟨u.1, h⟩ else 0) * g u.1 =
      ∑ t : I, ξ t * g t.1 := by
    rw [Finset.sum_coe_sort (insert a I) (fun x ↦ (if h : x ∈ I then ξ ⟨x, h⟩ else 0) * g x),
      ← Finset.sum_subset (Finset.subset_insert a I)]
    · rw [← Finset.sum_coe_sort I]; exact Finset.sum_congr rfl fun t _ ↦ by simp [t.2]
    · intro x _ hx; simp [hx]
  have h2 : ∑ u : ↥(insert a I), (if u.1 = a then η else 0) * g u.1 = η * g a := by
    rw [Finset.sum_coe_sort (insert a I) (fun x ↦ (if x = a then η else 0) * g x)]; simp
  simp_rw [add_mul, Finset.sum_add_distrib, h1, h2, add_comm]

private lemma sum_insert_quad {T : Type*} [DecidableEq T] (I : Finset T) (ξ : I → ℝ)
    (a : T) (η : ℝ) {k : T × T → ℝ} (hksym : ∀ s t, k (s, t) = k (t, s)) :
    ∑ u : ↥(insert a I), ∑ v : ↥(insert a I),
        ((if h : u.1 ∈ I then ξ ⟨u.1, h⟩ else 0) + (if u.1 = a then η else 0)) *
        ((if h : v.1 ∈ I then ξ ⟨v.1, h⟩ else 0) + (if v.1 = a then η else 0)) * k (u.1, v.1) =
      η ^ 2 * k (a, a) + 2 * η * (∑ t : I, ξ t * k (t.1, a)) +
        ∑ s : I, ∑ t : I, ξ s * ξ t * k (s.1, t.1) := by
  let w : ↥(insert a I) → ℝ :=
    fun u ↦ (if h : u.1 ∈ I then ξ ⟨u.1, h⟩ else 0) + (if u.1 = a then η else 0)
  have hinner : ∀ u : ↥(insert a I), ∑ v : ↥(insert a I), w u * w v * k (u.1, v.1) =
      w u * (η * k (u.1, a) + ∑ t : I, ξ t * k (u.1, t.1)) := fun u ↦ by
    simp_rw [mul_assoc, ← Finset.mul_sum]; rw [sum_insert_lin I ξ a η (fun y ↦ k (u.1, y))]
  change ∑ u : ↥(insert a I), ∑ v : ↥(insert a I), w u * w v * k (u.1, v.1) = _
  simp_rw [hinner]; rw [sum_insert_lin I ξ a η (fun x ↦ η * k (x, a) + ∑ t : I, ξ t * k (x, t.1))]
  simp_rw [mul_add, Finset.sum_add_distrib]
  have h1 : η * ∑ t : I, ξ t * k (a, t.1) = η * ∑ t : I, ξ t * k (t.1, a) := by
    congr 1; exact Finset.sum_congr rfl fun t _ ↦ by rw [hksym a t.1]
  have h2 : ∑ s : I, ξ s * (η * k (s.1, a)) = η * ∑ t : I, ξ t * k (t.1, a) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h3 : ∑ s : I, ξ s * ∑ t : I, ξ t * k (s.1, t.1) =
      ∑ s : I, ∑ t : I, ξ s * ξ t * k (s.1, t.1) := Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2, h3]; ring

private lemma variance_linComb_eq_sum_cov {Ω T : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace T] [CompactSpace T] [SecondCountableTopology T] [LocallyCompactSpace T]
    {P : Measure Ω} {f : Ω → C(T, ℝ)} (hf : IsGaussianProcess (fun t ω ↦ f ω t) P)
    (I : Finset T) (ξ : I → ℝ) :
    ∫ ω, (∑ s : I, ξ s * (f ω s.1 - ∫ ω', f ω' s.1 ∂P)) ^ 2 ∂P =
      ∑ s : I, ∑ t : I, ξ s * ξ t * hf.covarianceContinuousMap (s.1, t.1) := by
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure
  have hint : ∀ s t : I, Integrable (fun ω ↦ (ξ s * (f ω s.1 - ∫ ω', f ω' s.1 ∂P)) *
      (ξ t * (f ω t.1 - ∫ ω', f ω' t.1 ∂P))) P := fun s t ↦
    (((hf.hasGaussianLaw_eval s.1).memLp_two.sub (memLp_const _)).const_mul _).integrable_mul
      (((hf.hasGaussianLaw_eval t.1).memLp_two.sub (memLp_const _)).const_mul _)
  simp_rw [sq, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun s _ ↦ integrable_finsetSum _ fun t _ ↦ hint s t]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [integral_finsetSum _ fun t _ ↦ hint s t]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [IsGaussianProcess.covarianceContinuousMap_apply, covariance, ← integral_const_mul]
  congr 1; ext ω; ring

end PrivateHelpers

/-! ### Deterministic Symmetric PSD Kernels and Rank-1 Kriging Updates -/

section DeterministicKriging

variable {T : Type*} [TopologicalSpace T]

/-- A continuous kernel $k \in C(T \times T, \mathbb{R})$ is symmetric positive semidefinite if
$k(s, t) = k(t, s)$ and $\sum_{s, t \in I} \xi_s \xi_t k(s, t) \ge 0$ for every finite $I \subseteq
T$ and $\xi : I \to \mathbb{R}$. -/
def IsSymmetricPSD (k : C(T × T, ℝ)) : Prop :=
  (∀ s t : T, k (s, t) = k (t, s)) ∧
    ∀ (I : Finset T) (ξ : I → ℝ), 0 ≤ ∑ s : I, ∑ t : I, ξ s * ξ t * k (s.1, t.1)

theorem isSymmetricPSD_iff (k : C(T × T, ℝ)) :
    IsSymmetricPSD k ↔
      (∀ s t : T, k (s, t) = k (t, s)) ∧
        ∀ (I : Finset T) (ξ : I → ℝ), 0 ≤ ∑ s : I, ∑ t : I, ξ s * ξ t * k (s.1, t.1) :=
  Iff.rfl

theorem IsSymmetricPSD.symm {k : C(T × T, ℝ)} (hk : IsSymmetricPSD k) (s t : T) :
    k (s, t) = k (t, s) := hk.1 s t

theorem IsSymmetricPSD.quad_nonneg {k : C(T × T, ℝ)} (hk : IsSymmetricPSD k)
    (I : Finset T) (ξ : I → ℝ) : 0 ≤ ∑ s : I, ∑ t : I, ξ s * ξ t * k (s.1, t.1) := hk.2 I ξ

theorem IsSymmetricPSD.diag_nonneg {k : C(T × T, ℝ)} (hk : IsSymmetricPSD k) (t : T) :
    0 ≤ k (t, t) := by simpa using hk.2 {t} (fun _ ↦ 1)

theorem IsSymmetricPSD.sq_le_mul_diag {k : C(T × T, ℝ)} (hk : IsSymmetricPSD k) (s t : T) :
    k (s, t) ^ 2 ≤ k (s, s) * k (t, t) := by
  classical
  by_cases hst : s = t
  · subst hst; rw [sq]
  · have hquad : ∀ a b : ℝ, 0 ≤ a ^ 2 * k (s, s) + 2 * a * b * k (s, t) + b ^ 2 * k (t, t) := by
      intro a b; let ξ₀ : ({t} : Finset T) → ℝ := fun _ ↦ b
      have h0 := hk.2 (insert s {t}) (fun u ↦
        (if h : u.1 ∈ ({t} : Finset T) then ξ₀ ⟨u.1, h⟩ else 0) + (if u.1 = s then a else 0))
      rw [sum_insert_quad {t} ξ₀ s a hk.symm,
        show ∑ u : ({t} : Finset T), ξ₀ u * k (u.1, s) = b * k (t, s) by
          rw [Finset.sum_coe_sort ({t} : Finset T) (fun x ↦ b * k (x, s))]; simp,
        show ∑ u : ({t} : Finset T), ∑ v : ({t} : Finset T), ξ₀ u * ξ₀ v * k (u.1, v.1) =
            b ^ 2 * k (t, t) by
          simp only [ξ₀]
          rw [Finset.sum_coe_sort ({t} : Finset T)
            (fun x ↦ ∑ v : ({t} : Finset T), b * b * k (x, v.1)), Finset.sum_singleton,
            Finset.sum_coe_sort ({t} : Finset T) (fun y ↦ b * b * k (t, y)), Finset.sum_singleton]
          ring, hk.symm t s] at h0; linarith
    rcases lt_or_eq_of_le (hk.diag_nonneg t) with ht_pos | ht_zero
    · have := hquad (k (t, t)) (-k (s, t)); nlinarith
    · by_cases hk0 : k (s, t) = 0
      · rw [hk0, ← ht_zero]; norm_num
      · have h1 := hquad 1 (-(k (s, s) + 1) / (2 * k (s, t))); rw [← ht_zero] at h1
        have : 2 * 1 * (-(k (s, s) + 1) / (2 * k (s, t))) * k (s, t) = -(k (s, s) + 1) := by
          field_simp [hk0]
        linarith

theorem IsSymmetricPSD.eq_zero_of_diag_eq_zero {k : C(T × T, ℝ)} (hk : IsSymmetricPSD k)
    {x₀ : T} (h0 : k (x₀, x₀) = 0) (t : T) : k (t, x₀) = 0 := by
  have h := hk.sq_le_mul_diag t x₀; rw [h0, mul_zero] at h; nlinarith [sq_nonneg (k (t, x₀))]

theorem IsSymmetricPSD.abs_le_sqrt_mul {k : C(T × T, ℝ)} (hk : IsSymmetricPSD k) (s t : T) :
    |k (s, t)| ≤ Real.sqrt (k (s, s)) * Real.sqrt (k (t, t)) := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (hk.diag_nonneg s)]
  exact Real.sqrt_le_sqrt (hk.sq_le_mul_diag s t)

theorem IsSymmetricPSD.norm_le_of_diag_le [CompactSpace T] {k₁ k₂ : C(T × T, ℝ)}
    (hk₁ : IsSymmetricPSD k₁) (hdiag : ∀ t : T, k₁ (t, t) ≤ k₂ (t, t)) : ‖k₁‖ ≤ ‖k₂‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg _)]; intro p; rw [Real.norm_eq_abs]
  have hle : ∀ t, k₁ (t, t) ≤ ‖k₂‖ := fun t ↦
    le_trans (hdiag t) (le_trans (le_abs_self _) (by simpa using k₂.norm_coe_le_norm (t, t)))
  calc |k₁ (p.1, p.2)| ≤ Real.sqrt (k₁ (p.1, p.1)) * Real.sqrt (k₁ (p.2, p.2)) :=
        hk₁.abs_le_sqrt_mul p.1 p.2
    _ ≤ Real.sqrt ‖k₂‖ * Real.sqrt ‖k₂‖ := mul_le_mul (Real.sqrt_le_sqrt (hle p.1))
        (Real.sqrt_le_sqrt (hle p.2)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = ‖k₂‖ := Real.mul_self_sqrt (norm_nonneg _)

/-- The continuous covariance kernel of any continuous-path Gaussian process on a compact
second-countable locally compact space is symmetric positive semidefinite. -/
theorem isSymmetricPSD_covarianceContinuousMap {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [CompactSpace T] [SecondCountableTopology T] [LocallyCompactSpace T]
    {P : Measure Ω} {f : Ω → C(T, ℝ)} (hf : IsGaussianProcess (fun t ω ↦ f ω t) P) :
    IsSymmetricPSD hf.covarianceContinuousMap :=
  ⟨fun s t ↦ by
      simp only [IsGaussianProcess.covarianceContinuousMap_apply]; exact covariance_comm _ _,
    fun I ξ ↦ by
      rw [← variance_linComb_eq_sum_cov hf I ξ]; exact integral_nonneg fun _ ↦ sq_nonneg _⟩

/-- Deterministic rank-1 kriging weight $t \mapsto k(t, x_0) / (k(x_0, x_0) + \sigma^2)$. -/
noncomputable def krigingWeight (k : C(T × T, ℝ)) (σSq : ℝ) (x₀ : T) : C(T, ℝ) :=
  ⟨fun t ↦ k (t, x₀) / (k (x₀, x₀) + σSq),
    (k.continuous.comp (continuous_id.prodMk continuous_const)).div_const _⟩

@[simp]
theorem krigingWeight_apply (k : C(T × T, ℝ)) (σSq : ℝ) (x₀ t : T) :
    krigingWeight k σSq x₀ t = k (t, x₀) / (k (x₀, x₀) + σSq) := by rfl

/-- Deterministic rank-1 kriging mean update $t \mapsto \mu(t) + w(t)\,(v - \mu(x_0))$. -/
noncomputable def krigingMeanStep (μ : C(T, ℝ)) (k : C(T × T, ℝ)) (σSq : ℝ)
    (x₀ : T) (v : ℝ) : C(T, ℝ) :=
  ⟨fun t ↦ μ t + krigingWeight k σSq x₀ t * (v - μ x₀),
    μ.continuous.add ((krigingWeight k σSq x₀).continuous.mul continuous_const)⟩

@[simp]
theorem krigingMeanStep_apply (μ : C(T, ℝ)) (k : C(T × T, ℝ)) (σSq : ℝ)
    (x₀ : T) (v : ℝ) (t : T) :
    krigingMeanStep μ k σSq x₀ v t = μ t + krigingWeight k σSq x₀ t * (v - μ x₀) := by rfl

/-- Deterministic rank-1 Schur/kriging covariance update
$(t, s) \mapsto k(t, s) - w(t)\,k(x_0, s)$. -/
noncomputable def krigingCovStep (k : C(T × T, ℝ)) (σSq : ℝ) (x₀ : T) : C(T × T, ℝ) :=
  ⟨fun p ↦ k p - krigingWeight k σSq x₀ p.1 * k (x₀, p.2),
    k.continuous.sub (((krigingWeight k σSq x₀).continuous.comp continuous_fst).mul
      (k.continuous.comp (continuous_const.prodMk continuous_snd)))⟩

@[simp]
theorem krigingCovStep_apply (k : C(T × T, ℝ)) (σSq : ℝ) (x₀ : T) (p : T × T) :
    krigingCovStep k σSq x₀ p = k p - krigingWeight k σSq x₀ p.1 * k (x₀, p.2) := by rfl

/-- Normalized rank-1 kriging weight $t \mapsto k(t, x_0) / \sqrt{k(x_0, x_0) + \sigma^2}$. -/
noncomputable def krigingStdWeight (k : C(T × T, ℝ)) (σSq : ℝ) (x₀ : T) : C(T, ℝ) :=
  ⟨fun t ↦ k (t, x₀) / Real.sqrt (k (x₀, x₀) + σSq),
    (k.continuous.comp (continuous_id.prodMk continuous_const)).div_const _⟩

@[simp]
theorem krigingStdWeight_apply (k : C(T × T, ℝ)) (σSq : ℝ) (x₀ t : T) :
    krigingStdWeight k σSq x₀ t = k (t, x₀) / Real.sqrt (k (x₀, x₀) + σSq) := by rfl

/-- Reparameterized one-step posterior mean $t \mapsto \mu(t) + \tilde{w}(t)\,z$. -/
noncomputable def krigingMeanReparam (μ : C(T, ℝ)) (k : C(T × T, ℝ)) (σSq : ℝ)
    (x₀ : T) (z : ℝ) : C(T, ℝ) :=
  ⟨fun t ↦ μ t + krigingStdWeight k σSq x₀ t * z,
    μ.continuous.add ((krigingStdWeight k σSq x₀).continuous.mul continuous_const)⟩

@[simp]
theorem krigingMeanReparam_apply (μ : C(T, ℝ)) (k : C(T × T, ℝ)) (σSq : ℝ)
    (x₀ : T) (z : ℝ) (t : T) :
    krigingMeanReparam μ k σSq x₀ z t = μ t + krigingStdWeight k σSq x₀ t * z := by rfl

theorem krigingCovStep_eq_self_of_diag_eq_zero {k : C(T × T, ℝ)} (hk : IsSymmetricPSD k)
    (σSq : ℝ) {x₀ : T} (h0 : k (x₀, x₀) = 0) : krigingCovStep k σSq x₀ = k := by
  ext p; simp [hk.eq_zero_of_diag_eq_zero h0 p.1]

theorem krigingMeanStep_eq_self_of_diag_eq_zero (μ : C(T, ℝ)) {k : C(T × T, ℝ)}
    (hk : IsSymmetricPSD k) (σSq : ℝ) {x₀ : T} (h0 : k (x₀, x₀) = 0) (v : ℝ) :
    krigingMeanStep μ k σSq x₀ v = μ := by ext t; simp [hk.eq_zero_of_diag_eq_zero h0 t]

theorem krigingCovStep_diag_le {k : C(T × T, ℝ)} (hk : IsSymmetricPSD k)
    {σSq : ℝ} (hσ : 0 ≤ σSq) (x₀ t : T) : krigingCovStep k σSq x₀ (t, t) ≤ k (t, t) := by
  simp only [krigingCovStep_apply, krigingWeight_apply, hk.symm x₀ t]
  have : 0 ≤ k (t, x₀) / (k (x₀, x₀) + σSq) * k (t, x₀) := by
    rw [div_mul_eq_mul_div, ← sq]
    exact div_nonneg (sq_nonneg _) (add_nonneg (hk.diag_nonneg x₀) hσ)
  linarith

theorem IsSymmetricPSD.krigingCovStep {k : C(T × T, ℝ)} (hk : IsSymmetricPSD k)
    {σSq : ℝ} (hσ : 0 ≤ σSq) (x₀ : T) :
    IsSymmetricPSD (Papers.arxiv_2408_17387.krigingCovStep k σSq x₀) := by
  classical
  refine ⟨fun s t ↦ by
      simp only [krigingCovStep_apply, krigingWeight_apply, hk.symm s t, hk.symm s x₀,
        hk.symm t x₀]; ring, fun I ξ ↦ ?_⟩
  set d : ℝ := k (x₀, x₀) + σSq
  rcases eq_or_lt_of_le (add_nonneg (hk.diag_nonneg x₀) hσ) with hd0 | hd_pos
  · rw [krigingCovStep_eq_self_of_diag_eq_zero hk σSq (by linarith [hk.diag_nonneg x₀])]
    exact hk.2 I ξ
  · set c : ℝ := ∑ s : I, ξ s * k (s.1, x₀); set α : ℝ := -c / d
    have h0 := hk.2 (insert x₀ I)
      (fun u ↦ (if h : u.1 ∈ I then ξ ⟨u.1, h⟩ else 0) + (if u.1 = x₀ then α else 0))
    rw [sum_insert_quad I ξ x₀ α hk.symm] at h0
    have hschur : ∑ s : I, ∑ t : I, ξ s * ξ t *
          Papers.arxiv_2408_17387.krigingCovStep k σSq x₀ (s.1, t.1) =
        (∑ s : I, ∑ t : I, ξ s * ξ t * k (s.1, t.1)) - c ^ 2 / d := by
      simp only [krigingCovStep_apply, krigingWeight_apply]
      simp_rw [show ∀ s t : I,
          ξ s * ξ t * (k (s.1, t.1) - k (s.1, x₀) / (k (x₀, x₀) + σSq) * k (x₀, t.1)) =
            ξ s * ξ t * k (s.1, t.1) - (ξ s * k (s.1, x₀)) * (ξ t * k (t.1, x₀)) / d from
        fun s t ↦ by rw [hk.symm x₀ t.1]; dsimp only [d]; ring,
        Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul_sum, ← sq]; rfl
    have halg : 2 * α * c + α ^ 2 * d = -(c ^ 2 / d) := by
      dsimp only [α]; field_simp [hd_pos.ne']; ring
    have : 0 ≤ α ^ 2 * σSq := mul_nonneg (sq_nonneg α) hσ; rw [hschur]; linarith

theorem norm_krigingCovStep_le [CompactSpace T] {k : C(T × T, ℝ)} (hk : IsSymmetricPSD k)
    {σSq : ℝ} (hσ : 0 ≤ σSq) (x₀ : T) : ‖krigingCovStep k σSq x₀‖ ≤ ‖k‖ :=
  (hk.krigingCovStep hσ x₀).norm_le_of_diag_le (fun t ↦ krigingCovStep_diag_le hk hσ x₀ t)

theorem krigingMeanStep_reparam (μ : C(T, ℝ)) {k : C(T × T, ℝ)} (hk : IsSymmetricPSD k)
    {σSq : ℝ} (hσ : 0 ≤ σSq) (x₀ : T) (z : ℝ) :
    krigingMeanStep μ k σSq x₀ (μ x₀ + Real.sqrt (k (x₀, x₀) + σSq) * z) =
      krigingMeanReparam μ k σSq x₀ z := by
  ext t; simp only [krigingMeanStep_apply, krigingMeanReparam_apply, krigingWeight_apply,
    krigingStdWeight_apply, add_sub_cancel_left]
  set d := k (x₀, x₀) + σSq; have hd : 0 ≤ d := add_nonneg (hk.diag_nonneg x₀) hσ
  rcases eq_or_lt_of_le hd with hd0 | hd_pos
  · rw [← hd0]; simp
  · have hsq : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
    field_simp [hd_pos.ne', hsq]
    rw [show Real.sqrt d * (μ t * d + k (t, x₀) * Real.sqrt d * z) =
          μ t * d * Real.sqrt d + k (t, x₀) * (Real.sqrt d * Real.sqrt d) * z by ring,
      Real.mul_self_sqrt hd]; ring

theorem norm_krigingStdWeight_le [CompactSpace T] {k : C(T × T, ℝ)} (hk : IsSymmetricPSD k)
    {σSq : ℝ} (hσ : 0 ≤ σSq) (x₀ : T) : ‖krigingStdWeight k σSq x₀‖ ≤ Real.sqrt ‖k‖ := by
  rw [ContinuousMap.norm_le _ (Real.sqrt_nonneg _)]; intro t
  simp only [krigingStdWeight_apply, Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  set d := k (x₀, x₀) + σSq
  rcases eq_or_lt_of_le (add_nonneg (hk.diag_nonneg x₀) hσ) with hd0 | hd_pos
  · change 0 = d at hd0; rw [← hd0]; simp [Real.sqrt_nonneg]
  · rw [div_le_iff₀ (Real.sqrt_pos.mpr hd_pos)]
    calc |k (t, x₀)| ≤ Real.sqrt (k (t, t)) * Real.sqrt (k (x₀, x₀)) := hk.abs_le_sqrt_mul t x₀
      _ ≤ Real.sqrt ‖k‖ * Real.sqrt d := mul_le_mul (Real.sqrt_le_sqrt (le_trans (le_abs_self _)
            (by simpa using k.norm_coe_le_norm (t, t))))
          (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem measurable_krigingMeanStep [SecondCountableTopology T] [LocallyCompactSpace T]
    [MeasurableSpace T] [BorelSpace T] (σSq : ℝ) :
    Measurable (fun q : C(T, ℝ) × C(T × T, ℝ) × T × ℝ ↦
      krigingMeanStep q.1 q.2.1 σSq q.2.2.1 q.2.2.2) := by
  rw [ContinuousMap.measurable_iff_eval]; intro t
  simp only [krigingMeanStep_apply, krigingWeight_apply]
  have hx : Measurable (fun q : C(T, ℝ) × C(T × T, ℝ) × T × ℝ ↦ q.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  exact ((ContinuousMap.measurable_eval t).comp measurable_fst).add
    (((continuous_eval.measurable.comp ((measurable_fst.comp measurable_snd).prodMk
        (measurable_const.prodMk hx))).div ((continuous_eval.measurable.comp
      ((measurable_fst.comp measurable_snd).prodMk (hx.prodMk hx))).add measurable_const)).mul
      ((measurable_snd.comp (measurable_snd.comp measurable_snd)).sub
        (continuous_eval.measurable.comp (measurable_fst.prodMk hx))))

theorem measurable_krigingCovStep [SecondCountableTopology T] [LocallyCompactSpace T]
    [MeasurableSpace T] [BorelSpace T] (σSq : ℝ) :
    Measurable (fun q : C(T × T, ℝ) × T ↦ krigingCovStep q.1 σSq q.2) := by
  rw [ContinuousMap.measurable_iff_eval]; intro p
  simp only [krigingCovStep_apply, krigingWeight_apply]
  exact ((ContinuousMap.measurable_eval p).comp measurable_fst).sub
    (((continuous_eval.measurable.comp (measurable_fst.prodMk
        (measurable_const.prodMk measurable_snd))).div ((continuous_eval.measurable.comp
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_snd))).add measurable_const)).mul
      (continuous_eval.measurable.comp (measurable_fst.prodMk
        (measurable_snd.prodMk measurable_const))))

theorem measurable_krigingMeanReparam [SecondCountableTopology T] [LocallyCompactSpace T]
    [MeasurableSpace T] [BorelSpace T] (σSq : ℝ) :
    Measurable (fun q : C(T, ℝ) × C(T × T, ℝ) × T × ℝ ↦
      krigingMeanReparam q.1 q.2.1 σSq q.2.2.1 q.2.2.2) := by
  rw [ContinuousMap.measurable_iff_eval]; intro t
  simp only [krigingMeanReparam_apply, krigingStdWeight_apply]
  have hx : Measurable (fun q : C(T, ℝ) × C(T × T, ℝ) × T × ℝ ↦ q.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  exact ((ContinuousMap.measurable_eval t).comp measurable_fst).add
    (((continuous_eval.measurable.comp ((measurable_fst.comp measurable_snd).prodMk
        (measurable_const.prodMk hx))).div
      (Real.continuous_sqrt.measurable.comp ((continuous_eval.measurable.comp
        ((measurable_fst.comp measurable_snd).prodMk (hx.prodMk hx))).add measurable_const))).mul
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))

end DeterministicKriging

/-! ### Recursive Posterior Mean/Covariance Processes and Measurability -/

section RecursiveDefs

variable {Ω T : Type*} [TopologicalSpace T]

/-- Recursive posterior covariance kernel process $k_n(\omega) \in C(T \times T, \mathbb{R})$
updated via rank-1 Schur complements along the design sequence `xDesign`. -/
noncomputable def krigingCov (k₀ : C(T × T, ℝ)) (σ : ℝ) (xDesign : ℕ → Ω → T) :
    ℕ → Ω → C(T × T, ℝ)
  | 0 => fun _ ↦ k₀
  | n + 1 => fun ω ↦ krigingCovStep (krigingCov k₀ σ xDesign n ω) (σ ^ 2) (xDesign n ω)

@[simp]
theorem krigingCov_zero (k₀ : C(T × T, ℝ)) (σ : ℝ) (xDesign : ℕ → Ω → T) (ω : Ω) :
    krigingCov k₀ σ xDesign 0 ω = k₀ := by rfl

@[simp]
theorem krigingCov_succ (k₀ : C(T × T, ℝ)) (σ : ℝ) (xDesign : ℕ → Ω → T) (n : ℕ) (ω : Ω) :
    krigingCov k₀ σ xDesign (n + 1) ω =
      krigingCovStep (krigingCov k₀ σ xDesign n ω) (σ ^ 2) (xDesign n ω) := by rfl

/-- Recursive posterior mean process $\mu_n(\omega) \in C(T, \mathbb{R})$ updated via rank-1
kriging steps along `xDesign` and observations $f(\omega)(x_n(\omega)) + \varepsilon_n(\omega)$. -/
noncomputable def krigingMean (μ₀ : C(T, ℝ)) (k₀ : C(T × T, ℝ)) (σ : ℝ)
    (f : Ω → C(T, ℝ)) (xDesign : ℕ → Ω → T) (ε : ℕ → Ω → ℝ) : ℕ → Ω → C(T, ℝ)
  | 0 => fun _ ↦ μ₀
  | n + 1 => fun ω ↦ krigingMeanStep (krigingMean μ₀ k₀ σ f xDesign ε n ω)
      (krigingCov k₀ σ xDesign n ω) (σ ^ 2) (xDesign n ω) (f ω (xDesign n ω) + ε n ω)

@[simp]
theorem krigingMean_zero (μ₀ : C(T, ℝ)) (k₀ : C(T × T, ℝ)) (σ : ℝ)
    (f : Ω → C(T, ℝ)) (xDesign : ℕ → Ω → T) (ε : ℕ → Ω → ℝ) (ω : Ω) :
    krigingMean μ₀ k₀ σ f xDesign ε 0 ω = μ₀ := by rfl

@[simp]
theorem krigingMean_succ (μ₀ : C(T, ℝ)) (k₀ : C(T × T, ℝ)) (σ : ℝ)
    (f : Ω → C(T, ℝ)) (xDesign : ℕ → Ω → T) (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    krigingMean μ₀ k₀ σ f xDesign ε (n + 1) ω = krigingMeanStep
      (krigingMean μ₀ k₀ σ f xDesign ε n ω) (krigingCov k₀ σ xDesign n ω) (σ ^ 2)
      (xDesign n ω) (f ω (xDesign n ω) + ε n ω) := by rfl

theorem isSymmetricPSD_krigingCov {k₀ : C(T × T, ℝ)} (hk₀ : IsSymmetricPSD k₀)
    (σ : ℝ) (xDesign : ℕ → Ω → T) : ∀ n ω, IsSymmetricPSD (krigingCov k₀ σ xDesign n ω)
  | 0, _ => hk₀
  | n + 1, ω => (isSymmetricPSD_krigingCov hk₀ σ xDesign n ω).krigingCovStep (sq_nonneg σ) _

theorem krigingCov_diag_antitone {k₀ : C(T × T, ℝ)} (hk₀ : IsSymmetricPSD k₀)
    (σ : ℝ) (xDesign : ℕ → Ω → T) (ω : Ω) (t : T) :
    Antitone (fun n ↦ krigingCov k₀ σ xDesign n ω (t, t)) :=
  antitone_nat_of_succ_le fun n ↦ krigingCovStep_diag_le
    (isSymmetricPSD_krigingCov hk₀ σ xDesign n ω) (sq_nonneg σ) (xDesign n ω) t

theorem norm_krigingCov_le_prior [CompactSpace T] {k₀ : C(T × T, ℝ)} (hk₀ : IsSymmetricPSD k₀)
    (σ : ℝ) (xDesign : ℕ → Ω → T) (n : ℕ) (ω : Ω) : ‖krigingCov k₀ σ xDesign n ω‖ ≤ ‖k₀‖ :=
  (isSymmetricPSD_krigingCov hk₀ σ xDesign n ω).norm_le_of_diag_le
    (fun t ↦ krigingCov_diag_antitone hk₀ σ xDesign ω t (Nat.zero_le n))

/-- Hypothesized next noisy observation $v_n(\tilde{x}) = f(\tilde{x}) + \varepsilon_n$ at a
deterministic candidate point $\tilde{x} \in T$. -/
def hypObs (f : Ω → C(T, ℝ)) (ε : ℕ → Ω → ℝ) (n : ℕ) (xCand : T) (ω : Ω) : ℝ :=
  f ω xCand + ε n ω

theorem hypObs_def (f : Ω → C(T, ℝ)) (ε : ℕ → Ω → ℝ) (n : ℕ) (xCand : T) (ω : Ω) :
    hypObs f ε n xCand ω = f ω xCand + ε n ω := by rfl

end RecursiveDefs

section TwoStageMeasurability

variable {X Y U Ω : Type*}
  [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
  {ℱ₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]

theorem measurable_krigingCov (hℱ₀ : ℱ₀ ≤ mΩ) {f : Ω → C(X × Y × U, ℝ)} (hf_meas : Measurable[mΩ] f)
    {xDesign : ℕ → Ω → X × Y × U} (hx : ∀ k, Measurable[mΩ] (xDesign k))
    {ε : ℕ → Ω → ℝ} (hε : ∀ k, Measurable[mΩ] (ε k)) (k₀ : C((X × Y × U) × (X × Y × U), ℝ))
    (σ : ℝ) :
    ∀ n : ℕ, (∀ k < n, Measurable[seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε k] (xDesign k)) →
      Measurable[seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε n] (krigingCov k₀ σ xDesign n)
  | 0, _ => measurable_const
  | n + 1, hadapt => by
      have hmono := (seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε).mono (Nat.le_succ n)
      exact (measurable_krigingCovStep (σ ^ 2)).comp
        (((measurable_krigingCov hℱ₀ hf_meas hx hε k₀ σ n
            fun k hk ↦ hadapt k (Nat.lt_succ_of_lt hk)).mono hmono le_rfl).prodMk
          ((hadapt n (Nat.lt_succ_self n)).mono hmono le_rfl))

theorem measurable_krigingMean (hℱ₀ : ℱ₀ ≤ mΩ) {f : Ω → C(X × Y × U, ℝ)}
    (hf_meas : Measurable[mΩ] f) {xDesign : ℕ → Ω → X × Y × U}
    (hx : ∀ k, Measurable[mΩ] (xDesign k)) {ε : ℕ → Ω → ℝ} (hε : ∀ k, Measurable[mΩ] (ε k))
    (μ₀ : C(X × Y × U, ℝ)) (k₀ : C((X × Y × U) × (X × Y × U), ℝ)) (σ : ℝ) :
    ∀ n : ℕ, (∀ k < n, Measurable[seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε k] (xDesign k)) →
      Measurable[seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε n]
        (krigingMean μ₀ k₀ σ f xDesign ε n)
  | 0, _ => measurable_const
  | n + 1, hadapt => by
      have hmono := (seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε).mono (Nat.le_succ n)
      have hlt : ∀ k < n,
          Measurable[seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε k] (xDesign k) :=
        fun k hk ↦ hadapt k (Nat.lt_succ_of_lt hk)
      have hobs : Measurable[seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε (n + 1)]
          (fun ω ↦ f ω (xDesign n ω) + ε n ω) := by
        have h := measurable_seqObs_succ ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε n
        rwa [show seqObs f xDesign ε n = fun ω ↦ f ω (xDesign n ω) + ε n ω by
          ext ω; exact seqObs_def f xDesign ε n ω] at h
      exact (measurable_krigingMeanStep (σ ^ 2)).comp
        (((measurable_krigingMean hℱ₀ hf_meas hx hε μ₀ k₀ σ n hlt).mono hmono le_rfl).prodMk
          (((measurable_krigingCov hℱ₀ hf_meas hx hε k₀ σ n hlt).mono hmono le_rfl).prodMk
            (((hadapt n (Nat.lt_succ_self n)).mono hmono le_rfl).prodMk hobs)))

end TwoStageMeasurability

end Papers.arxiv_2408_17387
