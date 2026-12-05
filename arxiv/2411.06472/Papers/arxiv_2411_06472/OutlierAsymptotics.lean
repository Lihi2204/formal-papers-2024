module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saori Morimoto, Makoto Katori, Tomoyuki
   Shirai, "Generalized Eigenspaces and Pseudospectra of Nonnormal and Defective Matrix-Valued
   Dynamical Systems", arXiv:2411.06472 (v1), https://arxiv.org/abs/2411.06472. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Papers.arxiv_2411_06472.Eigenvalues
public import Papers.arxiv_2411_06472.Model

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Outlier Eigenvalue Asymptotics and Catalan Expansion

Asymptotic spectral analysis for the outlier eigenvalue $\lambda_1(t)$ of the rank-1 perturbed
nilpotent Toeplitz dynamical system $S^{(b)}(t, \delta J) = S^{t+1} + b S^{t+2} + \delta J$:
existence and Catalan-number asymptotic expansion as $|n \delta| \to \infty$ (Proposition 2.3).

## Main declarations

- `gammaParam`, `gammaParam_def`: the effective step parameter
  $\gamma(n, t, b) = (t + 1) / n + b / ((1 + b) n)$.
- `outlierCatalanApprox`, `outlierCatalanApprox_def`: the truncated Catalan expansion
  approximating $\lambda_1(t)$.
- `proposition_outlier_eigenvalue_catalan`: Proposition 2.3 (`thm:ev2`, `eq:large_evG`).

## Source correspondence

- `arXiv:2411.06472v1` (`MKS_KIAS_2024_e3a_submit.tex`), Section 2:
  - Proposition 2.3 (`thm:ev2`, `eq:large_evG`): `gammaParam`, `outlierCatalanApprox`,
    `proposition_outlier_eigenvalue_catalan`.
-/

public section

namespace Papers.arxiv_2411_06472

open BigOperators Filter

/-! ### Proposition 2.3: Outlier Eigenvalue and Catalan Expansion -/

/-- The effective step parameter $\gamma(n, t, b) = \frac{t + 1}{n} + \frac{b}{(1 + b) n}$
appearing in the rational eigenvalue equation and Catalan expansion. -/
noncomputable def gammaParam (n t : ℕ) (b : ℂ) : ℂ :=
  ((t + 1 : ℕ) : ℂ) / (n : ℂ) + b / ((1 + b) * (n : ℂ))

/-- Definitional expansion of `gammaParam`. -/
theorem gammaParam_def (n t : ℕ) (b : ℂ) :
    gammaParam n t b = ((t + 1 : ℕ) : ℂ) / (n : ℂ) + b / ((1 + b) * (n : ℂ)) := by rfl

/-- The truncated Catalan expansion approximating the outlier eigenvalue $\lambda_1(t)$ in
Proposition 2.3 (`eq:large_evG`). -/
noncomputable def outlierCatalanApprox (n t : ℕ) (b δ : ℂ) : ℂ :=
  (n : ℂ) * δ + (1 + b) -
    (1 + b) * ∑ k ∈ Finset.range (p1 n t),
      ((catalan k : ℕ) : ℂ) * gammaParam n t b ^ (k + 1) * ((1 + b) / ((n : ℂ) * δ)) ^ k

/-- Definitional expansion of `outlierCatalanApprox`. -/
theorem outlierCatalanApprox_def (n t : ℕ) (b δ : ℂ) :
    outlierCatalanApprox n t b δ =
      (n : ℂ) * δ + (1 + b) -
        (1 + b) * ∑ k ∈ Finset.range (p1 n t),
          ((catalan k : ℕ) : ℂ) * gammaParam n t b ^ (k + 1) *
            ((1 + b) / ((n : ℂ) * δ)) ^ k := by rfl

private def catSum (γ η : ℂ) (m : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (m + 1), ((catalan k : ℕ) : ℂ) * γ ^ k * η ^ (k + 1)

private lemma catSum_sub_mul_sq (γ η : ℂ) (m : ℕ) :
    catSum γ η m - γ * (catSum γ η m) ^ 2 =
      η - γ * ∑ p ∈ (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
        (fun p ↦ m ≤ p.1 + p.2),
        ((catalan p.1 * catalan p.2 : ℕ) : ℂ) * γ ^ (p.1 + p.2) * η ^ (p.1 + p.2 + 2) := by
  let term : ℕ × ℕ → ℂ := fun p ↦
    ((catalan p.1 * catalan p.2 : ℕ) : ℂ) * γ ^ (p.1 + p.2) * η ^ (p.1 + p.2 + 2)
  have hsq : (catSum γ η m) ^ 2 =
      ∑ p ∈ Finset.range (m + 1) ×ˢ Finset.range (m + 1), term p := by
    rw [sq, catSum, Finset.sum_mul_sum, ← Finset.sum_product']
    exact Finset.sum_congr rfl fun p _ ↦ by simp only [term, Nat.cast_mul, pow_add]; ring
  have hsplit := (Finset.sum_filter_add_sum_filter_not
    (Finset.range (m + 1) ×ˢ Finset.range (m + 1)) (fun p : ℕ × ℕ ↦ p.1 + p.2 < m) term).symm
  have hnot : (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
      (fun p : ℕ × ℕ ↦ ¬ p.1 + p.2 < m) =
      (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter (fun p ↦ m ≤ p.1 + p.2) := by
    ext p; simp only [Finset.mem_filter, not_lt]
  have hlow_set : (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
      (fun p : ℕ × ℕ ↦ p.1 + p.2 < m) = (Finset.range m).biUnion Finset.antidiagonal := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion,
      Finset.mem_antidiagonal]
    exact ⟨fun ⟨_, hij⟩ ↦ ⟨i + j, hij, rfl⟩,
      fun ⟨r, hr, hsum⟩ ↦ ⟨⟨by omega, by omega⟩, by omega⟩⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range m : Set ℕ) Finset.antidiagonal := by
    intro r₁ _ r₂ _ hne
    change Disjoint (Finset.antidiagonal r₁) (Finset.antidiagonal r₂)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    exact hne ((Finset.mem_antidiagonal.mp hp₁).symm.trans (Finset.mem_antidiagonal.mp hp₂))
  have hlow : ∑ p ∈ (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
      (fun p : ℕ × ℕ ↦ p.1 + p.2 < m), term p =
      ∑ r ∈ Finset.range m, ((catalan (r + 1) : ℕ) : ℂ) * γ ^ r * η ^ (r + 2) := by
    rw [hlow_set, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hconst : ∀ p ∈ Finset.antidiagonal r,
        term p = ((catalan p.1 * catalan p.2 : ℕ) : ℂ) * (γ ^ r * η ^ (r + 2)) :=
      fun p hp ↦ by simp only [term, Finset.mem_antidiagonal.mp hp]; ring
    rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul, ← Nat.cast_sum, ← catalan_succ' r]; ring
  have hcat : catSum γ η m =
      η + ∑ r ∈ Finset.range m, ((catalan (r + 1) : ℕ) : ℂ) * γ ^ (r + 1) * η ^ (r + 2) := by
    rw [catSum, Finset.sum_range_succ', catalan_zero]
    simp only [Nat.cast_one, pow_zero, zero_add, pow_one, one_mul, add_comm η]
  have hγlow : γ * ∑ r ∈ Finset.range m, ((catalan (r + 1) : ℕ) : ℂ) * γ ^ r * η ^ (r + 2) =
      ∑ r ∈ Finset.range m, ((catalan (r + 1) : ℕ) : ℂ) * γ ^ (r + 1) * η ^ (r + 2) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by rw [pow_succ]; ring
  rw [hsq, hsplit, hnot, hlow, mul_add, hγlow, hcat]; ring

private lemma norm_catSum_sub_mul_sq_le (γ : ℂ) (m : ℕ) :
    ∃ C ≥ 0, ∀ η : ℂ, ‖η‖ ≤ 1 →
      ‖catSum γ η m - γ * (catSum γ η m) ^ 2 - η‖ ≤ C * ‖η‖ ^ (m + 2) := by
  let S := (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
    (fun p : ℕ × ℕ ↦ m ≤ p.1 + p.2)
  refine ⟨‖γ‖ * ∑ p ∈ S, ((catalan p.1 * catalan p.2 : ℕ) : ℝ) * ‖γ‖ ^ (p.1 + p.2), by positivity,
    fun η hη ↦ ?_⟩
  rw [catSum_sub_mul_sq, sub_sub_cancel_left, norm_neg, norm_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg γ)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
  have hge : m + 2 ≤ p.1 + p.2 + 2 := by have := (Finset.mem_filter.mp hp).2; omega
  simp only [norm_mul, norm_pow, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg η) hη hge) (by positivity)

private lemma norm_catSum_bounds (γ : ℂ) (m : ℕ) :
    ∃ η₀ > 0, ∀ η : ℂ, ‖η‖ ≤ η₀ →
      ‖η‖ / 2 ≤ ‖catSum γ η m‖ ∧ ‖catSum γ η m‖ ≤ 2 * ‖η‖ := by
  let B : ℝ := ∑ r ∈ Finset.range m, ((catalan (r + 1) : ℕ) : ℝ) * ‖γ‖ ^ (r + 1)
  have hB : 0 ≤ B := by positivity
  refine ⟨min 1 (1 / (2 * (B + 1))), by positivity, fun η hη ↦ ?_⟩
  have hη1 : ‖η‖ ≤ 1 := hη.trans (min_le_left _ _)
  have hηB : ‖η‖ * B ≤ 1 / 2 := by
    have h1 := (le_div_iff₀ (show (0 : ℝ) < 2 * (B + 1) by positivity)).mp
      (hη.trans (min_le_right _ _))
    nlinarith [norm_nonneg η]
  have hdiff : ‖catSum γ η m - η‖ ≤ ‖η‖ / 2 := by
    have hcat : catSum γ η m - η =
        ∑ r ∈ Finset.range m, ((catalan (r + 1) : ℕ) : ℂ) * γ ^ (r + 1) * η ^ (r + 2) := by
      rw [catSum, Finset.sum_range_succ', catalan_zero]
      simp only [Nat.cast_one, pow_zero, zero_add, pow_one, one_mul, add_sub_cancel_right]
    rw [hcat]
    calc ‖∑ r ∈ Finset.range m, ((catalan (r + 1) : ℕ) : ℂ) * γ ^ (r + 1) * η ^ (r + 2)‖
        ≤ ∑ r ∈ Finset.range m, ((catalan (r + 1) : ℕ) : ℝ) * ‖γ‖ ^ (r + 1) * ‖η‖ ^ 2 :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ by
            simp only [norm_mul, norm_pow, Complex.norm_natCast]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one (norm_nonneg η) hη1 (by omega)) (by positivity))
      _ = (‖η‖ * B) * ‖η‖ := by rw [← Finset.sum_mul]; ring
      _ ≤ (1 / 2) * ‖η‖ := mul_le_mul_of_nonneg_right hηB (norm_nonneg η)
      _ = ‖η‖ / 2 := by ring
  refine ⟨by have h := norm_sub_norm_le η (catSum γ η m); rw [norm_sub_rev] at h; linarith, ?_⟩
  have h := norm_add_le (catSum γ η m - η) η
  rw [sub_add_cancel] at h
  linarith [norm_nonneg η]

private lemma norm_catSum_inv_sub_recip_le (γ : ℂ) {m p : ℕ} (hmp : m ≤ p) :
    ∃ C ≥ 0, ∃ η₀ > 0, ∀ η : ℂ, 0 < ‖η‖ → ‖η‖ ≤ η₀ →
      ‖(catSum γ η m)⁻¹ - (η⁻¹ - ∑ k ∈ Finset.range p,
        ((catalan k : ℕ) : ℂ) * γ ^ (k + 1) * η ^ k)‖ ≤ C * ‖η‖ ^ m := by
  obtain ⟨C₁, hC₁, hquad⟩ := norm_catSum_sub_mul_sq_le γ m
  obtain ⟨η₁, hη₁, hbd⟩ := norm_catSum_bounds γ m
  let tailC : ℝ := ∑ k ∈ Finset.Ico m p, ((catalan k : ℕ) : ℝ) * ‖γ‖ ^ (k + 1)
  let C_tot : ℝ := tailC + 2 * (C₁ + 2 * ((catalan m : ℕ) : ℝ) * ‖γ‖ ^ (m + 1))
  refine ⟨C_tot, by positivity, min 1 η₁, by positivity, fun η hηpos hη ↦ ?_⟩
  have hη1 : ‖η‖ ≤ 1 := hη.trans (min_le_left _ _)
  have hη0 : η ≠ 0 := norm_pos_iff.mp hηpos
  obtain ⟨hlo, hhi⟩ := hbd η (hη.trans (min_le_right _ _))
  have hcat0 : catSum γ η m ≠ 0 := norm_pos_iff.mp (by linarith)
  have htail : ‖∑ k ∈ Finset.Ico m p, ((catalan k : ℕ) : ℂ) * γ ^ (k + 1) * η ^ k‖ ≤
      tailC * ‖η‖ ^ m := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    simp only [norm_mul, norm_pow, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (norm_nonneg η) hη1 (Finset.mem_Ico.mp hk).1) (by positivity)
  let Rm : ℂ := η⁻¹ - ∑ k ∈ Finset.range m, ((catalan k : ℕ) : ℂ) * γ ^ (k + 1) * η ^ k
  have hRm : ‖(catSum γ η m)⁻¹ - Rm‖ ≤
      2 * (C₁ + 2 * ((catalan m : ℕ) : ℝ) * ‖γ‖ ^ (m + 1)) * ‖η‖ ^ m := by
    cases m with
    | zero =>
      have h0 : catSum γ η 0 = η := by simp [catSum]
      have hR : Rm = η⁻¹ := by simp [Rm]
      rw [h0, hR, sub_self, norm_zero]; positivity
    | succ m' =>
      have hηRm : η * Rm = 1 - γ * catSum γ η m' := by
        simp only [Rm, mul_sub, mul_inv_cancel₀ hη0, catSum, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ, pow_succ]; ring
      have hsub : catSum γ η m' = catSum γ η (m' + 1) -
          ((catalan (m' + 1) : ℕ) : ℂ) * γ ^ (m' + 1) * η ^ (m' + 2) := by
        simp only [catSum, Finset.sum_range_succ]; ring
      have hnum_eq : η - catSum γ η (m' + 1) * (η * Rm) =
          -(catSum γ η (m' + 1) - γ * (catSum γ η (m' + 1)) ^ 2 - η) -
            ((catalan (m' + 1) : ℕ) : ℂ) * γ ^ (m' + 2) * η ^ (m' + 2) * catSum γ η (m' + 1) := by
        rw [hηRm, hsub, pow_succ γ (m' + 1)]; ring
      have hfrac : (catSum γ η (m' + 1))⁻¹ - Rm =
          (η - catSum γ η (m' + 1) * (η * Rm)) / (η * catSum γ η (m' + 1)) := by
        field_simp [hη0, hcat0]
      have hnum : ‖η - catSum γ η (m' + 1) * (η * Rm)‖ ≤
          (C₁ + 2 * ((catalan (m' + 1) : ℕ) : ℝ) * ‖γ‖ ^ (m' + 2)) * ‖η‖ ^ (m' + 3) := by
        rw [hnum_eq]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_neg]
        have h1 := hquad η hη1
        have h2 : ‖((catalan (m' + 1) : ℕ) : ℂ) * γ ^ (m' + 2) * η ^ (m' + 2) *
            catSum γ η (m' + 1)‖ ≤
            2 * ((catalan (m' + 1) : ℕ) : ℝ) * ‖γ‖ ^ (m' + 2) * ‖η‖ ^ (m' + 3) := by
          simp only [norm_mul, norm_pow, Complex.norm_natCast]
          calc _ ≤ ((catalan (m' + 1) : ℕ) : ℝ) * ‖γ‖ ^ (m' + 2) * ‖η‖ ^ (m' + 2) * (2 * ‖η‖) :=
                mul_le_mul_of_nonneg_left hhi (by positivity)
            _ = 2 * ((catalan (m' + 1) : ℕ) : ℝ) * ‖γ‖ ^ (m' + 2) * ‖η‖ ^ (m' + 3) := by
                rw [pow_succ]; ring
        linarith
      have hden : ‖η‖ ^ 2 / 2 ≤ ‖η * catSum γ η (m' + 1)‖ := by
        rw [norm_mul, sq]; nlinarith [norm_nonneg η]
      rw [hfrac, norm_div]
      refine (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq ?_
      rw [show m' + 3 = (m' + 1) + 2 from rfl, pow_add]; field_simp [hηpos.ne']; ring
  have heq : (catSum γ η m)⁻¹ - (η⁻¹ - ∑ k ∈ Finset.range p,
      ((catalan k : ℕ) : ℂ) * γ ^ (k + 1) * η ^ k) =
      ((catSum γ η m)⁻¹ - Rm) +
        ∑ k ∈ Finset.Ico m p, ((catalan k : ℕ) : ℂ) * γ ^ (k + 1) * η ^ k := by
    rw [(Finset.sum_range_add_sum_Ico _ hmp).symm]; simp only [Rm]; ring
  rw [heq]
  exact (norm_add_le _ _).trans (by linarith [add_le_add hRm htail])

private noncomputable def corrErrCoeff (n t : ℕ) (b : ℂ) (k : ℕ) : ℂ :=
  ((1 + b) ^ k / (1 + b) ^ p1 n t) *
    ∑ q ∈ Finset.Icc (n - (t + 1) * (p1 n t - k) + 1) (p1 n t - k),
      b ^ q * (((p1 n t - k).choose q : ℕ) : ℂ) * ((1 / (n : ℂ)) *
        ((q : ℂ) - ((n : ℂ) - ((t + 1 : ℕ) : ℂ) * ((p1 n t - k : ℕ) : ℂ))))

private noncomputable def outlierErr (n t : ℕ) (b y : ℂ) : ℂ :=
  let u := y / (1 + y)
  let corr := if p2 n t + 1 ≤ p1 n t ∧ n + 1 ≤ (t + 2) * p1 n t then
    ∑ k ∈ Finset.range (p1 n t - p2 n t), corrErrCoeff n t b k * u ^ (p1 n t + 1 - k)
  else 0
  y * u ^ (p1 n t + 1) -
    gammaParam n t b * y * (((p1 n t + 1 : ℕ) : ℂ) + y) * u ^ (p1 n t + 1) - corr

private lemma eigenEqRational_at_outlier {n t : ℕ} {b δ y : ℂ}
    (hb : 1 + b ≠ 0) (hy : y ≠ 0) (hy1 : 1 + y ≠ 0) :
    (y / (1 + y)) ^ (p1 n t + 1) * eigenEqRational n t b δ ((1 + b) * (1 + y⁻¹)) =
      (1 + b) / ((n : ℂ) * δ) - y + gammaParam n t b * y ^ 2 + outlierErr n t b y := by
  set u := y / (1 + y)
  have hw_eq : (1 + b) * (1 + y⁻¹) / (1 + b) = 1 + y⁻¹ := mul_div_cancel_left₀ _ hb
  have huw : u * (1 + y⁻¹) = 1 := by simp only [u]; field_simp [hy, hy1]; ring
  have hupow : u ^ (p1 n t + 1) * (1 + y⁻¹) ^ (p1 n t + 1) = 1 := by
    rw [← mul_pow, huw, one_pow]
  have hinv1w : (1 - (1 + y⁻¹))⁻¹ = -y := by
    rw [show (1 : ℂ) - (1 + y⁻¹) = -y⁻¹ by ring, inv_neg, inv_inv]
  have hcorr : u ^ (p1 n t + 1) * (eigenEqCorrection n t b ((1 + b) * (1 + y⁻¹)) /
      (1 + b) ^ p1 n t) =
      if p2 n t + 1 ≤ p1 n t ∧ n + 1 ≤ (t + 2) * p1 n t then
        ∑ k ∈ Finset.range (p1 n t - p2 n t), corrErrCoeff n t b k * u ^ (p1 n t + 1 - k)
      else 0 := by
    rw [eigenEqCorrection_def]
    split_ifs with hcond
    · rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkle : k ≤ p1 n t := by
        have := Finset.mem_range.mp hk; have := p2_le_p1 n t; omega
      have hpow : u ^ (p1 n t + 1) * (1 + y⁻¹) ^ k = u ^ (p1 n t + 1 - k) := by
        calc u ^ (p1 n t + 1) * (1 + y⁻¹) ^ k
            = u ^ ((p1 n t + 1 - k) + k) * (1 + y⁻¹) ^ k := by congr 2; omega
          _ = u ^ (p1 n t + 1 - k) * (u * (1 + y⁻¹)) ^ k := by rw [pow_add, mul_assoc, mul_pow]
          _ = u ^ (p1 n t + 1 - k) := by rw [huw, one_pow, mul_one]
      simp only [corrErrCoeff, mul_pow]
      set S : ℂ := ∑ q ∈ Finset.Icc (n - (t + 1) * (p1 n t - k) + 1) (p1 n t - k),
        b ^ q * (((p1 n t - k).choose q : ℕ) : ℂ) * ((1 / (n : ℂ)) *
          ((q : ℂ) - ((n : ℂ) - ((t + 1 : ℕ) : ℂ) * ((p1 n t - k : ℕ) : ℂ))))
      calc u ^ (p1 n t + 1) * ((1 + b) ^ k * (1 + y⁻¹) ^ k * S / (1 + b) ^ p1 n t)
          = ((1 + b) ^ k / (1 + b) ^ p1 n t) * S * (u ^ (p1 n t + 1) * (1 + y⁻¹) ^ k) := by ring
        _ = ((1 + b) ^ k / (1 + b) ^ p1 n t) * S * u ^ (p1 n t + 1 - k) := by rw [hpow]
    · simp
  rw [eigenEqRational_def, hw_eq, mul_sub, hcorr]
  simp only [outlierErr, gammaParam, u, div_eq_mul_inv, one_mul, hinv1w] at hupow ⊢
  linear_combination
    ((1 + b) * ((n : ℂ) * δ)⁻¹ - y + (((t + 1 : ℕ) : ℂ) * (n : ℂ)⁻¹ +
      b * ((1 + b) * (n : ℂ))⁻¹) * y ^ 2) * hupow

private lemma norm_pow_sub_pow_le {a c : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (ha : ‖a‖ ≤ ρ) (hc : ‖c‖ ≤ ρ) :
    ∀ k : ℕ, 1 ≤ k → ‖a ^ k - c ^ k‖ ≤ (k : ℝ) * ρ ^ (k - 1) * ‖a - c‖ := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k' =>
      rw [show a ^ (k' + 2) - c ^ (k' + 2) =
        a ^ (k' + 1) * (a - c) + (a ^ (k' + 1) - c ^ (k' + 1)) * c by ring]
      have h1 : ‖a ^ (k' + 1) * (a - c)‖ ≤ ρ ^ (k' + 1) * ‖a - c‖ := by
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg a) ha _) (norm_nonneg _)
      have h2 : ‖(a ^ (k' + 1) - c ^ (k' + 1)) * c‖ ≤
          ((k' + 1 : ℕ) : ℝ) * ρ ^ (k' + 1) * ‖a - c‖ := by
        rw [norm_mul]
        calc _ ≤ (((k' + 1 : ℕ) : ℝ) * ρ ^ k' * ‖a - c‖) * ρ :=
              mul_le_mul (ih (by omega)) hc (norm_nonneg c) (by positivity)
          _ = ((k' + 1 : ℕ) : ℝ) * ρ ^ (k' + 1) * ‖a - c‖ := by rw [pow_succ]; ring
      refine (norm_add_le _ _).trans ?_
      have hcast : ((k' + 2 : ℕ) : ℝ) = ((k' + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      simp only [Nat.add_sub_cancel, hcast]; linarith

private lemma outlierErr_bounds {n t : ℕ} (hn : 2 ≤ n) (ht : t ≤ n - 2) (b : ℂ) :
    ∃ C ≥ 0, ∃ L ≥ 0,
      (∀ y : ℂ, ‖y‖ ≤ 1 / 4 → ‖outlierErr n t b y‖ ≤ C * ‖y‖ ^ (p2 n t + 2)) ∧
      (∀ r : ℝ, 0 ≤ r → r ≤ 1 / 4 → ∀ y₁ y₂ : ℂ, ‖y₁‖ ≤ r → ‖y₂‖ ≤ r →
        ‖outlierErr n t b y₁ - outlierErr n t b y₂‖ ≤ L * r * ‖y₁ - y₂‖) := by
  have hp1 : 1 ≤ p1 n t := p1_pos hn ht
  have hp2 : p2 n t ≤ p1 n t := p2_le_p1 n t
  set γ := gammaParam n t b
  let C_corr : ℝ := ∑ k ∈ Finset.range (p1 n t - p2 n t),
    ‖corrErrCoeff n t b k‖ * (2 : ℝ) ^ (p1 n t + 1 - k)
  let L_corr : ℝ := ∑ k ∈ Finset.range (p1 n t - p2 n t),
    ‖corrErrCoeff n t b k‖ * (8 * ((p1 n t + 1 - k : ℕ) : ℝ))
  let C_main : ℝ := (1 + ‖γ‖ * (((p1 n t + 1 : ℕ) : ℝ) + 1)) * (2 : ℝ) ^ (p1 n t + 1)
  let L_main : ℝ := (2 + 8 * ((p1 n t + 1 : ℕ) : ℝ)) *
    (1 + ‖γ‖ * (((p1 n t + 1 : ℕ) : ℝ) + 1))
  refine ⟨C_main + C_corr, by positivity, L_main + L_corr, by positivity, ?_, ?_⟩
  · intro y hy
    have h1y : (1 / 2 : ℝ) ≤ ‖1 + y‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (-y); rw [sub_neg_eq_add, norm_one, norm_neg] at h
      linarith
    have hu : ‖y / (1 + y)‖ ≤ 2 * ‖y‖ := by
      rw [norm_div, div_le_iff₀ (by linarith)]; nlinarith [norm_nonneg y]
    have hmain : ‖y * (y / (1 + y)) ^ (p1 n t + 1) -
        γ * y * (((p1 n t + 1 : ℕ) : ℂ) + y) * (y / (1 + y)) ^ (p1 n t + 1)‖ ≤
        C_main * ‖y‖ ^ (p2 n t + 2) := by
      rw [show y * (y / (1 + y)) ^ (p1 n t + 1) -
          γ * y * (((p1 n t + 1 : ℕ) : ℂ) + y) * (y / (1 + y)) ^ (p1 n t + 1) =
          (1 - γ * (((p1 n t + 1 : ℕ) : ℂ) + y)) * (y * (y / (1 + y)) ^ (p1 n t + 1)) by ring,
        norm_mul, norm_mul, norm_pow]
      have hpre : ‖1 - γ * (((p1 n t + 1 : ℕ) : ℂ) + y)‖ ≤
          1 + ‖γ‖ * (((p1 n t + 1 : ℕ) : ℝ) + 1) := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one, norm_mul]
        have hadd : ‖((p1 n t + 1 : ℕ) : ℂ) + y‖ ≤ ((p1 n t + 1 : ℕ) : ℝ) + 1 :=
          (norm_add_le (((p1 n t + 1 : ℕ) : ℂ)) y).trans (by rw [Complex.norm_natCast]; linarith)
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hadd (norm_nonneg γ))
      have hpow : ‖y‖ * ‖y / (1 + y)‖ ^ (p1 n t + 1) ≤
          (2 : ℝ) ^ (p1 n t + 1) * ‖y‖ ^ (p2 n t + 2) := by
        calc _ ≤ ‖y‖ * (2 * ‖y‖) ^ (p1 n t + 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu _) (norm_nonneg y)
          _ = (2 : ℝ) ^ (p1 n t + 1) * ‖y‖ ^ (p1 n t + 2) := by rw [mul_pow, pow_succ']; ring
          _ ≤ (2 : ℝ) ^ (p1 n t + 1) * ‖y‖ ^ (p2 n t + 2) :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_of_le_one (norm_nonneg y) (by linarith) (by omega)) (by positivity)
      exact (mul_le_mul hpre hpow (by positivity) (by positivity)).trans_eq (by
        simp only [C_main]; ring)
    have hcorr : ‖if p2 n t + 1 ≤ p1 n t ∧ n + 1 ≤ (t + 2) * p1 n t then
        ∑ k ∈ Finset.range (p1 n t - p2 n t),
          corrErrCoeff n t b k * (y / (1 + y)) ^ (p1 n t + 1 - k)
        else 0‖ ≤ C_corr * ‖y‖ ^ (p2 n t + 2) := by
      split_ifs with hcond
      · rw [Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
        have hklt : k < p1 n t - p2 n t := Finset.mem_range.mp hk
        rw [norm_mul, norm_pow]
        calc _ ≤ ‖corrErrCoeff n t b k‖ * (2 * ‖y‖) ^ (p1 n t + 1 - k) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu _) (norm_nonneg _)
          _ = ‖corrErrCoeff n t b k‖ * (2 : ℝ) ^ (p1 n t + 1 - k) * ‖y‖ ^ (p1 n t + 1 - k) := by
              rw [mul_pow]; ring
          _ ≤ ‖corrErrCoeff n t b k‖ * (2 : ℝ) ^ (p1 n t + 1 - k) * ‖y‖ ^ (p2 n t + 2) :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_of_le_one (norm_nonneg y) (by linarith) (by omega)) (by positivity)
      · rw [norm_zero]; positivity
    simp only [outlierErr]; exact (norm_sub_le _ _).trans (by linarith)
  · intro r hr0 hr4 y₁ y₂ hy₁ hy₂
    set u₁ := y₁ / (1 + y₁); set u₂ := y₂ / (1 + y₂)
    have h1y : ∀ y : ℂ, ‖y‖ ≤ r → (1 / 2 : ℝ) ≤ ‖1 + y‖ ∧ ‖y / (1 + y)‖ ≤ 2 * r := fun y hy ↦ by
      have h1 : (1 / 2 : ℝ) ≤ ‖1 + y‖ := by
        have h := norm_sub_norm_le (1 : ℂ) (-y); rw [sub_neg_eq_add, norm_one, norm_neg] at h
        linarith
      exact ⟨h1, by rw [norm_div, div_le_iff₀ (by linarith)]; nlinarith [norm_nonneg y]⟩
    obtain ⟨h1y₁, hu₁⟩ := h1y y₁ hy₁; obtain ⟨h1y₂, hu₂⟩ := h1y y₂ hy₂
    have hu_diff : ‖u₁ - u₂‖ ≤ 4 * ‖y₁ - y₂‖ := by
      have hne1 : 1 + y₁ ≠ 0 := norm_pos_iff.mp (by linarith)
      have hne2 : 1 + y₂ ≠ 0 := norm_pos_iff.mp (by linarith)
      rw [show u₁ - u₂ = (y₁ - y₂) / ((1 + y₁) * (1 + y₂)) by
        simp only [u₁, u₂]; field_simp [hne1, hne2]; ring, norm_div, norm_mul,
        div_le_iff₀ (by positivity)]
      have hprod : 1 / 4 ≤ ‖1 + y₁‖ * ‖1 + y₂‖ := by nlinarith
      nlinarith [norm_nonneg (y₁ - y₂)]
    have hpow_lip : ∀ k : ℕ, 2 ≤ k → ‖u₁ ^ k - u₂ ^ k‖ ≤ 8 * (k : ℝ) * r * ‖y₁ - y₂‖ := by
      intro k hk
      have h2r : (2 * r) ^ (k - 1) ≤ 2 * r :=
        (pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)).trans_eq (pow_one _)
      calc ‖u₁ ^ k - u₂ ^ k‖
          ≤ (k : ℝ) * (2 * r) ^ (k - 1) * ‖u₁ - u₂‖ :=
            norm_pow_sub_pow_le (by linarith) hu₁ hu₂ k (by omega)
        _ ≤ (k : ℝ) * (2 * r) * (4 * ‖y₁ - y₂‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h2r (by positivity)) hu_diff
              (norm_nonneg _) (by positivity)
        _ = 8 * (k : ℝ) * r * ‖y₁ - y₂‖ := by ring
    have hu1_le : ‖u₁ ^ (p1 n t + 1)‖ ≤ r := by
      rw [norm_pow]
      calc ‖u₁‖ ^ (p1 n t + 1) ≤ (2 * r) ^ (p1 n t + 1) := pow_le_pow_left₀ (norm_nonneg _) hu₁ _
        _ ≤ (2 * r) ^ 2 := pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
        _ ≤ r := by nlinarith
    have hlip1 : ‖y₁ * u₁ ^ (p1 n t + 1) - y₂ * u₂ ^ (p1 n t + 1)‖ ≤
        (1 + 8 * ((p1 n t + 1 : ℕ) : ℝ)) * r * ‖y₁ - y₂‖ := by
      rw [show y₁ * u₁ ^ (p1 n t + 1) - y₂ * u₂ ^ (p1 n t + 1) =
        (y₁ - y₂) * u₁ ^ (p1 n t + 1) + y₂ * (u₁ ^ (p1 n t + 1) - u₂ ^ (p1 n t + 1)) by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have h1 : ‖y₁ - y₂‖ * ‖u₁ ^ (p1 n t + 1)‖ ≤ r * ‖y₁ - y₂‖ := by
        nlinarith [norm_nonneg (y₁ - y₂)]
      have h2 : ‖y₂‖ * ‖u₁ ^ (p1 n t + 1) - u₂ ^ (p1 n t + 1)‖ ≤
          8 * ((p1 n t + 1 : ℕ) : ℝ) * r * ‖y₁ - y₂‖ := by
        have h := mul_le_mul hy₂ (hpow_lip (p1 n t + 1) (by omega)) (norm_nonneg _) hr0
        nlinarith [mul_nonneg (show 0 ≤ 8 * ((p1 n t + 1 : ℕ) : ℝ) * r by positivity)
          (norm_nonneg (y₁ - y₂))]
      linarith
    have hlip2 : ‖y₁ ^ 2 * u₁ ^ (p1 n t + 1) - y₂ ^ 2 * u₂ ^ (p1 n t + 1)‖ ≤
        (2 + 8 * ((p1 n t + 1 : ℕ) : ℝ)) * r * ‖y₁ - y₂‖ := by
      rw [show y₁ ^ 2 * u₁ ^ (p1 n t + 1) - y₂ ^ 2 * u₂ ^ (p1 n t + 1) =
        (y₁ + y₂) * (y₁ - y₂) * u₁ ^ (p1 n t + 1) +
          y₂ ^ 2 * (u₁ ^ (p1 n t + 1) - u₂ ^ (p1 n t + 1)) by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, norm_pow y₂]
      have hy12 : ‖y₁ + y₂‖ ≤ 2 * r := (norm_add_le y₁ y₂).trans (by linarith)
      have h1 : ‖y₁ + y₂‖ * ‖y₁ - y₂‖ * ‖u₁ ^ (p1 n t + 1)‖ ≤ 2 * r * ‖y₁ - y₂‖ := by
        have hstep : ‖y₁ + y₂‖ * ‖u₁ ^ (p1 n t + 1)‖ ≤ 2 * r := by
          have := mul_le_mul hy12 hu1_le (norm_nonneg _) (by linarith)
          nlinarith
        nlinarith [norm_nonneg (y₁ - y₂)]
      have h2 : ‖y₂‖ ^ 2 * ‖u₁ ^ (p1 n t + 1) - u₂ ^ (p1 n t + 1)‖ ≤
          8 * ((p1 n t + 1 : ℕ) : ℝ) * r * ‖y₁ - y₂‖ := by
        have hstep := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hy₂ 2)
          (hpow_lip (p1 n t + 1) (by omega)) (norm_nonneg _) (by positivity)
        have hr2 : r ^ 2 ≤ 1 := by nlinarith
        have hnn : 0 ≤ 8 * ((p1 n t + 1 : ℕ) : ℝ) * r * ‖y₁ - y₂‖ := by positivity
        nlinarith
      linarith
    have hcorr_lip : ‖(if p2 n t + 1 ≤ p1 n t ∧ n + 1 ≤ (t + 2) * p1 n t then
          ∑ k ∈ Finset.range (p1 n t - p2 n t), corrErrCoeff n t b k * u₁ ^ (p1 n t + 1 - k)
          else 0) -
        (if p2 n t + 1 ≤ p1 n t ∧ n + 1 ≤ (t + 2) * p1 n t then
          ∑ k ∈ Finset.range (p1 n t - p2 n t), corrErrCoeff n t b k * u₂ ^ (p1 n t + 1 - k)
          else 0)‖ ≤ L_corr * r * ‖y₁ - y₂‖ := by
      split_ifs with hcond
      · rw [← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
        have hklt : k < p1 n t - p2 n t := Finset.mem_range.mp hk
        rw [← mul_sub, norm_mul]
        calc _ ≤ ‖corrErrCoeff n t b k‖ * (8 * ((p1 n t + 1 - k : ℕ) : ℝ) * r * ‖y₁ - y₂‖) :=
              mul_le_mul_of_nonneg_left (hpow_lip _ (by omega)) (norm_nonneg _)
          _ = _ := by ring
      · rw [sub_self, norm_zero]; positivity
    let A : ℂ := 1 - γ * ((p1 n t + 1 : ℕ) : ℂ)
    have hA : ‖A‖ ≤ 1 + ‖γ‖ * ((p1 n t + 1 : ℕ) : ℝ) :=
      (norm_sub_le _ _).trans (by rw [norm_one, norm_mul, Complex.norm_natCast])
    have hdiff_eq : outlierErr n t b y₁ - outlierErr n t b y₂ =
        A * (y₁ * u₁ ^ (p1 n t + 1) - y₂ * u₂ ^ (p1 n t + 1)) -
        γ * (y₁ ^ 2 * u₁ ^ (p1 n t + 1) - y₂ ^ 2 * u₂ ^ (p1 n t + 1)) -
        ((if p2 n t + 1 ≤ p1 n t ∧ n + 1 ≤ (t + 2) * p1 n t then
          ∑ k ∈ Finset.range (p1 n t - p2 n t), corrErrCoeff n t b k * u₁ ^ (p1 n t + 1 - k)
          else 0) -
        (if p2 n t + 1 ≤ p1 n t ∧ n + 1 ≤ (t + 2) * p1 n t then
          ∑ k ∈ Finset.range (p1 n t - p2 n t), corrErrCoeff n t b k * u₂ ^ (p1 n t + 1 - k)
          else 0)) := by simp only [outlierErr, A, u₁, u₂]; ring
    rw [hdiff_eq]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) hcorr_lip).trans ?_)
    rw [norm_mul, norm_mul]
    have hlip1' : ‖y₁ * u₁ ^ (p1 n t + 1) - y₂ * u₂ ^ (p1 n t + 1)‖ ≤
        (2 + 8 * ((p1 n t + 1 : ℕ) : ℝ)) * r * ‖y₁ - y₂‖ :=
      hlip1.trans (by
        have : 0 ≤ r * ‖y₁ - y₂‖ := by positivity
        nlinarith)
    have hm1 := mul_le_mul hA hlip1' (norm_nonneg _) (by positivity)
    have hm2 := mul_le_mul_of_nonneg_left hlip2 (norm_nonneg γ)
    have hsum : (1 + ‖γ‖ * ((p1 n t + 1 : ℕ) : ℝ)) *
        ((2 + 8 * ((p1 n t + 1 : ℕ) : ℝ)) * r * ‖y₁ - y₂‖) +
        ‖γ‖ * ((2 + 8 * ((p1 n t + 1 : ℕ) : ℝ)) * r * ‖y₁ - y₂‖) =
        L_main * r * ‖y₁ - y₂‖ := by simp only [L_main]; ring
    linarith

private lemma exists_outlier_fixedPoint {n t : ℕ} (hn : 2 ≤ n) (ht : t ≤ n - 2) (b : ℂ) :
    ∃ K ≥ 0, ∃ η₀ > 0, ∀ η : ℂ, 0 < ‖η‖ → ‖η‖ ≤ η₀ →
      ∃ y : ℂ, y = η + gammaParam n t b * y ^ 2 + outlierErr n t b y ∧
        ‖y - catSum (gammaParam n t b) η (p2 n t)‖ ≤ K * ‖η‖ ^ (p2 n t + 2) ∧
        ‖η‖ / 4 ≤ ‖y‖ ∧ ‖y‖ ≤ 3 * ‖η‖ ∧ ‖y‖ ≤ 1 / 4 := by
  set m := p2 n t; set γ := gammaParam n t b
  obtain ⟨C_q, hC_q, hquad⟩ := norm_catSum_sub_mul_sq_le γ m
  obtain ⟨η₁, hη₁, hcat_bd⟩ := norm_catSum_bounds γ m
  obtain ⟨C_e, hC_e, L_e, hL_e, herr_bd, herr_lip⟩ := outlierErr_bounds hn ht b
  let C₁ : ℝ := C_q + C_e * (2 : ℝ) ^ (m + 2)
  let K : ℝ := 2 * C₁
  let M_lip : ℝ := 2 * ‖γ‖ + L_e
  let η₀ : ℝ :=
    min (min 1 η₁) (min (min (1 / 12) (1 / (6 * (M_lip + 1)))) (1 / (4 * (K + 1))))
  refine ⟨K, by positivity, η₀, by positivity, fun η hηpos hηle ↦ ?_⟩
  have hη1 : ‖η‖ ≤ 1 := hηle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hη_bd := hcat_bd η (hηle.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hη12 : ‖η‖ ≤ 1 / 12 :=
    hηle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hηM : 3 * ‖η‖ * M_lip ≤ 1 / 2 := by
    have h1 := (le_div_iff₀ (show (0 : ℝ) < 6 * (M_lip + 1) by positivity)).mp
      (hηle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
    nlinarith [norm_nonneg η]
  have hηK : K * ‖η‖ ^ (m + 2) ≤ ‖η‖ / 4 := by
    have h1 := (le_div_iff₀ (show (0 : ℝ) < 4 * (K + 1) by positivity)).mp
      (hηle.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hpow : ‖η‖ ^ (m + 2) ≤ ‖η‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg η) hη1 (by omega)
    have hK0 : 0 ≤ K := by positivity
    have h2 : K * ‖η‖ ^ (m + 2) ≤ K * ‖η‖ ^ 2 := mul_le_mul_of_nonneg_left hpow hK0
    nlinarith [norm_nonneg η, sq_nonneg ‖η‖]
  let y₀ := catSum γ η m; let R : ℝ := K * ‖η‖ ^ (m + 2); let B := Metric.closedBall y₀ R
  let Φ : ℂ → ℂ := fun y ↦ η + γ * y ^ 2 + outlierErr n t b y
  have hB_norm : ∀ y ∈ B, ‖y‖ ≤ 3 * ‖η‖ := fun y hy ↦ by
    have hd : ‖y - y₀‖ ≤ R := by simpa [B, Metric.mem_closedBall, dist_eq_norm] using hy
    have htri := norm_add_le (y - y₀) y₀; rw [sub_add_cancel] at htri; linarith [hη_bd.2]
  have hΦ_lip : ∀ y₁ ∈ B, ∀ y₂ ∈ B, ‖Φ y₁ - Φ y₂‖ ≤ (1 / 2 : ℝ) * ‖y₁ - y₂‖ := by
    intro y₁ hy₁ y₂ hy₂
    have h1 := hB_norm y₁ hy₁; have h2 := hB_norm y₂ hy₂
    rw [show Φ y₁ - Φ y₂ = γ * ((y₁ + y₂) * (y₁ - y₂)) +
      (outlierErr n t b y₁ - outlierErr n t b y₂) by simp only [Φ]; ring]
    refine (norm_add_le _ _).trans ?_
    have hg : ‖γ * ((y₁ + y₂) * (y₁ - y₂))‖ ≤ 2 * ‖γ‖ * (3 * ‖η‖) * ‖y₁ - y₂‖ := by
      rw [norm_mul, norm_mul]
      have hadd : ‖y₁ + y₂‖ ≤ 6 * ‖η‖ := (norm_add_le y₁ y₂).trans (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left hadd (norm_nonneg γ), norm_nonneg (y₁ - y₂)]
    have he := herr_lip (3 * ‖η‖) (by positivity) (by linarith) y₁ y₂ h1 h2
    have hsum : 2 * ‖γ‖ * (3 * ‖η‖) + L_e * (3 * ‖η‖) = 3 * ‖η‖ * M_lip := by
      simp only [M_lip]; ring
    nlinarith [norm_nonneg (y₁ - y₂)]
  have hΦ_y0 : ‖Φ y₀ - y₀‖ ≤ C₁ * ‖η‖ ^ (m + 2) := by
    rw [show Φ y₀ - y₀ = -(y₀ - γ * y₀ ^ 2 - η) + outlierErr n t b y₀ by simp only [Φ]; ring]
    refine (norm_add_le _ _).trans ?_; rw [norm_neg]
    have hq := hquad η hη1
    have he : ‖outlierErr n t b y₀‖ ≤ C_e * (2 : ℝ) ^ (m + 2) * ‖η‖ ^ (m + 2) :=
      (herr_bd y₀ (by linarith [hη_bd.2])).trans (by
        calc C_e * ‖y₀‖ ^ (m + 2) ≤ C_e * (2 * ‖η‖) ^ (m + 2) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hη_bd.2 _) hC_e
          _ = C_e * (2 : ℝ) ^ (m + 2) * ‖η‖ ^ (m + 2) := by rw [mul_pow]; ring)
    simp only [C₁]; linarith
  have hMaps : Set.MapsTo Φ B B := fun y hy ↦ by
    have hy0 : y₀ ∈ B := Metric.mem_closedBall_self (by positivity)
    have hd : ‖y - y₀‖ ≤ R := by simpa [B, Metric.mem_closedBall, dist_eq_norm] using hy
    simp only [B, Metric.mem_closedBall, dist_eq_norm]
    calc ‖Φ y - y₀‖ ≤ ‖Φ y - Φ y₀‖ + ‖Φ y₀ - y₀‖ := by
          simpa using norm_add_le (Φ y - Φ y₀) (Φ y₀ - y₀)
      _ ≤ (1 / 2) * ‖y - y₀‖ + C₁ * ‖η‖ ^ (m + 2) := add_le_add (hΦ_lip y hy y₀ hy0) hΦ_y0
      _ ≤ R := by simp only [R, K]; linarith
  have hContr : ContractingWith (1 / 2 : NNReal) (hMaps.restrict Φ B B) :=
    ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp only [Subtype.dist_eq, dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
      exact hΦ_lip x.1 x.2 y.1 y.2⟩
  obtain ⟨y, hyB, hyFix, _, _⟩ := hContr.exists_fixedPoint' Metric.isClosed_closedBall.isComplete
    hMaps (Metric.mem_closedBall_self (by positivity)) (edist_ne_top y₀ (Φ y₀))
  have hd : ‖y - y₀‖ ≤ R := by simpa [B, Metric.mem_closedBall, dist_eq_norm] using hyB
  have hlo : ‖η‖ / 4 ≤ ‖y‖ := by
    have htri := norm_sub_norm_le y₀ y; rw [norm_sub_rev] at htri; linarith [hη_bd.1]
  exact ⟨y, hyFix.symm, hd, hlo, hB_norm y hyB, by linarith [hB_norm y hyB]⟩

/-- **Proposition 2.3 (`thm:ev2`, `eq:large_evG`)**: For $n \ge 2$, $t \le n - 2$, and
$1 + b \ne 0$, there is an outlier eigenvalue $\lambda_1(\delta)$ of $S^{(b)}(t, \delta J)$ whose
modulus tends to $\infty$ as $|n \delta| \to \infty$, matching the truncated Catalan expansion up
to $O((n \delta)^{-p_1(t)})$ when $p_1(t) = p_2(t)$ and $O((n \delta)^{-p_2(t)})$ when
$p_1(t) \ge p_2(t) + 1$. -/
theorem proposition_outlier_eigenvalue_catalan {n t : ℕ} (hn : 2 ≤ n) (ht : t ≤ n - 2)
    {b : ℂ} (hb : 1 + b ≠ 0) :
    ∃ lam1 : ℂ → ℂ,
      (∀ᶠ δ in Filter.comap norm Filter.atTop,
        lam1 δ ∈ spectrum ℂ (dynMat n t b δ) ∧ lam1 δ ≠ 0) ∧
      Filter.Tendsto (fun δ : ℂ ↦ ‖lam1 δ‖) (Filter.comap norm Filter.atTop) Filter.atTop ∧
      (p1 n t = p2 n t →
        (fun δ : ℂ ↦ lam1 δ - outlierCatalanApprox n t b δ) =O[Filter.comap norm Filter.atTop]
          fun δ : ℂ ↦ ((n : ℂ) * δ) ^ (-(p1 n t : ℤ))) ∧
      (p2 n t + 1 ≤ p1 n t →
        (fun δ : ℂ ↦ lam1 δ - outlierCatalanApprox n t b δ) =O[Filter.comap norm Filter.atTop]
          fun δ : ℂ ↦ ((n : ℂ) * δ) ^ (-(p2 n t : ℤ))) := by
  set m := p2 n t; set γ := gammaParam n t b
  obtain ⟨K, hK, ηf, hηf, hex_y⟩ := exists_outlier_fixedPoint hn ht b
  obtain ⟨η₁, hη₁, hcat_bd⟩ := norm_catSum_bounds γ m
  obtain ⟨C_r, hC_r, η₂, hη₂, hinv_bd⟩ := norm_catSum_inv_sub_recip_le γ (p2_le_p1 n t)
  let η₀ : ℝ := min ηf (min η₁ η₂)
  have hη₀ : 0 < η₀ := by positivity
  let ηof : ℂ → ℂ := fun δ ↦ (1 + b) / ((n : ℂ) * δ)
  let lam1 : ℂ → ℂ := fun δ ↦
    if h : 0 < ‖ηof δ‖ ∧ ‖ηof δ‖ ≤ ηf then
      (1 + b) * (1 + (Classical.choose (hex_y (ηof δ) h.1 h.2))⁻¹)
    else 0
  have hlarge : ∀ᶠ δ : ℂ in Filter.comap norm Filter.atTop, 0 < ‖ηof δ‖ ∧ ‖ηof δ‖ ≤ η₀ := by
    rw [Filter.eventually_comap]
    refine Filter.eventually_atTop.mpr ⟨max 1 (‖1 + b‖ / ((n : ℝ) * η₀)), fun r hr δ hδr ↦ ?_⟩
    subst hδr
    have hδpos : 0 < ‖δ‖ := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hr)
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hη_eq : ‖ηof δ‖ = ‖1 + b‖ / ((n : ℝ) * ‖δ‖) := by
      simp only [ηof, norm_div, norm_mul, Complex.norm_natCast]
    rw [hη_eq]
    refine ⟨div_pos (norm_pos_iff.mpr hb) (mul_pos hnpos hδpos),
      (div_le_iff₀ (mul_pos hnpos hδpos)).mpr ?_⟩
    have hmul := (div_le_iff₀ (mul_pos hnpos hη₀)).mp ((le_max_right _ _).trans hr)
    linarith
  have hδne : ∀ {δ : ℂ}, 0 < ‖ηof δ‖ → δ ≠ 0 := fun h h0 ↦ by
    simp only [ηof, h0, mul_zero, div_zero, norm_zero, lt_self_iff_false] at h
  have hspec : ∀ᶠ δ in Filter.comap norm Filter.atTop,
      lam1 δ ∈ spectrum ℂ (dynMat n t b δ) ∧ lam1 δ ≠ 0 := by
    filter_upwards [hlarge] with δ h
    have hf : 0 < ‖ηof δ‖ ∧ ‖ηof δ‖ ≤ ηf := ⟨h.1, h.2.trans (min_le_left _ _)⟩
    set y := Classical.choose (hex_y (ηof δ) hf.1 hf.2)
    have hy := Classical.choose_spec (hex_y (ηof δ) hf.1 hf.2)
    have hy0 : y ≠ 0 := norm_pos_iff.mp (by linarith [hy.2.2.1, hf.1])
    have hy1 : 1 + y ≠ 0 := norm_pos_iff.mp <| by
      have ht1 := norm_sub_norm_le (1 : ℂ) (-y); rw [sub_neg_eq_add, norm_one, norm_neg] at ht1
      linarith [hy.2.2.2.2]
    have hlam_eq : lam1 δ = (1 + b) * (1 + y⁻¹) := by dsimp only [lam1]; split_ifs; rfl
    have hlam0 : lam1 δ ≠ 0 := by
      rw [hlam_eq]; refine mul_ne_zero hb fun h0 ↦ hy1 ?_
      have h1 : y * (1 + y⁻¹) = 0 := by rw [h0, mul_zero]
      rw [mul_add, mul_one, mul_inv_cancel₀ hy0] at h1; linear_combination h1
    have hlam_ne : lam1 δ ≠ 1 + b := by
      rw [hlam_eq]; intro hEq
      exact inv_ne_zero hy0 (by linear_combination mul_left_cancel₀ hb (hEq.trans (mul_one _).symm))
    have hrat0 : eigenEqRational n t b δ (lam1 δ) = 0 := by
      have heq := eigenEqRational_at_outlier (n := n) (t := t) (δ := δ) hb hy0 hy1
      rw [← hlam_eq, show (1 + b) / ((n : ℂ) * δ) - y + γ * y ^ 2 + outlierErr n t b y = 0 by
        linear_combination -hy.1] at heq
      exact (mul_eq_zero.mp heq).resolve_left (pow_ne_zero _ (div_ne_zero hy0 hy1))
    exact ⟨(mem_spectrum_dynMat_iff_of_ne_zero (by omega) b δ hlam0).mpr
      ((eigenEqRational_eq_zero_iff (by omega) hb (hδne h.1) hlam_ne).mp hrat0), hlam0⟩
  have htendsto : Filter.Tendsto (fun δ : ℂ ↦ ‖lam1 δ‖)
      (Filter.comap norm Filter.atTop) Filter.atTop := by
    rw [Filter.tendsto_atTop]; intro M
    filter_upwards [hlarge, Filter.eventually_comap.mpr
      ((Filter.eventually_ge_atTop ((3 * (M + ‖1 + b‖)) / (n : ℝ))).mono fun _ hr _ hδr ↦
        hδr ▸ hr)] with δ h hδM
    have hf : 0 < ‖ηof δ‖ ∧ ‖ηof δ‖ ≤ ηf := ⟨h.1, h.2.trans (min_le_left _ _)⟩
    set y := Classical.choose (hex_y (ηof δ) hf.1 hf.2)
    have hy := Classical.choose_spec (hex_y (ηof δ) hf.1 hf.2)
    have hypos : 0 < ‖y‖ := by linarith [hy.2.2.1, hf.1]
    have hlam_eq : lam1 δ = (1 + b) * (1 + y⁻¹) := by dsimp only [lam1]; split_ifs; rfl
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hδpos : 0 < ‖δ‖ := norm_pos_iff.mpr (hδne h.1)
    have h1b : 0 < ‖1 + b‖ := norm_pos_iff.mpr hb
    have hinv : (n : ℝ) * ‖δ‖ / (3 * ‖1 + b‖) ≤ ‖y⁻¹‖ := by
      have hη_eq : ‖ηof δ‖ = ‖1 + b‖ / ((n : ℝ) * ‖δ‖) := by
        simp only [ηof, norm_div, norm_mul, Complex.norm_natCast]
      have h3 : ‖y‖ ≤ 3 * (‖1 + b‖ / ((n : ℝ) * ‖δ‖)) := hη_eq ▸ hy.2.2.2.1
      have hle' : ‖y‖ * ((n : ℝ) * ‖δ‖) ≤ 3 * ‖1 + b‖ := by
        have := mul_le_mul_of_nonneg_right h3 (mul_pos hnpos hδpos).le
        rw [mul_assoc, div_mul_cancel₀ _ (mul_pos hnpos hδpos).ne'] at this; linarith
      rw [norm_inv, div_le_iff₀ (by positivity)]
      calc (n : ℝ) * ‖δ‖ = (‖y‖ * ((n : ℝ) * ‖δ‖)) * ‖y‖⁻¹ := by field_simp [hypos.ne']
        _ ≤ (3 * ‖1 + b‖) * ‖y‖⁻¹ :=
            mul_le_mul_of_nonneg_right hle' (inv_nonneg.mpr hypos.le)
        _ = ‖y‖⁻¹ * (3 * ‖1 + b‖) := by ring
    have htri : ‖y⁻¹‖ - 1 ≤ ‖1 + y⁻¹‖ := by
      have h1 := norm_sub_norm_le y⁻¹ (-1 : ℂ)
      rw [sub_neg_eq_add, norm_neg, norm_one, add_comm] at h1; linarith
    have hM' : 3 * (M + ‖1 + b‖) ≤ (n : ℝ) * ‖δ‖ := by
      have := (div_le_iff₀ hnpos).mp hδM; linarith
    rw [hlam_eq, norm_mul]
    calc ‖1 + b‖ * ‖1 + y⁻¹‖ ≥ ‖1 + b‖ * ((n : ℝ) * ‖δ‖ / (3 * ‖1 + b‖) - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) h1b.le
      _ = (n : ℝ) * ‖δ‖ / 3 - ‖1 + b‖ := by field_simp [h1b.ne']
      _ ≥ M := by linarith
  have hbigO : (fun δ : ℂ ↦ lam1 δ - outlierCatalanApprox n t b δ)
      =O[Filter.comap norm Filter.atTop] fun δ : ℂ ↦ ((n : ℂ) * δ) ^ (-(m : ℤ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨‖1 + b‖ * (8 * K + C_r) * ‖1 + b‖ ^ m, ?_⟩
    filter_upwards [hlarge] with δ h
    have hf : 0 < ‖ηof δ‖ ∧ ‖ηof δ‖ ≤ ηf := ⟨h.1, h.2.trans (min_le_left _ _)⟩
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    set y := Classical.choose (hex_y (ηof δ) hf.1 hf.2)
    have hy := Classical.choose_spec (hex_y (ηof δ) hf.1 hf.2)
    have hy0 : y ≠ 0 := norm_pos_iff.mp (by linarith [hy.2.2.1, hf.1])
    have hcat_lo := (hcat_bd (ηof δ) (h.2.trans ((min_le_right _ _).trans (min_le_left _ _)))).1
    have hcat0 : catSum γ (ηof δ) m ≠ 0 := norm_pos_iff.mp (by linarith [h.1])
    have hlam_eq : lam1 δ = (1 + b) * (1 + y⁻¹) := by dsimp only [lam1]; split_ifs; rfl
    have hinvη : (1 + b) * (ηof δ)⁻¹ = (n : ℂ) * δ := by
      simp only [ηof]; field_simp [hb, hn0, hδne h.1]
    have hdiff : lam1 δ - outlierCatalanApprox n t b δ =
        (1 + b) * ((y⁻¹ - (catSum γ (ηof δ) m)⁻¹) +
          ((catSum γ (ηof δ) m)⁻¹ - ((ηof δ)⁻¹ - ∑ k ∈ Finset.range (p1 n t),
            ((catalan k : ℕ) : ℂ) * γ ^ (k + 1) * (ηof δ) ^ k))) := by
      rw [hlam_eq, outlierCatalanApprox_def]
      change (1 + b) * (1 + y⁻¹) - ((n : ℂ) * δ + (1 + b) -
        (1 + b) * ∑ k ∈ Finset.range (p1 n t),
          ((catalan k : ℕ) : ℂ) * γ ^ (k + 1) * (ηof δ) ^ k) = _
      rw [← hinvη]; ring
    have hinv_diff : ‖y⁻¹ - (catSum γ (ηof δ) m)⁻¹‖ ≤ 8 * K * ‖ηof δ‖ ^ m := by
      rw [show y⁻¹ - (catSum γ (ηof δ) m)⁻¹ =
        (catSum γ (ηof δ) m - y) / (y * catSum γ (ηof δ) m) by field_simp [hy0, hcat0],
        norm_div, norm_mul, norm_sub_rev]
      have hden : ‖ηof δ‖ ^ 2 / 8 ≤ ‖y‖ * ‖catSum γ (ηof δ) m‖ := by
        nlinarith [mul_le_mul hy.2.2.1 hcat_lo (show 0 ≤ ‖ηof δ‖ / 2 by linarith [h.1])
          (by linarith [h.1])]
      have hnum : ‖y - catSum γ (ηof δ) m‖ ≤ K * ‖ηof δ‖ ^ (m + 2) := hy.2.1
      have hden_pos : 0 < ‖ηof δ‖ ^ 2 / 8 := div_pos (pow_pos h.1 2) (by norm_num)
      refine (div_le_div₀ (by positivity) hnum hden_pos hden).trans_eq ?_
      rw [pow_add]; field_simp [h.1.ne']
    have hinv_cat := hinv_bd (ηof δ) h.1 (h.2.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hη_zpow : ‖ηof δ‖ ^ m = ‖1 + b‖ ^ m * ‖((n : ℂ) * δ) ^ (-(m : ℤ))‖ := by
      rw [norm_zpow, zpow_neg, zpow_natCast, ← inv_pow, ← mul_pow]
      simp only [ηof]; rw [norm_div, div_eq_mul_inv]
    rw [hdiff, norm_mul]
    calc ‖1 + b‖ * ‖(y⁻¹ - (catSum γ (ηof δ) m)⁻¹) + _‖
        ≤ ‖1 + b‖ * (8 * K * ‖ηof δ‖ ^ m + C_r * ‖ηof δ‖ ^ m) :=
          mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hinv_diff hinv_cat))
            (norm_nonneg _)
      _ = ‖1 + b‖ * (8 * K + C_r) * ‖1 + b‖ ^ m * ‖((n : ℂ) * δ) ^ (-(m : ℤ))‖ := by
          rw [hη_zpow]; ring
  exact ⟨lam1, hspec, htendsto, fun hp ↦ by simpa [m, hp] using hbigO, fun _ ↦ hbigO⟩

end Papers.arxiv_2411_06472
