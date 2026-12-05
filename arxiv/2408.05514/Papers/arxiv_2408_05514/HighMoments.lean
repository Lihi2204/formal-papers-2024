module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyao Wang and Miles E. Lopes, "Testing
   Elliptical Models in High Dimensions", arXiv:2408.05514, https://arxiv.org/abs/2408.05514.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2408_05514.Moments
public import Papers.arxiv_2408_05514.RowMoments
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance


/-!
# High-Order Moment Combinations and Fourth-Moment Lyapunov Bound

Formalizes Proposition B.2 (`eq:4terms`, `eq:3terms`, `eq:2terms`) and the fourth-moment Lyapunov
bound (`eq:lindeberg`) for the normalized row sums `rowW`.

## Main declarations

* `tendsto_combination_highMoments_four`, `tendsto_combination_highMoments_three`,
  `tendsto_combination_highMoments_two`: fourth-, third-, and second-order moment combinations
  (`prop:combinationofhighmoments`).
* `tendsto_rowW_fourth_moment_div_l4Pow`, `tendsto_rowW_lyapunov`: fourth-moment Lyapunov bound
  for `rowW` (`eq:lindeberg`).

## Source correspondence

Formalizes `eq:lindeberg`, `prop:combinationofhighmoments` (`eq:4terms`, `eq:3terms`, `eq:2terms`)
in `JASA_resubmit.tex` (`arXiv:2408.05514`).

## Formalization Notes

None in this module.
-/

public section
noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal Topology

namespace Papers.arxiv_2408_05514

/-! ### 3. High-Order Moment Combinations (`prop:combinationofhighmoments`) -/

section CombinationOfHighMoments

variable {n p : ℕ → ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
  {P : ∀ k, Measure (Ω k)} {S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
  {u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1}
  {ξ : ∀ k, Fin (n k) → Ω k → ℝ} {τ : ℝ}

private def coordMomentSum4 (P : ∀ k, Measure (Ω k))
    (S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ)
    (u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1)
    (ξ : ∀ k, Fin (n k) → Ω k → ℝ) (k : ℕ) (i : Fin (n k)) (k₁ k₂ k₃ k₄ : ℕ) : ℝ :=
  ∑ j₁ : Fin (p k), ∑ j₂ : Fin (p k), ∑ j₃ : Fin (p k), ∑ j₄ : Fin (p k),
    ∫ ω, obsVec S u ξ k i ω j₁ ^ k₁ * obsVec S u ξ k i ω j₂ ^ k₂ *
      obsVec S u ξ k i ω j₃ ^ k₃ * obsVec S u ξ k i ω j₄ ^ k₄ ∂P k

private lemma coordMomentSum4_swap12 (P : ∀ k, Measure (Ω k))
    (S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ)
    (u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1)
    (ξ : ∀ k, Fin (n k) → Ω k → ℝ) (k : ℕ) (i : Fin (n k)) (a b c d : ℕ) :
    coordMomentSum4 P S u ξ k i a b c d = coordMomentSum4 P S u ξ k i b a c d := by
  simp only [coordMomentSum4]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦
    Finset.sum_congr rfl fun j₃ _ ↦ Finset.sum_congr rfl fun j₄ _ ↦
      integral_congr_ae (Eventually.of_forall fun ω ↦ by ring)

private lemma coordMomentSum4_swap23 (P : ∀ k, Measure (Ω k))
    (S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ)
    (u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1)
    (ξ : ∀ k, Fin (n k) → Ω k → ℝ) (k : ℕ) (i : Fin (n k)) (a b c d : ℕ) :
    coordMomentSum4 P S u ξ k i a b c d = coordMomentSum4 P S u ξ k i a c b d := by
  simp only [coordMomentSum4]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₃ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦
    Finset.sum_congr rfl fun j₄ _ ↦ integral_congr_ae (Eventually.of_forall fun ω ↦ by ring)

private lemma coordMomentSum4_swap34 (P : ∀ k, Measure (Ω k))
    (S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ)
    (u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1)
    (ξ : ∀ k, Fin (n k) → Ω k → ℝ) (k : ℕ) (i : Fin (n k)) (a b c d : ℕ) :
    coordMomentSum4 P S u ξ k i a b c d = coordMomentSum4 P S u ξ k i a b d c := by
  simp only [coordMomentSum4]
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₄ _ ↦ Finset.sum_congr rfl fun j₃ _ ↦
    integral_congr_ae (Eventually.of_forall fun ω ↦ by ring)

private lemma coordMomentSum4_expand (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (_hdiag : ∀ j, S k j j = 1) (i : Fin (n k)) {k₁ k₂ k₃ k₄ : ℕ}
    (heven : Even (k₁ + k₂ + k₃ + k₄)) (hle : k₁ + k₂ + k₃ + k₄ ≤ 16)
    (hgc : gaussCoordSum (S k) k₁ k₂ k₃ k₄ = ∑ idx : Fin 20,
      (wickClassCoeffs k₁ k₂ k₃ k₄ idx : ℝ) * corrSumS (corrMatrix (S k)) idx) :
    coordMomentSum4 P S u ξ k i k₁ k₂ k₃ k₄ =
      ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) ((k₁ + k₂ + k₃ + k₄) / 2) *
        ∑ idx : Fin 20, (wickClassCoeffs k₁ k₂ k₃ k₄ idx : ℝ) *
          corrSumS (corrMatrix (S k)) idx := by
  rw [coordMomentSum4, sum_integral_obsVec_four_coord_prod h k i heven hle, hgc]

private lemma fin20_split_sum (f : Fin 20 → ℝ) :
    (∑ idx : Fin 20, f idx) = f 0 + f 17 +
      (∑ idx ∈ ({6, 7, 9, 10, 11, 12, 14, 16, 18, 19} : Finset (Fin 20)), f idx) +
      (∑ idx ∈ ({1, 2, 3, 4, 5, 8, 13, 15} : Finset (Fin 20)), f idx) := by
  let s1 : Finset (Fin 20) := {6, 7, 9, 10, 11, 12, 14, 16, 18, 19}
  let s2 : Finset (Fin 20) := {1, 2, 3, 4, 5, 8, 13, 15}
  have huniv : (Finset.univ : Finset (Fin 20)) = insert 0 (insert 17 (s1 ∪ s2)) := by decide
  have h0 : (0 : Fin 20) ∉ insert 17 (s1 ∪ s2) := by decide
  have h17 : (17 : Fin 20) ∉ s1 ∪ s2 := by decide
  have hdisj : Disjoint s1 s2 := by decide
  rw [huniv, Finset.sum_insert h0, Finset.sum_insert h17, Finset.sum_union hdisj]
  ring

private lemma tendsto_p2_l4_div_p_l4sq_le_one (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ) :
    (p k : ℝ) ^ 2 * matEntryL4Pow (corrMatrix (S k)) /
      ((p k : ℝ) * matEntryL4Pow (corrMatrix (S k)) ^ 2) ≤ 1 := by
  have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
  have hp_le := card_le_matEntryL4Pow_corrMatrix (S k)
  have hL4_pos : 0 < matEntryL4Pow (corrMatrix (S k)) := lt_of_lt_of_le hp_pos hp_le
  have heq : (p k : ℝ) ^ 2 * matEntryL4Pow (corrMatrix (S k)) /
      ((p k : ℝ) * matEntryL4Pow (corrMatrix (S k)) ^ 2) =
      (p k : ℝ) / matEntryL4Pow (corrMatrix (S k)) := by
    field_simp [hp_pos.ne', hL4_pos.ne']
  rw [heq]
  exact (div_le_one hL4_pos).mpr hp_le

private lemma p3_div_p_l4sq_le_one (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ) :
    (p k : ℝ) ^ 3 / ((p k : ℝ) * matEntryL4Pow (corrMatrix (S k)) ^ 2) ≤ 1 := by
  have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
  have hp_le := card_le_matEntryL4Pow_corrMatrix (S k)
  have hL4_pos : 0 < matEntryL4Pow (corrMatrix (S k)) := lt_of_lt_of_le hp_pos hp_le
  refine (div_le_one (by positivity)).mpr ?_
  calc (p k : ℝ) ^ 3 = (p k : ℝ) * (p k : ℝ) ^ 2 := by ring
    _ ≤ (p k : ℝ) * matEntryL4Pow (corrMatrix (S k)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp_pos.le hp_le 2) hp_pos.le

private lemma tendsto_case2_coeff_mul_corrSumS (h : IsEllipticalNullArray n p P S u ξ τ)
    {c : ℕ → ℝ} (hc : Tendsto (fun k ↦ (p k : ℝ) ^ (3 / 4 : ℝ) * c k) atTop (𝓝 0))
    {idx : Fin 20} (hidx : idx ∈ ({1, 2, 3, 4, 5, 8, 13, 15} : Finset (Fin 20))) :
    Tendsto (fun k ↦ c k * corrSumS (corrMatrix (S k)) idx /
      ((p k : ℝ) * matEntryL4Pow (corrMatrix (S k)) ^ 2)) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun k ↦ ?_) (by simpa only [norm_zero] using hc.norm)
  have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
  have hp1 : (1 : ℝ) ≤ p k := Nat.one_le_cast.mpr (h.p_pos k)
  have hL4_pos : 0 < matEntryL4Pow (corrMatrix (S k)) :=
    lt_of_lt_of_le hp_pos (card_le_matEntryL4Pow_corrMatrix (S k))
  have hden_pos : 0 < (p k : ℝ) * matEntryL4Pow (corrMatrix (S k)) ^ 2 := by positivity
  have hcase := abs_corrSumS_case2_le (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k) hidx
  have hrpow_le : (p k : ℝ) ^ (3 / 2 : ℝ) ≤ (p k : ℝ) ^ (7 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
  have hrpow_mul : (p k : ℝ) ^ (7 / 4 : ℝ) = (p k : ℝ) ^ (3 / 4 : ℝ) * (p k : ℝ) := by
    calc (p k : ℝ) ^ (7 / 4 : ℝ) = (p k : ℝ) ^ ((3 / 4 : ℝ) + 1) := by norm_num
      _ = (p k : ℝ) ^ (3 / 4 : ℝ) * (p k : ℝ) ^ (1 : ℝ) := Real.rpow_add hp_pos _ _
      _ = (p k : ℝ) ^ (3 / 4 : ℝ) * (p k : ℝ) := by rw [Real.rpow_one]
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hden_pos, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hp_pos _)]
  calc |c k| * |corrSumS (corrMatrix (S k)) idx| /
        ((p k : ℝ) * matEntryL4Pow (corrMatrix (S k)) ^ 2)
      ≤ |c k| * ((p k : ℝ) ^ (3 / 2 : ℝ) * matEntryL4Pow (corrMatrix (S k)) ^ 2) /
          ((p k : ℝ) * matEntryL4Pow (corrMatrix (S k)) ^ 2) := by gcongr
    _ = |c k| * ((p k : ℝ) ^ (3 / 2 : ℝ) / (p k : ℝ)) := by
        field_simp [hp_pos.ne', hL4_pos.ne']
    _ ≤ |c k| * ((p k : ℝ) ^ (7 / 4 : ℝ) / (p k : ℝ)) := by gcongr
    _ = (p k : ℝ) ^ (3 / 4 : ℝ) * |c k| := by
        rw [hrpow_mul, mul_div_cancel_right₀ _ hp_pos.ne', mul_comm]

private lemma tendsto_fin20_split_div_l4sq (h : IsEllipticalNullArray n p P S u ξ τ)
    (coeff : Fin 20 → ℕ → ℝ) (c17_lim : ℝ)
    (hc17 : Tendsto (fun k ↦ coeff 17 k - c17_lim) atTop (𝓝 0))
    (hc_lim : ∀ idx ∈ ({6, 7, 9, 10, 11, 12, 14, 16, 18, 19} : Finset (Fin 20)),
      ∃ L : ℝ, Tendsto (coeff idx) atTop (𝓝 L))
    (hc2 : ∀ idx ∈ ({1, 2, 3, 4, 5, 8, 13, 15} : Finset (Fin 20)),
      Tendsto (fun k ↦ (p k : ℝ) ^ (3 / 4 : ℝ) * coeff idx k) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ((∑ idx : Fin 20, coeff idx k * corrSumS (corrMatrix (S k)) idx) -
        (coeff 0 k * (p k : ℝ) ^ 4 + c17_lim * (p k : ℝ) ^ 2 * matEntryL4Pow (corrMatrix (S k)))) /
        ((p k : ℝ) * matEntryL4Pow (corrMatrix (S k)) ^ 2)) atTop (𝓝 0) := by
  have h17 : Tendsto (fun k ↦ (coeff 17 k - c17_lim) *
      ((p k : ℝ) ^ 2 * matEntryL4Pow (corrMatrix (S k))) /
      ((p k : ℝ) * matEntryL4Pow (corrMatrix (S k)) ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k ↦ ?_) (by simpa only [norm_zero] using hc17.norm)
    rw [Real.norm_eq_abs, mul_div_assoc, abs_mul,
      abs_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (matEntryL4Pow_nonneg _))
        (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))), Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (tendsto_p2_l4_div_p_l4sq_le_one h k)
  have hc1 : Tendsto (fun k ↦ (∑ idx ∈ ({6, 7, 9, 10, 11, 12, 14, 16, 18, 19} :
      Finset (Fin 20)), coeff idx k * corrSumS (corrMatrix (S k)) idx) /
      ((p k : ℝ) * matEntryL4Pow (corrMatrix (S k)) ^ 2)) atTop (𝓝 0) := by
    simp_rw [Finset.sum_div]
    refine tendsto_sum_zero_hm _ fun idx hidx ↦ ?_
    obtain ⟨L, hL⟩ := hc_lim idx hidx
    have hprod := hL.mul (tendsto_corrSumS_case1 h hidx)
    rw [mul_zero] at hprod
    simpa [mul_div_assoc] using hprod
  have hc2' : Tendsto (fun k ↦ (∑ idx ∈ ({1, 2, 3, 4, 5, 8, 13, 15} :
      Finset (Fin 20)), coeff idx k * corrSumS (corrMatrix (S k)) idx) /
      ((p k : ℝ) * matEntryL4Pow (corrMatrix (S k)) ^ 2)) atTop (𝓝 0) := by
    simp_rw [Finset.sum_div]
    exact tendsto_sum_zero_hm _ fun idx hidx ↦
      tendsto_case2_coeff_mul_corrSumS h (hc2 idx hidx) hidx
  have htot := (h17.add hc1).add hc2'
  rw [add_zero, add_zero] at htot
  refine htot.congr' (Eventually.of_forall fun k ↦ ?_)
  dsimp only
  rw [fin20_split_sum fun idx ↦
      coeff idx k * corrSumS (corrMatrix (S k)) idx,
    corrSumS_zero, corrSumS_seventeen]
  ring

private lemma sum_integral_coordY_four_eq (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (hdiag : ∀ j, S k j j = 1) (i : Fin (n k)) :
    (∑ j₁ : Fin (p k), ∑ j₂ : Fin (p k), ∑ j₃ : Fin (p k), ∑ j₄ : Fin (p k),
      ∫ ω, coordY S u ξ k i j₁ ω * coordY S u ξ k i j₂ ω *
        coordY S u ξ k i j₃ ω * coordY S u ξ k i j₄ ω ∂P k) =
      ∑ idx : Fin 20,
        ((1 / 81 : ℝ) * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 8 *
            (wickClassCoeffs 4 4 4 4 idx : ℝ) -
          (8 / 27 : ℝ) * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 7 *
            (wickClassCoeffs 4 4 4 2 idx : ℝ) +
          (24 / 9 : ℝ) * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 6 *
            (wickClassCoeffs 4 4 2 2 idx : ℝ) -
          (32 / 3 : ℝ) * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 5 *
            (wickClassCoeffs 4 2 2 2 idx : ℝ) +
          16 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4 *
            (wickClassCoeffs 2 2 2 2 idx : ℝ)) *
        corrSumS (corrMatrix (S k)) idx := by
  let p4 (j₁ j₂ j₃ j₄ : Fin (p k)) (k₁ k₂ k₃ k₄ : ℕ) (ω : Ω k) : ℝ :=
    obsVec S u ξ k i ω j₁ ^ k₁ * obsVec S u ξ k i ω j₂ ^ k₂ *
      obsVec S u ξ k i ω j₃ ^ k₃ * obsVec S u ξ k i ω j₄ ^ k₄
  have hp4 (j₁ j₂ j₃ j₄ : Fin (p k)) (k₁ k₂ k₃ k₄ : ℕ) (hk : k₁ + k₂ + k₃ + k₄ ≤ 16) :
      Integrable (p4 j₁ j₂ j₃ j₄ k₁ k₂ k₃ k₄) (P k) :=
    integrable_obsVec_four_coord_prod h k i j₁ j₂ j₃ j₄ hk
  have hint_term (j₁ j₂ j₃ j₄ : Fin (p k)) :
      ∫ ω, coordY S u ξ k i j₁ ω * coordY S u ξ k i j₂ ω *
        coordY S u ξ k i j₃ ω * coordY S u ξ k i j₄ ω ∂P k =
      (1 / 81 : ℝ) * ∫ ω, p4 j₁ j₂ j₃ j₄ 4 4 4 4 ω ∂P k -
      (2 / 27 : ℝ) * ((∫ ω, p4 j₁ j₂ j₃ j₄ 4 4 4 2 ω ∂P k) +
        (∫ ω, p4 j₁ j₂ j₃ j₄ 4 4 2 4 ω ∂P k) +
        (∫ ω, p4 j₁ j₂ j₃ j₄ 4 2 4 4 ω ∂P k) +
        (∫ ω, p4 j₁ j₂ j₃ j₄ 2 4 4 4 ω ∂P k)) +
      (4 / 9 : ℝ) * ((∫ ω, p4 j₁ j₂ j₃ j₄ 4 4 2 2 ω ∂P k) +
        (∫ ω, p4 j₁ j₂ j₃ j₄ 4 2 4 2 ω ∂P k) +
        (∫ ω, p4 j₁ j₂ j₃ j₄ 4 2 2 4 ω ∂P k) +
        (∫ ω, p4 j₁ j₂ j₃ j₄ 2 4 4 2 ω ∂P k) +
        (∫ ω, p4 j₁ j₂ j₃ j₄ 2 4 2 4 ω ∂P k) +
        (∫ ω, p4 j₁ j₂ j₃ j₄ 2 2 4 4 ω ∂P k)) -
      (8 / 3 : ℝ) * ((∫ ω, p4 j₁ j₂ j₃ j₄ 4 2 2 2 ω ∂P k) +
        (∫ ω, p4 j₁ j₂ j₃ j₄ 2 4 2 2 ω ∂P k) +
        (∫ ω, p4 j₁ j₂ j₃ j₄ 2 2 4 2 ω ∂P k) +
        (∫ ω, p4 j₁ j₂ j₃ j₄ 2 2 2 4 ω ∂P k)) +
      16 * ∫ ω, p4 j₁ j₂ j₃ j₄ 2 2 2 2 ω ∂P k := by
    have hpt : (fun ω ↦ coordY S u ξ k i j₁ ω * coordY S u ξ k i j₂ ω *
        coordY S u ξ k i j₃ ω * coordY S u ξ k i j₄ ω) = fun ω ↦
        (1 / 81 : ℝ) * p4 j₁ j₂ j₃ j₄ 4 4 4 4 ω -
        (2 / 27 : ℝ) * (p4 j₁ j₂ j₃ j₄ 4 4 4 2 ω + p4 j₁ j₂ j₃ j₄ 4 4 2 4 ω +
          p4 j₁ j₂ j₃ j₄ 4 2 4 4 ω + p4 j₁ j₂ j₃ j₄ 2 4 4 4 ω) +
        (4 / 9 : ℝ) * (p4 j₁ j₂ j₃ j₄ 4 4 2 2 ω + p4 j₁ j₂ j₃ j₄ 4 2 4 2 ω +
          p4 j₁ j₂ j₃ j₄ 4 2 2 4 ω + p4 j₁ j₂ j₃ j₄ 2 4 4 2 ω +
          p4 j₁ j₂ j₃ j₄ 2 4 2 4 ω + p4 j₁ j₂ j₃ j₄ 2 2 4 4 ω) -
        (8 / 3 : ℝ) * (p4 j₁ j₂ j₃ j₄ 4 2 2 2 ω + p4 j₁ j₂ j₃ j₄ 2 4 2 2 ω +
          p4 j₁ j₂ j₃ j₄ 2 2 4 2 ω + p4 j₁ j₂ j₃ j₄ 2 2 2 4 ω) +
        16 * p4 j₁ j₂ j₃ j₄ 2 2 2 2 ω := by
      ext ω; simp only [coordY_apply, p4]; ring
    have i4444 := hp4 j₁ j₂ j₃ j₄ 4 4 4 4 (by decide)
    have i4442 := hp4 j₁ j₂ j₃ j₄ 4 4 4 2 (by decide)
    have i4424 := hp4 j₁ j₂ j₃ j₄ 4 4 2 4 (by decide)
    have i4244 := hp4 j₁ j₂ j₃ j₄ 4 2 4 4 (by decide)
    have i2444 := hp4 j₁ j₂ j₃ j₄ 2 4 4 4 (by decide)
    have i4422 := hp4 j₁ j₂ j₃ j₄ 4 4 2 2 (by decide)
    have i4242 := hp4 j₁ j₂ j₃ j₄ 4 2 4 2 (by decide)
    have i4224 := hp4 j₁ j₂ j₃ j₄ 4 2 2 4 (by decide)
    have i2442 := hp4 j₁ j₂ j₃ j₄ 2 4 4 2 (by decide)
    have i2424 := hp4 j₁ j₂ j₃ j₄ 2 4 2 4 (by decide)
    have i2244 := hp4 j₁ j₂ j₃ j₄ 2 2 4 4 (by decide)
    have i4222 := hp4 j₁ j₂ j₃ j₄ 4 2 2 2 (by decide)
    have i2422 := hp4 j₁ j₂ j₃ j₄ 2 4 2 2 (by decide)
    have i2242 := hp4 j₁ j₂ j₃ j₄ 2 2 4 2 (by decide)
    have i2224 := hp4 j₁ j₂ j₃ j₄ 2 2 2 4 (by decide)
    have i2222 := hp4 j₁ j₂ j₃ j₄ 2 2 2 2 (by decide)
    have ia {f g : Ω k → ℝ} (hf : Integrable f (P k)) (hg : Integrable g (P k)) :
        ∫ ω, f ω + g ω ∂P k = ∫ ω, f ω ∂P k + ∫ ω, g ω ∂P k := integral_add hf hg
    have isub {f g : Ω k → ℝ} (hf : Integrable f (P k)) (hg : Integrable g (P k)) :
        ∫ ω, f ω - g ω ∂P k = ∫ ω, f ω ∂P k - ∫ ω, g ω ∂P k := integral_sub hf hg
    have h1 : Integrable (fun ω ↦ p4 j₁ j₂ j₃ j₄ 4 4 4 2 ω + p4 j₁ j₂ j₃ j₄ 4 4 2 4 ω +
        p4 j₁ j₂ j₃ j₄ 4 2 4 4 ω + p4 j₁ j₂ j₃ j₄ 2 4 4 4 ω) (P k) :=
      ((i4442.add i4424).add i4244).add i2444
    have h1_2 : Integrable (fun ω ↦ p4 j₁ j₂ j₃ j₄ 4 4 4 2 ω + p4 j₁ j₂ j₃ j₄ 4 4 2 4 ω +
        p4 j₁ j₂ j₃ j₄ 4 2 4 4 ω) (P k) := (i4442.add i4424).add i4244
    have h1_1 : Integrable (fun ω ↦ p4 j₁ j₂ j₃ j₄ 4 4 4 2 ω + p4 j₁ j₂ j₃ j₄ 4 4 2 4 ω)
        (P k) := i4442.add i4424
    have h2 : Integrable (fun ω ↦ p4 j₁ j₂ j₃ j₄ 4 4 2 2 ω + p4 j₁ j₂ j₃ j₄ 4 2 4 2 ω +
        p4 j₁ j₂ j₃ j₄ 4 2 2 4 ω + p4 j₁ j₂ j₃ j₄ 2 4 4 2 ω +
        p4 j₁ j₂ j₃ j₄ 2 4 2 4 ω + p4 j₁ j₂ j₃ j₄ 2 2 4 4 ω) (P k) :=
      ((((i4422.add i4242).add i4224).add i2442).add i2424).add i2244
    have h2_4 : Integrable (fun ω ↦ p4 j₁ j₂ j₃ j₄ 4 4 2 2 ω + p4 j₁ j₂ j₃ j₄ 4 2 4 2 ω +
        p4 j₁ j₂ j₃ j₄ 4 2 2 4 ω + p4 j₁ j₂ j₃ j₄ 2 4 4 2 ω +
        p4 j₁ j₂ j₃ j₄ 2 4 2 4 ω) (P k) :=
      (((i4422.add i4242).add i4224).add i2442).add i2424
    have h2_3 : Integrable (fun ω ↦ p4 j₁ j₂ j₃ j₄ 4 4 2 2 ω + p4 j₁ j₂ j₃ j₄ 4 2 4 2 ω +
        p4 j₁ j₂ j₃ j₄ 4 2 2 4 ω + p4 j₁ j₂ j₃ j₄ 2 4 4 2 ω) (P k) :=
      ((i4422.add i4242).add i4224).add i2442
    have h2_2 : Integrable (fun ω ↦ p4 j₁ j₂ j₃ j₄ 4 4 2 2 ω + p4 j₁ j₂ j₃ j₄ 4 2 4 2 ω +
        p4 j₁ j₂ j₃ j₄ 4 2 2 4 ω) (P k) := (i4422.add i4242).add i4224
    have h2_1 : Integrable (fun ω ↦ p4 j₁ j₂ j₃ j₄ 4 4 2 2 ω + p4 j₁ j₂ j₃ j₄ 4 2 4 2 ω)
        (P k) := i4422.add i4242
    have h3 : Integrable (fun ω ↦ p4 j₁ j₂ j₃ j₄ 4 2 2 2 ω + p4 j₁ j₂ j₃ j₄ 2 4 2 2 ω +
        p4 j₁ j₂ j₃ j₄ 2 2 4 2 ω + p4 j₁ j₂ j₃ j₄ 2 2 2 4 ω) (P k) :=
      ((i4222.add i2422).add i2242).add i2224
    have h3_2 : Integrable (fun ω ↦ p4 j₁ j₂ j₃ j₄ 4 2 2 2 ω + p4 j₁ j₂ j₃ j₄ 2 4 2 2 ω +
        p4 j₁ j₂ j₃ j₄ 2 2 4 2 ω) (P k) := (i4222.add i2422).add i2242
    have h3_1 : Integrable (fun ω ↦ p4 j₁ j₂ j₃ j₄ 4 2 2 2 ω + p4 j₁ j₂ j₃ j₄ 2 4 2 2 ω)
        (P k) := i4222.add i2422
    have hs1 : ∫ ω, (p4 j₁ j₂ j₃ j₄ 4 4 4 2 ω + p4 j₁ j₂ j₃ j₄ 4 4 2 4 ω +
        p4 j₁ j₂ j₃ j₄ 4 2 4 4 ω + p4 j₁ j₂ j₃ j₄ 2 4 4 4 ω) ∂P k =
        (∫ ω, p4 j₁ j₂ j₃ j₄ 4 4 4 2 ω ∂P k) + (∫ ω, p4 j₁ j₂ j₃ j₄ 4 4 2 4 ω ∂P k) +
        (∫ ω, p4 j₁ j₂ j₃ j₄ 4 2 4 4 ω ∂P k) + (∫ ω, p4 j₁ j₂ j₃ j₄ 2 4 4 4 ω ∂P k) := by
      rw [ia h1_2 i2444, ia h1_1 i4244, ia i4442 i4424]
    have hs2 : ∫ ω, (p4 j₁ j₂ j₃ j₄ 4 4 2 2 ω + p4 j₁ j₂ j₃ j₄ 4 2 4 2 ω +
        p4 j₁ j₂ j₃ j₄ 4 2 2 4 ω + p4 j₁ j₂ j₃ j₄ 2 4 4 2 ω +
        p4 j₁ j₂ j₃ j₄ 2 4 2 4 ω + p4 j₁ j₂ j₃ j₄ 2 2 4 4 ω) ∂P k =
        (∫ ω, p4 j₁ j₂ j₃ j₄ 4 4 2 2 ω ∂P k) + (∫ ω, p4 j₁ j₂ j₃ j₄ 4 2 4 2 ω ∂P k) +
        (∫ ω, p4 j₁ j₂ j₃ j₄ 4 2 2 4 ω ∂P k) + (∫ ω, p4 j₁ j₂ j₃ j₄ 2 4 4 2 ω ∂P k) +
        (∫ ω, p4 j₁ j₂ j₃ j₄ 2 4 2 4 ω ∂P k) + (∫ ω, p4 j₁ j₂ j₃ j₄ 2 2 4 4 ω ∂P k) := by
      rw [ia h2_4 i2244, ia h2_3 i2424, ia h2_2 i2442, ia h2_1 i4224, ia i4422 i4242]
    have hs3 : ∫ ω, (p4 j₁ j₂ j₃ j₄ 4 2 2 2 ω + p4 j₁ j₂ j₃ j₄ 2 4 2 2 ω +
        p4 j₁ j₂ j₃ j₄ 2 2 4 2 ω + p4 j₁ j₂ j₃ j₄ 2 2 2 4 ω) ∂P k =
        (∫ ω, p4 j₁ j₂ j₃ j₄ 4 2 2 2 ω ∂P k) + (∫ ω, p4 j₁ j₂ j₃ j₄ 2 4 2 2 ω ∂P k) +
        (∫ ω, p4 j₁ j₂ j₃ j₄ 2 2 4 2 ω ∂P k) + (∫ ω, p4 j₁ j₂ j₃ j₄ 2 2 2 4 ω ∂P k) := by
      rw [ia h3_2 i2224, ia h3_1 i2242, ia i4222 i2422]
    have h4444m : Integrable (fun ω ↦ (1 / 81 : ℝ) * p4 j₁ j₂ j₃ j₄ 4 4 4 4 ω) (P k) :=
      i4444.const_mul _
    have h1m : Integrable (fun ω ↦ (2 / 27 : ℝ) * (p4 j₁ j₂ j₃ j₄ 4 4 4 2 ω +
        p4 j₁ j₂ j₃ j₄ 4 4 2 4 ω + p4 j₁ j₂ j₃ j₄ 4 2 4 4 ω +
        p4 j₁ j₂ j₃ j₄ 2 4 4 4 ω)) (P k) := h1.const_mul _
    have h2m : Integrable (fun ω ↦ (4 / 9 : ℝ) * (p4 j₁ j₂ j₃ j₄ 4 4 2 2 ω +
        p4 j₁ j₂ j₃ j₄ 4 2 4 2 ω + p4 j₁ j₂ j₃ j₄ 4 2 2 4 ω +
        p4 j₁ j₂ j₃ j₄ 2 4 4 2 ω + p4 j₁ j₂ j₃ j₄ 2 4 2 4 ω +
        p4 j₁ j₂ j₃ j₄ 2 2 4 4 ω)) (P k) := h2.const_mul _
    have h3m : Integrable (fun ω ↦ (8 / 3 : ℝ) * (p4 j₁ j₂ j₃ j₄ 4 2 2 2 ω +
        p4 j₁ j₂ j₃ j₄ 2 4 2 2 ω + p4 j₁ j₂ j₃ j₄ 2 2 4 2 ω +
        p4 j₁ j₂ j₃ j₄ 2 2 2 4 ω)) (P k) := h3.const_mul _
    have h2222m : Integrable (fun ω ↦ (16 : ℝ) * p4 j₁ j₂ j₃ j₄ 2 2 2 2 ω) (P k) :=
      i2222.const_mul _
    have h5s : Integrable (fun ω ↦
        (1 / 81 : ℝ) * p4 j₁ j₂ j₃ j₄ 4 4 4 4 ω -
        (2 / 27 : ℝ) * (p4 j₁ j₂ j₃ j₄ 4 4 4 2 ω + p4 j₁ j₂ j₃ j₄ 4 4 2 4 ω +
          p4 j₁ j₂ j₃ j₄ 4 2 4 4 ω + p4 j₁ j₂ j₃ j₄ 2 4 4 4 ω)) (P k) := h4444m.sub h1m
    have h6s : Integrable (fun ω ↦
        (1 / 81 : ℝ) * p4 j₁ j₂ j₃ j₄ 4 4 4 4 ω -
        (2 / 27 : ℝ) * (p4 j₁ j₂ j₃ j₄ 4 4 4 2 ω + p4 j₁ j₂ j₃ j₄ 4 4 2 4 ω +
          p4 j₁ j₂ j₃ j₄ 4 2 4 4 ω + p4 j₁ j₂ j₃ j₄ 2 4 4 4 ω) +
        (4 / 9 : ℝ) * (p4 j₁ j₂ j₃ j₄ 4 4 2 2 ω + p4 j₁ j₂ j₃ j₄ 4 2 4 2 ω +
          p4 j₁ j₂ j₃ j₄ 4 2 2 4 ω + p4 j₁ j₂ j₃ j₄ 2 4 4 2 ω +
          p4 j₁ j₂ j₃ j₄ 2 4 2 4 ω + p4 j₁ j₂ j₃ j₄ 2 2 4 4 ω)) (P k) := h5s.add h2m
    have h7s : Integrable (fun ω ↦
        (1 / 81 : ℝ) * p4 j₁ j₂ j₃ j₄ 4 4 4 4 ω -
        (2 / 27 : ℝ) * (p4 j₁ j₂ j₃ j₄ 4 4 4 2 ω + p4 j₁ j₂ j₃ j₄ 4 4 2 4 ω +
          p4 j₁ j₂ j₃ j₄ 4 2 4 4 ω + p4 j₁ j₂ j₃ j₄ 2 4 4 4 ω) +
        (4 / 9 : ℝ) * (p4 j₁ j₂ j₃ j₄ 4 4 2 2 ω + p4 j₁ j₂ j₃ j₄ 4 2 4 2 ω +
          p4 j₁ j₂ j₃ j₄ 4 2 2 4 ω + p4 j₁ j₂ j₃ j₄ 2 4 4 2 ω +
          p4 j₁ j₂ j₃ j₄ 2 4 2 4 ω + p4 j₁ j₂ j₃ j₄ 2 2 4 4 ω) -
        (8 / 3 : ℝ) * (p4 j₁ j₂ j₃ j₄ 4 2 2 2 ω + p4 j₁ j₂ j₃ j₄ 2 4 2 2 ω +
          p4 j₁ j₂ j₃ j₄ 2 2 4 2 ω + p4 j₁ j₂ j₃ j₄ 2 2 2 4 ω)) (P k) := h6s.sub h3m
    rw [hpt, ia h7s h2222m, isub h6s h3m, ia h5s h2m, isub h4444m h1m,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, hs1, hs2, hs3]
  have hc_lhs : (∑ j₁ : Fin (p k), ∑ j₂ : Fin (p k), ∑ j₃ : Fin (p k), ∑ j₄ : Fin (p k),
      ∫ ω, coordY S u ξ k i j₁ ω * coordY S u ξ k i j₂ ω *
        coordY S u ξ k i j₃ ω * coordY S u ξ k i j₄ ω ∂P k) =
      (1 / 81 : ℝ) * coordMomentSum4 P S u ξ k i 4 4 4 4 -
        (2 / 27 : ℝ) * (coordMomentSum4 P S u ξ k i 4 4 4 2 +
          coordMomentSum4 P S u ξ k i 4 4 2 4 +
          coordMomentSum4 P S u ξ k i 4 2 4 4 +
          coordMomentSum4 P S u ξ k i 2 4 4 4) +
        (4 / 9 : ℝ) * (coordMomentSum4 P S u ξ k i 4 4 2 2 +
          coordMomentSum4 P S u ξ k i 4 2 4 2 +
          coordMomentSum4 P S u ξ k i 4 2 2 4 +
          coordMomentSum4 P S u ξ k i 2 4 4 2 +
          coordMomentSum4 P S u ξ k i 2 4 2 4 +
          coordMomentSum4 P S u ξ k i 2 2 4 4) -
        (8 / 3 : ℝ) * (coordMomentSum4 P S u ξ k i 4 2 2 2 +
          coordMomentSum4 P S u ξ k i 2 4 2 2 +
          coordMomentSum4 P S u ξ k i 2 2 4 2 +
          coordMomentSum4 P S u ξ k i 2 2 2 4) +
        16 * coordMomentSum4 P S u ξ k i 2 2 2 2 := by
    simp only [hint_term, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  have h1 : coordMomentSum4 P S u ξ k i 4 4 2 4 = coordMomentSum4 P S u ξ k i 4 4 4 2 :=
    coordMomentSum4_swap34 P S u ξ k i 4 4 2 4
  have h2 : coordMomentSum4 P S u ξ k i 4 2 4 4 = coordMomentSum4 P S u ξ k i 4 4 4 2 := by
    rw [coordMomentSum4_swap23, coordMomentSum4_swap34]
  have h3 : coordMomentSum4 P S u ξ k i 2 4 4 4 = coordMomentSum4 P S u ξ k i 4 4 4 2 := by
    rw [coordMomentSum4_swap12, coordMomentSum4_swap23, coordMomentSum4_swap34]
  have h4 : coordMomentSum4 P S u ξ k i 4 2 4 2 = coordMomentSum4 P S u ξ k i 4 4 2 2 :=
    coordMomentSum4_swap23 P S u ξ k i 4 2 4 2
  have h5 : coordMomentSum4 P S u ξ k i 4 2 2 4 = coordMomentSum4 P S u ξ k i 4 4 2 2 := by
    rw [coordMomentSum4_swap34, coordMomentSum4_swap23]
  have h6 : coordMomentSum4 P S u ξ k i 2 4 4 2 = coordMomentSum4 P S u ξ k i 4 4 2 2 :=
    (coordMomentSum4_swap12 P S u ξ k i 2 4 4 2).trans h4
  have h7 : coordMomentSum4 P S u ξ k i 2 4 2 4 = coordMomentSum4 P S u ξ k i 4 4 2 2 := by
    rw [coordMomentSum4_swap12, coordMomentSum4_swap34]; exact h4
  have h8 : coordMomentSum4 P S u ξ k i 2 2 4 4 = coordMomentSum4 P S u ξ k i 4 4 2 2 := by
    rw [coordMomentSum4_swap23, coordMomentSum4_swap12, coordMomentSum4_swap34,
      coordMomentSum4_swap23]
  have h9 : coordMomentSum4 P S u ξ k i 2 4 2 2 = coordMomentSum4 P S u ξ k i 4 2 2 2 :=
    coordMomentSum4_swap12 P S u ξ k i 2 4 2 2
  have h10 : coordMomentSum4 P S u ξ k i 2 2 4 2 = coordMomentSum4 P S u ξ k i 4 2 2 2 := by
    rw [coordMomentSum4_swap23, coordMomentSum4_swap12]
  have h11 : coordMomentSum4 P S u ξ k i 2 2 2 4 = coordMomentSum4 P S u ξ k i 4 2 2 2 := by
    rw [coordMomentSum4_swap34, coordMomentSum4_swap23, coordMomentSum4_swap12]
  have g4444 := coordMomentSum4_expand h k hdiag i (k₁ := 4) (k₂ := 4) (k₃ := 4) (k₄ := 4)
    (by decide) (by decide) (gaussCoordSum_4444 (h.sigma_posSemidef k) hdiag)
  have g4442 := coordMomentSum4_expand h k hdiag i (k₁ := 4) (k₂ := 4) (k₃ := 4) (k₄ := 2)
    (by decide) (by decide) (gaussCoordSum_4442 (h.sigma_posSemidef k) hdiag)
  have g4422 := coordMomentSum4_expand h k hdiag i (k₁ := 4) (k₂ := 4) (k₃ := 2) (k₄ := 2)
    (by decide) (by decide) (gaussCoordSum_4422 (h.sigma_posSemidef k) hdiag)
  have g4222 := coordMomentSum4_expand h k hdiag i (k₁ := 4) (k₂ := 2) (k₃ := 2) (k₄ := 2)
    (by decide) (by decide) (gaussCoordSum_4222 (h.sigma_posSemidef k) hdiag)
  have g2222 := coordMomentSum4_expand h k hdiag i (k₁ := 2) (k₂ := 2) (k₃ := 2) (k₄ := 2)
    (by decide) (by decide) (gaussCoordSum_2222 (h.sigma_posSemidef k) hdiag)
  dsimp only [Nat.reduceAdd, Nat.reduceDiv] at g4444 g4442 g4422 g4222 g2222
  rw [hc_lhs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, g4444, g4442, g4422, g4222, g2222]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  ring

/-- Fourth-order high-moment combination (`prop:combinationofhighmoments`, `eq:4terms`). -/
theorem tendsto_combination_highMoments_four (h : IsEllipticalNullArray n p P S u ξ τ)
    (hdiag : ∀ k j, S k j j = 1) :
    Tendsto (fun k ↦ ((∑ j₁ : Fin (p k), ∑ j₂ : Fin (p k), ∑ j₃ : Fin (p k),
        ∑ j₄ : Fin (p k), ∫ ω,
          coordY S u ξ k ⟨0, h.n_pos k⟩ j₁ ω * coordY S u ξ k ⟨0, h.n_pos k⟩ j₂ ω *
          coordY S u ξ k ⟨0, h.n_pos k⟩ j₃ ω * coordY S u ξ k ⟨0, h.n_pos k⟩ j₄ ω ∂P k) -
        ((p k : ℝ) ^ 4 *
          (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 8 -
            8 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 7 +
            24 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 6 -
            32 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 5 +
            16 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4) +
          16 * (p k : ℝ) ^ 2 * matEntryL4Pow (corrMatrix (S k)))) /
        ((p k : ℝ) * matEntryL4Pow (corrMatrix (S k)) ^ 2)) atTop (𝓝 0) := by
  let r := fun k ↦ ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩)
  let coeff (idx : Fin 20) (k : ℕ) : ℝ :=
    (1 / 81 : ℝ) * r k 8 * (wickClassCoeffs 4 4 4 4 idx : ℝ) -
      (8 / 27 : ℝ) * r k 7 * (wickClassCoeffs 4 4 4 2 idx : ℝ) +
      (24 / 9 : ℝ) * r k 6 * (wickClassCoeffs 4 4 2 2 idx : ℝ) -
      (32 / 3 : ℝ) * r k 5 * (wickClassCoeffs 4 2 2 2 idx : ℝ) +
      16 * r k 4 * (wickClassCoeffs 2 2 2 2 idx : ℝ)
  have h0_eq (k : ℕ) :
      coeff 0 k = r k 8 - 8 * r k 7 + 24 * r k 6 - 32 * r k 5 + 16 * r k 4 := by
    simp only [coeff, wickClassCoeffs_4444, wickClassCoeffs_4442, wickClassCoeffs_4422,
      wickClassCoeffs_4222, wickClassCoeffs_2222, Matrix.cons_val_zero, Nat.cast_ofNat,
      Nat.cast_one]
    ring
  have h17_eq (k : ℕ) : coeff 17 k = 16 * (r k 8 - 4 * r k 7 + 4 * r k 6) := by
    simp only [coeff, wickClassCoeffs_4444, wickClassCoeffs_4442, wickClassCoeffs_4422,
      wickClassCoeffs_4222, wickClassCoeffs_2222]
    norm_num [Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hc17 : Tendsto (fun k ↦ coeff 17 k - 16) atTop (𝓝 0) := by
    have hlim := (((tendsto_ellipticalRatio_one h 8 (by decide)).sub
      ((tendsto_ellipticalRatio_one h 7 (by decide)).const_mul 4)).add
      ((tendsto_ellipticalRatio_one h 6 (by decide)).const_mul 4)).sub
      (tendsto_const_nhds (x := (1 : ℝ))) |>.const_mul 16
    norm_num at hlim
    refine hlim.congr' (Eventually.of_forall fun k ↦ ?_)
    dsimp only; rw [h17_eq k]; ring
  have hc_lim : ∀ idx ∈ ({6, 7, 9, 10, 11, 12, 14, 16, 18, 19} : Finset (Fin 20)),
      ∃ L : ℝ, Tendsto (coeff idx) atTop (𝓝 L) := fun idx _ ↦ by
    refine ⟨(1 / 81 : ℝ) * 1 * (wickClassCoeffs 4 4 4 4 idx : ℝ) -
        (8 / 27 : ℝ) * 1 * (wickClassCoeffs 4 4 4 2 idx : ℝ) +
        (24 / 9 : ℝ) * 1 * (wickClassCoeffs 4 4 2 2 idx : ℝ) -
        (32 / 3 : ℝ) * 1 * (wickClassCoeffs 4 2 2 2 idx : ℝ) +
        16 * 1 * (wickClassCoeffs 2 2 2 2 idx : ℝ), ?_⟩
    exact (((((tendsto_ellipticalRatio_one h 8 (by decide)).const_mul (1 / 81 : ℝ)).mul_const
        (wickClassCoeffs 4 4 4 4 idx : ℝ)).sub
      (((tendsto_ellipticalRatio_one h 7 (by decide)).const_mul (8 / 27 : ℝ)).mul_const
        (wickClassCoeffs 4 4 4 2 idx : ℝ))).add
      (((tendsto_ellipticalRatio_one h 6 (by decide)).const_mul (24 / 9 : ℝ)).mul_const
        (wickClassCoeffs 4 4 2 2 idx : ℝ))).sub
      (((tendsto_ellipticalRatio_one h 5 (by decide)).const_mul (32 / 3 : ℝ)).mul_const
        (wickClassCoeffs 4 2 2 2 idx : ℝ)) |>.add
      (((tendsto_ellipticalRatio_one h 4 (by decide)).const_mul 16).mul_const
        (wickClassCoeffs 2 2 2 2 idx : ℝ))
  have hc2 : ∀ idx ∈ ({1, 2, 3, 4, 5, 8, 13, 15} : Finset (Fin 20)),
      Tendsto (fun k ↦ (p k : ℝ) ^ (3 / 4 : ℝ) * coeff idx k) atTop (𝓝 0) := fun idx hidx ↦ by
    have hsum0 : (1 / 81 : ℝ) * (wickClassCoeffs 4 4 4 4 idx : ℝ) -
        (8 / 27 : ℝ) * (wickClassCoeffs 4 4 4 2 idx : ℝ) +
        (24 / 9 : ℝ) * (wickClassCoeffs 4 4 2 2 idx : ℝ) -
        (32 / 3 : ℝ) * (wickClassCoeffs 4 2 2 2 idx : ℝ) +
        16 * (wickClassCoeffs 2 2 2 2 idx : ℝ) = 0 := by
      simp only [wickClassCoeffs_4444, wickClassCoeffs_4442, wickClassCoeffs_4422,
        wickClassCoeffs_4222, wickClassCoeffs_2222]
      fin_cases hidx <;> norm_num
    have h8 := (tendsto_ellipticalRatio_sub_one h 8 (by decide)).const_mul
      ((1 / 81 : ℝ) * (wickClassCoeffs 4 4 4 4 idx : ℝ))
    have h7 := (tendsto_ellipticalRatio_sub_one h 7 (by decide)).const_mul
      ((8 / 27 : ℝ) * (wickClassCoeffs 4 4 4 2 idx : ℝ))
    have h6 := (tendsto_ellipticalRatio_sub_one h 6 (by decide)).const_mul
      ((24 / 9 : ℝ) * (wickClassCoeffs 4 4 2 2 idx : ℝ))
    have h5 := (tendsto_ellipticalRatio_sub_one h 5 (by decide)).const_mul
      ((32 / 3 : ℝ) * (wickClassCoeffs 4 2 2 2 idx : ℝ))
    have h4 := (tendsto_ellipticalRatio_sub_one h 4 (by decide)).const_mul
      (16 * (wickClassCoeffs 2 2 2 2 idx : ℝ))
    have hlin := (((h8.sub h7).add h6).sub h5).add h4
    simp only [mul_zero, sub_zero, add_zero] at hlin
    refine hlin.congr' (Eventually.of_forall fun k ↦ ?_)
    dsimp only [coeff, r]
    have h0' : (p k : ℝ) ^ (3 / 4 : ℝ) * ((1 / 81 : ℝ) * (wickClassCoeffs 4 4 4 4 idx : ℝ) -
        (8 / 27 : ℝ) * (wickClassCoeffs 4 4 4 2 idx : ℝ) +
        (24 / 9 : ℝ) * (wickClassCoeffs 4 4 2 2 idx : ℝ) -
        (32 / 3 : ℝ) * (wickClassCoeffs 4 2 2 2 idx : ℝ) +
        16 * (wickClassCoeffs 2 2 2 2 idx : ℝ)) = 0 := by rw [hsum0, mul_zero]
    linarith
  refine (tendsto_fin20_split_div_l4sq h coeff 16 hc17 hc_lim hc2).congr'
    (Eventually.of_forall fun k ↦ ?_)
  dsimp only [coeff, r]
  rw [sum_integral_coordY_four_eq h k (hdiag k) ⟨0, h.n_pos k⟩, ← h0_eq k]
  simp only [coeff, r]; ring

private lemma sum_integral_coordY_three_eq (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (hdiag : ∀ j, S k j j = 1) (i : Fin (n k)) :
    (p k : ℝ) * (∑ j₁ : Fin (p k), ∑ j₂ : Fin (p k), ∑ j₃ : Fin (p k),
      ∫ ω, coordY S u ξ k i j₁ ω * coordY S u ξ k i j₂ ω * coordY S u ξ k i j₃ ω ∂P k) =
      ∑ idx : Fin 20,
        ((1 / 27 : ℝ) * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 6 *
            (wickClassCoeffs 4 4 4 0 idx : ℝ) -
          (6 / 9 : ℝ) * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 5 *
            (wickClassCoeffs 4 4 2 0 idx : ℝ) +
          (12 / 3 : ℝ) * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4 *
            (wickClassCoeffs 4 2 2 0 idx : ℝ) -
          8 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 *
            (wickClassCoeffs 2 2 2 0 idx : ℝ)) *
        corrSumS (corrMatrix (S k)) idx := by
  let p3 (j₁ j₂ j₃ : Fin (p k)) (k₁ k₂ k₃ : ℕ) (ω : Ω k) : ℝ :=
    obsVec S u ξ k i ω j₁ ^ k₁ * obsVec S u ξ k i ω j₂ ^ k₂ * obsVec S u ξ k i ω j₃ ^ k₃
  have hp3 (j₁ j₂ j₃ : Fin (p k)) (k₁ k₂ k₃ : ℕ) (hk : k₁ + k₂ + k₃ ≤ 16) :
      Integrable (p3 j₁ j₂ j₃ k₁ k₂ k₃) (P k) := by
    simpa only [p3, pow_zero, mul_one] using
      integrable_obsVec_four_coord_prod h k i j₁ j₂ j₃ j₃ (k₁ := k₁) (k₂ := k₂) (k₃ := k₃)
        (k₄ := 0) (by omega)
  have hint_term (j₁ j₂ j₃ : Fin (p k)) :
      ∫ ω, coordY S u ξ k i j₁ ω * coordY S u ξ k i j₂ ω * coordY S u ξ k i j₃ ω ∂P k =
      (1 / 27 : ℝ) * ∫ ω, p3 j₁ j₂ j₃ 4 4 4 ω ∂P k -
      (2 / 9 : ℝ) * ((∫ ω, p3 j₁ j₂ j₃ 4 4 2 ω ∂P k) +
        (∫ ω, p3 j₁ j₂ j₃ 4 2 4 ω ∂P k) + (∫ ω, p3 j₁ j₂ j₃ 2 4 4 ω ∂P k)) +
      (4 / 3 : ℝ) * ((∫ ω, p3 j₁ j₂ j₃ 4 2 2 ω ∂P k) +
        (∫ ω, p3 j₁ j₂ j₃ 2 4 2 ω ∂P k) + (∫ ω, p3 j₁ j₂ j₃ 2 2 4 ω ∂P k)) -
      8 * ∫ ω, p3 j₁ j₂ j₃ 2 2 2 ω ∂P k := by
    have hpt : (fun ω ↦ coordY S u ξ k i j₁ ω * coordY S u ξ k i j₂ ω *
        coordY S u ξ k i j₃ ω) = fun ω ↦
        (1 / 27 : ℝ) * p3 j₁ j₂ j₃ 4 4 4 ω -
        (2 / 9 : ℝ) * (p3 j₁ j₂ j₃ 4 4 2 ω + p3 j₁ j₂ j₃ 4 2 4 ω + p3 j₁ j₂ j₃ 2 4 4 ω) +
        (4 / 3 : ℝ) * (p3 j₁ j₂ j₃ 4 2 2 ω + p3 j₁ j₂ j₃ 2 4 2 ω + p3 j₁ j₂ j₃ 2 2 4 ω) -
        8 * p3 j₁ j₂ j₃ 2 2 2 ω := by
      ext ω; simp only [coordY_apply, p3]; ring
    have i444 := hp3 j₁ j₂ j₃ 4 4 4 (by decide)
    have i442 := hp3 j₁ j₂ j₃ 4 4 2 (by decide)
    have i424 := hp3 j₁ j₂ j₃ 4 2 4 (by decide)
    have i244 := hp3 j₁ j₂ j₃ 2 4 4 (by decide)
    have i422 := hp3 j₁ j₂ j₃ 4 2 2 (by decide)
    have i242 := hp3 j₁ j₂ j₃ 2 4 2 (by decide)
    have i224 := hp3 j₁ j₂ j₃ 2 2 4 (by decide)
    have i222 := hp3 j₁ j₂ j₃ 2 2 2 (by decide)
    have ia {f g : Ω k → ℝ} (hf : Integrable f (P k)) (hg : Integrable g (P k)) :
        ∫ ω, f ω + g ω ∂P k = ∫ ω, f ω ∂P k + ∫ ω, g ω ∂P k := integral_add hf hg
    have isub {f g : Ω k → ℝ} (hf : Integrable f (P k)) (hg : Integrable g (P k)) :
        ∫ ω, f ω - g ω ∂P k = ∫ ω, f ω ∂P k - ∫ ω, g ω ∂P k := integral_sub hf hg
    have h1 := (i442.add i424).add i244
    have h2 := (i422.add i242).add i224
    have hs1 : ∫ ω, (p3 j₁ j₂ j₃ 4 4 2 ω + p3 j₁ j₂ j₃ 4 2 4 ω + p3 j₁ j₂ j₃ 2 4 4 ω) ∂P k =
        (∫ ω, p3 j₁ j₂ j₃ 4 4 2 ω ∂P k) + (∫ ω, p3 j₁ j₂ j₃ 4 2 4 ω ∂P k) +
        (∫ ω, p3 j₁ j₂ j₃ 2 4 4 ω ∂P k) := by
      have ha12 : Integrable (fun ω ↦ p3 j₁ j₂ j₃ 4 4 2 ω + p3 j₁ j₂ j₃ 4 2 4 ω) (P k) :=
        i442.add i424
      rw [ia ha12 i244, ia i442 i424]
    have hs2 : ∫ ω, (p3 j₁ j₂ j₃ 4 2 2 ω + p3 j₁ j₂ j₃ 2 4 2 ω + p3 j₁ j₂ j₃ 2 2 4 ω) ∂P k =
        (∫ ω, p3 j₁ j₂ j₃ 4 2 2 ω ∂P k) + (∫ ω, p3 j₁ j₂ j₃ 2 4 2 ω ∂P k) +
        (∫ ω, p3 j₁ j₂ j₃ 2 2 4 ω ∂P k) := by
      have ha12 : Integrable (fun ω ↦ p3 j₁ j₂ j₃ 4 2 2 ω + p3 j₁ j₂ j₃ 2 4 2 ω) (P k) :=
        i422.add i242
      rw [ia ha12 i224, ia i422 i242]
    have h1' : Integrable (fun ω ↦
        p3 j₁ j₂ j₃ 4 4 2 ω + p3 j₁ j₂ j₃ 4 2 4 ω + p3 j₁ j₂ j₃ 2 4 4 ω) (P k) := h1
    have h2' : Integrable (fun ω ↦
        p3 j₁ j₂ j₃ 4 2 2 ω + p3 j₁ j₂ j₃ 2 4 2 ω + p3 j₁ j₂ j₃ 2 2 4 ω) (P k) := h2
    have hm1 : Integrable (fun ω ↦ (1 / 27 : ℝ) * p3 j₁ j₂ j₃ 4 4 4 ω) (P k) :=
      i444.const_mul _
    have hm2 : Integrable (fun ω ↦ (2 / 9 : ℝ) *
        (p3 j₁ j₂ j₃ 4 4 2 ω + p3 j₁ j₂ j₃ 4 2 4 ω + p3 j₁ j₂ j₃ 2 4 4 ω)) (P k) :=
      h1'.const_mul _
    have hm3 : Integrable (fun ω ↦ (4 / 3 : ℝ) *
        (p3 j₁ j₂ j₃ 4 2 2 ω + p3 j₁ j₂ j₃ 2 4 2 ω + p3 j₁ j₂ j₃ 2 2 4 ω)) (P k) :=
      h2'.const_mul _
    have hm4 : Integrable (fun ω ↦ (8 : ℝ) * p3 j₁ j₂ j₃ 2 2 2 ω) (P k) := i222.const_mul _
    have h5s : Integrable (fun ω ↦ (1 / 27 : ℝ) * p3 j₁ j₂ j₃ 4 4 4 ω -
        (2 / 9 : ℝ) * (p3 j₁ j₂ j₃ 4 4 2 ω + p3 j₁ j₂ j₃ 4 2 4 ω + p3 j₁ j₂ j₃ 2 4 4 ω))
        (P k) := hm1.sub hm2
    have h6s : Integrable (fun ω ↦ (1 / 27 : ℝ) * p3 j₁ j₂ j₃ 4 4 4 ω -
        (2 / 9 : ℝ) * (p3 j₁ j₂ j₃ 4 4 2 ω + p3 j₁ j₂ j₃ 4 2 4 ω + p3 j₁ j₂ j₃ 2 4 4 ω) +
        (4 / 3 : ℝ) * (p3 j₁ j₂ j₃ 4 2 2 ω + p3 j₁ j₂ j₃ 2 4 2 ω + p3 j₁ j₂ j₃ 2 2 4 ω))
        (P k) := h5s.add hm3
    rw [hpt, isub h6s hm4, ia h5s hm3, isub hm1 hm2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, hs1, hs2]
  have hlift (k₁ k₂ k₃ : ℕ) : (p k : ℝ) * (∑ j₁ : Fin (p k), ∑ j₂ : Fin (p k), ∑ j₃ : Fin (p k),
      ∫ ω, p3 j₁ j₂ j₃ k₁ k₂ k₃ ω ∂P k) = coordMomentSum4 P S u ξ k i k₁ k₂ k₃ 0 := by
    rw [coordMomentSum4]
    have h4 : (∑ j₁ : Fin (p k), ∑ j₂ : Fin (p k), ∑ j₃ : Fin (p k), ∑ j₄ : Fin (p k),
        ∫ ω, obsVec S u ξ k i ω j₁ ^ k₁ * obsVec S u ξ k i ω j₂ ^ k₂ *
          obsVec S u ξ k i ω j₃ ^ k₃ * obsVec S u ξ k i ω j₄ ^ 0 ∂P k) =
        ∑ j₁ : Fin (p k), ∑ j₂ : Fin (p k), ∑ j₃ : Fin (p k), (p k : ℝ) *
          ∫ ω, p3 j₁ j₂ j₃ k₁ k₂ k₃ ω ∂P k := by
      refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦
        Finset.sum_congr rfl fun j₃ _ ↦ ?_
      simp only [p3, pow_zero, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [h4]
    simp_rw [← Finset.mul_sum]
  have hsum_eq : (p k : ℝ) * (∑ j₁ : Fin (p k), ∑ j₂ : Fin (p k), ∑ j₃ : Fin (p k),
      ∫ ω, coordY S u ξ k i j₁ ω * coordY S u ξ k i j₂ ω * coordY S u ξ k i j₃ ω ∂P k) =
      (1 / 27 : ℝ) * coordMomentSum4 P S u ξ k i 4 4 4 0 -
      (2 / 9 : ℝ) * (coordMomentSum4 P S u ξ k i 4 4 2 0 +
        coordMomentSum4 P S u ξ k i 4 2 4 0 + coordMomentSum4 P S u ξ k i 2 4 4 0) +
      (4 / 3 : ℝ) * (coordMomentSum4 P S u ξ k i 4 2 2 0 +
        coordMomentSum4 P S u ξ k i 2 4 2 0 + coordMomentSum4 P S u ξ k i 2 2 4 0) -
      8 * coordMomentSum4 P S u ξ k i 2 2 2 0 := by
    simp only [hint_term, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      mul_sub, mul_add]
    simp_rw [← mul_assoc, mul_comm (p k : ℝ) (1 / 27 : ℝ), mul_comm (p k : ℝ) (2 / 9 : ℝ),
      mul_comm (p k : ℝ) (4 / 3 : ℝ), mul_comm (p k : ℝ) 8, mul_assoc, hlift]
  have h1 : coordMomentSum4 P S u ξ k i 4 2 4 0 = coordMomentSum4 P S u ξ k i 4 4 2 0 :=
    coordMomentSum4_swap23 P S u ξ k i 4 2 4 0
  have h2 : coordMomentSum4 P S u ξ k i 2 4 4 0 = coordMomentSum4 P S u ξ k i 4 4 2 0 := by
    rw [coordMomentSum4_swap12, coordMomentSum4_swap23]
  have h3 : coordMomentSum4 P S u ξ k i 2 4 2 0 = coordMomentSum4 P S u ξ k i 4 2 2 0 :=
    coordMomentSum4_swap12 P S u ξ k i 2 4 2 0
  have h4 : coordMomentSum4 P S u ξ k i 2 2 4 0 = coordMomentSum4 P S u ξ k i 4 2 2 0 := by
    rw [coordMomentSum4_swap23, coordMomentSum4_swap12]
  have g4440 := coordMomentSum4_expand h k hdiag i (k₁ := 4) (k₂ := 4) (k₃ := 4) (k₄ := 0)
    (by decide) (by decide) (gaussCoordSum_4440 (h.sigma_posSemidef k) hdiag)
  have g4420 := coordMomentSum4_expand h k hdiag i (k₁ := 4) (k₂ := 4) (k₃ := 2) (k₄ := 0)
    (by decide) (by decide) (gaussCoordSum_4420 (h.sigma_posSemidef k) hdiag)
  have g4220 := coordMomentSum4_expand h k hdiag i (k₁ := 4) (k₂ := 2) (k₃ := 2) (k₄ := 0)
    (by decide) (by decide) (gaussCoordSum_4220 (h.sigma_posSemidef k) hdiag)
  have g2220 := coordMomentSum4_expand h k hdiag i (k₁ := 2) (k₂ := 2) (k₃ := 2) (k₄ := 0)
    (by decide) (by decide) (gaussCoordSum_2220 (h.sigma_posSemidef k) hdiag)
  dsimp only [Nat.reduceAdd, Nat.reduceDiv] at g4440 g4420 g4220 g2220
  rw [hsum_eq, h1, h2, h3, h4, g4440, g4420, g4220, g2220]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  ring

/-- Third-order high-moment combination (`prop:combinationofhighmoments`, `eq:3terms`). -/
theorem tendsto_combination_highMoments_three (h : IsEllipticalNullArray n p P S u ξ τ)
    (hdiag : ∀ k j, S k j j = 1) :
    Tendsto (fun k ↦ (((2 - ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2) * (p k : ℝ) *
        ∑ j₁ : Fin (p k), ∑ j₂ : Fin (p k), ∑ j₃ : Fin (p k), ∫ ω,
          coordY S u ξ k ⟨0, h.n_pos k⟩ j₁ ω * coordY S u ξ k ⟨0, h.n_pos k⟩ j₂ ω *
          coordY S u ξ k ⟨0, h.n_pos k⟩ j₃ ω ∂P k) -
        ((p k : ℝ) ^ 4 *
          (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 6 -
            6 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 5 +
            12 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4 -
            8 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3) +
          (τ - 2) * (p k : ℝ) ^ 3 - 8 * (p k : ℝ) ^ 2 * matEntryL4Pow (corrMatrix (S k)))) /
        ((p k : ℝ) * matEntryL4Pow (corrMatrix (S k)) ^ 2)) atTop (𝓝 0) := by
  let r := fun k ↦ ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩)
  let coeff (idx : Fin 20) (k : ℕ) : ℝ :=
    (1 / 27 : ℝ) * r k 6 * (wickClassCoeffs 4 4 4 0 idx : ℝ) -
      (6 / 9 : ℝ) * r k 5 * (wickClassCoeffs 4 4 2 0 idx : ℝ) +
      (12 / 3 : ℝ) * r k 4 * (wickClassCoeffs 4 2 2 0 idx : ℝ) -
      8 * r k 3 * (wickClassCoeffs 2 2 2 0 idx : ℝ)
  have h0_eq (k : ℕ) : coeff 0 k = r k 6 - 6 * r k 5 + 12 * r k 4 - 8 * r k 3 := by
    simp only [coeff, wickClassCoeffs_4440, wickClassCoeffs_4420, wickClassCoeffs_4220,
      wickClassCoeffs_2220, Matrix.cons_val_zero, Nat.cast_ofNat, Nat.cast_one]
    ring
  have h17_eq (k : ℕ) : coeff 17 k = 8 * (r k 6 - 2 * r k 5) := by
    simp only [coeff, wickClassCoeffs_4440, wickClassCoeffs_4420, wickClassCoeffs_4220,
      wickClassCoeffs_2220]
    norm_num [Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hc0_lim : Tendsto (coeff 0) atTop (𝓝 (-1)) := by
    have ht := (((tendsto_ellipticalRatio_one h 6 (by decide)).sub
      ((tendsto_ellipticalRatio_one h 5 (by decide)).const_mul 6)).add
      ((tendsto_ellipticalRatio_one h 4 (by decide)).const_mul 12)).sub
      ((tendsto_ellipticalRatio_one h 3 (by decide)).const_mul 8)
    norm_num at ht
    exact ht.congr' (Eventually.of_forall fun k ↦ (h0_eq k).symm)
  have hr2_lim : Tendsto (fun k ↦ 2 - r k 2) atTop (𝓝 1) := by
    have ht := (tendsto_const_nhds (x := (2 : ℝ))).sub (tendsto_ellipticalRatio_one h 2 (by decide))
    norm_num at ht; exact ht
  have hc17 : Tendsto (fun k ↦ coeff 17 k - (-8)) atTop (𝓝 0) := by
    have hlim := ((tendsto_ellipticalRatio_one h 6 (by decide)).sub
      ((tendsto_ellipticalRatio_one h 5 (by decide)).const_mul 2)).add
      (tendsto_const_nhds (x := (1 : ℝ))) |>.const_mul 8
    norm_num at hlim
    refine hlim.congr' (Eventually.of_forall fun k ↦ ?_)
    dsimp only; rw [h17_eq k]; ring
  have hc_lim : ∀ idx ∈ ({6, 7, 9, 10, 11, 12, 14, 16, 18, 19} : Finset (Fin 20)),
      ∃ L : ℝ, Tendsto (coeff idx) atTop (𝓝 L) := fun idx _ ↦ by
    refine ⟨(1 / 27 : ℝ) * 1 * (wickClassCoeffs 4 4 4 0 idx : ℝ) -
        (6 / 9 : ℝ) * 1 * (wickClassCoeffs 4 4 2 0 idx : ℝ) +
        (12 / 3 : ℝ) * 1 * (wickClassCoeffs 4 2 2 0 idx : ℝ) -
        8 * 1 * (wickClassCoeffs 2 2 2 0 idx : ℝ), ?_⟩
    exact ((((tendsto_ellipticalRatio_one h 6 (by decide)).const_mul (1 / 27 : ℝ)).mul_const
        (wickClassCoeffs 4 4 4 0 idx : ℝ)).sub
      (((tendsto_ellipticalRatio_one h 5 (by decide)).const_mul (6 / 9 : ℝ)).mul_const
        (wickClassCoeffs 4 4 2 0 idx : ℝ))).add
      (((tendsto_ellipticalRatio_one h 4 (by decide)).const_mul (12 / 3 : ℝ)).mul_const
        (wickClassCoeffs 4 2 2 0 idx : ℝ)) |>.sub
      (((tendsto_ellipticalRatio_one h 3 (by decide)).const_mul 8).mul_const
        (wickClassCoeffs 2 2 2 0 idx : ℝ))
  have hc2 : ∀ idx ∈ ({1, 2, 3, 4, 5, 8, 13, 15} : Finset (Fin 20)),
      Tendsto (fun k ↦ (p k : ℝ) ^ (3 / 4 : ℝ) * coeff idx k) atTop (𝓝 0) := fun idx hidx ↦ by
    have hsum0 : (1 / 27 : ℝ) * (wickClassCoeffs 4 4 4 0 idx : ℝ) -
        (6 / 9 : ℝ) * (wickClassCoeffs 4 4 2 0 idx : ℝ) +
        (12 / 3 : ℝ) * (wickClassCoeffs 4 2 2 0 idx : ℝ) -
        8 * (wickClassCoeffs 2 2 2 0 idx : ℝ) = 0 := by
      simp only [wickClassCoeffs_4440, wickClassCoeffs_4420, wickClassCoeffs_4220,
        wickClassCoeffs_2220]
      fin_cases hidx <;> norm_num
    have h6 := (tendsto_ellipticalRatio_sub_one h 6 (by decide)).const_mul
      ((1 / 27 : ℝ) * (wickClassCoeffs 4 4 4 0 idx : ℝ))
    have h5 := (tendsto_ellipticalRatio_sub_one h 5 (by decide)).const_mul
      ((6 / 9 : ℝ) * (wickClassCoeffs 4 4 2 0 idx : ℝ))
    have h4 := (tendsto_ellipticalRatio_sub_one h 4 (by decide)).const_mul
      ((12 / 3 : ℝ) * (wickClassCoeffs 4 2 2 0 idx : ℝ))
    have h3 := (tendsto_ellipticalRatio_sub_one h 3 (by decide)).const_mul
      (8 * (wickClassCoeffs 2 2 2 0 idx : ℝ))
    have hlin := ((h6.sub h5).add h4).sub h3
    simp only [mul_zero, sub_zero, add_zero] at hlin
    refine hlin.congr' (Eventually.of_forall fun k ↦ ?_)
    dsimp only [coeff, r]
    have h0' : (p k : ℝ) ^ (3 / 4 : ℝ) * ((1 / 27 : ℝ) * (wickClassCoeffs 4 4 4 0 idx : ℝ) -
        (6 / 9 : ℝ) * (wickClassCoeffs 4 4 2 0 idx : ℝ) +
        (12 / 3 : ℝ) * (wickClassCoeffs 4 2 2 0 idx : ℝ) -
        8 * (wickClassCoeffs 2 2 2 0 idx : ℝ)) = 0 := by rw [hsum0, mul_zero]
    linarith
  have hinner_lim := tendsto_fin20_split_div_l4sq h coeff (-8) hc17 hc_lim hc2
  have hexp_lim : Tendsto (fun k ↦ (-(coeff 0 k * (p k : ℝ) *
      (r k 2 - 1 - (τ - 2) / (p k : ℝ))) - (coeff 0 k + 1) * (τ - 2)) *
      ((p k : ℝ) ^ 3 / ((p k : ℝ) * matEntryL4Pow (corrMatrix (S k)) ^ 2))) atTop (𝓝 0) := by
    have hrem : Tendsto (fun k ↦ -(coeff 0 k * (p k : ℝ) *
        (r k 2 - 1 - (τ - 2) / (p k : ℝ))) - (coeff 0 k + 1) * (τ - 2)) atTop (𝓝 0) := by
      have h1 := (hc0_lim.mul (tendsto_ellipticalRatio_two_expansion h)).neg
      have h2 := ((hc0_lim.add (tendsto_const_nhds (x := (1 : ℝ)))).mul_const (τ - 2))
      have hs := h1.sub h2
      norm_num at hs
      refine hs.congr' (Eventually.of_forall fun k ↦ ?_)
      dsimp only [r]; ring
    refine squeeze_zero_norm (fun k ↦ ?_) (by simpa only [norm_zero] using hrem.norm)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs,
      abs_of_nonneg (a := (p k : ℝ) ^ 3 / ((p k : ℝ) * matEntryL4Pow (corrMatrix (S k)) ^ 2))
        (div_nonneg (pow_nonneg (Nat.cast_nonneg _) 3)
          (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))]
    exact mul_le_of_le_one_right (abs_nonneg _) (p3_div_p_l4sq_le_one h k)
  have hr2_l4_lim : Tendsto (fun k ↦ (1 - r k 2) *
      (-8 * (p k : ℝ) ^ 2 * matEntryL4Pow (corrMatrix (S k))) /
      ((p k : ℝ) * matEntryL4Pow (corrMatrix (S k)) ^ 2)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun k ↦ -8 * (1 - r k 2)) atTop (𝓝 0) := by
      have ht := ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_ellipticalRatio_one h 2 (by decide))).const_mul (-8 : ℝ)
      norm_num at ht
      refine ht.congr' (Eventually.of_forall fun k ↦ ?_)
      dsimp only [r]; ring
    refine squeeze_zero_norm (fun k ↦ ?_) (by simpa only [norm_zero] using hlim.norm)
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      show (1 - r k 2) * (-8 * (p k : ℝ) ^ 2 * matEntryL4Pow (corrMatrix (S k))) /
          ((p k : ℝ) * matEntryL4Pow (corrMatrix (S k)) ^ 2) =
        (-8 * (1 - r k 2)) * ((p k : ℝ) ^ 2 * matEntryL4Pow (corrMatrix (S k)) /
          ((p k : ℝ) * matEntryL4Pow (corrMatrix (S k)) ^ 2)) by ring,
      abs_mul, abs_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (matEntryL4Pow_nonneg _))
        (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))]
    exact mul_le_of_le_one_right (abs_nonneg _) (tendsto_p2_l4_div_p_l4sq_le_one h k)
  have htot := ((hr2_lim.mul hinner_lim).add hexp_lim).add hr2_l4_lim
  simp only [mul_zero, add_zero] at htot
  refine htot.congr' (Eventually.of_forall fun k ↦ ?_)
  dsimp only [coeff, r]
  have hp_ne : (p k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (h.p_pos k)).ne'
  have hsum3 := sum_integral_coordY_three_eq h k (hdiag k) ⟨0, h.n_pos k⟩
  rw [show (2 - r k 2) * (p k : ℝ) * ∑ j₁ : Fin (p k), ∑ j₂ : Fin (p k), ∑ j₃ : Fin (p k),
      ∫ ω, coordY S u ξ k ⟨0, h.n_pos k⟩ j₁ ω * coordY S u ξ k ⟨0, h.n_pos k⟩ j₂ ω *
        coordY S u ξ k ⟨0, h.n_pos k⟩ j₃ ω ∂P k =
      (2 - r k 2) * ((p k : ℝ) * ∑ j₁ : Fin (p k), ∑ j₂ : Fin (p k), ∑ j₃ : Fin (p k),
        ∫ ω, coordY S u ξ k ⟨0, h.n_pos k⟩ j₁ ω * coordY S u ξ k ⟨0, h.n_pos k⟩ j₂ ω *
          coordY S u ξ k ⟨0, h.n_pos k⟩ j₃ ω ∂P k) by ring,
    hsum3, ← h0_eq k]
  dsimp only [coeff, r]
  field_simp [hp_ne]; ring

/-- Second-order high-moment combination (`prop:combinationofhighmoments`, `eq:2terms`). -/
theorem tendsto_combination_highMoments_two (h : IsEllipticalNullArray n p P S u ξ τ)
    (hdiag : ∀ k j, S k j j = 1) :
    Tendsto (fun k ↦ (((2 - ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2) ^ 2 *
        (p k : ℝ) ^ 2 *
        ∑ j₁ : Fin (p k), ∑ j₂ : Fin (p k), ∫ ω,
          coordY S u ξ k ⟨0, h.n_pos k⟩ j₁ ω * coordY S u ξ k ⟨0, h.n_pos k⟩ j₂ ω ∂P k) -
        ((p k : ℝ) ^ 4 *
          (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4 -
            4 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 +
            4 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2) -
          2 * (τ - 2) * (p k : ℝ) ^ 3 +
          (8 / 3 : ℝ) * (p k : ℝ) ^ 2 * matEntryL4Pow (corrMatrix (S k)))) /
        ((p k : ℝ) * matEntryL4Pow (corrMatrix (S k)) ^ 2)) atTop (𝓝 0) := by
  let r := fun k ↦ ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩)
  let R := fun k ↦ corrMatrix (S k)
  let i₀ : ∀ k, Fin (n k) := fun k ↦ ⟨0, h.n_pos k⟩
  have hsum2_eq (k : ℕ) : (∑ j₁ : Fin (p k), ∑ j₂ : Fin (p k),
      ∫ ω, coordY S u ξ k (i₀ k) j₁ ω * coordY S u ξ k (i₀ k) j₂ ω ∂P k) =
      (p k : ℝ) ^ 2 * (r k 4 - 4 * r k 3 + 4 * r k 2) +
        8 * (r k 4 - 2 * r k 3 + r k 2) * matEntryL2Sq (R k) +
        (8 / 3 : ℝ) * r k 4 * matEntryL4Pow (R k) := by
    have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
    have hcov (j₁ j₂ : Fin (p k)) :
        ∫ ω, coordY S u ξ k (i₀ k) j₁ ω * coordY S u ξ k (i₀ k) j₂ ω ∂P k =
          cov[coordY S u ξ k (i₀ k) j₁, coordY S u ξ k (i₀ k) j₂; P k] +
            (r k 2 - 2) ^ 2 := by
      rw [covariance_eq_sub (memLp_coordY_two h k (i₀ k) j₁) (memLp_coordY_two h k (i₀ k) j₂),
        integral_coordY h k (i₀ k) j₁ (hdiag k j₁), integral_coordY h k (i₀ k) j₂ (hdiag k j₂)]
      dsimp only [Pi.mul_apply, r]; ring
    simp_rw [hcov, cov_coordY_hm h k (hdiag k) (i₀ k), Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← matEntryL4Pow_def, ← matEntryL2Sq_def]
    ring
  let A : ℕ → ℝ := fun k ↦ r k 4 - 4 * r k 3 + 4 * r k 2
  have hA_lim : Tendsto A atTop (𝓝 1) := by
    have ht := ((tendsto_ellipticalRatio_one h 4 (by decide)).sub
      ((tendsto_ellipticalRatio_one h 3 (by decide)).const_mul 4)).add
      ((tendsto_ellipticalRatio_one h 2 (by decide)).const_mul 4)
    norm_num at ht; exact ht
  have hr2_sq_lim : Tendsto (fun k ↦ (2 - r k 2) ^ 2) atTop (𝓝 1) := by
    have h2 := (tendsto_const_nhds (x := (2 : ℝ))).sub (tendsto_ellipticalRatio_one h 2 (by decide))
    have hs := h2.pow 2
    norm_num at hs; exact hs
  have hl2_lim : Tendsto (fun k ↦ (2 - r k 2) ^ 2 * (p k : ℝ) ^ 2 *
      (8 * (r k 4 - 2 * r k 3 + r k 2) * matEntryL2Sq (R k)) /
      ((p k : ℝ) * matEntryL4Pow (R k) ^ 2)) atTop (𝓝 0) := by
    have hdiff : Tendsto (fun k ↦ 8 * (p k : ℝ) ^ (3 / 4 : ℝ) *
        ((r k 4 - 1) - 2 * (r k 3 - 1) + (r k 2 - 1))) atTop (𝓝 0) := by
      have hsub := (((tendsto_ellipticalRatio_sub_one h 4 (by decide)).sub
        ((tendsto_ellipticalRatio_sub_one h 3 (by decide)).const_mul 2)).add
        (tendsto_ellipticalRatio_sub_one h 2 (by decide))).const_mul 8
      norm_num at hsub
      refine hsub.congr' (Eventually.of_forall fun k ↦ ?_)
      dsimp only [r]; ring
    have hcore : Tendsto (fun k ↦ 8 * (r k 4 - 2 * r k 3 + r k 2) * (p k : ℝ) ^ 2 *
        matEntryL2Sq (R k) / ((p k : ℝ) * matEntryL4Pow (R k) ^ 2)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k ↦ ?_) (by simpa only [norm_zero] using hdiff.norm)
      have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
      have hp1 : (1 : ℝ) ≤ p k := Nat.one_le_cast.mpr (h.p_pos k)
      have hL4_pos : 0 < matEntryL4Pow (R k) :=
        lt_of_lt_of_le hp_pos (card_le_matEntryL4Pow_corrMatrix (S k))
      have h1 : matEntryL2Sq (R k) ≤ (p k : ℝ) * √(matEntryL4Pow (R k)) := by
        have hsq := Real.le_sqrt_of_sq_le (matEntryL2Sq_sq_le_card_sq_mul_matEntryL4Pow (R k))
        rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp_pos.le] at hsq
      have h2 : (p k : ℝ) ^ 2 * matEntryL2Sq (R k) ≤
          (p k : ℝ) ^ (3 / 2 : ℝ) * matEntryL4Pow (R k) ^ 2 := by
        have hsp_le : √(p k : ℝ) ≤ √(matEntryL4Pow (R k)) :=
          Real.sqrt_le_sqrt (card_le_matEntryL4Pow_corrMatrix (S k))
        have h32 : (p k : ℝ) ^ (3 / 2 : ℝ) = (p k : ℝ) * √(p k : ℝ) := by
          calc (p k : ℝ) ^ (3 / 2 : ℝ) = (p k : ℝ) ^ (1 + (1 / 2 : ℝ)) := by norm_num
            _ = (p k : ℝ) ^ (1 : ℝ) * (p k : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_add hp_pos _ _
            _ = (p k : ℝ) * √(p k : ℝ) := by rw [Real.rpow_one, Real.sqrt_eq_rpow]
        rw [h32]
        calc (p k : ℝ) ^ 2 * matEntryL2Sq (R k)
            ≤ (p k : ℝ) ^ 2 * ((p k : ℝ) * √(matEntryL4Pow (R k))) :=
              mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
          _ = ((p k : ℝ) * √(p k : ℝ)) * ((p k : ℝ) * √(p k : ℝ)) * √(matEntryL4Pow (R k)) := by
              nth_rw 2 [← Real.mul_self_sqrt hp_pos.le]; ring
          _ ≤ ((p k : ℝ) * √(p k : ℝ)) * (matEntryL4Pow (R k) * √(matEntryL4Pow (R k))) *
                √(matEntryL4Pow (R k)) := by
              gcongr; exact card_le_matEntryL4Pow_corrMatrix (S k)
          _ = (p k : ℝ) * √(p k : ℝ) * matEntryL4Pow (R k) ^ 2 := by
              rw [show (p k : ℝ) * √(p k : ℝ) * (matEntryL4Pow (R k) * √(matEntryL4Pow (R k))) *
                  √(matEntryL4Pow (R k)) =
                (p k : ℝ) * √(p k : ℝ) * matEntryL4Pow (R k) *
                  (√(matEntryL4Pow (R k)) * √(matEntryL4Pow (R k))) by ring,
                Real.mul_self_sqrt hL4_pos.le]; ring
      have hrpow_le : (p k : ℝ) ^ (3 / 2 : ℝ) ≤ (p k : ℝ) ^ (7 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
      have hrpow_mul : (p k : ℝ) ^ (7 / 4 : ℝ) = (p k : ℝ) ^ (3 / 4 : ℝ) * (p k : ℝ) := by
        calc (p k : ℝ) ^ (7 / 4 : ℝ) = (p k : ℝ) ^ ((3 / 4 : ℝ) + 1) := by norm_num
          _ = (p k : ℝ) ^ (3 / 4 : ℝ) * (p k : ℝ) ^ (1 : ℝ) := Real.rpow_add hp_pos _ _
          _ = (p k : ℝ) ^ (3 / 4 : ℝ) * (p k : ℝ) := by rw [Real.rpow_one]
      have hid : r k 4 - 2 * r k 3 + r k 2 = (r k 4 - 1) - 2 * (r k 3 - 1) + (r k 2 - 1) := by ring
      rw [hid, Real.norm_eq_abs, Real.norm_eq_abs,
        show 8 * ((r k 4 - 1) - 2 * (r k 3 - 1) + (r k 2 - 1)) * (p k : ℝ) ^ 2 *
            matEntryL2Sq (R k) / ((p k : ℝ) * matEntryL4Pow (R k) ^ 2) =
          (8 * ((r k 4 - 1) - 2 * (r k 3 - 1) + (r k 2 - 1))) *
            ((p k : ℝ) ^ 2 * matEntryL2Sq (R k) / ((p k : ℝ) * matEntryL4Pow (R k) ^ 2)) by ring,
        abs_mul, abs_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (matEntryL2Sq_nonneg _))
          (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))),
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
        abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
        abs_of_pos (Real.rpow_pos_of_pos hp_pos _)]
      calc 8 * |r k 4 - 1 - 2 * (r k 3 - 1) + (r k 2 - 1)| *
            ((p k : ℝ) ^ 2 * matEntryL2Sq (R k) / ((p k : ℝ) * matEntryL4Pow (R k) ^ 2))
          ≤ 8 * |r k 4 - 1 - 2 * (r k 3 - 1) + (r k 2 - 1)| *
              (((p k : ℝ) ^ (3 / 2 : ℝ) * matEntryL4Pow (R k) ^ 2) /
                ((p k : ℝ) * matEntryL4Pow (R k) ^ 2)) := by gcongr
        _ = 8 * |r k 4 - 1 - 2 * (r k 3 - 1) + (r k 2 - 1)| *
              ((p k : ℝ) ^ (3 / 2 : ℝ) / (p k : ℝ)) := by
            congr 1; field_simp [hp_pos.ne', hL4_pos.ne']
        _ ≤ 8 * |r k 4 - 1 - 2 * (r k 3 - 1) + (r k 2 - 1)| *
              ((p k : ℝ) ^ (7 / 4 : ℝ) / (p k : ℝ)) := by gcongr
        _ = 8 * (p k : ℝ) ^ (3 / 4 : ℝ) * |r k 4 - 1 - 2 * (r k 3 - 1) + (r k 2 - 1)| := by
            rw [hrpow_mul, mul_div_cancel_right₀ _ hp_pos.ne']; ring
    have hprod := hr2_sq_lim.mul hcore
    rw [mul_zero] at hprod
    refine hprod.congr' (Eventually.of_forall fun k ↦ ?_)
    dsimp only; ring
  have hl4_lim : Tendsto (fun k ↦ ((2 - r k 2) ^ 2 * r k 4 - 1) *
      ((8 / 3 : ℝ) * (p k : ℝ) ^ 2 * matEntryL4Pow (R k)) /
      ((p k : ℝ) * matEntryL4Pow (R k) ^ 2)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun k ↦ (8 / 3 : ℝ) * ((2 - r k 2) ^ 2 * r k 4 - 1)) atTop (𝓝 0) := by
      have ht := ((hr2_sq_lim.mul (tendsto_ellipticalRatio_one h 4 (by decide))).sub
        (tendsto_const_nhds (x := (1 : ℝ)))).const_mul (8 / 3 : ℝ)
      norm_num at ht; exact ht
    refine squeeze_zero_norm (fun k ↦ ?_) (by simpa only [norm_zero] using hlim.norm)
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      show ((2 - r k 2) ^ 2 * r k 4 - 1) * ((8 / 3 : ℝ) * (p k : ℝ) ^ 2 * matEntryL4Pow (R k)) /
          ((p k : ℝ) * matEntryL4Pow (R k) ^ 2) =
        ((8 / 3 : ℝ) * ((2 - r k 2) ^ 2 * r k 4 - 1)) *
          ((p k : ℝ) ^ 2 * matEntryL4Pow (R k) / ((p k : ℝ) * matEntryL4Pow (R k) ^ 2)) by ring,
      abs_mul, abs_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (matEntryL4Pow_nonneg _))
        (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))]
    exact mul_le_of_le_one_right (abs_nonneg _) (tendsto_p2_l4_div_p_l4sq_le_one h k)
  have hpoly_lim : Tendsto (fun k ↦ (A k * (p k : ℝ) * ((2 - r k 2) ^ 2 - 1 +
      2 * (τ - 2) / (p k : ℝ)) - 2 * (τ - 2) * (A k - 1)) *
      ((p k : ℝ) ^ 3 / ((p k : ℝ) * matEntryL4Pow (R k) ^ 2))) atTop (𝓝 0) := by
    have h2_inv : Tendsto (fun k ↦ (p k : ℝ) * (r k 2 - 1) ^ 2) atTop (𝓝 0) := by
      have hr2_sub := (tendsto_ellipticalRatio_one h 2 (by decide)).sub
        (tendsto_const_nhds (x := (1 : ℝ)))
      rw [sub_self] at hr2_sub
      have hprod := (tendsto_mul_ellipticalRatio_two_sub_one h).mul hr2_sub
      rw [mul_zero] at hprod
      refine hprod.congr' (Eventually.of_forall fun k ↦ ?_)
      dsimp only; ring
    have hsq_exp : Tendsto (fun k ↦ (p k : ℝ) * ((2 - r k 2) ^ 2 - 1 +
        2 * (τ - 2) / (p k : ℝ))) atTop (𝓝 0) := by
      have h1 := (tendsto_ellipticalRatio_two_expansion h).const_mul (-2 : ℝ)
      have hcomb := h2_inv.add h1
      rw [mul_zero, add_zero] at hcomb
      refine hcomb.congr' (Eventually.of_forall fun k ↦ ?_)
      dsimp only
      have hp_ne : (p k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (h.p_pos k)).ne'
      field_simp [hp_ne]; ring
    have hrem : Tendsto (fun k ↦ A k * ((p k : ℝ) * ((2 - r k 2) ^ 2 - 1 +
        2 * (τ - 2) / (p k : ℝ))) - 2 * (τ - 2) * (A k - 1)) atTop (𝓝 0) := by
      have h1 := hA_lim.mul hsq_exp
      have h2 := (hA_lim.sub (tendsto_const_nhds (x := (1 : ℝ)))).const_mul (2 * (τ - 2))
      have hs := h1.sub h2
      norm_num at hs; exact hs
    refine squeeze_zero_norm (fun k ↦ ?_) (by simpa only [norm_zero] using hrem.norm)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs,
      show A k * (p k : ℝ) * ((2 - r k 2) ^ 2 - 1 + 2 * (τ - 2) / (p k : ℝ)) -
          2 * (τ - 2) * (A k - 1) =
        A k * ((p k : ℝ) * ((2 - r k 2) ^ 2 - 1 + 2 * (τ - 2) / (p k : ℝ))) -
          2 * (τ - 2) * (A k - 1) by ring,
      abs_of_nonneg (a := (p k : ℝ) ^ 3 / ((p k : ℝ) * matEntryL4Pow (R k) ^ 2))
        (div_nonneg (pow_nonneg (Nat.cast_nonneg _) 3)
          (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))]
    exact mul_le_of_le_one_right (abs_nonneg _) (p3_div_p_l4sq_le_one h k)
  have htot := (hl2_lim.add hl4_lim).add hpoly_lim
  rw [add_zero, add_zero] at htot
  refine htot.congr' (Eventually.of_forall fun k ↦ ?_)
  dsimp only
  have hp_ne : (p k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (h.p_pos k)).ne'
  rw [hsum2_eq k]
  dsimp only [A]
  field_simp [hp_ne]; ring

end CombinationOfHighMoments

/-! ### 4. Fourth-Moment Lyapunov Bound for `rowW` (`eq:lindeberg`) -/

section RowWLyapunov

variable {n p : ℕ → ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
  {P : ∀ k, Measure (Ω k)} {S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
  {u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1}
  {ξ : ∀ k, Fin (n k) → Ω k → ℝ} {τ : ℝ}

/-- Scaled fourth moment of `rowW` vanishes relative to `p * ‖R‖₄⁸`:
`p^2 * E[rowW^4] / (p * ‖R‖₄⁸) → 0`. -/
theorem tendsto_rowW_fourth_moment_div_l4Pow (h : IsEllipticalNullArray n p P S u ξ τ)
    (hdiag : ∀ k j, S k j j = 1) :
    Tendsto (fun k ↦ ((p k : ℝ) ^ 2 * ∫ ω, rowW P S u ξ k ⟨0, h.n_pos k⟩ ω ^ 4 ∂P k) /
      ((p k : ℝ) * matEntryL4Pow (corrMatrix (S k)) ^ 2)) atTop (𝓝 0) := by
  let r := fun k ↦ ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩)
  let R := fun k ↦ corrMatrix (S k)
  let i₀ : ∀ k, Fin (n k) := fun k ↦ ⟨0, h.n_pos k⟩
  have hpow4_eq (k : ℕ) : (p k : ℝ) ^ 2 * ∫ ω, rowW P S u ξ k (i₀ k) ω ^ 4 ∂P k =
      (∑ j₁ : Fin (p k), ∑ j₂ : Fin (p k), ∑ j₃ : Fin (p k), ∑ j₄ : Fin (p k),
        ∫ ω, coordY S u ξ k (i₀ k) j₁ ω * coordY S u ξ k (i₀ k) j₂ ω *
          coordY S u ξ k (i₀ k) j₃ ω * coordY S u ξ k (i₀ k) j₄ ω ∂P k) +
      4 * ((2 - r k 2) * (p k : ℝ) * ∑ j₁ : Fin (p k), ∑ j₂ : Fin (p k), ∑ j₃ : Fin (p k),
        ∫ ω, coordY S u ξ k (i₀ k) j₁ ω * coordY S u ξ k (i₀ k) j₂ ω *
          coordY S u ξ k (i₀ k) j₃ ω ∂P k) +
      6 * ((2 - r k 2) ^ 2 * (p k : ℝ) ^ 2 * ∑ j₁ : Fin (p k), ∑ j₂ : Fin (p k),
        ∫ ω, coordY S u ξ k (i₀ k) j₁ ω * coordY S u ξ k (i₀ k) j₂ ω ∂P k) -
      3 * (2 - r k 2) ^ 4 * (p k : ℝ) ^ 4 := by
    have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
    have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
    let Ysum : Ω k → ℝ := fun ω ↦ ∑ j : Fin (p k), coordY S u ξ k (i₀ k) j ω
    let c : ℝ := (2 - r k 2) * (p k : ℝ)
    have hYsum_mem4 : MemLp Ysum 4 (P k) :=
      MeasureTheory.memLp_finsetSum Finset.univ fun j _ ↦ memLp_coordY_four h k (i₀ k) j
    have hY4 : Integrable (fun ω ↦ Ysum ω ^ 4) (P k) :=
      (hYsum_mem4.integrable_norm_pow (by decide)).mono'
        (hYsum_mem4.aestronglyMeasurable.pow 4)
        (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs, abs_pow, Real.norm_eq_abs])
    have hYsum_mem3 : MemLp Ysum (3 : ℕ) (P k) :=
      hYsum_mem4.mono_exponent (by norm_num)
    have hY3 : Integrable (fun ω ↦ Ysum ω ^ 3) (P k) :=
      (hYsum_mem3.integrable_norm_pow (by decide)).mono'
        (hYsum_mem4.aestronglyMeasurable.pow 3)
        (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs, abs_pow, Real.norm_eq_abs])
    have hYsum_mem2 : MemLp Ysum 2 (P k) := hYsum_mem4.mono_exponent (by norm_num)
    have hY2 : Integrable (fun ω ↦ Ysum ω ^ 2) (P k) := hYsum_mem2.integrable_sq
    have hY1 : Integrable Ysum (P k) := hYsum_mem4.integrable (by norm_num)
    have hEY : ∫ ω, Ysum ω ∂P k = -c := by
      have hint : ∀ j ∈ (Finset.univ : Finset (Fin (p k))),
          Integrable (coordY S u ξ k (i₀ k) j) (P k) := fun j _ ↦
        (memLp_coordY_four h k (i₀ k) j).integrable (by norm_num)
      rw [MeasureTheory.integral_finsetSum Finset.univ hint]
      simp_rw [integral_coordY h k (i₀ k) _ (hdiag k _)]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, c, r]
      ring
    have hrow_eq (ω : Ω k) : (p k : ℝ) ^ 2 * rowW P S u ξ k (i₀ k) ω ^ 4 =
        (Ysum ω + c) ^ 4 := by
      rw [rowW_eq_sum_coordY h k (hdiag k) (i₀ k) ω, mul_pow, inv_pow,
        show (√(p k : ℝ)) ^ 4 = (p k : ℝ) ^ 2 by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hp_pos.le],
        ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hp_pos.ne'), one_mul]
      congr 1
      simp only [Ysum, c, r, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hbin_pt : (fun ω ↦ (p k : ℝ) ^ 2 * rowW P S u ξ k (i₀ k) ω ^ 4) = fun ω ↦
        ((Ysum ω ^ 4 + 4 * c * Ysum ω ^ 3) + 6 * c ^ 2 * Ysum ω ^ 2) +
          4 * c ^ 3 * Ysum ω + c ^ 4 := funext fun ω ↦ by
      rw [hrow_eq ω]; ring
    have hint_lhs : ∫ ω, (p k : ℝ) ^ 2 * rowW P S u ξ k (i₀ k) ω ^ 4 ∂P k =
        (∫ ω, Ysum ω ^ 4 ∂P k) + 4 * c * (∫ ω, Ysum ω ^ 3 ∂P k) +
          6 * c ^ 2 * (∫ ω, Ysum ω ^ 2 ∂P k) - 3 * c ^ 4 := by
      have h1 := hY4.add (hY3.const_mul (4 * c))
      have h2 := h1.add (hY2.const_mul (6 * c ^ 2))
      have h3 := h2.add (hY1.const_mul (4 * c ^ 3))
      have hi1 := integral_add hY4 (hY3.const_mul (4 * c))
      have hi2 := integral_add h1 (hY2.const_mul (6 * c ^ 2))
      have hi3 := integral_add h2 (hY1.const_mul (4 * c ^ 3))
      have hi4 := integral_add h3 (integrable_const (c ^ 4))
      dsimp only [Pi.add_apply] at hi1 hi2 hi3 hi4
      rw [hbin_pt, hi4, hi3, hi2, hi1,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const, probReal_univ,
        one_smul, hEY]
      ring
    have hL4 (j : Fin (p k)) : Integrable (fun ω ↦ coordY S u ξ k (i₀ k) j ω ^ 4) (P k) :=
      ((memLp_coordY_four h k (i₀ k) j).integrable_norm_pow (by decide)).mono'
        ((aemeasurable_coordY h k (i₀ k) j).pow_const 4).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs, abs_pow, Real.norm_eq_abs])
    have hi4 (j₁ j₂ j₃ j₄ : Fin (p k)) : Integrable (fun ω ↦
        coordY S u ξ k (i₀ k) j₁ ω * coordY S u ξ k (i₀ k) j₂ ω *
          coordY S u ξ k (i₀ k) j₃ ω * coordY S u ξ k (i₀ k) j₄ ω) (P k) := by
      have hdom := ((hL4 j₁).add (hL4 j₂)).add ((hL4 j₃).add (hL4 j₄))
      have hmeas := ((((aemeasurable_coordY h k (i₀ k) j₁).mul
        (aemeasurable_coordY h k (i₀ k) j₂)).mul (aemeasurable_coordY h k (i₀ k) j₃)).mul
        (aemeasurable_coordY h k (i₀ k) j₄)).aestronglyMeasurable
      refine hdom.mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
      let a := |coordY S u ξ k (i₀ k) j₁ ω|; let b := |coordY S u ξ k (i₀ k) j₂ ω|
      let c := |coordY S u ξ k (i₀ k) j₃ ω|; let d := |coordY S u ξ k (i₀ k) j₄ ω|
      have h12 : a ^ 2 * b ^ 2 ≤ (a ^ 4 + b ^ 4) / 2 := by nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
      have h34 : c ^ 2 * d ^ 2 ≤ (c ^ 4 + d ^ 4) / 2 := by nlinarith [sq_nonneg (c ^ 2 - d ^ 2)]
      have habcd : a * b * c * d ≤ (a ^ 2 * b ^ 2 + c ^ 2 * d ^ 2) / 2 := by
        nlinarith [sq_nonneg (a * b - c * d)]
      have hnn : 0 ≤ a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 := by positivity
      have hle4 : a * b * c * d ≤ a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 := by linarith
      have h4eq (x : ℝ) : |x| ^ 4 = x ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
      dsimp only [a, b, c, d] at hle4
      rw [h4eq, h4eq, h4eq, h4eq] at hle4
      linarith
    have hs4 : ∫ ω, Ysum ω ^ 4 ∂P k =
        ∑ j₁ : Fin (p k), ∑ j₂ : Fin (p k), ∑ j₃ : Fin (p k), ∑ j₄ : Fin (p k),
          ∫ ω, coordY S u ξ k (i₀ k) j₁ ω * coordY S u ξ k (i₀ k) j₂ ω *
            coordY S u ξ k (i₀ k) j₃ ω * coordY S u ξ k (i₀ k) j₄ ω ∂P k := by
      have hpt : (fun ω ↦ Ysum ω ^ 4) = fun ω ↦
          ∑ j₁ : Fin (p k), ∑ j₂ : Fin (p k), ∑ j₃ : Fin (p k), ∑ j₄ : Fin (p k),
            coordY S u ξ k (i₀ k) j₁ ω * coordY S u ξ k (i₀ k) j₂ ω *
              coordY S u ξ k (i₀ k) j₃ ω * coordY S u ξ k (i₀ k) j₄ ω := funext fun ω ↦ by
        simp only [Ysum, pow_succ, pow_zero, one_mul, Finset.sum_mul, Finset.mul_sum]
        simp_rw [mul_assoc]
        refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦
          Finset.sum_congr rfl fun j₃ _ ↦ Finset.sum_congr rfl fun j₄ _ ↦ by ring
      rw [hpt, MeasureTheory.integral_finsetSum Finset.univ fun j₁ _ ↦
        MeasureTheory.integrable_finsetSum _ fun j₂ _ ↦
        MeasureTheory.integrable_finsetSum _ fun j₃ _ ↦
        MeasureTheory.integrable_finsetSum _ fun j₄ _ ↦ hi4 j₁ j₂ j₃ j₄]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [MeasureTheory.integral_finsetSum Finset.univ fun j₂ _ ↦
        MeasureTheory.integrable_finsetSum _ fun j₃ _ ↦
        MeasureTheory.integrable_finsetSum _ fun j₄ _ ↦ hi4 j₁ j₂ j₃ j₄]
      refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
      rw [MeasureTheory.integral_finsetSum Finset.univ fun j₃ _ ↦
        MeasureTheory.integrable_finsetSum _ fun j₄ _ ↦ hi4 j₁ j₂ j₃ j₄]
      exact Finset.sum_congr rfl fun j₃ _ ↦
        MeasureTheory.integral_finsetSum Finset.univ fun j₄ _ ↦ hi4 j₁ j₂ j₃ j₄
    have hs3 : ∫ ω, Ysum ω ^ 3 ∂P k =
        ∑ j₁ : Fin (p k), ∑ j₂ : Fin (p k), ∑ j₃ : Fin (p k),
          ∫ ω, coordY S u ξ k (i₀ k) j₁ ω * coordY S u ξ k (i₀ k) j₂ ω *
            coordY S u ξ k (i₀ k) j₃ ω ∂P k := by
      have hpt : (fun ω ↦ Ysum ω ^ 3) = fun ω ↦
          ∑ j₁ : Fin (p k), ∑ j₂ : Fin (p k), ∑ j₃ : Fin (p k),
            coordY S u ξ k (i₀ k) j₁ ω * coordY S u ξ k (i₀ k) j₂ ω *
              coordY S u ξ k (i₀ k) j₃ ω := funext fun ω ↦ by
        simp only [Ysum, pow_succ, pow_zero, one_mul, Finset.sum_mul, Finset.mul_sum]
        simp_rw [mul_assoc]
        refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦
          Finset.sum_congr rfl fun j₃ _ ↦ by ring
      have hi3 (j₁ j₂ j₃ : Fin (p k)) : Integrable (fun ω ↦
          coordY S u ξ k (i₀ k) j₁ ω * coordY S u ξ k (i₀ k) j₂ ω *
            coordY S u ξ k (i₀ k) j₃ ω) (P k) := by
        have hdom := ((hL4 j₁).add (hL4 j₂)).add ((hL4 j₃).add (integrable_const 1))
        have hmeas := (((aemeasurable_coordY h k (i₀ k) j₁).mul
          (aemeasurable_coordY h k (i₀ k) j₂)).mul
          (aemeasurable_coordY h k (i₀ k) j₃)).aestronglyMeasurable
        refine hdom.mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
        dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul, abs_mul]
        let a := |coordY S u ξ k (i₀ k) j₁ ω|; let b := |coordY S u ξ k (i₀ k) j₂ ω|
        let c := |coordY S u ξ k (i₀ k) j₃ ω|
        have h12 : a ^ 2 * b ^ 2 ≤ (a ^ 4 + b ^ 4) / 2 := by nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
        have h31 : c ^ 2 ≤ (c ^ 4 + 1) / 2 := by nlinarith [sq_nonneg (c ^ 2 - 1)]
        have habc : a * b * c ≤ (a ^ 2 * b ^ 2 + c ^ 2) / 2 := by nlinarith [sq_nonneg (a * b - c)]
        have hnn : 0 ≤ a ^ 4 + b ^ 4 + c ^ 4 + 1 := by positivity
        have hle3 : a * b * c ≤ a ^ 4 + b ^ 4 + c ^ 4 + 1 := by linarith
        have h4eq (x : ℝ) : |x| ^ 4 = x ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
        dsimp only [a, b, c] at hle3
        rw [h4eq, h4eq, h4eq] at hle3
        linarith
      rw [hpt, MeasureTheory.integral_finsetSum Finset.univ fun j₁ _ ↦
        MeasureTheory.integrable_finsetSum _ fun j₂ _ ↦
        MeasureTheory.integrable_finsetSum _ fun j₃ _ ↦ hi3 j₁ j₂ j₃]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [MeasureTheory.integral_finsetSum Finset.univ fun j₂ _ ↦
        MeasureTheory.integrable_finsetSum _ fun j₃ _ ↦ hi3 j₁ j₂ j₃]
      exact Finset.sum_congr rfl fun j₂ _ ↦
        MeasureTheory.integral_finsetSum Finset.univ fun j₃ _ ↦ hi3 j₁ j₂ j₃
    have hs2 : ∫ ω, Ysum ω ^ 2 ∂P k =
        ∑ j₁ : Fin (p k), ∑ j₂ : Fin (p k),
          ∫ ω, coordY S u ξ k (i₀ k) j₁ ω * coordY S u ξ k (i₀ k) j₂ ω ∂P k := by
      have hpt : (fun ω ↦ Ysum ω ^ 2) = fun ω ↦
          ∑ j₁ : Fin (p k), ∑ j₂ : Fin (p k),
            coordY S u ξ k (i₀ k) j₁ ω * coordY S u ξ k (i₀ k) j₂ ω := funext fun ω ↦ by
        simp only [Ysum, sq, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ mul_comm _ _
      have hi2 (j₁ j₂ : Fin (p k)) : Integrable (fun ω ↦
          coordY S u ξ k (i₀ k) j₁ ω * coordY S u ξ k (i₀ k) j₂ ω) (P k) := by
        have h2 (j : Fin (p k)) : Integrable (fun ω ↦ coordY S u ξ k (i₀ k) j ω ^ 2) (P k) :=
          (memLp_coordY_two h k (i₀ k) j).integrable_sq
        refine ((h2 j₁).add (h2 j₂)).mono' ((aemeasurable_coordY h k (i₀ k) j₁).mul
            (aemeasurable_coordY h k (i₀ k) j₂)).aestronglyMeasurable
            (Eventually.of_forall fun ω ↦ ?_)
        dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul]
        nlinarith [sq_nonneg (|coordY S u ξ k (i₀ k) j₁ ω| - |coordY S u ξ k (i₀ k) j₂ ω|),
          sq_abs (coordY S u ξ k (i₀ k) j₁ ω), sq_abs (coordY S u ξ k (i₀ k) j₂ ω)]
      rw [hpt, MeasureTheory.integral_finsetSum Finset.univ fun j₁ _ ↦
        MeasureTheory.integrable_finsetSum _ fun j₂ _ ↦ hi2 j₁ j₂]
      exact Finset.sum_congr rfl fun j₁ _ ↦
        MeasureTheory.integral_finsetSum Finset.univ fun j₂ _ ↦ hi2 j₁ j₂
    rw [integral_const_mul] at hint_lhs
    rw [hint_lhs, hs4, hs3, hs2]
    dsimp only [c]; ring
  have hrem_34 : Tendsto (fun k ↦ (-3 * (2 - r k 2) ^ 4 * (p k : ℝ) ^ 4 -
      ((4 * r k 2 - 7) * (p k : ℝ) ^ 4 + 8 * (τ - 2) * (p k : ℝ) ^ 3)) /
      ((p k : ℝ) * matEntryL4Pow (R k) ^ 2)) atTop (𝓝 0) := by
    have hr2_sub : Tendsto (fun k ↦ r k 2 - 1) atTop (𝓝 0) := by
      have ht := (tendsto_ellipticalRatio_one h 2 (by decide)).sub
        (tendsto_const_nhds (x := (1 : ℝ)))
      norm_num at ht; exact ht
    have h2_sq : Tendsto (fun k ↦ (p k : ℝ) * (r k 2 - 1) ^ 2) atTop (𝓝 0) := by
      have hprod := (tendsto_mul_ellipticalRatio_two_sub_one h).mul hr2_sub
      rw [mul_zero] at hprod
      refine hprod.congr' (Eventually.of_forall fun k ↦ ?_)
      dsimp only; ring
    have h2_cu : Tendsto (fun k ↦ (p k : ℝ) * (r k 2 - 1) ^ 3) atTop (𝓝 0) := by
      have hprod := h2_sq.mul hr2_sub
      rw [mul_zero] at hprod
      refine hprod.congr' (Eventually.of_forall fun k ↦ ?_)
      dsimp only; ring
    have h2_4 : Tendsto (fun k ↦ (p k : ℝ) * (r k 2 - 1) ^ 4) atTop (𝓝 0) := by
      have hprod := h2_cu.mul hr2_sub
      rw [mul_zero] at hprod
      refine hprod.congr' (Eventually.of_forall fun k ↦ ?_)
      dsimp only; ring
    have hpoly : Tendsto (fun k ↦ (p k : ℝ) * (-3 * (2 - r k 2) ^ 4 - (4 * r k 2 - 7)) -
        8 * (τ - 2)) atTop (𝓝 0) := by
      have hcomb := (((tendsto_ellipticalRatio_two_expansion h).const_mul 8).sub
        (h2_sq.const_mul 18)).add (h2_cu.const_mul 12) |>.sub (h2_4.const_mul 3)
      simp only [mul_zero, sub_zero, add_zero] at hcomb
      refine hcomb.congr' (Eventually.of_forall fun k ↦ ?_)
      dsimp only
      have hp_ne : (p k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (h.p_pos k)).ne'
      field_simp [hp_ne]; ring
    refine squeeze_zero_norm (fun k ↦ ?_) (by simpa only [norm_zero] using hpoly.norm)
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      show (-3 * (2 - r k 2) ^ 4 * (p k : ℝ) ^ 4 -
          ((4 * r k 2 - 7) * (p k : ℝ) ^ 4 + 8 * (τ - 2) * (p k : ℝ) ^ 3)) /
          ((p k : ℝ) * matEntryL4Pow (R k) ^ 2) =
        ((p k : ℝ) * (-3 * (2 - r k 2) ^ 4 - (4 * r k 2 - 7)) - 8 * (τ - 2)) *
          ((p k : ℝ) ^ 3 / ((p k : ℝ) * matEntryL4Pow (R k) ^ 2)) by ring,
      abs_mul, abs_of_nonneg (a := (p k : ℝ) ^ 3 / ((p k : ℝ) * matEntryL4Pow (R k) ^ 2))
        (div_nonneg (pow_nonneg (Nat.cast_nonneg _) 3)
          (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))]
    exact mul_le_of_le_one_right (abs_nonneg _) (p3_div_p_l4sq_le_one h k)
  have halt_lim : Tendsto (fun k ↦ (p k : ℝ) ^ 4 *
      ((r k 8 - 8 * r k 7 + 24 * r k 6 - 32 * r k 5 + 16 * r k 4) +
        4 * (r k 6 - 6 * r k 5 + 12 * r k 4 - 8 * r k 3) +
        6 * (r k 4 - 4 * r k 3 + 4 * r k 2) + (4 * r k 2 - 7)) /
      ((p k : ℝ) * matEntryL4Pow (R k) ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k ↦ ?_)
      (by simpa only [norm_zero] using (tendsto_ellipticalRatio_altSum_eight h).norm)
    have halt_eq : (r k 8 - 8 * r k 7 + 24 * r k 6 - 32 * r k 5 + 16 * r k 4) +
        4 * (r k 6 - 6 * r k 5 + 12 * r k 4 - 8 * r k 3) +
        6 * (r k 4 - 4 * r k 3 + 4 * r k 2) + (4 * r k 2 - 7) =
        ∑ l ∈ Finset.range 9, (-1 : ℝ) ^ l * (Nat.choose 8 l : ℝ) * r k l := by
      have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]
      have hr0 : r k 0 = 1 := ellipticalRatio_zero (P k) (p k) (ξ k (i₀ k))
      have hr1 : r k 1 = 1 := ellipticalRatio_one_eq_hm h k
      simp only [r] at hr0 hr1 ⊢
      rw [hr0, hr1]; norm_num; ring
    rw [halt_eq, Real.norm_eq_abs, Real.norm_eq_abs,
      show (p k : ℝ) ^ 4 * (∑ l ∈ Finset.range 9, (-1 : ℝ) ^ l * (Nat.choose 8 l : ℝ) * r k l) /
          ((p k : ℝ) * matEntryL4Pow (R k) ^ 2) =
        ((p k : ℝ) * ∑ l ∈ Finset.range 9, (-1 : ℝ) ^ l * (Nat.choose 8 l : ℝ) * r k l) *
          ((p k : ℝ) ^ 3 / ((p k : ℝ) * matEntryL4Pow (R k) ^ 2)) by ring,
      abs_mul, abs_of_nonneg (a := (p k : ℝ) ^ 3 / ((p k : ℝ) * matEntryL4Pow (R k) ^ 2))
        (div_nonneg (pow_nonneg (Nat.cast_nonneg _) 3)
          (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))]
    exact mul_le_of_le_one_right (abs_nonneg _) (p3_div_p_l4sq_le_one h k)
  have h4 := tendsto_combination_highMoments_four h hdiag
  have h3 := (tendsto_combination_highMoments_three h hdiag).const_mul 4
  have h2 := (tendsto_combination_highMoments_two h hdiag).const_mul 6
  have hcomb := (((h4.add h3).add h2).add hrem_34).add halt_lim
  simp only [mul_zero, add_zero] at hcomb
  refine hcomb.congr' (Eventually.of_forall fun k ↦ ?_)
  dsimp only
  rw [hpow4_eq k]
  ring

/-- Fourth-moment Lyapunov condition for `rowW` (`eq:lindeberg`):
`E[rowW^4] / (n * σ_{n,1}^4) → 0`. -/
theorem tendsto_rowW_lyapunov (h : IsEllipticalNullArray n p P S u ξ τ)
    (hdiag : ∀ k j, S k j j = 1) :
    Tendsto (fun k ↦ (∫ ω, rowW P S u ξ k ⟨0, h.n_pos k⟩ ω ^ 4 ∂P k) /
      ((n k : ℝ) * sigmaSq1 (S k) ^ 2)) atTop (𝓝 0) := by
  obtain ⟨_, _, c₂, hc₂, hp_ev⟩ := h.p_asymp_n
  have hconst_lim := (tendsto_rowW_fourth_moment_div_l4Pow h hdiag).const_mul (9 * c₂ / 64)
  rw [mul_zero] at hconst_lim
  refine squeeze_zero' (Eventually.of_forall fun k ↦ ?_) ?_ hconst_lim
  · exact div_nonneg
      (integral_nonneg fun ω ↦ by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; positivity)
      (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  · filter_upwards [hp_ev] with k ⟨_, hk2⟩
    have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (h.n_pos k)
    have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
    have hL4_pos : 0 < matEntryL4Pow (corrMatrix (S k)) :=
      lt_of_lt_of_le hp_pos (card_le_matEntryL4Pow_corrMatrix (S k))
    have hdiv_le : (p k : ℝ) / (n k : ℝ) ≤ c₂ := (div_le_iff₀ hn_pos).mpr hk2
    have hsig_sq : sigmaSq1 (S k) ^ 2 =
        64 * matEntryL4Pow (corrMatrix (S k)) ^ 2 / (9 * (p k : ℝ) ^ 2) := by
      rw [sigmaSq1_def]; ring
    rw [hsig_sq]
    have hdiv_eq : (∫ ω, rowW P S u ξ k ⟨0, h.n_pos k⟩ ω ^ 4 ∂P k) /
        ((n k : ℝ) * (64 * matEntryL4Pow (corrMatrix (S k)) ^ 2 / (9 * (p k : ℝ) ^ 2))) =
        ((p k : ℝ) / (n k : ℝ)) * (9 / 64 * ((p k : ℝ) ^ 2 *
          ∫ ω, rowW P S u ξ k ⟨0, h.n_pos k⟩ ω ^ 4 ∂P k) /
          ((p k : ℝ) * matEntryL4Pow (corrMatrix (S k)) ^ 2)) := by
      field_simp [hn_pos.ne', hp_pos.ne', hL4_pos.ne']
    rw [hdiv_eq]
    have hnn : 0 ≤ 9 / 64 * ((p k : ℝ) ^ 2 *
        ∫ ω, rowW P S u ξ k ⟨0, h.n_pos k⟩ ω ^ 4 ∂P k) /
        ((p k : ℝ) * matEntryL4Pow (corrMatrix (S k)) ^ 2) :=
      div_nonneg (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _)
        (integral_nonneg fun ω ↦ by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; positivity)))
        (mul_nonneg hp_pos.le (sq_nonneg _))
    calc ((p k : ℝ) / (n k : ℝ)) * (9 / 64 * ((p k : ℝ) ^ 2 *
          ∫ ω, rowW P S u ξ k ⟨0, h.n_pos k⟩ ω ^ 4 ∂P k) /
          ((p k : ℝ) * matEntryL4Pow (corrMatrix (S k)) ^ 2))
        ≤ c₂ * (9 / 64 * ((p k : ℝ) ^ 2 *
            ∫ ω, rowW P S u ξ k ⟨0, h.n_pos k⟩ ω ^ 4 ∂P k) /
            ((p k : ℝ) * matEntryL4Pow (corrMatrix (S k)) ^ 2)) :=
          mul_le_mul_of_nonneg_right hdiv_le hnn
      _ = 9 * c₂ / 64 * (((p k : ℝ) ^ 2 *
            ∫ ω, rowW P S u ξ k ⟨0, h.n_pos k⟩ ω ^ 4 ∂P k) /
            ((p k : ℝ) * matEntryL4Pow (corrMatrix (S k)) ^ 2)) := by ring

end RowWLyapunov

end Papers.arxiv_2408_05514
