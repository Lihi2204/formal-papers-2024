module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Wan, Wenyi Zhang, "Approaching Maximum
   Likelihood Decoding Performance via Reshuffling ORBGRAND", arXiv:2401.15946 (v3),
   https://arxiv.org/abs/2401.15946v3. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Defs
public import Papers.arxiv_2401_15946.MonotonicityAndSGRAND

/-!
# Reshuffled Querying (RS-ORBGRAND), Excess Query Formula, and Pairwise Excess Matrix

This module formalizes Section III.C, Proposition 2, and the pairwise excess-query matrix `ℛ` of
`arXiv:2401.15946v3`.

## Main declarations

* `Papers.arxiv_2401_15946.llrRankVec` and `Papers.arxiv_2401_15946.IsORBType`: Rank vector
  `r = [r_1, ..., r_n]` of LLR magnitudes `|ℓ_i|` and ORB-type ordering policies.
* `Papers.arxiv_2401_15946.orbgrandPolicy`, `Papers.arxiv_2401_15946.isORBType_orbgrandPolicy`,
  and `Papers.arxiv_2401_15946.isMeasurablePolicy_of_isORBType`: Original ORBGRAND policy, proof
  that it is of ORB-type, and Borel measurability of every ORB-type and SGRAND ordering policy.
* `Papers.arxiv_2401_15946.reshufflePerm` and `Papers.arxiv_2401_15946.rsOrbgrandPolicy`:
  Offline descending-expectation reshuffling permutation `π̃` and RS-ORBGRAND policy
  `π_RS(y) = π_base(y) ∘ π̃`, plus truncated prefix reshuffling
  `rsOrbgrandTruncPolicy` on `T₁ ≤ 2^n` queries.
* `Papers.arxiv_2401_15946.IsORBType.rsOrbgrand`,
  `Papers.arxiv_2401_15946.antitone_expectedPosterior_rsOrbgrand`, and
  `Papers.arxiv_2401_15946.expectedQueries_rsOrbgrand_le`: RS-ORBGRAND preserves the ORB-type
  property, enforces monotonically non-increasing `𝔼_Y[S_t]`, and never increases expected
  queries `Q`.
* `Papers.arxiv_2401_15946.excessQueries_eq_expected_weighted_sub`,
  `Papers.arxiv_2401_15946.sum_mul_sub_sortDesc_eq_sum_lt`, and
  `Papers.arxiv_2401_15946.excessQueries_eq_expected_inversionSum`: Proposition 2, excess expected
  queries relative to SGRAND `ΔQ = 𝔼_Y[∑_{i < j : S_i < S_j} (S_j - S_i)]`, and `0 ≤ ΔQ`.
* `Papers.arxiv_2401_15946.excessMatrix`, `Papers.arxiv_2401_15946.excessMatrix_comp_perm`,
  `Papers.arxiv_2401_15946.excessQueries_eq_sum_lowerTriangular`,
  `Papers.arxiv_2401_15946.excessMatrix_lower_le_upper_iff`, and
  `Papers.arxiv_2401_15946.excessMatrix_normalized_le_half`: Pairwise excess matrix `ℛ`,
  permutation equivariance, lower-triangular sum identity, and `ℛ_{j,i} ≤ ℛ_{i,j}` / normalized
  bound `≤ 1 / 2` after reshuffling.

## Source correspondence

* Section III.C, Proposition 2, and equation `\label{eq:m_ij}` of Li Wan and Wenyi Zhang,
  *Approaching Maximum Likelihood Decoding Performance via Reshuffling ORBGRAND*,
  `arXiv:2401.15946v3`.

## Formalization Notes

* Right-composition `π_RS(y) = π_base(y) ∘ π̃` vs. literal `π̃ ∘ π_base` (`.tex:363`) and the
  `i > j` branch index swap in Equation (8) (`\label{eq:m_ij}`, `.tex:448-455`); see
  `README.md#formalization-notes` and `Papers.arxiv_2401_15946.WitnessesAndErrata`.
-/

public section

namespace Papers.arxiv_2401_15946

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Ascending rank vector `r = [r_1, ..., r_n]` of the LLR magnitudes `|ℓ_1|, ..., |ℓ_n|`. -/
noncomputable def llrRankVec {n : ℕ} (σ : ℝ) (y : Fin n → ℝ) : Fin n → Fin n :=
  fun i ↦ (Tuple.sort (fun j : Fin n ↦ |llr σ (y j)|)).symm i

theorem llrRankVec_def {n : ℕ} (σ : ℝ) (y : Fin n → ℝ) (i : Fin n) :
    llrRankVec σ y i = (Tuple.sort (fun j : Fin n ↦ |llr σ (y j)|)).symm i := by
  simp [llrRankVec]

/-- An ordering policy `π` is of ORB-type if it depends on `y` solely through
the LLR-magnitude rank vector `r(y)`. -/
def IsORBType {n : ℕ} (σ : ℝ) (π : OrderingPolicy n) : Prop :=
  ∃ f : (Fin n → Fin n) → Equiv.Perm (Fin (2 ^ n)), ∀ y : Fin n → ℝ, π y = f (llrRankVec σ y)

theorem isORBType_def {n : ℕ} (σ : ℝ) (π : OrderingPolicy n) :
    IsORBType σ π ↔
      ∃ f : (Fin n → Fin n) → Equiv.Perm (Fin (2 ^ n)),
        ∀ y : Fin n → ℝ, π y = f (llrRankVec σ y) := by
  simp [IsORBType]

/-- Original ORBGRAND reliability metric `γ_i(y) = r_i + 1`. -/
noncomputable def orbgrandReliability {n : ℕ} (σ : ℝ) : (Fin n → ℝ) → Fin n → ℝ :=
  fun y i ↦ (llrRankVec σ y i : ℝ) + 1

@[simp]
theorem orbgrandReliability_apply {n : ℕ} (σ : ℝ) (y : Fin n → ℝ) (i : Fin n) :
    orbgrandReliability σ y i = (llrRankVec σ y i : ℝ) + 1 := by
  simp [orbgrandReliability]

/-- Original ORBGRAND ordering policy sorting error patterns by ascending
`∑_{i : e_i = 1} (r_i + 1)`. -/
noncomputable def orbgrandPolicy {n : ℕ} (σ : ℝ) (e : PatternTable n) : OrderingPolicy n :=
  reliabilityPolicy e (orbgrandReliability σ)

theorem orbgrandPolicy_def {n : ℕ} (σ : ℝ) (e : PatternTable n) :
    orbgrandPolicy σ e = reliabilityPolicy e (orbgrandReliability σ) := by
  simp [orbgrandPolicy]

theorem isORBType_orbgrandPolicy {n : ℕ} (σ : ℝ) (e : PatternTable n) :
    IsORBType σ (orbgrandPolicy σ e) := by
  refine ⟨fun r ↦ Tuple.sort (fun k : Fin (2 ^ n) ↦
    patternReliability (fun i ↦ (r i : ℝ) + 1) (e k)), fun y ↦ ?_⟩
  rw [orbgrandPolicy, reliabilityPolicy_apply]
  rfl

/-- Offline reshuffling permutation `π̃` sorting `{𝔼_Y[S_t]}` in descending order. -/
noncomputable def reshufflePerm {n : ℕ} (prior : PMF (Fin n → ZMod 2)) (σ : ℝ)
    (e : PatternTable n) (π_base : OrderingPolicy n) : Equiv.Perm (Fin (2 ^ n)) :=
  Tuple.sortDesc (fun t : Fin (2 ^ n) ↦ expectedPosterior prior σ e π_base t)

theorem reshufflePerm_def {n : ℕ} (prior : PMF (Fin n → ZMod 2)) (σ : ℝ)
    (e : PatternTable n) (π_base : OrderingPolicy n) :
    reshufflePerm prior σ e π_base =
      Tuple.sortDesc (fun t : Fin (2 ^ n) ↦ expectedPosterior prior σ e π_base t) := by
  simp [reshufflePerm]

/-- RS-ORBGRAND ordering policy `π_RS(y) = π_base(y) ∘ π̃`. -/
noncomputable def rsOrbgrandPolicy {n : ℕ} (prior : PMF (Fin n → ZMod 2)) (σ : ℝ)
    (e : PatternTable n) (π_base : OrderingPolicy n) : OrderingPolicy n :=
  fun y ↦ π_base y * reshufflePerm prior σ e π_base

theorem rsOrbgrandPolicy_def {n : ℕ} (prior : PMF (Fin n → ZMod 2)) (σ : ℝ)
    (e : PatternTable n) (π_base : OrderingPolicy n) :
    rsOrbgrandPolicy prior σ e π_base =
      fun y ↦ π_base y * reshufflePerm prior σ e π_base := by
  ext y
  simp [rsOrbgrandPolicy]

theorem isMeasurablePolicy_rsOrbgrandPolicy {n : ℕ} (prior : PMF (Fin n → ZMod 2))
    (σ : ℝ) (e : PatternTable n) {π_base : OrderingPolicy n}
    (hπ : IsMeasurablePolicy π_base) :
    IsMeasurablePolicy (rsOrbgrandPolicy prior σ e π_base) :=
  hπ.comp_perm (reshufflePerm prior σ e π_base)

/-- RS-ORBGRAND preserves the ORB-type property. -/
theorem IsORBType.rsOrbgrand {n : ℕ} (prior : PMF (Fin n → ZMod 2)) (σ : ℝ)
    (e : PatternTable n) {π_base : OrderingPolicy n} (horb : IsORBType σ π_base) :
    IsORBType σ (rsOrbgrandPolicy prior σ e π_base) := by
  obtain ⟨f, hf⟩ := horb
  refine ⟨fun r ↦ f r * reshufflePerm prior σ e π_base, fun y ↦ ?_⟩
  rw [rsOrbgrandPolicy, hf y]

/-- RS-ORBGRAND renders the expected posterior sequence `t ↦ 𝔼_Y[S_t]` monotonically
non-increasing, satisfying Corollary 1. -/
theorem antitone_expectedPosterior_rsOrbgrand {n : ℕ}
    (prior : PMF (Fin n → ZMod 2)) (σ : ℝ) (e : PatternTable n) (π_base : OrderingPolicy n) :
    Antitone (expectedPosterior prior σ e (rsOrbgrandPolicy prior σ e π_base)) := by
  have heq :
      expectedPosterior prior σ e (rsOrbgrandPolicy prior σ e π_base) =
        (fun t ↦ expectedPosterior prior σ e π_base t) ∘
          Tuple.sortDesc (fun t ↦ expectedPosterior prior σ e π_base t) := by
    ext t
    exact expectedPosterior_comp_perm prior σ e π_base (reshufflePerm prior σ e π_base) t
  rw [heq]
  exact Tuple.antitone_sortDesc _

/-- Reshuffling never increases the expected number of queries `Q(π_RS) ≤ Q(π_base)`. -/
theorem expectedQueries_rsOrbgrand_le {n : ℕ}
    (prior : PMF (Fin n → ZMod 2)) {σ : ℝ} (hσ : 0 < σ) (e : PatternTable n)
    {π_base : OrderingPolicy n} (hπ : IsMeasurablePolicy π_base) :
    expectedQueries prior σ e (rsOrbgrandPolicy prior σ e π_base) ≤
      expectedQueries prior σ e π_base := by
  rw [expectedQueries_eq_sum prior hσ e (isMeasurablePolicy_rsOrbgrandPolicy prior σ e hπ),
    expectedQueries_eq_sum prior hσ e hπ, rsOrbgrandPolicy_def]
  simp only [expectedPosterior_comp_perm, reshufflePerm]
  exact sum_mul_sortDesc_le (fun t ↦ expectedPosterior prior σ e π_base t) (Equiv.refl _)

/-- Extension of a permutation on the first `T₁` indices (`T₁ ≤ M`) to `Fin M` fixing indices
`≥ T₁`. -/
def extendPrefixPerm {M : ℕ} (T₁ : ℕ) (hT₁ : T₁ ≤ M) (τ₀ : Equiv.Perm (Fin T₁)) :
    Equiv.Perm (Fin M) where
  toFun t :=
    if h : t.val < T₁ then
      ⟨(τ₀ ⟨t.val, h⟩).val, lt_of_lt_of_le (τ₀ ⟨t.val, h⟩).isLt hT₁⟩
    else t
  invFun t :=
    if h : t.val < T₁ then
      ⟨(τ₀.symm ⟨t.val, h⟩).val, lt_of_lt_of_le (τ₀.symm ⟨t.val, h⟩).isLt hT₁⟩
    else t
  left_inv t := by
    by_cases h : t.val < T₁
    · have h2 : (τ₀ ⟨t.val, h⟩).val < T₁ := (τ₀ ⟨t.val, h⟩).isLt
      simp [h, h2]
    · simp [h]
  right_inv t := by
    by_cases h : t.val < T₁
    · have h2 : (τ₀.symm ⟨t.val, h⟩).val < T₁ := (τ₀.symm ⟨t.val, h⟩).isLt
      simp [h, h2]
    · simp [h]

theorem extendPrefixPerm_apply_of_lt {M T₁ : ℕ} (hT₁ : T₁ ≤ M) (τ₀ : Equiv.Perm (Fin T₁))
    (k : Fin T₁) :
    extendPrefixPerm T₁ hT₁ τ₀ ⟨k.val, lt_of_lt_of_le k.isLt hT₁⟩ =
      ⟨(τ₀ k).val, lt_of_lt_of_le (τ₀ k).isLt hT₁⟩ := by
  simp [extendPrefixPerm, k.isLt]

theorem extendPrefixPerm_apply_of_ge {M T₁ : ℕ} (hT₁ : T₁ ≤ M) (τ₀ : Equiv.Perm (Fin T₁))
    {t : Fin M} (ht : T₁ ≤ t.val) :
    extendPrefixPerm T₁ hT₁ τ₀ t = t := by
  simp [extendPrefixPerm, not_lt.mpr ht]

/-- Truncated prefix-reshuffling permutation sorting only the first `T₁ ≤ 2^n` expected
posteriors in descending order. -/
noncomputable def reshuffleTruncPerm {n : ℕ} (prior : PMF (Fin n → ZMod 2)) (σ : ℝ)
    (e : PatternTable n) (π_base : OrderingPolicy n) (T₁ : ℕ) (hT₁ : T₁ ≤ 2 ^ n) :
    Equiv.Perm (Fin (2 ^ n)) :=
  extendPrefixPerm T₁ hT₁
    (Tuple.sortDesc fun k : Fin T₁ ↦
      expectedPosterior prior σ e π_base ⟨k.val, lt_of_lt_of_le k.isLt hT₁⟩)

/-- Truncated-reshuffling RS-ORBGRAND policy `π_{RS, T₁}`. -/
noncomputable def rsOrbgrandTruncPolicy {n : ℕ} (prior : PMF (Fin n → ZMod 2)) (σ : ℝ)
    (e : PatternTable n) (π_base : OrderingPolicy n) (T₁ : ℕ) (hT₁ : T₁ ≤ 2 ^ n) :
    OrderingPolicy n :=
  fun y ↦ π_base y * reshuffleTruncPerm prior σ e π_base T₁ hT₁

theorem rsOrbgrandTruncPolicy_def {n : ℕ} (prior : PMF (Fin n → ZMod 2)) (σ : ℝ)
    (e : PatternTable n) (π_base : OrderingPolicy n) (T₁ : ℕ) (hT₁ : T₁ ≤ 2 ^ n) :
    rsOrbgrandTruncPolicy prior σ e π_base T₁ hT₁ =
      fun y ↦ π_base y * reshuffleTruncPerm prior σ e π_base T₁ hT₁ := by
  ext y
  simp [rsOrbgrandTruncPolicy]

theorem IsORBType.rsOrbgrandTrunc {n : ℕ} (prior : PMF (Fin n → ZMod 2)) (σ : ℝ)
    (e : PatternTable n) {π_base : OrderingPolicy n} (horb : IsORBType σ π_base)
    (T₁ : ℕ) (hT₁ : T₁ ≤ 2 ^ n) :
    IsORBType σ (rsOrbgrandTruncPolicy prior σ e π_base T₁ hT₁) := by
  obtain ⟨f, hf⟩ := horb
  refine ⟨fun r ↦ f r * reshuffleTruncPerm prior σ e π_base T₁ hT₁, fun y ↦ ?_⟩
  rw [rsOrbgrandTruncPolicy, hf y]

theorem antitone_expectedPosterior_rsOrbgrandTrunc_prefix {n : ℕ}
    (prior : PMF (Fin n → ZMod 2)) (σ : ℝ) (e : PatternTable n) (π_base : OrderingPolicy n)
    (T₁ : ℕ) (hT₁ : T₁ ≤ 2 ^ n) :
    Antitone (fun k : Fin T₁ ↦
      expectedPosterior prior σ e (rsOrbgrandTruncPolicy prior σ e π_base T₁ hT₁)
        ⟨k.val, lt_of_lt_of_le k.isLt hT₁⟩) := by
  have heq :
      (fun k : Fin T₁ ↦
        expectedPosterior prior σ e (rsOrbgrandTruncPolicy prior σ e π_base T₁ hT₁)
          ⟨k.val, lt_of_lt_of_le k.isLt hT₁⟩) =
        (fun k : Fin T₁ ↦
          expectedPosterior prior σ e π_base ⟨k.val, lt_of_lt_of_le k.isLt hT₁⟩) ∘
        Tuple.sortDesc (fun k : Fin T₁ ↦
          expectedPosterior prior σ e π_base ⟨k.val, lt_of_lt_of_le k.isLt hT₁⟩) := by
    ext k
    rw [rsOrbgrandTruncPolicy_def]
    simp only [expectedPosterior_comp_perm, reshuffleTruncPerm,
      extendPrefixPerm_apply_of_lt, Function.comp_apply]
  rw [heq]
  exact Tuple.antitone_sortDesc _

theorem expectedQueries_rsOrbgrandTrunc_le {n : ℕ}
    (prior : PMF (Fin n → ZMod 2)) {σ : ℝ} (hσ : 0 < σ) (e : PatternTable n)
    {π_base : OrderingPolicy n} (hπ : IsMeasurablePolicy π_base)
    (T₁ : ℕ) (hT₁ : T₁ ≤ 2 ^ n) :
    expectedQueries prior σ e (rsOrbgrandTruncPolicy prior σ e π_base T₁ hT₁) ≤
      expectedQueries prior σ e π_base := by
  have hmeas : IsMeasurablePolicy (rsOrbgrandTruncPolicy prior σ e π_base T₁ hT₁) :=
    hπ.comp_perm (reshuffleTruncPerm prior σ e π_base T₁ hT₁)
  rw [expectedQueries_eq_sum prior hσ e hmeas, expectedQueries_eq_sum prior hσ e hπ,
    rsOrbgrandTruncPolicy_def]
  simp only [expectedPosterior_comp_perm]
  have hsplit : ∀ f : Fin (2 ^ n) → ℝ,
      (∑ t : Fin (2 ^ n), f t) =
        (∑ k : Fin T₁, f ⟨k.val, lt_of_lt_of_le k.isLt hT₁⟩) +
          ∑ t ∈ Finset.univ.filter (fun t : Fin (2 ^ n) ↦ T₁ ≤ t.val), f t := by
    intro f
    have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun t : Fin (2 ^ n) ↦ t.val < T₁) f).symm
    have hnot :
        Finset.univ.filter (fun t : Fin (2 ^ n) ↦ ¬ t.val < T₁) =
          Finset.univ.filter (fun t : Fin (2 ^ n) ↦ T₁ ≤ t.val) := by
      ext t
      simp [not_lt]
    rw [hnot] at h1
    rw [h1]
    congr 1
    symm
    refine Finset.sum_nbij
      (fun k : Fin T₁ ↦ (⟨k.val, lt_of_lt_of_le k.isLt hT₁⟩ : Fin (2 ^ n)))
      ?_ ?_ ?_ ?_
    · intro k _
      simp [k.isLt]
    · intro k₁ _ k₂ _ h
      simp only [Fin.mk.injEq] at h
      exact Fin.ext h
    · intro t ht
      have ht' : t.val < T₁ := (Finset.mem_filter.mp ht).2
      exact ⟨⟨t.val, ht'⟩, Finset.mem_univ _, rfl⟩
    · intro k _
      rfl
  rw [hsplit, hsplit]
  have htail :
      (∑ t ∈ Finset.univ.filter (fun t : Fin (2 ^ n) ↦ T₁ ≤ t.val),
        ((t : ℝ) + 1) * expectedPosterior prior σ e π_base
          (reshuffleTruncPerm prior σ e π_base T₁ hT₁ t)) =
      ∑ t ∈ Finset.univ.filter (fun t : Fin (2 ^ n) ↦ T₁ ≤ t.val),
        ((t : ℝ) + 1) * expectedPosterior prior σ e π_base t := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht' : T₁ ≤ t.val := (Finset.mem_filter.mp ht).2
    rw [reshuffleTruncPerm, extendPrefixPerm_apply_of_ge hT₁ _ ht']
  rw [htail]
  have hprefix :
      (∑ k : Fin T₁,
        (((⟨k.val, lt_of_lt_of_le k.isLt hT₁⟩ : Fin (2 ^ n)) : ℝ) + 1) *
          expectedPosterior prior σ e π_base
            (reshuffleTruncPerm prior σ e π_base T₁ hT₁ ⟨k.val, lt_of_lt_of_le k.isLt hT₁⟩)) ≤
      ∑ k : Fin T₁,
        (((⟨k.val, lt_of_lt_of_le k.isLt hT₁⟩ : Fin (2 ^ n)) : ℝ) + 1) *
          expectedPosterior prior σ e π_base ⟨k.val, lt_of_lt_of_le k.isLt hT₁⟩ := by
    simp only [reshuffleTruncPerm, extendPrefixPerm_apply_of_lt]
    exact sum_mul_sortDesc_le
      (fun k : Fin T₁ ↦ expectedPosterior prior σ e π_base ⟨k.val, lt_of_lt_of_le k.isLt hT₁⟩)
      (Equiv.refl _)
  linarith

private theorem card_filter_lt_fin {M : ℕ} (t : Fin M) :
    (Finset.univ.filter (fun k : Fin M ↦ k < t)).card = (t : ℕ) := by
  have hbij :
      (Finset.univ.filter (fun k : Fin M ↦ k < t)).card = (Finset.range (t : ℕ)).card := by
    refine Finset.card_bij (fun (k : Fin M) _ ↦ (k : ℕ)) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hk
      exact Finset.mem_range.mpr hk
    · intro k₁ _ k₂ _ h
      exact Fin.ext h
    · intro m hm
      have hmt : m < (t : ℕ) := Finset.mem_range.mp hm
      refine ⟨⟨m, lt_trans hmt t.isLt⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hmt
  rw [hbij, Finset.card_range]

/-- Combinatorial position-inversion identity (`\label{eq:ExtraGuess1}`,
lines 413–416): in the stable descending sort `σ = Tuple.sortDesc s` with inverse `ρ = σ⁻¹`,
`t - ρ(t) = #{i < t | s(i) < s(t)} - #{j > t | s(t) < s(j)}`. -/
private theorem sub_sortDesc_symm_eq_card_sub {M : ℕ} (s : Fin M → ℝ) (t : Fin M) :
    (t : ℝ) - ((Tuple.sortDesc s).symm t : ℝ) =
      ((Finset.univ.filter (fun i : Fin M ↦ i < t ∧ s i < s t)).card : ℝ) -
      ((Finset.univ.filter (fun j : Fin M ↦ t < j ∧ s t < s j)).card : ℝ) := by
  classical
  let σ : Equiv.Perm (Fin M) := Tuple.sortDesc s
  let ρ : Equiv.Perm (Fin M) := σ.symm
  have h_pos_card : (ρ t : ℕ) = (Finset.univ.filter (fun u : Fin M ↦ ρ u < ρ t)).card := by
    have h_bij :
        (Finset.univ.filter (fun u : Fin M ↦ ρ u < ρ t)).card =
          (Finset.univ.filter (fun k : Fin M ↦ k < ρ t)).card := by
      refine Finset.card_bij (fun u _ ↦ ρ u) ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact hu
      · intro u₁ _ u₂ _ h
        exact ρ.injective h
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        refine ⟨ρ.symm k, ?_, by simp⟩
        simp [hk]
    rw [h_bij, card_filter_lt_fin]
  have h_lt_iff : ∀ u : Fin M, ρ u < ρ t ↔ s t < s u ∨ (s u = s t ∧ u < t) := by
    intro u
    have h_anti : Antitone (s ∘ σ) := Tuple.antitone_sortDesc s
    have h_stab : ∀ ⦃a b⦄, s a = s b → (a ≤ b ↔ ρ a ≤ ρ b) :=
      (Tuple.isStable_iff s σ).mp (Tuple.isStable_sortDesc s)
    constructor
    · intro hlt
      have hle_s : s t ≤ s u := by
        have h := h_anti (le_of_lt hlt)
        simp only [Function.comp_apply, ρ, Equiv.apply_symm_apply] at h
        exact h
      rcases lt_or_eq_of_le hle_s with hst | heq
      · exact Or.inl hst
      · right
        refine ⟨heq.symm, ?_⟩
        by_contra hnot
        have htu : t ≤ u := not_lt.mp hnot
        exact not_le_of_gt hlt ((h_stab heq).mp htu)
    · rintro (hst | ⟨heq, hut⟩)
      · by_contra hnot
        have hle : ρ t ≤ ρ u := not_lt.mp hnot
        have hsu : s u ≤ s t := by
          have h := h_anti hle
          simp only [Function.comp_apply, ρ, Equiv.apply_symm_apply] at h
          exact h
        exact not_lt_of_ge hsu hst
      · have hle_ρ : ρ u ≤ ρ t := (h_stab heq).mp (le_of_lt hut)
        exact lt_of_le_of_ne hle_ρ (fun h ↦ hut.ne (ρ.injective h))
  have h_part1 :
      Finset.univ.filter (fun u : Fin M ↦ ρ u < ρ t) =
        Finset.univ.filter (fun u : Fin M ↦ t < u ∧ s t < s u) ∪
          Finset.univ.filter (fun u : Fin M ↦ u < t ∧ s t ≤ s u) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    rw [h_lt_iff]
    rcases lt_trichotomy u t with hut | rfl | htu
    · constructor
      · rintro (hst | ⟨heq, _⟩)
        · exact Or.inr ⟨hut, le_of_lt hst⟩
        · exact Or.inr ⟨hut, le_of_eq heq.symm⟩
      · rintro (⟨htu, _⟩ | ⟨_, hle⟩)
        · exact absurd hut (lt_asymm htu)
        · rcases lt_or_eq_of_le hle with hst | heq
          · exact Or.inl hst
          · exact Or.inr ⟨heq.symm, hut⟩
    · simp
    · constructor
      · rintro (hst | ⟨_, hut⟩)
        · exact Or.inl ⟨htu, hst⟩
        · exact absurd htu (lt_asymm hut)
      · rintro (⟨_, hst⟩ | ⟨hut, _⟩)
        · exact Or.inl hst
        · exact absurd htu (lt_asymm hut)
  have h_disj :
      Disjoint (Finset.univ.filter (fun u : Fin M ↦ t < u ∧ s t < s u))
        (Finset.univ.filter (fun u : Fin M ↦ u < t ∧ s t ≤ s u)) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
    exact lt_asymm hu1.1 hu2.1
  have h_left_comp :
      (Finset.univ.filter (fun u : Fin M ↦ u < t ∧ s t ≤ s u)).card +
        (Finset.univ.filter (fun u : Fin M ↦ u < t ∧ s u < s t)).card = (t : ℕ) := by
    have hunion :
        Finset.univ.filter (fun u : Fin M ↦ u < t ∧ s t ≤ s u) ∪
          Finset.univ.filter (fun u : Fin M ↦ u < t ∧ s u < s t) =
            Finset.univ.filter (fun u : Fin M ↦ u < t) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        rcases le_or_gt (s t) (s u) with hle | hlt
        · exact Or.inl ⟨h, hle⟩
        · exact Or.inr ⟨h, hlt⟩
    have hdisj2 :
        Disjoint (Finset.univ.filter (fun u : Fin M ↦ u < t ∧ s t ≤ s u))
          (Finset.univ.filter (fun u : Fin M ↦ u < t ∧ s u < s t)) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
      exact not_lt_of_ge hu1.2 hu2.2
    rw [← Finset.card_union_of_disjoint hdisj2, hunion, card_filter_lt_fin]
  have h_nat :
      (ρ t : ℕ) + (Finset.univ.filter (fun i : Fin M ↦ i < t ∧ s i < s t)).card =
        (t : ℕ) + (Finset.univ.filter (fun j : Fin M ↦ t < j ∧ s t < s j)).card := by
    rw [h_pos_card, h_part1, Finset.card_union_of_disjoint h_disj]
    omega
  have h_real :
      ((ρ t : ℕ) : ℝ) + ((Finset.univ.filter (fun i : Fin M ↦ i < t ∧ s i < s t)).card : ℝ) =
        ((t : ℕ) : ℝ) + ((Finset.univ.filter (fun j : Fin M ↦ t < j ∧ s t < s j)).card : ℝ) := by
    exact_mod_cast h_nat
  dsimp only [ρ, σ] at h_real
  linarith

/-- Exact algebraic equivalence between `\label{eq:ExtraGuess1}` and `\label{eq:ExtraGuess2}`
for any finite sequence `s : Fin M → ℝ`:
`∑ t, (t + 1) (s(t) - s(sortDesc(s)(t))) = ∑_{i < j : s(i) < s(j)} (s(j) - s(i))`. -/
theorem sum_mul_sub_sortDesc_eq_sum_lt {M : ℕ} (s : Fin M → ℝ) :
    (∑ t : Fin M, ((t : ℝ) + 1) * (s t - s (Tuple.sortDesc s t))) =
      ∑ i : Fin M, ∑ j ∈ Finset.Ioi i, if s i < s j then s j - s i else 0 := by
  classical
  let σ : Equiv.Perm (Fin M) := Tuple.sortDesc s
  let ρ : Equiv.Perm (Fin M) := σ.symm
  have h_reindex :
      (∑ t : Fin M, ((t : ℝ) + 1) * s (σ t)) =
        ∑ t : Fin M, ((ρ t : ℝ) + 1) * s t := by
    refine Fintype.sum_bijective σ σ.bijective _ _ fun t ↦ ?_
    simp [ρ]
  have h_lhs :
      (∑ t : Fin M, ((t : ℝ) + 1) * (s t - s (σ t))) =
        ∑ t : Fin M, ((t : ℝ) - (ρ t : ℝ)) * s t := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, h_reindex, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ by ring
  have h_double :
      (∑ i : Fin M, ∑ j ∈ Finset.Ioi i, if s i < s j then s j - s i else 0) =
        (∑ t : Fin M,
          ((Finset.univ.filter (fun i : Fin M ↦ i < t ∧ s i < s t)).card : ℝ) * s t) -
        (∑ t : Fin M,
          ((Finset.univ.filter (fun j : Fin M ↦ t < j ∧ s t < s j)).card : ℝ) * s t) := by
    have h_split_sub :
        (∑ i : Fin M, ∑ j ∈ Finset.Ioi i, if s i < s j then s j - s i else 0) =
          (∑ i : Fin M, ∑ j ∈ Finset.Ioi i, if s i < s j then s j else 0) -
          (∑ i : Fin M, ∑ j ∈ Finset.Ioi i, if s i < s j then s i else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    rw [h_split_sub]
    congr 1
    · have h1 :
          (∑ i : Fin M, ∑ j ∈ Finset.Ioi i, if s i < s j then s j else 0) =
            ∑ i : Fin M, ∑ j : Fin M, if i < j ∧ s i < s j then s j else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        congr 1
        ext j
        simp [and_comm]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hfilt :
          (Finset.Ioi i).filter (fun j : Fin M ↦ s i < s j) =
            Finset.univ.filter (fun j : Fin M ↦ i < j ∧ s i < s j) := by
        ext j
        simp [and_comm]
      rw [hfilt]
  rw [h_lhs, h_double, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hc := sub_sortDesc_symm_eq_card_sub s t
  dsimp only [ρ, σ]
  linear_combination s t * hc

private theorem integral_finset_sum_fin {α : Type} [MeasurableSpace α]
    {μ : Measure α} {M : ℕ} (s : Finset (Fin M)) {f : Fin M → α → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
      have hsub : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      clear ih ha ha_int hf
      induction s using Finset.induction_on with
      | empty => simp
      | @insert b t hb ih2 =>
        simp only [Finset.sum_insert hb]
        exact (hsub b (Finset.mem_insert_self b t)).add
          (ih2 fun z hz ↦ hsub z (Finset.mem_insert_of_mem hz))
    rw [integral_add ha_int hs_int, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Equation `\label{eq:ExtraGuess1}`: for any two measurable ordering policies `π` and `π_SG`,
the excess expected number of queries is
`ΔQ = 𝔼_Y[∑_{t=1}^{2^n} t (S_t(π) - S_t(π_SG))]`. -/
theorem excessQueries_eq_expected_weighted_sub {n : ℕ} (prior : PMF (Fin n → ZMod 2))
    {σ : ℝ} (hσ : 0 < σ) (e : PatternTable n) {π π_SG : OrderingPolicy n}
    (hπ : IsMeasurablePolicy π) (hπ_SG : IsMeasurablePolicy π_SG) :
    expectedQueries prior σ e π - expectedQueries prior σ e π_SG =
      ∫ y, (∑ t : Fin (2 ^ n), ((t : ℝ) + 1) *
        (posteriorQueryProb prior σ e π y t - posteriorQueryProb prior σ e π_SG y t))
        ∂outputMeasure prior σ := by
  rw [expectedQueries_eq_sum prior hσ e hπ, expectedQueries_eq_sum prior hσ e hπ_SG]
  have h_int_diff : ∀ t : Fin (2 ^ n),
      Integrable (fun y ↦ ((t : ℝ) + 1) *
        (posteriorQueryProb prior σ e π y t - posteriorQueryProb prior σ e π_SG y t))
        (outputMeasure prior σ) := by
    intro t
    refine Integrable.of_bound
      ((measurable_const.mul ((measurable_posteriorQueryProb prior σ e hπ t).sub
        (measurable_posteriorQueryProb prior σ e hπ_SG t))).aestronglyMeasurable)
      ((t : ℝ) + 1) (Filter.Eventually.of_forall fun y ↦ ?_)
    have hp1 := posteriorQueryProb_nonneg prior hσ e π y t
    have hp2 := posteriorQueryProb_le_one prior hσ e π y t
    have hq1 := posteriorQueryProb_nonneg prior hσ e π_SG y t
    have hq2 := posteriorQueryProb_le_one prior hσ e π_SG y t
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [abs_le]
    refine ⟨?_, ?_⟩ <;> linarith
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ t : Fin (2 ^ n),
      ((t : ℝ) + 1) * expectedPosterior prior σ e π t -
        ((t : ℝ) + 1) * expectedPosterior prior σ e π_SG t =
        ∫ y, ((t : ℝ) + 1) *
          (posteriorQueryProb prior σ e π y t - posteriorQueryProb prior σ e π_SG y t)
          ∂outputMeasure prior σ := by
    intro t
    rw [expectedPosterior_def, expectedPosterior_def, ← mul_sub,
      ← integral_sub
        (Integrable.of_bound
          (measurable_posteriorQueryProb prior σ e hπ t).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun y ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (posteriorQueryProb_nonneg prior hσ e π y t)]
            exact posteriorQueryProb_le_one prior hσ e π y t))
        (Integrable.of_bound
          (measurable_posteriorQueryProb prior σ e hπ_SG t).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun y ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (posteriorQueryProb_nonneg prior hσ e π_SG y t)]
            exact posteriorQueryProb_le_one prior hσ e π_SG y t)),
      integral_const_mul]
  simp_rw [hterm]
  exact (integral_finset_sum_fin Finset.univ (fun t _ ↦ h_int_diff t)).symm

/-- **Proposition 2**:
For any measurable ordering policy `π` and any SGRAND-ordered policy `π_SG`, under i.i.d. uniform
codeword bits over the BPSK-AWGN channel (`σ > 0`), the expectation of the excess number of
queries compared with SGRAND is
`ΔQ = 𝔼_Y[∑_{1 ≤ i < j ≤ 2^n : S_i < S_j} (S_j - S_i)]`. -/
theorem excessQueries_eq_expected_inversionSum {n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (e : PatternTable n) {π π_SG : OrderingPolicy n}
    (hπ : IsMeasurablePolicy π) (hπ_SG : IsMeasurablePolicy π_SG)
    (hSG : IsSGRANDOrdered σ e π_SG) :
    expectedQueries (PMF.uniformFintype (Fin n → ZMod 2)) σ e π -
      expectedQueries (PMF.uniformFintype (Fin n → ZMod 2)) σ e π_SG =
      ∫ y, (∑ i : Fin (2 ^ n), ∑ j ∈ Finset.Ioi i,
        if posteriorQueryProb (PMF.uniformFintype (Fin n → ZMod 2)) σ e π y i <
            posteriorQueryProb (PMF.uniformFintype (Fin n → ZMod 2)) σ e π y j then
          posteriorQueryProb (PMF.uniformFintype (Fin n → ZMod 2)) σ e π y j -
            posteriorQueryProb (PMF.uniformFintype (Fin n → ZMod 2)) σ e π y i
        else 0) ∂outputMeasure (PMF.uniformFintype (Fin n → ZMod 2)) σ := by
  let prior := PMF.uniformFintype (Fin n → ZMod 2)
  rw [excessQueries_eq_expected_weighted_sub prior hσ e hπ hπ_SG]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  have hsg_y := posteriorQueryProb_sgrand_eq_sortDesc hσ e hSG π y
  have hsg_yt : ∀ t : Fin (2 ^ n),
      posteriorQueryProb prior σ e π_SG y t =
        posteriorQueryProb prior σ e π y
          (Tuple.sortDesc (posteriorQueryProb prior σ e π y) t) :=
    fun t ↦ congrFun hsg_y t
  simp_rw [hsg_yt]
  exact sum_mul_sub_sortDesc_eq_sum_lt (posteriorQueryProb prior σ e π y)

/-- Non-negativity of excess queries `0 ≤ ΔQ`: SGRAND achieves the minimum expected number of
queries among all measurable ordering policies. -/
theorem excessQueries_nonneg {n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (e : PatternTable n) {π π_SG : OrderingPolicy n}
    (hπ : IsMeasurablePolicy π) (hπ_SG : IsMeasurablePolicy π_SG)
    (hSG : IsSGRANDOrdered σ e π_SG) :
    0 ≤ expectedQueries (PMF.uniformFintype (Fin n → ZMod 2)) σ e π -
      expectedQueries (PMF.uniformFintype (Fin n → ZMod 2)) σ e π_SG := by
  rw [excessQueries_eq_expected_inversionSum hσ e hπ hπ_SG hSG]
  refine integral_nonneg fun y ↦ ?_
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs with hlt
  · exact sub_nonneg.mpr (le_of_lt hlt)
  · exact le_rfl

/-- Equation `\label{eq:m_ij}` (with the `i > j` index-swap typo repaired; see
`README.md#formalization-notes`):
the `2^n × 2^n` pairwise excess matrix `ℛ` with entries
`ℛ_{j, i} = 𝔼_Y[(S_j - S_i) 1(S_i < S_j)]` for all `j ≠ i` and `0` on the diagonal (so for
`i < j`, `ℛ_{j, i} = 𝔼_Y[(S_j - S_i) 1(S_i < S_j)]` and
`ℛ_{i, j} = 𝔼_Y[(S_i - S_j) 1(S_j < S_i)]`). -/
noncomputable def excessMatrix {n : ℕ} (prior : PMF (Fin n → ZMod 2)) (σ : ℝ)
    (e : PatternTable n) (π : OrderingPolicy n) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ :=
  Matrix.of fun row col : Fin (2 ^ n) ↦
    if row = col then 0
    else
      ∫ y, (if posteriorQueryProb prior σ e π y col < posteriorQueryProb prior σ e π y row then
        posteriorQueryProb prior σ e π y row - posteriorQueryProb prior σ e π y col else 0)
        ∂outputMeasure prior σ

theorem excessMatrix_apply_of_lt {n : ℕ} (prior : PMF (Fin n → ZMod 2)) (σ : ℝ)
    (e : PatternTable n) (π : OrderingPolicy n) {i j : Fin (2 ^ n)} (hij : i < j) :
    excessMatrix prior σ e π j i =
      ∫ y, (if posteriorQueryProb prior σ e π y i < posteriorQueryProb prior σ e π y j then
        posteriorQueryProb prior σ e π y j - posteriorQueryProb prior σ e π y i else 0)
        ∂outputMeasure prior σ := by
  simp [excessMatrix, hij.ne']

theorem excessMatrix_apply_of_gt {n : ℕ} (prior : PMF (Fin n → ZMod 2)) (σ : ℝ)
    (e : PatternTable n) (π : OrderingPolicy n) {i j : Fin (2 ^ n)} (hij : i < j) :
    excessMatrix prior σ e π i j =
      ∫ y, (if posteriorQueryProb prior σ e π y j < posteriorQueryProb prior σ e π y i then
        posteriorQueryProb prior σ e π y i - posteriorQueryProb prior σ e π y j else 0)
        ∂outputMeasure prior σ := by
  simp [excessMatrix, hij.ne]

theorem excessMatrix_comp_perm {n : ℕ} (prior : PMF (Fin n → ZMod 2)) (σ : ℝ)
    (e : PatternTable n) (π : OrderingPolicy n) (τ : Equiv.Perm (Fin (2 ^ n)))
    (j i : Fin (2 ^ n)) :
    excessMatrix prior σ e (fun y ↦ π y * τ) j i = excessMatrix prior σ e π (τ j) (τ i) := by
  simp [excessMatrix, posteriorQueryProb_def]

private theorem integrable_pair_excess {n : ℕ} (prior : PMF (Fin n → ZMod 2))
    {σ : ℝ} (hσ : 0 < σ) (e : PatternTable n) {π : OrderingPolicy n}
    (hπ : IsMeasurablePolicy π) (i j : Fin (2 ^ n)) :
    Integrable (fun y ↦
      if posteriorQueryProb prior σ e π y i < posteriorQueryProb prior σ e π y j then
        posteriorQueryProb prior σ e π y j - posteriorQueryProb prior σ e π y i
      else 0) (outputMeasure prior σ) := by
  have hm : Measurable (fun y ↦
      if posteriorQueryProb prior σ e π y i < posteriorQueryProb prior σ e π y j then
        posteriorQueryProb prior σ e π y j - posteriorQueryProb prior σ e π y i
      else 0) :=
    Measurable.ite
      (measurableSet_lt (measurable_posteriorQueryProb prior σ e hπ i)
        (measurable_posteriorQueryProb prior σ e hπ j))
      ((measurable_posteriorQueryProb prior σ e hπ j).sub
        (measurable_posteriorQueryProb prior σ e hπ i))
      measurable_const
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun y ↦ ?_)
  have hi0 := posteriorQueryProb_nonneg prior hσ e π y i
  have hj0 := posteriorQueryProb_nonneg prior hσ e π y j
  have hj1 := posteriorQueryProb_le_one prior hσ e π y j
  rw [Real.norm_eq_abs]
  split_ifs with hlt
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_lt hlt))]
    linarith
  · simp

/-- `ΔQ` equals the sum of the strictly lower-triangular entries `∑_{i < j} ℛ_{j, i}`
(line 455). -/
theorem excessQueries_eq_sum_lowerTriangular {n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (e : PatternTable n) {π π_SG : OrderingPolicy n}
    (hπ : IsMeasurablePolicy π) (hπ_SG : IsMeasurablePolicy π_SG)
    (hSG : IsSGRANDOrdered σ e π_SG) :
    expectedQueries (PMF.uniformFintype (Fin n → ZMod 2)) σ e π -
      expectedQueries (PMF.uniformFintype (Fin n → ZMod 2)) σ e π_SG =
      ∑ i : Fin (2 ^ n), ∑ j ∈ Finset.Ioi i,
        excessMatrix (PMF.uniformFintype (Fin n → ZMod 2)) σ e π j i := by
  let prior := PMF.uniformFintype (Fin n → ZMod 2)
  rw [excessQueries_eq_expected_inversionSum hσ e hπ hπ_SG hSG]
  have h_inner : ∀ i : Fin (2 ^ n),
      (∫ y, ∑ j ∈ Finset.Ioi i,
        (if posteriorQueryProb prior σ e π y i < posteriorQueryProb prior σ e π y j then
          posteriorQueryProb prior σ e π y j - posteriorQueryProb prior σ e π y i
        else 0) ∂outputMeasure prior σ) =
      ∑ j ∈ Finset.Ioi i, excessMatrix prior σ e π j i := by
    intro i
    rw [integral_finset_sum_fin (Finset.Ioi i) (fun j _ ↦ integrable_pair_excess prior hσ e hπ i j)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [excessMatrix_apply_of_lt prior σ e π (Finset.mem_Ioi.mp hj)]
  rw [integral_finset_sum_fin Finset.univ (fun i _ ↦ ?_)]
  · exact Finset.sum_congr rfl fun i _ ↦ h_inner i
  · clear h_inner
    induction Finset.Ioi i using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (integrable_pair_excess prior hσ e hπ i a).add ih

/-- Skew-difference identity for `ℛ`: for `i < j`,
`ℛ_{j, i} - ℛ_{i, j} = 𝔼_Y[S_j] - 𝔼_Y[S_i]`. -/
theorem excessMatrix_sub_transpose {n : ℕ} (prior : PMF (Fin n → ZMod 2))
    {σ : ℝ} (hσ : 0 < σ) (e : PatternTable n) {π : OrderingPolicy n}
    (hπ : IsMeasurablePolicy π) {i j : Fin (2 ^ n)} (hij : i < j) :
    excessMatrix prior σ e π j i - excessMatrix prior σ e π i j =
      expectedPosterior prior σ e π j - expectedPosterior prior σ e π i := by
  rw [excessMatrix_apply_of_lt prior σ e π hij, excessMatrix_apply_of_gt prior σ e π hij,
    ← integral_sub (integrable_pair_excess prior hσ e hπ i j)
      (integrable_pair_excess prior hσ e hπ j i)]
  have h_ptwise : ∀ y : Fin n → ℝ,
      ((if posteriorQueryProb prior σ e π y i < posteriorQueryProb prior σ e π y j then
          posteriorQueryProb prior σ e π y j - posteriorQueryProb prior σ e π y i else 0) -
       (if posteriorQueryProb prior σ e π y j < posteriorQueryProb prior σ e π y i then
          posteriorQueryProb prior σ e π y i - posteriorQueryProb prior σ e π y j else 0)) =
        posteriorQueryProb prior σ e π y j - posteriorQueryProb prior σ e π y i := by
    intro y
    rcases lt_trichotomy (posteriorQueryProb prior σ e π y i)
      (posteriorQueryProb prior σ e π y j) with hlt | heq | hgt
    · simp [hlt, not_lt.mpr (le_of_lt hlt)]
    · simp [heq]
    · simp [hgt, not_lt.mpr (le_of_lt hgt)]
  simp_rw [h_ptwise]
  rw [expectedPosterior_def, expectedPosterior_def,
    integral_sub
      (Integrable.of_bound (measurable_posteriorQueryProb prior σ e hπ j).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (posteriorQueryProb_nonneg prior hσ e π y j)]
          exact posteriorQueryProb_le_one prior hσ e π y j))
      (Integrable.of_bound (measurable_posteriorQueryProb prior σ e hπ i).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (posteriorQueryProb_nonneg prior hσ e π y i)]
          exact posteriorQueryProb_le_one prior hσ e π y i))]

/-- Lower-vs-upper triangle criterion for `ℛ` (line 455 & Figure 1): for `i < j`,
`ℛ_{j, i} ≤ ℛ_{i, j}` if and only if `𝔼_Y[S_j] ≤ 𝔼_Y[S_i]`; in particular, after reshuffling
(`rsOrbgrandPolicy`), `ℛ_{j, i} ≤ ℛ_{i, j}` holds for all `i < j` and the normalized
lower-triangular entry `ℛ_{j, i} / (ℛ_{j, i} + ℛ_{i, j})` is at most `1 / 2`. -/
theorem excessMatrix_lower_le_upper_iff {n : ℕ} (prior : PMF (Fin n → ZMod 2))
    {σ : ℝ} (hσ : 0 < σ) (e : PatternTable n) {π : OrderingPolicy n}
    (hπ : IsMeasurablePolicy π) {i j : Fin (2 ^ n)} (hij : i < j) :
    excessMatrix prior σ e π j i ≤ excessMatrix prior σ e π i j ↔
      expectedPosterior prior σ e π j ≤ expectedPosterior prior σ e π i := by
  have hdiff := excessMatrix_sub_transpose prior hσ e hπ hij
  constructor <;> intro h <;> linarith

theorem excessMatrix_rsOrbgrand_lower_le_upper {n : ℕ} (prior : PMF (Fin n → ZMod 2))
    {σ : ℝ} (hσ : 0 < σ) (e : PatternTable n) {π_base : OrderingPolicy n}
    (hπ : IsMeasurablePolicy π_base) {i j : Fin (2 ^ n)} (hij : i < j) :
    excessMatrix prior σ e (rsOrbgrandPolicy prior σ e π_base) j i ≤
      excessMatrix prior σ e (rsOrbgrandPolicy prior σ e π_base) i j := by
  rw [excessMatrix_lower_le_upper_iff prior hσ e
    (isMeasurablePolicy_rsOrbgrandPolicy prior σ e hπ) hij]
  exact antitone_expectedPosterior_rsOrbgrand prior σ e π_base (le_of_lt hij)

theorem excessMatrix_normalized_le_half {n : ℕ} (prior : PMF (Fin n → ZMod 2))
    {σ : ℝ} (hσ : 0 < σ) (e : PatternTable n) {π_base : OrderingPolicy n}
    (hπ : IsMeasurablePolicy π_base) {i j : Fin (2 ^ n)} (hij : i < j)
    (hpos : 0 < excessMatrix prior σ e (rsOrbgrandPolicy prior σ e π_base) j i +
      excessMatrix prior σ e (rsOrbgrandPolicy prior σ e π_base) i j) :
    excessMatrix prior σ e (rsOrbgrandPolicy prior σ e π_base) j i /
      (excessMatrix prior σ e (rsOrbgrandPolicy prior σ e π_base) j i +
        excessMatrix prior σ e (rsOrbgrandPolicy prior σ e π_base) i j) ≤ 1 / 2 := by
  have hle := excessMatrix_rsOrbgrand_lower_le_upper prior hσ e hπ hij
  rw [div_le_div_iff₀ hpos zero_lt_two]
  linarith

private theorem measurable_abs_llr {n : ℕ} (σ : ℝ) (i : Fin n) :
    Measurable (fun y : Fin n → ℝ ↦ |llr σ (y i)|) := by
  have h : (fun y : Fin n → ℝ ↦ |llr σ (y i)|) =
      fun y ↦ |Real.log (awgnDensity σ 0 (y i) / awgnDensity σ 1 (y i))| := by
    ext y
    rw [llr_def]
  rw [h]
  simp_rw [awgnDensity_def]
  fun_prop

/-- Every ORB-type ordering policy is Borel measurable. -/
theorem isMeasurablePolicy_of_isORBType {n : ℕ} {σ : ℝ} {π : OrderingPolicy n}
    (horb : IsORBType σ π) : IsMeasurablePolicy π := by
  classical
  obtain ⟨f, hf⟩ := horb
  have h_sort_meas : ∀ τ : Equiv.Perm (Fin n),
      MeasurableSet {y : Fin n → ℝ | Tuple.sort (fun j : Fin n ↦ |llr σ (y j)|) = τ} := by
    intro τ
    have heq :
        {y : Fin n → ℝ | Tuple.sort (fun j : Fin n ↦ |llr σ (y j)|) = τ} =
          ⋂ k₁ : Fin n, ⋂ k₂ : Fin n,
            if τ.symm k₁ ≤ τ.symm k₂ then
              if k₁ ≤ k₂ then
                {y : Fin n → ℝ | |llr σ (y k₁)| ≤ |llr σ (y k₂)|}
              else
                {y : Fin n → ℝ | |llr σ (y k₁)| < |llr σ (y k₂)|}
            else Set.univ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      rw [eq_comm, Tuple.eq_sort_iff, Tuple.isStable_iff]
      constructor
      · rintro ⟨hmono, hstab⟩ k₁ k₂
        split_ifs with hρ hk
        · have h := hmono hρ
          simp only [Function.comp_apply, Equiv.apply_symm_apply] at h
          exact h
        · have hle : |llr σ (y k₁)| ≤ |llr σ (y k₂)| := by
            have h := hmono hρ
            simp only [Function.comp_apply, Equiv.apply_symm_apply] at h
            exact h
          refine lt_of_le_of_ne hle fun heq_r ↦ hk ((hstab heq_r).mpr hρ)
        · trivial
      · intro hall
        refine ⟨?_, ?_⟩
        · intro a b hab
          have h := hall (τ a) (τ b)
          simp only [Equiv.symm_apply_apply, hab, ↓reduceIte] at h
          split_ifs at h with hτab
          · exact h
          · exact le_of_lt h
        · intro k₁ k₂ heq_r
          refine ⟨fun hk ↦ ?_, fun hρ ↦ ?_⟩
          · by_contra hnot
            have h := hall k₂ k₁
            have hρ' : τ.symm k₂ ≤ τ.symm k₁ := le_of_lt (not_le.mp hnot)
            have hk' : ¬ k₂ ≤ k₁ :=
              not_le_of_gt (lt_of_le_of_ne hk fun h_eq ↦ by subst h_eq; exact hnot le_rfl)
            simp only [hρ', hk', ↓reduceIte, Set.mem_ofPred_eq] at h
            linarith
          · by_contra hnot
            have h := hall k₁ k₂
            have hρ_symm : (Equiv.symm τ) k₁ ≤ (Equiv.symm τ) k₂ := hρ
            simp only [hρ_symm, hnot, ↓reduceIte, Set.mem_ofPred_eq] at h
            linarith
    rw [heq]
    refine MeasurableSet.iInter fun k₁ ↦ MeasurableSet.iInter fun k₂ ↦ ?_
    split_ifs
    · exact measurableSet_le (measurable_abs_llr σ k₁) (measurable_abs_llr σ k₂)
    · exact measurableSet_lt (measurable_abs_llr σ k₁) (measurable_abs_llr σ k₂)
    · exact MeasurableSet.univ
  rw [isMeasurablePolicy_def]
  intro σ₀
  have hlevel :
      {y : Fin n → ℝ | π y = σ₀} =
        ⋃ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin n) ↦ f (fun i ↦ τ.symm i) = σ₀),
          {y : Fin n → ℝ | Tuple.sort (fun j : Fin n ↦ |llr σ (y j)|) = τ} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      exists_prop, hf y]
    constructor
    · intro h
      exact ⟨Tuple.sort (fun j : Fin n ↦ |llr σ (y j)|), h, rfl⟩
    · rintro ⟨τ, hτ, rfl⟩
      exact hτ
  rw [hlevel]
  exact Finset.measurableSet_biUnion _ fun τ _ ↦ h_sort_meas τ

/-- The original ORBGRAND ordering policy is Borel measurable. -/
theorem isMeasurablePolicy_orbgrandPolicy {n : ℕ} (σ : ℝ) (e : PatternTable n) :
    IsMeasurablePolicy (orbgrandPolicy σ e) :=
  isMeasurablePolicy_of_isORBType (isORBType_orbgrandPolicy σ e)

/-- The SGRAND ordering policy is Borel measurable. -/
theorem isMeasurablePolicy_sgrandPolicy {n : ℕ} (σ : ℝ) (e : PatternTable n) :
    IsMeasurablePolicy (sgrandPolicy σ e) := by
  classical
  rw [isMeasurablePolicy_def]
  intro σ₀
  have h_rel : ∀ k : Fin (2 ^ n),
      Measurable (fun y : Fin n → ℝ ↦ patternReliability (sgrandReliability σ y) (e k)) := by
    intro k
    simp_rw [patternReliability_def, sgrandReliability_apply]
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    by_cases hi : e k i = 1
    · simp [hi, measurable_abs_llr σ i]
    · simp [hi]
  have heq :
      {y : Fin n → ℝ | sgrandPolicy σ e y = σ₀} =
        ⋂ k₁ : Fin (2 ^ n), ⋂ k₂ : Fin (2 ^ n),
          if σ₀.symm k₁ ≤ σ₀.symm k₂ then
            if k₁ ≤ k₂ then
              {y : Fin n → ℝ |
                patternReliability (sgrandReliability σ y) (e k₁) ≤
                  patternReliability (sgrandReliability σ y) (e k₂)}
            else
              {y : Fin n → ℝ |
                patternReliability (sgrandReliability σ y) (e k₁) <
                  patternReliability (sgrandReliability σ y) (e k₂)}
          else Set.univ := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, sgrandPolicy_def, reliabilityPolicy_apply]
    rw [eq_comm, Tuple.eq_sort_iff, Tuple.isStable_iff]
    constructor
    · rintro ⟨hmono, hstab⟩ k₁ k₂
      split_ifs with hρ hk
      · have h := hmono hρ
        simp only [Function.comp_apply, Equiv.apply_symm_apply] at h
        exact h
      · have hle :
            patternReliability (sgrandReliability σ y) (e k₁) ≤
              patternReliability (sgrandReliability σ y) (e k₂) := by
          have h := hmono hρ
          simp only [Function.comp_apply, Equiv.apply_symm_apply] at h
          exact h
        refine lt_of_le_of_ne hle fun heq_r ↦ hk ((hstab heq_r).mpr hρ)
      · trivial
    · intro hall
      refine ⟨?_, ?_⟩
      · intro a b hab
        have h := hall (σ₀ a) (σ₀ b)
        simp only [Equiv.symm_apply_apply, hab, ↓reduceIte] at h
        split_ifs at h with hσab
        · exact h
        · exact le_of_lt h
      · intro k₁ k₂ heq_r
        refine ⟨fun hk ↦ ?_, fun hρ ↦ ?_⟩
        · by_contra hnot
          have h := hall k₂ k₁
          have hρ' : σ₀.symm k₂ ≤ σ₀.symm k₁ := le_of_lt (not_le.mp hnot)
          have hk' : ¬ k₂ ≤ k₁ :=
            not_le_of_gt (lt_of_le_of_ne hk fun h_eq ↦ by subst h_eq; exact hnot le_rfl)
          simp only [hρ', hk', ↓reduceIte, Set.mem_ofPred_eq] at h
          linarith
        · by_contra hnot
          have h := hall k₁ k₂
          have hρ_symm : (Equiv.symm σ₀) k₁ ≤ (Equiv.symm σ₀) k₂ := hρ
          simp only [hρ_symm, hnot, ↓reduceIte, Set.mem_ofPred_eq] at h
          linarith
  rw [heq]
  refine MeasurableSet.iInter fun k₁ ↦ MeasurableSet.iInter fun k₂ ↦ ?_
  split_ifs
  · exact measurableSet_le (h_rel k₁) (h_rel k₂)
  · exact measurableSet_lt (h_rel k₁) (h_rel k₂)
  · exact MeasurableSet.univ

end Papers.arxiv_2401_15946
