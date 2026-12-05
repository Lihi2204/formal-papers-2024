module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Wan, Wenyi Zhang, "Approaching Maximum
   Likelihood Decoding Performance via Reshuffling ORBGRAND", arXiv:2401.15946 (v1),
   https://arxiv.org/abs/2401.15946v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15946.SearchProblem

import PaperLib.Analysis.Convex.ArrangementOrder

/-!
# Monotonicity of Optimal Search Policies and Equivalence with SGRAND

This module formalizes Corollary 1 and Proposition 1 of `arXiv:2401.15946v1`, establishing:

1. Any ordering policy minimizing the expected number of queries `Q` renders the expected
   posterior query sequence `t ↦ 𝔼_Y[S_t]` monotonically non-increasing (`Antitone`).
2. An ordering policy `π` renders the realized posterior query sequence `t ↦ s_t(y)` monotonically
   non-increasing for each channel output `y` if and only if `π` is an SGRAND ordering policy
   induced by the reliability vector `γ_i(y) = |ℓ_i(y)|`.

## Main declarations

* `Papers.arxiv_2401_15946.antitone_of_min_weighted_sum`: Swap characterization showing that if
  `∑ t, (t + 1) a_t ≤ ∑ t, (t + 1) a_{τ(t)}` for all permutations `τ`, then `Antitone a`.
* `Papers.arxiv_2401_15946.sum_mul_sortDesc_le`: Rearrangement inequality showing that sorting
  `a` in descending order minimizes `∑ t, (t + 1) a_{τ(t)}`.
* `Papers.arxiv_2401_15946.expectedPosterior_antitone_of_isMinReshuffling` and
  `Papers.arxiv_2401_15946.expectedPosterior_antitone_of_isMinGlobal`: Corollary 1, monotonicity of
  `𝔼_Y[S_t]` for `Q`-minimizing policies.
* `Papers.arxiv_2401_15946.sgrandReliability`, `Papers.arxiv_2401_15946.IsSGRANDOrdered`,
  and `Papers.arxiv_2401_15946.sgrandPolicy`: SGRAND reliability metric `γ_i(y) = |ℓ_i(y)|` and
  ordering policy.
* `Papers.arxiv_2401_15946.antitone_posteriorQueryProb_iff_isSGRANDOrdered`: Proposition 1,
  equivalence between `Antitone (s_t(y))` for every `y` and SGRAND ordering.
* `Papers.arxiv_2401_15946.posteriorQueryProb_sgrand_eq_sortDesc`: Every SGRAND policy realizes
  the descending sort `s(y) ∘ Tuple.sortDesc (s(y))` of any policy's posterior probabilities.

## Source correspondence

* Corollary 1 and Proposition 1 of
  Li Wan and Wenyi Zhang, *Approaching Maximum Likelihood Decoding Performance via Reshuffling
  ORBGRAND*, `arXiv:2401.15946v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_15946

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- Swap-optimality lemma: if `∑ t, (t + 1) a_t ≤ ∑ t, (t + 1) a_{τ(t)}` for every permutation
`τ : Equiv.Perm (Fin M)`, then `a` is monotonically non-increasing (`Antitone a`). -/
theorem antitone_of_min_weighted_sum {M : ℕ} (a : Fin M → ℝ)
    (hmin : ∀ τ : Equiv.Perm (Fin M),
      ∑ t : Fin M, ((t : ℝ) + 1) * a t ≤ ∑ t : Fin M, ((t : ℝ) + 1) * a (τ t)) :
    Antitone a := by
  intro t₁ t₂ ht
  rcases eq_or_lt_of_le ht with rfl | hlt
  · exact le_rfl
  · by_contra hnot
    push Not at hnot
    have hswap := hmin (Equiv.swap t₁ t₂)
    have hdiff :
        (∑ t : Fin M, ((t : ℝ) + 1) * a (Equiv.swap t₁ t₂ t)) -
          (∑ t : Fin M, ((t : ℝ) + 1) * a t) =
            -((t₂ : ℝ) - (t₁ : ℝ)) * (a t₂ - a t₁) := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ t : Fin M,
          ((t : ℝ) + 1) * a (Equiv.swap t₁ t₂ t) - ((t : ℝ) + 1) * a t =
            (if t = t₁ then ((t₁ : ℝ) + 1) * (a t₂ - a t₁) else 0) +
            (if t = t₂ then ((t₂ : ℝ) + 1) * (a t₁ - a t₂) else 0) := by
        intro t
        by_cases h1 : t = t₁
        · have hne2 : ¬ t = t₂ := fun h2 ↦ hlt.ne (h1.symm.trans h2)
          rw [h1, Equiv.swap_apply_left,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
            ite_eq_right_iff.mpr fun h ↦ absurd (h1 ▸ h) hne2]
          ring
        · by_cases h2 : t = t₂
          · rw [h2, Equiv.swap_apply_right,
              ite_eq_right_iff.mpr fun h ↦ absurd (h2 ▸ h) h1,
              ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
            ring
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2,
              ite_eq_right_iff.mpr fun h ↦ absurd h h1,
              ite_eq_right_iff.mpr fun h ↦ absurd h h2]
            ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true]
      ring
    have hlt_real : (t₁ : ℝ) < (t₂ : ℝ) := Nat.cast_lt.mpr hlt
    have hneg : -((t₂ : ℝ) - (t₁ : ℝ)) * (a t₂ - a t₁) < 0 := by
      nlinarith
    linarith

/-- Rearrangement inequality for descending-sorted sequences (`Tuple.sortDesc`):
`∑ t, (t + 1) a_{sortDesc(a)(t)} ≤ ∑ t, (t + 1) a_{τ(t)}` for any permutation `τ`. -/
theorem sum_mul_sortDesc_le {M : ℕ} (a : Fin M → ℝ) (τ : Equiv.Perm (Fin M)) :
    ∑ t : Fin M, ((t : ℝ) + 1) * a (Tuple.sortDesc a t) ≤
      ∑ t : Fin M, ((t : ℝ) + 1) * a (τ t) := by
  let w : Fin M → ℝ := fun t ↦ (t : ℝ) + 1
  have hw_mono : Monotone w := by
    intro i j hij
    dsimp [w]
    have hij' : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
    linarith
  have hinc_w : TauCeti.incSort w = w := by
    rw [TauCeti.incSort_def, Tuple.sort_eq_refl_iff_monotone.mpr hw_mono]
    rfl
  have hdec_eq : TauCeti.decSort (a ∘ τ) = a ∘ Tuple.sortDesc a := by
    rw [TauCeti.decSort_def, TauCeti.incSort_def, Function.comp_assoc,
      Tuple.comp_sort_comp_rev_eq_comp_sortDesc,
      Tuple.comp_perm_comp_sortDesc_eq_comp_sortDesc]
  have hrearr := TauCeti.sum_mul_incSort_decSort_le w (a ∘ τ)
  rw [hinc_w, hdec_eq] at hrearr
  simpa [w, Function.comp_apply] using hrearr

theorem expectedPosterior_comp_perm {n : ℕ} (prior : PMF (Fin n → ZMod 2)) (σ : ℝ)
    (e : PatternTable n) (π : OrderingPolicy n) (τ : Equiv.Perm (Fin (2 ^ n)))
    (t : Fin (2 ^ n)) :
    expectedPosterior prior σ e (fun y ↦ π y * τ) t =
      expectedPosterior prior σ e π (τ t) := by
  simp only [expectedPosterior_def, posteriorQueryProb_def, Equiv.Perm.coe_mul,
    Function.comp_apply]

/-- **Corollary 1** (`\label{corollary-monotonic-pt}`, reshuffling optimality form):
If an ordering policy `π` minimizes the expected number of queries `Q` over all fixed outer
permutations `τ : Equiv.Perm (Fin (2 ^ n))`, then `t ↦ 𝔼_Y[S_t]` is monotonically non-increasing. -/
theorem expectedPosterior_antitone_of_isMinReshuffling {n : ℕ}
    (prior : PMF (Fin n → ZMod 2)) {σ : ℝ} (hσ : 0 < σ) (e : PatternTable n)
    {π : OrderingPolicy n} (hπ : IsMeasurablePolicy π)
    (hmin : ∀ τ : Equiv.Perm (Fin (2 ^ n)),
      expectedQueries prior σ e π ≤ expectedQueries prior σ e (fun y ↦ π y * τ)) :
    Antitone (expectedPosterior prior σ e π) := by
  refine antitone_of_min_weighted_sum _ fun τ ↦ ?_
  have h1 := expectedQueries_eq_sum prior hσ e hπ
  have h2 := expectedQueries_eq_sum prior hσ e (hπ.comp_perm τ)
  have h3 := hmin τ
  simp_rw [expectedPosterior_comp_perm] at h2
  linarith

/-- **Corollary 1** (`\label{corollary-monotonic-pt}`, global optimality form):
If an ordering policy `π` minimizes the expected number of queries `Q` among all measurable
ordering policies, then `t ↦ 𝔼_Y[S_t]` is monotonically non-increasing. -/
theorem expectedPosterior_antitone_of_isMinGlobal {n : ℕ}
    (prior : PMF (Fin n → ZMod 2)) {σ : ℝ} (hσ : 0 < σ) (e : PatternTable n)
    {π : OrderingPolicy n} (hπ : IsMeasurablePolicy π)
    (hmin : ∀ π' : OrderingPolicy n, IsMeasurablePolicy π' →
      expectedQueries prior σ e π ≤ expectedQueries prior σ e π') :
    Antitone (expectedPosterior prior σ e π) :=
  expectedPosterior_antitone_of_isMinReshuffling prior hσ e hπ
    fun τ ↦ hmin (fun y ↦ π y * τ) (hπ.comp_perm τ)

/-- SGRAND reliability vector `γ_i(y) = |ℓ_i(y)|` from Section II.B. -/
noncomputable def sgrandReliability {n : ℕ} (σ : ℝ) : (Fin n → ℝ) → Fin n → ℝ :=
  fun y i ↦ |llr σ (y i)|

theorem sgrandReliability_apply {n : ℕ} (σ : ℝ) (y : Fin n → ℝ) (i : Fin n) :
    sgrandReliability σ y i = |llr σ (y i)| := by
  simp [sgrandReliability]

/-- Predicate asserting that `π` is an SGRAND ordering policy generated by `γ_i(y) = |ℓ_i(y)|`. -/
def IsSGRANDOrdered {n : ℕ} (σ : ℝ) (e : PatternTable n) (π : OrderingPolicy n) : Prop :=
  IsReliabilityOrdered e (sgrandReliability σ) π

/-- Constructive SGRAND ordering policy sorting error patterns by ascending
`∑_{i : e_i = 1} |ℓ_i|`. -/
noncomputable def sgrandPolicy {n : ℕ} (σ : ℝ) (e : PatternTable n) : OrderingPolicy n :=
  reliabilityPolicy e (sgrandReliability σ)

theorem sgrandPolicy_def {n : ℕ} (σ : ℝ) (e : PatternTable n) :
    sgrandPolicy σ e = reliabilityPolicy e (sgrandReliability σ) := by
  simp [sgrandPolicy]

theorem isSGRANDOrdered_sgrandPolicy {n : ℕ} (σ : ℝ) (e : PatternTable n) :
    IsSGRANDOrdered σ e (sgrandPolicy σ e) :=
  isReliabilityOrdered_reliabilityPolicy e (sgrandReliability σ)

private theorem posteriorQueryProb_uniform_eq_exp_mul {n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (e : PatternTable n) (π : OrderingPolicy n) (y : Fin n → ℝ) (t : Fin (2 ^ n)) :
    posteriorQueryProb (PMF.uniformFintype (Fin n → ZMod 2)) σ e π y t =
      (∏ i : Fin n, (1 + Real.exp |llr σ (y i)|)⁻¹) *
        Real.exp (∑ i : Fin n, |llr σ (y i)| -
          patternReliability (sgrandReliability σ y) (e (π y t))) := by
  classical
  rw [posteriorQueryProb_uniform_eq_prod hσ]
  have h1 :
      (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ e (π y t) i = 1),
        1 / (1 + Real.exp |llr σ (y i)|)) =
        ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ e (π y t) i = 1),
          (1 + Real.exp |llr σ (y i)|)⁻¹ := by
    refine Finset.prod_congr rfl fun i _ ↦ one_div _
  have h0 :
      (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ e (π y t) i = 0),
        Real.exp |llr σ (y i)| / (1 + Real.exp |llr σ (y i)|)) =
        (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ e (π y t) i = 0),
          (1 + Real.exp |llr σ (y i)|)⁻¹) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ e (π y t) i = 0),
          Real.exp |llr σ (y i)|) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ by ring
  have h_filt0 :
      Finset.univ.filter (fun i : Fin n ↦ e (π y t) i = 0) =
        Finset.univ.filter (fun i : Fin n ↦ e (π y t) i ≠ 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    generalize e (π y t) i = b
    fin_cases b
    · exact iff_of_true rfl (fun h ↦ zero_ne_one h)
    · exact iff_of_false (fun h ↦ zero_ne_one h.symm) (fun h ↦ h rfl)
  have h_denom :
      (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ e (π y t) i = 1),
        (1 + Real.exp |llr σ (y i)|)⁻¹) *
      (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ e (π y t) i = 0),
        (1 + Real.exp |llr σ (y i)|)⁻¹) =
        ∏ i : Fin n, (1 + Real.exp |llr σ (y i)|)⁻¹ := by
    rw [h_filt0]
    exact Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i : Fin n ↦ e (π y t) i = 1)
      (fun i ↦ (1 + Real.exp |llr σ (y i)|)⁻¹)
  have h_sum_split :
      (∑ i : Fin n, |llr σ (y i)|) =
        patternReliability (sgrandReliability σ y) (e (π y t)) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ e (π y t) i = 0), |llr σ (y i)| := by
    rw [patternReliability_def, h_filt0, ← Finset.sum_filter]
    simp_rw [sgrandReliability_apply]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin n ↦ e (π y t) i = 1) (fun i ↦ |llr σ (y i)|)).symm
  have h_exp :
      (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ e (π y t) i = 0),
        Real.exp |llr σ (y i)|) =
        Real.exp (∑ i : Fin n, |llr σ (y i)| -
          patternReliability (sgrandReliability σ y) (e (π y t))) := by
    rw [← Real.exp_sum, h_sum_split, add_sub_cancel_left]
  rw [h1, h0, ← mul_assoc, h_denom, h_exp]

/-- Pointwise equivalence between descending posterior probability order `s_{t₁}(y) ≥ s_{t₂}(y)`
and ascending SGRAND reliability weight `∑_{i : e_i = 1} |ℓ_i(y)|`. -/
theorem posteriorQueryProb_ge_iff_patternReliability_le {n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (e : PatternTable n) (π : OrderingPolicy n) (y : Fin n → ℝ) (t₁ t₂ : Fin (2 ^ n)) :
    posteriorQueryProb (PMF.uniformFintype (Fin n → ZMod 2)) σ e π y t₂ ≤
      posteriorQueryProb (PMF.uniformFintype (Fin n → ZMod 2)) σ e π y t₁ ↔
        patternReliability (sgrandReliability σ y) (e (π y t₁)) ≤
          patternReliability (sgrandReliability σ y) (e (π y t₂)) := by
  rw [posteriorQueryProb_uniform_eq_exp_mul hσ, posteriorQueryProb_uniform_eq_exp_mul hσ]
  have hden_pos : 0 < ∏ i : Fin n, (1 + Real.exp |llr σ (y i)|)⁻¹ := by
    refine Finset.prod_pos fun i _ ↦ ?_
    positivity
  rw [mul_le_mul_iff_of_pos_left hden_pos, Real.exp_le_exp]
  constructor <;> intro h <;> linarith

/-- **Proposition 1**:
Under i.i.d. uniform codeword bits over the BPSK-AWGN channel (`σ > 0`), an ordering policy `π`
renders `s_1(y) ≥ s_2(y) ≥ ... ≥ s_{2^n}(y)` for every channel output `y` if and only if `π` is
the ordering policy of SGRAND generated by `γ_i(y) = |ℓ_i(y)|`. -/
theorem antitone_posteriorQueryProb_iff_isSGRANDOrdered {n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (e : PatternTable n) (π : OrderingPolicy n) :
    (∀ y : Fin n → ℝ,
      Antitone (posteriorQueryProb (PMF.uniformFintype (Fin n → ZMod 2)) σ e π y)) ↔
        IsSGRANDOrdered σ e π := by
  unfold IsSGRANDOrdered
  rw [isReliabilityOrdered_def]
  constructor
  · intro hant y t₁ t₂ ht
    exact (posteriorQueryProb_ge_iff_patternReliability_le hσ e π y t₁ t₂).mp (hant y ht)
  · intro hsg y t₁ t₂ ht
    exact (posteriorQueryProb_ge_iff_patternReliability_le hσ e π y t₁ t₂).mpr (hsg y t₁ t₂ ht)

/-- Any SGRAND-ordered policy `π_SG` realizes the descending-sorted posterior sequence
`s(π, y) ∘ Tuple.sortDesc (s(π, y))` of any ordering policy `π` for every channel output `y`. -/
theorem posteriorQueryProb_sgrand_eq_sortDesc {n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (e : PatternTable n) {π_SG : OrderingPolicy n} (hSG : IsSGRANDOrdered σ e π_SG)
    (π : OrderingPolicy n) (y : Fin n → ℝ) :
    posteriorQueryProb (PMF.uniformFintype (Fin n → ZMod 2)) σ e π_SG y =
      posteriorQueryProb (PMF.uniformFintype (Fin n → ZMod 2)) σ e π y ∘
        Tuple.sortDesc (posteriorQueryProb (PMF.uniformFintype (Fin n → ZMod 2)) σ e π y) := by
  let τ : Equiv.Perm (Fin (2 ^ n)) := (π y).symm * π_SG y
  have h_perm :
      posteriorQueryProb (PMF.uniformFintype (Fin n → ZMod 2)) σ e π_SG y =
        posteriorQueryProb (PMF.uniformFintype (Fin n → ZMod 2)) σ e π y ∘ τ := by
    ext t
    simp [posteriorQueryProb_def, τ]
  rw [h_perm]
  have hant1 :
      Antitone (posteriorQueryProb (PMF.uniformFintype (Fin n → ZMod 2)) σ e π y ∘ τ) := by
    rw [← h_perm]
    exact (antitone_posteriorQueryProb_iff_isSGRANDOrdered hσ e π_SG).mpr hSG y
  have hant2 :
      Antitone (posteriorQueryProb (PMF.uniformFintype (Fin n → ZMod 2)) σ e π y ∘
        Tuple.sortDesc (posteriorQueryProb (PMF.uniformFintype (Fin n → ZMod 2)) σ e π y)) :=
    Tuple.antitone_sortDesc _
  exact Tuple.unique_antitone hant1 hant2

/-- Counterexample to literal Equation (2) (`.tex:168-172`): when `n = 2`, `σ = 1`, and
`e : Fin 4 ≃ (Fin 2 → ZMod 2)` enumerates `![1, 0], ![0, 1], ![0, 0], ![1, 1]`, the 3-cycle
policy `π_lit` (`0 ↦ 1, 1 ↦ 2, 2 ↦ 0, 3 ↦ 3`) satisfies the literal implication
`patternReliability (sgrandReliability 1 y) (e t₁) ≤ patternReliability (sgrandReliability 1 y)
(e t₂) → π_lit y t₁ ≤ π_lit y t₂` at `y = ![1, 2]`, yet `s_0(y) < s_1(y)` so `s(y)` is not
`Antitone`. -/
theorem literalEq2_not_antitone_counterexample :
    ∃ (e : PatternTable 2) (π_lit : OrderingPolicy 2) (y : Fin 2 → ℝ),
      (∀ t₁ t₂ : Fin 4,
        patternReliability (sgrandReliability 1 y) (e t₁) ≤
          patternReliability (sgrandReliability 1 y) (e t₂) →
            π_lit y t₁ ≤ π_lit y t₂) ∧
      posteriorQueryProb (PMF.uniformFintype (Fin 2 → ZMod 2)) 1 e π_lit y 0 <
        posteriorQueryProb (PMF.uniformFintype (Fin 2 → ZMod 2)) 1 e π_lit y 1 ∧
      ¬ Antitone (posteriorQueryProb (PMF.uniformFintype (Fin 2 → ZMod 2)) 1 e π_lit y) := by
  let e : PatternTable 2 :=
    { toFun := fun t ↦ if t = 0 then ![1, 0] else if t = 1 then ![0, 1]
        else if t = 2 then ![0, 0] else ![1, 1]
      invFun := fun v ↦ if v 0 = 0 then (if v 1 = 0 then 2 else 1)
        else (if v 1 = 0 then 0 else 3)
      left_inv := by decide
      right_inv := by decide }
  let τ : Equiv.Perm (Fin 4) :=
    { toFun := fun t ↦ if t = 0 then 1 else if t = 1 then 2 else if t = 2 then 0 else 3
      invFun := fun t ↦ if t = 1 then 0 else if t = 2 then 1 else if t = 0 then 2 else 3
      left_inv := by decide
      right_inv := by decide }
  let π_lit : OrderingPolicy 2 := fun _ ↦ τ
  let y : Fin 2 → ℝ := ![1, 2]
  have hw0 : patternReliability (sgrandReliability 1 y) (e 0) = 2 := by
    simp [patternReliability_def, sgrandReliability_apply, llr_eq zero_lt_one, e, y,
      Fin.sum_univ_two]
  have hw1 : patternReliability (sgrandReliability 1 y) (e 1) = 4 := by
    simp [patternReliability_def, sgrandReliability_apply, llr_eq zero_lt_one, e, y,
      Fin.sum_univ_two]
    norm_num
  have hw2 : patternReliability (sgrandReliability 1 y) (e 2) = 0 := by
    simp [patternReliability_def, sgrandReliability_apply, e, Fin.sum_univ_two]
  have hw3 : patternReliability (sgrandReliability 1 y) (e 3) = 6 := by
    simp [patternReliability_def, sgrandReliability_apply, llr_eq zero_lt_one, e, y,
      Fin.sum_univ_two]
    norm_num
  have h_lit : ∀ t₁ t₂ : Fin 4,
      patternReliability (sgrandReliability 1 y) (e t₁) ≤
        patternReliability (sgrandReliability 1 y) (e t₂) →
          π_lit y t₁ ≤ π_lit y t₂ := by
    intro t₁ t₂ hle
    fin_cases t₁ <;> fin_cases t₂ <;>
      simp [patternReliability_def, sgrandReliability_apply, llr_eq zero_lt_one, e, y,
        π_lit, τ, Fin.sum_univ_two] at hle ⊢ <;>
      linarith
  have h_lt :
      posteriorQueryProb (PMF.uniformFintype (Fin 2 → ZMod 2)) 1 e π_lit y 0 <
        posteriorQueryProb (PMF.uniformFintype (Fin 2 → ZMod 2)) 1 e π_lit y 1 := by
    rw [← not_le, posteriorQueryProb_ge_iff_patternReliability_le zero_lt_one e π_lit y 0 1]
    have hπ0 : π_lit y 0 = 1 := rfl
    have hπ1 : π_lit y 1 = 2 := rfl
    rw [hπ0, hπ1, hw1, hw2]
    norm_num
  refine ⟨e, π_lit, y, h_lit, h_lt, fun hant ↦ ?_⟩
  have hle : posteriorQueryProb (PMF.uniformFintype (Fin 2 → ZMod 2)) 1 e π_lit y 1 ≤
      posteriorQueryProb (PMF.uniformFintype (Fin 2 → ZMod 2)) 1 e π_lit y 0 :=
    hant (by decide : (0 : Fin 4) ≤ 1)
  linarith

end Papers.arxiv_2401_15946
