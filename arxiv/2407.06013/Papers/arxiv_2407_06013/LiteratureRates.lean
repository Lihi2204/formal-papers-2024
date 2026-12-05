module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michail Fasoulakis, Konstantinos Varsos,
   Apostolos Traganitis, "Revisit the Arimoto-Blahut algorithm: New Analysis with
   Approximation", arXiv:2407.06013 (v1), https://arxiv.org/abs/2407.06013v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06013.JacobianContraction

import Mathlib.Analysis.Asymptotics.Lemmas
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Classical Arimoto–Blahut Convergence Rates from the Literature

Formalization of the four literature convergence-rate statements reviewed in Section
`\label{sec:approximate Arimoto Blahut}` (`main.tex:163-185`) of `arXiv:2407.06013v1`:

1. **Corollary 1 (`cor1_arimoto_blahut_uniform_rate`, `cor1_arimoto_blahut_general_rate`)**:
   Arimoto's global sublinear `O(log |X| / t)` error decay (`O(D_KL(p* ‖ p⁰) / t)` in general)
   and `⌊log |X| / ε⌋ + 1` finite hitting-time bound for `ε`-optimality.
2. **Theorem 2 (`channelTypeIISet_eq_empty_of_mem_interiorSimplex`,
   `thm2_nakagawa_local_exponential`, `thm2_nakagawa_local_kl_exponential`)**: Nakagawa et al.'s
   local inverse-exponential convergence in `r`-norm (`1 ≤ r`), `ℓ₁`, `abError`, and
   `discreteKLDiv` when `optimalInputSet W = {p_star}` and `channelTypeIISet W p_star = ∅`,
   plus its discrete Pinsker KL-neighborhood corollary.
3. **Theorem 1 (`thm1_arimoto_unique_interior`)**: Arimoto's eventual inverse-exponential
   convergence after a finite prefix `N` whenever `optimalInputSet W = {p_star}` lies in
   `interiorSimplex X`, starting from any `p₀ ∈ interiorSimplex X`.
4. **Theorem 3 (`thm3_nakagawa_typeII_nonempty`)**: Nakagawa et al.'s inverse linear rate when
   `optimalInputSet W = {p_star}` and `(channelTypeIISet W p_star).Nonempty`.

## Source correspondence

In `main.tex` (`main.tex:163-185`):
- `cor1_arimoto_blahut_uniform_rate`, `cor1_arimoto_blahut_general_rate`: Corollary 1
  (`\label{cor:Arimoto-Blahut rate of convergence}`, `main.tex:165-168`).
- `thm1_arimoto_unique_interior`: Theorem 1 (`\label{thm:Unique solution in interior}`,
  `main.tex:170-171`).
- `channelTypeIISet_eq_empty_of_mem_interiorSimplex`, `thm2_nakagawa_local_exponential`,
  `thm2_nakagawa_local_kl_exponential`: Theorem 2 (`\label{thm:Nakagawa2020 m_II empty}`,
  `main.tex:175-181`).
- `thm3_nakagawa_typeII_nonempty`: Theorem 3 (`\label{thm:Nakagawa2020}`, `main.tex:184-185`).

## Formalization notes

None in this module (see `Papers/arxiv_2407_06013/README.md`). Note that `HasInverseLinearRate`
formalizes Definition 2 (`main.tex:147-153`, `u t = O(1 / t)` from above).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Asymptotics Filter InformationTheory ProbabilityTheory Set

namespace Papers.arxiv_2407_06013

/-! ### Helper for support-positivity preservation in an $\ell_1$ neighborhood -/

section Helpers

private lemma exists_half_threshold {X : Type*} [Fintype X] (p_star : PMF X) :
    ∃ m_min : ℝ, 0 < m_min ∧
      ∀ q : PMF X, pmfL1Dist q p_star ≤ m_min / 2 →
        ∀ x ∈ p_star.support, (p_star x).toReal / 2 ≤ (q x).toReal := by
  let S : Finset X := Finset.univ.filter (fun x ↦ p_star x ≠ 0)
  obtain ⟨x₀, hx₀⟩ := p_star.support_nonempty
  have hS_ne : S.Nonempty :=
    ⟨x₀, Finset.mem_filter.2 ⟨Finset.mem_univ x₀, (p_star.mem_support_iff x₀).1 hx₀⟩⟩
  refine ⟨S.inf' hS_ne (fun x ↦ (p_star x).toReal), ?_, fun q hq x hx ↦ ?_⟩
  · rw [Finset.lt_inf'_iff]
    exact fun x hx ↦ ENNReal.toReal_pos (Finset.mem_filter.1 hx).2 (p_star.apply_ne_top x)
  · have hm_le : S.inf' hS_ne (fun x' ↦ (p_star x').toReal) ≤ (p_star x).toReal :=
      Finset.inf'_le _ (Finset.mem_filter.2 ⟨Finset.mem_univ x, (p_star.mem_support_iff x).1 hx⟩)
    have hcoord : |(q x).toReal - (p_star x).toReal| ≤ pmfL1Dist q p_star := by
      rw [pmfL1Dist_def]
      exact Finset.single_le_sum (f := fun x' : X ↦ |(q x').toReal - (p_star x').toReal|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ x)
    linarith [neg_abs_le ((q x).toReal - (p_star x).toReal)]

end Helpers

/-! ### Corollary 1: Arimoto's global sublinear $O(\log |X| / t)$ rate -/

section Corollary1

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- **Corollary 1 (`cor:Arimoto-Blahut rate of convergence`, uniform initialization)**: starting
from `p₀ := PMF.uniformFintype X` on a nonempty finite alphabet `X`, `abError W (p^t)` decays at
an inverse linear rate `≤ Real.log (Fintype.card X) / t` (`t ≥ 1`), satisfies
`abError W (p^t) =O[atTop] (Real.log (Fintype.card X) / t)`, and reaches `ε`-optimality within at
most `Nat.floor (Real.log (Fintype.card X) / ε) + 1` iterations. -/
theorem cor1_arimoto_blahut_uniform_rate [Nonempty X] (W : DiscreteChannel X Y) :
    let p₀ : PMF X := PMF.uniformFintype X
    HasInverseLinearRate (fun t ↦ abError W (arimotoBlahutSeq W p₀ t)) 0 ∧
      (∀ t : ℕ, 1 ≤ t →
        abError W (arimotoBlahutSeq W p₀ t) ≤ Real.log (Fintype.card X) / t) ∧
      ((fun t : ℕ ↦ abError W (arimotoBlahutSeq W p₀ t)) =O[atTop]
        (fun t : ℕ ↦ Real.log (Fintype.card X) / (t : ℝ))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ t : ℕ, Nat.floor (Real.log (Fintype.card X) / ε) + 1 ≤ t →
        IsApproxOptimal W ε (arimotoBlahutSeq W p₀ t)) := by
  intro p₀
  obtain ⟨p_star, hp_opt⟩ := optimalInputSet_nonempty W
  have hsub : p_star.support ⊆ p₀.support := by simp [p₀]
  have hdiv : ∀ t : ℕ, 1 ≤ t →
      abError W (arimotoBlahutSeq W p₀ t) ≤ Real.log (Fintype.card X) / t := fun t ht ↦ by
    rw [abError_def]
    exact arimotoBlahutGap_uniform_le_log_card_div W hp_opt ht
  have hrate : HasInverseLinearRate (fun t ↦ abError W (arimotoBlahutSeq W p₀ t)) 0 :=
    hasInverseLinearRate_zero_of_le_div (fun t ↦ abError_nonneg W _)
      (Real.log (Fintype.card X)) le_rfl hdiv
  have hO : (fun t : ℕ ↦ abError W (arimotoBlahutSeq W p₀ t)) =O[atTop]
      (fun t : ℕ ↦ Real.log (Fintype.card X) / (t : ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    refine eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩
    have hlog_nn : 0 ≤ Real.log (Fintype.card X) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    rw [Real.norm_eq_abs, abs_of_nonneg (abError_nonneg W _), Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hlog_nn (Nat.cast_nonneg t)), one_mul]
    exact hdiv t ht
  have hhit : ∀ ε : ℝ, 0 < ε → ∀ t : ℕ,
      Nat.floor (Real.log (Fintype.card X) / ε) + 1 ≤ t →
      IsApproxOptimal W ε (arimotoBlahutSeq W p₀ t) := fun ε hε t ht ↦ by
    rw [isApproxOptimal_iff, abError_def]
    exact (arimotoBlahutGap_lt_of_nat_floor_le hp_opt hsub
      (discreteKLDiv_uniformFintype_right_le p_star) hε ht).le
  exact ⟨hrate, hdiv, hO, hhit⟩

/-- **Corollary 1 (`cor:Arimoto-Blahut rate of convergence`, general initialization)**: from any
`p₀` with `p_star.support ⊆ p₀.support` for `p_star ∈ optimalInputSet W`, `abError W (p^t)`
converges to `0` at an inverse linear rate `≤ discreteKLDiv p_star p₀ / t` (`t ≥ 1`) and
reaches `ε`-optimality within `Nat.floor (discreteKLDiv p_star p₀ / ε) + 1` steps. -/
theorem cor1_arimoto_blahut_general_rate {W : DiscreteChannel X Y} {p_star p₀ : PMF X}
    (hp_opt : p_star ∈ optimalInputSet W) (hsub : p_star.support ⊆ p₀.support) :
    HasInverseLinearRate (fun t ↦ abError W (arimotoBlahutSeq W p₀ t)) 0 ∧
      (∀ t : ℕ, 1 ≤ t →
        abError W (arimotoBlahutSeq W p₀ t) ≤
          discreteKLDiv (fun x ↦ (p_star x).toReal) (fun x ↦ (p₀ x).toReal) / t) ∧
      (∀ ε : ℝ, 0 < ε → ∀ t : ℕ,
        Nat.floor
          (discreteKLDiv (fun x ↦ (p_star x).toReal) (fun x ↦ (p₀ x).toReal) / ε) + 1 ≤ t →
        IsApproxOptimal W ε (arimotoBlahutSeq W p₀ t)) := by
  have hdiv : ∀ t : ℕ, 1 ≤ t →
      abError W (arimotoBlahutSeq W p₀ t) ≤
        discreteKLDiv (fun x ↦ (p_star x).toReal) (fun x ↦ (p₀ x).toReal) / t :=
    fun t ht ↦ by
      rw [abError_def]
      exact arimotoBlahutGap_arimotoBlahutSeq_le_div hp_opt hsub ht
  have hrate : HasInverseLinearRate (fun t ↦ abError W (arimotoBlahutSeq W p₀ t)) 0 :=
    hasInverseLinearRate_zero_of_le_div (fun t ↦ abError_nonneg W _)
      (discreteKLDiv (fun x ↦ (p_star x).toReal) (fun x ↦ (p₀ x).toReal)) le_rfl hdiv
  have hhit : ∀ ε : ℝ, 0 < ε → ∀ t : ℕ,
      Nat.floor
        (discreteKLDiv (fun x ↦ (p_star x).toReal) (fun x ↦ (p₀ x).toReal) / ε) + 1 ≤ t →
      IsApproxOptimal W ε (arimotoBlahutSeq W p₀ t) := fun ε hε t ht ↦ by
    rw [isApproxOptimal_iff, abError_def]
    exact (arimotoBlahutGap_lt_of_nat_floor_le hp_opt hsub le_rfl hε ht).le
  exact ⟨hrate, hdiv, hhit⟩

end Corollary1

/-! ### Theorem 2: Nakagawa et al. local inverse-exponential convergence when Type II is empty -/

section Theorem2

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Any full-support input distribution `p_star ∈ interiorSimplex X` has empty Type-II set:
`channelTypeIISet W p_star = ∅`. -/
theorem channelTypeIISet_eq_empty_of_mem_interiorSimplex {W : DiscreteChannel X Y}
    {p_star : PMF X} (hp : p_star ∈ interiorSimplex X) :
    channelTypeIISet W p_star = ∅ := by
  ext x
  simp only [mem_channelTypeIISet_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx
  exact absurd hx ((p_star.mem_support_iff x).1 (mem_interiorSimplex_iff.1 hp ▸ Set.mem_univ x))

/-- **Theorem 2 (`thm:Nakagawa2020 m_II empty`, Nakagawa et al. 2020 Theorem 5)**: if
`optimalInputSet W = {p_star}` and `channelTypeIISet W p_star = ∅`, then for any `1 ≤ r` there
exist `δ > 0`, `K > 0`, and `θ ∈ [0, 1)` such that whenever `pmfRNormDist r p₀ p_star < δ`,
every iterate satisfies strict exponential decay `< K * θ ^ t` in `r`-norm and `ℓ₁`,
`< 2 * K * θ ^ t` in `abError`, and `HasInverseExponentialRate` in `pmfRNormDist r`,
`pmfL1Dist`, `abError`, and `discreteKLDiv`. -/
theorem thm2_nakagawa_local_exponential {W : DiscreteChannel X Y} {p_star : PMF X}
    (hp_opt : p_star ∈ optimalInputSet W) (huniq : optimalInputSet W = {p_star})
    (hII : channelTypeIISet W p_star = ∅) (r : ℕ) (hr : 1 ≤ r) :
    ∃ δ > 0, ∃ K > 0, ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧
      ∀ p₀ : PMF X, pmfRNormDist r p₀ p_star < δ →
        (∀ t : ℕ, pmfRNormDist r (arimotoBlahutSeq W p₀ t) p_star < K * θ ^ t) ∧
        (∀ t : ℕ, pmfL1Dist (arimotoBlahutSeq W p₀ t) p_star < K * θ ^ t) ∧
        (∀ t : ℕ, abError W (arimotoBlahutSeq W p₀ t) < 2 * K * θ ^ t) ∧
        HasInverseExponentialRate
          (fun t ↦ pmfRNormDist r (arimotoBlahutSeq W p₀ t) p_star) 0 ∧
        HasInverseExponentialRate
          (fun t ↦ pmfL1Dist (arimotoBlahutSeq W p₀ t) p_star) 0 ∧
        HasInverseExponentialRate
          (fun t ↦ abError W (arimotoBlahutSeq W p₀ t)) 0 ∧
        HasInverseExponentialRate
          (fun t ↦ discreteKLDiv (fun x ↦ (p_star x).toReal)
            (fun x ↦ (arimotoBlahutSeq W p₀ t x).toReal)) 0 := by
  obtain ⟨δ₀, hδ₀_pos, C_l1, hC_pos, θ₀, hθ₀0, hθ₀1, hl1_contr, herr_contr⟩ :=
    local_l1_contraction_of_typeII_empty hp_opt huniq hII
  obtain ⟨m_min, hm_min_pos, hhalf_of_l1⟩ := exists_half_threshold p_star
  obtain ⟨x₀, _⟩ := p_star.support_nonempty
  have : Nonempty X := ⟨x₀⟩
  have hcard_pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  let δ₁ : ℝ := min δ₀ (m_min / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min hδ₀_pos (half_pos hm_min_pos)
  let δ : ℝ := δ₁ / (Fintype.card X : ℝ)
  have hδ_pos : 0 < δ := div_pos hδ₁_pos hcard_pos
  let K : ℝ := C_l1 + 1
  have hK_pos : 0 < K := by dsimp only [K]; linarith
  let θ : ℝ := max (1 / 2 : ℝ) θ₀
  have hθ_pos : 0 < θ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hθ0 : 0 ≤ θ := hθ_pos.le
  have hθ1 : θ < 1 := max_lt (by norm_num) hθ₀1
  have hθ₀_le : θ₀ ≤ θ := le_max_right (1 / 2 : ℝ) θ₀
  refine ⟨δ, hδ_pos, K, hK_pos, θ, hθ0, hθ1, fun p₀ hp₀_r ↦ ?_⟩
  have hp₀_l1_lt : pmfL1Dist p₀ p_star < δ₁ := by
    calc pmfL1Dist p₀ p_star
        ≤ (Fintype.card X : ℝ) * pmfRNormDist r p₀ p_star :=
          pmfL1Dist_le_card_mul_pmfRNormDist hr p₀ p_star
      _ < (Fintype.card X : ℝ) * δ := mul_lt_mul_of_pos_left hp₀_r hcard_pos
      _ = δ₁ := mul_div_cancel₀ δ₁ hcard_pos.ne'
  have hp₀_l1_δ₀ : pmfL1Dist p₀ p_star < δ₀ := hp₀_l1_lt.trans_le (min_le_left _ _)
  have hp₀_l1_half : pmfL1Dist p₀ p_star ≤ m_min / 2 :=
    (hp₀_l1_lt.trans_le (min_le_right _ _)).le
  have hsub₀ : p_star.support ⊆ p₀.support :=
    support_subset_of_half (hhalf_of_l1 p₀ hp₀_l1_half)
  have hl1_lt : ∀ t : ℕ, pmfL1Dist (arimotoBlahutSeq W p₀ t) p_star < K * θ ^ t := fun t ↦ by
    have h1 := (hl1_contr p₀ hp₀_l1_δ₀ t).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hθ₀0 hθ₀_le t) hC_pos.le)
    exact h1.trans_lt (mul_lt_mul_of_pos_right (by dsimp only [K]; linarith) (pow_pos hθ_pos t))
  have hr_lt : ∀ t : ℕ, pmfRNormDist r (arimotoBlahutSeq W p₀ t) p_star < K * θ ^ t := fun t ↦
    (pmfRNormDist_le_pmfL1Dist hr _ _).trans_lt (hl1_lt t)
  have herr_lt : ∀ t : ℕ, abError W (arimotoBlahutSeq W p₀ t) < 2 * K * θ ^ t := fun t ↦ by
    have h1 := (herr_contr p₀ hp₀_l1_δ₀ t).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hθ₀0 hθ₀_le t) (by positivity))
    have h2 : 2 * C_l1 * θ ^ t < 2 * K * θ ^ t :=
      mul_lt_mul_of_pos_right (by dsimp only [K]; linarith) (pow_pos hθ_pos t)
    exact h1.trans_lt h2
  have hrate_r : HasInverseExponentialRate
      (fun t ↦ pmfRNormDist r (arimotoBlahutSeq W p₀ t) p_star) 0 :=
    hasInverseExponentialRate_zero_of_le_mul_pow (fun _ ↦ pmfRNormDist_nonneg _ _ _)
      hK_pos.le hθ0 hθ1 (N := 0) fun t _ ↦ (hr_lt t).le
  have hrate_l1 : HasInverseExponentialRate
      (fun t ↦ pmfL1Dist (arimotoBlahutSeq W p₀ t) p_star) 0 :=
    hasInverseExponentialRate_zero_of_le_mul_pow (fun _ ↦ pmfL1Dist_nonneg _ _)
      hK_pos.le hθ0 hθ1 (N := 0) fun t _ ↦ (hl1_lt t).le
  have hrate_err : HasInverseExponentialRate
      (fun t ↦ abError W (arimotoBlahutSeq W p₀ t)) 0 :=
    hasInverseExponentialRate_zero_of_le_mul_pow (fun _ ↦ abError_nonneg W _)
      (by positivity) hθ0 hθ1 (N := 0) fun t _ ↦ (herr_lt t).le
  have hkl_nn : ∀ t : ℕ, 0 ≤ discreteKLDiv (fun x ↦ (p_star x).toReal)
      (fun x ↦ (arimotoBlahutSeq W p₀ t x).toReal) := fun t ↦
    discreteKLDiv_input_nonneg (hsub₀.trans (support_arimotoBlahutSeq W p₀ t).symm.subset)
  have htend : Tendsto (fun t : ℕ ↦ K * θ ^ t) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (htend.eventually (Iic_mem_nhds (half_pos hm_min_pos)))
  have hrate_kl : HasInverseExponentialRate
      (fun t ↦ discreteKLDiv (fun x ↦ (p_star x).toReal)
        (fun x ↦ (arimotoBlahutSeq W p₀ t x).toReal)) 0 := by
    refine hasInverseExponentialRate_zero_of_le_mul_pow hkl_nn
      (C := 2 * K) (mul_nonneg (by norm_num) hK_pos.le) hθ0 hθ1 (N := N) fun t ht ↦ ?_
    have hhalf_t := hhalf_of_l1 (arimotoBlahutSeq W p₀ t) ((hl1_lt t).le.trans (hN t ht))
    exact (discreteKLDiv_le_two_mul_pmfL1Dist_of_half hhalf_t).trans
      ((mul_le_mul_of_nonneg_left (hl1_lt t).le (by norm_num)).trans_eq (by ring))
  exact ⟨hr_lt, hl1_lt, herr_lt, hrate_r, hrate_l1, hrate_err, hrate_kl⟩

/-- **Theorem 2 (`thm:Nakagawa2020 m_II empty`, KL-neighborhood version)**: under
`optimalInputSet W = {p_star}` and `channelTypeIISet W p_star = ∅`, there exist `δ > 0`, `K > 0`,
and `θ ∈ [0, 1)` such that whenever `p_star.support ⊆ p₀.support` and
`discreteKLDiv p_star p₀ < δ`, the Arimoto–Blahut iterates satisfy `< K * θ ^ t` in `pmfL1Dist`,
`< 2 * K * θ ^ t` in `abError`, and `HasInverseExponentialRate` in `pmfL1Dist`, `abError`, and
`discreteKLDiv`. -/
theorem thm2_nakagawa_local_kl_exponential {W : DiscreteChannel X Y} {p_star : PMF X}
    (hp_opt : p_star ∈ optimalInputSet W) (huniq : optimalInputSet W = {p_star})
    (hII : channelTypeIISet W p_star = ∅) :
    ∃ δ > 0, ∃ K > 0, ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧
      ∀ p₀ : PMF X, p_star.support ⊆ p₀.support →
        discreteKLDiv (fun x ↦ (p_star x).toReal) (fun x ↦ (p₀ x).toReal) < δ →
        (∀ t : ℕ, pmfL1Dist (arimotoBlahutSeq W p₀ t) p_star < K * θ ^ t) ∧
        (∀ t : ℕ, abError W (arimotoBlahutSeq W p₀ t) < 2 * K * θ ^ t) ∧
        HasInverseExponentialRate
          (fun t ↦ pmfL1Dist (arimotoBlahutSeq W p₀ t) p_star) 0 ∧
        HasInverseExponentialRate
          (fun t ↦ abError W (arimotoBlahutSeq W p₀ t)) 0 ∧
        HasInverseExponentialRate
          (fun t ↦ discreteKLDiv (fun x ↦ (p_star x).toReal)
            (fun x ↦ (arimotoBlahutSeq W p₀ t x).toReal)) 0 := by
  obtain ⟨δ₁, hδ₁_pos, K, hK_pos, θ, hθ0, hθ1, hloc⟩ :=
    thm2_nakagawa_local_exponential hp_opt huniq hII 1 le_rfl
  refine ⟨δ₁ ^ 2 / 2, by positivity, K, hK_pos, θ, hθ0, hθ1, fun p₀ hsub hkl ↦ ?_⟩
  have hr1 : pmfRNormDist 1 p₀ p_star < δ₁ := by
    rw [pmfRNormDist_one_eq_pmfL1Dist, pmfL1Dist_comm]
    have h2 : 2 * discreteKLDiv (fun x ↦ (p_star x).toReal) (fun x ↦ (p₀ x).toReal) < δ₁ ^ 2 := by
      linarith
    exact (pmfL1Dist_le_sqrt_two_mul_discreteKLDiv hsub).trans_lt ((Real.sqrt_lt' hδ₁_pos).2 h2)
  obtain ⟨_, hl1_lt, herr_lt, _, hrate_l1, hrate_err, hrate_kl⟩ := hloc p₀ hr1
  exact ⟨hl1_lt, herr_lt, hrate_l1, hrate_err, hrate_kl⟩

end Theorem2

/-! ### Theorem 1: Arimoto's eventual inverse-exponential rate for a unique interior optimum -/

section Theorem1

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- **Theorem 1 (`thm:Unique solution in interior`, Arimoto 1972 Theorem 3)**: if
`optimalInputSet W = {p_star}` and `p_star ∈ interiorSimplex X`, then for any full-support
initialization `p₀ ∈ interiorSimplex X`, there exist `N : ℕ`, `K > 0`, and `θ ∈ [0, 1)` such
that for all `t ≥ N`, `abError W (p^t) ≤ K * θ ^ (t - N)`,
`pmfL1Dist (p^t) p_star ≤ K * θ ^ (t - N)`, and
`discreteKLDiv p_star (p^t) ≤ 2 * K * θ ^ (t - N)`, and all three sequences have
`HasInverseExponentialRate` to `0`. -/
theorem thm1_arimoto_unique_interior {W : DiscreteChannel X Y} {p_star : PMF X}
    (hp_opt : p_star ∈ optimalInputSet W) (huniq : optimalInputSet W = {p_star})
    (hp_int : p_star ∈ interiorSimplex X) {p₀ : PMF X} (hp₀ : p₀ ∈ interiorSimplex X) :
    ∃ N : ℕ, ∃ K > 0, ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧
      (∀ t : ℕ, N ≤ t → abError W (arimotoBlahutSeq W p₀ t) ≤ K * θ ^ (t - N)) ∧
      (∀ t : ℕ, N ≤ t → pmfL1Dist (arimotoBlahutSeq W p₀ t) p_star ≤ K * θ ^ (t - N)) ∧
      (∀ t : ℕ, N ≤ t →
        discreteKLDiv (fun x ↦ (p_star x).toReal)
          (fun x ↦ (arimotoBlahutSeq W p₀ t x).toReal) ≤ 2 * K * θ ^ (t - N)) ∧
      HasInverseExponentialRate (fun t ↦ abError W (arimotoBlahutSeq W p₀ t)) 0 ∧
      HasInverseExponentialRate (fun t ↦ pmfL1Dist (arimotoBlahutSeq W p₀ t) p_star) 0 ∧
      HasInverseExponentialRate
        (fun t ↦ discreteKLDiv (fun x ↦ (p_star x).toReal)
          (fun x ↦ (arimotoBlahutSeq W p₀ t x).toReal)) 0 := by
  have hII : channelTypeIISet W p_star = ∅ :=
    channelTypeIISet_eq_empty_of_mem_interiorSimplex hp_int
  obtain ⟨δ, hδ_pos, C_l1, hC_pos, θ₀, hθ₀0, hθ₀1, hl1_contr, herr_contr⟩ :=
    local_l1_contraction_of_typeII_empty hp_opt huniq hII
  obtain ⟨m_min, hm_min_pos, hhalf_of_l1⟩ := exists_half_threshold p_star
  let θ : ℝ := max (1 / 2 : ℝ) θ₀
  have hθ_pos : 0 < θ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hθ0 : 0 ≤ θ := hθ_pos.le
  have hθ1 : θ < 1 := max_lt (by norm_num) hθ₀1
  have hθ₀_le : θ₀ ≤ θ := le_max_right (1 / 2 : ℝ) θ₀
  let K : ℝ := 2 * C_l1
  have hK_pos : 0 < K := by dsimp only [K]; linarith
  have hsub : p_star.support ⊆ p₀.support := by
    rw [mem_interiorSimplex_iff.1 hp₀]
    exact Set.subset_univ _
  obtain ⟨hl1_tendsto, _⟩ := tendsto_arimotoBlahutSeq_of_unique huniq hsub
  let ε : ℝ := min δ (m_min / 2)
  have hε_pos : 0 < ε := lt_min hδ_pos (half_pos hm_min_pos)
  rw [Metric.tendsto_atTop] at hl1_tendsto
  obtain ⟨N, hN⟩ := hl1_tendsto ε hε_pos
  have hl1_tail : ∀ t : ℕ, N ≤ t → pmfL1Dist (arimotoBlahutSeq W p₀ t) p_star < ε := fun t ht ↦ by
    have hd := hN t ht
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pmfL1Dist_nonneg _ _)] at hd
  have hpN_lt : pmfL1Dist (arimotoBlahutSeq W p₀ N) p_star < δ :=
    (hl1_tail N le_rfl).trans_le (min_le_left _ _)
  have hshift : ∀ t : ℕ, N ≤ t →
      arimotoBlahutSeq W p₀ t = arimotoBlahutSeq W (arimotoBlahutSeq W p₀ N) (t - N) :=
    fun t ht ↦ by
      rw [arimotoBlahutSeq_def, arimotoBlahutSeq_def, arimotoBlahutSeq_def,
        ← Function.iterate_add_apply, Nat.sub_add_cancel ht]
  have herr_bound : ∀ t : ℕ, N ≤ t →
      abError W (arimotoBlahutSeq W p₀ t) ≤ K * θ ^ (t - N) := fun t ht ↦ by
    rw [hshift t ht]
    exact (herr_contr _ hpN_lt (t - N)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hθ₀0 hθ₀_le (t - N)) (by positivity))
  have hl1_bound : ∀ t : ℕ, N ≤ t →
      pmfL1Dist (arimotoBlahutSeq W p₀ t) p_star ≤ K * θ ^ (t - N) := fun t ht ↦ by
    rw [hshift t ht]
    have h1 := (hl1_contr _ hpN_lt (t - N)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hθ₀0 hθ₀_le (t - N)) hC_pos.le)
    exact h1.trans (mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith)
      (pow_nonneg hθ0 (t - N)))
  have hkl_bound : ∀ t : ℕ, N ≤ t →
      discreteKLDiv (fun x ↦ (p_star x).toReal) (fun x ↦ (arimotoBlahutSeq W p₀ t x).toReal) ≤
        2 * K * θ ^ (t - N) := fun t ht ↦ by
    have hhalf_t := hhalf_of_l1 (arimotoBlahutSeq W p₀ t)
      ((hl1_tail t ht).le.trans (min_le_right _ _))
    exact (discreteKLDiv_le_two_mul_pmfL1Dist_of_half hhalf_t).trans
      ((mul_le_mul_of_nonneg_left (hl1_bound t ht) (by norm_num)).trans_eq (by ring))
  have hpow_shift : ∀ t : ℕ, N ≤ t → θ ^ (t - N) = (θ ^ N)⁻¹ * θ ^ t := fun t ht ↦ by
    have ht_eq : θ ^ t = θ ^ (t - N) * θ ^ N := by rw [← pow_add, Nat.sub_add_cancel ht]
    have hpow_pos : 0 < θ ^ N := pow_pos hθ_pos N
    rw [ht_eq, mul_comm (θ ^ (t - N)), ← mul_assoc, inv_mul_cancel₀ hpow_pos.ne', one_mul]
  have hrate_err : HasInverseExponentialRate
      (fun t ↦ abError W (arimotoBlahutSeq W p₀ t)) 0 :=
    hasInverseExponentialRate_zero_of_le_mul_pow (fun _ ↦ abError_nonneg W _)
      (C := K * (θ ^ N)⁻¹) (by positivity) hθ0 hθ1 (N := N) fun t ht ↦
      (herr_bound t ht).trans_eq (by rw [hpow_shift t ht]; ring)
  have hrate_l1 : HasInverseExponentialRate
      (fun t ↦ pmfL1Dist (arimotoBlahutSeq W p₀ t) p_star) 0 :=
    hasInverseExponentialRate_zero_of_le_mul_pow (fun _ ↦ pmfL1Dist_nonneg _ _)
      (C := K * (θ ^ N)⁻¹) (by positivity) hθ0 hθ1 (N := N) fun t ht ↦
      (hl1_bound t ht).trans_eq (by rw [hpow_shift t ht]; ring)
  have hkl_nn : ∀ t : ℕ, 0 ≤ discreteKLDiv (fun x ↦ (p_star x).toReal)
      (fun x ↦ (arimotoBlahutSeq W p₀ t x).toReal) := fun t ↦
    discreteKLDiv_input_nonneg (hsub.trans (support_arimotoBlahutSeq W p₀ t).symm.subset)
  have hrate_kl : HasInverseExponentialRate
      (fun t ↦ discreteKLDiv (fun x ↦ (p_star x).toReal)
        (fun x ↦ (arimotoBlahutSeq W p₀ t x).toReal)) 0 :=
    hasInverseExponentialRate_zero_of_le_mul_pow hkl_nn
      (C := 2 * K * (θ ^ N)⁻¹) (by positivity) hθ0 hθ1 (N := N) fun t ht ↦
      (hkl_bound t ht).trans_eq (by rw [hpow_shift t ht]; ring)
  exact ⟨N, K, hK_pos, θ, hθ0, hθ1, herr_bound, hl1_bound, hkl_bound,
    hrate_err, hrate_l1, hrate_kl⟩

end Theorem1

/-! ### Theorem 3: Nakagawa et al. inverse linear rate when Type II is nonempty -/

section Theorem3

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- **Theorem 3 (`thm:Nakagawa2020`, Nakagawa et al. 2020 Theorem 9)**: if
`optimalInputSet W = {p_star}` and `(channelTypeIISet W p_star).Nonempty`, then there exists an
initial distribution `p₀ ∈ interiorSimplex X` strictly positive on `channelTypeIISet W p_star`
for which `abError W (p^t)` has an inverse linear convergence rate `HasInverseLinearRate · 0` and
`pmfL1Dist (p^t) p_star → 0`, `discreteKLDiv p_star (p^t) → 0` as `t → ∞`. -/
theorem thm3_nakagawa_typeII_nonempty {W : DiscreteChannel X Y} {p_star : PMF X}
    (hp_opt : p_star ∈ optimalInputSet W) (huniq : optimalInputSet W = {p_star})
    (hII : (channelTypeIISet W p_star).Nonempty) :
    ∃ p₀ : PMF X, p₀ ∈ interiorSimplex X ∧
      (∀ i ∈ channelTypeIISet W p_star, 0 < (p₀ i).toReal) ∧
      HasInverseLinearRate (fun t ↦ abError W (arimotoBlahutSeq W p₀ t)) 0 ∧
      Tendsto (fun t ↦ pmfL1Dist (arimotoBlahutSeq W p₀ t) p_star) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ discreteKLDiv (fun x ↦ (p_star x).toReal)
        (fun x ↦ (arimotoBlahutSeq W p₀ t x).toReal)) atTop (𝓝 0) := by
  obtain ⟨x₀, _⟩ := hII
  have : Nonempty X := ⟨x₀⟩
  let p₀ : PMF X := PMF.uniformFintype X
  have hp₀_int : p₀ ∈ interiorSimplex X := uniformFintype_mem_interiorSimplex
  have hsub : p_star.support ⊆ p₀.support := by
    rw [mem_interiorSimplex_iff.1 hp₀_int]
    exact Set.subset_univ _
  have hp₀_pos : ∀ i ∈ channelTypeIISet W p_star, 0 < (p₀ i).toReal := fun i _ ↦
    mem_interiorSimplex_iff_pos.1 hp₀_int i
  obtain ⟨hrate, _, _⟩ := cor1_arimoto_blahut_general_rate hp_opt hsub
  obtain ⟨hl1_lim, hkl_lim⟩ := tendsto_arimotoBlahutSeq_of_unique huniq hsub
  exact ⟨p₀, hp₀_int, hp₀_pos, hrate, hl1_lim, hkl_lim⟩

/-- **Non-vacuity witness for Theorem 3 (`thm3_nakagawa_typeII_nonempty`)**: on the `3 × 4`
channel with rows `(1/2, 1/2, 0, 0)`, `(0, 0, 1/2, 1/2)`, and `(1/2, 0, 1/2, 0)`, the distribution
`p_star = (1/2, 1/2, 0)` is the unique optimal input (`optimalInputSet W = {p_star}`) and places
input `2` in `channelTypeIISet W p_star`. -/
theorem thm3_nakagawa_typeII_nonempty_witness :
    ∃ (W : DiscreteChannel (Fin 3) (Fin 4)) (p_star : PMF (Fin 3)),
      p_star ∈ optimalInputSet W ∧
      optimalInputSet W = {p_star} ∧
      (channelTypeIISet W p_star).Nonempty := by
  let row0 : PMF (Fin 4) := PMF.ofFintype
    (fun y : Fin 4 ↦ ENNReal.ofReal (if y = 0 ∨ y = 1 then 1 / 2 else 0)) (by
      rw [Fin.sum_univ_four, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num)
  let row1 : PMF (Fin 4) := PMF.ofFintype
    (fun y : Fin 4 ↦ ENNReal.ofReal (if y = 2 ∨ y = 3 then 1 / 2 else 0)) (by
      rw [Fin.sum_univ_four, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num)
  let row2 : PMF (Fin 4) := PMF.ofFintype
    (fun y : Fin 4 ↦ ENNReal.ofReal (if y = 0 ∨ y = 2 then 1 / 2 else 0)) (by
      rw [Fin.sum_univ_four, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num)
  let W : DiscreteChannel (Fin 3) (Fin 4) := fun x ↦ match x with
    | 0 => row0
    | 1 => row1
    | 2 => row2
  let p_star : PMF (Fin 3) := PMF.ofFintype
    (fun x : Fin 3 ↦ ENNReal.ofReal (if x = 0 ∨ x = 1 then 1 / 2 else 0)) (by
      rw [Fin.sum_univ_three, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num)
  have hrow0 : ∀ y : Fin 4, (W 0 y).toReal = if y = 0 ∨ y = 1 then 1 / 2 else 0 := fun y ↦ by
    change (row0 y).toReal = _
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (by split_ifs <;> norm_num)]
  have hrow1 : ∀ y : Fin 4, (W 1 y).toReal = if y = 2 ∨ y = 3 then 1 / 2 else 0 := fun y ↦ by
    change (row1 y).toReal = _
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (by split_ifs <;> norm_num)]
  have hrow2 : ∀ y : Fin 4, (W 2 y).toReal = if y = 0 ∨ y = 2 then 1 / 2 else 0 := fun y ↦ by
    change (row2 y).toReal = _
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (by split_ifs <;> norm_num)]
  have hp_star_r : ∀ x : Fin 3, (p_star x).toReal = if x = 0 ∨ x = 1 then 1 / 2 else 0 :=
    fun x ↦ by
      rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (by split_ifs <;> norm_num)]
  have hrow_ent : ∀ x : Fin 3, pmfShannonEntropyReal (W x) = Real.log 2 := fun x ↦ by
    rw [pmfShannonEntropyReal_def, Fin.sum_univ_four]
    fin_cases x <;>
      simp [hrow0, hrow1, hrow2, Real.negMulLog_def, Real.log_inv] <;> ring
  have hout_star : channelOutputPMF p_star W = PMF.uniformFintype (Fin 4) := by
    ext y
    apply (ENNReal.toReal_eq_toReal_iff' ((channelOutputPMF p_star W).apply_ne_top y)
      ((PMF.uniformFintype (Fin 4)).apply_ne_top y)).1
    rw [toReal_channelOutputPMF_apply, Fin.sum_univ_three, hp_star_r 0, hp_star_r 1, hp_star_r 2,
      PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv]
    fin_cases y <;> simp [hrow0, hrow1, hrow2] <;> norm_num
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmi_star : channelMutualInfoNat p_star W = Real.log 2 := by
    rw [channelMutualInfoNat_eq_sub, hout_star,
      (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype (Fin 4))).2 rfl,
      Fintype.card_fin]
    have hcond : ∑ x : Fin 3, (p_star x).toReal * pmfShannonEntropyReal (W x) = Real.log 2 := by
      simp_rw [hrow_ent, ← Finset.sum_mul, p_star.sum_toReal_eq_one, one_mul]
    rw [hcond, show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  have hmi_le : ∀ p : PMF (Fin 3), channelMutualInfoNat p W ≤ Real.log 2 := fun p ↦ by
    rw [channelMutualInfoNat_eq_sub]
    have hout_le := pmfShannonEntropyReal_le_log_card (channelOutputPMF p W)
    rw [Fintype.card_fin, show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hout_le
    push_cast at hout_le
    have hcond : ∑ x : Fin 3, (p x).toReal * pmfShannonEntropyReal (W x) = Real.log 2 := by
      simp_rw [hrow_ent, ← Finset.sum_mul, p.sum_toReal_eq_one, one_mul]
    linarith
  have hcap : infoCapacityNat W = Real.log 2 := by
    refine le_antisymm ?_ (hmi_star ▸ channelMutualInfoNat_le_infoCapacityNat p_star W)
    rw [infoCapacityNat_def]
    suffices h : infoCapacity W ≤ 1 by
      simpa using mul_le_mul_of_nonneg_left h hlog2_pos.le
    rw [infoCapacity_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨p, rfl⟩
    exact le_of_mul_le_mul_left (by simpa [channelMutualInfoNat_def] using hmi_le p) hlog2_pos
  have hp_opt : p_star ∈ optimalInputSet W :=
    mem_optimalInputSet_iff_nat.2 (hmi_star.trans hcap.symm)
  have huniq : optimalInputSet W = {p_star} := by
    ext p
    rw [Set.mem_singleton_iff]
    refine ⟨fun hp ↦ ?_, fun hp ↦ hp ▸ hp_opt⟩
    have hout_eq := (channelOutputPMF_eq_of_mem_optimalInputSet hp hp_opt).trans hout_star
    have hy1 := congrArg (fun q : PMF (Fin 4) ↦ (q 1).toReal) hout_eq
    have hy3 := congrArg (fun q : PMF (Fin 4) ↦ (q 3).toReal) hout_eq
    rw [toReal_channelOutputPMF_apply, Fin.sum_univ_three, hrow0 1, hrow1 1, hrow2 1,
      PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv] at hy1
    rw [toReal_channelOutputPMF_apply, Fin.sum_univ_three, hrow0 3, hrow1 3, hrow2 3,
      PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv] at hy3
    norm_num at hy1 hy3
    have hp0 : (p 0).toReal = 1 / 2 := by linarith
    have hp1 : (p 1).toReal = 1 / 2 := by linarith
    have hsum := p.sum_toReal_eq_one
    rw [Fin.sum_univ_three] at hsum
    have hp2 : (p 2).toReal = 0 := by linarith
    ext x
    rw [← ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top x) (p_star.apply_ne_top x)]
    fin_cases x <;> simp [hp_star_r, hp0, hp1, hp2]
  have hp2_zero : p_star 2 = 0 :=
    ((ENNReal.toReal_eq_zero_iff (p_star 2)).1 (by simp [hp_star_r 2])).resolve_right
      (p_star.apply_ne_top 2)
  have hkl2 : discreteKLDiv (fun y ↦ (W 2 y).toReal)
      (fun y ↦ (channelOutputPMF p_star W y).toReal) = Real.log 2 * infoCapacity W := by
    rw [← infoCapacityNat_def, hout_star, discreteKLDiv_uniformFintype_right, hrow_ent 2,
      Fintype.card_fin, hcap, show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  exact ⟨W, p_star, hp_opt, huniq, ⟨2, (mem_channelTypeIISet_iff).2 ⟨hp2_zero, hkl2⟩⟩⟩

end Theorem3

end Papers.arxiv_2407_06013

end
