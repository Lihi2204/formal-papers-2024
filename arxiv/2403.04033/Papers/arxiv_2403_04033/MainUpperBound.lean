module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Sridharan, Seung Won Wilson Yoo,
   "Online Learning with Unknown Constraints", arXiv:2403.04033 (v1),
   https://arxiv.org/abs/2403.04033. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04033.Defs
public import Mathlib.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import PaperLib.Probability.Martingale.Azuma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper Bounds, Saddle-Point Mappings, and Long-Term Constraints

This module formalizes Section 4.1 (`sec_main_results.tex`) and Appendix B.1 (`sec_appendix.tex`)
of Karthik Sridharan and Seung Won Wilson Yoo, *"Online Learning with Unknown Constraints"*
(`arXiv:2403.04033v1`), under standard Lean axioms:

1. **Version-space validity, optimism, and pessimism** (Lemma B.1, Propositions 4.1 and 4.2):
   high-probability simultaneous membership `fStar ∈ F_t`, inclusion `safeSet ⊆ optimisticSet`,
   and safety `pessimisticSet ⊆ safeSet`.
2. **Eluder threshold count and cumulative width bounds** (Lemmas B.2 and B.3): pathwise realized
   width bounds (in both unconditional `B`-bounded and `B ^ 2 / 2 ≤ regOR` regimes), unconditional
   expectation bounds for conditional expected widths, and high-probability Azuma–Hoeffding
   concentration bounds for conditional expected widths.
3. **Main constrained regret upper bounds** (Theorem 4.3): deterministic-mapping bounds at
   confidence `1 - 2 * δ`, single-Azuma fixed-`κ` and uniform-`κ` bounds at confidence `1 - 3 * δ`
   (for losses bounded on `A_set`, supporting downstream finite-action, linear, and generalized
   linear instantiations), and simultaneous `κ`-infimum and pathwise `optimalKappa` bounds.
4. **Saddle-point optimal mapping** (`Map^κ`, Section 4.1): pairwise saddle functional
   `saddleObjective`, dominance over `stepTradeoff`, exact agreement on Dirac point masses, and
   `stepTradeoff` minimization over `Δ(P_t)`.
5. **Long-term constraints and singleton initial-set obstruction** (Lemma 4.4, Algorithm 2, and
   the `A₀ = {0}` linear regret construction on `EuclideanSpace ℝ (Fin d)`).
-/

public section

namespace Papers.arxiv_2403_04033

open MeasureTheory

/-! ### Private Measure Union-Bound and Azuma–Hoeffding Helpers -/

private lemma measureReal_compl_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Set Ω} (hE : MeasurableSet E) :
    P.real Eᶜ = 1 - P.real E := by
  have h : P.real (Set.univ ∩ E) + P.real (Set.univ \ E) = P.real Set.univ :=
    measureReal_inter_add_sdiff hE
  rw [Set.univ_inter, ← Set.compl_eq_univ_sdiff, probReal_univ] at h; linarith

private lemma measureReal_inter_ge_of_measurableSet_left {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {E₁ E₂ : Set Ω} {δ₁ δ₂ : ℝ}
    (hE₁ : MeasurableSet E₁) (h₁ : 1 - δ₁ ≤ P.real E₁) (h₂ : 1 - δ₂ ≤ P.real E₂) :
    1 - δ₁ - δ₂ ≤ P.real (E₁ ∩ E₂) := by
  have hs : P.real (E₂ ∩ E₁) + P.real (E₂ \ E₁) = P.real E₂ := measureReal_inter_add_sdiff hE₁
  have hd : P.real (E₂ \ E₁) ≤ P.real E₁ᶜ := measureReal_mono fun _ h ↦ h.2
  rw [Set.inter_comm]; linarith [measureReal_compl_eq (P := P) hE₁]

private lemma measureReal_inter₃_ge {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {E₁ E₂ E₃ : Set Ω} {δ₁ δ₂ δ₃ : ℝ} (hE₁ : MeasurableSet E₁)
    (hE₃ : MeasurableSet E₃) (h₁ : 1 - δ₁ ≤ P.real E₁) (h₂ : 1 - δ₂ ≤ P.real E₂)
    (h₃ : 1 - δ₃ ≤ P.real E₃) : 1 - δ₁ - δ₂ - δ₃ ≤ P.real (E₁ ∩ E₂ ∩ E₃) := by
  have h13 := measureReal_inter_ge_of_measurableSet_left hE₁ h₁ h₃
  have h := measureReal_inter_ge_of_measurableSet_left (hE₁.inter hE₃)
    (by linarith : 1 - (δ₁ + δ₃) ≤ P.real (E₁ ∩ E₃)) h₂
  rw [Set.inter_right_comm] at h; linarith

private lemma measureReal_inter₄_ge {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {E₁ E₂ E₃ E₄ : Set Ω} {δ₁ δ₂ δ₃ δ₄ : ℝ} (hE₁ : MeasurableSet E₁)
    (hE₃ : MeasurableSet E₃) (hE₄ : MeasurableSet E₄) (h₁ : 1 - δ₁ ≤ P.real E₁)
    (h₂ : 1 - δ₂ ≤ P.real E₂) (h₃ : 1 - δ₃ ≤ P.real E₃) (h₄ : 1 - δ₄ ≤ P.real E₄) :
    1 - δ₁ - δ₂ - δ₃ - δ₄ ≤ P.real (E₁ ∩ E₂ ∩ E₃ ∩ E₄) := by
  have h34 := measureReal_inter_ge_of_measurableSet_left hE₃ h₃ h₄
  have h := measureReal_inter₃_ge hE₁ (hE₃.inter hE₄) h₁ h₂
    (by linarith : 1 - (δ₃ + δ₄) ≤ P.real (E₃ ∩ E₄))
  rw [← Set.inter_assoc (E₁ ∩ E₂)] at h; linarith

private lemma ae_ball_lt {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Q : ℕ → Ω → Prop} :
    ∀ n : ℕ, (∀ t < n, ∀ᵐ ω ∂P, Q t ω) → ∀ᵐ ω ∂P, ∀ t < n, Q t ω
  | 0, _ => Filter.Eventually.of_forall fun _ _ ht ↦ absurd ht (Nat.not_lt_zero _)
  | n + 1, h => by
    filter_upwards [ae_ball_lt n (fun t ht ↦ h t (Nat.lt_succ_of_lt ht)),
      h n (Nat.lt_succ_self n)] with ω h1 h2 t ht
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
    · exact h1 t hlt
    · exact h2

private lemma measurable_sum_range {Ω : Type*} {mΩ : MeasurableSpace Ω} {g : ℕ → Ω → ℝ} :
    ∀ n : ℕ, (∀ t < n, Measurable (g t)) → Measurable fun ω ↦ ∑ t ∈ Finset.range n, g t ω
  | 0, _ => by simp [measurable_const]
  | n + 1, hg => by
    rw [show (fun ω ↦ ∑ t ∈ Finset.range (n + 1), g t ω) =
        fun ω ↦ (∑ t ∈ Finset.range n, g t ω) + g n ω from funext fun ω ↦ Finset.sum_range_succ _ n]
    exact (measurable_sum_range n fun t ht ↦ hg t (Nat.lt_succ_of_lt ht)).add
      (hg n (Nat.lt_succ_self n))

private lemma measurableSet_regressionEvent {Ω A X : Type*} {mΩ : MeasurableSpace Ω}
    {fStar : A × X → ℝ} {T : ℕ} {a : ℕ → Ω → A} {x : ℕ → Ω → X} {zHat : ℕ → Ω → ℝ} (regOR : ℝ)
    (hzHat : ∀ t < T, Measurable (zHat t))
    (hfStar : ∀ t < T, Measurable fun ω ↦ fStar (a t ω, x t ω)) :
    MeasurableSet {ω | ∑ t ∈ Finset.range T, (zHat t ω - fStar (a t ω, x t ω)) ^ 2 ≤ regOR} :=
  measurableSet_le (measurable_sum_range T fun t ht ↦
    ((hzHat t ht).sub (hfStar t ht)).pow_const 2) measurable_const

private lemma bddAbove_range_integral_sub_of_mem {A X Y : Type*} [MeasurableSpace A]
    {A_set : Set A} {ℓ : A → X → Y → ℝ} {pTilde p : Measure A} {x : X} {L_ℓ U_ℓ : ℝ}
    (hpTilde : IsSupportedProbMeasure pTilde A_set) (hp : IsSupportedProbMeasure p A_set)
    (hℓ : ∀ a ∈ A_set, ∀ y : Y, ℓ a x y ∈ Set.Icc L_ℓ U_ℓ) :
    BddAbove (Set.range fun y : Y ↦ (∫ a, ℓ a x y ∂p) - (∫ a, ℓ a x y ∂pTilde)) := by
  have : IsProbabilityMeasure pTilde := (isSupportedProbMeasure_iff.mp hpTilde).1
  have : IsProbabilityMeasure p := (isSupportedProbMeasure_iff.mp hp).1
  let B := max |L_ℓ| |U_ℓ|
  have hB : ∀ a ∈ A_set, ∀ y : Y, |ℓ a x y| ≤ B := fun a ha y ↦ abs_le.mpr
    ⟨by linarith [neg_abs_le L_ℓ, le_max_left |L_ℓ| |U_ℓ|, (hℓ a ha y).1],
     by linarith [le_abs_self U_ℓ, le_max_right |L_ℓ| |U_ℓ|, (hℓ a ha y).2]⟩
  refine ⟨B * p.real Set.univ + B * pTilde.real Set.univ, ?_⟩
  rintro _ ⟨y, rfl⟩; dsimp only
  have h1 : ‖∫ a, ℓ a x y ∂p‖ ≤ B * p.real Set.univ :=
    norm_integral_le_of_norm_le_const ((ae_mem_of_isSupportedProbMeasure hp).mono
      fun a ha ↦ by rw [Real.norm_eq_abs]; exact hB a ha y)
  have h2 : ‖∫ a, ℓ a x y ∂pTilde‖ ≤ B * pTilde.real Set.univ :=
    norm_integral_le_of_norm_le_const ((ae_mem_of_isSupportedProbMeasure hpTilde).mono
      fun a ha ↦ by rw [Real.norm_eq_abs]; exact hB a ha y)
  rw [Real.norm_eq_abs] at h1 h2; linarith [(abs_le.mp h1).2, (abs_le.mp h2).1]

private lemma azuma_sum_sub_condExp_le_of_mem_Icc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {Z M : ℕ → Ω → ℝ} {T : ℕ} {a_lo b_hi δ : ℝ} (hab : a_lo ≤ b_hi) (hδ : δ ∈ Set.Ioo 0 1)
    (hZ_meas : ∀ t < T, StronglyMeasurable[ℱ (t + 1)] (Z t))
    (hZ_bdd : ∀ t < T, ∀ᵐ ω ∂P, Z t ω ∈ Set.Icc a_lo b_hi)
    (hcond : ∀ t < T, P[Z t | ℱ t] =ᵐ[P] M t) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ P.real E ∧
      ∀ ω ∈ E, ∑ t ∈ Finset.range T, (Z t ω - M t ω) ≤
        (b_hi - a_lo) * Real.sqrt (2 * (T : ℝ) * Real.log (1 / δ)) := by
  let D : ℕ → Ω → ℝ := fun t ω ↦ if t < T then Z t ω - P[Z t | ℱ t] ω else 0
  let X : ℕ → Ω → ℝ := fun n ω ↦ ∑ t ∈ Finset.range n, D t ω
  let K : ℝ := max |a_lo| |b_hi|
  have hZ_int : ∀ t < T, Integrable (Z t) P := fun t ht ↦
    Integrable.of_bound ((hZ_meas t ht).mono (ℱ.le (t + 1))).aestronglyMeasurable K
      ((hZ_bdd t ht).mono fun _ hω ↦ by
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith [neg_abs_le a_lo, le_max_left |a_lo| |b_hi|, hω.1],
          by linarith [le_abs_self b_hi, le_max_right |a_lo| |b_hi|, hω.2]⟩)
  have hD_bdd : ∀ t < T, ∀ᵐ ω ∂P, |D t ω| ≤ b_hi - a_lo := fun t ht ↦ by
    have hlo : (fun _ : Ω ↦ a_lo) ≤ᵐ[P] P[Z t | ℱ t] := by
      simpa [condExp_const (ℱ.le t)] using
        condExp_mono (m := ℱ t) (integrable_const a_lo) (hZ_int t ht)
          ((hZ_bdd t ht).mono fun _ hω ↦ hω.1)
    have hhi : P[Z t | ℱ t] ≤ᵐ[P] fun _ : Ω ↦ b_hi := by
      simpa [condExp_const (ℱ.le t)] using
        condExp_mono (m := ℱ t) (hZ_int t ht) (integrable_const b_hi)
          ((hZ_bdd t ht).mono fun _ hω ↦ hω.2)
    filter_upwards [hZ_bdd t ht, hlo, hhi] with ω h1 h2 h3
    simp only [D, ht, ↓reduceIte]; exact abs_le.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hD_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (D t) := fun t ↦ by
    by_cases ht : t < T
    · rw [show D t = fun ω ↦ Z t ω - P[Z t | ℱ t] ω by ext ω; simp [D, ht]]
      exact (hZ_meas t ht).sub (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ t)))
    · rw [show D t = 0 by ext ω; simp [D, ht]]; exact stronglyMeasurable_const
  have hD_int : ∀ t, Integrable (D t) P := fun t ↦ by
    by_cases ht : t < T
    · rw [show D t = fun ω ↦ Z t ω - P[Z t | ℱ t] ω by ext ω; simp [D, ht]]
      exact (hZ_int t ht).sub integrable_condExp
    · rw [show D t = 0 by ext ω; simp [D, ht]]; exact integrable_zero _ _ _
  have hD_cond : ∀ t, P[D t | ℱ t] ≤ᵐ[P] fun _ ↦ (0 : ℝ) := fun t ↦ by
    by_cases ht : t < T
    · rw [show D t = fun ω ↦ Z t ω - P[Z t | ℱ t] ω by ext ω; simp [D, ht]]
      filter_upwards [condExp_sub (hZ_int t ht) integrable_condExp (ℱ t),
        condExp_condExp_of_le (le_rfl : ℱ t ≤ ℱ t) (ℱ.le t) (f := Z t)] with ω h1 h2
      have h1' : P[fun ω' ↦ Z t ω' - P[Z t | ℱ t] ω' | ℱ t] ω =
          P[Z t | ℱ t] ω - P[P[Z t | ℱ t] | ℱ t] ω := h1
      rw [h1', h2, sub_self]
    · rw [show D t = 0 by ext ω; simp [D, ht], condExp_zero]
      exact Filter.Eventually.of_forall fun _ ↦ le_rfl
  have hSup : Supermartingale X ℱ P := by
    simpa only [X, mul_zero, sub_zero] using
      supermartingale_sum_sub_mul_of_condExp_le hD_meas hD_int hD_cond
  set p : ℝ := b_hi - a_lo
  have hp : 0 ≤ p := sub_nonneg.mpr hab
  rcases Nat.eq_zero_or_pos T with rfl | hT_pos
  · exact ⟨Set.univ, MeasurableSet.univ, by rw [probReal_univ]; linarith [hδ.1], fun _ _ ↦ by simp⟩
  · rcases eq_or_lt_of_le hp with hp0 | hp_pos
    · have hae_zero : ∀ᵐ ω ∂P, ∀ t < T, Z t ω - M t ω = 0 :=
        ae_ball_lt T fun t ht ↦ by
          filter_upwards [hD_bdd t ht, hcond t ht] with ω h1 h2
          exact abs_nonpos_iff.mp (by simpa [D, ht, h2, ← hp0] using h1)
      obtain ⟨N₀, hsubN₀, hmeasN₀, hnullN₀⟩ :=
        exists_measurable_superset_of_null (ae_iff.mp hae_zero)
      refine ⟨N₀ᶜ, hmeasN₀.compl, ?_, fun ω hω ↦ ?_⟩
      · rw [measureReal_compl_eq hmeasN₀, measureReal_def, hnullN₀, ENNReal.toReal_zero]
        linarith [hδ.1]
      · have hω' : ∀ t < T, Z t ω - M t ω = 0 := fun t ht ↦ by
          by_contra hnot; exact hω (hsubN₀ fun hall ↦ hnot (hall t ht))
        rw [← hp0, zero_mul]
        exact le_of_eq (Finset.sum_eq_zero fun t ht ↦ hω' t (Finset.mem_range.mp ht))
    · set ε : ℝ := p * Real.sqrt (2 * (T : ℝ) * Real.log (1 / δ))
      have hlog : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_div hδ.1 |>.mpr hδ.2)
      have hstep : ∀ k < T, ∀ᵐ ω ∂P, |X (k + 1) ω - X k ω| ≤ p := fun k hk ↦
        (hD_bdd k hk).mono fun _ hω ↦ by simpa only [X, Finset.sum_range_succ, add_sub_cancel_left]
      have htail : P.real {ω | ε ≤ X T ω - X 0 ω} ≤ δ := by
        refine (hSup.measureReal_sub_ge_le_exp_const hp T hstep (by positivity)).trans_eq ?_
        have hden : 2 * (T : ℝ) * p ^ 2 ≠ 0 := by positivity
        have hsq : ε ^ 2 = p ^ 2 * (2 * (T : ℝ) * Real.log (1 / δ)) := by
          dsimp only [ε]; rw [mul_pow, Real.sq_sqrt (by positivity)]
        rw [show -ε ^ 2 / (2 * (T : ℝ) * p ^ 2) = Real.log δ by
          rw [hsq, one_div, Real.log_inv]; field_simp [hden], Real.exp_log hδ.1]
      let S : Set Ω := {ω | X T ω < ε}
      have hS_meas : MeasurableSet S :=
        measurableSet_lt ((hSup.1 T).mono (ℱ.le T)).measurable measurable_const
      have hS_prob : 1 - δ ≤ P.real S := by
        have hc := measureReal_compl_eq (P := P) hS_meas
        rw [show Sᶜ = {ω | ε ≤ X T ω - X 0 ω} by ext ω; simp [S, X]] at hc; linarith
      obtain ⟨N, hsubN, hmeasN, hnullN⟩ :=
        exists_measurable_superset_of_null (ae_iff.mp (ae_ball_lt T hcond))
      refine ⟨S ∩ Nᶜ, hS_meas.inter hmeasN.compl, ?_, fun ω ⟨hωS, hωN⟩ ↦ ?_⟩
      · have hN_prob : 1 - 0 ≤ P.real Nᶜ := by
          rw [measureReal_compl_eq hmeasN, measureReal_def, hnullN, ENNReal.toReal_zero, sub_zero]
        linarith [measureReal_inter_ge_of_measurableSet_left hS_meas hS_prob hN_prob]
      · have hωM : ∀ t < T, P[Z t | ℱ t] ω = M t ω := fun t ht ↦ by
          by_contra hnot; exact hωN (hsubN fun hall ↦ hnot (hall t ht))
        have hsum_eq : ∑ t ∈ Finset.range T, (Z t ω - M t ω) = X T ω :=
          Finset.sum_congr rfl fun t ht ↦ by
            have ht' := Finset.mem_range.mp ht; simp only [D, ht', ↓reduceIte, hωM t ht']
        exact hsum_eq.trans_le (le_of_lt hωS)

/-! ### Lemma B.1 and Propositions 4.1–4.2: Version Space, Optimism, and Pessimism -/

/-- Deterministic trajectory form of Lemma B.1: if `fStar ∈ F₀` has cumulative squared deviation at
most `regOR` over `T` rounds, then `fStar ∈ versionSpace F₀ a x zHat regOR t` for all `t ≤ T`. -/
theorem fStar_mem_versionSpace_of_sq_error_le {A X : Type*} {F₀ : Set (A × X → ℝ)}
    {fStar : A × X → ℝ} {T : ℕ} {a : ℕ → A} {x : ℕ → X} {zHat : ℕ → ℝ} {regOR : ℝ}
    (hfStar : fStar ∈ F₀) (herr : ∑ s ∈ Finset.range T, (zHat s - fStar (a s, x s)) ^ 2 ≤ regOR) :
    ∀ t ≤ T, fStar ∈ versionSpace F₀ a x zHat regOR t := fun t ht ↦ by
  rw [mem_versionSpace_iff]
  refine ⟨hfStar, ?_⟩
  rw [show ∑ s ∈ Finset.range t, (fStar (a s, x s) - zHat s) ^ 2 =
      ∑ s ∈ Finset.range t, (zHat s - fStar (a s, x s)) ^ 2 from
    Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht)
    fun _ _ _ ↦ sq_nonneg _).trans herr

/-- **Lemma B.1 (`lem:ap:confidenceinterval`)**: under `fStar ∈ initialSafeClass F A₀` and
`SatisfiesOnlineRegressionOracle`, with probability at least `1 - δ`, `fStar` lies in `versionSpace`
simultaneously at every round `t ≤ T`. -/
theorem fStar_mem_versionSpace_of_regressionOracle {Ω A X : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {F : Set (A × X → ℝ)} {A₀ : Set A}
    {fStar : A × X → ℝ} {T : ℕ} {δ regOR : ℝ} {a : ℕ → Ω → A} {x : ℕ → Ω → X} {zHat : ℕ → Ω → ℝ}
    (hfStar : fStar ∈ initialSafeClass F A₀)
    (hOR : SatisfiesOnlineRegressionOracle P fStar T δ a x zHat regOR) :
    1 - δ ≤ P.real {ω | ∀ t ≤ T,
      fStar ∈ versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t} := by
  rw [satisfiesOnlineRegressionOracle_def] at hOR
  exact hOR.trans (measureReal_mono fun _ hω ↦ fStar_mem_versionSpace_of_sq_error_le hfStar hω)

/-- **Proposition 4.1 (`prop:mr:optimism`, simultaneous horizon form)**: when `F₀` is bounded below
pointwise by `L` on `A_set`, with probability at least `1 - δ`, `safeSet A_set fStar (x t ω)` lies
in `optimisticSet` simultaneously for every round `t < T`. -/
theorem safeSet_subset_optimisticSet_prob {Ω A X : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {A_set A₀ : Set A} {F : Set (A × X → ℝ)}
    {fStar : A × X → ℝ} {T : ℕ} {δ regOR L : ℝ} {a : ℕ → Ω → A} {x : ℕ → Ω → X} {zHat : ℕ → Ω → ℝ}
    (hfStar : fStar ∈ initialSafeClass F A₀)
    (hL : ∀ a' ∈ A_set, ∀ x' : X, ∀ g ∈ initialSafeClass F A₀, L ≤ g (a', x'))
    (hOR : SatisfiesOnlineRegressionOracle P fStar T δ a x zHat regOR) :
    1 - δ ≤ P.real {ω | ∀ t < T, safeSet A_set fStar (x t ω) ⊆ optimisticSet A_set
      (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t) (x t ω)} := by
  refine (fStar_mem_versionSpace_of_regressionOracle P hfStar hOR).trans
    (measureReal_mono fun ω hω t ht ↦ ?_)
  have hsub_vs := versionSpace_subset (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t
  exact safeSet_subset_optimisticSet (hω t ht.le) fun a' ha' g hg ↦ hL a' ha' (x t ω) g (hsub_vs hg)

/-- **Proposition 4.1 (`prop:mr:optimism`, single-round specialization)**: for any fixed round
`t < T`, `safeSet A_set fStar (x t ω) ⊆ optimisticSet ...` holds with probability `≥ 1 - δ`. -/
theorem safeSet_subset_optimisticSet_single_prob {Ω A X : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {A_set A₀ : Set A} {F : Set (A × X → ℝ)}
    {fStar : A × X → ℝ} {T t : ℕ} (ht : t < T) {δ regOR L : ℝ} {a : ℕ → Ω → A} {x : ℕ → Ω → X}
    {zHat : ℕ → Ω → ℝ} (hfStar : fStar ∈ initialSafeClass F A₀)
    (hL : ∀ a' ∈ A_set, ∀ x' : X, ∀ g ∈ initialSafeClass F A₀, L ≤ g (a', x'))
    (hOR : SatisfiesOnlineRegressionOracle P fStar T δ a x zHat regOR) :
    1 - δ ≤ P.real {ω | safeSet A_set fStar (x t ω) ⊆ optimisticSet A_set
      (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t) (x t ω)} :=
  (safeSet_subset_optimisticSet_prob P hfStar hL hOR).trans (measureReal_mono fun _ hω ↦ hω t ht)

/-- **Proposition 4.2 (`prop:mr:pessimism`)**: with probability at least `1 - δ`, simultaneously for
every round `t < T`, `pessimisticSet ⊆ safeSet` and every `a' ∈ pessimisticSet` satisfies
`IsSafeAction fStar a' (x t ω)`. -/
theorem pessimisticSet_safe_prob {Ω A X : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (A_set : Set A) {A₀ : Set A} {F : Set (A × X → ℝ)}
    {fStar : A × X → ℝ} {T : ℕ} {δ regOR : ℝ} {a : ℕ → Ω → A} {x : ℕ → Ω → X} {zHat : ℕ → Ω → ℝ}
    (hfStar : fStar ∈ initialSafeClass F A₀)
    (hOR : SatisfiesOnlineRegressionOracle P fStar T δ a x zHat regOR) :
    1 - δ ≤ P.real {ω | ∀ t < T,
      (pessimisticSet A_set
        (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t) (x t ω) ⊆
          safeSet A_set fStar (x t ω)) ∧
      ∀ a' ∈ pessimisticSet A_set
        (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t) (x t ω),
          IsSafeAction fStar a' (x t ω)} := by
  refine (fStar_mem_versionSpace_of_regressionOracle P hfStar hOR).trans
    (measureReal_mono fun ω hω t ht ↦ ?_)
  have hsub := pessimisticSet_subset_safeSet (A_set := A_set) (hω t ht.le) (x t ω)
  exact ⟨hsub, fun a' ha' ↦ isSafeAction_iff.mpr (mem_safeSet_iff.mp (hsub ha')).2⟩

/-- Trajectory corollary of Proposition 4.2: if `a t ω ∈ pessimisticSet` for all `t < T`, then with
probability at least `1 - δ` all played actions are safe. -/
theorem pessimistic_trajectory_safe_prob {Ω A X : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {A_set A₀ : Set A} {F : Set (A × X → ℝ)}
    {fStar : A × X → ℝ} {T : ℕ} {δ regOR : ℝ} {a : ℕ → Ω → A} {x : ℕ → Ω → X} {zHat : ℕ → Ω → ℝ}
    (hfStar : fStar ∈ initialSafeClass F A₀)
    (hOR : SatisfiesOnlineRegressionOracle P fStar T δ a x zHat regOR)
    (ha_pess : ∀ t < T, ∀ ω, a t ω ∈ pessimisticSet A_set
      (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t) (x t ω)) :
    1 - δ ≤ P.real {ω | ∀ t < T, IsSafeAction fStar (a t ω) (x t ω)} :=
  (pessimisticSet_safe_prob P A_set hfStar hOR).trans
    (measureReal_mono fun ω hω t ht ↦ (hω t ht).2 (a t ω) (ha_pess t ht ω))

/-! ### Lemmas B.2 and B.3: Version-Space Width Count and Cumulative Width Bounds -/

/-- **Lemma B.2 (`lem:ap:violationbound`)**: deterministic bound on the number of rounds `t < T`
at which the version-space width exceeds `ε > 0`. -/
theorem card_versionSpace_width_gt_le {A X : Type*} {F₀ : Set (A × X → ℝ)}
    {a : ℕ → A} {x : ℕ → X} {zHat : ℕ → ℝ} {regOR ε : ℝ}
    (hε : 0 < ε) (hreg : 0 ≤ regOR) (hfin : ProbabilityTheory.eluderDim F₀ ε ≠ ⊤) (T : ℕ) :
    (((Finset.range T).filter (fun t ↦
      ε < ProbabilityTheory.classWidth (versionSpace F₀ a x zHat regOR t) (a t, x t))).card : ℝ) ≤
        (4 * regOR / ε ^ 2 + 1) * ((ProbabilityTheory.eluderDim F₀ ε).toNat : ℝ) := by
  simpa only [versionSpace_def] using
    ProbabilityTheory.card_classWidth_gt_le (u := fun s ↦ (a s, x s)) (z := zHat) hε hreg hfin T

/-- **Lemma B.3a (`lem:ap:sumofwidths`, unconditional `B`-bounded realized sum)**: for `0 < B`,
`0 ≤ regOR`, and `B`-bounded `F₀`, the cumulative realized version-space width over `T` rounds is
at most `eluderComplexityBoundBounded F₀ B regOR T`. -/
theorem sum_versionSpace_width_le_bounded {A X : Type*} {F₀ : Set (A × X → ℝ)}
    {a : ℕ → A} {x : ℕ → X} {zHat : ℕ → ℝ} {B regOR : ℝ}
    (hB : 0 < B) (hbound : ∀ f ∈ F₀, ∀ u : A × X, |f u| ≤ B) (hreg : 0 ≤ regOR) (T : ℕ) :
    ∑ t ∈ Finset.range T,
        ProbabilityTheory.classWidth (versionSpace F₀ a x zHat regOR t) (a t, x t) ≤
      eluderComplexityBoundBounded F₀ B regOR T := by
  simpa only [versionSpace_def] using
    sum_classWidth_le_eluderComplexityBoundBounded (u := fun s ↦ (a s, x s)) (z := zHat)
      hB hbound hreg T

/-- **Lemma B.3a (`lem:ap:sumofwidths`, threshold regime `B ^ 2 / 2 ≤ regOR`)**: when
`B ^ 2 / 2 ≤ regOR` (in particular `1 / 2 ≤ regOR` for `B = 1`), the cumulative realized
version-space width over `T` rounds is at most `eluderComplexityBound F₀ regOR T`. -/
theorem sum_versionSpace_width_le {A X : Type*} {F₀ : Set (A × X → ℝ)}
    {a : ℕ → A} {x : ℕ → X} {zHat : ℕ → ℝ} {B regOR : ℝ}
    (hB : 0 < B) (hbound : ∀ f ∈ F₀, ∀ u : A × X, |f u| ≤ B) (hreg : B ^ 2 / 2 ≤ regOR) (T : ℕ) :
    ∑ t ∈ Finset.range T,
        ProbabilityTheory.classWidth (versionSpace F₀ a x zHat regOR t) (a t, x t) ≤
      eluderComplexityBound F₀ regOR T := by
  simpa only [versionSpace_def] using
    sum_classWidth_le_eluderComplexityBound (u := fun s ↦ (a s, x s)) (z := zHat)
      hB hbound hreg T

private lemma integral_sum_condExp_width_le_of_pathwise {Ω A X : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace A] (P : Measure Ω) [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {F₀ : Set (A × X → ℝ)} {a : ℕ → Ω → A} {x : ℕ → Ω → X} {zHat : ℕ → Ω → ℝ}
    {p : ℕ → Ω → Measure A} {B regOR C : ℝ} {T : ℕ} (hB : 0 < B)
    (hbound : ∀ f ∈ F₀, ∀ u : A × X, |f u| ≤ B)
    (hW_meas : ∀ t < T, Measurable fun ω ↦
      ProbabilityTheory.classWidth (versionSpace F₀ (a · ω) (x · ω) (zHat · ω) regOR t)
        (a t ω, x t ω))
    (hcond : ∀ t < T, P[fun ω ↦
      ProbabilityTheory.classWidth (versionSpace F₀ (a · ω) (x · ω) (zHat · ω) regOR t)
        (a t ω, x t ω) | ℱ t] =ᵐ[P] fun ω ↦
      ∫ a', ProbabilityTheory.classWidth (versionSpace F₀ (a · ω) (x · ω) (zHat · ω) regOR t)
        (a', x t ω) ∂(p t ω))
    (hpath : ∀ ω, ∑ t ∈ Finset.range T,
      ProbabilityTheory.classWidth (versionSpace F₀ (a · ω) (x · ω) (zHat · ω) regOR t)
        (a t ω, x t ω) ≤ C) :
    ∫ ω, (∑ t ∈ Finset.range T,
      ∫ a', ProbabilityTheory.classWidth (versionSpace F₀ (a · ω) (x · ω) (zHat · ω) regOR t)
        (a', x t ω) ∂(p t ω)) ∂P ≤ C := by
  let W : ℕ → Ω → ℝ := fun t ω ↦
    ProbabilityTheory.classWidth (versionSpace F₀ (a · ω) (x · ω) (zHat · ω) regOR t) (a t ω, x t ω)
  let M : ℕ → Ω → ℝ := fun t ω ↦
    ∫ a', ProbabilityTheory.classWidth (versionSpace F₀ (a · ω) (x · ω) (zHat · ω) regOR t)
      (a', x t ω) ∂(p t ω)
  have hW_int : ∀ t ∈ Finset.range T, Integrable (W t) P := fun t ht ↦ by
    refine Integrable.of_bound (hW_meas t (Finset.mem_range.mp ht)).aestronglyMeasurable (2 * B)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    let V := versionSpace F₀ (a · ω) (x · ω) (zHat · ω) regOR t
    have hV : V ⊆ F₀ := versionSpace_subset F₀ (a · ω) (x · ω) (zHat · ω) regOR t
    rw [Real.norm_of_nonneg (ProbabilityTheory.classWidth_nonneg V (a t ω, x t ω))]
    exact ProbabilityTheory.classWidth_le_two_mul (G := V) hB.le fun f hf ↦
      hbound f (hV hf) (a t ω, x t ω)
  have hM_int : ∀ t ∈ Finset.range T, Integrable (M t) P := fun t ht ↦
    integrable_condExp.congr (hcond t (Finset.mem_range.mp ht))
  calc
    ∫ ω, (∑ t ∈ Finset.range T, M t ω) ∂P
      = ∑ t ∈ Finset.range T, ∫ ω, M t ω ∂P := integral_finsetSum _ hM_int
    _ = ∑ t ∈ Finset.range T, ∫ ω, W t ω ∂P := Finset.sum_congr rfl fun t ht ↦ by
        rw [← integral_congr_ae (hcond t (Finset.mem_range.mp ht)), integral_condExp (ℱ.le t)]
    _ = ∫ ω, (∑ t ∈ Finset.range T, W t ω) ∂P := (integral_finsetSum _ hW_int).symm
    _ ≤ ∫ _, C ∂P := integral_mono (integrable_finsetSum _ hW_int) (integrable_const _) hpath
    _ = C := by simp

/-- **Lemma B.3b (`lem:ap:sumofwidths`, unconditional expectation in the `B`-bounded regime)**:
the unconditional expectation of cumulative conditional expected widths is at most
`eluderComplexityBoundBounded F₀ B regOR T`. -/
theorem integral_sum_condExp_versionSpace_width_le_bounded {Ω A X : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace A] (P : Measure Ω) [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {F₀ : Set (A × X → ℝ)} {a : ℕ → Ω → A} {x : ℕ → Ω → X}
    {zHat : ℕ → Ω → ℝ} {p : ℕ → Ω → Measure A} {B regOR : ℝ} {T : ℕ}
    (hB : 0 < B) (hbound : ∀ f ∈ F₀, ∀ u : A × X, |f u| ≤ B) (hreg : 0 ≤ regOR)
    (hW_meas : ∀ t < T, Measurable fun ω ↦
      ProbabilityTheory.classWidth (versionSpace F₀ (a · ω) (x · ω) (zHat · ω) regOR t)
        (a t ω, x t ω))
    (hcond : ∀ t < T, P[fun ω ↦
      ProbabilityTheory.classWidth (versionSpace F₀ (a · ω) (x · ω) (zHat · ω) regOR t)
        (a t ω, x t ω) | ℱ t] =ᵐ[P] fun ω ↦
      ∫ a', ProbabilityTheory.classWidth (versionSpace F₀ (a · ω) (x · ω) (zHat · ω) regOR t)
        (a', x t ω) ∂(p t ω)) :
    ∫ ω, (∑ t ∈ Finset.range T,
      ∫ a', ProbabilityTheory.classWidth (versionSpace F₀ (a · ω) (x · ω) (zHat · ω) regOR t)
        (a', x t ω) ∂(p t ω)) ∂P ≤ eluderComplexityBoundBounded F₀ B regOR T :=
  integral_sum_condExp_width_le_of_pathwise P hB hbound hW_meas hcond fun _ ↦
    sum_versionSpace_width_le_bounded hB hbound hreg T

/-- **Lemma B.3b (`lem:ap:sumofwidths`, unconditional expectation in the threshold regime
`B ^ 2 / 2 ≤ regOR`)**: under `B ^ 2 / 2 ≤ regOR`, the unconditional expectation of cumulative
conditional expected widths is at most `eluderComplexityBound F₀ regOR T`. -/
theorem integral_sum_condExp_versionSpace_width_le {Ω A X : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace A] (P : Measure Ω) [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {F₀ : Set (A × X → ℝ)} {a : ℕ → Ω → A} {x : ℕ → Ω → X}
    {zHat : ℕ → Ω → ℝ} {p : ℕ → Ω → Measure A} {B regOR : ℝ} {T : ℕ}
    (hB : 0 < B) (hbound : ∀ f ∈ F₀, ∀ u : A × X, |f u| ≤ B) (hreg : B ^ 2 / 2 ≤ regOR)
    (hW_meas : ∀ t < T, Measurable fun ω ↦
      ProbabilityTheory.classWidth (versionSpace F₀ (a · ω) (x · ω) (zHat · ω) regOR t)
        (a t ω, x t ω))
    (hcond : ∀ t < T, P[fun ω ↦
      ProbabilityTheory.classWidth (versionSpace F₀ (a · ω) (x · ω) (zHat · ω) regOR t)
        (a t ω, x t ω) | ℱ t] =ᵐ[P] fun ω ↦
      ∫ a', ProbabilityTheory.classWidth (versionSpace F₀ (a · ω) (x · ω) (zHat · ω) regOR t)
        (a', x t ω) ∂(p t ω)) :
    ∫ ω, (∑ t ∈ Finset.range T,
      ∫ a', ProbabilityTheory.classWidth (versionSpace F₀ (a · ω) (x · ω) (zHat · ω) regOR t)
        (a', x t ω) ∂(p t ω)) ∂P ≤ eluderComplexityBound F₀ regOR T :=
  integral_sum_condExp_width_le_of_pathwise P hB hbound hW_meas hcond fun _ ↦
    sum_versionSpace_width_le hB hbound hreg T

private lemma exists_azuma_condExp_width_event {Ω A X : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace A] {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {F₀ : Set (A × X → ℝ)} {F_seq : ℕ → Ω → Set (A × X → ℝ)} {a : ℕ → Ω → A} {x : ℕ → Ω → X}
    {p : ℕ → Ω → Measure A} {B δ : ℝ} {T : ℕ} (hB : 0 ≤ B) (hδ : δ ∈ Set.Ioo 0 1)
    (hbound : ∀ f ∈ F₀, ∀ u : A × X, |f u| ≤ B) (hF_sub : ∀ t < T, ∀ ω, F_seq t ω ⊆ F₀)
    (hW_meas : ∀ t < T, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦
      ProbabilityTheory.classWidth (F_seq t ω) (a t ω, x t ω)))
    (hcond : ∀ t < T, P[fun ω ↦
      ProbabilityTheory.classWidth (F_seq t ω) (a t ω, x t ω) | ℱ t] =ᵐ[P] fun ω ↦
      ∫ a', ProbabilityTheory.classWidth (F_seq t ω) (a', x t ω) ∂(p t ω)) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ P.real E ∧
      ∀ ω ∈ E, ∑ t ∈ Finset.range T,
        ((∫ a', ProbabilityTheory.classWidth (F_seq t ω) (a', x t ω) ∂(p t ω)) -
          ProbabilityTheory.classWidth (F_seq t ω) (a t ω, x t ω)) ≤
        2 * B * Real.sqrt (2 * (T : ℝ) * Real.log (1 / δ)) := by
  let W : ℕ → Ω → ℝ := fun t ω ↦ ProbabilityTheory.classWidth (F_seq t ω) (a t ω, x t ω)
  let Z : ℕ → Ω → ℝ := fun t ↦ -W t
  let M : ℕ → Ω → ℝ := fun t ω ↦
    -∫ a', ProbabilityTheory.classWidth (F_seq t ω) (a', x t ω) ∂(p t ω)
  have hZ_bdd : ∀ t < T, ∀ᵐ ω ∂P, Z t ω ∈ Set.Icc (-(2 * B)) 0 := fun t ht ↦
    Filter.Eventually.of_forall fun ω ↦ by
      have hnn := ProbabilityTheory.classWidth_nonneg (F_seq t ω) (a t ω, x t ω)
      have hhi := ProbabilityTheory.classWidth_le_two_mul (G := F_seq t ω) hB fun f hf ↦
        hbound f (hF_sub t ht ω hf) (a t ω, x t ω)
      exact ⟨by dsimp only [Z, W, Pi.neg_apply]; linarith,
             by dsimp only [Z, W, Pi.neg_apply]; linarith⟩
  have hcond_neg : ∀ t < T, P[Z t | ℱ t] =ᵐ[P] M t := fun t ht ↦ by
    filter_upwards [condExp_neg (W t) (ℱ t), hcond t ht] with ω h1 h2
    have h1' : P[Z t | ℱ t] ω = -P[W t | ℱ t] ω := h1
    have h2' : P[W t | ℱ t] ω =
        ∫ a', ProbabilityTheory.classWidth (F_seq t ω) (a', x t ω) ∂(p t ω) := h2
    dsimp only [M]; rw [h1', h2']
  obtain ⟨E, hE_meas, hE_prob, hE_le⟩ :=
    azuma_sum_sub_condExp_le_of_mem_Icc (Z := Z) (by linarith : -(2 * B) ≤ (0 : ℝ)) hδ
      (fun t ht ↦ (hW_meas t ht).neg) hZ_bdd hcond_neg
  refine ⟨E, hE_meas, hE_prob, fun ω hω ↦ ?_⟩
  have h := hE_le ω hω
  rw [show (0 : ℝ) - -(2 * B) = 2 * B by ring] at h
  have hsum : ∑ t ∈ Finset.range T,
      ((∫ a', ProbabilityTheory.classWidth (F_seq t ω) (a', x t ω) ∂(p t ω)) - W t ω) =
      ∑ t ∈ Finset.range T, (Z t ω - M t ω) :=
    Finset.sum_congr rfl fun _ _ ↦ by dsimp only [Z, W, M, Pi.neg_apply]; ring
  exact hsum.trans_le h

/-- **Lemma B.3c (`lem:ap:sumofwidths`, high-probability conditional-expectation width bound)**:
via Azuma–Hoeffding concentration (`MeasureTheory.Supermartingale.measureReal_sub_ge_le_exp_const`),
with probability at least `1 - δ`, the cumulative conditional expected version-space width is at
most the realized width sum plus `2 * B * √(2 T log(1/δ))`, hence bounded in both the unconditional
`B`-bounded and `B ^ 2 / 2 ≤ regOR` regimes. -/
theorem sum_condExp_versionSpace_width_prob_le {Ω A X : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace A] (P : Measure Ω) [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {F₀ : Set (A × X → ℝ)} {a : ℕ → Ω → A} {x : ℕ → Ω → X} {zHat : ℕ → Ω → ℝ}
    {p : ℕ → Ω → Measure A} {B regOR δ : ℝ} {T : ℕ} (hB : 0 < B)
    (hbound : ∀ f ∈ F₀, ∀ u : A × X, |f u| ≤ B) (hreg : 0 ≤ regOR) (hδ : δ ∈ Set.Ioo 0 1)
    (hW_meas : ∀ t < T, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦
      ProbabilityTheory.classWidth (versionSpace F₀ (a · ω) (x · ω) (zHat · ω) regOR t)
        (a t ω, x t ω)))
    (hcond : ∀ t < T, P[fun ω ↦
      ProbabilityTheory.classWidth (versionSpace F₀ (a · ω) (x · ω) (zHat · ω) regOR t)
        (a t ω, x t ω) | ℱ t] =ᵐ[P] fun ω ↦
      ∫ a', ProbabilityTheory.classWidth (versionSpace F₀ (a · ω) (x · ω) (zHat · ω) regOR t)
        (a', x t ω) ∂(p t ω)) :
    1 - δ ≤ P.real {ω |
      let F_seq := fun t ↦ versionSpace F₀ (a · ω) (x · ω) (zHat · ω) regOR t
      let W_az := 2 * B * Real.sqrt (2 * (T : ℝ) * Real.log (1 / δ))
      ∑ t ∈ Finset.range T, ∫ a', ProbabilityTheory.classWidth (F_seq t) (a', x t ω) ∂(p t ω) ≤
        (∑ t ∈ Finset.range T, ProbabilityTheory.classWidth (F_seq t) (a t ω, x t ω)) + W_az ∧
      ∑ t ∈ Finset.range T, ∫ a', ProbabilityTheory.classWidth (F_seq t) (a', x t ω) ∂(p t ω) ≤
        eluderComplexityBoundBounded F₀ B regOR T + W_az ∧
      (B ^ 2 / 2 ≤ regOR →
        ∑ t ∈ Finset.range T, ∫ a', ProbabilityTheory.classWidth (F_seq t) (a', x t ω) ∂(p t ω) ≤
          eluderComplexityBound F₀ regOR T + W_az)} := by
  obtain ⟨E, _, hE_prob, hE_le⟩ := exists_azuma_condExp_width_event hB.le hδ hbound
    (fun t _ ω ↦ versionSpace_subset F₀ (a · ω) (x · ω) (zHat · ω) regOR t) hW_meas hcond
  refine hE_prob.trans (measureReal_mono fun ω hω ↦ ?_)
  dsimp only [Set.mem_ofPred_eq]
  have hdiff := hE_le ω hω; rw [Finset.sum_sub_distrib] at hdiff
  have hpath := sum_versionSpace_width_le_bounded (a := (a · ω)) (x := (x · ω)) (zHat := (zHat · ω))
    hB hbound hreg T
  refine ⟨by linarith, by linarith, fun hth ↦ ?_⟩
  linarith [sum_versionSpace_width_le (a := (a · ω)) (x := (x · ω)) (zHat := (zHat · ω))
    hB hbound hth T]

/-! ### Theorem 4.3: Main Constrained Regret Upper Bounds -/

/-- Monotonicity of `stepTradeoff` in `κ`: increasing `κ` decreases `stepTradeoff` since expected
class width is nonnegative. -/
theorem stepTradeoff_antitone_kappa {A X Y : Type*} [MeasurableSpace A] (ℓ : A → X → Y → ℝ)
    {κ₁ κ₂ : ℝ} (hκ : κ₁ ≤ κ₂) (pTilde p : Measure A) (G : Set (A × X → ℝ)) (x : X) :
    stepTradeoff ℓ κ₂ pTilde p G x ≤ stepTradeoff ℓ κ₁ pTilde p G x := by
  rw [stepTradeoff_def, stepTradeoff_def]
  have hw : 0 ≤ ∫ a, ProbabilityTheory.classWidth G (a, x) ∂p :=
    integral_nonneg fun a ↦ ProbabilityTheory.classWidth_nonneg G (a, x)
  linarith [mul_le_mul_of_nonneg_right hκ hw]

/-- Pointwise upper bound criterion for `stepTradeoff ℓ κ pTilde p G x ≤ 0` when `0 ≤ κ` and every
expected-loss difference is bounded by `κ` times the expected class width. -/
theorem stepTradeoff_nonpos_of_le_mul_width {A X Y : Type*} [MeasurableSpace A]
    {ℓ : A → X → Y → ℝ} {κ : ℝ} {pTilde p : Measure A} {G : Set (A × X → ℝ)} {x : X} (hκ : 0 ≤ κ)
    (hle : ∀ y : Y, (∫ a, ℓ a x y ∂p) - (∫ a, ℓ a x y ∂pTilde) ≤
      κ * ∫ a, ProbabilityTheory.classWidth G (a, x) ∂p) :
    stepTradeoff ℓ κ pTilde p G x ≤ 0 := by
  rw [stepTradeoff_def]
  have hw : 0 ≤ κ * ∫ a, ProbabilityTheory.classWidth G (a, x) ∂p :=
    mul_nonneg hκ (integral_nonneg fun a ↦ ProbabilityTheory.classWidth_nonneg G (a, x))
  have hsup : sSup (Set.range fun y : Y ↦ (∫ a, ℓ a x y ∂p) - (∫ a, ℓ a x y ∂pTilde)) ≤
      κ * ∫ a, ProbabilityTheory.classWidth G (a, x) ∂p := by
    refine Real.sSup_le ?_ hw; rintro _ ⟨y, rfl⟩; exact hle y
  linarith

private lemma safe_of_mem_pessimistic {A X : Type*} {A_set : Set A} {G : Set (A × X → ℝ)}
    {fStar : A × X → ℝ} {x : X} {a : A} (hf : fStar ∈ G) (ha : a ∈ pessimisticSet A_set G x) :
    IsSafeAction fStar a x :=
  isSafeAction_iff.mpr (mem_safeSet_iff.mp (pessimisticSet_subset_safeSet hf x ha)).2

/-- Deterministic pathwise decomposition of `constrainedRegret` along a single trajectory of
Algorithm 1 (`alg:su:gen`) on the joint event where both online regression and online learning
oracles succeed. -/
theorem constrainedRegret_le_stepTradeoff_sum_pathwise {A X Y : Type*} [MeasurableSpace A]
    {A_set A₀ : Set A} {F : Set (A × X → ℝ)} {ℓ : A → X → Y → ℝ} {fStar : A × X → ℝ}
    {T : ℕ} {a : ℕ → A} {x : ℕ → X} {y : ℕ → Y} {zHat : ℕ → ℝ} {pTilde p : ℕ → Measure A}
    {L_ℓ U_ℓ B_f regOR regOL : ℝ} (κ : ℝ)
    (hA₀_ne : A₀.Nonempty) (hA₀_sub : A₀ ⊆ A_set) (hfStar : fStar ∈ initialSafeClass F A₀)
    (hF_bdd : ∀ f ∈ initialSafeClass F A₀, ∀ u : A × X, |f u| ≤ B_f)
    (hℓ_Icc : ∀ a' ∈ A_set, ∀ t < T, ∀ y' : Y, ℓ a' (x t) y' ∈ Set.Icc L_ℓ U_ℓ)
    (hOR : ∑ t ∈ Finset.range T, (zHat t - fStar (a t, x t)) ^ 2 ≤ regOR)
    (hpTilde : ∀ t < T, IsSupportedProbMeasure (pTilde t)
      (optimisticSet A_set (versionSpace (initialSafeClass F A₀) a x zHat regOR t) (x t)))
    (hp : ∀ t < T, IsSupportedProbMeasure (p t)
      (pessimisticSet A_set (versionSpace (initialSafeClass F A₀) a x zHat regOR t) (x t)))
    (hOL : (∑ t ∈ Finset.range T, ∫ a', ℓ a' (x t) (y t) ∂(pTilde t)) -
      sInf ((fun a' ↦ ∑ t ∈ Finset.range T, ℓ a' (x t) (y t)) ''
        (⋂ t ∈ Finset.range T,
          optimisticSet A_set (versionSpace (initialSafeClass F A₀) a x zHat regOR t) (x t))) ≤
      regOL) :
    constrainedRegret A_set ℓ fStar T a x y ≤
      (∑ t ∈ Finset.range T, stepTradeoff ℓ κ (pTilde t) (p t)
        (versionSpace (initialSafeClass F A₀) a x zHat regOR t) (x t)) +
      κ * (∑ t ∈ Finset.range T, ProbabilityTheory.classWidth
        (versionSpace (initialSafeClass F A₀) a x zHat regOR t) (a t, x t)) + regOL +
      ∑ t ∈ Finset.range T, ((ℓ (a t) (x t) (y t) - ∫ a', ℓ a' (x t) (y t) ∂(p t)) +
        κ * ((∫ a', ProbabilityTheory.classWidth
          (versionSpace (initialSafeClass F A₀) a x zHat regOR t) (a', x t) ∂(p t)) -
          ProbabilityTheory.classWidth
            (versionSpace (initialSafeClass F A₀) a x zHat regOR t) (a t, x t))) := by
  let F₀ := initialSafeClass F A₀
  let F_seq : ℕ → Set (A × X → ℝ) := fun t ↦ versionSpace F₀ a x zHat regOR t
  let O_seq : ℕ → Set A := fun t ↦ optimisticSet A_set (F_seq t) (x t)
  have hf_mem := fStar_mem_versionSpace_of_sq_error_le hfStar hOR
  have hsafe_sub : ∀ t < T, safeSet A_set fStar (x t) ⊆ O_seq t := fun t ht ↦ by
    have hsub_vs := versionSpace_subset F₀ a x zHat regOR t
    exact safeSet_subset_optimisticSet (L := -B_f) (hf_mem t ht.le) fun a' _ g hg ↦
      (abs_le.mp (hF_bdd g (hsub_vs hg) (a', x t))).1
  have hA₀_hind :=
    initialSafe_subset_hindsightSafeSet hA₀_sub (mem_initialSafeClass_iff.mp hfStar).2 T x
  have hreg_le := constrainedRegret_le_of_inter_subset (a := a) (L := L_ℓ)
    (hA₀_ne.mono hA₀_hind) (hindsightSafeSet_subset_biInter hsafe_sub)
    (fun t _ ↦ optimisticSet_subset A_set (F_seq t) (x t))
    (fun a' ha' t ht ↦ (hℓ_Icc a' ha' t ht (y t)).1)
  have hstep_sum : ∑ t ∈ Finset.range T,
      ((∫ a', ℓ a' (x t) (y t) ∂(p t)) - (∫ a', ℓ a' (x t) (y t) ∂(pTilde t))) ≤
      (∑ t ∈ Finset.range T, stepTradeoff ℓ κ (pTilde t) (p t) (F_seq t) (x t)) +
        κ * (∑ t ∈ Finset.range T,
          ∫ a', ProbabilityTheory.classWidth (F_seq t) (a', x t) ∂(p t)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have ht' := Finset.mem_range.mp ht
    exact loss_diff_le_stepTradeoff_add_mul_width (y t) (bddAbove_range_integral_sub_of_mem
      ((hpTilde t ht').mono (optimisticSet_subset A_set (F_seq t) (x t)))
      ((hp t ht').mono (pessimisticSet_subset A_set (F_seq t) (x t)))
      fun a' ha' y' ↦ hℓ_Icc a' ha' t ht' y')
  have hcum_eq : cumLoss ℓ T a x y =
      (∑ t ∈ Finset.range T, (ℓ (a t) (x t) (y t) - ∫ a', ℓ a' (x t) (y t) ∂(p t))) +
      (∑ t ∈ Finset.range T,
        ((∫ a', ℓ a' (x t) (y t) ∂(p t)) - (∫ a', ℓ a' (x t) (y t) ∂(pTilde t)))) +
      (∑ t ∈ Finset.range T, ∫ a', ℓ a' (x t) (y t) ∂(pTilde t)) := by
    rw [cumLoss_def, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hwidth_split : κ * (∑ t ∈ Finset.range T,
        ∫ a', ProbabilityTheory.classWidth (F_seq t) (a', x t) ∂(p t)) =
      κ * (∑ t ∈ Finset.range T, ProbabilityTheory.classWidth (F_seq t) (a t, x t)) +
      ∑ t ∈ Finset.range T, κ * ((∫ a', ProbabilityTheory.classWidth (F_seq t) (a', x t) ∂(p t)) -
        ProbabilityTheory.classWidth (F_seq t) (a t, x t)) := by
    rw [← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hnoise : (∑ t ∈ Finset.range T, (ℓ (a t) (x t) (y t) - ∫ a', ℓ a' (x t) (y t) ∂(p t))) +
      (∑ t ∈ Finset.range T, κ * ((∫ a', ProbabilityTheory.classWidth (F_seq t) (a', x t) ∂(p t)) -
        ProbabilityTheory.classWidth (F_seq t) (a t, x t))) =
      ∑ t ∈ Finset.range T, ((ℓ (a t) (x t) (y t) - ∫ a', ℓ a' (x t) (y t) ∂(p t)) +
        κ * ((∫ a', ProbabilityTheory.classWidth (F_seq t) (a', x t) ∂(p t)) -
          ProbabilityTheory.classWidth (F_seq t) (a t, x t))) :=
    Finset.sum_add_distrib.symm
  linarith

/-- **Theorem 4.3 (`thm:main:maintheorem`, deterministic mapping `p_t = dirac a_t`)**: when `M`
outputs point-mass distributions `Measure.dirac (a t ω)` on `pessimisticSet`, with probability at
least `1 - 2 * δ` every action is safe and `constrainedRegret` satisfies the exact `κ`-infimum
bound without Azuma concentration slack. -/
theorem main_constrained_regret_bound {Ω A X Y : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace A] [MeasurableSingletonClass A] (P : Measure Ω) [IsProbabilityMeasure P]
    {A_set A₀ : Set A} {F : Set (A × X → ℝ)} {ℓ : A → X → Y → ℝ} {fStar : A × X → ℝ} {T : ℕ}
    {δ L_ℓ U_ℓ B_f regOR regOL : ℝ} {a : ℕ → Ω → A} {x : ℕ → Ω → X} {y : ℕ → Ω → Y}
    {zHat : ℕ → Ω → ℝ} {pTilde p : ℕ → Ω → Measure A}
    (hA₀_ne : A₀.Nonempty) (hA₀_sub : A₀ ⊆ A_set) (hfStar : fStar ∈ initialSafeClass F A₀)
    (hB_f : 0 < B_f) (hF_bdd : ∀ f ∈ initialSafeClass F A₀, ∀ u : A × X, |f u| ≤ B_f)
    (hℓ_Icc : ∀ a' ∈ A_set, ∀ x' : X, ∀ y' : Y, ℓ a' x' y' ∈ Set.Icc L_ℓ U_ℓ)
    (hzHat_meas : ∀ t < T, Measurable (zHat t))
    (hfStar_meas : ∀ t < T, Measurable fun ω ↦ fStar (a t ω, x t ω))
    (hOR : SatisfiesOnlineRegressionOracle P fStar T δ a x zHat regOR)
    (hOL : SatisfiesOnlineLearningOracle P ℓ T δ
      (fun t ω ↦ optimisticSet A_set
        (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t) (x t ω))
      x y pTilde regOL)
    (ha_pess : ∀ t < T, ∀ ω, a t ω ∈ pessimisticSet A_set
      (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t) (x t ω))
    (hp_dirac : ∀ t < T, ∀ ω, p t ω = Measure.dirac (a t ω)) :
    1 - 2 * δ ≤ P.real {ω |
      let F_seq := fun t ↦ versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t
      (∀ t < T, IsSafeAction fStar (a t ω) (x t ω)) ∧
      constrainedRegret A_set ℓ fStar T (a · ω) (x · ω) (y · ω) ≤
        sInf {v : ℝ | ∃ κ > 0,
          v = (∑ t ∈ Finset.range T, stepTradeoff ℓ κ (pTilde t ω) (p t ω) (F_seq t) (x t ω)) +
            κ * eluderComplexityBoundBounded (initialSafeClass F A₀) B_f regOR T} + regOL ∧
      (B_f ^ 2 / 2 ≤ regOR →
        constrainedRegret A_set ℓ fStar T (a · ω) (x · ω) (y · ω) ≤
          sInf {v : ℝ | ∃ κ > 0,
            v = (∑ t ∈ Finset.range T, stepTradeoff ℓ κ (pTilde t ω) (p t ω) (F_seq t) (x t ω)) +
              κ * eluderComplexityBound (initialSafeClass F A₀) regOR T} + regOL)} := by
  rw [satisfiesOnlineRegressionOracle_def] at hOR; rw [satisfiesOnlineLearningOracle_def] at hOL
  have hinter := measureReal_inter_ge_of_measurableSet_left
    (measurableSet_regressionEvent regOR hzHat_meas hfStar_meas) hOR hOL.2
  refine (by linarith : 1 - 2 * δ ≤ 1 - δ - δ).trans (hinter.trans (measureReal_mono ?_))
  rintro ω ⟨hω_OR, hω_OL⟩; dsimp only [Set.mem_ofPred_eq]
  set F_seq := fun t ↦ versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t
  have hreg_nn : 0 ≤ regOR := (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans hω_OR
  have hf_mem := fStar_mem_versionSpace_of_sq_error_le hfStar hω_OR
  have hp_supp : ∀ t < T, IsSupportedProbMeasure (p t ω) (pessimisticSet A_set (F_seq t) (x t ω)) :=
    fun t ht ↦ hp_dirac t ht ω ▸ isSupportedProbMeasure_dirac (ha_pess t ht ω)
  have hinf_of : ∀ {C : ℝ},
      (∑ t ∈ Finset.range T, ProbabilityTheory.classWidth (F_seq t) (a t ω, x t ω) ≤ C) →
      constrainedRegret A_set ℓ fStar T (a · ω) (x · ω) (y · ω) ≤
        sInf {v : ℝ | ∃ κ > 0,
          v = (∑ t ∈ Finset.range T, stepTradeoff ℓ κ (pTilde t ω) (p t ω) (F_seq t) (x t ω)) +
            κ * C} + regOL := fun {C} hC ↦ by
    have hinf : constrainedRegret A_set ℓ fStar T (a · ω) (x · ω) (y · ω) - regOL ≤
        sInf {v : ℝ | ∃ κ > 0,
          v = (∑ t ∈ Finset.range T, stepTradeoff ℓ κ (pTilde t ω) (p t ω) (F_seq t) (x t ω)) +
            κ * C} := by
      refine le_csInf ⟨_, 1, zero_lt_one, rfl⟩ ?_
      rintro _ ⟨κ, hκ, rfl⟩
      have hpath := constrainedRegret_le_stepTradeoff_sum_pathwise κ hA₀_ne hA₀_sub hfStar hF_bdd
        (fun a' ha' t _ y' ↦ hℓ_Icc a' ha' (x t ω) y') hω_OR (fun t ht ↦ hOL.1 t ht ω) hp_supp hω_OL
      have hzero : ∑ t ∈ Finset.range T,
          ((ℓ (a t ω) (x t ω) (y t ω) - ∫ a', ℓ a' (x t ω) (y t ω) ∂(p t ω)) +
            κ * ((∫ a', ProbabilityTheory.classWidth (F_seq t) (a', x t ω) ∂(p t ω)) -
              ProbabilityTheory.classWidth (F_seq t) (a t ω, x t ω))) = 0 :=
        Finset.sum_eq_zero fun t ht ↦ by
          rw [hp_dirac t (Finset.mem_range.mp ht) ω, integral_dirac, integral_dirac]; ring
      linarith [mul_le_mul_of_nonneg_left hC hκ.le]
    linarith
  exact ⟨fun t ht ↦ safe_of_mem_pessimistic (hf_mem t ht.le) (ha_pess t ht ω),
    hinf_of (sum_versionSpace_width_le_bounded hB_f hF_bdd hreg_nn T),
    fun hth ↦ hinf_of (sum_versionSpace_width_le hB_f hF_bdd hth T)⟩

/-- **Theorem 4.3 (`thm:main:maintheorem`, randomized `p_t`, single-Azuma fixed-`κ` form)**:
for any fixed `κ ≥ 0`, losses taking values in `[L_ℓ, U_ℓ]` on `A_set`, and `B_f`-bounded
constraints, concentrating `(ℓ(a_t) - E_{p_t}[ℓ]) + κ (E_{p_t}[Δ] - Δ(a_t))` in a single
Azuma–Hoeffding step yields safety and the `stepTradeoff` regret bound with probability `≥ 1 - 3δ`
(for `ℓ ∈ [0, 1]`, `U_ℓ - L_ℓ = 1`, giving `(1 + 2 * B_f * κ) * √(2 T log(1/δ))`). -/
theorem main_constrained_regret_bound_fixed_kappa {Ω A X Y : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace A] (P : Measure Ω) [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {A_set A₀ : Set A} {F : Set (A × X → ℝ)} {ℓ : A → X → Y → ℝ} {fStar : A × X → ℝ}
    {T : ℕ} {δ L_ℓ U_ℓ B_f regOR regOL κ : ℝ} {a : ℕ → Ω → A} {x : ℕ → Ω → X} {y : ℕ → Ω → Y}
    {zHat : ℕ → Ω → ℝ} {pTilde p : ℕ → Ω → Measure A}
    (hδ : δ ∈ Set.Ioo 0 1) (hκ : 0 ≤ κ)
    (hA₀_ne : A₀.Nonempty) (hA₀_sub : A₀ ⊆ A_set) (hfStar : fStar ∈ initialSafeClass F A₀)
    (hLU : L_ℓ ≤ U_ℓ) (hB_f : 0 < B_f)
    (hF_bdd : ∀ f ∈ initialSafeClass F A₀, ∀ u : A × X, |f u| ≤ B_f)
    (hℓ_Icc : ∀ a' ∈ A_set, ∀ x' : X, ∀ y' : Y, ℓ a' x' y' ∈ Set.Icc L_ℓ U_ℓ)
    (hzHat_meas : ∀ t < T, Measurable (zHat t))
    (hfStar_meas : ∀ t < T, Measurable fun ω ↦ fStar (a t ω, x t ω))
    (hℓ_meas : ∀ t < T, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ ℓ (a t ω) (x t ω) (y t ω)))
    (hW_meas : ∀ t < T, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦
      ProbabilityTheory.classWidth
        (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t) (a t ω, x t ω)))
    (hcond_ℓ : ∀ t < T, P[fun ω ↦ ℓ (a t ω) (x t ω) (y t ω) | ℱ t] =ᵐ[P]
      fun ω ↦ ∫ a', ℓ a' (x t ω) (y t ω) ∂(p t ω))
    (hcond_W : ∀ t < T, P[fun ω ↦
      ProbabilityTheory.classWidth
        (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t)
        (a t ω, x t ω) | ℱ t] =ᵐ[P] fun ω ↦
      ∫ a', ProbabilityTheory.classWidth
        (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t)
        (a', x t ω) ∂(p t ω))
    (hOR : SatisfiesOnlineRegressionOracle P fStar T δ a x zHat regOR)
    (hOL : SatisfiesOnlineLearningOracle P ℓ T δ
      (fun t ω ↦ optimisticSet A_set
        (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t) (x t ω))
      x y pTilde regOL)
    (hp_supp : ∀ t < T, ∀ ω, IsSupportedProbMeasure (p t ω)
      (pessimisticSet A_set
        (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t) (x t ω)))
    (ha_pess : ∀ t < T, ∀ ω, a t ω ∈ pessimisticSet A_set
      (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t) (x t ω)) :
    1 - 3 * δ ≤ P.real {ω |
      let F_seq := fun t ↦ versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t
      (∀ t < T, IsSafeAction fStar (a t ω) (x t ω)) ∧
      constrainedRegret A_set ℓ fStar T (a · ω) (x · ω) (y · ω) ≤
        (∑ t ∈ Finset.range T, stepTradeoff ℓ κ (pTilde t ω) (p t ω) (F_seq t) (x t ω)) +
        κ * eluderComplexityBoundBounded (initialSafeClass F A₀) B_f regOR T + regOL +
        (U_ℓ - L_ℓ + 2 * B_f * κ) * Real.sqrt (2 * (T : ℝ) * Real.log (1 / δ)) ∧
      (B_f ^ 2 / 2 ≤ regOR →
        constrainedRegret A_set ℓ fStar T (a · ω) (x · ω) (y · ω) ≤
          (∑ t ∈ Finset.range T, stepTradeoff ℓ κ (pTilde t ω) (p t ω) (F_seq t) (x t ω)) +
          κ * eluderComplexityBound (initialSafeClass F A₀) regOR T + regOL +
          (U_ℓ - L_ℓ + 2 * B_f * κ) * Real.sqrt (2 * (T : ℝ) * Real.log (1 / δ)))} := by
  let F₀ := initialSafeClass F A₀
  let F_seq : ℕ → Ω → Set (A × X → ℝ) :=
    fun t ω ↦ versionSpace F₀ (a · ω) (x · ω) (zHat · ω) regOR t
  let Z : ℕ → Ω → ℝ := fun t ω ↦
    ℓ (a t ω) (x t ω) (y t ω) - κ * ProbabilityTheory.classWidth (F_seq t ω) (a t ω, x t ω)
  let M : ℕ → Ω → ℝ := fun t ω ↦
    (∫ a', ℓ a' (x t ω) (y t ω) ∂(p t ω)) -
      κ * (∫ a', ProbabilityTheory.classWidth (F_seq t ω) (a', x t ω) ∂(p t ω))
  have ha_A : ∀ t < T, ∀ ω, a t ω ∈ A_set := fun t ht ω ↦
    pessimisticSet_subset A_set (F_seq t ω) (x t ω) (ha_pess t ht ω)
  have hZ_bdd : ∀ t < T, ∀ᵐ ω ∂P, Z t ω ∈ Set.Icc (L_ℓ - 2 * B_f * κ) U_ℓ := fun t ht ↦
    Filter.Eventually.of_forall fun ω ↦ by
      have hℓ_mem := hℓ_Icc (a t ω) (ha_A t ht ω) (x t ω) (y t ω)
      have hV : F_seq t ω ⊆ F₀ := versionSpace_subset F₀ (a · ω) (x · ω) (zHat · ω) regOR t
      have hw_nn := ProbabilityTheory.classWidth_nonneg (F_seq t ω) (a t ω, x t ω)
      have hw_hi := ProbabilityTheory.classWidth_le_two_mul (G := F_seq t ω) hB_f.le fun f hf ↦
        hF_bdd f (hV hf) (a t ω, x t ω)
      dsimp only [Z]; exact ⟨by nlinarith [hℓ_mem.1], by nlinarith [hℓ_mem.2]⟩
  have hcond_Z : ∀ t < T, P[Z t | ℱ t] =ᵐ[P] M t := fun t ht ↦ by
    have hℓ_int : Integrable (fun ω ↦ ℓ (a t ω) (x t ω) (y t ω)) P :=
      Integrable.of_bound ((hℓ_meas t ht).mono (ℱ.le (t + 1))).aestronglyMeasurable
        (max |L_ℓ| |U_ℓ|) (Filter.Eventually.of_forall fun ω ↦ by
          have hm := hℓ_Icc (a t ω) (ha_A t ht ω) (x t ω) (y t ω)
          rw [Real.norm_eq_abs]
          exact abs_le.mpr ⟨by linarith [neg_abs_le L_ℓ, le_max_left |L_ℓ| |U_ℓ|, hm.1],
            by linarith [le_abs_self U_ℓ, le_max_right |L_ℓ| |U_ℓ|, hm.2]⟩)
    have hW_int : Integrable (fun ω ↦
        ProbabilityTheory.classWidth (F_seq t ω) (a t ω, x t ω)) P :=
      Integrable.of_bound ((hW_meas t ht).mono (ℱ.le (t + 1))).aestronglyMeasurable (2 * B_f)
        (Filter.Eventually.of_forall fun ω ↦ by
          have hV : F_seq t ω ⊆ F₀ := versionSpace_subset F₀ (a · ω) (x · ω) (zHat · ω) regOR t
          rw [Real.norm_of_nonneg (ProbabilityTheory.classWidth_nonneg (F_seq t ω) (a t ω, x t ω))]
          exact ProbabilityTheory.classWidth_le_two_mul (G := F_seq t ω) hB_f.le fun f hf ↦
            hF_bdd f (hV hf) (a t ω, x t ω))
    filter_upwards [condExp_sub hℓ_int (hW_int.const_mul κ) (ℱ t),
      condExp_smul (m := ℱ t) (μ := P) κ
        (fun ω ↦ ProbabilityTheory.classWidth (F_seq t ω) (a t ω, x t ω)),
      hcond_ℓ t ht, hcond_W t ht] with ω hsub hsm h1 h2
    have hsm' :
        P[fun ω' ↦ κ * ProbabilityTheory.classWidth (F_seq t ω') (a t ω', x t ω') | ℱ t] ω =
        κ * P[fun ω' ↦ ProbabilityTheory.classWidth (F_seq t ω') (a t ω', x t ω') | ℱ t] ω := hsm
    have hsub' : P[Z t | ℱ t] ω =
        P[fun ω' ↦ ℓ (a t ω') (x t ω') (y t ω') | ℱ t] ω -
        P[fun ω' ↦ κ * ProbabilityTheory.classWidth (F_seq t ω') (a t ω', x t ω') | ℱ t] ω := hsub
    dsimp only [M]; rw [hsub', hsm', h1, h2]
  have hZ_meas : ∀ t < T, StronglyMeasurable[ℱ (t + 1)] (Z t) := fun t ht ↦
    (hℓ_meas t ht).sub ((hW_meas t ht).const_mul κ)
  obtain ⟨E_az, hmeas_az, hprob_az, hle_az⟩ :=
    azuma_sum_sub_condExp_le_of_mem_Icc (Z := Z) (by nlinarith : L_ℓ - 2 * B_f * κ ≤ U_ℓ) hδ
      hZ_meas hZ_bdd hcond_Z
  rw [satisfiesOnlineRegressionOracle_def] at hOR; rw [satisfiesOnlineLearningOracle_def] at hOL
  have hinter := measureReal_inter₃_ge
    (measurableSet_regressionEvent regOR hzHat_meas hfStar_meas) hmeas_az hOR hOL.2 hprob_az
  refine (by linarith : 1 - 3 * δ ≤ 1 - δ - δ - δ).trans (hinter.trans (measureReal_mono ?_))
  rintro ω ⟨⟨hω_OR, hω_OL⟩, hω_az⟩; dsimp only [Set.mem_ofPred_eq]
  have hreg_nn : 0 ≤ regOR := (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans hω_OR
  have hf_mem := fStar_mem_versionSpace_of_sq_error_le hfStar hω_OR
  have hpath := constrainedRegret_le_stepTradeoff_sum_pathwise κ hA₀_ne hA₀_sub hfStar hF_bdd
    (fun a' ha' t _ y' ↦ hℓ_Icc a' ha' (x t ω) y') hω_OR
    (fun t ht ↦ hOL.1 t ht ω) (fun t ht ↦ hp_supp t ht ω) hω_OL
  have hw := sum_versionSpace_width_le_bounded (a := (a · ω)) (x := (x · ω))
    (zHat := (zHat · ω)) hB_f hF_bdd hreg_nn T
  have haz := hle_az ω hω_az
  rw [show U_ℓ - (L_ℓ - 2 * B_f * κ) = U_ℓ - L_ℓ + 2 * B_f * κ by ring,
    show ∑ t ∈ Finset.range T, (Z t ω - M t ω) =
      ∑ t ∈ Finset.range T, ((ℓ (a t ω) (x t ω) (y t ω) - ∫ a', ℓ a' (x t ω) (y t ω) ∂(p t ω)) +
        κ * ((∫ a', ProbabilityTheory.classWidth (F_seq t ω) (a', x t ω) ∂(p t ω)) -
          ProbabilityTheory.classWidth (F_seq t ω) (a t ω, x t ω))) from
      Finset.sum_congr rfl fun _ _ ↦ by dsimp only [Z, M]; ring] at haz
  refine ⟨fun t ht ↦ safe_of_mem_pessimistic (hf_mem t ht.le) (ha_pess t ht ω),
    by linarith [mul_le_mul_of_nonneg_left hw hκ], fun hthresh ↦ ?_⟩
  linarith [mul_le_mul_of_nonneg_left (sum_versionSpace_width_le (a := (a · ω)) (x := (x · ω))
    (zHat := (zHat · ω)) hB_f hF_bdd hthresh T) hκ]

/-- **Theorem 4.3 (`thm:main:maintheorem`, uniform `κ_bar` corollary at confidence `1 - 3 * δ`)**:
when a deterministic constant `κ_bar ≥ 0` satisfies `stepTradeoff ℓ κ_bar ... ≤ 0` on every round
(such as `1 / Δ₀` in finite action spaces, `D_ℓ * D_x / b` in linear constraints, or
`r * D_ℓ * D_x / (b * c_lo)` in generalized linear constraints), Algorithm 1 achieves safety on
every round and bounded `constrainedRegret` with probability at least `1 - 3 * δ`. -/
theorem main_constrained_regret_bound_uniform_kappa {Ω A X Y : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace A] (P : Measure Ω) [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {A_set A₀ : Set A} {F : Set (A × X → ℝ)} {ℓ : A → X → Y → ℝ} {fStar : A × X → ℝ}
    {T : ℕ} {δ L_ℓ U_ℓ B_f regOR regOL κ_bar : ℝ} {a : ℕ → Ω → A} {x : ℕ → Ω → X}
    {y : ℕ → Ω → Y} {zHat : ℕ → Ω → ℝ} {pTilde p : ℕ → Ω → Measure A}
    (hδ : δ ∈ Set.Ioo 0 1) (hκ : 0 ≤ κ_bar)
    (hA₀_ne : A₀.Nonempty) (hA₀_sub : A₀ ⊆ A_set) (hfStar : fStar ∈ initialSafeClass F A₀)
    (hLU : L_ℓ ≤ U_ℓ) (hB_f : 0 < B_f)
    (hF_bdd : ∀ f ∈ initialSafeClass F A₀, ∀ u : A × X, |f u| ≤ B_f)
    (hℓ_Icc : ∀ a' ∈ A_set, ∀ x' : X, ∀ y' : Y, ℓ a' x' y' ∈ Set.Icc L_ℓ U_ℓ)
    (hzHat_meas : ∀ t < T, Measurable (zHat t))
    (hfStar_meas : ∀ t < T, Measurable fun ω ↦ fStar (a t ω, x t ω))
    (hℓ_meas : ∀ t < T, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ ℓ (a t ω) (x t ω) (y t ω)))
    (hW_meas : ∀ t < T, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦
      ProbabilityTheory.classWidth
        (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t) (a t ω, x t ω)))
    (hcond_ℓ : ∀ t < T, P[fun ω ↦ ℓ (a t ω) (x t ω) (y t ω) | ℱ t] =ᵐ[P]
      fun ω ↦ ∫ a', ℓ a' (x t ω) (y t ω) ∂(p t ω))
    (hcond_W : ∀ t < T, P[fun ω ↦
      ProbabilityTheory.classWidth
        (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t)
        (a t ω, x t ω) | ℱ t] =ᵐ[P] fun ω ↦
      ∫ a', ProbabilityTheory.classWidth
        (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t)
        (a', x t ω) ∂(p t ω))
    (hOR : SatisfiesOnlineRegressionOracle P fStar T δ a x zHat regOR)
    (hOL : SatisfiesOnlineLearningOracle P ℓ T δ
      (fun t ω ↦ optimisticSet A_set
        (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t) (x t ω))
      x y pTilde regOL)
    (hp_supp : ∀ t < T, ∀ ω, IsSupportedProbMeasure (p t ω)
      (pessimisticSet A_set
        (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t) (x t ω)))
    (ha_pess : ∀ t < T, ∀ ω, a t ω ∈ pessimisticSet A_set
      (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t) (x t ω))
    (hstep_nonpos : ∀ t < T, ∀ ω,
      stepTradeoff ℓ κ_bar (pTilde t ω) (p t ω)
        (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t) (x t ω) ≤ 0) :
    1 - 3 * δ ≤ P.real {ω |
      (∀ t < T, IsSafeAction fStar (a t ω) (x t ω)) ∧
      constrainedRegret A_set ℓ fStar T (a · ω) (x · ω) (y · ω) ≤
        κ_bar * eluderComplexityBoundBounded (initialSafeClass F A₀) B_f regOR T + regOL +
        (U_ℓ - L_ℓ + 2 * B_f * κ_bar) * Real.sqrt (2 * (T : ℝ) * Real.log (1 / δ)) ∧
      (B_f ^ 2 / 2 ≤ regOR →
        constrainedRegret A_set ℓ fStar T (a · ω) (x · ω) (y · ω) ≤
          κ_bar * eluderComplexityBound (initialSafeClass F A₀) regOR T + regOL +
          (U_ℓ - L_ℓ + 2 * B_f * κ_bar) * Real.sqrt (2 * (T : ℝ) * Real.log (1 / δ)))} := by
  refine (main_constrained_regret_bound_fixed_kappa P hδ hκ hA₀_ne hA₀_sub hfStar hLU hB_f
    hF_bdd hℓ_Icc hzHat_meas hfStar_meas hℓ_meas hW_meas hcond_ℓ hcond_W hOR hOL hp_supp
    ha_pess).trans (measureReal_mono fun ω ⟨hsafe, hreg_b, hreg_th⟩ ↦ ?_)
  have hsum_le : ∑ t ∈ Finset.range T, stepTradeoff ℓ κ_bar (pTilde t ω) (p t ω)
      (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t) (x t ω) ≤ 0 :=
    Finset.sum_nonpos fun t ht ↦ hstep_nonpos t (Finset.mem_range.mp ht) ω
  exact ⟨hsafe, by linarith, fun hth ↦ by linarith [hreg_th hth]⟩

/-- **Theorem 4.3 (`thm:main:maintheorem`, full randomized `p_t` with simultaneous `κ`-infimum and
pathwise `optimalKappa` at confidence `1 - 3 * δ`)**: for `[0, 1]`-valued losses on `A_set` and
`B_f`-bounded constraints, splitting the Azuma confidence budget equally (`δ / 2` on realized
losses and `δ / 2` on conditional widths) yields simultaneous safety, the `κ`-infimum bound, and
the pathwise `optimalKappa` bound (both unconditionally via `eluderComplexityBoundBounded` and in
the `B_f ^ 2 / 2 ≤ regOR` regime via `eluderComplexityBound`) with probability `≥ 1 - 3 * δ`. -/
theorem main_constrained_regret_bound_randomized {Ω A X Y : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace A] (P : Measure Ω) [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {A_set A₀ : Set A} {F : Set (A × X → ℝ)} {ℓ : A → X → Y → ℝ} {fStar : A × X → ℝ}
    {T : ℕ} {δ B_f regOR regOL : ℝ} {a : ℕ → Ω → A} {x : ℕ → Ω → X} {y : ℕ → Ω → Y}
    {zHat : ℕ → Ω → ℝ} {pTilde : ℕ → Ω → Measure A}
    {M_map : ℕ → Measure A → Set A → Set (A × X → ℝ) → X → Measure A}
    (hδ : δ ∈ Set.Ioo 0 1)
    (hA₀_ne : A₀.Nonempty) (hA₀_sub : A₀ ⊆ A_set) (hfStar : fStar ∈ initialSafeClass F A₀)
    (hB_f : 0 < B_f) (hF_bdd : ∀ f ∈ initialSafeClass F A₀, ∀ u : A × X, |f u| ≤ B_f)
    (hℓ_Icc : ∀ a' ∈ A_set, ∀ x' : X, ∀ y' : Y, ℓ a' x' y' ∈ Set.Icc (0 : ℝ) 1)
    (hzHat_meas : ∀ t < T, Measurable (zHat t))
    (hfStar_meas : ∀ t < T, Measurable fun ω ↦ fStar (a t ω, x t ω))
    (hℓ_meas : ∀ t < T, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ ℓ (a t ω) (x t ω) (y t ω)))
    (hW_meas : ∀ t < T, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦
      ProbabilityTheory.classWidth
        (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t) (a t ω, x t ω)))
    (hcond_ℓ : ∀ t < T, P[fun ω ↦ ℓ (a t ω) (x t ω) (y t ω) | ℱ t] =ᵐ[P]
      fun ω ↦ ∫ a', ℓ a' (x t ω) (y t ω) ∂(M_map t (pTilde t ω)
        (pessimisticSet A_set
          (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t) (x t ω))
        (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t) (x t ω)))
    (hcond_W : ∀ t < T, P[fun ω ↦
      ProbabilityTheory.classWidth
        (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t)
        (a t ω, x t ω) | ℱ t] =ᵐ[P] fun ω ↦
      ∫ a', ProbabilityTheory.classWidth
        (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t)
        (a', x t ω) ∂(M_map t (pTilde t ω)
          (pessimisticSet A_set
            (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t) (x t ω))
          (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t) (x t ω)))
    (hOR : SatisfiesOnlineRegressionOracle P fStar T δ a x zHat regOR)
    (hOL : SatisfiesOnlineLearningOracle P ℓ T δ
      (fun t ω ↦ optimisticSet A_set
        (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t) (x t ω))
      x y pTilde regOL)
    (hp_supp : ∀ t < T, ∀ ω, IsSupportedProbMeasure
      (M_map t (pTilde t ω)
        (pessimisticSet A_set
          (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t) (x t ω))
        (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t) (x t ω))
      (pessimisticSet A_set
        (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t) (x t ω)))
    (ha_pess : ∀ t < T, ∀ ω, a t ω ∈ pessimisticSet A_set
      (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t) (x t ω)) :
    1 - 3 * δ ≤ P.real {ω |
      let F_seq := fun t ↦ versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t
      let p_seq := fun t ↦ M_map t (pTilde t ω) (pessimisticSet A_set (F_seq t) (x t ω))
        (F_seq t) (x t ω)
      let W_az := 2 * B_f * Real.sqrt (2 * (T : ℝ) * Real.log (2 / δ))
      let L_az := Real.sqrt (2 * (T : ℝ) * Real.log (2 / δ))
      (∀ t < T, IsSafeAction fStar (a t ω) (x t ω)) ∧
      constrainedRegret A_set ℓ fStar T (a · ω) (x · ω) (y · ω) ≤
        sInf {v : ℝ | ∃ κ > 0,
          v = (∑ t ∈ Finset.range T, stepTradeoff ℓ κ (pTilde t ω) (p_seq t) (F_seq t) (x t ω)) +
            κ * (eluderComplexityBoundBounded (initialSafeClass F A₀) B_f regOR T + W_az)} +
        regOL + L_az ∧
      (B_f ^ 2 / 2 ≤ regOR →
        constrainedRegret A_set ℓ fStar T (a · ω) (x · ω) (y · ω) ≤
          sInf {v : ℝ | ∃ κ > 0,
            v = (∑ t ∈ Finset.range T, stepTradeoff ℓ κ (pTilde t ω) (p_seq t) (F_seq t) (x t ω)) +
              κ * (eluderComplexityBound (initialSafeClass F A₀) regOR T + W_az)} +
          regOL + L_az) ∧
      ((∃ K : ℝ, ∀ s < T, ∀ (x' : X) (q : Measure A),
          IsSupportedProbMeasure q (optimisticSet A_set (F_seq s) x') → ∀ y' : Y,
            ((∫ a', ℓ a' x' y' ∂(M_map s q (pessimisticSet A_set (F_seq s) x') (F_seq s) x')) -
              (∫ a', ℓ a' x' y' ∂q)) /
            (∫ a', ProbabilityTheory.classWidth (F_seq s) (a', x')
              ∂(M_map s q (pessimisticSet A_set (F_seq s) x') (F_seq s) x')) ≤ K) →
        (∀ t < T, ∫ a', ProbabilityTheory.classWidth (F_seq t) (a', x t ω) ∂(p_seq t) = 0 →
          ∀ y' : Y, (∫ a', ℓ a' (x t ω) y' ∂(p_seq t)) -
            (∫ a', ℓ a' (x t ω) y' ∂(pTilde t ω)) ≤ 0) →
        constrainedRegret A_set ℓ fStar T (a · ω) (x · ω) (y · ω) ≤
          optimalKappa A_set ℓ T F_seq M_map *
            (eluderComplexityBoundBounded (initialSafeClass F A₀) B_f regOR T + W_az) +
          regOL + L_az ∧
        (B_f ^ 2 / 2 ≤ regOR →
          constrainedRegret A_set ℓ fStar T (a · ω) (x · ω) (y · ω) ≤
            optimalKappa A_set ℓ T F_seq M_map *
              (eluderComplexityBound (initialSafeClass F A₀) regOR T + W_az) +
            regOL + L_az))} := by
  have hδ2 : δ / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  have hdiv2 : 1 / (δ / 2) = 2 / δ := by field_simp [hδ.1.ne']
  obtain ⟨E_ℓ, hmeas_ℓ, hprob_ℓ, hle_ℓ⟩ :=
    azuma_sum_sub_condExp_le_of_mem_Icc zero_le_one hδ2 hℓ_meas
      (fun t ht ↦ Filter.Eventually.of_forall fun ω ↦
        hℓ_Icc (a t ω) (pessimisticSet_subset _ _ _ (ha_pess t ht ω)) (x t ω) (y t ω)) hcond_ℓ
  obtain ⟨E_W, hmeas_W, hprob_W, hle_W⟩ :=
    exists_azuma_condExp_width_event hB_f.le hδ2 hF_bdd
      (fun t _ ω ↦ versionSpace_subset _ _ _ _ _ _) hW_meas hcond_W
  rw [satisfiesOnlineRegressionOracle_def] at hOR; rw [satisfiesOnlineLearningOracle_def] at hOL
  have hinter := measureReal_inter₄_ge
    (measurableSet_regressionEvent regOR hzHat_meas hfStar_meas)
    hmeas_ℓ hmeas_W hOR hOL.2 hprob_ℓ hprob_W
  refine (by linarith : 1 - 3 * δ ≤ 1 - δ - δ - δ / 2 - δ / 2).trans
    (hinter.trans (measureReal_mono ?_))
  rintro ω ⟨⟨⟨hω_OR, hω_OL⟩, hω_ℓ⟩, hω_W⟩; dsimp only [Set.mem_ofPred_eq]
  set F_seq := fun t ↦ versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t
  set p_seq := fun t ↦ M_map t (pTilde t ω) (pessimisticSet A_set (F_seq t) (x t ω))
    (F_seq t) (x t ω)
  set W_az := 2 * B_f * Real.sqrt (2 * (T : ℝ) * Real.log (2 / δ))
  set L_az := Real.sqrt (2 * (T : ℝ) * Real.log (2 / δ))
  have hreg_nn : 0 ≤ regOR := (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans hω_OR
  have hf_mem := fStar_mem_versionSpace_of_sq_error_le hfStar hω_OR
  have hloss_conc : ∑ t ∈ Finset.range T,
      (ℓ (a t ω) (x t ω) (y t ω) - ∫ a', ℓ a' (x t ω) (y t ω) ∂(p_seq t)) ≤ L_az := by
    have h1 := hle_ℓ ω hω_ℓ; rw [hdiv2, sub_zero, one_mul] at h1; exact h1
  have hwidth_conc : ∑ t ∈ Finset.range T,
      ((∫ a', ProbabilityTheory.classWidth (F_seq t) (a', x t ω) ∂(p_seq t)) -
        ProbabilityTheory.classWidth (F_seq t) (a t ω, x t ω)) ≤ W_az := by
    have h1 := hle_W ω hω_W; rwa [hdiv2] at h1
  have hfor_κ : ∀ {C : ℝ},
      (∑ t ∈ Finset.range T, ProbabilityTheory.classWidth (F_seq t) (a t ω, x t ω) ≤ C) →
      ∀ κ ≥ 0, constrainedRegret A_set ℓ fStar T (a · ω) (x · ω) (y · ω) ≤
        (∑ t ∈ Finset.range T, stepTradeoff ℓ κ (pTilde t ω) (p_seq t) (F_seq t) (x t ω)) +
          κ * (C + W_az) + regOL + L_az := fun {C} hC κ hκ ↦ by
    have hpath := constrainedRegret_le_stepTradeoff_sum_pathwise κ hA₀_ne hA₀_sub hfStar hF_bdd
      (fun a' ha' t _ y' ↦ hℓ_Icc a' ha' (x t ω) y') hω_OR
      (fun t ht ↦ hOL.1 t ht ω) (fun t ht ↦ hp_supp t ht ω) hω_OL
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hpath
    linarith [mul_le_mul_of_nonneg_left hC hκ, mul_le_mul_of_nonneg_left hwidth_conc hκ]
  have hinf_of : ∀ {C : ℝ},
      (∑ t ∈ Finset.range T, ProbabilityTheory.classWidth (F_seq t) (a t ω, x t ω) ≤ C) →
      constrainedRegret A_set ℓ fStar T (a · ω) (x · ω) (y · ω) ≤
        sInf {v : ℝ | ∃ κ > 0,
          v = (∑ t ∈ Finset.range T, stepTradeoff ℓ κ (pTilde t ω) (p_seq t) (F_seq t) (x t ω)) +
            κ * (C + W_az)} + regOL + L_az := fun {C} hC ↦ by
    have hinf : constrainedRegret A_set ℓ fStar T (a · ω) (x · ω) (y · ω) - regOL - L_az ≤
        sInf {v : ℝ | ∃ κ > 0,
          v = (∑ t ∈ Finset.range T, stepTradeoff ℓ κ (pTilde t ω) (p_seq t) (F_seq t) (x t ω)) +
            κ * (C + W_az)} := by
      refine le_csInf ⟨_, 1, zero_lt_one, rfl⟩ ?_
      rintro _ ⟨κ, hκ, rfl⟩; linarith [hfor_κ hC κ hκ.le]
    linarith
  have hw_b := sum_versionSpace_width_le_bounded (a := (a · ω)) (x := (x · ω))
    (zHat := (zHat · ω)) hB_f hF_bdd hreg_nn T
  refine ⟨fun t ht ↦ safe_of_mem_pessimistic (hf_mem t ht.le) (ha_pess t ht ω),
    hinf_of hw_b, fun hth ↦ hinf_of (sum_versionSpace_width_le (a := (a · ω)) (x := (x · ω))
      (zHat := (zHat · ω)) hB_f hF_bdd hth T), ?_⟩
  rintro ⟨K, hK⟩ hzero
  have hstep0 : ∑ t ∈ Finset.range T,
      stepTradeoff ℓ (optimalKappa A_set ℓ T F_seq M_map)
        (pTilde t ω) (p_seq t) (F_seq t) (x t ω) ≤ 0 :=
    Finset.sum_nonpos fun t ht ↦ by
      have ht' := Finset.mem_range.mp ht; rw [optimalKappa_def]
      exact stepTradeoff_optimalKappaOn_le_zero hK ht' (hOL.1 t ht' ω) (hzero t ht')
  have hκ0 := optimalKappa_nonneg A_set ℓ T F_seq M_map
  exact ⟨by linarith [hfor_κ hw_b _ hκ0], fun hth ↦ by
    linarith [hfor_κ (sum_versionSpace_width_le (a := (a · ω)) (x := (x · ω))
      (zHat := (zHat · ω)) hB_f hF_bdd hth T) _ hκ0]⟩

/-! ### Saddle-Point Optimal Mapping (`Map^κ`, Section 4.1) -/

/-- The pairwise saddle-point objective of `sec_main_results.tex:68`:
`inf_{g, g' ∈ G} (sup_{y ∈ Y} (E_p[ℓ] - E_{p̃}[ℓ]) - κ * E_p[|g - g'|])`. -/
noncomputable def saddleObjective {A X Y : Type*} [MeasurableSpace A] (ℓ : A → X → Y → ℝ)
    (κ : ℝ) (pTilde : Measure A) (G : Set (A × X → ℝ)) (x : X) (p : Measure A) : ℝ :=
  sInf {v : ℝ | ∃ g ∈ G, ∃ g' ∈ G,
    v = sSup (Set.range fun y : Y ↦ (∫ a, ℓ a x y ∂p) - (∫ a, ℓ a x y ∂pTilde)) -
      κ * (∫ a, |g (a, x) - g' (a, x)| ∂p)}

/-- Definitional expansion of `saddleObjective`. -/
theorem saddleObjective_def {A X Y : Type*} [MeasurableSpace A] (ℓ : A → X → Y → ℝ)
    (κ : ℝ) (pTilde : Measure A) (G : Set (A × X → ℝ)) (x : X) (p : Measure A) :
    saddleObjective ℓ κ pTilde G x p =
      sInf {v : ℝ | ∃ g ∈ G, ∃ g' ∈ G,
        v = sSup (Set.range fun y : Y ↦ (∫ a, ℓ a x y ∂p) - (∫ a, ℓ a x y ∂pTilde)) -
          κ * (∫ a, |g (a, x) - g' (a, x)| ∂p)} := by rfl

/-- For `κ ≥ 0` and nonempty `B`-bounded `G`, `stepTradeoff` is bounded above by `saddleObjective`
because `|g(a, x) - g'(a, x)| ≤ classWidth G (a, x)` pointwise. -/
theorem stepTradeoff_le_saddleObjective {A X Y : Type*} [MeasurableSpace A]
    {ℓ : A → X → Y → ℝ} {κ B : ℝ} {pTilde p : Measure A} {G : Set (A × X → ℝ)} {x : X}
    (hκ : 0 ≤ κ) (hne : G.Nonempty) (hB : ∀ g ∈ G, ∀ a : A, |g (a, x)| ≤ B)
    (hint_W : Integrable (fun a ↦ ProbabilityTheory.classWidth G (a, x)) p)
    (hint_pair : ∀ g ∈ G, ∀ g' ∈ G, Integrable (fun a ↦ |g (a, x) - g' (a, x)|) p) :
    stepTradeoff ℓ κ pTilde p G x ≤ saddleObjective ℓ κ pTilde G x p := by
  obtain ⟨g₀, hg₀⟩ := hne
  rw [stepTradeoff_def, saddleObjective_def]
  refine le_csInf ⟨_, g₀, hg₀, g₀, hg₀, rfl⟩ ?_
  rintro _ ⟨g, hg, g', hg', rfl⟩
  have hle_int : ∫ a, |g (a, x) - g' (a, x)| ∂p ≤
      ∫ a, ProbabilityTheory.classWidth G (a, x) ∂p :=
    integral_mono (hint_pair g hg g' hg') hint_W fun a ↦
      ProbabilityTheory.abs_sub_le_classWidth
        (ProbabilityTheory.bddAbove_diff_of_abs_le fun f hf ↦ hB f hf a) hg hg'
  linarith [mul_le_mul_of_nonneg_left hle_int hκ]

/-- On any Dirac point mass `p = Measure.dirac a` with `κ ≥ 0` and nonempty bounded `G`,
`saddleObjective` agrees with `stepTradeoff`. -/
theorem saddleObjective_dirac_eq_stepTradeoff {A X Y : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] {ℓ : A → X → Y → ℝ} {κ B : ℝ} {pTilde : Measure A}
    {G : Set (A × X → ℝ)} {x : X} {a : A}
    (hκ : 0 ≤ κ) (hne : G.Nonempty) (hB : ∀ g ∈ G, |g (a, x)| ≤ B) :
    saddleObjective ℓ κ pTilde G x (Measure.dirac a) =
      stepTradeoff ℓ κ pTilde (Measure.dirac a) G x := by
  obtain ⟨g₀, hg₀⟩ := hne
  rw [saddleObjective_def, stepTradeoff_def, integral_dirac]
  set C : ℝ := sSup (Set.range fun y : Y ↦
    (∫ a', ℓ a' x y ∂(Measure.dirac a)) - (∫ a', ℓ a' x y ∂pTilde))
  set S : Set ℝ := {v : ℝ | ∃ g ∈ G, ∃ g' ∈ G,
    v = C - κ * (∫ a', |g (a', x) - g' (a', x)| ∂(Measure.dirac a))}
  have hbdd_G := ProbabilityTheory.bddAbove_diff_of_abs_le hB
  have hge : C - κ * ProbabilityTheory.classWidth G (a, x) ≤ sInf S := by
    refine le_csInf ⟨_, g₀, hg₀, g₀, hg₀, rfl⟩ ?_
    rintro _ ⟨g, hg, g', hg', rfl⟩; rw [integral_dirac]
    linarith [mul_le_mul_of_nonneg_left (ProbabilityTheory.abs_sub_le_classWidth hbdd_G hg hg') hκ]
  refine le_antisymm ?_ hge
  have hbdd_S : BddBelow S := by
    refine ⟨C - κ * ProbabilityTheory.classWidth G (a, x), ?_⟩
    rintro _ ⟨g, hg, g', hg', rfl⟩; rw [integral_dirac]
    linarith [mul_le_mul_of_nonneg_left (ProbabilityTheory.abs_sub_le_classWidth hbdd_G hg hg') hκ]
  have hC_mem : C ∈ S := ⟨g₀, hg₀, g₀, hg₀, by rw [integral_dirac, sub_self, abs_zero, mul_zero,
    sub_zero]⟩
  by_contra hlt; rw [not_le] at hlt
  rcases eq_or_lt_of_le hκ with rfl | hκ_pos
  · linarith [csInf_le hbdd_S hC_mem]
  · set c : ℝ := (C - sInf S) / κ
    have hc_nn : 0 ≤ c := div_nonneg (sub_nonneg.mpr (csInf_le hbdd_S hC_mem)) hκ_pos.le
    obtain ⟨g, hg, g', hg', hgt⟩ := ProbabilityTheory.exists_gt_of_lt_classWidth hc_nn
      (by rw [div_lt_iff₀ hκ_pos]; linarith)
    have hle_inf := csInf_le hbdd_S ⟨g, hg, g', hg', rfl⟩
    rw [integral_dirac] at hle_inf
    linarith [(div_lt_iff₀ hκ_pos).mp (hgt.trans_le (le_abs_self _))]

/-- Any minimizer `pStar` of `saddleObjective` over `Δ(P_set)` achieves `stepTradeoff` at most
`saddleObjective ... q` for every `q ∈ Δ(P_set)`, and at most the `stepTradeoff` of every
deterministic action in `P_set`. -/
theorem stepTradeoff_le_of_isMinOn_saddleObjective {A X Y : Type*} [MeasurableSpace A]
    {ℓ : A → X → Y → ℝ} {κ B : ℝ} {pTilde pStar : Measure A} {P_set : Set A}
    {G : Set (A × X → ℝ)} {x : X}
    (hκ : 0 ≤ κ) (hne : G.Nonempty) (hB : ∀ g ∈ G, ∀ a : A, |g (a, x)| ≤ B)
    (hint_W : Integrable (fun a ↦ ProbabilityTheory.classWidth G (a, x)) pStar)
    (hint_pair : ∀ g ∈ G, ∀ g' ∈ G, Integrable (fun a ↦ |g (a, x) - g' (a, x)|) pStar)
    (hmin : IsMinOn (saddleObjective ℓ κ pTilde G x)
      {q : Measure A | IsSupportedProbMeasure q P_set} pStar) :
    (∀ q : Measure A, IsSupportedProbMeasure q P_set →
      stepTradeoff ℓ κ pTilde pStar G x ≤ saddleObjective ℓ κ pTilde G x q) ∧
    (∀ [MeasurableSingletonClass A], ∀ a ∈ P_set,
      stepTradeoff ℓ κ pTilde pStar G x ≤ stepTradeoff ℓ κ pTilde (Measure.dirac a) G x) := by
  have hdom := stepTradeoff_le_saddleObjective (ℓ := ℓ) (pTilde := pTilde) hκ hne hB
    hint_W hint_pair
  refine ⟨fun q hq ↦ hdom.trans (hmin hq), ?_⟩
  intro _ a ha
  exact (hdom.trans (hmin (isSupportedProbMeasure_dirac ha))).trans_eq
    (saddleObjective_dirac_eq_stepTradeoff hκ hne fun g hg ↦ hB g hg a)

/-- Choosing round-wise minimizers of `p ↦ stepTradeoff ℓ κ (pTilde t) p (F_seq t) (x t)` over
`Δ(P_seq t)` minimizes the cumulative `stepTradeoff` sum over all supported distribution sequences.
-/
theorem stepTradeoff_mono_mapping {A X Y : Type*} [MeasurableSpace A] (ℓ : A → X → Y → ℝ)
    (κ : ℝ) {T : ℕ} {pTilde pStar p : ℕ → Measure A} {P_seq : ℕ → Set A}
    {F_seq : ℕ → Set (A × X → ℝ)} {x : ℕ → X}
    (hmin : ∀ t < T, IsMinOn (fun q ↦ stepTradeoff ℓ κ (pTilde t) q (F_seq t) (x t))
      {q : Measure A | IsSupportedProbMeasure q (P_seq t)} (pStar t))
    (hp : ∀ t < T, IsSupportedProbMeasure (p t) (P_seq t)) :
    ∑ t ∈ Finset.range T, stepTradeoff ℓ κ (pTilde t) (pStar t) (F_seq t) (x t) ≤
      ∑ t ∈ Finset.range T, stepTradeoff ℓ κ (pTilde t) (p t) (F_seq t) (x t) :=
  Finset.sum_le_sum fun t ht ↦ hmin t (Finset.mem_range.mp ht) (hp t (Finset.mem_range.mp ht))

/-! ### Lemma 4.4 and `A₀ = {0}` Obstruction: Long-Term Constraints vs. Zero Violations -/

private lemma longTerm_regret_and_violation_pathwise {A X Y : Type*} [MeasurableSpace A]
    {A_set A₀ : Set A} {F : Set (A × X → ℝ)} {ℓ : A → X → Y → ℝ} {fStar : A × X → ℝ}
    {T : ℕ} {a : ℕ → A} {x : ℕ → X} {y : ℕ → Y} {zHat : ℕ → ℝ} {p : ℕ → Measure A}
    {L_min B_f regOR regOL : ℝ}
    (hA₀_ne : A₀.Nonempty) (hA₀_sub : A₀ ⊆ A_set) (hfStar : fStar ∈ initialSafeClass F A₀)
    (hF_bdd : ∀ f ∈ initialSafeClass F A₀, ∀ u : A × X, |f u| ≤ B_f)
    (hℓ_lo : ∀ a' ∈ A_set, ∀ x' : X, ∀ y' : Y, L_min ≤ ℓ a' x' y')
    (hOR : ∑ t ∈ Finset.range T, (zHat t - fStar (a t, x t)) ^ 2 ≤ regOR)
    (hOL : (∑ t ∈ Finset.range T, ∫ a', ℓ a' (x t) (y t) ∂(p t)) -
      sInf ((fun a' ↦ ∑ t ∈ Finset.range T, ℓ a' (x t) (y t)) ''
        (⋂ t ∈ Finset.range T,
          optimisticSet A_set (versionSpace (initialSafeClass F A₀) a x zHat regOR t) (x t))) ≤
      regOL)
    (ha_opt : ∀ t < T, a t ∈ optimisticSet A_set
      (versionSpace (initialSafeClass F A₀) a x zHat regOR t) (x t)) :
    ((∑ t ∈ Finset.range T, ∫ a', ℓ a' (x t) (y t) ∂(p t)) -
      bestSafeLoss A_set ℓ fStar T x y ≤ regOL) ∧
    (∑ t ∈ Finset.range T, fStar (a t, x t) ≤
      ∑ t ∈ Finset.range T, ProbabilityTheory.classWidth
        (versionSpace (initialSafeClass F A₀) a x zHat regOR t) (a t, x t)) := by
  let F₀ := initialSafeClass F A₀
  let F_seq := fun t ↦ versionSpace F₀ a x zHat regOR t
  let O_seq := fun t ↦ optimisticSet A_set (F_seq t) (x t)
  have hf_mem := fStar_mem_versionSpace_of_sq_error_le hfStar hOR
  have hsafe_sub : ∀ t < T, safeSet A_set fStar (x t) ⊆ O_seq t := fun t ht ↦ by
    have hsub_vs := versionSpace_subset F₀ a x zHat regOR t
    exact safeSet_subset_optimisticSet (L := -B_f) (hf_mem t ht.le) fun a' _ g hg ↦
      (abs_le.mp (hF_bdd g (hsub_vs hg) (a', x t))).1
  have hA₀_hind :=
    initialSafe_subset_hindsightSafeSet hA₀_sub (mem_initialSafeClass_iff.mp hfStar).2 T x
  have hcomp := constrainedRegret_le_of_inter_subset (L := L_min) (a := a) (y := y)
    (hA₀_ne.mono hA₀_hind) (hindsightSafeSet_subset_biInter hsafe_sub)
    (fun t _ ↦ optimisticSet_subset A_set (F_seq t) (x t))
    (fun a' ha' t _ ↦ hℓ_lo a' ha' (x t) (y t))
  rw [constrainedRegret_def] at hcomp
  have hOL' : (∑ t ∈ Finset.range T, ∫ a', ℓ a' (x t) (y t) ∂(p t)) -
      sInf ((fun a' ↦ ∑ t ∈ Finset.range T, ℓ a' (x t) (y t)) ''
        (⋂ t ∈ Finset.range T, O_seq t)) ≤ regOL := hOL
  refine ⟨by linarith, Finset.sum_le_sum fun t ht ↦ ?_⟩
  have ht' := Finset.mem_range.mp ht
  have hsub_vs := versionSpace_subset F₀ a x zHat regOR t
  exact eval_le_classWidth_of_mem_optimisticSet (ha_opt t ht') (hf_mem t ht'.le)
    fun g hg ↦ hF_bdd g (hsub_vs hg) (a t, x t)

/-- **Lemma 4.4 (`lem:mr:longterm`, Algorithm 2 expected regret and cumulative violation)**:
playing directly from `optimisticSet` via the online learning oracle achieves expected regret at
most `regOL` against `bestSafeLoss` and cumulative constraint violation at most
`eluderComplexityBoundBounded` (and `eluderComplexityBound` when `B_f ^ 2 / 2 ≤ regOR`) with
probability at least `1 - 2 * δ`. -/
theorem longTerm_expected_regret_and_violation_bound {Ω A X Y : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace A] (P : Measure Ω) [IsProbabilityMeasure P]
    {A_set A₀ : Set A} {F : Set (A × X → ℝ)} {ℓ : A → X → Y → ℝ} {fStar : A × X → ℝ}
    {T : ℕ} {δ L_min B_f regOR regOL : ℝ} {a : ℕ → Ω → A} {x : ℕ → Ω → X} {y : ℕ → Ω → Y}
    {zHat : ℕ → Ω → ℝ} {p : ℕ → Ω → Measure A}
    (hA₀_ne : A₀.Nonempty) (hA₀_sub : A₀ ⊆ A_set) (hfStar : fStar ∈ initialSafeClass F A₀)
    (hB_f : 0 < B_f) (hF_bdd : ∀ f ∈ initialSafeClass F A₀, ∀ u : A × X, |f u| ≤ B_f)
    (hℓ_lo : ∀ a' ∈ A_set, ∀ x' : X, ∀ y' : Y, L_min ≤ ℓ a' x' y')
    (hzHat_meas : ∀ t < T, Measurable (zHat t))
    (hfStar_meas : ∀ t < T, Measurable fun ω ↦ fStar (a t ω, x t ω))
    (hOR : SatisfiesOnlineRegressionOracle P fStar T δ a x zHat regOR)
    (hOL : SatisfiesOnlineLearningOracle P ℓ T δ
      (fun t ω ↦ optimisticSet A_set
        (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t) (x t ω))
      x y p regOL)
    (ha_opt : ∀ t < T, ∀ ω, a t ω ∈ optimisticSet A_set
      (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t) (x t ω)) :
    1 - 2 * δ ≤ P.real {ω |
      (∑ t ∈ Finset.range T, ∫ a', ℓ a' (x t ω) (y t ω) ∂(p t ω)) -
        bestSafeLoss A_set ℓ fStar T (x · ω) (y · ω) ≤ regOL ∧
      ∑ t ∈ Finset.range T, fStar (a t ω, x t ω) ≤
        eluderComplexityBoundBounded (initialSafeClass F A₀) B_f regOR T ∧
      (B_f ^ 2 / 2 ≤ regOR →
        ∑ t ∈ Finset.range T, fStar (a t ω, x t ω) ≤
          eluderComplexityBound (initialSafeClass F A₀) regOR T)} := by
  rw [satisfiesOnlineRegressionOracle_def] at hOR; rw [satisfiesOnlineLearningOracle_def] at hOL
  have hinter := measureReal_inter_ge_of_measurableSet_left
    (measurableSet_regressionEvent regOR hzHat_meas hfStar_meas) hOR hOL.2
  refine (by linarith : 1 - 2 * δ ≤ 1 - δ - δ).trans (hinter.trans (measureReal_mono ?_))
  rintro ω ⟨hω_OR, hω_OL⟩
  have hreg_nn : 0 ≤ regOR := (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans hω_OR
  obtain ⟨hreg, hviol⟩ := longTerm_regret_and_violation_pathwise hA₀_ne hA₀_sub hfStar hF_bdd
    hℓ_lo hω_OR hω_OL fun t ht ↦ ha_opt t ht ω
  exact ⟨hreg, hviol.trans (sum_versionSpace_width_le_bounded hB_f hF_bdd hreg_nn T),
    fun hth ↦ hviol.trans (sum_versionSpace_width_le hB_f hF_bdd hth T)⟩

/-- **Lemma 4.4 (`lem:mr:longterm`, deterministic `p_t = dirac a_t` realized regret)**: when the
online learning oracle outputs point-mass distributions `Measure.dirac (a t ω)`, realized
`constrainedRegret ≤ regOL` and cumulative violation hold with probability at least `1 - 2 * δ`. -/
theorem longTerm_deterministic_regret_and_violation_bound {Ω A X Y : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {A_set A₀ : Set A} {F : Set (A × X → ℝ)} {ℓ : A → X → Y → ℝ} {fStar : A × X → ℝ}
    {T : ℕ} {δ L_min B_f regOR regOL : ℝ} {a : ℕ → Ω → A} {x : ℕ → Ω → X} {y : ℕ → Ω → Y}
    {zHat : ℕ → Ω → ℝ} {p : ℕ → Ω → Measure A}
    (hA₀_ne : A₀.Nonempty) (hA₀_sub : A₀ ⊆ A_set) (hfStar : fStar ∈ initialSafeClass F A₀)
    (hB_f : 0 < B_f) (hF_bdd : ∀ f ∈ initialSafeClass F A₀, ∀ u : A × X, |f u| ≤ B_f)
    (hℓ_lo : ∀ a' ∈ A_set, ∀ x' : X, ∀ y' : Y, L_min ≤ ℓ a' x' y')
    (hzHat_meas : ∀ t < T, Measurable (zHat t))
    (hfStar_meas : ∀ t < T, Measurable fun ω ↦ fStar (a t ω, x t ω))
    (hOR : SatisfiesOnlineRegressionOracle P fStar T δ a x zHat regOR)
    (hOL : SatisfiesOnlineLearningOracle P ℓ T δ
      (fun t ω ↦ optimisticSet A_set
        (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t) (x t ω))
      x y p regOL)
    (ha_opt : ∀ t < T, ∀ ω, a t ω ∈ optimisticSet A_set
      (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t) (x t ω))
    (hp_dirac : ∀ t < T, ∀ ω, p t ω = Measure.dirac (a t ω)) :
    1 - 2 * δ ≤ P.real {ω |
      constrainedRegret A_set ℓ fStar T (a · ω) (x · ω) (y · ω) ≤ regOL ∧
      ∑ t ∈ Finset.range T, fStar (a t ω, x t ω) ≤
        eluderComplexityBoundBounded (initialSafeClass F A₀) B_f regOR T ∧
      (B_f ^ 2 / 2 ≤ regOR →
        ∑ t ∈ Finset.range T, fStar (a t ω, x t ω) ≤
          eluderComplexityBound (initialSafeClass F A₀) regOR T)} := by
  refine (longTerm_expected_regret_and_violation_bound P hA₀_ne hA₀_sub hfStar hB_f hF_bdd
    hℓ_lo hzHat_meas hfStar_meas hOR hOL ha_opt).trans
    (measureReal_mono fun ω ⟨hreg, hviol, hviol_th⟩ ↦ ⟨?_, hviol, hviol_th⟩)
  rw [constrainedRegret_def, cumLoss_def]
  have heq : ∑ t ∈ Finset.range T, ℓ (a t ω) (x t ω) (y t ω) =
      ∑ t ∈ Finset.range T, ∫ a', ℓ a' (x t ω) (y t ω) ∂(p t ω) :=
    Finset.sum_congr rfl fun t ht ↦ by rw [hp_dirac t (Finset.mem_range.mp ht) ω, integral_dirac]
  linarith

/-- **Lemma 4.4 (`lem:mr:longterm`, randomized `p_t` high-probability realized regret and
cumulative violation)**: for `[0, 1]`-valued losses on `A_set` and adapted samples `a_t ~ p_t`,
with probability at least `1 - 3 * δ`, realized `constrainedRegret` is at most
`regOL + √(2 T log(1/δ))` and cumulative constraint violation is at most
`eluderComplexityBoundBounded` (and `eluderComplexityBound` when `B_f ^ 2 / 2 ≤ regOR`). -/
theorem longTerm_realized_regret_and_violation_bound {Ω A X Y : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace A] (P : Measure Ω) [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {A_set A₀ : Set A} {F : Set (A × X → ℝ)} {ℓ : A → X → Y → ℝ} {fStar : A × X → ℝ}
    {T : ℕ} {δ B_f regOR regOL : ℝ} {a : ℕ → Ω → A} {x : ℕ → Ω → X} {y : ℕ → Ω → Y}
    {zHat : ℕ → Ω → ℝ} {p : ℕ → Ω → Measure A} (hδ : δ ∈ Set.Ioo 0 1)
    (hA₀_ne : A₀.Nonempty) (hA₀_sub : A₀ ⊆ A_set) (hfStar : fStar ∈ initialSafeClass F A₀)
    (hB_f : 0 < B_f) (hF_bdd : ∀ f ∈ initialSafeClass F A₀, ∀ u : A × X, |f u| ≤ B_f)
    (hℓ_Icc : ∀ a' ∈ A_set, ∀ x' : X, ∀ y' : Y, ℓ a' x' y' ∈ Set.Icc (0 : ℝ) 1)
    (hzHat_meas : ∀ t < T, Measurable (zHat t))
    (hfStar_meas : ∀ t < T, Measurable fun ω ↦ fStar (a t ω, x t ω))
    (hℓ_meas : ∀ t < T, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ ℓ (a t ω) (x t ω) (y t ω)))
    (hcond_ℓ : ∀ t < T, P[fun ω ↦ ℓ (a t ω) (x t ω) (y t ω) | ℱ t] =ᵐ[P]
      fun ω ↦ ∫ a', ℓ a' (x t ω) (y t ω) ∂(p t ω))
    (hOR : SatisfiesOnlineRegressionOracle P fStar T δ a x zHat regOR)
    (hOL : SatisfiesOnlineLearningOracle P ℓ T δ
      (fun t ω ↦ optimisticSet A_set
        (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t) (x t ω))
      x y p regOL)
    (ha_opt : ∀ t < T, ∀ ω, a t ω ∈ optimisticSet A_set
      (versionSpace (initialSafeClass F A₀) (a · ω) (x · ω) (zHat · ω) regOR t) (x t ω)) :
    1 - 3 * δ ≤ P.real {ω |
      constrainedRegret A_set ℓ fStar T (a · ω) (x · ω) (y · ω) ≤
        regOL + Real.sqrt (2 * (T : ℝ) * Real.log (1 / δ)) ∧
      ∑ t ∈ Finset.range T, fStar (a t ω, x t ω) ≤
        eluderComplexityBoundBounded (initialSafeClass F A₀) B_f regOR T ∧
      (B_f ^ 2 / 2 ≤ regOR →
        ∑ t ∈ Finset.range T, fStar (a t ω, x t ω) ≤
          eluderComplexityBound (initialSafeClass F A₀) regOR T)} := by
  obtain ⟨E_az, hmeas_az, hprob_az, hle_az⟩ :=
    azuma_sum_sub_condExp_le_of_mem_Icc zero_le_one hδ hℓ_meas
      (fun t ht ↦ Filter.Eventually.of_forall fun ω ↦
        hℓ_Icc (a t ω) (optimisticSet_subset _ _ _ (ha_opt t ht ω)) (x t ω) (y t ω)) hcond_ℓ
  rw [satisfiesOnlineRegressionOracle_def] at hOR; rw [satisfiesOnlineLearningOracle_def] at hOL
  have hinter := measureReal_inter₃_ge
    (measurableSet_regressionEvent regOR hzHat_meas hfStar_meas) hmeas_az hOR hOL.2 hprob_az
  refine (by linarith : 1 - 3 * δ ≤ 1 - δ - δ - δ).trans (hinter.trans (measureReal_mono ?_))
  rintro ω ⟨⟨hω_OR, hω_OL⟩, hω_az⟩
  have hreg_nn : 0 ≤ regOR := (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans hω_OR
  obtain ⟨hexp_reg, hviol_sum⟩ := longTerm_regret_and_violation_pathwise (L_min := 0)
    hA₀_ne hA₀_sub hfStar hF_bdd (fun a' ha' x' y' ↦ (hℓ_Icc a' ha' x' y').1) hω_OR hω_OL
    fun t ht ↦ ha_opt t ht ω
  have haz := hle_az ω hω_az; rw [Finset.sum_sub_distrib, sub_zero, one_mul] at haz
  refine ⟨?_, hviol_sum.trans (sum_versionSpace_width_le_bounded hB_f hF_bdd hreg_nn T),
    fun hthresh ↦ hviol_sum.trans (sum_versionSpace_width_le hB_f hF_bdd hthresh T)⟩
  rw [constrainedRegret_def, cumLoss_def]; linarith

/-- Homogeneous unit-ball linear constraint class `{ (a, x) ↦ ⟪w, a⟫ | ‖w‖ ≤ 1 }` on
`EuclideanSpace ℝ (Fin d) × X` (`sec_main_results.tex:84`). -/
def homogeneousLinearClass (d : ℕ) (X : Type*) : Set (EuclideanSpace ℝ (Fin d) × X → ℝ) :=
  {f | ∃ w : EuclideanSpace ℝ (Fin d), ‖w‖ ≤ 1 ∧ ∀ u, f u = @inner ℝ _ _ w u.1}

/-- Definitional expansion of `homogeneousLinearClass`. -/
theorem homogeneousLinearClass_def (d : ℕ) (X : Type*) :
    homogeneousLinearClass d X =
      {f | ∃ w : EuclideanSpace ℝ (Fin d), ‖w‖ ≤ 1 ∧ ∀ u, f u = @inner ℝ _ _ w u.1} := by rfl

/-- Membership characterization for `homogeneousLinearClass`. -/
@[simp]
theorem mem_homogeneousLinearClass_iff {d : ℕ} {X : Type*}
    {f : EuclideanSpace ℝ (Fin d) × X → ℝ} :
    f ∈ homogeneousLinearClass d X ↔
      ∃ w : EuclideanSpace ℝ (Fin d), ‖w‖ ≤ 1 ∧ ∀ u, f u = @inner ℝ _ _ w u.1 := by rfl

/-- **`A₀ = {0}` Obstruction (`sec_main_results.tex:84`)**: when `F = homogeneousLinearClass d X`
(`1 ≤ d`) and `A₀ = {0}`, pruning by `A₀` leaves `F₀ = F`, every version space `F_t` along any
regression-consistent pessimistic trajectory remains equal to `F`, every `pessimisticSet` collapses
to `{0}` forcing `a t = 0`, and on `Metric.closedBall 0 1` under linear loss `ℓ(a, x, y) = ⟪y, a⟫`
there exists `fStar ∈ F` and constant outcome `y_t = c • e₀` (`0 ≤ c`) incurring linear regret
`constrainedRegret = T * c`. -/
theorem zero_initialSafeSet_forces_zero_action {d : ℕ} (hd : 1 ≤ d) (X : Type*) :
    initialSafeClass (homogeneousLinearClass d X) {(0 : EuclideanSpace ℝ (Fin d))} =
      homogeneousLinearClass d X ∧
    (∀ {A_set : Set (EuclideanSpace ℝ (Fin d))} (_ : (0 : EuclideanSpace ℝ (Fin d)) ∈ A_set)
        {fStar : EuclideanSpace ℝ (Fin d) × X → ℝ} (_ : fStar ∈ homogeneousLinearClass d X)
        {T : ℕ} {a : ℕ → EuclideanSpace ℝ (Fin d)} {x : ℕ → X} {zHat : ℕ → ℝ} {regOR : ℝ}
        (_ : ∑ s ∈ Finset.range T, (zHat s - fStar (a s, x s)) ^ 2 ≤ regOR)
        (_ : ∀ t < T, a t ∈ pessimisticSet A_set
          (versionSpace (initialSafeClass (homogeneousLinearClass d X) {0}) a x zHat regOR t)
          (x t)),
      ∀ t < T,
        versionSpace (initialSafeClass (homogeneousLinearClass d X) {0}) a x zHat regOR t =
          homogeneousLinearClass d X ∧
        pessimisticSet A_set
          (versionSpace (initialSafeClass (homogeneousLinearClass d X) {0}) a x zHat regOR t)
          (x t) = {0} ∧ a t = 0) ∧
    (∀ {c : ℝ} (_ : 0 ≤ c),
      ∃ (fStar : EuclideanSpace ℝ (Fin d) × X → ℝ) (y₀ : EuclideanSpace ℝ (Fin d)),
        fStar ∈ homogeneousLinearClass d X ∧
        ∀ {T : ℕ} {a : ℕ → EuclideanSpace ℝ (Fin d)} {x : ℕ → X} {zHat : ℕ → ℝ} {regOR : ℝ},
          ∑ s ∈ Finset.range T, (zHat s - fStar (a s, x s)) ^ 2 ≤ regOR →
          (∀ t < T, a t ∈ pessimisticSet (Metric.closedBall 0 1)
            (versionSpace (initialSafeClass (homogeneousLinearClass d X) {0}) a x zHat regOR t)
            (x t)) →
          constrainedRegret (Metric.closedBall 0 1) (fun a' _ y' ↦ @inner ℝ _ _ y' a')
            fStar T a x (fun _ ↦ y₀) = (T : ℝ) * c) := by
  have hF₀_eq : initialSafeClass (homogeneousLinearClass d X) {(0 : EuclideanSpace ℝ (Fin d))} =
      homogeneousLinearClass d X := by
    ext f; rw [mem_initialSafeClass_iff]
    refine ⟨fun h ↦ h.1, fun hf ↦ ⟨hf, ?_⟩⟩
    obtain ⟨w, _, hfw⟩ := mem_homogeneousLinearClass_iff.mp hf
    rintro a rfl _; rw [hfw, inner_zero_right]
  have hpess_eq : ∀ {A_set : Set (EuclideanSpace ℝ (Fin d))},
      (0 : EuclideanSpace ℝ (Fin d)) ∈ A_set → ∀ x' : X,
      pessimisticSet A_set (homogeneousLinearClass d X) x' = {0} := by
    intro A_set h0A x'; ext a'; rw [mem_pessimisticSet_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, hall⟩ ↦ ?_, fun ha0 ↦ ?_⟩
    · by_contra hne
      have hpos : 0 < ‖a'‖ := norm_pos_iff.mpr hne
      let w : EuclideanSpace ℝ (Fin d) := (‖a'‖⁻¹) • a'
      have hw_norm : ‖w‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
      have hle := hall (fun u ↦ @inner ℝ _ _ w u.1) ⟨w, hw_norm, fun _ ↦ rfl⟩
      dsimp only [w] at hle
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq] at hle
      have : ‖a'‖⁻¹ * ‖a'‖ ^ 2 = ‖a'‖ := by field_simp [hpos.ne']
      linarith
    · subst ha0; refine ⟨h0A, fun f hf ↦ ?_⟩
      obtain ⟨w, _, hfw⟩ := mem_homogeneousLinearClass_iff.mp hf; rw [hfw, inner_zero_right]
  have htraj : ∀ {A_set : Set (EuclideanSpace ℝ (Fin d))}
      (_ : (0 : EuclideanSpace ℝ (Fin d)) ∈ A_set)
      {fStar : EuclideanSpace ℝ (Fin d) × X → ℝ} (_ : fStar ∈ homogeneousLinearClass d X)
      {T : ℕ} {a : ℕ → EuclideanSpace ℝ (Fin d)} {x : ℕ → X} {zHat : ℕ → ℝ} {regOR : ℝ}
      (_ : ∑ s ∈ Finset.range T, (zHat s - fStar (a s, x s)) ^ 2 ≤ regOR)
      (_ : ∀ t < T, a t ∈ pessimisticSet A_set
        (versionSpace (initialSafeClass (homogeneousLinearClass d X) {0}) a x zHat regOR t) (x t)),
      ∀ t < T,
        versionSpace (initialSafeClass (homogeneousLinearClass d X) {0}) a x zHat regOR t =
          homogeneousLinearClass d X ∧
        pessimisticSet A_set
          (versionSpace (initialSafeClass (homogeneousLinearClass d X) {0}) a x zHat regOR t)
          (x t) = {0} ∧ a t = 0 := by
    intro A_set h0A fStar hfStar T a x zHat regOR herr ha_pess t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht
      obtain ⟨wStar, _, hfwStar⟩ := mem_homogeneousLinearClass_iff.mp hfStar
      have hvs_eq :
          versionSpace (initialSafeClass (homogeneousLinearClass d X) {0}) a x zHat regOR t =
            homogeneousLinearClass d X := by
        rw [hF₀_eq]
        refine Set.Subset.antisymm (versionSpace_subset _ _ _ _ _ _) fun f hf ↦ ?_
        obtain ⟨w, _, hfw⟩ := mem_homogeneousLinearClass_iff.mp hf
        rw [mem_versionSpace_iff]; refine ⟨hf, ?_⟩
        rw [show ∑ s ∈ Finset.range t, (f (a s, x s) - zHat s) ^ 2 =
            ∑ s ∈ Finset.range t, (zHat s - fStar (a s, x s)) ^ 2 from
          Finset.sum_congr rfl fun s hs ↦ by
            have hs_t := Finset.mem_range.mp hs
            rw [(ih s hs_t (lt_trans hs_t ht)).2.2, hfw, hfwStar, inner_zero_right,
              inner_zero_right]; ring]
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht.le)
          fun _ _ _ ↦ sq_nonneg _).trans herr
      have hp_t : pessimisticSet A_set
          (versionSpace (initialSafeClass (homogeneousLinearClass d X) {0}) a x zHat regOR t)
          (x t) = {0} := by rw [hvs_eq]; exact hpess_eq h0A (x t)
      have hm := ha_pess t ht; rw [hp_t, Set.mem_singleton_iff] at hm; exact ⟨hvs_eq, hp_t, hm⟩
  refine ⟨hF₀_eq, htraj, fun {c} hc ↦ ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let fStar : EuclideanSpace ℝ (Fin d) × X → ℝ := fun u ↦ @inner ℝ _ _ e₀ u.1
  have hfStar_mem : fStar ∈ homogeneousLinearClass d X := ⟨e₀, he₀_norm.le, fun _ ↦ rfl⟩
  refine ⟨fStar, c • e₀, hfStar_mem, fun {T a x zHat regOR} herr ha_pess ↦ ?_⟩
  have hall_zero : ∀ t < T, a t = 0 := fun t ht ↦
    (htraj (Metric.mem_closedBall_self zero_le_one) hfStar_mem herr ha_pess t ht).2.2
  have hcum0 : cumLoss (fun a' (_ : X) y' ↦ @inner ℝ _ _ y' a') T a x (fun _ ↦ c • e₀) = 0 := by
    rw [cumLoss_def]
    exact Finset.sum_eq_zero fun t ht ↦ by rw [hall_zero t (Finset.mem_range.mp ht),
      inner_zero_right]
  have hne_safe : -e₀ ∈ hindsightSafeSet (Metric.closedBall 0 1) fStar T x := by
    rw [mem_hindsightSafeSet_iff, Metric.mem_closedBall, dist_zero_right, norm_neg, he₀_norm]
    refine ⟨le_rfl, fun _ _ ↦ ?_⟩
    dsimp only [fStar]; rw [inner_neg_right, real_inner_self_eq_norm_sq, he₀_norm]; norm_num
  have hlo_ball : ∀ a' ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ t < T, -c ≤ @inner ℝ _ _ (c • e₀) a' := fun a' ha' _ _ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at ha'
    have hcs := neg_le_of_abs_le (abs_real_inner_le_norm (c • e₀) a')
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, he₀_norm, mul_one] at hcs
    linarith [mul_le_mul_of_nonneg_left ha' hc]
  have hbest_le : bestSafeLoss (Metric.closedBall 0 1) (fun a' (_ : X) y' ↦ @inner ℝ _ _ y' a')
      fStar T x (fun _ ↦ c • e₀) ≤ -(T : ℝ) * c := by
    refine (bestSafeLoss_le_of_mem hlo_ball hne_safe).trans_eq ?_
    rw [fixedActionLoss_def, show @inner ℝ _ _ (c • e₀) (-e₀) = -c by
      rw [inner_smul_left, inner_neg_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        he₀_norm]; ring, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hbest_ge : -(T : ℝ) * c ≤ bestSafeLoss (Metric.closedBall 0 1)
      (fun a' (_ : X) y' ↦ @inner ℝ _ _ y' a') fStar T x (fun _ ↦ c • e₀) := by
    rw [bestSafeLoss_def]
    refine le_csInf ⟨_, -e₀, hne_safe, rfl⟩ ?_
    rintro _ ⟨a', ha', rfl⟩; dsimp only; rw [fixedActionLoss_def]
    exact (show -(T : ℝ) * c = ∑ _ ∈ Finset.range T, (-c) by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring).trans_le
      (Finset.sum_le_sum fun t ht ↦
        hlo_ball a' (mem_hindsightSafeSet_iff.mp ha').1 t (Finset.mem_range.mp ht))
  rw [constrainedRegret_def, hcum0, le_antisymm hbest_le hbest_ge]; ring

end Papers.arxiv_2403_04033
