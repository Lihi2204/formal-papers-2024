/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sameera Bharadwaja H., Chandra R. Murthy,
   "A Probably Approximately Correct Analysis of Group Testing Algorithms", arXiv:2412.00466
   (v1), https://arxiv.org/abs/2412.00466. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.CoveringHittingTimes.PartialCouponCollector
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2412_00466.Defs

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic
import TauCeti.Probability.UniformSampling

/-!
# PAC Analysis of the CBP Group Testing Algorithm

Formalization of Section III-B, Section V (`lem:CCP_Lemma` and `thm:CBP_s_Bound` proofs), and
Section III-B1/B2 (`cor:CBP_s_Bound_sStar` and order-wise bounds) of Bharadwaja H. and Murthy
(`arXiv:2412.00466v1`), together with counterexamples to the unshifted Lemma 3 and un-scaled
Theorem 2, all verified under standard Lean axioms.

## Main declarations

* `CbpModel`: `cbpTestRow`, `cbpRowMeasure`, `cbpMatrixMeasure`, `gEpsCBP`,
  `pacError_cbpRowMeasure_of_subset`, `pacError_cbpRowMeasure_le_iff`,
  `pacError_cbpRowMeasure_le_of_pow_le`.
* `Decomposition`: `cbpNegTestProb`, `cbp_hiddenNonDefectives_gt_prob_eq`.
* `RepairedTheoremTwo`: `cbpChi`, `cbpCRepaired`, `cbpEta`, `one_div_one_sub_cbpEta_le`,
  `cbpSufficientTestsRepaired`, `cbp_pac_bound_repaired`, `cbp_pac_bound_of_large_eps`,
  `cbp_exact_recovery_bound`.
* `CorollaryAndOrderWise`: `cbpSStar`, `rpow_cbpSStar`, `one_sub_div_rpow_cbpSStar`,
  `cbp_sStar_algebraic_dominance`, `exists_non_nat_cbpSStar`, `cbpCRepairedReal`,
  `cbpSufficientTestsReal`, `cbp_cor1_sStar_bound`, `cbp_orderwise_approx_bound`.
* `Counterexamples`: `counterexample_ccp_lemma_part_a`, `counterexample_ccp_lemma_part_b`,
  `cbpCOriginal`, `cbpSufficientTestsOriginal`, `counterexample_cbp_bound_unrepaired`.

## Source correspondence

* Section III-B (`eq:Prob_Error_FP_Relationship_sLength`): `pacError_cbpRowMeasure_of_subset`,
  `gEpsCBP`, `pacError_cbpRowMeasure_le_iff`.
* Section V (`thm:CBP_s_Bound` decomposition & proof): `cbp_hiddenNonDefectives_gt_prob_eq`,
  `cbp_pac_bound_repaired`, `cbp_exact_recovery_bound`.
* Section III-B1/B2 (`cor:CBP_s_Bound_sStar`, `eq:CBP_second_asymptotic_approx`,
  `eq:CBP_third_asymptotic_approx`): `cbpSStar`, `cbp_cor1_sStar_bound`,
  `cbp_orderwise_approx_bound`.

## Formalization notes

* **Strict gap and unrounded threshold in Lemma 3 (`lem:CCP_Lemma`)**: at `w = 2, g = 0`, the exact
  expected stopping time is `3 > 2 * (log 2 + γ - H_0)` (`counterexample_ccp_lemma_part_a`),
  and at `χ = 59 / 50 > 1` the real-threshold tail probability equals `1 / 2` and exceeds the
  claimed upper bound (`counterexample_ccp_lemma_part_b`), whereas the shifted ceiling/integer
  threshold (`⌈T⌉₊` or `T + 1`) is valid.
* **Missing factor `2` in `C` (`eq:CBP_CCP_C_Definition`)**: without factor `2`, Theorem 2 fails
  at `w = 10^7, k = 81, n = 10000081, g = 200, s = 661204, δ = 10^-40, c = 1/2, m = 78625`
  (`counterexample_cbp_bound_unrepaired`). Theorem 2, Corollary 1, and Section III-B2 bounds are
  proved with repaired factor `2` (`cbpCRepaired`, `cbpCRepairedReal`).
* **Non-integrality of `s*`**: `cbpSStar n k` is generally non-integer
  (`exists_non_nat_cbpSStar`), so Corollary 1 and the order-wise bound are stated on the real-`s`
  extension `cbpSufficientTestsReal` (and the proof reversal in `cor:CBP_s_Bound_sStar` is bypassed
  via `log (1 + x) ≤ x`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory

namespace Papers.arxiv_2412_00466

/-! ### 1. CBP `s`-Length Sampling Model and PAC Error Formula -/

section CbpModel

/-- Single `s`-length with-replacement group test row `V → Bool`: entry `j` is `true` iff `j`
appears in `tau : Fin s → V`. -/
def cbpTestRow {s : ℕ} {V : Type*} [DecidableEq V] (tau : Fin s → V) : V → Bool :=
  fun j ↦ decide (∃ l : Fin s, tau l = j)

@[simp]
theorem cbpTestRow_apply {s : ℕ} {V : Type*} [DecidableEq V] (tau : Fin s → V) (j : V) :
    cbpTestRow tau j = decide (∃ l : Fin s, tau l = j) := by rfl

theorem cbpTestMatrix_apply_eq_cbpTestRow {m s : ℕ} {V : Type*} [DecidableEq V]
    (tau : Fin m → Fin s → V) (i : Fin m) :
    cbpTestMatrix tau i = cbpTestRow (tau i) := by
  ext j; simp [cbpTestMatrix_apply, cbpTestRow_apply]

/-- Distribution on `V → Bool` induced by picking `s` items uniformly with replacement. -/
noncomputable def cbpRowMeasure (s : ℕ) (V : Type*) [MeasurableSpace V] [DecidableEq V] :
    Measure (V → Bool) :=
  (uniformOnSampleMeasure s V).map (cbpTestRow (s := s) (V := V))

theorem cbpRowMeasure_def (s : ℕ) (V : Type*) [MeasurableSpace V] [DecidableEq V] :
    cbpRowMeasure s V = (uniformOnSampleMeasure s V).map (cbpTestRow (s := s) (V := V)) := by rfl

theorem measurable_cbpTestRow {s : ℕ} {V : Type*} [MeasurableSpace V]
    [MeasurableSingletonClass V] [DecidableEq V] :
    Measurable (cbpTestRow (s := s) (V := V)) := by
  refine Measurable.of_eval fun j ↦ measurable_to_bool ?_
  rw [show (fun tau : Fin s → V ↦ cbpTestRow tau j) ⁻¹' {true} =
    ⋃ l : Fin s, (fun tau : Fin s → V ↦ tau l) ⁻¹' {j} by ext; simp [cbpTestRow_apply]]
  exact MeasurableSet.iUnion fun l ↦ (measurableSet_singleton j).preimage (measurable_pi_apply l)

instance instIsProbabilityMeasureCbpRowMeasure (s : ℕ) (V : Type*) [Finite V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] [DecidableEq V] :
    IsProbabilityMeasure (cbpRowMeasure s V) := by
  rw [cbpRowMeasure_def]
  have := (measurable_cbpTestRow (s := s) (V := V)).aemeasurable (μ := uniformOnSampleMeasure s V)
  infer_instance

/-- Distribution of an `m × s` with-replacement CBP test design matrix on `Fin m → Fin s → V`. -/
noncomputable def cbpMatrixMeasure (m s : ℕ) (V : Type*) [MeasurableSpace V] :
    Measure (Fin m → Fin s → V) := Measure.pi fun _ : Fin m ↦ uniformOnSampleMeasure s V

theorem cbpMatrixMeasure_def (m s : ℕ) (V : Type*) [MeasurableSpace V] :
    cbpMatrixMeasure m s V = Measure.pi fun _ : Fin m ↦ uniformOnSampleMeasure s V := by rfl

instance instIsProbabilityMeasureCbpMatrixMeasure (m s : ℕ) (V : Type*) [Finite V] [Nonempty V]
    [MeasurableSpace V] : IsProbabilityMeasure (cbpMatrixMeasure m s V) := by
  rw [cbpMatrixMeasure_def]; infer_instance

theorem cbpMatrixMeasure_eq_uniformOn_univ (m s : ℕ) (V : Type*) [Finite V]
    [MeasurableSpace V] [MeasurableSingletonClass V] :
    cbpMatrixMeasure m s V = uniformOn (Set.univ : Set (Fin m → Fin s → V)) := by
  cases nonempty_fintype (Fin s → V)
  rw [cbpMatrixMeasure_def]; simp_rw [uniformOnSampleMeasure_eq_uniformOn_univ]
  rw [← uniformOn_pi (f := fun _ : Fin m ↦ (Set.univ : Set (Fin s → V))), Set.pi_univ]

/-- Exact PAC error of a false-positive-only estimate `Khat ⊇ K` under `cbpRowMeasure s V`
(`\label{eq:Prob_Error_FP_Relationship_sLength}`). -/
theorem pacError_cbpRowMeasure_of_subset {s : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] [DecidableEq V]
    {Khat K : Finset V} (hsub : K ⊆ Khat) (hK : K.card < Fintype.card V) :
    pacError (cbpRowMeasure s V) Khat K =
      (1 - (K.card : ℝ) / Fintype.card V) ^ s *
        (1 - (1 - ((Khat \ K).card : ℝ) / (Fintype.card V - K.card : ℝ)) ^ s) := by
  have hpre : (cbpTestRow (s := s) (V := V)) ⁻¹'
        {a : V → Bool | orIndicator Khat a ≠ orIndicator K a} =
      {tau : Fin s → V | Disjoint (K : Set V) (Set.range tau)} \
        {tau : Fin s → V | Disjoint (Khat : Set V) (Set.range tau)} := by
    ext tau
    have hKf : orIndicator K (cbpTestRow tau) = false ↔ ∀ j ∈ K, ∀ l, tau l ≠ j := by
      simp [orIndicator_eq_false_iff, cbpTestRow_apply]
    have hKht : orIndicator Khat (cbpTestRow tau) = true ↔ ∃ j ∈ Khat, ∃ l, tau l = j := by
      simp [orIndicator_eq_true_iff, cbpTestRow_apply]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_sdiff, Set.disjoint_left,
      Finset.mem_coe, Set.mem_range, not_exists]
    refine ⟨fun hne ↦ ?_, fun ⟨hKd, hKhn⟩ ↦ by
      rw [hKht.mpr (by by_contra! h; exact hKhn fun j hj l hl ↦ h j hj l hl), hKf.mpr hKd]
      decide⟩
    by_cases hKa : orIndicator K (cbpTestRow tau) = true
    · exact False.elim (hne ((orIndicator_mono hsub _ hKa).trans hKa.symm))
    · have hK0 := Bool.eq_false_iff.mpr hKa
      have hKh1 : orIndicator Khat (cbpTestRow tau) = true := by
        by_contra hKh; exact hne ((Bool.eq_false_iff.mpr hKh).trans hK0.symm)
      exact ⟨hKf.mp hK0, fun hall ↦ let ⟨_, hj, l, hl⟩ := hKht.mp hKh1; hall hj l hl⟩
  have hmD : MeasurableSet {tau : Fin s → V | Disjoint (Khat : Set V) (Set.range tau)} := by
    rw [show {tau : Fin s → V | Disjoint (Khat : Set V) (Set.range tau)} =
        Set.univ.pi fun _ : Fin s ↦ ((Khatᶜ : Finset V) : Set V) by
      ext tau; simp only [Set.mem_ofPred_eq, Set.disjoint_left, Finset.mem_coe, Set.mem_range,
        not_exists, Set.mem_pi, Set.mem_univ, Finset.coe_compl, Set.mem_compl_iff, true_implies]
      exact ⟨fun h l hj ↦ h hj l rfl, fun h _ hx l hl ↦ h l (hl ▸ hx)⟩]
    exact MeasurableSet.univ_pi fun _ ↦ Finset.measurableSet _
  have hsubD : {tau : Fin s → V | Disjoint (Khat : Set V) (Set.range tau)} ⊆
      {tau : Fin s → V | Disjoint (K : Set V) (Set.range tau)} :=
    fun _ h ↦ h.mono_left (Finset.coe_subset.mpr hsub)
  rw [pacError_def, cbpRowMeasure_def, measureReal_def,
    Measure.map_apply measurable_cbpTestRow (measurableSet_orIndicator_ne Khat K), hpre,
    ← measureReal_def, measureReal_sdiff hsubD hmD (measure_ne_top _ _),
    uniformOnSampleMeasure_disjoint_range, uniformOnSampleMeasure_disjoint_range]
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hnk_pos : (0 : ℝ) < (Fintype.card V : ℝ) - K.card := sub_pos.mpr (by exact_mod_cast hK)
  have hcard : (Khat.card : ℝ) = ((Khat \ K).card : ℝ) + K.card := by
    exact_mod_cast (Finset.card_sdiff_add_card_eq_card hsub).symm
  rw [show 1 - (Khat.card : ℝ) / Fintype.card V = (1 - (K.card : ℝ) / Fintype.card V) *
        (1 - ((Khat \ K).card : ℝ) / (Fintype.card V - K.card : ℝ)) by
    rw [hcard]; field_simp [hn_pos.ne', hnk_pos.ne']; ring, mul_pow]; ring

/-- Maximum allowed number `g_ε` of hidden non-defectives under the `s`-length CBP model
(`\label{eq:Prob_Error_FP_Relationship_sLength}`). -/
noncomputable def gEpsCBP (n k s : ℕ) (ε : ℝ) : ℕ :=
  Nat.floor ((n - k : ℝ) * (1 - (1 - ε / (1 - (k : ℝ) / n) ^ s) ^ ((1 : ℝ) / s)))

theorem gEpsCBP_def (n k s : ℕ) (ε : ℝ) : gEpsCBP n k s ε =
    Nat.floor ((n - k : ℝ) * (1 - (1 - ε / (1 - (k : ℝ) / n) ^ s) ^ ((1 : ℝ) / s))) := by rfl

@[simp]
theorem gEpsCBP_zero_eps (n k s : ℕ) : gEpsCBP n k s 0 = 0 := by simp [gEpsCBP_def]

theorem one_sub_pow_mul_one_sub_pow_le_iff_le_gEpsCBP {n k s g : ℕ}
    (hs : 1 ≤ s) (hk : k < n) (hg : g ≤ n - k) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < (1 - (k : ℝ) / n) ^ s) :
    (1 - (k : ℝ) / n) ^ s * (1 - (1 - (g : ℝ) / (n - k : ℝ)) ^ s) ≤ ε ↔
      g ≤ gEpsCBP n k s ε := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnk_pos : (0 : ℝ) < (n - k : ℝ) := sub_pos.mpr (by exact_mod_cast hk)
  have hqs : 0 < (1 - (k : ℝ) / n) ^ s :=
    pow_pos (by rw [sub_pos, div_lt_one hn_pos]; exact_mod_cast hk) s
  have hy0 : 0 ≤ 1 - (g : ℝ) / (n - k : ℝ) := sub_nonneg.mpr ((div_le_one hnk_pos).mpr
    (by linarith [show (g : ℝ) + k ≤ n by exact_mod_cast (by omega : g + k ≤ n)]))
  have hx0 : 0 < 1 - ε / (1 - (k : ℝ) / n) ^ s := sub_pos.mpr ((div_lt_one hqs).mpr hε1)
  rw [gEpsCBP_def, Nat.le_floor_iff (mul_nonneg hnk_pos.le (sub_nonneg.mpr
    (Real.rpow_le_one hx0.le (sub_le_self 1 (div_nonneg hε0 hqs.le)) (by positivity))))]
  calc (1 - (k : ℝ) / n) ^ s * (1 - (1 - (g : ℝ) / (n - k : ℝ)) ^ s) ≤ ε
      ↔ 1 - ε / (1 - (k : ℝ) / n) ^ s ≤ (1 - (g : ℝ) / (n - k : ℝ)) ^ s := by
        rw [← le_div_iff₀' hqs]; constructor <;> intro h <;> linarith
    _ ↔ (1 - ε / (1 - (k : ℝ) / n) ^ s) ^ ((1 : ℝ) / s) ≤ 1 - (g : ℝ) / (n - k : ℝ) := by
        rw [← Real.rpow_natCast (1 - (g : ℝ) / (n - k : ℝ)) s, one_div]
        exact (Real.rpow_inv_le_iff_of_pos hx0.le hy0 (by exact_mod_cast hs)).symm
    _ ↔ (g : ℝ) ≤ (n - k : ℝ) * (1 - (1 - ε / (1 - (k : ℝ) / n) ^ s) ^ ((1 : ℝ) / s)) := by
        rw [← div_le_iff₀' hnk_pos]; constructor <;> intro h <;> linarith

/-- Equivalence `pacError (cbpRowMeasure s V) Khat K ≤ ε ↔ (Khat \ K).card ≤ gEpsCBP`
for any overestimate `Khat ⊇ K` when `1 ≤ s`, `#K < #V`, and `0 ≤ ε < (1 - #K/#V)^s`. -/
theorem pacError_cbpRowMeasure_le_iff {s : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] [DecidableEq V]
    (hs : 1 ≤ s) {Khat K : Finset V} (hsub : K ⊆ Khat) (hK : K.card < Fintype.card V)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < (1 - (K.card : ℝ) / Fintype.card V) ^ s) :
    pacError (cbpRowMeasure s V) Khat K ≤ ε ↔
      (Khat \ K).card ≤ gEpsCBP (Fintype.card V) K.card s ε := by
  have h1 := Finset.card_sdiff_add_card_eq_card hsub; have h2 := Finset.card_le_univ Khat
  rw [pacError_cbpRowMeasure_of_subset hsub hK]
  exact one_sub_pow_mul_one_sub_pow_le_iff_le_gEpsCBP hs hK (by omega) hε0 hε1

/-- Boundary error bound when `(1 - #K / #V) ^ s ≤ ε`: every overestimate `Khat ⊇ K` has
`pacError ≤ ε`. -/
theorem pacError_cbpRowMeasure_le_of_pow_le {s : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] [DecidableEq V]
    {Khat K : Finset V} (hsub : K ⊆ Khat) (hK : K.card < Fintype.card V)
    {ε : ℝ} (hε : (1 - (K.card : ℝ) / Fintype.card V) ^ s ≤ ε) :
    pacError (cbpRowMeasure s V) Khat K ≤ ε := by
  rw [pacError_cbpRowMeasure_of_subset hsub hK]
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hnk_pos : (0 : ℝ) < (Fintype.card V : ℝ) - K.card := sub_pos.mpr (by exact_mod_cast hK)
  have h1 : ((Khat \ K).card : ℝ) + K.card ≤ Fintype.card V := by
    exact_mod_cast (Finset.card_sdiff_add_card_eq_card hsub).symm ▸ Finset.card_le_univ Khat
  have hdiv : ((Khat \ K).card : ℝ) / (Fintype.card V - K.card : ℝ) ≤ 1 :=
    (div_le_one hnk_pos).mpr (by linarith)
  have hq0 : 0 ≤ 1 - (K.card : ℝ) / Fintype.card V :=
    sub_nonneg.mpr ((div_le_one hn_pos).mpr (by exact_mod_cast hK.le))
  exact (mul_le_mul_of_nonneg_left (sub_le_self 1 (pow_nonneg (sub_nonneg.mpr hdiv) s))
    (pow_nonneg hq0 s)).trans (by linarith)

end CbpModel

/-! ### 2. Exact Binomial + Coupon-Collector Decomposition -/

section Decomposition

/-- Probability `((n - k) / n)^s` that an `s`-length test contains no defective item. -/
noncomputable def cbpNegTestProb (n k s : ℕ) : ℝ := ((n - k : ℝ) / n) ^ s

theorem cbpNegTestProb_def (n k s : ℕ) : cbpNegTestProb n k s = ((n - k : ℝ) / n) ^ s := by rfl

theorem cbpNegTestProb_nonneg {n k s : ℕ} (hk : k ≤ n) : 0 ≤ cbpNegTestProb n k s := by
  rw [cbpNegTestProb_def]
  exact pow_nonneg (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hk)) (Nat.cast_nonneg n)) s

theorem cbpNegTestProb_pos {n k s : ℕ} (hk : k < n) : 0 < cbpNegTestProb n k s := by
  rw [cbpNegTestProb_def]; exact pow_pos (div_pos (sub_pos.mpr (by exact_mod_cast hk))
    (by exact_mod_cast (by omega : 0 < n))) s

theorem cbpNegTestProb_le_one {n k s : ℕ} (hk : k ≤ n) : cbpNegTestProb n k s ≤ 1 := by
  rw [cbpNegTestProb_def]; rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hk0 : k = 0 := Nat.le_zero.mp hk; subst hk0; cases s <;> simp
  · have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    exact pow_le_one₀ (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hk)) hn_pos.le)
      ((div_le_one hn_pos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k]))

private lemma card_sdiff_neg_eq {m s : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (K : Finset V) (tau : Fin m → Fin s → V) :
    (cbpEstimate tau (testOutcomes m K (cbpTestMatrix tau)) \ K).card =
      Fintype.card {j : V // j ∉ K} -
        (Finset.univ.filter fun x : {j : V // j ∉ K} ↦
          ∃ i : Fin m, (∀ l : Fin s, tau i l ∉ K) ∧ ∃ l : Fin s, tau i l = x.1).card := by
  rw [← Finset.card_compl]
  refine Finset.card_bij (fun j hj ↦ ⟨j, (Finset.mem_sdiff.mp hj).2⟩) ?_
    (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_
  · intro j hj; rw [Finset.mem_sdiff, mem_cbpEstimate_iff] at hj
    rw [Finset.mem_compl, Finset.mem_filter]; rintro ⟨_, i, hneg, l, rfl⟩
    refine hj.1 i ?_ l rfl; rw [testOutcomes_apply, orIndicator_eq_false_iff]
    intro u huK; rw [cbpTestMatrix_apply, decide_eq_false_iff_not]
    exact fun ⟨l', hl'⟩ ↦ hneg l' (hl' ▸ huK)
  · intro ⟨j, hjK⟩ hj; rw [Finset.mem_compl, Finset.mem_filter] at hj
    refine ⟨j, Finset.mem_sdiff.mpr ⟨?_, hjK⟩, rfl⟩
    rw [mem_cbpEstimate_iff]; intro i hy l hl; apply hj
    refine ⟨Finset.mem_univ _, i, fun l' hl'K ↦ ?_, l, hl⟩
    rw [testOutcomes_apply, orIndicator_eq_false_iff] at hy
    have hf := hy (tau i l') hl'K
    rw [cbpTestMatrix_apply, decide_eq_false_iff_not] at hf; exact hf ⟨l', rfl⟩

/-- Exact Binomial + partial coupon-collector decomposition of `P(G > g)` for the `s`-length CBP
matrix distribution. -/
theorem cbp_hiddenNonDefectives_gt_prob_eq {m s g : ℕ} {V : Type*}
    [Fintype V] [Nonempty V] [MeasurableSpace V] [MeasurableSingletonClass V] [DecidableEq V]
    (K : Finset V) (hK : K.card < Fintype.card V) (hg : g < Fintype.card V - K.card) :
    (cbpMatrixMeasure m s V).real
        {tau : Fin m → Fin s → V |
          g < (cbpEstimate tau (testOutcomes m K (cbpTestMatrix tau)) \ K).card} =
      ∑ r ∈ Finset.range (m + 1),
        (m.choose r : ℝ) *
          (cbpNegTestProb (Fintype.card V) K.card s) ^ r *
          (1 - cbpNegTestProb (Fintype.card V) K.card s) ^ (m - r) *
          (uniformOnSampleMeasure (r * s) {j : V // j ∉ K}).real
            {ω : Fin (r * s) → {j : V // j ∉ K} |
              (Finset.univ.image ω).card < (Fintype.card V - K.card) - g} := by
  let S := {j : V // j ∉ K}; let q := cbpNegTestProb (Fintype.card V) K.card s
  have hS_card : Fintype.card S = Fintype.card V - K.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have hS_ne : Nonempty S := by rw [← Fintype.card_pos_iff, hS_card]; omega
  let negOf : (Fin m → Fin s → V) → Finset (Fin m) := fun tau ↦
    Finset.univ.filter fun i ↦ ∀ l : Fin s, tau i l ∉ K
  let E : Set (Fin m → Fin s → V) :=
    {tau | g < (cbpEstimate tau (testOutcomes m K (cbpTestMatrix tau)) \ K).card}
  let E_I : Finset (Fin m) → Set (Fin m → Fin s → V) := fun I ↦ {tau | negOf tau = I} ∩ E
  have hbiu : (cbpMatrixMeasure m s V).real E =
      ∑ I : Finset (Fin m), (cbpMatrixMeasure m s V).real (E_I I) := by
    rw [show E = ⋃ I ∈ (Finset.univ : Finset (Finset (Fin m))), E_I I by
      ext tau; simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, E_I,
        Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨negOf tau, rfl, h⟩, fun ⟨_, _, h⟩ ↦ h⟩]
    exact measureReal_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
      hne (h1.1.symm.trans h2.1)) fun _ _ ↦ Set.Countable.measurableSet (Set.to_countable _)
  let posRow := {row : Fin s → V // ∃ l : Fin s, row l ∈ K}
  have hposRow_card : Fintype.card posRow = (Fintype.card V) ^ s - (Fintype.card S) ^ s := by
    have heq : Fintype.card {row : Fin s → V // ¬ ∃ l, row l ∈ K} = (Fintype.card S) ^ s := by
      rw [Fintype.card_congr (⟨fun r l ↦ ⟨r.1 l, fun h ↦ r.2 ⟨l, h⟩⟩,
        fun f ↦ ⟨fun l ↦ (f l).1, fun ⟨l, h⟩ ↦ (f l).2 h⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
          {row : Fin s → V // ¬ ∃ l : Fin s, row l ∈ K} ≃ (Fin s → S)),
        Fintype.card_fun, Fintype.card_fin]
    have hcomp := Fintype.card_subtype_compl (fun row : Fin s → V ↦ ∃ l : Fin s, row l ∈ K)
    have hle := Fintype.card_subtype_le (fun row : Fin s → V ↦ ∃ l : Fin s, row l ∈ K)
    rw [Fintype.card_fun, Fintype.card_fin] at hcomp hle
    change _ = _ - Fintype.card posRow at hcomp; change Fintype.card posRow ≤ _ at hle; omega
  have hterm_I : ∀ I : Finset (Fin m), (cbpMatrixMeasure m s V).real (E_I I) =
        q ^ I.card * (1 - q) ^ (m - I.card) *
          (uniformOnSampleMeasure (I.card * s) S).real
            {ω : Fin (I.card * s) → S | (Finset.univ.image ω).card < Fintype.card S - g} := by
    intro I; let r := I.card; let eI : Fin r ≃o I := I.orderIsoOfFin rfl
    let prodEq : Fin r × Fin s ≃ Fin (r * s) := finProdFinEquiv
    let restrictSeq : (Fin m → Fin s → V) → Fin (r * s) → V := fun tau t ↦
      tau (eI (prodEq.symm t).1).1 (prodEq.symm t).2
    have hused_eq : ∀ tau : Fin m → Fin s → V, negOf tau = I →
        (Finset.univ.filter fun x : S ↦
          ∃ i : Fin m, (∀ l : Fin s, tau i l ∉ K) ∧ ∃ l : Fin s, tau i l = x.1).card =
          (Finset.univ.image (restrictSeq tau)).card := fun tau hneg ↦ by
      rw [show Finset.univ.image (restrictSeq tau) = (Finset.univ.filter fun x : S ↦
          ∃ i : Fin m, (∀ l : Fin s, tau i l ∉ K) ∧ ∃ l : Fin s, tau i l = x.1).image
          Subtype.val by
        ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter,
          Subtype.exists, restrictSeq]
        refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun ⟨x, _, ⟨i, hi, l, hl⟩, hxv⟩ ↦ ?_⟩
        · have hnot : ∀ l : Fin s, tau (eI (prodEq.symm t).1).1 l ∉ K :=
            (Finset.mem_filter.mp ((Finset.ext_iff.mp hneg _).mpr (eI (prodEq.symm t).1).2)).2
          exact ⟨v, ht ▸ hnot (prodEq.symm t).2, ⟨_, hnot, (prodEq.symm t).2, ht⟩, rfl⟩
        · refine ⟨prodEq (eI.symm ⟨i, ?_⟩, l), by simp [hl, hxv]⟩
          rw [← hneg]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩,
        Finset.card_image_of_injective _ Subtype.val_injective]
    have heq_mem : ∀ tau : Fin m → Fin s → V, tau ∈ E_I I ↔
        (∀ i ∈ I, ∀ l : Fin s, tau i l ∉ K) ∧ (∀ i ∉ I, ∃ l : Fin s, tau i l ∈ K) ∧
        (Finset.univ.image (restrictSeq tau)).card < Fintype.card S - g := fun tau ↦ by
      have hneg_iff : negOf tau = I ↔
          (∀ i ∈ I, ∀ l : Fin s, tau i l ∉ K) ∧ (∀ i ∉ I, ∃ l : Fin s, tau i l ∈ K) := by
        simp only [negOf, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ ⟨fun i hi ↦ (h i).mpr hi, fun i hi ↦ by
            by_contra! hno; exact hi ((h i).mp hno)⟩,
          fun ⟨h1, h2⟩ i ↦ ⟨fun h ↦ by
            by_contra hi; rcases h2 i hi with ⟨l, hl⟩; exact h l hl, h1 i⟩⟩
      refine ⟨fun ⟨hneg, hgt⟩ ↦ ?_, fun ⟨h1, h2, hlt⟩ ↦ ?_⟩
      · rcases hneg_iff.mp hneg with ⟨h1, h2⟩
        dsimp only [E] at hgt; rw [Set.mem_ofPred_eq, card_sdiff_neg_eq K tau] at hgt
        rw [← hused_eq tau hneg]; exact ⟨h1, h2, by dsimp only [S] at *; omega⟩
      · have hneg : negOf tau = I := hneg_iff.mpr ⟨h1, h2⟩
        refine ⟨hneg, by dsimp only [E]; rw [Set.mem_ofPred_eq, card_sdiff_neg_eq K tau,
          hused_eq tau hneg]; dsimp only [S] at *; omega⟩
    let goodSeq := {ω : Fin (r * s) → S // (Finset.univ.image ω).card < Fintype.card S - g}
    let eType : {tau : Fin m → Fin s → V // tau ∈ E_I I} ≃
        (({i : Fin m // i ∉ I} → posRow) × goodSeq) :=
      { toFun := fun tau ↦ let h := (heq_mem tau.1).mp tau.2
          (fun i ↦ ⟨tau.1 i.1, h.2.1 i.1 i.2⟩,
           ⟨fun t ↦ ⟨tau.1 (eI (prodEq.symm t).1).1 (prodEq.symm t).2,
              h.1 _ (eI (prodEq.symm t).1).2 _⟩, by
            rw [show (Finset.univ.image fun t : Fin (r * s) ↦ (⟨tau.1 (eI (prodEq.symm t).1).1
                (prodEq.symm t).2, h.1 _ (eI (prodEq.symm t).1).2 _⟩ : S)).card =
                (Finset.univ.image (restrictSeq tau.1)).card by
              rw [← Finset.card_image_of_injective _ Subtype.val_injective, Finset.image_image]
              rfl]; exact h.2.2⟩)
        invFun := fun p ↦ ⟨fun i l ↦ if hi : i ∈ I then
              (p.2.1 (prodEq (eI.symm ⟨i, hi⟩, l))).1 else (p.1 ⟨i, hi⟩).1 l,
            (heq_mem _).mpr ⟨fun i hi l ↦ by split_ifs; exact (p.2.1 _).2,
              fun i hi ↦ by split_ifs; exact (p.1 ⟨i, hi⟩).2, by
              rw [show restrictSeq (fun i l ↦ if hi : i ∈ I then
                  (p.2.1 (prodEq (eI.symm ⟨i, hi⟩, l))).1 else (p.1 ⟨i, hi⟩).1 l) =
                  Subtype.val ∘ p.2.1 by
                ext t; dsimp only [restrictSeq]; split_ifs with h'
                · simp
                · exact False.elim (h' (eI (prodEq.symm t).1).2),
                ← Finset.image_image, Finset.card_image_of_injective _ Subtype.val_injective]
              exact p.2.2⟩⟩
        left_inv := fun tau ↦ by ext i l; by_cases hi : i ∈ I <;> simp [hi]
        right_inv := fun p ↦ Prod.ext
          (funext fun i ↦ Subtype.ext (funext fun l ↦ by simp [i.2]))
          (Subtype.ext (funext fun t ↦ by simp [(eI _).2])) }
    have hcard_EI : Nat.card {x : Fin m → Fin s → V // x ∈ E_I I} =
        ((Fintype.card V) ^ s - (Fintype.card S) ^ s) ^ (m - r) *
          Nat.card {x : Fin (r * s) → S // x ∈ {ω : Fin (r * s) → S |
            (Finset.univ.image ω).card < Fintype.card S - g}} := by
      rw [Nat.card_congr eType, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fun,
        hposRow_card, hS_card, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
      dsimp only [goodSeq]; rw [hS_card]; rfl
    have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have hS_pos : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr (by omega)
    have hq_eq : q = (Fintype.card S : ℝ) ^ s / (Fintype.card V : ℝ) ^ s := by
      dsimp [q]; rw [cbpNegTestProb_def, hS_card, Nat.cast_sub hK.le, div_pow]
    have h1q_eq : 1 - q =
        ((Fintype.card V : ℝ) ^ s - (Fintype.card S : ℝ) ^ s) / (Fintype.card V : ℝ) ^ s := by
      rw [hq_eq, one_sub_div (pow_pos hn_pos s).ne']
    have hr_le_m : r ≤ m := by simpa only [Fintype.card_fin] using Finset.card_le_univ I
    rw [cbpMatrixMeasure_eq_uniformOn_univ, measureReal_def,
      TauCeti.Probability.uniformOn_toReal, uniformOnSampleMeasure_eq_uniformOn_univ,
      measureReal_def, TauCeti.Probability.uniformOn_toReal, Set.univ_inter, Set.univ_inter,
      hcard_EI, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub (Nat.pow_le_pow_left (by omega : Fintype.card S ≤ Fintype.card V) s),
      show (Nat.card {x : Fin m → Fin s → V // x ∈ (Set.univ : Set (Fin m → Fin s → V))} : ℝ) =
          ((Fintype.card V : ℝ) ^ s) ^ m by
        rw [Nat.card_congr (Equiv.Set.univ _), Nat.card_eq_fintype_card, Fintype.card_fun,
          Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast; rfl,
      show (Nat.card {x : Fin (r * s) → S // x ∈ (Set.univ : Set (Fin (r * s) → S))} : ℝ) =
          ((Fintype.card S : ℝ) ^ s) ^ r by
        rw [Nat.card_congr (Equiv.Set.univ _), Nat.card_eq_fintype_card, Fintype.card_fun,
          Fintype.card_fin]; push_cast; rw [mul_comm r s, pow_mul],
      h1q_eq, hq_eq, div_pow, div_pow, show ((Fintype.card V : ℝ) ^ s) ^ m =
        ((Fintype.card V : ℝ) ^ s) ^ r * ((Fintype.card V : ℝ) ^ s) ^ (m - r) by
        rw [← pow_add, Nat.add_sub_cancel' hr_le_m]]
    push_cast; dsimp only [r]; field_simp [(pow_pos hn_pos s).ne', (pow_pos hS_pos s).ne']
  rw [hbiu, show (Finset.univ : Finset (Finset (Fin m))) = (Finset.range (m + 1)).biUnion
      (fun r ↦ (Finset.univ : Finset (Fin m)).powersetCard r) by
    ext I; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Nat.lt_succ_iff,
      Finset.mem_powersetCard, Finset.subset_univ, true_and, true_iff]
    exact ⟨I.card, by simpa only [Fintype.card_fin] using Finset.card_le_univ I, rfl⟩,
    Finset.sum_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
      hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)]
  simp_rw [hterm_I]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_congr rfl (fun I hI ↦ by rw [(Finset.mem_powersetCard.mp hI).2] :
        ∀ I ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
        q ^ I.card * (1 - q) ^ (m - I.card) * (uniformOnSampleMeasure (I.card * s) S).real
          {ω : Fin (I.card * s) → S | (Finset.univ.image ω).card < Fintype.card S - g} = _),
    Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  dsimp [S, q]; rw [hS_card]; ring

end Decomposition

/-! ### 3. Repaired Theorem 2 (`thm:CBP_s_Bound`) -/

section RepairedTheoremTwo

/-- Coupon-collector excess-rate parameter `χ` from Theorem 2 (`\label{eq:CBP_s_Bound_Chi}`). -/
noncomputable def cbpChi (n k g : ℕ) (δ c : ℝ) : ℝ :=
  (Real.log (1 / (c * δ)) / (g + 1) + (g : ℝ) / (g + 1) +
      Real.log ((n - k : ℝ) / (g + 1))) /
    (Real.log (n - k : ℝ) + Real.eulerMascheroniConstant - harmonic g)

theorem cbpChi_def (n k g : ℕ) (δ c : ℝ) : cbpChi n k g δ c =
    (Real.log (1 / (c * δ)) / (g + 1) + (g : ℝ) / (g + 1) + Real.log ((n - k : ℝ) / (g + 1))) /
      (Real.log (n - k : ℝ) + Real.eulerMascheroniConstant - harmonic g) := by rfl

/-- Repaired Chernoff parameter-equation RHS `C` from Theorem 2
(`\label{eq:CBP_CCP_C_Definition}`), incorporating the missing factor `2` from the multiplicative
lower-tail Chernoff bound. -/
noncomputable def cbpCRepaired (n k s g : ℕ) (δ c : ℝ) : ℝ :=
  (2 * Real.log (1 / ((1 - c) * δ))) / (((n - k : ℝ) / s) *
    (Real.log (1 / (c * δ)) / (g + 1) + (g : ℝ) / (g + 1) + Real.log ((n - k : ℝ) / (g + 1))))

theorem cbpCRepaired_def (n k s g : ℕ) (δ c : ℝ) : cbpCRepaired n k s g δ c =
    (2 * Real.log (1 / ((1 - c) * δ))) / (((n - k : ℝ) / s) * (Real.log (1 / (c * δ)) / (g + 1) +
      (g : ℝ) / (g + 1) + Real.log ((n - k : ℝ) / (g + 1)))) := by rfl

/-- Positive root `η = (-C + √(C² + 4C)) / 2` of `η² / (1 - η) = C`. -/
noncomputable def cbpEta (C : ℝ) : ℝ := (-C + Real.sqrt (C ^ 2 + 4 * C)) / 2

theorem cbpEta_def (C : ℝ) : cbpEta C = (-C + Real.sqrt (C ^ 2 + 4 * C)) / 2 := by rfl

theorem cbpEta_pos {C : ℝ} (hC : 0 < C) : 0 < cbpEta C := by
  rw [cbpEta_def]
  linarith [(Real.lt_sqrt (by positivity)).mpr (by linarith : C ^ 2 < C ^ 2 + 4 * C)]

theorem cbpEta_lt_one {C : ℝ} (hC : 0 < C) : cbpEta C < 1 := by
  rw [cbpEta_def]
  linarith [(Real.sqrt_lt' (by linarith)).mpr (by nlinarith : C ^ 2 + 4 * C < (C + 2) ^ 2)]

theorem cbpEta_sq_div_one_sub {C : ℝ} (hC : 0 < C) : cbpEta C ^ 2 / (1 - cbpEta C) = C := by
  have h1 : 0 < 1 - cbpEta C := sub_pos.mpr (cbpEta_lt_one hC)
  have hsq : (Real.sqrt (C ^ 2 + 4 * C)) ^ 2 = C ^ 2 + 4 * C := Real.sq_sqrt (by positivity)
  rw [show cbpEta C ^ 2 = C * (1 - cbpEta C) by rw [cbpEta_def]; linear_combination hsq / 4,
    mul_div_cancel_right₀ _ h1.ne']

theorem one_div_one_sub_cbpEta_eq {C : ℝ} (hC : 0 ≤ C) :
    1 / (1 - cbpEta C) = (2 + C + Real.sqrt (C ^ 2 + 4 * C)) / 2 := by
  have hsq : (Real.sqrt (C ^ 2 + 4 * C)) ^ 2 = C ^ 2 + 4 * C := Real.sq_sqrt (by positivity)
  have hprod : (1 - cbpEta C) * ((2 + C + Real.sqrt (C ^ 2 + 4 * C)) / 2) = 1 := by
    rw [cbpEta_def]; linear_combination -hsq / 4
  exact (eq_div_of_mul_eq (fun h0 ↦ by rw [h0, zero_mul] at hprod; norm_num at hprod)
    (by simpa [mul_comm] using hprod)).symm

/-- Inequality `\label{eq:CBP_CCP_eta_ratio_bound}`: `1 / (1 - cbpEta C) ≤ 2 + C` for `0 < C`. -/
theorem one_div_one_sub_cbpEta_le {C : ℝ} (hC : 0 < C) : 1 / (1 - cbpEta C) ≤ 2 + C := by
  rw [one_div_one_sub_cbpEta_eq hC.le]
  linarith [(Real.sqrt_lt' (by linarith)).mpr (by nlinarith : C ^ 2 + 4 * C < (C + 2) ^ 2)]

/-- Repaired sufficient number of tests `m_S` for the `s`-length CBP algorithm in Theorem 2
(`\label{eq:CBP_s_Bound}` with repaired `cbpCRepaired`). -/
noncomputable def cbpSufficientTestsRepaired (n k s : ℕ) (ε δ c : ℝ) : ℝ :=
  let g := gEpsCBP n k s ε; let χ := cbpChi n k g δ c
  let η := cbpEta (cbpCRepaired n k s g δ c)
  (χ * (n - k : ℝ)) / ((1 - η) * s * ((n - k : ℝ) / n) ^ s) *
    (Real.log (n - k : ℝ) + Real.eulerMascheroniConstant - harmonic g)

theorem cbpSufficientTestsRepaired_def (n k s : ℕ) (ε δ c : ℝ) :
    cbpSufficientTestsRepaired n k s ε δ c =
      let g := gEpsCBP n k s ε; let χ := cbpChi n k g δ c
      let η := cbpEta (cbpCRepaired n k s g δ c)
      (χ * (n - k : ℝ)) / ((1 - η) * s * ((n - k : ℝ) / n) ^ s) *
        (Real.log (n - k : ℝ) + Real.eulerMascheroniConstant - harmonic g) := by rfl

private lemma log_add_gamma_sub_harmonic_pos {w g : ℕ} (hg : g < w) :
    0 < Real.log (w : ℝ) + Real.eulerMascheroniConstant - harmonic g := by
  have hlt := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant g
  rw [Real.eulerMascheroniSeq] at hlt
  linarith [Real.log_le_log (by positivity) (by exact_mod_cast hg : (g : ℝ) + 1 ≤ w)]

private lemma cbp_tail_rpow_eq {w k g : ℕ} {δ c : ℝ}
    (hw : 0 < w) (hg : g < w) (hc0 : 0 < c) (hδ0 : 0 < δ) :
    (w : ℝ) ^ ((g + 1 : ℝ) * (-(cbpChi (w + k) k g δ c) + 1)) *
        Real.exp ((g + 1 : ℝ) * cbpChi (w + k) k g δ c *
          (harmonic g - Real.eulerMascheroniConstant) + g) / (g + 1 : ℝ) ^ (g + 1) = c * δ := by
  have hw_pos : (0 : ℝ) < w := Nat.cast_pos.mpr hw
  have hg_pos : (0 : ℝ) < (g : ℝ) + 1 := by positivity
  let L : ℝ := Real.log (w : ℝ) + Real.eulerMascheroniConstant - harmonic g
  have hχ_mul : cbpChi (w + k) k g δ c * L =
      Real.log (1 / (c * δ)) / (g + 1) + (g : ℝ) / (g + 1) + Real.log ((w : ℝ) / (g + 1)) := by
    rw [cbpChi_def, show ((w + k : ℕ) - k : ℝ) = w by push_cast; ring]
    exact div_mul_cancel₀ _ (log_add_gamma_sub_harmonic_pos hg).ne'
  rw [Real.rpow_def_of_pos hw_pos, show (g + 1 : ℝ) ^ (g + 1 : ℕ) =
      Real.exp (((g : ℝ) + 1) * Real.log ((g : ℝ) + 1)) by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hg_pos, mul_comm]; simp [Nat.cast_add],
    ← Real.exp_add, ← Real.exp_sub, show Real.log (w : ℝ) *
        ((g + 1 : ℝ) * (-(cbpChi (w + k) k g δ c) + 1)) +
        ((g + 1 : ℝ) * cbpChi (w + k) k g δ c * (harmonic g - Real.eulerMascheroniConstant) + g) -
        ((g : ℝ) + 1) * Real.log ((g : ℝ) + 1) =
      ((g : ℝ) + 1) * (Real.log ((w : ℝ) / (g + 1)) + (g : ℝ) / ((g : ℝ) + 1) -
        cbpChi (w + k) k g δ c * L) by
      dsimp [L]; rw [Real.log_div hw_pos.ne' hg_pos.ne']; field_simp [hg_pos.ne']; ring,
    hχ_mul, one_div, Real.log_inv,
    show ((g : ℝ) + 1) * (Real.log ((w : ℝ) / (g + 1)) + (g : ℝ) / ((g : ℝ) + 1) -
      (-Real.log (c * δ) / (g + 1) + (g : ℝ) / (g + 1) + Real.log ((w : ℝ) / (g + 1)))) =
      Real.log (c * δ) by field_simp [hg_pos.ne']; ring, Real.exp_log (mul_pos hc0 hδ0)]

/-- **Repaired Theorem 2** (`\label{thm:CBP_s_Bound}`): under `1 ≤ s`, `#K < #V`, `c ∈ (0, 1)`,
`δ ∈ (0, 1)`, and `0 ≤ ε < (1 - #K/#V)^s`, if `m ≥ cbpSufficientTestsRepaired #V #K s ε δ c`
then CBP fails with probability at most `δ`. -/
theorem cbp_pac_bound_repaired {m s : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] [DecidableEq V]
    (hs : 1 ≤ s) (K : Finset V) (hK : K.card < Fintype.card V)
    {ε δ c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε0 : 0 ≤ ε) (hε1 : ε < (1 - (K.card : ℝ) / Fintype.card V) ^ s)
    (hm : cbpSufficientTestsRepaired (Fintype.card V) K.card s ε δ c ≤ (m : ℝ)) :
    (cbpMatrixMeasure m s V).real
        {tau : Fin m → Fin s → V |
          ε < pacError (cbpRowMeasure s V)
            (cbpEstimate tau (testOutcomes m K (cbpTestMatrix tau))) K} ≤ δ := by
  let n := Fintype.card V; let k := K.card; let w := n - k; let g := gEpsCBP n k s ε
  have hw_pos_nat : 0 < w := by omega
  by_cases hg : w ≤ g
  · rw [show {tau : Fin m → Fin s → V | ε < pacError (cbpRowMeasure s V)
          (cbpEstimate tau (testOutcomes m K (cbpTestMatrix tau))) K} = ∅ by
        ext tau; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        rw [pacError_cbpRowMeasure_le_iff hs (subset_cbpEstimate K tau) hK hε0 hε1,
          cbpEstimate_eq_comaEstimate, ← hiddenNonDefectives_def]
        exact (hiddenNonDefectives_le K (cbpTestMatrix tau)).trans hg, measureReal_empty]
    exact hδ0.le
  · have hgw : g < w := lt_of_not_ge hg
    rw [show {tau : Fin m → Fin s → V | ε < pacError (cbpRowMeasure s V)
          (cbpEstimate tau (testOutcomes m K (cbpTestMatrix tau))) K} =
        {tau : Fin m → Fin s → V |
          g < (cbpEstimate tau (testOutcomes m K (cbpTestMatrix tau)) \ K).card} by
        ext tau; simp only [Set.mem_ofPred_eq]
        rw [← not_le, ← not_le,
          pacError_cbpRowMeasure_le_iff hs (subset_cbpEstimate K tau) hK hε0 hε1],
      cbp_hiddenNonDefectives_gt_prob_eq K hK hgw]
    let χ := cbpChi n k g δ c; let C := cbpCRepaired n k s g δ c; let η := cbpEta C
    let q : ℝ := cbpNegTestProb n k s
    have hq_pos : 0 < q := cbpNegTestProb_pos hK
    have hq_le : q ≤ 1 := cbpNegTestProb_le_one hK.le
    let qUnit : unitInterval := ⟨q, hq_pos.le, hq_le⟩
    have hw_real : (n - k : ℝ) = w := by dsimp [w, n, k]; rw [Nat.cast_sub hK.le]
    let A : ℝ := Real.log (1 / (c * δ)) / (g + 1) + (g : ℝ) / (g + 1) +
      Real.log ((w : ℝ) / (g + 1))
    have hA_pos : 0 < A := by
      have h1 : 0 < Real.log (1 / (c * δ)) :=
        Real.log_pos ((one_lt_div (mul_pos hc0 hδ0)).mpr (by nlinarith))
      have h2 : 0 ≤ Real.log ((w : ℝ) / (g + 1)) :=
        Real.log_nonneg ((one_le_div (by positivity)).mpr (by exact_mod_cast hgw))
      linarith [div_pos h1 (by positivity : (0 : ℝ) < g + 1),
        show (0 : ℝ) ≤ (g : ℝ) / (g + 1) by positivity]
    have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
    have hw_pos : (0 : ℝ) < w := by exact_mod_cast hw_pos_nat
    have hC_pos : 0 < C := by
      dsimp [C]; rw [cbpCRepaired_def, hw_real]
      exact div_pos (mul_pos two_pos
        (Real.log_pos ((one_lt_div (mul_pos (sub_pos.mpr hc1) hδ0)).mpr (by nlinarith))))
        (mul_pos (div_pos hw_pos hs_pos) hA_pos)
    have hη_pos : 0 < η := cbpEta_pos hC_pos
    have h1η_pos : 0 < 1 - η := sub_pos.mpr (cbpEta_lt_one hC_pos)
    let L : ℝ := Real.log (w : ℝ) + Real.eulerMascheroniConstant - harmonic g
    have hχL : χ * L = A := by
      dsimp [χ, L, A]; rw [cbpChi_def, hw_real]
      exact div_mul_cancel₀ _ (log_add_gamma_sub_harmonic_pos hgw).ne'
    have hm_mul : χ * (w : ℝ) * L ≤ (1 - η) * s * q * m := by
      have hm_eq : cbpSufficientTestsRepaired (Fintype.card V) K.card s ε δ c =
          (χ * (w : ℝ) * L) / ((1 - η) * s * q) := by
        rw [cbpSufficientTestsRepaired_def]; dsimp only [χ, C, η, g, L, q, n, k]
        rw [cbpNegTestProb_def, hw_real]; ring
      linarith [(div_le_iff₀ (mul_pos (mul_pos h1η_pos hs_pos) hq_pos)).mp (hm_eq ▸ hm)]
    let S_nd := {j : V // j ∉ K}
    have hS_nd_card : Fintype.card S_nd = w := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    have hS_nd_ne : Nonempty S_nd := by rw [← Fintype.card_pos_iff, hS_nd_card]; exact hw_pos_nat
    let binTerm : ℕ → ℝ := fun r ↦ (m.choose r : ℝ) * q ^ r * (1 - q) ^ (m - r)
    let term : ℕ → ℝ := fun r ↦ binTerm r * (uniformOnSampleMeasure (r * s) S_nd).real
      {ω : Fin (r * s) → S_nd | (Finset.univ.image ω).card < w - g}
    let small : Finset ℕ := (Finset.range (m + 1)).filter fun r ↦ (r : ℝ) ≤ (1 - η) * (q * m)
    let large : Finset ℕ := (Finset.range (m + 1)).filter fun r ↦ (1 - η) * (q * m) < (r : ℝ)
    have hbin_nn : ∀ r, 0 ≤ binTerm r := fun r ↦ mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq_pos.le r))
      (pow_nonneg (sub_nonneg.mpr hq_le) (m - r))
    have hsplit : ∑ r ∈ Finset.range (m + 1), term r =
        ∑ r ∈ small, term r + ∑ r ∈ large, term r := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1))
        (fun r ↦ (r : ℝ) ≤ (1 - η) * (q * m)) term]
      congr 1; exact Finset.sum_congr (by ext r; simp [large]) fun _ _ ↦ rfl
    have hsmall_le : ∑ r ∈ small, term r ≤ (1 - c) * δ := by
      let b : ℕ := Nat.floor ((1 - η) * (q * m))
      have hb_nn : 0 ≤ (1 - η) * (q * m) :=
        mul_nonneg h1η_pos.le (mul_nonneg hq_pos.le (Nat.cast_nonneg _))
      have hqm_ge : χ * (w : ℝ) * L / ((1 - η) * s) ≤ q * m := by
        rw [div_le_iff₀ (mul_pos h1η_pos hs_pos)]; linarith
      have hval :
          (χ * (w : ℝ) * L / ((1 - η) * s)) * η ^ 2 / 2 = Real.log (1 / ((1 - c) * δ)) := by
        rw [show (χ * (w : ℝ) * L / ((1 - η) * s)) * η ^ 2 / 2 =
            (η ^ 2 / (1 - η)) * ((w : ℝ) / s) * (χ * L) / 2 by
          field_simp [h1η_pos.ne', hs_pos.ne'], cbpEta_sq_div_one_sub hC_pos, hχL]
        dsimp [C]; rw [cbpCRepaired_def, hw_real]
        change (2 * Real.log (1 / ((1 - c) * δ))) / (((w : ℝ) / s) * A) *
            ((w : ℝ) / s) * A / 2 = Real.log (1 / ((1 - c) * δ))
        field_simp [(mul_pos (div_pos hw_pos hs_pos) hA_pos).ne']
      have hle_pos : -Real.log ((1 - c) * δ) ≤ q * m * η ^ 2 / 2 := by
        rw [← Real.log_inv, ← one_div, ← hval]
        linarith [mul_le_mul_of_nonneg_right hqm_ge (by positivity : 0 ≤ η ^ 2 / 2)]
      calc ∑ r ∈ small, term r
          ≤ ∑ r ∈ small, binTerm r :=
            Finset.sum_le_sum fun r _ ↦ mul_le_of_le_one_right (hbin_nn r) measureReal_le_one
        _ ≤ ∑ r ∈ Finset.range (b + 1), binTerm r :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ by
              rw [Finset.mem_filter] at hr; rw [Finset.mem_range, Nat.lt_succ_iff]
              exact (Nat.le_floor_iff hb_nn).mpr hr.2) fun r _ _ ↦ hbin_nn r
        _ = Bin(m, qUnit).real (Set.Iic b) := (binomial_real_Iic_eq_sum m b qUnit).symm
        _ ≤ Real.exp (Real.log ((1 - c) * δ)) :=
            ((measureReal_mono (fun _ hr ↦ (Nat.le_floor_iff hb_nn).mp (Set.mem_Iic.mp hr))
              (measure_ne_top _ _)).trans
              (binomial_real_le_one_sub_mul_le_exp m qUnit hη_pos.le)).trans
              (Real.exp_le_exp.mpr (by change -(q * (m : ℝ)) * η ^ 2 / 2 ≤ _; linarith))
        _ = (1 - c) * δ := Real.exp_log (mul_pos (sub_pos.mpr hc1) hδ0)
    have hlarge_le : ∑ r ∈ large, term r ≤ c * δ := by
      have htail_le : ∀ r ∈ large, (uniformOnSampleMeasure (r * s) S_nd).real
          {ω : Fin (r * s) → S_nd | (Finset.univ.image ω).card < w - g} ≤ c * δ := fun r hr ↦ by
        rw [Finset.mem_filter] at hr
        have hrs_ge : χ * (Fintype.card S_nd : ℝ) *
            (Real.log (Fintype.card S_nd) + Real.eulerMascheroniConstant - harmonic g) ≤
            ((r * s : ℕ) : ℝ) := by
          rw [hS_nd_card, Nat.cast_mul]
          exact hm_mul.trans (by nlinarith [mul_le_mul_of_nonneg_right hr.2.le hs_pos.le])
        have hrpow := uniformOnSampleMeasure_card_image_lt_le_rpow
          (S := S_nd) (by rw [hS_nd_card]; exact hgw) hrs_ge
        rw [hS_nd_card] at hrpow
        have htail := @cbp_tail_rpow_eq w k g δ c hw_pos_nat hgw hc0 hδ0
        rw [show w + k = n by omega] at htail
        exact hrpow.trans_eq htail
      calc ∑ r ∈ large, term r
          ≤ (∑ r ∈ large, binTerm r) * (c * δ) := by
            rw [Finset.sum_mul]
            exact Finset.sum_le_sum fun r hr ↦
              mul_le_mul_of_nonneg_left (htail_le r hr) (hbin_nn r)
        _ ≤ (∑ r ∈ Finset.range (m + 1), binTerm r) * (c * δ) :=
            mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) fun r _ _ ↦ hbin_nn r) (mul_nonneg hc0.le hδ0.le)
        _ = c * δ := by
            rw [show ∑ r ∈ Finset.range (m + 1), binTerm r = 1 by
              have h := add_pow q (1 - q) m; rw [add_sub_cancel, one_pow] at h
              exact (Finset.sum_congr rfl fun r _ ↦ by dsimp [binTerm]; ring).trans h.symm,
              one_mul]
    linarith [hsplit, hsmall_le, hlarge_le]

/-- Boundary case of Theorem 2 when `(1 - #K / #V) ^ s ≤ ε`: failure probability is `0 ≤ δ`. -/
theorem cbp_pac_bound_of_large_eps {m s : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] [DecidableEq V]
    (K : Finset V) (hK : K.card < Fintype.card V) {ε δ : ℝ} (hδ0 : 0 ≤ δ)
    (hε : (1 - (K.card : ℝ) / Fintype.card V) ^ s ≤ ε) :
    (cbpMatrixMeasure m s V).real
        {tau : Fin m → Fin s → V |
          ε < pacError (cbpRowMeasure s V)
            (cbpEstimate tau (testOutcomes m K (cbpTestMatrix tau))) K} ≤ δ := by
  rw [show {tau : Fin m → Fin s → V | ε < pacError (cbpRowMeasure s V)
        (cbpEstimate tau (testOutcomes m K (cbpTestMatrix tau))) K} = ∅ by
      ext tau; simpa using pacError_cbpRowMeasure_le_of_pow_le (subset_cbpEstimate K tau) hK hε,
    measureReal_empty]; exact hδ0

/-- Exact-recovery specialization of repaired Theorem 2 (`ε = 0`, `gEpsCBP = 0`). -/
theorem cbp_exact_recovery_bound {m s : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] [DecidableEq V]
    (hs : 1 ≤ s) (K : Finset V) (hK : K.card < Fintype.card V)
    {δ c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm : cbpSufficientTestsRepaired (Fintype.card V) K.card s 0 δ c ≤ (m : ℝ)) :
    (cbpMatrixMeasure m s V).real
        {tau : Fin m → Fin s → V |
          cbpEstimate tau (testOutcomes m K (cbpTestMatrix tau)) ≠ K} ≤ δ := by
  have hε1 : (0 : ℝ) < (1 - (K.card : ℝ) / Fintype.card V) ^ s :=
    pow_pos (by rw [sub_pos, div_lt_one (Nat.cast_pos.mpr Fintype.card_pos)]; exact_mod_cast hK) s
  rw [show {tau : Fin m → Fin s → V |
        cbpEstimate tau (testOutcomes m K (cbpTestMatrix tau)) ≠ K} =
      {tau : Fin m → Fin s → V | (0 : ℝ) < pacError (cbpRowMeasure s V)
        (cbpEstimate tau (testOutcomes m K (cbpTestMatrix tau))) K} by
    ext tau; simp only [Set.mem_ofPred_eq, ne_eq, ← not_le]
    rw [pacError_cbpRowMeasure_le_iff hs (subset_cbpEstimate K tau) hK le_rfl hε1,
      gEpsCBP_zero_eps, Nat.le_zero, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
    exact not_congr
      ⟨fun h ↦ h.subset, fun h ↦ Finset.Subset.antisymm h (subset_cbpEstimate K tau)⟩]
  exact cbp_pac_bound_repaired hs K hK hc0 hc1 hδ0 hδ1 le_rfl hε1 hm

end RepairedTheoremTwo

/-! ### 4. Corollary 1 (`cor:CBP_s_Bound_sStar`) and Order-Wise Analysis -/

section CorollaryAndOrderWise

/-- Optimal real-valued group test length `s* = 1 / log (n / (n - k))`
(`\label{cor:CBP_s_Bound_sStar}`). Note that `s*` is generally non-integer
(`exists_non_nat_cbpSStar`). -/
noncomputable def cbpSStar (n k : ℕ) : ℝ := 1 / Real.log ((n : ℝ) / (n - k : ℝ))

theorem cbpSStar_def (n k : ℕ) : cbpSStar n k = 1 / Real.log ((n : ℝ) / (n - k : ℝ)) := by rfl

theorem cbpSStar_pos {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) : 0 < cbpSStar n k := by
  have hkn' : (k : ℝ) < n := Nat.cast_lt.mpr hkn; have hk0' : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
  rw [cbpSStar_def]
  exact one_div_pos.mpr (Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith)))

/-- Exact identity `((n : ℝ) / (n - k : ℝ)) ^ cbpSStar n k = Real.exp 1`. -/
theorem rpow_cbpSStar {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    ((n : ℝ) / (n - k : ℝ)) ^ cbpSStar n k = Real.exp 1 := by
  have hkn' : (k : ℝ) < n := Nat.cast_lt.mpr hkn; have hk0' : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
  rw [cbpSStar_def, Real.rpow_def_of_pos (div_pos (by linarith) (by linarith)),
    mul_one_div_cancel (Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith))).ne']

/-- Exact identity `((n - k : ℝ) / n) ^ cbpSStar n k = Real.exp (-1)`. -/
theorem one_sub_div_rpow_cbpSStar {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    ((n - k : ℝ) / n) ^ cbpSStar n k = Real.exp (-1) := by
  have hkn' : (k : ℝ) < n := Nat.cast_lt.mpr hkn; have hk0' : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
  rw [show ((n - k : ℝ) / n) = ((n : ℝ) / (n - k : ℝ))⁻¹ from (inv_div _ _).symm,
    Real.inv_rpow (div_pos (by linarith) (by linarith)).le, rpow_cbpSStar hk0 hkn, Real.exp_neg]

/-- Algebraic dominance `(n - k : ℝ) / cbpSStar n k ≤ k` (`log (1 + x) ≤ x`). -/
theorem cbp_sStar_algebraic_dominance {n k : ℕ} (hkn : k < n) :
    (n - k : ℝ) / cbpSStar n k ≤ (k : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnk_pos : (0 : ℝ) < (n : ℝ) - k := sub_pos.mpr (by exact_mod_cast hkn)
  have hmul := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hn_pos hnk_pos)) hnk_pos.le
  rw [cbpSStar_def, div_div_eq_mul_div, div_one]
  linarith [show (n - k : ℝ) * ((n : ℝ) / (n - k : ℝ) - 1) = k by field_simp [hnk_pos.ne']; ring]

/-- Witness showing `cbpSStar n k` is generally non-integer (`2 < cbpSStar 3 1 < 3`). -/
theorem exists_non_nat_cbpSStar :
    ∃ n k : ℕ, 0 < k ∧ k < n ∧ ∀ s : ℕ, (s : ℝ) ≠ cbpSStar n k := by
  refine ⟨3, 1, by omega, by omega, fun s hs ↦ ?_⟩
  have hlog_pos : 0 < Real.log ((3 : ℝ) / 2) := Real.log_pos (by norm_num)
  have hl2 : (2 : ℝ) * Real.log ((3 : ℝ) / 2) < 1 := by
    have h := (Real.log_lt_log_iff (by norm_num) (Real.exp_pos 1)).mpr
      (by linarith [Real.exp_one_gt_d9] : ((3 : ℝ) / 2) ^ (2 : ℕ) < Real.exp 1)
    rwa [Real.log_pow, Real.log_exp] at h
  have hl3 : 1 < (3 : ℝ) * Real.log ((3 : ℝ) / 2) := by
    have h := (Real.log_lt_log_iff (Real.exp_pos 1) (by norm_num)).mpr
      (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < ((3 : ℝ) / 2) ^ (3 : ℕ))
    rwa [Real.log_pow, Real.log_exp] at h
  have hs_real : (s : ℝ) = 1 / Real.log ((3 : ℝ) / 2) := by rw [hs, cbpSStar_def]; norm_num
  have hs2 : 2 < s := by
    exact_mod_cast (by rw [hs_real, lt_one_div (by norm_num) hlog_pos]; linarith : (2 : ℝ) < s)
  have hs3 : s < 3 := by
    exact_mod_cast (by rw [hs_real, one_div_lt hlog_pos (by norm_num)]; linarith : (s : ℝ) < 3)
  omega

/-- Real-`s` extension of `cbpCRepaired` (for non-integer `s*`). -/
noncomputable def cbpCRepairedReal (n k g : ℕ) (s δ c : ℝ) : ℝ :=
  (2 * Real.log (1 / ((1 - c) * δ))) / (((n - k : ℝ) / s) *
    (Real.log (1 / (c * δ)) / (g + 1) + (g : ℝ) / (g + 1) + Real.log ((n - k : ℝ) / (g + 1))))

theorem cbpCRepairedReal_def (n k g : ℕ) (s δ c : ℝ) : cbpCRepairedReal n k g s δ c =
    (2 * Real.log (1 / ((1 - c) * δ))) / (((n - k : ℝ) / s) * (Real.log (1 / (c * δ)) / (g + 1) +
      (g : ℝ) / (g + 1) + Real.log ((n - k : ℝ) / (g + 1)))) := by rfl

/-- Real-`s` extension of `cbpSufficientTestsRepaired` (for Corollary 1 at `s = cbpSStar n k`). -/
noncomputable def cbpSufficientTestsReal (n k g : ℕ) (s δ c : ℝ) : ℝ :=
  let χ := cbpChi n k g δ c; let η := cbpEta (cbpCRepairedReal n k g s δ c)
  (χ * (n - k : ℝ)) / ((1 - η) * s * ((n - k : ℝ) / n) ^ s) *
    (Real.log (n - k : ℝ) + Real.eulerMascheroniConstant - harmonic g)

theorem cbpSufficientTestsReal_def (n k g : ℕ) (s δ c : ℝ) : cbpSufficientTestsReal n k g s δ c =
    let χ := cbpChi n k g δ c; let η := cbpEta (cbpCRepairedReal n k g s δ c)
    (χ * (n - k : ℝ)) / ((1 - η) * s * ((n - k : ℝ) / n) ^ s) *
      (Real.log (n - k : ℝ) + Real.eulerMascheroniConstant - harmonic g) := by rfl

theorem cbpSufficientTestsRepaired_eq_real (n k s : ℕ) (ε δ c : ℝ) :
    cbpSufficientTestsRepaired n k s ε δ c =
      cbpSufficientTestsReal n k (gEpsCBP n k s ε) s δ c := by
  simp only [cbpSufficientTestsRepaired_def, cbpSufficientTestsReal_def, cbpCRepaired_def,
    cbpCRepairedReal_def, Real.rpow_natCast]

private lemma div_one_sub_cbpEta_eq {B u : ℝ} (hB : 0 < B) (hu : 0 < u) :
    u / (1 - cbpEta (B / u)) = (2 * u + B + Real.sqrt (B ^ 2 + 4 * B * u)) / 2 := by
  rw [div_eq_mul_one_div, one_div_one_sub_cbpEta_eq (div_pos hB hu).le]
  have hsq : u * Real.sqrt ((B / u) ^ 2 + 4 * (B / u)) = Real.sqrt (B ^ 2 + 4 * B * u) := by
    conv_lhs => lhs; rw [← Real.sqrt_sq hu.le]
    rw [← Real.sqrt_mul (sq_nonneg u)]; congr 1; field_simp [hu.ne']
  rw [mul_div_assoc', mul_add, mul_add, mul_div_cancel₀ _ hu.ne', hsq]; ring

private lemma div_one_sub_cbpEta_mono {B u k : ℝ} (hB : 0 < B) (hu : 0 < u) (huk : u ≤ k) :
    u / (1 - cbpEta (B / u)) ≤ k / (1 - cbpEta (B / k)) := by
  rw [div_one_sub_cbpEta_eq hB hu, div_one_sub_cbpEta_eq hB (lt_of_lt_of_le hu huk)]
  linarith [Real.sqrt_le_sqrt (show B ^ 2 + 4 * B * u ≤ B ^ 2 + 4 * B * k by nlinarith)]

/-- **Corollary 1** (`\label{cor:CBP_s_Bound_sStar}`, `\label{eq:CBP_second_asymptotic_approx}`):
at `s = cbpSStar n k`, `cbpSufficientTestsReal` is bounded by the Corollary 1 expression and by
the repaired Section III-B2 upper bound (with factor `2` in `cbpCRepaired`). -/
theorem cbp_cor1_sStar_bound {n k g : ℕ} (hk0 : 0 < k) (hkn : k < n) (hg : g + 1 ≤ n - k)
    {δ c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    cbpSufficientTestsReal n k g (cbpSStar n k) δ c ≤
      (cbpChi n k g δ c * (k : ℝ)) /
          (1 - cbpEta (cbpCRepairedReal n k g (cbpSStar n k) δ c)) *
        ((n : ℝ) / (n - k : ℝ)) ^ cbpSStar n k *
        (Real.log (n - k : ℝ) + Real.eulerMascheroniConstant - harmonic g) ∧
    cbpSufficientTestsReal n k g (cbpSStar n k) δ c ≤
      2 * (k : ℝ) * Real.exp 1 *
          (Real.log ((n - k : ℝ) / (g + 1)) + (g : ℝ) / (g + 1) +
            Real.log (1 / (c * δ)) / (g + 1)) +
        2 * Real.exp 1 * Real.log (1 / ((1 - c) * δ)) := by
  let w := n - k
  have hw_real : (n - k : ℝ) = w := by rw [← Nat.cast_sub hkn.le]
  have hnk_pos : (0 : ℝ) < (n - k : ℝ) := hw_real ▸ (by exact_mod_cast (by omega : 0 < w))
  have hs_pos : 0 < cbpSStar n k := cbpSStar_pos hk0 hkn
  let A : ℝ := Real.log (1 / (c * δ)) / (g + 1) + (g : ℝ) / (g + 1) +
    Real.log ((n - k : ℝ) / (g + 1))
  have hA_pos : 0 < A := by
    have h1 : 0 < Real.log (1 / (c * δ)) :=
      Real.log_pos ((one_lt_div (mul_pos hc0 hδ0)).mpr (by nlinarith))
    have h2 : 0 ≤ Real.log ((n - k : ℝ) / (g + 1)) := hw_real ▸
      Real.log_nonneg ((one_le_div (by positivity)).mpr (by exact_mod_cast hg))
    linarith [div_pos h1 (by positivity : (0 : ℝ) < g + 1),
      show (0 : ℝ) ≤ (g : ℝ) / (g + 1) by positivity]
  let L : ℝ := Real.log (n - k : ℝ) + Real.eulerMascheroniConstant - harmonic g
  have hχL : cbpChi n k g δ c * L = A := by
    rw [cbpChi_def]
    exact div_mul_cancel₀ _ (by dsimp [L]; rw [hw_real]; exact (log_add_gamma_sub_harmonic_pos
      (by omega)).ne')
  have hdom : (n - k : ℝ) / cbpSStar n k ≤ k := cbp_sStar_algebraic_dominance hkn
  have hu_pos : 0 < (n - k : ℝ) / cbpSStar n k := div_pos hnk_pos hs_pos
  let u := (n - k : ℝ) / cbpSStar n k; let B := 2 * Real.log (1 / ((1 - c) * δ)) / A
  have hB_pos : 0 < B := div_pos (mul_pos two_pos
    (Real.log_pos ((one_lt_div (mul_pos (sub_pos.mpr hc1) hδ0)).mpr (by nlinarith)))) hA_pos
  have hC_eq : cbpCRepairedReal n k g (cbpSStar n k) δ c = B / u := by
    dsimp [cbpCRepairedReal, B, u, A]; field_simp [hu_pos.ne', hA_pos.ne']
  have h1η_pos : 0 < 1 - cbpEta (B / u) := sub_pos.mpr (cbpEta_lt_one (div_pos hB_pos hu_pos))
  have hrew : cbpSufficientTestsReal n k g (cbpSStar n k) δ c =
      Real.exp 1 * A * (u / (1 - cbpEta (B / u))) := by
    dsimp [cbpSufficientTestsReal]; rw [hC_eq]
    calc (cbpChi n k g δ c * (n - k : ℝ)) /
          ((1 - cbpEta (B / u)) * cbpSStar n k * ((n - k : ℝ) / n) ^ cbpSStar n k) * L
        = Real.exp 1 * (cbpChi n k g δ c * L) * (u / (1 - cbpEta (B / u))) := by
          rw [one_sub_div_rpow_cbpSStar hk0 hkn, Real.exp_neg]
          dsimp [u]; field_simp [h1η_pos.ne', hs_pos.ne']
      _ = Real.exp 1 * A * (u / (1 - cbpEta (B / u))) := by rw [hχL]
  have heA_nn : 0 ≤ Real.exp 1 * A := (mul_pos (Real.exp_pos 1) hA_pos).le
  refine ⟨?_, ?_⟩
  · rw [hrew, show (cbpChi n k g δ c * (k : ℝ)) /
        (1 - cbpEta (cbpCRepairedReal n k g (cbpSStar n k) δ c)) *
        ((n : ℝ) / (n - k : ℝ)) ^ cbpSStar n k * L =
        Real.exp 1 * A * ((k : ℝ) / (1 - cbpEta (B / u))) by
      rw [rpow_cbpSStar hk0 hkn, hC_eq]; field_simp [h1η_pos.ne']; exact hχL]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdom h1η_pos.le) heA_nn
  · calc cbpSufficientTestsReal n k g (cbpSStar n k) δ c
        = Real.exp 1 * A * (u / (1 - cbpEta (B / u))) := hrew
      _ ≤ Real.exp 1 * A * ((k : ℝ) / (1 - cbpEta (B / k))) :=
          mul_le_mul_of_nonneg_left (div_one_sub_cbpEta_mono hB_pos hu_pos hdom) heA_nn
      _ ≤ Real.exp 1 * A * ((k : ℝ) * (2 + B / k)) := mul_le_mul_of_nonneg_left (by
          rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left
            (one_div_one_sub_cbpEta_le (div_pos hB_pos (Nat.cast_pos.mpr hk0)))
            (Nat.cast_nonneg k)) heA_nn
      _ = _ := by
          rw [show Real.log ((n - k : ℝ) / (g + 1)) + (g : ℝ) / (g + 1) +
            Real.log (1 / (c * δ)) / (g + 1) = A by dsimp [A]; ring]
          dsimp [B]; field_simp [(by positivity : (k : ℝ) ≠ 0), hA_pos.ne']

/-- Repaired Section III-B2 order-wise upper bound (`\label{eq:CBP_third_asymptotic_approx}`)
at `s = cbpSStar n k` and `c = 1 / 2`. -/
theorem cbp_orderwise_approx_bound {n k g : ℕ} (hk0 : 0 < k) (hkn : k < n) (hg : g + 1 ≤ n - k)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    cbpSufficientTestsReal n k g (cbpSStar n k) δ (1 / 2) ≤
      2 * (k : ℝ) * Real.exp 1 *
        (Real.log ((n : ℝ) / (g + 1)) + 1 +
          Real.log (2 / δ) * (1 / (g + 1) + Real.exp 1 / (2 * (k : ℝ)))) := by
  have hcor :=
    (cbp_cor1_sStar_bound hk0 hkn hg (c := 1 / 2) (by norm_num) (by norm_num) hδ0 hδ1).2
  have hlog_le : Real.log ((n - k : ℝ) / (g + 1)) ≤ Real.log ((n : ℝ) / (g + 1)) :=
    Real.log_le_log (div_pos (sub_pos.mpr (by exact_mod_cast hkn)) (by positivity))
      (div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity))
  have hg_le : (g : ℝ) / (g + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have he_mul : 2 * Real.exp 1 * Real.log (2 / δ) ≤
      2 * (k : ℝ) * Real.exp 1 * (Real.log (2 / δ) * (Real.exp 1 / (2 * k))) := by
    rw [show 2 * (k : ℝ) * Real.exp 1 * (Real.log (2 / δ) * (Real.exp 1 / (2 * k))) =
      (Real.exp 1 * Real.exp 1) * Real.log (2 / δ) by field_simp [(by positivity : (k : ℝ) ≠ 0)]]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right Real.exp_one_gt_two.le
      (Real.exp_pos 1).le) (Real.log_nonneg ((one_le_div hδ0).mpr (by linarith)))
  rw [show 1 / ((1 / 2 : ℝ) * δ) = 2 / δ by ring,
    show 1 / ((1 - 1 / 2 : ℝ) * δ) = 2 / δ by ring] at hcor
  have hbr : Real.log ((n - k : ℝ) / (g + 1)) + (g : ℝ) / (g + 1) + Real.log (2 / δ) / (g + 1) ≤
      Real.log ((n : ℝ) / (g + 1)) + 1 + Real.log (2 / δ) * (1 / (g + 1)) := by
    linarith only [hlog_le, hg_le, div_eq_mul_one_div (Real.log (2 / δ)) ((g : ℝ) + 1)]
  exact (hcor.trans (add_le_add (mul_le_mul_of_nonneg_left hbr (by positivity)) he_mul)).trans_eq
    (by ring)

end CorollaryAndOrderWise

/-! ### 5. Counterexamples to Original Lemma 3 and Original Theorem 2 -/

section Counterexamples

/-- **Counterexample to original Lemma 3(a)** (`lem:CCP_Lemma`): on `Fin 2` (`w = 2, g = 0`),
the exact expected stopping time is `3`, strictly greater than `2 * (log 2 + γ - H_0)`. -/
theorem counterexample_ccp_lemma_part_a :
    (2 : ℝ) * (Real.log 2 + Real.eulerMascheroniConstant - harmonic 0) <
        ∫ ω, (ENat.toENNReal (partialCoverDraws (S := Fin 2) 2 ω)).toReal
          ∂uniformOnSeqMeasure (Fin 2) ∧
      ∫ ω, (ENat.toENNReal (partialCoverDraws (S := Fin 2) 2 ω)).toReal
          ∂uniformOnSeqMeasure (Fin 2) = 3 := by
  have hw := exists_partialCouponCollector_nontrivial_witness; dsimp only at hw
  refine ⟨by rw [harmonic_zero, Rat.cast_zero, sub_zero]; exact hw.2.1, ?_⟩
  rw [integral_toReal_partialCoverDraws (S := Fin 2) (m := 2) (by simp)]; norm_num [harmonic_succ]

/-- **Counterexample to original Lemma 3(b)** (`lem:CCP_Lemma`): on `Fin 2` (`w = 2, g = 0`)
at `χ = 59 / 50 > 1`, the real-threshold tail probability equals `1 / 2` and strictly exceeds the
claimed upper bound. -/
theorem counterexample_ccp_lemma_part_b :
    let χ : ℝ := 59 / 50
    let T : ℝ := χ * (Fintype.card (Fin 2) : ℝ) *
      (Real.log (Fintype.card (Fin 2)) + Real.eulerMascheroniConstant - harmonic 0)
    1 < χ ∧
      (uniformOnSeqMeasure (Fin 2)).real
          {ω : ℕ → Fin 2 | ENNReal.ofReal T < ENat.toENNReal (partialCoverDraws 2 ω)} = 1 / 2 ∧
      (Fintype.card (Fin 2) : ℝ) ^ ((0 + 1 : ℝ) * (-χ + 1)) *
          Real.exp ((0 + 1 : ℝ) * χ * (harmonic 0 - Real.eulerMascheroniConstant) + 0) /
            (0 + 1 : ℝ) ^ (0 + 1) <
        (uniformOnSeqMeasure (Fin 2)).real
          {ω : ℕ → Fin 2 | ENNReal.ofReal T < ENat.toENNReal (partialCoverDraws 2 ω)} := by
  dsimp only; have hgap := exists_partialCouponCollector_floor_tail_gap; dsimp only at hgap
  refine ⟨hgap.1, ?_, hgap.2.2.2.2.2.2⟩
  rw [show {ω : ℕ → Fin 2 | ENNReal.ofReal ((59 / 50 : ℝ) * (Fintype.card (Fin 2) : ℝ) *
        (Real.log (Fintype.card (Fin 2)) + Real.eulerMascheroniConstant - harmonic 0)) <
          ENat.toENNReal (partialCoverDraws 2 ω)} =
      {ω : ℕ → Fin 2 | ((2 : ℕ) : WithTop ℕ) < partialCoverDraws 2 ω} by
    ext ω; simp only [Set.mem_ofPred_eq]
    cases h : partialCoverDraws 2 ω with
    | top =>
      change ENNReal.ofReal _ < ENat.toENNReal (⊤ : ℕ∞) ↔ ((2 : ℕ) : ℕ∞) < (⊤ : ℕ∞)
      rw [ENat.toENNReal_top]
      exact ⟨fun _ ↦ WithTop.coe_lt_top 2, fun _ ↦ ENNReal.ofReal_lt_top⟩
    | coe j =>
      change ENNReal.ofReal _ < ENat.toENNReal (j : ENat) ↔ ((2 : ℕ) : ENat) < (j : ENat)
      rw [ENat.toENNReal_coe, Nat.cast_lt]
      refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
      · by_contra! hj2; rw [← ENNReal.ofReal_natCast j] at hj
        exact not_le_of_gt hj (ENNReal.ofReal_le_ofReal
          ((by exact_mod_cast hj2 : (j : ℝ) ≤ 2).trans hgap.2.2.1.le))
      · rw [← ENNReal.ofReal_natCast j,
          ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast (by omega : 0 < j))]
        exact hgap.2.2.2.1.trans_le (by exact_mod_cast hj : (3 : ℝ) ≤ j),
    uniformOnSeqMeasure_coe_lt_partialCoverDraws 2 2,
    uniformOnSampleMeasure_fin2_card_image_lt_two (by omega)]
  norm_num

/-- Original parameter `C` from Theorem 2 (`\label{eq:CBP_CCP_C_Definition}`), missing the
factor `2` in the numerator. -/
noncomputable def cbpCOriginal (n k s g : ℕ) (δ c : ℝ) : ℝ :=
  Real.log (1 / ((1 - c) * δ)) / (((n - k : ℝ) / s) *
    (Real.log (1 / (c * δ)) / (g + 1) + (g : ℝ) / (g + 1) + Real.log ((n - k : ℝ) / (g + 1))))

theorem cbpCOriginal_def (n k s g : ℕ) (δ c : ℝ) : cbpCOriginal n k s g δ c =
    Real.log (1 / ((1 - c) * δ)) / (((n - k : ℝ) / s) * (Real.log (1 / (c * δ)) / (g + 1) +
      (g : ℝ) / (g + 1) + Real.log ((n - k : ℝ) / (g + 1)))) := by rfl

/-- Original sufficient number of tests `m_S` from Theorem 2 (`\label{eq:CBP_s_Bound}`), using
`cbpCOriginal` (without factor `2`). -/
noncomputable def cbpSufficientTestsOriginal (n k s : ℕ) (ε δ c : ℝ) : ℝ :=
  let g := gEpsCBP n k s ε; let χ := cbpChi n k g δ c
  let η := cbpEta (cbpCOriginal n k s g δ c)
  (χ * (n - k : ℝ)) / ((1 - η) * s * ((n - k : ℝ) / n) ^ s) *
    (Real.log (n - k : ℝ) + Real.eulerMascheroniConstant - harmonic g)

theorem cbpSufficientTestsOriginal_def (n k s : ℕ) (ε δ c : ℝ) :
    cbpSufficientTestsOriginal n k s ε δ c =
      let g := gEpsCBP n k s ε; let χ := cbpChi n k g δ c
      let η := cbpEta (cbpCOriginal n k s g δ c)
      (χ * (n - k : ℝ)) / ((1 - η) * s * ((n - k : ℝ) / n) ^ s) *
        (Real.log (n - k : ℝ) + Real.eulerMascheroniConstant - harmonic g) := by rfl

private lemma log_one_sub_ge_neg_div {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    -x - x ^ 2 / (2 * (1 - x)) ≤ Real.log (1 - x) := by
  let φ : ℝ → ℝ := fun t ↦ Real.log (1 - t) + t + t ^ 2 / (2 * (1 - t))
  have hcont : ContinuousOn φ (Set.Icc 0 x) :=
    ((((continuousOn_const.sub continuousOn_id).log fun t ht ↦ by dsimp; linarith [ht.2]).add
      continuousOn_id).add ((continuousOn_pow 2).div
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)) fun t ht ↦ by
        dsimp; exact mul_ne_zero two_ne_zero (sub_ne_zero.mpr (by linarith [ht.2]))))
  have hderiv : ∀ t ∈ interior (Set.Icc 0 x),
      HasDerivWithinAt φ (t ^ 2 / (2 * (1 - t) ^ 2)) (interior (Set.Icc 0 x)) t := fun t ht ↦ by
    have h1t : 1 - t ≠ 0 := by linarith [(interior_subset ht).2]
    refine (((((hasDerivAt_id' t).const_sub (1 : ℝ)).log h1t).fun_add
      (hasDerivAt_id' t)).fun_add ((hasDerivAt_pow 2 t).div
      (((hasDerivAt_id' t).const_sub (1 : ℝ)).const_mul 2)
      (mul_ne_zero two_ne_zero h1t))).hasDerivWithinAt.congr_deriv ?_
    rw [show (2 : ℕ) - 1 = 1 by rfl, pow_one, Nat.cast_ofNat]; field_simp [h1t]; ring
  have h0 := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x) hcont hderiv
    (fun _ _ ↦ by positivity) ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  rw [show φ 0 = 0 by simp [φ]] at h0; dsimp [φ] at h0; linarith

private lemma log_one_sub_le_neg_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.log (1 - x) ≤ -x - x ^ 2 / 2 := by
  let ψ : ℝ → ℝ := fun t ↦ -t - t ^ 2 / 2 - Real.log (1 - t)
  have hcont : ContinuousOn ψ (Set.Icc 0 x) :=
    ((continuousOn_id.neg.sub ((continuousOn_pow 2).div_const 2)).sub
      ((continuousOn_const.sub continuousOn_id).log fun t ht ↦ by dsimp; linarith [ht.2]))
  have hderiv : ∀ t ∈ interior (Set.Icc 0 x),
      HasDerivWithinAt ψ (t ^ 2 / (1 - t)) (interior (Set.Icc 0 x)) t := fun t ht ↦ by
    have h1t : 1 - t ≠ 0 := by linarith [(interior_subset ht).2]
    refine (((hasDerivAt_id' t).neg.fun_sub ((hasDerivAt_pow 2 t).div_const 2)).fun_sub
      (((hasDerivAt_id' t).const_sub (1 : ℝ)).log h1t)).hasDerivWithinAt.congr_deriv ?_
    rw [show (2 : ℕ) - 1 = 1 by rfl, pow_one, Nat.cast_ofNat]; field_simp [h1t]; ring
  have h0 := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x) hcont hderiv
    (fun t ht ↦ div_nonneg (sq_nonneg t) (by linarith [(interior_subset ht).2]))
    ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  rw [show ψ 0 = 0 by simp [ψ]] at h0; dsimp [ψ] at h0; linarith

private noncomputable def expTaylor (n : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), t ^ i / (i.factorial : ℝ)

private lemma hasDerivAt_expTaylor (n : ℕ) (t : ℝ) :
    HasDerivAt (expTaylor (n + 1)) (expTaylor n t) t := by
  have hsum : HasDerivAt (fun x : ℝ ↦ ∑ i ∈ Finset.range (n + 1),
      x ^ (i + 1) / ((i + 1).factorial : ℝ))
      (∑ i ∈ Finset.range (n + 1), ((i + 1 : ℕ) : ℝ) * t ^ i / ((i + 1).factorial : ℝ)) t :=
    HasDerivAt.fun_sum fun i _ ↦ by
      simpa [Nat.add_sub_cancel] using
        (hasDerivAt_pow (i + 1) t).div_const ((i + 1).factorial : ℝ)
  convert hsum.const_add (1 : ℝ) using 1
  · ext x; dsimp [expTaylor]; rw [Finset.sum_range_succ']; simp [pow_zero, add_comm]
  · dsimp [expTaylor]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [(by positivity : (i : ℝ) + 1 ≠ 0)]

private lemma expTaylor_alternating :
    ∀ (n : ℕ) {t : ℝ}, t ≤ 0 → 0 ≤ (-1 : ℝ) ^ n * (expTaylor n t - Real.exp t)
  | 0, t, ht => by simp [expTaylor]; linarith [Real.exp_le_one_iff.mpr ht]
  | n + 1, t, ht => by
    let f : ℝ → ℝ := fun x ↦ (-1 : ℝ) ^ (n + 1) * (expTaylor (n + 1) x - Real.exp x)
    have hanti : AntitoneOn f (Set.Iic 0) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic 0)
      (by dsimp [f, expTaylor]; fun_prop : Continuous f).continuousOn
      (fun x _ ↦ (((hasDerivAt_expTaylor n x).fun_sub (Real.hasDerivAt_exp x)).const_mul
        ((-1 : ℝ) ^ (n + 1))).hasDerivWithinAt) fun x hx ↦ by
      have hIH := expTaylor_alternating n (interior_subset hx)
      rw [show (-1 : ℝ) ^ (n + 1) * (expTaylor n x - Real.exp x) =
        -((-1 : ℝ) ^ n * (expTaylor n x - Real.exp x)) by rw [pow_succ]; ring]; linarith
    exact (show f 0 = 0 by dsimp [f, expTaylor]; rw [Finset.sum_range_succ']; simp) ▸
      hanti ht le_rfl ht

private lemma exp_taylor_sandwich {y1 y2 a b : ℝ} (eLo eHi c1 c2 : ℝ) {k n1 n2 : ℕ}
    (hlo : a ≤ y1) (hhi : y2 ≤ b) (ha : a + k ≤ 0) (hb : b + k ≤ 0)
    (hn1 : (-1 : ℝ) ^ n1 = -1) (hn2 : (-1 : ℝ) ^ n2 = 1)
    (he1 : eLo ≤ Real.exp (-1)) (he2 : Real.exp (-1) ≤ eHi) (heLo : 0 < eLo)
    (hc1_nn : 0 ≤ c1) (hc1 : c1 ≤ eLo ^ k * expTaylor n1 (a + k))
    (hc2 : eHi ^ k * expTaylor n2 (b + k) ≤ c2) : c1 ≤ Real.exp y1 ∧ Real.exp y2 ≤ c2 := by
  have hk_nn := pow_nonneg (Real.exp_pos (-1)).le k
  have h1 := expTaylor_alternating n1 ha; rw [hn1] at h1
  have h2 := expTaylor_alternating n2 hb; rw [hn2] at h2
  have hexp : ∀ z : ℝ, Real.exp z = (Real.exp (-1)) ^ k * Real.exp (z + k) := fun z ↦ by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have hlo' : (Real.exp (-1)) ^ k * expTaylor n1 (a + k) ≤ Real.exp y1 := hexp y1 ▸
    mul_le_mul_of_nonneg_left ((by linarith only [h1] : expTaylor n1 (a + k) ≤
      Real.exp (a + k)).trans (Real.exp_le_exp.mpr (by linarith only [hlo]))) hk_nn
  have hhi' : Real.exp y2 ≤ (Real.exp (-1)) ^ k * expTaylor n2 (b + k) := hexp y2 ▸
    mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr (by linarith only [hhi])).trans
      (by linarith only [h2] : Real.exp (b + k) ≤ expTaylor n2 (b + k))) hk_nn
  have ht1 := nonneg_of_mul_nonneg_right (hc1_nn.trans hc1) (pow_pos heLo k)
  have ht2 := nonneg_of_mul_nonneg_right
    ((Real.exp_pos y2).le.trans hhi') (pow_pos (Real.exp_pos _) _)
  exact ⟨hc1.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ heLo.le he1 k) ht1).trans hlo'),
    (hhi'.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.exp_pos _).le he2 k) ht2)).trans hc2⟩

private lemma binomial_pmf_ge_one_div_mul_exp_kl {m r : ℕ} {q : ℝ}
    (hr0 : 0 < r) (hrm : r < m) (hq0 : 0 < q) (hq1 : q < 1) :
    1 / ((m : ℝ) + 1) * Real.exp ((r : ℝ) * Real.log (q / ((r : ℝ) / m)) +
        ((m - r : ℕ) : ℝ) * Real.log ((1 - q) / (((m - r : ℕ) : ℝ) / m))) ≤
      (m.choose r : ℝ) * q ^ r * (1 - q) ^ (m - r) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hr0.trans hrm
  let p : ℝ := (r : ℝ) / m
  have hp0 : 0 < p := div_pos (by exact_mod_cast hr0) hm_pos
  have h1p0 : 0 < 1 - p := sub_pos.mpr ((div_lt_one hm_pos).mpr (by exact_mod_cast hrm))
  let T : ℕ → ℝ := fun j ↦ (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j)
  have hstep : ∀ j < m,
      ((j + 1 : ℕ) : ℝ) * (1 - p) * (T (j + 1) - T j) = ((r : ℝ) - j - 1 + p) * T j := by
    intro j hj
    have hch : (m.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
        (m.choose j : ℝ) * ((m - j : ℕ) : ℝ) := by exact_mod_cast Nat.choose_succ_right_eq m j
    have hdiff : ((m - j : ℕ) : ℝ) * p - ((j + 1 : ℕ) : ℝ) * (1 - p) = (r : ℝ) - j - 1 + p := by
      rw [Nat.cast_sub hj.le]; dsimp [p]; field_simp [hm_pos.ne']; push_cast; ring
    dsimp only [T]; rw [mul_sub, pow_succ p j, show m - j = m - (j + 1) + 1 by omega, pow_succ,
      show ((j + 1 : ℕ) : ℝ) * (1 - p) * ((m.choose (j + 1) : ℝ) * (p ^ j * p) *
          (1 - p) ^ (m - (j + 1))) = ((m.choose j : ℝ) * ((m - j : ℕ) : ℝ)) * p ^ j * p *
          (1 - p) ^ (m - (j + 1)) * (1 - p) by rw [← hch]; ring, ← hdiff]; ring
  have hTnn : ∀ j, 0 ≤ T j := fun j ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0.le j)) (pow_nonneg h1p0.le (m - j))
  have hincr : ∀ j < r, T j ≤ T (j + 1) := fun j hj ↦ by
    have : (j : ℝ) + 1 ≤ r := by exact_mod_cast hj
    linarith [nonneg_of_mul_nonneg_right ((hstep j (hj.trans hrm)).symm ▸
      mul_nonneg (by linarith : 0 ≤ (r : ℝ) - j - 1 + p) (hTnn j)) (mul_pos (by positivity) h1p0)]
  have hdecr : ∀ j, r ≤ j → j < m → T (j + 1) ≤ T j := fun j hrj hjm ↦ by
    have : (r : ℝ) ≤ j := by exact_mod_cast hrj
    linarith [nonpos_of_mul_nonpos_right ((hstep j hjm).symm ▸
      mul_nonpos_of_nonpos_of_nonneg (by linarith : (r : ℝ) - j - 1 + p ≤ 0) (hTnn j))
      (mul_pos (by positivity) h1p0)]
  have hup : ∀ d j, j + d = r → T j ≤ T r := fun d ↦ by
    induction d with
    | zero => intro j h; rw [Nat.add_zero] at h; rw [h]
    | succ d ih => intro j h; exact (hincr j (by omega)).trans (ih (j + 1) (by omega))
  have hdn : ∀ j, r ≤ j → j ≤ m → T j ≤ T r := fun j hrj ↦ by
    induction hrj with
    | refl => intro _; exact le_rfl
    | @step k hk ih => intro hkm; exact (hdecr k hk hkm).trans (ih (by omega))
  have hTr_lb : 1 / ((m : ℝ) + 1) ≤ T r := by
    have hsum : ∑ j ∈ Finset.range (m + 1), T j = 1 := by
      have h := add_pow p (1 - p) m; rw [add_sub_cancel, one_pow] at h
      exact (Finset.sum_congr rfl fun j _ ↦ by dsimp only [T]; ring).trans h.symm
    rw [div_le_iff₀' (by positivity)]
    exact hsum.symm.trans_le ((Finset.sum_le_sum fun j hj ↦
      (le_total j r).elim (fun h ↦ hup (r - j) j (by omega))
        (fun h ↦ hdn j h (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring))
  rw [show ((m - r : ℕ) : ℝ) / m = 1 - p by
      rw [Nat.cast_sub hrm.le]; dsimp [p]; field_simp [hm_pos.ne'],
    Real.exp_add, ← Real.log_pow, ← Real.log_pow, Real.exp_log (pow_pos (div_pos hq0 hp0) r),
    Real.exp_log (pow_pos (div_pos (sub_pos.mpr hq1) h1p0) (m - r))]
  refine (mul_le_mul_of_nonneg_right hTr_lb (by positivity)).trans_eq ?_
  dsimp only [T]; rw [div_pow q p r, div_pow (1 - q) (1 - p) (m - r)]
  field_simp [hp0.ne', h1p0.ne']

private lemma ce_log_ten_bounds :
    (2.3025850 : ℝ) < Real.log 10 ∧ Real.log 10 < (2.3025851 : ℝ) := by
  constructor <;> linarith only [Real.log_ten_eq, Real.log_two_gt_d9, Real.log_two_lt_d9,
    Real.log_five_gt_d9, Real.log_five_lt_d9]

private lemma ce_log_201_bounds :
    (5.30329 : ℝ) < Real.log 201 ∧ Real.log 201 < (5.30331 : ℝ) := by
  have h1 := log_one_sub_le_neg_half (x := (1 : ℝ) / 201) (by norm_num) (by norm_num)
  have h2 := log_one_sub_ge_neg_div (x := (1 : ℝ) / 201) (by norm_num) (by norm_num)
  have hlog := congrArg Real.log (show (201 : ℝ) * (1 - 1 / 201 : ℝ) = 2 ^ 3 * 5 ^ 2 by norm_num)
  rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow, Real.log_pow] at hlog
  constructor <;> linarith only [h1, h2, hlog, Real.log_two_gt_d9, Real.log_two_lt_d9,
    Real.log_five_gt_d9, Real.log_five_lt_d9]

private lemma ce_q_bounds :
    let q : ℝ := ((10000000 : ℝ) / 10000081) ^ (661204 : ℕ)
    (0.00472101 : ℝ) ≤ q ∧ q ≤ (0.00472103 : ℝ) ∧
      (-5.355731 : ℝ) ≤ Real.log q ∧ Real.log q ≤ (-5.355730 : ℝ) := by
  intro q
  have hlq_eq : Real.log q = (661204 : ℝ) * Real.log (1 - (81 : ℝ) / 10000081) := by
    dsimp [q]; rw [Real.log_pow]; congr 1; norm_num
  have hlq_lo : (-5.355731 : ℝ) ≤ Real.log q := by
    rw [hlq_eq]; exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left
      (log_one_sub_ge_neg_div (x := (81 : ℝ) / 10000081) (by norm_num) (by norm_num))
      (by norm_num))
  have hlq_hi : Real.log q ≤ (-5.355730 : ℝ) := by
    rw [hlq_eq]; exact le_trans (mul_le_mul_of_nonneg_left
      (log_one_sub_le_neg_half (x := (81 : ℝ) / 10000081) (by norm_num) (by norm_num))
      (by norm_num)) (by norm_num)
  have htb := exp_taylor_sandwich 0.36787944 0.36787945 0.00472101 0.00472103
    (k := 5) (n1 := 7) (n2 := 6) hlq_lo hlq_hi (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by linarith only [Real.exp_neg_one_gt_d9])
    (by linarith only [Real.exp_neg_one_lt_d9]) (by norm_num) (by norm_num)
    (by dsimp [expTaylor]; norm_num [Finset.sum_range_succ, Nat.factorial])
    (by dsimp [expTaylor]; norm_num [Finset.sum_range_succ, Nat.factorial])
  rw [Real.exp_log (pow_pos (by norm_num) _)] at htb; exact ⟨htb.1, htb.2, hlq_lo, hlq_hi⟩

private lemma ce_exp_neg_10_5_bounds :
    (250 : ℝ) / 10000000 ≤ Real.exp (-10.514) ∧ Real.exp (-10.5) ≤ (300 : ℝ) / 10000000 :=
  exp_taylor_sandwich 0.367 0.368 ((250 : ℝ) / 10000000) ((300 : ℝ) / 10000000)
    (y1 := -10.514) (y2 := -10.5) (k := 10) (n1 := 3) (n2 := 4) le_rfl le_rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by linarith only [Real.exp_neg_one_gt_d9])
    (by linarith only [Real.exp_neg_one_lt_d9]) (by norm_num) (by norm_num)
    (by dsimp [expTaylor]; norm_num [Finset.sum_range_succ, Nat.factorial])
    (by dsimp [expTaylor]; norm_num [Finset.sum_range_succ, Nat.factorial])

private lemma ce_mu_miss_bounds :
    let μ : ℝ := (10000000 : ℝ) * (1 - 1 / (10000000 : ℝ)) ^ (159 * 661204 : ℕ)
    (250 : ℝ) ≤ μ ∧ μ ≤ (300 : ℝ) := by
  intro μ
  have hlog_eq : Real.log ((1 - 1 / (10000000 : ℝ)) ^ (159 * 661204 : ℕ)) =
      (105131436 : ℝ) * Real.log (1 - 1 / (10000000 : ℝ)) := by
    rw [Real.log_pow, show ((159 * 661204 : ℕ) : ℝ) = 105131436 by norm_num]
  have hl_lo : (-10.514 : ℝ) ≤ Real.log ((1 - 1 / (10000000 : ℝ)) ^ (159 * 661204 : ℕ)) := by
    rw [hlog_eq]
    exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left
      (log_one_sub_ge_neg_div (x := 1 / (10000000 : ℝ)) (by norm_num) (by norm_num))
      (by norm_num))
  have hl_hi : Real.log ((1 - 1 / (10000000 : ℝ)) ^ (159 * 661204 : ℕ)) ≤ (-10.5 : ℝ) := by
    rw [hlog_eq]; exact le_trans (mul_le_mul_of_nonneg_left
      (log_one_sub_le_neg_half (x := 1 / (10000000 : ℝ)) (by norm_num) (by norm_num))
      (by norm_num)) (by norm_num)
  have hp1 := ce_exp_neg_10_5_bounds.1.trans (Real.exp_le_exp.mpr hl_lo)
  have hp2 := (Real.exp_le_exp.mpr hl_hi).trans ce_exp_neg_10_5_bounds.2
  rw [Real.exp_log (pow_pos (by norm_num) _)] at hp1 hp2
  dsimp [μ]; exact ⟨(div_le_iff₀' (by norm_num)).mp hp1, (le_div_iff₀' (by norm_num)).mp hp2⟩

private lemma gEpsCBP_formula {n k s : ℕ} (hs : 1 ≤ s) (hk : k < n) {r : ℝ}
    (hr1 : r ≤ (n - k : ℝ)) :
    gEpsCBP n k s ((1 - (k : ℝ) / n) ^ s * (1 - (1 - r / (n - k : ℝ)) ^ s)) = Nat.floor r := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnk_pos : (0 : ℝ) < n - k := sub_pos.mpr (by exact_mod_cast hk)
  have hq_ne : (1 - (k : ℝ) / n) ^ s ≠ 0 :=
    (pow_pos (by rw [sub_pos, div_lt_one hn_pos]; exact_mod_cast hk) s).ne'
  have hy0 : 0 ≤ 1 - r / (n - k : ℝ) := sub_nonneg.mpr ((div_le_one hnk_pos).mpr hr1)
  have hrpow : ((1 - r / (n - k : ℝ)) ^ s) ^ ((1 : ℝ) / s) = 1 - r / (n - k : ℝ) := by
    rw [← Real.rpow_natCast, one_div]; exact Real.rpow_rpow_inv hy0 (by positivity)
  rw [gEpsCBP_def, mul_div_cancel_left₀ _ hq_ne, sub_sub_cancel, hrpow]
  congr 1; field_simp [hnk_pos.ne']; ring

private lemma ce_gEps_eq :
    gEpsCBP 10000081 81 661204
      ((1 - (81 : ℝ) / 10000081) ^ 661204 * (1 - (1 - (401 / 2 : ℝ) / 10000000) ^ 661204)) =
      200 := by
  have h := gEpsCBP_formula (n := 10000081) (k := 81) (s := 661204) (r := 401 / 2)
    (by omega) (by omega) (by norm_num)
  rw [show ((81 : ℕ) : ℝ) = 81 by norm_num, show ((10000081 : ℕ) : ℝ) = 10000081 by norm_num,
    show (10000081 : ℝ) - 81 = 10000000 by norm_num] at h
  rw [h, Nat.floor_eq_iff (by norm_num)]; norm_num

private lemma ce_m_orig_le :
    cbpSufficientTestsOriginal 10000081 81 661204
      ((1 - (81 : ℝ) / 10000081) ^ 661204 * (1 - (1 - (401 / 2 : ℝ) / 10000000) ^ 661204))
      ((10 : ℝ) ^ (-(40 : ℤ))) (1 / 2) ≤ (78625 : ℝ) := by
  let δ : ℝ := (10 : ℝ) ^ (-(40 : ℤ)); let c : ℝ := 1 / 2
  have hc1 : ((10000081 : ℕ) : ℝ) = 10000081 := by norm_num
  have hc2 : ((81 : ℕ) : ℝ) = 81 := by norm_num
  have hc3 : ((661204 : ℕ) : ℝ) = 661204 := by norm_num
  have hc4 : ((200 : ℕ) : ℝ) = 200 := by norm_num
  rw [cbpSufficientTestsOriginal_def, ce_gEps_eq, hc1, hc2, hc3]; dsimp only
  obtain ⟨hlog10_lo, hlog10_hi⟩ := ce_log_ten_bounds
  obtain ⟨hlog201_lo, hlog201_hi⟩ := ce_log_201_bounds
  obtain ⟨hq_lo, -, -, -⟩ := ce_q_bounds
  have hlog2δ : Real.log (1 / (c * δ)) = Real.log 2 + 40 * Real.log 10 := by
    rw [show 1 / (c * δ) = 2 * (10 : ℝ) ^ 40 by
        dsimp [c, δ]; rw [show (-(40 : ℤ)) = -((40 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
        ring,
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
  have hlog_wk :
      Real.log (((10000081 : ℝ) - 81) / (200 + 1)) = 7 * Real.log 10 - Real.log 201 := by
    rw [show ((10000081 : ℝ) - 81) / (200 + 1) = (10 : ℝ) ^ 7 / 201 by norm_num,
      Real.log_div (by positivity) (by norm_num), Real.log_pow]; push_cast; ring
  let A : ℝ := Real.log (1 / (c * δ)) / (200 + 1) + (200 : ℝ) / (200 + 1) +
    Real.log (((10000081 : ℝ) - 81) / (200 + 1))
  have hA : (12.27148 : ℝ) ≤ A ∧ A ≤ (12.27151 : ℝ) := by
    dsimp [A]; rw [hlog2δ, hlog_wk]
    exact ⟨by linarith only [Real.log_two_gt_d9, hlog10_lo, hlog201_hi],
      by linarith only [Real.log_two_lt_d9, hlog10_hi, hlog201_lo]⟩
  let L : ℝ := Real.log ((10000081 : ℝ) - 81) + Real.eulerMascheroniConstant - harmonic 200
  let C := cbpCOriginal 10000081 81 661204 200 δ c
  have hC_eq : C = (Real.log 2 + 40 * Real.log 10) / (((10000000 : ℝ) / 661204) * A) := by
    dsimp [C, A]; rw [cbpCOriginal_def, hc1, hc2, hc3, hc4]
    rw [show 1 / ((1 - c) * δ) = 1 / (c * δ) by dsimp [c]; norm_num, hlog2δ,
      show ((10000081 : ℝ) - 81) / 661204 = (10000000 : ℝ) / 661204 by norm_num]
  have hC_pos : 0 < C := hC_eq ▸ div_pos (by linarith only [Real.log_two_gt_d9, hlog10_lo])
    (mul_pos (by norm_num) (by linarith only [hA.1]))
  have hC_hi : C ≤ (0.500001 : ℝ) := hC_eq ▸ (div_le_div₀ (by positivity)
    (by linarith only [Real.log_two_lt_d9, hlog10_hi] : Real.log 2 + 40 * Real.log 10 ≤ 92.796552)
    (by norm_num) ((by norm_num : (185.5929 : ℝ) ≤ (10000000 : ℝ) / 661204 * 12.27148).trans
      (mul_le_mul_of_nonneg_left hA.1 (by positivity)))).trans (by norm_num)
  have hinv_eta : 1 / (1 - cbpEta C) ≤ (2.000002 : ℝ) := by
    rw [one_div_one_sub_cbpEta_eq hC_pos.le]
    have hs : Real.sqrt (C ^ 2 + 4 * C) ≤ 1.500002 := (Real.sqrt_le_left (by norm_num)).mpr
      (by linarith only [hC_hi, pow_le_pow_left₀ hC_pos.le hC_hi 2])
    linarith only [hC_hi, hs]
  let q : ℝ := ((10000000 : ℝ) / 10000081) ^ (661204 : ℕ)
  have hq_pos' : 0 < q := lt_of_lt_of_le (by norm_num) hq_lo
  have h1η_pos : 0 < 1 - cbpEta C := sub_pos.mpr (cbpEta_lt_one hC_pos)
  have hχL : cbpChi 10000081 81 200 δ c * L = A := by
    rw [cbpChi_def, hc1, hc2, hc4]; exact div_mul_cancel₀ _ (by
      dsimp [L]; rw [show (10000081 : ℝ) - 81 = (10000000 : ℕ) by norm_num]
      exact (log_add_gamma_sub_harmonic_pos (by omega : 200 < 10000000)).ne')
  have hstep : ∀ q0 : ℝ, q0 ≠ 0 →
      (cbpChi 10000081 81 200 δ c * ((10000081 : ℝ) - 81)) /
          ((1 - cbpEta C) * 661204 * q0) * L =
        (A * 10000000) * (1 / (1 - cbpEta C)) / ((661204 : ℝ) * q0) := fun q0 hq0 ↦ by
    rw [← hχL, show (10000081 : ℝ) - 81 = 10000000 by norm_num]; field_simp [h1η_pos.ne', hq0]
  rw [show (((10000081 : ℝ) - 81) / 10000081) ^ 661204 = q by dsimp [q]; congr 1; norm_num]
  change (cbpChi 10000081 81 200 δ c * ((10000081 : ℝ) - 81)) /
    ((1 - cbpEta C) * 661204 * q) * L ≤ 78625
  rw [hstep q hq_pos'.ne']
  exact (div_le_div₀ (by positivity) (mul_le_mul (mul_le_mul_of_nonneg_right hA.2 (by norm_num))
    hinv_eta (div_pos one_pos h1η_pos).le (by positivity)) (by norm_num)
    (mul_le_mul_of_nonneg_left hq_lo (by norm_num))).trans (by norm_num)

private lemma ce_kl_exp_lo {q : ℝ} (hq_lo : (0.00472101 : ℝ) ≤ q)
    (hq_hi : q ≤ (0.00472103 : ℝ)) (hlq_lo : (-5.355731 : ℝ) ≤ Real.log q) :
    (-79 : ℝ) ≤ (159 : ℝ) * Real.log (q / ((159 : ℝ) / 78625)) +
      (78466 : ℝ) * Real.log ((1 - q) / ((78466 : ℝ) / 78625)) := by
  have hq_pos : 0 < q := lt_of_lt_of_le (by norm_num) hq_lo
  have hq_lt1 : q < 1 := lt_of_le_of_lt hq_hi (by norm_num)
  have hlog_qm : Real.log (q / ((159 : ℝ) / 78625)) =
      Real.log q + 2 * Real.log 2 + 3 * Real.log 5 + Real.log (1 - (7 : ℝ) / 636) := by
    rw [div_eq_mul_inv,
      show ((159 : ℝ) / 78625)⁻¹ = (2 : ℝ) ^ 2 * (5 : ℝ) ^ 3 * (1 - (7 : ℝ) / 636) by norm_num,
      Real.log_mul hq_pos.ne' (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow (2 : ℝ) 2, Real.log_pow (5 : ℝ) 3]
    push_cast; ring
  have hlog_7 : (-0.0112 : ℝ) ≤ Real.log (1 - (7 : ℝ) / 636) := by
    linarith only [log_one_sub_ge_neg_div (x := (7 : ℝ) / 636) (by norm_num) (by norm_num)]
  have hlog_1q : (-0.004735 : ℝ) ≤ Real.log (1 - q) := by
    have hdiv : q ^ 2 / (2 * (1 - q)) ≤ (0.00472103 : ℝ) ^ 2 / (2 * (1 - 0.00472103)) :=
      div_le_div₀ (by positivity) (pow_le_pow_left₀ hq_pos.le hq_hi 2) (by norm_num)
        (mul_le_mul_of_nonneg_left (sub_le_sub_left hq_hi 1) two_pos.le)
    exact le_trans (by norm_num)
      ((sub_le_sub (neg_le_neg hq_hi) hdiv).trans (log_one_sub_ge_neg_div hq_pos.le hq_lt1))
  have hlog_1qp : (-0.00272 : ℝ) ≤ Real.log ((1 - q) / ((78466 : ℝ) / 78625)) := by
    have h1p : Real.log ((78466 : ℝ) / 78625) ≤ (-159 / 78625 : ℝ) := by
      rw [show ((78466 : ℝ) / 78625) = 1 - (159 : ℝ) / 78625 by norm_num]
      linarith only [log_one_sub_le_neg_half (x := (159 : ℝ) / 78625) (by norm_num) (by norm_num)]
    rw [Real.log_div (sub_pos.mpr hq_lt1).ne' (by norm_num)]; linarith only [hlog_1q, h1p]
  rw [hlog_qm]; linarith only [hlq_lo, Real.log_two_gt_d9, Real.log_five_gt_d9, hlog_7, hlog_1qp]

private lemma ce_cheb_div_le {μ : ℝ} (h1 : (250 : ℝ) ≤ μ) (h2 : μ ≤ (300 : ℝ)) :
    (22 / 25 : ℝ) ≤ 1 - μ / (μ - (200 : ℕ)) ^ 2 := by
  have hdiff : (50 : ℝ) ≤ μ - (200 : ℕ) := by norm_num; linarith only [h1]
  have hsq : (50 : ℝ) ^ 2 ≤ (μ - (200 : ℕ)) ^ 2 := by nlinarith only [hdiff]
  linarith only [(div_le_div₀ (by norm_num : (0 : ℝ) ≤ 300) h2
    (by norm_num : (0 : ℝ) < 50 ^ 2) hsq).trans (by norm_num : (300 : ℝ) / 50 ^ 2 ≤ 3 / 25)]

private lemma ce_eps_bounds {V : Type*} [Fintype V] (K : Finset V)
    (hV : Fintype.card V = 10000081) (hK : K.card = 81) :
    let ε : ℝ := (1 - (81 : ℝ) / 10000081) ^ 661204 *
      (1 - (1 - (401 / 2 : ℝ) / 10000000) ^ 661204)
    0 ≤ ε ∧ ε < (1 - (K.card : ℝ) / Fintype.card V) ^ 661204 := by
  intro ε; have hq : (0 : ℝ) < (1 - (81 : ℝ) / 10000081) ^ 661204 := pow_pos (by norm_num) _
  have hi : (0 : ℝ) < 1 - (401 / 2 : ℝ) / 10000000 := by norm_num
  refine ⟨mul_nonneg hq.le (sub_nonneg.mpr (pow_lt_one₀ hi.le (by norm_num) (by omega)).le), ?_⟩
  rw [hK, hV]; exact (mul_lt_mul_of_pos_left (sub_lt_self 1 (pow_pos hi 661204)) hq).trans_eq
    (mul_one _)

private lemma ce_prob_gt {V : Type*} [Fintype V] [Nonempty V] [MeasurableSpace V]
    [MeasurableSingletonClass V] [DecidableEq V] (K : Finset V)
    (hV : Fintype.card V = 10000081) (hK : K.card = 81) :
    let ε : ℝ := (1 - (81 : ℝ) / 10000081) ^ 661204 *
      (1 - (1 - (401 / 2 : ℝ) / 10000000) ^ 661204)
    (10 : ℝ) ^ (-(40 : ℤ)) < (cbpMatrixMeasure 78625 661204 V).real
      {tau : Fin 78625 → Fin 661204 → V |
        ε < pacError (cbpRowMeasure 661204 V)
          (cbpEstimate tau (testOutcomes 78625 K (cbpTestMatrix tau))) K} := by
  intro ε; obtain ⟨hε0, hε1⟩ := ce_eps_bounds K hV hK
  have hK_lt : K.card < Fintype.card V := by rw [hK, hV]; omega
  let q : ℝ := ((10000000 : ℝ) / 10000081) ^ (661204 : ℕ)
  obtain ⟨hq_lo, hq_hi, hlq_lo, -⟩ := ce_q_bounds
  have hq_pos : 0 < q := lt_of_lt_of_le (by norm_num) hq_lo
  have hq_lt1 : q < 1 := lt_of_le_of_lt hq_hi (by norm_num)
  rw [show {tau : Fin 78625 → Fin 661204 → V | ε < pacError (cbpRowMeasure 661204 V)
        (cbpEstimate tau (testOutcomes 78625 K (cbpTestMatrix tau))) K} =
      {tau : Fin 78625 → Fin 661204 → V |
        200 < (cbpEstimate tau (testOutcomes 78625 K (cbpTestMatrix tau)) \ K).card} by
      ext tau; simp only [Set.mem_ofPred_eq]
      rw [← not_le, ← not_le, pacError_cbpRowMeasure_le_iff (by omega : 1 ≤ 661204)
        (subset_cbpEstimate K tau) hK_lt hε0 hε1, hV, hK, ce_gEps_eq],
    cbp_hiddenNonDefectives_gt_prob_eq K hK_lt (by rw [hV, hK]; omega),
    show cbpNegTestProb (Fintype.card V) K.card 661204 = q by
      rw [hV, hK, cbpNegTestProb_def]; dsimp [q]; congr 1; norm_num, hV, hK]
  let S_nd := {j : V // j ∉ K}
  have hS_card : Fintype.card S_nd = 10000000 := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hV, hK]
  have hS_ne : Nonempty S_nd := by rw [← Fintype.card_pos_iff, hS_card]; omega
  have hterm_ge := Finset.single_le_sum (f := fun r : ℕ ↦ ((78625 : ℕ).choose r : ℝ) *
      q ^ r * (1 - q) ^ (78625 - r) * (uniformOnSampleMeasure (r * 661204) S_nd).real
        {ω : Fin (r * 661204) → S_nd | (Finset.univ.image ω).card < 10000081 - 81 - 200})
    (fun r _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq_pos.le r))
      (pow_nonneg (sub_nonneg.mpr hq_lt1.le) (78625 - r))) measureReal_nonneg)
    (Finset.mem_range.mpr (by omega : 159 < 78625 + 1))
  obtain ⟨hμ_lo', hμ_hi'⟩ := ce_mu_miss_bounds
  have hcheb : (22 / 25 : ℝ) ≤ (uniformOnSampleMeasure (159 * 661204) S_nd).real
      {ω : Fin (159 * 661204) → S_nd | (Finset.univ.image ω).card < 10000081 - 81 - 200} := by
    have hch := chebyshev_card_image_lt_ge (S := S_nd) (g := 200) (r := 159 * 661204)
      (by rw [hS_card, Nat.cast_ofNat]; exact lt_of_lt_of_le (by norm_num) hμ_lo')
    rw [hS_card, Nat.cast_ofNat] at hch; exact (ce_cheb_div_le hμ_lo' hμ_hi').trans hch
  have hδ_lt_lb :
      (10 : ℝ) ^ (-(40 : ℤ)) < (1 / (78626 : ℝ) * Real.exp (-79)) * ((22 : ℝ) / 25) := by
    refine (Real.log_lt_log_iff (by positivity) (by positivity)).mp ?_
    obtain ⟨hlog10_lo, -⟩ := ce_log_ten_bounds
    have hlog_m1 : Real.log (78626 : ℝ) ≤ 5 * Real.log 10 := by
      have h2 := Real.log_le_log (by norm_num) (by norm_num : (78626 : ℝ) ≤ (10 : ℝ) ^ 5)
      rwa [Real.log_pow, Nat.cast_ofNat] at h2
    have hlog_22 : (-0.14 : ℝ) ≤ Real.log ((22 : ℝ) / 25) := by
      rw [show (22 : ℝ) / 25 = 1 - (3 : ℝ) / 25 by norm_num]
      linarith only [log_one_sub_ge_neg_div (x := (3 : ℝ) / 25) (by norm_num) (by norm_num)]
    rw [Real.log_mul (by positivity) (by norm_num),
      Real.log_mul (by positivity) (Real.exp_pos _).ne', one_div, Real.log_inv, Real.log_exp,
      show Real.log ((10 : ℝ) ^ (-(40 : ℤ))) = -40 * Real.log 10 by
        rw [Real.log_zpow]; push_cast; ring]
    linarith only [hlog10_lo, hlog_m1, hlog_22]
  have h1 : 1 / (78626 : ℝ) * Real.exp (-79) ≤
      ((78625 : ℕ).choose 159 : ℝ) * q ^ 159 * (1 - q) ^ (78625 - 159) := by
    rw [show (78626 : ℝ) = (78625 : ℝ) + 1 by norm_num]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      rw [show ((78625 - 159 : ℕ) : ℝ) = 78466 by norm_num]
      exact ce_kl_exp_lo hq_lo hq_hi hlq_lo)) (by positivity)).trans
      (binomial_pmf_ge_one_div_mul_exp_kl (m := 78625) (r := 159) (by omega) (by omega)
        hq_pos hq_lt1)
  exact hδ_lt_lb.trans_le ((mul_le_mul h1 hcheb (by norm_num)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq_pos.le _))
      (pow_nonneg (sub_nonneg.mpr hq_lt1.le) _))).trans hterm_ge)

/-- **Counterexample to original Theorem 2** (`\label{thm:CBP_s_Bound}` without factor `2` in
`cbpCOriginal`): at `w = 10^7, k = 81, n = 10000081, g = 200, s = 661204, δ = 10^(-40), c = 1/2`,
`m = 78625` satisfies `m_S_orig ≤ m`, yet `P(pacError > ε) > δ` (via `r = 159` and Chebyshev). -/
theorem counterexample_cbp_bound_unrepaired :
    let w : ℕ := 10000000; let k : ℕ := 81; let n : ℕ := 10000081; let g : ℕ := 200
    let s : ℕ := 661204; let δ : ℝ := (10 : ℝ) ^ (-(40 : ℤ)); let c : ℝ := 1 / 2
    let m : ℕ := 78625
    let ε : ℝ := (1 - (k : ℝ) / n) ^ s * (1 - (1 - (401 / 2 : ℝ) / w) ^ s)
    let V := Fin n
    let K : Finset V := Finset.univ.image (Fin.castLE (by norm_num : k ≤ n))
    K.card = k ∧
      0 ≤ ε ∧ ε < (1 - (K.card : ℝ) / Fintype.card V) ^ s ∧
      gEpsCBP (Fintype.card V) K.card s ε = g ∧
      cbpSufficientTestsOriginal (Fintype.card V) K.card s ε δ c ≤ (m : ℝ) ∧
      δ < (cbpMatrixMeasure m s V).real
        {tau : Fin m → Fin s → V |
          ε < pacError (cbpRowMeasure s V)
            (cbpEstimate tau (testOutcomes m K (cbpTestMatrix tau))) K} := by
  dsimp only; let V := Fin 10000081
  let K : Finset V := Finset.univ.image (Fin.castLE (by omega : 81 ≤ 10000081))
  have hK : K.card = 81 := by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective _),
      Finset.card_univ, Fintype.card_fin]
  have hV : Fintype.card V = 10000081 := Fintype.card_fin _
  obtain ⟨hε0, hε1⟩ := ce_eps_bounds K hV hK
  exact ⟨hK, hε0, hε1, by rw [hV, hK]; exact ce_gEps_eq,
    by rw [hV, hK]; exact ce_m_orig_le, ce_prob_gt K hV hK⟩

end Counterexamples

end Papers.arxiv_2412_00466
