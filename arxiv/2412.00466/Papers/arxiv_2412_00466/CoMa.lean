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

public import Papers.arxiv_2412_00466.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-!
# PAC Analysis of the CoMa Group Testing Algorithm

Formalization of Section III-A of Bharadwaja H. and Murthy (`arXiv:2412.00466v1`): the PAC
prediction error formula and false-positive threshold `gEpsCoMa`, Lemma 2
(`lem:probability_CoMa`), Theorem 1 (`thm:CoMa_Bound`), the MINLP feasibility condition and
optimum Bernoulli parameter `comaOptP` (`eq:CoMa_pOpt`), and the Section III-A2 order-wise
reductions for exact and approximate recovery.

## Main declarations

* `Papers.«arxiv-2412.00466».pacError_bernoulliHomMeasure_of_subset`,
  `Papers.«arxiv-2412.00466».gEpsCoMa`, `Papers.«arxiv-2412.00466».gEpsCoMa_zero_eps`,
  `Papers.«arxiv-2412.00466».pacError_le_iff_card_sdiff_le_gEpsCoMa`,
  `Papers.«arxiv-2412.00466».pacError_lt_of_pow_le`
* `Papers.«arxiv-2412.00466».bernoulliTestMatrix_subset_comaEstimate_prob`
* `Papers.«arxiv-2412.00466».comaSufficientTests`,
  `Papers.«arxiv-2412.00466».coma_pac_bound_of_feasible`,
  `Papers.«arxiv-2412.00466».coma_pac_bound`,
  `Papers.«arxiv-2412.00466».coma_pac_bound_of_large_eps`,
  `Papers.«arxiv-2412.00466».coma_pac_bound_of_large_gEps`,
  `Papers.«arxiv-2412.00466».coma_exact_recovery_bound`
* `Papers.«arxiv-2412.00466».comaOptP`, `Papers.«arxiv-2412.00466».comaOptP_pos`,
  `Papers.«arxiv-2412.00466».comaOptP_lt_one`, `Papers.«arxiv-2412.00466».comaOptP_minimizes`
* `Papers.«arxiv-2412.00466».one_div_exp_mul_add_one_le_inv_mul_pow`,
  `Papers.«arxiv-2412.00466».coma_exact_orderwise_bound`,
  `Papers.«arxiv-2412.00466».comaSufficientTests_le_numreduce`,
  `Papers.«arxiv-2412.00466».one_sub_one_sub_inv_pow_ge_div_two`,
  `Papers.«arxiv-2412.00466».coma_approx_orderwise_bound`,
  `Papers.«arxiv-2412.00466».coma_approx_orderwise_bound_exp`,
  `Papers.«arxiv-2412.00466».tendsto_one_sub_inv_pow_exp_neg_one`

## Source correspondence

* Section III-A (`\label{sec:The CoMa Algorithm}`, `\label{eq:Prob_Error_FP_Relationship}`):
  `pacError_bernoulliHomMeasure_of_subset`, `gEpsCoMa`,
  `pacError_le_iff_card_sdiff_le_gEpsCoMa`, `pacError_lt_of_pow_le`.
* Lemma 2 (`\label{lem:probability_CoMa}`, `\label{eq:probability_CoMa_equation}`,
  lines 277–284 and 654–665): `bernoulliTestMatrix_subset_comaEstimate_prob`.
* Theorem 1 (`\label{thm:CoMa_Bound}`, `\label{eq:CoMa_Bound}`, lines 286–293 and 667–680):
  `comaSufficientTests`, `coma_pac_bound`, `coma_pac_bound_of_large_eps`,
  `coma_pac_bound_of_large_gEps`, `coma_exact_recovery_bound`.
* Section III-A1 (`\label{sec:Optimum_p}`, `\label{eq:CoMa_MINLP}`, `\label{eq:CoMa_pOpt}`,
  lines 295–320): `coma_pac_bound_of_feasible`, `comaOptP`, `comaOptP_zero`, `comaOptP_pos`,
  `comaOptP_lt_one`, `comaOptP_minimizes`.
* Section III-A2 (`\label{sec:CoMa_Order-wise_analysis}`,
  `\label{eq:Denominator_CoMA_Bound_Reduction}`, `\label{eq:CoMa_Bound_geps_numreduce}`,
  `\label{eq:CoMa_geps_reduce_den_approx}`, `\label{eq:CoMa_approx_asymptotic}`, lines 322–350):
  `one_div_exp_mul_add_one_le_inv_mul_pow`, `coma_exact_orderwise_bound`,
  `comaSufficientTests_le_numreduce`, `one_sub_one_sub_inv_pow_ge_div_two`,
  `coma_approx_orderwise_bound`, `coma_approx_orderwise_bound_exp`,
  `tendsto_one_sub_inv_pow_exp_neg_one`.

## Formalization notes

Lemma 2 is proved without the paper's redundant `1 ≤ g < k` constraint so that Theorem 1
applies seamlessly when `gEpsCoMa + 1 ≥ k`; the error-budget equivalence handles the regime
`0 ≤ ε < (1 - p) ^ k` separately from `(1 - p) ^ k ≤ ε` (where error is strictly below `ε`);
the order-wise bounds explicitly record `k ≥ 2`, `g + 1 ≤ k` (`y ∈ [0, 1]`), and the exact
`(1 - 1 / k) ^ k` / `exp 1 * (k + 1)` factors alongside `(1 - 1 / k) ^ k → exp (-1)`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2412_00466

/-! ### 1. PAC Error Formula and False-Positive Budget `gEpsCoMa` -/

section PacErrorFormula

private lemma bernoulliHomMeasure_real_pi_false {V : Type*} (p : unitInterval) (S : Finset V) :
    (bernoulliHomMeasure V p).real (Set.pi (S : Set V) fun _ ↦ ({false} : Set Bool)) =
      (1 - (p : ℝ)) ^ S.card := by
  rw [measureReal_def, bernoulliHomMeasure_def, bernoulliProdMeasure_def,
    Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton false, Finset.prod_const,
    ENNReal.toReal_pow]
  have h := bernoulliMeasure_apply_of_notMem_of_mem (x := true) (y := false) p
    (measurableSet_singleton false) (by decide) rfl
  simp [h]

/-- Exact PAC prediction error of an overestimate `Khat ⊇ K` under the homogeneous i.i.d.
`Bernoulli(p)` test distribution (`\label{eq:Prob_Error_FP_Relationship}`). -/
theorem pacError_bernoulliHomMeasure_of_subset {V : Type*} [DecidableEq V]
    (p : unitInterval) {Khat K : Finset V} (hsub : K ⊆ Khat) :
    pacError (bernoulliHomMeasure V p) Khat K =
      (1 - (1 - (p : ℝ)) ^ (Khat \ K).card) * (1 - (p : ℝ)) ^ K.card := by
  rw [pacError_def]
  have hset : {a : V → Bool | orIndicator Khat a ≠ orIndicator K a} =
      (Set.pi (K : Set V) fun _ ↦ ({false} : Set Bool)) \
        (Set.pi (Khat : Set V) fun _ ↦ ({false} : Set Bool)) := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_pi, Finset.mem_coe,
      Set.mem_singleton_iff]
    constructor
    · intro hne
      have hKf : orIndicator K a = false := by
        cases hKa : orIndicator K a
        · rfl
        · exact False.elim (hne ((orIndicator_mono hsub a hKa).trans hKa.symm))
      refine ⟨(orIndicator_eq_false_iff K a).mp hKf, fun hall ↦ ?_⟩
      exact hne (((orIndicator_eq_false_iff Khat a).mpr hall).trans hKf.symm)
    · rintro ⟨hK, hKhat⟩
      have hKf : orIndicator K a = false := (orIndicator_eq_false_iff K a).mpr hK
      have hKht : orIndicator Khat a = true := by
        cases hKh : orIndicator Khat a
        · exact False.elim (hKhat ((orIndicator_eq_false_iff Khat a).mp hKh))
        · rfl
      rw [hKf, hKht]; decide
  have hpi_sub : (Set.pi (Khat : Set V) fun _ ↦ ({false} : Set Bool)) ⊆
      (Set.pi (K : Set V) fun _ ↦ ({false} : Set Bool)) :=
    fun _ ha j hj ↦ ha j (hsub hj)
  have hmeas_Khat : MeasurableSet (Set.pi (Khat : Set V) fun _ ↦ ({false} : Set Bool)) :=
    MeasurableSet.pi Khat.countable_toSet fun _ _ ↦ measurableSet_singleton false
  rw [hset, measureReal_sdiff hpi_sub hmeas_Khat (measure_ne_top _ _),
    bernoulliHomMeasure_real_pi_false, bernoulliHomMeasure_real_pi_false,
    ← Finset.card_sdiff_add_card_eq_card hsub, pow_add]
  ring

/-- Maximum number `g_ε` of hidden non-defectives allowed for CoMa to achieve PAC prediction
error at most `ε` under `Bernoulli(p)` testing with `k` defectives
(`\label{eq:Prob_Error_FP_Relationship}`). -/
noncomputable def gEpsCoMa (p : unitInterval) (k : ℕ) (ε : ℝ) : ℕ :=
  Nat.floor (Real.log (1 - ε / (1 - (p : ℝ)) ^ k) / Real.log (1 - (p : ℝ)))

theorem gEpsCoMa_def (p : unitInterval) (k : ℕ) (ε : ℝ) :
    gEpsCoMa p k ε =
      Nat.floor (Real.log (1 - ε / (1 - (p : ℝ)) ^ k) / Real.log (1 - (p : ℝ))) := by rfl

@[simp]
theorem gEpsCoMa_zero_eps (p : unitInterval) (k : ℕ) :
    gEpsCoMa p k 0 = 0 := by
  simp [gEpsCoMa_def]

/-- Equivalent threshold on the number `g` of false positives for the PAC error formula to be at
most `ε` when `0 ≤ ε < (1 - p) ^ k` and `p ∈ (0, 1)`. -/
theorem one_sub_pow_mul_pow_le_iff_le_gEpsCoMa {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (k g : ℕ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < (1 - (p : ℝ)) ^ k) :
    (1 - (1 - (p : ℝ)) ^ g) * (1 - (p : ℝ)) ^ k ≤ ε ↔ g ≤ gEpsCoMa p k ε := by
  have hq0 : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hq1 : 1 - (p : ℝ) < 1 := sub_lt_self 1 hp0
  have hqk : 0 < (1 - (p : ℝ)) ^ k := pow_pos hq0 k
  have hnum0 : 0 < 1 - ε / (1 - (p : ℝ)) ^ k := sub_pos.mpr ((div_lt_one hqk).mpr hε1)
  have hnum1 : 1 - ε / (1 - (p : ℝ)) ^ k ≤ 1 := sub_le_self _ (div_nonneg hε0 hqk.le)
  have hlogq : Real.log (1 - (p : ℝ)) < 0 := Real.log_neg hq0 hq1
  have hdiv_nonneg : 0 ≤ Real.log (1 - ε / (1 - (p : ℝ)) ^ k) / Real.log (1 - (p : ℝ)) :=
    div_nonneg_of_nonpos (Real.log_nonpos hnum0.le hnum1) hlogq.le
  rw [gEpsCoMa_def, Nat.le_floor_iff hdiv_nonneg]
  calc
    (1 - (1 - (p : ℝ)) ^ g) * (1 - (p : ℝ)) ^ k ≤ ε
      ↔ 1 - (1 - (p : ℝ)) ^ g ≤ ε / (1 - (p : ℝ)) ^ k := (le_div_iff₀ hqk).symm
    _ ↔ 1 - ε / (1 - (p : ℝ)) ^ k ≤ (1 - (p : ℝ)) ^ g := by constructor <;> intro h <;> linarith
    _ ↔ Real.log (1 - ε / (1 - (p : ℝ)) ^ k) ≤ Real.log ((1 - (p : ℝ)) ^ g) :=
      (Real.log_le_log_iff hnum0 (pow_pos hq0 g)).symm
    _ ↔ Real.log (1 - ε / (1 - (p : ℝ)) ^ k) ≤ (g : ℝ) * Real.log (1 - (p : ℝ)) := by
      rw [Real.log_pow]
    _ ↔ (g : ℝ) ≤ Real.log (1 - ε / (1 - (p : ℝ)) ^ k) / Real.log (1 - (p : ℝ)) :=
      (le_div_iff_of_neg hlogq).symm

/-- Characterization of `pacError ≤ ε` for any false-positive-only estimate `Khat ⊇ K` in terms
of `gEpsCoMa` (`\label{eq:Prob_Error_FP_Relationship}`). -/
theorem pacError_le_iff_card_sdiff_le_gEpsCoMa {V : Type*} [DecidableEq V]
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {ε : ℝ} (hε0 : 0 ≤ ε) {Khat K : Finset V} (hε1 : ε < (1 - (p : ℝ)) ^ K.card)
    (hsub : K ⊆ Khat) :
    pacError (bernoulliHomMeasure V p) Khat K ≤ ε ↔
      (Khat \ K).card ≤ gEpsCoMa p K.card ε := by
  rw [pacError_bernoulliHomMeasure_of_subset p hsub]
  exact one_sub_pow_mul_pow_le_iff_le_gEpsCoMa hp0 hp1 K.card (Khat \ K).card hε0 hε1

/-- When `(1 - p) ^ K.card ≤ ε` (with `p < 1`), every superset `Khat ⊇ K` automatically has
PAC prediction error strictly less than `ε`. -/
theorem pacError_lt_of_pow_le {V : Type*} {p : unitInterval} (hp1 : (p : ℝ) < 1)
    {ε : ℝ} {Khat K : Finset V} (hε : (1 - (p : ℝ)) ^ K.card ≤ ε) (hsub : K ⊆ Khat) :
    pacError (bernoulliHomMeasure V p) Khat K < ε := by
  classical
  rw [pacError_bernoulliHomMeasure_of_subset p hsub]
  have hq0 : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hlt : 1 - (1 - (p : ℝ)) ^ (Khat \ K).card < 1 := sub_lt_self 1 (pow_pos hq0 _)
  calc
    (1 - (1 - (p : ℝ)) ^ (Khat \ K).card) * (1 - (p : ℝ)) ^ K.card
      < 1 * (1 - (p : ℝ)) ^ K.card := mul_lt_mul_of_pos_right hlt (pow_pos hq0 K.card)
    _ ≤ ε := by linarith

end PacErrorFormula

/-! ### 2. Lemma 2: Hidden Non-Defectives Probability -/

section LemmaTwo

/-- **Lemma 2** (`\label{lem:probability_CoMa}`, `\label{eq:probability_CoMa_equation}`):
for any fixed set `S` of non-defective items (`Disjoint K S`), the probability over the i.i.d.
`Bernoulli(p)` test matrix that `S` remains hidden in all `m` tests equals
`(1 - (1 - p) ^ K.card + (1 - p) ^ (S.card + K.card)) ^ m`. -/
theorem bernoulliTestMatrix_subset_comaEstimate_prob {m : ℕ} {V : Type*} [Fintype V]
    (p : unitInterval) {K S : Finset V} (hdisj : Disjoint K S) :
    (bernoulliTestMatrix m V p).real
        {A : Fin m → V → Bool | S ⊆ comaEstimate A (testOutcomes m K A)} =
      (1 - (1 - (p : ℝ)) ^ K.card + (1 - (p : ℝ)) ^ (S.card + K.card)) ^ m := by
  classical
  let E : Set (V → Bool) := {a : V → Bool | orIndicator K a = false → orIndicator S a = false}
  have hevent : {A : Fin m → V → Bool | S ⊆ comaEstimate A (testOutcomes m K A)} =
      Set.univ.pi (fun _ : Fin m ↦ E) := by
    ext A
    simp only [Set.mem_ofPred_eq, Finset.subset_iff, mem_comaEstimate_iff, testOutcomes_apply,
      Set.mem_pi, Set.mem_univ, forall_const, E, orIndicator_eq_false_iff]
    exact ⟨fun h i hKi j hjS ↦ h hjS i hKi, fun h j hjS i hKi ↦ h i hKi j hjS⟩
  rw [hevent, measureReal_def, bernoulliTestMatrix_eq_pi, Measure.pi_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
  congr 1
  have hEc : Eᶜ =
      (Set.pi (K : Set V) fun _ ↦ ({false} : Set Bool)) \
        (Set.pi ((K ∪ S : Finset V) : Set V) fun _ ↦ ({false} : Set Bool)) := by
    ext a
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_imp, Set.mem_sdiff, Set.mem_pi,
      Finset.mem_coe, Finset.mem_union, Set.mem_singleton_iff, E, orIndicator_eq_false_iff]
    refine ⟨fun ⟨hK, hS⟩ ↦ ⟨hK, fun hall ↦ hS fun j hjS ↦ hall j (Or.inr hjS)⟩,
      fun ⟨hK, hKS⟩ ↦ ⟨hK, fun hS ↦ hKS fun j hj ↦ hj.elim (hK j) (hS j)⟩⟩
  have hpi_sub : (Set.pi ((K ∪ S : Finset V) : Set V) fun _ ↦ ({false} : Set Bool)) ⊆
      (Set.pi (K : Set V) fun _ ↦ ({false} : Set Bool)) :=
    fun _ ha j hjK ↦ ha j (Finset.mem_union_left S hjK)
  have hmeas_KS :
      MeasurableSet (Set.pi ((K ∪ S : Finset V) : Set V) fun _ ↦ ({false} : Set Bool)) :=
    MeasurableSet.pi (K ∪ S).countable_toSet fun _ _ ↦ measurableSet_singleton false
  have hmeas_E : MeasurableSet E := by
    have hmeas_Ec : MeasurableSet Eᶜ := hEc ▸
      (MeasurableSet.pi K.countable_toSet fun _ _ ↦ measurableSet_singleton false).diff hmeas_KS
    simpa only [compl_compl] using hmeas_Ec.compl
  have hcompl : (bernoulliHomMeasure V p).real E = 1 - (bernoulliHomMeasure V p).real Eᶜ := by
    have h1 := measureReal_compl hmeas_E (μ := bernoulliHomMeasure V p)
    rw [probReal_univ] at h1; linarith
  rw [← measureReal_def, hcompl, hEc, measureReal_sdiff hpi_sub hmeas_KS (measure_ne_top _ _),
    bernoulliHomMeasure_real_pi_false, bernoulliHomMeasure_real_pi_false,
    Finset.card_union_of_disjoint hdisj, add_comm K.card S.card]
  ring

end LemmaTwo

/-! ### 3. Theorem 1: PAC Sufficiency Bound for CoMa -/

section TheoremOne

/-- Sufficient number of tests `m_S` for CoMa under i.i.d. `Bernoulli(p)` testing
(`\label{eq:CoMa_Bound}`). -/
noncomputable def comaSufficientTests (n k : ℕ) (p : unitInterval) (ε δ : ℝ) : ℝ :=
  (Real.log (((n - k).choose (gEpsCoMa p k ε + 1) : ℕ) : ℝ) + Real.log (1 / δ)) /
    Real.log (1 / (1 - (1 - (p : ℝ)) ^ k + (1 - (p : ℝ)) ^ (gEpsCoMa p k ε + k + 1)))

theorem comaSufficientTests_def (n k : ℕ) (p : unitInterval) (ε δ : ℝ) :
    comaSufficientTests n k p ε δ =
      (Real.log (((n - k).choose (gEpsCoMa p k ε + 1) : ℕ) : ℝ) + Real.log (1 / δ)) /
        Real.log (1 / (1 - (1 - (p : ℝ)) ^ k + (1 - (p : ℝ)) ^ (gEpsCoMa p k ε + k + 1))) := by
  rfl

@[simp]
theorem comaSufficientTests_zero_eps (n k : ℕ) (p : unitInterval) (δ : ℝ) :
    comaSufficientTests n k p 0 δ =
      (Real.log ((n - k : ℕ) : ℝ) + Real.log (1 / δ)) /
        Real.log (1 / (1 - (1 - (p : ℝ)) ^ k + (1 - (p : ℝ)) ^ (k + 1))) := by
  simp [comaSufficientTests_def]

/-- Failure-probability bound for any feasible triple `(m, p, g)` of the CoMa MINLP
(`\label{eq:CoMa_MINLP}`). -/
theorem coma_pac_bound_of_feasible {m : ℕ} {V : Type*} [Fintype V]
    {p : unitInterval} (K : Finset V) {ε δ : ℝ} (g : ℕ)
    (hε : (1 - (1 - (p : ℝ)) ^ g) * (1 - (p : ℝ)) ^ K.card ≤ ε)
    (hδ : ((Fintype.card V - K.card).choose (g + 1) : ℝ) *
      (1 - (1 - (p : ℝ)) ^ K.card + (1 - (p : ℝ)) ^ (g + 1 + K.card)) ^ m ≤ δ) :
    (bernoulliTestMatrix m V p).real {A : Fin m → V → Bool |
      ε < pacError (bernoulliHomMeasure V p) (comaEstimate A (testOutcomes m K A)) K} ≤ δ := by
  classical
  let families : Finset (Finset V) := (Finset.univ \ K).powersetCard (g + 1)
  have hsub : {A : Fin m → V → Bool |
      ε < pacError (bernoulliHomMeasure V p) (comaEstimate A (testOutcomes m K A)) K} ⊆
      ⋃ S ∈ families, {A : Fin m → V → Bool | S ⊆ comaEstimate A (testOutcomes m K A)} := by
    intro A hA
    rw [Set.mem_ofPred_eq] at hA
    have hgt : g + 1 ≤ (comaEstimate A (testOutcomes m K A) \ K).card := by
      by_contra hle
      have hq0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
      have hpow :
          (1 - (p : ℝ)) ^ g ≤ (1 - (p : ℝ)) ^ (comaEstimate A (testOutcomes m K A) \ K).card :=
        pow_le_pow_of_le_one hq0 (sub_le_self 1 p.2.1) (by omega)
      have herr_le :
          pacError (bernoulliHomMeasure V p) (comaEstimate A (testOutcomes m K A)) K ≤ ε := by
        rw [pacError_bernoulliHomMeasure_of_subset p (subset_comaEstimate K A)]
        exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hpow 1) (pow_nonneg hq0 _)).trans hε
      exact not_lt_of_ge herr_le hA
    obtain ⟨S, hS⟩ := Finset.powersetCard_nonempty.mpr hgt
    rw [Finset.mem_powersetCard] at hS
    refine Set.mem_iUnion₂.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨hS.1.trans
      (Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl), hS.2⟩,
      hS.1.trans Finset.sdiff_subset⟩
  have hsum : (∑ S ∈ families,
      (bernoulliTestMatrix m V p).real {A | S ⊆ comaEstimate A (testOutcomes m K A)}) =
      ((Fintype.card V - K.card).choose (g + 1) : ℝ) *
        (1 - (1 - (p : ℝ)) ^ K.card + (1 - (p : ℝ)) ^ (g + 1 + K.card)) ^ m := by
    have hterm : ∀ S ∈ families,
        (bernoulliTestMatrix m V p).real {A | S ⊆ comaEstimate A (testOutcomes m K A)} =
          (1 - (1 - (p : ℝ)) ^ K.card + (1 - (p : ℝ)) ^ (g + 1 + K.card)) ^ m := by
      intro S hS
      rw [Finset.mem_powersetCard] at hS
      have hdisj : Disjoint K S :=
        Finset.disjoint_left.mpr fun _ hjK hjS ↦ (Finset.mem_sdiff.mp (hS.1 hjS)).2 hjK
      rw [bernoulliTestMatrix_subset_comaEstimate_prob p hdisj, hS.2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    congr 2
    rw [Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le families _).trans (hsum.le.trans hδ))

/-- **Theorem 1** (`\label{thm:CoMa_Bound}`, `\label{eq:CoMa_Bound}`):
for `p ∈ (0, 1)`, `0 < δ`, `0 ≤ ε < (1 - p) ^ #K`, and `gEpsCoMa p #K ε + 1 ≤ n - #K`,
if `m ≥ comaSufficientTests n #K p ε δ`, then CoMa achieves PAC error at most `ε` with
probability at least `1 - δ`. -/
theorem coma_pac_bound {m : ℕ} {V : Type*} [Fintype V]
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (K : Finset V) {ε δ : ℝ} (hδ0 : 0 < δ) (hε0 : 0 ≤ ε) (hε1 : ε < (1 - (p : ℝ)) ^ K.card)
    (hg : gEpsCoMa p K.card ε + 1 ≤ Fintype.card V - K.card)
    (hm : comaSufficientTests (Fintype.card V) K.card p ε δ ≤ (m : ℝ)) :
    (bernoulliTestMatrix m V p).real {A : Fin m → V → Bool |
      ε < pacError (bernoulliHomMeasure V p) (comaEstimate A (testOutcomes m K A)) K} ≤ δ := by
  let g := gEpsCoMa p K.card ε
  have hε_feas : (1 - (1 - (p : ℝ)) ^ g) * (1 - (p : ℝ)) ^ K.card ≤ ε :=
    (one_sub_pow_mul_pow_le_iff_le_gEpsCoMa hp0 hp1 K.card g hε0 hε1).mpr le_rfl
  let r : ℝ := 1 - (1 - (p : ℝ)) ^ K.card + (1 - (p : ℝ)) ^ (g + K.card + 1)
  have hq0 : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hq1 : 1 - (p : ℝ) < 1 := sub_lt_self 1 hp0
  have hr_pos : 0 < r := by
    have h1 : (1 - (p : ℝ)) ^ K.card ≤ 1 := pow_le_one₀ hq0.le hq1.le
    have h2 : 0 < (1 - (p : ℝ)) ^ (g + K.card + 1) := pow_pos hq0 _
    dsimp [r]; linarith
  have hr_lt_one : r < 1 := by
    have hpow : (1 - (p : ℝ)) ^ (g + K.card + 1) < (1 - (p : ℝ)) ^ K.card :=
      pow_lt_pow_right_of_lt_one₀ hq0 hq1 (by omega)
    dsimp [r]; linarith
  have hlog_inv_r : 0 < Real.log (1 / r) := Real.log_pos ((one_lt_div hr_pos).mpr hr_lt_one)
  have hchoose_pos : 0 < ((Fintype.card V - K.card).choose (g + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos hg
  have hmul : Real.log (((Fintype.card V - K.card).choose (g + 1) : ℕ) : ℝ) + Real.log (1 / δ) ≤
      (m : ℝ) * Real.log (1 / r) :=
    (div_le_iff₀ hlog_inv_r).mp (by simpa [comaSufficientTests_def, g, r] using hm)
  have hlog_prod :
      Real.log ((((Fintype.card V - K.card).choose (g + 1) : ℕ) : ℝ) * r ^ m) ≤ Real.log δ := by
    rw [Real.log_mul hchoose_pos.ne' (pow_pos hr_pos m).ne', Real.log_pow]
    rw [one_div, Real.log_inv, one_div, Real.log_inv] at hmul; linarith
  have hδ_feas : ((Fintype.card V - K.card).choose (g + 1) : ℝ) *
      (1 - (1 - (p : ℝ)) ^ K.card + (1 - (p : ℝ)) ^ (g + 1 + K.card)) ^ m ≤ δ := by
    have hprod := (Real.log_le_log_iff (mul_pos hchoose_pos (pow_pos hr_pos m)) hδ0).mp hlog_prod
    have hpow_eq : g + 1 + K.card = g + K.card + 1 := by omega
    simpa [r, hpow_eq] using hprod
  exact coma_pac_bound_of_feasible K g hε_feas hδ_feas

/-- Boundary case of Theorem 1 when `(1 - p) ^ #K ≤ ε`: the failure probability is `0 ≤ δ`
for every number of tests `m`. -/
theorem coma_pac_bound_of_large_eps {m : ℕ} {V : Type*} [Fintype V] {p : unitInterval}
    (hp1 : (p : ℝ) < 1) (K : Finset V) {ε δ : ℝ} (hδ0 : 0 ≤ δ)
    (hε : (1 - (p : ℝ)) ^ K.card ≤ ε) :
    (bernoulliTestMatrix m V p).real {A : Fin m → V → Bool |
      ε < pacError (bernoulliHomMeasure V p) (comaEstimate A (testOutcomes m K A)) K} ≤ δ := by
  have hempty : {A : Fin m → V → Bool |
      ε < pacError (bernoulliHomMeasure V p) (comaEstimate A (testOutcomes m K A)) K} = ∅ := by
    ext A; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    exact (pacError_lt_of_pow_le hp1 hε (subset_comaEstimate K A)).le
  rwa [hempty, measureReal_empty]

/-- Boundary case of Theorem 1 when `n - #K ≤ gEpsCoMa p #K ε`: every subset of non-defectives
fits in the budget, so the failure probability is `0 ≤ δ` for every `m`. -/
theorem coma_pac_bound_of_large_gEps {m : ℕ} {V : Type*} [Fintype V]
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (K : Finset V) {ε δ : ℝ}
    (hδ0 : 0 ≤ δ) (hε0 : 0 ≤ ε) (hε1 : ε < (1 - (p : ℝ)) ^ K.card)
    (hg : Fintype.card V - K.card ≤ gEpsCoMa p K.card ε) :
    (bernoulliTestMatrix m V p).real {A : Fin m → V → Bool |
      ε < pacError (bernoulliHomMeasure V p) (comaEstimate A (testOutcomes m K A)) K} ≤ δ := by
  classical
  have hempty : {A : Fin m → V → Bool |
      ε < pacError (bernoulliHomMeasure V p) (comaEstimate A (testOutcomes m K A)) K} = ∅ := by
    ext A; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    rw [pacError_le_iff_card_sdiff_le_gEpsCoMa hp0 hp1 hε0 hε1 (subset_comaEstimate K A)]
    have hle := hiddenNonDefectives_le K A
    rw [hiddenNonDefectives_def] at hle; exact hle.trans hg
  rwa [hempty, measureReal_empty]

/-- Exact-recovery specialization of Theorem 1 (`ε = 0`, `gEpsCoMa = 0`), combining
`coma_pac_bound` with Lemma 1 (`pacError_eq_zero_iff_of_bernoulliHomMeasure`). -/
theorem coma_exact_recovery_bound {m : ℕ} {V : Type*} [Fintype V]
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (K : Finset V) {δ : ℝ} (hδ0 : 0 < δ) (hK : K.card < Fintype.card V)
    (hm : comaSufficientTests (Fintype.card V) K.card p 0 δ ≤ (m : ℝ)) :
    (bernoulliTestMatrix m V p).real
        {A : Fin m → V → Bool | comaEstimate A (testOutcomes m K A) ≠ K} ≤ δ := by
  have hevent : {A : Fin m → V → Bool | comaEstimate A (testOutcomes m K A) ≠ K} =
      {A : Fin m → V → Bool | (0 : ℝ) <
        pacError (bernoulliHomMeasure V p) (comaEstimate A (testOutcomes m K A)) K} := by
    ext A; simp only [Set.mem_ofPred_eq]
    have h0 := pacError_nonneg (bernoulliHomMeasure V p) (comaEstimate A (testOutcomes m K A)) K
    have hiff := pacError_eq_zero_iff_of_bernoulliHomMeasure (V := V) hp0 hp1
      (comaEstimate A (testOutcomes m K A)) K
    exact ⟨fun hne ↦ lt_of_le_of_ne h0 fun h ↦ hne (hiff.mp h.symm),
      fun hlt heq ↦ lt_irrefl (0 : ℝ) (by rwa [heq, pacError_self] at hlt)⟩
  rw [hevent]
  have hε1 : (0 : ℝ) < (1 - (p : ℝ)) ^ K.card := pow_pos (sub_pos.mpr hp1) K.card
  have hg : gEpsCoMa p K.card 0 + 1 ≤ Fintype.card V - K.card := by
    rw [gEpsCoMa_zero_eps]; omega
  exact coma_pac_bound hp0 hp1 K hδ0 le_rfl hε1 hg hm

end TheoremOne

/-! ### 4. Optimum Bernoulli Parameter `p_opt` -/

section OptimumParameter

/-- The optimal Bernoulli sampling probability `p_opt = 1 - (k / (k + g + 1)) ^ (1 / (g + 1))`
minimizing the per-test failure base for a given false-positive budget `g`
(`\label{eq:CoMa_pOpt}`). -/
noncomputable def comaOptP (k g : ℕ) : ℝ :=
  1 - ((k : ℝ) / ((k + g + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / ((g + 1 : ℕ) : ℝ))

theorem comaOptP_def (k g : ℕ) :
    comaOptP k g =
      1 - ((k : ℝ) / ((k + g + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / ((g + 1 : ℕ) : ℝ)) := by rfl

@[simp]
theorem comaOptP_zero (k : ℕ) :
    comaOptP k 0 = 1 / ((k + 1 : ℕ) : ℝ) := by
  rw [comaOptP_def]
  simp only [Nat.add_zero, Nat.cast_add, Nat.cast_one, zero_add]
  rw [div_self (by norm_num : (1 : ℝ) ≠ 0), Real.rpow_one]
  field_simp [(by positivity : ((k : ℝ) + 1) ≠ 0)]; ring

theorem comaOptP_pos {k : ℕ} (hk : 1 ≤ k) (g : ℕ) :
    0 < comaOptP k g := by
  rw [comaOptP_def, sub_pos]
  have hden_pos : (0 : ℝ) < ((k + g + 1 : ℕ) : ℝ) := by positivity
  have hratio_lt_one : (k : ℝ) / ((k + g + 1 : ℕ) : ℝ) < 1 := by
    rw [div_lt_one hden_pos]; exact_mod_cast (by omega : k < k + g + 1)
  exact Real.rpow_lt_one (by positivity) hratio_lt_one (by positivity)

theorem comaOptP_lt_one {k : ℕ} (hk : 1 ≤ k) (g : ℕ) :
    comaOptP k g < 1 := by
  rw [comaOptP_def, sub_lt_self_iff]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  exact Real.rpow_pos_of_pos (div_pos hk_pos (by positivity)) _

/-- `comaOptP k g` minimizes `q ↦ 1 - (1 - q) ^ k + (1 - q) ^ (g + 1 + k)` over `q ∈ (0, 1)`
for all `k ≥ 1` and `g : ℕ` (`\label{eq:CoMa_pOpt}`). -/
theorem comaOptP_minimizes {k : ℕ} (hk : 1 ≤ k) (g : ℕ) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) :
    1 - (1 - comaOptP k g) ^ k + (1 - comaOptP k g) ^ (g + 1 + k) ≤
      1 - (1 - q) ^ k + (1 - q) ^ (g + 1 + k) := by
  let u₀ : ℝ := 1 - comaOptP k g
  let f : ℝ → ℝ := fun u ↦ 1 - u ^ k + u ^ (g + 1 + k)
  let f' : ℝ → ℝ := fun u ↦ u ^ (k - 1) * (((k + g + 1 : ℕ) : ℝ) * u ^ (g + 1) - (k : ℝ))
  have hu₀_pos : 0 < u₀ := sub_pos.mpr (comaOptP_lt_one hk g)
  have hu₀_lt_one : u₀ < 1 := sub_lt_self 1 (comaOptP_pos hk g)
  have hu₀_pow : u₀ ^ (g + 1) = (k : ℝ) / ((k + g + 1 : ℕ) : ℝ) := by
    have hu₀_eq : u₀ = ((k : ℝ) / ((k + g + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / ((g + 1 : ℕ) : ℝ)) := by
      dsimp [u₀]; rw [comaOptP_def]; ring
    rw [hu₀_eq, one_div]
    exact Real.rpow_inv_natCast_pow (by positivity) (Nat.succ_ne_zero g)
  have hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x := fun x ↦ by
    have hsum := ((hasDerivAt_pow k x).const_sub (1 : ℝ)).fun_add (hasDerivAt_pow (g + 1 + k) x)
    have hpow_eq : g + 1 + k - 1 = (k - 1) + (g + 1) := by omega
    have hcoeff : -((k : ℝ) * x ^ (k - 1)) + ((g + 1 + k : ℕ) : ℝ) * x ^ (g + 1 + k - 1) =
        f' x := by
      rw [hpow_eq, pow_add]; dsimp [f']; push_cast; ring
    rwa [hcoeff] at hsum
  have hcont : Continuous f := by dsimp [f]; fun_prop
  have hden_pos : (0 : ℝ) < ((k + g + 1 : ℕ) : ℝ) := by positivity
  have hanti : AntitoneOn f (Set.Icc 0 u₀) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 u₀) hcont.continuousOn
      (fun x _ ↦ (hderiv x).hasDerivWithinAt) fun x hx ↦ ?_
    have hxIcc : x ∈ Set.Icc 0 u₀ := interior_subset hx
    have hpow_le : x ^ (g + 1) ≤ (k : ℝ) / ((k + g + 1 : ℕ) : ℝ) :=
      hu₀_pow ▸ pow_le_pow_left₀ hxIcc.1 hxIcc.2 (g + 1)
    exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hxIcc.1 _)
      (sub_nonpos.mpr ((le_div_iff₀' hden_pos).mp hpow_le))
  have hmono : MonotoneOn f (Set.Icc u₀ 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc u₀ 1) hcont.continuousOn
      (fun x _ ↦ (hderiv x).hasDerivWithinAt) fun x hx ↦ ?_
    have hxIcc : x ∈ Set.Icc u₀ 1 := interior_subset hx
    have hpow_le : (k : ℝ) / ((k + g + 1 : ℕ) : ℝ) ≤ x ^ (g + 1) :=
      hu₀_pow ▸ pow_le_pow_left₀ hu₀_pos.le hxIcc.1 (g + 1)
    exact mul_nonneg (pow_nonneg (hu₀_pos.le.trans hxIcc.1) _)
      (sub_nonneg.mpr ((div_le_iff₀' hden_pos).mp hpow_le))
  change f u₀ ≤ f (1 - q)
  rcases le_total (1 - q) u₀ with hle | hge
  · exact hanti ⟨by linarith, hle⟩ ⟨hu₀_pos.le, le_rfl⟩ hle
  · exact hmono ⟨le_rfl, hu₀_lt_one.le⟩ ⟨hge, by linarith⟩ hge

end OptimumParameter

/-! ### 5. Section III-A2 Order-Wise Analysis -/

section OrderWiseAnalysis

private lemma log_one_sub_ge_cubic {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 2 / 3) :
    -x - x ^ 2 / 2 - x ^ 3 ≤ Real.log (1 - x) := by
  let φ : ℝ → ℝ := fun t ↦ Real.log (1 - t) + t + t ^ 2 / 2 + t ^ 3
  let φ' : ℝ → ℝ := fun t ↦ -1 / (1 - t) + 1 + t + 3 * t ^ 2
  have hcont : ContinuousOn φ (Set.Icc 0 (2 / 3)) := by
    have hlog : ContinuousOn (fun t : ℝ ↦ Real.log (1 - t)) (Set.Icc 0 (2 / 3)) :=
      ContinuousOn.log (by fun_prop) fun t ht ↦ by linarith [ht.2]
    have hpoly : ContinuousOn (fun t : ℝ ↦ t + t ^ 2 / 2 + t ^ 3) (Set.Icc 0 (2 / 3)) := by
      fun_prop
    simpa [φ, add_assoc] using hlog.fun_add hpoly
  have hderiv : ∀ t ∈ interior (Set.Icc (0 : ℝ) (2 / 3)),
      HasDerivWithinAt φ (φ' t) (interior (Set.Icc 0 (2 / 3))) t := fun t ht ↦ by
    have h1t : 1 - t ≠ 0 := by linarith [(interior_subset ht).2]
    have hlog := ((hasDerivAt_id t).const_sub (1 : ℝ)).log h1t
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      simpa using (hasDerivAt_pow 2 t).div_const (2 : ℝ)
    have hcb : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * t ^ 2) t := by simpa using hasDerivAt_pow 3 t
    exact (((hlog.fun_add (hasDerivAt_id t)).fun_add hsq).fun_add hcb).hasDerivWithinAt
  have hnonneg : ∀ t ∈ interior (Set.Icc (0 : ℝ) (2 / 3)), 0 ≤ φ' t := fun t ht ↦ by
    have h1t : 0 < 1 - t := by linarith [(interior_subset ht).2]
    have h23t : 0 ≤ 2 - 3 * t := by linarith [(interior_subset ht).2]
    have hφ' : φ' t = t ^ 2 * (2 - 3 * t) / (1 - t) := by dsimp [φ']; field_simp [h1t.ne']; ring
    rw [hφ']
    exact div_nonneg (mul_nonneg (sq_nonneg t) h23t) h1t.le
  have h0 : φ 0 ≤ φ x := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (2 / 3)) hcont
    hderiv hnonneg ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0
  have hφ0 : φ 0 = 0 := by simp [φ]
  rw [hφ0] at h0; dsimp [φ] at h0; linarith

private lemma log_one_add_ge_quad {x : ℝ} (hx0 : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ Real.log (1 + x) := by
  let ψ : ℝ → ℝ := fun t ↦ Real.log (1 + t) - t + t ^ 2 / 2
  let ψ' : ℝ → ℝ := fun t ↦ 1 / (1 + t) - 1 + t
  have hcont : ContinuousOn ψ (Set.Ici 0) := by
    have hlog : ContinuousOn (fun t : ℝ ↦ Real.log (1 + t)) (Set.Ici 0) :=
      ContinuousOn.log (by fun_prop) fun t ht ↦ by linarith [show 0 ≤ t from ht]
    have hsub : ContinuousOn (fun t : ℝ ↦ t ^ 2 / 2 - t) (Set.Ici 0) := by fun_prop
    simpa [ψ, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hlog.fun_add hsub
  have hderiv : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivWithinAt ψ (ψ' t) (interior (Set.Ici 0)) t := fun t ht ↦ by
    have h1t : 1 + t ≠ 0 := by linarith [show 0 ≤ t from interior_subset ht]
    have hlog := ((hasDerivAt_id t).const_add (1 : ℝ)).log h1t
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      simpa using (hasDerivAt_pow 2 t).div_const (2 : ℝ)
    simpa [ψ, ψ'] using ((hlog.fun_sub (hasDerivAt_id t)).fun_add hsq).hasDerivWithinAt
  have hnonneg : ∀ t ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ ψ' t := fun t ht ↦ by
    have h1t : 0 < 1 + t := by linarith [show 0 ≤ t from interior_subset ht]
    have hψ' : ψ' t = t ^ 2 / (1 + t) := by dsimp [ψ']; field_simp [h1t.ne']; ring
    rw [hψ']; exact div_nonneg (sq_nonneg t) h1t.le
  have h0 : ψ 0 ≤ ψ x := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hcont
    hderiv hnonneg le_rfl hx0 hx0
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  rw [hψ0] at h0; dsimp [ψ] at h0; linarith

/-- Non-asymptotic denominator reduction (`\label{eq:Denominator_CoMA_Bound_Reduction}`):
for all `k ≥ 2`, `1 / (e * (k + 1)) ≤ (1 / k) * (1 - 1 / k) ^ k`. -/
theorem one_div_exp_mul_add_one_le_inv_mul_pow {k : ℕ} (hk : 2 ≤ k) :
    1 / (Real.exp 1 * ((k : ℝ) + 1)) ≤ (1 / (k : ℝ)) * (1 - 1 / (k : ℝ)) ^ k := by
  by_cases hk2 : k = 2
  · subst hk2
    have hexp : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    rw [div_le_iff₀ (by positivity)]; norm_num; linarith
  · have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 3 ≤ k)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    let x : ℝ := 1 / (k : ℝ)
    have hx_pos : 0 < x := by positivity
    have hx_le : x ≤ 1 / 3 := by
      dsimp [x]; rw [div_le_div_iff₀ hk_pos (by norm_num)]; linarith
    have hlog1 := log_one_sub_ge_cubic hx_pos.le (hx_le.trans (by norm_num))
    have hlog2 := log_one_add_ge_quad hx_pos.le
    have hcomb : 0 ≤ Real.log (1 - x) + x * Real.log (1 + x) + x := by
      have h13 : 0 ≤ x ^ 2 * (1 - 3 * x) / 2 :=
        div_nonneg (mul_nonneg (sq_nonneg x) (by linarith)) (by norm_num)
      nlinarith
    have hdiv : -Real.log (1 + x) ≤ 1 + (k : ℝ) * Real.log (1 - x) := by
      have hdiv0 : 0 ≤ (Real.log (1 - x) + x * Real.log (1 + x) + x) / x :=
        div_nonneg hcomb hx_pos.le
      have hsim : (Real.log (1 - x) + x * Real.log (1 + x) + x) / x =
          (k : ℝ) * Real.log (1 - x) + Real.log (1 + x) + 1 := by
        dsimp [x]; field_simp [hx_pos.ne', hk_pos.ne']
      rw [hsim] at hdiv0; linarith
    have h1x_pos : 0 < 1 - x := by linarith
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hlhs : Real.log ((k : ℝ) / ((k : ℝ) + 1)) = -Real.log (1 + x) := by
      have hfrac : (k : ℝ) / ((k : ℝ) + 1) = (1 + x)⁻¹ := by
        dsimp [x]; field_simp [hk_pos.ne', hk1_pos.ne']
      rw [hfrac, Real.log_inv]
    have hrhs : Real.log (Real.exp 1 * (1 - x) ^ k) = 1 + (k : ℝ) * Real.log (1 - x) := by
      rw [Real.log_mul (Real.exp_pos 1).ne' (pow_pos h1x_pos k).ne', Real.log_exp, Real.log_pow]
    rw [← hlhs, ← hrhs] at hdiv
    have h1 : (k : ℝ) ≤ Real.exp 1 * (1 - x) ^ k * ((k : ℝ) + 1) :=
      (div_le_iff₀ hk1_pos).mp ((Real.log_le_log_iff (div_pos hk_pos hk1_pos)
        (mul_pos (Real.exp_pos 1) (pow_pos h1x_pos k))).mp hdiv)
    rw [div_le_iff₀ (by positivity)]
    have hinv := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hk_pos.le)
    rw [inv_mul_cancel₀ hk_pos.ne'] at hinv
    calc
      (1 : ℝ) ≤ (k : ℝ)⁻¹ * (Real.exp 1 * (1 - x) ^ k * ((k : ℝ) + 1)) := hinv
      _ = (1 / (k : ℝ)) * (1 - (1 / (k : ℝ))) ^ k * (Real.exp 1 * ((k : ℝ) + 1)) := by
        dsimp [x]; field_simp [hk_pos.ne']

/-- Order-wise exact recovery bound (`\label{eq:Denominator_CoMA_Bound_Reduction}`):
for `2 ≤ #K < n`, `p = 1 / #K`, and `δ ∈ (0, 1]`,
`m ≥ e * (#K + 1) * (log n + log (1 / δ))` tests suffice for CoMa exact recovery. -/
theorem coma_exact_orderwise_bound {m : ℕ} {V : Type*} [Fintype V]
    (K : Finset V) (hk : 2 ≤ K.card) (hK : K.card < Fintype.card V)
    {p : unitInterval} (hp : (p : ℝ) = 1 / (K.card : ℝ))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hm : Real.exp 1 * ((K.card : ℝ) + 1) *
      (Real.log (Fintype.card V : ℝ) + Real.log (1 / δ)) ≤ (m : ℝ)) :
    (bernoulliTestMatrix m V p).real
        {A : Fin m → V → Bool | comaEstimate A (testOutcomes m K A) ≠ K} ≤ δ := by
  have hp0 : 0 < (p : ℝ) := by rw [hp]; positivity
  have hp1 : (p : ℝ) < 1 := by
    rw [hp, div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < K.card)
  have hnk_pos : (0 : ℝ) < ((Fintype.card V - K.card : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card V - K.card)
  have hnum_le : Real.log ((Fintype.card V - K.card : ℕ) : ℝ) + Real.log (1 / δ) ≤
      Real.log (Fintype.card V : ℝ) + Real.log (1 / δ) := by
    gcongr; exact_mod_cast Nat.sub_le (Fintype.card V) K.card
  have hnum_nonneg : 0 ≤ Real.log ((Fintype.card V - K.card : ℕ) : ℝ) + Real.log (1 / δ) :=
    add_nonneg (Real.log_natCast_nonneg _) (Real.log_nonneg ((one_le_div hδ0).mpr hδ1))
  let z : ℝ := 1 - (1 - (p : ℝ)) ^ K.card + (1 - (p : ℝ)) ^ (K.card + 1)
  have hq0 : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hz_pos : 0 < z := by
    have h1 : (1 - (p : ℝ)) ^ K.card ≤ 1 := pow_le_one₀ hq0.le (sub_lt_self 1 hp0).le
    have h2 : 0 < (1 - (p : ℝ)) ^ (K.card + 1) := pow_pos hq0 _
    dsimp [z]; linarith
  have hz_eq : 1 - z = (p : ℝ) * (1 - (p : ℝ)) ^ K.card := by dsimp [z]; rw [pow_succ']; ring
  have hden_ge : 1 / (Real.exp 1 * ((K.card : ℝ) + 1)) ≤ Real.log (1 / z) := by
    have hlog := Real.one_sub_inv_le_log_of_pos (one_div_pos.mpr hz_pos)
    rw [one_div, inv_inv, hz_eq, hp] at hlog
    exact (one_div_exp_mul_add_one_le_inv_mul_pow hk).trans (by simpa [one_div] using hlog)
  have hsuff : comaSufficientTests (Fintype.card V) K.card p 0 δ ≤ (m : ℝ) := by
    rw [comaSufficientTests_zero_eps]
    have hdiv := div_le_div₀ (hnum_nonneg.trans hnum_le) hnum_le (by positivity) hden_ge
    rw [div_div_eq_mul_div, div_one, mul_comm] at hdiv
    exact hdiv.trans hm
  exact coma_exact_recovery_bound hp0 hp1 K hδ0 hK hsuff

/-- Numerator-and-denominator reduction of `comaSufficientTests`
(`\label{eq:CoMa_Bound_geps_numreduce}`):
uses `choose N r ≤ (e * N / r) ^ r` and `log (1 / (1 - z)) ≥ z`. -/
theorem comaSufficientTests_le_numreduce {n k : ℕ} {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {ε δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hg : gEpsCoMa p k ε + 1 ≤ n - k) :
    comaSufficientTests n k p ε δ ≤
      (((gEpsCoMa p k ε + 1 : ℕ) : ℝ) *
          Real.log (((n - k : ℕ) : ℝ) / ((gEpsCoMa p k ε + 1 : ℕ) : ℝ)) +
        ((gEpsCoMa p k ε + 1 : ℕ) : ℝ) + Real.log (1 / δ)) /
        ((1 - (p : ℝ)) ^ k * (1 - (1 - (p : ℝ)) ^ (gEpsCoMa p k ε + 1))) := by
  let g := gEpsCoMa p k ε
  let r := g + 1
  let N := n - k
  have hr_pos : 0 < (r : ℝ) := by positivity
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hchoose_pos : 0 < (N.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hg
  have hchoose_le : (N.choose r : ℝ) ≤ ((N : ℝ) / (r : ℝ)) ^ r * Real.exp (r : ℝ) := by
    have h1 : (N.choose r : ℝ) ≤ (N : ℝ) ^ r / (Nat.factorial r : ℝ) := Nat.choose_le_pow_div r N
    have h2 : (r : ℝ) ^ r / (Nat.factorial r : ℝ) ≤ Real.exp (r : ℝ) :=
      Real.pow_div_factorial_le_exp (x := (r : ℝ)) (Nat.cast_nonneg r) r
    have hsplit : (N : ℝ) ^ r / (Nat.factorial r : ℝ) =
        ((N : ℝ) / (r : ℝ)) ^ r * ((r : ℝ) ^ r / (Nat.factorial r : ℝ)) := by
      rw [div_pow]; field_simp [(pow_pos hr_pos r).ne']
    rw [hsplit] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (pow_nonneg (by positivity) r))
  have hlog_choose : Real.log (N.choose r : ℝ) ≤
      (r : ℝ) * Real.log ((N : ℝ) / (r : ℝ)) + (r : ℝ) := by
    have hlog := (Real.log_le_log_iff hchoose_pos
      (mul_pos (pow_pos (div_pos hN_pos hr_pos) r) (Real.exp_pos _))).mpr hchoose_le
    rwa [Real.log_mul (pow_pos (div_pos hN_pos hr_pos) r).ne' (Real.exp_pos _).ne',
      Real.log_pow, Real.log_exp] at hlog
  have hq0 : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hq1 : 1 - (p : ℝ) < 1 := sub_lt_self 1 hp0
  let w : ℝ := 1 - (1 - (p : ℝ)) ^ k + (1 - (p : ℝ)) ^ (g + k + 1)
  have hw_pos : 0 < w := by
    have h1 : (1 - (p : ℝ)) ^ k ≤ 1 := pow_le_one₀ hq0.le hq1.le
    have h2 : 0 < (1 - (p : ℝ)) ^ (g + k + 1) := pow_pos hq0 _
    dsimp [w]; linarith
  have hw_sub : 1 - w = (1 - (p : ℝ)) ^ k * (1 - (1 - (p : ℝ)) ^ r) := by
    have hexp : g + k + 1 = k + r := by omega
    dsimp [w]; rw [hexp, pow_add]; ring
  have hden_ge : (1 - (p : ℝ)) ^ k * (1 - (1 - (p : ℝ)) ^ r) ≤ Real.log (1 / w) := by
    have hlog := Real.one_sub_inv_le_log_of_pos (one_div_pos.mpr hw_pos)
    rw [one_div, inv_inv, hw_sub] at hlog
    simpa [one_div] using hlog
  have hden_pos : 0 < (1 - (p : ℝ)) ^ k * (1 - (1 - (p : ℝ)) ^ r) :=
    mul_pos (pow_pos hq0 k) (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega)))
  have hnum_le : Real.log (N.choose r : ℝ) + Real.log (1 / δ) ≤
      (r : ℝ) * Real.log ((N : ℝ) / (r : ℝ)) + (r : ℝ) + Real.log (1 / δ) := by linarith
  have hnum_nonneg :
      0 ≤ (r : ℝ) * Real.log ((N : ℝ) / (r : ℝ)) + (r : ℝ) + Real.log (1 / δ) := by
    have h1 : 1 ≤ N.choose r := Nat.one_le_iff_ne_zero.mpr (Nat.choose_pos hg).ne'
    have h2 : 0 ≤ Real.log (N.choose r : ℝ) := Real.log_nonneg (by exact_mod_cast h1)
    have h3 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
    linarith
  rw [comaSufficientTests_def]
  exact div_le_div₀ hnum_nonneg hnum_le hden_pos hden_ge

/-- Lower bound on the second denominator factor (`\label{eq:CoMa_geps_reduce_den_approx}`):
for `2 ≤ k` and `g + 1 ≤ k`, `(g + 1) / (2 * k) ≤ 1 - (1 - 1 / k) ^ (g + 1)`. -/
theorem one_sub_one_sub_inv_pow_ge_div_two {k g : ℕ} (hk : 2 ≤ k) (hg : g + 1 ≤ k) :
    ((g + 1 : ℕ) : ℝ) / (2 * (k : ℝ)) ≤ 1 - (1 - 1 / (k : ℝ)) ^ (g + 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  let x : ℝ := 1 / (k : ℝ)
  let y : ℝ := ((g + 1 : ℕ) : ℝ) / (k : ℝ)
  have hx_le_one : x ≤ 1 := by
    dsimp [x]; rw [div_le_one hk_pos]; exact_mod_cast (by omega : 1 ≤ k)
  have hy_nonneg : 0 ≤ y := by positivity
  have hy_le_one : y ≤ 1 := by dsimp [y]; rw [div_le_one hk_pos]; exact_mod_cast hg
  have hexp1 : (1 - x) ^ (g + 1) ≤ Real.exp (-y) := by
    have hpow := pow_le_pow_left₀ (sub_nonneg.mpr hx_le_one) (Real.one_sub_le_exp_neg x) (g + 1)
    rw [← Real.exp_nat_mul] at hpow
    have harg : ((g + 1 : ℕ) : ℝ) * (-x) = -y := by dsimp [x, y]; ring
    rwa [harg] at hpow
  have hexp2 : Real.exp (-y) ≤ 1 / (y + 1) := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by positivity) (Real.add_one_le_exp y)
  have hy_div : y / 2 ≤ 1 - 1 / (y + 1) := by
    have h1y : 0 < y + 1 := by positivity
    have hrew : 1 - 1 / (y + 1) = y / (y + 1) := by field_simp [h1y.ne']; ring
    rw [hrew]; exact div_le_div_of_nonneg_left hy_nonneg h1y (by linarith)
  have hy2 : y / 2 = ((g + 1 : ℕ) : ℝ) / (2 * (k : ℝ)) := by dsimp [y]; ring
  linarith

/-- Order-wise approximate-recovery bound combining `comaSufficientTests_le_numreduce` and
`one_sub_one_sub_inv_pow_ge_div_two` when `p = 1 / #K` and `gEpsCoMa p #K ε + 1 ≤ #K`. -/
theorem coma_approx_orderwise_bound {m : ℕ} {V : Type*} [Fintype V]
    (K : Finset V) (hk : 2 ≤ K.card) {p : unitInterval} (hp : (p : ℝ) = 1 / (K.card : ℝ))
    {ε δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε < (1 - (p : ℝ)) ^ K.card)
    (hg_le_k : gEpsCoMa p K.card ε + 1 ≤ K.card)
    (hg_le_nk : gEpsCoMa p K.card ε + 1 ≤ Fintype.card V - K.card)
    (hm : 2 * (K.card : ℝ) / (1 - 1 / (K.card : ℝ)) ^ K.card *
      (Real.log ((Fintype.card V : ℝ) / ((gEpsCoMa p K.card ε + 1 : ℕ) : ℝ)) + 1 +
        Real.log (1 / δ) / ((gEpsCoMa p K.card ε + 1 : ℕ) : ℝ)) ≤ (m : ℝ)) :
    (bernoulliTestMatrix m V p).real {A : Fin m → V → Bool |
      ε < pacError (bernoulliHomMeasure V p) (comaEstimate A (testOutcomes m K A)) K} ≤ δ := by
  have hp0 : 0 < (p : ℝ) := by rw [hp]; positivity
  have hp1 : (p : ℝ) < 1 := by
    rw [hp, div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < K.card)
  let r := gEpsCoMa p K.card ε + 1
  have hr_pos : 0 < (r : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (K.card : ℝ) := by positivity
  have hnk_pos : (0 : ℝ) < ((Fintype.card V - K.card : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card V - K.card)
  have hnum_le : (r : ℝ) * Real.log (((Fintype.card V - K.card : ℕ) : ℝ) / (r : ℝ)) +
      (r : ℝ) + Real.log (1 / δ) ≤
      (r : ℝ) * Real.log ((Fintype.card V : ℝ) / (r : ℝ)) + (r : ℝ) + Real.log (1 / δ) := by
    gcongr; exact_mod_cast Nat.sub_le (Fintype.card V) K.card
  have hnum_nonneg : 0 ≤ (r : ℝ) * Real.log ((Fintype.card V : ℝ) / (r : ℝ)) +
      (r : ℝ) + Real.log (1 / δ) := by
    have hr_le_n : (r : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast (by omega : r ≤ Fintype.card V)
    have hlog1 : 0 ≤ Real.log ((Fintype.card V : ℝ) / (r : ℝ)) :=
      Real.log_nonneg ((one_le_div hr_pos).mpr hr_le_n)
    have hlog2 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
    nlinarith
  have hpow_pos : 0 < (1 - 1 / (K.card : ℝ)) ^ K.card := by
    have hlt : 1 / (K.card : ℝ) < 1 := by
      rw [div_lt_one hk_pos]; exact_mod_cast (by omega : 1 < K.card)
    exact pow_pos (sub_pos.mpr hlt) K.card
  have hden_ge : (1 - 1 / (K.card : ℝ)) ^ K.card * ((r : ℝ) / (2 * (K.card : ℝ))) ≤
      (1 - (p : ℝ)) ^ K.card * (1 - (1 - (p : ℝ)) ^ r) := by
    rw [hp]
    exact mul_le_mul_of_nonneg_left (one_sub_one_sub_inv_pow_ge_div_two hk hg_le_k) hpow_pos.le
  have hred := comaSufficientTests_le_numreduce (n := Fintype.card V) (k := K.card) hp0 hp1
    hδ0 hδ1 hg_le_nk
  have hdiv := div_le_div₀ hnum_nonneg hnum_le (by positivity) hden_ge
  have heq_rhs :
      ((r : ℝ) * Real.log ((Fintype.card V : ℝ) / (r : ℝ)) + (r : ℝ) + Real.log (1 / δ)) /
          ((1 - 1 / (K.card : ℝ)) ^ K.card * ((r : ℝ) / (2 * (K.card : ℝ)))) =
        2 * (K.card : ℝ) / (1 - 1 / (K.card : ℝ)) ^ K.card *
          (Real.log ((Fintype.card V : ℝ) / (r : ℝ)) + 1 + Real.log (1 / δ) / (r : ℝ)) := by
    field_simp [hr_pos.ne', hk_pos.ne', hpow_pos.ne']
  exact coma_pac_bound hp0 hp1 K hδ0 hε0 hε1 hg_le_nk
    (hred.trans (hdiv.trans (heq_rhs.le.trans hm)))

/-- Exponential-constant form of `coma_approx_orderwise_bound`
(`\label{eq:CoMa_approx_asymptotic}` with `1 / (1 - 1 / k) ^ k ≤ e * (k + 1) / k`):
for `2 ≤ #K`, `p = 1 / #K`, and `gEpsCoMa p #K ε + 1 ≤ min #K (n - #K)`,
`m ≥ 2 * e * (#K + 1) * (log (n / (g_ε + 1)) + 1 + log (1 / δ) / (g_ε + 1))` tests suffice. -/
theorem coma_approx_orderwise_bound_exp {m : ℕ} {V : Type*} [Fintype V]
    (K : Finset V) (hk : 2 ≤ K.card) {p : unitInterval} (hp : (p : ℝ) = 1 / (K.card : ℝ))
    {ε δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε < (1 - (p : ℝ)) ^ K.card)
    (hg_le_k : gEpsCoMa p K.card ε + 1 ≤ K.card)
    (hg_le_nk : gEpsCoMa p K.card ε + 1 ≤ Fintype.card V - K.card)
    (hm : 2 * Real.exp 1 * ((K.card : ℝ) + 1) *
      (Real.log ((Fintype.card V : ℝ) / ((gEpsCoMa p K.card ε + 1 : ℕ) : ℝ)) + 1 +
        Real.log (1 / δ) / ((gEpsCoMa p K.card ε + 1 : ℕ) : ℝ)) ≤ (m : ℝ)) :
    (bernoulliTestMatrix m V p).real {A : Fin m → V → Bool |
      ε < pacError (bernoulliHomMeasure V p) (comaEstimate A (testOutcomes m K A)) K} ≤ δ := by
  let r := gEpsCoMa p K.card ε + 1
  have hr_pos : 0 < (r : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (K.card : ℝ) := by positivity
  have hpow_pos : 0 < (1 - 1 / (K.card : ℝ)) ^ K.card := by
    have hlt : 1 / (K.card : ℝ) < 1 := by
      rw [div_lt_one hk_pos]; exact_mod_cast (by omega : 1 < K.card)
    exact pow_pos (sub_pos.mpr hlt) K.card
  have hbound : 2 * (K.card : ℝ) / (1 - 1 / (K.card : ℝ)) ^ K.card ≤
      2 * Real.exp 1 * ((K.card : ℝ) + 1) := by
    have hmul : 1 / (Real.exp 1 * ((K.card : ℝ) + 1)) * (K.card : ℝ) ≤
        (1 - 1 / (K.card : ℝ)) ^ K.card := by
      have h1 := mul_le_mul_of_nonneg_right (one_div_exp_mul_add_one_le_inv_mul_pow hk) hk_pos.le
      have heq : (1 / (K.card : ℝ)) * (1 - 1 / (K.card : ℝ)) ^ K.card * (K.card : ℝ) =
          (1 - 1 / (K.card : ℝ)) ^ K.card := by field_simp [hk_pos.ne']
      rwa [heq] at h1
    rw [div_le_iff₀ hpow_pos]
    calc
      2 * (K.card : ℝ) = 2 * (Real.exp 1 * ((K.card : ℝ) + 1)) *
          (1 / (Real.exp 1 * ((K.card : ℝ) + 1)) * (K.card : ℝ)) := by
        field_simp [(Real.exp_pos 1).ne', (by positivity : ((K.card : ℝ) + 1) ≠ 0)]
      _ ≤ 2 * Real.exp 1 * ((K.card : ℝ) + 1) * (1 - 1 / (K.card : ℝ)) ^ K.card := by
        have hpos : 0 ≤ 2 * (Real.exp 1 * ((K.card : ℝ) + 1)) := by positivity
        linarith [mul_le_mul_of_nonneg_left hmul hpos]
  have hfac_nonneg :
      0 ≤ Real.log ((Fintype.card V : ℝ) / (r : ℝ)) + 1 + Real.log (1 / δ) / (r : ℝ) := by
    have hr_le_n : (r : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast (by omega : r ≤ Fintype.card V)
    have h1 : 0 ≤ Real.log ((Fintype.card V : ℝ) / (r : ℝ)) :=
      Real.log_nonneg ((one_le_div hr_pos).mpr hr_le_n)
    have h2 : 0 ≤ Real.log (1 / δ) / (r : ℝ) :=
      div_nonneg (Real.log_nonneg ((one_le_div hδ0).mpr hδ1)) hr_pos.le
    linarith
  exact coma_approx_orderwise_bound K hk hp hδ0 hδ1 hε0 hε1 hg_le_k hg_le_nk
    ((mul_le_mul_of_nonneg_right hbound hfac_nonneg).trans hm)

/-- Asymptotic limit `(1 - 1 / k) ^ k → exp (-1)` used in the large-`k` order-wise analysis
(`\label{eq:CoMa_approx_asymptotic}`). -/
theorem tendsto_one_sub_inv_pow_exp_neg_one :
    Filter.Tendsto (fun k : ℕ ↦ (1 - 1 / (k : ℝ)) ^ k) Filter.atTop (nhds (Real.exp (-1))) := by
  have hbound : ∀ᶠ k : ℕ in Filter.atTop,
      Real.exp (-1 - 1 / (2 * (k : ℝ)) - 1 / (k : ℝ) ^ 2) ≤ (1 - 1 / (k : ℝ)) ^ k ∧
        (1 - 1 / (k : ℝ)) ^ k ≤ Real.exp (-1) := by
    rw [Filter.eventually_atTop]
    refine ⟨2, fun k hk ↦ ?_⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    let x : ℝ := 1 / (k : ℝ)
    have hx_pos : 0 < x := by positivity
    have hx_le : x ≤ 2 / 3 := by
      dsimp [x]; rw [div_le_div_iff₀ hk_pos (by norm_num)]
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hlog_ge := log_one_sub_ge_cubic hx_pos.le hx_le
    have h1x_pos : 0 < 1 - x := by linarith
    have hlog_le : Real.log (1 - x) ≤ -x := by linarith [Real.log_le_sub_one_of_pos h1x_pos]
    rw [show (1 - 1 / (k : ℝ)) ^ k = Real.exp ((k : ℝ) * Real.log (1 - x)) by
      rw [← Real.log_pow, Real.exp_log (pow_pos h1x_pos k)]]
    refine ⟨Real.exp_le_exp.mpr ?_, Real.exp_le_exp.mpr ?_⟩
    · have hmul := mul_le_mul_of_nonneg_left hlog_ge hk_pos.le
      have hrew :
          (k : ℝ) * (-x - x ^ 2 / 2 - x ^ 3) = -1 - 1 / (2 * (k : ℝ)) - 1 / (k : ℝ) ^ 2 := by
        dsimp [x]; field_simp [hk_pos.ne']
      rwa [hrew] at hmul
    · have hmul := mul_le_mul_of_nonneg_left hlog_le hk_pos.le
      have hrew : (k : ℝ) * (-x) = -1 := by dsimp [x]; field_simp [hk_pos.ne']
      rwa [hrew] at hmul
  have hlower :
      Filter.Tendsto (fun k : ℕ ↦ Real.exp (-1 - 1 / (2 * (k : ℝ)) - 1 / (k : ℝ) ^ 2))
        Filter.atTop (nhds (Real.exp (-1))) := by
    have hinv : Filter.Tendsto (fun k : ℕ ↦ 1 / (k : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h1 : Filter.Tendsto (fun k : ℕ ↦ 1 / (2 * (k : ℝ))) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    have h2 : Filter.Tendsto (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) Filter.atTop (nhds 0) := by
      simpa [one_div, sq] using hinv.mul hinv
    have hlim : Filter.Tendsto (fun k : ℕ ↦ -1 - 1 / (2 * (k : ℝ)) - 1 / (k : ℝ) ^ 2)
        Filter.atTop (nhds (-1 : ℝ)) := by simpa using (tendsto_const_nhds.sub h1).sub h2
    exact (Real.continuous_exp.tendsto (-1)).comp hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

end OrderWiseAnalysis

end Papers.arxiv_2412_00466

end
