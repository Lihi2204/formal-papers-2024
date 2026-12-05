module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Baiocchi, Asmad Razzaque,
   "Asymptotic analysis of sum-rate under SIC", arXiv:2405.12937 (v2),
   https://arxiv.org/abs/2405.12937. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.ExponentialOrderStat
public import PaperLib.Probability.Distributions.MonotonePushforward
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.Data.Fin.Tuple.OrderStatistic
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# System Model, Rényi Representation, and Capture Baseline for SIC Sum-Rate

This module formalizes the system model, power-control calibration, successive interference
cancellation (SIC) and capture-only decoding rules, finite-$n$ Rényi representation, exact moments
and Laplace transform, capture-only sum-rate asymptotics, and statement-discrepancy witnesses of
Andrea Baiocchi and Asmad Razzaque, *"Asymptotic analysis of sum-rate under SIC"*
(`arXiv:2405.12937v2`), under standard Lean axioms. All indices on `Fin n` are 0-based.

## Main declarations

- Channel & calibration (Section II): `spectralEfficiency`, `spectralEfficiency_def`,
  `spectralEfficiency_pos`, `slotDuration`, `slotDuration_def`, `outageConst`, `outageConst_def`,
  `outageConst_pos`, `outageConst_nonneg`, `exp_neg_outageConst`, `targetAvgSNR`,
  `targetAvgSNR_def`, `targetAvgSNR_pos`, `receivedSignal`, `receivedSignal_def`,
  `receivedSignal_apply`, `integral_norm_sq_of_hasLaw_stdComplexGaussian`,
  `measureReal_singleUser_snr_ge`.
- SIC & capture (Section II): `sicSNIR`, `sicSNIR_def`, `sicSNIR_apply`,
  `sicSNIR_descendingSort`, `sicDecodedUpTo`, `sicDecodedUpTo_def`, `sicDecodedUpTo_iff`,
  `sicDecodedCount`, `sicDecodedCount_def`, `sicDecodedCount_le`, `le_sicDecodedCount_iff_of_le`,
  `le_sicDecodedCount_iff`, `measurable_sicDecodedCount`, `meanDecodedSICLaw`,
  `meanDecodedSICLaw_def`, `meanDecodedSIC`, `meanDecodedSIC_def`,
  `meanDecodedSIC_eq_iid_complexGaussian`, `sumRateSIC`, `sumRateSIC_def`, `captureSNIR`,
  `captureSNIR_def`, `captureSNIR_apply`, `captureDecoded`, `captureDecoded_def`,
  `captureDecoded_iff`, `captureDecodedCount`, `captureDecodedCount_def`, `captureDecodedCount_le`,
  `measurable_captureDecodedCount`, `meanDecodedCapture`, `meanDecodedCapture_def`,
  `meanDecodedCapture_eq_iid_complexGaussian`, `sumRateCapture`, `sumRateCapture_def`.
- Rényi representation (Section IV, Theorem 1; Appendix D): `bCoeff`, `bCoeff_def`,
  `bCoeff_apply_lt`, `bCoeff_apply_le`, `sicVarV`, `sicVarV_def`, `sicVarV_apply`,
  `measurable_sicVarV`, `sicVarVDecodedUpTo`, `sicVarVDecodedUpTo_def`, `sicVarVDecodedUpTo_iff`,
  `sicVarVDecodedCount`, `sicVarVDecodedCount_def`, `sicVarVDecodedCount_le`,
  `le_sicVarVDecodedCount_iff_of_le`, `le_sicVarVDecodedCount_iff`,
  `measurable_sicVarVDecodedCount`, `sicSNIR_renyiDescending_ge_iff`,
  `sicDecodedUpTo_renyiDescending_iff`, `sicDecodedCount_renyiDescending_eq`,
  `measureReal_sicDecodedUpTo_eq_sicVarVDecodedUpTo`,
  `map_sicDecodedCount_eq_sicVarVDecodedCount`, `meanDecodedSIC_eq_integral_sicVarVDecodedCount`.
- Moments, Laplace transform, and weakest node: `memLp_sicVarV`, `integral_sicVarV`,
  `sum_bCoeff_eq`, `integral_sicVarV_eq`, `variance_sicVarV`, `sum_bCoeff_sq_eq`,
  `variance_sicVarV_eq`, `integrable_exp_neg_mul_sicVarV`, `integral_exp_neg_mul_sicVarV`,
  `integral_exp_neg_mul_sicVarV_zero`, `measureReal_sicVarV_last_ge`,
  `measureReal_sicVarV_last_ge_outageConst`.
- Capture baseline (Section IV, Theorem 4): `meanDecodedCapture_eq`,
  `meanDecodedCapture_eq_of_one_lt`, `meanDecodedCapture_outageConst_eq`, `tendsto_sumRateCapture`,
  `tendsto_sumRateCapture_outageConst`, `captureAsymptoticSumRate_le`,
  `captureAsymptoticSumRate_one`.
- Counterexample witnesses: `erratum_eq_10_omits_prefix_sum`, `erratum_eq_10_decoded_mismatch`,
  `erratum_vj_not_nonneg`, `erratum_eq_61_62_omits_prefix_terms`, `erratum_eq_79_missing_one`.

## Source correspondence

- `paper_v2.tex` (`arXiv:2405.12937v2`):
  - Section II (System Model), Eqs. (1)–(9): channel calibration, SIC, capture-only rules.
  - Section IV (Asymptotic Analysis: Theorem 1, Eqs. (13)–(15), weakest-packet tail probability)
    and Appendices D–E (Proofs of Theorems 1 and 2, Eqs. (74)–(88) and the closed-form variance):
    Rényi equivalence, moments, Laplace transform, weakest node.
  - Section IV (Theorem 4, Eqs. (27)–(28)): capture-only exact mean and asymptotic sum-rate.

## Formalization notes

1. Theorem 1, Eq. (13) writes $V_j = \sum_{k=j}^n b_{jk} X_k$, omitting the $k < j$ prefix terms
   $-\gamma \xi X_k$ derived in Appendix D, Eq. (85) (`erratum_eq_10_omits_prefix_sum`,
   `erratum_eq_10_decoded_mismatch`).
2. Theorem 1 introduces $V_j$ as non-negative random variables, whereas the strongest-node variable
   $V_1$ (`0`-based `V_0`) satisfies $V_1 < 0$ with positive probability for
   $n = 2, \gamma = 2, \xi = 0$ (`erratum_vj_not_nonneg`).
3. Appendix D, Eqs. (86)–(87) write $\mathbb{E}[V_j] = \sum_{k=j}^n b_{jk}$ and
   $\mathrm{Var}(V_j) = \sum_{k=j}^n b_{jk}^2$, omitting $k < j$ when $\xi \ne 0$
   (`erratum_eq_61_62_omits_prefix_terms`).
4. The closed-form variance display in Appendix E writes $n - j + (j - 1)\xi^2$ instead of
   $n - j + 1 + (j - 1)\xi^2$ in $1$-based indexing
   (`sum_bCoeff_sq_eq`, `erratum_eq_79_missing_one`).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2405_12937

/-! ### 1. Channel, Slot Duration, and Outage Calibration -/

section ChannelAndCalibration

/-- Spectral efficiency $\log_2(1 + \gamma) = \log(1 + \gamma) / \log 2$ at target SNIR $\gamma$. -/
def spectralEfficiency (γ : ℝ) : ℝ := Real.log (1 + γ) / Real.log 2

/-- Definitional expansion of `spectralEfficiency`. -/
theorem spectralEfficiency_def (γ : ℝ) : spectralEfficiency γ = Real.log (1 + γ) / Real.log 2 := rfl

/-- `spectralEfficiency γ` is strictly positive whenever `0 < γ`. -/
theorem spectralEfficiency_pos {γ : ℝ} (hγ : 0 < γ) : 0 < spectralEfficiency γ :=
  div_pos (Real.log_pos (by linarith)) (Real.log_pos (by norm_num))

/-- Packet slot duration $T(\gamma) = L / (W \log_2(1 + \gamma))$. -/
def slotDuration (L W γ : ℝ) : ℝ := L / (W * spectralEfficiency γ)

/-- Definitional expansion of `slotDuration`. -/
theorem slotDuration_def (L W γ : ℝ) : slotDuration L W γ = L / (W * spectralEfficiency γ) := rfl

/-- Single-user outage calibration constant $c(\varepsilon) = -\log(1 - \varepsilon)$. -/
def outageConst (ε : ℝ) : ℝ := -Real.log (1 - ε)

/-- Definitional expansion of `outageConst`. -/
theorem outageConst_def (ε : ℝ) : outageConst ε = -Real.log (1 - ε) := rfl

/-- `outageConst ε` is strictly positive for `ε ∈ Set.Ioo 0 1`. -/
theorem outageConst_pos {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) : 0 < outageConst ε :=
  neg_pos.mpr (Real.log_neg (by linarith [hε.2]) (by linarith [hε.1]))

/-- `outageConst ε` is nonnegative for `ε ∈ Set.Ico 0 1`. -/
theorem outageConst_nonneg {ε : ℝ} (hε : ε ∈ Set.Ico 0 1) : 0 ≤ outageConst ε :=
  neg_nonneg.mpr (Real.log_nonpos (by linarith [hε.2]) (by linarith [hε.1]))

/-- Exponential identity $\exp(-c(\varepsilon)) = 1 - \varepsilon$ for $\varepsilon < 1$. -/
@[simp, grind =]
theorem exp_neg_outageConst {ε : ℝ} (hε : ε < 1) : Real.exp (-outageConst ε) = 1 - ε := by
  rw [outageConst_def, neg_neg]; exact Real.exp_log (sub_pos.mpr hε)

/-- Target average received SNR $S_0(\varepsilon, \gamma) = \gamma / (-\log(1 - \varepsilon))$. -/
def targetAvgSNR (ε γ : ℝ) : ℝ := γ / outageConst ε

/-- Definitional expansion of `targetAvgSNR`. -/
theorem targetAvgSNR_def (ε γ : ℝ) : targetAvgSNR ε γ = γ / outageConst ε := rfl

/-- `targetAvgSNR ε γ` is strictly positive for `ε ∈ Set.Ioo 0 1` and `0 < γ`. -/
theorem targetAvgSNR_pos {ε γ : ℝ} (hε : ε ∈ Set.Ioo 0 1) (hγ : 0 < γ) :
    0 < targetAvgSNR ε γ := div_pos hγ (outageConst_pos hε)

/-- Received symbol at position $i \in \mathrm{Fin}\,\ell$ for $n$ concurrent transmitters. -/
def receivedSignal {n ℓ : ℕ} (P : Fin n → ℝ) (h : Fin n → ℂ) (S : Fin n → Fin ℓ → ℂ)
    (Z : Fin ℓ → ℂ) (i : Fin ℓ) : ℂ :=
  (∑ j : Fin n, ((√(P j) : ℝ) : ℂ) * h j * S j i) + Z i

/-- Functional unfolding of `receivedSignal`. -/
theorem receivedSignal_def {n ℓ : ℕ} (P : Fin n → ℝ) (h : Fin n → ℂ) (S : Fin n → Fin ℓ → ℂ)
    (Z : Fin ℓ → ℂ) :
    receivedSignal P h S Z = fun i ↦ (∑ j : Fin n, ((√(P j) : ℝ) : ℂ) * h j * S j i) + Z i := rfl

/-- Pointwise evaluation of `receivedSignal`. -/
@[simp, grind =]
theorem receivedSignal_apply {n ℓ : ℕ} (P : Fin n → ℝ) (h : Fin n → ℂ) (S : Fin n → Fin ℓ → ℂ)
    (Z : Fin ℓ → ℂ) (i : Fin ℓ) :
    receivedSignal P h S Z i = (∑ j : Fin n, ((√(P j) : ℝ) : ℂ) * h j * S j i) + Z i := rfl

/-- Normalization of Rayleigh fading channel gain: $\mathbb{E}[\|h\|^2] = 1$. -/
theorem integral_norm_sq_of_hasLaw_stdComplexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {h : Ω → ℂ} (hh : HasLaw h stdComplexGaussianMeasure P) :
    ∫ ω, ‖h ω‖ ^ 2 ∂P = 1 := by
  rw [show (fun ω ↦ ‖h ω‖ ^ 2) = (fun z : ℂ ↦ ‖z‖ ^ 2) ∘ h from rfl,
    hh.integral_comp (f := fun z : ℂ ↦ ‖z‖ ^ 2) (by fun_prop)]
  exact integral_norm_sq_stdComplexGaussianMeasure

/-- Single-user outage calibration: when `P₀ = P_N * targetAvgSNR ε γ`, the single-user SNR
exceeds $\gamma$ with probability $1 - \varepsilon$. -/
theorem measureReal_singleUser_snr_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → ℂ} {ε γ P_N P₀ : ℝ} (hε : ε ∈ Set.Ioo 0 1) (hγ : 0 < γ) (hPN : 0 < P_N)
    (hP₀ : P₀ = P_N * targetAvgSNR ε γ) (hh : HasLaw h stdComplexGaussianMeasure P) :
    P.real {ω | γ ≤ (P₀ * ‖h ω‖ ^ 2) / P_N} = 1 - ε := by
  have hc : 0 < outageConst ε := outageConst_pos hε
  have hevent : {ω | γ ≤ (P₀ * ‖h ω‖ ^ 2) / P_N} = {ω | outageConst ε ≤ ‖h ω‖ ^ 2} := by
    ext ω; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hP₀, targetAvgSNR_def,
      show P_N * (γ / outageConst ε) * ‖h ω‖ ^ 2 / P_N = γ * ‖h ω‖ ^ 2 / outageConst ε by
        field_simp [hPN.ne', hc.ne'], le_div_iff₀ hc]
    exact ⟨fun hle ↦ le_of_mul_le_mul_left (by linarith) hγ,
      fun hle ↦ mul_le_mul_of_nonneg_left hle hγ.le⟩
  have hsq : HasLaw (fun ω ↦ ‖h ω‖ ^ 2) (expMeasure 1) P :=
    (HasLaw.mk (by fun_prop : Measurable fun z : ℂ ↦ ‖z‖ ^ 2).aemeasurable
      map_norm_sq_stdComplexGaussianMeasure).fun_comp hh
  rw [hevent, hsq.measureReal_eq (p := fun y : ℝ ↦ outageConst ε ≤ y) measurableSet_Ici]
  change (expMeasure 1).real (Set.Ici (outageConst ε)) = 1 - ε
  rw [measureReal_congr (Ioi_ae_eq_Ici (μ := expMeasure 1) (a := outageConst ε)).symm,
    TauCeti.Probability.measureReal_Ioi_expMeasure one_pos (outageConst ε),
    ite_eq_left hc.le, one_mul, exp_neg_outageConst hε.2]

end ChannelAndCalibration

/-! ### 2. SIC and Capture SNIR, Decoded Counts, and Sum-Rate -/

section SICAndCapture

private lemma supCount_le (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (Finset.range (n + 1)).sup (fun m ↦ if P m then m else 0) ≤ n := by
  refine Finset.sup_le fun m hm ↦ ?_
  split_ifs
  · exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  · exact Nat.zero_le n

private lemma le_supCount_iff {n m : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (hP0 : P 0) (hanti : ∀ {a b : ℕ}, a ≤ b → P b → P a) :
    m ≤ (Finset.range (n + 1)).sup (fun k ↦ if P k then k else 0) ↔ m ≤ n ∧ P m := by
  constructor
  · intro hm; refine ⟨hm.trans (supCount_le n P), ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | _
    · exact hP0
    · obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup (Finset.range (n + 1))
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ (fun k ↦ if P k then k else 0)
      rw [hk] at hm; split_ifs at hm with hPk
      · exact hanti hm hPk
      · omega
  · rintro ⟨hmn, hPm⟩
    have hle := Finset.le_sup (f := fun k ↦ if P k then k else 0)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hmn))
    rwa [ite_eq_left hPm] at hle

private lemma measurable_finset_sup_ite {α : Type*} [MeasurableSpace α] (s : Finset ℕ)
    (P : α → ℕ → Prop) [∀ x m, Decidable (P x m)] (hP : ∀ m, MeasurableSet {x : α | P x m}) :
    Measurable (fun x : α ↦ s.sup fun m ↦ if P x m then m else 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    have hfun : (fun x : α ↦ (insert a s).sup fun m ↦ if P x m then m else 0) =
        fun x ↦ max (if P x a then a else 0) (s.sup fun m ↦ if P x m then m else 0) := by
      funext x; exact Finset.sup_insert
    rw [hfun]; exact (Measurable.ite (hP a) measurable_const measurable_const).max ih

private lemma measurableSet_forall_lt {n : ℕ} (m : ℕ) (f : Fin n → (Fin n → ℝ) → ℝ)
    (hf : ∀ j, Measurable (f j)) (bound : ℝ) :
    MeasurableSet {x : Fin n → ℝ | ∀ j : Fin n, (j : ℕ) < m → bound ≤ f j x} := by
  have heq : {x : Fin n → ℝ | ∀ j : Fin n, (j : ℕ) < m → bound ≤ f j x} =
      ⋂ j : Fin n, ⋂ (_ : (j : ℕ) < m), {x : Fin n → ℝ | bound ≤ f j x} := by ext x; simp
  rw [heq]; exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_le measurable_const (hf j)

private lemma measurable_descendingSort (n : ℕ) :
    Measurable (Tuple.descendingSort : (Fin n → ℝ) → (Fin n → ℝ)) := by
  have hfun : (Tuple.descendingSort : (Fin n → ℝ) → (Fin n → ℝ)) =
      fun x k ↦ TauCeti.orderStatistic k.rev x := by
    funext x k; exact Tuple.descendingSort_apply_eq_orderStatistic_rev x k
  rw [hfun]; exact measurable_pi_iff.mpr fun k ↦ TauCeti.measurable_orderStatistic k.rev

private lemma integral_natCast_comp_iid_complexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {h : Fin n → Ω → ℂ} (hindep : iIndepFun h P)
    (hlaw : ∀ i, HasLaw (h i) stdComplexGaussianMeasure P) {f : (Fin n → ℝ) → ℕ}
    (hf : Measurable f) :
    ∫ ω, (f (fun i ↦ ‖h i ω‖ ^ 2) : ℝ) ∂P =
      ∫ y : Fin n → ℝ, (f y : ℝ) ∂(Measure.pi fun _ ↦ expMeasure 1) := by
  have hind_sq : iIndepFun (fun i ω ↦ ‖h i ω‖ ^ 2) P :=
    hindep.comp (fun _ z ↦ ‖z‖ ^ 2) (fun _ ↦ by fun_prop)
  have hlaw_sq (i : Fin n) : HasLaw (fun ω ↦ ‖h i ω‖ ^ 2) (expMeasure 1) P :=
    (HasLaw.mk (by fun_prop : Measurable fun z : ℂ ↦ ‖z‖ ^ 2).aemeasurable
      map_norm_sq_stdComplexGaussianMeasure).fun_comp (hlaw i)
  have hpi := hind_sq.hasLaw_pi hlaw_sq
  have hm : Measurable (fun y : Fin n → ℝ ↦ (f y : ℝ)) := measurable_from_top.comp hf
  rw [show (fun ω ↦ (f (fun i ↦ ‖h i ω‖ ^ 2) : ℝ)) =
      (fun y : Fin n → ℝ ↦ (f y : ℝ)) ∘ (fun ω i ↦ ‖h i ω‖ ^ 2) from rfl,
    hpi.integral_comp hm.aestronglyMeasurable]

/-- Signal-to-noise-plus-interference ratio at SIC stage `j : Fin n`. -/
def sicSNIR (n : ℕ) (c γ ξ : ℝ) (y : Fin n → ℝ) (j : Fin n) : ℝ :=
  Tuple.descendingSort y j /
    (c / γ + ∑ r ∈ Finset.Ioi j, Tuple.descendingSort y r +
      ξ * ∑ r ∈ Finset.Iio j, Tuple.descendingSort y r)

/-- Functional unfolding of `sicSNIR`. -/
theorem sicSNIR_def (n : ℕ) (c γ ξ : ℝ) (y : Fin n → ℝ) :
    sicSNIR n c γ ξ y = fun j ↦ Tuple.descendingSort y j /
      (c / γ + ∑ r ∈ Finset.Ioi j, Tuple.descendingSort y r +
        ξ * ∑ r ∈ Finset.Iio j, Tuple.descendingSort y r) := rfl

/-- Pointwise evaluation of `sicSNIR`. -/
@[simp, grind =]
theorem sicSNIR_apply (n : ℕ) (c γ ξ : ℝ) (y : Fin n → ℝ) (j : Fin n) :
    sicSNIR n c γ ξ y j = Tuple.descendingSort y j /
      (c / γ + ∑ r ∈ Finset.Ioi j, Tuple.descendingSort y r +
        ξ * ∑ r ∈ Finset.Iio j, Tuple.descendingSort y r) := rfl

/-- `sicSNIR` is invariant under pre-sorting `y` into descending order. -/
theorem sicSNIR_descendingSort (n : ℕ) (c γ ξ : ℝ) (y : Fin n → ℝ) (j : Fin n) :
    sicSNIR n c γ ξ (Tuple.descendingSort y) j = sicSNIR n c γ ξ y j := by
  simp only [sicSNIR_apply, Tuple.descendingSort_descendingSort]

private lemma measurable_sicSNIR (n : ℕ) (c γ ξ : ℝ) (j : Fin n) :
    Measurable (fun y : Fin n → ℝ ↦ sicSNIR n c γ ξ y j) := by
  simp_rw [sicSNIR_apply]
  have hcoord : ∀ r : Fin n, Measurable (fun y : Fin n → ℝ ↦ Tuple.descendingSort y r) :=
    fun r ↦ (measurable_pi_apply r).comp (measurable_descendingSort n)
  exact (hcoord j).div ((measurable_const.add
    (Finset.measurable_sum (Finset.Ioi j) fun r _ ↦ hcoord r)).add
    (measurable_const.mul (Finset.measurable_sum (Finset.Iio j) fun r _ ↦ hcoord r)))

/-- Event that the first `m` strongest packets (`j < m`) are all decoded under SIC. -/
def sicDecodedUpTo (n : ℕ) (c γ ξ : ℝ) (y : Fin n → ℝ) (m : ℕ) : Prop :=
  ∀ j : Fin n, (j : ℕ) < m → γ ≤ sicSNIR n c γ ξ y j

/-- Definitional unfolding of `sicDecodedUpTo`. -/
theorem sicDecodedUpTo_def (n : ℕ) (c γ ξ : ℝ) (y : Fin n → ℝ) (m : ℕ) :
    sicDecodedUpTo n c γ ξ y m = ∀ j : Fin n, (j : ℕ) < m → γ ≤ sicSNIR n c γ ξ y j := rfl

/-- Pointwise characterization of `sicDecodedUpTo`. -/
@[simp, grind =]
theorem sicDecodedUpTo_iff (n : ℕ) (c γ ξ : ℝ) (y : Fin n → ℝ) (m : ℕ) :
    sicDecodedUpTo n c γ ξ y m ↔ ∀ j : Fin n, (j : ℕ) < m → γ ≤ sicSNIR n c γ ξ y j := Iff.rfl

private lemma measurableSet_sicDecodedUpTo (n : ℕ) (c γ ξ : ℝ) (m : ℕ) :
    MeasurableSet {y : Fin n → ℝ | sicDecodedUpTo n c γ ξ y m} :=
  measurableSet_forall_lt m (fun j y ↦ sicSNIR n c γ ξ y j) (measurable_sicSNIR n c γ ξ) γ

/-- Number of packets successfully decoded consecutively from strongest to weakest by SIC. -/
def sicDecodedCount (n : ℕ) (c γ ξ : ℝ) (y : Fin n → ℝ) : ℕ := by
  classical exact (Finset.range (n + 1)).sup fun m ↦ if sicDecodedUpTo n c γ ξ y m then m else 0

/-- Definitional unfolding of `sicDecodedCount`. -/
theorem sicDecodedCount_def (n : ℕ) (c γ ξ : ℝ) (y : Fin n → ℝ)
    [DecidablePred (sicDecodedUpTo n c γ ξ y)] :
    sicDecodedCount n c γ ξ y =
      (Finset.range (n + 1)).sup fun m ↦ if sicDecodedUpTo n c γ ξ y m then m else 0 := by
  unfold sicDecodedCount; congr 1; funext m
  exact congr_arg (fun d ↦ @ite _ _ d m 0) (Subsingleton.elim _ _)

/-- The SIC decoded packet count never exceeds `n`. -/
theorem sicDecodedCount_le (n : ℕ) (c γ ξ : ℝ) (y : Fin n → ℝ) :
    sicDecodedCount n c γ ξ y ≤ n := by
  classical
  rw [sicDecodedCount_def]
  exact supCount_le n (sicDecodedUpTo n c γ ξ y)

/-- Lower-bound characterization of `sicDecodedCount`. -/
theorem le_sicDecodedCount_iff (n : ℕ) (c γ ξ : ℝ) (y : Fin n → ℝ) (m : ℕ) :
    m ≤ sicDecodedCount n c γ ξ y ↔ m ≤ n ∧ sicDecodedUpTo n c γ ξ y m := by
  classical
  rw [sicDecodedCount_def]
  exact le_supCount_iff (sicDecodedUpTo n c γ ξ y) (fun _ hj ↦ absurd hj (Nat.not_lt_zero _))
    fun hab hb j hj ↦ hb j (lt_of_lt_of_le hj hab)

/-- Lower-bound characterization of `sicDecodedCount` when `m ≤ n`. -/
theorem le_sicDecodedCount_iff_of_le (n : ℕ) (c γ ξ : ℝ) (y : Fin n → ℝ) {m : ℕ}
    (hm : m ≤ n) : m ≤ sicDecodedCount n c γ ξ y ↔ sicDecodedUpTo n c γ ξ y m := by
  rw [le_sicDecodedCount_iff, and_iff_right hm]

/-- `sicDecodedCount` is Borel measurable on `Fin n → ℝ`. -/
@[fun_prop]
theorem measurable_sicDecodedCount (n : ℕ) (c γ ξ : ℝ) : Measurable (sicDecodedCount n c γ ξ) := by
  classical
  have hfun : sicDecodedCount n c γ ξ = fun y ↦
      (Finset.range (n + 1)).sup fun m ↦ if sicDecodedUpTo n c γ ξ y m then m else 0 :=
    funext fun y ↦ sicDecodedCount_def n c γ ξ y
  rw [hfun]; exact measurable_finset_sup_ite (Finset.range (n + 1)) (sicDecodedUpTo n c γ ξ)
    (measurableSet_sicDecodedUpTo n c γ ξ)

/-- Expected number of SIC-decoded packets for i.i.d. fading powers of law `μ`. -/
def meanDecodedSICLaw (μ : Measure ℝ) (n : ℕ) (c γ ξ : ℝ) : ℝ :=
  ∫ y : Fin n → ℝ, (sicDecodedCount n c γ ξ y : ℝ) ∂(Measure.pi fun _ ↦ μ)

/-- Definitional expansion of `meanDecodedSICLaw`. -/
theorem meanDecodedSICLaw_def (μ : Measure ℝ) (n : ℕ) (c γ ξ : ℝ) :
    meanDecodedSICLaw μ n c γ ξ =
      ∫ y : Fin n → ℝ, (sicDecodedCount n c γ ξ y : ℝ) ∂(Measure.pi fun _ ↦ μ) := rfl

/-- Expected number of SIC-decoded packets under i.i.d. `Exp(1)` fading. -/
def meanDecodedSIC (n : ℕ) (c γ ξ : ℝ) : ℝ := meanDecodedSICLaw (expMeasure 1) n c γ ξ

/-- Definitional expansion of `meanDecodedSIC`. -/
theorem meanDecodedSIC_def (n : ℕ) (c γ ξ : ℝ) :
    meanDecodedSIC n c γ ξ =
      ∫ y : Fin n → ℝ, (sicDecodedCount n c γ ξ y : ℝ) ∂(Measure.pi fun _ ↦ expMeasure 1) := rfl

/-- Bridge from i.i.d. `stdComplexGaussianMeasure` fading to `meanDecodedSIC`. -/
theorem meanDecodedSIC_eq_iid_complexGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (c γ ξ : ℝ) {h : Fin n → Ω → ℂ} (hindep : iIndepFun h P)
    (hlaw : ∀ i, HasLaw (h i) stdComplexGaussianMeasure P) :
    ∫ ω, (sicDecodedCount n c γ ξ (fun i ↦ ‖h i ω‖ ^ 2) : ℝ) ∂P = meanDecodedSIC n c γ ξ :=
  (integral_natCast_comp_iid_complexGaussian hindep hlaw
    (measurable_sicDecodedCount n c γ ξ)).trans (meanDecodedSIC_def n c γ ξ).symm

/-- Sum-rate (spectral efficiency in bit/s/Hz) achieved by SIC. -/
def sumRateSIC (n : ℕ) (c γ ξ : ℝ) : ℝ := spectralEfficiency γ * meanDecodedSIC n c γ ξ

/-- Definitional expansion of `sumRateSIC`. -/
theorem sumRateSIC_def (n : ℕ) (c γ ξ : ℝ) :
    sumRateSIC n c γ ξ = spectralEfficiency γ * meanDecodedSIC n c γ ξ := rfl

/-- Capture-only (no-SIC) SNIR of packet `j : Fin n`. -/
def captureSNIR (n : ℕ) (c γ : ℝ) (y : Fin n → ℝ) (j : Fin n) : ℝ :=
  y j / (c / γ + ∑ r ∈ Finset.univ.erase j, y r)

/-- Functional unfolding of `captureSNIR`. -/
theorem captureSNIR_def (n : ℕ) (c γ : ℝ) (y : Fin n → ℝ) :
    captureSNIR n c γ y = fun j ↦ y j / (c / γ + ∑ r ∈ Finset.univ.erase j, y r) := rfl

/-- Pointwise evaluation of `captureSNIR`. -/
@[simp, grind =]
theorem captureSNIR_apply (n : ℕ) (c γ : ℝ) (y : Fin n → ℝ) (j : Fin n) :
    captureSNIR n c γ y j = y j / (c / γ + ∑ r ∈ Finset.univ.erase j, y r) := rfl

private lemma measurable_captureSNIR (n : ℕ) (c γ : ℝ) (j : Fin n) :
    Measurable (fun y : Fin n → ℝ ↦ captureSNIR n c γ y j) := by
  simp_rw [captureSNIR_apply]
  exact (measurable_pi_apply j).div (measurable_const.add
    (Finset.measurable_sum (Finset.univ.erase j) fun r _ ↦ measurable_pi_apply r))

/-- Event that packet `j : Fin n` is decoded successfully by capture without SIC. -/
def captureDecoded (n : ℕ) (c γ : ℝ) (y : Fin n → ℝ) (j : Fin n) : Prop :=
  γ ≤ captureSNIR n c γ y j

/-- Definitional unfolding of `captureDecoded`. -/
theorem captureDecoded_def (n : ℕ) (c γ : ℝ) (y : Fin n → ℝ) (j : Fin n) :
    captureDecoded n c γ y j = (γ ≤ captureSNIR n c γ y j) := rfl

/-- Pointwise characterization of `captureDecoded`. -/
@[simp, grind =]
theorem captureDecoded_iff (n : ℕ) (c γ : ℝ) (y : Fin n → ℝ) (j : Fin n) :
    captureDecoded n c γ y j ↔ γ ≤ captureSNIR n c γ y j := Iff.rfl

private lemma measurableSet_captureDecoded (n : ℕ) (c γ : ℝ) (j : Fin n) :
    MeasurableSet {y : Fin n → ℝ | captureDecoded n c γ y j} :=
  measurableSet_le measurable_const (measurable_captureSNIR n c γ j)

/-- Number of packets decoded under capture-only reception (no SIC). -/
def captureDecodedCount (n : ℕ) (c γ : ℝ) (y : Fin n → ℝ) : ℕ := by
  classical exact (Finset.univ.filter fun j : Fin n ↦ captureDecoded n c γ y j).card

/-- Definitional unfolding of `captureDecodedCount`. -/
theorem captureDecodedCount_def (n : ℕ) (c γ : ℝ) (y : Fin n → ℝ)
    [DecidablePred (captureDecoded n c γ y)] :
    captureDecodedCount n c γ y =
      (Finset.univ.filter fun j : Fin n ↦ captureDecoded n c γ y j).card := by
  unfold captureDecodedCount; congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- The capture-only decoded packet count never exceeds `n`. -/
theorem captureDecodedCount_le (n : ℕ) (c γ : ℝ) (y : Fin n → ℝ) :
    captureDecodedCount n c γ y ≤ n := by
  classical
  rw [captureDecodedCount_def]
  exact (Finset.card_filter_le Finset.univ _).trans_eq (by simp)

/-- `captureDecodedCount` is Borel measurable on `Fin n → ℝ`. -/
@[fun_prop]
theorem measurable_captureDecodedCount (n : ℕ) (c γ : ℝ) :
    Measurable (captureDecodedCount n c γ) := by
  classical
  have hsum : (captureDecodedCount n c γ : (Fin n → ℝ) → ℕ) =
      fun y ↦ ∑ j : Fin n, if captureDecoded n c γ y j then 1 else 0 := by
    funext y; rw [captureDecodedCount_def, Finset.card_filter]
  rw [hsum]; exact Finset.measurable_sum Finset.univ fun j _ ↦
    Measurable.ite (measurableSet_captureDecoded n c γ j) measurable_const measurable_const

/-- Mean number of packets decoded by capture without SIC under i.i.d. `Exp(1)` fading. -/
def meanDecodedCapture (n : ℕ) (c γ : ℝ) : ℝ :=
  ∫ y : Fin n → ℝ, (captureDecodedCount n c γ y : ℝ) ∂(Measure.pi fun _ ↦ expMeasure 1)

/-- Definitional expansion of `meanDecodedCapture`. -/
theorem meanDecodedCapture_def (n : ℕ) (c γ : ℝ) :
    meanDecodedCapture n c γ =
      ∫ y : Fin n → ℝ, (captureDecodedCount n c γ y : ℝ) ∂(Measure.pi fun _ ↦ expMeasure 1) := rfl

/-- Bridge from i.i.d. `stdComplexGaussianMeasure` fading to `meanDecodedCapture`. -/
theorem meanDecodedCapture_eq_iid_complexGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (c γ : ℝ) {h : Fin n → Ω → ℂ} (hindep : iIndepFun h P)
    (hlaw : ∀ i, HasLaw (h i) stdComplexGaussianMeasure P) :
    ∫ ω, (captureDecodedCount n c γ (fun i ↦ ‖h i ω‖ ^ 2) : ℝ) ∂P = meanDecodedCapture n c γ :=
  (integral_natCast_comp_iid_complexGaussian hindep hlaw
    (measurable_captureDecodedCount n c γ)).trans (meanDecodedCapture_def n c γ).symm

/-- Sum-rate achieved under capture-only reception without SIC. -/
def sumRateCapture (n : ℕ) (c γ : ℝ) : ℝ := spectralEfficiency γ * meanDecodedCapture n c γ

/-- Definitional expansion of `sumRateCapture`. -/
theorem sumRateCapture_def (n : ℕ) (c γ : ℝ) :
    sumRateCapture n c γ = spectralEfficiency γ * meanDecodedCapture n c γ := rfl

end SICAndCapture

/-! ### 3. Rényi Representation and Theorem 1 Equivalence -/

section RenyiRepresentation

/-- Coefficient $b_{jk}$ in the Rényi representation (0-based indices $j, k \in \mathbb{N}$). -/
def bCoeff (γ ξ : ℝ) (j k : ℕ) : ℝ :=
  if k < j then -γ * ξ else (1 + ((j : ℝ) + 1) * γ - (j : ℝ) * γ * ξ) / ((k : ℝ) + 1) - γ

/-- Definitional expansion of `bCoeff`. -/
theorem bCoeff_def (γ ξ : ℝ) (j k : ℕ) :
    bCoeff γ ξ j k =
      if k < j then -γ * ξ else (1 + ((j : ℝ) + 1) * γ - (j : ℝ) * γ * ξ) / ((k : ℝ) + 1) - γ := rfl

/-- Evaluation of `bCoeff` in the prefix regime `k < j`. -/
@[simp, grind =]
theorem bCoeff_apply_lt {γ ξ : ℝ} {j k : ℕ} (hk : k < j) : bCoeff γ ξ j k = -γ * ξ := by
  rw [bCoeff_def, ite_eq_left hk]

/-- Evaluation of `bCoeff` in the tail regime `j ≤ k`. -/
@[simp, grind =]
theorem bCoeff_apply_le {γ ξ : ℝ} {j k : ℕ} (hk : j ≤ k) :
    bCoeff γ ξ j k = (1 + ((j : ℝ) + 1) * γ - (j : ℝ) * γ * ξ) / ((k : ℝ) + 1) - γ := by
  rw [bCoeff_def, ite_eq_right (not_lt.mpr hk)]

/-- Full Rényi linear combination $V_j = \sum_{k=0}^{n-1} b_{jk} x_k$. -/
def sicVarV (n : ℕ) (γ ξ : ℝ) (j : Fin n) (x : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, bCoeff γ ξ j k * x k

/-- Definitional expansion of `sicVarV`. -/
theorem sicVarV_def (n : ℕ) (γ ξ : ℝ) (j : Fin n) :
    sicVarV n γ ξ j = fun x ↦ ∑ k : Fin n, bCoeff γ ξ j k * x k := rfl

/-- Pointwise evaluation of `sicVarV`. -/
@[simp, grind =]
theorem sicVarV_apply (n : ℕ) (γ ξ : ℝ) (j : Fin n) (x : Fin n → ℝ) :
    sicVarV n γ ξ j x = ∑ k : Fin n, bCoeff γ ξ j k * x k := rfl

/-- `sicVarV n γ ξ j` is Borel measurable on `Fin n → ℝ`. -/
@[fun_prop]
theorem measurable_sicVarV (n : ℕ) (γ ξ : ℝ) (j : Fin n) : Measurable (sicVarV n γ ξ j) := by
  simp_rw [sicVarV_def]
  exact Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul (measurable_pi_apply k)

/-- Event that the Rényi variables satisfy $c \le V_j$ for all $j < m$. -/
def sicVarVDecodedUpTo (n : ℕ) (c γ ξ : ℝ) (x : Fin n → ℝ) (m : ℕ) : Prop :=
  ∀ j : Fin n, (j : ℕ) < m → c ≤ sicVarV n γ ξ j x

/-- Definitional unfolding of `sicVarVDecodedUpTo`. -/
theorem sicVarVDecodedUpTo_def (n : ℕ) (c γ ξ : ℝ) (x : Fin n → ℝ) (m : ℕ) :
    sicVarVDecodedUpTo n c γ ξ x m = ∀ j : Fin n, (j : ℕ) < m → c ≤ sicVarV n γ ξ j x := rfl

/-- Pointwise characterization of `sicVarVDecodedUpTo`. -/
@[simp, grind =]
theorem sicVarVDecodedUpTo_iff (n : ℕ) (c γ ξ : ℝ) (x : Fin n → ℝ) (m : ℕ) :
    sicVarVDecodedUpTo n c γ ξ x m ↔ ∀ j : Fin n, (j : ℕ) < m → c ≤ sicVarV n γ ξ j x := Iff.rfl

private lemma measurableSet_sicVarVDecodedUpTo (n : ℕ) (c γ ξ : ℝ) (m : ℕ) :
    MeasurableSet {x : Fin n → ℝ | sicVarVDecodedUpTo n c γ ξ x m} :=
  measurableSet_forall_lt m (fun j x ↦ sicVarV n γ ξ j x) (measurable_sicVarV n γ ξ) c

/-- Number of stages consecutively exceeding `c` in the Rényi `sicVarV` representation. -/
def sicVarVDecodedCount (n : ℕ) (c γ ξ : ℝ) (x : Fin n → ℝ) : ℕ := by
  classical exact (Finset.range (n + 1)).sup fun m ↦ if sicVarVDecodedUpTo n c γ ξ x m then m else 0

/-- Definitional unfolding of `sicVarVDecodedCount`. -/
theorem sicVarVDecodedCount_def (n : ℕ) (c γ ξ : ℝ) (x : Fin n → ℝ)
    [DecidablePred (sicVarVDecodedUpTo n c γ ξ x)] :
    sicVarVDecodedCount n c γ ξ x =
      (Finset.range (n + 1)).sup fun m ↦ if sicVarVDecodedUpTo n c γ ξ x m then m else 0 := by
  unfold sicVarVDecodedCount; congr 1; funext m
  exact congr_arg (fun d ↦ @ite _ _ d m 0) (Subsingleton.elim _ _)

/-- `sicVarVDecodedCount` never exceeds `n`. -/
theorem sicVarVDecodedCount_le (n : ℕ) (c γ ξ : ℝ) (x : Fin n → ℝ) :
    sicVarVDecodedCount n c γ ξ x ≤ n := by
  classical
  rw [sicVarVDecodedCount_def]
  exact supCount_le n (sicVarVDecodedUpTo n c γ ξ x)

/-- Lower-bound characterization of `sicVarVDecodedCount`. -/
theorem le_sicVarVDecodedCount_iff (n : ℕ) (c γ ξ : ℝ) (x : Fin n → ℝ) (m : ℕ) :
    m ≤ sicVarVDecodedCount n c γ ξ x ↔ m ≤ n ∧ sicVarVDecodedUpTo n c γ ξ x m := by
  classical
  rw [sicVarVDecodedCount_def]
  exact le_supCount_iff (sicVarVDecodedUpTo n c γ ξ x) (fun _ hj ↦ absurd hj (Nat.not_lt_zero _))
    fun hab hb j hj ↦ hb j (lt_of_lt_of_le hj hab)

/-- Lower-bound characterization of `sicVarVDecodedCount` when `m ≤ n`. -/
theorem le_sicVarVDecodedCount_iff_of_le (n : ℕ) (c γ ξ : ℝ) (x : Fin n → ℝ) {m : ℕ}
    (hm : m ≤ n) : m ≤ sicVarVDecodedCount n c γ ξ x ↔ sicVarVDecodedUpTo n c γ ξ x m := by
  rw [le_sicVarVDecodedCount_iff, and_iff_right hm]

/-- `sicVarVDecodedCount` is Borel measurable on `Fin n → ℝ`. -/
@[fun_prop]
theorem measurable_sicVarVDecodedCount (n : ℕ) (c γ ξ : ℝ) :
    Measurable (sicVarVDecodedCount n c γ ξ) := by
  classical
  have hfun : sicVarVDecodedCount n c γ ξ = fun x ↦
      (Finset.range (n + 1)).sup fun m ↦ if sicVarVDecodedUpTo n c γ ξ x m then m else 0 :=
    funext fun x ↦ sicVarVDecodedCount_def n c γ ξ x
  rw [hfun]; exact measurable_finset_sup_ite (Finset.range (n + 1)) (sicVarVDecodedUpTo n c γ ξ)
    (measurableSet_sicVarVDecodedUpTo n c γ ξ)

private lemma renyiDescending_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : ∀ k, 0 ≤ x k) (r : Fin n) :
    0 ≤ ProbabilityTheory.renyiDescending n x r := by
  rw [ProbabilityTheory.renyiDescending_apply]
  exact Finset.sum_nonneg fun k _ ↦ div_nonneg (hx k) (by positivity)

private lemma renyiDescending_antitone {n : ℕ} {x : Fin n → ℝ} (hx : ∀ k, 0 ≤ x k) :
    Antitone (ProbabilityTheory.renyiDescending n x) := fun _ _ hab ↦ by
  simp only [ProbabilityTheory.renyiDescending_apply]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ici_subset_Ici.mpr hab)
    fun k _ _ ↦ div_nonneg (hx k) (by positivity)

private lemma sum_sicWeights_Iic_div {n : ℕ} (γ ξ : ℝ) (j k : Fin n) :
    (∑ r ∈ Finset.Iic k,
        if r = j then (1 : ℝ) else if j < r then -γ else -(γ * ξ)) / ((k : ℝ) + 1) =
      bCoeff γ ξ j k := by
  let w : Fin n → ℝ := fun r ↦ if r = j then 1 else if j < r then -γ else -(γ * ξ)
  have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  by_cases hkj : k < j
  · have hsum : ∑ r ∈ Finset.Iic k, w r = ((k : ℝ) + 1) * (-(γ * ξ)) := by
      have hterm : ∀ r ∈ Finset.Iic k, w r = -(γ * ξ) := fun r hr ↦ by
        have hrj : r < j := (Finset.mem_Iic.mp hr).trans_lt hkj
        simp only [w, ite_eq_right hrj.ne, ite_eq_right (not_lt_of_gt hrj)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Fin.card_Iic, nsmul_eq_mul]; push_cast; rfl
    rw [hsum, mul_div_cancel_left₀ _ hpos.ne', bCoeff_apply_lt hkj]; ring
  · have hjk : j ≤ k := not_lt.mp hkj
    have hsplit : Finset.Iic k = Finset.Iio j ∪ insert j (Finset.Ioc j k) := by
      ext r; simp only [Finset.mem_Iic, Finset.mem_union, Finset.mem_Iio, Finset.mem_insert,
        Finset.mem_Ioc]; grind
    have hdisj : Disjoint (Finset.Iio j) (insert j (Finset.Ioc j k)) :=
      Finset.disjoint_left.mpr fun r hr1 hr2 ↦ by
        simp only [Finset.mem_Iio, Finset.mem_insert, Finset.mem_Ioc] at hr1 hr2
        exact hr2.elim (fun h ↦ (h ▸ hr1).false) (fun h ↦ hr1.not_ge h.1.le)
    have h1 : ∑ r ∈ Finset.Iio j, w r = (j : ℝ) * (-(γ * ξ)) := by
      have hterm : ∀ r ∈ Finset.Iio j, w r = -(γ * ξ) := fun r hr ↦ by
        have hrj : r < j := Finset.mem_Iio.mp hr
        simp only [w, ite_eq_right hrj.ne, ite_eq_right (not_lt_of_gt hrj)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Fin.card_Iio, nsmul_eq_mul]
    have h2 : ∑ r ∈ Finset.Ioc j k, w r = ((k : ℝ) - (j : ℝ)) * (-γ) := by
      have hterm : ∀ r ∈ Finset.Ioc j k, w r = -γ := fun r hr ↦ by
        have hrj : j < r := (Finset.mem_Ioc.mp hr).1
        simp only [w, ite_eq_right hrj.ne', ite_eq_left hrj]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Fin.card_Ioc, nsmul_eq_mul,
        Nat.cast_sub (Fin.le_def.mp hjk)]
    have hsum : ∑ r ∈ Finset.Iic k, w r =
        (1 + ((j : ℝ) + 1) * γ - (j : ℝ) * γ * ξ) - ((k : ℝ) + 1) * γ := by
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_insert (by simp), h1, h2,
        show w j = 1 from ite_eq_left rfl]; ring
    rw [hsum, sub_div, mul_div_cancel_left₀ _ hpos.ne', bCoeff_apply_le (Fin.le_def.mp hjk)]

private lemma renyiDescending_snir_linear_eq {n : ℕ} (γ ξ : ℝ) (j : Fin n) (x : Fin n → ℝ) :
    ProbabilityTheory.renyiDescending n x j -
        γ * ∑ r ∈ Finset.Ioi j, ProbabilityTheory.renyiDescending n x r -
        γ * ξ * ∑ r ∈ Finset.Iio j, ProbabilityTheory.renyiDescending n x r =
      sicVarV n γ ξ j x := by
  let y := ProbabilityTheory.renyiDescending n x
  let w : Fin n → ℝ := fun r ↦ if r = j then 1 else if j < r then -γ else -(γ * ξ)
  have hsplit : Finset.univ = Finset.Iio j ∪ insert j (Finset.Ioi j) := by
    ext r; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_Iio, Finset.mem_insert,
      Finset.mem_Ioi, true_iff]; exact lt_trichotomy r j
  have hdisj : Disjoint (Finset.Iio j) (insert j (Finset.Ioi j)) :=
    Finset.disjoint_left.mpr fun r hr1 hr2 ↦ by
      simp only [Finset.mem_Iio, Finset.mem_insert, Finset.mem_Ioi] at hr1 hr2
      exact hr2.elim (fun h ↦ (h ▸ hr1).false) (fun h ↦ hr1.asymm h)
  have hlhs : ∑ r : Fin n, w r * y r =
      y j - γ * ∑ r ∈ Finset.Ioi j, y r - γ * ξ * ∑ r ∈ Finset.Iio j, y r := by
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_insert (by simp)]
    have hIio : ∑ r ∈ Finset.Iio j, w r * y r = -(γ * ξ) * ∑ r ∈ Finset.Iio j, y r := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrj : r < j := Finset.mem_Iio.mp hr
      simp only [w, ite_eq_right hrj.ne, ite_eq_right (not_lt_of_gt hrj)]
    have hIoi : ∑ r ∈ Finset.Ioi j, w r * y r = (-γ) * ∑ r ∈ Finset.Ioi j, y r := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrj : j < r := Finset.mem_Ioi.mp hr
      simp only [w, ite_eq_right hrj.ne', ite_eq_left hrj]
    rw [hIio, hIoi, show w j = 1 from ite_eq_left rfl]; ring
  rw [← hlhs, ProbabilityTheory.sum_mul_renyiDescending w x]
  dsimp only [w]; simp_rw [sum_sicWeights_Iic_div γ ξ j]; rfl

/-- Deterministic Rényi algebra equivalence: under `0 < c`, `0 < γ`, `0 ≤ ξ`, and `∀ k, 0 ≤ x k`,
`γ ≤ sicSNIR n c γ ξ (renyiDescending n x) j ↔ c ≤ sicVarV n γ ξ j x`. -/
theorem sicSNIR_renyiDescending_ge_iff {n : ℕ} {c γ ξ : ℝ} {x : Fin n → ℝ}
    (hc : 0 < c) (hγ : 0 < γ) (hξ : 0 ≤ ξ) (hx : ∀ k, 0 ≤ x k) (j : Fin n) :
    γ ≤ sicSNIR n c γ ξ (ProbabilityTheory.renyiDescending n x) j ↔ c ≤ sicVarV n γ ξ j x := by
  have hsort : Tuple.descendingSort (ProbabilityTheory.renyiDescending n x) =
      ProbabilityTheory.renyiDescending n x :=
    Tuple.descendingSort_eq_self_iff_antitone.mpr (renyiDescending_antitone hx)
  rw [sicSNIR_apply, hsort]
  set y := ProbabilityTheory.renyiDescending n x
  have hden_pos : 0 < c / γ + ∑ r ∈ Finset.Ioi j, y r + ξ * ∑ r ∈ Finset.Iio j, y r :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (div_pos hc hγ)
      (Finset.sum_nonneg fun r _ ↦ renyiDescending_nonneg hx r))
      (mul_nonneg hξ (Finset.sum_nonneg fun r _ ↦ renyiDescending_nonneg hx r))
  rw [le_div_iff₀ hden_pos, ← renyiDescending_snir_linear_eq γ ξ j x,
    show γ * (c / γ + ∑ r ∈ Finset.Ioi j, y r + ξ * ∑ r ∈ Finset.Iio j, y r) =
      c + γ * ∑ r ∈ Finset.Ioi j, y r + γ * ξ * ∑ r ∈ Finset.Iio j, y r by field_simp [hγ.ne']]
  constructor <;> intro h <;> linarith

/-- Equivalence of `sicDecodedUpTo` on `renyiDescending n x` and `sicVarVDecodedUpTo` on `x`. -/
theorem sicDecodedUpTo_renyiDescending_iff {n : ℕ} {c γ ξ : ℝ} {x : Fin n → ℝ}
    (hc : 0 < c) (hγ : 0 < γ) (hξ : 0 ≤ ξ) (hx : ∀ k, 0 ≤ x k) (m : ℕ) :
    sicDecodedUpTo n c γ ξ (ProbabilityTheory.renyiDescending n x) m ↔
      sicVarVDecodedUpTo n c γ ξ x m := by
  simp only [sicDecodedUpTo_iff, sicVarVDecodedUpTo_iff, sicSNIR_renyiDescending_ge_iff hc hγ hξ hx]

/-- Pointwise equality of `sicDecodedCount` on `renyiDescending n x` and
`sicVarVDecodedCount` on `x` for nonnegative `x`. -/
theorem sicDecodedCount_renyiDescending_eq {n : ℕ} {c γ ξ : ℝ} {x : Fin n → ℝ}
    (hc : 0 < c) (hγ : 0 < γ) (hξ : 0 ≤ ξ) (hx : ∀ k, 0 ≤ x k) :
    sicDecodedCount n c γ ξ (ProbabilityTheory.renyiDescending n x) =
      sicVarVDecodedCount n c γ ξ x := by
  classical
  simp only [sicDecodedCount_def, sicVarVDecodedCount_def]; congr 1; funext m
  have heq : sicDecodedUpTo n c γ ξ (ProbabilityTheory.renyiDescending n x) m ↔
      sicVarVDecodedUpTo n c γ ξ x m :=
    sicDecodedUpTo_renyiDescending_iff hc hγ hξ hx m
  by_cases hm : sicDecodedUpTo n c γ ξ (ProbabilityTheory.renyiDescending n x) m
  · simp only [ite_eq_left hm, ite_eq_left (heq.mp hm)]
  · simp only [ite_eq_right hm, ite_eq_right (mt heq.mpr hm)]

private lemma ae_forall_pos_pi_expMeasure (n : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ expMeasure 1), ∀ k : Fin n, 0 < x k := by
  refine ae_all_iff.mpr fun k ↦ ?_
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  exact (measurePreserving_eval (fun _ : Fin n ↦ expMeasure 1) k).quasiMeasurePreserving.ae
    (TauCeti.Probability.ae_pos_expMeasure 1)

private lemma ae_forall_nonneg_pi_expMeasure (n : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ expMeasure 1), ∀ k : Fin n, 0 ≤ x k := by
  filter_upwards [ae_forall_pos_pi_expMeasure n] with x hx k; exact (hx k).le

/-- Equivalence of decoding-event probabilities between `sicDecodedUpTo` and
`sicVarVDecodedUpTo` under i.i.d. `Exp(1)` fading. -/
theorem measureReal_sicDecodedUpTo_eq_sicVarVDecodedUpTo {n : ℕ} {c γ ξ : ℝ}
    (hc : 0 < c) (hγ : 0 < γ) (hξ : 0 ≤ ξ) (m : ℕ) :
    (Measure.pi fun _ : Fin n ↦ expMeasure 1).real {y | sicDecodedUpTo n c γ ξ y m} =
      (Measure.pi fun _ : Fin n ↦ expMeasure 1).real {x | sicVarVDecodedUpTo n c γ ξ x m} := by
  have hinv : {y : Fin n → ℝ | sicDecodedUpTo n c γ ξ y m} =
      Tuple.descendingSort ⁻¹' {y | sicDecodedUpTo n c γ ξ y m} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, sicDecodedUpTo_iff, sicSNIR_descendingSort]
  have hS : MeasurableSet {y : Fin n → ℝ | sicDecodedUpTo n c γ ξ y m} :=
    measurableSet_sicDecodedUpTo n c γ ξ m
  rw [hinv, ← map_measureReal_apply (measurable_descendingSort n) hS,
    ProbabilityTheory.map_descendingSort_pi_expMeasure,
    map_measureReal_apply (ProbabilityTheory.measurable_renyiDescending n) hS]
  refine measureReal_congr ?_
  filter_upwards [ae_forall_nonneg_pi_expMeasure n] with x hx
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  exact sicDecodedUpTo_renyiDescending_iff hc hγ hξ hx m

/-- Distributional equality of `sicDecodedCount` and `sicVarVDecodedCount` under i.i.d. `Exp(1)`. -/
theorem map_sicDecodedCount_eq_sicVarVDecodedCount {n : ℕ} {c γ ξ : ℝ}
    (hc : 0 < c) (hγ : 0 < γ) (hξ : 0 ≤ ξ) :
    (Measure.pi fun _ : Fin n ↦ expMeasure 1).map (sicDecodedCount n c γ ξ) =
      (Measure.pi fun _ : Fin n ↦ expMeasure 1).map (sicVarVDecodedCount n c γ ξ) := by
  classical
  have hcomp : sicDecodedCount n c γ ξ = sicDecodedCount n c γ ξ ∘ Tuple.descendingSort := by
    funext y; simp only [Function.comp_apply, sicDecodedCount_def]; congr 1; funext m
    have heq : sicDecodedUpTo n c γ ξ y m ↔ sicDecodedUpTo n c γ ξ (Tuple.descendingSort y) m := by
      simp only [sicDecodedUpTo_iff, sicSNIR_descendingSort]
    by_cases h1 : sicDecodedUpTo n c γ ξ y m
    · simp only [ite_eq_left h1, ite_eq_left (heq.mp h1)]
    · simp only [ite_eq_right h1, ite_eq_right (mt heq.mpr h1)]
  have hm := measurable_sicDecodedCount n c γ ξ
  conv_lhs => rw [hcomp, ← Measure.map_map hm (measurable_descendingSort n),
    ProbabilityTheory.map_descendingSort_pi_expMeasure,
    Measure.map_map hm (ProbabilityTheory.measurable_renyiDescending n)]
  refine Measure.map_congr ?_
  filter_upwards [ae_forall_nonneg_pi_expMeasure n] with x hx
  exact sicDecodedCount_renyiDescending_eq hc hγ hξ hx

/-- Mean SIC decoded packet count expressed in terms of `sicVarVDecodedCount`. -/
theorem meanDecodedSIC_eq_integral_sicVarVDecodedCount {n : ℕ} {c γ ξ : ℝ}
    (hc : 0 < c) (hγ : 0 < γ) (hξ : 0 ≤ ξ) :
    meanDecodedSIC n c γ ξ =
      ∫ x : Fin n → ℝ, (sicVarVDecodedCount n c γ ξ x : ℝ) ∂(Measure.pi fun _ ↦ expMeasure 1) := by
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_top
  rw [meanDecodedSIC_def,
    ← integral_map (measurable_sicDecodedCount n c γ ξ).aemeasurable hcast.aestronglyMeasurable,
    map_sicDecodedCount_eq_sicVarVDecodedCount hc hγ hξ,
    integral_map (measurable_sicVarVDecodedCount n c γ ξ).aemeasurable hcast.aestronglyMeasurable]

end RenyiRepresentation

/-! ### 4. Moments, Laplace Transform, and Weakest-Signal Probability -/

section MomentsAndLaplace

/-- `sicVarV n γ ξ j` belongs to $L^2$ under the product unit-rate exponential measure. -/
theorem memLp_sicVarV (n : ℕ) (γ ξ : ℝ) (j : Fin n) :
    MemLp (sicVarV n γ ξ j) 2 (Measure.pi fun _ ↦ expMeasure 1) := by
  simpa only [sicVarV_def] using
    ProbabilityTheory.memLp_linearComb_pi_expMeasure n one_pos (fun k : Fin n ↦ bCoeff γ ξ j k)

/-- Expectation of `sicVarV n γ ξ j` under the product unit-rate exponential measure. -/
theorem integral_sicVarV (n : ℕ) (γ ξ : ℝ) (j : Fin n) :
    ∫ x, sicVarV n γ ξ j x ∂(Measure.pi fun _ ↦ expMeasure 1) = ∑ k : Fin n, bCoeff γ ξ j k := by
  simpa only [sicVarV_def, div_one] using
    ProbabilityTheory.integral_linearComb_pi_expMeasure n one_pos (fun k : Fin n ↦ bCoeff γ ξ j k)

private lemma fin_univ_split_Iio_Ici {n : ℕ} (j : Fin n) :
    Finset.univ = Finset.Iio j ∪ Finset.Ici j ∧ Disjoint (Finset.Iio j) (Finset.Ici j) := by
  refine ⟨?_, Finset.disjoint_left.mpr fun _ ha hb ↦
    not_lt.mpr (Finset.mem_Ici.mp hb) (Finset.mem_Iio.mp ha)⟩
  ext k; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_Iio, Finset.mem_Ici, true_iff]
  exact lt_or_ge k j

private lemma sum_Ici_fin_eq_Ico {n : ℕ} (j : Fin n) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Ici j, f k = ∑ k ∈ Finset.Ico (j : ℕ) n, f k := by
  obtain ⟨hsplit_fin, hdisj_fin⟩ := fin_univ_split_Iio_Ici j
  have htot : ∑ k : Fin n, f k = ∑ k ∈ Finset.range n, f k := Fin.sum_univ_eq_sum_range f n
  have hpre : ∑ k ∈ Finset.Iio j, f k = ∑ k ∈ Finset.range (j : ℕ), f k := by
    refine Finset.sum_nbij' Fin.val (fun k ↦ if hk : k < n then ⟨k, hk⟩ else j)
      (fun k hk ↦ Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_Iio.mp hk))) ?_ ?_ ?_
      fun _ _ ↦ rfl
    · intro k hk; have hkn : k < n := (Finset.mem_range.mp hk).trans j.isLt
      simp only [hkn, ↓reduceDIte, Finset.mem_Iio, Fin.lt_def, Finset.mem_range.mp hk]
    · intro _ _; simp only [Fin.isLt, ↓reduceDIte]
    · intro k hk; have hkn : k < n := (Finset.mem_range.mp hk).trans j.isLt
      simp only [hkn, ↓reduceDIte]
  have hsplit_nat := (Finset.sum_range_add_sum_Ico f j.isLt.le).symm
  rw [← htot, hsplit_fin, Finset.sum_union hdisj_fin, hpre] at hsplit_nat
  exact add_left_cancel hsplit_nat

private lemma sum_Ico_inv_eq_harmonic_sub {n : ℕ} (j : Fin n) :
    ∑ k ∈ Finset.Ico (j : ℕ) n, ((k : ℝ) + 1)⁻¹ = (harmonic n : ℝ) - harmonic j := by
  have h_eq (m : ℕ) : (harmonic m : ℝ) = ∑ k ∈ Finset.range m, ((k : ℝ) + 1)⁻¹ := by
    rw [harmonic]; push_cast; rfl
  rw [h_eq n, h_eq j, ← Finset.sum_range_add_sum_Ico (fun k ↦ ((k : ℝ) + 1)⁻¹) j.isLt.le]; ring

/-- Closed form for $\sum_{k=0}^{n-1} b_{jk}$. -/
theorem sum_bCoeff_eq (n : ℕ) (γ ξ : ℝ) (j : Fin n) :
    ∑ k : Fin n, bCoeff γ ξ j k =
      (1 + ((j : ℝ) + 1) * γ - (j : ℝ) * γ * ξ) * ((harmonic n : ℝ) - harmonic j) -
        γ * ((n : ℝ) - (1 - ξ) * (j : ℝ)) := by
  set a : ℝ := 1 + ((j : ℝ) + 1) * γ - (j : ℝ) * γ * ξ
  obtain ⟨hsplit, hdisj⟩ := fin_univ_split_Iio_Ici j
  have h1 : ∑ k ∈ Finset.Iio j, bCoeff γ ξ j k = (j : ℝ) * (-γ * ξ) := by
    have hterm : ∀ k ∈ Finset.Iio j, bCoeff γ ξ j k = -γ * ξ := fun k hk ↦
      bCoeff_apply_lt (Fin.lt_def.mp (Finset.mem_Iio.mp hk))
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Fin.card_Iio, nsmul_eq_mul]
  have h2 : ∑ k ∈ Finset.Ici j, bCoeff γ ξ j k =
      a * ((harmonic n : ℝ) - harmonic j) - γ * ((n : ℝ) - (j : ℝ)) := by
    have hterm : ∀ k ∈ Finset.Ici j, bCoeff γ ξ j k = a * ((k : ℝ) + 1)⁻¹ - γ := fun k hk ↦ by
      rw [bCoeff_apply_le (Fin.le_def.mp (Finset.mem_Ici.mp hk)), div_eq_mul_inv]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_Ici_fin_eq_Ico j (fun k ↦ ((k : ℝ) + 1)⁻¹), sum_Ico_inv_eq_harmonic_sub j,
      Finset.sum_const, Fin.card_Ici, nsmul_eq_mul, Nat.cast_sub j.isLt.le]; ring
  rw [hsplit, Finset.sum_union hdisj, h1, h2]; ring

/-- Closed-form expectation $\mathbb{E}[V_j]$ under the product unit-rate exponential measure. -/
theorem integral_sicVarV_eq (n : ℕ) (γ ξ : ℝ) (j : Fin n) :
    ∫ x, sicVarV n γ ξ j x ∂(Measure.pi fun _ ↦ expMeasure 1) =
      (1 + ((j : ℝ) + 1) * γ - (j : ℝ) * γ * ξ) * ((harmonic n : ℝ) - harmonic j) -
        γ * ((n : ℝ) - (1 - ξ) * (j : ℝ)) :=
  (integral_sicVarV n γ ξ j).trans (sum_bCoeff_eq n γ ξ j)

/-- Variance of `sicVarV n γ ξ j` under the product unit-rate exponential measure. -/
theorem variance_sicVarV (n : ℕ) (γ ξ : ℝ) (j : Fin n) :
    Var[sicVarV n γ ξ j; Measure.pi fun _ ↦ expMeasure 1] = ∑ k : Fin n, bCoeff γ ξ j k ^ 2 := by
  simpa only [sicVarV_def, one_pow, div_one] using
    ProbabilityTheory.variance_linearComb_pi_expMeasure n one_pos (fun k : Fin n ↦ bCoeff γ ξ j k)

/-- Exact closed form for $\sum_{k=0}^{n-1} b_{jk}^2$ with constant numerator
$((n - j) + j \xi^2)$. -/
theorem sum_bCoeff_sq_eq (n : ℕ) (γ ξ : ℝ) (j : Fin n) :
    ∑ k : Fin n, bCoeff γ ξ j k ^ 2 =
      (1 + ((j : ℝ) + 1) * γ - (j : ℝ) * γ * ξ) ^ 2 *
          (∑ k ∈ Finset.Ico (j : ℕ) n, ((k : ℝ) + 1)⁻¹ ^ 2) -
        2 * (1 + ((j : ℝ) + 1) * γ - (j : ℝ) * γ * ξ) * γ * ((harmonic n : ℝ) - harmonic j) +
        γ ^ 2 * ((n : ℝ) - j + (j : ℝ) * ξ ^ 2) := by
  set a : ℝ := 1 + ((j : ℝ) + 1) * γ - (j : ℝ) * γ * ξ
  obtain ⟨hsplit, hdisj⟩ := fin_univ_split_Iio_Ici j
  have h1 : ∑ k ∈ Finset.Iio j, bCoeff γ ξ j k ^ 2 = (j : ℝ) * (γ ^ 2 * ξ ^ 2) := by
    have hterm : ∀ k ∈ Finset.Iio j, bCoeff γ ξ j k ^ 2 = γ ^ 2 * ξ ^ 2 := fun k hk ↦ by
      rw [bCoeff_apply_lt (Fin.lt_def.mp (Finset.mem_Iio.mp hk))]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Fin.card_Iio, nsmul_eq_mul]
  have h2 : ∑ k ∈ Finset.Ici j, bCoeff γ ξ j k ^ 2 =
      a ^ 2 * (∑ k ∈ Finset.Ico (j : ℕ) n, ((k : ℝ) + 1)⁻¹ ^ 2) -
        2 * a * γ * ((harmonic n : ℝ) - harmonic j) + γ ^ 2 * ((n : ℝ) - j) := by
    have hterm : ∀ k ∈ Finset.Ici j, bCoeff γ ξ j k ^ 2 =
        a ^ 2 * ((k : ℝ) + 1)⁻¹ ^ 2 - (2 * a * γ) * ((k : ℝ) + 1)⁻¹ + γ ^ 2 := fun k hk ↦ by
      rw [bCoeff_apply_le (Fin.le_def.mp (Finset.mem_Ici.mp hk)), div_eq_mul_inv]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, sum_Ici_fin_eq_Ico j (fun k ↦ ((k : ℝ) + 1)⁻¹ ^ 2),
      sum_Ici_fin_eq_Ico j (fun k ↦ ((k : ℝ) + 1)⁻¹), sum_Ico_inv_eq_harmonic_sub j,
      Finset.sum_const, Fin.card_Ici, nsmul_eq_mul, Nat.cast_sub j.isLt.le]; ring
  rw [hsplit, Finset.sum_union hdisj, h1, h2]; ring

/-- Closed-form variance $\mathrm{Var}(V_j)$ under the product unit-rate exponential measure. -/
theorem variance_sicVarV_eq (n : ℕ) (γ ξ : ℝ) (j : Fin n) :
    Var[sicVarV n γ ξ j; Measure.pi fun _ ↦ expMeasure 1] =
      (1 + ((j : ℝ) + 1) * γ - (j : ℝ) * γ * ξ) ^ 2 *
          (∑ k ∈ Finset.Ico (j : ℕ) n, ((k : ℝ) + 1)⁻¹ ^ 2) -
        2 * (1 + ((j : ℝ) + 1) * γ - (j : ℝ) * γ * ξ) * γ * ((harmonic n : ℝ) - harmonic j) +
        γ ^ 2 * ((n : ℝ) - j + (j : ℝ) * ξ ^ 2) :=
  (variance_sicVarV n γ ξ j).trans (sum_bCoeff_sq_eq n γ ξ j)

/-- Exponential integrability of $\exp(-s V_j)$ whenever $0 < 1 + b_{jk} s$ for all $k$. -/
theorem integrable_exp_neg_mul_sicVarV (n : ℕ) (γ ξ : ℝ) (j : Fin n) {s : ℝ}
    (hs : ∀ k : Fin n, 0 < 1 + bCoeff γ ξ j k * s) :
    Integrable (fun x : Fin n → ℝ ↦ Real.exp (-(s * sicVarV n γ ξ j x)))
      (Measure.pi fun _ ↦ expMeasure 1) := by
  simpa only [sicVarV_def] using ProbabilityTheory.integrable_exp_neg_mul_linearComb_pi_expMeasure
    n one_pos (fun k : Fin n ↦ bCoeff γ ξ j k) hs

/-- Exact Laplace transform $\mathbb{E}[\exp(-s V_j)] = (\prod_{k=0}^{n-1} (1 + b_{jk} s))^{-1}$
for general $\xi$, whenever $0 < 1 + b_{jk} s$ for all $k$. -/
theorem integral_exp_neg_mul_sicVarV (n : ℕ) (γ ξ : ℝ) (j : Fin n) {s : ℝ}
    (hs : ∀ k : Fin n, 0 < 1 + bCoeff γ ξ j k * s) :
    ∫ x : Fin n → ℝ, Real.exp (-(s * sicVarV n γ ξ j x))
      ∂(Measure.pi fun _ ↦ expMeasure 1) = 1 / ∏ k : Fin n, (1 + bCoeff γ ξ j k * s) := by
  have hint := ProbabilityTheory.integral_exp_neg_mul_linearComb_pi_expMeasure n one_pos
    (fun k : Fin n ↦ bCoeff γ ξ j k) hs
  simp only [sicVarV_def, one_div] at hint ⊢; rw [hint, Finset.prod_inv_distrib]

/-- Exact Laplace transform for $\xi = 0$: $\mathbb{E}[\exp(-s V_j)] =
(\prod_{k \ge j} (1 + b_{jk} s))^{-1}$ whenever $0 < 1 + b_{jk} s$ for all $k \ge j$. -/
theorem integral_exp_neg_mul_sicVarV_zero (n : ℕ) (γ : ℝ) (j : Fin n) {s : ℝ}
    (hs : ∀ k ∈ Finset.Ici j, 0 < 1 + bCoeff γ 0 j k * s) :
    ∫ x : Fin n → ℝ, Real.exp (-(s * sicVarV n γ 0 j x))
      ∂(Measure.pi fun _ ↦ expMeasure 1) = 1 / ∏ k ∈ Finset.Ici j, (1 + bCoeff γ 0 j k * s) := by
  have hs_all : ∀ k : Fin n, 0 < 1 + bCoeff γ 0 j k * s := fun k ↦ by
    by_cases hk : k < j
    · simp [bCoeff_apply_lt (Fin.lt_def.mp hk)]
    · exact hs k (Finset.mem_Ici.mpr (not_lt.mp hk))
  rw [integral_exp_neg_mul_sicVarV n γ 0 j hs_all]; congr 1
  obtain ⟨hsplit, hdisj⟩ := fin_univ_split_Iio_Ici j
  have hpref : ∏ k ∈ Finset.Iio j, (1 + bCoeff γ 0 j k * s) = 1 :=
    Finset.prod_eq_one fun k hk ↦ by simp [bCoeff_apply_lt (Fin.lt_def.mp (Finset.mem_Iio.mp hk))]
  rw [hsplit, Finset.prod_union hdisj, hpref, one_mul]

private lemma sicVarV_last_zero (n : ℕ) (γ : ℝ) (hn : n - 1 < n) (x : Fin n → ℝ) :
    sicVarV n γ 0 ⟨n - 1, hn⟩ x = (n : ℝ)⁻¹ * x ⟨n - 1, hn⟩ := by
  rw [sicVarV_apply]
  have hn_pos : 0 < n := Nat.zero_lt_of_lt hn
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hsum : ∑ k : Fin n, bCoeff γ 0 (n - 1) k * x k =
      bCoeff γ 0 (n - 1) (n - 1) * x ⟨n - 1, hn⟩ := by
    refine Finset.sum_eq_single (⟨n - 1, hn⟩ : Fin n) (fun k _ hkne ↦ ?_) (fun hnot ↦ ?_)
    · have hklt : (k : ℕ) < n - 1 := by
        have hk := k.isLt; have hval : (k : ℕ) ≠ n - 1 := fun h ↦ hkne (Fin.ext h); omega
      simp [bCoeff_apply_lt hklt]
    · exact absurd (Finset.mem_univ _) hnot
  rw [hsum, bCoeff_apply_le le_rfl, show ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) by
      rw [Nat.cast_sub hn_pos]; ring,
    show (1 + (n : ℝ) * γ - ((n - 1 : ℕ) : ℝ) * γ * 0) / (n : ℝ) - γ = (n : ℝ)⁻¹ by
      field_simp [hne]; ring]

/-- Weakest-signal tail probability for perfect SIC ($\xi = 0$):
$\mathbb{P}(V_{n-1} \ge c) = \exp(-n c)$ for $0 < n$ and $0 \le c$. -/
theorem measureReal_sicVarV_last_ge {n : ℕ} (hn : n - 1 < n) (γ : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (Measure.pi fun _ : Fin n ↦ expMeasure 1).real {x | c ≤ sicVarV n γ 0 ⟨n - 1, hn⟩ x} =
      Real.exp (-(n * c)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn)
  have hevent : {x : Fin n → ℝ | c ≤ sicVarV n γ 0 ⟨n - 1, hn⟩ x} =
      (fun x : Fin n → ℝ ↦ x ⟨n - 1, hn⟩) ⁻¹' Set.Ici ((n : ℝ) * c) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici, sicVarV_last_zero n γ hn x]
    rw [inv_mul_eq_div, le_div_iff₀ hn_pos]; constructor <;> intro h <;> linarith
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hmp := measurePreserving_eval (fun _ : Fin n ↦ expMeasure 1) ⟨n - 1, hn⟩
  have heval : (Measure.pi fun _ : Fin n ↦ expMeasure 1).real
      ((fun x : Fin n → ℝ ↦ x ⟨n - 1, hn⟩) ⁻¹' Set.Ici ((n : ℝ) * c)) =
      (expMeasure 1).real (Set.Ici ((n : ℝ) * c)) := by
    conv_rhs => rw [← hmp.map_eq]
    exact (map_measureReal_apply (measurable_pi_apply (⟨n - 1, hn⟩ : Fin n))
      measurableSet_Ici).symm
  rw [hevent, heval, measureReal_congr (Ioi_ae_eq_Ici (μ := expMeasure 1) (a := (n : ℝ) * c)).symm,
    TauCeti.Probability.measureReal_Ioi_expMeasure one_pos ((n : ℝ) * c),
    ite_eq_left (mul_nonneg hn_pos.le hc), one_mul]

/-- Outage-calibrated weakest-signal tail probability: for $\varepsilon \in [0, 1)$,
$\mathbb{P}(V_{n-1} \ge c(\varepsilon)) = (1 - \varepsilon)^n$. -/
theorem measureReal_sicVarV_last_ge_outageConst {n : ℕ} (hn : n - 1 < n) (γ : ℝ) {ε : ℝ}
    (hε : ε ∈ Set.Ico 0 1) :
    (Measure.pi fun _ : Fin n ↦ expMeasure 1).real
        {x | outageConst ε ≤ sicVarV n γ 0 ⟨n - 1, hn⟩ x} = (1 - ε) ^ n := by
  rw [measureReal_sicVarV_last_ge hn γ (outageConst_nonneg hε),
    show -((n : ℝ) * outageConst ε) = (n : ℝ) * (-outageConst ε) by ring,
    Real.exp_nat_mul, exp_neg_outageConst hε.2]

end MomentsAndLaplace

/-! ### 5. Capture-Only Exact Mean and Asymptotic Sum-Rate -/

section CaptureTheorem

private lemma captureDecoded_prob_eq {n : ℕ} {c γ : ℝ} (hc : 0 ≤ c) (hγ : 0 < γ)
    (hnc : 0 < c ∨ 1 < n) (j : Fin n) :
    (Measure.pi fun _ : Fin n ↦ expMeasure 1).real {y | captureDecoded n c γ y j} =
      Real.exp (-c) / (1 + γ) ^ (n - 1) := by
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ expMeasure 1
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let Z : (Fin n → ℝ) → ℝ := fun y ↦ ∑ r ∈ Finset.univ.erase j, y r
  let X : (Fin n → ℝ) → ℝ := fun y ↦ y j
  have hZ_meas : Measurable Z :=
    Finset.measurable_sum (Finset.univ.erase j) fun r _ ↦ measurable_pi_apply r
  have hevent_ae : {y : Fin n → ℝ | captureDecoded n c γ y j} =ᵐ[μ]
      {y : Fin n → ℝ | c + γ * Z y ≤ X y} := by
    filter_upwards [ae_forall_pos_pi_expMeasure n] with y hy
    simp only [captureDecoded_iff, captureSNIR_apply]
    have hden_pos : 0 < c / γ + Z y := by
      rcases hnc with hc_pos | _
      · exact add_pos_of_pos_of_nonneg (div_pos hc_pos hγ) (Finset.sum_nonneg fun r _ ↦ (hy r).le)
      · have hcard : 0 < (Finset.univ.erase j).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨r, hr⟩ := Finset.card_pos.mp hcard
        exact add_pos_of_nonneg_of_pos (div_nonneg hc hγ.le)
          (Finset.sum_pos' (fun s _ ↦ (hy s).le) ⟨r, hr, hy r⟩)
    rw [le_div_iff₀ hden_pos, show γ * (c / γ + Z y) = c + γ * Z y by field_simp [hγ.ne']]
  have hind : IndepFun Z X μ := by
    have h0 := (iIndepFun_pi (μ := fun _ : Fin n ↦ expMeasure 1)
      (fun _ ↦ aemeasurable_id)).indepFun_finsetSum_of_notMem₀
      (fun r ↦ (measurable_pi_apply r).aemeasurable) (Finset.notMem_erase j Finset.univ)
    refine h0.congr (ae_of_all _ fun y ↦ ?_) (ae_of_all _ fun _ ↦ rfl)
    simp only [Z, id_eq, Finset.sum_apply]
  have hlaw_prod : HasLaw (fun y ↦ (Z y, X y)) ((μ.map Z).prod (expMeasure 1)) μ :=
    hind.hasLaw_prod ⟨hZ_meas.aemeasurable, rfl⟩
      ⟨(measurable_pi_apply j).aemeasurable,
        (measurePreserving_eval (fun _ : Fin n ↦ expMeasure 1) j).map_eq⟩
  have hS : MeasurableSet {p : ℝ × ℝ | c + γ * p.1 ≤ p.2} :=
    measurableSet_le (measurable_const.add (measurable_const.mul measurable_fst)) measurable_snd
  have htonelli : ((μ.map Z).prod (expMeasure 1)) {p : ℝ × ℝ | c + γ * p.1 ≤ p.2} =
      ∫⁻ y, (expMeasure 1) (Set.Ici (c + γ * Z y)) ∂μ := by
    rw [Measure.prod_apply hS, lintegral_map (measurable_measure_prodMk_left hS) hZ_meas]; rfl
  let a : Fin n → ℝ := fun r ↦ if r = j then 0 else γ
  have ha_pos : ∀ r : Fin n, 0 < 1 + a r * 1 := fun r ↦ by dsimp [a]; split_ifs <;> linarith
  have hZ_sum (y : Fin n → ℝ) : γ * Z y = 1 * ∑ r : Fin n, a r * y r := by
    have hsplit := (Finset.add_sum_erase Finset.univ (fun r ↦ a r * y r) (Finset.mem_univ j)).symm
    have herase : ∑ r ∈ Finset.univ.erase j, a r * y r = γ * Z y := by
      dsimp only [Z]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r hr ↦ by simp [a, Finset.ne_of_mem_erase hr]
    rw [one_mul, hsplit, herase]; simp [a]
  have hint_exp : Integrable (fun y : Fin n → ℝ ↦ Real.exp (-c) * Real.exp (-(γ * Z y))) μ := by
    simp_rw [hZ_sum]
    exact (ProbabilityTheory.integrable_exp_neg_mul_linearComb_pi_expMeasure n one_pos a ha_pos)
      |>.const_mul (Real.exp (-c))
  have hae_exp : (fun y ↦ (expMeasure 1) (Set.Ici (c + γ * Z y))) =ᵐ[μ]
      fun y ↦ ENNReal.ofReal (Real.exp (-c) * Real.exp (-(γ * Z y))) := by
    filter_upwards [ae_forall_pos_pi_expMeasure n] with y hy
    have hnn : 0 ≤ c + γ * Z y :=
      add_nonneg hc (mul_nonneg hγ.le (Finset.sum_nonneg fun r _ ↦ (hy r).le))
    rw [measure_congr (Ioi_ae_eq_Ici (μ := expMeasure 1) (a := c + γ * Z y)).symm,
      TauCeti.Probability.measure_Ioi_expMeasure one_pos (c + γ * Z y), ite_eq_left hnn,
      one_mul, ← Real.exp_add]
    congr 2; ring
  rw [measureReal_congr hevent_ae,
    hlaw_prod.measureReal_eq (p := fun p : ℝ × ℝ ↦ c + γ * p.1 ≤ p.2) hS,
    measureReal_def, htonelli, lintegral_congr_ae hae_exp,
    ← ofReal_integral_eq_lintegral_ofReal hint_exp (ae_of_all _ fun _ ↦ by positivity),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity), integral_const_mul]
  simp_rw [hZ_sum]
  rw [ProbabilityTheory.integral_exp_neg_mul_linearComb_pi_expMeasure n one_pos a ha_pos]
  have hprod_den : ∏ r : Fin n, (1 : ℝ) / (1 + a r * 1) = 1 / (1 + γ) ^ (n - 1) := by
    have hsplit := (Finset.mul_prod_erase Finset.univ (fun r ↦ (1 : ℝ) / (1 + a r * 1))
      (Finset.mem_univ j)).symm
    have herase : ∏ r ∈ Finset.univ.erase j, (1 : ℝ) / (1 + a r * 1) = 1 / (1 + γ) ^ (n - 1) := by
      have hterm : ∀ r ∈ Finset.univ.erase j, (1 : ℝ) / (1 + a r * 1) = 1 / (1 + γ) := fun r hr ↦ by
        simp [a, Finset.ne_of_mem_erase hr]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
        one_div, one_div, inv_pow]
    rw [hsplit, show (1 : ℝ) / (1 + a j * 1) = 1 by simp [a], one_mul, herase]
  rw [hprod_den]; ring

private lemma meanDecodedCapture_eq_aux {n : ℕ} {c γ : ℝ} (hc : 0 ≤ c) (hγ : 0 < γ)
    (hnc : 0 < c ∨ 1 < n) :
    meanDecodedCapture n c γ = Real.exp (-c) * n / (1 + γ) ^ (n - 1) := by
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ expMeasure 1
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hsum_fn : (fun y : Fin n → ℝ ↦ (captureDecodedCount n c γ y : ℝ)) =
      fun y ↦ ∑ j : Fin n, ({y | captureDecoded n c γ y j}.indicator (fun _ ↦ (1 : ℝ)) y) := by
    classical
    funext y
    simp only [captureDecodedCount_def, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero, Set.indicator_apply, Set.mem_ofPred_eq]
  have hint_ind : ∀ j ∈ (Finset.univ : Finset (Fin n)), Integrable (fun y : Fin n → ℝ ↦
      {y | captureDecoded n c γ y j}.indicator (fun _ ↦ (1 : ℝ)) y) μ :=
    fun j _ ↦ (integrable_const (1 : ℝ)).indicator (measurableSet_captureDecoded n c γ j)
  rw [meanDecodedCapture_def, hsum_fn, integral_finsetSum Finset.univ hint_ind]
  have hterm (j : Fin n) :
      ∫ y : Fin n → ℝ, {y | captureDecoded n c γ y j}.indicator (fun _ ↦ (1 : ℝ)) y ∂μ =
        Real.exp (-c) / (1 + γ) ^ (n - 1) := by
    rw [integral_indicator (measurableSet_captureDecoded n c γ j), setIntegral_const, smul_eq_mul,
      mul_one]
    exact captureDecoded_prob_eq hc hγ hnc j
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Exact mean number of decoded packets under capture-only reception (no SIC) for `0 < n`,
`0 < c`, and `0 < γ`. -/
theorem meanDecodedCapture_eq {n : ℕ} {c γ : ℝ} (hn : 0 < n) (hc : 0 < c) (hγ : 0 < γ) :
    meanDecodedCapture n c γ = Real.exp (-c) * n / (1 + γ) ^ (n - 1) := by
  rcases n with _ | _
  · exact absurd hn (Nat.not_lt_zero 0)
  · exact meanDecodedCapture_eq_aux hc.le hγ (Or.inl hc)

/-- Exact mean number of decoded packets under capture-only reception for `1 < n`, `0 ≤ c`, and
`0 < γ` (including `c = 0`). -/
theorem meanDecodedCapture_eq_of_one_lt {n : ℕ} {c γ : ℝ} (hn : 1 < n) (hc : 0 ≤ c) (hγ : 0 < γ) :
    meanDecodedCapture n c γ = Real.exp (-c) * n / (1 + γ) ^ (n - 1) :=
  meanDecodedCapture_eq_aux hc hγ (Or.inr hn)

/-- Outage-calibrated capture-only mean decoded count for `0 < n`, `ε ∈ Set.Ioo 0 1`, `0 < γ`. -/
theorem meanDecodedCapture_outageConst_eq {n : ℕ} {ε γ : ℝ} (hn : 0 < n) (hε : ε ∈ Set.Ioo 0 1)
    (hγ : 0 < γ) : meanDecodedCapture n (outageConst ε) γ = (1 - ε) * n / (1 + γ) ^ (n - 1) := by
  rw [meanDecodedCapture_eq hn (outageConst_pos hε) hγ, exp_neg_outageConst hε.2]

/-- Asymptotic capture-only sum-rate limit for target SNIR scaling $\gamma_n = 1 / (\alpha n)$. -/
theorem tendsto_sumRateCapture {α c : ℝ} (hα : 0 < α) (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ ↦ sumRateCapture n c (1 / (α * n))) atTop
      (𝓝 (Real.exp (-c) / Real.log 2 * (1 / α) * Real.exp (-1 / α))) := by
  have hev : (fun n : ℕ ↦ sumRateCapture n c (1 / (α * n))) =ᶠ[atTop] fun n : ℕ ↦
      (Real.exp (-c) / Real.log 2) * ((n : ℝ) * Real.log (1 + (1 / α) / n)) *
        ((1 + (1 / α) / n) ^ n)⁻¹ * (1 + (1 / α) / n) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hγ_pos : 0 < 1 / (α * n) := by positivity
    have hbase_ne : (1 : ℝ) + (1 / α) / n ≠ 0 := by positivity
    rw [sumRateCapture_def, spectralEfficiency_def, meanDecodedCapture_eq_of_one_lt hn hc hγ_pos]
    have hsucc : (1 + (1 / α) / n) ^ n = (1 + (1 / α) / n) ^ (n - 1 + 1) := by congr 1; omega
    have hpow : (1 + (1 / α) / n) ^ (n - 1) = (1 + (1 / α) / n) ^ n / (1 + (1 / α) / n) := by
      rw [hsucc, pow_succ, mul_div_cancel_right₀ _ hbase_ne]
    rw [show (1 : ℝ) / (α * n) = (1 / α) / n by ring, hpow]; field_simp [hbase_ne]
  have hlog : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log (1 + (1 / α) / n)) atTop (𝓝 (1 / α)) := by
    refine Real.tendsto_nat_mul_log_one_add_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hn_ne]
  have hexp : Tendsto (fun n : ℕ ↦ ((1 + (1 / α) / n) ^ n)⁻¹) atTop (𝓝 (Real.exp (-1 / α))) := by
    simpa only [← Real.exp_neg, neg_div] using
      (Real.tendsto_one_add_div_pow_exp (1 / α)).inv₀ (Real.exp_ne_zero (1 / α))
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (1 / α : ℝ) / (n : ℝ)) atTop (𝓝 (1 : ℝ)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (1 / α : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  have hlim := (((tendsto_const_nhds (x := Real.exp (-c) / Real.log 2)).mul hlog).mul hexp).mul h1
  rw [mul_one] at hlim; exact hlim.congr' hev.symm

/-- Outage-calibrated asymptotic capture-only sum-rate limit for `ε ∈ Set.Ico 0 1`, `0 < α`. -/
theorem tendsto_sumRateCapture_outageConst {α ε : ℝ} (hα : 0 < α) (hε : ε ∈ Set.Ico 0 1) :
    Tendsto (fun n : ℕ ↦ sumRateCapture n (outageConst ε) (1 / (α * n))) atTop
      (𝓝 ((1 - ε) / Real.log 2 * (1 / α) * Real.exp (-1 / α))) := by
  simpa only [exp_neg_outageConst hε.2] using tendsto_sumRateCapture hα (outageConst_nonneg hε)

/-- Upper bound $\frac{1 - \varepsilon}{\log 2} \frac{1}{\alpha} e^{-1/\alpha} \le
\frac{1 - \varepsilon}{e \log 2}$ for $\varepsilon < 1$ and $\alpha > 0$. -/
theorem captureAsymptoticSumRate_le {ε α : ℝ} (hε : ε < 1) (hα : 0 < α) :
    (1 - ε) / Real.log 2 * (1 / α) * Real.exp (-1 / α) ≤
      (1 - ε) / (Real.exp 1 * Real.log 2) := by
  have hu : 0 < 1 / α := one_div_pos.mpr hα
  have hlog : Real.log (1 / α) - 1 / α ≤ -1 := by linarith [Real.log_le_sub_one_of_pos hu]
  have h2 : (1 / α) * Real.exp (-1 / α) ≤ (Real.exp 1)⁻¹ := by
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_sub, Real.exp_log hu, div_eq_mul_inv, ← Real.exp_neg, ← neg_div,
      Real.exp_neg 1] at hexp; exact hexp
  have hc_pos : 0 < (1 - ε) / Real.log 2 := div_pos (sub_pos.mpr hε) (Real.log_pos (by norm_num))
  calc (1 - ε) / Real.log 2 * (1 / α) * Real.exp (-1 / α) =
        ((1 - ε) / Real.log 2) * ((1 / α) * Real.exp (-1 / α)) := by ring
    _ ≤ ((1 - ε) / Real.log 2) * (Real.exp 1)⁻¹ := mul_le_mul_of_nonneg_left h2 hc_pos.le
    _ = (1 - ε) / (Real.exp 1 * Real.log 2) := by ring

/-- Maximum asymptotic capture-only sum-rate $(1 - \varepsilon) / (e \log 2)$ at $\alpha = 1$. -/
theorem captureAsymptoticSumRate_one (ε : ℝ) :
    (1 - ε) / Real.log 2 * (1 / 1) * Real.exp (-1 / 1) = (1 - ε) / (Real.exp 1 * Real.log 2) := by
  rw [div_one, div_one, Real.exp_neg]; ring

end CaptureTheorem

/-! ### 6. Counterexample Witnesses -/

section ErrataWitnesses

private lemma measureReal_exp_Ioo_pos {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    0 < (expMeasure 1).real (Set.Ioo a b) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hunion : Set.Ioi a = Set.Ioo a b ∪ Set.Ici b := by
    ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
    exact ⟨fun hxa ↦ (lt_or_ge x b).imp (fun hxb ↦ ⟨hxa, hxb⟩) id,
      fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ hab.trans_le h2)⟩
  have hdisj : Disjoint (Set.Ioo a b) (Set.Ici b) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2 h1.2
  have hmeas := measureReal_union (μ := expMeasure 1) hdisj measurableSet_Ici
  rw [← hunion, measureReal_congr (Ioi_ae_eq_Ici (μ := expMeasure 1) (a := b)).symm,
    TauCeti.Probability.measureReal_Ioi_expMeasure one_pos a,
    TauCeti.Probability.measureReal_Ioi_expMeasure one_pos b,
    ite_eq_left ha, ite_eq_left (ha.trans hab.le), one_mul, one_mul] at hmeas
  have hexp : Real.exp (-b) < Real.exp (-a) := Real.exp_lt_exp.mpr (by linarith)
  linarith

private lemma measureReal_pi_finTwo_Ioo_pos {a₀ b₀ a₁ b₁ : ℝ}
    (ha₀ : 0 ≤ a₀) (hab₀ : a₀ < b₀) (ha₁ : 0 ≤ a₁) (hab₁ : a₁ < b₁) :
    0 < (Measure.pi fun _ : Fin 2 ↦ expMeasure 1).real
      {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo a₀ b₀ ∧ x 1 ∈ Set.Ioo a₁ b₁} := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hbox : {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo a₀ b₀ ∧ x 1 ∈ Set.Ioo a₁ b₁} =
      Set.univ.pi ![Set.Ioo a₀ b₀, Set.Ioo a₁ b₁] := by ext x; simp [Fin.forall_fin_two]
  rw [hbox, measureReal_def, Measure.pi_pi, Fin.prod_univ_two, ENNReal.toReal_mul]
  exact mul_pos (measureReal_exp_Ioo_pos ha₀ hab₀) (measureReal_exp_Ioo_pos ha₁ hab₁)

private lemma bCoeff_witness_vals :
    bCoeff 1 (1 / 2) 0 0 = 1 ∧ bCoeff 1 (1 / 2) 0 1 = 0 ∧
      bCoeff 1 (1 / 2) 1 0 = -(1 / 2) ∧ bCoeff 1 (1 / 2) 1 1 = 1 / 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [bCoeff_apply_le le_rfl]; norm_num
  · rw [bCoeff_apply_le (by norm_num)]; norm_num
  · rw [bCoeff_apply_lt (by norm_num)]; norm_num
  · rw [bCoeff_apply_le le_rfl]; norm_num

/-- Counterexample showing that omitting the prefix terms $k < j$ in $V_j$ strictly enlarges the
decoding event $\{1 \le V_2\}$ (`0`-based `j = 1`) with positive probability at
$n = 2, \gamma = 1, \xi = 1/2$. -/
theorem erratum_eq_10_omits_prefix_sum :
    0 < (Measure.pi fun _ : Fin 2 ↦ expMeasure 1).real
      ({x : Fin 2 → ℝ | (1 : ℝ) ≤ ∑ k ∈ Finset.Ici (1 : Fin 2), bCoeff 1 (1 / 2) 1 k * x k} \
        {x : Fin 2 → ℝ | (1 : ℝ) ≤ sicVarV 2 1 (1 / 2) 1 x}) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hsub : {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo 1 2 ∧ x 1 ∈ Set.Ioo 4 5} ⊆
      ({x : Fin 2 → ℝ | (1 : ℝ) ≤ ∑ k ∈ Finset.Ici (1 : Fin 2), bCoeff 1 (1 / 2) 1 k * x k} \
        {x : Fin 2 → ℝ | (1 : ℝ) ≤ sicVarV 2 1 (1 / 2) 1 x}) := by
    intro x ⟨hx0, hx1⟩
    have ⟨_, _, hb10, hb11⟩ := bCoeff_witness_vals
    have hIci : Finset.Ici (1 : Fin 2) = {1} := by ext k; fin_cases k <;> simp
    have htrunc : ∑ k ∈ Finset.Ici (1 : Fin 2), bCoeff 1 (1 / 2) 1 k * x k = (1 / 4) * x 1 := by
      rw [hIci, Finset.sum_singleton]; simpa using congrArg (· * x 1) hb11
    have hfull : sicVarV 2 1 (1 / 2) 1 x = -(1 / 2) * x 0 + (1 / 4) * x 1 := by
      rw [sicVarV_apply, Fin.sum_univ_two]
      change bCoeff 1 (1 / 2) 1 0 * x 0 + bCoeff 1 (1 / 2) 1 1 * x 1 = _; rw [hb10, hb11]
    exact ⟨by simp only [Set.mem_ofPred_eq, htrunc]; linarith [hx1.1],
      by simp only [Set.mem_ofPred_eq, hfull, not_le]; linarith [hx0.1, hx1.2]⟩
  exact lt_of_lt_of_le
    (measureReal_pi_finTwo_Ioo_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (measureReal_mono hsub)

/-- Counterexample showing that omitting the prefix terms $k < j$ falsely predicts full decoding
$m = 2$ on a positive-measure event where `sicDecodedCount` is strictly less than $2$. -/
theorem erratum_eq_10_decoded_mismatch :
    0 < (Measure.pi fun _ : Fin 2 ↦ expMeasure 1).real
      {x : Fin 2 → ℝ |
        (∀ j : Fin 2, (1 : ℝ) ≤ ∑ k ∈ Finset.Ici j, bCoeff 1 (1 / 2) j k * x k) ∧
          ¬ sicVarVDecodedUpTo 2 1 1 (1 / 2) x 2 ∧
          sicDecodedCount 2 1 1 (1 / 2) (ProbabilityTheory.renyiDescending 2 x) < 2} := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hsub : {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo 1 2 ∧ x 1 ∈ Set.Ioo 4 5} ⊆ {x : Fin 2 → ℝ |
      (∀ j : Fin 2, (1 : ℝ) ≤ ∑ k ∈ Finset.Ici j, bCoeff 1 (1 / 2) j k * x k) ∧
        ¬ sicVarVDecodedUpTo 2 1 1 (1 / 2) x 2 ∧
        sicDecodedCount 2 1 1 (1 / 2) (ProbabilityTheory.renyiDescending 2 x) < 2} := by
    intro x ⟨hx0, hx1⟩
    have ⟨hb00, hb01, hb10, hb11⟩ := bCoeff_witness_vals
    have hIci0 : Finset.Ici (0 : Fin 2) = {0, 1} := by ext k; fin_cases k <;> simp
    have hIci1 : Finset.Ici (1 : Fin 2) = {1} := by ext k; fin_cases k <;> simp
    have htrunc : ∀ j : Fin 2,
        (1 : ℝ) ≤ ∑ k ∈ Finset.Ici j, bCoeff 1 (1 / 2) j k * x k := fun j ↦ by
      fin_cases j
      · change (1 : ℝ) ≤ ∑ k ∈ Finset.Ici (0 : Fin 2), bCoeff 1 (1 / 2) 0 k * x k
        rw [hIci0, Finset.sum_pair (by decide)]
        change (1 : ℝ) ≤ bCoeff 1 (1 / 2) 0 0 * x 0 + bCoeff 1 (1 / 2) 0 1 * x 1
        rw [hb00, hb01]; linarith [hx0.1]
      · change (1 : ℝ) ≤ ∑ k ∈ Finset.Ici (1 : Fin 2), bCoeff 1 (1 / 2) 1 k * x k
        rw [hIci1, Finset.sum_singleton]; change (1 : ℝ) ≤ bCoeff 1 (1 / 2) 1 1 * x 1
        rw [hb11]; linarith [hx1.1]
    have hV1 : ¬ (1 : ℝ) ≤ sicVarV 2 1 (1 / 2) 1 x := by
      rw [sicVarV_apply, Fin.sum_univ_two]
      change ¬ (1 : ℝ) ≤ bCoeff 1 (1 / 2) 1 0 * x 0 + bCoeff 1 (1 / 2) 1 1 * x 1
      rw [hb10, hb11, not_le]; linarith [hx0.1, hx1.2]
    have hnot : ¬ sicVarVDecodedUpTo 2 1 1 (1 / 2) x 2 := fun h ↦ hV1 (h 1 (by norm_num))
    have hxnn : ∀ k : Fin 2, 0 ≤ x k := fun k ↦ by
      fin_cases k
      · change 0 ≤ x 0; linarith [hx0.1]
      · change 0 ≤ x 1; linarith [hx1.1]
    have hcnt : sicDecodedCount 2 1 1 (1 / 2) (ProbabilityTheory.renyiDescending 2 x) < 2 := by
      rw [sicDecodedCount_renyiDescending_eq one_pos one_pos (by norm_num) hxnn]
      by_contra hge; push Not at hge
      exact hnot ((le_sicVarVDecodedCount_iff 2 1 1 (1 / 2) x 2).mp hge).2
    exact ⟨htrunc, hnot, hcnt⟩
  exact lt_of_lt_of_le
    (measureReal_pi_finTwo_Ioo_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (measureReal_mono hsub)

/-- Counterexample showing that $V_1 < 0$ (`0`-based $V_0 = X_0 - \frac{1}{2} X_1 < 0$) occurs
with strictly positive probability at $n = 2, \gamma = 2, \xi = 0$. -/
theorem erratum_vj_not_nonneg :
    0 < (Measure.pi fun _ : Fin 2 ↦ expMeasure 1).real
      {x : Fin 2 → ℝ | sicVarV 2 2 0 0 x < 0} := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hsub : {x : Fin 2 → ℝ | x 0 ∈ Set.Ioo 0 1 ∧ x 1 ∈ Set.Ioo 3 4} ⊆
      {x : Fin 2 → ℝ | sicVarV 2 2 0 0 x < 0} := by
    intro x ⟨hx0, hx1⟩
    have hb00 : bCoeff 2 0 0 0 = 1 := by rw [bCoeff_apply_le le_rfl]; norm_num
    have hb01 : bCoeff 2 0 0 1 = -(1 / 2) := by rw [bCoeff_apply_le (by norm_num)]; norm_num
    simp only [Set.mem_ofPred_eq, sicVarV_apply, Fin.sum_univ_two]
    change bCoeff 2 0 0 0 * x 0 + bCoeff 2 0 0 1 * x 1 < 0; rw [hb00, hb01]; linarith [hx0.2, hx1.1]
  exact lt_of_lt_of_le
    (measureReal_pi_finTwo_Ioo_pos le_rfl one_pos (by norm_num) (by norm_num))
    (measureReal_mono hsub)

/-- Counterexample showing that the truncated tail sums $\sum_{k \ge 1} b_{1k}$ and
$\sum_{k \ge 1} b_{1k}^2$ (`0`-based `j = 1`, i.e., $1$-based $j = 2$) disagree with
$\mathbb{E}[V_2]$ and $\mathrm{Var}(V_2)$ at $n = 2, \gamma = 1, \xi = 1 / 2$. -/
theorem erratum_eq_61_62_omits_prefix_terms :
    (∫ x, sicVarV 2 1 (1 / 2) 1 x ∂(Measure.pi fun _ ↦ expMeasure 1) ≠
        ∑ k ∈ Finset.Ici (1 : Fin 2), bCoeff 1 (1 / 2) 1 k) ∧
      (Var[sicVarV 2 1 (1 / 2) 1; Measure.pi fun _ ↦ expMeasure 1] ≠
        ∑ k ∈ Finset.Ici (1 : Fin 2), bCoeff 1 (1 / 2) 1 k ^ 2) := by
  have ⟨_, _, hb10, hb11⟩ := bCoeff_witness_vals
  have hIci : Finset.Ici (1 : Fin 2) = {1} := by ext k; fin_cases k <;> simp
  rw [integral_sicVarV, variance_sicVarV, Fin.sum_univ_two, Fin.sum_univ_two, hIci,
    Finset.sum_singleton, Finset.sum_singleton]
  change (bCoeff 1 (1 / 2) 1 0 + bCoeff 1 (1 / 2) 1 1 ≠ bCoeff 1 (1 / 2) 1 1) ∧
    (bCoeff 1 (1 / 2) 1 0 ^ 2 + bCoeff 1 (1 / 2) 1 1 ^ 2 ≠ bCoeff 1 (1 / 2) 1 1 ^ 2)
  rw [hb10, hb11]; norm_num

/-- Counterexample showing that replacing the constant numerator $(n - j + 1)$ by $(n - j)$ in
$1$-based indexing (`0`-based `j = 0`, i.e., $1$-based $j = 1$) disagrees with $\mathrm{Var}(V_1)$
(`0`-based `sicVarV 2 γ 0 0`) at $n = 2, \gamma = 1/2, \xi = 0$. -/
theorem erratum_eq_79_missing_one :
    let γ : ℝ := 1 / (1 * 2)
    let a : ℝ := 1 + ((0 : ℝ) + 1) * γ - (0 : ℝ) * γ * 0
    let wrongVar : ℝ := a ^ 2 * (∑ k ∈ Finset.Ico (0 : ℕ) 2, ((k : ℝ) + 1)⁻¹ ^ 2) -
      2 * (a / (1 * 2)) * (∑ k ∈ Finset.Ico (0 : ℕ) 2, ((k : ℝ) + 1)⁻¹) +
      ((2 : ℝ) - 1 + (1 - 1 : ℝ) * 0 ^ 2) / (1 ^ 2 * 2 ^ 2)
    Var[sicVarV 2 γ 0 0; Measure.pi fun _ ↦ expMeasure 1] ≠ wrongVar := by
  dsimp only; rw [variance_sicVarV_eq]
  have h1 : (harmonic 2 : ℝ) - harmonic 0 = 1 + 1 / 2 := by
    rw [harmonic_succ, harmonic_succ, harmonic_zero]; norm_num
  have h2 : ∑ k ∈ Finset.Ico (0 : ℕ) 2, ((k : ℝ) + 1)⁻¹ ^ 2 = 1 + 1 / 4 := by
    rw [show Finset.Ico (0 : ℕ) 2 = {0, 1} by decide, Finset.sum_pair (by decide)]; norm_num
  have h3 : ∑ k ∈ Finset.Ico (0 : ℕ) 2, ((k : ℝ) + 1)⁻¹ = 1 + 1 / 2 := by
    rw [show Finset.Ico (0 : ℕ) 2 = {0, 1} by decide, Finset.sum_pair (by decide)]; norm_num
  simp only [Fin.val_zero, CharP.cast_eq_zero, zero_add, mul_zero, sub_zero, ne_eq]
  rw [h1, h2, h3]; norm_num

end ErrataWitnesses

end Papers.arxiv_2405_12937
