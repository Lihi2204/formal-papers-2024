module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shlomi Vituri, Meir Feder, "Universal Batch
   Learning Under The Misspecification Setting", arXiv:2405.07252 (v2),
   https://arxiv.org/abs/2405.07252. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07252.MinimaxRegret
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

import PaperLib.InformationTheory.Entropy.Shannon
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Min-Max Regret Bounds and Epsilon-Shell Localization

Formalization of Section III-B (`Bounding the Min-Max Regret`, Lemma 1 `\label{lemma1}`, and
Theorem 2 `\label{Thm2}`, `main.tex:352-457`) of `arXiv:2405.07252v2`.

## Source correspondence

* Section III-A (`main.tex:348`) in `arXiv:2405.07252v2`: `regret_eq_condCapacity_of_setDiv_eq_top`.
* Section III-B (`Bounding the Min-Max Regret`, `main.tex:352-457`) in `arXiv:2405.07252v2`:
  Lemma 1 (`\label{lemma1}`, `main.tex:358-367`) and Theorem 2 (`\label{Thm2}`,
  `main.tex:408-457`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory InformationTheory Set Filter

namespace Papers.arxiv_2405_07252

section CapacityBridges

variable {Y : Type*}

private lemma sum_support_eq_one {α : Type*} {p : PMF α} (hp : p.support.Finite) :
    ∑ x ∈ hp.toFinset, p x = 1 :=
  (tsum_eq_sum (s := hp.toFinset) fun _ hx ↦ not_not.mp fun hne ↦
    hx (hp.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr hne))).symm.trans p.tsum_coe

private lemma sum_pmf_toReal_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ x : α, (p x).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _), (tsum_fintype _).symm.trans
    p.tsum_coe, ENNReal.toReal_one]

private lemma sum_support_toReal_eq_one {α : Type*} {p : PMF α} (hp : p.support.Finite) :
    ∑ x ∈ hp.toFinset, (p x).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _), sum_support_eq_one hp,
    ENNReal.toReal_one]

/-- Conditional mutual information under any finitely supported prior is at most `log |Y|`. -/
lemma priorCondMutualInfo_le_log_card [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (p : PMF (PMF (Fin N → Y))) (hp : p.support.Finite) :
    priorCondMutualInfo hN p ≤ ENNReal.ofReal (Real.log (Fintype.card Y)) :=
  (priorExpectation_condKLDiv_ge hN p hp (fun _ ↦ PMF.uniformFintype Y)).trans <| by
    rw [priorExpectation_eq_sum p hp]
    refine (Finset.sum_le_sum fun P _ ↦ mul_le_mul_of_nonneg_left
      (condKLDiv_le_log_card_uniform hN P) zero_le).trans_eq ?_
    rw [← Finset.sum_mul, sum_support_eq_one hp, one_mul]

/-- Conditional capacity of any model class `Φ` over alphabet `Y` is at most `log |Y|`. -/
theorem condCapacity_le_log_card [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (Φ : Set (PMF (Fin N → Y))) :
    condCapacity hN Φ ≤ ENNReal.ofReal (Real.log (Fintype.card Y)) :=
  condCapacity_def hN Φ ▸ iSup₂_le fun p hp ↦ priorCondMutualInfo_le_log_card hN p hp.1

/-- Conditional capacity of any model class over a finite nonempty alphabet is finite. -/
lemma condCapacity_ne_top [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (Φ : Set (PMF (Fin N → Y))) : condCapacity hN Φ ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (condCapacity_le_log_card hN Φ)

/-- The min-max batch regret $R^*_N(\Theta, \Phi)$ never exceeds $C_{c,N}(\Phi)$. -/
theorem minimaxBatchRegret_le_condCapacity [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (Θ Φ : Set (PMF (Fin N → Y))) :
    minimaxBatchRegret hN Θ Φ ≤ (condCapacity hN Φ : EReal) := by
  by_cases hΦ : Φ.Nonempty
  · have hstep1 : minimaxBatchRegret hN Θ Φ ≤ minimaxBatchRegret hN Φ Φ := by
      rw [minimaxBatchRegret_def, minimaxBatchRegret_def]
      refine iInf_mono fun Q ↦ iSup₂_le fun P_φ hφ ↦ le_iSup₂_of_le P_φ hφ <|
        iSup₂_le fun _ _ ↦ le_iSup₂_of_le P_φ hφ ?_
      rw [batchRegret_def, batchRegret_def]
      exact EReal.sub_le_sub le_rfl (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
        (by rw [condKLDivModel_self]; exact zero_le))
    refine hstep1.trans <| (thmFirst_minmax_regret hN hΦ Subset.rfl).trans_le
      (iSup₂_le fun p hp ↦ ?_)
    rw [regretObjective_def]
    exact (by simpa using EReal.sub_le_sub le_rfl (EReal.coe_ennreal_nonneg _) :
      _ ≤ (priorCondMutualInfo hN p : EReal)).trans (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
        (condCapacity_def hN Φ ▸ le_iSup₂_of_le p hp le_rfl))
  · rw [Set.not_nonempty_iff_eq_empty] at hΦ; subst hΦ; rw [minimaxBatchRegret_def]; simp

/-- The min-max batch regret $R^*_N(\Theta, \Phi)$ is never `⊤`. -/
lemma minimaxBatchRegret_ne_top [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (Θ Φ : Set (PMF (Fin N → Y))) : minimaxBatchRegret hN Θ Φ ≠ ⊤ :=
  ne_top_of_le_ne_top (by simpa using condCapacity_ne_top hN Φ)
    (minimaxBatchRegret_le_condCapacity hN Θ Φ)

/-- Lower bound of Theorem 2 (`arXiv:2405.07252v2`, eq. 26): for nonempty $\Theta \subseteq \Phi$,
$C_{c,N}(\Theta) \le R^*_N(\Theta, \Phi)$. -/
theorem condCapacity_le_minimaxBatchRegret [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    {Θ Φ : Set (PMF (Fin N → Y))} (hΘ : Θ.Nonempty) (hsub : Θ ⊆ Φ) :
    (condCapacity hN Θ : EReal) ≤ minimaxBatchRegret hN Θ Φ := by
  have hprior : ∀ p, IsFinPriorOn Θ p →
      (priorCondMutualInfo hN p : EReal) ≤ minimaxBatchRegret hN Θ Φ := fun p hp ↦ by
    have hpen : priorExpectation p (fun P_φ ↦ condSetDiv hN P_φ Θ) = 0 := by
      rw [priorExpectation_eq_sum p hp.1]; exact Finset.sum_eq_zero fun P hP ↦ by
        simp [condSetDiv_eq_zero_of_mem hN (hp.2 (hp.1.mem_toFinset.mp hP))]
    rw [show (priorCondMutualInfo hN p : EReal) = regretObjective hN Θ p by
      simp [regretObjective_def, hpen], thmFirst_minmax_regret hN hΘ hsub]
    exact le_iSup₂_of_le p ⟨hp.1, hp.2.trans hsub⟩ le_rfl
  obtain ⟨P₀, hP₀⟩ := hΘ; set M : EReal := minimaxBatchRegret hN Θ Φ
  have h0_le : (0 : EReal) ≤ M :=
    (EReal.coe_ennreal_nonneg _).trans (hprior (PMF.pure P₀) (isFinPriorOn_pure hP₀))
  have hM_top : M ≠ ⊤ := minimaxBatchRegret_ne_top hN Θ Φ
  have hM_bot : M ≠ ⊥ := ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) h0_le)
  have hcap : condCapacity hN Θ ≤ ENNReal.ofReal M.toReal := condCapacity_def hN Θ ▸
    iSup₂_le fun p hp ↦ by
      have hpM := (hprior p hp).trans_eq (EReal.coe_toReal hM_top hM_bot).symm
      have hne : priorCondMutualInfo hN p ≠ ∞ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (priorCondMutualInfo_le_log_card hN p hp.1)
      rw [← EReal.coe_ennreal_toReal hne, EReal.coe_le_coe_iff] at hpM
      exact (ENNReal.ofReal_toReal hne).symm.trans_le (ENNReal.ofReal_le_ofReal hpM)
  rw [← EReal.coe_toReal hM_top hM_bot]
  exact (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hcap).trans (by
    simp [EReal.coe_nonneg.mp (h0_le.trans_eq (EReal.coe_toReal hM_top hM_bot).symm)])

/-- Monotonicity of `minimaxBatchRegret hN Θ ·` in the data-generating class `Φ`. -/
lemma minimaxBatchRegret_mono_right [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    {Θ Φ₁ Φ₂ : Set (PMF (Fin N → Y))} (hsub : Φ₁ ⊆ Φ₂) :
    minimaxBatchRegret hN Θ Φ₁ ≤ minimaxBatchRegret hN Θ Φ₂ := by
  rw [minimaxBatchRegret_def, minimaxBatchRegret_def]
  exact iInf_mono fun Q ↦ iSup₂_le fun P_φ hφ ↦ le_iSup₂_of_le P_φ (hsub hφ) le_rfl

/-- **Section III-A Extreme-Support Remark** (`main.tex:348`): when every distribution in
$\Phi \setminus \Theta$ has infinite conditional KL divergence to $\Theta$, any finite-objective
prior concentrates on $\Theta$, so $R^*_N(\Theta, \Phi) = C_{c,N}(\Theta)$. -/
theorem regret_eq_condCapacity_of_setDiv_eq_top [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    {Θ Φ : Set (PMF (Fin N → Y))} (hΘ : Θ.Nonempty) (hsub : Θ ⊆ Φ)
    (hinf : ∀ P_φ ∈ Φ, P_φ ∉ Θ → condSetDiv hN P_φ Θ = ∞) :
    minimaxBatchRegret hN Θ Φ = (condCapacity hN Θ : EReal) := by
  refine le_antisymm ?_ (condCapacity_le_minimaxBatchRegret hN hΘ hsub)
  rw [thmFirst_minmax_regret hN hΘ hsub]
  refine iSup₂_le fun p hp ↦ ?_
  by_cases hpΘ : (p.support : Set (PMF (Fin N → Y))) ⊆ Θ
  · rw [regretObjective_def]
    exact (by simpa using EReal.sub_le_sub le_rfl (EReal.coe_ennreal_nonneg _) :
        _ ≤ (priorCondMutualInfo hN p : EReal)).trans
      (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
        (condCapacity_def hN Θ ▸ le_iSup₂_of_le p ⟨hp.1, hpΘ⟩ le_rfl))
  · rw [Set.not_subset] at hpΘ
    rcases hpΘ with ⟨P_φ, hPsupp, hPnot⟩
    have hP_pos : p P_φ ≠ 0 := (PMF.mem_support_iff _ _).mp hPsupp
    have hD_top : priorExpectation p (fun P ↦ condSetDiv hN P Θ) = ∞ := by
      rw [priorExpectation_eq_sum p hp.1, ← top_le_iff]
      exact (ENNReal.mul_eq_top.mpr (Or.inl ⟨hP_pos, hinf P_φ (hp.2 hPsupp) hPnot⟩)).symm.le.trans
        (Finset.single_le_sum (f := fun P ↦ p P * condSetDiv hN P Θ) (fun _ _ ↦ zero_le)
          (hp.1.mem_toFinset.mpr hPsupp))
    rw [regretObjective_def, hD_top, EReal.coe_ennreal_top, EReal.sub_top]
    exact bot_le

end CapacityBridges

section LemmaOne

variable {Y : Type*}

private lemma mixturePredictor_ne_zero_of_sup [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    {p : PMF (PMF (Fin N → Y))} (hp : p.support.Finite) {P : PMF (Fin N → Y)}
    (hP : p P ≠ 0) {y : Fin N → Y} (hy : P y ≠ 0) :
    mixturePredictor hN p (batchPrefix hN y) (testOutcome hN y) ≠ 0 := by
  have hmix : mixtureJointPMF p y ≠ 0 := by
    rw [mixtureJointPMF_apply_eq_sum p hp y]; intro hsum
    exact mul_ne_zero hP hy
      (Finset.sum_eq_zero_iff.mp hsum P (hp.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr hP)))
  rw [mixturePredictor_def, modelCondKernel_def,
    dite_eq_right (fun h ↦ False.elim (prefixPMF_ne_zero_of_ne_zero hN hmix h)),
    PMF.ofFintype_apply, snocSeq_batchPrefix_testOutcome]
  exact (ENNReal.ofReal_pos.mpr (condProb_pos_of_ne_zero hN hmix)).ne'

private lemma toReal_klDiv_pmf_eq_sum [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {r m : PMF Y} (hsub : r.support ⊆ m.support) :
    (klDiv r.toMeasure m.toMeasure).toReal =
      ∑ x : Y, (r x).toReal * Real.log ((r x).toReal / (m x).toReal) := by
  have hac : r.toMeasure ≪ m.toMeasure := Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ by
    rw [r.toMeasure_apply hs]; rw [m.toMeasure_apply hs, tsum_eq_zero_iff] at h0
    refine tsum_eq_zero_iff.mpr fun x ↦ ?_
    by_cases hx : x ∈ s
    · simp [hx, not_not.mp fun hne ↦
        hsub ((r.mem_support_iff x).2 hne) (by simpa [hx] using h0 x)]
    · simp [hx]
  rw [toReal_klDiv_of_measure_eq hac (by simp), integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hrx : r x = 0
  · simp [Measure.real, r.toMeasure_apply_singleton x (measurableSet_singleton x), hrx]
  have hm_ne : m.toMeasure {x} ≠ 0 := by
    rw [m.toMeasure_apply_singleton x (measurableSet_singleton x)]
    exact hsub ((r.mem_support_iff x).2 hrx)
  simp only [smul_eq_mul, Measure.real, llr_def]
  rw [Measure.rnDeriv_eq_measure_singleton_div hm_ne (measure_ne_top _ _),
    r.toMeasure_apply_singleton x (measurableSet_singleton x),
    m.toMeasure_apply_singleton x (measurableSet_singleton x), ENNReal.toReal_div]

private lemma priorExpectation_condKLDiv_mix_sub [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    [MeasurableSpace (Fin N → Y)] [MeasurableSingletonClass (Fin N → Y)]
    {r p : PMF (PMF (Fin N → Y))} (hr : r.support.Finite) (hp : p.support.Finite)
    (hdom : ∀ P, r P ≠ 0 → p P ≠ 0) :
    (priorExpectation r (fun P ↦ condKLDiv hN P (mixturePredictor hN p))).toReal -
        (priorCondMutualInfo hN r).toReal ≤
      (klDiv (mixtureJointPMF r).toMeasure (mixtureJointPMF p).toMeasure).toReal := by
  let Qr := mixtureJointPMF r; let Q := mixtureJointPMF p
  have hQr_sub : Qr.support ⊆ Q.support := fun y hy ↦ by
    rw [PMF.mem_support_iff, mixtureJointPMF_apply_eq_sum r hr y] at hy
    obtain ⟨P, _, hPy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    have hpP := hdom P (mul_ne_zero_iff.mp hPy).1
    rw [PMF.mem_support_iff, mixtureJointPMF_apply_eq_sum p hp y]
    exact fun hsum ↦ mul_ne_zero hpP (mul_ne_zero_iff.mp hPy).2 (Finset.sum_eq_zero_iff.mp hsum P
      (hp.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr hpP)))
  have hsupp_mp : ∀ {q : PMF (PMF (Fin N → Y))}, q.support.Finite → (∀ P, r P ≠ 0 → q P ≠ 0) →
      ∀ P ∈ hr.toFinset, ∀ y, P y ≠ 0 →
        mixturePredictor hN q (batchPrefix hN y) (testOutcome hN y) ≠ 0 :=
    fun hqf hqd P hP _ hy ↦ mixturePredictor_ne_zero_of_sup hN hqf
      (hqd P ((PMF.mem_support_iff _ _).mp (hr.mem_toFinset.mp hP))) hy
  have hsupp_r := hsupp_mp hr fun _ h ↦ h; have hsupp_p := hsupp_mp hp hdom
  rw [priorCondMutualInfo_eq_priorExpectation_condKLDiv hN r hr, priorExpectation_eq_sum r hr,
    priorExpectation_eq_sum r hr, ENNReal.toReal_sum (fun P hP ↦ ENNReal.mul_ne_top
      (PMF.apply_ne_top _ _) (condKLDiv_eq_ofReal_sum hN (hsupp_p P hP) ▸ ENNReal.ofReal_ne_top)),
    ENNReal.toReal_sum (fun P hP ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (condKLDiv_eq_ofReal_sum hN (hsupp_r P hP) ▸ ENNReal.ofReal_ne_top)),
    ← Finset.sum_sub_distrib]
  have hterm : ∀ P ∈ hr.toFinset,
      (r P * condKLDiv hN P (mixturePredictor hN p)).toReal -
        (r P * condKLDiv hN P (mixturePredictor hN r)).toReal =
      (r P).toReal * ∑ y : Fin N → Y, (P y).toReal * (Real.log ((Qr y).toReal / (Q y).toReal) -
        Real.log ((prefixPMF hN Qr (batchPrefix hN y)).toReal /
          (prefixPMF hN Q (batchPrefix hN y)).toReal)) := fun P hP ↦ by
    have hrP : r P ≠ 0 := (PMF.mem_support_iff _ _).mp (hr.mem_toFinset.mp hP)
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, condKLDiv_eq_ofReal_sum hN (hsupp_p P hP),
      condKLDiv_eq_ofReal_sum hN (hsupp_r P hP),
      ENNReal.toReal_ofReal (sum_condProb_log_nonneg hN P (hsupp_p P hP)),
      ENNReal.toReal_ofReal (sum_condProb_log_nonneg hN P (hsupp_r P hP)),
      ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hPy : P y = 0; · simp [hPy]
    have hQr_y : Qr y ≠ 0 := fun hsum ↦ by
      rw [mixtureJointPMF_apply_eq_sum r hr y] at hsum
      exact mul_ne_zero hrP hPy (Finset.sum_eq_zero_iff.mp hsum P hP)
    have hQ_y := hQr_sub ((Qr.mem_support_iff y).2 hQr_y)
    have h1 := condProb_pos_of_ne_zero hN hPy
    have h2 := ENNReal.toReal_pos hQr_y (PMF.apply_ne_top _ _)
    have h3 := ENNReal.toReal_pos hQ_y (PMF.apply_ne_top _ _)
    have h4 := ENNReal.toReal_pos (prefixPMF_ne_zero_of_ne_zero hN hQr_y) (PMF.apply_ne_top _ _)
    have h5 := ENNReal.toReal_pos (prefixPMF_ne_zero_of_ne_zero hN hQ_y) (PMF.apply_ne_top _ _)
    rw [mixturePredictor_def, toReal_modelCondKernel_of_ne_zero hN hQ_y, mixturePredictor_def,
      toReal_modelCondKernel_of_ne_zero hN hQr_y, condProb_def hN Q, condProb_def hN Qr,
      ← mul_sub, Real.log_div h1.ne' (div_pos h3 h5).ne', Real.log_div h1.ne' (div_pos h2 h4).ne',
      Real.log_div h3.ne' h5.ne', Real.log_div h2.ne' h4.ne',
      Real.log_div h2.ne' h3.ne', Real.log_div h4.ne' h5.ne']; ring
  rw [Finset.sum_congr rfl hterm]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  have hQr_sum : ∀ y, ∑ P ∈ hr.toFinset, (r P).toReal * (P y).toReal = (Qr y).toReal := fun y ↦ by
    rw [mixtureJointPMF_apply_eq_sum r hr y, ENNReal.toReal_sum
      (fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
    exact Finset.sum_congr rfl fun P _ ↦ ENNReal.toReal_mul.symm
  simp_rw [← mul_assoc, ← Finset.sum_mul, hQr_sum, mul_sub]
  rw [Finset.sum_sub_distrib, ← toReal_klDiv_pmf_eq_sum hQr_sub]
  have hpref_nn : 0 ≤ discreteKLDiv (fun u ↦ (prefixPMF hN Qr u).toReal)
      (fun u ↦ (prefixPMF hN Q u).toReal) :=
    discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
      (sum_pmf_toReal_eq_one _) (sum_pmf_toReal_eq_one _) fun u hu ↦ by
      by_cases hQu : prefixPMF hN Q u = 0
      · simp [show prefixPMF hN Qr u = 0 by
          rw [prefixPMF_apply_eq_sum, Finset.sum_eq_zero_iff]; intro z _
          by_contra hz; exact prefixPMF_ne_zero_of_ne_zero hN
            (hQr_sub ((Qr.mem_support_iff _).2 hz)) (by simpa using hQu)]
      · exact absurd hu (ENNReal.toReal_pos hQu (PMF.apply_ne_top _ _)).ne'
  rw [discreteKLDiv_eq_sum] at hpref_nn
  have hpref_eq : ∑ y : Fin N → Y, (Qr y).toReal * Real.log ((prefixPMF hN Qr
      (batchPrefix hN y)).toReal / (prefixPMF hN Q (batchPrefix hN y)).toReal) = ∑ u,
      (prefixPMF hN Qr u).toReal * Real.log ((prefixPMF hN Qr u).toReal /
        (prefixPMF hN Q u).toReal) := by
    rw [← Equiv.sum_comp (seqSplitEquiv hN).symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [seqSplitEquiv_symm_apply, batchPrefix_snocSeq, ← Finset.sum_mul]
    rw [prefixPMF_apply_eq_sum, ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _)]
  linarith

/-- Mixture sub-concavity of conditional mutual information (`arXiv:2405.07252v2`, proof of
Lemma 1, eq. `\ref{lem4}`). -/
lemma priorCondMutualInfo_mix_le [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    {a b : ℝ≥0} (hab : a + b = 1) {p₁ p₀ : PMF (PMF (Fin N → Y))}
    (hp₁ : p₁.support.Finite) (hp₀ : p₀.support.Finite) :
    (priorCondMutualInfo hN (p₁.mix hab p₀)).toReal ≤
      (a : ℝ) * (priorCondMutualInfo hN p₁).toReal +
        (b : ℝ) * (priorCondMutualInfo hN p₀).toReal + Real.binEntropy (a : ℝ) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · obtain rfl : b = 1 := by simpa using hab
    simp [show p₁.mix hab p₀ = p₀ by ext x; simp]
  rcases eq_or_ne b 0 with rfl | hb0
  · obtain rfl : a = 1 := by simpa using hab
    simp [show p₁.mix hab p₀ = p₁ by ext x; simp]
  have ha : 0 < a := pos_iff_ne_zero.mpr ha0; have hb : 0 < b := pos_iff_ne_zero.mpr hb0
  have hp : (p₁.mix hab p₀).support.Finite := by
    rw [PMF.support_mix ha hb hab]; exact hp₁.union hp₀
  have hdom₁ : ∀ P, p₁ P ≠ 0 → (p₁.mix hab p₀) P ≠ 0 :=
    fun P h ↦ by simp [PMF.mix_apply, ha.ne', h]
  have hdom₀ : ∀ P, p₀ P ≠ 0 → (p₁.mix hab p₀) P ≠ 0 :=
    fun P h ↦ by simp [PMF.mix_apply, hb.ne', h]
  let _ : MeasurableSpace (Fin N → Y) := ⊤
  have _ : MeasurableSingletonClass (Fin N → Y) := ⟨fun _ ↦ trivial⟩
  have hne_exp : ∀ {r : PMF (PMF (Fin N → Y))} (hr : r.support.Finite),
      (∀ P, r P ≠ 0 → (p₁.mix hab p₀) P ≠ 0) → priorExpectation r
        (fun P ↦ condKLDiv hN P (mixturePredictor hN (p₁.mix hab p₀))) ≠ ∞ := by
    intro r hr hd; rw [priorExpectation_eq_sum r hr]
    exact ENNReal.sum_ne_top.mpr fun P hP ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (condKLDiv_eq_ofReal_sum hN (fun _ hy ↦ mixturePredictor_ne_zero_of_sup hN hp
        (hd P ((PMF.mem_support_iff _ _).mp (hr.mem_toFinset.mp hP))) hy) ▸ ENNReal.ofReal_ne_top)
  have hE_real : (priorCondMutualInfo hN (p₁.mix hab p₀)).toReal =
      (a : ℝ) * (priorExpectation p₁
        (fun P ↦ condKLDiv hN P (mixturePredictor hN (p₁.mix hab p₀)))).toReal +
      (b : ℝ) * (priorExpectation p₀
        (fun P ↦ condKLDiv hN P (mixturePredictor hN (p₁.mix hab p₀)))).toReal := by
    rw [priorCondMutualInfo_eq_priorExpectation_condKLDiv hN _ hp, priorExpectation_mix hab,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (hne_exp hp₁ hdom₁))
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (hne_exp hp₀ hdom₀)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]
  have hsh_sub :=
    pmfShannonEntropyReal_mix_sub_eq ha hb hab (mixtureJointPMF p₁) (mixtureJointPMF p₀)
  have hsh_le :=
    pmfShannonEntropyReal_mix_le_add_binEntropy hab (mixtureJointPMF p₁) (mixtureJointPMF p₀)
  rw [← mixtureJointPMF_mix hab p₁ p₀] at hsh_sub hsh_le
  linarith [(mul_sub (a : ℝ) _ _).symm.trans_le (mul_le_mul_of_nonneg_left
      (priorExpectation_condKLDiv_mix_sub hN hp₁ hp hdom₁) (ha.le : (0 : ℝ) ≤ a)),
    (mul_sub (b : ℝ) _ _).symm.trans_le (mul_le_mul_of_nonneg_left
      (priorExpectation_condKLDiv_mix_sub hN hp₀ hp hdom₀) (hb.le : (0 : ℝ) ≤ b))]

/-- **Lemma 1** (`\label{lemma1}`, `main.tex:358-367`):
$J(a \pi_1 + b \pi_0) \le a J(\pi_1) + b J(\pi_0) + h_{\mathrm{bin}}(a)$. -/
theorem lemma1_regretObjective_mix [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (Θ : Set (PMF (Fin N → Y))) {a b : ℝ≥0} (hab : a + b = 1)
    {p₁ p₀ : PMF (PMF (Fin N → Y))} (hp₁ : p₁.support.Finite) (hp₀ : p₀.support.Finite) :
    regretObjective hN Θ (p₁.mix hab p₀) ≤
      (a : EReal) * regretObjective hN Θ p₁ +
        (b : EReal) * regretObjective hN Θ p₀ + (Real.binEntropy (a : ℝ) : EReal) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · obtain rfl : b = 1 := by simpa using hab
    simp [show p₁.mix hab p₀ = p₀ by ext x; simp]
  rcases eq_or_ne b 0 with rfl | hb0
  · obtain rfl : a = 1 := by simpa using hab
    simp [show p₁.mix hab p₀ = p₁ by ext x; simp]
  have ha : 0 < a := pos_iff_ne_zero.mpr ha0; have hb : 0 < b := pos_iff_ne_zero.mpr hb0
  have hp : (p₁.mix hab p₀).support.Finite := by
    rw [PMF.support_mix ha hb hab]; exact hp₁.union hp₀
  let D₁ := priorExpectation p₁ (fun P_φ ↦ condSetDiv hN P_φ Θ)
  let D₀ := priorExpectation p₀ (fun P_φ ↦ condSetDiv hN P_φ Θ)
  let D := priorExpectation (p₁.mix hab p₀) (fun P_φ ↦ condSetDiv hN P_φ Θ)
  have hD_eq : D = (a : ℝ≥0∞) * D₁ + (b : ℝ≥0∞) * D₀ := priorExpectation_mix hab p₁ p₀ _
  by_cases hD₁ : D₁ = ∞
  · rw [regretObjective_def, show priorExpectation (p₁.mix hab p₀) _ = ∞ from by
      change D = ∞; rw [hD_eq, hD₁, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr ha.ne'), top_add]]
    simp
  by_cases hD₀ : D₀ = ∞
  · rw [regretObjective_def, show priorExpectation (p₁.mix hab p₀) _ = ∞ from by
      change D = ∞; rw [hD_eq, hD₀, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hb.ne'), add_top]]
    simp
  have hD_ne : D ≠ ∞ := hD_eq ▸ ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top hD₁, ENNReal.mul_ne_top ENNReal.coe_ne_top hD₀⟩
  have hI_ne : ∀ {r : PMF (PMF (Fin N → Y))}, r.support.Finite → priorCondMutualInfo hN r ≠ ∞ :=
    fun hr ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (priorCondMutualInfo_le_log_card hN _ hr)
  have hD_real : D.toReal = (a : ℝ) * D₁.toReal + (b : ℝ) * D₀.toReal := by
    rw [hD_eq, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hD₁)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hD₀), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.coe_toReal, ENNReal.coe_toReal]
  have hcoe : ∀ c : ℝ≥0, (c : EReal) = ((c : ℝ) : EReal) := fun _ ↦ by norm_cast
  rw [regretObjective_def, regretObjective_def, regretObjective_def, hcoe a, hcoe b,
    ← EReal.coe_ennreal_toReal (hI_ne hp), ← EReal.coe_ennreal_toReal hD_ne,
    ← EReal.coe_ennreal_toReal (hI_ne hp₁), ← EReal.coe_ennreal_toReal hD₁,
    ← EReal.coe_ennreal_toReal (hI_ne hp₀), ← EReal.coe_ennreal_toReal hD₀]
  norm_cast; linarith [priorCondMutualInfo_mix_le hN hab hp₁ hp₀]

end LemmaOne

section TheoremTwo

variable {Y : Type*}

/-- The $\epsilon$-KL shell $\Theta_\epsilon = \{P_\phi \in \Phi : D_{c,N}(P_\phi \| \Theta) <
\epsilon\}$ (`arXiv:2405.07252v2`, Theorem 2, `main.tex:416`). -/
@[expose] def epsShell [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (Θ Φ : Set (PMF (Fin N → Y))) (ε : ℝ) : Set (PMF (Fin N → Y)) :=
  {P ∈ Φ | condSetDiv hN P Θ < ENNReal.ofReal ε}

/-- Definitional unfolding of `epsShell`. -/
lemma epsShell_def [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (Θ Φ : Set (PMF (Fin N → Y))) (ε : ℝ) :
    epsShell hN Θ Φ ε = {P ∈ Φ | condSetDiv hN P Θ < ENNReal.ofReal ε} := rfl

@[simp]
lemma mem_epsShell_iff [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    {Θ Φ : Set (PMF (Fin N → Y))} {ε : ℝ} {P : PMF (Fin N → Y)} :
    P ∈ epsShell hN Θ Φ ε ↔ P ∈ Φ ∧ condSetDiv hN P Θ < ENNReal.ofReal ε := Iff.rfl

/-- When $\Theta \subseteq \Phi$ and $0 < \epsilon$, $\Theta \subseteq \Theta_\epsilon$. -/
lemma subset_epsShell [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    {Θ Φ : Set (PMF (Fin N → Y))} (hsub : Θ ⊆ Φ) {ε : ℝ} (hε : 0 < ε) :
    Θ ⊆ epsShell hN Θ Φ ε := fun _ hP ↦
  ⟨hsub hP, by rw [condSetDiv_eq_zero_of_mem hN hP]; exact ENNReal.ofReal_pos.mpr hε⟩

/-- The $\epsilon$-shell $\Theta_\epsilon$ is a subset of $\Phi$. -/
lemma epsShell_subset [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    (Θ Φ : Set (PMF (Fin N → Y))) (ε : ℝ) : epsShell hN Θ Φ ε ⊆ Φ := fun _ hP ↦ hP.1

private lemma minimaxBatchRegret_nonneg [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    {Θ Φ : Set (PMF (Fin N → Y))} (hΘ : Θ.Nonempty) (hsub : Θ ⊆ Φ) :
    (0 : EReal) ≤ minimaxBatchRegret hN Θ Φ :=
  (EReal.coe_ennreal_nonneg _).trans (condCapacity_le_minimaxBatchRegret hN hΘ hsub)

private lemma minimaxBatchRegret_ne_bot [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    {Θ Φ : Set (PMF (Fin N → Y))} (hΘ : Θ.Nonempty) (hsub : Θ ⊆ Φ) :
    minimaxBatchRegret hN Θ Φ ≠ ⊥ :=
  ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (minimaxBatchRegret_nonneg hN hΘ hsub))

private lemma tsum_indicator_finset_eq {α : Type*} (p : PMF α) (S : Finset α)
    {c : ℝ≥0} (hc : ∑ P ∈ S, (p P).toReal = (c : ℝ)) :
    ∑' P, ((S : Set α).indicator p) P = (c : ℝ≥0∞) := by
  rw [tsum_eq_sum (s := S) fun P hP ↦ by simp [Set.indicator_of_notMem hP],
    Finset.sum_congr rfl fun P hP ↦ Set.indicator_of_mem hP _]
  have hne : ∑ P ∈ S, p P ≠ ∞ := ENNReal.sum_ne_top.mpr fun _ _ ↦ PMF.apply_ne_top _ _
  rw [← ENNReal.ofReal_toReal hne, ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _), hc,
    ENNReal.ofReal_coe_nnreal]

private lemma exists_mem_support_of_sum_pos {α : Type*} {p : PMF α} {S : Finset α}
    (hpos : 0 < ∑ P ∈ S, (p P).toReal) : ∃ P ∈ (S : Set α), P ∈ p.support := by
  by_contra hn; push Not at hn
  exact hpos.ne' (Finset.sum_eq_zero fun P hP ↦ by
    have hns := hn P hP; rw [PMF.mem_support_iff, not_not] at hns; simp [hns])

private lemma regretObjective_le_bound_of_isFinPriorOn [Fintype Y] [Nonempty Y]
    {N : ℕ} (hN : 1 ≤ N) {Θ Φ : Set (PMF (Fin N → Y))}
    (hΘ : Θ.Nonempty) (hsub : Θ ⊆ Φ) {ε : ℝ} (hε : 0 < ε)
    (hlam : (condCapacity hN Φ).toReal / ε ≤ 1 / 2)
    {p : PMF (PMF (Fin N → Y))} (hp : IsFinPriorOn Φ p) :
    regretObjective hN Θ p ≤
      (((condCapacity hN Φ).toReal / ε : ℝ) : EReal) * minimaxBatchRegret hN Θ Φ +
        ((1 - (condCapacity hN Φ).toReal / ε : ℝ) : EReal) *
          minimaxBatchRegret hN Θ (epsShell hN Θ Φ ε) +
        (Real.binEntropy ((condCapacity hN Φ).toReal / ε) : EReal) := by
  classical
  set lamBar : ℝ := (condCapacity hN Φ).toReal / ε
  set R : EReal := minimaxBatchRegret hN Θ Φ
  set Rε : EReal := minimaxBatchRegret hN Θ (epsShell hN Θ Φ ε)
  have hsubε := subset_epsShell hN hsub hε
  have hRε_nn : (0 : EReal) ≤ Rε := minimaxBatchRegret_nonneg hN hΘ hsubε
  have hRε_le_R : Rε ≤ R := minimaxBatchRegret_mono_right hN (epsShell_subset hN Θ Φ ε)
  have hR_top : R ≠ ⊤ := minimaxBatchRegret_ne_top hN Θ Φ
  have hRε_top : Rε ≠ ⊤ := minimaxBatchRegret_ne_top hN Θ (epsShell hN Θ Φ ε)
  have hR_bot : R ≠ ⊥ := minimaxBatchRegret_ne_bot hN hΘ hsub
  have hRε_bot : Rε ≠ ⊥ := minimaxBatchRegret_ne_bot hN hΘ hsubε
  have hlamBar_nn : 0 ≤ lamBar := div_nonneg ENNReal.toReal_nonneg hε.le
  have hR_le : Rε.toReal ≤ R.toReal := by
    rwa [← EReal.coe_le_coe_iff, EReal.coe_toReal hRε_top hRε_bot, EReal.coe_toReal hR_top hR_bot]
  have hRε_le_rhs : Rε ≤ (lamBar : EReal) * R + ((1 - lamBar : ℝ) : EReal) * Rε +
      (Real.binEntropy lamBar : EReal) := by
    rw [← EReal.coe_toReal hRε_top hRε_bot, ← EReal.coe_toReal hR_top hR_bot]
    norm_cast; nlinarith [Real.binEntropy_nonneg hlamBar_nn (hlam.trans (by norm_num))]
  by_cases hreg : regretObjective hN Θ p < 0
  · exact hreg.le.trans (hRε_nn.trans hRε_le_rhs)
  · push Not at hreg
    have hD_ne : priorExpectation p (fun P_φ ↦ condSetDiv hN P_φ Θ) ≠ ∞ := fun ht ↦ by
      rw [regretObjective_def, ht, EReal.coe_ennreal_top, EReal.sub_top] at hreg
      exact (EReal.bot_lt_coe 0).not_ge hreg
    have hIp_ne : priorCondMutualInfo hN p ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (priorCondMutualInfo_le_log_card hN p hp.1)
    have hD_le_C : (priorExpectation p (fun P_φ ↦ condSetDiv hN P_φ Θ)).toReal ≤
        (condCapacity hN Φ).toReal := by
      rw [regretObjective_def, ← EReal.coe_ennreal_toReal hIp_ne,
        ← EReal.coe_ennreal_toReal hD_ne, ← EReal.coe_sub, EReal.coe_nonneg] at hreg
      exact (sub_nonneg.mp hreg).trans (ENNReal.toReal_mono (condCapacity_ne_top hN Φ)
        (condCapacity_def hN Φ ▸ le_iSup₂_of_le p hp le_rfl))
    set S_out := hp.1.toFinset.filter (fun P ↦ ENNReal.ofReal ε ≤ condSetDiv hN P Θ)
    set S_in := hp.1.toFinset.filter (fun P ↦ ¬ ENNReal.ofReal ε ≤ condSetDiv hN P Θ)
    set lam : ℝ := ∑ P ∈ S_out, (p P).toReal
    have hlam_nn : 0 ≤ lam := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    have hS_fin : ∀ P ∈ hp.1.toFinset, condSetDiv hN P Θ ≠ ∞ := fun P hP hinf ↦ hD_ne <| by
      rw [priorExpectation_eq_sum p hp.1, ← top_le_iff]
      exact (ENNReal.mul_eq_top.mpr (Or.inl
        ⟨(PMF.mem_support_iff _ _).mp (hp.1.mem_toFinset.mp hP), hinf⟩)).symm.le.trans
        (Finset.single_le_sum (f := fun P' ↦ p P' * condSetDiv hN P' Θ) (fun _ _ ↦ zero_le) hP)
    have hlam_le : lam ≤ lamBar := (le_div_iff₀ hε).mpr <| by
      rw [priorExpectation_eq_sum p hp.1, ENNReal.toReal_sum fun P hP ↦
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (hS_fin P hP)] at hD_le_C
      simp_rw [ENNReal.toReal_mul] at hD_le_C
      calc lam * ε = ∑ P ∈ S_out, (p P).toReal * ε := by rw [Finset.sum_mul]
        _ ≤ ∑ P ∈ S_out, (p P).toReal * (condSetDiv hN P Θ).toReal := by
          refine Finset.sum_le_sum fun P hP ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have hle := ENNReal.toReal_mono (hS_fin P (Finset.mem_filter.mp hP).1)
            (Finset.mem_filter.mp hP).2
          simpa [ENNReal.toReal_ofReal hε.le] using hle
        _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).trans hD_le_C
    rcases eq_or_lt_of_le hlam_nn with hlam0 | hlam_pos
    · exact ((le_iSup₂_of_le p ⟨hp.1, fun P hP ↦ ⟨hp.2 hP, lt_of_not_ge fun hge ↦
        (ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hP) (PMF.apply_ne_top _ _)).ne'
          ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).mp hlam0.symm P
            (Finset.mem_filter.mpr ⟨hp.1.mem_toFinset.mpr hP, hge⟩))⟩⟩ le_rfl).trans_eq
        (thmFirst_minmax_regret hN hΘ hsubε).symm).trans hRε_le_rhs
    · have h1lam_pos : 0 < 1 - lam := by linarith [hlam_le.trans hlam]
      have hSin_sum : ∑ P ∈ S_in, (p P).toReal = 1 - lam := by
        have hpart := Finset.sum_filter_add_sum_filter_not hp.1.toFinset
          (fun P ↦ ENNReal.ofReal ε ≤ condSetDiv hN P Θ) (fun P ↦ (p P).toReal)
        rw [sum_support_toReal_eq_one hp.1] at hpart; linarith
      let a : ℝ≥0 := ⟨lam, hlam_nn⟩; let b : ℝ≥0 := ⟨1 - lam, h1lam_pos.le⟩
      have hab : a + b = 1 := Subtype.ext (add_sub_cancel lam 1)
      have ha_pos : 0 < a := Subtype.coe_lt_coe.mp hlam_pos
      have hb_pos : 0 < b := Subtype.coe_lt_coe.mp h1lam_pos
      let p₁ := p.filter (S_out : Set _) (exists_mem_support_of_sum_pos hlam_pos)
      let p₀ := p.filter (S_in : Set _) (exists_mem_support_of_sum_pos (by linarith))
      have hp_mix : p₁.mix hab p₀ = p := by
        ext P
        have hc : ∀ {c : ℝ≥0}, 0 < c → (c : ℝ≥0∞) * (c : ℝ≥0∞)⁻¹ = 1 := fun h ↦
          ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.mpr h.ne') ENNReal.coe_ne_top
        rw [PMF.mix_apply, PMF.filter_apply, PMF.filter_apply,
          tsum_indicator_finset_eq p S_out (c := a) rfl, tsum_indicator_finset_eq p S_in (c := b)
            hSin_sum, mul_comm _ ((a : ℝ≥0∞)⁻¹), ← mul_assoc, hc ha_pos, one_mul,
          mul_comm _ ((b : ℝ≥0∞)⁻¹), ← mul_assoc, hc hb_pos, one_mul]
        simp only [Set.indicator_apply, Finset.mem_coe, Finset.mem_filter, S_out, S_in]
        by_cases hP : P ∈ hp.1.toFinset
        · by_cases hge : ENNReal.ofReal ε ≤ condSetDiv hN P Θ <;> simp [hP, hge]
        · simp [hP, not_not.mp fun hne ↦
            hP (hp.1.mem_toFinset.mpr ((PMF.mem_support_iff _ _).mpr hne))]
      have hsub_sup : ∀ {s hs}, (p.filter s hs).support ⊆ p.support := fun {s hs} ↦ by
        rw [PMF.support_filter]; exact Set.inter_subset_right
      have hp₁_fin : IsFinPriorOn Φ p₁ := ⟨hp.1.subset hsub_sup, fun P hP ↦
        hp.2 (by rw [PMF.support_filter] at hP; exact hP.2)⟩
      have hp₀_fin : IsFinPriorOn (epsShell hN Θ Φ ε) p₀ := ⟨hp.1.subset hsub_sup, fun P hP ↦ by
        rw [PMF.support_filter] at hP
        exact ⟨hp.2 hP.2, lt_of_not_ge (Finset.mem_filter.mp hP.1).2⟩⟩
      have hrhs_mono : (a : EReal) * R + (b : EReal) * Rε + (Real.binEntropy (a : ℝ) : EReal) ≤
          (lamBar : EReal) * R + ((1 - lamBar : ℝ) : EReal) * Rε +
            (Real.binEntropy lamBar : EReal) := by
        have hcoe : ∀ c : ℝ≥0, (c : EReal) = ((c : ℝ) : EReal) := fun _ ↦ by norm_cast
        rw [hcoe a, hcoe b, ← EReal.coe_toReal hR_top hR_bot, ← EReal.coe_toReal hRε_top hRε_bot]
        norm_cast; rw [show (a : ℝ) = lam from rfl, show (b : ℝ) = 1 - lam from rfl]
        nlinarith [Real.binEntropy_strictMonoOn.monotoneOn
          ⟨hlam_nn, by linarith⟩ ⟨hlamBar_nn, by linarith⟩ hlam_le]
      exact (hp_mix ▸ lemma1_regretObjective_mix hN Θ hab hp₁_fin.1 hp₀_fin.1).trans
        ((add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left ((le_iSup₂_of_le p₁ hp₁_fin le_rfl).trans_eq
            (thmFirst_minmax_regret hN hΘ hsub).symm) (EReal.coe_nonneg.mpr a.2))
          (mul_le_mul_of_nonneg_left ((le_iSup₂_of_le p₀ hp₀_fin le_rfl).trans_eq
            (thmFirst_minmax_regret hN hΘ hsubε).symm) (EReal.coe_nonneg.mpr b.2)))
          le_rfl).trans hrhs_mono)

/-- **Theorem 2 (Finite-$N$ Regret Bounds)** (`\label{Thm2}`, `main.tex:408-457`). -/
theorem thm2_regretBounds_finite [Fintype Y] [Nonempty Y] {N : ℕ} (hN : 1 ≤ N)
    {Θ Φ : Set (PMF (Fin N → Y))} (hΘ : Θ.Nonempty) (hsub : Θ ⊆ Φ)
    {ε : ℝ} (hε : 0 < ε) (hlam : (condCapacity hN Φ).toReal / ε ≤ 1 / 2) :
    (condCapacity hN Θ : EReal) ≤ minimaxBatchRegret hN Θ Φ ∧
      minimaxBatchRegret hN Θ Φ ≤
        (condCapacity hN (epsShell hN Θ Φ ε) : EReal) +
          ((Real.binEntropy ((condCapacity hN Φ).toReal / ε) /
            (1 - (condCapacity hN Φ).toReal / ε) : ℝ) : EReal) := by
  refine ⟨condCapacity_le_minimaxBatchRegret hN hΘ hsub, ?_⟩
  set lamBar : ℝ := (condCapacity hN Φ).toReal / ε
  set R : EReal := minimaxBatchRegret hN Θ Φ
  set Rε : EReal := minimaxBatchRegret hN Θ (epsShell hN Θ Φ ε)
  have hR_le : R ≤ (lamBar : EReal) * R + ((1 - lamBar : ℝ) : EReal) * Rε +
      (Real.binEntropy lamBar : EReal) := (thmFirst_minmax_regret hN hΘ hsub).trans_le
    (iSup₂_le fun _ hp ↦ regretObjective_le_bound_of_isFinPriorOn hN hΘ hsub hε hlam hp)
  have hR_top := minimaxBatchRegret_ne_top hN Θ Φ
  have hRε_top := minimaxBatchRegret_ne_top hN Θ (epsShell hN Θ Φ ε)
  have hR_bot := minimaxBatchRegret_ne_bot hN hΘ hsub
  have hRε_bot := minimaxBatchRegret_ne_bot hN hΘ (subset_epsShell hN hsub hε)
  have h1lam_pos : 0 < 1 - lamBar := by linarith
  have hR_coe : (R.toReal : EReal) = R := EReal.coe_toReal hR_top hR_bot
  have hRε_coe : (Rε.toReal : EReal) = Rε := EReal.coe_toReal hRε_top hRε_bot
  have hR_le_Rε_err : R ≤ Rε + ((Real.binEntropy lamBar / (1 - lamBar) : ℝ) : EReal) := by
    rw [← hR_coe, ← hRε_coe] at hR_le ⊢
    norm_cast at hR_le ⊢
    linarith [(le_div_iff₀' h1lam_pos).mpr (by linarith :
        (1 - lamBar) * R.toReal ≤ (1 - lamBar) * Rε.toReal + Real.binEntropy lamBar),
      show ((1 - lamBar) * Rε.toReal + Real.binEntropy lamBar) / (1 - lamBar) =
        Rε.toReal + Real.binEntropy lamBar / (1 - lamBar) from by field_simp [h1lam_pos.ne']]
  exact hR_le_Rε_err.trans (add_le_add (minimaxBatchRegret_le_condCapacity hN Θ _) le_rfl)

/-- **Theorem 2 (Asymptotic Regret Bounds)** (`\label{Thm2}`, `main.tex:408-417`). -/
theorem thm2_regretBounds [Fintype Y] [Nonempty Y]
    (Θ Φ : ∀ N : ℕ, Set (PMF (Fin N → Y))) (ε : ℕ → ℝ)
    (hΘ : ∀ N, 1 ≤ N → (Θ N).Nonempty)
    (hsub : ∀ N, 1 ≤ N → Θ N ⊆ Φ N)
    (_hτ : Tendsto (fun N ↦ if hN : 1 ≤ N then (condCapacity hN (Φ N)).toReal else 0)
      atTop (𝓝 0))
    (hε : ∀ᶠ N in atTop, 0 < ε N)
    (hτ_div : Tendsto
      (fun N ↦ (if hN : 1 ≤ N then (condCapacity hN (Φ N)).toReal else 0) / ε N)
      atTop (𝓝 0)) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧
      ∀ᶠ N in atTop, ∀ (hN : 1 ≤ N),
        (condCapacity hN (Θ N) : EReal) ≤ minimaxBatchRegret hN (Θ N) (Φ N) ∧
          minimaxBatchRegret hN (Θ N) (Φ N) ≤
            (condCapacity hN (epsShell hN (Θ N) (Φ N) (ε N)) : EReal) + (r N : EReal) := by
  let lamBar : ℕ → ℝ := fun N ↦
    (if hN : 1 ≤ N then (condCapacity hN (Φ N)).toReal else 0) / ε N
  let r : ℕ → ℝ := fun N ↦ Real.binEntropy (lamBar N) / (1 - lamBar N)
  refine ⟨r, ?_, ?_⟩
  · have hbin : Tendsto (fun N ↦ Real.binEntropy (lamBar N)) atTop (𝓝 (Real.binEntropy 0)) :=
      Real.binEntropy_continuous.continuousAt.tendsto.comp hτ_div
    rw [Real.binEntropy_zero] at hbin
    have hd : Tendsto (fun N ↦ Real.binEntropy (lamBar N) / (1 - lamBar N)) atTop
        (𝓝 (0 / (1 - 0))) := hbin.div (tendsto_const_nhds.sub hτ_div) (by norm_num)
    simpa [r] using hd
  · have hev : ∀ᶠ N in atTop, lamBar N ≤ 1 / 2 := hτ_div.eventually (Iic_mem_nhds (by norm_num))
    filter_upwards [eventually_ge_atTop 1, hε, hev] with N _ hεN hlamN hN
    rw [show r N = Real.binEntropy ((condCapacity hN (Φ N)).toReal / ε N) /
        (1 - (condCapacity hN (Φ N)).toReal / ε N) by simp [r, lamBar, hN]]
    exact thm2_regretBounds_finite hN (hΘ N hN) (hsub N hN) hεN (by simpa [lamBar, hN] using hlamN)

end TheoremTwo

section NonVacuity

private def bernPMF (q : ℝ≥0) (hq : q ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ if b then (q : ℝ≥0∞) else ((1 - q : ℝ≥0) : ℝ≥0∞)) (by
    rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true, ENNReal.coe_sub]
    exact add_tsub_cancel_of_le (ENNReal.coe_le_coe.mpr hq))

private lemma bernPMF_ne_zero {q : ℝ≥0} (hq0 : 0 < q) (hq1 : q < 1) (b : Bool) :
    bernPMF q hq1.le b ≠ 0 := by
  cases b <;> simp only [bernPMF, PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte]
  · exact ENNReal.coe_ne_zero.mpr (tsub_pos_of_lt hq1).ne'
  · exact ENNReal.coe_ne_zero.mpr hq0.ne'

private def iidBernoulliSeq (N : ℕ) (q : ℝ≥0) (hq : q ≤ 1) : PMF (Fin N → Bool) :=
  PMF.ofFintype (fun y : Fin N → Bool ↦ ∏ i : Fin N, bernPMF q hq (y i)) (by
    rw [← Fintype.prod_sum (fun (_ : Fin N) (b : Bool) ↦ bernPMF q hq b)]
    simp_rw [(tsum_fintype _).symm.trans (bernPMF q hq).tsum_coe]; simp)

private lemma iidBernoulliSeq_snocSeq {N : ℕ} (hN : 1 ≤ N) (q : ℝ≥0) (hq : q ≤ 1)
    (u : Fin (N - 1) → Bool) (z : Bool) : iidBernoulliSeq N q hq (snocSeq hN u z) =
      (∏ i ∈ Finset.univ.erase ⟨N - 1, by omega⟩, bernPMF q hq (snocSeq hN u true i)) *
        bernPMF q hq z := by
  simp only [iidBernoulliSeq, PMF.ofFintype_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨N - 1, by omega⟩), mul_comm]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i hi ↦ ?_) (by simp [snocSeq_def])
  have hlt : i.1 < N - 1 := by
    have := i.2; have hne : i.1 ≠ N - 1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h); omega
  simp [snocSeq_def, hlt]

private lemma prefixPMF_iidBernoulliSeq {N : ℕ} (hN : 1 ≤ N) (q : ℝ≥0) (hq : q ≤ 1)
    (u : Fin (N - 1) → Bool) : prefixPMF hN (iidBernoulliSeq N q hq) u =
      ∏ i ∈ Finset.univ.erase ⟨N - 1, by omega⟩, bernPMF q hq (snocSeq hN u true i) := by
  rw [prefixPMF_apply_eq_sum]; simp_rw [iidBernoulliSeq_snocSeq hN q hq u, ← Finset.mul_sum,
    (tsum_fintype _).symm.trans (bernPMF q hq).tsum_coe, mul_one]

private lemma iidBernoulliSeq_ne_zero {N : ℕ} {q : ℝ≥0} (hq0 : 0 < q) (hq1 : q < 1)
    (y : Fin N → Bool) : iidBernoulliSeq N q hq1.le y ≠ 0 := by
  rw [iidBernoulliSeq, PMF.ofFintype_apply]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ bernPMF_ne_zero hq0 hq1 (y i)

private lemma condProb_iidBernoulliSeq {N : ℕ} (hN : 1 ≤ N) {q : ℝ≥0} (hq0 : 0 < q)
    (hq1 : q < 1) (y : Fin N → Bool) :
    condProb hN (iidBernoulliSeq N q hq1.le) y =
      (bernPMF q hq1.le (testOutcome hN y)).toReal := by
  conv_lhs => rw [← snocSeq_batchPrefix_testOutcome hN y]
  rw [condProb_def, batchPrefix_snocSeq, iidBernoulliSeq_snocSeq hN q hq1.le,
    prefixPMF_iidBernoulliSeq hN q hq1.le, ENNReal.toReal_mul, mul_div_cancel_left₀ _
      (ENNReal.toReal_pos (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ bernPMF_ne_zero hq0 hq1 _)
        (ENNReal.prod_ne_top fun _ _ ↦ PMF.apply_ne_top _ _)).ne']

private def coinDelta (N : ℕ) : ℝ := 1 / ((N : ℝ) + 4)
private lemma coinDelta_pos (N : ℕ) : 0 < coinDelta N := by dsimp [coinDelta]; positivity
private lemma coinDelta_le (N : ℕ) : coinDelta N ≤ 1 / 4 := by
  dsimp [coinDelta]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
private def biasedCoinParam (N : ℕ) : ℝ≥0 := ⟨1 / 2 + coinDelta N, by linarith [coinDelta_pos N]⟩
private lemma biasedCoinParam_pos (N : ℕ) : 0 < biasedCoinParam N :=
  Subtype.coe_lt_coe.mp (by dsimp [biasedCoinParam]; linarith [coinDelta_pos N])
private lemma biasedCoinParam_lt_one (N : ℕ) : biasedCoinParam N < 1 :=
  Subtype.coe_lt_coe.mp (by dsimp [biasedCoinParam]; linarith [coinDelta_le N])
private def fairCoinSeq (N : ℕ) : PMF (Fin N → Bool) :=
  iidBernoulliSeq N (1 / 2) (by rw [← NNReal.coe_le_coe]; norm_num)
private def biasedCoinSeq (N : ℕ) : PMF (Fin N → Bool) :=
  iidBernoulliSeq N (biasedCoinParam N) (biasedCoinParam_lt_one N).le

private lemma fairCoinSeq_ne_biasedCoinSeq {N : ℕ} (hN : 1 ≤ N) :
    fairCoinSeq N ≠ biasedCoinSeq N := fun heq ↦ by
  have hval := congrArg (fun P : PMF (Fin N → Bool) ↦ (P (fun _ ↦ true)).toReal) heq
  simp only [fairCoinSeq, biasedCoinSeq, iidBernoulliSeq, PMF.ofFintype_apply, bernPMF,
    ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow] at hval
  have hbase : (1 / 2 : ℝ) < (biasedCoinParam N : ℝ) := by
    change (1 / 2 : ℝ) < 1 / 2 + coinDelta N; linarith [coinDelta_pos N]
  exact (pow_lt_pow_left₀ (n := N) hbase (by norm_num) (Nat.ne_of_gt hN)).ne (by simpa using hval)

private lemma condKLDiv_iidBernoulli_eq_zero_imp {N : ℕ} (hN : 1 ≤ N) {q : ℝ≥0}
    (hq0 : 0 < q) (hq1 : q < 1) {Q : (Fin (N - 1) → Bool) → PMF Bool}
    (h0 : condKLDiv hN (iidBernoulliSeq N q hq1.le) Q = 0) :
    (Q (fun _ ↦ true) true).toReal = q := by
  let _ : MeasurableSpace (Fin N → Bool) := ⊤; let y0 : Fin N → Bool := fun _ ↦ true
  have hs := congrArg (fun μ : @Measure (Fin N → Bool) ⊤ ↦ (μ {y0}).toReal)
    ((@klDiv_eq_zero_iff (Fin N → Bool) ⊤ _ _ _ _).mp h0)
  rw [@PMF.toMeasure_apply_singleton _ ⊤ _ y0 trivial, @PMF.toMeasure_apply_singleton _ ⊤ _ y0
    trivial, prefixBindKernel_apply, ENNReal.toReal_mul] at hs
  have hcp := (eq_div_iff (ENNReal.toReal_pos (prefixPMF_ne_zero_of_ne_zero hN
    (iidBernoulliSeq_ne_zero hq0 hq1 y0)) (PMF.apply_ne_top _ _)).ne').mpr
    (by simpa [mul_comm] using hs.symm)
  rw [← condProb_def, condProb_iidBernoulliSeq hN hq0 hq1 y0] at hcp
  change (Q (fun _ ↦ true) true).toReal = (bernPMF q hq1.le true).toReal at hcp
  simpa [bernPMF] using hcp

private lemma condCapacity_coin_pos {N : ℕ} (hN : 1 ≤ N) :
    0 < condCapacity hN ({fairCoinSeq N, biasedCoinSeq N} : Set (PMF (Fin N → Bool))) := by
  have hhalf : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by ext; norm_num
  let p_unif := (PMF.pure (fairCoinSeq N)).mix hhalf (PMF.pure (biasedCoinSeq N))
  have hp_fin : IsFinPriorOn ({fairCoinSeq N, biasedCoinSeq N} : Set _) p_unif :=
    isFinPriorOn_mix hhalf (isFinPriorOn_pure (by simp)) (isFinPriorOn_pure (by simp))
  refine lt_of_lt_of_le ?_ (le_iSup₂_of_le p_unif hp_fin le_rfl :
    priorCondMutualInfo hN p_unif ≤ condCapacity hN _)
  rw [pos_iff_ne_zero]; intro h0
  rw [priorCondMutualInfo_eq_priorExpectation_condKLDiv hN p_unif hp_fin.1,
    priorExpectation_def] at h0
  have hP_kl : ∀ P, p_unif P ≠ 0 → condKLDiv hN P (mixturePredictor hN p_unif) = 0 :=
    fun P hP ↦ (mul_eq_zero.mp (le_antisymm ((tsum_eq_zero_iff.mp h0) P).le
      zero_le)).resolve_left hP
  have hq1 := condKLDiv_iidBernoulli_eq_zero_imp hN (by norm_num) (by norm_num)
    (hP_kl (fairCoinSeq N) (by simp [p_unif, PMF.mix_apply]))
  have hq2 := condKLDiv_iidBernoulli_eq_zero_imp hN (biasedCoinParam_pos N)
    (biasedCoinParam_lt_one N) (hP_kl (biasedCoinSeq N) (by simp [p_unif, PMF.mix_apply]))
  have heq : (1 / 2 : ℝ) = (biasedCoinParam N : ℝ) := by simpa using hq1.symm.trans hq2
  change (1 / 2 : ℝ) = 1 / 2 + coinDelta N at heq; linarith [coinDelta_pos N]

private lemma condKLDiv_iidBernoulli_uniform {N : ℕ} (hN : 1 ≤ N) {q : ℝ≥0}
    (hq0 : 0 < q) (hq1 : q < 1) :
    condKLDiv hN (iidBernoulliSeq N q hq1.le) (fun _ ↦ PMF.uniformFintype Bool) =
      ENNReal.ofReal ((q : ℝ) * Real.log ((q : ℝ) / (1 / 2)) +
        (1 - (q : ℝ)) * Real.log ((1 - (q : ℝ)) / (1 / 2))) := by
  rw [condKLDiv_eq_ofReal_sum hN fun _ _ ↦ by simp [PMF.uniformFintype_apply]]
  congr 1; rw [← Equiv.sum_comp (seqSplitEquiv hN).symm, Fintype.sum_prod_type]
  have hbt : (bernPMF q hq1.le true).toReal = (q : ℝ) := by
    simp only [bernPMF, PMF.ofFintype_apply, ↓reduceIte, ENNReal.coe_toReal]
  have hbf : (bernPMF q hq1.le false).toReal = 1 - (q : ℝ) := by
    simp only [bernPMF, PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte,
      ENNReal.coe_toReal, NNReal.coe_sub hq1.le, NNReal.coe_one]
  have hterm : ∀ u : Fin (N - 1) → Bool, (∑ z : Bool, (iidBernoulliSeq N q hq1.le
      (snocSeq hN u z)).toReal * Real.log (condProb hN (iidBernoulliSeq N q hq1.le)
      (snocSeq hN u z) / (PMF.uniformFintype Bool z).toReal)) = (prefixPMF hN
      (iidBernoulliSeq N q hq1.le) u).toReal * ((q : ℝ) * Real.log ((q : ℝ) / (1 / 2)) +
      (1 - (q : ℝ)) * Real.log ((1 - (q : ℝ)) / (1 / 2))) := fun u ↦ by
    rw [Fintype.sum_bool]
    simp_rw [iidBernoulliSeq_snocSeq hN, ← prefixPMF_iidBernoulliSeq hN, ENNReal.toReal_mul,
      condProb_iidBernoulliSeq hN hq0 hq1, testOutcome_snocSeq, PMF.uniformFintype_apply,
      Fintype.card_bool, ENNReal.toReal_inv, ENNReal.toReal_natCast, hbt, hbf, Nat.cast_ofNat,
      ← one_div]
    ring
  simp_rw [seqSplitEquiv_symm_apply, testOutcome_snocSeq, hterm, ← Finset.sum_mul,
    sum_pmf_toReal_eq_one, one_mul]

private lemma condCapacity_coin_le {N : ℕ} (hN : 1 ≤ N) :
    (condCapacity hN ({fairCoinSeq N, biasedCoinSeq N} : Set (PMF (Fin N → Bool)))).toReal ≤
      4 * (coinDelta N) ^ 2 := by
  let Q₀ : (Fin (N - 1) → Bool) → PMF Bool := fun _ ↦ PMF.uniformFintype Bool
  have hP1_kl : condKLDiv hN (fairCoinSeq N) Q₀ = 0 := by
    rw [fairCoinSeq, condKLDiv_iidBernoulli_uniform hN (by norm_num) (by norm_num)]; norm_num
  have hP2_kl : condKLDiv hN (biasedCoinSeq N) Q₀ ≤ ENNReal.ofReal (4 * (coinDelta N) ^ 2) := by
    rw [biasedCoinSeq, condKLDiv_iidBernoulli_uniform hN (biasedCoinParam_pos N)
      (biasedCoinParam_lt_one N)]
    refine ENNReal.ofReal_le_ofReal ?_
    set d := coinDelta N; have hd0 := coinDelta_pos N; have hd1 := coinDelta_le N
    change (1 / 2 + d) * Real.log ((1 / 2 + d) / (1 / 2)) +
        (1 - (1 / 2 + d)) * Real.log ((1 - (1 / 2 + d)) / (1 / 2)) ≤ 4 * d ^ 2
    have hlog1 := Real.log_le_sub_one_of_pos (show 0 < (1 / 2 + d) / (1 / 2) by linarith)
    have hlog2 := Real.log_le_sub_one_of_pos (show 0 < (1 / 2 - d) / (1 / 2) by linarith)
    rw [show 1 - (1 / 2 + d) = 1 / 2 - d by ring]
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : Real.log ((1 / 2 + d) / (1 / 2)) ≤ 2 * d)
        (by linarith : 0 ≤ 1 / 2 + d),
      mul_le_mul_of_nonneg_left (by linarith : Real.log ((1 / 2 - d) / (1 / 2)) ≤ -2 * d)
        (by linarith : 0 ≤ 1 / 2 - d)]
  have hcap_enn : condCapacity hN ({fairCoinSeq N, biasedCoinSeq N} : Set (PMF (Fin N → Bool))) ≤
      ENNReal.ofReal (4 * (coinDelta N) ^ 2) := by
    rw [condCapacity_def]
    refine iSup₂_le fun p hp ↦ (priorExpectation_condKLDiv_ge hN p hp.1 Q₀).trans ?_
    rw [priorExpectation_eq_sum p hp.1]
    refine (Finset.sum_le_sum fun P hP ↦ mul_le_mul_of_nonneg_left ?_ zero_le).trans_eq
      (by rw [← Finset.sum_mul, sum_support_eq_one hp.1, one_mul])
    rcases hp.2 (hp.1.mem_toFinset.mp hP) with rfl | hmem
    · rw [hP1_kl]; exact zero_le
    · rw [Set.mem_singleton_iff.mp hmem]; exact hP2_kl
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcap_enn).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (sq_nonneg (coinDelta N))))

/-- **Non-vacuity witness for Theorem 2** on `Y = Bool` with $\Theta_N = \{\mathrm{Ber}(1/2)^N\}$,
$\Phi_N = \{\mathrm{Ber}(1/2)^N, \mathrm{Ber}(1/2 + 1/(N+4))^N\}$, $\epsilon_N = (N+4)^{-1/2}$. -/
theorem exists_nondegenerate_regretBounds_witness :
    ∃ (Θ Φ : ∀ N : ℕ, Set (PMF (Fin N → Bool))) (ε : ℕ → ℝ),
      (∀ N, 1 ≤ N → (Θ N).Nonempty) ∧
      (∀ N, 1 ≤ N → Θ N ⊂ Φ N) ∧
      (∀ N (hN : 1 ≤ N), 0 < condCapacity hN (Φ N)) ∧
      Tendsto (fun N ↦ if hN : 1 ≤ N then (condCapacity hN (Φ N)).toReal else 0)
        atTop (𝓝 0) ∧
      (∀ᶠ N in atTop, 0 < ε N) ∧
      Tendsto (fun N ↦ (if hN : 1 ≤ N then (condCapacity hN (Φ N)).toReal else 0) / ε N)
        atTop (𝓝 0) ∧
      (∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧
        ∀ᶠ N in atTop, ∀ (hN : 1 ≤ N),
          (condCapacity hN (Θ N) : EReal) ≤ minimaxBatchRegret hN (Θ N) (Φ N) ∧
            minimaxBatchRegret hN (Θ N) (Φ N) ≤
              (condCapacity hN (epsShell hN (Θ N) (Φ N) (ε N)) : EReal) + (r N : EReal)) := by
  let Θ : ∀ N, Set (PMF (Fin N → Bool)) := fun N ↦ {fairCoinSeq N}
  let Φ : ∀ N, Set (PMF (Fin N → Bool)) := fun N ↦ {fairCoinSeq N, biasedCoinSeq N}
  let ε : ℕ → ℝ := fun N ↦ 1 / Real.sqrt ((N : ℝ) + 4)
  let τ : ℕ → ℝ := fun N ↦ if hN : 1 ≤ N then (condCapacity hN (Φ N)).toReal else 0
  have hsub : ∀ N, 1 ≤ N → Θ N ⊆ Φ N := fun N _ P hP ↦ by simp_all [Θ, Φ]
  have hssub : ∀ N, 1 ≤ N → Θ N ⊂ Φ N := fun N hN ↦ ⟨hsub N hN, fun h ↦
    fairCoinSeq_ne_biasedCoinSeq hN (Set.mem_singleton_iff.mp (h (by simp [Φ]))).symm⟩
  have hδ_tend : Tendsto coinDelta atTop (𝓝 0) := by
    rw [show coinDelta = fun N : ℕ ↦ ((N + 4 : ℕ) : ℝ)⁻¹ by ext N; simp [coinDelta, one_div]]
    exact (tendsto_add_atTop_iff_nat 4).mpr (by simpa [one_div] using
      (tendsto_one_div_atTop_nhds_zero_nat : Tendsto (fun N : ℕ ↦ (1 : ℝ) / N) atTop (𝓝 0)))
  have hτ_nn : ∀ N, 0 ≤ τ N := fun N ↦ by
    by_cases hN : 1 ≤ N <;> simp [τ, hN, ENNReal.toReal_nonneg]
  have hτ_tend : Tendsto τ atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (by simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul (hδ_tend.pow 2))
    (Eventually.of_forall hτ_nn) (eventually_ge_atTop 1 |>.mono fun N hN ↦ by
      simp only [τ, hN, ↓reduceDIte]; exact condCapacity_coin_le hN)
  have hε_pos : ∀ᶠ N in atTop, 0 < ε N := Eventually.of_forall fun N ↦
    div_pos one_pos (Real.sqrt_pos.mpr (by positivity))
  have hτ_div_tend : Tendsto (fun N ↦ τ N / ε N) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul hδ_tend)
      (Eventually.of_forall fun N ↦ div_nonneg (hτ_nn N)
        (div_nonneg zero_le_one (Real.sqrt_nonneg _))) ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hsq : Real.sqrt ((N : ℝ) + 4) ≤ (N : ℝ) + 4 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    calc τ N / ε N = (condCapacity hN (Φ N)).toReal * Real.sqrt ((N : ℝ) + 4) := by
          simp [τ, hN, ε]
      _ ≤ (4 * (coinDelta N) ^ 2) * ((N : ℝ) + 4) :=
          mul_le_mul (condCapacity_coin_le hN) hsq (Real.sqrt_nonneg _) (by positivity)
      _ = 4 * coinDelta N := by dsimp [coinDelta]; field_simp
  exact ⟨Θ, Φ, ε, fun N _ ↦ ⟨fairCoinSeq N, rfl⟩, hssub, fun _ hN ↦ condCapacity_coin_pos hN,
    hτ_tend, hε_pos, hτ_div_tend,
    thm2_regretBounds Θ Φ ε (fun N _ ↦ ⟨fairCoinSeq N, rfl⟩) hsub hτ_tend hε_pos hτ_div_tend⟩

end NonVacuity

end Papers.arxiv_2405_07252
