module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cirkovic, Tiandong Wang, Daren B. H.
   Cline, "On tail inference in scale-free inhomogeneous random graphs", arXiv:2410.22703,
   https://arxiv.org/abs/2410.22703. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22703.Defs

import PaperLib.Probability.Concentration.Bennett
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Degree Concentration Inequalities for Scale-Free Inhomogeneous Random Graphs

Formalizes Section 6.4 (`\label{sec:conc_proof}`, Lemmas 6–11) of Cirkovic, Wang, and Cline,
*"On tail inference in scale-free inhomogeneous random graphs"* (`arXiv:2410.22703`).

## Main declarations

* `hasLaw_adjDegree_norrosReittu`, `poissonMeasure_real_abs_sub_ge_le`, `lem_Poi_conc` (Lemma 6).
* `lem_d_conc_of_log` (Lemma 7, conditional on Lemma 4), `lem_maxbound` (Lemma 8).
* `lem_Chernoff_two_sided`, `lem_Chernoff_upper`, `lem_Chernoff` (Lemma 11).
* `lem_CL_conc_of_log` (Lemma 9, conditional on Lemma 4), `lem_d_upper` (Lemma 10).

## Source correspondence

Corresponds to `InhomogeneousMRV2.tex` (`arXiv:2410.22703`,
Section 6.4, `\label{sec:conc_proof}`, `\label{lem:Poi_conc}`, `\label{lem:d_conc}`,
`\label{lem:maxbound}`, `\label{lem:CL_conc}`, `\label{lem:d_upper}`, `\label{lem:Chernoff}`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2410_22703

private lemma orderStat_nonneg {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (i : Fin n) :
    0 ≤ decreasingOrderStat n w i := by
  rw [decreasingOrderStat_apply, TauCeti.orderStatistic_def]; exact hw _

private lemma measurable_adjDegree_real (n : ℕ) (i : Fin n) :
    Measurable (fun a : UpperTriIdx n → ℕ ↦ (adjDegree n a i : ℝ)) := by
  simp_rw [adjDegree_apply, Nat.cast_sum]
  exact Finset.measurable_sum _ fun _ _ ↦ measurable_from_top.comp (measurable_pi_apply _)

private lemma norrosReittuRate_eq_of_pos {n : ℕ} {w : Fin n → ℝ} (hw : 0 < totalWeight n w)
    (e : UpperTriIdx n) : norrosReittuRate n w e =
      decreasingOrderStat n w e.1.1 * decreasingOrderStat n w e.1.2 / totalWeight n w :=
  ite_eq_left_of_eq_true _ _ (eq_true hw)

private lemma upperTriPair_injective (n : ℕ) (i : Fin n) :
    Function.Injective (upperTriPair n i) := fun j₁ j₂ h ↦ by
  have h1 := congrArg (fun e ↦ e.1.1.val) h; have h2 := congrArg (fun e ↦ e.1.2.val) h
  simp only [upperTriPair_apply, Fin.val_min, Fin.val_max] at h1 h2; ext; omega

private lemma sum_norrosReittuRate_upperTriPair {n : ℕ} {w : Fin n → ℝ}
    (hw_tot : 0 < totalWeight n w) (i : Fin n) :
    ∑ j : Fin n, norrosReittuRate n w (upperTriPair n i j) = decreasingOrderStat n w i := by
  have hterm : ∀ j : Fin n, norrosReittuRate n w (upperTriPair n i j) =
      decreasingOrderStat n w i * decreasingOrderStat n w j / totalWeight n w := fun j ↦ by
    rw [norrosReittuRate_eq_of_pos hw_tot]; rcases le_total i j with h | h
    · simp only [upperTriPair_apply, min_eq_left h, max_eq_right h]
    · simp only [upperTriPair_apply, min_eq_right h, max_eq_left h, mul_comm]
  simp_rw [hterm, ← Finset.sum_div, ← Finset.mul_sum, sum_decreasingOrderStat_eq_totalWeight]
  exact mul_div_cancel_right₀ _ hw_tot.ne'

private lemma sum_chungLuProb_upperTriPair {n : ℕ} (hn : 0 < n) {w : Fin n → ℝ}
    (hw : ∀ j, 0 < w j) (hsq : (decreasingOrderStat n w ⟨0, hn⟩) ^ 2 ≤ totalWeight n w)
    (i : Fin n) :
    ∑ j : Fin n, (chungLuProb n w (upperTriPair n i j) : ℝ) = decreasingOrderStat n w i := by
  have : NeZero n := ⟨hn.ne'⟩; have hw0 := orderStat_nonneg fun j ↦ (hw j).le
  have htot : 0 < totalWeight n w := (totalWeight_apply n w).symm ▸
    Finset.sum_pos (fun j _ ↦ hw j) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hterm : ∀ e : UpperTriIdx n, (chungLuProb n w e : ℝ) = norrosReittuRate n w e := fun e ↦ by
    have hnn := norrosReittuRate_eq_of_pos htot e ▸ div_nonneg (mul_nonneg (hw0 _) (hw0 _)) htot.le
    have hle1 : norrosReittuRate n w e ≤ 1 := (norrosReittuRate_eq_of_pos htot e).symm ▸
      (div_le_one htot).mpr ((mul_le_mul (decreasingOrderStat_antitone n w (Fin.zero_le _))
        (decreasingOrderStat_antitone n w (Fin.zero_le _)) (hw0 _) (hw0 _)).trans
        ((sq _).symm.trans_le hsq))
    change max 0 (min (norrosReittuRate n w e) 1) = _; rw [min_eq_left hle1, max_eq_right hnn]
  simp_rw [hterm]; exact sum_norrosReittuRate_upperTriPair htot i

private lemma ae_pos_pi_of_Iic_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) (n : ℕ) :
    ∀ᵐ w ∂(Measure.pi fun _ : Fin n ↦ μ), ∀ j : Fin n, 0 < w j := ae_all_iff.mpr fun j ↦
  (measurePreserving_eval (fun _ : Fin n ↦ μ) j).quasiMeasurePreserving.ae <| by
    rw [ae_iff]; convert hpos using 2; ext; simp

private lemma measurableSet_maxSq_le_totalWeight {n : ℕ} (hn : 0 < n) :
    MeasurableSet {w : Fin n → ℝ |
      ∃ h : 0 < n, (decreasingOrderStat n w ⟨0, h⟩) ^ 2 ≤ totalWeight n w} :=
  (show {w : Fin n → ℝ | ∃ h : 0 < n, (decreasingOrderStat n w ⟨0, h⟩) ^ 2 ≤ totalWeight n w} =
      {w | (decreasingOrderStat n w ⟨0, hn⟩) ^ 2 ≤ totalWeight n w} from
    Set.ext fun _ ↦ ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hn, h⟩⟩) ▸
    measurableSet_le ((measurable_decreasingOrderStat n _).pow_const 2) (measurable_totalWeight n)

private lemma measurableSet_log_lt_orderStat (n kn : ℕ) (hkn : kn - 1 < n) (c : ℝ) :
    MeasurableSet {w : Fin n → ℝ |
      ∀ h : kn - 1 < n, c * Real.log n < decreasingOrderStat n w ⟨kn - 1, h⟩} :=
  (show {w : Fin n → ℝ | ∀ h : kn - 1 < n,
      c * Real.log n < decreasingOrderStat n w ⟨kn - 1, h⟩} =
      {w | c * Real.log n < decreasingOrderStat n w ⟨kn - 1, hkn⟩} from
    Set.ext fun _ ↦ ⟨fun h ↦ h hkn, fun h _ ↦ h⟩) ▸
    measurableSet_lt measurable_const (measurable_decreasingOrderStat n _)

private lemma tendsto_prob_good_of_bad_zero {α : ℕ → Type*} [∀ n, MeasurableSpace (α n)]
    {μ : ∀ n, Measure (α n)} [∀ n, IsProbabilityMeasure (μ n)] {good bad : ∀ n, Set (α n)}
    (hmeas : ∀ᶠ n in atTop, MeasurableSet (bad n)) (hcompl : ∀ᶠ n in atTop, good n = (bad n)ᶜ)
    (hbad : Tendsto (fun n ↦ (μ n).real (bad n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (μ n).real (good n)) atTop (𝓝 1) :=
  (sub_zero (1 : ℝ) ▸ (tendsto_const_nhds (x := (1 : ℝ))).sub hbad).congr' <|
    (hmeas.and hcompl).mono fun _ ⟨hm, hc⟩ ↦ by dsimp only; rw [hc, probReal_compl_eq_one_sub hm]

private lemma tendsto_compProd_forall_lt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) (κ : ∀ n, Kernel (Fin n → ℝ) (UpperTriIdx n → ℕ))
    [∀ n, IsMarkovKernel (κ n)] (s : ∀ n, Finset (Fin n))
    (P : ∀ n, Fin n → (Fin n → ℝ) → (UpperTriIdx n → ℕ) → Prop)
    (hP : ∀ n i, MeasurableSet {p : (Fin n → ℝ) × (UpperTriIdx n → ℕ) | P n i p.1 p.2})
    (r : ℕ → ℝ) (E : ∀ n, Set (Fin n → ℝ)) (hr : ∀ᶠ n in atTop, 0 ≤ r n)
    (hE : ∀ᶠ n in atTop, MeasurableSet (E n)) (hcond : ∀ᶠ n in atTop, ∀ w ∈
      {w : Fin n → ℝ | ∀ j : Fin n, 0 < w j} ∩ E n, ∀ i ∈ s n, (κ n w).real {a | P n i w a} ≤ r n)
    (hlim : Tendsto (fun n ↦ ((s n).card : ℝ) * r n +
      (1 - (Measure.pi fun _ : Fin n ↦ μ).real (E n))) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ((Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ κ n).real
      {p | ∀ i ∈ s n, ¬P n i p.1 p.2}) atTop (𝓝 1) := by
  let bad : ∀ n, Set ((Fin n → ℝ) × (UpperTriIdx n → ℕ)) := fun n ↦ {p | ∃ i ∈ s n, P n i p.1 p.2}
  have hbm (n) : MeasurableSet (bad n) := (show bad n = ⋃ i ∈ s n, {p : _ | P n i p.1 p.2} by
    ext; simp [bad]) ▸ Finset.measurableSet_biUnion _ fun i _ ↦ hP n i
  refine tendsto_prob_good_of_bad_zero (Eventually.of_forall hbm) (Eventually.of_forall fun _ ↦ by
    ext; simp [bad]) (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_)
  filter_upwards [hr, hE, hcond] with n hrn hEn hcn
  let P0 : Set (Fin n → ℝ) := {w | ∀ j : Fin n, 0 < w j}
  have hGm : MeasurableSet (P0 ∩ E n) := ((show P0 = ⋂ j : Fin n, {w : Fin n → ℝ | 0 < w j} by
    ext; simp [P0]) ▸ MeasurableSet.iInter fun j ↦
      measurableSet_lt measurable_const (measurable_pi_apply j)).inter hEn
  have hmono : ∀ w : Fin n → ℝ, κ n w (Prod.mk w ⁻¹' bad n) ≤ ENNReal.ofReal (((s n).card : ℝ) *
      r n) + (P0 ∩ E n)ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) w := fun w ↦ by
    by_cases hw : w ∈ P0 ∩ E n
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hw), add_zero,
        ← ENNReal.ofReal_toReal (measure_ne_top _ _),
        show Prod.mk w ⁻¹' bad n = ⋃ i ∈ s n, {a | P n i w a} by ext; simp [bad]]
      exact ENNReal.ofReal_le_ofReal <| (measureReal_biUnion_finset_le (s n) _).trans
        ((Finset.sum_le_sum fun i hi ↦ hcn w hw i hi).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul]))
    · rw [Set.indicator_of_mem hw]; exact prob_le_one.trans (le_add_of_nonneg_left zero_le)
  have hGc : (Measure.pi fun _ : Fin n ↦ μ).real (P0 ∩ E n)ᶜ ≤
      1 - (Measure.pi fun _ : Fin n ↦ μ).real (E n) := by
    have h0 : (Measure.pi fun _ : Fin n ↦ μ).real P0ᶜ = 0 := by
      rw [measureReal_eq_zero_iff]; simpa [P0, Set.compl_ofPred] using
        ae_iff.mp (ae_pos_pi_of_Iic_zero hpos n)
    rw [Set.compl_inter]; exact (measureReal_union_le _ _).trans_eq
      (by rw [h0, zero_add, probReal_compl_eq_one_sub hEn])
  have hle : (∫⁻ w, κ n w (Prod.mk w ⁻¹' bad n) ∂Measure.pi fun _ : Fin n ↦ μ) ≤
      ENNReal.ofReal (((s n).card : ℝ) * r n) + (Measure.pi fun _ : Fin n ↦ μ) (P0 ∩ E n)ᶜ :=
    (lintegral_mono hmono).trans_eq <| by rw [lintegral_add_left measurable_const, lintegral_const,
      measure_univ, mul_one, lintegral_indicator hGm.compl, setLIntegral_const, one_mul]
  rw [measureReal_def, Measure.compProd_apply (hbm n)]
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
    measure_ne_top _ _⟩) hle).trans ?_
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top _ _),
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hrn), ← measureReal_def]
  exact add_le_add_right hGc _

private lemma tendsto_compProd_lt_k_of_log {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) (κ : ∀ n, Kernel (Fin n → ℝ) (UpperTriIdx n → ℕ))
    [∀ n, IsMarkovKernel (κ n)] (c : ℝ) {k : ℕ → ℕ} {r : ℕ → ℝ} {E₁ : ∀ n, Set (Fin n → ℝ)}
    (hk_pos : ∀ᶠ n in atTop, 1 ≤ k n) (hk_le : ∀ᶠ n in atTop, k n ≤ n)
    (hr : ∀ᶠ n in atTop, 0 ≤ r n) (hE₁ : ∀ᶠ n in atTop, MeasurableSet (E₁ n))
    (hE₁_lim : Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ μ).real (E₁ n)) atTop (𝓝 1))
    (hlog : Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ μ).real
      {w | ∀ h : k n - 1 < n, c * Real.log n < decreasingOrderStat n w ⟨k n - 1, h⟩})
      atTop (𝓝 1))
    (hcond : ∀ᶠ n in atTop, 2 ≤ n → 1 ≤ k n → k n ≤ n → ∀ w : Fin n → ℝ, (∀ j, 0 < w j) →
      w ∈ E₁ n → ∀ i : Fin n, i.val < k n → c * Real.log n < decreasingOrderStat n w i →
      (κ n w).real {a | Real.sqrt (c * Real.log n * decreasingOrderStat n w i) ≤
        |(adjDegree n a i : ℝ) - decreasingOrderStat n w i|} ≤ r n)
    (hkr : Tendsto (fun n ↦ (k n : ℝ) * r n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ((Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ κ n).real
      {p | ∀ i : Fin n, i.val < k n → |(adjDegree n p.2 i : ℝ) - decreasingOrderStat n p.1 i| <
        Real.sqrt (c * Real.log n * decreasingOrderStat n p.1 i)}) atTop (𝓝 1) := by
  let E₂ : ∀ n, Set (Fin n → ℝ) :=
    fun n ↦ {w | ∀ h : k n - 1 < n, c * Real.log n < decreasingOrderStat n w ⟨k n - 1, h⟩}
  have hE₂ : ∀ᶠ n in atTop, MeasurableSet (E₂ n) :=
    (hk_pos.and hk_le).mono fun n ⟨_, _⟩ ↦ measurableSet_log_lt_orderStat n (k n) (by omega) c
  have hElim : Tendsto (fun n ↦ 1 - (Measure.pi fun _ : Fin n ↦ μ).real (E₁ n ∩ E₂ n)) atTop
      (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
    simpa only [sub_self, add_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hE₁_lim).add
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hlog))
    (Eventually.of_forall fun _ ↦ sub_nonneg.mpr measureReal_le_one)
    ((hE₁.and hE₂).mono fun n ⟨h1, h2⟩ ↦ by
      rw [← probReal_compl_eq_one_sub (h1.inter h2), Set.compl_inter,
        ← probReal_compl_eq_one_sub h1, ← probReal_compl_eq_one_sub h2]
      exact measureReal_union_le _ _)
  have hcard : Tendsto (fun n ↦ ((Finset.univ.filter fun i : Fin n ↦ i.val < k n).card : ℝ) *
      r n) atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hkr
    (hr.mono fun _ h ↦ mul_nonneg (Nat.cast_nonneg _) h) (hr.mono fun n h ↦
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr <| (Finset.card_le_card_of_injOn Fin.val
        (fun _ hi ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_filter.mp hi).2))
        (fun _ _ _ _ he ↦ Fin.ext he)).trans_eq (Finset.card_range (k n))) h)
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] using
    tendsto_compProd_forall_lt hpos κ (fun n ↦ Finset.univ.filter fun i : Fin n ↦ i.val < k n)
      (fun n i w a ↦ Real.sqrt (c * Real.log n * decreasingOrderStat n w i) ≤
        |(adjDegree n a i : ℝ) - decreasingOrderStat n w i|)
      (fun n i ↦ measurableSet_le (measurable_const.mul ((measurable_decreasingOrderStat n i).comp
        measurable_fst)).sqrt (continuous_abs.measurable.comp (((measurable_adjDegree_real n i).comp
          measurable_snd).sub ((measurable_decreasingOrderStat n i).comp measurable_fst))))
      r (fun n ↦ E₁ n ∩ E₂ n) hr (hE₁.and hE₂ |>.mono fun _ ⟨h1, h2⟩ ↦ h1.inter h2) (by
        filter_upwards [eventually_ge_atTop 2, hk_pos, hk_le, hcond] with
          n hn2 hk1 hkn hc w hw i hi
        have hi' : i.val < k n := (Finset.mem_filter.mp hi).2
        exact hc hn2 hk1 hkn w hw.1 hw.2.1 i hi' (lt_of_lt_of_le (hw.2.2 (by omega))
          (decreasingOrderStat_antitone n w (Fin.mk_le_mk.mpr (by omega)))))
      (by simpa only [add_zero] using hcard.add hElim)

private lemma tendsto_mul_rpow_neg_zero {α : ℝ} (hα : 0 < α) {k : ℕ → ℕ}
    (hk_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ)) atTop (𝓝 0))
    {p : ℝ} (hp : 0 ≤ p) : Tendsto (fun n ↦ (k n : ℝ) * (n : ℝ) ^ (-(1 + p))) atTop (𝓝 0) := by
  have hlog_top : Tendsto (fun n : ℕ ↦ (Real.log n) ^ α) atTop atTop :=
    ((tendsto_rpow_atTop hα).comp Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop
  have hrpow_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ p * (Real.log n) ^ α)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp <| hp.eq_or_lt.elim (fun h ↦ by simpa [← h] using hlog_top)
      fun hp0 ↦ ((tendsto_rpow_atTop hp0).comp
        tendsto_natCast_atTop_atTop).atTop_mul_atTop₀ hlog_top
  refine (mul_zero (0 : ℝ) ▸ hk_rate.mul hrpow_inv).congr'
    ((eventually_gt_atTop 1).mono fun n hn ↦ ?_)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlp : 0 < (Real.log n) ^ α := Real.rpow_pos_of_pos (Real.log_pos (by exact_mod_cast hn)) α
  dsimp only; rw [Real.rpow_neg hn_pos.le, Real.rpow_add hn_pos, Real.rpow_one]
  field_simp [hn_pos.ne', hlp.ne']

/-! ### 2. Norros-Reittu Poisson Degree Law and Concentration (Lemma 6) -/

private lemma hasLaw_finset_sum_poisson {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℕ} {r : ι → ℝ≥0}
    (h_indep : ProbabilityTheory.iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (ProbabilityTheory.poissonMeasure (r i)) P) (s : Finset ι) :
    HasLaw (fun ω ↦ ∑ i ∈ s, X i ω) (ProbabilityTheory.poissonMeasure (∑ i ∈ s, r i)) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [TauCeti.Probability.poissonMeasure_zero] using ⟨aemeasurable_const, by simp⟩
  | @insert j s hj ih =>
    have h_pair : IndepFun (X j) (fun ω ↦ ∑ i ∈ s, X i ω) P := by
      convert (h_indep.indepFun_finsetSum_of_notMem₀ (fun i ↦ (hX i).aemeasurable) hj).symm
        using 1; ext; simp
    simpa only [Finset.sum_insert hj, Pi.add_def] using h_pair.hasLaw_add_poissonMeasure (hX j) ih

/-- Under the conditional ordered Norros-Reittu measure `norrosReittuAdjMeasure n w` with
nonnegative weights of positive total weight, vertex degree `adjDegree n a i` has Poisson law
with rate `W_{(i)}(n)` (`\label{eq:d}`). -/
theorem hasLaw_adjDegree_norrosReittu {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw_tot : 0 < totalWeight n w) (i : Fin n) :
    HasLaw (fun a : UpperTriIdx n → ℕ ↦ adjDegree n a i)
      (ProbabilityTheory.poissonMeasure (Real.toNNReal (decreasingOrderStat n w i)))
      (norrosReittuAdjMeasure n w) := by
  let μe : UpperTriIdx n → Measure ℕ :=
    fun e ↦ ProbabilityTheory.poissonMeasure (Real.toNNReal (norrosReittuRate n w e))
  have hr_sum : ∑ j ∈ Finset.univ, Real.toNNReal (norrosReittuRate n w (upperTriPair n i j)) =
      Real.toNNReal (decreasingOrderStat n w i) := by
    ext; push_cast; rw [Real.coe_toNNReal _ (orderStat_nonneg hw i)]
    have hnn : ∀ e : UpperTriIdx n, 0 ≤ norrosReittuRate n w e := fun e ↦
      norrosReittuRate_eq_of_pos hw_tot e ▸
        div_nonneg (mul_nonneg (orderStat_nonneg hw _) (orderStat_nonneg hw _)) hw_tot.le
    simp_rw [Real.coe_toNNReal _ (hnn _)]; exact sum_norrosReittuRate_upperTriPair hw_tot i
  change HasLaw _ _ (Measure.pi μe)
  simpa only [adjDegree_def, hr_sum, id_eq] using hasLaw_finset_sum_poisson
    ((iIndepFun_pi (μ := μe) fun _ ↦ aemeasurable_id).precomp (upperTriPair_injective n i))
    (fun j ↦ (measurePreserving_eval μe (upperTriPair n i j)).hasLaw) Finset.univ

/-- Two-sided Poisson Bernstein tail inequality: for any `r : ℝ≥0` and `t ≥ 0`,
`(poissonMeasure r).real {k : ℕ | t ≤ |(k : ℝ) - (r : ℝ)|} ≤
  2 * exp (-t ^ 2 / (2 * ((r : ℝ) + t / 3)))`. -/
theorem poissonMeasure_real_abs_sub_ge_le (r : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    (ProbabilityTheory.poissonMeasure r).real {k : ℕ | t ≤ |(k : ℝ) - (r : ℝ)|} ≤
      2 * Real.exp (-t ^ 2 / (2 * ((r : ℝ) + t / 3))) := by
  rcases eq_or_lt_of_le r.coe_nonneg with hr0 | hr_pos
  · obtain rfl : r = 0 := NNReal.coe_eq_zero.mp hr0.symm
    rcases ht.eq_or_lt with rfl | ht_pos
    · exact measureReal_le_one.trans (by simp)
    · rw [TauCeti.Probability.poissonMeasure_zero, measureReal_def,
        Measure.dirac_apply' _ MeasurableSet.of_discrete,
        Set.indicator_of_notMem (by simp [ht_pos]), ENNReal.toReal_zero]; positivity
  · have hr : 0 < r := NNReal.coe_pos.mp hr_pos
    have hup := (ProbabilityTheory.poissonMeasure_real_sub_ge_le hr ht).trans <| by
      simpa only [one_pow, div_one, one_mul] using
        ProbabilityTheory.exp_neg_bennettRate_le_exp_neg_bernstein zero_lt_one hr_pos ht
    have hlow : (ProbabilityTheory.poissonMeasure r).real {k : ℕ | (k : ℝ) - (r : ℝ) ≤ -t} ≤
        Real.exp (-t ^ 2 / (2 * ((r : ℝ) + t / 3))) := by
      rcases lt_trichotomy t (r : ℝ) with htr | rfl | hrt
      · refine (ProbabilityTheory.poissonMeasure_real_sub_le_neg_le_exp_sq hr ht htr).trans
          (Real.exp_le_exp.mpr ?_)
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith)
      · rw [ProbabilityTheory.poissonMeasure_real_sub_le_neg_self]; refine Real.exp_le_exp.mpr ?_
        rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (r : ℝ)]
      · rw [show ({k : ℕ | (k : ℝ) - (r : ℝ) ≤ -t} : Set ℕ) = ∅ from
          Set.eq_empty_of_forall_notMem fun k hk ↦ by
            rw [Set.mem_ofPred_eq] at hk; linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k],
          measureReal_empty]; positivity
    rw [show ({k : ℕ | t ≤ |(k : ℝ) - (r : ℝ)|} : Set ℕ) = {k : ℕ | t ≤ (k : ℝ) - (r : ℝ)} ∪
      {k : ℕ | (k : ℝ) - (r : ℝ) ≤ -t} from
        Set.ext fun _ ↦ by simp only [Set.mem_union, Set.mem_ofPred_eq, le_abs, le_neg]]
    exact (measureReal_union_le _ _).trans (by linarith)

private lemma bernstein_ratio_ge_of_max_sqrt {a L lam : ℝ} (ha : 0 < a) (hL : 0 < L)
    (hlam : 0 ≤ lam) : L / (2 * (1 + a)) ≤
      (max (Real.sqrt (L * lam)) L) ^ 2 / (2 * (lam + a * max (Real.sqrt (L * lam)) L)) := by
  rcases lt_or_ge L lam with hlt | hge
  · have ht : max (Real.sqrt (L * lam)) L = Real.sqrt (L * lam) :=
      max_eq_left ((Real.sqrt_sq hL.le).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith)))
    have hlt_lam : Real.sqrt (L * lam) ≤ lam :=
      (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq hlam)
    have : 0 < lam := hL.trans hlt
    rw [ht, Real.sq_sqrt (mul_nonneg hL.le hlam), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hL.le ha.le]
  · have ht : max (Real.sqrt (L * lam)) L = L :=
      max_eq_right ((Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq hL.le))
    rw [ht, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [mul_nonneg hL.le ha.le]

/-- **Lemma 6** (`\label{lem:Poi_conc}`): conditional Poisson degree concentration around
decreasing order statistics in the ordered Norros-Reittu model. -/
theorem lem_Poi_conc {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw_tot : 0 < totalWeight n w) (i : Fin n) :
    (norrosReittuAdjMeasure n w).real
      {a | max (Real.sqrt (5 * Real.log n * decreasingOrderStat n w i)) (5 * Real.log n) ≤
        |(adjDegree n a i : ℝ) - decreasingOrderStat n w i|} ≤ (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
  let r : ℝ≥0 := Real.toNNReal (decreasingOrderStat n w i)
  have hr_coe : (r : ℝ) = decreasingOrderStat n w i := Real.coe_toNNReal _ (orderStat_nonneg hw i)
  let t : ℝ := max (Real.sqrt (5 * Real.log n * (r : ℝ))) (5 * Real.log n)
  rw [show (norrosReittuAdjMeasure n w).real _ =
      (ProbabilityTheory.poissonMeasure r).real {k : ℕ | t ≤ |(k : ℝ) - (r : ℝ)|} by
    simpa only [t, hr_coe] using (hasLaw_adjDegree_norrosReittu hw hw_tot i).measureReal_eq
      (p := fun k : ℕ ↦ t ≤ |(k : ℝ) - (r : ℝ)|) MeasurableSet.of_discrete]
  rcases eq_or_lt_of_le hn with rfl | hn_gt1
  · simp only [Nat.cast_one, Real.one_rpow]; exact measureReal_le_one
  · have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn_gt1)
    by_cases hn4 : 4 ≤ n
    · have hn_pos : (0 : ℝ) < n := by positivity
      have h1 : Real.log n * (15 / 8 : ℝ) ≤ t ^ 2 / (2 * ((r : ℝ) + t / 3)) :=
        (le_of_eq (by ring)).trans ((bernstein_ratio_ge_of_max_sqrt (a := 1 / 3)
          (L := 5 * Real.log n) (lam := (r : ℝ)) (by norm_num) (by positivity)
          r.coe_nonneg).trans_eq (by ring))
      have h2_le : (2 : ℝ) ≤ (n : ℝ) ^ (5 / 8 : ℝ) := by
        refine le_of_pow_le_pow_left₀ (by norm_num : 8 ≠ 0) (Real.rpow_nonneg hn_pos.le _) ?_
        rw [← Real.rpow_natCast ((n : ℝ) ^ (5 / 8 : ℝ)) 8, ← Real.rpow_mul hn_pos.le]; norm_num
        linarith [pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hn4 : (4 : ℝ) ≤ n) 5]
      have hstep : 2 * Real.exp (Real.log n * -(15 / 8 : ℝ)) ≤ (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
        rw [← Real.rpow_def_of_pos hn_pos]
        exact (mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg hn_pos.le _)).trans_eq
          (by rw [← Real.rpow_add hn_pos]; norm_num)
      refine (poissonMeasure_real_abs_sub_ge_le r (le_trans (by positivity)
        (le_max_right _ _))).trans <| (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by rw [neg_div]; linarith)) (by norm_num)).trans hstep
    · have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) (le_max_right _ _)
      have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq ((memLp_two_iff_integrable_sq
        Measurable.of_discrete.aestronglyMeasurable).2 (by simpa [Real.rpow_two] using
          TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r zero_le_two)) ht_pos
      rw [TauCeti.Probability.integral_natCast_poissonMeasure,
        TauCeti.Probability.variance_natCast_poissonMeasure, ← ENNReal.toReal_le_toReal
          (measure_ne_top _ _) ENNReal.ofReal_ne_top, ← measureReal_def,
        ENNReal.toReal_ofReal (by positivity)] at hcheb
      have ht2 : 5 * Real.log n * (r : ℝ) ≤ t ^ 2 := (Real.sq_sqrt (by positivity)).symm.trans_le
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) 2)
      have hdiv_le : (r : ℝ) / t ^ 2 ≤ (5 * Real.log n)⁻¹ :=
        (div_le_iff₀ (sq_pos_of_pos ht_pos)).mpr ((by field_simp [hlog_pos.ne'] :
          (r : ℝ) = (5 * Real.log n)⁻¹ * (5 * Real.log n * r)) ▸
            mul_le_mul_of_nonneg_left ht2 (by positivity))
      have hlog_bd : (n : ℝ) ^ (5 / 4 : ℝ) ≤ 5 * Real.log n := by
        have hlog2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
        rcases (by omega : n = 2 ∨ n = 3) with rfl | rfl <;> push_cast <;>
          refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) ?_ <;>
          rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by norm_num)] <;> norm_num
        · linarith [pow_le_pow_left₀ (by norm_num) (by linarith : (5 / 2 : ℝ) ≤ 5 * Real.log 2) 4]
        · rw [show (3 : ℝ) = 2 * (3 / 2) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
          have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
          linarith [pow_le_pow_left₀ (by norm_num)
            (by linarith : (25 / 6 : ℝ) ≤ 5 * (Real.log 2 + Real.log (3 / 2))) 4]
      refine hcheb.trans (hdiv_le.trans ?_); rw [Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) hlog_bd

/-! ### 3. Simultaneous Upper Degree Concentration in Norros-Reittu (Lemma 7) -/

/-- **Lemma 7 (conditional on logarithmic weight quantile bound, `\label{lem:d_conc}`)**:
if `W_{(k(n))}(n) > 5 log n` with probability tending to `1` and `k(n) (log n)^α / n → 0`,
then simultaneously for all `i < k(n)`, `|D_i(n) - W_{(i)}(n)| < √(5 log(n) W_{(i)}(n))`
with probability tending to `1` under the ordered Norros-Reittu model. -/
theorem lem_d_conc_of_log (μ : Measure ℝ) [IsProbabilityMeasure μ] (hpos : μ (Set.Iic 0) = 0)
    {α : ℝ} (hα : 0 < α) {k : ℕ → ℕ} (hk_pos : ∀ᶠ n in atTop, 1 ≤ k n)
    (hk_le : ∀ᶠ n in atTop, k n ≤ n)
    (hk_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ)) atTop (𝓝 0))
    (hlog : Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ μ).real
      {w | ∀ h : k n - 1 < n, 5 * Real.log n < decreasingOrderStat n w ⟨k n - 1, h⟩})
      atTop (𝓝 1)) :
    Tendsto (fun n ↦ (orderedNorrosReittuMeasure μ n).real
      {p | ∀ i : Fin n, i.val < k n → |(adjDegree n p.2 i : ℝ) - decreasingOrderStat n p.1 i| <
        Real.sqrt (5 * Real.log n * decreasingOrderStat n p.1 i)}) atTop (𝓝 1) := by
  change Tendsto (fun n ↦ ((Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ norrosReittuKernel n).real _)
    atTop (𝓝 1)
  refine tendsto_compProd_lt_k_of_log hpos norrosReittuKernel 5 hk_pos hk_le
    (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall fun _ ↦ MeasurableSet.univ)
    (by simpa only [probReal_univ] using tendsto_const_nhds) hlog
    (Eventually.of_forall fun n hn2 _ _ w hw0 _ i _ hw_i_gt ↦ by
      have htot : 0 < totalWeight n w := (totalWeight_apply n w).symm ▸
        Finset.sum_pos (fun j _ ↦ hw0 j) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hmax : max (Real.sqrt (5 * Real.log n * decreasingOrderStat n w i)) (5 * Real.log n) =
          Real.sqrt (5 * Real.log n * decreasingOrderStat n w i) := max_eq_left
        ((Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith)))
      have hpoi := lem_Poi_conc (by omega : 1 ≤ n) (fun j ↦ (hw0 j).le) htot i
      change (norrosReittuAdjMeasure n w).real _ ≤ _; rwa [hmax] at hpoi)
    ((show (-(5 / 4 : ℝ)) = -(1 + 1 / 4 : ℝ) by norm_num) ▸
      tendsto_mul_rpow_neg_zero hα hk_rate (by norm_num))

/-! ### 4. Maximum Weight Domination (Lemma 8) -/

private lemma tailQuantile_potter_rpow_bound (μ : Measure ℝ) {α : ℝ}
    (hrv : HasRegularlyVaryingTailQuantile μ α) {ε : ℝ} (hε : 0 < ε) : ∃ (C T₀ : ℝ), 0 < C ∧
      1 < T₀ ∧ ∀ t ≥ T₀, 0 < tailQuantile μ t ∧ tailQuantile μ t ≤ C * t ^ (1 / α + ε) := by
  obtain ⟨A, _, T, _, hpos_q, hpot⟩ := hrv.2.hasPotterBound
    (μ.measurable_quantile.comp (measurable_const.sub (measurable_const.div measurable_id))) ε hε
  let T₀ : ℝ := max T 2; have hT₀ : T ≤ T₀ := le_max_left _ _
  have hT₀0 : 0 < T₀ := lt_of_lt_of_le (by norm_num) (le_max_right T 2)
  refine ⟨A * tailQuantile μ T₀ / T₀ ^ (1 / α + ε), T₀, by have := hpos_q T₀ hT₀; positivity,
    lt_of_lt_of_le one_lt_two (le_max_right T 2), fun t ht ↦ ⟨hpos_q t (hT₀.trans ht), ?_⟩⟩
  have hpot_t := hpot T₀ hT₀ t (hT₀.trans ht)
  rw [Asymptotics.max_rpow_eq_of_one_le ((one_le_div hT₀0).mpr ht) hε] at hpot_t
  exact ((div_le_iff₀ (hpos_q T₀ hT₀)).mp hpot_t).trans_eq (by
    rw [mul_assoc A, mul_right_comm A, ← Real.rpow_add (div_pos (hT₀0.trans_le ht) hT₀0),
      ← one_div, Real.div_rpow (hT₀0.trans_le ht).le hT₀0.le]; ring)

private lemma memLp_id_two_of_hasRegularlyVarying (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) {α : ℝ} (hα : 2 < α)
    (hrv : HasRegularlyVaryingTailQuantile μ α) : MemLp id 2 μ := by
  obtain ⟨C, T₀, _, hT₀1, htail⟩ := tailQuantile_potter_rpow_bound μ hrv
    (half_pos (sub_pos.mpr (one_div_lt_one_div_of_lt (by norm_num) hα)))
  have hT₀0 : 0 < T₀ := zero_lt_one.trans hT₀1; let u₀ : ℝ := 1 - 1 / T₀
  have hu₀0 : 0 < u₀ := sub_pos.mpr ((div_lt_one hT₀0).mpr hT₀1)
  have hu₀1 : u₀ < 1 := sub_lt_self 1 (one_div_pos.mpr hT₀0)
  have hleft : IntegrableOn (fun u : ℝ ↦ (μ.quantile u) ^ 2) (Ioc (0 : ℝ) u₀) :=
    IntegrableOn.of_bound measure_Ioc_lt_top
      ((μ.measurable_quantile.pow_const 2).aestronglyMeasurable).restrict ((μ.quantile u₀) ^ 2)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ (Real.norm_of_nonneg (sq_nonneg _)
        ).trans_le <| pow_le_pow_left₀ (Set.ordConnected_Ioi.quantile_mem
          (by rw [ae_iff]; convert hpos using 2; ext; simp) hu.1 (hu.2.trans_lt hu₀1)).le
        (μ.monotoneOn_quantile ⟨hu.1, hu.2.trans_lt hu₀1⟩ ⟨hu₀0, hu₀1⟩ hu.2) 2)
  have hright : IntegrableOn (fun u : ℝ ↦ (μ.quantile u) ^ 2) (Ioo u₀ 1) := by
    have h2 := (((intervalIntegral.intervalIntegrable_rpow' (by
      have : 1 / α < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hα; linarith :
        -1 < -(2 * (1 / α + (1 / 2 - 1 / α) / 2))) (a := 0) (b := 1 - u₀)).comp_sub_left
      1).symm).const_mul (C ^ 2)
    rw [show 1 - (1 - u₀) = u₀ by ring, sub_zero] at h2
    refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le hu₀1.le).mp h2).mono'
      ((μ.measurable_quantile.pow_const 2).aestronglyMeasurable).restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
    obtain ⟨hU0, hUle⟩ := htail (1 - u)⁻¹
      (le_inv_comm₀ hT₀0 hu1 |>.mpr (by rw [← one_div]; linarith [show u₀ < u from hu.1]))
    rw [Real.norm_of_nonneg (sq_nonneg _), show μ.quantile u = tailQuantile μ (1 - u)⁻¹ by
      rw [tailQuantile_apply, one_div, inv_inv, sub_sub_cancel]]
    refine (pow_le_pow_left₀ hU0.le hUle 2).trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast (((1 - u)⁻¹ : ℝ) ^ _) 2, ← Real.rpow_mul
      (inv_nonneg.mpr hu1.le), Real.inv_rpow hu1.le, ← Real.rpow_neg hu1.le]; ring_nf
  exact (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 (((μ.measurePreserving_quantile
    ).integrable_comp (g := fun x : ℝ ↦ id x ^ 2) (by fun_prop)).mp ((hleft.union hright).mono_set
      fun u hu ↦ (le_or_gt u u₀).elim (fun h ↦ Or.inl ⟨hu.1, h⟩) (fun h ↦ Or.inr ⟨h, hu.2⟩)))

private lemma tail_measure_le_rpow_of_hasRegularlyVarying (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 0 < α) (hrv : HasRegularlyVaryingTailQuantile μ α) {η : ℝ} (hη : 0 < η)
    (hη_lt : η < α) :
    ∃ (C X : ℝ), 0 < C ∧ 0 < X ∧ ∀ x ≥ X, μ.real (Set.Ioi x) ≤ C * x ^ (-(α - η)) := by
  let ε : ℝ := η / (α * (α - η))
  have hexp : (1 / α + ε) * (α - η) = 1 := by
    dsimp only [ε]; field_simp [hα.ne', (sub_pos.mpr hη_lt).ne']; ring
  obtain ⟨C₀, T₀, hC₀0, hT₀1, hU⟩ := tailQuantile_potter_rpow_bound μ hrv
    (div_pos hη (mul_pos hα (sub_pos.mpr hη_lt)))
  have hT₀0 : 0 < T₀ := zero_lt_one.trans hT₀1
  refine ⟨C₀ ^ (α - η), max 1 (C₀ * T₀ ^ (1 / α + ε)), Real.rpow_pos_of_pos hC₀0 _,
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x hx ↦ ?_⟩
  have hx0 : 0 < x := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).trans_le hx
  let t : ℝ := (x / C₀) ^ (α - η)
  have htT : T₀ ≤ t := (show T₀ = (T₀ ^ (1 / α + ε)) ^ (α - η) by
    rw [← Real.rpow_mul hT₀0.le, hexp, Real.rpow_one]).trans_le (Real.rpow_le_rpow
      (Real.rpow_nonneg hT₀0.le _) ((le_div_iff₀ hC₀0).mpr ((mul_comm C₀ _).symm ▸
        (le_max_right 1 (C₀ * T₀ ^ (1 / α + ε))).trans hx)) (sub_pos.mpr hη_lt).le)
  have ht0 : 0 < t := hT₀0.trans_le htT
  have hcdf : 1 - 1 / t ≤ μ.real (Set.Iic x) := by
    rw [← cdf_eq_real]; exact (μ.quantile_le_iff (sub_pos.mpr ((div_lt_one ht0).mpr
      (hT₀1.trans_le htT))) (sub_lt_self 1 (one_div_pos.mpr ht0))).mp ((hU t htT).2.trans_eq <| by
        dsimp only [t]; rw [← Real.rpow_mul (div_pos hx0 hC₀0).le, mul_comm (α - η),
          hexp, Real.rpow_one, mul_div_cancel₀ _ hC₀0.ne'])
  rw [show Set.Ioi x = (Set.Iic x)ᶜ by ext; simp, probReal_compl_eq_one_sub measurableSet_Iic]
  refine (show 1 - μ.real (Set.Iic x) ≤ 1 / t by linarith).trans_eq (by
    dsimp only [t]; rw [one_div, ← Real.inv_rpow (div_pos hx0 hC₀0).le, inv_div,
      Real.div_rpow hC₀0.le hx0.le, div_eq_mul_inv, Real.rpow_neg hx0.le])

private lemma tendsto_totalWeight_lt_rpow_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hL2 : MemLp id 2 μ) {δ : ℝ} (hm₁_pos : 0 < ∫ x : ℝ, x ∂μ) (hδ_lt1 : δ < 1) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real
      {w | totalWeight n w < (n : ℝ) ^ δ}) atTop (𝓝 0) := by
  let m₁ : ℝ := ∫ x : ℝ, x ∂μ
  have hn_sub : Tendsto (fun n : ℕ ↦ m₁ - (n : ℝ) ^ (δ - 1)) atTop (𝓝 m₁) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub (((tendsto_rpow_neg_atTop
      (sub_pos.mpr hδ_lt1)).comp tendsto_natCast_atTop_atTop).congr fun n ↦ by dsimp; congr 1; ring)
  have hsplit {n : ℕ} (hn_pos : (0 : ℝ) < n) : (n : ℝ) ^ δ = (n : ℝ) * (n : ℝ) ^ (δ - 1) := by
    have h := Real.rpow_add hn_pos 1 (δ - 1); rw [Real.rpow_one, add_sub_cancel] at h; exact h
  have hbound : ∀ᶠ n : ℕ in atTop, (Measure.pi fun _ : Fin n ↦ μ).real
      {w | totalWeight n w < (n : ℝ) ^ δ} ≤
        (n : ℝ) * Var[id; μ] / ((n : ℝ) * m₁ - (n : ℝ) ^ δ) ^ 2 := by
    filter_upwards [eventually_ge_atTop 2, hn_sub.eventually (lt_mem_nhds (half_lt_self hm₁_pos))]
      with n hn hn_half
    have hn_pos : (0 : ℝ) < n := by positivity
    have h_diff_pos : 0 < (n : ℝ) * m₁ - (n : ℝ) ^ δ := by rw [hsplit hn_pos]; nlinarith
    have hmem_L2 : ∀ i : Fin n, MemLp (fun w : Fin n → ℝ ↦ w i) 2 (Measure.pi fun _ ↦ μ) :=
      fun i ↦ hL2.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ μ) i)
    have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq
      (memLp_finsetSum Finset.univ fun i _ ↦ hmem_L2 i) h_diff_pos
    have hmean_sum : (∫ ω : Fin n → ℝ, ∑ i : Fin n, ω i ∂Measure.pi fun _ ↦ μ) = (n : ℝ) * m₁ := by
      have hcoord : ∀ i : Fin n, (∫ ω : Fin n → ℝ, ω i ∂Measure.pi fun _ ↦ μ) = m₁ := fun i ↦ by
        simpa [Function.comp_def, m₁] using
          (measurePreserving_eval (fun _ : Fin n ↦ μ) i).hasLaw.integral_eq
      rw [integral_finsetSum _ fun i _ ↦ (hmem_L2 i).integrable one_le_two]; simp [hcoord]
    have hvar_sum : Var[fun ω : Fin n → ℝ ↦ ∑ i : Fin n, ω i; Measure.pi fun _ ↦ μ] =
        (n : ℝ) * Var[id; μ] := by
      rw [show (fun ω : Fin n → ℝ ↦ ∑ i : Fin n, ω i) = ∑ i : Fin n, fun ω ↦ id (ω i) by
        ext; simp, ProbabilityTheory.variance_sum_pi (fun _ ↦ hL2)]; simp
    rw [hvar_sum] at hcheb; rw [measureReal_def]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono fun w hw ↦ ?_).trans
      hcheb)).trans_eq (ENNReal.toReal_ofReal
        (div_nonneg (mul_nonneg hn_pos.le (variance_nonneg _ _)) (sq_nonneg _)))
    simp only [Set.mem_ofPred_eq, totalWeight_apply, hmean_sum] at hw ⊢
    exact (by linarith : (n : ℝ) * m₁ - (n : ℝ) ^ δ ≤ -(∑ i, w i - (n : ℝ) * m₁)).trans
      (neg_le_abs _)
  have h1 := (tendsto_const_nhds (x := Var[id; μ]).div_atTop
    tendsto_natCast_atTop_atTop).div (hn_sub.pow 2) (pow_ne_zero 2 hm₁_pos.ne')
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((zero_div (m₁ ^ 2) ▸ h1).congr' ((eventually_ge_atTop 1).mono fun n _ ↦ by
      have hn_pos : (0 : ℝ) < n := by positivity
      simp only [Pi.div_apply]; rw [hsplit hn_pos]; field_simp [hn_pos.ne']))
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound

/-- **Lemma 8** (`\label{lem:maxbound}`): if `U` is regularly varying with index `α > 2` and
positive weight support `μ (Set.Iic 0) = 0`, then `ℙ(W_{(1)}(n)^2 ≤ L(n)) → 1` as `n → ∞`. -/
theorem lem_maxbound (μ : Measure ℝ) [IsProbabilityMeasure μ] (hpos : μ (Set.Iic 0) = 0)
    {α : ℝ} (hα : 2 < α) (hrv : HasRegularlyVaryingTailQuantile μ α) :
    Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ μ).real
      {w | ∃ h : 0 < n, (decreasingOrderStat n w ⟨0, h⟩) ^ 2 ≤ totalWeight n w})
      atTop (𝓝 1) := by
  have hL2 : MemLp id 2 μ := memLp_id_two_of_hasRegularlyVarying μ hpos hα hrv
  have hae : ∀ᵐ x ∂μ, 0 < x := by rw [ae_iff]; convert hpos using 2; ext; simp
  have hm₁_pos : 0 < ∫ x : ℝ, x ∂μ := by
    by_contra! hm₁_le; exact absurd ((hae.and ((integral_eq_zero_iff_of_nonneg_ae
      (hae.mono fun _ h ↦ h.le) (hL2.integrable one_le_two)).mp (le_antisymm hm₁_le
        (integral_nonneg_of_ae (hae.mono fun _ h ↦ h.le))))).exists) fun ⟨_, hx, h0⟩ ↦ hx.ne' h0
  let δ : ℝ := (2 / α + 1) / 2; have hδ_pos : 0 < δ := by positivity
  have h2a : 2 / α < 1 := (div_lt_one (by positivity : 0 < α)).mpr hα
  have hδ_lt1 : δ < 1 := by dsimp only [δ]; linarith
  have h2_lt : 2 < α * δ :=
    mul_comm δ α ▸ (div_lt_iff₀ (by positivity : 0 < α)).mp (by dsimp only [δ]; linarith)
  let η : ℝ := (α - 2 / δ) / 2
  have hη_pos : 0 < η := half_pos (sub_pos.mpr ((div_lt_iff₀ hδ_pos).mpr h2_lt))
  have hη_lt : η < α := by have : 0 < 2 / δ := (by positivity); dsimp only [η]; linarith
  obtain ⟨C, X, _, _, htail⟩ :=
    tail_measure_le_rpow_of_hasRegularlyVarying μ (by positivity) hrv hη_pos hη_lt
  have hexp_pos : 0 < δ * (α - η) / 2 - 1 := by
    have h1 : δ * (α - η) / 2 - 1 = (δ * α - 2) / 4 := by
      dsimp only [η]; field_simp [hδ_pos.ne']; ring
    linarith
  have hterm1 := tendsto_totalWeight_lt_rpow_zero hL2 hm₁_pos hδ_lt1
  have hterm2 : Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real
      {w | ∃ h : 0 < n, (n : ℝ) ^ δ < (decreasingOrderStat n w ⟨0, h⟩) ^ 2}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
      simpa using tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop hexp_pos).comp
        tendsto_natCast_atTop_atTop) :
      Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ (-(δ * (α - η) / 2 - 1))) atTop (𝓝 0))
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 1, ((tendsto_rpow_atTop (half_pos hδ_pos)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop X] with n hn hnX
    have hn_pos : (0 : ℝ) < n := by positivity
    have hsub_ae : ∀ᵐ w ∂(Measure.pi fun _ : Fin n ↦ μ),
        w ∈ {w : Fin n → ℝ | ∃ h : 0 < n, (n : ℝ) ^ δ < (decreasingOrderStat n w ⟨0, h⟩) ^ 2} →
        w ∈ ⋃ j ∈ (Finset.univ : Finset (Fin n)),
          {w : Fin n → ℝ | (n : ℝ) ^ (δ / 2) < w j} := by
      filter_upwards [ae_pos_pi_of_Iic_zero hpos n] with w hw0 ⟨h0, hlt⟩
      rw [decreasingOrderStat_apply, TauCeti.orderStatistic_def] at hlt
      refine Set.mem_iUnion₂.mpr ⟨Tuple.sort w (⟨0, h0⟩ : Fin n).rev, Finset.mem_univ _, ?_⟩
      by_contra hle; rw [Set.mem_ofPred_eq, not_lt] at hle
      have hsq_le := pow_le_pow_left₀ (hw0 _).le hle 2
      rw [← Real.rpow_natCast ((n : ℝ) ^ (δ / 2)) 2, ← Real.rpow_mul hn_pos.le,
        show δ / 2 * (2 : ℕ) = δ by ring] at hsq_le; linarith
    refine ((ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)).trans
      (measureReal_biUnion_finset_le _ _)).trans ((Finset.sum_le_sum fun j _ ↦
        (show (Measure.pi fun _ : Fin n ↦ μ).real {w | (n : ℝ) ^ (δ / 2) < w j} ≤
            C * ((n : ℝ) ^ (δ / 2)) ^ (-(α - η)) from by
          rw [(measurePreserving_eval (fun _ : Fin n ↦ μ) j).hasLaw.measureReal_eq
            measurableSet_Ioi]; exact htail _ hnX)).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Real.rpow_mul hn_pos.le,
      mul_left_comm, ← Real.rpow_one_add' hn_pos.le (by linarith)]; congr 2; ring
  refine tendsto_prob_good_of_bad_zero ((eventually_ge_atTop 1).mono fun _ hn ↦
      (measurableSet_maxSq_le_totalWeight hn).compl)
    (Eventually.of_forall fun _ ↦ (compl_compl _).symm)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hterm1.add hterm2) (Eventually.of_forall fun _ ↦ measureReal_nonneg) <|
      (eventually_ge_atTop 1).mono fun n hn ↦ (measureReal_mono (s₂ :=
        {w | totalWeight n w < (n : ℝ) ^ δ} ∪ {w | ∃ h : 0 < n, (n : ℝ) ^ δ <
          (decreasingOrderStat n w ⟨0, h⟩) ^ 2}) (fun w hw ↦ by
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_le] at hw
          exact (lt_or_ge (totalWeight n w) ((n : ℝ) ^ δ)).elim Or.inl
            fun h2 ↦ Or.inr ⟨hn, h2.trans_lt (hw hn)⟩)).trans (measureReal_union_le _ _))

/-! ### 5. Conditional Chung-Lu Chernoff Inequalities (Lemma 11) -/

private lemma chungLu_edge_vars (n : ℕ) (w : Fin n → ℝ) (i : Fin n) :
    let P := chungLuAdjMeasure n w; let X : Fin n → (UpperTriIdx n → ℕ) → ℝ :=
      fun j a ↦ (a (upperTriPair n i j) : ℝ)
    ProbabilityTheory.iIndepFun X P ∧
      (∀ j ∈ (Finset.univ : Finset (Fin n)), AEMeasurable (X j) P) ∧
      (∀ j ∈ (Finset.univ : Finset (Fin n)), ∀ᵐ a ∂P, X j a ∈ Set.Icc (0 : ℝ) 1) ∧
      ∑ j ∈ (Finset.univ : Finset (Fin n)), P[X j] =
        ∑ j : Fin n, (chungLuProb n w (upperTriPair n i j) : ℝ) := by
  intro P X; let ν : UpperTriIdx n → Measure ℕ :=
    fun e ↦ ProbabilityTheory.bernoulliMeasure (1 : ℕ) (0 : ℕ) (chungLuProb n w e)
  have hlaw : ∀ j : Fin n,
      HasLaw (X j) Ber((1 : ℝ), 0, chungLuProb n w (upperTriPair n i j)) P := fun j ↦
    (TauCeti.Probability.hasLaw_natCast_bernoulliMeasure _).fun_comp
      (measurePreserving_eval ν (upperTriPair n i j)).hasLaw
  refine ⟨((iIndepFun_pi (μ := ν) fun _ ↦ aemeasurable_id).precomp
      (upperTriPair_injective n i)).comp (fun _ ↦ (Nat.cast : ℕ → ℝ))
      (fun _ ↦ Measurable.of_discrete), fun j _ ↦ (hlaw j).aemeasurable, fun j _ ↦ ?_,
    Finset.sum_congr rfl fun j _ ↦ TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure
      (hlaw j)⟩
  rw [ae_iff, show {a | X j a ∉ Set.Icc (0 : ℝ) 1} = X j ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ from rfl,
    ← Measure.map_apply_of_aemeasurable (hlaw j).aemeasurable isClosed_Icc.measurableSet.compl,
    (hlaw j).map_eq]
  exact bernoulliMeasure_apply_of_notMem_of_notMem _ isClosed_Icc.measurableSet.compl
    (by simp) (by simp)

/-- **Lemma 11, part 1** (`\label{lem:Chernoff}`): two-sided multiplicative Chernoff bound for
Chung-Lu vertex degrees (`δ ∈ (0, 1)`). -/
theorem lem_Chernoff_two_sided (n : ℕ) (w : Fin n → ℝ) (i : Fin n) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    let m : ℝ := ∑ j : Fin n, (chungLuProb n w (upperTriPair n i j) : ℝ)
    (chungLuAdjMeasure n w).real {a | δ * m ≤ |(adjDegree n a i : ℝ) - m|} ≤
      2 * Real.exp (-δ ^ 2 * m / 3) := by
  intro m; rcases chungLu_edge_vars n w i with ⟨h_indep, hmeas, h01, hmean⟩
  let X : Fin n → (UpperTriIdx n → ℕ) → ℝ := fun j a ↦ (a (upperTriPair n i j) : ℝ)
  have hup := h_indep.measureReal_sum_ge_one_add_mul_le_exp_div_three hmeas h01 hδ.1.le hδ.2.le
  have hlow := h_indep.measureReal_sum_le_one_sub_mul_le_exp hmeas h01 hδ.1.le
  rw [hmean] at hup hlow
  rw [show {a : UpperTriIdx n → ℕ | δ * m ≤ |(adjDegree n a i : ℝ) - m|} =
      {a | (1 + δ) * m ≤ ∑ j ∈ Finset.univ, X j a} ∪
        {a | ∑ j ∈ Finset.univ, X j a ≤ (1 - δ) * m} from Set.ext fun a ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union, show ∑ j ∈ Finset.univ, X j a =
      (adjDegree n a i : ℝ) by simp [X, adjDegree_apply, Nat.cast_sum], le_abs]
    constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith]
  have hm_nn : 0 ≤ m := Finset.sum_nonneg fun j _ ↦ unitInterval.nonneg _
  exact (measureReal_union_le _ _).trans <| (add_le_add (hup.trans_eq (by congr 1; ring))
    (hlow.trans (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg δ])))).trans_eq (two_mul _).symm

/-- **Lemma 11, part 2** (`\label{lem:Chernoff}`): upper-tail multiplicative Chernoff bound for
Chung-Lu vertex degrees (`0 < δ`). -/
theorem lem_Chernoff_upper (n : ℕ) (w : Fin n → ℝ) (i : Fin n) {δ : ℝ} (hδ : 0 < δ) :
    let m : ℝ := ∑ j : Fin n, (chungLuProb n w (upperTriPair n i j) : ℝ)
    (chungLuAdjMeasure n w).real {a | (1 + δ) * m ≤ (adjDegree n a i : ℝ)} ≤
      Real.exp (-δ ^ 2 * m / (2 + δ)) := by
  intro m; rcases chungLu_edge_vars n w i with ⟨h_indep, hmeas, h01, hmean⟩
  let X : Fin n → (UpperTriIdx n → ℕ) → ℝ := fun j a ↦ (a (upperTriPair n i j) : ℝ)
  have hup := h_indep.measureReal_sum_ge_one_add_mul_le_exp hmeas h01 hδ.le; rw [hmean] at hup
  rw [show {a : UpperTriIdx n → ℕ | (1 + δ) * m ≤ (adjDegree n a i : ℝ)} =
    {a | (1 + δ) * m ≤ ∑ j ∈ Finset.univ, X j a} by ext; simp [X, adjDegree_apply, Nat.cast_sum]]
  refine hup.trans (Real.exp_le_exp.mpr ?_)
  have hm_nn : 0 ≤ m := Finset.sum_nonneg fun j _ ↦ unitInterval.nonneg _
  rw [neg_mul, neg_mul, neg_div, neg_div, neg_le_neg_iff, mul_comm m]
  exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg δ) hm_nn) (by positivity) (by linarith)

/-- **Lemma 11** (`\label{lem:Chernoff}`): combined conditional Chung-Lu Chernoff bounds. -/
theorem lem_Chernoff (n : ℕ) (w : Fin n → ℝ) (i : Fin n) :
    let m : ℝ := ∑ j : Fin n, (chungLuProb n w (upperTriPair n i j) : ℝ)
    (∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      (chungLuAdjMeasure n w).real {a | δ * m ≤ |(adjDegree n a i : ℝ) - m|} ≤
        2 * Real.exp (-δ ^ 2 * m / 3)) ∧
    (∀ δ > 0,
      (chungLuAdjMeasure n w).real {a | (1 + δ) * m ≤ (adjDegree n a i : ℝ)} ≤
        Real.exp (-δ ^ 2 * m / (2 + δ))) :=
  ⟨fun _ hδ ↦ lem_Chernoff_two_sided n w i hδ, fun _ hδ ↦ lem_Chernoff_upper n w i hδ⟩

/-! ### 6. Chung-Lu Degree Concentration and Uniform Upper Bound (Lemmas 9–10) -/

/-- **Lemma 9 (conditional on logarithmic weight quantile bound, `\label{lem:CL_conc}`)**:
assuming `U` is regularly varying with `α > 2`, `k(n) (log n)^α / n → 0`, and
`ℙ(W_{(k(n))}(n) > 3 log n) → 1`, simultaneously for all `i < k(n)`,
`|D_i(n) - W_{(i)}(n)| < √(3 log(n) W_{(i)}(n))` with probability tending to `1` under the
ordered Chung-Lu model. -/
theorem lem_CL_conc_of_log (μ : Measure ℝ) [IsProbabilityMeasure μ] (hpos : μ (Set.Iic 0) = 0)
    {α : ℝ} (hα : 2 < α) (hrv : HasRegularlyVaryingTailQuantile μ α) {k : ℕ → ℕ}
    (hk_pos : ∀ᶠ n in atTop, 1 ≤ k n) (hk_le : ∀ᶠ n in atTop, k n ≤ n)
    (hk_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ)) atTop (𝓝 0))
    (hlog : Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ μ).real
      {w | ∀ h : k n - 1 < n, 3 * Real.log n < decreasingOrderStat n w ⟨k n - 1, h⟩})
      atTop (𝓝 1)) :
    Tendsto (fun n ↦ (orderedChungLuMeasure μ n).real
      {p | ∀ i : Fin n, i.val < k n → |(adjDegree n p.2 i : ℝ) - decreasingOrderStat n p.1 i| <
        Real.sqrt (3 * Real.log n * decreasingOrderStat n p.1 i)}) atTop (𝓝 1) := by
  have hk_div : Tendsto (fun n ↦ (k n : ℝ) * (2 / (n : ℝ))) atTop (𝓝 0) :=
    (zero_mul (2 : ℝ) ▸ (tendsto_mul_rpow_neg_zero (by positivity : 0 < α)
      hk_rate le_rfl).mul_const 2).congr' ((eventually_ge_atTop 1).mono fun n hn ↦ by
        have hn_pos : (0 : ℝ) < n := by positivity
        dsimp only; rw [add_zero, Real.rpow_neg hn_pos.le, Real.rpow_one]; ring)
  change Tendsto (fun n ↦ ((Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ chungLuKernel n).real _) atTop (𝓝 1)
  refine tendsto_compProd_lt_k_of_log hpos chungLuKernel 3 hk_pos hk_le
    (Eventually.of_forall fun _ ↦ by positivity)
    ((eventually_ge_atTop 1).mono fun _ hn ↦ measurableSet_maxSq_le_totalWeight hn)
    (lem_maxbound μ hpos hα hrv) hlog
    (Eventually.of_forall fun n hn2 _ _ w hw0 ⟨_, hsq⟩ i _ hw_i_gt ↦ by
      have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hw_i_pos : 0 < decreasingOrderStat n w i := by linarith
      let δ : ℝ := Real.sqrt (3 * Real.log n / decreasingOrderStat n w i)
      have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
      have hδ_lt1 : δ < 1 :=
        (Real.sqrt_lt' one_pos).mpr (by norm_num; exact (div_lt_one hw_i_pos).mpr hw_i_gt)
      have hmul : δ * decreasingOrderStat n w i =
          Real.sqrt (3 * Real.log n * decreasingOrderStat n w i) := by
        rw [← Real.sqrt_sq (mul_nonneg hδ_pos.le hw_i_pos.le), mul_pow,
          Real.sq_sqrt (by positivity)]
        congr 1; field_simp [hw_i_pos.ne']
      have hchern := lem_Chernoff_two_sided n w i ⟨hδ_pos, hδ_lt1⟩; dsimp only at hchern
      rw [sum_chungLuProb_upperTriPair (by omega : 0 < n) hw0 hsq i, hmul,
        show -δ ^ 2 * decreasingOrderStat n w i / 3 = -Real.log n by
          dsimp only [δ]; rw [Real.sq_sqrt (by positivity)]; field_simp [hw_i_pos.ne'],
        Real.exp_neg, Real.exp_log (by positivity)] at hchern
      exact hchern.trans_eq (by ring)) hk_div

/-- **Lemma 10** (`\label{lem:d_upper}`): assuming `U` is regularly varying with `α > 2`,
uniformly over all `i : Fin n`, `D_i(n) < W_{(i)}(n) + max (√(4 log(n) W_{(i)}(n))) (4 log n)`
with probability tending to `1` under the ordered Chung-Lu model. -/
theorem lem_d_upper (μ : Measure ℝ) [IsProbabilityMeasure μ] (hpos : μ (Set.Iic 0) = 0)
    {α : ℝ} (hα : 2 < α) (hrv : HasRegularlyVaryingTailQuantile μ α) :
    Tendsto (fun n ↦ (orderedChungLuMeasure μ n).real
      {p | ∀ i : Fin n, (adjDegree n p.2 i : ℝ) < decreasingOrderStat n p.1 i +
        max (Real.sqrt (4 * Real.log n * decreasingOrderStat n p.1 i)) (4 * Real.log n)})
      atTop (𝓝 1) := by
  have hrate : Tendsto (fun n : ℕ ↦ ((Finset.univ : Finset (Fin n)).card : ℝ) *
      (n : ℝ) ^ (-(4 / 3 : ℝ))) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      tendsto_natCast_atTop_atTop).congr' ((eventually_ge_atTop 1).mono fun n hn ↦ by
      have hn_pos : (0 : ℝ) < n := by positivity
      simp only [Finset.card_fin, Function.comp_apply]
      rw [← Real.rpow_one_add' hn_pos.le (by norm_num : (1 : ℝ) + -(4 / 3 : ℝ) ≠ 0)]; norm_num)
  change Tendsto (fun n ↦ ((Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ chungLuKernel n).real _) atTop (𝓝 1)
  simpa only [Finset.mem_univ, true_implies, not_le] using
    tendsto_compProd_forall_lt hpos chungLuKernel (fun n ↦ (Finset.univ : Finset (Fin n)))
      (fun n i w a ↦ decreasingOrderStat n w i +
        max (Real.sqrt (4 * Real.log n * decreasingOrderStat n w i)) (4 * Real.log n) ≤
          (adjDegree n a i : ℝ))
      (fun n i ↦ measurableSet_le (((measurable_decreasingOrderStat n i).comp measurable_fst).add
        ((measurable_const.mul ((measurable_decreasingOrderStat n i).comp measurable_fst)).sqrt.max
          measurable_const)) ((measurable_adjDegree_real n i).comp measurable_snd))
      (fun n ↦ (n : ℝ) ^ (-(4 / 3 : ℝ)))
      (fun n ↦ {w | ∃ h : 0 < n, (decreasingOrderStat n w ⟨0, h⟩) ^ 2 ≤ totalWeight n w})
      (Eventually.of_forall fun _ ↦ by positivity)
      ((eventually_ge_atTop 1).mono fun _ hn ↦ measurableSet_maxSq_le_totalWeight hn)
      ((eventually_ge_atTop 2).mono fun n hn2 w hw i _ ↦ by
        rcases hw with ⟨hw0, _, hsq⟩
        have hw_i_pos : 0 < decreasingOrderStat n w i := by
          rw [decreasingOrderStat_apply, TauCeti.orderStatistic_def]; exact hw0 _
        have hn_pos : (0 : ℝ) < n := (by positivity)
        have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        let t := max (Real.sqrt (4 * Real.log n * decreasingOrderStat n w i)) (4 * Real.log n)
        have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) (le_max_right _ _)
        have hchern := lem_Chernoff_upper n w i (div_pos ht_pos hw_i_pos); dsimp only at hchern
        rw [sum_chungLuProb_upperTriPair (by omega : 0 < n) hw0 hsq i,
          show (1 + t / decreasingOrderStat n w i) * decreasingOrderStat n w i =
            decreasingOrderStat n w i + t by field_simp [hw_i_pos.ne']] at hchern
        refine hchern.trans ((Real.exp_le_exp.mpr ?_).trans_eq
          (by rw [Real.rpow_def_of_pos hn_pos, mul_comm]))
        rw [show -(t / decreasingOrderStat n w i) ^ 2 * decreasingOrderStat n w i /
            (2 + t / decreasingOrderStat n w i) = -(t ^ 2 /
              (2 * (decreasingOrderStat n w i + 1 / 2 * t))) by field_simp [hw_i_pos.ne']]
        linarith [bernstein_ratio_ge_of_max_sqrt (a := 1 / 2) (L := 4 * Real.log n)
          (lam := decreasingOrderStat n w i) (by norm_num) (by positivity) hw_i_pos.le])
      (by simpa only [sub_self, add_zero] using
        hrate.add ((tendsto_const_nhds (x := (1 : ℝ))).sub (lem_maxbound μ hpos hα hrv)))

end Papers.arxiv_2410_22703
