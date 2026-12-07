module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiakun Liu, H. Vincent Poor, Iickho Song,
   Wenyi Zhang, "A Rate-Distortion Analysis for Composite Sources Under Subsource-Dependent
   Fidelity Criteria", arXiv:2405.11818 (v2), https://arxiv.org/abs/2405.11818. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11818.Examples

import PaperLib.InformationTheory.RateDistortion.BitChainRule
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Example 2 (4-Symbol Perfect Classification) and Non-Vacuity Witnesses (`arXiv:2405.11818v2`)

Worked Example 2 (`\label{exp:results.case.hamming}`, Section III-D) together with joint non-vacuity
witnesses for Corollaries 1–5, 7 and Theorem 5 from Jiakun Liu, H. Vincent Poor, Iickho Song, and
Wenyi Zhang, *"A Rate-Distortion Analysis for Composite Sources Under Subsource-Dependent Fidelity
Criteria"* (`arXiv:2405.11818v2`).

## Main declarations

- Example 2: `ex2PMF`, `ex2Subsource`, `ex2Cls`, `ex2Dist`,
  `ex2_marginalX`, `ex2_subsourceProb`, `ex2_activeCriteria`, `ex2_labelProb`, `ex2_labelEntropy`,
  `ex2_perfect_classification`, `ex2_labelRD_eq_sum`, `ex2_labelRD_diag`, `ex2_ctcRD_diag`,
  `ex2_optRD_eq_zero_iff`, `ex2_strict_separation`.
- Joint non-vacuity witnesses: `nonvacuity_cor1_cor4_cor5`, `nonvacuity_cor2_cor3_cor7`,
  `nonvacuity_thm5_part1_and_part2`.

## Source correspondence & errata

Formalizes Example 2 in Section III-D and validates
joint satisfiability of Corollaries 1–5, 7 and Theorem 5. Source discrepancies: None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2405_11818

section Example2

/-- Four-symbol composite-source PMF with $S$ uniform on $\{0, 1, 2, 3\}$ and $S = X$ a.s. -/
def ex2PMF : PMF (Fin 4 × Fin 4) :=
  PMF.ofFintype (fun p : Fin 4 × Fin 4 ↦ if p.1 = p.2 then (4 : ℝ≥0∞)⁻¹ else 0) (by
    rw [Fintype.sum_prod_type]
    have hrow : ∀ s : Fin 4, (∑ x : Fin 4, if s = x then (4 : ℝ≥0∞)⁻¹ else 0) = 4⁻¹ := fun s ↦ by
      rw [Finset.sum_eq_single s (fun _ _ h ↦ by simp [h.symm])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

/-- Subsource partition $\mathcal{S}_0 = \{0, 1\}$, $\mathcal{S}_1 = \{2, 3\}$ for `ex2PMF`. -/
@[expose] def ex2Subsource : Fin 2 → Set (Fin 4) := fun l ↦ if l = 0 then {0, 1} else {2, 3}

/-- Perfect classifier $c(0) = c(1) = 0$, $c(2) = c(3) = 1$ for `ex2PMF`. -/
@[expose] def ex2Cls : Fin 4 → Fin 2 := fun x ↦ if x.1 < 2 then 0 else 1

/-- Subsource-independent Hamming distortion on `Fin 4` for `ex2PMF`. -/
@[expose] def ex2Dist : Fin 2 → Fin 4 → Fin 4 → ℝ := fun _ ↦ hammingDist

private lemma ex2PMF_toReal (s x : Fin 4) :
    (ex2PMF (s, x)).toReal = if s = x then (1 : ℝ) / 4 else 0 := by
  dsimp only [ex2PMF]; rw [PMF.ofFintype_apply]; split_ifs <;> norm_num

/-- Marginal $X$-distribution for `ex2PMF` is uniform on `Fin 4`. -/
theorem ex2_marginalX (x : Fin 4) : ex2PMF.map Prod.snd x = (4 : ℝ≥0∞)⁻¹ := by
  rw [pmf_map_snd_apply, Finset.sum_eq_single x (fun _ _ hs ↦ by simp [ex2PMF, hs])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp [ex2PMF]

/-- Subsource probabilities for `ex2PMF`: $\Pr[S \in \mathcal{S}_l] = 1/2$. -/
theorem ex2_subsourceProb (l : Fin 2) :
    subsourceProb ex2PMF.toMeasure (ex2Subsource l) = 1 / 2 := by
  rw [subsourceProb_toMeasure, Fintype.sum_prod_type]
  fin_cases l <;> simp [ex2Subsource, Fin.sum_univ_four, ex2PMF_toReal] <;> norm_num

/-- Both criteria are active for `ex2PMF`: $\bar{\Lambda} = \{0, 1\}$. -/
theorem ex2_activeCriteria : activeCriteria ex2PMF.toMeasure ex2Subsource = Finset.univ := by
  ext l; simp [mem_activeCriteria_iff, ex2_subsourceProb]

/-- Label probabilities for `ex2PMF`: $\Pr[c(X) = 0] = \Pr[c(X) = 1] = 1/2$. -/
theorem ex2_labelProb (u : Fin 2) : labelProb ex2PMF.toMeasure ex2Cls u = 1 / 2 := by
  rw [labelProb_toMeasure, Fintype.sum_prod_type]
  fin_cases u <;> simp [ex2Cls, Fin.sum_univ_four, ex2PMF_toReal] <;> norm_num

/-- Label entropy for `ex2PMF`: $H(c(X)) = 1$ bit. -/
theorem ex2_labelEntropy : bitEntropyRV (ex2Cls ∘ Prod.snd) ex2PMF.toMeasure = 1 := by
  refine bitEntropyRV_fin2_uniform (measurable_of_finite_domain _) ?_ ?_ <;>
  · rw [pmf_toMeasure_real_set, Fintype.sum_prod_type]
    simp [Fin.sum_univ_four, ex2Cls, ex2PMF_toReal]; norm_num

/-- Perfect classification holds for `ex2PMF`: $S \in \mathcal{S}_\lambda \iff c(X) = \lambda$
almost surely. -/
theorem ex2_perfect_classification (l : Fin 2) :
    ∀ᵐ p ∂ex2PMF.toMeasure, p.1 ∈ ex2Subsource l ↔ ex2Cls p.2 = l := by
  rw [ae_iff, PMF.toMeasure_apply_eq_zero_iff _ (Set.toFinite _).measurableSet, Set.disjoint_left]
  intro ⟨s, x⟩ hsx hbad
  rw [PMF.mem_support_iff] at hsx
  have hsx_eq : s = x := by by_contra hne; exact hsx (by simp [ex2PMF, hne])
  subst hsx_eq; apply hbad
  fin_cases l <;> fin_cases s <;> simp [ex2Subsource, ex2Cls]

/-- Additive decomposition of $R^{\mathrm{G}}(D)$ into weighted subsource classical rate-distortion
functions for `ex2PMF`. -/
theorem ex2_labelRD_eq_sum (D : Fin 2 → ℝ) :
    labelRD ex2PMF.toMeasure ex2Dist ex2Subsource ex2Cls D =
      ∑ l ∈ activeCriteria ex2PMF.toMeasure ex2Subsource,
        ENNReal.ofReal (subsourceProb ex2PMF.toMeasure (ex2Subsource l)) *
          classicalRD id (condSubsourceXPMF ex2PMF (ex2Subsource l)).toMeasure
            (ex2Dist l) (D l) := by
  rw [labelRD_eq_sum_of_perfect_classification ex2PMF.toMeasure ex2Dist ex2Subsource
    (measurable_of_finite_domain ex2Cls) ex2_perfect_classification D
    (fun _ ↦ hammingDist_nonneg)]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [classicalRD_def, classicalRD_def, Measure.map_id,
    condSubsourceXPMF_toMeasure_eq ex2PMF (ex2Subsource l)
      ((mem_activeCriteria_iff _ _ _).mp hl)]

private lemma ex2_isFeasible_iff (D : Fin 2 → ℝ) (W : DiscreteChannel (Fin 4) (Fin 4)) :
    IsFeasibleChannel ex2PMF ex2Dist ex2Subsource D W ↔
      1 - ((W 0 0).toReal + (W 1 1).toReal) / 2 ≤ D 0 ∧
      1 - ((W 2 2).toReal + (W 3 3).toReal) / 2 ≤ D 1 := by
  have hsum : ∀ x : Fin 4,
      (W x 0).toReal + (W x 1).toReal + (W x 2).toReal + (W x 3).toReal = 1 := fun x ↦ by
    simpa [Fin.sum_univ_four] using pmf_sum_toReal_eq_one (W x)
  have hd : ∀ l : Fin 2, (∑ s : Fin 4, ∑ x : Fin 4, ∑ xhat : Fin 4, (ex2Subsource l).indicator
      (fun _ ↦ (ex2PMF (s, x)).toReal * (W x xhat).toReal * ex2Dist l x xhat) s) =
      (1 / 2 : ℝ) * (1 - (if l = 0 then (W 0 0).toReal + (W 1 1).toReal
        else (W 2 2).toReal + (W 3 3).toReal) / 2) := fun l ↦ by
    fin_cases l <;> simp [Fin.sum_univ_four, ex2Subsource, ex2Dist, ex2PMF_toReal] <;>
      linarith [hsum 0, hsum 1, hsum 2, hsum 3]
  rw [isFeasibleChannel_iff_active, ex2_activeCriteria]; simp_rw [hd, ex2_subsourceProb]
  constructor
  · intro h
    have h0 := h 0 (Finset.mem_univ _); have h1 := h 1 (Finset.mem_univ _)
    simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] at h0 h1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h1⟩ l _; fin_cases l <;> dsimp <;> linarith

private lemma ex2_condLabel_marg_toReal (u : Fin 2) (x : Fin 4) :
    ((condLabelPMF ex2PMF ex2Cls u).map Prod.snd x).toReal =
      if ex2Cls x = u then 1 / 2 else 0 := by
  have hu : 0 < labelProb ex2PMF.toMeasure ex2Cls u := by rw [ex2_labelProb]; norm_num
  rw [pmf_map_snd_apply,
    ENNReal.toReal_sum (fun s _ ↦ (condLabelPMF ex2PMF ex2Cls u).apply_ne_top _)]
  by_cases hx : ex2Cls x = u
  · simp_rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hx),
      condLabelPMF_apply_of_eq ex2PMF ex2Cls hu _ hx, ex2_labelProb]
    rw [Finset.sum_eq_single x (fun _ _ hs ↦ by simp [ex2PMF_toReal, hs])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [ex2PMF_toReal]; norm_num
  · simp_rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hx h),
      condLabelPMF_apply_of_ne ex2PMF ex2Cls hu hx, ENNReal.toReal_zero, Finset.sum_const_zero]

private lemma ex2_class_channel_mi_ge (W : DiscreteChannel (Fin 4) (Fin 4)) (u : Fin 2)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (hd : 1 - ((if u = 0 then (W 0 0).toReal + (W 1 1).toReal
      else (W 2 2).toReal + (W 3 3).toReal)) / 2 ≤ δ) :
    1 - Real.binEntropy δ / Real.log 2 ≤
      channelMutualInfo ((condLabelPMF ex2PMF ex2Cls u).map Prod.snd) W := by
  set pU : PMF (Fin 4) := (condLabelPMF ex2PMF ex2Cls u).map Prod.snd
  let g : Fin 4 → Fin 2 := fun x ↦
    if u = 0 then (if x = 0 then 0 else 1) else (if x = 2 then 0 else 1)
  have hg : Measurable g := measurable_of_finite_domain g
  let P : Measure (Fin 4 × Fin 4) := (channelJointPMF pU W).toMeasure
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (show bitMutualInfoRV (g ∘ Prod.fst) Prod.snd P ≤ ENNReal.ofReal (channelMutualInfo pU W) by
      rw [← bitMutualInfo_channelJointPMF pU W]
      simpa only [bitMutualInfoRV_def, Function.id_comp, show P.map (fun p : Fin 4 × Fin 4 ↦
        (p.1, p.2)) = P from Measure.map_id] using bitMutualInfoRV_comp_le (P := P)
        measurable_fst.aemeasurable measurable_snd.aemeasurable hg measurable_id)
  rw [ENNReal.toReal_ofReal (channelMutualInfo_nonneg _ _),
    toReal_bitMutualInfoRV_eq_sub (hg.comp measurable_fst).aemeasurable
      measurable_snd.aemeasurable] at hreal
  have hsumW : ∀ x : Fin 4,
      (W x 0).toReal + (W x 1).toReal + (W x 2).toReal + (W x 3).toReal = 1 := fun x ↦ by
    simpa [Fin.sum_univ_four] using pmf_sum_toReal_eq_one (W x)
  have hpU_eval : ∀ x : Fin 4, (pU x).toReal = if ex2Cls x = u then 1 / 2 else 0 :=
    ex2_condLabel_marg_toReal u
  have hH_g : shannonEntropyRVReal (g ∘ Prod.fst) P = Real.log 2 := by
    have hmap : ∀ b : Fin 2, P.real ((g ∘ Prod.fst) ⁻¹' {b}) = 1 / 2 := fun b ↦ by
      rw [Measure.real, Set.preimage_comp, ← Measure.map_apply measurable_fst
        (hg (measurableSet_singleton b)), PMF.toMeasure_map _ _ measurable_fst,
        map_fst_channelJointPMF]
      change pU.toMeasure.real (g ⁻¹' {b}) = 1 / 2
      rw [pmf_toMeasure_real_set]
      fin_cases u <;> fin_cases b <;> simp [g, Fin.sum_univ_four, hpU_eval, ex2Cls]
    have h1 := congrArg ENNReal.toReal
      (bitEntropyRV_fin2_uniform (hg.comp measurable_fst) (hmap 0) (hmap 1))
    rwa [toReal_bitEntropyRV, ENNReal.toReal_one, div_eq_one_iff_eq log_two_pos.ne'] at h1
  set pe : ℝ := P.real {p : Fin 4 × Fin 4 | g p.2 ≠ g p.1}
  have hfano : condEntropyRVReal (g ∘ Prod.fst) Prod.snd P ≤ Real.binEntropy pe :=
    condEntropyRVReal_le_binEntropy_of_card_two (X := Fin 2) (Fintype.card_fin 2)
      (P := P) (hg.comp measurable_fst).aemeasurable measurable_snd.aemeasurable hg
  have hpe_le : pe ≤ δ := by
    have hpe_sum : pe = ∑ x : Fin 4, ∑ xhat : Fin 4,
        if g xhat ≠ g x then (pU x).toReal * (W x xhat).toReal else 0 := by
      dsimp only [pe]; rw [pmf_toMeasure_real_set, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun xhat _ ↦ ?_
      by_cases hne : g xhat ≠ g x <;> simp [hne, channelJointPMF_apply, ENNReal.toReal_mul]
    rw [hpe_sum]
    have hW_nn : ∀ x xhat : Fin 4, 0 ≤ (W x xhat).toReal := fun _ _ ↦ ENNReal.toReal_nonneg
    fin_cases u
    · change 1 - ((W 0 0).toReal + (W 1 1).toReal) / 2 ≤ δ at hd
      simp [g, Fin.sum_univ_four, hpU_eval, ex2Cls]
      linarith [hsumW 0, hsumW 1, hW_nn 1 2, hW_nn 1 3]
    · change 1 - ((W 2 2).toReal + (W 3 3).toReal) / 2 ≤ δ at hd
      simp [g, Fin.sum_univ_four, hpU_eval, ex2Cls]
      linarith [hsumW 2, hsumW 3, hW_nn 3 0, hW_nn 3 1]
  have hbin_le := Real.binEntropy_strictMonoOn.monotoneOn
    ⟨measureReal_nonneg, by linarith⟩ ⟨hδ0, by linarith⟩ hpe_le
  rw [hH_g] at hreal
  rw [show 1 - Real.binEntropy δ / Real.log 2 = (Real.log 2 - Real.binEntropy δ) / Real.log 2 by
    rw [sub_div, div_self log_two_pos.ne']]
  exact (div_le_div_of_nonneg_right (by linarith) log_two_pos.le).trans hreal

/-- Closed form $R^{\mathrm{G}}(\delta, \delta) = 1 - h_{\mathrm{bin}}(\delta) / \log 2$ for
`ex2PMF` and $0 \le \delta \le 1/2$. -/
theorem ex2_labelRD_diag {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    labelRD ex2PMF.toMeasure ex2Dist ex2Subsource ex2Cls (fun _ ↦ δ) =
      ENNReal.ofReal (1 - Real.binEntropy δ / Real.log 2) := by
  have hact_u : activeLabels ex2PMF.toMeasure ex2Cls = Finset.univ := by
    ext u; simp [mem_activeLabels_iff, ex2_labelProb]
  refine le_antisymm ?_ ?_
  · let partner : Fin 4 → Fin 4 := fun x ↦
      if x = 0 then 1 else if x = 1 then 0 else if x = 2 then 3 else 2
    let W : DiscreteChannel (Fin 4) (Fin 4) := fun x ↦
      PMF.ofFintype (fun xhat : Fin 4 ↦ ENNReal.ofReal
        (if xhat = x then 1 - δ else if xhat = partner x then δ else 0)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by split_ifs <;> linarith)]
        fin_cases x <;> simp [Fin.sum_univ_four, partner])
    have hW_r : ∀ x xhat : Fin 4, (W x xhat).toReal =
        if xhat = x then 1 - δ else if xhat = partner x then δ else 0 := fun x xhat ↦ by
      dsimp only [W]; rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (by split_ifs <;> linarith)]
    have hmi_u : ∀ u : Fin 2,
        channelMutualInfo ((condLabelPMF ex2PMF ex2Cls u).map Prod.snd) W =
          1 - Real.binEntropy δ / Real.log 2 := fun u ↦ by
      have hout : ∀ xhat : Fin 4,
          (channelOutputPMF ((condLabelPMF ex2PMF ex2Cls u).map Prod.snd) W xhat).toReal =
            if ex2Cls xhat = u then 1 / 2 else 0 := fun xhat ↦ by
        rw [toReal_channelOutputPMF_apply]; simp_rw [ex2_condLabel_marg_toReal u, hW_r]
        fin_cases u <;> fin_cases xhat <;> simp [Fin.sum_univ_four, partner, ex2Cls] <;> ring
      have hH_W : ∀ x : Fin 4, pmfShannonEntropyReal (W x) = Real.binEntropy δ := fun x ↦ by
        rw [pmfShannonEntropyReal_def, Fin.sum_univ_four,
          Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
        fin_cases x <;> simp [hW_r, partner] <;> ring
      rw [channelMutualInfo_def, show pmfShannonEntropyReal
        (channelOutputPMF ((condLabelPMF ex2PMF ex2Cls u).map Prod.snd) W) = Real.log 2 by
        rw [pmfShannonEntropyReal_def, Fin.sum_univ_four]; simp_rw [hout]
        fin_cases u <;> simp [ex2Cls, negMulLog_half_add_half]]
      simp_rw [hH_W, ← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul, sub_div,
        div_self log_two_pos.ne']
    rw [labelRD_toMeasure_eq_sInf_channel]
    refine (sInf_le (show _ ∈ {r : ℝ≥0∞ | ∃ W : DiscreteChannel (Fin 4) (Fin 4),
      IsFeasibleChannel ex2PMF ex2Dist ex2Subsource (fun _ ↦ δ) W ∧
      r = bitCondMutualInfoRV (fun t : Fin 4 × Fin 4 × Fin 4 ↦ t.2.1) (fun t ↦ t.2.2)
        (fun t ↦ ex2Cls t.2.1) (sideInfoJointPMF ex2PMF W).toMeasure} from
      ⟨W, by rw [ex2_isFeasible_iff]; simp [hW_r], rfl⟩)).trans_eq ?_
    rw [bitCondMutualInfoRV_sideInfoJointPMF_eq, hact_u, Fin.sum_univ_two, ex2_labelProb,
      ex2_labelProb, hmi_u 0, hmi_u 1, ← add_mul,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  · rw [labelRD_toMeasure_eq_sInf_channel]; refine le_sInf ?_; rintro _ ⟨W, hfeas, rfl⟩
    rw [bitCondMutualInfoRV_sideInfoJointPMF_eq, hact_u, Fin.sum_univ_two, ex2_labelProb,
      ex2_labelProb]
    obtain ⟨hd0, hd1⟩ := (ex2_isFeasible_iff (fun _ ↦ δ) W).mp hfeas
    have hhalf : ENNReal.ofReal (1 - Real.binEntropy δ / Real.log 2) =
        ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 - Real.binEntropy δ / Real.log 2) +
        ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 - Real.binEntropy δ / Real.log 2) := by
      rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    rw [hhalf]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
        (ex2_class_channel_mi_ge W 0 hδ0 hδ1 (by simpa using hd0))) bot_le)
      (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
        (ex2_class_channel_mi_ge W 1 hδ0 hδ1 (by simpa using hd1))) bot_le)

/-- Closed form $R^{\mathrm{C}}(\delta, \delta) = 2 - h_{\mathrm{bin}}(\delta) / \log 2$ for
`ex2PMF` and $0 \le \delta \le 1/2$. -/
theorem ex2_ctcRD_diag {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    ctcRD ex2PMF.toMeasure ex2Dist ex2Subsource ex2Cls (fun _ ↦ δ) =
      ENNReal.ofReal (2 - Real.binEntropy δ / Real.log 2) := by
  have hnn : 0 ≤ 1 - Real.binEntropy δ / Real.log 2 := by
    rw [sub_nonneg, div_le_one log_two_pos]; exact Real.binEntropy_le_log_two
  rw [ctcRD_eq_labelRD_add_entropy _ _ _ (measurable_of_finite_domain ex2Cls),
    ex2_labelRD_diag hδ0 hδ1, ex2_labelEntropy, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add hnn zero_le_one]
  congr 1; ring

/-- Zero-rate region for `ex2PMF`:
$R^*(D) = 0 \iff D(0) \ge 1/2 \land D(1) \ge 1/2 \land D(0) + D(1) \ge 3/2$. -/
theorem ex2_optRD_eq_zero_iff (D : Fin 2 → ℝ) :
    optRD ex2PMF.toMeasure ex2Dist ex2Subsource D = 0 ↔
      1 / 2 ≤ D 0 ∧ 1 / 2 ≤ D 1 ∧ 3 / 2 ≤ D 0 + D 1 := by
  constructor
  · intro hzero
    obtain ⟨q, hq_feas⟩ := exists_const_channel_of_optRD_eq_zero (fun x ↦ by
      rw [ex2_marginalX]; exact ENNReal.inv_ne_zero.mpr (by norm_num)) hzero
    have hq_s : (q 0).toReal + (q 1).toReal + (q 2).toReal + (q 3).toReal = 1 := by
      simpa [Fin.sum_univ_four] using pmf_sum_toReal_eq_one q
    have hq_nn : ∀ i : Fin 4, 0 ≤ (q i).toReal := fun _ ↦ ENNReal.toReal_nonneg
    obtain ⟨h0, h1⟩ := (ex2_isFeasible_iff D (fun _ ↦ q)).mp hq_feas
    refine ⟨?_, ?_, ?_⟩ <;> linarith [hq_nn 0, hq_nn 1, hq_nn 2, hq_nn 3]
  · rintro ⟨h0, h1, hsum⟩; refine le_antisymm ?_ bot_le
    set p0 : ℝ := max 0 (2 * (1 - D 0))
    have hp0_nn : 0 ≤ p0 := le_max_left _ _
    have hp0_le1 : p0 ≤ 1 := max_le (by norm_num) (by linarith)
    let q : PMF (Fin 4) := PMF.ofFintype (fun xhat : Fin 4 ↦ ENNReal.ofReal
      (if xhat = 0 then p0 else if xhat = 2 then 1 - p0 else 0)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by split_ifs <;> linarith)]
      simp [Fin.sum_univ_four])
    have hq_r : ∀ xhat : Fin 4, (q xhat).toReal =
        if xhat = 0 then p0 else if xhat = 2 then 1 - p0 else 0 := fun xhat ↦ by
      dsimp only [q]; rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (by split_ifs <;> linarith)]
    have hfeas : IsFeasibleChannel ex2PMF ex2Dist ex2Subsource D (fun _ ↦ q) := by
      rw [ex2_isFeasible_iff]; simp only [hq_r, ↓reduceIte, Fin.reduceEq]
      have : 2 * (1 - D 1) ≤ 1 - p0 := by
        dsimp only [p0]; rcases le_total (0 : ℝ) (2 * (1 - D 0)) with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; linarith
      exact ⟨by linarith [le_max_right (0 : ℝ) (2 * (1 - D 0))], by linarith⟩
    exact (optRD_le_of_channel hfeas).trans_eq
      (by rw [channelMutualInfo_const, ENNReal.ofReal_zero])

/-- Strict separation $R^{\mathrm{G}}(\delta, \delta) < R^*(\delta, \delta) <
R^{\mathrm{C}}(\delta, \delta)$ for `ex2PMF` and every $0 < \delta \le 1/2$. -/
theorem ex2_strict_separation {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    labelRD ex2PMF.toMeasure ex2Dist ex2Subsource ex2Cls (fun _ ↦ δ) <
      optRD ex2PMF.toMeasure ex2Dist ex2Subsource (fun _ ↦ δ) ∧
    optRD ex2PMF.toMeasure ex2Dist ex2Subsource (fun _ ↦ δ) <
      ctcRD ex2PMF.toMeasure ex2Dist ex2Subsource ex2Cls (fun _ ↦ δ) := by
  have hupper : optRD ex2PMF.toMeasure ex2Dist ex2Subsource (fun _ ↦ δ) <
      ctcRD ex2PMF.toMeasure ex2Dist ex2Subsource ex2Cls (fun _ ↦ δ) := by
    let W : DiscreteChannel (Fin 4) (Fin 4) := fun x ↦
      PMF.ofFintype (fun xhat : Fin 4 ↦ ENNReal.ofReal (if xhat = x then 1 - δ else δ / 3)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by split_ifs <;> linarith)]
        fin_cases x <;> simp [Fin.sum_univ_four] <;> ring_nf)
    have hW_r : ∀ x xhat : Fin 4, (W x xhat).toReal = if xhat = x then 1 - δ else δ / 3 :=
      fun x xhat ↦ by
        dsimp only [W]; rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (by split_ifs <;> linarith)]
    have hout : ∀ xhat : Fin 4,
        (channelOutputPMF (ex2PMF.map Prod.snd) W xhat).toReal = 1 / 4 := fun xhat ↦ by
      rw [toReal_channelOutputPMF_apply]
      simp_rw [show ∀ x : Fin 4, (ex2PMF.map Prod.snd x).toReal = 1 / 4 from fun x ↦ by
        rw [ex2_marginalX]; norm_num, hW_r]
      fin_cases xhat <;> simp [Fin.sum_univ_four] <;> ring
    have hH_W : ∀ x : Fin 4, pmfShannonEntropyReal (W x) = Real.binEntropy δ + δ * Real.log 3 :=
      fun x ↦ by
        rw [pmfShannonEntropyReal_def, Fin.sum_univ_four,
          Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
        have h3 : 3 * Real.negMulLog (δ / 3) = Real.negMulLog δ + δ * Real.log 3 := by
          simp only [Real.negMulLog_def, Real.log_div hδ0.ne' (by norm_num : (3 : ℝ) ≠ 0)]; ring
        fin_cases x <;> simp [hW_r] <;> linarith
    have hmi_eq : channelMutualInfo (ex2PMF.map Prod.snd) W =
        2 - Real.binEntropy δ / Real.log 2 - δ * Real.log 3 / Real.log 2 := by
      rw [channelMutualInfo_def, show pmfShannonEntropyReal
        (channelOutputPMF (ex2PMF.map Prod.snd) W) = 2 * Real.log 2 by
        rw [pmfShannonEntropyReal_def, Fin.sum_univ_four]; simp_rw [hout, Real.negMulLog_def]
        rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ))⁻¹ by norm_num, Real.log_inv, Real.log_pow]
        push_cast; ring]
      simp_rw [hH_W, ← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]
      field_simp [log_two_pos.ne']; ring
    rw [ex2_ctcRD_diag hδ0.le hδ1]
    refine (optRD_le_of_channel (W := W) (by rw [ex2_isFeasible_iff]; simp [hW_r])).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by
        linarith [(div_le_one log_two_pos).mpr (Real.binEntropy_le_log_two (p := δ))])).mpr ?_)
    rw [hmi_eq]
    linarith [div_pos (mul_pos hδ0 (Real.log_pos (by norm_num : (1 : ℝ) < 3))) log_two_pos]
  refine ⟨?_, hupper⟩
  rcases hδ1.eq_or_lt with rfl | hδ1_lt
  · rw [ex2_labelRD_diag (by norm_num) le_rfl, show (1 : ℝ) / 2 = 2⁻¹ by norm_num,
      Real.binEntropy_two_inv, div_self log_two_pos.ne', sub_self, ENNReal.ofReal_zero,
      pos_iff_ne_zero]
    intro h0; have h := (ex2_optRD_eq_zero_iff (fun _ ↦ 2⁻¹)).mp h0; norm_num at h
  · refine lt_of_le_of_ne (labelRD_le_optRD ex2PMF.toMeasure ex2Dist ex2Subsource
      (measurable_of_finite_domain ex2Cls) _) fun heq ↦ ?_
    obtain ⟨W, hW_feas, hW_eq⟩ := exists_channel_of_optRD_lt_top ex2PMF ex2Dist ex2Subsource
      (fun _ ↦ δ) (hupper.trans (by rw [ex2_ctcRD_diag hδ0.le hδ1]; exact ENNReal.ofReal_lt_top))
    let P : Measure (Fin 4 × Fin 4 × Fin 4) := (sideInfoJointPMF ex2PMF W).toMeasure
    let Q : Measure (Fin 4 × Fin 4) := (channelJointPMF (ex2PMF.map Prod.snd) W).toMeasure
    have hPQ : P.map Prod.snd = Q := by
      rw [PMF.toMeasure_map _ _ measurable_snd, map_snd_sideInfoJointPMF]
    have hmi_eq : bitMutualInfoRV (fun t : Fin 4 × Fin 4 × Fin 4 ↦ t.2.1) (fun t ↦ t.2.2) P =
        optRD ex2PMF.toMeasure ex2Dist ex2Subsource (fun _ ↦ δ) := by
      rw [hW_eq, ← bitMutualInfo_channelJointPMF, bitMutualInfoRV_def,
        show (fun t : Fin 4 × Fin 4 × Fin 4 ↦ (t.2.1, t.2.2)) = Prod.snd from rfl, hPQ]
    have hchain := bitMutualInfoRV_eq_cond_cls_add (P := P) measurable_snd.fst measurable_snd.snd
      (measurable_of_finite_domain ex2Cls)
    have hcond_ge : labelRD ex2PMF.toMeasure ex2Dist ex2Subsource ex2Cls (fun _ ↦ δ) ≤
        bitCondMutualInfoRV (fun t : Fin 4 × Fin 4 × Fin 4 ↦ t.2.1) (fun t ↦ t.2.2)
          (ex2Cls ∘ fun t ↦ t.2.1) P := by
      rw [labelRD_toMeasure_eq_sInf_channel]; exact sInf_le ⟨W, hW_feas, rfl⟩
    have hcond_fin : bitCondMutualInfoRV (fun t : Fin 4 × Fin 4 × Fin 4 ↦ t.2.1) (fun t ↦ t.2.2)
        (ex2Cls ∘ fun t ↦ t.2.1) P ≠ ⊤ :=
      ne_top_of_le_ne_top (bitMutualInfoRV_ne_top_of_fintype _ _ _) (hchain ▸ le_self_add)
    have hind : (ex2Cls ∘ Prod.fst) ⟂ᵢ[Q] Prod.snd := by
      refine (bitMutualInfoRV_eq_zero_iff_indepFun
        ((measurable_of_finite_domain ex2Cls).comp measurable_fst).aemeasurable
        measurable_snd.aemeasurable).mp ?_
      have hmi_Q : bitMutualInfoRV (ex2Cls ∘ Prod.fst) Prod.snd Q =
          bitMutualInfoRV (ex2Cls ∘ fun t : Fin 4 × Fin 4 × Fin 4 ↦ t.2.1)
            (fun t ↦ t.2.2) P := by
        rw [bitMutualInfoRV_def, bitMutualInfoRV_def, ← hPQ, Measure.map_map
          (((measurable_of_finite_domain ex2Cls).comp measurable_fst).prodMk measurable_snd)
          measurable_snd]
        rfl
      refine le_bot_iff.mp ((ENNReal.add_le_add_iff_left hcond_fin).mp ?_)
      rw [hmi_Q, bot_eq_zero, add_zero, ← hchain, hmi_eq, ← heq]
      exact hcond_ge
    have hQ_marg : ∀ u : Fin 2, Q.real ((ex2Cls ∘ Prod.fst) ⁻¹' {u}) = 1 / 2 := fun u ↦ by
      rw [Measure.real, Set.preimage_comp, ← Measure.map_apply measurable_fst
        ((measurable_of_finite_domain ex2Cls) (measurableSet_singleton u)),
        PMF.toMeasure_map _ _ measurable_fst, map_fst_channelJointPMF]
      change (ex2PMF.map Prod.snd).toMeasure.real (ex2Cls ⁻¹' {u}) = 1 / 2
      rw [pmf_toMeasure_real_set]; simp_rw [ex2_marginalX]
      fin_cases u <;> simp [Fin.sum_univ_four, ex2Cls] <;> norm_num
    have hrow_eq : ∀ xhat : Fin 4,
        (W 0 xhat).toReal + (W 1 xhat).toReal = (W 2 xhat).toReal + (W 3 xhat).toReal := by
      intro xhat
      have heval : ∀ u : Fin 2, Q.real (((ex2Cls ∘ Prod.fst) ⁻¹' {u}) ∩ (Prod.snd ⁻¹' {xhat})) =
          (1 / 4 : ℝ) * (if u = 0 then (W 0 xhat).toReal + (W 1 xhat).toReal
            else (W 2 xhat).toReal + (W 3 xhat).toReal) := fun u ↦ by
        rw [pmf_toMeasure_real_set, Fintype.sum_prod_type]
        have hinner : ∀ x : Fin 4, (∑ xhat' : Fin 4,
              (((ex2Cls ∘ Prod.fst) ⁻¹' {u}) ∩ (Prod.snd ⁻¹' {xhat})).indicator
              (fun p ↦ (channelJointPMF (ex2PMF.map Prod.snd) W p).toReal) (x, xhat')) =
            if ex2Cls x = u then (1 / 4 : ℝ) * (W x xhat).toReal else 0 := fun x ↦ by
          rw [Finset.sum_eq_single xhat (fun _ _ h ↦ Set.indicator_of_notMem
            (s := ((ex2Cls ∘ Prod.fst) ⁻¹' {u}) ∩ (Prod.snd ⁻¹' {xhat})) (fun hm ↦ h hm.2) _)
            (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
          by_cases hx : ex2Cls x = u
          · rw [Set.indicator_of_mem
                (show (x, xhat) ∈ ((ex2Cls ∘ Prod.fst) ⁻¹' {u}) ∩ (Prod.snd ⁻¹' {xhat}) from
                  ⟨hx, rfl⟩),
              channelJointPMF_apply, ENNReal.toReal_mul, ex2_marginalX]; simp [hx]
          · rw [Set.indicator_of_notMem
              (s := ((ex2Cls ∘ Prod.fst) ⁻¹' {u}) ∩ (Prod.snd ⁻¹' {xhat})) (fun h ↦ hx h.1),
              ite_eq_right_iff.mpr fun h ↦ (hx h).elim]
        simp_rw [hinner]; fin_cases u <;> simp [Fin.sum_univ_four, ex2Cls] <;> ring
      have hi : ∀ u : Fin 2, Q.real (((ex2Cls ∘ Prod.fst) ⁻¹' {u}) ∩ (Prod.snd ⁻¹' {xhat})) =
          (1 / 2) * Q.real (Prod.snd ⁻¹' {xhat}) := fun u ↦ by
        have h := congrArg ENNReal.toReal (hind.measure_inter_preimage_eq_mul {u} {xhat}
          (measurableSet_singleton u) (measurableSet_singleton xhat))
        rw [ENNReal.toReal_mul] at h; change Q.real _ = Q.real _ * Q.real _ at h
        rwa [hQ_marg u] at h
      have h0 := hi 0; have h1 := hi 1; rw [heval 0] at h0; rw [heval 1] at h1
      simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] at h0 h1; linarith
    have hW_nn : ∀ x xhat : Fin 4, 0 ≤ (W x xhat).toReal := fun _ _ ↦ ENNReal.toReal_nonneg
    have hsum : ∀ x : Fin 4,
        (W x 0).toReal + (W x 1).toReal + (W x 2).toReal + (W x 3).toReal = 1 := fun x ↦ by
      simpa [Fin.sum_univ_four] using pmf_sum_toReal_eq_one (W x)
    obtain ⟨h0, h1⟩ := (ex2_isFeasible_iff (fun _ ↦ δ) W).mp hW_feas
    linarith [hsum 0, hsum 1, hrow_eq 0, hrow_eq 1, hrow_eq 2, hrow_eq 3,
      hW_nn 1 0, hW_nn 0 1, hW_nn 3 2, hW_nn 2 3]

end Example2

section NonvacuityHamming

/-- Joint non-vacuity witness for the rate-distortion ordering, CTC identity, augmented-criterion
reduction, monotonicity, and convexity on `ex2PMF`. -/
theorem nonvacuity_cor1_cor4_cor5 :
    let D₁ : Fin 2 → ℝ := fun _ ↦ 1 / 4
    let D₂ : Fin 2 → ℝ := fun _ ↦ 1 / 2
    labelRD ex2PMF.toMeasure ex2Dist ex2Subsource ex2Cls D₁ <
      optRD ex2PMF.toMeasure ex2Dist ex2Subsource D₁ ∧
    optRD ex2PMF.toMeasure ex2Dist ex2Subsource D₁ <
      ctcRD ex2PMF.toMeasure ex2Dist ex2Subsource ex2Cls D₁ ∧
    ctcRD ex2PMF.toMeasure ex2Dist ex2Subsource ex2Cls D₁ =
      labelRD ex2PMF.toMeasure ex2Dist ex2Subsource ex2Cls D₁ + 1 ∧
    ctcRD ex2PMF.toMeasure ex2Dist ex2Subsource ex2Cls D₂ =
      optRD ex2PMF.toMeasure (augDistortion ex2Dist ex2Cls) (augSubsource ex2Subsource)
        (augLevel D₂) ∧
    optRD ex2PMF.toMeasure ex2Dist ex2Subsource D₂ ≤
      optRD ex2PMF.toMeasure ex2Dist ex2Subsource D₁ ∧
    optRD ex2PMF.toMeasure ex2Dist ex2Subsource
        (fun l ↦ (1 / 2 : ℝ) * D₁ l + (1 / 2) * D₂ l) ≤
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) * optRD ex2PMF.toMeasure ex2Dist ex2Subsource D₁ +
        ((1 / 2 : ℝ≥0) : ℝ≥0∞) * optRD ex2PMF.toMeasure ex2Dist ex2Subsource D₂ := by
  have hsep := ex2_strict_separation (δ := 1 / 4) (by norm_num) (by norm_num)
  refine ⟨hsep.1, hsep.2,
    by rw [ctcRD_eq_labelRD_add_entropy _ _ _ (measurable_of_finite_domain ex2Cls),
        ex2_labelEntropy],
    ctcRD_eq_aug_optRD ex2PMF.toMeasure ex2Dist ex2Subsource
      (measurable_of_finite_domain ex2Cls) (fun _ ↦ 1 / 2),
    optRD_antitone ex2PMF.toMeasure ex2Dist ex2Subsource (fun _ ↦ by norm_num), ?_⟩
  simpa using optRD_convex (a := (1 / 2 : ℝ≥0)) (b := (1 / 2 : ℝ≥0)) (by norm_num)
    ex2PMF.toMeasure ex2Dist ex2Subsource (fun _ ↦ 1 / 4) (fun _ ↦ 1 / 2)

/-- Joint non-vacuity witness for effective distortion, shifted distortion, and classical
rate-distortion matching on `ex1PMF` at `ex1OptChannel` and `ex1OptDistLevel`. -/
theorem nonvacuity_cor2_cor3_cor7 :
    let P := (sideInfoJointPMF ex1PMF ex1OptChannel).toMeasure
    IsAdmissibleRV ex1PMF.toMeasure ex1Dist ex1Subsource ex1OptDistLevel
      (fun t ↦ t.1) (fun t ↦ t.2.1) (fun t ↦ t.2.2) P ∧
    (∀ l ∈ activeCriteria ex1PMF.toMeasure ex1Subsource,
      (∫ t, effectiveDistortion ex1PMF.toMeasure ex1Dist ex1Subsource l t.2.1 t.2.2 ∂P) =
        ∫ t, ex1Dist l t.2.1 t.2.2 ∂(P[|(fun t : Fin 2 × Fin 2 × Fin 2 ↦ t.1) ⁻¹'
          ex1Subsource l])) ∧
    (∀ l : Fin 2, (∫ t, shiftedDistortion ex1Dist ex1Subsource ex1OptDistLevel
        l t.1 t.2.1 t.2.2 ∂P) ≤ ex1OptDistLevel l) ∧
    optRD ex1PMF.toMeasure ex1Dist ex1Subsource ex1OptDistLevel =
      classicalRD Prod.snd ex1PMF.toMeasure hammingDist (1 / 4) := by
  have hadm := (isFeasibleChannel_iff_isAdmissibleRV_canonical ex1PMF ex1Dist ex1Subsource
    ex1OptDistLevel ex1OptChannel).mp ex1OptChannel_feasible
  have hsh := (isAdmissibleRV_iff_shiftedDistortion ex1PMF.toMeasure ex1Dist
    (fun _ ↦ measurable_of_finite_domain _) ex1Subsource ex1OptDistLevel
    (fun t ↦ t.1) (fun t ↦ t.2.1) (fun t ↦ t.2.2)
    (sideInfoJointPMF ex1PMF ex1OptChannel).toMeasure).mp hadm
  refine ⟨hadm, fun l hl ↦ integral_effectiveDistortion_eq_cond ex1PMF.toMeasure ex1Dist
    ex1Subsource hadm.1 hadm.2.1 hadm.2.2.1 hadm.2.2.2.1 hadm.2.2.2.2.1 hl
    (measurable_of_finite_domain _) (ex1Dist_nonneg l),
    fun l ↦ (hsh.2.2.2.2.2 l).2, ex1_optRD_at_optDistLevel⟩

/-- Joint non-vacuity witness for both parts of the perfect-classification decomposition on
`ex2PMF` and its single-criterion restriction. -/
theorem nonvacuity_thm5_part1_and_part2 (D₂ : Fin 2 → ℝ) (D₁ : Fin 1 → ℝ) :
    (activeCriteria ex2PMF.toMeasure ex2Subsource).card = 2 ∧
    labelRD ex2PMF.toMeasure ex2Dist ex2Subsource ex2Cls D₂ =
      ∑ l ∈ activeCriteria ex2PMF.toMeasure ex2Subsource,
        ENNReal.ofReal (subsourceProb ex2PMF.toMeasure (ex2Subsource l)) *
          classicalRD id (condSubsourceXPMF ex2PMF (ex2Subsource l)).toMeasure
            (ex2Dist l) (D₂ l) ∧
    (activeCriteria ex2PMF.toMeasure (fun _ : Fin 1 ↦ ex2Subsource 0)).card = 1 ∧
    labelRD ex2PMF.toMeasure (fun _ : Fin 1 ↦ hammingDist)
        (fun _ : Fin 1 ↦ ex2Subsource 0) ex2Cls D₁ =
      optRD ex2PMF.toMeasure (fun _ : Fin 1 ↦ hammingDist)
        (fun _ : Fin 1 ↦ ex2Subsource 0) D₁ := by
  have hcard1 : (activeCriteria ex2PMF.toMeasure (fun _ : Fin 1 ↦ ex2Subsource 0)).card = 1 := by
    have : activeCriteria ex2PMF.toMeasure (fun _ : Fin 1 ↦ ex2Subsource 0) = Finset.univ := by
      ext l; fin_cases l; simp [mem_activeCriteria_iff, ex2_subsourceProb]
    rw [this, Finset.card_univ, Fintype.card_fin]
  refine ⟨by rw [ex2_activeCriteria, Finset.card_univ, Fintype.card_fin],
    ex2_labelRD_eq_sum D₂, hcard1,
    labelRD_eq_optRD_of_perfect_classification_unique_inj ex2PMF.toMeasure
      (fun _ : Fin 1 ↦ hammingDist) (fun _ : Fin 1 ↦ ex2Subsource 0)
      (measurable_of_finite_domain ex2Cls) (fun _ ↦ 0)
      (fun l ↦ by fin_cases l; exact ex2_perfect_classification 0) hcard1 D₁⟩

end NonvacuityHamming

end Papers.arxiv_2405_11818

end
