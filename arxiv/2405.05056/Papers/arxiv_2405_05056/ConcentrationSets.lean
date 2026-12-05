module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Khalkhali, Nathan Pagliaroli, Luuk
   S. Verhoeven, "Large N limit of fuzzy geometries coupled to fermions", arXiv:2405.05056,
   https://arxiv.org/abs/2405.05056, DOI: https://doi.org/10.1063/5.0220645. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_05056.EquilibriumExistence
import PaperLib.MeasureTheory.Integral.LogarithmicEnergy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.Compact
import Papers.arxiv_2405_05056.EnsemblePartition
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Concentration Sets `A_{N, η}`: Compactness, Non-Emptiness, and Small-`N` Counterexample

This module establishes closedness, compactness, and eventual non-emptiness of the large-deviation
concentration sets `A_{N, η}` from Section 3.2 of Khalkhali, Pagliaroli, and Verhoeven, *Large N
limit of fuzzy geometries coupled to fermions* (`arXiv:2405.05056`), together with a genuine
multi-trace counterexample showing `A_{2, 1}` can be empty at small `N`, all under standard Lean
axioms.

## Main declarations

* `isClosed_aSet`, `isCompact_aSet`: closedness and compactness of `A_{N, η}` in `ℝ^N`.
* `tendsto_integral_symmAvg_of_compl_Icc_eq_zero`, `eventually_nonempty_aSet`: convergence of
  `symmAvg` expectations under compactly supported product measures and eventual non-emptiness of
  `A_{N, η}` for every `η > 0`.
* `erratum_aSet_empty_small_N`: genuine-carrier counterexample (`β = 2, k = 2, N = 2, η = 1`)
  showing `aSet` can be empty for small `N` due to diagonal `symmAvg` terms.

## Source correspondence

* Equation `eq:def_of_A` and Lemma following it (`main.tex`,
  lines 613–638).

## Formalization notes

* Small-`N` non-emptiness of `A_{N, η}` (`erratum_aSet_empty_small_N`); see
  `Papers/arxiv-2405.05056/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_05056

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

section ConcentrationSets

private theorem pi_compl_Icc_eq_zero {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {R : ℝ} (hR : μ (Set.Icc (-R) R)ᶜ = 0) :
    (Measure.pi fun _ : Fin n ↦ μ) (Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-R) R)ᶜ = 0 := by
  refine measure_mono_null (fun x hx ↦ ?_) (measure_iUnion_null fun i ↦
    ((measurePreserving_eval (fun _ : Fin n ↦ μ) i).measure_preimage
      measurableSet_Icc.compl.nullMeasurableSet).trans hR)
  simp only [Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hx
  exact Set.mem_iUnion.mpr hx

/-- Continuous functions on `Fin n → ℝ` are integrable with respect to `μ^{⊗ n}` whenever `μ`
assigns zero mass outside a symmetric compact interval `[-R, R]`. -/
theorem integrable_pi_of_compl_Icc {n : ℕ} {F : (Fin n → ℝ) → ℝ} (hF : Continuous F)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {R : ℝ} (hR : μ (Set.Icc (-R) R)ᶜ = 0) :
    Integrable F (Measure.pi fun _ : Fin n ↦ μ) := by
  obtain ⟨C, hC⟩ := (isCompact_univ_pi fun _ : Fin n ↦ isCompact_Icc).exists_bound_of_continuousOn
    (s := Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-R) R) hF.continuousOn
  have hae : ∀ᵐ x : Fin n → ℝ ∂(Measure.pi fun _ : Fin n ↦ μ),
      x ∈ Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-R) R :=
    mem_ae_iff.mpr (pi_compl_Icc_eq_zero μ hR)
  exact Integrable.mono' (integrable_const C) hF.aestronglyMeasurable (hae.mono fun x hx ↦ hC x hx)

/-- Exact cardinalities of injective and non-injective maps `Fin k → Fin N`. -/
theorem card_filter_injective_fin (k N : ℕ) [DecidablePred (Function.Injective :
    (Fin k → Fin N) → Prop)] :
    (Finset.univ.filter (Function.Injective : (Fin k → Fin N) → Prop)).card =
      Nat.descFactorial N k ∧
    (Finset.univ \ Finset.univ.filter (Function.Injective : (Fin k → Fin N) → Prop)).card =
      N ^ k - Nat.descFactorial N k ∧
    Nat.descFactorial N k ≤ N ^ k := by
  let Sinj := Finset.univ.filter (Function.Injective : (Fin k → Fin N) → Prop)
  have h1 : Sinj.card = Nat.descFactorial N k := by
    rw [show Sinj.card = Fintype.card (Fin k ↪ Fin N) from
      Finset.card_bij (fun ι hι ↦ ⟨ι, (Finset.mem_filter.mp hι).2⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ funext (DFunLike.congr_fun h))
        fun e _ ↦ ⟨⇑e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.injective⟩, rfl⟩,
      Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  have h2 : (Finset.univ \ Sinj).card = N ^ k - Nat.descFactorial N k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]; simp [h1]
  exact ⟨h1, h2, h1 ▸ Sinj.card_le_univ.trans_eq (by simp)⟩

/-- Every concentration set `A_{N, η}` is closed in `ℝ^N`. -/
theorem isClosed_aSet {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) (E η : ℝ) (N : ℕ) :
    IsClosed (aSet β k U E η N) := by
  by_cases hN2 : N < 2
  · have hset : aSet β k U E η N =
        {x : Fin N → ℝ | symmAvg k N U x - permAvg 2 N (uVdm β) x ≤ E + η} := by
      ext x; simp only [mem_aSet_iff]; exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨fun _ _ _ ↦ by omega, hx⟩⟩
    rw [hset, show permAvg 2 N (uVdm β) = fun _ ↦ 0 by ext x; exact permAvg_of_lt hN2 _ _]
    exact isClosed_le ((continuous_symmAvg h.continuous_U).sub continuous_const) continuous_const
  · push Not at hN2
    let F : (Fin N → ℝ) → ℝ≥0∞ := fun x ↦
      (energyIntegrand β N (symmAvg k N U) x - ((E + η : ℝ) : EReal)).toENNReal
    have hset : aSet β k U E η N = F ⁻¹' Set.Iic 0 := by
      ext x; simp only [Set.mem_preimage, Set.mem_Iic, nonpos_iff_eq_zero]
      by_cases hx : x ∈ diagonalPairSet N
      · rcases mem_diagonalPairSet_iff.mp hx with ⟨i, j, hij, heq⟩
        have hF_top : F x = ⊤ := by
          dsimp [F]; rw [energyIntegrand_of_mem_diagonal hN2 _ hx, sub_eq_add_neg,
            EReal.top_add_of_ne_bot (by simp), EReal.toENNReal_top]
        rw [mem_aSet_iff, hF_top]
        exact ⟨fun h1 ↦ absurd (h1.1 i j hij heq) False.elim,
          fun h1 ↦ absurd h1 ENNReal.top_ne_zero⟩
      · have hF_eq : F x = ENNReal.ofReal (symmAvg k N U x - permAvg 2 N (uVdm β) x - (E + η)) := by
          change (energyIntegrand β N (symmAvg k N U) x - ((E + η : ℝ) : EReal)).toENNReal = _
          rw [energyIntegrand_of_not_mem_diagonal _ hx, ← EReal.coe_sub,
            EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
        rw [mem_aSet_iff, hF_eq, ENNReal.ofReal_eq_zero, sub_nonpos]
        exact ⟨fun h1 ↦ h1.2,
          fun h1 ↦ ⟨fun i j hij heq ↦ hx (mem_diagonalPairSet_iff.mpr ⟨i, j, hij, heq⟩), h1⟩⟩
    rw [hset]
    exact (lowerSemicontinuous_shiftedEnergyIntegrand h.β_pos hN2
      (continuous_symmAvg h.continuous_U) (E + η)).isClosed_preimage 0

/-- Every concentration set `A_{N, η}` is compact in `ℝ^N`. -/
theorem isCompact_aSet {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) (E η : ℝ) (N : ℕ) :
    IsCompact (aSet β k U E η N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · exact IsCompact.of_isClosed_subset isCompact_univ (isClosed_aSet h E η 0) (Set.subset_univ _)
  · by_cases hN2 : N < 2
    · obtain rfl : N = 1 := by omega
      obtain ⟨R, _, hR⟩ := exists_Icc_of_tendsto_cocompact (Filter.tendsto_atTop_mono
        (fun t ↦ by linarith [Real.log_nonneg (by linarith [sq_nonneg t] : (1 : ℝ) ≤ 1 + t ^ 2)])
        (tendsto_u_sub_one_log h)) (E + η + 1)
      refine (isCompact_univ_pi fun _ : Fin 1 ↦ isCompact_Icc (a := -R) (b := R)).of_isClosed_subset
        (isClosed_aSet h E η 1) fun x hx i _ ↦ ?_
      rw [Fin.eq_zero i]
      have hle := (mem_aSet_iff.mp hx).2
      rw [permAvg_of_lt (by norm_num : 1 < 2), sub_zero] at hle
      have h1 := symmAvg_ge_avg_u h le_rfl x
      simp only [Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one] at h1
      by_contra hxR; linarith [hR (x 0) hxR]
    · push Not at hN2
      obtain ⟨b, hb⟩ := exists_lower_bound_sub_log h.β_pos.le h.continuous_u h.tendsto_u_sub_log
      let w : ℝ → ℝ := fun t ↦ h.u t - (β / 2) * Real.log (1 + t ^ 2) - b
      have hw_nn : ∀ t : ℝ, 0 ≤ w t := fun t ↦ sub_nonneg.mpr (hb t)
      have htend : Tendsto w (cocompact ℝ) atTop :=
        (Filter.tendsto_atTop_mono (fun t ↦ by
          nlinarith [Real.log_nonneg (by linarith [sq_nonneg t] : (1 : ℝ) ≤ 1 + t ^ 2),
            le_max_left β 2]) h.tendsto_u_sub_log).atTop_add tendsto_const_nhds
      obtain ⟨R, _, hR⟩ := exists_Icc_of_tendsto_cocompact htend
        (max 0 ((N : ℝ) * (E + η - b)) + 1)
      refine (isCompact_univ_pi fun _ : Fin N ↦ isCompact_Icc (a := -R) (b := R)).of_isClosed_subset
        (isClosed_aSet h E η N) fun x hx i _ ↦ ?_
      have hx_off := aSet_subset_compl_diagonalPairSet β k U E η N hx
      have havg : (N : ℝ)⁻¹ * ∑ j : Fin N, (h.u (x j) - (β / 2) * Real.log (1 + x j ^ 2)) ≤
          E + η := by
        have := sub_le_sub (symmAvg_ge_avg_u h (by omega) x)
          (permAvg_uVdm_le_avg_log h.β_pos.le hN2 hx_off)
        rw [← mul_sub, ← Finset.sum_sub_distrib] at this
        exact this.trans (mem_aSet_iff.mp hx).2
      have hmul := mul_le_mul_of_nonneg_left havg (Nat.cast_nonneg N)
      rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul] at hmul
      have hsub : ∑ j : Fin N, w (x j) =
          ∑ j : Fin N, (h.u (x j) - (β / 2) * Real.log (1 + x j ^ 2)) - (N : ℝ) * b := by
        dsimp [w]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hwi_le : w (x i) ≤ max 0 ((N : ℝ) * (E + η - b)) :=
        ((Finset.single_le_sum (fun j _ ↦ hw_nn (x j)) (Finset.mem_univ i)).trans
          (by linarith)).trans (le_max_right _ _)
      by_contra hxi; linarith [hR (x i) hxi]

/-- Asymptotic ratio `N.descFactorial k / N ^ k → 1` as `N → ∞` for fixed `k : ℕ`. -/
theorem tendsto_descFactorial_div_pow_one :
    ∀ k : ℕ, Tendsto (fun N : ℕ ↦ (Nat.descFactorial N k : ℝ) / (N : ℝ) ^ k) atTop (𝓝 1)
  | 0 => by simp
  | k + 1 => by
      have hinv : Tendsto (fun N : ℕ ↦ (k : ℝ) * (N : ℝ)⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (k : ℝ))).mul
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      have h1 : Tendsto (fun N : ℕ ↦ ((N : ℝ) - (k : ℝ)) / (N : ℝ)) atTop (𝓝 1) := by
        have h1' := (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
        rw [sub_zero] at h1'; refine h1'.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with N hN
        have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
        field_simp [hN0]
      have hmul := (tendsto_descFactorial_div_pow_one k).mul h1
      rw [mul_one] at hmul; refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop k] with N hNk
      rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hNk, pow_succ]; ring

/-- Expectation of `symmAvg k N U` under `μ^{⊗ N}` converges to `∫ U dμ^{⊗ k}` whenever `μ`
is supported on `[-R, R]` and `U` is continuous. -/
theorem tendsto_integral_symmAvg_of_compl_Icc_eq_zero {k : ℕ}
    {U : (Fin k → ℝ) → ℝ} (hU : Continuous U) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {R : ℝ} (hR : μ (Set.Icc (-R) R)ᶜ = 0) :
    Tendsto (fun N : ℕ ↦ ∫ x : Fin N → ℝ, symmAvg k N U x ∂(Measure.pi fun _ : Fin N ↦ μ))
      atTop (𝓝 (∫ y : Fin k → ℝ, U y ∂(Measure.pi fun _ : Fin k ↦ μ))) := by
  obtain ⟨M, hM⟩ := (isCompact_univ_pi fun _ : Fin k ↦ isCompact_Icc).exists_bound_of_continuousOn
    (s := Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (-R) R) hU.continuousOn
  let M₀ : ℝ := max 0 M
  let I_U : ℝ := ∫ y : Fin k → ℝ, U y ∂(Measure.pi fun _ : Fin k ↦ μ)
  have hae_k : ∀ᵐ y : Fin k → ℝ ∂(Measure.pi fun _ : Fin k ↦ μ),
      y ∈ Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (-R) R :=
    mem_ae_iff.mpr (pi_compl_Icc_eq_zero μ hR)
  have hIU_le : |I_U| ≤ M₀ := by
    rw [← Real.norm_eq_abs]
    simpa only [I_U, probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
      (hae_k.mono fun y hy ↦ (hM y hy).trans (le_max_right 0 M))
  have herr : Tendsto (fun N : ℕ ↦ (1 - (Nat.descFactorial N k : ℝ) / (N : ℝ) ^ k) * (2 * M₀))
      atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_descFactorial_div_pow_one k)).mul
      (tendsto_const_nhds (x := 2 * M₀))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ herr
  filter_upwards [eventually_ge_atTop (max k 1)] with N hN
  have hN1 : 1 ≤ N := (le_max_right k 1).trans hN
  let μN : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ μ
  have hae_N : ∀ᵐ x : Fin N → ℝ ∂μN,
      x ∈ Set.pi Set.univ fun _ : Fin N ↦ Set.Icc (-R) R :=
    mem_ae_iff.mpr (pi_compl_Icc_eq_zero μ hR)
  have hterm_int : ∀ ι : Fin k → Fin N, Integrable (fun x : Fin N → ℝ ↦ U (x ∘ ι)) μN := fun ι ↦
    integrable_pi_of_compl_Icc (hU.comp (continuous_pi fun i ↦ continuous_apply (ι i))) μ hR
  have hterm_le : ∀ ι : Fin k → Fin N, |∫ x : Fin N → ℝ, U (x ∘ ι) ∂μN| ≤ M₀ := fun ι ↦ by
    rw [← Real.norm_eq_abs]
    simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
      (hae_N.mono fun x hx ↦ (hM (x ∘ ι) fun i _ ↦ hx (ι i) trivial).trans (le_max_right 0 M))
  have hinj_eq : ∀ ι : Fin k → Fin N, Function.Injective ι →
      ∫ x : Fin N → ℝ, U (x ∘ ι) ∂μN = I_U := fun ι hι ↦ by
    have hmp := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin N ↦ μ) ⟨ι, hι⟩
    dsimp only [μN, I_U]
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact hU.aestronglyMeasurable)]; rfl
  have hsymm_int : ∫ x : Fin N → ℝ, symmAvg k N U x ∂μN =
      ((N : ℝ) ^ k)⁻¹ * ∑ ι : Fin k → Fin N, ∫ x : Fin N → ℝ, U (x ∘ ι) ∂μN := by
    rw [show symmAvg k N U = fun x : Fin N → ℝ ↦ ((N : ℝ) ^ k)⁻¹ * ∑ ι : Fin k → Fin N, U (x ∘ ι)
      by ext x; exact symmAvg_apply k N U x, integral_const_mul, integral_finsetSum _
      fun ι _ ↦ hterm_int ι]
  have hNk_pos : 0 < (N : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr (by omega)) k
  change ‖(∫ x : Fin N → ℝ, symmAvg k N U x ∂μN) - I_U‖ ≤ _
  rw [hsymm_int, Real.norm_eq_abs]
  conv_lhs => rw [show I_U = ((N : ℝ) ^ k)⁻¹ * ∑ _ : Fin k → Fin N, I_U by
    simp [nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hNk_pos.ne']]
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hNk_pos)]
  classical
  rcases card_filter_injective_fin k N with ⟨_, hcard_compl, hdesc_le⟩
  let Sinj : Finset (Fin k → Fin N) := Finset.univ.filter Function.Injective
  have hsum_abs : |∑ ι : Fin k → Fin N, ((∫ x, U (x ∘ ι) ∂μN) - I_U)| ≤
      ((N ^ k - Nat.descFactorial N k : ℕ) : ℝ) * (2 * M₀) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ Sinj),
      Finset.sum_eq_zero (fun ι hι ↦ sub_eq_zero.mpr (hinj_eq ι (Finset.mem_filter.mp hι).2)),
      add_zero]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ 2 * M₀)
      fun ι _ ↦ (abs_sub _ _).trans (by linarith [hterm_le ι, hIU_le])).trans_eq
      (by rw [Finset.sum_const, hcard_compl, nsmul_eq_mul]))
  calc ((N : ℝ) ^ k)⁻¹ * |∑ ι : Fin k → Fin N, ((∫ x, U (x ∘ ι) ∂μN) - I_U)|
      ≤ ((N : ℝ) ^ k)⁻¹ * (((N ^ k - Nat.descFactorial N k : ℕ) : ℝ) * (2 * M₀)) :=
        mul_le_mul_of_nonneg_left hsum_abs (by positivity)
    _ = (1 - (Nat.descFactorial N k : ℝ) / (N : ℝ) ^ k) * (2 * M₀) := by
        rw [Nat.cast_sub hdesc_le, Nat.cast_pow]; field_simp [hNk_pos.ne']

/-- For every `η > 0`, the concentration sets `A_{N, η}` are non-empty for all sufficiently large
`N`. -/
theorem eventually_nonempty_aSet {β : ℝ} {k : ℕ} {U : (Fin k → ℝ) → ℝ}
    (h : MultiTraceInteractionAssumptions β k U) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N in atTop, (aSet β k U (minEnergy β k U).toReal η N).Nonempty := by
  let μ_E := equilibriumMeasure h
  let E := (minEnergy β k U).toReal
  obtain ⟨R, _, hR⟩ := exists_compl_Icc_eq_zero_equilibriumMeasure h
  have hdiag_pair := equilibriumMeasure_prod_diag_eq_zero h
  have hlog_int := integrable_log_abs_sub_equilibriumMeasure h
  have hE_eq : E = ∫ y : Fin k → ℝ, U y ∂(Measure.pi fun _ : Fin k ↦ (μ_E : Measure ℝ)) -
      (β / 2) * ∫ p : ℝ × ℝ, Real.log |p.1 - p.2|
        ∂((μ_E : Measure ℝ).prod (μ_E : Measure ℝ)) := by
    have h1 : (E : EReal) = multiTraceEnergy β k U μ_E :=
      (coe_toReal_minEnergy h).trans (multiTraceEnergy_equilibriumMeasure h).symm
    rw [multiTraceEnergy_eq_integral μ_E (Or.inr (equilibriumMeasure_pi_diagonalPairSet_eq_zero h))
      (integrable_U_equilibriumMeasure h)
      (integrable_permAvg_uVdm_of_log_abs β h.k_ge_two _ hdiag_pair hlog_int),
      integral_permAvg_uVdm β h.k_ge_two _ hdiag_pair hlog_int] at h1
    exact EReal.coe_eq_coe_iff.mp h1
  have htend_U := tendsto_integral_symmAvg_of_compl_Icc_eq_zero h.continuous_U (μ_E : Measure ℝ) hR
  filter_upwards [eventually_ge_atTop 2, htend_U.eventually (gt_mem_nhds (by linarith :
    ∫ y : Fin k → ℝ, U y ∂(Measure.pi fun _ : Fin k ↦ (μ_E : Measure ℝ)) <
      ∫ y : Fin k → ℝ, U y ∂(Measure.pi fun _ : Fin k ↦ (μ_E : Measure ℝ)) + η))] with N hN2 hUN
  let μN : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ (μ_E : Measure ℝ)
  have hdiagN : μN (diagonalPairSet N) = 0 :=
    (pi_diagonalPairSet_eq_zero_iff hN2 (μ_E : Measure ℝ)).mpr hdiag_pair
  have hsymm_int := integrable_pi_of_compl_Icc (continuous_symmAvg h.continuous_U)
    (μ_E : Measure ℝ) hR (n := N)
  have hvdmN_int := integrable_permAvg_uVdm_of_log_abs β hN2 (μ_E : Measure ℝ) hdiag_pair hlog_int
  have hint_lt : ∫ x : Fin N → ℝ, (symmAvg k N U x - permAvg 2 N (uVdm β) x) ∂μN < E + η := by
    rw [integral_sub hsymm_int hvdmN_int,
      integral_permAvg_uVdm β hN2 (μ_E : Measure ℝ) hdiag_pair hlog_int, hE_eq]
    linarith
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hae_gt : ∀ᵐ x ∂μN, E + η ≤ symmAvg k N U x - permAvg 2 N (uVdm β) x := by
    filter_upwards [compl_mem_ae_iff.mpr hdiagN] with x hx
    by_contra hle; push Not at hle
    have hmem : x ∈ aSet β k U E η N := mem_aSet_iff.mpr
      ⟨fun i j hij heq ↦ hx (mem_diagonalPairSet_iff.mpr ⟨i, j, hij, heq⟩), hle.le⟩
    rw [hemp] at hmem; exact hmem
  linarith [show E + η ≤ ∫ x : Fin N → ℝ, (symmAvg k N U x - permAvg 2 N (uVdm β) x) ∂μN by
    simpa using integral_mono_ae (integrable_const (E + η)) (hsymm_int.sub hvdmN_int) hae_gt]

/-- Lebesgue probability measure restricted to `[0, 1]`. -/
def unitIntervalMeas : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

/-- `unitIntervalMeas` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_unitIntervalMeas : IsProbabilityMeasure unitIntervalMeas :=
  ⟨by simp [unitIntervalMeas, Real.volume_Icc]⟩

/-- `unitIntervalMeas` assigns zero measure to `[0, 1]ᶜ`. -/
theorem unitIntervalMeas_compl_Icc : unitIntervalMeas (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  rw [unitIntervalMeas, Measure.restrict_apply measurableSet_Icc.compl,
    Set.compl_inter_self, measure_empty]

/-- `unitIntervalMeas` is dominated by Lebesgue `volume`. -/
theorem unitIntervalMeas_le_volume : unitIntervalMeas ≤ volume :=
  Measure.restrict_le_self

/-- Almost every point under `unitIntervalMeas` lies in `[0, 1]`. -/
theorem ae_mem_Icc_unitIntervalMeas : ∀ᵐ s ∂unitIntervalMeas, s ∈ Set.Icc (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Icc

/-- Any measure dominated by `c • volume` assigns zero mass to the diagonal of `ℝ × ℝ`. -/
theorem prod_diag_eq_zero_of_le_smul_volume {ν : Measure ℝ} [SFinite ν] {c : ℝ≥0∞}
    (hν : ν ≤ c • volume) : (ν.prod ν) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
  have hd : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  rw [Measure.prod_apply_symm hd]
  refine (lintegral_eq_zero_iff' (measurable_measure_prodMk_right hd).aemeasurable).mpr
    (Eventually.of_forall fun y ↦ ?_)
  have hpre : (fun t : ℝ ↦ (t, y)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {y} := by ext t; simp
  dsimp only; rw [hpre]; exact nonpos_iff_eq_zero.mp ((hν {y}).trans_eq (by simp))

private theorem probMix_assoc_comb (μ ν : ProbabilityMeasure ℝ) {s₁ s₂ b : ℝ}
    (hs₁ : s₁ ∈ Set.Icc (0 : ℝ) 1) (hs₂ : s₂ ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    (probMix μ ν ((1 - b) * s₁ + b * s₂) : Measure ℝ) =
      ENNReal.ofReal (1 - b) • (probMix μ ν s₁ : Measure ℝ) +
        ENNReal.ofReal b • (probMix μ ν s₂ : Measure ℝ) := by
  have hcomb : (1 - b) * s₁ + b * s₂ ∈ Set.Icc (0 : ℝ) 1 :=
    (convex_Icc 0 1) hs₁ hs₂ (sub_nonneg.mpr hb.2) hb.1 (by ring)
  rw [probMix_toMeasure_of_mem μ ν hcomb, probMix_toMeasure_of_mem μ ν hs₁,
    probMix_toMeasure_of_mem μ ν hs₂]
  simp only [smul_add, smul_smul]
  rw [add_add_add_comm, ← add_smul, ← add_smul,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hb.2), ← ENNReal.ofReal_mul (sub_nonneg.mpr hb.2),
    ← ENNReal.ofReal_mul hb.1, ← ENNReal.ofReal_mul hb.1,
    ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hb.2) (sub_nonneg.mpr hs₁.2))
      (mul_nonneg hb.1 (sub_nonneg.mpr hs₂.2)),
    ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hb.2) hs₁.1) (mul_nonneg hb.1 hs₂.1)]
  congr 3; ring

private theorem neg_mul_log_le_one_sub {u : ℝ} (hu0 : 0 ≤ u) : -u * Real.log u ≤ 1 - u := by
  rcases eq_or_lt_of_le hu0 with rfl | hpos
  · simp
  · have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at h1
    have hm := mul_le_mul_of_nonneg_left h1 hu0
    rwa [mul_sub, mul_inv_cancel₀ hpos.ne', mul_one, mul_neg, ← neg_mul] at hm

/-- Genuine-carrier counterexample (`β = 2, k = 2, N = 2, η = 1`): because `symmAvg 2 2 U` weights
the diagonal evaluations `U(x_0, x_0)` and `U(x_1, x_1)` by `1 / 4` each, `aSet 2 2 U E 1 2` can be
empty at small `N` even under `MultiTraceInteractionAssumptions 2 2 U`. -/
theorem erratum_aSet_empty_small_N :
    let δ : ℝ := Real.exp (-10)
    let U : (Fin 2 → ℝ) → ℝ := fun x ↦
      12 * Real.log (1 + (x 0) ^ 2) + 12 * Real.log (1 + (x 1) ^ 2) -
        10 * Real.log (δ ^ 2 + (x 0 - x 1) ^ 2)
    Nonempty (MultiTraceInteractionAssumptions 2 2 U) ∧
      aSet 2 2 U (minEnergy 2 2 U).toReal 1 2 = ∅ := by
  intro δ U
  let _ := isProbabilityMeasure_unitIntervalMeas
  have hδ_ne : δ ≠ 0 := (Real.exp_pos _).ne'
  have hδ_sq_le : δ ^ 2 ≤ 1 := by
    nlinarith [(Real.exp_pos (-10 : ℝ)).le, Real.exp_le_one_iff.mpr (by norm_num : (-10 : ℝ) ≤ 0)]
  let u : ℝ → ℝ := fun t ↦ 2 * Real.log (1 + t ^ 2) - 10 * Real.log 2
  have hu_le : ∀ x : Fin 2 → ℝ,
      2 * Real.log (1 + (x 0) ^ 2) + 2 * Real.log (1 + (x 1) ^ 2) - 10 * Real.log 2 ≤ U x := by
    intro x
    have hlog := Real.log_le_log (by positivity)
      ((add_le_add hδ_sq_le (le_rfl : (x 0 - x 1) ^ 2 ≤ _)).trans
        (MeasureTheory.one_add_sq_sub_le_two_mul_one_add_sq _ _))
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity)] at hlog
    dsimp [U]; linarith
  have hU_cont : Continuous U := by
    dsimp [U]
    have h1 : Continuous fun x : Fin 2 → ℝ ↦ Real.log (1 + (x 0) ^ 2) :=
      Continuous.log (by fun_prop) fun _ ↦ by positivity
    have h2 : Continuous fun x : Fin 2 → ℝ ↦ Real.log (1 + (x 1) ^ 2) :=
      Continuous.log (by fun_prop) fun _ ↦ by positivity
    have h3 : Continuous fun x : Fin 2 → ℝ ↦ Real.log (δ ^ 2 + (x 0 - x 1) ^ 2) :=
      Continuous.log (by fun_prop) fun _ ↦ by positivity
    fun_prop
  have hassump : MultiTraceInteractionAssumptions 2 2 U := by
    refine MultiTraceInteractionAssumptions.mkOfZero (by norm_num) le_rfl hU_cont
      (fun σ x ↦ ?_) u (Continuous.sub (continuous_const.mul
        (Continuous.log (by fun_prop) fun _ ↦ by positivity)) continuous_const)
      (fun x ↦ ?_) ?_ Set.univ (fun _ _ ↦ trivial) (fun μ _ ν _ _ _ hU_int ↦ ?_)
    · dsimp [U]
      rcases (by omega : σ 0 = 0 ∨ σ 0 = 1) with h0 | h0 <;>
        rcases (by omega : σ 1 = 0 ∨ σ 1 = 1) with h1 | h1
      · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
      · simp [h0, h1]
      · simp only [h0, h1, sub_sq_comm]; ring
      · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
    · dsimp [u]; linarith [hu_le x, Real.log_nonneg (by linarith [sq_nonneg (x 1)] :
        (1 : ℝ) ≤ 1 + (x 1) ^ 2)]
    · rw [show max (2 : ℝ) 2 / 2 = 1 by norm_num,
        show (fun t : ℝ ↦ u t - 1 * Real.log (1 + t ^ 2)) =
          fun t : ℝ ↦ Real.log (1 + t ^ 2) - 10 * Real.log 2 by ext t; dsimp [u]; ring,
        cocompact_eq_atBot_atTop, tendsto_sup]
      have hsq : Tendsto (fun t : ℝ ↦ 1 + t ^ 2) atTop atTop :=
        tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop (by norm_num))
      exact ⟨(Real.tendsto_log_atTop.comp ((hsq.comp tendsto_neg_atBot_atTop).congr
        fun t ↦ by simp)).atTop_add tendsto_const_nhds,
        (Real.tendsto_log_atTop.comp hsq).atTop_add tendsto_const_nhds⟩
    · have hlog_int : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          Integrable (fun z : ℝ ↦ Real.log (1 + z ^ 2)) (probMix μ ν s : Measure ℝ) := by
        intro s hs
        let ρ : Measure ℝ := (probMix μ ν s : Measure ℝ)
        have hdom_int : Integrable (fun x : Fin 2 → ℝ ↦ 2 * Real.log (1 + (x 0) ^ 2))
            (Measure.pi fun _ : Fin 2 ↦ ρ) := by
          refine ((hU_int s hs).add (integrable_const (10 * Real.log 2))).mono'
            (Continuous.aestronglyMeasurable (Continuous.mul continuous_const
              (Continuous.log (by fun_prop) fun _ ↦ by positivity)))
            (Eventually.of_forall fun x ↦ ?_)
          have hl0 := Real.log_nonneg (by linarith [sq_nonneg (x 0)] : (1 : ℝ) ≤ 1 + (x 0) ^ 2)
          have hl1 := Real.log_nonneg (by linarith [sq_nonneg (x 1)] : (1 : ℝ) ≤ 1 + (x 1) ^ 2)
          rw [Real.norm_of_nonneg (by positivity)]; dsimp only [Pi.add_apply]
          linarith [hu_le x, le_abs_self (U x + 10 * Real.log 2)]
        have hmp := measurePreserving_eval (fun _ : Fin 2 ↦ ρ) 0
        have hm : Measurable (fun z : ℝ ↦ 2 * Real.log (1 + z ^ 2)) :=
          measurable_const.mul (Real.measurable_log.comp (by fun_prop))
        have h1 : Integrable (fun z : ℝ ↦ 2 * Real.log (1 + z ^ 2)) ρ := by
          rw [← hmp.map_eq]
          exact (integrable_map_measure hm.stronglyMeasurable.aestronglyMeasurable
            hmp.measurable.aemeasurable).mpr hdom_int
        exact (h1.const_mul (1 / 2)).congr (Eventually.of_forall fun z ↦ by dsimp; ring)
      have heq_int : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          ∫ x : Fin 2 → ℝ, U x ∂(Measure.pi fun _ : Fin 2 ↦ (probMix μ ν s : Measure ℝ)) =
            24 * ∫ z : ℝ, Real.log (1 + z ^ 2) ∂(probMix μ ν s : Measure ℝ) +
              10 * ∫ p : ℝ × ℝ, -Real.log (δ ^ 2 + (p.1 - p.2) ^ 2)
                ∂((probMix μ ν s : Measure ℝ).prod (probMix μ ν s : Measure ℝ)) := by
        intro s hs
        let ρ : Measure ℝ := (probMix μ ν s : Measure ℝ)
        have hl := hlog_int s hs
        have hmp01 := TauCeti.measurePreserving_eval_pair (fun _ : Fin 2 ↦ ρ)
          (by decide : (0 : Fin 2) ≠ 1)
        have hi : ∀ j : Fin 2, Integrable (fun x : Fin 2 → ℝ ↦ 12 * Real.log (1 + (x j) ^ 2))
            (Measure.pi fun _ : Fin 2 ↦ ρ) := fun j ↦
          (measurePreserving_eval (fun _ : Fin 2 ↦ ρ) j).integrable_comp_of_integrable
            (hl.const_mul 12)
        have hpair_int := (MeasureTheory.integrable_log_sq_add_pos_prod hl hl hδ_ne).neg.const_mul
          (10 : ℝ)
        have hi2 : Integrable (fun x : Fin 2 → ℝ ↦ -10 * Real.log (δ ^ 2 + (x 0 - x 1) ^ 2))
            (Measure.pi fun _ : Fin 2 ↦ ρ) :=
          (hmp01.integrable_comp_of_integrable hpair_int).congr
            (Eventually.of_forall fun x ↦ by dsimp [Function.comp_def]; ring)
        have hi01 : Integrable (fun x : Fin 2 → ℝ ↦
            12 * Real.log (1 + (x 0) ^ 2) + 12 * Real.log (1 + (x 1) ^ 2))
            (Measure.pi fun _ : Fin 2 ↦ ρ) := (hi 0).add (hi 1)
        have hsplit : ∫ x : Fin 2 → ℝ, U x ∂(Measure.pi fun _ : Fin 2 ↦ ρ) =
            (∫ x : Fin 2 → ℝ, 12 * Real.log (1 + (x 0) ^ 2) ∂(Measure.pi fun _ : Fin 2 ↦ ρ)) +
              (∫ x : Fin 2 → ℝ, 12 * Real.log (1 + (x 1) ^ 2) ∂(Measure.pi fun _ : Fin 2 ↦ ρ)) +
              (∫ x : Fin 2 → ℝ, -10 * Real.log (δ ^ 2 + (x 0 - x 1) ^ 2)
                ∂(Measure.pi fun _ : Fin 2 ↦ ρ)) := by
          rw [← integral_add (hi 0) (hi 1), ← integral_add hi01 hi2]
          exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp [U]; ring)
        have heval_c : ∀ j : Fin 2,
            ∫ x : Fin 2 → ℝ, 12 * Real.log (1 + (x j) ^ 2) ∂(Measure.pi fun _ : Fin 2 ↦ ρ) =
              12 * ∫ z : ℝ, Real.log (1 + z ^ 2) ∂ρ := fun j ↦ by
          have hmpj := measurePreserving_eval (fun _ : Fin 2 ↦ ρ) j
          rw [← integral_const_mul]; conv_rhs => rw [← hmpj.map_eq]
          exact (integral_map hmpj.measurable.aemeasurable
            (by rw [hmpj.map_eq]; exact (hl.const_mul 12).aestronglyMeasurable)).symm
        have heval2 : ∫ x : Fin 2 → ℝ, -10 * Real.log (δ ^ 2 + (x 0 - x 1) ^ 2)
            ∂(Measure.pi fun _ : Fin 2 ↦ ρ) =
            10 * ∫ p : ℝ × ℝ, -Real.log (δ ^ 2 + (p.1 - p.2) ^ 2) ∂(ρ.prod ρ) := by
          rw [← integral_const_mul, ← hmp01.map_eq, integral_map hmp01.measurable.aemeasurable
            (by rw [hmp01.map_eq]; exact hpair_int.aestronglyMeasurable)]
          exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp; ring)
        change ∫ x : Fin 2 → ℝ, U x ∂(Measure.pi fun _ : Fin 2 ↦ ρ) = _
        rw [hsplit, heval_c 0, heval_c 1, heval2]; ring
      refine ⟨convex_Icc 0 1, fun s₁ hs₁ s₂ hs₂ a b _ hb hab ↦ ?_⟩
      have hb_Icc : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
      simp only [smul_eq_mul]; rw [show a = 1 - b by linarith]
      have hcomb_Icc : (1 - b) * s₁ + b * s₂ ∈ Set.Icc (0 : ℝ) 1 :=
        (convex_Icc 0 1) hs₁ hs₂ (sub_nonneg.mpr hb_Icc.2) hb (by ring)
      have hl_μ : Integrable (fun z : ℝ ↦ Real.log (1 + z ^ 2)) (μ : Measure ℝ) := by
        simpa using hlog_int 0 ⟨le_rfl, zero_le_one⟩
      have hl_ν : Integrable (fun z : ℝ ↦ Real.log (1 + z ^ 2)) (ν : Measure ℝ) := by
        simpa using hlog_int 1 ⟨zero_le_one, le_rfl⟩
      rw [heq_int _ hcomb_Icc, heq_int _ hs₁, heq_int _ hs₂,
        integral_probMix_of_mem μ ν hcomb_Icc hl_μ hl_ν,
        integral_probMix_of_mem μ ν hs₁ hl_μ hl_ν, integral_probMix_of_mem μ ν hs₂ hl_μ hl_ν]
      have hconv_pair := MeasureTheory.integral_neg_log_sq_add_pos_convex
        (hlog_int s₁ hs₁) (hlog_int s₂ hs₂) hδ_ne hb_Icc
      rw [← probMix_assoc_comb μ ν hs₁ hs₂ hb_Icc] at hconv_pair
      nlinarith
  refine ⟨⟨hassump⟩, ?_⟩
  ext x; simp only [Set.mem_empty_iff_false, iff_false]; intro hx
  have hle_E := (mem_aSet_iff.mp hx).2
  have hx_off := aSet_subset_compl_diagonalPairSet 2 2 U _ 1 2 hx
  have hlog2_lt : Real.log 2 ≤ 1 :=
    (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith [Real.add_one_le_exp 1])
  have hlow : 90 ≤ symmAvg 2 2 U x - permAvg 2 2 (uVdm 2) x := by
    have hlog_δ : Real.log (δ ^ 2) = -20 := by dsimp [δ]; rw [← Real.exp_nat_mul]; norm_num
    have h00 : U ![x 0, x 0] = 24 * Real.log (1 + (x 0) ^ 2) + 200 := by simp [U, hlog_δ]; ring
    have h11 : U ![x 1, x 1] = 24 * Real.log (1 + (x 1) ^ 2) + 200 := by simp [U, hlog_δ]; ring
    have h01 := hu_le ![x 0, x 1]; have h10 := hu_le ![x 1, x 0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h01 h10
    let e : Fin 2 × Fin 2 ≃ (Fin 2 → Fin 2) :=
      { toFun := fun p k ↦ if k = 0 then p.1 else p.2, invFun := fun ι ↦ (ι 0, ι 1)
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ι ↦ by ext k; fin_cases k <;> rfl }
    have hsum_univ : ∑ ι : Fin 2 → Fin 2, U (x ∘ ι) =
        U ![x 0, x 0] + U ![x 0, x 1] + U ![x 1, x 0] + U ![x 1, x 1] := by
      rw [← e.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp_rw [show ∀ a b : Fin 2, (x ∘ e (a, b)) = ![x a, x b] from fun a b ↦ by
        ext k; fin_cases k <;> rfl]; ring
    have hsymm_eq : symmAvg 2 2 U x =
        (1 / 4 : ℝ) * (U ![x 0, x 0] + U ![x 0, x 1] + U ![x 1, x 0] + U ![x 1, x 1]) := by
      rw [symmAvg_apply, hsum_univ]; norm_num
    have hvdm_le := permAvg_uVdm_le_avg_log (by norm_num : (0 : ℝ) ≤ 2) le_rfl hx_off
    rw [Fin.sum_univ_two] at hvdm_le
    linarith [Real.log_nonneg (by linarith [sq_nonneg (x 0)] : (1 : ℝ) ≤ 1 + (x 0) ^ 2),
      Real.log_nonneg (by linarith [sq_nonneg (x 1)] : (1 : ℝ) ≤ 1 + (x 1) ^ 2)]
  have hE_le : (minEnergy 2 2 U).toReal ≤ 66 := by
    have hw := MeasureTheory.integral_neg_log_unitInterval_witness; dsimp only at hw
    rcases hw with ⟨hprob, _, _, _, _, hμ_logabs, _, _, _⟩
    let μ₀ : ProbabilityMeasure ℝ := ⟨unitIntervalMeas, hprob⟩
    have hdiag_pair : (unitIntervalMeas.prod unitIntervalMeas) {p : ℝ × ℝ | p.1 = p.2} = 0 :=
      prod_diag_eq_zero_of_le_smul_volume (c := 1)
        (by simpa [unitIntervalMeas] using Measure.restrict_le_self)
    have hdiag_pi : Measure.pi (fun _ : Fin 2 ↦ (μ₀ : Measure ℝ)) (diagonalPairSet 2) = 0 :=
      (pi_diagonalPairSet_eq_zero_iff le_rfl unitIntervalMeas).mpr hdiag_pair
    have hIcc : unitIntervalMeas (Set.Icc (-1 : ℝ) 1)ᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr
        (Set.Icc_subset_Icc (by norm_num) le_rfl)) unitIntervalMeas_compl_Icc
    have hU_μ₀ : Integrable U (Measure.pi fun _ : Fin 2 ↦ (μ₀ : Measure ℝ)) :=
      integrable_pi_of_compl_Icc hU_cont unitIntervalMeas hIcc
    have hneg_int : Integrable (fun p : ℝ × ℝ ↦ -Real.log |p.1 - p.2|)
        (unitIntervalMeas.prod unitIntervalMeas) := hμ_logabs.neg
    have hlog_bound :
        ∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(unitIntervalMeas.prod unitIntervalMeas) ≤ 2 := by
      rw [integral_prod _ hneg_int]
      refine (integral_mono_ae hneg_int.integral_prod_left (integrable_const 2)
        ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ ?_)).trans_eq
        (by simp [unitIntervalMeas])
      dsimp only [unitIntervalMeas]
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_congr (g := fun t ↦ -Real.log (s - t))
          (fun t _ ↦ by rw [Real.log_abs]),
        intervalIntegral.integral_comp_sub_left (f := fun u ↦ -Real.log u) s, sub_zero,
        intervalIntegral.integral_neg, integral_log]
      have hs_eq : (s - 1) * Real.log (s - 1) = -(1 - s) * Real.log (1 - s) := by
        rw [show s - 1 = -(1 - s) by ring, Real.log_neg_eq_log, neg_mul]
      linarith [neg_mul_log_le_one_sub hs.1, neg_mul_log_le_one_sub (sub_nonneg.mpr hs.2)]
    have hU_bound :
        ∫ z : Fin 2 → ℝ, U z ∂(Measure.pi fun _ : Fin 2 ↦ unitIntervalMeas) ≤ 64 := by
      have hmp01 := TauCeti.measurePreserving_eval_pair (fun _ : Fin 2 ↦ unitIntervalMeas)
        (by decide : (0 : Fin 2) ≠ 1)
      let g_pair : ℝ × ℝ → ℝ := fun p ↦ 20 * (-Real.log |p.1 - p.2|)
      have hg_int : Integrable g_pair (unitIntervalMeas.prod unitIntervalMeas) :=
        hμ_logabs.neg.const_mul 20
      have hg_pi : Integrable (fun z : Fin 2 → ℝ ↦ g_pair (z 0, z 1))
          (Measure.pi fun _ : Fin 2 ↦ unitIntervalMeas) :=
        hmp01.integrable_comp_of_integrable hg_int
      have hae_z : ∀ᵐ z : Fin 2 → ℝ ∂(Measure.pi fun _ : Fin 2 ↦ unitIntervalMeas),
          z ∈ Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1 :=
        mem_ae_iff.mpr (pi_compl_Icc_eq_zero unitIntervalMeas hIcc)
      have hpt : ∀ᵐ z : Fin 2 → ℝ ∂(Measure.pi fun _ : Fin 2 ↦ unitIntervalMeas),
          U z ≤ 24 + g_pair (z 0, z 1) := by
        filter_upwards [compl_mem_ae_iff.mpr hdiag_pi, hae_z] with z hdiag hz
        have hne : z 0 ≠ z 1 := fun heq ↦
          hdiag (mem_diagonalPairSet_iff.mpr ⟨0, 1, by decide, heq⟩)
        have hsq_le : ∀ j : Fin 2, Real.log (1 + (z j) ^ 2) ≤ 1 := fun j ↦
          (Real.log_le_log (by positivity)
            (by nlinarith [(hz j trivial).1, (hz j trivial).2])).trans hlog2_lt
        have h1 := Real.log_le_log (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
          (le_add_of_nonneg_left (sq_nonneg δ))
        have h2 : Real.log ((z 0 - z 1) ^ 2) = 2 * Real.log |z 0 - z 1| := by
          rw [← sq_abs, Real.log_pow, Nat.cast_ofNat]
        dsimp [U, g_pair]; linarith [hsq_le 0, hsq_le 1]
      refine (integral_mono_ae hU_μ₀ ((integrable_const 24).add hg_pi) hpt).trans ?_
      change (∫ z : Fin 2 → ℝ, (24 + g_pair (z 0, z 1))
          ∂(Measure.pi fun _ : Fin 2 ↦ unitIntervalMeas)) ≤ 64
      rw [integral_add (integrable_const 24) hg_pi, integral_const, probReal_univ, one_smul]
      have hcomp : ∫ z : Fin 2 → ℝ, g_pair (z 0, z 1)
          ∂(Measure.pi fun _ : Fin 2 ↦ unitIntervalMeas) =
          20 * ∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(unitIntervalMeas.prod unitIntervalMeas) := by
        rw [← integral_const_mul]; conv_rhs => rw [← hmp01.map_eq]
        exact (integral_map hmp01.measurable.aemeasurable
          (by rw [hmp01.map_eq]; exact hg_int.aestronglyMeasurable)).symm
      rw [hcomp]; linarith
    have hE_μ₀ : multiTraceEnergy 2 2 U μ₀ ≤ ((66 : ℝ) : EReal) := by
      rw [multiTraceEnergy_eq_integral μ₀ (Or.inr hdiag_pi) hU_μ₀
        (integrable_permAvg_uVdm_of_log_abs 2 le_rfl (μ₀ : Measure ℝ) hdiag_pair hμ_logabs),
        integral_permAvg_uVdm 2 le_rfl (μ₀ : Measure ℝ) hdiag_pair hμ_logabs, EReal.coe_le_coe_iff]
      change (∫ x : Fin 2 → ℝ, U x ∂(Measure.pi fun _ : Fin 2 ↦ unitIntervalMeas)) -
          (2 / 2 : ℝ) * ∫ p : ℝ × ℝ, Real.log |p.1 - p.2|
            ∂(unitIntervalMeas.prod unitIntervalMeas) ≤ 66
      have hneg : -((2 / 2 : ℝ) * ∫ p : ℝ × ℝ, Real.log |p.1 - p.2|
          ∂(unitIntervalMeas.prod unitIntervalMeas)) =
          ∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(unitIntervalMeas.prod unitIntervalMeas) := by
        rw [integral_neg]; ring
      linarith
    exact EReal.coe_le_coe_iff.mp ((coe_toReal_minEnergy hassump).symm ▸
      (minEnergy_le 2 2 U μ₀).trans hE_μ₀)
  linarith

end ConcentrationSets

end Papers.arxiv_2405_05056
