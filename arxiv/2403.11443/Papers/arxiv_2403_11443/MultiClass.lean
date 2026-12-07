module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipayan Banerjee, Alan Erera, Alejandro
   Toriello, "On Linear Threshold Policies for Continuous-Time Dynamic Yield Management",
   arXiv:2403.11443, https://arxiv.org/abs/2403.11443. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11443.MultiClassRegimeBounds
public import Papers.arxiv_2403_11443.RegimeBounds

/-!
# Multi-Class Linear Threshold Policies and Uniform Constant Regret

Completes Section 3 of Banerjee, Erera, and Toriello (`arXiv:2403.11443v2`, `_main.tex`
lines 449–476, using the repaired threshold index `β_{K - 1}` from
`Errata.erratum_line471_repaired`) for `K > 2` customer classes under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2403.11443».multi_regret_bound_cone_boundary`,
  `Papers.«arxiv-2403.11443».multi_regret_bound_cone_Ioo`.
- `Papers.«arxiv-2403.11443».exists_uniform_multiclass_regret_bound_horizon`,
  `Papers.«arxiv-2403.11443».exists_uniform_multiclass_regret_bound`,
  `Papers.«arxiv-2403.11443».tendsto_div_multiclass_regret_zero`,
  `Papers.«arxiv-2403.11443».exists_uniform_multiclass_regret_bound_witness`.

## Source correspondence

- `_main.tex` (`arXiv:2403.11443v2`, Section 3, lines 449–476). Line 471 is formalized using the
  repaired threshold index `β_{K - 1}` (`β ⟨K - 2, _⟩` in 0-based indexing) from
  `Errata.erratum_line471_repaired`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2403_11443

/-! ### 1. Cone-Boundary and Interior-Cone Multi-Class Regret Bounds -/

/-- Cone-boundary multi-class regret bound (`n = β_r * T` for the active cone index `j`). -/
theorem multi_regret_bound_cone_boundary {K : ℕ} (hK : 2 < K) {p : Fin K → ℝ}
    (hp_nn : ∀ i, 0 ≤ p i) (hp_anti : Antitone p) {lam : Fin K → ℝ≥0} (hlam : ∀ i, 0 < lam i)
    {β : Fin (K - 1) → ℝ} (hβ : IsValidMultiClassThresholds K (fun i ↦ (lam i : ℝ)) β)
    {η₀ : Fin (K - 1) → ℝ}
    (hη₀ : ∀ (r : Fin (K - 1)) (m : ℕ),
      expectedFinalAbsPos (∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ (i : ℕ) ≤ r.1), lam i)
        (lam ⟨r.1 + 1, by omega⟩) (β r) (m : ℤ) ((m : ℝ≥0) / Real.toNNReal (β r)) ≤ η₀ r)
    {n : ℕ} {T : ℝ≥0} (hlow : ¬ (n : ℝ) < β ⟨0, by omega⟩ * (T : ℝ))
    (hhigh : ¬ β ⟨K - 2, by omega⟩ * (T : ℝ) < (n : ℝ))
    (hnot_Ioo : let j : Fin (K - 2) := match ((List.finRange (K - 2)).find?
          (fun r ↦ decide ((n : ℝ) ≤ β ⟨r.1 + 1, by omega⟩ * (T : ℝ)))) with
        | some r => r | none => ⟨K - 3, by omega⟩
      ¬ (β ⟨j.1, by omega⟩ * (T : ℝ) < (n : ℝ) ∧
        (n : ℝ) < β ⟨j.1 + 1, by omega⟩ * (T : ℝ))) :
    let j : Fin (K - 2) := match ((List.finRange (K - 2)).find?
          (fun r ↦ decide ((n : ℝ) ≤ β ⟨r.1 + 1, by omega⟩ * (T : ℝ)))) with
        | some r => r | none => ⟨K - 3, by omega⟩
    multiRegret K p lam β n T ≤
      p ⟨0, by omega⟩ * max (η₀ ⟨j.1, by omega⟩) (η₀ ⟨j.1 + 1, by omega⟩) := by
  intro j
  have hp₀ : 0 ≤ p ⟨0, by omega⟩ := hp_nn ⟨0, by omega⟩
  have hη_nn (r : Fin (K - 1)) : 0 ≤ η₀ r :=
    (integral_nonneg fun _ ↦ abs_nonneg _).trans (hη₀ r 0)
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ T) with hT0 | hT_pos
  · rw [show multiRegret K p lam β n T = 0 from hT0 ▸ multiRegret_zero_horizon p lam β n]
    exact mul_nonneg hp₀ (le_max_of_le_left (hη_nn ⟨j.1, by omega⟩))
  · obtain ⟨hlo_le, hhi_le⟩ := multiRegimeParams_cone_bounds hK hlow hhigh
    let k := j.1 + 1
    let β_lo := β ⟨j.1, by omega⟩
    let β_hi := β ⟨j.1 + 1, by omega⟩
    obtain ⟨_, hβ_pos⟩ := strictMono_of_isValid hlam hβ
    have hS_eq (ω : Fin K → Measure ℝ≥0) : coneExitTime K k β_lo β_hi n ω T = T :=
      coneExitTime_eq_T_of_not_Ioo K k β_lo β_hi n ω T hnot_Ioo
    have hparams (ω : Fin K → Measure ℝ≥0) : multiRegimeParams K β n ω T =
        if (n : ℝ) ≤ β_lo * (T : ℝ) then ((0 : ℝ≥0), k, k - 1, β_lo)
        else ((0 : ℝ≥0), k, k, β_hi) := by
      rw [multiRegimeParams_def]; simp only [hK, ↓reduceDIte, hlow, ↓reduceIte, hhigh]
      have hS' := hS_eq ω
      dsimp only [k, β_lo, β_hi, j] at hS' ⊢
      erw [hS']; simp [arrivalCount_zero]; rfl
    let P := canonicalMultiClassMeasure K lam
    have hbound_twoClass (r : Fin (K - 1)) (hT_eq : (n : ℝ) = β r * (T : ℝ))
        (hpol_eq : ∀ᵐ ω ∂P, (multiLTPolicy K β n ω T).2.1 =
          finalExtInv (β r) (∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ (i : ℕ) ≤ r.1), ω i)
            (ω ⟨r.1 + 1, by omega⟩) T n) :
        multiRegret K p lam β n T ≤ p ⟨0, by omega⟩ * η₀ r := by
      let I_r : Finset (Fin K) := Finset.univ.filter fun i : Fin K ↦ (i : ℕ) ≤ r.1
      let c_r : Fin K := ⟨r.1 + 1, by omega⟩
      have hdisj : Disjoint I_r {c_r} := Finset.disjoint_singleton_right.mpr (by simp [I_r, c_r])
      let pair : (Fin K → Measure ℝ≥0) → Measure ℝ≥0 × Measure ℝ≥0 :=
        fun ω ↦ (∑ i ∈ I_r, ω i, ∑ j ∈ ({c_r} : Finset (Fin K)), ω j)
      have hreg_ae :
          (fun ω ↦ multiHindsightRevenue K p n ω T - multiPolicyRevenue K p β n ω T) ≤ᵐ[P]
          fun ω ↦ p ⟨0, by omega⟩ * |(finalExtInv (β r) (pair ω).1 (pair ω).2 T n : ℝ)| := by
        filter_upwards [hpol_eq] with ω hω
        have h1 := multi_pathwise_regret_le_mul_abs hK hp_nn hp_anti β n ω T
        simpa [pair, I_r, c_r, Finset.sum_singleton, hω] using h1
      have hint_abs : Integrable (fun ω ↦ |(finalExtInv (β r) (pair ω).1 (pair ω).2 T n : ℝ)|) P :=
        (hasLaw_pair_canonicalTwoClass_finsetSum K lam hdisj).integrable_comp
          (integrable_abs_finalExtInv (isPoissonRandomMeasure_fst_canonicalTwoClass _ _)
            (isPoissonRandomMeasure_snd_canonicalTwoClass _ _)
            (indepFun_canonicalTwoClass _ _) (β r) T n)
      have h1 : multiRegret K p lam β n T ≤
          p ⟨0, by omega⟩ * ∫ ω, |(finalExtInv (β r) (pair ω).1 (pair ω).2 T n : ℝ)| ∂P := by
        rw [multiRegret_def, ← integral_const_mul]
        exact integral_mono_ae
          (integrable_multiHindsight_sub_multiPolicyRevenue hK hp_nn hp_anti hlam hβ n T)
          (hint_abs.const_mul (p ⟨0, by omega⟩)) hreg_ae
      have h2 : ∫ ω, |(finalExtInv (β r) (pair ω).1 (pair ω).2 T n : ℝ)| ∂P =
          expectedFinalAbsPos (∑ i ∈ I_r, lam i) (lam c_r) (β r) (n : ℤ) T := by
        have heq := setIntegral_abs_finalExtInv_finsetSum lam hdisj (β r) T n MeasurableSet.univ
        simp only [Set.preimage_univ, Measure.restrict_univ, Finset.sum_singleton] at heq
        simpa [pair, Finset.sum_singleton, expectedFinalAbsPos_def] using heq
      have hT_div : T = (n : ℝ≥0) / Real.toNNReal (β r) := NNReal.eq (by
        have hbr : 0 < β r := hβ_pos r
        rw [NNReal.coe_div, NNReal.coe_natCast, Real.coe_toNNReal (β r) hbr.le,
          eq_div_iff hbr.ne', mul_comm, hT_eq])
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hp₀)
      rw [h2, hT_div]; exact hη₀ r n
    by_cases hn_lo : (n : ℝ) ≤ β_lo * (T : ℝ)
    · have hT_eq : (n : ℝ) = β_lo * (T : ℝ) := le_antisymm hn_lo hlo_le
      have hpol_ae : ∀ᵐ ω ∂P, (multiLTPolicy K β n ω T).2.1 =
          finalExtInv β_lo (∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ (i : ℕ) ≤ j.1), ω i)
            (ω ⟨j.1 + 1, by omega⟩) T n := by
        filter_upwards [ae_isSimpleMultiClassConfig K lam] with ω hcfg
        rw [multiLTPolicy_def, hparams ω, ite_eq_left hn_lo]
        dsimp only
        rw [multiLtEvalList_zero_preCut_irrel hcfg T k (k - 1) β_lo n]
        have hcpl := multiLtEvalList_zero_eq_twoClass hcfg (by omega : (k - 1) + 1 < K) β_lo n T
        have h2 := congrArg (fun q : ℕ × ℤ × ℕ × ℕ ↦ q.2.1) hcpl
        simpa [k, finalExtInv_def] using h2
      exact (hbound_twoClass ⟨j.1, by omega⟩ hT_eq hpol_ae).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hp₀)
    · have hT_eq : (n : ℝ) = β_hi * (T : ℝ) := by
        have h1 : β_lo * (T : ℝ) < (n : ℝ) := not_le.mp hn_lo
        by_contra hne; exact hnot_Ioo ⟨h1, lt_of_le_of_ne hhi_le hne⟩
      have hpol_ae : ∀ᵐ ω ∂P, (multiLTPolicy K β n ω T).2.1 =
          finalExtInv β_hi (∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ (i : ℕ) ≤ j.1 + 1), ω i)
            (ω ⟨(j.1 + 1) + 1, by omega⟩) T n := by
        filter_upwards [ae_isSimpleMultiClassConfig K lam] with ω hcfg
        rw [multiLTPolicy_def, hparams ω, ite_eq_right hn_lo]
        dsimp only
        have hcpl := multiLtEvalList_zero_eq_twoClass hcfg (by omega : k + 1 < K) β_hi n T
        have h2 := congrArg (fun q : ℕ × ℤ × ℕ × ℕ ↦ q.2.1) hcpl
        simpa [k, finalExtInv_def] using h2
      exact (hbound_twoClass ⟨j.1 + 1, by omega⟩ hT_eq hpol_ae).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hp₀)

/-- Interior-cone multi-class regret bound (`β_j * T < n < β_{j + 1} * T`):
`multiRegret K p lam β n T ≤ p₀ * (η₀ ⟨j + 1⟩ + η_hat ⟨j⟩)`. -/
theorem multi_regret_bound_cone_Ioo {K : ℕ} (hK : 2 < K) {p : Fin K → ℝ} (hp_nn : ∀ i, 0 ≤ p i)
    (hp_anti : Antitone p) {lam : Fin K → ℝ≥0} (hlam : ∀ i, 0 < lam i) {β : Fin (K - 1) → ℝ}
    (hβ : IsValidMultiClassThresholds K (fun i ↦ (lam i : ℝ)) β)
    {η₀ η_hat : Fin (K - 1) → ℝ}
    (hη₀ : ∀ (r : Fin (K - 1)) (m : ℕ),
      expectedFinalAbsPos (∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ (i : ℕ) ≤ r.1), lam i)
        (lam ⟨r.1 + 1, by omega⟩) (β r) (m : ℤ) ((m : ℝ≥0) / Real.toNNReal (β r)) ≤ η₀ r)
    (hfloor : ∀ (r : Fin (K - 1)) (s : ℝ≥0), 0 < s →
      expectedFinalAbsPos (∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ (i : ℕ) ≤ r.1), lam i)
        (lam ⟨r.1 + 1, by omega⟩) (β r) (⌊β r * (s : ℝ)⌋₊ : ℤ) s ≤ η_hat r)
    {n : ℕ} {T : ℝ≥0} (hlow : ¬ (n : ℝ) < β ⟨0, by omega⟩ * (T : ℝ))
    (hhigh : ¬ β ⟨K - 2, by omega⟩ * (T : ℝ) < (n : ℝ))
    (hIoo : let j : Fin (K - 2) := match ((List.finRange (K - 2)).find?
          (fun r ↦ decide ((n : ℝ) ≤ β ⟨r.1 + 1, by omega⟩ * (T : ℝ)))) with
        | some r => r | none => ⟨K - 3, by omega⟩
      β ⟨j.1, by omega⟩ * (T : ℝ) < (n : ℝ) ∧
        (n : ℝ) < β ⟨j.1 + 1, by omega⟩ * (T : ℝ)) :
    let j : Fin (K - 2) := match ((List.finRange (K - 2)).find?
          (fun r ↦ decide ((n : ℝ) ≤ β ⟨r.1 + 1, by omega⟩ * (T : ℝ)))) with
        | some r => r | none => ⟨K - 3, by omega⟩
    multiRegret K p lam β n T ≤
      p ⟨0, by omega⟩ * (η₀ ⟨j.1 + 1, by omega⟩ + η_hat ⟨j.1, by omega⟩) := by
  intro j
  let k := j.1 + 1
  let r_lo : Fin (K - 1) := ⟨j.1, by omega⟩
  let r_hi : Fin (K - 1) := ⟨j.1 + 1, by omega⟩
  let β_lo := β r_lo; let β_hi := β r_hi
  obtain ⟨hmono, hβ_pos⟩ := strictMono_of_isValid hlam hβ
  have hβ_lo_pos : 0 < β_lo := hβ_pos r_lo
  have hβ_hi_pos : 0 < β_hi := hβ_pos r_hi
  have hβ_lt : β_lo < β_hi := hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
  have hT_pos : 0 < T := NNReal.coe_pos.mp (by nlinarith [hIoo.2])
  have hη₀_nn : 0 ≤ η₀ r_hi := (integral_nonneg fun _ ↦ abs_nonneg _).trans (hη₀ r_hi 0)
  have hη_hat_nn : 0 ≤ η_hat r_lo :=
    (integral_nonneg fun _ ↦ abs_nonneg _).trans (hfloor r_lo 1 one_pos)
  let P := canonicalMultiClassMeasure K lam
  let I_hi : Finset (Fin K) := Finset.univ.filter fun i : Fin K ↦ (i : ℕ) ≤ k
  let c_hi : Fin K := ⟨k + 1, by omega⟩
  have hdisj_hi : Disjoint I_hi {c_hi} := Finset.disjoint_singleton_right.mpr (by simp [I_hi, c_hi])
  let pair_hi : (Fin K → Measure ℝ≥0) → Measure ℝ≥0 × Measure ℝ≥0 :=
    fun ω ↦ (∑ i ∈ I_hi, ω i, ∑ j ∈ ({c_hi} : Finset (Fin K)), ω j)
  let P2_hi :=
    canonicalTwoClassMeasure (∑ i ∈ I_hi, lam i) (∑ j ∈ ({c_hi} : Finset (Fin K)), lam j)
  have hpair_hi_meas : Measurable pair_hi :=
    (measurable_finsetSum_measure I_hi).prodMk (measurable_finsetSum_measure {c_hi})
  let I_lo : Finset (Fin K) := Finset.univ.filter fun i : Fin K ↦ (i : ℕ) ≤ k - 1
  let c_lo : Fin K := ⟨k, by omega⟩
  have hdisj_lo : Disjoint I_lo {c_lo} :=
    Finset.disjoint_singleton_right.mpr (by simp [I_lo, c_lo, k])
  let pair_lo : (Fin K → Measure ℝ≥0) → Measure ℝ≥0 × Measure ℝ≥0 :=
    fun ω ↦ (∑ i ∈ I_lo, ω i, ∑ j ∈ ({c_lo} : Finset (Fin K)), ω j)
  let P2_lo :=
    canonicalTwoClassMeasure (∑ i ∈ I_lo, lam i) (∑ j ∈ ({c_lo} : Finset (Fin K)), lam j)
  have hpair_lo_meas : Measurable pair_lo :=
    (measurable_finsetSum_measure I_lo).prodMk (measurable_finsetSum_measure {c_lo})
  have hlaw_lo := hasLaw_pair_canonicalTwoClass_finsetSum K lam hdisj_lo
  let U_hi : Set (Measure ℝ≥0 × Measure ℝ≥0) :=
    ⋃ m ∈ Finset.Icc 1 n, coneUpperPreSet β_lo β_hi n T m
  have hU_hi_meas : MeasurableSet U_hi :=
    Finset.measurableSet_biUnion _ fun m _ ↦ measurableSet_coneUpperPreSet β_lo β_hi n T m
  let E_upper : Set (Fin K → Measure ℝ≥0) := pair_hi ⁻¹' U_hi
  have hE_meas : MeasurableSet E_upper := hU_hi_meas.preimage hpair_hi_meas
  have hint_diff := integrable_multiHindsight_sub_multiPolicyRevenue hK hp_nn hp_anti hlam hβ n T
  have hsplit_int : multiRegret K p lam β n T =
      (∫ ω in E_upper, (multiHindsightRevenue K p n ω T - multiPolicyRevenue K p β n ω T) ∂P) +
      (∫ ω in E_upperᶜ, (multiHindsightRevenue K p n ω T - multiPolicyRevenue K p β n ω T) ∂P) := by
    rw [multiRegret_def]; exact (integral_add_compl hE_meas hint_diff).symm
  have hae_na_hi : ∀ᵐ ω ∂P, ∀ m ∈ Finset.Icc 1 n, ω c_hi {hitGridElapsed β_hi T m} = 0 :=
    ae_finset_forall_multi _ fun m _ ↦
      ae_singleton_zero (isPoissonRandomMeasure_coord_canonicalMultiClass K lam c_hi) _
  have hae_na_lo : ∀ᵐ ω ∂P, ∀ m ∈ Finset.Icc 1 n,
      prefixMeasure k ω {hitGridElapsed β_lo T m} = 0 := by
    have hM := isPoissonRandomMeasure_finsetSum_canonicalMultiClass K lam I_hi
    simp_rw [prefixMeasure_def]
    exact ae_finset_forall_multi _ fun m _ ↦ ae_singleton_zero hM _
  have hbound_upper :
      (∫ ω in E_upper, (multiHindsightRevenue K p n ω T - multiPolicyRevenue K p β n ω T) ∂P) ≤
        p ⟨0, by omega⟩ * η₀ r_hi := by
    have hpt_ae : ∀ᵐ ω ∂P, ω ∈ E_upper →
        multiHindsightRevenue K p n ω T - multiPolicyRevenue K p β n ω T ≤
          p ⟨0, by omega⟩ * |(finalExtInv β_hi (pair_hi ω).1 (pair_hi ω).2 T n : ℝ)| := by
      filter_upwards [ae_isSimpleMultiClassConfig K lam, hae_na_hi] with ω hcfg hna hmem
      have hspec := coneExitTime_spec hcfg k hβ_lo_pos hβ_lt n hT_pos
      have hchar := coneUpperPreSet_characterization hcfg (by omega : k + 1 < K)
        hβ_lo_pos hβ_lt hT_pos hIoo.1 hIoo.2
      have hmem' : (prefixMeasure k ω, ω c_hi) ∈ U_hi := by
        simpa [E_upper, pair_hi, I_hi, c_hi, prefixMeasure_def, Finset.sum_singleton] using hmem
      obtain ⟨m, hm, hm_mem⟩ := Set.mem_iUnion₂.mp hmem'
      obtain ⟨hU_eq, _, _⟩ := hchar.2 m hm hm_mem
      have hhi_S := hchar.1.mpr hmem'
      have hcast :
          ((arrivalCount (prefixMeasure k ω) (T - coneExitTime K k β_lo β_hi n ω T) : ℕ) : ℤ) =
          ∑ i : Fin K, if (i : ℕ) ≤ k then
            (arrivalCount (ω i) (T - coneExitTime K k β_lo β_hi n ω T) : ℤ) else 0 := by
        rw [arrivalCount_prefixMeasure hcfg]; simp [Nat.cast_sum, apply_ite Nat.cast]
      rw [hcast] at hhi_S
      have hcast_sum :
          ((∑ i : Fin K, if (i : ℕ) ≤ k then
            arrivalCount (ω i) (T - coneExitTime K k β_lo β_hi n ω T) else 0 : ℕ) : ℤ) =
          ∑ i : Fin K, if (i : ℕ) ≤ k then
            (arrivalCount (ω i) (T - coneExitTime K k β_lo β_hi n ω T) : ℤ) else 0 := by
        simp [Nat.cast_sum, apply_ite Nat.cast]
      have hnot_lo : ¬ ((((n : ℤ) - ∑ i : Fin K, if (i : ℕ) ≤ k then
          (arrivalCount (ω i) (T - coneExitTime K k β_lo β_hi n ω T) : ℤ) else 0) : ℤ) : ℝ) ≤
          β_lo * (coneExitTime K k β_lo β_hi n ω T : ℝ) := fun hle ↦ by
        have hle' : (((n : ℤ) - ((∑ i : Fin K, if (i : ℕ) ≤ k then
            arrivalCount (ω i) (T - coneExitTime K k β_lo β_hi n ω T) else 0 : ℕ) : ℤ) : ℤ) :
            ℝ) ≤ β_lo * (coneExitTime K k β_lo β_hi n ω T : ℝ) := by
          rwa [hcast_sum]
        have hhi_S' : β_hi * (coneExitTime K k β_lo β_hi n ω T : ℝ) ≤
            (((n : ℤ) - ((∑ i : Fin K, if (i : ℕ) ≤ k then
              arrivalCount (ω i) (T - coneExitTime K k β_lo β_hi n ω T) else 0 : ℕ) : ℤ) : ℤ) :
              ℝ) := by
          rwa [hcast_sum]
        exact hspec.2.2.2.1 ⟨hle', hhi_S'⟩
      have hcpl_eq : (multiLTPolicy K β n ω T).2.1 =
          finalExtInv β_hi (pair_hi ω).1 (pair_hi ω).2 T n := by
        have hparams : multiRegimeParams K β n ω T =
            (T - coneExitTime K k β_lo β_hi n ω T, k, k, β_hi) := by
          rw [multiRegimeParams_def]; simp only [hK, ↓reduceDIte, hlow, ↓reduceIte, hhigh]
          split_ifs with hcond
          · refine absurd ?_ hnot_lo
            dsimp only [k, β_lo, β_hi, j]
            exact hcond
          · rfl
        rw [multiLTPolicy_def, hparams]
        dsimp only
        have hcpl_cone :=
          coneUpper_coupling hK hcfg hβ_lo_pos hβ_lt j hT_pos hhi_S (hU_eq ▸ hna m hm)
        dsimp only [k, β_lo, β_hi] at hcpl_cone
        rw [hcpl_cone]
        have hcpl := multiLtEvalList_zero_eq_twoClass hcfg (by omega : k + 1 < K) β_hi n T
        have h2 := congrArg (fun q : ℕ × ℤ × ℕ × ℕ ↦ q.2.1) hcpl
        simpa [pair_hi, I_hi, c_hi, Finset.sum_singleton, finalExtInv_def] using h2
      exact hcpl_eq ▸ multi_pathwise_regret_le_mul_abs hK hp_nn hp_anti β n ω T
    have hint_abs := (hasLaw_pair_canonicalTwoClass_finsetSum K lam hdisj_hi).integrable_comp
      (integrable_abs_finalExtInv (isPoissonRandomMeasure_fst_canonicalTwoClass _ _)
        (isPoissonRandomMeasure_snd_canonicalTwoClass _ _)
        (indepFun_canonicalTwoClass _ _) β_hi T n)
    have h1 :
        (∫ ω in E_upper, (multiHindsightRevenue K p n ω T - multiPolicyRevenue K p β n ω T) ∂P) ≤
        p ⟨0, by omega⟩ *
          ∫ ω in E_upper, |(finalExtInv β_hi (pair_hi ω).1 (pair_hi ω).2 T n : ℝ)| ∂P := by
      rw [← integral_const_mul, ← integral_indicator hE_meas, ← integral_indicator hE_meas]
      exact integral_mono_ae (hint_diff.indicator hE_meas)
        ((hint_abs.const_mul (p ⟨0, by omega⟩)).indicator hE_meas) (by
          filter_upwards [hpt_ae] with ω hω
          by_cases hmem : ω ∈ E_upper
          · simp only [Set.indicator_of_mem hmem]; exact hω hmem
          · simp only [Set.indicator_of_notMem hmem, le_rfl])
    have h2 : ∫ ω in E_upper, |(finalExtInv β_hi (pair_hi ω).1 (pair_hi ω).2 T n : ℝ)| ∂P =
        ∫ q in U_hi, |(finalExtInv β_hi q.1 q.2 T n : ℝ)| ∂P2_hi :=
      setIntegral_abs_finalExtInv_finsetSum lam hdisj_hi β_hi T n hU_hi_meas
    have hint2 : Integrable (fun q : Measure ℝ≥0 × Measure ℝ≥0 ↦
        |(finalExtInv β_hi q.1 q.2 T n : ℝ)|) P2_hi :=
      integrable_abs_finalExtInv (isPoissonRandomMeasure_fst_canonicalTwoClass _ _)
        (isPoissonRandomMeasure_snd_canonicalTwoClass _ _) (indepFun_canonicalTwoClass _ _) β_hi T n
    have hdisj2 := pairwiseDisjoint_coneUpperPreSet β_lo β_hi n T
    have h3 : ∀ m ∈ Finset.Icc 1 n,
        ∫ q in coneUpperPreSet β_lo β_hi n T m, |(finalExtInv β_hi q.1 q.2 T n : ℝ)| ∂P2_hi ≤
          P2_hi.real (coneUpperPreSet β_lo β_hi n T m) * η₀ r_hi := by
      intro m hm; have hm' := Finset.mem_Icc.mp hm
      obtain ⟨_, _, _, hT_sub⟩ := hitGridRem_props hβ_hi_pos m hIoo.2 hm'.1 hm'.2
      have hel_le_T : hitGridElapsed β_hi T m ≤ T := by rw [hitGridElapsed_def]; exact tsub_le_self
      have hpre := preimage_restrict_coneUpperPreSet hβ_lo_pos hβ_lt hIoo.2 hm'.1 hm'.2
      have heq_int := setIntegral_abs_finalExtInv_eq_mul (∑ i ∈ I_hi, lam i)
        (∑ j ∈ ({c_hi} : Finset (Fin K)), lam j) β_hi (hitGridElapsed β_hi T m) T (n : ℤ) (m : ℤ)
        (measurableSet_coneUpperPreSet β_lo β_hi n T m) (by
          have hM₁ := isPoissonRandomMeasure_fst_canonicalTwoClass (∑ i ∈ I_hi, lam i)
            (∑ j ∈ ({c_hi} : Finset (Fin K)), lam j)
          have hM₂ := isPoissonRandomMeasure_snd_canonicalTwoClass (∑ i ∈ I_hi, lam i)
            (∑ j ∈ ({c_hi} : Finset (Fin K)), lam j)
          have hind := indepFun_canonicalTwoClass (∑ i ∈ I_hi, lam i)
            (∑ j ∈ ({c_hi} : Finset (Fin K)), lam j)
          filter_upwards [ae_isSimpleDisjointConfig hM₁ hM₂ hind,
            ae_singleton_zero hM₂ (hitGridElapsed β_hi T m)] with q hcfg2 hna2 hq
          have hq' : q ∈ coneUpperPreSet β_lo β_hi n T m := by rwa [← hpre]
          rw [finalExtInv_eq_shift_samplePath hcfg2 β_hi (a := hitGridElapsed β_hi T m)
              hel_le_T n,
            hT_sub, coneUpperPreSet_samplePath_eq hcfg2 hβ_hi_pos hIoo.2 hm hq' hna2])
      rw [hpre, hT_sub] at heq_int
      change ∫ q in coneUpperPreSet β_lo β_hi n T m, |(finalExtInv β_hi q.1 q.2 T n : ℝ)| ∂P2_hi ≤ _
      rw [heq_int]
      have hlam1 : (∑ i ∈ I_hi, lam i) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ (i : ℕ) ≤ r_hi.1), lam i := by
        simp [I_hi, r_hi, k]
      have hlam2 : (∑ j ∈ ({c_hi} : Finset (Fin K)), lam j) = lam ⟨r_hi.1 + 1, by omega⟩ := by
        simp [c_hi, r_hi, k]
      have hη_hi : expectedFinalAbsPos (∑ i ∈ I_hi, lam i)
          (∑ j ∈ ({c_hi} : Finset (Fin K)), lam j) β_hi (m : ℤ) (hitGridRem β_hi m) ≤ η₀ r_hi := by
        have h0 := hη₀ r_hi m
        dsimp only [β_hi]
        rwa [← hlam1, ← hlam2, ← hitGridRem_def] at h0
      exact mul_le_mul_of_nonneg_left hη_hi measureReal_nonneg
    have h4 : ∫ q in U_hi, |(finalExtInv β_hi q.1 q.2 T n : ℝ)| ∂P2_hi ≤ η₀ r_hi := by
      rw [show U_hi = ⋃ m ∈ Finset.Icc 1 n, coneUpperPreSet β_lo β_hi n T m from rfl,
        integral_biUnion_finset (Finset.Icc 1 n) (fun m _ ↦ measurableSet_coneUpperPreSet _ _ _ _ m)
          hdisj2 (fun _ _ ↦ hint2.integrableOn)]
      refine (Finset.sum_le_sum h3).trans ?_
      rw [← Finset.sum_mul, ← measureReal_biUnion_finset hdisj2
        (fun m _ ↦ measurableSet_coneUpperPreSet _ _ _ _ m)]
      exact mul_le_of_le_one_left hη₀_nn (by
        rw [measureReal_def]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))
    exact h1.trans (mul_le_mul_of_nonneg_left (h2.symm ▸ h4) (hp_nn ⟨0, by omega⟩))
  have hfloor_lo : ∀ s : ℝ≥0, 0 < s →
      expectedFinalAbsPos (∑ i ∈ I_lo, lam i) (∑ j ∈ ({c_lo} : Finset (Fin K)), lam j)
        β_lo (⌊β_lo * (s : ℝ)⌋₊ : ℤ) s ≤ η_hat r_lo := by
    intro s hs; simpa [I_lo, c_lo, r_lo, k, Finset.sum_singleton] using hfloor r_lo s hs
  obtain ⟨CrossM, hCrossM_meas, hCross_ae, _, hCross_int⟩ :=
    exists_measurableSet_cross_integral_le hβ_lo_pos hfloor_lo hT_pos hIoo.1
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null
    (ae_iff.mp (hCross_ae.mono fun q hq hmem ↦ hq.mp hmem))
  have hPN : ∀ᵐ ω ∂P, pair_lo ω ∉ N := by
    rw [ae_iff, show {ω | ¬ pair_lo ω ∉ N} = pair_lo ⁻¹' N from by ext ω; simp,
      ← Measure.map_apply hpair_lo_meas hN_meas, hlaw_lo.map_eq]; exact hN_zero
  have hbound_lower :
      (∫ ω in E_upperᶜ, (multiHindsightRevenue K p n ω T - multiPolicyRevenue K p β n ω T) ∂P) ≤
        p ⟨0, by omega⟩ * η_hat r_lo := by
    have hpt_ae : ∀ᵐ ω ∂P, ω ∈ E_upperᶜ →
        pair_lo ω ∈ CrossM ∧
        multiHindsightRevenue K p n ω T - multiPolicyRevenue K p β n ω T ≤
          p ⟨0, by omega⟩ * |(finalExtInv β_lo (pair_lo ω).1 (pair_lo ω).2 T n : ℝ)| := by
      filter_upwards [ae_isSimpleMultiClassConfig K lam, hae_na_lo, hPN] with
        ω hcfg hna hnotN hmem_c
      have hnot_hi' : (prefixMeasure k ω, ω c_hi) ∉ U_hi := fun h ↦ hmem_c (by
        simpa [E_upper, pair_hi, I_hi, c_hi, prefixMeasure_def, Finset.sum_singleton] using h)
      obtain ⟨hzS_le, hS_pos, hS_lt, _, hsp_lt⟩ := coneLower_samplePath_at_exit hcfg
        (by omega : 1 ≤ k) (by omega : k + 1 < K) hβ_lo_pos hβ_lt hT_pos hIoo.1 hIoo.2
        hnot_hi' hna
      have hin_Cross : pair_lo ω ∈ {q : Measure ℝ≥0 × Measure ℝ≥0 |
          ∃ t ∈ Set.Icc (0 : ℝ≥0) T, (samplePath β_lo n q.1 q.2 T t : ℝ) < β_lo * (t : ℝ)} :=
        ⟨coneExitTime K k β_lo β_hi n ω T, ⟨hS_pos.le, hS_lt.le⟩, by
          simpa [pair_lo, I_lo, c_lo, prefixMeasure_def, Finset.sum_singleton] using hsp_lt⟩
      have hin_CrossM : pair_lo ω ∈ CrossM := by
        by_contra hc
        exact hnotN (hN_sub fun h ↦ hc (h hin_Cross))
      have hcast :
          ((arrivalCount (prefixMeasure k ω) (T - coneExitTime K k β_lo β_hi n ω T) : ℕ) : ℤ) =
          ∑ i : Fin K, if (i : ℕ) ≤ k then
            (arrivalCount (ω i) (T - coneExitTime K k β_lo β_hi n ω T) : ℤ) else 0 := by
        rw [arrivalCount_prefixMeasure hcfg]; simp [Nat.cast_sum, apply_ite Nat.cast]
      rw [hcast] at hzS_le
      have hcpl_eq : (multiLTPolicy K β n ω T).2.1 =
          finalExtInv β_lo (pair_lo ω).1 (pair_lo ω).2 T n := by
        have hparams : multiRegimeParams K β n ω T =
            (T - coneExitTime K k β_lo β_hi n ω T, k, k - 1, β_lo) := by
          rw [multiRegimeParams_def]; simp only [hK, ↓reduceDIte, hlow, ↓reduceIte, hhigh]
          split_ifs with hcond
          · rfl
          · refine absurd ?_ hcond
            dsimp only [k, β_lo, β_hi, j] at hzS_le
            exact hzS_le
        rw [multiLTPolicy_def, hparams]
        dsimp only
        have hcpl_cone := coneLower_coupling hK hcfg hβ_lo_pos hβ_lt j hT_pos hzS_le
        dsimp only [k, β_lo, β_hi] at hcpl_cone
        rw [hcpl_cone]
        have hcpl := multiLtEvalList_zero_eq_twoClass hcfg (by omega : j.1 + 1 < K) (β r_lo) n T
        have h2 := congrArg (fun q : ℕ × ℤ × ℕ × ℕ ↦ q.2.1) hcpl
        simpa [pair_lo, I_lo, c_lo, k, β_lo, Finset.sum_singleton, finalExtInv_def] using h2
      exact ⟨hin_CrossM, hcpl_eq ▸ multi_pathwise_regret_le_mul_abs hK hp_nn hp_anti β n ω T⟩
    have hint_abs := hlaw_lo.integrable_comp (integrable_abs_finalExtInv
      (isPoissonRandomMeasure_fst_canonicalTwoClass _ _)
      (isPoissonRandomMeasure_snd_canonicalTwoClass _ _) (indepFun_canonicalTwoClass _ _) β_lo T n)
    have h1 :
        (∫ ω in E_upperᶜ, (multiHindsightRevenue K p n ω T - multiPolicyRevenue K p β n ω T) ∂P) ≤
        p ⟨0, by omega⟩ * ∫ ω in pair_lo ⁻¹' CrossM,
          |(finalExtInv β_lo (pair_lo ω).1 (pair_lo ω).2 T n : ℝ)| ∂P := by
      rw [← integral_const_mul, ← integral_indicator hE_meas.compl,
        ← integral_indicator (hCrossM_meas.preimage hpair_lo_meas)]
      exact integral_mono_ae (hint_diff.indicator hE_meas.compl)
        ((hint_abs.const_mul (p ⟨0, by omega⟩)).indicator (hCrossM_meas.preimage hpair_lo_meas))
        (by
          filter_upwards [hpt_ae] with ω hω
          by_cases hmem : ω ∈ E_upperᶜ
          · obtain ⟨hcm, hle⟩ := hω hmem
            simpa [Set.indicator_of_mem hmem, Set.indicator_of_mem (s := pair_lo ⁻¹' CrossM) hcm]
              using hle
          · rw [Set.indicator_of_notMem hmem]
            exact Set.indicator_nonneg
              (fun _ _ ↦ mul_nonneg (hp_nn ⟨0, by omega⟩) (abs_nonneg _)) _)
    have h2 :
        ∫ ω in pair_lo ⁻¹' CrossM, |(finalExtInv β_lo (pair_lo ω).1 (pair_lo ω).2 T n : ℝ)| ∂P =
        ∫ q in CrossM, |(finalExtInv β_lo q.1 q.2 T n : ℝ)| ∂P2_lo :=
      setIntegral_abs_finalExtInv_finsetSum lam hdisj_lo β_lo T n hCrossM_meas
    have hP2_le : P2_lo.real {q | ∃ t ∈ Set.Icc (0 : ℝ≥0) T,
        (samplePath β_lo n q.1 q.2 T t : ℝ) < β_lo * (t : ℝ)} ≤ 1 := by
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    have hCross_int' : ∫ q in CrossM, |(finalExtInv β_lo q.1 q.2 T n : ℝ)| ∂P2_lo ≤
        η_hat r_lo * P2_lo.real {q | ∃ t ∈ Set.Icc (0 : ℝ≥0) T,
          (samplePath β_lo n q.1 q.2 T t : ℝ) < β_lo * (t : ℝ)} := by
      rwa [← integral_indicator hCrossM_meas]
    exact h1.trans (mul_le_mul_of_nonneg_left ((h2.trans_le hCross_int').trans
      (mul_le_of_le_one_right hη_hat_nn hP2_le)) (hp_nn ⟨0, by omega⟩))
  linarith [hsplit_int, hbound_upper, hbound_lower]

/-! ### 2. Headline Section 3 Theorems and Non-Vacuity Witness -/

/-- Headline Section 3 uniform constant regret theorem across all initial inventories `n : ℕ`
and time horizons `T : ℝ≥0` for `K > 2` customer classes. -/
theorem exists_uniform_multiclass_regret_bound_horizon {K : ℕ} (hK : 2 < K) {p : Fin K → ℝ}
    (hp_nn : ∀ i, 0 ≤ p i) (hp_anti : Antitone p) {lam : Fin K → ℝ≥0} (hlam : ∀ i, 0 < lam i)
    {β : Fin (K - 1) → ℝ} (hβ : IsValidMultiClassThresholds K (fun i ↦ (lam i : ℝ)) β) :
    ∃ ρ_hat : ℝ, 0 < ρ_hat ∧
      ∀ (n : ℕ) (T : ℝ≥0), multiRegret K p lam β n T ≤ ρ_hat := by
  obtain ⟨_, hβ_pos⟩ := strictMono_of_isValid hlam hβ
  have hex_η (r : Fin (K - 1)) : ∃ η₀ η_hat : ℝ, 0 ≤ η₀ ∧ 0 ≤ η_hat ∧
      (∀ m : ℕ, expectedFinalAbsPos
        (∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ (i : ℕ) ≤ r.1), lam i)
        (lam ⟨r.1 + 1, by omega⟩) (β r) (m : ℤ) ((m : ℝ≥0) / Real.toNNReal (β r)) ≤ η₀) ∧
      (∀ s : ℝ≥0, 0 < s → expectedFinalAbsPos
        (∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ (i : ℕ) ≤ r.1), lam i)
        (lam ⟨r.1 + 1, by omega⟩) (β r) (⌊β r * (s : ℝ)⌋₊ : ℤ) s ≤ η_hat) := by
    obtain ⟨hΛ_pos, hc_pos, h1, h2⟩ := valid_threshold_twoClass_params lam hlam hβ r
    let β_nn : ℝ≥0 := Real.toNNReal (β r)
    have hβ_eq : (β_nn : ℝ) = β r := Real.coe_toNNReal (β r) (hβ_pos r).le
    obtain ⟨η₀, hη₀_nn, hη₀, _⟩ := exists_bound_on_line (p₁ := 1) (p₂ := 0) le_rfl zero_le_one
      hΛ_pos hc_pos (hβ_eq ▸ h1) (hβ_eq ▸ h2)
    obtain ⟨η_hat, hη_hat_nn, _, hfloor, _, _⟩ :=
      exists_bound_floor hΛ_pos hc_pos (hβ_eq ▸ h1) (hβ_eq ▸ h2)
    exact ⟨η₀, η_hat, hη₀_nn, hη_hat_nn, fun m ↦ by simpa [hβ_eq] using hη₀ m,
      fun s _ ↦ by simpa [hβ_eq] using hfloor s⟩
  choose η₀ η_hat hη₀_nn hη_hat_nn hη₀_spec hfloor_spec using hex_η
  let r₀ : Fin (K - 1) := ⟨0, by omega⟩
  let M₀ : ℝ := Finset.univ.sup' ⟨r₀, Finset.mem_univ r₀⟩ η₀
  let M_hat : ℝ := Finset.univ.sup' ⟨r₀, Finset.mem_univ r₀⟩ η_hat
  let ρ_hat : ℝ := max 1 (p ⟨0, by omega⟩ * (M₀ + M_hat))
  have hM₀_nn : 0 ≤ M₀ := (hη₀_nn r₀).trans (Finset.le_sup' η₀ (Finset.mem_univ r₀))
  have hM_hat_nn : 0 ≤ M_hat := (hη_hat_nn r₀).trans (Finset.le_sup' η_hat (Finset.mem_univ r₀))
  have hp₀ := hp_nn ⟨0, by omega⟩
  refine ⟨ρ_hat, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun n T ↦ ?_⟩
  have hle_ρ (a b : Fin (K - 1)) : p ⟨0, by omega⟩ * (η₀ a + η_hat b) ≤ ρ_hat :=
    (mul_le_mul_of_nonneg_left (add_le_add
      (Finset.le_sup' η₀ (Finset.mem_univ a)) (Finset.le_sup' η_hat (Finset.mem_univ b))) hp₀).trans
      (le_max_right _ _)
  have hle_ρ0 (a : Fin (K - 1)) : p ⟨0, by omega⟩ * η₀ a ≤ ρ_hat :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hη_hat_nn r₀)) hp₀).trans (hle_ρ a r₀)
  have hle_ρh (b : Fin (K - 1)) : p ⟨0, by omega⟩ * η_hat b ≤ ρ_hat :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hη₀_nn r₀)) hp₀).trans (hle_ρ r₀ b)
  by_cases hlow : (n : ℝ) < β ⟨0, by omega⟩ * (T : ℝ)
  · have hη₀_0 : ∀ m : ℕ, expectedFinalAbsPos (lam ⟨0, by omega⟩) (lam ⟨1, by omega⟩)
        (β ⟨0, by omega⟩) (m : ℤ) ((m : ℝ≥0) / Real.toNNReal (β ⟨0, by omega⟩)) ≤
        η₀ ⟨0, by omega⟩ := fun m ↦ by
      have h0 := hη₀_spec ⟨0, by omega⟩ m
      have hI0 : (Finset.univ.filter fun i : Fin K ↦ (i : ℕ) ≤ 0) = {⟨0, by omega⟩} := by
        ext i; simp [Fin.ext_iff]
      dsimp only at h0; rw [hI0, Finset.sum_singleton] at h0; exact h0
    exact (multi_regret_bound_low hK hp_nn hp_anti hlam hβ (hη₀_nn ⟨0, by omega⟩) hη₀_0 hlow).trans
      (hle_ρ0 ⟨0, by omega⟩)
  · by_cases hhigh : β ⟨K - 2, by omega⟩ * (T : ℝ) < (n : ℝ)
    · have hfloor_top : ∀ s : ℝ≥0, 0 < s →
          expectedFinalAbsPos (∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ (i : ℕ) ≤ K - 2), lam i)
            (lam ⟨K - 1, by omega⟩) (β ⟨K - 2, by omega⟩)
            (⌊β ⟨K - 2, by omega⟩ * (s : ℝ)⌋₊ : ℤ) s ≤ η_hat ⟨K - 2, by omega⟩ := fun s hs ↦ by
        simpa [show (⟨(⟨K - 2, by omega⟩ : Fin (K - 1)).1 + 1, by omega⟩ : Fin K) =
          ⟨K - 1, by omega⟩ from Fin.ext (by dsimp; omega)] using
          hfloor_spec ⟨K - 2, by omega⟩ s hs
      exact (multi_regret_bound_high hK hp_nn hp_anti hlam hβ (hη_hat_nn ⟨K - 2, by omega⟩)
        hfloor_top hhigh).trans (hle_ρh ⟨K - 2, by omega⟩)
    · let j : Fin (K - 2) := match ((List.finRange (K - 2)).find?
            (fun r ↦ decide ((n : ℝ) ≤ β ⟨r.1 + 1, by omega⟩ * (T : ℝ)))) with
          | some r => r | none => ⟨K - 3, by omega⟩
      by_cases hIoo : β ⟨j.1, by omega⟩ * (T : ℝ) < (n : ℝ) ∧
          (n : ℝ) < β ⟨j.1 + 1, by omega⟩ * (T : ℝ)
      · exact (multi_regret_bound_cone_Ioo hK hp_nn hp_anti hlam hβ hη₀_spec hfloor_spec
          hlow hhigh hIoo).trans (hle_ρ ⟨j.1 + 1, by omega⟩ ⟨j.1, by omega⟩)
      · have hbd :=
          multi_regret_bound_cone_boundary hK hp_nn hp_anti hlam hβ hη₀_spec hlow hhigh hIoo
        dsimp only at hbd
        rw [mul_max_of_nonneg _ _ hp₀] at hbd
        exact hbd.trans (max_le (hle_ρ0 ⟨j.1, by omega⟩) (hle_ρ0 ⟨j.1 + 1, by omega⟩))

/-- Headline Section 3 uniform constant regret theorem across all initial inventories `n : ℕ`
and scaling regimes `α > 0` (`T = n / α`) for `K > 2` classes with `p₁ > ... > p_K > 0`. -/
theorem exists_uniform_multiclass_regret_bound {K : ℕ} (hK : 2 < K) {p : Fin K → ℝ}
    (hp_pos : ∀ i, 0 < p i) (hp_anti : StrictAnti p) {lam : Fin K → ℝ≥0} (hlam : ∀ i, 0 < lam i)
    {β : Fin (K - 1) → ℝ} (hβ : IsValidMultiClassThresholds K (fun i ↦ (lam i : ℝ)) β) :
    ∃ ρ_hat : ℝ, 0 < ρ_hat ∧
      ∀ (n : ℕ) (α : ℝ≥0), 0 < α → multiRegret K p lam β n ((n : ℝ≥0) / α) ≤ ρ_hat := by
  obtain ⟨ρ_hat, hρ_pos, hbound⟩ := exists_uniform_multiclass_regret_bound_horizon hK
    (fun i ↦ (hp_pos i).le) hp_anti.antitone hlam hβ
  exact ⟨ρ_hat, hρ_pos, fun n α _ ↦ hbound n ((n : ℝ≥0) / α)⟩

/-- Asymptotic optimality (`multiRegret / n → 0` as `n → ∞`) of the multi-class `β`-LT policy
for every initial inventory-to-time ratio `α : ℝ≥0`. -/
theorem tendsto_div_multiclass_regret_zero {K : ℕ} (hK : 2 < K) {p : Fin K → ℝ}
    (hp_nn : ∀ i, 0 ≤ p i) (hp_anti : Antitone p) {lam : Fin K → ℝ≥0} (hlam : ∀ i, 0 < lam i)
    {β : Fin (K - 1) → ℝ} (hβ : IsValidMultiClassThresholds K (fun i ↦ (lam i : ℝ)) β)
    (α : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ multiRegret K p lam β n ((n : ℝ≥0) / α) / (n : ℝ)) atTop (𝓝 0) := by
  obtain ⟨ρ_hat, _, hbound⟩ :=
    exists_uniform_multiclass_regret_bound_horizon hK hp_nn hp_anti hlam hβ
  have htend_upper : Tendsto (fun n : ℕ ↦ ρ_hat / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_upper
    (Eventually.of_forall fun n ↦ div_nonneg (multiRegret_nonneg hK hp_nn hp_anti lam β n _)
      (Nat.cast_nonneg n)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact div_le_div_of_nonneg_right (hbound n ((n : ℝ≥0) / α)) (Nat.cast_nonneg n)

/-- Non-vacuity witness for `exists_uniform_multiclass_regret_bound` on `K = 3` classes with
`lam = ![1, 1, 1]`, `β = ![3 / 2, 5 / 2]`, and `p = ![3, 2, 1]`. -/
theorem exists_uniform_multiclass_regret_bound_witness :
    let lam : Fin 3 → ℝ≥0 := ![1, 1, 1]
    let β : Fin (3 - 1) → ℝ := ![3 / 2, 5 / 2]
    let p : Fin 3 → ℝ := ![3, 2, 1]
    (∀ i, 0 < p i) ∧ StrictAnti p ∧ (∀ i, 0 < lam i) ∧
      IsValidMultiClassThresholds 3 (fun i ↦ (lam i : ℝ)) β ∧
      ∃ ρ_hat : ℝ, 0 < ρ_hat ∧
        ∀ (n : ℕ) (α : ℝ≥0), 0 < α → multiRegret 3 p lam β n ((n : ℝ≥0) / α) ≤ ρ_hat := by
  intro lam β p
  have hp_pos : ∀ i : Fin 3, 0 < p i := fun i ↦ by fin_cases i <;> norm_num [p]
  have hp_anti : StrictAnti p := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [p]
  have hlam : ∀ i : Fin 3, 0 < lam i := fun i ↦ by fin_cases i <;> norm_num [lam]
  have hβ : IsValidMultiClassThresholds 3 (fun i ↦ (lam i : ℝ)) β := fun j ↦ by
    fin_cases j <;> simp [Fin.sum_univ_three, lam, β] <;> norm_num
  exact ⟨hp_pos, hp_anti, hlam, hβ, exists_uniform_multiclass_regret_bound (by omega) hp_pos hp_anti
    hlam hβ⟩

end Papers.arxiv_2403_11443
