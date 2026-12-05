module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mevan Wijewardena, Michael. J Neely,
   "Multi-Player Resource-Sharing Games with Fair Reward Allocation", arXiv:2402.05300 (v4),
   https://arxiv.org/abs/2402.05300. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05300.OnlineAnytimeSetting
public import Papers.arxiv_2402_05300.OnlineTimeIndexed

/-!
# Anytime Single-Slot Concentration (Direct Time-Indexed Supermartingale Model)

Direct time-indexed optional-skipping supermartingale proof of the single-slot good-event union
bound $\mathbb{P}(G_t^c) \le 2 n \delta_t$ (`\eqref{eqn:complment_ineq}`, Section II of
Mevan Wijewardena and Michael J. Neely, *Multi-Player Resource-Sharing Games with Fair Reward
Allocation*, `arXiv:2402.05300v4`), under standard Lean axioms.

## Main results

- `Papers.arxiv_2402_05300.measureReal_anytimeGoodEvent_timeIndexed_compl_le`:
  single-slot good-event union bound $\mathbb{P}(G_t^c) \le 2 n \delta_t$ directly on adapted
  binary actions and time-indexed $1$-sub-Gaussian rewards.
-/

public section

namespace Papers.arxiv_2402_05300

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

private theorem measureReal_timeSubgaussian_pullCount_eq_ge_le' {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n T : ℕ} {W : ℕ → Ω → Fin n → ℝ}
    {α : ℕ → Ω → Fin n → ℕ} {E : Fin n → ℝ} (k : Fin n)
    (hα_le : ∀ t < T, ∀ ω, α t ω k ≤ 1)
    (hα_meas : ∀ t < T, ∀ j, Measurable (fun ω ↦ α t ω j))
    (hW_meas : ∀ t < T, ∀ j, Measurable (fun ω ↦ W t ω j))
    (hW_indep : ∀ t < T,
      IndepFun (fun ω ↦ (fun τ : Fin (t + 1) ↦ α τ ω, fun τ : Fin t ↦ W τ ω))
        (fun ω ↦ W t ω) μ)
    (hW_subG : ∀ t < T, HasSubgaussianMGF (fun ω ↦ W t ω k - E k) 1 μ)
    {t g : ℕ} (ht : t ≤ T) (hg : 0 < g) {δg : ℝ} (hδg : δg ∈ Set.Ioo (0 : ℝ) 1) :
    μ.real {ω | pullCount (fun τ ↦ α τ ω) t k = g ∧
      √(2 * Real.log (1 / δg) / (g : ℝ)) ≤
        (1 / (g : ℝ)) * ∑ τ ∈ Finset.range t, (α τ ω k : ℝ) * (W τ ω k - E k)} ≤ δg := by
  have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg
  let lam : ℝ := √(2 * Real.log (1 / δg) / (g : ℝ))
  have hlam_nn : 0 ≤ lam := Real.sqrt_nonneg _
  have hlog_pos : 0 < Real.log (1 / δg) := Real.log_pos (one_lt_div hδg.1 |>.mpr hδg.2)
  let M := pullMartingaleExp (fun τ ω ↦ α τ ω k) (fun τ ω ↦ W τ ω k) (E k) lam t
  obtain ⟨hM_int, hM_le⟩ :=
    integral_exp_pull_sub_sq_le_one k hα_le hα_meas hW_meas hW_indep hW_subG lam ht
  have hsub : {ω | pullCount (fun τ ↦ α τ ω) t k = g ∧
      lam ≤ (1 / (g : ℝ)) * ∑ τ ∈ Finset.range t, (α τ ω k : ℝ) * (W τ ω k - E k)} ⊆
      {ω | 1 / δg ≤ M ω} := by
    intro ω ⟨hg_eq, havg⟩
    simp only [Set.mem_ofPred_eq, M, pullMartingaleExp_def]
    have hsum_α : (∑ τ ∈ Finset.range t, (α τ ω k : ℝ)) = (g : ℝ) := by
      have hpc : pullCount (fun τ ↦ α τ ω) t k = g := hg_eq
      rw [pullCount_def] at hpc
      exact_mod_cast hpc
    have hsum_w : (g : ℝ) * lam ≤ ∑ τ ∈ Finset.range t, (α τ ω k : ℝ) * (W τ ω k - E k) := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hg_pos, mul_comm] at havg
      exact havg
    have hexp_ge : Real.log (1 / δg) ≤
        lam * (∑ τ ∈ Finset.range t, (α τ ω k : ℝ) * (W τ ω k - E k)) -
          (lam ^ 2 / 2) * (∑ τ ∈ Finset.range t, (α τ ω k : ℝ)) := by
      rw [hsum_α]
      have h1 : (g : ℝ) * lam ^ 2 ≤
          lam * (∑ τ ∈ Finset.range t, (α τ ω k : ℝ) * (W τ ω k - E k)) := by
        nlinarith [mul_le_mul_of_nonneg_left hsum_w hlam_nn]
      have hsq : lam ^ 2 = 2 * Real.log (1 / δg) / (g : ℝ) := Real.sq_sqrt (by positivity)
      have h2 : (g : ℝ) * lam ^ 2 - (lam ^ 2 / 2) * (g : ℝ) = Real.log (1 / δg) := by
        rw [hsq]; have := hg_pos.ne'; field_simp; ring
      linarith
    rw [← Real.exp_log (one_div_pos.mpr hδg.1)]
    exact Real.exp_le_exp.mpr hexp_ge
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω ↦ (Real.exp_pos _).le) hM_int (1 / δg)
  have h1 : (1 / δg) * μ.real {ω | 1 / δg ≤ M ω} ≤ 1 := hmarkov.trans hM_le
  have h2 : μ.real {ω | 1 / δg ≤ M ω} ≤ δg := by
    calc μ.real {ω | 1 / δg ≤ M ω}
        = δg * ((1 / δg) * μ.real {ω | 1 / δg ≤ M ω}) := by
          have := hδg.1.ne'; field_simp
      _ ≤ δg * 1 := mul_le_mul_of_nonneg_left h1 hδg.1.le
      _ = δg := mul_one δg
  exact (measureReal_mono hsub (measure_ne_top μ _)).trans h2

private theorem measureReal_timeSubgaussian_anytime_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n T : ℕ} {W : ℕ → Ω → Fin n → ℝ}
    {α : ℕ → Ω → Fin n → ℕ} {E : Fin n → ℝ} (k : Fin n)
    (hα_le : ∀ t < T, ∀ ω, α t ω k ≤ 1)
    (hα_meas : ∀ t < T, ∀ j, Measurable (fun ω ↦ α t ω j))
    (hW_meas : ∀ t < T, ∀ j, Measurable (fun ω ↦ W t ω j))
    (hW_indep : ∀ t < T,
      IndepFun (fun ω ↦ (fun τ : Fin (t + 1) ↦ α τ ω, fun τ : Fin t ↦ W τ ω))
        (fun ω ↦ W t ω) μ)
    (hW_subG : ∀ t < T, HasSubgaussianMGF (fun ω ↦ W t ω k - E k) 1 μ)
    {δt : ℝ} (hδt : δt ∈ Set.Ioo (0 : ℝ) 1) {t : ℕ} (ht : t ≤ T)
    (hN_pos : ∀ ω, 0 < pullCount (fun τ ↦ α τ ω) t k) :
    μ.real {ω | anytimeUcbBonus δt (pullCount (fun τ ↦ α τ ω) t k) ≤
      empiricalMean (fun τ ↦ α τ ω) (fun τ ↦ W τ ω) t k - E k} ≤ δt := by
  let δg : ℕ → ℝ := fun g ↦ δt / ((g : ℝ) * ((g : ℝ) + 1))
  let Eset : ℕ → Set Ω := fun g ↦ {ω | pullCount (fun τ ↦ α τ ω) t k = g ∧
    √(2 * Real.log (1 / δg g) / (g : ℝ)) ≤
      (1 / (g : ℝ)) * ∑ τ ∈ Finset.range t, (α τ ω k : ℝ) * (W τ ω k - E k)}
  have hsub : {ω | anytimeUcbBonus δt (pullCount (fun τ ↦ α τ ω) t k) ≤
      empiricalMean (fun τ ↦ α τ ω) (fun τ ↦ W τ ω) t k - E k} ⊆
      ⋃ g ∈ Finset.Icc 1 t, Eset g := by
    intro ω hω
    simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_ofPred_eq, Eset]
    let g := pullCount (fun τ ↦ α τ ω) t k
    have hg_pos_nat : 0 < g := hN_pos ω
    have hg_le : g ≤ t := calc
      g = ∑ τ ∈ Finset.range t, α τ ω k := rfl
      _ ≤ ∑ _τ ∈ Finset.range t, 1 :=
          Finset.sum_le_sum fun τ hτ ↦ hα_le τ (lt_of_lt_of_le (Finset.mem_range.mp hτ) ht) ω
      _ = t := by simp
    refine ⟨g, ⟨hg_pos_nat, hg_le⟩, rfl, ?_⟩
    have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg_pos_nat
    have hmax_eq : max 1 g = g := Nat.max_eq_right hg_pos_nat
    have hmean_eq : empiricalMean (fun τ ↦ α τ ω) (fun τ ↦ W τ ω) t k - E k =
        (1 / (g : ℝ)) * ∑ τ ∈ Finset.range t, (α τ ω k : ℝ) * (W τ ω k - E k) := by
      rw [empiricalMean_def, hmax_eq]
      have hsum_α : ∑ τ ∈ Finset.range t, (α τ ω k : ℝ) * E k = (g : ℝ) * E k := by
        rw [← Finset.sum_mul]
        have hpc : pullCount (fun τ ↦ α τ ω) t k = g := rfl
        rw [pullCount_def] at hpc
        have hcast : (∑ τ ∈ Finset.range t, (α τ ω k : ℝ)) = (g : ℝ) := by exact_mod_cast hpc
        rw [hcast]
      have hsub_sum : ∑ τ ∈ Finset.range t, (α τ ω k : ℝ) * (W τ ω k - E k) =
          (∑ τ ∈ Finset.range t, (α τ ω k : ℝ) * W τ ω k) - (g : ℝ) * E k := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, hsum_α]
      rw [hsub_sum, mul_sub, one_div, inv_mul_cancel_left₀ hg_pos.ne']
    have hbon_eq : √(2 * Real.log (1 / δg g) / (g : ℝ)) = anytimeUcbBonus δt g := by
      rw [anytimeUcbBonus_eq]; dsimp only [δg]; rw [one_div_div]
    rw [hbon_eq, ← hmean_eq]
    exact hω
  have hδg_mem : ∀ g ∈ Finset.Icc 1 t, δg g ∈ Set.Ioo (0 : ℝ) 1 := fun g hg ↦ by
    obtain ⟨hg1, _⟩ := Finset.mem_Icc.mp hg
    have hg_real : (1 : ℝ) ≤ (g : ℝ) := Nat.one_le_cast.mpr hg1
    have hden_gt : (1 : ℝ) < (g : ℝ) * ((g : ℝ) + 1) := by nlinarith
    refine ⟨div_pos hδt.1 (by positivity), ?_⟩
    dsimp only [δg]; rw [div_lt_one (by linarith)]; exact hδt.2.trans hden_gt
  have hsum_δg : ∑ g ∈ Finset.Icc 1 t, δg g ≤ δt := by
    have hbij : ∑ g ∈ Finset.Icc 1 t, δg g =
        δt * ∑ m ∈ Finset.range t, (1 / (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun g _ ↦ g - 1) ?_ ?_ ?_ ?_
      · intro g hg; rw [Finset.mem_Icc] at hg; rw [Finset.mem_range]; omega
      · intro g₁ hg₁ g₂ hg₂ h; rw [Finset.mem_Icc] at hg₁ hg₂; omega
      · intro m hm; rw [Finset.mem_range] at hm
        exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
      · intro g hg; rw [Finset.mem_Icc] at hg
        have h2 : (g - 1 + 1 : ℕ) = g := Nat.sub_add_cancel hg.1
        dsimp only [δg]; rw [h2]; ring
    have htel : ∑ m ∈ Finset.range t,
        (1 / (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1))) = 1 - 1 / ((t : ℝ) + 1) := by
      clear hsub hδg_mem hbij hα_le hα_meas hW_meas hW_indep hW_subG ht hN_pos
      induction t with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        have h1 : ((N : ℝ) + 1) ≠ 0 := by positivity
        have h2 : (((N + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
        push_cast; field_simp; ring
    rw [hbij, htel]
    have hinv_nn : 0 ≤ 1 / ((t : ℝ) + 1) := by positivity
    nlinarith [hδt.1]
  calc μ.real {ω | anytimeUcbBonus δt (pullCount (fun τ ↦ α τ ω) t k) ≤
        empiricalMean (fun τ ↦ α τ ω) (fun τ ↦ W τ ω) t k - E k}
      ≤ μ.real (⋃ g ∈ Finset.Icc 1 t, Eset g) := measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ g ∈ Finset.Icc 1 t, μ.real (Eset g) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ g ∈ Finset.Icc 1 t, δg g := Finset.sum_le_sum fun g hg ↦
        measureReal_timeSubgaussian_pullCount_eq_ge_le' k hα_le hα_meas hW_meas hW_indep hW_subG
          ht (Finset.mem_Icc.mp hg).1 (hδg_mem g hg)
    _ ≤ δt := hsum_δg

/-- **Single-slot good-event union bound (direct time-indexed supermartingale model)**:
under adapted binary actions with $n_k(t) \ge 1$ and time-indexed $1$-sub-Gaussian rewards
independent of past history, the complement of the single-slot good event $G_t$ has probability
at most $2 n \delta_t$. -/
theorem measureReal_anytimeGoodEvent_timeIndexed_compl_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n r T : ℕ} {δ : ℕ → ℝ} {t : ℕ} (ht : t < T)
    (hδt : δ (t + 1) ∈ Set.Ioo (0 : ℝ) 1) {E : Fin n → ℝ} {W : ℕ → Ω → Fin n → ℝ}
    {α : ℕ → Ω → Fin n → ℕ}
    (hα_mem : ∀ τ < T, ∀ ω, α τ ω ∈ actionSet n 1 r)
    (hN_pos : ∀ k ω, 0 < pullCount (fun τ ↦ α τ ω) t k)
    (hα_meas : ∀ τ < T, ∀ j, Measurable (fun ω ↦ α τ ω j))
    (hW_meas : ∀ τ < T, ∀ j, Measurable (fun ω ↦ W τ ω j))
    (hW_indep : ∀ τ < T,
      IndepFun (fun ω ↦ (fun s : Fin (τ + 1) ↦ α s ω, fun s : Fin τ ↦ W s ω))
        (fun ω ↦ W τ ω) μ)
    (hW_subG : ∀ τ < T, ∀ k, HasSubgaussianMGF (fun ω ↦ W τ ω k - E k) 1 μ) :
    let Etilde : Fin n → Ω → ℝ := fun k ω ↦
      anytimeUcbEstimateVec (fun τ ↦ α τ ω) (fun τ ↦ W τ ω) δ t k
    let N : Fin n → Ω → ℕ := fun k ω ↦ pullCount (fun τ ↦ α τ ω) t k
    μ.real (anytimeGoodEvent (δ (t + 1)) E Etilde N)ᶜ ≤ 2 * (n : ℝ) * δ (t + 1) := by
  intro Etilde N
  have hupp : ∀ k : Fin n,
      μ.real {ω | E k ≤ Etilde k ω - 2 * anytimeUcbBonus (δ (t + 1)) (N k ω)} ≤ δ (t + 1) := by
    intro k
    have hsub : {ω | E k ≤ Etilde k ω - 2 * anytimeUcbBonus (δ (t + 1)) (N k ω)} ⊆
        {ω | anytimeUcbBonus (δ (t + 1)) (N k ω) ≤
          empiricalMean (fun τ ↦ α τ ω) (fun τ ↦ W τ ω) t k - E k} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Etilde, anytimeUcbEstimateVec_apply, anytimeUcbEstimate_eq,
        N] at hω ⊢
      linarith
    exact (measureReal_mono hsub (measure_ne_top μ _)).trans
      (measureReal_timeSubgaussian_anytime_ge_le k (fun τ hτ ω ↦ (hα_mem τ hτ ω).1 k) hα_meas
        hW_meas hW_indep (fun τ hτ ↦ hW_subG τ hτ k) hδt ht.le (hN_pos k))
  have hlow : ∀ k : Fin n, μ.real {ω | Etilde k ω ≤ E k} ≤ δ (t + 1) := by
    intro k
    let W' : ℕ → Ω → Fin n → ℝ := fun τ ω j ↦ -W τ ω j
    let E' : Fin n → ℝ := fun j ↦ -E j
    have hW'_meas : ∀ τ < T, ∀ j, Measurable (fun ω ↦ W' τ ω j) :=
      fun τ hτ j ↦ (hW_meas τ hτ j).neg
    have hW'_indep : ∀ τ < T,
        IndepFun (fun ω ↦ (fun s : Fin (τ + 1) ↦ α s ω, fun s : Fin τ ↦ W' s ω))
          (fun ω ↦ W' τ ω) μ := fun τ hτ ↦ by
      have hm1 : Measurable (fun h : (Fin (τ + 1) → Fin n → ℕ) × (Fin τ → Fin n → ℝ) ↦
          (h.1, fun s j ↦ -h.2 s j)) :=
        measurable_fst.prodMk (measurable_pi_iff.mpr fun s ↦ measurable_pi_iff.mpr fun j ↦
          measurable_neg.comp ((measurable_pi_apply j).comp
            ((measurable_pi_apply s).comp measurable_snd)))
      have hm2 : Measurable (fun w : Fin n → ℝ ↦ fun j ↦ -w j) :=
        measurable_pi_iff.mpr fun j ↦ measurable_neg.comp (measurable_pi_apply j)
      exact (hW_indep τ hτ).comp hm1 hm2
    have hW'_subG : ∀ τ < T, HasSubgaussianMGF (fun ω ↦ W' τ ω k - E' k) 1 μ := fun τ hτ ↦ by
      have heq : (fun ω ↦ W' τ ω k - E' k) = fun ω ↦ -(W τ ω k - E k) := by
        ext ω; simp only [W', E']; ring
      rw [heq]; exact (hW_subG τ hτ k).neg
    have hsub : {ω | Etilde k ω ≤ E k} ⊆
        {ω | anytimeUcbBonus (δ (t + 1)) (N k ω) ≤
          empiricalMean (fun τ ↦ α τ ω) (fun τ ↦ W' τ ω) t k - E' k} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Etilde, anytimeUcbEstimateVec_apply, anytimeUcbEstimate_eq,
        empiricalMean_def, W', E', mul_neg, Finset.sum_neg_distrib, N] at hω ⊢
      linarith
    exact (measureReal_mono hsub (measure_ne_top μ _)).trans
      (measureReal_timeSubgaussian_anytime_ge_le k (fun τ hτ ω ↦ (hα_mem τ hτ ω).1 k) hα_meas
        hW'_meas hW'_indep hW'_subG hδt ht.le (hN_pos k))
  have hsub : (anytimeGoodEvent (δ (t + 1)) E Etilde N)ᶜ ⊆
      ⋃ k : Fin n, ({ω | Etilde k ω ≤ E k} ∪
        {ω | E k ≤ Etilde k ω - 2 * anytimeUcbBonus (δ (t + 1)) (N k ω)}) := by
    intro ω hω
    simp only [Set.mem_compl_iff, mem_anytimeGoodEvent_iff, not_forall, not_and_or,
      not_lt] at hω
    rcases hω with ⟨k, hk⟩
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
    exact ⟨k, hk⟩
  calc μ.real (anytimeGoodEvent (δ (t + 1)) E Etilde N)ᶜ
      ≤ μ.real (⋃ k : Fin n, ({ω | Etilde k ω ≤ E k} ∪
          {ω | E k ≤ Etilde k ω - 2 * anytimeUcbBonus (δ (t + 1)) (N k ω)})) :=
        measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ k : Fin n, μ.real ({ω | Etilde k ω ≤ E k} ∪
          {ω | E k ≤ Etilde k ω - 2 * anytimeUcbBonus (δ (t + 1)) (N k ω)}) :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ k : Fin n, (μ.real {ω | Etilde k ω ≤ E k} +
          μ.real {ω | E k ≤ Etilde k ω - 2 * anytimeUcbBonus (δ (t + 1)) (N k ω)}) :=
        Finset.sum_le_sum fun k _ ↦ measureReal_union_le _ _
    _ ≤ ∑ _k : Fin n, (δ (t + 1) + δ (t + 1)) :=
        Finset.sum_le_sum fun k _ ↦ add_le_add (hlow k) (hupp k)
    _ = 2 * (n : ℝ) * δ (t + 1) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end Papers.arxiv_2402_05300

end
