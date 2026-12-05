module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Lanchier, Max Mercer, "Limiting
   behavior of a kindness model", arXiv:2402.02579, https://arxiv.org/abs/2402.02579. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02579.Convergence

/-!
# Optional Stopping Bound (Lemma 7) and Limiting Behavior of the Kindness Model (Theorem 1)

This module proves Lemma 7 (`\label{lem:ost}`) and the main theorem Theorem 1
(`\label{th:kindness}`) of Lanchier and Mercer for the continuous-time kindness model on a finite
connected nontrivial simple graph $G = (V, E)$ with $0 \le \mu_- < \mu_+ \le 1$:

1. With probability one under `kindnessMeasure G`, $\xi_t \to +\mathbf{1}_V$ or
   $\xi_t \to -\mathbf{1}_V$.
2. For all $0 < \varepsilon < 1/2$, there exists $c_\varepsilon > 1$ (which can be chosen
   uniformly in the graph $G$) such that
   $$\mathbb{P}(T_\varepsilon^- < T_\varepsilon^+) \le c_\varepsilon^{-\varepsilon |V| / 2}.$$

We also establish the large-population exponential decay $c_\varepsilon^{-\varepsilon N / 2} \to 0$
as $N \to \infty$ and instantiate the hypotheses jointly on the concrete connected network on
`Fin 3`, alongside sharpness checks at the boundary $\mu_- = \mu_+$.

## Main declarations

* `Papers.«arxiv-2402.02579».exitTime_eq_min`: decomposition
  $T_\varepsilon = \min(T_\varepsilon^-, T_\varepsilon^+)$.
* `Papers.«arxiv-2402.02579».exists_exp_decay_hitLower_lt_hitUpper_uniform`: uniform-in-graph
  exponential tail bound
  $\mathbb{P}(T_\varepsilon^- < T_\varepsilon^+) \le c_\varepsilon^{-\varepsilon |V| / 2}$.
* `Papers.«arxiv-2402.02579».exists_exp_decay_hitLower_lt_hitUpper`: per-graph exponential tail
  bound (Lemma 7, `\label{lem:ost}`).
* `Papers.«arxiv-2402.02579».kindness_limiting_behavior`: main theorem on almost sure consensus
  and exponential decay of $T_\varepsilon^- < T_\varepsilon^+$ (Theorem 1, `\label{th:kindness}`).
* `Papers.«arxiv-2402.02579».tendsto_exp_decay_bound_atTop_zero`: large-population exponential
  vanishing $c_\varepsilon^{-\varepsilon N / 2} \to 0$ as $N \to \infty$.

## Source correspondence

* `kindness.tex`, Section 1, Theorem 1 (`\label{th:kindness}`,
  lines 94–101): almost sure convergence to $\pm \mathbf{1}_V$ and exponential upper bound on
  $P(T_\varepsilon^- < T_\varepsilon^+)$.
* `kindness.tex`, Section 2, Lemma 7 (`\label{lem:ost}`,
  lines 250–284): optional stopping bound on $p_\varepsilon^- = P(T_\varepsilon = T_\varepsilon^-)$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal Nat

namespace Papers.arxiv_2402_02579

/-! ### Section 1: Hitting Time Decomposition, Right-Constant Exit Value, and Stopped Expectation -/

/-- The exit time $T_\varepsilon$ is the minimum of the lower hitting time $T_\varepsilon^-$ and
the upper hitting time $T_\varepsilon^+$. -/
theorem exitTime_eq_min {V : Type*} [Fintype V] (G : SimpleGraph V) (μ_neg μ_pos ε : ℝ)
    (ω : KindnessSample G) :
    exitTime G μ_neg μ_pos ε ω =
      min (hitLowerTime G μ_neg μ_pos ε ω) (hitUpperTime G μ_neg μ_pos ε ω) := by
  rw [exitTime_def, hitLowerTime_def, hitUpperTime_def]
  let A : Set ℝ := Set.Iio (-ε * (Fintype.card V : ℝ))
  let B : Set ℝ := Set.Ioi ((1 - ε) * (Fintype.card V : ℝ))
  let SA : Set ℝ≥0 := {t : ℝ≥0 | t ≥ 0 ∧ totalKindness G μ_neg μ_pos t ω ∈ A}
  let SB : Set ℝ≥0 := {t : ℝ≥0 | t ≥ 0 ∧ totalKindness G μ_neg μ_pos t ω ∈ B}
  have hset : {t : ℝ≥0 | t ≥ 0 ∧ totalKindness G μ_neg μ_pos t ω ∈ A ∪ B} = SA ∪ SB := by
    ext t; simp [SA, SB, and_or_left]
  rw [MeasureTheory.hittingAfter, MeasureTheory.hittingAfter, MeasureTheory.hittingAfter]
  by_cases hA : ∃ t ≥ (0 : ℝ≥0), totalKindness G μ_neg μ_pos t ω ∈ A
  · by_cases hB : ∃ t ≥ (0 : ℝ≥0), totalKindness G μ_neg μ_pos t ω ∈ B
    · have hAB : ∃ t ≥ (0 : ℝ≥0), totalKindness G μ_neg μ_pos t ω ∈ A ∪ B := by
        obtain ⟨t, ht0, htA⟩ := hA; exact ⟨t, ht0, Or.inl htA⟩
      rw [ite_eq_left hAB, ite_eq_left hA, ite_eq_left hB, ← WithTop.coe_min]
      congr 1
      change sInf {t : ℝ≥0 | t ≥ 0 ∧ totalKindness G μ_neg μ_pos t ω ∈ A ∪ B} =
        min (sInf SA) (sInf SB)
      rw [hset]
      exact csInf_union ⟨0, fun _ hx ↦ hx.1⟩ hA ⟨0, fun _ hx ↦ hx.1⟩ hB
    · have hAB : ∃ t ≥ (0 : ℝ≥0), totalKindness G μ_neg μ_pos t ω ∈ A ∪ B := by
        obtain ⟨t, ht0, htA⟩ := hA; exact ⟨t, ht0, Or.inl htA⟩
      have hSB : SB = ∅ := Set.eq_empty_of_forall_notMem fun t ht ↦ hB ⟨t, ht.1, ht.2⟩
      rw [ite_eq_left hAB, ite_eq_left hA, ite_eq_right hB, min_eq_left le_top]
      congr 1
      change sInf {t : ℝ≥0 | t ≥ 0 ∧ totalKindness G μ_neg μ_pos t ω ∈ A ∪ B} = sInf SA
      rw [hset, hSB, Set.union_empty]
  · by_cases hB : ∃ t ≥ (0 : ℝ≥0), totalKindness G μ_neg μ_pos t ω ∈ B
    · have hAB : ∃ t ≥ (0 : ℝ≥0), totalKindness G μ_neg μ_pos t ω ∈ A ∪ B := by
        obtain ⟨t, ht0, htB⟩ := hB; exact ⟨t, ht0, Or.inr htB⟩
      have hSA : SA = ∅ := Set.eq_empty_of_forall_notMem fun t ht ↦ hA ⟨t, ht.1, ht.2⟩
      rw [ite_eq_left hAB, ite_eq_right hA, ite_eq_left hB, min_eq_right le_top]
      congr 1
      change sInf {t : ℝ≥0 | t ≥ 0 ∧ totalKindness G μ_neg μ_pos t ω ∈ A ∪ B} = sInf SB
      rw [hset, hSA, Set.empty_union]
    · have hAB : ¬ ∃ t ≥ (0 : ℝ≥0), totalKindness G μ_neg μ_pos t ω ∈ A ∪ B := by
        rintro ⟨t, ht0, htA | htB⟩
        · exact hA ⟨t, ht0, htA⟩
        · exact hB ⟨t, ht0, htB⟩
      rw [ite_eq_right hAB, ite_eq_right hA, ite_eq_right hB, min_self]

private theorem totalKindness_eq_of_mem_nhdsGE {V : Type*} [Fintype V] (G : SimpleGraph V)
    (μ_neg μ_pos : ℝ) (t : ℝ≥0) (ω : KindnessSample G) :
    ∀ᶠ u in 𝓝[≥] t, totalKindness G μ_neg μ_pos u ω = totalKindness G μ_neg μ_pos t ω := by
  filter_upwards [eventually_networkJumpCount_eq_nhdsGE G t ω] with u hu
  simp only [totalKindness_def, kindnessProcess_def, hu]

private theorem hitLowerTime_lt_top_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    (μ_neg μ_pos ε : ℝ) (ω : KindnessSample G) :
    hitLowerTime G μ_neg μ_pos ε ω < ⊤ ↔
      ∃ t : ℝ≥0, totalKindness G μ_neg μ_pos t ω < -ε * (Fintype.card V : ℝ) := by
  rw [hitLowerTime_def, MeasureTheory.hittingAfter]
  split_ifs with hex
  · exact ⟨fun _ ↦ by obtain ⟨t, _, ht⟩ := hex; exact ⟨t, ht⟩, fun _ ↦ WithTop.coe_lt_top _⟩
  · exact ⟨fun h ↦ (not_top_lt h).elim, fun ⟨t, ht⟩ ↦ (hex ⟨t, t.2, ht⟩).elim⟩

private theorem totalKindness_exitTime_lt_neg_mul_of_hitLower_lt_hitUpper {V : Type*} [Fintype V]
    (G : SimpleGraph V) (μ_neg μ_pos ε : ℝ) {ω : KindnessSample G}
    (hlt : hitLowerTime G μ_neg μ_pos ε ω < hitUpperTime G μ_neg μ_pos ε ω) :
    exitTime G μ_neg μ_pos ε ω < ⊤ ∧
      totalKindness G μ_neg μ_pos (exitTime G μ_neg μ_pos ε ω).untopA ω <
        -ε * (Fintype.card V : ℝ) := by
  have hlow_lt_top : hitLowerTime G μ_neg μ_pos ε ω < ⊤ := lt_of_lt_of_le hlt le_top
  have hexit_eq : exitTime G μ_neg μ_pos ε ω = hitLowerTime G μ_neg μ_pos ε ω := by
    rw [exitTime_eq_min, min_eq_left hlt.le]
  refine ⟨hexit_eq ▸ hlow_lt_top, ?_⟩
  rw [hexit_eq]
  obtain ⟨t₀, ht₀⟩ := (hitLowerTime_lt_top_iff G μ_neg μ_pos ε ω).mp hlow_lt_top
  have hex : ∃ t ≥ (0 : ℝ≥0), totalKindness G μ_neg μ_pos t ω ∈
      Set.Iio (-ε * (Fintype.card V : ℝ)) := ⟨t₀, t₀.2, ht₀⟩
  have hlow_coe : hitLowerTime G μ_neg μ_pos ε ω =
      ((sInf {t : ℝ≥0 | t ≥ 0 ∧ totalKindness G μ_neg μ_pos t ω ∈
        Set.Iio (-ε * (Fintype.card V : ℝ))} : ℝ≥0) : WithTop ℝ≥0) := by
    rw [hitLowerTime_def, MeasureTheory.hittingAfter, ite_eq_left hex]
  set τ : ℝ≥0 := sInf {t : ℝ≥0 | t ≥ 0 ∧
    totalKindness G μ_neg μ_pos t ω ∈ Set.Iio (-ε * (Fintype.card V : ℝ))}
  have huntop : (hitLowerTime G μ_neg μ_pos ε ω).untopA = τ := by
    rw [hlow_coe]
    rfl
  rw [huntop]
  have hev := totalKindness_eq_of_mem_nhdsGE G μ_neg μ_pos τ ω
  obtain ⟨U, hU_open, hτ_mem, hU_sub⟩ := mem_nhdsWithin.mp hev
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hU_open τ hτ_mem
  let S : Set ℝ≥0 := {t : ℝ≥0 | t ≥ 0 ∧
    totalKindness G μ_neg μ_pos t ω ∈ Set.Iio (-ε * (Fintype.card V : ℝ))}
  have hS_ne : S.Nonempty := ⟨t₀, t₀.2, ht₀⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hx ↦ hx.1⟩
  have hlt_add : sInf S < τ + ⟨r / 2, by positivity⟩ := by
    change τ < τ + ⟨r / 2, by positivity⟩
    exact lt_add_of_pos_right τ (by change (0 : ℝ) < r / 2; linarith)
  obtain ⟨u, hu_mem, hu_lt⟩ := (csInf_lt_iff hS_bdd hS_ne).mp hlt_add
  have hτ_le_u : τ ≤ u := csInf_le hS_bdd hu_mem
  have hu_dist : dist u τ < r := by
    rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hτ_le_u))]
    have hu_coe : (u : ℝ) < (τ : ℝ) + r / 2 := hu_lt
    linarith
  have hu_eq : totalKindness G μ_neg μ_pos u ω = totalKindness G μ_neg μ_pos τ ω :=
    hU_sub ⟨hball hu_dist, hτ_le_u⟩
  rw [← hu_eq]
  exact hu_mem.2

private theorem measurable_hitLowerTime {V : Type*} [Fintype V] (G : SimpleGraph V)
    {μ_neg μ_pos : ℝ} (hμ_neg : μ_neg ∈ Set.Icc (0 : ℝ) 1) (hμ_pos : μ_pos ∈ Set.Icc (0 : ℝ) 1)
    (ε : ℝ) :
    Measurable (hitLowerTime G μ_neg μ_pos ε) := by
  have hstop : MeasureTheory.IsStoppingTime (kindnessFiltration G)
      (hitLowerTime G μ_neg μ_pos ε) := by
    rw [hitLowerTime_def]
    exact isStoppingTime_hittingAfter_subordinateProcess
      (isMarksPrefixProcess_discreteTotalKindness G hμ_neg hμ_pos) measurableSet_Iio
  refine measurable_of_Iic fun a ↦ ?_
  cases a with
  | top =>
    have huniv : hitLowerTime G μ_neg μ_pos ε ⁻¹' Set.Iic ⊤ = Set.univ := by
      ext ω; simp
    rw [huniv]
    exact MeasurableSet.univ
  | coe t =>
    exact (kindnessFiltration G).le t _ (hstop t)

private theorem measurable_hitUpperTime {V : Type*} [Fintype V] (G : SimpleGraph V)
    {μ_neg μ_pos : ℝ} (hμ_neg : μ_neg ∈ Set.Icc (0 : ℝ) 1) (hμ_pos : μ_pos ∈ Set.Icc (0 : ℝ) 1)
    (ε : ℝ) :
    Measurable (hitUpperTime G μ_neg μ_pos ε) := by
  have hstop : MeasureTheory.IsStoppingTime (kindnessFiltration G)
      (hitUpperTime G μ_neg μ_pos ε) := by
    rw [hitUpperTime_def]
    exact isStoppingTime_hittingAfter_subordinateProcess
      (isMarksPrefixProcess_discreteTotalKindness G hμ_neg hμ_pos) measurableSet_Ioi
  refine measurable_of_Iic fun a ↦ ?_
  cases a with
  | top =>
    have huniv : hitUpperTime G μ_neg μ_pos ε ⁻¹' Set.Iic ⊤ = Set.univ := by
      ext ω; simp
    rw [huniv]
    exact MeasurableSet.univ
  | coe t =>
    exact (kindnessFiltration G).le t _ (hstop t)

private theorem measurableSet_hitLower_lt_hitUpper {V : Type*} [Fintype V] (G : SimpleGraph V)
    {μ_neg μ_pos : ℝ} (hμ_neg : μ_neg ∈ Set.Icc (0 : ℝ) 1) (hμ_pos : μ_pos ∈ Set.Icc (0 : ℝ) 1)
    (ε : ℝ) :
    MeasurableSet {ω : KindnessSample G |
      hitLowerTime G μ_neg μ_pos ε ω < hitUpperTime G μ_neg μ_pos ε ω} :=
  measurableSet_lt (measurable_hitLowerTime G hμ_neg hμ_pos ε)
    (measurable_hitUpperTime G hμ_neg hμ_pos ε)

private noncomputable def stoppedTiltAtExit {V : Type*} [Fintype V] (G : SimpleGraph V)
    (μ_neg μ_pos ε c : ℝ) (ω : KindnessSample G) : ℝ :=
  if exitTime G μ_neg μ_pos ε ω < ⊤ then
    c ^ (-totalKindness G μ_neg μ_pos (exitTime G μ_neg μ_pos ε ω).untopA ω)
  else 0

private theorem tendsto_stoppedTilt_atTop_of_exitTime_lt_top {V : Type*} [Fintype V]
    (G : SimpleGraph V) (μ_neg μ_pos ε c : ℝ) {ω : KindnessSample G}
    (hτ : exitTime G μ_neg μ_pos ε ω < ⊤) :
    Filter.Tendsto
      (fun k : ℕ ↦ c ^ (-stoppedTotalKindness G μ_neg μ_pos ε (k : ℝ≥0) ω))
      atTop (𝓝 (stoppedTiltAtExit G μ_neg μ_pos ε c ω)) := by
  have hne : exitTime G μ_neg μ_pos ε ω ≠ ⊤ := lt_top_iff_ne_top.mp hτ
  have hcoe : (((exitTime G μ_neg μ_pos ε ω).untopA : ℝ≥0) : WithTop ℝ≥0) =
      exitTime G μ_neg μ_pos ε ω := by
    rw [WithTop.untopA_eq_untop hne, WithTop.coe_untop]
  obtain ⟨K, hK⟩ := exists_nat_ge ((exitTime G μ_neg μ_pos ε ω).untopA : ℝ)
  refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦ ?_
  have hle_nnreal : (exitTime G μ_neg μ_pos ε ω).untopA ≤ (k : ℝ≥0) := by
    rw [← NNReal.coe_le_coe, NNReal.coe_natCast]
    exact hK.trans (Nat.cast_le.mpr hk)
  have hle_top : exitTime G μ_neg μ_pos ε ω ≤ ((k : ℝ≥0) : WithTop ℝ≥0) := by
    rw [← hcoe]
    exact WithTop.coe_le_coe.mpr hle_nnreal
  have hstop_eq : stoppedTotalKindness G μ_neg μ_pos ε (k : ℝ≥0) ω =
      totalKindness G μ_neg μ_pos (exitTime G μ_neg μ_pos ε ω).untopA ω := by
    rw [stoppedTotalKindness_def]
    exact MeasureTheory.stoppedProcess_eq_of_ge (i := (k : ℝ≥0)) hle_top
  simp only [stoppedTiltAtExit, ite_eq_left hτ, hstop_eq]

private theorem integral_stoppedTiltAtExit_le {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {μ_neg μ_pos : ℝ}
    (hμ_neg : μ_neg ∈ Set.Icc (0 : ℝ) 1) (hμ_pos : μ_pos ∈ Set.Icc (0 : ℝ) 1)
    (hμ : μ_neg < μ_pos) {ε c : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (hc₁ : 1 < c) (hc₂ : c ≤ Real.exp ((μ_pos - μ_neg) / 3)) :
    (∫ ω, stoppedTiltAtExit G μ_neg μ_pos ε c ω ∂kindnessMeasure G) ≤
      ((c ^ 2 - 1) / (2 * c * Real.log c)) ^ Fintype.card V := by
  have hc₀ : 0 < c := by linarith
  have hsup := stoppedTilt_supermartingale G hμ_neg hμ_pos ε hc₁ hc₂
  let F : ℕ → KindnessSample G → ℝ :=
    fun k ω ↦ c ^ (-stoppedTotalKindness G μ_neg μ_pos ε (k : ℝ≥0) ω)
  have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) (kindnessMeasure G) := fun k ↦
    ((hsup.stronglyAdapted (k : ℝ≥0)).mono
      ((kindnessFiltration G).le (k : ℝ≥0))).aestronglyMeasurable
  have hF_bound : ∀ k : ℕ, ∀ᵐ ω ∂kindnessMeasure G, ‖F k ω‖ ≤ c ^ (Fintype.card V : ℝ) := by
    intro k
    refine Eventually.of_forall fun ω ↦ ?_
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hc₀ _)]
    have habs : |stoppedTotalKindness G μ_neg μ_pos ε (k : ℝ≥0) ω| ≤ (Fintype.card V : ℝ) := by
      rw [stoppedTotalKindness_def, MeasureTheory.stoppedProcess]
      exact abs_totalKindness_le_card G hμ_neg hμ_pos _ ω
    exact Real.rpow_le_rpow_of_exponent_le hc₁.le (by linarith [(abs_le.mp habs).1])
  have hF_lim : ∀ᵐ ω ∂kindnessMeasure G,
      Filter.Tendsto (fun k : ℕ ↦ F k ω) atTop (𝓝 (stoppedTiltAtExit G μ_neg μ_pos ε c ω)) := by
    filter_upwards [ae_exitTime_lt_top hG hμ_neg hμ_pos hμ hε₀ hε₁] with ω hτ
    exact tendsto_stoppedTilt_atTop_of_exitTime_lt_top G μ_neg μ_pos ε c hτ
  have hint_tend : Filter.Tendsto (fun k : ℕ ↦ ∫ ω, F k ω ∂kindnessMeasure G) atTop
      (𝓝 (∫ ω, stoppedTiltAtExit G μ_neg μ_pos ε c ω ∂kindnessMeasure G)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ c ^ (Fintype.card V : ℝ))
      hF_meas (integrable_const _) hF_bound hF_lim
  have hF_zero : (∫ ω, F 0 ω ∂kindnessMeasure G) =
      ((c ^ 2 - 1) / (2 * c * Real.log c)) ^ Fintype.card V := by
    have heq0 : F 0 = fun ω ↦ c ^ (- ∑ x : V, initialKindness G ω x) := by
      funext ω
      dsimp only [F]
      rw [Nat.cast_zero, stoppedTotalKindness_def,
        MeasureTheory.stoppedProcess_eq_of_le (i := (0 : ℝ≥0))
          (bot_le : ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ _),
        totalKindness_def, kindnessProcess_zero, configSum_def]
    rw [heq0, integral_rpow_neg_sum_initialKindness G hc₁]
  have hF_le : ∀ k : ℕ, (∫ ω, F k ω ∂kindnessMeasure G) ≤
      ((c ^ 2 - 1) / (2 * c * Real.log c)) ^ Fintype.card V := by
    intro k
    rw [← hF_zero]
    have hset := hsup.setIntegral_le (i := (0 : ℝ≥0)) (j := (k : ℝ≥0))
      (k : ℝ≥0).2 MeasurableSet.univ
    dsimp only [F]
    simpa only [Measure.restrict_univ, Nat.cast_zero] using hset
  exact le_of_tendsto' hint_tend hF_le

/-! ### Section 2: Exponential Tail Bound via Optional Stopping (Lemma 7) -/

/-- Explicit exponential upper bound on $\mathbb{P}(T_\varepsilon^- < T_\varepsilon^+)$ for any
tilt parameter $c$ satisfying $1 < c \le \exp((\mu_+ - \mu_-)/3)$ and
$(c^2 - 1)/(2c \ln c) \le c^{\varepsilon / 2}$. -/
theorem prob_hitLower_lt_hitUpper_le_of_bounds {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {μ_neg μ_pos : ℝ}
    (hμ_neg : μ_neg ∈ Set.Icc (0 : ℝ) 1) (hμ_pos : μ_pos ∈ Set.Icc (0 : ℝ) 1)
    (hμ : μ_neg < μ_pos) {ε c : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (hc₁ : 1 < c) (hc₂ : c ≤ Real.exp ((μ_pos - μ_neg) / 3))
    (hc₃ : (c ^ 2 - 1) / (2 * c * Real.log c) ≤ c ^ (ε / 2)) :
    (kindnessMeasure G).real
        {ω : KindnessSample G |
          hitLowerTime G μ_neg μ_pos ε ω < hitUpperTime G μ_neg μ_pos ε ω} ≤
      c ^ (-ε * (Fintype.card V : ℝ) / 2) := by
  have hc₀ : 0 < c := by linarith
  let E : Set (KindnessSample G) :=
    {ω | hitLowerTime G μ_neg μ_pos ε ω < hitUpperTime G μ_neg μ_pos ε ω}
  have hE_meas : MeasurableSet E := measurableSet_hitLower_lt_hitUpper G hμ_neg hμ_pos ε
  have hZ_nonneg : ∀ ω, 0 ≤ stoppedTiltAtExit G μ_neg μ_pos ε c ω := by
    intro ω
    dsimp only [stoppedTiltAtExit]
    by_cases hτ : exitTime G μ_neg μ_pos ε ω < ⊤
    · rw [ite_eq_left hτ]
      exact (Real.rpow_pos_of_pos hc₀ _).le
    · rw [ite_eq_right hτ]
  have hZ_int : Integrable (stoppedTiltAtExit G μ_neg μ_pos ε c) (kindnessMeasure G) := by
    have hsup := stoppedTilt_supermartingale G hμ_neg hμ_pos ε hc₁ hc₂
    let F : ℕ → KindnessSample G → ℝ :=
      fun k ω ↦ c ^ (-stoppedTotalKindness G μ_neg μ_pos ε (k : ℝ≥0) ω)
    have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) (kindnessMeasure G) := fun k ↦
      ((hsup.stronglyAdapted (k : ℝ≥0)).mono
        ((kindnessFiltration G).le (k : ℝ≥0))).aestronglyMeasurable
    have hF_lim : ∀ᵐ ω ∂kindnessMeasure G,
        Filter.Tendsto (fun k : ℕ ↦ F k ω) atTop (𝓝 (stoppedTiltAtExit G μ_neg μ_pos ε c ω)) := by
      filter_upwards [ae_exitTime_lt_top hG hμ_neg hμ_pos hμ hε₀ hε₁] with ω hτ
      exact tendsto_stoppedTilt_atTop_of_exitTime_lt_top G μ_neg μ_pos ε c hτ
    refine Integrable.of_bound
      (aestronglyMeasurable_of_tendsto_ae atTop hF_meas hF_lim)
      (c ^ (Fintype.card V : ℝ)) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hZ_nonneg ω)]
    dsimp only [stoppedTiltAtExit]
    by_cases hτ : exitTime G μ_neg μ_pos ε ω < ⊤
    · rw [ite_eq_left hτ]
      have habs := abs_totalKindness_le_card G hμ_neg hμ_pos
        (exitTime G μ_neg μ_pos ε ω).untopA ω
      exact Real.rpow_le_rpow_of_exponent_le hc₁.le (by linarith [(abs_le.mp habs).1])
    · rw [ite_eq_right hτ]
      exact (Real.rpow_pos_of_pos hc₀ _).le
  have hind_le : E.indicator (fun _ ↦ c ^ (ε * (Fintype.card V : ℝ))) ≤
      stoppedTiltAtExit G μ_neg μ_pos ε c := by
    intro ω
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]
      obtain ⟨hτ, hX_lt⟩ :=
        totalKindness_exitTime_lt_neg_mul_of_hitLower_lt_hitUpper G μ_neg μ_pos ε hω
      dsimp only [stoppedTiltAtExit]
      rw [ite_eq_left hτ]
      exact Real.rpow_le_rpow_of_exponent_le hc₁.le (by linarith)
    · rw [Set.indicator_of_notMem hω]
      exact hZ_nonneg ω
  have hmarkov : c ^ (ε * (Fintype.card V : ℝ)) * (kindnessMeasure G).real E ≤
      ∫ ω, stoppedTiltAtExit G μ_neg μ_pos ε c ω ∂kindnessMeasure G := by
    have hmul : ∫ ω, E.indicator (fun _ ↦ c ^ (ε * (Fintype.card V : ℝ))) ω ∂kindnessMeasure G =
        c ^ (ε * (Fintype.card V : ℝ)) * (kindnessMeasure G).real E := by
      rw [integral_indicator_const _ hE_meas, smul_eq_mul, mul_comm]
    rw [← hmul]
    exact integral_mono ((integrable_const _).indicator hE_meas) hZ_int hind_le
  have hchain : c ^ (ε * (Fintype.card V : ℝ)) * (kindnessMeasure G).real E ≤
      ((c ^ 2 - 1) / (2 * c * Real.log c)) ^ Fintype.card V :=
    hmarkov.trans (integral_stoppedTiltAtExit_le hG hμ_neg hμ_pos hμ hε₀ hε₁ hc₁ hc₂)
  have hpos_pow : 0 < c ^ (ε * (Fintype.card V : ℝ)) := Real.rpow_pos_of_pos hc₀ _
  have hprob_le : (kindnessMeasure G).real E ≤
      ((c ^ 2 - 1) / (2 * c * Real.log c)) ^ Fintype.card V *
        c ^ (-ε * (Fintype.card V : ℝ)) := by
    have hinv : (c ^ (ε * (Fintype.card V : ℝ)))⁻¹ = c ^ (-ε * (Fintype.card V : ℝ)) := by
      rw [← Real.rpow_neg hc₀.le]
      ring_nf
    rw [← hinv, mul_comm]
    exact (le_inv_mul_iff₀ hpos_pow).mpr hchain
  have hratio_nonneg : 0 ≤ (c ^ 2 - 1) / (2 * c * Real.log c) := by
    have h1 := one_lt_sq_sub_one_div_two_mul_log hc₁
    linarith
  have hpow_le : ((c ^ 2 - 1) / (2 * c * Real.log c)) ^ Fintype.card V ≤
      (c ^ (ε / 2)) ^ Fintype.card V :=
    pow_le_pow_left₀ hratio_nonneg hc₃ _
  have hpow_simplify : (c ^ (ε / 2)) ^ Fintype.card V * c ^ (-ε * (Fintype.card V : ℝ)) =
      c ^ (-ε * (Fintype.card V : ℝ) / 2) := by
    rw [← Real.rpow_natCast (c ^ (ε / 2)), ← Real.rpow_mul hc₀.le, ← Real.rpow_add hc₀]
    congr 1
    ring
  calc
    (kindnessMeasure G).real E
      ≤ ((c ^ 2 - 1) / (2 * c * Real.log c)) ^ Fintype.card V *
          c ^ (-ε * (Fintype.card V : ℝ)) := hprob_le
    _ ≤ (c ^ (ε / 2)) ^ Fintype.card V * c ^ (-ε * (Fintype.card V : ℝ)) :=
          mul_le_mul_of_nonneg_right hpow_le (Real.rpow_pos_of_pos hc₀ _).le
    _ = c ^ (-ε * (Fintype.card V : ℝ) / 2) := hpow_simplify

/-- **Uniform-in-graph Lemma 7 (`\label{lem:ost}`).** When $0 \le \mu_- < \mu_+ \le 1$, for every
$0 < \varepsilon < 1/2$ there exists a constant $c_\varepsilon > 1$ (depending only on
$\mu_-, \mu_+, \varepsilon$) such that for every finite connected nontrivial simple graph $G$,
$\mathbb{P}(T_\varepsilon^- < T_\varepsilon^+) \le c_\varepsilon^{-\varepsilon |V| / 2}$. -/
theorem exists_exp_decay_hitLower_lt_hitUpper_uniform {μ_neg μ_pos : ℝ}
    (hμ_neg : μ_neg ∈ Set.Icc (0 : ℝ) 1) (hμ_pos : μ_pos ∈ Set.Icc (0 : ℝ) 1)
    (hμ : μ_neg < μ_pos) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    ∃ c_ε > (1 : ℝ), ∀ {V : Type*} [Fintype V] [Nontrivial V] (G : SimpleGraph V),
      G.Connected →
      (kindnessMeasure G).real
          {ω : KindnessSample G |
            hitLowerTime G μ_neg μ_pos ε ω < hitUpperTime G μ_neg μ_pos ε ω} ≤
        c_ε ^ (-ε * (Fintype.card V : ℝ) / 2) := by
  have hev₁ : ∀ᶠ c in 𝓝[>] (1 : ℝ), 1 < c := self_mem_nhdsWithin
  have hev₂ : ∀ᶠ c in 𝓝[>] (1 : ℝ), c < Real.exp ((μ_pos - μ_neg) / 3) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (Real.one_lt_exp_iff.mpr (by linarith)))
  have hev₃ := eventually_nhdsWithin_Ioi_one_log_moment_bounds hε₀
  obtain ⟨c_ε, hc₁, hc₂, _, _, hc₃⟩ := (hev₁.and (hev₂.and hev₃)).exists
  refine ⟨c_ε, hc₁, fun G hG ↦ ?_⟩
  exact prob_hitLower_lt_hitUpper_le_of_bounds hG hμ_neg hμ_pos hμ hε₀ hε₁ hc₁ hc₂.le hc₃.le

/-- **Lemma 7 (`\label{lem:ost}`).** On a finite connected nontrivial graph $G$, when
$0 \le \mu_- < \mu_+ \le 1$, for all $0 < \varepsilon < 1/2$ there exists $c_\varepsilon > 1$ such
that $\mathbb{P}(T_\varepsilon^- < T_\varepsilon^+) \le c_\varepsilon^{-\varepsilon |V| / 2}$. -/
theorem exists_exp_decay_hitLower_lt_hitUpper {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {μ_neg μ_pos : ℝ}
    (hμ_neg : μ_neg ∈ Set.Icc (0 : ℝ) 1) (hμ_pos : μ_pos ∈ Set.Icc (0 : ℝ) 1)
    (hμ : μ_neg < μ_pos) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2) :
    ∃ c_ε > (1 : ℝ),
      (kindnessMeasure G).real
          {ω : KindnessSample G |
            hitLowerTime G μ_neg μ_pos ε ω < hitUpperTime G μ_neg μ_pos ε ω} ≤
        c_ε ^ (-ε * (Fintype.card V : ℝ) / 2) := by
  obtain ⟨c_ε, hc₁, hunif⟩ :=
    exists_exp_decay_hitLower_lt_hitUpper_uniform hμ_neg hμ_pos hμ hε₀ hε₁
  exact ⟨c_ε, hc₁, hunif G hG⟩

/-! ### Section 3: Main Theorem (Theorem 1) and Large-Population Limit -/

/-- **Theorem 1 (`\label{th:kindness}`).** Assume $0 \le \mu_- < \mu_+ \le 1$ on a finite
connected nontrivial simple graph $G = (V, E)$. Then:
1. With probability one under `kindnessMeasure G`, $\xi_t \to +\mathbf{1}_V$ or
   $\xi_t \to -\mathbf{1}_V$.
2. For all $0 < \varepsilon < 1/2$, there exists $c_\varepsilon > 1$ such that
   $\mathbb{P}(T_\varepsilon^- < T_\varepsilon^+) \le c_\varepsilon^{-\varepsilon |V| / 2}$. -/
theorem kindness_limiting_behavior {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {μ_neg μ_pos : ℝ}
    (hμ_neg : μ_neg ∈ Set.Icc (0 : ℝ) 1) (hμ_pos : μ_pos ∈ Set.Icc (0 : ℝ) 1)
    (hμ : μ_neg < μ_pos) :
    (∀ᵐ ω ∂kindnessMeasure G,
        Filter.Tendsto (fun t ↦ kindnessProcess G μ_neg μ_pos t ω) atTop (𝓝 (pureKind V)) ∨
          Filter.Tendsto (fun t ↦ kindnessProcess G μ_neg μ_pos t ω) atTop (𝓝 (pureUnkind V))) ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
        ∃ c_ε > (1 : ℝ),
          (kindnessMeasure G).real
              {ω : KindnessSample G |
                hitLowerTime G μ_neg μ_pos ε ω < hitUpperTime G μ_neg μ_pos ε ω} ≤
            c_ε ^ (-ε * (Fintype.card V : ℝ) / 2)) :=
  ⟨ae_tendsto_kindnessProcess_pure hG hμ_neg hμ_pos hμ,
    fun _ hε₀ hε₁ ↦ exists_exp_decay_hitLower_lt_hitUpper hG hμ_neg hμ_pos hμ hε₀ hε₁⟩

/-- Large-population exponential vanishing: for any $c_\varepsilon > 1$ and $\varepsilon > 0$,
$c_\varepsilon^{-\varepsilon N / 2} \to 0$ as the population size $N \to \infty$. -/
theorem tendsto_exp_decay_bound_atTop_zero {c_ε ε : ℝ} (hc : 1 < c_ε) (hε : 0 < ε) :
    Filter.Tendsto (fun N : ℕ ↦ c_ε ^ (-ε * (N : ℝ) / 2)) atTop (𝓝 0) := by
  have hc₀ : 0 < c_ε := by linarith
  have hbase_lt : c_ε ^ (-ε / 2) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hc (by linarith)
  have hbase_nonneg : 0 ≤ c_ε ^ (-ε / 2) := (Real.rpow_pos_of_pos hc₀ _).le
  have heq : (fun N : ℕ ↦ c_ε ^ (-ε * (N : ℝ) / 2)) = fun N : ℕ ↦ (c_ε ^ (-ε / 2)) ^ N := by
    funext N
    rw [← Real.rpow_natCast (c_ε ^ (-ε / 2)), ← Real.rpow_mul hc₀.le]
    congr 1
    ring
  rw [heq]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one hbase_nonneg hbase_lt

/-! ### Section 4: Non-Vacuity and Sharpness Checks on Concrete Networks -/

/-- Non-vacuity check: on the connected complete graph on `Fin 3` with $\mu_- = 1/4$ and
$\mu_+ = 3/4$, both conclusions of `kindness_limiting_behavior` hold jointly. -/
theorem kindness_limiting_behavior_complete_fin3 :
    (∀ᵐ ω ∂kindnessMeasure (⊤ : SimpleGraph (Fin 3)),
        Filter.Tendsto
            (fun t ↦ kindnessProcess (⊤ : SimpleGraph (Fin 3)) (1 / 4) (3 / 4) t ω)
            atTop (𝓝 (pureKind (Fin 3))) ∨
          Filter.Tendsto
            (fun t ↦ kindnessProcess (⊤ : SimpleGraph (Fin 3)) (1 / 4) (3 / 4) t ω)
            atTop (𝓝 (pureUnkind (Fin 3)))) ∧
      (∃ c_ε > (1 : ℝ),
        (kindnessMeasure (⊤ : SimpleGraph (Fin 3))).real
            {ω : KindnessSample (⊤ : SimpleGraph (Fin 3)) |
              hitLowerTime (⊤ : SimpleGraph (Fin 3)) (1 / 4) (3 / 4) (1 / 4) ω <
                hitUpperTime (⊤ : SimpleGraph (Fin 3)) (1 / 4) (3 / 4) (1 / 4) ω} ≤
          c_ε ^ (-(1 / 4 : ℝ) * (Fintype.card (Fin 3) : ℝ) / 2)) := by
  have hconn : (⊤ : SimpleGraph (Fin 3)).Connected := SimpleGraph.connected_top
  obtain ⟨hconv, hdecay⟩ := kindness_limiting_behavior (μ_neg := 1 / 4) (μ_pos := 3 / 4) hconn
    (by constructor <;> norm_num) (by constructor <;> norm_num) (by norm_num)
  exact ⟨hconv, hdecay (1 / 4) (by norm_num) (by norm_num)⟩

/-- Sharpness check: when $\mu_- = \mu_+$ (the symmetric/voter boundary), the symmetrized total
drift `totalDrift` vanishes identically on every finite graph and configuration. -/
theorem totalDrift_eq_zero_of_eq {V : Type*} [Finite V] (G : SimpleGraph V)
    (μ : ℝ) (ξ : V → ℝ) :
    totalDrift G μ μ ξ = 0 := by
  rw [totalDrift_eq_sub_mul_edgeDisagreementSum, sub_self, zero_mul]

end Papers.arxiv_2402_02579
