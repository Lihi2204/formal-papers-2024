module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ghurumuruhan Ganesan, "Classification and Regression Error Bounds for Inhomogenous Data With
Applications to Wireless Networks", arXiv:2404.02262 (v1), https://arxiv.org/abs/2404.02262.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2404_02262.ClassificationModel
public import Papers.arxiv_2404_02262.Concentration

/-!
# Local Ball Label Counts and Almost-Sure Ratio Convergence (`arXiv:2404.02262v1`, Section 3)

Formalizes Step 1 of Lemma 3.1 (`\label{conv_prop_main}`, lines 253–330) of Ghurumuruhan Ganesan
(`arXiv:2404.02262v1`), establishing almost-sure convergence of local Euclidean ball label ratios
`N₁(n, x) / N_tot(n, x) → h(x)` at Besicovitch-regular points `x ∈ ℝ^d` under admissible shrinking
radius schedules `r_n`.

## Main declarations

- `sampleBallLabelCount`, `ballTotalCount`, `ballLabelCount`, `sampleBallLabelCount_streamPrefix`,
  `ballLabelCount_zero_add_one`: finite-sample and stream-indexed closed-ball feature and label
  counts.
- `IsBesicovitchRegularPoint`, `ae_isBesicovitchRegularPoint`: Besicovitch differentiation and
  polynomial lower-bound regularity (`\label{meas_prop}`).
- `eventually_measureReal_abs_ballTotalCount_sub_ge_le`, `ae_tendsto_ballTotalCount_div`,
  `ae_eventually_ballTotalCount_pos`: Chernoff concentration and almost-sure asymptotics of total
  ball counts (`\label{thmud3}`, `\label{rel_tot}`).
- `tendsto_integral_ballLabelCount_one_div`, `eventually_integral_ballLabelCount_one_ge_of_pos`,
  `ae_tendsto_ballLabelCount_one_div_integral_of_pos`,
  `ae_tendsto_ballLabelCount_one_div_of_eq_zero`: positive-limit multiplicative Chernoff and
  zero-limit unit-tilt Chernoff bounds for `N₁(n, x)` (`\label{temp_ax}`, `\label{dilpa}`,
  `\label{dilpa2}`).
- `ae_tendsto_ballLabelCount_one_div_ballTotalCount_of_regular`,
  `ae_ae_tendsto_ballLabelCount_one_div_ballTotalCount`,
  `ae_tendsto_ballLabelDiff_div_ballTotalCount_of_regular`: almost-sure convergence of
  `N₁ / N_tot → h(x)` and `(N₁ - N₀) / N_tot → 2 h(x) - 1` (`\label{conv_prop_main}`).

## Source correspondence

- `main.tex` (`arXiv:2404.02262v1`), Section 3, Step 1:
  - Equation (3.12) (`\label{conv_prop_main}`, line 280):
    `ae_ae_tendsto_ballLabelCount_one_div_ballTotalCount`.
  - Equation (3.13) (`\label{meas_prop}`, line 284): `IsBesicovitchRegularPoint`,
    `ae_isBesicovitchRegularPoint`.
  - Equations (3.14)–(3.15) (`\label{thmud3}`, `\label{rel_tot}`, lines 291–296):
    `eventually_measureReal_abs_ballTotalCount_sub_ge_le`, `ae_tendsto_ballTotalCount_div`.
  - Equations (3.17)–(3.19) (`\label{temp_ax}`, `\label{dilpa}`, `\label{dilpa2}`,
    lines 308–329): `tendsto_integral_ballLabelCount_one_div`,
    `eventually_integral_ballLabelCount_one_ge_of_pos`,
    `ae_tendsto_ballLabelCount_one_div_integral_of_pos`,
    `ae_tendsto_ballLabelCount_one_div_of_eq_zero`.
-/

public section

namespace Papers.arxiv_2404_02262

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

local notation "ℝ^" d:max => EuclideanSpace ℝ (Fin d)
local notation "ℙstream" => inhomDataStreamMeasure

/-! ### Step 1 of Lemma 3.1: Almost-sure convergence of local ball ratios -/

section LocalBallRatioConvergence

/-- Finite-sample count of label-`k` training points among `u : Fin n → ℝ^d × Fin 2` falling
inside `Metric.closedBall x rad`. -/
noncomputable def sampleBallLabelCount {d : ℕ} (k : Fin 2) (rad : ℝ) (n : ℕ)
    (u : Fin n → ℝ^d × Fin 2) (x : ℝ^d) : ℝ :=
  ∑ i : Fin n, (closedBall x rad ×ˢ {k}).indicator (1 : ℝ^d × Fin 2 → ℝ) (u i)

/-- Function-level definitional expansion of `sampleBallLabelCount`. -/
theorem sampleBallLabelCount_def {d : ℕ} (k : Fin 2) (rad : ℝ) (n : ℕ) :
    sampleBallLabelCount (d := d) k rad n = fun u x ↦ ∑ i : Fin n,
      (closedBall x rad ×ˢ {k}).indicator (1 : ℝ^d × Fin 2 → ℝ) (u i) := by
  rfl

/-- Pointwise evaluation of `sampleBallLabelCount k rad n u x`. -/
@[simp, grind =]
theorem sampleBallLabelCount_apply {d : ℕ} (k : Fin 2) (rad : ℝ) (n : ℕ)
    (u : Fin n → ℝ^d × Fin 2) (x : ℝ^d) :
    sampleBallLabelCount k rad n u x = ∑ i : Fin n,
      (closedBall x rad ×ˢ {k}).indicator (1 : ℝ^d × Fin 2 → ℝ) (u i) := by
  rfl

/-- Joint measurability of `(u, x) ↦ sampleBallLabelCount k rad n u x`. -/
@[fun_prop]
theorem measurable_uncurry_sampleBallLabelCount {d : ℕ} (k : Fin 2) (rad : ℝ) (n : ℕ) :
    Measurable (Function.uncurry (sampleBallLabelCount (d := d) k rad n)) := by
  have hterm : ∀ i : Fin n, Measurable (fun p : (Fin n → ℝ^d × Fin 2) × ℝ^d ↦
        (closedBall p.2 rad ×ˢ {k}).indicator (1 : ℝ^d × Fin 2 → ℝ) (p.1 i)) := fun i ↦ by
    have hpi : Measurable (fun u : Fin n → ℝ^d × Fin 2 ↦ u i) := measurable_pi_apply i
    have hd : Measurable (fun p : (Fin n → ℝ^d × Fin 2) × ℝ^d ↦ dist (p.1 i).1 p.2) :=
      continuous_dist.measurable.comp
        (((measurable_fst.comp hpi).comp measurable_fst).prodMk measurable_snd)
    have hs1 : MeasurableSet {p : (Fin n → ℝ^d × Fin 2) × ℝ^d |
          (p.1 i).1 ∈ closedBall p.2 rad} := by
      simpa only [mem_closedBall] using measurableSet_le hd measurable_const
    have hs2 : MeasurableSet {p : (Fin n → ℝ^d × Fin 2) × ℝ^d | (p.1 i).2 = k} :=
      (measurable_snd.comp (hpi.comp measurable_fst)) (measurableSet_singleton k)
    have h_eq : (fun p : (Fin n → ℝ^d × Fin 2) × ℝ^d ↦ (closedBall p.2 rad ×ˢ {k}).indicator
            (1 : ℝ^d × Fin 2 → ℝ) (p.1 i)) = ({p : (Fin n → ℝ^d × Fin 2) × ℝ^d |
            (p.1 i).1 ∈ closedBall p.2 rad} ∩ {p | (p.1 i).2 = k}).indicator
          (1 : (Fin n → ℝ^d × Fin 2) × ℝ^d → ℝ) := by
      ext p; by_cases h1 : dist (p.1 i).1 p.2 ≤ rad <;>
        by_cases h2 : (p.1 i).2 = k <;> simp [mem_closedBall, h1, h2]
    rw [h_eq]; exact measurable_const.indicator (hs1.inter hs2)
  change Measurable (fun p : (Fin n → ℝ^d × Fin 2) × ℝ^d ↦
    ∑ i : Fin n, (closedBall p.2 rad ×ˢ {k}).indicator (1 : ℝ^d × Fin 2 → ℝ) (p.1 i))
  exact Finset.measurable_sum Finset.univ fun i _ ↦ hterm i

/-- Stream-indexed total ball count `N_{tot}(n, x)(ω)` of points among `(ω 0).1, …, (ω (n - 1)).1`
inside `Metric.closedBall x (r n)`. -/
noncomputable def ballTotalCount {d : ℕ} (r : ℕ → ℝ) (n : ℕ) (x : ℝ^d)
    (ω : ℕ → ℝ^d × Fin 2) : ℝ :=
  ∑ i ∈ Finset.range n, (closedBall x (r n)).indicator (1 : ℝ^d → ℝ) (ω i).1

/-- Function-level definitional expansion of `ballTotalCount`. -/
theorem ballTotalCount_def {d : ℕ} (r : ℕ → ℝ) (n : ℕ) (x : ℝ^d) :
    ballTotalCount r n x = fun ω : ℕ → ℝ^d × Fin 2 ↦ ∑ i ∈ Finset.range n,
      (closedBall x (r n)).indicator (1 : ℝ^d → ℝ) (ω i).1 := by
  rfl

/-- Pointwise evaluation of `ballTotalCount r n x ω`. -/
@[simp, grind =]
theorem ballTotalCount_apply {d : ℕ} (r : ℕ → ℝ) (n : ℕ) (x : ℝ^d) (ω : ℕ → ℝ^d × Fin 2) :
    ballTotalCount r n x ω = ∑ i ∈ Finset.range n,
      (closedBall x (r n)).indicator (1 : ℝ^d → ℝ) (ω i).1 := by
  rfl

/-- Stream-indexed label-`k` ball count `N_k(n, x)(ω)` of samples among `ω 0, …, ω (n - 1)` with
feature in `Metric.closedBall x (r n)` and label `k`. -/
noncomputable def ballLabelCount {d : ℕ} (k : Fin 2) (r : ℕ → ℝ) (n : ℕ)
    (x : ℝ^d) (ω : ℕ → ℝ^d × Fin 2) : ℝ :=
  ∑ i ∈ Finset.range n, (closedBall x (r n) ×ˢ {k}).indicator (1 : ℝ^d × Fin 2 → ℝ) (ω i)

/-- Function-level definitional expansion of `ballLabelCount`. -/
theorem ballLabelCount_def {d : ℕ} (k : Fin 2) (r : ℕ → ℝ) (n : ℕ) (x : ℝ^d) :
    ballLabelCount k r n x = fun ω : ℕ → ℝ^d × Fin 2 ↦ ∑ i ∈ Finset.range n,
      (closedBall x (r n) ×ˢ {k}).indicator (1 : ℝ^d × Fin 2 → ℝ) (ω i) := by
  rfl

/-- Pointwise evaluation of `ballLabelCount k r n x ω`. -/
@[simp, grind =]
theorem ballLabelCount_apply {d : ℕ} (k : Fin 2) (r : ℕ → ℝ) (n : ℕ)
    (x : ℝ^d) (ω : ℕ → ℝ^d × Fin 2) :
    ballLabelCount k r n x ω = ∑ i ∈ Finset.range n,
      (closedBall x (r n) ×ˢ {k}).indicator (1 : ℝ^d × Fin 2 → ℝ) (ω i) := by
  rfl

/-- Evaluating `sampleBallLabelCount` on `streamPrefix n ω` recovers `ballLabelCount`. -/
theorem sampleBallLabelCount_streamPrefix {d : ℕ} (k : Fin 2) (r : ℕ → ℝ) (n : ℕ)
    (x : ℝ^d) (ω : ℕ → ℝ^d × Fin 2) :
    sampleBallLabelCount k (r n) n (streamPrefix n ω) x = ballLabelCount k r n x ω := by
  rw [sampleBallLabelCount_apply, ballLabelCount_apply, ← Fin.sum_univ_eq_sum_range]
  simp only [streamPrefix_apply]

/-- Label-`0` and label-`1` ball counts sum to `ballTotalCount`. -/
theorem ballLabelCount_zero_add_one {d : ℕ} (r : ℕ → ℝ) (n : ℕ) (x : ℝ^d)
    (ω : ℕ → ℝ^d × Fin 2) :
    ballLabelCount 0 r n x ω + ballLabelCount 1 r n x ω = ballTotalCount r n x ω := by
  rw [ballLabelCount_apply, ballLabelCount_apply, ballTotalCount_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases Fin.exists_fin_two.mp ⟨(ω i).2, rfl⟩ with hz0 | hz1 <;>
    by_cases hball : (ω i).1 ∈ closedBall x (r n) <;> simp_all

/-- Nonnegativity of `ballLabelCount k r n x ω`. -/
theorem ballLabelCount_nonneg {d : ℕ} (k : Fin 2) (r : ℕ → ℝ) (n : ℕ)
    (x : ℝ^d) (ω : ℕ → ℝ^d × Fin 2) : 0 ≤ ballLabelCount k r n x ω := by
  rw [ballLabelCount_apply]; refine Finset.sum_nonneg fun i _ ↦ ?_
  by_cases h : ω i ∈ closedBall x (r n) ×ˢ {k} <;> simp [h]

/-- Nonnegativity of `ballTotalCount r n x ω`. -/
theorem ballTotalCount_nonneg {d : ℕ} (r : ℕ → ℝ) (n : ℕ) (x : ℝ^d) (ω : ℕ → ℝ^d × Fin 2) :
    0 ≤ ballTotalCount r n x ω := by
  rw [← ballLabelCount_zero_add_one r n x ω]
  exact add_nonneg (ballLabelCount_nonneg 0 r n x ω) (ballLabelCount_nonneg 1 r n x ω)

/-- **Besicovitch differentiation and polynomial ball-mass regularity** at a point `x ∈ ℝ^d`. -/
def IsBesicovitchRegularPoint {d : ℕ} (μ : Measure (ℝ^d)) (hLim : ℝ^d → ℝ) (x : ℝ^d) : Prop :=
  (∀ rad > 0, 0 < μ.real (closedBall x rad)) ∧ Tendsto (fun rad : ℝ ↦
    (μ.real (closedBall x rad))⁻¹ * ∫ y in closedBall x rad, hLim y ∂μ) (𝓝[>] 0) (𝓝 (hLim x)) ∧
  (∃ L : ℝ, Tendsto (fun rad : ℝ ↦ rad ^ d / μ.real (closedBall x rad)) (𝓝[>] 0) (𝓝 L)) ∧
  (∃ c > 0, ∃ r₀ > 0, ∀ rad ∈ Ioo 0 r₀, c * rad ^ d ≤ μ.real (closedBall x rad))

/-- Definitional expansion of `IsBesicovitchRegularPoint`. -/
theorem isBesicovitchRegularPoint_def {d : ℕ} (μ : Measure (ℝ^d)) (hLim : ℝ^d → ℝ) (x : ℝ^d) :
    IsBesicovitchRegularPoint μ hLim x = ((∀ rad > 0, 0 < μ.real (closedBall x rad)) ∧
      Tendsto (fun rad : ℝ ↦ (μ.real (closedBall x rad))⁻¹ * ∫ y in closedBall x rad, hLim y ∂μ)
        (𝓝[>] 0) (𝓝 (hLim x)) ∧
      (∃ L : ℝ, Tendsto (fun rad : ℝ ↦ rad ^ d / μ.real (closedBall x rad)) (𝓝[>] 0) (𝓝 L)) ∧
      (∃ c > 0, ∃ r₀ > 0, ∀ rad ∈ Ioo 0 r₀, c * rad ^ d ≤ μ.real (closedBall x rad))) := by
  rfl

/-- Logical equivalence unfolding `IsBesicovitchRegularPoint`. -/
@[simp, grind =]
theorem isBesicovitchRegularPoint_iff {d : ℕ} {μ : Measure (ℝ^d)} {hLim : ℝ^d → ℝ} {x : ℝ^d} :
    IsBesicovitchRegularPoint μ hLim x ↔ (∀ rad > 0, 0 < μ.real (closedBall x rad)) ∧
      Tendsto (fun rad : ℝ ↦ (μ.real (closedBall x rad))⁻¹ * ∫ y in closedBall x rad, hLim y ∂μ)
        (𝓝[>] 0) (𝓝 (hLim x)) ∧
      (∃ L : ℝ, Tendsto (fun rad : ℝ ↦ rad ^ d / μ.real (closedBall x rad)) (𝓝[>] 0) (𝓝 L)) ∧
      (∃ c > 0, ∃ r₀ > 0, ∀ rad ∈ Ioo 0 r₀, c * rad ^ d ≤ μ.real (closedBall x rad)) :=
  Iff.rfl

/-- `μ`-almost every `x ∈ ℝ^d` satisfies `IsBesicovitchRegularPoint μ hLim x`. -/
theorem ae_isBesicovitchRegularPoint {d : ℕ} (μ : Measure (ℝ^d)) [IsProbabilityMeasure μ]
    {hLim : ℝ^d → ℝ} (hhLim_meas : Measurable hLim) (hhLim_mem : ∀ x, hLim x ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ x ∂μ, IsBesicovitchRegularPoint μ hLim x :=
  ae_besicovitch_closedBall_differentiation μ
    (Integrable.of_mem_Icc 0 1 hhLim_meas.aemeasurable (ae_of_all _ hhLim_mem))

private theorem IsAdmissibleRadiusSeq.tendsto_nhdsGT_zero {d : ℕ} {r : ℕ → ℝ}
    (hr : IsAdmissibleRadiusSeq d r) : Tendsto r atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within r hr.tendsto_zero
    (Eventually.of_forall hr.pos)

private theorem IsBesicovitchRegularPoint.eventually_mul_pow_le_measureReal_closedBall {d : ℕ}
    {μ : Measure (ℝ^d)} {hLim : ℝ^d → ℝ} {x : ℝ^d} (hx : IsBesicovitchRegularPoint μ hLim x)
    {r : ℕ → ℝ} (hr : IsAdmissibleRadiusSeq d r) :
    ∃ c₀ > 0, ∀ᶠ n : ℕ in atTop, c₀ * (r n) ^ d ≤ μ.real (closedBall x (r n)) := by
  obtain ⟨c₀, hc₀, r₀, hr₀, hbound⟩ := hx.2.2.2; refine ⟨c₀, hc₀, ?_⟩
  filter_upwards [(tendsto_order.mp hr.tendsto_zero).2 r₀ hr₀] with n hn
  exact hbound (r n) ⟨hr.pos n, hn⟩

private theorem ae_tendsto_of_forall_Ioo_eventually_measureReal_le_exp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {r : ℕ → ℝ} (hr : IsAdmissibleRadiusSeq d r) {f : ℕ → Ω → ℝ} {L : ℝ}
    (hbound : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2), ∃ C > 0, ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      P.real {ω | ε ≤ |f n ω - L|} ≤ C * Real.exp (-c * (n : ℝ) * (r n) ^ d)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ f n ω) atTop (𝓝 L) := by
  have hbc : ∀ k : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, |f n ω - L| < 1 / ((k : ℝ) + 3) := fun k ↦ by
    let ε : ℝ := 1 / ((k : ℝ) + 3); have hε : ε ∈ Ioo (0 : ℝ) (1 / 2) := by
      dsimp only [ε]; refine ⟨by positivity, ?_⟩
      rw [div_lt_div_iff₀ (by positivity) zero_lt_two]; linarith [Nat.cast_nonneg (α := ℝ) k]
    obtain ⟨C, _, c, hc, hev⟩ := hbound ε hε; let s : ℕ → Set Ω := fun n ↦ {ω | ε ≤ |f n ω - L|}
    have h_sum : Summable (fun n : ℕ ↦ P.real (s n)) := by
      refine Summable.of_norm_bounded_eventually_nat ((hr.summable_exp_neg_mul hc).mul_left C) ?_
      filter_upwards [hev] with n hn; rwa [norm_of_nonneg measureReal_nonneg]
    have h_ne_top : (∑' n : ℕ, P (s n)) ≠ ∞ := by
      have h_eq : (fun n : ℕ ↦ P (s n)) = fun n ↦ ENNReal.ofReal (P.real (s n)) := by
        ext n; rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
      rw [h_eq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) h_sum]
      exact ENNReal.ofReal_ne_top
    filter_upwards [ae_eventually_notMem h_ne_top] with ω hω
    filter_upwards [hω] with n hn; exact not_le.mp hn
  filter_upwards [ae_all_iff.mpr hbc] with ω hω
  rw [Metric.tendsto_atTop]; intro δ hδ; obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
  have hk_lt : 1 / ((k : ℝ) + 3) < δ := by
    rw [div_lt_iff₀ (by positivity)]; linarith [(div_lt_iff₀ hδ).mp hk]
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hω k)
  refine ⟨N, fun n hn ↦ ?_⟩; rw [Real.dist_eq]; exact (hN n hn).trans hk_lt

variable {d : ℕ} (μ : Measure (ℝ^d)) [IsProbabilityMeasure μ]
  {h : ℕ → ℝ^d → ℝ} (hh_meas : ∀ i, Measurable (h i)) (hh_mem : ∀ i x, h i x ∈ Icc (0 : ℝ) 1)
include hh_meas hh_mem

/-- Expected total ball count `𝔼[N_tot(n, x)] = n * μ.real (closedBall x (r n))`. -/
theorem integral_ballTotalCount (r : ℕ → ℝ) (n : ℕ) (x : ℝ^d) :
    (∫ ω, ballTotalCount r n x ω ∂(ℙstream μ h)) = (n : ℝ) * μ.real (closedBall x (r n)) := by
  have := isProbabilityMeasure_inhomDataStreamMeasure μ hh_meas hh_mem
  have hsingle : ∀ i : ℕ, (∫ ω, (closedBall x (r n)).indicator (1 : ℝ^d → ℝ) (ω i).1
        ∂(ℙstream μ h)) = μ.real (closedBall x (r n)) := fun i ↦ by
    have hmp := measurePreserving_fst_eval_inhomDataStreamMeasure μ hh_meas hh_mem i
    change ∫ ω, ((fun ω : ℕ → ℝ^d × Fin 2 ↦ (ω i).1) ⁻¹' closedBall x (r n)).indicator
        (1 : (ℕ → ℝ^d × Fin 2) → ℝ) ω ∂(ℙstream μ h) = μ.real (closedBall x (r n))
    rw [integral_indicator_one (measurableSet_closedBall.preimage hmp.measurable),
      ← map_measureReal_apply hmp.measurable measurableSet_closedBall, hmp.map_eq]
  rw [ballTotalCount_def, integral_finsetSum]
  · simp [hsingle]
  · intro i _
    refine Integrable.of_mem_Icc 0 1 (((measurable_const.indicator measurableSet_closedBall).comp
        (measurable_fst.comp (measurable_pi_apply i))).aemeasurable)
      (ae_of_all _ fun ω ↦ by by_cases hmem : (ω i).1 ∈ closedBall x (r n) <;> simp [hmem])

/-- Expected label-`1` ball count `𝔼[N₁(n, x)] = ∑_{i < n} ∫_{B(x, r_n)} h_i dμ`. -/
theorem integral_ballLabelCount_one (r : ℕ → ℝ) (n : ℕ) (x : ℝ^d) :
    (∫ ω, ballLabelCount 1 r n x ω ∂(ℙstream μ h)) =
      ∑ i ∈ Finset.range n, ∫ y in closedBall x (r n), h i y ∂μ := by
  have := isProbabilityMeasure_inhomDataStreamMeasure μ hh_meas hh_mem
  have hs : MeasurableSet (closedBall x (r n) ×ˢ {(1 : Fin 2)}) :=
    measurableSet_closedBall.prod (measurableSet_singleton 1)
  rw [ballLabelCount_def, integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have : IsProbabilityMeasure (inhomLabelJointMeasure μ (h i)) :=
      isProbabilityMeasure_inhomLabelJointMeasure μ (hh_meas i) (hh_mem i)
    have hmp := measurePreserving_eval_inhomDataStreamMeasure μ hh_meas hh_mem i
    change ∫ ω, ((fun ω : ℕ → ℝ^d × Fin 2 ↦ ω i) ⁻¹'
        (closedBall x (r n) ×ˢ {(1 : Fin 2)})).indicator
        (1 : (ℕ → ℝ^d × Fin 2) → ℝ) ω ∂(ℙstream μ h) = ∫ y in closedBall x (r n), h i y ∂μ
    rw [integral_indicator_one (hs.preimage hmp.measurable),
      ← map_measureReal_apply hmp.measurable hs, hmp.map_eq,
      inhomLabelJointMeasure_real_prod_singleton_one μ (hh_meas i) (hh_mem i)
        measurableSet_closedBall]
  · intro i _
    refine Integrable.of_mem_Icc 0 1
      (((measurable_const.indicator hs).comp (measurable_pi_apply i)).aemeasurable)
      (ae_of_all _ fun ω ↦ by
        by_cases hmem : ω i ∈ closedBall x (r n) ×ˢ {(1 : Fin 2)} <;> simp [hmem])

/-- Normalized expected label-`1` ball count rewritten as the ball average of the Cesàro mean
`n⁻¹ ∑_{i < n} h_i`. -/
theorem integral_ballLabelCount_one_div_eq_setIntegral_inhomCesaroMean
    (r : ℕ → ℝ) {n : ℕ} (hn : n ≠ 0) (x : ℝ^d) :
    (∫ ω, ballLabelCount 1 r n x ω ∂(ℙstream μ h)) /
        ((n : ℝ) * μ.real (closedBall x (r n))) =
      (μ.real (closedBall x (r n)))⁻¹ *
        ∫ y in closedBall x (r n), inhomCesaroMean (fun i ↦ h i y) n ∂μ := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hint : ∀ i ∈ Finset.range n, IntegrableOn (h i) (closedBall x (r n)) μ :=
    fun i _ ↦ (Integrable.of_mem_Icc 0 1 (hh_meas i).aemeasurable
      (ae_of_all _ (hh_mem i))).integrableOn
  rw [integral_ballLabelCount_one μ hh_meas hh_mem r n x]; simp only [inhomCesaroMean_apply]
  rw [integral_const_mul, integral_finsetSum _ hint]; field_simp [hn']

/-- **Chernoff concentration of normalized local ball counts**: exponential Chernoff
concentration of `N_tot(n, x) / (n μ(B(x, r_n)))` around `1`. -/
theorem eventually_measureReal_abs_ballTotalCount_sub_ge_le {hLim : ℝ^d → ℝ} {x : ℝ^d}
    (hx : IsBesicovitchRegularPoint μ hLim x) {r : ℕ → ℝ} (hr : IsAdmissibleRadiusSeq d r)
    {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop, (ℙstream μ h).real
        {ω | ε ≤ |ballTotalCount r n x ω / ((n : ℝ) * μ.real (closedBall x (r n))) - 1|} ≤
        2 * Real.exp (-c * (n : ℝ) * (r n) ^ d) := by
  have := isProbabilityMeasure_inhomDataStreamMeasure μ hh_meas hh_mem
  obtain ⟨c₀, hc₀, hev_ball⟩ := hx.eventually_mul_pow_le_measureReal_closedBall hr
  have hε_pos : 0 < ε := hε.1; refine ⟨c₀ * (ε ^ 2 / 4), by positivity, ?_⟩
  filter_upwards [hev_ball, eventually_ne_atTop 0] with n hball hn0
  let Z : ℕ → (ℕ → ℝ^d × Fin 2) → ℝ :=
    fun i ω ↦ (closedBall x (r n)).indicator (1 : ℝ^d → ℝ) (ω i).1
  have hZ_indep : iIndepFun Z (ℙstream μ h) :=
    (iIndepFun_eval_inhomDataStreamMeasure μ hh_meas hh_mem).comp
      (fun _ z ↦ (closedBall x (r n)).indicator (1 : ℝ^d → ℝ) z.1)
      (fun _ ↦ (measurable_const.indicator measurableSet_closedBall).comp measurable_fst)
  have hZ_meas : ∀ i ∈ Finset.range n, AEMeasurable (Z i) (ℙstream μ h) :=
    fun i _ ↦ ((measurable_const.indicator measurableSet_closedBall).comp
      (measurable_fst.comp (measurable_pi_apply i))).aemeasurable
  have hZ_01 : ∀ i ∈ Finset.range n, ∀ᵐ ω ∂(ℙstream μ h), Z i ω ∈ Icc (0 : ℝ) 1 :=
    fun i _ ↦ ae_of_all _ fun ω ↦ by
      dsimp only [Z]; by_cases hmem : (ω i).1 ∈ closedBall x (r n) <;> simp [hmem]
  have hθ : ∑ i ∈ Finset.range n, ∫ ω, Z i ω ∂(ℙstream μ h) =
      (n : ℝ) * μ.real (closedBall x (r n)) := by
    rw [← integral_finsetSum _ fun i hi ↦ Integrable.of_mem_Icc 0 1 (hZ_meas i hi) (hZ_01 i hi)]
    exact integral_ballTotalCount μ hh_meas hh_mem r n x
  have hθ_pos : 0 < (n : ℝ) * μ.real (closedBall x (r n)) :=
    mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)) (hx.1 (r n) (hr.pos n))
  have hZ_sum : ∀ ω, ∑ i ∈ Finset.range n, Z i ω = ballTotalCount r n x ω := fun _ ↦ rfl
  have hset : {ω : ℕ → ℝ^d × Fin 2 |
        ε ≤ |ballTotalCount r n x ω / ((n : ℝ) * μ.real (closedBall x (r n))) - 1|} =
      {ω | ε * (∑ i ∈ Finset.range n, ∫ ω', Z i ω' ∂(ℙstream μ h)) ≤
        |(∑ i ∈ Finset.range n, Z i ω) -
          (∑ i ∈ Finset.range n, ∫ ω', Z i ω' ∂(ℙstream μ h))|} := by
    ext ω; simp only [mem_ofPred_eq, hθ, hZ_sum]
    rw [div_sub_one hθ_pos.ne', abs_div, abs_of_pos hθ_pos, le_div_iff₀ hθ_pos]
  rw [hset]
  refine (measureReal_abs_sum_sub_ge_le_two_mul_exp_of_iIndepFun hZ_indep hZ_meas hZ_01
    ⟨hε.1.le, by linarith [hε.2]⟩).trans ?_
  rw [hθ]; refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) zero_le_two
  have h1 : (ε ^ 2 / 4) * ((n : ℝ) * (c₀ * (r n) ^ d)) ≤
      (ε ^ 2 / 4) * ((n : ℝ) * μ.real (closedBall x (r n))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hball (Nat.cast_nonneg n)) (by positivity)
  linarith

/-- **Almost-sure convergence of normalized local ball counts**: `N_tot(n, x) / (n μ(B(x, r_n)))
→ 1` a.s. -/
theorem ae_tendsto_ballTotalCount_div {hLim : ℝ^d → ℝ} {x : ℝ^d}
    (hx : IsBesicovitchRegularPoint μ hLim x) {r : ℕ → ℝ} (hr : IsAdmissibleRadiusSeq d r) :
    ∀ᵐ ω ∂(ℙstream μ h), Tendsto (fun n ↦ ballTotalCount r n x ω /
        ((n : ℝ) * μ.real (closedBall x (r n)))) atTop (𝓝 1) := by
  have := isProbabilityMeasure_inhomDataStreamMeasure μ hh_meas hh_mem
  refine ae_tendsto_of_forall_Ioo_eventually_measureReal_le_exp hr fun ε hε ↦ ?_
  obtain ⟨c, hc, hev⟩ :=
    eventually_measureReal_abs_ballTotalCount_sub_ge_le μ hh_meas hh_mem hx hr hε
  exact ⟨2, zero_lt_two, c, hc, hev⟩

/-- Almost surely, `0 < ballTotalCount r n x ω` for all sufficiently large `n`. -/
theorem ae_eventually_ballTotalCount_pos {hLim : ℝ^d → ℝ} {x : ℝ^d}
    (hx : IsBesicovitchRegularPoint μ hLim x) {r : ℕ → ℝ} (hr : IsAdmissibleRadiusSeq d r) :
    ∀ᵐ ω ∂(ℙstream μ h), ∀ᶠ n : ℕ in atTop, 0 < ballTotalCount r n x ω := by
  filter_upwards [ae_tendsto_ballTotalCount_div μ hh_meas hh_mem hx hr] with ω hω
  filter_upwards [(tendsto_order.mp hω).1 (1 / 2) (by norm_num), eventually_ne_atTop 0]
    with n hgt hn0
  have hdenom : 0 < (n : ℝ) * μ.real (closedBall x (r n)) :=
    mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)) (hx.1 (r n) (hr.pos n))
  linarith [(lt_div_iff₀ hdenom).mp (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hgt)]

private theorem measureReal_ballLabelCount_one_chernoff (r : ℕ → ℝ) (n : ℕ) (x : ℝ^d) :
    (∀ {ε : ℝ}, ε ∈ Icc (0 : ℝ) 1 → (ℙstream μ h).real
        {ω | ε * (∫ ω', ballLabelCount 1 r n x ω' ∂(ℙstream μ h)) ≤ |ballLabelCount 1 r n x ω -
            ∫ ω', ballLabelCount 1 r n x ω' ∂(ℙstream μ h)|} ≤ 2 * Real.exp (-(ε ^ 2 / 4) *
          ∫ ω', ballLabelCount 1 r n x ω' ∂(ℙstream μ h))) ∧ (∀ {τ : ℝ},
      (Real.exp 1 - 1) * (∫ ω', ballLabelCount 1 r n x ω' ∂(ℙstream μ h)) ≤ τ →
      (ℙstream μ h).real {ω | 2 * τ ≤ ballLabelCount 1 r n x ω} ≤ Real.exp (-τ)) := by
  have := isProbabilityMeasure_inhomDataStreamMeasure μ hh_meas hh_mem
  let Z : ℕ → (ℕ → ℝ^d × Fin 2) → ℝ := fun i ω ↦ (closedBall x (r n) ×ˢ {(1 : Fin 2)}).indicator
      (1 : ℝ^d × Fin 2 → ℝ) (ω i)
  have hs : MeasurableSet (closedBall x (r n) ×ˢ {(1 : Fin 2)}) :=
    measurableSet_closedBall.prod (measurableSet_singleton 1)
  have hZ_indep : iIndepFun Z (ℙstream μ h) :=
    (iIndepFun_eval_inhomDataStreamMeasure μ hh_meas hh_mem).comp
      (fun _ z ↦ (closedBall x (r n) ×ˢ {(1 : Fin 2)}).indicator (1 : ℝ^d × Fin 2 → ℝ) z)
      (fun _ ↦ measurable_const.indicator hs)
  have hZ_meas : ∀ i ∈ Finset.range n, AEMeasurable (Z i) (ℙstream μ h) :=
    fun i _ ↦ ((measurable_const.indicator hs).comp (measurable_pi_apply i)).aemeasurable
  have hZ_01 : ∀ i ∈ Finset.range n, ∀ᵐ ω ∂(ℙstream μ h), Z i ω ∈ Icc (0 : ℝ) 1 :=
    fun i _ ↦ ae_of_all _ fun ω ↦ by
      dsimp only [Z]
      by_cases hmem : ω i ∈ closedBall x (r n) ×ˢ {(1 : Fin 2)} <;> simp [hmem]
  have hθ : ∑ i ∈ Finset.range n, ∫ ω, Z i ω ∂(ℙstream μ h) =
      ∫ ω, ballLabelCount 1 r n x ω ∂(ℙstream μ h) :=
    (integral_finsetSum _ fun i hi ↦ Integrable.of_mem_Icc 0 1 (hZ_meas i hi) (hZ_01 i hi)).symm
  have hZ_sum : ∀ ω, ∑ i ∈ Finset.range n, Z i ω = ballLabelCount 1 r n x ω := fun _ ↦ rfl
  refine ⟨fun hε ↦ ?_, fun hτ ↦ ?_⟩
  · simpa only [hθ, hZ_sum] using
      measureReal_abs_sum_sub_ge_le_two_mul_exp_of_iIndepFun hZ_indep hZ_meas hZ_01 hε
  · rw [← hθ] at hτ
    simpa only [hZ_sum] using
      measureReal_sum_ge_two_mul_le_exp_neg_of_iIndepFun hZ_indep hZ_meas hZ_01 hτ

variable {hLim : ℝ^d → ℝ} (hhLim_meas : Measurable hLim)
  (hhLim_mem : ∀ x, hLim x ∈ Icc (0 : ℝ) 1) (hunif : HasUniformCesaroConvergence h hLim)
include hhLim_meas hhLim_mem hunif

/-- **Convergence of normalized expected label-`1` ball counts**:
`𝔼[N₁(n, x)] / (n μ(B(x, r_n))) → h(x)` at every Besicovitch-regular point `x`. -/
theorem tendsto_integral_ballLabelCount_one_div {x : ℝ^d} (hx : IsBesicovitchRegularPoint μ hLim x)
    {r : ℕ → ℝ} (hr : IsAdmissibleRadiusSeq d r) :
    Tendsto (fun n ↦ (∫ ω, ballLabelCount 1 r n x ω ∂(ℙstream μ h)) /
      ((n : ℝ) * μ.real (closedBall x (r n)))) atTop (𝓝 (hLim x)) := by
  have havg_lim : Tendsto (fun n : ℕ ↦ (μ.real (closedBall x (r n)))⁻¹ *
        ∫ y in closedBall x (r n), hLim y ∂μ) atTop (𝓝 (hLim x)) :=
    hx.2.1.comp hr.tendsto_nhdsGT_zero
  have hdiff_zero : Tendsto (fun n ↦ (∫ ω, ballLabelCount 1 r n x ω ∂(ℙstream μ h)) /
          ((n : ℝ) * μ.real (closedBall x (r n))) - (μ.real (closedBall x (r n)))⁻¹ *
          ∫ y in closedBall x (r n), hLim y ∂μ) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε; rw [hasUniformCesaroConvergence_iff] at hunif
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((hunif (ε / 2) (half_pos hε)).and (eventually_ne_atTop 0))
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hub, hn0⟩ := hN n hn; rw [Real.dist_eq, sub_zero,
      integral_ballLabelCount_one_div_eq_setIntegral_inhomCesaroMean μ hh_meas hh_mem r hn0 x,
      ← mul_sub]
    have hμr_pos : 0 < μ.real (closedBall x (r n)) := hx.1 (r n) (hr.pos n)
    have hces_int : IntegrableOn (fun y ↦ inhomCesaroMean (fun i ↦ h i y) n)
          (closedBall x (r n)) μ := by
      refine (Integrable.of_mem_Icc 0 1 ?_ (ae_of_all _ fun y ↦ ?_)).integrableOn
      · simp only [inhomCesaroMean_apply]
        exact ((Finset.measurable_sum _ fun i _ ↦ hh_meas i).const_mul _).aemeasurable
      · refine ⟨inhomCesaroMean_nonneg fun i _ ↦ (hh_mem i y).1, ?_⟩
        exact (inhomCesaroMean_le_of_forall_le fun i _ ↦ (hh_mem i y).2).trans
          (inhomCesaroMean_const hn0).le
    have hhLim_int : IntegrableOn hLim (closedBall x (r n)) μ :=
      (Integrable.of_mem_Icc 0 1 hhLim_meas.aemeasurable (ae_of_all _ hhLim_mem)).integrableOn
    rw [← integral_sub hces_int hhLim_int, abs_mul, abs_of_pos (inv_pos.mpr hμr_pos)]
    have hint_le :
        |∫ y in closedBall x (r n), (inhomCesaroMean (fun i ↦ h i y) n - hLim y) ∂μ| ≤
          (ε / 2) * μ.real (closedBall x (r n)) := by
      have h1 := norm_setIntegral_le_of_norm_le_const (measure_lt_top μ (closedBall x (r n)))
        (f := fun y ↦ inhomCesaroMean (fun i ↦ h i y) n - hLim y) (C := ε / 2) fun y _ ↦ by
        rw [norm_eq_abs]; exact (hub y).le
      rwa [norm_eq_abs] at h1
    calc (μ.real (closedBall x (r n)))⁻¹ *
          |∫ y in closedBall x (r n), (inhomCesaroMean (fun i ↦ h i y) n - hLim y) ∂μ|
        ≤ (μ.real (closedBall x (r n)))⁻¹ * ((ε / 2) * μ.real (closedBall x (r n))) :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hμr_pos.le)
      _ = ε / 2 := by field_simp [hμr_pos.ne']
      _ < ε := half_lt_self hε
  simpa using hdiff_zero.add havg_lim

/-- **Polynomial lower bound on expected label-`1` ball counts**: linear-in-volume lower bound
`D₂ n r_n^d ≤ D₁ n μ(B(x, r_n)) ≤ 𝔼[N₁(n, x)]` when `0 < h(x)`. -/
theorem eventually_integral_ballLabelCount_one_ge_of_pos
    {x : ℝ^d} (hx : IsBesicovitchRegularPoint μ hLim x)
    (hpos : 0 < hLim x) {r : ℕ → ℝ} (hr : IsAdmissibleRadiusSeq d r) :
    ∃ D₁ > 0, ∃ D₂ > 0, ∀ᶠ n : ℕ in atTop,
      D₂ * (n : ℝ) * (r n) ^ d ≤ D₁ * (n : ℝ) * μ.real (closedBall x (r n)) ∧
        D₁ * (n : ℝ) * μ.real (closedBall x (r n)) ≤
          ∫ ω, ballLabelCount 1 r n x ω ∂(ℙstream μ h) := by
  obtain ⟨c₀, hc₀, hev_ball⟩ := hx.eventually_mul_pow_le_measureReal_closedBall hr; have hlim :=
    tendsto_integral_ballLabelCount_one_div μ hh_meas hh_mem hhLim_meas hhLim_mem hunif hx hr
  refine ⟨hLim x / 2, half_pos hpos, (hLim x / 2) * c₀, by positivity, ?_⟩
  filter_upwards [hev_ball, (tendsto_order.mp hlim).1 (hLim x / 2) (half_lt_self hpos),
    eventually_ne_atTop 0] with n hball hgt hn0
  have hdenom : 0 < (n : ℝ) * μ.real (closedBall x (r n)) :=
    mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)) (hx.1 (r n) (hr.pos n))
  refine ⟨?_, by linarith [(lt_div_iff₀ hdenom).mp hgt]⟩
  have h1 : (hLim x / 2) * (n : ℝ) * (c₀ * (r n) ^ d) ≤
      (hLim x / 2) * (n : ℝ) * μ.real (closedBall x (r n)) :=
    mul_le_mul_of_nonneg_left hball (by positivity)
  linarith

/-- **Positive-limit almost-sure convergence of normalized label-`1` ball counts**: `N₁(n, x) /
𝔼[N₁(n, x)] → 1` a.s. when `0 < h(x)`. -/
theorem ae_tendsto_ballLabelCount_one_div_integral_of_pos
    {x : ℝ^d} (hx : IsBesicovitchRegularPoint μ hLim x)
    (hpos : 0 < hLim x) {r : ℕ → ℝ} (hr : IsAdmissibleRadiusSeq d r) :
    ∀ᵐ ω ∂(ℙstream μ h),
      Tendsto (fun n ↦ ballLabelCount 1 r n x ω /
        (∫ ω', ballLabelCount 1 r n x ω' ∂(ℙstream μ h))) atTop (𝓝 1) := by
  have := isProbabilityMeasure_inhomDataStreamMeasure μ hh_meas hh_mem
  obtain ⟨D₁, _, D₂, hD₂, hev_lb⟩ :=
    eventually_integral_ballLabelCount_one_ge_of_pos μ hh_meas hh_mem hhLim_meas hhLim_mem
      hunif hx hpos hr
  refine ae_tendsto_of_forall_Ioo_eventually_measureReal_le_exp hr fun ε hε ↦ ?_
  have hε_pos : 0 < ε := hε.1; refine ⟨2, zero_lt_two, D₂ * (ε ^ 2 / 4), by positivity, ?_⟩
  filter_upwards [hev_lb, eventually_ne_atTop 0] with n hlb hn0
  have hθ_lb : D₂ * (n : ℝ) * (r n) ^ d ≤
      ∫ ω, ballLabelCount 1 r n x ω ∂(ℙstream μ h) := hlb.1.trans hlb.2
  have hθ_pos : 0 < ∫ ω, ballLabelCount 1 r n x ω ∂(ℙstream μ h) :=
    lt_of_lt_of_le (mul_pos (mul_pos hD₂ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)))
      (pow_pos (hr.pos n) d)) hθ_lb
  have hset : {ω : ℕ → ℝ^d × Fin 2 | ε ≤ |ballLabelCount 1 r n x ω /
          (∫ ω', ballLabelCount 1 r n x ω' ∂(ℙstream μ h)) - 1|} =
      {ω | ε * (∫ ω', ballLabelCount 1 r n x ω' ∂(ℙstream μ h)) ≤
        |ballLabelCount 1 r n x ω - ∫ ω', ballLabelCount 1 r n x ω' ∂(ℙstream μ h)|} := by
    ext ω; simp only [mem_ofPred_eq]
    rw [div_sub_one hθ_pos.ne', abs_div, abs_of_pos hθ_pos, le_div_iff₀ hθ_pos]
  rw [hset]; refine ((measureReal_ballLabelCount_one_chernoff μ hh_meas hh_mem r n x).1
    ⟨hε.1.le, by linarith [hε.2]⟩).trans ?_
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) zero_le_two
  have h1 : (ε ^ 2 / 4) * (D₂ * (n : ℝ) * (r n) ^ d) ≤
      (ε ^ 2 / 4) * ∫ ω, ballLabelCount 1 r n x ω ∂(ℙstream μ h) :=
    mul_le_mul_of_nonneg_left hθ_lb (by positivity)
  linarith

/-- **Zero-limit unit-tilt Chernoff convergence**:
`N₁(n, x) / (n μ(B(x, r_n))) → 0` a.s. when `h(x) = 0`. -/
theorem ae_tendsto_ballLabelCount_one_div_of_eq_zero
    {x : ℝ^d} (hx : IsBesicovitchRegularPoint μ hLim x)
    (hzero : hLim x = 0) {r : ℕ → ℝ} (hr : IsAdmissibleRadiusSeq d r) :
    ∀ᵐ ω ∂(ℙstream μ h),
      Tendsto (fun n ↦ ballLabelCount 1 r n x ω /
        ((n : ℝ) * μ.real (closedBall x (r n)))) atTop (𝓝 0) := by
  have := isProbabilityMeasure_inhomDataStreamMeasure μ hh_meas hh_mem
  obtain ⟨c₀, hc₀, hev_ball⟩ := hx.eventually_mul_pow_le_measureReal_closedBall hr; have hlim :=
    tendsto_integral_ballLabelCount_one_div μ hh_meas hh_mem hhLim_meas hhLim_mem hunif hx hr
  rw [hzero] at hlim
  have he1_pos : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
  refine ae_tendsto_of_forall_Ioo_eventually_measureReal_le_exp hr fun ε hε ↦ ?_
  have hε_pos : 0 < ε := hε.1; refine ⟨1, zero_lt_one, c₀ * (ε / 2), by positivity, ?_⟩
  filter_upwards [hev_ball, (tendsto_order.mp hlim).2 ((ε / 2) / (Real.exp 1 - 1)) (by positivity),
    eventually_ne_atTop 0] with n hball hlt hn0
  have hdenom : 0 < (n : ℝ) * μ.real (closedBall x (r n)) :=
    mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)) (hx.1 (r n) (hr.pos n))
  let τ : ℝ := (ε / 2) * ((n : ℝ) * μ.real (closedBall x (r n)))
  have hτ : (Real.exp 1 - 1) * (∫ ω, ballLabelCount 1 r n x ω ∂(ℙstream μ h)) ≤ τ := by
    have h1 := mul_le_mul_of_nonneg_left ((div_lt_iff₀ hdenom).mp hlt).le he1_pos.le
    have hcancel : (Real.exp 1 - 1) * (((ε / 2) / (Real.exp 1 - 1)) *
        ((n : ℝ) * μ.real (closedBall x (r n)))) = τ := by
      dsimp only [τ]; field_simp [he1_pos.ne']
    linarith
  have hset : {ω : ℕ → ℝ^d × Fin 2 |
        ε ≤ |ballLabelCount 1 r n x ω / ((n : ℝ) * μ.real (closedBall x (r n))) - 0|} =
      {ω | 2 * τ ≤ ballLabelCount 1 r n x ω} := by
    ext ω; have hnn : 0 ≤ ballLabelCount 1 r n x ω / ((n : ℝ) * μ.real (closedBall x (r n))) :=
      div_nonneg (ballLabelCount_nonneg 1 r n x ω) hdenom.le
    simp only [mem_ofPred_eq, sub_zero]; rw [abs_of_nonneg hnn, le_div_iff₀ hdenom]
    dsimp only [τ]; constructor <;> intro hle <;> linarith
  rw [hset, one_mul]
  refine ((measureReal_ballLabelCount_one_chernoff μ hh_meas hh_mem r n x).2 hτ).trans
    (exp_le_exp.mpr ?_)
  have h1 : (ε / 2) * ((n : ℝ) * (c₀ * (r n) ^ d)) ≤ τ :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hball (Nat.cast_nonneg n)) (by positivity)
  linarith

/-- Almost-sure convergence `N₁(n, x) / N_tot(n, x) → h(x)` at every Besicovitch-regular
point `x`. -/
theorem ae_tendsto_ballLabelCount_one_div_ballTotalCount_of_regular
    {x : ℝ^d} (hx : IsBesicovitchRegularPoint μ hLim x)
    {r : ℕ → ℝ} (hr : IsAdmissibleRadiusSeq d r) :
    ∀ᵐ ω ∂(ℙstream μ h),
      Tendsto (fun n ↦ ballLabelCount 1 r n x ω / ballTotalCount r n x ω) atTop (𝓝 (hLim x)) := by
  have hN1_div : ∀ᵐ ω ∂(ℙstream μ h), Tendsto (fun n ↦ ballLabelCount 1 r n x ω /
          ((n : ℝ) * μ.real (closedBall x (r n)))) atTop (𝓝 (hLim x)) := by
    rcases eq_or_lt_of_le (hhLim_mem x).1 with hzero | hpos
    · simpa [← hzero] using
        ae_tendsto_ballLabelCount_one_div_of_eq_zero μ hh_meas hh_mem hhLim_meas hhLim_mem
          hunif hx hzero.symm hr
    · have hE_lim :=
        tendsto_integral_ballLabelCount_one_div μ hh_meas hh_mem hhLim_meas hhLim_mem hunif hx hr
      obtain ⟨D₁, _, D₂, hD₂, hev_lb⟩ :=
        eventually_integral_ballLabelCount_one_ge_of_pos μ hh_meas hh_mem hhLim_meas hhLim_mem
          hunif hx hpos hr
      filter_upwards [ae_tendsto_ballLabelCount_one_div_integral_of_pos μ hh_meas hh_mem
        hhLim_meas hhLim_mem hunif hx hpos hr] with ω hω
      have hmul : Tendsto (fun n ↦ (ballLabelCount 1 r n x ω /
            (∫ ω', ballLabelCount 1 r n x ω' ∂(ℙstream μ h))) *
          ((∫ ω', ballLabelCount 1 r n x ω' ∂(ℙstream μ h)) /
            ((n : ℝ) * μ.real (closedBall x (r n))))) atTop (𝓝 (1 * hLim x)) := hω.mul hE_lim
      rw [one_mul] at hmul; refine hmul.congr' ?_
      filter_upwards [hev_lb, eventually_ne_atTop 0] with n hlb hn0
      have hE_ne : (∫ ω', ballLabelCount 1 r n x ω' ∂(ℙstream μ h)) ≠ 0 :=
        ne_of_gt (lt_of_lt_of_le (mul_pos (mul_pos hD₂ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)))
          (pow_pos (hr.pos n) d)) (hlb.1.trans hlb.2))
      exact div_mul_div_cancel₀ hE_ne
  filter_upwards [hN1_div, ae_tendsto_ballTotalCount_div μ hh_meas hh_mem hx hr] with ω h1 htot
  have hdiv : Tendsto (fun n ↦
      (ballLabelCount 1 r n x ω / ((n : ℝ) * μ.real (closedBall x (r n)))) /
      (ballTotalCount r n x ω / ((n : ℝ) * μ.real (closedBall x (r n)))))
      atTop (𝓝 (hLim x / 1)) := h1.div htot one_ne_zero
  rw [div_one] at hdiv; refine hdiv.congr' ?_; filter_upwards [eventually_ne_atTop 0] with n hn0
  have hdenom : (n : ℝ) * μ.real (closedBall x (r n)) ≠ 0 :=
    (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)) (hx.1 (r n) (hr.pos n))).ne'
  exact div_div_div_cancel_right₀ hdenom _ _

/-- **Almost-everywhere almost-sure convergence of local ball label ratios**: for `μ`-almost
every `x ∈ ℝ^d`, `N₁(n, x) / N_tot(n, x) → h(x)` almost surely as `n → ∞`. -/
theorem ae_ae_tendsto_ballLabelCount_one_div_ballTotalCount
    {r : ℕ → ℝ} (hr : IsAdmissibleRadiusSeq d r) :
    ∀ᵐ x ∂μ, ∀ᵐ ω ∂(ℙstream μ h),
      Tendsto (fun n ↦ ballLabelCount 1 r n x ω / ballTotalCount r n x ω) atTop (𝓝 (hLim x)) := by
  filter_upwards [ae_isBesicovitchRegularPoint μ hhLim_meas hhLim_mem] with x hx
  exact ae_tendsto_ballLabelCount_one_div_ballTotalCount_of_regular μ hh_meas hh_mem
    hhLim_meas hhLim_mem hunif hx hr

/-- Signed label-margin ratio convergence `(N₁(n, x) - N₀(n, x)) / N_tot(n, x) → 2 h(x) - 1`
almost surely at every Besicovitch-regular point `x`. -/
theorem ae_tendsto_ballLabelDiff_div_ballTotalCount_of_regular
    {x : ℝ^d} (hx : IsBesicovitchRegularPoint μ hLim x)
    {r : ℕ → ℝ} (hr : IsAdmissibleRadiusSeq d r) :
    ∀ᵐ ω ∂(ℙstream μ h), Tendsto (fun n ↦
        (ballLabelCount 1 r n x ω - ballLabelCount 0 r n x ω) / ballTotalCount r n x ω)
        atTop (𝓝 (2 * hLim x - 1)) := by
  filter_upwards [ae_tendsto_ballLabelCount_one_div_ballTotalCount_of_regular μ hh_meas hh_mem
      hhLim_meas hhLim_mem hunif hx hr,
    ae_eventually_ballTotalCount_pos μ hh_meas hh_mem hx hr] with ω hlim hpos
  have hlin : Tendsto (fun n ↦ 2 * (ballLabelCount 1 r n x ω / ballTotalCount r n x ω) - 1)
      atTop (𝓝 (2 * hLim x - 1)) := (hlim.const_mul 2).sub tendsto_const_nhds
  refine hlin.congr' ?_; filter_upwards [hpos] with n hn_pos
  have hsum := ballLabelCount_zero_add_one r n x ω
  have hne : ballTotalCount r n x ω ≠ 0 := hn_pos.ne'; field_simp [hne]; linarith

end LocalBallRatioConvergence

end Papers.arxiv_2404_02262
