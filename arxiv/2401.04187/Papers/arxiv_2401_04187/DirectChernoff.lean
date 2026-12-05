module

/- Source paper attribution (adapted work):
   Adapted from: Harvey Diamond, Mark Kon, and Louise Raphael,
   "Asymptotics of the Minimal Feedback Arc Set in Erdős-Rényi Graphs",
   arXiv:2401.04187 (v1), https://arxiv.org/abs/2401.04187.
   Copyright (c) 2024 Harvey Diamond, Mark Kon, Louise Raphael.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5 of CC BY 4.0).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2401_04187.FixedProbability

/-!
# Direct Chernoff Bound and Logarithmic-Threshold FAS Asymptotics

This module formalizes Section 4 (and the abstract's lower-bounded sparse threshold) of
Harvey Diamond, Mark Kon, and Louise Raphael, *Asymptotics of the Minimal Feedback Arc Set in
Erdős–Rényi Graphs* (`arXiv:2401.04187v1`), deriving the direct Chernoff upper bound for the
forward-to-backward arc ratio event `Papers.arxiv_2401_04187.rawRatioEvent` and establishing
asymptotic vanishing of `Papers.arxiv_2401_04187.fasRatioEvent` at the logarithmic threshold
`C * log n / n`:

1. **Exact MGF of `X - r * Y` (`Papers.arxiv_2401_04187.mgf_forward_sub_mul_backward_eq_exp`)**:
   expresses the moment-generating function of `(D.forwardArcCount id : ℝ) - r *
   (D.backwardArcCount id : ℝ)` under `Digraph.binomialRandomMeasure (Fin n) p` in terms of
   `Papers.arxiv_2401_04187.chernoffLogMGF`.
2. **Direct Chernoff tail bound
   (`Papers.arxiv_2401_04187.measureReal_rawRatioEvent_le_directChernoff_of_nonneg`,
   `Papers.arxiv_2401_04187.measureReal_rawRatioEvent_le_directChernoff`)**:
   applies `ProbabilityTheory.measure_ge_le_exp_mul_mgf` at the optimal quadratic tilt
   `Papers.arxiv_2401_04187.chernoffOptT (p : ℝ) (1 + ε)` together with
   `Papers.arxiv_2401_04187.chernoffLogMGF_optT_le` for `0 ≤ p ≤ 1 / 2` and `0 < p ≤ 1 / 2`.
3. **Logarithmic-threshold FAS asymptotics
   (`Papers.arxiv_2401_04187.exists_unitInterval_seq_eq_log_div`,
   `Papers.arxiv_2401_04187.tendsto_measureReal_fasRatioEvent_zero_of_log_threshold`,
   `Papers.arxiv_2401_04187.tendsto_measureReal_fasRatioEvent_zero_of_log_threshold_ge`)**:
   constructs valid `unitInterval`-valued sequences eventually equal to `C * log n / n`, proves
   that `(binomialRandomMeasure (Fin n) (p n)).real (fasRatioEvent n (1 + ε)) → 0` for
   `C * (ε ^ 2 / (4 * (1 + (1 + ε) ^ 2))) > 1`, and generalizes the limit to arbitrary
   sequences eventually satisfying `C * log n / n ≤ p n` by combining the direct Chernoff bound
   on `p n ≤ 1 / 2`, Hoeffding's bound on `1 / 2 < p n < 1`, and exact vanishing at `p n = 1`.

## Main declarations

- `Papers.arxiv_2401_04187.mgf_forward_sub_mul_backward_eq_exp`
- `Papers.arxiv_2401_04187.measureReal_rawRatioEvent_le_directChernoff_of_nonneg`
- `Papers.arxiv_2401_04187.measureReal_rawRatioEvent_le_directChernoff`
- `Papers.arxiv_2401_04187.exists_unitInterval_seq_eq_log_div`
- `Papers.arxiv_2401_04187.tendsto_measureReal_fasRatioEvent_zero_of_log_threshold`
- `Papers.arxiv_2401_04187.tendsto_measureReal_fasRatioEvent_zero_of_log_threshold_ge`

## Source correspondence

- `feedback_arc_set_arxiv.tex` (`arXiv:2401.04187v1`):
  - Section 4, MGF identity in proof of Theorem 4.1:
    `Papers.arxiv_2401_04187.mgf_forward_sub_mul_backward_eq_exp`.
  - Section 4, Theorem 4.1 (Equation (6)) and uniform remark (`0 ≤ p ≤ 1 / 2`):
    `Papers.arxiv_2401_04187.measureReal_rawRatioEvent_le_directChernoff`,
    `Papers.arxiv_2401_04187.measureReal_rawRatioEvent_le_directChernoff_of_nonneg`.
  - Section 4, Theorem 4.2:
    `Papers.arxiv_2401_04187.exists_unitInterval_seq_eq_log_div`,
    `Papers.arxiv_2401_04187.tendsto_measureReal_fasRatioEvent_zero_of_log_threshold`.
  - Abstract, lower-bounded sparse threshold (`p ≥ C log n / n`):
    `Papers.arxiv_2401_04187.tendsto_measureReal_fasRatioEvent_zero_of_log_threshold_ge`.
-/

@[expose] public section

namespace Papers.arxiv_2401_04187

open Digraph MeasureTheory ProbabilityTheory
open scoped Finset Nat unitInterval

/-! ### 1. Exact MGF and Direct Chernoff Inequality -/

section DirectChernoffBound

private lemma finite_digraph_fin (n : ℕ) : Finite (Digraph (Fin n)) :=
  Finite.of_injective (fun D : Digraph (Fin n) ↦ D.Adj) fun _ _ h ↦ by
    ext u v
    exact iff_of_eq (congrFun (congrFun h u) v)

private lemma one_sub_add_mul_exp_pos (p : unitInterval) (u : ℝ) :
    0 < 1 - (p : ℝ) + (p : ℝ) * Real.exp u := by
  rcases p.2.1.eq_or_lt with hp0 | hp0
  · rw [← hp0]
    norm_num
  · have h1p : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
    have hpu : 0 < (p : ℝ) * Real.exp u := mul_pos hp0 (Real.exp_pos u)
    linarith

/-- Moment-generating function of `(D.forwardArcCount id : ℝ) - r * (D.backwardArcCount id : ℝ)`
under `binomialRandomMeasure (Fin n) p` evaluated via independence of upper- and lower-triangular
arc counts and the binomial MGF. -/
theorem mgf_forward_sub_mul_backward_eq_exp (n : ℕ) (p : unitInterval) (r t : ℝ) :
    ProbabilityTheory.mgf
        (fun D : Digraph (Fin n) ↦
          (D.forwardArcCount id : ℝ) - r * (D.backwardArcCount id : ℝ))
        (binomialRandomMeasure (Fin n) p) t =
      Real.exp ((n.choose 2 : ℝ) * chernoffLogMGF (p : ℝ) r t) := by
  set μ := binomialRandomMeasure (Fin n) p
  set X : Digraph (Fin n) → ℝ := fun D ↦ (D.forwardArcCount id : ℝ)
  set Y : Digraph (Fin n) → ℝ := fun D ↦ (D.backwardArcCount id : ℝ)
  have hfun : (fun D : Digraph (Fin n) ↦ X D - r * Y D) = X + fun D ↦ (-r) * Y D := by
    ext D
    simp [sub_eq_add_neg]
  have hX_law : HasLaw X Bin(ℝ, n.choose 2, p) μ := by
    simpa [X, Fintype.card_fin] using hasLaw_cast_forwardArcCount_binomial (V := Fin n) p
  have hY_law : HasLaw Y Bin(ℝ, n.choose 2, p) μ := by
    simpa [Y, Fintype.card_fin] using hasLaw_cast_backwardArcCount_binomial (V := Fin n) p
  have hInd : IndepFun X (fun D ↦ (-r) * Y D) μ :=
    (indepFun_cast_forwardArcCount_backwardArcCount (V := Fin n) p).comp
      measurable_id (measurable_const_mul (-r))
  have hX_meas : AEStronglyMeasurable X μ := hX_law.aemeasurable.aestronglyMeasurable
  have hY_meas : AEStronglyMeasurable (fun D ↦ (-r) * Y D) μ :=
    (hY_law.aemeasurable.const_mul (-r)).aestronglyMeasurable
  have hmgf_X : mgf X μ t = (1 - (p : ℝ) + (p : ℝ) * Real.exp t) ^ (n.choose 2) := by
    rw [← mgf_id_map hX_law.aemeasurable, hX_law.map_eq,
      TauCeti.Probability.mgf_id_map_cast_binomial]
  have hmgf_Y : mgf (fun D ↦ (-r) * Y D) μ t =
      (1 - (p : ℝ) + (p : ℝ) * Real.exp (-r * t)) ^ (n.choose 2) := by
    rw [mgf_const_mul (-r), ← mgf_id_map hY_law.aemeasurable, hY_law.map_eq,
      TauCeti.Probability.mgf_id_map_cast_binomial, neg_mul]
  have hpos1 : 0 < 1 - (p : ℝ) + (p : ℝ) * Real.exp t := one_sub_add_mul_exp_pos p t
  have hpos2 : 0 < 1 - (p : ℝ) + (p : ℝ) * Real.exp (-r * t) :=
    one_sub_add_mul_exp_pos p (-r * t)
  rw [hfun, hInd.mgf_add' hX_meas hY_meas, hmgf_X, hmgf_Y, ← mul_pow,
    chernoffLogMGF_def, ← Real.log_pow, Real.exp_log (pow_pos (mul_pos hpos1 hpos2) _)]

private lemma measureReal_rawRatioEvent_le_directChernoff_aux (n : ℕ) {p : unitInterval}
    (hp0 : 0 ≤ (p : ℝ)) (hp1 : (p : ℝ) ≤ 1 / 2) {ε : ℝ} (hε : 0 ≤ ε) :
    (binomialRandomMeasure (Fin n) p).real (rawRatioEvent n (1 + ε)) ≤
      Real.exp (-((p : ℝ) / (2 * (1 - (p : ℝ)))) *
        ((n.choose 2 : ℝ) * ε ^ 2 / (1 + (1 + ε) ^ 2))) := by
  set μ := binomialRandomMeasure (Fin n) p
  let U : Digraph (Fin n) → ℝ :=
    fun D ↦ (D.forwardArcCount id : ℝ) - (1 + ε) * (D.backwardArcCount id : ℝ)
  set t : ℝ := chernoffOptT (p : ℝ) (1 + ε)
  have ht : 0 ≤ t := by
    dsimp only [t]
    rw [chernoffOptT_def]
    have hnum : 0 ≤ (1 + ε) - 1 := by linarith
    have h1p : 0 < 1 - (p : ℝ) := by linarith
    positivity
  have hfin : Finite (Digraph (Fin n)) := finite_digraph_fin n
  have h_int : Integrable (fun D : Digraph (Fin n) ↦ Real.exp (t * U D)) μ := .of_finite
  have hset : rawRatioEvent n (1 + ε) = {D : Digraph (Fin n) | 0 ≤ U D} := by
    ext D
    exact mem_rawRatioEvent_iff_sub_nonneg
  have h_chernoff := ProbabilityTheory.measure_ge_le_exp_mul_mgf (X := U) (μ := μ) 0 ht h_int
  have h_mgf : ProbabilityTheory.mgf U μ t =
      Real.exp ((n.choose 2 : ℝ) * chernoffLogMGF (p : ℝ) (1 + ε) t) :=
    mgf_forward_sub_mul_backward_eq_exp n p (1 + ε) t
  have h_log : chernoffLogMGF (p : ℝ) (1 + ε) t ≤
      -((p : ℝ) / (2 * (1 - (p : ℝ)))) * (((1 + ε) - 1) ^ 2 / (1 + (1 + ε) ^ 2)) :=
    chernoffLogMGF_optT_le hp0 hp1 (by linarith)
  have h_exp : (n.choose 2 : ℝ) * chernoffLogMGF (p : ℝ) (1 + ε) t ≤
      -((p : ℝ) / (2 * (1 - (p : ℝ)))) * ((n.choose 2 : ℝ) * ε ^ 2 / (1 + (1 + ε) ^ 2)) := by
    have hmul := mul_le_mul_of_nonneg_left h_log (Nat.cast_nonneg (n.choose 2))
    refine hmul.trans_eq ?_
    ring
  rw [hset]
  simp only [mul_zero, Real.exp_zero, one_mul, h_mgf] at h_chernoff
  exact h_chernoff.trans (Real.exp_le_exp.mpr h_exp)

/-- **Direct Chernoff bound for the raw forward-to-backward arc ratio** (`0 ≤ p ≤ 1 / 2`): for
every `n : ℕ`, `p : unitInterval` with `(p : ℝ) ≤ 1 / 2`, and `ε ≥ 0`,
`(binomialRandomMeasure (Fin n) p).real (rawRatioEvent n (1 + ε)) ≤
  Real.exp (-((p : ℝ) / (2 * (1 - (p : ℝ)))) * ((n.choose 2 : ℝ) * ε ^ 2 / (1 + (1 + ε) ^ 2)))`.
-/
theorem measureReal_rawRatioEvent_le_directChernoff_of_nonneg (n : ℕ) {p : unitInterval}
    (hp : (p : ℝ) ≤ 1 / 2) {ε : ℝ} (hε : 0 ≤ ε) :
    (binomialRandomMeasure (Fin n) p).real (rawRatioEvent n (1 + ε)) ≤
      Real.exp (-((p : ℝ) / (2 * (1 - (p : ℝ)))) *
        ((n.choose 2 : ℝ) * ε ^ 2 / (1 + (1 + ε) ^ 2))) :=
  measureReal_rawRatioEvent_le_directChernoff_aux n p.2.1 hp hε

/-- **Direct Chernoff bound for the raw forward-to-backward arc ratio** (`0 < p ≤ 1 / 2`): for
every `n : ℕ`, `p : unitInterval` with `0 < (p : ℝ) ≤ 1 / 2`, and `ε ≥ 0`,
`(binomialRandomMeasure (Fin n) p).real (rawRatioEvent n (1 + ε)) ≤
  Real.exp (-((p : ℝ) / (2 * (1 - (p : ℝ)))) * ((n.choose 2 : ℝ) * ε ^ 2 / (1 + (1 + ε) ^ 2)))`.
-/
theorem measureReal_rawRatioEvent_le_directChernoff (n : ℕ) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) ≤ 1 / 2) {ε : ℝ} (hε : 0 ≤ ε) :
    (binomialRandomMeasure (Fin n) p).real (rawRatioEvent n (1 + ε)) ≤
      Real.exp (-((p : ℝ) / (2 * (1 - (p : ℝ)))) *
        ((n.choose 2 : ℝ) * ε ^ 2 / (1 + (1 + ε) ^ 2))) :=
  measureReal_rawRatioEvent_le_directChernoff_aux n hp0.le hp1 hε

end DirectChernoffBound

/-! ### 2. Logarithmic-Threshold Extremal FAS Asymptotics -/

section LogarithmicThresholdAsymptotics

private lemma tendsto_log_div_nat_atTop :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
  have hreal : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  exact hreal.comp tendsto_natCast_atTop_atTop

/-- For any `C ≥ 0`, there exists a sequence `p : ℕ → unitInterval` eventually equal to
`C * Real.log (n : ℝ) / (n : ℝ)`. -/
theorem exists_unitInterval_seq_eq_log_div {C : ℝ} (hC : 0 ≤ C) :
    ∃ p : ℕ → unitInterval,
      ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) = C * Real.log (n : ℝ) / (n : ℝ) := by
  refine ⟨fun n ↦ ⟨min 1 (max 0 (C * Real.log (n : ℝ) / (n : ℝ))),
    le_min zero_le_one (le_max_left 0 _), min_le_left 1 _⟩, ?_⟩
  have h_lim :
      Filter.Tendsto (fun n : ℕ ↦ C * Real.log (n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
    simpa [mul_div_assoc] using tendsto_log_div_nat_atTop.const_mul C
  have h_le1 : ∀ᶠ n : ℕ in Filter.atTop, C * Real.log (n : ℝ) / (n : ℝ) ≤ 1 :=
    h_lim.eventually (ge_mem_nhds zero_lt_one)
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ), h_le1] with n hn1 hle1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hnonneg : 0 ≤ C * Real.log (n : ℝ) / (n : ℝ) :=
    div_nonneg (mul_nonneg hC (Real.log_nonneg hn_ge1)) (by linarith)
  simp [max_eq_right hnonneg, min_eq_right hle1]

private lemma choose_two_cast_eq (n : ℕ) (hn : 1 ≤ n) :
    (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have h2 := congrArg (Nat.cast (R := ℝ)) (two_mul_choose_two_eq n)
  have hsub1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  push_cast [hsub1] at h2
  linarith

private lemma measureReal_fasRatioEvent_one_eq_zero {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 1 < r) :
    (binomialRandomMeasure (Fin n) 1).real (fasRatioEvent n r) = 0 := by
  set D₀ : Digraph (Fin n) := (⊤ : Digraph (Fin n)).loopless
  have hfwd : D₀.forwardArcCount id = n.choose 2 := by
    rw [forwardArcCount_id_eq_sum_arcNatIndicator]
    have hterm : ∀ e ∈ upperTriangularPairs (Fin n), arcNatIndicator e D₀ = 1 := by
      intro e he
      have hne : e.1 ≠ e.2 := ne_of_lt (mem_upperTriangularPairs_iff.mp he)
      exact arcNatIndicator_of_adj (by simp [D₀, hne])
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one,
      card_upperTriangularPairs, Fintype.card_fin]
  have hbwd : D₀.backwardArcCount id = n.choose 2 := by
    rw [backwardArcCount_id_eq_sum_arcNatIndicator]
    have hterm : ∀ e ∈ lowerTriangularPairs (Fin n), arcNatIndicator e D₀ = 1 := by
      intro e he
      have hne : e.1 ≠ e.2 := ne_of_gt (mem_lowerTriangularPairs_iff.mp he)
      exact arcNatIndicator_of_adj (by simp [D₀, hne])
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one,
      card_lowerTriangularPairs, Fintype.card_fin]
  have hnot : D₀ ∉ rawRatioEvent n r := by
    rw [mem_rawRatioEvent_iff, hfwd, hbwd]
    have hpos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
    linarith [mul_lt_mul_of_pos_right hr hpos]
  have hraw0 : (binomialRandomMeasure (Fin n) 1).real (rawRatioEvent n r) = 0 := by
    rw [binomialRandomMeasure_one, measureReal_def,
      Measure.dirac_apply' D₀ (measurableSet_rawRatioEvent n r),
      Set.indicator_of_notMem hnot, ENNReal.toReal_zero]
  have hle := (measureReal_fasRatioEvent_le_factorial_mul n 1 r).trans_eq (by rw [hraw0, mul_zero])
  exact le_antisymm hle measureReal_nonneg

private lemma measureReal_fasRatioEvent_le_exp_log_of_le_half {n : ℕ} {p : unitInterval}
    {ε C : ℝ} (hε : 0 < ε) (hn : 2 ≤ n)
    (hp_low : C * Real.log (n : ℝ) / (n : ℝ) ≤ (p : ℝ)) (hp_half : (p : ℝ) ≤ 1 / 2) :
    (binomialRandomMeasure (Fin n) p).real (fasRatioEvent n (1 + ε)) ≤
      Real.exp (((1 - C * (ε ^ 2 / (4 * (1 + (1 + ε) ^ 2)))) * (n : ℝ) +
        C * (ε ^ 2 / (4 * (1 + (1 + ε) ^ 2)))) * Real.log (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlem21 := measureReal_fasRatioEvent_le_factorial_mul n p (1 + ε)
  have hchernoff := measureReal_rawRatioEvent_le_directChernoff_of_nonneg n hp_half hε.le
  have hfact_le : ((n)! : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  have hpow_eq : (n : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log (n : ℝ)) := by
    rw [← Real.exp_log (pow_pos hn_pos n), Real.log_pow]
  have h1p_pos : 0 < 1 - (p : ℝ) := by linarith
  have h1p_le : 1 - (p : ℝ) ≤ 1 := sub_le_self 1 (unitInterval.nonneg p)
  have hp_div_le : (p : ℝ) ≤ (p : ℝ) / (1 - (p : ℝ)) :=
    (le_div_iff₀ h1p_pos).mpr (mul_le_of_le_one_right (unitInterval.nonneg p) h1p_le)
  have hchoose : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 :=
    choose_two_cast_eq n (by omega)
  have hcoeff_nonneg : 0 ≤ (n.choose 2 : ℝ) * ε ^ 2 / (1 + (1 + ε) ^ 2) := by positivity
  have hexp_mid :
      (C * Real.log (n : ℝ) / (n : ℝ) / 2) * ((n.choose 2 : ℝ) * ε ^ 2 / (1 + (1 + ε) ^ 2)) ≤
        ((p : ℝ) / (2 * (1 - (p : ℝ)))) * ((n.choose 2 : ℝ) * ε ^ 2 / (1 + (1 + ε) ^ 2)) := by
    refine mul_le_mul_of_nonneg_right ?_ hcoeff_nonneg
    have h1 : C * Real.log (n : ℝ) / (n : ℝ) / 2 ≤ (p : ℝ) / 2 :=
      div_le_div_of_nonneg_right hp_low (by norm_num)
    have h2 : (p : ℝ) / 2 ≤ (p : ℝ) / (2 * (1 - (p : ℝ))) := by
      have hid : (p : ℝ) / (2 * (1 - (p : ℝ))) = ((p : ℝ) / (1 - (p : ℝ))) / 2 := by
        field_simp [h1p_pos.ne']
      rw [hid]
      exact div_le_div_of_nonneg_right hp_div_le (by norm_num)
    exact h1.trans h2
  have hexp_eq :
      (C * Real.log (n : ℝ) / (n : ℝ) / 2) * ((n.choose 2 : ℝ) * ε ^ 2 / (1 + (1 + ε) ^ 2)) =
        C * (ε ^ 2 / (4 * (1 + (1 + ε) ^ 2))) * ((n : ℝ) - 1) * Real.log (n : ℝ) := by
    rw [hchoose]
    have hden : 1 + (1 + ε) ^ 2 ≠ 0 := by positivity
    field_simp [hn_pos.ne', hden]
    ring
  have h_upper_exp :
      (n : ℝ) * Real.log (n : ℝ) -
          ((p : ℝ) / (2 * (1 - (p : ℝ)))) * ((n.choose 2 : ℝ) * ε ^ 2 / (1 + (1 + ε) ^ 2)) ≤
        ((1 - C * (ε ^ 2 / (4 * (1 + (1 + ε) ^ 2)))) * (n : ℝ) +
          C * (ε ^ 2 / (4 * (1 + (1 + ε) ^ 2)))) * Real.log (n : ℝ) := by
    have hsub : (n : ℝ) * Real.log (n : ℝ) -
        C * (ε ^ 2 / (4 * (1 + (1 + ε) ^ 2))) * ((n : ℝ) - 1) * Real.log (n : ℝ) =
        ((1 - C * (ε ^ 2 / (4 * (1 + (1 + ε) ^ 2)))) * (n : ℝ) +
          C * (ε ^ 2 / (4 * (1 + (1 + ε) ^ 2)))) * Real.log (n : ℝ) := by ring
    linarith [hexp_mid, hexp_eq]
  calc
    (binomialRandomMeasure (Fin n) p).real (fasRatioEvent n (1 + ε))
      ≤ ((n)! : ℝ) * (binomialRandomMeasure (Fin n) p).real (rawRatioEvent n (1 + ε)) := hlem21
    _ ≤ ((n)! : ℝ) * Real.exp (-((p : ℝ) / (2 * (1 - (p : ℝ)))) *
          ((n.choose 2 : ℝ) * ε ^ 2 / (1 + (1 + ε) ^ 2))) :=
          mul_le_mul_of_nonneg_left hchernoff (Nat.cast_nonneg _)
    _ ≤ Real.exp ((n : ℝ) * Real.log (n : ℝ)) *
          Real.exp (-((p : ℝ) / (2 * (1 - (p : ℝ)))) *
            ((n.choose 2 : ℝ) * ε ^ 2 / (1 + (1 + ε) ^ 2))) := by
          gcongr
          exact hfact_le.trans_eq hpow_eq
    _ = Real.exp ((n : ℝ) * Real.log (n : ℝ) -
          ((p : ℝ) / (2 * (1 - (p : ℝ)))) * ((n.choose 2 : ℝ) * ε ^ 2 / (1 + (1 + ε) ^ 2))) := by
          rw [← Real.exp_add, neg_mul, ← sub_eq_add_neg]
    _ ≤ Real.exp (((1 - C * (ε ^ 2 / (4 * (1 + (1 + ε) ^ 2)))) * (n : ℝ) +
          C * (ε ^ 2 / (4 * (1 + (1 + ε) ^ 2)))) * Real.log (n : ℝ)) := by
          gcongr

private lemma measureReal_fasRatioEvent_le_hoeffding_of_half_lt {n : ℕ} {p : unitInterval}
    {ε : ℝ} (hε : 0 < ε) (hp_half : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hn4 : 4 ≤ n)
    (hlogn : Real.log (n : ℝ) / (n : ℝ) ≤ ((1 / 4 : ℝ) * (ε / (2 + ε)) ^ 2) / 4) :
    (binomialRandomMeasure (Fin n) p).real (fasRatioEvent n (1 + ε)) ≤
      2 * Real.exp (((1 / 4 : ℝ) * (ε / (2 + ε)) ^ 2) / 2 -
        (((1 / 4 : ℝ) * (ε / (2 + ε)) ^ 2) / 4) * (n : ℝ)) := by
  set c₀ : ℝ := (1 / 4 : ℝ) * (ε / (2 + ε)) ^ 2
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlem21 := measureReal_fasRatioEvent_le_factorial_mul n p (1 + ε)
  have hhoeff := measureReal_rawRatioEvent_le_hoeffding n (by linarith) hp1 hε
  have hp_sq : (1 / 4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
  have hc_le : c₀ * (n.choose 2 : ℝ) ≤ (p : ℝ) ^ 2 * (ε / (2 + ε)) ^ 2 * (n.choose 2 : ℝ) := by
    have hmul : c₀ ≤ (p : ℝ) ^ 2 * (ε / (2 + ε)) ^ 2 :=
      mul_le_mul_of_nonneg_right hp_sq (sq_nonneg _)
    exact mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg _)
  have hhoeff' :
      (binomialRandomMeasure (Fin n) p).real (rawRatioEvent n (1 + ε)) ≤
        2 * Real.exp (-c₀ * (n.choose 2 : ℝ)) :=
    hhoeff.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num))
  have hfact_le : ((n)! : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  have hpow_eq : (n : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log (n : ℝ)) := by
    rw [← Real.exp_log (pow_pos hn_pos n), Real.log_pow]
  have hchoose : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 :=
    choose_two_cast_eq n (by omega)
  have hlog_mul : Real.log (n : ℝ) ≤ (c₀ / 4) * (n : ℝ) := (div_le_iff₀ hn_pos).mp hlogn
  have hexp_bound :
      (n : ℝ) * Real.log (n : ℝ) - c₀ * (n.choose 2 : ℝ) ≤ c₀ / 2 - (c₀ / 4) * (n : ℝ) := by
    rw [hchoose]
    have h1 : (n : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) * ((c₀ / 4) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_mul hn_pos.le
    have h2 : (n : ℝ) * ((c₀ / 4) * (n : ℝ)) - c₀ * ((n : ℝ) * ((n : ℝ) - 1) / 2) =
        (n : ℝ) * (c₀ / 2 - (c₀ / 4) * (n : ℝ)) := by ring
    have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have hc₀_nonneg : 0 ≤ c₀ := by positivity
    have hneg : c₀ / 2 - (c₀ / 4) * (n : ℝ) ≤ 0 := by
      have h4le : (c₀ / 4) * 4 ≤ (c₀ / 4) * (n : ℝ) := mul_le_mul_of_nonneg_left h4 (by positivity)
      linarith
    have h3 : (n : ℝ) * (c₀ / 2 - (c₀ / 4) * (n : ℝ)) ≤ 1 * (c₀ / 2 - (c₀ / 4) * (n : ℝ)) :=
      mul_le_mul_of_nonpos_right hn1 hneg
    linarith
  calc
    (binomialRandomMeasure (Fin n) p).real (fasRatioEvent n (1 + ε))
      ≤ ((n)! : ℝ) * (binomialRandomMeasure (Fin n) p).real (rawRatioEvent n (1 + ε)) := hlem21
    _ ≤ ((n)! : ℝ) * (2 * Real.exp (-c₀ * (n.choose 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hhoeff' (Nat.cast_nonneg _)
    _ ≤ Real.exp ((n : ℝ) * Real.log (n : ℝ)) * (2 * Real.exp (-c₀ * (n.choose 2 : ℝ))) := by
          gcongr
          exact hfact_le.trans_eq hpow_eq
    _ = 2 * Real.exp ((n : ℝ) * Real.log (n : ℝ) - c₀ * (n.choose 2 : ℝ)) := by
          rw [mul_left_comm, ← Real.exp_add, sub_eq_add_neg, neg_mul]
    _ ≤ 2 * Real.exp (c₀ / 2 - (c₀ / 4) * (n : ℝ)) := by
          gcongr

/-- **Generalized logarithmic-threshold FAS ratio asymptotics**: for any `ε > 0`, constant `C`
satisfying `1 < C * (ε ^ 2 / (4 * (1 + (1 + ε) ^ 2)))`, and arc-probability sequence
`p : ℕ → unitInterval` eventually bounded below by `C * Real.log (n : ℝ) / (n : ℝ)`, the
probability of `fasRatioEvent n (1 + ε)` under `binomialRandomMeasure (Fin n) (p n)` tends to `0`
as `n → ∞`. -/
theorem tendsto_measureReal_fasRatioEvent_zero_of_log_threshold_ge {ε C : ℝ} (hε : 0 < ε)
    (hC : 1 < C * (ε ^ 2 / (4 * (1 + (1 + ε) ^ 2))))
    {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in Filter.atTop, C * Real.log (n : ℝ) / (n : ℝ) ≤ (p n : ℝ)) :
    Filter.Tendsto
      (fun n : ℕ ↦ (binomialRandomMeasure (Fin n) (p n)).real (fasRatioEvent n (1 + ε)))
      Filter.atTop (nhds 0) := by
  set α : ℝ := C * (ε ^ 2 / (4 * (1 + (1 + ε) ^ 2)))
  set c₀ : ℝ := (1 / 4 : ℝ) * (ε / (2 + ε)) ^ 2
  have hc₀_pos : 0 < c₀ := by positivity
  have h_b1_tendsto :
      Filter.Tendsto (fun n : ℕ ↦ Real.exp (((1 - α) * (n : ℝ) + α) * Real.log (n : ℝ)))
        Filter.atTop (nhds 0) := by
    have hlin :
        Filter.Tendsto (fun n : ℕ ↦ (1 - α) * (n : ℝ) + α) Filter.atTop Filter.atBot :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (sub_neg.mpr hC)).atBot_add
        tendsto_const_nhds
    have hlog : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact Real.tendsto_exp_atBot.comp (hlin.atBot_mul_atTop₀ hlog)
  have h_b2_tendsto :
      Filter.Tendsto (fun n : ℕ ↦ 2 * Real.exp (c₀ / 2 - (c₀ / 4) * (n : ℝ)))
        Filter.atTop (nhds 0) := by
    have hlin :
        Filter.Tendsto (fun n : ℕ ↦ c₀ / 2 - (c₀ / 4) * (n : ℝ)) Filter.atTop Filter.atBot := by
      have hmul :
          Filter.Tendsto (fun n : ℕ ↦ (-(c₀ / 4)) * (n : ℝ)) Filter.atTop Filter.atBot :=
        tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr (by positivity))
      simpa [sub_eq_add_neg] using
        (tendsto_const_nhds (x := c₀ / 2) (f := Filter.atTop)).add_atBot hmul
    simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul 2
  have h_sum_tendsto :
      Filter.Tendsto
        (fun n : ℕ ↦ Real.exp (((1 - α) * (n : ℝ) + α) * Real.log (n : ℝ)) +
          2 * Real.exp (c₀ / 2 - (c₀ / 4) * (n : ℝ)))
        Filter.atTop (nhds 0) := by
    simpa using h_b1_tendsto.add h_b2_tendsto
  have hlog_ev : ∀ᶠ n : ℕ in Filter.atTop, Real.log (n : ℝ) / (n : ℝ) ≤ c₀ / 4 :=
    tendsto_log_div_nat_atTop.eventually (ge_mem_nhds (by positivity))
  have h_ev_le :
      ∀ᶠ n : ℕ in Filter.atTop,
        (binomialRandomMeasure (Fin n) (p n)).real (fasRatioEvent n (1 + ε)) ≤
          Real.exp (((1 - α) * (n : ℝ) + α) * Real.log (n : ℝ)) +
            2 * Real.exp (c₀ / 2 - (c₀ / 4) * (n : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop (4 : ℕ), hp, hlog_ev] with n hn4 hpn hlogn
    have hb1_nn : 0 ≤ Real.exp (((1 - α) * (n : ℝ) + α) * Real.log (n : ℝ)) :=
      (Real.exp_pos _).le
    have hb2_nn : 0 ≤ 2 * Real.exp (c₀ / 2 - (c₀ / 4) * (n : ℝ)) := by positivity
    by_cases hp_half : (p n : ℝ) ≤ 1 / 2
    · exact (measureReal_fasRatioEvent_le_exp_log_of_le_half hε (by omega)
        hpn hp_half).trans (le_add_of_nonneg_right hb2_nn)
    · push Not at hp_half
      rcases (p n).2.2.eq_or_lt with hp1 | hp1
      · have hp_eq1 : p n = 1 := Subtype.ext hp1
        rw [hp_eq1, measureReal_fasRatioEvent_one_eq_zero (by omega) (by linarith)]
        exact add_nonneg hb1_nn hb2_nn
      · exact (measureReal_fasRatioEvent_le_hoeffding_of_half_lt hε hp_half hp1 hn4 hlogn).trans
          (le_add_of_nonneg_left hb1_nn)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_sum_tendsto
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) h_ev_le

/-- **Logarithmic-threshold FAS ratio asymptotics**: for any `ε > 0`, constant `C` satisfying
`1 < C * (ε ^ 2 / (4 * (1 + (1 + ε) ^ 2)))`, and arc-probability sequence `p : ℕ → unitInterval`
eventually equal to `C * Real.log (n : ℝ) / (n : ℝ)`, the probability of `fasRatioEvent n (1 + ε)`
under `binomialRandomMeasure (Fin n) (p n)` tends to `0` as `n → ∞`. -/
theorem tendsto_measureReal_fasRatioEvent_zero_of_log_threshold {ε C : ℝ} (hε : 0 < ε)
    (hC : 1 < C * (ε ^ 2 / (4 * (1 + (1 + ε) ^ 2))))
    {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) = C * Real.log (n : ℝ) / (n : ℝ)) :
    Filter.Tendsto
      (fun n : ℕ ↦ (binomialRandomMeasure (Fin n) (p n)).real (fasRatioEvent n (1 + ε)))
      Filter.atTop (nhds 0) :=
  tendsto_measureReal_fasRatioEvent_zero_of_log_threshold_ge hε hC (hp.mono fun _ h ↦ h.ge)

end LogarithmicThresholdAsymptotics

end Papers.arxiv_2401_04187
