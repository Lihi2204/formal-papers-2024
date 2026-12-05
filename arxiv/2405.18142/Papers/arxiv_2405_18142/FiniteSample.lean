module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Micheli, Anastasios Tsiamis, John
   Lygeros, "Data-Driven Distributionally Robust System Level Synthesis", arXiv:2405.18142 (v1),
   https://arxiv.org/abs/2405.18142. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18142.DistributionShift
public import PaperLib.MeasureTheory.OptimalTransport.FournierGuillin.Calibration
public import PaperLib.MeasureTheory.OptimalTransport.FournierGuillin.Rate

import PaperLib.MeasureTheory.OptimalTransport.FournierGuillin.ShellConcentration
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finite-Sample Wasserstein Concentration and Guarantees (`arXiv:2405.18142v1`, Section III)

This module formalizes the finite-sample concentration rate and out-of-sample probabilistic
guarantees in the second half of Section III of Micheli, Tsiamis, and Lygeros
(`arXiv:2405.18142v1`):

- **Assumption 2 (`lightTailMoment`)**: stretched-exponential moment
  $\mathscr{E}_{a, b} = \mathbb{E}[\exp(b \|\mathbf{w}\|_1^a)] < \infty$, implying finite first
  moment (`hasFiniteMoment_one_of_lightTail`) and `MemLp id 1` for the closed-loop law.
- **Lemma 3 (`fournier_guillin_disturbance_rate`)**: non-asymptotic
  Fournier–Guillin empirical 1-Wasserstein concentration rate for $n T > 2$ under Assumption 2,
  derived under standard Lean axioms from `MeasureTheory.exists_fournierGuillin_concentration`.
- **Confidence radius (`kappaConfidence` vs `literalKappaConfidence`)**:
  1. `not_finiteSample_guarantees_of_literalKappaConfidence` and
     `literalKappaConfidence_hypotheses_nonempty`: public counterexample and joint non-vacuity
     witness refuting Theorem 2 under the literal threshold typo
     $N \ge \frac{\log(c_1 / \eta)}{c_2 N}$ in Equation (17)
     (`sections/SLS_distribution_shift.tex`, lines 102–103).
  2. **Theorem 2 (`finiteSample_guarantees`)**: sharp repair
     with threshold $N \ge \frac{\log(c_1 / \eta)}{c_2}$ (matching
     `MeasureTheory.fournierGuillinCalibrationRadius`), proving high-probability ambiguity-ball
     containment, expected-cost upper bounding, and closed-loop $\mathrm{CVaR}_{1-\beta}$
     feasibility (both for fixed policies and for arbitrary data-dependent selectors).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_18142

open Filter MeasureTheory ProbabilityTheory Matrix Set
open scoped ENNReal NNReal Topology

/-! ### 1. Light-tail moments, finite first moments, and Kantorovich–Rubinstein helper -/

/-- Light-tail moment $\mathscr{E}_{a, b} = \mathbb{E}[\exp(b \|\mathbf{w}\|_1^a)]$ from
Assumption 2 (`\label{Ass:Light_Tail}`, `sections/SLS_fomulation.tex`, line 242). -/
def lightTailMoment {T n : ℕ} (a b : ℝ)
    (P_bw : Measure (L1Space (StateIdx T n))) : ℝ :=
  ∫ w, Real.exp (b * ‖w‖ ^ a) ∂P_bw

/-- Definitional unfolding of `lightTailMoment`. -/
theorem lightTailMoment_def {T n : ℕ} (a b : ℝ)
    (P_bw : Measure (L1Space (StateIdx T n))) :
    lightTailMoment a b P_bw = ∫ w, Real.exp (b * ‖w‖ ^ a) ∂P_bw := by
  rfl

/-- Under Assumption 2 ($a > 1$, $b > 0$, integrable $\exp(b \|\mathbf{w}\|_1^a)$), the stacked
disturbance law has finite first moment (`TauCeti.HasFiniteMoment 1`). -/
theorem hasFiniteMoment_one_of_lightTail {T n : ℕ} {a b : ℝ}
    (ha : 1 < a) (hb : 0 < b)
    {P_bw : Measure (L1Space (StateIdx T n))} [IsProbabilityMeasure P_bw]
    (hInt : Integrable (fun w ↦ Real.exp (b * ‖w‖ ^ a)) P_bw) :
    TauCeti.HasFiniteMoment 1 P_bw := by
  have hnorm_int : Integrable (fun w : L1Space (StateIdx T n) ↦ ‖w‖) P_bw := by
    have hbound : Integrable (fun w : L1Space (StateIdx T n) ↦
        1 + b⁻¹ * Real.exp (b * ‖w‖ ^ a)) P_bw :=
      (integrable_const 1).add (hInt.const_mul b⁻¹)
    refine hbound.mono continuous_norm.measurable.aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
    have hpos : 0 ≤ 1 + b⁻¹ * Real.exp (b * ‖w‖ ^ a) :=
      add_nonneg zero_le_one (mul_nonneg (inv_nonneg.mpr hb.le) (Real.exp_pos _).le)
    rw [Real.norm_of_nonneg (norm_nonneg w), Real.norm_of_nonneg hpos]
    by_cases hw1 : ‖w‖ ≤ 1
    · linarith [mul_nonneg (inv_nonneg.mpr hb.le) (Real.exp_pos (b * ‖w‖ ^ a)).le]
    · have hw1' : 1 < ‖w‖ := lt_of_not_ge hw1
      have hrpow : ‖w‖ ≤ ‖w‖ ^ a := by
        simpa using Real.rpow_le_rpow_of_exponent_le hw1'.le ha.le
      have hexp : b * ‖w‖ ^ a ≤ Real.exp (b * ‖w‖ ^ a) :=
        (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
      have hmul : b * ‖w‖ ≤ Real.exp (b * ‖w‖ ^ a) :=
        (mul_le_mul_of_nonneg_left hrpow hb.le).trans hexp
      have hdiv : ‖w‖ ≤ b⁻¹ * Real.exp (b * ‖w‖ ^ a) := by
        have := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hb.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul] at this
      linarith
  rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top one_ne_zero ENNReal.one_ne_top 0]
  simp only [ENNReal.toReal_one, ENNReal.rpow_one]
  have heq : (∫⁻ y : L1Space (StateIdx T n), edist 0 y ∂P_bw) =
      ∫⁻ y : L1Space (StateIdx T n), ‖‖y‖‖ₑ ∂P_bw := by
    refine lintegral_congr fun y ↦ ?_
    rw [edist_zero_left, eNorm_norm, ← eNorm_eq_nnNorm]
  rw [heq]
  exact ne_of_lt hnorm_int.2

/-- Equivalence between `MemLp id 1 Q` and `TauCeti.HasFiniteMoment 1 Q` on `L1Space ι`. -/
theorem memLp_id_one_iff_hasFiniteMoment {ι : Type*} [Fintype ι]
    (Q : Measure (L1Space ι)) [IsProbabilityMeasure Q] :
    MemLp id 1 Q ↔ TauCeti.HasFiniteMoment 1 Q := by
  rw [memLp_one_iff_integrable,
    TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top one_ne_zero ENNReal.one_ne_top 0]
  simp only [ENNReal.toReal_one, ENNReal.rpow_one]
  have heq : (∫⁻ y : L1Space ι, edist 0 y ∂Q) = ∫⁻ y : L1Space ι, ‖(id : L1Space ι → _) y‖ₑ ∂Q :=
    lintegral_congr fun y ↦ by rw [edist_zero_left, id_eq, ← eNorm_eq_nnNorm]
  rw [heq]
  exact ⟨fun h ↦ ne_of_lt h.2,
    fun h ↦ ⟨measurable_id.aestronglyMeasurable, lt_top_iff_ne_top.mpr h⟩⟩

/-- Scaled Kantorovich–Rubinstein inequality: if `f` is `L`-Lipschitz (`0 ≤ L`) and `Q` lies in
`wassersteinBall P ε` (`0 ≤ ε`) with `TauCeti.HasFiniteMoment 1 P`, then `f` is `P`- and
`Q`-integrable and `∫ y, f y ∂Q ≤ ∫ y, f y ∂P + L * ε`. -/
theorem integral_le_add_mul_of_mem_wassersteinBall {T n m : ℕ}
    {P Q : Measure (L1Space (TrajIdx T n m))} [IsProbabilityMeasure P]
    (hMomP : TauCeti.HasFiniteMoment 1 P)
    {ε : ℝ} (hε : 0 ≤ ε) (hQ : Q ∈ wassersteinBall P ε)
    {f : L1Space (TrajIdx T n m) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : LipschitzWith ⟨L, hL⟩ f) :
    Integrable f Q ∧ ∫ y, f y ∂Q ≤ ∫ y, f y ∂P + L * ε := by
  rw [mem_wassersteinBall_iff] at hQ
  rcases hQ with ⟨hProbQ, hMemQ, hWQ⟩
  have hMomQ : TauCeti.HasFiniteMoment 1 Q :=
    (memLp_id_one_iff_hasFiniteMoment Q).mp hMemQ
  have hintP : Integrable f P := hMomP.integrable_of_lipschitzWith hf
  have hintQ : Integrable f Q := hMomQ.integrable_of_lipschitzWith hf
  refine ⟨hintQ, ?_⟩
  by_cases hL0 : L = 0
  · have hconst : ∀ y, f y = f 0 := by
      intro y
      have hd : dist (f y) (f 0) ≤ L * dist y 0 := hf.dist_le_mul y 0
      rw [hL0, zero_mul] at hd
      exact dist_le_zero.mp hd
    have heqQ : ∫ y, f y ∂Q = f 0 := by simp [hconst]
    have heqP : ∫ y, f y ∂P = f 0 := by simp [hconst]
    rw [heqQ, heqP, hL0, zero_mul, add_zero]
  · have hL_pos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
    let g : L1Space (TrajIdx T n m) → ℝ := fun y ↦ L⁻¹ * f y
    have hg_lip : LipschitzWith 1 g := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      simp only [NNReal.coe_one, one_mul, g, Real.dist_eq, ← mul_sub, abs_mul,
        abs_of_pos (inv_pos.mpr hL_pos)]
      have hd : dist (f x) (f y) ≤ L * dist x y := hf.dist_le_mul x y
      rw [Real.dist_eq] at hd
      have hmul := mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hL)
      rwa [← mul_assoc, inv_mul_cancel₀ hL0, one_mul] at hmul
    have hkr := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hg_lip
      (hintQ.const_mul L⁻¹) (hintP.const_mul L⁻¹)
    rw [TauCeti.wassersteinEDist_comm measurable_edist 1] at hkr
    have hle_eps : ENNReal.ofReal (∫ x, g x ∂Q - ∫ x, g x ∂P) ≤ ENNReal.ofReal ε :=
      hkr.trans hWQ
    have hreal : ∫ x, g x ∂Q - ∫ x, g x ∂P ≤ ε :=
      (ENNReal.ofReal_le_ofReal_iff hε).mp hle_eps
    simp only [g, integral_const_mul] at hreal
    have hmul := mul_le_mul_of_nonneg_left hreal hL
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hL0, one_mul,
      ← mul_assoc, mul_inv_cancel₀ hL0, one_mul] at hmul
    linarith

/-! ### 2. Lemma 3 (Fournier–Guillin empirical disturbance concentration rate) -/

/-- Exact equality between the 1-Wasserstein distance of the lifted disturbance laws on
`StateIdx T n` and the process-disturbance laws on `NoiseIdx T n`. -/
theorem wassersteinEDist_trueEmpirical_lifted_eq {N T n : ℕ} [NeZero N]
    (x₀ : Fin n → ℝ) (w_sample : Fin N → L1Space (NoiseIdx T n))
    (P_w : Measure (L1Space (NoiseIdx T n))) :
    TauCeti.wassersteinEDist 1
      (trueEmpiricalDisturbanceLaw
        (fun i ↦ stackDisturbance x₀ (fun k j ↦ (WithLp.ofLp (w_sample i) : _ → ℝ) (k, j))))
      (liftedDisturbanceLaw x₀ P_w) =
    TauCeti.wassersteinEDist 1
      (TauCeti.Probability.empiricalMeasureOfFintype w_sample : Measure (L1Space (NoiseIdx T n)))
      P_w := by
  have hiso := isometry_prependInitL1 (T := T) x₀
  have hmemb : MeasurableEmbedding (prependInitL1 (T := T) x₀) :=
    hiso.isClosedEmbedding.measurableEmbedding
  have hemp_map :
      trueEmpiricalDisturbanceLaw
        (fun i ↦ stackDisturbance x₀ (fun k j ↦ (WithLp.ofLp (w_sample i) : _ → ℝ) (k, j))) =
      (TauCeti.Probability.empiricalMeasureOfFintype w_sample :
        Measure (L1Space (NoiseIdx T n))).map (prependInitL1 x₀) := by
    ext s hs
    rw [trueEmpiricalDisturbanceLaw_def,
      Measure.map_apply hiso.continuous.measurable hs,
      TauCeti.Probability.empiricalMeasureOfFintype_apply hs,
      TauCeti.Probability.empiricalMeasureOfFintype_apply (hiso.continuous.measurable hs)]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heq : prependInitL1 x₀ (w_sample i) =
        toL1 (stackDisturbance x₀ (fun k j ↦ (WithLp.ofLp (w_sample i) : _ → ℝ) (k, j))) :=
      prependInitL1_def x₀ (w_sample i)
    by_cases hmem : w_sample i ∈ prependInitL1 x₀ ⁻¹' s
    · have hmem' :
          toL1 (stackDisturbance x₀ (fun k j ↦ (WithLp.ofLp (w_sample i) : _ → ℝ) (k, j))) ∈ s := by
        rwa [Set.mem_preimage, heq] at hmem
      simp [hmem, hmem']
    · have hmem' :
          toL1 (stackDisturbance x₀ (fun k j ↦ (WithLp.ofLp (w_sample i) : _ → ℝ) (k, j))) ∉ s := by
        rwa [Set.mem_preimage, heq] at hmem
      simp [hmem, hmem']
  rw [hemp_map, liftedDisturbanceLaw_def, TauCeti.wassersteinEDist_map_eq hmemb hiso]

private lemma finrank_l1Space_noiseIdx (T n : ℕ) :
    Module.finrank ℝ (L1Space (NoiseIdx T n)) = n * T := by
  have heq := LinearEquiv.finrank_eq
    (WithLp.linearEquiv 1 ℝ (NoiseIdx T n → ℝ))
  rw [heq, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]

private lemma tendsto_fournierGuillinTailBound_left {c₁ c₂ : ℝ} (d : ℕ) (a : ℝ) (N : ℕ)
    {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun m : ℕ ↦
        MeasureTheory.fournierGuillinTailBound c₁ c₂ d a N
          (κ * (1 - 1 / ((m : ℝ) + 2))))
      atTop (𝓝 (MeasureTheory.fournierGuillinTailBound c₁ c₂ d a N κ)) := by
  have harg : Tendsto (fun m : ℕ ↦ κ * (1 - 1 / ((m : ℝ) + 2))) atTop (𝓝 κ) := by
    have hinv : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hmul := (tendsto_const_nhds (x := κ)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv)
    simpa using hmul
  by_cases hκ1 : κ ≤ 1
  · have hev : (fun m : ℕ ↦
        MeasureTheory.fournierGuillinTailBound c₁ c₂ d a N
          (κ * (1 - 1 / ((m : ℝ) + 2)))) =ᶠ[atTop]
        fun m : ℕ ↦ c₁ * Real.exp (-c₂ * (N : ℝ) *
          (κ * (1 - 1 / ((m : ℝ) + 2))) ^ max d 2) := by
      refine Filter.Eventually.of_forall fun m ↦ ?_
      have hle1 : κ * (1 - 1 / ((m : ℝ) + 2)) ≤ 1 := by
        have hlt1 : 1 - 1 / ((m : ℝ) + 2) ≤ 1 := sub_le_self _ (by positivity)
        exact (mul_le_of_le_one_right hκ.le hlt1).trans hκ1
      exact MeasureTheory.fournierGuillinTailBound_of_le_one hle1
    rw [tendsto_congr' hev, MeasureTheory.fournierGuillinTailBound_of_le_one hκ1]
    exact tendsto_const_nhds.mul
      (Real.continuous_exp.tendsto _ |>.comp
        ((tendsto_const_nhds.mul (harg.pow (max d 2)))))
  · have hκ1' : 1 < κ := lt_of_not_ge hκ1
    have hev : (fun m : ℕ ↦
        MeasureTheory.fournierGuillinTailBound c₁ c₂ d a N
          (κ * (1 - 1 / ((m : ℝ) + 2)))) =ᶠ[atTop]
        fun m : ℕ ↦ c₁ * Real.exp (-c₂ * (N : ℝ) *
          (κ * (1 - 1 / ((m : ℝ) + 2))) ^ a) := by
      filter_upwards [harg.eventually (lt_mem_nhds hκ1')] with m hm
      exact MeasureTheory.fournierGuillinTailBound_of_one_lt hm
    rw [tendsto_congr' hev, MeasureTheory.fournierGuillinTailBound_of_one_lt hκ1']
    refine tendsto_const_nhds.mul (Real.continuous_exp.tendsto _ |>.comp ?_)
    exact tendsto_const_nhds.mul (harg.rpow tendsto_const_nhds (Or.inl hκ.ne'))

/-- **Lemma 3 (`\label{Lemma:fournier}`, Fournier–Guillin Theorem 2,
`sections/SLS_distribution_shift.tex`, lines 81–90)**: for $n T > 2$, $a > 1$, $b > 0$, and moment
bound $\mathscr{E}_{a,b}$, there exist constants $c_1 > 1$ and $c_2 > 0$ depending only on
$(n, T, a, b, \mathscr{E}_{a,b})$ such that for every process-disturbance law $P_w$ and initial
state $x_0$ satisfying Assumption 2 with
$\mathbb{E}[\exp(b \|\mathbf{w}\|_1^a)] \le \mathscr{E}_{a,b}$, every sample size $N \ge 1$, and
every $\kappa > 0$,
$$\mathbb{P}^N\bigl\{d_W(\bar{\mathbb{P}}_{\mathbf{w}}, \mathbb{P}_{\mathbf{w}}) \ge \kappa\bigr\}
\le \begin{cases}
  c_1 \exp(-c_2 N \kappa^{n T}) & \text{if } \kappa \le 1, \\
  c_1 \exp(-c_2 N \kappa^a) & \text{if } \kappa > 1.
\end{cases}$$ -/
theorem fournier_guillin_disturbance_rate {T n : ℕ} (hdim : 2 < n * T)
    {a b E_ab : ℝ} (ha : 1 < a) (hb : 0 < b) :
    ∃ c₁ c₂ : ℝ, 1 < c₁ ∧ 0 < c₂ ∧
      ∀ (x₀ : Fin n → ℝ) (P_w : Measure (L1Space (NoiseIdx T n))) [IsProbabilityMeasure P_w],
        Integrable (fun w ↦ Real.exp (b * ‖w‖ ^ a)) (liftedDisturbanceLaw x₀ P_w) →
        lightTailMoment a b (liftedDisturbanceLaw x₀ P_w) ≤ E_ab →
        ∀ (N : ℕ) [NeZero N] {κ : ℝ}, 0 < κ →
          (Measure.pi fun _ : Fin N ↦ P_w).real
            {ω | κ ≤ wassersteinDist1
              (trueEmpiricalDisturbanceLaw (fun i ↦
                stackDisturbance x₀ (fun k j ↦ (WithLp.ofLp (ω i) : _ → ℝ) (k, j))))
              (liftedDisturbanceLaw x₀ P_w)} ≤
            if κ ≤ 1 then c₁ * Real.exp (-c₂ * (N : ℝ) * κ ^ (n * T))
            else c₁ * Real.exp (-c₂ * (N : ℝ) * κ ^ a) := by
  let E := L1Space (NoiseIdx T n)
  have hfinrank : Module.finrank ℝ E = n * T := finrank_l1Space_noiseIdx T n
  have hp_ne : Module.finrank ℝ E ≠ 2 := by omega
  let A_bound : ℝ := max E_ab 1
  have hA1 : 1 ≤ A_bound := le_max_right E_ab 1
  obtain ⟨c₁, q, hc₁, hq, hfg⟩ :=
    MeasureTheory.exists_fournierGuillin_concentration (E := E) hp_ne ha hA1
  let s : ℝ := b ^ (1 / a)
  have ha_pos : 0 < a := zero_lt_one.trans ha
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hb (1 / a)
  have hsa : s ^ a = b := by
    dsimp only [s]
    rw [← Real.rpow_mul hb.le, one_div_mul_cancel ha_pos.ne', Real.rpow_one]
  let d : ℕ := n * T
  have hmax_d : max d 2 = d := max_eq_left (by omega)
  let mFactor : ℝ := min (min 1 b) (min (s ^ d) (s ^ d * b))
  have hmFactor_pos : 0 < mFactor := by
    dsimp only [mFactor]
    refine lt_min (lt_min zero_lt_one hb) (lt_min (pow_pos hs_pos d) ?_)
    exact mul_pos (pow_pos hs_pos d) hb
  let c₂ : ℝ := q * mFactor
  have hc₂_pos : 0 < c₂ := mul_pos hq hmFactor_pos
  have hc₂_le_q : c₂ ≤ q :=
    mul_le_of_le_one_right hq.le ((min_le_left _ _).trans (min_le_left 1 b))
  have hc₂_le_qb : c₂ ≤ q * b :=
    mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_right 1 b)) hq.le
  have hc₂_le_qsd : c₂ ≤ q * s ^ d :=
    mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hq.le
  have hc₂_le_qsdb : c₂ ≤ q * (s ^ d * b) :=
    mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hq.le
  refine ⟨c₁, c₂, hc₁, hc₂_pos, fun x₀ P_w _ hInt hMomB N _ {κ} hκ ↦ ?_⟩
  let scaleMap : E →L[ℝ] E := s • ContinuousLinearMap.id ℝ E
  have hscale_meas : Measurable scaleMap := scaleMap.continuous.measurable
  let P_s : Measure E := P_w.map scaleMap
  have : IsProbabilityMeasure P_s :=
    ⟨by rw [Measure.map_apply hscale_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hnorm_le_lift : ∀ w : E, ‖scaleMap w‖ ^ a ≤ b * ‖prependInitL1 x₀ w‖ ^ a := by
    intro w
    have hsw : ‖scaleMap w‖ = s * ‖w‖ := by
      simp [scaleMap, norm_smul, Real.norm_of_nonneg hs_pos.le]
    rw [hsw, Real.mul_rpow hs_pos.le (norm_nonneg w), hsa]
    have hw_le : ‖w‖ ≤ ‖prependInitL1 x₀ w‖ := by
      rw [PiLp.norm_eq_of_L1, norm_toL1_eq_sum]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_succ, prependInitL1_def,
        stackDisturbance_zero, stackDisturbance_succ, Real.norm_eq_abs]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg w) hw_le ha_pos.le) hb.le
  have hInt_map :
      Integrable (fun w ↦ Real.exp (b * ‖w‖ ^ a)) (P_w.map (prependInitL1 x₀)) := by
    rwa [← liftedDisturbanceLaw_def]
  have hInt_lift_pull :
      Integrable (fun w : E ↦ Real.exp (b * ‖prependInitL1 x₀ w‖ ^ a)) P_w :=
    (integrable_map_measure
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_norm.rpow_const fun _ ↦ Or.inr ha_pos.le))).aestronglyMeasurable
      (isometry_prependInitL1 x₀).continuous.aemeasurable).mp hInt_map
  have hInt_s_pull : Integrable (fun w : E ↦ Real.exp (‖scaleMap w‖ ^ a)) P_w := by
    refine hInt_lift_pull.mono
      (Real.continuous_exp.comp ((continuous_norm.comp scaleMap.continuous).rpow_const
        fun _ ↦ Or.inr ha_pos.le)).aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (hnorm_le_lift w)
  have hInt_Ps : Integrable (fun z : E ↦ Real.exp (‖z‖ ^ a)) P_s :=
    (integrable_map_measure
      (Real.continuous_exp.comp (continuous_norm.rpow_const
        fun _ ↦ Or.inr ha_pos.le)).aestronglyMeasurable
      hscale_meas.aemeasurable).mpr hInt_s_pull
  have hMom_Ps : ∫ z : E, Real.exp (‖z‖ ^ a) ∂P_s ≤ A_bound := by
    rw [integral_map hscale_meas.aemeasurable hInt_Ps.aestronglyMeasurable]
    have hle1 : ∫ w : E, Real.exp (‖scaleMap w‖ ^ a) ∂P_w ≤
        ∫ w : E, Real.exp (b * ‖prependInitL1 x₀ w‖ ^ a) ∂P_w :=
      integral_mono hInt_s_pull hInt_lift_pull fun w ↦ Real.exp_le_exp.mpr (hnorm_le_lift w)
    have hle2 : ∫ w : E, Real.exp (b * ‖prependInitL1 x₀ w‖ ^ a) ∂P_w =
        lightTailMoment a b (liftedDisturbanceLaw x₀ P_w) := by
      rw [lightTailMoment_def, liftedDisturbanceLaw_def,
        integral_map (isometry_prependInitL1 x₀).continuous.aemeasurable
          hInt_map.aestronglyMeasurable]
    exact (hle1.trans_eq hle2).trans (hMomB.trans (le_max_left E_ab 1))
  have hstrict_bound : ∀ {ε : ℝ}, 0 < ε →
      (Measure.pi fun _ : Fin N ↦ P_w).real
        {ω | ε < wassersteinDist1
          (trueEmpiricalDisturbanceLaw (fun i ↦
            stackDisturbance x₀ (fun k j ↦ (WithLp.ofLp (ω i) : _ → ℝ) (k, j))))
          (liftedDisturbanceLaw x₀ P_w)} ≤
        MeasureTheory.fournierGuillinTailBound c₁ c₂ d a N ε := by
    intro ε hε
    have hsε : 0 < s * ε := mul_pos hs_pos hε
    have hfg_step := (hfg P_s hInt_Ps hMom_Ps (K := N) hsε).1
    rw [hfinrank] at hfg_step
    let Φ_scale : (Fin N → E) → (Fin N → E) := fun ω i ↦ scaleMap (ω i)
    have hΦ_meas : Measurable Φ_scale :=
      Measurable.of_eval fun i ↦ hscale_meas.comp (measurable_pi_apply i)
    have hpi_map : (Measure.pi fun _ : Fin N ↦ P_w).map Φ_scale =
        Measure.pi fun _ : Fin N ↦ P_s :=
      Measure.pi_map_pi (fun _ : Fin N ↦ hscale_meas.aemeasurable)
    let S_ev : Set (Fin N → E) :=
      {ω' | ENNReal.ofReal (s * ε) <
        TauCeti.wassersteinEDist 1 P_s (TauCeti.Probability.empiricalMeasureOfFintype ω')}
    have hMom_Ps1 : TauCeti.HasFiniteMoment 1 P_s := by
      rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top one_ne_zero ENNReal.one_ne_top 0]
      simp only [ENNReal.toReal_one, ENNReal.rpow_one]
      have hnorm_Ps : Integrable (fun z : E ↦ ‖z‖) P_s := by
        have hdom : Integrable (fun z : E ↦ 1 + Real.exp (‖z‖ ^ a)) P_s :=
          (integrable_const (1 : ℝ)).add hInt_Ps
        refine hdom.mono
          continuous_norm.measurable.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
        rw [Real.norm_of_nonneg (norm_nonneg z),
          Real.norm_of_nonneg (add_nonneg zero_le_one (Real.exp_pos _).le)]
        by_cases hz1 : ‖z‖ ≤ 1
        · linarith [Real.exp_pos (‖z‖ ^ a)]
        · have hz1' : 1 < ‖z‖ := lt_of_not_ge hz1
          have hrpow : ‖z‖ ≤ ‖z‖ ^ a := by
            simpa using Real.rpow_le_rpow_of_exponent_le hz1'.le ha.le
          linarith [hrpow, Real.add_one_le_exp (‖z‖ ^ a)]
      have heq_ed : (∫⁻ y : E, edist 0 y ∂P_s) = ∫⁻ y : E, ‖‖y‖‖ₑ ∂P_s :=
        lintegral_congr fun y ↦ by rw [edist_zero_left, eNorm_norm, ← eNorm_eq_nnNorm]
      rw [heq_ed]
      exact ne_of_lt hnorm_Ps.2
    have hS_meas : MeasurableSet S_ev := by
      have hle_meas : MeasurableSet
          {ω' : Fin N → E |
            TauCeti.wassersteinEDist 1 P_s
              (TauCeti.Probability.empiricalMeasureOfFintype ω') ≤
              ENNReal.ofReal (s * ε)} :=
        MeasureTheory.measurableSet_wassersteinEDist_empirical_le hMom_Ps1 hsε.le
      convert hle_meas.compl using 1
      ext ω'
      simp [S_ev]
    have hsub_pre :
        {ω : Fin N → E | ε < wassersteinDist1
          (trueEmpiricalDisturbanceLaw (fun i ↦
            stackDisturbance x₀ (fun k j ↦ (WithLp.ofLp (ω i) : _ → ℝ) (k, j))))
          (liftedDisturbanceLaw x₀ P_w)} ⊆ Φ_scale ⁻¹' S_ev := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, S_ev] at hω ⊢
      rw [wassersteinDist1_def, wassersteinEDist_trueEmpirical_lifted_eq] at hω
      let invMap : E →L[ℝ] E := s⁻¹ • ContinuousLinearMap.id ℝ E
      have hLip_inv : LipschitzWith (⟨s⁻¹, inv_nonneg.mpr hs_pos.le⟩ : ℝ≥0) invMap := by
        refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
        change dist (s⁻¹ • x) (s⁻¹ • y) ≤ s⁻¹ * dist x y
        rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
      have hemp_eq :
          (TauCeti.Probability.empiricalMeasureOfFintype (Φ_scale ω) : Measure E) =
            (TauCeti.Probability.empiricalMeasureOfFintype ω : Measure E).map scaleMap := by
        ext u hu
        rw [Measure.map_apply hscale_meas hu,
          TauCeti.Probability.empiricalMeasureOfFintype_apply hu,
          TauCeti.Probability.empiricalMeasureOfFintype_apply (hscale_meas hu)]
        rfl
      have h1 : (TauCeti.Probability.empiricalMeasureOfFintype (Φ_scale ω) : Measure E).map
          invMap = (TauCeti.Probability.empiricalMeasureOfFintype ω : Measure E) := by
        rw [hemp_eq, Measure.map_map invMap.continuous.measurable hscale_meas]
        have hcomp : (invMap ∘ scaleMap : E → E) = id := by
          ext z
          simp [invMap, scaleMap, smul_smul, inv_mul_cancel₀ hs_pos.ne']
        rw [hcomp, Measure.map_id]
      have h2 : P_s.map invMap = P_w := by
        dsimp only [P_s]
        rw [Measure.map_map invMap.continuous.measurable hscale_meas]
        have hcomp : (invMap ∘ scaleMap : E → E) = id := by
          ext z
          simp [invMap, scaleMap, smul_smul, inv_mul_cancel₀ hs_pos.ne']
        rw [hcomp, Measure.map_id]
      have hpush := TauCeti.wassersteinEDist_map_le_mul (p := 1) measurable_edist
        invMap.continuous.measurable hLip_inv P_s
        (TauCeti.Probability.empiricalMeasureOfFintype (Φ_scale ω) : Measure E)
      rw [h2, h1, TauCeti.wassersteinEDist_comm measurable_edist 1 P_w] at hpush
      have hs_ne_top : TauCeti.wassersteinEDist 1 P_s
          (TauCeti.Probability.empiricalMeasureOfFintype (Φ_scale ω) : Measure E) ≠ ⊤ :=
        (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
          measurable_edist hMom_Ps1).mp (hasFiniteMoment_empirical (Φ_scale ω))
      have hpush_real := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.coe_ne_top hs_ne_top) hpush
      rw [ENNReal.toReal_mul] at hpush_real
      change _ ≤ s⁻¹ * _ at hpush_real
      have hlt_real : s * ε < (TauCeti.wassersteinEDist 1 P_s
          (TauCeti.Probability.empiricalMeasureOfFintype (Φ_scale ω) : Measure E)).toReal := by
        have hmul := mul_lt_mul_of_pos_left (hω.trans_le hpush_real) hs_pos
        rwa [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul] at hmul
      exact (ENNReal.ofReal_lt_iff_lt_toReal hsε.le hs_ne_top).mpr hlt_real
    have hprob_le :
        (Measure.pi fun _ : Fin N ↦ P_w).real
          {ω | ε < wassersteinDist1
            (trueEmpiricalDisturbanceLaw (fun i ↦
              stackDisturbance x₀ (fun k j ↦ (WithLp.ofLp (ω i) : _ → ℝ) (k, j))))
            (liftedDisturbanceLaw x₀ P_w)} ≤
          MeasureTheory.fournierGuillinTailBound c₁ q d a N (s * ε) := by
      calc
        (Measure.pi fun _ : Fin N ↦ P_w).real _
            ≤ (Measure.pi fun _ : Fin N ↦ P_w).real (Φ_scale ⁻¹' S_ev) :=
              ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub_pre)
        _ = ((Measure.pi fun _ : Fin N ↦ P_w).map Φ_scale).real S_ev := by
              simp [Measure.real, Measure.map_apply hΦ_meas hS_meas]
        _ = (Measure.pi fun _ : Fin N ↦ P_s).real S_ev := by rw [hpi_map]
        _ ≤ MeasureTheory.fournierGuillinTailBound c₁ q d a N (s * ε) := hfg_step
    refine hprob_le.trans ?_
    have hexp_mono {x y : ℝ} (hxy : x ≤ y) :
        c₁ * Real.exp (-y) ≤ c₁ * Real.exp (-x) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hxy)) (by linarith)
    by_cases hε1 : ε ≤ 1
    · rw [MeasureTheory.fournierGuillinTailBound_of_le_one hε1, hmax_d]
      by_cases hsε1 : s * ε ≤ 1
      · rw [MeasureTheory.fournierGuillinTailBound_of_le_one hsε1, hmax_d]
        have h1 : c₂ * (N : ℝ) * ε ^ d ≤ q * (N : ℝ) * (s * ε) ^ d := by
          rw [mul_pow]
          have h2 : c₂ * ε ^ d ≤ q * s ^ d * ε ^ d :=
            mul_le_mul_of_nonneg_right hc₂_le_qsd (pow_nonneg hε.le d)
          nlinarith [Nat.cast_nonneg (α := ℝ) N]
        simpa [neg_mul] using hexp_mono h1
      · have hsε1' : 1 < s * ε := lt_of_not_ge hsε1
        rw [MeasureTheory.fournierGuillinTailBound_of_one_lt hsε1']
        have hpow_le : ε ^ d ≤ 1 := pow_le_one₀ hε.le hε1
        have hrpow_ge : 1 ≤ (s * ε) ^ a := Real.one_le_rpow hsε1'.le ha_pos.le
        have h1 : c₂ * (N : ℝ) * ε ^ d ≤ q * (N : ℝ) * (s * ε) ^ a := by
          have h2 : c₂ * ε ^ d ≤ q * (s * ε) ^ a :=
            (mul_le_of_le_one_right hc₂_pos.le hpow_le).trans
              (hc₂_le_q.trans (le_mul_of_one_le_right hq.le hrpow_ge))
          nlinarith [Nat.cast_nonneg (α := ℝ) N]
        simpa [neg_mul] using hexp_mono h1
    · have hε1' : 1 < ε := lt_of_not_ge hε1
      rw [MeasureTheory.fournierGuillinTailBound_of_one_lt hε1']
      by_cases hsε1 : s * ε ≤ 1
      · rw [MeasureTheory.fournierGuillinTailBound_of_le_one hsε1, hmax_d]
        have hε_le_sinv : ε ≤ s⁻¹ := by
          have := mul_le_mul_of_nonneg_left hsε1 (inv_nonneg.mpr hs_pos.le)
          rwa [← mul_assoc, inv_mul_cancel₀ hs_pos.ne', one_mul, mul_one] at this
        have hεa_le : ε ^ a ≤ b⁻¹ := by
          calc
            ε ^ a ≤ (s⁻¹) ^ a := Real.rpow_le_rpow hε.le hε_le_sinv ha_pos.le
            _ = (s ^ a)⁻¹ := Real.inv_rpow hs_pos.le a
            _ = b⁻¹ := by rw [hsa]
        have hεd_ge : 1 ≤ ε ^ d := one_le_pow₀ hε1'.le
        have h1 : c₂ * (N : ℝ) * ε ^ a ≤ q * (N : ℝ) * (s * ε) ^ d := by
          rw [mul_pow]
          have h2 : c₂ * ε ^ a ≤ q * s ^ d * ε ^ d := by
            calc
              c₂ * ε ^ a ≤ (q * (s ^ d * b)) * b⁻¹ :=
                mul_le_mul hc₂_le_qsdb hεa_le (Real.rpow_nonneg hε.le a) (by positivity)
              _ = q * s ^ d := by
                rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hb.ne', mul_one]
              _ ≤ q * s ^ d * ε ^ d :=
                le_mul_of_one_le_right (by positivity) hεd_ge
          nlinarith [Nat.cast_nonneg (α := ℝ) N]
        simpa [neg_mul] using hexp_mono h1
      · have hsε1' : 1 < s * ε := lt_of_not_ge hsε1
        rw [MeasureTheory.fournierGuillinTailBound_of_one_lt hsε1']
        have h1 : c₂ * (N : ℝ) * ε ^ a ≤ q * (N : ℝ) * (s * ε) ^ a := by
          rw [Real.mul_rpow hs_pos.le hε.le, hsa]
          have h2 : c₂ * ε ^ a ≤ q * b * ε ^ a :=
            mul_le_mul_of_nonneg_right hc₂_le_qb (Real.rpow_nonneg hε.le a)
          nlinarith [Nat.cast_nonneg (α := ℝ) N]
        simpa [neg_mul] using hexp_mono h1
  have hge_le_m : ∀ m : ℕ,
      (Measure.pi fun _ : Fin N ↦ P_w).real
        {ω | κ ≤ wassersteinDist1
          (trueEmpiricalDisturbanceLaw (fun i ↦
            stackDisturbance x₀ (fun k j ↦ (WithLp.ofLp (ω i) : _ → ℝ) (k, j))))
          (liftedDisturbanceLaw x₀ P_w)} ≤
        MeasureTheory.fournierGuillinTailBound c₁ c₂ d a N
          (κ * (1 - 1 / ((m : ℝ) + 2))) := by
    intro m
    have hm_pos : 0 < 1 - 1 / ((m : ℝ) + 2) := by
      have : 1 / ((m : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      linarith
    have hκm_pos : 0 < κ * (1 - 1 / ((m : ℝ) + 2)) := mul_pos hκ hm_pos
    have hκm_lt : κ * (1 - 1 / ((m : ℝ) + 2)) < κ :=
      mul_lt_of_lt_one_right hκ (sub_lt_self 1 (by positivity))
    refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)).trans
      (hstrict_bound hκm_pos)
    intro ω hω
    exact hκm_lt.trans_le hω
  have hlim := ge_of_tendsto' (tendsto_fournierGuillinTailBound_left d a N hκ) hge_le_m
  split_ifs with hκ1
  · rwa [MeasureTheory.fournierGuillinTailBound_of_le_one hκ1, hmax_d] at hlim
  · rwa [MeasureTheory.fournierGuillinTailBound_of_one_lt (lt_of_not_ge hκ1)] at hlim

/-! ### 3. Confidence radius, Case-1 counterexample, & Theorem 2 -/

/-- Repaired confidence radius $\kappa(\eta, N)$ (`\label{eq:kappa_confidence}`,
`sections/SLS_distribution_shift.tex`, lines 99–105, with the regime threshold repaired from
$N \ge \frac{\log(c_1/\eta)}{c_2 N}$ to $N \ge \frac{\log(c_1/\eta)}{c_2}$, matching
`MeasureTheory.fournierGuillinCalibrationRadius`). -/
def kappaConfidence (c₁ c₂ : ℝ) (n T : ℕ) (a η : ℝ) (N : ℕ) : ℝ :=
  if Real.log (c₁ / η) / c₂ ≤ (N : ℝ) then
    (Real.log (c₁ / η) / (c₂ * (N : ℝ))) ^ ((1 : ℝ) / (n * T : ℕ))
  else
    (Real.log (c₁ / η) / (c₂ * (N : ℝ))) ^ (1 / a)

/-- Definitional unfolding of `kappaConfidence`. -/
theorem kappaConfidence_def (c₁ c₂ : ℝ) (n T : ℕ) (a η : ℝ) (N : ℕ) :
    kappaConfidence c₁ c₂ n T a η N =
      if Real.log (c₁ / η) / c₂ ≤ (N : ℝ) then
        (Real.log (c₁ / η) / (c₂ * (N : ℝ))) ^ ((1 : ℝ) / (n * T : ℕ))
      else
        (Real.log (c₁ / η) / (c₂ * (N : ℝ))) ^ (1 / a) := by
  rfl

/-- For $n T \ge 2$, `kappaConfidence` coincides identically with
`MeasureTheory.fournierGuillinCalibrationRadius`. -/
theorem kappaConfidence_eq_calibrationRadius (c₁ c₂ : ℝ) {n T : ℕ} (hdim : 2 ≤ n * T)
    (a η : ℝ) (N : ℕ) :
    kappaConfidence c₁ c₂ n T a η N =
      MeasureTheory.fournierGuillinCalibrationRadius c₁ c₂ (n * T) a η N := by
  rw [kappaConfidence_def, MeasureTheory.fournierGuillinCalibrationRadius_def,
    max_eq_left hdim]

/-- Literal compiled formula for $\kappa(\eta, N)$ in Equation (17)
(`sections/SLS_distribution_shift.tex`, lines 102–103), retaining the threshold typo
$N \ge \frac{\log(c_1 / \eta)}{c_2 N}$. -/
def literalKappaConfidence (c₁ c₂ : ℝ) (n T : ℕ) (a η : ℝ) (N : ℕ) : ℝ :=
  if Real.log (c₁ / η) / (c₂ * (N : ℝ)) ≤ (N : ℝ) then
    (Real.log (c₁ / η) / (c₂ * (N : ℝ))) ^ ((1 : ℝ) / (n * T : ℕ))
  else
    (Real.log (c₁ / η) / (c₂ * (N : ℝ))) ^ (1 / a)

/-- Definitional unfolding of `literalKappaConfidence`. -/
theorem literalKappaConfidence_def (c₁ c₂ : ℝ) (n T : ℕ) (a η : ℝ) (N : ℕ) :
    literalKappaConfidence c₁ c₂ n T a η N =
      if Real.log (c₁ / η) / (c₂ * (N : ℝ)) ≤ (N : ℝ) then
        (Real.log (c₁ / η) / (c₂ * (N : ℝ))) ^ ((1 : ℝ) / (n * T : ℕ))
      else
        (Real.log (c₁ / η) / (c₂ * (N : ℝ))) ^ (1 / a) := by
  rfl

/-- Public non-vacuity witness confirming that all standing and local hypotheses of Theorem 2
are jointly inhabited on a genuine 3-state LTI system ($n = 3$, $m = 1$, $T = 1$, $n T = 3 > 2$,
$a = 2 > 1$, $b = 1 > 0$, $\mathscr{E}_{a,b} = 2$). -/
theorem literalKappaConfidence_hypotheses_nonempty :
    ∃ (n m T N : ℕ) (_ : NeZero N) (A : Matrix (Fin n) (Fin n) ℝ)
      (B : Matrix (Fin n) (Fin m) ℝ) (A_hat : Matrix (Fin n) (Fin n) ℝ)
      (B_hat : Matrix (Fin n) (Fin m) ℝ) (e_A e_B a b E_ab η β : ℝ)
      (x₀ : Fin n → ℝ) (P_w : Measure (L1Space (NoiseIdx T n)))
      (_ : IsProbabilityMeasure P_w)
      (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
      (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ)
      (h g : L1Space (TrajIdx T n m) → ℝ),
      2 < n * T ∧ 0 < e_A ∧ 0 < e_B ∧
      (A_hat - A).l1OpNorm ≤ e_A ∧ (B_hat - B).l1OpNorm ≤ e_B ∧
      1 < a ∧ 0 < b ∧ 0 < η ∧ η < 1 ∧ β ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ y, 0 ≤ h y) ∧
      Integrable (fun w ↦ Real.exp (b * ‖w‖ ^ a)) (liftedDisturbanceLaw x₀ P_w) ∧
      lightTailMoment a b (liftedDisturbanceLaw x₀ P_w) ≤ E_ab ∧
      IsDRFeasible (N := N) (T := T) A_hat B_hat (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0)
        1 β h g Φ_x Φ_u := by
  refine ⟨3, 1, 1, 2, inferInstance, 0, 0, 0, 0, 1, 1, 2, 1, 2, 1 / 2, 1 / 2,
    0, Measure.dirac 0, inferInstance, 1, 0, (fun _ ↦ 0), (fun _ ↦ -1),
    by omega, zero_lt_one, zero_lt_one, ?_, ?_, by norm_num, zero_lt_one,
    by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, fun _ ↦ le_rfl, ?_, ?_, ?_⟩
  · rw [sub_self, l1OpNorm_le_iff zero_le_one]
    intro j
    simp
  · rw [sub_self, l1OpNorm_le_iff zero_le_one]
    intro j
    simp
  · rw [liftedDisturbanceLaw_def,
      Measure.map_dirac' (isometry_prependInitL1 (T := 1) (0 : Fin 3 → ℝ)).continuous.measurable]
    exact integrable_dirac (by simp)
  · rw [lightTailMoment_def, liftedDisturbanceLaw_def,
      Measure.map_dirac' (isometry_prependInitL1 (T := 1) (0 : Fin 3 → ℝ)).continuous.measurable,
      integral_dirac]
    have hz : prependInitL1 (T := 1) (0 : Fin 3 → ℝ) 0 = 0 := by
      ext ⟨t, i⟩
      refine Fin.cases ?_ ?_ t <;> simp [prependInitL1_def]
    rw [hz]
    norm_num
  · rw [isDRFeasible_iff]
    refine ⟨⟨Matrix.isBlockLowerTriangular_one, Matrix.isBlockLowerTriangular_zero, ?_⟩,
      ⟨0, ?_⟩, fun Q hQ ↦ ?_⟩
    · ext p q
      simp [Matrix.perfLiftMatrix_apply, Matrix.mul_apply]
    · rintro _ ⟨Q, _, rfl⟩
      simp
    · rw [mem_wassersteinBall_iff] at hQ
      have : IsProbabilityMeasure Q := hQ.1
      refine ⟨integrable_const (-1), ?_⟩
      refine (cvar1Sub_le_cvarShiftObj (integrable_const (-1))
        ⟨by norm_num, by norm_num⟩ 0).trans ?_
      rw [ChanceConstrained.cvarShiftObj_def]
      norm_num

/-- **Case-1 counterexample on literal Equation (17)** (`sections/SLS_distribution_shift.tex`,
lines 102–103): for $n = 3$, $m = 1$, $T = 1$ ($n T = 3 > 2$), $a = 2 > 1$, $b = 1 > 0$,
$\mathscr{E}_{a, b} = 2$, and *any* positive constants $c_1, c_2 > 0$, there exist a sample size
$N \ge 2$, failure probability $\eta \in (0, 1)$, Borel probability measure $P_w$ satisfying
Assumption 2 with $\mathscr{E}_{a, b} \le 2$, nonnegative 1-Lipschitz cost $h$, constraint $g$,
and causal SLS-achievable $(\tilde{\Phi}_x, \tilde{\Phi}_u)$ feasible on every sample realization
such that under `literalKappaConfidence`, the out-of-sample cost bound of Theorem 2 fails:
$\mathbb{P}^N\{J(\tilde{\pi}) \le \hat{J}^{DR}(\tilde{\pi})\} < 1 - \eta$. -/
theorem not_finiteSample_guarantees_of_literalKappaConfidence (c₁ c₂ : ℝ)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ (N : ℕ) (_ : NeZero N) (η : ℝ)
      (P_w : Measure (L1Space (NoiseIdx 1 3))) (_ : IsProbabilityMeasure P_w)
      (Φ_x : Matrix (StateIdx 1 3) (StateIdx 1 3) ℝ)
      (Φ_u : Matrix (InputIdx 1 1) (StateIdx 1 3) ℝ)
      (h g : L1Space (TrajIdx 1 3 1) → ℝ),
      2 ≤ N ∧ 0 < η ∧ η < 1 ∧ (∀ y, 0 ≤ h y) ∧
      Integrable (fun w ↦ Real.exp (1 * ‖w‖ ^ (2 : ℝ))) (liftedDisturbanceLaw 0 P_w) ∧
      lightTailMoment 2 1 (liftedDisturbanceLaw 0 P_w) ≤ 2 ∧
      (∀ ω : Fin N → L1Space (NoiseIdx 1 3),
        let x_s : Fin N → Fin 2 → Fin 3 → ℝ := fun i t j ↦
          Fin.cases (0 : Fin 3 → ℝ) (fun k j' ↦ (WithLp.ofLp (ω i) : _ → ℝ) (k, j')) t j
        let u_s : Fin N → Fin 2 → Fin 1 → ℝ := 0
        let ε_lit := (1 / (N : ℝ)) * ∑ i : Fin N,
          ‖toL1 ((slsResolvent 1 0 0 0 0 Φ_x Φ_u * slsResponse Φ_x Φ_u *
            Matrix.blockDownshift 1 (Fin 3) ℝ * modelMismatchMatrix 1 0 0 0 0) *ᵥ
            (predictedTrajectory 0 0 Φ_x Φ_u (x_s i) (u_s i) -
              stackStateInput (x_s i) (u_s i)))‖ +
          (slsResolvent 1 0 0 0 0 Φ_x Φ_u * slsResponse Φ_x Φ_u *
            Matrix.blockDownshift 1 (Fin 3) ℝ).l1OpNorm *
            literalKappaConfidence c₁ c₂ 3 1 2 η N
        IsDRFeasible 0 0 x_s u_s ε_lit (1 / 2) h g Φ_x Φ_u) ∧
      (Measure.pi fun _ : Fin N ↦ P_w).real
        {ω : Fin N → L1Space (NoiseIdx 1 3) |
          let x_s : Fin N → Fin 2 → Fin 3 → ℝ := fun i t j ↦
            Fin.cases (0 : Fin 3 → ℝ) (fun k j' ↦ (WithLp.ofLp (ω i) : _ → ℝ) (k, j')) t j
          let u_s : Fin N → Fin 2 → Fin 1 → ℝ := 0
          let ε_lit := (1 / (N : ℝ)) * ∑ i : Fin N,
            ‖toL1 ((slsResolvent 1 0 0 0 0 Φ_x Φ_u * slsResponse Φ_x Φ_u *
              Matrix.blockDownshift 1 (Fin 3) ℝ * modelMismatchMatrix 1 0 0 0 0) *ᵥ
              (predictedTrajectory 0 0 Φ_x Φ_u (x_s i) (u_s i) -
                stackStateInput (x_s i) (u_s i)))‖ +
            (slsResolvent 1 0 0 0 0 Φ_x Φ_u * slsResponse Φ_x Φ_u *
              Matrix.blockDownshift 1 (Fin 3) ℝ).l1OpNorm *
              literalKappaConfidence c₁ c₂ 3 1 2 η N
          trueClosedLoopCost 1 0 0 0 0 Φ_x Φ_u (liftedDisturbanceLaw 0 P_w) h ≤
            drWorstCaseCost 0 0 x_s u_s ε_lit h Φ_x Φ_u} < 1 - η := by
  let M : ℝ := max 2 ((5 + max (Real.log c₁) 0) / c₂)
  have hM_ge2 : 2 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := by linarith
  let N : ℕ := Nat.ceil (M ^ 3)
  have hM3_ge8 : (8 : ℝ) ≤ M ^ 3 := by
    have hpow := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2) hM_ge2 3
    norm_num at hpow
    exact hpow
  have hN_cast_ge : M ^ 3 ≤ (N : ℝ) := Nat.le_ceil (M ^ 3)
  have hN_ge8_real : (8 : ℝ) ≤ (N : ℝ) := hM3_ge8.trans hN_cast_ge
  have hN_ge2 : 2 ≤ N := by
    have : (2 : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast this
  have : NeZero N := ⟨by omega⟩
  have hN_pos : (0 : ℝ) < N := by linarith
  let K : ℝ := (N : ℝ) ^ ((1 : ℝ) / 3)
  have hK_pos : 0 < K := Real.rpow_pos_of_pos hN_pos _
  have hK_ge_M : M ≤ K := by
    calc
      M = (M ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_mul hM_pos.le]
            norm_num
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := by
            have hm3 : M ^ (3 : ℝ) = M ^ (3 : ℕ) := Real.rpow_natCast M 3
            rw [hm3]
            exact Real.rpow_le_rpow (by positivity) hN_cast_ge (by positivity)
  have hK_ge2 : 2 ≤ K := hM_ge2.trans hK_ge_M
  let η : ℝ := c₁ * Real.exp (-c₂ * (N : ℝ) ^ 2)
  have hη_pos : 0 < η := mul_pos hc₁ (Real.exp_pos _)
  have hN53_ge1 : (1 : ℝ) < (N : ℝ) ^ ((5 : ℝ) / 3) :=
    Real.one_lt_rpow (by linarith) (by positivity)
  have hexp_gap : 4 * (N : ℝ) ^ ((5 : ℝ) / 3) + Real.log c₁ + 1 < c₂ * (N : ℝ) ^ 2 := by
    have hc₂K : 5 + max (Real.log c₁) 0 ≤ c₂ * K := by
      have h1 := (div_le_iff₀ hc₂).mp ((le_max_right 2 _).trans hK_ge_M)
      linarith
    have hpow_prod : K * (N : ℝ) ^ ((5 : ℝ) / 3) = (N : ℝ) ^ 2 := by
      dsimp only [K]
      rw [← Real.rpow_add hN_pos]
      norm_num
    have hmul : (5 + max (Real.log c₁) 0) * (N : ℝ) ^ ((5 : ℝ) / 3) ≤ c₂ * (N : ℝ) ^ 2 := by
      calc
        (5 + max (Real.log c₁) 0) * (N : ℝ) ^ ((5 : ℝ) / 3)
            ≤ (c₂ * K) * (N : ℝ) ^ ((5 : ℝ) / 3) :=
              mul_le_mul_of_nonneg_right hc₂K (by positivity)
        _ = c₂ * (K * (N : ℝ) ^ ((5 : ℝ) / 3)) := by ring
        _ = c₂ * (N : ℝ) ^ 2 := by rw [hpow_prod]
    have hlog_le : Real.log c₁ ≤ max (Real.log c₁) 0 * (N : ℝ) ^ ((5 : ℝ) / 3) := by
      calc
        Real.log c₁ ≤ max (Real.log c₁) 0 * 1 := by
          rw [mul_one]
          exact le_max_left _ _
        _ ≤ max (Real.log c₁) 0 * (N : ℝ) ^ ((5 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_left hN53_ge1.le (le_max_right _ _)
    nlinarith
  have hη_lt_pN : η < Real.exp (-4 * (N : ℝ) ^ ((5 : ℝ) / 3)) := by
    have h1 : c₁ = Real.exp (Real.log c₁) := (Real.exp_log hc₁).symm
    dsimp only [η]
    rw [h1, ← Real.exp_add]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hpN_lt_one : Real.exp (-4 * (N : ℝ) ^ ((5 : ℝ) / 3)) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith)
  have hη_lt_one : η < 1 := hη_lt_pN.trans hpN_lt_one
  let R : ℝ := 2 * K
  have hR_ge4 : 4 ≤ R := by linarith
  have hR_pos : 0 < R := by linarith
  let p : ℝ := Real.exp (-(R ^ 2))
  have hp_pos : 0 < p := Real.exp_pos _
  have hp_lt_quarter : p < 1 / 4 := by
    have hR2 : 16 ≤ R ^ 2 := by nlinarith
    have hexp2 : Real.exp (-16) < 1 / 4 := by
      have h4 : (4 : ℝ) < Real.exp 16 := by
        have := Real.add_one_le_exp 16
        linarith
      rw [Real.exp_neg, one_div]
      exact (inv_lt_inv₀ (Real.exp_pos 16) (by positivity)).mpr h4
    exact (Real.exp_le_exp.mpr (by linarith)).trans_lt hexp2
  have hp_lt_one : p < 1 := by linarith
  let v₀ : L1Space (NoiseIdx 1 3) := toL1 (fun q ↦ if q = (0, 0) then R else 0)
  have hv₀_norm : ‖v₀‖ = R := by
    dsimp only [v₀]
    rw [norm_toL1_eq_sum, Finset.sum_eq_single (0, 0)]
    · simp [abs_of_pos hR_pos]
    · intro q _ hq
      simp [hq]
    · intro h0
      exact False.elim (h0 (Finset.mem_univ _))
  let P_w : Measure (L1Space (NoiseIdx 1 3)) :=
    ENNReal.ofReal (1 - p) • Measure.dirac 0 + ENNReal.ofReal p • Measure.dirac v₀
  have hProb_Pw : IsProbabilityMeasure P_w := by
    refine ⟨?_⟩
    simp only [P_w, FunLike.coe_add, Pi.add_apply, smul_apply, Measure.dirac_apply' _
      MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) hp_pos.le]
    ring_nf
    exact ENNReal.ofReal_one
  have hlift_Pw :
      liftedDisturbanceLaw 0 P_w =
        ENNReal.ofReal (1 - p) • Measure.dirac (prependInitL1 0 0) +
          ENNReal.ofReal p • Measure.dirac (prependInitL1 0 v₀) := by
    ext s hs
    have hmeas_p := (isometry_prependInitL1 (T := 1) (0 : Fin 3 → ℝ)).continuous.measurable
    rw [liftedDisturbanceLaw_def, Measure.map_apply hmeas_p hs]
    simp only [P_w, FunLike.coe_add, Pi.add_apply, smul_apply,
      Measure.dirac_apply' _ (hmeas_p hs), Measure.dirac_apply' _ hs, smul_eq_mul]
    congr 2
  have hnorm_p0 : ‖prependInitL1 (T := 1) (0 : Fin 3 → ℝ) 0‖ = 0 := by
    have hz : prependInitL1 (T := 1) (0 : Fin 3 → ℝ) 0 = 0 := by
      ext ⟨t, i⟩
      refine Fin.cases ?_ ?_ t <;> simp [prependInitL1_def]
    simp [hz]
  have hnorm_pv : ‖prependInitL1 (T := 1) (0 : Fin 3 → ℝ) v₀‖ = R := by
    have hz : prependInitL1 (T := 1) (0 : Fin 3 → ℝ) 0 = 0 := by
      ext ⟨t, i⟩
      refine Fin.cases ?_ ?_ t <;> simp [prependInitL1_def]
    have hdist := (isometry_prependInitL1 (T := 1) (0 : Fin 3 → ℝ)).dist_eq v₀ 0
    rw [hz, dist_zero_right, dist_zero_right, hv₀_norm] at hdist
    exact hdist
  have hInt_Pw :
      Integrable (fun w ↦ Real.exp (1 * ‖w‖ ^ (2 : ℝ))) (liftedDisturbanceLaw 0 P_w) := by
    rw [hlift_Pw]
    exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
  have hMom_Pw : lightTailMoment 2 1 (liftedDisturbanceLaw 0 P_w) ≤ 2 := by
    rw [lightTailMoment_def, hlift_Pw,
      integral_add_measure
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hp_pos.le,
      hnorm_p0, hnorm_pv]
    simp only [one_mul, Real.rpow_two, zero_pow (by norm_num : 2 ≠ 0), Real.exp_zero,
      smul_eq_mul, mul_one]
    have hpR : p * Real.exp (R ^ 2) = 1 := by
      dsimp only [p]
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linarith
  let Φ_x : Matrix (StateIdx 1 3) (StateIdx 1 3) ℝ := 1
  let Φ_u : Matrix (InputIdx 1 1) (StateIdx 1 3) ℝ := 0
  let h : L1Space (TrajIdx 1 3 1) → ℝ :=
    fun y ↦ max (R - (WithLp.ofLp y : TrajIdx 1 3 1 → ℝ) (Sum.inl (1, 0))) 0
  let g : L1Space (TrajIdx 1 3 1) → ℝ := fun _ ↦ -1
  have hh_lip : LipschitzWith (1 : ℝ≥0) h := by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    simp only [NNReal.coe_one, one_mul, h, Real.dist_eq]
    have hmax_lip :
        |max (R - (WithLp.ofLp y₁ : TrajIdx 1 3 1 → ℝ) (Sum.inl (1, 0))) 0 -
          max (R - (WithLp.ofLp y₂ : TrajIdx 1 3 1 → ℝ) (Sum.inl (1, 0))) 0| ≤
        |(R - (WithLp.ofLp y₁ : TrajIdx 1 3 1 → ℝ) (Sum.inl (1, 0))) -
          (R - (WithLp.ofLp y₂ : TrajIdx 1 3 1 → ℝ) (Sum.inl (1, 0)))| := by
      have h1 := abs_max_sub_max_le_max
        (R - (WithLp.ofLp y₁ : TrajIdx 1 3 1 → ℝ) (Sum.inl (1, 0))) 0
        (R - (WithLp.ofLp y₂ : TrajIdx 1 3 1 → ℝ) (Sum.inl (1, 0))) 0
      simpa using h1
    refine hmax_lip.trans ?_
    have hcoord :
        |(R - (WithLp.ofLp y₁ : TrajIdx 1 3 1 → ℝ) (Sum.inl (1, 0))) -
          (R - (WithLp.ofLp y₂ : TrajIdx 1 3 1 → ℝ) (Sum.inl (1, 0)))| =
        |(WithLp.ofLp (y₁ - y₂) : TrajIdx 1 3 1 → ℝ) (Sum.inl (1, 0))| := by
      have : (R - (WithLp.ofLp y₁ : TrajIdx 1 3 1 → ℝ) (Sum.inl (1, 0))) -
          (R - (WithLp.ofLp y₂ : TrajIdx 1 3 1 → ℝ) (Sum.inl (1, 0))) =
          -((WithLp.ofLp (y₁ - y₂) : TrajIdx 1 3 1 → ℝ) (Sum.inl (1, 0))) := by
        rw [WithLp.ofLp_sub, Pi.sub_apply]
        ring
      rw [this, abs_neg]
    rw [hcoord, dist_eq_norm, PiLp.norm_eq_of_L1]
    have hle_sum := Finset.single_le_sum
      (fun idx (_ : idx ∈ (Finset.univ : Finset (TrajIdx 1 3 1))) ↦
        norm_nonneg ((WithLp.ofLp (y₁ - y₂) : TrajIdx 1 3 1 → ℝ) idx))
      (Finset.mem_univ (Sum.inl ((1 : Fin 2), (0 : Fin 3))))
    rwa [Real.norm_eq_abs] at hle_sum
  have hΔM_zero : modelMismatchMatrix 1 (0 : Matrix (Fin 3) (Fin 3) ℝ)
      (0 : Matrix (Fin 3) (Fin 1) ℝ) 0 0 = 0 := by
    rw [modelMismatchMatrix_def, batchModelMatrix_def]
    ext r c
    cases c <;> simp [Matrix.perfLiftMatrix_apply]
  have hRΦ_one : slsResolvent 1 (0 : Matrix (Fin 3) (Fin 3) ℝ)
      (0 : Matrix (Fin 3) (Fin 1) ℝ) 0 0 Φ_x Φ_u = 1 := by
    rw [slsResolvent_def, hΔM_zero, Matrix.mul_zero, add_zero, inv_one]
  have hnorm_cl_le :
      (slsResolvent 1 0 0 0 0 Φ_x Φ_u * slsResponse Φ_x Φ_u *
        Matrix.blockDownshift 1 (Fin 3) ℝ).l1OpNorm ≤ 1 := by
    rw [hRΦ_one, Matrix.one_mul, l1OpNorm_le_iff zero_le_one]
    rintro ⟨t, j⟩
    simp only [slsResponse_def, Matrix.fromRows_mul, Φ_x, Φ_u, Matrix.one_mul,
      Matrix.zero_mul, Fintype.sum_sum_type, Matrix.fromRows_apply_inl,
      Matrix.fromRows_apply_inr, Matrix.zero_apply, abs_zero, Finset.sum_const_zero, add_zero,
      Fintype.sum_prod_type, Matrix.blockDownshift_apply]
    refine Fin.cases ?_ ?_ t
    · rw [Finset.sum_eq_single (1 : Fin 2)]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj
          simp [hkj]
        · intro hj
          exact False.elim (hj (Finset.mem_univ j))
      · intro s _ hs1
        have hs0 : s = 0 := by omega
        subst hs0
        simp
      · intro h1
        exact False.elim (h1 (Finset.mem_univ 1))
    · intro τ
      have hτ0 : τ = 0 := Subsingleton.elim τ 0
      subst hτ0
      have hz :
          (∑ x : Fin 2, ∑ x_1 : Fin 3,
            |if x.val = (Fin.succ (0 : Fin 1)).val + 1 then
              (1 : Matrix (Fin 3) (Fin 3) ℝ) x_1 j else 0|) = 0 := by
        refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
        have hne : s.val ≠ 2 := by omega
        simp [hne]
      rw [hz]
      exact zero_le_one
  have hκ_lit_eq : literalKappaConfidence c₁ c₂ 3 1 2 η N = K := by
    rw [literalKappaConfidence_def]
    have hdiv : c₁ / η = Real.exp (c₂ * (N : ℝ) ^ 2) := by
      dsimp only [η]
      rw [div_mul_eq_div_div, div_self hc₁.ne', one_div, ← Real.exp_neg]
      congr 1
      ring
    have hlog : Real.log (c₁ / η) = c₂ * (N : ℝ) ^ 2 := by
      rw [hdiv, Real.log_exp]
    have hratio : Real.log (c₁ / η) / (c₂ * (N : ℝ)) = (N : ℝ) := by
      rw [hlog]
      field_simp [hc₂.ne', hN_pos.ne']
    rw [hratio]
    split_ifs with h_if
    · norm_num [K]
    · exact absurd le_rfl h_if
  have hAch : IsNominalSLSAchievable 1 (0 : Matrix (Fin 3) (Fin 3) ℝ)
      (0 : Matrix (Fin 3) (Fin 1) ℝ) Φ_x Φ_u := by
    refine ⟨Matrix.isBlockLowerTriangular_one, Matrix.isBlockLowerTriangular_zero, ?_⟩
    ext p q
    simp [Φ_x, Φ_u, Matrix.perfLiftMatrix_apply, Matrix.mul_apply]
  refine ⟨N, inferInstance, η, P_w, hProb_Pw, Φ_x, Φ_u, h, g, hN_ge2, hη_pos, hη_lt_one,
    (fun _ ↦ le_max_right _ _), hInt_Pw, hMom_Pw, ?_, ?_⟩
  · intro ω
    dsimp only
    set x_s : Fin N → Fin 2 → Fin 3 → ℝ := fun i t j ↦
      Fin.cases (0 : Fin 3 → ℝ) (fun k j' ↦ (WithLp.ofLp (ω i) : _ → ℝ) (k, j')) t j
    set u_s : Fin N → Fin 2 → Fin 1 → ℝ := 0
    set ε_lit := (1 / (N : ℝ)) * ∑ i : Fin N,
      ‖toL1 ((slsResolvent 1 0 0 0 0 Φ_x Φ_u * slsResponse Φ_x Φ_u *
        Matrix.blockDownshift 1 (Fin 3) ℝ * modelMismatchMatrix 1 0 0 0 0) *ᵥ
        (predictedTrajectory 0 0 Φ_x Φ_u (x_s i) (u_s i) -
          stackStateInput (x_s i) (u_s i)))‖ +
      (slsResolvent 1 0 0 0 0 Φ_x Φ_u * slsResponse Φ_x Φ_u *
        Matrix.blockDownshift 1 (Fin 3) ℝ).l1OpNorm *
        literalKappaConfidence c₁ c₂ 3 1 2 η N
    have hε_nn : 0 ≤ ε_lit := by
      dsimp only [ε_lit]
      rw [hκ_lit_eq]
      refine add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
        (mul_nonneg (Matrix.l1OpNorm_nonneg _) hK_pos.le)
    rw [isDRFeasible_iff]
    refine ⟨hAch, ?_, ?_⟩
    · set P_emp := predictiveEmpiricalLaw 0 0 Φ_x Φ_u x_s u_s with hP_emp_def
      have hMom_emp : TauCeti.HasFiniteMoment 1 P_emp := by
        rw [hP_emp_def, predictiveEmpiricalLaw_def]
        exact hasFiniteMoment_empirical _
      refine ⟨∫ y, h y ∂P_emp + 1 * ε_lit, ?_⟩
      rintro _ ⟨Q, hQ, rfl⟩
      exact (integral_le_add_mul_of_mem_wassersteinBall hMom_emp hε_nn hQ zero_le_one hh_lip).2
    · intro Q hQ
      rw [mem_wassersteinBall_iff] at hQ
      have : IsProbabilityMeasure Q := hQ.1
      refine ⟨integrable_const (-1), ?_⟩
      refine (cvar1Sub_le_cvarShiftObj (integrable_const (-1))
        ⟨by norm_num, by norm_num⟩ 0).trans ?_
      rw [ChanceConstrained.cvarShiftObj_def]
      norm_num
  · let clMap := matrixToL1CLM (slsResolvent 1 0 0 0 0 Φ_x Φ_u * slsResponse Φ_x Φ_u)
    have htrue_cost :
        trueClosedLoopCost 1 0 0 0 0 Φ_x Φ_u (liftedDisturbanceLaw 0 P_w) h = (1 - p) * R := by
      rw [trueClosedLoopCost_def, closedLoopLaw_def,
        integral_map clMap.continuous.aemeasurable hh_lip.continuous.aestronglyMeasurable,
        hlift_Pw]
      change ∫ x, (h ∘ clMap) x ∂(ENNReal.ofReal (1 - p) • Measure.dirac (prependInitL1 0 0) +
        ENNReal.ofReal p • Measure.dirac (prependInitL1 0 v₀)) = (1 - p) * R
      rw [integral_add_measure
          ((integrable_dirac (f := h ∘ clMap) (by simp)).smul_measure ENNReal.ofReal_ne_top)
          ((integrable_dirac (f := h ∘ clMap) (by simp)).smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
        ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hp_pos.le]
      have hp0_val : (h ∘ clMap) (prependInitL1 0 0) = R := by
        have hz : prependInitL1 (T := 1) (0 : Fin 3 → ℝ) 0 = 0 := by
          ext ⟨t, i⟩
          refine Fin.cases ?_ ?_ t <;> simp [prependInitL1_def]
        simp [Function.comp_apply, hz, map_zero, h, max_eq_left hR_pos.le]
      have hpv_val : (h ∘ clMap) (prependInitL1 0 v₀) = 0 := by
        have hcoord :
            (WithLp.ofLp (clMap (prependInitL1 0 v₀)) : TrajIdx 1 3 1 → ℝ) (Sum.inl (1, 0)) =
              R := by
          have hclm_eq :
              clMap (prependInitL1 0 v₀) =
                toL1 ((slsResolvent 1 0 0 0 0 Φ_x Φ_u * slsResponse Φ_x Φ_u) *ᵥ
                  (WithLp.ofLp (prependInitL1 0 v₀) : StateIdx 1 3 → ℝ)) := by
            simpa using matrixToL1CLM_apply _ (WithLp.ofLp (prependInitL1 0 v₀))
          rw [hclm_eq, hRΦ_one, Matrix.one_mul]
          have h10 : ((1 : Fin 2), (0 : Fin 3)) = (Fin.succ (0 : Fin 1), (0 : Fin 3)) := rfl
          simp [slsResponse_mulVec, Φ_x, prependInitL1_def, h10, stackDisturbance_succ, v₀]
        simp [Function.comp_apply, h, hcoord]
      rw [hp0_val, hpv_val]
      simp [smul_eq_mul]
    have htrue_gt : (3 / 2 : ℝ) * K < (1 - p) * R := by
      dsimp only [R]
      nlinarith
    let E_bad : Set (Fin N → L1Space (NoiseIdx 1 3)) :=
      Set.univ.pi fun _ : Fin N ↦ ({v₀} : Set (L1Space (NoiseIdx 1 3)))
    have hE_meas : MeasurableSet E_bad :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton v₀
    have hPw_v₀ : ENNReal.ofReal p ≤ P_w {v₀} := by
      simp only [P_w, FunLike.coe_add, Pi.add_apply, smul_apply,
        Measure.dirac_apply' _ (measurableSet_singleton v₀),
        Set.indicator_of_mem (Set.mem_singleton v₀), Pi.one_apply, smul_eq_mul, mul_one]
      exact le_add_of_nonneg_left zero_le
    have hpi_E_ge :
        ENNReal.ofReal (Real.exp (-4 * (N : ℝ) ^ ((5 : ℝ) / 3))) ≤
          (Measure.pi fun _ : Fin N ↦ P_w) E_bad := by
      rw [Measure.pi_pi]
      have hpow_le : (ENNReal.ofReal p) ^ N ≤ (P_w {v₀}) ^ N :=
        pow_le_pow_left' hPw_v₀ N
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← ENNReal.ofReal_pow hp_pos.le N] at hpow_le
      have hpN_eq : p ^ N = Real.exp (-4 * (N : ℝ) ^ ((5 : ℝ) / 3)) := by
        dsimp only [p, R]
        rw [← Real.exp_nat_mul]
        congr 1
        have hK2 : (2 * K) ^ 2 = 4 * K ^ (2 : ℝ) := by
          rw [Real.rpow_two]
          ring
        have hNK2 : (N : ℝ) * K ^ (2 : ℝ) = (N : ℝ) ^ ((5 : ℝ) / 3) := by
          dsimp only [K]
          rw [← Real.rpow_mul hN_pos.le, ← Real.rpow_one_add' hN_pos.le (by norm_num)]
          norm_num
        rw [hK2]
        calc
          (N : ℝ) * -(4 * K ^ (2 : ℝ)) = -4 * ((N : ℝ) * K ^ (2 : ℝ)) := by ring
          _ = -4 * (N : ℝ) ^ ((5 : ℝ) / 3) := by rw [hNK2]
      rwa [hpN_eq] at hpow_le
    have hreal_E_gt : η < (Measure.pi fun _ : Fin N ↦ P_w).real E_bad := by
      refine hη_lt_pN.trans_le ?_
      rw [Measure.real]
      have := ENNReal.toReal_mono (measure_ne_top _ E_bad) hpi_E_ge
      rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
    let GoodSet : Set (Fin N → L1Space (NoiseIdx 1 3)) :=
      {ω : Fin N → L1Space (NoiseIdx 1 3) |
        let x_s : Fin N → Fin 2 → Fin 3 → ℝ := fun i t j ↦
          Fin.cases (0 : Fin 3 → ℝ) (fun k j' ↦ (WithLp.ofLp (ω i) : _ → ℝ) (k, j')) t j
        let u_s : Fin N → Fin 2 → Fin 1 → ℝ := 0
        let ε_lit := (1 / (N : ℝ)) * ∑ i : Fin N,
          ‖toL1 ((slsResolvent 1 0 0 0 0 Φ_x Φ_u * slsResponse Φ_x Φ_u *
            Matrix.blockDownshift 1 (Fin 3) ℝ * modelMismatchMatrix 1 0 0 0 0) *ᵥ
            (predictedTrajectory 0 0 Φ_x Φ_u (x_s i) (u_s i) -
              stackStateInput (x_s i) (u_s i)))‖ +
          (slsResolvent 1 0 0 0 0 Φ_x Φ_u * slsResponse Φ_x Φ_u *
            Matrix.blockDownshift 1 (Fin 3) ℝ).l1OpNorm *
            literalKappaConfidence c₁ c₂ 3 1 2 η N
        trueClosedLoopCost 1 0 0 0 0 Φ_x Φ_u (liftedDisturbanceLaw 0 P_w) h ≤
          drWorstCaseCost 0 0 x_s u_s ε_lit h Φ_x Φ_u}
    have hsub_compl : GoodSet ⊆ E_badᶜ := by
      intro ω hω_good hω_bad
      have hω_eq : ∀ i : Fin N, ω i = v₀ := fun i ↦
        Set.mem_singleton_iff.mp (hω_bad i (Set.mem_univ i))
      dsimp only [GoodSet, Set.mem_ofPred_eq] at hω_good
      set x_s : Fin N → Fin 2 → Fin 3 → ℝ := fun i t j ↦
        Fin.cases (0 : Fin 3 → ℝ) (fun k j' ↦ (WithLp.ofLp (ω i) : _ → ℝ) (k, j')) t j
      set u_s : Fin N → Fin 2 → Fin 1 → ℝ := 0
      set ε_lit := (1 / (N : ℝ)) * ∑ i : Fin N,
        ‖toL1 ((slsResolvent 1 0 0 0 0 Φ_x Φ_u * slsResponse Φ_x Φ_u *
          Matrix.blockDownshift 1 (Fin 3) ℝ * modelMismatchMatrix 1 0 0 0 0) *ᵥ
          (predictedTrajectory 0 0 Φ_x Φ_u (x_s i) (u_s i) -
            stackStateInput (x_s i) (u_s i)))‖ +
        (slsResolvent 1 0 0 0 0 Φ_x Φ_u * slsResponse Φ_x Φ_u *
          Matrix.blockDownshift 1 (Fin 3) ℝ).l1OpNorm *
          literalKappaConfidence c₁ c₂ 3 1 2 η N
      have hε_le_K : ε_lit ≤ K := by
        dsimp only [ε_lit]
        rw [hΔM_zero, Matrix.mul_zero, hκ_lit_eq]
        have hzero : ‖toL1 (0 : TrajIdx 1 3 1 → ℝ)‖ = 0 := by simp
        simp only [Matrix.zero_mulVec, hzero, Finset.sum_const_zero, mul_zero, zero_add]
        exact mul_le_of_le_one_left hK_pos.le hnorm_cl_le
      have hε_nn : 0 ≤ ε_lit := by
        dsimp only [ε_lit]
        rw [hκ_lit_eq]
        exact add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
          (mul_nonneg (Matrix.l1OpNorm_nonneg _) hK_pos.le)
      set P_emp := predictiveEmpiricalLaw 0 0 Φ_x Φ_u x_s u_s with hP_emp_def
      have hMom_emp : TauCeti.HasFiniteMoment 1 P_emp := by
        rw [hP_emp_def, predictiveEmpiricalLaw_def]
        exact hasFiniteMoment_empirical _
      have hself_mem : P_emp ∈ wassersteinBall P_emp ε_lit := by
        rw [mem_wassersteinBall_iff]
        refine ⟨inferInstance, (memLp_id_one_iff_hasFiniteMoment P_emp).mpr hMom_emp, ?_⟩
        rw [TauCeti.wassersteinEDist_self]
        exact zero_le
      have hint_emp_zero : ∫ y, h y ∂P_emp = 0 := by
        have hpt_zero : ∀ i : Fin N,
            h (toL1 (predictedTrajectory 0 0 Φ_x Φ_u (x_s i) (u_s i))) = 0 := by
          intro i
          have hcoord :
              predictedTrajectory 0 0 Φ_x Φ_u (x_s i) (u_s i) (Sum.inl (1, 0)) = R := by
            rw [predictedTrajectory_def, reconstructedDisturbance_def]
            have hbA : batchStateMatrix 1 (0 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
              ext p q
              simp [Matrix.perfLiftMatrix_apply]
            have hbB : batchInputMatrix 1 (0 : Matrix (Fin 3) (Fin 1) ℝ) = 0 := by
              ext p q
              simp [Matrix.perfLiftMatrix_apply]
            rw [hbA, hbB, Matrix.zero_mulVec, Matrix.zero_mulVec, Matrix.mulVec_zero,
              sub_zero, sub_zero]
            simp only [slsResponse_mulVec, Φ_x, one_mulVec, Sum.elim_inl,
              Matrix.stackVec_def, x_s]
            rw [show (1 : Fin 2) = Fin.succ 0 from rfl, Fin.cases_succ]
            simp [hω_eq i, v₀]
          simp [h, hcoord]
        have hconst_dirac :
            P_emp = Measure.dirac (toL1 (predictedTrajectory 0 0 Φ_x Φ_u (x_s 0) (u_s 0))) := by
          have hconst_fn :
              (fun i : Fin N ↦ toL1 (predictedTrajectory 0 0 Φ_x Φ_u (x_s i) (u_s 0))) =
                fun _ : Fin N ↦ toL1 (predictedTrajectory 0 0 Φ_x Φ_u (x_s 0) (u_s 0)) := by
            ext i p
            simp [predictedTrajectory_def, reconstructedDisturbance_def, x_s, hω_eq i, hω_eq 0]
          ext s hs
          rw [hP_emp_def, predictiveEmpiricalLaw_def]
          have hu_eq : u_s = fun _ ↦ u_s 0 := rfl
          rw [hu_eq, hconst_fn,
            TauCeti.Probability.empiricalMeasureOfFintype_apply hs,
            Measure.dirac_apply' _ hs]
          by_cases hm : toL1 (predictedTrajectory 0 0 Φ_x Φ_u (x_s 0) (u_s 0)) ∈ s
          · simp [hm, Fintype.card_fin, ENNReal.inv_mul_cancel (by exact_mod_cast NeZero.ne N)
              (ENNReal.natCast_ne_top N)]
          · simp [hm]
        rw [hconst_dirac, integral_dirac, hpt_zero 0]
      have hdr_le : drWorstCaseCost 0 0 x_s u_s ε_lit h Φ_x Φ_u ≤ K := by
        rw [drWorstCaseCost_def]
        refine csSup_le ⟨∫ y, h y ∂P_emp, ⟨P_emp, hself_mem, rfl⟩⟩ ?_
        rintro _ ⟨Q, hQ, rfl⟩
        have hle := (integral_le_add_mul_of_mem_wassersteinBall hMom_emp hε_nn hQ
          zero_le_one hh_lip).2
        linarith
      rw [htrue_cost] at hω_good
      linarith
    have hgood_le_compl :
        (Measure.pi fun _ : Fin N ↦ P_w).real GoodSet ≤
          (Measure.pi fun _ : Fin N ↦ P_w).real E_badᶜ :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub_compl)
    have hcompl_sum :
        (Measure.pi fun _ : Fin N ↦ P_w).real E_bad +
          (Measure.pi fun _ : Fin N ↦ P_w).real E_badᶜ = 1 := by
      simpa [Measure.real, ENNReal.toReal_add (measure_ne_top _ E_bad) (measure_ne_top _ E_badᶜ)]
        using congrArg ENNReal.toReal (measure_add_measure_compl hE_meas
          (μ := Measure.pi fun _ : Fin N ↦ P_w))
    linarith

/-- Deterministic ambiguity-ball containment and worst-case implication: whenever
$d_W(\bar{\mathbb{P}}_{\mathbf{w}}, \mathbb{P}_{\mathbf{w}}) \le \kappa$ and $\varepsilon$ satisfies
the radius bound of Theorem 2, the true closed-loop distribution lies in
$\mathcal{B}^\varepsilon(\bar{\mathbb{P}}_\pi^{\hat{\mathcal{M}}})$, and any DR-feasible response
pair satisfies $J(\tilde{\pi}) \le \hat{J}^{DR}(\tilde{\pi})$ and
$\mathrm{CVaR}_{1-\beta}^{\mathbb{P}_{\tilde{\pi}}^{\mathcal{M}}}(g) \le 0$. -/
theorem closedLoopLaw_mem_wassersteinBall_and_guarantees_of_le {N T n m : ℕ} [NeZero N]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    {Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ}
    {Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ}
    (hΦx : Φ_x.IsBlockLowerTriangular) (hΦu : Φ_u.IsBlockLowerTriangular)
    (x₀ : Fin n → ℝ)
    (x_sample : Fin N → Fin (T + 1) → Fin n → ℝ)
    (u_sample : Fin N → Fin (T + 1) → Fin m → ℝ)
    (w_sample : Fin N → Fin T → Fin n → ℝ)
    (hdyn : ∀ i : Fin N, x_sample i 0 = x₀ ∧
      ∀ k : Fin T,
        x_sample i k.succ =
          A *ᵥ x_sample i k.castSucc + B *ᵥ u_sample i k.castSucc + w_sample i k)
    (P_w : Measure (L1Space (NoiseIdx T n))) [IsProbabilityMeasure P_w]
    (hMom : TauCeti.HasFiniteMoment 1 (liftedDisturbanceLaw x₀ P_w))
    {κ ε β : ℝ}
    (hdw : wassersteinDist1
      (trueEmpiricalDisturbanceLaw (fun i ↦ stackDisturbance x₀ (w_sample i)))
      (liftedDisturbanceLaw x₀ P_w) ≤ κ)
    (hε : (1 / (N : ℝ)) * ∑ i : Fin N,
        ‖toL1 ((slsResolvent T A B A_hat B_hat Φ_x Φ_u * slsResponse Φ_x Φ_u *
          Matrix.blockDownshift T (Fin n) ℝ * modelMismatchMatrix T A B A_hat B_hat) *ᵥ
          (predictedTrajectory A_hat B_hat Φ_x Φ_u (x_sample i) (u_sample i) -
            stackStateInput (x_sample i) (u_sample i)))‖ +
      (slsResolvent T A B A_hat B_hat Φ_x Φ_u * slsResponse Φ_x Φ_u *
        Matrix.blockDownshift T (Fin n) ℝ).l1OpNorm * κ ≤ ε)
    (h g : L1Space (TrajIdx T n m) → ℝ) :
    closedLoopLaw T A B A_hat B_hat Φ_x Φ_u (liftedDisturbanceLaw x₀ P_w) ∈
      wassersteinBall (predictiveEmpiricalLaw A_hat B_hat Φ_x Φ_u x_sample u_sample) ε ∧
    (IsDRFeasible A_hat B_hat x_sample u_sample ε β h g Φ_x Φ_u →
      trueClosedLoopCost T A B A_hat B_hat Φ_x Φ_u (liftedDisturbanceLaw x₀ P_w) h ≤
        drWorstCaseCost A_hat B_hat x_sample u_sample ε h Φ_x Φ_u ∧
      cvar1Sub β
        (closedLoopLaw T A B A_hat B_hat Φ_x Φ_u (liftedDisturbanceLaw x₀ P_w)) g ≤ 0) := by
  set P_emp := predictiveEmpiricalLaw A_hat B_hat Φ_x Φ_u x_sample u_sample with hP_emp_def
  set P_cl := closedLoopLaw T A B A_hat B_hat Φ_x Φ_u (liftedDisturbanceLaw x₀ P_w)
    with hP_cl_def
  have h1 := distribution_shift_bound A B A_hat B_hat hΦx hΦu x₀
    x_sample u_sample w_sample hdyn P_w hMom
  have h2 := mul_le_mul_of_nonneg_left hdw
    (Matrix.l1OpNorm_nonneg
      (slsResolvent T A B A_hat B_hat Φ_x Φ_u * slsResponse Φ_x Φ_u *
        Matrix.blockDownshift T (Fin n) ℝ))
  have hshift : wassersteinDist1 P_emp P_cl ≤ ε := by linarith
  let hCLM := matrixToL1CLM (slsResolvent T A B A_hat B_hat Φ_x Φ_u * slsResponse Φ_x Φ_u)
  have hMom_cl : TauCeti.HasFiniteMoment 1 P_cl := by
    rw [hP_cl_def, closedLoopLaw_def]
    exact hMom.map (fun y ↦ measurable_const.edist measurable_id)
      hCLM.continuous.measurable hCLM.lipschitzWith
  have hMom_emp : TauCeti.HasFiniteMoment 1 P_emp := by
    rw [hP_emp_def, predictiveEmpiricalLaw_def]
    exact hasFiniteMoment_empirical _
  have hne_top : TauCeti.wassersteinEDist 1 P_emp P_cl ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hMom_emp).mp hMom_cl
  have hmem : P_cl ∈ wassersteinBall P_emp ε := by
    rw [mem_wassersteinBall_iff]
    refine ⟨inferInstance, (memLp_id_one_iff_hasFiniteMoment P_cl).mpr hMom_cl, ?_⟩
    rw [← ENNReal.ofReal_toReal hne_top, ← wassersteinDist1_def]
    exact ENNReal.ofReal_le_ofReal hshift
  refine ⟨hmem, fun hFeas ↦ ?_⟩
  rw [isDRFeasible_iff] at hFeas
  refine ⟨?_, (hFeas.2.2 P_cl hmem).2⟩
  rw [trueClosedLoopCost_def, drWorstCaseCost_def]
  exact le_csSup hFeas.2.1 ⟨P_cl, hmem, rfl⟩

/-- **Theorem 2 (Finite-sample Guarantees,
`sections/SLS_distribution_shift.tex`, lines 93–123)**: for $n T > 2$, $a > 1$, $b > 0$, and
light-tail bound $\mathscr{E}_{a,b}$, there exist positive constants $c_1 > 1$ and $c_2 > 0$
depending only on $(n, T, a, b, \mathscr{E}_{a,b})$ such that for every failure probability
$\eta > 0$, sample size $N \ge 1$, disturbance law $P_w$ satisfying Assumption 2, and any
(fixed or data-dependent) response family $\omega \mapsto (\tilde{\Phi}_x(\omega),
\tilde{\Phi}_u(\omega))$ and radius $\omega \mapsto \varepsilon(\omega)$ satisfying the radius lower
bound with `kappaConfidence c₁ c₂ n T a η N`, we have:
1. $\mathbb{P}^N\{\tilde{\Phi}(\omega) \text{ causal} \Rightarrow
   \mathbb{P}_{\tilde{\pi}}^{\mathcal{M}} \in
   \mathcal{B}^{\varepsilon(\omega)}(\bar{\mathbb{P}}_{\tilde{\pi}}^{\hat{\mathcal{M}}})\}
   \ge 1 - \eta$,
2. $\mathbb{P}^N\{\tilde{\Phi}(\omega) \text{ DR-feasible} \Rightarrow
   J(\tilde{\pi}(\omega)) \le \hat{J}^{DR}(\tilde{\pi}(\omega))\} \ge 1 - \eta$,
3. $\mathbb{P}^N\{\tilde{\Phi}(\omega) \text{ DR-feasible} \Rightarrow
   \mathrm{CVaR}_{1-\beta}^{\mathbb{P}_{\tilde{\pi}(\omega)}^{\mathcal{M}}}(g) \le 0\}
   \ge 1 - \eta$. -/
theorem finiteSample_guarantees {T n m : ℕ} (hdim : 2 < n * T)
    {a b E_ab : ℝ} (ha : 1 < a) (hb : 0 < b) :
    ∃ c₁ c₂ : ℝ, 1 < c₁ ∧ 0 < c₂ ∧
      ∀ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
        (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
        (x₀ : Fin n → ℝ)
        (P_w : Measure (L1Space (NoiseIdx T n))) [IsProbabilityMeasure P_w],
        Integrable (fun w ↦ Real.exp (b * ‖w‖ ^ a)) (liftedDisturbanceLaw x₀ P_w) →
        lightTailMoment a b (liftedDisturbanceLaw x₀ P_w) ≤ E_ab →
        ∀ (N : ℕ) [NeZero N] {η β : ℝ}, 0 < η →
          ∀ (x_sample : (Fin N → L1Space (NoiseIdx T n)) → Fin N → Fin (T + 1) → Fin n → ℝ)
            (u_sample : (Fin N → L1Space (NoiseIdx T n)) → Fin N → Fin (T + 1) → Fin m → ℝ)
            (Φ_x : (Fin N → L1Space (NoiseIdx T n)) → Matrix (StateIdx T n) (StateIdx T n) ℝ)
            (Φ_u : (Fin N → L1Space (NoiseIdx T n)) → Matrix (InputIdx T m) (StateIdx T n) ℝ)
            (ε : (Fin N → L1Space (NoiseIdx T n)) → ℝ)
            (h g : L1Space (TrajIdx T n m) → ℝ),
            (∀ ω i, x_sample ω i 0 = x₀ ∧
              ∀ k : Fin T,
                x_sample ω i k.succ =
                  A *ᵥ x_sample ω i k.castSucc + B *ᵥ u_sample ω i k.castSucc +
                    fun j ↦ (WithLp.ofLp (ω i) : _ → ℝ) (k, j)) →
            (∀ ω,
              (1 / (N : ℝ)) * ∑ i : Fin N,
                ‖toL1 ((slsResolvent T A B A_hat B_hat (Φ_x ω) (Φ_u ω) *
                  slsResponse (Φ_x ω) (Φ_u ω) * Matrix.blockDownshift T (Fin n) ℝ *
                  modelMismatchMatrix T A B A_hat B_hat) *ᵥ
                  (predictedTrajectory A_hat B_hat (Φ_x ω) (Φ_u ω)
                    (x_sample ω i) (u_sample ω i) -
                    stackStateInput (x_sample ω i) (u_sample ω i)))‖ +
              (slsResolvent T A B A_hat B_hat (Φ_x ω) (Φ_u ω) *
                slsResponse (Φ_x ω) (Φ_u ω) * Matrix.blockDownshift T (Fin n) ℝ).l1OpNorm *
                kappaConfidence c₁ c₂ n T a η N ≤ ε ω) →
            1 - η ≤
              (Measure.pi fun _ : Fin N ↦ P_w).real
                {ω | (Φ_x ω).IsBlockLowerTriangular → (Φ_u ω).IsBlockLowerTriangular →
                  closedLoopLaw T A B A_hat B_hat (Φ_x ω) (Φ_u ω)
                    (liftedDisturbanceLaw x₀ P_w) ∈
                    wassersteinBall (predictiveEmpiricalLaw A_hat B_hat (Φ_x ω) (Φ_u ω)
                      (x_sample ω) (u_sample ω)) (ε ω)} ∧
            1 - η ≤
              (Measure.pi fun _ : Fin N ↦ P_w).real
                {ω | IsDRFeasible A_hat B_hat (x_sample ω) (u_sample ω)
                    (ε ω) β h g (Φ_x ω) (Φ_u ω) →
                  trueClosedLoopCost T A B A_hat B_hat (Φ_x ω) (Φ_u ω)
                    (liftedDisturbanceLaw x₀ P_w) h ≤
                    drWorstCaseCost A_hat B_hat (x_sample ω) (u_sample ω)
                      (ε ω) h (Φ_x ω) (Φ_u ω)} ∧
            1 - η ≤
              (Measure.pi fun _ : Fin N ↦ P_w).real
                {ω | IsDRFeasible A_hat B_hat (x_sample ω) (u_sample ω)
                    (ε ω) β h g (Φ_x ω) (Φ_u ω) →
                  cvar1Sub β (closedLoopLaw T A B A_hat B_hat (Φ_x ω) (Φ_u ω)
                    (liftedDisturbanceLaw x₀ P_w)) g ≤ 0} := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hfg⟩ := fournier_guillin_disturbance_rate hdim ha hb
  refine ⟨c₁, c₂, hc₁, hc₂,
    fun A B A_hat B_hat x₀ P_w _ hInt hMomB N _ {η β} hη
      x_sample u_sample Φ_x Φ_u ε h g hdyn hε ↦ ?_⟩
  by_cases hηc : c₁ ≤ η
  · have hneg : 1 - η < 0 := by linarith
    exact ⟨hneg.le.trans ENNReal.toReal_nonneg,
      hneg.le.trans ENNReal.toReal_nonneg,
      hneg.le.trans ENNReal.toReal_nonneg⟩
  · have hηc' : η < c₁ := lt_of_not_ge hηc
    set κ := kappaConfidence c₁ c₂ n T a η N with hκ_def
    have hdim2 : 2 ≤ n * T := by omega
    have hκ_cal : κ = MeasureTheory.fournierGuillinCalibrationRadius c₁ c₂ (n * T) a η N :=
      kappaConfidence_eq_calibrationRadius c₁ c₂ hdim2 a η N
    have hκ_pos : 0 < κ := by
      rw [hκ_cal]
      exact MeasureTheory.fournierGuillinCalibrationRadius_pos hη hηc' hc₂ (NeZero.pos N)
    have hMom_bw : TauCeti.HasFiniteMoment 1 (liftedDisturbanceLaw x₀ P_w) :=
      hasFiniteMoment_one_of_lightTail ha hb hInt
    have hMom_Pw : TauCeti.HasFiniteMoment 1 P_w := by
      rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top one_ne_zero ENNReal.one_ne_top 0]
      simp only [ENNReal.toReal_one, ENNReal.rpow_one]
      have hbw := (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
        one_ne_zero ENNReal.one_ne_top (prependInitL1 x₀ 0) (liftedDisturbanceLaw x₀ P_w)).mp
        hMom_bw
      simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hbw
      rw [liftedDisturbanceLaw_def,
        lintegral_map (f := fun y ↦ edist (prependInitL1 x₀ 0) y)
          (measurable_const.edist measurable_id)
          (isometry_prependInitL1 x₀).continuous.measurable] at hbw
      have heq_ed : (∫⁻ w : L1Space (NoiseIdx T n), edist 0 w ∂P_w) =
          ∫⁻ w : L1Space (NoiseIdx T n),
            edist (prependInitL1 x₀ 0) (prependInitL1 x₀ w) ∂P_w :=
        lintegral_congr fun w ↦ ((isometry_prependInitL1 x₀).edist_eq 0 w).symm
      rw [heq_ed]
      exact hbw
    let GoodW : Set (Fin N → L1Space (NoiseIdx T n)) :=
      {ω | wassersteinDist1
        (trueEmpiricalDisturbanceLaw (fun i ↦
          stackDisturbance x₀ (fun k j ↦ (WithLp.ofLp (ω i) : _ → ℝ) (k, j))))
        (liftedDisturbanceLaw x₀ P_w) ≤ κ}
    have hGoodW_eq :
        GoodW = {ω | TauCeti.wassersteinEDist 1 P_w
          (TauCeti.Probability.empiricalMeasureOfFintype ω :
            Measure (L1Space (NoiseIdx T n))) ≤ ENNReal.ofReal κ} := by
      ext ω
      simp only [GoodW, Set.mem_ofPred_eq, wassersteinDist1_def,
        wassersteinEDist_trueEmpirical_lifted_eq]
      rw [TauCeti.wassersteinEDist_comm measurable_edist 1 _ P_w]
      have hne_top :
          TauCeti.wassersteinEDist 1 P_w
            (TauCeti.Probability.empiricalMeasureOfFintype ω :
              Measure (L1Space (NoiseIdx T n))) ≠ ⊤ :=
        (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
          measurable_edist hMom_Pw).mp (hasFiniteMoment_empirical ω)
      constructor
      · intro hle
        rw [← ENNReal.ofReal_toReal hne_top]
        exact ENNReal.ofReal_le_ofReal hle
      · exact ENNReal.toReal_le_of_le_ofReal hκ_pos.le
    have hGoodW_meas : MeasurableSet GoodW := by
      rw [hGoodW_eq]
      exact MeasureTheory.measurableSet_wassersteinEDist_empirical_le hMom_Pw hκ_pos.le
    have hGoodW_compl_le :
        (Measure.pi fun _ : Fin N ↦ P_w).real GoodWᶜ ≤ η := by
      have hsub_ge : GoodWᶜ ⊆
          {ω | κ ≤ wassersteinDist1
            (trueEmpiricalDisturbanceLaw (fun i ↦
              stackDisturbance x₀ (fun k j ↦ (WithLp.ofLp (ω i) : _ → ℝ) (k, j))))
            (liftedDisturbanceLaw x₀ P_w)} := by
        intro ω hω
        simp only [GoodW, Set.mem_compl_iff, Set.mem_ofPred_eq] at hω ⊢
        exact (lt_of_not_ge hω).le
      have htail := (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub_ge)).trans
        (hfg x₀ P_w hInt hMomB N hκ_pos)
      have hcal_eq := MeasureTheory.fournierGuillinTailBound_calibrationRadius_eq
        (p := n * T) hη hηc'.le hc₂ (zero_lt_one.trans ha) (NeZero.pos N)
      rw [← hκ_cal] at hcal_eq
      split_ifs at htail with hκ1
      · rw [MeasureTheory.fournierGuillinTailBound_of_le_one hκ1,
          max_eq_left hdim2] at hcal_eq
        exact htail.trans_eq hcal_eq
      · rw [MeasureTheory.fournierGuillinTailBound_of_one_lt (lt_of_not_ge hκ1)] at hcal_eq
        exact htail.trans_eq hcal_eq
    have hGoodW_prob : 1 - η ≤ (Measure.pi fun _ : Fin N ↦ P_w).real GoodW := by
      have hsum :
          (Measure.pi fun _ : Fin N ↦ P_w).real GoodW +
            (Measure.pi fun _ : Fin N ↦ P_w).real GoodWᶜ = 1 := by
        simpa [Measure.real, ENNReal.toReal_add (measure_ne_top _ GoodW)
          (measure_ne_top _ GoodWᶜ)] using
          congrArg ENNReal.toReal (measure_add_measure_compl hGoodW_meas
            (μ := Measure.pi fun _ : Fin N ↦ P_w))
      linarith
    have hpointwise : ∀ ω ∈ GoodW,
        ((Φ_x ω).IsBlockLowerTriangular → (Φ_u ω).IsBlockLowerTriangular →
          closedLoopLaw T A B A_hat B_hat (Φ_x ω) (Φ_u ω) (liftedDisturbanceLaw x₀ P_w) ∈
            wassersteinBall (predictiveEmpiricalLaw A_hat B_hat (Φ_x ω) (Φ_u ω)
              (x_sample ω) (u_sample ω)) (ε ω)) ∧
        (IsDRFeasible A_hat B_hat (x_sample ω) (u_sample ω) (ε ω) β h g (Φ_x ω) (Φ_u ω) →
          trueClosedLoopCost T A B A_hat B_hat (Φ_x ω) (Φ_u ω)
            (liftedDisturbanceLaw x₀ P_w) h ≤
            drWorstCaseCost A_hat B_hat (x_sample ω) (u_sample ω) (ε ω) h (Φ_x ω) (Φ_u ω) ∧
          cvar1Sub β (closedLoopLaw T A B A_hat B_hat (Φ_x ω) (Φ_u ω)
            (liftedDisturbanceLaw x₀ P_w)) g ≤ 0) := by
      intro ω hω
      refine ⟨fun hΦx hΦu ↦ ?_, fun hFeas ↦ ?_⟩
      · exact (closedLoopLaw_mem_wassersteinBall_and_guarantees_of_le (β := β) A B A_hat B_hat
          hΦx hΦu x₀ (x_sample ω) (u_sample ω)
          (fun i k j ↦ (WithLp.ofLp (ω i) : _ → ℝ) (k, j))
          (hdyn ω) P_w hMom_bw hω (hε ω) h g).1
      · have hAch := (isDRFeasible_iff A_hat B_hat (x_sample ω) (u_sample ω) (ε ω) β h g
          (Φ_x ω) (Φ_u ω)).mp hFeas |>.1
        exact (closedLoopLaw_mem_wassersteinBall_and_guarantees_of_le A B A_hat B_hat
          hAch.1 hAch.2.1 x₀ (x_sample ω) (u_sample ω)
          (fun i k j ↦ (WithLp.ofLp (ω i) : _ → ℝ) (k, j))
          (hdyn ω) P_w hMom_bw hω (hε ω) h g).2 hFeas
    refine ⟨hGoodW_prob.trans (ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono fun ω hω ↦ (hpointwise ω hω).1)),
      hGoodW_prob.trans (ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono fun ω hω hF ↦ ((hpointwise ω hω).2 hF).1)),
      hGoodW_prob.trans (ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono fun ω hω hF ↦ ((hpointwise ω hω).2 hF).2))⟩

end Papers.arxiv_2405_18142
