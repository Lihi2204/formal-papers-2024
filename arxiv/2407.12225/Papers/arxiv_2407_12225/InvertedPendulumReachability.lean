module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saber Jafarpour, Zishun Liu, Yongxin Chen,
   "Probabilistic Reachability Analysis of Stochastic Control Systems", arXiv:2407.12225 (v1),
   https://arxiv.org/abs/2407.12225v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
public import Papers.arxiv_2407_12225.DeterministicReachability
public import Papers.arxiv_2407_12225.ProbabilisticReachability
public import Papers.arxiv_2407_12225.WeightedDeviation

import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.MultiDriverIto
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.TimeAverage

/-!
# Stochastic Inverted Pendulum Probabilistic Reachability (`arXiv:2407.12225v1`, Section VIII-B)

Formalizes the stochastic inverted pendulum case study (`\eqref{sys: SP}`,
`\eqref{eq:ip-determine}`, `main.tex:887-961`) of Jafarpour, Liu, and Chen (`arXiv:2407.12225v1`):
1. Regularity, global Lipschitz bound (`K = 51`), and equilibrium trajectory for `pendulumDrift`.
2. Genuine strong continuous `IsStochTrajectory` witness on `MultiWienerSpace (Fin 1)` via
   additive-noise Picard reduction.
3. Contraction-based weighted `δ`-PRS and concrete `t ∈ {1, 2, 4}` non-vacuity (`δ = 1/1000`,
   `ε = 1/16`) using `pendulumWeightP` (`c = -1/2`, `σ = 0.113`).
4. Repaired transformed interval-based `δ`-PRS via `pendulumTransformT` and
   `pendulumTransformTInv`, explicit monotone inclusion functions
   `(pendulumTransformedInclLow, pendulumTransformedInclHigh)`, global embedding trajectory
   existence on the repaired box `y_rep`, and `t ∈ {1, 2, 4}` non-vacuity.

## Source correspondence & errata

* `main.tex` (`arXiv:2407.12225v1`, Section VIII-B, lines 887–961).
* Uses `pendulum_transformed_init_subset_repaired` correcting the `1.04 * (π / 10)` vs
  `π / 10 + 1 / 25` erratum (`pendulum_transformed_init_counterexample`).
-/

public section
noncomputable section

open Filter Function MeasureTheory Matrix ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal Pointwise Topology

namespace Papers.arxiv_2407_12225

private abbrev Euc2 := EuclideanSpace ℝ (Fin 2)
private abbrev Euc0 := EuclideanSpace ℝ (Fin 0)

/-! ### 1. Regularity, Global Lipschitz Bound, and Equilibrium of `pendulumDrift` -/

private lemma norm_fin_two_le_abs_sum (v : Euc2) : ‖v‖ ≤ |v.ofLp 0| + |v.ofLp 1| := by
  refine le_of_sq_le_sq ?_ (add_nonneg (abs_nonneg _) (abs_nonneg _))
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs]
  nlinarith [sq_abs (v.ofLp 0), sq_abs (v.ofLp 1), abs_nonneg (v.ofLp 0), abs_nonneg (v.ofLp 1)]

private lemma continuous_toLp_fin (n : ℕ) :
    Continuous (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.continuous

private lemma continuous_ofLp_coord {n : ℕ} (i : Fin n) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

/-- Joint continuity of the inverted pendulum drift `pendulumDrift`. -/
theorem continuous_pendulumDrift :
    Continuous (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 0) × ℝ≥0 ↦
      pendulumDrift q.1 q.2.1 q.2.2) := by
  have hfun : (fun q : Euc2 × Euc0 × ℝ≥0 ↦ pendulumDrift q.1 q.2.1 q.2.2) =
      fun q ↦ WithLp.toLp 2 fun i : Fin 2 ↦
        if i = 0 then q.1.ofLp 1
        else 10 * Real.sin (q.1.ofLp 0) - 20 * q.1.ofLp 0 - 20 * q.1.ofLp 1 := by
    ext q i; fin_cases i <;> simp [pendulumDrift_def]
  rw [hfun]; refine (continuous_toLp_fin 2).comp (continuous_pi_iff.mpr fun i ↦ ?_)
  have h0 : Continuous (fun q : Euc2 × Euc0 × ℝ≥0 ↦ q.1.ofLp 0) :=
    (continuous_ofLp_coord 0).comp continuous_fst
  have h1 : Continuous (fun q : Euc2 × Euc0 × ℝ≥0 ↦ q.1.ofLp 1) :=
    (continuous_ofLp_coord 1).comp continuous_fst
  fin_cases i
  · exact h1
  · exact ((Real.continuous_sin.comp h0).const_mul 10).sub (h0.const_mul 20) |>.sub
      (h1.const_mul 20)

/-- Joint continuity of the spatial Fréchet derivative `D_x f(x, u, t)` of `pendulumDrift`. -/
theorem continuous_fderiv_pendulumDrift :
    Continuous (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 0) × ℝ≥0 ↦
      fderiv ℝ (fun z ↦ pendulumDrift z q.2.1 q.2.2) q.1) := by
  have hfun : (fun q : Euc2 × Euc0 × ℝ≥0 ↦ fderiv ℝ (fun z ↦ pendulumDrift z q.2.1 q.2.2) q.1) =
      fun q ↦ Matrix.toLpCLM 2 (Matrix.of ![![(0 : ℝ), 1],
        ![10 * Real.cos (q.1.ofLp 0) - 20, -20]]) := by
    ext1 q; rw [← toLpCLM_jacobianMatrix, jacobianMatrix_pendulumDrift]
  rw [hfun]
  refine (Matrix.continuous_toLpCLM 2).comp (continuous_pi_iff.mpr fun i ↦
    continuous_pi_iff.mpr fun j ↦ ?_)
  have h0 : Continuous (fun q : Euc2 × Euc0 × ℝ≥0 ↦ q.1.ofLp 0) :=
    (continuous_ofLp_coord 0).comp continuous_fst
  simp only [Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> dsimp
  · exact continuous_const
  · exact continuous_const
  · exact ((Real.continuous_cos.comp h0).const_mul 10).sub continuous_const
  · exact continuous_const

/-- Global spatial Lipschitz bound `LipschitzWith 51` for `pendulumDrift`. -/
theorem lipschitzWith_pendulumDrift (u : EuclideanSpace ℝ (Fin 0)) (t : ℝ≥0) :
    LipschitzWith 51 (fun z ↦ pendulumDrift z u t) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hx0 : |x.ofLp 0 - y.ofLp 0| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
  have hx1 : |x.ofLp 1 - y.ofLp 1| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 1
  have hsin : |Real.sin (x.ofLp 0) - Real.sin (y.ofLp 0)| ≤ |x.ofLp 0 - y.ofLp 0| := by
    simpa [Real.dist_eq, NNReal.coe_one, one_mul] using
      Real.lipschitzWith_sin.dist_le_mul (x.ofLp 0) (y.ofLp 0)
  have h0 : |(pendulumDrift x u t - pendulumDrift y u t).ofLp 0| ≤ ‖x - y‖ := by
    simpa [PiLp.sub_apply, pendulumDrift_ofLp_zero] using hx1
  have h1 : |(pendulumDrift x u t - pendulumDrift y u t).ofLp 1| ≤ 50 * ‖x - y‖ := by
    rw [show (pendulumDrift x u t - pendulumDrift y u t).ofLp 1 =
        10 * (Real.sin (x.ofLp 0) - Real.sin (y.ofLp 0)) -
          20 * (x.ofLp 0 - y.ofLp 0) - 20 * (x.ofLp 1 - y.ofLp 1) by
      simp only [PiLp.sub_apply, pendulumDrift_ofLp_one]; ring]
    have htri := (abs_sub (10 * (Real.sin (x.ofLp 0) - Real.sin (y.ofLp 0)) -
        20 * (x.ofLp 0 - y.ofLp 0)) (20 * (x.ofLp 1 - y.ofLp 1))).trans
      (add_le_add (abs_sub (10 * (Real.sin (x.ofLp 0) - Real.sin (y.ofLp 0)))
        (20 * (x.ofLp 0 - y.ofLp 0))) le_rfl)
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10),
      abs_of_pos (by norm_num : (0 : ℝ) < 20)] at htri
    linarith [htri, hsin, hx0, hx1]
  exact (norm_fin_two_le_abs_sum _).trans (by push_cast; linarith)

/-- Equilibrium trajectory `x_t ≡ 0` solves `\eqref{eq:ip-determine}` from `x₀ = 0`. -/
theorem isDetTrajectory_pendulum_zero :
    IsDetTrajectory pendulumDrift (fun _ ↦ 0) 0 (fun _ ↦ 0) := by
  have hf0 : ∀ s : ℝ≥0, pendulumDrift 0 0 s = 0 := fun s ↦ by ext i; fin_cases i <;> simp
  rw [isDetTrajectory_iff]
  refine ⟨rfl, continuous_const, fun T ↦ integrableOn_zero.congr_fun (fun s _ ↦ (hf0 s).symm)
    measurableSet_Iic, fun t ↦ by simp [hf0]⟩

/-! ### 2. Strong Continuous Solution Witness on `MultiWienerSpace (Fin 1)` -/

private noncomputable def pendulumPicard (x₀ : Euc2) (z : ℝ≥0 → Euc2) : ℕ → ℝ≥0 → Euc2
  | 0 => fun _ ↦ x₀
  | n + 1 => fun t ↦ x₀ + ∫ s in (0 : ℝ)..(t : ℝ),
      pendulumDrift (pendulumPicard x₀ z n s.toNNReal + z s.toNNReal) 0 s.toNNReal

private lemma continuous_pendulumDrift_comp {g z : ℝ≥0 → Euc2} (hg : Continuous g)
    (hz : Continuous z) :
    Continuous (fun s : ℝ ↦ pendulumDrift (g s.toNNReal + z s.toNNReal) 0 s.toNNReal) :=
  continuous_pendulumDrift.comp (((hg.comp continuous_real_toNNReal).add
    (hz.comp continuous_real_toNNReal)).prodMk (continuous_const.prodMk continuous_real_toNNReal))

private lemma continuous_pendulumPicard (x₀ : Euc2) {z : ℝ≥0 → Euc2} (hz : Continuous z) :
    ∀ n : ℕ, Continuous (pendulumPicard x₀ z n)
  | 0 => continuous_const
  | n + 1 => by
    have hcont := continuous_pendulumDrift_comp (continuous_pendulumPicard x₀ hz n) hz
    exact continuous_const.add ((intervalIntegral.continuous_primitive
      (fun a b ↦ hcont.intervalIntegrable (μ := volume) a b) 0).comp NNReal.continuous_coe)

private lemma pendulumPicard_step_bound (x₀ : Euc2) {z : ℝ≥0 → Euc2} (hz : Continuous z)
    (T : ℝ≥0) : ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ≥0) T,
      ‖pendulumPicard x₀ z (n + 1) t - pendulumPicard x₀ z n t‖ ≤
        M * 51 ^ n * (t : ℝ) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_pendulumDrift_comp (continuous_const (y := x₀)) hz).continuousOn
  refine ⟨max M₀ 0, le_max_right M₀ 0, fun n ↦ ?_⟩
  induction n with
  | zero =>
    intro t ht
    rw [show pendulumPicard x₀ z 1 t - pendulumPicard x₀ z 0 t =
      ∫ s in (0 : ℝ)..(t : ℝ), pendulumDrift (x₀ + z s.toNNReal) 0 s.toNNReal by
        simp [pendulumPicard]]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (t : ℝ))
      (C := max M₀ 0) fun s hs ↦ by
      rw [uIoc_of_le t.coe_nonneg] at hs
      exact (hM₀ s ⟨hs.1.le, hs.2.trans (NNReal.coe_le_coe.mpr ht.2)⟩).trans (le_max_left M₀ 0)
    rw [sub_zero, abs_of_nonneg t.coe_nonneg] at hle
    simpa [Nat.factorial_one, pow_zero, pow_one, mul_one, div_one] using hle
  | succ n ih =>
    intro t ht
    have hc1 := continuous_pendulumPicard x₀ hz (n + 1)
    have hc0 := continuous_pendulumPicard x₀ hz n
    have hi1 := (continuous_pendulumDrift_comp hc1 hz).intervalIntegrable (μ := volume) 0 (t : ℝ)
    have hi0 := (continuous_pendulumDrift_comp hc0 hz).intervalIntegrable (μ := volume) 0 (t : ℝ)
    have hdiff_eq : pendulumPicard x₀ z (n + 2) t - pendulumPicard x₀ z (n + 1) t =
        ∫ s in (0 : ℝ)..(t : ℝ),
          (pendulumDrift (pendulumPicard x₀ z (n + 1) s.toNNReal + z s.toNNReal) 0 s.toNNReal -
            pendulumDrift (pendulumPicard x₀ z n s.toNNReal + z s.toNNReal) 0 s.toNNReal) := by
      change (x₀ + ∫ s in (0 : ℝ)..(t : ℝ),
          pendulumDrift (pendulumPicard x₀ z (n + 1) s.toNNReal + z s.toNNReal) 0 s.toNNReal) -
        (x₀ + ∫ s in (0 : ℝ)..(t : ℝ),
          pendulumDrift (pendulumPicard x₀ z n s.toNNReal + z s.toNNReal) 0 s.toNNReal) = _
      rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hi1 hi0]
    rw [hdiff_eq]
    have hC : ∫ s in (0 : ℝ)..(t : ℝ),
        (max M₀ 0 * 51 ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) * s ^ (n + 1) =
        max M₀ 0 * 51 ^ (n + 1) * (t : ℝ) ^ (n + 2) / (Nat.factorial (n + 2) : ℝ) := by
      rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _),
        sub_zero, show (Nat.factorial (n + 2) : ℝ) = (n + 2 : ℝ) * (Nat.factorial (n + 1) : ℝ) by
          rw [Nat.factorial_succ]; push_cast; ring]
      simp only [div_eq_mul_inv, mul_inv]; push_cast; ring
    refine (intervalIntegral.norm_integral_le_integral_norm t.coe_nonneg).trans
      ((intervalIntegral.integral_mono_on t.coe_nonneg
        (((continuous_pendulumDrift_comp hc1 hz).sub
          (continuous_pendulumDrift_comp hc0 hz)).norm.intervalIntegrable 0 (t : ℝ))
        ((continuous_const.mul (continuous_pow (n + 1))).intervalIntegrable 0 (t : ℝ))
        fun s hs ↦ ?_).trans_eq hC)
    have hlip := (lipschitzWith_pendulumDrift 0 s.toNNReal).dist_le_mul
      (pendulumPicard x₀ z (n + 1) s.toNNReal + z s.toNNReal)
      (pendulumPicard x₀ z n s.toNNReal + z s.toNNReal)
    simp only [dist_eq_norm, add_sub_add_right_eq_sub, NNReal.coe_ofNat] at hlip
    have hih := ih s.toNNReal
      ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans (NNReal.coe_le_coe.mpr ht.2))⟩
    rw [Real.coe_toNNReal s hs.1] at hih
    refine hlip.trans ((mul_le_mul_of_nonneg_left hih (by positivity)).trans_eq ?_)
    simp only [Pi.mul_apply, pow_succ]; ring

private noncomputable def pendulumPathwiseSol (x₀ : Euc2) (z : ℝ≥0 → Euc2) (t : ℝ≥0) : Euc2 :=
  limUnder atTop (fun n ↦ pendulumPicard x₀ z n t)

private lemma tendstoUniformlyOn_pendulumPicard (x₀ : Euc2) {z : ℝ≥0 → Euc2} (hz : Continuous z)
    (T : ℝ≥0) : TendstoUniformlyOn (pendulumPicard x₀ z) (pendulumPathwiseSol x₀ z) atTop
      (Set.Icc 0 T) := by
  obtain ⟨M, hM, hstep⟩ := pendulumPicard_step_bound x₀ hz T
  let a : ℕ → ℝ := fun n ↦ (M / 51) * ((51 * (T : ℝ)) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ))
  have hdist : ∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ≥0) T,
      dist (pendulumPicard x₀ z n t) (pendulumPicard x₀ z (n + 1) t) ≤ a n := fun n t ht ↦ by
    rw [dist_comm, dist_eq_norm]
    refine (hstep n t ht).trans ?_
    have htT : (t : ℝ) ^ (n + 1) ≤ (T : ℝ) ^ (n + 1) :=
      pow_le_pow_left₀ t.coe_nonneg (NNReal.coe_le_coe.mpr ht.2) (n + 1)
    have hle : M * 51 ^ n * (t : ℝ) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) ≤
        M * 51 ^ n * (T : ℝ) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
      gcongr
    refine hle.trans_eq ?_; dsimp only [a]; rw [mul_pow, pow_succ (51 : ℝ) n]; ring
  have ha_sum : Summable a :=
    ((Real.summable_pow_div_factorial (51 * (T : ℝ))).comp_injective Nat.succ_injective).mul_left
      (M / 51)
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ≥0) T,
      Tendsto (fun n ↦ pendulumPicard x₀ z n t) atTop (𝓝 (pendulumPathwiseSol x₀ z t)) :=
    fun t ht ↦ (cauchySeq_of_summable_dist (Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg)
      (fun n ↦ hdist n t ht) ha_sum)).tendsto_limUnder
  have htri : ∀ {n m : ℕ}, n ≤ m → ∀ t ∈ Set.Icc (0 : ℝ≥0) T,
      dist (pendulumPicard x₀ z n t) (pendulumPicard x₀ z m t) ≤ ∑ k ∈ Finset.Ico n m, a k := by
    intro n m hnm t ht
    induction m, hnm using Nat.le_induction with
    | base => simp
    | succ m hnm ih =>
      rw [Finset.sum_Ico_succ_top hnm]
      exact (dist_triangle _ (pendulumPicard x₀ z m t) _).trans (add_le_add ih (hdist m t ht))
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  have hlim_tail : Tendsto (fun N ↦ ∑' k, a k - ∑ k ∈ Finset.range N, a k) atTop (𝓝 0) := by
    simpa only [sub_self] using
      (tendsto_const_nhds (x := ∑' k, a k)).sub ha_sum.hasSum.tendsto_sum_nat
  filter_upwards [hlim_tail.eventually (gt_mem_nhds hε)] with N hN t ht
  have hbound : ∀ m ≥ N, dist (pendulumPicard x₀ z N t) (pendulumPicard x₀ z m t) ≤
      ∑' k, a k - ∑ k ∈ Finset.range N, a k := fun m hm ↦ by
    refine (htri hm t ht).trans ?_; rw [Finset.sum_Ico_eq_sub _ hm]
    exact sub_le_sub_right
      (ha_sum.sum_le_tsum (Finset.range m) fun k _ ↦ by dsimp [a]; positivity) _
  rw [dist_comm]
  exact (le_of_tendsto (tendsto_const_nhds.dist (hpt t ht))
    (eventually_atTop.mpr ⟨N, hbound⟩)).trans_lt hN

private lemma pendulumPathwiseSol_solves (x₀ : Euc2) {z : ℝ≥0 → Euc2} (hz : Continuous z) :
    Continuous (pendulumPathwiseSol x₀ z) ∧ ∀ t : ℝ≥0,
      pendulumPathwiseSol x₀ z t = x₀ + ∫ s in (0 : ℝ)..(t : ℝ),
        pendulumDrift (pendulumPathwiseSol x₀ z s.toNNReal + z s.toNNReal) 0 s.toNNReal := by
  have hY_cont : Continuous (pendulumPathwiseSol x₀ z) := continuous_iff_continuousAt.mpr fun t ↦
    ((tendstoUniformlyOn_pendulumPicard x₀ hz (t + 1)).continuousOn (Frequently.of_forall fun n ↦
      (continuous_pendulumPicard x₀ hz n).continuousOn)).continuousAt
      (mem_of_superset (Iio_mem_nhds (lt_add_one t)) fun _ hs ↦ ⟨zero_le, le_of_lt hs⟩)
  refine ⟨hY_cont, fun t ↦ ?_⟩
  have hunif := tendstoUniformlyOn_pendulumPicard x₀ hz t
  have hint_conv : Tendsto
      (fun n ↦ ∫ s in (0 : ℝ)..(t : ℝ),
        pendulumDrift (pendulumPicard x₀ z n s.toNNReal + z s.toNNReal) 0 s.toNNReal) atTop
      (𝓝 (∫ s in (0 : ℝ)..(t : ℝ),
        pendulumDrift (pendulumPathwiseSol x₀ z s.toNNReal + z s.toNNReal) 0 s.toNNReal)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hpos : 0 < (51 : ℝ) * ((t : ℝ) + 1) := by positivity
    rw [Metric.tendstoUniformlyOn_iff] at hunif
    filter_upwards [hunif (ε / ((51 : ℝ) * ((t : ℝ) + 1))) (div_pos hε hpos)] with n hn
    have hin := (continuous_pendulumDrift_comp (continuous_pendulumPicard x₀ hz n)
      hz).intervalIntegrable (μ := volume) 0 (t : ℝ)
    have hiY :=
      (continuous_pendulumDrift_comp hY_cont hz).intervalIntegrable (μ := volume) 0 (t : ℝ)
    rw [dist_eq_norm, ← intervalIntegral.integral_sub hin hiY]
    have hnorm_le :=
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (t : ℝ))
      (C := 51 * (ε / ((51 : ℝ) * ((t : ℝ) + 1)))) fun s hs ↦ by
      rw [uIoc_of_le t.coe_nonneg] at hs
      have hlip := (lipschitzWith_pendulumDrift 0 s.toNNReal).dist_le_mul
        (pendulumPicard x₀ z n s.toNNReal + z s.toNNReal)
        (pendulumPathwiseSol x₀ z s.toNNReal + z s.toNNReal)
      simp only [dist_eq_norm, add_sub_add_right_eq_sub, NNReal.coe_ofNat] at hlip
      have hdist_s : ‖pendulumPicard x₀ z n s.toNNReal -
          pendulumPathwiseSol x₀ z s.toNNReal‖ ≤ ε / ((51 : ℝ) * ((t : ℝ) + 1)) := by
        rw [norm_sub_rev, ← dist_eq_norm]
        exact (hn s.toNNReal ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr hs.2⟩).le
      exact hlip.trans (mul_le_mul_of_nonneg_left hdist_s (by positivity))
    rw [sub_zero, abs_of_nonneg t.coe_nonneg] at hnorm_le
    exact hnorm_le.trans_lt (by
      calc 51 * (ε / ((51 : ℝ) * ((t : ℝ) + 1))) * (t : ℝ)
          = ε * ((51 * (t : ℝ)) / (51 * ((t : ℝ) + 1))) := by ring
        _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one hpos).mpr (by linarith)) hε
        _ = ε := mul_one ε)
  exact tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr (hunif.tendsto_at ⟨zero_le, le_rfl⟩))
    (tendsto_const_nhds.add hint_conv)

private lemma stronglyAdapted_pendulumPicard (x₀ : Euc2) :
    let v₀ : Euc2 := WithLp.toLp 2 ![0, (1 / 10 : ℝ)]
    let Z : ℝ≥0 → MultiWienerSpace (Fin 1) → Euc2 := fun t ω ↦ multiWienerCoord 0 t ω • v₀
    ∀ n : ℕ, StronglyAdapted (multiWienerFiltration (Fin 1))
      (fun t ω ↦ pendulumPicard x₀ (fun s ↦ Z s ω) n t) := by
  intro v₀ Z n
  have hZ_adap : StronglyAdapted (multiWienerFiltration (Fin 1)) Z := fun t ↦
    (adapted_multiWienerCoord (κ := Fin 1) 0 t).stronglyMeasurable.smul_const v₀
  have hZ_cont : ∀ ω, Continuous (fun t ↦ Z t ω) := fun ω ↦
    (continuous_multiWienerCoord 0 ω).smul continuous_const
  induction n with
  | zero => exact fun _ ↦ stronglyMeasurable_const
  | succ n ih =>
    have hadap : StronglyAdapted (multiWienerFiltration (Fin 1))
        (fun s ω ↦ pendulumDrift (pendulumPicard x₀ (fun r ↦ Z r ω) n s + Z s ω) 0 s) :=
      fun s ↦ ((lipschitzWith_pendulumDrift 0 s).continuous).comp_stronglyMeasurable
        ((ih s).add (hZ_adap s))
    have hprog : IsStronglyProgressive (multiWienerFiltration (Fin 1))
        (fun s ω ↦ pendulumDrift (pendulumPicard x₀ (fun r ↦ Z r ω) n s + Z s ω) 0 s) :=
      StronglyAdapted.isStronglyProgressive_of_isRightContinuous hadap fun ω ↦
        (continuous_pendulumDrift.comp (((continuous_pendulumPicard x₀ (hZ_cont ω) n).add
          (hZ_cont ω)).prodMk (continuous_const.prodMk continuous_id))).isRightContinuous
    intro t; exact stronglyMeasurable_const.add (hprog.stronglyAdapted_timeIntegral t)

/-- Genuine strong continuous `IsStochTrajectory` witness for the stochastic inverted pendulum
`\eqref{sys: SP}` on `MultiWienerSpace (Fin 1)` for any initial condition `x₀`. -/
theorem exists_pendulum_stochTrajectory (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ X : ℝ≥0 → MultiWienerSpace (Fin 1) → EuclideanSpace ℝ (Fin 2),
      IsStochTrajectory (isFilteredIndepPreBrownian_multiWiener (Fin 1))
        pendulumDrift pendulumDiffusion (fun _ ↦ 0) x₀ X := by
  let hW := isFilteredIndepPreBrownian_multiWiener (Fin 1)
  let ℱ := multiWienerFiltration (Fin 1); let P_meas := multiWienerMeasure (Fin 1)
  let v₀ : Euc2 := WithLp.toLp 2 ![0, (1 / 10 : ℝ)]
  let Z : ℝ≥0 → MultiWienerSpace (Fin 1) → Euc2 := fun t ω ↦ multiWienerCoord 0 t ω • v₀
  let Y : ℝ≥0 → MultiWienerSpace (Fin 1) → Euc2 :=
    fun t ω ↦ pendulumPathwiseSol x₀ (fun s ↦ Z s ω) t
  let X : ℝ≥0 → MultiWienerSpace (Fin 1) → Euc2 := fun t ω ↦ Y t ω + Z t ω
  have hZ_cont : ∀ ω, Continuous (fun t ↦ Z t ω) := fun ω ↦
    (continuous_multiWienerCoord 0 ω).smul continuous_const
  have hZ_adap : StronglyAdapted ℱ Z := fun t ↦
    (adapted_multiWienerCoord (κ := Fin 1) 0 t).stronglyMeasurable.smul_const v₀
  have hY_sol : ∀ ω, Continuous (fun t ↦ Y t ω) ∧ ∀ t : ℝ≥0, Y t ω = x₀ +
      ∫ s in (0 : ℝ)..(t : ℝ), pendulumDrift (X s.toNNReal ω) 0 s.toNNReal := fun ω ↦ by
    simpa only [X, Y] using pendulumPathwiseSol_solves x₀ (hZ_cont ω)
  have hY_adap : StronglyAdapted ℱ Y := fun t ↦ by
    let _ : MeasurableSpace (MultiWienerSpace (Fin 1)) := ℱ t
    exact stronglyMeasurable_of_tendsto atTop (fun n ↦ stronglyAdapted_pendulumPicard x₀ n t)
      (tendsto_pi_nhds.mpr fun ω ↦ (tendstoUniformlyOn_pendulumPicard x₀ (hZ_cont ω) t).tendsto_at
        ⟨zero_le, le_rfl⟩)
  have hX_cont : ∀ ω, Continuous (fun t ↦ X t ω) := fun ω ↦ (hY_sol ω).1.add (hZ_cont ω)
  have hc_drv : ∀ j : Fin 1, ∀ᵐ ω ∂P_meas, Continuous (fun t ↦ multiWienerCoord j t ω) :=
    fun j ↦ Eventually.of_forall (continuous_multiWienerCoord j)
  have hcoord_lbi (i : Fin 2) (j : Fin 1) :
      LocallyBrownianIntegrable ℱ P_meas (fun s ω ↦ pendulumDiffusion s (X s ω) i j) := by
    rw [show (fun s ω ↦ pendulumDiffusion s (X s ω) i j) = fun _ _ ↦ pendulumDiffusion 0 0 i j from
      by ext s ω; simp only [pendulumDiffusion_def]]
    exact (locallyBrownianIntegrable_const_iff (ℱ := ℱ) (P := P_meas)
      (ξ := fun _ ↦ pendulumDiffusion 0 0 i j)).mpr stronglyMeasurable_const
  have hint_all (ω : MultiWienerSpace (Fin 1)) (T : ℝ≥0) :
      IntegrableOn (fun s ↦ pendulumDrift (X s ω) 0 s) (Set.Iic T) nnvolume := by
    rw [IntegrableOn, ← nnvolume_restrict_Icc_eq_Iic, ← IntegrableOn]
    exact (continuous_pendulumDrift.comp ((hX_cont ω).prodMk
      (continuous_const.prodMk continuous_id))).continuousOn.integrableOn_compact isCompact_Icc
  have hito_eq (i : Fin 2) : ∀ᵐ ω ∂P_meas, ∀ t : ℝ≥0,
      multiLocalItoIntegral hW (fun j s ω' ↦ pendulumDiffusion s (X s ω') i j) t ω =
        (Z t ω).ofLp i := by
    have hind := (hW.coord_isFilteredPreBrownianReal 0).localItoIntegral_const_indist
      (hc_drv 0) (stronglyMeasurable_const : StronglyMeasurable[ℱ 0]
        (fun _ ↦ pendulumDiffusion 0 0 i 0))
    filter_upwards [hind.ae_eq] with ω hω t
    rw [multiLocalItoIntegral_apply, Fin.sum_univ_one,
      show (fun s ω' ↦ pendulumDiffusion s (X s ω') i 0) = fun _ _ ↦ pendulumDiffusion 0 0 i 0
        from by ext s ω'; simp only [pendulumDiffusion_def],
      congr_fun hω t, multiWienerCoord_zero, sub_zero]
    fin_cases i
    · simp [Z, v₀]
    · simp [Z, v₀]; ring
  refine ⟨X, hc_drv, (hY_adap.add hZ_adap).isStronglyPredictable_of_continuous hX_cont,
    Eventually.of_forall hX_cont, hcoord_lbi,
    fun T ↦ Eventually.of_forall fun ω ↦ hint_all ω T, ?_⟩
  filter_upwards [hito_eq 0, hito_eq 1] with ω hi0 hi1 ωt i
  have hY_int : (Y ωt ω).ofLp i = x₀.ofLp i +
      ∫ s in Set.Iic ωt, (pendulumDrift (X s ω) 0 s).ofLp i ∂nnvolume := by
    have h_eq := congrArg (EuclideanSpace.proj (𝕜 := ℝ) i) ((hY_sol ω).2 ωt)
    rw [map_add, ← setIntegral_Iic_nnvolume_eq_intervalIntegral
        (fun s ↦ pendulumDrift (X s ω) 0 s) ωt,
      ← ContinuousLinearMap.integral_comp_comm _ (hint_all ω ωt)] at h_eq
    exact h_eq
  have hito_i : multiLocalItoIntegral hW (fun j s ω' ↦ pendulumDiffusion s (X s ω') i j) ωt ω =
      (Z ωt ω).ofLp i := by fin_cases i <;> [exact hi0 ωt; exact hi1 ωt]
  have hX_i : (X ωt ω).ofLp i = (Y ωt ω).ofLp i + (Z ωt ω).ofLp i := rfl
  rw [hX_i, hY_int, hito_i]; ring

/-! ### 3. Contraction-Based `δ`-PRS and Concrete `t = 1, 2, 4` Non-Vacuity -/

/-- Matrix Loewner lower bound `I₂ ≤ pendulumWeightP` (`34.68 * 0.27 - 2.21^2 = 4.4795 > 0`). -/
theorem one_le_pendulumWeightP : (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ pendulumWeightP := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [pendulumWeightP_def], fun v ↦ ?_⟩
  have hquad : star v ⬝ᵥ ((pendulumWeightP - 1) *ᵥ v) =
      (3468 / 100 : ℝ) * v 0 ^ 2 + 2 * (221 / 100) * v 0 * v 1 + (27 / 100) * v 1 ^ 2 := by
    norm_num [pendulumWeightP_def, dotProduct, mulVec, Fin.sum_univ_two]; ring
  rw [hquad]; nlinarith [sq_nonneg (3468 * v 0 + 221 * v 1), sq_nonneg (v 1)]

/-- Every `pendulumWeightP`-ellipsoid `weightedClosedBall pendulumWeightP 0 r` is contained in the
Euclidean closed ball `Metric.closedBall 0 r`. -/
theorem weightedClosedBall_pendulumWeightP_subset_closedBall (r : ℝ) :
    Matrix.weightedClosedBall pendulumWeightP 0 r ⊆ Metric.closedBall 0 r := by
  intro x hx
  rw [Matrix.mem_weightedClosedBall_iff, Matrix.weightedDist_comm, Matrix.weightedDist_def,
    sub_zero, Matrix.weightedNorm_def] at hx
  have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
    (Matrix.le_iff.mp one_le_pendulumWeightP)).2 x.ofLp
  have hle : ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ (pendulumWeightP *ᵥ x.ofLp) := by
    have h1 : x.ofLp ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x.ofLp) = ‖x‖ ^ 2 := by
      rw [Matrix.one_mulVec, EuclideanSpace.norm_sq_eq]
      simp only [dotProduct, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two]; ring
    have h2 : x.ofLp ⬝ᵥ ((pendulumWeightP - 1) *ᵥ x.ofLp) =
        x.ofLp ⬝ᵥ (pendulumWeightP *ᵥ x.ofLp) -
          x.ofLp ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x.ofLp) := by
      rw [Matrix.sub_mulVec, dotProduct_sub]
    simp only [star_trivial] at hpsd; linarith
  have hnorm_le : ‖x‖ ≤ Real.sqrt ⟪x, pendulumWeightP.toEuclideanLin x⟫_ℝ := by
    rw [← Real.sqrt_sq (norm_nonneg x),
      show ⟪x, pendulumWeightP.toEuclideanLin x⟫_ℝ = x.ofLp ⬝ᵥ (pendulumWeightP *ᵥ x.ofLp) from by
        simpa only [Matrix.toEuclideanCLM_apply] using
          Matrix.inner_toEuclideanCLM pendulumWeightP x x]
    exact Real.sqrt_le_sqrt hle
  rw [Metric.mem_closedBall, dist_zero_right]; exact hnorm_le.trans hx

private lemma pendulum_weighted_prs_of_det_subset {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 1 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {δ ε : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
    (hε : ε ∈ Set.Ioo 0 1) {t : ℝ≥0} {R_bar : Set Euc2}
    (hR_bar : detReachableSet pendulumDrift
      (vecInterval (WithLp.toLp 2 ![-(Real.pi / 10), -(1 / 5)])
        (WithLp.toLp 2 ![Real.pi / 10, 1 / 5])) Set.univ t ⊆ R_bar) :
    IsProbReachableSet hW pendulumDrift pendulumDiffusion
      (vecInterval (WithLp.toLp 2 ![-(Real.pi / 10), -(1 / 5)])
        (WithLp.toLp 2 ![Real.pi / 10, 1 / 5])) Set.univ δ t
      (R_bar + Matrix.weightedClosedBall pendulumWeightP 0
        (stochDevBound (fun _ ↦ -1 / 2) (fun _ ↦ 113 / 1000) 2 δ ε t)) :=
  weighted_prob_reachable_set hW posDef_pendulumWeightP (c := fun _ ↦ -1 / 2)
    (σ := fun _ ↦ 113 / 1000) (fun x u _ s ↦ differentiableAt_pendulumDrift x u s)
    (fun _ ↦ integrableOn_const (hs := by rw [nnvolume_Iic]; exact ENNReal.coe_ne_top))
    (fun _ ↦ integrableOn_const (hs := by rw [nnvolume_Iic]; exact ENNReal.coe_ne_top))
    (fun _ ↦ integrableOn_const (hs := by rw [nnvolume_Iic]; exact ENNReal.coe_ne_top))
    (fun s u _ x ↦ weightedLogNorm_pendulumDrift_le x u s)
    (fun s x ↦ by
      have hS : (Matrix.covSqrt pendulumWeightP)ᵀ = Matrix.covSqrt pendulumWeightP :=
        Matrix.isSymm_covSqrt pendulumWeightP
      have hcov : (Matrix.covSqrt pendulumWeightP)ᵀ * Matrix.covSqrt pendulumWeightP =
          pendulumWeightP := by
        rw [hS]; exact posDef_pendulumWeightP.posSemidef.covSqrt_mul_self
      have h := pendulum_factor_diffusion_le hcov s x
      rw [Matrix.transpose_mul, hS] at h
      simp only [Matrix.mul_assoc] at h ⊢; exact h)
    hδ hε hR_bar fun x₀ _ u hu_pc hu_mem ↦
      (existsUnique_isDetTrajectory_of_lipschitz continuous_pendulumDrift
        (fun _ ↦ ⟨51, fun _ _ v _ ↦ lipschitzWith_pendulumDrift v _⟩) x₀ hu_pc hu_mem).exists

/-- Contraction-based `δ`-PRS for the stochastic inverted pendulum (`\eqref{sys: SP}`,
`main.tex:949-952`) with `c = -1/2`, `σ = 0.113`, and weight matrix `pendulumWeightP`. -/
theorem pendulum_weighted_contraction_prs {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 1 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {δ ε : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
    (hε : ε ∈ Set.Ioo 0 1) (t : ℝ≥0) :
    let 𝒳₀ : Set (EuclideanSpace ℝ (Fin 2)) :=
      vecInterval (WithLp.toLp 2 ![-(Real.pi / 10), -(1 / 5)])
        (WithLp.toLp 2 ![Real.pi / 10, 1 / 5])
    let r₁ : ℝ := Matrix.weightedNorm pendulumWeightP (WithLp.toLp 2 ![Real.pi / 10, 1 / 5])
    IsProbReachableSet hW pendulumDrift pendulumDiffusion 𝒳₀ Set.univ δ t
      (Matrix.weightedClosedBall pendulumWeightP 0 (Real.exp (-(1 / 2 : ℝ) * (t : ℝ)) * r₁) +
        Matrix.weightedClosedBall pendulumWeightP 0
          (stochDevBound (fun _ ↦ -1 / 2) (fun _ ↦ 113 / 1000) 2 δ ε t)) := by
  intro 𝒳₀ r₁
  let _ : Fact pendulumWeightP.PosDef := ⟨posDef_pendulumWeightP⟩
  let eX := Matrix.weightedEuclideanEquivLp pendulumWeightP
  let eU := ContinuousLinearEquiv.refl ℝ Euc0
  have hsub_init : 𝒳₀ ⊆ normedBall eX r₁ 0 := by
    rw [normedBall_weightedEuclidean]; exact pendulum_init_subset_weightedClosedBall
  have hsub_reach : detReachableSet pendulumDrift 𝒳₀ Set.univ t ⊆
      detReachableSet pendulumDrift (normedBall eX r₁ 0) (normedBall eU 0 0) t := by
    intro y hy; obtain ⟨x₀, hx₀, u, -, x, hx, rfl⟩ := mem_detReachableSet_iff.mp hy
    refine mem_detReachableSet_iff.mpr ⟨x₀, hsub_init hx₀, u, fun τ ↦ ?_, x, hx, rfl⟩
    rw [mem_normedBall_iff, Subsingleton.elim (u τ - 0) 0, map_zero, norm_zero]
  have hcontr := detReachableSet_subset_contractionBall hasContractionInputBounds_pendulumDrift
    (0 : Euc0) isDetTrajectory_pendulum_zero (Set.subset_univ _) (r₁ := r₁) (r₂ := 0) t
  have hball_eq : normedBall eX (contractionDetRadius (-1 / 2) 0 r₁ 0 t) ((fun _ ↦ (0 : Euc2)) t) =
      Matrix.weightedClosedBall pendulumWeightP 0 (Real.exp (-(1 / 2 : ℝ) * (t : ℝ)) * r₁) := by
    rw [normedBall_weightedEuclidean]; simp only [contractionDetRadius_def, mul_zero, add_zero]
    rw [show (-1 / 2 : ℝ) * (t : ℝ) = -(1 / 2 : ℝ) * (t : ℝ) by ring]
  exact pendulum_weighted_prs_of_det_subset hW hδ hε (hsub_reach.trans (hcontr.trans_eq hball_eq))

/-- Euclidean-ball deviation superset corollary of `pendulum_weighted_contraction_prs`. -/
theorem pendulum_weighted_contraction_prs_euclidean {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 1 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {δ ε : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
    (hε : ε ∈ Set.Ioo 0 1) (t : ℝ≥0) :
    let 𝒳₀ : Set (EuclideanSpace ℝ (Fin 2)) :=
      vecInterval (WithLp.toLp 2 ![-(Real.pi / 10), -(1 / 5)])
        (WithLp.toLp 2 ![Real.pi / 10, 1 / 5])
    let r₁ : ℝ := Matrix.weightedNorm pendulumWeightP (WithLp.toLp 2 ![Real.pi / 10, 1 / 5])
    IsProbReachableSet hW pendulumDrift pendulumDiffusion 𝒳₀ Set.univ δ t
      (Matrix.weightedClosedBall pendulumWeightP 0 (Real.exp (-(1 / 2 : ℝ) * (t : ℝ)) * r₁) +
        Metric.closedBall 0
          (stochDevBound (fun _ ↦ -1 / 2) (fun _ ↦ 113 / 1000) 2 δ ε t)) :=
  (pendulum_weighted_contraction_prs hW hδ hε t).mono
    (Set.add_subset_add_left (weightedClosedBall_pendulumWeightP_subset_closedBall _))

/-- Concrete `t = 1, 2, 4` non-vacuity witness on `MultiWienerSpace (Fin 1)` (`δ = 1/1000`,
`ε = 1/16`, `main.tex:949-952`) for the contraction-based `δ`-PRS. -/
theorem pendulum_example_nonvacuity :
    let 𝒳₀ : Set (EuclideanSpace ℝ (Fin 2)) :=
      vecInterval (WithLp.toLp 2 ![-(Real.pi / 10), -(1 / 5)])
        (WithLp.toLp 2 ![Real.pi / 10, 1 / 5])
    let r₁ : ℝ := Matrix.weightedNorm pendulumWeightP (WithLp.toLp 2 ![Real.pi / 10, 1 / 5])
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi / 10, 1 / 5]
    x₀ ∈ 𝒳₀ ∧ ∃ X : ℝ≥0 → MultiWienerSpace (Fin 1) → EuclideanSpace ℝ (Fin 2),
      IsStochTrajectory (isFilteredIndepPreBrownian_multiWiener (Fin 1))
        pendulumDrift pendulumDiffusion (fun _ ↦ 0) x₀ X ∧
      ∀ t ∈ ({(1 : ℝ≥0), 2, 4} : Set ℝ≥0),
        (multiWienerMeasure (Fin 1)).real {ω | X t ω ∈
          Matrix.weightedClosedBall pendulumWeightP 0 (Real.exp (-(1 / 2 : ℝ) * (t : ℝ)) * r₁) +
            Matrix.weightedClosedBall pendulumWeightP 0
              (stochDevBound (fun _ ↦ -1 / 2) (fun _ ↦ 113 / 1000) 2 (1 / 1000) (1 / 16) t)} ≥
          1 - 1 / 1000 := by
  intro 𝒳₀ r₁ x₀
  have hx₀ : x₀ ∈ 𝒳₀ := by
    rw [mem_vecInterval_iff]; intro i; fin_cases i
    · dsimp only [x₀]; norm_num; linarith [Real.pi_pos]
    · dsimp only [x₀]; norm_num
  obtain ⟨X, hX⟩ := exists_pendulum_stochTrajectory x₀
  refine ⟨hx₀, X, hX, fun t _ ↦ ?_⟩
  have hprs := pendulum_weighted_contraction_prs
    (isFilteredIndepPreBrownian_multiWiener (Fin 1))
    (by norm_num : (1 / 1000 : ℝ) ∈ Set.Ioo 0 1) (by norm_num : (1 / 16 : ℝ) ∈ Set.Ioo 0 1) t
  exact (isProbReachableSet_iff.mp hprs).2 x₀ hx₀ (fun _ ↦ 0) (IsPiecewiseContinuous.const 0)
    (fun _ ↦ Set.mem_univ _) X hX

/-! ### 4. Repaired Transformed Interval-Based `δ`-PRS & Explicit Embedding Witness -/

/-- Inverse coordinate transformation `T⁻¹ = [[0, 1], [5, -5]]` for `pendulumTransformT`. -/
def pendulumTransformTInv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![5, -5]]

/-- Definitional unfolding of `pendulumTransformTInv`. -/
theorem pendulumTransformTInv_def :
    pendulumTransformTInv = Matrix.of ![![(0 : ℝ), 1], ![5, -5]] := by rfl

/-- Right inverse identity `pendulumTransformT * pendulumTransformTInv = 1`. -/
theorem pendulumTransformT_mul_inv : pendulumTransformT * pendulumTransformTInv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [pendulumTransformT_def, pendulumTransformTInv_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- Left inverse identity `pendulumTransformTInv * pendulumTransformT = 1`. -/
theorem pendulumTransformTInv_mul_T : pendulumTransformTInv * pendulumTransformT = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [pendulumTransformT_def, pendulumTransformTInv_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- Transformed inverted pendulum drift `y ↦ T f(T⁻¹ y, u, t)`. -/
def pendulumTransformedDrift (y : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 0))
    (t : ℝ≥0) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (pendulumTransformT *ᵥ
    (pendulumDrift (WithLp.toLp 2 (pendulumTransformTInv *ᵥ y.ofLp)) u t).ofLp)

/-- Definitional unfolding of `pendulumTransformedDrift`. -/
theorem pendulumTransformedDrift_def (y : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 0))
    (t : ℝ≥0) : pendulumTransformedDrift y u t = WithLp.toLp 2 (pendulumTransformT *ᵥ
      (pendulumDrift (WithLp.toLp 2 (pendulumTransformTInv *ᵥ y.ofLp)) u t).ofLp) := by rfl

/-- Coordinate `0` of `pendulumTransformedDrift`: `-15 y₀ + 11 y₁ + 2 sin(y₁)`. -/
@[simp, grind =] theorem pendulumTransformedDrift_ofLp_zero (y : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 0)) (t : ℝ≥0) :
    (pendulumTransformedDrift y u t).ofLp 0 =
      -15 * y.ofLp 0 + 11 * y.ofLp 1 + 2 * Real.sin (y.ofLp 1) := by
  simp only [pendulumTransformedDrift_def, pendulumTransformT_def, pendulumTransformTInv_def,
    pendulumDrift_def, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring_nf

/-- Coordinate `1` of `pendulumTransformedDrift`: `5 y₀ - 5 y₁`. -/
@[simp, grind =] theorem pendulumTransformedDrift_ofLp_one (y : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 0)) (t : ℝ≥0) :
    (pendulumTransformedDrift y u t).ofLp 1 = 5 * y.ofLp 0 - 5 * y.ofLp 1 := by
  simp only [pendulumTransformedDrift_def, pendulumTransformT_def, pendulumTransformTInv_def,
    pendulumDrift_def, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring_nf

private lemma isDetTrajectory_pendulumTransform {u : ℝ≥0 → Euc0} {x₀ : Euc2} {x : ℝ≥0 → Euc2}
    (hx : IsDetTrajectory pendulumDrift u x₀ x) :
    IsDetTrajectory pendulumTransformedDrift u (WithLp.toLp 2 (pendulumTransformT *ᵥ x₀.ofLp))
      (fun t ↦ WithLp.toLp 2 (pendulumTransformT *ᵥ (x t).ofLp)) := by
  let L : Euc2 →L[ℝ] Euc2 := Matrix.toLpCLM 2 pendulumTransformT
  have hL (z : Euc2) : WithLp.toLp 2 (pendulumTransformT *ᵥ z.ofLp) = L z :=
    (Matrix.toLpCLM_apply 2 pendulumTransformT z).symm
  have hinv (z : Euc2) : WithLp.toLp 2 (pendulumTransformTInv *ᵥ (L z).ofLp) = z := by
    ext i; rw [Matrix.toLpCLM_apply]
    change (pendulumTransformTInv *ᵥ (pendulumTransformT *ᵥ z.ofLp)) i = z.ofLp i
    rw [Matrix.mulVec_mulVec, pendulumTransformTInv_mul_T, Matrix.one_mulVec]
  have hf_eq (s : ℝ≥0) : pendulumTransformedDrift (L (x s)) (u s) s =
      L (pendulumDrift (x s) (u s) s) := by rw [pendulumTransformedDrift_def, hinv, hL]
  simp_rw [hL]; rw [isDetTrajectory_iff]
  refine ⟨by rw [hx.init_eq], L.continuous.comp hx.continuous, fun T ↦
    (L.integrable_comp (hx.integrableOn T).integrable).congr
      (Eventually.of_forall fun s ↦ (hf_eq s).symm), fun t ↦ ?_⟩
  rw [hx.eq_add_integral t, map_add, ← L.integral_comp_comm (hx.integrableOn t)]
  congr 1; exact setIntegral_congr_fun measurableSet_Iic fun s _ ↦ (hf_eq s).symm

private lemma lipschitzWith_pendulumTransformedDrift (u : Euc0) (t : ℝ≥0) :
    LipschitzWith (‖Matrix.toLpCLM 2 pendulumTransformT‖₊ * 51 *
        ‖Matrix.toLpCLM 2 pendulumTransformTInv‖₊)
      (fun y ↦ pendulumTransformedDrift y u t) := by
  let L := Matrix.toLpCLM 2 pendulumTransformT
  let Linv := Matrix.toLpCLM 2 pendulumTransformTInv
  rw [show (fun y ↦ pendulumTransformedDrift y u t) = fun y ↦ L (pendulumDrift (Linv y) u t) from
    funext fun y ↦ by rw [pendulumTransformedDrift_def, Matrix.toLpCLM_apply, Matrix.toLpCLM_apply]]
  exact (L.lipschitzWith.comp ((lipschitzWith_pendulumDrift u t).comp Linv.lipschitzWith)).weaken
    (le_of_eq (mul_assoc _ _ _).symm)

/-- Repaired transformed interval-based `δ`-PRS (`main.tex:953-960`) for `\eqref{sys: SP}` on
`𝒳₀`, valid for any inclusion function `(F_low, F_high)` and embedding trajectory
`(y_low, y_high)` starting at the repaired box `y_rep`. -/
theorem pendulum_transformed_repaired_interval_prs {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 1 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    {F_low F_high : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0) → ℝ≥0 → EuclideanSpace ℝ (Fin 2)}
    {y_low y_high : ℝ≥0 → EuclideanSpace ℝ (Fin 2)}
    (hF : IsInclusionFunction pendulumTransformedDrift F_low F_high)
    (hF_lip : ∀ R T : ℝ≥0, ∃ L : ℝ≥0, ∀ s ≤ T,
      LipschitzOnWith L (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        (F_low q.1 q.2 0 0 s, F_high q.1 q.2 0 0 s)) (Metric.closedBall 0 R))
    (hemb : IsEmbeddingTrajectory F_low F_high 0 0
      (WithLp.toLp 2 ![-(Real.pi / 10 + 1 / 25), -(Real.pi / 10)])
      (WithLp.toLp 2 ![Real.pi / 10 + 1 / 25, Real.pi / 10]) y_low y_high)
    {δ ε : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1) (t : ℝ≥0) :
    let 𝒳₀ : Set (EuclideanSpace ℝ (Fin 2)) :=
      vecInterval (WithLp.toLp 2 ![-(Real.pi / 10), -(1 / 5)])
        (WithLp.toLp 2 ![Real.pi / 10, 1 / 5])
    IsProbReachableSet hW pendulumDrift pendulumDiffusion 𝒳₀ Set.univ δ t
      ((fun z : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 (pendulumTransformT *ᵥ z.ofLp)) ⁻¹'
          vecInterval (y_low t) (y_high t) +
        Matrix.weightedClosedBall pendulumWeightP 0
          (stochDevBound (fun _ ↦ -1 / 2) (fun _ ↦ 113 / 1000) 2 δ ε t)) := by
  intro 𝒳₀
  have hf_lip : ∀ R T : ℝ≥0, ∃ L : ℝ≥0, ∀ s ≤ T, ∀ w ∈ vecInterval (0 : Euc0) 0,
      LipschitzOnWith L (fun z ↦ pendulumTransformedDrift z w s) (Metric.closedBall 0 R) :=
    fun _ _ ↦ ⟨_, fun s _ w _ ↦ (lipschitzWith_pendulumTransformedDrift w s).lipschitzOnWith⟩
  have hR_bar : detReachableSet pendulumDrift 𝒳₀ Set.univ t ⊆
      (fun z : Euc2 ↦ WithLp.toLp 2 (pendulumTransformT *ᵥ z.ofLp)) ⁻¹'
        vecInterval (y_low t) (y_high t) := by
    intro y hy; obtain ⟨x₀, hx₀, u, -, x, hx, rfl⟩ := mem_detReachableSet_iff.mp hy
    exact (mem_vecInterval_of_isEmbeddingTrajectory hF hf_lip hF_lip hemb
      (pendulum_transformed_init_subset_repaired x₀ hx₀)
      (fun _ ↦ mem_vecInterval_iff.mpr fun i ↦ Fin.elim0 i)
      (isDetTrajectory_pendulumTransform hx) t).2
  exact pendulum_weighted_prs_of_det_subset hW hδ hε hR_bar

/-- Euclidean-ball deviation superset corollary of
`pendulum_transformed_repaired_interval_prs`. -/
theorem pendulum_transformed_repaired_interval_prs_euclidean {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin 1 → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    {F_low F_high : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0) → ℝ≥0 → EuclideanSpace ℝ (Fin 2)}
    {y_low y_high : ℝ≥0 → EuclideanSpace ℝ (Fin 2)}
    (hF : IsInclusionFunction pendulumTransformedDrift F_low F_high)
    (hF_lip : ∀ R T : ℝ≥0, ∃ L : ℝ≥0, ∀ s ≤ T,
      LipschitzOnWith L (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        (F_low q.1 q.2 0 0 s, F_high q.1 q.2 0 0 s)) (Metric.closedBall 0 R))
    (hemb : IsEmbeddingTrajectory F_low F_high 0 0
      (WithLp.toLp 2 ![-(Real.pi / 10 + 1 / 25), -(Real.pi / 10)])
      (WithLp.toLp 2 ![Real.pi / 10 + 1 / 25, Real.pi / 10]) y_low y_high)
    {δ ε : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1) (t : ℝ≥0) :
    let 𝒳₀ : Set (EuclideanSpace ℝ (Fin 2)) :=
      vecInterval (WithLp.toLp 2 ![-(Real.pi / 10), -(1 / 5)])
        (WithLp.toLp 2 ![Real.pi / 10, 1 / 5])
    IsProbReachableSet hW pendulumDrift pendulumDiffusion 𝒳₀ Set.univ δ t
      ((fun z : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 (pendulumTransformT *ᵥ z.ofLp)) ⁻¹'
          vecInterval (y_low t) (y_high t) +
        Metric.closedBall 0
          (stochDevBound (fun _ ↦ -1 / 2) (fun _ ↦ 113 / 1000) 2 δ ε t)) :=
  (pendulum_transformed_repaired_interval_prs hW hF hF_lip hemb hδ hε t).mono
    (Set.add_subset_add_left (weightedClosedBall_pendulumWeightP_subset_closedBall _))

/-- Explicit lower inclusion function for `pendulumTransformedDrift`. -/
def pendulumTransformedInclLow (y_lo y_hi : EuclideanSpace ℝ (Fin 2))
    (_ _ : EuclideanSpace ℝ (Fin 0)) (_ : ℝ≥0) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-15 * y_hi.ofLp 0 + 11 * y_lo.ofLp 1 + 2 * Real.sin (y_lo.ofLp 1),
    5 * y_lo.ofLp 0 - 5 * y_hi.ofLp 1]

/-- Definitional unfolding of `pendulumTransformedInclLow`. -/
theorem pendulumTransformedInclLow_def (y_lo y_hi : EuclideanSpace ℝ (Fin 2))
    (u_lo u_hi : EuclideanSpace ℝ (Fin 0)) (t : ℝ≥0) :
    pendulumTransformedInclLow y_lo y_hi u_lo u_hi t =
      WithLp.toLp 2 ![-15 * y_hi.ofLp 0 + 11 * y_lo.ofLp 1 + 2 * Real.sin (y_lo.ofLp 1),
        5 * y_lo.ofLp 0 - 5 * y_hi.ofLp 1] := by rfl

@[simp, grind =] theorem pendulumTransformedInclLow_ofLp_zero (y_lo y_hi : EuclideanSpace ℝ (Fin 2))
    (u_lo u_hi : EuclideanSpace ℝ (Fin 0)) (t : ℝ≥0) :
    (pendulumTransformedInclLow y_lo y_hi u_lo u_hi t).ofLp 0 =
      -15 * y_hi.ofLp 0 + 11 * y_lo.ofLp 1 + 2 * Real.sin (y_lo.ofLp 1) := by rfl

@[simp, grind =] theorem pendulumTransformedInclLow_ofLp_one (y_lo y_hi : EuclideanSpace ℝ (Fin 2))
    (u_lo u_hi : EuclideanSpace ℝ (Fin 0)) (t : ℝ≥0) :
    (pendulumTransformedInclLow y_lo y_hi u_lo u_hi t).ofLp 1 =
      5 * y_lo.ofLp 0 - 5 * y_hi.ofLp 1 := by rfl

/-- Explicit upper inclusion function for `pendulumTransformedDrift`. -/
def pendulumTransformedInclHigh (y_lo y_hi : EuclideanSpace ℝ (Fin 2))
    (_ _ : EuclideanSpace ℝ (Fin 0)) (_ : ℝ≥0) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-15 * y_lo.ofLp 0 + 11 * y_hi.ofLp 1 + 2 * Real.sin (y_hi.ofLp 1),
    5 * y_hi.ofLp 0 - 5 * y_lo.ofLp 1]

/-- Definitional unfolding of `pendulumTransformedInclHigh`. -/
theorem pendulumTransformedInclHigh_def (y_lo y_hi : EuclideanSpace ℝ (Fin 2))
    (u_lo u_hi : EuclideanSpace ℝ (Fin 0)) (t : ℝ≥0) :
    pendulumTransformedInclHigh y_lo y_hi u_lo u_hi t =
      WithLp.toLp 2 ![-15 * y_lo.ofLp 0 + 11 * y_hi.ofLp 1 + 2 * Real.sin (y_hi.ofLp 1),
        5 * y_hi.ofLp 0 - 5 * y_lo.ofLp 1] := by rfl

@[simp, grind =] theorem pendulumTransformedInclHigh_ofLp_zero
    (y_lo y_hi : EuclideanSpace ℝ (Fin 2)) (u_lo u_hi : EuclideanSpace ℝ (Fin 0)) (t : ℝ≥0) :
    (pendulumTransformedInclHigh y_lo y_hi u_lo u_hi t).ofLp 0 =
      -15 * y_lo.ofLp 0 + 11 * y_hi.ofLp 1 + 2 * Real.sin (y_hi.ofLp 1) := by rfl

@[simp, grind =] theorem pendulumTransformedInclHigh_ofLp_one
    (y_lo y_hi : EuclideanSpace ℝ (Fin 2)) (u_lo u_hi : EuclideanSpace ℝ (Fin 0)) (t : ℝ≥0) :
    (pendulumTransformedInclHigh y_lo y_hi u_lo u_hi t).ofLp 1 =
      5 * y_hi.ofLp 0 - 5 * y_lo.ofLp 1 := by rfl

private lemma mono_eleven_mul_add_two_sin {a b : ℝ} (hab : a ≤ b) :
    11 * a + 2 * Real.sin a ≤ 11 * b + 2 * Real.sin b := by
  have hsin := Real.lipschitzWith_sin.dist_le_mul a b
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, abs_sub_comm a b,
    abs_of_nonneg (sub_nonneg.mpr hab)] at hsin
  linarith [(abs_le.mp hsin).2]

/-- `(pendulumTransformedInclLow, pendulumTransformedInclHigh)` is a valid inclusion function
for `pendulumTransformedDrift`. -/
theorem isInclusionFunction_pendulumTransformedIncl :
    IsInclusionFunction pendulumTransformedDrift
      pendulumTransformedInclLow pendulumTransformedInclHigh := by
  rw [isInclusionFunction_iff]; intro y_lo y_hi u_lo u_hi t z hz w _ i
  rw [mem_vecInterval_iff] at hz; have hz0 := hz 0; have hz1 := hz 1
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, pendulumTransformedInclLow_ofLp_zero,
      pendulumTransformedInclHigh_ofLp_zero, pendulumTransformedDrift_ofLp_zero]
    constructor <;>
      linarith [mono_eleven_mul_add_two_sin hz1.1, mono_eleven_mul_add_two_sin hz1.2]
  · simp only [Fin.mk_one, Fin.isValue, pendulumTransformedInclLow_ofLp_one,
      pendulumTransformedInclHigh_ofLp_one, pendulumTransformedDrift_ofLp_one]
    constructor <;> linarith

/-- Global Lipschitz bound (`K = 38`) for the paired embedding drift
`(pendulumTransformedInclLow, pendulumTransformedInclHigh)`. -/
theorem lipschitzWith_pendulumTransformedIncl (u_lo u_hi : EuclideanSpace ℝ (Fin 0)) (s : ℝ≥0) :
    LipschitzWith 38 (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      (pendulumTransformedInclLow q.1 q.2 u_lo u_hi s,
        pendulumTransformedInclHigh q.1 q.2 u_lo u_hi s)) := by
  refine LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ ?_
  have hd (i : Fin 2) : |q₁.1.ofLp i - q₂.1.ofLp i| ≤ dist q₁ q₂ ∧
      |q₁.2.ofLp i - q₂.2.ofLp i| ≤ dist q₁ q₂ := by
    have h1 := (PiLp.norm_apply_le (q₁.1 - q₂.1) i).trans
      ((dist_eq_norm q₁.1 q₂.1).symm.trans_le (le_max_left (dist q₁.1 q₂.1) (dist q₁.2 q₂.2)))
    have h2 := (PiLp.norm_apply_le (q₁.2 - q₂.2) i).trans
      ((dist_eq_norm q₁.2 q₂.2).symm.trans_le (le_max_right (dist q₁.1 q₂.1) (dist q₁.2 q₂.2)))
    rw [Real.norm_eq_abs, PiLp.sub_apply] at h1 h2
    rw [Prod.dist_eq]; exact ⟨h1, h2⟩
  have hcomp_bound (a b a' b' : Euc2)
      (ha : ∀ i, |a.ofLp i - a'.ofLp i| ≤ dist q₁ q₂)
      (hb : ∀ i, |b.ofLp i - b'.ofLp i| ≤ dist q₁ q₂) :
      ‖WithLp.toLp 2 ![-15 * b.ofLp 0 + 11 * a.ofLp 1 + 2 * Real.sin (a.ofLp 1),
          5 * a.ofLp 0 - 5 * b.ofLp 1] -
        WithLp.toLp 2 ![-15 * b'.ofLp 0 + 11 * a'.ofLp 1 + 2 * Real.sin (a'.ofLp 1),
          5 * a'.ofLp 0 - 5 * b'.ofLp 1]‖ ≤ 38 * dist q₁ q₂ := by
    have hsin : |Real.sin (a.ofLp 1) - Real.sin (a'.ofLp 1)| ≤ |a.ofLp 1 - a'.ofLp 1| := by
      simpa [Real.dist_eq, NNReal.coe_one, one_mul] using
        Real.lipschitzWith_sin.dist_le_mul (a.ofLp 1) (a'.ofLp 1)
    have h0 : |(-15 * b.ofLp 0 + 11 * a.ofLp 1 + 2 * Real.sin (a.ofLp 1)) -
        (-15 * b'.ofLp 0 + 11 * a'.ofLp 1 + 2 * Real.sin (a'.ofLp 1))| ≤ 28 * dist q₁ q₂ := by
      rw [show (-15 * b.ofLp 0 + 11 * a.ofLp 1 + 2 * Real.sin (a.ofLp 1)) -
          (-15 * b'.ofLp 0 + 11 * a'.ofLp 1 + 2 * Real.sin (a'.ofLp 1)) =
          11 * (a.ofLp 1 - a'.ofLp 1) + 2 * (Real.sin (a.ofLp 1) - Real.sin (a'.ofLp 1)) -
            15 * (b.ofLp 0 - b'.ofLp 0) by ring]
      have htri := (abs_sub (11 * (a.ofLp 1 - a'.ofLp 1) +
        2 * (Real.sin (a.ofLp 1) - Real.sin (a'.ofLp 1)))
        (15 * (b.ofLp 0 - b'.ofLp 0))).trans (add_le_add
        (abs_add_le (11 * (a.ofLp 1 - a'.ofLp 1))
          (2 * (Real.sin (a.ofLp 1) - Real.sin (a'.ofLp 1)))) le_rfl)
      simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 11),
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by norm_num : (0 : ℝ) < 15)] at htri
      linarith [htri, ha 1, hsin, hb 0]
    have h1 : |(5 * a.ofLp 0 - 5 * b.ofLp 1) - (5 * a'.ofLp 0 - 5 * b'.ofLp 1)| ≤
        10 * dist q₁ q₂ := by
      rw [show (5 * a.ofLp 0 - 5 * b.ofLp 1) - (5 * a'.ofLp 0 - 5 * b'.ofLp 1) =
          5 * (a.ofLp 0 - a'.ofLp 0) - 5 * (b.ofLp 1 - b'.ofLp 1) by ring]
      have htri := abs_sub (5 * (a.ofLp 0 - a'.ofLp 0)) (5 * (b.ofLp 1 - b'.ofLp 1))
      simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)] at htri
      linarith [htri, ha 0, hb 1]
    refine (norm_fin_two_le_abs_sum _).trans ?_
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
  exact max_le (hcomp_bound q₁.1 q₁.2 q₂.1 q₂.2 (fun i ↦ (hd i).1) (fun i ↦ (hd i).2))
    (hcomp_bound q₁.2 q₁.1 q₂.2 q₂.1 (fun i ↦ (hd i).2) (fun i ↦ (hd i).1))

private def pendulumPack (p : Euc2 × Euc2) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![p.1.ofLp 0, p.1.ofLp 1, p.2.ofLp 0, p.2.ofLp 1]

private def pendulumProj1 : EuclideanSpace ℝ (Fin 4) →L[ℝ] Euc2 :=
  { toFun := fun w ↦ WithLp.toLp 2 ![w.ofLp 0, w.ofLp 1]
    map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
    map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp
    cont := (continuous_toLp_fin 2).comp (continuous_pi_iff.mpr fun i ↦ by
      fin_cases i <;> [exact continuous_ofLp_coord 0; exact continuous_ofLp_coord 1]) }

private def pendulumProj2 : EuclideanSpace ℝ (Fin 4) →L[ℝ] Euc2 :=
  { toFun := fun w ↦ WithLp.toLp 2 ![w.ofLp 2, w.ofLp 3]
    map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
    map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp
    cont := (continuous_toLp_fin 2).comp (continuous_pi_iff.mpr fun i ↦ by
      fin_cases i <;> [exact continuous_ofLp_coord 2; exact continuous_ofLp_coord 3]) }

/-- Global embedding trajectory existence on the repaired initial box `y_rep` for the
transformed inverted pendulum inclusion system. -/
theorem exists_pendulum_transformed_repaired_embedding :
    ∃ y_low y_high : ℝ≥0 → EuclideanSpace ℝ (Fin 2),
      IsEmbeddingTrajectory pendulumTransformedInclLow pendulumTransformedInclHigh 0 0
        (WithLp.toLp 2 ![-(Real.pi / 10 + 1 / 25), -(Real.pi / 10)])
        (WithLp.toLp 2 ![Real.pi / 10 + 1 / 25, Real.pi / 10]) y_low y_high := by
  let y_rep_lo : Euc2 := WithLp.toLp 2 ![-(Real.pi / 10 + 1 / 25), -(Real.pi / 10)]
  let y_rep_hi : Euc2 := WithLp.toLp 2 ![Real.pi / 10 + 1 / 25, Real.pi / 10]
  let G : EuclideanSpace ℝ (Fin 4) → Euc0 → ℝ≥0 → EuclideanSpace ℝ (Fin 4) := fun w _ _ ↦
    pendulumPack (pendulumTransformedInclLow (pendulumProj1 w) (pendulumProj2 w) 0 0 0,
      pendulumTransformedInclHigh (pendulumProj1 w) (pendulumProj2 w) 0 0 0)
  have hG_lip : ∀ u t, LipschitzWith 76 (fun w ↦ G w u t) := fun u t ↦ by
    refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
    have hpack_norm (a b : Euc2) : ‖pendulumPack (a, b)‖ ≤ ‖a‖ + ‖b‖ := by
      refine le_of_sq_le_sq ?_ (add_nonneg (norm_nonneg a) (norm_nonneg b))
      have hsq : ‖pendulumPack (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two, pendulumPack]; ring
      rw [hsq]; nlinarith [norm_nonneg a, norm_nonneg b]
    have hsq (w : EuclideanSpace ℝ (Fin 4)) :
        ‖pendulumProj1 w‖ ≤ ‖w‖ ∧ ‖pendulumProj2 w‖ ≤ ‖w‖ := by
      constructor <;> refine le_of_sq_le_sq ?_ (norm_nonneg w) <;>
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two, pendulumProj1,
          pendulumProj2] <;>
        nlinarith [sq_nonneg (w.ofLp 0), sq_nonneg (w.ofLp 1), sq_nonneg (w.ofLp 2),
          sq_nonneg (w.ofLp 3)]
    have hunpack : dist (pendulumProj1 w₁, pendulumProj2 w₁) (pendulumProj1 w₂, pendulumProj2 w₂) ≤
        dist w₁ w₂ := by
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub, dist_eq_norm]
      exact max_le (hsq (w₁ - w₂)).1 (hsq (w₁ - w₂)).2
    have hpair := (lipschitzWith_pendulumTransformedIncl 0 0 0).dist_le_mul
      (pendulumProj1 w₁, pendulumProj2 w₁) (pendulumProj1 w₂, pendulumProj2 w₂)
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hpair
    have h1 := ((le_max_left _ _).trans hpair).trans
      (mul_le_mul_of_nonneg_left hunpack (by positivity))
    have h2 := ((le_max_right _ _).trans hpair).trans
      (mul_le_mul_of_nonneg_left hunpack (by positivity))
    dsimp only at h1 h2
    rw [dist_eq_norm, show G w₁ u t - G w₂ u t = pendulumPack
        (pendulumTransformedInclLow (pendulumProj1 w₁) (pendulumProj2 w₁) 0 0 0 -
          pendulumTransformedInclLow (pendulumProj1 w₂) (pendulumProj2 w₂) 0 0 0,
          pendulumTransformedInclHigh (pendulumProj1 w₁) (pendulumProj2 w₁) 0 0 0 -
          pendulumTransformedInclHigh (pendulumProj1 w₂) (pendulumProj2 w₂) 0 0 0) from by
      ext i; fin_cases i <;> simp [G, pendulumPack]]
    exact (hpack_norm _ _).trans (by push_cast at h1 h2 ⊢; linarith)
  have hG_cont : Continuous (fun q : EuclideanSpace ℝ (Fin 4) × Euc0 × ℝ≥0 ↦ G q.1 q.2.1 q.2.2) :=
    (hG_lip 0 0).continuous.comp continuous_fst
  obtain ⟨w, hw, -⟩ := existsUnique_isDetTrajectory_of_lipschitz hG_cont
    (fun _ ↦ ⟨76, fun t _ v _ ↦ hG_lip v t⟩) (pendulumPack (y_rep_lo, y_rep_hi))
    (IsPiecewiseContinuous.const 0) (fun _ ↦ Set.mem_univ _)
  let y_low : ℝ≥0 → Euc2 := fun t ↦ pendulumProj1 (w t)
  let y_high : ℝ≥0 → Euc2 := fun t ↦ pendulumProj2 (w t)
  have hp1_pack (a b : Euc2) : pendulumProj1 (pendulumPack (a, b)) = a := by
    ext i; fin_cases i <;> rfl
  have hp2_pack (a b : Euc2) : pendulumProj2 (pendulumPack (a, b)) = b := by
    ext i; fin_cases i <;> rfl
  have hF1 (s : ℝ≥0) : pendulumProj1 (G (w s) 0 s) =
      pendulumTransformedInclLow (y_low s) (y_high s) 0 0 s := hp1_pack _ _
  have hF2 (s : ℝ≥0) : pendulumProj2 (G (w s) 0 s) =
      pendulumTransformedInclHigh (y_low s) (y_high s) 0 0 s := hp2_pack _ _
  refine ⟨y_low, y_high, ?_⟩; rw [isEmbeddingTrajectory_iff]
  refine ⟨by rw [show y_low 0 = pendulumProj1 (w 0) from rfl, hw.init_eq, hp1_pack],
    by rw [show y_high 0 = pendulumProj2 (w 0) from rfl, hw.init_eq, hp2_pack],
    pendulumProj1.continuous.comp hw.continuous, pendulumProj2.continuous.comp hw.continuous,
    fun T ↦ ⟨(pendulumProj1.integrable_comp (hw.integrableOn T).integrable).congr
        (Eventually.of_forall hF1),
      (pendulumProj2.integrable_comp (hw.integrableOn T).integrable).congr
        (Eventually.of_forall hF2)⟩, fun t ↦ ⟨?_, ?_⟩⟩
  · have h1 := congrArg pendulumProj1 (hw.eq_add_integral t)
    rw [map_add, hp1_pack, ← pendulumProj1.integral_comp_comm (hw.integrableOn t)] at h1
    simpa only [y_low, hF1] using h1
  · have h2 := congrArg pendulumProj2 (hw.eq_add_integral t)
    rw [map_add, hp2_pack, ← pendulumProj2.integral_comp_comm (hw.integrableOn t)] at h2
    simpa only [y_high, hF2] using h2

/-- Concrete `t = 1, 2, 4` non-vacuity witness on `MultiWienerSpace (Fin 1)` (`δ = 1/1000`,
`ε = 1/16`, `main.tex:953-960`) for the repaired transformed interval-based `δ`-PRS. -/
theorem pendulum_transformed_interval_nonvacuity :
    let 𝒳₀ : Set (EuclideanSpace ℝ (Fin 2)) :=
      vecInterval (WithLp.toLp 2 ![-(Real.pi / 10), -(1 / 5)])
        (WithLp.toLp 2 ![Real.pi / 10, 1 / 5])
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi / 10, 1 / 5]
    x₀ ∈ 𝒳₀ ∧
      ∃ (y_low y_high : ℝ≥0 → EuclideanSpace ℝ (Fin 2))
        (X : ℝ≥0 → MultiWienerSpace (Fin 1) → EuclideanSpace ℝ (Fin 2)),
        IsEmbeddingTrajectory pendulumTransformedInclLow pendulumTransformedInclHigh 0 0
          (WithLp.toLp 2 ![-(Real.pi / 10 + 1 / 25), -(Real.pi / 10)])
          (WithLp.toLp 2 ![Real.pi / 10 + 1 / 25, Real.pi / 10]) y_low y_high ∧
        IsStochTrajectory (isFilteredIndepPreBrownian_multiWiener (Fin 1))
          pendulumDrift pendulumDiffusion (fun _ ↦ 0) x₀ X ∧
        ∀ t ∈ ({(1 : ℝ≥0), 2, 4} : Set ℝ≥0),
          (multiWienerMeasure (Fin 1)).real {ω | X t ω ∈
            (fun z : EuclideanSpace ℝ (Fin 2) ↦
                WithLp.toLp 2 (pendulumTransformT *ᵥ z.ofLp)) ⁻¹'
                vecInterval (y_low t) (y_high t) +
              Matrix.weightedClosedBall pendulumWeightP 0
                (stochDevBound (fun _ ↦ -1 / 2) (fun _ ↦ 113 / 1000) 2
                  (1 / 1000) (1 / 16) t)} ≥
            1 - 1 / 1000 := by
  intro 𝒳₀ x₀
  have hx₀ : x₀ ∈ 𝒳₀ := by
    rw [mem_vecInterval_iff]; intro i; fin_cases i
    · dsimp only [x₀]; norm_num; linarith [Real.pi_pos]
    · dsimp only [x₀]; norm_num
  obtain ⟨y_low, y_high, hemb⟩ := exists_pendulum_transformed_repaired_embedding
  obtain ⟨X, hX⟩ := exists_pendulum_stochTrajectory x₀
  refine ⟨hx₀, y_low, y_high, X, hemb, hX, fun t _ ↦ ?_⟩
  have hprs := pendulum_transformed_repaired_interval_prs
    (isFilteredIndepPreBrownian_multiWiener (Fin 1))
    isInclusionFunction_pendulumTransformedIncl
    (fun _ _ ↦ ⟨38, fun s _ ↦ (lipschitzWith_pendulumTransformedIncl 0 0 s).lipschitzOnWith⟩) hemb
    (by norm_num : (1 / 1000 : ℝ) ∈ Set.Ioo 0 1) (by norm_num : (1 / 16 : ℝ) ∈ Set.Ioo 0 1) t
  exact (isProbReachableSet_iff.mp hprs).2 x₀ hx₀ (fun _ ↦ 0) (IsPiecewiseContinuous.const 0)
    (fun _ ↦ Set.mem_univ _) X hX

end Papers.arxiv_2407_12225
end
