module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Kamihigashi, John Stachurski,
   "Quantitative convergence rates for stochastically monotone Markov chains", arXiv:2409.19874,
   https://arxiv.org/abs/2409.19874, DOI: https://doi.org/10.1017/jpr.2025.10055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19874.StochasticRecursion
public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Polish

/-!
# TCP Window Size Process (`arXiv:2409.19874`, Section 4.3)

Formalizes Section 4.3 (`Example: TCP Window Size Process`) of Takashi
Kamihigashi and John Stachurski, *Quantitative convergence rates for stochastically monotone
Markov chains* (`arXiv:2409.19874`), under standard Lean axioms.

The embedded jump chain evolves on `[0, ∞)` via `X_{t+1} = a * √(X_t ^ 2 + 2 * E_{t+1})`, where
`a ∈ (0, 1)` (with drift verified for all `0 ≤ a` and order-mixing bounds for `0 < a`) and
`(E_t)` are i.i.d. unit-rate exponential random variables (`expMeasure 1`).

## Main declarations

* `Papers.arxiv_2409_19874.tcpStep`, `Papers.arxiv_2409_19874.tcpKernel`: the one-step map and
  Markov kernel on `Set.Ici (0 : ℝ)`, with stochastic monotonicity
  (`isStochasticallyMonotoneKernel_tcpKernel`).
* `Papers.arxiv_2409_19874.tcpV`, `Papers.arxiv_2409_19874.tcp_isGeometricDrift`,
  `Papers.arxiv_2409_19874.driftSmallSet_tcpV_eq`: quadratic Lyapunov function `V x = x ^ 2 + 1`
  with drift parameters `λ = a ^ 2`, `β = 1 + a ^ 2` and small set `C = [0, c]` at level
  `d = c ^ 2 + 1`.
* `Papers.arxiv_2409_19874.expDiffTailProb_eq` and
  `Papers.arxiv_2409_19874.expDiffStrictGtProb_eq`: exact bivariate exponential probabilities
  `P{c ^ 2 + 2 * E' ≤ 2 * E} = (1 / 2) * exp (-(c ^ 2 / 2))` and
  `P{2 * E < c ^ 2 + 2 * E'} = 1 - (1 / 2) * exp (-(c ^ 2 / 2))`.
* `Papers.arxiv_2409_19874.tcp_srsOrderMixLower_eq`,
  `Papers.arxiv_2409_19874.tcp_smallSetOrderMixEps_ge`,
  `Papers.arxiv_2409_19874.tcp_one_sub_smallSetOrderMixEps_le`: computable order-mixing lower
  bound `e = (1 / 2) * exp (-(c ^ 2 / 2)) ≤ ε` and `1 - ε ≤ 1 - (1 / 2) * exp (-(c ^ 2 / 2))`.
* `Papers.arxiv_2409_19874.tcp_kolmogorovMetric_le` and
  `Papers.arxiv_2409_19874.tcp_kolmogorovMetric_le_ennreal`: Theorem 3.1 specialized to
  `tcpKernel a`.

## Source correspondence

* `ocb2.tex` Section 4.3 (`\label{ss:tcp}`, lines 819–843).

## Formalization Notes

* Line 838–841 states `1 - ε ≤ ℙ{c^2 + 2E' > 2E} = ℙ{E' - E > c^2/2} = (1/2) exp(-c^2/2)`. In fact
  `c^2 + 2E' > 2E` rearranges to `E - E' < c^2/2`, whose probability is
  `1 - (1/2) exp(-c^2/2)` (`expDiffStrictGtProb_eq`), whereas `(1/2) exp(-c^2/2)` is the
  probability of `c^2 + 2E' ≤ 2E` (`expDiffTailProb_eq`), yielding `ε ≥ (1/2) exp(-c^2/2)` and
  `1 - ε ≤ 1 - (1/2) exp(-c^2/2)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_19874

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

section TcpExample

local instance instPolishSpaceIciZeroTcp : PolishSpace (Set.Ici (0 : ℝ)) :=
  isClosed_Ici.polishSpace

local instance instIsProbabilityMeasureExpMeasureOne : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure one_pos

/-! ### TCP Transition Map and Markov Kernel -/

/-- One-step update map `F(x, e) = max 0 a * √(x ^ 2 + 2 * max e 0)` on `[0, ∞)` for the TCP
window size process (`ocb2.tex:824`). -/
def tcpStep (a : ℝ) (x : Set.Ici (0 : ℝ)) (e : ℝ) : Set.Ici (0 : ℝ) :=
  ⟨max 0 a * Real.sqrt ((x : ℝ) ^ 2 + 2 * max e 0),
    Set.mem_Ici.mpr (mul_nonneg (le_max_left 0 a) (Real.sqrt_nonneg _))⟩

/-- Definitional unfolding of `tcpStep`. -/
theorem tcpStep_def (a : ℝ) :
    tcpStep a = fun (x : Set.Ici (0 : ℝ)) (e : ℝ) ↦
      ⟨max 0 a * Real.sqrt ((x : ℝ) ^ 2 + 2 * max e 0),
        Set.mem_Ici.mpr (mul_nonneg (le_max_left 0 a) (Real.sqrt_nonneg _))⟩ := by rfl

/-- Pointwise evaluation of `tcpStep`. -/
@[simp]
theorem tcpStep_apply (a : ℝ) (x : Set.Ici (0 : ℝ)) (e : ℝ) :
    tcpStep a x e = ⟨max 0 a * Real.sqrt ((x : ℝ) ^ 2 + 2 * max e 0),
      Set.mem_Ici.mpr (mul_nonneg (le_max_left 0 a) (Real.sqrt_nonneg _))⟩ := by rfl

/-- Real-valued coercion of `tcpStep`. -/
theorem coe_tcpStep (a : ℝ) (x : Set.Ici (0 : ℝ)) (e : ℝ) :
    (tcpStep a x e : ℝ) = max 0 a * Real.sqrt ((x : ℝ) ^ 2 + 2 * max e 0) := by rfl

/-- Joint measurability of `(x, e) ↦ tcpStep a x e`. -/
theorem measurable_tcpStep {a : ℝ} :
    Measurable (Function.uncurry (tcpStep a)) := by
  have hval : Measurable fun p : Set.Ici (0 : ℝ) × ℝ ↦
      max 0 a * Real.sqrt ((p.1 : ℝ) ^ 2 + 2 * max p.2 0) := by
    have h1 : Measurable fun p : Set.Ici (0 : ℝ) × ℝ ↦ (p.1 : ℝ) ^ 2 :=
      (measurable_subtype_coe.comp measurable_fst).pow_const 2
    have h2 : Measurable fun p : Set.Ici (0 : ℝ) × ℝ ↦ 2 * max p.2 0 :=
      measurable_const.mul (measurable_snd.max measurable_const)
    exact measurable_const.mul (h1.add h2).sqrt
  exact hval.subtype_mk

/-- Monotonicity of `x ↦ tcpStep a x e` for every shock `e : ℝ`. -/
theorem monotone_tcpStep (a : ℝ) (e : ℝ) :
    Monotone (fun x ↦ tcpStep a x e) := by
  intro x y hxy
  dsimp only
  rw [tcpStep_apply, tcpStep_apply, Subtype.mk_le_mk]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (le_max_left 0 a)
  linarith [pow_le_pow_left₀ x.2 hxy 2]

/-- Markov transition kernel `Q` of the TCP window size process (`ocb2.tex:824–825`). -/
def tcpKernel (a : ℝ) : Kernel (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ)) :=
  srsKernel (tcpStep a) measurable_tcpStep (expMeasure 1)

/-- Definitional unfolding of `tcpKernel`. -/
theorem tcpKernel_def (a : ℝ) :
    tcpKernel a = srsKernel (tcpStep a) measurable_tcpStep (expMeasure 1) := by rfl

/-- Fiberwise probability distribution `(tcpKernel a) x = (expMeasure 1).map (tcpStep a x)`. -/
@[simp]
theorem tcpKernel_apply (a : ℝ) (x : Set.Ici (0 : ℝ)) :
    tcpKernel a x = (expMeasure 1).map (tcpStep a x) := by
  rw [tcpKernel_def, srsKernel_apply]

/-- `tcpKernel a` is a Markov kernel. -/
instance isMarkovKernel_tcpKernel (a : ℝ) : IsMarkovKernel (tcpKernel a) := by
  rw [tcpKernel_def]
  infer_instance

/-- `tcpKernel a` is stochastically monotone for all `a : ℝ`. -/
theorem isStochasticallyMonotoneKernel_tcpKernel (a : ℝ) :
    IsStochasticallyMonotoneKernel (tcpKernel a) := by
  rw [tcpKernel_def]
  exact isStochasticallyMonotoneKernel_srsKernel (tcpStep a) measurable_tcpStep
    (expMeasure 1) (monotone_tcpStep a)

/-! ### Quadratic Lyapunov Function and Geometric Drift -/

/-- Quadratic Lyapunov function `V x = x ^ 2 + 1` on `[0, ∞)`. -/
def tcpV (x : Set.Ici (0 : ℝ)) : ℝ := (x : ℝ) ^ 2 + 1

/-- Definitional unfolding of `tcpV`. -/
theorem tcpV_def : tcpV = fun x : Set.Ici (0 : ℝ) ↦ (x : ℝ) ^ 2 + 1 := by rfl

/-- Pointwise evaluation of `tcpV`. -/
@[simp]
theorem tcpV_apply (x : Set.Ici (0 : ℝ)) : tcpV x = (x : ℝ) ^ 2 + 1 := by rfl

/-- Measurability of `tcpV`. -/
theorem measurable_tcpV : Measurable tcpV := by
  rw [tcpV_def]
  exact (measurable_subtype_coe.pow_const 2).add measurable_const

/-- Lower bound `1 ≤ tcpV x` for all `x : Set.Ici (0 : ℝ)`. -/
theorem one_le_tcpV (x : Set.Ici (0 : ℝ)) : 1 ≤ tcpV x := by
  rw [tcpV_apply]
  linarith [sq_nonneg (x : ℝ)]

/-- Equivalence between `tcpV`-integrability and second-moment integrability on finite
measures. -/
theorem integrable_tcpV_iff {μ : Measure (Set.Ici (0 : ℝ))} [IsFiniteMeasure μ] :
    Integrable tcpV μ ↔ Integrable (fun x : Set.Ici (0 : ℝ) ↦ (x : ℝ) ^ 2) μ := by
  rw [tcpV_def]
  exact ⟨fun h ↦ (h.sub (integrable_const (1 : ℝ))).congr (.of_forall fun x ↦ by simp),
    fun h ↦ h.add (integrable_const (1 : ℝ))⟩

/-- Geometric drift condition for `tcpKernel a` with `tcpV x = x ^ 2 + 1`, `λ = a ^ 2`, and
`β = 1 + a ^ 2` when `0 ≤ a`. -/
theorem tcp_isGeometricDrift {a : ℝ} (ha : 0 ≤ a) :
    IsGeometricDrift (tcpKernel a) tcpV (a ^ 2) (1 + a ^ 2) := by
  rw [tcpKernel_def, isGeometricDrift_srsKernel_iff _ _ _ measurable_tcpV]
  have h_ae : ∀ x : Set.Ici (0 : ℝ), (fun e : ℝ ↦ tcpV (tcpStep a x e)) =ᵐ[expMeasure 1]
      fun e : ℝ ↦ a ^ 2 * (x : ℝ) ^ 2 + 1 + (2 * a ^ 2) * e := fun x ↦ by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with e he
    rw [tcpV_apply, coe_tcpStep, max_eq_right ha, max_eq_left he.le, mul_pow,
      Real.sq_sqrt (by positivity)]
    ring
  have hint_id : Integrable (fun e : ℝ ↦ e) (expMeasure 1) := by
    simpa using TauCeti.Probability.integrable_pow_expMeasure one_pos 1
  refine ⟨sq_nonneg a, by positivity, one_le_tcpV, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact ((integrable_const _).add (hint_id.const_mul _)).congr (h_ae x).symm
  · rw [integral_congr_ae (h_ae x),
      integral_add (integrable_const _) (hint_id.const_mul _),
      integral_const, smul_eq_mul, probReal_univ, one_mul,
      integral_const_mul, TauCeti.Probability.integral_id_expMeasure one_pos, inv_one, mul_one,
      tcpV_apply]
    linarith

/-- Identification of the sublevel set `driftSmallSet tcpV (c ^ 2 + 1)` with `[0, c]` for `0 ≤ c`.
-/
theorem driftSmallSet_tcpV_eq {c : ℝ} (hc : 0 ≤ c) :
    driftSmallSet tcpV (c ^ 2 + 1) = {x : Set.Ici (0 : ℝ) | (x : ℝ) ≤ c} := by
  ext x
  simp only [mem_driftSmallSet_iff, tcpV_apply, mem_ofPred_eq, add_le_add_iff_right]
  exact sq_le_sq₀ x.2 hc

/-! ### Exact Bivariate Exponential Tail Probabilities and Order-Mixing Bounds -/

private lemma expMeasure_Ici_eq_Ioi (y : ℝ) :
    expMeasure 1 (Set.Ici y) = expMeasure 1 (Set.Ioi y) := by
  refine le_antisymm ?_ (measure_mono Set.Ioi_subset_Ici_self)
  have hsub : Set.Ici y ⊆ Set.Ioi y ∪ {y} := fun x hx ↦
    (lt_or_eq_of_le hx).imp_right Eq.symm
  calc expMeasure 1 (Set.Ici y)
      ≤ expMeasure 1 (Set.Ioi y ∪ {y}) := measure_mono hsub
    _ ≤ expMeasure 1 (Set.Ioi y) + expMeasure 1 {y} := measure_union_le _ _
    _ = expMeasure 1 (Set.Ioi y) := by simp [measure_singleton]

/-- Exact bivariate exponential probability
`P{c ^ 2 + 2 * E' ≤ 2 * E} = (1 / 2) * exp (-(c ^ 2 / 2))` for independent unit-rate
exponentials `E, E'` and `0 ≤ c`. -/
theorem expDiffTailProb_eq {c : ℝ} (hc : 0 ≤ c) :
    ((expMeasure 1).prod (expMeasure 1)).real {q : ℝ × ℝ | c ^ 2 + 2 * q.2 ≤ 2 * q.1} =
      (1 / 2) * Real.exp (-(c ^ 2 / 2)) := by
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | c ^ 2 + 2 * q.2 ≤ 2 * q.1}
  have hS_meas : MeasurableSet S :=
    measurableSet_le (measurable_const.add (measurable_const.mul measurable_snd))
      (measurable_const.mul measurable_fst)
  have hprod : ((expMeasure 1).prod (expMeasure 1)) S =
      ∫⁻ y, expMeasure 1 (Set.Ici (c ^ 2 / 2 + y)) ∂(expMeasure 1) := by
    rw [Measure.prod_apply_symm hS_meas]
    refine lintegral_congr fun y ↦ ?_
    congr 1
    ext x
    simp only [S, mem_preimage, mem_ofPred_eq, mem_Ici]
    constructor <;> intro h <;> linarith
  have hae : (fun y : ℝ ↦ expMeasure 1 (Set.Ici (c ^ 2 / 2 + y))) =ᵐ[expMeasure 1]
      fun y : ℝ ↦ ENNReal.ofReal (Real.exp (-(c ^ 2 / 2))) * ENNReal.ofReal (Real.exp (-y)) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with y hy
    have hnonneg : 0 ≤ c ^ 2 / 2 + y :=
      add_nonneg (div_nonneg (pow_nonneg hc 2) (by norm_num)) hy.le
    rw [expMeasure_Ici_eq_Ioi, TauCeti.Probability.measure_Ioi_expMeasure one_pos,
      ite_eq_left_iff.mpr (fun h ↦ absurd hnonneg h), one_mul, neg_add, Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_nonneg _)]
  have hint_exp : Integrable (fun y : ℝ ↦ Real.exp (-y)) (expMeasure 1) := by
    simpa using (TauCeti.Probability.integrable_exp_mul_expMeasure_iff one_pos (t := -1)).mpr
      (by norm_num)
  have hval : ∫ y, Real.exp (-y) ∂(expMeasure 1) = (1 / 2 : ℝ) := by
    rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi one_pos]
    have h2 : (0 : ℝ) < 2 := by norm_num
    have heq : (fun y : ℝ ↦ (1 * Real.exp (-(1 * y))) • Real.exp (-y)) =
        fun y : ℝ ↦ (1 / 2 : ℝ) * ((2 * Real.exp (-(2 * y))) • (1 : ℝ)) := by
      ext y
      simp only [smul_eq_mul, one_mul, mul_one]
      rw [← Real.exp_add]
      have hexp : -y + -y = -(2 * y) := by ring
      rw [hexp]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi (fun y _ ↦ congrFun heq y),
      integral_const_mul,
      ← TauCeti.Probability.integral_expMeasure_eq_integral_Ioi h2 (fun _ ↦ (1 : ℝ))]
    have _ : IsProbabilityMeasure (expMeasure 2) := isProbabilityMeasure_expMeasure h2
    simp
  have hlint : ∫⁻ y, ENNReal.ofReal (Real.exp (-y)) ∂(expMeasure 1) = ENNReal.ofReal (1 / 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_exp (.of_forall fun _ ↦ (Real.exp_pos _).le),
      hval]
  rw [measureReal_def, hprod, lintegral_congr_ae hae,
    lintegral_const_mul _ measurable_neg.exp.ennreal_ofReal, hlint,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.toReal_ofReal (by positivity), mul_comm]

/-- Complement bivariate exponential probability
`P{2 * E < c ^ 2 + 2 * E'} = 1 - (1 / 2) * exp (-(c ^ 2 / 2))` for `0 ≤ c` (`ocb2.tex:839–841`,
with erratum sign correction). -/
theorem expDiffStrictGtProb_eq {c : ℝ} (hc : 0 ≤ c) :
    ((expMeasure 1).prod (expMeasure 1)).real {q : ℝ × ℝ | 2 * q.1 < c ^ 2 + 2 * q.2} =
      1 - (1 / 2) * Real.exp (-(c ^ 2 / 2)) := by
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | c ^ 2 + 2 * q.2 ≤ 2 * q.1}
  have hS_meas : MeasurableSet S :=
    measurableSet_le (measurable_const.add (measurable_const.mul measurable_snd))
      (measurable_const.mul measurable_fst)
  have hcompl : {q : ℝ × ℝ | 2 * q.1 < c ^ 2 + 2 * q.2} = Sᶜ := by
    ext q
    simp only [S, mem_compl_iff, mem_ofPred_eq, not_le]
  rw [hcompl, measureReal_compl hS_meas, probReal_univ, expDiffTailProb_eq hc]

private lemma ae_pos_prod_expMeasure :
    ∀ᵐ q ∂((expMeasure 1).prod (expMeasure 1)), 0 < q.1 ∧ 0 < q.2 := by
  have h1 : ∀ᵐ q ∂((expMeasure 1).prod (expMeasure 1)), 0 < q.1 :=
    (measurePreserving_fst (μ := expMeasure 1) (ν := expMeasure 1)).quasiMeasurePreserving.ae
      (TauCeti.Probability.ae_pos_expMeasure 1)
  have h2 : ∀ᵐ q ∂((expMeasure 1).prod (expMeasure 1)), 0 < q.2 :=
    (measurePreserving_snd (μ := expMeasure 1) (ν := expMeasure 1)).quasiMeasurePreserving.ae
      (TauCeti.Probability.ae_pos_expMeasure 1)
  exact h1.and h2

/-- Exact value of the computable order-mixing lower bound `srsOrderMixLower` on
`C = driftSmallSet tcpV (c ^ 2 + 1) = [0, c]` (`ocb2.tex:830–832`). -/
theorem tcp_srsOrderMixLower_eq {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) :
    srsOrderMixLower (tcpStep a) (driftSmallSet tcpV (c ^ 2 + 1)) (expMeasure 1) =
      (1 / 2) * Real.exp (-(c ^ 2 / 2)) := by
  let C : Set (Set.Ici (0 : ℝ)) := driftSmallSet tcpV (c ^ 2 + 1)
  let Φ : Measure (ℝ × ℝ) := (expMeasure 1).prod (expMeasure 1)
  have hC_eq : C = {x : Set.Ici (0 : ℝ) | (x : ℝ) ≤ c} := driftSmallSet_tcpV_eq hc
  have hle_one : (1 / 2 : ℝ) * Real.exp (-(c ^ 2 / 2)) ≤ 1 := by
    have hexp : Real.exp (-(c ^ 2 / 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    linarith
  have hlower : (1 / 2 : ℝ) * Real.exp (-(c ^ 2 / 2)) ≤
      srsOrderMixLower (tcpStep a) C (expMeasure 1) := by
    refine le_srsOrderMixLower (tcpStep a) C (expMeasure 1) hle_one fun p hp ↦ ?_
    rw [hC_eq, mem_prod] at hp
    have hx' : (p.2 : ℝ) ≤ c := hp.2
    have hsub : {q : ℝ × ℝ | c ^ 2 + 2 * q.2 ≤ 2 * q.1} ≤ᵐ[Φ]
        {q : ℝ × ℝ | tcpStep a p.2 q.2 ≤ tcpStep a p.1 q.1} := by
      filter_upwards [ae_pos_prod_expMeasure] with q hq htail
      change c ^ 2 + 2 * q.2 ≤ 2 * q.1 at htail
      rw [tcpStep_apply, tcpStep_apply, Subtype.mk_le_mk, max_eq_right ha.le]
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) ha.le
      rw [max_eq_left hq.2.le, max_eq_left hq.1.le]
      have hp1sq : 0 ≤ (p.1 : ℝ) ^ 2 := sq_nonneg _
      have hp2sq : (p.2 : ℝ) ^ 2 ≤ c ^ 2 := (sq_le_sq₀ (Set.mem_Ici.mp p.2.2) hc).mpr hx'
      linarith
    rw [← expDiffTailProb_eq hc, measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top Φ _) (measure_mono_ae hsub)
  have hupper : srsOrderMixLower (tcpStep a) C (expMeasure 1) ≤
      (1 / 2 : ℝ) * Real.exp (-(c ^ 2 / 2)) := by
    let p₀ : Set.Ici (0 : ℝ) × Set.Ici (0 : ℝ) := (⟨0, le_rfl⟩, ⟨c, hc⟩)
    have hp₀ : p₀ ∈ C ×ˢ C := by
      rw [hC_eq, mem_prod]
      exact ⟨by simpa [p₀] using hc, by simp [p₀]⟩
    have hae : {q : ℝ × ℝ | tcpStep a p₀.2 q.2 ≤ tcpStep a p₀.1 q.1} =ᵐ[Φ]
        {q : ℝ × ℝ | c ^ 2 + 2 * q.2 ≤ 2 * q.1} := by
      refine ae_pos_prod_expMeasure.mono fun q hq ↦ ?_
      simp only [mem_ofPred_eq]
      rw [tcpStep_apply, tcpStep_apply, Subtype.mk_le_mk, max_eq_right ha.le,
        mul_le_mul_iff_right₀ ha, Real.sqrt_le_sqrt_iff (by positivity),
        max_eq_left hq.2.le, max_eq_left hq.1.le]
      simp [p₀]
    calc srsOrderMixLower (tcpStep a) C (expMeasure 1)
        ≤ Φ.real {q : ℝ × ℝ | tcpStep a p₀.2 q.2 ≤ tcpStep a p₀.1 q.1} :=
          srsOrderMixLower_le_apply (tcpStep a) C (expMeasure 1) hp₀
      _ = Φ.real {q : ℝ × ℝ | c ^ 2 + 2 * q.2 ≤ 2 * q.1} := measureReal_congr hae
      _ = (1 / 2) * Real.exp (-(c ^ 2 / 2)) := expDiffTailProb_eq hc
  exact le_antisymm hupper hlower

/-- Lower bound `(1 / 2) * exp (-(c ^ 2 / 2)) ≤ ε` for the TCP small-set order-mixing constant on
`driftSmallSet tcpV (c ^ 2 + 1)` (`ocb2.tex:830–832`). -/
theorem tcp_smallSetOrderMixEps_ge {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) :
    (1 / 2) * Real.exp (-(c ^ 2 / 2)) ≤
      smallSetOrderMixEps (tcpKernel a) (driftSmallSet tcpV (c ^ 2 + 1)) := by
  rw [← tcp_srsOrderMixLower_eq ha hc, tcpKernel_def]
  exact srsOrderMixLower_le_smallSetOrderMixEps (tcpStep a) measurable_tcpStep _ (expMeasure 1)

/-- Upper bound `1 - ε ≤ 1 - (1 / 2) * exp (-(c ^ 2 / 2))` (`ocb2.tex:838–841`, corrected). -/
theorem tcp_one_sub_smallSetOrderMixEps_le {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) :
    1 - smallSetOrderMixEps (tcpKernel a) (driftSmallSet tcpV (c ^ 2 + 1)) ≤
      1 - (1 / 2) * Real.exp (-(c ^ 2 / 2)) :=
  sub_le_sub_left (tcp_smallSetOrderMixEps_ge ha hc) 1

/-! ### Quantitative Convergence Rate (Theorem 3.1 for the TCP Chain) -/

/-- **Quantitative convergence rate for the TCP window size process**: specialization of
Theorem 3.1 to `tcpKernel a` with `V x = x ^ 2 + 1` and `d = c ^ 2 + 1`. -/
theorem tcp_kolmogorovMetric_le {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c)
    (μ μ' : Measure (Set.Ici (0 : ℝ))) [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hμ : Integrable (fun x : Set.Ici (0 : ℝ) ↦ (x : ℝ) ^ 2) μ)
    (hμ' : Integrable (fun x : Set.Ici (0 : ℝ) ↦ (x : ℝ) ^ 2) μ') (j t : ℕ) :
    kolmogorovMetric (iterLeftMarkovOp μ (tcpKernel a) t)
        (iterLeftMarkovOp μ' (tcpKernel a) t) ≤
      (1 - (1 / 2) * Real.exp (-(c ^ 2 / 2))) ^ j +
        driftGamma (a ^ 2) (1 + a ^ 2) (c ^ 2 + 1) ^ t * (c ^ 2 + 1) ^ ((j : ℤ) - 1) *
          driftH tcpV μ μ' := by
  have hd : (1 : ℝ) ≤ c ^ 2 + 1 := by linarith [sq_nonneg c]
  have hbase := kolmogorovMetric_srs_iterLeftMarkovOp_le (tcpStep a) measurable_tcpStep
    (expMeasure 1) (monotone_tcpStep a) (tcp_isGeometricDrift ha.le) hd μ μ'
    (integrable_tcpV_iff.mpr hμ) (integrable_tcpV_iff.mpr hμ') j t
  rw [← tcpKernel_def a, tcp_srsOrderMixLower_eq ha hc] at hbase
  exact hbase

/-- Extended-nonnegative quantitative convergence rate for the TCP window size process without
second-moment integrability hypotheses on `μ` and `μ'`. -/
theorem tcp_kolmogorovMetric_le_ennreal {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c)
    (μ μ' : Measure (Set.Ici (0 : ℝ))) [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (j t : ℕ) :
    ENNReal.ofReal (kolmogorovMetric (iterLeftMarkovOp μ (tcpKernel a) t)
        (iterLeftMarkovOp μ' (tcpKernel a) t)) ≤
      ENNReal.ofReal ((1 - (1 / 2) * Real.exp (-(c ^ 2 / 2))) ^ j) +
        ENNReal.ofReal (driftGamma (a ^ 2) (1 + a ^ 2) (c ^ 2 + 1) ^ t *
          (c ^ 2 + 1) ^ ((j : ℤ) - 1)) * ennrealDriftH tcpV μ μ' := by
  have hd : (1 : ℝ) ≤ c ^ 2 + 1 := by linarith [sq_nonneg c]
  have hbase := kolmogorovMetric_srs_iterLeftMarkovOp_le_ennreal (tcpStep a) measurable_tcpStep
    (expMeasure 1) (monotone_tcpStep a) (tcp_isGeometricDrift ha.le) hd μ μ' j t
  rw [← tcpKernel_def a, tcp_srsOrderMixLower_eq ha hc] at hbase
  exact hbase

end TcpExample

end Papers.arxiv_2409_19874
