module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Félix del Teso, Julio D. Rossi, "Game
   theoretical asymptotic mean value properties for non-homogeneous p-Laplace problems",
   arXiv:2412.19410, https://arxiv.org/abs/2412.19410, DOI:
   https://doi.org/10.1007/s00526-025-03181-5. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import «Papers».arxiv_2412_19410.DPP
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.Process.HittingTime
/-! # Trajectory Measure, Exit Time, and Payoff for the `p`-Laplacian Gambling House
Sections 2.2 (`main.tex` L751–812) and 6 (`main.tex` L1698–1776) of del Teso and Rossi
(`arXiv:2412.19410v1`): measurable history-dependent strategies, the Ionescu–Tulcea trajectory
measure, geometric exit tail, finite expected stopping time, uniform $L^1$ payoff bounds, and
the minimax inequality $u_I^\varepsilon \le u_{II}^\varepsilon$, proved under standard Lean
axioms. -/
public section
noncomputable section
namespace Papers.arxiv_2412_19410
open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory Topology
local notation "Euc " d:max => EuclideanSpace ℝ (Fin d)
local notation "Hist(" d ", " k ")" => Finset.Iic k → EuclideanSpace ℝ (Fin d)
local notation "Traj(" d ", " κ ", " k ")" =>
  ProbabilityTheory.Kernel.traj (X := fun _ : ℕ ↦ EuclideanSpace ℝ (Fin d)) κ k
local notation "PTraj(" d ", " κ ", " k ", " m ")" =>
  ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ ↦ EuclideanSpace ℝ (Fin d)) κ k m
local notation "gball(" d ", " p ", " x ", " r ")" => ball x (gammaParam d p * r)
local notation "rPos(" p ", " ε ", " c ")" => ε ^ 2 * c ^ (1 - alphaParam p)
local notation "rTow(" p ", " ε ", " c ")" => ε * c ^ (-alphaParam p / 2)
local notation "posCand(" d ", " p ", " ε ", " φ ", " x ", " c ")" =>
  alphaParam p * sSup (Set.image φ (ball x rPos(p, ε, c))) +
    (1 - alphaParam p) * tugOfWarMean d p rTow(p, ε, c) φ x
local notation "negCand(" d ", " p ", " ε ", " φ ", " x ", " c ")" =>
  alphaParam p * sInf (Set.image φ (ball x rPos(p, ε, c))) +
    (1 - alphaParam p) * tugOfWarMean d p rTow(p, ε, c) φ x
/-! ### Section 1: Measurable Strategies, Transition Kernel, and Trajectory Measure -/
/-- Extract the current position $x_k$ from a finite history $(x_0, \dots, x_k)$. -/
def lastPos {d k : ℕ} (h : Hist(d, k)) : Euc d := h ⟨k, Finset.mem_Iic.mpr le_rfl⟩
theorem lastPos_def {d k : ℕ} (h : Hist(d, k)) :
    lastPos h = h ⟨k, Finset.mem_Iic.mpr le_rfl⟩ := by rfl
/-- The current-position projection `lastPos` is measurable. -/
theorem measurable_lastPos {d k : ℕ} : Measurable (lastPos (d := d) (k := k)) :=
  measurable_pi_apply (⟨k, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic k)
/-- Measurable history-dependent strategy for the $p$-Laplacian gambling house. -/
structure GameStrategy (d : ℕ) (p : ℝ) (m M : ℝ → ℝ) (ε : ℝ) where
  /-- Choice of gambling parameter $c \in [m(\varepsilon), M(\varepsilon)]$ from history. -/
  param : (k : ℕ) → Hist(d, k) → ℝ
  /-- Choice of next position in $B_{\varepsilon^2 c^{1 - \alpha}}(x_k)$ on coin-1 heads. -/
  head : (k : ℕ) → Hist(d, k) × ℝ → Euc d
  /-- Choice of next position in $B_{\gamma \varepsilon c^{-\alpha / 2}}(x_k)$ in tug-of-war. -/
  tow : (k : ℕ) → Hist(d, k) × ℝ → Euc d
  /-- Measurability of the parameter choice. -/
  param_measurable : ∀ k, Measurable (param k)
  /-- Range constraint $c \in [m(\varepsilon), M(\varepsilon)]$. -/
  param_mem : ∀ k h, param k h ∈ Icc (m ε) (M ε)
  /-- Joint measurability of the heads move. -/
  head_measurable : ∀ k, Measurable (head k)
  /-- Ball constraint for the heads move. -/
  head_mem : ∀ k h c, c ∈ Icc (m ε) (M ε) → head k (h, c) ∈ ball (lastPos h) rPos(p, ε, c)
  /-- Joint measurability of the tug-of-war move. -/
  tow_measurable : ∀ k, Measurable (tow k)
  /-- Ball constraint for the tug-of-war move. -/
  tow_mem : ∀ k h c, c ∈ Icc (m ε) (M ε) → tow k (h, c) ∈ gball(d, p, lastPos h, rTow(p, ε, c))
/-- Trivial stationary strategy staying at the current position with $c = m(\varepsilon)$. -/
def GameStrategy.stay {d : ℕ} {p : ℝ} {m M : ℝ → ℝ} {ε : ℝ} (hp : 2 < p) (hε : 0 < ε)
    (hm : 0 < m ε) (hmM : m ε ≤ M ε) : GameStrategy d p m M ε where
  param _ _ := m ε; head _ z := lastPos z.1; tow _ z := lastPos z.1
  param_measurable _ := measurable_const; param_mem _ _ := left_mem_Icc.mpr hmM
  head_measurable _ := measurable_lastPos.comp measurable_fst
  head_mem _ _ _ hc := mem_ball_self <|
    mul_pos (sq_pos_of_pos hε) (Real.rpow_pos_of_pos (hm.trans_le hc.1) _)
  tow_measurable _ := measurable_lastPos.comp measurable_fst
  tow_mem _ _ _ hc := mem_ball_self <|
    mul_pos (gammaParam_pos d hp.le) (mul_pos hε (Real.rpow_pos_of_pos (hm.trans_le hc.1) _))
/-- First biased coin with probability $\alpha$ for `true` and $1 - \alpha$ for `false`. -/
def coin1Measure (p : ℝ) : Measure Bool :=
  ENNReal.ofReal (alphaParam p) • Measure.dirac true +
    ENNReal.ofReal (1 - alphaParam p) • Measure.dirac false
/-- Tug-of-war coin on `Fin 3` with weights $\beta / 2$, $\beta / 2$, and $1 - \beta$. -/
def coin2Measure (d : ℕ) (p : ℝ) : Measure (Fin 3) :=
  ENNReal.ofReal (betaParam d p / 2) • Measure.dirac 0 +
    ENNReal.ofReal (betaParam d p / 2) • Measure.dirac 1 +
    ENNReal.ofReal (1 - betaParam d p) • Measure.dirac 2
/-- Normalized Lebesgue measure on the open unit ball $B_1(0) \subset \mathbb{R}^d$. -/
def unitBallMeasure (d : ℕ) : Measure (Euc d) :=
  (volume (ball (0 : Euc d) 1))⁻¹ • volume.restrict (ball (0 : Euc d) 1)
/-- Product driving-noise measure on `Bool × Fin 3 × Euc d` for one round of the game. -/
def stepNoiseMeasure (d : ℕ) (p : ℝ) : Measure (Bool × Fin 3 × Euc d) :=
  (coin1Measure p).prod ((coin2Measure d p).prod (unitBallMeasure d))
private lemma isProb_coin1 {p : ℝ} (hp : 2 < p) : IsProbabilityMeasure (coin1Measure p) := ⟨by
  simp only [coin1Measure, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ .univ,
    indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add (alphaParam_pos hp).le (one_sub_alphaParam_pos (by linarith)).le]
  simp⟩
private lemma isProb_coin2 {d : ℕ} {p : ℝ} (hp : 2 < p) :
    IsProbabilityMeasure (coin2Measure d p) := ⟨by
  simp only [coin2Measure, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ .univ,
    indicator_univ, Pi.one_apply, mul_one]
  have := (betaParam_pos d hp).le; have hβ1 := (one_sub_betaParam_pos d hp.le).le
  rw [← ENNReal.ofReal_add (by linarith) (by linarith), ← ENNReal.ofReal_add (by linarith) hβ1,
    show betaParam d p / 2 + betaParam d p / 2 + (1 - betaParam d p) = 1 by ring,
    ENNReal.ofReal_one]⟩
private lemma isProb_unitBall (d : ℕ) : IsProbabilityMeasure (unitBallMeasure d) := ⟨by
  simp only [unitBallMeasure, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel (isOpen_ball.measure_ne_zero volume (nonempty_ball.mpr one_pos))
    measure_ball_lt_top.ne⟩
theorem isProbabilityMeasure_stepNoiseMeasure {d : ℕ} {p : ℝ} (hp : 2 < p) :
    IsProbabilityMeasure (stepNoiseMeasure d p) := by
  have := isProb_coin1 hp; have := isProb_coin2 (d := d) hp; have := isProb_unitBall d
  exact inferInstanceAs (IsProbabilityMeasure
    ((coin1Measure p).prod ((coin2Measure d p).prod (unitBallMeasure d))))
/-- Deterministic one-step transition map given strategies `S₁`, `S₂`, history `h`, and noise. -/
def gameStepMap {d : ℕ} {p : ℝ} {m M : ℝ → ℝ} {ε : ℝ} (Ω : Set (Euc d)) (isPos : Euc d → Prop)
    (S₁ S₂ : GameStrategy d p m M ε) (k : ℕ) (h : Hist(d, k)) (ξ : Bool × Fin 3 × Euc d) :
    Euc d := by
  classical
  exact let x := lastPos h; if x ∈ Ω then
      let c := if x ∈ Ω ∩ {y | isPos y} then S₂.param k h else S₁.param k h
      if ξ.1 then if x ∈ Ω ∩ {y | isPos y} then S₁.head k (h, c) else S₂.head k (h, c)
      else if ξ.2.1 = 0 then S₁.tow k (h, c) else if ξ.2.1 = 1 then S₂.tow k (h, c)
      else x + (gammaParam d p * rTow(p, ε, c)) • ξ.2.2 else x
private lemma measurable_gameStepMap {d : ℕ} {p : ℝ} {m M : ℝ → ℝ} {ε : ℝ} {Ω : Set (Euc d)}
    {isPos : Euc d → Prop} (hΩ : MeasurableSet Ω) (hisPos : MeasurableSet (Ω ∩ {y | isPos y}))
    (S₁ S₂ : GameStrategy d p m M ε) (k : ℕ) : Measurable (fun z : Hist(d, k) ×
      (Bool × Fin 3 × Euc d) ↦ gameStepMap Ω isPos S₁ S₂ k z.1 z.2) := by
  classical
  have hx : Measurable (fun z : Hist(d, k) × (Bool × Fin 3 × Euc d) ↦ lastPos z.1) :=
    (measurable_lastPos (d := d) (k := k)).comp measurable_fst
  have hc : Measurable (fun z : Hist(d, k) × (Bool × Fin 3 × Euc d) ↦
      if lastPos z.1 ∈ Ω ∩ {y | isPos y} then S₂.param k z.1 else S₁.param k z.1) :=
    Measurable.ite (hx hisPos) ((S₂.param_measurable k).comp measurable_fst)
      ((S₁.param_measurable k).comp measurable_fst)
  have hhc := measurable_fst.prodMk hc
  have hn1 : Measurable (fun z : Hist(d, k) × (Bool × Fin 3 × Euc d) ↦ z.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  refine Measurable.ite (hx hΩ) (Measurable.ite ((measurable_fst.comp measurable_snd)
    (measurableSet_singleton true)) (Measurable.ite (hx hisPos) ((S₁.head_measurable k).comp hhc)
    ((S₂.head_measurable k).comp hhc)) (Measurable.ite (hn1 (measurableSet_singleton 0))
    ((S₁.tow_measurable k).comp hhc) (Measurable.ite (hn1 (measurableSet_singleton 1))
      ((S₂.tow_measurable k).comp hhc) (hx.add ((((hc.pow_const (-alphaParam p / 2)).const_mul
        ε).const_mul (gammaParam d p)).smul (measurable_snd.comp
        (measurable_snd.comp measurable_snd))))))) hx
/-- One-step Markov transition kernel for the $p$-Laplacian gambling house. -/
def gameKernel {d : ℕ} {p : ℝ} {m M : ℝ → ℝ} {ε : ℝ} (Ω : Set (Euc d)) (isPos : Euc d → Prop)
    (S₁ S₂ : GameStrategy d p m M ε) (k : ℕ) : Kernel (Hist(d, k)) (Euc d) :=
  (Kernel.id ×ₖ Kernel.const (Hist(d, k)) (stepNoiseMeasure d p)).map
    (fun z ↦ gameStepMap Ω isPos S₁ S₂ k z.1 z.2)
theorem isMarkovKernel_gameKernel {d : ℕ} {p : ℝ} {m M : ℝ → ℝ} {ε : ℝ} {Ω : Set (Euc d)}
    {isPos : Euc d → Prop} (hp : 2 < p) (hΩ : MeasurableSet Ω)
    (hisPos : MeasurableSet (Ω ∩ {y | isPos y})) (S₁ S₂ : GameStrategy d p m M ε) (k : ℕ) :
    IsMarkovKernel (gameKernel Ω isPos S₁ S₂ k) :=
  have := isProbabilityMeasure_stepNoiseMeasure (d := d) hp
  Kernel.IsMarkovKernel.map _ (measurable_gameStepMap hΩ hisPos S₁ S₂ k)
private lemma gameKernel_apply {d : ℕ} {p : ℝ} {m M : ℝ → ℝ} {ε : ℝ} {Ω : Set (Euc d)}
    {isPos : Euc d → Prop} (hp : 2 < p) (hΩ : MeasurableSet Ω)
    (hisPos : MeasurableSet (Ω ∩ {y | isPos y})) (S₁ S₂ : GameStrategy d p m M ε) (k : ℕ)
    (h : Hist(d, k)) : gameKernel Ω isPos S₁ S₂ k h =
      (stepNoiseMeasure d p).map (gameStepMap Ω isPos S₁ S₂ k h) := by
  have := isProbabilityMeasure_stepNoiseMeasure (d := d) hp
  have hm := measurable_gameStepMap hΩ hisPos S₁ S₂ k
  rw [gameKernel, Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply]
  ext s hs; rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs), lintegral_dirac]; symm
  exact Measure.map_apply (hm.comp (measurable_const.prodMk measurable_id)) hs
private lemma integral_unitBallMeasure_affine {d : ℕ} {x : Euc d} {r : ℝ} (hr : 0 < r)
    (φ : Euc d → ℝ) : ∫ u, φ (x + r • u) ∂(unitBallMeasure d) = ⨍ y in ball x r, φ y := by
  rw [unitBallMeasure, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    ← integral_indicator measurableSet_ball]
  have hind : (fun u : Euc d ↦ (ball (0 : Euc d) 1).indicator (fun u ↦ φ (x + r • u)) u) =
      fun u ↦ (ball (0 : Euc d) r).indicator (fun z ↦ φ (x + z)) (r • u) := by
    ext u; simp only [indicator, mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr, mul_lt_iff_lt_one_right hr]
  have hshift : ∫ z, (ball (0 : Euc d) r).indicator (fun z ↦ φ (x + z)) z =
      ∫ y in ball x r, φ y := by
    rw [← integral_indicator measurableSet_ball,
      ← integral_add_left_eq_self (fun y ↦ (ball x r).indicator φ y) x]
    congr 1; ext z; simp only [indicator, mem_ball, dist_eq_norm, sub_zero, add_sub_cancel_left]
  rw [hind, Measure.integral_comp_smul_of_nonneg (μ := volume)
    (fun z ↦ (ball (0 : Euc d) r).indicator (fun z ↦ φ (x + z)) z) r (hR := hr.le),
    finrank_euclideanSpace_fin, smul_eq_mul, hshift, setAverage_eq, smul_eq_mul, Measure.real,
    Measure.addHaar_ball_of_pos volume x hr, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le d), mul_inv]; ring
private lemma integral_coin1 {p : ℝ} (hp : 2 < p) (ψ : Bool → ℝ) :
    ∫ b, ψ b ∂(coin1Measure p) = alphaParam p * ψ true + (1 - alphaParam p) * ψ false := by
  have : ∀ (r : ℝ) (b : Bool), IsFiniteMeasure (ENNReal.ofReal r • Measure.dirac b) :=
    fun _ _ ↦ ⟨by simp [smul_apply]⟩
  rw [coin1Measure, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (alphaParam_pos hp).le,
    ENNReal.toReal_ofReal (one_sub_alphaParam_pos (by linarith)).le, smul_eq_mul, smul_eq_mul]
private lemma integral_coin2 {d : ℕ} {p : ℝ} (hp : 2 < p) (ψ : Fin 3 → ℝ) :
    ∫ i, ψ i ∂(coin2Measure d p) =
      betaParam d p * ((1 / 2) * ψ 0 + (1 / 2) * ψ 1) + (1 - betaParam d p) * ψ 2 := by
  have : ∀ (r : ℝ) (a : Fin 3), IsFiniteMeasure (ENNReal.ofReal r • Measure.dirac a) :=
    fun _ _ ↦ ⟨by simp [smul_apply]⟩
  rw [coin2Measure, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_add_measure Integrable.of_finite Integrable.of_finite, integral_smul_measure,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by linarith [betaParam_pos d hp]),
    ENNReal.toReal_ofReal (one_sub_betaParam_pos d hp.le).le]
  simp only [smul_eq_mul]; ring
/-- Exact one-step expectation formula for `gameKernel` on a bounded Borel payoff `φ`. -/
theorem integral_gameKernel {d : ℕ} {p : ℝ} {m M : ℝ → ℝ} {ε : ℝ} {Ω : Set (Euc d)}
    {isPos : Euc d → Prop} (hp : 2 < p) (hε : 0 < ε) (hm : 0 < m ε) (hΩ : MeasurableSet Ω)
    (hisPos : MeasurableSet (Ω ∩ {y | isPos y})) (S₁ S₂ : GameStrategy d p m M ε) (k : ℕ)
    (h : Hist(d, k)) {φ : Euc d → ℝ} (hφ : IsBoundedBorel φ) :
    ∫ y, φ y ∂(gameKernel Ω isPos S₁ S₂ k h) = (by
      classical
      let x := lastPos h
      exact if x ∈ Ω then
          let c := if isPos x then S₂.param k h else S₁.param k h
          alphaParam p * φ (if isPos x then S₁.head k (h, c) else S₂.head k (h, c)) +
            (1 - alphaParam p) *
              (betaParam d p * ((1 / 2) * φ (S₁.tow k (h, c)) + (1 / 2) * φ (S₂.tow k (h, c))) +
                (1 - betaParam d p) * (⨍ y in gball(d, p, x, rTow(p, ε, c)), φ y))
        else φ x) := by
  classical
  have := isProb_coin1 hp; have := isProb_coin2 (d := d) hp; have := isProb_unitBall d
  have := isProbabilityMeasure_stepNoiseMeasure (d := d) hp; obtain ⟨B, hB⟩ := hφ.bdd
  have hstep_m : Measurable (gameStepMap Ω isPos S₁ S₂ k h) :=
    (measurable_gameStepMap hΩ hisPos S₁ S₂ k).comp (measurable_const.prodMk measurable_id)
  rw [gameKernel_apply hp hΩ hisPos S₁ S₂ k h,
    integral_map hstep_m.aemeasurable hφ.aestronglyMeasurable]
  set x := lastPos h; by_cases hx : x ∈ Ω
  · have hpos_iff : (x ∈ Ω ∩ {y | isPos y}) ↔ isPos x := by simp [hx]
    set c := if isPos x then S₂.param k h else S₁.param k h
    have hc_mem : c ∈ Icc (m ε) (M ε) := by
      dsimp only [c]; split_ifs; exacts [S₂.param_mem k h, S₁.param_mem k h]
    have hrad_pos : 0 < gammaParam d p * rTow(p, ε, c) := mul_pos (gammaParam_pos d hp.le)
      (mul_pos hε (Real.rpow_pos_of_pos (hm.trans_le hc_mem.1) _))
    let f2 (z : Fin 3 × Euc d) : ℝ := if z.1 = 0 then φ (S₁.tow k (h, c)) else
      if z.1 = 1 then φ (S₂.tow k (h, c)) else φ (x + (gammaParam d p * rTow(p, ε, c)) • z.2)
    have hcomp (b : Bool) (z : Fin 3 × Euc d) : φ (gameStepMap Ω isPos S₁ S₂ k h (b, z)) =
        if b then φ (if isPos x then S₁.head k (h, c) else S₂.head k (h, c)) else f2 z := by
      simp only [gameStepMap, hx, ite_true, hpos_iff, c, x, f2]; split_ifs <;> rfl
    have hm_f : Measurable f2 := Measurable.ite (measurable_fst (measurableSet_singleton 0))
      measurable_const (Measurable.ite (measurable_fst (measurableSet_singleton 1))
        measurable_const (hφ.measurable.comp (measurable_const.add
          (measurable_snd.const_smul (gammaParam d p * rTow(p, ε, c))))))
    have hinner : ∫ z, f2 z ∂((coin2Measure d p).prod (unitBallMeasure d)) =
        betaParam d p * ((1 / 2) * φ (S₁.tow k (h, c)) + (1 / 2) * φ (S₂.tow k (h, c))) +
          (1 - betaParam d p) * (⨍ y in gball(d, p, x, rTow(p, ε, c)), φ y) := by
      rw [integral_prod _ (Integrable.of_bound hm_f.aestronglyMeasurable B (Eventually.of_forall
        fun _ ↦ by simp only [f2, Real.norm_eq_abs]; split_ifs <;> exact hB _)),
        integral_coin2 hp]
      have h2 := integral_unitBallMeasure_affine (x := x) hrad_pos φ
      simp only [f2, ↓reduceIte, Fin.isValue, one_ne_zero, Fin.reduceEq, integral_const,
        probReal_univ, smul_eq_mul, one_mul] at h2 ⊢; rw [h2]
    rw [stepNoiseMeasure, integral_prod (fun ξ ↦ φ (gameStepMap Ω isPos S₁ S₂ k h ξ))
      (Integrable.of_bound (hφ.measurable.comp hstep_m).aestronglyMeasurable B
        (Eventually.of_forall fun _ ↦ by simpa using hB _))]
    simp_rw [hcomp, integral_coin1 hp, ite_true, Bool.false_eq_true, ite_false, integral_const,
      probReal_univ, smul_eq_mul, one_mul, hinner]; simp [hx, c, x]
  · simp [gameStepMap, hx, x]
/-- Swapping strategies and negating `isPos` preserves the one-step transition kernel. -/
theorem gameKernel_swap {d : ℕ} {p : ℝ} {m M : ℝ → ℝ} {ε : ℝ} {Ω : Set (Euc d)}
    {isPos : Euc d → Prop} (hp : 2 < p) (hΩ : MeasurableSet Ω)
    (hisPos : MeasurableSet (Ω ∩ {y | isPos y})) (S₁ S₂ : GameStrategy d p m M ε) (k : ℕ) :
    gameKernel Ω (fun y ↦ ¬ isPos y) S₂ S₁ k = gameKernel Ω isPos S₁ S₂ k := by
  classical
  have hisPos' : MeasurableSet (Ω ∩ {y | ¬ isPos y}) :=
    (show Ω ∩ {y | ¬ isPos y} = Ω \ (Ω ∩ {y | isPos y}) by ext y; simp) ▸ hΩ.diff hisPos
  have := isProb_coin1 hp; have := isProb_coin2 (d := d) hp; have := isProb_unitBall d
  have := isProbabilityMeasure_stepNoiseMeasure (d := d) hp
  let sw : Fin 3 → Fin 3 := fun i ↦ if i = 0 then 1 else if i = 1 then 0 else 2
  let swN : Bool × Fin 3 × Euc d → Bool × Fin 3 × Euc d := fun ξ ↦ (ξ.1, sw ξ.2.1, ξ.2.2)
  have hm_sw : Measurable sw := measurable_of_finite sw
  have hm_swN : Measurable swN := measurable_fst.prodMk
    ((hm_sw.comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))
  have hsw_c2 : (coin2Measure d p).map sw = coin2Measure d p := by
    ext s hs; rw [Measure.map_apply hm_sw hs]
    simp only [coin2Measure, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs,
      Measure.dirac_apply' _ (hm_sw hs), indicator, mem_preimage, Pi.one_apply, sw, ite_true,
      ite_false, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide]
    rw [add_comm (ENNReal.ofReal (betaParam d p / 2) * if 1 ∈ s then 1 else 0)]
  have hsw_noise : (stepNoiseMeasure d p).map swN = stepNoiseMeasure d p := by
    rw [show swN = Prod.map id (Prod.map sw id) from rfl, stepNoiseMeasure,
      ← Measure.map_prod_map _ _ measurable_id (hm_sw.prodMap measurable_id), Measure.map_id,
      ← Measure.map_prod_map _ _ hm_sw measurable_id, hsw_c2, Measure.map_id]
  ext h s hs
  rw [gameKernel_apply hp hΩ hisPos' S₂ S₁ k h, gameKernel_apply hp hΩ hisPos S₁ S₂ k h]
  have hm1 : Measurable (gameStepMap Ω isPos S₁ S₂ k h) :=
    (measurable_gameStepMap hΩ hisPos S₁ S₂ k).comp (measurable_const.prodMk measurable_id)
  conv_rhs => rw [← hsw_noise, Measure.map_map hm1 hm_swN]
  rw [show gameStepMap Ω (fun y ↦ ¬ isPos y) S₂ S₁ k h =
      gameStepMap Ω isPos S₁ S₂ k h ∘ swN by
    funext ⟨b, i, u⟩; simp only [Function.comp_apply, gameStepMap, swN, sw]
    by_cases hx : lastPos h ∈ Ω
    · by_cases hp' : isPos (lastPos h) <;>
        simp only [hx, hp', not_true_eq_false, not_false_eq_true, mem_inter_iff, mem_ofPred_eq,
          and_false, and_true, ite_false, ite_true] <;>
        by_cases h1 : b <;> [simp [h1]; (simp only [h1]; fin_cases i <;> simp);
          simp [h1]; (simp only [h1]; fin_cases i <;> simp)]
    · simp [hx]]
/-- Path-space probability measure induced by strategies `S₁`, `S₂` starting at `x₀`. -/
def gameMeasure {d : ℕ} {p : ℝ} {m M : ℝ → ℝ} {ε : ℝ} {Ω : Set (Euc d)}
    {isPos : Euc d → Prop} (hp : 2 < p) (hΩ : MeasurableSet Ω)
    (hisPos : MeasurableSet (Ω ∩ {y | isPos y})) (S₁ S₂ : GameStrategy d p m M ε)
    (x₀ : Euc d) : Measure (ℕ → Euc d) :=
  have : ∀ k, IsMarkovKernel (gameKernel Ω isPos S₁ S₂ k) :=
    fun k ↦ isMarkovKernel_gameKernel hp hΩ hisPos S₁ S₂ k
  Kernel.traj (gameKernel Ω isPos S₁ S₂) 0 (fun _ ↦ x₀)
theorem gameMeasure_def {d : ℕ} {p : ℝ} {m M : ℝ → ℝ} {ε : ℝ} {Ω : Set (Euc d)}
    {isPos : Euc d → Prop} (hp : 2 < p) (hΩ : MeasurableSet Ω)
    (hisPos : MeasurableSet (Ω ∩ {y | isPos y})) (S₁ S₂ : GameStrategy d p m M ε)
    (x₀ : Euc d) [∀ k, IsMarkovKernel (gameKernel Ω isPos S₁ S₂ k)] :
    gameMeasure hp hΩ hisPos S₁ S₂ x₀ =
      Kernel.traj (gameKernel Ω isPos S₁ S₂) 0 (fun _ ↦ x₀) := by
  rw [gameMeasure]
theorem isProbabilityMeasure_gameMeasure {d : ℕ} {p : ℝ} {m M : ℝ → ℝ} {ε : ℝ}
    {Ω : Set (Euc d)} {isPos : Euc d → Prop} (hp : 2 < p) (hΩ : MeasurableSet Ω)
    (hisPos : MeasurableSet (Ω ∩ {y | isPos y})) (S₁ S₂ : GameStrategy d p m M ε) (x₀ : Euc d) :
    IsProbabilityMeasure (gameMeasure hp hΩ hisPos S₁ S₂ x₀) := by
  have : ∀ k, IsMarkovKernel (gameKernel Ω isPos S₁ S₂ k) :=
    fun k ↦ isMarkovKernel_gameKernel hp hΩ hisPos S₁ S₂ k
  rw [gameMeasure]; infer_instance
theorem gameMeasure_swap {d : ℕ} {p : ℝ} {m M : ℝ → ℝ} {ε : ℝ} {Ω : Set (Euc d)}
    {isPos : Euc d → Prop} (hp : 2 < p) (hΩ : MeasurableSet Ω)
    (hisPos : MeasurableSet (Ω ∩ {y | isPos y}))
    (hisPos' : MeasurableSet (Ω ∩ {y | ¬ isPos y})) (S₁ S₂ : GameStrategy d p m M ε)
    (x₀ : Euc d) :
    gameMeasure hp hΩ hisPos' S₂ S₁ x₀ = gameMeasure hp hΩ hisPos S₁ S₂ x₀ := by
  have hker : gameKernel Ω (fun y ↦ ¬ isPos y) S₂ S₁ = gameKernel Ω isPos S₁ S₂ :=
    funext fun k ↦ gameKernel_swap hp hΩ hisPos S₁ S₂ k
  simp only [gameMeasure]; generalize_proofs h1 h2; revert h1 h2; rw [hker]; intro _ _; rfl
/-! ### Section 2: Exit Stopping Time, Geometric Tail, Finite Expectation, and Payoff -/
/-- First exit time $\tau = \inf \{n \ge 0 \mid \omega_n \notin \Omega\}$ in `WithTop ℕ`. -/
def exitTime {d : ℕ} (Ω : Set (Euc d)) (ω : ℕ → Euc d) : WithTop ℕ :=
  hittingAfter (fun n (ω : ℕ → Euc d) ↦ ω n) Ωᶜ 0 ω
theorem exitTime_def {d : ℕ} (Ω : Set (Euc d)) (ω : ℕ → Euc d) :
    exitTime Ω ω = hittingAfter (fun n (ω : ℕ → Euc d) ↦ ω n) Ωᶜ 0 ω := by rfl
private lemma adapted_coord {d : ℕ} :
    Adapted (Filtration.piLE (X := fun _ : ℕ ↦ Euc d)) (fun n (ω : ℕ → Euc d) ↦ ω n) := fun n ↦ by
  rw [Filtration.piLE_eq_comap_frestrictLe (X := fun _ : ℕ ↦ Euc d) n]
  exact (measurable_lastPos (d := d) (k := n)).comp
    (comap_measurable (Preorder.frestrictLe (π := fun _ : ℕ ↦ Euc d) n))
theorem isStoppingTime_exitTime {d : ℕ} {Ω : Set (Euc d)} (hΩ : MeasurableSet Ω) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ Euc d)) (exitTime Ω) :=
  adapted_coord.isStoppingTime_hittingAfter hΩ.compl
theorem exitTime_le_iff {d : ℕ} {Ω : Set (Euc d)} {ω : ℕ → Euc d} {k : ℕ} :
    exitTime Ω ω ≤ (k : WithTop ℕ) ↔ ∃ j ≤ k, ω j ∉ Ω := by
  simpa [exitTime, mem_compl_iff] using
    (hittingAfter_bot_le_iff (u := fun n (ω : ℕ → Euc d) ↦ ω n) (s := Ωᶜ) (i := k) (ω := ω))
theorem lt_exitTime_iff {d : ℕ} {Ω : Set (Euc d)} {ω : ℕ → Euc d} {k : ℕ} :
    (k : WithTop ℕ) < exitTime Ω ω ↔ ∀ j ≤ k, ω j ∈ Ω := by
  rw [← not_le, exitTime_le_iff]; push Not; rfl
/-- Every step strictly before the exit time lies in $\Omega$. -/
theorem mem_of_lt_exitTime {d : ℕ} {Ω : Set (Euc d)} {ω : ℕ → Euc d} {i : ℕ}
    (h : (i : WithTop ℕ) < exitTime Ω ω) : ω i ∈ Ω := (lt_exitTime_iff.mp h) i le_rfl
/-- At a finite exit time, the trajectory lies in $\Omega^c$. -/
theorem notMem_at_exitTime {d : ℕ} {Ω : Set (Euc d)} {ω : ℕ → Euc d}
    (h : exitTime Ω ω ≠ ⊤) : ω ((exitTime Ω ω).untopD (0 : ℕ)) ∉ Ω := by
  cases hτ : exitTime Ω ω with
  | top => exact (h hτ).elim
  | coe n =>
    simp only [WithTop.untopD_coe]; obtain ⟨j, hj, hjn⟩ := exitTime_le_iff.mp hτ.le
    rcases hj.eq_or_lt with rfl | hlt; · exact hjn
    · have hle : exitTime Ω ω ≤ (j : WithTop ℕ) := exitTime_le_iff.mpr ⟨j, le_rfl, hjn⟩
      rw [hτ] at hle; exact (not_lt_of_ge (WithTop.coe_le_coe.mp hle) hlt).elim
/-- The integer-valued exit time `untopD 0 (exitTime Ω ω)` is measurable. -/
theorem measurable_exitTime_untopD {d : ℕ} {Ω : Set (Euc d)} (hΩ : MeasurableSet Ω) :
    Measurable (fun ω : ℕ → Euc d ↦ (exitTime Ω ω).untopD (0 : ℕ)) :=
  (measurable_of_countable (WithTop.untopD (0 : ℕ))).comp (isStoppingTime_exitTime hΩ).measurable'
/-- Under `Kernel.traj κ k h`, the prefix up to time $k$ equals $h$ almost surely. -/
theorem ae_frestrictLe_traj {d : ℕ} {κ : (k : ℕ) → Kernel (Hist(d, k)) (Euc d)}
    [∀ k, IsMarkovKernel (κ k)] (k : ℕ) (h : Hist(d, k)) :
    ∀ᵐ ω ∂(Traj(d, κ, k) h), Preorder.frestrictLe k ω = h := by
  have hm := (Preorder.measurable_frestrictLe (X := fun _ : ℕ ↦ Euc d) k)
    (measurableSet_singleton h)
  have hmap := congrArg (fun μ : Measure (Hist(d, k)) ↦ μ {h})
    (Kernel.traj_map_frestrictLe_apply (X := fun _ : ℕ ↦ Euc d) (κ := κ) k k h)
  rw [Measure.map_apply (Preorder.measurable_frestrictLe (X := fun _ : ℕ ↦ Euc d) k)
    (measurableSet_singleton h), Kernel.partialTraj_self, Kernel.id_apply,
    Measure.dirac_apply' _ (measurableSet_singleton h), indicator_of_mem rfl] at hmap
  rw [ae_iff, show {ω : ℕ → Euc d | ¬Preorder.frestrictLe k ω = h} =
    (Preorder.frestrictLe (π := fun _ : ℕ ↦ Euc d) k ⁻¹' {h})ᶜ from rfl,
    prob_compl_eq_one_sub hm, show Traj(d, κ, k) h (Preorder.frestrictLe k ⁻¹' {h}) = 1 from
      by simpa [preimage] using hmap, tsub_self]
/-- Matching the $k$-prefix with $h$ forces the $k$-th coordinate to equal `lastPos h`. -/
theorem coord_eq_lastPos_of_frestrictLe {d k : ℕ} {h : Hist(d, k)} {ω : ℕ → Euc d}
    (hω : Preorder.frestrictLe k ω = h) : ω k = lastPos h := by
  simpa [Preorder.frestrictLe, lastPos] using congrFun hω ⟨k, Finset.mem_Iic.mpr le_rfl⟩
private lemma measurableSet_exists_notMem {d : ℕ} {Ω : Set (Euc d)} (hΩ : MeasurableSet Ω)
    (s : Finset ℕ) : MeasurableSet {ω : ℕ → Euc d | ∃ i ∈ s, ω i ∉ Ω} :=
  (show {ω : ℕ → Euc d | ∃ i ∈ s, ω i ∉ Ω} =
      ⋃ i ∈ s, (fun ω : ℕ → Euc d ↦ ω i) ⁻¹' Ωᶜ by ext ω; simp) ▸
    Finset.measurableSet_biUnion _ fun i _ ↦ (measurable_pi_apply i) hΩ.compl
/-- Uniform geometric exit tail bound: for bounded open $\Omega$, exit probabilities decay
geometrically uniformly over all strategies and starting points. -/
theorem exitTime_geometric_tail {d : ℕ} (hd : 0 < d) {p ε : ℝ} (hp : 2 < p) (hε : 0 < ε)
    {m M : ℝ → ℝ} (hm : 0 < m ε) (hmM : m ε ≤ M ε) {Ω : Set (Euc d)} (hΩ : IsOpen Ω)
    (hbddΩ : Bornology.IsBounded Ω) {isPos : Euc d → Prop}
    (hisPos : MeasurableSet (Ω ∩ {y | isPos y})) :
    ∃ (N : ℕ) (q : ℝ), 0 < N ∧ q ∈ Ico (0 : ℝ) 1 ∧
      ∀ (S₁ S₂ : GameStrategy d p m M ε) (x₀ : Euc d) (j : ℕ),
        gameMeasure hp hΩ.measurableSet hisPos S₁ S₂ x₀
          {ω | ((j * N : ℕ) : WithTop ℕ) < exitTime Ω ω} ≤ ENNReal.ofReal (q ^ j) := by
  classical
  have := isProb_coin1 hp; have := isProb_coin2 (d := d) hp; have := isProb_unitBall d
  have := isProbabilityMeasure_stepNoiseMeasure (d := d) hp
  obtain ⟨R₀, hR₀⟩ := hbddΩ.subset_ball (0 : Euc d); set R : ℝ := max R₀ 1
  have hΩR : Ω ⊆ ball (0 : Euc d) R := hR₀.trans (ball_subset_ball (le_max_left _ _))
  let i₀ : Fin d := ⟨0, hd⟩; let e₀ : Euc d := EuclideanSpace.single i₀ 1
  let Su : Set (Euc d) := ball ((3 / 4 : ℝ) • e₀) (1 / 4 : ℝ)
  have hSu_sub : Su ⊆ ball (0 : Euc d) 1 := fun u hu ↦ by
    rw [mem_ball, dist_zero_right]
    have h1 : ‖u - (3 / 4 : ℝ) • e₀‖ < 1 / 4 := by simpa [Su, mem_ball, dist_eq_norm] using hu
    have h2 : ‖(3 / 4 : ℝ) • e₀‖ = 3 / 4 := by simp [norm_smul, e₀]
    linarith [norm_le_norm_sub_add u ((3 / 4 : ℝ) • e₀)]
  have hSu_coord : ∀ u ∈ Su, (1 / 2 : ℝ) < u.ofLp i₀ := fun u hu ↦ by
    have h1 : |u.ofLp i₀ - 3 / 4| ≤ dist u ((3 / 4 : ℝ) • e₀) := by
      simpa [dist_eq_norm, Real.norm_eq_abs, e₀] using
        PiLp.norm_apply_le (u - (3 / 4 : ℝ) • e₀) i₀
    linarith [(abs_lt.mp (h1.trans_lt (mem_ball.mp hu))).1]
  have hSu_meas : unitBallMeasure d Su = ENNReal.ofReal ((1 / 4 : ℝ) ^ d) := by
    rw [unitBallMeasure, smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_ball,
      inter_eq_left.mpr hSu_sub, Measure.addHaar_ball_of_pos volume ((3 / 4 : ℝ) • e₀)
        (by norm_num : (0 : ℝ) < 1 / 4), finrank_euclideanSpace_fin, ← mul_assoc,
      mul_comm (volume (ball (0 : Euc d) 1))⁻¹, mul_assoc, ENNReal.inv_mul_cancel
        (isOpen_ball.measure_ne_zero volume (nonempty_ball.mpr one_pos)) measure_ball_lt_top.ne,
      mul_one]
  set rmin : ℝ := gammaParam d p * rTow(p, ε, M ε)
  have hrmin_pos : 0 < rmin :=
    mul_pos (gammaParam_pos d hp.le) (mul_pos hε (Real.rpow_pos_of_pos (hm.trans_le hmM) _))
  set p₀ : ℝ := (1 - alphaParam p) * (1 - betaParam d p) * (1 / 4 : ℝ) ^ d
  have hα1 := one_sub_alphaParam_pos (p := p) (by linarith)
  have hβ1 := one_sub_betaParam_pos d hp.le
  have hp₀_pos : 0 < p₀ := by positivity
  have hp₀_lt : p₀ < 1 := lt_of_le_of_lt (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num)))
    (by have := alphaParam_pos hp; have := betaParam_pos d hp; nlinarith)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * R / (rmin / 2)); set N : ℕ := max N₀ 1
  set q : ℝ := 1 - p₀ ^ N
  refine ⟨N, q, lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _),
    ⟨by linarith [pow_le_one₀ hp₀_pos.le hp₀_lt.le (n := N)], by linarith [pow_pos hp₀_pos N]⟩,
    fun S₁ S₂ x₀ j ↦ ?_⟩
  let κ := gameKernel Ω isPos S₁ S₂
  have hmk : ∀ k, IsMarkovKernel (κ k) :=
    fun k ↦ isMarkovKernel_gameKernel hp hΩ.measurableSet hisPos S₁ S₂ k
  have hq_nonneg : 0 ≤ q := by linarith [pow_le_one₀ hp₀_pos.le hp₀_lt.le (n := N)]
  have hprob_one {k : ℕ} (h : Hist(d, k)) {s : Set (ℕ → Euc d)}
      (hs : ∀ ω, Preorder.frestrictLe k ω = h → ω ∈ s) : 1 ≤ Traj(d, κ, k) h s :=
    measure_univ (μ := Traj(d, κ, k) h) ▸
      measure_mono_ae ((ae_frestrictLe_traj k h).mono fun ω hω _ ↦ hs ω hω)
  have hnotMem_exit {k m n : ℕ} (h : Hist(d, k)) (hx : lastPos h ∉ Ω) :
      ENNReal.ofReal (p₀ ^ n) ≤ Traj(d, κ, k) h {ω | ∃ i ∈ Finset.Icc k (k + m), ω i ∉ Ω} :=
    (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (pow_le_one₀ hp₀_pos.le hp₀_lt.le)).trans <|
      hprob_one h fun ω hω ↦ ⟨k, Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_right _ _⟩,
        coord_eq_lastPos_of_frestrictLe hω ▸ hx⟩
  have hstep_drift (k : ℕ) (h : Hist(d, k)) (a : ℝ) (hx : lastPos h ∈ Ω)
      (ha : a ≤ (lastPos h).ofLp i₀) :
      ENNReal.ofReal p₀ ≤ κ k h {y | a + rmin / 2 ≤ y.ofLp i₀} := by
    have hm_st : Measurable (gameStepMap Ω isPos S₁ S₂ k h) :=
      (measurable_gameStepMap hΩ.measurableSet hisPos S₁ S₂ k).comp
        (measurable_const.prodMk measurable_id)
    rw [gameKernel_apply hp hΩ.measurableSet hisPos S₁ S₂ k h, Measure.map_apply hm_st
      (isClosed_le continuous_const (PiLp.continuous_apply 2 _ i₀)).measurableSet]
    refine le_trans ?_ (measure_mono (t := _ ⁻¹' _)
      (s := ({false} : Set Bool) ×ˢ (({(2 : Fin 3)} : Set (Fin 3)) ×ˢ Su)) ?_)
    · rw [stepNoiseMeasure, Measure.prod_prod, Measure.prod_prod, hSu_meas,
        show coin1Measure p {false} = ENNReal.ofReal (1 - alphaParam p) by simp [coin1Measure,
          add_apply, smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _)],
        show coin2Measure d p {(2 : Fin 3)} = ENNReal.ofReal (1 - betaParam d p) by
          simp [coin2Measure, add_apply, smul_apply,
            Measure.dirac_apply' _ (measurableSet_singleton _)],
        ← ENNReal.ofReal_mul hβ1.le, ← ENNReal.ofReal_mul hα1.le]
      exact ENNReal.ofReal_le_ofReal (by dsimp [p₀]; ring_nf; rfl)
    · rintro ⟨b, i, u⟩ ⟨hb, hi, hu⟩; simp only [mem_singleton_iff] at hb hi; subst hb hi
      simp only [mem_preimage, mem_ofPred_eq, gameStepMap, hx, ite_true, Bool.false_eq_true,
        ite_false, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
      set c := if lastPos h ∈ Ω ∩ {y | isPos y} then S₂.param k h else S₁.param k h
      have hc_mem : c ∈ Icc (m ε) (M ε) := by
        dsimp only [c]; split_ifs; exacts [S₂.param_mem k h, S₁.param_mem k h]
      have hrad_ge : rmin ≤ gammaParam d p * rTow(p, ε, c) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (hm.trans_le hc_mem.1) hc_mem.2
          (by linarith [alphaParam_pos hp])) hε.le) (gammaParam_nonneg d p)
      have hu_gt := hSu_coord u hu; simp; nlinarith
  let Good (k n : ℕ) (a : ℝ) : Set (ℕ → Euc d) :=
    {ω | (∃ i ∈ Finset.Icc k (k + n), ω i ∉ Ω) ∨ a + (n : ℝ) * (rmin / 2) ≤ (ω (k + n)).ofLp i₀}
  have hGood_meas (k n : ℕ) (a : ℝ) : MeasurableSet (Good k n a) :=
    (measurableSet_exists_notMem hΩ.measurableSet (Finset.Icc k (k + n))).union
      (measurableSet_le measurable_const ((EuclideanSpace.proj i₀).continuous.measurable.comp
        (measurable_pi_apply (X := fun _ : ℕ ↦ Euc d) (k + n))))
  have hGood_ge : ∀ (n k : ℕ) (h : Hist(d, k)) (a : ℝ), a ≤ (lastPos h).ofLp i₀ →
      ENNReal.ofReal (p₀ ^ n) ≤ Traj(d, κ, k) h (Good k n a) := by
    intro n; induction n with
    | zero => intro k h a ha; rw [pow_zero, ENNReal.ofReal_one]; exact hprob_one h fun ω hω ↦
        Or.inr (by simpa [coord_eq_lastPos_of_frestrictLe hω] using ha)
    | succ n ih =>
      intro k h a ha; by_cases hx : lastPos h ∈ Ω
      · have hcomp := congrArg (fun η : Kernel (Hist(d, k)) (ℕ → Euc d) ↦ η h (Good k (n + 1) a))
          (Kernel.traj_comp_partialTraj (X := fun _ : ℕ ↦ Euc d) (κ := κ) (Nat.le_succ k))
        rw [Kernel.comp_apply' _ _ _ (hGood_meas k (n + 1) a)] at hcomp; rw [← hcomp]
        let A : Set (Hist(d, k + 1)) := {h₁ | a + rmin / 2 ≤ (lastPos h₁).ofLp i₀}
        have hA_meas : MeasurableSet A := ((EuclideanSpace.proj i₀).continuous.measurable.comp
          measurable_lastPos) isClosed_Ici.measurableSet
        have hbound : ∀ h₁ ∈ A, ENNReal.ofReal (p₀ ^ n) ≤
            Traj(d, κ, k + 1) h₁ (Good k (n + 1) a) := fun h₁ hh₁ ↦
          (ih (k + 1) h₁ (a + rmin / 2) hh₁).trans (measure_mono fun ω hω ↦ hω.elim
            (fun ⟨i, hi, hiΩ⟩ ↦ Or.inl ⟨i, Finset.mem_Icc.mpr ⟨(Nat.le_succ k).trans
              (Finset.mem_Icc.mp hi).1, by have := (Finset.mem_Icc.mp hi).2; omega⟩, hiΩ⟩)
            fun hge ↦ Or.inr (by
              rw [show k + (n + 1) = k + 1 + n by omega]; push_cast at hge ⊢; linarith))
        have hA_eq :
            PTraj(d, κ, k, k + 1) h A = κ k h {y : Euc d | a + rmin / 2 ≤ y.ofLp i₀} := by
          have hmp := congrArg (fun η : Kernel (Hist(d, k)) (Euc d) ↦
              η h {y : Euc d | a + rmin / 2 ≤ y.ofLp i₀})
            (Kernel.map_partialTraj_succ_self (X := fun _ : ℕ ↦ Euc d) (κ := κ) k)
          rwa [Kernel.map_apply' _ (measurable_pi_apply (⟨k + 1, Finset.mem_Iic.mpr le_rfl⟩ :
            Finset.Iic (k + 1))) _ (isClosed_le continuous_const
              (EuclideanSpace.proj i₀).continuous).measurableSet] at hmp
        calc ENNReal.ofReal (p₀ ^ (n + 1)) = ENNReal.ofReal (p₀ ^ n) * ENNReal.ofReal p₀ := by
              rw [pow_succ, ENNReal.ofReal_mul (pow_nonneg hp₀_pos.le n)]
          _ ≤ ENNReal.ofReal (p₀ ^ n) * PTraj(d, κ, k, k + 1) h A := by
              rw [hA_eq]; exact mul_le_mul_of_nonneg_left (hstep_drift k h a hx ha) bot_le
          _ = ∫⁻ h₁, A.indicator (fun _ ↦ ENNReal.ofReal (p₀ ^ n)) h₁
                ∂(PTraj(d, κ, k, k + 1) h) := by
              rw [lintegral_indicator hA_meas, lintegral_const, Measure.restrict_apply_univ]
          _ ≤ ∫⁻ h₁, Traj(d, κ, k + 1) h₁ (Good k (n + 1) a) ∂(PTraj(d, κ, k, k + 1) h) :=
              lintegral_mono fun h₁ ↦ by by_cases hh₁ : h₁ ∈ A <;> simp [hh₁, hbound]
      · exact (hnotMem_exit h hx).trans (measure_mono fun _ ↦ Or.inl)
  have hstay_block (k : ℕ) (h : Hist(d, k)) :
      Traj(d, κ, k) h {ω | ∀ i ∈ Finset.Icc k (k + N), ω i ∈ Ω} ≤ ENNReal.ofReal q := by
    have hNR : 2 * R < (N : ℝ) * (rmin / 2) :=
      (div_lt_iff₀ (half_pos hrmin_pos)).mp (hN₀.trans_le (Nat.cast_le.mpr (le_max_left _ _)))
    have hexit_ge : ENNReal.ofReal (p₀ ^ N) ≤
        Traj(d, κ, k) h {ω | ∃ i ∈ Finset.Icc k (k + N), ω i ∉ Ω} := by
      by_cases hx : lastPos h ∈ Ω
      · have hc : |(lastPos h).ofLp i₀| ≤ ‖lastPos h‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (lastPos h) i₀
        have hnorm : ‖lastPos h‖ < R := by simpa [mem_ball, dist_zero_right] using hΩR hx
        refine (hGood_ge N k h (-R) (by linarith [(abs_le.mp (hc.trans hnorm.le)).1])).trans
          (measure_mono fun ω hω ↦ hω.elim id fun hge ↦ ⟨k + N, Finset.mem_Icc.mpr
            ⟨Nat.le_add_right _ _, le_rfl⟩, fun hmem ↦ by
              have hnm : ‖ω (k + N)‖ < R := by simpa [mem_ball, dist_zero_right] using hΩR hmem
              have hc' : (ω (k + N)).ofLp i₀ ≤ ‖ω (k + N)‖ := (le_abs_self _).trans (by
                simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (ω (k + N)) i₀)
              linarith⟩)
      · exact hnotMem_exit h hx
    rw [show {ω : ℕ → Euc d | ∀ i ∈ Finset.Icc k (k + N), ω i ∈ Ω} =
        {ω : ℕ → Euc d | ∃ i ∈ Finset.Icc k (k + N), ω i ∉ Ω}ᶜ by ext ω; simp,
      prob_compl_eq_one_sub (measurableSet_exists_notMem hΩ.measurableSet _),
      show q = 1 - p₀ ^ N from rfl, ENNReal.ofReal_sub 1 (pow_nonneg hp₀_pos.le N),
      ENNReal.ofReal_one]; exact tsub_le_tsub_left hexit_ge 1
  change Traj(d, κ, 0) (fun _ ↦ x₀) {ω | ((j * N : ℕ) : WithTop ℕ) < exitTime Ω ω} ≤
    ENNReal.ofReal (q ^ j)
  induction j with
  | zero => rw [pow_zero, ENNReal.ofReal_one]; exact prob_le_one
  | succ j ih =>
    have hstay_eq (m : ℕ) : {ω : ℕ → Euc d | (m : WithTop ℕ) < exitTime Ω ω} =
        {ω : ℕ → Euc d | ∀ i ≤ m, ω i ∈ Ω} := by ext ω; exact lt_exitTime_iff
    have hstay_meas (m : ℕ) : MeasurableSet {ω : ℕ → Euc d | ∀ i ≤ m, ω i ∈ Ω} :=
      (show {ω : ℕ → Euc d | ∀ i ≤ m, ω i ∈ Ω} = ⋂ i ∈ Finset.Iic m,
        (fun ω : ℕ → Euc d ↦ ω i) ⁻¹' Ω by ext ω; simp) ▸
        Finset.measurableSet_biInter _ fun i _ ↦ (measurable_pi_apply i) hΩ.measurableSet
    rw [hstay_eq ((j + 1) * N)]
    have hcomp := congrArg (fun η : Kernel (Hist(d, 0)) (ℕ → Euc d) ↦
        η (fun _ ↦ x₀) {ω | ∀ i ≤ (j + 1) * N, ω i ∈ Ω})
      (Kernel.traj_comp_partialTraj (X := fun _ : ℕ ↦ Euc d) (κ := κ) (Nat.zero_le (j * N)))
    rw [Kernel.comp_apply' _ _ _ (hstay_meas ((j + 1) * N))] at hcomp; rw [← hcomp]
    let B : Set (Hist(d, j * N)) := {h | ∀ i : Finset.Iic (j * N), h i ∈ Ω}
    have hB_meas : MeasurableSet B := (show B = ⋂ i : Finset.Iic (j * N),
        (fun h : Hist(d, j * N) ↦ h i) ⁻¹' Ω by ext h; simp [B]) ▸
      MeasurableSet.iInter fun i ↦ (measurable_pi_apply i) hΩ.measurableSet
    have hpt (h : Hist(d, j * N)) : Traj(d, κ, j * N) h {ω | ∀ i ≤ (j + 1) * N, ω i ∈ Ω} ≤
        B.indicator (fun _ ↦ ENNReal.ofReal q) h := by
      by_cases hh : h ∈ B
      · rw [indicator_of_mem hh]; exact (measure_mono (show {ω : ℕ → Euc d | ∀ i ≤ (j + 1) * N,
          ω i ∈ Ω} ⊆ {ω | ∀ i ∈ Finset.Icc (j * N) (j * N + N), ω i ∈ Ω} from
          fun ω hω i hi ↦ hω i (by linarith [(Finset.mem_Icc.mp hi).2]))).trans
          (hstay_block (j * N) h)
      · rw [indicator_of_notMem hh]
        refine (measure_mono (t := {ω : ℕ → Euc d | Preorder.frestrictLe (j * N) ω = h}ᶜ)
          fun ω hω heq ↦ hh fun i ↦ ?_).trans (ae_iff.mp (ae_frestrictLe_traj (j * N) h)).le
        have hi := congrFun heq i; simp only [Preorder.frestrictLe] at hi; rw [← hi]
        exact hω i.1 ((Finset.mem_Iic.mp i.2).trans (Nat.mul_le_mul_right N (Nat.le_succ j)))
    calc ∫⁻ h, Traj(d, κ, j * N) h {ω | ∀ i ≤ (j + 1) * N, ω i ∈ Ω}
          ∂(PTraj(d, κ, 0, j * N) (fun _ ↦ x₀))
        ≤ ∫⁻ h, B.indicator (fun _ ↦ ENNReal.ofReal q) h ∂(PTraj(d, κ, 0, j * N) (fun _ ↦ x₀)) :=
          lintegral_mono hpt
      _ = ENNReal.ofReal q * PTraj(d, κ, 0, j * N) (fun _ ↦ x₀) B := by
          rw [lintegral_indicator hB_meas, lintegral_const, Measure.restrict_apply_univ]
      _ = ENNReal.ofReal q * Traj(d, κ, 0) (fun _ ↦ x₀)
            {ω | ((j * N : ℕ) : WithTop ℕ) < exitTime Ω ω} := by
          rw [hstay_eq (j * N), ← Kernel.traj_map_frestrictLe_apply (X := fun _ : ℕ ↦ Euc d)
            (κ := κ) 0 (j * N) (fun _ ↦ x₀), Measure.map_apply
            (Preorder.measurable_frestrictLe (X := fun _ : ℕ ↦ Euc d) (j * N)) hB_meas]
          congr 2; ext ω; simp only [mem_preimage, B, mem_ofPred_eq, Preorder.frestrictLe]
          exact ⟨fun h i hi ↦ h ⟨i, Finset.mem_Iic.mpr hi⟩,
            fun h i ↦ h i.1 (Finset.mem_Iic.mp i.2)⟩
      _ ≤ ENNReal.ofReal q * ENNReal.ofReal (q ^ j) := by gcongr
      _ = ENNReal.ofReal (q ^ (j + 1)) := by rw [← ENNReal.ofReal_mul hq_nonneg, pow_succ']
/-- The game terminates almost surely ($\mathbb{P}(\tau = \infty) = 0$) for any strategies. -/
theorem ae_exitTime_ne_top {d : ℕ} (hd : 0 < d) {p ε : ℝ} (hp : 2 < p) (hε : 0 < ε)
    {m M : ℝ → ℝ} (hm : 0 < m ε) (hmM : m ε ≤ M ε) {Ω : Set (Euc d)} (hΩ : IsOpen Ω)
    (hbddΩ : Bornology.IsBounded Ω) {isPos : Euc d → Prop}
    (hisPos : MeasurableSet (Ω ∩ {y | isPos y})) (S₁ S₂ : GameStrategy d p m M ε) (x₀ : Euc d) :
    ∀ᵐ ω ∂(gameMeasure hp hΩ.measurableSet hisPos S₁ S₂ x₀), exitTime Ω ω ≠ ⊤ := by
  obtain ⟨N, q, _, hq, htail⟩ := exitTime_geometric_tail hd hp hε hm hmM hΩ hbddΩ hisPos
  rw [ae_iff]; push Not
  have ht : Tendsto (fun j : ℕ ↦ ENNReal.ofReal (q ^ j)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one hq.1 hq.2)
  exact le_antisymm (ge_of_tendsto' ht fun j : ℕ ↦ (measure_mono (show
    {ω : ℕ → Euc d | exitTime Ω ω = ⊤} ⊆ {ω | ((j * N : ℕ) : WithTop ℕ) < exitTime Ω ω} from
    fun ω (hω : exitTime Ω ω = ⊤) ↦ by simpa [hω] using WithTop.coe_lt_top (j * N))).trans
    (htail S₁ S₂ x₀ j)) bot_le
/-- Uniform finite expected stopping time ($\sup_{S_I, S_{II}, x_0} \mathbb{E}[\tau] < \infty$).
-/
theorem exists_uniform_exitTime_bound {d : ℕ} (hd : 0 < d) {p ε : ℝ} (hp : 2 < p) (hε : 0 < ε)
    {m M : ℝ → ℝ} (hm : 0 < m ε) (hmM : m ε ≤ M ε) {Ω : Set (Euc d)} (hΩ : IsOpen Ω)
    (hbddΩ : Bornology.IsBounded Ω) {isPos : Euc d → Prop}
    (hisPos : MeasurableSet (Ω ∩ {y | isPos y})) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S₁ S₂ : GameStrategy d p m M ε) (x₀ : Euc d),
      Integrable (fun ω ↦ (((exitTime Ω ω).untopD 0 : ℕ) : ℝ))
        (gameMeasure hp hΩ.measurableSet hisPos S₁ S₂ x₀) ∧
      ∫ ω, (((exitTime Ω ω).untopD 0 : ℕ) : ℝ)
        ∂(gameMeasure hp hΩ.measurableSet hisPos S₁ S₂ x₀) ≤ C := by
  obtain ⟨N, q, hN, hq, htail⟩ := exitTime_geometric_tail hd hp hε hm hmM hΩ hbddΩ hisPos
  refine ⟨(N : ℝ) / (1 - q), by positivity [sub_pos.mpr hq.2], fun S₁ S₂ x₀ ↦ ?_⟩
  set μ := gameMeasure hp hΩ.measurableSet hisPos S₁ S₂ x₀
  have hne := ae_exitTime_ne_top hd hp hε hm hmM hΩ hbddΩ hisPos S₁ S₂ x₀
  have hm_τ : Measurable (fun ω : ℕ → Euc d ↦ (((exitTime Ω ω).untopD 0 : ℕ) : ℝ)) :=
    measurable_from_top.comp (measurable_exitTime_untopD hΩ.measurableSet)
  have htail_n (n : ℕ) : μ {ω | (n : WithTop ℕ) < exitTime Ω ω} ≤ ENNReal.ofReal (q ^ (n / N)) :=
    (measure_mono fun _ hω ↦ lt_of_le_of_lt (WithTop.coe_le_coe.mpr (Nat.div_mul_le_self n N))
      hω).trans (htail S₁ S₂ x₀ (n / N))
  have hsum_enn : ∫⁻ ω, ‖(((exitTime Ω ω).untopD 0 : ℕ) : ℝ)‖ₑ ∂μ ≤
      ENNReal.ofReal ((N : ℝ) / (1 - q)) := by
    have hrepr : (fun ω : ℕ → Euc d ↦ ‖(((exitTime Ω ω).untopD 0 : ℕ) : ℝ)‖ₑ) =ᵐ[μ]
        fun ω ↦ ∑' n : ℕ, {ω' : ℕ → Euc d | (n : WithTop ℕ) < exitTime Ω ω'}.indicator
          (fun _ ↦ 1) ω := by
      filter_upwards [hne] with ω hω; cases hτ : exitTime Ω ω with
      | top => exact (hω hτ).elim
      | coe k =>
        simp only [WithTop.untopD_coe, Real.eNorm_natCast]
        rw [tsum_eq_sum (s := Finset.range k) fun n hn ↦ indicator_of_notMem (by
          simpa [hτ] using Nat.le_of_not_lt (mt Finset.mem_range.mpr hn)) _,
          Finset.sum_congr rfl fun n hn ↦ indicator_of_mem (by
            simpa [hτ] using Finset.mem_range.mp hn) _, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, mul_one]
    have hlt_m (n : ℕ) : MeasurableSet {ω : ℕ → Euc d | (n : WithTop ℕ) < exitTime Ω ω} :=
      (show {ω : ℕ → Euc d | (n : WithTop ℕ) < exitTime Ω ω} =
          {ω | exitTime Ω ω ≤ (n : WithTop ℕ)}ᶜ by ext ω; simp [not_le]) ▸
        (Filtration.piLE.le n _ ((isStoppingTime_exitTime hΩ.measurableSet).measurableSet_le
          n)).compl
    rw [lintegral_congr_ae hrepr, lintegral_tsum fun n ↦
      (measurable_const.indicator (hlt_m n)).aemeasurable]
    simp_rw [lintegral_indicator (hlt_m _), lintegral_const, Measure.restrict_apply_univ, one_mul]
    let e : ℕ × Fin N ≃ ℕ := ⟨fun p ↦ p.1 * N + p.2.1, fun n ↦ (n / N, ⟨n % N, Nat.mod_lt n hN⟩),
      fun ⟨j, r⟩ ↦ Prod.ext (by dsimp only; rw [Nat.add_div_of_dvd_right (dvd_mul_left N j),
        Nat.mul_div_cancel j hN, Nat.div_eq_of_lt r.2, add_zero])
        (Fin.ext (by simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.2])),
      fun n ↦ by simpa [mul_comm] using Nat.div_add_mod n N⟩
    have hbij : (∑' n : ℕ, ENNReal.ofReal (q ^ (n / N))) =
        ∑' p : ℕ × Fin N, ENNReal.ofReal (q ^ p.1) := by
      rw [← e.tsum_eq]; exact tsum_congr fun ⟨j, r⟩ ↦ by simp [e, Nat.add_div_of_dvd_right
        (dvd_mul_left N j), Nat.mul_div_cancel j hN, Nat.div_eq_of_lt r.2]
    refine (tsum_le_tsum htail_n).trans_eq ?_; rw [hbij, tsum_prod']
    simp_rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ pow_nonneg hq.1 j)
        (summable_geometric_of_lt_one hq.1 hq.2), tsum_geometric_of_lt_one hq.1 hq.2,
      ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg N), div_eq_mul_inv]
  refine ⟨⟨hm_τ.aestronglyMeasurable, hsum_enn.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
    hm_τ.aestronglyMeasurable]; simp_rw [← Real.eNorm_of_nonneg (Nat.cast_nonneg _)]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity [sub_pos.mpr hq.2]) hsum_enn
/-- Realized game payoff
$-\varepsilon^2 \sum_{i = 0}^{\tau - 1} J_p(f(\omega_i)) + g(\omega_\tau)$ (`main.tex` L1753). -/
def gamePayoff {d : ℕ} (p ε : ℝ) (Ω : Set (Euc d)) (f g : Euc d → ℝ) (ω : ℕ → Euc d) : ℝ :=
  -(ε ^ 2) * ∑ i ∈ Finset.range ((exitTime Ω ω).untopD (0 : ℕ)), signedPower p (f (ω i)) +
    g (ω ((exitTime Ω ω).untopD (0 : ℕ)))
theorem gamePayoff_def {d : ℕ} (p ε : ℝ) (Ω : Set (Euc d)) (f g : Euc d → ℝ) (ω : ℕ → Euc d) :
    gamePayoff p ε Ω f g ω =
      -(ε ^ 2) * ∑ i ∈ Finset.range ((exitTime Ω ω).untopD (0 : ℕ)), signedPower p (f (ω i)) +
        g (ω ((exitTime Ω ω).untopD (0 : ℕ))) := by rfl
theorem gamePayoff_neg {d : ℕ} {p : ℝ} (hp : 1 < p) (ε : ℝ) (Ω : Set (Euc d)) (f g : Euc d → ℝ)
    (ω : ℕ → Euc d) : gamePayoff p ε Ω (-f) (-g) ω = -gamePayoff p ε Ω f g ω := by
  simp only [gamePayoff, Pi.neg_apply, signedPower_neg hp, Finset.sum_neg_distrib]; ring
/-- Expected payoff $\mathbb{E}_{S_I, S_{II}}^{x_0}[\cdots]$ (`\eqref{eq:defi-expectation}`,
`main.tex` L1753). -/
def expectedPayoff {d : ℕ} {p : ℝ} {m M : ℝ → ℝ} {ε : ℝ} {Ω : Set (Euc d)}
    {isPos : Euc d → Prop} (hp : 2 < p) (hΩ : MeasurableSet Ω)
    (hisPos : MeasurableSet (Ω ∩ {y | isPos y})) (f g : Euc d → ℝ)
    (S₁ S₂ : GameStrategy d p m M ε) (x₀ : Euc d) : ℝ :=
  ∫ ω, gamePayoff p ε Ω f g ω ∂(gameMeasure hp hΩ hisPos S₁ S₂ x₀)
theorem expectedPayoff_def {d : ℕ} {p : ℝ} {m M : ℝ → ℝ} {ε : ℝ} {Ω : Set (Euc d)}
    {isPos : Euc d → Prop} (hp : 2 < p) (hΩ : MeasurableSet Ω)
    (hisPos : MeasurableSet (Ω ∩ {y | isPos y})) (f g : Euc d → ℝ)
    (S₁ S₂ : GameStrategy d p m M ε) (x₀ : Euc d) :
    expectedPayoff hp hΩ hisPos f g S₁ S₂ x₀ =
      ∫ ω, gamePayoff p ε Ω f g ω ∂(gameMeasure hp hΩ hisPos S₁ S₂ x₀) := by rfl
theorem expectedPayoff_swap_neg {d : ℕ} {p : ℝ} {m M : ℝ → ℝ} {ε : ℝ} {Ω : Set (Euc d)}
    {isPos : Euc d → Prop} (hp : 2 < p) (hΩ : MeasurableSet Ω)
    (hisPos : MeasurableSet (Ω ∩ {y | isPos y}))
    (hisPos' : MeasurableSet (Ω ∩ {y | ¬ isPos y})) (f g : Euc d → ℝ)
    (S₁ S₂ : GameStrategy d p m M ε) (x₀ : Euc d) :
    expectedPayoff hp hΩ hisPos' (-f) (-g) S₂ S₁ x₀ =
      -expectedPayoff hp hΩ hisPos f g S₁ S₂ x₀ := by
  simp only [expectedPayoff, gameMeasure_swap hp hΩ hisPos hisPos' S₁ S₂ x₀,
    gamePayoff_neg (by linarith : 1 < p), integral_neg]
/-- Value of the game for Player I (`main.tex` L1761). -/
def gameValueI {d : ℕ} {p : ℝ} (m M : ℝ → ℝ) (ε : ℝ) {Ω : Set (Euc d)}
    {isPos : Euc d → Prop} (hp : 2 < p) (hΩ : MeasurableSet Ω)
    (hisPos : MeasurableSet (Ω ∩ {y | isPos y})) (f g : Euc d → ℝ) (x₀ : Euc d) : ℝ :=
  ⨆ S₁ : GameStrategy d p m M ε, ⨅ S₂ : GameStrategy d p m M ε,
    expectedPayoff hp hΩ hisPos f g S₁ S₂ x₀
/-- Value of the game for Player II (`main.tex` L1766). -/
def gameValueII {d : ℕ} {p : ℝ} (m M : ℝ → ℝ) (ε : ℝ) {Ω : Set (Euc d)}
    {isPos : Euc d → Prop} (hp : 2 < p) (hΩ : MeasurableSet Ω)
    (hisPos : MeasurableSet (Ω ∩ {y | isPos y})) (f g : Euc d → ℝ) (x₀ : Euc d) : ℝ :=
  ⨅ S₂ : GameStrategy d p m M ε, ⨆ S₁ : GameStrategy d p m M ε,
    expectedPayoff hp hΩ hisPos f g S₁ S₂ x₀
theorem gameValueI_def {d : ℕ} {p : ℝ} (m M : ℝ → ℝ) (ε : ℝ) {Ω : Set (Euc d)}
    {isPos : Euc d → Prop} (hp : 2 < p) (hΩ : MeasurableSet Ω)
    (hisPos : MeasurableSet (Ω ∩ {y | isPos y})) (f g : Euc d → ℝ) (x₀ : Euc d) :
    gameValueI m M ε hp hΩ hisPos f g x₀ =
      ⨆ S₁ : GameStrategy d p m M ε, ⨅ S₂ : GameStrategy d p m M ε,
        expectedPayoff hp hΩ hisPos f g S₁ S₂ x₀ := by rfl
theorem gameValueII_def {d : ℕ} {p : ℝ} (m M : ℝ → ℝ) (ε : ℝ) {Ω : Set (Euc d)}
    {isPos : Euc d → Prop} (hp : 2 < p) (hΩ : MeasurableSet Ω)
    (hisPos : MeasurableSet (Ω ∩ {y | isPos y})) (f g : Euc d → ℝ) (x₀ : Euc d) :
    gameValueII m M ε hp hΩ hisPos f g x₀ =
      ⨅ S₂ : GameStrategy d p m M ε, ⨆ S₁ : GameStrategy d p m M ε,
        expectedPayoff hp hΩ hisPos f g S₁ S₂ x₀ := by rfl
theorem gameValueI_neg_eq_neg_gameValueII {d : ℕ} {p : ℝ} (m M : ℝ → ℝ) (ε : ℝ)
    {Ω : Set (Euc d)} {isPos : Euc d → Prop} (hp : 2 < p) (hΩ : MeasurableSet Ω)
    (hisPos : MeasurableSet (Ω ∩ {y | isPos y}))
    (hisPos' : MeasurableSet (Ω ∩ {y | ¬ isPos y})) (f g : Euc d → ℝ) (x₀ : Euc d) :
    gameValueI m M ε hp hΩ hisPos' (-f) (-g) x₀ =
      -gameValueII m M ε hp hΩ hisPos f g x₀ := by
  simp only [gameValueI, gameValueII]
  have h1 (S₁ : GameStrategy d p m M ε) :
      (⨅ S₂ : GameStrategy d p m M ε, expectedPayoff hp hΩ hisPos' (-f) (-g) S₁ S₂ x₀) =
        -(⨆ S₂ : GameStrategy d p m M ε, expectedPayoff hp hΩ hisPos f g S₂ S₁ x₀) := by
    simp_rw [expectedPayoff_swap_neg hp hΩ hisPos hisPos' f g _ S₁ x₀, iInf, iSup,
      ← Real.sInf_neg]
    congr 1; ext y; simp only [Set.mem_neg, mem_range, neg_eq_iff_eq_neg]
  simp_rw [h1]; rw [iSup, iInf, ← Real.sSup_neg]
  congr 1; ext y; simp only [Set.mem_neg, mem_range, neg_eq_iff_eq_neg]
/-- Composing a sequence of measurable maps with a measurable `ℕ`-valued index is measurable. -/
theorem measurable_nat_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {F : ℕ → α → β} (hF : ∀ n, Measurable (F n)) {τ : α → ℕ} (hτ : Measurable τ) :
    Measurable fun a ↦ F (τ a) a := fun s hs ↦ by
  rw [show (fun a ↦ F (τ a) a) ⁻¹' s = ⋃ n : ℕ, (τ ⁻¹' {n}) ∩ (F n ⁻¹' s) by
    ext a; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun h ↦ ⟨τ a, rfl, h⟩, fun ⟨_, rfl, h⟩ ↦ h⟩]
  exact MeasurableSet.iUnion fun n ↦ (hτ (measurableSet_singleton n)).inter (hF n hs)
/-- Every index in `Finset.range ((exitTime Ω ω).untopD 0)` is strictly below `exitTime Ω ω`. -/
theorem lt_exitTime_of_mem_range {d : ℕ} {Ω : Set (Euc d)} {ω : ℕ → Euc d}
    (hω : exitTime Ω ω ≠ ⊤) {i : ℕ} (hi : i ∈ Finset.range ((exitTime Ω ω).untopD (0 : ℕ))) :
    (i : WithTop ℕ) < exitTime Ω ω := by
  cases hτ : exitTime Ω ω with
  | top => exact (hω hτ).elim
  | coe k =>
    rw [hτ, WithTop.untopD_coe] at hi; exact WithTop.coe_lt_coe.mpr (Finset.mem_range.mp hi)
/-- The truncated running payoff $J_p(f) \mathbf{1}_\Omega$ is bounded Borel and agrees with
$J_p(f)$ on $\Omega$. -/
theorem isBoundedBorel_fsp {d : ℕ} {p : ℝ} (hp : 1 < p) {Ω : Set (Euc d)} (hΩ : IsOpen Ω)
    (hbddΩ : Bornology.IsBounded Ω) {f : Euc d → ℝ} (hf_cont : ContinuousOn f (closure Ω)) :
    let fsp : Euc d → ℝ := Ω.indicator fun z ↦ signedPower p ((closure Ω).indicator f z)
    IsBoundedBorel fsp ∧ (∀ z ∈ Ω, fsp z = signedPower p (f z)) ∧
      ∃ Bf' : ℝ, 0 ≤ Bf' ∧ ∀ z : Euc d, |fsp z| ≤ Bf' := by
  obtain ⟨Bf, hBf⟩ := hbddΩ.isCompact_closure.exists_bound_of_continuousOn hf_cont
  set Bf' : ℝ := (max Bf 0) ^ (1 / (p - 1))
  have hm : Measurable (Ω.indicator fun z ↦ signedPower p ((closure Ω).indicator f z)) :=
    ((continuous_signedPower hp).measurable.comp
      (measurable_indicator_of_continuousOn isClosed_closure.measurableSet hf_cont)).indicator
      hΩ.measurableSet
  have hbd (z : Euc d) :
      |Ω.indicator (fun w ↦ signedPower p ((closure Ω).indicator f w)) z| ≤ Bf' := by
    by_cases hz : z ∈ Ω
    · rw [indicator_of_mem hz, indicator_of_mem (subset_closure hz), abs_signedPower hp]
      exact Real.rpow_le_rpow (abs_nonneg _) ((Real.norm_eq_abs _ ▸
        hBf z (subset_closure hz)).trans (le_max_left _ _)) (div_pos one_pos (by linarith)).le
    · simpa [hz] using Real.rpow_nonneg (le_max_right Bf 0) _
  exact ⟨(isBoundedBorel_def _).mpr ⟨hm, Bf', hbd⟩, fun z hz ↦ by simp [hz, subset_closure hz],
    Bf', Real.rpow_nonneg (le_max_right Bf 0) _, hbd⟩
/-- Uniform $L^1$ integrability and uniform bound on `expectedPayoff` over all strategies. -/
theorem exists_uniform_expectedPayoff_bound {d : ℕ} (hd : 0 < d) {p ε : ℝ} (hp : 2 < p)
    (hε : 0 < ε) {m M : ℝ → ℝ} (hm : 0 < m ε) (hmM : m ε ≤ M ε) {Ω : Set (Euc d)} (hΩ : IsOpen Ω)
    (hbddΩ : Bornology.IsBounded Ω) {isPos : Euc d → Prop}
    (hisPos : MeasurableSet (Ω ∩ {y | isPos y})) {f g : Euc d → ℝ}
    (hf_cont : ContinuousOn f (closure Ω)) (hg_meas : Measurable (Ωᶜ.indicator g))
    (hg_bdd : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) :
    ∃ K : ℝ, ∀ (S₁ S₂ : GameStrategy d p m M ε) (x₀ : Euc d),
      Integrable (gamePayoff p ε Ω f g) (gameMeasure hp hΩ.measurableSet hisPos S₁ S₂ x₀) ∧
      |expectedPayoff hp hΩ.measurableSet hisPos f g S₁ S₂ x₀| ≤ K := by
  obtain ⟨C, _, hC⟩ := exists_uniform_exitTime_bound hd hp hε hm hmM hΩ hbddΩ hisPos
  obtain ⟨hfsp_bb, hfsp_eq, Bf', _, hBf'⟩ :=
    isBoundedBorel_fsp (p := p) (by linarith) hΩ hbddΩ hf_cont
  obtain ⟨Bg, hBg⟩ := hg_bdd; set Bg' : ℝ := max Bg 0
  refine ⟨ε ^ 2 * Bf' * C + Bg', fun S₁ S₂ x₀ ↦ ?_⟩
  set μ := gameMeasure hp hΩ.measurableSet hisPos S₁ S₂ x₀
  have := isProbabilityMeasure_gameMeasure hp hΩ.measurableSet hisPos S₁ S₂ x₀
  have hne := ae_exitTime_ne_top hd hp hε hm hmM hΩ hbddΩ hisPos S₁ S₂ x₀
  obtain ⟨hτ_int, hτ_le⟩ := hC S₁ S₂ x₀
  let fsp := Ω.indicator fun z ↦ signedPower p ((closure Ω).indicator f z)
  let payInd (ω : ℕ → Euc d) : ℝ := -(ε ^ 2) * ∑ i ∈ Finset.range
    ((exitTime Ω ω).untopD (0 : ℕ)), fsp (ω i) + Ωᶜ.indicator g (ω ((exitTime Ω ω).untopD 0))
  have hpay_ae : gamePayoff p ε Ω f g =ᵐ[μ] payInd := by
    filter_upwards [hne] with ω hω
    have hs := Finset.sum_congr rfl fun i hi ↦
      (hfsp_eq _ (mem_of_lt_exitTime (lt_exitTime_of_mem_range hω hi))).symm
    simp only [gamePayoff, payInd, fsp, hs,
      indicator_of_mem (mem_compl (notMem_at_exitTime hω)) g]
  have hpayInd_m : Measurable payInd :=
    have hm_τ := measurable_exitTime_untopD hΩ.measurableSet
    ((measurable_nat_comp (fun n ↦ Finset.measurable_sum _ fun i _ ↦
      hfsp_bb.measurable.comp (measurable_pi_apply i)) hm_τ).const_mul _).add
      (measurable_nat_comp (fun n ↦ hg_meas.comp (measurable_pi_apply n)) hm_τ)
  have hdom : Integrable (fun ω ↦ ε ^ 2 * Bf' * (((exitTime Ω ω).untopD 0 : ℕ) : ℝ) + Bg') μ :=
    (hτ_int.const_mul _).add (integrable_const _)
  have hbound : ∀ᵐ ω ∂μ, ‖gamePayoff p ε Ω f g ω‖ ≤
      ε ^ 2 * Bf' * (((exitTime Ω ω).untopD 0 : ℕ) : ℝ) + Bg' := by
    filter_upwards [hne] with ω hω; rw [Real.norm_eq_abs, gamePayoff]
    have h1 : |∑ i ∈ Finset.range ((exitTime Ω ω).untopD (0 : ℕ)), signedPower p (f (ω i))| ≤
        (((exitTime Ω ω).untopD 0 : ℕ) : ℝ) * Bf' := (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i hi ↦
        (hfsp_eq _ (mem_of_lt_exitTime (lt_exitTime_of_mem_range hω hi))) ▸ hBf' (ω i)).trans_eq
        (by simp [nsmul_eq_mul]))
    have ht := abs_add_le (-(ε ^ 2) * ∑ i ∈ Finset.range ((exitTime Ω ω).untopD (0 : ℕ)),
      signedPower p (f (ω i))) (g (ω ((exitTime Ω ω).untopD (0 : ℕ))))
    rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ε)] at ht
    nlinarith [sq_nonneg ε, (hBg _ (notMem_at_exitTime hω)).trans (le_max_left Bg 0)]
  have hint := hdom.mono' (hpayInd_m.aestronglyMeasurable.congr hpay_ae.symm) hbound
  refine ⟨hint, ?_⟩; rw [expectedPayoff]
  calc |∫ ω, gamePayoff p ε Ω f g ω ∂μ|
      ≤ ∫ ω, ‖gamePayoff p ε Ω f g ω‖ ∂μ := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (gamePayoff p ε Ω f g)
    _ ≤ ∫ ω, (ε ^ 2 * Bf' * (((exitTime Ω ω).untopD 0 : ℕ) : ℝ) + Bg') ∂μ :=
        integral_mono_ae hint.norm hdom hbound
    _ = ε ^ 2 * Bf' * (∫ ω, (((exitTime Ω ω).untopD 0 : ℕ) : ℝ) ∂μ) + Bg' := by
        rw [integral_add (hτ_int.const_mul _) (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, one_smul]
    _ ≤ ε ^ 2 * Bf' * C + Bg' := by gcongr
/-- Minimax inequality $u_I^\varepsilon(x_0) \le u_{II}^\varepsilon(x_0)$ (`main.tex` L1773). -/
theorem gameValueI_le_gameValueII {d : ℕ} (hd : 0 < d) {p ε : ℝ} (hp : 2 < p) (hε : 0 < ε)
    {m M : ℝ → ℝ} (hm : 0 < m ε) (hmM : m ε ≤ M ε) {Ω : Set (Euc d)} (hΩ : IsOpen Ω)
    (hbddΩ : Bornology.IsBounded Ω) {isPos : Euc d → Prop}
    (hisPos : MeasurableSet (Ω ∩ {y | isPos y})) {f g : Euc d → ℝ}
    (hf_cont : ContinuousOn f (closure Ω)) (hg_meas : Measurable (Ωᶜ.indicator g))
    (hg_bdd : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) (x₀ : Euc d) :
    gameValueI m M ε hp hΩ.measurableSet hisPos f g x₀ ≤
      gameValueII m M ε hp hΩ.measurableSet hisPos f g x₀ := by
  have : Nonempty (GameStrategy d p m M ε) := ⟨GameStrategy.stay hp hε hm hmM⟩
  obtain ⟨K, hK⟩ := exists_uniform_expectedPayoff_bound hd hp hε hm hmM hΩ hbddΩ hisPos
    hf_cont hg_meas hg_bdd
  have hbdd_lo (S₁ : GameStrategy d p m M ε) :
      BddBelow (range fun S₂ ↦ expectedPayoff hp hΩ.measurableSet hisPos f g S₁ S₂ x₀) :=
    ⟨-K, by rintro _ ⟨S₂, rfl⟩; exact (abs_le.mp (hK S₁ S₂ x₀).2).1⟩
  have hbdd_hi (S₂ : GameStrategy d p m M ε) :
      BddAbove (range fun S₁ ↦ expectedPayoff hp hΩ.measurableSet hisPos f g S₁ S₂ x₀) :=
    ⟨K, by rintro _ ⟨S₁, rfl⟩; exact (abs_le.mp (hK S₁ S₂ x₀).2).2⟩
  rw [gameValueI_def, gameValueII_def]; exact ciSup_le fun S₁ ↦ le_ciInf fun S₂ ↦
    (ciInf_le (hbdd_lo S₁) S₂).trans (le_ciSup (hbdd_hi S₂) S₁)
end Papers.arxiv_2412_19410
