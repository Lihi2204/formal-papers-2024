module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Badolle, Ankit Gupta, Mustafa
   Khammash, "Unbiased Estimation of Second-Order Parameter Sensitivities for Stochastic
   Reaction Networks", arXiv:2410.11471v1, https://arxiv.org/abs/2410.11471, DOI:
   https://doi.org/10.1137/24m1710097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11471.CoupledBranching
public import Papers.arxiv_2410_11471.FirstOrderSensitivity

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Double Bernoulli Path Algorithm: First- and Second-Term Representations

Formalization of Section 3.1 of Badolle–Gupta–Khammash (`arXiv:2410.11471v1`,
`main.tex`) under standard Lean axioms:

1. **First-term Double BPA**: `firstTerm_eq_splitCoupling`,
   `firstTerm_eq_splitCoupling_jumpProcess`, `firstTerm_eq_splitCoupling_outer`.
2. **Matrix-Jacobian & Hessian symmetry (`main.tex:289-294`)**:
   `sum_partialDeriv_mul_stateDiff_sensitivity_eq`, `secondOrderCrossTerm`,
   `secondOrderCrossTerm_def`, `secondOrderPathFunctional_eq_first_plus_cross`,
   `secondOrderCrossTerm_matrix_transpose`, and `literal_secondTerm_eq_diff_vanishes`.
3. **Adapted first-order BPA & second-term Double BPA**:
   `integral_firstOrderSensitivity_eq_double_integral`,
   `integral_firstOrderSensitivity_pair_eq_splitCoupling`, `secondTerm_eq_nested_splitCoupling`,
   `secondTerm_eq_nested_splitCoupling_outer`, `srnSplitCoupling_trajectory_fubini_fst`, and
   `srnSplitCoupling_trajectory_fubini_snd`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval Matrix NNReal Topology

namespace Papers.arxiv_2410_11471

local instance instSigmaFiniteSrnSplitCouplingLaw {N M d : ℕ} (net : ReactionNetwork N M d)
    (θ : Fin d → ℝ) (x₁ x₂ : Fin N → ℕ) :
    SigmaFinite (net.srnSplitCouplingLaw θ x₁ x₂) := by
  have := instIsProbabilityMeasureSrnSplitCouplingLaw net θ x₁ x₂
  exact @IsFiniteMeasure.toSigmaFinite _ _ _ inferInstance

local instance instSFiniteSrnSplitCouplingLaw {N M d : ℕ} (net : ReactionNetwork N M d)
    (θ : Fin d → ℝ) (x₁ x₂ : Fin N → ℕ) :
    SFinite (net.srnSplitCouplingLaw θ x₁ x₂) := by
  have := instSigmaFiniteSrnSplitCouplingLaw net θ x₁ x₂
  exact inferInstance

/-! ### 1. First-Term Double BPA Representation (Section 3.1.1, Eq. (12)) -/

section FirstTermDoubleBPA

variable {N M d : ℕ}

private lemma jumpProcess_at_jumpTime_eq {S : Type*} {ω : ℕ → S × ℝ≥0∞}
    (hpos : ∀ k : ℕ, 0 < (ω (k + 1)).2) {T : ℝ≥0} {p : ℕ} (hp : jumpTime ω p < (T : ℝ≥0∞)) :
    jumpProcess ω (jumpTime ω p).toReal.toNNReal = (ω p).1 := by
  have hne : jumpTime ω p ≠ ⊤ := ne_top_of_lt hp
  have hcoe : (((jumpTime ω p).toReal.toNNReal : ℝ≥0) : ℝ≥0∞) = jumpTime ω p := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hne]
  exact jumpProcess_eq_of_mem hcoe.symm.le
    (hcoe.trans_lt (by rw [jumpTime_succ]; exact ENNReal.lt_add_right hne (hpos p).ne'))

/-- Continuity in the remaining time horizon `r` of the discrete state difference
`Δ_{ζ_k} Ψ_θ(x, f, r)`. -/
theorem continuous_stateDiff_expectedOutput {net : ReactionNetwork N M d}
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U)
    (hreg : ∀ k : Fin M, ∀ x : Fin N → ℕ, ContDiffOn ℝ 1 (net.propensity k x) U)
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) {θ : Fin d → ℝ} (hθ : θ ∈ U)
    (k : Fin M) (x : Fin N → ℕ) :
    Continuous (fun r : ℝ ↦
      stateDiff (net.stoich k) (fun y ↦ net.expectedOutput θ y f r.toNNReal) x) := by
  simp only [stateDiff_apply, ← ReactionNetwork.srnJumpMap_apply]
  exact ((net.continuousOn_expectedOutput hdyn hreg hf (net.srnJumpMap k x)).comp_continuous
    (continuous_const.prodMk continuous_id) fun _ ↦ ⟨hθ, trivial⟩).sub
    ((net.continuousOn_expectedOutput hdyn hreg hf x).comp_continuous
      (continuous_const.prodMk continuous_id) fun _ ↦ ⟨hθ, trivial⟩)

/-- Continuity in `s` of `Δ_{ζ_k} Ψ_θ(x, f, T - s)`. -/
theorem continuous_expectedOutput_sub_stoich {net : ReactionNetwork N M d}
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U)
    (hreg : ∀ k : Fin M, ∀ x : Fin N → ℕ, ContDiffOn ℝ 1 (net.propensity k x) U)
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) {θ : Fin d → ℝ} (hθ : θ ∈ U)
    (T : ℝ) (k : Fin M) (x : Fin N → ℕ) :
    Continuous (fun s : ℝ ↦
      stateDiff (net.stoich k) (fun y ↦ net.expectedOutput θ y f (T - s).toNNReal) x) :=
  (continuous_stateDiff_expectedOutput hdyn hreg hf hθ k x).comp
    (continuous_const.sub continuous_id)

/-- Uniform polynomial-exponential bound on `[0, T]` for `|ψ z t.toNNReal|`. -/
theorem abs_sub_exp_popLyapunov_le {ψ : (Fin N → ℕ) → ℝ≥0 → ℝ} {K c : ℝ}
    (hK : 0 ≤ K) (hc : 0 ≤ c) {m : ℕ}
    (hψ : ∀ (r : ℝ≥0) (z : Fin N → ℕ), |ψ z r| ≤ K * Real.exp (c * (r : ℝ)) * popLyapunov m z)
    (T : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (z : Fin N → ℕ) :
    |ψ z t.toNNReal| ≤ (K * Real.exp (c * T)) * popLyapunov m z :=
  (hψ _ z).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (by rw [Real.coe_toNNReal _ ht0]; exact htT) hc)) hK)
    (popLyapunov_nonneg _ _))

/-- Fubini and path-integrability helper for products `D(X_θ(s)) Δ_{ζ_k} ψ(X_θ(s), T - s)`. -/
theorem propensityDeriv_mul_stateDiff_fubini (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U) {θ : Fin d → ℝ} (hθ : θ ∈ U)
    (x₀ : Fin N → ℕ) (T : ℝ≥0) (k : Fin M) {D : (Fin N → ℕ) → ℝ} {K₁ : ℝ} (hK₁ : 0 ≤ K₁)
    {m₁ : ℕ} (hD : ∀ y, |D y| ≤ K₁ * popLyapunov m₁ y)
    {ψ : (Fin N → ℕ) → ℝ≥0 → ℝ} {K₂ c₂ : ℝ} (hK₂ : 0 ≤ K₂) (hc₂ : 0 ≤ c₂) {m₂ : ℕ}
    (hψ_bd : ∀ (r : ℝ≥0) (z : Fin N → ℕ), |ψ z r| ≤ K₂ * Real.exp (c₂ * (r : ℝ)) * popLyapunov m₂ z)
    (hψ_cont : ∀ y : Fin N → ℕ, Continuous (fun s : ℝ ↦
      stateDiff (net.stoich k) (fun z ↦ ψ z ((T : ℝ) - s).toNNReal) y)) :
    let G : ℝ → (Fin N → ℕ) → ℝ := fun s y ↦
      D y * stateDiff (net.stoich k) (fun z ↦ ψ z ((T : ℝ) - s).toNNReal) y
    IntervalIntegrable (fun u ↦ ∫ ω, G u (jumpProcess ω u.toNNReal) ∂net.srnLaw θ x₀) volume 0
      (T : ℝ) ∧
    Integrable (fun ω ↦ ∫ s in (0 : ℝ)..(T : ℝ), G s (jumpProcess ω s.toNNReal))
      (net.srnLaw θ x₀) ∧
    (∫ u in (0 : ℝ)..(T : ℝ), ∫ ω, G u (jumpProcess ω u.toNNReal) ∂net.srnLaw θ x₀) =
      ∫ ω, (∫ s in (0 : ℝ)..(T : ℝ), G s (jumpProcess ω s.toNNReal)) ∂net.srnLaw θ x₀ := by
  obtain ⟨cM, hcM, hmomM⟩ := net.integral_popLyapunov_jumpProcess_le_of_dynkinOn hdyn (m₁ + m₂)
  let K : ℝ := K₁ * (K₂ * Real.exp (c₂ * (T : ℝ)) * ((1 + (net.maxStoichNorm : ℝ)) ^ m₂ + 1))
  refine ReactionNetwork.trajectory_integral_fubini_of_lyapunov (G := fun s y ↦
      D y * stateDiff (net.stoich k) (fun z ↦ ψ z ((T : ℝ) - s).toNNReal) y)
    (net.integrable_popLyapunov_jumpProcess_of_dynkinOn hdyn hθ (m₁ + m₂) · x₀)
    (hmomM θ hθ · x₀) hcM (fun y ↦ (continuous_const.mul (hψ_cont y)).measurable)
    (K := K) (by positivity) fun s hs y ↦ ?_
  have hψ (z : Fin N → ℕ) := abs_sub_exp_popLyapunov_le hK₂ hc₂ hψ_bd (T : ℝ)
    (sub_nonneg.mpr hs.2) (sub_le_self _ hs.1) z
  rw [abs_mul]
  exact (mul_le_mul (hD y) (net.abs_stateDiff_le_of_popLyapunov (by positivity) hψ k y)
    (abs_nonneg _) (mul_nonneg hK₁ (popLyapunov_nonneg _ _))).trans_eq
    (by rw [← popLyapunov_mul]; dsimp [K]; ring)

/-- Piecewise-constant jump-interval decomposition for
`∑_k 𝔼[∫_0^T D_k(X(s)) Δ_{ζ_k} ψ(X(s), T - s) ds]`. -/
theorem sum_propensity_stateDiff_eq_tsum (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U) {θ : Fin d → ℝ} (hθ : θ ∈ U)
    (x₀ : Fin N → ℕ) (T : ℝ≥0) {D : Fin M → (Fin N → ℕ) → ℝ} {K₁ : ℝ} (hK₁ : 0 ≤ K₁) {m₁ : ℕ}
    (hD : ∀ k y, |D k y| ≤ K₁ * popLyapunov m₁ y)
    {ψ : (Fin N → ℕ) → ℝ≥0 → ℝ} {K₂ c₂ : ℝ} (hK₂ : 0 ≤ K₂) (hc₂ : 0 ≤ c₂) {m₂ : ℕ}
    (hψ_bd : ∀ (r : ℝ≥0) (z : Fin N → ℕ), |ψ z r| ≤ K₂ * Real.exp (c₂ * (r : ℝ)) * popLyapunov m₂ z)
    (hψ_cont : ∀ k y, Continuous (fun s : ℝ ↦
      stateDiff (net.stoich k) (fun z ↦ ψ z ((T : ℝ) - s).toNNReal) y))
    {rhs : (ℕ → (Fin N → ℕ) × ℝ≥0∞) → ℕ → Fin M → ℝ}
    (hrhs : ∀ ω p k, jumpTime ω p < (T : ℝ≥0∞) →
      (∫ s in (jumpTime ω p).toReal..(min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal,
        stateDiff (net.stoich k) (fun y ↦ ψ y ((T : ℝ) - s).toNNReal) (ω p).1) = rhs ω p k) :
    (∑ k : Fin M, ∫ ω, (∫ s in (0 : ℝ)..(T : ℝ),
      D k (jumpProcess ω s.toNNReal) * stateDiff (net.stoich k)
        (fun y ↦ ψ y ((T : ℝ) - s).toNNReal) (jumpProcess ω s.toNNReal)) ∂net.srnLaw θ x₀) =
      ∫ ω, (∑' p : ℕ, if jumpTime ω p < (T : ℝ≥0∞) then
        ∑ k : Fin M, D k (ω p).1 * rhs ω p k else 0) ∂net.srnLaw θ x₀ := by
  have hint_k (k : Fin M) := (propensityDeriv_mul_stateDiff_fubini net hdyn hθ x₀ T k hK₁
    (hD k) hK₂ hc₂ hψ_bd (hψ_cont k)).2.1
  rw [← MeasureTheory.integral_finsetSum _ fun k _ ↦ hint_k k]
  refine integral_congr_ae ?_
  filter_upwards [net.ae_jumpCountAt_lt_top_of_dynkinOn hdyn hθ x₀] with ω hfin
  have hfinT : jumpCountAt ω T < ⊤ := hfin T
  let H : Fin M → (Fin N → ℕ) → ℝ → ℝ := fun k x s ↦
    D k x * stateDiff (net.stoich k) (fun y ↦ ψ y ((T : ℝ) - s).toNNReal) x
  have hH_int (k : Fin M) (x : Fin N → ℕ) : IntervalIntegrable (H k x) volume 0 (T : ℝ) :=
    (continuous_const.mul (hψ_cont k x)).intervalIntegrable 0 T
  rw [← intervalIntegral.integral_finsetSum fun k _ ↦
    intervalIntegrable_jumpProcess_of_jumpCountAt_lt_top hfinT (hH_int k)]
  have htsum := integral_jumpProcess_interval_eq_tsum hfinT (H := fun x s ↦ ∑ k : Fin M, H k x s)
    fun x ↦ by convert IntervalIntegrable.sum Finset.univ fun k _ ↦ hH_int k x using 1; ext s; simp
  dsimp only [H] at htsum ⊢; rw [htsum]; refine tsum_congr fun p ↦ ?_
  by_cases hp : jumpTime ω p < (T : ℝ≥0∞)
  · simp only [hp, ↓reduceIte]
    have hsub_int (k : Fin M) : IntervalIntegrable (fun s ↦ H k (ω p).1 s) volume
        (jumpTime ω p).toReal (min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal :=
      (hH_int k (ω p).1).mono_set (Set.uIcc_subset_uIcc
        (Set.mem_uIcc_of_le ENNReal.toReal_nonneg (ENNReal.toReal_mono ENNReal.coe_ne_top hp.le))
        (Set.mem_uIcc_of_le ENNReal.toReal_nonneg
          (ENNReal.toReal_mono ENNReal.coe_ne_top (min_le_right _ _))))
    rw [intervalIntegral.integral_finsetSum fun k _ ↦ hsub_int k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, hrhs ω p k hp]
  · simp only [hp, ↓reduceIte]

/-- First-term Double BPA representation (Eq. (12), `main.tex:282-286`). -/
theorem firstTerm_eq_splitCoupling (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U)
    {i j : Fin d} (hreg : net.SatisfiesPropensityRegularityOn U i j)
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) {θ : Fin d → ℝ} (hθ : θ ∈ U)
    (x₀ : Fin N → ℕ) (T : ℝ≥0) :
    (∑ k : Fin M, ∫ ω, (∫ s in (0 : ℝ)..(T : ℝ),
      partialDeriv2 i j (net.propensity k (jumpProcess ω s.toNNReal)) θ *
        stateDiff (net.stoich k)
          (fun y ↦ net.expectedOutput θ y f ((T : ℝ) - s).toNNReal)
          (jumpProcess ω s.toNNReal)) ∂net.srnLaw θ x₀) =
      ∫ ω, (∑' p : ℕ, if jumpTime ω p < (T : ℝ≥0∞) then
        ∑ k : Fin M, partialDeriv2 i j (net.propensity k (ω p).1) θ *
          ∫ s in ((T : ℝ) - (min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal)..
            ((T : ℝ) - (jumpTime ω p).toReal),
            ∫ ω', (f (jumpProcess ω' s.toNNReal).2 - f (jumpProcess ω' s.toNNReal).1)
              ∂net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1)
      else 0) ∂net.srnLaw θ x₀ := by
  obtain ⟨hc3, _, _, hp2⟩ := (ReactionNetwork.satisfiesPropensityRegularityOn_def net U i j).mp hreg
  have hreg1 : ∀ k x, ContDiffOn ℝ 1 (net.propensity k x) U :=
    fun k x ↦ (hc3 k x).of_le (by norm_num)
  obtain ⟨K₁, hK₁, m₁, hbd₁⟩ := exists_uniform_nat_pow_bound hp2
  obtain ⟨K₂, hK₂, c₂, hc₂, m₂, hbd₂⟩ := net.abs_expectedOutput_le_of_polyGrowth hdyn hf
  refine sum_propensity_stateDiff_eq_tsum net hdyn hθ x₀ T hK₁ (fun k y ↦ hbd₁ k y θ hθ) hK₂ hc₂
    (fun r z ↦ hbd₂ θ hθ r z)
      (fun k y ↦ continuous_expectedOutput_sub_stoich hdyn hreg1 hf hθ T k y)
    fun ω p k _ ↦ ?_
  rw [intervalIntegral.integral_comp_sub_left
    (fun r ↦ stateDiff (net.stoich k) (fun y ↦ net.expectedOutput θ y f r.toNNReal) (ω p).1) T]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  have hcoupl := integral_srnSplitCoupling_sub_stoich hdyn hθ hf k r.toNNReal (ω p).1
  rw [← ReactionNetwork.srnJumpMap_apply] at hcoupl; exact hcoupl.symm

/-- Equivalent form of `firstTerm_eq_splitCoupling` written in terms of `X_θ(σ_p)` via
`jumpProcess ω (jumpTime ω p).toReal.toNNReal = (ω p).1` almost surely. -/
theorem firstTerm_eq_splitCoupling_jumpProcess (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U)
    {i j : Fin d} (hreg : net.SatisfiesPropensityRegularityOn U i j)
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) {θ : Fin d → ℝ} (hθ : θ ∈ U)
    (x₀ : Fin N → ℕ) (T : ℝ≥0) :
    (∑ k : Fin M, ∫ ω, (∫ s in (0 : ℝ)..(T : ℝ),
      partialDeriv2 i j (net.propensity k (jumpProcess ω s.toNNReal)) θ *
        stateDiff (net.stoich k)
          (fun y ↦ net.expectedOutput θ y f ((T : ℝ) - s).toNNReal)
          (jumpProcess ω s.toNNReal)) ∂net.srnLaw θ x₀) =
      ∫ ω, (∑' p : ℕ, if jumpTime ω p < (T : ℝ≥0∞) then
        ∑ k : Fin M,
          partialDeriv2 i j (net.propensity k (jumpProcess ω (jumpTime ω p).toReal.toNNReal)) θ *
            ∫ s in ((T : ℝ) - (min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal)..
              ((T : ℝ) - (jumpTime ω p).toReal),
              ∫ ω', (f (jumpProcess ω' s.toNNReal).2 - f (jumpProcess ω' s.toNNReal).1)
                ∂net.srnSplitCouplingLaw θ (jumpProcess ω (jumpTime ω p).toReal.toNNReal)
                  (net.srnJumpMap k (jumpProcess ω (jumpTime ω p).toReal.toNNReal))
      else 0) ∂net.srnLaw θ x₀ := by
  rw [firstTerm_eq_splitCoupling net hdyn hreg hf hθ x₀ T]
  refine integral_congr_ae ?_
  have hwait : ∀ᵐ ω ∂net.srnLaw θ x₀, ∀ k : ℕ, 0 < (ω (k + 1)).2 := by
    rw [ReactionNetwork.srnLaw_def]; exact jumpChainLaw_ae_waiting_pos net.srnJumpMap _ x₀
  filter_upwards [hwait] with ω hpos
  refine tsum_congr fun p ↦ ?_
  by_cases hp : jumpTime ω p < (T : ℝ≥0∞)
  · simp only [hp, ↓reduceIte]
    rw [jumpProcess_at_jumpTime_eq hpos hp]
  · simp [hp]

theorem srnSplitCoupling_intervalIntegral_sub_fubini (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U)
    {θ : Fin d → ℝ} (hθ : θ ∈ U) {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f)
    (x₁ x₂ : Fin N → ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Integrable (fun ω' ↦ ∫ s in a..b,
        (f (jumpProcess ω' s.toNNReal).2 - f (jumpProcess ω' s.toNNReal).1))
      (net.srnSplitCouplingLaw θ x₁ x₂) ∧
    (∫ s in a..b, ∫ ω', (f (jumpProcess ω' s.toNNReal).2 - f (jumpProcess ω' s.toNNReal).1)
        ∂net.srnSplitCouplingLaw θ x₁ x₂) =
      ∫ ω', (∫ s in a..b, (f (jumpProcess ω' s.toNNReal).2 - f (jumpProcess ω' s.toNNReal).1))
        ∂net.srnSplitCouplingLaw θ x₁ x₂ := by
  obtain ⟨K, hK, m, hbd⟩ := hasPolyGrowth_le_mul_popLyapunov hf
  obtain ⟨c₁, hc₁, hmom₁⟩ := integral_pairPopLyapunov_srnSplitCoupling_le hdyn m
  let F : ℝ → (ℕ → ((Fin N → ℕ) × (Fin N → ℕ)) × ℝ≥0∞) → ℝ :=
    fun s ω' ↦ f (jumpProcess ω' s.toNNReal).2 - f (jumpProcess ω' s.toNNReal).1
  have hmeas_F : Measurable (Function.uncurry F) := by
    have hjp : Measurable (fun p : ℝ × (ℕ → ((Fin N → ℕ) × (Fin N → ℕ)) × ℝ≥0∞) ↦
        jumpProcess p.2 p.1.toNNReal) :=
      measurable_uncurry_jumpProcess.comp
        ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
    exact ((measurable_of_countable fun p : (Fin N → ℕ) × (Fin N → ℕ) ↦ f p.2).comp hjp).sub
      ((measurable_of_countable fun p : (Fin N → ℕ) × (Fin N → ℕ) ↦ f p.1).comp hjp)
  have hle_pair (s : ℝ) (ω') :
      |F s ω'| ≤ 2 * K * pairPopLyapunov m (jumpProcess ω' s.toNNReal) := by
    have h1 := hbd (jumpProcess ω' s.toNNReal).1
    have h2 := hbd (jumpProcess ω' s.toNNReal).2
    have hle1 : popLyapunov m (jumpProcess ω' s.toNNReal).1 ≤
        pairPopLyapunov m (jumpProcess ω' s.toNNReal) := by
      simp only [pairPopLyapunov_apply]; exact le_add_of_nonneg_right (popLyapunov_nonneg _ _)
    have hle2 : popLyapunov m (jumpProcess ω' s.toNNReal).2 ≤
        pairPopLyapunov m (jumpProcess ω' s.toNNReal) := by
      simp only [pairPopLyapunov_apply]; exact le_add_of_nonneg_left (popLyapunov_nonneg _ _)
    dsimp only [F]
    calc |f (jumpProcess ω' s.toNNReal).2 - f (jumpProcess ω' s.toNNReal).1|
        ≤ |f (jumpProcess ω' s.toNNReal).2| + |f (jumpProcess ω' s.toNNReal).1| := abs_sub _ _
      _ ≤ K * popLyapunov m (jumpProcess ω' s.toNNReal).2 +
            K * popLyapunov m (jumpProcess ω' s.toNNReal).1 := add_le_add h2 h1
      _ ≤ K * pairPopLyapunov m (jumpProcess ω' s.toNNReal) +
            K * pairPopLyapunov m (jumpProcess ω' s.toNNReal) :=
          add_le_add (mul_le_mul_of_nonneg_left hle2 hK) (mul_le_mul_of_nonneg_left hle1 hK)
      _ = 2 * K * pairPopLyapunov m (jumpProcess ω' s.toNNReal) := by ring
  have hprod : Integrable (Function.uncurry F)
      ((volume.restrict (Set.uIoc a b)).prod (net.srnSplitCouplingLaw θ x₁ x₂)) := by
    rw [Set.uIoc_of_le hab, integrable_prod_iff hmeas_F.aestronglyMeasurable]
    have hae_int : ∀ s ∈ Set.Ioc a b, Integrable (F s) (net.srnSplitCouplingLaw θ x₁ x₂) :=
      fun s _ ↦ Integrable.mono'
        ((integrable_pairPopLyapunov_srnSplitCoupling hdyn hθ m s.toNNReal x₁ x₂).const_mul
          (2 * K))
        (((measurable_of_countable fun p : (Fin N → ℕ) × (Fin N → ℕ) ↦ f p.2 - f p.1).comp
          (measurable_jumpProcess s.toNNReal)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω' ↦ (Real.norm_eq_abs _).trans_le (hle_pair s ω'))
    refine ⟨(ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hae_int),
      Integrable.mono' (integrableOn_const (μ := volume) (s := Set.Ioc a b)
          (C := 2 * K * (Real.exp (c₁ * b) * pairPopLyapunov m (x₁, x₂)))
          measure_Ioc_lt_top.ne)
        hmeas_F.norm.aestronglyMeasurable.integral_prod_right'
        ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun s hs ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
          have h1 := integral_mono (hae_int s hs).norm
            ((integrable_pairPopLyapunov_srnSplitCoupling hdyn hθ m s.toNNReal x₁ x₂).const_mul
              (2 * K))
            fun ω' ↦ (Real.norm_eq_abs _).trans_le (hle_pair s ω')
          rw [integral_const_mul] at h1
          have hexp : Real.exp (c₁ * (s.toNNReal : ℝ)) ≤ Real.exp (c₁ * b) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
              (by rw [Real.coe_toNNReal s (ha.trans hs.1.le)]; exact hs.2) hc₁)
          exact h1.trans (mul_le_mul_of_nonneg_left ((hmom₁ θ hθ s.toNNReal x₁ x₂).trans
            (mul_le_mul_of_nonneg_right hexp (pairPopLyapunov_nonneg _ _))) (by positivity))))⟩
  refine ⟨by simpa only [Set.uIoc_of_le hab, Function.uncurry,
      ← intervalIntegral.integral_of_le hab] using hprod.integral_prod_right, ?_⟩
  simp_rw [intervalIntegral.integral_of_le hab, ← Set.uIoc_of_le hab]
  exact integral_integral_swap hprod

/-- Outer-expectation form of `firstTerm_eq_splitCoupling` (Eq. (12),
`main.tex:284`), pulling the split-coupling expectation `∫ ω'` outside the deterministic time
integral over `[T - (σ_{p+1} ∧ T), T - σ_p]`. -/
theorem firstTerm_eq_splitCoupling_outer (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U)
    {i j : Fin d} (hreg : net.SatisfiesPropensityRegularityOn U i j)
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) {θ : Fin d → ℝ} (hθ : θ ∈ U)
    (x₀ : Fin N → ℕ) (T : ℝ≥0) :
    (∑ k : Fin M, ∫ ω, (∫ s in (0 : ℝ)..(T : ℝ),
      partialDeriv2 i j (net.propensity k (jumpProcess ω s.toNNReal)) θ *
        stateDiff (net.stoich k)
          (fun y ↦ net.expectedOutput θ y f ((T : ℝ) - s).toNNReal)
          (jumpProcess ω s.toNNReal)) ∂net.srnLaw θ x₀) =
      ∫ ω, (∑' p : ℕ, if jumpTime ω p < (T : ℝ≥0∞) then
        ∑ k : Fin M, partialDeriv2 i j (net.propensity k (ω p).1) θ *
          ∫ ω', (∫ s in ((T : ℝ) - (min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal)..
            ((T : ℝ) - (jumpTime ω p).toReal),
              (f (jumpProcess ω' s.toNNReal).2 - f (jumpProcess ω' s.toNNReal).1))
            ∂net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1)
      else 0) ∂net.srnLaw θ x₀ := by
  rw [firstTerm_eq_splitCoupling net hdyn hreg hf hθ x₀ T]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ tsum_congr fun p ↦ ?_)
  split_ifs with hp
  · refine Finset.sum_congr rfl fun k _ ↦ congrArg _ ?_
    have ha : 0 ≤ (T : ℝ) - (min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal :=
      sub_nonneg.mpr (ENNReal.toReal_mono ENNReal.coe_ne_top (min_le_right _ _))
    have hab : (T : ℝ) - (min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal ≤
        (T : ℝ) - (jumpTime ω p).toReal :=
      sub_le_sub_left (ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.coe_ne_top
        (min_le_right _ _)) (le_min (monotone_jumpTime ω (Nat.le_succ p)) hp.le)) _
    exact (srnSplitCoupling_intervalIntegral_sub_fubini net hdyn hθ hf
      (ω p).1 (net.srnJumpMap k (ω p).1) ha hab).2
  · rfl

end FirstTermDoubleBPA

/-! ### 2. Matrix-Jacobian and Hessian Symmetry Identity (`main.tex:289-294`) -/

section MatrixSymmetry

variable {N M d : ℕ}

/-- Matrix-Jacobian identity (`main.tex:289-294`):
`∑_k ∂_i λ_k(x, θ) Δ_{ζ_k} S_θ^{(j)}(x, f, t) = (Δ S_θ(x, f, t) J_θ λ(x, θ))_{j,i}`. -/
theorem sum_partialDeriv_mul_stateDiff_sensitivity_eq (net : ReactionNetwork N M d)
    (i j : Fin d) (θ : Fin d → ℝ) (x : Fin N → ℕ) (f : (Fin N → ℕ) → ℝ) (t : ℝ≥0) :
    ∑ k : Fin M, partialDeriv i (net.propensity k x) θ *
        stateDiff (net.stoich k) (fun y ↦ net.firstOrderSensitivity j θ y f t) x =
      (net.deltaSensitivityMatrix θ x f t * net.propensityJacobian x θ) j i := by
  rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [ReactionNetwork.deltaSensitivityMatrix_apply, ReactionNetwork.propensityJacobian_apply]
  ring

/-- Cross-term path functional
`∑_k ∫_0^T ∂_i λ_k(X_θ(s), θ) Δ_{ζ_k} S_θ^{(j)}(X_θ(s), f, T - s) ds`. -/
def secondOrderCrossTerm (net : ReactionNetwork N M d) (i j : Fin d) (θ : Fin d → ℝ)
    (f : (Fin N → ℕ) → ℝ) (T : ℝ≥0) (ω : ℕ → (Fin N → ℕ) × ℝ≥0∞) : ℝ :=
  ∑ k : Fin M, ∫ s in (0 : ℝ)..(T : ℝ),
    partialDeriv i (net.propensity k (jumpProcess ω s.toNNReal)) θ *
      stateDiff (net.stoich k)
        (fun y ↦ net.firstOrderSensitivity j θ y f ((T : ℝ) - s).toNNReal)
        (jumpProcess ω s.toNNReal)

theorem secondOrderCrossTerm_def (net : ReactionNetwork N M d) (i j : Fin d) (θ : Fin d → ℝ)
    (f : (Fin N → ℕ) → ℝ) (T : ℝ≥0) (ω : ℕ → (Fin N → ℕ) × ℝ≥0∞) :
    secondOrderCrossTerm net i j θ f T ω =
      ∑ k : Fin M, ∫ s in (0 : ℝ)..(T : ℝ),
        partialDeriv i (net.propensity k (jumpProcess ω s.toNNReal)) θ *
          stateDiff (net.stoich k)
            (fun y ↦ net.firstOrderSensitivity j θ y f ((T : ℝ) - s).toNNReal)
            (jumpProcess ω s.toNNReal) := by rfl

/-- Decomposition of `secondOrderPathFunctional` into the first term plus the `(i, j)` and `(j, i)`
cross terms (`main.tex:294`). -/
theorem secondOrderPathFunctional_eq_first_plus_cross (net : ReactionNetwork N M d)
    (i j : Fin d) (θ : Fin d → ℝ) (f : (Fin N → ℕ) → ℝ) (T : ℝ≥0)
    (ω : ℕ → (Fin N → ℕ) × ℝ≥0∞) :
    net.secondOrderPathFunctional i j θ f T ω =
      (∑ k : Fin M, ∫ s in (0 : ℝ)..(T : ℝ),
        partialDeriv2 i j (net.propensity k (jumpProcess ω s.toNNReal)) θ *
          stateDiff (net.stoich k)
            (fun y ↦ net.expectedOutput θ y f ((T : ℝ) - s).toNNReal)
            (jumpProcess ω s.toNNReal)) +
        secondOrderCrossTerm net i j θ f T ω + secondOrderCrossTerm net j i θ f T ω := by
  simp only [ReactionNetwork.secondOrderPathFunctional_def net, secondOrderCrossTerm_def net,
    Finset.sum_add_distrib]

/-- Matrix-transpose form of the `(i, j)` and `(j, i)` cross terms (`main.tex:294`). -/
theorem secondOrderCrossTerm_matrix_transpose (net : ReactionNetwork N M d)
    (i j : Fin d) (θ : Fin d → ℝ) (x : Fin N → ℕ) (f : (Fin N → ℕ) → ℝ) (t : ℝ≥0) :
    (net.deltaSensitivityMatrix θ x f t * net.propensityJacobian x θ) j i +
      (net.deltaSensitivityMatrix θ x f t * net.propensityJacobian x θ) i j =
      (net.deltaSensitivityMatrix θ x f t * net.propensityJacobian x θ +
        (net.deltaSensitivityMatrix θ x f t * net.propensityJacobian x θ)ᵀ) j i := by
  show (net.deltaSensitivityMatrix θ x f t * net.propensityJacobian x θ) j i +
      (net.deltaSensitivityMatrix θ x f t * net.propensityJacobian x θ) i j = _
  simp only [Matrix.add_apply, Matrix.transpose_apply]

/-- ## Mathematical note (Eq. (16), `main.tex:321-322`)

In the printed expansion of $\Delta_{\zeta_k} S_\theta^{(j)}(X_\theta(s), f, T - s)$ at
`main.tex:321-322`, both sums subtract $S_\theta^{(j)}(X_\theta(s) + \zeta_k, f, T - s)$ from itself
rather than subtracting $S_\theta^{(j)}(X_\theta(s), f, T - s)$, so the literal printed difference
vanishes identically, whereas `secondTerm_eq_nested_splitCoupling` formalizes the intended
$\Delta_{\zeta_k} S_\theta^{(j)}$ difference. -/
theorem literal_secondTerm_eq_diff_vanishes (net : ReactionNetwork N M d)
    (i j : Fin d) (θ : Fin d → ℝ) (x₀ : Fin N → ℕ) (f : (Fin N → ℕ) → ℝ) (T : ℝ≥0) :
    (∑ k : Fin M, ∫ ω, (∫ s in (0 : ℝ)..(T : ℝ),
      partialDeriv i (net.propensity k (jumpProcess ω s.toNNReal)) θ *
        net.firstOrderSensitivity j θ
          (net.srnJumpMap k (jumpProcess ω s.toNNReal)) f ((T : ℝ) - s).toNNReal)
      ∂net.srnLaw θ x₀) -
    (∑ k : Fin M, ∫ ω, (∫ s in (0 : ℝ)..(T : ℝ),
      partialDeriv i (net.propensity k (jumpProcess ω s.toNNReal)) θ *
        net.firstOrderSensitivity j θ
          (net.srnJumpMap k (jumpProcess ω s.toNNReal)) f ((T : ℝ) - s).toNNReal)
      ∂net.srnLaw θ x₀) = 0 :=
  sub_self (∑ k : Fin M, ∫ ω, (∫ s in (0 : ℝ)..(T : ℝ),
    partialDeriv i (net.propensity k (jumpProcess ω s.toNNReal)) θ *
      net.firstOrderSensitivity j θ
        (net.srnJumpMap k (jumpProcess ω s.toNNReal)) f ((T : ℝ) - s).toNNReal)
    ∂net.srnLaw θ x₀)

end MatrixSymmetry

/-! ### 3. Adapted First-Order BPA (Section 3.1.1, Eq. (15)) & Second-Term Double BPA -/

section SecondTermDoubleBPA

variable {N M d : ℕ}

private lemma continuous_firstOrderSensitivity_sub (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hdyn : net.SatisfiesPropensityDynkinOn U)
    (hreg : ∀ k : Fin M, ∀ x : Fin N → ℕ, ContDiffOn ℝ 1 (net.propensity k x) U) {j : Fin d}
    (hpoly : ∀ k : Fin M, ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ), ∀ x : Fin N → ℕ, ∀ ξ ∈ U,
      |partialDeriv j (net.propensity k x) ξ| ≤ C * (1 + (stateNorm x : ℝ) ^ r))
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) {θ : Fin d → ℝ} (hθ : θ ∈ U)
    (T : ℝ) (y : Fin N → ℕ) :
    Continuous (fun s : ℝ ↦ net.firstOrderSensitivity j θ y f (T - s).toNNReal) := by
  have hc := (net.continuousOn_firstOrderSensitivity hU hdyn hreg hpoly hf y).comp_continuous
    (continuous_const.prodMk ((continuous_const (y := T).sub continuous_id).max continuous_const))
    fun _ ↦ ⟨hθ, Set.mem_Ici.mpr (le_max_right _ _)⟩
  exact hc.congr fun s ↦ by dsimp only [Function.comp_apply]; congr 1; ext; simp

private lemma intervalIntegral_ite_le_eq_min {ψ : ℝ → ℝ} {t₁ t₂ u T : ℝ}
    (ht₁₂ : t₁ ≤ t₂) (huT : u ≤ T - t₁) (hI : IntervalIntegrable ψ volume t₁ (min t₂ (T - u))) :
    (∫ s in t₁..t₂, if u ≤ T - s then ψ s else 0) = ∫ s in t₁..min t₂ (T - u), ψ s := by
  have hsplit : t₁ ≤ min t₂ (T - u) ∧ min t₂ (T - u) ≤ t₂ :=
    ⟨le_min ht₁₂ (by linarith), min_le_left _ _⟩
  have hlt : ∀ s ∈ Set.Ioc (min t₂ (T - u)) t₂, ¬ u ≤ T - s := fun s hs ↦ by
    have : T - u < s := by by_contra hle; exact hs.1.not_ge (le_min hs.2 (not_lt.mp hle))
    linarith
  have hi1 : IntervalIntegrable (fun s ↦ if u ≤ T - s then ψ s else 0)
      volume t₁ (min t₂ (T - u)) :=
    hI.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
      (Filter.Eventually.of_forall fun s hs ↦ by
        rw [Set.uIoc_of_le hsplit.1] at hs
        have hle : u ≤ T - s := by linarith [hs.2.trans (min_le_right t₂ (T - u))]
        simp [hle]))
  have hi2 : IntervalIntegrable (fun s ↦ if u ≤ T - s then ψ s else 0) volume (min t₂ (T - u)) t₂ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hsplit.2).mpr
      (integrableOn_zero.congr_fun (fun s hs ↦ by simp [hlt s hs]) measurableSet_Ioc)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
    intervalIntegral.integral_of_le hsplit.2,
    setIntegral_eq_zero_of_forall_eq_zero (fun s hs ↦ by simp [hlt s hs]), add_zero]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le hsplit.1] at hs
  have hle : u ≤ T - s := by linarith [hs.2.trans (min_le_right t₂ (T - u))]
  simp [hle]

private lemma measurable_intervalIntegral_ite_le {ψ : ℝ → ℝ → ℝ} {t₁ t₂ T : ℝ}
    (ht₁₂ : t₁ ≤ t₂) (hcont : Continuous (Function.uncurry ψ)) :
    Measurable (fun u : ℝ ↦ ∫ s in t₁..t₂, if u ≤ T - s then ψ s u else 0) := by
  have hφ : Measurable (Function.uncurry fun s u ↦ if u ≤ T - s then ψ s u else 0) :=
    Measurable.ite (isClosed_le continuous_snd
      (continuous_const.sub continuous_fst)).measurableSet hcont.measurable measurable_const
  simpa only [intervalIntegral.integral_of_le ht₁₂] using
    (hφ.stronglyMeasurable.integral_prod_left (μ := volume.restrict (Set.Ioc t₁ t₂))).measurable

private lemma firstOrderIntegrand_uniform_bound (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U)
    {j : Fin d} (hpoly : ∀ k : Fin M, ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ), ∀ x : Fin N → ℕ, ∀ ξ ∈ U,
      |partialDeriv j (net.propensity k x) ξ| ≤ C * (1 + (stateNorm x : ℝ) ^ r))
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) :
    ∃ K ≥ (0 : ℝ), ∃ c ≥ (0 : ℝ), ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ η ∈ U, ∀ (r : ℝ≥0) (y : Fin N → ℕ),
      |∑ ℓ : Fin M, partialDeriv j (net.propensity ℓ y) η *
        stateDiff (net.stoich ℓ) (fun z ↦ net.expectedOutput η z f r) y| ≤
        K * Real.exp (c * (r : ℝ)) * popLyapunov M₀ y := by
  obtain ⟨K₁, hK₁, m₁, hbd₁⟩ := exists_uniform_nat_pow_bound hpoly
  obtain ⟨K₂, hK₂, c₂, hc₂, m₂, hbd₂⟩ := net.abs_expectedOutput_le_of_polyGrowth hdyn hf
  let K := (M : ℝ) * K₁ * (K₂ * ((1 + (net.maxStoichNorm : ℝ)) ^ m₂ + 1))
  refine ⟨K, by positivity, c₂, hc₂, max (m₁ + m₂) 1, le_max_right _ _, fun η hη r y ↦ ?_⟩
  refine (net.abs_sum_mul_stateDiff_le hK₁ (mul_nonneg hK₂ (Real.exp_pos _).le)
    (fun ℓ z ↦ hbd₁ ℓ z η hη) (fun z ↦ hbd₂ η hη r z) y).trans ?_
  rw [show (M : ℝ) * K₁ * (K₂ * Real.exp (c₂ * (r : ℝ)) *
      ((1 + (net.maxStoichNorm : ℝ)) ^ m₂ + 1)) = K * Real.exp (c₂ * (r : ℝ)) by dsimp [K]; ring]
  exact mul_le_mul_of_nonneg_left (popLyapunov_mono_degree (le_max_left _ _) y) (by positivity)

private lemma firstOrderSensitivity_eq_integral_fubini (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hdyn : net.SatisfiesPropensityDynkinOn U)
    (hreg : ∀ k : Fin M, ∀ x : Fin N → ℕ, ContDiffOn ℝ 1 (net.propensity k x) U) {j : Fin d}
    (hpoly : ∀ k : Fin M, ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ), ∀ x : Fin N → ℕ, ∀ ξ ∈ U,
      |partialDeriv j (net.propensity k x) ξ| ≤ C * (1 + (stateNorm x : ℝ) ^ r))
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) {θ : Fin d → ℝ} (hθ : θ ∈ U)
    (x₀ : Fin N → ℕ) (t : ℝ≥0) :
    net.firstOrderSensitivity j θ x₀ f t =
      ∫ u in (0 : ℝ)..(t : ℝ), ∫ ω,
        (∑ ℓ : Fin M, partialDeriv j (net.propensity ℓ (jumpProcess ω u.toNNReal)) θ *
          stateDiff (net.stoich ℓ) (fun z ↦ net.expectedOutput θ z f ((t : ℝ) - u).toNNReal)
            (jumpProcess ω u.toNNReal)) ∂net.srnLaw θ x₀ := by
  rw [net.firstOrderSensitivity_eq_integral_firstOrderPathFunctional hU hdyn hreg hpoly hf hθ x₀ t]
  obtain ⟨K₁, hK₁, m₁, hbd₁⟩ := exists_uniform_nat_pow_bound hpoly
  obtain ⟨K₂, hK₂, c₂, hc₂, m₂, hbd₂⟩ := net.abs_expectedOutput_le_of_polyGrowth hdyn hf
  let G : Fin M → ℝ → (Fin N → ℕ) → ℝ := fun ℓ u y ↦
    partialDeriv j (net.propensity ℓ y) θ *
      stateDiff (net.stoich ℓ) (fun z ↦ net.expectedOutput θ z f ((t : ℝ) - u).toNNReal) y
  have hfub (ℓ : Fin M) := propensityDeriv_mul_stateDiff_fubini net hdyn hθ x₀ t ℓ hK₁
    (fun y ↦ hbd₁ ℓ y θ hθ) hK₂ hc₂ (fun r z ↦ hbd₂ θ hθ r z)
    (fun y ↦ continuous_expectedOutput_sub_stoich hdyn hreg hf hθ (t : ℝ) ℓ y)
  have hpath : net.firstOrderPathFunctional j θ f t =
      fun ω ↦ ∑ ℓ : Fin M, ∫ u in (0 : ℝ)..(t : ℝ), G ℓ u (jumpProcess ω u.toNNReal) := by
    ext ω; rw [ReactionNetwork.firstOrderPathFunctional_def]
  rw [hpath]; dsimp only
  rw [MeasureTheory.integral_finsetSum _ fun ℓ _ ↦ (hfub ℓ).2.1]
  simp_rw [← (hfub _).2.2]
  rw [← intervalIntegral.integral_finsetSum fun ℓ _ ↦ (hfub ℓ).1]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le t.coe_nonneg] at hu
  let K : ℝ := K₁ * (K₂ * Real.exp (c₂ * (t : ℝ)) * ((1 + (net.maxStoichNorm : ℝ)) ^ m₂ + 1))
  have hG_le (ℓ : Fin M) (y : Fin N → ℕ) : |G ℓ u y| ≤ K * popLyapunov (m₁ + m₂) y := by
    have hψ (z : Fin N → ℕ) := abs_sub_exp_popLyapunov_le hK₂ hc₂ (hbd₂ θ hθ) (t : ℝ)
      (sub_nonneg.mpr hu.2) (sub_le_self _ hu.1) z
    rw [abs_mul]
    exact (mul_le_mul (hbd₁ ℓ y θ hθ) (net.abs_stateDiff_le_of_popLyapunov (by positivity) hψ ℓ y)
      (abs_nonneg _) (mul_nonneg hK₁ (popLyapunov_nonneg _ _))).trans_eq
      (by rw [← popLyapunov_mul]; dsimp [K]; ring)
  exact (MeasureTheory.integral_finsetSum Finset.univ fun ℓ _ ↦ Integrable.mono'
    ((net.integrable_popLyapunov_jumpProcess_of_dynkinOn hdyn hθ (m₁ +
      m₂) u.toNNReal x₀).const_mul K)
    ((measurable_of_countable (G ℓ u)).comp
      (measurable_jumpProcess u.toNNReal)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hG_le ℓ _))).symm

/-- Adapted first-order BPA (Eq. (15), `main.tex:309-312`). -/
theorem integral_firstOrderSensitivity_eq_double_integral (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hdyn : net.SatisfiesPropensityDynkinOn U)
    (hreg : ∀ k : Fin M, ∀ x : Fin N → ℕ, ContDiffOn ℝ 1 (net.propensity k x) U) {j : Fin d}
    (hpoly : ∀ k : Fin M, ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ), ∀ x : Fin N → ℕ, ∀ ξ ∈ U,
      |partialDeriv j (net.propensity k x) ξ| ≤ C * (1 + (stateNorm x : ℝ) ^ r))
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) {θ : Fin d → ℝ} (hθ : θ ∈ U)
    (x₀ : Fin N → ℕ) {T : ℝ≥0} {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    (ht₂T : t₂ ≤ (T : ℝ)) :
    (∫ s in t₁..t₂, net.firstOrderSensitivity j θ x₀ f ((T : ℝ) - s).toNNReal) =
      ∫ ω, (∫ u in (0 : ℝ)..((T : ℝ) - t₁),
        ∑ ℓ : Fin M, partialDeriv j (net.propensity ℓ (jumpProcess ω u.toNNReal)) θ *
          ∫ s in t₁..min t₂ ((T : ℝ) - u),
            stateDiff (net.stoich ℓ)
              (fun y ↦ net.expectedOutput θ y f ((T : ℝ) - s - u).toNNReal)
              (jumpProcess ω u.toNNReal)) ∂net.srnLaw θ x₀ := by
  let g : ℝ≥0 → (Fin N → ℕ) → ℝ := fun r y ↦ ∑ ℓ : Fin M,
    partialDeriv j (net.propensity ℓ y) θ *
      stateDiff (net.stoich ℓ) (fun z ↦ net.expectedOutput θ z f r) y
  obtain ⟨K₁, hK₁, c₁, hc₁, M₀, _, hbd⟩ := firstOrderIntegrand_uniform_bound net hdyn hpoly hf
  obtain ⟨cM, hcM, hmomM⟩ := net.integral_popLyapunov_jumpProcess_le_of_dynkinOn hdyn M₀
  let C : ℝ := K₁ * Real.exp (c₁ * (T : ℝ)); have hC : 0 ≤ C := by positivity
  have hg_cont (y : Fin N → ℕ) : Continuous (fun r : ℝ ↦ g r.toNNReal y) :=
    continuous_finsetSum _ fun ℓ _ ↦
      continuous_const.mul (continuous_stateDiff_expectedOutput hdyn hreg hf hθ ℓ y)
  let F : (ℝ × ℝ) × (ℕ → (Fin N → ℕ) × ℝ≥0∞) → ℝ := fun ((s, u), ω) ↦
    if u ≤ (T : ℝ) - s then g ((T : ℝ) - s - u).toNNReal (jumpProcess ω u.toNNReal) else 0
  have hmeas_F : Measurable F := Measurable.ite
    (measurableSet_le measurable_fst.snd (measurable_const.sub measurable_fst.fst))
    ((measurable_prod_countable_snd fun y ↦ (hg_cont y).measurable).comp
      (((measurable_const.sub measurable_fst.fst).sub measurable_fst.snd).prodMk
        (measurable_uncurry_jumpProcess.comp
          ((measurable_real_toNNReal.comp measurable_fst.snd).prodMk measurable_snd))))
    measurable_const
  let μs := volume.restrict (Set.Ioc t₁ t₂); let μu :=
    volume.restrict (Set.Ioc (0 : ℝ) ((T : ℝ) - t₁))
  have : IsFiniteMeasure μs := ⟨by simp [μs]⟩; have : IsFiniteMeasure μu := ⟨by simp [μu]⟩
  have hF_bd : ∀ p : (ℝ × ℝ) × (ℕ → (Fin N → ℕ) × ℝ≥0∞),
      p.1.1 ∈ Set.Ioc t₁ t₂ → p.1.2 ∈ Set.Ioc (0 : ℝ) ((T : ℝ) - t₁) →
      |F p| ≤ C * popLyapunov M₀ (jumpProcess p.2 p.1.2.toNNReal) := fun ⟨⟨s, u⟩, ω⟩ hs hu ↦ by
    dsimp only [F]; split_ifs with hsu
    · exact abs_sub_exp_popLyapunov_le hK₁ hc₁ (hbd θ hθ) (T : ℝ) (sub_nonneg.mpr hsu)
        (by linarith [ht₁.trans hs.1.le, hu.1.le]) _
    · simp only [abs_zero]; exact mul_nonneg hC (popLyapunov_nonneg _ _)
  have hprod : Integrable F ((μs.prod μu).prod (net.srnLaw θ x₀)) := by
    rw [integrable_prod_iff hmeas_F.aestronglyMeasurable]
    have hae_int : ∀ q ∈ Set.Ioc t₁ t₂ ×ˢ Set.Ioc (0 : ℝ) ((T : ℝ) - t₁),
        Integrable (fun ω ↦ F (q, ω)) (net.srnLaw θ x₀) := fun q hq ↦
      Integrable.mono' ((net.integrable_popLyapunov_jumpProcess_of_dynkinOn hdyn hθ M₀
          q.2.toNNReal x₀).const_mul C)
        (hmeas_F.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hF_bd (q, ω) hq.1 hq.2))
    have hmes : MeasurableSet (Set.Ioc t₁ t₂ ×ˢ Set.Ioc (0 : ℝ) ((T : ℝ) - t₁)) :=
      measurableSet_Ioc.prod measurableSet_Ioc
    have hconst_int : Integrable (fun _ : ℝ × ℝ ↦
        C * (Real.exp (cM * (T : ℝ)) * popLyapunov M₀ x₀)) (μs.prod μu) := integrable_const _
    rw [Measure.prod_restrict] at hconst_int ⊢
    refine ⟨(ae_restrict_iff' hmes).mpr (Filter.Eventually.of_forall hae_int),
      Integrable.mono' hconst_int hmeas_F.norm.aestronglyMeasurable.integral_prod_right'
        ((ae_restrict_iff' hmes).mpr (Filter.Eventually.of_forall fun q hq ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
          have h1 := integral_mono (hae_int q hq).norm
            ((net.integrable_popLyapunov_jumpProcess_of_dynkinOn hdyn hθ M₀
              q.2.toNNReal x₀).const_mul C)
            fun ω ↦ (Real.norm_eq_abs _).trans_le (hF_bd (q, ω) hq.1 hq.2)
          rw [integral_const_mul] at h1
          have hexp : Real.exp (cM * (q.2.toNNReal : ℝ)) ≤ Real.exp (cM * (T : ℝ)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
              (by rw [Real.coe_toNNReal _ hq.2.1.le]; linarith [hq.2.2]) hcM)
          exact h1.trans (mul_le_mul_of_nonneg_left ((hmomM θ hθ q.2.toNNReal x₀).trans
            (mul_le_mul_of_nonneg_right hexp (popLyapunov_nonneg _ _))) hC)))⟩
  have hLHS : ∫ p, F p ∂((μs.prod μu).prod (net.srnLaw θ x₀)) =
      ∫ s in t₁..t₂, net.firstOrderSensitivity j θ x₀ f ((T : ℝ) - s).toNNReal := by
    rw [integral_prod _ hprod, integral_prod _ hprod.integral_prod_left,
      ← intervalIntegral.integral_of_le ht₁₂]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht₁₂] at hs
    have hTs_nn : 0 ≤ (T : ℝ) - s := sub_nonneg.mpr (hs.2.trans ht₂T)
    let tRem : ℝ≥0 := ((T : ℝ) - s).toNNReal
    have htRem : (tRem : ℝ) = (T : ℝ) - s := Real.coe_toNNReal _ hTs_nn
    have hfub := ReactionNetwork.trajectory_integral_fubini_of_lyapunov
      (net.integrable_popLyapunov_jumpProcess_of_dynkinOn hdyn hθ M₀ · x₀) (hmomM θ hθ · x₀)
      hcM (fun y ↦ ((hg_cont y).comp (continuous_const.sub continuous_id)).measurable) hC
      fun u hu y ↦ abs_sub_exp_popLyapunov_le hK₁ hc₁ (hbd θ hθ) (T : ℝ) (sub_nonneg.mpr hu.2)
        (by rw [htRem] at *; linarith [hu.1, ht₁.trans hs.1]) y
    have hint1 : IntervalIntegrable (fun u ↦ ∫ ω, F ((s, u), ω) ∂net.srnLaw θ x₀)
        volume 0 ((T : ℝ) - s) := by
      rw [← htRem]; refine hfub.1.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
        (Filter.Eventually.of_forall fun u hu ↦ by
          rw [Set.uIoc_of_le tRem.coe_nonneg, htRem] at hu; simp [F, hu.2, htRem]))
    have hint2 : IntervalIntegrable (fun u ↦ ∫ ω, F ((s, u), ω) ∂net.srnLaw θ x₀)
        volume ((T : ℝ) - s) ((T : ℝ) - t₁) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (sub_le_sub_left hs.1 (T : ℝ))).mpr
        (integrableOn_zero.congr_fun (fun u hu ↦ by simp [F, not_le.mpr hu.1]) measurableSet_Ioc)
    rw [← intervalIntegral.integral_of_le (sub_nonneg.mpr (ht₁₂.trans ht₂T)),
      ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
      intervalIntegral.integral_of_le (sub_le_sub_left hs.1 (T : ℝ)),
      setIntegral_eq_zero_of_forall_eq_zero (fun u hu ↦ by simp [F, not_le.mpr hu.1]), add_zero,
      firstOrderSensitivity_eq_integral_fubini net hU hdyn hreg hpoly hf hθ x₀ tRem, htRem]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hTs_nn] at hu; simp [F, hu.2, g]
  have hRHS : ∫ p, F p ∂((μs.prod μu).prod (net.srnLaw θ x₀)) =
      ∫ ω, (∫ u in (0 : ℝ)..((T : ℝ) - t₁),
        ∑ ℓ : Fin M, partialDeriv j (net.propensity ℓ (jumpProcess ω u.toNNReal)) θ *
          ∫ s in t₁..min t₂ ((T : ℝ) - u),
            stateDiff (net.stoich ℓ)
              (fun y ↦ net.expectedOutput θ y f ((T : ℝ) - s - u).toNNReal)
              (jumpProcess ω u.toNNReal)) ∂net.srnLaw θ x₀ := by
    rw [integral_prod_symm _ hprod]; refine integral_congr_ae ?_
    filter_upwards [hprod.prod_left_ae] with ω hω
    rw [integral_prod_symm _ hω,
      ← intervalIntegral.integral_of_le (sub_nonneg.mpr (ht₁₂.trans ht₂T))]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le (sub_nonneg.mpr (ht₁₂.trans ht₂T))] at hu
    have hI_int (ℓ : Fin M) : IntervalIntegrable (fun s : ℝ ↦
        stateDiff (net.stoich ℓ) (fun y ↦ net.expectedOutput θ y f ((T : ℝ) - s - u).toNNReal)
          (jumpProcess ω u.toNNReal)) volume t₁ (min t₂ ((T : ℝ) - u)) := by
      have heq : (fun s : ℝ ↦ (T : ℝ) - s - u) = fun s : ℝ ↦ ((T : ℝ) - u) - s := by ext s; ring
      simpa only [← heq] using (continuous_expectedOutput_sub_stoich hdyn hreg hf hθ
        ((T : ℝ) - u) ℓ _).intervalIntegrable _ _
    have hI_tot : IntervalIntegrable (fun s ↦ g ((T : ℝ) - s - u).toNNReal
        (jumpProcess ω u.toNNReal)) volume t₁ (min t₂ ((T : ℝ) - u)) := by
      convert IntervalIntegrable.sum Finset.univ fun ℓ _ ↦ (hI_int ℓ).const_mul
        (partialDeriv j (net.propensity ℓ (jumpProcess ω u.toNNReal)) θ) using 1
      ext s; simp [g]
    rw [← intervalIntegral.integral_of_le ht₁₂, intervalIntegral_ite_le_eq_min ht₁₂ hu.2 hI_tot,
      intervalIntegral.integral_finsetSum fun ℓ _ ↦ (hI_int ℓ).const_mul _]
    simp_rw [intervalIntegral.integral_const_mul]
  exact hLHS.symm.trans hRHS

private lemma srnSplitCoupling_trajectory_fubini_aux (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U)
    {θ : Fin d → ℝ} (hθ : θ ∈ U) (x₁ x₂ : Fin N → ℕ)
    (proj : (Fin N → ℕ) × (Fin N → ℕ) → Fin N → ℕ) (xProj : Fin N → ℕ)
    {L : ℝ≥0} {G : ℝ → (Fin N → ℕ) → ℝ} (hGm : ∀ y, Measurable (fun u ↦ G u y))
    {K : ℝ} (hK : 0 ≤ K) {m : ℕ}
    (hGb : ∀ u ∈ Set.Icc (0 : ℝ) (L : ℝ), ∀ y, |G u y| ≤ K * popLyapunov m y)
    (hproj_le : ∀ p, popLyapunov m (proj p) ≤ pairPopLyapunov m p)
    (hmarg : ∀ (g : (Fin N → ℕ) → ℝ), HasPolyGrowth g → ∀ u : ℝ≥0,
      ∫ ω₁, g (proj (jumpProcess ω₁ u)) ∂net.srnSplitCouplingLaw θ x₁ x₂ =
        net.expectedOutput θ xProj g u) :
    Integrable (fun ω₁ ↦ ∫ u in (0 : ℝ)..(L : ℝ), G u (proj (jumpProcess ω₁ u.toNNReal)))
      (net.srnSplitCouplingLaw θ x₁ x₂) ∧
    (∫ ω₁, (∫ u in (0 : ℝ)..(L : ℝ), G u (proj (jumpProcess ω₁ u.toNNReal)))
        ∂net.srnSplitCouplingLaw θ x₁ x₂) =
      ∫ ω, (∫ u in (0 : ℝ)..(L : ℝ), G u (jumpProcess ω u.toNNReal)) ∂net.srnLaw θ xProj := by
  obtain ⟨c₁, hc₁, hmom₁⟩ := integral_pairPopLyapunov_srnSplitCoupling_le hdyn m
  obtain ⟨c₂, hc₂, hmom₂⟩ := net.integral_popLyapunov_jumpProcess_le_of_dynkinOn hdyn m
  let F : ℝ → (ℕ → ((Fin N → ℕ) × (Fin N → ℕ)) × ℝ≥0∞) → ℝ :=
    fun u ω₁ ↦ G u (proj (jumpProcess ω₁ u.toNNReal))
  have hmeas_F : Measurable (Function.uncurry F) :=
    (measurable_prod_countable_snd fun p ↦ hGm (proj p)).comp (measurable_fst.prodMk
      (measurable_uncurry_jumpProcess.comp
        ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)))
  have hle_pair (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) (L : ℝ)) (ω₁) :
      |F u ω₁| ≤ K * pairPopLyapunov m (jumpProcess ω₁ u.toNNReal) :=
    (hGb u hu _).trans (mul_le_mul_of_nonneg_left (hproj_le _) hK)
  have hprod₁ : Integrable (Function.uncurry F)
      ((volume.restrict (Set.uIoc (0 : ℝ) (L : ℝ))).prod (net.srnSplitCouplingLaw θ x₁ x₂)) := by
    rw [Set.uIoc_of_le L.coe_nonneg, integrable_prod_iff hmeas_F.aestronglyMeasurable]
    have hae_int : ∀ u ∈ Set.Ioc (0 : ℝ) (L : ℝ),
        Integrable (F u) (net.srnSplitCouplingLaw θ x₁ x₂) := fun u hu ↦
      Integrable.mono'
        ((integrable_pairPopLyapunov_srnSplitCoupling hdyn hθ m u.toNNReal x₁ x₂).const_mul K)
        ((measurable_of_countable fun p ↦ G u (proj p)).comp
          (measurable_jumpProcess u.toNNReal)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω₁ ↦ (Real.norm_eq_abs _).trans_le
          (hle_pair u ⟨hu.1.le, hu.2⟩ ω₁))
    refine ⟨(ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hae_int),
      Integrable.mono' (integrableOn_const (μ := volume) (s := Set.Ioc 0 (L : ℝ))
          (C := K * (Real.exp (c₁ * (L : ℝ)) * pairPopLyapunov m (x₁, x₂)))
          measure_Ioc_lt_top.ne)
        hmeas_F.norm.aestronglyMeasurable.integral_prod_right'
        ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun u hu ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
          have h1 := integral_mono (hae_int u hu).norm
            ((integrable_pairPopLyapunov_srnSplitCoupling hdyn hθ m u.toNNReal x₁ x₂).const_mul K)
            fun ω₁ ↦ (Real.norm_eq_abs _).trans_le (hle_pair u ⟨hu.1.le, hu.2⟩ ω₁)
          rw [integral_const_mul] at h1
          have hexp : Real.exp (c₁ * (u.toNNReal : ℝ)) ≤ Real.exp (c₁ * (L : ℝ)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
              (by rw [Real.coe_toNNReal u hu.1.le]; exact hu.2) hc₁)
          exact h1.trans (mul_le_mul_of_nonneg_left ((hmom₁ θ hθ u.toNNReal x₁ x₂).trans
            (mul_le_mul_of_nonneg_right hexp (pairPopLyapunov_nonneg _ _))) hK)))⟩
  refine ⟨by simpa only [Set.uIoc_of_le L.coe_nonneg, Function.uncurry,
      ← intervalIntegral.integral_of_le L.coe_nonneg] using hprod₁.integral_prod_right, ?_⟩
  have hswap₁ : (∫ ω₁, (∫ u in (0 : ℝ)..(L : ℝ), F u ω₁) ∂net.srnSplitCouplingLaw θ x₁ x₂) =
      ∫ u in (0 : ℝ)..(L : ℝ), ∫ ω₁, F u ω₁ ∂net.srnSplitCouplingLaw θ x₁ x₂ := by
    simp_rw [intervalIntegral.integral_of_le L.coe_nonneg, ← Set.uIoc_of_le L.coe_nonneg]
    exact (integral_integral_swap hprod₁).symm
  have hswap₂ := (ReactionNetwork.trajectory_integral_fubini_of_lyapunov
    (net.integrable_popLyapunov_jumpProcess_of_dynkinOn hdyn hθ m · xProj)
    (hmom₂ θ hθ · xProj) hc₂ hGm hK hGb).2.2
  rw [hswap₁, ← hswap₂]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le L.coe_nonneg] at hu
  rw [← ReactionNetwork.expectedOutput_def]
  exact hmarg (G u) ((hasPolyGrowth_iff_nat_pow (G u)).mpr ⟨K, hK, m, fun y ↦ by
    simpa only [popLyapunov_apply] using hGb u hu y⟩) u.toNNReal

/-- Trajectory Fubini and first-marginal equality for `srnSplitCouplingLaw`. -/
theorem srnSplitCoupling_trajectory_fubini_fst (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U)
    {θ : Fin d → ℝ} (hθ : θ ∈ U) (x₁ x₂ : Fin N → ℕ)
    {L : ℝ≥0} {G : ℝ → (Fin N → ℕ) → ℝ} (hGm : ∀ y, Measurable (fun u ↦ G u y))
    {K : ℝ} (hK : 0 ≤ K) {m : ℕ}
    (hGb : ∀ u ∈ Set.Icc (0 : ℝ) (L : ℝ), ∀ y, |G u y| ≤ K * popLyapunov m y) :
    Integrable (fun ω₁ ↦ ∫ u in (0 : ℝ)..(L : ℝ), G u (jumpProcess ω₁ u.toNNReal).1)
      (net.srnSplitCouplingLaw θ x₁ x₂) ∧
    (∫ ω₁, (∫ u in (0 : ℝ)..(L : ℝ), G u (jumpProcess ω₁ u.toNNReal).1)
        ∂net.srnSplitCouplingLaw θ x₁ x₂) =
      ∫ ω, (∫ u in (0 : ℝ)..(L : ℝ), G u (jumpProcess ω u.toNNReal)) ∂net.srnLaw θ x₁ :=
  srnSplitCoupling_trajectory_fubini_aux net hdyn hθ x₁ x₂ Prod.fst x₁ hGm hK hGb
    (fun p ↦ by simp only [pairPopLyapunov_apply]; linarith [popLyapunov_nonneg m p.2])
    (fun g hg u ↦ integral_srnSplitCoupling_fst hdyn hθ hg u x₁ x₂)

/-- Trajectory Fubini and second-marginal equality for `srnSplitCouplingLaw`. -/
theorem srnSplitCoupling_trajectory_fubini_snd (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U)
    {θ : Fin d → ℝ} (hθ : θ ∈ U) (x₁ x₂ : Fin N → ℕ)
    {L : ℝ≥0} {G : ℝ → (Fin N → ℕ) → ℝ} (hGm : ∀ y, Measurable (fun u ↦ G u y))
    {K : ℝ} (hK : 0 ≤ K) {m : ℕ}
    (hGb : ∀ u ∈ Set.Icc (0 : ℝ) (L : ℝ), ∀ y, |G u y| ≤ K * popLyapunov m y) :
    Integrable (fun ω₁ ↦ ∫ u in (0 : ℝ)..(L : ℝ), G u (jumpProcess ω₁ u.toNNReal).2)
      (net.srnSplitCouplingLaw θ x₁ x₂) ∧
    (∫ ω₁, (∫ u in (0 : ℝ)..(L : ℝ), G u (jumpProcess ω₁ u.toNNReal).2)
        ∂net.srnSplitCouplingLaw θ x₁ x₂) =
      ∫ ω, (∫ u in (0 : ℝ)..(L : ℝ), G u (jumpProcess ω u.toNNReal)) ∂net.srnLaw θ x₂ :=
  srnSplitCoupling_trajectory_fubini_aux net hdyn hθ x₁ x₂ Prod.snd x₂ hGm hK hGb
    (fun p ↦ by simp only [pairPopLyapunov_apply]; linarith [popLyapunov_nonneg m p.1])
    (fun g hg u ↦ integral_srnSplitCoupling_snd hdyn hθ hg u x₁ x₂)

/-- Coupled adapted first-order BPA difference (`main.tex:309-312, 340-380`) evaluated over
`net.srnSplitCouplingLaw θ x₁ x₂` and decomposed into jump intervals of the coupled first-order
pair. -/
theorem integral_firstOrderSensitivity_pair_eq_splitCoupling (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hdyn : net.SatisfiesPropensityDynkinOn U)
    (hreg : ∀ k : Fin M, ∀ x : Fin N → ℕ, ContDiffOn ℝ 1 (net.propensity k x) U) {j : Fin d}
    (hpoly : ∀ k : Fin M, ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ), ∀ x : Fin N → ℕ, ∀ ξ ∈ U,
      |partialDeriv j (net.propensity k x) ξ| ≤ C * (1 + (stateNorm x : ℝ) ^ r))
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) {θ : Fin d → ℝ} (hθ : θ ∈ U)
    (x₁ x₂ : Fin N → ℕ) {T : ℝ≥0} {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    (ht₂T : t₂ ≤ (T : ℝ)) :
    (∫ s in t₁..t₂, net.firstOrderSensitivity j θ x₂ f ((T : ℝ) - s).toNNReal) -
        (∫ s in t₁..t₂, net.firstOrderSensitivity j θ x₁ f ((T : ℝ) - s).toNNReal) =
      ∫ ω₁, (∑' q : ℕ, if jumpTime ω₁ q < (((T : ℝ) - t₁).toNNReal : ℝ≥0∞) then
        ∑ ℓ : Fin M,
          ((partialDeriv j (net.propensity ℓ (ω₁ q).1.2) θ *
            ∫ u in (jumpTime ω₁ q).toReal..
              (min (jumpTime ω₁ (q + 1)) (((T : ℝ) - t₁).toNNReal : ℝ≥0∞)).toReal,
              ∫ s in t₁..min t₂ ((T : ℝ) - u),
                ∫ ω₂, (f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
                    f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1)
                  ∂net.srnSplitCouplingLaw θ (ω₁ q).1.2 (net.srnJumpMap ℓ (ω₁ q).1.2)) -
           (partialDeriv j (net.propensity ℓ (ω₁ q).1.1) θ *
            ∫ u in (jumpTime ω₁ q).toReal..
              (min (jumpTime ω₁ (q + 1)) (((T : ℝ) - t₁).toNNReal : ℝ≥0∞)).toReal,
              ∫ s in t₁..min t₂ ((T : ℝ) - u),
                ∫ ω₂, (f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
                    f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1)
                  ∂net.srnSplitCouplingLaw θ (ω₁ q).1.1 (net.srnJumpMap ℓ (ω₁ q).1.1)))
      else 0) ∂net.srnSplitCouplingLaw θ x₁ x₂ := by
  have := instIsProbabilityMeasureSrnSplitCouplingLaw net θ x₁ x₂
  let L : ℝ≥0 := ((T : ℝ) - t₁).toNNReal
  have hL : (L : ℝ) = (T : ℝ) - t₁ := Real.coe_toNNReal _ (by linarith)
  let G : ℝ → (Fin N → ℕ) → ℝ := fun u y ↦
    ∑ ℓ : Fin M, partialDeriv j (net.propensity ℓ y) θ *
      ∫ s in t₁..t₂, (if u ≤ (T : ℝ) - s then
        stateDiff (net.stoich ℓ) (fun z ↦ net.expectedOutput θ z f ((T : ℝ) - s - u).toNNReal) y
        else 0)
  obtain ⟨Kp, hKp, mp, hbd_p⟩ := exists_uniform_nat_pow_bound hpoly
  obtain ⟨Ko, hKo, co, hco, mo, hbd_o⟩ := net.abs_expectedOutput_le_of_polyGrowth hdyn hf
  let K_G : ℝ := (M : ℝ) * Kp * (t₂ - t₁) *
    (Ko * Real.exp (co * (T : ℝ)) * ((1 + (net.maxStoichNorm : ℝ)) ^ mo + 1))
  have hK_G : 0 ≤ K_G := by have : 0 ≤ t₂ - t₁ := sub_nonneg.mpr ht₁₂; positivity
  have hψ_cont (ℓ : Fin M) (y : Fin N → ℕ) : Continuous (fun p : ℝ × ℝ ↦
      stateDiff (net.stoich ℓ)
        (fun z ↦ net.expectedOutput θ z f ((T : ℝ) - p.1 - p.2).toNNReal) y) := by
    have hm : Continuous (fun p : ℝ × ℝ ↦ (T : ℝ) - p.1 - p.2) :=
      (continuous_const.sub continuous_fst).sub continuous_snd
    exact (continuous_stateDiff_expectedOutput hdyn hreg hf hθ ℓ y).comp hm
  have hG_meas (y : Fin N → ℕ) : Measurable (fun u ↦ G u y) :=
    Finset.measurable_sum _ fun ℓ _ ↦ (measurable_intervalIntegral_ite_le (ψ := fun s u ↦
      stateDiff (net.stoich ℓ) (fun z ↦ net.expectedOutput θ z f ((T : ℝ) - s - u).toNNReal) y)
      ht₁₂ (hψ_cont ℓ y)).const_mul _
  have hpt_bd (ℓ : Fin M) (u : ℝ) (hu0 : 0 ≤ u) (y : Fin N → ℕ) (s : ℝ)
      (hs : s ∈ Set.Icc t₁ t₂) :
      |(if u ≤ (T : ℝ) - s then stateDiff (net.stoich ℓ)
        (fun z ↦ net.expectedOutput θ z f ((T : ℝ) - s - u).toNNReal) y else 0)| ≤
        Ko * Real.exp (co * (T : ℝ)) * ((1 + (net.maxStoichNorm : ℝ)) ^ mo + 1) *
          popLyapunov mo y := by
    split_ifs with hsu
    · exact net.abs_stateDiff_le_of_popLyapunov (by positivity)
        (fun z ↦ abs_sub_exp_popLyapunov_le hKo hco (hbd_o θ hθ) (T : ℝ) (sub_nonneg.mpr hsu)
          (by linarith [ht₁.trans hs.1, hu0]) z) ℓ y
    · simp only [abs_zero]; exact mul_nonneg (by positivity) (popLyapunov_nonneg _ _)
  have hG_bd (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) (L : ℝ)) (y : Fin N → ℕ) :
      |G u y| ≤ K_G * popLyapunov (mp + mo) y := by
    calc |G u y| ≤ ∑ ℓ : Fin M, |partialDeriv j (net.propensity ℓ y) θ| *
            |∫ s in t₁..t₂, (if u ≤ (T : ℝ) - s then stateDiff (net.stoich ℓ)
              (fun z ↦ net.expectedOutput θ z f ((T : ℝ) - s - u).toNNReal) y else 0)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (by simp only [abs_mul]; rfl)
      _ ≤ ∑ _ℓ : Fin M, (Kp * popLyapunov mp y) * ((t₂ - t₁) *
            (Ko * Real.exp (co * (T : ℝ)) * ((1 + (net.maxStoichNorm : ℝ)) ^ mo + 1) *
              popLyapunov mo y)) := by
          refine Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul (hbd_p ℓ y θ hθ) ?_ (abs_nonneg _)
            (mul_nonneg hKp (popLyapunov_nonneg _ _))
          have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₁) (b := t₂)
            (C := Ko * Real.exp (co * (T : ℝ)) * ((1 + (net.maxStoichNorm : ℝ)) ^ mo + 1) *
              popLyapunov mo y) fun s hs ↦ by
              rw [Set.uIoc_of_le ht₁₂] at hs
              exact (Real.norm_eq_abs _).trans_le (hpt_bd ℓ u hu.1 y s ⟨hs.1.le, hs.2⟩)
          rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht₁₂), mul_comm] at hnorm; exact hnorm
      _ = K_G * popLyapunov (mp + mo) y := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← popLyapunov_mul]; dsimp [K_G]; ring
  have hI_s_int (ℓ : Fin M) (u : ℝ) (y : Fin N → ℕ) : IntervalIntegrable (fun s : ℝ ↦
      stateDiff (net.stoich ℓ) (fun z ↦ net.expectedOutput θ z f ((T : ℝ) - s - u).toNNReal) y)
      volume t₁ (min t₂ ((T : ℝ) - u)) :=
    ((hψ_cont ℓ y).comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  have hG_eq (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) (L : ℝ)) (y : Fin N → ℕ) :
      G u y = ∑ ℓ : Fin M, partialDeriv j (net.propensity ℓ y) θ *
        ∫ s in t₁..min t₂ ((T : ℝ) - u), stateDiff (net.stoich ℓ)
          (fun z ↦ net.expectedOutput θ z f ((T : ℝ) - s - u).toNNReal) y :=
    Finset.sum_congr rfl fun ℓ _ ↦ congrArg _
      (intervalIntegral_ite_le_eq_min ht₁₂ (hL ▸ hu.2) (hI_s_int ℓ u y))
  have hfub1 := srnSplitCoupling_trajectory_fubini_fst net hdyn hθ x₁ x₂ hG_meas hK_G hG_bd
  have hfub2 := srnSplitCoupling_trajectory_fubini_snd net hdyn hθ x₁ x₂ hG_meas hK_G hG_bd
  have hside (x : Fin N → ℕ) :
      (∫ s in t₁..t₂, net.firstOrderSensitivity j θ x f ((T : ℝ) - s).toNNReal) =
      ∫ ω, (∫ u in (0 : ℝ)..(L : ℝ), G u (jumpProcess ω u.toNNReal)) ∂net.srnLaw θ x := by
    rw [integral_firstOrderSensitivity_eq_double_integral net hU hdyn hreg hpoly hf hθ x
      ht₁ ht₁₂ ht₂T, ← hL]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ intervalIntegral.integral_congr
      fun u hu ↦ by rw [Set.uIcc_of_le L.coe_nonneg] at hu; exact (hG_eq u hu _).symm)
  rw [hside x₂, hside x₁, ← hfub2.2, ← hfub1.2, ← integral_sub hfub2.1 hfub1.1]
  refine integral_congr_ae ?_
  filter_upwards [ae_jumpCountAt_lt_top_srnSplitCoupling hdyn hθ x₁ x₂] with ω₁ hfin
  have hfinL : jumpCountAt ω₁ L < ⊤ := hfin L
  have hG_side_int (y : Fin N → ℕ) : IntervalIntegrable (fun u ↦ G u y) volume 0 (L : ℝ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le L.coe_nonneg).mpr
      ((integrableOn_const (μ := volume) (s := Set.Ioc 0 (L : ℝ))
          (C := K_G * popLyapunov (mp + mo) y) measure_Ioc_lt_top.ne).mono'
        (hG_meas y).aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun u hu ↦
          (Real.norm_eq_abs _).trans_le (hG_bd u ⟨hu.1.le, hu.2⟩ y))))
  rw [← intervalIntegral.integral_sub
    (intervalIntegrable_jumpProcess_of_jumpCountAt_lt_top hfinL fun p ↦ hG_side_int p.2)
    (intervalIntegrable_jumpProcess_of_jumpCountAt_lt_top hfinL fun p ↦ hG_side_int p.1),
    integral_jumpProcess_interval_eq_tsum hfinL (H := fun p u ↦ G u p.2 - G u p.1)
      fun p ↦ (hG_side_int p.2).sub (hG_side_int p.1)]
  refine tsum_congr fun q ↦ ?_
  by_cases hq : jumpTime ω₁ q < (L : ℝ≥0∞)
  · simp only [hq, ↓reduceIte, L]
    let a := (jumpTime ω₁ q).toReal; let b := (min (jumpTime ω₁ (q + 1)) (L : ℝ≥0∞)).toReal
    have hab : a ≤ b :=
      ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))
      (le_min (monotone_jumpTime ω₁ (Nat.le_succ q)) hq.le)
    have hbL : b ≤ (L : ℝ) := ENNReal.toReal_mono ENNReal.coe_ne_top (min_le_right _ _)
    have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
    have h_eq_s (y : Fin N → ℕ) (ℓ : Fin M) (u : ℝ) :
        (∫ s in t₁..min t₂ ((T : ℝ) - u),
          stateDiff (net.stoich ℓ) (fun z ↦ net.expectedOutput θ z f ((T : ℝ) - s -
            u).toNNReal) y) =
        ∫ s in t₁..min t₂ ((T : ℝ) - u),
          ∫ ω₂, (f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
              f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1)
            ∂net.srnSplitCouplingLaw θ y (net.srnJumpMap ℓ y) :=
      intervalIntegral.integral_congr fun s _ ↦ by
        have hc := integral_srnSplitCoupling_sub_stoich hdyn hθ hf ℓ ((T : ℝ) - s - u).toNNReal y
        rw [← ReactionNetwork.srnJumpMap_apply] at hc; exact hc.symm
    have hcongr : ∀ u ∈ Set.uIcc a b, G u (ω₁ q).1.2 - G u (ω₁ q).1.1 = ∑ ℓ : Fin M,
        ((partialDeriv j (net.propensity ℓ (ω₁ q).1.2) θ * ∫ s in t₁..min t₂ ((T : ℝ) - u),
          ∫ ω₂, (f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
              f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1)
            ∂net.srnSplitCouplingLaw θ (ω₁ q).1.2 (net.srnJumpMap ℓ (ω₁ q).1.2)) -
         (partialDeriv j (net.propensity ℓ (ω₁ q).1.1) θ * ∫ s in t₁..min t₂ ((T : ℝ) - u),
          ∫ ω₂, (f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
              f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1)
            ∂net.srnSplitCouplingLaw θ (ω₁ q).1.1 (net.srnJumpMap ℓ (ω₁ q).1.1))) := by
      intro u hu; rw [Set.uIcc_of_le hab] at hu
      rw [hG_eq u ⟨ha0.trans hu.1, hu.2.trans hbL⟩ (ω₁ q).1.2,
        hG_eq u ⟨ha0.trans hu.1, hu.2.trans hbL⟩ (ω₁ q).1.1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [h_eq_s (ω₁ q).1.2 ℓ u, h_eq_s (ω₁ q).1.1 ℓ u]
    have hside_int (y : Fin N → ℕ) (ℓ : Fin M) : IntervalIntegrable (fun u ↦
        partialDeriv j (net.propensity ℓ y) θ * ∫ s in t₁..min t₂ ((T : ℝ) - u), ∫ ω₂,
          (f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
            f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1)
          ∂net.srnSplitCouplingLaw θ y (net.srnJumpMap ℓ y)) volume a b := by
      refine IntervalIntegrable.const_mul ?_ _
      let C_s : ℝ := Ko * Real.exp (co * (T : ℝ)) * ((1 + (net.maxStoichNorm : ℝ)) ^ mo + 1) *
        popLyapunov mo y
      have hint_meas : IntervalIntegrable (fun u ↦ ∫ s in t₁..t₂, (if u ≤ (T : ℝ) - s then
          stateDiff (net.stoich ℓ)
            (fun z ↦ net.expectedOutput θ z f ((T : ℝ) - s - u).toNNReal) y else 0))
          volume a b := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
        exact (integrableOn_const (C := C_s * |t₂ - t₁|) (hs := measure_Ioc_lt_top.ne)).mono'
          (measurable_intervalIntegral_ite_le (ψ := fun s u ↦ stateDiff (net.stoich ℓ)
            (fun z ↦ net.expectedOutput θ z f ((T : ℝ) - s - u).toNNReal) y)
            ht₁₂ (hψ_cont ℓ y)).aestronglyMeasurable
          ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun u hu ↦
            intervalIntegral.norm_integral_le_of_norm_le_const (C := C_s) fun s hs ↦ by
              rw [Set.uIoc_of_le ht₁₂] at hs
              exact (Real.norm_eq_abs _).trans_le (hpt_bd ℓ u (ha0.trans hu.1.le) y s
                ⟨hs.1.le, hs.2⟩)))
      exact hint_meas.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
        (Filter.Eventually.of_forall fun u hu ↦ by
          rw [Set.uIoc_of_le hab] at hu
          dsimp only
          rw [intervalIntegral_ite_le_eq_min ht₁₂ (hL ▸ hu.2.trans hbL) (hI_s_int ℓ u y),
            h_eq_s y ℓ u]))
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_finsetSum fun ℓ _ ↦ (hside_int (ω₁ q).1.2 ℓ).sub
        (hside_int (ω₁ q).1.1 ℓ)]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [intervalIntegral.integral_sub (hside_int (ω₁ q).1.2 ℓ) (hside_int (ω₁ q).1.1 ℓ),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  · simp only [hq, ↓reduceIte, L]

/-- Second-term Double BPA representation (Eq. (21),
`main.tex:374-381`) using nested split-coupled auxiliary processes. -/
theorem secondTerm_eq_nested_splitCoupling (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hdyn : net.SatisfiesPropensityDynkinOn U)
    {i j : Fin d} (hreg : net.SatisfiesPropensityRegularityOn U i j)
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) {θ : Fin d → ℝ} (hθ : θ ∈ U)
    (x₀ : Fin N → ℕ) (T : ℝ≥0) :
    (∑ k : Fin M, ∫ ω, (∫ s in (0 : ℝ)..(T : ℝ),
      partialDeriv i (net.propensity k (jumpProcess ω s.toNNReal)) θ *
        stateDiff (net.stoich k)
          (fun y ↦ net.firstOrderSensitivity j θ y f ((T : ℝ) - s).toNNReal)
          (jumpProcess ω s.toNNReal)) ∂net.srnLaw θ x₀) =
      ∫ ω, (∑' p : ℕ, if jumpTime ω p < (T : ℝ≥0∞) then
        ∑ k : Fin M, partialDeriv i (net.propensity k (ω p).1) θ *
          ∫ ω₁, (∑' q : ℕ,
            if jumpTime ω₁ q < (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞) then
              ∑ ℓ : Fin M,
                ((partialDeriv j (net.propensity ℓ (ω₁ q).1.2) θ *
                  ∫ u in (jumpTime ω₁ q).toReal..
                    (min (jumpTime ω₁ (q + 1))
                      (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞)).toReal,
                    ∫ s in (jumpTime ω p).toReal..
                      min ((min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal) ((T : ℝ) - u),
                      ∫ ω₂, (f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
                          f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1)
                        ∂net.srnSplitCouplingLaw θ (ω₁ q).1.2 (net.srnJumpMap ℓ (ω₁ q).1.2)) -
                 (partialDeriv j (net.propensity ℓ (ω₁ q).1.1) θ *
                  ∫ u in (jumpTime ω₁ q).toReal..
                    (min (jumpTime ω₁ (q + 1))
                      (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞)).toReal,
                    ∫ s in (jumpTime ω p).toReal..
                      min ((min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal) ((T : ℝ) - u),
                      ∫ ω₂, (f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
                          f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1)
                        ∂net.srnSplitCouplingLaw θ (ω₁ q).1.1 (net.srnJumpMap ℓ (ω₁ q).1.1)))
            else 0) ∂net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1)
      else 0) ∂net.srnLaw θ x₀ := by
  obtain ⟨hc3, hpi, hpj, _⟩ :=
    (ReactionNetwork.satisfiesPropensityRegularityOn_def net U i j).mp hreg
  have hreg1 : ∀ k x, ContDiffOn ℝ 1 (net.propensity k x) U :=
    fun k x ↦ (hc3 k x).of_le (by norm_num)
  obtain ⟨K₁, hK₁, m₁, hbd₁⟩ := exists_uniform_nat_pow_bound hpi
  obtain ⟨K₂, hK₂, c₂, hc₂, m₂, hbd₂⟩ :=
    net.abs_firstOrderSensitivity_le_of_polyGrowth hU hdyn hreg1 hpj hf
  have hcont (k : Fin M) (x : Fin N → ℕ) : Continuous (fun s : ℝ ↦
      stateDiff (net.stoich k)
        (fun y ↦ net.firstOrderSensitivity j θ y f ((T : ℝ) - s).toNNReal) x) := by
    simp only [stateDiff_apply, ← ReactionNetwork.srnJumpMap_apply]
    exact (continuous_firstOrderSensitivity_sub net hU hdyn hreg1 hpj hf hθ (T : ℝ)
      (net.srnJumpMap k x)).sub
      (continuous_firstOrderSensitivity_sub net hU hdyn hreg1 hpj hf hθ (T : ℝ) x)
  refine sum_propensity_stateDiff_eq_tsum net hdyn hθ x₀ T hK₁ (fun k y ↦ hbd₁ k y θ hθ) hK₂ hc₂
    (fun r z ↦ hbd₂ θ hθ r z) hcont fun ω p k hp ↦ ?_
  have ht12 : (jumpTime ω p).toReal ≤ (min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal :=
    ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))
      (le_min (monotone_jumpTime ω (Nat.le_succ p)) hp.le)
  have ht2T : (min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal ≤ (T : ℝ) :=
    ENNReal.toReal_mono ENNReal.coe_ne_top (min_le_right _ _)
  have hc_sens (y : Fin N → ℕ) : IntervalIntegrable
      (fun s ↦ net.firstOrderSensitivity j θ y f ((T : ℝ) - s).toNNReal) volume
      (jumpTime ω p).toReal (min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal :=
    (continuous_firstOrderSensitivity_sub net hU hdyn hreg1 hpj hf hθ (T : ℝ)
      y).intervalIntegrable _ _
  simp_rw [stateDiff_apply, ← ReactionNetwork.srnJumpMap_apply]
  rw [intervalIntegral.integral_sub (hc_sens (net.srnJumpMap k (ω p).1)) (hc_sens (ω p).1)]
  exact integral_firstOrderSensitivity_pair_eq_splitCoupling net hU hdyn hreg1 hpj hf hθ
    (ω p).1 (net.srnJumpMap k (ω p).1) ENNReal.toReal_nonneg ht12 ht2T

theorem srnSplitCoupling_double_intervalIntegral_sub_fubini (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U)
    {θ : Fin d → ℝ} (hθ : θ ∈ U) {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f)
    (x₁ x₂ : Fin N → ℕ) {T : ℝ≥0} {a b t₁ t₂ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbT : b ≤ (T : ℝ) - t₁) (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    Integrable (fun ω₂ ↦ ∫ u in a..b, ∫ s in t₁..min t₂ ((T : ℝ) - u),
        (f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
          f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1))
      (net.srnSplitCouplingLaw θ x₁ x₂) ∧
    (∫ u in a..b, ∫ s in t₁..min t₂ ((T : ℝ) - u), ∫ ω₂,
        (f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
          f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1)
        ∂net.srnSplitCouplingLaw θ x₁ x₂) =
      ∫ ω₂, (∫ u in a..b, ∫ s in t₁..min t₂ ((T : ℝ) - u),
        (f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
          f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1))
        ∂net.srnSplitCouplingLaw θ x₁ x₂ := by
  have := instIsProbabilityMeasureSrnSplitCouplingLaw net θ x₁ x₂
  obtain ⟨K, hK, m, hbd⟩ := hasPolyGrowth_le_mul_popLyapunov hf
  obtain ⟨c₁, hc₁, hmom₁⟩ := integral_pairPopLyapunov_srnSplitCoupling_le hdyn m
  let F : (ℝ × ℝ) × (ℕ → ((Fin N → ℕ) × (Fin N → ℕ)) × ℝ≥0∞) → ℝ := fun ((u, s), ω₂) ↦
    if u ≤ (T : ℝ) - s then
      f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
        f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1
    else 0
  have hmeas_F : Measurable F := by
    have hjp : Measurable (fun p : (ℝ × ℝ) × (ℕ → ((Fin N → ℕ) × (Fin N → ℕ)) × ℝ≥0∞) ↦
        jumpProcess p.2 ((T : ℝ) - p.1.2 - p.1.1).toNNReal) :=
      measurable_uncurry_jumpProcess.comp ((measurable_real_toNNReal.comp
        ((measurable_const.sub measurable_fst.snd).sub measurable_fst.fst)).prodMk measurable_snd)
    exact Measurable.ite (measurableSet_le measurable_fst.fst
        (measurable_const.sub measurable_fst.snd))
      (((measurable_of_countable fun p : (Fin N → ℕ) × (Fin N → ℕ) ↦ f p.2).comp hjp).sub
        ((measurable_of_countable fun p : (Fin N → ℕ) × (Fin N → ℕ) ↦ f p.1).comp hjp))
      measurable_const
  have hle_pair (u s : ℝ) (ω₂) : |F ((u, s), ω₂)| ≤
      2 * K * pairPopLyapunov m (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal) := by
    dsimp only [F]; split_ifs with hsu
    · have h1 := hbd (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1
      have h2 := hbd (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2
      have hle1 : popLyapunov m (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1 ≤
          pairPopLyapunov m (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal) := by
        simp only [pairPopLyapunov_apply]; exact le_add_of_nonneg_right (popLyapunov_nonneg _ _)
      have hle2 : popLyapunov m (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 ≤
          pairPopLyapunov m (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal) := by
        simp only [pairPopLyapunov_apply]; exact le_add_of_nonneg_left (popLyapunov_nonneg _ _)
      calc |f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
              f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1|
          ≤ |f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2| +
              |f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1| := abs_sub _ _
        _ ≤ K * popLyapunov m (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 +
              K * popLyapunov m (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1 := add_le_add h2 h1
        _ ≤ K * pairPopLyapunov m (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal) +
              K * pairPopLyapunov m (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal) :=
            add_le_add (mul_le_mul_of_nonneg_left hle2 hK) (mul_le_mul_of_nonneg_left hle1 hK)
        _ = 2 * K * pairPopLyapunov m (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal) := by ring
    · simp only [abs_zero]; exact mul_nonneg (by positivity) (pairPopLyapunov_nonneg _ _)
  let μu := volume.restrict (Set.Ioc a b)
  let μs := volume.restrict (Set.Ioc t₁ t₂)
  have : IsFiniteMeasure μu := ⟨by simp [μu]⟩
  have : IsFiniteMeasure μs := ⟨by simp [μs]⟩
  have hprod : Integrable F ((μu.prod μs).prod (net.srnSplitCouplingLaw θ x₁ x₂)) := by
    rw [integrable_prod_iff hmeas_F.aestronglyMeasurable]
    have hae_int : ∀ q ∈ Set.Ioc a b ×ˢ Set.Ioc t₁ t₂,
        Integrable (fun ω₂ ↦ F (q, ω₂)) (net.srnSplitCouplingLaw θ x₁ x₂) := fun q hq ↦
      Integrable.mono' ((integrable_pairPopLyapunov_srnSplitCoupling hdyn hθ m
          ((T : ℝ) - q.2 - q.1).toNNReal x₁ x₂).const_mul (2 * K))
        ((hmeas_F.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω₂ ↦ (Real.norm_eq_abs _).trans_le (hle_pair q.1 q.2 ω₂))
    have hmes : MeasurableSet (Set.Ioc a b ×ˢ Set.Ioc t₁ t₂) :=
      measurableSet_Ioc.prod measurableSet_Ioc
    have hconst_int : Integrable (fun _ : ℝ × ℝ ↦
        2 * K * (Real.exp (c₁ * (T : ℝ)) * pairPopLyapunov m (x₁, x₂))) (μu.prod μs) :=
      integrable_const _
    rw [Measure.prod_restrict] at hconst_int ⊢
    refine ⟨(ae_restrict_iff' hmes).mpr (Filter.Eventually.of_forall hae_int),
      Integrable.mono' hconst_int hmeas_F.norm.aestronglyMeasurable.integral_prod_right'
        ((ae_restrict_iff' hmes).mpr (Filter.Eventually.of_forall fun q hq ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
          have h1 := integral_mono (hae_int q hq).norm
            ((integrable_pairPopLyapunov_srnSplitCoupling hdyn hθ m
              ((T : ℝ) - q.2 - q.1).toNNReal x₁ x₂).const_mul (2 * K))
            fun ω₂ ↦ (Real.norm_eq_abs _).trans_le (hle_pair q.1 q.2 ω₂)
          rw [integral_const_mul] at h1
          have hrem_le : (((T : ℝ) - q.2 - q.1).toNNReal : ℝ) ≤ (T : ℝ) := by
            rcases le_total 0 ((T : ℝ) - q.2 - q.1) with h0 | h0
            · rw [Real.coe_toNNReal _ h0]; linarith [ha.trans hq.1.1.le, ht₁.trans hq.2.1.le]
            · rw [Real.toNNReal_of_nonpos h0, NNReal.coe_zero]; exact T.coe_nonneg
          have hexp : Real.exp (c₁ * (((T : ℝ) - q.2 - q.1).toNNReal : ℝ)) ≤
              Real.exp (c₁ * (T : ℝ)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrem_le hc₁)
          exact h1.trans (mul_le_mul_of_nonneg_left ((hmom₁ θ hθ _ x₁ x₂).trans
            (mul_le_mul_of_nonneg_right hexp (pairPopLyapunov_nonneg _ _))) (by positivity))))⟩
  have hleft : ∀ u ∈ Set.Icc a b,
      (∫ s in t₁..t₂, ∫ ω₂, F ((u, s), ω₂) ∂net.srnSplitCouplingLaw θ x₁ x₂) =
        ∫ s in t₁..min t₂ ((T : ℝ) - u), ∫ ω₂,
          (f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
            f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1)
          ∂net.srnSplitCouplingLaw θ x₁ x₂ := by
    intro u hu
    have hI : IntervalIntegrable (fun s ↦ ∫ ω₂,
        (f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
          f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1)
        ∂net.srnSplitCouplingLaw θ x₁ x₂) volume t₁ (min t₂ ((T : ℝ) - u)) := by
      have hm_s : Measurable (fun s ↦ ∫ ω₂,
          (f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
            f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1)
          ∂net.srnSplitCouplingLaw θ x₁ x₂) :=
        ((measurable_of_countable fun p : (Fin N → ℕ) × (Fin N → ℕ) ↦ f p.2 - f p.1).comp
          (measurable_uncurry_jumpProcess.comp ((measurable_real_toNNReal.comp
            ((measurable_const.sub measurable_fst).sub measurable_const)).prodMk
            measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (le_min ht₁₂ (by linarith [hu.2]))]
      refine (integrableOn_const (C := 2 * K * (Real.exp (c₁ * (T : ℝ)) *
          pairPopLyapunov m (x₁, x₂))) (hs := measure_Ioc_lt_top.ne)).mono'
        hm_s.aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun s hs ↦ by
          rw [Real.norm_eq_abs]
          have hint_ω : Integrable (fun ω₂ ↦ f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
              f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1)
              (net.srnSplitCouplingLaw θ x₁ x₂) :=
            Integrable.mono' ((integrable_pairPopLyapunov_srnSplitCoupling hdyn hθ m
                ((T : ℝ) - s - u).toNNReal x₁ x₂).const_mul (2 * K))
              ((measurable_of_countable fun p : (Fin N → ℕ) × (Fin N → ℕ) ↦ f p.2 - f p.1).comp
                (measurable_jumpProcess _)).aestronglyMeasurable
              (Filter.Eventually.of_forall fun ω₂ ↦ by
                have hsu : u ≤ (T : ℝ) - s := by linarith [hs.2.trans (min_le_right _ _)]
                simpa [F, hsu] using (Real.norm_eq_abs _).trans_le (hle_pair u s ω₂))
          have habs := norm_integral_le_integral_norm _ |>.trans (integral_mono hint_ω.norm
            ((integrable_pairPopLyapunov_srnSplitCoupling hdyn hθ m
              ((T : ℝ) - s - u).toNNReal x₁ x₂).const_mul (2 * K))
            fun ω₂ ↦ by
              have hsu : u ≤ (T : ℝ) - s := by linarith [hs.2.trans (min_le_right _ _)]
              simpa [F, hsu] using (Real.norm_eq_abs _).trans_le (hle_pair u s ω₂))
          rw [integral_const_mul] at habs
          have hrem_nn : 0 ≤ (T : ℝ) - s - u := by linarith [hs.2.trans (min_le_right _ _)]
          have hexp : Real.exp (c₁ * (((T : ℝ) - s - u).toNNReal : ℝ)) ≤
              Real.exp (c₁ * (T : ℝ)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
              (by rw [Real.coe_toNNReal _ hrem_nn]
                  linarith [ha.trans hu.1, ht₁.trans hs.1.le]) hc₁)
          exact habs.trans (mul_le_mul_of_nonneg_left ((hmom₁ θ hθ _ x₁ x₂).trans
            (mul_le_mul_of_nonneg_right hexp (pairPopLyapunov_nonneg _ _))) (by positivity))))
    have heq := intervalIntegral_ite_le_eq_min ht₁₂ (by linarith [hu.2]) hI
    refine (intervalIntegral.integral_congr fun s _ ↦ ?_).trans heq
    dsimp only [F]; split_ifs <;> simp
  have hright_fn : ∀ᵐ ω₂ ∂(net.srnSplitCouplingLaw θ x₁ x₂),
      (∫ u in a..b, ∫ s in t₁..t₂, F ((u, s), ω₂)) =
        ∫ u in a..b, ∫ s in t₁..min t₂ ((T : ℝ) - u),
          (f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
            f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1) := by
    filter_upwards [ae_jumpCountAt_lt_top_srnSplitCoupling hdyn hθ x₁ x₂] with ω₂ hfin
    have hfinT : jumpCountAt ω₂ T < ⊤ := hfin T
    let g : (Fin N → ℕ) × (Fin N → ℕ) → ℝ := fun p ↦ f p.2 - f p.1
    have hI_T : IntervalIntegrable (fun r ↦ g (jumpProcess ω₂ r.toNNReal)) volume 0 (T : ℝ) :=
      intervalIntegrable_jumpProcess_of_jumpCountAt_lt_top hfinT fun _ ↦ intervalIntegrable_const
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hab] at hu
    have hsub : Set.uIcc t₁ (min t₂ ((T : ℝ) - u)) ⊆
        Set.uIcc ((T : ℝ) - u - 0) ((T : ℝ) - u - (T : ℝ)) := by
      have ht₁_le_min : t₁ ≤ min t₂ ((T : ℝ) - u) := le_min ht₁₂ (by linarith [hu.2])
      rw [Set.uIcc_of_le ht₁_le_min, Set.uIcc_of_ge (by linarith [T.coe_nonneg])]
      intro s hs; refine ⟨by linarith [hs.1, ha.trans hu.1], ?_⟩
      linarith [hs.2.trans (min_le_right t₂ ((T : ℝ) - u))]
    have hI : IntervalIntegrable (fun s ↦
        f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
          f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1) volume t₁ (min t₂ ((T : ℝ) - u)) := by
      have hcomp := (hI_T.comp_sub_left ((T : ℝ) - u)).mono_set hsub
      convert hcomp using 2 with s; simp only [g, sub_right_comm]
    have heq := intervalIntegral_ite_le_eq_min ht₁₂ (by linarith [hu.2]) hI
    refine (intervalIntegral.integral_congr fun s _ ↦ ?_).trans heq
    rfl
  have hω_ae : ∀ᵐ ω₂ ∂(net.srnSplitCouplingLaw θ x₁ x₂),
      (∫ p : ℝ × ℝ, F (p, ω₂) ∂(μu.prod μs)) =
        ∫ u in a..b, ∫ s in t₁..t₂, F ((u, s), ω₂) := by
    filter_upwards [hprod.prod_left_ae] with ω₂ hω₂
    rw [integral_prod _ hω₂, ← intervalIntegral.integral_of_le hab]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [← intervalIntegral.integral_of_le ht₁₂]
  have hint_final : Integrable (fun ω₂ ↦ ∫ u in a..b, ∫ s in t₁..min t₂ ((T : ℝ) - u),
      (f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
        f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1))
      (net.srnSplitCouplingLaw θ x₁ x₂) :=
    (hprod.integral_prod_right.congr hω_ae).congr hright_fn
  refine ⟨hint_final, ?_⟩
  have hLHS : (∫ u in a..b, ∫ s in t₁..min t₂ ((T : ℝ) - u), ∫ ω₂,
      (f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
        f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1)
      ∂net.srnSplitCouplingLaw θ x₁ x₂) =
      ∫ p : ℝ × ℝ, ∫ ω₂, F (p, ω₂) ∂net.srnSplitCouplingLaw θ x₁ x₂ ∂(μu.prod μs) := by
    rw [integral_prod _ hprod.integral_prod_left, ← intervalIntegral.integral_of_le hab]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hab] at hu
    rw [← intervalIntegral.integral_of_le ht₁₂, hleft u hu]
  have hRHS : (∫ ω₂, ∫ p : ℝ × ℝ, F (p, ω₂) ∂(μu.prod μs) ∂net.srnSplitCouplingLaw θ x₁ x₂) =
      ∫ ω₂, (∫ u in a..b, ∫ s in t₁..min t₂ ((T : ℝ) - u),
        (f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
          f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1))
        ∂net.srnSplitCouplingLaw θ x₁ x₂ :=
    (integral_congr_ae hω_ae).trans (integral_congr_ae hright_fn)
  exact hLHS.trans ((integral_integral_swap hprod).trans hRHS)

/-- Outer-expectation form of `secondTerm_eq_nested_splitCoupling`
(Eq. (21), `main.tex:376-380`), pulling the innermost split-coupling
expectation `∫ ω₂` outside the deterministic `(u, s)` double integral. -/
theorem secondTerm_eq_nested_splitCoupling_outer (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hdyn : net.SatisfiesPropensityDynkinOn U)
    {i j : Fin d} (hreg : net.SatisfiesPropensityRegularityOn U i j)
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) {θ : Fin d → ℝ} (hθ : θ ∈ U)
    (x₀ : Fin N → ℕ) (T : ℝ≥0) :
    (∑ k : Fin M, ∫ ω, (∫ s in (0 : ℝ)..(T : ℝ),
      partialDeriv i (net.propensity k (jumpProcess ω s.toNNReal)) θ *
        stateDiff (net.stoich k)
          (fun y ↦ net.firstOrderSensitivity j θ y f ((T : ℝ) - s).toNNReal)
          (jumpProcess ω s.toNNReal)) ∂net.srnLaw θ x₀) =
      ∫ ω, (∑' p : ℕ, if jumpTime ω p < (T : ℝ≥0∞) then
        ∑ k : Fin M, partialDeriv i (net.propensity k (ω p).1) θ *
          ∫ ω₁, (∑' q : ℕ,
            if jumpTime ω₁ q < (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞) then
              ∑ ℓ : Fin M,
                ((partialDeriv j (net.propensity ℓ (ω₁ q).1.2) θ *
                  ∫ ω₂, (∫ u in (jumpTime ω₁ q).toReal..
                    (min (jumpTime ω₁ (q + 1))
                      (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞)).toReal,
                    ∫ s in (jumpTime ω p).toReal..
                      min ((min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal) ((T : ℝ) - u),
                      (f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
                        f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1))
                    ∂net.srnSplitCouplingLaw θ (ω₁ q).1.2 (net.srnJumpMap ℓ (ω₁ q).1.2)) -
                 (partialDeriv j (net.propensity ℓ (ω₁ q).1.1) θ *
                  ∫ ω₂, (∫ u in (jumpTime ω₁ q).toReal..
                    (min (jumpTime ω₁ (q + 1))
                      (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞)).toReal,
                    ∫ s in (jumpTime ω p).toReal..
                      min ((min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal) ((T : ℝ) - u),
                      (f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).2 -
                        f (jumpProcess ω₂ ((T : ℝ) - s - u).toNNReal).1))
                    ∂net.srnSplitCouplingLaw θ (ω₁ q).1.1 (net.srnJumpMap ℓ (ω₁ q).1.1)))
            else 0) ∂net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1)
      else 0) ∂net.srnLaw θ x₀ := by
  rw [secondTerm_eq_nested_splitCoupling net hU hdyn hreg hf hθ x₀ T]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ tsum_congr fun p ↦ ?_)
  split_ifs with hp
  · refine Finset.sum_congr rfl fun k _ ↦ congrArg _ (integral_congr_ae
      (Filter.Eventually.of_forall fun ω₁ ↦ tsum_congr fun q ↦ ?_))
    split_ifs with hq
    · have ht₁ : 0 ≤ (jumpTime ω p).toReal := ENNReal.toReal_nonneg
      have ht₁₂ : (jumpTime ω p).toReal ≤ (min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal :=
        ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))
          (le_min (monotone_jumpTime ω (Nat.le_succ p)) hp.le)
      have ht₂T : (min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal ≤ (T : ℝ) :=
        ENNReal.toReal_mono ENNReal.coe_ne_top (min_le_right _ _)
      have htT : (jumpTime ω p).toReal ≤ (T : ℝ) := ht₁₂.trans ht₂T
      let rem : ℝ≥0∞ := (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞)
      have hrem_coe : rem.toReal = (T : ℝ) - (jumpTime ω p).toReal := by
        simp [rem, Real.coe_toNNReal _ (sub_nonneg.mpr htT)]
      have ha : 0 ≤ (jumpTime ω₁ q).toReal := ENNReal.toReal_nonneg
      have hab : (jumpTime ω₁ q).toReal ≤ (min (jumpTime ω₁ (q + 1)) rem).toReal :=
        ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))
          (le_min (monotone_jumpTime ω₁ (Nat.le_succ q)) hq.le)
      have hbT : (min (jumpTime ω₁ (q + 1)) rem).toReal ≤ (T : ℝ) - (jumpTime ω p).toReal :=
        (ENNReal.toReal_mono ENNReal.coe_ne_top (min_le_right _ _)).trans_eq hrem_coe
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [(srnSplitCoupling_double_intervalIntegral_sub_fubini net hdyn hθ hf
          (ω₁ q).1.2 (net.srnJumpMap ℓ (ω₁ q).1.2) ha hab hbT ht₁ ht₁₂).2,
        (srnSplitCoupling_double_intervalIntegral_sub_fubini net hdyn hθ hf
          (ω₁ q).1.1 (net.srnJumpMap ℓ (ω₁ q).1.1) ha hab hbT ht₁ ht₁₂).2]
    · rfl
  · rfl

end SecondTermDoubleBPA

end Papers.arxiv_2410_11471

end
