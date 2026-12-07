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

public import PaperLib.Probability.PureJumpProcess.LyapunovMoment
public import PaperLib.Probability.PureJumpProcess.MatrixDuhamel
public import PaperLib.Probability.PureJumpProcess.StoppedChain
public import Papers.arxiv_2410_11471.MomentBounds

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# First-Order BPA Sensitivity Formula and Truncated Semigroup Approximation

First-order parameter sensitivity theory for stochastic reaction networks (`arXiv:2410.11471v1`,
`main.tex`, Section 2 and Section 3.1.1, Eq. (14)) under
standard Lean axioms:

1. **Coordinate partial-derivative bridge**: linking `partialDeriv` and `partialDeriv2` to `fderiv`
   and `ContDiffOn`.
2. **Uniform stopped Lyapunov bounds, Fubini, and output continuity**: uniform polynomial moment
   bounds for sublevel-stopped chains, joint continuity of `expectedOutput`, general trajectory
   Fubini/integrability, and uniform $O(B^{-1/2})$ truncation-error transfer.
3. **Truncated first-order semigroup derivatives (`stoppedFirstDeriv`)**: derivative of
   `stoppedExpectedOutput`, trajectory integral identification, joint continuity, uniform moment
   bounds, and uniform $O(B^{-1/2})$ convergence.
4. **First-order BPA formula (Section 3.1.1, Eq. (14))**: `hasDerivAt_expectedOutput_coord`,
   `firstOrderSensitivity_eq_integral_firstOrderPathFunctional`,
   `integrable_firstOrderPathFunctional`, `abs_firstOrderSensitivity_le_of_polyGrowth`, and
   `continuousOn_firstOrderSensitivity`.

## Main declarations

* `Papers.arxiv_2410_11471.partialDeriv_eq_fderiv_of_contDiffOn`
* `Papers.arxiv_2410_11471.partialDeriv2_eq_fderiv_of_contDiffOn`
* `Papers.arxiv_2410_11471.ReactionNetwork.abs_stoppedExpectedOutput_le_of_polyGrowth`
* `Papers.arxiv_2410_11471.ReactionNetwork.continuousOn_expectedOutput`
* `Papers.arxiv_2410_11471.ReactionNetwork.stoppedFirstDeriv`
* `Papers.arxiv_2410_11471.ReactionNetwork.hasDerivAt_expectedOutput_coord`
* `ReactionNetwork.firstOrderSensitivity_eq_integral_firstOrderPathFunctional`
* `Papers.arxiv_2410_11471.ReactionNetwork.integrable_firstOrderPathFunctional`
* `Papers.arxiv_2410_11471.ReactionNetwork.abs_firstOrderSensitivity_le_of_polyGrowth`
* `Papers.arxiv_2410_11471.ReactionNetwork.continuousOn_firstOrderSensitivity`
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval Matrix NNReal Topology

namespace Papers.arxiv_2410_11471

/-! ### 1. Coordinate Partial-Derivative Bridge -/

section CalculusBridge

theorem hasDerivAt_partialDeriv_coord {d : ℕ} {g : (Fin d → ℝ) → ℝ} {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) (hg : ContDiffOn ℝ 1 g U) {θ : Fin d → ℝ} (hθ : θ ∈ U) (j : Fin d) :
    HasDerivAt (fun s : ℝ ↦ g (θ + s • Pi.single j (1 : ℝ)))
      (fderiv ℝ g θ (Pi.single j (1 : ℝ))) 0 := by
  have hd := ((hg.differentiableOn (by simp) θ hθ).differentiableAt (hU.mem_nhds hθ)).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ ↦ θ + s • Pi.single j (1 : ℝ)) (Pi.single j (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add θ
  simpa [Function.comp_def] using hd.comp_hasDerivAt_of_eq 0 hline (by simp)

theorem partialDeriv_eq_fderiv_of_contDiffOn {d : ℕ} {g : (Fin d → ℝ) → ℝ}
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hg : ContDiffOn ℝ 1 g U) {θ : Fin d → ℝ}
    (hθ : θ ∈ U) (j : Fin d) :
    partialDeriv j g θ = fderiv ℝ g θ (Pi.single j (1 : ℝ)) := by
  rw [partialDeriv_apply]
  exact (hasDerivAt_partialDeriv_coord hU hg hθ j).deriv

theorem contDiffOn_partialDeriv_of_contDiffOn {d : ℕ} {g : (Fin d → ℝ) → ℝ}
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) {m n : ℕ∞} (hmn : (m : WithTop ℕ∞) + 1 ≤ n)
    (hg : ContDiffOn ℝ n g U) (j : Fin d) :
    ContDiffOn ℝ m (partialDeriv j g) U := by
  have hf1 : ContDiffOn ℝ m (fun ξ ↦ fderiv ℝ g ξ (Pi.single j (1 : ℝ))) U := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).contDiff.comp_contDiffOn
        (hg.fderiv_of_isOpen hU hmn)
  exact hf1.congr fun ξ hξ ↦
    partialDeriv_eq_fderiv_of_contDiffOn hU (hg.of_le (le_trans (by norm_num) hmn)) hξ j

theorem continuousOn_partialDeriv_of_contDiffOn {d : ℕ} {g : (Fin d → ℝ) → ℝ}
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hg : ContDiffOn ℝ 1 g U) (j : Fin d) :
    ContinuousOn (partialDeriv j g) U := by
  have hfc : ContinuousOn (fun ξ ↦ fderiv ℝ g ξ (Pi.single j (1 : ℝ))) U := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).continuous.comp_continuousOn
        (hg.continuousOn_fderiv_of_isOpen hU le_rfl)
  exact hfc.congr fun ξ hξ ↦ partialDeriv_eq_fderiv_of_contDiffOn hU hg hξ j

theorem partialDeriv2_eq_fderiv_of_contDiffOn {d : ℕ} {g : (Fin d → ℝ) → ℝ}
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hg : ContDiffOn ℝ 2 g U) {θ : Fin d → ℝ}
    (hθ : θ ∈ U) (i j : Fin d) :
    partialDeriv2 i j g θ =
      fderiv ℝ (fun ξ ↦ fderiv ℝ g ξ (Pi.single j (1 : ℝ))) θ (Pi.single i (1 : ℝ)) := by
  have h1 : ContDiffOn ℝ 1 (partialDeriv j g) U :=
    contDiffOn_partialDeriv_of_contDiffOn hU (m := 1) (n := 2) (by norm_num) hg j
  rw [partialDeriv2_apply, partialDeriv_eq_fderiv_of_contDiffOn hU h1 hθ i]
  have hev : partialDeriv j g =ᶠ[𝓝 θ] fun ξ ↦ fderiv ℝ g ξ (Pi.single j (1 : ℝ)) :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hθ) fun ξ hξ ↦
      partialDeriv_eq_fderiv_of_contDiffOn hU (hg.of_le (by norm_num)) hξ j
  rw [hev.fderiv_eq]

theorem continuousOn_partialDeriv2_of_contDiffOn {d : ℕ} {g : (Fin d → ℝ) → ℝ}
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hg : ContDiffOn ℝ 2 g U) (i j : Fin d) :
    ContinuousOn (partialDeriv2 i j g) U := by
  have h1 : ContDiffOn ℝ 1 (partialDeriv j g) U :=
    contDiffOn_partialDeriv_of_contDiffOn hU (m := 1) (n := 2) (by norm_num) hg j
  exact (continuousOn_partialDeriv_of_contDiffOn hU h1 i).congr fun ξ _ ↦
    partialDeriv2_apply i j g ξ

end CalculusBridge

/-! ### 2. Uniform Stopped Lyapunov Bounds, Output Continuity, and Trajectory Fubini -/

section UniformBounds

theorem exists_uniform_nat_pow_bound {N M d : ℕ} {U : Set (Fin d → ℝ)}
    {h : Fin M → (Fin N → ℕ) → (Fin d → ℝ) → ℝ}
    (hh : ∀ k : Fin M, ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ),
      ∀ x : Fin N → ℕ, ∀ ξ ∈ U, |h k x ξ| ≤ C * (1 + (stateNorm x : ℝ) ^ r)) :
    ∃ K ≥ (0 : ℝ), ∃ m : ℕ, ∀ k : Fin M, ∀ x : Fin N → ℕ, ∀ ξ ∈ U,
      |h k x ξ| ≤ K * popLyapunov m x := by
  choose C hC r hr hb using hh
  have hnat : ∀ k : Fin M, ∃ Kk ≥ (0 : ℝ), ∃ mk : ℕ,
      ∀ x : Fin N → ℕ, C k * (1 + (stateNorm x : ℝ) ^ (r k)) ≤ Kk * popLyapunov mk x := by
    intro k
    have hpoly : HasPolyGrowth (fun x : Fin N → ℕ ↦ C k * (1 + (stateNorm x : ℝ) ^ (r k))) :=
      (hasPolyGrowth_iff _).mpr ⟨C k, hC k, r k, hr k, fun x ↦ by
        rw [abs_of_nonneg (mul_nonneg (hC k) (by positivity))]⟩
    obtain ⟨Kk, hKk, mk, hk⟩ := hasPolyGrowth_le_mul_popLyapunov hpoly
    exact ⟨Kk, hKk, mk, fun x ↦ (le_abs_self _).trans (hk x)⟩
  choose Kk hKk mk hmk using hnat
  refine ⟨∑ k : Fin M, Kk k, Finset.sum_nonneg fun k _ ↦ hKk k,
    Finset.univ.sup mk, fun k x ξ hξ ↦ (hb k x ξ hξ).trans ((hmk k x).trans ?_)⟩
  exact mul_le_mul (Finset.single_le_sum (fun j _ ↦ hKk j) (Finset.mem_univ k))
    (popLyapunov_mono_degree (Finset.le_sup (Finset.mem_univ k)) x)
    (popLyapunov_nonneg _ _) (Finset.sum_nonneg fun j _ ↦ hKk j)

theorem tendstoUniformlyOn_atTop_of_inv_sqrt {α : Type*} {F : ℝ → α → ℝ} {g : α → ℝ}
    {s : Set α} {C : ℝ} (hC : ∀ B > (0 : ℝ), ∀ x ∈ s, |g x - F B x| ≤ C / Real.sqrt B) :
    TendstoUniformlyOn F g atTop s := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have htend : Tendsto (fun B : ℝ ↦ C / Real.sqrt B) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  refine ((htend.eventually (gt_mem_nhds hε)).and (eventually_gt_atTop (0 : ℝ))).mono
    fun B ⟨hBlt, hBpos⟩ x hx ↦ ?_
  rw [Real.dist_eq]
  exact (hC B hBpos x hx).trans_lt hBlt

theorem measurable_prod_countable_snd {α S β : Type*} [MeasurableSpace α] [MeasurableSpace S]
    [MeasurableSpace β] [Countable S] [MeasurableSingletonClass S] {g : α → S → β}
    (hg : ∀ y : S, Measurable (fun u ↦ g u y)) : Measurable (Function.uncurry g) := by
  intro s hs
  rw [show Function.uncurry g ⁻¹' s = ⋃ y : S, ((fun u ↦ g u y) ⁻¹' s) ×ˢ ({y} : Set S) from by
    ext ⟨u, y⟩; simp]
  exact MeasurableSet.iUnion fun y ↦ (hg y hs).prod (measurableSet_singleton y)

namespace ReactionNetwork

variable {N M d : ℕ}

theorem popLyapunov_srnJumpMap_le (net : ReactionNetwork N M d) (m : ℕ) (k : Fin M)
    (y : Fin N → ℕ) :
    popLyapunov m (net.srnJumpMap k y) ≤
      (1 + (net.maxStoichNorm : ℝ)) ^ m * popLyapunov m y := by
  rw [popLyapunov_apply, popLyapunov_apply, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ m
  have hcast : (stateNorm (net.srnJumpMap k y) : ℝ) ≤
      (stateNorm y : ℝ) + (net.maxStoichNorm : ℝ) := by
    exact_mod_cast net.stateNorm_srnJumpMap_le k y
  nlinarith [Nat.cast_nonneg (α := ℝ) (stateNorm y), Nat.cast_nonneg (α := ℝ) net.maxStoichNorm]

theorem abs_stateDiff_le_of_popLyapunov (net : ReactionNetwork N M d) {ψ : (Fin N → ℕ) → ℝ}
    {K : ℝ} (hK : 0 ≤ K) {m : ℕ} (hψ : ∀ z : Fin N → ℕ, |ψ z| ≤ K * popLyapunov m z)
    (k : Fin M) (y : Fin N → ℕ) :
    |stateDiff (net.stoich k) ψ y| ≤
      K * ((1 + (net.maxStoichNorm : ℝ)) ^ m + 1) * popLyapunov m y := by
  rw [stateDiff_apply, ← srnJumpMap_apply]
  have h1 := (abs_sub (ψ (net.srnJumpMap k y)) (ψ y)).trans (add_le_add (hψ _) (hψ _))
  have h2 := mul_le_mul_of_nonneg_left (net.popLyapunov_srnJumpMap_le m k y) hK
  linarith

theorem abs_sum_mul_stateDiff_le (net : ReactionNetwork N M d) {a : Fin M → (Fin N → ℕ) → ℝ}
    {ψ : (Fin N → ℕ) → ℝ} {Ka Kψ : ℝ} (hKa : 0 ≤ Ka) (hKψ : 0 ≤ Kψ) {ma mψ : ℕ}
    (ha : ∀ k y, |a k y| ≤ Ka * popLyapunov ma y)
    (hψ : ∀ z, |ψ z| ≤ Kψ * popLyapunov mψ z) (y : Fin N → ℕ) :
    |∑ k : Fin M, a k y * stateDiff (net.stoich k) ψ y| ≤
      (M : ℝ) * Ka * (Kψ * ((1 + (net.maxStoichNorm : ℝ)) ^ mψ + 1)) *
        popLyapunov (ma + mψ) y := by
  let Kψ' := Kψ * ((1 + (net.maxStoichNorm : ℝ)) ^ mψ + 1)
  calc |∑ k : Fin M, a k y * stateDiff (net.stoich k) ψ y|
      ≤ ∑ k : Fin M, |a k y| * |stateDiff (net.stoich k) ψ y| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (by simp only [abs_mul]; rfl)
    _ ≤ ∑ _k : Fin M, (Ka * popLyapunov ma y) * (Kψ' * popLyapunov mψ y) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul (ha k y)
          (net.abs_stateDiff_le_of_popLyapunov hKψ hψ k y) (abs_nonneg _)
          (mul_nonneg hKa (popLyapunov_nonneg _ _))
    _ = (M : ℝ) * Ka * Kψ' * popLyapunov (ma + mψ) y := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← popLyapunov_mul]; ring

private lemma stopped_drift_of_dynkinOn (net : ReactionNetwork N M d) {U : Set (Fin d → ℝ)}
    (hdyn : net.SatisfiesPropensityDynkinOn U) (m : ℕ) :
    ∃ c ≥ (0 : ℝ), ∀ ξ ∈ U, ∀ B : ℝ, ∀ x : Fin N → ℕ,
      jumpOp net.srnJumpMap (stoppedJumpRate (stoppedDomain B) (net.srnRate ξ))
        (popLyapunov m) x ≤ c * popLyapunov m x := by
  obtain ⟨c, hc, hdrift⟩ := net.srnGenerator_popLyapunov_le_of_dynkinOn hdyn m
  refine ⟨c, hc, fun ξ hξ B x ↦ ?_⟩
  by_cases hx : x ∈ stoppedDomain B
  · rw [jumpOp_stoppedJumpRate_of_mem (fun _ _ _ ↦ rfl) _ _ hx, ← srnGenerator_def]
    exact hdrift ξ hξ x
  · rw [jumpOp_stoppedJumpRate_of_notMem _ _ _ hx]
    exact mul_nonneg hc (popLyapunov_nonneg m x)

theorem integrable_popLyapunov_stopped_of_dynkinOn (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U) {ξ : Fin d → ℝ}
    (hξ : ξ ∈ U) (B : ℝ) (m : ℕ) (t : ℝ≥0) (x₀ : Fin N → ℕ) :
    Integrable (fun ω ↦ popLyapunov m (jumpProcess ω t))
      (jumpChainLaw net.srnJumpMap (stoppedJumpRate (stoppedDomain B) (net.srnRate ξ)) x₀) := by
  rcases m with _ | m'
  · simpa only [popLyapunov_zero] using integrable_const (1 : ℝ)
  · have hnn := ((satisfiesPropensityDynkinOn_def net U).mp hdyn).1
    obtain ⟨c, _, hdrift⟩ := net.stopped_drift_of_dynkinOn hdyn (m' + 1)
    exact integrable_lyapunov_jumpProcess net.srnJumpMap
      (stoppedJumpRate_nonneg fun k x ↦ by rw [srnRate_apply]; exact hnn k x ξ hξ)
      (popLyapunov_nonneg _) (finite_sublevel_popLyapunov (Nat.succ_le_succ (Nat.zero_le m')))
      (fun x ↦ hdrift ξ hξ B x) t x₀

theorem integral_popLyapunov_stopped_le_of_dynkinOn (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U) (m : ℕ) :
    ∃ c ≥ (0 : ℝ), ∀ ξ ∈ U, ∀ (B : ℝ) (t : ℝ≥0) (x₀ : Fin N → ℕ),
      ∫ ω, popLyapunov m (jumpProcess ω t)
          ∂jumpChainLaw net.srnJumpMap (stoppedJumpRate (stoppedDomain B) (net.srnRate ξ)) x₀ ≤
        Real.exp (c * (t : ℝ)) * popLyapunov m x₀ := by
  rcases m with _ | m'
  · exact ⟨0, le_rfl, fun _ _ _ _ _ ↦ by simp⟩
  · have hnn := ((satisfiesPropensityDynkinOn_def net U).mp hdyn).1
    obtain ⟨c, hc, hdrift⟩ := net.stopped_drift_of_dynkinOn hdyn (m' + 1)
    exact ⟨c, hc, fun ξ hξ B t x₀ ↦ integral_jumpProcess_le_of_lyapunov net.srnJumpMap
      (stoppedJumpRate_nonneg fun k x ↦ by rw [srnRate_apply]; exact hnn k x ξ hξ)
      (popLyapunov_nonneg _) (finite_sublevel_popLyapunov (Nat.succ_le_succ (Nat.zero_le m')))
      hc (fun x ↦ hdrift ξ hξ B x) t x₀⟩

theorem abs_stoppedExpectedOutput_le_of_polyGrowth (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U) {f : (Fin N → ℕ) → ℝ}
    (hf : HasPolyGrowth f) :
    ∃ K ≥ (0 : ℝ), ∃ c ≥ (0 : ℝ), ∃ m : ℕ, ∀ ξ ∈ U, ∀ (B : ℝ) (t : ℝ≥0) (x₀ : Fin N → ℕ),
      |net.stoppedExpectedOutput B ξ x₀ f t| ≤ K * Real.exp (c * (t : ℝ)) * popLyapunov m x₀ := by
  obtain ⟨K, hK, m, hbound⟩ := hasPolyGrowth_le_mul_popLyapunov hf
  obtain ⟨c, hc, hmom⟩ := net.integral_popLyapunov_stopped_le_of_dynkinOn hdyn m
  refine ⟨K, hK, c, hc, m, fun ξ hξ B t x₀ ↦ ?_⟩
  rw [stoppedExpectedOutput_def]
  have hintV := net.integrable_popLyapunov_stopped_of_dynkinOn hdyn hξ B m t x₀
  have hintf : Integrable (fun ω ↦ f (jumpProcess ω t))
      (jumpChainLaw net.srnJumpMap (stoppedJumpRate (stoppedDomain B) (net.srnRate ξ)) x₀) :=
    Integrable.mono' (hintV.const_mul K)
      ((measurable_of_countable f).comp (measurable_jumpProcess t)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hbound _))
  calc |∫ ω, f (jumpProcess ω t)
          ∂jumpChainLaw net.srnJumpMap (stoppedJumpRate (stoppedDomain B) (net.srnRate ξ)) x₀|
      ≤ ∫ ω, |f (jumpProcess ω t)|
          ∂jumpChainLaw net.srnJumpMap (stoppedJumpRate (stoppedDomain B) (net.srnRate ξ)) x₀ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ω, K * popLyapunov m (jumpProcess ω t)
          ∂jumpChainLaw net.srnJumpMap (stoppedJumpRate (stoppedDomain B) (net.srnRate ξ)) x₀ :=
        integral_mono hintf.abs (hintV.const_mul K) fun _ ↦ hbound _
    _ = K * ∫ ω, popLyapunov m (jumpProcess ω t)
          ∂jumpChainLaw net.srnJumpMap (stoppedJumpRate (stoppedDomain B) (net.srnRate ξ)) x₀ :=
        integral_const_mul _ _
    _ ≤ K * (Real.exp (c * (t : ℝ)) * popLyapunov m x₀) :=
        mul_le_mul_of_nonneg_left (hmom ξ hξ B t x₀) hK
    _ = K * Real.exp (c * (t : ℝ)) * popLyapunov m x₀ := by ring

theorem continuousOn_exp_smul_stoppedQ (net : ReactionNetwork N M d) {U : Set (Fin d → ℝ)}
    (hreg : ∀ k : Fin M, ∀ x : Fin N → ℕ, ContDiffOn ℝ 1 (net.propensity k x) U) (B : ℝ)
    {X : Type*} [TopologicalSpace X] {s : Set X} {g : X → Fin d → ℝ} {h : X → ℝ}
    (hg : ContinuousOn g s) (hmem : ∀ x ∈ s, g x ∈ U) (hh : ContinuousOn h s) :
    ContinuousOn (fun x ↦ NormedSpace.exp
      (h x • jumpOpMatrix (net.stoppedSrnJumpMapSub B) (net.stoppedSrnRateSub B (g x)))) s := by
  have hrate (k : Fin M) (z : ↥(net.stoppedDomainPlus B)) :
      ContinuousOn (fun ξ ↦ net.stoppedSrnRateSub B ξ k z) U := by
    by_cases hz : z.1 ∈ stoppedDomain B
    · exact (hreg k z.1).continuousOn.congr fun ξ _ ↦ net.stoppedSrnRateSub_of_mem ξ k hz
    · exact continuousOn_const.congr fun ξ _ ↦ net.stoppedSrnRateSub_of_notMem ξ k hz
  have hQ : ContinuousOn (fun ξ ↦ jumpOpMatrix (net.stoppedSrnJumpMapSub B)
      (net.stoppedSrnRateSub B ξ)) U := by
    have hQ_entry (y₁ y₂ : ↥(net.stoppedDomainPlus B)) : ContinuousOn (fun ξ ↦
        jumpOpMatrix (net.stoppedSrnJumpMapSub B) (net.stoppedSrnRateSub B ξ) y₁ y₂) U := by
      simp only [jumpOpMatrix_apply]
      refine ContinuousOn.sub (continuousOn_finsetSum _ fun k _ ↦ hrate k y₁) ?_
      by_cases hy : y₁ = y₂
      · simp only [hy, ↓reduceIte]; exact continuousOn_finsetSum _ fun k _ ↦ hrate k y₂
      · simp only [hy, ↓reduceIte]; exact continuousOn_const
    exact fun ξ hξ ↦ continuousWithinAt_pi.mpr fun y₁ ↦
      continuousWithinAt_pi.mpr fun y₂ ↦ hQ_entry y₁ y₂ ξ hξ
  open scoped Matrix.Norms.Operator in
  exact (NormedSpace.exp_continuous (𝔸 := Matrix _ _ ℝ)).comp_continuousOn
    (hh.smul (hQ.comp hg hmem))

theorem continuousOn_stoppedExpectedOutput (net : ReactionNetwork N M d) {U : Set (Fin d → ℝ)}
    (hnn : ∀ k x, ∀ ξ ∈ U, 0 ≤ net.propensity k x ξ)
    (hreg : ∀ k : Fin M, ∀ x : Fin N → ℕ, ContDiffOn ℝ 1 (net.propensity k x) U)
    {B : ℝ} {x₀ : Fin N → ℕ} (hx₀ : x₀ ∈ net.stoppedDomainPlus B) (f : (Fin N → ℕ) → ℝ) :
    ContinuousOn (fun p : (Fin d → ℝ) × ℝ ↦ net.stoppedExpectedOutput B p.1 x₀ f p.2.toNNReal)
      (U ×ˢ Set.univ) := by
  have hexp := net.continuousOn_exp_smul_stoppedQ hreg B (s := U ×ˢ (Set.univ : Set ℝ))
    continuousOn_fst (fun _ hp ↦ hp.1)
    (continuous_snd.max (continuous_const (y := (0 : ℝ)))).continuousOn
  have hmul : ContinuousOn (fun p : (Fin d → ℝ) × ℝ ↦
      (NormedSpace.exp (max p.2 (0 : ℝ) • jumpOpMatrix (net.stoppedSrnJumpMapSub B)
        (net.stoppedSrnRateSub B p.1)) *ᵥ (f ∘ Subtype.val)) ⟨x₀, hx₀⟩) (U ×ˢ Set.univ) := by
    simp only [Matrix.mulVec, dotProduct, Function.comp_apply]
    refine continuousOn_finsetSum _ fun y _ ↦ ContinuousOn.mul ?_ continuousOn_const
    exact fun p hp ↦
      continuousWithinAt_pi.mp (continuousWithinAt_pi.mp (hexp p hp) ⟨x₀, hx₀⟩) y
  refine hmul.congr fun p hp ↦ ?_
  rw [net.stoppedExpectedOutput_eq_exp_smul_mulVec B
    (fun k x ↦ hnn k x p.1 hp.1) hx₀ f p.2.toNNReal]
  rfl

theorem continuousOn_expectedOutput (net : ReactionNetwork N M d) {U : Set (Fin d → ℝ)}
    (hdyn : net.SatisfiesPropensityDynkinOn U)
    (hreg : ∀ k : Fin M, ∀ x : Fin N → ℕ, ContDiffOn ℝ 1 (net.propensity k x) U)
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) (x₀ : Fin N → ℕ) :
    ContinuousOn (fun p : (Fin d → ℝ) × ℝ ↦ net.expectedOutput p.1 x₀ f p.2.toNNReal)
      (U ×ˢ Set.univ) := by
  intro p hp
  obtain ⟨n, hn⟩ := exists_nat_gt p.2
  let T : ℝ≥0 := n
  have hT : p.2 < (T : ℝ) := by exact_mod_cast hn
  have hset_nhd : U ×ˢ Set.Iio (T : ℝ) ∈ 𝓝[(U ×ˢ (Set.univ : Set ℝ))] p :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨Set.univ ×ˢ Set.Iio (T : ℝ),
      (isOpen_univ.prod isOpen_Iio).mem_nhds ⟨trivial, hT⟩, fun _ hq ↦ ⟨hq.2.1, hq.1.2⟩⟩
  obtain ⟨K, hK, c, hc, m, _, hbound⟩ := net.abs_expectedOutput_sub_stopped_le hdyn hf
  have hunif : TendstoUniformlyOn
      (fun B (q : (Fin d → ℝ) × ℝ) ↦ net.stoppedExpectedOutput B q.1 x₀ f q.2.toNNReal)
      (fun q ↦ net.expectedOutput q.1 x₀ f q.2.toNNReal) atTop (U ×ˢ Set.Iio (T : ℝ)) := by
    refine tendstoUniformlyOn_atTop_of_inv_sqrt
      (C := K * Real.exp (c * (T : ℝ)) * popLyapunov m x₀) fun B hB q hq ↦
        (hbound q.1 hq.1 hB q.2.toNNReal x₀).trans
          (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg B))
    have hqt : (q.2.toNNReal : ℝ) ≤ (T : ℝ) := max_le hq.2.le T.coe_nonneg
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hqt hc)) hK) (popLyapunov_nonneg _ _)
  have hnn := ((satisfiesPropensityDynkinOn_def net U).mp hdyn).1
  have hfreq : ∃ᶠ B in atTop, ContinuousOn
      (fun q : (Fin d → ℝ) × ℝ ↦ net.stoppedExpectedOutput B q.1 x₀ f q.2.toNNReal)
      (U ×ˢ Set.Iio (T : ℝ)) :=
    (eventually_ge_atTop (popLyapunov 1 x₀)).frequently.mono fun B hB ↦
      (net.continuousOn_stoppedExpectedOutput hnn hreg
        (net.stoppedDomain_subset_stoppedDomainPlus B ((mem_stoppedDomain_iff).mpr hB)) f).mono
        (Set.prod_mono Subset.rfl (Set.subset_univ _))
  exact (hunif.continuousOn hfreq p ⟨hp.1, hT⟩).mono_of_mem_nhdsWithin hset_nhd

theorem trajectory_integral_fubini_of_lyapunov
    {P : Measure (ℕ → (Fin N → ℕ) × ℝ≥0∞)} [IsProbabilityMeasure P]
    {m : ℕ} {c : ℝ} {x₀ : Fin N → ℕ} {t : ℝ≥0}
    (hintV : ∀ u : ℝ≥0, Integrable (fun ω ↦ popLyapunov m (jumpProcess ω u)) P)
    (hmom : ∀ u : ℝ≥0, ∫ ω, popLyapunov m (jumpProcess ω u) ∂P ≤
      Real.exp (c * (u : ℝ)) * popLyapunov m x₀) (hc : 0 ≤ c)
    {G : ℝ → (Fin N → ℕ) → ℝ} (hGm : ∀ y, Measurable (fun u ↦ G u y))
    {K : ℝ} (hK : 0 ≤ K) (hGb : ∀ u ∈ Set.Icc (0 : ℝ) (t : ℝ), ∀ y, |G u y| ≤ K * popLyapunov m y) :
    IntervalIntegrable (fun u ↦ ∫ ω, G u (jumpProcess ω u.toNNReal) ∂P) volume 0 (t : ℝ) ∧
    Integrable (fun ω ↦ ∫ u in (0 : ℝ)..(t : ℝ), G u (jumpProcess ω u.toNNReal)) P ∧
    (∫ u in (0 : ℝ)..(t : ℝ), ∫ ω, G u (jumpProcess ω u.toNNReal) ∂P) =
      ∫ ω, (∫ u in (0 : ℝ)..(t : ℝ), G u (jumpProcess ω u.toNNReal)) ∂P := by
  let F : ℝ → (ℕ → (Fin N → ℕ) × ℝ≥0∞) → ℝ := fun u ω ↦ G u (jumpProcess ω u.toNNReal)
  have hmeas_F : Measurable (Function.uncurry F) :=
    (measurable_prod_countable_snd hGm).comp (measurable_fst.prodMk
      (measurable_uncurry_jumpProcess.comp
        ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)))
  have hprod : Integrable (Function.uncurry F) ((volume.restrict (Set.uIoc (0 : ℝ) (t : ℝ))).prod P)
    := by
    rw [Set.uIoc_of_le t.coe_nonneg, integrable_prod_iff hmeas_F.aestronglyMeasurable]
    have hae_int : ∀ u ∈ Set.Ioc (0 : ℝ) (t : ℝ), Integrable (F u) P := fun u hu ↦
      Integrable.mono' ((hintV u.toNNReal).const_mul K)
        ((measurable_of_countable (G u)).comp
          (measurable_jumpProcess u.toNNReal)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦
          (Real.norm_eq_abs _).trans_le (hGb u ⟨hu.1.le, hu.2⟩ _))
    refine ⟨(ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hae_int), ?_⟩
    have hnorm_le : ∀ u ∈ Set.Ioc (0 : ℝ) (t : ℝ),
        ‖∫ ω, ‖F u ω‖ ∂P‖ ≤ K * (Real.exp (c * (t : ℝ)) * popLyapunov m x₀) := fun u hu ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have h1 : ∫ ω, ‖F u ω‖ ∂P ≤ ∫ ω, K * popLyapunov m (jumpProcess ω u.toNNReal) ∂P :=
        integral_mono (hae_int u hu).norm ((hintV u.toNNReal).const_mul K) fun ω ↦
          (Real.norm_eq_abs _).trans_le (hGb u ⟨hu.1.le, hu.2⟩ _)
      rw [integral_const_mul] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ((hmom u.toNNReal).trans ?_) hK)
      have hu_le : (u.toNNReal : ℝ) ≤ (t : ℝ) := by rw [Real.coe_toNNReal u hu.1.le]; exact hu.2
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu_le hc))
        (popLyapunov_nonneg _ _)
    refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      hmeas_F.norm.aestronglyMeasurable.integral_prod_right'
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hnorm_le))
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mpr
      (by simpa only [IntegrableOn, Set.uIoc_of_le t.coe_nonneg, Function.uncurry]
        using hprod.integral_prod_left), ?_,
    intervalIntegral_integral_swap hprod⟩
  simpa only [Set.uIoc_of_le t.coe_nonneg, Function.uncurry,
    ← intervalIntegral.integral_of_le t.coe_nonneg] using hprod.integral_prod_right

theorem abs_integral_srnLaw_sub_stopped_of_bound (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U)
    (M₀ Me : ℕ) (hM₀ : 1 ≤ M₀) (Kg Ke : ℝ) (hKg : 0 ≤ Kg) (hKe : 0 ≤ Ke) (T : ℝ≥0)
    (x₀ : Fin N → ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ η ∈ U, ∀ {B : ℝ}, 0 < B → ∀ {t : ℝ≥0}, t ≤ T →
      ∀ (g gStop : (Fin N → ℕ) → ℝ),
        (∀ y, |g y| ≤ Kg * popLyapunov M₀ y) →
        (∀ y ∈ stoppedDomain B, |g y - gStop y| ≤ Ke / Real.sqrt B * popLyapunov Me y) →
        (∀ y ∉ stoppedDomain B, gStop y = 0) →
        |∫ ω, g (jumpProcess ω t) ∂net.srnLaw η x₀ -
          ∫ ω, gStop (jumpProcess ω t)
            ∂jumpChainLaw net.srnJumpMap (stoppedJumpRate (stoppedDomain B) (net.srnRate η)) x₀| ≤
          C / Real.sqrt B := by
  have hnn := ((satisfiesPropensityDynkinOn_def net U).mp hdyn).1
  obtain ⟨cV, hcV, hdriftV⟩ := net.srnGenerator_popLyapunov_le_of_dynkinOn hdyn 1
  obtain ⟨cW, hcW, hdriftW⟩ := net.srnGenerator_popLyapunov_le_of_dynkinOn hdyn (2 * M₀)
  obtain ⟨cE, hcE, hmomE⟩ := net.integral_popLyapunov_stopped_le_of_dynkinOn hdyn Me
  let C₁ : ℝ := Kg ^ 2 * Real.exp (cW * (T : ℝ)) * popLyapunov (2 * M₀) x₀ +
    Real.exp (cV * (T : ℝ)) * popLyapunov 1 x₀
  let C₂ : ℝ := Ke * (Real.exp (cE * (T : ℝ)) * popLyapunov Me x₀)
  have hC₁ : 0 ≤ C₁ := add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    (popLyapunov_nonneg _ _)) (mul_nonneg (Real.exp_pos _).le (popLyapunov_nonneg _ _))
  have hC₂ : 0 ≤ C₂ := mul_nonneg hKe (mul_nonneg (Real.exp_pos _).le (popLyapunov_nonneg _ _))
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun η hη {B} hB {t} ht g gStop hg herr hout ↦ ?_⟩
  classical
  let P_stop := jumpChainLaw net.srnJumpMap (stoppedJumpRate (stoppedDomain B) (net.srnRate η)) x₀
  let gMid : (Fin N → ℕ) → ℝ := fun y ↦ if y ∈ stoppedDomain B then g y else 0
  have hMid_le (y : Fin N → ℕ) : |gMid y| ≤ Kg * popLyapunov M₀ y := by
    by_cases hy : y ∈ stoppedDomain B
    · simp only [gMid, hy, ↓reduceIte]; exact hg y
    · simp only [gMid, hy, ↓reduceIte, abs_zero]; exact mul_nonneg hKg (popLyapunov_nonneg _ _)
  have h1 : |∫ ω, g (jumpProcess ω t) ∂net.srnLaw η x₀ -
      ∫ ω, gMid (jumpProcess ω t) ∂P_stop| ≤ C₁ / Real.sqrt B := by
    rw [srnLaw_def]
    dsimp only [P_stop]
    rw [stoppedDomain_def]
    have hbd := abs_integral_jumpProcess_sub_stoppedJumpRate_le_of_eqOn
      (Δ := net.srnJumpMap) (Δ' := net.srnJumpMap) (Φ := net.srnRate η)
      (fun k x ↦ by rw [srnRate_apply]; exact hnn k x η hη)
      (popLyapunov_nonneg 1) (finite_sublevel_popLyapunov le_rfl) hcV
      (fun x ↦ by rw [← srnGenerator_def]; exact hdriftV η hη x)
      (popLyapunov_nonneg (2 * M₀)) (finite_sublevel_popLyapunov (by omega)) hcW
      (fun x ↦ by rw [← srnGenerator_def]; exact hdriftW η hη x) hB (fun _ _ _ ↦ rfl)
      (sq_nonneg Kg)
      (fun x hx ↦
        (ite_eq_left_iff.mpr fun hnot ↦ absurd ((mem_stoppedDomain_iff).mpr hx) hnot).symm)
      (sq_le_mul_popLyapunov hg) (sq_le_mul_popLyapunov hMid_le) t x₀
    have htR : (t : ℝ) ≤ (T : ℝ) := ht
    exact hbd.trans (div_le_div_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htR hcW)) (sq_nonneg _))
        (popLyapunov_nonneg _ _))
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htR hcV))
        (popLyapunov_nonneg _ _))) (Real.sqrt_nonneg B))
  have hdiff_pt (y : Fin N → ℕ) : |gMid y - gStop y| ≤ Ke / Real.sqrt B * popLyapunov Me y := by
    by_cases hy : y ∈ stoppedDomain B
    · simp only [gMid, hy, ↓reduceIte]; exact herr y hy
    · simp only [gMid, hy, ↓reduceIte, hout y hy, sub_self, abs_zero]
      exact mul_nonneg (div_nonneg hKe (Real.sqrt_nonneg B)) (popLyapunov_nonneg _ _)
  have hintV₀ := net.integrable_popLyapunov_stopped_of_dynkinOn hdyn hη B M₀ t x₀
  have hintVE := net.integrable_popLyapunov_stopped_of_dynkinOn hdyn hη B Me t x₀
  have hintMid : Integrable (fun ω ↦ gMid (jumpProcess ω t)) P_stop :=
    Integrable.mono' (hintV₀.const_mul Kg)
      ((measurable_of_countable gMid).comp (measurable_jumpProcess t)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hMid_le _))
  have hintStop : Integrable (fun ω ↦ gStop (jumpProcess ω t)) P_stop :=
    Integrable.mono' ((hintV₀.const_mul Kg).add (hintVE.const_mul (Ke / Real.sqrt B)))
      ((measurable_of_countable gStop).comp (measurable_jumpProcess t)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        have htri : |gStop (jumpProcess ω t)| ≤ |gMid (jumpProcess ω t)| +
            |gMid (jumpProcess ω t) - gStop (jumpProcess ω t)| := by
          linarith [abs_sub_abs_le_abs_sub (gStop (jumpProcess ω t)) (gMid (jumpProcess ω t)),
            abs_sub_comm (gStop (jumpProcess ω t)) (gMid (jumpProcess ω t))]
        exact htri.trans (add_le_add (hMid_le _) (hdiff_pt _)))
  have h2 : |∫ ω, gMid (jumpProcess ω t) ∂P_stop - ∫ ω, gStop (jumpProcess ω t) ∂P_stop| ≤
      C₂ / Real.sqrt B := by
    rw [← integral_sub hintMid hintStop]
    calc |∫ ω, (gMid (jumpProcess ω t) - gStop (jumpProcess ω t)) ∂P_stop|
        ≤ ∫ ω, |gMid (jumpProcess ω t) - gStop (jumpProcess ω t)| ∂P_stop :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ω, (Ke / Real.sqrt B) * popLyapunov Me (jumpProcess ω t) ∂P_stop :=
          integral_mono (hintMid.sub hintStop).abs (hintVE.const_mul _) fun _ ↦ hdiff_pt _
      _ = (Ke / Real.sqrt B) * ∫ ω, popLyapunov Me (jumpProcess ω t) ∂P_stop :=
          integral_const_mul _ _
      _ ≤ (Ke / Real.sqrt B) * (Real.exp (cE * (T : ℝ)) * popLyapunov Me x₀) := by
          refine mul_le_mul_of_nonneg_left ((hmomE η hη B t x₀).trans ?_)
            (div_nonneg hKe (Real.sqrt_nonneg B))
          exact mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (show (t : ℝ) ≤ (T : ℝ) from ht) hcE))
            (popLyapunov_nonneg _ _)
      _ = C₂ / Real.sqrt B := by dsimp [C₂]; ring
  calc |∫ ω, g (jumpProcess ω t) ∂net.srnLaw η x₀ - ∫ ω, gStop (jumpProcess ω t) ∂P_stop|
      ≤ |∫ ω, g (jumpProcess ω t) ∂net.srnLaw η x₀ - ∫ ω, gMid (jumpProcess ω t) ∂P_stop| +
        |∫ ω, gMid (jumpProcess ω t) ∂P_stop - ∫ ω, gStop (jumpProcess ω t) ∂P_stop| :=
        abs_sub_le _ _ _
    _ ≤ C₁ / Real.sqrt B + C₂ / Real.sqrt B := add_le_add h1 h2
    _ = (C₁ + C₂) / Real.sqrt B := (add_div C₁ C₂ _).symm

end ReactionNetwork

end UniformBounds

/-! ### 3. Truncated First-Order Semigroup Derivatives (`stoppedFirstDeriv`) -/

namespace ReactionNetwork

variable {N M d : ℕ}

/-- Finite-state truncated first-order coordinate derivative at sublevel cutoff `B`. -/
def stoppedFirstDeriv (net : ReactionNetwork N M d) (B : ℝ) (j : Fin d) (η : Fin d → ℝ)
    (x₀ : Fin N → ℕ) (f : (Fin N → ℕ) → ℝ) (t : ℝ≥0) : ℝ :=
  let _ := Classical.dec (x₀ ∈ net.stoppedDomainPlus B)
  if hx₀ : x₀ ∈ net.stoppedDomainPlus B then
    let Q := jumpOpMatrix (net.stoppedSrnJumpMapSub B) (net.stoppedSrnRateSub B η)
    ∫ u in (0 : ℝ)..(t : ℝ), ∑ y : ↥(net.stoppedDomainPlus B),
      NormedSpace.exp (u • Q) ⟨x₀, hx₀⟩ y *
        ∑ k : Fin M,
          let _ := Classical.dec (y.1 ∈ stoppedDomain B)
          (if y.1 ∈ stoppedDomain B then partialDeriv j (net.propensity k y.1) η else 0) *
          ((NormedSpace.exp (((t : ℝ) - u) • Q) *ᵥ (f ∘ Subtype.val))
              (net.stoppedSrnJumpMapSub B k y) -
            (NormedSpace.exp (((t : ℝ) - u) • Q) *ᵥ (f ∘ Subtype.val)) y)
  else 0

theorem stoppedFirstDeriv_def (net : ReactionNetwork N M d) (B : ℝ) (j : Fin d) (η : Fin d → ℝ)
    (x₀ : Fin N → ℕ) (f : (Fin N → ℕ) → ℝ) (t : ℝ≥0) :
    net.stoppedFirstDeriv B j η x₀ f t =
      let _ := Classical.dec (x₀ ∈ net.stoppedDomainPlus B)
      if hx₀ : x₀ ∈ net.stoppedDomainPlus B then
        let Q := jumpOpMatrix (net.stoppedSrnJumpMapSub B) (net.stoppedSrnRateSub B η)
        ∫ u in (0 : ℝ)..(t : ℝ), ∑ y : ↥(net.stoppedDomainPlus B),
          NormedSpace.exp (u • Q) ⟨x₀, hx₀⟩ y *
            ∑ k : Fin M,
              let _ := Classical.dec (y.1 ∈ stoppedDomain B)
              (if y.1 ∈ stoppedDomain B then partialDeriv j (net.propensity k y.1) η else 0) *
              ((NormedSpace.exp (((t : ℝ) - u) • Q) *ᵥ (f ∘ Subtype.val))
                  (net.stoppedSrnJumpMapSub B k y) -
                (NormedSpace.exp (((t : ℝ) - u) • Q) *ᵥ (f ∘ Subtype.val)) y)
      else 0 := by rfl

theorem stoppedFirstDeriv_of_mem (net : ReactionNetwork N M d) {B : ℝ} (j : Fin d)
    (η : Fin d → ℝ) {x₀ : Fin N → ℕ} (hx₀ : x₀ ∈ net.stoppedDomainPlus B)
    (f : (Fin N → ℕ) → ℝ) (t : ℝ≥0) :
    net.stoppedFirstDeriv B j η x₀ f t =
      let Q := jumpOpMatrix (net.stoppedSrnJumpMapSub B) (net.stoppedSrnRateSub B η)
      ∫ u in (0 : ℝ)..(t : ℝ), ∑ y : ↥(net.stoppedDomainPlus B),
        NormedSpace.exp (u • Q) ⟨x₀, hx₀⟩ y *
          ∑ k : Fin M,
            let _ := Classical.dec (y.1 ∈ stoppedDomain B)
            (if y.1 ∈ stoppedDomain B then partialDeriv j (net.propensity k y.1) η else 0) *
            ((NormedSpace.exp (((t : ℝ) - u) • Q) *ᵥ (f ∘ Subtype.val))
                (net.stoppedSrnJumpMapSub B k y) -
              (NormedSpace.exp (((t : ℝ) - u) • Q) *ᵥ (f ∘ Subtype.val)) y) := by
  classical
  rw [stoppedFirstDeriv_def, dite_eq_left hx₀]

theorem stoppedFirstDeriv_of_notMem (net : ReactionNetwork N M d) {B : ℝ} (j : Fin d)
    (η : Fin d → ℝ) {x₀ : Fin N → ℕ} (hx₀ : x₀ ∉ net.stoppedDomainPlus B)
    (f : (Fin N → ℕ) → ℝ) (t : ℝ≥0) :
    net.stoppedFirstDeriv B j η x₀ f t = 0 := by
  classical
  rw [stoppedFirstDeriv_def net, dite_eq_right hx₀]

theorem hasDerivAt_stoppedExpectedOutput_coord (net : ReactionNetwork N M d) {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) (hnn : ∀ k x, ∀ ξ ∈ U, 0 ≤ net.propensity k x ξ)
    (hreg : ∀ k : Fin M, ∀ x : Fin N → ℕ, ContDiffOn ℝ 1 (net.propensity k x) U)
    (B : ℝ) (j : Fin d) {η : Fin d → ℝ} (hη : η ∈ U) {x₀ : Fin N → ℕ}
    (hx₀ : x₀ ∈ net.stoppedDomainPlus B) (f : (Fin N → ℕ) → ℝ) (t : ℝ≥0) :
    HasDerivAt (fun s : ℝ ↦ net.stoppedExpectedOutput B (η + s • Pi.single j (1 : ℝ)) x₀ f t)
      (net.stoppedFirstDeriv B j η x₀ f t) 0 := by
  classical
  have hcont_line : Continuous (fun s : ℝ ↦ η + s • Pi.single j (1 : ℝ)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hnhd : ∀ᶠ s : ℝ in 𝓝 0, η + s • Pi.single j (1 : ℝ) ∈ U :=
    hcont_line.continuousAt.eventually (by simpa using hU.mem_nhds hη)
  have hev : (fun s : ℝ ↦ net.stoppedExpectedOutput B (η + s • Pi.single j (1 : ℝ)) x₀ f t) =ᶠ[𝓝 0]
      fun s : ℝ ↦ (NormedSpace.exp ((t : ℝ) • jumpOpMatrix (net.stoppedSrnJumpMapSub B)
        (net.stoppedSrnRateSub B (η + s • Pi.single j (1 : ℝ)))) *ᵥ (f ∘ Subtype.val)) ⟨x₀, hx₀⟩ :=
    hnhd.mono fun s hs ↦
      net.stoppedExpectedOutput_eq_exp_smul_mulVec B (fun k x ↦ hnn k x _ hs) hx₀ f t
  have hrate (k : Fin M) (y : ↥(net.stoppedDomainPlus B)) :
      HasDerivAt (fun s : ℝ ↦ net.stoppedSrnRateSub B (η + s • Pi.single j (1 : ℝ)) k y)
        (if y.1 ∈ stoppedDomain B then partialDeriv j (net.propensity k y.1) η else 0) 0 := by
    by_cases hy : y.1 ∈ stoppedDomain B
    · simp only [hy, ↓reduceIte]
      have heq : (fun s : ℝ ↦ net.stoppedSrnRateSub B (η + s • Pi.single j (1 : ℝ)) k y) =
          fun s : ℝ ↦ net.propensity k y.1 (η + s • Pi.single j (1 : ℝ)) :=
        funext fun s ↦ net.stoppedSrnRateSub_of_mem (η + s • Pi.single j (1 : ℝ)) k hy
      rw [heq, partialDeriv_eq_fderiv_of_contDiffOn hU (hreg k y.1) hη j]
      exact hasDerivAt_partialDeriv_coord hU (hreg k y.1) hη j
    · simp only [hy, ↓reduceIte]
      have heq : (fun s : ℝ ↦ net.stoppedSrnRateSub B (η + s • Pi.single j (1 : ℝ)) k y) =
          fun _ ↦ 0 :=
        funext fun s ↦ net.stoppedSrnRateSub_of_notMem (η + s • Pi.single j (1 : ℝ)) k hy
      rw [heq]; exact hasDerivAt_const 0 (0 : ℝ)
  have hd := hasDerivAt_exp_smul_jumpOp (net.stoppedSrnJumpMapSub B)
    (Φ := fun k y s ↦ net.stoppedSrnRateSub B (η + s • Pi.single j (1 : ℝ)) k y) hrate (t : ℝ)
    (f ∘ Subtype.val) ⟨x₀, hx₀⟩
  rw [net.stoppedFirstDeriv_of_mem j η hx₀ f t]
  have hQ0 : (fun k (z : ↥(net.stoppedDomainPlus B)) ↦
      net.stoppedSrnRateSub B (η + (0 : ℝ) • Pi.single j (1 : ℝ)) k z) =
      net.stoppedSrnRateSub B η := by ext k z; simp
  simp only [hQ0] at hd
  exact hd.congr_of_eventuallyEq hev

/-- Truncated first-order integrand on `stoppedDomain B`. -/
def stoppedFirstIntegrand (net : ReactionNetwork N M d) (B : ℝ) (j : Fin d)
    (η : Fin d → ℝ) (f : (Fin N → ℕ) → ℝ) (r : ℝ≥0) (y : Fin N → ℕ) : ℝ :=
  let _ := Classical.dec (y ∈ stoppedDomain B)
  if y ∈ stoppedDomain B then
    ∑ k : Fin M, partialDeriv j (net.propensity k y) η *
      stateDiff (net.stoich k) (fun z ↦ net.stoppedExpectedOutput B η z f r) y
  else 0

theorem stoppedFirstDeriv_eq_integral (net : ReactionNetwork N M d) {U : Set (Fin d → ℝ)}
    (hnn : ∀ k x, ∀ ξ ∈ U, 0 ≤ net.propensity k x ξ) {B : ℝ} (j : Fin d)
    {η : Fin d → ℝ} (hη : η ∈ U) {x₀ : Fin N → ℕ} (hx₀ : x₀ ∈ net.stoppedDomainPlus B)
    (f : (Fin N → ℕ) → ℝ) (t : ℝ≥0) :
    net.stoppedFirstDeriv B j η x₀ f t =
      ∫ u in (0 : ℝ)..(t : ℝ), ∫ ω,
        stoppedFirstIntegrand net B j η f ((t : ℝ) - u).toNNReal (jumpProcess ω u.toNNReal)
        ∂jumpChainLaw net.srnJumpMap (stoppedJumpRate (stoppedDomain B) (net.srnRate η)) x₀ := by
  classical
  rw [net.stoppedFirstDeriv_of_mem j η hx₀ f t]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le t.coe_nonneg] at hu
  let r : ℝ≥0 := ((t : ℝ) - u).toNNReal
  have hr : (r : ℝ) = (t : ℝ) - u := Real.coe_toNNReal _ (sub_nonneg.mpr hu.2)
  let g := stoppedFirstIntegrand net B j η f r
  rw [← stoppedExpectedOutput_def, net.stoppedExpectedOutput_eq_exp_smul_mulVec B
    (fun k x ↦ hnn k x η hη) hx₀ g u.toNNReal, Real.coe_toNNReal u hu.1]
  simp only [Matrix.mulVec, dotProduct, Function.comp_apply]
  refine Finset.sum_congr rfl fun y _ ↦ congrArg _ ?_
  by_cases hy : y.1 ∈ stoppedDomain B
  · simp only [g, stoppedFirstIntegrand, hy, ↓reduceIte]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg _ ?_
    rw [← hr, stateDiff_apply, ← srnJumpMap_apply, net.stoppedSrnJumpMapSub_of_mem k hy,
      net.stoppedExpectedOutput_eq_exp_smul_mulVec B (fun k x ↦ hnn k x η hη)
        (net.srnJumpMap_mem_stoppedDomainPlus k hy) f r,
      net.stoppedExpectedOutput_eq_exp_smul_mulVec B (fun k x ↦ hnn k x η hη) y.2 f r]
    simp only [Matrix.mulVec, dotProduct, Function.comp_apply]
  · simp [g, stoppedFirstIntegrand, hy]

theorem continuousOn_stoppedFirstDeriv (net : ReactionNetwork N M d) {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) (hreg : ∀ k : Fin M, ∀ x : Fin N → ℕ, ContDiffOn ℝ 1 (net.propensity k x) U)
    {B : ℝ} (j : Fin d) {x₀ : Fin N → ℕ} (hx₀ : x₀ ∈ net.stoppedDomainPlus B)
    (f : (Fin N → ℕ) → ℝ) :
    ContinuousOn (fun p : (Fin d → ℝ) × ℝ ↦ net.stoppedFirstDeriv B j p.1 x₀ f p.2.toNNReal)
      (U ×ˢ Set.Ici (0 : ℝ)) := by
  classical
  let Q : (Fin d → ℝ) → Matrix ↥(net.stoppedDomainPlus B) ↥(net.stoppedDomainPlus B) ℝ :=
    fun η ↦ jumpOpMatrix (net.stoppedSrnJumpMapSub B) (net.stoppedSrnRateSub B η)
  let H : ((Fin d → ℝ) × ℝ) → ℝ → ℝ := fun p v ↦
    ∑ y : ↥(net.stoppedDomainPlus B), NormedSpace.exp ((p.2 * v) • Q p.1) ⟨x₀, hx₀⟩ y *
      ∑ k : Fin M,
        (if y.1 ∈ stoppedDomain B then partialDeriv j (net.propensity k y.1) p.1 else 0) *
        ((NormedSpace.exp ((p.2 - p.2 * v) • Q p.1) *ᵥ (f ∘ Subtype.val))
            (net.stoppedSrnJumpMapSub B k y) -
          (NormedSpace.exp ((p.2 - p.2 * v) • Q p.1) *ᵥ (f ∘ Subtype.val)) y)
  have hH_cont : ContinuousOn H.uncurry ((U ×ˢ Set.univ) ×ˢ [[(0 : ℝ), 1]]) := by
    let s := (U ×ˢ (Set.univ : Set ℝ)) ×ˢ [[(0 : ℝ), 1]]
    have hE1 := net.continuousOn_exp_smul_stoppedQ hreg B (s := s)
      (continuous_fst.comp continuous_fst).continuousOn (fun _ hq ↦ hq.1.1)
      ((continuous_snd.comp continuous_fst).mul continuous_snd).continuousOn
    have hE2 := net.continuousOn_exp_smul_stoppedQ hreg B (s := s)
      (continuous_fst.comp continuous_fst).continuousOn (fun _ hq ↦ hq.1.1)
      ((continuous_snd.comp continuous_fst).sub
        ((continuous_snd.comp continuous_fst).mul continuous_snd)).continuousOn
    refine continuousOn_finsetSum _ fun y _ ↦ ContinuousOn.mul
      (fun q hq ↦ continuousWithinAt_pi.mp (continuousWithinAt_pi.mp (hE1 q hq) ⟨x₀, hx₀⟩) y)
      (continuousOn_finsetSum _ fun k _ ↦ ContinuousOn.mul ?_ ?_)
    · by_cases hy : y.1 ∈ stoppedDomain B
      · simp only [hy, ↓reduceIte]
        exact (continuousOn_partialDeriv_of_contDiffOn hU (hreg k y.1) j).comp
          (continuous_fst.comp continuous_fst).continuousOn fun _ hq ↦ hq.1.1
      · simp only [hy, ↓reduceIte]; exact continuousOn_const
    · have hmv (z : ↥(net.stoppedDomainPlus B)) : ContinuousOn (fun q : ((Fin d → ℝ) × ℝ) × ℝ ↦
          (NormedSpace.exp ((q.1.2 - q.1.2 * q.2) • Q q.1.1) *ᵥ (f ∘ Subtype.val)) z) s := by
        simp only [Matrix.mulVec, dotProduct, Function.comp_apply]
        exact continuousOn_finsetSum _ fun w _ ↦ ContinuousOn.mul
          (fun q hq ↦ continuousWithinAt_pi.mp (continuousWithinAt_pi.mp (hE2 q hq) z) w)
          continuousOn_const
      exact (hmv _).sub (hmv _)
  have hprod_cont : ContinuousOn (fun p : (Fin d → ℝ) × ℝ ↦ p.2 * ∫ v in (0 : ℝ)..1, H p v)
      (U ×ˢ Set.univ) :=
    continuousOn_snd.mul (contDiffOn_zero.mp
      ((contDiffOn_zero.mpr hH_cont).parametric_intervalIntegral (hU.prod isOpen_univ)))
  refine (hprod_cont.mono (Set.prod_mono Subset.rfl (Set.subset_univ _))).congr fun p hp ↦ ?_
  rw [net.stoppedFirstDeriv_of_mem j p.1 hx₀ f p.2.toNNReal, Real.coe_toNNReal p.2 hp.2]
  simpa [H, Q, smul_eq_mul] using (intervalIntegral.smul_integral_comp_mul_left
    (fun u ↦ ∑ y : ↥(net.stoppedDomainPlus B), NormedSpace.exp (u • Q p.1) ⟨x₀, hx₀⟩ y *
      ∑ k : Fin M,
        (if y.1 ∈ stoppedDomain B then partialDeriv j (net.propensity k y.1) p.1 else 0) *
        ((NormedSpace.exp ((p.2 - u) • Q p.1) *ᵥ (f ∘ Subtype.val))
            (net.stoppedSrnJumpMapSub B k y) -
          (NormedSpace.exp ((p.2 - u) • Q p.1) *ᵥ (f ∘ Subtype.val)) y))
    p.2 (a := (0 : ℝ)) (b := 1)).symm

private lemma stoppedFirstIntegrand_bound (net : ReactionNetwork N M d) {U : Set (Fin d → ℝ)}
    (hdyn : net.SatisfiesPropensityDynkinOn U) {j : Fin d}
    (hpoly : ∀ k : Fin M, ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ), ∀ x : Fin N → ℕ, ∀ ξ ∈ U,
      |partialDeriv j (net.propensity k x) ξ| ≤ C * (1 + (stateNorm x : ℝ) ^ r))
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) :
    ∃ K ≥ (0 : ℝ), ∃ c ≥ (0 : ℝ), ∃ M₀ : ℕ, 1 ≤ M₀ ∧
      (∀ η ∈ U, ∀ (r : ℝ≥0) (y : Fin N → ℕ),
        |∑ k : Fin M, partialDeriv j (net.propensity k y) η *
            stateDiff (net.stoich k) (fun z ↦ net.expectedOutput η z f r) y| ≤
          K * Real.exp (c * (r : ℝ)) * popLyapunov M₀ y) ∧
      (∀ (B : ℝ) (η : Fin d → ℝ), η ∈ U → ∀ (r : ℝ≥0) (y : Fin N → ℕ),
        |stoppedFirstIntegrand net B j η f r y| ≤
          K * Real.exp (c * (r : ℝ)) * popLyapunov M₀ y) := by
  classical
  obtain ⟨K₁, hK₁, m₁, hbd₁⟩ := exists_uniform_nat_pow_bound hpoly
  obtain ⟨K₂, hK₂, c₂, hc₂, m₂, hbd₂⟩ := net.abs_expectedOutput_le_of_polyGrowth hdyn hf
  obtain ⟨K₃, hK₃, c₃, hc₃, m₃, hbd₃⟩ := net.abs_stoppedExpectedOutput_le_of_polyGrowth hdyn hf
  let Kψ := max K₂ K₃; let cψ := max c₂ c₃; let mψ := max m₂ m₃
  let K := (M : ℝ) * K₁ * (Kψ * ((1 + (net.maxStoichNorm : ℝ)) ^ mψ + 1))
  have hKψ : 0 ≤ Kψ := hK₂.trans (le_max_left _ _)
  have hcψ : 0 ≤ cψ := hc₂.trans (le_max_left _ _)
  have hstep {ψ : (Fin N → ℕ) → ℝ} {r : ℝ≥0} {η : Fin d → ℝ} (hη : η ∈ U)
      (hψ : ∀ z, |ψ z| ≤ Kψ * Real.exp (cψ * (r : ℝ)) * popLyapunov mψ z) (y : Fin N → ℕ) :
      |∑ k : Fin M, partialDeriv j (net.propensity k y) η * stateDiff (net.stoich k) ψ y| ≤
        K * Real.exp (cψ * (r : ℝ)) * popLyapunov (max (m₁ + mψ) 1) y := by
    have h1 := net.abs_sum_mul_stateDiff_le hK₁ (mul_nonneg hKψ (Real.exp_pos _).le)
      (fun k z ↦ hbd₁ k z η hη) hψ y
    refine h1.trans ?_
    have hm := popLyapunov_mono_degree (le_max_left (m₁ + mψ) 1) y
    have hrew : (M : ℝ) * K₁ * (Kψ * Real.exp (cψ * (r : ℝ)) *
        ((1 + (net.maxStoichNorm : ℝ)) ^ mψ + 1)) = K * Real.exp (cψ * (r : ℝ)) := by
      dsimp [K]; ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hm (by positivity)
  refine ⟨K, by positivity, cψ, hcψ, max (m₁ + mψ) 1, le_max_right _ _, ?_, ?_⟩
  · intro η hη r y
    refine hstep hη (fun z ↦ (hbd₂ η hη r z).trans ?_) y
    exact mul_le_mul (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_left _ _) r.coe_nonneg)) (Real.exp_pos _).le hKψ)
      (popLyapunov_mono_degree (le_max_left _ _) z) (popLyapunov_nonneg _ _) (by positivity)
  · intro B η hη r y
    by_cases hy : y ∈ stoppedDomain B
    · simp only [stoppedFirstIntegrand, hy, ↓reduceIte]
      refine hstep hη (fun z ↦ (hbd₃ η hη B r z).trans ?_) y
      exact mul_le_mul (mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (le_max_right _ _) r.coe_nonneg)) (Real.exp_pos _).le hKψ)
        (popLyapunov_mono_degree (le_max_right _ _) z) (popLyapunov_nonneg _ _) (by positivity)
    · simp only [stoppedFirstIntegrand, hy, ↓reduceIte, abs_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (popLyapunov_nonneg _ _)

theorem abs_stoppedFirstDeriv_le_of_polyGrowth (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U) {j : Fin d}
    (hpoly : ∀ k : Fin M, ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ), ∀ x : Fin N → ℕ, ∀ ξ ∈ U,
      |partialDeriv j (net.propensity k x) ξ| ≤ C * (1 + (stateNorm x : ℝ) ^ r))
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) :
    ∃ K ≥ (0 : ℝ), ∃ c ≥ (0 : ℝ), ∃ M₀ : ℕ, ∀ (B : ℝ), ∀ η ∈ U, ∀ (t : ℝ≥0) (x₀ : Fin N → ℕ),
      |net.stoppedFirstDeriv B j η x₀ f t| ≤ K * Real.exp (c * (t : ℝ)) * popLyapunov M₀ x₀ := by
  obtain ⟨K₁, hK₁, c₁, hc₁, M₀, _, _, hbd_stop⟩ := net.stoppedFirstIntegrand_bound hdyn hpoly hf
  obtain ⟨c₂, hc₂, hmom⟩ := net.integral_popLyapunov_stopped_le_of_dynkinOn hdyn M₀
  have hnn := ((satisfiesPropensityDynkinOn_def net U).mp hdyn).1
  let c := max c₁ c₂
  refine ⟨K₁, hK₁, c + 1, by linarith [hc₁.trans (le_max_left c₁ c₂)], M₀, fun B η hη t x₀ ↦ ?_⟩
  classical
  by_cases hx₀ : x₀ ∈ net.stoppedDomainPlus B
  · rw [net.stoppedFirstDeriv_eq_integral hnn j hη hx₀ f t]
    let P_stop := jumpChainLaw net.srnJumpMap (stoppedJumpRate (stoppedDomain B) (net.srnRate η)) x₀
    have hnorm_le : ∀ u ∈ Set.uIoc (0 : ℝ) (t : ℝ),
        ‖∫ ω, stoppedFirstIntegrand net B j η f ((t : ℝ) - u).toNNReal (jumpProcess ω u.toNNReal)
            ∂P_stop‖ ≤ K₁ * Real.exp (c * (t : ℝ)) * popLyapunov M₀ x₀ := fun u hu ↦ by
      rw [Set.uIoc_of_le t.coe_nonneg] at hu
      rw [Real.norm_eq_abs]
      have hintV := net.integrable_popLyapunov_stopped_of_dynkinOn hdyn hη B M₀ u.toNNReal x₀
      have hintg : Integrable (fun ω ↦
          stoppedFirstIntegrand net B j η f ((t : ℝ) - u).toNNReal (jumpProcess ω u.toNNReal))
          P_stop :=
        Integrable.mono' (hintV.const_mul (K₁ * Real.exp (c₁ * (((t : ℝ) - u).toNNReal : ℝ))))
          ((measurable_of_countable (stoppedFirstIntegrand net B j η f ((t : ℝ) - u).toNNReal)).comp
            (measurable_jumpProcess u.toNNReal)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hbd_stop B η hη _ _))
      have he1 : Real.exp (c₁ * (((t : ℝ) - u).toNNReal : ℝ)) ≤ Real.exp (c * ((t : ℝ) - u)) := by
        rw [Real.coe_toNNReal _ (sub_nonneg.mpr hu.2)]
        exact Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hu.2))
      have he2 : Real.exp (c₂ * (u.toNNReal : ℝ)) ≤ Real.exp (c * u) := by
        rw [Real.coe_toNNReal _ hu.1.le]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) hu.1.le)
      calc |∫ ω, stoppedFirstIntegrand net B j η f ((t : ℝ) - u).toNNReal (jumpProcess ω u.toNNReal)
              ∂P_stop|
          ≤ ∫ ω, (K₁ * Real.exp (c₁ * (((t : ℝ) - u).toNNReal : ℝ))) *
              popLyapunov M₀ (jumpProcess ω u.toNNReal) ∂P_stop :=
            abs_integral_le_integral_abs.trans (integral_mono hintg.abs (hintV.const_mul _) fun ω ↦
              (hbd_stop B η hη _ _).trans_eq (by rw [mul_assoc]))
        _ = K₁ * Real.exp (c₁ * (((t : ℝ) - u).toNNReal : ℝ)) *
              ∫ ω, popLyapunov M₀ (jumpProcess ω u.toNNReal) ∂P_stop := integral_const_mul _ _
        _ ≤ K₁ * Real.exp (c * ((t : ℝ) - u)) * (Real.exp (c * u) * popLyapunov M₀ x₀) :=
            mul_le_mul (mul_le_mul_of_nonneg_left he1 hK₁)
              ((hmom η hη B u.toNNReal x₀).trans
                (mul_le_mul_of_nonneg_right he2 (popLyapunov_nonneg _ _)))
              (integral_nonneg fun _ ↦ popLyapunov_nonneg _ _) (by positivity)
        _ = K₁ * Real.exp (c * (t : ℝ)) * popLyapunov M₀ x₀ := by
            rw [mul_assoc, mul_assoc, ← mul_assoc (Real.exp (c * ((t : ℝ) - u))), ← Real.exp_add]
            congr 2; rw [show c * ((t : ℝ) - u) + c * u = c * (t : ℝ) by ring]
    have hbi := intervalIntegral.norm_integral_le_of_norm_le_const hnorm_le
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg t.coe_nonneg] at hbi
    refine hbi.trans ?_
    have ht_exp : (t : ℝ) ≤ Real.exp (t : ℝ) := by linarith [Real.add_one_le_exp (t : ℝ)]
    have hnn0 : 0 ≤ K₁ * Real.exp (c * (t : ℝ)) * popLyapunov M₀ x₀ :=
      mul_nonneg (mul_nonneg hK₁ (Real.exp_pos _).le) (popLyapunov_nonneg _ _)
    calc K₁ * Real.exp (c * (t : ℝ)) * popLyapunov M₀ x₀ * (t : ℝ)
        ≤ K₁ * Real.exp (c * (t : ℝ)) * popLyapunov M₀ x₀ * Real.exp (t : ℝ) :=
          mul_le_mul_of_nonneg_left ht_exp hnn0
      _ = K₁ * Real.exp ((c + 1) * (t : ℝ)) * popLyapunov M₀ x₀ := by
          rw [show (c + 1) * (t : ℝ) = c * (t : ℝ) + (t : ℝ) by ring, Real.exp_add]; ring
  · rw [net.stoppedFirstDeriv_of_notMem j η hx₀ f t, abs_zero]
    exact mul_nonneg (mul_nonneg hK₁ (Real.exp_pos _).le) (popLyapunov_nonneg _ _)

theorem abs_stoppedFirstDeriv_sub_integral_le (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U)
    (hreg : ∀ k : Fin M, ∀ x : Fin N → ℕ, ContDiffOn ℝ 1 (net.propensity k x) U) {j : Fin d}
    (hpoly : ∀ k : Fin M, ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ), ∀ x : Fin N → ℕ, ∀ ξ ∈ U,
      |partialDeriv j (net.propensity k x) ξ| ≤ C * (1 + (stateNorm x : ℝ) ^ r))
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) (T : ℝ≥0) (x₀ : Fin N → ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ η ∈ U, ∀ {B : ℝ}, popLyapunov 1 x₀ ≤ B → ∀ t ≤ T,
      |net.stoppedFirstDeriv B j η x₀ f t -
        ∫ u in (0 : ℝ)..(t : ℝ), ∫ ω,
          (∑ k : Fin M, partialDeriv j (net.propensity k (jumpProcess ω u.toNNReal)) η *
            stateDiff (net.stoich k)
              (fun z ↦ net.expectedOutput η z f ((t : ℝ) - u).toNNReal)
              (jumpProcess ω u.toNNReal)) ∂net.srnLaw η x₀| ≤ C / Real.sqrt B := by
  let g : (Fin d → ℝ) → ℝ≥0 → (Fin N → ℕ) → ℝ := fun η r y ↦
    ∑ k : Fin M, partialDeriv j (net.propensity k y) η *
      stateDiff (net.stoich k) (fun z ↦ net.expectedOutput η z f r) y
  obtain ⟨K₀, hK₀, c₀, hc₀, M₀, hM₀, hbd, hbd_stop⟩ := net.stoppedFirstIntegrand_bound hdyn hpoly hf
  obtain ⟨K₁, hK₁, m₁, hbd₁⟩ := exists_uniform_nat_pow_bound hpoly
  obtain ⟨K_sub, hK_sub, c_sub, hc_sub, m_sub, _, hsub_bd⟩ :=
    net.abs_expectedOutput_sub_stopped_le hdyn hf
  obtain ⟨cM, hcM, hmomM⟩ := net.integral_popLyapunov_jumpProcess_le_of_dynkinOn hdyn M₀
  obtain ⟨cMs, hcMs, hmomMs⟩ := net.integral_popLyapunov_stopped_le_of_dynkinOn hdyn M₀
  let Kg : ℝ := K₀ * Real.exp (c₀ * (T : ℝ))
  let Ke : ℝ := (M : ℝ) * K₁ * (K_sub * Real.exp (c_sub * (T : ℝ)) *
    ((1 + (net.maxStoichNorm : ℝ)) ^ m_sub + 1))
  obtain ⟨C, hC, herr_pt⟩ := net.abs_integral_srnLaw_sub_stopped_of_bound hdyn M₀ (m₁ + m_sub) hM₀
    Kg Ke (by positivity) (by positivity) T x₀
  have hnn := ((satisfiesPropensityDynkinOn_def net U).mp hdyn).1
  refine ⟨(T : ℝ) * C, mul_nonneg T.coe_nonneg hC, fun η hη {B} hBx₀ t ht ↦ ?_⟩
  classical
  have hBpos : 0 < B := lt_of_lt_of_le (popLyapunov_pos 1 x₀) hBx₀
  have hx₀ : x₀ ∈ net.stoppedDomainPlus B :=
    net.stoppedDomain_subset_stoppedDomainPlus B ((mem_stoppedDomain_iff).mpr hBx₀)
  rw [net.stoppedFirstDeriv_eq_integral hnn j hη hx₀ f t]
  let P_stop := jumpChainLaw net.srnJumpMap (stoppedJumpRate (stoppedDomain B) (net.srnRate η)) x₀
  have hcont_g (y : Fin N → ℕ) : Continuous (fun u : ℝ ↦ g η ((t : ℝ) - u).toNNReal y) :=
    continuous_finsetSum _ fun k _ ↦ continuous_const.mul (by
      simp only [stateDiff_apply, ← srnJumpMap_apply]
      exact ((net.continuousOn_expectedOutput hdyn hreg hf (net.srnJumpMap k y)).comp_continuous
        (continuous_const.prodMk (continuous_const.sub continuous_id)) fun _ ↦ ⟨hη, trivial⟩).sub
        ((net.continuousOn_expectedOutput hdyn hreg hf y).comp_continuous
          (continuous_const.prodMk (continuous_const.sub continuous_id)) fun _ ↦ ⟨hη, trivial⟩))
  have hcont_s (y : Fin N → ℕ) :
      Continuous (fun u : ℝ ↦ stoppedFirstIntegrand net B j η f ((t : ℝ) - u).toNNReal y) := by
    by_cases hy : y ∈ stoppedDomain B
    · simp only [stoppedFirstIntegrand, hy, ↓reduceIte]
      refine continuous_finsetSum _ fun k _ ↦ continuous_const.mul (by
        simp only [stateDiff_apply, ← srnJumpMap_apply]
        exact ((net.continuousOn_stoppedExpectedOutput hnn hreg
          (net.srnJumpMap_mem_stoppedDomainPlus k hy) f).comp_continuous
            (continuous_const.prodMk (continuous_const.sub continuous_id)) fun _ ↦ ⟨hη,
              trivial⟩).sub
          ((net.continuousOn_stoppedExpectedOutput hnn hreg
            (net.stoppedDomain_subset_stoppedDomainPlus B hy) f).comp_continuous
              (continuous_const.prodMk (continuous_const.sub continuous_id)) fun _ ↦ ⟨hη, trivial⟩))
    · simp only [stoppedFirstIntegrand, hy, ↓reduceIte]; exact continuous_const
  have hg_le (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) (t : ℝ)) (y : Fin N → ℕ) :
      |g η ((t : ℝ) - u).toNNReal y| ≤ Kg * popLyapunov M₀ y :=
    (hbd η hη _ y).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (by rw [Real.coe_toNNReal _ (sub_nonneg.mpr hu.2)]; linarith [hu.1, show (t : ℝ) ≤
          T from ht])
        hc₀)) hK₀) (popLyapunov_nonneg _ _))
  have hs_le (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) (t : ℝ)) (y : Fin N → ℕ) :
      |stoppedFirstIntegrand net B j η f ((t : ℝ) - u).toNNReal y| ≤ Kg * popLyapunov M₀ y :=
    (hbd_stop B η hη _ y).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (by rw [Real.coe_toNNReal _ (sub_nonneg.mpr hu.2)]; linarith [hu.1, show (t : ℝ) ≤
          T from ht])
        hc₀)) hK₀) (popLyapunov_nonneg _ _))
  have hI₁_int := (trajectory_integral_fubini_of_lyapunov
    (net.integrable_popLyapunov_jumpProcess_of_dynkinOn hdyn hη M₀ · x₀)
    (hmomM η hη · x₀) hcM (fun y ↦ (hcont_g y).measurable) (by positivity) hg_le).1
  have hI₂_int := (trajectory_integral_fubini_of_lyapunov
    (net.integrable_popLyapunov_stopped_of_dynkinOn hdyn hη B M₀ · x₀)
    (hmomMs η hη B · x₀) hcMs (fun y ↦ (hcont_s y).measurable) (by positivity) hs_le).1
  rw [← intervalIntegral.integral_sub hI₂_int hI₁_int]
  have hpt : ∀ u ∈ Set.uIoc (0 : ℝ) (t : ℝ),
      ‖(∫ ω, stoppedFirstIntegrand net B j η f ((t : ℝ) - u).toNNReal (jumpProcess ω u.toNNReal)
          ∂P_stop) -
        (∫ ω, g η ((t : ℝ) - u).toNNReal (jumpProcess ω u.toNNReal) ∂net.srnLaw η x₀)‖ ≤
        C / Real.sqrt B := fun u hu ↦ by
    rw [Set.uIoc_of_le t.coe_nonneg] at hu
    rw [Real.norm_eq_abs, abs_sub_comm]
    have huT : u.toNNReal ≤ T := by
      change (u.toNNReal : ℝ) ≤ (T : ℝ)
      rw [Real.coe_toNNReal u hu.1.le]; exact hu.2.trans ht
    refine herr_pt η hη hBpos huT (g η ((t : ℝ) - u).toNNReal)
      (stoppedFirstIntegrand net B j η f ((t : ℝ) - u).toNNReal)
      (hg_le u ⟨hu.1.le, hu.2⟩) (fun y hy ↦ ?_) (fun y hy ↦ by simp [stoppedFirstIntegrand, hy])
    simp only [g, stoppedFirstIntegrand, hy, ↓reduceIte, ← Finset.sum_sub_distrib, ← mul_sub]
    have hdiff_sub (k : Fin M) : stateDiff (net.stoich k)
          (fun z ↦ net.expectedOutput η z f ((t : ℝ) - u).toNNReal) y -
        stateDiff (net.stoich k)
          (fun z ↦ net.stoppedExpectedOutput B η z f ((t : ℝ) - u).toNNReal) y =
        stateDiff (net.stoich k) (fun z ↦ net.expectedOutput η z f ((t : ℝ) - u).toNNReal -
          net.stoppedExpectedOutput B η z f ((t : ℝ) - u).toNNReal) y := by
      simp only [stateDiff_apply]; ring
    simp_rw [hdiff_sub]
    have hpsi (z : Fin N → ℕ) : |net.expectedOutput η z f ((t : ℝ) - u).toNNReal -
        net.stoppedExpectedOutput B η z f ((t : ℝ) - u).toNNReal| ≤
        (K_sub * Real.exp (c_sub * (T : ℝ)) / Real.sqrt B) * popLyapunov m_sub z := by
      refine (hsub_bd η hη hBpos ((t : ℝ) - u).toNNReal z).trans ?_
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (by rw [Real.coe_toNNReal _ (sub_nonneg.mpr hu.2)]; linarith [hu.1, show (t : ℝ) ≤
            T from ht])
          hc_sub)) hK_sub) (Real.sqrt_nonneg B)) (popLyapunov_nonneg _ _)
    have hsum := net.abs_sum_mul_stateDiff_le hK₁ (by positivity)
      (fun k z ↦ hbd₁ k z η hη) hpsi y
    refine hsum.trans_eq ?_; dsimp [Ke]; ring
  have hbi := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg t.coe_nonneg] at hbi
  refine hbi.trans ?_
  calc C / Real.sqrt B * (t : ℝ) = (t : ℝ) * C / Real.sqrt B := by ring
    _ ≤ (T : ℝ) * C / Real.sqrt B :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht hC) (Real.sqrt_nonneg B)

/-! ### 4. First-Order BPA Formula (Section 3.1.1, Eq. (14)) -/

private lemma firstOrderPathFunctional_fubini (net : ReactionNetwork N M d) {U : Set (Fin d → ℝ)}
    (hdyn : net.SatisfiesPropensityDynkinOn U)
    (hreg : ∀ k : Fin M, ∀ x : Fin N → ℕ, ContDiffOn ℝ 1 (net.propensity k x) U) {j : Fin d}
    (hpoly : ∀ k : Fin M, ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ), ∀ x : Fin N → ℕ, ∀ ξ ∈ U,
      |partialDeriv j (net.propensity k x) ξ| ≤ C * (1 + (stateNorm x : ℝ) ^ r))
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) {η : Fin d → ℝ} (hη : η ∈ U)
    (x₀ : Fin N → ℕ) (t : ℝ≥0) :
    Integrable (net.firstOrderPathFunctional j η f t) (net.srnLaw η x₀) ∧
    (∫ ω, net.firstOrderPathFunctional j η f t ω ∂net.srnLaw η x₀) =
      ∫ u in (0 : ℝ)..(t : ℝ), ∫ ω,
        (∑ k : Fin M, partialDeriv j (net.propensity k (jumpProcess ω u.toNNReal)) η *
          stateDiff (net.stoich k) (fun z ↦ net.expectedOutput η z f ((t : ℝ) - u).toNNReal)
            (jumpProcess ω u.toNNReal)) ∂net.srnLaw η x₀ := by
  obtain ⟨K₁, hK₁, m₁, hbd₁⟩ := exists_uniform_nat_pow_bound hpoly
  obtain ⟨K₂, hK₂, c₂, hc₂, m₂, hbd₂⟩ := net.abs_expectedOutput_le_of_polyGrowth hdyn hf
  obtain ⟨cM, hcM, hmomM⟩ := net.integral_popLyapunov_jumpProcess_le_of_dynkinOn hdyn (m₁ + m₂)
  let G : Fin M → ℝ → (Fin N → ℕ) → ℝ := fun k u y ↦
    partialDeriv j (net.propensity k y) η *
      stateDiff (net.stoich k) (fun z ↦ net.expectedOutput η z f ((t : ℝ) - u).toNNReal) y
  let K : ℝ := K₁ * (K₂ * Real.exp (c₂ * (t : ℝ)) * ((1 + (net.maxStoichNorm : ℝ)) ^ m₂ + 1))
  have hG_cont (k : Fin M) (y : Fin N → ℕ) : Continuous (fun u : ℝ ↦ G k u y) :=
    continuous_const.mul (by
      simp only [stateDiff_apply, ← srnJumpMap_apply]
      exact ((net.continuousOn_expectedOutput hdyn hreg hf (net.srnJumpMap k y)).comp_continuous
        (continuous_const.prodMk (continuous_const.sub continuous_id)) fun _ ↦ ⟨hη, trivial⟩).sub
        ((net.continuousOn_expectedOutput hdyn hreg hf y).comp_continuous
          (continuous_const.prodMk (continuous_const.sub continuous_id)) fun _ ↦ ⟨hη, trivial⟩))
  have hG_le (k : Fin M) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) (t : ℝ)) (y : Fin N → ℕ) :
      |G k u y| ≤ K * popLyapunov (m₁ + m₂) y := by
    have hψ (z : Fin N → ℕ) : |net.expectedOutput η z f ((t : ℝ) - u).toNNReal| ≤
        (K₂ * Real.exp (c₂ * (t : ℝ))) * popLyapunov m₂ z :=
      (hbd₂ η hη _ z).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (by rw [Real.coe_toNNReal _ (sub_nonneg.mpr hu.2)]; linarith [hu.1]) hc₂)) hK₂)
        (popLyapunov_nonneg _ _))
    rw [abs_mul]
    calc |partialDeriv j (net.propensity k y) η| *
            |stateDiff (net.stoich k) (fun z ↦ net.expectedOutput η z f ((t : ℝ) - u).toNNReal) y|
        ≤ (K₁ * popLyapunov m₁ y) *
            ((K₂ * Real.exp (c₂ * (t : ℝ))) * ((1 + (net.maxStoichNorm : ℝ)) ^ m₂ + 1) *
              popLyapunov m₂ y) :=
          mul_le_mul (hbd₁ k y η hη) (net.abs_stateDiff_le_of_popLyapunov (by positivity) hψ k y)
            (abs_nonneg _) (mul_nonneg hK₁ (popLyapunov_nonneg _ _))
      _ = K * popLyapunov (m₁ + m₂) y := by rw [← popLyapunov_mul]; dsimp [K]; ring
  have hfub (k : Fin M) := trajectory_integral_fubini_of_lyapunov
    (net.integrable_popLyapunov_jumpProcess_of_dynkinOn hdyn hη (m₁ + m₂) · x₀)
    (hmomM η hη · x₀) hcM (fun y ↦ (hG_cont k y).measurable) (by positivity) (hG_le k)
  have hint_sum : Integrable (fun ω ↦ ∑ k : Fin M, ∫ u in (0 : ℝ)..(t : ℝ),
      G k u (jumpProcess ω u.toNNReal)) (net.srnLaw η x₀) :=
    MeasureTheory.integrable_finsetSum _ fun k _ ↦ (hfub k).2.1
  have hfun_eq : net.firstOrderPathFunctional j η f t =
      fun ω ↦ ∑ k : Fin M, ∫ u in (0 : ℝ)..(t : ℝ), G k u (jumpProcess ω u.toNNReal) := by
    ext ω; rw [firstOrderPathFunctional_def]
  refine ⟨hfun_eq ▸ hint_sum, ?_⟩
  rw [hfun_eq, MeasureTheory.integral_finsetSum _ fun k _ ↦ (hfub k).2.1]
  simp_rw [← (hfub _).2.2]
  rw [← intervalIntegral.integral_finsetSum fun k _ ↦ (hfub k).1]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le t.coe_nonneg] at hu
  have hint_k (k : Fin M) :
      Integrable (fun ω ↦ G k u (jumpProcess ω u.toNNReal)) (net.srnLaw η x₀) :=
    Integrable.mono' ((net.integrable_popLyapunov_jumpProcess_of_dynkinOn hdyn hη (m₁ + m₂)
        u.toNNReal x₀).const_mul K)
      ((measurable_of_countable (G k u)).comp
        (measurable_jumpProcess u.toNNReal)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hG_le k u hu _))
  rw [← MeasureTheory.integral_finsetSum _ fun k _ ↦ hint_k k]

theorem integrable_firstOrderPathFunctional (net : ReactionNetwork N M d) {U : Set (Fin d → ℝ)}
    (hdyn : net.SatisfiesPropensityDynkinOn U)
    (hreg : ∀ k : Fin M, ∀ x : Fin N → ℕ, ContDiffOn ℝ 1 (net.propensity k x) U) {j : Fin d}
    (hpoly : ∀ k : Fin M, ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ), ∀ x : Fin N → ℕ, ∀ ξ ∈ U,
      |partialDeriv j (net.propensity k x) ξ| ≤ C * (1 + (stateNorm x : ℝ) ^ r))
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) {θ : Fin d → ℝ} (hθ : θ ∈ U)
    (x₀ : Fin N → ℕ) (T : ℝ≥0) :
    Integrable (net.firstOrderPathFunctional j θ f T) (net.srnLaw θ x₀) :=
  (net.firstOrderPathFunctional_fubini hdyn hreg hpoly hf hθ x₀ T).1

theorem hasDerivAt_expectedOutput_coord (net : ReactionNetwork N M d) {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) (hdyn : net.SatisfiesPropensityDynkinOn U)
    (hreg : ∀ k : Fin M, ∀ x : Fin N → ℕ, ContDiffOn ℝ 1 (net.propensity k x) U) {j : Fin d}
    (hpoly : ∀ k : Fin M, ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ), ∀ x : Fin N → ℕ, ∀ ξ ∈ U,
      |partialDeriv j (net.propensity k x) ξ| ≤ C * (1 + (stateNorm x : ℝ) ^ r))
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) {θ : Fin d → ℝ} (hθ : θ ∈ U)
    (x₀ : Fin N → ℕ) (T : ℝ≥0) :
    HasDerivAt (fun s : ℝ ↦ net.expectedOutput (θ + s • Pi.single j (1 : ℝ)) x₀ f T)
      (∫ ω, net.firstOrderPathFunctional j θ f T ω ∂net.srnLaw θ x₀) 0 := by
  have hcont_line : Continuous (fun s : ℝ ↦ θ + s • Pi.single j (1 : ℝ)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h0U : θ + (0 : ℝ) • Pi.single j (1 : ℝ) ∈ U := by simpa using hθ
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hU.preimage hcont_line) 0 h0U
  obtain ⟨C, _, hbd⟩ := net.abs_stoppedFirstDeriv_sub_integral_le hdyn hreg hpoly hf T x₀
  obtain ⟨K_out, _, c_out, _, m_out, _, hout_bd⟩ := net.abs_expectedOutput_sub_stopped_le hdyn hf
  have hnn := ((satisfiesPropensityDynkinOn_def net U).mp hdyn).1
  have hunif : TendstoUniformlyOn
      (fun B (s : ℝ) ↦ net.stoppedFirstDeriv B j (θ + s • Pi.single j (1 : ℝ)) x₀ f T)
      (fun s : ℝ ↦ ∫ ω, net.firstOrderPathFunctional j (θ + s • Pi.single j (1 : ℝ)) f T ω
        ∂net.srnLaw (θ + s • Pi.single j (1 : ℝ)) x₀) atTop (Metric.ball 0 δ) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have htend : Tendsto (fun B : ℝ ↦ C / Real.sqrt B) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    refine ((htend.eventually (gt_mem_nhds hε)).and
      (eventually_ge_atTop (popLyapunov 1 x₀))).mono fun B ⟨hBlt, hBx₀⟩ s hs ↦ ?_
    rw [Real.dist_eq, abs_sub_comm,
      (net.firstOrderPathFunctional_fubini hdyn hreg hpoly hf (hball hs) x₀ T).2]
    exact (hbd _ (hball hs) hBx₀ T le_rfl).trans_lt hBlt
  have hderiv : ∀ᶠ B in atTop, ∀ s ∈ Metric.ball (0 : ℝ) δ,
      HasDerivAt (fun r : ℝ ↦ net.stoppedExpectedOutput B (θ + r • Pi.single j (1 : ℝ)) x₀ f T)
        (net.stoppedFirstDeriv B j (θ + s • Pi.single j (1 : ℝ)) x₀ f T) s := by
    refine (eventually_ge_atTop (popLyapunov 1 x₀)).mono fun B hBx₀ s hs ↦ ?_
    have hx₀ : x₀ ∈ net.stoppedDomainPlus B :=
      net.stoppedDomain_subset_stoppedDomainPlus B ((mem_stoppedDomain_iff).mpr hBx₀)
    have hd := net.hasDerivAt_stoppedExpectedOutput_coord hU hnn hreg B j (hball hs) hx₀ f T
    have hc := hd.comp_of_eq s ((hasDerivAt_id s).sub_const s) (sub_self s).symm
    simpa [Function.comp_def, sub_smul, add_assoc] using hc
  have hpt : ∀ s ∈ Metric.ball (0 : ℝ) δ,
      Tendsto (fun B : ℝ ↦ net.stoppedExpectedOutput B (θ + s • Pi.single j (1 : ℝ)) x₀ f T)
        atTop (𝓝 (net.expectedOutput (θ + s • Pi.single j (1 : ℝ)) x₀ f T)) := fun s hs ↦ by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let D := K_out * Real.exp (c_out * (T : ℝ)) * popLyapunov m_out x₀
    have htend : Tendsto (fun B : ℝ ↦ D / Real.sqrt B) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp
      ((htend.eventually (gt_mem_nhds hε)).and (eventually_gt_atTop (0 : ℝ)))
    refine ⟨B₀, fun B hB ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    exact (hout_bd _ (hball hs) (hB₀ B hB).2 T x₀).trans_lt (hB₀ B hB).1
  simpa using hasDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball hunif hderiv hpt
    (Metric.mem_ball_self hδ)

/-- First-order BPA formula:
$S_\theta^{(j)}(x_0, f, T) = \mathbb{E}_{x_0}[s_\theta^{(j)}(f, T)]$. -/
theorem firstOrderSensitivity_eq_integral_firstOrderPathFunctional (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hdyn : net.SatisfiesPropensityDynkinOn U)
    (hreg : ∀ k : Fin M, ∀ x : Fin N → ℕ, ContDiffOn ℝ 1 (net.propensity k x) U) {j : Fin d}
    (hpoly : ∀ k : Fin M, ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ), ∀ x : Fin N → ℕ, ∀ ξ ∈ U,
      |partialDeriv j (net.propensity k x) ξ| ≤ C * (1 + (stateNorm x : ℝ) ^ r))
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) {θ : Fin d → ℝ} (hθ : θ ∈ U)
    (x₀ : Fin N → ℕ) (T : ℝ≥0) :
    net.firstOrderSensitivity j θ x₀ f T =
      ∫ ω, net.firstOrderPathFunctional j θ f T ω ∂net.srnLaw θ x₀ := by
  rw [firstOrderSensitivity_def, partialDeriv_apply]
  exact (net.hasDerivAt_expectedOutput_coord hU hdyn hreg hpoly hf hθ x₀ T).deriv

theorem abs_stoppedFirstDeriv_sub_firstOrderSensitivity_le (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hdyn : net.SatisfiesPropensityDynkinOn U)
    (hreg : ∀ k : Fin M, ∀ x : Fin N → ℕ, ContDiffOn ℝ 1 (net.propensity k x) U) {j : Fin d}
    (hpoly : ∀ k : Fin M, ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ), ∀ x : Fin N → ℕ, ∀ ξ ∈ U,
      |partialDeriv j (net.propensity k x) ξ| ≤ C * (1 + (stateNorm x : ℝ) ^ r))
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) (T : ℝ≥0) (x₀ : Fin N → ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ η ∈ U, ∀ {B : ℝ}, popLyapunov 1 x₀ ≤ B → ∀ t ≤ T,
      |net.stoppedFirstDeriv B j η x₀ f t - net.firstOrderSensitivity j η x₀ f t| ≤
        C / Real.sqrt B := by
  obtain ⟨C, hC, hbd⟩ := net.abs_stoppedFirstDeriv_sub_integral_le hdyn hreg hpoly hf T x₀
  refine ⟨C, hC, fun η hη {B} hBx₀ t ht ↦ ?_⟩
  rw [net.firstOrderSensitivity_eq_integral_firstOrderPathFunctional hU hdyn hreg hpoly hf hη x₀ t,
    (net.firstOrderPathFunctional_fubini hdyn hreg hpoly hf hη x₀ t).2]
  exact hbd η hη hBx₀ t ht

theorem abs_firstOrderSensitivity_le_of_polyGrowth (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hdyn : net.SatisfiesPropensityDynkinOn U)
    (hreg : ∀ k : Fin M, ∀ x : Fin N → ℕ, ContDiffOn ℝ 1 (net.propensity k x) U) {j : Fin d}
    (hpoly : ∀ k : Fin M, ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ), ∀ x : Fin N → ℕ, ∀ ξ ∈ U,
      |partialDeriv j (net.propensity k x) ξ| ≤ C * (1 + (stateNorm x : ℝ) ^ r))
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) :
    ∃ K ≥ (0 : ℝ), ∃ c ≥ (0 : ℝ), ∃ m : ℕ, ∀ η ∈ U, ∀ (t : ℝ≥0) (x₀ : Fin N → ℕ),
      |net.firstOrderSensitivity j η x₀ f t| ≤ K * Real.exp (c * (t : ℝ)) * popLyapunov m x₀ := by
  obtain ⟨K, hK, c, hc, m, hbd⟩ := net.abs_stoppedFirstDeriv_le_of_polyGrowth hdyn hpoly hf
  refine ⟨K, hK, c, hc, m, fun η hη t x₀ ↦ ?_⟩
  obtain ⟨C, _, herr⟩ :=
    net.abs_stoppedFirstDeriv_sub_firstOrderSensitivity_le hU hdyn hreg hpoly hf
    t x₀
  have htend : Tendsto (fun B : ℝ ↦ |net.stoppedFirstDeriv B j η x₀ f t|) atTop
      (𝓝 |net.firstOrderSensitivity j η x₀ f t|) := by
    refine continuous_abs.continuousAt.tendsto.comp ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    have ht0 : Tendsto (fun B : ℝ ↦ C / Real.sqrt B) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp
      ((ht0.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop (popLyapunov 1 x₀)))
    exact ⟨B₀, fun B hB ↦ by
      rw [Real.dist_eq]; exact (herr η hη (hB₀ B hB).2 t le_rfl).trans_lt (hB₀ B hB).1⟩
  exact le_of_tendsto htend (Filter.Eventually.of_forall fun B ↦ hbd B η hη t x₀)

theorem continuousOn_firstOrderSensitivity (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hdyn : net.SatisfiesPropensityDynkinOn U)
    (hreg : ∀ k : Fin M, ∀ x : Fin N → ℕ, ContDiffOn ℝ 1 (net.propensity k x) U) {j : Fin d}
    (hpoly : ∀ k : Fin M, ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ), ∀ x : Fin N → ℕ, ∀ ξ ∈ U,
      |partialDeriv j (net.propensity k x) ξ| ≤ C * (1 + (stateNorm x : ℝ) ^ r))
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) (x₀ : Fin N → ℕ) :
    ContinuousOn (fun p : (Fin d → ℝ) × ℝ ↦ net.firstOrderSensitivity j p.1 x₀ f p.2.toNNReal)
      (U ×ˢ Set.Ici (0 : ℝ)) := by
  intro p hp
  obtain ⟨n, hn⟩ := exists_nat_gt p.2
  let T : ℝ≥0 := n
  have hT : p.2 < (T : ℝ) := by exact_mod_cast hn
  have hset_nhd : U ×ˢ Set.Ico (0 : ℝ) (T : ℝ) ∈ 𝓝[(U ×ˢ Set.Ici (0 : ℝ))] p :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨Set.univ ×ˢ Set.Iio (T : ℝ),
      (isOpen_univ.prod isOpen_Iio).mem_nhds ⟨trivial, hT⟩, fun _ hq ↦ ⟨hq.2.1, hq.2.2, hq.1.2⟩⟩
  obtain ⟨C, _, herr⟩ :=
    net.abs_stoppedFirstDeriv_sub_firstOrderSensitivity_le hU hdyn hreg hpoly hf
    T x₀
  have hunif : TendstoUniformlyOn
      (fun B (q : (Fin d → ℝ) × ℝ) ↦ net.stoppedFirstDeriv B j q.1 x₀ f q.2.toNNReal)
      (fun q ↦ net.firstOrderSensitivity j q.1 x₀ f q.2.toNNReal) atTop
      (U ×ˢ Set.Ico (0 : ℝ) (T : ℝ)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have ht0 : Tendsto (fun B : ℝ ↦ C / Real.sqrt B) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    refine ((ht0.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop (popLyapunov 1 x₀))).mono
      fun B ⟨hBlt, hBx₀⟩ q hq ↦ ?_
    rw [Real.dist_eq, abs_sub_comm]
    have hqt : q.2.toNNReal ≤ T := by
      change (q.2.toNNReal : ℝ) ≤ (T : ℝ)
      rw [Real.coe_toNNReal _ hq.2.1]; exact hq.2.2.le
    exact (herr q.1 hq.1 hBx₀ q.2.toNNReal hqt).trans_lt hBlt
  have hfreq : ∃ᶠ B in atTop, ContinuousOn
      (fun q : (Fin d → ℝ) × ℝ ↦ net.stoppedFirstDeriv B j q.1 x₀ f q.2.toNNReal)
      (U ×ˢ Set.Ico (0 : ℝ) (T : ℝ)) :=
    (eventually_ge_atTop (popLyapunov 1 x₀)).frequently.mono fun B hB ↦
      (net.continuousOn_stoppedFirstDeriv hU hreg j
        (net.stoppedDomain_subset_stoppedDomainPlus B ((mem_stoppedDomain_iff).mpr hB)) f).mono
        (Set.prod_mono Subset.rfl fun _ hq ↦ hq.1)
  exact (hunif.continuousOn hfreq p ⟨hp.1, hp.2, hT⟩).mono_of_mem_nhdsWithin hset_nhd

theorem continuous_firstOrderSensitivity_time (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hdyn : net.SatisfiesPropensityDynkinOn U)
    (hreg : ∀ k : Fin M, ∀ x : Fin N → ℕ, ContDiffOn ℝ 1 (net.propensity k x) U) {j : Fin d}
    (hpoly : ∀ k : Fin M, ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ), ∀ x : Fin N → ℕ, ∀ ξ ∈ U,
      |partialDeriv j (net.propensity k x) ξ| ≤ C * (1 + (stateNorm x : ℝ) ^ r))
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) {η : Fin d → ℝ} (hη : η ∈ U)
    (x₀ : Fin N → ℕ) :
    Continuous (fun t : ℝ≥0 ↦ net.firstOrderSensitivity j η x₀ f t) := by
  have hc := (net.continuousOn_firstOrderSensitivity hU hdyn hreg hpoly hf x₀).comp_continuous
    (continuous_const.prodMk NNReal.continuous_coe) fun t ↦ ⟨hη, t.coe_nonneg⟩
  simpa [Function.comp_def] using hc

theorem firstOrderSensitivity_of_regularity_left (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hdyn : net.SatisfiesPropensityDynkinOn U)
    {i j : Fin d} (hreg : net.SatisfiesPropensityRegularityOn U i j)
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) {θ : Fin d → ℝ} (hθ : θ ∈ U)
    (x₀ : Fin N → ℕ) (T : ℝ≥0) :
    net.firstOrderSensitivity i θ x₀ f T =
      ∫ ω, net.firstOrderPathFunctional i θ f T ω ∂net.srnLaw θ x₀ := by
  obtain ⟨hc3, hpi, _, _⟩ := (satisfiesPropensityRegularityOn_def net U i j).mp hreg
  exact net.firstOrderSensitivity_eq_integral_firstOrderPathFunctional hU hdyn
    (fun k x ↦ (hc3 k x).of_le (by norm_num)) hpi hf hθ x₀ T

theorem firstOrderSensitivity_of_regularity_right (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hdyn : net.SatisfiesPropensityDynkinOn U)
    {i j : Fin d} (hreg : net.SatisfiesPropensityRegularityOn U i j)
    {f : (Fin N → ℕ) → ℝ} (hf : HasPolyGrowth f) {θ : Fin d → ℝ} (hθ : θ ∈ U)
    (x₀ : Fin N → ℕ) (T : ℝ≥0) :
    net.firstOrderSensitivity j θ x₀ f T =
      ∫ ω, net.firstOrderPathFunctional j θ f T ω ∂net.srnLaw θ x₀ := by
  obtain ⟨hc3, _, hpj, _⟩ := (satisfiesPropensityRegularityOn_def net U i j).mp hreg
  exact net.firstOrderSensitivity_eq_integral_firstOrderPathFunctional hU hdyn
    (fun k x ↦ (hc3 k x).of_le (by norm_num)) hpj hf hθ x₀ T

end ReactionNetwork

end Papers.arxiv_2410_11471

end
