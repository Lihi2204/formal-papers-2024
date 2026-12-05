module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. L. S. Prakasa Rao, "Nonparametric
   estimation of linear multiplier for processes driven by a bifractional Brownian motion",
   arXiv:2406.07889, https://arxiv.org/abs/2406.07889. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by or affiliation with the original authors is implied. See
   Papers/arxiv-2406.07889/README.md.
-/

public import Papers.arxiv_2406_07889.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Papers.arxiv_2406_07889.DeviationBounds
import Papers.arxiv_2406_07889.KernelBasics
import Papers.arxiv_2406_07889.LimitingODE
import Papers.arxiv_2406_07889.LinearSDE
import Papers.arxiv_2406_07889.MultiplierSmoothness

/-!
# Alternative Kernel Estimator and Uniform Convergence Rate for Known Positive Initial Value

Measurability, lower-barrier tail probability bounds, uniform interior $L^2(P)$ mean-squared
error estimates, and minimax-style uniform convergence rates over Hölder smoothness classes
`IsInHolderThetaClass k γ L Lγ` for the alternative kernel estimator `altKernelEstimator` when
`x₀ > 0` is known.

## Main declarations

* `Papers.«arxiv-2406.07889».altGoodEvent_antitone`: nestedness `A_t ⊆ A_s` for `s ≤ t`.
* `Papers.«arxiv-2406.07889».nullMeasurableSet_altGoodEvent` and
  `Papers.«arxiv-2406.07889».aemeasurable_altKernelEstimator`: `P`-null-measurability of
  `altGoodEvent` and `P`-a.e. measurability of `altKernelEstimator` via dyadic grid restriction.
* `Papers.«arxiv-2406.07889».measureReal_compl_altGoodEvent_le`: tail bound
  `P.real (altGoodEvent x₀ L T X)ᶜ ≤ C x₀⁻¹² exp(4 L T) T^{2 H K} ε²` via the $L^2$ maximal
  deviation inequality.
* `Papers.«arxiv-2406.07889».altKernelEstimator_uniform_mse_bound`: uniform interior MSE bound
  `E[(θ̃_t - θ(t))²] ≤ C (φ^{2(k+γ)} + ε² + ε² φ^{2HK - 2})` on `[a, b] ⊂ (0, T)`.
* `Papers.«arxiv-2406.07889».altKernelEstimator_convergence_rate` and
  `Papers.«arxiv-2406.07889».limsup_altKernelEstimator_convergence_rate_lt_top`: uniform
  convergence rate `ε^{2ρ / (ρ + 1 - H K)}` (`ρ = k + γ`) with repaired bandwidth
  `φ_ε = ε^{1 / (ρ + 1 - H K)}`.

## Source correspondence

* `main.tex` (arXiv:2406.07889v1), Section 6 & Theorem 6.1:
  * Section 6: `altGoodEvent_antitone`, `nullMeasurableSet_altGoodEvent`,
    `aemeasurable_altKernelEstimator`, `measureReal_compl_altGoodEvent_le`, and
    `altKernelEstimator_uniform_mse_bound`.
  * Theorem 6.1: `altKernelEstimator_convergence_rate` and
    `limsup_altKernelEstimator_convergence_rate_lt_top`.

## Formalization notes

* For `altGoodEvent`, the paper defines
  `A_t = {ω | inf_{0 ≤ s ≤ t} X_s(ω) ≥ (1 / 2) x₀ exp(-L t)}` and uses `I(A_t)` inside `dY_t`
  alongside `A = A_T` in `θ̃_t`, which requires `A_T ⊆ A_s` for `0 ≤ s ≤ T`; defining
  `altGoodEvent x₀ L t X = {ω | ∀ s ∈ [0, t], (1 / 2) x₀ exp(-L s) ≤ X_s}`
  makes the family nested (`altGoodEvent_antitone`).
* For the failure-event term `D₂`, Section 6 writes `3 |θ(t)|² [P(A^c)]²`, omitting the square
  root / single power in `E[(I(A^c) θ(t))²] = |θ(t)|² P(A^c)`; the repaired `D₂` bound is
  `O(P(A^c)) = O(ε²)`.
* For Theorem 6.1, Section 6 drops `φ_ε^{-2}` when writing the variance term `D₃` as
  `C₃ ε² φ_ε^{2 H K}` (instead of `C₃ ε² φ_ε^{2 H K - 2}`), leading to the unscaled bandwidth
  `φ_ε = ε^{1 / (ρ - H K)}` and rate `min(4, 2ρ / (ρ - H K))`. With the repaired variance bound
  `ε² φ_ε^{2 H K - 2}` and repaired bandwidth `φ_ε = ε^{1 / (ρ + 1 - H K)}` (explicitly
  parameterized by `Lγ` in `IsInHolderThetaClass k γ L Lγ`) on interior intervals
  `[a, b] ⊂ (0, T)`, the exact uniform convergence rate is `2ρ / (ρ + 1 - H K)`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2406_07889

/-! ### Nestedness and measurability of `altGoodEvent` and `altKernelEstimator` -/

/-- Nestedness of the lower-barrier event: if `s ≤ t`, then
`altGoodEvent x₀ L t X ⊆ altGoodEvent x₀ L s X`. -/
theorem altGoodEvent_antitone {Ω : Type*} {x₀ L s t : ℝ} {X : ℝ → Ω → ℝ} (hst : s ≤ t) :
    altGoodEvent x₀ L t X ⊆ altGoodEvent x₀ L s X := by
  intro ω hω
  rw [mem_altGoodEvent_iff] at hω ⊢
  exact fun r hr ↦ hω r ⟨hr.1, hr.2.trans hst⟩

private lemma exists_dyadicNode_tendsto_Icc {T s : ℝ} (hT : 0 ≤ T) (hs : s ∈ Icc 0 T) :
    ∃ idx : ℕ → ℕ × ℕ,
      (∀ n : ℕ, (idx n).2 ≤ 2 ^ (idx n).1) ∧
      Tendsto (fun n : ℕ ↦ dyadicNode T (idx n).1 (idx n).2) atTop (𝓝 s) := by
  rcases hT.eq_or_lt with rfl | hT_pos
  · obtain rfl : s = 0 := le_antisymm hs.2 hs.1
    refine ⟨fun _ ↦ (0, 0), fun _ ↦ by norm_num, ?_⟩
    simp only [dyadicNode_zero]
    exact tendsto_const_nhds
  · let k : ℕ → ℕ := fun n ↦ min (Nat.floor (s / (T * (2⁻¹ : ℝ) ^ n))) (2 ^ n)
    refine ⟨fun n ↦ (n, k n), fun n ↦ min_le_right _ _, ?_⟩
    have hstep_pos (n : ℕ) : 0 < T * (2⁻¹ : ℝ) ^ n := by positivity
    have hk_eq (n : ℕ) : k n = Nat.floor (s / (T * (2⁻¹ : ℝ) ^ n)) := by
      refine min_eq_left ?_
      have hdiv_le : s / (T * (2⁻¹ : ℝ) ^ n) ≤ (2 : ℝ) ^ n := by
        rw [div_le_iff₀ (hstep_pos n)]
        calc s ≤ T := hs.2
          _ = (2 : ℝ) ^ n * (T * (2⁻¹ : ℝ) ^ n) := by
              rw [mul_left_comm, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, mul_one]
      have hfl := Nat.floor_le (div_nonneg hs.1 (hstep_pos n).le)
      exact_mod_cast hfl.trans hdiv_le
    have hnode_eq (n : ℕ) :
        dyadicNode T n (k n) =
          (Nat.floor (s / (T * (2⁻¹ : ℝ) ^ n)) : ℝ) * (T * (2⁻¹ : ℝ) ^ n) := by
      rw [hk_eq n, dyadicNode_def, div_eq_mul_inv, inv_pow]
      ring
    have hlo (n : ℕ) : s - T * (2⁻¹ : ℝ) ^ n ≤ dyadicNode T n (k n) := by
      rw [hnode_eq n]
      have hlt :
          s < ((Nat.floor (s / (T * (2⁻¹ : ℝ) ^ n)) : ℝ) + 1) * (T * (2⁻¹ : ℝ) ^ n) :=
        (div_lt_iff₀ (hstep_pos n)).mp (Nat.lt_floor_add_one _)
      linarith
    have hhi (n : ℕ) : dyadicNode T n (k n) ≤ s := by
      rw [hnode_eq n]
      exact (le_div_iff₀ (hstep_pos n)).mp (Nat.floor_le (div_nonneg hs.1 (hstep_pos n).le))
    have hstep_tend : Tendsto (fun n : ℕ ↦ T * (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (2⁻¹ : ℝ) < 1)).const_mul T
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using tendsto_const_nhds.sub hstep_tend) tendsto_const_nhds hlo hhi

/-- Under `P`-a.e. path continuity and coordinate measurability on `[0, T]`, the barrier event
`altGoodEvent x₀ L T X` is `P`-null-measurable. -/
theorem nullMeasurableSet_altGoodEvent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x₀ L T : ℝ} {X : ℝ → Ω → ℝ} (hT : 0 ≤ T)
    (hX_meas : ∀ t ∈ Icc 0 T, AEMeasurable (X t) P)
    (hX_cont : ∀ᵐ ω ∂P, ContinuousOn (X · ω) (Icc 0 T)) :
    NullMeasurableSet (altGoodEvent x₀ L T X) P := by
  let grid : ℕ × ℕ → ℝ := fun p ↦ dyadicNode T p.1 (min p.2 (2 ^ p.1))
  have hgrid_mem (p : ℕ × ℕ) : grid p ∈ Icc 0 T := dyadicNode_mem_Icc hT p.1 (min_le_right _ _)
  let D : Set Ω :=
    ⋂ p : ℕ × ℕ, {ω : Ω | (1 / 2 : ℝ) * x₀ * Real.exp (-L * grid p) ≤ X (grid p) ω}
  have hD_meas : NullMeasurableSet D P :=
    NullMeasurableSet.iInter fun p ↦
      (hX_meas (grid p) (hgrid_mem p)).nullMeasurableSet_preimage measurableSet_Ici
  have hae_eq : D =ᵐ[P] altGoodEvent x₀ L T X := by
    filter_upwards [hX_cont] with ω hω
    rw [mem_altGoodEvent_iff]
    refine ⟨?_, ?_⟩
    · intro hD s hs
      obtain ⟨idx, hidx_le, hidx_tend⟩ := exists_dyadicNode_tendsto_Icc hT hs
      let f : ℝ → ℝ := fun r ↦ X r ω - (1 / 2 : ℝ) * x₀ * Real.exp (-L * r)
      have hf_cont : ContinuousOn f (Icc 0 T) :=
        hω.sub (continuousOn_const.mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
      have hu_within :
          Tendsto (fun n : ℕ ↦ dyadicNode T (idx n).1 (idx n).2) atTop (𝓝[Icc 0 T] s) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨hidx_tend, .of_forall fun n ↦ dyadicNode_mem_Icc hT (idx n).1 (hidx_le n)⟩
      have hf_tend :
          Tendsto (fun n : ℕ ↦ f (dyadicNode T (idx n).1 (idx n).2)) atTop (𝓝 (f s)) :=
        (hf_cont.continuousWithinAt hs).tendsto.comp hu_within
      have hf_nn : ∀ n : ℕ, 0 ≤ f (dyadicNode T (idx n).1 (idx n).2) := fun n ↦ by
        have hmem := Set.mem_iInter.mp hD (idx n)
        have hg_eq : grid (idx n) = dyadicNode T (idx n).1 (idx n).2 := by
          simp only [grid, min_eq_left (hidx_le n)]
        rw [hg_eq] at hmem
        exact sub_nonneg.mpr hmem
      exact sub_nonneg.mp (ge_of_tendsto hf_tend (.of_forall hf_nn))
    · intro hA
      exact Set.mem_iInter.mpr fun p ↦ hA (grid p) (hgrid_mem p)
  exact hD_meas.congr hae_eq

/-- Almost-everywhere measurability of the alternative kernel estimator `altKernelEstimator`. -/
theorem aemeasurable_altKernelEstimator {Ω : Type*} [MeasurableSpace Ω]
    {H K : ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsBifractionalBrownianMotion H K W P)
    {x₀ L T : ℝ} {θ : ℝ → ℝ} {X : ℝ → Ω → ℝ} {G : ℝ → ℝ} {ε φ t : ℝ}
    (hT : 0 ≤ T) (hX_meas : ∀ s ∈ Icc 0 T, AEMeasurable (X s) P)
    (hX_cont : ∀ᵐ ω ∂P, ContinuousOn (X · ω) (Icc 0 T)) :
    AEMeasurable (altKernelEstimator hW x₀ L T θ X G ε φ t) P := by
  classical
  have hA : NullMeasurableSet (altGoodEvent x₀ L T X) P :=
    nullMeasurableSet_altGoodEvent hT hX_meas hX_cont
  obtain ⟨S, -, hS_meas, hS_ae⟩ := hA.exists_measurable_subset_ae_eq
  let g : Ω → ℝ := fun ω' ↦
    φ⁻¹ * ((∫ s in (0 : ℝ)..T, G ((t - s) / φ) * θ s) +
      (ε * (2 * x₀⁻¹ * Real.exp (L * T))) *
        hW.wienerIntegralL2 T.toNNReal (toTimeLp T.toNNReal (fun s ↦ G ((t - s) / φ))) ω')
  have hg_meas : AEMeasurable g P :=
    (aemeasurable_const.add
      (aemeasurable_const.mul (Lp.stronglyMeasurable _).aemeasurable)).const_mul _
  have hS_ind : AEMeasurable (S.indicator g) P := hg_meas.indicator hS_meas
  have hind_ae : S.indicator g =ᵐ[P] altKernelEstimator hW x₀ L T θ X G ε φ t := by
    filter_upwards [hS_ae] with ω hω
    rw [altKernelEstimator_apply]
    change S.indicator g ω = (altGoodEvent x₀ L T X).indicator g ω
    simp only [Set.indicator, hω]
  exact hS_ind.congr hind_ae

/-! ### Lower-barrier failure probability bound -/

/-- Upper tail bound on the probability of leaving the lower-barrier event `altGoodEvent`:
for `1 / 2 < H * K` and any linear bifractional SDE solution `X` with `0 < x₀`, `0 ≤ L`, and
`0 ≤ T`, `P.real (altGoodEvent x₀ L T X)ᶜ ≤ C x₀⁻¹² exp(4 L T) T^{2 H K} ε²`. -/
theorem measureReal_compl_altGoodEvent_le {Ω : Type*} [MeasurableSpace Ω]
    {H K : ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hH0 : 0 < H) (hK0 : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (hW : IsBifractionalBrownianMotion H K W P) :
    ∃ C > 0, ∀ {x₀ ε T L : ℝ} {θ : ℝ → ℝ} {X : ℝ → Ω → ℝ},
      0 ≤ T → 0 < x₀ → 0 ≤ L →
      AEStronglyMeasurable θ (volume.restrict (Icc 0 T)) →
      (∀ s ∈ Icc 0 T, |θ s| ≤ L) →
      IsLinearBifbmSDESolution x₀ ε T θ W P X →
      P.real (altGoodEvent x₀ L T X)ᶜ ≤
        C * x₀⁻¹ ^ 2 * Real.exp (4 * L * T) * T ^ (2 * H * K) * ε ^ 2 := by
  have hprob : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_integral_sSup_sub_limitingODE_sq_le hH0 hK0 hK1 hHK hW
  refine ⟨4 * C₀, by positivity, fun {x₀ ε T L} {θ X} hT hx₀ hL hθ_meas hθ_bdd hX ↦ ?_⟩
  obtain ⟨hS_meas, hS_sq_int, hS_int_le⟩ := hC₀ hT hL hθ_meas hθ_bdd hX
  let S : Ω → ℝ := fun ω ↦ sSup ((fun τ : ℝ ↦ |X τ ω - limitingODE x₀ θ τ|) '' Icc 0 T)
  let δ : ℝ := ((1 / 2 : ℝ) * x₀ * Real.exp (-L * T)) ^ 2
  have hδ_pos : 0 < δ := by positivity
  have hODE_cont : ContinuousOn (limitingODE x₀ θ) (Icc 0 T) :=
    limitingODE_continuousOn hT hθ_meas hθ_bdd
  have hsub_ae : (altGoodEvent x₀ L T X)ᶜ ≤ᵐ[P] {ω : Ω | δ ≤ (S ω) ^ 2} := by
    filter_upwards [hX.ae_continuousOn] with ω hXc hω_not
    have hnot : ¬ ∀ s ∈ Icc 0 T, (1 / 2 : ℝ) * x₀ * Real.exp (-L * s) ≤ X s ω := by
      simpa only [Set.mem_compl_iff, mem_altGoodEvent_iff] using hω_not
    push Not at hnot
    obtain ⟨s, hs, hs_lt⟩ := hnot
    have hODE_low : x₀ * Real.exp (-L * s) ≤ limitingODE x₀ θ s :=
      limitingODE_lower_bound hx₀.le hs hθ_bdd
    have hexp_le : Real.exp (-L * T) ≤ Real.exp (-L * s) :=
      Real.exp_le_exp.mpr (by nlinarith [hs.2])
    have hgap_lt : (1 / 2 : ℝ) * x₀ * Real.exp (-L * T) < |X s ω - limitingODE x₀ θ s| := by
      have h1 :
          (1 / 2 : ℝ) * x₀ * Real.exp (-L * T) ≤ (1 / 2 : ℝ) * x₀ * Real.exp (-L * s) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
      have h2 : (1 / 2 : ℝ) * x₀ * Real.exp (-L * s) < limitingODE x₀ θ s - X s ω := by linarith
      have h3 : limitingODE x₀ θ s - X s ω ≤ |X s ω - limitingODE x₀ θ s| := by
        rw [abs_sub_comm]
        exact le_abs_self _
      linarith
    have hbdd : BddAbove ((fun τ : ℝ ↦ |X τ ω - limitingODE x₀ θ τ|) '' Icc 0 T) :=
      (isCompact_Icc.image_of_continuousOn (hXc.sub hODE_cont).abs).bddAbove
    have hS_ge : (1 / 2 : ℝ) * x₀ * Real.exp (-L * T) ≤ S ω :=
      hgap_lt.le.trans (le_csSup hbdd ⟨s, hs, rfl⟩)
    exact pow_le_pow_left₀ (by positivity) hS_ge 2
  have hmeas_le : P (altGoodEvent x₀ L T X)ᶜ ≤ P {ω : Ω | δ ≤ (S ω) ^ 2} :=
    measure_mono_ae hsub_ae
  have hreal_le : P.real (altGoodEvent x₀ L T X)ᶜ ≤ P.real {ω : Ω | δ ≤ (S ω) ^ 2} :=
    ENNReal.toReal_mono (measure_ne_top P _) hmeas_le
  have hmarkov : δ * P.real {ω : Ω | δ ≤ (S ω) ^ 2} ≤ ∫ ω, (S ω) ^ 2 ∂P :=
    mul_meas_ge_le_integral_of_nonneg (.of_forall fun ω ↦ sq_nonneg (S ω)) hS_sq_int δ
  have hreal_bound : P.real {ω : Ω | δ ≤ (S ω) ^ 2} ≤ δ⁻¹ * ∫ ω, (S ω) ^ 2 ∂P := by
    rw [← le_div_iff₀' hδ_pos] at hmarkov
    rwa [div_eq_inv_mul] at hmarkov
  have hδ_inv : δ⁻¹ = 4 * x₀⁻¹ ^ 2 * Real.exp (2 * L * T) := by
    have hexp_inv : (Real.exp (-L * T) ^ 2)⁻¹ = Real.exp (2 * L * T) := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]
      congr 1; push_cast; ring
    dsimp only [δ]
    rw [mul_pow, mul_pow, mul_inv, mul_inv, hexp_inv, inv_pow]
    norm_num
  calc P.real (altGoodEvent x₀ L T X)ᶜ
      ≤ δ⁻¹ * ∫ ω, (S ω) ^ 2 ∂P := hreal_le.trans hreal_bound
    _ ≤ δ⁻¹ * (C₀ * Real.exp (2 * L * T) * ε ^ 2 * T ^ (2 * H * K)) :=
        mul_le_mul_of_nonneg_left hS_int_le (inv_nonneg.mpr hδ_pos.le)
    _ = (4 * C₀) * x₀⁻¹ ^ 2 * (Real.exp (2 * L * T) * Real.exp (2 * L * T)) *
          T ^ (2 * H * K) * ε ^ 2 := by rw [hδ_inv]; ring
    _ = (4 * C₀) * x₀⁻¹ ^ 2 * Real.exp (4 * L * T) * T ^ (2 * H * K) * ε ^ 2 := by
        rw [← Real.exp_add, show 2 * L * T + 2 * L * T = 4 * L * T by ring]

/-! ### Uniform interior MSE bound and convergence rate -/

private lemma integral_taylor_poly_revKernel {k : ℕ} {A B : ℝ} {G : ℝ → ℝ}
    (hG : IsOrderKernel k A B G) (θ : ℝ → ℝ) (t φ : ℝ) :
    ∫ u : ℝ, G u * ∑ j ∈ Finset.range (k + 1),
        iteratedDeriv j θ t * (-φ * u) ^ j / (Nat.factorial j : ℝ) =
      θ t := by
  let coeff (j : ℕ) : ℝ := iteratedDeriv j θ t * (-φ) ^ j / (Nat.factorial j : ℝ)
  have hterm_eq (j : ℕ) (u : ℝ) :
      G u * (iteratedDeriv j θ t * (-φ * u) ^ j / (Nat.factorial j : ℝ)) =
        coeff j * (u ^ j * G u) := by
    dsimp only [coeff]
    rw [mul_pow]
    ring
  have hfun_eq :
      (fun u : ℝ ↦ G u * ∑ j ∈ Finset.range (k + 1),
          iteratedDeriv j θ t * (-φ * u) ^ j / (Nat.factorial j : ℝ)) =
        fun u : ℝ ↦ ∑ j ∈ Finset.range (k + 1), coeff j * (u ^ j * G u) := by
    ext u
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hterm_eq j u
  have hterm_int (j : ℕ) (_ : j ∈ Finset.range (k + 1)) :
      Integrable (fun u : ℝ ↦ coeff j * (u ^ j * G u)) volume :=
    (hG.isCompactKernel.integrable_mul_pow j).const_mul (coeff j)
  rw [hfun_eq, integral_finsetSum (Finset.range (k + 1)) hterm_int, Finset.sum_range_succ']
  have htail : ∑ m ∈ Finset.range k, ∫ u : ℝ, coeff (m + 1) * (u ^ (m + 1) * G u) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [integral_const_mul,
      hG.integral_pow_mul_eq_zero (Nat.succ_pos m) (Nat.succ_le_of_lt (Finset.mem_range.mp hm)),
      mul_zero]
  rw [htail, zero_add, integral_const_mul]
  simp only [coeff, iteratedDeriv_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
    div_one, one_mul]
  rw [hG.isCompactKernel.integral_eq_one, mul_one]

/-- Uniform interior $L^2(P)$ MSE bound for `altKernelEstimator` over the Hölder class
`IsInHolderThetaClass k γ L Lγ`:
`E[(θ̃_t - θ(t))²] ≤ C (φ^{2(k + γ)} + ε² + ε² φ^{2 H K - 2})` uniformly for `t ∈ [a, b]`
whenever `0 < a`, `0 < φ`, `a / 2 ≤ a - φ * B`, and `b - φ * A ≤ T`. -/
theorem altKernelEstimator_uniform_mse_bound {Ω : Type*} [MeasurableSpace Ω]
    {k : ℕ} {γ H K x₀ L Lγ a b T A B : ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {G : ℝ → ℝ}
    (hγ0 : 0 < γ) (hH0 : 0 < H) (hH1 : H < 1) (hK0 : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (hx₀ : 0 < x₀) (hL : 0 ≤ L) (ha : 0 < a)
    (hW : IsBifractionalBrownianMotion H K W P) (hG : IsOrderKernel k A B G) :
    ∃ C > 0, ∀ {ε φ : ℝ}, 0 < φ → a / 2 ≤ a - φ * B → b - φ * A ≤ T →
      ∀ {θ : ℝ → ℝ} {X : ℝ → Ω → ℝ},
        IsInHolderThetaClass k γ L Lγ θ →
        IsLinearBifbmSDESolution x₀ ε T θ W P X →
        ∀ t ∈ Icc a b,
          MemLp (fun ω ↦ altKernelEstimator hW x₀ L T θ X G ε φ t ω - θ t) 2 P ∧
          ∫ ω, (altKernelEstimator hW x₀ L T θ X G ε φ t ω - θ t) ^ 2 ∂P ≤
            C * (φ ^ (2 * ((k : ℝ) + γ)) + ε ^ 2 + ε ^ 2 * φ ^ (2 * H * K - 2)) := by
  have hprob : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨C_A, hC_A_pos, hC_A⟩ := measureReal_compl_altGoodEvent_le hH0 hK0 hK1 hHK hW
  obtain ⟨C_v, hC_v_pos, hC_v⟩ := variance_wienerIntegralL2_revKernel_le (T := T)
    hH0 hH1 hK0 hK1 hHK (half_pos ha) hG.isCompactKernel
  let M_G : ℝ := ∫ u : ℝ, |u| ^ ((k : ℝ) + γ) * |G u|
  have hM_G_int : Integrable (fun u : ℝ ↦ |u| ^ ((k : ℝ) + γ) * |G u|) volume :=
    hG.isCompactKernel.integrable_mul_rpow_abs (by positivity)
  have hM_G_nn : 0 ≤ M_G := integral_nonneg fun u ↦ by positivity
  let C₁ : ℝ := 3 * ((Lγ / (Nat.factorial k : ℝ)) * M_G) ^ 2
  let C₂ : ℝ := 3 * (L ^ 2 * (C_A * x₀⁻¹ ^ 2 * Real.exp (4 * L * T) * (max T 0) ^ (2 * H * K)))
  let C₃ : ℝ := 3 * ((2 * x₀⁻¹ * Real.exp (L * T)) ^ 2 * C_v)
  let C : ℝ := max C₁ (C₂ + C₃) + 1
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hC₂_nn : 0 ≤ C₂ := by positivity
  have hC₃_nn : 0 ≤ C₃ := by positivity
  refine ⟨C, by positivity, fun {ε φ} hφ hlo hhi {θ X} hθ hX t ht ↦ ?_⟩
  have hlo_t : a / 2 ≤ t - φ * B := by linarith [ht.1]
  have hhi_t : t - φ * A ≤ T := by linarith [ht.2]
  have h0_lo : 0 ≤ t - φ * B := by linarith
  have hφA : 0 < φ * (-A) := mul_pos hφ (neg_pos.mpr hG.isCompactKernel.A_neg)
  have hT_pos : 0 < T := by linarith [ht.1]
  have hT_nn : 0 ≤ T := hT_pos.le
  have hmaxT : max T 0 = T := max_eq_left hT_nn
  let Aset : Set Ω := altGoodEvent x₀ L T X
  have hA : NullMeasurableSet Aset P :=
    nullMeasurableSet_altGoodEvent hT_nn hX.aemeasurable hX.ae_continuousOn
  let detBias : ℝ := φ⁻¹ * (∫ s in (0 : ℝ)..T, G ((t - s) / φ) * θ s) - θ t
  let Kcoef : ℝ := φ⁻¹ * (ε * (2 * x₀⁻¹ * Real.exp (L * T)))
  let I_W : Lp ℝ 2 P :=
    hW.wienerIntegralL2 T.toNNReal (toTimeLp T.toNNReal (fun s ↦ G ((t - s) / φ)))
  let f₁ : Ω → ℝ := Aset.indicator (fun _ ↦ detBias)
  let f₂ : Ω → ℝ := Asetᶜ.indicator (fun _ ↦ -θ t)
  let f₃ : Ω → ℝ := Aset.indicator (fun ω' ↦ Kcoef * I_W ω')
  have hf_eq (ω : Ω) :
      altKernelEstimator hW x₀ L T θ X G ε φ t ω - θ t = f₁ ω + f₂ ω + f₃ ω := by
    rw [altKernelEstimator_apply]
    by_cases hω : ω ∈ Aset
    · simp only [Aset, f₁, f₂, f₃, Set.indicator_of_mem hω, Set.indicator_of_notMem
        (Set.notMem_compl_iff.mpr hω), detBias, Kcoef, I_W]
      ring
    · simp only [Aset, f₁, f₂, f₃, Set.indicator_of_notMem hω,
        Set.indicator_of_mem (Set.mem_compl hω)]
      ring
  have hf₁_lp : MemLp f₁ 2 P := (memLp_const detBias).indicator hA
  have hf₂_lp : MemLp f₂ 2 P := (memLp_const (-θ t)).indicator hA.compl
  have hf₃_lp : MemLp f₃ 2 P := ((Lp.memLp I_W).const_mul Kcoef).indicator hA
  have hf_lp : MemLp (fun ω ↦ f₁ ω + f₂ ω + f₃ ω) 2 P := (hf₁_lp.add hf₂_lp).add hf₃_lp
  refine ⟨by simpa only [hf_eq] using hf_lp, ?_⟩
  have hfun_eq : (fun ω ↦ (altKernelEstimator hW x₀ L T θ X G ε φ t ω - θ t) ^ 2) =
      fun ω ↦ (f₁ ω + f₂ ω + f₃ ω) ^ 2 := funext fun ω ↦ by rw [hf_eq ω]
  rw [hfun_eq]
  have hpoint_le (ω : Ω) : (f₁ ω + f₂ ω + f₃ ω) ^ 2 ≤ 3 * (f₁ ω ^ 2 + f₂ ω ^ 2 + f₃ ω ^ 2) := by
    nlinarith [sq_nonneg (f₁ ω - f₂ ω), sq_nonneg (f₂ ω - f₃ ω), sq_nonneg (f₃ ω - f₁ ω)]
  have hsum_int : Integrable (fun ω ↦ 3 * (f₁ ω ^ 2 + f₂ ω ^ 2 + f₃ ω ^ 2)) P :=
    ((hf₁_lp.integrable_sq.add hf₂_lp.integrable_sq).add hf₃_lp.integrable_sq).const_mul 3
  have hint_split :
      ∫ ω, (f₁ ω + f₂ ω + f₃ ω) ^ 2 ∂P ≤
        3 * ∫ ω, f₁ ω ^ 2 ∂P + 3 * ∫ ω, f₂ ω ^ 2 ∂P + 3 * ∫ ω, f₃ ω ^ 2 ∂P := by
    calc ∫ ω, (f₁ ω + f₂ ω + f₃ ω) ^ 2 ∂P
        ≤ ∫ ω, 3 * (f₁ ω ^ 2 + f₂ ω ^ 2 + f₃ ω ^ 2) ∂P :=
          integral_mono hf_lp.integrable_sq hsum_int hpoint_le
      _ = 3 * ∫ ω, f₁ ω ^ 2 + f₂ ω ^ 2 + f₃ ω ^ 2 ∂P := integral_const_mul _ _
      _ = 3 * ((∫ ω, f₁ ω ^ 2 ∂P + ∫ ω, f₂ ω ^ 2 ∂P) + ∫ ω, f₃ ω ^ 2 ∂P) := by
          rw [integral_add (f := fun ω ↦ f₁ ω ^ 2 + f₂ ω ^ 2) (g := fun ω ↦ f₃ ω ^ 2)
                (hf₁_lp.integrable_sq.add hf₂_lp.integrable_sq) hf₃_lp.integrable_sq,
              integral_add (f := fun ω ↦ f₁ ω ^ 2) (g := fun ω ↦ f₂ ω ^ 2)
                hf₁_lp.integrable_sq hf₂_lp.integrable_sq]
      _ = 3 * ∫ ω, f₁ ω ^ 2 ∂P + 3 * ∫ ω, f₂ ω ^ 2 ∂P + 3 * ∫ ω, f₃ ω ^ 2 ∂P := by ring
  have hD₁ : 3 * ∫ ω, f₁ ω ^ 2 ∂P ≤ C₁ * φ ^ (2 * ((k : ℝ) + γ)) := by
    have hf₁_sq_le : ∀ ω, f₁ ω ^ 2 ≤ detBias ^ 2 := fun ω ↦ by
      by_cases hω : ω ∈ Aset
      · simp [f₁, hω]
      · simp [f₁, hω, sq_nonneg]
    have hf₁_int_le : ∫ ω, f₁ ω ^ 2 ∂P ≤ detBias ^ 2 := by
      calc ∫ ω, f₁ ω ^ 2 ∂P ≤ ∫ _ : Ω, detBias ^ 2 ∂P :=
            integral_mono hf₁_lp.integrable_sq (integrable_const _) hf₁_sq_le
        _ = detBias ^ 2 := by simp
    let P_k (u : ℝ) : ℝ :=
      ∑ j ∈ Finset.range (k + 1), iteratedDeriv j θ t * (-φ * u) ^ j / (Nat.factorial j : ℝ)
    have hcov : φ⁻¹ * (∫ s in (0 : ℝ)..T, G ((t - s) / φ) * θ s) =
        ∫ u : ℝ, G u * θ (t - φ * u) :=
      integral_revKernel_mul_eq hG.isCompactKernel hφ h0_lo hhi_t
    have hpoly : ∫ u : ℝ, G u * P_k u = θ t := integral_taylor_poly_revKernel hG θ t φ
    have hθ_shift_cont : Continuous (fun u : ℝ ↦ θ (t - φ * u)) :=
      (hθ.continuous hγ0).comp (continuous_const.sub (continuous_const.mul continuous_id))
    have hint_gθ : Integrable (fun u : ℝ ↦ G u * θ (t - φ * u)) volume :=
      hG.isCompactKernel.integrable_mul_of_bdd hθ_shift_cont.aestronglyMeasurable
        fun u _ ↦ hθ.abs_le _
    have hint_gP : Integrable (fun u : ℝ ↦ G u * P_k u) volume := by
      have hfun_eq : (fun u : ℝ ↦ G u * P_k u) = fun u : ℝ ↦
          ∑ j ∈ Finset.range (k + 1),
            (iteratedDeriv j θ t * (-φ) ^ j / (Nat.factorial j : ℝ)) * (u ^ j * G u) := by
        ext u
        simp only [P_k, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_pow]; ring
      rw [hfun_eq]
      exact integrable_finsetSum _ fun j _ ↦
        (hG.isCompactKernel.integrable_mul_pow j).const_mul _
    have hdet_eq : detBias = ∫ u : ℝ, G u * (θ (t - φ * u) - P_k u) := by
      dsimp only [detBias]
      rw [hcov, ← hpoly, ← integral_sub hint_gθ hint_gP]
      refine integral_congr_ae (.of_forall fun u ↦ by ring)
    have hrem_pt (u : ℝ) :
        ‖G u * (θ (t - φ * u) - P_k u)‖ ≤
          (Lγ / (Nat.factorial k : ℝ) * φ ^ ((k : ℝ) + γ)) * (|u| ^ ((k : ℝ) + γ) * |G u|) := by
      have hrem := hθ.abs_sub_taylor_le hγ0 (t - φ * u) t
      have hsub_eq : (t - φ * u) - t = -φ * u := by ring
      rw [hsub_eq] at hrem
      have habs_eq : |-φ * u| ^ ((k : ℝ) + γ) = φ ^ ((k : ℝ) + γ) * |u| ^ ((k : ℝ) + γ) := by
        rw [abs_mul, abs_neg, abs_of_pos hφ, Real.mul_rpow hφ.le (abs_nonneg u)]
      rw [habs_eq] at hrem
      rw [Real.norm_eq_abs, abs_mul]
      calc |G u| * |θ (t - φ * u) - P_k u|
          ≤ |G u| * (Lγ / (Nat.factorial k : ℝ) * (φ ^ ((k : ℝ) + γ) * |u| ^ ((k : ℝ) + γ))) :=
            mul_le_mul_of_nonneg_left hrem (abs_nonneg _)
        _ = (Lγ / (Nat.factorial k : ℝ) * φ ^ ((k : ℝ) + γ)) *
              (|u| ^ ((k : ℝ) + γ) * |G u|) := by ring
    have hdet_abs :
        |detBias| ≤ (Lγ / (Nat.factorial k : ℝ) * M_G) * φ ^ ((k : ℝ) + γ) := by
      rw [hdet_eq]
      calc |∫ u : ℝ, G u * (θ (t - φ * u) - P_k u)|
          = ‖∫ u : ℝ, G u * (θ (t - φ * u) - P_k u)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ u : ℝ, ‖G u * (θ (t - φ * u) - P_k u)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ u : ℝ, (Lγ / (Nat.factorial k : ℝ) * φ ^ ((k : ℝ) + γ)) *
              (|u| ^ ((k : ℝ) + γ) * |G u|) :=
            integral_mono
              ((hint_gθ.sub hint_gP).congr (.of_forall fun u ↦ by dsimp only [Pi.sub_apply]; ring)
                |>.norm)
              (hM_G_int.const_mul _) hrem_pt
        _ = (Lγ / (Nat.factorial k : ℝ) * M_G) * φ ^ ((k : ℝ) + γ) := by
            rw [integral_const_mul]; dsimp only [M_G]; ring
    have hdet_sq :
        detBias ^ 2 ≤ ((Lγ / (Nat.factorial k : ℝ)) * M_G) ^ 2 * φ ^ (2 * ((k : ℝ) + γ)) := by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hdet_abs 2
      rw [sq_abs, mul_pow, ← Real.rpow_two (φ ^ ((k : ℝ) + γ)), ← Real.rpow_mul hφ.le] at hsq
      refine hsq.trans_eq ?_
      congr 1; congr 1; ring
    calc 3 * ∫ ω, f₁ ω ^ 2 ∂P
        ≤ 3 * detBias ^ 2 := mul_le_mul_of_nonneg_left hf₁_int_le (by norm_num)
      _ ≤ C₁ * φ ^ (2 * ((k : ℝ) + γ)) := by
          dsimp only [C₁]; nlinarith
  have hD₂ : 3 * ∫ ω, f₂ ω ^ 2 ∂P ≤ C₂ * ε ^ 2 := by
    obtain ⟨S, -, hS_meas, hS_ae⟩ := hA.compl.exists_measurable_subset_ae_eq
    have hf₂_ae : (fun ω ↦ f₂ ω ^ 2) =ᵐ[P] S.indicator (fun _ ↦ (θ t) ^ 2) := by
      filter_upwards [hS_ae] with ω hω
      by_cases hmem : ω ∈ S
      · have hmem' : ω ∈ Asetᶜ := hω.mp hmem
        simp [f₂, hmem, hmem']
      · have hmem' : ω ∉ Asetᶜ := fun hc ↦ hmem (hω.mpr hc)
        simp [f₂, hmem, hmem']
    have hS_real : P.real S = P.real Asetᶜ := by
      rw [measureReal_def, measureReal_def, measure_congr hS_ae]
    have hf₂_int_eq : ∫ ω, f₂ ω ^ 2 ∂P = P.real Asetᶜ * (θ t) ^ 2 := by
      rw [integral_congr_ae hf₂_ae, integral_indicator hS_meas, setIntegral_const, smul_eq_mul,
        hS_real]
    have hθ_sq : (θ t) ^ 2 ≤ L ^ 2 := by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (hθ.abs_le t) 2
      rwa [sq_abs] at hsq
    have htail := hC_A hT_nn hx₀ hL (hθ.aestronglyMeasurable hγ0) (fun s _ ↦ hθ.abs_le s) hX
    have htail_le :
        P.real Asetᶜ * (θ t) ^ 2 ≤
          (L ^ 2 * (C_A * x₀⁻¹ ^ 2 * Real.exp (4 * L * T) * T ^ (2 * H * K))) * ε ^ 2 := by
      calc P.real Asetᶜ * (θ t) ^ 2
          ≤ P.real Asetᶜ * L ^ 2 := mul_le_mul_of_nonneg_left hθ_sq measureReal_nonneg
        _ ≤ (C_A * x₀⁻¹ ^ 2 * Real.exp (4 * L * T) * T ^ (2 * H * K) * ε ^ 2) * L ^ 2 :=
            mul_le_mul_of_nonneg_right htail (sq_nonneg L)
        _ = (L ^ 2 * (C_A * x₀⁻¹ ^ 2 * Real.exp (4 * L * T) * T ^ (2 * H * K))) * ε ^ 2 := by
            ring
    rw [hf₂_int_eq]
    calc 3 * (P.real Asetᶜ * (θ t) ^ 2)
        ≤ 3 * ((L ^ 2 * (C_A * x₀⁻¹ ^ 2 * Real.exp (4 * L * T) * T ^ (2 * H * K))) * ε ^ 2) :=
          mul_le_mul_of_nonneg_left htail_le (by norm_num)
      _ = C₂ * ε ^ 2 := by dsimp only [C₂]; rw [hmaxT]; ring
  have hD₃ : 3 * ∫ ω, f₃ ω ^ 2 ∂P ≤ C₃ * (ε ^ 2 + ε ^ 2 * φ ^ (2 * H * K - 2)) := by
    have hf₃_sq_le : ∀ ω, f₃ ω ^ 2 ≤ Kcoef ^ 2 * (I_W ω) ^ 2 := fun ω ↦ by
      by_cases hω : ω ∈ Aset
      · simp [f₃, hω, mul_pow]
      · simp [f₃, hω, mul_nonneg (sq_nonneg _) (sq_nonneg _)]
    have hIW_sq_int : Integrable (fun ω ↦ Kcoef ^ 2 * (I_W ω) ^ 2) P :=
      (Lp.memLp I_W).integrable_sq.const_mul _
    have hvar_eq : ∫ ω, (I_W ω) ^ 2 ∂P = Var[I_W; P] := by
      have hvar := variance_eq_sub (Lp.memLp I_W)
      have hmean : ∫ ω, I_W ω ∂P = 0 := by
        simpa [I_W] using hW.integral_wienerIntegralL2_eq_zero hH0 hK0 hK1 hHK T.toNNReal _
      simp only [Pi.pow_apply] at hvar
      rw [hmean] at hvar
      linarith
    have hvar_le : Var[I_W; P] ≤ C_v * (φ ^ 2 + φ ^ (2 * H * K)) := by
      simpa [I_W] using hC_v hW hφ hlo_t hhi_t
    have hpow_cancel : φ⁻¹ ^ 2 * φ ^ 2 = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hφ.ne', one_pow]
    have hpow_shift : φ⁻¹ ^ 2 * φ ^ (2 * H * K) = φ ^ (2 * H * K - 2) := by
      have hinv2 : φ⁻¹ ^ 2 = φ ^ (-2 : ℝ) := by
        rw [inv_pow, ← Real.rpow_natCast φ 2, ← Real.rpow_neg hφ.le]
        norm_num
      rw [hinv2, ← Real.rpow_add hφ]
      congr 1; ring
    have hf₃_int_le :
        ∫ ω, f₃ ω ^ 2 ∂P ≤ Kcoef ^ 2 * (C_v * (φ ^ 2 + φ ^ (2 * H * K))) := by
      calc ∫ ω, f₃ ω ^ 2 ∂P
          ≤ ∫ ω, Kcoef ^ 2 * (I_W ω) ^ 2 ∂P :=
            integral_mono hf₃_lp.integrable_sq hIW_sq_int hf₃_sq_le
        _ = Kcoef ^ 2 * ∫ ω, (I_W ω) ^ 2 ∂P := integral_const_mul _ _
        _ = Kcoef ^ 2 * Var[I_W; P] := by rw [hvar_eq]
        _ ≤ Kcoef ^ 2 * (C_v * (φ ^ 2 + φ ^ (2 * H * K))) :=
            mul_le_mul_of_nonneg_left hvar_le (sq_nonneg _)
    calc 3 * ∫ ω, f₃ ω ^ 2 ∂P
        ≤ 3 * (Kcoef ^ 2 * (C_v * (φ ^ 2 + φ ^ (2 * H * K)))) :=
          mul_le_mul_of_nonneg_left hf₃_int_le (by norm_num)
      _ = 3 * ((2 * x₀⁻¹ * Real.exp (L * T)) ^ 2 * C_v) *
            (ε ^ 2 * (φ⁻¹ ^ 2 * φ ^ 2) + ε ^ 2 * (φ⁻¹ ^ 2 * φ ^ (2 * H * K))) := by
          dsimp only [Kcoef]; ring
      _ = C₃ * (ε ^ 2 + ε ^ 2 * φ ^ (2 * H * K - 2)) := by
          dsimp only [C₃]; rw [hpow_cancel, hpow_shift]; ring
  have hrpow1_nn : 0 ≤ φ ^ (2 * ((k : ℝ) + γ)) := Real.rpow_nonneg hφ.le _
  have hrpow3_nn : 0 ≤ ε ^ 2 * φ ^ (2 * H * K - 2) :=
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hφ.le _)
  calc ∫ ω, (f₁ ω + f₂ ω + f₃ ω) ^ 2 ∂P
      ≤ 3 * ∫ ω, f₁ ω ^ 2 ∂P + 3 * ∫ ω, f₂ ω ^ 2 ∂P + 3 * ∫ ω, f₃ ω ^ 2 ∂P := hint_split
    _ ≤ C₁ * φ ^ (2 * ((k : ℝ) + γ)) + C₂ * ε ^ 2 +
          C₃ * (ε ^ 2 + ε ^ 2 * φ ^ (2 * H * K - 2)) :=
        add_le_add (add_le_add hD₁ hD₂) hD₃
    _ = C₁ * φ ^ (2 * ((k : ℝ) + γ)) + (C₂ + C₃) * ε ^ 2 +
          C₃ * (ε ^ 2 * φ ^ (2 * H * K - 2)) := by ring
    _ ≤ C * φ ^ (2 * ((k : ℝ) + γ)) + C * ε ^ 2 + C * (ε ^ 2 * φ ^ (2 * H * K - 2)) := by
        refine add_le_add (add_le_add ?_ ?_) ?_
        · exact mul_le_mul_of_nonneg_right
            (by dsimp only [C]; linarith [le_max_left C₁ (C₂ + C₃)]) hrpow1_nn
        · exact mul_le_mul_of_nonneg_right
            (by dsimp only [C]; linarith [le_max_right C₁ (C₂ + C₃)]) (sq_nonneg _)
        · exact mul_le_mul_of_nonneg_right
            (by dsimp only [C]; linarith [le_max_right C₁ (C₂ + C₃)]) hrpow3_nn
    _ = C * (φ ^ (2 * ((k : ℝ) + γ)) + ε ^ 2 + ε ^ 2 * φ ^ (2 * H * K - 2)) := by ring

private lemma iteratedDeriv_zero_fun (j : ℕ) :
    iteratedDeriv j (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ (0 : ℝ) := by
  induction j with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    ext x
    exact deriv_const x (0 : ℝ)

/-- Uniform interior $L^2(P)$ convergence rate over the Hölder class
`IsInHolderThetaClass k γ L Lγ` using the repaired bandwidth
`φ ε = ε ^ (1 / ((k : ℝ) + γ + 1 - H * K))`. -/
theorem altKernelEstimator_convergence_rate {Ω : Type*} [MeasurableSpace Ω]
    {k : ℕ} {γ H K x₀ L Lγ a b T A B : ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {G : ℝ → ℝ}
    (hγ0 : 0 < γ) (hρ : H * K < (k : ℝ) + γ) (hH0 : 0 < H) (hH1 : H < 1)
    (hK0 : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (hx₀ : 0 < x₀) (hL : 0 ≤ L) (hLγ : 0 ≤ Lγ) (ha : 0 < a) (hab : a ≤ b) (hbT : b < T)
    (hW : IsBifractionalBrownianMotion H K W P) (hG : IsOrderKernel k A B G) :
    let φ : ℝ → ℝ := fun ε ↦ ε ^ (1 / ((k : ℝ) + γ + 1 - H * K))
    ∃ C > 0, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀,
      sSup ((fun p : (ℝ → ℝ) × (ℝ → Ω → ℝ) ↦
          sSup ((fun t : ℝ ↦
            ∫ ω, (altKernelEstimator hW x₀ L T p.1 p.2 G ε (φ ε) t ω - p.1 t) ^ 2 ∂P) ''
            Icc a b)) ''
          {p | IsInHolderThetaClass k γ L Lγ p.1 ∧ IsLinearBifbmSDESolution x₀ ε T p.1 W P p.2}) ≤
        C * ε ^ (2 * ((k : ℝ) + γ) / ((k : ℝ) + γ + 1 - H * K)) := by
  intro φ
  obtain ⟨C_mse, hC_mse_pos, hC_mse⟩ :=
    altKernelEstimator_uniform_mse_bound (k := k) (γ := γ) (Lγ := Lγ) (b := b) (T := T)
      hγ0 hH0 hH1 hK0 hK1 hHK hx₀ hL ha hW hG
  let ρ : ℝ := (k : ℝ) + γ
  let D : ℝ := ρ + 1 - H * K
  have hD_pos : 0 < D := by dsimp only [D, ρ]; linarith [hρ]
  have hB_pos : 0 < B := hG.isCompactKernel.B_pos
  have hnegA_pos : 0 < -A := neg_pos.mpr hG.isCompactKernel.A_neg
  let δ : ℝ := min 1 (min (a / (2 * B)) ((T - b) / (-A)))
  have hδ_pos : 0 < δ := lt_min one_pos (lt_min (div_pos ha (by positivity))
    (div_pos (sub_pos.mpr hbT) hnegA_pos))
  let ε₀ : ℝ := min 1 (δ ^ D)
  have hε₀_pos : 0 < ε₀ := lt_min one_pos (Real.rpow_pos_of_pos hδ_pos D)
  refine ⟨3 * C_mse, by positivity, ε₀, hε₀_pos, fun ε hε ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_le_one : ε ≤ 1 := hε.2.le.trans (min_le_left 1 (δ ^ D))
  have hε_le_δD : ε ≤ δ ^ D := hε.2.le.trans (min_le_right 1 (δ ^ D))
  have hφ_pos : 0 < φ ε := Real.rpow_pos_of_pos hε_pos _
  have hφ_le_δ : φ ε ≤ δ := by
    calc φ ε = ε ^ (1 / D) := rfl
      _ ≤ (δ ^ D) ^ (1 / D) := Real.rpow_le_rpow hε_pos.le hε_le_δD (by positivity)
      _ = δ := by
          rw [← Real.rpow_mul hδ_pos.le, mul_one_div_cancel hD_pos.ne', Real.rpow_one]
  have hlo : a / 2 ≤ a - φ ε * B := by
    have hle : φ ε ≤ a / (2 * B) := hφ_le_δ.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hmul := (le_div_iff₀ (by positivity : 0 < 2 * B)).mp hle
    linarith
  have hhi : b - φ ε * A ≤ T := by
    have hle : φ ε ≤ (T - b) / (-A) :=
      hφ_le_δ.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hmul := (le_div_iff₀ hnegA_pos).mp hle
    linarith
  have hT_nn : 0 ≤ T := by linarith [ha, hab, hbT]
  have hzero_theta : IsInHolderThetaClass k γ L Lγ (fun _ : ℝ ↦ (0 : ℝ)) := by
    rw [isInHolderThetaClass_iff]
    refine ⟨fun _ ↦ by simpa using hL, fun j _ ↦ ?_, fun x y ↦ ?_⟩
    · rw [iteratedDeriv_zero_fun j]
      exact differentiable_const 0
    · rw [iteratedDeriv_zero_fun k]
      simpa using mul_nonneg hLγ (Real.rpow_nonneg (abs_nonneg _) γ)
  have hzero_sol :
      IsLinearBifbmSDESolution x₀ ε T (fun _ : ℝ ↦ (0 : ℝ)) W P
        (linearBifbmSDESolution x₀ ε (fun _ : ℝ ↦ (0 : ℝ)) W) :=
    isLinearBifbmSDESolution_linearBifbmSDESolution hT_nn aestronglyMeasurable_const
      (fun _ _ ↦ by simpa using hL) hW
  have houter_ne :
      ((fun p : (ℝ → ℝ) × (ℝ → Ω → ℝ) ↦
          sSup ((fun t : ℝ ↦
            ∫ ω, (altKernelEstimator hW x₀ L T p.1 p.2 G ε (φ ε) t ω - p.1 t) ^ 2 ∂P) ''
            Icc a b)) ''
          {p | IsInHolderThetaClass k γ L Lγ p.1 ∧
            IsLinearBifbmSDESolution x₀ ε T p.1 W P p.2}).Nonempty :=
    ⟨_, ⟨⟨fun _ ↦ 0, linearBifbmSDESolution x₀ ε (fun _ ↦ 0) W⟩, ⟨hzero_theta, hzero_sol⟩, rfl⟩⟩
  refine csSup_le houter_ne ?_
  rintro _ ⟨⟨θ, X⟩, ⟨hθ, hX⟩, rfl⟩
  have hinner_ne :
      ((fun t : ℝ ↦
          ∫ ω, (altKernelEstimator hW x₀ L T θ X G ε (φ ε) t ω - θ t) ^ 2 ∂P) ''
          Icc a b).Nonempty :=
    ⟨_, ⟨a, left_mem_Icc.mpr hab, rfl⟩⟩
  refine csSup_le hinner_ne ?_
  rintro _ ⟨t, ht, rfl⟩
  have hmse := (hC_mse hφ_pos hlo hhi hθ hX t ht).2
  have hterm1 : φ ε ^ (2 * ρ) = ε ^ (2 * ρ / D) := by
    change (ε ^ (1 / D)) ^ (2 * ρ) = ε ^ (2 * ρ / D)
    rw [← Real.rpow_mul hε_pos.le]
    congr 1; ring
  have hterm3 : ε ^ 2 * φ ε ^ (2 * H * K - 2) = ε ^ (2 * ρ / D) := by
    change ε ^ 2 * (ε ^ (1 / D)) ^ (2 * H * K - 2) = ε ^ (2 * ρ / D)
    rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε_pos.le, ← Real.rpow_add hε_pos]
    congr 1
    have hD_ne : D ≠ 0 := hD_pos.ne'
    dsimp only [D, ρ] at hD_ne ⊢
    field_simp [hD_ne]
    ring
  have hterm2 : ε ^ 2 ≤ ε ^ (2 * ρ / D) := by
    have hHK_lt : H * K < 1 := by nlinarith
    have hexp_le : 2 * ρ / D ≤ 2 := by
      rw [div_le_iff₀ hD_pos]
      dsimp only [D]
      linarith
    rw [← Real.rpow_natCast ε 2]
    exact Real.rpow_le_rpow_of_exponent_ge hε_pos hε_le_one (by exact_mod_cast hexp_le)
  have hsum_le :
      φ ε ^ (2 * ρ) + ε ^ 2 + ε ^ 2 * φ ε ^ (2 * H * K - 2) ≤ 3 * ε ^ (2 * ρ / D) := by
    linarith [hterm1, hterm2, hterm3]
  have hsum_le' :
      φ ε ^ (2 * ((k : ℝ) + γ)) + ε ^ 2 + ε ^ 2 * φ ε ^ (2 * H * K - 2) ≤
        3 * ε ^ (2 * ((k : ℝ) + γ) / ((k : ℝ) + γ + 1 - H * K)) := by
    simpa [ρ, D] using hsum_le
  calc ∫ ω, (altKernelEstimator hW x₀ L T θ X G ε (φ ε) t ω - θ t) ^ 2 ∂P
      ≤ C_mse * (φ ε ^ (2 * ((k : ℝ) + γ)) + ε ^ 2 + ε ^ 2 * φ ε ^ (2 * H * K - 2)) := hmse
    _ ≤ C_mse * (3 * ε ^ (2 * ((k : ℝ) + γ) / ((k : ℝ) + γ + 1 - H * K))) :=
        mul_le_mul_of_nonneg_left hsum_le' hC_mse_pos.le
    _ = 3 * C_mse * ε ^ (2 * ((k : ℝ) + γ) / ((k : ℝ) + γ + 1 - H * K)) := by ring

/-- Limsup formulation of the uniform interior $L^2(P)$ convergence rate over
`IsInHolderThetaClass k γ L Lγ` as `ε → 0⁺`. -/
theorem limsup_altKernelEstimator_convergence_rate_lt_top {Ω : Type*} [MeasurableSpace Ω]
    {k : ℕ} {γ H K x₀ L Lγ a b T A B : ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {G : ℝ → ℝ}
    (hγ0 : 0 < γ) (hρ : H * K < (k : ℝ) + γ) (hH0 : 0 < H) (hH1 : H < 1)
    (hK0 : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (hx₀ : 0 < x₀) (hL : 0 ≤ L) (hLγ : 0 ≤ Lγ) (ha : 0 < a) (hab : a ≤ b) (hbT : b < T)
    (hW : IsBifractionalBrownianMotion H K W P) (hG : IsOrderKernel k A B G) :
    let φ : ℝ → ℝ := fun ε ↦ ε ^ (1 / ((k : ℝ) + γ + 1 - H * K))
    Filter.limsup
        (fun ε : ℝ ↦
          ((sSup ((fun p : (ℝ → ℝ) × (ℝ → Ω → ℝ) ↦
              sSup ((fun t : ℝ ↦
                ∫ ω, (altKernelEstimator hW x₀ L T p.1 p.2 G ε (φ ε) t ω - p.1 t) ^ 2 ∂P) ''
                Icc a b)) ''
              {p | IsInHolderThetaClass k γ L Lγ p.1 ∧
                IsLinearBifbmSDESolution x₀ ε T p.1 W P p.2}) *
            ε ^ (-(2 * ((k : ℝ) + γ) / ((k : ℝ) + γ + 1 - H * K))) : ℝ) : EReal))
        (𝓝[>] 0) < ⊤ := by
  intro φ
  obtain ⟨C, _, ε₀, hε₀_pos, hrate⟩ :=
    altKernelEstimator_convergence_rate hγ0 hρ hH0 hH1 hK0 hK1 hHK hx₀ hL hLγ ha hab hbT hW hG
  let r : ℝ := 2 * ((k : ℝ) + γ) / ((k : ℝ) + γ + 1 - H * K)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ((sSup ((fun p : (ℝ → ℝ) × (ℝ → Ω → ℝ) ↦
          sSup ((fun t : ℝ ↦
            ∫ ω, (altKernelEstimator hW x₀ L T p.1 p.2 G ε (φ ε) t ω - p.1 t) ^ 2 ∂P) ''
            Icc a b)) ''
          {p | IsInHolderThetaClass k γ L Lγ p.1 ∧
            IsLinearBifbmSDESolution x₀ ε T p.1 W P p.2}) *
        ε ^ (-r) : ℝ) : EReal) ≤ (C : EReal) := by
    refine Filter.Eventually.mono (Ioo_mem_nhdsGT hε₀_pos) fun ε hε ↦ ?_
    have hε_pos : 0 < ε := hε.1
    have hbound := hrate ε hε
    have hcancel : ε ^ r * ε ^ (-r) = 1 := by
      rw [← Real.rpow_add hε_pos, add_neg_cancel, Real.rpow_zero]
    have hmul :
        sSup ((fun p : (ℝ → ℝ) × (ℝ → Ω → ℝ) ↦
            sSup ((fun t : ℝ ↦
              ∫ ω, (altKernelEstimator hW x₀ L T p.1 p.2 G ε (φ ε) t ω - p.1 t) ^ 2 ∂P) ''
              Icc a b)) ''
            {p | IsInHolderThetaClass k γ L Lγ p.1 ∧
              IsLinearBifbmSDESolution x₀ ε T p.1 W P p.2}) *
          ε ^ (-r) ≤ C := by
      calc _ ≤ (C * ε ^ r) * ε ^ (-r) :=
            mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg hε_pos.le _)
        _ = C * (ε ^ r * ε ^ (-r)) := by ring
        _ = C := by rw [hcancel, mul_one]
    exact EReal.coe_le_coe_iff.mpr hmul
  exact (Filter.limsup_le_of_le (by isBoundedDefault) hev).trans_lt (EReal.coe_lt_top C)

end Papers.arxiv_2406_07889
