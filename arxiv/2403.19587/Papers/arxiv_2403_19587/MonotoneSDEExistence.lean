module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Johnston, Nikolaos Makras, Sotirios
   Sabanis, "Taming the Interacting Particle Langevin Algorithm: The Superlinear case",
   arXiv:2403.19587, https://arxiv.org/abs/2403.19587. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19587.MonotoneSDEExit

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Global Strong Existence and Sharp `L²` Bounds for Locally Lipschitz Dissipative SDEs

Global strong existence, `MemLp 2`, and sharp `L²` dissipativity moment estimates under standard
Lean axioms for additive-noise SDEs `dX_t = φ₁(X_t) dt + B dW_t` on `EuclideanSpace ℝ (Fin D)`
with locally Lipschitz and dissipative or strongly anti-monotone drift `φ₁`.

## Main declarations

* `Papers.arxiv_2403_19587.exists_solvesAdditiveSDE`,
  `Papers.arxiv_2403_19587.exists_solvesAdditiveSDE_of_monotone`,
  `Papers.arxiv_2403_19587.memLp_two_of_solvesAdditiveSDE`,
  `Papers.arxiv_2403_19587.memLp_two_of_solvesAdditiveSDE_of_monotone`,
  `Papers.arxiv_2403_19587.integral_norm_sub_sq_le_of_solvesAdditiveSDE`,
  `Papers.arxiv_2403_19587.integral_norm_sq_le_of_solvesAdditiveSDE`.

## Source correspondence

* `tIPLA_arxiv.tex` (`arXiv:2403.19587`):
  * Section 3.2 (line 241): global existence for locally Lipschitz dissipative SDEs.
  * Appendix A (`Lemma 1`, lines 862–886; `\label{Proof3}`, lines 1120–1158):
    uniform `L²` moment bounds.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Matrix Metric ProbabilityTheory Set Topology WithLp
open scoped ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2403_19587

section TruncationAndExistence

variable {Ω : Type*} {D M : ℕ}

private def truncRadius (α b : ℝ) (k : ℕ) : ℝ :=
  max 1 (√(2 * b / α)) + 3 + 2 * (k : ℝ)

private lemma truncRadius_ge (α b : ℝ) (k : ℕ) :
    4 + 2 * (k : ℝ) ≤ truncRadius α b k := by
  dsimp [truncRadius]; linarith [le_max_left 1 (√(2 * b / α))]

private lemma truncRadius_pos (α b : ℝ) (k : ℕ) : 0 < truncRadius α b k := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith [truncRadius_ge α b k]

private lemma truncRadius_mono (α b : ℝ) : Monotone (truncRadius α b) := fun _ _ h ↦ by
  dsimp [truncRadius]; linarith [Nat.cast_le (α := ℝ).mpr h]

private lemma le_half_mul_truncRadius_sq {α b : ℝ} (hα : 0 < α) (hb : 0 ≤ b) (k : ℕ) :
    b ≤ (α / 2) * (truncRadius α b k) ^ 2 := by
  have hsqrt : √(2 * b / α) ≤ truncRadius α b k := by
    dsimp [truncRadius]
    linarith [le_max_right 1 (√(2 * b / α)), Nat.cast_nonneg (α := ℝ) k]
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
  rw [Real.sq_sqrt (by positivity)] at hsq
  have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ α / 2)
  have hid : α / 2 * (2 * b / α) = b := by field_simp [hα.ne']
  linarith

private def truncDrift (φ₁ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (z₀ : EuclideanSpace ℝ (Fin D)) (α b : ℝ) (k : ℕ) :
    EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) :=
  monotoneTruncDrift φ₁ z₀ (truncRadius α b k) α

private def truncFlow (φ₁ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (z₀ : EuclideanSpace ℝ (Fin D)) (α b : ℝ) (B : Matrix (Fin D) (Fin M) ℝ)
    (W : ℝ → Ω → EuclideanSpace ℝ (Fin M)) (ξ : Ω → EuclideanSpace ℝ (Fin D))
    (k : ℕ) (t : ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin D) :=
  pathwiseFlow (truncDrift φ₁ z₀ α b k) (fun s ↦ Matrix.toEuclideanLin B (W s ω)) (ξ ω) t

private def truncBad (φ₁ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (z₀ : EuclideanSpace ℝ (Fin D)) (α b : ℝ) (B : Matrix (Fin D) (Fin M) ℝ)
    (W : ℝ → Ω → EuclideanSpace ℝ (Fin M)) (ξ : Ω → EuclideanSpace ℝ (Fin D))
    (T k : ℕ) : Set Ω :=
  badEvent ((T : ℝ) + 1) (truncRadius α b k - 1) (truncFlow φ₁ z₀ α b B W ξ k) z₀

private lemma truncFlow_eq_of_not_truncBad [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ → Ω → EuclideanSpace ℝ (Fin M)}
    {ξ : Ω → EuclideanSpace ℝ (Fin D)}
    {φ₁ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} (hφ₁ : LocallyLipschitz φ₁)
    {z₀ : EuclideanSpace ℝ (Fin D)} {α b : ℝ} (hα : 0 < α)
    (B : Matrix (Fin D) (Fin M) ℝ) (hW : IsStandardBrownianVec W P)
    (T k m : ℕ) (hkm : k ≤ m) {ω : Ω} (hω : ω ∉ truncBad φ₁ z₀ α b B W ξ T k) :
    ∀ t ∈ Icc (0 : ℝ) ((T : ℝ) + 1),
      truncFlow φ₁ z₀ α b B W ξ m t ω = truncFlow φ₁ z₀ α b B W ξ k t ω := by
  have hKm := exists_lipschitzWith_monotoneTruncDrift hφ₁ z₀ (truncRadius_pos α b m).le hα.le
  have hKk := exists_lipschitzWith_monotoneTruncDrift hφ₁ z₀ (truncRadius_pos α b k).le hα.le
  obtain ⟨Km, hKm⟩ := hKm
  obtain ⟨Kk, hKk⟩ := hKk
  have h_not : ∀ s ∈ Icc (0 : ℝ) ((T : ℝ) + 1),
      ‖truncFlow φ₁ z₀ α b B W ξ k s ω - z₀‖ ≤ truncRadius α b k - 1 := fun s hs ↦
    not_lt.mp fun hlt ↦ hω ⟨s, hs, hlt⟩
  have hbw : Continuous (fun s ↦ Matrix.toEuclideanLin B (W s ω)) :=
    (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hW.continuous_path ω)
  have h_eq_m : SolvesAdditiveIntegralEqOn ((T : ℝ) + 1) (truncDrift φ₁ z₀ α b m)
      (fun s ↦ Matrix.toEuclideanLin B (W s ω)) (ξ ω)
      (fun t ↦ truncFlow φ₁ z₀ α b B W ξ k t ω) := by
    have hsol_k := solvesAdditiveIntegralEqOn_iff.mp
      (solvesAdditiveIntegralEqOn_pathwiseFlow ((T : ℝ) + 1) hKk hbw (ξ ω))
    refine solvesAdditiveIntegralEqOn_iff.mpr ⟨hsol_k.1, fun t ht ↦ ?_⟩
    dsimp only [truncFlow, truncDrift]
    rw [hsol_k.2 t ht]
    congr 2
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    have hsI : s ∈ Icc (0 : ℝ) ((T : ℝ) + 1) := ⟨hs.1, hs.2.trans ht.2⟩
    have h_in_k : truncFlow φ₁ z₀ α b B W ξ k s ω ∈ closedBall z₀ (truncRadius α b k) :=
      mem_closedBall_iff_norm.mpr ((h_not s hsI).trans (by linarith))
    have h_in_m : truncFlow φ₁ z₀ α b B W ξ k s ω ∈ closedBall z₀ (truncRadius α b m) :=
      mem_closedBall_iff_norm.mpr ((h_not s hsI).trans (by linarith [truncRadius_mono α b hkm]))
    change monotoneTruncDrift φ₁ z₀ (truncRadius α b k) α (truncFlow φ₁ z₀ α b B W ξ k s ω) =
      monotoneTruncDrift φ₁ z₀ (truncRadius α b m) α (truncFlow φ₁ z₀ α b B W ξ k s ω)
    rw [monotoneTruncDrift_eq_of_mem _ _ h_in_k, monotoneTruncDrift_eq_of_mem _ _ h_in_m]
  have h_eq := eqOn_of_solvesAdditiveIntegralEqOn Km.coe_nonneg hKm.continuous
    (fun u v ↦ by simpa [dist_eq_norm] using hKm.dist_le_mul u v)
    (solvesAdditiveIntegralEqOn_pathwiseFlow ((T : ℝ) + 1) hKm hbw (ξ ω)) h_eq_m
  intro t ht; exact h_eq ht

private lemma truncBad_antitone [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ → Ω → EuclideanSpace ℝ (Fin M)}
    {ξ : Ω → EuclideanSpace ℝ (Fin D)}
    {φ₁ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} (hφ₁ : LocallyLipschitz φ₁)
    {z₀ : EuclideanSpace ℝ (Fin D)} {α b : ℝ} (hα : 0 < α)
    (B : Matrix (Fin D) (Fin M) ℝ) (hW : IsStandardBrownianVec W P) (T : ℕ) :
    Antitone (truncBad φ₁ z₀ α b B W ξ T) := fun k m hkm ω hωm ↦ by
  by_contra hωk
  obtain ⟨t, ht, hlt⟩ := hωm
  have heq := truncFlow_eq_of_not_truncBad hφ₁ hα B hW T k m hkm hωk t ht
  have hle : ‖truncFlow φ₁ z₀ α b B W ξ k t ω - z₀‖ ≤ truncRadius α b k - 1 :=
    not_lt.mp fun h ↦ hωk ⟨t, ht, h⟩
  have hrm : truncRadius α b k - 1 ≤ truncRadius α b m - 1 := by
    linarith [truncRadius_mono α b hkm]
  rw [heq] at hlt; linarith

private lemma truncBad_inter_null [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ → Ω → EuclideanSpace ℝ (Fin M)}
    {ξ : Ω → EuclideanSpace ℝ (Fin D)} (hξ_meas : Measurable ξ) (hξ : MemLp ξ 2 P)
    (hξW : IndepFun ξ (fun ω (t : ℝ) ↦ W t ω) P)
    {φ₁ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} (hφ₁ : LocallyLipschitz φ₁)
    {z₀ : EuclideanSpace ℝ (Fin D)} {α b : ℝ} (hα : 0 < α) (hb : 0 ≤ b)
    (hdissip : ∀ u, ⟪φ₁ u, u - z₀⟫_ℝ ≤ -(α / 2) * ‖u - z₀‖ ^ 2 + b)
    (B : Matrix (Fin D) (Fin M) ℝ) (hW : IsStandardBrownianVec W P) (T : ℕ)
    (hBad_meas : ∀ k, MeasurableSet (truncBad φ₁ z₀ α b B W ξ T k)) :
    P (⋂ k : ℕ, truncBad φ₁ z₀ α b B W ξ T k) = 0 := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let S : ℝ := (T : ℝ) + 1
  have hS : 0 < S := by positivity
  let eb : ℕ → ℝ := fun k ↦
    exitBound S b (Matrix.trace (Bᵀ * B)) (∫ ω, ‖ξ ω - z₀‖ ^ 2 ∂P) (truncRadius α b k - 2)
  have hR2_tend : Tendsto (fun k : ℕ ↦ truncRadius α b k - 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun M ↦ ⟨Nat.ceil (max M 0), fun k hk ↦ by
      have hceil := Nat.le_ceil (max M 0)
      have : max M 0 ≤ (k : ℝ) := hceil.trans (Nat.cast_le.mpr hk)
      linarith [truncRadius_ge α b k, le_max_left M 0, le_max_right M 0]⟩
  have h_eb_tend : Tendsto (fun k ↦ ENNReal.ofReal (eb k)) atTop (𝓝 0) := by
    have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp
      ((tendsto_exitBound S b (Matrix.trace (Bᵀ * B)) (∫ ω, ‖ξ ω - z₀‖ ^ 2 ∂P)).comp hR2_tend)
    rw [ENNReal.ofReal_zero] at hcomp
    exact hcomp
  have h_meas_tend : Tendsto (fun k ↦ P (truncBad φ₁ z₀ α b B W ξ T k)) atTop
      (𝓝 (P (⋂ k : ℕ, truncBad φ₁ z₀ α b B W ξ T k))) :=
    tendsto_measure_iInter_atTop (fun k ↦ (hBad_meas k).nullMeasurableSet)
      (truncBad_antitone hφ₁ hα B hW T) ⟨0, measure_ne_top P _⟩
  have h_ev : ∀ᶠ k : ℕ in atTop, P (truncBad φ₁ z₀ α b B W ξ T k) ≤ ENNReal.ofReal (eb k) := by
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hR2_tend.eventually
      (eventually_ge_atTop (max 1 (√(16 * S * b)))))
    refine eventually_atTop.mpr ⟨k₀, fun k hk ↦ ?_⟩
    have hge := hk₀ k hk
    have hc_pos : 0 < truncRadius α b k - 2 :=
      lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hge)
    have hbc : 16 * S * b ≤ (truncRadius α b k - 2) ^ 2 := by
      have hsqrt : √(16 * S * b) ≤ truncRadius α b k - 2 := (le_max_right _ _).trans hge
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
      rwa [Real.sq_sqrt (by positivity)] at hsq
    obtain ⟨K, hK⟩ := exists_lipschitzWith_monotoneTruncDrift hφ₁ z₀
      (truncRadius_pos α b k).le hα.le
    have hdiss_k := dissipative_monotoneTruncDrift (truncRadius_pos α b k) hα.le
      (le_half_mul_truncRadius_sq hα hb k) (fun u _ ↦ hdissip u)
    have hexit := exit_prob_le_of_lipschitz hS hξ_meas hξ hξW hK hα hc_pos hbc hdiss_k B hW
    dsimp only [truncBad, truncFlow, truncDrift, eb, S]
    rwa [show truncRadius α b k - 1 = (truncRadius α b k - 2) + 1 by ring]
  exact le_antisymm (le_of_tendsto_of_tendsto h_meas_tend h_eb_tend h_ev) bot_le

private lemma trunc_kIdx_measurable [MeasurableSpace Ω]
    {bad : ℕ → ℕ → Set Ω} (hbad : ∀ T k, MeasurableSet (bad T k))
    {N_null : Set Ω} (hN_meas : MeasurableSet N_null)
    (T : ℕ) (kIdx : Ω → ℕ)
    (h0 : ∀ {ω}, ω ∈ N_null → kIdx ω = 0)
    (hspec : ∀ {ω}, ω ∉ N_null → (ω ∉ bad T (kIdx ω)) ∧ ∀ j < kIdx ω, ω ∈ bad T j) :
    Measurable kIdx := by
  refine measurable_to_countable' fun k ↦ ?_
  rcases k with _ | k
  · have heq : kIdx ⁻¹' {0} = N_null ∪ (N_nullᶜ ∩ (bad T 0)ᶜ) := by
      ext ω; by_cases hω : ω ∈ N_null
      · simp [hω, h0 hω]
      · simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_compl_iff,
          hω, false_or, not_false_eq_true, true_and]
        refine ⟨fun hk ↦ hk ▸ (hspec hω).1, fun hnot ↦ ?_⟩
        by_contra hne
        exact hnot ((hspec hω).2 0 (Nat.pos_of_ne_zero hne))
    rw [heq]
    exact hN_meas.union (hN_meas.compl.inter (hbad T 0).compl)
  · have heq : kIdx ⁻¹' {k + 1} =
        N_nullᶜ ∩ ((bad T (k + 1))ᶜ ∩ ⋂ j : Fin (k + 1), bad T j.1) := by
      ext ω; by_cases hω : ω ∈ N_null
      · simp [hω, h0 hω]
      · simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_compl_iff, mem_iInter,
          hω, not_false_eq_true, true_and]
        refine ⟨fun hk ↦ ⟨hk ▸ (hspec hω).1, fun j ↦ (hspec hω).2 j.1 (lt_of_lt_of_eq j.2 hk.symm)⟩,
          fun ⟨hnot, hall⟩ ↦ ?_⟩
        rcases Nat.lt_trichotomy (kIdx ω) (k + 1) with hlt | heq | hgt
        · exact absurd (hall ⟨kIdx ω, hlt⟩) (hspec hω).1
        · exact heq
        · exact absurd ((hspec hω).2 (k + 1) hgt) hnot
    rw [heq]
    exact hN_meas.compl.inter ((hbad T (k + 1)).compl.inter
      (MeasurableSet.iInter fun j ↦ hbad T j.1))

private lemma trunc_limit_solves [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ → Ω → EuclideanSpace ℝ (Fin M)}
    {ξ : Ω → EuclideanSpace ℝ (Fin D)}
    {φ₁ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {z₀ : EuclideanSpace ℝ (Fin D)} {α b : ℝ}
    (B : Matrix (Fin D) (Fin M) ℝ) (hW : IsStandardBrownianVec W P)
    (N_null : Set Ω) (hN_null : P N_null = 0)
    (kIdx : ℕ → Ω → ℕ)
    (hkIdx_spec : ∀ T {ω}, ω ∉ N_null → ω ∉ truncBad φ₁ z₀ α b B W ξ T (kIdx T ω))
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin D)) (hX_meas : ∀ t, Measurable (X t))
    (hX_eq_Xk : ∀ {ω}, ω ∉ N_null → ∀ (T : ℕ) {m : ℕ}, kIdx T ω ≤ m →
      ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) ((T : ℝ) + 1) →
        X t ω = truncFlow φ₁ z₀ α b B W ξ m t ω)
    (hK : ∀ k : ℕ, ∃ K : ℝ≥0, LipschitzWith K (truncDrift φ₁ z₀ α b k))
    (hXk_cont : ∀ k ω, Continuous (fun t ↦ truncFlow φ₁ z₀ α b B W ξ k t ω)) :
    SolvesAdditiveSDE ξ φ₁ B W P X := by
  refine ⟨hX_meas, ?_⟩
  filter_upwards [compl_mem_ae_iff.mpr hN_null] with ω hω
  have hω' : ω ∉ N_null := hω
  have hcont : ContinuousOn (fun t ↦ X t ω) (Ici 0) := by
    intro t ht
    let T : ℕ := ⌊t⌋₊
    have h_nhds : Icc (0 : ℝ) ((T : ℝ) + 1) ∈ 𝓝[Ici 0] t :=
      mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Iio ((T : ℝ) + 1), Iio_mem_nhds (Nat.lt_floor_add_one t),
          fun s ⟨hs1, hs2⟩ ↦ ⟨hs2, hs1.le⟩⟩
    have h_ev : (fun s ↦ X s ω) =ᶠ[𝓝[Ici 0] t]
        (fun s ↦ truncFlow φ₁ z₀ α b B W ξ (kIdx T ω) s ω) :=
      Filter.Eventually.mono h_nhds fun s hs ↦ hX_eq_Xk hω' T le_rfl hs
    exact (hXk_cont (kIdx T ω) ω).continuousWithinAt.congr_of_eventuallyEq h_ev
      (hX_eq_Xk hω' T le_rfl ⟨ht, (Nat.lt_floor_add_one t).le⟩)
  refine ⟨hcont, fun t ht ↦ ?_⟩
  let T : ℕ := ⌊t⌋₊
  let k : ℕ := kIdx T ω
  have htI : t ∈ Icc (0 : ℝ) ((T : ℝ) + 1) := ⟨ht, (Nat.lt_floor_add_one t).le⟩
  have hbw : Continuous (fun s ↦ Matrix.toEuclideanLin B (W s ω)) :=
    (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hW.continuous_path ω)
  obtain ⟨Kk, hKk⟩ := hK k
  have hsol_k := solvesAdditiveIntegralEqOn_iff.mp
    (solvesAdditiveIntegralEqOn_pathwiseFlow ((T : ℝ) + 1) hKk hbw (ξ ω))
  have heq_t := hX_eq_Xk hω' T le_rfl htI
  have h_not : ∀ s ∈ Icc (0 : ℝ) ((T : ℝ) + 1),
      ‖truncFlow φ₁ z₀ α b B W ξ k s ω - z₀‖ ≤ truncRadius α b k - 1 := fun s hs ↦
    not_lt.mp fun hlt ↦ hkIdx_spec T hω' ⟨s, hs, hlt⟩
  dsimp only [truncFlow] at heq_t
  rw [heq_t, hsol_k.2 t htI, hW.init_zero ω, map_zero, sub_zero]
  congr 2; refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht] at hs
  have hsI : s ∈ Icc (0 : ℝ) ((T : ℝ) + 1) := ⟨hs.1, hs.2.trans (Nat.lt_floor_add_one t).le⟩
  have h_in_k : truncFlow φ₁ z₀ α b B W ξ k s ω ∈ closedBall z₀ (truncRadius α b k) :=
    mem_closedBall_iff_norm.mpr ((h_not s hsI).trans (by linarith))
  have hX_s := hX_eq_Xk hω' T le_rfl hsI
  change truncDrift φ₁ z₀ α b k (truncFlow φ₁ z₀ α b B W ξ k s ω) = φ₁ (X s ω)
  dsimp only [truncDrift]
  rw [monotoneTruncDrift_eq_of_mem _ _ h_in_k, ← hX_s]

private lemma trunc_limit_l2 [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ → Ω → EuclideanSpace ℝ (Fin M)}
    {ξ : Ω → EuclideanSpace ℝ (Fin D)} (hξ_meas : Measurable ξ) (hξ : MemLp ξ 2 P)
    (hξW : IndepFun ξ (fun ω (t : ℝ) ↦ W t ω) P)
    {φ₁ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {z₀ : EuclideanSpace ℝ (Fin D)} {α b : ℝ} (hα : 0 < α)
    (B : Matrix (Fin D) (Fin M) ℝ) (hW : IsStandardBrownianVec W P)
    (N_null : Set Ω) (hN_null : P N_null = 0)
    (kIdx : ℕ → Ω → ℕ)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin D)) (hX_meas : ∀ t, Measurable (X t))
    (hX_eq_Xk : ∀ {ω}, ω ∉ N_null → ∀ (T : ℕ) {m : ℕ}, kIdx T ω ≤ m →
      ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) ((T : ℝ) + 1) →
        X t ω = truncFlow φ₁ z₀ α b B W ξ m t ω)
    (hK : ∀ k : ℕ, ∃ K : ℝ≥0, LipschitzWith K (truncDrift φ₁ z₀ α b k))
    (hψ_dissip : ∀ k u, ⟪truncDrift φ₁ z₀ α b k u, u - z₀⟫_ℝ ≤ -(α / 2) * ‖u - z₀‖ ^ 2 + b)
    (hXk_meas : ∀ k t, Measurable (truncFlow φ₁ z₀ α b B W ξ k t))
    {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun ω ↦ X t ω - z₀) 2 P ∧
      ∫ ω, ‖X t ω - z₀‖ ^ 2 ∂P ≤
        Real.exp (-α * t) * ∫ ω, ‖ξ ω - z₀‖ ^ 2 ∂P +
          (2 * b + Matrix.trace (Bᵀ * B)) * ((1 - Real.exp (-α * t)) / α) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let rhs : ℝ := Real.exp (-α * t) * ∫ ω, ‖ξ ω - z₀‖ ^ 2 ∂P +
    (2 * b + Matrix.trace (Bᵀ * B)) * ((1 - Real.exp (-α * t)) / α)
  have htr_nn : 0 ≤ Matrix.trace (Bᵀ * B) := trace_transpose_mul_self_nonneg B
  have hexp_le : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hb_nn : 0 ≤ b := by
    have hz := hψ_dissip 0 z₀
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, inner_zero_right, zero_add] at hz
    exact hz
  have hrhs_nn : 0 ≤ rhs :=
    add_nonneg (mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ sq_nonneg _))
      (mul_nonneg (by positivity) (div_nonneg (sub_nonneg.mpr hexp_le) hα.le))
  have hm_l2 : ∀ m : ℕ, MemLp (fun ω ↦ truncFlow φ₁ z₀ α b B W ξ m t ω - z₀) 2 P ∧
      ∫ ω, ‖truncFlow φ₁ z₀ α b B W ξ m t ω - z₀‖ ^ 2 ∂P ≤ rhs := fun m ↦
    let ⟨Km, hKm⟩ := hK m
    l2_bound_of_lipschitz hξ_meas hξ hξW hKm hα (hψ_dissip m) B hW ht
  let f : ℕ → Ω → ℝ≥0∞ := fun m ω ↦ ENNReal.ofReal (‖truncFlow φ₁ z₀ α b B W ξ m t ω - z₀‖ ^ 2)
  let g : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (‖X t ω - z₀‖ ^ 2)
  have hf_meas : ∀ m, Measurable (f m) := fun m ↦
    (((hXk_meas m t).sub measurable_const).norm.pow_const 2).ennreal_ofReal
  have h_ae_lim : g =ᵐ[P] fun ω ↦ Filter.liminf (fun m ↦ f m ω) atTop := by
    filter_upwards [compl_mem_ae_iff.mpr hN_null] with ω hω
    have hω' : ω ∉ N_null := hω
    let T : ℕ := ⌊t⌋₊
    have htI : t ∈ Icc (0 : ℝ) ((T : ℝ) + 1) := ⟨ht, (Nat.lt_floor_add_one t).le⟩
    have h_ev_eq : ∀ᶠ m : ℕ in atTop, f m ω = g ω := by
      refine eventually_atTop.mpr ⟨kIdx T ω, fun m hm ↦ ?_⟩
      dsimp [f, g]; rw [hX_eq_Xk hω' T hm htI]
    exact (Tendsto.liminf_eq (tendsto_const_nhds.congr' (h_ev_eq.mono fun _ h ↦ h.symm))).symm
  have h_fatou : ∫⁻ ω, g ω ∂P ≤ Filter.liminf (fun m ↦ ∫⁻ ω, f m ω ∂P) atTop := by
    rw [lintegral_congr_ae h_ae_lim]
    exact lintegral_liminf_le' fun m ↦ (hf_meas m).aemeasurable
  have h_lint_m : ∀ m : ℕ, ∫⁻ ω, f m ω ∂P ≤ ENNReal.ofReal rhs := fun m ↦ by
    have hint := (memLp_two_iff_integrable_sq_norm (hm_l2 m).1.aestronglyMeasurable).mp
      (hm_l2 m).1
    rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hm_l2 m).2
  have h_lim_le : ∫⁻ ω, g ω ∂P ≤ ENNReal.ofReal rhs :=
    h_fatou.trans ((Filter.liminf_le_liminf
      (eventually_atTop.mpr ⟨0, fun m _ ↦ h_lint_m m⟩)).trans_eq
      (Filter.liminf_const (ENNReal.ofReal rhs)))
  have h_hasFin : HasFiniteIntegral (fun ω ↦ ‖X t ω - z₀‖ ^ 2) P := by
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)]
    exact h_lim_le.trans_lt ENNReal.ofReal_lt_top
  have h_int_sq : Integrable (fun ω ↦ ‖X t ω - z₀‖ ^ 2) P :=
    ⟨(((hX_meas t).sub measurable_const).norm.pow_const 2).aestronglyMeasurable, h_hasFin⟩
  have h_mem : MemLp (fun ω ↦ X t ω - z₀) 2 P :=
    (memLp_two_iff_integrable_sq_norm
      ((hX_meas t).sub measurable_const).aestronglyMeasurable).mpr h_int_sq
  have h_le_rhs : ∫ ω, ‖X t ω - z₀‖ ^ 2 ∂P ≤ rhs := by
    rw [← ENNReal.ofReal_le_ofReal_iff hrhs_nn,
      ofReal_integral_eq_lintegral_ofReal h_int_sq (.of_forall fun _ ↦ sq_nonneg _)]
    exact h_lim_le
  exact ⟨h_mem, h_le_rhs⟩

private def truncNullSet (φ₁ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (z₀ : EuclideanSpace ℝ (Fin D)) (α b : ℝ) (B : Matrix (Fin D) (Fin M) ℝ)
    (W : ℝ → Ω → EuclideanSpace ℝ (Fin M)) (ξ : Ω → EuclideanSpace ℝ (Fin D)) : Set Ω :=
  ⋃ T : ℕ, ⋂ k : ℕ, truncBad φ₁ z₀ α b B W ξ T k

private lemma exists_trunc_kIdx [MeasurableSpace Ω]
    {bad : ℕ → ℕ → Set Ω} (hbad : ∀ T k, MeasurableSet (bad T k))
    {N_null : Set Ω} (hN_meas : MeasurableSet N_null)
    (h_ne : ∀ T {ω}, ω ∉ N_null → ∃ k, ω ∉ bad T k) (T : ℕ) :
    ∃ kIdx : Ω → ℕ, Measurable kIdx ∧ ∀ {ω}, ω ∉ N_null → ω ∉ bad T (kIdx ω) := by
  classical
  let kIdx : Ω → ℕ := fun ω ↦ if hω : ω ∈ N_null then 0 else Nat.find (h_ne T hω)
  have h0 : ∀ {ω}, ω ∈ N_null → kIdx ω = 0 := fun {ω} hω ↦ by
    dsimp [kIdx]; split_ifs; rfl
  have hspec : ∀ {ω}, ω ∉ N_null →
      (ω ∉ bad T (kIdx ω)) ∧ ∀ j < kIdx ω, ω ∈ bad T j := fun {ω} hω ↦ by
    have hk : kIdx ω = Nat.find (h_ne T hω) := by dsimp [kIdx]; split_ifs; rfl
    rw [hk]
    exact ⟨Nat.find_spec (h_ne T hω), fun j hj ↦ not_not.mp (Nat.find_min (h_ne T hω) hj)⟩
  exact ⟨kIdx, trunc_kIdx_measurable hbad hN_meas T kIdx h0 hspec, fun hω ↦ (hspec hω).1⟩

private lemma exists_trunc_limit [MeasurableSpace Ω]
    {flow : ℕ → ℝ → Ω → EuclideanSpace ℝ (Fin D)}
    {bad : ℕ → ℕ → Set Ω} {N_null : Set Ω}
    (hN_meas : MeasurableSet N_null)
    (kIdx : ℕ → Ω → ℕ)
    (hkIdx_meas : ∀ T, Measurable (kIdx T))
    (hkIdx_spec : ∀ T {ω}, ω ∉ N_null → ω ∉ bad T (kIdx T ω))
    (hflow_meas : ∀ k t, Measurable (flow k t))
    (hflow_agree : ∀ T k m {ω}, k ≤ m → ω ∉ bad T k →
      ∀ t ∈ Icc (0 : ℝ) ((T : ℝ) + 1), flow m t ω = flow k t ω) :
    ∃ X : ℝ → Ω → EuclideanSpace ℝ (Fin D),
      (∀ t, Measurable (X t)) ∧
      (∀ {ω}, ω ∉ N_null → ∀ (T : ℕ) {m : ℕ}, kIdx T ω ≤ m →
        ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) ((T : ℝ) + 1) →
          X t ω = flow m t ω) := by
  classical
  let X₀ : ℝ → Ω → EuclideanSpace ℝ (Fin D) := fun t ω ↦
    if ω ∈ N_null then 0 else flow (kIdx ⌊max t 0⌋₊ ω) t ω
  refine ⟨X₀, fun t ↦ ?_, fun {ω} hω T m hm t ht ↦ ?_⟩
  · have hprod : Measurable (fun p : ℕ × Ω ↦ flow p.1 t p.2) :=
      measurable_from_prod_countable_right fun k ↦ hflow_meas k t
    have hpair : Measurable (fun ω ↦ (kIdx ⌊max t 0⌋₊ ω, ω)) :=
      (hkIdx_meas ⌊max t 0⌋₊).prodMk measurable_id
    have hcomp : Measurable (fun ω ↦ flow (kIdx ⌊max t 0⌋₊ ω) t ω) :=
      hprod.comp hpair
    exact Measurable.ite hN_meas measurable_const hcomp
  · let T' : ℕ := ⌊max t 0⌋₊
    let M₀ : ℕ := max (kIdx T ω) (kIdx T' ω)
    have ht_T' : t ∈ Icc (0 : ℝ) ((T' : ℝ) + 1) := ⟨ht.1, by
      dsimp [T']; rw [max_eq_left ht.1]; exact (Nat.lt_floor_add_one t).le⟩
    have h1 := hflow_agree T (kIdx T ω) M₀ (le_max_left _ _) (hkIdx_spec T hω) t ht
    have h2 := hflow_agree T' (kIdx T' ω) M₀ (le_max_right _ _) (hkIdx_spec T' hω) t ht_T'
    have h3 := hflow_agree T (kIdx T ω) m hm (hkIdx_spec T hω) t ht
    have hX : X₀ t ω = flow (kIdx T' ω) t ω := by
      dsimp only [X₀, T']; split_ifs; rfl
    rw [hX, ← h2, h1, ← h3]

private lemma truncation_limit_solves_and_l2 [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ → Ω → EuclideanSpace ℝ (Fin M)}
    {ξ : Ω → EuclideanSpace ℝ (Fin D)} (hξ_meas : Measurable ξ) (hξ : MemLp ξ 2 P)
    (hξW : IndepFun ξ (fun ω (t : ℝ) ↦ W t ω) P)
    {φ₁ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} (hφ₁ : LocallyLipschitz φ₁)
    {z₀ : EuclideanSpace ℝ (Fin D)} {α b : ℝ} (hα : 0 < α)
    (hdissip : ∀ u, ⟪φ₁ u, u - z₀⟫_ℝ ≤ -(α / 2) * ‖u - z₀‖ ^ 2 + b)
    (B : Matrix (Fin D) (Fin M) ℝ) (hW : IsStandardBrownianVec W P) :
    ∃ X : ℝ → Ω → EuclideanSpace ℝ (Fin D),
      SolvesAdditiveSDE ξ φ₁ B W P X ∧
      ∀ t ≥ 0, MemLp (fun ω ↦ X t ω - z₀) 2 P ∧
        ∫ ω, ‖X t ω - z₀‖ ^ 2 ∂P ≤
          Real.exp (-α * t) * ∫ ω, ‖ξ ω - z₀‖ ^ 2 ∂P +
            (2 * b + Matrix.trace (Bᵀ * B)) * ((1 - Real.exp (-α * t)) / α) := by
  classical
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hb_nn : 0 ≤ b := by
    have hz := hdissip z₀; simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, inner_zero_right, zero_add] at hz; exact hz
  have hψ_ex : ∀ k : ℕ, ∃ K : ℝ≥0, LipschitzWith K (truncDrift φ₁ z₀ α b k) := fun k ↦
    exists_lipschitzWith_monotoneTruncDrift hφ₁ z₀ (truncRadius_pos α b k).le hα.le
  have hψ_dissip : ∀ k : ℕ, ∀ u,
      ⟪truncDrift φ₁ z₀ α b k u, u - z₀⟫_ℝ ≤ -(α / 2) * ‖u - z₀‖ ^ 2 + b := fun k ↦
    dissipative_monotoneTruncDrift (truncRadius_pos α b k) hα.le
      (le_half_mul_truncRadius_sq hα hb_nn k) (fun u _ ↦ hdissip u)
  have hXk_cont : ∀ k ω, Continuous (fun t ↦ truncFlow φ₁ z₀ α b B W ξ k t ω) := fun k ω ↦
    continuous_pathwiseFlow (truncDrift φ₁ z₀ α b k)
      ((Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hW.continuous_path ω))
      (ξ ω)
  have hXk_sol : ∀ k,
      SolvesAdditiveSDE ξ (truncDrift φ₁ z₀ α b k) B W P (truncFlow φ₁ z₀ α b B W ξ k) :=
    fun k ↦
      let ⟨Kk, hKk⟩ := hψ_ex k
      solvesAdditiveSDE_pathwiseFlow hξ_meas hKk B hW
  have hBad_meas : ∀ T k, MeasurableSet (truncBad φ₁ z₀ α b B W ξ T k) := fun T k ↦
    measurableSet_badEvent (by positivity) (truncRadius α b k - 1) (hXk_cont k)
      (hXk_sol k).measurable_eval z₀
  let N_null := truncNullSet φ₁ z₀ α b B W ξ
  have hN_meas : MeasurableSet N_null :=
    MeasurableSet.iUnion fun T ↦ MeasurableSet.iInter fun k ↦ hBad_meas T k
  have hN_null : P N_null = 0 :=
    measure_iUnion_null fun T ↦
      truncBad_inter_null hξ_meas hξ hξW hφ₁ hα hb_nn hdissip B hW T (hBad_meas T)
  have h_ne : ∀ T {ω}, ω ∉ N_null → ∃ k, ω ∉ truncBad φ₁ z₀ α b B W ξ T k := fun T _ hω ↦ by
    by_contra h_all; push Not at h_all
    exact hω (mem_iUnion.mpr ⟨T, mem_iInter.mpr h_all⟩)
  obtain ⟨kIdx, hkIdx⟩ := Classical.skolem.mp fun T ↦ exists_trunc_kIdx hBad_meas hN_meas h_ne T
  have hkIdx_meas : ∀ T, Measurable (kIdx T) := fun T ↦ (hkIdx T).1
  have hkIdx_spec : ∀ T {ω}, ω ∉ N_null → ω ∉ truncBad φ₁ z₀ α b B W ξ T (kIdx T ω) :=
    fun T {ω} hω ↦ (hkIdx T).2 (ω := ω) hω
  obtain ⟨X, hX_meas, hX_eq_Xk⟩ := exists_trunc_limit hN_meas kIdx hkIdx_meas
    (fun T _ hω ↦ hkIdx_spec T hω) (fun k t ↦ (hXk_sol k).measurable_eval t)
    (fun T k m _ hkm hω ↦ truncFlow_eq_of_not_truncBad hφ₁ hα B hW T k m hkm hω)
  refine ⟨X, trunc_limit_solves B hW N_null hN_null kIdx
    (fun T _ hω ↦ hkIdx_spec T hω) X hX_meas hX_eq_Xk hψ_ex hXk_cont, fun t ht ↦ ?_⟩
  exact trunc_limit_l2 hξ_meas hξ hξW hα B hW N_null hN_null kIdx X hX_meas hX_eq_Xk hψ_ex
    hψ_dissip (fun k s ↦ (hXk_sol k).measurable_eval s) ht

variable [MeasurableSpace Ω]

/-- **Global strong existence** for additive-noise SDEs `dX_t = φ₁(X_t) dt + B dW_t` with
locally Lipschitz and `b`-dissipative drift `φ₁`, initial data `ξ ∈ L²(P)` independent of `W`,
and standard multivariate Brownian driver `W`. -/
theorem exists_solvesAdditiveSDE {P : Measure Ω} {W : ℝ → Ω → EuclideanSpace ℝ (Fin M)}
    {ξ : Ω → EuclideanSpace ℝ (Fin D)} (hξ_meas : Measurable ξ) (hξ : MemLp ξ 2 P)
    (hξW : IndepFun ξ (fun ω (t : ℝ) ↦ W t ω) P)
    {φ₁ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} (hφ₁ : LocallyLipschitz φ₁)
    {z₀ : EuclideanSpace ℝ (Fin D)} {α b : ℝ} (hα : 0 < α)
    (hdissip : ∀ u, ⟪φ₁ u, u - z₀⟫_ℝ ≤ -(α / 2) * ‖u - z₀‖ ^ 2 + b)
    (B : Matrix (Fin D) (Fin M) ℝ) (hW : IsStandardBrownianVec W P) :
    ∃ X : ℝ → Ω → EuclideanSpace ℝ (Fin D), SolvesAdditiveSDE ξ φ₁ B W P X :=
  let ⟨X, hX, _⟩ := truncation_limit_solves_and_l2 hξ_meas hξ hξW hφ₁ hα hdissip B hW
  ⟨X, hX⟩

/-- **Global strong existence** under one-point strong anti-monotonicity
`⟪φ₁ u - φ₁ z₀, u - z₀⟫_ℝ ≤ -α * ‖u - z₀‖ ^ 2` and local Lipschitzness. -/
theorem exists_solvesAdditiveSDE_of_monotone {P : Measure Ω} {W : ℝ → Ω → EuclideanSpace ℝ (Fin M)}
    {ξ : Ω → EuclideanSpace ℝ (Fin D)} (hξ_meas : Measurable ξ) (hξ : MemLp ξ 2 P)
    (hξW : IndepFun ξ (fun ω (t : ℝ) ↦ W t ω) P)
    {φ₁ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} (hφ₁ : LocallyLipschitz φ₁)
    {z₀ : EuclideanSpace ℝ (Fin D)} {α : ℝ} (hα : 0 < α)
    (hmono : ∀ u, ⟪φ₁ u - φ₁ z₀, u - z₀⟫_ℝ ≤ -α * ‖u - z₀‖ ^ 2)
    (B : Matrix (Fin D) (Fin M) ℝ) (hW : IsStandardBrownianVec W P) :
    ∃ X : ℝ → Ω → EuclideanSpace ℝ (Fin D), SolvesAdditiveSDE ξ φ₁ B W P X :=
  exists_solvesAdditiveSDE hξ_meas hξ hξW hφ₁ hα (dissipative_of_monotone hα hmono) B hW

/-- **Sharp `L²` dissipativity moment bound** for any `SolvesAdditiveSDE` solution `X`:
`∫ ω, ‖X t ω - z₀‖ ^ 2 ∂P ≤ exp (-α * t) * ∫ ω, ‖ξ ω - z₀‖ ^ 2 ∂P +`
`(2 * b + Matrix.trace (Bᵀ * B)) * ((1 - exp (-α * t)) / α)`. -/
theorem integral_norm_sub_sq_le_of_solvesAdditiveSDE
    {P : Measure Ω} {W : ℝ → Ω → EuclideanSpace ℝ (Fin M)}
    {ξ : Ω → EuclideanSpace ℝ (Fin D)} (hξ_meas : Measurable ξ) (hξ : MemLp ξ 2 P)
    (hξW : IndepFun ξ (fun ω (t : ℝ) ↦ W t ω) P)
    {φ₁ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} (hφ₁ : LocallyLipschitz φ₁)
    {z₀ : EuclideanSpace ℝ (Fin D)} {α b : ℝ} (hα : 0 < α)
    (hdissip : ∀ u, ⟪φ₁ u, u - z₀⟫_ℝ ≤ -(α / 2) * ‖u - z₀‖ ^ 2 + b)
    {B : Matrix (Fin D) (Fin M) ℝ} (hW : IsStandardBrownianVec W P)
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin D)} (hX : SolvesAdditiveSDE ξ φ₁ B W P X)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, ‖X t ω - z₀‖ ^ 2 ∂P ≤
      Real.exp (-α * t) * ∫ ω, ‖ξ ω - z₀‖ ^ 2 ∂P +
        (2 * b + Matrix.trace (Bᵀ * B)) * ((1 - Real.exp (-α * t)) / α) := by
  obtain ⟨X₀, hX₀, hX₀_l2⟩ := truncation_limit_solves_and_l2 hξ_meas hξ hξW hφ₁ hα hdissip B hW
  have hae : ∀ᵐ ω ∂P, X t ω = X₀ t ω := by
    filter_upwards [ae_eq_of_solvesAdditiveSDE hφ₁ .rfl hX hX₀] with ω hω
    exact hω t ht
  rw [integral_congr_ae (hae.mono fun ω hω ↦ by rw [hω])]
  exact (hX₀_l2 t ht).2

/-- **Centered (`z₀ = 0`) sharp `L²` moment bound** for `SolvesAdditiveSDE`. -/
theorem integral_norm_sq_le_of_solvesAdditiveSDE
    {P : Measure Ω} {W : ℝ → Ω → EuclideanSpace ℝ (Fin M)}
    {ξ : Ω → EuclideanSpace ℝ (Fin D)} (hξ_meas : Measurable ξ) (hξ : MemLp ξ 2 P)
    (hξW : IndepFun ξ (fun ω (t : ℝ) ↦ W t ω) P)
    {φ₁ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} (hφ₁ : LocallyLipschitz φ₁)
    {α b : ℝ} (hα : 0 < α)
    (hdissip : ∀ u, ⟪φ₁ u, u⟫_ℝ ≤ -(α / 2) * ‖u‖ ^ 2 + b)
    {B : Matrix (Fin D) (Fin M) ℝ} (hW : IsStandardBrownianVec W P)
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin D)} (hX : SolvesAdditiveSDE ξ φ₁ B W P X)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, ‖X t ω‖ ^ 2 ∂P ≤
      Real.exp (-α * t) * ∫ ω, ‖ξ ω‖ ^ 2 ∂P +
        (2 * b + Matrix.trace (Bᵀ * B)) * ((1 - Real.exp (-α * t)) / α) := by
  simpa using integral_norm_sub_sq_le_of_solvesAdditiveSDE (z₀ := 0) hξ_meas hξ hξW hφ₁ hα
    (fun u ↦ by simpa using hdissip u) hW hX ht

/-- `L²` integrability (`MemLp (X t) 2 P`) for any `SolvesAdditiveSDE` solution with locally
Lipschitz `b`-dissipative drift and initial data `ξ ∈ L²(P)` independent of `W`. -/
theorem memLp_two_of_solvesAdditiveSDE
    {P : Measure Ω} {W : ℝ → Ω → EuclideanSpace ℝ (Fin M)}
    {ξ : Ω → EuclideanSpace ℝ (Fin D)} (hξ_meas : Measurable ξ) (hξ : MemLp ξ 2 P)
    (hξW : IndepFun ξ (fun ω (t : ℝ) ↦ W t ω) P)
    {φ₁ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} (hφ₁ : LocallyLipschitz φ₁)
    {z₀ : EuclideanSpace ℝ (Fin D)} {α b : ℝ} (hα : 0 < α)
    (hdissip : ∀ u, ⟪φ₁ u, u - z₀⟫_ℝ ≤ -(α / 2) * ‖u - z₀‖ ^ 2 + b)
    {B : Matrix (Fin D) (Fin M) ℝ} (hW : IsStandardBrownianVec W P)
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin D)} (hX : SolvesAdditiveSDE ξ φ₁ B W P X)
    {t : ℝ} (ht : 0 ≤ t) : MemLp (X t) 2 P := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  obtain ⟨X₀, hX₀, hX₀_l2⟩ := truncation_limit_solves_and_l2 hξ_meas hξ hξW hφ₁ hα hdissip B hW
  have hX₀_mem : MemLp (X₀ t) 2 P := by
    have heq : X₀ t = fun ω ↦ (X₀ t ω - z₀) + z₀ := by ext ω i; simp
    rw [heq]; exact (hX₀_l2 t ht).1.add (memLp_const z₀)
  have hae : ∀ᵐ ω ∂P, X₀ t ω = X t ω := by
    filter_upwards [ae_eq_of_solvesAdditiveSDE hφ₁ .rfl hX₀ hX] with ω hω
    exact hω t ht
  exact hX₀_mem.ae_eq hae

/-- `L²` integrability (`MemLp (X t) 2 P`) for any `SolvesAdditiveSDE` solution with globally
strongly anti-monotone locally Lipschitz drift and arbitrary `ξ ∈ L²(P)` (without requiring
independence of `ξ` from `W`). -/
theorem memLp_two_of_solvesAdditiveSDE_of_monotone
    {P : Measure Ω} {W : ℝ → Ω → EuclideanSpace ℝ (Fin M)}
    {ξ : Ω → EuclideanSpace ℝ (Fin D)} (hξ : MemLp ξ 2 P)
    {φ₁ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} (hφ₁ : LocallyLipschitz φ₁)
    {α : ℝ} (hα : 0 < α)
    (hmono : ∀ u v, ⟪φ₁ u - φ₁ v, u - v⟫_ℝ ≤ -α * ‖u - v‖ ^ 2)
    {B : Matrix (Fin D) (Fin M) ℝ} (hW : IsStandardBrownianVec W P)
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin D)} (hX : SolvesAdditiveSDE ξ φ₁ B W P X)
    {t : ℝ} (ht : 0 ≤ t) : MemLp (X t) 2 P := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let ξ₀ : Ω → EuclideanSpace ℝ (Fin D) := fun _ ↦ 0
  have hξ₀_ind : IndepFun ξ₀ (fun ω (s : ℝ) ↦ W s ω) P :=
    indepFun_const_left (0 : EuclideanSpace ℝ (Fin D)) _
  obtain ⟨X₀, hX₀⟩ := exists_solvesAdditiveSDE_of_monotone (z₀ := 0) measurable_const
    (memLp_const 0) hξ₀_ind hφ₁ hα (fun u ↦ hmono u 0) B hW
  have hX₀_mem : MemLp (X₀ t) 2 P := memLp_two_of_solvesAdditiveSDE (z₀ := 0) measurable_const
    (memLp_const 0) hξ₀_ind hφ₁ hα (dissipative_of_monotone hα (fun u ↦ hmono u 0)) hW hX₀ ht
  have hae := norm_sub_le_exp_of_solvesAdditiveSDE hφ₁.continuous hmono hX hX₀
  have h_diff_mem : MemLp (fun ω ↦ X t ω - X₀ t ω) 2 P := by
    refine ((hξ.const_smul (Real.exp (-α * t))).norm).mono'
      ((hX.measurable_eval t).sub (hX₀.measurable_eval t)).aestronglyMeasurable ?_
    filter_upwards [hae] with ω hω
    simpa [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ξ₀] using hω t ht
  have heq : X t = fun ω ↦ (X t ω - X₀ t ω) + X₀ t ω := by ext ω i; simp
  rw [heq]; exact h_diff_mem.add hX₀_mem

end TruncationAndExistence

end Papers.arxiv_2403_19587

end
end
