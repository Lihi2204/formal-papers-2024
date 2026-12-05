module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Galligo, Joseph Najnudel, Truong Vu,
   "Anti-concentration applied to roots of randomized derivatives of polynomials",
   arXiv:2404.12472, https://arxiv.org/abs/2404.12472, DOI: https://doi.org/10.1214/24-ejp1180.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.GammaAntiConcentration
public import Papers.arxiv_2404_12472.Models

import Mathlib.Analysis.PSeries
import Mathlib.Probability.Moments.SubGaussian

/-!
# Shared Convergence, Independence, and Borel--Cantelli Helpers

This module provides shared probability and measure-theoretic lemmas used in the almost-sure
convergence proofs for both the usual (`UsualConvergence`) and circular (`CircularConvergence`)
randomized derivative models of Galligo--Najnudel--Vu (`arXiv:2404.12472`):

1. **Product and disjoint-block independence (`indepFun_prod_of_indepFun`,
   `iIndepFun_indepFun_prod_set`)**:
   if `X` is independent of `(Y₁, Y₂)` and `Y₁` is independent of `Y₂`, then `(X, Y₁)` is
   independent of `Y₂`; specialized to a random configuration `X` independent of an `iIndepFun`
   weight array `Y` split across disjoint index subsets `S` and `T`.
2. **Minimum-modulus boundedness (`exists_min_norm_le_of_tendsto_usualBaseMeasure`)**:
   any convergent sequence of empirical probability measures `μ_n → μ` on `ℂ` eventually places a
   positive fraction of mass inside a fixed closed ball, bounding `min_k ‖Z n k‖`.
3. **Triangular-array empirical weak convergence (`tendsto_usualBaseMeasure_ae_of_iIndepFun`)**:
   if each row `(Z n k)_{k ≤ n}` consists of i.i.d. random variables with law
   `μ : ProbabilityMeasure ℂ`, then the empirical measures converge weakly to `μ` almost surely via
   Hoeffding's inequality, Borel--Cantelli, and the countable `C_c^∞(ℂ, ℝ)` test family.
4. **Polynomial-tail maximum Borel--Cantelli and error squeezing
   (`measure_sup_norm_gt_le_of_hasPolyTail`, `tsum_ennreal_ofReal_rpow_neg_two_ne_top`,
   `tendsto_zero_ae_of_bounded_minNorm`)**:
   union-bound tail bounds on `max_k ‖Z₀ n k‖` under `HasPolyTail`, `ENNReal` inverse-square
   summability, and countable-truncation Borel--Cantelli convergence to `0`.

## Main declarations

* `Papers.arxiv_2404_12472.indepFun_prod_of_indepFun`
* `Papers.arxiv_2404_12472.iIndepFun_indepFun_prod_set`
* `Papers.arxiv_2404_12472.exists_min_norm_le_of_tendsto_usualBaseMeasure`
* `Papers.arxiv_2404_12472.tendsto_usualBaseMeasure_ae_of_iIndepFun`
* `Papers.arxiv_2404_12472.measure_sup_norm_gt_le_of_hasPolyTail`
* `Papers.arxiv_2404_12472.tsum_ennreal_ofReal_rpow_neg_two_ne_top`
* `Papers.arxiv_2404_12472.tendsto_zero_ae_of_bounded_minNorm`

## Source correspondence

Supports the proofs of `thm:a.e.converg1stderivative`, `thm:a.e.converg_n_logn_derivative_prop3`,
`thm:a.e.converg_n_logn_derivative_prop5`, `thm:prop7`, `thm:prop8`, and
`thm:a.e.converg_n_logn_derivative_prop9` in
`anti-concentration_randomized_derivative_4.tex`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2404_12472

section IndependenceHelpers

/-- If `X` is independent of `(Y₁, Y₂)` and `Y₁` is independent of `Y₂`, then `(X, Y₁)` is
independent of `Y₂`. -/
theorem indepFun_prod_of_indepFun {Ω E₀ E₁ E₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E₀] [MeasurableSpace E₁] [MeasurableSpace E₂]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → E₀} {Y₁ : Ω → E₁} {Y₂ : Ω → E₂}
    (hX : Measurable X) (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂)
    (h_ind : IndepFun X (fun ω ↦ (Y₁ ω, Y₂ ω)) P)
    (hY_ind : IndepFun Y₁ Y₂ P) :
    IndepFun (fun ω ↦ (X ω, Y₁ ω)) Y₂ P := by
  have hXY₁ : IndepFun X Y₁ P := h_ind.comp measurable_id measurable_fst
  have hmap_R :
      P.map (fun ω ↦ (X ω, (Y₁ ω, Y₂ ω))) =
        (P.map X).prod ((P.map Y₁).prod (P.map Y₂)) := by
    rw [h_ind.map_prod_eq_prod_map_map hX.aemeasurable (hY₁.prodMk hY₂).aemeasurable,
      hY_ind.map_prod_eq_prod_map_map hY₁.aemeasurable hY₂.aemeasurable]
  have hmap_L :
      ((P.map (fun ω ↦ (X ω, Y₁ ω))).prod (P.map Y₂)).map MeasurableEquiv.prodAssoc =
        (P.map X).prod ((P.map Y₁).prod (P.map Y₂)) := by
    rw [hXY₁.map_prod_eq_prod_map_map hX.aemeasurable hY₁.aemeasurable, Measure.prodAssoc_prod]
  have hmap_lhs :
      (P.map (fun ω ↦ ((X ω, Y₁ ω), Y₂ ω))).map MeasurableEquiv.prodAssoc =
        P.map (fun ω ↦ (X ω, (Y₁ ω, Y₂ ω))) := by
    rw [Measure.map_map MeasurableEquiv.prodAssoc.measurable
      ((hX.prodMk hY₁).prodMk hY₂)]
    rfl
  refine (indepFun_iff_map_prod_eq_prod_map_map (hX.prodMk hY₁).aemeasurable
    hY₂.aemeasurable).2 ?_
  exact MeasurableEquiv.prodAssoc.map_measurableEquiv_injective
    (hmap_lhs.trans (hmap_R.trans hmap_L.symm))

/-- If `X` is independent of a mutually independent family `(Y i)_{i}`, and `S, T` are disjoint
index sets, then `(X, (Y i)_{i ∈ S})` is independent of `(Y i)_{i ∈ T}`. -/
theorem iIndepFun_indepFun_prod_set {Ω E₀ ι : Type*} {β : ι → Type*}
    [MeasurableSpace Ω] [MeasurableSpace E₀] [∀ i, MeasurableSpace (β i)]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → E₀} {Y : ∀ i, Ω → β i}
    (hX : Measurable X) (hY : ∀ i, Measurable (Y i))
    (hXY : IndepFun X (fun ω i ↦ Y i ω) P) (hY_ind : iIndepFun Y P)
    {S T : Set ι} (hST : Disjoint S T) :
    IndepFun (fun ω ↦ (X ω, fun i : S ↦ Y i ω)) (fun ω (i : T) ↦ Y i ω) P := by
  let restrictMap : (∀ i, β i) → (∀ i : S, β i.1) × (∀ i : T, β i.1) :=
    fun y ↦ (fun i ↦ y i.1, fun i ↦ y i.1)
  have hres_meas : Measurable restrictMap :=
    (measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1).prodMk
      (measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1)
  refine indepFun_prod_of_indepFun hX
    (measurable_pi_iff.2 fun i ↦ hY i.1) (measurable_pi_iff.2 fun i ↦ hY i.1) ?_ ?_
  · exact hXY.comp measurable_id hres_meas
  · exact hY_ind.indepFun_set S T hST hY

end IndependenceHelpers

section BallCutoffAndWeakConvergence

/-- If empirical measures `usualBaseMeasure (Z (n + 1))` converge weakly to
`μ : ProbabilityMeasure ℂ`, then `min_k ‖Z (n + 2) k‖` is eventually bounded above by some
nonnegative constant `M`. -/
theorem exists_min_norm_le_of_tendsto_usualBaseMeasure
    {Z : (n : ℕ) → Fin n → ℂ} {μ : ProbabilityMeasure ℂ}
    (hconv : Tendsto (fun n : ℕ ↦ usualBaseMeasure (Z (n + 1))) atTop (𝓝 μ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n : ℕ in atTop,
      Finset.univ.inf' Finset.univ_nonempty (fun k : Fin (n + 2) ↦ ‖Z (n + 2) k‖) ≤ M := by
  have _ : IsProbabilityMeasure (μ : Measure ℂ) := μ.prop
  have hUnion : (⋃ k : ℕ, closedBall (0 : ℂ) (k + 1 : ℝ)) = Set.univ := by
    ext z
    simp only [Set.mem_iUnion, mem_closedBall_zero_iff, Set.mem_univ, iff_true]
    obtain ⟨k, hk⟩ := exists_nat_ge ‖z‖
    exact ⟨k, hk.trans (by linarith)⟩
  have hmono : Monotone (fun k : ℕ ↦ closedBall (0 : ℂ) (k + 1 : ℝ)) := by
    intro a b hab
    exact closedBall_subset_closedBall (by exact_mod_cast Nat.add_le_add_right hab 1)
  have htend : Tendsto (fun k : ℕ ↦ (μ : Measure ℂ) (closedBall (0 : ℂ) (k + 1 : ℝ)))
      atTop (𝓝 1) := by
    rw [← measure_univ (μ := (μ : Measure ℂ)), ← hUnion]
    exact tendsto_measure_iUnion_atTop hmono
  have hev_k : ∀ᶠ k : ℕ in atTop,
      (1 / 2 : ℝ≥0∞) ≤ (μ : Measure ℂ) (closedBall (0 : ℂ) (k + 1 : ℝ)) :=
    htend.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ≥0∞) < 1))
  obtain ⟨k₀, hk₀⟩ := hev_k.exists
  let R : ℝ := (k₀ + 1 : ℝ)
  let χFun : ℂ → ℝ := fun z ↦ max 0 (min 1 (R + 1 - ‖z‖))
  have hχ_cont : Continuous χFun :=
    continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))
  have hχ_bd : ∀ z w : ℂ, |χFun z - χFun w| ≤ 1 := fun z w ↦ by
    have hmem : ∀ u : ℂ, χFun u ∈ Set.Icc (0 : ℝ) 1 := fun u ↦
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    rw [abs_le]
    exact ⟨by linarith [(hmem z).1, (hmem w).2], by linarith [(hmem z).2, (hmem w).1]⟩
  let χ : BoundedContinuousFunction ℂ ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨χFun, hχ_cont⟩ 1 fun z w ↦ by
      simpa only [Real.dist_eq, ContinuousMap.coe_mk] using hχ_bd z w
  have hχ_ge : (1 / 2 : ℝ) ≤ ∫ z, χ z ∂(μ : Measure ℂ) := by
    have hpt1 : ∀ z ∈ closedBall (0 : ℂ) R, (1 : ℝ) ≤ χ z := fun z hz ↦ by
      have hnz : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
      change 1 ≤ max 0 (min 1 (R + 1 - ‖z‖))
      exact le_max_of_le_right (le_min le_rfl (by linarith))
    have hpt0 : ∀ z : ℂ, 0 ≤ χ z := fun z ↦ le_max_left _ _
    have hint_χ : Integrable χ (μ : Measure ℂ) := χ.integrable _
    calc (1 / 2 : ℝ)
        ≤ (μ : Measure ℂ).real (closedBall (0 : ℂ) R) := by
            rw [measureReal_def]
            have hhalf : (1 / 2 : ℝ) = ((1 / 2 : ℝ≥0∞)).toReal := by norm_num
            rw [hhalf]
            exact ENNReal.toReal_mono (measure_ne_top _ _) hk₀
      _ = ∫ _ in closedBall (0 : ℂ) R, (1 : ℝ) ∂(μ : Measure ℂ) := by
            rw [setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ ∫ z in closedBall (0 : ℂ) R, χ z ∂(μ : Measure ℂ) :=
            setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hint_χ.integrableOn
              measurableSet_closedBall hpt1
      _ ≤ ∫ z, χ z ∂(μ : Measure ℂ) :=
            setIntegral_le_integral hint_χ (ae_of_all _ hpt0)
  have hconv2 : Tendsto (fun n : ℕ ↦ usualBaseMeasure (Z (n + 2))) atTop (𝓝 μ) :=
    hconv.comp (tendsto_add_atTop_nat 1)
  have hint_conv :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv2) χ
  have hev_pos : ∀ᶠ n : ℕ in atTop, 0 < ∫ z, χ z ∂(usualBaseMeasure (Z (n + 2)) : Measure ℂ) :=
    hint_conv.eventually (lt_mem_nhds (by linarith))
  refine ⟨R + 1, by positivity, ?_⟩
  filter_upwards [hev_pos] with n hn_pos
  rw [integral_usualBaseMeasure] at hn_pos
  have hn_inv : (0 : ℝ) < ((n + 2 : ℕ) : ℝ)⁻¹ := by positivity
  have hsum_pos : 0 < ∑ k : Fin (n + 2), χ (Z (n + 2) k) :=
    (mul_pos_iff_of_pos_left hn_inv).mp hn_pos
  have hex_k : ∃ k : Fin (n + 2), 0 < χ (Z (n + 2) k) := by
    by_contra hno
    push Not at hno
    have hle : ∑ k : Fin (n + 2), χ (Z (n + 2) k) ≤ 0 :=
      Finset.sum_nonpos fun k _ ↦ hno k
    linarith
  obtain ⟨k, hk⟩ := hex_k
  have hnorm_le : ‖Z (n + 2) k‖ ≤ R + 1 := by
    by_contra hgt
    push Not at hgt
    have h0 : χ (Z (n + 2) k) = 0 := by
      change max 0 (min 1 (R + 1 - ‖Z (n + 2) k‖)) = 0
      rw [max_eq_left (min_le_of_right_le (by linarith))]
    linarith
  exact (Finset.inf'_le (fun j : Fin (n + 2) ↦ ‖Z (n + 2) j‖) (Finset.mem_univ k)).trans hnorm_le

private lemma tendsto_integral_usualBaseMeasure_ae_of_iIndepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (μ : ProbabilityMeasure ℂ) (Z : (n : ℕ) → Fin (n + 1) → Ω → ℂ)
    (hZ_meas : ∀ n k, Measurable (Z n k))
    (hZ_ind : ∀ n, iIndepFun (Z n) P)
    (hZ_law : ∀ n k, HasLaw (Z n k) (μ : Measure ℂ) P)
    (f : BoundedContinuousFunction ℂ ℝ) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ ∫ z, f z ∂(usualBaseMeasure (fun k ↦ Z n k ω) : Measure ℂ))
      atTop (𝓝 (∫ z, f z ∂(μ : Measure ℂ))) := by
  let _ : IsProbabilityMeasure (μ : Measure ℂ) := μ.prop
  let M : ℝ := ‖f‖
  have hM_nn : 0 ≤ M := norm_nonneg f
  have hf_mem : ∀ z : ℂ, f z ∈ Set.Icc (-M) M := fun z ↦
    abs_le.mp (f.norm_coe_le_norm z)
  let m : ℝ := ∫ z, f z ∂(μ : Measure ℂ)
  have hbc (q : ℕ) :
      ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
        |∫ z, f z ∂(usualBaseMeasure (fun k ↦ Z n k ω) : Measure ℂ) - m| <
          1 / ((q : ℝ) + 1) := by
    let ε : ℝ := 1 / ((q : ℝ) + 1)
    have hε : 0 < ε := by positivity
    by_cases hM0 : M = 0
    · refine Eventually.of_forall fun ω ↦ Eventually.of_forall fun n ↦ ?_
      have hf0 : ∀ z : ℂ, f z = 0 := fun z ↦ by
        have h := hf_mem z
        rw [hM0, neg_zero] at h
        linarith [h.1, h.2]
      have hm0 : m = 0 := by simp [m, hf0]
      rw [integral_usualBaseMeasure]
      simp only [hf0, hm0, Finset.sum_const_zero, mul_zero, sub_self, abs_zero]
      exact hε
    · have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
      let r : ℝ := ε ^ 2 / (2 * M ^ 2)
      have hr_pos : 0 < r := by positivity
      let s : ℕ → Set Ω := fun n ↦
        {ω | ε ≤ |∫ z, f z ∂(usualBaseMeasure (fun k ↦ Z n k ω) : Measure ℂ) - m|}
      have hterm (n : ℕ) :
          P (s n) ≤ ENNReal.ofReal (2 * Real.exp (-r * ((n : ℝ) + 1))) := by
        let Y : Fin (n + 1) → Ω → ℝ := fun k ω ↦ f (Z n k ω) - m
        have hY_meas : ∀ k, Measurable (Y k) := fun k ↦
          (f.continuous.measurable.comp (hZ_meas n k)).sub measurable_const
        have hY_ind : iIndepFun Y P :=
          (hZ_ind n).comp (fun _ z ↦ f z - m) fun _ ↦ f.continuous.measurable.sub measurable_const
        have hsubG_pos : ∀ k : Fin (n + 1), HasSubgaussianMGF (Y k) (‖M‖₊ ^ 2 : ℝ≥0) P := by
          intro k
          have hint_eq : P[fun ω ↦ f (Z n k ω)] = m := by
            dsimp only [m]
            rw [← (hZ_law n k).map_eq,
              integral_map (hZ_meas n k).aemeasurable f.continuous.aestronglyMeasurable]
          have hsub := hasSubgaussianMGF_of_mem_Icc (μ := P) (X := fun ω ↦ f (Z n k ω))
            (a := -M) (b := M) (f.continuous.measurable.comp (hZ_meas n k)).aemeasurable
            (Eventually.of_forall fun ω ↦ hf_mem (Z n k ω))
          have hpar : (‖M - -M‖₊ / 2) ^ 2 = (‖M‖₊ ^ 2 : ℝ≥0) := by
            ext
            simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm,
              Real.norm_eq_abs, abs_of_nonneg hM_nn]
            have h2M : |M - -M| = 2 * M := by
              rw [sub_neg_eq_add, ← two_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * M)]
            rw [h2M]
            ring
          simpa only [Y, hint_eq, hpar] using hsub
        have hsubG_neg : ∀ k : Fin (n + 1), HasSubgaussianMGF (-Y k) (‖M‖₊ ^ 2 : ℝ≥0) P :=
          fun k ↦ (hsubG_pos k).neg
        have hsum_eq : ∀ ω : Ω,
            ∫ z, f z ∂(usualBaseMeasure (fun k ↦ Z n k ω) : Measure ℂ) - m =
              ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k : Fin (n + 1), Y k ω := fun ω ↦ by
          rw [integral_usualBaseMeasure]
          have h1 : ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ _k : Fin (n + 1), m = m := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [Nat.cast_add_one_ne_zero n]
          rw [← h1]
          simp only [Y, Finset.sum_sub_distrib]
          ring
        have hsub_union : s n ⊆
            {ω | ((n + 1 : ℕ) : ℝ) * ε ≤ ∑ k : Fin (n + 1), Y k ω} ∪
              {ω | ((n + 1 : ℕ) : ℝ) * ε ≤ ∑ k : Fin (n + 1), (-Y k) ω} := by
          intro ω hω
          simp only [s, Set.mem_ofPred_eq, Set.mem_union, hsum_eq] at hω ⊢
          have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
          have hle : ((n + 1 : ℕ) : ℝ) * ε ≤ |∑ k : Fin (n + 1), Y k ω| := by
            calc ((n + 1 : ℕ) : ℝ) * ε
                ≤ ((n + 1 : ℕ) : ℝ) * |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k : Fin (n + 1), Y k ω| :=
                  mul_le_mul_of_nonneg_left hω hn1.le
              _ = ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ)⁻¹ * |∑ k : Fin (n + 1), Y k ω|) := by
                  rw [abs_mul, abs_inv, abs_of_pos hn1]
              _ = |∑ k : Fin (n + 1), Y k ω| := mul_inv_cancel_left₀ hn1.ne' _
          rcases le_abs.mp hle with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (by simpa only [Finset.sum_neg_distrib, Pi.neg_apply] using h2)
        have hc_sum : ((∑ _i : Fin (n + 1), (‖M‖₊ ^ 2 : ℝ≥0) : ℝ≥0) : ℝ) =
            ((n + 1 : ℕ) : ℝ) * M ^ 2 := by
          simp [abs_of_nonneg hM_nn]
        have hexp_eq :
            -((n + 1 : ℕ) * ε) ^ 2 / (2 * ((∑ _i : Fin (n + 1), (‖M‖₊ ^ 2 : ℝ≥0) : ℝ≥0) : ℝ)) =
              -r * ((n : ℝ) + 1) := by
          rw [hc_sum]
          dsimp only [r]
          have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          push_cast
          field_simp [hn1_ne, hM_pos.ne']
        have hp1 : P.real {ω | ((n + 1 : ℕ) : ℝ) * ε ≤ ∑ k : Fin (n + 1), Y k ω} ≤
            Real.exp (-r * ((n : ℝ) + 1)) := by
          have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hY_ind
            (c := fun _ ↦ (‖M‖₊ ^ 2 : ℝ≥0)) (s := Finset.univ)
            (fun k _ ↦ hsubG_pos k) (ε := ((n + 1 : ℕ) : ℝ) * ε) (by positivity)
          exact hhoeff.trans_eq (congrArg Real.exp hexp_eq)
        have hp2 : P.real {ω | ((n + 1 : ℕ) : ℝ) * ε ≤ ∑ k : Fin (n + 1), (-Y k) ω} ≤
            Real.exp (-r * ((n : ℝ) + 1)) := by
          have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
            (hY_ind.comp (fun _ x ↦ -x) fun _ ↦ measurable_neg)
            (c := fun _ ↦ (‖M‖₊ ^ 2 : ℝ≥0)) (s := Finset.univ)
            (fun k _ ↦ hsubG_neg k) (ε := ((n + 1 : ℕ) : ℝ) * ε) (by positivity)
          exact (le_of_eq (by rfl)).trans (hhoeff.trans_eq (congrArg Real.exp hexp_eq))
        have htot_real : P.real (s n) ≤ 2 * Real.exp (-r * ((n : ℝ) + 1)) := by
          calc P.real (s n)
              ≤ P.real ({ω | ((n + 1 : ℕ) : ℝ) * ε ≤ ∑ k : Fin (n + 1), Y k ω} ∪
                  {ω | ((n + 1 : ℕ) : ℝ) * ε ≤ ∑ k : Fin (n + 1), (-Y k) ω}) :=
                measureReal_mono hsub_union
            _ ≤ P.real {ω | ((n + 1 : ℕ) : ℝ) * ε ≤ ∑ k : Fin (n + 1), Y k ω} +
                  P.real {ω | ((n + 1 : ℕ) : ℝ) * ε ≤ ∑ k : Fin (n + 1), (-Y k) ω} :=
                measureReal_union_le _ _
            _ ≤ Real.exp (-r * ((n : ℝ) + 1)) + Real.exp (-r * ((n : ℝ) + 1)) :=
                add_le_add hp1 hp2
            _ = 2 * Real.exp (-r * ((n : ℝ) + 1)) := (two_mul _).symm
        exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2 htot_real
      have hsum_real : Summable fun n : ℕ ↦ 2 * Real.exp (-r * ((n : ℝ) + 1)) := by
        have heq : (fun n : ℕ ↦ 2 * Real.exp (-r * ((n : ℝ) + 1))) =
            fun n : ℕ ↦ (2 * Real.exp (-r)) * (Real.exp (-r)) ^ n := by
          funext n
          rw [mul_add, mul_one, Real.exp_add, ← Real.exp_nat_mul,
            show -r * (n : ℝ) = (n : ℝ) * -r by ring]
          ring
        rw [heq]
        exact (summable_geometric_of_lt_one (Real.exp_pos _).le
          (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _
      have htsum_ne : ∑' n : ℕ, P (s n) ≠ ⊤ := by
        have hle : ∑' n : ℕ, P (s n) ≤
            ∑' n : ℕ, ENNReal.ofReal (2 * Real.exp (-r * ((n : ℝ) + 1))) :=
          tsum_le_tsum hterm
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum_real] at hle
        exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
      filter_upwards [ae_eventually_notMem htsum_ne] with ω hω
      filter_upwards [hω] with n hn
      simpa only [s, Set.mem_ofPred_eq, not_le] using hn
  filter_upwards [ae_all_iff.mpr hbc] with ω hω
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨q, hq⟩ := exists_nat_one_div_lt hδ
  filter_upwards [hω q] with n hn
  rw [Real.dist_eq]
  exact hn.trans hq

/-- **Triangular-array empirical weak convergence on `ℂ`**: if for each `n`, `(Z n k)_{k ≤ n}`
are i.i.d. random variables with law `μ : ProbabilityMeasure ℂ`, then
`usualBaseMeasure (Z n · ω)` converges weakly to `μ` almost surely. -/
theorem tendsto_usualBaseMeasure_ae_of_iIndepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (μ : ProbabilityMeasure ℂ) (Z : (n : ℕ) → Fin (n + 1) → Ω → ℂ)
    (hZ_meas : ∀ n k, Measurable (Z n k))
    (hZ_ind : ∀ n, iIndepFun (Z n) P)
    (hZ_law : ∀ n k, HasLaw (Z n k) (μ : Measure ℂ) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ usualBaseMeasure (fun k ↦ Z n k ω)) atTop (𝓝 μ) := by
  obtain ⟨Φ, _, hΦ⟩ :=
    MeasureTheory.exists_countable_smoothCompactSupport_tendsto_probabilityMeasure
  have hall : ∀ m : ℕ, ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ ∫ z, Φ m z ∂(usualBaseMeasure (fun k ↦ Z n k ω) : Measure ℂ))
      atTop (𝓝 (∫ z, Φ m z ∂(μ : Measure ℂ))) :=
    fun m ↦ tendsto_integral_usualBaseMeasure_ae_of_iIndepFun μ Z hZ_meas hZ_ind hZ_law
      (Φ m).toBoundedContinuousFunction
  filter_upwards [ae_all_iff.mpr hall] with ω hω
  exact (hΦ atTop (fun n ↦ usualBaseMeasure (fun k ↦ Z n k ω)) μ).2 hω

end BallCutoffAndWeakConvergence

section PolyTailAndBorelCantelli

/-- Union-bound polynomial tail estimate for the row maximum `max_k ‖Z₀ n k‖` at threshold
`n ^ B` when `B ≥ 3 / c`. -/
theorem measure_sup_norm_gt_le_of_hasPolyTail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℂ} {c B : ℝ} (hμ : HasPolyTail μ c)
    (hB : 3 / c ≤ B) (Z₀ : (n : ℕ) → Fin n → Ω → ℂ)
    (hZ_meas : ∀ n k, Measurable (Z₀ n k))
    (hZ_law : ∀ n k, HasLaw (Z₀ n k) μ P) :
    ∃ C_T : ℝ, 0 < C_T ∧ ∀ (n : ℕ) (hn : 2 ≤ n),
      P {ω | (n : ℝ) ^ B < Finset.univ.sup' (⟨⟨0, by omega⟩, Finset.mem_univ _⟩)
          fun k : Fin n ↦ ‖Z₀ n k ω‖} ≤
        ENNReal.ofReal (C_T * (n : ℝ) ^ (-2 : ℝ)) := by
  obtain ⟨C_T, hC_T, htail⟩ := hμ.measure_gt_le
  have hc : 0 < c := hμ.c_pos
  have hB_nn : 0 ≤ B := le_trans (by positivity) hB
  refine ⟨C_T, hC_T, fun n hn ↦ ?_⟩
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0 : ℝ) < n := by positivity
  have hR : 1 ≤ (n : ℝ) ^ B := Real.one_le_rpow hn1 hB_nn
  have hunion :
      {ω | (n : ℝ) ^ B < Finset.univ.sup' Finset.univ_nonempty fun k : Fin n ↦ ‖Z₀ n k ω‖} ⊆
        ⋃ k : Fin n, {ω | (n : ℝ) ^ B < ‖Z₀ n k ω‖} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Finset.lt_sup'_iff, Finset.mem_univ, true_and] at hω
    exact Set.mem_iUnion.mpr hω
  refine (measure_mono hunion).trans ((measure_iUnion_le _).trans ?_)
  have hterm (k : Fin n) : P {ω | (n : ℝ) ^ B < ‖Z₀ n k ω‖} ≤
      ENNReal.ofReal (C_T * ((n : ℝ) ^ B) ^ (-c)) := by
    have hpre : {ω | (n : ℝ) ^ B < ‖Z₀ n k ω‖} = Z₀ n k ⁻¹' {z : ℂ | (n : ℝ) ^ B < ‖z‖} := rfl
    have hset : MeasurableSet {z : ℂ | (n : ℝ) ^ B < ‖z‖} :=
      measurableSet_lt measurable_const measurable_norm
    rw [hpre, ← Measure.map_apply (hZ_meas n k) hset, (hZ_law n k).map_eq]
    exact htail ((n : ℝ) ^ B) hR
  calc ∑' k : Fin n, P {ω | (n : ℝ) ^ B < ‖Z₀ n k ω‖}
      = ∑ k : Fin n, P {ω | (n : ℝ) ^ B < ‖Z₀ n k ω‖} := tsum_fintype _
    _ ≤ ∑ _k : Fin n, ENNReal.ofReal (C_T * ((n : ℝ) ^ B) ^ (-c)) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = ENNReal.ofReal ((n : ℝ) * (C_T * ((n : ℝ) ^ B) ^ (-c))) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    _ ≤ ENNReal.ofReal (C_T * (n : ℝ) ^ (-2 : ℝ)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : ((n : ℝ) ^ B) ^ (-c) = (n : ℝ) ^ (-(B * c)) := by
          rw [← Real.rpow_mul hn0.le]; congr 1; ring
        have h2 : (n : ℝ) * ((n : ℝ) ^ (-(B * c))) = (n : ℝ) ^ (1 - B * c) := by
          calc (n : ℝ) * ((n : ℝ) ^ (-(B * c)))
              = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(B * c)) := by rw [Real.rpow_one]
            _ = (n : ℝ) ^ (1 + -(B * c)) := (Real.rpow_add hn0 1 _).symm
            _ = (n : ℝ) ^ (1 - B * c) := rfl
        have h3 : 1 - B * c ≤ (-2 : ℝ) := by
          have hBc : 3 ≤ B * c := (div_le_iff₀ hc).mp hB
          linarith
        rw [h1, show (n : ℝ) * (C_T * (n : ℝ) ^ (-(B * c))) =
          C_T * ((n : ℝ) * (n : ℝ) ^ (-(B * c))) by ring, h2]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 h3) hC_T.le

/-- `ENNReal` summability (`≠ ⊤`) for `C * (n + 2) ^ (-2)`. -/
theorem tsum_ennreal_ofReal_rpow_neg_two_ne_top {C : ℝ} (hC : 0 ≤ C) :
    ∑' n : ℕ, ENNReal.ofReal (C * ((n + 2 : ℕ) : ℝ) ^ (-2 : ℝ)) ≠ ⊤ := by
  have hs0 : Summable fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℝ))⁻¹ :=
    Real.summable_nat_rpow_inv.2 one_lt_two
  have hs1 : Summable fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) ^ (-2 : ℝ) := by
    have hshift := (summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℝ))⁻¹) 2).2 hs0
    refine hshift.congr fun n ↦ ?_
    exact (Real.rpow_neg (Nat.cast_nonneg _) (y := 2)).symm
  have hs2 : Summable fun n : ℕ ↦ C * ((n + 2 : ℕ) : ℝ) ^ (-2 : ℝ) := hs1.mul_left C
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hs2]
  exact ENNReal.ofReal_ne_top

/-- Countable-truncation Borel--Cantelli lemma: if `minNorm n ω` is a.s. eventually bounded by
some `M : ℕ`, and for every `M : ℕ` there exists `K > 0` such that the bad event
`{ω | minNorm n ω ≤ M ∧ K * log (n + 2) / (n + 2) ≤ E n ω}` has finite `ENNReal` sum, then
`E n ω → 0` almost surely (for nonnegative `E`). -/
theorem tendsto_zero_ae_of_bounded_minNorm
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E minNorm : ℕ → Ω → ℝ} (hE_nn : ∀ n ω, 0 ≤ E n ω)
    (hmin : ∀ᵐ ω ∂P, ∃ M : ℕ, ∀ᶠ n : ℕ in atTop, minNorm n ω ≤ (M : ℝ))
    (hbc : ∀ M : ℕ, ∃ K : ℝ, 0 < K ∧
      ∑' n : ℕ, P {ω | minNorm n ω ≤ (M : ℝ) ∧
        K * Real.log (n + 2 : ℕ) / (n + 2 : ℕ) ≤ E n ω} ≠ ⊤) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ E n ω) atTop (𝓝 0) := by
  choose K hK_pos hsum using hbc
  have hnot_bad : ∀ M : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      ¬ (minNorm n ω ≤ (M : ℝ) ∧ K M * Real.log (n + 2 : ℕ) / (n + 2 : ℕ) ≤ E n ω) :=
    fun M ↦ ae_eventually_notMem (hsum M)
  have hlog_div : ∀ M : ℕ,
      Tendsto (fun n : ℕ ↦ K M * Real.log (n + 2 : ℕ) / (n + 2 : ℕ)) atTop (𝓝 0) := by
    intro M
    have h0 : Tendsto (fun n : ℕ ↦ Real.log n / n) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ ↦ Real.log (n + 2 : ℕ) / (n + 2 : ℕ)) atTop (𝓝 0) :=
      h0.comp (tendsto_add_atTop_nat 2)
    simpa only [mul_div_assoc, mul_zero] using h2.const_mul (K M)
  filter_upwards [hmin, ae_all_iff.mpr hnot_bad] with ω ⟨M, hω_min⟩ hω_nb
  refine squeeze_zero' (Eventually.of_forall fun n ↦ hE_nn n ω) ?_ (hlog_div M)
  filter_upwards [hω_min, hω_nb M] with n hn_min hn_nb
  by_contra hlt
  push Not at hlt
  exact hn_nb ⟨hn_min, hlt.le⟩

end PolyTailAndBorelCantelli

end Papers.arxiv_2404_12472
