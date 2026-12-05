module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Purevdorj Tuvaandorj, "A Combinatorial
   Central Limit Theorem for Stratified Randomization", arXiv:2402.14764,
   https://arxiv.org/abs/2402.14764. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import Papers.arxiv_2402_14764.SteinCoupling
public import Papers.arxiv_2402_14764.SteinMethod
public import Papers.arxiv_2402_14764.StratifiedPermutation

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities

/-!
# Combinatorial Central Limit Theorem for Stratified Randomization

Formalizes Section 2 and Appendix B of Purevdorj Tuvaandorj's paper on the combinatorial central
limit theorem for stratified randomization, under standard Lean axioms:

1. **Theorem 2.1 (`combinatorialCLT_conditional`, `combinatorialCLT_cdf_conditional`,
   `combinatorialCLT_ae`)**: conditional and almost-sure combinatorial central limit theorems for
   the standardized stratified permutation statistic `stratifiedPermStat` under the Lindeberg-type
   condition `stratifiedLindebergSum (a r) ε → 0`.
2. **Remarks 2.2(1)–(6)**:
   - Remark 2.2(1): single-stratum specialization (`motoo_single_stratum_clt`);
   - Remark 2.2(3): divergence of the stratified permutation group cardinality
     (`card_stratifiedPerm_tendsto_atTop`);
   - Remark 2.2(4): Lyapunov sufficient condition (`stratifiedLindebergSum_le_lyapunov`,
     `combinatorialCLT_of_lyapunov`);
   - Remark 2.2(5): convergence in probability via subsequencing (`combinatorialCLT_inMeasure`);
   - Remark 2.2(6): double centering, variance factorization, and third-moment Lyapunov bound for
     rank-one product arrays `bilinearProductArray`
     (`isCenteredStratifiedArray_bilinearProductArray`, `stratifiedArrayVar_bilinearProductArray`,
     `stratifiedLindebergSum_bilinearProductArray_le`).
3. **Corollary 2.3 and Appendix B (`vectorBilinearStat`, `vectorBilinearCov`,
   `vectorBilinearCLT_of_fourth_moment`, `vectorBilinearCLT_of_max_bound`)**: multivariate
   asymptotic normality of vector bilinear stratified permutation statistics under fourth-moment or
   uniform-negligibility conditions.
-/

@[expose] public section

namespace Papers.arxiv_2402_14764

open Filter MeasureTheory ProbabilityTheory Set Finset WithLp
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology MatrixOrder

/-! ### Section 1: Theorem 2.1 (Combinatorial CLT for Stratified Randomization) -/

private lemma stratifiedArrayVar_nonneg {S : ℕ} {n : Fin S → ℕ}
    (a : (s : Fin S) → Fin (n s) → Fin (n s) → ℝ) : 0 ≤ stratifiedArrayVar a := by
  rw [stratifiedArrayVar_def]
  refine Finset.sum_nonneg fun s _ ↦ ?_
  rcases eq_or_ne (n s) 0 with h0 | h0
  · simp [h0]
  · have h1 : (1 : ℝ) ≤ (n s : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
    exact mul_nonneg (inv_nonneg.mpr (by linarith))
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Nonnegativity of the stratified Lindeberg remainder sum. -/
theorem stratifiedLindebergSum_nonneg {S : ℕ} {n : Fin S → ℕ}
    (a : (s : Fin S) → Fin (n s) → Fin (n s) → ℝ) (ε : ℝ) :
    0 ≤ stratifiedLindebergSum a ε := by
  rw [stratifiedLindebergSum_def]
  exact mul_nonneg (inv_nonneg.mpr (stratifiedArrayVar_nonneg a)) (Finset.sum_nonneg fun s _ ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ by split_ifs <;> positivity))

/-- Antitonicity of `stratifiedLindebergSum` with respect to the truncation threshold `ε`. -/
theorem stratifiedLindebergSum_antitone {S : ℕ} {n : Fin S → ℕ}
    (a : (s : Fin S) → Fin (n s) → Fin (n s) → ℝ) :
    Antitone (stratifiedLindebergSum a) := by
  intro ε₁ ε₂ hε
  rw [stratifiedLindebergSum_def, stratifiedLindebergSum_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg _))) (inv_nonneg.mpr (stratifiedArrayVar_nonneg a))
  by_cases h2 : ε₂ < (Real.sqrt (stratifiedArrayVar a))⁻¹ * |a s i j|
  · simp [lt_of_le_of_lt hε h2, h2]
  · simp only [h2, ↓reduceIte]; split_ifs <;> positivity

/-- Stein operator convergence for the standardized stratified permutation statistic under the
Lindeberg condition. -/
theorem combinatorialCLT_stein_tendsto
    {S : ℕ → ℕ} {n : (r : ℕ) → Fin (S r) → ℕ}
    {a : (r : ℕ) → (s : Fin (S r)) → Fin (n r s) → Fin (n r s) → ℝ}
    (hS : ∀ r, 1 ≤ S r) (hn : ∀ r s, 2 ≤ n r s)
    (hcent : ∀ r, IsCenteredStratifiedArray (a r))
    (hσ : ∀ r, 0 < stratifiedArrayVar (a r))
    (hlind : ∀ ε : ℝ, 0 < ε → Tendsto (fun r ↦ stratifiedLindebergSum (a r) ε) atTop (𝓝 0))
    {h : ℝ → ℝ} {M : ℝ} (hM : ∀ y, |h y| ≤ M) {L : ℝ≥0} (hL : LipschitzWith L h) :
    Tendsto (fun r ↦
      ∫ perm, (deriv (steinSolution h) (stratifiedPermStat (a r) perm) -
        stratifiedPermStat (a r) perm * steinSolution h (stratifiedPermStat (a r) perm))
        ∂(uniformStratifiedPermMeasure (n r))) atTop (𝓝 0) := by
  have hh_cont : Continuous h := hL.continuous
  have hM_nonneg : 0 ≤ M := (abs_nonneg (h 0)).trans (hM 0)
  have hcent_bdd : ∀ y, |steinCentered h y| ≤ 2 * M := fun y ↦ by
    rw [steinCentered_def]
    have hmean : |steinMean h| ≤ M := by
      rw [steinMean_def, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ((integral_mono
        (Integrable.of_bound hh_cont.aestronglyMeasurable M
          (ae_of_all _ fun z ↦ by simpa only [Real.norm_eq_abs] using hM z)).norm
        (integrable_const M)
        (fun z ↦ by simpa only [Real.norm_eq_abs] using hM z)).trans_eq (by simp))
    linarith [abs_sub (h y) (steinMean h), hM y]
  let M₀ : ℝ := 2 * (2 * M)
  let L₀ : ℝ := (steinDerivLipConst M L : ℝ)
  have hM₀ : 0 ≤ M₀ := by positivity
  have hL₀ : 0 ≤ L₀ := (steinDerivLipConst M L).coe_nonneg
  have hg_deriv : ∀ x, HasDerivAt (steinSolution h) (deriv (steinSolution h) x) x := fun x ↦ by
    have hd := hasDerivAt_steinSolution hh_cont hM x; rwa [hd.deriv]
  have hg_lip : ∀ x y, |deriv (steinSolution h) x - deriv (steinSolution h) y| ≤ L₀ * |x - y| :=
    fun x y ↦ by
      simpa only [Real.dist_eq] using (lipschitzWith_deriv_steinSolution hM hL).dist_le_mul x y
  rw [Metric.tendsto_nhds]
  intro η hη
  let C_lip : ℝ := 56 * L₀ + 1
  have hC_lip : 0 < C_lip := by positivity
  let ε : ℝ := η / (2 * C_lip)
  have hε : 0 < ε := by positivity
  have h_second : 56 * L₀ * ε < η / 2 := by
    have hlt : 56 * L₀ < C_lip := by simp [C_lip]
    have heq : C_lip * ε = η / 2 := by dsimp [ε]; field_simp [hC_lip.ne']
    nlinarith
  let C_lind : ℝ := 384 * M₀ + 1
  have hC_lind : 0 < C_lind := by positivity
  filter_upwards [(hlind ε hε).eventually
    (Metric.ball_mem_nhds 0 (by positivity : 0 < η / (2 * C_lind)))] with r hr
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (stratifiedLindebergSum_nonneg (a r) ε)] at hr
  rw [Real.dist_eq, sub_zero]
  have h_first : 384 * M₀ * stratifiedLindebergSum (a r) ε < η / 2 := by
    have hlt : 384 * M₀ < C_lind := by simp [C_lind]
    have heq : C_lind * (η / (2 * C_lind)) = η / 2 := by field_simp [hC_lind.ne']
    nlinarith [stratifiedLindebergSum_nonneg (a r) ε]
  have hbound := stein_coupling_bound (hS r) (hn r) (hcent r) (hσ r) hg_deriv hM₀ hL₀ hε
    (abs_deriv_steinSolution_le hh_cont hcent_bdd) hg_lip
  linarith

/-- **Theorem 2.1 (distributional form)**: given sequences of doubly centered stratified arrays
with positive variance satisfying the Lindeberg condition, `stratifiedPermStat (a r)` converges
in distribution under `uniformStratifiedPermMeasure (n r)` to
`ProbabilityTheory.gaussianReal 0 1`. -/
theorem combinatorialCLT_conditional
    {S : ℕ → ℕ} {n : (r : ℕ) → Fin (S r) → ℕ}
    {a : (r : ℕ) → (s : Fin (S r)) → Fin (n r s) → Fin (n r s) → ℝ}
    (hS : ∀ r, 1 ≤ S r) (hn : ∀ r s, 2 ≤ n r s)
    (hcent : ∀ r, IsCenteredStratifiedArray (a r))
    (hσ : ∀ r, 0 < stratifiedArrayVar (a r))
    (hlind : ∀ ε : ℝ, 0 < ε → Tendsto (fun r ↦ stratifiedLindebergSum (a r) ε) atTop (𝓝 0)) :
    MeasureTheory.TendstoInDistribution
      (fun r (perm : StratifiedPerm (n r)) ↦ stratifiedPermStat (a r) perm) Filter.atTop
      (id : ℝ → ℝ) (fun r ↦ uniformStratifiedPermMeasure (n r))
      (ProbabilityTheory.gaussianReal 0 1) := by
  let _ : ∀ r, MeasurableSpace (StratifiedPerm (n r)) :=
    fun r ↦ instMeasurableSpaceStratifiedPerm (n r)
  let _ : ∀ r, IsProbabilityMeasure (uniformStratifiedPermMeasure (n r)) :=
    fun r ↦ instIsProbabilityMeasureUniformStratifiedPermMeasure (n r)
  refine tendstoInDistribution_of_stein
    (fun r ↦ (measurable_of_countable (stratifiedPermStat (a r))).aemeasurable) ?_
  rintro h ⟨M, hM⟩ ⟨L, hL⟩
  exact combinatorialCLT_stein_tendsto hS hn hcent hσ hlind hM hL

/-- **Theorem 2.1 (conditional CDF form, Eq. 2.1)**: under the assumptions of
`combinatorialCLT_conditional`, `P^π(T^π ≤ t) → Φ(t)` for every `t ∈ ℝ`. -/
theorem combinatorialCLT_cdf_conditional
    {S : ℕ → ℕ} {n : (r : ℕ) → Fin (S r) → ℕ}
    {a : (r : ℕ) → (s : Fin (S r)) → Fin (n r s) → Fin (n r s) → ℝ}
    (hS : ∀ r, 1 ≤ S r) (hn : ∀ r s, 2 ≤ n r s)
    (hcent : ∀ r, IsCenteredStratifiedArray (a r))
    (hσ : ∀ r, 0 < stratifiedArrayVar (a r))
    (hlind : ∀ ε : ℝ, 0 < ε → Tendsto (fun r ↦ stratifiedLindebergSum (a r) ε) atTop (𝓝 0))
    (t : ℝ) :
    Tendsto (fun r ↦
      (uniformStratifiedPermMeasure (n r)).real
        {perm : StratifiedPerm (n r) | stratifiedPermStat (a r) perm ≤ t})
      atTop (𝓝 (standardNormalCdf t)) := by
  let _ : ∀ r, MeasurableSpace (StratifiedPerm (n r)) :=
    fun r ↦ instMeasurableSpaceStratifiedPerm (n r)
  let _ : ∀ r, IsProbabilityMeasure (uniformStratifiedPermMeasure (n r)) :=
    fun r ↦ instIsProbabilityMeasureUniformStratifiedPermMeasure (n r)
  have hmeas : ∀ r, Measurable (stratifiedPermStat (a r)) :=
    fun r ↦ measurable_of_countable _
  have hlim := tendsto_measureReal_Iic_standardNormal_of_stein
    (fun r ↦ (uniformStratifiedPermMeasure (n r)).map (stratifiedPermStat (a r)))
    (fun h ⟨M, hM⟩ ⟨L, hL⟩ ↦ by
      have hh_cont : Continuous h := hL.continuous
      have hop_cont :
          Continuous (fun x : ℝ ↦ deriv (steinSolution h) x - x * steinSolution h x) := by
        simp_rw [deriv_steinSolution_sub_mul hh_cont hM]
        exact hh_cont.sub continuous_const
      refine (combinatorialCLT_stein_tendsto hS hn hcent hσ hlind hM hL).congr fun r ↦ ?_
      rw [integral_map (hmeas r).aemeasurable hop_cont.aestronglyMeasurable]) t
  refine hlim.congr fun r ↦ ?_
  rw [map_measureReal_apply (hmeas r) measurableSet_Iic]
  rfl

/-- **Theorem 2.1 (almost-sure form, Eq. 2.1)**: on an ambient probability space `(Ω, P)`, if
`S r ω ≥ 1`, `∀ s, 2 ≤ n r ω s`, `IsCenteredStratifiedArray (a r ω)`, and
`0 < stratifiedArrayVar (a r ω)` hold almost surely for all `r`, and the stratified Lindeberg sum
converges to `0` almost surely for every `ε > 0`, then `P^π(T^π ≤ t) → Φ(t)` for every `t ∈ ℝ`
almost surely. -/
theorem combinatorialCLT_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : ℕ → Ω → ℕ} {n : (r : ℕ) → (ω : Ω) → Fin (S r ω) → ℕ}
    {a : (r : ℕ) → (ω : Ω) → (s : Fin (S r ω)) → Fin (n r ω s) → Fin (n r ω s) → ℝ}
    (hS : ∀ r, ∀ᵐ ω ∂P, 1 ≤ S r ω)
    (hn : ∀ r, ∀ᵐ ω ∂P, ∀ s, 2 ≤ n r ω s)
    (hcent : ∀ r, ∀ᵐ ω ∂P, IsCenteredStratifiedArray (a r ω))
    (hσ : ∀ r, ∀ᵐ ω ∂P, 0 < stratifiedArrayVar (a r ω))
    (hlind : ∀ ε : ℝ, 0 < ε →
      ∀ᵐ ω ∂P, Tendsto (fun r ↦ stratifiedLindebergSum (a r ω) ε) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ,
      Tendsto (fun r ↦
        (uniformStratifiedPermMeasure (n r ω)).real
          {perm : StratifiedPerm (n r ω) | stratifiedPermStat (a r ω) perm ≤ t})
        atTop (𝓝 (standardNormalCdf t)) := by
  have hS_all : ∀ᵐ ω ∂P, ∀ r, 1 ≤ S r ω := ae_all_iff.mpr hS
  have hn_all : ∀ᵐ ω ∂P, ∀ r s, 2 ≤ n r ω s := ae_all_iff.mpr hn
  have hcent_all : ∀ᵐ ω ∂P, ∀ r, IsCenteredStratifiedArray (a r ω) := ae_all_iff.mpr hcent
  have hσ_all : ∀ᵐ ω ∂P, ∀ r, 0 < stratifiedArrayVar (a r ω) := ae_all_iff.mpr hσ
  have hq_all : ∀ᵐ ω ∂P, ∀ q : {q : ℚ // 0 < q},
      Tendsto (fun r ↦ stratifiedLindebergSum (a r ω) (q : ℝ)) atTop (𝓝 0) :=
    ae_all_iff.mpr fun q ↦ hlind (q : ℝ) (by exact_mod_cast q.2)
  filter_upwards [hS_all, hn_all, hcent_all, hσ_all, hq_all] with ω hSω hnω hcentω hσω hqω
  have hlindω : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun r ↦ stratifiedLindebergSum (a r ω) ε) atTop (𝓝 0) := by
    intro ε hε
    obtain ⟨q, hq_pos, hq_lt⟩ := exists_rat_btwn hε
    have hq_pos' : 0 < q := by exact_mod_cast hq_pos
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hqω ⟨q, hq_pos'⟩)
      (fun r ↦ stratifiedLindebergSum_nonneg (a r ω) ε)
      (fun r ↦ stratifiedLindebergSum_antitone (a r ω) hq_lt.le)
  exact combinatorialCLT_cdf_conditional hSω hnω hcentω hσω hlindω

/-! ### Section 2: Remarks 2.2(1)–(6) -/

/-- **Remark 2.2(1) (Motoo 1956 single-stratum combinatorial CLT)**: specialization of
Theorem 2.1 to `S r = 1` with stratum size `n r`. -/
theorem motoo_single_stratum_clt
    {n : ℕ → ℕ} {a : (r : ℕ) → Fin (n r) → Fin (n r) → ℝ}
    (hn : ∀ r, 2 ≤ n r)
    (hcol : ∀ r j, ∑ i : Fin (n r), a r i j = 0)
    (hrow : ∀ r i, ∑ j : Fin (n r), a r i j = 0)
    (hvar_pos : ∀ r, 0 < ((n r : ℝ) - 1)⁻¹ * ∑ i : Fin (n r), ∑ j : Fin (n r), (a r i j) ^ 2)
    (hlind : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun r ↦
        (((n r : ℝ) - 1)⁻¹ * ∑ i : Fin (n r), ∑ j : Fin (n r), (a r i j) ^ 2)⁻¹ *
          ((n r : ℝ)⁻¹ * ∑ i : Fin (n r), ∑ j : Fin (n r),
            if ε < (Real.sqrt (((n r : ℝ) - 1)⁻¹ *
              ∑ i' : Fin (n r), ∑ j' : Fin (n r), (a r i' j') ^ 2))⁻¹ * |a r i j|
            then (a r i j) ^ 2 else 0)) atTop (𝓝 0))
    (t : ℝ) :
    Tendsto (fun r ↦
      (uniformStratifiedPermMeasure (fun _ : Fin 1 ↦ n r)).real
        {perm : StratifiedPerm (fun _ : Fin 1 ↦ n r) |
          (∑ i : Fin (n r), a r i (perm 0 i)) /
            Real.sqrt (((n r : ℝ) - 1)⁻¹ *
              ∑ i : Fin (n r), ∑ j : Fin (n r), (a r i j) ^ 2) ≤ t})
      atTop (𝓝 (standardNormalCdf t)) := by
  let S' : ℕ → ℕ := fun _ ↦ 1
  let n' : (r : ℕ) → Fin (S' r) → ℕ := fun r _ ↦ n r
  let a' : (r : ℕ) → (s : Fin (S' r)) → Fin (n' r s) → Fin (n' r s) → ℝ := fun r _ ↦ a r
  have hvar_eq : ∀ r, stratifiedArrayVar (a' r) =
      ((n r : ℝ) - 1)⁻¹ * ∑ i : Fin (n r), ∑ j : Fin (n r), (a r i j) ^ 2 := by
    intro r
    rw [stratifiedArrayVar_def, Fin.sum_univ_one]
  have hstat_eq : ∀ r (perm : StratifiedPerm (n' r)),
      stratifiedPermStat (a' r) perm =
        (∑ i : Fin (n r), a r i (perm 0 i)) /
          Real.sqrt (((n r : ℝ) - 1)⁻¹ * ∑ i : Fin (n r), ∑ j : Fin (n r), (a r i j) ^ 2) := by
    intro r perm
    rw [stratifiedPermStat_def, Fin.sum_univ_one, hvar_eq]
  have hclt := combinatorialCLT_cdf_conditional (S := S') (n := n') (a := a')
    (fun _ ↦ le_rfl) (fun r _ ↦ hn r)
    (fun r ↦ ⟨fun _ j ↦ hcol r j, fun _ i ↦ hrow r i⟩)
    (fun r ↦ by rw [hvar_eq]; exact hvar_pos r)
    (fun ε hε ↦ (hlind ε hε).congr fun r ↦ by
      rw [stratifiedLindebergSum_def, Fin.sum_univ_one, hvar_eq]) t
  refine hclt.congr fun r ↦ ?_
  congr 1; ext perm
  change stratifiedPermStat (a' r) perm ≤ t ↔ _; rw [hstat_eq r perm]; exact Iff.rfl

/-- **Remark 2.2(3)**: when every stratum has size `n r s ≥ 2` and total sample size
`∑ s, n r s → ∞`, the stratified permutation group cardinality `|𝕊_n| = ∏ s, n_s!` tends to
infinity. -/
theorem card_stratifiedPerm_tendsto_atTop
    {S : ℕ → ℕ} {n : (r : ℕ) → Fin (S r) → ℕ}
    (hn : ∀ r s, 2 ≤ n r s)
    (hN : Tendsto (fun r ↦ ∑ s : Fin (S r), n r s) atTop atTop) :
    Tendsto (fun r ↦ Fintype.card (StratifiedPerm (n r))) atTop atTop := by
  rw [tendsto_atTop] at hN ⊢
  intro B
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hN (2 * B))
  refine eventually_atTop.mpr ⟨R, fun r hr ↦ ?_⟩
  have h1 := sum_le_two_mul_sum_sub (hn r)
  have h2 := sum_sub_le_card_stratifiedPerm (hn r)
  have h3 := hR r hr
  omega

/-- **Remark 2.2(4) (Lyapunov bound, Eq. 2.2)**: for any `δ > 0`, `ε > 0`, and array with
`0 < stratifiedArrayVar a`, the stratified Lindeberg remainder is bounded by the `(2 + δ)`-th
Lyapunov sum times `ε ^ (-δ)`. -/
theorem stratifiedLindebergSum_le_lyapunov {S : ℕ} {n : Fin S → ℕ}
    (a : (s : Fin S) → Fin (n s) → Fin (n s) → ℝ)
    (hσ : 0 < stratifiedArrayVar a) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    stratifiedLindebergSum a ε ≤
      ε ^ (-δ) * (stratifiedArrayVar a) ^ (-(1 + δ / 2)) *
        ∑ s : Fin S, (n s : ℝ)⁻¹ * ∑ i : Fin (n s), ∑ j : Fin (n s), |a s i j| ^ (2 + δ) := by
  rw [stratifiedLindebergSum_def]
  set σ2 : ℝ := stratifiedArrayVar a
  set σ : ℝ := Real.sqrt σ2
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hσ
  have hrpow_id : σ2⁻¹ * (ε ^ (-δ) * σ ^ (-δ)) = ε ^ (-δ) * σ2 ^ (-(1 + δ / 2)) := by
    have h1 : σ2⁻¹ = σ2 ^ (-1 : ℝ) := (Real.rpow_neg_one σ2).symm
    have h2 : σ ^ (-δ) = σ2 ^ (-(δ / 2)) := by
      rw [show σ = σ2 ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow σ2, ← Real.rpow_mul hσ.le]
      congr 1; ring
    rw [h1, h2, ← mul_assoc, mul_comm (σ2 ^ (-1 : ℝ)), mul_assoc, ← Real.rpow_add hσ]
    congr 2; ring
  have hfactor : ∀ s : Fin S,
      (n s : ℝ)⁻¹ * (ε ^ (-δ) * σ ^ (-δ) *
        ∑ i : Fin (n s), ∑ j : Fin (n s), |a s i j| ^ (2 + δ)) =
      (ε ^ (-δ) * σ ^ (-δ)) *
        ((n s : ℝ)⁻¹ * ∑ i : Fin (n s), ∑ j : Fin (n s), |a s i j| ^ (2 + δ)) :=
    fun s ↦ by ring
  calc σ2⁻¹ * ∑ s : Fin S, (n s : ℝ)⁻¹ * ∑ i : Fin (n s), ∑ j : Fin (n s),
        (if ε < σ⁻¹ * |a s i j| then (a s i j) ^ 2 else 0)
      ≤ σ2⁻¹ * ∑ s : Fin S, (n s : ℝ)⁻¹ * ∑ i : Fin (n s), ∑ j : Fin (n s),
          (ε ^ (-δ) * σ ^ (-δ) * |a s i j| ^ (2 + δ)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
            (inv_nonneg.mpr (Nat.cast_nonneg _))) (inv_nonneg.mpr hσ.le)
        split_ifs with hgt
        · have hratio : 1 ≤ ε⁻¹ * σ⁻¹ * |a s i j| := by
            have hlt : 1 < ε⁻¹ * (σ⁻¹ * |a s i j|) := by
              rw [← div_eq_inv_mul]; exact (one_lt_div hε).mpr hgt
            linarith [mul_assoc ε⁻¹ σ⁻¹ |a s i j|]
          have hrpow1 : 1 ≤ (ε⁻¹ * σ⁻¹ * |a s i j|) ^ δ := Real.one_le_rpow hratio hδ.le
          have hrpow_split :
              (ε⁻¹ * σ⁻¹ * |a s i j|) ^ δ = ε ^ (-δ) * σ ^ (-δ) * |a s i j| ^ δ := by
            rw [Real.mul_rpow (by positivity) (abs_nonneg _),
              Real.mul_rpow (by positivity) (by positivity),
              Real.inv_rpow hε.le, Real.inv_rpow hσ_pos.le,
              Real.rpow_neg hε.le, Real.rpow_neg hσ_pos.le]
          calc (a s i j) ^ 2 = |a s i j| ^ (2 : ℝ) * 1 := by
                rw [mul_one, ← sq_abs]; norm_cast
            _ ≤ |a s i j| ^ (2 : ℝ) * (ε ^ (-δ) * σ ^ (-δ) * |a s i j| ^ δ) := by
                refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (abs_nonneg _) _)
                rwa [← hrpow_split]
            _ = ε ^ (-δ) * σ ^ (-δ) * (|a s i j| ^ (2 : ℝ) * |a s i j| ^ δ) := by ring
            _ = ε ^ (-δ) * σ ^ (-δ) * |a s i j| ^ (2 + δ) := by
                rw [← Real.rpow_add' (abs_nonneg _) (by positivity)]
        · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hε.le _) (Real.rpow_nonneg hσ_pos.le _))
            (Real.rpow_nonneg (abs_nonneg _) _)
    _ = (σ2⁻¹ * (ε ^ (-δ) * σ ^ (-δ))) *
          ∑ s : Fin S, (n s : ℝ)⁻¹ * ∑ i : Fin (n s), ∑ j : Fin (n s), |a s i j| ^ (2 + δ) := by
        simp_rw [← Finset.mul_sum, hfactor, ← Finset.mul_sum]
        ring
    _ = ε ^ (-δ) * σ2 ^ (-(1 + δ / 2)) *
          ∑ s : Fin S, (n s : ℝ)⁻¹ * ∑ i : Fin (n s), ∑ j : Fin (n s), |a s i j| ^ (2 + δ) := by
        rw [hrpow_id]

/-- **Remark 2.2(4) (Lyapunov CLT)**: if the `(2 + δ)`-th Lyapunov sum converges to `0` for some
`δ > 0`, then Theorem 2.1 applies. -/
theorem combinatorialCLT_of_lyapunov
    {S : ℕ → ℕ} {n : (r : ℕ) → Fin (S r) → ℕ}
    {a : (r : ℕ) → (s : Fin (S r)) → Fin (n r s) → Fin (n r s) → ℝ}
    (hS : ∀ r, 1 ≤ S r) (hn : ∀ r s, 2 ≤ n r s)
    (hcent : ∀ r, IsCenteredStratifiedArray (a r))
    (hσ : ∀ r, 0 < stratifiedArrayVar (a r))
    {δ : ℝ} (hδ : 0 < δ)
    (hlyap : Tendsto (fun r ↦
      (stratifiedArrayVar (a r)) ^ (-(1 + δ / 2)) *
        ∑ s : Fin (S r), (n r s : ℝ)⁻¹ * ∑ i : Fin (n r s), ∑ j : Fin (n r s),
          |a r s i j| ^ (2 + δ)) atTop (𝓝 0)) :
    MeasureTheory.TendstoInDistribution
      (fun r (perm : StratifiedPerm (n r)) ↦ stratifiedPermStat (a r) perm) Filter.atTop
      (id : ℝ → ℝ) (fun r ↦ uniformStratifiedPermMeasure (n r))
      (ProbabilityTheory.gaussianReal 0 1) := by
  refine combinatorialCLT_conditional hS hn hcent hσ fun ε hε ↦ ?_
  have hrhs : Tendsto (fun r ↦
      ε ^ (-δ) * ((stratifiedArrayVar (a r)) ^ (-(1 + δ / 2)) *
        ∑ s : Fin (S r), (n r s : ℝ)⁻¹ * ∑ i : Fin (n r s), ∑ j : Fin (n r s),
          |a r s i j| ^ (2 + δ))) atTop (𝓝 0) := by
    simpa using hlyap.const_mul (ε ^ (-δ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
    (fun r ↦ stratifiedLindebergSum_nonneg (a r) ε)
    (fun r ↦ by
      simpa only [mul_assoc] using stratifiedLindebergSum_le_lyapunov (a r) (hσ r) hε hδ)

/-- **Remark 2.2(5) (convergence in probability via subsequencing, Eq. 2.2')**: if the structural
assumptions hold almost surely, the conditional CDFs are measurable random variables, and the
Lindeberg remainder converges to `0` in probability for every `ε > 0`, then
`P^π(T^π ≤ t) → Φ(t)` in probability for every `t ∈ ℝ`. -/
theorem combinatorialCLT_inMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : ℕ → Ω → ℕ} {n : (r : ℕ) → (ω : Ω) → Fin (S r ω) → ℕ}
    {a : (r : ℕ) → (ω : Ω) → (s : Fin (S r ω)) → Fin (n r ω s) → Fin (n r ω s) → ℝ}
    (hS : ∀ r, ∀ᵐ ω ∂P, 1 ≤ S r ω)
    (hn : ∀ r, ∀ᵐ ω ∂P, ∀ s, 2 ≤ n r ω s)
    (hcent : ∀ r, ∀ᵐ ω ∂P, IsCenteredStratifiedArray (a r ω))
    (hσ : ∀ r, ∀ᵐ ω ∂P, 0 < stratifiedArrayVar (a r ω))
    (hlind : ∀ ε : ℝ, 0 < ε →
      TendstoInMeasure P (fun r ω ↦ stratifiedLindebergSum (a r ω) ε) atTop (fun _ ↦ 0))
    (t : ℝ)
    (hF_meas : ∀ r, AEStronglyMeasurable
      (fun ω ↦ (uniformStratifiedPermMeasure (n r ω)).real
        {perm : StratifiedPerm (n r ω) | stratifiedPermStat (a r ω) perm ≤ t}) P) :
    TendstoInMeasure P
      (fun r ω ↦ (uniformStratifiedPermMeasure (n r ω)).real
        {perm : StratifiedPerm (n r ω) | stratifiedPermStat (a r ω) perm ≤ t})
      atTop (fun _ ↦ standardNormalCdf t) := by
  let F : ℕ → Ω → ℝ := fun r ω ↦ (uniformStratifiedPermMeasure (n r ω)).real
    {perm : StratifiedPerm (n r ω) | stratifiedPermStat (a r ω) perm ≤ t}
  let term : ℕ → Ω → ℕ → ℝ := fun r ω k ↦
    (2 : ℝ)⁻¹ ^ (k + 1) * min 1 (stratifiedLindebergSum (a r ω) (((k + 1 : ℕ) : ℝ)⁻¹))
  let L : ℕ → Ω → ℝ := fun r ω ↦ ∑' k : ℕ, term r ω k
  have hterm_nonneg : ∀ r ω k, 0 ≤ term r ω k := fun r ω k ↦
    mul_nonneg (by positivity) (le_min zero_le_one (stratifiedLindebergSum_nonneg _ _))
  have hterm_le : ∀ r ω k, term r ω k ≤ (2 : ℝ)⁻¹ ^ (k + 1) := fun r ω k ↦
    mul_le_of_le_one_right (by positivity) (min_le_left _ _)
  have hL_summable : ∀ r ω, Summable (term r ω) := fun r ω ↦
    Summable.of_nonneg_of_le (hterm_nonneg r ω) (hterm_le r ω)
      ((summable_geometric_of_lt_one (by positivity) (by norm_num)).comp_injective
        (add_left_injective 1))
  have hL_inMeas : TendstoInMeasure P L atTop (fun _ ↦ 0) := by
    rw [tendstoInMeasure_iff_dist]
    intro η hη
    rw [ENNReal.tendsto_atTop_zero]
    intro δ hδ
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (half_pos hη) (by norm_num : (2 : ℝ)⁻¹ < 1)
    have htail : ∀ r ω, (∑' k : ℕ, term r ω (k + K)) < η / 2 := by
      intro r ω
      have hs2 : Summable (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ K * (2 : ℝ)⁻¹ ^ (k + 1)) :=
        ((summable_geometric_of_lt_one (by positivity) (by norm_num)).comp_injective
          (add_left_injective 1)).mul_left _
      have hsum_eq : (∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1)) = 1 := by
        simp_rw [pow_succ']
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]; norm_num
      calc ∑' k : ℕ, term r ω (k + K)
          ≤ ∑' k : ℕ, (2 : ℝ)⁻¹ ^ K * (2 : ℝ)⁻¹ ^ (k + 1) :=
            ((hL_summable r ω).comp_injective (add_left_injective K)).tsum_le_tsum
              (fun k ↦ (hterm_le r ω (k + K)).trans_eq (by rw [← pow_add]; congr 1; omega)) hs2
        _ = (2 : ℝ)⁻¹ ^ K := by rw [tsum_mul_left, hsum_eq, mul_one]
        _ < η / 2 := hK
    have hsub_union : ∀ r, {ω | η ≤ dist (L r ω) 0} ⊆
        ⋃ k ∈ Finset.range K, {ω | η / (2 * (K + 1 : ℝ)) ≤
          dist (stratifiedLindebergSum (a r ω) (((k + 1 : ℕ) : ℝ)⁻¹)) 0} := by
      intro r ω hω
      simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hω
      rw [abs_of_nonneg (tsum_nonneg (hterm_nonneg r ω))] at hω
      by_contra hnot
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Real.dist_eq, sub_zero, not_exists,
        not_le] at hnot
      have hhead_lt : (∑ k ∈ Finset.range K, term r ω k) ≤ η / 2 := by
        calc ∑ k ∈ Finset.range K, term r ω k
            ≤ ∑ _k ∈ Finset.range K, (η / (2 * (K + 1 : ℝ))) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hk' := hnot k hk
              rw [abs_of_nonneg (stratifiedLindebergSum_nonneg _ _)] at hk'
              exact (mul_le_of_le_one_left (le_min zero_le_one (stratifiedLindebergSum_nonneg _ _))
                (pow_le_one₀ (by positivity) (by norm_num))).trans
                ((min_le_right _ _).trans hk'.le)
          _ = (K : ℝ) * η / (2 * (K + 1 : ℝ)) := by simp [mul_div_assoc']
          _ ≤ η / 2 := by
              rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (K + 1)) zero_lt_two]; nlinarith
      have hsplit := ((hL_summable r ω).sum_add_tsum_nat_add K).symm
      linarith [htail r ω]
    have hk_tendsto : ∀ k : ℕ,
        Tendsto (fun r ↦ P {ω | η / (2 * (K + 1 : ℝ)) ≤
          dist (stratifiedLindebergSum (a r ω) (((k + 1 : ℕ) : ℝ)⁻¹)) 0}) atTop (𝓝 0) :=
      fun k ↦ (tendstoInMeasure_iff_dist.mp (hlind (((k + 1 : ℕ) : ℝ)⁻¹) (by positivity)))
        (η / (2 * (K + 1 : ℝ))) (by positivity)
    have hfin_union : ∀ᶠ r in atTop,
        P (⋃ k ∈ Finset.range K, {ω | η / (2 * (K + 1 : ℝ)) ≤
          dist (stratifiedLindebergSum (a r ω) (((k + 1 : ℕ) : ℝ)⁻¹)) 0}) ≤ δ := by
      rcases eq_or_ne K 0 with rfl | hK0
      · exact Eventually.of_forall fun _ ↦ by simp
      · have hδK : 0 < δ / K := ENNReal.div_pos hδ.ne' (ENNReal.natCast_ne_top K)
        filter_upwards [(eventually_all_finset _).mpr fun k _ ↦
          (hk_tendsto k).eventually (gt_mem_nhds hδK)] with r hr
        calc P (⋃ k ∈ Finset.range K, _)
            ≤ ∑ k ∈ Finset.range K, P _ := measure_biUnion_finset_le _ _
          _ ≤ ∑ _k ∈ Finset.range K, (δ / K) := Finset.sum_le_sum fun k hk ↦ (hr k hk).le
          _ = δ := by
              simp [ENNReal.mul_div_cancel (Nat.cast_ne_zero.mpr hK0) (ENNReal.natCast_ne_top K)]
    obtain ⟨R, hR⟩ := eventually_atTop.mp hfin_union
    exact ⟨R, fun r hr ↦ (measure_mono (hsub_union r)).trans (hR r hr)⟩
  rw [tendstoInMeasure_iff_dist]
  intro η hη
  refine tendsto_of_subseq_tendsto fun φ hφ ↦ ?_
  obtain ⟨ψ, _hψ, hae⟩ := (hL_inMeas.comp hφ).exists_seq_tendsto_ae
  refine ⟨ψ, ?_⟩
  have hclt_sub : ∀ᵐ ω ∂P,
      Tendsto (fun r ↦ (F ∘ φ ∘ ψ) r ω) atTop (𝓝 (standardNormalCdf t)) := by
    have hlind' : ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂P,
        Tendsto (fun r ↦ stratifiedLindebergSum (a (φ (ψ r)) ω) ε) atTop (𝓝 0) := by
      intro ε hε
      filter_upwards [hae] with ω hω
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      have hk_lim : Tendsto (fun r ↦ term (φ (ψ r)) ω k) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hω
          (fun r ↦ hterm_nonneg (φ (ψ r)) ω k)
          (fun r ↦ (hL_summable (φ (ψ r)) ω).le_tsum k (fun j _ ↦ hterm_nonneg (φ (ψ r)) ω j))
      have hmin_lim : Tendsto (fun r ↦
          min 1 (stratifiedLindebergSum (a (φ (ψ r)) ω) (((k + 1 : ℕ) : ℝ)⁻¹))) atTop (𝓝 0) := by
        have hk2 : Tendsto (fun r ↦ (2 : ℝ) ^ (k + 1) * term (φ (ψ r)) ω k) atTop (𝓝 0) := by
          simpa using hk_lim.const_mul ((2 : ℝ) ^ (k + 1))
        refine hk2.congr' (Eventually.of_forall fun r ↦ ?_)
        dsimp [term]; rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul]
      have h1div_lim : Tendsto (fun r ↦
          stratifiedLindebergSum (a (φ (ψ r)) ω) (((k + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) := by
        rw [Metric.tendsto_nhds] at hmin_lim ⊢
        intro δ' hδ'
        filter_upwards [hmin_lim (min δ' 1) (lt_min hδ' zero_lt_one)] with r hr
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_min zero_le_one
          (stratifiedLindebergSum_nonneg _ _))] at hr
        have hlt1 : stratifiedLindebergSum (a (φ (ψ r)) ω) (((k + 1 : ℕ) : ℝ)⁻¹) < 1 := by
          by_contra hge; push Not at hge; rw [min_eq_left hge] at hr; linarith [min_le_right δ' 1]
        rw [min_eq_right hlt1.le] at hr
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (stratifiedLindebergSum_nonneg _ _)]
        exact lt_of_lt_of_le hr (min_le_left _ _)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1div_lim
        (fun r ↦ stratifiedLindebergSum_nonneg _ _)
        (fun r ↦ stratifiedLindebergSum_antitone _ (by simpa [one_div] using hk.le))
    filter_upwards [combinatorialCLT_ae (fun r ↦ hS (φ (ψ r))) (fun r ↦ hn (φ (ψ r)))
      (fun r ↦ hcent (φ (ψ r))) (fun r ↦ hσ (φ (ψ r))) hlind'] with ω hω
    exact hω t
  exact (tendstoInMeasure_iff_dist.mp
    (tendstoInMeasure_of_tendsto_ae (fun r ↦ hF_meas (φ (ψ r))) hclt_sub)) η hη

/-- Within-stratum sample mean `m⁻¹ ∑ i, x i`. -/
noncomputable def bilinearStratumMean {m : ℕ} (x : Fin m → ℝ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, x i

/-- Within-stratum centered scalar variable `x i - bilinearStratumMean x`. -/
noncomputable def stratumCentered {m : ℕ} (x : Fin m → ℝ) (i : Fin m) : ℝ :=
  x i - bilinearStratumMean x

/-- The sum of centered scalar values within a nonempty stratum vanishes. -/
theorem sum_stratumCentered {m : ℕ} (hm : 1 ≤ m) (x : Fin m → ℝ) :
    ∑ i : Fin m, stratumCentered x i = 0 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [stratumCentered, bilinearStratumMean, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hm_ne]
  ring

/-- **Remark 2.2(6) (rank-one bilinear product array)**:
`a_{ij}^s = (b_{si} - b̄_s)(c_{sj} - c̄_s)`. -/
noncomputable def bilinearProductArray {S : ℕ} {n : Fin S → ℕ}
    (b c : (s : Fin S) → Fin (n s) → ℝ) (s : Fin S) (i j : Fin (n s)) : ℝ :=
  stratumCentered (b s) i * stratumCentered (c s) j

/-- Definitional unfolding of `bilinearProductArray`. -/
theorem bilinearProductArray_def {S : ℕ} {n : Fin S → ℕ}
    (b c : (s : Fin S) → Fin (n s) → ℝ) (s : Fin S) (i j : Fin (n s)) :
    bilinearProductArray b c s i j = stratumCentered (b s) i * stratumCentered (c s) j := rfl

/-- `bilinearProductArray b c` is doubly centered whenever every stratum is nonempty. -/
theorem isCenteredStratifiedArray_bilinearProductArray {S : ℕ} {n : Fin S → ℕ}
    (hn : ∀ s, 1 ≤ n s) (b c : (s : Fin S) → Fin (n s) → ℝ) :
    IsCenteredStratifiedArray (bilinearProductArray b c) := by
  refine ⟨fun s j ↦ ?_, fun s i ↦ ?_⟩
  · simp_rw [bilinearProductArray_def, ← Finset.sum_mul, sum_stratumCentered (hn s), zero_mul]
  · simp_rw [bilinearProductArray_def, ← Finset.mul_sum, sum_stratumCentered (hn s), mul_zero]

/-- **Remark 2.2(6) (variance factorization)**: for `a_{ij}^s = b̃_{si} c̃_{sj}`,
`σ_n^2 = ∑_s (n_s - 1)⁻¹ (∑_i b̃_{si}^2) (∑_j c̃_{sj}^2)`. -/
theorem stratifiedArrayVar_bilinearProductArray {S : ℕ} {n : Fin S → ℕ}
    (b c : (s : Fin S) → Fin (n s) → ℝ) :
    stratifiedArrayVar (bilinearProductArray b c) =
      ∑ s : Fin S, ((n s : ℝ) - 1)⁻¹ *
        (∑ i : Fin (n s), (stratumCentered (b s) i) ^ 2) *
        (∑ j : Fin (n s), (stratumCentered (c s) j) ^ 2) := by
  rw [stratifiedArrayVar_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [bilinearProductArray_def, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]

/-- **Remark 2.2(6) (third-moment Lyapunov factorization, Eq. 2.3)**: for
`a_{ij}^s = b̃_{si} c̃_{sj}`, the third-moment Lyapunov sum factors stratumwise and bounds
`stratifiedLindebergSum (bilinearProductArray b c) ε` (D'Haultfœuille–Tuvaandorj 2023 Lemma 4). -/
theorem stratifiedLindebergSum_bilinearProductArray_le {S : ℕ} {n : Fin S → ℕ}
    (b c : (s : Fin S) → Fin (n s) → ℝ)
    (hσ : 0 < stratifiedArrayVar (bilinearProductArray b c)) {ε : ℝ} (hε : 0 < ε) :
    stratifiedLindebergSum (bilinearProductArray b c) ε ≤
      ε⁻¹ * (stratifiedArrayVar (bilinearProductArray b c)) ^ (-(3 / 2 : ℝ)) *
        ∑ s : Fin S, (n s : ℝ)⁻¹ *
          (∑ i : Fin (n s), |stratumCentered (b s) i| ^ 3) *
          (∑ j : Fin (n s), |stratumCentered (c s) j| ^ 3) := by
  have hlyap := stratifiedLindebergSum_le_lyapunov (bilinearProductArray b c) hσ hε zero_lt_one
  have h1 : ε ^ (-(1 : ℝ)) = ε⁻¹ := Real.rpow_neg_one ε
  have h2 : -(1 + (1 : ℝ) / 2) = -(3 / 2 : ℝ) := by norm_num
  have hpow : (2 : ℝ) + 1 = (3 : ℕ) := by norm_num
  rw [h1, h2] at hlyap
  refine hlyap.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp_rw [hpow, Real.rpow_natCast, bilinearProductArray_def, abs_mul, mul_pow,
    ← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]

/-! ### Section 3: Corollary 2.3 and Appendix B (Multivariate Bilinear CLT) -/

/-- Total sample size `N = ∑ s, n s` across all strata. -/
def totalStratumSize {S : ℕ} (n : Fin S → ℕ) : ℕ := ∑ s : Fin S, n s

/-- Positivity of `totalStratumSize n` when `1 ≤ S` and `∀ s, 2 ≤ n s`. -/
theorem totalStratumSize_pos {S : ℕ} {n : Fin S → ℕ} (hS : 1 ≤ S) (hn : ∀ s, 2 ≤ n s) :
    0 < totalStratumSize n := by
  have h2S := two_mul_le_sum_of_two_le hn; dsimp [totalStratumSize]; omega

/-- Within-stratum sample mean of vectors in `EuclideanSpace ℝ (Fin k)`. -/
noncomputable def vecStratumMean {m k : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin k) :=
  ((m : ℝ)⁻¹) • ∑ i : Fin m, x i

/-- Within-stratum centered vector `x i - vecStratumMean x`. -/
noncomputable def vecStratumCentered {m k : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin k))
    (i : Fin m) : EuclideanSpace ℝ (Fin k) :=
  x i - vecStratumMean x

/-- Inner product with `vecStratumCentered` equals scalar `stratumCentered` of inner products. -/
theorem inner_vecStratumCentered {m k : ℕ} (t : EuclideanSpace ℝ (Fin k))
    (x : Fin m → EuclideanSpace ℝ (Fin k)) (i : Fin m) :
    ⟪t, vecStratumCentered x i⟫ = stratumCentered (fun j ↦ ⟪t, x j⟫) i := by
  simp only [vecStratumCentered, vecStratumMean, stratumCentered, bilinearStratumMean,
    inner_sub_right, inner_smul_right, inner_sum]

/-- Vector-valued standardized bilinear stratified permutation statistic
`V^π = N^(-1/2) ∑_{s,i} b̃_{si} c̃_{sπ(i)}` (Corollary 2.3). -/
noncomputable def vectorBilinearStat {S k : ℕ} {n : Fin S → ℕ}
    (b : (s : Fin S) → Fin (n s) → EuclideanSpace ℝ (Fin k))
    (c : (s : Fin S) → Fin (n s) → ℝ) (perm : StratifiedPerm n) :
    EuclideanSpace ℝ (Fin k) :=
  ((totalStratumSize n : ℝ) ^ (-(1 / 2 : ℝ))) •
    ∑ s : Fin S, ∑ i : Fin (n s), stratumCentered (c s) (perm s i) • vecStratumCentered (b s) i

/-- Covariance matrix `Σ_n = N⁻¹ ∑_s (n_s - 1)⁻¹ (∑_i b̃_{si} b̃_{si}ᵀ) (∑_j c̃_{sj}^2)`
(Eq. 2.4). -/
noncomputable def vectorBilinearCov {S k : ℕ} {n : Fin S → ℕ}
    (b : (s : Fin S) → Fin (n s) → EuclideanSpace ℝ (Fin k))
    (c : (s : Fin S) → Fin (n s) → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  fun p q ↦ (totalStratumSize n : ℝ)⁻¹ *
    ∑ s : Fin S, ((n s : ℝ) - 1)⁻¹ *
      (∑ i : Fin (n s), vecStratumCentered (b s) i p * vecStratumCentered (b s) i q) *
      (∑ j : Fin (n s), (stratumCentered (c s) j) ^ 2)

/-- Symmetry of `vectorBilinearCov b c`. -/
theorem vectorBilinearCov_isSymm {S k : ℕ} {n : Fin S → ℕ}
    (b : (s : Fin S) → Fin (n s) → EuclideanSpace ℝ (Fin k))
    (c : (s : Fin S) → Fin (n s) → ℝ) :
    (vectorBilinearCov b c).IsSymm := by
  ext p q
  simp only [Matrix.transpose_apply, vectorBilinearCov]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Hermitian property of `vectorBilinearCov b c`. -/
theorem vectorBilinearCov_isHermitian {S k : ℕ} {n : Fin S → ℕ}
    (b : (s : Fin S) → Fin (n s) → EuclideanSpace ℝ (Fin k))
    (c : (s : Fin S) → Fin (n s) → ℝ) :
    (vectorBilinearCov b c).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (vectorBilinearCov_isSymm b c)

/-- Quadratic form identity (Eq. B.1): for every `t : EuclideanSpace ℝ (Fin k)`,
`⟪t, (vectorBilinearCov b c).toEuclideanLin t⟫ =
N⁻¹ ∑_s (n_s - 1)⁻¹ (∑_i ⟪t, b̃_{si}⟫^2) (∑_j c̃_{sj}^2)`. -/
theorem inner_vectorBilinearCov_toEuclideanLin {S k : ℕ} {n : Fin S → ℕ}
    (b : (s : Fin S) → Fin (n s) → EuclideanSpace ℝ (Fin k))
    (c : (s : Fin S) → Fin (n s) → ℝ) (t : EuclideanSpace ℝ (Fin k)) :
    ⟪t, (vectorBilinearCov b c).toEuclideanLin t⟫ =
      (totalStratumSize n : ℝ)⁻¹ *
        ∑ s : Fin S, ((n s : ℝ) - 1)⁻¹ *
          (∑ i : Fin (n s), ⟪t, vecStratumCentered (b s) i⟫ ^ 2) *
          (∑ j : Fin (n s), (stratumCentered (c s) j) ^ 2) := by
  have hinner_sq : ∀ (s : Fin S) (i : Fin (n s)),
      ⟪t, vecStratumCentered (b s) i⟫ ^ 2 =
        ∑ p : Fin k, ∑ q : Fin k,
          t.ofLp p * ((vecStratumCentered (b s) i).ofLp p *
            (vecStratumCentered (b s) i).ofLp q) * t.ofLp q := by
    intro s i
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sq, Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  simp_rw [hinner_sq]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, vectorBilinearCov, Finset.mul_sum, Finset.sum_mul]
  refine (Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  refine (Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine (Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦
    Finset.sum_congr rfl fun q _ ↦ by ring

/-- Positive semidefiniteness of `vectorBilinearCov b c` when every stratum has `2 ≤ n s`. -/
theorem vectorBilinearCov_posSemidef {S k : ℕ} {n : Fin S → ℕ} (hn : ∀ s, 2 ≤ n s)
    (b : (s : Fin S) → Fin (n s) → EuclideanSpace ℝ (Fin k))
    (c : (s : Fin S) → Fin (n s) → ℝ) :
    (vectorBilinearCov b c).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (vectorBilinearCov_isHermitian b c) fun x ↦ ?_
  let t : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 x
  have heq : star x ⬝ᵥ (vectorBilinearCov b c).mulVec x =
      ⟪t, (vectorBilinearCov b c).toEuclideanLin t⟫ := by
    simp only [t, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      dotProduct, star_trivial, mul_comm]
  rw [heq, inner_vectorBilinearCov_toEuclideanLin]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun s _ ↦ ?_)
  have hns : (1 : ℝ) ≤ (n s : ℝ) := by exact_mod_cast Nat.one_le_of_lt (hn s)
  exact mul_nonneg
    (mul_nonneg (inv_nonneg.mpr (by linarith)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Rayleigh quotient lower bound from minimum eigenvalue bound for a real Hermitian matrix. -/
theorem le_inner_toEuclideanLin_of_le_eigenvalues {k : ℕ}
    {cov : Matrix (Fin k) (Fin k) ℝ} (hcov : cov.IsHermitian) {lam : ℝ}
    (hlam : ∀ i : Fin k, lam ≤ hcov.eigenvalues i) (t : EuclideanSpace ℝ (Fin k)) :
    lam * ‖t‖ ^ 2 ≤ ⟪t, cov.toEuclideanLin t⟫ := by
  let B := hcov.eigenvectorBasis
  let coeff := B.repr t
  have hnorm_sq : ‖t‖ ^ 2 = ∑ i : Fin k, (coeff.ofLp i) ^ 2 := by
    rw [← B.repr.norm_map t, PiLp.norm_sq_eq_of_L2]
    simp [coeff]
  have hrepr : ∑ i : Fin k, coeff.ofLp i • B i = t := B.sum_repr t
  have heig : ∀ j : Fin k, cov.toEuclideanLin (B j) = hcov.eigenvalues j • B j := by
    intro j
    apply PiLp.ext fun p ↦ ?_
    have hmul := congr_fun (hcov.mulVec_eigenvectorBasis j) p
    simpa [Matrix.toLpLin_apply] using hmul
  have hquad : ⟪t, cov.toEuclideanLin t⟫ =
      ∑ i : Fin k, hcov.eigenvalues i * (coeff.ofLp i) ^ 2 := by
    conv_lhs => rw [← hrepr]
    rw [map_sum]
    simp_rw [map_smul, heig, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp [B.orthonormal.1 i, sq]; ring
    · intro j _ hji
      simp [B.orthonormal.2 (Ne.symm hji)]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hnorm_sq, hquad, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hlam i) (sq_nonneg _)

/-- Positive definiteness of a real Hermitian matrix whose eigenvalues are strictly positive. -/
theorem posDef_of_eigenvalues_gt {k : ℕ}
    {cov : Matrix (Fin k) (Fin k) ℝ} (hcov : cov.IsHermitian) {lam : ℝ} (hlam_pos : 0 < lam)
    (hlam : ∀ i : Fin k, lam < hcov.eigenvalues i) : cov.PosDef :=
  hcov.posDef_iff_eigenvalues_pos.mpr fun i ↦ lt_trans hlam_pos (hlam i)

/-- Whitening identity and norm bound (Eq. B.2) for `R⁻¹ = (CFC.sqrt cov)⁻¹`:
`⟪R⁻¹ t, cov (R⁻¹ t)⟫ = ‖t‖^2` and `‖R⁻¹ t‖^2 ≤ lam⁻¹ * ‖t‖^2`. -/
theorem inv_cfc_sqrt_quad_and_norm_sq {k : ℕ}
    {cov : Matrix (Fin k) (Fin k) ℝ} (hcov : cov.IsHermitian) {lam : ℝ} (hlam_pos : 0 < lam)
    (hlam : ∀ i : Fin k, lam < hcov.eigenvalues i) (t : EuclideanSpace ℝ (Fin k)) :
    ⟪((CFC.sqrt cov)⁻¹).toEuclideanLin t,
        cov.toEuclideanLin (((CFC.sqrt cov)⁻¹).toEuclideanLin t)⟫ = ‖t‖ ^ 2 ∧
      ‖((CFC.sqrt cov)⁻¹).toEuclideanLin t‖ ^ 2 ≤ lam⁻¹ * ‖t‖ ^ 2 := by
  have hcov_pd : cov.PosDef := posDef_of_eigenvalues_gt hcov hlam_pos hlam
  let R : Matrix (Fin k) (Fin k) ℝ := CFC.sqrt cov
  have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg cov)
  have hR_sq : R * R = cov :=
    CFC.sqrt_mul_sqrt_self cov (Matrix.nonneg_iff_posSemidef.mpr hcov_pd.posSemidef)
  have hR_unit : IsUnit R := isUnit_of_mul_isUnit_left (by rw [hR_sq]; exact hcov_pd.isUnit)
  have hR_det : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR_unit
  have hRinv_symm : R⁻¹.IsSymm := Matrix.isHermitian_iff_isSymm.mp hR_psd.inv.isHermitian
  have hR_mul_inv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hR_det
  have hRinv_mul : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hR_det
  have hquad : ⟪R⁻¹.toEuclideanLin t, cov.toEuclideanLin (R⁻¹.toEuclideanLin t)⟫ = ‖t‖ ^ 2 := by
    have hadj : ⟪R⁻¹.toEuclideanLin t, cov.toEuclideanLin (R⁻¹.toEuclideanLin t)⟫ =
        ⟪t, ((R⁻¹).transpose * cov * R⁻¹).toEuclideanLin t⟫ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun q _ ↦ Finset.sum_comm).trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun q _ ↦
        Finset.sum_congr rfl fun p _ ↦ by ring
    have hmat : (R⁻¹).transpose * cov * R⁻¹ = 1 := by
      simp [hRinv_symm.eq, ← hR_sq, ← mul_assoc, hRinv_mul, hR_mul_inv]
    rw [hadj, hmat]
    simp [sq]
  refine ⟨hquad, ?_⟩
  have hray := le_inner_toEuclideanLin_of_le_eigenvalues hcov (fun i ↦ (hlam i).le)
    (R⁻¹.toEuclideanLin t)
  rw [hquad] at hray
  calc ‖R⁻¹.toEuclideanLin t‖ ^ 2
      = lam⁻¹ * (lam * ‖R⁻¹.toEuclideanLin t‖ ^ 2) := by field_simp [hlam_pos.ne']
    _ ≤ lam⁻¹ * ‖t‖ ^ 2 := mul_le_mul_of_nonneg_left hray (inv_nonneg.mpr hlam_pos.le)

/-- Auxiliary scalar projection array `a_{ij}^s = N^(-1/2) ⟪u, b̃_{si}⟫ c̃_{sj}` used in the
Cramér–Wold proof of Corollary 2.3 (Appendix B). -/
noncomputable def projectedBilinearArray {S k : ℕ} {n : Fin S → ℕ}
    (b : (s : Fin S) → Fin (n s) → EuclideanSpace ℝ (Fin k))
    (c : (s : Fin S) → Fin (n s) → ℝ) (u : EuclideanSpace ℝ (Fin k))
    (s : Fin S) (i j : Fin (n s)) : ℝ :=
  (totalStratumSize n : ℝ) ^ (-(1 / 2 : ℝ)) *
    ⟪u, vecStratumCentered (b s) i⟫ * stratumCentered (c s) j

/-- `projectedBilinearArray b c u` is doubly centered when `∀ s, 1 ≤ n s`. -/
theorem isCenteredStratifiedArray_projectedBilinearArray {S k : ℕ} {n : Fin S → ℕ}
    (hn : ∀ s, 1 ≤ n s)
    (b : (s : Fin S) → Fin (n s) → EuclideanSpace ℝ (Fin k))
    (c : (s : Fin S) → Fin (n s) → ℝ) (u : EuclideanSpace ℝ (Fin k)) :
    IsCenteredStratifiedArray (projectedBilinearArray b c u) := by
  have hc := isCenteredStratifiedArray_bilinearProductArray hn (fun s i ↦ ⟪u, b s i⟫) c
  refine ⟨fun s j ↦ ?_, fun s i ↦ ?_⟩
  · have h1 : ∀ i, projectedBilinearArray b c u s i j =
        (totalStratumSize n : ℝ) ^ (-(1 / 2 : ℝ)) *
          bilinearProductArray (fun s i ↦ ⟪u, b s i⟫) c s i j := fun i ↦ by
      simp [projectedBilinearArray, bilinearProductArray_def, inner_vecStratumCentered, mul_assoc]
    simp_rw [h1, ← Finset.mul_sum, hc.1 s j, mul_zero]
  · have h1 : ∀ j, projectedBilinearArray b c u s i j =
        (totalStratumSize n : ℝ) ^ (-(1 / 2 : ℝ)) *
          bilinearProductArray (fun s i ↦ ⟪u, b s i⟫) c s i j := fun j ↦ by
      simp [projectedBilinearArray, bilinearProductArray_def, inner_vecStratumCentered, mul_assoc]
    simp_rw [h1, ← Finset.mul_sum, hc.2 s i, mul_zero]

/-- Variance of `projectedBilinearArray b c u` equals the quadratic form `⟪u, Σ_n u⟫`
(Eq. B.1). -/
theorem stratifiedArrayVar_projectedBilinearArray {S k : ℕ} {n : Fin S → ℕ}
    (b : (s : Fin S) → Fin (n s) → EuclideanSpace ℝ (Fin k))
    (c : (s : Fin S) → Fin (n s) → ℝ) (u : EuclideanSpace ℝ (Fin k)) :
    stratifiedArrayVar (projectedBilinearArray b c u) =
      ⟪u, (vectorBilinearCov b c).toEuclideanLin u⟫ := by
  rw [stratifiedArrayVar_def, inner_vectorBilinearCov_toEuclideanLin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hsq : ((totalStratumSize n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (totalStratumSize n : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
      show (-(1 / 2 : ℝ)) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
  have hprod :
      (∑ i : Fin (n s), ∑ j : Fin (n s), (projectedBilinearArray b c u s i j) ^ 2) =
        (totalStratumSize n : ℝ)⁻¹ *
          (∑ i : Fin (n s), ⟪u, vecStratumCentered (b s) i⟫ ^ 2) *
          (∑ j : Fin (n s), (stratumCentered (c s) j) ^ 2) := by
    simp only [projectedBilinearArray, mul_pow, hsq, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hprod]
  ring

/-- Cramér–Wold reduction for Corollary 2.3: if for every nonzero direction `t` the projected
Lindeberg sum converges to `0`, then `Σ_n^(-1/2) V^π` converges in distribution to
`multivariateGaussian 0 1`. -/
theorem vectorBilinearCLT_of_projected_lindeberg
    {k : ℕ} {S : ℕ → ℕ} {n : (r : ℕ) → Fin (S r) → ℕ}
    {b : (r : ℕ) → (s : Fin (S r)) → Fin (n r s) → EuclideanSpace ℝ (Fin k)}
    {c : (r : ℕ) → (s : Fin (S r)) → Fin (n r s) → ℝ}
    (hS : ∀ r, 1 ≤ S r) (hn : ∀ r s, 2 ≤ n r s)
    {lam : ℝ} (hlam_pos : 0 < lam)
    (hlam : ∀ r (i : Fin k), lam < (vectorBilinearCov_isHermitian (b r) (c r)).eigenvalues i)
    (hlind : ∀ t : EuclideanSpace ℝ (Fin k), t ≠ 0 → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun r ↦ stratifiedLindebergSum
        (projectedBilinearArray (b r) (c r)
          (((CFC.sqrt (vectorBilinearCov (b r) (c r)))⁻¹).toEuclideanLin t)) ε)
        atTop (𝓝 0)) :
    MeasureTheory.TendstoInDistribution
      (fun r (perm : StratifiedPerm (n r)) ↦
        ((CFC.sqrt (vectorBilinearCov (b r) (c r)))⁻¹).toEuclideanLin
          (vectorBilinearStat (b r) (c r) perm))
      Filter.atTop (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
      (fun r ↦ uniformStratifiedPermMeasure (n r))
      (ProbabilityTheory.multivariateGaussian 0 1) := by
  let _ : ∀ r, MeasurableSpace (StratifiedPerm (n r)) :=
    fun r ↦ instMeasurableSpaceStratifiedPerm (n r)
  let _ : ∀ r, IsProbabilityMeasure (uniformStratifiedPermMeasure (n r)) :=
    fun r ↦ instIsProbabilityMeasureUniformStratifiedPermMeasure (n r)
  have h1_psd : (1 : Matrix (Fin k) (Fin k) ℝ).PosSemidef := Matrix.PosSemidef.one
  have hZ : ProbabilityTheory.HasLaw (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
      (ProbabilityTheory.multivariateGaussian 0 1)
      (ProbabilityTheory.multivariateGaussian 0 1) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  rw [ProbabilityTheory.tendstoInDistribution_multivariateGaussian_iff h1_psd
    (fun r ↦ (measurable_of_countable _).aemeasurable) hZ]
  intro t
  have hvar_eq : (t.ofLp ⬝ᵥ (1 : Matrix (Fin k) (Fin k) ℝ).mulVec t.ofLp) = ‖t‖ ^ 2 := by
    simp only [Matrix.one_mulVec, PiLp.norm_sq_eq_of_L2, dotProduct, Real.norm_eq_abs, sq_abs]
    simp_rw [sq]
  by_cases ht : t = 0
  · subst ht
    refine ⟨fun _ ↦ (measurable_of_countable _).aemeasurable, aemeasurable_id, ?_⟩
    have hlim0 :
        (⟨Measure.map id (ProbabilityTheory.gaussianReal
          ⟪(0 : EuclideanSpace ℝ (Fin k)), (0 : EuclideanSpace ℝ (Fin k))⟫
          (NNReal.mk ((0 : EuclideanSpace ℝ (Fin k)).ofLp ⬝ᵥ
            (1 : Matrix (Fin k) (Fin k) ℝ).mulVec (0 : EuclideanSpace ℝ (Fin k)).ofLp)
            (h1_psd.dotProduct_mulVec_nonneg (0 : EuclideanSpace ℝ (Fin k)).ofLp))),
          Measure.map_id ▸ ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _⟩ :
          ProbabilityMeasure ℝ) = ⟨Measure.dirac 0, inferInstance⟩ := by
      apply Subtype.ext
      change Measure.map id (ProbabilityTheory.gaussianReal
        ⟪(0 : EuclideanSpace ℝ (Fin k)), (0 : EuclideanSpace ℝ (Fin k))⟫
        (NNReal.mk ((0 : EuclideanSpace ℝ (Fin k)).ofLp ⬝ᵥ
          (1 : Matrix (Fin k) (Fin k) ℝ).mulVec (0 : EuclideanSpace ℝ (Fin k)).ofLp)
          (h1_psd.dotProduct_mulVec_nonneg (0 : EuclideanSpace ℝ (Fin k)).ofLp))) =
        Measure.dirac 0
      have hv₀ : NNReal.mk ((0 : EuclideanSpace ℝ (Fin k)).ofLp ⬝ᵥ
          (1 : Matrix (Fin k) (Fin k) ℝ).mulVec (0 : EuclideanSpace ℝ (Fin k)).ofLp)
          (h1_psd.dotProduct_mulVec_nonneg (0 : EuclideanSpace ℝ (Fin k)).ofLp) = 0 :=
        Subtype.ext (by simp)
      rw [inner_zero_right, hv₀, Measure.map_id, ProbabilityTheory.gaussianReal_zero_var]
    rw [hlim0]
    exact tendsto_const_nhds.congr fun r ↦ Subtype.ext (by
      simp only [inner_zero_right]; rw [Measure.map_const, measure_univ, one_smul])
  · have ht_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht
    let u : ℕ → EuclideanSpace ℝ (Fin k) := fun r ↦
      ((CFC.sqrt (vectorBilinearCov (b r) (c r)))⁻¹).toEuclideanLin t
    have hσ_eq : ∀ r, stratifiedArrayVar (projectedBilinearArray (b r) (c r) (u r)) = ‖t‖ ^ 2 := by
      intro r; rw [stratifiedArrayVar_projectedBilinearArray]
      exact (inv_cfc_sqrt_quad_and_norm_sq (vectorBilinearCov_isHermitian (b r) (c r))
        hlam_pos (hlam r) t).1
    have hclt_1d := combinatorialCLT_conditional hS hn
      (fun r ↦ isCenteredStratifiedArray_projectedBilinearArray (fun s ↦ by have := hn r s; omega)
        (b r) (c r) (u r))
      (fun r ↦ by rw [hσ_eq r]; positivity) (hlind t ht)
    have hscale := hclt_1d.continuous_comp (g := fun x : ℝ ↦ ‖t‖ * x)
      (continuous_const.mul continuous_id)
    have hproj_eq : ∀ r (perm : StratifiedPerm (n r)),
        ‖t‖ * stratifiedPermStat (projectedBilinearArray (b r) (c r) (u r)) perm =
          ⟪((CFC.sqrt (vectorBilinearCov (b r) (c r)))⁻¹).toEuclideanLin
            (vectorBilinearStat (b r) (c r) perm), t⟫ := by
      intro r perm
      rw [stratifiedPermStat_def, hσ_eq r, Real.sqrt_sq ht_pos.le,
        mul_div_cancel₀ _ ht_pos.ne', real_inner_comm]
      have hsymm : (((CFC.sqrt (vectorBilinearCov (b r) (c r)))⁻¹).IsSymm) :=
        Matrix.isHermitian_iff_isSymm.mp
          ((Matrix.nonneg_iff_posSemidef.mp
            (CFC.sqrt_nonneg (vectorBilinearCov (b r) (c r)))).inv.isHermitian)
      have hadj : ⟪t, ((CFC.sqrt (vectorBilinearCov (b r) (c r)))⁻¹).toEuclideanLin
            (vectorBilinearStat (b r) (c r) perm)⟫ =
          ⟪u r, vectorBilinearStat (b r) (c r) perm⟫ := by
        dsimp [u]
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
          Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        have hentry := congr_fun (congr_fun hsymm.eq p) q
        simp only [Matrix.transpose_apply] at hentry; rw [hentry]; ring
      rw [hadj]
      simp only [vectorBilinearStat, projectedBilinearArray, inner_smul_right, inner_sum,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    have hlaw_target :
        ((ProbabilityTheory.gaussianReal 0 1).map (fun x : ℝ ↦ ‖t‖ * x)) =
          ProbabilityTheory.gaussianReal ⟪(0 : EuclideanSpace ℝ (Fin k)), t⟫
            ⟨t.ofLp ⬝ᵥ (1 : Matrix (Fin k) (Fin k) ℝ).mulVec t.ofLp,
              h1_psd.dotProduct_mulVec_nonneg t.ofLp⟩ := by
      have hmul := ProbabilityTheory.gaussianReal_map_const_mul (μ := 0) (v := 1) ‖t‖
      simp only [mul_zero, mul_one, inner_zero_left] at hmul ⊢
      have hv_eq : NNReal.mk (‖t‖ ^ 2) (sq_nonneg ‖t‖) =
          ⟨t.ofLp ⬝ᵥ (1 : Matrix (Fin k) (Fin k) ℝ).mulVec t.ofLp,
            h1_psd.dotProduct_mulVec_nonneg t.ofLp⟩ := Subtype.ext hvar_eq.symm
      rw [hv_eq] at hmul; exact hmul
    refine ⟨fun _ ↦ (measurable_of_countable _).aemeasurable, aemeasurable_id, ?_⟩
    have htend := hscale.tendsto
    have hlim_eq :
        (⟨Measure.map ((fun x : ℝ ↦ ‖t‖ * x) ∘ id) (ProbabilityTheory.gaussianReal 0 1),
          inferInstance⟩ : ProbabilityMeasure ℝ) =
        ⟨Measure.map id (ProbabilityTheory.gaussianReal ⟪(0 : EuclideanSpace ℝ (Fin k)), t⟫
          ⟨t.ofLp ⬝ᵥ (1 : Matrix (Fin k) (Fin k) ℝ).mulVec t.ofLp,
            h1_psd.dotProduct_mulVec_nonneg t.ofLp⟩),
          Measure.map_id ▸ ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _⟩ := by
      apply Subtype.ext
      change Measure.map ((fun x : ℝ ↦ ‖t‖ * x) ∘ id) (ProbabilityTheory.gaussianReal 0 1) =
        Measure.map id (ProbabilityTheory.gaussianReal ⟪(0 : EuclideanSpace ℝ (Fin k)), t⟫
          ⟨t.ofLp ⬝ᵥ (1 : Matrix (Fin k) (Fin k) ℝ).mulVec t.ofLp,
            h1_psd.dotProduct_mulVec_nonneg t.ofLp⟩)
      have hcomp : ((fun x : ℝ ↦ ‖t‖ * x) ∘ id) = (fun x : ℝ ↦ ‖t‖ * x) := rfl
      rw [hcomp, Measure.map_id]; exact hlaw_target
    rw [hlim_eq] at htend
    exact htend.congr fun r ↦ Subtype.ext (by simp_rw [Function.comp_def, hproj_eq])

/-- $c_r$-inequality for nonnegative reals and exponent `p ≥ 1`:
`(a + b)^p ≤ 2^(p - 1) * (a^p + b^p)`. -/
private lemma add_rpow_le_two_rpow_mul {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    (a + b) ^ p ≤ (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) := by
  have hconv := (convexOn_rpow hp).2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, show (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = (a + b) / 2 by ring,
    Real.div_rpow (add_nonneg ha hb) zero_le_two] at hconv
  have hmul : (a + b) ^ p ≤ (2 : ℝ) ^ p * ((1 / 2 : ℝ) * a ^ p + (1 / 2 : ℝ) * b ^ p) :=
    (div_le_iff₀' (Real.rpow_pos_of_pos zero_lt_two p)).mp hconv
  calc (a + b) ^ p ≤ ((2 : ℝ) ^ p * (1 / 2 : ℝ)) * (a ^ p + b ^ p) := by linarith
    _ = (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) := by
        rw [Real.rpow_sub zero_lt_two, Real.rpow_one]; ring

/-- Jensen's inequality for finite averages of nonnegative reals and exponent `p ≥ 1`:
`((m : ℝ)⁻¹ * ∑ i, x i)^p ≤ (m : ℝ)⁻¹ * ∑ i, (x i)^p`. -/
private lemma rpow_mean_le_mean_rpow {m : ℕ} (hm : 1 ≤ m) {x : Fin m → ℝ}
    (hx : ∀ i, 0 ≤ x i) {p : ℝ} (hp : 1 ≤ p) :
    ((m : ℝ)⁻¹ * ∑ i : Fin m, x i) ^ p ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, (x i) ^ p := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hsum_w : ∑ _i : Fin m, (m : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_inv_cancel₀ hm_pos.ne']
  simpa [smul_eq_mul, ← Finset.mul_sum] using (convexOn_rpow hp).map_sum_le
    (fun _ _ ↦ inv_nonneg.mpr hm_pos.le) hsum_w (fun i _ ↦ Set.mem_Ici.mpr (hx i))

/-- Within-stratum `(2 + δ)`-th centered scalar moment bound (Eq. B.5). -/
private lemma sum_abs_rpow_stratumCentered_le {m : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp : 1 ≤ p)
    (x : Fin m → ℝ) :
    ∑ i : Fin m, |stratumCentered x i| ^ p ≤ (2 : ℝ) ^ p * ∑ i : Fin m, |x i| ^ p := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hmean_abs : |bilinearStratumMean x| ≤ (m : ℝ)⁻¹ * ∑ l : Fin m, |x l| := by
    rw [bilinearStratumMean, abs_mul, abs_of_nonneg (inv_nonneg.mpr hm_pos.le)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hm_pos.le)
  have hmean_rpow : |bilinearStratumMean x| ^ p ≤ (m : ℝ)⁻¹ * ∑ l : Fin m, |x l| ^ p :=
    (Real.rpow_le_rpow (abs_nonneg _) hmean_abs (zero_le_one.trans hp)).trans
      (rpow_mean_le_mean_rpow hm (fun _ ↦ abs_nonneg _) hp)
  calc ∑ i : Fin m, |stratumCentered x i| ^ p
      ≤ ∑ i : Fin m, (2 : ℝ) ^ (p - 1) * (|x i| ^ p + |bilinearStratumMean x| ^ p) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have htri : |stratumCentered x i| ≤ |x i| + |bilinearStratumMean x| := by
          simpa [stratumCentered] using abs_sub (x i) (bilinearStratumMean x)
        exact (Real.rpow_le_rpow (abs_nonneg _) htri (zero_le_one.trans hp)).trans
          (add_rpow_le_two_rpow_mul (abs_nonneg _) (abs_nonneg _) hp)
    _ ≤ ∑ i : Fin m, (2 : ℝ) ^ (p - 1) * (|x i| ^ p + (m : ℝ)⁻¹ * ∑ l : Fin m, |x l| ^ p) :=
        Finset.sum_le_sum fun _ _ ↦ by gcongr
    _ = ((2 : ℝ) ^ (p - 1) * 2) * ∑ i : Fin m, |x i| ^ p := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul]; ring
    _ = (2 : ℝ) ^ p * ∑ i : Fin m, |x i| ^ p := by
        rw [Real.rpow_sub zero_lt_two, Real.rpow_one]; ring

/-- Within-stratum `(2 + δ)`-th centered vector norm moment bound (Eq. B.4). -/
private lemma sum_norm_rpow_vecStratumCentered_le {m k : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp : 1 ≤ p)
    (x : Fin m → EuclideanSpace ℝ (Fin k)) :
    ∑ i : Fin m, ‖vecStratumCentered x i‖ ^ p ≤ (2 : ℝ) ^ p * ∑ i : Fin m, ‖x i‖ ^ p := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hmean_norm : ‖vecStratumMean x‖ ≤ (m : ℝ)⁻¹ * ∑ l : Fin m, ‖x l‖ := by
    rw [vecStratumMean, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hm_pos.le)
  have hmean_rpow : ‖vecStratumMean x‖ ^ p ≤ (m : ℝ)⁻¹ * ∑ l : Fin m, ‖x l‖ ^ p :=
    (Real.rpow_le_rpow (norm_nonneg _) hmean_norm (zero_le_one.trans hp)).trans
      (rpow_mean_le_mean_rpow hm (fun _ ↦ norm_nonneg _) hp)
  calc ∑ i : Fin m, ‖vecStratumCentered x i‖ ^ p
      ≤ ∑ i : Fin m, (2 : ℝ) ^ (p - 1) * (‖x i‖ ^ p + ‖vecStratumMean x‖ ^ p) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have htri : ‖vecStratumCentered x i‖ ≤ ‖x i‖ + ‖vecStratumMean x‖ := by
          simpa [vecStratumCentered] using norm_sub_le (x i) (vecStratumMean x)
        exact (Real.rpow_le_rpow (norm_nonneg _) htri (zero_le_one.trans hp)).trans
          (add_rpow_le_two_rpow_mul (norm_nonneg _) (norm_nonneg _) hp)
    _ ≤ ∑ i : Fin m, (2 : ℝ) ^ (p - 1) * (‖x i‖ ^ p + (m : ℝ)⁻¹ * ∑ l : Fin m, ‖x l‖ ^ p) :=
        Finset.sum_le_sum fun _ _ ↦ by gcongr
    _ = ((2 : ℝ) ^ (p - 1) * 2) * ∑ i : Fin m, ‖x i‖ ^ p := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul]; ring
    _ = (2 : ℝ) ^ p * ∑ i : Fin m, ‖x i‖ ^ p := by
        rw [Real.rpow_sub zero_lt_two, Real.rpow_one]; ring

/-- Entrywise absolute bound on `projectedBilinearArray b c ((CFC.sqrt cov)⁻¹ t)`. -/
private lemma abs_projectedBilinearArray_inv_sqrt_le {S k : ℕ} {n : Fin S → ℕ}
    (hS : 1 ≤ S) (hn : ∀ s, 2 ≤ n s)
    (b : (s : Fin S) → Fin (n s) → EuclideanSpace ℝ (Fin k))
    (c : (s : Fin S) → Fin (n s) → ℝ)
    {lam : ℝ} (hlam_pos : 0 < lam)
    (hlam : ∀ i : Fin k, lam < (vectorBilinearCov_isHermitian b c).eigenvalues i)
    (t : EuclideanSpace ℝ (Fin k)) (s : Fin S) (i j : Fin (n s)) :
    |projectedBilinearArray b c
        (((CFC.sqrt (vectorBilinearCov b c))⁻¹).toEuclideanLin t) s i j| ≤
      (totalStratumSize n : ℝ) ^ (-(1 / 2 : ℝ)) *
        (lam ^ (-(1 / 2 : ℝ)) * ‖t‖ * ‖vecStratumCentered (b s) i‖) *
        |stratumCentered (c s) j| := by
  have hN_pos : (0 : ℝ) < totalStratumSize n := Nat.cast_pos.mpr (totalStratumSize_pos hS hn)
  have hinv := inv_cfc_sqrt_quad_and_norm_sq (vectorBilinearCov_isHermitian b c) hlam_pos hlam t
  let u := ((CFC.sqrt (vectorBilinearCov b c))⁻¹).toEuclideanLin t
  have hu_norm : ‖u‖ ≤ lam ^ (-(1 / 2 : ℝ)) * ‖t‖ := by
    have hsq : ‖u‖ ^ 2 ≤ (lam ^ (-(1 / 2 : ℝ)) * ‖t‖) ^ 2 := by
      calc ‖u‖ ^ 2 ≤ lam⁻¹ * ‖t‖ ^ 2 := hinv.2
        _ = (lam ^ (-(1 / 2 : ℝ)) * ‖t‖) ^ 2 := by
            rw [mul_pow, ← Real.rpow_natCast (lam ^ (-(1 / 2 : ℝ))),
              ← Real.rpow_mul hlam_pos.le,
              show (-(1 / 2 : ℝ)) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
    nlinarith [norm_nonneg u,
      mul_nonneg (Real.rpow_nonneg hlam_pos.le (-(1 / 2 : ℝ))) (norm_nonneg t)]
  simp only [projectedBilinearArray, abs_mul, abs_of_nonneg (Real.rpow_nonneg hN_pos.le _)]
  refine mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hu_norm (norm_nonneg _)))
      (Real.rpow_nonneg hN_pos.le _)) (abs_nonneg _)

/-- Stratum-wise Jensen bound across strata: if `∑_{s,i} (z s i)^(4 + δ) ≤ B`, then
`∑ s, (n s)⁻¹ * (∑ i, (z s i)^(2 + δ / 2))^2 ≤ B`. -/
private lemma sum_inv_sq_sum_rpow_le {S : ℕ} {n : Fin S → ℕ}
    (hn : ∀ s, 1 ≤ n s) {δ B : ℝ}
    {z : (s : Fin S) → Fin (n s) → ℝ} (hz : ∀ s i, 0 ≤ z s i)
    (hz_sum : ∑ s : Fin S, ∑ i : Fin (n s), (z s i) ^ (4 + δ) ≤ B) :
    ∑ s : Fin S, (n s : ℝ)⁻¹ * (∑ i : Fin (n s), (z s i) ^ (2 + δ / 2)) ^ 2 ≤ B := by
  have h2p : (2 + δ / 2) * 2 = 4 + δ := by ring
  refine (Finset.sum_le_sum fun s _ ↦ ?_).trans hz_sum
  have hns_pos : (0 : ℝ) < n s := Nat.cast_pos.mpr (by have := hn s; omega)
  have h1 := rpow_mean_le_mean_rpow (hn s)
    (fun i ↦ Real.rpow_nonneg (hz s i) (2 + δ / 2)) (by norm_num : (1 : ℝ) ≤ 2)
  have h2 : ∀ i : Fin (n s), ((z s i) ^ (2 + δ / 2)) ^ (2 : ℝ) = (z s i) ^ (4 + δ) := fun i ↦ by
    rw [← Real.rpow_mul (hz s i), h2p]
  simp_rw [h2] at h1
  rw [Real.rpow_two, mul_pow, sq ((n s : ℝ)⁻¹), mul_assoc] at h1
  exact le_of_mul_le_mul_left h1 (inv_pos.mpr hns_pos)

/-- **Corollary 2.3(a) (fourth-moment regime, Eqs. B.3–B.6)**: when `λ_min(Σ_n) > λ > 0`,
`N → ∞`, and both `N⁻¹ ∑_{s,i} ‖b_{si}‖^(4 + δ)` and `N⁻¹ ∑_{s,i} |c_{si}|^(4 + δ)` are
uniformly bounded by `M₀ > 0`, `Σ_n^(-1/2) V^π` converges in distribution to `N(0, I_k)`. -/
theorem vectorBilinearCLT_of_fourth_moment
    {k : ℕ} {S : ℕ → ℕ} {n : (r : ℕ) → Fin (S r) → ℕ}
    {b : (r : ℕ) → (s : Fin (S r)) → Fin (n r s) → EuclideanSpace ℝ (Fin k)}
    {c : (r : ℕ) → (s : Fin (S r)) → Fin (n r s) → ℝ}
    (hS : ∀ r, 1 ≤ S r) (hn : ∀ r s, 2 ≤ n r s)
    (hN : Tendsto (fun r ↦ totalStratumSize (n r)) atTop atTop)
    {lam δ M₀ : ℝ} (hlam_pos : 0 < lam) (hδ : 0 < δ) (hM₀ : 0 < M₀)
    (hlam : ∀ r (i : Fin k), lam < (vectorBilinearCov_isHermitian (b r) (c r)).eigenvalues i)
    (hb : ∀ r, (totalStratumSize (n r) : ℝ)⁻¹ *
      ∑ s : Fin (S r), ∑ i : Fin (n r s), ‖b r s i‖ ^ (4 + δ) ≤ M₀)
    (hc : ∀ r, (totalStratumSize (n r) : ℝ)⁻¹ *
      ∑ s : Fin (S r), ∑ i : Fin (n r s), |c r s i| ^ (4 + δ) ≤ M₀) :
    MeasureTheory.TendstoInDistribution
      (fun r (perm : StratifiedPerm (n r)) ↦
        ((CFC.sqrt (vectorBilinearCov (b r) (c r)))⁻¹).toEuclideanLin
          (vectorBilinearStat (b r) (c r) perm))
      Filter.atTop (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
      (fun r ↦ uniformStratifiedPermMeasure (n r))
      (ProbabilityTheory.multivariateGaussian 0 1) := by
  refine vectorBilinearCLT_of_projected_lindeberg hS hn hlam_pos hlam fun t ht ε hε ↦ ?_
  have ht_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht
  let u : ℕ → EuclideanSpace ℝ (Fin k) := fun r ↦
    ((CFC.sqrt (vectorBilinearCov (b r) (c r)))⁻¹).toEuclideanLin t
  let δ' : ℝ := δ / 2
  have hδ' : 0 < δ' := half_pos hδ
  have hp1 : (1 : ℝ) ≤ 4 + δ := by linarith
  have hN_decay : Tendsto (fun r ↦ (totalStratumSize (n r) : ℝ) ^ (-(δ / 4))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by positivity : 0 < δ / 4)).comp
      (tendsto_natCast_atTop_atTop.comp hN)
  let C : ℝ := ε ^ (-δ') * lam ^ (-(1 + δ / 4)) * (2 : ℝ) ^ (4 + δ) * M₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hN_decay.const_mul C)
    (fun r ↦ stratifiedLindebergSum_nonneg _ ε) fun r ↦ ?_
  have hN_pos : (0 : ℝ) < totalStratumSize (n r) :=
    Nat.cast_pos.mpr (totalStratumSize_pos (hS r) (hn r))
  have hinv_quad := inv_cfc_sqrt_quad_and_norm_sq
    (vectorBilinearCov_isHermitian (b r) (c r)) hlam_pos (hlam r) t
  have hσ_eq : stratifiedArrayVar (projectedBilinearArray (b r) (c r) (u r)) = ‖t‖ ^ 2 := by
    rw [stratifiedArrayVar_projectedBilinearArray]; exact hinv_quad.1
  have hlyap := stratifiedLindebergSum_le_lyapunov
    (projectedBilinearArray (b r) (c r) (u r)) (by rw [hσ_eq]; positivity) hε hδ'
  have hterm_entry : ∀ s (i j : Fin (n r s)),
      |projectedBilinearArray (b r) (c r) (u r) s i j| ^ (2 + δ') ≤
        (totalStratumSize (n r) : ℝ) ^ (-(1 + δ / 4)) * lam ^ (-(1 + δ / 4)) *
          ‖t‖ ^ (2 + δ') * ‖vecStratumCentered (b r s) i‖ ^ (2 + δ') *
          |stratumCentered (c r s) j| ^ (2 + δ') := by
    intro s i j
    have habs := abs_projectedBilinearArray_inv_sqrt_le (hS r) (hn r) (b r) (c r)
      hlam_pos (hlam r) t s i j
    have hN_exp : ((totalStratumSize (n r) : ℝ) ^ (-(1 / 2 : ℝ))) ^ (2 + δ') =
        (totalStratumSize (n r) : ℝ) ^ (-(1 + δ / 4)) := by
      rw [← Real.rpow_mul hN_pos.le]; congr 1; dsimp [δ']; ring
    have hlam_exp : (lam ^ (-(1 / 2 : ℝ))) ^ (2 + δ') = lam ^ (-(1 + δ / 4)) := by
      rw [← Real.rpow_mul hlam_pos.le]; congr 1; dsimp [δ']; ring
    calc |projectedBilinearArray (b r) (c r) (u r) s i j| ^ (2 + δ')
        ≤ (((totalStratumSize (n r) : ℝ) ^ (-(1 / 2 : ℝ)) *
            (lam ^ (-(1 / 2 : ℝ)) * ‖t‖ * ‖vecStratumCentered (b r s) i‖)) *
            |stratumCentered (c r s) j|) ^ (2 + δ') :=
          Real.rpow_le_rpow (abs_nonneg _) habs (by positivity)
      _ = ((totalStratumSize (n r) : ℝ) ^ (-(1 / 2 : ℝ))) ^ (2 + δ') *
            (((lam ^ (-(1 / 2 : ℝ))) ^ (2 + δ') * ‖t‖ ^ (2 + δ')) *
              ‖vecStratumCentered (b r s) i‖ ^ (2 + δ')) *
            |stratumCentered (c r s) j| ^ (2 + δ') := by
          rw [Real.mul_rpow (by positivity) (abs_nonneg _),
            Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (norm_nonneg _),
            Real.mul_rpow (by positivity) ht_pos.le]
      _ = (totalStratumSize (n r) : ℝ) ^ (-(1 + δ / 4)) * lam ^ (-(1 + δ / 4)) *
            ‖t‖ ^ (2 + δ') * ‖vecStratumCentered (b r s) i‖ ^ (2 + δ') *
            |stratumCentered (c r s) j| ^ (2 + δ') := by rw [hN_exp, hlam_exp]; ring
  let A : Fin (S r) → ℝ := fun s ↦ ∑ i : Fin (n r s), ‖vecStratumCentered (b r s) i‖ ^ (2 + δ')
  let B : Fin (S r) → ℝ := fun s ↦ ∑ j : Fin (n r s), |stratumCentered (c r s) j| ^ (2 + δ')
  let M_bd : ℝ := (2 : ℝ) ^ (4 + δ) * (totalStratumSize (n r) : ℝ) * M₀
  have hcs_sq : (∑ s : Fin (S r), (n r s : ℝ)⁻¹ * A s * B s) ^ 2 ≤
      (∑ s : Fin (S r), (n r s : ℝ)⁻¹ * (A s) ^ 2) *
        (∑ s : Fin (S r), (n r s : ℝ)⁻¹ * (B s) ^ 2) := by
    have hsq_half : ∀ s : Fin (S r),
        ((n r s : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (n r s : ℝ)⁻¹ := fun s ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
        show (-(1 / 2 : ℝ)) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
    have hrew : ∀ s : Fin (S r), (n r s : ℝ)⁻¹ * A s * B s =
        ((n r s : ℝ) ^ (-(1 / 2 : ℝ)) * A s) * ((n r s : ℝ) ^ (-(1 / 2 : ℝ)) * B s) := fun s ↦ by
      rw [← hsq_half s]; ring
    simp_rw [hrew]
    refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun s ↦ (n r s : ℝ) ^ (-(1 / 2 : ℝ)) * A s)
      (fun s ↦ (n r s : ℝ) ^ (-(1 / 2 : ℝ)) * B s)).trans_eq ?_
    congr 1 <;> refine Finset.sum_congr rfl fun s _ ↦ by rw [mul_pow, hsq_half s]
  have hA_bound : (∑ s : Fin (S r), (n r s : ℝ)⁻¹ * (A s) ^ 2) ≤ M_bd := by
    refine sum_inv_sq_sum_rpow_le (fun s ↦ by have := hn r s; omega) (fun _ _ ↦ norm_nonneg _) ?_
    have hsum : (∑ s : Fin (S r), ∑ i : Fin (n r s), ‖vecStratumCentered (b r s) i‖ ^ (4 + δ)) ≤
        (2 : ℝ) ^ (4 + δ) * ∑ s : Fin (S r), ∑ i : Fin (n r s), ‖b r s i‖ ^ (4 + δ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun s _ ↦
        sum_norm_rpow_vecStratumCentered_le (by have := hn r s; omega) hp1 (b r s)
    have hbr := hb r
    rw [inv_mul_le_iff₀ hN_pos] at hbr
    nlinarith [show 0 ≤ (2 : ℝ) ^ (4 + δ) by positivity]
  have hB_bound : (∑ s : Fin (S r), (n r s : ℝ)⁻¹ * (B s) ^ 2) ≤ M_bd := by
    refine sum_inv_sq_sum_rpow_le (fun s ↦ by have := hn r s; omega) (fun _ _ ↦ abs_nonneg _) ?_
    have hsum : (∑ s : Fin (S r), ∑ i : Fin (n r s), |stratumCentered (c r s) i| ^ (4 + δ)) ≤
        (2 : ℝ) ^ (4 + δ) * ∑ s : Fin (S r), ∑ i : Fin (n r s), |c r s i| ^ (4 + δ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun s _ ↦
        sum_abs_rpow_stratumCentered_le (by have := hn r s; omega) hp1 (c r s)
    have hcr := hc r
    rw [inv_mul_le_iff₀ hN_pos] at hcr
    nlinarith [show 0 ≤ (2 : ℝ) ^ (4 + δ) by positivity]
  have hAB_sum : (∑ s : Fin (S r), (n r s : ℝ)⁻¹ * A s * B s) ≤ M_bd := by
    have hnn : 0 ≤ ∑ s : Fin (S r), (n r s : ℝ)⁻¹ * A s * B s :=
      Finset.sum_nonneg fun s _ ↦ mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    have hsq_le : (∑ s : Fin (S r), (n r s : ℝ)⁻¹ * A s * B s) ^ 2 ≤ M_bd ^ 2 :=
      hcs_sq.trans ((mul_le_mul hA_bound hB_bound
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sq_nonneg _))
        (by positivity)).trans_eq (sq M_bd).symm)
    nlinarith [show 0 ≤ M_bd by positivity]
  have hcancel_t : (‖t‖ ^ 2) ^ (-(1 + δ' / 2)) * ‖t‖ ^ (2 + δ') = 1 := by
    rw [← Real.rpow_natCast ‖t‖, ← Real.rpow_mul ht_pos.le, ← Real.rpow_add ht_pos,
      show (2 : ℕ) * (-(1 + δ' / 2)) + (2 + δ') = 0 by ring, Real.rpow_zero]
  have hcancel_N : (totalStratumSize (n r) : ℝ) ^ (-(1 + δ / 4)) * (totalStratumSize (n r) : ℝ) =
      (totalStratumSize (n r) : ℝ) ^ (-(δ / 4)) := by
    rw [← Real.rpow_add_one hN_pos.ne']; congr 1; ring
  have hstep1 : stratifiedLindebergSum (projectedBilinearArray (b r) (c r) (u r)) ε ≤
      ε ^ (-δ') * lam ^ (-(1 + δ / 4)) * (totalStratumSize (n r) : ℝ) ^ (-(1 + δ / 4)) *
        ∑ s : Fin (S r), (n r s : ℝ)⁻¹ * A s * B s := by
    have hle1 : stratifiedLindebergSum (projectedBilinearArray (b r) (c r) (u r)) ε ≤
        ε ^ (-δ') * (‖t‖ ^ 2) ^ (-(1 + δ' / 2)) *
          ∑ s : Fin (S r), (n r s : ℝ)⁻¹ * ∑ i : Fin (n r s), ∑ j : Fin (n r s),
            ((totalStratumSize (n r) : ℝ) ^ (-(1 + δ / 4)) * lam ^ (-(1 + δ / 4)) *
              ‖t‖ ^ (2 + δ') * ‖vecStratumCentered (b r s) i‖ ^ (2 + δ') *
              |stratumCentered (c r s) j| ^ (2 + δ')) := by
      rw [hσ_eq] at hlyap
      exact hlyap.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          hterm_entry s i j) (inv_nonneg.mpr (Nat.cast_nonneg _))) (by positivity))
    refine hle1.trans_eq ?_
    have hfac : ε ^ (-δ') * ((‖t‖ ^ 2) ^ (-(1 + δ' / 2)) * ‖t‖ ^ (2 + δ')) = ε ^ (-δ') := by
      rw [hcancel_t, mul_one]
    calc ε ^ (-δ') * (‖t‖ ^ 2) ^ (-(1 + δ' / 2)) *
          ∑ s : Fin (S r), (n r s : ℝ)⁻¹ * ∑ i : Fin (n r s), ∑ j : Fin (n r s),
            ((totalStratumSize (n r) : ℝ) ^ (-(1 + δ / 4)) * lam ^ (-(1 + δ / 4)) *
              ‖t‖ ^ (2 + δ') * ‖vecStratumCentered (b r s) i‖ ^ (2 + δ') *
              |stratumCentered (c r s) j| ^ (2 + δ'))
        = (ε ^ (-δ') * ((‖t‖ ^ 2) ^ (-(1 + δ' / 2)) * ‖t‖ ^ (2 + δ'))) *
            lam ^ (-(1 + δ / 4)) * (totalStratumSize (n r) : ℝ) ^ (-(1 + δ / 4)) *
            ∑ s : Fin (S r), (n r s : ℝ)⁻¹ * A s * B s := by
          simp only [A, B, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = _ := by rw [hfac]
  have hstep2 : ε ^ (-δ') * lam ^ (-(1 + δ / 4)) *
      (totalStratumSize (n r) : ℝ) ^ (-(1 + δ / 4)) * M_bd =
      C * (totalStratumSize (n r) : ℝ) ^ (-(δ / 4)) := by
    rw [← hcancel_N]; dsimp [C, M_bd]; ring
  nlinarith [hstep1, hAB_sum, hstep2,
    show 0 ≤ ε ^ (-δ') * lam ^ (-(1 + δ / 4)) *
      (totalStratumSize (n r) : ℝ) ^ (-(1 + δ / 4)) by positivity]

/-- **Corollary 2.3(b) (uniform negligibility + bounded second/moment regime, Eqs. B.7–B.8)**:
when `λ_min(Σ_n) > λ > 0`, `N^(-1/2) max_{s,i} ‖b_{si}‖ → 0`, `N⁻¹ ∑_{s,i} ‖b_{si}‖^2 ≤ M₀`,
and `max_s n_s⁻¹ ∑_i |c_{si}|^(2 + δ) ≤ M₀`, `Σ_n^(-1/2) V^π` converges in distribution to
`N(0, I_k)`. -/
theorem vectorBilinearCLT_of_max_bound
    {k : ℕ} {S : ℕ → ℕ} {n : (r : ℕ) → Fin (S r) → ℕ}
    {b : (r : ℕ) → (s : Fin (S r)) → Fin (n r s) → EuclideanSpace ℝ (Fin k)}
    {c : (r : ℕ) → (s : Fin (S r)) → Fin (n r s) → ℝ}
    (hS : ∀ r, 1 ≤ S r) (hn : ∀ r s, 2 ≤ n r s)
    {lam δ M₀ : ℝ} (hlam_pos : 0 < lam) (hδ : 0 < δ) (hM₀ : 0 < M₀)
    (hlam : ∀ r (i : Fin k), lam < (vectorBilinearCov_isHermitian (b r) (c r)).eigenvalues i)
    (hb_max : Tendsto (fun r ↦
      (totalStratumSize (n r) : ℝ) ^ (-(1 / 2 : ℝ)) *
        Finset.sup' Finset.univ ⟨⟨0, hS r⟩, Finset.mem_univ _⟩ fun s ↦
          Finset.sup' Finset.univ ⟨⟨0, Nat.lt_of_lt_of_le (by omega) (hn r s)⟩, Finset.mem_univ _⟩
            fun i ↦ ‖b r s i‖) atTop (𝓝 0))
    (hb_sq : ∀ r, (totalStratumSize (n r) : ℝ)⁻¹ *
      ∑ s : Fin (S r), ∑ i : Fin (n r s), ‖b r s i‖ ^ 2 ≤ M₀)
    (hc_mom : ∀ r (s : Fin (S r)), (n r s : ℝ)⁻¹ *
      ∑ i : Fin (n r s), |c r s i| ^ (2 + δ) ≤ M₀) :
    MeasureTheory.TendstoInDistribution
      (fun r (perm : StratifiedPerm (n r)) ↦
        ((CFC.sqrt (vectorBilinearCov (b r) (c r)))⁻¹).toEuclideanLin
          (vectorBilinearStat (b r) (c r) perm))
      Filter.atTop (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
      (fun r ↦ uniformStratifiedPermMeasure (n r))
      (ProbabilityTheory.multivariateGaussian 0 1) := by
  refine vectorBilinearCLT_of_projected_lindeberg hS hn hlam_pos hlam fun t ht ε hε ↦ ?_
  have ht_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht
  let u : ℕ → EuclideanSpace ℝ (Fin k) := fun r ↦
    ((CFC.sqrt (vectorBilinearCov (b r) (c r)))⁻¹).toEuclideanLin t
  rw [Metric.tendsto_nhds]
  intro η hη
  let C_const : ℝ := (2 : ℝ) ^ (4 + δ) * M₀ ^ 2 / (lam ^ (1 + δ / 2) * ε ^ δ)
  have hC_pos : 0 < C_const := by positivity
  let eps2 : ℝ := (η / (2 * C_const)) ^ (δ⁻¹)
  have heps2_pos : 0 < eps2 := Real.rpow_pos_of_pos (by positivity) _
  have heps2_pow : C_const * eps2 ^ δ = η / 2 := by
    dsimp [eps2]
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hδ.ne', Real.rpow_one]
    field_simp [hC_pos.ne']
  have hb_tilde_ev : ∀ᶠ r in atTop, ∀ (s : Fin (S r)) (i : Fin (n r s)),
      (totalStratumSize (n r) : ℝ) ^ (-(1 / 2 : ℝ)) * ‖vecStratumCentered (b r s) i‖ < eps2 := by
    filter_upwards [hb_max.eventually (Metric.ball_mem_nhds 0 (half_pos heps2_pos))] with r hr s i
    have hN_pos : (0 : ℝ) < totalStratumSize (n r) :=
      Nat.cast_pos.mpr (totalStratumSize_pos (hS r) (hn r))
    have hns_pos : (0 : ℝ) < n r s := Nat.cast_pos.mpr (by have := hn r s; omega)
    let Mmax : ℝ := Finset.sup' Finset.univ ⟨⟨0, hS r⟩, Finset.mem_univ _⟩ fun s' ↦
      Finset.sup' Finset.univ ⟨⟨0, Nat.lt_of_lt_of_le (by omega) (hn r s')⟩, Finset.mem_univ _⟩
        fun l ↦ ‖b r s' l‖
    have hle_max : ∀ (s' : Fin (S r)) (l : Fin (n r s')), ‖b r s' l‖ ≤ Mmax := fun s' l ↦
      (Finset.le_sup' (f := fun l' ↦ ‖b r s' l'‖) (Finset.mem_univ l)).trans
        (Finset.le_sup' (f := fun s'' ↦ Finset.sup' Finset.univ _ fun l' ↦ ‖b r s'' l'‖)
          (Finset.mem_univ s'))
    have hmean_le : ‖vecStratumMean (b r s)‖ ≤ Mmax := by
      rw [vecStratumMean, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hns_pos.le)]
      calc (n r s : ℝ)⁻¹ * ‖∑ l : Fin (n r s), b r s l‖
          ≤ (n r s : ℝ)⁻¹ * ∑ _l : Fin (n r s), Mmax := mul_le_mul_of_nonneg_left
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ hle_max s l))
            (inv_nonneg.mpr hns_pos.le)
        _ = Mmax := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← mul_assoc,
              inv_mul_cancel₀ hns_pos.ne']
    have hcent_le : ‖vecStratumCentered (b r s) i‖ ≤ 2 * Mmax := by
      have htri : ‖vecStratumCentered (b r s) i‖ ≤ ‖b r s i‖ + ‖vecStratumMean (b r s)‖ := by
        simpa [vecStratumCentered] using norm_sub_le (b r s i) (vecStratumMean (b r s))
      linarith [hle_max s i]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hN_pos.le _)
      ((norm_nonneg (b r s i)).trans (hle_max s i)))] at hr
    nlinarith [Real.rpow_nonneg hN_pos.le (-(1 / 2 : ℝ))]
  filter_upwards [hb_tilde_ev] with r hr
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (stratifiedLindebergSum_nonneg _ ε)]
  have hN_pos : (0 : ℝ) < totalStratumSize (n r) :=
    Nat.cast_pos.mpr (totalStratumSize_pos (hS r) (hn r))
  have hσ_eq : stratifiedArrayVar (projectedBilinearArray (b r) (c r) (u r)) = ‖t‖ ^ 2 := by
    rw [stratifiedArrayVar_projectedBilinearArray]
    exact (inv_cfc_sqrt_quad_and_norm_sq
      (vectorBilinearCov_isHermitian (b r) (c r)) hlam_pos (hlam r) t).1
  have hterm_le : ∀ (s : Fin (S r)) (i j : Fin (n r s)),
      (if ε < (Real.sqrt (‖t‖ ^ 2))⁻¹ * |projectedBilinearArray (b r) (c r) (u r) s i j|
        then (projectedBilinearArray (b r) (c r) (u r) s i j) ^ 2 else 0) ≤
      (totalStratumSize (n r) : ℝ)⁻¹ * lam⁻¹ * ‖t‖ ^ 2 * ‖vecStratumCentered (b r s) i‖ ^ 2 *
        (eps2 ^ δ * lam ^ (-(δ / 2)) * ε ^ (-δ) * |stratumCentered (c r s) j| ^ (2 + δ)) := by
    intro s i j
    split_ifs with hgt
    · rw [Real.sqrt_sq ht_pos.le] at hgt
      have habs_a := abs_projectedBilinearArray_inv_sqrt_le (hS r) (hn r) (b r) (c r)
        hlam_pos (hlam r) t s i j
      have hratio : 1 ≤ eps2 * lam ^ (-(1 / 2 : ℝ)) * ε⁻¹ * |stratumCentered (c r s) j| := by
        have hlt1 : ε < lam ^ (-(1 / 2 : ℝ)) * eps2 * |stratumCentered (c r s) j| := by
          calc ε < ‖t‖⁻¹ * |projectedBilinearArray (b r) (c r) (u r) s i j| := hgt
            _ ≤ ‖t‖⁻¹ * ((totalStratumSize (n r) : ℝ) ^ (-(1 / 2 : ℝ)) *
                  (lam ^ (-(1 / 2 : ℝ)) * ‖t‖ * ‖vecStratumCentered (b r s) i‖) *
                  |stratumCentered (c r s) j|) :=
                mul_le_mul_of_nonneg_left habs_a (inv_nonneg.mpr ht_pos.le)
            _ = lam ^ (-(1 / 2 : ℝ)) *
                  ((totalStratumSize (n r) : ℝ) ^ (-(1 / 2 : ℝ)) * ‖vecStratumCentered (b r s) i‖) *
                  |stratumCentered (c r s) j| := by field_simp [ht_pos.ne']
            _ ≤ lam ^ (-(1 / 2 : ℝ)) * eps2 * |stratumCentered (c r s) j| := by
                gcongr; exact (hr s i).le
        have hlt2 := (one_lt_div hε).mpr hlt1
        rw [div_eq_inv_mul] at hlt2
        linarith [show ε⁻¹ * (lam ^ (-(1 / 2 : ℝ)) * eps2 * |stratumCentered (c r s) j|) =
          eps2 * lam ^ (-(1 / 2 : ℝ)) * ε⁻¹ * |stratumCentered (c r s) j| by ring]
      have hrpow_split :
          (eps2 * lam ^ (-(1 / 2 : ℝ)) * ε⁻¹ * |stratumCentered (c r s) j|) ^ δ =
            eps2 ^ δ * lam ^ (-(δ / 2)) * ε ^ (-δ) * |stratumCentered (c r s) j| ^ δ := by
        have hlexp : -(1 / 2 : ℝ) * δ = -(δ / 2) := by ring
        rw [Real.mul_rpow (by positivity) (abs_nonneg _),
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hlam_pos.le,
          hlexp, Real.inv_rpow hε.le, Real.rpow_neg hε.le]
      have hsq_half : ∀ {x : ℝ}, 0 ≤ x → (x ^ (-(1 / 2 : ℝ))) ^ 2 = x⁻¹ := fun {x} hx ↦ by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx,
          show (-(1 / 2 : ℝ)) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
      have hsq_a : (projectedBilinearArray (b r) (c r) (u r) s i j) ^ 2 ≤
          (totalStratumSize (n r) : ℝ)⁻¹ * lam⁻¹ * ‖t‖ ^ 2 * ‖vecStratumCentered (b r s) i‖ ^ 2 *
            (stratumCentered (c r s) j) ^ 2 := by
        rw [← sq_abs]
        refine (pow_le_pow_left₀ (abs_nonneg _) habs_a 2).trans_eq ?_
        have h1 : ((totalStratumSize (n r) : ℝ) ^ (-(1 / 2 : ℝ)) *
            (lam ^ (-(1 / 2 : ℝ)) * ‖t‖ * ‖vecStratumCentered (b r s) i‖) *
            |stratumCentered (c r s) j|) ^ 2 =
          ((totalStratumSize (n r) : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 *
            ((lam ^ (-(1 / 2 : ℝ))) ^ 2 * ‖t‖ ^ 2 * ‖vecStratumCentered (b r s) i‖ ^ 2) *
            |stratumCentered (c r s) j| ^ 2 := by ring
        rw [h1, hsq_half hN_pos.le, hsq_half hlam_pos.le, sq_abs]; ring
      have hadd := Real.rpow_add' (abs_nonneg (stratumCentered (c r s) j))
        (by positivity : (2 : ℝ) + δ ≠ 0)
      calc (projectedBilinearArray (b r) (c r) (u r) s i j) ^ 2
          ≤ (totalStratumSize (n r) : ℝ)⁻¹ * lam⁻¹ * ‖t‖ ^ 2 * ‖vecStratumCentered (b r s) i‖ ^ 2 *
              (|stratumCentered (c r s) j| ^ (2 : ℝ) * 1) := by simpa [sq_abs] using hsq_a
        _ ≤ (totalStratumSize (n r) : ℝ)⁻¹ * lam⁻¹ * ‖t‖ ^ 2 * ‖vecStratumCentered (b r s) i‖ ^ 2 *
              (|stratumCentered (c r s) j| ^ (2 : ℝ) *
                (eps2 ^ δ * lam ^ (-(δ / 2)) * ε ^ (-δ) * |stratumCentered (c r s) j| ^ δ)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
              (Real.rpow_nonneg (abs_nonneg _) _)) (by positivity)
            rw [← hrpow_split]; exact Real.one_le_rpow hratio hδ.le
        _ = (totalStratumSize (n r) : ℝ)⁻¹ * lam⁻¹ * ‖t‖ ^ 2 * ‖vecStratumCentered (b r s) i‖ ^ 2 *
              (eps2 ^ δ * lam ^ (-(δ / 2)) * ε ^ (-δ) * |stratumCentered (c r s) j| ^ (2 + δ)) := by
            rw [hadd]; ring
    · positivity
  have hb_sum_bound :
      (totalStratumSize (n r) : ℝ)⁻¹ *
        ∑ s : Fin (S r), ∑ i : Fin (n r s), ‖vecStratumCentered (b r s) i‖ ^ 2 ≤ 4 * M₀ := by
    have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    have hsum_le : ∑ s : Fin (S r), ∑ i : Fin (n r s), ‖vecStratumCentered (b r s) i‖ ^ 2 ≤
        4 * ∑ s : Fin (S r), ∑ i : Fin (n r s), ‖b r s i‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun s _ ↦ by
        simpa [h4] using sum_norm_rpow_vecStratumCentered_le
          (by have := hn r s; omega) (by norm_num : (1 : ℝ) ≤ 2) (b r s)
    nlinarith [hb_sq r, inv_nonneg.mpr hN_pos.le]
  have hc_str_bound : ∀ s : Fin (S r),
      (n r s : ℝ)⁻¹ * ∑ j : Fin (n r s), |stratumCentered (c r s) j| ^ (2 + δ) ≤
        (2 : ℝ) ^ (2 + δ) * M₀ := fun s ↦ by
    have hsum_le := sum_abs_rpow_stratumCentered_le
      (by have := hn r s; omega) (by linarith : (1 : ℝ) ≤ 2 + δ) (c r s)
    nlinarith [hc_mom r s, inv_nonneg.mpr (Nat.cast_nonneg (n r s) : (0 : ℝ) ≤ n r s),
      Real.rpow_pos_of_pos zero_lt_two (2 + δ)]
  have hlam_id : lam⁻¹ * lam ^ (-(δ / 2)) * ε ^ (-δ) = (lam ^ (1 + δ / 2) * ε ^ δ)⁻¹ := by
    rw [← Real.rpow_neg_one lam, ← Real.rpow_add hlam_pos,
      show (-1 : ℝ) + -(δ / 2) = -(1 + δ / 2) by ring, Real.rpow_neg hlam_pos.le,
      Real.rpow_neg hε.le, mul_inv_rev, mul_comm (ε ^ δ)⁻¹]
  have h2_id : (4 : ℝ) * (2 : ℝ) ^ (2 + δ) = (2 : ℝ) ^ (4 + δ) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_add zero_lt_two]; congr 1; ring
  rw [stratifiedLindebergSum_def, hσ_eq]
  have hsum_step1 :
      (‖t‖ ^ 2)⁻¹ * ∑ s : Fin (S r), (n r s : ℝ)⁻¹ * ∑ i : Fin (n r s), ∑ j : Fin (n r s),
        (if ε < (Real.sqrt (‖t‖ ^ 2))⁻¹ * |projectedBilinearArray (b r) (c r) (u r) s i j|
          then (projectedBilinearArray (b r) (c r) (u r) s i j) ^ 2 else 0) ≤
      (lam ^ (1 + δ / 2) * ε ^ δ)⁻¹ * eps2 ^ δ *
        ((totalStratumSize (n r) : ℝ)⁻¹ *
          ∑ s : Fin (S r), (∑ i : Fin (n r s), ‖vecStratumCentered (b r s) i‖ ^ 2) *
            ((n r s : ℝ)⁻¹ * ∑ j : Fin (n r s), |stratumCentered (c r s) j| ^ (2 + δ))) := by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        hterm_le s i j) (inv_nonneg.mpr (Nat.cast_nonneg _)))
      (inv_nonneg.mpr (sq_nonneg _))).trans_eq ?_
    have hfac : ((‖t‖ ^ 2)⁻¹ * ‖t‖ ^ 2) * (lam⁻¹ * lam ^ (-(δ / 2)) * ε ^ (-δ)) =
        (lam ^ (1 + δ / 2) * ε ^ δ)⁻¹ := by
      rw [inv_mul_cancel₀ (pow_ne_zero 2 ht_pos.ne'), one_mul, hlam_id]
    rw [← hfac]; simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum_step2 :
      (totalStratumSize (n r) : ℝ)⁻¹ *
        ∑ s : Fin (S r), (∑ i : Fin (n r s), ‖vecStratumCentered (b r s) i‖ ^ 2) *
          ((n r s : ℝ)⁻¹ * ∑ j : Fin (n r s), |stratumCentered (c r s) j| ^ (2 + δ)) ≤
      ((2 : ℝ) ^ (2 + δ) * M₀) * (4 * M₀) := by
    have h1 : (totalStratumSize (n r) : ℝ)⁻¹ *
        ∑ s : Fin (S r), (∑ i : Fin (n r s), ‖vecStratumCentered (b r s) i‖ ^ 2) *
          ((n r s : ℝ)⁻¹ * ∑ j : Fin (n r s), |stratumCentered (c r s) j| ^ (2 + δ)) ≤
        ((2 : ℝ) ^ (2 + δ) * M₀) * ((totalStratumSize (n r) : ℝ)⁻¹ *
          ∑ s : Fin (S r), ∑ i : Fin (n r s), ‖vecStratumCentered (b r s) i‖ ^ 2) := by
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦
        mul_le_mul_of_nonneg_left (hc_str_bound s)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (inv_nonneg.mpr hN_pos.le)).trans_eq ?_
      simp only [← Finset.sum_mul]; ring
    exact h1.trans (mul_le_mul_of_nonneg_left hb_sum_bound (by positivity))
  have hfinal : (lam ^ (1 + δ / 2) * ε ^ δ)⁻¹ * eps2 ^ δ *
      (((2 : ℝ) ^ (2 + δ) * M₀) * (4 * M₀)) = η / 2 := by
    dsimp [C_const] at heps2_pow; rw [← heps2_pow, ← h2_id]; ring
  nlinarith [hsum_step1, hsum_step2, hfinal,
    show 0 ≤ (lam ^ (1 + δ / 2) * ε ^ δ)⁻¹ * eps2 ^ δ by positivity]

end Papers.arxiv_2402_14764
