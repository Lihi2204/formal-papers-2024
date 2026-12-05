module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyao Wang and Miles E. Lopes, "Testing
   Elliptical Models in High Dimensions", arXiv:2408.05514, https://arxiv.org/abs/2408.05514.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2408_05514.SampleMoments
public import Papers.arxiv_2408_05514.T2Lyapunov

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import Mathlib.Probability.Independence.Integration

/-!
# Asymptotic Normality and Negligibility of the Second-Half Component `T_{n,2}`

Defines the second-half kurtosis component `testStatT2` (`T_{n,2}`) and establishes its
U-statistic representation (`eq:defofT2`, `eq:definitionofT2useU`), the small stable-rank central
limit theorem for `U` (`lem:UCLT`) and `T_{n,2} / σ_{n,2}` (`prop:T2smallr`), and the large
stable-rank negligibility `T_{n,2} / σ_n →_P 0` (`prop:T2larger`) under standard Lean axioms.

## Main declarations

* `testStatT2`, `testStatT2_def`, `testStatT2_apply`, `measurable_testStatT2`,
  `testStatT2_eq_uStatU_div_vStatV`: definition, measurability, and U-statistic formula for
  `T_{n,2}`.
* `tendstoInDistribution_uStatU_smallRank`: asymptotic normality of `U` when `r(Σ) ≤ C √p`
  (`lem:UCLT`).
* `tendstoInDistribution_testStatT2_smallRank`: `T_{n,2} / σ_{n,2} ⇒ N(0, 1)` when
  `r(Σ) ≤ C √p` (`prop:T2smallr`).
* `tendstoInProbZero_testStatT2_largeRank`: `T_{n,2} / σ_n →_P 0` when `r(Σ) / √p → ∞`
  (`prop:T2larger`).

## Source correspondence

Formalizes `eq:defofT2`, `prop:T2smallr`, `lem:UCLT`, and `prop:T2larger` in
`JASA_resubmit.tex` (`arXiv:2408.05514`).

## Formalization Notes

None in this module.
-/

public section
noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal Topology

namespace Papers.arxiv_2408_05514

/-! ### 1. Second-Half Component Statistic `T_{n,2}` -/

section TestStatT2Def

/-- Second-half kurtosis component `T_{n,2} = √(pn / 2) * ((κ̌ - κ) / 3)` (`eq:defofT2`). -/
def testStatT2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n p : ℕ}
    (S : Matrix (Fin p) (Fin p) ℝ) (X₀ : Ω → EuclideanSpace ℝ (Fin p))
    (x : Fin n → EuclideanSpace ℝ (Fin p)) : ℝ :=
  √(((p : ℝ) * n) / 2) * ((checkKappa x - popKurtosis P S X₀) / 3)

/-- Definitional unfolding of `testStatT2`. -/
theorem testStatT2_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n p : ℕ}
    (S : Matrix (Fin p) (Fin p) ℝ) (X₀ : Ω → EuclideanSpace ℝ (Fin p))
    (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    testStatT2 P S X₀ x = √(((p : ℝ) * n) / 2) * ((checkKappa x - popKurtosis P S X₀) / 3) := by
  rfl

/-- Pointwise evaluation lemma for `testStatT2`. -/
@[simp, grind =]
theorem testStatT2_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n p : ℕ}
    (S : Matrix (Fin p) (Fin p) ℝ) (X₀ : Ω → EuclideanSpace ℝ (Fin p))
    (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    testStatT2 P S X₀ x = √(((p : ℝ) * n) / 2) * ((checkKappa x - popKurtosis P S X₀) / 3) := by
  rfl

/-- `testStatT2 P S X₀` is Borel measurable as a function of the sample array `x`. -/
@[fun_prop]
theorem measurable_testStatT2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n p : ℕ}
    (S : Matrix (Fin p) (Fin p) ℝ) (X₀ : Ω → EuclideanSpace ℝ (Fin p)) :
    Measurable (testStatT2 (n := n) (p := p) P S X₀) := by
  change Measurable fun x ↦ testStatT2 P S X₀ x
  simp_rw [testStatT2_def]
  exact ((measurable_checkKappa.sub measurable_const).div_const 3).const_mul _

/-- U-statistic representation of `testStatT2` (`eq:definitionofT2useU`). -/
theorem testStatT2_eq_uStatU_div_vStatV {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} {X₀ : Ω → EuclideanSpace ℝ (Fin p)}
    {x : Fin n → EuclideanSpace ℝ (Fin p)}
    (hv : vStatV x ≠ 0) (hden : nu S 1 ^ 2 + 2 * nu S 2 ≠ 0) :
    testStatT2 P S X₀ x =
      √(((p : ℝ) * n) / 2) *
        (uStatU x / vStatV x - (varsigmaSq P X₀ - 2 * nu S 2) / (nu S 1 ^ 2 + 2 * nu S 2)) := by
  rw [testStatT2_def]
  congr 1
  have hsub : (checkKappa x - popKurtosis P S X₀) / 3 =
      (checkKappa x / 3 - 1) - (popKurtosis P S X₀ / 3 - 1) := by ring
  rw [hsub, checkKappa_div_three_sub_one hv, popKurtosis_div_three_sub_one P X₀ hden]

end TestStatT2Def

/-! ### 2. Small Stable-Rank Central Limit Theorems (`lem:UCLT`, `prop:T2smallr`) -/

section SmallRankNormal

variable {n p : ℕ → ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
  {P : ∀ k, Measure (Ω k)} {S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
  {u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1}
  {ξ : ∀ k, Fin (n k) → Ω k → ℝ} {τ : ℝ}

private lemma nu_denom_pos (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ) :
    0 < nu (S k) 1 ^ 2 + 2 * nu (S k) 2 := by
  have hnu := nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)
  nlinarith [sq_pos_of_pos hnu.1]

private lemma sigmaSq2_pos (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ) :
    0 < sigmaSq2 (S k) := by
  have hnu := nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)
  have hden := nu_denom_pos h k
  have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
  rw [sigmaSq2_def, divOne_of_ne_zero (sq_pos_of_pos hden).ne']
  exact div_pos
    (mul_pos (by positivity) (add_pos (mul_pos zero_lt_two hnu.2.2) (sq_pos_of_pos hnu.2.1)))
    (sq_pos_of_pos hden)

private lemma sqrt_sigmaSq2_mul_den_sq (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ) :
    (√(sigmaSq2 (S k)) * (nu (S k) 1 ^ 2 + 2 * nu (S k) 2)) ^ 2 =
      (p k : ℝ) * (16 * nu (S k) 4 + 8 * nu (S k) 2 ^ 2) := by
  have hden := nu_denom_pos h k
  rw [mul_pow, Real.sq_sqrt (sigmaSq2_pos h k).le, sigmaSq2_def,
    divOne_of_ne_zero (sq_pos_of_pos hden).ne']
  field_simp [hden.ne']
  ring

private lemma memLp_div_const {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {p : ℝ≥0∞} (hf : MemLp f p μ) (c : ℝ) :
    MemLp (fun x ↦ f x / c) p μ := by
  rw [show (fun x ↦ f x / c) = fun x ↦ c⁻¹ * f x from funext fun _ ↦ by ring]
  exact hf.const_mul c⁻¹

private lemma memLp_finset_sum_pairs_local (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ)
    (s : Finset (Fin (n k))) :
    MemLp (fun ω ↦ ∑ q ∈ (s ×ˢ s).filter (fun q ↦ q.1 < q.2),
      hKernel (n k) (obsVec S u ξ k q.1 ω) (obsVec S u ξ k q.2 ω)) 2 (P k) :=
  MeasureTheory.memLp_finsetSum _ fun _ hq ↦
    memLp_two_hKernel_obsVec h k (Finset.mem_filter.mp hq).2.ne

private lemma sum_filter_lt_pairs_local {m : ℕ} (s : Finset (Fin m))
    (g : Fin m → Fin m → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s.filter (fun j ↦ i < j), g i j) =
      ∑ q ∈ (s ×ˢ s).filter (fun q ↦ q.1 < q.2), g q.1 q.2 := by
  classical
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_filter]

private lemma memLp_two_uStatU_local (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ)
    (hn4 : 4 ≤ n k) : MemLp (fun ω ↦ uStatU (sampleArr S u ξ k ω)) 2 (P k) := by
  classical
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  have hpt : (fun ω ↦ uStatU (sampleArr S u ξ k ω)) =
      fun ω ↦ ((Nat.choose (n k / 2) 2 : ℕ) : ℝ)⁻¹ *
        ∑ q ∈ (secondHalf (n k) ×ˢ secondHalf (n k)).filter (fun q ↦ q.1 < q.2),
          hKernel (n k) (obsVec S u ξ k q.1 ω) (obsVec S u ξ k q.2 ω) :=
    funext fun ω ↦ by
      rw [uStatU_eq_sum_hKernel (h.n_even k) hn4]
      simp_rw [sampleArr_apply]
      rw [sum_filter_lt_pairs_local]
  rw [hpt]
  exact (memLp_finset_sum_pairs_local h k (secondHalf (n k))).const_mul _

private lemma memLp_two_hatU_local (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ) :
    MemLp (fun ω ↦ hatU (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
      (sampleArr S u ξ k ω)) 2 (P k) := by
  have hpt : (fun ω ↦ hatU (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
      (sampleArr S u ξ k ω)) =
      fun ω ↦ (2 / ((n k / 2 : ℕ) : ℝ)) * ∑ i ∈ secondHalf (n k),
        h1Proj (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (obsVec S u ξ k i ω) :=
    funext fun ω ↦ by rw [hatU_def]; simp_rw [sampleArr_apply]
  rw [hpt]
  exact (MeasureTheory.memLp_finsetSum (secondHalf (n k)) fun i _ ↦
    memLp_h1Proj_obsVec h k i (r := 2) (by decide) (by decide)).const_mul _

private lemma tendsto_psi1_div_smallRank (h : IsEllipticalNullArray n p P S u ξ τ)
    (hsmall : ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, stableRank (S k) ≤ C * √(p k : ℝ)) :
    Tendsto (fun k ↦ psi1Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) /
      (4 * nu (S k) 4 + 2 * nu (S k) 2 ^ 2)) atTop (𝓝 1) ∧
      (∀ᶠ k in atTop, 0 < psi1Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) ∧
        nu (S k) 2 ^ 2 ≤ psi1Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)) := by
  have hlim := tendsto_psi1_smallRank h hsmall
  have hratio : Tendsto (fun k ↦ psi1Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) /
      (4 * nu (S k) 4 + 2 * nu (S k) 2 ^ 2) - 1) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa only [abs_zero, mul_zero] using hlim.abs.const_mul (1 / 2 : ℝ))
    refine Eventually.of_forall fun k ↦ ?_
    have hnu4_nn : 0 ≤ nu (S k) 4 := nu_nonneg (h.sigma_posSemidef k) 4
    have hnu2_pos :=
      (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).2.1
    have hnu2_sq := nu_two_sq_pos h k
    have hden_pos : 0 < 4 * nu (S k) 4 + 2 * nu (S k) 2 ^ 2 := by positivity
    have heq : psi1Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) /
        (4 * nu (S k) 4 + 2 * nu (S k) 2 ^ 2) - 1 =
        (nu (S k) 2 ^ 2 / (4 * nu (S k) 4 + 2 * nu (S k) 2 ^ 2)) *
          ((psi1Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) -
            (4 * nu (S k) 4 + 2 * nu (S k) 2 ^ 2)) / nu (S k) 2 ^ 2) := by
      field_simp [hden_pos.ne', hnu2_pos.ne']
    rw [Real.norm_eq_abs, heq, abs_mul,
      abs_of_pos (div_pos hnu2_sq hden_pos)]
    have hle : nu (S k) 2 ^ 2 / (4 * nu (S k) 4 + 2 * nu (S k) 2 ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hden_pos two_pos]; linarith
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  have hratio1 : Tendsto (fun k ↦ psi1Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) /
      (4 * nu (S k) 4 + 2 * nu (S k) 2 ^ 2)) atTop (𝓝 1) := by
    simpa only [sub_add_cancel, zero_add] using hratio.add (tendsto_const_nhds (x := (1 : ℝ)))
  have hev : ∀ᶠ k in atTop,
      0 < psi1Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) ∧
        nu (S k) 2 ^ 2 ≤ psi1Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) := by
    filter_upwards [hratio1.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with k hk
    have hnu4_nn : 0 ≤ nu (S k) 4 := nu_nonneg (h.sigma_posSemidef k) 4
    have hnu2_sq := nu_two_sq_pos h k
    have hden_pos : 0 < 4 * nu (S k) 4 + 2 * nu (S k) 2 ^ 2 := by positivity
    have hlt := (lt_div_iff₀ hden_pos).mp hk
    have hle : nu (S k) 2 ^ 2 ≤
        psi1Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) := by linarith
    exact ⟨lt_of_lt_of_le hnu2_sq hle, hle⟩
  exact ⟨hratio1, hev⟩

private lemma tendsto_var_hatU_div_var_uStatU (h : IsEllipticalNullArray n p P S u ξ τ)
    (hsmall : ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, stableRank (S k) ≤ C * √(p k : ℝ)) :
    Tendsto (fun k ↦ Var[fun ω ↦ hatU (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
        (sampleArr S u ξ k ω); P k] /
      Var[fun ω ↦ uStatU (sampleArr S u ξ k ω); P k]) atTop (𝓝 1) ∧
      (∀ᶠ k in atTop,
        0 < Var[fun ω ↦ hatU (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
          (sampleArr S u ξ k ω); P k] ∧
        Var[fun ω ↦ hatU (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
          (sampleArr S u ξ k ω); P k] ≤
          Var[fun ω ↦ uStatU (sampleArr S u ξ k ω); P k]) := by
  have : ∀ k, IsProbabilityMeasure (P k) := h.isProbabilityMeasure
  obtain ⟨_, hpsi1_ev⟩ := tendsto_psi1_div_smallRank h hsmall
  obtain ⟨M, hM, hM_ev⟩ := exists_bound_psi2_smallRank h hsmall
  have hm_top : Tendsto (fun k ↦ ((n k / 2 : ℕ) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun k ↦ ?_)
      ((tendsto_natCast_atTop_atTop.comp h.n_tendsto).const_mul_atTop
        (by norm_num : (0 : ℝ) < 1 / 2))
    have hle : n k ≤ 2 * (n k / 2) := by obtain ⟨a, ha⟩ := h.n_even k; omega
    have hle_r : (n k : ℝ) ≤ 2 * ((n k / 2 : ℕ) : ℝ) := by exact_mod_cast hle
    dsimp only [Function.comp_apply]
    linarith
  have hm_inv : Tendsto (fun k ↦ (((n k / 2 : ℕ) : ℝ) - 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (hm_top.atTop_add tendsto_const_nhds)
  have hcoef1 : Tendsto (fun k ↦ (((n k / 2 : ℕ) : ℝ) - 2) / (((n k / 2 : ℕ) : ℝ) - 1))
      atTop (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hm_inv
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [(hm_top.eventually_ge_atTop 2)] with k hm2
    have hm1 : ((n k / 2 : ℕ) : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hm1]; ring
  have hrem_zero : Tendsto (fun k ↦
      ((((Nat.choose (n k / 2) 2 : ℕ) : ℝ))⁻¹ *
        psi2Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)) /
      ((4 / ((n k / 2 : ℕ) : ℝ)) *
        psi1Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩))) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun k ↦ div_nonneg
        (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (psi2Param_nonneg _ _ _ _))
        (mul_nonneg (div_nonneg (by norm_num) (Nat.cast_nonneg _)) (psi1Param_nonneg _ _ _ _)))
      ?_ (by simpa only [mul_zero] using hm_inv.const_mul (M / 2))
    filter_upwards [(h.n_tendsto.eventually_ge_atTop 4), hpsi1_ev, hM_ev] with
      k hn4 ⟨hpsi1_pos, hnu2_le⟩ hpsi2_le
    have hm2 : 2 ≤ n k / 2 := by obtain ⟨a, ha⟩ := h.n_even k; omega
    have hm_pos : (0 : ℝ) < ((n k / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n k / 2)
    have hm1_pos : (0 : ℝ) < ((n k / 2 : ℕ) : ℝ) - 1 := by
      have : (2 : ℝ) ≤ ((n k / 2 : ℕ) : ℝ) := by exact_mod_cast hm2
      linarith
    have h2c : ((Nat.choose (n k / 2) 2 : ℕ) : ℝ) =
        ((n k / 2 : ℕ) : ℝ) * (((n k / 2 : ℕ) : ℝ) - 1) / 2 := by
      linarith [two_mul_choose_two (n k / 2)]
    have hpsi2_div : psi2Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) /
        psi1Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) ≤ M :=
      (div_le_iff₀ hpsi1_pos).mpr (hpsi2_le.trans (mul_le_mul_of_nonneg_left hnu2_le hM.le))
    rw [h2c]
    have hrew : ((((n k / 2 : ℕ) : ℝ) * (((n k / 2 : ℕ) : ℝ) - 1) / 2)⁻¹ *
          psi2Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)) /
        ((4 / ((n k / 2 : ℕ) : ℝ)) *
          psi1Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)) =
        (psi2Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) /
          psi1Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)) *
          ((((n k / 2 : ℕ) : ℝ) - 1)⁻¹ / 2) := by
      field_simp [hm_pos.ne', hm1_pos.ne', hpsi1_pos.ne']; ring
    rw [hrew]
    calc (psi2Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) /
            psi1Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)) *
          ((((n k / 2 : ℕ) : ℝ) - 1)⁻¹ / 2)
        ≤ M * ((((n k / 2 : ℕ) : ℝ) - 1)⁻¹ / 2) := by gcongr
      _ = (M / 2) * (((n k / 2 : ℕ) : ℝ) - 1)⁻¹ := by ring
  have hvar_U_div : Tendsto (fun k ↦ Var[fun ω ↦ uStatU (sampleArr S u ξ k ω); P k] /
      Var[fun ω ↦ hatU (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
        (sampleArr S u ξ k ω); P k]) atTop (𝓝 1) := by
    have hsum : Tendsto (fun k ↦
        (((n k / 2 : ℕ) : ℝ) - 2) / (((n k / 2 : ℕ) : ℝ) - 1) +
        ((((Nat.choose (n k / 2) 2 : ℕ) : ℝ))⁻¹ *
          psi2Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)) /
        ((4 / ((n k / 2 : ℕ) : ℝ)) *
          psi1Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩))) atTop (𝓝 1) := by
      simpa only [add_zero] using hcoef1.add hrem_zero
    refine hsum.congr' ?_
    filter_upwards [(h.n_tendsto.eventually_ge_atTop 4), hpsi1_ev] with k hn4 ⟨hpsi1_pos, _⟩
    have hm2 : 2 ≤ n k / 2 := by obtain ⟨a, ha⟩ := h.n_even k; omega
    have hm_pos : (0 : ℝ) < ((n k / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n k / 2)
    have hm1_pos : (0 : ℝ) < ((n k / 2 : ℕ) : ℝ) - 1 := by
      have : (2 : ℝ) ≤ ((n k / 2 : ℕ) : ℝ) := by exact_mod_cast hm2
      linarith
    have h2c : ((Nat.choose (n k / 2) 2 : ℕ) : ℝ) =
        ((n k / 2 : ℕ) : ℝ) * (((n k / 2 : ℕ) : ℝ) - 1) / 2 := by
      linarith [two_mul_choose_two (n k / 2)]
    rw [variance_uStatU_eq h k hn4, variance_hatU_eq h k, add_div]
    congr 1
    rw [h2c]
    field_simp [hm_pos.ne', hm1_pos.ne', hpsi1_pos.ne']
    ring
  have hvar_inv : Tendsto (fun k ↦ Var[fun ω ↦ hatU (n k) (p k) (P k)
        (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω); P k] /
      Var[fun ω ↦ uStatU (sampleArr S u ξ k ω); P k]) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using hvar_U_div.inv₀ one_ne_zero
  have hvar_ev : ∀ᶠ k in atTop,
      0 < Var[fun ω ↦ hatU (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
        (sampleArr S u ξ k ω); P k] ∧
      Var[fun ω ↦ hatU (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
        (sampleArr S u ξ k ω); P k] ≤
        Var[fun ω ↦ uStatU (sampleArr S u ξ k ω); P k] := by
    filter_upwards [(h.n_tendsto.eventually_ge_atTop 4), hpsi1_ev] with k hn4 ⟨hpsi1_pos, _⟩
    have hm_pos : (0 : ℝ) < ((n k / 2 : ℕ) : ℝ) := by
      obtain ⟨a, ha⟩ := h.n_even k; exact_mod_cast (by omega : 0 < n k / 2)
    have hhat_pos : 0 < Var[fun ω ↦ hatU (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
        (sampleArr S u ξ k ω); P k] := by
      rw [variance_hatU_eq h k]; exact mul_pos (div_pos (by norm_num) hm_pos) hpsi1_pos
    have hres_nn : 0 ≤ Var[fun ω ↦ uStatU (sampleArr S u ξ k ω); P k] -
        Var[fun ω ↦ hatU (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
          (sampleArr S u ξ k ω); P k] := by
      rw [← integral_uStatU_sub_thetaU_sub_hatU_sq_eq h k hn4]
      exact integral_nonneg fun _ ↦ sq_nonneg _
    exact ⟨hhat_pos, by linarith⟩
  exact ⟨hvar_inv, hvar_ev⟩

private lemma tendstoInProbZero_uStatU_sub_hatU (h : IsEllipticalNullArray n p P S u ξ τ)
    (hsmall : ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, stableRank (S k) ≤ C * √(p k : ℝ)) :
    TendstoInProbZero P (fun k ω ↦
      (uStatU (sampleArr S u ξ k ω) -
        thetaU (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)) /
        √(Var[fun ω ↦ uStatU (sampleArr S u ξ k ω); P k]) -
      hatU (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) /
        √(Var[fun ω ↦ hatU (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
          (sampleArr S u ξ k ω); P k])) := by
  have : ∀ k, IsProbabilityMeasure (P k) := h.isProbabilityMeasure
  obtain ⟨hratio, hvar_ev⟩ := tendsto_var_hatU_div_var_uStatU h hsmall
  have hsqrt_lim : Tendsto (fun k ↦ √(Var[fun ω ↦ hatU (n k) (p k) (P k)
        (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω); P k] /
      Var[fun ω ↦ uStatU (sampleArr S u ξ k ω); P k])) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.sqrt_one] using
      (Real.continuous_sqrt.tendsto 1).comp hratio
  have hbound_lim : Tendsto (fun k ↦ 2 * (1 - Var[fun ω ↦ hatU (n k) (p k) (P k)
        (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω); P k] /
      Var[fun ω ↦ uStatU (sampleArr S u ξ k ω); P k]) +
      2 * (√(Var[fun ω ↦ hatU (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
        (sampleArr S u ξ k ω); P k] /
      Var[fun ω ↦ uStatU (sampleArr S u ξ k ω); P k]) - 1) ^ 2) atTop (𝓝 0) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hratio).const_mul 2
    have h2 := ((hsqrt_lim.sub (tendsto_const_nhds (x := (1 : ℝ)))).pow 2).const_mul 2
    simpa only [sub_self, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero] using h1.add h2
  refine TendstoInProbZero.of_integral_sq_tendsto ?_ (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hbound_lim
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    ?_)
  · filter_upwards [(h.n_tendsto.eventually_ge_atTop 4)] with k hn4
    have hU := (memLp_two_uStatU_local h k hn4).sub
      (memLp_const (thetaU (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)))
    have hH := memLp_two_hatU_local h k
    exact ((memLp_div_const hU _).sub (memLp_div_const hH _)).integrable_sq
  · filter_upwards [(h.n_tendsto.eventually_ge_atTop 4), hvar_ev] with k hn4 ⟨hhat_pos, hle⟩
    have hU_pos : 0 < Var[fun ω ↦ uStatU (sampleArr S u ξ k ω); P k] :=
      lt_of_lt_of_le hhat_pos hle
    let X₀ := obsVec S u ξ k ⟨0, h.n_pos k⟩
    let U : Ω k → ℝ := fun ω ↦ uStatU (sampleArr S u ξ k ω)
    let H : Ω k → ℝ := fun ω ↦ hatU (n k) (p k) (P k) X₀ (sampleArr S u ξ k ω)
    let θ := thetaU (n k) (p k) (P k) X₀
    let vU := Var[U; P k]
    let vH := Var[H; P k]
    have hvU_pos : 0 < vU := hU_pos
    have hvH_pos : 0 < vH := hhat_pos
    have hR_int : Integrable (fun ω ↦ ((U ω - θ - H ω) / √vU) ^ 2) (P k) := by
      have hi := (integrable_uStatU_sub_thetaU_sub_hatU_sq h k hn4).div_const vU
      refine hi.congr (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [U, H, θ, vU]
      rw [div_pow, Real.sq_sqrt hU_pos.le]
    have hH_mem : MemLp H 2 (P k) := memLp_two_hatU_local h k
    have hH_sq_int : Integrable (fun ω ↦ ((1 / √vU - 1 / √vH) * H ω) ^ 2) (P k) :=
      (hH_mem.const_mul (1 / √vU - 1 / √vH)).integrable_sq
    have hpt (ω : Ω k) : ((U ω - θ) / √vU - H ω / √vH) ^ 2 ≤
        2 * ((U ω - θ - H ω) / √vU) ^ 2 + 2 * ((1 / √vU - 1 / √vH) * H ω) ^ 2 := by
      have hsplit : (U ω - θ) / √vU - H ω / √vH =
          (U ω - θ - H ω) / √vU + (1 / √vU - 1 / √vH) * H ω := by ring
      rw [hsplit]
      nlinarith [sq_nonneg ((U ω - θ - H ω) / √vU - (1 / √vU - 1 / √vH) * H ω)]
    have hE1 : ∫ ω, ((U ω - θ - H ω) / √vU) ^ 2 ∂P k = 1 - vH / vU := by
      have heq : (fun ω ↦ ((U ω - θ - H ω) / √vU) ^ 2) =
          fun ω ↦ (U ω - θ - H ω) ^ 2 / vU := funext fun ω ↦ by
        rw [div_pow, Real.sq_sqrt hvU_pos.le]
      rw [heq, integral_div, integral_uStatU_sub_thetaU_sub_hatU_sq_eq h k hn4]
      change (vU - vH) / vU = 1 - vH / vU
      field_simp [hvU_pos.ne']
    have hE2 : ∫ ω, ((1 / √vU - 1 / √vH) * H ω) ^ 2 ∂P k = (√(vH / vU) - 1) ^ 2 := by
      have hsq : (fun ω ↦ ((1 / √vU - 1 / √vH) * H ω) ^ 2) =
          fun ω ↦ (1 / √vU - 1 / √vH) ^ 2 * H ω ^ 2 := funext fun _ ↦ mul_pow _ _ _
      have hEH2 : ∫ ω, H ω ^ 2 ∂P k = vH := by
        rw [← variance_of_integral_eq_zero hH_mem.aestronglyMeasurable.aemeasurable
          (integral_hatU_eq_zero h k)]
      rw [hsq, integral_const_mul, hEH2, Real.sqrt_div hvH_pos.le]
      have hsq1 : 0 < √vU := Real.sqrt_pos.mpr hvU_pos
      have hsq2 : 0 < √vH := Real.sqrt_pos.mpr hvH_pos
      field_simp [hsq1.ne', hsq2.ne']
      rw [Real.sq_sqrt hvH_pos.le]
      ring
    have hU_mem := (memLp_two_uStatU_local h k hn4).sub (memLp_const θ)
    have hint_lhs : Integrable (fun ω ↦ ((U ω - θ) / √vU - H ω / √vH) ^ 2) (P k) :=
      ((memLp_div_const hU_mem _).sub (memLp_div_const hH_mem _)).integrable_sq
    calc ∫ ω, ((U ω - θ) / √vU - H ω / √vH) ^ 2 ∂P k
        ≤ ∫ ω, (2 * ((U ω - θ - H ω) / √vU) ^ 2 +
            2 * ((1 / √vU - 1 / √vH) * H ω) ^ 2) ∂P k :=
          integral_mono hint_lhs ((hR_int.const_mul 2).add (hH_sq_int.const_mul 2)) hpt
      _ = 2 * ∫ ω, ((U ω - θ - H ω) / √vU) ^ 2 ∂P k +
            2 * ∫ ω, ((1 / √vU - 1 / √vH) * H ω) ^ 2 ∂P k := by
          rw [integral_add (hR_int.const_mul 2) (hH_sq_int.const_mul 2),
            integral_const_mul, integral_const_mul]
      _ = 2 * (1 - vH / vU) + 2 * (√(vH / vU) - 1) ^ 2 := by rw [hE1, hE2]

private lemma tendstoInDistribution_hatU_smallRank (h : IsEllipticalNullArray n p P S u ξ τ)
    [∀ k, IsProbabilityMeasure (P k)]
    (hsmall : ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, stableRank (S k) ≤ C * √(p k : ℝ)) :
    TendstoInDistribution (fun k ω ↦
      hatU (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) /
        √(Var[fun ω ↦ hatU (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
          (sampleArr S u ξ k ω); P k]))
      atTop id P (gaussianReal 0 1) := by
  obtain ⟨_, hpsi1_ev⟩ := tendsto_psi1_div_smallRank h hsmall
  have hev_all : ∀ᶠ k in atTop, 4 ≤ n k ∧
      0 < psi1Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) :=
    ((h.n_tendsto.eventually_ge_atTop 4).and hpsi1_ev).mono fun k hk ↦ ⟨hk.1, hk.2.1⟩
  obtain ⟨K, hK⟩ := eventually_atTop.mp hev_all
  let idx (k j : ℕ) : Fin (n k) :=
    if hj : n k / 2 + j < n k then ⟨n k / 2 + j, hj⟩ else ⟨0, h.n_pos k⟩
  have hidx_lt (k j : ℕ) (hk : 4 ≤ n k) (hj : j < n k / 2) :
      idx k j = ⟨n k / 2 + j, by obtain ⟨a, ha⟩ := h.n_even k; omega⟩ := by
    have hlt : n k / 2 + j < n k := by obtain ⟨a, ha⟩ := h.n_even k; omega
    simp [idx, hlt]
  let m : ℕ → ℕ := fun r ↦ n (r + K) / 2
  have hm_ge1 : ∀ r, 1 ≤ m r := fun r ↦ by
    have h4 := (hK (r + K) (Nat.le_add_left K r)).1
    obtain ⟨a, ha⟩ := h.n_even (r + K); dsimp only [m]; omega
  let Y : (r : ℕ) → ℕ → Ω (r + K) → ℝ := fun r j ω ↦
    h1Proj (n (r + K)) (p (r + K)) (P (r + K)) (obsVec S u ξ (r + K) ⟨0, h.n_pos (r + K)⟩)
      (obsVec S u ξ (r + K) (idx (r + K) j) ω)
  let μ : ℕ → ℝ := fun _ ↦ 0
  let v : ℕ → ℝ := fun r ↦
    psi1Param (n (r + K)) (p (r + K)) (P (r + K)) (obsVec S u ξ (r + K) ⟨0, h.n_pos (r + K)⟩)
  have hv_pos : ∀ r, 0 < v r := fun r ↦ (hK (r + K) (Nat.le_add_left K r)).2
  have hindep : ∀ r, iIndepFun ((Finset.range (m r)).restrict (Y r)) (P (r + K)) := by
    intro r
    let g : ↥(Finset.range (m r)) → Fin (n (r + K)) := fun j ↦ idx (r + K) j.1
    have hg_inj : Function.Injective g := by
      intro j₁ j₂ hjj
      have h4 := (hK (r + K) (Nat.le_add_left K r)).1
      have h1 := hidx_lt (r + K) j₁.1 h4 (Finset.mem_range.mp j₁.2)
      have h2 := hidx_lt (r + K) j₂.1 h4 (Finset.mem_range.mp j₂.2)
      have hval : (g j₁).val = (g j₂).val := congrArg Fin.val hjj
      dsimp only [g] at hval
      rw [h1, h2] at hval
      dsimp only at hval
      exact Subtype.ext (by omega)
    have hind0 := (h.iIndepFun_obsVec (r + K)).comp
      (fun _ ↦ h1Proj (n (r + K)) (p (r + K)) (P (r + K))
        (obsVec S u ξ (r + K) ⟨0, h.n_pos (r + K)⟩))
      (fun _ ↦ (continuous_h1Proj_obsVec h (r + K)).measurable)
    exact hind0.precomp (g := g) hg_inj
  have hident : ∀ r, ∀ j < m r, IdentDistrib (Y r j) (Y r 0) (P (r + K)) (P (r + K)) := by
    intro r j _
    have hm1 := (continuous_h1Proj_obsVec h (r + K)).measurable
    have hidj := (h.identDistrib_obsVec (r + K) (idx (r + K) j)).comp hm1
    have hid0 := (h.identDistrib_obsVec (r + K) (idx (r + K) 0)).comp hm1
    exact hidj.trans hid0.symm
  have hμ : ∀ r, ∫ ω, Y r 0 ω ∂P (r + K) = μ r := fun r ↦
    integral_h1Proj_obsVec_eq_zero h (r + K) (idx (r + K) 0)
  have hv : ∀ r, ∫ ω, (Y r 0 ω - μ r) ^ 2 ∂P (r + K) = v r := by
    intro r
    simp only [μ, sub_zero]
    rw [← variance_of_integral_eq_zero
      (memLp_h1Proj_obsVec h (r + K) (idx (r + K) 0) (r := 2) (by decide)
        (by decide)).aestronglyMeasurable.aemeasurable
      (integral_h1Proj_obsVec_eq_zero h (r + K) (idx (r + K) 0)),
      psi1Param_eq_variance_obsVec h (r + K) (idx (r + K) 0)]
  have hint : ∀ r, Integrable (fun ω ↦ |Y r 0 ω - μ r| ^ (2 + 2 : ℝ)) (P (r + K)) := by
    intro r
    simp only [μ, sub_zero]
    have hm4 := (memLp_h1Proj_obsVec h (r + K) (idx (r + K) 0) (r := 4) (by decide)
      le_rfl).integrable_norm_pow (by decide : 4 ≠ 0)
    refine hm4.congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, show (2 + 2 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hlyap : Tendsto (fun r ↦ (m r : ℝ) ^ (-(2 : ℝ) / 2) * v r ^ (-(2 + 2 : ℝ) / 2) *
      ∫ ω, |Y r 0 ω - μ r| ^ (2 + 2 : ℝ) ∂P (r + K)) atTop (𝓝 0) := by
    have hbase := ((tendsto_h1Proj_fourth_moment_div h hsmall).comp
      (tendsto_add_atTop_nat K)).const_mul 2
    rw [mul_zero] at hbase
    refine hbase.congr' (Eventually.of_forall fun r ↦ ?_)
    dsimp only [Function.comp_apply]
    have h4 := (hK (r + K) (Nat.le_add_left K r)).1
    have hn_pos : (0 : ℝ) < n (r + K) := Nat.cast_pos.mpr (h.n_pos (r + K))
    have hm_pos : (0 : ℝ) < m r := Nat.cast_pos.mpr (hm_ge1 r)
    have hn_eq : (n (r + K) : ℝ) = 2 * (m r : ℝ) := by
      exact_mod_cast (by obtain ⟨a, ha⟩ := h.n_even (r + K); dsimp [m]; omega :
        n (r + K) = 2 * m r)
    have hid_pow4 : ∫ ω, |Y r 0 ω - μ r| ^ (2 + 2 : ℝ) ∂P (r + K) =
        ∫ ω, h1Proj (n (r + K)) (p (r + K)) (P (r + K))
          (obsVec S u ξ (r + K) ⟨0, h.n_pos (r + K)⟩)
          (obsVec S u ξ (r + K) ⟨0, h.n_pos (r + K)⟩ ω) ^ 4 ∂P (r + K) := by
      have hid := ((h.identDistrib_obsVec (r + K) (idx (r + K) 0)).comp
        (u := fun x ↦ h1Proj (n (r + K)) (p (r + K)) (P (r + K))
          (obsVec S u ξ (r + K) ⟨0, h.n_pos (r + K)⟩) x ^ 4)
        ((continuous_h1Proj_obsVec h (r + K)).pow 4).measurable).integral_eq
      dsimp only [Function.comp_apply] at hid
      rw [← hid]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Y, μ, Function.comp_apply]
      rw [sub_zero, show (2 + 2 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    have hvar_eq : Var[fun ω ↦ h1Proj (n (r + K)) (p (r + K)) (P (r + K))
        (obsVec S u ξ (r + K) ⟨0, h.n_pos (r + K)⟩)
        (obsVec S u ξ (r + K) ⟨0, h.n_pos (r + K)⟩ ω); P (r + K)] = v r :=
      psi1Param_eq_variance_obsVec h (r + K) ⟨0, h.n_pos (r + K)⟩
    have hm_rpow : (m r : ℝ) ^ (-(2 : ℝ) / 2) = (m r : ℝ)⁻¹ := by
      rw [show -(2 : ℝ) / 2 = ((-1 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, _root_.zpow_neg_one]
    have hv_rpow : v r ^ (-(2 + 2 : ℝ) / 2) = (v r ^ 2)⁻¹ := by
      rw [show -(2 + 2 : ℝ) / 2 = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, _root_.zpow_neg,
        zpow_two, sq]
    rw [hid_pow4, hvar_eq, hm_rpow, hv_rpow, hn_eq]
    field_simp [hm_pos.ne', (hv_pos r).ne']
  have hclt := ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub_of_lyapunov
    hm_ge1 two_pos hindep hident hμ hv hv_pos hint hlyap (HasLaw.id (μ := gaussianReal 0 1))
  have hshift_eq : (fun r ω ↦ (√((m r : ℝ) * v r))⁻¹ *
        ∑ j ∈ Finset.range (m r), (Y r j ω - μ r)) =
      fun r ω ↦ hatU (n (r + K)) (p (r + K)) (P (r + K))
        (obsVec S u ξ (r + K) ⟨0, h.n_pos (r + K)⟩) (sampleArr S u ξ (r + K) ω) /
        √(Var[fun ω ↦ hatU (n (r + K)) (p (r + K)) (P (r + K))
          (obsVec S u ξ (r + K) ⟨0, h.n_pos (r + K)⟩) (sampleArr S u ξ (r + K) ω);
          P (r + K)]) := by
    ext r ω
    have hsum_eq : ∑ j ∈ Finset.range (m r), (Y r j ω - μ r) =
        ∑ i ∈ secondHalf (n (r + K)),
          h1Proj (n (r + K)) (p (r + K)) (P (r + K))
            (obsVec S u ξ (r + K) ⟨0, h.n_pos (r + K)⟩) (obsVec S u ξ (r + K) i ω) := by
      refine Finset.sum_bij (fun j _ ↦ idx (r + K) j) ?_ ?_ ?_ ?_
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        have h4 := (hK (r + K) (Nat.le_add_left K r)).1
        rw [hidx_lt (r + K) j h4 hj', mem_secondHalf]
        simp
      · intro j₁ hj₁ j₂ hj₂ hjj
        have h4 := (hK (r + K) (Nat.le_add_left K r)).1
        have hval : (idx (r + K) j₁).val = (idx (r + K) j₂).val := congrArg Fin.val hjj
        rw [hidx_lt (r + K) j₁ h4 (Finset.mem_range.mp hj₁),
          hidx_lt (r + K) j₂ h4 (Finset.mem_range.mp hj₂)] at hval
        dsimp only at hval
        omega
      · intro i hi
        rw [mem_secondHalf] at hi
        have hn_even := h.n_even (r + K)
        have h4 := (hK (r + K) (Nat.le_add_left K r)).1
        refine ⟨i.1 - n (r + K) / 2, Finset.mem_range.mpr ?_, ?_⟩
        · obtain ⟨a, ha⟩ := hn_even; have hi_lt := i.2; dsimp [m]; omega
        · have hjlt : i.1 - n (r + K) / 2 < m r := by
            obtain ⟨a, ha⟩ := hn_even; have hi_lt := i.2; dsimp [m]; omega
          rw [hidx_lt (r + K) (i.1 - n (r + K) / 2) h4 hjlt]
          exact Fin.ext (by dsimp only; omega)
      · intro j _; simp only [Y, μ, sub_zero]
    rw [hsum_eq, hatU_def, variance_hatU_eq h (r + K)]
    simp_rw [sampleArr_apply]
    change (√((m r : ℝ) * v r))⁻¹ * _ =
      ((2 / (m r : ℝ)) * _) / √((4 / (m r : ℝ)) * v r)
    have hm_pos : (0 : ℝ) < m r := Nat.cast_pos.mpr (hm_ge1 r)
    have hv_r : 0 < v r := hv_pos r
    have hscale : (√((m r : ℝ) * v r))⁻¹ = (2 / (m r : ℝ)) / √((4 / (m r : ℝ)) * v r) := by
      rw [Real.sqrt_mul hm_pos.le, Real.sqrt_mul (div_nonneg (by norm_num) hm_pos.le),
        Real.sqrt_div (by norm_num), show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq zero_le_two]]
      have hsq_m : 0 < √(m r : ℝ) := Real.sqrt_pos.mpr hm_pos
      have hsq_v : 0 < √(v r) := Real.sqrt_pos.mpr hv_r
      field_simp [hm_pos.ne', hsq_m.ne', hsq_v.ne']
      rw [Real.sq_sqrt hm_pos.le]
    rw [hscale, mul_div_right_comm]
  rw [hshift_eq] at hclt
  have hmeas : ∀ k, AEMeasurable (fun ω ↦
      hatU (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) (sampleArr S u ξ k ω) /
        √(Var[fun ω ↦ hatU (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
          (sampleArr S u ξ k ω); P k])) (P k) := fun k ↦
    ((memLp_two_hatU_local h k).aestronglyMeasurable.aemeasurable).div_const _
  exact TendstoInDistribution.mk hmeas aemeasurable_id
    ((tendsto_add_atTop_iff_nat K).mp hclt.tendsto)

private lemma exists_bound_varsigmaSq_div_nu_two_smallRank
    (h : IsEllipticalNullArray n p P S u ξ τ)
    (hsmall : ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, stableRank (S k) ≤ C * √(p k : ℝ)) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ᶠ k in atTop,
      |varsigmaSq (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)| ≤ K₀ * nu (S k) 2 := by
  obtain ⟨C, hC, hC_ev⟩ := hsmall
  have hsr := (smallRank_nu_bounds h hC_ev).1
  have hr2 := tendsto_ellipticalRatio_one h 2 (by decide)
  have hpr2 := tendsto_mul_ellipticalRatio_two_sub_one h
  refine ⟨(|τ - 2| + 1) * C + 4, by positivity, ?_⟩
  filter_upwards [hsr, hr2.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
    hr2.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    hpr2.eventually (Metric.ball_mem_nhds (τ - 2) one_pos)] with
    k hnu12 hr2_lt hr2_gt hpr2_ball
  have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
  have hnu2_pos :=
    (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).2.1
  have hp_ge1 : (1 : ℝ) ≤ √(p k : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast h.p_pos k)
  have hpr2_abs : |(p k : ℝ) * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1)| ≤
      |τ - 2| + 1 := by
    rw [Real.dist_eq] at hpr2_ball
    linarith [abs_sub_abs_le_abs_sub ((p k : ℝ) *
      (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1)) (τ - 2)]
  have hterm1 : |(ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1) * nu (S k) 1 ^ 2| ≤
      (|τ - 2| + 1) * C * nu (S k) 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (nu (S k) 1))]
    calc |ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1| * nu (S k) 1 ^ 2
        ≤ |ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1| *
            (C * √(p k : ℝ) * nu (S k) 2) := by gcongr
      _ = (|(p k : ℝ) * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1)| *
            (√(p k : ℝ) / (p k : ℝ))) * C * nu (S k) 2 := by
          rw [abs_mul, abs_of_pos hp_pos]; field_simp [hp_pos.ne']
      _ ≤ ((|τ - 2| + 1) * 1) * C * nu (S k) 2 := by
          have hsqrt_le : √(p k : ℝ) / (p k : ℝ) ≤ 1 := by
            rw [div_le_one hp_pos]
            calc √(p k : ℝ) ≤ √(p k : ℝ) * √(p k : ℝ) := le_mul_of_one_le_right
                  (Real.sqrt_nonneg _) hp_ge1
              _ = p k := Real.mul_self_sqrt hp_pos.le
          gcongr
      _ = (|τ - 2| + 1) * C * nu (S k) 2 := by ring
  have hterm2 : |2 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 * nu (S k) 2| ≤
      4 * nu (S k) 2 := by
    rw [abs_mul, abs_of_pos hnu2_pos, abs_of_nonneg (by linarith)]
    nlinarith
  have heq : varsigmaSq (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) =
      (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1) * nu (S k) 1 ^ 2 +
        2 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 * nu (S k) 2 := by
    rw [varsigmaSq_obsVec_eq h k ⟨0, h.n_pos k⟩]; ring
  rw [heq]
  exact (abs_add_le _ _).trans (by linarith)

private lemma tendsto_thetaU_sub_mu_div_smallRank (h : IsEllipticalNullArray n p P S u ξ τ)
    (hsmall : ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, stableRank (S k) ≤ C * √(p k : ℝ)) :
    Tendsto (fun k ↦
      (thetaU (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) -
        (varsigmaSq (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) - 2 * nu (S k) 2)) /
        (√(2 / ((n k : ℝ) * (p k : ℝ))) * √(sigmaSq2 (S k)) *
          (nu (S k) 1 ^ 2 + 2 * nu (S k) 2))) atTop (𝓝 0) := by
  obtain ⟨K₀, _, hK₀_ev⟩ := exists_bound_varsigmaSq_div_nu_two_smallRank h hsmall
  have hn_sqrt_inv : Tendsto (fun k ↦ (√(n k : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp h.n_tendsto))
  refine squeeze_zero_norm' ?_
    (by simpa only [mul_zero] using hn_sqrt_inv.const_mul (K₀ + 1))
  filter_upwards [(h.n_tendsto.eventually_ge_atTop 2), hK₀_ev] with k hn2 hvs_le
  have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (h.n_pos k)
  have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
  have hnu2_pos :=
    (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).2.1
  have hnu4_nn : 0 ≤ nu (S k) 4 := nu_nonneg (h.sigma_posSemidef k) 4
  have hden := nu_denom_pos h k
  have hD_pos : 0 < √(2 / ((n k : ℝ) * (p k : ℝ))) * √(sigmaSq2 (S k)) *
      (nu (S k) 1 ^ 2 + 2 * nu (S k) 2) :=
    mul_pos (mul_pos (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_pos.mpr (sigmaSq2_pos h k))) hden
  have hD_sq : (√(2 / ((n k : ℝ) * (p k : ℝ))) * √(sigmaSq2 (S k)) *
      (nu (S k) 1 ^ 2 + 2 * nu (S k) 2)) ^ 2 =
      (2 / (n k : ℝ)) * (16 * nu (S k) 4 + 8 * nu (S k) 2 ^ 2) := by
    rw [mul_assoc, mul_pow, Real.sq_sqrt (by positivity), sqrt_sigmaSq2_mul_den_sq h k]
    field_simp [hn_pos.ne', hp_pos.ne']
  have hD_lb : 4 * nu (S k) 2 / √(n k : ℝ) ≤
      √(2 / ((n k : ℝ) * (p k : ℝ))) * √(sigmaSq2 (S k)) *
        (nu (S k) 1 ^ 2 + 2 * nu (S k) 2) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * nu (S k) 2 / √(n k : ℝ)),
      ← Real.sqrt_sq hD_pos.le]
    refine Real.sqrt_le_sqrt ?_
    rw [hD_sq, div_pow, Real.sq_sqrt hn_pos.le]
    have : 16 * nu (S k) 2 ^ 2 / (n k : ℝ) ≤
        (2 / (n k : ℝ)) * (16 * nu (S k) 4 + 8 * nu (S k) 2 ^ 2) := by
      rw [div_eq_mul_inv, div_eq_mul_inv (2 : ℝ)]
      nlinarith [inv_nonneg.mpr hn_pos.le]
    exact this.trans_eq' (by ring)
  have hnum_eq : thetaU (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) -
      (varsigmaSq (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) - 2 * nu (S k) 2) =
      -(4 * ((n k : ℝ) - 2) / (n k : ℝ) ^ 2) *
        varsigmaSq (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) + (4 / (n k : ℝ)) * nu (S k) 2 := by
    rw [thetaU_eq h k]; field_simp [hn_pos.ne']; ring
  have hcoef_le : |4 * ((n k : ℝ) - 2) / (n k : ℝ) ^ 2| ≤ 4 / (n k : ℝ) := by
    have hn2r : (2 : ℝ) ≤ n k := by exact_mod_cast hn2
    rw [abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)),
      div_le_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos]
    nlinarith
  have hnum_le : |thetaU (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) -
      (varsigmaSq (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) - 2 * nu (S k) 2)| ≤
      (4 * (K₀ + 1) / (n k : ℝ)) * nu (S k) 2 := by
    rw [hnum_eq]
    calc |-(4 * ((n k : ℝ) - 2) / (n k : ℝ) ^ 2) *
            varsigmaSq (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) + (4 / (n k : ℝ)) * nu (S k) 2|
        ≤ |-(4 * ((n k : ℝ) - 2) / (n k : ℝ) ^ 2) *
            varsigmaSq (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)| + |(4 / (n k : ℝ)) * nu (S k) 2| :=
          abs_add_le _ _
      _ = |4 * ((n k : ℝ) - 2) / (n k : ℝ) ^ 2| *
            |varsigmaSq (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)| +
            (4 / (n k : ℝ)) * nu (S k) 2 := by
          rw [abs_mul, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 / n k),
            abs_of_pos hnu2_pos]
      _ ≤ (4 / (n k : ℝ)) * (K₀ * nu (S k) 2) + (4 / (n k : ℝ)) * nu (S k) 2 := by gcongr
      _ = (4 * (K₀ + 1) / (n k : ℝ)) * nu (S k) 2 := by ring
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hD_pos]
  calc |thetaU (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) -
          (varsigmaSq (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) - 2 * nu (S k) 2)| /
        (√(2 / ((n k : ℝ) * (p k : ℝ))) * √(sigmaSq2 (S k)) *
          (nu (S k) 1 ^ 2 + 2 * nu (S k) 2))
      ≤ ((4 * (K₀ + 1) / (n k : ℝ)) * nu (S k) 2) / (4 * nu (S k) 2 / √(n k : ℝ)) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) hD_lb
    _ = (K₀ + 1) * (√(n k : ℝ))⁻¹ := by
        have hsqn : 0 < √(n k : ℝ) := Real.sqrt_pos.mpr hn_pos
        field_simp [hn_pos.ne', hnu2_pos.ne', hsqn.ne']
        rw [Real.sq_sqrt hn_pos.le]

/-- Central limit theorem for `U` in the small stable-rank regime (`lem:UCLT`). -/
theorem tendstoInDistribution_uStatU_smallRank
    {n p : ℕ → ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
    {u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1}
    {ξ : ∀ k, Fin (n k) → Ω k → ℝ} {τ : ℝ}
    (h : IsEllipticalNullArray n p P S u ξ τ)
    (hsmall : ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, stableRank (S k) ≤ C * √(p k : ℝ)) :
    TendstoInDistribution
      (fun k ω ↦ √(((n k : ℝ) * (p k : ℝ)) / 2) *
        (uStatU (sampleArr S u ξ k ω) -
          (varsigmaSq (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) - 2 * nu (S k) 2)) /
        (√(sigmaSq2 (S k)) * (nu (S k) 1 ^ 2 + 2 * nu (S k) 2)))
      atTop id P (gaussianReal 0 1) := by
  let X₀ := fun k ↦ obsVec S u ξ k ⟨0, h.n_pos k⟩
  let U := fun k ω ↦ uStatU (sampleArr S u ξ k ω)
  let H := fun k ω ↦ hatU (n k) (p k) (P k) (X₀ k) (sampleArr S u ξ k ω)
  let θ := fun k ↦ thetaU (n k) (p k) (P k) (X₀ k)
  let μ := fun k ↦ varsigmaSq (P k) (X₀ k) - 2 * nu (S k) 2
  let D := fun k ↦ √(2 / ((n k : ℝ) * (p k : ℝ))) * √(sigmaSq2 (S k)) *
    (nu (S k) 1 ^ 2 + 2 * nu (S k) 2)
  have hhat := tendstoInDistribution_hatU_smallRank h hsmall
  have hdiff_oP := tendstoInProbZero_uStatU_sub_hatU h hsmall
  have hU_meas : ∀ k, AEMeasurable (fun ω ↦ U k ω - θ k) (P k) := fun k ↦
    ((measurable_uStatU.comp_aemeasurable (h.aemeasurable_sampleArr k)).sub_const _)
  have hH_meas : ∀ k, AEMeasurable (fun ω ↦ H k ω / √(Var[H k; P k])) (P k) := fun k ↦
    ((memLp_two_hatU_local h k).aestronglyMeasurable.aemeasurable).div_const _
  have hU_clt : TendstoInDistribution (fun k ω ↦ (U k ω - θ k) / √(Var[U k; P k]))
      atTop id P (gaussianReal 0 1) := by
    have hrew : (fun k ω ↦ (U k ω - θ k) / √(Var[U k; P k])) = fun k ω ↦
        H k ω / √(Var[H k; P k]) +
          ((U k ω - θ k) / √(Var[U k; P k]) - H k ω / √(Var[H k; P k])) :=
      funext₂ fun _ _ ↦ by ring
    rw [hrew]
    exact tendstoInDistribution_add_of_tendstoInProbZero hhat
      (fun k ↦ ((hU_meas k).div_const _).sub (hH_meas k)) hdiff_oP
  obtain ⟨hvar_ratio, hvar_ev⟩ := tendsto_var_hatU_div_var_uStatU h hsmall
  obtain ⟨hpsi1_ratio, hpsi1_ev⟩ := tendsto_psi1_div_smallRank h hsmall
  have hD_ratio_sq : Tendsto (fun k ↦ D k ^ 2 / Var[U k; P k]) atTop (𝓝 1) := by
    have hD_hat_lim : Tendsto (fun k ↦ D k ^ 2 / Var[H k; P k]) atTop (𝓝 1) := by
      simpa only [inv_one] using (hpsi1_ratio.inv₀ one_ne_zero).congr' (by
        filter_upwards [(h.n_tendsto.eventually_ge_atTop 4), hpsi1_ev] with k hn4 ⟨hpsi1_pos, _⟩
        have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (h.n_pos k)
        have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
        have hm_pos : (0 : ℝ) < ((n k / 2 : ℕ) : ℝ) := by
          obtain ⟨a, ha⟩ := h.n_even k; exact_mod_cast (by omega : 0 < n k / 2)
        have hn_eq : (n k : ℝ) = 2 * ((n k / 2 : ℕ) : ℝ) := by
          exact_mod_cast (by obtain ⟨a, ha⟩ := h.n_even k; omega : n k = 2 * (n k / 2))
        have hD_sq : D k ^ 2 = (2 / (n k : ℝ)) * (16 * nu (S k) 4 + 8 * nu (S k) 2 ^ 2) := by
          dsimp only [D]
          rw [mul_assoc, mul_pow, Real.sq_sqrt (by positivity), sqrt_sigmaSq2_mul_den_sq h k]
          field_simp [hn_pos.ne', hp_pos.ne']
        rw [hD_sq, variance_hatU_eq h k, hn_eq]
        field_simp [hm_pos.ne', hpsi1_pos.ne']
        ring)
    simpa only [one_mul] using (hD_hat_lim.mul hvar_ratio).congr' (by
      filter_upwards [hvar_ev] with k ⟨hhat_pos, hle⟩
      have hU_pos : 0 < Var[fun ω ↦ uStatU (sampleArr S u ξ k ω); P k] :=
        lt_of_lt_of_le hhat_pos hle
      dsimp only [H, U, X₀]
      field_simp [hhat_pos.ne', hU_pos.ne'])
  have hD_ratio : Tendsto (fun k ↦ D k / √(Var[U k; P k])) atTop (𝓝 1) := by
    have hs := (Real.continuous_sqrt.tendsto 1).comp hD_ratio_sq
    rw [Real.sqrt_one] at hs
    refine hs.congr' ?_
    filter_upwards [hvar_ev] with k ⟨hhat_pos, hle⟩
    have hU_pos : 0 < Var[U k; P k] := lt_of_lt_of_le hhat_pos hle
    have hD_pos : 0 < D k := mul_pos (mul_pos (Real.sqrt_pos.mpr (by
      have := h.n_pos k; have := h.p_pos k; positivity))
      (Real.sqrt_pos.mpr (sigmaSq2_pos h k))) (nu_denom_pos h k)
    dsimp only [Function.comp_apply]
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hD_pos.le]
  have hσ_ne : ∀ᶠ k in atTop, √(Var[U k; P k]) ≠ 0 := by
    filter_upwards [hvar_ev] with k ⟨hhat_pos, hle⟩
    exact (Real.sqrt_pos.mpr (lt_of_lt_of_le hhat_pos hle)).ne'
  have hU_D := tendstoInDistribution_div_of_ratio_tendsto_one hσ_ne hU_meas hU_clt
    (fun _ ↦ aemeasurable_const) (tendstoInProbZero_of_tendsto_zero (by
      simpa only [sub_self] using hD_ratio.sub (tendsto_const_nhds (x := (1 : ℝ)))))
  have hbias_oP : TendstoInProbZero P (fun k _ ↦ (θ k - μ k) / D k) :=
    tendstoInProbZero_of_tendsto_zero (tendsto_thetaU_sub_mu_div_smallRank h hsmall)
  have hfinal_eq : (fun k ω ↦ √(((n k : ℝ) * (p k : ℝ)) / 2) * (U k ω - μ k) /
        (√(sigmaSq2 (S k)) * (nu (S k) 1 ^ 2 + 2 * nu (S k) 2))) =
      fun k ω ↦ (U k ω - θ k) / D k + (θ k - μ k) / D k := by
    ext k ω
    have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (h.n_pos k)
    have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
    have h1 : √(2 / ((n k : ℝ) * (p k : ℝ))) * √(((n k : ℝ) * (p k : ℝ)) / 2) = 1 := by
      rw [← Real.sqrt_mul (by positivity),
        show 2 / ((n k : ℝ) * (p k : ℝ)) * ((n k : ℝ) * (p k : ℝ) / 2) = 1 by
          field_simp [hn_pos.ne', hp_pos.ne'],
        Real.sqrt_one]
    have hs1 : √(2 / ((n k : ℝ) * (p k : ℝ))) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    have hs2 : √(sigmaSq2 (S k)) ≠ 0 := (Real.sqrt_pos.mpr (sigmaSq2_pos h k)).ne'
    have hden : nu (S k) 1 ^ 2 + 2 * nu (S k) 2 ≠ 0 := (nu_denom_pos h k).ne'
    dsimp only [D]
    rw [show √(((n k : ℝ) * (p k : ℝ)) / 2) = (√(2 / ((n k : ℝ) * (p k : ℝ))))⁻¹ by
      field_simp [hs1]; linarith [h1]]
    field_simp [hs1, hs2, hden]
    ring
  rw [hfinal_eq]
  exact tendstoInDistribution_add_of_tendstoInProbZero hU_D (fun _ ↦ aemeasurable_const) hbias_oP

private lemma exists_bound_scale_mu_smallRank (h : IsEllipticalNullArray n p P S u ξ τ)
    (hsmall : ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, stableRank (S k) ≤ C * √(p k : ℝ)) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ k in atTop,
      |√(((n k : ℝ) * (p k : ℝ)) / 2) *
        (varsigmaSq (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) - 2 * nu (S k) 2) /
        (√(sigmaSq2 (S k)) * (nu (S k) 1 ^ 2 + 2 * nu (S k) 2))| ≤ M := by
  obtain ⟨C, hC, hC_ev⟩ := hsmall
  obtain ⟨c₁, hc₁, _, _, hp_ev⟩ := h.p_asymp_n
  have hsr := (smallRank_nu_bounds h hC_ev).1
  have hpr2 := tendsto_mul_ellipticalRatio_two_sub_one h
  let M : ℝ := (C + 2) * (|τ - 2| + 1) / (√8 * √(2 * c₁))
  refine ⟨M, by positivity, ?_⟩
  filter_upwards [hp_ev, hsr, hpr2.eventually (Metric.ball_mem_nhds (τ - 2) one_pos)] with
    k ⟨hc1n, _⟩ hnu12 hpr2_ball
  have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
  have hnu2_pos :=
    (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).2.1
  have hnu4_nn : 0 ≤ nu (S k) 4 := nu_nonneg (h.sigma_posSemidef k) 4
  have hden_pos := nu_denom_pos h k
  have hsig_pos := sigmaSq2_pos h k
  have hp_ge1 : (1 : ℝ) ≤ √(p k : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast h.p_pos k)
  have hden_le : nu (S k) 1 ^ 2 + 2 * nu (S k) 2 ≤ (C + 2) * √(p k : ℝ) * nu (S k) 2 := by
    have h2le : 2 * nu (S k) 2 ≤ 2 * √(p k : ℝ) * nu (S k) 2 := by nlinarith
    linarith
  have hsig_lb : 8 / (C + 2) ^ 2 ≤ sigmaSq2 (S k) := by
    rw [sigmaSq2_def, divOne_of_ne_zero (sq_pos_of_pos hden_pos).ne',
      div_le_div_iff₀ (by positivity) (sq_pos_of_pos hden_pos)]
    have hden_sq : (nu (S k) 1 ^ 2 + 2 * nu (S k) 2) ^ 2 ≤
        (C + 2) ^ 2 * (p k : ℝ) * nu (S k) 2 ^ 2 := by
      calc (nu (S k) 1 ^ 2 + 2 * nu (S k) 2) ^ 2
          ≤ ((C + 2) * √(p k : ℝ) * nu (S k) 2) ^ 2 :=
            pow_le_pow_left₀ hden_pos.le hden_le 2
        _ = (C + 2) ^ 2 * (√(p k : ℝ)) ^ 2 * nu (S k) 2 ^ 2 := by ring
        _ = (C + 2) ^ 2 * (p k : ℝ) * nu (S k) 2 ^ 2 := by rw [Real.sq_sqrt hp_pos.le]
    calc 8 * (nu (S k) 1 ^ 2 + 2 * nu (S k) 2) ^ 2
        ≤ 8 * ((C + 2) ^ 2 * (p k : ℝ) * nu (S k) 2 ^ 2) := by gcongr
      _ ≤ 8 * (p k : ℝ) * (2 * nu (S k) 4 + nu (S k) 2 ^ 2) * (C + 2) ^ 2 := by
          nlinarith [mul_nonneg (mul_nonneg hp_pos.le hnu4_nn) (sq_nonneg (C + 2))]
  have hsqrt_sig : √8 / (C + 2) ≤ √(sigmaSq2 (S k)) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ C + 2), ← Real.sqrt_div (by norm_num)]
    exact Real.sqrt_le_sqrt hsig_lb
  have hsqrt_np : √(((n k : ℝ) * (p k : ℝ)) / 2) ≤ (p k : ℝ) / √(2 * c₁) := by
    have hnp_le : ((n k : ℝ) * (p k : ℝ)) / 2 ≤ (p k : ℝ) ^ 2 / (2 * c₁) := by
      rw [div_le_div_iff₀ two_pos (by positivity)]
      nlinarith
    calc √(((n k : ℝ) * (p k : ℝ)) / 2) ≤ √((p k : ℝ) ^ 2 / (2 * c₁)) := Real.sqrt_le_sqrt hnp_le
      _ = (p k : ℝ) / √(2 * c₁) := by rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hp_pos.le]
  have hpr2_abs : |(p k : ℝ) * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1)| ≤
      |τ - 2| + 1 := by
    rw [Real.dist_eq] at hpr2_ball
    linarith [abs_sub_abs_le_abs_sub ((p k : ℝ) *
      (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1)) (τ - 2)]
  have heq : √(((n k : ℝ) * (p k : ℝ)) / 2) *
      (varsigmaSq (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) - 2 * nu (S k) 2) /
      (√(sigmaSq2 (S k)) * (nu (S k) 1 ^ 2 + 2 * nu (S k) 2)) =
      (√(((n k : ℝ) * (p k : ℝ)) / 2) / (p k : ℝ)) *
        ((p k : ℝ) * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1)) /
        √(sigmaSq2 (S k)) := by
    rw [varsigmaSq_obsVec_eq h k ⟨0, h.n_pos k⟩]
    field_simp [hp_pos.ne', hden_pos.ne', (Real.sqrt_pos.mpr hsig_pos).ne']
    ring
  rw [heq, abs_div, abs_mul,
    abs_of_pos (div_pos (Real.sqrt_pos.mpr (by have := h.n_pos k; positivity)) hp_pos),
    abs_of_pos (Real.sqrt_pos.mpr hsig_pos)]
  have hfrac_le : √(((n k : ℝ) * (p k : ℝ)) / 2) / (p k : ℝ) ≤ (√(2 * c₁))⁻¹ := by
    rw [div_le_iff₀ hp_pos, inv_mul_eq_div]
    exact hsqrt_np
  calc (√(((n k : ℝ) * (p k : ℝ)) / 2) / (p k : ℝ)) *
        |(p k : ℝ) * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1)| /
        √(sigmaSq2 (S k))
      ≤ ((√(2 * c₁))⁻¹ * (|τ - 2| + 1)) / (√8 / (C + 2)) :=
        div_le_div₀ (by positivity) (mul_le_mul hfrac_le hpr2_abs (abs_nonneg _) (by positivity))
          (by positivity) hsqrt_sig
    _ = M := by
        dsimp only [M]
        field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * c₁)).ne',
          (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 8)).ne', (by positivity : C + 2 ≠ 0)]

private lemma testStatT2_err_algebra {u v den μ s c : ℝ}
    (hv : v ≠ 0) (hden : den ≠ 0) (hs : s ≠ 0) :
    c * (u / v - μ / den) / s - c * (u - μ) / (s * den) =
      (c * u / (s * den)) / (v / den) - c * u / (s * den) := by
  field_simp
  ring

/-- Asymptotic normality `T_{n,2} / σ_{n,2} ⇒ N(0, 1)` in the small stable-rank regime
(`prop:T2smallr`). -/
theorem tendstoInDistribution_testStatT2_smallRank
    {n p : ℕ → ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
    {u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1}
    {ξ : ∀ k, Fin (n k) → Ω k → ℝ} {τ : ℝ}
    (h : IsEllipticalNullArray n p P S u ξ τ)
    (hsmall : ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, stableRank (S k) ≤ C * √(p k : ℝ)) :
    TendstoInDistribution
      (fun k ω ↦ testStatT2 (P k) (S k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
        (sampleArr S u ξ k ω) / √(sigmaSq2 (S k)))
      atTop id P (gaussianReal 0 1) := by
  let X₀ := fun k ↦ obsVec S u ξ k ⟨0, h.n_pos k⟩
  let U := fun k ω ↦ uStatU (sampleArr S u ξ k ω)
  let V := fun k ω ↦ vStatV (sampleArr S u ξ k ω)
  let den := fun k ↦ nu (S k) 1 ^ 2 + 2 * nu (S k) 2
  let μ := fun k ↦ varsigmaSq (P k) (X₀ k) - 2 * nu (S k) 2
  let Z := fun k ω ↦ √(((n k : ℝ) * (p k : ℝ)) / 2) * (U k ω - μ k) /
    (√(sigmaSq2 (S k)) * den k)
  let scaleU := fun k ω ↦ √(((n k : ℝ) * (p k : ℝ)) / 2) * U k ω /
    (√(sigmaSq2 (S k)) * den k)
  let err := fun k ω ↦
    testStatT2 (P k) (S k) (X₀ k) (sampleArr S u ξ k ω) / √(sigmaSq2 (S k)) - Z k ω
  have hZ := tendstoInDistribution_uStatU_smallRank h hsmall
  have hZ_bdd : BoundedInProb P Z := BoundedInProb.of_tendstoInDistribution hZ
  obtain ⟨M, hM, hM_ev⟩ := exists_bound_scale_mu_smallRank h hsmall
  have hmu_bdd : BoundedInProb P (fun k _ ↦
      √(((n k : ℝ) * (p k : ℝ)) / 2) * μ k / (√(sigmaSq2 (S k)) * den k)) :=
    boundedInProb_of_eventually_abs_le hM hM_ev
  have hscaleU_bdd : BoundedInProb P scaleU := by
    have heq : scaleU = fun k ω ↦ Z k ω +
        √(((n k : ℝ) * (p k : ℝ)) / 2) * μ k / (√(sigmaSq2 (S k)) * den k) :=
      funext₂ fun _ _ ↦ by dsimp only [scaleU, Z]; ring
    rw [heq]
    exact hZ_bdd.add hmu_bdd
  have hV_one : TendstoInProbZero P (fun k ω ↦ V k ω / den k - 1) := by
    simpa only [tendstoInProb_def] using tendstoInProb_vStatV_div h
  have hdiff_oP : TendstoInProbZero P (fun k ω ↦ scaleU k ω / (V k ω / den k) - scaleU k ω) :=
    hscaleU_bdd.div_sub_self_of_tendsto_one hV_one
  have herr_oP : TendstoInProbZero P err := by
    intro ε hε
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_)
      (by simpa using (hdiff_oP ε hε).add (hV_one 1 one_pos))
    have hsub : {ω | ε ≤ |err k ω|} ⊆
        {ω | ε ≤ |scaleU k ω / (V k ω / den k) - scaleU k ω|} ∪
          {ω | (1 : ℝ) ≤ |V k ω / den k - 1|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, mem_union] at hω ⊢
      by_cases hV0 : V k ω = 0
      · right; rw [hV0, zero_div, zero_sub, abs_neg, abs_one]
      · left
        have herr_eq : err k ω = scaleU k ω / (V k ω / den k) - scaleU k ω := by
          dsimp only [err, scaleU, Z, den, μ]
          rw [testStatT2_eq_uStatU_div_vStatV (P k) hV0 (nu_denom_pos h k).ne']
          have hmul_comm : ((p k : ℝ) * (n k : ℝ)) / 2 = ((n k : ℝ) * (p k : ℝ)) / 2 := by ring
          rw [hmul_comm]
          exact testStatT2_err_algebra hV0 (nu_denom_pos h k).ne'
            (Real.sqrt_pos.mpr (sigmaSq2_pos h k)).ne'
        rwa [← herr_eq]
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have herr_meas : ∀ k, AEMeasurable (err k) (P k) := fun k ↦
    (((measurable_testStatT2 (P k) (S k) (X₀ k)).comp_aemeasurable
      (h.aemeasurable_sampleArr k)).div_const _).sub
      ((((measurable_uStatU.comp_aemeasurable
        (h.aemeasurable_sampleArr k)).sub_const _).const_mul _).div_const _)
  have hrew : (fun k ω ↦ testStatT2 (P k) (S k) (X₀ k) (sampleArr S u ξ k ω) /
        √(sigmaSq2 (S k))) = fun k ω ↦ Z k ω + err k ω :=
    funext₂ fun _ _ ↦ by dsimp only [err]; ring
  rw [hrew]
  exact tendstoInDistribution_add_of_tendstoInProbZero hZ herr_meas herr_oP

end SmallRankNormal

/-! ### 3. Large Stable-Rank Negligibility (`prop:T2larger`) -/

section LargeRankZero

variable {n p : ℕ → ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
  {P : ∀ k, Measure (Ω k)} {S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
  {u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1}
  {ξ : ∀ k, Fin (n k) → Ω k → ℝ} {τ : ℝ}

private lemma sqrt_eight_div_three_le_sigmaParam (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) : √((8 : ℝ) / 3) ≤ sigmaParam (S k) ∧ 0 < sigmaParam (S k) := by
  have h1 : (8 : ℝ) / 3 ≤ sigmaSq1 (S k) := eight_div_three_le_sigmaSq1 (h.p_pos k) (S k)
  have h2 : sigmaSq1 (S k) ≤ sigmaSq (S k) := by
    rw [sigmaSq_def]; linarith [sigmaSq2_nonneg (h.sigma_posSemidef k)]
  have hle : √((8 : ℝ) / 3) ≤ sigmaParam (S k) := by
    rw [sigmaParam_def]
    exact Real.sqrt_le_sqrt (h1.trans h2)
  exact ⟨hle, lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hle⟩

private lemma tendsto_largeRank_mean_part (h : IsEllipticalNullArray n p P S u ξ τ)
    (hlarge : Tendsto (fun k ↦ stableRank (S k) / √(p k : ℝ)) atTop atTop) :
    Tendsto (fun k ↦ ((p k : ℝ) / (nu (S k) 1 ^ 2 + 2 * nu (S k) 2)) *
      (thetaU (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) -
        (varsigmaSq (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) - 2 * nu (S k) 2))) atTop (𝓝 0) := by
  obtain ⟨_, _, c₂, hc₂, hp_ev⟩ := h.p_asymp_n
  have hn_inv : Tendsto (fun k ↦ ((n k : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp h.n_tendsto)
  have hsr_inv : Tendsto (fun k ↦ (stableRank (S k))⁻¹) atTop (𝓝 0) := by
    have hprod := (tendsto_inv_p_rpow_t2 h (by norm_num : (0 : ℝ) < 1 / 2)).mul
      (tendsto_inv_atTop_zero.comp hlarge)
    rw [mul_zero] at hprod
    refine hprod.congr' (Eventually.of_forall fun k ↦ ?_)
    have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
    have hsr_pos : 0 < stableRank (S k) :=
      lt_of_lt_of_le one_pos (one_le_stableRank_and_le_card (h.p_pos k) (h.sigma_posSemidef k)
        (h.sigma_diag_pos k)).1
    dsimp only [Function.comp_apply]
    rw [← Real.sqrt_eq_rpow]
    have hsqp : 0 < √(p k : ℝ) := Real.sqrt_pos.mpr hp_pos
    field_simp [hsqp.ne', hsr_pos.ne']
  have hcoef1 : Tendsto (fun k ↦ -(4 * ((n k : ℝ) - 2) / (n k : ℝ) ^ 2) *
      ((p k : ℝ) * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1))) atTop (𝓝 0) := by
    have hn_zero : Tendsto (fun k ↦ -(4 * ((n k : ℝ) - 2) / (n k : ℝ) ^ 2)) atTop (𝓝 0) := by
      have hz := ((hn_inv.const_mul 4).sub ((hn_inv.pow 2).const_mul 8)).neg
      norm_num at hz
      refine hz.congr' (Eventually.of_forall fun k ↦ ?_)
      have hn_ne : (n k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (h.n_pos k)).ne'
      dsimp only; field_simp [hn_ne]; ring
    simpa only [zero_mul] using hn_zero.mul (tendsto_mul_ellipticalRatio_two_sub_one h)
  have hcoef2 : Tendsto (fun k ↦ (4 / (n k : ℝ) - 8 * ((n k : ℝ) - 2) / (n k : ℝ) ^ 2) *
      ((p k : ℝ) * nu (S k) 2 / (nu (S k) 1 ^ 2 + 2 * nu (S k) 2))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa only [mul_zero] using hsr_inv.const_mul (12 * c₂))
    filter_upwards [(h.n_tendsto.eventually_ge_atTop 2), hp_ev] with k hn2 ⟨_, hpc2⟩
    have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (h.n_pos k)
    have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
    have hnu2_pos :=
      (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).2.1
    have hden_pos := nu_denom_pos h k
    have hc_abs : |4 / (n k : ℝ) - 8 * ((n k : ℝ) - 2) / (n k : ℝ) ^ 2| ≤ 12 / (n k : ℝ) := by
      have hn2r : (2 : ℝ) ≤ n k := by exact_mod_cast hn2
      have h1 : |4 / (n k : ℝ)| = 4 / (n k : ℝ) := abs_of_pos (by positivity)
      have h2 : |8 * ((n k : ℝ) - 2) / (n k : ℝ) ^ 2| ≤ 8 / (n k : ℝ) := by
        rw [abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)),
          div_le_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos]
        nlinarith
      exact (abs_sub _ _).trans (by
        rw [h1]
        linarith [h2, show (12 : ℝ) / (n k : ℝ) = 4 / (n k : ℝ) + 8 / (n k : ℝ) by ring])
    have hnu_le : (p k : ℝ) * nu (S k) 2 / (nu (S k) 1 ^ 2 + 2 * nu (S k) 2) ≤
        (p k : ℝ) * (stableRank (S k))⁻¹ := by
      have hnu1_sq : 0 < nu (S k) 1 ^ 2 := sq_pos_of_pos
        (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).1
      rw [stableRank_def, divOne_of_ne_zero hnu2_pos.ne', inv_div,
        mul_div_assoc', div_le_div_iff₀ hden_pos hnu1_sq]
      nlinarith [hp_pos.le, sq_nonneg (nu (S k) 2)]
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hnu2_pos.le) hden_pos.le)]
    calc |4 / (n k : ℝ) - 8 * ((n k : ℝ) - 2) / (n k : ℝ) ^ 2| *
          ((p k : ℝ) * nu (S k) 2 / (nu (S k) 1 ^ 2 + 2 * nu (S k) 2))
        ≤ (12 / (n k : ℝ)) * ((p k : ℝ) * (stableRank (S k))⁻¹) :=
          mul_le_mul hc_abs hnu_le (by positivity) (by positivity)
      _ = 12 * ((p k : ℝ) / (n k : ℝ)) * (stableRank (S k))⁻¹ := by ring
      _ ≤ 12 * c₂ * (stableRank (S k))⁻¹ := by
          gcongr
          · have hsr_pos : 0 < stableRank (S k) :=
              lt_of_lt_of_le one_pos (one_le_stableRank_and_le_card (h.p_pos k)
                (h.sigma_posSemidef k) (h.sigma_diag_pos k)).1
            exact inv_nonneg.mpr hsr_pos.le
          · exact (div_le_iff₀ hn_pos).mpr hpc2
  have hcomb : Tendsto (fun k ↦
      -(4 * ((n k : ℝ) - 2) / (n k : ℝ) ^ 2) *
        ((p k : ℝ) * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1)) +
      (4 / (n k : ℝ) - 8 * ((n k : ℝ) - 2) / (n k : ℝ) ^ 2) *
        ((p k : ℝ) * nu (S k) 2 / (nu (S k) 1 ^ 2 + 2 * nu (S k) 2))) atTop (𝓝 0) := by
    simpa only [add_zero] using hcoef1.add hcoef2
  refine hcomb.congr' (Eventually.of_forall fun k ↦ ?_)
  have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (h.n_pos k)
  have hden_pos := nu_denom_pos h k
  dsimp only
  rw [thetaU_eq h k, varsigmaSq_obsVec_eq h k ⟨0, h.n_pos k⟩]
  field_simp [hn_pos.ne', hden_pos.ne']
  ring

private lemma tendsto_largeRank_var_part (h : IsEllipticalNullArray n p P S u ξ τ)
    (hlarge : Tendsto (fun k ↦ stableRank (S k) / √(p k : ℝ)) atTop atTop) :
    Tendsto (fun k ↦ ((p k : ℝ) / (nu (S k) 1 ^ 2 + 2 * nu (S k) 2)) ^ 2 *
      Var[fun ω ↦ uStatU (sampleArr S u ξ k ω); P k]) atTop (𝓝 0) := by
  obtain ⟨_, _, c₂, hc₂, hp_ev⟩ := h.p_asymp_n
  have hpsi1 := tendsto_psi1_div_nu_one_pow_four_div_p h hlarge
  have hpsi2 := tendsto_psi2_div_nu_one_pow_four h hlarge
  have hupper : Tendsto (fun k ↦ (8 * c₂) *
      (psi1Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) /
        (nu (S k) 1 ^ 4 / (p k : ℝ))) +
      (16 * c₂ ^ 2) *
        (psi2Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) / nu (S k) 1 ^ 4))
      atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (hpsi1.const_mul (8 * c₂)).add (hpsi2.const_mul (16 * c₂ ^ 2))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦
      mul_nonneg (sq_nonneg _) (variance_nonneg _ _)) ?_ hupper
  filter_upwards [(h.n_tendsto.eventually_ge_atTop 4), hp_ev] with k hn4 ⟨_, hpc2⟩
  have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (h.n_pos k)
  have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
  have hnu1_pos := (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).1
  have hnu2_pos :=
    (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).2.1
  have hden_pos := nu_denom_pos h k
  have hm2 : 2 ≤ n k / 2 := by obtain ⟨a, ha⟩ := h.n_even k; omega
  have hm_pos : (0 : ℝ) < ((n k / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n k / 2)
  have hm1_pos : (0 : ℝ) < ((n k / 2 : ℕ) : ℝ) - 1 := by
    have : (2 : ℝ) ≤ ((n k / 2 : ℕ) : ℝ) := by exact_mod_cast hm2
    linarith
  have hn_eq : (n k : ℝ) = 2 * ((n k / 2 : ℕ) : ℝ) := by
    exact_mod_cast (by obtain ⟨a, ha⟩ := h.n_even k; omega : n k = 2 * (n k / 2))
  have h2c : ((Nat.choose (n k / 2) 2 : ℕ) : ℝ) =
      ((n k / 2 : ℕ) : ℝ) * (((n k / 2 : ℕ) : ℝ) - 1) / 2 := by
    linarith [two_mul_choose_two (n k / 2)]
  have hden_ge : nu (S k) 1 ^ 2 ≤ nu (S k) 1 ^ 2 + 2 * nu (S k) 2 := by linarith
  have hratio_sq : ((p k : ℝ) / (nu (S k) 1 ^ 2 + 2 * nu (S k) 2)) ^ 2 ≤
      (p k : ℝ) ^ 2 / nu (S k) 1 ^ 4 := by
    rw [div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hnu1_pos 4)
      ((pow_le_pow_left₀ (sq_nonneg _) hden_ge 2).trans_eq' (by ring))
  have hc_psi1 : (p k : ℝ) *
      (2 * (((n k / 2 : ℕ) : ℝ) - 2) / ((Nat.choose (n k / 2) 2 : ℕ) : ℝ)) ≤ 8 * c₂ := by
    rw [h2c]
    have h1 : 2 * (((n k / 2 : ℕ) : ℝ) - 2) /
        (((n k / 2 : ℕ) : ℝ) * (((n k / 2 : ℕ) : ℝ) - 1) / 2) ≤ 8 / (n k : ℝ) := by
      rw [hn_eq, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc (p k : ℝ) * (2 * (((n k / 2 : ℕ) : ℝ) - 2) /
            (((n k / 2 : ℕ) : ℝ) * (((n k / 2 : ℕ) : ℝ) - 1) / 2))
        ≤ (p k : ℝ) * (8 / (n k : ℝ)) := mul_le_mul_of_nonneg_left h1 hp_pos.le
      _ ≤ (c₂ * (n k : ℝ)) * (8 / (n k : ℝ)) := by gcongr
      _ = 8 * c₂ := by field_simp [hn_pos.ne']
  have hc_psi2 : (p k : ℝ) ^ 2 * (((Nat.choose (n k / 2) 2 : ℕ) : ℝ))⁻¹ ≤ 16 * c₂ ^ 2 := by
    rw [h2c]
    have h2_le_m : (2 : ℝ) ≤ ((n k / 2 : ℕ) : ℝ) := by exact_mod_cast hm2
    have h1 : (((n k / 2 : ℕ) : ℝ) * (((n k / 2 : ℕ) : ℝ) - 1) / 2)⁻¹ ≤ 16 / (n k : ℝ) ^ 2 := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (sq_pos_of_pos hn_pos), hn_eq]
      nlinarith
    calc (p k : ℝ) ^ 2 * (((n k / 2 : ℕ) : ℝ) * (((n k / 2 : ℕ) : ℝ) - 1) / 2)⁻¹
        ≤ (p k : ℝ) ^ 2 * (16 / (n k : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ ≤ (c₂ * (n k : ℝ)) ^ 2 * (16 / (n k : ℝ) ^ 2) := by gcongr
      _ = 16 * c₂ ^ 2 := by field_simp [hn_pos.ne']
  rw [variance_uStatU_eq h k hn4]
  calc ((p k : ℝ) / (nu (S k) 1 ^ 2 + 2 * nu (S k) 2)) ^ 2 *
        ((2 * (((n k / 2 : ℕ) : ℝ) - 2) / ((Nat.choose (n k / 2) 2 : ℕ) : ℝ)) *
          psi1Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) +
        (((Nat.choose (n k / 2) 2 : ℕ) : ℝ))⁻¹ *
          psi2Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩))
      ≤ ((p k : ℝ) ^ 2 / nu (S k) 1 ^ 4) * _ := by
        refine mul_le_mul_of_nonneg_right hratio_sq (add_nonneg ?_ ?_)
        · exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (by
            have : (2 : ℝ) ≤ ((n k / 2 : ℕ) : ℝ) := by exact_mod_cast hm2
            linarith))
            (Nat.cast_nonneg _)) (psi1Param_nonneg _ _ _ _)
        · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (psi2Param_nonneg _ _ _ _)
    _ = ((p k : ℝ) * (2 * (((n k / 2 : ℕ) : ℝ) - 2) / ((Nat.choose (n k / 2) 2 : ℕ) : ℝ))) *
          (psi1Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) /
            (nu (S k) 1 ^ 4 / (p k : ℝ))) +
        ((p k : ℝ) ^ 2 * (((Nat.choose (n k / 2) 2 : ℕ) : ℝ))⁻¹) *
          (psi2Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) / nu (S k) 1 ^ 4) := by
        field_simp [hp_pos.ne', hnu1_pos.ne']
    _ ≤ (8 * c₂) * (psi1Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) /
            (nu (S k) 1 ^ 4 / (p k : ℝ))) +
        (16 * c₂ ^ 2) *
          (psi2Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) / nu (S k) 1 ^ 4) := by
        gcongr
        · exact div_nonneg (psi1Param_nonneg _ _ _ _)
            (div_nonneg (pow_nonneg hnu1_pos.le 4) hp_pos.le)
        · exact div_nonneg (psi2Param_nonneg _ _ _ _) (pow_nonneg hnu1_pos.le 4)

private lemma tendstoInProbZero_uStatU_largeRank (h : IsEllipticalNullArray n p P S u ξ τ)
    (hlarge : Tendsto (fun k ↦ stableRank (S k) / √(p k : ℝ)) atTop atTop) :
    TendstoInProbZero P (fun k ω ↦ √(((n k : ℝ) * (p k : ℝ)) / 2) /
      (sigmaParam (S k) * (nu (S k) 1 ^ 2 + 2 * nu (S k) 2)) *
      (uStatU (sampleArr S u ξ k ω) -
        (varsigmaSq (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) - 2 * nu (S k) 2))) := by
  have : ∀ k, IsProbabilityMeasure (P k) := h.isProbabilityMeasure
  let X₀ := fun k ↦ obsVec S u ξ k ⟨0, h.n_pos k⟩
  let μ := fun k ↦ varsigmaSq (P k) (X₀ k) - 2 * nu (S k) 2
  let den := fun k ↦ nu (S k) 1 ^ 2 + 2 * nu (S k) 2
  let W := fun k ω ↦ ((p k : ℝ) / den k) * (uStatU (sampleArr S u ξ k ω) - μ k)
  have hmean := tendsto_largeRank_mean_part h hlarge
  have hvar := tendsto_largeRank_var_part h hlarge
  have hW_oP : TendstoInProbZero P W := by
    have hL2 : Tendsto (fun k ↦ ∫ ω, W k ω ^ 2 ∂P k) atTop (𝓝 0) := by
      have hsum := hvar.add (hmean.pow 2)
      rw [zero_pow (by decide : 2 ≠ 0), add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [(h.n_tendsto.eventually_ge_atTop 4)] with k hn4
      have hU_mem := memLp_two_uStatU_local h k hn4
      have hW_mem : MemLp (W k) 2 (P k) := (hU_mem.sub (memLp_const _)).const_mul _
      have hW_int : ∫ ω, W k ω ∂P k = ((p k : ℝ) / den k) *
          (thetaU (n k) (p k) (P k) (X₀ k) - μ k) := by
        dsimp only [W]
        rw [integral_const_mul, integral_sub (hU_mem.integrable one_le_two) (integrable_const _),
          integral_uStatU_eq_thetaU h k hn4, integral_const, probReal_univ, one_smul]
      have hW_var : Var[W k; P k] = ((p k : ℝ) / den k) ^ 2 *
          Var[fun ω ↦ uStatU (sampleArr S u ξ k ω); P k] := by
        dsimp only [W]
        rw [variance_const_mul, variance_sub_const hU_mem.aestronglyMeasurable]
      have hv_eq := variance_eq_sub hW_mem
      dsimp only [Pi.pow_apply] at hv_eq
      rw [hW_var, hW_int] at hv_eq
      dsimp only [den, μ, X₀] at hv_eq
      linarith
    refine TendstoInProbZero.of_integral_sq_tendsto ?_ hL2
    filter_upwards [(h.n_tendsto.eventually_ge_atTop 4)] with k hn4
    exact ((memLp_two_uStatU_local h k hn4).sub (memLp_const _) |>.const_mul _).integrable_sq
  obtain ⟨c₁, hc₁, _, _, hp_ev⟩ := h.p_asymp_n
  have hC_pos : 0 < (√(2 * c₁) * √((8 : ℝ) / 3))⁻¹ := by positivity
  refine hW_oP.mono_const_mul_le hC_pos ?_
  filter_upwards [hp_ev] with k ⟨hc1n, _⟩ ω
  have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
  have hsig_lb := (sqrt_eight_div_three_le_sigmaParam h k).1
  have hsig_pos := (sqrt_eight_div_three_le_sigmaParam h k).2
  have hden_pos := nu_denom_pos h k
  have hsqrt_np : √(((n k : ℝ) * (p k : ℝ)) / 2) ≤ (p k : ℝ) / √(2 * c₁) := by
    have hnp_le : ((n k : ℝ) * (p k : ℝ)) / 2 ≤ (p k : ℝ) ^ 2 / (2 * c₁) := by
      rw [div_le_div_iff₀ two_pos (by positivity)]; nlinarith
    calc √(((n k : ℝ) * (p k : ℝ)) / 2) ≤ √((p k : ℝ) ^ 2 / (2 * c₁)) := Real.sqrt_le_sqrt hnp_le
      _ = (p k : ℝ) / √(2 * c₁) := by rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hp_pos.le]
  have heq : √(((n k : ℝ) * (p k : ℝ)) / 2) / (sigmaParam (S k) * den k) *
      (uStatU (sampleArr S u ξ k ω) - μ k) =
      (√(((n k : ℝ) * (p k : ℝ)) / 2) / ((p k : ℝ) * sigmaParam (S k))) * W k ω := by
    dsimp only [W]; field_simp [hp_pos.ne', hsig_pos.ne', hden_pos.ne']
  rw [heq, abs_mul, abs_of_nonneg (by positivity)]
  have hle : √(((n k : ℝ) * (p k : ℝ)) / 2) / ((p k : ℝ) * sigmaParam (S k)) ≤
      (√(2 * c₁) * √((8 : ℝ) / 3))⁻¹ := by
    rw [inv_eq_one_div, div_le_div_iff₀ (mul_pos hp_pos hsig_pos) (by positivity)]
    calc √(((n k : ℝ) * (p k : ℝ)) / 2) * (√(2 * c₁) * √((8 : ℝ) / 3))
        ≤ ((p k : ℝ) / √(2 * c₁)) * (√(2 * c₁) * √((8 : ℝ) / 3)) := by gcongr
      _ = (p k : ℝ) * √((8 : ℝ) / 3) := by
          field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * c₁)).ne']
      _ ≤ 1 * ((p k : ℝ) * sigmaParam (S k)) := by rw [one_mul]; gcongr
  exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)

private lemma exists_bound_scale_mu_largeRank (h : IsEllipticalNullArray n p P S u ξ τ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ k in atTop,
      |√(((n k : ℝ) * (p k : ℝ)) / 2) *
        (varsigmaSq (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) - 2 * nu (S k) 2) /
        (sigmaParam (S k) * (nu (S k) 1 ^ 2 + 2 * nu (S k) 2))| ≤ M := by
  obtain ⟨c₁, hc₁, _, _, hp_ev⟩ := h.p_asymp_n
  have hpr2 := tendsto_mul_ellipticalRatio_two_sub_one h
  let M : ℝ := (|τ - 2| + 1) / (√(2 * c₁) * √((8 : ℝ) / 3))
  refine ⟨M, by positivity, ?_⟩
  filter_upwards [hp_ev, hpr2.eventually (Metric.ball_mem_nhds (τ - 2) one_pos)] with
    k ⟨hc1n, _⟩ hpr2_ball
  have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
  have hsig_lb := (sqrt_eight_div_three_le_sigmaParam h k).1
  have hsig_pos := (sqrt_eight_div_three_le_sigmaParam h k).2
  have hden_pos := nu_denom_pos h k
  have hsqrt_np : √(((n k : ℝ) * (p k : ℝ)) / 2) ≤ (p k : ℝ) / √(2 * c₁) := by
    have hnp_le : ((n k : ℝ) * (p k : ℝ)) / 2 ≤ (p k : ℝ) ^ 2 / (2 * c₁) := by
      rw [div_le_div_iff₀ two_pos (by positivity)]; nlinarith
    calc √(((n k : ℝ) * (p k : ℝ)) / 2) ≤ √((p k : ℝ) ^ 2 / (2 * c₁)) := Real.sqrt_le_sqrt hnp_le
      _ = (p k : ℝ) / √(2 * c₁) := by rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hp_pos.le]
  have hpr2_abs : |(p k : ℝ) * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1)| ≤
      |τ - 2| + 1 := by
    rw [Real.dist_eq] at hpr2_ball
    linarith [abs_sub_abs_le_abs_sub ((p k : ℝ) *
      (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1)) (τ - 2)]
  have heq : √(((n k : ℝ) * (p k : ℝ)) / 2) *
      (varsigmaSq (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) - 2 * nu (S k) 2) /
      (sigmaParam (S k) * (nu (S k) 1 ^ 2 + 2 * nu (S k) 2)) =
      (√(((n k : ℝ) * (p k : ℝ)) / 2) / (p k : ℝ)) *
        ((p k : ℝ) * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1)) /
        sigmaParam (S k) := by
    rw [varsigmaSq_obsVec_eq h k ⟨0, h.n_pos k⟩]
    field_simp [hp_pos.ne', hden_pos.ne', hsig_pos.ne']
    ring
  rw [heq, abs_div, abs_mul,
    abs_of_pos (div_pos (Real.sqrt_pos.mpr (by have := h.n_pos k; positivity)) hp_pos),
    abs_of_pos hsig_pos]
  have hfrac_le : √(((n k : ℝ) * (p k : ℝ)) / 2) / (p k : ℝ) ≤ (√(2 * c₁))⁻¹ := by
    rw [div_le_iff₀ hp_pos, inv_mul_eq_div]
    exact hsqrt_np
  calc (√(((n k : ℝ) * (p k : ℝ)) / 2) / (p k : ℝ)) *
        |(p k : ℝ) * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1)| /
        sigmaParam (S k)
      ≤ ((√(2 * c₁))⁻¹ * (|τ - 2| + 1)) / √((8 : ℝ) / 3) :=
        div_le_div₀ (by positivity) (mul_le_mul hfrac_le hpr2_abs (abs_nonneg _) (by positivity))
          (Real.sqrt_pos.mpr (by norm_num)) hsig_lb
    _ = M := by dsimp only [M]; ring

private lemma testStatT2_largeRank_algebra {u v den μ s c : ℝ}
    (hv : v ≠ 0) (hden : den ≠ 0) (hs : s ≠ 0) :
    c * (u / v - μ / den) / s =
      (c * u / (s * den)) / (v / den) - c * u / (s * den) + c / (s * den) * (u - μ) := by
  field_simp
  ring

/-- Negligibility in probability `T_{n,2} / σ_n →_P 0` in the large stable-rank regime
(`prop:T2larger`). -/
theorem tendstoInProbZero_testStatT2_largeRank
    {n p : ℕ → ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)}
    {S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
    {u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1}
    {ξ : ∀ k, Fin (n k) → Ω k → ℝ} {τ : ℝ}
    (h : IsEllipticalNullArray n p P S u ξ τ)
    (hlarge : Tendsto (fun k ↦ stableRank (S k) / √(p k : ℝ)) atTop atTop) :
    TendstoInProbZero P
      (fun k ω ↦ testStatT2 (P k) (S k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
        (sampleArr S u ξ k ω) / sigmaParam (S k)) := by
  have : ∀ k, IsProbabilityMeasure (P k) := h.isProbabilityMeasure
  let X₀ := fun k ↦ obsVec S u ξ k ⟨0, h.n_pos k⟩
  let U := fun k ω ↦ uStatU (sampleArr S u ξ k ω)
  let V := fun k ω ↦ vStatV (sampleArr S u ξ k ω)
  let den := fun k ↦ nu (S k) 1 ^ 2 + 2 * nu (S k) 2
  let μ := fun k ↦ varsigmaSq (P k) (X₀ k) - 2 * nu (S k) 2
  let Z := fun k ω ↦ √(((n k : ℝ) * (p k : ℝ)) / 2) / (sigmaParam (S k) * den k) *
    (U k ω - μ k)
  let scaleU := fun k ω ↦ √(((n k : ℝ) * (p k : ℝ)) / 2) * U k ω /
    (sigmaParam (S k) * den k)
  have hZ_oP := tendstoInProbZero_uStatU_largeRank h hlarge
  have hZ_bdd : BoundedInProb P Z := BoundedInProb.of_tendstoInProbZero hZ_oP
  obtain ⟨M, hM, hM_ev⟩ := exists_bound_scale_mu_largeRank h
  have hmu_bdd : BoundedInProb P (fun k _ ↦
      √(((n k : ℝ) * (p k : ℝ)) / 2) * μ k / (sigmaParam (S k) * den k)) :=
    boundedInProb_of_eventually_abs_le hM hM_ev
  have hscaleU_bdd : BoundedInProb P scaleU := by
    have heq : scaleU = fun k ω ↦ Z k ω +
        √(((n k : ℝ) * (p k : ℝ)) / 2) * μ k / (sigmaParam (S k) * den k) :=
      funext₂ fun _ _ ↦ by dsimp only [scaleU, Z]; ring
    rw [heq]
    exact hZ_bdd.add hmu_bdd
  have hV_one : TendstoInProbZero P (fun k ω ↦ V k ω / den k - 1) := by
    simpa only [tendstoInProb_def] using tendstoInProb_vStatV_div h
  have hdiff_oP : TendstoInProbZero P (fun k ω ↦ scaleU k ω / (V k ω / den k) - scaleU k ω) :=
    hscaleU_bdd.div_sub_self_of_tendsto_one hV_one
  have hmain_oP : TendstoInProbZero P (fun k ω ↦
      scaleU k ω / (V k ω / den k) - scaleU k ω + Z k ω) := hdiff_oP.add hZ_oP
  intro ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_)
    (by simpa using (hmain_oP ε hε).add (hV_one 1 one_pos))
  have hsub : {ω | ε ≤ |testStatT2 (P k) (S k) (X₀ k) (sampleArr S u ξ k ω) /
        sigmaParam (S k)|} ⊆
      {ω | ε ≤ |scaleU k ω / (V k ω / den k) - scaleU k ω + Z k ω|} ∪
        {ω | (1 : ℝ) ≤ |V k ω / den k - 1|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, mem_union] at hω ⊢
    by_cases hV0 : V k ω = 0
    · right; rw [hV0, zero_div, zero_sub, abs_neg, abs_one]
    · left
      have heq : testStatT2 (P k) (S k) (X₀ k) (sampleArr S u ξ k ω) / sigmaParam (S k) =
          scaleU k ω / (V k ω / den k) - scaleU k ω + Z k ω := by
        rw [testStatT2_eq_uStatU_div_vStatV (P k) hV0 (nu_denom_pos h k).ne']
        have hmul_comm : ((p k : ℝ) * (n k : ℝ)) / 2 = ((n k : ℝ) * (p k : ℝ)) / 2 := by ring
        rw [hmul_comm]
        exact testStatT2_largeRank_algebra hV0 (nu_denom_pos h k).ne'
          (sqrt_eight_div_three_le_sigmaParam h k).2.ne'
      rwa [← heq]
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

end LargeRankZero

end Papers.arxiv_2408_05514
