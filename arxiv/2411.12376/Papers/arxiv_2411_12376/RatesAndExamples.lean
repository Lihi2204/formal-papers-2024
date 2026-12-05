/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kanzow, Leo Lehmann, "Convergence
   of Nonmonotone Proximal Gradient Methods under the Kurdyka-Lojasiewicz Property without a
   Global Lipschitz Assumption", arXiv:2411.12376, https://arxiv.org/abs/2411.12376. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.NearestPoint
public import Papers.arxiv_2411_12376.Convergence

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Convergence Rates and Generalized Nonmonotone Projected Gradient Method

Formalizes the convergence-rate theory (Section 4) and generalized nonmonotone projected gradient
application of Kanzow and Lehmann (`arXiv:2411.12376`), together with formal counterexamples for
the unguarded projected-gradient claims:

1. **Power-law KL convergence rates**:
   - Suboptimal-value vs step-descent power inequality and the Aragón recursion on
     `s_k := R_k - ψ(x^*)`.
   - Case (a) (`κ ∈ [1/2, 1)`): Q-linear convergence of `{R_k}` to `ψ(x^*)` and R-linear convergence
     of `{x^k}` to `x^*` (`Optimization.ConvergesRLinearlyTo` and `IsRootTestRLin`).
   - Case (b) (`κ ∈ (0, 1/2)`): explicit polynomial decay rates `O(k^{-(1/(1-2κ))})` for
     `R_k - ψ(x^*)` and `O(k^{-(κ/(1-2κ))})` for `‖x^k - x^*‖`.
2. **Generalized nonmonotone projected gradient method**:
   - Properness and lower semicontinuity of `VariationalAnalysis.charIndicator S` for nonempty
     closed `S`, exact equivalence of `highOrderProxOp (charIndicator S) 2 γ z` with metric
     nearest-point projection `VariationalAnalysis.nearestPts S z`, existence of projections, and
     reduction of `IsStandingAssumption f (charIndicator S)` to lower boundedness of `f` on `S`
     plus local Lipschitzness of `∇f`.
   - Repaired convergence and rate theorems (`generalizedProjGrad_globConv`,
     `generalizedProjGrad_convergence`, `generalizedProjGrad_convergenceRate`).
   - Disproofs showing necessity of lower boundedness on `S` (`S = Set.univ`, `f = id`) and of
     placing `HasKLPropertyAt` on `f + δ_S` rather than `f` alone (`S = {0} ∪ {1 / (n + 1) | n :
     ℕ}`, `f = id`).

## Main declarations

- `Papers.arxiv_2411_12376.convergenceRate_part_a`,
  `Papers.arxiv_2411_12376.convergenceRate_part_b`,
  `Papers.arxiv_2411_12376.convergenceRate`,
  `Papers.arxiv_2411_12376.convergenceRate_of_subseq`.
- `Papers.arxiv_2411_12376.isProperPotential_charIndicator_iff`,
  `Papers.arxiv_2411_12376.isProperPotential_charIndicator`,
  `Papers.arxiv_2411_12376.lowerSemicontinuous_charIndicator_of_isClosed`,
  `Papers.arxiv_2411_12376.mem_highOrderProxOp_charIndicator_iff_mem_nearestPts`,
  `Papers.arxiv_2411_12376.nonempty_highOrderProxOp_charIndicator_of_isClosed`,
  `Papers.arxiv_2411_12376.isStandingAssumption_charIndicator_iff`,
  `Papers.arxiv_2411_12376.generalizedProjGrad_globConv`,
  `Papers.arxiv_2411_12376.generalizedProjGrad_convergence`,
  `Papers.arxiv_2411_12376.generalizedProjGrad_convergenceRate`.
- `Papers.arxiv_2411_12376.not_genProjGrad_bounded_below_of_locallyLipschitz_and_kl`,
  `Papers.arxiv_2411_12376.not_hasKLPropertyAt_compositeObj_of_hasKLPropertyAt_smooth`.

## Source correspondence

- `convergence_theory_nonmonotone_prox_gradient2.tex` (`arXiv:2411.12376`):
  - `\label{thm:convergencerate}` (`\eqref{eq:sigma-inequality}`, `\eqref{eq:proofconvrate1}`,
    `\eqref{eq:proofconvrate2}`, `\eqref{eq:Rvalue-inequality}`): `convergenceRate_part_a`,
    `convergenceRate_part_b`, `convergenceRate`, `convergenceRate_of_subseq`.
  - `\label{Ex:GenProjGrad}`: `isProperPotential_charIndicator_iff`,
    `isProperPotential_charIndicator`, `lowerSemicontinuous_charIndicator_of_isClosed`,
    `mem_highOrderProxOp_charIndicator_iff_mem_nearestPts`,
    `nonempty_highOrderProxOp_charIndicator_of_isClosed`, `isStandingAssumption_charIndicator_iff`,
    `generalizedProjGrad_globConv`, `generalizedProjGrad_convergence`,
    `generalizedProjGrad_convergenceRate`.

## Formalization Notes

- Example 4.7 (`Ex:GenProjGrad`) states that for nonempty closed `S` and `C¹` function `f`, if
  `f` satisfies Assumption 3.1 (`genas` (c), local Lipschitzness of `∇f`) and the KL property,
  then the convergence results apply to `f + δ_S`. Both Assumption 3.1 (`genas` (a),
  `BddBelow (f '' S)`) and the KL property on the composite objective `ψ = f + δ_S` (rather than
  `f` alone) are required: `not_genProjGrad_bounded_below_of_locallyLipschitz_and_kl` constructs a
  divergent trace for `(id, Set.univ)`, and
  `not_hasKLPropertyAt_compositeObj_of_hasKLPropertyAt_smooth` exhibits
  `(id, {0} ∪ {1 / (n + 1) | n : ℕ})` satisfying `IsStandingAssumption` and KL on `f` everywhere
  while violating `HasKLPropertyAt (compositeObj f (charIndicator S)) 0`.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal

namespace Papers.arxiv_2411_12376

/-! ### Convergence Rates under Power-Law KL Desingularizers -/

section ConvergenceRate

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {f : X → ℝ} {φ : X → EReal} {prm : ProxGradParams X} {tr : ProxGradTrace X}

private lemma sigma_inequality_eventually (hsa : IsStandingAssumption f φ)
    (hprm : IsNonmonotoneProxGradParams φ prm) (htr : IsNonmonotoneProxGradSeq f φ prm tr)
    {xStar : X} (hxStar : MapClusterPt xStar atTop tr.x) {η c κ : ℝ}
    (hc : 0 < c) (hκ : κ ∈ Set.Ioo (0 : ℝ) 1)
    (hkl : HasKLDesingularizerAt (compositeObj f φ) xStar η (fun t ↦ c * t ^ κ)) :
    ∃ (gammaLb : ℝ) (Lρ : ℝ≥0) (k₀ : ℕ),
      0 < gammaLb ∧ 1 ≤ k₀ ∧
      (∀ k ≥ k₀ - 1, ∀ n ≥ k + 1,
        ∑ j ∈ Finset.Ico k n, ‖tr.x (j + 1) - tr.x j‖ ≤
          (4 / Real.sqrt (aConst prm * prm.pMin)) *
            (∑ j ∈ Finset.Icc (k + 1) (lIndex prm.pMin (k + 1)), xiSeq tr (j - 1)) +
          (2 * cHatConst prm gammaLb (Lρ : ℝ) / Real.sqrt (aConst prm * prm.pMin)) *
            (∑ j ∈ Finset.Icc (k + 1) (lIndex prm.pMin (k + 1)),
              c * (tr.rVal j - (compositeObj f φ xStar).toReal) ^ κ)) ∧
      ∃ N ≥ k₀,
        let σ : ℝ := ((1 - prm.alphaMax) / (2 * prm.gammaMax)) * prm.pMin /
          (c ^ 2 * κ ^ 2 * (1 / gammaLb + (Lρ : ℝ)) ^ 2)
        0 < σ ∧ ∀ k ≥ N,
          (compositeObj f φ (tr.x (k + 1))).toReal - (compositeObj f φ xStar).toReal ≤
            (1 / σ) ^ (1 / (2 * (1 - κ))) *
              (tr.rVal k - tr.rVal (k + 1)) ^ (1 / (2 * (1 - κ))) := by
  have ⟨_, _, U, hU_open, hxU, hkl_ineq⟩ := hkl
  obtain ⟨gammaLb, Lρ, _, _, k₀, hgammaLb_pos, _, _, _, _, _, hk₀_ge1, _, _, _, hr_tail,
    hdist_all, htail_all⟩ := kl_convergence_tail_bounds hsa hprm htr hxStar hkl
  have hx_lim : Tendsto tr.x atTop (𝓝 xStar) :=
    convergence_of_hasKLPropertyAt hsa hprm htr hxStar ⟨η, fun t ↦ c * t ^ κ, hkl⟩
  have hev_U : ∀ᶠ k in atTop, tr.x (k + 1) ∈ U :=
    (tendsto_add_atTop_nat 1).eventually (hx_lim.eventually (hU_open.mem_nhds hxU))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev_U
  set ψStar : ℝ := (compositeObj f φ xStar).toReal
  have hstar_bot : compositeObj f φ xStar ≠ ⊥ := hsa.compositeObj_ne_bot xStar
  have hstar_top : compositeObj f φ xStar ≠ ⊤ :=
    compositeObj_ne_top_iff.2 (globConv_phi_ne_top hsa hprm htr hxStar)
  have hr_anti : Antitone tr.rVal := rVal_antitone hprm htr
  have hα_pos : 0 < 1 - prm.alphaMax := sub_pos.2 hprm.2.2.2.2.2.1
  have hγMax_pos : 0 < prm.gammaMax := hprm.2.1.trans_le hprm.2.2.1
  have hp_pos : 0 < prm.pMin := hprm.2.2.2.2.2.2.2.2.2.1
  have hκ_pos : 0 < κ := hκ.1
  have hcoef_pos : 0 < 1 / gammaLb + (Lρ : ℝ) := by positivity [Lρ.coe_nonneg]
  let σ : ℝ := ((1 - prm.alphaMax) / (2 * prm.gammaMax)) * prm.pMin /
    (c ^ 2 * κ ^ 2 * (1 / gammaLb + (Lρ : ℝ)) ^ 2)
  have hσ_pos : 0 < σ := by dsimp [σ]; positivity
  have h1mκ_pos : 0 < 1 - κ := sub_pos.2 hκ.2
  have h2mκ_pos : 0 < 2 * (1 - κ) := mul_pos two_pos h1mκ_pos
  refine ⟨gammaLb, Lρ, k₀, hgammaLb_pos, hk₀_ge1, htail_all, max k₀ N₀, le_max_left _ _,
    hσ_pos, fun k hk ↦ ?_⟩
  have hk_k0 : k₀ - 1 ≤ k := by have := (le_max_left k₀ N₀).trans hk; omega
  have hk_U : tr.x (k + 1) ∈ U := hN₀ k ((le_max_right k₀ N₀).trans hk)
  have hr_diff_nn : 0 ≤ tr.rVal k - tr.rVal (k + 1) := sub_nonneg.2 (hr_anti (Nat.le_succ k))
  rcases le_or_gt (compositeObj f φ (tr.x (k + 1))).toReal ψStar with hle | hgt
  · have h1 : (compositeObj f φ (tr.x (k + 1))).toReal - ψStar ≤ 0 := sub_nonpos.2 hle
    have h2 : 0 ≤ (1 / σ) ^ (1 / (2 * (1 - κ))) *
        (tr.rVal k - tr.rVal (k + 1)) ^ (1 / (2 * (1 - κ))) :=
      mul_nonneg (Real.rpow_nonneg (one_div_nonneg.2 hσ_pos.le) _)
        (Real.rpow_nonneg hr_diff_nn _)
    exact h1.trans h2
  · have hgap_pos : 0 < (compositeObj f φ (tr.x (k + 1))).toReal - ψStar := sub_pos.2 hgt
    have hψ_lt_r : (compositeObj f φ (tr.x (k + 1))).toReal ≤ tr.rVal (k + 1) :=
      compositeObj_toReal_le_rVal hsa hprm htr (k + 1)
    have hψ_lt_eta : (compositeObj f φ (tr.x (k + 1))).toReal < ψStar + η :=
      hψ_lt_r.trans_lt ((hr_anti (Nat.le_succ k)).trans_lt (hr_tail k hk_k0))
    have hbot1 := hsa.compositeObj_ne_bot (tr.x (k + 1))
    have htop1 := compositeObj_ne_top hsa hprm htr (k + 1)
    have hlt1 : compositeObj f φ xStar < compositeObj f φ (tr.x (k + 1)) := by
      rw [← EReal.coe_toReal hstar_top hstar_bot, ← EReal.coe_toReal htop1 hbot1,
        EReal.coe_lt_coe_iff]
      exact hgt
    have hlt2 : compositeObj f φ (tr.x (k + 1)) < compositeObj f φ xStar + (η : EReal) := by
      rw [← EReal.coe_toReal htop1 hbot1, ← EReal.coe_toReal hstar_top hstar_bot,
        ← EReal.coe_add, EReal.coe_lt_coe_iff]
      exact hψ_lt_eta
    obtain ⟨v, hv_mem, hv_norm⟩ := hdist_all k hk_k0
    have hkl_v := hkl_ineq (tr.x (k + 1)) hk_U hlt1 hlt2 v hv_mem
    rw [((Real.hasDerivAt_rpow_const (Or.inl hgap_pos.ne')).const_mul c).deriv, ← mul_assoc]
      at hkl_v
    have hcκ_pos : 0 < c * κ := mul_pos hc hκ.1
    have hM_pos : 0 < c * κ * (1 / gammaLb + (Lρ : ℝ)) := mul_pos hcκ_pos hcoef_pos
    have hbound1 : 1 ≤ (c * κ * (1 / gammaLb + (Lρ : ℝ))) *
        ((compositeObj f φ (tr.x (k + 1))).toReal - ψStar) ^ (κ - 1) *
        ‖tr.x (k + 1) - tr.x k‖ := by
      have h1 : c * κ * ((compositeObj f φ (tr.x (k + 1))).toReal - ψStar) ^ (κ - 1) * ‖v‖ ≤
          c * κ * ((compositeObj f φ (tr.x (k + 1))).toReal - ψStar) ^ (κ - 1) *
            ((1 / gammaLb + (Lρ : ℝ)) * ‖tr.x (k + 1) - tr.x k‖) :=
        mul_le_mul_of_nonneg_left hv_norm
          (mul_nonneg hcκ_pos.le (Real.rpow_nonneg hgap_pos.le _))
      linarith [hkl_v, h1]
    have hstep_lb : ((compositeObj f φ (tr.x (k + 1))).toReal - ψStar) ^ (1 - κ) /
          (c * κ * (1 / gammaLb + (Lρ : ℝ))) ≤ ‖tr.x (k + 1) - tr.x k‖ := by
      have hpow_neg : ((compositeObj f φ (tr.x (k + 1))).toReal - ψStar) ^ (κ - 1) =
          (((compositeObj f φ (tr.x (k + 1))).toReal - ψStar) ^ (1 - κ))⁻¹ := by
        rw [← Real.rpow_neg hgap_pos.le, neg_sub]
      have hpow_pos : 0 < ((compositeObj f φ (tr.x (k + 1))).toReal - ψStar) ^ (1 - κ) :=
        Real.rpow_pos_of_pos hgap_pos _
      rw [hpow_neg] at hbound1
      rw [div_le_iff₀ hM_pos]
      have h2 := mul_le_mul_of_nonneg_left hbound1 hpow_pos.le
      have heq : ((compositeObj f φ (tr.x (k + 1))).toReal - ψStar) ^ (1 - κ) *
          (c * κ * (1 / gammaLb + (Lρ : ℝ)) *
            (((compositeObj f φ (tr.x (k + 1))).toReal - ψStar) ^ (1 - κ))⁻¹ *
            ‖tr.x (k + 1) - tr.x k‖) =
          ‖tr.x (k + 1) - tr.x k‖ * (c * κ * (1 / gammaLb + (Lρ : ℝ))) := by
        field_simp [hpow_pos.ne']
      linarith
    have hsq_lb : ((compositeObj f φ (tr.x (k + 1))).toReal - ψStar) ^ (2 * (1 - κ)) /
          (c ^ 2 * κ ^ 2 * (1 / gammaLb + (Lρ : ℝ)) ^ 2) ≤ ‖tr.x (k + 1) - tr.x k‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (div_nonneg (Real.rpow_nonneg hgap_pos.le _) hM_pos.le)
        hstep_lb 2
      have hrpow_sq : (((compositeObj f φ (tr.x (k + 1))).toReal - ψStar) ^ (1 - κ)) ^ 2 =
          ((compositeObj f φ (tr.x (k + 1))).toReal - ψStar) ^ (2 * (1 - κ)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hgap_pos.le, Nat.cast_ofNat, mul_comm]
      rw [div_pow, hrpow_sq] at hsq
      have hden_sq : (c * κ * (1 / gammaLb + (Lρ : ℝ))) ^ 2 =
          c ^ 2 * κ ^ 2 * (1 / gammaLb + (Lρ : ℝ)) ^ 2 := by ring
      rwa [hden_sq] at hsq
    have hr_desc : prm.pMin * ((1 - prm.alphaMax) / (2 * prm.gammaMax)) *
          ‖tr.x (k + 1) - tr.x k‖ ^ 2 ≤ tr.rVal k - tr.rVal (k + 1) := by
      linarith [rVal_succ_le hprm htr k]
    have hσ_mul : σ * ((compositeObj f φ (tr.x (k + 1))).toReal - ψStar) ^ (2 * (1 - κ)) ≤
        tr.rVal k - tr.rVal (k + 1) := by
      have hmul := mul_le_mul_of_nonneg_left hsq_lb
        (mul_nonneg hp_pos.le (div_pos hα_pos (mul_pos two_pos hγMax_pos)).le)
      have heq_lhs : prm.pMin * ((1 - prm.alphaMax) / (2 * prm.gammaMax)) *
            (((compositeObj f φ (tr.x (k + 1))).toReal - ψStar) ^ (2 * (1 - κ)) /
              (c ^ 2 * κ ^ 2 * (1 / gammaLb + (Lρ : ℝ)) ^ 2)) =
          σ * ((compositeObj f φ (tr.x (k + 1))).toReal - ψStar) ^ (2 * (1 - κ)) := by
        dsimp [σ]; ring
      exact (heq_lhs ▸ hmul).trans hr_desc
    have hdiv_sig : ((compositeObj f φ (tr.x (k + 1))).toReal - ψStar) ^ (2 * (1 - κ)) ≤
        (1 / σ) * (tr.rVal k - tr.rVal (k + 1)) := by
      rw [one_div_mul_eq_div, le_div_iff₀ hσ_pos, mul_comm]
      exact hσ_mul
    have hrpow_res := Real.rpow_le_rpow (Real.rpow_nonneg hgap_pos.le _) hdiv_sig
      (one_div_nonneg.2 h2mκ_pos.le)
    rw [← Real.rpow_mul hgap_pos.le, mul_one_div_cancel h2mκ_pos.ne', Real.rpow_one,
      Real.mul_rpow (one_div_nonneg.2 hσ_pos.le) hr_diff_nn] at hrpow_res
    exact hrpow_res

private lemma rVal_aragon_recursion (hprm : IsNonmonotoneProxGradParams φ prm)
    (htr : IsNonmonotoneProxGradSeq f φ prm tr)
    {ψStar σ κ : ℝ} (hσ : 0 < σ) (hκ : κ ∈ Set.Ioo (0 : ℝ) 1)
    (hs_lim : Tendsto (fun k ↦ tr.rVal k - ψStar) atTop (𝓝 0))
    (hs_nn : ∀ k, 0 ≤ tr.rVal k - ψStar) (hs_anti : Antitone (fun k ↦ tr.rVal k - ψStar))
    (hσ_ineq : ∀ᶠ k in atTop,
      (compositeObj f φ (tr.x (k + 1))).toReal - ψStar ≤
        (1 / σ) ^ (1 / (2 * (1 - κ))) * (tr.rVal k - tr.rVal (k + 1)) ^ (1 / (2 * (1 - κ)))) :
    let β : ℝ := (1 / prm.pMin + (1 / σ) ^ (1 / (2 * (1 - κ)))) ^ max (1 : ℝ) (2 * (1 - κ))
    1 < β ∧ ∀ᶠ k in atTop,
      (tr.rVal k - ψStar) ^ max (1 : ℝ) (2 * (1 - κ)) ≤
        β * ((tr.rVal k - ψStar) - (tr.rVal (k + 1) - ψStar)) := by
  have hp0 : 0 < prm.pMin := hprm.2.2.2.2.2.2.2.2.2.1
  have hp1 : prm.pMin ≤ 1 := hprm.2.2.2.2.2.2.2.2.2.2.1
  have h1mκ_pos : 0 < 1 - κ := sub_pos.2 hκ.2
  have h2mκ_pos : 0 < 2 * (1 - κ) := mul_pos two_pos h1mκ_pos
  let e : ℝ := 1 / (2 * (1 - κ))
  let α' : ℝ := max (1 : ℝ) (2 * (1 - κ))
  let A : ℝ := 1 / prm.pMin + (1 / σ) ^ e
  let β : ℝ := A ^ α'
  have hA_gt1 : 1 < A := by
    have h1 : 1 ≤ 1 / prm.pMin := (one_le_div hp0).2 hp1
    have h2 : 0 < (1 / σ) ^ e := Real.rpow_pos_of_pos (one_div_pos.2 hσ) e
    dsimp [A]; linarith
  have hα'_ge1 : 1 ≤ α' := le_max_left 1 _
  have hα'_pos : 0 < α' := zero_lt_one.trans_le hα'_ge1
  have hβ_gt1 : 1 < β := by
    simpa [β, Real.one_rpow] using Real.rpow_lt_rpow zero_le_one hA_gt1 hα'_pos
  let q : ℝ := min 1 e
  have hq_pos : 0 < q := lt_min zero_lt_one (one_div_pos.2 h2mκ_pos)
  have hq_le1 : q ≤ 1 := min_le_left 1 e
  have hq_le_e : q ≤ e := min_le_right 1 e
  have hqα' : q * α' = 1 := by
    rcases le_or_gt 1 e with h1e | he1
    · have hq_eq : q = 1 := min_eq_left h1e
      have h2le : 2 * (1 - κ) ≤ 1 := by simpa [e] using (le_div_iff₀ h2mκ_pos).1 h1e
      have hα_eq : α' = 1 := max_eq_left h2le
      rw [hq_eq, hα_eq, mul_one]
    · have hq_eq : q = e := min_eq_right he1.le
      have h1lt : 1 < 2 * (1 - κ) := by simpa [e] using (div_lt_one h2mκ_pos).1 he1
      have hα_eq : α' = 2 * (1 - κ) := max_eq_right h1lt.le
      rw [hq_eq, hα_eq]
      dsimp [e]
      exact one_div_mul_cancel h2mκ_pos.ne'
  refine ⟨hβ_gt1, ?_⟩
  filter_upwards [hs_lim.eventually (Iic_mem_nhds zero_lt_one), hσ_ineq] with k hk_le1 hk_σ
  let s := fun j : ℕ ↦ tr.rVal j - ψStar
  set v : ℝ := (compositeObj f φ (tr.x (k + 1))).toReal
  have hcomp_eq : v = f (tr.x (k + 1)) + (φ (tr.x (k + 1))).toReal := by
    have hmem := htr.succ_mem_highOrderProxOp k
    have hbot := VariationalAnalysis.apply_ne_bot_of_mem_highOrderProxOp hmem
    have htop := VariationalAnalysis.apply_ne_top_of_mem_highOrderProxOp hmem
    change (compositeObj f φ (tr.x (k + 1))).toReal = _
    conv_lhs => rw [compositeObj_apply, ← EReal.coe_toReal htop hbot, ← EReal.coe_add,
      EReal.toReal_coe]
  have hψ_le_rk : v ≤ tr.rVal k := by
    have hmem := htr.succ_mem_highOrderProxOp k
    have hbot := VariationalAnalysis.apply_ne_bot_of_mem_highOrderProxOp hmem
    have htop := VariationalAnalysis.apply_ne_top_of_mem_highOrderProxOp hmem
    have hdesc := htr.compositeObj_succ_le k
    have hγ_pos : 0 < tr.gamma k := htr.gamma_pos hprm k
    have hα_lt : tr.alpha k < 1 := (htr.alpha_mem k).2.trans_lt hprm.2.2.2.2.2.1
    have hpen_nn : 0 ≤ (1 - tr.alpha k) / (2 * tr.gamma k) * ‖tr.x (k + 1) - tr.x k‖ ^ 2 :=
      mul_nonneg (div_pos (sub_pos.2 hα_lt) (mul_pos two_pos hγ_pos)).le (sq_nonneg _)
    rw [compositeObj_apply, ← EReal.coe_toReal htop hbot, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hdesc
    linarith [hcomp_eq]
  have hr_eq : tr.rVal (k + 1) = (1 - tr.p (k + 1)) * tr.rVal k + tr.p (k + 1) * v := by
    rw [htr.rVal_succ_eq k, hcomp_eq]
  have hp_mem := htr.p_succ_mem k
  have hs_succ_le : s (k + 1) ≤ (1 - prm.pMin) * s k + prm.pMin * (v - ψStar) := by
    have hlin : (tr.p (k + 1) - prm.pMin) * (tr.rVal k - v) ≥ 0 :=
      mul_nonneg (sub_nonneg.2 hp_mem.1) (sub_nonneg.2 hψ_le_rk)
    dsimp [s]
    nlinarith only [hr_eq, hlin]
  have hs_le_sum : s k ≤ (1 / prm.pMin) * (s k - s (k + 1)) +
      (1 / σ) ^ e * (s k - s (k + 1)) ^ e := by
    have hs_eq_diff : tr.rVal k - tr.rVal (k + 1) = s k - s (k + 1) := by dsimp [s]; ring
    rw [hs_eq_diff] at hk_σ
    have hk_σ' : v - ψStar ≤ (1 / σ) ^ e * (s k - s (k + 1)) ^ e := hk_σ
    have hmul : prm.pMin * (v - ψStar) ≤ prm.pMin * ((1 / σ) ^ e * (s k - s (k + 1)) ^ e) :=
      mul_le_mul_of_nonneg_left hk_σ' hp0.le
    have hpm : prm.pMin * s k ≤ (s k - s (k + 1)) +
        prm.pMin * ((1 / σ) ^ e * (s k - s (k + 1)) ^ e) := by
      linarith only [hs_succ_le, hmul]
    have hdiv := div_le_div_of_nonneg_right hpm hp0.le
    have hlhs : prm.pMin * s k / prm.pMin = s k := mul_div_cancel_left₀ _ hp0.ne'
    have hrhs : ((s k - s (k + 1)) + prm.pMin * ((1 / σ) ^ e * (s k - s (k + 1)) ^ e)) /
          prm.pMin =
        (1 / prm.pMin) * (s k - s (k + 1)) + (1 / σ) ^ e * (s k - s (k + 1)) ^ e := by
      field_simp [hp0.ne']
    rwa [hlhs, hrhs] at hdiv
  let d : ℝ := s k - s (k + 1)
  have hd_nn : 0 ≤ d := sub_nonneg.2 (hs_anti (Nat.le_succ k))
  have hd_le1 : d ≤ 1 := by
    have h1 : s (k + 1) ≥ 0 := hs_nn (k + 1)
    dsimp [d, s] at hk_le1 ⊢
    linarith
  have hd_le_pow1 : d ≤ d ^ q := by
    rcases eq_or_lt_of_le hd_nn with hd0 | hd_pos
    · rw [← hd0, Real.zero_rpow hq_pos.ne']
    · simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hd_pos hd_le1 hq_le1
  have hd_le_pow2 : d ^ e ≤ d ^ q := by
    rcases eq_or_lt_of_le hd_nn with hd0 | hd_pos
    · rw [← hd0, Real.zero_rpow (one_div_pos.2 h2mκ_pos).ne', Real.zero_rpow hq_pos.ne']
    · exact Real.rpow_le_rpow_of_exponent_ge hd_pos hd_le1 hq_le_e
  have hsk_le : s k ≤ A * d ^ q := by
    have h1 := mul_le_mul_of_nonneg_left hd_le_pow1 (one_div_nonneg.2 hp0.le)
    have h2 := mul_le_mul_of_nonneg_left hd_le_pow2 (Real.rpow_nonneg (one_div_nonneg.2 hσ.le) e)
    dsimp [A, d]
    linarith
  have hrpow_main := Real.rpow_le_rpow (hs_nn k) hsk_le hα'_pos.le
  rw [Real.mul_rpow (zero_le_one.trans hA_gt1.le) (Real.rpow_nonneg hd_nn q),
    ← Real.rpow_mul hd_nn q α', hqα', Real.rpow_one] at hrpow_main
  exact hrpow_main

end ConvergenceRate

section TailNormBound

variable {X : Type*} [NormedAddCommGroup X] {φ : X → EReal} {prm : ProxGradParams X}

private lemma norm_sub_xStar_tail_bound (hprm : IsNonmonotoneProxGradParams φ prm)
    {tr : ProxGradTrace X} {xStar : X} (hx_lim : Tendsto tr.x atTop (𝓝 xStar))
    {ψStar c κ gammaLb Lρ : ℝ} {k₀ : ℕ}
    (hc : 0 < c) (hκ : 0 < κ) (hgammaLb : 0 < gammaLb) (hLρ : 0 ≤ Lρ)
    (hr_anti : Antitone tr.rVal) (hge_star : ∀ j, ψStar ≤ tr.rVal j)
    (htail : ∀ k ≥ k₀ - 1, ∀ n ≥ k + 1,
      ∑ j ∈ Finset.Ico k n, ‖tr.x (j + 1) - tr.x j‖ ≤
        (4 / Real.sqrt (aConst prm * prm.pMin)) *
          (∑ j ∈ Finset.Icc (k + 1) (lIndex prm.pMin (k + 1)), xiSeq tr (j - 1)) +
        (2 * cHatConst prm gammaLb Lρ / Real.sqrt (aConst prm * prm.pMin)) *
          (∑ j ∈ Finset.Icc (k + 1) (lIndex prm.pMin (k + 1)), c * (tr.rVal j - ψStar) ^ κ)) :
    let m : ℕ := mIndex prm.pMin
    let tildeEta : ℝ := ((4 + 2 * cHatConst prm gammaLb Lρ * c) /
      Real.sqrt (aConst prm * prm.pMin)) * (m : ℝ)
    0 < tildeEta ∧ ∀ k ≥ k₀ - 1,
      ‖tr.x k - xStar‖ ≤
        (4 * (m : ℝ) / Real.sqrt (aConst prm * prm.pMin)) * (tr.rVal k - ψStar) ^ (1 / 2 : ℝ) +
        (2 * cHatConst prm gammaLb Lρ * (m : ℝ) * c / Real.sqrt (aConst prm * prm.pMin)) *
          (tr.rVal k - ψStar) ^ κ := by
  have hp0 : 0 < prm.pMin := hprm.2.2.2.2.2.2.2.2.2.1
  have hp1 : prm.pMin ≤ 1 := hprm.2.2.2.2.2.2.2.2.2.2.1
  have ha_pos : 0 < aConst prm := aConst_pos hprm
  have hrap_pos : 0 < Real.sqrt (aConst prm * prm.pMin) := Real.sqrt_pos.2 (mul_pos ha_pos hp0)
  have hcHat_pos : 0 < cHatConst prm gammaLb Lρ := cHatConst_pos hprm hgammaLb hLρ
  have hm_pos : 0 < mIndex prm.pMin := mIndex_pos hp0 hp1
  let tildeEta : ℝ := ((4 + 2 * cHatConst prm gammaLb Lρ * c) /
    Real.sqrt (aConst prm * prm.pMin)) * (mIndex prm.pMin : ℝ)
  have htilde_pos : 0 < tildeEta :=
    mul_pos (div_pos (by positivity) hrap_pos) (Nat.cast_pos.2 hm_pos)
  refine ⟨htilde_pos, fun k hk ↦ ?_⟩
  have hbd_n : ∀ n ≥ k + 1, ‖tr.x n - tr.x k‖ ≤
      (4 * (mIndex prm.pMin : ℝ) / Real.sqrt (aConst prm * prm.pMin)) *
        (tr.rVal k - ψStar) ^ (1 / 2 : ℝ) +
      (2 * cHatConst prm gammaLb Lρ * (mIndex prm.pMin : ℝ) * c /
        Real.sqrt (aConst prm * prm.pMin)) *
        (tr.rVal k - ψStar) ^ κ := by
    intro n hn
    have htri : ‖tr.x n - tr.x k‖ ≤ ∑ j ∈ Finset.Ico k n, ‖tr.x (j + 1) - tr.x j‖ := by
      have htele : tr.x n - tr.x k = ∑ j ∈ Finset.Ico k n, (tr.x (j + 1) - tr.x j) := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (Nat.lt_of_succ_le hn))
        clear hn
        induction d with
        | zero => simp
        | succ d ih =>
          rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right k d), ← ih]
          abel
      rw [htele]
      exact norm_sum_le _ _
    have hcard : (Finset.Icc (k + 1) (lIndex prm.pMin (k + 1))).card = mIndex prm.pMin := by
      rw [Icc_lIndex_eq_Ico hp0 hp1, Nat.card_Ico]; omega
    have hsum1 : ∑ j ∈ Finset.Icc (k + 1) (lIndex prm.pMin (k + 1)), xiSeq tr (j - 1) ≤
        (mIndex prm.pMin : ℝ) * (tr.rVal k - ψStar) ^ (1 / 2 : ℝ) := by
      calc ∑ j ∈ Finset.Icc (k + 1) (lIndex prm.pMin (k + 1)), xiSeq tr (j - 1)
          ≤ ∑ _j ∈ Finset.Icc (k + 1) (lIndex prm.pMin (k + 1)),
              (tr.rVal k - ψStar) ^ (1 / 2 : ℝ) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            rw [Finset.mem_Icc] at hj
            rw [xiSeq_apply, Real.sqrt_eq_rpow]
            refine Real.rpow_le_rpow (sub_nonneg.2 (hr_anti (Nat.le_succ _))) ?_ (by norm_num)
            have hle1 : tr.rVal (j - 1) ≤ tr.rVal k := hr_anti (by omega)
            have hle2 : ψStar ≤ tr.rVal (j - 1 + 1) := hge_star _
            linarith
        _ = (mIndex prm.pMin : ℝ) * (tr.rVal k - ψStar) ^ (1 / 2 : ℝ) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
    have hsum2 : ∑ j ∈ Finset.Icc (k + 1) (lIndex prm.pMin (k + 1)), c * (tr.rVal j - ψStar) ^ κ ≤
        (mIndex prm.pMin : ℝ) * (c * (tr.rVal k - ψStar) ^ κ) := by
      calc ∑ j ∈ Finset.Icc (k + 1) (lIndex prm.pMin (k + 1)), c * (tr.rVal j - ψStar) ^ κ
          ≤ ∑ _j ∈ Finset.Icc (k + 1) (lIndex prm.pMin (k + 1)), c * (tr.rVal k - ψStar) ^ κ := by
            refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ hc.le
            rw [Finset.mem_Icc] at hj
            exact Real.rpow_le_rpow (sub_nonneg.2 (hge_star j))
              (sub_le_sub_right (hr_anti (by omega)) ψStar) hκ.le
        _ = (mIndex prm.pMin : ℝ) * (c * (tr.rVal k - ψStar) ^ κ) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
    have htail_k := htail k hk n hn
    have hmul1 := mul_le_mul_of_nonneg_left hsum1
      (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hrap_pos.le)
    have hmul2 := mul_le_mul_of_nonneg_left hsum2
      (div_nonneg (mul_nonneg two_pos.le hcHat_pos.le) hrap_pos.le)
    calc ‖tr.x n - tr.x k‖
        ≤ ∑ j ∈ Finset.Ico k n, ‖tr.x (j + 1) - tr.x j‖ := htri
      _ ≤ (4 / Real.sqrt (aConst prm * prm.pMin)) *
            ((mIndex prm.pMin : ℝ) * (tr.rVal k - ψStar) ^ (1 / 2 : ℝ)) +
          (2 * cHatConst prm gammaLb Lρ / Real.sqrt (aConst prm * prm.pMin)) *
            ((mIndex prm.pMin : ℝ) * (c * (tr.rVal k - ψStar) ^ κ)) := by linarith
      _ = _ := by ring
  have hlim_norm : Tendsto (fun n ↦ ‖tr.x n - tr.x k‖) atTop (𝓝 ‖xStar - tr.x k‖) :=
    (hx_lim.sub_const (tr.x k)).norm
  have hlim_le := le_of_tendsto_of_tendsto hlim_norm tendsto_const_nhds
    (eventually_atTop.2 ⟨k + 1, hbd_n⟩)
  rwa [norm_sub_rev] at hlim_le

private lemma norm_sub_xStar_le_tildeEta_rpow (hprm : IsNonmonotoneProxGradParams φ prm)
    {tr : ProxGradTrace X} {xStar : X} (hx_lim : Tendsto tr.x atTop (𝓝 xStar))
    {ψStar c κ gammaLb Lρ : ℝ} {k₀ : ℕ}
    (hc : 0 < c) (hκ : 0 < κ) (hgammaLb : 0 < gammaLb) (hLρ : 0 ≤ Lρ)
    (hr_anti : Antitone tr.rVal) (hge_star : ∀ j, ψStar ≤ tr.rVal j)
    (hs_lim : Tendsto (fun k ↦ tr.rVal k - ψStar) atTop (𝓝 0))
    (htail : ∀ k ≥ k₀ - 1, ∀ n ≥ k + 1,
      ∑ j ∈ Finset.Ico k n, ‖tr.x (j + 1) - tr.x j‖ ≤
        (4 / Real.sqrt (aConst prm * prm.pMin)) *
          (∑ j ∈ Finset.Icc (k + 1) (lIndex prm.pMin (k + 1)), xiSeq tr (j - 1)) +
        (2 * cHatConst prm gammaLb Lρ / Real.sqrt (aConst prm * prm.pMin)) *
          (∑ j ∈ Finset.Icc (k + 1) (lIndex prm.pMin (k + 1)), c * (tr.rVal j - ψStar) ^ κ)) :
    let tildeEta : ℝ := ((4 + 2 * cHatConst prm gammaLb Lρ * c) /
      Real.sqrt (aConst prm * prm.pMin)) * (mIndex prm.pMin : ℝ)
    0 < tildeEta ∧ ∀ᶠ k in atTop,
      ‖tr.x k - xStar‖ ≤ tildeEta * (tr.rVal k - ψStar) ^ min (1 / 2 : ℝ) κ := by
  obtain ⟨htilde_pos, hbd⟩ := norm_sub_xStar_tail_bound hprm hx_lim hc hκ hgammaLb hLρ hr_anti
    hge_star htail
  have hp0 : 0 < prm.pMin := hprm.2.2.2.2.2.2.2.2.2.1
  have hrap_pos : 0 < Real.sqrt (aConst prm * prm.pMin) :=
    Real.sqrt_pos.2 (mul_pos (aConst_pos hprm) hp0)
  have hcHat_pos : 0 < cHatConst prm gammaLb Lρ := cHatConst_pos hprm hgammaLb hLρ
  let tildeEta : ℝ := ((4 + 2 * cHatConst prm gammaLb Lρ * c) /
    Real.sqrt (aConst prm * prm.pMin)) * (mIndex prm.pMin : ℝ)
  have hsplit :
      4 * (mIndex prm.pMin : ℝ) / Real.sqrt (aConst prm * prm.pMin) +
        2 * cHatConst prm gammaLb Lρ * (mIndex prm.pMin : ℝ) * c /
          Real.sqrt (aConst prm * prm.pMin) = tildeEta := by
    dsimp [tildeEta]; ring
  refine ⟨htilde_pos, ?_⟩
  filter_upwards [eventually_ge_atTop (k₀ - 1),
    hs_lim.eventually (Iic_mem_nhds zero_lt_one)] with k hk hk_le1
  have hraw := hbd k hk
  have hs_nn : 0 ≤ tr.rVal k - ψStar := sub_nonneg.2 (hge_star k)
  have hrpow1 : (tr.rVal k - ψStar) ^ (1 / 2 : ℝ) ≤
      (tr.rVal k - ψStar) ^ min (1 / 2 : ℝ) κ := by
    rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
    · rw [← hs0, Real.zero_rpow (by norm_num),
        Real.zero_rpow (lt_min (by norm_num) hκ).ne']
    · exact Real.rpow_le_rpow_of_exponent_ge hs_pos hk_le1 (min_le_left _ _)
  have hrpow2 : (tr.rVal k - ψStar) ^ κ ≤
      (tr.rVal k - ψStar) ^ min (1 / 2 : ℝ) κ := by
    rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
    · rw [← hs0, Real.zero_rpow hκ.ne', Real.zero_rpow (lt_min (by norm_num) hκ).ne']
    · exact Real.rpow_le_rpow_of_exponent_ge hs_pos hk_le1 (min_le_right _ _)
  have hc1_nn : 0 ≤ 4 * (mIndex prm.pMin : ℝ) / Real.sqrt (aConst prm * prm.pMin) :=
    div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hrap_pos.le
  have hc2_nn : 0 ≤ 2 * cHatConst prm gammaLb Lρ * (mIndex prm.pMin : ℝ) * c /
      Real.sqrt (aConst prm * prm.pMin) :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hcHat_pos.le)
      (Nat.cast_nonneg _)) hc.le) hrap_pos.le
  have hm1 := mul_le_mul_of_nonneg_left hrpow1 hc1_nn
  have hm2 := mul_le_mul_of_nonneg_left hrpow2 hc2_nn
  calc ‖tr.x k - xStar‖
      ≤ (4 * (mIndex prm.pMin : ℝ) / Real.sqrt (aConst prm * prm.pMin)) *
            (tr.rVal k - ψStar) ^ (1 / 2 : ℝ) +
          (2 * cHatConst prm gammaLb Lρ * (mIndex prm.pMin : ℝ) * c /
            Real.sqrt (aConst prm * prm.pMin)) * (tr.rVal k - ψStar) ^ κ := hraw
    _ ≤ (4 * (mIndex prm.pMin : ℝ) / Real.sqrt (aConst prm * prm.pMin)) *
            (tr.rVal k - ψStar) ^ min (1 / 2 : ℝ) κ +
          (2 * cHatConst prm gammaLb Lρ * (mIndex prm.pMin : ℝ) * c /
            Real.sqrt (aConst prm * prm.pMin)) * (tr.rVal k - ψStar) ^ min (1 / 2 : ℝ) κ :=
        add_le_add hm1 hm2
    _ = tildeEta * (tr.rVal k - ψStar) ^ min (1 / 2 : ℝ) κ := by
        rw [← add_mul, hsplit]

end TailNormBound

section ConvergenceRate

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {f : X → ℝ} {φ : X → EReal} {prm : ProxGradParams X} {tr : ProxGradTrace X}

/-- Power-law KL convergence rate in the regime `κ ∈ [1/2, 1)`: `{R_k}` converges Q-linearly
to `ψ(x^*)` and `{x^k}` converges R-linearly to `x^*` (both `Optimization.ConvergesRLinearlyTo`
and `IsRootTestRLin`). -/
theorem convergenceRate_part_a (hsa : IsStandingAssumption f φ)
    (hprm : IsNonmonotoneProxGradParams φ prm) (htr : IsNonmonotoneProxGradSeq f φ prm tr)
    {xStar : X} (hxStar : MapClusterPt xStar atTop tr.x) {η c κ : ℝ}
    (hc : 0 < c) (hκ : κ ∈ Set.Ico (1 / 2 : ℝ) 1)
    (hkl : HasKLDesingularizerAt (compositeObj f φ) xStar η (fun t ↦ c * t ^ κ)) :
    (∃ r, Optimization.ConvergesQLinearlyTo tr.rVal (compositeObj f φ xStar).toReal r) ∧
      Optimization.ConvergesRLinearlyTo tr.x xStar ∧ IsRootTestRLin tr.x xStar := by
  have hκ_oo : κ ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le (by norm_num) hκ.1, hκ.2⟩
  obtain ⟨gammaLb, Lρ, k₀, hgammaLb_pos, _, htail_all, _, _, hσ_pos, hσ_ineq⟩ :=
    sigma_inequality_eventually hsa hprm htr hxStar hc hκ_oo hkl
  set σ : ℝ := ((1 - prm.alphaMax) / (2 * prm.gammaMax)) * prm.pMin /
    (c ^ 2 * κ ^ 2 * (1 / gammaLb + (Lρ : ℝ)) ^ 2)
  set ψStar : ℝ := (compositeObj f φ xStar).toReal
  have hr_anti : Antitone tr.rVal := rVal_antitone hprm htr
  have hr_lim : Tendsto tr.rVal atTop (𝓝 ψStar) := (globConv_tendsto_rVal hsa hprm htr hxStar).2
  have hge_star : ∀ j, ψStar ≤ tr.rVal j := fun j ↦ hr_anti.le_of_tendsto hr_lim j
  let s : ℕ → ℝ := fun k ↦ tr.rVal k - ψStar
  have hs_nn : ∀ k, 0 ≤ s k := fun k ↦ sub_nonneg.2 (hge_star k)
  have hs_anti : Antitone s := fun a b hab ↦ sub_le_sub_right (hr_anti hab) ψStar
  have hs_lim : Tendsto s atTop (𝓝 0) := by
    simpa [s, sub_self] using hr_lim.sub_const ψStar
  obtain ⟨hβ_gt1, hrec⟩ := rVal_aragon_recursion hprm htr hσ_pos hκ_oo hs_lim hs_nn hs_anti
    (eventually_atTop.2 ⟨_, hσ_ineq⟩)
  have hmax_eq : max (1 : ℝ) (2 * (1 - κ)) = 1 := max_eq_left (by linarith [hκ.1])
  rw [hmax_eq] at hβ_gt1 hrec
  have hq_s : Optimization.ConvergesQLinearlyTo s 0
      (1 - 1 / (1 / prm.pMin + (1 / σ) ^ (1 / (2 * (1 - κ)))) ^ (1 : ℝ)) :=
    lemma_aragon_part_a_of_one_lt (α := 1) ⟨zero_lt_one, le_rfl⟩ hβ_gt1 hs_nn hs_anti hs_lim hrec
  have hq_rVal : Optimization.ConvergesQLinearlyTo tr.rVal ψStar
      (1 - 1 / (1 / prm.pMin + (1 / σ) ^ (1 / (2 * (1 - κ)))) ^ (1 : ℝ)) := by
    refine ⟨hq_s.1, hq_s.2.1, hq_s.2.2.mono fun k hk ↦ ?_⟩
    simpa [s, Real.dist_eq, sub_zero] using hk
  have hx_lim : Tendsto tr.x atTop (𝓝 xStar) :=
    convergence_of_hasKLPropertyAt hsa hprm htr hxStar ⟨η, fun t ↦ c * t ^ κ, hkl⟩
  obtain ⟨htilde_pos, hnorm_tail⟩ := norm_sub_xStar_le_tildeEta_rpow hprm hx_lim hc hκ_oo.1
    hgammaLb_pos Lρ.coe_nonneg hr_anti hge_star hs_lim htail_all
  have hmin_eq : min (1 / 2 : ℝ) κ = 1 / 2 := min_eq_left hκ.1
  rw [hmin_eq] at hnorm_tail
  obtain ⟨μ, hμ_oo, C₀, hC₀_pos, N₀, hN₀⟩ := hq_s.convergesRLinearlyTo
  let tildeEta : ℝ := ((4 + 2 * cHatConst prm gammaLb (Lρ : ℝ) * c) /
    Real.sqrt (aConst prm * prm.pMin)) * (mIndex prm.pMin : ℝ)
  have hsqrtμ_oo : Real.sqrt μ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.2 hμ_oo.1, by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hμ_oo.1.le hμ_oo.2⟩
  have hx_rlin : Optimization.ConvergesRLinearlyTo tr.x xStar := by
    refine convergesRLinearlyTo_of_norm_le_mul_pow (mul_pos htilde_pos (Real.sqrt_pos.2 hC₀_pos))
      hsqrtμ_oo ?_
    filter_upwards [eventually_ge_atTop N₀, hnorm_tail] with k hkN hnorm_k
    have hsk_bd : s k ≤ C₀ * μ ^ k := by
      have h1 := hN₀ k hkN
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hs_nn k)] at h1
    have hsqrt_bd : (s k) ^ (1 / 2 : ℝ) ≤ Real.sqrt C₀ * (Real.sqrt μ) ^ k := by
      rw [← Real.sqrt_eq_rpow]
      calc Real.sqrt (s k) ≤ Real.sqrt (C₀ * μ ^ k) := Real.sqrt_le_sqrt hsk_bd
        _ = Real.sqrt C₀ * Real.sqrt (μ ^ k) := Real.sqrt_mul hC₀_pos.le _
        _ = Real.sqrt C₀ * (Real.sqrt μ) ^ k := by
            congr 1
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hμ_oo.1.le, mul_comm,
              Real.rpow_mul hμ_oo.1.le, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    calc ‖tr.x k - xStar‖ ≤ tildeEta * (s k) ^ (1 / 2 : ℝ) := hnorm_k
      _ ≤ tildeEta * (Real.sqrt C₀ * (Real.sqrt μ) ^ k) :=
          mul_le_mul_of_nonneg_left hsqrt_bd htilde_pos.le
      _ = (tildeEta * Real.sqrt C₀) * (Real.sqrt μ) ^ k := by ring
  exact ⟨⟨_, hq_rVal⟩, hx_rlin, convergesRLinearlyTo_iff_isRootTestRLin.1 hx_rlin⟩

/-- Power-law KL convergence rate in the sublinear regime `κ ∈ (0, 1/2)`: there exist constants
`η₁, η₂ > 0` such that eventually `R_k - ψ(x^*) ≤ η₁ k^{-(1 / (1 - 2κ))}` and
`‖x^k - x^*‖ ≤ η₂ k^{-(κ / (1 - 2κ))}`. -/
theorem convergenceRate_part_b (hsa : IsStandingAssumption f φ)
    (hprm : IsNonmonotoneProxGradParams φ prm) (htr : IsNonmonotoneProxGradSeq f φ prm tr)
    {xStar : X} (hxStar : MapClusterPt xStar atTop tr.x) {η c κ : ℝ}
    (hc : 0 < c) (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hkl : HasKLDesingularizerAt (compositeObj f φ) xStar η (fun t ↦ c * t ^ κ)) :
    ∃ η₁ > (0 : ℝ), ∃ η₂ > (0 : ℝ), ∀ᶠ k in atTop,
      tr.rVal k - (compositeObj f φ xStar).toReal ≤ η₁ * (k : ℝ) ^ (-(1 / (1 - 2 * κ))) ∧
        ‖tr.x k - xStar‖ ≤ η₂ * (k : ℝ) ^ (-(κ / (1 - 2 * κ))) := by
  have hκ_oo : κ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hκ.1, hκ.2.trans (by norm_num)⟩
  obtain ⟨gammaLb, Lρ, k₀, hgammaLb_pos, _, htail_all, _, _, hσ_pos, hσ_ineq⟩ :=
    sigma_inequality_eventually hsa hprm htr hxStar hc hκ_oo hkl
  set ψStar : ℝ := (compositeObj f φ xStar).toReal
  have hr_anti : Antitone tr.rVal := rVal_antitone hprm htr
  have hr_lim : Tendsto tr.rVal atTop (𝓝 ψStar) := (globConv_tendsto_rVal hsa hprm htr hxStar).2
  have hge_star : ∀ j, ψStar ≤ tr.rVal j := fun j ↦ hr_anti.le_of_tendsto hr_lim j
  let s : ℕ → ℝ := fun k ↦ tr.rVal k - ψStar
  have hs_nn : ∀ k, 0 ≤ s k := fun k ↦ sub_nonneg.2 (hge_star k)
  have hs_anti : Antitone s := fun a b hab ↦ sub_le_sub_right (hr_anti hab) ψStar
  have hs_lim : Tendsto s atTop (𝓝 0) := by
    simpa [s, sub_self] using hr_lim.sub_const ψStar
  obtain ⟨hβ_gt1, hrec⟩ := rVal_aragon_recursion hprm htr hσ_pos hκ_oo hs_lim hs_nn hs_anti
    (eventually_atTop.2 ⟨_, hσ_ineq⟩)
  have h2mκ_gt1 : 1 < 2 * (1 - κ) := by linarith [hκ.2]
  have hmax_eq : max (1 : ℝ) (2 * (1 - κ)) = 2 * (1 - κ) := max_eq_right h2mκ_gt1.le
  rw [hmax_eq] at hβ_gt1 hrec
  obtain ⟨η₁, hη₁_pos, hη₁_tail⟩ := lemma_aragon_part_b h2mκ_gt1 (zero_lt_one.trans hβ_gt1)
    hs_nn hs_anti hrec
  have hα_sub : 2 * (1 - κ) - 1 = 1 - 2 * κ := by ring
  rw [hα_sub] at hη₁_tail
  have hx_lim : Tendsto tr.x atTop (𝓝 xStar) :=
    convergence_of_hasKLPropertyAt hsa hprm htr hxStar ⟨η, fun t ↦ c * t ^ κ, hkl⟩
  obtain ⟨htilde_pos, hnorm_tail⟩ := norm_sub_xStar_le_tildeEta_rpow hprm hx_lim hc hκ.1
    hgammaLb_pos Lρ.coe_nonneg hr_anti hge_star hs_lim htail_all
  have hmin_eq : min (1 / 2 : ℝ) κ = κ := min_eq_right hκ.2.le
  rw [hmin_eq] at hnorm_tail
  let tildeEta : ℝ := ((4 + 2 * cHatConst prm gammaLb (Lρ : ℝ) * c) /
    Real.sqrt (aConst prm * prm.pMin)) * (mIndex prm.pMin : ℝ)
  let η₂ : ℝ := tildeEta * η₁ ^ κ
  have hη₂_pos : 0 < η₂ := mul_pos htilde_pos (Real.rpow_pos_of_pos hη₁_pos κ)
  refine ⟨η₁, hη₁_pos, η₂, hη₂_pos, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hη₁_tail, hnorm_tail] with k hk1 hs_bd hnorm_k
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk1
  refine ⟨hs_bd, ?_⟩
  have hrpow1 : (s k) ^ κ ≤ (η₁ * (k : ℝ) ^ (-(1 / (1 - 2 * κ)))) ^ κ :=
    Real.rpow_le_rpow (hs_nn k) hs_bd hκ.1.le
  have hrpow2 : (η₁ * (k : ℝ) ^ (-(1 / (1 - 2 * κ)))) ^ κ =
      η₁ ^ κ * (k : ℝ) ^ (-(κ / (1 - 2 * κ))) := by
    rw [Real.mul_rpow hη₁_pos.le (Real.rpow_nonneg hk_pos.le _), ← Real.rpow_mul hk_pos.le]
    congr 2
    ring
  calc ‖tr.x k - xStar‖ ≤ tildeEta * (s k) ^ κ := hnorm_k
    _ ≤ tildeEta * (η₁ ^ κ * (k : ℝ) ^ (-(κ / (1 - 2 * κ)))) :=
        mul_le_mul_of_nonneg_left (hrpow2 ▸ hrpow1) htilde_pos.le
    _ = η₂ * (k : ℝ) ^ (-(κ / (1 - 2 * κ))) := by dsimp [η₂]; ring

/-- Power-law KL convergence and rate theorem: if `xStar` is an accumulation point where `ψ` has
a power-law KL desingularizer `t ↦ c * t ^ κ` (`c > 0`, `κ ∈ (0, 1)`), then `tr.x → xStar` and
the linear (`1 / 2 ≤ κ`) or polynomial (`κ < 1 / 2`) rate bounds hold. -/
theorem convergenceRate (hsa : IsStandingAssumption f φ)
    (hprm : IsNonmonotoneProxGradParams φ prm) (htr : IsNonmonotoneProxGradSeq f φ prm tr)
    {xStar : X} (hxStar : MapClusterPt xStar atTop tr.x) {η c κ : ℝ}
    (hc : 0 < c) (hκ : κ ∈ Set.Ioo (0 : ℝ) 1)
    (hkl : HasKLDesingularizerAt (compositeObj f φ) xStar η (fun t ↦ c * t ^ κ)) :
    Tendsto tr.x atTop (𝓝 xStar) ∧
      (1 / 2 ≤ κ →
        (∃ r, Optimization.ConvergesQLinearlyTo tr.rVal (compositeObj f φ xStar).toReal r) ∧
          Optimization.ConvergesRLinearlyTo tr.x xStar ∧ IsRootTestRLin tr.x xStar) ∧
      (κ < 1 / 2 →
        ∃ η₁ > (0 : ℝ), ∃ η₂ > (0 : ℝ), ∀ᶠ k in atTop,
          tr.rVal k - (compositeObj f φ xStar).toReal ≤ η₁ * (k : ℝ) ^ (-(1 / (1 - 2 * κ))) ∧
            ‖tr.x k - xStar‖ ≤ η₂ * (k : ℝ) ^ (-(κ / (1 - 2 * κ)))) :=
  ⟨convergence_of_hasKLPropertyAt hsa hprm htr hxStar ⟨η, fun t ↦ c * t ^ κ, hkl⟩,
    fun hκa ↦ convergenceRate_part_a hsa hprm htr hxStar hc ⟨hκa, hκ.2⟩ hkl,
    fun hκb ↦ convergenceRate_part_b hsa hprm htr hxStar hc ⟨hκ.1, hκb⟩ hkl⟩

/-- Subsequence form of the power-law KL convergence and rate theorem: if `{x^{σ t}}` converges to
`xStar` (`Tendsto σ atTop atTop`) where `ψ` has power-law KL desingularizer `t ↦ c * t ^ κ`, then
`tr.x → xStar` and both rate regimes hold. -/
theorem convergenceRate_of_subseq (hsa : IsStandingAssumption f φ)
    (hprm : IsNonmonotoneProxGradParams φ prm) (htr : IsNonmonotoneProxGradSeq f φ prm tr)
    {xStar : X} {σ : ℕ → ℕ} (hσ_top : Tendsto σ atTop atTop)
    (hσ_lim : Tendsto (fun t ↦ tr.x (σ t)) atTop (𝓝 xStar))
    {η c κ : ℝ} (hc : 0 < c) (hκ : κ ∈ Set.Ioo (0 : ℝ) 1)
    (hkl : HasKLDesingularizerAt (compositeObj f φ) xStar η (fun t ↦ c * t ^ κ)) :
    Tendsto tr.x atTop (𝓝 xStar) ∧
      (1 / 2 ≤ κ →
        (∃ r, Optimization.ConvergesQLinearlyTo tr.rVal (compositeObj f φ xStar).toReal r) ∧
          Optimization.ConvergesRLinearlyTo tr.x xStar ∧ IsRootTestRLin tr.x xStar) ∧
      (κ < 1 / 2 →
        ∃ η₁ > (0 : ℝ), ∃ η₂ > (0 : ℝ), ∀ᶠ k in atTop,
          tr.rVal k - (compositeObj f φ xStar).toReal ≤ η₁ * (k : ℝ) ^ (-(1 / (1 - 2 * κ))) ∧
            ‖tr.x k - xStar‖ ≤ η₂ * (k : ℝ) ^ (-(κ / (1 - 2 * κ)))) :=
  convergenceRate hsa hprm htr (MapClusterPt.of_comp hσ_top hσ_lim.mapClusterPt) hc hκ hkl

end ConvergenceRate

/-! ### Generalized Nonmonotone Projected Gradient Method -/

section GeneralizedProjectedGradient

/-- `VariationalAnalysis.charIndicator S` is proper if and only if `S.Nonempty`. -/
theorem isProperPotential_charIndicator_iff {X : Type*} {S : Set X} :
    VariationalAnalysis.IsProperPotential (VariationalAnalysis.charIndicator S) ↔ S.Nonempty := by
  simp only [VariationalAnalysis.isProperPotential_iff,
    VariationalAnalysis.charIndicator_ne_bot, ne_eq,
    VariationalAnalysis.charIndicator_eq_top_iff, not_not, Set.Nonempty]
  exact and_iff_right fun _ ↦ not_false

/-- For a nonempty set `S`, `VariationalAnalysis.charIndicator S` is proper. -/
theorem isProperPotential_charIndicator {X : Type*} {S : Set X} (hS : S.Nonempty) :
    VariationalAnalysis.IsProperPotential (VariationalAnalysis.charIndicator S) :=
  isProperPotential_charIndicator_iff.2 hS

/-- For a closed set `S`, `VariationalAnalysis.charIndicator S` is lower semicontinuous. -/
theorem lowerSemicontinuous_charIndicator_of_isClosed {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsClosed S) :
    LowerSemicontinuous (VariationalAnalysis.charIndicator S) :=
  VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.2 hS

/-- Projection characterization of the indicator proximal operator: for any `γ > 0`, the quadratic
proximal operator `highOrderProxOp (charIndicator S) 2 γ z` coincides with `nearestPts S z`. -/
theorem mem_highOrderProxOp_charIndicator_iff_mem_nearestPts {X : Type*} [SeminormedAddCommGroup X]
    {S : Set X} {γ : ℝ} (hγ : 0 < γ) {z y : X} :
    y ∈ VariationalAnalysis.highOrderProxOp (VariationalAnalysis.charIndicator S) 2 γ z ↔
      y ∈ VariationalAnalysis.nearestPts S z := by
  classical
  have heq : ∀ u : X,
      VariationalAnalysis.highOrderProxObj (VariationalAnalysis.charIndicator S) 2 γ z u =
        if u ∈ S then (((dist z u) ^ 2 / (2 * γ) : ℝ) : EReal) else ⊤ := fun u ↦ by
    rw [VariationalAnalysis.highOrderProxObj_apply, dist_eq_norm, Real.rpow_two]
    by_cases hu : u ∈ S
    · simp [hu]
    · simp [hu, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
  constructor
  · intro hy
    have htop : VariationalAnalysis.charIndicator S y ≠ ⊤ :=
      VariationalAnalysis.apply_ne_top_of_mem_highOrderProxOp hy
    have hyS : y ∈ S := by
      rwa [ne_eq, VariationalAnalysis.charIndicator_eq_top_iff, not_not] at htop
    refine VariationalAnalysis.mem_nearestPts_iff.2 ⟨hyS, fun w hw ↦ ?_⟩
    have hle := isMinOn_univ_iff.1
      (VariationalAnalysis.isMinOn_highOrderProxObj_of_mem_highOrderProxOp hy) w
    simp only [heq y, heq w, hyS, hw, ↓reduceIte, EReal.coe_le_coe_iff] at hle
    have hsq : dist z y ^ 2 ≤ dist z w ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hle (mul_pos two_pos hγ).le
      rwa [div_mul_cancel₀ _ (mul_pos two_pos hγ).ne',
        div_mul_cancel₀ _ (mul_pos two_pos hγ).ne'] at hmul
    exact le_of_sq_le_sq hsq dist_nonneg
  · intro hy
    rw [VariationalAnalysis.mem_nearestPts_iff] at hy
    refine VariationalAnalysis.mem_highOrderProxOp_of_isMinOn ?_ ?_ (isMinOn_univ_iff.2 fun w ↦ ?_)
    · simp only [heq y, hy.1, ↓reduceIte]; exact EReal.coe_ne_bot _
    · simp only [heq y, hy.1, ↓reduceIte]; exact EReal.coe_ne_top _
    · rw [heq y, heq w]
      simp only [hy.1, ↓reduceIte]
      split_ifs with hw
      · rw [EReal.coe_le_coe_iff]
        have hd1 : 0 ≤ dist z y := dist_nonneg
        have hd2 : 0 ≤ dist z w := dist_nonneg
        have hsq : dist z y ^ 2 ≤ dist z w ^ 2 := sq_le_sq' (by linarith [hy.2 w hw]) (hy.2 w hw)
        exact div_le_div_of_nonneg_right hsq (mul_pos two_pos hγ).le
      · exact le_top

/-- In a proper normed additive group (in particular any finite-dimensional real inner product
space), for every nonempty closed set `S` and `γ > 0`, the projected-gradient proximal operator
`highOrderProxOp (charIndicator S) 2 γ z` is nonempty. -/
theorem nonempty_highOrderProxOp_charIndicator_of_isClosed {X : Type*} [NormedAddCommGroup X]
    [ProperSpace X] {S : Set X} (hSne : S.Nonempty) (hS : IsClosed S) {γ : ℝ} (hγ : 0 < γ)
    (z : X) :
    (VariationalAnalysis.highOrderProxOp (VariationalAnalysis.charIndicator S) 2 γ z).Nonempty := by
  obtain ⟨y, hy⟩ := VariationalAnalysis.nonempty_nearestPts_of_isClosed hSne hS z
  exact ⟨y, (mem_highOrderProxOp_charIndicator_iff_mem_nearestPts hγ).2 hy⟩

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Characterization of `IsStandingAssumption` for `φ = VariationalAnalysis.charIndicator S`:
affine minorizability is automatic (`0 ≤ δ_S`), so `IsStandingAssumption f (charIndicator S)` holds
iff `f` is `C¹`, `S` is nonempty and closed, `f` is bounded below on `S`, and `∇f` is locally
Lipschitz. -/
theorem isStandingAssumption_charIndicator_iff [CompleteSpace X]
    {f : X → ℝ} {S : Set X} :
    IsStandingAssumption f (VariationalAnalysis.charIndicator S) ↔
      ContDiff ℝ 1 f ∧ S.Nonempty ∧ IsClosed S ∧
        (∃ cLb : ℝ, ∀ x ∈ S, cLb ≤ f x) ∧ LocallyLipschitz (gradient f) := by
  rw [isStandingAssumption_iff, isCompositeProblem_iff, isProperPotential_charIndicator_iff,
    VariationalAnalysis.lowerSemicontinuous_charIndicator_iff]
  constructor
  · rintro ⟨⟨hf, hSne, hScl⟩, ⟨cLb, hbdd⟩, _, hLip⟩
    refine ⟨hf, hSne, hScl, ⟨cLb, fun x hx ↦ ?_⟩, hLip⟩
    have hx_top : VariationalAnalysis.charIndicator S x ≠ ⊤ := by
      rwa [ne_eq, VariationalAnalysis.charIndicator_eq_top_iff, not_not]
    have hle := hbdd x hx_top
    rwa [compositeObj_apply, VariationalAnalysis.charIndicator_of_mem hx, add_zero,
      EReal.coe_le_coe_iff] at hle
  · rintro ⟨hf, hSne, hScl, ⟨cLb, hbdd⟩, hLip⟩
    refine ⟨⟨hf, hSne, hScl⟩, ⟨cLb, fun x hx ↦ ?_⟩, ⟨0, 0, fun x ↦ ?_⟩, hLip⟩
    · rw [ne_eq, VariationalAnalysis.charIndicator_eq_top_iff, not_not] at hx
      simpa [compositeObj_apply, VariationalAnalysis.charIndicator_of_mem hx] using
        EReal.coe_le_coe_iff.2 (hbdd x hx)
    · simpa using VariationalAnalysis.charIndicator_nonneg S x

/-- Subsequential global convergence for the generalized nonmonotone projected gradient method:
for nonempty closed `S` with `f` `C¹`, locally Lipschitz gradient, and `f` bounded below on `S`,
any cluster point `xStar` of a trace for `(f, δ_S)` is M-stationary for `f + δ_S` and satisfies
`(f + δ_S)(x^k) → (f + δ_S)(x^*)` and `R_k ↓ (f + δ_S)(x^*)`. -/
theorem generalizedProjGrad_globConv [FiniteDimensional ℝ X]
    {f : X → ℝ} {S : Set X} {prm : ProxGradParams X} {tr : ProxGradTrace X}
    (hf : ContDiff ℝ 1 f) (hSne : S.Nonempty) (hScl : IsClosed S)
    (hbdd : ∃ cLb : ℝ, ∀ x ∈ S, cLb ≤ f x) (hLip : LocallyLipschitz (gradient f))
    (hprm : IsNonmonotoneProxGradParams (VariationalAnalysis.charIndicator S) prm)
    (htr : IsNonmonotoneProxGradSeq f (VariationalAnalysis.charIndicator S) prm tr)
    {xStar : X} (hxStar : MapClusterPt xStar atTop tr.x) :
    IsMStationary (compositeObj f (VariationalAnalysis.charIndicator S)) xStar ∧
      Tendsto (fun k ↦ (compositeObj f (VariationalAnalysis.charIndicator S) (tr.x k)).toReal)
        atTop (𝓝 (compositeObj f (VariationalAnalysis.charIndicator S) xStar).toReal) ∧
      Antitone tr.rVal ∧
      Tendsto tr.rVal atTop
        (𝓝 (compositeObj f (VariationalAnalysis.charIndicator S) xStar).toReal) :=
  globConv (isStandingAssumption_charIndicator_iff.2 ⟨hf, hSne, hScl, hbdd, hLip⟩) hprm htr hxStar

/-- Full-sequence convergence for the generalized nonmonotone projected gradient method: adding
`HasKLPropertyAt` of the composite objective `ψ = f + δ_S` at a cluster point `xStar` yields
convergence of the entire sequence `{x^k}` to `xStar`. -/
theorem generalizedProjGrad_convergence [FiniteDimensional ℝ X]
    {f : X → ℝ} {S : Set X} {prm : ProxGradParams X} {tr : ProxGradTrace X}
    (hf : ContDiff ℝ 1 f) (hSne : S.Nonempty) (hScl : IsClosed S)
    (hbdd : ∃ cLb : ℝ, ∀ x ∈ S, cLb ≤ f x) (hLip : LocallyLipschitz (gradient f))
    (hprm : IsNonmonotoneProxGradParams (VariationalAnalysis.charIndicator S) prm)
    (htr : IsNonmonotoneProxGradSeq f (VariationalAnalysis.charIndicator S) prm tr)
    {xStar : X} (hxStar : MapClusterPt xStar atTop tr.x)
    (hkl : HasKLPropertyAt (compositeObj f (VariationalAnalysis.charIndicator S)) xStar) :
    Tendsto tr.x atTop (𝓝 xStar) :=
  convergence_of_hasKLPropertyAt
    (isStandingAssumption_charIndicator_iff.2 ⟨hf, hSne, hScl, hbdd, hLip⟩) hprm htr hxStar hkl

/-- Convergence rates for the generalized nonmonotone projected gradient method: under
`IsStandingAssumption` for `(f, δ_S)` and a power-law KL desingularizer `t ↦ c * t ^ κ` for
`ψ = f + δ_S` at `xStar`, `{x^k}` converges to `xStar` with Q/R-linear (`1 / 2 ≤ κ`) or
polynomial (`κ < 1 / 2`) rates. -/
theorem generalizedProjGrad_convergenceRate [FiniteDimensional ℝ X]
    {f : X → ℝ} {S : Set X} {prm : ProxGradParams X} {tr : ProxGradTrace X}
    (hf : ContDiff ℝ 1 f) (hSne : S.Nonempty) (hScl : IsClosed S)
    (hbdd : ∃ cLb : ℝ, ∀ x ∈ S, cLb ≤ f x) (hLip : LocallyLipschitz (gradient f))
    (hprm : IsNonmonotoneProxGradParams (VariationalAnalysis.charIndicator S) prm)
    (htr : IsNonmonotoneProxGradSeq f (VariationalAnalysis.charIndicator S) prm tr)
    {xStar : X} (hxStar : MapClusterPt xStar atTop tr.x) {η c κ : ℝ}
    (hc : 0 < c) (hκ : κ ∈ Set.Ioo (0 : ℝ) 1)
    (hkl : HasKLDesingularizerAt (compositeObj f (VariationalAnalysis.charIndicator S))
      xStar η (fun t ↦ c * t ^ κ)) :
    Tendsto tr.x atTop (𝓝 xStar) ∧
      (1 / 2 ≤ κ →
        (∃ r, Optimization.ConvergesQLinearlyTo tr.rVal
          (compositeObj f (VariationalAnalysis.charIndicator S) xStar).toReal r) ∧
          Optimization.ConvergesRLinearlyTo tr.x xStar ∧ IsRootTestRLin tr.x xStar) ∧
      (κ < 1 / 2 →
        ∃ η₁ > (0 : ℝ), ∃ η₂ > (0 : ℝ), ∀ᶠ k in atTop,
          tr.rVal k - (compositeObj f (VariationalAnalysis.charIndicator S) xStar).toReal ≤
            η₁ * (k : ℝ) ^ (-(1 / (1 - 2 * κ))) ∧
            ‖tr.x k - xStar‖ ≤ η₂ * (k : ℝ) ^ (-(κ / (1 - 2 * κ)))) :=
  convergenceRate (isStandingAssumption_charIndicator_iff.2 ⟨hf, hSne, hScl, hbdd, hLip⟩)
    hprm htr hxStar hc hκ hkl

end GeneralizedProjectedGradient

/-! ### Counterexamples for Unguarded Projected Gradient Claims -/

section ErratumThreeCounterexamples

private lemma hasKLPropertyAt_id_real (xStar : ℝ) :
    HasKLPropertyAt (fun y : ℝ ↦ ((id : ℝ → ℝ) y : EReal)) xStar := by
  have hsub_1 : ∀ y : ℝ, (1 : ℝ) ∈ VariationalAnalysis.innerLimitingSubdiff
      (fun z : ℝ ↦ ((id : ℝ → ℝ) z : EReal)) y := fun y ↦ by
    rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff,
      VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt
        (contDiffAt_id : ContDiffAt ℝ 1 (id : ℝ → ℝ) y), Set.mem_singleton_iff]
    ext; simp
  refine ⟨1, fun t ↦ 2 * t ^ (1 / 2 : ℝ), ⟨1, hsub_1 xStar⟩,
    isKLDesingularizer_mul_rpow zero_lt_one (by norm_num) ⟨by norm_num, by norm_num⟩,
    Set.univ, isOpen_univ, Set.mem_univ xStar, fun y _ h1 h2 v hv ↦ ?_⟩
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff,
    VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt
      (contDiffAt_id : ContDiffAt ℝ 1 (id : ℝ → ℝ) y), Set.mem_singleton_iff] at hv
  have hv_eq : v = 1 := by
    have h := congrArg (fun ξ : ℝ →L[ℝ] ℝ ↦ ξ 1) hv
    simpa using h
  rw [hv_eq, norm_one, mul_one]
  rw [EReal.coe_lt_coe_iff] at h1
  have h2' : y < xStar + 1 := by
    rw [← EReal.coe_add, EReal.coe_lt_coe_iff] at h2
    exact h2
  simp only [id_eq, EReal.toReal_coe]
  have hgap_pos : 0 < y - xStar := sub_pos.2 h1
  have hgap_lt1 : y - xStar < 1 := sub_lt_iff_lt_add'.2 h2'
  rw [((Real.hasDerivAt_rpow_const (Or.inl hgap_pos.ne')).const_mul 2).deriv,
    ← mul_assoc, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, Real.rpow_neg hgap_pos.le,
    show (2 : ℝ) * (1 / 2) = 1 by ring, one_mul]
  have hsqrt_le1 : (y - xStar) ^ (1 / 2 : ℝ) ≤ 1 := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hgap_lt1.le
  exact (one_le_inv₀ (Real.rpow_pos_of_pos hgap_pos _)).2 hsqrt_le1

/-- Counterexample showing necessity of lower boundedness of `f` on `S` for the generalized
projected gradient method: `(f = id, S = Set.univ)` has `S` nonempty and closed, `f` `C¹` with
globally Lipschitz gradient and KL property everywhere, and `0 < prm.eps` (`prm.eps = 1 / 2`), yet
generates the divergent trace `x^k = -k` (`R_k = -k → -∞`, no convergent subsequence). -/
theorem not_genProjGrad_bounded_below_of_locallyLipschitz_and_kl :
    ∃ (f : ℝ → ℝ) (S : Set ℝ) (prm : ProxGradParams ℝ) (tr : ProxGradTrace ℝ),
      ContDiff ℝ 1 f ∧ S.Nonempty ∧ IsClosed S ∧ LocallyLipschitz (gradient f) ∧
        (∀ xStar : ℝ, HasKLPropertyAt (fun y : ℝ ↦ (f y : EReal)) xStar) ∧
        0 < prm.eps ∧
        IsNonmonotoneProxGradParams (VariationalAnalysis.charIndicator S) prm ∧
        IsNonmonotoneProxGradSeq f (VariationalAnalysis.charIndicator S) prm tr ∧
        ¬ (∃ cLb : ℝ, ∀ x ∈ S, cLb ≤ f x) ∧
        Tendsto tr.rVal atTop atBot ∧ ¬ (∃ xStar : ℝ, MapClusterPt xStar atTop tr.x) := by
  let f : ℝ → ℝ := id
  let S : Set ℝ := Set.univ
  let prm : ProxGradParams ℝ :=
    { eps := 1 / 2, gammaMin := 1, gammaMax := 1, alphaMin := 1 / 2, alphaMax := 1 / 2,
      betaMin := 1 / 2, betaMax := 1 / 2, pMin := 1, x0 := 0 }
  let tr : ProxGradTrace ℝ :=
    { x := fun k ↦ -(k : ℝ)
      rVal := fun k ↦ -(k : ℝ)
      gamma := fun _ ↦ 1
      gammaInit := fun _ ↦ 1
      alpha := fun _ ↦ 1 / 2
      p := fun _ ↦ 1
      backtrackCount := fun _ ↦ 0
      gammaTrial := fun _ _ ↦ 1
      xTrial := fun k _ ↦ -((k + 1 : ℕ) : ℝ)
      alphaTrial := fun _ _ ↦ 1 / 2
      betaTrial := fun _ _ ↦ 1 / 2 }
  have hgrad : ∀ y : ℝ, gradient f y = 1 := fun y ↦ by
    rw [gradient_eq_deriv']
    simp [f]
  have hLip : LocallyLipschitz (gradient f) := by
    have hfun : gradient f = fun _ ↦ (1 : ℝ) := funext hgrad
    rw [hfun]
    exact (LipschitzWith.const 1).locallyLipschitz
  have hprm : IsNonmonotoneProxGradParams (VariationalAnalysis.charIndicator S) prm := by
    refine ⟨by norm_num, zero_lt_one, le_rfl, by norm_num, le_rfl, by norm_num, by norm_num,
      le_rfl, by norm_num, zero_lt_one, le_rfl, ?_⟩
    simp [S, prm]
  have htr : IsNonmonotoneProxGradSeq f (VariationalAnalysis.charIndicator S) prm tr := by
    refine ⟨by simp [tr, prm], ?_, fun k ↦ ?_⟩
    · simp [tr, prm, f, S]
    · refine ⟨⟨le_rfl, le_rfl⟩, rfl, fun t ht ↦ ?_, fun t ht ↦ by dsimp [tr] at ht; omega, ?_,
        rfl, rfl, rfl, ⟨le_rfl, le_rfl⟩, ?_⟩
      · have hmem : -((k + 1 : ℕ) : ℝ) ∈ VariationalAnalysis.highOrderProxOp
            (VariationalAnalysis.charIndicator S) 2 1
            (-(k : ℝ) - (1 : ℝ) • gradient f (-(k : ℝ))) := by
          rw [mem_highOrderProxOp_charIndicator_iff_mem_nearestPts zero_lt_one, hgrad, one_smul]
          push_cast
          rw [show -(k : ℝ) - 1 = -((k : ℝ) + 1) by ring]
          exact VariationalAnalysis.self_mem_nearestPts (Set.mem_univ _)
        refine ⟨hmem, ?_, ⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩
        rw [hgrad, hgrad, sub_add_cancel]
        simp [tr, prm]
        norm_num
      · simp only [tr, compositeObj_apply, f, S,
          VariationalAnalysis.charIndicator_of_mem (Set.mem_univ _), add_zero, id_eq, Nat.cast_add,
          Nat.cast_one, Real.norm_eq_abs]
        rw [EReal.coe_le_coe_iff]
        norm_num
        linarith
      · simp only [tr, f, S, VariationalAnalysis.charIndicator_of_mem (Set.mem_univ _),
          EReal.toReal_zero, add_zero, id_eq, Nat.cast_add, Nat.cast_one]
        ring
  refine ⟨f, S, prm, tr, contDiff_id, Set.univ_nonempty, isClosed_univ, hLip,
    hasKLPropertyAt_id_real, by norm_num, hprm, htr, ?_, ?_, ?_⟩
  · rintro ⟨cLb, hc⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (-cLb)
    have h1 := hc (-(n : ℝ)) (Set.mem_univ _)
    simp only [f, id_eq] at h1
    linarith
  · exact tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  · rintro ⟨xStar, hxStar⟩
    have hfreq : ∃ᶠ k in atTop, tr.x k ∈ Metric.closedBall xStar 1 :=
      hxStar.frequently (Metric.closedBall_mem_nhds xStar zero_lt_one)
    obtain ⟨n, hn⟩ := exists_nat_gt (-xStar + 1)
    obtain ⟨k, hk_mem, hk_ge⟩ := (hfreq.and_eventually (eventually_ge_atTop n)).exists
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hk_mem
    have h1 : (n : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 hk_ge
    dsimp [tr] at hk_mem
    linarith

private lemma isClosed_zero_union_inv_succ :
    IsClosed ({(0 : ℝ)} ∪ Set.range (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹)) := by
  let S : Set ℝ := {(0 : ℝ)} ∪ Set.range (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹)
  rw [← isSeqClosed_iff_isClosed]
  intro u y hu hlim
  by_cases hy : y = 0
  · rw [hy]; exact Or.inl rfl
  · have hy_abs : 0 < |y| / 2 := half_pos (abs_pos.2 hy)
    have hev_nz : ∀ᶠ k in atTop, |y| / 2 < |u k| := by
      have h1 : Tendsto (fun k ↦ |u k|) atTop (𝓝 |y|) := hlim.abs
      exact h1.eventually (Ioi_mem_nhds (by linarith))
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev_nz
    obtain ⟨M, hM⟩ := exists_nat_gt (2 / |y|)
    have hsub_fin : ∀ k ≥ N,
        u k ∈ Set.image (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) (Finset.range M) := by
      intro k hk
      have hgt := hN k hk
      have huk_nz : u k ≠ 0 := by intro h0; rw [h0, abs_zero] at hgt; linarith
      rcases hu k with h0 | ⟨n, hn⟩
      · exact False.elim (huk_nz h0)
      · refine ⟨n, Finset.mem_range.2 ?_, hn⟩
        have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [← hn, abs_of_pos (inv_pos.2 hn_pos)] at hgt
        have hinv : (n : ℝ) + 1 < (|y| / 2)⁻¹ := (lt_inv_comm₀ hy_abs hn_pos).1 hgt
        have hlt_M : (n : ℝ) < (M : ℝ) := by
          have : (|y| / 2)⁻¹ = 2 / |y| := by ring
          linarith
        exact_mod_cast hlt_M
    let F : Set ℝ := ↑(Finset.image (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) (Finset.range M))
    have hF_closed : IsClosed F := Finset.finite_toSet _ |>.isClosed
    have hyF : y ∈ F := hF_closed.mem_of_tendsto hlim
      (eventually_atTop.2 ⟨N, fun k hk ↦ by simpa [F] using hsub_fin k hk⟩)
    simp only [F, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hyF
    rcases hyF with ⟨n, _, rfl⟩
    exact Or.inr ⟨n, rfl⟩

/-- Counterexample showing that `HasKLPropertyAt` for the smooth objective `f` does not pass to
the composite objective `f + δ_S`: even when `IsStandingAssumption f (charIndicator S)` holds and
`f` satisfies the KL property everywhere (`∀ z, HasKLPropertyAt (fun y ↦ (f y : EReal)) z`),
`ψ = f + δ_S` can fail `HasKLPropertyAt` at an M-stationary cluster point `xStar ∈ S` (witnessed by
`f = id`, `S = {0} ∪ {1 / (n + 1) | n : ℕ}`, and `xStar = 0`, where `0 ∈ ∂ψ(x_n)` at every
isolated point `x_n = 1 / (n + 1)`). -/
theorem not_hasKLPropertyAt_compositeObj_of_hasKLPropertyAt_smooth :
    ∃ (f : ℝ → ℝ) (S : Set ℝ) (xStar : ℝ),
      IsStandingAssumption f (VariationalAnalysis.charIndicator S) ∧
        (∀ z : ℝ, HasKLPropertyAt (fun y : ℝ ↦ (f y : EReal)) z) ∧
        xStar ∈ S ∧ IsMStationary (compositeObj f (VariationalAnalysis.charIndicator S)) xStar ∧
        ¬ HasKLPropertyAt (compositeObj f (VariationalAnalysis.charIndicator S)) xStar := by
  let f : ℝ → ℝ := id
  let S : Set ℝ := {(0 : ℝ)} ∪ Set.range (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹)
  have hS_ne : S.Nonempty := ⟨0, Or.inl rfl⟩
  have hS_cl : IsClosed S := isClosed_zero_union_inv_succ
  have hS_nn : ∀ x ∈ S, (0 : ℝ) ≤ x := by
    rintro x (rfl | ⟨n, rfl⟩)
    · exact le_rfl
    · positivity
  have hLip : LocallyLipschitz (gradient f) := by
    have hfun : gradient f = fun _ ↦ (1 : ℝ) := funext fun y ↦ by
      rw [gradient_eq_deriv']; simp [f]
    rw [hfun]
    exact (LipschitzWith.const 1).locallyLipschitz
  have hsa : IsStandingAssumption f (VariationalAnalysis.charIndicator S) :=
    isStandingAssumption_charIndicator_iff.2 ⟨contDiff_id, hS_ne, hS_cl, ⟨0, hS_nn⟩, hLip⟩
  have h0S : (0 : ℝ) ∈ S := Or.inl rfl
  have hmin0 : IsLocalMin (compositeObj f (VariationalAnalysis.charIndicator S)) 0 := by
    refine Filter.Eventually.of_forall fun y ↦ ?_
    rw [compositeObj_apply, VariationalAnalysis.charIndicator_of_mem h0S, add_zero]
    by_cases hy : y ∈ S
    · rw [compositeObj_apply, VariationalAnalysis.charIndicator_of_mem hy, add_zero,
        EReal.coe_le_coe_iff]
      exact hS_nn y hy
    · rw [compositeObj_apply, VariationalAnalysis.charIndicator_of_notMem hy,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  have h0top : VariationalAnalysis.charIndicator S 0 ≠ ⊤ := by
    rw [VariationalAnalysis.charIndicator_of_mem h0S]
    exact EReal.zero_ne_top
  have hmstat0 : IsMStationary (compositeObj f (VariationalAnalysis.charIndicator S)) 0 :=
    isMStationary_of_isLocalMin (hsa.compositeObj_ne_bot 0) (compositeObj_ne_top_iff.2 h0top) hmin0
  have hnot_kl : ¬ HasKLPropertyAt (compositeObj f (VariationalAnalysis.charIndicator S)) 0 := by
    rintro ⟨η, χ, _, hdes, U, hU_open, h0U, hkl⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 hU_open 0 h0U
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / min η r)
    let x : ℝ := ((n : ℝ) + 1)⁻¹
    have hmin_pos : 0 < min η r := lt_min hdes.eta_pos hr_pos
    have hx_pos : 0 < x := by dsimp [x]; positivity
    have hx_lt_min : x < min η r := by
      have h1 : (min η r)⁻¹ < (n : ℝ) + 1 := by
        rw [← one_div]
        exact lt_trans hn (by linarith)
      dsimp [x]
      exact (inv_lt_comm₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1) hmin_pos).2 h1
    have hxU : x ∈ U := hr_sub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx_pos]
      exact hx_lt_min.trans_le (min_le_right _ _))
    have hxS : x ∈ S := Or.inr ⟨n, rfl⟩
    let δ : ℝ := ((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      exact sub_pos.2 (inv_strictAnti₀ (by positivity) (by linarith))
    have hisol : ∀ y, y ≠ x → ‖y - x‖ < δ → y ∉ S := by
      intro y hyx hy_dist hyS
      rw [Real.norm_eq_abs] at hy_dist
      rcases hyS with rfl | ⟨m, rfl⟩
      · rw [zero_sub, abs_neg, abs_of_pos hx_pos] at hy_dist
        have : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
        dsimp [δ] at hy_dist; linarith
      · rcases Nat.lt_trichotomy m n with hlt | rfl | hgt
        · have hm_le : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
          have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.zero_lt_of_lt hlt)
          have hxm_ge : (n : ℝ)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ :=
            inv_anti₀ hm_pos hm_le
          have hgap : δ < ((m : ℝ) + 1)⁻¹ - x := by
            have hstep1 : ((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹ < (n : ℝ)⁻¹ - ((n : ℝ) + 1)⁻¹ := by
              rw [inv_sub_inv (by positivity) (by positivity),
                inv_sub_inv hn_pos.ne' (by positivity)]
              have hnum : ((n : ℝ) + 2) - ((n : ℝ) + 1) = 1 := by ring
              have hnum2 : ((n : ℝ) + 1) - (n : ℝ) = 1 := by ring
              rw [hnum, hnum2, one_div, one_div]
              exact inv_strictAnti₀ (by positivity) (by nlinarith)
            dsimp [δ, x] at hstep1 ⊢
            linarith
          have hpos_diff : 0 < ((m : ℝ) + 1)⁻¹ - x := by linarith
          rw [abs_of_pos hpos_diff] at hy_dist
          linarith
        · exact hyx rfl
        · have hm_ge : (n : ℝ) + 2 ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : n + 2 ≤ m + 1)
          have hxm_le : ((m : ℝ) + 1)⁻¹ ≤ ((n : ℝ) + 2)⁻¹ :=
            inv_anti₀ (by positivity) hm_ge
          have hdiff_neg : ((m : ℝ) + 1)⁻¹ - x < 0 := by
            have : ((n : ℝ) + 2)⁻¹ < x := by
              dsimp [x]; exact inv_strictAnti₀ (by positivity) (by linarith)
            linarith
          rw [abs_of_neg hdiff_neg] at hy_dist
          dsimp [δ] at hy_dist
          linarith
    have h0_mem : (0 : ℝ) ∈ VariationalAnalysis.innerLimitingSubdiff
        (compositeObj f (VariationalAnalysis.charIndicator S)) x := by
      refine VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff _ x ?_
      rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
      have htop_x : VariationalAnalysis.charIndicator S x ≠ ⊤ := by
        rw [VariationalAnalysis.charIndicator_of_mem hxS]; exact EReal.zero_ne_top
      refine ⟨hsa.compositeObj_ne_bot x, compositeObj_ne_top_iff.2 htop_x,
        fun ε hε ↦ ⟨δ, hδ_pos, fun y hy_dist ↦ ?_⟩⟩
      by_cases hyx : y = x
      · subst hyx
        simp [compositeObj_apply, VariationalAnalysis.charIndicator_of_mem hxS, f]
      · have hy_not : y ∉ S := hisol y hyx hy_dist
        have htop_y : VariationalAnalysis.charIndicator S y = ⊤ :=
          VariationalAnalysis.charIndicator_eq_top_iff.2 hy_not
        rw [compositeObj_apply, compositeObj_apply, htop_y,
          EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
        exact le_top
    have hlt1 : compositeObj f (VariationalAnalysis.charIndicator S) 0 <
        compositeObj f (VariationalAnalysis.charIndicator S) x := by
      rw [compositeObj_apply, VariationalAnalysis.charIndicator_of_mem h0S, add_zero,
        compositeObj_apply, VariationalAnalysis.charIndicator_of_mem hxS, add_zero,
        EReal.coe_lt_coe_iff]
      exact hx_pos
    have hlt2 : compositeObj f (VariationalAnalysis.charIndicator S) x <
        compositeObj f (VariationalAnalysis.charIndicator S) 0 + (η : EReal) := by
      have hx_lt_η : x < η := hx_lt_min.trans_le (min_le_left _ _)
      rw [compositeObj_apply, compositeObj_apply, VariationalAnalysis.charIndicator_of_mem h0S,
        VariationalAnalysis.charIndicator_of_mem hxS, add_zero, add_zero, ← EReal.coe_add,
        EReal.coe_lt_coe_iff]
      simpa [f] using hx_lt_η
    have hineq := hkl x hxU hlt1 hlt2 0 h0_mem
    simp at hineq
    norm_num at hineq
  exact ⟨f, S, 0, hsa, hasKLPropertyAt_id_real, h0S, hmstat0, hnot_kl⟩

end ErratumThreeCounterexamples

end Papers.arxiv_2411_12376
