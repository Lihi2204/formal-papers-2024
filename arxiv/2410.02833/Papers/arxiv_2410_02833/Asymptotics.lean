module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Daunas, Iñaki Esnaola, Samir M.
   Perlaza, H. Vincent Poor, "Asymmetry of the Relative Entropy in the Regularization of
   Empirical Risk Minimization", arXiv:2410.02833, https://arxiv.org/abs/2410.02833. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_02833.Normalization

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Properties and Asymptotics of the Type-II ERM-RER Solution

This module formalizes Section V of Daunas, Esnaola, Perlaza, and Poor (2024), establishing
monotonicity, sharp upper and lower bounds, and asymptotic limits of the Type-II ERM-RER
Radon-Nikodym derivative and optimal posterior measure `MeasureTheory.type2Optimal`.

## Main declarations

* `Papers.arxiv_2410_02833.div_normFun_add_le_of_le`,
  `Papers.arxiv_2410_02833.div_normFun_add_eq_iff`,
  `Papers.arxiv_2410_02833.div_normFun_add_anti_of_le`,
  `Papers.arxiv_2410_02833.type2Density_le_of_le`,
  `Papers.arxiv_2410_02833.type2Density_eq_iff_of_le`,
  `Papers.arxiv_2410_02833.ae_prod_rnDeriv_type2Optimal_anti`: antitonicity of the Type-II
  Radon-Nikodym weight and `Q.prod Q`-a.e. antitonicity of `(type2Optimal Q L lam).rnDeriv Q`
  with respect to the empirical risk `L`.
* `Papers.arxiv_2410_02833.ae_rnDeriv_type2Optimal_pos`,
  `Papers.arxiv_2410_02833.ae_rnDeriv_type2Optimal_lt_top`,
  `Papers.arxiv_2410_02833.div_normFun_add_pos_of_lambdaStar_lt`,
  `Papers.arxiv_2410_02833.div_normFun_add_le_div_deltaStar`,
  `Papers.arxiv_2410_02833.div_normFun_add_eq_div_deltaStar_iff`,
  `Papers.arxiv_2410_02833.type2Density_pos_of_lambdaStar_lt`,
  `Papers.arxiv_2410_02833.type2Density_le_ofReal_div_deltaStar`,
  `Papers.arxiv_2410_02833.type2Density_eq_ofReal_div_deltaStar_iff`,
  `Papers.arxiv_2410_02833.ae_rnDeriv_type2Optimal_bounds`: positivity, finiteness, and sharp
  essential supremum attained on `minRiskLevelSet Q L` for `lambdaStar Q L < lam`.
* `Papers.arxiv_2410_02833.tendsto_div_normFun_add_atTop`,
  `Papers.arxiv_2410_02833.tendsto_type2Density_atTop`,
  `Papers.arxiv_2410_02833.ae_tendsto_rnDeriv_type2Optimal_atTop`: high-regularization convergence
  to `1` as `lam → +∞` without requiring `Integrable L Q`.
* `Papers.arxiv_2410_02833.tendsto_deltaStar_add_normFun_div_self_nhdsWithin_zero`: DCT limit of
  `(deltaStar Q L + normFun Q L lam) / lam` to `(Q (minRiskLevelSet Q L)).toReal` as `lam → 0⁺`
  when `lambdaStar Q L = 0`.
* `Papers.arxiv_2410_02833.tendsto_div_normFun_add_nhdsWithin_zero_of_measure_ne_zero`,
  `Papers.arxiv_2410_02833.tendsto_type2Density_nhdsWithin_zero_of_measure_ne_zero`,
  `Papers.arxiv_2410_02833.ae_tendsto_rnDeriv_type2Optimal_nhdsWithin_zero_of_measure_ne_zero`,
  `Papers.arxiv_2410_02833.tendsto_div_normFun_add_atTop_nhdsWithin_zero_of_mem`,
  `Papers.arxiv_2410_02833.tendsto_div_normFun_add_nhdsWithin_zero_of_notMem`,
  `Papers.arxiv_2410_02833.tendsto_type2Density_nhdsWithin_zero_of_measure_eq_zero`,
  `Papers.arxiv_2410_02833.ae_tendsto_rnDeriv_type2Optimal_nhdsWithin_zero_of_measure_eq_zero`,
  `Papers.arxiv_2410_02833.tendsto_div_normFun_add_nhdsWithin_lambdaStar`,
  `Papers.arxiv_2410_02833.tendsto_type2Density_nhdsWithin_lambdaStar`,
  `Papers.arxiv_2410_02833.ae_tendsto_rnDeriv_type2Optimal_nhdsWithin_lambdaStar`:
  low-regularization three-regime Radon-Nikodym asymptotics as `lam → (lambdaStar Q L)⁺`.
* `Papers.arxiv_2410_02833.type2Optimal_minRiskLevelSet_eq`,
  `Papers.arxiv_2410_02833.tendsto_type2Optimal_minRiskLevelSet_nhdsWithin_zero_of_measure_ne_zero`,
  `Papers.arxiv_2410_02833.type2Optimal_minRiskLevelSet_eq_zero_of_measure_eq_zero`,
  `Papers.arxiv_2410_02833.tendsto_type2Optimal_minRiskLevelSet_nhdsWithin_zero_of_measure_eq_zero`,
  `Papers.arxiv_2410_02833.tendsto_type2Optimal_minRiskLevelSet_nhdsWithin_lambdaStar`,
  `Papers.arxiv_2410_02833.tendsto_type2Optimal_sublevelRiskSet_nhdsWithin_zero`: closed-form mass
  of `minRiskLevelSet Q L`, repaired concentration limits, and unconditional Rashomon sublevel
  concentration.

## Source correspondence

* Lemma 5.1 (`\label{lemm_ERM_RER_Type2_ineq}`, `\label{Eq_lem_Type2ineqRNd}`):
  `Papers.arxiv_2410_02833.div_normFun_add_le_of_le`,
  `Papers.arxiv_2410_02833.div_normFun_add_eq_iff`,
  `Papers.arxiv_2410_02833.div_normFun_add_anti_of_le`,
  `Papers.arxiv_2410_02833.type2Density_le_of_le`,
  `Papers.arxiv_2410_02833.type2Density_eq_iff_of_le`,
  `Papers.arxiv_2410_02833.ae_prod_rnDeriv_type2Optimal_anti`.
* Lemma 5.2 (`\label{lemm_ERM_RER_Type2_RNdBounds}`):
  `Papers.arxiv_2410_02833.ae_rnDeriv_type2Optimal_pos`,
  `Papers.arxiv_2410_02833.ae_rnDeriv_type2Optimal_lt_top`,
  `Papers.arxiv_2410_02833.div_normFun_add_pos_of_lambdaStar_lt`,
  `Papers.arxiv_2410_02833.div_normFun_add_le_div_deltaStar`,
  `Papers.arxiv_2410_02833.div_normFun_add_eq_div_deltaStar_iff`,
  `Papers.arxiv_2410_02833.type2Density_pos_of_lambdaStar_lt`,
  `Papers.arxiv_2410_02833.type2Density_le_ofReal_div_deltaStar`,
  `Papers.arxiv_2410_02833.type2Density_eq_ofReal_div_deltaStar_iff`,
  `Papers.arxiv_2410_02833.ae_rnDeriv_type2Optimal_bounds`.
* Lemma 5.3 (`\label{lemm_T2AsymptLamb2Inf}`):
  `Papers.arxiv_2410_02833.tendsto_div_normFun_add_atTop`,
  `Papers.arxiv_2410_02833.tendsto_type2Density_atTop`,
  `Papers.arxiv_2410_02833.ae_tendsto_rnDeriv_type2Optimal_atTop`.
* Lemma 5.4 (`\label{lemm_T2AsymptLamb2Zero}`, `\label{EqLemm14_s1}`, `\label{EqLemm14_s2}`,
  `\label{EqLemm14_s3}`):
  `Papers.arxiv_2410_02833.tendsto_deltaStar_add_normFun_div_self_nhdsWithin_zero`,
  `Papers.arxiv_2410_02833.tendsto_div_normFun_add_nhdsWithin_zero_of_measure_ne_zero`,
  `Papers.arxiv_2410_02833.tendsto_type2Density_nhdsWithin_zero_of_measure_ne_zero`,
  `Papers.arxiv_2410_02833.ae_tendsto_rnDeriv_type2Optimal_nhdsWithin_zero_of_measure_ne_zero`,
  `Papers.arxiv_2410_02833.tendsto_div_normFun_add_atTop_nhdsWithin_zero_of_mem`,
  `Papers.arxiv_2410_02833.tendsto_div_normFun_add_nhdsWithin_zero_of_notMem`,
  `Papers.arxiv_2410_02833.tendsto_type2Density_nhdsWithin_zero_of_measure_eq_zero`,
  `Papers.arxiv_2410_02833.ae_tendsto_rnDeriv_type2Optimal_nhdsWithin_zero_of_measure_eq_zero`,
  `Papers.arxiv_2410_02833.tendsto_div_normFun_add_nhdsWithin_lambdaStar`,
  `Papers.arxiv_2410_02833.tendsto_type2Density_nhdsWithin_lambdaStar`,
  `Papers.arxiv_2410_02833.ae_tendsto_rnDeriv_type2Optimal_nhdsWithin_lambdaStar`.
* Lemma 5.5 (`\label{lemm_T2AsymptLamb2ZeroPggibs}`, `\label{EqLemm15Pis1}`,
  `\label{EqLemm15Pis0}`):
  `Papers.arxiv_2410_02833.type2Optimal_minRiskLevelSet_eq`,
  `Papers.arxiv_2410_02833.tendsto_type2Optimal_minRiskLevelSet_nhdsWithin_zero_of_measure_ne_zero`,
  `Papers.arxiv_2410_02833.type2Optimal_minRiskLevelSet_eq_zero_of_measure_eq_zero`,
  `Papers.arxiv_2410_02833.tendsto_type2Optimal_minRiskLevelSet_nhdsWithin_zero_of_measure_eq_zero`,
  `Papers.arxiv_2410_02833.tendsto_type2Optimal_minRiskLevelSet_nhdsWithin_lambdaStar`,
  `Papers.arxiv_2410_02833.tendsto_type2Optimal_sublevelRiskSet_nhdsWithin_zero`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Papers.arxiv_2410_02833

section RadonNikodymOrderAndBounds

variable {M : Type*} [MeasurableSpace M]

/-- Antitonicity of the real Type-II Radon-Nikodym weight `lam / (normFun Q L lam + L θ)` with
respect to empirical risk `L` for `lam ∈ type2LambdaSet Q L`. -/
theorem div_normFun_add_le_of_le {Q : Measure M} {L : M → ℝ} {lam : ℝ}
    (hlam : lam ∈ type2LambdaSet Q L) {θ₁ θ₂ : M}
    (hpos : 0 < normFun Q L lam + L θ₁) (hle : L θ₁ ≤ L θ₂) :
    lam / (normFun Q L lam + L θ₂) ≤ lam / (normFun Q L lam + L θ₁) := by
  have hlam_pos : 0 < lam := (isType2Param_normFun hlam).1
  exact div_le_div_of_nonneg_left hlam_pos.le hpos (by linarith)

/-- Equality characterization for the real Type-II Radon-Nikodym weight for
`lam ∈ type2LambdaSet Q L`. -/
theorem div_normFun_add_eq_iff {Q : Measure M} {L : M → ℝ} {lam : ℝ}
    (hlam : lam ∈ type2LambdaSet Q L) (θ₁ θ₂ : M) :
    lam / (normFun Q L lam + L θ₂) = lam / (normFun Q L lam + L θ₁) ↔ L θ₁ = L θ₂ := by
  have hlam_pos : 0 < lam := (isType2Param_normFun hlam).1
  constructor
  · intro heq
    have hinv : (normFun Q L lam + L θ₂)⁻¹ = (normFun Q L lam + L θ₁)⁻¹ := by
      simpa only [div_eq_mul_inv] using mul_left_cancel₀ hlam_pos.ne' heq
    have hadd : normFun Q L lam + L θ₂ = normFun Q L lam + L θ₁ := inv_injective hinv
    linarith
  · intro heq
    rw [heq]

/-- Antitonicity and equality characterization for the real Type-II Radon-Nikodym weight under
`0 < normFun Q L lam + L θ₁` and `L θ₁ ≤ L θ₂`. -/
theorem div_normFun_add_anti_of_le {Q : Measure M} {L : M → ℝ} {lam : ℝ}
    (hlam : lam ∈ type2LambdaSet Q L) {θ₁ θ₂ : M}
    (hpos : 0 < normFun Q L lam + L θ₁) (hle : L θ₁ ≤ L θ₂) :
    lam / (normFun Q L lam + L θ₂) ≤ lam / (normFun Q L lam + L θ₁) ∧
      (lam / (normFun Q L lam + L θ₂) = lam / (normFun Q L lam + L θ₁) ↔ L θ₁ = L θ₂) :=
  ⟨div_normFun_add_le_of_le hlam hpos hle, div_normFun_add_eq_iff hlam θ₁ θ₂⟩

/-- Antitonicity of `type2Density L lam (normFun Q L lam)` with respect to empirical risk `L`. -/
theorem type2Density_le_of_le {Q : Measure M} {L : M → ℝ} {lam : ℝ}
    (hlam : lam ∈ type2LambdaSet Q L) {θ₁ θ₂ : M}
    (hpos : 0 < normFun Q L lam + L θ₁) (hle : L θ₁ ≤ L θ₂) :
    type2Density L lam (normFun Q L lam) θ₂ ≤ type2Density L lam (normFun Q L lam) θ₁ := by
  rw [type2Density_def, type2Density_def]
  exact ENNReal.ofReal_le_ofReal (div_normFun_add_le_of_le hlam hpos hle)

/-- Equality characterization for `type2Density L lam (normFun Q L lam)` under `L θ₁ ≤ L θ₂` and
`0 < normFun Q L lam + L θ₁`. -/
theorem type2Density_eq_iff_of_le {Q : Measure M} {L : M → ℝ} {lam : ℝ}
    (hlam : lam ∈ type2LambdaSet Q L) {θ₁ θ₂ : M}
    (hpos : 0 < normFun Q L lam + L θ₁) (hle : L θ₁ ≤ L θ₂) :
    type2Density L lam (normFun Q L lam) θ₂ = type2Density L lam (normFun Q L lam) θ₁ ↔
      L θ₁ = L θ₂ := by
  have hlam_pos : 0 < lam := (isType2Param_normFun hlam).1
  have hpos₂ : 0 < normFun Q L lam + L θ₂ := by linarith
  rw [type2Density_def, type2Density_def,
    ENNReal.ofReal_eq_ofReal_iff (div_nonneg hlam_pos.le hpos₂.le) (div_nonneg hlam_pos.le hpos.le)]
  exact div_normFun_add_eq_iff hlam θ₁ θ₂

/-- `Q.prod Q`-almost-everywhere antitonicity of the Radon-Nikodym derivative
`(type2Optimal Q L lam).rnDeriv Q` with respect to empirical risk `L`. -/
theorem ae_prod_rnDeriv_type2Optimal_anti {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    {lam : ℝ} (hlam : lam ∈ type2LambdaSet Q L) :
    ∀ᵐ p ∂(Q.prod Q), L p.1 ≤ L p.2 →
      (type2Optimal Q L lam).rnDeriv Q p.2 ≤ (type2Optimal Q L lam).rnDeriv Q p.1 ∧
        ((type2Optimal Q L lam).rnDeriv Q p.2 = (type2Optimal Q L lam).rnDeriv Q p.1 ↔
          L p.1 = L p.2) := by
  have hparam := isType2Param_normFun hlam
  have hrn : (type2Optimal Q L lam).rnDeriv Q =ᵐ[Q] type2Density L lam (normFun Q L lam) :=
    rnDeriv_type2Optimal hparam.2.1 lam
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hparam.2.2.1,
    Measure.quasiMeasurePreserving_fst.ae hrn,
    Measure.quasiMeasurePreserving_snd.ae hrn] with p hpos₁ hrn₁ hrn₂ hle
  rw [hrn₁, hrn₂]
  exact ⟨type2Density_le_of_le hlam hpos₁ hle, type2Density_eq_iff_of_le hlam hpos₁ hle⟩

/-- `Q`-almost-everywhere strict positivity of `(type2Optimal Q L lam).rnDeriv Q` for every
`lam ∈ type2LambdaSet Q L`. -/
theorem ae_rnDeriv_type2Optimal_pos {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    {lam : ℝ} (hlam : lam ∈ type2LambdaSet Q L) :
    ∀ᵐ θ ∂Q, 0 < (type2Optimal Q L lam).rnDeriv Q θ := by
  have hparam := isType2Param_normFun hlam
  filter_upwards [rnDeriv_type2Optimal hparam.2.1 lam, hparam.2.2.1] with θ hrn hpos
  rw [hrn, type2Density_def, ENNReal.ofReal_pos]
  exact div_pos hparam.1 hpos

/-- `Q`-almost-everywhere finiteness of `(type2Optimal Q L lam).rnDeriv Q` for every
`lam ∈ type2LambdaSet Q L`. -/
theorem ae_rnDeriv_type2Optimal_lt_top {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    {lam : ℝ} (hlam : lam ∈ type2LambdaSet Q L) :
    ∀ᵐ θ ∂Q, (type2Optimal Q L lam).rnDeriv Q θ < ⊤ := by
  have hparam := isType2Param_normFun hlam
  filter_upwards [rnDeriv_type2Optimal hparam.2.1 lam] with θ hrn
  rw [hrn, type2Density_def]
  exact ENNReal.ofReal_lt_top

/-- Strict positivity of the real Type-II weight at `θ` when `lambdaStar Q L < lam` and
`deltaStar Q L ≤ L θ`. -/
theorem div_normFun_add_pos_of_lambdaStar_lt {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) {lam : ℝ}
    (hlam : lambdaStar Q L < lam) {θ : M} (hθ : deltaStar Q L ≤ L θ) :
    0 < lam / (normFun Q L lam + L θ) := by
  have hlam_pos : 0 < lam := (lambdaStar_nonneg Q L).trans_lt hlam
  have hden_pos : 0 < normFun Q L lam + L θ := by
    linarith [deltaStar_add_normFun_pos_of_lambdaStar_lt hLm hL0 hlam]
  exact div_pos hlam_pos hden_pos

/-- Upper bound `lam / (deltaStar Q L + normFun Q L lam)` on the real Type-II weight when
`lambdaStar Q L < lam` and `deltaStar Q L ≤ L θ`. -/
theorem div_normFun_add_le_div_deltaStar {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) {lam : ℝ}
    (hlam : lambdaStar Q L < lam) {θ : M} (hθ : deltaStar Q L ≤ L θ) :
    lam / (normFun Q L lam + L θ) ≤ lam / (deltaStar Q L + normFun Q L lam) := by
  have hlam_pos : 0 < lam := (lambdaStar_nonneg Q L).trans_lt hlam
  have hbd_pos : 0 < deltaStar Q L + normFun Q L lam :=
    deltaStar_add_normFun_pos_of_lambdaStar_lt hLm hL0 hlam
  exact div_le_div_of_nonneg_left hlam_pos.le hbd_pos (by linarith)

/-- Equality characterization for the upper bound on the real Type-II weight when
`lambdaStar Q L < lam`. -/
theorem div_normFun_add_eq_div_deltaStar_iff {Q : Measure M} {L : M → ℝ} {lam : ℝ}
    (hlam : lambdaStar Q L < lam) (θ : M) :
    lam / (normFun Q L lam + L θ) = lam / (deltaStar Q L + normFun Q L lam) ↔
      θ ∈ minRiskLevelSet Q L := by
  have hlam_pos : 0 < lam := (lambdaStar_nonneg Q L).trans_lt hlam
  rw [mem_minRiskLevelSet_iff]
  constructor
  · intro heq
    have hinv : (normFun Q L lam + L θ)⁻¹ = (deltaStar Q L + normFun Q L lam)⁻¹ := by
      simpa only [div_eq_mul_inv] using mul_left_cancel₀ hlam_pos.ne' heq
    have hadd : normFun Q L lam + L θ = deltaStar Q L + normFun Q L lam := inv_injective hinv
    linarith
  · intro heq
    rw [heq, add_comm]

/-- Strict positivity of `type2Density L lam (normFun Q L lam) θ` when `lambdaStar Q L < lam`
and `deltaStar Q L ≤ L θ`. -/
theorem type2Density_pos_of_lambdaStar_lt {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) {lam : ℝ}
    (hlam : lambdaStar Q L < lam) {θ : M} (hθ : deltaStar Q L ≤ L θ) :
    0 < type2Density L lam (normFun Q L lam) θ := by
  rw [type2Density_def, ENNReal.ofReal_pos]
  exact div_normFun_add_pos_of_lambdaStar_lt hLm hL0 hlam hθ

/-- Upper bound `ENNReal.ofReal (lam / (deltaStar Q L + normFun Q L lam))` on
`type2Density L lam (normFun Q L lam) θ` when `lambdaStar Q L < lam` and `deltaStar Q L ≤ L θ`. -/
theorem type2Density_le_ofReal_div_deltaStar {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) {lam : ℝ}
    (hlam : lambdaStar Q L < lam) {θ : M} (hθ : deltaStar Q L ≤ L θ) :
    type2Density L lam (normFun Q L lam) θ ≤
      ENNReal.ofReal (lam / (deltaStar Q L + normFun Q L lam)) := by
  rw [type2Density_def]
  exact ENNReal.ofReal_le_ofReal (div_normFun_add_le_div_deltaStar hLm hL0 hlam hθ)

/-- Equality characterization for the `type2Density` upper bound when `lambdaStar Q L < lam` and
`deltaStar Q L ≤ L θ`. -/
theorem type2Density_eq_ofReal_div_deltaStar_iff {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) {lam : ℝ}
    (hlam : lambdaStar Q L < lam) {θ : M} (hθ : deltaStar Q L ≤ L θ) :
    type2Density L lam (normFun Q L lam) θ =
        ENNReal.ofReal (lam / (deltaStar Q L + normFun Q L lam)) ↔
      θ ∈ minRiskLevelSet Q L := by
  have h1 : 0 ≤ lam / (normFun Q L lam + L θ) :=
    (div_normFun_add_pos_of_lambdaStar_lt hLm hL0 hlam hθ).le
  have h2 : 0 ≤ lam / (deltaStar Q L + normFun Q L lam) :=
    div_nonneg ((lambdaStar_nonneg Q L).trans_lt hlam).le
      (deltaStar_add_normFun_pos_of_lambdaStar_lt hLm hL0 hlam).le
  rw [type2Density_def, ENNReal.ofReal_eq_ofReal_iff h1 h2]
  exact div_normFun_add_eq_div_deltaStar_iff hlam θ

/-- `Q`-almost-everywhere two-sided bounds and maximum characterization on
`(type2Optimal Q L lam).rnDeriv Q` when `lambdaStar Q L < lam`. -/
theorem ae_rnDeriv_type2Optimal_bounds {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) {lam : ℝ} (hlam : lambdaStar Q L < lam) :
    ∀ᵐ θ ∂Q,
      0 < (type2Optimal Q L lam).rnDeriv Q θ ∧
      (type2Optimal Q L lam).rnDeriv Q θ ≤
        ENNReal.ofReal (lam / (deltaStar Q L + normFun Q L lam)) ∧
      ((type2Optimal Q L lam).rnDeriv Q θ =
        ENNReal.ofReal (lam / (deltaStar Q L + normFun Q L lam)) ↔ θ ∈ minRiskLevelSet Q L) := by
  filter_upwards [rnDeriv_type2Optimal hLm lam, ae_deltaStar_le hL0] with θ hrn hθ
  rw [hrn]
  exact ⟨type2Density_pos_of_lambdaStar_lt hLm hL0 hlam hθ,
    type2Density_le_ofReal_div_deltaStar hLm hL0 hlam hθ,
    type2Density_eq_ofReal_div_deltaStar_iff hLm hL0 hlam hθ⟩

end RadonNikodymOrderAndBounds

section AsymptoticsToInfinity

variable {M : Type*} [MeasurableSpace M]

/-- High-regularization limit of the real Type-II Radon-Nikodym weight: for every `θ : M`,
`lam / (normFun Q L lam + L θ) → 1` as `lam → +∞`, without requiring `Integrable L Q`. -/
theorem tendsto_div_normFun_add_atTop {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) (θ : M) :
    Tendsto (fun lam ↦ lam / (normFun Q L lam + L θ)) atTop (𝓝 1) := by
  have hdiv : Tendsto (fun lam ↦ normFun Q L lam / lam + L θ * lam⁻¹) atTop (𝓝 (1 + L θ * 0)) :=
    (tendsto_normFun_div_self_atTop hLm hL0).add
      (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
  have hinv : Tendsto (fun lam ↦ (normFun Q L lam / lam + L θ * lam⁻¹)⁻¹) atTop (𝓝 1) := by
    simpa only [mul_zero, add_zero, inv_one] using hdiv.inv₀ (by simp)
  refine hinv.congr fun lam ↦ ?_
  rw [← div_eq_mul_inv, ← add_div, inv_div]

/-- High-regularization limit of `type2Density L lam (normFun Q L lam) θ` to `1` as
`lam → +∞`. -/
theorem tendsto_type2Density_atTop {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) (θ : M) :
    Tendsto (fun lam ↦ type2Density L lam (normFun Q L lam) θ) atTop (𝓝 1) := by
  simpa only [type2Density_def, ENNReal.ofReal_one] using
    ENNReal.tendsto_ofReal (tendsto_div_normFun_add_atTop hLm hL0 θ)

/-- Sequential `Q`-almost-everywhere high-regularization convergence of
`(type2Optimal Q L (u n)).rnDeriv Q θ` to `1` along any sequence `u n → +∞`. -/
theorem ae_tendsto_rnDeriv_type2Optimal_atTop {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) {u : ℕ → ℝ}
    (hu : Tendsto u atTop atTop) :
    ∀ᵐ θ ∂Q, Tendsto (fun n ↦ (type2Optimal Q L (u n)).rnDeriv Q θ) atTop (𝓝 1) := by
  have hae : ∀ᵐ θ ∂Q, ∀ n : ℕ,
      (type2Optimal Q L (u n)).rnDeriv Q θ = type2Density L (u n) (normFun Q L (u n)) θ :=
    ae_all_iff.mpr fun n ↦ rnDeriv_type2Optimal hLm (u n)
  filter_upwards [hae] with θ hθ
  exact ((tendsto_type2Density_atTop hLm hL0 θ).comp hu).congr fun n ↦ (hθ n).symm

end AsymptoticsToInfinity

section AsymptoticsToLambdaStar

variable {M : Type*} [MeasurableSpace M]

/-- Positive `Q`-measure of `minRiskLevelSet Q L` automatically forces `lambdaStar Q L = 0`. -/
theorem lambdaStar_eq_zero_of_measure_minRiskLevelSet_ne_zero {Q : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L)
    (hQ : Q (minRiskLevelSet Q L) ≠ 0) :
    lambdaStar Q L = 0 := by
  rw [lambdaStar_eq_zero_iff hLm hL0]
  by_contra hne
  have h0 := ((invBoundaryLIntegral_lt_top_iff_measure_zero hLm hL0).mp
    (lt_top_iff_ne_top.mpr hne)).1
  exact hQ h0

/-- Strict positivity `0 < lambdaStar Q L` automatically forces `Q (minRiskLevelSet Q L) = 0`. -/
theorem measure_minRiskLevelSet_eq_zero_of_lambdaStar_pos {Q : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L)
    (hl : 0 < lambdaStar Q L) :
    Q (minRiskLevelSet Q L) = 0 := by
  by_contra hne
  exact hl.ne' (lambdaStar_eq_zero_of_measure_minRiskLevelSet_ne_zero hLm hL0 hne)

/-- Key dominated-convergence limit when `lambdaStar Q L = 0`:
`(deltaStar Q L + normFun Q L lam) / lam → (Q (minRiskLevelSet Q L)).toReal` as `lam → 0⁺`. -/
theorem tendsto_deltaStar_add_normFun_div_self_nhdsWithin_zero {Q : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L)
    (hl : lambdaStar Q L = 0) :
    Tendsto (fun lam ↦ (deltaStar Q L + normFun Q L lam) / lam)
      (𝓝[>] (0 : ℝ)) (𝓝 (Q (minRiskLevelSet Q L)).toReal) := by
  have hev_eq : (fun lam ↦ (deltaStar Q L + normFun Q L lam) / lam) =ᶠ[𝓝[>] (0 : ℝ)]
      fun lam ↦ ∫ ν, (deltaStar Q L + normFun Q L lam) / (normFun Q L lam + L ν) ∂Q := by
    filter_upwards [self_mem_nhdsWithin] with lam hlam_pos
    have hlam_gt : lambdaStar Q L < lam := hl.symm ▸ hlam_pos
    have hlam_mem : lam ∈ type2LambdaSet Q L := Ioi_lambdaStar_subset_type2LambdaSet hLm hL0 hlam_gt
    have hint_eq : lam⁻¹ = ∫ ν, (normFun Q L lam + L ν)⁻¹ ∂Q := by
      calc
        lam⁻¹ = (normFunInv Q L (normFun Q L lam))⁻¹ := by rw [normFunInv_normFun hlam_mem]
        _ = ∫ ν, (normFun Q L lam + L ν)⁻¹ ∂Q := by rw [normFunInv_def, inv_inv]
    rw [div_eq_mul_inv, hint_eq, ← integral_const_mul]
    simp_rw [← div_eq_mul_inv]
  have hmeas : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun ν ↦ (deltaStar Q L + normFun Q L lam) /
        (normFun Q L lam + L ν)) Q :=
    Eventually.of_forall fun lam ↦
      (aemeasurable_const.div (aemeasurable_const.add hLm)).aestronglyMeasurable
  have hbound : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      ∀ᵐ ν ∂Q, ‖(deltaStar Q L + normFun Q L lam) / (normFun Q L lam + L ν)‖ ≤ (1 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with lam hlam_pos
    have hlam_gt : lambdaStar Q L < lam := hl.symm ▸ hlam_pos
    have hnum_pos : 0 < deltaStar Q L + normFun Q L lam :=
      deltaStar_add_normFun_pos_of_lambdaStar_lt hLm hL0 hlam_gt
    filter_upwards [ae_deltaStar_le hL0] with ν hν
    have hle : deltaStar Q L + normFun Q L lam ≤ normFun Q L lam + L ν := by linarith
    have hden_pos : 0 < normFun Q L lam + L ν := hnum_pos.trans_le hle
    rw [Real.norm_of_nonneg (div_nonneg hnum_pos.le hden_pos.le), div_le_one hden_pos]
    exact hle
  have hK : Tendsto (normFun Q L) (𝓝[>] (0 : ℝ)) (𝓝 (-deltaStar Q L)) := by
    simpa only [hl] using tendsto_normFun_nhdsWithin_lambdaStar hLm hL0
  have hlim : ∀ᵐ ν ∂Q,
      Tendsto (fun lam ↦ (deltaStar Q L + normFun Q L lam) / (normFun Q L lam + L ν))
        (𝓝[>] (0 : ℝ)) (𝓝 (Set.indicator (minRiskLevelSet Q L) (fun _ ↦ (1 : ℝ)) ν)) := by
    refine Eventually.of_forall fun ν ↦ ?_
    by_cases hmem : ν ∈ minRiskLevelSet Q L
    · rw [Set.indicator_of_mem hmem]
      have hLν : L ν = deltaStar Q L := mem_minRiskLevelSet_iff.mp hmem
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with lam hlam_pos
      have hnum_pos : 0 < deltaStar Q L + normFun Q L lam :=
        deltaStar_add_normFun_pos_of_lambdaStar_lt hLm hL0 (hl.symm ▸ hlam_pos)
      rw [hLν, add_comm (normFun Q L lam), div_self hnum_pos.ne']
    · rw [Set.indicator_of_notMem hmem]
      have hne : L ν ≠ deltaStar Q L := mem_minRiskLevelSet_iff.not.mp hmem
      have hden_ne : -deltaStar Q L + L ν ≠ 0 := sub_ne_zero.mpr hne ∘ fun h ↦ by linarith
      have hnum : Tendsto (fun lam ↦ deltaStar Q L + normFun Q L lam) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa only [add_neg_cancel] using (tendsto_const_nhds (x := deltaStar Q L)).add hK
      have hden : Tendsto (fun lam ↦ normFun Q L lam + L ν) (𝓝[>] (0 : ℝ))
          (𝓝 (-deltaStar Q L + L ν)) :=
        hK.add tendsto_const_nhds
      have hdiv := hnum.div hden hden_ne
      rw [zero_div] at hdiv
      exact hdiv
  have hdct := tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    hmeas hbound (integrable_const (1 : ℝ)) hlim
  have hs_null : NullMeasurableSet (minRiskLevelSet Q L) Q :=
    hLm.nullMeasurable (measurableSet_singleton _)
  rw [integral_indicator₀ hs_null, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
    at hdct
  exact hdct.congr' hev_eq.symm

/-- Case 1 (real weight): when `Q (minRiskLevelSet Q L) ≠ 0`, `lam / (normFun Q L lam + L θ)`
tends to `((Q (minRiskLevelSet Q L)).toReal)⁻¹` on `minRiskLevelSet Q L` and `0` outside as
`lam → 0⁺`. -/
theorem tendsto_div_normFun_add_nhdsWithin_zero_of_measure_ne_zero {Q : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L)
    (hQ : Q (minRiskLevelSet Q L) ≠ 0) (θ : M) :
    Tendsto (fun lam ↦ lam / (normFun Q L lam + L θ)) (𝓝[>] (0 : ℝ))
      (𝓝 (Set.indicator (minRiskLevelSet Q L)
        (fun _ ↦ ((Q (minRiskLevelSet Q L)).toReal)⁻¹) θ)) := by
  have hl : lambdaStar Q L = 0 := lambdaStar_eq_zero_of_measure_minRiskLevelSet_ne_zero hLm hL0 hQ
  by_cases hmem : θ ∈ minRiskLevelSet Q L
  · rw [Set.indicator_of_mem hmem]
    have htoReal_pos : 0 < (Q (minRiskLevelSet Q L)).toReal :=
      ENNReal.toReal_pos hQ (measure_ne_top Q _)
    have hratio := tendsto_deltaStar_add_normFun_div_self_nhdsWithin_zero hLm hL0 hl
    have hinv := hratio.inv₀ htoReal_pos.ne'
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam hlam_pos
    have hLθ : L θ = deltaStar Q L := mem_minRiskLevelSet_iff.mp hmem
    rw [inv_div, hLθ, add_comm]
  · rw [Set.indicator_of_notMem hmem]
    have hK : Tendsto (normFun Q L) (𝓝[>] (0 : ℝ)) (𝓝 (-deltaStar Q L)) := by
      simpa only [hl] using tendsto_normFun_nhdsWithin_lambdaStar hLm hL0
    have hne : L θ ≠ deltaStar Q L := mem_minRiskLevelSet_iff.not.mp hmem
    have hden_ne : -deltaStar Q L + L θ ≠ 0 := fun h ↦ hne (by linarith)
    have hlam : Tendsto (fun lam : ℝ ↦ lam) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hdiv := hlam.div (hK.add tendsto_const_nhds) hden_ne
    rw [zero_div] at hdiv
    exact hdiv

/-- Case 1 (`type2Density`): when `Q (minRiskLevelSet Q L) ≠ 0`,
`type2Density L lam (normFun Q L lam) θ` tends to `(Q (minRiskLevelSet Q L))⁻¹` on
`minRiskLevelSet Q L` and `0` outside as `lam → 0⁺`. -/
theorem tendsto_type2Density_nhdsWithin_zero_of_measure_ne_zero {Q : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L)
    (hQ : Q (minRiskLevelSet Q L) ≠ 0) (θ : M) :
    Tendsto (fun lam ↦ type2Density L lam (normFun Q L lam) θ) (𝓝[>] (0 : ℝ))
      (𝓝 (Set.indicator (minRiskLevelSet Q L) (fun _ ↦ (Q (minRiskLevelSet Q L))⁻¹) θ)) := by
  have hreal := ENNReal.tendsto_ofReal
    (tendsto_div_normFun_add_nhdsWithin_zero_of_measure_ne_zero hLm hL0 hQ θ)
  by_cases hmem : θ ∈ minRiskLevelSet Q L
  · rw [Set.indicator_of_mem hmem] at hreal ⊢
    rw [ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hQ (measure_ne_top Q _)),
      ENNReal.ofReal_toReal (measure_ne_top Q _)] at hreal
    simpa only [type2Density_def] using hreal
  · rw [Set.indicator_of_notMem hmem, ENNReal.ofReal_zero] at hreal
    rw [Set.indicator_of_notMem hmem]
    simpa only [type2Density_def] using hreal

/-- Case 1 (sequential `rnDeriv`): when `Q (minRiskLevelSet Q L) ≠ 0`, for any sequence
`u n → 0⁺`, `(type2Optimal Q L (u n)).rnDeriv Q θ` converges `Q`-a.e. to
`Set.indicator (minRiskLevelSet Q L) (fun _ ↦ (Q (minRiskLevelSet Q L))⁻¹) θ`. -/
theorem ae_tendsto_rnDeriv_type2Optimal_nhdsWithin_zero_of_measure_ne_zero {Q : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L)
    (hQ : Q (minRiskLevelSet Q L) ≠ 0) {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝[>] (0 : ℝ))) :
    ∀ᵐ θ ∂Q, Tendsto (fun n ↦ (type2Optimal Q L (u n)).rnDeriv Q θ) atTop
      (𝓝 (Set.indicator (minRiskLevelSet Q L) (fun _ ↦ (Q (minRiskLevelSet Q L))⁻¹) θ)) := by
  have hae : ∀ᵐ θ ∂Q, ∀ n : ℕ,
      (type2Optimal Q L (u n)).rnDeriv Q θ = type2Density L (u n) (normFun Q L (u n)) θ :=
    ae_all_iff.mpr fun n ↦ rnDeriv_type2Optimal hLm (u n)
  filter_upwards [hae] with θ hθ
  exact ((tendsto_type2Density_nhdsWithin_zero_of_measure_ne_zero hLm hL0 hQ θ).comp hu).congr
    fun n ↦ (hθ n).symm

/-- Case 2 (real weight on `minRiskLevelSet Q L`): when `Q (minRiskLevelSet Q L) = 0` and
`lambdaStar Q L = 0`, `lam / (normFun Q L lam + L θ) → +∞` as `lam → 0⁺` for every
`θ ∈ minRiskLevelSet Q L`. -/
theorem tendsto_div_normFun_add_atTop_nhdsWithin_zero_of_mem {Q : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L)
    (hQ : Q (minRiskLevelSet Q L) = 0) (hl : lambdaStar Q L = 0) {θ : M}
    (hθ : θ ∈ minRiskLevelSet Q L) :
    Tendsto (fun lam ↦ lam / (normFun Q L lam + L θ)) (𝓝[>] (0 : ℝ)) atTop := by
  have hratio : Tendsto (fun lam ↦ (deltaStar Q L + normFun Q L lam) / lam)
      (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa only [hQ, ENNReal.toReal_zero] using
        tendsto_deltaStar_add_normFun_div_self_nhdsWithin_zero hLm hL0 hl
    · filter_upwards [self_mem_nhdsWithin] with lam hlam_pos
      have hnum_pos : 0 < deltaStar Q L + normFun Q L lam :=
        deltaStar_add_normFun_pos_of_lambdaStar_lt hLm hL0 (hl.symm ▸ hlam_pos)
      exact Set.mem_Ioi.mpr (div_pos hnum_pos hlam_pos)
  refine (tendsto_inv_nhdsGT_zero.comp hratio).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam _
  have hLθ : L θ = deltaStar Q L := mem_minRiskLevelSet_iff.mp hθ
  dsimp only [Function.comp_def]
  rw [inv_div, hLθ, add_comm]

/-- Case 2 (real weight outside `minRiskLevelSet Q L`): when `lambdaStar Q L = 0`,
`lam / (normFun Q L lam + L θ) → 0` as `lam → 0⁺` for every `θ ∉ minRiskLevelSet Q L`. -/
theorem tendsto_div_normFun_add_nhdsWithin_zero_of_notMem {Q : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L)
    (hl : lambdaStar Q L = 0) {θ : M} (hθ : θ ∉ minRiskLevelSet Q L) :
    Tendsto (fun lam ↦ lam / (normFun Q L lam + L θ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hK : Tendsto (normFun Q L) (𝓝[>] (0 : ℝ)) (𝓝 (-deltaStar Q L)) := by
    simpa only [hl] using tendsto_normFun_nhdsWithin_lambdaStar hLm hL0
  have hne : L θ ≠ deltaStar Q L := mem_minRiskLevelSet_iff.not.mp hθ
  have hden_ne : -deltaStar Q L + L θ ≠ 0 := fun h ↦ hne (by linarith)
  have hlam : Tendsto (fun lam : ℝ ↦ lam) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hdiv := hlam.div (hK.add tendsto_const_nhds) hden_ne
  rw [zero_div] at hdiv
  exact hdiv

/-- Case 2 (`type2Density`): when `Q (minRiskLevelSet Q L) = 0` and `lambdaStar Q L = 0`,
`type2Density L lam (normFun Q L lam) θ` tends to `⊤` on `minRiskLevelSet Q L` and `0` outside
as `lam → 0⁺`. -/
theorem tendsto_type2Density_nhdsWithin_zero_of_measure_eq_zero {Q : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L)
    (hQ : Q (minRiskLevelSet Q L) = 0) (hl : lambdaStar Q L = 0) (θ : M) :
    Tendsto (fun lam ↦ type2Density L lam (normFun Q L lam) θ) (𝓝[>] (0 : ℝ))
      (𝓝 (Set.indicator (minRiskLevelSet Q L) (fun _ ↦ (⊤ : ℝ≥0∞)) θ)) := by
  by_cases hmem : θ ∈ minRiskLevelSet Q L
  · rw [Set.indicator_of_mem hmem]
    simp_rw [type2Density_def, ENNReal.tendsto_ofReal_nhds_top]
    exact tendsto_div_normFun_add_atTop_nhdsWithin_zero_of_mem hLm hL0 hQ hl hmem
  · rw [Set.indicator_of_notMem hmem]
    simpa only [type2Density_def, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (tendsto_div_normFun_add_nhdsWithin_zero_of_notMem hLm hL0 hl hmem)

/-- Case 2 (sequential `rnDeriv`): when `Q (minRiskLevelSet Q L) = 0` and `lambdaStar Q L = 0`,
for any sequence `u n → 0⁺`, `(type2Optimal Q L (u n)).rnDeriv Q θ` converges `Q`-a.e. to
`Set.indicator (minRiskLevelSet Q L) (fun _ ↦ (⊤ : ℝ≥0∞)) θ`. -/
theorem ae_tendsto_rnDeriv_type2Optimal_nhdsWithin_zero_of_measure_eq_zero {Q : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L)
    (hQ : Q (minRiskLevelSet Q L) = 0) (hl : lambdaStar Q L = 0) {u : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝[>] (0 : ℝ))) :
    ∀ᵐ θ ∂Q, Tendsto (fun n ↦ (type2Optimal Q L (u n)).rnDeriv Q θ) atTop
      (𝓝 (Set.indicator (minRiskLevelSet Q L) (fun _ ↦ (⊤ : ℝ≥0∞)) θ)) := by
  have hae : ∀ᵐ θ ∂Q, ∀ n : ℕ,
      (type2Optimal Q L (u n)).rnDeriv Q θ = type2Density L (u n) (normFun Q L (u n)) θ :=
    ae_all_iff.mpr fun n ↦ rnDeriv_type2Optimal hLm (u n)
  filter_upwards [hae] with θ hθ
  exact ((tendsto_type2Density_nhdsWithin_zero_of_measure_eq_zero hLm hL0 hQ hl θ).comp hu).congr
    fun n ↦ (hθ n).symm

/-- Case 3 (real weight): for every `θ` with `deltaStar Q L < L θ`,
`lam / (normFun Q L lam + L θ) → lambdaStar Q L / (L θ - deltaStar Q L)` as
`lam → (lambdaStar Q L)⁺`. -/
theorem tendsto_div_normFun_add_nhdsWithin_lambdaStar {Q : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L)
    {θ : M} (hθ : deltaStar Q L < L θ) :
    Tendsto (fun lam ↦ lam / (normFun Q L lam + L θ)) (𝓝[>] (lambdaStar Q L))
      (𝓝 (lambdaStar Q L / (L θ - deltaStar Q L))) := by
  have hK := tendsto_normFun_nhdsWithin_lambdaStar hLm hL0
  have hlam : Tendsto (fun lam : ℝ ↦ lam) (𝓝[>] (lambdaStar Q L)) (𝓝 (lambdaStar Q L)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hden_ne : -deltaStar Q L + L θ ≠ 0 := by linarith
  have hdiv := hlam.div (hK.add tendsto_const_nhds) hden_ne
  rw [neg_add_eq_sub] at hdiv
  exact hdiv

/-- Case 3 (`type2Density`): when `0 < lambdaStar Q L`, for every `θ` with `deltaStar Q L ≤ L θ`,
`type2Density L lam (normFun Q L lam) θ` tends to
`ENNReal.ofReal (lambdaStar Q L) / ENNReal.ofReal (L θ - deltaStar Q L)` as
`lam → (lambdaStar Q L)⁺`. -/
theorem tendsto_type2Density_nhdsWithin_lambdaStar {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) (hl : 0 < lambdaStar Q L)
    {θ : M} (hθ : deltaStar Q L ≤ L θ) :
    Tendsto (fun lam ↦ type2Density L lam (normFun Q L lam) θ) (𝓝[>] (lambdaStar Q L))
      (𝓝 (ENNReal.ofReal (lambdaStar Q L) / ENNReal.ofReal (L θ - deltaStar Q L))) := by
  rcases eq_or_lt_of_le hθ with h_eq | h_lt
  · rw [← h_eq, sub_self, ENNReal.ofReal_zero,
      ENNReal.div_zero (ENNReal.ofReal_pos.mpr hl).ne']
    simp_rw [type2Density_def, ENNReal.tendsto_ofReal_nhds_top]
    have hden : Tendsto (fun lam ↦ deltaStar Q L + normFun Q L lam)
        (𝓝[>] (lambdaStar Q L)) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa only [add_neg_cancel] using (tendsto_const_nhds (x := deltaStar Q L)).add
          (tendsto_normFun_nhdsWithin_lambdaStar hLm hL0)
      · filter_upwards [self_mem_nhdsWithin] with lam hlam
        exact Set.mem_Ioi.mpr (deltaStar_add_normFun_pos_of_lambdaStar_lt hLm hL0 hlam)
    have hlam : Tendsto (fun lam : ℝ ↦ lam) (𝓝[>] (lambdaStar Q L)) (𝓝 (lambdaStar Q L)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hmul := hlam.pos_mul_atTop hl (tendsto_inv_nhdsGT_zero.comp hden)
    refine hmul.congr fun lam ↦ ?_
    dsimp only [Function.comp_def]
    rw [← div_eq_mul_inv, h_eq, add_comm]
  · have hreal := ENNReal.tendsto_ofReal
      (tendsto_div_normFun_add_nhdsWithin_lambdaStar hLm hL0 h_lt)
    rw [ENNReal.ofReal_div_of_pos (sub_pos.mpr h_lt)] at hreal
    simpa only [type2Density_def] using hreal

/-- Case 3 (sequential `rnDeriv`): when `0 < lambdaStar Q L`, for any sequence
`u n → (lambdaStar Q L)⁺`, `(type2Optimal Q L (u n)).rnDeriv Q θ` converges `Q`-a.e. to
`ENNReal.ofReal (lambdaStar Q L) / ENNReal.ofReal (L θ - deltaStar Q L)`. -/
theorem ae_tendsto_rnDeriv_type2Optimal_nhdsWithin_lambdaStar {Q : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L)
    (hl : 0 < lambdaStar Q L) {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝[>] (lambdaStar Q L))) :
    ∀ᵐ θ ∂Q, Tendsto (fun n ↦ (type2Optimal Q L (u n)).rnDeriv Q θ) atTop
      (𝓝 (ENNReal.ofReal (lambdaStar Q L) / ENNReal.ofReal (L θ - deltaStar Q L))) := by
  have hae : ∀ᵐ θ ∂Q, ∀ n : ℕ,
      (type2Optimal Q L (u n)).rnDeriv Q θ = type2Density L (u n) (normFun Q L (u n)) θ :=
    ae_all_iff.mpr fun n ↦ rnDeriv_type2Optimal hLm (u n)
  filter_upwards [hae, ae_deltaStar_le hL0] with θ hθ hle
  exact ((tendsto_type2Density_nhdsWithin_lambdaStar hLm hL0 hl hle).comp hu).congr
    fun n ↦ (hθ n).symm

end AsymptoticsToLambdaStar

section MinRiskAndSublevelConcentration

variable {M : Type*} [MeasurableSpace M]

/-- Exact closed-form measure of `minRiskLevelSet Q L` under `type2Optimal Q L lam`. -/
theorem type2Optimal_minRiskLevelSet_eq {Q : Measure M} {L : M → ℝ}
    (hLm : AEMeasurable L Q) (lam : ℝ) :
    type2Optimal Q L lam (minRiskLevelSet Q L) =
      ENNReal.ofReal (lam / (deltaStar Q L + normFun Q L lam)) * Q (minRiskLevelSet Q L) := by
  have hs : NullMeasurableSet (minRiskLevelSet Q L) Q :=
    hLm.nullMeasurable (measurableSet_singleton _)
  rw [type2Optimal_def, type2Measure_def, withDensity_apply₀ _ hs]
  rw [setLIntegral_congr_fun₀ hs fun θ hθ ↦ ?_]
  · exact setLIntegral_const (minRiskLevelSet Q L) _
  · rw [type2Density_def, mem_minRiskLevelSet_iff.mp hθ, add_comm]

/-- When `Q (minRiskLevelSet Q L) ≠ 0`, `type2Optimal Q L lam (minRiskLevelSet Q L) → 1` as
`lam → 0⁺`. -/
theorem tendsto_type2Optimal_minRiskLevelSet_nhdsWithin_zero_of_measure_ne_zero {Q : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L)
    (hQ : Q (minRiskLevelSet Q L) ≠ 0) :
    Tendsto (fun lam ↦ type2Optimal Q L lam (minRiskLevelSet Q L)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hl : lambdaStar Q L = 0 := lambdaStar_eq_zero_of_measure_minRiskLevelSet_ne_zero hLm hL0 hQ
  have hratio := tendsto_deltaStar_add_normFun_div_self_nhdsWithin_zero hLm hL0 hl
  have htoReal_pos : 0 < (Q (minRiskLevelSet Q L)).toReal :=
    ENNReal.toReal_pos hQ (measure_ne_top Q _)
  have hweight_real : Tendsto (fun lam ↦ lam / (deltaStar Q L + normFun Q L lam))
      (𝓝[>] (0 : ℝ)) (𝓝 ((Q (minRiskLevelSet Q L)).toReal)⁻¹) := by
    refine (hratio.inv₀ htoReal_pos.ne').congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam _
    rw [inv_div]
  have hweight_enn : Tendsto (fun lam ↦ ENNReal.ofReal (lam / (deltaStar Q L + normFun Q L lam)))
      (𝓝[>] (0 : ℝ)) (𝓝 (Q (minRiskLevelSet Q L))⁻¹) := by
    have hofReal := ENNReal.tendsto_ofReal hweight_real
    rwa [ENNReal.ofReal_inv_of_pos htoReal_pos,
      ENNReal.ofReal_toReal (measure_ne_top Q _)] at hofReal
  have hmul := ENNReal.Tendsto.mul_const hweight_enn (b := Q (minRiskLevelSet Q L))
    (Or.inr (measure_ne_top Q _))
  rw [ENNReal.inv_mul_cancel hQ (measure_ne_top Q _)] at hmul
  exact hmul.congr fun lam ↦ (type2Optimal_minRiskLevelSet_eq hLm lam).symm

/-- When `Q (minRiskLevelSet Q L) = 0`, `type2Optimal Q L lam (minRiskLevelSet Q L) = 0` for
every `lam : ℝ`. -/
theorem type2Optimal_minRiskLevelSet_eq_zero_of_measure_eq_zero {Q : Measure M}
    {L : M → ℝ} (hQ : Q (minRiskLevelSet Q L) = 0) (lam : ℝ) :
    type2Optimal Q L lam (minRiskLevelSet Q L) = 0 := by
  rw [type2Optimal_def]
  exact type2Measure_absolutelyContinuous Q L lam (normFun Q L lam) hQ

/-- When `Q (minRiskLevelSet Q L) = 0`, `type2Optimal Q L lam (minRiskLevelSet Q L) → 0` as
`lam → 0⁺`. -/
theorem tendsto_type2Optimal_minRiskLevelSet_nhdsWithin_zero_of_measure_eq_zero {Q : Measure M}
    {L : M → ℝ} (hQ : Q (minRiskLevelSet Q L) = 0) :
    Tendsto (fun lam ↦ type2Optimal Q L lam (minRiskLevelSet Q L)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simp only [type2Optimal_minRiskLevelSet_eq_zero_of_measure_eq_zero hQ]
  exact tendsto_const_nhds

/-- When `0 < lambdaStar Q L`, `type2Optimal Q L lam (minRiskLevelSet Q L) → 0` as
`lam → (lambdaStar Q L)⁺`. -/
theorem tendsto_type2Optimal_minRiskLevelSet_nhdsWithin_lambdaStar {Q : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L)
    (hl : 0 < lambdaStar Q L) :
    Tendsto (fun lam ↦ type2Optimal Q L lam (minRiskLevelSet Q L))
      (𝓝[>] (lambdaStar Q L)) (𝓝 0) := by
  have hQ : Q (minRiskLevelSet Q L) = 0 :=
    measure_minRiskLevelSet_eq_zero_of_lambdaStar_pos hLm hL0 hl
  simp only [type2Optimal_minRiskLevelSet_eq_zero_of_measure_eq_zero hQ]
  exact tendsto_const_nhds

/-- Unconditional Rashomon sublevel concentration: whenever `lambdaStar Q L = 0`, for every
`delta > deltaStar Q L`, `type2Optimal Q L lam (sublevelRiskSet L delta) → 1` as `lam → 0⁺`. -/
theorem tendsto_type2Optimal_sublevelRiskSet_nhdsWithin_zero {Q : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L)
    (hl : lambdaStar Q L = 0) {delta : ℝ} (hdelta : deltaStar Q L < delta) :
    Tendsto (fun lam ↦ type2Optimal Q L lam (sublevelRiskSet L delta))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hK : Tendsto (normFun Q L) (𝓝[>] (0 : ℝ)) (𝓝 (-deltaStar Q L)) := by
    simpa only [hl] using tendsto_normFun_nhdsWithin_lambdaStar hLm hL0
  have hlam : Tendsto (fun lam : ℝ ↦ lam) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hden_ne : -deltaStar Q L + delta ≠ 0 := by linarith
  have hbound_real : Tendsto (fun lam ↦ lam / (normFun Q L lam + delta))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hdiv := hlam.div (hK.add tendsto_const_nhds) hden_ne
    rw [zero_div] at hdiv
    exact hdiv
  have hbound_enn : Tendsto (fun lam ↦ ENNReal.ofReal (lam / (normFun Q L lam + delta)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hbound_real
  have hs_null : NullMeasurableSet (sublevelRiskSet L delta) Q :=
    hLm.nullMeasurable measurableSet_Iic
  have hcompl_zero : Tendsto (fun lam ↦ type2Optimal Q L lam (sublevelRiskSet L delta)ᶜ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_enn
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with lam hlam_pos
    have hnum_pos : 0 < deltaStar Q L + normFun Q L lam :=
      deltaStar_add_normFun_pos_of_lambdaStar_lt hLm hL0 (hl.symm ▸ hlam_pos)
    have hdelta_pos : 0 < normFun Q L lam + delta := by linarith
    rw [type2Optimal_def, type2Measure_def, withDensity_apply₀ _ hs_null.compl]
    calc
      ∫⁻ θ in (sublevelRiskSet L delta)ᶜ, type2Density L lam (normFun Q L lam) θ ∂Q
          ≤ ∫⁻ _ in (sublevelRiskSet L delta)ᶜ,
              ENNReal.ofReal (lam / (normFun Q L lam + delta)) ∂Q := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem₀ hs_null.compl] with θ hθ
            have hgt : delta < L θ := by
              rw [Set.mem_compl_iff, mem_sublevelRiskSet_iff, not_le] at hθ
              exact hθ
            rw [type2Density_def]
            exact ENNReal.ofReal_le_ofReal
              (div_le_div_of_nonneg_left (Set.mem_Ioi.mp hlam_pos).le hdelta_pos (by linarith))
      _ = ENNReal.ofReal (lam / (normFun Q L lam + delta)) * Q (sublevelRiskSet L delta)ᶜ :=
            setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (lam / (normFun Q L lam + delta)) * 1 := by
            gcongr
            exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
      _ = ENNReal.ofReal (lam / (normFun Q L lam + delta)) := mul_one _
  have hsub := ENNReal.Tendsto.sub tendsto_const_nhds hcompl_zero (Or.inl ENNReal.one_ne_top)
  rw [tsub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam hlam_pos
  have hlam_mem : lam ∈ type2LambdaSet Q L :=
    Ioi_lambdaStar_subset_type2LambdaSet hLm hL0 (hl.symm ▸ hlam_pos)
  have : IsProbabilityMeasure (type2Optimal Q L lam) := isProbabilityMeasure_type2Optimal hlam_mem
  have hs_opt : NullMeasurableSet (sublevelRiskSet L delta) (type2Optimal Q L lam) := by
    refine hs_null.mono_ac ?_
    rw [type2Optimal_def]
    exact type2Measure_absolutelyContinuous Q L lam (normFun Q L lam)
  have hadd : type2Optimal Q L lam (sublevelRiskSet L delta) +
      type2Optimal Q L lam (sublevelRiskSet L delta)ᶜ = 1 := by
    rw [measure_add_measure_compl₀ hs_opt, measure_univ]
  exact ENNReal.sub_eq_of_eq_add (measure_ne_top _ _) hadd.symm

end MinRiskAndSublevelConcentration

end Papers.arxiv_2410_02833
