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

public import Papers.arxiv_2410_02833.Type2Variational

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Normalization Function and Regularization Domains for Type-II ERM-RER

This module formalizes Section IV of Daunas, Esnaola, Perlaza, and Poor (2024), developing the
minimum essential empirical risk $\delta^\star_{Q, z}$, the minimum-risk level set
$\mathcal{L}^\star_{Q, z}$, the Type-II normalization domain $\mathcal{A}_{Q, z}$, the
Shifted-loss domain $\mathcal{C}_{Q, z}$, the explicit inverse normalization map
$\bar{K}^{-1}_{Q, z}$, the normalization function $\bar{K}_{Q, z}$, and the canonical optimal
measure `MeasureTheory.type2Optimal`.

## Main declarations

* `Papers.arxiv_2410_02833.deltaStar`, `Papers.arxiv_2410_02833.minRiskLevelSet`: minimum
  essential empirical risk and its exact level set, with characterization
  `Papers.arxiv_2410_02833.deltaStar_eq_iff` and a.e. lower bound
  `Papers.arxiv_2410_02833.ae_deltaStar_le`.
* `Papers.arxiv_2410_02833.type2LambdaSet`, `Papers.arxiv_2410_02833.type2BetaSet`: feasible
  regularization and shift parameter sets $\mathcal{A}_{Q, z}$ and $\mathcal{C}_{Q, z}$.
* `Papers.arxiv_2410_02833.normFunInv`, `Papers.arxiv_2410_02833.normFun`,
  `Papers.arxiv_2410_02833.normFunOrderIso`: explicit inverse normalization map
  $\bar{K}^{-1}_{Q, z}$, normalization function $\bar{K}_{Q, z}$, and their `OrderIso` bijection.
* `Papers.arxiv_2410_02833.type2Optimal`, `Papers.arxiv_2410_02833.lambdaStar`,
  `Papers.arxiv_2410_02833.invBoundaryLIntegral`: canonical Type-II optimal measure, threshold
  regularization $\lambda^\star_{Q, z}$, and the boundary reciprocal integral
  $\int (L_z - \delta^\star_{Q, z})^{-1}\,dQ$.
* `Papers.arxiv_2410_02833.strictMonoOn_normFunInv`,
  `Papers.arxiv_2410_02833.continuousOn_normFunInv`, `Papers.arxiv_2410_02833.strictMonoOn_normFun`,
  `Papers.arxiv_2410_02833.continuousOn_normFun`: strict monotonicity and continuity of
  $\bar{K}^{-1}_{Q, z}$ and $\bar{K}_{Q, z}$.
* `Papers.arxiv_2410_02833.type2BetaSet_eq`, `Papers.arxiv_2410_02833.type2LambdaSet_eq`,
  `Papers.arxiv_2410_02833.convex_type2BetaSet`, `Papers.arxiv_2410_02833.convex_type2LambdaSet`:
  exact interval dichotomy and convexity of $\mathcal{C}_{Q, z}$ and $\mathcal{A}_{Q, z}$.
* `Papers.arxiv_2410_02833.isType2CircleMinimizer_type2Optimal`,
  `Papers.arxiv_2410_02833.isType2Minimizer_type2Optimal`,
  `Papers.arxiv_2410_02833.measure_minRiskLevelSet_ne_zero_of_finite`,
  `Papers.arxiv_2410_02833.normFun_nonneg_of_deltaStar_eq_zero`,
  `Papers.arxiv_2410_02833.normFun_pos_of_deltaStar_eq_zero`: monotonicity of problem feasibility,
  finite-parameter-space dichotomy, and boundary-corrected nonnegativity/positivity.
* `Papers.arxiv_2410_02833.tendsto_normFun_nhdsWithin_lambdaStar`,
  `Papers.arxiv_2410_02833.tendsto_normFun_atTop`,
  `Papers.arxiv_2410_02833.tendsto_normFun_div_self_atTop`: right-limit and asymptotic behavior of
  $\bar{K}_{Q, z}$.

## Source correspondence

* Section IV (`\label{sec:NormalizationType2}`) — Definitions (`\label{EqDefDeltaStar}`,
  `\label{EqDefSetLStarQz}`, `\label{EqDefMapNormFunction}`, `\label{Eq_InvKbarEq}`,
  `\label{EqDefNormFunction}`, `\label{EqDefLambdaStar}`, `\label{Eq_Type2KConstrainOpen}`):
  `Papers.arxiv_2410_02833.deltaStar`, `Papers.arxiv_2410_02833.minRiskLevelSet`,
  `Papers.arxiv_2410_02833.type2LambdaSet`, `Papers.arxiv_2410_02833.type2BetaSet`,
  `Papers.arxiv_2410_02833.normFunInv`, `Papers.arxiv_2410_02833.normFun`,
  `Papers.arxiv_2410_02833.type2Optimal`, `Papers.arxiv_2410_02833.lambdaStar`,
  `Papers.arxiv_2410_02833.invBoundaryLIntegral`.
* Lemma 4.1 (`\label{lemm_InfDevKtype2}`): `Papers.arxiv_2410_02833.strictMonoOn_normFunInv`,
  `Papers.arxiv_2410_02833.continuousOn_normFunInv`, `Papers.arxiv_2410_02833.strictMonoOn_normFun`,
  `Papers.arxiv_2410_02833.continuousOn_normFun`.
* Lemma 4.2 (`\label{lemm_Type2_kset}`): `Papers.arxiv_2410_02833.type2BetaSet_eq`,
  `Papers.arxiv_2410_02833.type2LambdaSet_eq`, `Papers.arxiv_2410_02833.lambdaStar_eq_zero_iff`,
  `Papers.arxiv_2410_02833.convex_type2BetaSet`, `Papers.arxiv_2410_02833.convex_type2LambdaSet`.
* Corollary 4.3 (`\label{CorSeptember16at16h52in2024}`):
  `Papers.arxiv_2410_02833.mem_type2LambdaSet_of_le`,
  `Papers.arxiv_2410_02833.isType2CircleMinimizer_type2Optimal`,
  `Papers.arxiv_2410_02833.isType2CircleMinimizer_type2Optimal_of_le`,
  `Papers.arxiv_2410_02833.isType2Minimizer_type2Optimal`,
  `Papers.arxiv_2410_02833.isType2Minimizer_type2Optimal_of_le`.
* Corollary 4.4 (`\label{coro_FiniteKisAZeroInf}`):
  `Papers.arxiv_2410_02833.measure_minRiskLevelSet_ne_zero_of_finite`,
  `Papers.arxiv_2410_02833.invBoundaryLIntegral_eq_top_of_finite`,
  `Papers.arxiv_2410_02833.type2LambdaSet_eq_Ioi_of_finite`,
  `Papers.arxiv_2410_02833.lambdaStar_eq_zero_of_finite`.
* Corollary 4.5 (Section IV, line 695):
  `Papers.arxiv_2410_02833.normFun_nonneg_of_deltaStar_eq_zero`,
  `Papers.arxiv_2410_02833.normFun_pos_of_deltaStar_eq_zero`,
  `Papers.arxiv_2410_02833.normFun_pos_of_deltaStar_eq_zero_of_lambdaStar_eq_zero`.
* Lemma 4.6 (`\label{lemm_Type2_KbarLambda}`):
  `Papers.arxiv_2410_02833.tendsto_normFun_nhdsWithin_lambdaStar`,
  `Papers.arxiv_2410_02833.tendsto_normFun_atTop`,
  `Papers.arxiv_2410_02833.tendsto_normFun_div_self_atTop`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Papers.arxiv_2410_02833

section MinimumEssentialRisk

variable {M : Type*} [MeasurableSpace M]

/-- Minimum essential empirical risk $\delta^\star_{Q, z}$: the infimum of all `delta ≥ 0`
whose sublevel risk set `{θ | L θ ≤ delta}` has positive `Q`-measure. -/
noncomputable def deltaStar (Q : Measure M) (L : M → ℝ) : ℝ :=
  sInf {delta : ℝ | 0 ≤ delta ∧ Q (sublevelRiskSet L delta) ≠ 0}

/-- Defining formula for `MeasureTheory.deltaStar`. -/
theorem deltaStar_def (Q : Measure M) (L : M → ℝ) :
    deltaStar Q L = sInf {delta : ℝ | 0 ≤ delta ∧ Q (sublevelRiskSet L delta) ≠ 0} :=
  rfl

/-- For any probability measure `Q` and empirical risk `L`, the set defining `deltaStar Q L` is
nonempty. -/
theorem nonempty_deltaStarSet (Q : Measure M) [IsProbabilityMeasure Q] (L : M → ℝ) :
    {delta : ℝ | 0 ≤ delta ∧ Q (sublevelRiskSet L delta) ≠ 0}.Nonempty := by
  by_contra h_empty
  simp only [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem, Set.mem_ofPred_eq,
    not_and, not_not] at h_empty
  have h_univ : (⋃ n : ℕ, sublevelRiskSet L (n : ℝ)) = Set.univ := by
    ext θ
    simp only [Set.mem_iUnion, mem_sublevelRiskSet_iff, Set.mem_univ, iff_true]
    exact exists_nat_ge (L θ)
  have h_null : Q Set.univ = 0 := by
    rw [← h_univ]
    exact measure_iUnion_null fun n ↦ h_empty (n : ℝ) (Nat.cast_nonneg n)
  rw [measure_univ] at h_null
  exact one_ne_zero h_null

/-- The set defining `deltaStar Q L` is bounded below by `0`. -/
theorem bddBelow_deltaStarSet (Q : Measure M) (L : M → ℝ) :
    BddBelow {delta : ℝ | 0 ≤ delta ∧ Q (sublevelRiskSet L delta) ≠ 0} :=
  ⟨0, fun _ h ↦ h.1⟩

/-- The minimum essential empirical risk `deltaStar Q L` is nonnegative. -/
theorem deltaStar_nonneg (Q : Measure M) (L : M → ℝ) : 0 ≤ deltaStar Q L := by
  rw [deltaStar_def]
  exact Real.sInf_nonneg fun _ h ↦ h.1

/-- Every nonnegative threshold strictly below `deltaStar Q L` yields a `Q`-null sublevel risk
set. -/
theorem measure_sublevelRiskSet_eq_zero_of_nonneg_of_lt_deltaStar {Q : Measure M} {L : M → ℝ}
    {delta : ℝ} (h0 : 0 ≤ delta) (hlt : delta < deltaStar Q L) :
    Q (sublevelRiskSet L delta) = 0 := by
  by_contra hne
  exact hlt.not_ge (csInf_le (bddBelow_deltaStarSet Q L) ⟨h0, hne⟩)

/-- For `Q`-a.e. nonnegative `L`, every threshold strictly below `deltaStar Q L` yields a `Q`-null
sublevel risk set. -/
theorem measure_sublevelRiskSet_eq_zero_of_lt_deltaStar {Q : Measure M} {L : M → ℝ}
    (hL0 : 0 ≤ᵐ[Q] L) {delta : ℝ} (hlt : delta < deltaStar Q L) :
    Q (sublevelRiskSet L delta) = 0 := by
  rcases le_or_gt 0 delta with h0 | hneg
  · exact measure_sublevelRiskSet_eq_zero_of_nonneg_of_lt_deltaStar h0 hlt
  · refine measure_mono_null (fun θ hθ ↦ ?_) (ae_iff.mp hL0)
    rw [mem_sublevelRiskSet_iff] at hθ
    exact not_le.mpr (hθ.trans_lt hneg)

/-- For any probability measure `Q`, every threshold strictly above `deltaStar Q L` yields a
nonnegligible sublevel risk set. -/
theorem measure_sublevelRiskSet_ne_zero_of_deltaStar_lt {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {delta : ℝ} (hlt : deltaStar Q L < delta) :
    Q (sublevelRiskSet L delta) ≠ 0 := by
  obtain ⟨d, ⟨_, hd_ne⟩, hd_lt⟩ := exists_lt_of_csInf_lt (nonempty_deltaStarSet Q L) hlt
  exact fun h_zero ↦ hd_ne (measure_mono_null (sublevelRiskSet_mono hd_lt.le) h_zero)

/-- For `Q`-a.e. nonnegative `L`, `deltaStar Q L ≤ L θ` holds `Q`-almost everywhere. -/
theorem ae_deltaStar_le {Q : Measure M} {L : M → ℝ} (hL0 : 0 ≤ᵐ[Q] L) :
    ∀ᵐ θ ∂Q, deltaStar Q L ≤ L θ := by
  rw [ae_iff]
  have hsub : {θ : M | ¬deltaStar Q L ≤ L θ} ⊆
      ⋃ n : ℕ, sublevelRiskSet L (deltaStar Q L - (n + 1 : ℝ)⁻¹) := by
    intro θ hθ
    simp only [Set.mem_ofPred_eq, not_le] at hθ
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hθ)
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    rw [mem_sublevelRiskSet_iff]
    linarith [(one_div ((n : ℝ) + 1)).symm]
  refine measure_mono_null hsub (measure_iUnion_null fun n ↦ ?_)
  exact measure_sublevelRiskSet_eq_zero_of_lt_deltaStar hL0 (sub_lt_self _ (by positivity))

/-- Characterization of `deltaStar Q L` as the essential infimum of `L` with respect to `Q`. -/
theorem deltaStar_eq_iff {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ} (hL0 : 0 ≤ᵐ[Q] L)
    {d : ℝ} :
    deltaStar Q L = d ↔
      0 ≤ d ∧ (∀ᵐ θ ∂Q, d ≤ L θ) ∧ ∀ ε > 0, Q (sublevelRiskSet L (d + ε)) ≠ 0 := by
  constructor
  · rintro rfl
    exact ⟨deltaStar_nonneg Q L, ae_deltaStar_le hL0, fun ε hε ↦
      measure_sublevelRiskSet_ne_zero_of_deltaStar_lt (lt_add_of_pos_right _ hε)⟩
  · rintro ⟨hd0, hae, hpos⟩
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε ↦ csInf_le (bddBelow_deltaStarSet Q L) ?_
      exact ⟨add_nonneg hd0 hε.le, hpos ε hε⟩
    · refine le_csInf (nonempty_deltaStarSet Q L) fun c ⟨_, hc_ne⟩ ↦ ?_
      by_contra! hlt
      refine hc_ne (measure_mono_null (fun θ hθ ↦ ?_) (ae_iff.mp hae))
      rw [mem_sublevelRiskSet_iff] at hθ
      exact not_le.mpr (hθ.trans_lt hlt)

/-- Minimum-risk level set $\mathcal{L}^\star_{Q, z} = \{\theta \in \mathcal{M} :
L_z(\theta) = \delta^\star_{Q, z}\}$. -/
def minRiskLevelSet (Q : Measure M) (L : M → ℝ) : Set M :=
  {θ : M | L θ = deltaStar Q L}

/-- Defining formula for `MeasureTheory.minRiskLevelSet`. -/
theorem minRiskLevelSet_def (Q : Measure M) (L : M → ℝ) :
    minRiskLevelSet Q L = {θ : M | L θ = deltaStar Q L} :=
  rfl

/-- Membership characterization for `MeasureTheory.minRiskLevelSet`. -/
@[simp, grind =]
theorem mem_minRiskLevelSet_iff {Q : Measure M} {L : M → ℝ} {θ : M} :
    θ ∈ minRiskLevelSet Q L ↔ L θ = deltaStar Q L :=
  Iff.rfl

/-- Measurability of `minRiskLevelSet Q L` for measurable `L`. -/
theorem measurableSet_minRiskLevelSet (Q : Measure M) {L : M → ℝ} (hL : Measurable L) :
    MeasurableSet (minRiskLevelSet Q L) :=
  hL (measurableSet_singleton (deltaStar Q L))

/-- For `Q`-a.e. nonnegative `L`, `minRiskLevelSet Q L` and
`sublevelRiskSet L (deltaStar Q L)` have equal `Q`-measure. -/
theorem measure_minRiskLevelSet_eq_measure_sublevelRiskSet {Q : Measure M} {L : M → ℝ}
    (hL0 : 0 ≤ᵐ[Q] L) :
    Q (minRiskLevelSet Q L) = Q (sublevelRiskSet L (deltaStar Q L)) := by
  refine le_antisymm (measure_mono fun θ hθ ↦ hθ.le) ?_
  have hsub : sublevelRiskSet L (deltaStar Q L) ⊆
      minRiskLevelSet Q L ∪ {θ : M | ¬deltaStar Q L ≤ L θ} := by
    intro θ hθ
    rw [mem_sublevelRiskSet_iff] at hθ
    rcases eq_or_lt_of_le hθ with heq | hlt
    · exact Or.inl heq
    · exact Or.inr (not_le.mpr hlt)
  calc
    Q (sublevelRiskSet L (deltaStar Q L))
        ≤ Q (minRiskLevelSet Q L ∪ {θ : M | ¬deltaStar Q L ≤ L θ}) := measure_mono hsub
    _ ≤ Q (minRiskLevelSet Q L) + Q {θ : M | ¬deltaStar Q L ≤ L θ} := measure_union_le _ _
    _ = Q (minRiskLevelSet Q L) := by rw [ae_iff.mp (ae_deltaStar_le hL0), add_zero]

/-- When `deltaStar Q L = 0` and `L` attains `0` on `M` with `∀ θ, 0 ≤ L θ`,
`minRiskLevelSet Q L` coincides with `ermMinimizerSet L`. -/
theorem minRiskLevelSet_eq_ermMinimizerSet {Q : Measure M} {L : M → ℝ}
    (hdelta : deltaStar Q L = 0) (hL0 : ∀ θ, 0 ≤ L θ) (h0 : ∃ θ₀ : M, L θ₀ = 0) :
    minRiskLevelSet Q L = ermMinimizerSet L := by
  ext θ
  simp only [mem_minRiskLevelSet_iff, hdelta, mem_ermMinimizerSet_iff]
  refine ⟨fun h θ' ↦ h.symm ▸ hL0 θ', fun h ↦ ?_⟩
  obtain ⟨θ₀, hθ₀⟩ := h0
  exact le_antisymm ((h θ₀).trans_eq hθ₀) (hL0 θ)

end MinimumEssentialRisk

section NormalizationDomains

variable {M : Type*} [MeasurableSpace M]

/-- Set $\mathcal{A}_{Q, z} \subseteq (0, \infty)$ of feasible Type-II regularization
parameters `lam` admitting a normalization shift `beta` satisfying `IsType2Param Q L lam beta`. -/
def type2LambdaSet (Q : Measure M) (L : M → ℝ) : Set ℝ :=
  {lam : ℝ | ∃ beta : ℝ, IsType2Param Q L lam beta}

/-- Defining formula for `MeasureTheory.type2LambdaSet`. -/
theorem type2LambdaSet_def (Q : Measure M) (L : M → ℝ) :
    type2LambdaSet Q L = {lam : ℝ | ∃ beta : ℝ, IsType2Param Q L lam beta} :=
  rfl

/-- Membership characterization for `MeasureTheory.type2LambdaSet`. -/
@[simp, grind =]
theorem mem_type2LambdaSet_iff {Q : Measure M} {L : M → ℝ} {lam : ℝ} :
    lam ∈ type2LambdaSet Q L ↔ ∃ beta : ℝ, IsType2Param Q L lam beta :=
  Iff.rfl

/-- Every feasible regularization parameter in `type2LambdaSet Q L` is strictly positive. -/
theorem type2LambdaSet_subset_Ioi_zero (Q : Measure M) (L : M → ℝ) :
    type2LambdaSet Q L ⊆ Set.Ioi 0 := by
  rintro lam ⟨beta, h⟩
  exact (isType2Param_iff.mp h).1

/-- `type2LambdaSet Q L` is bounded below by `0`. -/
theorem bddBelow_type2LambdaSet (Q : Measure M) (L : M → ℝ) :
    BddBelow (type2LambdaSet Q L) :=
  ⟨0, fun _ h ↦ (type2LambdaSet_subset_Ioi_zero Q L h).le⟩

/-- Set $\mathcal{C}_{Q, z} \subseteq \mathbb{R}$ of feasible shift parameters `beta`
admitting a regularization factor `lam` satisfying `IsType2Param Q L lam beta`. -/
def type2BetaSet (Q : Measure M) (L : M → ℝ) : Set ℝ :=
  {beta : ℝ | ∃ lam : ℝ, IsType2Param Q L lam beta}

/-- Defining formula for `MeasureTheory.type2BetaSet`. -/
theorem type2BetaSet_def (Q : Measure M) (L : M → ℝ) :
    type2BetaSet Q L = {beta : ℝ | ∃ lam : ℝ, IsType2Param Q L lam beta} :=
  rfl

/-- Membership characterization for `MeasureTheory.type2BetaSet`. -/
@[simp, grind =]
theorem mem_type2BetaSet_iff {Q : Measure M} {L : M → ℝ} {beta : ℝ} :
    beta ∈ type2BetaSet Q L ↔ ∃ lam : ℝ, IsType2Param Q L lam beta :=
  Iff.rfl

/-- Explicit inverse normalization function
$\bar{K}^{-1}_{Q, z}(\beta) = \left(\int \frac{1}{\beta + L_z(\theta)}\,dQ(\theta)\right)^{-1}$. -/
noncomputable def normFunInv (Q : Measure M) (L : M → ℝ) (beta : ℝ) : ℝ :=
  (∫ θ, (beta + L θ)⁻¹ ∂Q)⁻¹

/-- Defining formula for `MeasureTheory.normFunInv`. -/
theorem normFunInv_def (Q : Measure M) (L : M → ℝ) (beta : ℝ) :
    normFunInv Q L beta = (∫ θ, (beta + L θ)⁻¹ ∂Q)⁻¹ :=
  rfl

private lemma integral_pos_of_ae_pos {Q : Measure M}
    (hQ : Q ≠ 0) {f : M → ℝ} (hpos : ∀ᵐ θ ∂Q, 0 < f θ) (hint : Integrable f Q) :
    0 < ∫ θ, f θ ∂Q := by
  rw [integral_pos_iff_support_of_nonneg_ae (hpos.mono fun _ h ↦ h.le) hint]
  have hsupp_ae : ∀ᵐ θ ∂Q, θ ∈ Function.support f := hpos.mono fun _ h ↦ h.ne'
  have hcompl : Q (Function.support f)ᶜ = 0 := ae_iff.mp hsupp_ae
  by_contra hle
  have hzero : Q (Function.support f) = 0 := le_antisymm (not_lt.mp hle) bot_le
  have huniv : Q Set.univ = 0 := by
    refine le_antisymm ?_ bot_le
    calc
      Q Set.univ ≤ Q (Function.support f) + Q (Function.support f)ᶜ := by
        rw [← Set.union_compl_self (Function.support f)]
        exact measure_union_le _ _
      _ = 0 := by rw [hzero, hcompl, add_zero]
  exact hQ (Measure.measure_univ_eq_zero.mp huniv)

/-- Any feasible parameter pair `(lam, beta)` satisfies `lam = normFunInv Q L beta`. -/
theorem IsType2Param.lam_eq_normFunInv {Q : Measure M} {L : M → ℝ} {lam beta : ℝ}
    (h : IsType2Param Q L lam beta) : lam = normFunInv Q L beta := by
  obtain ⟨hlam, _, _, _, hint_eq⟩ := isType2Param_iff.mp h
  have hmul : lam * ∫ θ, (beta + L θ)⁻¹ ∂Q = 1 := by
    rw [← integral_const_mul]
    simpa only [div_eq_mul_inv] using hint_eq
  rw [normFunInv_def]
  exact eq_inv_of_mul_eq_one_left hmul

/-- Positivity of `normFunInv Q L beta` when `beta + L` is `Q`-a.e. positive and `(beta + L)⁻¹`
is `Q`-integrable. -/
theorem normFunInv_pos_of_integrable {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    {beta : ℝ} (hpos : ∀ᵐ θ ∂Q, 0 < beta + L θ)
    (hint : Integrable (fun θ ↦ (beta + L θ)⁻¹) Q) :
    0 < normFunInv Q L beta := by
  rw [normFunInv_def, inv_pos]
  exact integral_pos_of_ae_pos (NeZero.ne Q) (hpos.mono fun _ h ↦ inv_pos.mpr h) hint

/-- Constructing `IsType2Param Q L (normFunInv Q L beta) beta` from `Q`-a.e. positivity and
integrability of `(beta + L)⁻¹`. -/
theorem isType2Param_normFunInv {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hLm : AEMeasurable L Q) {beta : ℝ} (hpos : ∀ᵐ θ ∂Q, 0 < beta + L θ)
    (hint : Integrable (fun θ ↦ (beta + L θ)⁻¹) Q) :
    IsType2Param Q L (normFunInv Q L beta) beta := by
  have hlam_pos : 0 < normFunInv Q L beta := normFunInv_pos_of_integrable hpos hint
  refine isType2Param_iff.mpr ⟨hlam_pos, hLm, hpos, ?_, ?_⟩
  · simpa only [div_eq_mul_inv] using hint.const_mul (normFunInv Q L beta)
  · simp only [div_eq_mul_inv, integral_const_mul]
    rw [normFunInv_def] at hlam_pos ⊢
    exact inv_mul_cancel₀ (inv_pos.mp hlam_pos).ne'

/-- When `beta + L` is `Q`-a.e. positive and `(beta + L)⁻¹` is `Q`-integrable,
`normFunInv Q L beta` belongs to `type2LambdaSet Q L`. -/
theorem normFunInv_mem_type2LambdaSet {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hLm : AEMeasurable L Q) {beta : ℝ} (hpos : ∀ᵐ θ ∂Q, 0 < beta + L θ)
    (hint : Integrable (fun θ ↦ (beta + L θ)⁻¹) Q) :
    normFunInv Q L beta ∈ type2LambdaSet Q L :=
  ⟨beta, isType2Param_normFunInv hLm hpos hint⟩

/-- Exact characterization of `type2BetaSet Q L` via `Q`-a.e. positivity and integrability of
`(beta + L)⁻¹`. -/
theorem mem_type2BetaSet_iff_integrable {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hLm : AEMeasurable L Q) {beta : ℝ} :
    beta ∈ type2BetaSet Q L ↔
      (∀ᵐ θ ∂Q, 0 < beta + L θ) ∧ Integrable (fun θ ↦ (beta + L θ)⁻¹) Q := by
  constructor
  · rintro ⟨lam, h⟩
    obtain ⟨hlam, _, hpos, hint, _⟩ := isType2Param_iff.mp h
    refine ⟨hpos, ?_⟩
    have hinv : (fun θ ↦ (beta + L θ)⁻¹) = fun θ ↦ lam⁻¹ * (lam / (beta + L θ)) := by
      ext θ
      rw [div_eq_mul_inv, inv_mul_cancel_left₀ hlam.ne']
    rw [hinv]
    exact hint.const_mul lam⁻¹
  · rintro ⟨hpos, hint⟩
    exact ⟨normFunInv Q L beta, isType2Param_normFunInv hLm hpos hint⟩

/-- Under `AEMeasurable L Q` and `0 ≤ᵐ[Q] L`, `type2LambdaSet Q L` is nonempty. -/
theorem nonempty_type2LambdaSet {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) :
    (type2LambdaSet Q L).Nonempty := by
  have hpos : ∀ᵐ θ ∂Q, 0 < (1 : ℝ) + L θ := by
    filter_upwards [hL0] with θ hθ
    have h0 : 0 ≤ L θ := hθ
    linarith
  have hint : Integrable (fun θ ↦ ((1 : ℝ) + L θ)⁻¹) Q := by
    refine (integrable_const (1 : ℝ)).mono'
      ((aemeasurable_const.add hLm).inv.aestronglyMeasurable) ?_
    filter_upwards [hL0] with θ hθ
    have h0 : 0 ≤ L θ := hθ
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
    exact inv_le_one_of_one_le₀ (by linarith)
  exact ⟨normFunInv Q L 1, normFunInv_mem_type2LambdaSet hLm hpos hint⟩

/-- The Type-II normalization function $\bar{K}_{Q, z}(\lambda)$: assigns to each feasible
`lam ∈ type2LambdaSet Q L` its unique shift parameter `beta` satisfying `IsType2Param Q L lam beta`
(and defaults to `0` off `type2LambdaSet Q L`). -/
noncomputable def normFun (Q : Measure M) (L : M → ℝ) (lam : ℝ) : ℝ := by
  classical exact if h : lam ∈ type2LambdaSet Q L then h.choose else 0

/-- Defining formula for `MeasureTheory.normFun`. -/
theorem normFun_def (Q : Measure M) (L : M → ℝ) (lam : ℝ) :
    normFun Q L lam = by classical exact if h : lam ∈ type2LambdaSet Q L then h.choose else 0 :=
  rfl

/-- For every `lam ∈ type2LambdaSet Q L`, `(lam, normFun Q L lam)` satisfies `IsType2Param`. -/
theorem isType2Param_normFun {Q : Measure M} {L : M → ℝ} {lam : ℝ}
    (h : lam ∈ type2LambdaSet Q L) : IsType2Param Q L lam (normFun Q L lam) := by
  rw [normFun_def]
  split_ifs
  exact h.choose_spec

/-- For every `lam ∈ type2LambdaSet Q L`, `normFun Q L lam` lies in `type2BetaSet Q L`. -/
theorem normFun_mem_type2BetaSet {Q : Measure M} {L : M → ℝ} {lam : ℝ}
    (h : lam ∈ type2LambdaSet Q L) : normFun Q L lam ∈ type2BetaSet Q L :=
  ⟨lam, isType2Param_normFun h⟩

/-- Uniqueness of `normFun Q L lam` for any feasible parameter pair `IsType2Param Q L lam beta`. -/
theorem IsType2Param.eq_normFun {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    {lam beta : ℝ} (h : IsType2Param Q L lam beta) : beta = normFun Q L lam :=
  h.beta_eq (isType2Param_normFun ⟨beta, h⟩)

/-- Equivalence characterizing `IsType2Param Q L lam beta` in terms of `type2LambdaSet` and
`normFun`. -/
theorem isType2Param_iff_mem_and_eq {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    {lam beta : ℝ} :
    IsType2Param Q L lam beta ↔ lam ∈ type2LambdaSet Q L ∧ beta = normFun Q L lam :=
  ⟨fun h ↦ ⟨⟨beta, h⟩, h.eq_normFun⟩, by rintro ⟨hmem, rfl⟩; exact isType2Param_normFun hmem⟩

/-- Left-inverse identity `normFun Q L (normFunInv Q L beta) = beta` on `type2BetaSet Q L`. -/
@[simp]
theorem normFun_normFunInv {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ} {beta : ℝ}
    (h : beta ∈ type2BetaSet Q L) : normFun Q L (normFunInv Q L beta) = beta := by
  obtain ⟨lam, hlam⟩ := h
  have hlam_eq : lam = normFunInv Q L beta := hlam.lam_eq_normFunInv
  rw [← hlam_eq]
  exact hlam.eq_normFun.symm

/-- Right-inverse identity `normFunInv Q L (normFun Q L lam) = lam` on `type2LambdaSet Q L`. -/
@[simp]
theorem normFunInv_normFun {Q : Measure M} {L : M → ℝ} {lam : ℝ}
    (h : lam ∈ type2LambdaSet Q L) : normFunInv Q L (normFun Q L lam) = lam :=
  (isType2Param_normFun h).lam_eq_normFunInv.symm

/-- Canonical Type-II ERM-RER optimal probability measure
$\bar{P}^{(Q)}_{z, \lambda} = \mathrm{type2Measure}\,Q\,L\,\lambda\,(\bar{K}_{Q, z}(\lambda))$. -/
noncomputable def type2Optimal (Q : Measure M) (L : M → ℝ) (lam : ℝ) : Measure M :=
  type2Measure Q L lam (normFun Q L lam)

/-- Defining formula for `MeasureTheory.type2Optimal`. -/
theorem type2Optimal_def (Q : Measure M) (L : M → ℝ) (lam : ℝ) :
    type2Optimal Q L lam = type2Measure Q L lam (normFun Q L lam) :=
  rfl

/-- Any `type2Measure Q L lam beta` with feasible parameters `(lam, beta)` equals
`type2Optimal Q L lam`. -/
theorem IsType2Param.type2Measure_eq_type2Optimal {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {lam beta : ℝ} (h : IsType2Param Q L lam beta) :
    type2Measure Q L lam beta = type2Optimal Q L lam := by
  rw [type2Optimal_def, ← h.eq_normFun]

/-- For `lam ∈ type2LambdaSet Q L`, `type2Optimal Q L lam` is a probability measure. -/
theorem isProbabilityMeasure_type2Optimal {Q : Measure M} {L : M → ℝ} {lam : ℝ}
    (h : lam ∈ type2LambdaSet Q L) : IsProbabilityMeasure (type2Optimal Q L lam) :=
  isProbabilityMeasure_type2Measure (isType2Param_normFun h)

/-- For `lam ∈ type2LambdaSet Q L`, `type2Optimal Q L lam ∈ circleSet Q`. -/
theorem type2Optimal_mem_circleSet {Q : Measure M} {L : M → ℝ} {lam : ℝ}
    (h : lam ∈ type2LambdaSet Q L) : type2Optimal Q L lam ∈ circleSet Q :=
  type2Measure_mem_circleSet (isType2Param_normFun h)

/-- For `lam ∈ type2LambdaSet Q L`, `type2Optimal Q L lam ∈ triangleDownSet Q`. -/
theorem type2Optimal_mem_triangleDownSet {Q : Measure M} {L : M → ℝ} {lam : ℝ}
    (h : lam ∈ type2LambdaSet Q L) : type2Optimal Q L lam ∈ triangleDownSet Q :=
  type2Measure_mem_triangleDownSet (isType2Param_normFun h)

/-- `Q`-a.e. Radon-Nikodym derivative formula for `type2Optimal Q L lam`. -/
theorem rnDeriv_type2Optimal {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hLm : AEMeasurable L Q) (lam : ℝ) :
    (type2Optimal Q L lam).rnDeriv Q =ᵐ[Q] type2Density L lam (normFun Q L lam) :=
  rnDeriv_type2Measure hLm lam (normFun Q L lam)

/-- Real-valued Radon-Nikodym derivative formula for `type2Optimal Q L lam` when
`lam ∈ type2LambdaSet Q L`. -/
theorem toReal_rnDeriv_type2Optimal {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    {lam : ℝ} (h : lam ∈ type2LambdaSet Q L) :
    (fun θ ↦ ((type2Optimal Q L lam).rnDeriv Q θ).toReal) =ᵐ[Q]
      fun θ ↦ lam / (normFun Q L lam + L θ) :=
  toReal_rnDeriv_type2Measure (isType2Param_normFun h)

/-- Topological support of `type2Optimal Q L lam` coincides with `Q.support` for
`lam ∈ type2LambdaSet Q L`. -/
theorem support_type2Optimal_eq [TopologicalSpace M] {Q : Measure M} {L : M → ℝ} {lam : ℝ}
    (h : lam ∈ type2LambdaSet Q L) :
    (type2Optimal Q L lam).support = Q.support :=
  support_type2Measure_eq (isType2Param_normFun h)

/-- Threshold regularization parameter $\lambda^\star_{Q, z} = \inf \mathcal{A}_{Q, z}$. -/
noncomputable def lambdaStar (Q : Measure M) (L : M → ℝ) : ℝ :=
  sInf (type2LambdaSet Q L)

/-- Defining formula for `MeasureTheory.lambdaStar`. -/
theorem lambdaStar_def (Q : Measure M) (L : M → ℝ) :
    lambdaStar Q L = sInf (type2LambdaSet Q L) :=
  rfl

/-- The threshold regularization parameter `lambdaStar Q L` is nonnegative. -/
theorem lambdaStar_nonneg (Q : Measure M) (L : M → ℝ) : 0 ≤ lambdaStar Q L := by
  rw [lambdaStar_def]
  exact Real.sInf_nonneg fun _ h ↦ (type2LambdaSet_subset_Ioi_zero Q L h).le

/-- Boundary reciprocal integral
$\int \frac{1}{L_z(\theta) - \delta^\star_{Q, z}}\,dQ(\theta)$ in `ℝ≥0∞`. -/
noncomputable def invBoundaryLIntegral (Q : Measure M) (L : M → ℝ) : ℝ≥0∞ :=
  ∫⁻ θ, (ENNReal.ofReal (L θ - deltaStar Q L))⁻¹ ∂Q

/-- Defining formula for `MeasureTheory.invBoundaryLIntegral`. -/
theorem invBoundaryLIntegral_def (Q : Measure M) (L : M → ℝ) :
    invBoundaryLIntegral Q L = ∫⁻ θ, (ENNReal.ofReal (L θ - deltaStar Q L))⁻¹ ∂Q :=
  rfl

/-- Characterization of finiteness of `invBoundaryLIntegral Q L` in terms of `Q`-a.e. strict
inequality `deltaStar Q L < L θ` and integrability of `(L θ - deltaStar Q L)⁻¹`. -/
theorem invBoundaryLIntegral_lt_top_iff {Q : Measure M} {L : M → ℝ} (hLm : AEMeasurable L Q) :
    invBoundaryLIntegral Q L < ⊤ ↔
      (∀ᵐ θ ∂Q, deltaStar Q L < L θ) ∧ Integrable (fun θ ↦ (L θ - deltaStar Q L)⁻¹) Q := by
  have hmeas : AEMeasurable (fun θ ↦ (ENNReal.ofReal (L θ - deltaStar Q L))⁻¹) Q :=
    (hLm.sub_const _).ennreal_ofReal.inv
  constructor
  · intro hlt
    have hae_top : ∀ᵐ θ ∂Q, (ENNReal.ofReal (L θ - deltaStar Q L))⁻¹ < ⊤ :=
      ae_lt_top' hmeas hlt.ne
    have hpos : ∀ᵐ θ ∂Q, deltaStar Q L < L θ := by
      filter_upwards [hae_top] with θ hθ
      rw [ENNReal.inv_lt_top, ENNReal.ofReal_pos, sub_pos] at hθ
      exact hθ
    have hcongr : (fun θ ↦ (ENNReal.ofReal (L θ - deltaStar Q L))⁻¹) =ᵐ[Q]
        fun θ ↦ ENNReal.ofReal (L θ - deltaStar Q L)⁻¹ := by
      filter_upwards [hpos] with θ hθ
      exact (ENNReal.ofReal_inv_of_pos (sub_pos.mpr hθ)).symm
    have hlin_ne : ∫⁻ θ, ENNReal.ofReal (L θ - deltaStar Q L)⁻¹ ∂Q ≠ ⊤ := by
      rw [← lintegral_congr_ae hcongr, ← invBoundaryLIntegral_def]
      exact hlt.ne
    refine ⟨hpos, (lintegral_ofReal_ne_top_iff_integrable
      ((hLm.sub_const _).inv.aestronglyMeasurable)
      (hpos.mono fun _ h ↦ inv_nonneg.mpr (sub_pos.mpr h).le)).mp hlin_ne⟩
  · rintro ⟨hpos, hint⟩
    have hcongr : (fun θ ↦ (ENNReal.ofReal (L θ - deltaStar Q L))⁻¹) =ᵐ[Q]
        fun θ ↦ ENNReal.ofReal (L θ - deltaStar Q L)⁻¹ := by
      filter_upwards [hpos] with θ hθ
      exact (ENNReal.ofReal_inv_of_pos (sub_pos.mpr hθ)).symm
    rw [invBoundaryLIntegral_def, lintegral_congr_ae hcongr, lt_top_iff_ne_top]
    exact (lintegral_ofReal_ne_top_iff_integrable
      ((hLm.sub_const _).inv.aestronglyMeasurable)
      (hpos.mono fun _ h ↦ inv_nonneg.mpr (sub_pos.mpr h).le)).mpr hint

/-- Characterization of finiteness of `invBoundaryLIntegral Q L` for `Q`-a.e. nonnegative `L`
in terms of `Q (minRiskLevelSet Q L) = 0` and integrability of `(L θ - deltaStar Q L)⁻¹`. -/
theorem invBoundaryLIntegral_lt_top_iff_measure_zero {Q : Measure M} {L : M → ℝ}
    (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) :
    invBoundaryLIntegral Q L < ⊤ ↔
      Q (minRiskLevelSet Q L) = 0 ∧ Integrable (fun θ ↦ (L θ - deltaStar Q L)⁻¹) Q := by
  rw [invBoundaryLIntegral_lt_top_iff hLm]
  have hae : (∀ᵐ θ ∂Q, deltaStar Q L < L θ) ↔ Q (minRiskLevelSet Q L) = 0 := by
    constructor
    · intro hlt
      have hne : ∀ᵐ θ ∂Q, L θ ≠ deltaStar Q L := hlt.mono fun _ h ↦ h.ne'
      rw [minRiskLevelSet_def]
      simpa only [ae_iff, not_ne_iff] using hne
    · intro hnull
      have hne : ∀ᵐ θ ∂Q, L θ ≠ deltaStar Q L := by
        rw [ae_iff]
        simpa only [not_ne_iff, ← minRiskLevelSet_def] using hnull
      filter_upwards [ae_deltaStar_le hL0, hne] with θ hle hneq
      exact lt_of_le_of_ne hle hneq.symm
  rw [hae]

end NormalizationDomains

section NormalizationRegularity

variable {M : Type*} [MeasurableSpace M]

/-- The explicit inverse normalization map `normFunInv Q L` is strictly increasing on
`type2BetaSet Q L`. -/
theorem strictMonoOn_normFunInv {Q : Measure M} [IsProbabilityMeasure Q] (L : M → ℝ) :
    StrictMonoOn (normFunInv Q L) (type2BetaSet Q L) := by
  intro b₁ hb₁ b₂ hb₂ hlt
  obtain ⟨lam₁, h₁⟩ := hb₁
  obtain ⟨lam₂, h₂⟩ := hb₂
  have hLm : AEMeasurable L Q := (isType2Param_iff.mp h₁).2.1
  obtain ⟨hpos₁, hint₁⟩ := (mem_type2BetaSet_iff_integrable hLm).mp ⟨lam₁, h₁⟩
  obtain ⟨hpos₂, hint₂⟩ := (mem_type2BetaSet_iff_integrable hLm).mp ⟨lam₂, h₂⟩
  have hint₂_pos : 0 < ∫ θ, (b₂ + L θ)⁻¹ ∂Q :=
    integral_pos_of_ae_pos (NeZero.ne Q) (hpos₂.mono fun _ h ↦ inv_pos.mpr h) hint₂
  have hdiff_pos : 0 < ∫ θ, ((b₁ + L θ)⁻¹ - (b₂ + L θ)⁻¹) ∂Q := by
    refine integral_pos_of_ae_pos (NeZero.ne Q) ?_ (hint₁.sub hint₂)
    filter_upwards [hpos₁] with θ hθ
    exact sub_pos.mpr (inv_strictAnti₀ hθ (by linarith))
  rw [integral_sub hint₁ hint₂, sub_pos] at hdiff_pos
  rw [normFunInv_def, normFunInv_def]
  exact inv_strictAnti₀ hint₂_pos hdiff_pos

/-- The explicit inverse normalization map `normFunInv Q L` is continuous on
`type2BetaSet Q L`. -/
theorem continuousOn_normFunInv {Q : Measure M} [IsProbabilityMeasure Q] (L : M → ℝ) :
    ContinuousOn (normFunInv Q L) (type2BetaSet Q L) := by
  intro b hb
  obtain ⟨lam, hlam⟩ := hb
  obtain ⟨hlam_pos, hLm, hpos_b, _, _⟩ := isType2Param_iff.mp hlam
  have hmem_b : b ∈ type2BetaSet Q L := ⟨lam, hlam⟩
  have hint_tendsto :
      Tendsto (fun γ ↦ ∫ θ, (γ + L θ)⁻¹ ∂Q) (𝓝[type2BetaSet Q L] b)
        (𝓝 (∫ θ, (b + L θ)⁻¹ ∂Q)) := by
    have hmeas : ∀ᶠ γ in 𝓝[type2BetaSet Q L] b,
        AEStronglyMeasurable (fun θ ↦ (γ + L θ)⁻¹) Q :=
      Eventually.of_forall fun γ ↦ (aemeasurable_const.add hLm).inv.aestronglyMeasurable
    have hlim : ∀ᵐ θ ∂Q,
        Tendsto (fun γ ↦ (γ + L θ)⁻¹) (𝓝[type2BetaSet Q L] b) (𝓝 (b + L θ)⁻¹) := by
      filter_upwards [hpos_b] with θ hθ
      have hcont : ContinuousAt (fun γ ↦ (γ + L θ)⁻¹) b :=
        (continuousAt_id.add continuousAt_const).inv₀ hθ.ne'
      exact hcont.continuousWithinAt
    by_cases hlt : ∃ b₀ ∈ type2BetaSet Q L, b₀ < b
    · obtain ⟨b₀, hb₀, hb₀b⟩ := hlt
      obtain ⟨hpos₀, hint₀⟩ := (mem_type2BetaSet_iff_integrable hLm).mp hb₀
      refine tendsto_integral_filter_of_dominated_convergence (fun θ ↦ (b₀ + L θ)⁻¹)
        hmeas ?_ hint₀ hlim
      have hmem_nhds : type2BetaSet Q L ∩ Set.Ici b₀ ∈ 𝓝[type2BetaSet Q L] b :=
        inter_mem_nhdsWithin (type2BetaSet Q L) (Ici_mem_nhds hb₀b)
      refine eventually_of_mem hmem_nhds fun γ ⟨_, hγ⟩ ↦ ?_
      have hb₀γ : b₀ ≤ γ := hγ
      filter_upwards [hpos₀] with θ hθ
      have hle : b₀ + L θ ≤ γ + L θ := by linarith
      have hposγ : 0 < γ + L θ := hθ.trans_le hle
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hposγ.le)]
      exact inv_anti₀ hθ hle
    · push Not at hlt
      obtain ⟨_, hint_b⟩ := (mem_type2BetaSet_iff_integrable hLm).mp hmem_b
      refine tendsto_integral_filter_of_dominated_convergence (fun θ ↦ (b + L θ)⁻¹)
        hmeas ?_ hint_b hlim
      refine eventually_nhdsWithin_of_forall fun γ hγ ↦ ?_
      filter_upwards [hpos_b] with θ hθ
      have hle : b + L θ ≤ γ + L θ := by linarith [hlt γ hγ]
      have hposγ : 0 < γ + L θ := hθ.trans_le hle
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hposγ.le)]
      exact inv_anti₀ hθ hle
  have hne : ∫ θ, (b + L θ)⁻¹ ∂Q ≠ 0 := by
    have heq : (∫ θ, (b + L θ)⁻¹ ∂Q)⁻¹ = lam := by
      rw [← normFunInv_def]
      exact hlam.lam_eq_normFunInv.symm
    intro hzero
    rw [hzero, inv_zero] at heq
    exact hlam_pos.ne heq
  exact hint_tendsto.inv₀ hne

/-- The normalization function `normFun Q L` is strictly increasing on `type2LambdaSet Q L`. -/
theorem strictMonoOn_normFun {Q : Measure M} [IsProbabilityMeasure Q] (L : M → ℝ) :
    StrictMonoOn (normFun Q L) (type2LambdaSet Q L) := by
  intro lam₁ h₁ lam₂ h₂ hlt
  by_contra! hle
  have hmono := (strictMonoOn_normFunInv L).monotoneOn
    (normFun_mem_type2BetaSet h₂) (normFun_mem_type2BetaSet h₁) hle
  rw [normFunInv_normFun h₂, normFunInv_normFun h₁] at hmono
  exact hlt.not_ge hmono

/-- Order isomorphism between `type2LambdaSet Q L` ($\mathcal{A}_{Q, z}$) and
`type2BetaSet Q L` ($\mathcal{C}_{Q, z}$) witnessed by `normFun Q L` and `normFunInv Q L`. -/
noncomputable def normFunOrderIso (Q : Measure M) [IsProbabilityMeasure Q] (L : M → ℝ) :
    type2LambdaSet Q L ≃o type2BetaSet Q L where
  toFun lam := ⟨normFun Q L lam.1, normFun_mem_type2BetaSet lam.2⟩
  invFun beta := ⟨normFunInv Q L beta.1, by
    obtain ⟨lam, hlam⟩ := beta.2
    exact hlam.lam_eq_normFunInv ▸ ⟨beta.1, hlam⟩⟩
  left_inv lam := Subtype.ext (normFunInv_normFun lam.2)
  right_inv beta := Subtype.ext (normFun_normFunInv beta.2)
  map_rel_iff' := by
    intro a b
    exact (strictMonoOn_normFun L).le_iff_le a.2 b.2

/-- Application formula for `MeasureTheory.normFunOrderIso`. -/
@[simp]
theorem normFunOrderIso_apply (Q : Measure M) [IsProbabilityMeasure Q] (L : M → ℝ)
    (lam : type2LambdaSet Q L) :
    ((normFunOrderIso Q L lam : type2BetaSet Q L) : ℝ) = normFun Q L lam :=
  rfl

/-- Inverse application formula for `MeasureTheory.normFunOrderIso`. -/
@[simp]
theorem normFunOrderIso_symm_apply (Q : Measure M) [IsProbabilityMeasure Q] (L : M → ℝ)
    (beta : type2BetaSet Q L) :
    (((normFunOrderIso Q L).symm beta : type2LambdaSet Q L) : ℝ) = normFunInv Q L beta :=
  rfl

/-- `type2BetaSet Q L` is order-connected. -/
theorem ordConnected_type2BetaSet (Q : Measure M) (L : M → ℝ) :
    (type2BetaSet Q L).OrdConnected := by
  refine ⟨fun b₁ hb₁ b₃ hb₃ b₂ hb₂ ↦ ?_⟩
  obtain ⟨lam₁, h₁⟩ := hb₁
  obtain ⟨hlam₁, hLm, hpos₁, hint₁, _⟩ := isType2Param_iff.mp h₁
  have hpos₂ : ∀ᵐ θ ∂Q, 0 < b₂ + L θ :=
    hpos₁.mono fun θ hθ ↦ hθ.trans_le (by linarith [hb₂.1])
  have hint₁' : Integrable (fun θ ↦ (b₁ + L θ)⁻¹) Q := by
    have hinv : (fun θ ↦ (b₁ + L θ)⁻¹) = fun θ ↦ lam₁⁻¹ * (lam₁ / (b₁ + L θ)) := by
      ext θ
      rw [div_eq_mul_inv, inv_mul_cancel_left₀ hlam₁.ne']
    rw [hinv]
    exact hint₁.const_mul lam₁⁻¹
  have hint₂ : Integrable (fun θ ↦ (b₂ + L θ)⁻¹) Q := by
    refine hint₁'.mono' ((aemeasurable_const.add hLm).inv.aestronglyMeasurable) ?_
    filter_upwards [hpos₁] with θ hθ
    have hle : b₁ + L θ ≤ b₂ + L θ := by linarith [hb₂.1]
    have hposθ : 0 < b₂ + L θ := hθ.trans_le hle
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hposθ.le)]
    exact inv_anti₀ hθ hle
  have hne_zero : Q ≠ 0 := by
    intro hq
    have h1 := (isType2Param_iff.mp h₁).2.2.2.2
    rw [hq, integral_zero_measure] at h1
    exact one_ne_zero h1.symm
  have hlam₂_pos : 0 < normFunInv Q L b₂ := by
    rw [normFunInv_def, inv_pos]
    exact integral_pos_of_ae_pos hne_zero (hpos₂.mono fun _ h ↦ inv_pos.mpr h) hint₂
  refine ⟨normFunInv Q L b₂, isType2Param_iff.mpr ⟨hlam₂_pos, hLm, hpos₂, ?_, ?_⟩⟩
  · simpa only [div_eq_mul_inv] using hint₂.const_mul (normFunInv Q L b₂)
  · simp only [div_eq_mul_inv, integral_const_mul]
    rw [normFunInv_def] at hlam₂_pos ⊢
    exact inv_mul_cancel₀ (inv_pos.mp hlam₂_pos).ne'

/-- `type2LambdaSet Q L` is order-connected when `Q` is a probability measure. -/
theorem ordConnected_type2LambdaSet (Q : Measure M) [IsProbabilityMeasure Q] (L : M → ℝ) :
    (type2LambdaSet Q L).OrdConnected := by
  refine ⟨fun lam₁ h₁ lam₃ h₃ lam₂ h₂ ↦ ?_⟩
  have hb₁₃ : normFun Q L lam₁ ≤ normFun Q L lam₃ :=
    (strictMonoOn_normFun L).monotoneOn h₁ h₃ (h₂.1.trans h₂.2)
  have hsub : Set.Icc (normFun Q L lam₁) (normFun Q L lam₃) ⊆ type2BetaSet Q L :=
    (ordConnected_type2BetaSet Q L).out (normFun_mem_type2BetaSet h₁) (normFun_mem_type2BetaSet h₃)
  have hcont : ContinuousOn (normFunInv Q L) (Set.Icc (normFun Q L lam₁) (normFun Q L lam₃)) :=
    (continuousOn_normFunInv L).mono hsub
  have hmem_val : lam₂ ∈ Set.Icc (normFunInv Q L (normFun Q L lam₁))
      (normFunInv Q L (normFun Q L lam₃)) := by
    simpa only [normFunInv_normFun h₁, normFunInv_normFun h₃] using h₂
  obtain ⟨b₂, hb₂, hfb₂⟩ := intermediate_value_Icc hb₁₃ hcont hmem_val
  have hb₂_mem : b₂ ∈ type2BetaSet Q L := hsub hb₂
  obtain ⟨lam', hlam'⟩ := hb₂_mem
  rw [← hfb₂, ← hlam'.lam_eq_normFunInv]
  exact ⟨b₂, hlam'⟩

/-- The normalization function `normFun Q L` is continuous on `type2LambdaSet Q L`. -/
theorem continuousOn_normFun {Q : Measure M} [IsProbabilityMeasure Q] (L : M → ℝ) :
    ContinuousOn (normFun Q L) (type2LambdaSet Q L) := by
  have _ : (type2LambdaSet Q L).OrdConnected := ordConnected_type2LambdaSet Q L
  have _ : (type2BetaSet Q L).OrdConnected := ordConnected_type2BetaSet Q L
  exact continuousOn_iff_continuous_domRestrict.mpr
    (continuous_subtype_val.comp (normFunOrderIso Q L).continuous)

end NormalizationRegularity

section DomainCharacterization

variable {M : Type*} [MeasurableSpace M]

/-- Every shift parameter `beta ∈ type2BetaSet Q L` satisfies `-deltaStar Q L ≤ beta`. -/
theorem type2BetaSet_subset_Ici_neg_deltaStar {Q : Measure M} [IsProbabilityMeasure Q]
    (L : M → ℝ) :
    type2BetaSet Q L ⊆ Set.Ici (-deltaStar Q L) := by
  intro beta ⟨lam, h⟩
  have hpos : ∀ᵐ θ ∂Q, 0 < beta + L θ := (isType2Param_iff.mp h).2.2.1
  rw [Set.mem_Ici]
  by_contra! hlt
  have hne : Q (sublevelRiskSet L (-beta)) ≠ 0 :=
    measure_sublevelRiskSet_ne_zero_of_deltaStar_lt (by linarith)
  have hnull : Q (sublevelRiskSet L (-beta)) = 0 := by
    refine measure_mono_null (fun θ hθ ↦ ?_) (ae_iff.mp hpos)
    rw [mem_sublevelRiskSet_iff] at hθ
    exact not_lt.mpr (by linarith)
  exact hne hnull

/-- Every shift parameter strictly above `-deltaStar Q L` belongs to `type2BetaSet Q L`
whenever `L` is `Q`-a.e. nonnegative measurable. -/
theorem Ioi_neg_deltaStar_subset_type2BetaSet {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) :
    Set.Ioi (-deltaStar Q L) ⊆ type2BetaSet Q L := by
  intro beta hbeta
  rw [Set.mem_Ioi] at hbeta
  have hbd : 0 < beta + deltaStar Q L := by linarith
  have hpos : ∀ᵐ θ ∂Q, 0 < beta + L θ :=
    (ae_deltaStar_le hL0).mono fun θ hθ ↦ by linarith
  have hint : Integrable (fun θ ↦ (beta + L θ)⁻¹) Q := by
    refine (integrable_const (beta + deltaStar Q L)⁻¹).mono'
      ((aemeasurable_const.add hLm).inv.aestronglyMeasurable) ?_
    filter_upwards [ae_deltaStar_le hL0] with θ hθ
    have hle : beta + deltaStar Q L ≤ beta + L θ := by linarith
    have hposθ : 0 < beta + L θ := hbd.trans_le hle
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hposθ.le)]
    exact inv_anti₀ hbd hle
  exact (mem_type2BetaSet_iff_integrable hLm).mpr ⟨hpos, hint⟩

/-- When `invBoundaryLIntegral Q L < ⊤`, `type2BetaSet Q L` is the closed ray
`Set.Ici (-deltaStar Q L)`. -/
theorem type2BetaSet_eq_Ici_of_lt_top {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) (hfin : invBoundaryLIntegral Q L < ⊤) :
    type2BetaSet Q L = Set.Ici (-deltaStar Q L) := by
  refine Set.Subset.antisymm (type2BetaSet_subset_Ici_neg_deltaStar L) fun beta hbeta ↦ ?_
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hbeta) with rfl | hlt
  · obtain ⟨hpos, hint⟩ := (invBoundaryLIntegral_lt_top_iff hLm).mp hfin
    refine (mem_type2BetaSet_iff_integrable hLm).mpr ⟨?_, ?_⟩
    · filter_upwards [hpos] with θ hθ
      linarith
    · simpa only [neg_add_eq_sub, sub_eq_add_neg] using hint.congr (Eventually.of_forall fun θ ↦ by
        simp [sub_eq_add_neg])
  · exact Ioi_neg_deltaStar_subset_type2BetaSet hLm hL0 hlt

/-- When `invBoundaryLIntegral Q L = ⊤`, `type2BetaSet Q L` is the open ray
`Set.Ioi (-deltaStar Q L)`. -/
theorem type2BetaSet_eq_Ioi_of_eq_top {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) (htop : invBoundaryLIntegral Q L = ⊤) :
    type2BetaSet Q L = Set.Ioi (-deltaStar Q L) := by
  refine Set.Subset.antisymm ?_ (Ioi_neg_deltaStar_subset_type2BetaSet hLm hL0)
  intro beta hbeta
  have hle : -deltaStar Q L ≤ beta := type2BetaSet_subset_Ici_neg_deltaStar L hbeta
  refine lt_of_le_of_ne hle ?_
  rintro rfl
  obtain ⟨hpos, hint⟩ := (mem_type2BetaSet_iff_integrable hLm).mp hbeta
  have hlt : invBoundaryLIntegral Q L < ⊤ := by
    refine (invBoundaryLIntegral_lt_top_iff hLm).mpr ⟨?_, ?_⟩
    · filter_upwards [hpos] with θ hθ
      linarith
    · simpa only [sub_eq_add_neg, add_comm] using hint
  rw [htop] at hlt
  exact lt_irrefl _ hlt

/-- Exact dichotomy for `type2BetaSet Q L` ($\mathcal{C}_{Q, z}$). -/
theorem type2BetaSet_eq {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) :
    type2BetaSet Q L =
      by classical exact if invBoundaryLIntegral Q L < ⊤ then Set.Ici (-deltaStar Q L)
        else Set.Ioi (-deltaStar Q L) := by
  classical
  split_ifs with hfin
  · exact type2BetaSet_eq_Ici_of_lt_top hLm hL0 hfin
  · exact type2BetaSet_eq_Ioi_of_eq_top hLm hL0 (top_le_iff.mp (not_lt.mp hfin))

private lemma type2LambdaSet_eq_image_normFunInv {Q : Measure M} (L : M → ℝ) :
    type2LambdaSet Q L = normFunInv Q L '' type2BetaSet Q L := by
  ext lam
  constructor
  · intro hlam
    exact ⟨normFun Q L lam, normFun_mem_type2BetaSet hlam, normFunInv_normFun hlam⟩
  · rintro ⟨beta, ⟨lam', hlam'⟩, rfl⟩
    rw [← hlam'.lam_eq_normFunInv]
    exact ⟨beta, hlam'⟩

private lemma tendsto_normFunInv_atTop {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) :
    Tendsto (normFunInv Q L) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with beta hbeta
  have hmem : beta ∈ type2BetaSet Q L :=
    Ioi_neg_deltaStar_subset_type2BetaSet hLm hL0
      (lt_of_le_of_lt (neg_nonpos.mpr (deltaStar_nonneg Q L)) hbeta)
  obtain ⟨hpos, hint⟩ := (mem_type2BetaSet_iff_integrable hLm).mp hmem
  have hint_pos : 0 < ∫ θ, (beta + L θ)⁻¹ ∂Q :=
    integral_pos_of_ae_pos (NeZero.ne Q) (hpos.mono fun _ h ↦ inv_pos.mpr h) hint
  have hint_le : ∫ θ, (beta + L θ)⁻¹ ∂Q ≤ beta⁻¹ := by
    calc
      ∫ θ, (beta + L θ)⁻¹ ∂Q ≤ ∫ _, beta⁻¹ ∂Q := by
        refine integral_mono_ae hint (integrable_const _) ?_
        filter_upwards [hL0] with θ hθ
        have h0 : 0 ≤ L θ := hθ
        exact inv_anti₀ hbeta (by linarith)
      _ = beta⁻¹ := by simp
  rw [normFunInv_def]
  exact (inv_inv beta).symm.trans_le (inv_anti₀ hint_pos hint_le)

private lemma tendsto_normFunInv_nhdsGT_neg_deltaStar_of_eq_top {Q : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L)
    (htop : invBoundaryLIntegral Q L = ⊤) :
    Tendsto (normFunInv Q L) (𝓝[>] (-deltaStar Q L)) (𝓝 0) := by
  let g : ℕ → M → ℝ≥0∞ := fun n θ ↦
    (ENNReal.ofReal ((-deltaStar Q L + (n + 1 : ℝ)⁻¹) + L θ))⁻¹
  have hg_meas : ∀ n, AEMeasurable (g n) Q := fun n ↦
    (aemeasurable_const.add hLm).ennreal_ofReal.inv
  have hg_mono : ∀ᵐ θ ∂Q, Monotone fun n ↦ g n θ := by
    filter_upwards [ae_deltaStar_le hL0] with θ _ i j hij
    dsimp only [g]
    refine ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal ?_)
    have hinv : ((j : ℝ) + 1)⁻¹ ≤ ((i : ℝ) + 1)⁻¹ := by gcongr
    linarith
  have hg_tendsto : ∀ᵐ θ ∂Q,
      Tendsto (fun n ↦ g n θ) atTop (𝓝 ((ENNReal.ofReal (L θ - deltaStar Q L))⁻¹)) := by
    filter_upwards [ae_deltaStar_le hL0] with θ _
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hinner : Tendsto (fun n : ℕ ↦ (-deltaStar Q L + ((n : ℝ) + 1)⁻¹) + L θ) atTop
        (𝓝 (L θ - deltaStar Q L)) := by
      have hadd := ((tendsto_const_nhds (x := -deltaStar Q L)).add h0).add
        (tendsto_const_nhds (x := L θ))
      simpa only [add_zero, zero_add, sub_eq_add_neg, add_comm] using hadd
    exact tendsto_inv_iff.mpr ((ENNReal.continuous_ofReal.tendsto _).comp hinner)
  have hlin_top : Tendsto (fun n ↦ ∫⁻ θ, g n θ ∂Q) atTop (𝓝 (⊤ : ℝ≥0∞)) := by
    simpa only [← invBoundaryLIntegral_def, htop] using
      lintegral_tendsto_of_tendsto_of_monotone hg_meas hg_mono hg_tendsto
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((ENNReal.tendsto_nhds_top_iff_nnreal.mp hlin_top) (Real.toNNReal ε⁻¹))
  have hN' : ENNReal.ofReal ε⁻¹ < ∫⁻ θ, g N θ ∂Q := hN N le_rfl
  have hmem : Set.Ioo (-deltaStar Q L) (-deltaStar Q L + (N + 1 : ℝ)⁻¹) ∈
      𝓝[>] (-deltaStar Q L) :=
    Ioo_mem_nhdsGT (lt_add_of_pos_right _ (by positivity))
  refine eventually_of_mem hmem fun beta ⟨hlo, hhi⟩ ↦ ?_
  have hmem_beta : beta ∈ type2BetaSet Q L := Ioi_neg_deltaStar_subset_type2BetaSet hLm hL0 hlo
  obtain ⟨hpos_b, hint_b⟩ := (mem_type2BetaSet_iff_integrable hLm).mp hmem_beta
  have hlin_eq : ENNReal.ofReal (∫ θ, (beta + L θ)⁻¹ ∂Q) =
      ∫⁻ θ, (ENNReal.ofReal (beta + L θ))⁻¹ ∂Q := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_b (hpos_b.mono fun _ h ↦ inv_nonneg.mpr h.le)]
    refine lintegral_congr_ae ?_
    filter_upwards [hpos_b] with θ hθ
    exact ENNReal.ofReal_inv_of_pos hθ
  have hlin_lt : ENNReal.ofReal ε⁻¹ < ENNReal.ofReal (∫ θ, (beta + L θ)⁻¹ ∂Q) := by
    refine hN'.trans_le ?_
    rw [hlin_eq]
    refine lintegral_mono_ae ?_
    filter_upwards [hpos_b] with θ _
    dsimp only [g]
    exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (by linarith))
  have hint_gt : ε⁻¹ < ∫ θ, (beta + L θ)⁻¹ ∂Q :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (inv_nonneg.mpr hε.le)).mp hlin_lt
  have hlam_pos : 0 < normFunInv Q L beta := normFunInv_pos_of_integrable hpos_b hint_b
  have hlam_lt : normFunInv Q L beta < ε := by
    rw [normFunInv_def]
    exact (inv_lt_comm₀ ((inv_pos.mpr hε).trans hint_gt) hε).mpr hint_gt
  rw [Real.dist_eq, sub_zero, abs_of_pos hlam_pos]
  exact hlam_lt

/-- When `invBoundaryLIntegral Q L < ⊤`, `lambdaStar Q L = normFunInv Q L (-deltaStar Q L)`. -/
theorem lambdaStar_eq_normFunInv_of_lt_top {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) (hfin : invBoundaryLIntegral Q L < ⊤) :
    lambdaStar Q L = normFunInv Q L (-deltaStar Q L) := by
  have hset : type2LambdaSet Q L = Set.Ici (normFunInv Q L (-deltaStar Q L)) := by
    rw [type2LambdaSet_eq_image_normFunInv L, type2BetaSet_eq_Ici_of_lt_top hLm hL0 hfin]
    have hcont : ContinuousOn (normFunInv Q L) (Set.Ici (-deltaStar Q L)) :=
      (continuousOn_normFunInv L).mono (type2BetaSet_eq_Ici_of_lt_top hLm hL0 hfin).symm.subset
    have hmono : MonotoneOn (normFunInv Q L) (Set.Ici (-deltaStar Q L)) :=
      ((strictMonoOn_normFunInv L).mono
        (type2BetaSet_eq_Ici_of_lt_top hLm hL0 hfin).symm.subset).monotoneOn
    exact hcont.image_Ici_of_monotoneOn hmono (tendsto_normFunInv_atTop hLm hL0)
  rw [lambdaStar_def, hset, csInf_Ici]

/-- When `invBoundaryLIntegral Q L < ⊤`, `type2LambdaSet Q L` is the closed ray
`Set.Ici (lambdaStar Q L)`. -/
theorem type2LambdaSet_eq_Ici_of_lt_top {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) (hfin : invBoundaryLIntegral Q L < ⊤) :
    type2LambdaSet Q L = Set.Ici (lambdaStar Q L) := by
  rw [lambdaStar_eq_normFunInv_of_lt_top hLm hL0 hfin, type2LambdaSet_eq_image_normFunInv L,
    type2BetaSet_eq_Ici_of_lt_top hLm hL0 hfin]
  have hcont : ContinuousOn (normFunInv Q L) (Set.Ici (-deltaStar Q L)) :=
    (continuousOn_normFunInv L).mono (type2BetaSet_eq_Ici_of_lt_top hLm hL0 hfin).symm.subset
  have hmono : MonotoneOn (normFunInv Q L) (Set.Ici (-deltaStar Q L)) :=
    ((strictMonoOn_normFunInv L).mono
      (type2BetaSet_eq_Ici_of_lt_top hLm hL0 hfin).symm.subset).monotoneOn
  exact hcont.image_Ici_of_monotoneOn hmono (tendsto_normFunInv_atTop hLm hL0)

/-- When `invBoundaryLIntegral Q L < ⊤`, `0 < lambdaStar Q L`. -/
theorem lambdaStar_pos_of_lt_top {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) (hfin : invBoundaryLIntegral Q L < ⊤) :
    0 < lambdaStar Q L := by
  have hmem : lambdaStar Q L ∈ type2LambdaSet Q L := by
    rw [type2LambdaSet_eq_Ici_of_lt_top hLm hL0 hfin]
    exact Set.mem_Ici.mpr le_rfl
  exact type2LambdaSet_subset_Ioi_zero Q L hmem

/-- When `invBoundaryLIntegral Q L < ⊤`, `normFun Q L (lambdaStar Q L) = -deltaStar Q L`. -/
theorem normFun_lambdaStar_of_lt_top {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) (hfin : invBoundaryLIntegral Q L < ⊤) :
    normFun Q L (lambdaStar Q L) = -deltaStar Q L := by
  rw [lambdaStar_eq_normFunInv_of_lt_top hLm hL0 hfin]
  refine normFun_normFunInv ?_
  rw [type2BetaSet_eq_Ici_of_lt_top hLm hL0 hfin]
  exact Set.mem_Ici.mpr le_rfl

/-- When `invBoundaryLIntegral Q L = ⊤`, `type2LambdaSet Q L` is the open ray `Set.Ioi 0`. -/
theorem type2LambdaSet_eq_Ioi_of_eq_top {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) (htop : invBoundaryLIntegral Q L = ⊤) :
    type2LambdaSet Q L = Set.Ioi 0 := by
  refine Set.Subset.antisymm (type2LambdaSet_subset_Ioi_zero Q L) fun lam hlam ↦ ?_
  rw [Set.mem_Ioi] at hlam
  have ht0 := tendsto_normFunInv_nhdsGT_neg_deltaStar_of_eq_top hLm hL0 htop
  have htop_lim := tendsto_normFunInv_atTop hLm hL0
  have hev₁ : ∀ᶠ b in 𝓝[>] (-deltaStar Q L), normFunInv Q L b < lam := ht0 (Iio_mem_nhds hlam)
  have hev₂ : ∀ᶠ b in atTop, lam < normFunInv Q L b := htop_lim (Ioi_mem_atTop lam)
  obtain ⟨b₁, hb₁_lt, hb₁_gt⟩ := (hev₁.and self_mem_nhdsWithin).exists
  obtain ⟨b₂, hb₂_gt, hb₂_ge⟩ :=
    (hev₂.and (eventually_ge_atTop (max b₁ (-deltaStar Q L + 1)))).exists
  have hb₁₂ : b₁ ≤ b₂ := (le_max_left _ _).trans hb₂_ge
  have hsub : Set.Icc b₁ b₂ ⊆ type2BetaSet Q L := by
    rw [type2BetaSet_eq_Ioi_of_eq_top hLm hL0 htop]
    exact fun b hb ↦ lt_of_lt_of_le (Set.mem_Ioi.mp hb₁_gt) hb.1
  have hcont : ContinuousOn (normFunInv Q L) (Set.Icc b₁ b₂) :=
    (continuousOn_normFunInv L).mono hsub
  obtain ⟨b, hb, rfl⟩ := intermediate_value_Icc hb₁₂ hcont ⟨hb₁_lt.le, hb₂_gt.le⟩
  obtain ⟨lam', hlam'⟩ := hsub hb
  rw [← hlam'.lam_eq_normFunInv]
  exact ⟨b, hlam'⟩

/-- When `invBoundaryLIntegral Q L = ⊤`, `lambdaStar Q L = 0`. -/
theorem lambdaStar_eq_zero_of_eq_top {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) (htop : invBoundaryLIntegral Q L = ⊤) :
    lambdaStar Q L = 0 := by
  rw [lambdaStar_def, type2LambdaSet_eq_Ioi_of_eq_top hLm hL0 htop, csInf_Ioi]

/-- `lambdaStar Q L = 0` if and only if `invBoundaryLIntegral Q L = ⊤`. -/
theorem lambdaStar_eq_zero_iff {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) :
    lambdaStar Q L = 0 ↔ invBoundaryLIntegral Q L = ⊤ := by
  refine ⟨fun h0 ↦ ?_, lambdaStar_eq_zero_of_eq_top hLm hL0⟩
  by_contra hne
  have hpos := lambdaStar_pos_of_lt_top hLm hL0 (lt_top_iff_ne_top.mpr hne)
  exact hpos.ne' h0

/-- Exact dichotomy for `type2LambdaSet Q L` ($\mathcal{A}_{Q, z}$). -/
theorem type2LambdaSet_eq {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) :
    type2LambdaSet Q L =
      by classical exact if invBoundaryLIntegral Q L < ⊤ then Set.Ici (lambdaStar Q L)
        else Set.Ioi 0 := by
  classical
  split_ifs with hfin
  · exact type2LambdaSet_eq_Ici_of_lt_top hLm hL0 hfin
  · exact type2LambdaSet_eq_Ioi_of_eq_top hLm hL0 (top_le_iff.mp (not_lt.mp hfin))

/-- Every parameter strictly above `lambdaStar Q L` belongs to `type2LambdaSet Q L`. -/
theorem Ioi_lambdaStar_subset_type2LambdaSet {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) :
    Set.Ioi (lambdaStar Q L) ⊆ type2LambdaSet Q L := by
  by_cases hfin : invBoundaryLIntegral Q L < ⊤
  · rw [type2LambdaSet_eq_Ici_of_lt_top hLm hL0 hfin]
    exact Set.Ioi_subset_Ici_self
  · have htop : invBoundaryLIntegral Q L = ⊤ := top_le_iff.mp (not_lt.mp hfin)
    rw [type2LambdaSet_eq_Ioi_of_eq_top hLm hL0 htop, lambdaStar_eq_zero_of_eq_top hLm hL0 htop]

/-- Every element of `type2LambdaSet Q L` is at least `lambdaStar Q L`. -/
theorem type2LambdaSet_subset_Ici_lambdaStar (Q : Measure M) (L : M → ℝ) :
    type2LambdaSet Q L ⊆ Set.Ici (lambdaStar Q L) :=
  fun _ h ↦ csInf_le (bddBelow_type2LambdaSet Q L) h

/-- For `lambdaStar Q L < lam`, `-deltaStar Q L < normFun Q L lam`. -/
theorem neg_deltaStar_lt_normFun_of_lambdaStar_lt {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) {lam : ℝ}
    (hlam : lambdaStar Q L < lam) :
    -deltaStar Q L < normFun Q L lam := by
  have hmem : lam ∈ type2LambdaSet Q L := Ioi_lambdaStar_subset_type2LambdaSet hLm hL0 hlam
  by_cases hfin : invBoundaryLIntegral Q L < ⊤
  · have hmem_star : lambdaStar Q L ∈ type2LambdaSet Q L := by
      rw [type2LambdaSet_eq_Ici_of_lt_top hLm hL0 hfin]
      exact Set.mem_Ici.mpr le_rfl
    rw [← normFun_lambdaStar_of_lt_top hLm hL0 hfin]
    exact strictMonoOn_normFun L hmem_star hmem hlam
  · have htop : invBoundaryLIntegral Q L = ⊤ := top_le_iff.mp (not_lt.mp hfin)
    have hbeta := normFun_mem_type2BetaSet hmem
    rwa [type2BetaSet_eq_Ioi_of_eq_top hLm hL0 htop] at hbeta

/-- For `lambdaStar Q L < lam`, `0 < deltaStar Q L + normFun Q L lam`. -/
theorem deltaStar_add_normFun_pos_of_lambdaStar_lt {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) {lam : ℝ}
    (hlam : lambdaStar Q L < lam) :
    0 < deltaStar Q L + normFun Q L lam := by
  linarith [neg_deltaStar_lt_normFun_of_lambdaStar_lt hLm hL0 hlam]

/-- For every `lam : ℝ`, `0 ≤ deltaStar Q L + normFun Q L lam`. -/
theorem deltaStar_add_normFun_nonneg {Q : Measure M} [IsProbabilityMeasure Q] (L : M → ℝ)
    (lam : ℝ) :
    0 ≤ deltaStar Q L + normFun Q L lam := by
  by_cases hlam : lam ∈ type2LambdaSet Q L
  · have hmem : normFun Q L lam ∈ type2BetaSet Q L := normFun_mem_type2BetaSet hlam
    have hle := Set.mem_Ici.mp (type2BetaSet_subset_Ici_neg_deltaStar L hmem)
    linarith
  · rw [normFun_def]
    split_ifs
    rw [add_zero]
    exact deltaStar_nonneg Q L

/-- `type2BetaSet Q L` is a convex subset of `ℝ`. -/
theorem convex_type2BetaSet (Q : Measure M) (L : M → ℝ) :
    Convex ℝ (type2BetaSet Q L) :=
  (ordConnected_type2BetaSet Q L).convex

/-- `type2LambdaSet Q L` is a convex subset of `ℝ` for any probability measure `Q`. -/
theorem convex_type2LambdaSet (Q : Measure M) [IsProbabilityMeasure Q] (L : M → ℝ) :
    Convex ℝ (type2LambdaSet Q L) :=
  (ordConnected_type2LambdaSet Q L).convex

end DomainCharacterization

section CorollariesAndFiniteSpace

variable {M : Type*} [MeasurableSpace M]

/-- Feasibility monotonicity: if `lam₀ ∈ type2LambdaSet Q L` and `lam₀ ≤ lam`, then
`lam ∈ type2LambdaSet Q L`. -/
theorem mem_type2LambdaSet_of_le {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) {lam₀ lam : ℝ}
    (hlam₀ : lam₀ ∈ type2LambdaSet Q L) (hle : lam₀ ≤ lam) :
    lam ∈ type2LambdaSet Q L := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact hlam₀
  · have hstar : lambdaStar Q L ≤ lam₀ :=
      Set.mem_Ici.mp (type2LambdaSet_subset_Ici_lambdaStar Q L hlam₀)
    exact Ioi_lambdaStar_subset_type2LambdaSet hLm hL0 (hstar.trans_lt hlt)

/-- For `lam ∈ type2LambdaSet Q L` and `0 ≤ᵐ[Q] L`, `type2Optimal Q L lam` minimizes the
ancillary Type-II problem over `circleSet Q`. -/
theorem isType2CircleMinimizer_type2Optimal {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hL0 : 0 ≤ᵐ[Q] L) {lam : ℝ} (h : lam ∈ type2LambdaSet Q L) :
    IsType2CircleMinimizer Q L lam (type2Optimal Q L lam) :=
  isType2CircleMinimizer_type2Measure hL0 (isType2Param_normFun h)

/-- Ancillary Type-II optimality of `type2Optimal Q L lam` for all `lam ≥ lam₀` whenever
`lam₀ ∈ type2LambdaSet Q L`. -/
theorem isType2CircleMinimizer_type2Optimal_of_le {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) {lam₀ lam : ℝ}
    (hlam₀ : lam₀ ∈ type2LambdaSet Q L) (hle : lam₀ ≤ lam) :
    IsType2CircleMinimizer Q L lam (type2Optimal Q L lam) :=
  isType2CircleMinimizer_type2Optimal hL0 (mem_type2LambdaSet_of_le hLm hL0 hlam₀ hle)

/-- Global Type-II ERM-RER optimality of `type2Optimal Q L lam` over `triangleDownSet Q` under
global nonnegativity `∀ θ, 0 ≤ normFun Q L lam + L θ`. -/
theorem isType2Minimizer_type2Optimal {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hLm : Measurable L) (hL0 : ∀ θ, 0 ≤ L θ) {lam : ℝ} (h : lam ∈ type2LambdaSet Q L)
    (hbeta0 : ∀ θ, 0 ≤ normFun Q L lam + L θ) :
    IsType2Minimizer Q L lam (type2Optimal Q L lam) :=
  isType2Minimizer_type2Measure hLm hL0 (isType2Param_normFun h) hbeta0

/-- Global Type-II ERM-RER optimality of `type2Optimal Q L lam` for all `lam ≥ lam₀` whenever
`lam₀ ∈ type2LambdaSet Q L` and `∀ θ, 0 ≤ normFun Q L lam₀ + L θ`. -/
theorem isType2Minimizer_type2Optimal_of_le {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hLm : Measurable L) (hL0 : ∀ θ, 0 ≤ L θ) {lam₀ lam : ℝ}
    (hlam₀ : lam₀ ∈ type2LambdaSet Q L) (hle : lam₀ ≤ lam)
    (hbeta0 : ∀ θ, 0 ≤ normFun Q L lam₀ + L θ) :
    IsType2Minimizer Q L lam (type2Optimal Q L lam) := by
  have hlam := mem_type2LambdaSet_of_le hLm.aemeasurable (ae_of_all Q hL0) hlam₀ hle
  have hmono : normFun Q L lam₀ ≤ normFun Q L lam :=
    (strictMonoOn_normFun L).monotoneOn hlam₀ hlam hle
  exact isType2Minimizer_type2Optimal hLm hL0 hlam fun θ ↦ by linarith [hbeta0 θ]

/-- On a finite parameter space `M`, the minimum-risk level set `minRiskLevelSet Q L` has
positive `Q`-measure. -/
theorem measure_minRiskLevelSet_ne_zero_of_finite [Finite M] {Q : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} (hL0 : 0 ≤ᵐ[Q] L) :
    Q (minRiskLevelSet Q L) ≠ 0 := by
  by_cases hne : {θ : M | deltaStar Q L < L θ}.Nonempty
  · obtain ⟨θ₁, hθ₁, hmin⟩ :=
      Set.exists_min_image {θ : M | deltaStar Q L < L θ} L (Set.toFinite _) hne
    have hlt₁ : deltaStar Q L < L θ₁ := hθ₁
    let d : ℝ := (deltaStar Q L + L θ₁) / 2
    have hsub : sublevelRiskSet L d ⊆ sublevelRiskSet L (deltaStar Q L) := by
      intro θ hθ
      rw [mem_sublevelRiskSet_iff] at hθ ⊢
      by_contra! hgt
      have hge := hmin θ hgt
      dsimp only [d] at hθ
      linarith
    have hd_gt : deltaStar Q L < d := by dsimp only [d]; linarith
    have hne_d : Q (sublevelRiskSet L d) ≠ 0 :=
      measure_sublevelRiskSet_ne_zero_of_deltaStar_lt hd_gt
    rw [measure_minRiskLevelSet_eq_measure_sublevelRiskSet hL0]
    exact fun h0 ↦ hne_d (measure_mono_null hsub h0)
  · rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hne
    have hae_mem : ∀ᵐ θ ∂Q, θ ∈ minRiskLevelSet Q L := by
      filter_upwards [ae_deltaStar_le hL0] with θ hle
      exact le_antisymm (not_lt.mp (hne θ)) hle
    have hcompl : Q (minRiskLevelSet Q L)ᶜ = 0 := ae_iff.mp hae_mem
    intro h0
    have huniv : Q Set.univ = 0 := by
      refine le_antisymm ?_ bot_le
      calc
        Q Set.univ ≤ Q (minRiskLevelSet Q L) + Q (minRiskLevelSet Q L)ᶜ := by
          rw [← Set.union_compl_self (minRiskLevelSet Q L)]
          exact measure_union_le _ _
        _ = 0 := by rw [h0, hcompl, add_zero]
    rw [measure_univ] at huniv
    exact one_ne_zero huniv

/-- On a finite parameter space `M`, `invBoundaryLIntegral Q L = ⊤`. -/
theorem invBoundaryLIntegral_eq_top_of_finite [Finite M] {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) :
    invBoundaryLIntegral Q L = ⊤ := by
  by_contra hne
  have h0 := ((invBoundaryLIntegral_lt_top_iff_measure_zero hLm hL0).mp
    (lt_top_iff_ne_top.mpr hne)).1
  exact measure_minRiskLevelSet_ne_zero_of_finite hL0 h0

/-- On a finite parameter space `M`, `type2LambdaSet Q L = Set.Ioi 0`. -/
theorem type2LambdaSet_eq_Ioi_of_finite [Finite M] {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) :
    type2LambdaSet Q L = Set.Ioi 0 :=
  type2LambdaSet_eq_Ioi_of_eq_top hLm hL0 (invBoundaryLIntegral_eq_top_of_finite hLm hL0)

/-- On a finite parameter space `M`, `lambdaStar Q L = 0`. -/
theorem lambdaStar_eq_zero_of_finite [Finite M] {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) :
    lambdaStar Q L = 0 :=
  lambdaStar_eq_zero_of_eq_top hLm hL0 (invBoundaryLIntegral_eq_top_of_finite hLm hL0)

/-- Boundary-inclusive nonnegativity: when `deltaStar Q L = 0`, `normFun Q L lam` is nonnegative
on all of `type2LambdaSet Q L` (possibly `0` at `lambdaStar Q L`). -/
theorem normFun_nonneg_of_deltaStar_eq_zero {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hdelta : deltaStar Q L = 0) {lam : ℝ} (hlam : lam ∈ type2LambdaSet Q L) :
    0 ≤ normFun Q L lam := by
  have hmem := Set.mem_Ici.mp
    (type2BetaSet_subset_Ici_neg_deltaStar L (normFun_mem_type2BetaSet hlam))
  linarith

/-- Interior strict positivity: when `deltaStar Q L = 0`, `normFun Q L lam` is strictly positive
for every `lam > lambdaStar Q L`. -/
theorem normFun_pos_of_deltaStar_eq_zero {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) (hdelta : deltaStar Q L = 0) {lam : ℝ}
    (hlam : lambdaStar Q L < lam) :
    0 < normFun Q L lam := by
  simpa only [hdelta, neg_zero] using neg_deltaStar_lt_normFun_of_lambdaStar_lt hLm hL0 hlam

/-- Strict positivity on `type2LambdaSet Q L` when `lambdaStar Q L = 0` and
`deltaStar Q L = 0`. -/
theorem normFun_pos_of_deltaStar_eq_zero_of_lambdaStar_eq_zero {Q : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L)
    (hdelta : deltaStar Q L = 0) (hstar : lambdaStar Q L = 0) {lam : ℝ}
    (hlam : lam ∈ type2LambdaSet Q L) :
    0 < normFun Q L lam := by
  have hpos : lambdaStar Q L < lam := by
    rw [hstar]
    exact type2LambdaSet_subset_Ioi_zero Q L hlam
  exact normFun_pos_of_deltaStar_eq_zero hLm hL0 hdelta hpos

end CorollariesAndFiniteSpace

section AsymptoticsAndLimits

variable {M : Type*} [MeasurableSpace M]

/-- Right-hand limit at `lambdaStar Q L`:
$\lim_{\lambda \to (\lambda^\star_{Q, z})^+} \bar{K}_{Q, z}(\lambda) = -\delta^\star_{Q, z}$. -/
theorem tendsto_normFun_nhdsWithin_lambdaStar {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) :
    Tendsto (normFun Q L) (𝓝[>] (lambdaStar Q L)) (𝓝 (-deltaStar Q L)) := by
  by_cases hfin : invBoundaryLIntegral Q L < ⊤
  · have hmem : lambdaStar Q L ∈ type2LambdaSet Q L := by
      rw [type2LambdaSet_eq_Ici_of_lt_top hLm hL0 hfin]
      exact Set.mem_Ici.mpr le_rfl
    have hcont : ContinuousWithinAt (normFun Q L) (type2LambdaSet Q L) (lambdaStar Q L) :=
      continuousOn_normFun L _ hmem
    unfold ContinuousWithinAt at hcont
    rw [normFun_lambdaStar_of_lt_top hLm hL0 hfin] at hcont
    exact hcont.mono_left (nhdsWithin_mono _ fun _ h ↦
      Ioi_lambdaStar_subset_type2LambdaSet hLm hL0 h)
  · have htop : invBoundaryLIntegral Q L = ⊤ := top_le_iff.mp (not_lt.mp hfin)
    have hstar : lambdaStar Q L = 0 := lambdaStar_eq_zero_of_eq_top hLm hL0 htop
    rw [hstar, tendsto_order]
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with lam hlam
      have hgt : lambdaStar Q L < lam := hstar.symm ▸ hlam
      exact ha.trans (neg_deltaStar_lt_normFun_of_lambdaStar_lt hLm hL0 hgt)
    · have hb_mem : b ∈ type2BetaSet Q L := Ioi_neg_deltaStar_subset_type2BetaSet hLm hL0 hb
      have hlam_b_pos : 0 < normFunInv Q L b := by
        obtain ⟨lam_b, h_b⟩ := hb_mem
        rw [← h_b.lam_eq_normFunInv]
        exact (isType2Param_iff.mp h_b).1
      have hlam_b_mem : normFunInv Q L b ∈ type2LambdaSet Q L := by
        obtain ⟨lam_b, h_b⟩ := hb_mem
        rw [← h_b.lam_eq_normFunInv]
        exact ⟨b, h_b⟩
      filter_upwards [Ioo_mem_nhdsGT hlam_b_pos] with lam ⟨hlo, hhi⟩
      have hlam_mem : lam ∈ type2LambdaSet Q L := by
        rw [type2LambdaSet_eq_Ioi_of_eq_top hLm hL0 htop]
        exact hlo
      calc
        normFun Q L lam < normFun Q L (normFunInv Q L b) :=
          strictMonoOn_normFun L hlam_mem hlam_b_mem hhi
        _ = b := normFun_normFunInv hb_mem

/-- Divergence of the normalization function at infinity: `normFun Q L lam → +∞` as `lam → +∞`. -/
theorem tendsto_normFun_atTop {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) :
    Tendsto (normFun Q L) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  let b : ℝ := max B (1 - deltaStar Q L)
  have hb_gt : -deltaStar Q L < b := by
    dsimp only [b]
    linarith [le_max_right B (1 - deltaStar Q L)]
  have hb_mem : b ∈ type2BetaSet Q L := Ioi_neg_deltaStar_subset_type2BetaSet hLm hL0 hb_gt
  let lam₀ : ℝ := normFunInv Q L b
  have hlam₀_mem : lam₀ ∈ type2LambdaSet Q L := by
    obtain ⟨lam', h'⟩ := hb_mem
    dsimp only [lam₀]
    rw [← h'.lam_eq_normFunInv]
    exact ⟨b, h'⟩
  refine ⟨lam₀, fun lam hle ↦ ?_⟩
  have hlam_mem : lam ∈ type2LambdaSet Q L := mem_type2LambdaSet_of_le hLm hL0 hlam₀_mem hle
  calc
    B ≤ b := le_max_left _ _
    _ = normFun Q L lam₀ := (normFun_normFunInv hb_mem).symm
    _ ≤ normFun Q L lam := (strictMonoOn_normFun L).monotoneOn hlam₀_mem hlam_mem hle

/-- First-order asymptotic ratio: `normFun Q L lam / lam → 1` as `lam → +∞`. -/
theorem tendsto_normFun_div_self_atTop {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) :
    Tendsto (fun lam ↦ normFun Q L lam / lam) atTop (𝓝 1) := by
  have h_beta_tendsto :
      Tendsto (fun beta ↦ beta / normFunInv Q L beta) atTop (𝓝 1) := by
    have hev_eq : (fun beta ↦ beta / normFunInv Q L beta) =ᶠ[atTop]
        fun beta ↦ ∫ θ, beta / (beta + L θ) ∂Q := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with beta _
      rw [normFunInv_def, div_inv_eq_mul, ← integral_const_mul]
      simp only [div_eq_mul_inv]
    refine Tendsto.congr' hev_eq.symm ?_
    have hmeas : ∀ᶠ beta in atTop, AEStronglyMeasurable (fun θ ↦ beta / (beta + L θ)) Q :=
      Eventually.of_forall fun beta ↦
        (aemeasurable_const.div (aemeasurable_const.add hLm)).aestronglyMeasurable
    have hbound : ∀ᶠ beta in atTop, ∀ᵐ θ ∂Q, ‖beta / (beta + L θ)‖ ≤ (1 : ℝ) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with beta hbeta
      filter_upwards [hL0] with θ hθ
      have h0 : 0 ≤ L θ := hθ
      have hpos : 0 < beta + L θ := by linarith
      rw [Real.norm_of_nonneg (div_nonneg hbeta.le hpos.le), div_le_one hpos]
      linarith
    have hlim : ∀ᵐ θ ∂Q, Tendsto (fun beta ↦ beta / (beta + L θ)) atTop (𝓝 (1 : ℝ)) := by
      filter_upwards [hL0] with θ _
      have h_id : Tendsto (fun beta : ℝ ↦ (1 + L θ * beta⁻¹)⁻¹) atTop (𝓝 1) := by
        have hinv : Tendsto (fun beta : ℝ ↦ 1 + L θ * beta⁻¹) atTop (𝓝 (1 + L θ * 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
        simpa only [mul_zero, add_zero, inv_one] using hinv.inv₀ (by simp)
      refine Tendsto.congr' ?_ h_id
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with beta hbeta
      have hne : beta ≠ 0 := hbeta.ne'
      field_simp [hne]
    simpa only [integral_const, smul_eq_mul, probReal_univ, one_mul] using
      tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        hmeas hbound (integrable_const (1 : ℝ)) hlim
  have hcomp := h_beta_tendsto.comp (tendsto_normFun_atTop hLm hL0)
  obtain ⟨lam₀, hlam₀⟩ := nonempty_type2LambdaSet hLm hL0
  refine Tendsto.congr' ?_ hcomp
  filter_upwards [eventually_ge_atTop lam₀] with lam hle
  have hlam : lam ∈ type2LambdaSet Q L := mem_type2LambdaSet_of_le hLm hL0 hlam₀ hle
  dsimp only [Function.comp_def]
  rw [normFunInv_normFun hlam]

end AsymptoticsAndLimits

end Papers.arxiv_2410_02833
