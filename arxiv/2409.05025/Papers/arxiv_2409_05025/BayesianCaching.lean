module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khai Doan, Marios Avgeris, Aris Leivadeas,
   Ioannis Lambadaris, Wonjae Shin, "Cooperative Learning-Based Framework for VNF Caching and
   Placement Optimization over Low Earth Orbit Satellite Networks", arXiv:2409.05025 (v1),
   https://arxiv.org/abs/2409.05025v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.ExpectedImprovement
public import PaperLib.Statistics.GaussianProcess.Calibration
public import PaperLib.Statistics.GaussianProcess.SquaredExponential
public import Papers.arxiv_2409_05025.DynamicProgramming
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section V: Bayesian Optimization Framework for VNF Caching in LSNs

This module formalizes Section V (and the supporting combinatorial and monotonicity properties in
Section VI-B-2) of Khai Doan, Marios Avgeris, Aris Leivadeas, Ioannis Lambadaris, and Wonjae
Shin, *Cooperative Learning-Based Framework for VNF Caching and Placement Optimization over Low
Earth Orbit Satellite Networks* (`arXiv:2409.05025v1`), under standard Lean axioms.

## Main declarations

- `CachingStrategy`, `cachingStrategyFlatEquiv`, `CachingStrategy.satCachedSet`,
  `CachingStrategy.networkCachedSet`, `LSNSpec.withCaching`: ordered-slot system-wide VNF caching
  strategies $\boldsymbol{\theta}$ (Eq. (19)) and network cache updates.
- `servingIndicator`, `empiricalServingRate`, `dpStageCost_lt_penaltyCost_iff`,
  `not_placementFeasible_of_not_vnfSet_subset`, `dpGreedyRule_eq_none_of_no_chain_covered`,
  `empiricalServingRate_eq_zero_of_no_chain_covered`: empirical request serving rate
  $M_{\Pi}(\boldsymbol{\theta})$ (Eq. (20)) and non-serviceability under optimal DP placement when
  no SFC's VNF set is covered by $\boldsymbol{\theta}$.
- `SetCachingStrategy`, `ValidSetCachingStrategy`, `card_setCachingStrategy`,
  `card_validSetCachingStrategy_le`: set-valued caching search space $\boldsymbol{\Theta}$ under
  Conditions (i)–(ii) and exact product-of-binomials cardinality.
- `cacheEmbed`, `cachingRBFKernel`, `cachingRBFGramMatrix`, `posDef_cachingRBFGramMatrix`,
  `literalPosExpKernel`, `not_posSemidef_literalPosExpKernel`: injective Euclidean strategy
  embedding, squared-exponential RBF kernel and Gram matrix invertibility, and failure of
  positive semidefiniteness for the literal positive-exponent formula in line 691.
- `gpPosteriorMean`, `gpPosteriorVar`, `gpPosteriorStd`, `gpPosteriorCov`,
  `gpPosteriorMean_at_train`, `gpPosteriorVar_at_train_eq_zero`,
  `gpPosteriorVar_pos_of_not_mem_range`, `literalAdditivePosterior`,
  `literalAdditivePosterior_at_train_eq_two`: simple-kriging GP posterior mean and Schur-complement
  variance/covariance vs the $+$-sign formula in Eq. (23).
- `boPI`, `boEI`, `boUCB`, `boLCB`, `boTrainSet`, `boBestValue`,
  `boEI_eq_zero_at_train`, `boEI_pos_of_not_mem_range`, `boTrainSet_eq_univ_of_fresh`:
  PI/EI/UCB/LCB acquisition calculus (Eqs. (24)–(27)), step-function monotonicity, and finite-space
  exploration/convergence of Algorithm 2 (Eqs. (28)–(29)).

## Source correspondence

- Section V-A, Eqs. (19)–(21):
  `CachingStrategy`, `cachingStrategyFlatEquiv`, `LSNSpec.withCaching`, `servingIndicator`,
  `empiricalServingRate`, `dpGreedyRule_eq_none_of_no_chain_covered`,
  `empiricalServingRate_eq_zero_of_no_chain_covered`.
- Section V-B-1 and Section VI-B-2 (`line 1139`): `SetCachingStrategy`,
  `ValidSetCachingStrategy`, `exists_injective_cachingStrategy`, `card_setCachingStrategy`,
  `card_validSetCachingStrategy_le`.
- Section V-B-2, Eqs. (22)–(23):
  `cacheEmbed`, `cachingRBFKernel`, `posDef_cachingRBFGramMatrix`, `literalPosExpKernel`,
  `not_posSemidef_literalPosExpKernel`, `gpPosteriorMean`, `gpPosteriorVar`, `gpPosteriorCov`,
  `gpPosteriorMean_at_train`, `gpPosteriorVar_pos_of_not_mem_range`, `literalAdditivePosterior`,
  `literalAdditivePosterior_at_train_eq_two`.
- Section V-B-3 and V-B-4, Eqs. (24)–(29),
  Algorithm 2, and Section VI-B-2 (`line 1110`): `boPI`, `boEI`, `boUCB`,
  `boLCB`, `boTrainSet`, `boBestValue`, `boBestValue_mono`, `boTrainSet_eq_univ_of_fresh`.

## Formalization Notes

- Section V-B-2 (`arXiv:2409.05025v1`, line 691): writes
  $\|\boldsymbol{\theta} - \boldsymbol{\theta}'\|$ on discrete caching tuples without
  specifying a Euclidean feature map (`cacheEmbed` supplies an injective one-hot embedding),
  and writes the RBF kernel with a positive exponent and unsquared
  norm $\exp(+\frac{1}{2\beta^2}\|\boldsymbol{\theta} - \boldsymbol{\theta}'\|)$, which fails
  positive semidefiniteness for any $\boldsymbol{\theta}_1 \ne \boldsymbol{\theta}_2$ and
  $\beta \ne 0$ (`not_posSemidef_literalPosExpKernel`).
- Section V-B-2 (`arXiv:2409.05025v1`, Eqs. (22)–(23), lines 704–705): Eq. (22) writes the
  leading prior-mean term as $\dot{\mu}(\tilde{\boldsymbol{\Theta}})$ rather than the candidate
  prior mean $\mu_0(\boldsymbol{\theta})$ (`gpPosteriorMean` uses $\mu_0(\boldsymbol{\theta})$),
  and Eq. (23) writes a `+` sign (and evaluates at $(\tilde{\boldsymbol{\theta}},
  \boldsymbol{\theta})$ with non-conformable transposes) instead of the Schur-complement
  subtraction, yielding value $2$ at a training point (`literalAdditivePosterior_at_train_eq_two`)
  rather than $0$ (`gpPosteriorVar_at_train_eq_zero`).
- Section V-B-3 (`arXiv:2409.05025v1`, Eq. (24), line 714): `boPI` inherits Mathlib's
  `/ 0 = 0` totalization via `ProbabilityTheory.gaussianProbImprovement`, so
  `boPI mMax mu 0 = 1 / 2` (on unevaluated candidates $\boldsymbol{\theta} \notin
  \tilde{\boldsymbol{\Theta}}$, `gpPosteriorStd_pos_of_not_mem_range` guarantees
  $\dot{\sigma}(\boldsymbol{\theta}) > 0$).
-/

public section

namespace Papers.arxiv_2409_05025

open scoped BigOperators InnerProductSpace Matrix MatrixOrder
open Filter MeasureTheory PaperLib ProbabilityTheory Set TauCeti.Probability Topology WithLp

section CachingStrategyAndServingRate

/-- Ordered-slot system-wide VNF caching strategy
$\boldsymbol{\theta} = \{\theta_i \mid \theta_i \in \mathbb{F}\}$, assigning `cap v` VNF slots to
each satellite `v : Fin V`. -/
@[expose] def CachingStrategy (V F_cnt : ℕ) (cap : Fin V → ℕ) : Type :=
  (v : Fin V) → Fin (cap v) → Fin F_cnt

/-- Unfolding formula for `CachingStrategy`. -/
lemma cachingStrategy_def (V F_cnt : ℕ) (cap : Fin V → ℕ) :
    CachingStrategy V F_cnt cap = ((v : Fin V) → Fin (cap v) → Fin F_cnt) := by rfl

/-- Finite-type instance for `CachingStrategy V F_cnt cap`. -/
instance (V F_cnt : ℕ) (cap : Fin V → ℕ) : Fintype (CachingStrategy V F_cnt cap) :=
  Pi.instFintype

/-- Decidable-equality instance for `CachingStrategy V F_cnt cap`. -/
instance (V F_cnt : ℕ) (cap : Fin V → ℕ) : DecidableEq (CachingStrategy V F_cnt cap) :=
  Fintype.decidablePiFintype

/-- Extensionality for `CachingStrategy`. -/
@[ext]
lemma CachingStrategy.ext {V F_cnt : ℕ} {cap : Fin V → ℕ}
    {θ₁ θ₂ : CachingStrategy V F_cnt cap} (h : ∀ v k, θ₁ v k = θ₂ v k) : θ₁ = θ₂ :=
  funext fun v ↦ funext fun k ↦ h v k

/-- Bijection between per-satellite slot assignments `CachingStrategy V F_cnt cap` and flat-indexed
tuples of total length $\sum_{u=1}^V |\mathbb{F}_u|$. -/
def cachingStrategyFlatEquiv (V F_cnt : ℕ) (cap : Fin V → ℕ) :
    CachingStrategy V F_cnt cap ≃ ((i : (v : Fin V) × Fin (cap v)) → Fin F_cnt) where
  toFun θ p := θ p.1 p.2
  invFun f v k := f ⟨v, k⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Total number of ordered-slot caching strategies equals $F^{\sum_{v} |\mathbb{F}_v|}$. -/
theorem card_cachingStrategy (V F_cnt : ℕ) (cap : Fin V → ℕ) :
    Fintype.card (CachingStrategy V F_cnt cap) = F_cnt ^ (∑ v : Fin V, cap v) := by
  change Fintype.card ((v : Fin V) → Fin (cap v) → Fin F_cnt) = F_cnt ^ (∑ v : Fin V, cap v)
  rw [Fintype.card_pi]
  simp only [Fintype.card_fun, Fintype.card_fin]
  exact Finset.prod_pow_eq_pow_sum Finset.univ cap F_cnt

/-- The finite set $\mathbb{F}_v$ of VNF types cached on satellite `v` under strategy `θ`. -/
def CachingStrategy.satCachedSet {V F_cnt : ℕ} {cap : Fin V → ℕ}
    (θ : CachingStrategy V F_cnt cap) (v : Fin V) : Finset (Fin F_cnt) :=
  Finset.univ.image (θ v)

/-- Unfolding formula for `CachingStrategy.satCachedSet`. -/
lemma CachingStrategy.satCachedSet_def {V F_cnt : ℕ} {cap : Fin V → ℕ}
    (θ : CachingStrategy V F_cnt cap) (v : Fin V) :
    θ.satCachedSet v = Finset.univ.image (θ v) := by rfl

/-- Membership characterization for `CachingStrategy.satCachedSet`. -/
@[grind =]
lemma CachingStrategy.mem_satCachedSet_iff {V F_cnt : ℕ} {cap : Fin V → ℕ}
    (θ : CachingStrategy V F_cnt cap) (v : Fin V) (f : Fin F_cnt) :
    f ∈ θ.satCachedSet v ↔ ∃ k : Fin (cap v), θ v k = f := by
  simp [CachingStrategy.satCachedSet_def]

/-- Satellite `v` caches at most `cap v` distinct VNF types under `θ`. -/
lemma CachingStrategy.card_satCachedSet_le {V F_cnt : ℕ} {cap : Fin V → ℕ}
    (θ : CachingStrategy V F_cnt cap) (v : Fin V) :
    (θ.satCachedSet v).card ≤ cap v := by
  rw [CachingStrategy.satCachedSet_def]
  exact (Finset.card_image_le).trans (by simp)

/-- The union $\bigcup_{v \in \mathbb{V}} \mathbb{F}_v$ of all VNFs cached across the network. -/
def CachingStrategy.networkCachedSet {V F_cnt : ℕ} {cap : Fin V → ℕ}
    (θ : CachingStrategy V F_cnt cap) : Finset (Fin F_cnt) :=
  Finset.univ.biUnion θ.satCachedSet

/-- Unfolding formula for `CachingStrategy.networkCachedSet`. -/
lemma CachingStrategy.networkCachedSet_def {V F_cnt : ℕ} {cap : Fin V → ℕ}
    (θ : CachingStrategy V F_cnt cap) :
    θ.networkCachedSet = Finset.univ.biUnion θ.satCachedSet := by rfl

/-- Membership characterization for `CachingStrategy.networkCachedSet`. -/
@[grind =]
lemma CachingStrategy.mem_networkCachedSet_iff {V F_cnt : ℕ} {cap : Fin V → ℕ}
    (θ : CachingStrategy V F_cnt cap) (f : Fin F_cnt) :
    f ∈ θ.networkCachedSet ↔ ∃ v k, θ v k = f := by
  simp [CachingStrategy.networkCachedSet_def, CachingStrategy.mem_satCachedSet_iff]

/-- Every satellite's cached VNF set is a subset of `θ.networkCachedSet`. -/
lemma CachingStrategy.satCachedSet_subset_networkCachedSet {V F_cnt : ℕ} {cap : Fin V → ℕ}
    (θ : CachingStrategy V F_cnt cap) (v : Fin V) :
    θ.satCachedSet v ⊆ θ.networkCachedSet :=
  Finset.subset_biUnion_of_mem θ.satCachedSet (Finset.mem_univ v)

/-- Update an LSN specification `spec` by installing the VNF caches dictated by `θ`. -/
@[expose] def LSNSpec.withCaching (spec : LSNSpec) {cap : Fin spec.satCount → ℕ}
    (θ : CachingStrategy spec.satCount spec.vnfCount cap) : LSNSpec :=
  { spec with cached := θ.satCachedSet }

/-- Unfolding formula for `LSNSpec.withCaching`. -/
lemma LSNSpec.withCaching_def (spec : LSNSpec) {cap : Fin spec.satCount → ℕ}
    (θ : CachingStrategy spec.satCount spec.vnfCount cap) :
    spec.withCaching θ = { spec with cached := θ.satCachedSet } := by
  exact Eq.refl (spec.withCaching θ)

@[simp, grind =]
lemma LSNSpec.withCaching_satCount (spec : LSNSpec) {cap : Fin spec.satCount → ℕ}
    (θ : CachingStrategy spec.satCount spec.vnfCount cap) :
    (spec.withCaching θ).satCount = spec.satCount := by rfl

@[simp, grind =]
lemma LSNSpec.withCaching_vnfCount (spec : LSNSpec) {cap : Fin spec.satCount → ℕ}
    (θ : CachingStrategy spec.satCount spec.vnfCount cap) :
    (spec.withCaching θ).vnfCount = spec.vnfCount := by rfl

@[simp, grind =]
lemma LSNSpec.withCaching_sfcCount (spec : LSNSpec) {cap : Fin spec.satCount → ℕ}
    (θ : CachingStrategy spec.satCount spec.vnfCount cap) :
    (spec.withCaching θ).sfcCount = spec.sfcCount := by rfl

@[simp, grind =]
lemma LSNSpec.withCaching_chains (spec : LSNSpec) {cap : Fin spec.satCount → ℕ}
    (θ : CachingStrategy spec.satCount spec.vnfCount cap) :
    (spec.withCaching θ).chains = spec.chains := by rfl

@[simp, grind =]
lemma LSNSpec.withCaching_cached (spec : LSNSpec) {cap : Fin spec.satCount → ℕ}
    (θ : CachingStrategy spec.satCount spec.vnfCount cap) :
    (spec.withCaching θ).cached = θ.satCachedSet := by rfl

@[simp, grind =]
lemma LSNSpec.withCaching_penaltyCost (spec : LSNSpec) {cap : Fin spec.satCount → ℕ}
    (θ : CachingStrategy spec.satCount spec.vnfCount cap) :
    (spec.withCaching θ).penaltyCost = spec.penaltyCost := by rfl

@[simp, grind =]
lemma LSNSpec.withCaching_maxDelayTol (spec : LSNSpec) {cap : Fin spec.satCount → ℕ}
    (θ : CachingStrategy spec.satCount spec.vnfCount cap) :
    (spec.withCaching θ).maxDelayTol = spec.maxDelayTol := by rfl

/-- Installing a new caching strategy preserves `IsArrivalDist`. -/
lemma isArrivalDist_withCaching {spec : LSNSpec} (hdist : IsArrivalDist spec)
    {cap : Fin spec.satCount → ℕ} (θ : CachingStrategy spec.satCount spec.vnfCount cap) :
    IsArrivalDist (spec.withCaching θ) := by
  rw [isArrivalDist_iff] at hdist ⊢
  exact hdist

/-- Binary service indicator $\mathds{1}\{\mathcal{C} < C_p\} \in \{0, 1\}$. -/
noncomputable def servingIndicator (cost penaltyCost : ℝ) : ℝ :=
  if cost < penaltyCost then 1 else 0

/-- Unfolding formula for `servingIndicator`. -/
lemma servingIndicator_def (cost penaltyCost : ℝ) :
    servingIndicator cost penaltyCost = if cost < penaltyCost then 1 else 0 := by rfl

/-- `servingIndicator` is nonnegative. -/
lemma servingIndicator_nonneg (cost penaltyCost : ℝ) :
    0 ≤ servingIndicator cost penaltyCost := by
  rw [servingIndicator_def]; split_ifs <;> norm_num

/-- `servingIndicator` is at most $1$. -/
lemma servingIndicator_le_one (cost penaltyCost : ℝ) :
    servingIndicator cost penaltyCost ≤ 1 := by
  rw [servingIndicator_def]; split_ifs <;> norm_num

/-- `servingIndicator` evaluates to $1$ when `cost < penaltyCost`. -/
@[simp, grind =]
lemma servingIndicator_of_lt {cost penaltyCost : ℝ} (h : cost < penaltyCost) :
    servingIndicator cost penaltyCost = 1 := by
  rw [servingIndicator_def, ite_eq_left h]

/-- `servingIndicator` evaluates to $0$ when `¬ cost < penaltyCost`. -/
@[simp, grind =]
lemma servingIndicator_of_not_lt {cost penaltyCost : ℝ} (h : ¬ cost < penaltyCost) :
    servingIndicator cost penaltyCost = 0 := by
  rw [servingIndicator_def, ite_eq_right h]

/-- Empirical request serving rate $M_{\Pi}(\boldsymbol{\theta})$ over a finite horizon $\Omega$:
$$M_{\Pi}(\boldsymbol{\theta}) = \frac{1}{\Omega}\sum_{t=1}^{\Omega}
\mathds{1}\{\mathcal{C}(\mathbf{x}(t), \Pi(\mathbf{x}(t) \mid \boldsymbol{\theta})) < C_p\}.$$ -/
noncomputable def empiricalServingRate (spec : LSNSpec) {cap : Fin spec.satCount → ℕ}
    (θ : CachingStrategy spec.satCount spec.vnfCount cap)
    (π : DPState (spec.withCaching θ) → BoundedPlacement (spec.withCaching θ))
    (Ω : ℕ) (traj : Fin Ω → DPState (spec.withCaching θ)) : ℝ :=
  (1 / (Ω : ℝ)) *
    ∑ t : Fin Ω, servingIndicator (dpStageCost (spec.withCaching θ) (traj t) (π (traj t)))
      spec.penaltyCost

/-- Unfolding formula for `empiricalServingRate`. -/
lemma empiricalServingRate_def (spec : LSNSpec) {cap : Fin spec.satCount → ℕ}
    (θ : CachingStrategy spec.satCount spec.vnfCount cap)
    (π : DPState (spec.withCaching θ) → BoundedPlacement (spec.withCaching θ))
    (Ω : ℕ) (traj : Fin Ω → DPState (spec.withCaching θ)) :
    empiricalServingRate spec θ π Ω traj =
      (1 / (Ω : ℝ)) *
        ∑ t : Fin Ω, servingIndicator (dpStageCost (spec.withCaching θ) (traj t) (π (traj t)))
          spec.penaltyCost := by rfl

/-- The empirical serving rate is always nonnegative. -/
theorem empiricalServingRate_nonneg (spec : LSNSpec) {cap : Fin spec.satCount → ℕ}
    (θ : CachingStrategy spec.satCount spec.vnfCount cap)
    (π : DPState (spec.withCaching θ) → BoundedPlacement (spec.withCaching θ))
    (Ω : ℕ) (traj : Fin Ω → DPState (spec.withCaching θ)) :
    0 ≤ empiricalServingRate spec θ π Ω traj := by
  rw [empiricalServingRate_def spec]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ servingIndicator_nonneg _ _)

/-- The empirical serving rate never exceeds $1$. -/
theorem empiricalServingRate_le_one (spec : LSNSpec) {cap : Fin spec.satCount → ℕ}
    (θ : CachingStrategy spec.satCount spec.vnfCount cap)
    (π : DPState (spec.withCaching θ) → BoundedPlacement (spec.withCaching θ))
    (Ω : ℕ) (traj : Fin Ω → DPState (spec.withCaching θ)) :
    empiricalServingRate spec θ π Ω traj ≤ 1 := by
  rw [empiricalServingRate_def]
  rcases Nat.eq_zero_or_pos Ω with rfl | hΩ
  · simp
  · have hsum : (∑ t : Fin Ω, servingIndicator
        (dpStageCost (spec.withCaching θ) (traj t) (π (traj t))) spec.penaltyCost) ≤ (Ω : ℝ) := by
      calc
        ∑ t : Fin Ω, servingIndicator
            (dpStageCost (spec.withCaching θ) (traj t) (π (traj t))) spec.penaltyCost
            ≤ ∑ _t : Fin Ω, (1 : ℝ) := Finset.sum_le_sum fun t _ ↦ servingIndicator_le_one _ _
        _ = (Ω : ℝ) := by simp
    have hΩ_pos : (0 : ℝ) < (Ω : ℝ) := Nat.cast_pos.mpr hΩ
    calc
      (1 / (Ω : ℝ)) * ∑ t : Fin Ω, servingIndicator
          (dpStageCost (spec.withCaching θ) (traj t) (π (traj t))) spec.penaltyCost
          ≤ (1 / (Ω : ℝ)) * (Ω : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := one_div_mul_cancel hΩ_pos.ne'

/-- When $0 < C_p$ and $K < C_p$, a DP stage cost satisfies $\mathcal{C}(\mathbf{x}, a) < C_p$ if
and only if either the slot is idle (`x.request = none` and `a = none`) or `a = some b` is a
feasible active placement. -/
theorem dpStageCost_lt_penaltyCost_iff {spec : LSNSpec} (hpen : 0 < spec.penaltyCost)
    (hK : (spec.maxDelayTol : ℝ) < spec.penaltyCost) (x : DPState spec)
    (a : BoundedPlacement spec) :
    dpStageCost spec x a < spec.penaltyCost ↔
      (a = none ∧ x.request = none) ∨
        ∃ b : BoundedActivePlacement spec,
          a = some b ∧ PlacementFeasible spec x b.toActivePlacement := by
  cases a with
  | none =>
      rw [dpStageCost_none]
      cases hx : x.request with
      | none => simp [hpen]
      | some req => simp
  | some b =>
      by_cases hfeas : PlacementFeasible spec x b.toActivePlacement
      · rw [dpStageCost_some_of_feasible spec hfeas]
        have hdelay : (b.delaySub.val + 1 : ℝ) ≤ (spec.maxDelayTol : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt b.delaySub.isLt
        exact ⟨fun _ ↦ Or.inr ⟨b, rfl, hfeas⟩, fun _ ↦ lt_of_le_of_lt hdelay hK⟩
      · rw [dpStageCost_some_of_not_feasible spec hfeas]
        have hge : spec.penaltyCost ≤ max spec.penaltyCost (spec.maxDelayTol : ℝ) := le_max_left _ _
        constructor
        · intro hlt; linarith
        · rintro (⟨hnone, _⟩ | ⟨b', hsome, hfeas'⟩)
          · cases hnone
          · injection hsome with hb'; subst hb'; exact absurd hfeas' hfeas

/-- If SFC `h` requires a VNF not cached anywhere in `θ`, no active placement for `h` can be
feasible in `spec.withCaching θ`. -/
theorem not_placementFeasible_of_not_vnfSet_subset (spec : LSNSpec)
    {cap : Fin spec.satCount → ℕ} (θ : CachingStrategy spec.satCount spec.vnfCount cap)
    {h : Fin spec.sfcCount} (hnot : ¬ (spec.chains h).vnfSet ⊆ θ.networkCachedSet)
    (x : DPState (spec.withCaching θ)) (p : ActivePlacement (spec.withCaching θ) h) :
    ¬ PlacementFeasible (spec.withCaching θ) x p := by
  intro hfeas
  obtain ⟨F, hF_mem, hF_not⟩ := Finset.not_subset.mp hnot
  have hF_list : F ∈ (spec.chains h).vnfs := ((spec.chains h).mem_vnfSet_iff F).mp hF_mem
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hF_list
  rcases hfeas with ⟨_, _, _, _, _, _, _, _, _, _, _, hcached, _, _⟩
  let f : Fin (spec.chains h).vnfs.length := ⟨i, hi⟩
  have hcache_i := hcached f
  change (spec.chains h).vnfs[f] ∈ θ.satCachedSet (p.satAt (p.execSlots f)) at hcache_i
  have hget' : (spec.chains h).vnfs[f] = F := hget
  rw [hget'] at hcache_i
  exact hF_not (θ.satCachedSet_subset_networkCachedSet _ hcache_i)

/-- If no supported SFC's VNF set is contained in `θ.networkCachedSet`, then no bounded active
placement is feasible in `spec.withCaching θ`. -/
theorem not_placementFeasible_of_no_chain_covered (spec : LSNSpec)
    {cap : Fin spec.satCount → ℕ} (θ : CachingStrategy spec.satCount spec.vnfCount cap)
    (hnone : ¬ ∃ h : Fin spec.sfcCount, (spec.chains h).vnfSet ⊆ θ.networkCachedSet)
    (x : DPState (spec.withCaching θ)) (b : BoundedActivePlacement (spec.withCaching θ)) :
    ¬ PlacementFeasible (spec.withCaching θ) x b.toActivePlacement := by
  apply not_placementFeasible_of_not_vnfSet_subset spec θ
  intro hsub
  exact hnone ⟨b.sfc, hsub⟩

/-- **Non-serviceability under optimal DP placement**: when no SFC has all its VNFs cached across
the network in `θ`, the optimal DP greedy rule `dpGreedyRule` rejects every state
(`dpGreedyRule = none`). -/
theorem dpGreedyRule_eq_none_of_no_chain_covered {spec : LSNSpec} (hdist : IsArrivalDist spec)
    (hpen : 0 ≤ spec.penaltyCost) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {cap : Fin spec.satCount → ℕ} (θ : CachingStrategy spec.satCount spec.vnfCount cap)
    (hnone : ¬ ∃ h : Fin spec.sfcCount, (spec.chains h).vnfSet ⊆ θ.networkCachedSet)
    (x : DPState (spec.withCaching θ)) :
    dpGreedyRule (spec.withCaching θ) γ x = none := by
  have hpen' : 0 ≤ (spec.withCaching θ).penaltyCost := by simpa using hpen
  rcases dpGreedyRule_feasible_or_none (isArrivalDist_withCaching hdist θ) hpen' hγ₀ hγ₁ x with
    hres | ⟨b, _, hfeas⟩
  · exact hres
  · exact absurd hfeas (not_placementFeasible_of_no_chain_covered spec θ hnone x b)

/-- When `θ` covers no SFC's VNF set and every slot in `traj` carries an incoming request, the
empirical serving rate achieved by the optimal DP policy `dpGreedyRule` is identically $0$. -/
theorem empiricalServingRate_eq_zero_of_no_chain_covered {spec : LSNSpec}
    (hdist : IsArrivalDist spec) (hpen : 0 < spec.penaltyCost) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {cap : Fin spec.satCount → ℕ}
    (θ : CachingStrategy spec.satCount spec.vnfCount cap)
    (hnone : ¬ ∃ h : Fin spec.sfcCount, (spec.chains h).vnfSet ⊆ θ.networkCachedSet)
    (Ω : ℕ) (traj : Fin Ω → DPState (spec.withCaching θ))
    (hreq : ∀ t : Fin Ω, (traj t).request ≠ none) :
    empiricalServingRate spec θ (dpGreedyRule (spec.withCaching θ) γ) Ω traj = 0 := by
  rw [empiricalServingRate_def]
  have hsum : (∑ t : Fin Ω, servingIndicator
      (dpStageCost (spec.withCaching θ) (traj t)
        (dpGreedyRule (spec.withCaching θ) γ (traj t))) spec.penaltyCost) = 0 := by
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [dpGreedyRule_eq_none_of_no_chain_covered hdist hpen.le hγ₀ hγ₁ θ hnone (traj t)]
    obtain ⟨req, hreq_t⟩ := Option.ne_none_iff_exists'.mp (hreq t)
    rw [dpStageCost_none_of_some (spec.withCaching θ) hreq_t, LSNSpec.withCaching_penaltyCost]
    exact servingIndicator_of_not_lt (lt_irrefl _)
  rw [hsum, mul_zero]

end CachingStrategyAndServingRate

section SearchSpaceAndCombinatorics

/-- Union $\bigcup_{h \in \mathbb{H}} \mathbb{S}_h$ of all VNFs appearing in at least one supported
SFC of `spec`. -/
@[expose] def LSNSpec.activeVnfUnion (spec : LSNSpec) : Finset (Fin spec.vnfCount) :=
  Finset.univ.biUnion (fun h ↦ (spec.chains h).vnfSet)

/-- Unfolding formula for `LSNSpec.activeVnfUnion`. -/
lemma LSNSpec.activeVnfUnion_def (spec : LSNSpec) :
    spec.activeVnfUnion = Finset.univ.biUnion (fun h ↦ (spec.chains h).vnfSet) := by rfl

/-- Membership characterization for `LSNSpec.activeVnfUnion`. -/
@[grind =]
lemma LSNSpec.mem_activeVnfUnion_iff (spec : LSNSpec) (f : Fin spec.vnfCount) :
    f ∈ spec.activeVnfUnion ↔ ∃ h : Fin spec.sfcCount, f ∈ (spec.chains h).vnfSet := by
  simp [LSNSpec.activeVnfUnion_def spec]

/-- Set-valued VNF caching strategies over candidate VNF universe `U`: each satellite `v` caches a
subset $\mathbb{F}_v \subseteq U$ of size `cap v` (no VNF cached more than once per satellite). -/
@[expose] def SetCachingStrategy {F_cnt : ℕ} (U : Finset (Fin F_cnt)) (V : ℕ)
    (cap : Fin V → ℕ) : Type :=
  (v : Fin V) → {S : Finset (Fin F_cnt) // S ⊆ U ∧ S.card = cap v}

/-- Unfolding formula for `SetCachingStrategy`. -/
lemma setCachingStrategy_def {F_cnt : ℕ} (U : Finset (Fin F_cnt)) (V : ℕ) (cap : Fin V → ℕ) :
    SetCachingStrategy U V cap =
      ((v : Fin V) → {S : Finset (Fin F_cnt) // S ⊆ U ∧ S.card = cap v}) := by rfl

/-- Finite-type instance for `SetCachingStrategy U V cap`. -/
instance {F_cnt : ℕ} (U : Finset (Fin F_cnt)) (V : ℕ) (cap : Fin V → ℕ) :
    Fintype (SetCachingStrategy U V cap) :=
  Pi.instFintype

/-- Decidable-equality instance for `SetCachingStrategy U V cap`. -/
instance {F_cnt : ℕ} (U : Finset (Fin F_cnt)) (V : ℕ) (cap : Fin V → ℕ) :
    DecidableEq (SetCachingStrategy U V cap) :=
  Fintype.decidablePiFintype

/-- Extensionality for `SetCachingStrategy`. -/
@[ext]
lemma SetCachingStrategy.ext {F_cnt : ℕ} {U : Finset (Fin F_cnt)} {V : ℕ} {cap : Fin V → ℕ}
    {θ₁ θ₂ : SetCachingStrategy U V cap} (h : ∀ v, (θ₁ v).1 = (θ₂ v).1) : θ₁ = θ₂ :=
  funext fun v ↦ Subtype.ext (h v)

/-- Network-wide union $\bigcup_{v=1}^V \mathbb{F}_v$ of cached VNFs for `SetCachingStrategy`. -/
@[expose] def SetCachingStrategy.networkCachedSet {F_cnt : ℕ} {U : Finset (Fin F_cnt)} {V : ℕ}
    {cap : Fin V → ℕ} (θ : SetCachingStrategy U V cap) : Finset (Fin F_cnt) :=
  Finset.univ.biUnion (fun v ↦ (θ v).1)

/-- Unfolding formula for `SetCachingStrategy.networkCachedSet`. -/
lemma SetCachingStrategy.networkCachedSet_def {F_cnt : ℕ} {U : Finset (Fin F_cnt)} {V : ℕ}
    {cap : Fin V → ℕ} (θ : SetCachingStrategy U V cap) :
    θ.networkCachedSet = Finset.univ.biUnion (fun v ↦ (θ v).1) := by rfl

/-- Membership characterization for `SetCachingStrategy.networkCachedSet`. -/
@[grind =]
lemma SetCachingStrategy.mem_networkCachedSet_iff {F_cnt : ℕ} {U : Finset (Fin F_cnt)} {V : ℕ}
    {cap : Fin V → ℕ} (θ : SetCachingStrategy U V cap) (f : Fin F_cnt) :
    f ∈ θ.networkCachedSet ↔ ∃ v : Fin V, f ∈ (θ v).1 := by
  simp [SetCachingStrategy.networkCachedSet_def]

/-- Every set-caching strategy `θ : SetCachingStrategy U V cap` is realized by an ordered
`CachingStrategy V F_cnt cap` whose per-satellite slot assignment `ϑ v` is injective (no duplicate
VNF on any satellite). -/
theorem exists_injective_cachingStrategy {F_cnt : ℕ} {U : Finset (Fin F_cnt)} {V : ℕ}
    {cap : Fin V → ℕ} (θ : SetCachingStrategy U V cap) :
    ∃ ϑ : CachingStrategy V F_cnt cap,
      (∀ v : Fin V, Function.Injective (ϑ v)) ∧
      (∀ v : Fin V, ϑ.satCachedSet v = (θ v).1) := by
  classical
  let e : ∀ v : Fin V, (θ v).1 ≃ Fin (cap v) :=
    fun v ↦ (θ v).1.equivFinOfCardEq (θ v).2.2
  let ϑ : CachingStrategy V F_cnt cap := fun v k ↦ ((e v).symm k).1
  refine ⟨ϑ, fun v k₁ k₂ hk ↦ ?_, fun v ↦ ?_⟩
  · exact (e v).symm.injective (Subtype.ext hk)
  · ext f
    rw [ϑ.mem_satCachedSet_iff]
    constructor
    · rintro ⟨k, rfl⟩
      exact ((e v).symm k).2
    · intro hf
      refine ⟨e v ⟨f, hf⟩, ?_⟩
      simp [ϑ]

private def subsetCardEquiv {α : Type*} (U : Finset α) (k : ℕ) :
    {S : Finset α // S ⊆ U ∧ S.card = k} ≃ {T : Finset U // T.card = k} where
  toFun S :=
    ⟨S.1.attach.map
        ⟨fun x : {y // y ∈ S.1} ↦ (⟨x.1, S.2.1 x.2⟩ : U),
          fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : U → α) h)⟩,
      by rw [Finset.card_map, Finset.card_attach, S.2.2]⟩
  invFun T :=
    ⟨T.1.map ⟨Subtype.val, Subtype.val_injective⟩,
      fun x hx ↦ by obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx; exact y.2,
      by rw [Finset.card_map, T.2]⟩
  left_inv S := by
    ext x
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨y, ⟨z, _, rfl⟩, rfl⟩
      exact z.2
    · intro hx
      exact ⟨⟨x, S.2.1 hx⟩, ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
  right_inv T := by
    ext ⟨x, hx⟩
    rw [Finset.mem_map]
    constructor
    · rintro ⟨z, _, h⟩
      obtain ⟨w, hwT, hzw⟩ := Finset.mem_map.mp z.2
      have hwx : w.1 = x := hzw.trans (congrArg (Subtype.val : U → α) h)
      have hweq : w = ⟨x, hx⟩ := Subtype.ext hwx
      rwa [← hweq]
    · intro hxT
      have hxMap : x ∈ T.1.map ⟨Subtype.val, Subtype.val_injective⟩ :=
        Finset.mem_map.mpr ⟨⟨x, hx⟩, hxT, rfl⟩
      exact ⟨⟨x, hxMap⟩, Finset.mem_attach _ _, rfl⟩

/-- The number of per-satellite duplicate-free caching strategies over a VNF universe $U$ with
capacities $|\mathbb{F}_v|$ equals $\prod_{v=1}^V \binom{|U|}{|\mathbb{F}_v|}$. -/
theorem card_setCachingStrategy {F_cnt : ℕ} (U : Finset (Fin F_cnt)) (V : ℕ) (cap : Fin V → ℕ) :
    Fintype.card (SetCachingStrategy U V cap) = ∏ v : Fin V, Nat.choose U.card (cap v) := by
  classical
  change Fintype.card ((v : Fin V) → {S : Finset (Fin F_cnt) // S ⊆ U ∧ S.card = cap v}) =
    ∏ v : Fin V, Nat.choose U.card (cap v)
  rw [Fintype.card_pi]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [Fintype.card_congr (subsetCardEquiv U (cap v)), Fintype.card_finset_len, Fintype.card_coe]

/-- Valid set-caching search space $\boldsymbol{\Theta}$: set-caching strategies over
$\bigcup_{h \in \mathbb{H}} \mathbb{S}_h$ with no duplicate VNFs on any satellite such that
$\exists h \in \mathbb{H},\; \mathbb{S}_h \subseteq \boldsymbol{\theta}$. -/
@[expose] def ValidSetCachingStrategy (spec : LSNSpec) (cap : Fin spec.satCount → ℕ) : Type :=
  {θ : SetCachingStrategy spec.activeVnfUnion spec.satCount cap //
    ∃ h : Fin spec.sfcCount, (spec.chains h).vnfSet ⊆ θ.networkCachedSet}

/-- Unfolding formula for `ValidSetCachingStrategy`. -/
lemma validSetCachingStrategy_def (spec : LSNSpec) (cap : Fin spec.satCount → ℕ) :
    ValidSetCachingStrategy spec cap =
      {θ : SetCachingStrategy spec.activeVnfUnion spec.satCount cap //
        ∃ h : Fin spec.sfcCount, (spec.chains h).vnfSet ⊆ θ.networkCachedSet} := by rfl

/-- Finite-type instance for `ValidSetCachingStrategy spec cap`. -/
instance (spec : LSNSpec) (cap : Fin spec.satCount → ℕ) :
    Fintype (ValidSetCachingStrategy spec cap) :=
  Subtype.fintype _

/-- Decidable-equality instance for `ValidSetCachingStrategy spec cap`. -/
instance (spec : LSNSpec) (cap : Fin spec.satCount → ℕ) :
    DecidableEq (ValidSetCachingStrategy spec cap) :=
  Subtype.instDecidableEq

/-- The valid search space cardinality $|\boldsymbol{\Theta}|$ is bounded above by the product of
binomial coefficients $\prod_{v=1}^V \binom{|\bigcup_h \mathbb{S}_h|}{|\mathbb{F}_v|}$. -/
theorem card_validSetCachingStrategy_le (spec : LSNSpec) (cap : Fin spec.satCount → ℕ) :
    Fintype.card (ValidSetCachingStrategy spec cap) ≤
      ∏ v : Fin spec.satCount, Nat.choose spec.activeVnfUnion.card (cap v) := by
  rw [← card_setCachingStrategy spec.activeVnfUnion spec.satCount cap]
  exact Fintype.card_subtype_le _

end SearchSpaceAndCombinatorics

section GaussianProcessSurrogate

/-- Injective Euclidean one-hot feature embedding of ordered caching strategies into
$\mathbb{R}^{\sum_v |\mathbb{F}_v| \cdot F}$. -/
noncomputable def cacheEmbed {V F_cnt : ℕ} {cap : Fin V → ℕ}
    (θ : CachingStrategy V F_cnt cap) :
    EuclideanSpace ℝ ((v : Fin V) × Fin (cap v) × Fin F_cnt) :=
  WithLp.toLp 2 (fun idx ↦ if θ idx.1 idx.2.1 = idx.2.2 then (1 : ℝ) else 0)

/-- Unfolding formula for `cacheEmbed`. -/
lemma cacheEmbed_def {V F_cnt : ℕ} {cap : Fin V → ℕ}
    (θ : CachingStrategy V F_cnt cap) :
    cacheEmbed θ =
      WithLp.toLp 2 (fun idx ↦ if θ idx.1 idx.2.1 = idx.2.2 then (1 : ℝ) else 0) := by rfl

/-- `cacheEmbed` is injective on `CachingStrategy V F_cnt cap`. -/
theorem cacheEmbed_injective {V F_cnt : ℕ} {cap : Fin V → ℕ} :
    Function.Injective (cacheEmbed (V := V) (F_cnt := F_cnt) (cap := cap)) := by
  intro θ₁ θ₂ h
  apply CachingStrategy.ext
  intro v k
  have hcoord := congrFun (congrArg WithLp.ofLp h) ⟨v, k, θ₁ v k⟩
  simp only [cacheEmbed_def, WithLp.ofLp_toLp, ↓reduceIte] at hcoord
  by_cases heq : θ₂ v k = θ₁ v k
  · exact heq.symm
  · simp [heq] at hcoord

/-- Squared-exponential radial basis function (RBF) covariance kernel on caching strategies:
$\mathcal{K}(\boldsymbol{\theta}, \boldsymbol{\theta}') =
\exp(-\|\boldsymbol{\theta} - \boldsymbol{\theta}'\|^2 / (2\beta^2))$. -/
noncomputable def cachingRBFKernel {V F_cnt : ℕ} {cap : Fin V → ℕ} (β : ℝ)
    (θ θ' : CachingStrategy V F_cnt cap) : ℝ :=
  ProbabilityTheory.squaredExpKernel 1 β (cacheEmbed θ) (cacheEmbed θ')

/-- Unfolding formula for `cachingRBFKernel`. -/
lemma cachingRBFKernel_def {V F_cnt : ℕ} {cap : Fin V → ℕ} (β : ℝ)
    (θ θ' : CachingStrategy V F_cnt cap) :
    cachingRBFKernel β θ θ' =
      ProbabilityTheory.squaredExpKernel 1 β (cacheEmbed θ) (cacheEmbed θ') := by rfl

/-- Diagonal evaluation `cachingRBFKernel β θ θ = 1`. -/
@[simp, grind =]
lemma cachingRBFKernel_self {V F_cnt : ℕ} {cap : Fin V → ℕ} (β : ℝ)
    (θ : CachingStrategy V F_cnt cap) :
    cachingRBFKernel β θ θ = 1 :=
  ProbabilityTheory.squaredExpKernel_self 1 β (cacheEmbed θ)

/-- Symmetry `cachingRBFKernel β θ θ' = cachingRBFKernel β θ' θ`. -/
lemma cachingRBFKernel_comm {V F_cnt : ℕ} {cap : Fin V → ℕ} (β : ℝ)
    (θ θ' : CachingStrategy V F_cnt cap) :
    cachingRBFKernel β θ θ' = cachingRBFKernel β θ' θ :=
  ProbabilityTheory.squaredExpKernel_comm 1 β (cacheEmbed θ) (cacheEmbed θ')

/-- Strict positivity `0 < cachingRBFKernel β θ θ'`. -/
lemma cachingRBFKernel_pos {V F_cnt : ℕ} {cap : Fin V → ℕ} (β : ℝ)
    (θ θ' : CachingStrategy V F_cnt cap) :
    0 < cachingRBFKernel β θ θ' :=
  ProbabilityTheory.squaredExpKernel_pos zero_lt_one β (cacheEmbed θ) (cacheEmbed θ')

/-- Upper bound `cachingRBFKernel β θ θ' ≤ 1`. -/
lemma cachingRBFKernel_le_one {V F_cnt : ℕ} {cap : Fin V → ℕ} (β : ℝ)
    (θ θ' : CachingStrategy V F_cnt cap) :
    cachingRBFKernel β θ θ' ≤ 1 :=
  ProbabilityTheory.squaredExpKernel_le zero_le_one β (cacheEmbed θ) (cacheEmbed θ')

/-- RBF Gram matrix $\mathcal{K}(\tilde{\boldsymbol{\Theta}}, \tilde{\boldsymbol{\Theta}})$ on
an indexed family of caching strategies `train : ι → CachingStrategy V F_cnt cap`. -/
noncomputable def cachingRBFGramMatrix {ι : Type*} {V F_cnt : ℕ} {cap : Fin V → ℕ} (β : ℝ)
    (train : ι → CachingStrategy V F_cnt cap) : Matrix ι ι ℝ :=
  ProbabilityTheory.squaredExpGramMatrix 1 β (cacheEmbed ∘ train)

/-- Unfolding formula for `cachingRBFGramMatrix`. -/
lemma cachingRBFGramMatrix_def {ι : Type*} {V F_cnt : ℕ} {cap : Fin V → ℕ} (β : ℝ)
    (train : ι → CachingStrategy V F_cnt cap) :
    cachingRBFGramMatrix β train =
      ProbabilityTheory.squaredExpGramMatrix 1 β (cacheEmbed ∘ train) := by rfl

/-- Entrywise evaluation of `cachingRBFGramMatrix`. -/
@[simp, grind =]
lemma cachingRBFGramMatrix_apply {ι : Type*} {V F_cnt : ℕ} {cap : Fin V → ℕ} (β : ℝ)
    (train : ι → CachingStrategy V F_cnt cap) (i j : ι) :
    cachingRBFGramMatrix β train i j = cachingRBFKernel β (train i) (train j) := by rfl

/-- Unit diagonal entries `cachingRBFGramMatrix β train i i = 1`. -/
@[grind =]
lemma cachingRBFGramMatrix_diag {ι : Type*} {V F_cnt : ℕ} {cap : Fin V → ℕ} (β : ℝ)
    (train : ι → CachingStrategy V F_cnt cap) (i : ι) :
    cachingRBFGramMatrix β train i i = 1 :=
  cachingRBFKernel_self β (train i)

/-- Symmetry of the RBF Gram matrix `cachingRBFGramMatrix β train`. -/
lemma isSymm_cachingRBFGramMatrix {ι : Type*} {V F_cnt : ℕ} {cap : Fin V → ℕ} (β : ℝ)
    (train : ι → CachingStrategy V F_cnt cap) :
    (cachingRBFGramMatrix β train).IsSymm :=
  ProbabilityTheory.isSymm_squaredExpGramMatrix 1 β (cacheEmbed ∘ train)

/-- For any pairwise distinct training strategies (`Function.Injective train`) and length scale
$\beta \ne 0$, the RBF Gram matrix
$\mathcal{K}(\tilde{\boldsymbol{\Theta}}, \tilde{\boldsymbol{\Theta}})$
is strictly positive definite. -/
theorem posDef_cachingRBFGramMatrix {ι : Type*} {V F_cnt : ℕ} {cap : Fin V → ℕ} {β : ℝ}
    {train : ι → CachingStrategy V F_cnt cap} (htrain : Function.Injective train) (hβ : β ≠ 0) :
    (cachingRBFGramMatrix β train).PosDef :=
  ProbabilityTheory.posDef_squaredExpGramMatrix (cacheEmbed_injective.comp htrain) zero_lt_one hβ

/-- For any finite pairwise distinct training set (`Function.Injective train`) and $\beta \ne 0$,
the RBF Gram matrix $\mathcal{K}(\tilde{\boldsymbol{\Theta}}, \tilde{\boldsymbol{\Theta}})$
is invertible (`IsUnit`). -/
theorem isUnit_cachingRBFGramMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] {V F_cnt : ℕ}
    {cap : Fin V → ℕ} {β : ℝ} {train : ι → CachingStrategy V F_cnt cap}
    (htrain : Function.Injective train) (hβ : β ≠ 0) :
    IsUnit (cachingRBFGramMatrix β train) :=
  ProbabilityTheory.isUnit_squaredExpGramMatrix (cacheEmbed_injective.comp htrain) zero_lt_one hβ

/-- Positive-exponent unsquared radial kernel
$\mathcal{K}_{\mathrm{lit}}(\boldsymbol{\theta}, \boldsymbol{\theta}') =
\exp\left(+\frac{1}{2\beta^2}\|\boldsymbol{\theta} - \boldsymbol{\theta}'\|\right)$. -/
noncomputable def literalPosExpKernel {V F_cnt : ℕ} {cap : Fin V → ℕ} (β : ℝ)
    (θ θ' : CachingStrategy V F_cnt cap) : ℝ :=
  Real.exp ((1 / (2 * β ^ 2)) * ‖cacheEmbed θ - cacheEmbed θ'‖)

/-- Unfolding formula for `literalPosExpKernel`. -/
lemma literalPosExpKernel_def {V F_cnt : ℕ} {cap : Fin V → ℕ} (β : ℝ)
    (θ θ' : CachingStrategy V F_cnt cap) :
    literalPosExpKernel β θ θ' =
      Real.exp ((1 / (2 * β ^ 2)) * ‖cacheEmbed θ - cacheEmbed θ'‖) := by rfl

/-- For any two distinct caching strategies $\boldsymbol{\theta}_1 \ne \boldsymbol{\theta}_2$ and
any $\beta \ne 0$, the $2 \times 2$ Gram matrix of `literalPosExpKernel` has quadratic form
$2(1 - \exp(\|\boldsymbol{\theta}_1 - \boldsymbol{\theta}_2\| / (2\beta^2))) < 0$ at $w = (1, -1)$
and therefore fails `Matrix.PosSemidef`. -/
theorem not_posSemidef_literalPosExpKernel {V F_cnt : ℕ} {cap : Fin V → ℕ} {β : ℝ} (hβ : β ≠ 0)
    {θ₁ θ₂ : CachingStrategy V F_cnt cap} (hne : θ₁ ≠ θ₂) :
    ¬ (Matrix.of fun i j : Fin 2 ↦
      literalPosExpKernel β ((![θ₁, θ₂] : Fin 2 → CachingStrategy V F_cnt cap) i)
        ((![θ₁, θ₂] : Fin 2 → CachingStrategy V F_cnt cap) j)).PosSemidef := by
  intro hpsd
  have hnorm_pos : 0 < ‖cacheEmbed θ₁ - cacheEmbed θ₂‖ :=
    norm_sub_pos_iff.mpr fun heq ↦ hne (cacheEmbed_injective heq)
  have hβ_pos : 0 < 1 / (2 * β ^ 2) := by positivity
  have hk_gt : 1 < literalPosExpKernel β θ₁ θ₂ := by
    rw [literalPosExpKernel_def]
    exact Real.one_lt_exp_iff.mpr (mul_pos hβ_pos hnorm_pos)
  have hdiag1 : literalPosExpKernel β θ₁ θ₁ = 1 := by simp [literalPosExpKernel_def]
  have hdiag2 : literalPosExpKernel β θ₂ θ₂ = 1 := by simp [literalPosExpKernel_def]
  have hsymm : literalPosExpKernel β θ₂ θ₁ = literalPosExpKernel β θ₁ θ₂ := by
    simp only [literalPosExpKernel_def, norm_sub_rev]
  let pair : Fin 2 → CachingStrategy V F_cnt cap := ![θ₁, θ₂]
  let w : Fin 2 → ℝ := ![1, -1]
  have hnonneg : 0 ≤ star w ⬝ᵥ
      ((Matrix.of fun i j : Fin 2 ↦ literalPosExpKernel β (pair i) (pair j)) *ᵥ w) :=
    hpsd.dotProduct_mulVec_nonneg w
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, hdiag1, hdiag2, hsymm, pair, w] at hnonneg
  linarith

/-- Cross-covariance vector $\mathcal{K}(\boldsymbol{\theta}, \tilde{\boldsymbol{\Theta}})$
between candidate strategy `θ` and training strategies `train`. -/
noncomputable def gpCrossCovVec {N V F_cnt : ℕ} {cap : Fin V → ℕ} (β : ℝ)
    (train : Fin N → CachingStrategy V F_cnt cap)
    (θ : CachingStrategy V F_cnt cap) : Fin N → ℝ :=
  fun i ↦ cachingRBFKernel β θ (train i)

/-- Unfolding formula for `gpCrossCovVec`. -/
lemma gpCrossCovVec_def {N V F_cnt : ℕ} {cap : Fin V → ℕ} (β : ℝ)
    (train : Fin N → CachingStrategy V F_cnt cap)
    (θ : CachingStrategy V F_cnt cap) :
    gpCrossCovVec β train θ = fun i ↦ cachingRBFKernel β θ (train i) := by rfl

/-- GP posterior mean $\dot{\mu}(\boldsymbol{\theta})$, expressed via
`ProbabilityTheory.simpleKrigingPredMean`. -/
noncomputable def gpPosteriorMean {N V F_cnt : ℕ} {cap : Fin V → ℕ} (β : ℝ)
    (train : Fin N → CachingStrategy V F_cnt cap) (yTrain : Fin N → ℝ)
    (μ₀ : CachingStrategy V F_cnt cap → ℝ) (θ : CachingStrategy V F_cnt cap) : ℝ :=
  ProbabilityTheory.simpleKrigingPredMean
    (cachingRBFGramMatrix β train)
    (Matrix.replicateRow (Fin 1) (gpCrossCovVec β train θ))
    yTrain
    (fun i ↦ μ₀ (train i))
    (fun _ ↦ μ₀ θ)
    0

/-- Unfolding formula for `gpPosteriorMean`. -/
lemma gpPosteriorMean_def {N V F_cnt : ℕ} {cap : Fin V → ℕ} (β : ℝ)
    (train : Fin N → CachingStrategy V F_cnt cap) (yTrain : Fin N → ℝ)
    (μ₀ : CachingStrategy V F_cnt cap → ℝ) (θ : CachingStrategy V F_cnt cap) :
    gpPosteriorMean β train yTrain μ₀ θ =
      ProbabilityTheory.simpleKrigingPredMean
        (cachingRBFGramMatrix β train)
        (Matrix.replicateRow (Fin 1) (gpCrossCovVec β train θ))
        yTrain
        (fun i ↦ μ₀ (train i))
        (fun _ ↦ μ₀ θ)
        0 := by rfl

/-- GP posterior variance $\dot{\sigma}^2(\boldsymbol{\theta})$ at candidate strategy `θ`,
expressed via `ProbabilityTheory.simpleKrigingVar`. -/
noncomputable def gpPosteriorVar {N V F_cnt : ℕ} {cap : Fin V → ℕ} (β : ℝ)
    (train : Fin N → CachingStrategy V F_cnt cap)
    (θ : CachingStrategy V F_cnt cap) : ℝ :=
  ProbabilityTheory.simpleKrigingVar
    (cachingRBFGramMatrix β train)
    (gpCrossCovVec β train θ)
    1

/-- Unfolding formula for `gpPosteriorVar`. -/
lemma gpPosteriorVar_def {N V F_cnt : ℕ} {cap : Fin V → ℕ} (β : ℝ)
    (train : Fin N → CachingStrategy V F_cnt cap)
    (θ : CachingStrategy V F_cnt cap) :
    gpPosteriorVar β train θ =
      ProbabilityTheory.simpleKrigingVar
        (cachingRBFGramMatrix β train)
        (gpCrossCovVec β train θ)
        1 := by rfl

/-- GP posterior standard deviation
$\dot{\sigma}(\boldsymbol{\theta}) = \sqrt{\dot{\sigma}^2(\boldsymbol{\theta})}$. -/
noncomputable def gpPosteriorStd {N V F_cnt : ℕ} {cap : Fin V → ℕ} (β : ℝ)
    (train : Fin N → CachingStrategy V F_cnt cap)
    (θ : CachingStrategy V F_cnt cap) : ℝ :=
  ProbabilityTheory.simpleKrigingStd
    (cachingRBFGramMatrix β train)
    (gpCrossCovVec β train θ)
    1

/-- Unfolding formula for `gpPosteriorStd`. -/
lemma gpPosteriorStd_def {N V F_cnt : ℕ} {cap : Fin V → ℕ} (β : ℝ)
    (train : Fin N → CachingStrategy V F_cnt cap)
    (θ : CachingStrategy V F_cnt cap) :
    gpPosteriorStd β train θ =
      ProbabilityTheory.simpleKrigingStd
        (cachingRBFGramMatrix β train)
        (gpCrossCovVec β train θ)
        1 := by rfl

/-- Multi-target GP posterior covariance matrix
$\mathcal{K}_{\mathrm{post}}(\mathbb{\Delta}, \mathbb{\Delta})$
on a candidate family `test : Fin M → CachingStrategy V F_cnt cap` via
`ProbabilityTheory.simpleKrigingPredCov`. -/
noncomputable def gpPosteriorCov {N M V F_cnt : ℕ} {cap : Fin V → ℕ} (β : ℝ)
    (train : Fin N → CachingStrategy V F_cnt cap)
    (test : Fin M → CachingStrategy V F_cnt cap) : Matrix (Fin M) (Fin M) ℝ :=
  ProbabilityTheory.simpleKrigingPredCov
    (cachingRBFGramMatrix β test)
    (Matrix.of fun j i ↦ cachingRBFKernel β (test j) (train i))
    (cachingRBFGramMatrix β train)

/-- Unfolding formula for `gpPosteriorCov`. -/
lemma gpPosteriorCov_def {N M V F_cnt : ℕ} {cap : Fin V → ℕ} (β : ℝ)
    (train : Fin N → CachingStrategy V F_cnt cap)
    (test : Fin M → CachingStrategy V F_cnt cap) :
    gpPosteriorCov β train test =
      ProbabilityTheory.simpleKrigingPredCov
        (cachingRBFGramMatrix β test)
        (Matrix.of fun j i ↦ cachingRBFKernel β (test j) (train i))
        (cachingRBFGramMatrix β train) := by rfl

/-- Diagonal entries of `gpPosteriorCov` equal `gpPosteriorVar` at each candidate point. -/
theorem gpPosteriorCov_diag_eq_gpPosteriorVar {N M V F_cnt : ℕ} {cap : Fin V → ℕ} (β : ℝ)
    (train : Fin N → CachingStrategy V F_cnt cap)
    (test : Fin M → CachingStrategy V F_cnt cap) (j : Fin M) :
    gpPosteriorCov β train test j j = gpPosteriorVar β train (test j) := by
  rw [gpPosteriorCov_def, gpPosteriorVar_def]
  exact ProbabilityTheory.simpleKrigingPredCov_diag_eq_simpleKrigingVar
    (Matrix.of fun j i ↦ cachingRBFKernel β (test j) (train i))
    (cachingRBFGramMatrix β train)
    (cachingRBFGramMatrix_diag β test j)

/-- Under constant prior mean $\mu_0 \equiv \mu$, `gpPosteriorMean` reduces to scalar
`ProbabilityTheory.simpleKrigingMean`. -/
theorem gpPosteriorMean_const_eq_simpleKrigingMean {N V F_cnt : ℕ} {cap : Fin V → ℕ} (β : ℝ)
    (train : Fin N → CachingStrategy V F_cnt cap) (yTrain : Fin N → ℝ) (μ : ℝ)
    (θ : CachingStrategy V F_cnt cap) :
    gpPosteriorMean β train yTrain (fun _ ↦ μ) θ =
      ProbabilityTheory.simpleKrigingMean
        (cachingRBFGramMatrix β train) (gpCrossCovVec β train θ) yTrain μ := by
  rw [gpPosteriorMean_def]
  exact ProbabilityTheory.simpleKrigingPredMean_replicateRow_apply
    (isSymm_cachingRBFGramMatrix β train) (gpCrossCovVec β train θ) yTrain μ

/-- **Exact training-site interpolation**: for pairwise distinct training strategies and
$\beta \ne 0$, the GP posterior mean interpolates every training observation:
$\dot{\mu}(\tilde{\boldsymbol{\theta}}_i) = M_{\Pi}(\tilde{\boldsymbol{\theta}}_i)$. -/
theorem gpPosteriorMean_at_train {N V F_cnt : ℕ} {cap : Fin V → ℕ} {β : ℝ}
    {train : Fin N → CachingStrategy V F_cnt cap} (htrain : Function.Injective train)
    (hβ : β ≠ 0) (yTrain : Fin N → ℝ) (μ₀ : CachingStrategy V F_cnt cap → ℝ) (i : Fin N) :
    gpPosteriorMean β train yTrain μ₀ (train i) = yTrain i := by
  have hunit : IsUnit (cachingRBFGramMatrix β train).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cachingRBFGramMatrix htrain hβ)
  have hcol : gpCrossCovVec β train (train i) =
      cachingRBFGramMatrix β train *ᵥ Pi.single i 1 := by
    ext j
    rw [gpCrossCovVec_def]
    dsimp only
    rw [cachingRBFKernel_comm, ← cachingRBFGramMatrix_apply]
    simp [Matrix.mulVec_single]
  have hinv : (cachingRBFGramMatrix β train)⁻¹ *ᵥ gpCrossCovVec β train (train i) =
      Pi.single i 1 := by
    rw [hcol, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  rw [gpPosteriorMean_def, ProbabilityTheory.simpleKrigingPredMean_apply]
  have hrow : (Matrix.replicateRow (Fin 1) (gpCrossCovVec β train (train i)) *ᵥ
      ((cachingRBFGramMatrix β train)⁻¹ *ᵥ (yTrain - fun j ↦ μ₀ (train j)))) 0 =
      dotProduct (gpCrossCovVec β train (train i))
        ((cachingRBFGramMatrix β train)⁻¹ *ᵥ (yTrain - fun j ↦ μ₀ (train j))) := rfl
  rw [hrow, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, (isSymm_cachingRBFGramMatrix β train).inv.eq, hinv,
    dotProduct_comm, dotProduct_single, mul_one, Pi.sub_apply]
  ring

/-- **Zero posterior variance at training sites**: for pairwise distinct training strategies and
$\beta \ne 0$, $\dot{\sigma}^2(\tilde{\boldsymbol{\theta}}_i) = 0$. -/
theorem gpPosteriorVar_at_train_eq_zero {N V F_cnt : ℕ} {cap : Fin V → ℕ} {β : ℝ}
    {train : Fin N → CachingStrategy V F_cnt cap} (htrain : Function.Injective train)
    (hβ : β ≠ 0) (i : Fin N) :
    gpPosteriorVar β train (train i) = 0 := by
  have hdet : (cachingRBFGramMatrix β train).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cachingRBFGramMatrix htrain hβ)).ne_zero
  have hcol : gpCrossCovVec β train (train i) = fun j ↦ cachingRBFGramMatrix β train j i := by
    ext j
    rw [gpCrossCovVec_def]
    dsimp only
    rw [cachingRBFKernel_comm, cachingRBFGramMatrix_apply]
  rw [gpPosteriorVar_def, hcol]
  exact ProbabilityTheory.simpleKrigingVar_col_eq_zero hdet
    (cachingRBFGramMatrix_diag β train i) 1

/-- Zero posterior standard deviation $\dot{\sigma}(\tilde{\boldsymbol{\theta}}_i) = 0$ at
training sites when `train` is injective and $\beta \ne 0$. -/
theorem gpPosteriorStd_at_train_eq_zero {N V F_cnt : ℕ} {cap : Fin V → ℕ} {β : ℝ}
    {train : Fin N → CachingStrategy V F_cnt cap} (htrain : Function.Injective train)
    (hβ : β ≠ 0) (i : Fin N) :
    gpPosteriorStd β train (train i) = 0 := by
  have hvar := gpPosteriorVar_at_train_eq_zero htrain hβ i
  rw [gpPosteriorVar_def, ProbabilityTheory.simpleKrigingVar_def, one_mul] at hvar
  rw [gpPosteriorStd_def, ProbabilityTheory.simpleKrigingStd_def, hvar, Real.sqrt_zero, mul_zero]

/-- **Strict positivity of posterior variance at unevaluated strategies**: if `train` is injective,
$\beta \ne 0$, and $\boldsymbol{\theta} \notin \mathrm{range}(\mathrm{train})$, then
$0 < \dot{\sigma}^2(\boldsymbol{\theta})$. -/
theorem gpPosteriorVar_pos_of_not_mem_range {N V F_cnt : ℕ} {cap : Fin V → ℕ} {β : ℝ}
    {train : Fin N → CachingStrategy V F_cnt cap} (htrain : Function.Injective train)
    (hβ : β ≠ 0) {θ : CachingStrategy V F_cnt cap} (hnot : θ ∉ Set.range train) :
    0 < gpPosteriorVar β train θ := by
  let aug : Fin N ⊕ Fin 1 → CachingStrategy V F_cnt cap := Sum.elim train (fun _ ↦ θ)
  have haug : Function.Injective aug := by
    intro a b hab
    rcases a with i | i <;> rcases b with j | j
    · exact congrArg Sum.inl (htrain hab)
    · exact absurd ⟨i, hab⟩ hnot
    · exact absurd ⟨j, hab.symm⟩ hnot
    · exact congrArg Sum.inr (Subsingleton.elim i j)
  have hB_pd : (cachingRBFGramMatrix β aug).PosDef := posDef_cachingRBFGramMatrix haug hβ
  have hblock_eq : cachingRBFGramMatrix β aug =
      Matrix.fromBlocks (cachingRBFGramMatrix β train)
        (Matrix.replicateCol (Fin 1) (gpCrossCovVec β train θ))
        (Matrix.replicateRow (Fin 1) (gpCrossCovVec β train θ))
        (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext a b
    rcases a with i | i <;> rcases b with j | j
    · rfl
    · change cachingRBFKernel β (train i) θ = cachingRBFKernel β θ (train i)
      exact cachingRBFKernel_comm β (train i) θ
    · rfl
    · fin_cases i; fin_cases j
      change cachingRBFKernel β θ θ = 1
      exact cachingRBFKernel_self β θ
  rw [hblock_eq] at hB_pd
  rw [gpPosteriorVar_def]
  exact ProbabilityTheory.simpleKrigingVar_pos_of_fromBlocks_posDef hB_pd zero_lt_one

/-- Strict positivity of posterior standard deviation $0 < \dot{\sigma}(\boldsymbol{\theta})$
at unevaluated strategies $\boldsymbol{\theta} \notin \mathrm{range}(\mathrm{train})$. -/
theorem gpPosteriorStd_pos_of_not_mem_range {N V F_cnt : ℕ} {cap : Fin V → ℕ} {β : ℝ}
    {train : Fin N → CachingStrategy V F_cnt cap} (htrain : Function.Injective train)
    (hβ : β ≠ 0) {θ : CachingStrategy V F_cnt cap} (hnot : θ ∉ Set.range train) :
    0 < gpPosteriorStd β train θ := by
  have hvar := gpPosteriorVar_pos_of_not_mem_range htrain hβ hnot
  rw [gpPosteriorVar_def, ProbabilityTheory.simpleKrigingVar_def, one_mul] at hvar
  rw [gpPosteriorStd_def, ProbabilityTheory.simpleKrigingStd_def, one_mul]
  exact Real.sqrt_pos.mpr hvar

/-- Conditioning keeps predictive variance nonnegative:
$0 \le \dot{\sigma}^2(\boldsymbol{\theta})$ for all strategies $\boldsymbol{\theta}$. -/
theorem gpPosteriorVar_nonneg {N V F_cnt : ℕ} {cap : Fin V → ℕ} {β : ℝ}
    {train : Fin N → CachingStrategy V F_cnt cap} (htrain : Function.Injective train)
    (hβ : β ≠ 0) (θ : CachingStrategy V F_cnt cap) :
    0 ≤ gpPosteriorVar β train θ := by
  by_cases hmem : θ ∈ Set.range train
  · obtain ⟨i, rfl⟩ := hmem
    exact (gpPosteriorVar_at_train_eq_zero htrain hβ i).ge
  · exact (gpPosteriorVar_pos_of_not_mem_range htrain hβ hmem).le

/-- Conditioning never increases predictive variance beyond the prior variance $1$:
$\dot{\sigma}^2(\boldsymbol{\theta}) \le 1$. -/
theorem gpPosteriorVar_le_one {N V F_cnt : ℕ} {cap : Fin V → ℕ} {β : ℝ}
    {train : Fin N → CachingStrategy V F_cnt cap} (htrain : Function.Injective train)
    (hβ : β ≠ 0) (θ : CachingStrategy V F_cnt cap) :
    gpPosteriorVar β train θ ≤ 1 := by
  have hpsd : (cachingRBFGramMatrix β train).PosSemidef :=
    (posDef_cachingRBFGramMatrix htrain hβ).posSemidef
  have hle := ProbabilityTheory.simpleKrigingPredCov_le
    (cachingRBFGramMatrix β (fun _ : Fin 1 ↦ θ))
    (Matrix.of fun (_ : Fin 1) i ↦ cachingRBFKernel β θ (train i))
    hpsd
  have h00 := hle.dotProduct_mulVec_nonneg (fun _ : Fin 1 ↦ (1 : ℝ))
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.sub_apply,
    cachingRBFGramMatrix_diag, one_mul, mul_one] at h00
  have hdiag : gpPosteriorCov β train (fun _ : Fin 1 ↦ θ) 0 0 =
      gpPosteriorVar β train θ :=
    gpPosteriorCov_diag_eq_gpPosteriorVar β train (fun _ : Fin 1 ↦ θ) 0
  rw [gpPosteriorCov_def] at hdiag
  rw [hdiag] at h00
  linarith

/-- Nonnegativity of posterior standard deviation $0 \le \dot{\sigma}(\boldsymbol{\theta})$. -/
theorem gpPosteriorStd_nonneg {N V F_cnt : ℕ} {cap : Fin V → ℕ} (β : ℝ)
    (train : Fin N → CachingStrategy V F_cnt cap) (θ : CachingStrategy V F_cnt cap) :
    0 ≤ gpPosteriorStd β train θ := by
  rw [gpPosteriorStd_def, ProbabilityTheory.simpleKrigingStd_def, one_mul]
  exact Real.sqrt_nonneg _

/-- Additive quadratic-form scalar expression with a $+$ sign in place of the Schur-complement
subtraction:
$\mathcal{K}(\tilde{\boldsymbol{\theta}}, \tilde{\boldsymbol{\theta}}) +
\mathcal{K}(\tilde{\boldsymbol{\theta}}, \tilde{\boldsymbol{\Theta}})^\top
\mathcal{K}(\tilde{\boldsymbol{\Theta}}, \tilde{\boldsymbol{\Theta}})^{-1}
\mathcal{K}(\boldsymbol{\theta}, \tilde{\boldsymbol{\Theta}})^\top$. -/
noncomputable def literalAdditivePosterior {N V F_cnt : ℕ} {cap : Fin V → ℕ} (β : ℝ)
    (train : Fin N → CachingStrategy V F_cnt cap)
    (θTrain θ : CachingStrategy V F_cnt cap) : ℝ :=
  cachingRBFKernel β θTrain θTrain +
    dotProduct (gpCrossCovVec β train θTrain)
      ((cachingRBFGramMatrix β train)⁻¹ *ᵥ gpCrossCovVec β train θ)

/-- Unfolding formula for `literalAdditivePosterior`. -/
lemma literalAdditivePosterior_def {N V F_cnt : ℕ} {cap : Fin V → ℕ} (β : ℝ)
    (train : Fin N → CachingStrategy V F_cnt cap)
    (θTrain θ : CachingStrategy V F_cnt cap) :
    literalAdditivePosterior β train θTrain θ =
      cachingRBFKernel β θTrain θTrain +
        dotProduct (gpCrossCovVec β train θTrain)
          ((cachingRBFGramMatrix β train)⁻¹ *ᵥ gpCrossCovVec β train θ) := by rfl

/-- For pairwise distinct training strategies and $\beta \ne 0$, evaluating
`literalAdditivePosterior` at training site $\tilde{\boldsymbol{\theta}}_i = \boldsymbol{\theta}$
yields $1 + 1 = 2$ (strictly exceeding the prior variance $1$), whereas `gpPosteriorVar` vanishes
(`0`). -/
theorem literalAdditivePosterior_at_train_eq_two {N V F_cnt : ℕ} {cap : Fin V → ℕ} {β : ℝ}
    {train : Fin N → CachingStrategy V F_cnt cap} (htrain : Function.Injective train)
    (hβ : β ≠ 0) (i : Fin N) :
    literalAdditivePosterior β train (train i) (train i) = 2 ∧
      gpPosteriorVar β train (train i) = 0 := by
  have hunit : IsUnit (cachingRBFGramMatrix β train).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cachingRBFGramMatrix htrain hβ)
  have hcol : gpCrossCovVec β train (train i) =
      cachingRBFGramMatrix β train *ᵥ Pi.single i 1 := by
    ext j
    rw [gpCrossCovVec_def]
    dsimp only
    rw [cachingRBFKernel_comm, ← cachingRBFGramMatrix_apply]
    simp [Matrix.mulVec_single]
  have hinv : (cachingRBFGramMatrix β train)⁻¹ *ᵥ gpCrossCovVec β train (train i) =
      Pi.single i 1 := by
    rw [hcol, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  refine ⟨?_, gpPosteriorVar_at_train_eq_zero htrain hβ i⟩
  rw [literalAdditivePosterior_def, cachingRBFKernel_self, hinv, dotProduct_single,
    mul_one, gpCrossCovVec_def]
  dsimp only
  rw [cachingRBFKernel_self]
  norm_num

end GaussianProcessSurrogate

section AcquisitionFunctionsAndBO

/-- Probability of Improvement (PI):
$I_{\mathrm{PI}}(\boldsymbol{\theta}) =
1 - \Phi((M_{\max} - \dot{\mu}(\boldsymbol{\theta})) / \dot{\sigma}(\boldsymbol{\theta}))$.
Inherits Lean's `/ 0 = 0` totalization at `sigma = 0` via
`ProbabilityTheory.gaussianProbImprovement` (giving `1 / 2` at `sigma = 0`);
on unevaluated candidates, `gpPosteriorStd_pos_of_not_mem_range` provides `0 < sigma`. -/
noncomputable def boPI (mMax mu sigma : ℝ) : ℝ :=
  1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) ((mMax - mu) / sigma)

/-- Unfolding formula for `boPI`. -/
lemma boPI_def (mMax mu sigma : ℝ) :
    boPI mMax mu sigma =
      1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) ((mMax - mu) / sigma) := by rfl

/-- Exact bridge between maximization-form `boPI mMax mu sigma` and
`ProbabilityTheory.gaussianProbImprovement (-mMax) (-mu) sigma`. -/
theorem boPI_eq_gaussianProbImprovement (mMax mu sigma : ℝ) :
    boPI mMax mu sigma = ProbabilityTheory.gaussianProbImprovement (-mMax) (-mu) sigma := by
  rw [boPI_def, ProbabilityTheory.gaussianProbImprovement_def,
    ProbabilityTheory.standardizedImprovement_def,
    ← cdf_gaussianReal_zero_one_neg]
  congr 1
  ring

/-- `boPI` is strictly positive. -/
theorem boPI_pos (mMax mu sigma : ℝ) : 0 < boPI mMax mu sigma := by
  rw [boPI_eq_gaussianProbImprovement]
  exact ProbabilityTheory.gaussianProbImprovement_pos (-mMax) (-mu) sigma

/-- `boPI` is strictly less than $1$. -/
theorem boPI_lt_one (mMax mu sigma : ℝ) : boPI mMax mu sigma < 1 := by
  rw [boPI_eq_gaussianProbImprovement]
  exact ProbabilityTheory.gaussianProbImprovement_lt_one (-mMax) (-mu) sigma

/-- When `mu = m`, `boPI m m sigma = 1 / 2`. -/
@[simp, grind =]
theorem boPI_self (m sigma : ℝ) : boPI m m sigma = 1 / 2 := by
  rw [boPI_eq_gaussianProbImprovement, ProbabilityTheory.gaussianProbImprovement_self]

/-- At zero standard deviation, `boPI mMax mu 0 = 1 / 2`. -/
@[simp, grind =]
theorem boPI_zero_stdDev (mMax mu : ℝ) : boPI mMax mu 0 = 1 / 2 := by
  rw [boPI_eq_gaussianProbImprovement, ProbabilityTheory.gaussianProbImprovement_zero_stdDev]

/-- Order equivalence for `boPI`: `boPI m₁ μ₁ σ₁ ≤ boPI m₂ μ₂ σ₂` iff
`(μ₁ - m₁) / σ₁ ≤ (μ₂ - m₂) / σ₂`. -/
theorem boPI_le_iff (m₁ μ₁ σ₁ m₂ μ₂ σ₂ : ℝ) :
    boPI m₁ μ₁ σ₁ ≤ boPI m₂ μ₂ σ₂ ↔ (μ₁ - m₁) / σ₁ ≤ (μ₂ - m₂) / σ₂ := by
  rw [boPI_eq_gaussianProbImprovement, boPI_eq_gaussianProbImprovement,
    ProbabilityTheory.gaussianProbImprovement_le_iff,
    ProbabilityTheory.standardizedImprovement_def, ProbabilityTheory.standardizedImprovement_def]
  have h1 : (-m₁ - -μ₁) / σ₁ = (μ₁ - m₁) / σ₁ := by ring
  have h2 : (-m₂ - -μ₂) / σ₂ = (μ₂ - m₂) / σ₂ := by ring
  rw [h1, h2]

/-- Maximizer equivalence (`IsMaxOn`) for `boPI` over any subset `S` of candidate strategies. -/
theorem isMaxOn_boPI_iff {Θ : Type*} (mMax : ℝ) (μ σ : Θ → ℝ) (S : Set Θ) (θStar : Θ) :
    IsMaxOn (fun θ ↦ boPI mMax (μ θ) (σ θ)) S θStar ↔
      IsMaxOn (fun θ ↦ (μ θ - mMax) / σ θ) S θStar := by
  simp only [IsMaxOn, IsMaxFilter, Filter.eventually_principal]
  exact forall₂_congr fun θ _ ↦ boPI_le_iff _ _ _ _ _ _

/-- Expected Improvement (EI):
$I_{\mathrm{EI}}(\boldsymbol{\theta}) =
\mathbb{E}[\max(M_{\Pi}(\boldsymbol{\theta}) - M_{\max}, 0)]$,
bridged to `ProbabilityTheory.expectedImprovement (-mMax) (-mu) sigma`. -/
noncomputable def boEI (mMax mu sigma : ℝ) : ℝ :=
  ProbabilityTheory.expectedImprovement (-mMax) (-mu) sigma

/-- Unfolding formula for `boEI`. -/
lemma boEI_def (mMax mu sigma : ℝ) :
    boEI mMax mu sigma = ProbabilityTheory.expectedImprovement (-mMax) (-mu) sigma := by rfl

/-- Closed-form Gaussian expression for `boEI` when $\dot{\sigma} > 0$:
$I_{\mathrm{EI}} = (\dot{\mu} - M_{\max})\Phi((\dot{\mu} - M_{\max}) / \dot{\sigma}) +
\dot{\sigma}\phi((\dot{\mu} - M_{\max}) / \dot{\sigma})$. -/
theorem boEI_of_pos (mMax mu : ℝ) {sigma : ℝ} (hσ : 0 < sigma) :
    boEI mMax mu sigma =
      (mu - mMax) * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
          ((mu - mMax) / sigma) +
        sigma * ProbabilityTheory.gaussianPDFReal 0 1 ((mu - mMax) / sigma) := by
  rw [boEI_def, ProbabilityTheory.expectedImprovement_of_pos hσ,
    ProbabilityTheory.standardizedImprovement_def]
  have hdiff : -mMax - -mu = mu - mMax := by ring
  rw [hdiff]

/-- At zero standard deviation, `boEI mMax mu 0 = max (mu - mMax) 0`. -/
@[simp, grind =]
theorem boEI_zero_stdDev (mMax mu : ℝ) :
    boEI mMax mu 0 = max (mu - mMax) 0 := by
  rw [boEI_def, ProbabilityTheory.expectedImprovement_zero]
  have hdiff : -mMax - -mu = mu - mMax := by ring
  rw [hdiff]

/-- Exact Gaussian expectation identity for `boEI` for all $\dot{\sigma} \ge 0$:
$$I_{\mathrm{EI}}(\boldsymbol{\theta}) =
\int_{\mathbb{R}} \max((\dot{\mu} + \dot{\sigma} z) - M_{\max}, 0)\,\phi(z)\,\mathrm{d}z.$$ -/
theorem boEI_eq_integral_of_nonneg (mMax mu : ℝ) {sigma : ℝ} (hσ : 0 ≤ sigma) :
    boEI mMax mu sigma =
      ∫ z : ℝ, max ((mu + sigma * z) - mMax) 0 * ProbabilityTheory.gaussianPDFReal 0 1 z := by
  rw [boEI_def, ProbabilityTheory.expectedImprovement_eq_integral_of_nonneg (-mMax) (-mu) hσ]
  have hscale := Measure.integral_comp_mul_left
    (fun z : ℝ ↦ max ((-mMax) - ((-mu) + sigma * z)) 0 * ProbabilityTheory.gaussianPDFReal 0 1 z)
    (-1 : ℝ)
  norm_num at hscale
  rw [← hscale]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  have harg : -mMax - (-mu + -(sigma * z)) = mu + sigma * z - mMax := by ring
  have hpdf : ProbabilityTheory.gaussianPDFReal 0 1 (-z) =
      ProbabilityTheory.gaussianPDFReal 0 1 z := by
    rw [ProbabilityTheory.gaussianPDFReal_def]
    dsimp only
    ring_nf
  rw [harg, hpdf]

/-- `boEI` is nonnegative. -/
theorem boEI_nonneg (mMax mu sigma : ℝ) : 0 ≤ boEI mMax mu sigma :=
  ProbabilityTheory.expectedImprovement_nonneg (-mMax) (-mu) sigma

/-- `boEI` is strictly positive whenever `0 < sigma`. -/
theorem boEI_pos (mMax mu : ℝ) {sigma : ℝ} (hσ : 0 < sigma) : 0 < boEI mMax mu sigma :=
  ProbabilityTheory.expectedImprovement_pos (-mMax) (-mu) hσ

/-- `boEI` is monotone in the posterior mean `mu`. -/
theorem boEI_mono_mean (mMax sigma : ℝ) : Monotone (fun mu ↦ boEI mMax mu sigma) := by
  intro μ₁ μ₂ hμ
  exact ProbabilityTheory.expectedImprovement_anti_mean (-mMax) sigma (neg_le_neg hμ)

/-- `boEI` is antitone in the incumbent target `mMax`. -/
theorem boEI_anti_mMax (mu sigma : ℝ) : Antitone (fun mMax ↦ boEI mMax mu sigma) := by
  intro m₁ m₂ hm
  exact ProbabilityTheory.expectedImprovement_mono_yTarget (-mu) sigma (neg_le_neg hm)

/-- `boEI mMax mu` is strictly monotone in the posterior standard deviation on `[0, ∞)`. -/
theorem strictMonoOn_boEI_stdDev (mMax mu : ℝ) :
    StrictMonoOn (boEI mMax mu) (Set.Ici 0) :=
  ProbabilityTheory.strictMonoOn_expectedImprovement_stdDev (-mMax) (-mu)

/-- Upper Confidence Bound (UCB):
$I_{\mathrm{UCB}}(\boldsymbol{\theta}) =
\dot{\mu}(\boldsymbol{\theta}) + \xi\,\dot{\sigma}(\boldsymbol{\theta})$. -/
def boUCB (ξ mu sigma : ℝ) : ℝ := mu + ξ * sigma

/-- Unfolding formula for `boUCB`. -/
lemma boUCB_def (ξ mu sigma : ℝ) : boUCB ξ mu sigma = mu + ξ * sigma := by rfl

/-- Lower Confidence Bound (LCB):
$I_{\mathrm{LCB}}(\boldsymbol{\theta}) =
\dot{\mu}(\boldsymbol{\theta}) - \xi\,\dot{\sigma}(\boldsymbol{\theta})$. -/
def boLCB (ξ mu sigma : ℝ) : ℝ := mu - ξ * sigma

/-- Unfolding formula for `boLCB`. -/
lemma boLCB_def (ξ mu sigma : ℝ) : boLCB ξ mu sigma = mu - ξ * sigma := by rfl

/-- For `0 ≤ ξ` and `0 ≤ sigma`, `boLCB ξ mu sigma ≤ boUCB ξ mu sigma`. -/
theorem boLCB_le_boUCB {ξ sigma : ℝ} (hξ : 0 ≤ ξ) (hσ : 0 ≤ sigma) (mu : ℝ) :
    boLCB ξ mu sigma ≤ boUCB ξ mu sigma := by
  rw [boLCB_def, boUCB_def]
  linarith [mul_nonneg hξ hσ]

/-- `boUCB` is monotone in `mu`. -/
theorem boUCB_mono_mean (ξ sigma : ℝ) : Monotone (fun mu ↦ boUCB ξ mu sigma) := by
  intro μ₁ μ₂ hμ; dsimp only; rw [boUCB_def, boUCB_def]; linarith

/-- `boLCB` is monotone in `mu`. -/
theorem boLCB_mono_mean (ξ sigma : ℝ) : Monotone (fun mu ↦ boLCB ξ mu sigma) := by
  intro μ₁ μ₂ hμ; dsimp only; rw [boLCB_def, boLCB_def]; linarith

/-- At any training strategy $\tilde{\boldsymbol{\theta}}_i$ with $y_i \le M_{\max}$, `boEI`
vanishes (`0`). -/
theorem boEI_eq_zero_at_train {N V F_cnt : ℕ} {cap : Fin V → ℕ} {β : ℝ}
    {train : Fin N → CachingStrategy V F_cnt cap} (htrain : Function.Injective train)
    (hβ : β ≠ 0) {yTrain : Fin N → ℝ} {mMax : ℝ} (hmax : ∀ i : Fin N, yTrain i ≤ mMax)
    (μ₀ : CachingStrategy V F_cnt cap → ℝ) (i : Fin N) :
    boEI mMax (gpPosteriorMean β train yTrain μ₀ (train i))
      (gpPosteriorStd β train (train i)) = 0 := by
  rw [gpPosteriorMean_at_train htrain hβ yTrain μ₀ i,
    gpPosteriorStd_at_train_eq_zero htrain hβ i, boEI_zero_stdDev]
  exact max_eq_right (sub_nonpos.mpr (hmax i))

/-- At any unevaluated strategy $\boldsymbol{\theta} \notin \mathrm{range}(\mathrm{train})$,
`boEI` is strictly positive. -/
theorem boEI_pos_of_not_mem_range {N V F_cnt : ℕ} {cap : Fin V → ℕ} {β : ℝ}
    {train : Fin N → CachingStrategy V F_cnt cap} (htrain : Function.Injective train)
    (hβ : β ≠ 0) (yTrain : Fin N → ℝ) (mMax : ℝ)
    (μ₀ : CachingStrategy V F_cnt cap → ℝ) {θ : CachingStrategy V F_cnt cap}
    (hnot : θ ∉ Set.range train) :
    0 < boEI mMax (gpPosteriorMean β train yTrain μ₀ θ) (gpPosteriorStd β train θ) :=
  boEI_pos mMax _ (gpPosteriorStd_pos_of_not_mem_range htrain hβ hnot)

/-- Whenever at least one candidate strategy in `S` lies outside `Set.range train`, every
global maximizer $\boldsymbol{\theta}_{\max}$ of `boEI` over `S` is guaranteed to be an unvisited
strategy ($\boldsymbol{\theta}_{\max} \notin \mathrm{range}(\mathrm{train})$). -/
theorem not_mem_range_of_isMaxOn_boEI {N V F_cnt : ℕ} {cap : Fin V → ℕ} {β : ℝ}
    {train : Fin N → CachingStrategy V F_cnt cap} (htrain : Function.Injective train)
    (hβ : β ≠ 0) {yTrain : Fin N → ℝ} {mMax : ℝ} (hmax : ∀ i : Fin N, yTrain i ≤ mMax)
    (μ₀ : CachingStrategy V F_cnt cap → ℝ)
    (S : Set (CachingStrategy V F_cnt cap))
    (hex : ∃ θ ∈ S, θ ∉ Set.range train)
    {θMax : CachingStrategy V F_cnt cap}
    (hθMax : IsMaxOn (fun θ ↦ boEI mMax (gpPosteriorMean β train yTrain μ₀ θ)
      (gpPosteriorStd β train θ)) S θMax) :
    θMax ∉ Set.range train := by
  rintro ⟨i, rfl⟩
  obtain ⟨θ', hθ'S, hθ'not⟩ := hex
  have hle : boEI mMax (gpPosteriorMean β train yTrain μ₀ θ') (gpPosteriorStd β train θ') ≤
      boEI mMax (gpPosteriorMean β train yTrain μ₀ (train i))
        (gpPosteriorStd β train (train i)) := hθMax hθ'S
  rw [boEI_eq_zero_at_train htrain hβ hmax μ₀ i] at hle
  linarith [boEI_pos_of_not_mem_range htrain hβ yTrain mMax μ₀ hθ'not]

/-- Iterative Bayesian optimization training set sequence $\tilde{\boldsymbol{\Theta}}_k$:
starts at initial training set `initSet` and inserts `selectNext` at each step. -/
def boTrainSet {Θ : Type*} [DecidableEq Θ] (selectNext : Finset Θ → Θ)
    (initSet : Finset Θ) : ℕ → Finset Θ
  | 0 => initSet
  | k + 1 => insert (selectNext (boTrainSet selectNext initSet k)) (boTrainSet selectNext initSet k)

/-- Initial training set `boTrainSet selectNext initSet 0 = initSet`. -/
@[simp, grind =]
lemma boTrainSet_zero {Θ : Type*} [DecidableEq Θ] (selectNext : Finset Θ → Θ)
    (initSet : Finset Θ) : boTrainSet selectNext initSet 0 = initSet := by rfl

/-- Step recurrence for `boTrainSet`. -/
@[simp, grind =]
lemma boTrainSet_succ {Θ : Type*} [DecidableEq Θ] (selectNext : Finset Θ → Θ)
    (initSet : Finset Θ) (k : ℕ) :
    boTrainSet selectNext initSet (k + 1) =
      insert (selectNext (boTrainSet selectNext initSet k))
        (boTrainSet selectNext initSet k) := by rfl

/-- Nonemptiness of `boTrainSet` when `initSet` is nonempty. -/
lemma boTrainSet_nonempty {Θ : Type*} [DecidableEq Θ] (selectNext : Finset Θ → Θ)
    {initSet : Finset Θ} (hinit : initSet.Nonempty) (k : ℕ) :
    (boTrainSet selectNext initSet k).Nonempty := by
  induction k with
  | zero => exact hinit
  | succ k ih => exact ⟨selectNext _, Finset.mem_insert_self _ _⟩

/-- Inclusion `boTrainSet selectNext initSet k ⊆ boTrainSet selectNext initSet (k + 1)`. -/
lemma boTrainSet_subset_succ {Θ : Type*} [DecidableEq Θ] (selectNext : Finset Θ → Θ)
    (initSet : Finset Θ) (k : ℕ) :
    boTrainSet selectNext initSet k ⊆ boTrainSet selectNext initSet (k + 1) :=
  Finset.subset_insert _ _

/-- Monotonicity of `boTrainSet selectNext initSet` in the iteration index. -/
lemma boTrainSet_mono {Θ : Type*} [DecidableEq Θ] (selectNext : Finset Θ → Θ)
    (initSet : Finset Θ) : Monotone (boTrainSet selectNext initSet) :=
  monotone_nat_of_le_succ (boTrainSet_subset_succ selectNext initSet)

/-- Best observed objective value $M_{\max}^{(k)}$ over $\tilde{\boldsymbol{\Theta}}_k$ at
iteration `k`. -/
noncomputable def boBestValue {Θ : Type*} [DecidableEq Θ] (obj : Θ → ℝ)
    (selectNext : Finset Θ → Θ) {initSet : Finset Θ} (hinit : initSet.Nonempty) (k : ℕ) : ℝ :=
  (boTrainSet selectNext initSet k).sup' (boTrainSet_nonempty selectNext hinit k) obj

/-- Unfolding formula for `boBestValue`. -/
lemma boBestValue_def {Θ : Type*} [DecidableEq Θ] (obj : Θ → ℝ)
    (selectNext : Finset Θ → Θ) {initSet : Finset Θ} (hinit : initSet.Nonempty) (k : ℕ) :
    boBestValue obj selectNext hinit k =
      (boTrainSet selectNext initSet k).sup' (boTrainSet_nonempty selectNext hinit k) obj := by rfl

/-- Step-function recurrence: at each iteration, the best observed objective value updates via
$\max(M_{\Pi}(\boldsymbol{\theta}_{\max}), M_{\max}^{(k)})$. -/
theorem boBestValue_succ_eq {Θ : Type*} [DecidableEq Θ] (obj : Θ → ℝ)
    (selectNext : Finset Θ → Θ) {initSet : Finset Θ} (hinit : initSet.Nonempty) (k : ℕ) :
    boBestValue obj selectNext hinit (k + 1) =
      max (obj (selectNext (boTrainSet selectNext initSet k)))
        (boBestValue obj selectNext hinit k) := by
  simp only [boBestValue_def, boTrainSet_succ]
  exact Finset.sup'_insert (boTrainSet_nonempty selectNext hinit k) obj

/-- **Step-function monotonicity**: the best observed objective value achieved across iterations is
non-decreasing. -/
theorem boBestValue_mono {Θ : Type*} [DecidableEq Θ] (obj : Θ → ℝ)
    (selectNext : Finset Θ → Θ) {initSet : Finset Θ} (hinit : initSet.Nonempty) :
    Monotone (boBestValue obj selectNext hinit) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [boBestValue_succ_eq]
  exact le_max_right _ _

/-- At every iteration `k`, there exists $\boldsymbol{\theta}^* \in \tilde{\boldsymbol{\Theta}}_k$
attaining `boBestValue`. -/
theorem exists_boReturn_eq_boBestValue {Θ : Type*} [DecidableEq Θ] (obj : Θ → ℝ)
    (selectNext : Finset Θ → Θ) {initSet : Finset Θ} (hinit : initSet.Nonempty) (k : ℕ) :
    ∃ θStar ∈ boTrainSet selectNext initSet k,
      obj θStar = boBestValue obj selectNext hinit k ∧
      ∀ θ ∈ boTrainSet selectNext initSet k, obj θ ≤ obj θStar := by
  obtain ⟨θStar, hmem, heq⟩ :=
    Finset.exists_mem_eq_sup' (boTrainSet_nonempty selectNext hinit k) obj
  refine ⟨θStar, hmem, heq.symm, fun θ hθ ↦ ?_⟩
  exact (Finset.le_sup' obj hθ).trans_eq heq

/-- **Finite search-space exhaustion**: on a finite search space $\boldsymbol{\Theta}$, if
`selectNext` selects an unvisited strategy whenever
$\tilde{\boldsymbol{\Theta}}_k \ne \boldsymbol{\Theta}$, then after
$K = |\boldsymbol{\Theta}| - |\tilde{\boldsymbol{\Theta}}_0|$ iterations,
$\tilde{\boldsymbol{\Theta}}_K = \boldsymbol{\Theta}$. -/
theorem boTrainSet_eq_univ_of_fresh {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    (selectNext : Finset Θ → Θ) (initSet : Finset Θ)
    (hfresh : ∀ S : Finset Θ, S ≠ Finset.univ → selectNext S ∉ S) :
    boTrainSet selectNext initSet (Fintype.card Θ - initSet.card) = Finset.univ := by
  have hcard : ∀ k : ℕ, k ≤ Fintype.card Θ - initSet.card →
      (boTrainSet selectNext initSet k).card = initSet.card + k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
        have hk_lt : k < Fintype.card Θ - initSet.card := Nat.lt_of_succ_le hk
        have ih_k := ih hk_lt.le
        have hlt_univ : (boTrainSet selectNext initSet k).card < Fintype.card Θ := by omega
        have hne : boTrainSet selectNext initSet k ≠ Finset.univ := by
          intro heq
          rw [heq, Finset.card_univ] at hlt_univ
          exact lt_irrefl _ hlt_univ
        rw [boTrainSet_succ, Finset.card_insert_of_notMem (hfresh _ hne), ih_k]
        omega
  apply Finset.eq_univ_of_card
  rw [hcard _ le_rfl]
  have hle : initSet.card ≤ Fintype.card Θ := Finset.card_le_univ initSet
  omega

/-- **Finite search-space global optimality**: when `selectNext` always picks an unvisited point
until $\boldsymbol{\Theta}$ is exhausted, `boBestValue` at step
$|\boldsymbol{\Theta}| - |\tilde{\boldsymbol{\Theta}}_0|$ equals the global maximum of `obj`
over $\boldsymbol{\Theta}$. -/
theorem boBestValue_eq_global_max {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    (obj : Θ → ℝ) (selectNext : Finset Θ → Θ) {initSet : Finset Θ} (hinit : initSet.Nonempty)
    (hfresh : ∀ S : Finset Θ, S ≠ Finset.univ → selectNext S ∉ S) :
    boBestValue obj selectNext hinit (Fintype.card Θ - initSet.card) =
      Finset.univ.sup' ⟨hinit.choose, Finset.mem_univ _⟩ obj := by
  rw [boBestValue_def]
  congr 1
  exact boTrainSet_eq_univ_of_fresh selectNext initSet hfresh

/-- **End-to-end BO finite exhaustion under Expected Improvement**: on the finite space
`CachingStrategy V F_cnt cap`, if `β ≠ 0` and at every nonempty non-exhaustive training set `S`
`selectNext S` maximizes `boEI` over `Set.univ` for an injective enumeration of `S`, then
`boTrainSet` exhausts `Finset.univ` in `Fintype.card _ - initSet.card` steps. -/
theorem boEI_boTrainSet_eq_univ {V F_cnt : ℕ} {cap : Fin V → ℕ} {β : ℝ} (hβ : β ≠ 0)
    (obj : CachingStrategy V F_cnt cap → ℝ) (μ₀ : CachingStrategy V F_cnt cap → ℝ)
    (selectNext : Finset (CachingStrategy V F_cnt cap) → CachingStrategy V F_cnt cap)
    (initSet : Finset (CachingStrategy V F_cnt cap))
    (hmax : ∀ (S : Finset (CachingStrategy V F_cnt cap)) (hS : S.Nonempty)
      (N : ℕ) (train : Fin N → CachingStrategy V F_cnt cap),
      Function.Injective train → Set.range train = (S : Set (CachingStrategy V F_cnt cap)) →
      S ≠ Finset.univ →
      IsMaxOn (fun θ ↦
        boEI (S.sup' hS obj) (gpPosteriorMean β train (obj ∘ train) μ₀ θ)
          (gpPosteriorStd β train θ))
        Set.univ (selectNext S)) :
    boTrainSet selectNext initSet
        (Fintype.card (CachingStrategy V F_cnt cap) - initSet.card) = Finset.univ := by
  refine boTrainSet_eq_univ_of_fresh selectNext initSet fun S hne ↦ ?_
  by_cases hS : S.Nonempty
  · let e := S.equivFin
    let train : Fin S.card → CachingStrategy V F_cnt cap := fun i ↦ (e.symm i).1
    have htrain : Function.Injective train :=
      Subtype.coe_injective.comp e.symm.injective
    have hrange : Set.range train = (S : Set (CachingStrategy V F_cnt cap)) := by
      ext θ
      simp only [Set.mem_range, Finset.mem_coe, train]
      constructor
      · rintro ⟨i, rfl⟩; exact (e.symm i).2
      · intro hθ; exact ⟨e ⟨θ, hθ⟩, by simp⟩
    have hsup : ∀ i : Fin S.card, (obj ∘ train) i ≤ S.sup' hS obj := fun i ↦
      Finset.le_sup' obj (e.symm i).2
    have hex : ∃ θ ∈ (Set.univ : Set (CachingStrategy V F_cnt cap)), θ ∉ Set.range train := by
      have hsub : ¬ Finset.univ ⊆ S := fun h ↦
        hne (Finset.eq_univ_iff_forall.mpr fun x ↦ h (Finset.mem_univ x))
      obtain ⟨θ, _, hθS⟩ := Finset.not_subset.mp hsub
      exact ⟨θ, Set.mem_univ θ, by rwa [hrange]⟩
    have hnot := not_mem_range_of_isMaxOn_boEI htrain hβ hsup μ₀ Set.univ hex
      (hmax S hS S.card train htrain hrange hne)
    rwa [hrange] at hnot
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    exact Finset.notMem_empty _

/-- **End-to-end BO global optimality under Expected Improvement**: under the hypotheses of
`boEI_boTrainSet_eq_univ` with `initSet.Nonempty`, `boBestValue` at step
`Fintype.card (CachingStrategy V F_cnt cap) - initSet.card` attains the global maximum of `obj`
over all caching strategies. -/
theorem boEI_boBestValue_eq_global_max {V F_cnt : ℕ} {cap : Fin V → ℕ} {β : ℝ} (hβ : β ≠ 0)
    (obj : CachingStrategy V F_cnt cap → ℝ) (μ₀ : CachingStrategy V F_cnt cap → ℝ)
    (selectNext : Finset (CachingStrategy V F_cnt cap) → CachingStrategy V F_cnt cap)
    {initSet : Finset (CachingStrategy V F_cnt cap)} (hinit : initSet.Nonempty)
    (hmax : ∀ (S : Finset (CachingStrategy V F_cnt cap)) (hS : S.Nonempty)
      (N : ℕ) (train : Fin N → CachingStrategy V F_cnt cap),
      Function.Injective train → Set.range train = (S : Set (CachingStrategy V F_cnt cap)) →
      S ≠ Finset.univ →
      IsMaxOn (fun θ ↦
        boEI (S.sup' hS obj) (gpPosteriorMean β train (obj ∘ train) μ₀ θ)
          (gpPosteriorStd β train θ))
        Set.univ (selectNext S)) :
    boBestValue obj selectNext hinit
        (Fintype.card (CachingStrategy V F_cnt cap) - initSet.card) =
      Finset.univ.sup' ⟨hinit.choose, Finset.mem_univ _⟩ obj := by
  rw [boBestValue_def]
  congr 1
  exact boEI_boTrainSet_eq_univ hβ obj μ₀ selectNext initSet hmax

end AcquisitionFunctionsAndBO

end Papers.arxiv_2409_05025
