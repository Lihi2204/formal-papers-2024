module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoxi Liu, Mattia Magnabosco, Yicheng Xia,
   "On the existence of $L^p$-Optimal Transport maps for norms on $\mathbb{R}^N$",
   arXiv:2410.22576 (v1), https://arxiv.org/abs/2410.22576v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22576.Defs
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral
import TauCeti.MeasureTheory.OptimalTransport.CTransform.Basic
import TauCeti.MeasureTheory.OptimalTransport.Cost.Constraint
import TauCeti.MeasureTheory.OptimalTransport.Cost.Mixture
import TauCeti.MeasureTheory.OptimalTransport.Duality.Attainment
import TauCeti.MeasureTheory.OptimalTransport.Duality.Certificate
import TauCeti.MeasureTheory.OptimalTransport.Duality.CyclicalMonotonicity
import TauCeti.MeasureTheory.OptimalTransport.Duality.SchachermayerTeichmann

/-!
# Section 4: The Secondary Variational Problem and Second-Order Cyclical Monotonicity

This module formalizes Section 4 (`main.tex` lines 553–577, together with the compact-exhaustion
extension used in Section 5 at `main.tex` line 588) of Guoxi Liu, Mattia Magnabosco, and
Yicheng Xia, *On the existence of $L^p$-Optimal Transport maps for norms on $\mathbb{R}^N$*
(`arXiv:2410.22576v1`).

## Main declarations

- **Secondary cost and monotonicity properties**: `continuous_euclideanSqCost`,
  `lowerSemicontinuous_euclideanSqCost`, `measurable_euclideanSqCost`, `euclideanSqCost_ne_top`,
  `IsSecondOrderCyclicallyMonotone.mono`, and `isSecondOrderCyclicallyMonotone_empty`.
- **Existence and convexity of optimal plans**: `optimalPlans_nonempty`,
  `optimalPlans_nonempty_of_continuous`, `secondaryOptimalPlans_nonempty`,
  `secondaryOptimalPlans_nonempty_of_continuous`, `smul_add_smul_mem_optimalPlans`,
  `smul_add_smul_mem_secondaryOptimalPlans`, and `midpoint_mem_secondaryOptimalPlans`.
- **Second-order cyclical monotonicity theorems**:
  `exists_isSecondOrderCyclicallyMonotone_of_isCompact_support` and
  `exists_isSecondOrderCyclicallyMonotone_of_mem_secondaryOptimalPlans`.

## Source correspondence

- **Section 4 (`main.tex` lines 557–565)**: non-emptiness of $\Pi_1(\mu, \nu)$ and
  $\Pi_2(\mu, \nu)$ by weak compactness (`TauCeti.isCompact_setOfPred_isOptimalCoupling`) and
  lower semicontinuity (`TauCeti.exists_isMinOn_lintegral`), together with convexity and midpoint
  closure (`optimalPlans_nonempty`, `secondaryOptimalPlans_nonempty`,
  `smul_add_smul_mem_secondaryOptimalPlans`, `midpoint_mem_secondaryOptimalPlans`).
- **Section 4 (`main.tex` lines 567–576, Proposition 4.1 `\label{prop:doublemonotonicity}`)**:
  for compactly supported probability measures $\mu, \nu \in \mathscr{P}(\mathbb{R}^N)$ and a
  continuous non-negative cost $c$, every $\pi \in \Pi_2(\mu, \nu)$ is concentrated on a Borel set
  $\Gamma$ satisfying `IsSecondOrderCyclicallyMonotone c Γ`
  (`exists_isSecondOrderCyclicallyMonotone_of_isCompact_support`).
- **Section 5 (`main.tex` line 588)**: compact-exhaustion extension of Proposition 4.1 to
  arbitrary probability measures with finite primary and secondary transport costs
  (`exists_isSecondOrderCyclicallyMonotone_of_mem_secondaryOptimalPlans`).

## Formalization Notes

- None (compact-exhaustion Proposition 4.1 explicitly states the finite primary and secondary
  transport cost hypotheses).
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_22576

/-! ### Continuity, Measurability, and Basic Properties of the Secondary Cost -/

/-- The Euclidean squared-distance secondary cost $d_{eu}^2(x, y)$ is continuous on
$\mathbb{R}^N \times \mathbb{R}^N$. -/
theorem continuous_euclideanSqCost {N : ℕ} : Continuous (@euclideanSqCost N) := by
  have h : @euclideanSqCost N = fun z : Euclid N × Euclid N ↦ ENNReal.ofReal (dist z.1 z.2 ^ 2) :=
    funext euclideanSqCost_def
  rw [h]
  exact ENNReal.continuous_ofReal.comp ((continuous_fst.dist continuous_snd).pow 2)

/-- The Euclidean squared-distance secondary cost $d_{eu}^2(x, y)$ is lower semicontinuous on
$\mathbb{R}^N \times \mathbb{R}^N$. -/
theorem lowerSemicontinuous_euclideanSqCost {N : ℕ} :
    LowerSemicontinuous (@euclideanSqCost N) :=
  continuous_euclideanSqCost.lowerSemicontinuous

/-- The Euclidean squared-distance secondary cost $d_{eu}^2(x, y)$ is Borel measurable on
$\mathbb{R}^N \times \mathbb{R}^N$. -/
theorem measurable_euclideanSqCost {N : ℕ} : Measurable (@euclideanSqCost N) :=
  continuous_euclideanSqCost.measurable

/-- The Euclidean squared-distance secondary cost takes finite values everywhere. -/
theorem euclideanSqCost_ne_top {N : ℕ} (z : Euclid N × Euclid N) :
    euclideanSqCost z ≠ ⊤ := by
  rw [euclideanSqCost_def]
  exact ENNReal.ofReal_ne_top

/-- Monotonicity of second-order cyclical monotonicity with respect to set inclusion. -/
theorem IsSecondOrderCyclicallyMonotone.mono {N : ℕ} {c : Euclid N × Euclid N → ℝ}
    {Γ Γ' : Set (Euclid N × Euclid N)} (h : IsSecondOrderCyclicallyMonotone c Γ')
    (hsub : Γ ⊆ Γ') :
    IsSecondOrderCyclicallyMonotone c Γ where
  primary_le _ _ _ _ h1 h2 := h.primary_le (hsub h1) (hsub h2)
  secondary_le _ _ _ _ h1 h2 heq := h.secondary_le (hsub h1) (hsub h2) heq

/-- The empty set is vacuously second-order cyclically monotone. -/
theorem isSecondOrderCyclicallyMonotone_empty {N : ℕ} (c : Euclid N × Euclid N → ℝ) :
    IsSecondOrderCyclicallyMonotone c (∅ : Set (Euclid N × Euclid N)) where
  primary_le _ _ _ _ h1 := False.elim h1
  secondary_le _ _ _ _ h1 := False.elim h1

/-! ### Existence and Convexity of $\Pi_1(\mu, \nu)$ and $\Pi_2(\mu, \nu)$ -/

/-- For any lower semicontinuous cost $c : \mathbb{R}^N \times \mathbb{R}^N \to [0, \infty]$ and
probability measures $\mu, \nu \in \mathscr{P}(\mathbb{R}^N)$, the set of primary optimal
transport plans $\Pi_1(\mu, \nu)$ is non-empty. -/
theorem optimalPlans_nonempty {N : ℕ} {c : Euclid N × Euclid N → ℝ≥0∞}
    (μ ν : Measure (Euclid N)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hc : LowerSemicontinuous c) :
    (optimalPlans c μ ν).Nonempty := by
  obtain ⟨π, hπ⟩ := TauCeti.exists_isOptimalCoupling μ ν hc
  exact ⟨π, mem_optimalPlans_iff.mpr hπ⟩

/-- For any continuous cost $c : \mathbb{R}^N \times \mathbb{R}^N \to [0, \infty]$ and probability
measures $\mu, \nu \in \mathscr{P}(\mathbb{R}^N)$, the set of primary optimal transport plans
$\Pi_1(\mu, \nu)$ is non-empty. -/
theorem optimalPlans_nonempty_of_continuous {N : ℕ} {c : Euclid N × Euclid N → ℝ≥0∞}
    (μ ν : Measure (Euclid N)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hc : Continuous c) :
    (optimalPlans c μ ν).Nonempty :=
  optimalPlans_nonempty μ ν hc.lowerSemicontinuous

/-- **Existence of secondary optimal transport plans**:
For any lower semicontinuous cost $c : \mathbb{R}^N \times \mathbb{R}^N \to [0, \infty]$ and
probability measures $\mu, \nu \in \mathscr{P}(\mathbb{R}^N)$, the set of secondary optimal
transport plans $\Pi_2(\mu, \nu)$ minimizing $\int d_{eu}^2(x, y) \, \mathrm{d}\pi(x, y)$ over
$\Pi_1(\mu, \nu)$ is non-empty by weak compactness of $\Pi_1(\mu, \nu)$. -/
theorem secondaryOptimalPlans_nonempty {N : ℕ} {c : Euclid N × Euclid N → ℝ≥0∞}
    (μ ν : Measure (Euclid N)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hc : LowerSemicontinuous c) :
    (secondaryOptimalPlans c μ ν).Nonempty := by
  let K : Set (ProbabilityMeasure (Euclid N × Euclid N)) :=
    {π | TauCeti.IsOptimalCoupling c π.toMeasure μ ν}
  obtain ⟨π₀, hπ₀⟩ := TauCeti.exists_isOptimalCoupling μ ν hc
  have hπ₀_prob : IsProbabilityMeasure π₀ := hπ₀.toIsCoupling.isProbabilityMeasure
  have hKne : K.Nonempty := ⟨⟨π₀, hπ₀_prob⟩, hπ₀⟩
  have hKcompact : IsCompact K :=
    TauCeti.isCompact_setOfPred_isOptimalCoupling isTightMeasureSet_singleton
      isTightMeasureSet_singleton hc
  obtain ⟨π, hπK, hπmin⟩ :=
    TauCeti.exists_isMinOn_lintegral hKne hKcompact lowerSemicontinuous_euclideanSqCost
  refine ⟨π.toMeasure, mem_secondaryOptimalPlans_iff.mpr
    ⟨mem_optimalPlans_iff.mpr hπK, fun σ hσ ↦ ?_⟩⟩
  rw [mem_optimalPlans_iff] at hσ
  have hσ_prob : IsProbabilityMeasure σ := hσ.toIsCoupling.isProbabilityMeasure
  exact isMinOn_iff.mp hπmin ⟨σ, hσ_prob⟩ hσ

/-- Existence of secondary optimal transport plans for continuous costs. -/
theorem secondaryOptimalPlans_nonempty_of_continuous {N : ℕ}
    {c : Euclid N × Euclid N → ℝ≥0∞} (μ ν : Measure (Euclid N))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hc : Continuous c) :
    (secondaryOptimalPlans c μ ν).Nonempty :=
  secondaryOptimalPlans_nonempty μ ν hc.lowerSemicontinuous

/-- Convexity of the primary optimal plan set $\Pi_1(\mu, \nu)$: any convex combination of primary
optimal plans is a primary optimal plan. -/
theorem smul_add_smul_mem_optimalPlans {N : ℕ} {c : Euclid N × Euclid N → ℝ≥0∞}
    {μ ν : Measure (Euclid N)} {π₁ π₂ : Measure (Euclid N × Euclid N)}
    (hπ₁ : π₁ ∈ optimalPlans c μ ν) (hπ₂ : π₂ ∈ optimalPlans c μ ν)
    {a b : ℝ≥0} (hab : a + b = 1) :
    (a : ℝ≥0∞) • π₁ + (b : ℝ≥0∞) • π₂ ∈ optimalPlans c μ ν := by
  rw [mem_optimalPlans_iff] at hπ₁ hπ₂ ⊢
  simpa [Measure.coe_nnreal_smul] using hπ₁.smul_add_smul hπ₂ hab

/-- Convexity of the secondary optimal plan set $\Pi_2(\mu, \nu)$: any convex combination of
secondary optimal plans is a secondary optimal plan. -/
theorem smul_add_smul_mem_secondaryOptimalPlans {N : ℕ} {c : Euclid N × Euclid N → ℝ≥0∞}
    {μ ν : Measure (Euclid N)} {π₁ π₂ : Measure (Euclid N × Euclid N)}
    (hπ₁ : π₁ ∈ secondaryOptimalPlans c μ ν) (hπ₂ : π₂ ∈ secondaryOptimalPlans c μ ν)
    {a b : ℝ≥0} (hab : a + b = 1) :
    (a : ℝ≥0∞) • π₁ + (b : ℝ≥0∞) • π₂ ∈ secondaryOptimalPlans c μ ν := by
  rw [mem_secondaryOptimalPlans_iff] at hπ₁ hπ₂ ⊢
  refine ⟨smul_add_smul_mem_optimalPlans hπ₁.1 hπ₂.1 hab, fun σ hσ ↦ ?_⟩
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
  have h1 := hπ₁.2 σ hσ
  have h2 := hπ₂.2 σ hσ
  calc
    (a : ℝ≥0∞) • ∫⁻ z, euclideanSqCost z ∂π₁ + (b : ℝ≥0∞) • ∫⁻ z, euclideanSqCost z ∂π₂
      = (a : ℝ≥0∞) * ∫⁻ z, euclideanSqCost z ∂π₁ + (b : ℝ≥0∞) * ∫⁻ z, euclideanSqCost z ∂π₂ := by
      simp [smul_eq_mul]
    _ ≤ (a : ℝ≥0∞) * ∫⁻ z, euclideanSqCost z ∂σ + (b : ℝ≥0∞) * ∫⁻ z, euclideanSqCost z ∂σ := by
      gcongr
    _ = ((a : ℝ≥0∞) + (b : ℝ≥0∞)) * ∫⁻ z, euclideanSqCost z ∂σ := (add_mul _ _ _).symm
    _ = ∫⁻ z, euclideanSqCost z ∂σ := by
      rw [← ENNReal.coe_add, hab, ENNReal.coe_one, one_mul]

/-- Midpoint closure of the secondary optimal plan set $\Pi_2(\mu, \nu)$: if
$\pi_1, \pi_2 \in \Pi_2(\mu, \nu)$, then $\frac{1}{2} \pi_1 + \frac{1}{2} \pi_2 \in
\Pi_2(\mu, \nu)$. -/
theorem midpoint_mem_secondaryOptimalPlans {N : ℕ} {c : Euclid N × Euclid N → ℝ≥0∞}
    {μ ν : Measure (Euclid N)} {π₁ π₂ : Measure (Euclid N × Euclid N)}
    (hπ₁ : π₁ ∈ secondaryOptimalPlans c μ ν) (hπ₂ : π₂ ∈ secondaryOptimalPlans c μ ν) :
    (1 / 2 : ℝ≥0∞) • π₁ + (1 / 2 : ℝ≥0∞) • π₂ ∈ secondaryOptimalPlans c μ ν := by
  have hab : (1 / 2 : ℝ≥0) + (1 / 2 : ℝ≥0) = 1 := by norm_num
  have h := smul_add_smul_mem_secondaryOptimalPlans hπ₁ hπ₂ hab
  have hcoe : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) := by simp
  rwa [hcoe] at h

/-! ### Helper Lemmas for Proposition 4.1 -/

/-- Any coupling $\sigma$ of $\mu$ and $\nu$ assigns measure zero to the complement of
$A \times B$ whenever $\mu(A^c) = 0$ and $\nu(B^c) = 0$. -/
private lemma measure_compl_prod_eq_zero_of_isCoupling {N : ℕ} {μ ν : Measure (Euclid N)}
    {σ : Measure (Euclid N × Euclid N)} (hσ : TauCeti.IsCoupling σ μ ν)
    {A B : Set (Euclid N)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hμA : μ Aᶜ = 0) (hνB : ν Bᶜ = 0) :
    σ (A ×ˢ B)ᶜ = 0 := by
  have hsub : (A ×ˢ B)ᶜ ⊆ (Aᶜ ×ˢ univ) ∪ (univ ×ˢ Bᶜ) := by
    rintro ⟨x, y⟩ hxy
    simp only [mem_compl_iff, mem_prod, not_and_or] at hxy
    rcases hxy with hx | hy
    · exact Or.inl ⟨hx, trivial⟩
    · exact Or.inr ⟨trivial, hy⟩
  have h1 : σ (Aᶜ ×ˢ univ) = 0 := by
    rw [hσ.measure_prod_univ hA.compl, hμA]
  have h2 : σ (univ ×ˢ Bᶜ) = 0 := by
    rw [hσ.measure_univ_prod hB.compl, hνB]
  exact measure_mono_null hsub (measure_union_null h1 h2)

/-- Any coupling $\sigma$ of $\mu$ and $\nu$ is concentrated on
$\mathrm{supp}(\mu) \times \mathrm{supp}(\nu)$. -/
private lemma measure_compl_prod_support_eq_zero {N : ℕ} {μ ν : Measure (Euclid N)}
    {σ : Measure (Euclid N × Euclid N)} (hσ : TauCeti.IsCoupling σ μ ν) :
    σ (μ.support ×ˢ ν.support)ᶜ = 0 :=
  measure_compl_prod_eq_zero_of_isCoupling hσ
    μ.isClosed_support.measurableSet ν.isClosed_support.measurableSet
    μ.measure_compl_support ν.measure_compl_support

/-- If two costs $c_1, c_2$ agree on a measurable set $K$ and every coupling of $\mu, \nu$ gives
$K^c$ measure zero, then $c_1$ and $c_2$ have the same integral under every coupling, the same
optimal transport cost, and the same optimal couplings. -/
private lemma isOptimalCoupling_iff_of_eqOn {N : ℕ}
    {c₁ c₂ : Euclid N × Euclid N → ℝ≥0∞} {μ ν : Measure (Euclid N)}
    {K : Set (Euclid N × Euclid N)} (hKe : EqOn c₁ c₂ K)
    (hKnull : ∀ τ : Measure (Euclid N × Euclid N), TauCeti.IsCoupling τ μ ν → τ Kᶜ = 0)
    {σ : Measure (Euclid N × Euclid N)} :
    TauCeti.IsOptimalCoupling c₁ σ μ ν ↔ TauCeti.IsOptimalCoupling c₂ σ μ ν := by
  have hae : ∀ τ : Measure (Euclid N × Euclid N), TauCeti.IsCoupling τ μ ν → c₁ =ᵐ[τ] c₂ := by
    intro τ hτ
    have hK_ae : ∀ᵐ z ∂τ, z ∈ K := ae_iff.mpr (hKnull τ hτ)
    filter_upwards [hK_ae] with z hz using hKe hz
  have hcost : TauCeti.transportCost c₁ μ ν = TauCeti.transportCost c₂ μ ν :=
    TauCeti.transportCost_congr hae
  constructor
  · intro h
    refine ⟨h.toIsCoupling, ?_⟩
    rw [← lintegral_congr_ae (hae σ h.toIsCoupling), h.lintegral_eq, hcost]
  · intro h
    refine ⟨h.toIsCoupling, ?_⟩
    rw [lintegral_congr_ae (hae σ h.toIsCoupling), h.lintegral_eq, hcost]

/-- Upper semicontinuity of $c$-conjugate potentials for a continuous real cost: if
$f(x) + g(y) \le \bar{c}(x, y)$ everywhere and $f(x) = \inf_y (\bar{c}(x, y) - g(y))$,
$g(y) = \inf_x (\bar{c}(x, y) - f(x))$, then $f$ and $g$ are upper semicontinuous and the dual
contact set $\mathrm{dualContactSet}\;(\mathrm{ENNReal.ofReal} \circ \bar{c})\;f\;g$ is closed. -/
private lemma isClosed_dualContactSet_of_conjugate {N : ℕ}
    {cBar : Euclid N × Euclid N → ℝ} (hcBar : Continuous cBar) (hcBar0 : ∀ z, 0 ≤ cBar z)
    {f g : Euclid N → ℝ} (hfeas : ∀ x y, f x + g y ≤ cBar (x, y))
    (hf_eq : ∀ x, f x = ⨅ y, (cBar (x, y) - g y))
    (hg_eq : ∀ y, g y = ⨅ x, (cBar (x, y) - f x)) :
    IsClosed (TauCeti.dualContactSet (fun z ↦ ENNReal.ofReal (cBar z)) f g) := by
  have hbdd_f : ∀ x, BddBelow (range fun y ↦ cBar (x, y) - g y) := fun x ↦
    ⟨f x, by rintro _ ⟨y, rfl⟩; linarith [hfeas x y]⟩
  have hbdd_g : ∀ y, BddBelow (range fun x ↦ cBar (x, y) - f x) := fun y ↦
    ⟨g y, by rintro _ ⟨x, rfl⟩; linarith [hfeas x y]⟩
  have hf_usc : UpperSemicontinuous f := by
    rw [funext hf_eq]
    refine upperSemicontinuous_ciInf hbdd_f fun y ↦ ?_
    exact ((hcBar.comp (continuous_id.prodMk continuous_const)).sub
      continuous_const).upperSemicontinuous
  have hg_usc : UpperSemicontinuous g := by
    rw [funext hg_eq]
    refine upperSemicontinuous_ciInf hbdd_g fun x ↦ ?_
    exact ((hcBar.comp (continuous_const.prodMk continuous_id)).sub
      continuous_const).upperSemicontinuous
  have hF_usc : UpperSemicontinuous (fun z : Euclid N × Euclid N ↦ f z.1 + g z.2 + -cBar z) :=
    ((hf_usc.comp continuous_fst).add (hg_usc.comp continuous_snd)).add
      hcBar.neg.upperSemicontinuous
  have hset : TauCeti.dualContactSet (fun z ↦ ENNReal.ofReal (cBar z)) f g =
      (fun z : Euclid N × Euclid N ↦ f z.1 + g z.2 + -cBar z) ⁻¹' Ici 0 := by
    ext ⟨x, y⟩
    rw [TauCeti.dualContactSet_ofReal hcBar0 f g, TauCeti.mk_mem_contactSet_coe_iff,
      mem_preimage, mem_Ici]
    constructor
    · intro h
      linarith
    · intro h
      linarith [hfeas x y]
  rw [hset]
  exact hF_usc.isClosed_preimage 0

/-! ### Proposition 4.1 (`prop:doublemonotonicity`) for Compactly Supported Marginals -/

/-- Let $c : \mathbb{R}^N \times \mathbb{R}^N \to [0, \infty)$ be a continuous non-negative cost
function, and let $\mu, \nu \in \mathscr{P}(\mathbb{R}^N)$ have compact support. Then every
secondary optimal transport plan $\pi \in \Pi_2(\mu, \nu)$ is concentrated in a Borel measurable
set $\Gamma \subseteq \mathbb{R}^N \times \mathbb{R}^N$ ($\pi(\Gamma^c) = 0$) satisfying
second-order cyclical monotonicity (`IsSecondOrderCyclicallyMonotone c Γ`): for all
$(x, y), (x', y') \in \Gamma$,
1. $c(x, y) + c(x', y') \le c(x, y') + c(x', y)$, and
2. if $c(x, y) + c(x', y') = c(x, y') + c(x', y)$, then
   $d_{eu}^2(x, y) + d_{eu}^2(x', y') \le d_{eu}^2(x, y') + d_{eu}^2(x', y)$. -/
theorem exists_isSecondOrderCyclicallyMonotone_of_isCompact_support {N : ℕ}
    {c : Euclid N × Euclid N → ℝ} (hc : Continuous c) (hc0 : ∀ z, 0 ≤ c z)
    {μ ν : Measure (Euclid N)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμK : IsCompact μ.support) (hνK : IsCompact ν.support)
    {π : Measure (Euclid N × Euclid N)}
    (hπ : π ∈ secondaryOptimalPlans (fun z ↦ ENNReal.ofReal (c z)) μ ν) :
    ∃ Γ : Set (Euclid N × Euclid N),
      MeasurableSet Γ ∧ π Γᶜ = 0 ∧ IsSecondOrderCyclicallyMonotone c Γ := by
  -- Step 1: Truncate `c` outside the compact product support `K = μ.support ×ˢ ν.support`.
  let K : Set (Euclid N × Euclid N) := μ.support ×ˢ ν.support
  have hK_compact : IsCompact K := hμK.prod hνK
  have hK_closed : IsClosed K := μ.isClosed_support.prod ν.isClosed_support
  obtain ⟨M₀, hM₀⟩ := (hK_compact.image hc).bddAbove
  let M : ℝ := max M₀ 0
  have hM0 : 0 ≤ M := le_max_right M₀ 0
  have hc_le_M : ∀ z ∈ K, c z ≤ M := fun z hz ↦
    (hM₀ (mem_image_of_mem c hz)).trans (le_max_left M₀ 0)
  let cBar : Euclid N × Euclid N → ℝ := fun z ↦ min (c z) M
  have hcBar_cont : Continuous cBar := hc.min continuous_const
  have hcBar0 : ∀ z, 0 ≤ cBar z := fun z ↦ le_min (hc0 z) hM0
  have hcBar_bdd : BddAbove (range cBar) := ⟨M, by rintro _ ⟨z, rfl⟩; exact min_le_right _ _⟩
  have hcBar_eq : ∀ z ∈ K, cBar z = c z := fun z hz ↦ min_eq_left (hc_le_M z hz)
  have hEqOn : EqOn (fun z ↦ ENNReal.ofReal (c z)) (fun z ↦ ENNReal.ofReal (cBar z)) K :=
    fun z hz ↦ by dsimp; rw [hcBar_eq z hz]
  have hK_null : ∀ τ : Measure (Euclid N × Euclid N), TauCeti.IsCoupling τ μ ν → τ Kᶜ = 0 :=
    fun _ hτ ↦ measure_compl_prod_support_eq_zero hτ
  -- Step 2: Obtain dual certificate `(f, g)` for `π` with respect to the bounded continuous `cBar`.
  rcases mem_secondaryOptimalPlans_iff.mp hπ with ⟨hπ_opt_mem, hπ_sec⟩
  have hπ_opt : TauCeti.IsOptimalCoupling (fun z ↦ ENNReal.ofReal (c z)) π μ ν :=
    mem_optimalPlans_iff.mp hπ_opt_mem
  have hπ_bar : TauCeti.IsOptimalCoupling (fun z ↦ ENNReal.ofReal (cBar z)) π μ ν :=
    (isOptimalCoupling_iff_of_eqOn hEqOn hK_null).mp hπ_opt
  obtain ⟨f, g, hcert, hf_eq, hg_eq⟩ :=
    hπ_bar.exists_isDualCertificate_of_continuous hcBar_cont hcBar0 hcBar_bdd
  have hfeas : ∀ x y, f x + g y ≤ cBar (x, y) :=
    (TauCeti.dualFeasible_ofReal_iff hcBar0 f g).mp hcert.dualFeasible
  -- Step 3: The contact set `C₁` is closed, so `Γ₁ = C₁ ∩ K` is closed and characterizes `Π₁`.
  let C₁ : Set (Euclid N × Euclid N) :=
    TauCeti.dualContactSet (fun z ↦ ENNReal.ofReal (cBar z)) f g
  have hC₁_closed : IsClosed C₁ :=
    isClosed_dualContactSet_of_conjugate hcBar_cont hcBar0 hfeas hf_eq hg_eq
  let Γ₁ : Set (Euclid N × Euclid N) := C₁ ∩ K
  have hΓ₁_closed : IsClosed Γ₁ := hC₁_closed.inter hK_closed
  have hmem_C₁_iff : ∀ x y, (x, y) ∈ C₁ ↔ f x + g y = cBar (x, y) := by
    intro x y
    rw [ show C₁ = TauCeti.dualContactSet (fun z ↦ ENNReal.ofReal (cBar z)) f g from rfl,
      TauCeti.dualContactSet_ofReal hcBar0 f g, TauCeti.mk_mem_contactSet_coe_iff]
  have hcBar_meas : Measurable fun z ↦ ENNReal.ofReal (cBar z) :=
    ENNReal.measurable_ofReal.comp hcBar_cont.measurable
  have hopt_iff_null : ∀ σ : Measure (Euclid N × Euclid N), TauCeti.IsCoupling σ μ ν →
      (σ ∈ optimalPlans (fun z ↦ ENNReal.ofReal (c z)) μ ν ↔ σ Γ₁ᶜ = 0) := by
    intro σ hσ
    rw [mem_optimalPlans_iff, isOptimalCoupling_iff_of_eqOn hEqOn hK_null]
    constructor
    · intro hσ_opt
      have hcert_σ := hcert.of_isOptimalCoupling hcBar_meas.aemeasurable hσ_opt
      have hC₁_null : σ C₁ᶜ = 0 := ae_iff.mp hcert_σ.ae_mem_dualContactSet
      have hΓ₁_compl : Γ₁ᶜ = C₁ᶜ ∪ Kᶜ := compl_inter C₁ K
      rw [hΓ₁_compl]
      exact measure_union_null hC₁_null (hK_null σ hσ)
    · intro hσ_null
      have hC₁_ae : ∀ᵐ z ∂σ, z ∈ C₁ := by
        rw [ae_iff]
        refine measure_mono_null (fun z hz ↦ ?_) hσ_null
        simp only [Γ₁, mem_compl_iff, mem_inter_iff, not_and_or]
        exact Or.inl hz
      refine ⟨hσ, ?_⟩
      rw [hcert.lintegral_eq_of_ae_mem_dualContactSet hσ hC₁_ae,
        hcert.isOptimalCoupling.lintegral_eq]
  have hπ_Γ₁ : π Γ₁ᶜ = 0 := (hopt_iff_null π hπ_opt.toIsCoupling).mp hπ_opt_mem
  -- Step 4: Form the lower semicontinuous constrained secondary cost `c₂`.
  let c₂ : Euclid N × Euclid N → ℝ≥0∞ :=
    fun z ↦ euclideanSqCost z + TauCeti.transportConstraintCost Γ₁ z
  have hc₂_lsc : LowerSemicontinuous c₂ :=
    lowerSemicontinuous_euclideanSqCost.add
      (TauCeti.lowerSemicontinuous_transportConstraintCost hΓ₁_closed)
  have hπ_prob : IsProbabilityMeasure π := hπ_opt.toIsCoupling.isProbabilityMeasure
  -- Show `∫⁻ z, euclideanSqCost z ∂π ≠ ∞` since `K` is compact and `π Kᶜ = 0`.
  obtain ⟨D, hD⟩ := (hK_compact.image ((continuous_fst.dist continuous_snd).pow 2)).bddAbove
  have hπ_sq_fin : ∫⁻ z, euclideanSqCost z ∂π ≠ ∞ := by
    have hle : ∫⁻ z, euclideanSqCost z ∂π ≤ ∫⁻ _, ENNReal.ofReal D ∂π := by
      refine lintegral_mono_ae ?_
      have hK_ae : ∀ᵐ z ∂π, z ∈ K := by
        rw [ae_iff]
        exact hK_null π hπ_opt.toIsCoupling
      filter_upwards [hK_ae] with z hz
      rw [euclideanSqCost_def]
      exact ENNReal.ofReal_le_ofReal (hD (mem_image_of_mem _ hz))
    refine ne_top_of_le_ne_top (b := ∫⁻ _, ENNReal.ofReal D ∂π) (by simp) hle
  have hπ_c₂_eq : ∫⁻ z, c₂ z ∂π = ∫⁻ z, euclideanSqCost z ∂π := by
    rw [lintegral_add_left measurable_euclideanSqCost,
      (TauCeti.lintegral_transportConstraintCost_eq_zero_iff hΓ₁_closed.measurableSet π).mpr hπ_Γ₁,
      add_zero]
  have hπ_c₂_opt : TauCeti.IsOptimalCoupling c₂ π μ ν := by
    rw [TauCeti.isOptimalCoupling_iff]
    refine ⟨hπ_opt.toIsCoupling, fun σ hσ ↦ ?_⟩
    rw [hπ_c₂_eq, lintegral_add_left measurable_euclideanSqCost]
    by_cases hσ_Γ₁ : σ Γ₁ᶜ = 0
    · have hσ_opt : σ ∈ optimalPlans (fun z ↦ ENNReal.ofReal (c z)) μ ν :=
        (hopt_iff_null σ hσ).mpr hσ_Γ₁
      rw [(TauCeti.lintegral_transportConstraintCost_eq_zero_iff
        hΓ₁_closed.measurableSet σ).mpr hσ_Γ₁, add_zero]
      exact hπ_sec σ hσ_opt
    · rw [(TauCeti.lintegral_transportConstraintCost_eq_top_iff
        hΓ₁_closed.measurableSet σ).mpr hσ_Γ₁, add_top]
      exact le_top
  have hc₂_fin : TauCeti.transportCost c₂ μ ν ≠ ∞ := by
    rw [← hπ_c₂_opt.lintegral_eq, hπ_c₂_eq]
    exact hπ_sq_fin
  -- Step 5: Obtain a Borel `c₂`-cyclically monotone set `S` of full `π`-measure; set `Γ = S ∩ Γ₁`.
  obtain ⟨S, hS_meas, hS_cm, hπ_S⟩ :=
    hπ_c₂_opt.exists_isCyclicallyMonotone_of_lowerSemicontinuous hc₂_lsc hc₂_fin
  refine ⟨S ∩ Γ₁, hS_meas.inter hΓ₁_closed.measurableSet, ?_, ?_⟩
  · rw [compl_inter]
    exact measure_union_null hπ_S hπ_Γ₁
  · refine ⟨fun x y x' y' hxy hx'y' ↦ ?_, fun x y x' y' hxy hx'y' heq ↦ ?_⟩
    · -- Primary 2-point monotonicity `(eq:monot1)`.
      have hxy_K : (x, y) ∈ K := hxy.2.2
      have hx'y'_K : (x', y') ∈ K := hx'y'.2.2
      have hxy'_K : (x, y') ∈ K := ⟨hxy_K.1, hx'y'_K.2⟩
      have hx'y_K : (x', y) ∈ K := ⟨hx'y'_K.1, hxy_K.2⟩
      have h1 : f x + g y = c (x, y) := (hmem_C₁_iff x y).mp hxy.2.1 ▸ hcBar_eq (x, y) hxy_K
      have h2 : f x' + g y' = c (x', y') :=
        (hmem_C₁_iff x' y').mp hx'y'.2.1 ▸ hcBar_eq (x', y') hx'y'_K
      have h3 : f x + g y' ≤ c (x, y') := hcBar_eq (x, y') hxy'_K ▸ hfeas x y'
      have h4 : f x' + g y ≤ c (x', y) := hcBar_eq (x', y) hx'y_K ▸ hfeas x' y
      linarith
    · -- Secondary 2-point Euclidean monotonicity `(eq:monot2)` upon primary equality.
      have hxy_K : (x, y) ∈ K := hxy.2.2
      have hx'y'_K : (x', y') ∈ K := hx'y'.2.2
      have hxy'_K : (x, y') ∈ K := ⟨hxy_K.1, hx'y'_K.2⟩
      have hx'y_K : (x', y) ∈ K := ⟨hx'y'_K.1, hxy_K.2⟩
      have h1 : f x + g y = c (x, y) := (hmem_C₁_iff x y).mp hxy.2.1 ▸ hcBar_eq (x, y) hxy_K
      have h2 : f x' + g y' = c (x', y') :=
        (hmem_C₁_iff x' y').mp hx'y'.2.1 ▸ hcBar_eq (x', y') hx'y'_K
      have h3 : f x + g y' ≤ c (x, y') := hcBar_eq (x, y') hxy'_K ▸ hfeas x y'
      have h4 : f x' + g y ≤ c (x', y) := hcBar_eq (x', y) hx'y_K ▸ hfeas x' y
      have hxy'_C₁ : (x, y') ∈ C₁ := by
        rw [hmem_C₁_iff, hcBar_eq (x, y') hxy'_K]
        linarith
      have hx'y_C₁ : (x', y) ∈ C₁ := by
        rw [hmem_C₁_iff, hcBar_eq (x', y) hx'y_K]
        linarith
      have hxy'_Γ₁ : (x, y') ∈ Γ₁ := ⟨hxy'_C₁, hxy'_K⟩
      have hx'y_Γ₁ : (x', y) ∈ Γ₁ := ⟨hx'y_C₁, hx'y_K⟩
      have hcm := hS_cm.add_le_add_swap hxy.1 hx'y'.1
      simp only [c₂, euclideanSqCost_apply,
        TauCeti.transportConstraintCost_of_mem hxy.2,
        TauCeti.transportConstraintCost_of_mem hx'y'.2,
        TauCeti.transportConstraintCost_of_mem hxy'_Γ₁,
        TauCeti.transportConstraintCost_of_mem hx'y_Γ₁, add_zero] at hcm
      rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
        ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)] at hcm
      exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (sq_nonneg _) (sq_nonneg _))).mp hcm

/-! ### Extension of Proposition 4.1 to General Probability Measures via Compact Exhaustion -/

/-- Normalized restriction of a secondary optimal plan $\pi \in \Pi_2(\mu, \nu)$ to a measurable set
$E$ with $\pi(E) > 0$ is a secondary optimal plan for its own marginals, provided $\pi$ has finite
primary and secondary transport costs. -/
private lemma rescaled_restrict_mem_secondaryOptimalPlans {N : ℕ}
    {c : Euclid N × Euclid N → ℝ≥0∞} {μ ν : Measure (Euclid N)}
    [IsProbabilityMeasure μ]
    {π : Measure (Euclid N × Euclid N)}
    (hπ : π ∈ secondaryOptimalPlans c μ ν)
    (hc_fin : ∫⁻ z, c z ∂π ≠ ∞) (hsq_fin : ∫⁻ z, euclideanSqCost z ∂π ≠ ∞)
    {E : Set (Euclid N × Euclid N)} (hE : MeasurableSet E) (hπE : π E ≠ 0) :
    let πE := (π E)⁻¹ • π.restrict E
    IsProbabilityMeasure πE.fst ∧ IsProbabilityMeasure πE.snd ∧
      πE ∈ secondaryOptimalPlans c πE.fst πE.snd := by
  intro πE
  rcases mem_secondaryOptimalPlans_iff.mp hπ with ⟨hπ_opt_mem, hπ_sec⟩
  have hπ_opt : TauCeti.IsOptimalCoupling c π μ ν := mem_optimalPlans_iff.mp hπ_opt_mem
  have hπ_prob : IsProbabilityMeasure π := hπ_opt.toIsCoupling.isProbabilityMeasure
  have hπE_top : π E ≠ ∞ := measure_ne_top π E
  have hπE_prob : IsProbabilityMeasure πE :=
    ⟨by simp [πE, Measure.restrict_apply MeasurableSet.univ, ENNReal.inv_mul_cancel hπE hπE_top]⟩
  have hπE_cpl : TauCeti.IsCoupling πE πE.fst πE.snd := ⟨rfl, rfl⟩
  have hμE_prob : IsProbabilityMeasure πE.fst := hπE_cpl.swap.isProbabilityMeasure_right
  have hνE_prob : IsProbabilityMeasure πE.snd := hπE_cpl.isProbabilityMeasure_right
  have hπ_decomp : π.restrict Eᶜ + π E • πE = π := by
    have hsmul : π E • πE = π.restrict E := by
      dsimp [πE]
      rw [smul_smul, ENNReal.mul_inv_cancel hπE hπE_top, one_smul]
    rw [hsmul, add_comm, Measure.restrict_add_restrict_compl hE]
  -- Rerouting `π` on `E` via any coupling `σ'` of `πE.fst` and `πE.snd` gives a coupling of `μ, ν`.
  have hreroute : ∀ σ' : Measure (Euclid N × Euclid N), TauCeti.IsCoupling σ' πE.fst πE.snd →
      TauCeti.IsCoupling (π.restrict Eᶜ + π E • σ') μ ν := by
    intro σ' hσ'
    have h1 : TauCeti.IsCoupling (π.restrict Eᶜ) (π.restrict Eᶜ).fst (π.restrict Eᶜ).snd :=
      ⟨rfl, rfl⟩
    have h2 : TauCeti.IsCoupling (π E • σ') (π E • πE.fst) (π E • πE.snd) := hσ'.smul (π E)
    have h3 : TauCeti.IsCoupling (π E • πE) (π E • πE.fst) (π E • πE.snd) := hπE_cpl.smul (π E)
    have hsum := h1.add h2
    rw [← h3.fst_eq, ← h3.snd_eq, ← Measure.fst_add, ← Measure.snd_add, hπ_decomp,
      hπ_opt.toIsCoupling.fst_eq, hπ_opt.toIsCoupling.snd_eq] at hsum
    exact hsum
  -- Compare integrals of any finite-cost `f` under `π` and `π.restrict Eᶜ + π E • σ'`.
  have hlintegral_le_iff : ∀ (f : Euclid N × Euclid N → ℝ≥0∞), ∫⁻ z, f z ∂π ≠ ∞ →
      ∀ σ' : Measure (Euclid N × Euclid N),
      (∫⁻ z, f z ∂π ≤ ∫⁻ z, f z ∂(π.restrict Eᶜ + π E • σ') ↔
        ∫⁻ z, f z ∂πE ≤ ∫⁻ z, f z ∂σ') := by
    intro f hf_fin σ'
    have hcompl_fin : ∫⁻ z, f z ∂(π.restrict Eᶜ) ≠ ∞ :=
      ne_top_of_le_ne_top hf_fin (setLIntegral_le_lintegral Eᶜ f)
    have hπ_int : ∫⁻ z, f z ∂π = ∫⁻ z, f z ∂(π.restrict Eᶜ) + π E * ∫⁻ z, f z ∂πE := by
      calc ∫⁻ z, f z ∂π = ∫⁻ z, f z ∂(π.restrict Eᶜ + π E • πE) := by rw [hπ_decomp]
        _ = ∫⁻ z, f z ∂(π.restrict Eᶜ) + π E * ∫⁻ z, f z ∂πE := by
          rw [lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
    have hσ_int : ∫⁻ z, f z ∂(π.restrict Eᶜ + π E • σ') =
        ∫⁻ z, f z ∂(π.restrict Eᶜ) + π E * ∫⁻ z, f z ∂σ' := by
      rw [lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
    rw [hπ_int, hσ_int, ENNReal.add_le_add_iff_left hcompl_fin,
      ENNReal.mul_le_mul_iff_right hπE hπE_top]
  have hπE_opt : TauCeti.IsOptimalCoupling c πE πE.fst πE.snd := by
    rw [TauCeti.isOptimalCoupling_iff]
    refine ⟨hπE_cpl, fun σ' hσ' ↦ ?_⟩
    exact (hlintegral_le_iff c hc_fin σ').mp (hπ_opt.lintegral_le (hreroute σ' hσ'))
  refine ⟨hμE_prob, hνE_prob, mem_secondaryOptimalPlans_iff.mpr
    ⟨mem_optimalPlans_iff.mpr hπE_opt, fun σ' hσ'_opt_mem ↦ ?_⟩⟩
  have hσ'_opt : TauCeti.IsOptimalCoupling c σ' πE.fst πE.snd :=
    mem_optimalPlans_iff.mp hσ'_opt_mem
  have hσ_opt : TauCeti.IsOptimalCoupling c (π.restrict Eᶜ + π E • σ') μ ν := by
    rw [TauCeti.isOptimalCoupling_iff]
    refine ⟨hreroute σ' hσ'_opt.toIsCoupling, fun τ hτ ↦ ?_⟩
    have hle : ∫⁻ z, c z ∂(π.restrict Eᶜ + π E • σ') ≤ ∫⁻ z, c z ∂π := by
      have hπ_int : ∫⁻ z, c z ∂π = ∫⁻ z, c z ∂(π.restrict Eᶜ) + π E * ∫⁻ z, c z ∂πE := by
        calc ∫⁻ z, c z ∂π = ∫⁻ z, c z ∂(π.restrict Eᶜ + π E • πE) := by rw [hπ_decomp]
          _ = ∫⁻ z, c z ∂(π.restrict Eᶜ) + π E * ∫⁻ z, c z ∂πE := by
            rw [lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
      rw [hπ_int, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul,
        hσ'_opt.lintegral_eq, hπE_opt.lintegral_eq]
    exact hle.trans (hπ_opt.lintegral_le hτ)
  exact (hlintegral_le_iff euclideanSqCost hsq_fin σ').mp
    (hπ_sec _ (mem_optimalPlans_iff.mpr hσ_opt))

/-- For a measure $\pi$ restricted to a closed rectangle $A \times B$ and rescaled, the supports of
both marginals are contained in $A$ and $B$ respectively, and hence are compact when $A$ and $B$
are compact. -/
private lemma isCompact_support_marginals_rescaled_restrict {N : ℕ}
    (π : Measure (Euclid N × Euclid N)) (a : ℝ≥0∞)
    {A B : Set (Euclid N)} (hA : IsCompact A) (hB : IsCompact B) :
    let πE := a • π.restrict (A ×ˢ B)
    IsCompact πE.fst.support ∧ IsCompact πE.snd.support := by
  intro πE
  have hA_closed : IsClosed A := hA.isClosed
  have hB_closed : IsClosed B := hB.isClosed
  have hπE_cpl : TauCeti.IsCoupling πE πE.fst πE.snd := ⟨rfl, rfl⟩
  have hfst_compl : πE.fst Aᶜ = 0 := by
    rw [← hπE_cpl.measure_prod_univ hA_closed.isOpen_compl.measurableSet]
    dsimp [πE]
    rw [smul_apply, Measure.restrict_apply (hA_closed.isOpen_compl.measurableSet.prod
      MeasurableSet.univ)]
    have hempty : (Aᶜ ×ˢ (univ : Set (Euclid N))) ∩ (A ×ˢ B) = ∅ := by
      ext ⟨x, y⟩
      simp only [mem_inter_iff, mem_prod, mem_compl_iff, mem_empty_iff_false, iff_false]
      rintro ⟨⟨hxA, _⟩, ⟨hxA', _⟩⟩
      exact hxA hxA'
    rw [hempty, measure_empty, smul_zero]
  have hsnd_compl : πE.snd Bᶜ = 0 := by
    rw [← hπE_cpl.measure_univ_prod hB_closed.isOpen_compl.measurableSet]
    dsimp [πE]
    rw [smul_apply, Measure.restrict_apply (MeasurableSet.univ.prod
      hB_closed.isOpen_compl.measurableSet)]
    have hempty : ((univ : Set (Euclid N)) ×ˢ Bᶜ) ∩ (A ×ˢ B) = ∅ := by
      ext ⟨x, y⟩
      simp only [mem_inter_iff, mem_prod, mem_compl_iff, mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, hyB⟩, ⟨_, hyB'⟩⟩
      exact hyB hyB'
    rw [hempty, measure_empty, smul_zero]
  have hsub_fst : πE.fst.support ⊆ A :=
    Measure.support_subset_of_isClosed hA_closed (ae_iff.mpr hfst_compl)
  have hsub_snd : πE.snd.support ⊆ B :=
    Measure.support_subset_of_isClosed hB_closed (ae_iff.mpr hsnd_compl)
  exact ⟨hA.of_isClosed_subset Measure.isClosed_support hsub_fst,
    hB.of_isClosed_subset Measure.isClosed_support hsub_snd⟩

/-- Let $c : \mathbb{R}^N \times \mathbb{R}^N \to [0, \infty)$ be a continuous non-negative cost
function, and let $\mu, \nu \in \mathscr{P}(\mathbb{R}^N)$ be arbitrary probability measures.
If $\pi \in \Pi_2(\mu, \nu)$ has finite primary cost ($\int c \, \mathrm{d}\pi < \infty$) and
finite secondary Euclidean cost ($\int d_{eu}^2 \, \mathrm{d}\pi < \infty$), then $\pi$ is
concentrated in a Borel measurable set $\Gamma \subseteq \mathbb{R}^N \times \mathbb{R}^N$
($\pi(\Gamma^c) = 0$) satisfying second-order cyclical monotonicity
(`IsSecondOrderCyclicallyMonotone c Γ`). -/
theorem exists_isSecondOrderCyclicallyMonotone_of_mem_secondaryOptimalPlans {N : ℕ}
    {c : Euclid N × Euclid N → ℝ} (hc : Continuous c) (hc0 : ∀ z, 0 ≤ c z)
    {μ ν : Measure (Euclid N)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {π : Measure (Euclid N × Euclid N)}
    (hπ : π ∈ secondaryOptimalPlans (fun z ↦ ENNReal.ofReal (c z)) μ ν)
    (hc_fin : ∫⁻ z, ENNReal.ofReal (c z) ∂π ≠ ∞)
    (hsq_fin : ∫⁻ z, euclideanSqCost z ∂π ≠ ∞) :
    ∃ Γ : Set (Euclid N × Euclid N),
      MeasurableSet Γ ∧ π Γᶜ = 0 ∧ IsSecondOrderCyclicallyMonotone c Γ := by
  have hπ_opt : TauCeti.IsOptimalCoupling (fun z ↦ ENNReal.ofReal (c z)) π μ ν :=
    mem_optimalPlans_iff.mp (mem_secondaryOptimalPlans_iff.mp hπ).1
  have hπ_prob : IsProbabilityMeasure π := hπ_opt.toIsCoupling.isProbabilityMeasure_of_right
  -- Exhaust `Euclid N × Euclid N` by compact boxes `K n = closedBall 0 n ×ˢ closedBall 0 n`.
  let B : ℕ → Set (Euclid N) := fun n ↦ Metric.closedBall 0 (n : ℝ)
  let K : ℕ → Set (Euclid N × Euclid N) := fun n ↦ B n ×ˢ B n
  have hB_compact : ∀ n, IsCompact (B n) := fun n ↦ isCompact_closedBall 0 (n : ℝ)
  have hK_meas : ∀ n, MeasurableSet (K n) := fun n ↦
    (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall).measurableSet
  have hK_mono : Monotone K := fun m n hmn ↦
    prod_mono (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hmn))
      (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hmn))
  have hK_iUnion : (⋃ n : ℕ, K n) = univ := by
    ext ⟨x, y⟩
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_ge (max (dist x 0) (dist y 0))
    exact ⟨n, Metric.mem_closedBall.mpr ((le_max_left _ _).trans hn),
      Metric.mem_closedBall.mpr ((le_max_right _ _).trans hn)⟩
  -- For each `n`, construct a Borel set `Γn n ⊆ K n` of full `π`-measure in `K n` that is
  -- second-order cyclically monotone.
  have hex_n : ∀ n : ℕ, ∃ S : Set (Euclid N × Euclid N),
      MeasurableSet S ∧ S ⊆ K n ∧ π (K n \ S) = 0 ∧ IsSecondOrderCyclicallyMonotone c S := by
    intro n
    by_cases hπKn : π (K n) = 0
    · refine ⟨∅, MeasurableSet.empty, empty_subset _, ?_,
        isSecondOrderCyclicallyMonotone_empty c⟩
      simpa using hπKn
    · obtain ⟨hμn_prob, hνn_prob, hπn_sec⟩ :=
        rescaled_restrict_mem_secondaryOptimalPlans hπ hc_fin hsq_fin (hK_meas n) hπKn
      obtain ⟨hμn_K, hνn_K⟩ :=
        isCompact_support_marginals_rescaled_restrict π (π (K n))⁻¹ (hB_compact n) (hB_compact n)
      obtain ⟨S₀, hS₀_meas, hS₀_null, hS₀_cm⟩ :=
        exists_isSecondOrderCyclicallyMonotone_of_isCompact_support hc hc0 hμn_K hνn_K hπn_sec
      refine ⟨S₀ ∩ K n, hS₀_meas.inter (hK_meas n), inter_subset_right, ?_,
        hS₀_cm.mono inter_subset_left⟩
      have hdiff : K n \ (S₀ ∩ K n) = S₀ᶜ ∩ K n := by
        ext z
        simp only [Set.mem_sdiff, mem_inter_iff, mem_compl_iff]
        tauto
      rw [hdiff]
      have hsmul_zero : (π (K n))⁻¹ * π (S₀ᶜ ∩ K n) = 0 := by
        simpa [smul_apply, Measure.restrict_apply hS₀_meas.compl] using hS₀_null
      have hinv_ne : (π (K n))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top π (K n))
      exact (mul_eq_zero.mp hsmul_zero).resolve_left hinv_ne
  choose Γn hΓn_meas hΓn_sub hΓn_null hΓn_cm using hex_n
  -- Intersect along the tail `m ≥ n` so the sets become monotone in `n`.
  let Γtilde : ℕ → Set (Euclid N × Euclid N) :=
    fun n ↦ K n ∩ ⋂ (m : ℕ) (_ : n ≤ m), Γn m
  have hΓtilde_meas : ∀ n, MeasurableSet (Γtilde n) := fun n ↦
    (hK_meas n).inter (MeasurableSet.biInter (to_countable _) fun m _ ↦ hΓn_meas m)
  have hΓtilde_sub : ∀ n, Γtilde n ⊆ Γn n := by
    intro n z hz
    exact mem_iInter₂.mp hz.2 n le_rfl
  have hΓtilde_mono : Monotone Γtilde := by
    intro n₁ n₂ hn₁₂ z hz
    refine ⟨hK_mono hn₁₂ hz.1, mem_iInter₂.mpr fun m hm ↦ ?_⟩
    exact mem_iInter₂.mp hz.2 m (hn₁₂.trans hm)
  have hΓtilde_null : ∀ n, π (K n \ Γtilde n) = 0 := by
    intro n
    have hdiff_sub : K n \ Γtilde n ⊆ ⋃ m : ℕ, (K m \ Γn m) := by
      intro z hz
      have hzK : z ∈ K n := hz.1
      have hznot : z ∉ Γtilde n := hz.2
      have hnot : ¬ ∀ m, n ≤ m → z ∈ Γn m :=
        fun hall ↦ hznot ⟨hzK, mem_iInter₂.mpr hall⟩
      push Not at hnot
      rcases hnot with ⟨m, hnm, hzm⟩
      exact mem_iUnion.mpr ⟨m, hK_mono hnm hzK, hzm⟩
    exact measure_mono_null hdiff_sub (measure_iUnion_null hΓn_null)
  -- Take `Γ = ⋃ n, Γtilde n`.
  refine ⟨⋃ n : ℕ, Γtilde n, MeasurableSet.iUnion hΓtilde_meas, ?_, ?_⟩
  · have hcompl_sub : (⋃ n : ℕ, Γtilde n)ᶜ ⊆ ⋃ n : ℕ, (K n \ Γtilde n) := by
      intro z hz
      have hzK : z ∈ ⋃ n : ℕ, K n := by
        rw [hK_iUnion]
        trivial
      rcases mem_iUnion.mp hzK with ⟨n, hzn⟩
      exact mem_iUnion.mpr ⟨n, hzn, fun hzt ↦ hz (mem_iUnion.mpr ⟨n, hzt⟩)⟩
    exact measure_mono_null hcompl_sub (measure_iUnion_null hΓtilde_null)
  · refine ⟨fun x y x' y' hxy hx'y' ↦ ?_, fun x y x' y' hxy hx'y' heq ↦ ?_⟩
    · rcases mem_iUnion.mp hxy with ⟨n₁, hn₁⟩
      rcases mem_iUnion.mp hx'y' with ⟨n₂, hn₂⟩
      let n := max n₁ n₂
      have h1 : (x, y) ∈ Γn n := hΓtilde_sub n (hΓtilde_mono (le_max_left n₁ n₂) hn₁)
      have h2 : (x', y') ∈ Γn n := hΓtilde_sub n (hΓtilde_mono (le_max_right n₁ n₂) hn₂)
      exact (hΓn_cm n).primary_le h1 h2
    · rcases mem_iUnion.mp hxy with ⟨n₁, hn₁⟩
      rcases mem_iUnion.mp hx'y' with ⟨n₂, hn₂⟩
      let n := max n₁ n₂
      have h1 : (x, y) ∈ Γn n := hΓtilde_sub n (hΓtilde_mono (le_max_left n₁ n₂) hn₁)
      have h2 : (x', y') ∈ Γn n := hΓtilde_sub n (hΓtilde_mono (le_max_right n₁ n₂) hn₂)
      exact (hΓn_cm n).secondary_le h1 h2 heq

end Papers.arxiv_2410_22576
