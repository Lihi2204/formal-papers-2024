module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Le Phuoc Hai, Felipe Lara, Boris S.
   Mordukhovich, "Regular Subgradients of Marginal Functions with Applications to Calculus and
   Bilevel Programming", arXiv:2405.20737, https://arxiv.org/abs/2405.20737. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2405.20737/README.md.
-/

public import Papers.arxiv_2405_20737.VariationalCalculus

/-!
# Sum Rules, Chain Rules, and Graph Normals for Regular and Singular Subgradients

This module formalizes the remaining results of Section 5 of Le Phuoc Hai, Felipe Lara, and
Boris S. Mordukhovich, *Regular Subgradients of Marginal Functions with Applications to Calculus
and Bilevel Programming* (`arXiv:2405.20737`), under standard Lean axioms across real
seminormed and normed spaces: sum rules under $(Q_2)$ (Theorem 5.3), chain rules under $(Q_2)$
(Theorem 5.4), regular normals to epigraphs and graphs (Lemma 5.5), and chain rules with
real-valued inner maps (Corollary 5.6).

## Main declarations

- Sum rules: `sumCost`, `frechetSubdiff_add_coe_eq_of_isMapCalmAt_of_mqc2`,
  `frechetSingularSubdiff_add_coe_eq_of_isMapCalmAt_of_mqc2`,
  `frechetSubdiff_add_eq_of_isERealCalmAt_of_mqc2`,
  `frechetSingularSubdiff_add_eq_of_isERealCalmAt_of_mqc2`.
- Chain rules: `prodAssocIsometry`, `frechetSubdiff_comp_eq_biUnion_of_isMapCalmAt_of_mqc2`,
  `frechetSingularSubdiff_comp_eq_biUnion_of_isMapCalmAt_of_mqc2`,
  `frechetSubdiff_comp_eq_biUnion_of_isMapCalmAt_of_mqc2_prod`,
  `frechetSingularSubdiff_comp_eq_biUnion_of_isMapCalmAt_of_mqc2_prod`.
- Epigraph and graph normals (Lemma 5.5):
  `mem_frechetNormalCone_epigraphSet_iff_pos_and_mem_frechetSubdiff`,
  `mem_frechetNormalCone_epigraphSet_iff_of_ne_zero`,
  `mem_frechetSubdiff_mul_imp_mem_frechetNormalCone_graph`,
  `mem_frechetNormalCone_graph_iff_mem_frechetSubdiff_mul_of_continuousAt`,
  `mem_frechetNormalCone_graph_iff_mem_frechetSubdiff_mul_of_isCalmOnAt`,
  `mem_frechetNormalCone_graph_iff_mem_frechetSubdiff_mul_of_isMapCalmAt`,
  `mem_frechetNormalCone_graph_iff_mem_regularCoderivative`,
  `graphNormalLscWitness`, `not_iff_frechetNormalCone_graph_without_continuousAt`,
  `graphNormalContinuousWitness`, `not_iff_frechetNormalCone_graph_at_zero_of_continuousAt`.
- Real-valued inner-map chain rules (Corollary 5.6):
  `frechetSubdiff_comp_real_eq`, `frechetSingularSubdiff_comp_real_eq`,
  `frechetSubdiff_comp_real_eq_of_nonempty`, `frechetSingularSubdiff_comp_real_eq_of_nonempty`,
  `scalarChainEmptySubdiffG`, `scalarChainEmptySubdiffH`,
  `not_eq_chain_cor_unamended_when_frechetSubdiff_empty`.

## Source correspondence

Read against `main.tex` (Section 5, lines 1064–1209):
- Theorem 5.3 (`\label{sum-rule}`, lines 1064–1082): `sumCost`,
  `frechetSubdiff_add_coe_eq_of_isMapCalmAt_of_mqc2`,
  `frechetSingularSubdiff_add_coe_eq_of_isMapCalmAt_of_mqc2`,
  `frechetSubdiff_add_eq_of_isERealCalmAt_of_mqc2`,
  `frechetSingularSubdiff_add_eq_of_isERealCalmAt_of_mqc2`.
- Theorem 5.4 (`\label{theo172024}`, eqs. `(5.2)`–`(5.3)`, lines 1084–1104): `prodAssocIsometry`,
  `frechetSubdiff_comp_eq_biUnion_of_isMapCalmAt_of_mqc2`,
  `frechetSingularSubdiff_comp_eq_biUnion_of_isMapCalmAt_of_mqc2`, and `_prod` wrappers.
- Lemma 5.5 (`\label{lem172023}`, eqs. `(5.4)`–`(5.5)`, lines 1108–1178):
  `mem_frechetNormalCone_epigraphSet_iff_of_ne_zero`,
  `mem_frechetNormalCone_epigraphSet_iff_pos_and_mem_frechetSubdiff`,
  `mem_frechetSubdiff_mul_imp_mem_frechetNormalCone_graph`,
  `mem_frechetNormalCone_graph_iff_mem_frechetSubdiff_mul_of_continuousAt`,
  `mem_frechetNormalCone_graph_iff_mem_frechetSubdiff_mul_of_isMapCalmAt`,
  `graphNormalLscWitness`, `not_iff_frechetNormalCone_graph_without_continuousAt`,
  `graphNormalContinuousWitness`, `not_iff_frechetNormalCone_graph_at_zero_of_continuousAt`.
- Corollary 5.6 (`\label{chain-cor}`, eqs. `(5.8)`–`(5.9)`, lines 1182–1208):
  `frechetSubdiff_comp_real_eq`, `frechetSingularSubdiff_comp_real_eq`,
  `frechetSubdiff_comp_real_eq_of_nonempty`, `frechetSingularSubdiff_comp_real_eq_of_nonempty`,
  `scalarChainEmptySubdiffG`, `scalarChainEmptySubdiffH`,
  `not_eq_chain_cor_unamended_when_frechetSubdiff_empty`.

## Formalization notes

- **Lemma 5.5 `(5.5)` (`\label{eq:cr12}`, `main.tex` lines 1116–1120, 1151–1178)**: In
  `arXiv:2405.20737v1`, $(x^*, -\lambda) \in \widehat{N}((\bar{x}, f(\bar{x})); \mathrm{gph}\, f)
  \Longleftrightarrow x^* \in \widehat{\partial}(\lambda f)(\bar{x})$ ($\lambda \neq 0$) is
  stated without continuity of $f$ at $\bar{x}$; line 1151 applies $\|(x, f(x)) - (\bar{x},
  f(\bar{x}))\| < \delta$ for all $x \in \mathbb{B}(\bar{x}, \delta)$, which silently assumes
  $|f(x) - f(\bar{x})| < \delta$. Without `ContinuousAt f xBar`, `(→)` fails for the lower
  semicontinuous function $f(0) = 0, f(x) = 1$ ($x \neq 0$) at $\lambda = -1 \neq 0$, $x^* = 0$
  (`not_iff_frechetNormalCone_graph_without_continuousAt`). `(←)` holds unconditionally
  (`mem_frechetSubdiff_mul_imp_mem_frechetNormalCone_graph`), `(↔)` holds for $\lambda \neq 0$
  under `ContinuousAt f xBar`
  (`mem_frechetNormalCone_graph_iff_mem_frechetSubdiff_mul_of_continuousAt`), and `(↔)` holds
  for all $\lambda \in \mathbb{R}$ (including $\lambda = 0$, where `ContinuousAt` alone fails on
  $\sqrt{|x|}$ per `not_iff_frechetNormalCone_graph_at_zero_of_continuousAt`) under calmness of
  $f$ at $\bar{x}$ (`mem_frechetNormalCone_graph_iff_mem_frechetSubdiff_mul_of_isMapCalmAt`).
- **Corollary 5.6 `(5.8)`–`(5.9)` (`\label{eq:cr13}`, `\label{eq:cr15}`, `main.tex` lines
  1188–1206)**: In `arXiv:2405.20737v1`, Case 1 ($\lambda = 0$) writes $\lambda \widehat{\partial}
  g(\bar{x})$ under $\lambda \ge 0$, which yields $0 \cdot \emptyset = \emptyset \neq \{0\}$ when
  $\widehat{\partial} g(\bar{x}) = \emptyset$ (e.g. $g(x) = -|x|$, $h \equiv 0$ at $\bar{x} = 0$,
  `not_eq_chain_cor_unamended_when_frechetSubdiff_empty`). Separating $\lambda = 0$ to $\{0\}$
  gives the unconditional formulas (`frechetSubdiff_comp_real_eq`,
  `frechetSingularSubdiff_comp_real_eq`), and `(5.8)`–`(5.9)` hold as written when
  $\widehat{\partial} g(\bar{x})$ is nonempty (`frechetSubdiff_comp_real_eq_of_nonempty`,
  `frechetSingularSubdiff_comp_real_eq_of_nonempty`).
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal Pointwise

namespace Papers.arxiv_2405_20737

/-! ### Private Helpers -/

private lemma clm_real_apply (ξ : ℝ →L[ℝ] ℝ) (t : ℝ) : ξ t = t * ξ 1 := by
  simpa [smul_eq_mul] using ξ.map_smul t (1 : ℝ)

private lemma zero_smul_set_of_nonempty {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}
    (hS : S.Nonempty) : (0 : ℝ) • S = {0} := by
  ext x; simp only [Set.mem_smul_set, zero_smul, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ hS.elim fun w hw ↦ ⟨w, hw, h.symm⟩⟩

private lemma frechetNormalCone_univ_seminormed {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (x : E) : VariationalAnalysis.frechetNormalCone Set.univ x = {0} := by
  ext ξ; rw [VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos, mem_singleton_iff]
  exact ⟨fun ⟨_, h⟩ ↦ clm_eq_zero_of_eventually_le_norm fun ε hε ↦
      let ⟨δ, hδ, hc⟩ := h ε hε
      Metric.eventually_nhds_iff.2
        ⟨δ, hδ, fun y hy ↦ hc y trivial (by simpa [dist_eq_norm] using hy)⟩,
    fun h ↦ ⟨trivial, fun ε hε ↦ ⟨1, zero_lt_one, fun y _ _ ↦ by
      rw [h, zero_apply]; positivity⟩⟩⟩

/-! ### Section 1: Sum Rules (Theorem 5.3) -/

section SumRules

/-- Auxiliary two-variable cost $\varphi(x, y) := \varphi_1(x) + y$ for the sum rule. -/
noncomputable def sumCost {X : Type*} (φ₁ : X → EReal) (p : X × ℝ) : EReal :=
  φ₁ p.1 + (p.2 : EReal)

theorem sumCost_def {X : Type*} (φ₁ : X → EReal) (p : X × ℝ) :
    sumCost φ₁ p = φ₁ p.1 + (p.2 : EReal) := rfl

@[simp, grind =]
theorem sumCost_apply {X : Type*} (φ₁ : X → EReal) (x : X) (y : ℝ) :
    sumCost φ₁ (x, y) = φ₁ x + (y : EReal) := rfl

private def sumCostEquiv (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] :
    ((X × ℝ) × ℝ) ≃L[ℝ] ((X × ℝ) × ℝ) where
  toFun p := ((p.1.1, p.2 - p.1.2), p.1.2)
  invFun q := ((q.1.1, q.2), q.1.2 + q.2)
  map_add' p q := by ext <;> simp; ring
  map_smul' r p := by ext <;> simp; ring
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp

@[simp]
private lemma sumCostEquiv_apply {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (p : (X × ℝ) × ℝ) : sumCostEquiv X p = ((p.1.1, p.2 - p.1.2), p.1.2) := rfl

@[simp]
private lemma sumCostEquiv_symm_apply {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (q : (X × ℝ) × ℝ) : (sumCostEquiv X).symm q = ((q.1.1, q.2), q.1.2 + q.2) := rfl

private lemma ereal_add_coe_le_coe_iff (z : EReal) (y α : ℝ) :
    z + (y : EReal) ≤ (α : EReal) ↔ z ≤ ((α - y : ℝ) : EReal) := by
  induction z with
  | bot => simp
  | top => rw [EReal.top_add_coe]; simp only [top_le_iff, EReal.coe_ne_top]
  | coe r => rw [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff, le_sub_iff_add_le]

private lemma epigraphSet_sumCost_eq_preimage {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] (φ₁ : X → EReal) :
    VariationalAnalysis.epigraphSet (sumCost φ₁) =
      sumCostEquiv X ⁻¹' (VariationalAnalysis.epigraphSet φ₁ ×ˢ (Set.univ : Set ℝ)) := by
  ext ⟨⟨x, y⟩, α⟩
  simp [VariationalAnalysis.mem_epigraphSet_iff, ereal_add_coe_le_coe_iff]

private lemma sumCost_eq_coe_of_finite {X : Type*} {φ₁ : X → EReal} {xBar : X}
    (hbot : φ₁ xBar ≠ ⊥) (htop : φ₁ xBar ≠ ⊤) (yBar : ℝ) :
    sumCost φ₁ (xBar, yBar) = (((φ₁ xBar).toReal + yBar : ℝ) : EReal) := by
  conv_lhs => rw [sumCost_apply, ← EReal.coe_toReal htop hbot, ← EReal.coe_add]

private lemma mem_frechetSubdiff_sumCost_iff {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {φ₁ : X → EReal} {xBar : X} (hbot : φ₁ xBar ≠ ⊥) (htop : φ₁ xBar ≠ ⊤)
    (yBar : ℝ) {ζ : (X × ℝ) →L[ℝ] ℝ} :
    ζ ∈ VariationalAnalysis.frechetSubdiff (sumCost φ₁) (xBar, yBar) ↔
      ζ.comp (.inl ℝ X ℝ) ∈ VariationalAnalysis.frechetSubdiff φ₁ xBar ∧
        ζ.comp (.inr ℝ X ℝ) = ContinuousLinearMap.id ℝ ℝ := by
  have hs_val := sumCost_eq_coe_of_finite hbot htop yBar
  have hs_bot : sumCost φ₁ (xBar, yBar) ≠ ⊥ := hs_val ▸ EReal.coe_ne_bot _
  have hs_top : sumCost φ₁ (xBar, yBar) ≠ ⊤ := hs_val ▸ EReal.coe_ne_top _
  have hs_tr : (sumCost φ₁ (xBar, yBar)).toReal = (φ₁ xBar).toReal + yBar := by
    rw [hs_val, EReal.toReal_coe]
  rw [mem_frechetSubdiff_iff_epigraphLinear_mem_frechetNormalCone_seminormed hs_bot hs_top,
    hs_tr, epigraphSet_sumCost_eq_preimage,
    VariationalAnalysis.mem_frechetNormalCone_preimage_iff (sumCostEquiv X)]
  have hpt : sumCostEquiv X ((xBar, yBar), (φ₁ xBar).toReal + yBar) =
      ((xBar, (φ₁ xBar).toReal), yBar) := by ext <;> simp
  rw [hpt, VariationalAnalysis.mem_frechetNormalCone_prod_iff, frechetNormalCone_univ_seminormed,
    mem_singleton_iff]
  have hinl : ((VariationalAnalysis.epigraphLinear ζ).comp
      ((sumCostEquiv X).symm : ((X × ℝ) × ℝ) →L[ℝ] ((X × ℝ) × ℝ))).comp (.inl ℝ (X × ℝ) ℝ) =
      VariationalAnalysis.epigraphLinear (ζ.comp (.inl ℝ X ℝ)) :=
    ContinuousLinearMap.ext fun p ↦ by simp [VariationalAnalysis.epigraphLinear_apply]
  have hinr : ((VariationalAnalysis.epigraphLinear ζ).comp
      ((sumCostEquiv X).symm : ((X × ℝ) × ℝ) →L[ℝ] ((X × ℝ) × ℝ))).comp (.inr ℝ (X × ℝ) ℝ) =
      ζ.comp (.inr ℝ X ℝ) - ContinuousLinearMap.id ℝ ℝ :=
    ContinuousLinearMap.ext fun v ↦ by simp [VariationalAnalysis.epigraphLinear_apply]
  rw [hinl, hinr, sub_eq_zero,
    ← mem_frechetSubdiff_iff_epigraphLinear_mem_frechetNormalCone_seminormed hbot htop]

private lemma mem_frechetSingularSubdiff_sumCost_iff {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {φ₁ : X → EReal} {xBar : X} (hbot : φ₁ xBar ≠ ⊥) (htop : φ₁ xBar ≠ ⊤)
    (yBar : ℝ) {ζ : (X × ℝ) →L[ℝ] ℝ} :
    ζ ∈ frechetSingularSubdiff (sumCost φ₁) (xBar, yBar) ↔
      ζ.comp (.inl ℝ X ℝ) ∈ frechetSingularSubdiff φ₁ xBar ∧ ζ.comp (.inr ℝ X ℝ) = 0 := by
  have hs_val := sumCost_eq_coe_of_finite hbot htop yBar
  have hs_bot : sumCost φ₁ (xBar, yBar) ≠ ⊥ := hs_val ▸ EReal.coe_ne_bot _
  have hs_top : sumCost φ₁ (xBar, yBar) ≠ ⊤ := hs_val ▸ EReal.coe_ne_top _
  have hs_tr : (sumCost φ₁ (xBar, yBar)).toReal = (φ₁ xBar).toReal + yBar := by
    rw [hs_val, EReal.toReal_coe]
  rw [mem_frechetSingularSubdiff_iff, mem_frechetSingularSubdiff_iff, hs_tr,
    epigraphSet_sumCost_eq_preimage,
    VariationalAnalysis.mem_frechetNormalCone_preimage_iff (sumCostEquiv X)]
  have hpt : sumCostEquiv X ((xBar, yBar), (φ₁ xBar).toReal + yBar) =
      ((xBar, (φ₁ xBar).toReal), yBar) := by ext <;> simp
  rw [hpt, VariationalAnalysis.mem_frechetNormalCone_prod_iff, frechetNormalCone_univ_seminormed,
    mem_singleton_iff]
  have hinl : ((ζ.comp (.fst ℝ (X × ℝ) ℝ)).comp
      ((sumCostEquiv X).symm : ((X × ℝ) × ℝ) →L[ℝ] ((X × ℝ) × ℝ))).comp (.inl ℝ (X × ℝ) ℝ) =
      (ζ.comp (.inl ℝ X ℝ)).comp (.fst ℝ X ℝ) :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  have hinr : ((ζ.comp (.fst ℝ (X × ℝ) ℝ)).comp
      ((sumCostEquiv X).symm : ((X × ℝ) × ℝ) →L[ℝ] ((X × ℝ) × ℝ))).comp (.inr ℝ (X × ℝ) ℝ) =
      ζ.comp (.inr ℝ X ℝ) :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  rw [hinl, hinr]
  exact ⟨fun ⟨_, _, h₁, h₂⟩ ↦ ⟨⟨hbot, htop, h₁⟩, h₂⟩,
    fun ⟨⟨_, _, h₁⟩, h₂⟩ ↦ ⟨hs_bot, hs_top, h₁, h₂⟩⟩

private lemma frechetSubdiff_add_coe_eq_of_isCalmOnAt_of_mqc2 {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] {φ₁ : X → EReal} {φ₂ : X → ℝ} {xBar : X}
    (hφ₂ : IsCalmOnAt φ₂ Set.univ xBar)
    (hA1 : SatisfiesMQC2 VariationalAnalysis.frechetSubdiff
      (VariationalAnalysis.epigraphSet (sumCost φ₁))
      (SetValuedMap.graph (fun x ↦ {φ₂ x}) ×ˢ (Set.univ : Set ℝ))
      ((xBar, φ₂ xBar), (φ₁ xBar).toReal + φ₂ xBar)) :
    VariationalAnalysis.frechetSubdiff (fun x ↦ φ₁ x + (φ₂ x : EReal)) xBar =
      VariationalAnalysis.frechetSubdiff φ₁ xBar +
        VariationalAnalysis.frechetSubdiff (fun x ↦ (φ₂ x : EReal)) xBar := by
  rcases eq_or_ne (φ₁ xBar) ⊥ with hbot | hbot
  · rw [VariationalAnalysis.frechetSubdiff_of_eq_bot hbot,
      VariationalAnalysis.frechetSubdiff_of_eq_bot (f := fun x ↦ φ₁ x + (φ₂ x : EReal))
        (by simp [hbot]), Set.empty_add]
  · have htop : φ₁ xBar ≠ ⊤ := fun ht ↦ by
      have hm := VariationalAnalysis.mem_epigraphSet_iff.1 (satisfiesMQC2_iff.1 hA1).1.1
      rw [sumCost_apply, ht, EReal.top_add_coe, top_le_iff] at hm
      exact EReal.coe_ne_top _ hm
    have hs_val := sumCost_eq_coe_of_finite hbot htop (φ₂ xBar)
    have hmu : (fun x ↦ φ₁ x + (φ₂ x : EReal)) = marginalFun (sumCost φ₁) (fun x ↦ {φ₂ x}) :=
      funext fun x ↦ (marginalFun_singleton (sumCost φ₁) φ₂ x).symm
    have hm_val : marginalFun (sumCost φ₁) (fun x ↦ {φ₂ x}) xBar =
        (((φ₁ xBar).toReal + φ₂ xBar : ℝ) : EReal) :=
      (marginalFun_singleton (sumCost φ₁) φ₂ xBar).trans hs_val
    have hs_tr : (sumCost φ₁ (xBar, φ₂ xBar)).toReal = (φ₁ xBar).toReal + φ₂ xBar := by
      rw [hs_val, EReal.toReal_coe]
    rw [hmu, frechetSubdiff_marginalFun_eq_iUnion_of_mqc2
      (hm_val ▸ EReal.coe_ne_bot _) (hm_val ▸ EReal.coe_ne_top _)
      (mem_solutionMap_singleton (sumCost φ₁) φ₂ xBar) (hs_tr.symm ▸ hA1)
      (isSemilocallyNearlyIsolatedCalmAt_singleton_of_isCalmOnAt_univ
        hφ₂).satisfiesMarginalLowerQualification]
    ext ξ; simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨ζ, hζ, hξ⟩
      obtain ⟨hζ₁, hζ₂⟩ := (mem_frechetSubdiff_sumCost_iff hbot htop (φ₂ xBar)).1 hζ
      rw [hζ₂, regularCoderivative_singleton_eq_frechetSubdiff_of_isCalmOnAt_univ hφ₂] at hξ
      obtain ⟨_, hu, w, hw, rfl⟩ := Set.mem_add.1 hξ
      exact Set.mem_add.2 ⟨ζ.comp (.inl ℝ X ℝ), hζ₁, w, by simpa using hw,
        by rw [mem_singleton_iff.1 hu]⟩
    · intro hξ
      obtain ⟨xStar, hxStar, zStar, hzStar, rfl⟩ := Set.mem_add.1 hξ
      let ζ₀ : (X × ℝ) →L[ℝ] ℝ := xStar.comp (.fst ℝ X ℝ) + (.snd ℝ X ℝ)
      have hζ₀ : ζ₀ ∈ VariationalAnalysis.frechetSubdiff (sumCost φ₁) (xBar, φ₂ xBar) :=
        (mem_frechetSubdiff_sumCost_iff hbot htop (φ₂ xBar)).2
          ⟨by simpa [ζ₀] using hxStar, by ext; simp [ζ₀]⟩
      refine ⟨ζ₀, hζ₀, ?_⟩
      have hinl : ζ₀.comp (.inl ℝ X ℝ) = xStar := by ext u; simp [ζ₀]
      have hinr : ζ₀.comp (.inr ℝ X ℝ) = ContinuousLinearMap.id ℝ ℝ := by ext; simp [ζ₀]
      rw [hinl, hinr, regularCoderivative_singleton_eq_frechetSubdiff_of_isCalmOnAt_univ hφ₂]
      exact Set.mem_add.2 ⟨xStar, rfl, zStar, by simpa using hzStar, rfl⟩

private lemma frechetSingularSubdiff_add_coe_eq_of_isCalmOnAt_of_mqc2 {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] {φ₁ : X → EReal} {φ₂ : X → ℝ} {xBar : X}
    (hφ₂ : IsCalmOnAt φ₂ Set.univ xBar)
    (hA1 : SatisfiesMQC2 VariationalAnalysis.frechetSubdiff
      (VariationalAnalysis.epigraphSet (sumCost φ₁))
      (SetValuedMap.graph (fun x ↦ {φ₂ x}) ×ˢ (Set.univ : Set ℝ))
      ((xBar, φ₂ xBar), (φ₁ xBar).toReal + φ₂ xBar)) :
    frechetSingularSubdiff (fun x ↦ φ₁ x + (φ₂ x : EReal)) xBar =
      frechetSingularSubdiff φ₁ xBar := by
  rcases eq_or_ne (φ₁ xBar) ⊥ with hbot | hbot
  · rw [frechetSingularSubdiff_of_eq_bot hbot,
      frechetSingularSubdiff_of_eq_bot (f := fun x ↦ φ₁ x + (φ₂ x : EReal)) (by simp [hbot])]
  · have htop : φ₁ xBar ≠ ⊤ := fun ht ↦ by
      have hm := VariationalAnalysis.mem_epigraphSet_iff.1 (satisfiesMQC2_iff.1 hA1).1.1
      rw [sumCost_apply, ht, EReal.top_add_coe, top_le_iff] at hm
      exact EReal.coe_ne_top _ hm
    have hs_val := sumCost_eq_coe_of_finite hbot htop (φ₂ xBar)
    have hmu : (fun x ↦ φ₁ x + (φ₂ x : EReal)) = marginalFun (sumCost φ₁) (fun x ↦ {φ₂ x}) :=
      funext fun x ↦ (marginalFun_singleton (sumCost φ₁) φ₂ x).symm
    have hm_val : marginalFun (sumCost φ₁) (fun x ↦ {φ₂ x}) xBar =
        (((φ₁ xBar).toReal + φ₂ xBar : ℝ) : EReal) :=
      (marginalFun_singleton (sumCost φ₁) φ₂ xBar).trans hs_val
    have hs_tr : (sumCost φ₁ (xBar, φ₂ xBar)).toReal = (φ₁ xBar).toReal + φ₂ xBar := by
      rw [hs_val, EReal.toReal_coe]
    have hcod0 : VariationalAnalysis.regularCoderivative (fun x ↦ {φ₂ x}) xBar (φ₂ xBar) 0 =
        {0} := by
      rw [regularCoderivative_singleton_eq_frechetSubdiff_of_isCalmOnAt_univ hφ₂ 0]
      simpa using frechetSubdiff_const_coe (E := X) 0 xBar
    rw [hmu, frechetSingularSubdiff_marginalFun_eq_iUnion_of_mqc2
      (hm_val ▸ EReal.coe_ne_bot _) (hm_val ▸ EReal.coe_ne_top _)
      (mem_solutionMap_singleton (sumCost φ₁) φ₂ xBar) (hs_tr.symm ▸ hA1)
      (isSemilocallyNearlyIsolatedCalmAt_singleton_of_isCalmOnAt_univ
        hφ₂).satisfiesMarginalLowerQualification]
    ext ξ; simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨ζ, hζ, hξ⟩
      obtain ⟨hζ₁, hζ₂⟩ := (mem_frechetSingularSubdiff_sumCost_iff hbot htop (φ₂ xBar)).1 hζ
      rw [hζ₂, hcod0] at hξ
      obtain ⟨_, hu, _, hw, rfl⟩ := Set.mem_add.1 hξ
      simpa [mem_singleton_iff.1 hu, mem_singleton_iff.1 hw] using hζ₁
    · intro hξ
      let ζ₀ : (X × ℝ) →L[ℝ] ℝ := ξ.comp (.fst ℝ X ℝ)
      have hζ₀ : ζ₀ ∈ frechetSingularSubdiff (sumCost φ₁) (xBar, φ₂ xBar) :=
        (mem_frechetSingularSubdiff_sumCost_iff hbot htop (φ₂ xBar)).2
          ⟨by simpa [ζ₀] using hξ, by ext; simp [ζ₀]⟩
      refine ⟨ζ₀, hζ₀, ?_⟩
      have hinl : ζ₀.comp (.inl ℝ X ℝ) = ξ := by ext u; simp [ζ₀]
      have hinr : ζ₀.comp (.inr ℝ X ℝ) = 0 := by ext; simp [ζ₀]
      rw [hinl, hinr, hcod0]
      exact Set.mem_add.2 ⟨ξ, rfl, 0, rfl, add_zero ξ⟩

section NormedSum

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Sum rule for regular subgradients** for real-valued calm $\varphi_2$ under $(Q_2)$. -/
theorem frechetSubdiff_add_coe_eq_of_isMapCalmAt_of_mqc2 {φ₁ : X → EReal} {φ₂ : X → ℝ}
    {xBar : X} (hφ₂ : VariationalAnalysis.IsMapCalmAt φ₂ xBar)
    (hA1 : SatisfiesMQC2 VariationalAnalysis.frechetSubdiff
      (VariationalAnalysis.epigraphSet (sumCost φ₁))
      (SetValuedMap.graph (fun x ↦ {φ₂ x}) ×ˢ (Set.univ : Set ℝ))
      ((xBar, φ₂ xBar), (φ₁ xBar).toReal + φ₂ xBar)) :
    VariationalAnalysis.frechetSubdiff (fun x ↦ φ₁ x + (φ₂ x : EReal)) xBar =
      VariationalAnalysis.frechetSubdiff φ₁ xBar +
        VariationalAnalysis.frechetSubdiff (fun x ↦ (φ₂ x : EReal)) xBar :=
  frechetSubdiff_add_coe_eq_of_isCalmOnAt_of_mqc2 (isCalmOnAt_univ_iff_isMapCalmAt.2 hφ₂) hA1

/-- **Sum rule for singular regular subgradients** for real-valued calm $\varphi_2$ under $(Q_2)$.
-/
theorem frechetSingularSubdiff_add_coe_eq_of_isMapCalmAt_of_mqc2 {φ₁ : X → EReal} {φ₂ : X → ℝ}
    {xBar : X} (hφ₂ : VariationalAnalysis.IsMapCalmAt φ₂ xBar)
    (hA1 : SatisfiesMQC2 VariationalAnalysis.frechetSubdiff
      (VariationalAnalysis.epigraphSet (sumCost φ₁))
      (SetValuedMap.graph (fun x ↦ {φ₂ x}) ×ˢ (Set.univ : Set ℝ))
      ((xBar, φ₂ xBar), (φ₁ xBar).toReal + φ₂ xBar)) :
    frechetSingularSubdiff (fun x ↦ φ₁ x + (φ₂ x : EReal)) xBar =
      frechetSingularSubdiff φ₁ xBar :=
  frechetSingularSubdiff_add_coe_eq_of_isCalmOnAt_of_mqc2
    (isCalmOnAt_univ_iff_isMapCalmAt.2 hφ₂) hA1

end NormedSum

section ERealSum

private lemma satisfiesMQC2_erealSum_toReal {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {φ₁ φ₂ : X → EReal} {xBar : X} (hφ₂ : IsERealCalmAt φ₂ xBar)
    (hA1 : SatisfiesMQC2 VariationalAnalysis.frechetSubdiff
      (VariationalAnalysis.epigraphSet (sumCost φ₁))
      (SetValuedMap.graph (fun x ↦ {y : ℝ | φ₂ x = (y : EReal)}) ×ˢ (Set.univ : Set ℝ))
      ((xBar, (φ₂ xBar).toReal), (φ₁ xBar).toReal + (φ₂ xBar).toReal)) :
    SatisfiesMQC2 VariationalAnalysis.frechetSubdiff
      (VariationalAnalysis.epigraphSet (sumCost φ₁))
      (SetValuedMap.graph (fun x ↦ {(φ₂ x).toReal}) ×ˢ (Set.univ : Set ℝ))
      ((xBar, (φ₂ xBar).toReal), (φ₁ xBar).toReal + (φ₂ xBar).toReal) := by
  refine (satisfiesMQC2_congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ Iff.rfl) ?_).1 hA1
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hφ₂.eventually_finite
  refine Metric.eventually_nhds_iff.2 ⟨r, hr, fun z hz ↦ ?_⟩
  have hzx : dist z.1.1 xBar < r := by
    rw [dist_eq_norm]
    exact (norm_fst_le (z.1 - _)).trans_lt
      ((norm_fst_le (z - _)).trans_lt (by simpa [dist_eq_norm] using hz))
  obtain ⟨hb, ht⟩ := hball hzx
  simp only [mem_prod, SetValuedMap.mem_graph_iff, Set.mem_ofPred_eq, mem_singleton_iff, mem_univ,
    and_true]
  exact ⟨fun h ↦ by rw [h, EReal.toReal_coe], fun h ↦ by rw [h, EReal.coe_toReal ht hb]⟩

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Extended-real sum rule for regular subgradients** under `IsERealCalmAt` and $(Q_2)$. -/
theorem frechetSubdiff_add_eq_of_isERealCalmAt_of_mqc2 {φ₁ φ₂ : X → EReal} {xBar : X}
    (hφ₂ : IsERealCalmAt φ₂ xBar)
    (hA1 : SatisfiesMQC2 VariationalAnalysis.frechetSubdiff
      (VariationalAnalysis.epigraphSet (sumCost φ₁))
      (SetValuedMap.graph (fun x ↦ {y : ℝ | φ₂ x = (y : EReal)}) ×ˢ (Set.univ : Set ℝ))
      ((xBar, (φ₂ xBar).toReal), (φ₁ xBar).toReal + (φ₂ xBar).toReal)) :
    VariationalAnalysis.frechetSubdiff (fun x ↦ φ₁ x + φ₂ x) xBar =
      VariationalAnalysis.frechetSubdiff φ₁ xBar +
        VariationalAnalysis.frechetSubdiff φ₂ xBar := by
  have hev_add : (fun x ↦ φ₁ x + φ₂ x) =ᶠ[𝓝 xBar]
      fun x ↦ φ₁ x + ((φ₂ x).toReal : EReal) :=
    hφ₂.eventually_finite.mono fun x hx ↦ congrArg (φ₁ x + ·) (EReal.coe_toReal hx.2 hx.1).symm
  have hev_φ₂ : (fun x ↦ ((φ₂ x).toReal : EReal)) =ᶠ[𝓝 xBar] φ₂ :=
    hφ₂.eventually_finite.mono fun _ hx ↦ EReal.coe_toReal hx.2 hx.1
  rw [frechetSubdiff_congr_of_eventuallyEq hev_add,
    frechetSubdiff_add_coe_eq_of_isCalmOnAt_of_mqc2 (isCalmOnAt_univ_toReal_of_isERealCalmAt hφ₂)
      (satisfiesMQC2_erealSum_toReal hφ₂ hA1),
    frechetSubdiff_congr_of_eventuallyEq hev_φ₂]

/-- **Extended-real sum rule for singular regular subgradients** under `IsERealCalmAt` and $(Q_2)$.
-/
theorem frechetSingularSubdiff_add_eq_of_isERealCalmAt_of_mqc2 {φ₁ φ₂ : X → EReal} {xBar : X}
    (hφ₂ : IsERealCalmAt φ₂ xBar)
    (hA1 : SatisfiesMQC2 VariationalAnalysis.frechetSubdiff
      (VariationalAnalysis.epigraphSet (sumCost φ₁))
      (SetValuedMap.graph (fun x ↦ {y : ℝ | φ₂ x = (y : EReal)}) ×ˢ (Set.univ : Set ℝ))
      ((xBar, (φ₂ xBar).toReal), (φ₁ xBar).toReal + (φ₂ xBar).toReal)) :
    frechetSingularSubdiff (fun x ↦ φ₁ x + φ₂ x) xBar = frechetSingularSubdiff φ₁ xBar := by
  have hev_add : (fun x ↦ φ₁ x + φ₂ x) =ᶠ[𝓝 xBar]
      fun x ↦ φ₁ x + ((φ₂ x).toReal : EReal) :=
    hφ₂.eventually_finite.mono fun x hx ↦ congrArg (φ₁ x + ·) (EReal.coe_toReal hx.2 hx.1).symm
  rw [frechetSingularSubdiff_congr_of_eventuallyEq hev_add]
  exact frechetSingularSubdiff_add_coe_eq_of_isCalmOnAt_of_mqc2
    (isCalmOnAt_univ_toReal_of_isERealCalmAt hφ₂) (satisfiesMQC2_erealSum_toReal hφ₂ hA1)

end ERealSum

end SumRules

/-! ### Section 2: Chain Rules (Theorem 5.4) -/

section ChainRules

/-- Canonical linear isometry equivalence $((X \times Y) \times \mathbb{R}) \simeq_{\ell_i}
(X \times (Y \times \mathbb{R}))$ under the $\ell_\infty$ product norm. -/
def prodAssocIsometry (X Y : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] :
    ((X × Y) × ℝ) ≃ₗᵢ[ℝ] (X × (Y × ℝ)) :=
  ⟨LinearEquiv.prodAssoc ℝ X Y ℝ, fun p ↦ by simp [Prod.norm_def, max_assoc]⟩

theorem prodAssocIsometry_def (X Y : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] :
    prodAssocIsometry X Y =
      ⟨LinearEquiv.prodAssoc ℝ X Y ℝ, fun p ↦ by simp [Prod.norm_def, max_assoc]⟩ := rfl

@[simp, grind =]
theorem prodAssocIsometry_apply {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (p : (X × Y) × ℝ) :
    prodAssocIsometry X Y p = (p.1.1, (p.1.2, p.2)) := rfl

@[simp, grind =]
theorem prodAssocIsometry_symm_apply {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (q : X × (Y × ℝ)) :
    (prodAssocIsometry X Y).symm q = ((q.1, q.2.1), q.2.2) := rfl

private def sndEpiEquiv (X Y : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] :
    ((X × Y) × ℝ) ≃L[ℝ] ((Y × ℝ) × X) where
  toFun p := ((p.1.2, p.2), p.1.1)
  invFun q := ((q.2, q.1.1), q.1.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
private lemma sndEpiEquiv_apply {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (p : (X × Y) × ℝ) :
    sndEpiEquiv X Y p = ((p.1.2, p.2), p.1.1) := rfl

private lemma epigraphSet_snd_eq_preimage {X Y : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (h : Y → EReal) :
    VariationalAnalysis.epigraphSet (fun p : X × Y ↦ h p.2) =
      sndEpiEquiv X Y ⁻¹' (VariationalAnalysis.epigraphSet h ×ˢ (Set.univ : Set X)) := by
  ext ⟨⟨x, y⟩, α⟩; simp [VariationalAnalysis.mem_epigraphSet_iff]

private lemma mem_frechetSubdiff_snd_iff {X Y : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] {h : Y → EReal}
    {xBar : X} {yBar : Y} (hbot : h yBar ≠ ⊥) (htop : h yBar ≠ ⊤) {ζ : (X × Y) →L[ℝ] ℝ} :
    ζ ∈ VariationalAnalysis.frechetSubdiff (fun p : X × Y ↦ h p.2) (xBar, yBar) ↔
      ζ.comp (.inl ℝ X Y) = 0 ∧
        ζ.comp (.inr ℝ X Y) ∈ VariationalAnalysis.frechetSubdiff h yBar := by
  rw [mem_frechetSubdiff_iff_epigraphLinear_mem_frechetNormalCone_seminormed (f := fun p : X × Y ↦
      h p.2) hbot htop, epigraphSet_snd_eq_preimage,
    VariationalAnalysis.mem_frechetNormalCone_preimage_iff (sndEpiEquiv X Y)]
  have hpt : sndEpiEquiv X Y ((xBar, yBar), (h yBar).toReal) = ((yBar, (h yBar).toReal), xBar) :=
    rfl
  rw [hpt, VariationalAnalysis.mem_frechetNormalCone_prod_iff, frechetNormalCone_univ_seminormed,
    mem_singleton_iff]
  have hinl : ((VariationalAnalysis.epigraphLinear ζ).comp
      ((sndEpiEquiv X Y).symm : ((Y × ℝ) × X) →L[ℝ] ((X × Y) × ℝ))).comp (.inl ℝ (Y × ℝ) X) =
      VariationalAnalysis.epigraphLinear (ζ.comp (.inr ℝ X Y)) :=
    ContinuousLinearMap.ext fun p ↦ by
      change VariationalAnalysis.epigraphLinear ζ ((0, p.1), p.2) = _
      simp [VariationalAnalysis.epigraphLinear_apply]
  have hinr : ((VariationalAnalysis.epigraphLinear ζ).comp
      ((sndEpiEquiv X Y).symm : ((Y × ℝ) × X) →L[ℝ] ((X × Y) × ℝ))).comp (.inr ℝ (Y × ℝ) X) =
      ζ.comp (.inl ℝ X Y) :=
    ContinuousLinearMap.ext fun u ↦ by
      change VariationalAnalysis.epigraphLinear ζ ((u, 0), 0) = _
      simp [VariationalAnalysis.epigraphLinear_apply]
  rw [hinl, hinr, and_comm,
    ← mem_frechetSubdiff_iff_epigraphLinear_mem_frechetNormalCone_seminormed hbot htop]

private lemma mem_frechetSingularSubdiff_snd_iff {X Y : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] {h : Y → EReal}
    {xBar : X} {yBar : Y} (hbot : h yBar ≠ ⊥) (htop : h yBar ≠ ⊤) {ζ : (X × Y) →L[ℝ] ℝ} :
    ζ ∈ frechetSingularSubdiff (fun p : X × Y ↦ h p.2) (xBar, yBar) ↔
      ζ.comp (.inl ℝ X Y) = 0 ∧ ζ.comp (.inr ℝ X Y) ∈ frechetSingularSubdiff h yBar := by
  rw [mem_frechetSingularSubdiff_iff, mem_frechetSingularSubdiff_iff, epigraphSet_snd_eq_preimage,
    VariationalAnalysis.mem_frechetNormalCone_preimage_iff (sndEpiEquiv X Y)]
  have hpt : sndEpiEquiv X Y ((xBar, yBar), (h yBar).toReal) = ((yBar, (h yBar).toReal), xBar) :=
    rfl
  rw [hpt, VariationalAnalysis.mem_frechetNormalCone_prod_iff, frechetNormalCone_univ_seminormed,
    mem_singleton_iff]
  have hinl : ((ζ.comp (.fst ℝ (X × Y) ℝ)).comp
      ((sndEpiEquiv X Y).symm : ((Y × ℝ) × X) →L[ℝ] ((X × Y) × ℝ))).comp (.inl ℝ (Y × ℝ) X) =
      (ζ.comp (.inr ℝ X Y)).comp (.fst ℝ Y ℝ) :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  have hinr : ((ζ.comp (.fst ℝ (X × Y) ℝ)).comp
      ((sndEpiEquiv X Y).symm : ((Y × ℝ) × X) →L[ℝ] ((X × Y) × ℝ))).comp (.inr ℝ (Y × ℝ) X) =
      ζ.comp (.inl ℝ X Y) :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  rw [hinl, hinr]
  exact ⟨fun ⟨_, _, h₁, h₂⟩ ↦ ⟨h₂, hbot, htop, h₁⟩, fun ⟨h₂, _, _, h₁⟩ ↦ ⟨hbot, htop, h₁, h₂⟩⟩

private lemma frechetSubdiff_comp_eq_biUnion_of_isCalmOnAt_of_mqc2 {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : X → Y} {h : Y → EReal} {xBar : X} (hg : IsCalmOnAt g Set.univ xBar)
    (hA1 : SatisfiesMQC2 VariationalAnalysis.frechetSubdiff
      (VariationalAnalysis.epigraphSet (fun p : X × Y ↦ h p.2))
      (SetValuedMap.graph (fun x ↦ {g x}) ×ˢ (Set.univ : Set ℝ))
      ((xBar, g xBar), (h (g xBar)).toReal)) :
    VariationalAnalysis.frechetSubdiff (h ∘ g) xBar =
      ⋃ yStar ∈ VariationalAnalysis.frechetSubdiff h (g xBar),
        VariationalAnalysis.regularCoderivative (fun x ↦ {g x}) xBar (g xBar) yStar := by
  rcases eq_or_ne (h (g xBar)) ⊥ with hbot | hbot
  · rw [VariationalAnalysis.frechetSubdiff_of_eq_bot hbot,
      VariationalAnalysis.frechetSubdiff_of_eq_bot (f := h ∘ g) hbot]; simp
  · have htop : h (g xBar) ≠ ⊤ := fun ht ↦ by
      have hm := VariationalAnalysis.mem_epigraphSet_iff.1 (satisfiesMQC2_iff.1 hA1).1.1
      rw [ht, top_le_iff] at hm; exact EReal.coe_ne_top _ hm
    have hmu : h ∘ g = marginalFun (fun p : X × Y ↦ h p.2) (fun x ↦ {g x}) :=
      funext fun x ↦ (marginalFun_singleton (fun p : X × Y ↦ h p.2) g x).symm
    have hm_eq := marginalFun_singleton (fun p : X × Y ↦ h p.2) g xBar
    rw [hmu, frechetSubdiff_marginalFun_eq_iUnion_of_mqc2 (hm_eq.symm ▸ hbot) (hm_eq.symm ▸ htop)
      (mem_solutionMap_singleton (fun p : X × Y ↦ h p.2) g xBar) hA1
      (isSemilocallyNearlyIsolatedCalmAt_singleton_of_isCalmOnAt_univ
        hg).satisfiesMarginalLowerQualification]
    ext ξ; simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨ζ, hζ, hξ⟩
      obtain ⟨hζ₁, hζ₂⟩ := (mem_frechetSubdiff_snd_iff hbot htop).1 hζ
      rw [hζ₁] at hξ
      obtain ⟨_, hu, zStar, hz, rfl⟩ := Set.mem_add.1 hξ
      exact ⟨ζ.comp (.inr ℝ X Y), hζ₂, by simpa [mem_singleton_iff.1 hu] using hz⟩
    · rintro ⟨yStar, hyStar, hξ⟩
      let ζ₀ : (X × Y) →L[ℝ] ℝ := yStar.comp (.snd ℝ X Y)
      have hζ₀ : ζ₀ ∈ VariationalAnalysis.frechetSubdiff (fun p : X × Y ↦ h p.2)
          (xBar, g xBar) :=
        (mem_frechetSubdiff_snd_iff hbot htop).2 ⟨by ext u; simp [ζ₀], by simpa [ζ₀] using hyStar⟩
      refine ⟨ζ₀, hζ₀, ?_⟩
      have hinl : ζ₀.comp (.inl ℝ X Y) = 0 := by ext u; simp [ζ₀]
      have hinr : ζ₀.comp (.inr ℝ X Y) = yStar := by ext v; simp [ζ₀]
      rw [hinl, hinr]
      exact Set.mem_add.2 ⟨0, rfl, ξ, hξ, zero_add ξ⟩

private lemma frechetSingularSubdiff_comp_eq_biUnion_of_isCalmOnAt_of_mqc2 {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : X → Y} {h : Y → EReal} {xBar : X} (hg : IsCalmOnAt g Set.univ xBar)
    (hA1 : SatisfiesMQC2 VariationalAnalysis.frechetSubdiff
      (VariationalAnalysis.epigraphSet (fun p : X × Y ↦ h p.2))
      (SetValuedMap.graph (fun x ↦ {g x}) ×ˢ (Set.univ : Set ℝ))
      ((xBar, g xBar), (h (g xBar)).toReal)) :
    frechetSingularSubdiff (h ∘ g) xBar =
      ⋃ yStar ∈ frechetSingularSubdiff h (g xBar),
        VariationalAnalysis.regularCoderivative (fun x ↦ {g x}) xBar (g xBar) yStar := by
  rcases eq_or_ne (h (g xBar)) ⊥ with hbot | hbot
  · rw [frechetSingularSubdiff_of_eq_bot hbot,
      frechetSingularSubdiff_of_eq_bot (f := h ∘ g) hbot]; simp
  · have htop : h (g xBar) ≠ ⊤ := fun ht ↦ by
      have hm := VariationalAnalysis.mem_epigraphSet_iff.1 (satisfiesMQC2_iff.1 hA1).1.1
      rw [ht, top_le_iff] at hm; exact EReal.coe_ne_top _ hm
    have hmu : h ∘ g = marginalFun (fun p : X × Y ↦ h p.2) (fun x ↦ {g x}) :=
      funext fun x ↦ (marginalFun_singleton (fun p : X × Y ↦ h p.2) g x).symm
    have hm_eq := marginalFun_singleton (fun p : X × Y ↦ h p.2) g xBar
    rw [hmu, frechetSingularSubdiff_marginalFun_eq_iUnion_of_mqc2 (hm_eq.symm ▸ hbot)
      (hm_eq.symm ▸ htop) (mem_solutionMap_singleton (fun p : X × Y ↦ h p.2) g xBar) hA1
      (isSemilocallyNearlyIsolatedCalmAt_singleton_of_isCalmOnAt_univ
        hg).satisfiesMarginalLowerQualification]
    ext ξ; simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨ζ, hζ, hξ⟩
      obtain ⟨hζ₁, hζ₂⟩ := (mem_frechetSingularSubdiff_snd_iff hbot htop).1 hζ
      rw [hζ₁] at hξ
      obtain ⟨_, hu, zStar, hz, rfl⟩ := Set.mem_add.1 hξ
      exact ⟨ζ.comp (.inr ℝ X Y), hζ₂, by simpa [mem_singleton_iff.1 hu] using hz⟩
    · rintro ⟨yStar, hyStar, hξ⟩
      let ζ₀ : (X × Y) →L[ℝ] ℝ := yStar.comp (.snd ℝ X Y)
      have hζ₀ : ζ₀ ∈ frechetSingularSubdiff (fun p : X × Y ↦ h p.2) (xBar, g xBar) :=
        (mem_frechetSingularSubdiff_snd_iff hbot htop).2
          ⟨by ext u; simp [ζ₀], by simpa [ζ₀] using hyStar⟩
      refine ⟨ζ₀, hζ₀, ?_⟩
      have hinl : ζ₀.comp (.inl ℝ X Y) = 0 := by ext u; simp [ζ₀]
      have hinr : ζ₀.comp (.inr ℝ X Y) = yStar := by ext v; simp [ζ₀]
      rw [hinl, hinr]
      exact Set.mem_add.2 ⟨0, rfl, ξ, hξ, zero_add ξ⟩

private lemma satisfiesMQC2_of_prod {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] {g : X → Y} {h : Y → EReal} {xBar : X}
    (hA1 : SatisfiesMQC2 VariationalAnalysis.frechetSubdiff
      ((Set.univ : Set X) ×ˢ VariationalAnalysis.epigraphSet h)
      ((prodAssocIsometry X Y).symm ⁻¹'
        (SetValuedMap.graph (fun x ↦ {g x}) ×ˢ (Set.univ : Set ℝ)))
      (xBar, (g xBar, (h (g xBar)).toReal))) :
    SatisfiesMQC2 VariationalAnalysis.frechetSubdiff
      (VariationalAnalysis.epigraphSet (fun p : X × Y ↦ h p.2))
      (SetValuedMap.graph (fun x ↦ {g x}) ×ˢ (Set.univ : Set ℝ))
      ((xBar, g xBar), (h (g xBar)).toReal) := by
  have hpre := satisfiesMQC2_preimage_linearIsometryEquiv (prodAssocIsometry X Y)
    (xBar := ((xBar, g xBar), (h (g xBar)).toReal)) hA1
  have hC : prodAssocIsometry X Y ⁻¹' ((Set.univ : Set X) ×ˢ VariationalAnalysis.epigraphSet h) =
      VariationalAnalysis.epigraphSet (fun p : X × Y ↦ h p.2) := by
    ext ⟨⟨x, y⟩, α⟩; simp [VariationalAnalysis.mem_epigraphSet_iff]
  have hD : prodAssocIsometry X Y ⁻¹' ((prodAssocIsometry X Y).symm ⁻¹'
      (SetValuedMap.graph (fun x ↦ {g x}) ×ˢ (Set.univ : Set ℝ))) =
      SetValuedMap.graph (fun x ↦ {g x}) ×ˢ (Set.univ : Set ℝ) := by ext p; simp
  rwa [hC, hD] at hpre

section NormedChain

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Chain rule for regular subgradients** under calmness of $g$ and $(Q_2)$. -/
theorem frechetSubdiff_comp_eq_biUnion_of_isMapCalmAt_of_mqc2 {g : X → Y} {h : Y → EReal}
    {xBar : X} (hg : VariationalAnalysis.IsMapCalmAt g xBar)
    (hA1 : SatisfiesMQC2 VariationalAnalysis.frechetSubdiff
      (VariationalAnalysis.epigraphSet (fun p : X × Y ↦ h p.2))
      (SetValuedMap.graph (fun x ↦ {g x}) ×ˢ (Set.univ : Set ℝ))
      ((xBar, g xBar), (h (g xBar)).toReal)) :
    VariationalAnalysis.frechetSubdiff (h ∘ g) xBar =
      ⋃ yStar ∈ VariationalAnalysis.frechetSubdiff h (g xBar),
        VariationalAnalysis.regularCoderivative (fun x ↦ {g x}) xBar (g xBar) yStar :=
  frechetSubdiff_comp_eq_biUnion_of_isCalmOnAt_of_mqc2 (isCalmOnAt_univ_iff_isMapCalmAt.2 hg) hA1

/-- **Chain rule for singular regular subgradients** under calmness of $g$ and $(Q_2)$. -/
theorem frechetSingularSubdiff_comp_eq_biUnion_of_isMapCalmAt_of_mqc2 {g : X → Y} {h : Y → EReal}
    {xBar : X} (hg : VariationalAnalysis.IsMapCalmAt g xBar)
    (hA1 : SatisfiesMQC2 VariationalAnalysis.frechetSubdiff
      (VariationalAnalysis.epigraphSet (fun p : X × Y ↦ h p.2))
      (SetValuedMap.graph (fun x ↦ {g x}) ×ˢ (Set.univ : Set ℝ))
      ((xBar, g xBar), (h (g xBar)).toReal)) :
    frechetSingularSubdiff (h ∘ g) xBar =
      ⋃ yStar ∈ frechetSingularSubdiff h (g xBar),
        VariationalAnalysis.regularCoderivative (fun x ↦ {g x}) xBar (g xBar) yStar :=
  frechetSingularSubdiff_comp_eq_biUnion_of_isCalmOnAt_of_mqc2
    (isCalmOnAt_univ_iff_isMapCalmAt.2 hg) hA1

/-- **Chain rule for regular subgradients (`X × (Y × ℝ)` qualification wrapper)**. -/
theorem frechetSubdiff_comp_eq_biUnion_of_isMapCalmAt_of_mqc2_prod {g : X → Y} {h : Y → EReal}
    {xBar : X} (hg : VariationalAnalysis.IsMapCalmAt g xBar)
    (hA1 : SatisfiesMQC2 VariationalAnalysis.frechetSubdiff
      ((Set.univ : Set X) ×ˢ VariationalAnalysis.epigraphSet h)
      ((prodAssocIsometry X Y).symm ⁻¹'
        (SetValuedMap.graph (fun x ↦ {g x}) ×ˢ (Set.univ : Set ℝ)))
      (xBar, (g xBar, (h (g xBar)).toReal))) :
    VariationalAnalysis.frechetSubdiff (h ∘ g) xBar =
      ⋃ yStar ∈ VariationalAnalysis.frechetSubdiff h (g xBar),
        VariationalAnalysis.regularCoderivative (fun x ↦ {g x}) xBar (g xBar) yStar :=
  frechetSubdiff_comp_eq_biUnion_of_isMapCalmAt_of_mqc2 hg (satisfiesMQC2_of_prod hA1)

/-- **Chain rule for singular regular subgradients (`X × (Y × ℝ)` qualification wrapper)**. -/
theorem frechetSingularSubdiff_comp_eq_biUnion_of_isMapCalmAt_of_mqc2_prod {g : X → Y}
    {h : Y → EReal} {xBar : X} (hg : VariationalAnalysis.IsMapCalmAt g xBar)
    (hA1 : SatisfiesMQC2 VariationalAnalysis.frechetSubdiff
      ((Set.univ : Set X) ×ˢ VariationalAnalysis.epigraphSet h)
      ((prodAssocIsometry X Y).symm ⁻¹'
        (SetValuedMap.graph (fun x ↦ {g x}) ×ˢ (Set.univ : Set ℝ)))
      (xBar, (g xBar, (h (g xBar)).toReal))) :
    frechetSingularSubdiff (h ∘ g) xBar =
      ⋃ yStar ∈ frechetSingularSubdiff h (g xBar),
        VariationalAnalysis.regularCoderivative (fun x ↦ {g x}) xBar (g xBar) yStar :=
  frechetSingularSubdiff_comp_eq_biUnion_of_isMapCalmAt_of_mqc2 hg (satisfiesMQC2_of_prod hA1)

end NormedChain

end ChainRules

/-! ### Section 3: Epigraph and Graph Normals (Lemma 5.5) -/

section EpigraphGraphNormals

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Regular normals to an epigraph at $(\bar{x}, f(\bar{x}))$ vanish in the vertical direction when
$\lambda = 0$ (giving the singular subdifferential) and rescale to $\widehat{\partial} f(\bar{x})$
when $\lambda > 0$. -/
theorem mem_frechetNormalCone_epigraphSet_iff_pos_and_mem_frechetSubdiff
    {f : X → EReal} {xBar : X} (hbot : f xBar ≠ ⊥) (htop : f xBar ≠ ⊤)
    {xStar : X →L[ℝ] ℝ} {lam : ℝ} :
    xStar.comp (.fst ℝ X ℝ) - lam • (.snd ℝ X ℝ) ∈
        VariationalAnalysis.frechetNormalCone (VariationalAnalysis.epigraphSet f)
          (xBar, (f xBar).toReal) ↔
      0 ≤ lam ∧
        ((lam = 0 → xStar ∈ frechetSingularSubdiff f xBar) ∧
          (0 < lam → (lam⁻¹ • xStar) ∈ VariationalAnalysis.frechetSubdiff f xBar)) := by
  have hnonneg : xStar.comp (.fst ℝ X ℝ) - lam • (.snd ℝ X ℝ) ∈
      VariationalAnalysis.frechetNormalCone (VariationalAnalysis.epigraphSet f)
        (xBar, (f xBar).toReal) → 0 ≤ lam := by
    intro hη
    obtain ⟨_, hball⟩ := VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos.1 hη
    by_contra! hlt
    have hlam_pos : 0 < -lam := neg_pos.2 hlt
    obtain ⟨δ, hδ, hc⟩ := hball ((-lam) / 2) (half_pos hlam_pos)
    have hp_epi : (xBar, (f xBar).toReal + δ / 2) ∈ VariationalAnalysis.epigraphSet f :=
      VariationalAnalysis.mem_epigraphSet_iff.2 <| (EReal.coe_toReal htop hbot).ge.trans <|
        EReal.coe_le_coe_iff.2 (by linarith)
    have hp_norm : ‖(xBar, (f xBar).toReal + δ / 2) - (xBar, (f xBar).toReal)‖ = δ / 2 := by
      rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero, add_sub_cancel_left,
        Real.norm_of_nonneg (half_pos hδ).le, max_eq_right (half_pos hδ).le]
    have hineq := hc _ hp_epi (by rw [hp_norm]; exact half_lt_self hδ)
    have heval : (xStar.comp (.fst ℝ X ℝ) - lam • (.snd ℝ X ℝ))
        ((xBar, (f xBar).toReal + δ / 2) - (xBar, (f xBar).toReal)) = (-lam) * (δ / 2) := by
      change xStar (xBar - xBar) - lam * ((f xBar).toReal + δ / 2 - (f xBar).toReal) = _
      rw [sub_self, map_zero, add_sub_cancel_left, zero_sub]; ring
    rw [heval, hp_norm] at hineq
    nlinarith [half_pos hδ]
  constructor
  · intro hη
    refine ⟨hnonneg hη, fun h0 ↦ ?_, fun hpos ↦ ?_⟩
    · subst h0; rw [zero_smul, sub_zero] at hη
      exact mem_frechetSingularSubdiff_iff.2 ⟨hbot, htop, hη⟩
    · have hcone : VariationalAnalysis.epigraphLinear (lam⁻¹ • xStar) ∈
          VariationalAnalysis.frechetNormalCone (VariationalAnalysis.epigraphSet f)
            (xBar, (f xBar).toReal) := by
        have hsmul : VariationalAnalysis.epigraphLinear (lam⁻¹ • xStar) =
            lam⁻¹ • (xStar.comp (.fst ℝ X ℝ) - lam • (.snd ℝ X ℝ)) :=
          ContinuousLinearMap.ext fun ⟨u, t⟩ ↦ by
            simp only [VariationalAnalysis.epigraphLinear_apply, smul_apply, sub_apply,
              ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
              ContinuousLinearMap.coe_snd', smul_eq_mul]
            field_simp [hpos.ne']
        exact hsmul ▸ VariationalAnalysis.smul_mem_frechetNormalCone (inv_pos.2 hpos).le hη
      exact (mem_frechetSubdiff_iff_epigraphLinear_mem_frechetNormalCone_seminormed hbot htop).2
        hcone
  · rintro ⟨hlam, h0, hpos⟩
    rcases eq_or_lt_of_le hlam with rfl | hlam_pos
    · rw [zero_smul, sub_zero]; exact (mem_frechetSingularSubdiff_iff.1 (h0 rfl)).2.2
    · have hcone := (mem_frechetSubdiff_iff_epigraphLinear_mem_frechetNormalCone_seminormed
        hbot htop).1 (hpos hlam_pos)
      have hsmul : xStar.comp (.fst ℝ X ℝ) - lam • (.snd ℝ X ℝ) =
          lam • VariationalAnalysis.epigraphLinear (lam⁻¹ • xStar) :=
        ContinuousLinearMap.ext fun ⟨u, t⟩ ↦ by
          simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
            smul_apply, ContinuousLinearMap.coe_snd', VariationalAnalysis.epigraphLinear_apply,
            smul_eq_mul]
          field_simp [hlam_pos.ne']
      exact hsmul ▸ VariationalAnalysis.smul_mem_frechetNormalCone hlam_pos.le hcone

/-- Regular normal cone to an epigraph at $(\bar{x}, \alpha) \in \mathrm{ep}\, f$ with
$\lambda \neq 0$: $(x^*, -\lambda) \in \widehat{N}((\bar{x}, \alpha); \mathrm{ep}\, f)$ if and
only if $\lambda > 0$, $\alpha = f(\bar{x})$, and $x^* \in \widehat{\partial}(\lambda f)(\bar{x})$.
-/
theorem mem_frechetNormalCone_epigraphSet_iff_of_ne_zero
    {f : X → EReal} {xBar : X} (hbot : f xBar ≠ ⊥) (htop : f xBar ≠ ⊤)
    {α : ℝ} (hα : (xBar, α) ∈ VariationalAnalysis.epigraphSet f)
    {xStar : X →L[ℝ] ℝ} {lam : ℝ} (hlam : lam ≠ 0) :
    xStar.comp (.fst ℝ X ℝ) - lam • (.snd ℝ X ℝ) ∈
        VariationalAnalysis.frechetNormalCone (VariationalAnalysis.epigraphSet f) (xBar, α) ↔
      0 < lam ∧ α = (f xBar).toReal ∧
        xStar ∈ VariationalAnalysis.frechetSubdiff (fun x ↦ (lam : EReal) * f x) xBar := by
  have hfx_le : (f xBar).toReal ≤ α := by
    have h := VariationalAnalysis.mem_epigraphSet_iff.1 hα
    rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff] at h
    exact h
  constructor
  · intro hη
    obtain ⟨_, hball⟩ := VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos.1 hη
    have hlam_pos : 0 < lam := by
      by_contra! hle
      have hneg : 0 < -lam := neg_pos.2 (lt_of_le_of_ne hle hlam)
      obtain ⟨δ, hδ, hc⟩ := hball ((-lam) / 2) (half_pos hneg)
      have hp_epi : (xBar, α + δ / 2) ∈ VariationalAnalysis.epigraphSet f :=
        VariationalAnalysis.mem_epigraphSet_iff.2 <|
          (VariationalAnalysis.mem_epigraphSet_iff.1 hα).trans <|
            EReal.coe_le_coe_iff.2 (by linarith)
      have hp_norm : ‖(xBar, α + δ / 2) - (xBar, α)‖ = δ / 2 := by
        rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero, add_sub_cancel_left,
          Real.norm_of_nonneg (half_pos hδ).le, max_eq_right (half_pos hδ).le]
      have hineq := hc _ hp_epi (by rw [hp_norm]; exact half_lt_self hδ)
      have heval : (xStar.comp (.fst ℝ X ℝ) - lam • (.snd ℝ X ℝ))
          ((xBar, α + δ / 2) - (xBar, α)) = (-lam) * (δ / 2) := by
        change xStar (xBar - xBar) - lam * (α + δ / 2 - α) = _
        rw [sub_self, map_zero, add_sub_cancel_left, zero_sub]; ring
      rw [heval, hp_norm] at hineq
      nlinarith [half_pos hδ]
    have hα_eq : α = (f xBar).toReal := by
      refine le_antisymm ?_ hfx_le
      by_contra! hgt
      obtain ⟨δ, hδ, hc⟩ := hball (lam / 2) (half_pos hlam_pos)
      let β : ℝ := min (δ / 2) (α - (f xBar).toReal)
      have hβ_pos : 0 < β := lt_min (half_pos hδ) (sub_pos.2 hgt)
      have hp_epi : (xBar, α - β) ∈ VariationalAnalysis.epigraphSet f := by
        rw [VariationalAnalysis.mem_epigraphSet_iff, ← EReal.coe_toReal htop hbot,
          EReal.coe_le_coe_iff]
        linarith [min_le_right (δ / 2) (α - (f xBar).toReal)]
      have hp_norm : ‖(xBar, α - β) - (xBar, α)‖ = β := by
        rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero, sub_sub_cancel_left,
          norm_neg, Real.norm_of_nonneg hβ_pos.le, max_eq_right hβ_pos.le]
      have hineq := hc _ hp_epi
        (by rw [hp_norm]; exact (min_le_left _ _).trans_lt (half_lt_self hδ))
      have heval : (xStar.comp (.fst ℝ X ℝ) - lam • (.snd ℝ X ℝ))
          ((xBar, α - β) - (xBar, α)) = lam * β := by
        change xStar (xBar - xBar) - lam * (α - β - α) = _
        rw [sub_self, map_zero, sub_sub_cancel_left, zero_sub]; ring
      rw [heval, hp_norm] at hineq
      nlinarith
    subst hα_eq
    have hres := (mem_frechetNormalCone_epigraphSet_iff_pos_and_mem_frechetSubdiff hbot htop).1 hη
    refine ⟨hlam_pos, rfl, ?_⟩
    rw [frechetSubdiff_smul_ereal_of_pos f xBar hlam_pos]
    exact Set.mem_smul_set.2 ⟨lam⁻¹ • xStar, hres.2.2 hlam_pos,
      by rw [smul_smul, mul_inv_cancel₀ hlam_pos.ne', one_smul]⟩
  · rintro ⟨hlam_pos, rfl, hx⟩
    rw [frechetSubdiff_smul_ereal_of_pos f xBar hlam_pos, Set.mem_smul_set_iff_inv_smul_mem₀
      hlam_pos.ne'] at hx
    exact (mem_frechetNormalCone_epigraphSet_iff_pos_and_mem_frechetSubdiff hbot htop).2
      ⟨hlam_pos.le, fun h0 ↦ absurd h0 hlam_pos.ne', fun _ ↦ hx⟩

/-- Unconditional implication for graph normals: if $x^* \in \widehat{\partial}(\lambda f)
(\bar{x})$ for real-valued $f : X \to \mathbb{R}$, then $(x^*, -\lambda) \in
\widehat{N}((\bar{x}, f(\bar{x})); \mathrm{gph}\, f)$. Holds for every real-valued function $f$
and every $\lambda \in \mathbb{R}$ without calmness or continuity of $f$. -/
theorem mem_frechetSubdiff_mul_imp_mem_frechetNormalCone_graph
    {f : X → ℝ} {xBar : X} {xStar : X →L[ℝ] ℝ} {lam : ℝ}
    (hx : xStar ∈ VariationalAnalysis.frechetSubdiff (fun x ↦ ((lam * f x : ℝ) : EReal)) xBar) :
    xStar.comp (.fst ℝ X ℝ) - lam • (.snd ℝ X ℝ) ∈
      VariationalAnalysis.frechetNormalCone (SetValuedMap.graph (fun x ↦ {f x}))
        (xBar, f xBar) := by
  rw [VariationalAnalysis.mem_frechetSubdiff_coe_iff] at hx
  rw [VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos]
  refine ⟨SetValuedMap.mem_graph_iff.2 rfl, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hx ε hε)
  refine ⟨δ, hδ, fun ⟨y, t⟩ hy hnorm ↦ ?_⟩
  rw [SetValuedMap.mem_graph_iff, mem_singleton_iff] at hy
  have hty : t = f y := hy
  subst hty
  have hy_ball : dist y xBar < δ := by
    rw [dist_eq_norm]; exact (norm_fst_le ((y, f y) - (xBar, f xBar))).trans_lt hnorm
  have h1 := hball hy_ball
  have hle : xStar (y - xBar) - lam * (f y - f xBar) ≤ ε * ‖y - xBar‖ := by linarith
  have hfst : ‖y - xBar‖ ≤ ‖(y, f y) - (xBar, f xBar)‖ :=
    norm_fst_le ((y, f y) - (xBar, f xBar))
  change xStar (y - xBar) - lam * (f y - f xBar) ≤ ε * ‖(y, f y) - (xBar, f xBar)‖
  exact hle.trans (mul_le_mul_of_nonneg_left hfst hε.le)

/-- Graph-normal characterization under `ContinuousAt f xBar` and $\lambda \neq 0$: when
$f : X \to \mathbb{R}$ is continuous at $\bar{x}$ and $\lambda \neq 0$,
$(x^*, -\lambda) \in \widehat{N}((\bar{x}, f(\bar{x})); \mathrm{gph}\, f) \iff
x^* \in \widehat{\partial}(\lambda f)(\bar{x})$. -/
theorem mem_frechetNormalCone_graph_iff_mem_frechetSubdiff_mul_of_continuousAt
    {f : X → ℝ} {xBar : X} (hf : ContinuousAt f xBar) {xStar : X →L[ℝ] ℝ} {lam : ℝ}
    (hlam : lam ≠ 0) :
    xStar.comp (.fst ℝ X ℝ) - lam • (.snd ℝ X ℝ) ∈
        VariationalAnalysis.frechetNormalCone (SetValuedMap.graph (fun x ↦ {f x}))
          (xBar, f xBar) ↔
      xStar ∈ VariationalAnalysis.frechetSubdiff (fun x ↦ ((lam * f x : ℝ) : EReal)) xBar := by
  refine ⟨fun hη ↦ ?_, mem_frechetSubdiff_mul_imp_mem_frechetNormalCone_graph⟩
  obtain ⟨_, hball⟩ := VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos.1 hη
  rw [VariationalAnalysis.mem_frechetSubdiff_coe_iff]; intro ε hε
  have habs_lam : 0 < |lam| := abs_pos.2 hlam
  let M : ℝ := 1 + 2 * ‖xStar‖ / |lam|
  have hM_ge : 1 ≤ M := by
    dsimp [M]
    linarith [div_nonneg (mul_nonneg zero_le_two (norm_nonneg xStar)) habs_lam.le]
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge
  let ε₀ : ℝ := min (|lam| / 2) (ε / M)
  have hε₀ : 0 < ε₀ := lt_min (half_pos habs_lam) (div_pos hε hM_pos)
  obtain ⟨δ, hδ, hcone⟩ := hball ε₀ hε₀
  obtain ⟨γ, hγ, hf_ball⟩ := Metric.continuousAt_iff.1 hf δ hδ
  refine Metric.eventually_nhds_iff.2 ⟨min δ γ, lt_min hδ hγ, fun x hx ↦ ?_⟩
  have hfx_δ : |f x - f xBar| < δ := by
    simpa [Real.dist_eq] using hf_ball (hx.trans_le (min_le_right _ _))
  have hx_δ : ‖x - xBar‖ < δ := by
    rw [← dist_eq_norm]; exact hx.trans_le (min_le_left _ _)
  have hprod_lt : ‖(x, f x) - (xBar, f xBar)‖ < δ := by
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
    exact max_lt hx_δ hfx_δ
  have hc := hcone (x, f x) (SetValuedMap.mem_graph_iff.2 rfl) hprod_lt
  change xStar (x - xBar) - lam * (f x - f xBar) ≤
      ε₀ * ‖(x, f x) - (xBar, f xBar)‖ at hc
  suffices hgoal : xStar (x - xBar) - lam * (f x - f xBar) ≤ ε * ‖x - xBar‖ by linarith
  by_cases hcalm_pt : |f x - f xBar| ≤ M * ‖x - xBar‖
  · have hprod_le : ‖(x, f x) - (xBar, f xBar)‖ ≤ M * ‖x - xBar‖ := by
      rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
      exact max_le (by nlinarith [norm_nonneg (x - xBar)]) hcalm_pt
    have hε₀_le : ε₀ ≤ ε / M := min_le_right _ _
    calc xStar (x - xBar) - lam * (f x - f xBar)
        ≤ ε₀ * ‖(x, f x) - (xBar, f xBar)‖ := hc
      _ ≤ (ε / M) * (M * ‖x - xBar‖) :=
          mul_le_mul hε₀_le hprod_le (norm_nonneg _) (div_pos hε hM_pos).le
      _ = ε * ‖x - xBar‖ := by field_simp [hM_pos.ne']
  · push Not at hcalm_pt
    have hfst_lt : ‖x - xBar‖ < |f x - f xBar| :=
      (le_mul_of_one_le_left (norm_nonneg _) hM_ge).trans_lt hcalm_pt
    have hprod_eq : ‖(x, f x) - (xBar, f xBar)‖ = |f x - f xBar| := by
      rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
      exact max_eq_right hfst_lt.le
    by_cases hsign : 0 ≤ lam * (f x - f xBar)
    · have hlam_ge : ‖xStar‖ * ‖x - xBar‖ ≤ lam * (f x - f xBar) := by
        have h1 : lam * (f x - f xBar) = |lam| * |f x - f xBar| := by
          rw [← abs_mul, abs_of_nonneg hsign]
        have h2 : 2 * ‖xStar‖ / |lam| ≤ M := by
          dsimp [M]; linarith
        have h3 : 2 * ‖xStar‖ * ‖x - xBar‖ ≤ |lam| * (M * ‖x - xBar‖) := by
          calc 2 * ‖xStar‖ * ‖x - xBar‖ = |lam| * ((2 * ‖xStar‖ / |lam|) * ‖x - xBar‖) := by
                field_simp [habs_lam.ne']
            _ ≤ |lam| * (M * ‖x - xBar‖) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) habs_lam.le
        have h4 : |lam| * (M * ‖x - xBar‖) ≤ |lam| * |f x - f xBar| :=
          mul_le_mul_of_nonneg_left hcalm_pt.le habs_lam.le
        linarith [mul_nonneg (norm_nonneg xStar) (norm_nonneg (x - xBar))]
      have hxStar_le : xStar (x - xBar) ≤ ‖xStar‖ * ‖x - xBar‖ :=
        (Real.le_norm_self _).trans (xStar.le_opNorm _)
      have hnonpos : xStar (x - xBar) - lam * (f x - f xBar) ≤ 0 := by linarith
      exact hnonpos.trans (mul_nonneg hε.le (norm_nonneg _))
    · push Not at hsign
      exfalso
      have hlam_eq : -lam * (f x - f xBar) = |lam| * |f x - f xBar| := by
        have hneg : 0 < -(lam * (f x - f xBar)) := neg_pos.2 hsign
        rw [neg_mul, ← abs_of_pos hneg, abs_neg, abs_mul]
      have hxStar_ge : -(‖xStar‖ * ‖x - xBar‖) ≤ xStar (x - xBar) := by
        have h1 : |xStar (x - xBar)| ≤ ‖xStar‖ * ‖x - xBar‖ := by
          simpa [Real.norm_eq_abs] using xStar.le_opNorm (x - xBar)
        linarith [neg_abs_le (xStar (x - xBar))]
      have hε₀_le : ε₀ ≤ |lam| / 2 := min_le_left _ _
      rw [hprod_eq] at hc
      have hcomb : (|lam| / 2) * |f x - f xBar| ≤ ‖xStar‖ * ‖x - xBar‖ := by
        have h1 : ε₀ * |f x - f xBar| ≤ (|lam| / 2) * |f x - f xBar| :=
          mul_le_mul_of_nonneg_right hε₀_le (abs_nonneg _)
        linarith
      have hcontra : |f x - f xBar| ≤ (2 * ‖xStar‖ / |lam|) * ‖x - xBar‖ := by
        have hmul : |lam| * |f x - f xBar| ≤ 2 * ‖xStar‖ * ‖x - xBar‖ := by linarith
        calc |f x - f xBar| = (|lam| * |f x - f xBar|) / |lam| := by field_simp [habs_lam.ne']
          _ ≤ (2 * ‖xStar‖ * ‖x - xBar‖) / |lam| :=
              div_le_div_of_nonneg_right hmul habs_lam.le
          _ = (2 * ‖xStar‖ / |lam|) * ‖x - xBar‖ := by ring
      have hM_le : (2 * ‖xStar‖ / |lam|) * ‖x - xBar‖ ≤ M * ‖x - xBar‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        dsimp [M]; linarith
      linarith

/-- Graph-normal characterization under `IsCalmOnAt` (seminormed spaces): when
$f : X \to \mathbb{R}$ is calm at $\bar{x}$, $(x^*, -\lambda) \in \widehat{N}((\bar{x},
f(\bar{x})); \mathrm{gph}\, f) \iff x^* \in \widehat{\partial}(\lambda f)(\bar{x})$ for every
$\lambda \in \mathbb{R}$. -/
theorem mem_frechetNormalCone_graph_iff_mem_frechetSubdiff_mul_of_isCalmOnAt
    {f : X → ℝ} {xBar : X} (hf : IsCalmOnAt f Set.univ xBar) {xStar : X →L[ℝ] ℝ} {lam : ℝ} :
    xStar.comp (.fst ℝ X ℝ) - lam • (.snd ℝ X ℝ) ∈
        VariationalAnalysis.frechetNormalCone (SetValuedMap.graph (fun x ↦ {f x}))
          (xBar, f xBar) ↔
      xStar ∈ VariationalAnalysis.frechetSubdiff (fun x ↦ ((lam * f x : ℝ) : EReal)) xBar := by
  refine ⟨fun hη ↦ ?_, mem_frechetSubdiff_mul_imp_mem_frechetNormalCone_graph⟩
  obtain ⟨_, hball⟩ := VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos.1 hη
  rcases isCalmOnAt_iff.1 hf with ⟨ℓ, _, _, hℓ, r, hr, hcalm⟩
  rw [VariationalAnalysis.mem_frechetSubdiff_coe_iff]; intro ε hε
  let M : ℝ := 1 + ℓ
  have hM : 0 < M := by linarith
  obtain ⟨δ, hδ, hcone⟩ := hball (ε / M) (div_pos hε hM)
  refine Metric.eventually_nhds_iff.2 ⟨min r (δ / M), lt_min hr (div_pos hδ hM), fun x hx ↦ ?_⟩
  have hxr : dist x xBar < r := hx.trans_le (min_le_left _ _)
  have hxδ : ‖x - xBar‖ < δ / M := by
    rw [← dist_eq_norm]; exact hx.trans_le (min_le_right _ _)
  have hfx_le : |f x - f xBar| ≤ ℓ * ‖x - xBar‖ := by
    simpa [Real.norm_eq_abs] using hcalm x ⟨hxr, trivial⟩
  have hprod_le : ‖(x, f x) - (xBar, f xBar)‖ ≤ M * ‖x - xBar‖ := by
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
    exact max_le (by dsimp [M]; nlinarith [norm_nonneg (x - xBar)])
      (hfx_le.trans (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg _)))
  have hprod_lt : ‖(x, f x) - (xBar, f xBar)‖ < δ :=
    hprod_le.trans_lt ((mul_lt_mul_of_pos_left hxδ hM).trans_eq (mul_div_cancel₀ δ hM.ne'))
  have hc := hcone (x, f x) (SetValuedMap.mem_graph_iff.2 rfl) hprod_lt
  change xStar (x - xBar) - lam * (f x - f xBar) ≤ (ε / M) * ‖(x, f x) - (xBar, f xBar)‖ at hc
  have hrhs : (ε / M) * ‖(x, f x) - (xBar, f xBar)‖ ≤ ε * ‖x - xBar‖ := calc
    (ε / M) * ‖(x, f x) - (xBar, f xBar)‖ ≤ (ε / M) * (M * ‖x - xBar‖) :=
      mul_le_mul_of_nonneg_left hprod_le (div_pos hε hM).le
    _ = ε * ‖x - xBar‖ := by field_simp [hM.ne']
  linarith

/-- Regular normal cone to the graph of a map coincides with the regular coderivative. -/
theorem mem_frechetNormalCone_graph_iff_mem_regularCoderivative
    {f : X → ℝ} {xBar : X} {xStar : X →L[ℝ] ℝ} {lam : ℝ} :
    xStar.comp (.fst ℝ X ℝ) - lam • (.snd ℝ X ℝ) ∈
        VariationalAnalysis.frechetNormalCone (SetValuedMap.graph (fun x ↦ {f x}))
          (xBar, f xBar) ↔
      xStar ∈ VariationalAnalysis.regularCoderivative (fun x ↦ {f x}) xBar (f xBar)
        (lam • ContinuousLinearMap.id ℝ ℝ) := by
  rw [VariationalAnalysis.mem_regularCoderivative_iff]
  have hsmul : (lam • ContinuousLinearMap.id ℝ ℝ).comp (.snd ℝ X ℝ) = lam • (.snd ℝ X ℝ) := by
    ext p <;> simp
  rw [hsmul]

/-- Discontinuous lower semicontinuous witness $f(0) = 0$ and $f(x) = 1$ for $x \neq 0$. -/
noncomputable def graphNormalLscWitness (x : ℝ) : ℝ :=
  if x = 0 then 0 else 1

theorem graphNormalLscWitness_def (x : ℝ) :
    graphNormalLscWitness x = if x = 0 then 0 else 1 := rfl

/-- Continuous non-calm witness $f(x) = \sqrt{|x|}$ at $x = 0$. -/
noncomputable def graphNormalContinuousWitness (x : ℝ) : ℝ :=
  Real.sqrt |x|

theorem graphNormalContinuousWitness_def (x : ℝ) :
    graphNormalContinuousWitness x = Real.sqrt |x| := rfl

private lemma mem_frechetNormalCone_graph_graphNormalLscWitness :
    (0 : ℝ →L[ℝ] ℝ).comp (.fst ℝ ℝ ℝ) - (-1 : ℝ) • (.snd ℝ ℝ ℝ) ∈
      VariationalAnalysis.frechetNormalCone
        (SetValuedMap.graph (fun x ↦ {graphNormalLscWitness x}))
        (0, graphNormalLscWitness 0) := by
  rw [VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos]
  refine ⟨SetValuedMap.mem_graph_iff.2 rfl, fun ε hε ↦ ⟨1 / 2, by norm_num, ?_⟩⟩
  rintro ⟨x, y⟩ hy hnorm
  rw [SetValuedMap.mem_graph_iff, mem_singleton_iff] at hy
  have hyx : y = graphNormalLscWitness x := hy
  subst hyx
  by_cases hx0 : x = 0
  · simp [graphNormalLscWitness, hx0]
  · exfalso
    have h1 : (1 : ℝ) ≤
        ‖(x, graphNormalLscWitness x) - (0, graphNormalLscWitness 0)‖ := by
      rw [Prod.norm_def, Prod.snd_sub]
      refine le_max_of_le_right ?_
      simp [graphNormalLscWitness, hx0]
    linarith

/-- Without continuity of $f$ at $\bar{x}$, the forward implication $(x^*, -\lambda) \in
\widehat{N}((\bar{x}, f(\bar{x})); \mathrm{gph}\, f) \implies x^* \in
\widehat{\partial}(\lambda f)(\bar{x})$ fails for the lower semicontinuous function
`graphNormalLscWitness` at $\bar{x} = 0$, $\lambda = -1 \neq 0$, $x^* = 0$. -/
theorem not_iff_frechetNormalCone_graph_without_continuousAt :
    ¬ ((0 : ℝ →L[ℝ] ℝ).comp (.fst ℝ ℝ ℝ) - (-1 : ℝ) • (.snd ℝ ℝ ℝ) ∈
        VariationalAnalysis.frechetNormalCone
          (SetValuedMap.graph (fun x ↦ {graphNormalLscWitness x}))
          (0, graphNormalLscWitness 0) ↔
      (0 : ℝ →L[ℝ] ℝ) ∈ VariationalAnalysis.frechetSubdiff
        (fun x ↦ (((-1 : ℝ) * graphNormalLscWitness x : ℝ) : EReal)) 0) := by
  intro hiff
  have h0 := hiff.1 mem_frechetNormalCone_graph_graphNormalLscWitness
  rw [VariationalAnalysis.mem_frechetSubdiff_coe_iff] at h0
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 (h0 1 zero_lt_one)
  let x₀ : ℝ := min (δ / 2) (1 / 2)
  have hx₀_pos : 0 < x₀ := lt_min (half_pos hδ) (by norm_num)
  have hx₀_dist : dist x₀ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx₀_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hx₀_le : x₀ ≤ 1 / 2 := min_le_right _ _
  have hineq := hb hx₀_dist
  simp only [graphNormalLscWitness, hx₀_pos.ne', ↓reduceIte, mul_one, mul_zero,
    zero_apply, sub_zero, Real.norm_eq_abs, abs_of_pos hx₀_pos] at hineq
  linarith

/-- Sharpness of $\lambda \neq 0$ under continuity: at $\lambda = 0$, even for continuous
$f(x) = \sqrt{|x|}$, $(1, 0) \in \widehat{N}((0, 0); \mathrm{gph}\, f)$ holds while
$1 \notin \widehat{\partial}(0 \cdot f)(0) = \{0\}$. -/
theorem not_iff_frechetNormalCone_graph_at_zero_of_continuousAt :
    ContinuousAt graphNormalContinuousWitness 0 ∧
    ¬ ((ContinuousLinearMap.id ℝ ℝ).comp (.fst ℝ ℝ ℝ) - (0 : ℝ) • (.snd ℝ ℝ ℝ) ∈
        VariationalAnalysis.frechetNormalCone
          (SetValuedMap.graph (fun x ↦ {graphNormalContinuousWitness x}))
          (0, graphNormalContinuousWitness 0) ↔
      ContinuousLinearMap.id ℝ ℝ ∈ VariationalAnalysis.frechetSubdiff
        (fun x ↦ (((0 : ℝ) * graphNormalContinuousWitness x : ℝ) : EReal)) 0) := by
  refine ⟨(Real.continuous_sqrt.comp continuous_abs).continuousAt, fun hiff ↦ ?_⟩
  have hmem : (ContinuousLinearMap.id ℝ ℝ).comp (.fst ℝ ℝ ℝ) - (0 : ℝ) • (.snd ℝ ℝ ℝ) ∈
      VariationalAnalysis.frechetNormalCone
        (SetValuedMap.graph (fun x ↦ {graphNormalContinuousWitness x}))
        (0, graphNormalContinuousWitness 0) := by
    rw [VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos]
    refine ⟨SetValuedMap.mem_graph_iff.2 rfl, fun ε hε ↦ ⟨min (ε ^ 2) 1,
      lt_min (sq_pos_of_pos hε) zero_lt_one, fun ⟨x, y⟩ hy hnorm ↦ ?_⟩⟩
    rw [SetValuedMap.mem_graph_iff, mem_singleton_iff] at hy
    have hyx : y = graphNormalContinuousWitness x := hy
    subst hyx
    have hx_le : |x| ≤ ‖(x, graphNormalContinuousWitness x) -
        (0, graphNormalContinuousWitness 0)‖ := by
      have hfst := norm_fst_le
        ((x, graphNormalContinuousWitness x) - (0, graphNormalContinuousWitness 0))
      simp only [Prod.fst_sub, sub_zero, Real.norm_eq_abs] at hfst
      exact hfst
    have hx_lt : |x| < ε ^ 2 := hx_le.trans_lt (hnorm.trans_le (min_le_left _ _))
    have hsqrt_le : Real.sqrt |x| ≤ ε := by
      have hsq : Real.sqrt |x| < Real.sqrt (ε ^ 2) := Real.sqrt_lt_sqrt (abs_nonneg x) hx_lt
      rw [Real.sqrt_sq hε.le] at hsq
      exact hsq.le
    have hsqrt_prod : Real.sqrt |x| ≤ ‖(x, graphNormalContinuousWitness x) -
        (0, graphNormalContinuousWitness 0)‖ := by
      have hsnd := norm_snd_le
        ((x, graphNormalContinuousWitness x) - (0, graphNormalContinuousWitness 0))
      dsimp only [graphNormalContinuousWitness] at hsnd ⊢
      simp only [Prod.snd_sub, abs_zero, Real.sqrt_zero, sub_zero,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hsnd
      rwa [abs_zero, Real.sqrt_zero]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_id', id_eq, zero_smul, sub_zero, Prod.fst_sub]
    calc x ≤ |x| := le_abs_self x
      _ = Real.sqrt |x| * Real.sqrt |x| := (Real.mul_self_sqrt (abs_nonneg x)).symm
      _ ≤ ε * ‖(x, graphNormalContinuousWitness x) -
            (0, graphNormalContinuousWitness 0)‖ :=
          mul_le_mul hsqrt_le hsqrt_prod (Real.sqrt_nonneg _) hε.le
  have h0 := hiff.1 hmem
  have hconst : (fun x : ℝ ↦ (((0 : ℝ) * graphNormalContinuousWitness x : ℝ) : EReal)) =
      fun _ ↦ ((0 : ℝ) : EReal) := funext fun _ ↦ by simp
  rw [hconst, frechetSubdiff_const_coe, mem_singleton_iff] at h0
  have h1 := DFunLike.congr_fun h0 1
  simp at h1

end EpigraphGraphNormals

section NormedGraphNormals

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Graph-normal characterization under `IsMapCalmAt` (normed spaces): when
$f : X \to \mathbb{R}$ is calm at $\bar{x}$, $(x^*, -\lambda) \in \widehat{N}((\bar{x},
f(\bar{x})); \mathrm{gph}\, f) \iff x^* \in \widehat{\partial}(\lambda f)(\bar{x})$ for every
$\lambda \in \mathbb{R}$. -/
theorem mem_frechetNormalCone_graph_iff_mem_frechetSubdiff_mul_of_isMapCalmAt
    {f : X → ℝ} {xBar : X} (hf : VariationalAnalysis.IsMapCalmAt f xBar)
    {xStar : X →L[ℝ] ℝ} {lam : ℝ} :
    xStar.comp (.fst ℝ X ℝ) - lam • (.snd ℝ X ℝ) ∈
        VariationalAnalysis.frechetNormalCone (SetValuedMap.graph (fun x ↦ {f x}))
          (xBar, f xBar) ↔
      xStar ∈ VariationalAnalysis.frechetSubdiff (fun x ↦ ((lam * f x : ℝ) : EReal)) xBar :=
  mem_frechetNormalCone_graph_iff_mem_frechetSubdiff_mul_of_isCalmOnAt
    (isCalmOnAt_univ_iff_isMapCalmAt.2 hf)

end NormedGraphNormals

/-! ### Section 4: Chain Rules for Real-Valued Inner Maps (Corollary 5.6) -/

section RealChainRules

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Exact regular subdifferential of $h \circ g$ when $g : X \to \mathbb{R}$ is calm at $\bar{x}$
and $(Q_2)$ holds for $\widehat{\partial}$, separating $\lambda = 0$ to $\{0\}$ (avoiding
$0 \cdot \emptyset = \emptyset$). -/
theorem frechetSubdiff_comp_real_eq {g : X → ℝ} {h : ℝ → EReal} {xBar : X}
    (hg : VariationalAnalysis.IsMapCalmAt g xBar)
    (hA1 : SatisfiesMQC2 VariationalAnalysis.frechetSubdiff
      (VariationalAnalysis.epigraphSet (fun p : X × ℝ ↦ h p.2))
      (SetValuedMap.graph (fun x ↦ {g x}) ×ˢ (Set.univ : Set ℝ))
      ((xBar, g xBar), (h (g xBar)).toReal)) :
    VariationalAnalysis.frechetSubdiff (h ∘ g) xBar =
      ⋃ (yStar ∈ VariationalAnalysis.frechetSubdiff h (g xBar)),
        let lam : ℝ := yStar 1
        if 0 < lam then lam • VariationalAnalysis.frechetSubdiff (fun x ↦ (g x : EReal)) xBar
        else if lam < 0 then lam • upperFrechetSubdiff (fun x ↦ (g x : EReal)) xBar
        else {0} := by
  rw [frechetSubdiff_comp_eq_biUnion_of_isMapCalmAt_of_mqc2 hg hA1]
  refine iUnion₂_congr fun yStar _ ↦ ?_
  dsimp only
  have hrc : VariationalAnalysis.regularCoderivative (fun x ↦ {g x}) xBar (g xBar) yStar =
      VariationalAnalysis.frechetSubdiff (fun x ↦ ((yStar 1 * g x : ℝ) : EReal)) xBar := by
    rw [regularCoderivative_singleton_eq_frechetSubdiff_of_isCalmOnAt_univ
      (isCalmOnAt_univ_iff_isMapCalmAt.2 hg) yStar]
    congr 1; funext x; rw [clm_real_apply]; ring_nf
  rw [hrc]
  rcases lt_trichotomy (yStar 1) 0 with hneg | hzero | hpos <;> split_ifs <;>
    first
    | linarith
    | exact frechetSubdiff_smul_coe_of_neg g xBar hneg
    | exact frechetSubdiff_smul_coe_of_pos g xBar hpos
    | (rw [hzero]; simpa only [zero_mul] using frechetSubdiff_const_coe 0 xBar)

/-- Exact singular regular subdifferential of $h \circ g$ when $g : X \to \mathbb{R}$ is calm
at $\bar{x}$ and $(Q_2)$ holds for $\widehat{\partial}$, separating $\lambda = 0$ to $\{0\}$. -/
theorem frechetSingularSubdiff_comp_real_eq {g : X → ℝ} {h : ℝ → EReal} {xBar : X}
    (hg : VariationalAnalysis.IsMapCalmAt g xBar)
    (hA1 : SatisfiesMQC2 VariationalAnalysis.frechetSubdiff
      (VariationalAnalysis.epigraphSet (fun p : X × ℝ ↦ h p.2))
      (SetValuedMap.graph (fun x ↦ {g x}) ×ˢ (Set.univ : Set ℝ))
      ((xBar, g xBar), (h (g xBar)).toReal)) :
    frechetSingularSubdiff (h ∘ g) xBar =
      ⋃ (yStar ∈ frechetSingularSubdiff h (g xBar)),
        let lam : ℝ := yStar 1
        if 0 < lam then lam • VariationalAnalysis.frechetSubdiff (fun x ↦ (g x : EReal)) xBar
        else if lam < 0 then lam • upperFrechetSubdiff (fun x ↦ (g x : EReal)) xBar
        else {0} := by
  rw [frechetSingularSubdiff_comp_eq_biUnion_of_isMapCalmAt_of_mqc2 hg hA1]
  refine iUnion₂_congr fun yStar _ ↦ ?_
  dsimp only
  have hrc : VariationalAnalysis.regularCoderivative (fun x ↦ {g x}) xBar (g xBar) yStar =
      VariationalAnalysis.frechetSubdiff (fun x ↦ ((yStar 1 * g x : ℝ) : EReal)) xBar := by
    rw [regularCoderivative_singleton_eq_frechetSubdiff_of_isCalmOnAt_univ
      (isCalmOnAt_univ_iff_isMapCalmAt.2 hg) yStar]
    congr 1; funext x; rw [clm_real_apply]; ring_nf
  rw [hrc]
  rcases lt_trichotomy (yStar 1) 0 with hneg | hzero | hpos <;> split_ifs <;>
    first
    | linarith
    | exact frechetSubdiff_smul_coe_of_neg g xBar hneg
    | exact frechetSubdiff_smul_coe_of_pos g xBar hpos
    | (rw [hzero]; simpa only [zero_mul] using frechetSubdiff_const_coe 0 xBar)

/-- Regular subdifferential chain rule for real-valued $g$ under nonemptiness of
$\widehat{\partial} g(\bar{x})$: when $\widehat{\partial} g(\bar{x})$ is nonempty, the
$\lambda \ge 0$ branch simplifies to $\lambda \widehat{\partial} g(\bar{x})$. -/
theorem frechetSubdiff_comp_real_eq_of_nonempty {g : X → ℝ} {h : ℝ → EReal} {xBar : X}
    (hg : VariationalAnalysis.IsMapCalmAt g xBar)
    (hg_ne : (VariationalAnalysis.frechetSubdiff (fun x ↦ (g x : EReal)) xBar).Nonempty)
    (hA1 : SatisfiesMQC2 VariationalAnalysis.frechetSubdiff
      (VariationalAnalysis.epigraphSet (fun p : X × ℝ ↦ h p.2))
      (SetValuedMap.graph (fun x ↦ {g x}) ×ˢ (Set.univ : Set ℝ))
      ((xBar, g xBar), (h (g xBar)).toReal)) :
    VariationalAnalysis.frechetSubdiff (h ∘ g) xBar =
      ⋃ (yStar ∈ VariationalAnalysis.frechetSubdiff h (g xBar)),
        let lam : ℝ := yStar 1
        if 0 ≤ lam then lam • VariationalAnalysis.frechetSubdiff (fun x ↦ (g x : EReal)) xBar
        else lam • upperFrechetSubdiff (fun x ↦ (g x : EReal)) xBar := by
  rw [frechetSubdiff_comp_real_eq hg hA1]
  refine iUnion₂_congr fun yStar _ ↦ ?_
  dsimp only
  rcases lt_trichotomy (yStar 1) 0 with hneg | hzero | hpos <;> split_ifs <;>
    first
    | rfl
    | linarith
    | (rw [hzero, zero_smul_set_of_nonempty hg_ne])

/-- Singular regular subdifferential chain rule for real-valued $g$ under nonemptiness of
$\widehat{\partial} g(\bar{x})$. -/
theorem frechetSingularSubdiff_comp_real_eq_of_nonempty {g : X → ℝ} {h : ℝ → EReal} {xBar : X}
    (hg : VariationalAnalysis.IsMapCalmAt g xBar)
    (hg_ne : (VariationalAnalysis.frechetSubdiff (fun x ↦ (g x : EReal)) xBar).Nonempty)
    (hA1 : SatisfiesMQC2 VariationalAnalysis.frechetSubdiff
      (VariationalAnalysis.epigraphSet (fun p : X × ℝ ↦ h p.2))
      (SetValuedMap.graph (fun x ↦ {g x}) ×ˢ (Set.univ : Set ℝ))
      ((xBar, g xBar), (h (g xBar)).toReal)) :
    frechetSingularSubdiff (h ∘ g) xBar =
      ⋃ (yStar ∈ frechetSingularSubdiff h (g xBar)),
        let lam : ℝ := yStar 1
        if 0 ≤ lam then lam • VariationalAnalysis.frechetSubdiff (fun x ↦ (g x : EReal)) xBar
        else lam • upperFrechetSubdiff (fun x ↦ (g x : EReal)) xBar := by
  rw [frechetSingularSubdiff_comp_real_eq hg hA1]
  refine iUnion₂_congr fun yStar _ ↦ ?_
  dsimp only
  rcases lt_trichotomy (yStar 1) 0 with hneg | hzero | hpos <;> split_ifs <;>
    first
    | rfl
    | linarith
    | (rw [hzero, zero_smul_set_of_nonempty hg_ne])

/-- Witness inner map $g(x) = -|x|$ with $\widehat{\partial} g(0) = \emptyset$. -/
def scalarChainEmptySubdiffG (x : ℝ) : ℝ := -|x|

theorem scalarChainEmptySubdiffG_def (x : ℝ) :
    scalarChainEmptySubdiffG x = -|x| := rfl

/-- Witness outer function $h \equiv 0$. -/
def scalarChainEmptySubdiffH (_ : ℝ) : EReal := (0 : ℝ)

theorem scalarChainEmptySubdiffH_def (y : ℝ) :
    scalarChainEmptySubdiffH y = (0 : ℝ) := rfl

/-- For $g(x) = -|x|$ and $h \equiv 0$ at $\bar{x} = 0$, $g$ is Lipschitz (hence calm), $h$ is
smooth (so $(Q_2)$ holds), $\widehat{\partial}(h \circ g)(0) = \{0\}$, while
$\widehat{\partial} g(0) = \emptyset$, so writing $\lambda \widehat{\partial} g(\bar{x})$ for
all $\lambda \ge 0$ yields $0 \cdot \emptyset = \emptyset \neq \{0\}$. -/
theorem not_eq_chain_cor_unamended_when_frechetSubdiff_empty :
    VariationalAnalysis.IsMapCalmAt scalarChainEmptySubdiffG 0 ∧
    SatisfiesMQC2 VariationalAnalysis.frechetSubdiff
      (VariationalAnalysis.epigraphSet (fun p : ℝ × ℝ ↦ scalarChainEmptySubdiffH p.2))
      (SetValuedMap.graph (fun x ↦ {scalarChainEmptySubdiffG x}) ×ˢ (Set.univ : Set ℝ))
      ((0, scalarChainEmptySubdiffG 0),
        (scalarChainEmptySubdiffH (scalarChainEmptySubdiffG 0)).toReal) ∧
    VariationalAnalysis.frechetSubdiff (scalarChainEmptySubdiffH ∘ scalarChainEmptySubdiffG) 0 ≠
      ⋃ (yStar ∈ VariationalAnalysis.frechetSubdiff
          scalarChainEmptySubdiffH (scalarChainEmptySubdiffG 0)),
        let lam : ℝ := yStar 1
        if 0 ≤ lam then
          lam • VariationalAnalysis.frechetSubdiff (fun x ↦ (scalarChainEmptySubdiffG x : EReal)) 0
        else lam • upperFrechetSubdiff (fun x ↦ (scalarChainEmptySubdiffG x : EReal)) 0 := by
  have hg_calm : VariationalAnalysis.IsMapCalmAt scalarChainEmptySubdiffG 0 := by
    refine isCalmOnAt_univ_iff_isMapCalmAt.1 ⟨1, zero_le_one, trivial, zero_le_one, 1, zero_lt_one,
      fun x _ ↦ ?_⟩
    simp [scalarChainEmptySubdiffG, Real.norm_eq_abs]
  have h_empty : VariationalAnalysis.frechetSubdiff
      (fun x ↦ (scalarChainEmptySubdiffG x : EReal)) 0 = ∅ := by
    refine eq_empty_of_forall_notMem fun ξ hξ ↦ ?_
    rw [VariationalAnalysis.mem_frechetSubdiff_coe_iff] at hξ
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 (hξ (1 / 2) (by norm_num))
    let r : ℝ := min (δ / 2) 1
    have hr_pos : 0 < r := lt_min (half_pos hδ) zero_lt_one
    have hp : dist r 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hn : dist (-r) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hr_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have h1 := hb hp
    have h2 := hb hn
    simp only [scalarChainEmptySubdiffG, abs_zero, neg_zero, abs_of_pos hr_pos, abs_neg, sub_zero,
      Real.norm_eq_abs, map_neg] at h1 h2
    linarith
  have hC_eq : VariationalAnalysis.epigraphSet (fun p : ℝ × ℝ ↦ scalarChainEmptySubdiffH p.2) =
      Set.univ ×ˢ Set.Ici (0 : ℝ) := by
    ext ⟨p, r⟩; simp [VariationalAnalysis.mem_epigraphSet_iff, scalarChainEmptySubdiffH]
  have hQ2 : SatisfiesMQC2 VariationalAnalysis.frechetSubdiff
      (VariationalAnalysis.epigraphSet (fun p : ℝ × ℝ ↦ scalarChainEmptySubdiffH p.2))
      (SetValuedMap.graph (fun x ↦ {scalarChainEmptySubdiffG x}) ×ˢ (Set.univ : Set ℝ))
      ((0, scalarChainEmptySubdiffG 0),
        (scalarChainEmptySubdiffH (scalarChainEmptySubdiffG 0)).toReal) := by
    rw [show scalarChainEmptySubdiffG 0 = (0 : ℝ) by simp [scalarChainEmptySubdiffG],
      show (scalarChainEmptySubdiffH (0 : ℝ)).toReal = (0 : ℝ) by simp [scalarChainEmptySubdiffH]]
    let C0 := VariationalAnalysis.epigraphSet (fun p : ℝ × ℝ ↦ scalarChainEmptySubdiffH p.2)
    let D0 := SetValuedMap.graph (fun x ↦ {scalarChainEmptySubdiffG x}) ×ˢ (Set.univ : Set ℝ)
    have hxC : ((0, (0 : ℝ)), (0 : ℝ)) ∈ C0 := by
      change ((0, (0 : ℝ)), (0 : ℝ)) ∈ VariationalAnalysis.epigraphSet
        (fun p : ℝ × ℝ ↦ scalarChainEmptySubdiffH p.2)
      rw [hC_eq]; exact ⟨trivial, le_rfl⟩
    have hxD : ((0, (0 : ℝ)), (0 : ℝ)) ∈ D0 := by
      simp [D0, scalarChainEmptySubdiffG]
    have hxCD : ((0, (0 : ℝ)), (0 : ℝ)) ∈ C0 ∩ D0 := Set.mem_inter hxC hxD
    rw [satisfiesMQC2_iff]
    refine ⟨hxCD, 1, zero_lt_one, ?_⟩
    rw [frechetSubdiff_infDist_eq_closedBall_inter_frechetNormalCone hxCD,
      frechetSubdiff_infDist_eq_closedBall_inter_frechetNormalCone hxC,
      frechetSubdiff_infDist_eq_closedBall_inter_frechetNormalCone hxD]
    rintro ξ ⟨hξ_ball, hξ_cone⟩
    have hξ_norm : ‖ξ‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hξ_ball
    let ξC : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ := (ξ ((0, 0), 1)) • (.snd ℝ (ℝ × ℝ) ℝ)
    let ξD : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ := (ξ.comp (.inl ℝ (ℝ × ℝ) ℝ)).comp (.fst ℝ (ℝ × ℝ) ℝ)
    have hξ_eq : (1 : ℝ) • ξC + (1 : ℝ) • ξD = ξ :=
      ContinuousLinearMap.ext fun ⟨⟨u, v⟩, r⟩ ↦ by
        simp only [add_apply, smul_apply, one_smul, ξC, ξD, ContinuousLinearMap.coe_snd',
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.inl_apply, smul_eq_mul]
        have hdecomp : ((u, v), r) = ((u, v), (0 : ℝ)) + r • (((0 : ℝ), (0 : ℝ)), (1 : ℝ)) := by
          ext <;> simp
        conv_rhs => rw [hdecomp, map_add, map_smul, smul_eq_mul, mul_comm, add_comm]
    have hξC_ball : ξC ∈ Metric.closedBall 0 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ ?_
      have hr : |ξ ((0, 0), 1)| ≤ ‖ξ‖ := by
        simpa [Real.norm_eq_abs, Prod.norm_def] using ξ.le_opNorm ((0, 0), (1 : ℝ))
      have hp2 : |p.2| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using norm_snd_le p
      calc ‖ξC p‖ = |ξ ((0, 0), 1)| * |p.2| := by simp [ξC, Real.norm_eq_abs]
        _ ≤ 1 * ‖p‖ := mul_le_mul (hr.trans hξ_norm) hp2 (abs_nonneg _) zero_le_one
    have hξD_ball : ξD ∈ Metric.closedBall 0 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ ?_
      have hp1 : ‖(p.1, (0 : ℝ))‖ ≤ ‖p‖ := by
        rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
        exact norm_fst_le p
      calc ‖ξD p‖ = ‖ξ (p.1, 0)‖ := rfl
        _ ≤ ‖ξ‖ * ‖(p.1, (0 : ℝ))‖ := ξ.le_opNorm _
        _ ≤ 1 * ‖p‖ := mul_le_mul hξ_norm hp1 (norm_nonneg _) zero_le_one
    have hξC_r : ξ ((0, 0), 1) ≤ 0 := by
      obtain ⟨_, hb⟩ := VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos.1 hξ_cone
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hball⟩ := hb ε hε
      let t : ℝ := δ / 2
      have ht_pos : 0 < t := half_pos hδ
      have ht_mem : (((0 : ℝ), (0 : ℝ)), t) ∈ C0 ∩ D0 := by
        refine ⟨?_, ?_⟩
        · rw [show C0 = Set.univ ×ˢ Set.Ici (0 : ℝ) from hC_eq]
          exact ⟨trivial, ht_pos.le⟩
        · simp [D0, scalarChainEmptySubdiffG]
      have htn : ‖(((0 : ℝ), (0 : ℝ)), t) - (((0 : ℝ), (0 : ℝ)), (0 : ℝ))‖ = t := by
        rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero, sub_zero,
          Real.norm_of_nonneg ht_pos.le, max_eq_right ht_pos.le]
      have hineq := hball (((0 : ℝ), (0 : ℝ)), t) ht_mem (by rw [htn]; exact half_lt_self hδ)
      have hlhs : ξ ((((0 : ℝ), (0 : ℝ)), t) - (((0 : ℝ), (0 : ℝ)), (0 : ℝ))) =
          t * ξ (((0 : ℝ), (0 : ℝ)), (1 : ℝ)) := by
        have hsub : (((0 : ℝ), (0 : ℝ)), t) - (((0 : ℝ), (0 : ℝ)), (0 : ℝ)) =
            t • (((0 : ℝ), (0 : ℝ)), (1 : ℝ)) := by
          ext <;> simp
        rw [hsub, map_smul, smul_eq_mul]
      rw [hlhs, htn, mul_comm ε t] at hineq
      linarith [le_of_mul_le_mul_left hineq ht_pos]
    have hξC_cone : ξC ∈ VariationalAnalysis.frechetNormalCone C0 ((0, (0 : ℝ)), (0 : ℝ)) := by
      rw [VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos]
      refine ⟨hxC, fun ε hε ↦ ⟨1, zero_lt_one, fun p hp _ ↦ ?_⟩⟩
      have hp_mem : p ∈ Set.univ ×ˢ Set.Ici (0 : ℝ) := by rwa [← hC_eq]
      have hp_nonneg : 0 ≤ p.2 := hp_mem.2
      change ξ ((0, 0), 1) * (p.2 - 0) ≤ ε * ‖p - ((0, (0 : ℝ)), (0 : ℝ))‖
      rw [sub_zero]
      calc ξ ((0, 0), 1) * p.2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hξC_r hp_nonneg
        _ ≤ ε * ‖p - ((0, (0 : ℝ)), (0 : ℝ))‖ := mul_nonneg hε.le (norm_nonneg _)
    have hξD_cone : ξD ∈ VariationalAnalysis.frechetNormalCone D0 ((0, (0 : ℝ)), (0 : ℝ)) := by
      obtain ⟨_, hb⟩ := VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos.1 hξ_cone
      rw [VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos]
      refine ⟨hxD, fun ε hε ↦ ?_⟩
      obtain ⟨δ, hδ, hball⟩ := hb ε hε
      refine ⟨δ, hδ, fun p hp hnorm ↦ ?_⟩
      have hp_g : p.1 ∈ SetValuedMap.graph (fun x ↦ {scalarChainEmptySubdiffG x}) := hp.1
      have hp_CD : (p.1, (0 : ℝ)) ∈ C0 ∩ D0 := by
        refine ⟨?_, ⟨hp_g, trivial⟩⟩
        rw [show C0 = Set.univ ×ˢ Set.Ici (0 : ℝ) from hC_eq]
        exact ⟨trivial, le_rfl⟩
      have hp_norm_le : ‖(p.1, (0 : ℝ)) - ((0, (0 : ℝ)), (0 : ℝ))‖ ≤
          ‖p - ((0, (0 : ℝ)), (0 : ℝ))‖ := by
        rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero,
          max_eq_left (norm_nonneg _)]
        exact norm_fst_le (p - ((0, (0 : ℝ)), (0 : ℝ)))
      have hineq := hball (p.1, 0) hp_CD (hp_norm_le.trans_lt hnorm)
      have hlhs : ξD (p - ((0, (0 : ℝ)), (0 : ℝ))) =
          ξ ((p.1, (0 : ℝ)) - ((0, (0 : ℝ)), (0 : ℝ))) := by
        simp [ξD]
      rw [hlhs]
      exact hineq.trans (mul_le_mul_of_nonneg_left hp_norm_le hε.le)
    exact Set.mem_add.2 ⟨(1 : ℝ) • ξC, ⟨ξC, ⟨hξC_ball, hξC_cone⟩, rfl⟩,
      (1 : ℝ) • ξD, ⟨ξD, ⟨hξD_ball, hξD_cone⟩, rfl⟩, hξ_eq⟩
  refine ⟨hg_calm, hQ2, ?_⟩
  have hcomp : scalarChainEmptySubdiffH ∘ scalarChainEmptySubdiffG = fun _ : ℝ ↦ (0 : EReal) := rfl
  have h_lhs :
      VariationalAnalysis.frechetSubdiff (scalarChainEmptySubdiffH ∘ scalarChainEmptySubdiffG) 0 =
        {0} := by
    rw [hcomp]; exact frechetSubdiff_const_coe 0 0
  have h_h :
      VariationalAnalysis.frechetSubdiff scalarChainEmptySubdiffH (scalarChainEmptySubdiffG 0) =
        {0} := frechetSubdiff_const_coe 0 (scalarChainEmptySubdiffG 0)
  rw [h_lhs, h_h]
  simp only [mem_singleton_iff, iUnion_iUnion_eq_left, zero_apply, le_refl, ↓reduceIte, h_empty,
    Set.smul_set_empty, ne_eq]
  intro heq
  have : (0 : ℝ →L[ℝ] ℝ) ∈ (∅ : Set (ℝ →L[ℝ] ℝ)) := heq ▸ rfl
  exact this

end RealChainRules

end Papers.arxiv_2405_20737
