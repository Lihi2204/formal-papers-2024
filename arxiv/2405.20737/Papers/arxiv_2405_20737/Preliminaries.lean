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

public import PaperLib.Optimization.VariationalAnalysis.Coderivative
public import PaperLib.Optimization.VariationalAnalysis.MordukhovichSubdiff
public import PaperLib.Optimization.VariationalAnalysis.NormalCone
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Preliminaries on Marginal Functions, Subgradients, Calmness, and Qualification Conditions

This module formalizes the variational-analytic preliminaries from Sections 1 and 2 of
Le Phuoc Hai, Felipe Lara, and Boris S. Mordukhovich, *Regular Subgradients of Marginal Functions
with Applications to Calculus and Bilevel Programming* (`arXiv:2405.20737`), in Lean with standard
axioms:

1. **Marginal functions and solution mappings**: the parametric optimal value function
   `marginalFun`, its argminimum multifunction `solutionMap`, and the unconstrained graph-indicator
   representation `marginalFun_eq_iInf_add_charIndicator`.
2. **Upper regular subdifferentials and Fréchet differentiability**: `upperFrechetSubdiff`, its
   eventual and metric characterizations, and simultaneous nonemptiness equivalences with Fréchet
   differentiability for real-valued and extended-real-valued functions.
3. **Singular regular subdifferentials**: `frechetSingularSubdiff` via regular normals to the
   epigraph, metric characterizations under `max` and sum product norms, calmness vanishing, and
   agreement with `VariationalAnalysis.frechetNormalCone` on characteristic indicators.
4. **Calmness, coderivative scalarization, and isolated calmness**: domain-restricted calmness
   (`IsCalmOnAtWith`, `IsCalmOnAt`), the benchmark calm non-Lipschitz function
   `calmNotLipschitzFun`, extended-real calmness (`IsERealCalmAtWith`, `IsERealCalmAt`), the
   regular coderivative scalarization formula, and isolated calmness (`IsIsolatedCalmAtWith`,
   `IsIsolatedCalmAt`).
5. **Metric qualification conditions and variational descriptions**: `SatisfiesMQC1` and
   `SatisfiesMQC2`, regular subgradient characterizations of distance functions to sets and
   epigraphs, and smooth minorant characterizations of regular subgradients and normal cones.

## Main declarations

- `Papers.«arxiv-2405.20737».marginalFun`, `Papers.«arxiv-2405.20737».solutionMap`,
  `Papers.«arxiv-2405.20737».marginalFun_eq_iInf_add_charIndicator`.
- `Papers.«arxiv-2405.20737».upperFrechetSubdiff`,
  `nonempty_frechetSubdiff_and_upperFrechetSubdiff_coe_iff_differentiableAt`,
  `nonempty_frechetSubdiff_and_upperFrechetSubdiff_iff_hasFDerivAt_toReal`.
- `Papers.«arxiv-2405.20737».frechetSingularSubdiff`,
  `Papers.«arxiv-2405.20737».mem_frechetSingularSubdiff_iff_exists_pos`,
  `Papers.«arxiv-2405.20737».mem_frechetSingularSubdiff_iff_exists_pos_add_norm`,
  `Papers.«arxiv-2405.20737».frechetSingularSubdiff_charIndicator_eq_frechetNormalCone`.
- `Papers.«arxiv-2405.20737».IsCalmOnAtWith`, `Papers.«arxiv-2405.20737».IsCalmOnAt`,
  `Papers.«arxiv-2405.20737».calmNotLipschitzFun`,
  `Papers.«arxiv-2405.20737».isMapCalmAt_calmNotLipschitzFun_zero`,
  `Papers.«arxiv-2405.20737».not_locally_lipschitz_calmNotLipschitzFun_zero`,
  `Papers.«arxiv-2405.20737».IsERealCalmAtWith`, `Papers.«arxiv-2405.20737».IsERealCalmAt`,
  `Papers.«arxiv-2405.20737».regularCoderivative_singleton_eq_frechetSubdiff_of_isMapCalmAt`,
  `Papers.«arxiv-2405.20737».IsIsolatedCalmAtWith`, `Papers.«arxiv-2405.20737».IsIsolatedCalmAt`.
- `Papers.«arxiv-2405.20737».SatisfiesMQC1`, `Papers.«arxiv-2405.20737».SatisfiesMQC2`,
  `Papers.«arxiv-2405.20737».frechetSubdiff_infDist_eq_closedBall_inter_frechetNormalCone`,
  `Papers.«arxiv-2405.20737».frechetNormalCone_eq_biUnion_smul_frechetSubdiff_infDist`,
  `Papers.«arxiv-2405.20737».frechetNormalCone_epigraphSet_eq_biUnion_smul_frechetSubdiff_infDist`,
  `Papers.«arxiv-2405.20737».mem_frechetSubdiff_iff_exists_nhds_hasFDerivAt_le`,
  `Papers.«arxiv-2405.20737».mem_frechetSubdiff_iff_exists_hasFDerivAt_le`,
  `Papers.«arxiv-2405.20737».not_iff_exists_differentiableAt_le_without_fderiv`.

## Source correspondence

Read against `main.tex` (`arXiv:2405.20737v2`, Sections 1 and 2):

- Equations `(1.1)` (`\label{1722023_1}`) and `(1.2)` (`\label{1722023_2}`): `marginalFun`,
  `solutionMap`, `marginalFun_eq_iInf_add_charIndicator`.
- Equation `(2.2)` (`\label{upper-sub}`) and differentiability remark:
  `upperFrechetSubdiff`,
  `nonempty_frechetSubdiff_and_upperFrechetSubdiff_coe_iff_differentiableAt`,
  `nonempty_frechetSubdiff_and_upperFrechetSubdiff_iff_hasFDerivAt_toReal`.
- Equation `(2.4)` (`\label{eq:Fsin}`) and indicator identities:
  `frechetSingularSubdiff`, `mem_frechetSingularSubdiff_iff_exists_pos`,
  `mem_frechetSingularSubdiff_iff_exists_pos_add_norm`,
  `frechetSubdiff_charIndicator_eq_frechetNormalCone`,
  `frechetSingularSubdiff_charIndicator_eq_frechetNormalCone`.
- Equations `(2.6)` (`\label{calm}`), `(2.7)` (`\label{scal}`), and `(2.8)` (`\label{i-calm}`):
  `IsCalmOnAtWith`, `IsCalmOnAt`, `calmNotLipschitzFun`,
  `isMapCalmAt_calmNotLipschitzFun_zero`, `not_locally_lipschitz_calmNotLipschitzFun_zero`,
  `IsERealCalmAtWith`, `IsERealCalmAt`,
  `regularCoderivative_singleton_eq_frechetSubdiff_of_isMapCalmAt`,
  `IsIsolatedCalmAtWith`, `IsIsolatedCalmAt`.
- Definition 2.1 (`\label{mqc}`): `SatisfiesMQC1`, `SatisfiesMQC2`.
- Lemma 2.2 (`\label{lem2722023_1}`):
  `frechetSubdiff_infDist_eq_closedBall_inter_frechetNormalCone`,
  `frechetNormalCone_eq_biUnion_smul_frechetSubdiff_infDist`.
- Lemma 2.3 (`\label{12202023_lem2}`):
  `frechetNormalCone_epigraphSet_eq_biUnion_smul_frechetSubdiff_infDist`.
- Lemma 2.4 (`\label{12202023_lem}`): `mem_frechetSubdiff_iff_exists_nhds_hasFDerivAt_le`,
  `mem_frechetSubdiff_iff_exists_hasFDerivAt_le`,
  `not_iff_exists_differentiableAt_le_without_fderiv`.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal Pointwise

namespace Papers.arxiv_2405_20737

/-! ### Private Helpers -/

private lemma ereal_neg_le_neg_iff {a b : EReal} : -a ≤ -b ↔ b ≤ a := by
  induction a <;> induction b <;> simp

private lemma infDist_eq_zero_of_mem_set {X : Type*} [PseudoMetricSpace X] {S : Set X} {x : X}
    (hx : x ∈ S) : Metric.infDist x S = 0 :=
  le_antisymm ((Metric.infDist_le_dist_of_mem hx).trans_eq (dist_self x)) Metric.infDist_nonneg

private lemma clm_apply_eq_zero_of_norm_eq_zero {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] (ξ : X →L[ℝ] ℝ) {v : X} (hv : ‖v‖ = 0) : ξ v = 0 :=
  norm_le_zero_iff.1 (by simpa [hv] using ξ.le_opNorm v)

private lemma clm_apply_nonpos_of_eventually_le_norm {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {ξ : X →L[ℝ] ℝ} {xBar : X}
    (h : ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝 xBar, ξ (y - xBar) ≤ ε * ‖y - xBar‖) (v : X) :
    ξ v ≤ 0 := by
  by_cases hv : ‖v‖ = 0
  · rw [clm_apply_eq_zero_of_norm_eq_zero ξ hv]
  · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.eventually_nhds_iff.1 (h (η / ‖v‖) (div_pos hη hv_pos))
    let t : ℝ := δ / (2 * ‖v‖)
    have ht_pos : 0 < t := div_pos hδ (by positivity)
    have htv_lt : dist (xBar + t • v) xBar < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le,
        show t * ‖v‖ = δ / 2 by dsimp [t]; field_simp [hv_pos.ne']]
      exact half_lt_self hδ
    have hineq := hball htv_lt
    rw [add_sub_cancel_left, ξ.map_smul, smul_eq_mul, norm_smul,
      Real.norm_of_nonneg ht_pos.le] at hineq
    have hineq' : t * ξ v ≤ t * η := by
      calc t * ξ v ≤ (η / ‖v‖) * (t * ‖v‖) := hineq
        _ = t * η := by field_simp [hv_pos.ne']
    linarith [(mul_le_mul_iff_right₀ ht_pos).1 hineq']

private lemma clm_eq_zero_of_eventually_le_norm {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {ξ : X →L[ℝ] ℝ} {xBar : X}
    (h : ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝 xBar, ξ (y - xBar) ≤ ε * ‖y - xBar‖) :
    ξ = 0 := by
  ext v
  have h1 := clm_apply_nonpos_of_eventually_le_norm h v
  have h2 := clm_apply_nonpos_of_eventually_le_norm h (-v)
  rw [ξ.map_neg] at h2; change ξ v = 0; linarith

/-! ### Section 1: Marginal Functions and Solution Mappings -/

section MarginalAndSolution

variable {X Y : Type*}

/-- The optimal value (marginal) function $\mu(x) := \inf \{\varphi(x, y) \mid y \in G(x)\}$
associated with an extended-real cost $\varphi : X \times Y \to \overline{\mathbb{R}}$ and a
constraint multifunction $G : X \to \mathcal{P}(Y)$. -/
noncomputable def marginalFun (φ : X × Y → EReal) (G : X → Set Y) (x : X) : EReal :=
  ⨅ y ∈ G x, φ (x, y)

theorem marginalFun_def (φ : X × Y → EReal) (G : X → Set Y) (x : X) :
    marginalFun φ G x = ⨅ y ∈ G x, φ (x, y) := rfl

@[simp] theorem marginalFun_of_empty (φ : X × Y → EReal) {G : X → Set Y} {x : X} (hG : G x = ∅) :
    marginalFun φ G x = ⊤ := by simp [marginalFun_def, hG]

/-- Every feasible point $y \in G(x)$ bounds `marginalFun φ G x` from above by $\varphi(x, y)$. -/
theorem marginalFun_le_of_mem {φ : X × Y → EReal} {G : X → Set Y} {x : X} {y : Y}
    (hy : y ∈ G x) : marginalFun φ G x ≤ φ (x, y) := by
  rw [marginalFun_def]; exact biInf_le _ hy

/-- Lower-bound characterization of `marginalFun`: $a \le \mu(x)$ iff $a \le \varphi(x, y)$ for
all $y \in G(x)$. -/
theorem le_marginalFun_iff {φ : X × Y → EReal} {G : X → Set Y} {x : X} {a : EReal} :
    a ≤ marginalFun φ G x ↔ ∀ y ∈ G x, a ≤ φ (x, y) := by
  rw [marginalFun_def]; exact le_iInf₂_iff

/-- Strict upper-bound characterization of `marginalFun`: $\mu(x) < a$ iff there exists
$y \in G(x)$ with $\varphi(x, y) < a$. -/
theorem marginalFun_lt_iff {φ : X × Y → EReal} {G : X → Set Y} {x : X} {a : EReal} :
    marginalFun φ G x < a ↔ ∃ y ∈ G x, φ (x, y) < a := by
  simp only [marginalFun_def, iInf_lt_iff, exists_prop]

/-- Unconstrained graph-indicator representation of `marginalFun`: when $\varphi$ never takes the
value $\bot$, $\mu(x) = \inf_{y \in Y} (\varphi(x, y) + \delta_{\mathrm{gph}\, G}(x, y))$. -/
theorem marginalFun_eq_iInf_add_charIndicator {φ : X × Y → EReal} (G : X → Set Y)
    (hφ : ∀ p, φ p ≠ ⊥) (x : X) :
    marginalFun φ G x =
      ⨅ y : Y, (φ (x, y) + VariationalAnalysis.charIndicator (SetValuedMap.graph G) (x, y)) := by
  rw [marginalFun_def]
  refine le_antisymm (le_iInf fun y ↦ ?_) (le_iInf₂ fun y hy ↦ ?_)
  · by_cases hy : y ∈ G x
    · rw [VariationalAnalysis.charIndicator_of_mem (SetValuedMap.mem_graph_iff.2 hy), add_zero]
      exact biInf_le _ hy
    · have hnot : (x, y) ∉ SetValuedMap.graph G := fun h ↦ hy (SetValuedMap.mem_graph_iff.1 h)
      rw [VariationalAnalysis.charIndicator_of_notMem hnot, EReal.add_top_of_ne_bot (hφ (x, y))]
      exact le_top
  · refine (iInf_le (fun z ↦ φ (x, z) +
      VariationalAnalysis.charIndicator (SetValuedMap.graph G) (x, z)) y).trans ?_
    rw [VariationalAnalysis.charIndicator_of_mem (SetValuedMap.mem_graph_iff.2 hy), add_zero]

/-- The solution (argminimum) multifunction $M(x) := \{y \in G(x) \mid \varphi(x, y) = \mu(x)\}$
associated with `marginalFun φ G`. -/
def solutionMap (φ : X × Y → EReal) (G : X → Set Y) (x : X) : Set Y :=
  {y ∈ G x | φ (x, y) = marginalFun φ G x}

theorem solutionMap_def (φ : X × Y → EReal) (G : X → Set Y) (x : X) :
    solutionMap φ G x = {y ∈ G x | φ (x, y) = marginalFun φ G x} := rfl

@[simp, grind =]
theorem mem_solutionMap_iff {φ : X × Y → EReal} {G : X → Set Y} {x : X} {y : Y} :
    y ∈ solutionMap φ G x ↔ y ∈ G x ∧ φ (x, y) = marginalFun φ G x := Iff.rfl

/-- Every solution fiber `solutionMap φ G x` is contained in the constraint fiber `G x`. -/
theorem solutionMap_subset (φ : X × Y → EReal) (G : X → Set Y) (x : X) :
    solutionMap φ G x ⊆ G x := fun _ hy ↦ (mem_solutionMap_iff.1 hy).1

/-- Evaluating the cost $\varphi(x, y)$ at any $y \in M(x)$ recovers `marginalFun φ G x`. -/
theorem apply_eq_marginalFun_of_mem_solutionMap {φ : X × Y → EReal} {G : X → Set Y}
    {x : X} {y : Y} (hy : y ∈ solutionMap φ G x) :
    φ (x, y) = marginalFun φ G x := (mem_solutionMap_iff.1 hy).2

/-- Inequality characterization of `solutionMap`: $y \in M(x)$ iff $y \in G(x)$ and
$\varphi(x, y) \le \mu(x)$. -/
theorem mem_solutionMap_iff_le {φ : X × Y → EReal} {G : X → Set Y} {x : X} {y : Y} :
    y ∈ solutionMap φ G x ↔ y ∈ G x ∧ φ (x, y) ≤ marginalFun φ G x :=
  ⟨fun h ↦ ⟨h.1, h.2.le⟩, fun ⟨hy, hle⟩ ↦ ⟨hy, le_antisymm hle (marginalFun_le_of_mem hy)⟩⟩

/-- Epigraph decomposition of $\varphi + \delta_{\mathrm{gph}\, G}$ when $\varphi$ never takes
$\bot$: its epigraph equals $\mathrm{epi}\, \varphi \cap (\mathrm{gph}\, G \times \mathbb{R})$. -/
theorem epigraphSet_add_charIndicator_graph {φ : X × Y → EReal} (G : X → Set Y)
    (hφ : ∀ p, φ p ≠ ⊥) :
    VariationalAnalysis.epigraphSet
        (fun p : X × Y ↦ φ p + VariationalAnalysis.charIndicator (SetValuedMap.graph G) p) =
      VariationalAnalysis.epigraphSet φ ∩ {q : (X × Y) × ℝ | q.1 ∈ SetValuedMap.graph G} := by
  ext ⟨p, r⟩
  simp only [VariationalAnalysis.mem_epigraphSet_iff, mem_inter_iff, Set.mem_ofPred_eq]
  by_cases hp : p ∈ SetValuedMap.graph G <;> simp [EReal.add_top_of_ne_bot (hφ p), hp]

end MarginalAndSolution

/-! ### Section 2: Upper Regular Subdifferential and Fréchet Differentiability -/

section UpperFrechetSubdiff

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- The upper regular (Fréchet) subdifferential $\widehat{\partial}^+ f(x) :=
-\widehat{\partial}(-f)(x)$ of an extended-real function $f : X \to \overline{\mathbb{R}}$. -/
noncomputable def upperFrechetSubdiff (f : X → EReal) (x : X) : Set (X →L[ℝ] ℝ) :=
  -VariationalAnalysis.frechetSubdiff (-f) x

theorem upperFrechetSubdiff_def (f : X → EReal) (x : X) :
    upperFrechetSubdiff f x = -VariationalAnalysis.frechetSubdiff (-f) x := rfl

@[simp, grind =]
theorem mem_upperFrechetSubdiff_iff {f : X → EReal} {x : X} {xStar : X →L[ℝ] ℝ} :
    xStar ∈ upperFrechetSubdiff f x ↔ -xStar ∈ VariationalAnalysis.frechetSubdiff (-f) x :=
  Set.mem_neg

/-- Filter-eventual characterization of `upperFrechetSubdiff`: $x^* \in \widehat{\partial}^+ f(x)$
iff $f(x)$ is finite and $f(y) \le f(x) + \langle x^*, y - x \rangle + \varepsilon \|y - x\|$
eventually near $x$ for every $\varepsilon > 0$. -/
theorem mem_upperFrechetSubdiff_iff_eventually {f : X → EReal} {x : X} {xStar : X →L[ℝ] ℝ} :
    xStar ∈ upperFrechetSubdiff f x ↔
      f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝 x,
        f y ≤ (((f x).toReal + xStar (y - x) + ε * ‖y - x‖ : ℝ) : EReal) := by
  rw [mem_upperFrechetSubdiff_iff, VariationalAnalysis.mem_frechetSubdiff_iff]
  have hfin : ((-f) x ≠ ⊥ ∧ (-f) x ≠ ⊤) ↔ (f x ≠ ⊥ ∧ f x ≠ ⊤) := by
    change (-f x ≠ ⊥ ∧ -f x ≠ ⊤) ↔ _
    rw [ne_eq, EReal.neg_eq_bot_iff, ne_eq, EReal.neg_eq_top_iff, and_comm]
  refine ⟨fun ⟨hb, ht, h⟩ ↦ ?_, fun ⟨hb, ht, h⟩ ↦ ?_⟩
  · obtain ⟨hbot, htop⟩ := hfin.1 ⟨hb, ht⟩
    have hneg_tr : (-f x).toReal = -(f x).toReal := by
      conv_lhs => rw [← EReal.coe_toReal htop hbot, ← EReal.coe_neg, EReal.toReal_coe]
    refine ⟨hbot, htop, fun ε hε ↦ (h ε hε).mono fun y hy ↦ ?_⟩
    change (((-f x).toReal + (-xStar) (y - x) - ε * ‖y - x‖ : ℝ) : EReal) ≤ -f y at hy
    rwa [hneg_tr, neg_apply,
      show -(f x).toReal + -xStar (y - x) - ε * ‖y - x‖ =
        -((f x).toReal + xStar (y - x) + ε * ‖y - x‖) by ring,
      EReal.coe_neg, ereal_neg_le_neg_iff] at hy
  · obtain ⟨hb', ht'⟩ := hfin.2 ⟨hb, ht⟩
    have hneg_tr : (-f x).toReal = -(f x).toReal := by
      conv_lhs => rw [← EReal.coe_toReal ht hb, ← EReal.coe_neg, EReal.toReal_coe]
    refine ⟨hb', ht', fun ε hε ↦ (h ε hε).mono fun y hy ↦ ?_⟩
    change (((-f x).toReal + (-xStar) (y - x) - ε * ‖y - x‖ : ℝ) : EReal) ≤ -f y
    rwa [hneg_tr, neg_apply,
      show -(f x).toReal + -xStar (y - x) - ε * ‖y - x‖ =
        -((f x).toReal + xStar (y - x) + ε * ‖y - x‖) by ring,
      EReal.coe_neg, ereal_neg_le_neg_iff]

/-- Metric $\varepsilon$-$\delta$ characterization of `upperFrechetSubdiff`. -/
theorem mem_upperFrechetSubdiff_iff_exists_pos {f : X → EReal} {x : X} {xStar : X →L[ℝ] ℝ} :
    xStar ∈ upperFrechetSubdiff f x ↔
      f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ y, ‖y - x‖ < δ →
        f y ≤ (((f x).toReal + xStar (y - x) + ε * ‖y - x‖ : ℝ) : EReal) := by
  rw [mem_upperFrechetSubdiff_iff_eventually]
  refine and_congr_right' (and_congr_right' (forall₂_congr fun ε _ ↦ ?_))
  rw [Metric.nhds_basis_ball.eventually_iff]
  exact exists_congr fun δ ↦ and_congr_right'
    ⟨fun h y hd ↦ h (by simpa [dist_eq_norm] using hd),
      fun h y hd ↦ h y (by simpa [dist_eq_norm] using hd)⟩

/-- Characterization of `upperFrechetSubdiff` for a coerced real-valued function. -/
theorem mem_upperFrechetSubdiff_coe_iff {g : X → ℝ} {x : X} {xStar : X →L[ℝ] ℝ} :
    xStar ∈ upperFrechetSubdiff (fun z ↦ (g z : EReal)) x ↔
      ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝 x, g y ≤ g x + xStar (y - x) + ε * ‖y - x‖ := by
  simp only [mem_upperFrechetSubdiff_iff_eventually, ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top,
    not_false_eq_true, true_and, EReal.toReal_coe, EReal.coe_le_coe_iff]

/-- At a point where $f(x) = \bot$, the upper regular subdifferential `upperFrechetSubdiff f x` is
empty. -/
theorem upperFrechetSubdiff_of_eq_bot {f : X → EReal} {x : X} (hx : f x = ⊥) :
    upperFrechetSubdiff f x = ∅ :=
  eq_empty_of_forall_notMem fun _ hξ ↦ (mem_upperFrechetSubdiff_iff_eventually.1 hξ).1 hx

/-- At a point where $f(x) = \top$, the upper regular subdifferential `upperFrechetSubdiff f x` is
empty. -/
theorem upperFrechetSubdiff_of_eq_top {f : X → EReal} {x : X} (hx : f x = ⊤) :
    upperFrechetSubdiff f x = ∅ :=
  eq_empty_of_forall_notMem fun _ hξ ↦ (mem_upperFrechetSubdiff_iff_eventually.1 hξ).2.1 hx

/-- `upperFrechetSubdiff` depends only on the germ of $f$ in `𝓝 x`. -/
theorem upperFrechetSubdiff_congr_of_eventuallyEq {f g : X → EReal} {x : X}
    (hfg : f =ᶠ[𝓝 x] g) : upperFrechetSubdiff f x = upperFrechetSubdiff g x := by
  ext xStar; simp only [mem_upperFrechetSubdiff_iff_eventually, hfg.eq_of_nhds]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦
    eventually_congr (hfg.mono fun _ hy ↦ by rw [hy])

/-- If `HasFDerivAt f f' xBar`, then $f' \in \widehat{\partial}^+ f(\bar{x})$. -/
theorem mem_upperFrechetSubdiff_coe_of_hasFDerivAt {f : X → ℝ} {f' : X →L[ℝ] ℝ} {xBar : X}
    (hf : HasFDerivAt f f' xBar) :
    f' ∈ upperFrechetSubdiff (fun x ↦ (f x : EReal)) xBar := by
  rw [mem_upperFrechetSubdiff_coe_iff]; intro ε hε
  filter_upwards [hf.isLittleO.bound hε] with y hy
  linarith [Real.le_norm_self (f y - f xBar - f' (y - xBar))]

/-- Uniqueness and Fréchet differentiability from simultaneous regular and upper regular
subgradients of a real-valued function: if $\xi_1 \in \widehat{\partial} f(\bar{x})$ and
$\xi_2 \in \widehat{\partial}^+ f(\bar{x})$, then $\xi_1 = \xi_2$ and `HasFDerivAt f ξ₁ xBar`. -/
theorem eq_and_hasFDerivAt_of_mem_frechetSubdiff_of_mem_upperFrechetSubdiff_coe {f : X → ℝ}
    {xBar : X} {ξ₁ ξ₂ : X →L[ℝ] ℝ}
    (h₁ : ξ₁ ∈ VariationalAnalysis.frechetSubdiff (fun x ↦ (f x : EReal)) xBar)
    (h₂ : ξ₂ ∈ upperFrechetSubdiff (fun x ↦ (f x : EReal)) xBar) :
    ξ₁ = ξ₂ ∧ HasFDerivAt f ξ₁ xBar := by
  rw [VariationalAnalysis.mem_frechetSubdiff_coe_iff] at h₁
  rw [mem_upperFrechetSubdiff_coe_iff] at h₂
  have h_eq : ξ₁ = ξ₂ := sub_eq_zero.1 <|
    clm_eq_zero_of_eventually_le_norm (xBar := xBar) fun ε hε ↦ by
      filter_upwards [h₁ (ε / 2) (half_pos hε), h₂ (ε / 2) (half_pos hε)] with y hy₁ hy₂
      change ξ₁ (y - xBar) - ξ₂ (y - xBar) ≤ ε * ‖y - xBar‖; linarith
  subst h_eq
  refine ⟨rfl, hasFDerivAt_iff_isLittleO.2 (Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_)⟩
  filter_upwards [h₁ ε hε, h₂ ε hε] with y hy₁ hy₂
  rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, by linarith⟩

/-- A real-valued function $f : X \to \mathbb{R}$ on a real seminormed space has simultaneously
nonempty regular and upper regular subdifferentials at $\bar{x}$ if and only if $f$ is Fréchet
differentiable at $\bar{x}$. -/
theorem nonempty_frechetSubdiff_and_upperFrechetSubdiff_coe_iff_differentiableAt
    {f : X → ℝ} {xBar : X} :
    (VariationalAnalysis.frechetSubdiff (fun x ↦ (f x : EReal)) xBar).Nonempty ∧
        (upperFrechetSubdiff (fun x ↦ (f x : EReal)) xBar).Nonempty ↔
      DifferentiableAt ℝ f xBar :=
  ⟨fun ⟨⟨_, h₁⟩, ⟨_, h₂⟩⟩ ↦
      (eq_and_hasFDerivAt_of_mem_frechetSubdiff_of_mem_upperFrechetSubdiff_coe
        h₁ h₂).2.differentiableAt,
    fun hf ↦ ⟨⟨fderiv ℝ f xBar, hf.hasFDerivAt.mem_frechetSubdiff⟩,
      ⟨fderiv ℝ f xBar, mem_upperFrechetSubdiff_coe_of_hasFDerivAt hf.hasFDerivAt⟩⟩⟩

/-- Extended-real simultaneous regular and upper regular subgradient uniqueness: if
$\xi_1 \in \widehat{\partial} f(\bar{x})$ and $\xi_2 \in \widehat{\partial}^+ f(\bar{x})$, then
$f$ is finite in a neighborhood of $\bar{x}$, $\xi_1 = \xi_2$, and `fun x ↦ (f x).toReal` has
Fréchet derivative $\xi_1$ at $\bar{x}$. -/
theorem eq_and_hasFDerivAt_toReal_of_mem_frechetSubdiff_of_mem_upperFrechetSubdiff
    {f : X → EReal} {xBar : X} {ξ₁ ξ₂ : X →L[ℝ] ℝ}
    (h₁ : ξ₁ ∈ VariationalAnalysis.frechetSubdiff f xBar)
    (h₂ : ξ₂ ∈ upperFrechetSubdiff f xBar) :
    (∀ᶠ x in 𝓝 xBar, f x ≠ ⊥ ∧ f x ≠ ⊤) ∧ ξ₁ = ξ₂ ∧
      HasFDerivAt (fun x ↦ (f x).toReal) ξ₁ xBar := by
  rw [VariationalAnalysis.mem_frechetSubdiff_iff] at h₁
  rw [mem_upperFrechetSubdiff_iff_eventually] at h₂
  have hfin : ∀ᶠ x in 𝓝 xBar, f x ≠ ⊥ ∧ f x ≠ ⊤ := by
    filter_upwards [h₁.2.2 1 zero_lt_one, h₂.2.2 1 zero_lt_one] with x hx₁ hx₂
    exact ⟨fun hb ↦ EReal.coe_ne_bot _ (le_bot_iff.1 (hb ▸ hx₁)),
      fun ht ↦ EReal.coe_ne_top _ (top_le_iff.1 (ht ▸ hx₂))⟩
  have hev_eq : (fun x ↦ ((f x).toReal : EReal)) =ᶠ[𝓝 xBar] f :=
    hfin.mono fun x ⟨hb, ht⟩ ↦ EReal.coe_toReal ht hb
  have h₁_coe : ξ₁ ∈ VariationalAnalysis.frechetSubdiff (fun x ↦ ((f x).toReal : EReal)) xBar := by
    rw [VariationalAnalysis.mem_frechetSubdiff_coe_iff]; intro ε hε
    filter_upwards [h₁.2.2 ε hε, hfin] with x hx ⟨hb, ht⟩
    exact EReal.coe_le_coe_iff.1 (hx.trans_eq (EReal.coe_toReal ht hb).symm)
  have h₂_coe : ξ₂ ∈ upperFrechetSubdiff (fun x ↦ ((f x).toReal : EReal)) xBar := by
    rwa [upperFrechetSubdiff_congr_of_eventuallyEq hev_eq, mem_upperFrechetSubdiff_iff_eventually]
  exact ⟨hfin, eq_and_hasFDerivAt_of_mem_frechetSubdiff_of_mem_upperFrechetSubdiff_coe
    h₁_coe h₂_coe⟩

/-- Extended-real simultaneous nonemptiness equivalence: $\widehat{\partial} f(\bar{x})$ and
$\widehat{\partial}^+ f(\bar{x})$ are both nonempty if and only if $f$ is finite in a neighborhood
of $\bar{x}$ and `fun x ↦ (f x).toReal` is Fréchet differentiable at $\bar{x}$. -/
theorem nonempty_frechetSubdiff_and_upperFrechetSubdiff_iff_hasFDerivAt_toReal
    {f : X → EReal} {xBar : X} :
    (VariationalAnalysis.frechetSubdiff f xBar).Nonempty ∧
        (upperFrechetSubdiff f xBar).Nonempty ↔
      (∀ᶠ x in 𝓝 xBar, f x ≠ ⊥ ∧ f x ≠ ⊤) ∧
        DifferentiableAt ℝ (fun x ↦ (f x).toReal) xBar := by
  refine ⟨fun ⟨⟨_, h₁⟩, ⟨_, h₂⟩⟩ ↦ ?_, fun ⟨hfin, hdf⟩ ↦ ?_⟩
  · obtain ⟨hfin, _, hdf⟩ :=
      eq_and_hasFDerivAt_toReal_of_mem_frechetSubdiff_of_mem_upperFrechetSubdiff h₁ h₂
    exact ⟨hfin, hdf.differentiableAt⟩
  · have hev : (fun x ↦ ((f x).toReal : EReal)) =ᶠ[𝓝 xBar] f :=
      hfin.mono fun x ⟨hb, ht⟩ ↦ EReal.coe_toReal ht hb
    obtain ⟨⟨ξ₁, h₁⟩, ⟨ξ₂, h₂⟩⟩ :=
      nonempty_frechetSubdiff_and_upperFrechetSubdiff_coe_iff_differentiableAt.2 hdf
    refine ⟨⟨ξ₁, ?_⟩, ⟨ξ₂, ?_⟩⟩
    · rw [VariationalAnalysis.mem_frechetSubdiff_iff] at h₁ ⊢
      obtain ⟨hb₀, ht₀⟩ := hfin.self_of_nhds
      refine ⟨hb₀, ht₀, fun ε hε ↦ ?_⟩
      filter_upwards [h₁.2.2 ε hε, hev] with x hx hxeq
      simpa [EReal.toReal_coe, hxeq] using hx
    · rwa [← upperFrechetSubdiff_congr_of_eventuallyEq hev]

end UpperFrechetSubdiff

section UpperFrechetSubdiffNormed

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- In a real normed space, if `HasFDerivAt f f' xBar`, then
`upperFrechetSubdiff (fun x ↦ (f x : EReal)) xBar = {f'}`. -/
theorem upperFrechetSubdiff_coe_eq_singleton_of_hasFDerivAt {f : X → ℝ} {f' : X →L[ℝ] ℝ}
    {xBar : X} (hf : HasFDerivAt f f' xBar) :
    upperFrechetSubdiff (fun x ↦ (f x : EReal)) xBar = {f'} := by
  ext xStar; rw [mem_upperFrechetSubdiff_iff]
  have hneg : -(fun x ↦ (f x : EReal)) = fun x ↦ (((-f) x : ℝ) : EReal) := by ext x; simp
  rw [hneg, hf.neg.frechetSubdiff_coe_eq_singleton, mem_singleton_iff, mem_singleton_iff,
    neg_eq_iff_eq_neg, neg_neg]

end UpperFrechetSubdiffNormed

/-! ### Section 3: Singular Regular Subdifferential -/

section SingularSubdiff

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- The singular regular subdifferential $\widehat{\partial}^\infty f(\bar{x}) :=
\{x^* \in X^* \mid (x^*, 0) \in \widehat{N}((\bar{x}, f(\bar{x})); \mathrm{epi}\, f)\}$, empty when
$f(\bar{x}) \in \{\bot, \top\}$. -/
def frechetSingularSubdiff (f : X → EReal) (xBar : X) : Set (X →L[ℝ] ℝ) :=
  {xStar | f xBar ≠ ⊥ ∧ f xBar ≠ ⊤ ∧
    xStar.comp (ContinuousLinearMap.fst ℝ X ℝ) ∈
      VariationalAnalysis.frechetNormalCone (VariationalAnalysis.epigraphSet f)
        (xBar, (f xBar).toReal)}

theorem frechetSingularSubdiff_def (f : X → EReal) (xBar : X) :
    frechetSingularSubdiff f xBar =
      {xStar | f xBar ≠ ⊥ ∧ f xBar ≠ ⊤ ∧
        xStar.comp (ContinuousLinearMap.fst ℝ X ℝ) ∈
          VariationalAnalysis.frechetNormalCone (VariationalAnalysis.epigraphSet f)
            (xBar, (f xBar).toReal)} := rfl

@[simp, grind =]
theorem mem_frechetSingularSubdiff_iff {f : X → EReal} {xBar : X} {xStar : X →L[ℝ] ℝ} :
    xStar ∈ frechetSingularSubdiff f xBar ↔
      f xBar ≠ ⊥ ∧ f xBar ≠ ⊤ ∧
        xStar.comp (ContinuousLinearMap.fst ℝ X ℝ) ∈
          VariationalAnalysis.frechetNormalCone (VariationalAnalysis.epigraphSet f)
            (xBar, (f xBar).toReal) := Iff.rfl

/-- At a point where $f(\bar{x}) = \bot$, `frechetSingularSubdiff f xBar` is empty. -/
theorem frechetSingularSubdiff_of_eq_bot {f : X → EReal} {xBar : X} (hx : f xBar = ⊥) :
    frechetSingularSubdiff f xBar = ∅ := eq_empty_of_forall_notMem fun _ h ↦ h.1 hx

/-- At a point where $f(\bar{x}) = \top$, `frechetSingularSubdiff f xBar` is empty. -/
theorem frechetSingularSubdiff_of_eq_top {f : X → EReal} {xBar : X} (hx : f xBar = ⊤) :
    frechetSingularSubdiff f xBar = ∅ := eq_empty_of_forall_notMem fun _ h ↦ h.2.1 hx

/-- The zero functional belongs to `frechetSingularSubdiff f xBar` iff $f(\bar{x})$ is finite. -/
@[grind =]
theorem zero_mem_frechetSingularSubdiff_iff {f : X → EReal} {xBar : X} :
    (0 : X →L[ℝ] ℝ) ∈ frechetSingularSubdiff f xBar ↔ f xBar ≠ ⊥ ∧ f xBar ≠ ⊤ := by
  rw [mem_frechetSingularSubdiff_iff, ContinuousLinearMap.zero_comp,
    VariationalAnalysis.zero_mem_frechetNormalCone_iff, VariationalAnalysis.mem_epigraphSet_iff]
  exact ⟨fun ⟨hb, ht, _⟩ ↦ ⟨hb, ht⟩, fun ⟨hb, ht⟩ ↦ ⟨hb, ht, (EReal.coe_toReal ht hb).ge⟩⟩

/-- `frechetSingularSubdiff f xBar` is closed under addition. -/
theorem add_mem_frechetSingularSubdiff {f : X → EReal} {xBar : X} {xStar₁ xStar₂ : X →L[ℝ] ℝ}
    (h₁ : xStar₁ ∈ frechetSingularSubdiff f xBar)
    (h₂ : xStar₂ ∈ frechetSingularSubdiff f xBar) :
    xStar₁ + xStar₂ ∈ frechetSingularSubdiff f xBar := by
  rw [mem_frechetSingularSubdiff_iff, ContinuousLinearMap.add_comp]
  exact ⟨h₁.1, h₁.2.1, VariationalAnalysis.add_mem_frechetNormalCone h₁.2.2 h₂.2.2⟩

/-- `frechetSingularSubdiff f xBar` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_frechetSingularSubdiff {f : X → EReal} {xBar : X} {c : ℝ} {xStar : X →L[ℝ] ℝ}
    (hc : 0 ≤ c) (hx : xStar ∈ frechetSingularSubdiff f xBar) :
    c • xStar ∈ frechetSingularSubdiff f xBar := by
  rw [mem_frechetSingularSubdiff_iff, ContinuousLinearMap.smul_comp]
  exact ⟨hx.1, hx.2.1, VariationalAnalysis.smul_mem_frechetNormalCone hc hx.2.2⟩

/-- Metric characterization of `frechetSingularSubdiff` under the product `max` norm on
$X \times \mathbb{R}$. -/
theorem mem_frechetSingularSubdiff_iff_exists_pos {f : X → EReal} {xBar : X}
    {xStar : X →L[ℝ] ℝ} :
    xStar ∈ frechetSingularSubdiff f xBar ↔
      f xBar ≠ ⊥ ∧ f xBar ≠ ⊤ ∧
        ∀ ε > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ (x : X) (β : ℝ),
          f x ≤ (β : EReal) → max ‖x - xBar‖ |β - (f xBar).toReal| < γ →
            xStar (x - xBar) ≤ ε * max ‖x - xBar‖ |β - (f xBar).toReal| := by
  rw [mem_frechetSingularSubdiff_iff, VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos]
  refine and_congr_right fun hbot ↦ and_congr_right fun htop ↦ ?_
  have hepi : (xBar, (f xBar).toReal) ∈ VariationalAnalysis.epigraphSet f :=
    VariationalAnalysis.mem_epigraphSet_iff.2 (EReal.coe_toReal htop hbot).ge
  simp only [hepi, true_and]
  refine forall₂_congr fun ε _ ↦ exists_congr fun γ ↦ and_congr_right fun _ ↦
    ⟨fun h x β hfx hnorm ↦ by
        simpa [Prod.norm_def, Real.norm_eq_abs] using
          h (x, β) (VariationalAnalysis.mem_epigraphSet_iff.2 hfx)
            (by simpa [Prod.norm_def, Real.norm_eq_abs] using hnorm),
      fun h p hp hnorm ↦ by
        simpa [Prod.norm_def, Real.norm_eq_abs] using
          h p.1 p.2 (VariationalAnalysis.mem_epigraphSet_iff.1 hp)
            (by simpa [Prod.norm_def, Real.norm_eq_abs] using hnorm)⟩

/-- Equivalent metric characterization of `frechetSingularSubdiff` under the sum product norm
$\|x - \bar{x}\| + |\beta - f(\bar{x})|$. -/
theorem mem_frechetSingularSubdiff_iff_exists_pos_add_norm {f : X → EReal} {xBar : X}
    {xStar : X →L[ℝ] ℝ} :
    xStar ∈ frechetSingularSubdiff f xBar ↔
      f xBar ≠ ⊥ ∧ f xBar ≠ ⊤ ∧
        ∀ ε > (0 : ℝ), ∃ γ > (0 : ℝ), ∀ (x : X) (β : ℝ),
          f x ≤ (β : EReal) → ‖x - xBar‖ + |β - (f xBar).toReal| < γ →
            xStar (x - xBar) ≤ ε * (‖x - xBar‖ + |β - (f xBar).toReal|) := by
  rw [mem_frechetSingularSubdiff_iff_exists_pos]
  refine and_congr_right' (and_congr_right' ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩)
  · obtain ⟨γ, hγ, hball⟩ := h ε hε
    refine ⟨γ, hγ, fun x β hfx hsum ↦ ?_⟩
    have hmax_le : max ‖x - xBar‖ |β - (f xBar).toReal| ≤
        ‖x - xBar‖ + |β - (f xBar).toReal| :=
      max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    exact (hball x β hfx (hmax_le.trans_lt hsum)).trans
      (mul_le_mul_of_nonneg_left hmax_le hε.le)
  · obtain ⟨γ, hγ, hball⟩ := h (ε / 2) (half_pos hε)
    refine ⟨γ / 2, half_pos hγ, fun x β hfx hmax ↦ ?_⟩
    have hsum_le : ‖x - xBar‖ + |β - (f xBar).toReal| ≤
        2 * max ‖x - xBar‖ |β - (f xBar).toReal| := by
      linarith [le_max_left ‖x - xBar‖ |β - (f xBar).toReal|,
        le_max_right ‖x - xBar‖ |β - (f xBar).toReal|]
    calc xStar (x - xBar) ≤ (ε / 2) * (‖x - xBar‖ + |β - (f xBar).toReal|) :=
          hball x β hfx (by linarith)
      _ ≤ (ε / 2) * (2 * max ‖x - xBar‖ |β - (f xBar).toReal|) :=
          mul_le_mul_of_nonneg_left hsum_le (half_pos hε).le
      _ = ε * max ‖x - xBar‖ |β - (f xBar).toReal| := by ring

/-- The regular subdifferential of the characteristic indicator $\delta_S$ equals the regular
normal cone $\widehat{N}(\cdot; S)$. -/
theorem frechetSubdiff_charIndicator_eq_frechetNormalCone (S : Set X) (xBar : X) :
    VariationalAnalysis.frechetSubdiff (VariationalAnalysis.charIndicator S) xBar =
      VariationalAnalysis.frechetNormalCone S xBar :=
  Set.ext fun _ ↦ VariationalAnalysis.mem_frechetSubdiff_charIndicator_iff_mem_frechetNormalCone

/-- The singular regular subdifferential of the characteristic indicator $\delta_S$ equals the
regular normal cone $\widehat{N}(\cdot; S)$. -/
theorem frechetSingularSubdiff_charIndicator_eq_frechetNormalCone (S : Set X) (xBar : X) :
    frechetSingularSubdiff (VariationalAnalysis.charIndicator S) xBar =
      VariationalAnalysis.frechetNormalCone S xBar := by
  by_cases hxBar : xBar ∈ S
  · ext xStar
    rw [mem_frechetSingularSubdiff_iff_exists_pos,
      VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos]
    simp only [VariationalAnalysis.charIndicator_of_mem hxBar, hxBar, ne_eq, EReal.zero_ne_bot,
      not_false_eq_true, EReal.zero_ne_top, EReal.toReal_zero, sub_zero, true_and]
    refine forall₂_congr fun ε hε ↦ ⟨?_, ?_⟩
    · rintro ⟨γ, hγ, hball⟩
      refine ⟨γ, hγ, fun x hxS hnorm ↦ ?_⟩
      simpa [max_eq_left (norm_nonneg (x - xBar))] using
        hball x 0 (by simp [VariationalAnalysis.charIndicator_of_mem hxS]) (by simpa using hnorm)
    · rintro ⟨δ, hδ, hball⟩
      refine ⟨δ, hδ, fun x β hle hmax ↦ ?_⟩
      have hxS : x ∈ S := by
        by_contra hnot
        exact EReal.coe_ne_top β
          (top_le_iff.1 (VariationalAnalysis.charIndicator_of_notMem hnot ▸ hle))
      exact (hball x hxS ((le_max_left _ _).trans_lt hmax)).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hε.le)
  · rw [frechetSingularSubdiff_of_eq_top (VariationalAnalysis.charIndicator_of_notMem hxBar),
      VariationalAnalysis.frechetNormalCone_of_notMem hxBar]

end SingularSubdiff

/-! ### Section 4: Calmness, Benchmark Witness, Coderivative Scalarization, and Isolated Calmness -/

section CalmnessAndCoderivative

/-- Pointwise calmness with modulus $\ell \ge 0$ of a map $h : X \to Y$ restricted to a subset
$D \subseteq X$ at $\bar{x} \in D$. -/
def IsCalmOnAtWith {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    (h : X → Y) (D : Set X) (xBar : X) (ℓ : ℝ) : Prop :=
  xBar ∈ D ∧ 0 ≤ ℓ ∧ ∃ r > (0 : ℝ),
    ∀ x ∈ Metric.ball xBar r ∩ D, ‖h x - h xBar‖ ≤ ℓ * ‖x - xBar‖

theorem isCalmOnAtWith_def {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    (h : X → Y) (D : Set X) (xBar : X) (ℓ : ℝ) :
    IsCalmOnAtWith h D xBar ℓ = (xBar ∈ D ∧ 0 ≤ ℓ ∧ ∃ r > (0 : ℝ),
      ∀ x ∈ Metric.ball xBar r ∩ D, ‖h x - h xBar‖ ≤ ℓ * ‖x - xBar‖) := rfl

@[simp, grind =]
theorem isCalmOnAtWith_iff {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    {h : X → Y} {D : Set X} {xBar : X} {ℓ : ℝ} :
    IsCalmOnAtWith h D xBar ℓ ↔ xBar ∈ D ∧ 0 ≤ ℓ ∧ ∃ r > (0 : ℝ),
      ∀ x ∈ Metric.ball xBar r ∩ D, ‖h x - h xBar‖ ≤ ℓ * ‖x - xBar‖ := Iff.rfl

/-- Pointwise calmness (upper Lipschitzian property) of $h : X \to Y$ on $D \subseteq X$ at
$\bar{x} \in D$. -/
def IsCalmOnAt {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    (h : X → Y) (D : Set X) (xBar : X) : Prop :=
  ∃ ℓ ≥ (0 : ℝ), IsCalmOnAtWith h D xBar ℓ

theorem isCalmOnAt_def {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    (h : X → Y) (D : Set X) (xBar : X) :
    IsCalmOnAt h D xBar = ∃ ℓ ≥ (0 : ℝ), IsCalmOnAtWith h D xBar ℓ := rfl

@[simp, grind =]
theorem isCalmOnAt_iff {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    {h : X → Y} {D : Set X} {xBar : X} :
    IsCalmOnAt h D xBar ↔ ∃ ℓ ≥ (0 : ℝ), IsCalmOnAtWith h D xBar ℓ := Iff.rfl

/-- On `Set.univ` in normed spaces, `IsCalmOnAtWith` coincides with
`VariationalAnalysis.IsMapCalmAtWith`. -/
theorem isCalmOnAtWith_univ_iff_isMapCalmAtWith {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] {h : X → Y} {xBar : X} {ℓ : ℝ} :
    IsCalmOnAtWith h Set.univ xBar ℓ ↔ VariationalAnalysis.IsMapCalmAtWith h xBar ℓ := by
  simp [isCalmOnAtWith_iff, VariationalAnalysis.isMapCalmAtWith_iff]

/-- On `Set.univ` in normed spaces, `IsCalmOnAt` coincides with
`VariationalAnalysis.IsMapCalmAt`. -/
theorem isCalmOnAt_univ_iff_isMapCalmAt {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] {h : X → Y} {xBar : X} :
    IsCalmOnAt h Set.univ xBar ↔ VariationalAnalysis.IsMapCalmAt h xBar := by
  rw [isCalmOnAt_iff, VariationalAnalysis.isMapCalmAt_iff]
  exact ⟨fun ⟨ℓ, _, hℓ⟩ ↦ ⟨ℓ, isCalmOnAtWith_univ_iff_isMapCalmAtWith.1 hℓ⟩,
    fun ⟨ℓ, hℓ⟩ ↦ ⟨ℓ, hℓ.nonneg, isCalmOnAtWith_univ_iff_isMapCalmAtWith.2 hℓ⟩⟩

/-- Benchmark oscillating power function $h(x) := |x|^{3/2} \sin(1/x)$ for $x \ne 0$ and
$h(0) := 0$, which is calm at $0$ without being locally Lipschitz around $0$. -/
noncomputable def calmNotLipschitzFun (x : ℝ) : ℝ :=
  if x = 0 then 0 else |x| ^ ((3 : ℝ) / 2) * Real.sin (1 / x)

theorem calmNotLipschitzFun_def (x : ℝ) :
    calmNotLipschitzFun x = if x = 0 then 0 else |x| ^ ((3 : ℝ) / 2) * Real.sin (1 / x) := rfl

@[simp] theorem calmNotLipschitzFun_zero : calmNotLipschitzFun 0 = 0 := by
  simp [calmNotLipschitzFun_def]

theorem calmNotLipschitzFun_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    calmNotLipschitzFun x = |x| ^ ((3 : ℝ) / 2) * Real.sin (1 / x) := by
  simp [calmNotLipschitzFun_def, hx]

/-- `calmNotLipschitzFun` is calm at $0$. -/
theorem isMapCalmAt_calmNotLipschitzFun_zero :
    VariationalAnalysis.IsMapCalmAt calmNotLipschitzFun 0 := by
  rw [VariationalAnalysis.isMapCalmAt_iff]
  refine ⟨1, VariationalAnalysis.isMapCalmAtWith_iff.2 ⟨zero_le_one, 1, zero_lt_one, fun x hx ↦ ?_⟩⟩
  rw [calmNotLipschitzFun_zero, sub_zero, sub_zero, one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  by_cases hx0 : x = 0
  · simp [hx0]
  · rw [calmNotLipschitzFun_of_ne_zero hx0, abs_mul]
    have hx_le : |x| ≤ 1 := by
      have h := Metric.mem_ball.1 hx; rw [Real.dist_eq, sub_zero] at h; exact h.le
    have hrpow : |x| ^ ((3 : ℝ) / 2) = |x| * |x| ^ ((1 : ℝ) / 2) := by
      rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by ring, Real.rpow_add (abs_pos.2 hx0),
        Real.rpow_one]
    have hhalf_le : |x| ^ ((1 : ℝ) / 2) ≤ 1 :=
      (Real.rpow_le_rpow (abs_nonneg x) hx_le (by positivity)).trans_eq (Real.one_rpow _)
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _), hrpow]
    calc (|x| * |x| ^ ((1 : ℝ) / 2)) * |Real.sin (1 / x)|
        ≤ (|x| * 1) * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hhalf_le (abs_nonneg x))
          (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
      _ = |x| := by ring

/-- `calmNotLipschitzFun` fails to be Lipschitz on `Metric.ball 0 r` for every radius $r > 0$ and
constant $K \ge 0$. -/
theorem not_locally_lipschitz_calmNotLipschitzFun_zero :
    ∀ r > (0 : ℝ), ∀ K : NNReal, ¬ LipschitzOnWith K calmNotLipschitzFun (Metric.ball 0 r) := by
  intro r hr K hLip
  have hpi : 0 < Real.pi := Real.pi_pos
  obtain ⟨n, hn⟩ := exists_nat_gt
    (max 1 (max (1 / (2 * Real.pi * r)) (((K : ℝ) * Real.pi) ^ 2 / (2 * Real.pi))))
  have hn1 : (1 : ℝ) < (n : ℝ) := (le_max_left _ _).trans_lt hn
  have hnr : 1 / (2 * Real.pi * r) < (n : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hn
  have hnK : ((K : ℝ) * Real.pi) ^ 2 / (2 * Real.pi) < (n : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hn
  let a : ℝ := (n : ℝ) * (2 * Real.pi)
  let b : ℝ := Real.pi / 2 + (n : ℝ) * (2 * Real.pi)
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hb_pos : 0 < b := by dsimp [b]; positivity
  have hab : a < b := by dsimp [a, b]; linarith
  have hb_le_two_a : b ≤ 2 * a := by dsimp [a, b]; nlinarith
  let x₁ : ℝ := 1 / a; let x₂ : ℝ := 1 / b
  have hx₁_pos : 0 < x₁ := div_pos zero_lt_one ha_pos
  have hx₂_pos : 0 < x₂ := div_pos zero_lt_one hb_pos
  have hx₂_lt_x₁ : x₂ < x₁ := one_div_lt_one_div_of_lt ha_pos hab
  have hx₁_lt_r : x₁ < r := by
    dsimp [x₁, a]; rw [div_lt_iff₀ ha_pos]
    linarith [(div_lt_iff₀ (by positivity : 0 < 2 * Real.pi * r)).1 hnr]
  have hx₁_ball : x₁ ∈ Metric.ball (0 : ℝ) r := Metric.mem_ball.2 <| by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx₁_pos]; exact hx₁_lt_r
  have hx₂_ball : x₂ ∈ Metric.ball (0 : ℝ) r := Metric.mem_ball.2 <| by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx₂_pos]; exact hx₂_lt_x₁.trans hx₁_lt_r
  have hf₁ : calmNotLipschitzFun x₁ = 0 := by
    rw [calmNotLipschitzFun_of_ne_zero hx₁_pos.ne', one_div_one_div,
      show Real.sin a = 0 by simpa [a] using Real.sin_periodic.nat_mul n 0, mul_zero]
  have hf₂ : calmNotLipschitzFun x₂ = x₂ ^ ((3 : ℝ) / 2) := by
    rw [calmNotLipschitzFun_of_ne_zero hx₂_pos.ne', abs_of_pos hx₂_pos, one_div_one_div]
    have hsin : Real.sin b = 1 := by
      dsimp [b]; rw [Real.sin_periodic.nat_mul n (Real.pi / 2), Real.sin_pi_div_two]
    rw [hsin, mul_one]
  have hdist := hLip.dist_le_mul x₂ hx₂_ball x₁ hx₁_ball
  rw [hf₁, hf₂, Real.dist_eq, sub_zero, abs_of_pos (Real.rpow_pos_of_pos hx₂_pos _),
    Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 hx₂_lt_x₁)] at hdist
  have hdiff_le : x₁ - x₂ ≤ Real.pi * x₂ ^ 2 := by
    have hsub : x₁ - x₂ = (Real.pi / 2) / (a * b) := by
      dsimp [x₁, x₂]; rw [div_sub_div _ _ ha_pos.ne' hb_pos.ne']; congr 1; dsimp [a, b]; ring
    calc x₁ - x₂ = (Real.pi / 2) / (a * b) := hsub
      _ ≤ (Real.pi / 2) / (b ^ 2 / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
      _ = Real.pi * x₂ ^ 2 := by dsimp [x₂]; field_simp [hb_pos.ne']
  have hstep1 : x₂ ^ ((3 : ℝ) / 2) ≤ ((K : ℝ) * Real.pi) * x₂ ^ 2 :=
    (hdist.trans (mul_le_mul_of_nonneg_left hdiff_le K.coe_nonneg)).trans_eq (by ring)
  have hpow2 : x₂ ^ 2 = x₂ ^ ((3 : ℝ) / 2) * x₂ ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_natCast x₂ 2, show ((2 : ℕ) : ℝ) = (3 : ℝ) / 2 + (1 : ℝ) / 2 by norm_num,
      Real.rpow_add hx₂_pos]
  rw [hpow2, ← mul_assoc, mul_comm ((K : ℝ) * Real.pi), mul_assoc] at hstep1
  have hstep2 : 1 ≤ ((K : ℝ) * Real.pi) * x₂ ^ ((1 : ℝ) / 2) :=
    (le_mul_iff_one_le_right (Real.rpow_pos_of_pos hx₂_pos _)).1 hstep1
  have hsq : 1 ≤ (((K : ℝ) * Real.pi) * x₂ ^ ((1 : ℝ) / 2)) ^ 2 := by nlinarith
  have hrpow_sq : (x₂ ^ ((1 : ℝ) / 2)) ^ 2 = x₂ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx₂_pos.le,
      show ((1 : ℝ) / 2) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  rw [mul_pow, hrpow_sq] at hsq
  have hb_le : b ≤ ((K : ℝ) * Real.pi) ^ 2 := by
    dsimp [x₂] at hsq; rwa [mul_one_div, one_le_div hb_pos] at hsq
  have ha_gt : ((K : ℝ) * Real.pi) ^ 2 < a := by
    dsimp [a]; exact (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).1 hnK
  linarith

/-- Extended-real pointwise calmness with modulus $\ell \ge 0$ of $f : X \to \overline{\mathbb{R}}$
at $\bar{x}$: $f$ is finite on some open ball around $\bar{x}$ and satisfies
$|f(x) - f(\bar{x})| \le \ell \|x - \bar{x}\|$ there. -/
def IsERealCalmAtWith {X : Type*} [SeminormedAddCommGroup X]
    (f : X → EReal) (xBar : X) (ℓ : ℝ) : Prop :=
  0 ≤ ℓ ∧ ∃ r > (0 : ℝ), ∀ x ∈ Metric.ball xBar r,
    f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ |(f x).toReal - (f xBar).toReal| ≤ ℓ * ‖x - xBar‖

theorem isERealCalmAtWith_def {X : Type*} [SeminormedAddCommGroup X]
    (f : X → EReal) (xBar : X) (ℓ : ℝ) :
    IsERealCalmAtWith f xBar ℓ = (0 ≤ ℓ ∧ ∃ r > (0 : ℝ), ∀ x ∈ Metric.ball xBar r,
      f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ |(f x).toReal - (f xBar).toReal| ≤ ℓ * ‖x - xBar‖) := rfl

@[simp, grind =]
theorem isERealCalmAtWith_iff {X : Type*} [SeminormedAddCommGroup X]
    {f : X → EReal} {xBar : X} {ℓ : ℝ} :
    IsERealCalmAtWith f xBar ℓ ↔ 0 ≤ ℓ ∧ ∃ r > (0 : ℝ), ∀ x ∈ Metric.ball xBar r,
      f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ |(f x).toReal - (f xBar).toReal| ≤ ℓ * ‖x - xBar‖ := Iff.rfl

/-- Extended-real pointwise calmness of $f : X \to \overline{\mathbb{R}}$ at $\bar{x}$. -/
def IsERealCalmAt {X : Type*} [SeminormedAddCommGroup X] (f : X → EReal) (xBar : X) : Prop :=
  ∃ ℓ ≥ (0 : ℝ), IsERealCalmAtWith f xBar ℓ

theorem isERealCalmAt_def {X : Type*} [SeminormedAddCommGroup X] (f : X → EReal) (xBar : X) :
    IsERealCalmAt f xBar = ∃ ℓ ≥ (0 : ℝ), IsERealCalmAtWith f xBar ℓ := rfl

@[simp, grind =]
theorem isERealCalmAt_iff {X : Type*} [SeminormedAddCommGroup X] {f : X → EReal} {xBar : X} :
    IsERealCalmAt f xBar ↔ ∃ ℓ ≥ (0 : ℝ), IsERealCalmAtWith f xBar ℓ := Iff.rfl

/-- If `IsERealCalmAt f xBar`, then $f(\bar{x}) \ne \bot$. -/
theorem IsERealCalmAt.ne_bot {X : Type*} [SeminormedAddCommGroup X] {f : X → EReal} {xBar : X}
    (hf : IsERealCalmAt f xBar) : f xBar ≠ ⊥ := by
  rcases hf with ⟨_, _, _, _, hr, hball⟩; exact (hball xBar (Metric.mem_ball_self hr)).1

/-- If `IsERealCalmAt f xBar`, then $f(\bar{x}) \ne \top$. -/
theorem IsERealCalmAt.ne_top {X : Type*} [SeminormedAddCommGroup X] {f : X → EReal} {xBar : X}
    (hf : IsERealCalmAt f xBar) : f xBar ≠ ⊤ := by
  rcases hf with ⟨_, _, _, _, hr, hball⟩; exact (hball xBar (Metric.mem_ball_self hr)).2.1

/-- If `IsERealCalmAt f xBar`, then $f$ is finite in a neighborhood of $\bar{x}$. -/
theorem IsERealCalmAt.eventually_finite {X : Type*} [SeminormedAddCommGroup X] {f : X → EReal}
    {xBar : X} (hf : IsERealCalmAt f xBar) :
    ∀ᶠ x in 𝓝 xBar, f x ≠ ⊥ ∧ f x ≠ ⊤ := by
  rcases hf with ⟨_, _, _, r, hr, hball⟩
  filter_upwards [Metric.ball_mem_nhds xBar hr] with x hx
  exact ⟨(hball x hx).1, (hball x hx).2.1⟩

/-- In a normed space, `IsERealCalmAt f xBar` implies `VariationalAnalysis.IsMapCalmAt` for
`fun x ↦ (f x).toReal`. -/
theorem IsERealCalmAt.isMapCalmAt_toReal {X : Type*} [NormedAddCommGroup X] {f : X → EReal}
    {xBar : X} (hf : IsERealCalmAt f xBar) :
    VariationalAnalysis.IsMapCalmAt (fun x ↦ (f x).toReal) xBar := by
  rcases hf with ⟨ℓ, _, hℓ0, r, hr, hball⟩
  exact VariationalAnalysis.isMapCalmAt_iff.2
    ⟨ℓ, VariationalAnalysis.isMapCalmAtWith_iff.2
      ⟨hℓ0, r, hr, fun x hx ↦ by simpa [Real.norm_eq_abs] using (hball x hx).2.2⟩⟩

/-- `IsERealCalmAt f xBar` implies continuity of `fun x ↦ (f x).toReal` at $\bar{x}$. -/
theorem IsERealCalmAt.continuousAt_toReal {X : Type*} [SeminormedAddCommGroup X] {f : X → EReal}
    {xBar : X} (hf : IsERealCalmAt f xBar) :
    ContinuousAt (fun x ↦ (f x).toReal) xBar := by
  rcases hf with ⟨ℓ, _, hℓ0, r, hr, hball⟩
  refine Metric.continuousAt_iff.2 fun ε hε ↦
    ⟨min r (ε / (ℓ + 1)), lt_min hr (div_pos hε (by positivity)), fun {x} hx ↦ ?_⟩
  have hxr : x ∈ Metric.ball xBar r := Metric.mem_ball.2 (hx.trans_le (min_le_left _ _))
  have hx_lt : ‖x - xBar‖ < ε / (ℓ + 1) := by
    simpa [dist_eq_norm] using hx.trans_le (min_le_right _ _)
  rw [Real.dist_eq]
  calc |(f x).toReal - (f xBar).toReal| ≤ ℓ * ‖x - xBar‖ := (hball x hxr).2.2
    _ ≤ (ℓ + 1) * ‖x - xBar‖ := by nlinarith [norm_nonneg (x - xBar)]
    _ < (ℓ + 1) * (ε / (ℓ + 1)) := mul_lt_mul_of_pos_left hx_lt (by positivity)
    _ = ε := mul_div_cancel₀ _ (by positivity)

/-- `IsERealCalmAt f xBar` implies continuity of $f : X \to \overline{\mathbb{R}}$ at $\bar{x}$. -/
theorem IsERealCalmAt.continuousAt {X : Type*} [SeminormedAddCommGroup X] {f : X → EReal}
    {xBar : X} (hf : IsERealCalmAt f xBar) : ContinuousAt f xBar := by
  have hev : (fun x ↦ ((f x).toReal : EReal)) =ᶠ[𝓝 xBar] f :=
    hf.eventually_finite.mono fun x ⟨hb, ht⟩ ↦ EReal.coe_toReal ht hb
  have hlim : Tendsto (fun x ↦ ((f x).toReal : EReal)) (𝓝 xBar) (𝓝 (f xBar)) := by
    rw [← EReal.coe_toReal hf.ne_top hf.ne_bot]
    exact (continuous_coe_real_ereal.tendsto (f xBar).toReal).comp hf.continuousAt_toReal
  exact hlim.congr' hev

/-- For a coerced real-valued function on a normed space, `IsERealCalmAt` is equivalent to
`VariationalAnalysis.IsMapCalmAt`. -/
theorem isERealCalmAt_coe_iff_isMapCalmAt {X : Type*} [NormedAddCommGroup X] {g : X → ℝ}
    {xBar : X} :
    IsERealCalmAt (fun x ↦ (g x : EReal)) xBar ↔ VariationalAnalysis.IsMapCalmAt g xBar := by
  refine ⟨fun h ↦ by simpa using h.isMapCalmAt_toReal, fun h ↦ ?_⟩
  rcases VariationalAnalysis.isMapCalmAt_iff.1 h with ⟨ℓ, hℓ⟩
  rcases VariationalAnalysis.isMapCalmAtWith_iff.1 hℓ with ⟨hℓ0, r, hr, hball⟩
  exact ⟨ℓ, hℓ0, hℓ0, r, hr, fun x hx ↦
    ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, by simpa [Real.norm_eq_abs] using hball x hx⟩⟩

/-- When $f : X \to \overline{\mathbb{R}}$ is calm at $\bar{x}$, its singular regular
subdifferential at $\bar{x}$ collapses to $\{0\}$. -/
theorem frechetSingularSubdiff_eq_singleton_zero_of_isERealCalmAt {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] {f : X → EReal} {xBar : X}
    (hf : IsERealCalmAt f xBar) :
    frechetSingularSubdiff f xBar = {0} := by
  refine Subset.antisymm (fun xStar hxStar ↦ ?_)
    (singleton_subset_iff.2 (zero_mem_frechetSingularSubdiff_iff.2 ⟨hf.ne_bot, hf.ne_top⟩))
  rw [mem_singleton_iff]; rcases hf with ⟨ℓ, _, hℓ0, r, hr, hcalm⟩
  rw [mem_frechetSingularSubdiff_iff_exists_pos_add_norm] at hxStar
  refine clm_eq_zero_of_eventually_le_norm (xBar := xBar) fun ε hε ↦ ?_
  have hℓ1 : 0 < ℓ + 1 := by positivity
  have hε' : 0 < ε / (ℓ + 1) := div_pos hε hℓ1
  obtain ⟨γ, hγ, hball⟩ := hxStar.2.2 (ε / (ℓ + 1)) hε'
  filter_upwards [Metric.ball_mem_nhds xBar (lt_min hr (div_pos hγ hℓ1))] with x hx
  have hxr : x ∈ Metric.ball xBar r :=
    Metric.mem_ball.2 ((Metric.mem_ball.1 hx).trans_le (min_le_left _ _))
  obtain ⟨hb, ht, hdiff⟩ := hcalm x hxr
  have hsum_le : ‖x - xBar‖ + |(f x).toReal - (f xBar).toReal| ≤ (ℓ + 1) * ‖x - xBar‖ := by linarith
  have hxγ : ‖x - xBar‖ < γ / (ℓ + 1) := by
    simpa [dist_eq_norm] using (Metric.mem_ball.1 hx).trans_le (min_le_right _ _)
  have hsum_lt : ‖x - xBar‖ + |(f x).toReal - (f xBar).toReal| < γ :=
    hsum_le.trans_lt ((mul_lt_mul_of_pos_left hxγ (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity)))
  calc xStar (x - xBar)
      ≤ (ε / (ℓ + 1)) * (‖x - xBar‖ + |(f x).toReal - (f xBar).toReal|) :=
        hball x (f x).toReal (EReal.coe_toReal ht hb).ge hsum_lt
    _ ≤ (ε / (ℓ + 1)) * ((ℓ + 1) * ‖x - xBar‖) := mul_le_mul_of_nonneg_left hsum_le hε'.le
    _ = ε * ‖x - xBar‖ := by field_simp [show ℓ + 1 ≠ 0 by positivity]

/-- Unconditional inclusion $\widehat{\partial} \langle y^*, h \rangle(\bar{x}) \subseteq
\widehat{D}^* h(\bar{x})(y^*)$ for any single-valued map $h : X \to Y$. -/
theorem frechetSubdiff_comp_subset_regularCoderivative_singleton {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (h : X → Y) (xBar : X) (yStar : Y →L[ℝ] ℝ) :
    VariationalAnalysis.frechetSubdiff (fun x ↦ ((yStar (h x) : ℝ) : EReal)) xBar ⊆
      VariationalAnalysis.regularCoderivative (fun x ↦ {h x}) xBar (h xBar) yStar := by
  intro xStar hxStar
  rw [VariationalAnalysis.mem_frechetSubdiff_coe_iff] at hxStar
  rw [VariationalAnalysis.mem_regularCoderivative_iff,
    VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos]
  refine ⟨SetValuedMap.mem_graph_iff.2 rfl, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hxStar ε hε)
  refine ⟨δ, hδ, fun p hp hnorm ↦ ?_⟩
  have hfst : ‖p.1 - xBar‖ ≤ ‖p - (xBar, h xBar)‖ := norm_fst_le (p - (xBar, h xBar))
  have hsub := hball (y := p.1) (by rw [dist_eq_norm]; exact hfst.trans_lt hnorm)
  change xStar (p.1 - xBar) - yStar (p.2 - h xBar) ≤ ε * ‖p - (xBar, h xBar)‖
  rw [SetValuedMap.mem_graph_iff.1 hp, yStar.map_sub]
  linarith [mul_le_mul_of_nonneg_left hfst hε.le]

/-- **Regular coderivative scalarization on seminormed spaces**: if $h : X \to Y$ is calm on
`Set.univ` at $\bar{x}$, then $\widehat{D}^* h(\bar{x})(y^*) =
\widehat{\partial} \langle y^*, h \rangle(\bar{x})$ for every $y^* \in Y^*$. -/
theorem regularCoderivative_singleton_eq_frechetSubdiff_of_isCalmOnAt_univ {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {h : X → Y} {xBar : X} (hh : IsCalmOnAt h Set.univ xBar) (yStar : Y →L[ℝ] ℝ) :
    VariationalAnalysis.regularCoderivative (fun x ↦ {h x}) xBar (h xBar) yStar =
      VariationalAnalysis.frechetSubdiff (fun x ↦ ((yStar (h x) : ℝ) : EReal)) xBar := by
  refine Subset.antisymm (fun xStar hxStar ↦ ?_)
    (frechetSubdiff_comp_subset_regularCoderivative_singleton h xBar yStar)
  rcases hh with ⟨ℓ, _, _, hℓ0, r, hr, hcalm⟩
  rw [VariationalAnalysis.mem_regularCoderivative_iff,
    VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos] at hxStar
  rw [VariationalAnalysis.mem_frechetSubdiff_coe_iff]; intro ε hε
  let M : ℝ := max 1 (ℓ + 1)
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨δ₁, hδ₁, hball⟩ := hxStar.2 (ε / M) (div_pos hε hM)
  refine Metric.eventually_nhds_iff.2 ⟨min r (δ₁ / M), lt_min hr (div_pos hδ₁ hM), fun {x} hx ↦ ?_⟩
  have hxr : x ∈ Metric.ball xBar r ∩ Set.univ :=
    ⟨Metric.mem_ball.2 (hx.trans_le (min_le_left _ _)), trivial⟩
  have hprod_le : ‖(x, h x) - (xBar, h xBar)‖ ≤ M * ‖x - xBar‖ := by
    rw [Prod.norm_def]
    exact max_le (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
      ((hcalm x hxr).trans (mul_le_mul_of_nonneg_right
        ((by linarith : ℓ ≤ ℓ + 1).trans (le_max_right _ _)) (norm_nonneg _)))
  have hxM : ‖x - xBar‖ < δ₁ / M := by simpa [dist_eq_norm] using hx.trans_le (min_le_right _ _)
  have hc := hball (x, h x) (SetValuedMap.mem_graph_iff.2 rfl)
    (hprod_le.trans_lt ((mul_lt_mul_of_pos_left hxM hM).trans_eq (mul_div_cancel₀ _ hM.ne')))
  change xStar (x - xBar) - yStar (h x - h xBar) ≤ (ε / M) * ‖(x, h x) - (xBar, h xBar)‖ at hc
  have hrhs : (ε / M) * ‖(x, h x) - (xBar, h xBar)‖ ≤ ε * ‖x - xBar‖ :=
    (mul_le_mul_of_nonneg_left hprod_le (div_pos hε hM).le).trans_eq (by field_simp [hM.ne'])
  rw [yStar.map_sub] at hc; linarith

/-- **Regular coderivative scalarization**: if $h : X \to Y$ between normed spaces is calm at
$\bar{x}$, then $\widehat{D}^* h(\bar{x})(y^*) = \widehat{\partial} \langle y^*, h \rangle(\bar{x})$
for every $y^* \in Y^*$. -/
theorem regularCoderivative_singleton_eq_frechetSubdiff_of_isMapCalmAt {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {h : X → Y} {xBar : X} (hh : VariationalAnalysis.IsMapCalmAt h xBar) (yStar : Y →L[ℝ] ℝ) :
    VariationalAnalysis.regularCoderivative (fun x ↦ {h x}) xBar (h xBar) yStar =
      VariationalAnalysis.frechetSubdiff (fun x ↦ ((yStar (h x) : ℝ) : EReal)) xBar :=
  regularCoderivative_singleton_eq_frechetSubdiff_of_isCalmOnAt_univ
    (isCalmOnAt_univ_iff_isMapCalmAt.2 hh) yStar

/-- Isolated calmness with modulus $L \ge 0$ of a set-valued mapping $F : X \to \mathcal{P}(Y)$ at
$(\bar{x}, \bar{y}) \in \mathrm{gph}\, F$. -/
def IsIsolatedCalmAtWith {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    (F : X → Set Y) (xBar : X) (yBar : Y) (L : ℝ) : Prop :=
  yBar ∈ F xBar ∧ 0 ≤ L ∧ ∃ γ > (0 : ℝ),
    ∀ u ∈ Metric.ball xBar γ, ∀ y ∈ F u ∩ Metric.ball yBar γ, ‖y - yBar‖ ≤ L * ‖u - xBar‖

theorem isIsolatedCalmAtWith_def {X Y : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] (F : X → Set Y) (xBar : X) (yBar : Y) (L : ℝ) :
    IsIsolatedCalmAtWith F xBar yBar L = (yBar ∈ F xBar ∧ 0 ≤ L ∧ ∃ γ > (0 : ℝ),
      ∀ u ∈ Metric.ball xBar γ, ∀ y ∈ F u ∩ Metric.ball yBar γ, ‖y - yBar‖ ≤ L * ‖u - xBar‖) := rfl

@[simp, grind =]
theorem isIsolatedCalmAtWith_iff {X Y : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] {F : X → Set Y} {xBar : X} {yBar : Y} {L : ℝ} :
    IsIsolatedCalmAtWith F xBar yBar L ↔ yBar ∈ F xBar ∧ 0 ≤ L ∧ ∃ γ > (0 : ℝ),
      ∀ u ∈ Metric.ball xBar γ, ∀ y ∈ F u ∩ Metric.ball yBar γ, ‖y - yBar‖ ≤ L * ‖u - xBar‖ :=
  Iff.rfl

/-- Isolated calmness of a set-valued mapping $F : X \to \mathcal{P}(Y)$ at
$(\bar{x}, \bar{y}) \in \mathrm{gph}\, F$. -/
def IsIsolatedCalmAt {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    (F : X → Set Y) (xBar : X) (yBar : Y) : Prop :=
  ∃ L ≥ (0 : ℝ), IsIsolatedCalmAtWith F xBar yBar L

theorem isIsolatedCalmAt_def {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    (F : X → Set Y) (xBar : X) (yBar : Y) :
    IsIsolatedCalmAt F xBar yBar = ∃ L ≥ (0 : ℝ), IsIsolatedCalmAtWith F xBar yBar L := rfl

@[simp, grind =]
theorem isIsolatedCalmAt_iff {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    {F : X → Set Y} {xBar : X} {yBar : Y} :
    IsIsolatedCalmAt F xBar yBar ↔ ∃ L ≥ (0 : ℝ), IsIsolatedCalmAtWith F xBar yBar L := Iff.rfl

end CalmnessAndCoderivative

/-! ### Section 5: Metric Qualification Conditions -/

section MetricQualification

/-- Metric qualification condition $(Q_1)$ for subsets $C, D \subseteq X$ at
$\bar{x} \in C \cap D$: there exist $a > 0$ and $r > 0$ such that
$d(x, C \cap D) \le a\, d(x, C) + a\, d(x, D)$ for all $x \in \mathbb{B}(\bar{x}, r)$. -/
def SatisfiesMQC1 {X : Type*} [SeminormedAddCommGroup X] (C D : Set X) (xBar : X) : Prop :=
  xBar ∈ C ∩ D ∧ ∃ a > (0 : ℝ), ∃ r > (0 : ℝ),
    ∀ x ∈ Metric.ball xBar r,
      Metric.infDist x (C ∩ D) ≤ a * Metric.infDist x C + a * Metric.infDist x D

theorem satisfiesMQC1_def {X : Type*} [SeminormedAddCommGroup X] (C D : Set X) (xBar : X) :
    SatisfiesMQC1 C D xBar = (xBar ∈ C ∩ D ∧ ∃ a > (0 : ℝ), ∃ r > (0 : ℝ),
      ∀ x ∈ Metric.ball xBar r,
        Metric.infDist x (C ∩ D) ≤ a * Metric.infDist x C + a * Metric.infDist x D) := rfl

@[simp, grind =]
theorem satisfiesMQC1_iff {X : Type*} [SeminormedAddCommGroup X] {C D : Set X} {xBar : X} :
    SatisfiesMQC1 C D xBar ↔ xBar ∈ C ∩ D ∧ ∃ a > (0 : ℝ), ∃ r > (0 : ℝ),
      ∀ x ∈ Metric.ball xBar r,
        Metric.infDist x (C ∩ D) ≤ a * Metric.infDist x C + a * Metric.infDist x D := Iff.rfl

/-- Subdifferential metric qualification condition $(Q_2)$ for subsets $C, D \subseteq X$ at
$\bar{x} \in C \cap D$ with respect to a subdifferential operator $\partial^\ast$: there exists
$a > 0$ with $\partial^\ast d(\cdot, C \cap D)(\bar{x}) \subseteq
a\, \partial^\ast d(\cdot, C)(\bar{x}) + a\, \partial^\ast d(\cdot, D)(\bar{x})$. -/
def SatisfiesMQC2 {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (subdiff : (X → EReal) → X → Set (X →L[ℝ] ℝ)) (C D : Set X) (xBar : X) : Prop :=
  xBar ∈ C ∩ D ∧ ∃ a > (0 : ℝ),
    subdiff (fun x ↦ (Metric.infDist x (C ∩ D) : EReal)) xBar ⊆
      a • subdiff (fun x ↦ (Metric.infDist x C : EReal)) xBar +
        a • subdiff (fun x ↦ (Metric.infDist x D : EReal)) xBar

theorem satisfiesMQC2_def {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (subdiff : (X → EReal) → X → Set (X →L[ℝ] ℝ)) (C D : Set X) (xBar : X) :
    SatisfiesMQC2 subdiff C D xBar = (xBar ∈ C ∩ D ∧ ∃ a > (0 : ℝ),
      subdiff (fun x ↦ (Metric.infDist x (C ∩ D) : EReal)) xBar ⊆
        a • subdiff (fun x ↦ (Metric.infDist x C : EReal)) xBar +
          a • subdiff (fun x ↦ (Metric.infDist x D : EReal)) xBar) := rfl

@[simp, grind =]
theorem satisfiesMQC2_iff {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {subdiff : (X → EReal) → X → Set (X →L[ℝ] ℝ)} {C D : Set X} {xBar : X} :
    SatisfiesMQC2 subdiff C D xBar ↔ xBar ∈ C ∩ D ∧ ∃ a > (0 : ℝ),
      subdiff (fun x ↦ (Metric.infDist x (C ∩ D) : EReal)) xBar ⊆
        a • subdiff (fun x ↦ (Metric.infDist x C : EReal)) xBar +
          a • subdiff (fun x ↦ (Metric.infDist x D : EReal)) xBar := Iff.rfl

end MetricQualification

/-! ### Section 6: Distance Subdifferentials and Smooth Variational Descriptions -/

section DistanceAndVariationalLemmas

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Normals to sets and regular subgradients of distance functions (first identity)**: for every
$\bar{x} \in S$, $\widehat{\partial} d(\cdot, S)(\bar{x}) =
\overline{\mathbb{B}}_{X^*} \cap \widehat{N}(\bar{x}; S)$. -/
theorem frechetSubdiff_infDist_eq_closedBall_inter_frechetNormalCone {S : Set X} {xBar : X}
    (hxBar : xBar ∈ S) :
    VariationalAnalysis.frechetSubdiff (fun x ↦ (Metric.infDist x S : EReal)) xBar =
      Metric.closedBall 0 1 ∩ VariationalAnalysis.frechetNormalCone S xBar := by
  ext ξ
  rw [VariationalAnalysis.mem_frechetSubdiff_coe_iff, mem_inter_iff, Metric.mem_closedBall,
    dist_zero_right, VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos,
    infDist_eq_zero_of_mem_set hxBar]
  constructor
  · intro h; refine ⟨?_, hxBar, fun ε hε ↦ ?_⟩
    · refine ContinuousLinearMap.opNorm_le_bound ξ zero_le_one fun v ↦ ?_
      have hle : ∀ w : X, ξ w ≤ ‖w‖ := fun w ↦ by
        by_cases hw : ‖w‖ = 0
        · rw [clm_apply_eq_zero_of_norm_eq_zero ξ hw, hw]
        · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
          refine le_of_forall_pos_le_add fun η hη ↦ ?_
          obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (h (η / ‖w‖) (div_pos hη hw_pos))
          let t : ℝ := δ / (2 * ‖w‖); have ht : 0 < t := div_pos hδ (by positivity)
          have hdist : dist (xBar + t • w) xBar < δ := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le,
              show t * ‖w‖ = δ / 2 by dsimp [t]; field_simp [hw_pos.ne']]
            exact half_lt_self hδ
          have hsub := hball hdist
          have hinf : Metric.infDist (xBar + t • w) S ≤ t * ‖w‖ :=
            (Metric.infDist_le_dist_of_mem hxBar).trans_eq
              (by rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le])
          rw [zero_add, add_sub_cancel_left, ξ.map_smul, smul_eq_mul, norm_smul,
            Real.norm_of_nonneg ht.le] at hsub
          have hc : (η / ‖w‖) * (t * ‖w‖) = t * η := by field_simp [hw_pos.ne']
          exact (mul_le_mul_iff_right₀ ht).1 (by linarith)
      rw [Real.norm_eq_abs, one_mul, abs_le]
      exact ⟨by have h' := hle (-v); rw [ξ.map_neg, norm_neg] at h'; linarith, hle v⟩
    · obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (h ε hε)
      refine ⟨δ, hδ, fun y hy hnorm ↦ ?_⟩
      have hsub := hball (y := y) (by rwa [dist_eq_norm])
      rw [zero_add, infDist_eq_zero_of_mem_set hy] at hsub; linarith
  · rintro ⟨hnorm1, _, hcone⟩ ε hε
    let ε₀ : ℝ := min ε 1
    have hε₀_pos : 0 < ε₀ := lt_min hε zero_lt_one
    have hε₀_le1 : ε₀ ≤ 1 := min_le_right _ _
    have hε₀_leε : ε₀ ≤ ε := min_le_left _ _
    obtain ⟨δ₁, hδ₁, hball⟩ := hcone (ε₀ / 4) (by positivity)
    refine Metric.eventually_nhds_iff.2 ⟨δ₁ / 3, by positivity, fun {x} hx ↦ ?_⟩
    rw [zero_add]; rw [dist_eq_norm] at hx
    by_cases hxx : ‖x - xBar‖ = 0
    · rw [clm_apply_eq_zero_of_norm_eq_zero ξ hxx, hxx, mul_zero, sub_zero]
      exact Metric.infDist_nonneg
    · have hxx_pos : 0 < ‖x - xBar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxx)
      let η : ℝ := min (δ₁ / 3) ((ε₀ / 4) * ‖x - xBar‖)
      obtain ⟨y, hyS, hxy⟩ := (Metric.infDist_lt_iff ⟨xBar, hxBar⟩).1
        (lt_add_of_pos_right (Metric.infDist x S) (lt_min (by positivity) (by positivity) : 0 < η))
      rw [dist_eq_norm] at hxy
      have hinf_le : Metric.infDist x S ≤ ‖x - xBar‖ := by
        simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hxBar
      have htri : ‖y - xBar‖ ≤ ‖x - y‖ + ‖x - xBar‖ := by
        rw [norm_sub_rev x y]; exact norm_sub_le_norm_sub_add_norm_sub y x xBar
      have hy_lt : ‖y - xBar‖ < δ₁ := by linarith [min_le_left (δ₁ / 3) ((ε₀ / 4) * ‖x - xBar‖)]
      have hy_bd : ‖y - xBar‖ ≤ 3 * ‖x - xBar‖ := by
        nlinarith [min_le_right (δ₁ / 3) ((ε₀ / 4) * ‖x - xBar‖)]
      have hξ_xy : ξ (x - y) ≤ Metric.infDist x S + (ε₀ / 4) * ‖x - xBar‖ :=
        (((Real.le_norm_self _).trans (ξ.le_opNorm _)).trans
          (mul_le_mul_of_nonneg_right hnorm1 (norm_nonneg _))).trans
          ((by linarith : 1 * ‖x - y‖ ≤ Metric.infDist x S + η).trans
            (add_le_add_right (min_le_right _ _) _))
      have hξ_yx : ξ (y - xBar) ≤ (3 * ε₀ / 4) * ‖x - xBar‖ :=
        ((hball y hyS hy_lt).trans (mul_le_mul_of_nonneg_left hy_bd (by positivity))).trans_eq
          (by ring)
      have hsplit : ξ (x - xBar) = ξ (x - y) + ξ (y - xBar) := by
        rw [← ξ.map_add, sub_add_sub_cancel]
      linarith [mul_le_mul_of_nonneg_right hε₀_leε (norm_nonneg (x - xBar))]

/-- **Normals to sets and regular subgradients of distance functions (second identity)**: for every
$\bar{x} \in S$, $\widehat{N}(\bar{x}; S) =
\bigcup_{\lambda > 0} \lambda\, \widehat{\partial} d(\cdot, S)(\bar{x})$. -/
theorem frechetNormalCone_eq_biUnion_smul_frechetSubdiff_infDist {S : Set X} {xBar : X}
    (hxBar : xBar ∈ S) :
    VariationalAnalysis.frechetNormalCone S xBar =
      ⋃ (lam : ℝ) (_ : 0 < lam),
        lam • VariationalAnalysis.frechetSubdiff (fun x ↦ (Metric.infDist x S : EReal)) xBar := by
  rw [frechetSubdiff_infDist_eq_closedBall_inter_frechetNormalCone hxBar]
  ext ξ; simp only [mem_iUnion, exists_prop]; constructor
  · intro hξ
    let lam : ℝ := ‖ξ‖ + 1; have hlam : 0 < lam := by positivity
    refine ⟨lam, hlam, lam⁻¹ • ξ, ⟨?_, ?_⟩, smul_inv_smul₀ hlam.ne' ξ⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hlam.le), inv_mul_le_iff₀ hlam]
      dsimp [lam]; linarith
    · exact VariationalAnalysis.smul_mem_frechetNormalCone (inv_nonneg.2 hlam.le) hξ
  · rintro ⟨lam, hlam, _, ⟨_, hη⟩, rfl⟩
    exact VariationalAnalysis.smul_mem_frechetNormalCone hlam.le hη

/-- **Normals and regular subgradients for epigraphs**: when $f(\bar{x})$ is finite,
$\widehat{N}((\bar{x}, f(\bar{x})); \mathrm{epi}\, f) =
\bigcup_{\lambda > 0} \lambda\, \widehat{\partial} d(\cdot, \mathrm{epi}\, f)(\bar{x}, f(\bar{x}))$.
-/
theorem frechetNormalCone_epigraphSet_eq_biUnion_smul_frechetSubdiff_infDist {f : X → EReal}
    {xBar : X} (hbot : f xBar ≠ ⊥) (htop : f xBar ≠ ⊤) :
    VariationalAnalysis.frechetNormalCone (VariationalAnalysis.epigraphSet f)
        (xBar, (f xBar).toReal) =
      ⋃ (lam : ℝ) (_ : 0 < lam),
        lam • VariationalAnalysis.frechetSubdiff
          (fun p : X × ℝ ↦ (Metric.infDist p (VariationalAnalysis.epigraphSet f) : EReal))
          (xBar, (f xBar).toReal) :=
  frechetNormalCone_eq_biUnion_smul_frechetSubdiff_infDist
    (VariationalAnalysis.mem_epigraphSet_iff.2 (EReal.coe_toReal htop hbot).ge)

private lemma exists_smooth_minorant_of_mem_frechetSubdiff {f : X → EReal} {xBar : X}
    {xStar : X →L[ℝ] ℝ} (hxStar : xStar ∈ VariationalAnalysis.frechetSubdiff f xBar) :
    ∃ (U : Set X) (s : X → ℝ),
      U ∈ 𝓝 xBar ∧ HasFDerivAt s xStar xBar ∧ (s xBar : EReal) = f xBar ∧
        (∀ x ∈ U, (s x : EReal) ≤ f x) ∧
        (∀ x : X, f x ≠ ⊥ → (s x : EReal) ≤ f x) := by
  rw [VariationalAnalysis.mem_frechetSubdiff_iff] at hxStar
  rcases hxStar with ⟨hbot, htop, hsub⟩
  let r₀ : ℝ := (f xBar).toReal
  let g : X → ℝ := fun x ↦
    if f x = ⊤ ∨ f x = ⊥ then 0 else min 0 ((f x).toReal - r₀ - xStar (x - xBar))
  let s : X → ℝ := fun x ↦ r₀ + xStar (x - xBar) + g x
  have hg_xBar : g xBar = 0 := by dsimp [g, r₀]; split_ifs <;> simp
  have hg_nonpos : ∀ x : X, g x ≤ 0 := fun x ↦ by
    dsimp [g]; split_ifs; · exact le_rfl
    · exact min_le_left _ _
  have hg_fderiv : HasFDerivAt g (0 : X →L[ℝ] ℝ) xBar := by
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro ε hε
    filter_upwards [hsub ε hε] with x hx
    rw [hg_xBar, sub_zero, zero_apply, sub_zero, Real.norm_eq_abs, abs_of_nonpos (hg_nonpos x)]
    dsimp [g]; split_ifs with hfb
    · rw [neg_zero]; positivity
    · push Not at hfb
      rw [(EReal.coe_toReal hfb.1 hfb.2).symm, EReal.coe_le_coe_iff] at hx
      have hmin : -ε * ‖x - xBar‖ ≤ min 0 ((f x).toReal - r₀ - xStar (x - xBar)) :=
        le_min (by nlinarith [norm_nonneg (x - xBar)]) (by dsimp [r₀]; linarith)
      linarith
  have hs_fderiv : HasFDerivAt s xStar xBar := by
    rw [hasFDerivAt_iff_isLittleO] at hg_fderiv ⊢
    refine hg_fderiv.congr_left fun x ↦ ?_
    dsimp [s]; rw [sub_self, map_zero, add_zero, hg_xBar, add_zero, zero_apply]; ring
  have hs0 : s xBar = r₀ := by simp [s, hg_xBar]
  have hs_xBar : (s xBar : EReal) = f xBar := hs0 ▸ EReal.coe_toReal htop hbot
  have hs_le_of_ne_bot : ∀ x : X, f x ≠ ⊥ → (s x : EReal) ≤ f x := fun x hxb ↦ by
    rcases eq_or_ne (f x) ⊤ with hxt | hxt
    · rw [hxt]; exact le_top
    · rw [(EReal.coe_toReal hxt hxb).symm, EReal.coe_le_coe_iff]
      dsimp [s, g]; split_ifs with h
      · exact False.elim (h.elim hxt hxb)
      · linarith [min_le_right 0 ((f x).toReal - r₀ - xStar (x - xBar))]
  have hU_mem : {x : X | f x ≠ ⊥} ∈ 𝓝 xBar := by
    filter_upwards [hsub 1 zero_lt_one] with x hx hxb
    exact EReal.coe_ne_bot _ (le_bot_iff.1 (hxb ▸ hx))
  exact ⟨{x : X | f x ≠ ⊥}, s, hU_mem, hs_fderiv, hs_xBar,
    fun x hx ↦ hs_le_of_ne_bot x hx, hs_le_of_ne_bot⟩

/-- **Local smooth variational description of regular subgradients**: $x^* \in
\widehat{\partial} f(\bar{x})$ iff there exist a neighborhood $U \in \mathcal{N}(\bar{x})$ and a
function $s : X \to \mathbb{R}$ with `HasFDerivAt s xStar xBar`, $s(\bar{x}) = f(\bar{x})$, and
$s(x) \le f(x)$ for all $x \in U$. -/
theorem mem_frechetSubdiff_iff_exists_nhds_hasFDerivAt_le {f : X → EReal} {xBar : X}
    {xStar : X →L[ℝ] ℝ} :
    xStar ∈ VariationalAnalysis.frechetSubdiff f xBar ↔
      ∃ (U : Set X) (s : X → ℝ),
        U ∈ 𝓝 xBar ∧ HasFDerivAt s xStar xBar ∧ (s xBar : EReal) = f xBar ∧
          ∀ x ∈ U, (s x : EReal) ≤ f x := by
  refine ⟨fun hxStar ↦ ?_, fun ⟨U, s, hU, hs, hs_eq, hle⟩ ↦ ?_⟩
  · obtain ⟨U, s, hU, hs, hs_eq, hle, _⟩ := exists_smooth_minorant_of_mem_frechetSubdiff hxStar
    exact ⟨U, s, hU, hs, hs_eq, hle⟩
  · rw [VariationalAnalysis.mem_frechetSubdiff_iff]
    have hs_mem := VariationalAnalysis.mem_frechetSubdiff_coe_iff.1 hs.mem_frechetSubdiff
    refine ⟨hs_eq ▸ EReal.coe_ne_bot _, hs_eq ▸ EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
    filter_upwards [hs_mem ε hε, hU] with x hx hxU
    rw [← hs_eq, EReal.toReal_coe]
    exact (EReal.coe_le_coe_iff.2 hx).trans (hle x hxU)

/-- **Global smooth variational description of regular subgradients**: when $f$ never takes the
value $\bot$, $x^* \in \widehat{\partial} f(\bar{x})$ if and only if there exists $s : X \to
\mathbb{R}$ with `HasFDerivAt s xStar xBar`, $s(\bar{x}) = f(\bar{x})$, and $s(x) \le f(x)$ for all
$x \in X$. -/
theorem mem_frechetSubdiff_iff_exists_hasFDerivAt_le {f : X → EReal} (hf : ∀ x, f x ≠ ⊥)
    {xBar : X} {xStar : X →L[ℝ] ℝ} :
    xStar ∈ VariationalAnalysis.frechetSubdiff f xBar ↔
      ∃ s : X → ℝ,
        HasFDerivAt s xStar xBar ∧ (s xBar : EReal) = f xBar ∧ ∀ x : X, (s x : EReal) ≤ f x :=
  ⟨fun hxStar ↦
      let ⟨_, s, _, hs, hs_eq, _, hglob⟩ := exists_smooth_minorant_of_mem_frechetSubdiff hxStar
      ⟨s, hs, hs_eq, fun x ↦ hglob x (hf x)⟩,
    fun ⟨s, hs, hs_eq, hle⟩ ↦ mem_frechetSubdiff_iff_exists_nhds_hasFDerivAt_le.2
      ⟨Set.univ, s, Filter.univ_mem, hs, hs_eq, fun x _ ↦ hle x⟩⟩

/-- Smooth variational characterization of regular normals: $\xi \in \widehat{N}(\bar{x}; S)$ at
$\bar{x} \in S$ iff there exists $s : X \to \mathbb{R}$ with `HasFDerivAt s ξ xBar`,
$s(\bar{x}) = 0$, and $s(x) \le 0$ for all $x \in S$. -/
theorem mem_frechetNormalCone_iff_exists_hasFDerivAt_nonpos {S : Set X} {xBar : X}
    (hxBar : xBar ∈ S) {ξ : X →L[ℝ] ℝ} :
    ξ ∈ VariationalAnalysis.frechetNormalCone S xBar ↔
      ∃ s : X → ℝ, HasFDerivAt s ξ xBar ∧ s xBar = 0 ∧ ∀ x ∈ S, s x ≤ 0 := by
  rw [← VariationalAnalysis.mem_frechetSubdiff_charIndicator_iff_mem_frechetNormalCone,
    mem_frechetSubdiff_iff_exists_hasFDerivAt_le (VariationalAnalysis.charIndicator_ne_bot S),
    VariationalAnalysis.charIndicator_of_mem hxBar]
  refine exists_congr fun s ↦ and_congr_right fun _ ↦ ⟨fun ⟨hs0, hle⟩ ↦ ?_, fun ⟨hs0, hle⟩ ↦ ?_⟩
  · exact ⟨EReal.coe_eq_zero.1 hs0, fun x hxS ↦ EReal.coe_nonpos.1
      (VariationalAnalysis.charIndicator_of_mem hxS ▸ hle x)⟩
  · refine ⟨by simp [hs0], fun x ↦ ?_⟩
    by_cases hxS : x ∈ S
    · rw [VariationalAnalysis.charIndicator_of_mem hxS, EReal.coe_nonpos]; exact hle x hxS
    · rw [VariationalAnalysis.charIndicator_of_notMem hxS]; exact le_top

/-- Counterexample showing that omitting `HasFDerivAt s xStar xBar` breaks the smooth minorant
characterization of `VariationalAnalysis.frechetSubdiff`: for $f \equiv 0$ on $\mathbb{R}$ at
$\bar{x} = 0$, $s \equiv 0$ is differentiable with $s(0) = f(0)$ and $s \le f$ everywhere, yet
$\mathrm{id}_{\mathbb{R}} \notin \widehat{\partial} f(0)$. -/
theorem not_iff_exists_differentiableAt_le_without_fderiv :
    (∃ U ∈ 𝓝 (0 : ℝ), ∃ s : ℝ → ℝ,
      DifferentiableAt ℝ s 0 ∧
        (s 0 : EReal) = (fun _ : ℝ ↦ (0 : EReal)) 0 ∧
        ∀ x ∈ U, (s x : EReal) ≤ (fun _ : ℝ ↦ (0 : EReal)) x) ∧
    ContinuousLinearMap.id ℝ ℝ ∉
      VariationalAnalysis.frechetSubdiff (fun _ : ℝ ↦ (0 : EReal)) 0 := by
  refine ⟨⟨Set.univ, Filter.univ_mem, fun _ ↦ 0, differentiableAt_const 0, rfl,
    fun _ _ ↦ le_rfl⟩, ?_⟩
  have hsub : VariationalAnalysis.frechetSubdiff (fun _ : ℝ ↦ ((0 : ℝ) : EReal)) 0 = {0} :=
    (hasFDerivAt_const (0 : ℝ) (0 : ℝ)).frechetSubdiff_coe_eq_singleton
  rw [EReal.coe_zero] at hsub
  rw [hsub, mem_singleton_iff]
  exact fun hid ↦ one_ne_zero (DFunLike.congr_fun hid (1 : ℝ))

end DistanceAndVariationalLemmas

end Papers.arxiv_2405_20737
