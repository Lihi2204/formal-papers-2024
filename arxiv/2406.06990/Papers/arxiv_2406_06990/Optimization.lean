module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Amin Zarrabian, Parastoo Sadeghi,
   "Privacy-Utility Tradeoff Based on $\alpha$-lift", arXiv:2406.06990 (v2),
   https://arxiv.org/abs/2406.06990. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06990.MaxLiftLP

import PaperLib.Geometry.Convex.MinkowskiCaratheodory
import PaperLib.Optimization.FirstOrder.SimplexMixture.Basic
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# $\alpha$-Lift Optimization Geometry, Extreme-Point Dichotomy, and Optimal Attainment

Formalizes Section 3 (Equations (20)–(22), lines 306–330) of Zarrabian and Sadeghi
(*Privacy-Utility Tradeoff Based on $\alpha$-lift*, `arXiv:2406.06990v2`):

1. **Feasible and extremal posterior sets (`V2.tex`, line 319)**: `alphaLiftFeasibleSet`
   ($\mathcal{F}_\alpha^\varepsilon$), `alphaLiftBoundarySet` ($\ell_\alpha(P_{S|X}\mathbf{V} \Vert
   P_S) = e^\varepsilon$), and `alphaLiftExtremalSet` ($\mathcal{E}_\alpha^\varepsilon$), together
   with convexity, compactness, nonemptiness for $\varepsilon \ge 0$, equality
   $\mathcal{F}_\infty^\varepsilon = \Pi_\varepsilon$, and Equation (22) ordering
   (`alphaLift_le_alphaLift_le_top`).
2. **Sharp extreme-point dichotomy (`V2.tex`, line 318 correction)**: every extreme point of
   $\mathcal{F}_\alpha^\varepsilon$ either belongs to $\mathcal{E}_\alpha^\varepsilon$
   ($\ell_\alpha = e^\varepsilon$) or is a simplex vertex $\delta_x = \text{Pi.single } x\, 1$
   (`extremePoints_alphaLiftFeasibleSet_subset`); simplex vertices with
   $\ell_\alpha(P_{S|X=x}\|P_S) \le e^\varepsilon$ are always extreme points
   (`single_mem_extremePoints_alphaLiftFeasibleSet`).
3. **Carathéodory + Minkowski–Carathéodory optimal attainment (`V2.tex`, Equation (20))**: for any
   $\alpha \in (1, \infty]$ and $\varepsilon \ge 0$, there exists an optimal finite
   $(\varepsilon, \alpha)$-lift private mechanism `MOpt : DiscreteChannel X (Fin k)` with
   `0 < k ≤ Fintype.card X + 1` whose active posteriors are extreme points of
   $\mathcal{F}_\alpha^\varepsilon$ (`exists_alphaLift_put_optimal_extremePoints`), together with
   monotonicity of the optimal tradeoff in $\varepsilon$ increasing and $\alpha$ decreasing.

## Main declarations

- `Papers.arxiv_2406_06990.alphaLiftFeasibleSet`, `alphaLiftBoundarySet`,
  `alphaLiftExtremalSet`: posterior sets $\mathcal{F}_\alpha^\varepsilon$, boundary locus, and
  $\mathcal{E}_\alpha^\varepsilon$.
- `Papers.arxiv_2406_06990.convex_alphaLiftFeasibleSet`, `isCompact_alphaLiftFeasibleSet`,
  `convexHull_extremePoints_alphaLiftFeasibleSet`: Minkowski–Carathéodory geometry.
- `Papers.arxiv_2406_06990.extremePoints_alphaLiftFeasibleSet_subset`,
  `single_mem_extremePoints_alphaLiftFeasibleSet`: exact extreme-point dichotomy.
- `Papers.arxiv_2406_06990.alphaLift_le_alphaLift_le_top`: Equation (22) ordering.
- `Papers.arxiv_2406_06990.exists_alphaLift_put_optimal_extremePoints`: finite-support
  extreme-point attainment of the $\alpha$-lift PUT optimum.

## Source correspondence

- `V2.tex`, lines 310–321:
  `alphaLiftFeasibleSet`, `alphaLiftBoundarySet`, `alphaLiftExtremalSet`,
  `extremePoints_alphaLiftFeasibleSet_subset`, `exists_alphaLift_put_optimal_extremePoints`.
- `V2.tex`, lines 324–327: `alphaLift_le_alphaLift_le_top`,
  `alphaLift_le_alphaLift_le_top_of_mem_boundary`.

## Formalization Notes

In `V2.tex` line 318, the paper writes that the optimal solution for (20) occurs when
$\ell_\alpha(P_{S|Y=y} \Vert P_S) = e^\varepsilon$. That equality can fail both when
$\varepsilon > \varepsilon_\alpha^{\max}$ and when $0 < \varepsilon < \varepsilon_\alpha^{\max}$
on asymmetric sources where some input vertex $\delta_x$ satisfies $\ell_\alpha(P_{S|X=x} \Vert
P_S) < e^\varepsilon$. The sharp dichotomy `extremePoints_alphaLiftFeasibleSet_subset` proves
that every extreme point of $\mathcal{F}_\alpha^\varepsilon$ satisfies either
$\ell_\alpha = e^\varepsilon$ or $\mathbf{V} = \delta_x$; concrete counterexamples to the
unguarded claim are verified in `ExamplesAndErrata.lean`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2406_06990

/-! ### Feasible set $\mathcal{F}_\alpha^\varepsilon$, boundary, and
$\mathcal{E}_\alpha^\varepsilon$ -/

section FeasibleAndExtremalSets

variable {S X : Type*}

/-- Feasible posterior set $\mathcal{F}_\alpha^\varepsilon$ (`V2.tex`, line 319): probability
distributions $\mathbf{V} \in \mathbb{R}^{\mathcal{X}}$ satisfying
$\ell_\alpha(P_{S|X}\mathbf{V} \Vert P_S) \le e^\varepsilon$. -/
def alphaLiftFeasibleSet [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (α : ℝ≥0∞) (ε : ℝ) : Set (X → ℝ) :=
  {v : X → ℝ | IsProbDist v ∧ alphaLiftOfVec P_SX hX α v ≤ Real.exp ε}

/-- Definitional unfolding of `alphaLiftFeasibleSet`. -/
lemma alphaLiftFeasibleSet_def [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (α : ℝ≥0∞) (ε : ℝ) :
    alphaLiftFeasibleSet P_SX hX α ε =
      {v : X → ℝ | IsProbDist v ∧ alphaLiftOfVec P_SX hX α v ≤ Real.exp ε} := rfl

/-- Membership characterization for `alphaLiftFeasibleSet`. -/
@[simp, grind =]
lemma mem_alphaLiftFeasibleSet_iff [Fintype X] {P_SX : PMF (S × X)}
    {hX : ∀ x : X, marginalX P_SX x ≠ 0} {α : ℝ≥0∞} {ε : ℝ} {v : X → ℝ} :
    v ∈ alphaLiftFeasibleSet P_SX hX α ε ↔
      IsProbDist v ∧ alphaLiftOfVec P_SX hX α v ≤ Real.exp ε := Iff.rfl

/-- Privacy equality locus $\{ \mathbf{V} \in \Delta(\mathcal{X}) \mid
\ell_\alpha(P_{S|X}\mathbf{V} \Vert P_S) = e^\varepsilon \}$. -/
def alphaLiftBoundarySet [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (α : ℝ≥0∞) (ε : ℝ) : Set (X → ℝ) :=
  {v : X → ℝ | IsProbDist v ∧ alphaLiftOfVec P_SX hX α v = Real.exp ε}

/-- Definitional unfolding of `alphaLiftBoundarySet`. -/
lemma alphaLiftBoundarySet_def [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (α : ℝ≥0∞) (ε : ℝ) :
    alphaLiftBoundarySet P_SX hX α ε =
      {v : X → ℝ | IsProbDist v ∧ alphaLiftOfVec P_SX hX α v = Real.exp ε} := rfl

/-- Membership characterization for `alphaLiftBoundarySet`. -/
@[simp, grind =]
lemma mem_alphaLiftBoundarySet_iff [Fintype X] {P_SX : PMF (S × X)}
    {hX : ∀ x : X, marginalX P_SX x ≠ 0} {α : ℝ≥0∞} {ε : ℝ} {v : X → ℝ} :
    v ∈ alphaLiftBoundarySet P_SX hX α ε ↔
      IsProbDist v ∧ alphaLiftOfVec P_SX hX α v = Real.exp ε := Iff.rfl

/-- Extremal equality set $\mathcal{E}_\alpha^\varepsilon$ (`V2.tex`, line 319): extreme points of
$\mathcal{F}_\alpha^\varepsilon$ satisfying (21) with equality. -/
def alphaLiftExtremalSet [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (α : ℝ≥0∞) (ε : ℝ) : Set (X → ℝ) :=
  (alphaLiftFeasibleSet P_SX hX α ε).extremePoints ℝ ∩ alphaLiftBoundarySet P_SX hX α ε

/-- Definitional unfolding of `alphaLiftExtremalSet`. -/
lemma alphaLiftExtremalSet_def [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (α : ℝ≥0∞) (ε : ℝ) :
    alphaLiftExtremalSet P_SX hX α ε =
      (alphaLiftFeasibleSet P_SX hX α ε).extremePoints ℝ ∩
        alphaLiftBoundarySet P_SX hX α ε := rfl

/-- Membership characterization for `alphaLiftExtremalSet`. -/
@[simp, grind =]
lemma mem_alphaLiftExtremalSet_iff [Fintype X] {P_SX : PMF (S × X)}
    {hX : ∀ x : X, marginalX P_SX x ≠ 0} {α : ℝ≥0∞} {ε : ℝ} {v : X → ℝ} :
    v ∈ alphaLiftExtremalSet P_SX hX α ε ↔
      v ∈ (alphaLiftFeasibleSet P_SX hX α ε).extremePoints ℝ ∧
        alphaLiftOfVec P_SX hX α v = Real.exp ε := by
  refine ⟨fun ⟨hv, hbd⟩ ↦ ⟨hv, hbd.2⟩, fun ⟨hv, heq⟩ ↦ ⟨hv, (extremePoints_subset hv).1, heq⟩⟩

/-- At $\alpha = \infty$, $\mathcal{F}_\infty^\varepsilon$ coincides with $\Pi_\varepsilon$
(`maxLiftPolytope`). -/
theorem alphaLiftFeasibleSet_top_eq_maxLiftPolytope [Finite S] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (ε : ℝ) :
    alphaLiftFeasibleSet P_SX hX ⊤ ε = maxLiftPolytope P_SX hX ε := by
  ext v
  rw [mem_alphaLiftFeasibleSet_iff, mem_maxLiftPolytope_iff_alphaLiftOfVec]

/-- Monotonicity of $\mathcal{F}_\alpha^\varepsilon$ in $\varepsilon$. -/
theorem alphaLiftFeasibleSet_mono_eps [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (α : ℝ≥0∞) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    alphaLiftFeasibleSet P_SX hX α ε₁ ⊆ alphaLiftFeasibleSet P_SX hX α ε₂ :=
  fun _ ⟨hv, hle⟩ ↦ ⟨hv, hle.trans (Real.exp_le_exp.mpr hε)⟩

/-- Antitonicity of $\mathcal{F}_\alpha^\varepsilon$ in $\alpha \in (1, \infty]$. -/
theorem alphaLiftFeasibleSet_antitone_alpha [Finite S] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) {α₁ α₂ : ℝ≥0∞} (hα₁ : 1 < α₁) (hα : α₁ ≤ α₂) (ε : ℝ) :
    alphaLiftFeasibleSet P_SX hX α₂ ε ⊆ alphaLiftFeasibleSet P_SX hX α₁ ε := by
  let _ := Fintype.ofFinite S
  intro v ⟨hv, hle⟩
  refine ⟨hv, le_trans ?_ hle⟩
  rw [alphaLiftOfVec_eq_alphaLift_isProbDist P_SX hX (zero_lt_one.trans hα₁) hv,
    alphaLiftOfVec_eq_alphaLift_isProbDist P_SX hX (zero_lt_one.trans (hα₁.trans_le hα)) hv]
  exact alphaLift_mono hα₁ hα (support_channelOutputPMF_condSGivenX_subset P_SX hX hv.toPMF)

/-- **Equation (22) (`\label{eq:nondec inequa}`, `V2.tex` lines 324–327)**: for any posterior
probability vector $\mathbf{V} \in \Delta(\mathcal{X})$ and $1 < \alpha \le \alpha'$,
$\ell_\alpha(P_{S|X}\mathbf{V} \Vert P_S) \le \ell_{\alpha'}(P_{S|X}\mathbf{V} \Vert P_S) \le
\ell_\infty(P_{S|X}\mathbf{V} \Vert P_S)$. -/
theorem alphaLift_le_alphaLift_le_top [Finite S] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) {α₁ α₂ : ℝ≥0∞} (hα₁ : 1 < α₁) (hα : α₁ ≤ α₂)
    {v : X → ℝ} (hv : IsProbDist v) :
    alphaLiftOfVec P_SX hX α₁ v ≤ alphaLiftOfVec P_SX hX α₂ v ∧
      alphaLiftOfVec P_SX hX α₂ v ≤ alphaLiftOfVec P_SX hX ⊤ v := by
  let _ := Fintype.ofFinite S
  have hsub := support_channelOutputPMF_condSGivenX_subset P_SX hX hv.toPMF
  rw [alphaLiftOfVec_eq_alphaLift_isProbDist P_SX hX (zero_lt_one.trans hα₁) hv,
    alphaLiftOfVec_eq_alphaLift_isProbDist P_SX hX (zero_lt_one.trans (hα₁.trans_le hα)) hv,
    alphaLiftOfVec_eq_alphaLift_isProbDist P_SX hX ENNReal.zero_lt_top hv]
  exact ⟨alphaLift_mono hα₁ hα hsub, alphaLift_mono (hα₁.trans_le hα) le_top hsub⟩

/-- Specialization of Equation (22) (`V2.tex`, line 326) to boundary/extremal points
$\mathbf{V} \in \mathcal{E}_\alpha^\varepsilon$: $e^\varepsilon \le
\ell_{\alpha'}(P_{S|X}\mathbf{V} \Vert P_S) \le \ell_\infty(P_{S|X}\mathbf{V} \Vert P_S)$. -/
theorem exp_le_alphaLift_le_top_of_mem_extremal [Finite S] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) {α α' : ℝ≥0∞} (hα : 1 < α) (hα' : α ≤ α') {ε : ℝ}
    {v : X → ℝ} (hv : v ∈ alphaLiftExtremalSet P_SX hX α ε) :
    Real.exp ε ≤ alphaLiftOfVec P_SX hX α' v ∧
      alphaLiftOfVec P_SX hX α' v ≤ alphaLiftOfVec P_SX hX ⊤ v := by
  have ⟨h1, h2⟩ := alphaLift_le_alphaLift_le_top P_SX hX hα hα' (extremePoints_subset hv.1).1
  rw [(mem_alphaLiftExtremalSet_iff.mp hv).2] at h1
  exact ⟨h1, h2⟩

/-- Convexity of $\mathcal{F}_\alpha^\varepsilon$ for all $\alpha \in [1, \infty]$. -/
theorem convex_alphaLiftFeasibleSet [Finite S] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) {α : ℝ≥0∞} (hα : 1 ≤ α) (ε : ℝ) :
    Convex ℝ (alphaLiftFeasibleSet P_SX hX α ε) := by
  have hsub : alphaLiftFeasibleSet P_SX hX α ε =
      {v : X → ℝ | IsProbDist v} ∩ {v : X → ℝ | alphaLiftOfVec P_SX hX α v ≤ Real.exp ε} := rfl
  rw [hsub]
  exact PaperLib.Optimization.SimplexMixture.convex_isProbDist.inter
    (by simpa using (convexOn_alphaLiftOfVec P_SX hX hα).convex_le (Real.exp ε))

/-- Closedness of $\mathcal{F}_\alpha^\varepsilon$ for all $\alpha \in [1, \infty]$. -/
theorem isClosed_alphaLiftFeasibleSet [Finite S] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) {α : ℝ≥0∞} (hα : 1 ≤ α) (ε : ℝ) :
    IsClosed (alphaLiftFeasibleSet P_SX hX α ε) := by
  have hsub : alphaLiftFeasibleSet P_SX hX α ε =
      {v : X → ℝ | IsProbDist v} ∩ {v : X → ℝ | alphaLiftOfVec P_SX hX α v ≤ Real.exp ε} := rfl
  rw [hsub]
  exact PaperLib.Optimization.SimplexMixture.isClosed_isProbDist.inter
    (isClosed_le (continuous_alphaLiftOfVec P_SX hX hα) continuous_const)

/-- Compactness of $\mathcal{F}_\alpha^\varepsilon$ for all $\alpha \in [1, \infty]$. -/
theorem isCompact_alphaLiftFeasibleSet [Finite S] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) {α : ℝ≥0∞} (hα : 1 ≤ α) (ε : ℝ) :
    IsCompact (alphaLiftFeasibleSet P_SX hX α ε) :=
  PaperLib.Optimization.SimplexMixture.isCompact_isProbDist.of_isClosed_subset
    (isClosed_alphaLiftFeasibleSet P_SX hX hα ε) fun _ hv ↦ hv.1

/-- When $\varepsilon \ge 0$ and $\alpha > 1$, the prior marginal $P_X$ belongs to
$\mathcal{F}_\alpha^\varepsilon$. -/
theorem marginalX_mem_alphaLiftFeasibleSet [Finite S] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) {α : ℝ≥0∞} (hα : 1 < α) {ε : ℝ} (hε : 0 ≤ ε) :
    (marginalX P_SX).toProbDist ∈ alphaLiftFeasibleSet P_SX hX α ε := by
  let _ := Fintype.ofFinite S
  refine ⟨(marginalX P_SX).isProbDist_toProbDist, ?_⟩
  have hfun : (fun x : X ↦ (marginalX P_SX x).toReal) = (marginalX P_SX).toProbDist :=
    funext fun x ↦ (PMF.toProbDist_apply (marginalX P_SX) x).symm
  rw [← hfun, alphaLiftOfVec_eq_alphaLift P_SX hX (zero_lt_one.trans hα),
    channelOutputPMF_marginalX_condSGivenX P_SX hX, alphaLift_self hα]
  exact Real.one_le_exp hε

/-- Minkowski–Carathéodory theorem for $\mathcal{F}_\alpha^\varepsilon$: when $\alpha \ge 1$,
$\mathcal{F}_\alpha^\varepsilon = \mathrm{conv}(\mathrm{ext}(\mathcal{F}_\alpha^\varepsilon))$. -/
theorem convexHull_extremePoints_alphaLiftFeasibleSet [Finite S] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) {α : ℝ≥0∞} (hα : 1 ≤ α) (ε : ℝ) :
    convexHull ℝ ((alphaLiftFeasibleSet P_SX hX α ε).extremePoints ℝ) =
      alphaLiftFeasibleSet P_SX hX α ε :=
  (isCompact_alphaLiftFeasibleSet P_SX hX hα ε).convexHull_extremePoints
    (convex_alphaLiftFeasibleSet P_SX hX hα ε)

/-- **Sharp extreme-point dichotomy (`V2.tex`, line 318 correction)**: every extreme point of
$\mathcal{F}_\alpha^\varepsilon$ either lies in $\mathcal{E}_\alpha^\varepsilon$ (equality in
(21)) or is a pure simplex vertex $\delta_x = \text{Pi.single } x\, 1$. -/
theorem extremePoints_alphaLiftFeasibleSet_subset [Finite S] [Fintype X] [DecidableEq X]
    (P_SX : PMF (S × X)) (hX : ∀ x : X, marginalX P_SX x ≠ 0) {α : ℝ≥0∞} (hα : 1 ≤ α)
    (ε : ℝ) {v : X → ℝ} (hv : v ∈ (alphaLiftFeasibleSet P_SX hX α ε).extremePoints ℝ) :
    v ∈ alphaLiftExtremalSet P_SX hX α ε ∨ ∃ x : X, v = Pi.single x 1 := by
  have hv_mem : v ∈ alphaLiftFeasibleSet P_SX hX α ε := extremePoints_subset hv
  rcases eq_or_lt_of_le hv_mem.2 with heq | hlt
  · exact Or.inl ((mem_alphaLiftExtremalSet_iff).mpr ⟨hv, heq⟩)
  · right
    by_contra hnot
    have hpos_ex : ∃ x₁ : X, 0 < v x₁ := by
      by_contra hnone
      push Not at hnone
      have h0 : ∀ x : X, v x = 0 := fun x ↦ le_antisymm (hnone x) (hv_mem.1.nonneg x)
      have hsum := hv_mem.1.sum_eq_one
      simp [h0] at hsum
    obtain ⟨x₁, hx₁⟩ := hpos_ex
    have hpos_second : ∃ x₂ : X, x₂ ≠ x₁ ∧ 0 < v x₂ := by
      by_contra hnone
      push Not at hnone
      have h0 : ∀ x : X, x ≠ x₁ → v x = 0 := fun x hne ↦
        le_antisymm (hnone x hne) (hv_mem.1.nonneg x)
      have hv1 : v x₁ = 1 := by
        rw [← hv_mem.1.sum_eq_one, Finset.sum_eq_single x₁]
        · intro x _ hne; exact h0 x hne
        · intro h; exact False.elim (h (Finset.mem_univ x₁))
      refine hnot ⟨x₁, funext fun x ↦ ?_⟩
      by_cases hx : x = x₁
      · rw [hx, Pi.single_eq_same, hv1]
      · rw [Pi.single_eq_of_ne hx]
        exact h0 x hx
    obtain ⟨x₂, hne, hx₂⟩ := hpos_second
    let d : X → ℝ := Pi.single x₁ 1 - Pi.single x₂ 1
    let m : ℝ := min (v x₁) (v x₂)
    have hm_pos : 0 < m := lt_min hx₁ hx₂
    have hmx1 : m ≤ v x₁ := min_le_left _ _
    have hmx2 : m ≤ v x₂ := min_le_right _ _
    let g : ℝ → X → ℝ := fun t ↦ v + t • d
    have hg_cont : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
    have hcomp_cont : Continuous (fun t : ℝ ↦ alphaLiftOfVec P_SX hX α (g t)) :=
      (continuous_alphaLiftOfVec P_SX hX hα).comp hg_cont
    have hlt_nhds : ∀ᶠ t in nhds (0 : ℝ), alphaLiftOfVec P_SX hX α (g t) < Real.exp ε :=
      (hcomp_cont.continuousAt.tendsto).eventually (gt_mem_nhds (by simpa [g] using hlt))
    have hball := Metric.eventually_nhds_iff.mp hlt_nhds
    obtain ⟨δ, hδ_pos, hδ⟩ := hball
    let t : ℝ := min (m / 2) (δ / 2)
    have ht_pos : 0 < t := lt_min (half_pos hm_pos) (half_pos hδ_pos)
    have ht_m : t ≤ m := (min_le_left _ _).trans (half_le_self hm_pos.le)
    have ht_lt_δ : |t| < δ := by
      rw [abs_of_pos ht_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
    have hneg_t_lt_δ : |-t| < δ := by rwa [abs_neg]
    have hv_prob : ∀ s : ℝ, |s| ≤ m → IsProbDist (g s) := fun s hs ↦ by
      rw [isProbDist_iff]
      refine ⟨fun x ↦ ?_, ?_⟩
      · have hs_le : -m ≤ s ∧ s ≤ m := abs_le.mp hs
        by_cases hx1 : x = x₁
        · rw [hx1]
          simp only [g, d, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
            Pi.single_eq_same, Pi.single_eq_of_ne hne.symm, sub_zero, mul_one]
          linarith
        · by_cases hx2 : x = x₂
          · rw [hx2]
            simp only [g, d, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
              Pi.single_eq_same, Pi.single_eq_of_ne hne, zero_sub, mul_neg, mul_one]
            linarith
          · simp only [g, d, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
              Pi.single_eq_of_ne hx1, Pi.single_eq_of_ne hx2, sub_zero, mul_zero, add_zero]
            exact hv_mem.1.nonneg x
      · simp only [g, d, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
          Finset.sum_pi_single' _ (1 : ℝ), Finset.mem_univ, ↓reduceIte, sub_self, mul_zero,
          add_zero, hv_mem.1.sum_eq_one]
    have hv1_mem : g t ∈ alphaLiftFeasibleSet P_SX hX α ε :=
      ⟨hv_prob t (by rw [abs_of_pos ht_pos]; exact ht_m),
        (hδ (by simpa [Real.dist_eq] using ht_lt_δ)).le⟩
    have hv2_mem : g (-t) ∈ alphaLiftFeasibleSet P_SX hX α ε :=
      ⟨hv_prob (-t) (by rw [abs_neg, abs_of_pos ht_pos]; exact ht_m),
        (hδ (by simpa [Real.dist_eq] using hneg_t_lt_δ)).le⟩
    have hmid : v ∈ openSegment ℝ (g t) (g (-t)) := by
      refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
      ext x
      simp [g]
      ring
    have heq_end := (mem_extremePoints_iff_left.mp hv).2 (g t) hv1_mem (g (-t)) hv2_mem hmid
    have hx1_eq := congrFun heq_end x₁
    simp only [g, d, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne hne.symm, sub_zero, mul_one] at hx1_eq
    linarith

/-- Every simplex vertex $\delta_x = \text{Pi.single } x\, 1$ lying in
$\mathcal{F}_\alpha^\varepsilon$ is an extreme point of $\mathcal{F}_\alpha^\varepsilon$. -/
theorem single_mem_extremePoints_alphaLiftFeasibleSet [Fintype X] [DecidableEq X]
    (P_SX : PMF (S × X)) (hX : ∀ x : X, marginalX P_SX x ≠ 0) (α : ℝ≥0∞) (ε : ℝ) {x : X}
    (hx : (Pi.single x (1 : ℝ)) ∈ alphaLiftFeasibleSet P_SX hX α ε) :
    (Pi.single x (1 : ℝ)) ∈ (alphaLiftFeasibleSet P_SX hX α ε).extremePoints ℝ := by
  refine mem_extremePoints_iff_left.mpr ⟨hx, fun v₁ hv₁ v₂ hv₂ hseg ↦ ?_⟩
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
  ext z
  by_cases hz : z = x
  · rw [hz, Pi.single_eq_same]
    have h0 : ∀ y : X, y ≠ x → v₁ y = 0 := fun y hy ↦ by
      have hcomb_y := congrFun hcomb y
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hy] at hcomb_y
      have hn1 : 0 ≤ a * v₁ y := mul_nonneg ha.le (hv₁.1.nonneg y)
      have hn2 : 0 ≤ b * v₂ y := mul_nonneg hb.le (hv₂.1.nonneg y)
      have hav : a * v₁ y = 0 := by linarith
      exact (mul_eq_zero.mp hav).resolve_left ha.ne'
    rw [← hv₁.1.sum_eq_one, Finset.sum_eq_single x]
    · intro y _ hy; exact h0 y hy
    · intro h; exact False.elim (h (Finset.mem_univ x))
  · have hcomb_z := congrFun hcomb z
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hz] at hcomb_z
    have hn1 : 0 ≤ a * v₁ z := mul_nonneg ha.le (hv₁.1.nonneg z)
    have hn2 : 0 ≤ b * v₂ z := mul_nonneg hb.le (hv₂.1.nonneg z)
    have hav : a * v₁ z = 0 := by linarith
    rw [Pi.single_eq_of_ne hz]
    exact (mul_eq_zero.mp hav).resolve_left ha.ne'

/-- When $e^\varepsilon$ is strictly smaller than every input vertex $\alpha$-lift
$\ell_\alpha(P_{S|X=x} \Vert P_S)$, every extreme point of $\mathcal{F}_\alpha^\varepsilon$
satisfies $\ell_\alpha(P_{S|X}\mathbf{V} \Vert P_S) = e^\varepsilon$, so
$\mathrm{ext}(\mathcal{F}_\alpha^\varepsilon) = \mathcal{E}_\alpha^\varepsilon$. -/
theorem extremePoints_alphaLiftFeasibleSet_eq_extremal [Finite S] [Fintype X] [DecidableEq X]
    (P_SX : PMF (S × X)) (hX : ∀ x : X, marginalX P_SX x ≠ 0) {α : ℝ≥0∞} (hα : 1 ≤ α) {ε : ℝ}
    (hlt : ∀ x : X, Real.exp ε < alphaLiftOfVec P_SX hX α (Pi.single x 1)) :
    (alphaLiftFeasibleSet P_SX hX α ε).extremePoints ℝ = alphaLiftExtremalSet P_SX hX α ε := by
  refine Subset.antisymm (fun v hv ↦ ?_) Set.inter_subset_left
  rcases extremePoints_alphaLiftFeasibleSet_subset P_SX hX hα ε hv with hmem | ⟨x, rfl⟩
  · exact hmem
  · exact False.elim ((lt_irrefl _ ((extremePoints_subset hv).2.trans_lt (hlt x))))

end FeasibleAndExtremalSets

/-! ### Minkowski–Carathéodory optimal attainment for $\alpha \in (1, \infty]$ -/

section AlphaLiftOptimum

variable {S X : Type*}

private def sumFirstLin (X : Type*) [Fintype X] : ((X → ℝ) × ℝ) →ₗ[ℝ] ℝ where
  toFun p := ∑ x : X, p.1 x
  map_add' p q := by simp [Finset.sum_add_distrib]
  map_smul' c p := by simp [Finset.mul_sum]

private lemma sumFirst_ker_finrank [Fintype X] [Nonempty X] :
    Module.finrank ℝ (LinearMap.ker (sumFirstLin X)) = Fintype.card X := by
  classical
  have hsurj : LinearMap.range (sumFirstLin X) = ⊤ := by
    rw [eq_top_iff]
    intro r _
    obtain ⟨x₀⟩ := ‹Nonempty X›
    refine ⟨(Pi.single x₀ r, 0), ?_⟩
    simp [sumFirstLin]
  have hrk := LinearMap.finrank_range_add_finrank_ker (sumFirstLin X)
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_prod, Module.finrank_pi,
    Module.finrank_self] at hrk
  omega

/-- **Optimal $\alpha$-lift PUT attainment (`V2.tex`, Equation (20), lines 310–320)**: for any
joint source $P_{SX}$ with full $X$-support, any order $\alpha \in (1, \infty]$, and any budget
$\varepsilon \ge 0$, there exists a finite $(\varepsilon, \alpha)$-lift private mechanism
$M^\star : \mathcal{X} \to \mathrm{PMF}(\mathrm{Fin}\,k)$ satisfying:
1. $0 < k \le |\mathcal{X}| + 1$,
2. every active posterior $P_{X|Y=y}$ is an extreme point of $\mathcal{F}_\alpha^\varepsilon$
   (hence either satisfies $\ell_\alpha(P_{S|Y=y} \Vert P_S) = e^\varepsilon$ or is $\delta_x$),
3. $M^\star$ maximizes $I(X; Y)$ over all finite mechanisms satisfying $(\varepsilon, \alpha)$-lift
   privacy. -/
theorem exists_alphaLift_put_optimal_extremePoints [Fintype S] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) {α : ℝ≥0∞} (hα : 1 < α) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ (k : ℕ) (MOpt : DiscreteChannel X (Fin k)),
      0 < k ∧ k ≤ Fintype.card X + 1 ∧
      IsAlphaLiftPrivate P_SX α ε MOpt ∧
      (∀ (y : Fin k) (hy : marginalY P_SX MOpt y ≠ 0),
        (condXGivenY P_SX MOpt y hy).toProbDist ∈
          (alphaLiftFeasibleSet P_SX hX α ε).extremePoints ℝ) ∧
      (∀ {Y' : Type*} [Fintype Y'] (M' : DiscreteChannel X Y'),
        IsAlphaLiftPrivate P_SX α ε M' →
          channelMutualInfoNat (marginalX P_SX) M' ≤
            channelMutualInfoNat (marginalX P_SX) MOpt) := by
  classical
  let _ : Nonempty X := (marginalX P_SX).support_nonempty.nonempty
  let F := alphaLiftFeasibleSet P_SX hX α ε
  have hF_conv : Convex ℝ F := convex_alphaLiftFeasibleSet P_SX hX hα.le ε
  have hF_comp : IsCompact F := isCompact_alphaLiftFeasibleSet P_SX hX hα.le ε
  have hF_px : (marginalX P_SX).toProbDist ∈ F :=
    marginalX_mem_alphaLiftFeasibleSet P_SX hX hα hε
  let φ : (X → ℝ) → (X → ℝ) × ℝ := fun v ↦ (v, entropyVec v)
  have hφ_cont : Continuous φ := continuous_id.prodMk continuous_entropyVec
  let K : Set ((X → ℝ) × ℝ) := φ '' F
  have hK_comp : IsCompact K := hF_comp.image hφ_cont
  let C : Set ((X → ℝ) × ℝ) := convexHull ℝ K
  have hC_comp : IsCompact C := hK_comp.convexHull
  have hC_conv : Convex ℝ C := convex_convexHull ℝ K
  let px : X → ℝ := (marginalX P_SX).toProbDist
  let S_X : Set ℝ := {t : ℝ | (px, t) ∈ C}
  have hSX_img : S_X = Prod.snd '' (C ∩ {p : (X → ℝ) × ℝ | p.1 = px}) := by
    ext t
    simp only [S_X, Set.mem_ofPred_eq, Set.mem_image, Set.mem_inter_iff]
    refine ⟨fun ht ↦ ⟨(px, t), ⟨ht, rfl⟩, rfl⟩, ?_⟩
    rintro ⟨⟨u, s⟩, ⟨huC, hu⟩, rfl⟩
    obtain rfl : u = px := hu
    exact huC
  have hSX_comp : IsCompact S_X := by
    rw [hSX_img]
    exact (hC_comp.inter_right (isClosed_eq continuous_fst continuous_const)).image continuous_snd
  have hSX_ne : S_X.Nonempty :=
    ⟨entropyVec px, subset_convexHull ℝ K ⟨px, hF_px, rfl⟩⟩
  let tOpt : ℝ := sInf S_X
  have htOpt_mem : tOpt ∈ S_X := hSX_comp.sInf_mem hSX_ne
  have htOpt_le : ∀ t ∈ S_X, tOpt ≤ t := fun t ht ↦ csInf_le hSX_comp.bddBelow ht
  have hpx_tOpt_C : (px, tOpt) ∈ convexHull ℝ K := htOpt_mem
  rw [mem_convexHull_iff_exists_fintype] at hpx_tOpt_C
  obtain ⟨ι₀, _, w₀, z₀, hw₀_nn, hw₀_sum, hz₀_mem, hcomb₀⟩ := hpx_tOpt_C
  have hv₀_mem : ∀ i : ι₀, (z₀ i).1 ∈ convexHull ℝ (F.extremePoints ℝ) := fun i ↦ by
    rw [convexHull_extremePoints_alphaLiftFeasibleSet P_SX hX hα.le ε]
    obtain ⟨v, hvF, hvz⟩ := hz₀_mem i
    rw [← hvz]
    exact hvF
  have hdec₀ : ∀ i : ι₀, ∃ (k : ℕ) (lam : Fin k → ℝ) (eᵢ : Fin k → X → ℝ),
      (∀ j, 0 ≤ lam j) ∧ ∑ j, lam j = 1 ∧ (∀ j, eᵢ j ∈ F.extremePoints ℝ) ∧
        ∑ j, lam j • eᵢ j = (z₀ i).1 := fun i ↦ by
    obtain ⟨m, _, lam, eᵢ, h1, h2, h3, h4⟩ := mem_convexHull_iff_exists_fintype.mp (hv₀_mem i)
    let e := Fintype.equivFin m
    refine ⟨Fintype.card m, lam ∘ e.symm, eᵢ ∘ e.symm, fun j ↦ h1 _, ?_, fun j ↦ h3 _, ?_⟩
    · simpa [Function.comp_def] using (e.symm.sum_comp lam).trans h2
    · simpa [Function.comp_def] using (e.symm.sum_comp (fun j ↦ lam j • eᵢ j)).trans h4
  choose k lam eᵢ hlam_nn hlam_sum he_mem he_sum using hdec₀
  let W : (Σ i : ι₀, Fin (k i)) → ℝ := fun p ↦ w₀ p.1 * lam p.1 p.2
  let E_pt : (Σ i : ι₀, Fin (k i)) → (X → ℝ) × ℝ := fun p ↦ φ (eᵢ p.1 p.2)
  have hW_nn : ∀ p : Σ i : ι₀, Fin (k i), 0 ≤ W p :=
    fun p ↦ mul_nonneg (hw₀_nn p.1) (hlam_nn p.1 p.2)
  have hW_sum : ∑ p : Σ i : ι₀, Fin (k i), W p = 1 := by
    rw [Fintype.sum_sigma]
    simp_rw [W, ← Finset.mul_sum, hlam_sum, mul_one, hw₀_sum]
  have hE_mem : ∀ p : Σ i : ι₀, Fin (k i), E_pt p ∈ φ '' (F.extremePoints ℝ) := fun p ↦
    ⟨eᵢ p.1 p.2, he_mem p.1 p.2, rfl⟩
  have hE_fst : ∑ p : Σ i : ι₀, Fin (k i), W p • (E_pt p).1 = px := by
    have hfst := congrArg Prod.fst hcomb₀
    rw [Prod.fst_sum] at hfst
    rw [Fintype.sum_sigma]
    have hinner : ∀ i : ι₀,
        ∑ j : Fin (k i), (w₀ i * lam i j) • eᵢ i j = w₀ i • (z₀ i).1 := fun i ↦ by
      simp_rw [mul_smul, ← Finset.smul_sum, he_sum i]
    simpa [W, E_pt, φ, hinner] using hfst
  let t' : ℝ := ∑ p : Σ i : ι₀, Fin (k i), W p * entropyVec (eᵢ p.1 p.2)
  have ht'_le : t' ≤ tOpt := by
    have htOpt_eq : ∑ i : ι₀, w₀ i * entropyVec (z₀ i).1 = tOpt := by
      have hsnd := congrArg Prod.snd hcomb₀
      rw [Prod.snd_sum] at hsnd
      have hval : ∀ i : ι₀, (z₀ i).2 = entropyVec (z₀ i).1 := fun i ↦ by
        obtain ⟨v, _, hvz⟩ := hz₀_mem i
        simp [← hvz, φ]
      simpa [smul_eq_mul, hval] using hsnd
    have hconc : ∀ i : ι₀,
        ∑ j : Fin (k i), lam i j * entropyVec (eᵢ i j) ≤ entropyVec (z₀ i).1 := fun i ↦ by
      have hle := sum_mul_entropyVec_le_of_isProbDist
        (isProbDist_iff.mpr ⟨hlam_nn i, hlam_sum i⟩)
        (fun j ↦ (extremePoints_subset (he_mem i j)).1)
      have heq : (fun x : X ↦ ∑ j : Fin (k i), lam i j * eᵢ i j x) = (z₀ i).1 := by
        ext x
        simpa [Finset.sum_apply, smul_eq_mul] using congrFun (he_sum i) x
      rwa [heq] at hle
    calc
      t' = ∑ i : ι₀, w₀ i * ∑ j : Fin (k i), lam i j * entropyVec (eᵢ i j) := by
        dsimp only [t']
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_assoc]
      _ ≤ ∑ i : ι₀, w₀ i * entropyVec (z₀ i).1 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hconc i) (hw₀_nn i)
      _ = tOpt := htOpt_eq
  have ht'_mem_SX : t' ∈ S_X := by
    change (px, t') ∈ C
    have hcomb_E : (px, t') = ∑ p : Σ i : ι₀, Fin (k i), W p • E_pt p :=
      Prod.ext (by rw [Prod.fst_sum]; simpa using hE_fst.symm)
        (by rw [Prod.snd_sum]; simp [t', E_pt, φ, smul_eq_mul])
    rw [hcomb_E]
    exact hC_conv.sum_mem (fun p _ ↦ hW_nn p) hW_sum fun p _ ↦
      subset_convexHull ℝ K ⟨eᵢ p.1 p.2, extremePoints_subset (he_mem p.1 p.2), rfl⟩
  have ht'_eq : t' = tOpt := le_antisymm ht'_le (htOpt_le t' ht'_mem_SX)
  have hpx_tOpt_ext : (px, tOpt) ∈ convexHull ℝ (φ '' (F.extremePoints ℝ)) := by
    rw [← ht'_eq]
    have hcomb_E : (px, t') = ∑ p : Σ i : ι₀, Fin (k i), W p • E_pt p :=
      Prod.ext (by rw [Prod.fst_sum]; simpa using hE_fst.symm)
        (by rw [Prod.snd_sum]; simp [t', E_pt, φ, smul_eq_mul])
    rw [hcomb_E]
    exact (convex_convexHull ℝ _).sum_mem (fun p _ ↦ hW_nn p) hW_sum fun p _ ↦
      subset_convexHull ℝ _ (hE_mem p)
  rw [convexHull_eq_union] at hpx_tOpt_ext
  simp only [Set.mem_iUnion, exists_prop] at hpx_tOpt_ext
  obtain ⟨T, hT_sub, hT_aff, hT_mem⟩ := hpx_tOpt_ext
  have hT_card : T.card ≤ Fintype.card X + 1 := by
    have hL_one : ∀ p ∈ T, sumFirstLin X p = 1 := fun p hp ↦ by
      obtain ⟨v, hv_ext, hv_eq⟩ := hT_sub hp
      rw [← hv_eq]
      exact (extremePoints_subset hv_ext).1.sum_eq_one
    have hspan_le :
        vectorSpan ℝ (Set.range ((↑) : T → (X → ℝ) × ℝ)) ≤ LinearMap.ker (sumFirstLin X) := by
      rw [vectorSpan_def]
      refine Submodule.span_le.mpr ?_
      rintro d ⟨p, ⟨a, rfl⟩, q, ⟨b, rfl⟩, rfl⟩
      dsimp only
      rw [SetLike.mem_coe, LinearMap.mem_ker, vsub_eq_sub, map_sub, hL_one _ a.2,
        hL_one _ b.2, sub_self]
    have hcard_le := hT_aff.card_le_finrank_succ
    rw [Fintype.card_coe] at hcard_le
    refine hcard_le.trans (Nat.add_le_add_right ?_ 1)
    exact (Submodule.finrank_mono hspan_le).trans_eq sumFirst_ker_finrank
  rw [Finset.mem_convexHull'] at hT_mem
  obtain ⟨q_fun, hq_nn, hq_sum, hq_comb⟩ := hT_mem
  let q : T → ℝ := fun z ↦ q_fun z.1
  let V : T → X → ℝ := fun z ↦ z.1.1
  have hV_ext : ∀ z : T, V z ∈ F.extremePoints ℝ := fun z ↦ by
    obtain ⟨v, hv_ext, hv_eq⟩ := hT_sub z.2
    simpa [V, ← hv_eq, φ] using hv_ext
  have hV_prob : ∀ z : T, IsProbDist (V z) := fun z ↦ (extremePoints_subset (hV_ext z)).1
  have hV_priv : ∀ z : T, alphaLiftOfVec P_SX hX α (V z) ≤ Real.exp ε :=
    fun z ↦ (extremePoints_subset (hV_ext z)).2
  have hV_ent : ∀ z : T, z.1.2 = entropyVec (V z) := fun z ↦ by
    obtain ⟨v, _, hv_eq⟩ := hT_sub z.2
    simp [V, ← hv_eq, φ]
  have hq_feas : PoolLPFeasible P_SX V q := by
    refine ⟨⟨fun z ↦ hq_nn z.1 z.2, ?_⟩, fun x ↦ ?_⟩
    · have hs := Finset.sum_attach T (fun y ↦ q_fun y)
      simpa [q] using hs.trans hq_sum
    · have hfst := congrFun (congrArg Prod.fst hq_comb) x
      rw [Prod.fst_sum, Finset.sum_apply] at hfst
      have hs := Finset.sum_attach T (fun y ↦ q_fun y * y.1 x)
      simpa [q, V, px, PMF.toProbDist_apply] using hs.trans hfst
  have hobj_eq : poolLPObj V q = tOpt := by
    have hsnd := congrArg Prod.snd hq_comb
    rw [Prod.snd_sum] at hsnd
    have hs := Finset.sum_attach T (fun y ↦ q_fun y * y.2)
    simpa [poolLPObj_def, q, hV_ent] using hs.trans hsnd
  let M_raw := mechanismOfPoolLP P_SX hX V hV_prob q hq_feas
  have hne : Nonempty {z : T // 0 < q z} :=
    (outputPMFOfPoolLP q hq_feas).support_nonempty.nonempty
  let e := Fintype.equivFin {z : T // 0 < q z}
  let k := Fintype.card {z : T // 0 < q z}
  let MOpt : DiscreteChannel X (Fin k) := fun x ↦ (M_raw x).map e
  have hk_pos : 0 < k := Fintype.card_pos
  have hk_le : k ≤ Fintype.card X + 1 :=
    (Fintype.card_subtype_le (fun z : T ↦ 0 < q z)).trans ((Fintype.card_coe T).symm ▸ hT_card)
  have hpriv_raw : IsAlphaLiftPrivate P_SX α ε M_raw :=
    isAlphaLiftPrivate_mechanismOfPoolLP P_SX hX (zero_lt_one.trans hα) V hV_prob hV_priv q hq_feas
  have hpriv : IsAlphaLiftPrivate P_SX α ε MOpt :=
    isAlphaLiftPrivate_map_equiv P_SX α ε M_raw e hpriv_raw
  have hext : ∀ (y : Fin k) (hy : marginalY P_SX MOpt y ≠ 0),
      (condXGivenY P_SX MOpt y hy).toProbDist ∈ F.extremePoints ℝ := by
    intro y hy
    obtain ⟨hy_raw, hcond_eq⟩ := condXGivenY_map_equiv P_SX M_raw e y hy
    rw [hcond_eq]
    have hc : condXGivenY P_SX M_raw (e.symm y) hy_raw = (hV_prob (e.symm y).1).toPMF :=
      condXGivenY_mechanismOfPoolLP P_SX hX V hV_prob q hq_feas (e.symm y) hy_raw
    rw [hc, (hV_prob (e.symm y).1).toProbDist_toPMF]
    exact hV_ext (e.symm y).1
  refine ⟨k, MOpt, hk_pos, hk_le, hpriv, hext, fun {Y'} _ M' hM' ↦ ?_⟩
  let Y₀ := {y : Y' // marginalY P_SX M' y ≠ 0}
  have hsum_Y₀ : ∑ y : Y₀, (marginalY P_SX M' y.1).toReal = 1 := by
    have hbij : (∑ y : Y₀, (marginalY P_SX M' y.1).toReal) =
        ∑ y ∈ Finset.univ.filter (fun y : Y' ↦ marginalY P_SX M' y ≠ 0),
          (marginalY P_SX M' y).toReal :=
      Finset.sum_bij (fun y _ ↦ y.1)
        (fun y _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun y hy ↦ ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
        fun _ _ ↦ rfl
    rw [hbij, Finset.sum_filter]
    have hite :
        (∑ y : Y', if marginalY P_SX M' y ≠ 0 then (marginalY P_SX M' y).toReal else 0) =
          ∑ y : Y', (marginalY P_SX M' y).toReal :=
      Finset.sum_congr rfl fun y _ ↦ by
        split_ifs with hy
        · rfl
        · rw [not_not.mp hy, ENNReal.toReal_zero]
    rw [hite, (marginalY P_SX M').sum_toReal_eq_one]
  have hpost_mem : ∀ y : Y₀, φ (condXGivenY P_SX M' y.1 y.2).toProbDist ∈ K := fun y ↦ by
    refine ⟨(condXGivenY P_SX M' y.1 y.2).toProbDist,
      ⟨(condXGivenY P_SX M' y.1 y.2).isProbDist_toProbDist, ?_⟩, rfl⟩
    rw [alphaLiftOfVec_eq_alphaLift_isProbDist P_SX hX (zero_lt_one.trans hα)
        (condXGivenY P_SX M' y.1 y.2).isProbDist_toProbDist,
      PMF.toPMF_toProbDist, ← condSGivenY_eq_channelOutputPMF P_SX hX M' y.1 y.2]
    exact hM' y.1 y.2
  have hmix_fst : ∑ y : Y₀, (marginalY P_SX M' y.1).toReal •
      (condXGivenY P_SX M' y.1 y.2).toProbDist = px := by
    ext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, px, PMF.toProbDist_apply,
      toReal_condXGivenY_apply]
    have hterm : ∀ y : Y₀, (marginalY P_SX M' y.1).toReal *
        ((marginalX P_SX x).toReal * (M' x y.1).toReal / (marginalY P_SX M' y.1).toReal) =
          (marginalX P_SX x).toReal * (M' x y.1).toReal := fun y ↦ by
      have hy_pos : 0 < (marginalY P_SX M' y.1).toReal :=
        ENNReal.toReal_pos y.2 ((marginalY P_SX M').apply_ne_top y.1)
      field_simp [hy_pos.ne']
    simp_rw [hterm, ← Finset.mul_sum]
    have hsub : ∑ y : Y₀, (M' x y.1).toReal = ∑ y : Y', (M' x y).toReal := by
      have hbij : (∑ y : Y₀, (M' x y.1).toReal) =
          ∑ y ∈ Finset.univ.filter (fun y : Y' ↦ marginalY P_SX M' y ≠ 0), (M' x y).toReal :=
        Finset.sum_bij (fun y _ ↦ y.1)
          (fun y _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun y hy ↦ ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
          fun _ _ ↦ rfl
      rw [hbij, Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs with hy0
      · rfl
      · have hy0' : marginalY P_SX M' y = 0 := not_not.mp hy0
        have hle : marginalX P_SX x * M' x y ≤ marginalY P_SX M' y := by
          rw [marginalY_apply]
          exact Finset.single_le_sum (f := fun x' : X ↦ marginalX P_SX x' * M' x' y)
            (fun _ _ ↦ zero_le) (Finset.mem_univ x)
        have hprod0 : marginalX P_SX x * M' x y = 0 := le_antisymm (hle.trans_eq hy0') zero_le
        have hM0 : M' x y = 0 := (mul_eq_zero.mp hprod0).resolve_left (hX x)
        rw [hM0, ENNReal.toReal_zero]
    rw [hsub, (M' x).sum_toReal_eq_one, mul_one]
  let h_cond : ℝ := ∑ y : Y₀, (marginalY P_SX M' y.1).toReal *
    pmfShannonEntropyReal (condXGivenY P_SX M' y.1 y.2)
  have hmem_C : (px, h_cond) ∈ C := by
    have heq : (px, h_cond) =
        ∑ y : Y₀, (marginalY P_SX M' y.1).toReal •
          φ (condXGivenY P_SX M' y.1 y.2).toProbDist :=
      Prod.ext (by rw [Prod.fst_sum]; simpa using hmix_fst.symm)
        (by rw [Prod.snd_sum]; simp [h_cond, φ, smul_eq_mul])
    rw [heq]
    exact hC_conv.sum_mem (fun _ _ ↦ ENNReal.toReal_nonneg) hsum_Y₀ fun y _ ↦
      subset_convexHull ℝ K (hpost_mem y)
  have ht_le : tOpt ≤ h_cond := htOpt_le h_cond hmem_C
  have hmi_opt : channelMutualInfoNat (marginalX P_SX) MOpt =
      pmfShannonEntropyReal (marginalX P_SX) - tOpt := by
    rw [channelMutualInfoNat_map_equiv, channelMutualInfoNat_mechanismOfPoolLP, hobj_eq]
  have hcond_eq : h_cond = ∑ y : Y', if hy : marginalY P_SX M' y ≠ 0 then
      (marginalY P_SX M' y).toReal * pmfShannonEntropyReal (condXGivenY P_SX M' y hy)
    else 0 := by
    have hbij : h_cond = ∑ y ∈ Finset.univ.filter (fun y : Y' ↦ marginalY P_SX M' y ≠ 0),
        if hy : marginalY P_SX M' y ≠ 0 then
          (marginalY P_SX M' y).toReal * pmfShannonEntropyReal (condXGivenY P_SX M' y hy)
        else 0 :=
      Finset.sum_bij (fun y _ ↦ y.1)
        (fun y _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun y hy ↦ ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
        fun y _ ↦ by rw [dite_eq_left y.2]
    rw [hbij]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun y _ hy ↦ ?_
    have hy0 : ¬ marginalY P_SX M' y ≠ 0 := fun hne ↦
      hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hne⟩)
    rw [dite_eq_right hy0]
  rw [channelMutualInfoNat_eq_sub_condEntropy, ← hcond_eq, hmi_opt]
  linarith

/-- Monotonicity of optimal privacy-utility tradeoff mutual information: decreasing $\alpha$
and increasing $\varepsilon$ yields non-decreasing optimal utility (`V2.tex`, line 378). -/
theorem channelMutualInfoNat_optimal_mono [Fintype S] [Fintype X] (P_SX : PMF (S × X))
    {α₁ α₂ : ℝ≥0∞} {ε₁ ε₂ : ℝ} (hα₂ : 1 < α₂) (hα : α₂ ≤ α₁) (hε : ε₁ ≤ ε₂)
    {Y₁ : Type*} {Y₂ : Type*} [Fintype Y₁] [Fintype Y₂]
    (M₁ : DiscreteChannel X Y₁) (hM₁_priv : IsAlphaLiftPrivate P_SX α₁ ε₁ M₁)
    (M₂ : DiscreteChannel X Y₂)
    (hM₂_opt : ∀ (M' : DiscreteChannel X Y₁),
      IsAlphaLiftPrivate P_SX α₂ ε₂ M' →
        channelMutualInfoNat (marginalX P_SX) M' ≤ channelMutualInfoNat (marginalX P_SX) M₂) :
    channelMutualInfoNat (marginalX P_SX) M₁ ≤ channelMutualInfoNat (marginalX P_SX) M₂ :=
  hM₂_opt M₁ ((hM₁_priv.mono_alpha hα₂ hα).mono_eps hε)

/-- For $\varepsilon \ge \varepsilon_\alpha^{\max}$, the noiseless channel `PMF.pure` is
$(\varepsilon, \alpha)$-lift private and attains the maximum possible mutual information
$H(X)$ (`V2.tex`, Proposition 2 and line 410). -/
theorem channelMutualInfoNat_pure_optimal_of_epsMax_le [Fintype S] [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) {α : ℝ≥0∞} (hα : 1 < α) {ε : ℝ}
    (hε : epsMax P_SX hX α ≤ ε) :
    IsAlphaLiftPrivate P_SX α ε (PMF.pure : DiscreteChannel X X) ∧
      channelMutualInfoNat (marginalX P_SX) (PMF.pure : DiscreteChannel X X) =
        pmfShannonEntropyReal (marginalX P_SX) :=
  ⟨(isAlphaLiftPrivate_epsMax P_SX hX hα PMF.pure).mono_eps hε,
    channelMutualInfoNat_idChannel (marginalX P_SX)⟩

end AlphaLiftOptimum

end Papers.arxiv_2406_06990

end
