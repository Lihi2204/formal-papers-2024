module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nira Dyn, Elza Farkhi, and Alona Mokhov,
   "Metrically differentiable set-valued functions and their local linear approximants",
   arXiv:2403.02858 (v1), https://arxiv.org/abs/2403.02858. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import Papers.arxiv_2403_02858.DividedDifferences

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Local Metric Linear Approximants and Metric $\alpha$-Differentiability

Local metric linear approximants of univariate multifunctions into
`TopologicalSpace.NonemptyCompacts E`, uniform anchored and unanchored $o(|x - x_0|)$ first-order
error estimates, one-sided and two-sided metric $\alpha$-differentiability and strong metric
differentiability ($\alpha = 1$), metric $\alpha$-differentiability of singleton multifunctions
from real functions with Hölder continuous derivatives, order $1 + \alpha$ and $O(|x - x_0|^2)$
Hausdorff approximation bounds, and transport across real linear isometries.

## Main declarations

- `SetValuedMap.rightLocalLinearApproxAnchored`, `SetValuedMap.leftLocalLinearApproxAnchored`,
  `SetValuedMap.localLinearApproxAnchored`: anchored local metric linear approximants
  $L^M_\pm F|_{y_0}(x)$ and $L^M F|_{y_0}(x)$ in `NonemptyCompacts E`.
- `SetValuedMap.rightLocalLinearApproxSet`, `SetValuedMap.leftLocalLinearApproxSet`,
  `SetValuedMap.localLinearApproxSet`, `SetValuedMap.isCompact_rightLocalLinearApproxSet`,
  `SetValuedMap.isCompact_leftLocalLinearApproxSet`, `SetValuedMap.isCompact_localLinearApproxSet`,
  `SetValuedMap.rightLocalLinearApprox`, `SetValuedMap.leftLocalLinearApprox`,
  `SetValuedMap.localLinearApprox`: unanchored local metric linear approximants $L^M_\pm F(x)$ and
  $L^M F(x)$, compactness, and base-point identities $L^M_\pm F(x_0) = L^M F(x_0) = F(x_0)$.
- `SetValuedMap.eventually_bddAbove_localLinearApproxAnchored_error`,
  `SetValuedMap.IsMetricallyDiffAt.isLittleO_sSup_localLinearApproxAnchored`,
  `SetValuedMap.IsMetricallyDiffAt.isLittleO_hausdorffDist_localLinearApproxSet`,
  `SetValuedMap.IsMetricallyDiffAt.isLittleO_dist_localLinearApprox`,
  `SetValuedMap.IsRightMetricallyDiffAt.isLittleO_dist_rightLocalLinearApprox`: uniform anchored and
  unanchored $o(|x - x_0|)$ first-order error estimates and right-directive specialization.
- `SetValuedMap.IsRightMetricallyAlphaDiffAt`, `SetValuedMap.IsLeftMetricallyAlphaDiffAt`,
  `SetValuedMap.IsMetricallyAlphaDiffAt`, `SetValuedMap.IsStronglyRightMetricallyDiffAt`,
  `SetValuedMap.IsStronglyLeftMetricallyDiffAt`, `SetValuedMap.IsStronglyMetricallyDiffAt`:
  metric $\alpha$-differentiability and strong metric differentiability.
- `SetValuedMap.isMetricallyAlphaDiffAt_singleton_of_holder_deriv`,
  `SetValuedMap.isMetricallyAlphaDiffAt_singleton_of_holderOnWith_deriv`: Hölder-derivative
  criterion for singleton multifunctions on $\mathbb{R}$.
- `SetValuedMap.hausdorffDist_localLinearApproxSet_le_mul_rpow`,
  `SetValuedMap.dist_localLinearApprox_le_mul_rpow`,
  `SetValuedMap.IsMetricallyAlphaDiffAt.exists_dist_localLinearApprox_le`,
  `SetValuedMap.IsStronglyMetricallyDiffAt.isBigO_dist_localLinearApprox`: order $1 + \alpha$ and
  quadratic $O(|x - x_0|^2)$ Hausdorff approximation bounds.

## Source correspondence

- `arXiv:2403.02858v1`, Section 4 (lines 632--746; Example `\label{example_StronglyMetrDif}` appears
  in `StrongExample`): `\label{def_MLA}`, `\label{prop:metrLA}`, `\label{def:unifMD}`, Hölder
  remark (lines 709--712), `\label{th:order_LM}`, `\label{corol_1}`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2403_02858.SetValuedMap

/-! ### Anchored and set-level local metric linear approximants -/

section LocalLinearApproxSet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The right local metric linear approximant
$L^M_+ F|_{y_0}(x) = \{y_0\} + (x - x_0) D^M_+ F(x_0)|_{y_0}$ of `F` at `x₀` anchored at `y₀`. -/
def rightLocalLinearApproxAnchored (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) (y₀ : E) (x : ℝ) :
    NonemptyCompacts E :=
  {y₀} + (x - x₀) • rightMetricDerivAnchored F x₀ y₀

theorem rightLocalLinearApproxAnchored_def (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) (y₀ : E)
    (x : ℝ) : rightLocalLinearApproxAnchored F x₀ y₀ x =
      {y₀} + (x - x₀) • rightMetricDerivAnchored F x₀ y₀ := rfl

@[simp, norm_cast]
theorem coe_rightLocalLinearApproxAnchored (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) (y₀ : E)
    (x : ℝ) : (rightLocalLinearApproxAnchored F x₀ y₀ x : Set E) =
      ({y₀} : Set E) + (x - x₀) • (rightMetricDerivAnchored F x₀ y₀ : Set E) := rfl

@[simp, grind =]
theorem mem_rightLocalLinearApproxAnchored_iff {F : ℝ → NonemptyCompacts E} {x₀ : ℝ} {y₀ : E}
    {x : ℝ} {z : E} : z ∈ rightLocalLinearApproxAnchored F x₀ y₀ x ↔
      ∃ v ∈ rightMetricDerivAnchored F x₀ y₀, y₀ + (x - x₀) • v = z := by
  simp only [rightLocalLinearApproxAnchored_def, mem_add_nonemptyCompacts_iff,
    NonemptyCompacts.mem_singleton, mem_smul_nonemptyCompacts_iff]
  constructor
  · rintro ⟨_, rfl, _, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩; exact ⟨y₀, rfl, (x - x₀) • v, ⟨v, hv, rfl⟩, rfl⟩

@[simp]
theorem rightLocalLinearApproxAnchored_self (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) (y₀ : E) :
    rightLocalLinearApproxAnchored F x₀ y₀ x₀ = {y₀} := by
  rw [rightLocalLinearApproxAnchored_def, sub_self, zero_smul_nonemptyCompacts,
    add_zero_nonemptyCompacts]

/-- The left local metric linear approximant
$L^M_- F|_{y_0}(x) = \{y_0\} + (x - x_0) D^M_- F(x_0)|_{y_0}$ of `F` at `x₀` anchored at `y₀`. -/
def leftLocalLinearApproxAnchored (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) (y₀ : E) (x : ℝ) :
    NonemptyCompacts E :=
  {y₀} + (x - x₀) • leftMetricDerivAnchored F x₀ y₀

theorem leftLocalLinearApproxAnchored_def (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) (y₀ : E)
    (x : ℝ) : leftLocalLinearApproxAnchored F x₀ y₀ x =
      {y₀} + (x - x₀) • leftMetricDerivAnchored F x₀ y₀ := rfl

@[simp, norm_cast]
theorem coe_leftLocalLinearApproxAnchored (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) (y₀ : E)
    (x : ℝ) : (leftLocalLinearApproxAnchored F x₀ y₀ x : Set E) =
      ({y₀} : Set E) + (x - x₀) • (leftMetricDerivAnchored F x₀ y₀ : Set E) := rfl

@[simp, grind =]
theorem mem_leftLocalLinearApproxAnchored_iff {F : ℝ → NonemptyCompacts E} {x₀ : ℝ} {y₀ : E}
    {x : ℝ} {z : E} : z ∈ leftLocalLinearApproxAnchored F x₀ y₀ x ↔
      ∃ v ∈ leftMetricDerivAnchored F x₀ y₀, y₀ + (x - x₀) • v = z := by
  simp only [leftLocalLinearApproxAnchored_def, mem_add_nonemptyCompacts_iff,
    NonemptyCompacts.mem_singleton, mem_smul_nonemptyCompacts_iff]
  constructor
  · rintro ⟨_, rfl, _, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩; exact ⟨y₀, rfl, (x - x₀) • v, ⟨v, hv, rfl⟩, rfl⟩

@[simp]
theorem leftLocalLinearApproxAnchored_self (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) (y₀ : E) :
    leftLocalLinearApproxAnchored F x₀ y₀ x₀ = {y₀} := by
  rw [leftLocalLinearApproxAnchored_def, sub_self, zero_smul_nonemptyCompacts,
    add_zero_nonemptyCompacts]

/-- The two-sided local metric linear approximant $L^M F|_{y_0}(x)$ of `F` at `x₀` anchored at
`y₀`. -/
def localLinearApproxAnchored (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) (y₀ : E) (x : ℝ) :
    NonemptyCompacts E :=
  @dite _ (x₀ ≤ x) (Classical.propDecidable _)
    (fun _ ↦ rightLocalLinearApproxAnchored F x₀ y₀ x)
    (fun _ ↦ leftLocalLinearApproxAnchored F x₀ y₀ x)

theorem localLinearApproxAnchored_def (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) (y₀ : E) (x : ℝ) :
    localLinearApproxAnchored F x₀ y₀ x = @dite _ (x₀ ≤ x) (Classical.propDecidable _)
      (fun _ ↦ rightLocalLinearApproxAnchored F x₀ y₀ x)
      (fun _ ↦ leftLocalLinearApproxAnchored F x₀ y₀ x) := rfl

/-- Right branch of `localLinearApproxAnchored` for `x₀ ≤ x`. -/
theorem localLinearApproxAnchored_of_le {F : ℝ → NonemptyCompacts E} {x₀ : ℝ} {y₀ : E} {x : ℝ}
    (hx : x₀ ≤ x) : localLinearApproxAnchored F x₀ y₀ x =
      rightLocalLinearApproxAnchored F x₀ y₀ x := by
  rw [localLinearApproxAnchored_def, dite_eq_left hx]

/-- Left branch of `localLinearApproxAnchored` for `x < x₀`. -/
theorem localLinearApproxAnchored_of_lt {F : ℝ → NonemptyCompacts E} {x₀ : ℝ} {y₀ : E} {x : ℝ}
    (hx : x < x₀) : localLinearApproxAnchored F x₀ y₀ x =
      leftLocalLinearApproxAnchored F x₀ y₀ x := by
  rw [localLinearApproxAnchored_def, dite_eq_right hx.not_ge]

@[simp]
theorem localLinearApproxAnchored_self (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) (y₀ : E) :
    localLinearApproxAnchored F x₀ y₀ x₀ = {y₀} := by
  rw [localLinearApproxAnchored_of_le le_rfl, rightLocalLinearApproxAnchored_self]

/-- The unanchored right local metric linear approximant
$L^M_+ F(x) = \bigcup_{y \in F(x_0)} L^M_+ F|_y(x)$ at the `Set` level. -/
def rightLocalLinearApproxSet (F : ℝ → NonemptyCompacts E) (x₀ x : ℝ) : Set E :=
  ⋃ y ∈ (F x₀ : Set E), (rightLocalLinearApproxAnchored F x₀ y x : Set E)

theorem rightLocalLinearApproxSet_def (F : ℝ → NonemptyCompacts E) (x₀ x : ℝ) :
    rightLocalLinearApproxSet F x₀ x =
      ⋃ y ∈ (F x₀ : Set E), (rightLocalLinearApproxAnchored F x₀ y x : Set E) := rfl

@[simp, grind =]
theorem mem_rightLocalLinearApproxSet_iff {F : ℝ → NonemptyCompacts E} {x₀ x : ℝ} {z : E} :
    z ∈ rightLocalLinearApproxSet F x₀ x ↔
      ∃ y ∈ F x₀, z ∈ rightLocalLinearApproxAnchored F x₀ y x := by
  simp only [rightLocalLinearApproxSet_def, mem_iUnion₂, SetLike.mem_coe, exists_prop]

/-- `rightLocalLinearApproxSet F x₀ x` is nonempty. -/
theorem rightLocalLinearApproxSet_nonempty (F : ℝ → NonemptyCompacts E) (x₀ x : ℝ) :
    (rightLocalLinearApproxSet F x₀ x).Nonempty :=
  let ⟨y, hy⟩ := (F x₀).nonempty; let ⟨z, hz⟩ := (rightLocalLinearApproxAnchored F x₀ y x).nonempty
  ⟨z, mem_rightLocalLinearApproxSet_iff.mpr ⟨y, hy, hz⟩⟩

@[simp]
theorem rightLocalLinearApproxSet_self (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) :
    rightLocalLinearApproxSet F x₀ x₀ = F x₀ := by
  ext z; simp [rightLocalLinearApproxSet_def]

/-- The unanchored left local metric linear approximant
$L^M_- F(x) = \bigcup_{y \in F(x_0)} L^M_- F|_y(x)$ at the `Set` level. -/
def leftLocalLinearApproxSet (F : ℝ → NonemptyCompacts E) (x₀ x : ℝ) : Set E :=
  ⋃ y ∈ (F x₀ : Set E), (leftLocalLinearApproxAnchored F x₀ y x : Set E)

theorem leftLocalLinearApproxSet_def (F : ℝ → NonemptyCompacts E) (x₀ x : ℝ) :
    leftLocalLinearApproxSet F x₀ x =
      ⋃ y ∈ (F x₀ : Set E), (leftLocalLinearApproxAnchored F x₀ y x : Set E) := rfl

@[simp, grind =]
theorem mem_leftLocalLinearApproxSet_iff {F : ℝ → NonemptyCompacts E} {x₀ x : ℝ} {z : E} :
    z ∈ leftLocalLinearApproxSet F x₀ x ↔
      ∃ y ∈ F x₀, z ∈ leftLocalLinearApproxAnchored F x₀ y x := by
  simp only [leftLocalLinearApproxSet_def, mem_iUnion₂, SetLike.mem_coe, exists_prop]

/-- `leftLocalLinearApproxSet F x₀ x` is nonempty. -/
theorem leftLocalLinearApproxSet_nonempty (F : ℝ → NonemptyCompacts E) (x₀ x : ℝ) :
    (leftLocalLinearApproxSet F x₀ x).Nonempty :=
  let ⟨y, hy⟩ := (F x₀).nonempty; let ⟨z, hz⟩ := (leftLocalLinearApproxAnchored F x₀ y x).nonempty
  ⟨z, mem_leftLocalLinearApproxSet_iff.mpr ⟨y, hy, hz⟩⟩

@[simp]
theorem leftLocalLinearApproxSet_self (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) :
    leftLocalLinearApproxSet F x₀ x₀ = F x₀ := by
  ext z; simp [leftLocalLinearApproxSet_def]

/-- The unanchored two-sided local metric linear approximant $L^M F(x)$ at the `Set` level. -/
def localLinearApproxSet (F : ℝ → NonemptyCompacts E) (x₀ x : ℝ) : Set E :=
  @dite _ (x₀ ≤ x) (Classical.propDecidable _)
    (fun _ ↦ rightLocalLinearApproxSet F x₀ x)
    (fun _ ↦ leftLocalLinearApproxSet F x₀ x)

theorem localLinearApproxSet_def (F : ℝ → NonemptyCompacts E) (x₀ x : ℝ) :
    localLinearApproxSet F x₀ x = @dite _ (x₀ ≤ x) (Classical.propDecidable _)
      (fun _ ↦ rightLocalLinearApproxSet F x₀ x)
      (fun _ ↦ leftLocalLinearApproxSet F x₀ x) := rfl

/-- Right branch of `localLinearApproxSet` for `x₀ ≤ x`. -/
theorem localLinearApproxSet_of_le {F : ℝ → NonemptyCompacts E} {x₀ x : ℝ} (hx : x₀ ≤ x) :
    localLinearApproxSet F x₀ x = rightLocalLinearApproxSet F x₀ x := by
  rw [localLinearApproxSet_def, dite_eq_left hx]

/-- Left branch of `localLinearApproxSet` for `x < x₀`. -/
theorem localLinearApproxSet_of_lt {F : ℝ → NonemptyCompacts E} {x₀ x : ℝ} (hx : x < x₀) :
    localLinearApproxSet F x₀ x = leftLocalLinearApproxSet F x₀ x := by
  rw [localLinearApproxSet_def, dite_eq_right hx.not_ge]

/-- Union representation $L^M F(x) = \bigcup_{y \in F(x_0)} L^M F|_y(x)$ at the `Set` level. -/
theorem localLinearApproxSet_eq_biUnion (F : ℝ → NonemptyCompacts E) (x₀ x : ℝ) :
    localLinearApproxSet F x₀ x =
      ⋃ y ∈ (F x₀ : Set E), (localLinearApproxAnchored F x₀ y x : Set E) := by
  classical
  by_cases hx : x₀ ≤ x
  · rw [localLinearApproxSet_of_le hx, rightLocalLinearApproxSet_def]
    simp_rw [localLinearApproxAnchored_of_le hx]
  · push Not at hx
    rw [localLinearApproxSet_of_lt hx, leftLocalLinearApproxSet_def]
    simp_rw [localLinearApproxAnchored_of_lt hx]

@[simp, grind =]
theorem mem_localLinearApproxSet_iff {F : ℝ → NonemptyCompacts E} {x₀ x : ℝ} {z : E} :
    z ∈ localLinearApproxSet F x₀ x ↔
      ∃ y ∈ F x₀, z ∈ localLinearApproxAnchored F x₀ y x := by
  simp only [localLinearApproxSet_eq_biUnion, mem_iUnion₂, SetLike.mem_coe, exists_prop]

/-- `localLinearApproxSet F x₀ x` is nonempty. -/
theorem localLinearApproxSet_nonempty (F : ℝ → NonemptyCompacts E) (x₀ x : ℝ) :
    (localLinearApproxSet F x₀ x).Nonempty :=
  let ⟨y, hy⟩ := (F x₀).nonempty; let ⟨z, hz⟩ := (localLinearApproxAnchored F x₀ y x).nonempty
  ⟨z, mem_localLinearApproxSet_iff.mpr ⟨y, hy, hz⟩⟩

@[simp]
theorem localLinearApproxSet_self (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) :
    localLinearApproxSet F x₀ x₀ = F x₀ := by
  rw [localLinearApproxSet_of_le le_rfl, rightLocalLinearApproxSet_self]

end LocalLinearApproxSet

/-! ### Compactness and `NonemptyCompacts` local metric linear approximants -/

section LocalLinearApproxComplete

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- In a complete normed space, if `IsRightMetricallyDiffAt F x₀`, then
`rightLocalLinearApproxSet F x₀ x` is compact for every `x : ℝ`. -/
theorem isCompact_rightLocalLinearApproxSet {F : ℝ → NonemptyCompacts E} {x₀ : ℝ}
    (hF : IsRightMetricallyDiffAt F x₀) (x : ℝ) :
    IsCompact (rightLocalLinearApproxSet F x₀ x) := by
  have hG := isCompact_anchoredDerivGraph_of_hasRightMetricDerivAt hF.hasRightMetricDerivAt
  have heq : rightLocalLinearApproxSet F x₀ x =
      (fun p : E × E ↦ p.1 + (x - x₀) • p.2) ''
        {p : E × E | p.1 ∈ F x₀ ∧ p.2 ∈ rightMetricDerivAnchored F x₀ p.1} := by
    ext z
    simp only [mem_rightLocalLinearApproxSet_iff, mem_rightLocalLinearApproxAnchored_iff,
      mem_image, mem_ofPred_eq, Prod.exists]
    exact ⟨fun ⟨y, hy, v, hv, hz⟩ ↦ ⟨y, v, ⟨hy, hv⟩, hz⟩,
      fun ⟨y, v, ⟨hy, hv⟩, hz⟩ ↦ ⟨y, hy, v, hv, hz⟩⟩
  exact heq ▸ hG.image (by fun_prop)

/-- In a complete normed space, if `IsLeftMetricallyDiffAt F x₀`, then
`leftLocalLinearApproxSet F x₀ x` is compact for every `x : ℝ`. -/
theorem isCompact_leftLocalLinearApproxSet {F : ℝ → NonemptyCompacts E} {x₀ : ℝ}
    (hF : IsLeftMetricallyDiffAt F x₀) (x : ℝ) :
    IsCompact (leftLocalLinearApproxSet F x₀ x) := by
  have hG := isCompact_anchoredDerivGraph_of_hasLeftMetricDerivAt hF.hasLeftMetricDerivAt
  have heq : leftLocalLinearApproxSet F x₀ x =
      (fun p : E × E ↦ p.1 + (x - x₀) • p.2) ''
        {p : E × E | p.1 ∈ F x₀ ∧ p.2 ∈ leftMetricDerivAnchored F x₀ p.1} := by
    ext z
    simp only [mem_leftLocalLinearApproxSet_iff, mem_leftLocalLinearApproxAnchored_iff,
      mem_image, mem_ofPred_eq, Prod.exists]
    exact ⟨fun ⟨y, hy, v, hv, hz⟩ ↦ ⟨y, v, ⟨hy, hv⟩, hz⟩,
      fun ⟨y, v, ⟨hy, hv⟩, hz⟩ ↦ ⟨y, hy, v, hv, hz⟩⟩
  exact heq ▸ hG.image (by fun_prop)

/-- In a complete normed space, if `IsMetricallyDiffAt F x₀`, then
`localLinearApproxSet F x₀ x` is compact for every `x : ℝ`. -/
theorem isCompact_localLinearApproxSet {F : ℝ → NonemptyCompacts E} {x₀ : ℝ}
    (hF : IsMetricallyDiffAt F x₀) (x : ℝ) :
    IsCompact (localLinearApproxSet F x₀ x) := by
  classical
  by_cases hx : x₀ ≤ x
  · rw [localLinearApproxSet_of_le hx]; exact isCompact_rightLocalLinearApproxSet hF.1 x
  · push Not at hx
    rw [localLinearApproxSet_of_lt hx]; exact isCompact_leftLocalLinearApproxSet hF.2 x

/-- The unanchored right local metric linear approximant $L^M_+ F(x)$ in `NonemptyCompacts E`. -/
def rightLocalLinearApprox (F : ℝ → NonemptyCompacts E) (x₀ x : ℝ) : NonemptyCompacts E :=
  @dite _ (IsRightMetricallyDiffAt F x₀) (Classical.propDecidable _)
    (fun h ↦ ⟨⟨rightLocalLinearApproxSet F x₀ x, isCompact_rightLocalLinearApproxSet h x⟩,
      rightLocalLinearApproxSet_nonempty F x₀ x⟩)
    (fun _ ↦ F x₀)

theorem rightLocalLinearApprox_def (F : ℝ → NonemptyCompacts E) (x₀ x : ℝ) :
    rightLocalLinearApprox F x₀ x =
      @dite _ (IsRightMetricallyDiffAt F x₀) (Classical.propDecidable _)
        (fun h ↦ ⟨⟨rightLocalLinearApproxSet F x₀ x, isCompact_rightLocalLinearApproxSet h x⟩,
          rightLocalLinearApproxSet_nonempty F x₀ x⟩) (fun _ ↦ F x₀) := rfl

/-- Union formula for `rightLocalLinearApprox F x₀ x` when `IsRightMetricallyDiffAt F x₀`. -/
theorem coe_rightLocalLinearApprox_of_isRightMetricallyDiffAt {F : ℝ → NonemptyCompacts E}
    {x₀ : ℝ} (h : IsRightMetricallyDiffAt F x₀) (x : ℝ) :
    (rightLocalLinearApprox F x₀ x : Set E) =
      ⋃ y ∈ (F x₀ : Set E), (rightLocalLinearApproxAnchored F x₀ y x : Set E) := by
  rw [rightLocalLinearApprox_def, dite_eq_left h]; rfl

@[simp, norm_cast]
theorem coe_rightLocalLinearApprox (F : ℝ → NonemptyCompacts E) (x₀ x : ℝ) :
    (rightLocalLinearApprox F x₀ x : Set E) = rightLocalLinearApproxSet F x₀ x := by
  classical
  by_cases h : IsRightMetricallyDiffAt F x₀
  · exact coe_rightLocalLinearApprox_of_isRightMetricallyDiffAt h x
  · rw [rightLocalLinearApprox_def, dite_eq_right h, rightLocalLinearApproxSet_def]
    ext z
    simp only [SetLike.mem_coe, mem_iUnion₂, mem_rightLocalLinearApproxAnchored_iff,
      rightMetricDerivAnchored_def, dite_eq_right h, NonemptyCompacts.mem_singleton, exists_eq_left,
      smul_zero, add_zero]
    exact ⟨fun hz ↦ ⟨z, hz, rfl⟩, fun ⟨y, hy, hz⟩ ↦ hz ▸ hy⟩

@[simp, grind =]
theorem mem_rightLocalLinearApprox_iff {F : ℝ → NonemptyCompacts E} {x₀ x : ℝ} {z : E} :
    z ∈ rightLocalLinearApprox F x₀ x ↔
      ∃ y ∈ F x₀, z ∈ rightLocalLinearApproxAnchored F x₀ y x := by
  rw [← SetLike.mem_coe, coe_rightLocalLinearApprox, mem_rightLocalLinearApproxSet_iff]

@[simp]
theorem rightLocalLinearApprox_self (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) :
    rightLocalLinearApprox F x₀ x₀ = F x₀ := NonemptyCompacts.ext (by simp)

/-- The unanchored left local metric linear approximant $L^M_- F(x)$ in `NonemptyCompacts E`. -/
def leftLocalLinearApprox (F : ℝ → NonemptyCompacts E) (x₀ x : ℝ) : NonemptyCompacts E :=
  @dite _ (IsLeftMetricallyDiffAt F x₀) (Classical.propDecidable _)
    (fun h ↦ ⟨⟨leftLocalLinearApproxSet F x₀ x, isCompact_leftLocalLinearApproxSet h x⟩,
      leftLocalLinearApproxSet_nonempty F x₀ x⟩)
    (fun _ ↦ F x₀)

theorem leftLocalLinearApprox_def (F : ℝ → NonemptyCompacts E) (x₀ x : ℝ) :
    leftLocalLinearApprox F x₀ x =
      @dite _ (IsLeftMetricallyDiffAt F x₀) (Classical.propDecidable _)
        (fun h ↦ ⟨⟨leftLocalLinearApproxSet F x₀ x, isCompact_leftLocalLinearApproxSet h x⟩,
          leftLocalLinearApproxSet_nonempty F x₀ x⟩) (fun _ ↦ F x₀) := rfl

/-- Union formula for `leftLocalLinearApprox F x₀ x` when `IsLeftMetricallyDiffAt F x₀`. -/
theorem coe_leftLocalLinearApprox_of_isLeftMetricallyDiffAt {F : ℝ → NonemptyCompacts E}
    {x₀ : ℝ} (h : IsLeftMetricallyDiffAt F x₀) (x : ℝ) :
    (leftLocalLinearApprox F x₀ x : Set E) =
      ⋃ y ∈ (F x₀ : Set E), (leftLocalLinearApproxAnchored F x₀ y x : Set E) := by
  rw [leftLocalLinearApprox_def, dite_eq_left h]; rfl

@[simp, norm_cast]
theorem coe_leftLocalLinearApprox (F : ℝ → NonemptyCompacts E) (x₀ x : ℝ) :
    (leftLocalLinearApprox F x₀ x : Set E) = leftLocalLinearApproxSet F x₀ x := by
  classical
  by_cases h : IsLeftMetricallyDiffAt F x₀
  · exact coe_leftLocalLinearApprox_of_isLeftMetricallyDiffAt h x
  · rw [leftLocalLinearApprox_def, dite_eq_right h, leftLocalLinearApproxSet_def]
    ext z
    simp only [SetLike.mem_coe, mem_iUnion₂, mem_leftLocalLinearApproxAnchored_iff,
      leftMetricDerivAnchored_def, dite_eq_right h, NonemptyCompacts.mem_singleton, exists_eq_left,
      smul_zero, add_zero]
    exact ⟨fun hz ↦ ⟨z, hz, rfl⟩, fun ⟨y, hy, hz⟩ ↦ hz ▸ hy⟩

@[simp, grind =]
theorem mem_leftLocalLinearApprox_iff {F : ℝ → NonemptyCompacts E} {x₀ x : ℝ} {z : E} :
    z ∈ leftLocalLinearApprox F x₀ x ↔
      ∃ y ∈ F x₀, z ∈ leftLocalLinearApproxAnchored F x₀ y x := by
  rw [← SetLike.mem_coe, coe_leftLocalLinearApprox, mem_leftLocalLinearApproxSet_iff]

@[simp]
theorem leftLocalLinearApprox_self (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) :
    leftLocalLinearApprox F x₀ x₀ = F x₀ := NonemptyCompacts.ext (by simp)

/-- The unanchored two-sided local metric linear approximant $L^M F(x)$ in `NonemptyCompacts E`. -/
def localLinearApprox (F : ℝ → NonemptyCompacts E) (x₀ x : ℝ) : NonemptyCompacts E :=
  @dite _ (x₀ ≤ x) (Classical.propDecidable _)
    (fun _ ↦ rightLocalLinearApprox F x₀ x)
    (fun _ ↦ leftLocalLinearApprox F x₀ x)

theorem localLinearApprox_def (F : ℝ → NonemptyCompacts E) (x₀ x : ℝ) :
    localLinearApprox F x₀ x = @dite _ (x₀ ≤ x) (Classical.propDecidable _)
      (fun _ ↦ rightLocalLinearApprox F x₀ x)
      (fun _ ↦ leftLocalLinearApprox F x₀ x) := rfl

/-- Right branch of `localLinearApprox` for `x₀ ≤ x`. -/
theorem localLinearApprox_of_le {F : ℝ → NonemptyCompacts E} {x₀ x : ℝ} (hx : x₀ ≤ x) :
    localLinearApprox F x₀ x = rightLocalLinearApprox F x₀ x := by
  rw [localLinearApprox_def, dite_eq_left hx]

/-- Left branch of `localLinearApprox` for `x < x₀`. -/
theorem localLinearApprox_of_lt {F : ℝ → NonemptyCompacts E} {x₀ x : ℝ} (hx : x < x₀) :
    localLinearApprox F x₀ x = leftLocalLinearApprox F x₀ x := by
  rw [localLinearApprox_def, dite_eq_right hx.not_ge]

@[simp, norm_cast]
theorem coe_localLinearApprox (F : ℝ → NonemptyCompacts E) (x₀ x : ℝ) :
    (localLinearApprox F x₀ x : Set E) = localLinearApproxSet F x₀ x := by
  classical
  by_cases hx : x₀ ≤ x
  · rw [localLinearApprox_of_le hx, localLinearApproxSet_of_le hx, coe_rightLocalLinearApprox]
  · push Not at hx
    rw [localLinearApprox_of_lt hx, localLinearApproxSet_of_lt hx, coe_leftLocalLinearApprox]

/-- Union formula for `localLinearApprox F x₀ x` when `IsMetricallyDiffAt F x₀`. -/
theorem coe_localLinearApprox_of_isMetricallyDiffAt {F : ℝ → NonemptyCompacts E} {x₀ : ℝ}
    (h : IsMetricallyDiffAt F x₀) (x : ℝ) :
    (localLinearApprox F x₀ x : Set E) =
      ⋃ y ∈ (F x₀ : Set E), (localLinearApproxAnchored F x₀ y x : Set E) := by
  classical
  by_cases hx : x₀ ≤ x
  · rw [localLinearApprox_of_le hx, coe_rightLocalLinearApprox_of_isRightMetricallyDiffAt h.1 x]
    simp_rw [localLinearApproxAnchored_of_le hx]
  · push Not at hx
    rw [localLinearApprox_of_lt hx, coe_leftLocalLinearApprox_of_isLeftMetricallyDiffAt h.2 x]
    simp_rw [localLinearApproxAnchored_of_lt hx]

@[simp, grind =]
theorem mem_localLinearApprox_iff {F : ℝ → NonemptyCompacts E} {x₀ x : ℝ} {z : E} :
    z ∈ localLinearApprox F x₀ x ↔
      ∃ y ∈ F x₀, z ∈ localLinearApproxAnchored F x₀ y x := by
  rw [← SetLike.mem_coe, coe_localLinearApprox, mem_localLinearApproxSet_iff]

@[simp]
theorem localLinearApprox_self (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) :
    localLinearApprox F x₀ x₀ = F x₀ := by
  rw [localLinearApprox_of_le le_rfl, rightLocalLinearApprox_self]

end LocalLinearApproxComplete

/-! ### First-order $o(|x - x_0|)$ approximation properties -/

section FirstOrderApproxSet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact scaling identity for `rightLocalLinearApproxAnchored` for `y₀ ∈ F x₀`. -/
theorem hausdorffDist_rightLocalLinearApproxAnchored (F : ℝ → NonemptyCompacts E) (x₀ x : ℝ)
    {y₀ : E} (hy₀ : y₀ ∈ F x₀) :
    Metric.hausdorffDist (rightLocalLinearApproxAnchored F x₀ y₀ x : Set E)
        (({y₀} : Set E) + (x - x₀) • anchoredDividedDiffSet F x₀ x y₀) =
      |x - x₀| * Metric.hausdorffDist (rightMetricDerivAnchored F x₀ y₀ : Set E)
        (anchoredDividedDiffSet F x₀ x y₀) := by
  rw [coe_rightLocalLinearApproxAnchored, hausdorffDist_singleton_add,
    hausdorffDist_smul_of_nonempty_of_isBounded (x - x₀)
      (rightMetricDerivAnchored F x₀ y₀).nonempty
      (rightMetricDerivAnchored F x₀ y₀).isCompact.isBounded (anchoredDividedDiffSet_nonempty hy₀)
      (isCompact_anchoredDividedDiffSet F x₀ x y₀).isBounded]

/-- Exact scaling identity for `leftLocalLinearApproxAnchored` for `y₀ ∈ F x₀`. -/
theorem hausdorffDist_leftLocalLinearApproxAnchored (F : ℝ → NonemptyCompacts E) (x₀ x : ℝ)
    {y₀ : E} (hy₀ : y₀ ∈ F x₀) :
    Metric.hausdorffDist (leftLocalLinearApproxAnchored F x₀ y₀ x : Set E)
        (({y₀} : Set E) + (x - x₀) • anchoredDividedDiffSet F x₀ x y₀) =
      |x - x₀| * Metric.hausdorffDist (leftMetricDerivAnchored F x₀ y₀ : Set E)
        (anchoredDividedDiffSet F x₀ x y₀) := by
  rw [coe_leftLocalLinearApproxAnchored, hausdorffDist_singleton_add,
    hausdorffDist_smul_of_nonempty_of_isBounded (x - x₀)
      (leftMetricDerivAnchored F x₀ y₀).nonempty
      (leftMetricDerivAnchored F x₀ y₀).isCompact.isBounded (anchoredDividedDiffSet_nonempty hy₀)
      (isCompact_anchoredDividedDiffSet F x₀ x y₀).isBounded]

/-- Exact scaling identity for `localLinearApproxAnchored` when `x₀ ≤ x` and `y₀ ∈ F x₀`. -/
theorem hausdorffDist_localLinearApproxAnchored_of_le (F : ℝ → NonemptyCompacts E) {x₀ x : ℝ}
    (hx : x₀ ≤ x) {y₀ : E} (hy₀ : y₀ ∈ F x₀) :
    Metric.hausdorffDist (localLinearApproxAnchored F x₀ y₀ x : Set E)
        (({y₀} : Set E) + (x - x₀) • anchoredDividedDiffSet F x₀ x y₀) =
      |x - x₀| * Metric.hausdorffDist (rightMetricDerivAnchored F x₀ y₀ : Set E)
        (anchoredDividedDiffSet F x₀ x y₀) := by
  rw [localLinearApproxAnchored_of_le hx, hausdorffDist_rightLocalLinearApproxAnchored F x₀ x hy₀]

/-- Exact scaling identity for `localLinearApproxAnchored` when `x < x₀` and `y₀ ∈ F x₀`. -/
theorem hausdorffDist_localLinearApproxAnchored_of_lt (F : ℝ → NonemptyCompacts E) {x₀ x : ℝ}
    (hx : x < x₀) {y₀ : E} (hy₀ : y₀ ∈ F x₀) :
    Metric.hausdorffDist (localLinearApproxAnchored F x₀ y₀ x : Set E)
        (({y₀} : Set E) + (x - x₀) • anchoredDividedDiffSet F x₀ x y₀) =
      |x - x₀| * Metric.hausdorffDist (leftMetricDerivAnchored F x₀ y₀ : Set E)
        (anchoredDividedDiffSet F x₀ x y₀) := by
  rw [localLinearApproxAnchored_of_lt hx, hausdorffDist_leftLocalLinearApproxAnchored F x₀ x hy₀]

/-- Pointwise anchored bounds yield a Hausdorff bound for `rightLocalLinearApproxSet F x₀ x`. -/
theorem hausdorffDist_rightLocalLinearApproxSet_le_of_forall_le {F : ℝ → NonemptyCompacts E}
    {x₀ x M : ℝ} (hM : 0 ≤ M) (hle : ∀ y₀ ∈ F x₀,
      Metric.hausdorffDist (rightLocalLinearApproxAnchored F x₀ y₀ x : Set E)
        (({y₀} : Set E) + (x - x₀) • anchoredDividedDiffSet F x₀ x y₀) ≤ M) :
    Metric.hausdorffDist (F x : Set E) (rightLocalLinearApproxSet F x₀ x) ≤ M := by
  by_cases hne : x = x₀
  · subst hne; simpa [rightLocalLinearApproxSet_self] using hM
  · rw [coe_eq_biUnion_anchoredDividedDiffSet F hne, rightLocalLinearApproxSet_def]
    refine hausdorffDist_biUnion_le_of_forall_le hM (fun y₀ hy₀ ↦ ?_)
      (fun y₀ hy₀ ↦ Metric.hausdorffDist_comm.trans_le (hle y₀ hy₀))
    exact edist_ne_top
      (({y₀} : NonemptyCompacts E) + (x - x₀) • anchoredDividedDiff F x₀ x y₀ hy₀)
      (rightLocalLinearApproxAnchored F x₀ y₀ x)

/-- Pointwise anchored bounds yield a Hausdorff bound for `leftLocalLinearApproxSet F x₀ x`. -/
theorem hausdorffDist_leftLocalLinearApproxSet_le_of_forall_le {F : ℝ → NonemptyCompacts E}
    {x₀ x M : ℝ} (hM : 0 ≤ M) (hle : ∀ y₀ ∈ F x₀,
      Metric.hausdorffDist (leftLocalLinearApproxAnchored F x₀ y₀ x : Set E)
        (({y₀} : Set E) + (x - x₀) • anchoredDividedDiffSet F x₀ x y₀) ≤ M) :
    Metric.hausdorffDist (F x : Set E) (leftLocalLinearApproxSet F x₀ x) ≤ M := by
  by_cases hne : x = x₀
  · subst hne; simpa [leftLocalLinearApproxSet_self] using hM
  · rw [coe_eq_biUnion_anchoredDividedDiffSet F hne, leftLocalLinearApproxSet_def]
    refine hausdorffDist_biUnion_le_of_forall_le hM (fun y₀ hy₀ ↦ ?_)
      (fun y₀ hy₀ ↦ Metric.hausdorffDist_comm.trans_le (hle y₀ hy₀))
    exact edist_ne_top
      (({y₀} : NonemptyCompacts E) + (x - x₀) • anchoredDividedDiff F x₀ x y₀ hy₀)
      (leftLocalLinearApproxAnchored F x₀ y₀ x)

/-- Pointwise anchored bounds yield a Hausdorff bound for `localLinearApproxSet F x₀ x`. -/
theorem hausdorffDist_localLinearApproxSet_le_of_forall_le {F : ℝ → NonemptyCompacts E}
    {x₀ x M : ℝ} (hM : 0 ≤ M) (hle : ∀ y₀ ∈ F x₀,
      Metric.hausdorffDist (localLinearApproxAnchored F x₀ y₀ x : Set E)
        (({y₀} : Set E) + (x - x₀) • anchoredDividedDiffSet F x₀ x y₀) ≤ M) :
    Metric.hausdorffDist (F x : Set E) (localLinearApproxSet F x₀ x) ≤ M := by
  classical
  by_cases hx : x₀ ≤ x
  · rw [localLinearApproxSet_of_le hx]
    exact hausdorffDist_rightLocalLinearApproxSet_le_of_forall_le hM fun y₀ hy₀ ↦ by
      simpa only [localLinearApproxAnchored_of_le hx] using hle y₀ hy₀
  · push Not at hx
    rw [localLinearApproxSet_of_lt hx]
    exact hausdorffDist_leftLocalLinearApproxSet_le_of_forall_le hM fun y₀ hy₀ ↦ by
      simpa only [localLinearApproxAnchored_of_lt hx] using hle y₀ hy₀

private lemma eventually_anchored_error_le_mul {F : ℝ → NonemptyCompacts E} {x₀ c : ℝ}
    (hF : IsMetricallyDiffAt F x₀) (hc : 0 < c) :
    ∀ᶠ x in nhds x₀, ∀ y₀ ∈ F x₀,
      Metric.hausdorffDist (localLinearApproxAnchored F x₀ y₀ x : Set E)
        (({y₀} : Set E) + (x - x₀) • anchoredDividedDiffSet F x₀ x y₀) ≤ c * |x - x₀| := by
  obtain ⟨δ₁, hδ₁, hR⟩ := hasRightMetricDerivAt_iff_forall.mp hF.1.hasRightMetricDerivAt c hc
  obtain ⟨δ₂, hδ₂, hL⟩ := hasLeftMetricDerivAt_iff_forall.mp hF.2.hasLeftMetricDerivAt c hc
  filter_upwards [Metric.ball_mem_nhds x₀ (lt_min hδ₁ hδ₂)] with x hx y₀ hy₀
  rw [Metric.mem_ball, Real.dist_eq] at hx
  rcases lt_trichotomy x₀ x with hgt | rfl | hlt
  · have hxpos : 0 < x - x₀ := sub_pos.mpr hgt
    rw [hausdorffDist_localLinearApproxAnchored_of_le F hgt.le hy₀, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (hR x hxpos ((abs_of_pos hxpos ▸ hx).trans_le (min_le_left _ _)) y₀ hy₀).le (abs_nonneg _)
  · rw [hausdorffDist_localLinearApproxAnchored_of_le F le_rfl hy₀, sub_self, abs_zero, zero_mul,
      mul_zero]
  · have hxpos : 0 < x₀ - x := sub_pos.mpr hlt
    rw [abs_sub_comm, abs_of_pos hxpos] at hx
    rw [hausdorffDist_localLinearApproxAnchored_of_lt F hlt hy₀, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (hL x hxpos (hx.trans_le (min_le_right _ _)) y₀ hy₀).le (abs_nonneg _)

/-- If `F` is metrically differentiable at `x₀`, then the set of anchored approximation errors over
`y₀ ∈ F x₀` is eventually bounded above near `x₀`. -/
theorem eventually_bddAbove_localLinearApproxAnchored_error {F : ℝ → NonemptyCompacts E} {x₀ : ℝ}
    (hF : IsMetricallyDiffAt F x₀) :
    ∀ᶠ x in nhds x₀,
      BddAbove ((fun y₀ ↦
        Metric.hausdorffDist (localLinearApproxAnchored F x₀ y₀ x : Set E)
          (({y₀} : Set E) + (x - x₀) • anchoredDividedDiffSet F x₀ x y₀)) '' (F x₀ : Set E)) := by
  filter_upwards [eventually_anchored_error_le_mul hF one_pos] with x hx
  exact ⟨1 * |x - x₀|, by rintro _ ⟨y₀, hy₀, rfl⟩; exact hx y₀ hy₀⟩

/-- Uniform anchored first-order approximation: if `F` is metrically differentiable at `x₀`, then
the supremum over `y₀ ∈ F x₀` of the Hausdorff distance between
`localLinearApproxAnchored F x₀ y₀ x` and `{y₀} + (x - x₀) • anchoredDividedDiffSet F x₀ x y₀` is
`o(|x - x₀|)` as `x → x₀`. -/
theorem IsMetricallyDiffAt.isLittleO_sSup_localLinearApproxAnchored {F : ℝ → NonemptyCompacts E}
    {x₀ : ℝ} (hF : IsMetricallyDiffAt F x₀) :
    Asymptotics.IsLittleO (nhds x₀)
      (fun x ↦ sSup ((fun y₀ ↦
        Metric.hausdorffDist (localLinearApproxAnchored F x₀ y₀ x : Set E)
          (({y₀} : Set E) + (x - x₀) • anchoredDividedDiffSet F x₀ x y₀)) '' (F x₀ : Set E)))
      (fun x ↦ |x - x₀|) := by
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  filter_upwards [eventually_anchored_error_le_mul hF hc] with x hx
  have hle : ∀ r ∈ (fun y₀ ↦
      Metric.hausdorffDist (localLinearApproxAnchored F x₀ y₀ x : Set E)
        (({y₀} : Set E) + (x - x₀) • anchoredDividedDiffSet F x₀ x y₀)) '' (F x₀ : Set E),
      r ≤ c * |x - x₀| := by rintro _ ⟨y₀, hy₀, rfl⟩; exact hx y₀ hy₀
  obtain ⟨y₁, hy₁⟩ := (F x₀).nonempty
  have hnonneg : 0 ≤ sSup ((fun y₀ ↦
      Metric.hausdorffDist (localLinearApproxAnchored F x₀ y₀ x : Set E)
        (({y₀} : Set E) + (x - x₀) • anchoredDividedDiffSet F x₀ x y₀)) '' (F x₀ : Set E)) :=
    Metric.hausdorffDist_nonneg.trans (le_csSup ⟨c * |x - x₀|, hle⟩ (mem_image_of_mem _ hy₁))
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (abs_nonneg _)]
  exact csSup_le ((F x₀).nonempty.image _) hle

/-- Punctured-neighborhood specialization of
`IsMetricallyDiffAt.isLittleO_sSup_localLinearApproxAnchored` on `nhdsWithin x₀ {x₀}ᶜ`. -/
theorem IsMetricallyDiffAt.isLittleO_sSup_localLinearApproxAnchored_nhdsNE
    {F : ℝ → NonemptyCompacts E} {x₀ : ℝ} (hF : IsMetricallyDiffAt F x₀) :
    Asymptotics.IsLittleO (nhdsWithin x₀ {x₀}ᶜ)
      (fun x ↦ sSup ((fun y₀ ↦
        Metric.hausdorffDist (localLinearApproxAnchored F x₀ y₀ x : Set E)
          (({y₀} : Set E) + (x - x₀) • anchoredDividedDiffSet F x₀ x y₀)) '' (F x₀ : Set E)))
      (fun x ↦ |x - x₀|) :=
  hF.isLittleO_sSup_localLinearApproxAnchored.mono nhdsWithin_le_nhds

/-- Open-interval specialization of `IsMetricallyDiffAt.isLittleO_sSup_localLinearApproxAnchored`
on `nhdsWithin x₀ (Set.Ioo a b)` for `x₀ ∈ Set.Ioo a b`. -/
theorem IsMetricallyDiffAt.isLittleO_sSup_localLinearApproxAnchored_Ioo
    {F : ℝ → NonemptyCompacts E} {a b x₀ : ℝ} (hF : IsMetricallyDiffAt F x₀)
    (hx₀ : x₀ ∈ Set.Ioo a b) :
    Asymptotics.IsLittleO (nhdsWithin x₀ (Set.Ioo a b))
      (fun x ↦ sSup ((fun y₀ ↦
        Metric.hausdorffDist (localLinearApproxAnchored F x₀ y₀ x : Set E)
          (({y₀} : Set E) + (x - x₀) • anchoredDividedDiffSet F x₀ x y₀)) '' (F x₀ : Set E)))
      (fun x ↦ |x - x₀|) := by
  rw [nhdsWithin_eq_nhds.mpr (Ioo_mem_nhds hx₀.1 hx₀.2)]
  exact hF.isLittleO_sSup_localLinearApproxAnchored

/-- Set-level unanchored first-order approximation: if `F` is metrically differentiable at `x₀`,
then `Metric.hausdorffDist (F x : Set E) (localLinearApproxSet F x₀ x) = o(|x - x₀|)` as
`x → x₀`. -/
theorem IsMetricallyDiffAt.isLittleO_hausdorffDist_localLinearApproxSet
    {F : ℝ → NonemptyCompacts E} {x₀ : ℝ} (hF : IsMetricallyDiffAt F x₀) :
    Asymptotics.IsLittleO (nhds x₀)
      (fun x ↦ Metric.hausdorffDist (F x : Set E) (localLinearApproxSet F x₀ x))
      (fun x ↦ |x - x₀|) := by
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  filter_upwards [eventually_anchored_error_le_mul hF hc] with x hx
  rw [Real.norm_of_nonneg Metric.hausdorffDist_nonneg, Real.norm_of_nonneg (abs_nonneg _)]
  exact hausdorffDist_localLinearApproxSet_le_of_forall_le (mul_nonneg hc.le (abs_nonneg _)) hx

/-- Right-sided unanchored first-order approximation at the `Set` level along
`nhdsWithin x₀ (Set.Ici x₀)`. -/
theorem IsRightMetricallyDiffAt.isLittleO_hausdorffDist_rightLocalLinearApproxSet
    {F : ℝ → NonemptyCompacts E} {x₀ : ℝ} (hF : IsRightMetricallyDiffAt F x₀) :
    Asymptotics.IsLittleO (nhdsWithin x₀ (Set.Ici x₀))
      (fun x ↦ Metric.hausdorffDist (F x : Set E) (rightLocalLinearApproxSet F x₀ x))
      (fun x ↦ |x - x₀|) := by
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  obtain ⟨δ, hδ, hR⟩ := hasRightMetricDerivAt_iff_forall.mp hF.hasRightMetricDerivAt c hc
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x₀ hδ), self_mem_nhdsWithin] with x hx
    hx_ge
  rw [Real.norm_of_nonneg Metric.hausdorffDist_nonneg, Real.norm_of_nonneg (abs_nonneg _)]
  refine hausdorffDist_rightLocalLinearApproxSet_le_of_forall_le
    (mul_nonneg hc.le (abs_nonneg _)) fun y₀ hy₀ ↦ ?_
  rw [hausdorffDist_rightLocalLinearApproxAnchored F x₀ x hy₀, mul_comm]
  rcases (Set.mem_Ici.mp hx_ge).eq_or_lt with rfl | hgt
  · simp
  · have hxpos : 0 < x - x₀ := sub_pos.mpr hgt
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos hxpos] at hx
    exact mul_le_mul_of_nonneg_right (hR x hxpos hx y₀ hy₀).le (abs_nonneg _)

end FirstOrderApproxSet

section FirstOrderApproxComplete

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- First-order approximation property of `localLinearApprox`: in a complete normed space, if `F`
is metrically differentiable at `x₀`, then `dist (F x) (localLinearApprox F x₀ x) = o(|x - x₀|)`
as `x → x₀`. -/
theorem IsMetricallyDiffAt.isLittleO_dist_localLinearApprox {F : ℝ → NonemptyCompacts E} {x₀ : ℝ}
    (hF : IsMetricallyDiffAt F x₀) :
    Asymptotics.IsLittleO (nhds x₀)
      (fun x ↦ dist (F x) (localLinearApprox F x₀ x)) (fun x ↦ |x - x₀|) := by
  simpa only [NonemptyCompacts.dist_eq, coe_localLinearApprox] using
    hF.isLittleO_hausdorffDist_localLinearApproxSet

/-- Open-interval specialization of `IsMetricallyDiffAt.isLittleO_dist_localLinearApprox` on
`nhdsWithin x₀ (Set.Ioo a b)` for `x₀ ∈ Set.Ioo a b`. -/
theorem IsMetricallyDiffAt.isLittleO_dist_localLinearApprox_Ioo {F : ℝ → NonemptyCompacts E}
    {a b x₀ : ℝ} (hF : IsMetricallyDiffAt F x₀) (hx₀ : x₀ ∈ Set.Ioo a b) :
    Asymptotics.IsLittleO (nhdsWithin x₀ (Set.Ioo a b))
      (fun x ↦ dist (F x) (localLinearApprox F x₀ x)) (fun x ↦ |x - x₀|) := by
  rw [nhdsWithin_eq_nhds.mpr (Ioo_mem_nhds hx₀.1 hx₀.2)]
  exact hF.isLittleO_dist_localLinearApprox

/-- Right-directive / Nikolskiĭ first-order approximation property of `rightLocalLinearApprox`
along `nhdsWithin x₀ (Set.Ici x₀)`. -/
theorem IsRightMetricallyDiffAt.isLittleO_dist_rightLocalLinearApprox
    {F : ℝ → NonemptyCompacts E} {x₀ : ℝ} (hF : IsRightMetricallyDiffAt F x₀) :
    Asymptotics.IsLittleO (nhdsWithin x₀ (Set.Ici x₀))
      (fun x ↦ dist (F x) (rightLocalLinearApprox F x₀ x)) (fun x ↦ |x - x₀|) := by
  simpa only [NonemptyCompacts.dist_eq, coe_rightLocalLinearApprox] using
    hF.isLittleO_hausdorffDist_rightLocalLinearApproxSet

end FirstOrderApproxComplete

/-! ### Metric $\alpha$-differentiability and strong metric differentiability -/

section AlphaDifferentiability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma bddAbove_and_sSup_le_iff {ι : Type*} {s : Set ι} (hs : s.Nonempty) (f : ι → ℝ)
    (M : ℝ) : BddAbove (f '' s) ∧ sSup (f '' s) ≤ M ↔ ∀ y ∈ s, f y ≤ M := by
  refine ⟨fun ⟨hbdd, hsup⟩ y hy ↦ (le_csSup hbdd (mem_image_of_mem f hy)).trans hsup, fun h ↦ ?_⟩
  have hle : ∀ r ∈ f '' s, r ≤ M := by rintro _ ⟨y, hy, rfl⟩; exact h y hy
  exact ⟨⟨M, hle⟩, csSup_le (hs.image f) hle⟩

/-- Right metric $\alpha$-differentiability of `F` at `x₀` ($\alpha > 0$). -/
def IsRightMetricallyAlphaDiffAt (F : ℝ → NonemptyCompacts E) (α : ℝ) (x₀ : ℝ) : Prop :=
  0 < α ∧ IsRightMetricallyDiffAt F x₀ ∧
    ∃ L > 0, ∃ δ > 0, ∀ x, 0 < x - x₀ → x - x₀ < δ →
      BddAbove
        ((fun y ↦ Metric.hausdorffDist (anchoredDividedDiffSet F x₀ x y)
          (rightMetricDerivAnchored F x₀ y : Set E)) '' (F x₀ : Set E)) ∧
      sSup
        ((fun y ↦ Metric.hausdorffDist (anchoredDividedDiffSet F x₀ x y)
          (rightMetricDerivAnchored F x₀ y : Set E)) '' (F x₀ : Set E)) ≤ L * |x - x₀| ^ α

theorem isRightMetricallyAlphaDiffAt_def (F : ℝ → NonemptyCompacts E) (α : ℝ) (x₀ : ℝ) :
    IsRightMetricallyAlphaDiffAt F α x₀ = (0 < α ∧ IsRightMetricallyDiffAt F x₀ ∧
      ∃ L > 0, ∃ δ > 0, ∀ x, 0 < x - x₀ → x - x₀ < δ →
        BddAbove
          ((fun y ↦ Metric.hausdorffDist (anchoredDividedDiffSet F x₀ x y)
            (rightMetricDerivAnchored F x₀ y : Set E)) '' (F x₀ : Set E)) ∧
        sSup
          ((fun y ↦ Metric.hausdorffDist (anchoredDividedDiffSet F x₀ x y)
            (rightMetricDerivAnchored F x₀ y : Set E)) '' (F x₀ : Set E)) ≤ L * |x - x₀| ^ α) :=
  rfl

/-- Positivity of `α` from `IsRightMetricallyAlphaDiffAt F α x₀`. -/
theorem IsRightMetricallyAlphaDiffAt.alpha_pos {F : ℝ → NonemptyCompacts E} {α x₀ : ℝ}
    (h : IsRightMetricallyAlphaDiffAt F α x₀) : 0 < α := h.1

/-- Underlying right metric differentiability from `IsRightMetricallyAlphaDiffAt F α x₀`. -/
theorem IsRightMetricallyAlphaDiffAt.isRightMetricallyDiffAt {F : ℝ → NonemptyCompacts E}
    {α x₀ : ℝ} (h : IsRightMetricallyAlphaDiffAt F α x₀) : IsRightMetricallyDiffAt F x₀ := h.2.1

/-- Pointwise-uniform characterization of `IsRightMetricallyAlphaDiffAt`. -/
theorem isRightMetricallyAlphaDiffAt_iff_forall {F : ℝ → NonemptyCompacts E} {α x₀ : ℝ} :
    IsRightMetricallyAlphaDiffAt F α x₀ ↔ 0 < α ∧ IsRightMetricallyDiffAt F x₀ ∧
      ∃ L > 0, ∃ δ > 0, ∀ x, 0 < x - x₀ → x - x₀ < δ → ∀ y ∈ F x₀,
        Metric.hausdorffDist (anchoredDividedDiffSet F x₀ x y)
          (rightMetricDerivAnchored F x₀ y : Set E) ≤ L * |x - x₀| ^ α := by
  simp only [isRightMetricallyAlphaDiffAt_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    exists_congr fun L ↦ and_congr_right fun _ ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦
      forall_congr' fun x ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  simpa only [SetLike.mem_coe] using bddAbove_and_sSup_le_iff (F x₀).nonempty
    (fun y ↦ Metric.hausdorffDist (anchoredDividedDiffSet F x₀ x y)
      (rightMetricDerivAnchored F x₀ y : Set E)) (L * |x - x₀| ^ α)

/-- A uniform right `L * |x - x₀| ^ α` bound (`0 < α`, `0 ≤ L`) yields `HasRightMetricDerivAt`. -/
theorem hasRightMetricDerivAt_of_le_mul_rpow {F : ℝ → NonemptyCompacts E}
    {D : E → NonemptyCompacts E} {α x₀ L δ : ℝ} (hα : 0 < α) (hL : 0 ≤ L) (hδ : 0 < δ)
    (hbound : ∀ x, 0 < x - x₀ → x - x₀ < δ → ∀ y ∈ F x₀,
      Metric.hausdorffDist (anchoredDividedDiffSet F x₀ x y) (D y : Set E) ≤ L * |x - x₀| ^ α) :
    HasRightMetricDerivAt F D x₀ := by
  rw [hasRightMetricDerivAt_iff_exists_modulus]
  refine ⟨fun t ↦ L * t ^ α, δ, hδ,
    (continuous_const.mul (Real.continuous_rpow_const hα.le)).continuousOn,
    fun t ht ↦ mul_nonneg hL (Real.rpow_nonneg ht α),
    by dsimp only; rw [Real.zero_rpow hα.ne', mul_zero], fun x hxpos hxlt ↦ ?_⟩
  exact (bddAbove_and_sSup_le_iff (F x₀).nonempty _ _).mpr (hbound x hxpos hxlt)

/-- Constructor for `IsRightMetricallyAlphaDiffAt` from a candidate anchored derivative `D`. -/
theorem isRightMetricallyAlphaDiffAt_of_le_mul_rpow {F : ℝ → NonemptyCompacts E}
    {D : E → NonemptyCompacts E} {α x₀ L δ : ℝ} (hα : 0 < α) (hL : 0 ≤ L) (hδ : 0 < δ)
    (hbound : ∀ x, 0 < x - x₀ → x - x₀ < δ → ∀ y ∈ F x₀,
      Metric.hausdorffDist (anchoredDividedDiffSet F x₀ x y) (D y : Set E) ≤ L * |x - x₀| ^ α) :
    IsRightMetricallyAlphaDiffAt F α x₀ := by
  have hD := hasRightMetricDerivAt_of_le_mul_rpow hα hL hδ hbound
  rw [isRightMetricallyAlphaDiffAt_iff_forall]
  refine ⟨hα, ⟨D, hD⟩, max L 1, lt_of_lt_of_le one_pos (le_max_right L 1), δ, hδ,
    fun x hxpos hxlt y hy ↦ ?_⟩
  rw [hD.rightMetricDerivAnchored_eq hy]
  exact (hbound x hxpos hxlt y hy).trans
    (mul_le_mul_of_nonneg_right (le_max_left L 1) (Real.rpow_nonneg (abs_nonneg _) α))

/-- Strong right metric differentiability of `F` at `x₀` ($\alpha = 1$). -/
def IsStronglyRightMetricallyDiffAt (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) : Prop :=
  IsRightMetricallyAlphaDiffAt F 1 x₀

theorem isStronglyRightMetricallyDiffAt_def (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) :
    IsStronglyRightMetricallyDiffAt F x₀ = IsRightMetricallyAlphaDiffAt F 1 x₀ := rfl

@[simp, grind =]
theorem isStronglyRightMetricallyDiffAt_iff {F : ℝ → NonemptyCompacts E} {x₀ : ℝ} :
    IsStronglyRightMetricallyDiffAt F x₀ ↔ IsRightMetricallyAlphaDiffAt F 1 x₀ := Iff.rfl

/-- Underlying right metric differentiability from `IsStronglyRightMetricallyDiffAt F x₀`. -/
theorem IsStronglyRightMetricallyDiffAt.isRightMetricallyDiffAt {F : ℝ → NonemptyCompacts E}
    {x₀ : ℝ} (h : IsStronglyRightMetricallyDiffAt F x₀) : IsRightMetricallyDiffAt F x₀ := h.2.1

/-- Linear-rate `sSup` characterization of `IsStronglyRightMetricallyDiffAt` without real powers. -/
theorem isStronglyRightMetricallyDiffAt_iff_sSup {F : ℝ → NonemptyCompacts E} {x₀ : ℝ} :
    IsStronglyRightMetricallyDiffAt F x₀ ↔ IsRightMetricallyDiffAt F x₀ ∧
      ∃ L > 0, ∃ δ > 0, ∀ x, 0 < x - x₀ → x - x₀ < δ →
        BddAbove
          ((fun y ↦ Metric.hausdorffDist (anchoredDividedDiffSet F x₀ x y)
            (rightMetricDerivAnchored F x₀ y : Set E)) '' (F x₀ : Set E)) ∧
        sSup
          ((fun y ↦ Metric.hausdorffDist (anchoredDividedDiffSet F x₀ x y)
            (rightMetricDerivAnchored F x₀ y : Set E)) '' (F x₀ : Set E)) ≤ L * |x - x₀| := by
  simp [isRightMetricallyAlphaDiffAt_def]

/-- Pointwise-uniform linear-rate characterization of `IsStronglyRightMetricallyDiffAt`. -/
theorem isStronglyRightMetricallyDiffAt_iff_forall {F : ℝ → NonemptyCompacts E} {x₀ : ℝ} :
    IsStronglyRightMetricallyDiffAt F x₀ ↔ IsRightMetricallyDiffAt F x₀ ∧
      ∃ L > 0, ∃ δ > 0, ∀ x, 0 < x - x₀ → x - x₀ < δ → ∀ y ∈ F x₀,
        Metric.hausdorffDist (anchoredDividedDiffSet F x₀ x y)
          (rightMetricDerivAnchored F x₀ y : Set E) ≤ L * |x - x₀| := by
  simp [isRightMetricallyAlphaDiffAt_iff_forall]

/-- Constructor for `IsStronglyRightMetricallyDiffAt` from a candidate anchored derivative `D`. -/
theorem isStronglyRightMetricallyDiffAt_of_le_mul {F : ℝ → NonemptyCompacts E}
    {D : E → NonemptyCompacts E} {x₀ L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ)
    (hbound : ∀ x, 0 < x - x₀ → x - x₀ < δ → ∀ y ∈ F x₀,
      Metric.hausdorffDist (anchoredDividedDiffSet F x₀ x y) (D y : Set E) ≤ L * |x - x₀|) :
    IsStronglyRightMetricallyDiffAt F x₀ :=
  isRightMetricallyAlphaDiffAt_of_le_mul_rpow (D := D) one_pos hL hδ fun x hxpos hxlt y hy ↦ by
    simpa only [Real.rpow_one] using hbound x hxpos hxlt y hy

/-- Left metric $\alpha$-differentiability of `F` at `x₀` ($\alpha > 0$). -/
def IsLeftMetricallyAlphaDiffAt (F : ℝ → NonemptyCompacts E) (α : ℝ) (x₀ : ℝ) : Prop :=
  0 < α ∧ IsLeftMetricallyDiffAt F x₀ ∧
    ∃ L > 0, ∃ δ > 0, ∀ x, 0 < x₀ - x → x₀ - x < δ →
      BddAbove
        ((fun y ↦ Metric.hausdorffDist (anchoredDividedDiffSet F x₀ x y)
          (leftMetricDerivAnchored F x₀ y : Set E)) '' (F x₀ : Set E)) ∧
      sSup
        ((fun y ↦ Metric.hausdorffDist (anchoredDividedDiffSet F x₀ x y)
          (leftMetricDerivAnchored F x₀ y : Set E)) '' (F x₀ : Set E)) ≤ L * |x - x₀| ^ α

theorem isLeftMetricallyAlphaDiffAt_def (F : ℝ → NonemptyCompacts E) (α : ℝ) (x₀ : ℝ) :
    IsLeftMetricallyAlphaDiffAt F α x₀ = (0 < α ∧ IsLeftMetricallyDiffAt F x₀ ∧
      ∃ L > 0, ∃ δ > 0, ∀ x, 0 < x₀ - x → x₀ - x < δ →
        BddAbove
          ((fun y ↦ Metric.hausdorffDist (anchoredDividedDiffSet F x₀ x y)
            (leftMetricDerivAnchored F x₀ y : Set E)) '' (F x₀ : Set E)) ∧
        sSup
          ((fun y ↦ Metric.hausdorffDist (anchoredDividedDiffSet F x₀ x y)
            (leftMetricDerivAnchored F x₀ y : Set E)) '' (F x₀ : Set E)) ≤ L * |x - x₀| ^ α) :=
  rfl

/-- Positivity of `α` from `IsLeftMetricallyAlphaDiffAt F α x₀`. -/
theorem IsLeftMetricallyAlphaDiffAt.alpha_pos {F : ℝ → NonemptyCompacts E} {α x₀ : ℝ}
    (h : IsLeftMetricallyAlphaDiffAt F α x₀) : 0 < α := h.1

/-- Underlying left metric differentiability from `IsLeftMetricallyAlphaDiffAt F α x₀`. -/
theorem IsLeftMetricallyAlphaDiffAt.isLeftMetricallyDiffAt {F : ℝ → NonemptyCompacts E}
    {α x₀ : ℝ} (h : IsLeftMetricallyAlphaDiffAt F α x₀) : IsLeftMetricallyDiffAt F x₀ := h.2.1

/-- Pointwise-uniform characterization of `IsLeftMetricallyAlphaDiffAt`. -/
theorem isLeftMetricallyAlphaDiffAt_iff_forall {F : ℝ → NonemptyCompacts E} {α x₀ : ℝ} :
    IsLeftMetricallyAlphaDiffAt F α x₀ ↔ 0 < α ∧ IsLeftMetricallyDiffAt F x₀ ∧
      ∃ L > 0, ∃ δ > 0, ∀ x, 0 < x₀ - x → x₀ - x < δ → ∀ y ∈ F x₀,
        Metric.hausdorffDist (anchoredDividedDiffSet F x₀ x y)
          (leftMetricDerivAnchored F x₀ y : Set E) ≤ L * |x - x₀| ^ α := by
  simp only [isLeftMetricallyAlphaDiffAt_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    exists_congr fun L ↦ and_congr_right fun _ ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦
      forall_congr' fun x ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  simpa only [SetLike.mem_coe] using bddAbove_and_sSup_le_iff (F x₀).nonempty
    (fun y ↦ Metric.hausdorffDist (anchoredDividedDiffSet F x₀ x y)
      (leftMetricDerivAnchored F x₀ y : Set E)) (L * |x - x₀| ^ α)

/-- A uniform left `L * |x - x₀| ^ α` bound (`0 < α`, `0 ≤ L`) yields `HasLeftMetricDerivAt`. -/
theorem hasLeftMetricDerivAt_of_le_mul_rpow {F : ℝ → NonemptyCompacts E}
    {D : E → NonemptyCompacts E} {α x₀ L δ : ℝ} (hα : 0 < α) (hL : 0 ≤ L) (hδ : 0 < δ)
    (hbound : ∀ x, 0 < x₀ - x → x₀ - x < δ → ∀ y ∈ F x₀,
      Metric.hausdorffDist (anchoredDividedDiffSet F x₀ x y) (D y : Set E) ≤ L * |x - x₀| ^ α) :
    HasLeftMetricDerivAt F D x₀ := by
  rw [hasLeftMetricDerivAt_iff_exists_modulus]
  refine ⟨fun t ↦ L * t ^ α, δ, hδ,
    (continuous_const.mul (Real.continuous_rpow_const hα.le)).continuousOn,
    fun t ht ↦ mul_nonneg hL (Real.rpow_nonneg ht α),
    by dsimp only; rw [Real.zero_rpow hα.ne', mul_zero], fun x hxpos hxlt ↦ ?_⟩
  exact (bddAbove_and_sSup_le_iff (F x₀).nonempty _ _).mpr (hbound x hxpos hxlt)

/-- Constructor for `IsLeftMetricallyAlphaDiffAt` from a candidate anchored derivative `D`. -/
theorem isLeftMetricallyAlphaDiffAt_of_le_mul_rpow {F : ℝ → NonemptyCompacts E}
    {D : E → NonemptyCompacts E} {α x₀ L δ : ℝ} (hα : 0 < α) (hL : 0 ≤ L) (hδ : 0 < δ)
    (hbound : ∀ x, 0 < x₀ - x → x₀ - x < δ → ∀ y ∈ F x₀,
      Metric.hausdorffDist (anchoredDividedDiffSet F x₀ x y) (D y : Set E) ≤ L * |x - x₀| ^ α) :
    IsLeftMetricallyAlphaDiffAt F α x₀ := by
  have hD := hasLeftMetricDerivAt_of_le_mul_rpow hα hL hδ hbound
  rw [isLeftMetricallyAlphaDiffAt_iff_forall]
  refine ⟨hα, ⟨D, hD⟩, max L 1, lt_of_lt_of_le one_pos (le_max_right L 1), δ, hδ,
    fun x hxpos hxlt y hy ↦ ?_⟩
  rw [hD.leftMetricDerivAnchored_eq hy]
  exact (hbound x hxpos hxlt y hy).trans
    (mul_le_mul_of_nonneg_right (le_max_left L 1) (Real.rpow_nonneg (abs_nonneg _) α))

/-- Strong left metric differentiability of `F` at `x₀` ($\alpha = 1$). -/
def IsStronglyLeftMetricallyDiffAt (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) : Prop :=
  IsLeftMetricallyAlphaDiffAt F 1 x₀

theorem isStronglyLeftMetricallyDiffAt_def (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) :
    IsStronglyLeftMetricallyDiffAt F x₀ = IsLeftMetricallyAlphaDiffAt F 1 x₀ := rfl

@[simp, grind =]
theorem isStronglyLeftMetricallyDiffAt_iff {F : ℝ → NonemptyCompacts E} {x₀ : ℝ} :
    IsStronglyLeftMetricallyDiffAt F x₀ ↔ IsLeftMetricallyAlphaDiffAt F 1 x₀ := Iff.rfl

/-- Underlying left metric differentiability from `IsStronglyLeftMetricallyDiffAt F x₀`. -/
theorem IsStronglyLeftMetricallyDiffAt.isLeftMetricallyDiffAt {F : ℝ → NonemptyCompacts E}
    {x₀ : ℝ} (h : IsStronglyLeftMetricallyDiffAt F x₀) : IsLeftMetricallyDiffAt F x₀ := h.2.1

/-- Linear-rate `sSup` characterization of `IsStronglyLeftMetricallyDiffAt` without real powers. -/
theorem isStronglyLeftMetricallyDiffAt_iff_sSup {F : ℝ → NonemptyCompacts E} {x₀ : ℝ} :
    IsStronglyLeftMetricallyDiffAt F x₀ ↔ IsLeftMetricallyDiffAt F x₀ ∧
      ∃ L > 0, ∃ δ > 0, ∀ x, 0 < x₀ - x → x₀ - x < δ →
        BddAbove
          ((fun y ↦ Metric.hausdorffDist (anchoredDividedDiffSet F x₀ x y)
            (leftMetricDerivAnchored F x₀ y : Set E)) '' (F x₀ : Set E)) ∧
        sSup
          ((fun y ↦ Metric.hausdorffDist (anchoredDividedDiffSet F x₀ x y)
            (leftMetricDerivAnchored F x₀ y : Set E)) '' (F x₀ : Set E)) ≤ L * |x - x₀| := by
  simp [isLeftMetricallyAlphaDiffAt_def]

/-- Pointwise-uniform linear-rate characterization of `IsStronglyLeftMetricallyDiffAt`. -/
theorem isStronglyLeftMetricallyDiffAt_iff_forall {F : ℝ → NonemptyCompacts E} {x₀ : ℝ} :
    IsStronglyLeftMetricallyDiffAt F x₀ ↔ IsLeftMetricallyDiffAt F x₀ ∧
      ∃ L > 0, ∃ δ > 0, ∀ x, 0 < x₀ - x → x₀ - x < δ → ∀ y ∈ F x₀,
        Metric.hausdorffDist (anchoredDividedDiffSet F x₀ x y)
          (leftMetricDerivAnchored F x₀ y : Set E) ≤ L * |x - x₀| := by
  simp [isLeftMetricallyAlphaDiffAt_iff_forall]

/-- Constructor for `IsStronglyLeftMetricallyDiffAt` from a candidate anchored derivative `D`. -/
theorem isStronglyLeftMetricallyDiffAt_of_le_mul {F : ℝ → NonemptyCompacts E}
    {D : E → NonemptyCompacts E} {x₀ L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ)
    (hbound : ∀ x, 0 < x₀ - x → x₀ - x < δ → ∀ y ∈ F x₀,
      Metric.hausdorffDist (anchoredDividedDiffSet F x₀ x y) (D y : Set E) ≤ L * |x - x₀|) :
    IsStronglyLeftMetricallyDiffAt F x₀ :=
  isLeftMetricallyAlphaDiffAt_of_le_mul_rpow (D := D) one_pos hL hδ fun x hxpos hxlt y hy ↦ by
    simpa only [Real.rpow_one] using hbound x hxpos hxlt y hy

/-- Two-sided metric $\alpha$-differentiability of `F` at `x₀`. -/
def IsMetricallyAlphaDiffAt (F : ℝ → NonemptyCompacts E) (α : ℝ) (x₀ : ℝ) : Prop :=
  IsRightMetricallyAlphaDiffAt F α x₀ ∧ IsLeftMetricallyAlphaDiffAt F α x₀

theorem isMetricallyAlphaDiffAt_def (F : ℝ → NonemptyCompacts E) (α : ℝ) (x₀ : ℝ) :
    IsMetricallyAlphaDiffAt F α x₀ =
      (IsRightMetricallyAlphaDiffAt F α x₀ ∧ IsLeftMetricallyAlphaDiffAt F α x₀) := rfl

@[simp, grind =]
theorem isMetricallyAlphaDiffAt_iff {F : ℝ → NonemptyCompacts E} {α x₀ : ℝ} :
    IsMetricallyAlphaDiffAt F α x₀ ↔
      IsRightMetricallyAlphaDiffAt F α x₀ ∧ IsLeftMetricallyAlphaDiffAt F α x₀ := Iff.rfl

/-- Positivity of `α` from `IsMetricallyAlphaDiffAt F α x₀`. -/
theorem IsMetricallyAlphaDiffAt.alpha_pos {F : ℝ → NonemptyCompacts E} {α x₀ : ℝ}
    (h : IsMetricallyAlphaDiffAt F α x₀) : 0 < α := h.1.alpha_pos

/-- Underlying two-sided metric differentiability from `IsMetricallyAlphaDiffAt F α x₀`. -/
theorem IsMetricallyAlphaDiffAt.isMetricallyDiffAt {F : ℝ → NonemptyCompacts E} {α x₀ : ℝ}
    (h : IsMetricallyAlphaDiffAt F α x₀) : IsMetricallyDiffAt F x₀ :=
  ⟨h.1.isRightMetricallyDiffAt, h.2.isLeftMetricallyDiffAt⟩

/-- Two-sided strong metric differentiability of `F` at `x₀`. -/
def IsStronglyMetricallyDiffAt (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) : Prop :=
  IsStronglyRightMetricallyDiffAt F x₀ ∧ IsStronglyLeftMetricallyDiffAt F x₀

theorem isStronglyMetricallyDiffAt_def (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) :
    IsStronglyMetricallyDiffAt F x₀ =
      (IsStronglyRightMetricallyDiffAt F x₀ ∧ IsStronglyLeftMetricallyDiffAt F x₀) := rfl

@[simp, grind =]
theorem isStronglyMetricallyDiffAt_iff {F : ℝ → NonemptyCompacts E} {x₀ : ℝ} :
    IsStronglyMetricallyDiffAt F x₀ ↔
      IsStronglyRightMetricallyDiffAt F x₀ ∧ IsStronglyLeftMetricallyDiffAt F x₀ := Iff.rfl

/-- Equivalence between `IsStronglyMetricallyDiffAt F x₀` and `IsMetricallyAlphaDiffAt F 1 x₀`. -/
theorem isStronglyMetricallyDiffAt_iff_alpha_one {F : ℝ → NonemptyCompacts E} {x₀ : ℝ} :
    IsStronglyMetricallyDiffAt F x₀ ↔ IsMetricallyAlphaDiffAt F 1 x₀ := by simp

/-- Underlying two-sided metric differentiability from `IsStronglyMetricallyDiffAt F x₀`. -/
theorem IsStronglyMetricallyDiffAt.isMetricallyDiffAt {F : ℝ → NonemptyCompacts E} {x₀ : ℝ}
    (h : IsStronglyMetricallyDiffAt F x₀) : IsMetricallyDiffAt F x₀ :=
  (isStronglyMetricallyDiffAt_iff_alpha_one.mp h).isMetricallyDiffAt

end AlphaDifferentiability

/-! ### Real-valued functions with Hölder continuous derivatives -/

section HolderDerivative

private lemma holder_deriv_anchored_bound {f : ℝ → ℝ} {U : Set ℝ} {x₀ α C δ : ℝ}
    (hδ : 0 < δ) (hball : Metric.ball x₀ δ ⊆ U) (hf : ∀ x ∈ U, DifferentiableAt ℝ f x)
    (hα : 0 < α) (hC : 0 ≤ C)
    (hholder : ∀ x ∈ U, ∀ y ∈ U, |deriv f x - deriv f y| ≤ C * |x - y| ^ α)
    {x : ℝ} (hne : x ≠ x₀) (hx : |x - x₀| < δ) {y : ℝ}
    (hy : y ∈ ({f x₀} : NonemptyCompacts ℝ)) :
    Metric.hausdorffDist (anchoredDividedDiffSet (fun t ↦ {f t}) x₀ x y)
      (({deriv f x₀} : NonemptyCompacts ℝ) : Set ℝ) ≤ C * |x - x₀| ^ α := by
  rw [NonemptyCompacts.mem_singleton] at hy; subst hy
  have hab : min x₀ x < max x₀ x := min_lt_max.mpr hne.symm
  have hIcc : Set.Icc (min x₀ x) (max x₀ x) ⊆ U := fun z hz ↦ hball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    rcases le_total x₀ x with hle | hle
    · rw [min_eq_left hle, max_eq_right hle] at hz
      rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hx
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    · rw [min_eq_right hle, max_eq_left hle] at hz
      rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hx
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hab
    (fun z hz ↦ (hf z (hIcc hz)).continuousAt.continuousWithinAt)
    (fun z hz ↦ (hf z (hIcc (Set.Ioo_subset_Icc_self hz))).differentiableWithinAt)
  have hsmul : (x - x₀)⁻¹ • (f x - f x₀) = deriv f c := by
    rw [smul_eq_mul, inv_mul_eq_div, hslope]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [min_eq_right hlt.le, max_eq_left hlt.le]
      have h1 : x₀ - x ≠ 0 := sub_ne_zero.mpr hlt.ne'
      have h2 : x - x₀ ≠ 0 := sub_ne_zero.mpr hlt.ne
      field_simp; ring
    · rw [min_eq_left hgt.le, max_eq_right hgt.le]
  have hc_le : |c - x₀| ≤ |x - x₀| := by
    rcases le_total x₀ x with hle | hle
    · rw [min_eq_left hle, max_eq_right hle] at hc
      rw [abs_of_pos (sub_pos.mpr hc.1), abs_of_nonneg (sub_nonneg.mpr hle)]
      exact sub_le_sub_right hc.2.le x₀
    · rw [min_eq_right hle, max_eq_left hle] at hc
      rw [abs_sub_comm c x₀, abs_sub_comm x x₀, abs_of_pos (sub_pos.mpr hc.2),
        abs_of_nonneg (sub_nonneg.mpr hle)]
      exact sub_le_sub_left hc.1.le x₀
  rw [anchoredDividedDiffSet_singleton, hsmul, NonemptyCompacts.coe_singleton,
    Metric.hausdorffDist_singleton, Real.dist_eq]
  exact (hholder c (hIcc (Set.Ioo_subset_Icc_self hc)) x₀ (hball (Metric.mem_ball_self hδ))).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hc_le hα.le) hC)

/-- Any real-valued function `f : ℝ → ℝ` differentiable on `U ∈ nhds x₀` whose derivative satisfies
`|deriv f x - deriv f y| ≤ C * |x - y| ^ α` on `U` (`α ∈ (0, 1]`, `0 ≤ C`) generates a singleton
multifunction `x ↦ {f x}` that is metrically $\alpha$-differentiable at `x₀`. -/
theorem isMetricallyAlphaDiffAt_singleton_of_holder_deriv {f : ℝ → ℝ} {U : Set ℝ} {x₀ α C : ℝ}
    (hU : U ∈ nhds x₀) (hf : ∀ x ∈ U, DifferentiableAt ℝ f x) (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hC : 0 ≤ C) (hholder : ∀ x ∈ U, ∀ y ∈ U, |deriv f x - deriv f y| ≤ C * |x - y| ^ α) :
    IsMetricallyAlphaDiffAt (fun x ↦ ({f x} : NonemptyCompacts ℝ)) α x₀ := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  exact ⟨isRightMetricallyAlphaDiffAt_of_le_mul_rpow (D := fun _ ↦ {deriv f x₀}) hα.1 hC hδ
      fun x hxpos hxlt y hy ↦ holder_deriv_anchored_bound hδ hball hf hα.1 hC hholder
        (sub_pos.mp hxpos).ne' (by rwa [abs_of_pos hxpos]) hy,
    isLeftMetricallyAlphaDiffAt_of_le_mul_rpow (D := fun _ ↦ {deriv f x₀}) hα.1 hC hδ
      fun x hxpos hxlt y hy ↦ holder_deriv_anchored_bound hδ hball hf hα.1 hC hholder
        (sub_pos.mp hxpos).ne (by rwa [abs_sub_comm, abs_of_pos hxpos]) hy⟩

/-- Specialization of `isMetricallyAlphaDiffAt_singleton_of_holder_deriv` taking `HolderOnWith` on
`deriv f`. -/
theorem isMetricallyAlphaDiffAt_singleton_of_holderOnWith_deriv {f : ℝ → ℝ} {U : Set ℝ} {x₀ : ℝ}
    {C α : ℝ≥0} (hU : U ∈ nhds x₀) (hf : ∀ x ∈ U, DifferentiableAt ℝ f x) (hα₀ : 0 < α)
    (hα₁ : (α : ℝ) ≤ 1) (hH : HolderOnWith C α (deriv f) U) :
    IsMetricallyAlphaDiffAt (fun x ↦ ({f x} : NonemptyCompacts ℝ)) (α : ℝ) x₀ :=
  isMetricallyAlphaDiffAt_singleton_of_holder_deriv hU hf ⟨NNReal.coe_pos.mpr hα₀, hα₁⟩
    C.coe_nonneg fun x hx y hy ↦ by simpa only [Real.dist_eq] using hH.dist_le hx hy

end HolderDerivative

/-! ### Order $1 + \alpha$ and $O(|x - x_0|^2)$ Hausdorff approximation bounds -/

section HighOrderBoundsSet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Right-sided quantitative order $1 + \alpha$ bound at the `Set` level. -/
theorem hausdorffDist_rightLocalLinearApproxSet_le_mul_rpow {F : ℝ → NonemptyCompacts E}
    {α x₀ L δ : ℝ} (hα : 0 < α) (hL : 0 ≤ L)
    (hright : ∀ x, 0 < x - x₀ → x - x₀ < δ → ∀ y ∈ F x₀,
      Metric.hausdorffDist (anchoredDividedDiffSet F x₀ x y)
        (rightMetricDerivAnchored F x₀ y : Set E) ≤ L * |x - x₀| ^ α)
    {x : ℝ} (hx₀ : x₀ ≤ x) (hx : x - x₀ < δ) :
    Metric.hausdorffDist (F x : Set E) (rightLocalLinearApproxSet F x₀ x) ≤
      L * |x - x₀| ^ (1 + α) := by
  have h1α : 1 + α ≠ 0 := by linarith
  refine hausdorffDist_rightLocalLinearApproxSet_le_of_forall_le
    (mul_nonneg hL (Real.rpow_nonneg (abs_nonneg _) _)) fun y₀ hy₀ ↦ ?_
  rw [hausdorffDist_rightLocalLinearApproxAnchored F x₀ x hy₀, Metric.hausdorffDist_comm,
    Real.rpow_add' (abs_nonneg _) h1α, Real.rpow_one, ← mul_assoc, mul_comm L |x - x₀|, mul_assoc]
  rcases hx₀.eq_or_lt with rfl | hgt
  · simp
  · exact mul_le_mul_of_nonneg_left (hright x (sub_pos.mpr hgt) hx y₀ hy₀) (abs_nonneg _)

/-- Left-sided quantitative order $1 + \alpha$ bound at the `Set` level. -/
theorem hausdorffDist_leftLocalLinearApproxSet_le_mul_rpow {F : ℝ → NonemptyCompacts E}
    {α x₀ L δ : ℝ} (hα : 0 < α) (hL : 0 ≤ L)
    (hleft : ∀ x, 0 < x₀ - x → x₀ - x < δ → ∀ y ∈ F x₀,
      Metric.hausdorffDist (anchoredDividedDiffSet F x₀ x y)
        (leftMetricDerivAnchored F x₀ y : Set E) ≤ L * |x - x₀| ^ α)
    {x : ℝ} (hx₀ : x ≤ x₀) (hx : x₀ - x < δ) :
    Metric.hausdorffDist (F x : Set E) (leftLocalLinearApproxSet F x₀ x) ≤
      L * |x - x₀| ^ (1 + α) := by
  have h1α : 1 + α ≠ 0 := by linarith
  refine hausdorffDist_leftLocalLinearApproxSet_le_of_forall_le
    (mul_nonneg hL (Real.rpow_nonneg (abs_nonneg _) _)) fun y₀ hy₀ ↦ ?_
  rw [hausdorffDist_leftLocalLinearApproxAnchored F x₀ x hy₀, Metric.hausdorffDist_comm,
    Real.rpow_add' (abs_nonneg _) h1α, Real.rpow_one, ← mul_assoc, mul_comm L |x - x₀|, mul_assoc]
  rcases hx₀.eq_or_lt with rfl | hlt
  · simp
  · exact mul_le_mul_of_nonneg_left (hleft x (sub_pos.mpr hlt) hx y₀ hy₀) (abs_nonneg _)

/-- Quantitative two-sided order $1 + \alpha$ Hausdorff approximation bound at the `Set` level
preserving the exact constant `L` on `|x - x₀| < δ`. -/
theorem hausdorffDist_localLinearApproxSet_le_mul_rpow {F : ℝ → NonemptyCompacts E}
    {α x₀ L δ : ℝ} (hα : 0 < α) (hL : 0 ≤ L)
    (hright : ∀ x, 0 < x - x₀ → x - x₀ < δ → ∀ y ∈ F x₀,
      Metric.hausdorffDist (anchoredDividedDiffSet F x₀ x y)
        (rightMetricDerivAnchored F x₀ y : Set E) ≤ L * |x - x₀| ^ α)
    (hleft : ∀ x, 0 < x₀ - x → x₀ - x < δ → ∀ y ∈ F x₀,
      Metric.hausdorffDist (anchoredDividedDiffSet F x₀ x y)
        (leftMetricDerivAnchored F x₀ y : Set E) ≤ L * |x - x₀| ^ α)
    {x : ℝ} (hx : |x - x₀| < δ) :
    Metric.hausdorffDist (F x : Set E) (localLinearApproxSet F x₀ x) ≤
      L * |x - x₀| ^ (1 + α) := by
  classical
  by_cases hle : x₀ ≤ x
  · rw [localLinearApproxSet_of_le hle]
    exact hausdorffDist_rightLocalLinearApproxSet_le_mul_rpow hα hL hright hle
      (abs_of_nonneg (sub_nonneg.mpr hle) ▸ hx)
  · push Not at hle
    rw [localLinearApproxSet_of_lt hle]
    exact hausdorffDist_leftLocalLinearApproxSet_le_mul_rpow hα hL hleft hle.le
      (by rwa [abs_sub_comm, abs_of_pos (sub_pos.mpr hle)] at hx)

/-- If `F` is metrically $\alpha$-differentiable at `x₀`, then there exists `L > 0` such that
`Metric.hausdorffDist (F x : Set E) (localLinearApproxSet F x₀ x) ≤ L * |x - x₀| ^ (1 + α)`
eventually near `x₀`. -/
theorem IsMetricallyAlphaDiffAt.exists_hausdorffDist_localLinearApproxSet_le
    {F : ℝ → NonemptyCompacts E} {α x₀ : ℝ} (hF : IsMetricallyAlphaDiffAt F α x₀) :
    ∃ L > 0, ∀ᶠ x in nhds x₀,
      Metric.hausdorffDist (F x : Set E) (localLinearApproxSet F x₀ x) ≤
        L * |x - x₀| ^ (1 + α) := by
  obtain ⟨hα, _, L₁, hL₁, δ₁, hδ₁, hR⟩ := isRightMetricallyAlphaDiffAt_iff_forall.mp hF.1
  obtain ⟨_, _, L₂, hL₂, δ₂, hδ₂, hL⟩ := isLeftMetricallyAlphaDiffAt_iff_forall.mp hF.2
  refine ⟨max L₁ L₂, lt_of_lt_of_le hL₁ (le_max_left L₁ L₂), ?_⟩
  filter_upwards [Metric.ball_mem_nhds x₀ (lt_min hδ₁ hδ₂)] with x hx
  rw [Metric.mem_ball, Real.dist_eq] at hx
  exact hausdorffDist_localLinearApproxSet_le_mul_rpow hα (hL₁.le.trans (le_max_left L₁ L₂))
    (fun t htpos htlt y hy ↦ (hR t htpos (htlt.trans_le (min_le_left _ _)) y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_left L₁ L₂) (Real.rpow_nonneg (abs_nonneg _) α)))
    (fun t htpos htlt y hy ↦ (hL t htpos (htlt.trans_le (min_le_right _ _)) y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_right L₁ L₂) (Real.rpow_nonneg (abs_nonneg _) α))) hx

/-- Set-level quadratic $O(|x - x_0|^2)$ approximation rate under `IsStronglyMetricallyDiffAt`. -/
theorem IsStronglyMetricallyDiffAt.isBigO_hausdorffDist_localLinearApproxSet
    {F : ℝ → NonemptyCompacts E} {x₀ : ℝ} (hF : IsStronglyMetricallyDiffAt F x₀) :
    Asymptotics.IsBigO (nhds x₀)
      (fun x ↦ Metric.hausdorffDist (F x : Set E) (localLinearApproxSet F x₀ x))
      (fun x ↦ |x - x₀| ^ 2) := by
  obtain ⟨L, _, hbound⟩ :=
    (isStronglyMetricallyDiffAt_iff_alpha_one.mp hF).exists_hausdorffDist_localLinearApproxSet_le
  refine Asymptotics.IsBigO.of_bound L ?_
  filter_upwards [hbound] with x hx
  have hsq : |x - x₀| ^ (1 + (1 : ℝ)) = |x - x₀| ^ 2 := by
    rw [show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [Real.norm_of_nonneg Metric.hausdorffDist_nonneg, Real.norm_of_nonneg (sq_nonneg _)]
  exact hsq ▸ hx

end HighOrderBoundsSet

section HighOrderBoundsComplete

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Quantitative two-sided order $1 + \alpha$ Hausdorff approximation bound on `NonemptyCompacts E`
preserving the exact constant `L` on `|x - x₀| < δ`. -/
theorem dist_localLinearApprox_le_mul_rpow {F : ℝ → NonemptyCompacts E}
    {α x₀ L δ : ℝ} (hα : 0 < α) (hL : 0 ≤ L)
    (hright : ∀ x, 0 < x - x₀ → x - x₀ < δ → ∀ y ∈ F x₀,
      Metric.hausdorffDist (anchoredDividedDiffSet F x₀ x y)
        (rightMetricDerivAnchored F x₀ y : Set E) ≤ L * |x - x₀| ^ α)
    (hleft : ∀ x, 0 < x₀ - x → x₀ - x < δ → ∀ y ∈ F x₀,
      Metric.hausdorffDist (anchoredDividedDiffSet F x₀ x y)
        (leftMetricDerivAnchored F x₀ y : Set E) ≤ L * |x - x₀| ^ α)
    {x : ℝ} (hx : |x - x₀| < δ) :
    dist (F x) (localLinearApprox F x₀ x) ≤ L * |x - x₀| ^ (1 + α) := by
  rw [NonemptyCompacts.dist_eq, coe_localLinearApprox]
  exact hausdorffDist_localLinearApproxSet_le_mul_rpow hα hL hright hleft hx

/-- Order $1 + \alpha$ approximation rate of `localLinearApprox` under `IsMetricallyAlphaDiffAt`. -/
theorem IsMetricallyAlphaDiffAt.exists_dist_localLinearApprox_le {F : ℝ → NonemptyCompacts E}
    {α x₀ : ℝ} (hF : IsMetricallyAlphaDiffAt F α x₀) :
    ∃ L > 0, ∀ᶠ x in nhds x₀,
      dist (F x) (localLinearApprox F x₀ x) ≤ L * |x - x₀| ^ (1 + α) := by
  simpa only [NonemptyCompacts.dist_eq, coe_localLinearApprox] using
    hF.exists_hausdorffDist_localLinearApproxSet_le

/-- Quadratic $O(|x - x_0|^2)$ approximation rate of `localLinearApprox` under
`IsStronglyMetricallyDiffAt`. -/
theorem IsStronglyMetricallyDiffAt.isBigO_dist_localLinearApprox {F : ℝ → NonemptyCompacts E}
    {x₀ : ℝ} (hF : IsStronglyMetricallyDiffAt F x₀) :
    Asymptotics.IsBigO (nhds x₀)
      (fun x ↦ dist (F x) (localLinearApprox F x₀ x)) (fun x ↦ |x - x₀| ^ 2) := by
  simpa only [NonemptyCompacts.dist_eq, coe_localLinearApprox] using
    hF.isBigO_hausdorffDist_localLinearApproxSet

end HighOrderBoundsComplete

/-! ### Linear isometry transport -/

section LinearIsometryTransport

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- Transport of `rightLocalLinearApproxAnchored` across `e : E ≃ₗᵢ[ℝ] E'` at `y ∈ F x₀`. -/
theorem rightLocalLinearApproxAnchored_mapLinearIsometryEquiv (e : E ≃ₗᵢ[ℝ] E')
    (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) {y : E} (hy : y ∈ F x₀) (x : ℝ) :
    rightLocalLinearApproxAnchored (fun t ↦ mapLinearIsometryEquiv e (F t)) x₀ (e y) x =
      mapLinearIsometryEquiv e (rightLocalLinearApproxAnchored F x₀ y x) := by
  rw [rightLocalLinearApproxAnchored_def, rightLocalLinearApproxAnchored_def,
    rightMetricDerivAnchored_mapLinearIsometryEquiv e F x₀ hy, mapLinearIsometryEquiv_add,
    mapLinearIsometryEquiv_singleton, mapLinearIsometryEquiv_smul]

/-- Transport of `leftLocalLinearApproxAnchored` across `e : E ≃ₗᵢ[ℝ] E'` at `y ∈ F x₀`. -/
theorem leftLocalLinearApproxAnchored_mapLinearIsometryEquiv (e : E ≃ₗᵢ[ℝ] E')
    (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) {y : E} (hy : y ∈ F x₀) (x : ℝ) :
    leftLocalLinearApproxAnchored (fun t ↦ mapLinearIsometryEquiv e (F t)) x₀ (e y) x =
      mapLinearIsometryEquiv e (leftLocalLinearApproxAnchored F x₀ y x) := by
  rw [leftLocalLinearApproxAnchored_def, leftLocalLinearApproxAnchored_def,
    leftMetricDerivAnchored_mapLinearIsometryEquiv e F x₀ hy, mapLinearIsometryEquiv_add,
    mapLinearIsometryEquiv_singleton, mapLinearIsometryEquiv_smul]

/-- Transport of `localLinearApproxAnchored` across `e : E ≃ₗᵢ[ℝ] E'` at `y ∈ F x₀`. -/
theorem localLinearApproxAnchored_mapLinearIsometryEquiv (e : E ≃ₗᵢ[ℝ] E')
    (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) {y : E} (hy : y ∈ F x₀) (x : ℝ) :
    localLinearApproxAnchored (fun t ↦ mapLinearIsometryEquiv e (F t)) x₀ (e y) x =
      mapLinearIsometryEquiv e (localLinearApproxAnchored F x₀ y x) := by
  classical
  by_cases hx : x₀ ≤ x
  · rw [localLinearApproxAnchored_of_le hx, localLinearApproxAnchored_of_le hx,
      rightLocalLinearApproxAnchored_mapLinearIsometryEquiv e F x₀ hy x]
  · push Not at hx
    rw [localLinearApproxAnchored_of_lt hx, localLinearApproxAnchored_of_lt hx,
      leftLocalLinearApproxAnchored_mapLinearIsometryEquiv e F x₀ hy x]

/-- Transport of `rightLocalLinearApproxSet` across `e : E ≃ₗᵢ[ℝ] E'`. -/
theorem rightLocalLinearApproxSet_mapLinearIsometryEquiv (e : E ≃ₗᵢ[ℝ] E')
    (F : ℝ → NonemptyCompacts E) (x₀ x : ℝ) :
    rightLocalLinearApproxSet (fun t ↦ mapLinearIsometryEquiv e (F t)) x₀ x =
      e '' rightLocalLinearApproxSet F x₀ x := by
  ext w; simp only [mem_rightLocalLinearApproxSet_iff, mem_mapLinearIsometryEquiv_iff, mem_image]
  constructor
  · rintro ⟨y', hy', hw⟩
    rw [← e.apply_symm_apply y',
      rightLocalLinearApproxAnchored_mapLinearIsometryEquiv e F x₀ hy' x,
      mem_mapLinearIsometryEquiv_iff] at hw
    exact ⟨e.symm w, ⟨e.symm y', hy', hw⟩, e.apply_symm_apply w⟩
  · rintro ⟨z, ⟨y, hy, hz⟩, rfl⟩
    refine ⟨e y, by simpa using hy, ?_⟩
    rw [rightLocalLinearApproxAnchored_mapLinearIsometryEquiv e F x₀ hy x]; simpa using hz

/-- Transport of `leftLocalLinearApproxSet` across `e : E ≃ₗᵢ[ℝ] E'`. -/
theorem leftLocalLinearApproxSet_mapLinearIsometryEquiv (e : E ≃ₗᵢ[ℝ] E')
    (F : ℝ → NonemptyCompacts E) (x₀ x : ℝ) :
    leftLocalLinearApproxSet (fun t ↦ mapLinearIsometryEquiv e (F t)) x₀ x =
      e '' leftLocalLinearApproxSet F x₀ x := by
  ext w; simp only [mem_leftLocalLinearApproxSet_iff, mem_mapLinearIsometryEquiv_iff, mem_image]
  constructor
  · rintro ⟨y', hy', hw⟩
    rw [← e.apply_symm_apply y',
      leftLocalLinearApproxAnchored_mapLinearIsometryEquiv e F x₀ hy' x,
      mem_mapLinearIsometryEquiv_iff] at hw
    exact ⟨e.symm w, ⟨e.symm y', hy', hw⟩, e.apply_symm_apply w⟩
  · rintro ⟨z, ⟨y, hy, hz⟩, rfl⟩
    refine ⟨e y, by simpa using hy, ?_⟩
    rw [leftLocalLinearApproxAnchored_mapLinearIsometryEquiv e F x₀ hy x]; simpa using hz

/-- Transport of `localLinearApproxSet` across `e : E ≃ₗᵢ[ℝ] E'`. -/
theorem localLinearApproxSet_mapLinearIsometryEquiv (e : E ≃ₗᵢ[ℝ] E')
    (F : ℝ → NonemptyCompacts E) (x₀ x : ℝ) :
    localLinearApproxSet (fun t ↦ mapLinearIsometryEquiv e (F t)) x₀ x =
      e '' localLinearApproxSet F x₀ x := by
  classical
  by_cases hx : x₀ ≤ x
  · rw [localLinearApproxSet_of_le hx, localLinearApproxSet_of_le hx,
      rightLocalLinearApproxSet_mapLinearIsometryEquiv]
  · push Not at hx
    rw [localLinearApproxSet_of_lt hx, localLinearApproxSet_of_lt hx,
      leftLocalLinearApproxSet_mapLinearIsometryEquiv]

@[simp]
theorem isRightMetricallyAlphaDiffAt_mapLinearIsometryEquiv_iff (e : E ≃ₗᵢ[ℝ] E')
    {F : ℝ → NonemptyCompacts E} {α x₀ : ℝ} :
    IsRightMetricallyAlphaDiffAt (fun t ↦ mapLinearIsometryEquiv e (F t)) α x₀ ↔
      IsRightMetricallyAlphaDiffAt F α x₀ := by
  rw [isRightMetricallyAlphaDiffAt_iff_forall, isRightMetricallyAlphaDiffAt_iff_forall,
    isRightMetricallyDiffAt_mapLinearIsometryEquiv_iff e]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    exists_congr fun L ↦ and_congr_right fun _ ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦
      forall_congr' fun x ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ⟨fun h y hy ↦ ?_,
        fun h y' hy' ↦ ?_⟩
  · have hle := h (e y) (by simpa using hy)
    rwa [rightMetricDerivAnchored_mapLinearIsometryEquiv e F x₀ hy, coe_mapLinearIsometryEquiv,
      anchoredDividedDiffSet_mapLinearIsometryEquiv, Metric.hausdorffDist_image e.isometry] at hle
  · rw [mem_mapLinearIsometryEquiv_iff] at hy'
    conv_lhs =>
      rw [← e.apply_symm_apply y', rightMetricDerivAnchored_mapLinearIsometryEquiv e F x₀ hy',
        coe_mapLinearIsometryEquiv, anchoredDividedDiffSet_mapLinearIsometryEquiv,
        Metric.hausdorffDist_image e.isometry]
    exact h (e.symm y') hy'

@[simp]
theorem isLeftMetricallyAlphaDiffAt_mapLinearIsometryEquiv_iff (e : E ≃ₗᵢ[ℝ] E')
    {F : ℝ → NonemptyCompacts E} {α x₀ : ℝ} :
    IsLeftMetricallyAlphaDiffAt (fun t ↦ mapLinearIsometryEquiv e (F t)) α x₀ ↔
      IsLeftMetricallyAlphaDiffAt F α x₀ := by
  rw [isLeftMetricallyAlphaDiffAt_iff_forall, isLeftMetricallyAlphaDiffAt_iff_forall,
    isLeftMetricallyDiffAt_mapLinearIsometryEquiv_iff e]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    exists_congr fun L ↦ and_congr_right fun _ ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦
      forall_congr' fun x ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ⟨fun h y hy ↦ ?_,
        fun h y' hy' ↦ ?_⟩
  · have hle := h (e y) (by simpa using hy)
    rwa [leftMetricDerivAnchored_mapLinearIsometryEquiv e F x₀ hy, coe_mapLinearIsometryEquiv,
      anchoredDividedDiffSet_mapLinearIsometryEquiv, Metric.hausdorffDist_image e.isometry] at hle
  · rw [mem_mapLinearIsometryEquiv_iff] at hy'
    conv_lhs =>
      rw [← e.apply_symm_apply y', leftMetricDerivAnchored_mapLinearIsometryEquiv e F x₀ hy',
        coe_mapLinearIsometryEquiv, anchoredDividedDiffSet_mapLinearIsometryEquiv,
        Metric.hausdorffDist_image e.isometry]
    exact h (e.symm y') hy'

/-- Invariance of `IsMetricallyAlphaDiffAt` under `e : E ≃ₗᵢ[ℝ] E'`. -/
theorem isMetricallyAlphaDiffAt_mapLinearIsometryEquiv_iff (e : E ≃ₗᵢ[ℝ] E')
    {F : ℝ → NonemptyCompacts E} {α x₀ : ℝ} :
    IsMetricallyAlphaDiffAt (fun t ↦ mapLinearIsometryEquiv e (F t)) α x₀ ↔
      IsMetricallyAlphaDiffAt F α x₀ := by simp

/-- Invariance of `IsStronglyRightMetricallyDiffAt` under `e : E ≃ₗᵢ[ℝ] E'`. -/
theorem isStronglyRightMetricallyDiffAt_mapLinearIsometryEquiv_iff (e : E ≃ₗᵢ[ℝ] E')
    {F : ℝ → NonemptyCompacts E} {x₀ : ℝ} :
    IsStronglyRightMetricallyDiffAt (fun t ↦ mapLinearIsometryEquiv e (F t)) x₀ ↔
      IsStronglyRightMetricallyDiffAt F x₀ := by simp

/-- Invariance of `IsStronglyLeftMetricallyDiffAt` under `e : E ≃ₗᵢ[ℝ] E'`. -/
theorem isStronglyLeftMetricallyDiffAt_mapLinearIsometryEquiv_iff (e : E ≃ₗᵢ[ℝ] E')
    {F : ℝ → NonemptyCompacts E} {x₀ : ℝ} :
    IsStronglyLeftMetricallyDiffAt (fun t ↦ mapLinearIsometryEquiv e (F t)) x₀ ↔
      IsStronglyLeftMetricallyDiffAt F x₀ := by simp

/-- Invariance of `IsStronglyMetricallyDiffAt` under `e : E ≃ₗᵢ[ℝ] E'`. -/
theorem isStronglyMetricallyDiffAt_mapLinearIsometryEquiv_iff (e : E ≃ₗᵢ[ℝ] E')
    {F : ℝ → NonemptyCompacts E} {x₀ : ℝ} :
    IsStronglyMetricallyDiffAt (fun t ↦ mapLinearIsometryEquiv e (F t)) x₀ ↔
      IsStronglyMetricallyDiffAt F x₀ := by simp

end LinearIsometryTransport

section LinearIsometryTransportComplete

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']

@[simp]
theorem mapLinearIsometryEquiv_rightLocalLinearApprox (e : E ≃ₗᵢ[ℝ] E')
    (F : ℝ → NonemptyCompacts E) (x₀ x : ℝ) :
    mapLinearIsometryEquiv e (rightLocalLinearApprox F x₀ x) =
      rightLocalLinearApprox (fun t ↦ mapLinearIsometryEquiv e (F t)) x₀ x := by
  apply NonemptyCompacts.ext
  rw [coe_mapLinearIsometryEquiv, coe_rightLocalLinearApprox, coe_rightLocalLinearApprox,
    rightLocalLinearApproxSet_mapLinearIsometryEquiv]

@[simp]
theorem mapLinearIsometryEquiv_leftLocalLinearApprox (e : E ≃ₗᵢ[ℝ] E')
    (F : ℝ → NonemptyCompacts E) (x₀ x : ℝ) :
    mapLinearIsometryEquiv e (leftLocalLinearApprox F x₀ x) =
      leftLocalLinearApprox (fun t ↦ mapLinearIsometryEquiv e (F t)) x₀ x := by
  apply NonemptyCompacts.ext
  rw [coe_mapLinearIsometryEquiv, coe_leftLocalLinearApprox, coe_leftLocalLinearApprox,
    leftLocalLinearApproxSet_mapLinearIsometryEquiv]

@[simp]
theorem mapLinearIsometryEquiv_localLinearApprox (e : E ≃ₗᵢ[ℝ] E')
    (F : ℝ → NonemptyCompacts E) (x₀ x : ℝ) :
    mapLinearIsometryEquiv e (localLinearApprox F x₀ x) =
      localLinearApprox (fun t ↦ mapLinearIsometryEquiv e (F t)) x₀ x := by
  classical
  by_cases hx : x₀ ≤ x
  · rw [localLinearApprox_of_le hx, localLinearApprox_of_le hx,
      mapLinearIsometryEquiv_rightLocalLinearApprox]
  · push Not at hx
    rw [localLinearApprox_of_lt hx, localLinearApprox_of_lt hx,
      mapLinearIsometryEquiv_leftLocalLinearApprox]

end LinearIsometryTransportComplete

end Papers.arxiv_2403_02858.SetValuedMap
