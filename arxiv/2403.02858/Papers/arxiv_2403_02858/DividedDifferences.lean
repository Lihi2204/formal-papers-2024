module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nira Dyn, Elza Farkhi, and Alona Mokhov,
   "Metrically differentiable set-valued functions and their local linear approximants",
   arXiv:2403.02858 (v1), https://arxiv.org/abs/2403.02858. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2403_02858.Preliminaries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# First Metric Divided Differences and One-Sided Metric Derivatives

First-order anchored and unanchored metric divided differences, one-sided and two-sided metric
differentiability, uniqueness and compactness of metric derivatives, continuous modulus
characterizations, continuity and boundary-support properties, and linear-isometry transport for
univariate multifunctions into `TopologicalSpace.NonemptyCompacts E`.

## Main declarations

- `SetValuedMap.anchoredDividedDiffSet`, `SetValuedMap.anchoredDividedDiff`,
  `SetValuedMap.coe_eq_biUnion_anchoredDividedDiffSet`,
  `SetValuedMap.eventually_anchoredDividedDiffSet_eq_singleton_zero_of_mem_interior_graphOn`:
  anchored first metric divided difference $[x_0, x]^M F|_{y_0}$ and graph-interior vanishing.
- `SetValuedMap.dividedDiffSet`, `SetValuedMap.dividedDiff`, `SetValuedMap.dividedDiff_comm`,
  `SetValuedMap.setNorm_dividedDiff`, `SetValuedMap.lipschitzOnWith_iff_setNorm_dividedDiff_le`,
  `SetValuedMap.dividedDiff_singleton`: first metric divided difference $[x_0, x]^M F$.
- `SetValuedMap.HasRightMetricDerivAt`, `SetValuedMap.HasLeftMetricDerivAt`,
  `SetValuedMap.IsRightMetricallyDiffAt`, `SetValuedMap.IsLeftMetricallyDiffAt`,
  `SetValuedMap.IsMetricallyDiffAt`, `SetValuedMap.rightMetricDerivAnchored`,
  `SetValuedMap.leftMetricDerivAnchored`, `SetValuedMap.rightMetricDerivField`,
  `SetValuedMap.leftMetricDerivField`: metric differentiability and anchored derivatives.
- `SetValuedMap.isRightMetricallyDiffAt_iff_exists_nonempty_set`,
  `SetValuedMap.isCompact_anchoredDerivGraph_of_hasRightMetricDerivAt`,
  `SetValuedMap.rightMetricDeriv`, `SetValuedMap.leftMetricDeriv`,
  `SetValuedMap.IsRightMetricallyDiffAt.tendsto_dividedDiff`,
  `SetValuedMap.hasRightMetricDerivAt_iff_exists_modulus`: completeness and modulus
  characterizations and unanchored metric derivatives $D^M_\pm F(x_0)$.
- `SetValuedMap.IsRightMetricallyDiffAt.continuousWithinAt`,
  `SetValuedMap.IsMetricallyDiffAt.continuousAt`,
  `SetValuedMap.rightMetricDerivAnchored_eq_singleton_zero_of_eqOn_Ioo`,
  `SetValuedMap.mem_frontier_graphOn_of_rightMetricDerivAnchored_ne_singleton_zero`: continuity,
  constant multifunctions, and localization to $\partial \mathrm{Graph}(F)$.

## Source correspondence

- `arXiv:2403.02858v1`, Section 3 (`\label{Sect_MetricDD_MetricDeriv}`, lines 322--445, 569--629;
  Examples `\label{ex_ddif1}`, `\label{Example_MetricDerivSVF}`, `\label{ex_ddif2}`,
  `\label{ex_ddif3}` appear in `DerivativeExamples`): `\label{def:MDD_Order1_anchored}`,
  `\label{Remark_onDD}`, `\label{def:MDD_Order1}`, `\label{rem:metr_diff}`,
  `\label{def_metr_deriv}`, `\label{rem_3}`, `\label{metderiv}`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped ENNReal Pointwise

namespace Papers.arxiv_2403_02858.SetValuedMap

/-! ### Anchored first metric divided difference -/

section AnchoredDividedDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The first metric divided difference $[x_0, x]^M F|_{y_0}$ of `F` at `x₀, x` anchored at `y₀`. -/
def anchoredDividedDiffSet (F : ℝ → NonemptyCompacts E) (x₀ x : ℝ) (y₀ : E) : Set E :=
  {v | ∃ y, (y₀, y) ∈ metricPairs (F x₀) (F x) ∧ v = (x - x₀)⁻¹ • (y - y₀)}

theorem anchoredDividedDiffSet_def (F : ℝ → NonemptyCompacts E) (x₀ x : ℝ) (y₀ : E) :
    anchoredDividedDiffSet F x₀ x y₀ =
      {v | ∃ y, (y₀, y) ∈ metricPairs (F x₀) (F x) ∧ v = (x - x₀)⁻¹ • (y - y₀)} := rfl

@[simp, grind =]
theorem mem_anchoredDividedDiffSet_iff {F : ℝ → NonemptyCompacts E} {x₀ x : ℝ} {y₀ v : E} :
    v ∈ anchoredDividedDiffSet F x₀ x y₀ ↔
      ∃ y, (y₀, y) ∈ metricPairs (F x₀) (F x) ∧ v = (x - x₀)⁻¹ • (y - y₀) := Iff.rfl

private lemma anchoredDividedDiffSet_eq_image (F : ℝ → NonemptyCompacts E) (x₀ x : ℝ) (y₀ : E) :
    anchoredDividedDiffSet F x₀ x y₀ =
      (fun y : E ↦ (x - x₀)⁻¹ • (y - y₀)) '' {y : E | (y₀, y) ∈ metricPairs (F x₀) (F x)} := by
  ext v; simp only [mem_anchoredDividedDiffSet_iff, mem_image, mem_ofPred_eq]
  exact ⟨fun ⟨y, hy, hv⟩ ↦ ⟨y, hy, hv.symm⟩, fun ⟨y, hy, hv⟩ ↦ ⟨y, hy, hv.symm⟩⟩

/-- For any `x₀, x : ℝ` and `y₀ : E`, `anchoredDividedDiffSet F x₀ x y₀` is compact. -/
theorem isCompact_anchoredDividedDiffSet (F : ℝ → NonemptyCompacts E) (x₀ x : ℝ) (y₀ : E) :
    IsCompact (anchoredDividedDiffSet F x₀ x y₀) :=
  anchoredDividedDiffSet_eq_image F x₀ x y₀ ▸
    (isCompact_rightSlice_metricPairs (F x₀) (F x) y₀).image (by fun_prop)

/-- For any `y₀ ∈ F x₀`, `anchoredDividedDiffSet F x₀ x y₀` is nonempty. -/
theorem anchoredDividedDiffSet_nonempty {F : ℝ → NonemptyCompacts E} {x₀ x : ℝ} {y₀ : E}
    (hy₀ : y₀ ∈ F x₀) : (anchoredDividedDiffSet F x₀ x y₀).Nonempty :=
  anchoredDividedDiffSet_eq_image F x₀ x y₀ ▸
    (rightSlice_metricPairs_nonempty (B := F x) hy₀).image _

/-- The nonempty compact anchored first metric divided difference $[x_0, x]^M F|_{y_0}$. -/
def anchoredDividedDiff (F : ℝ → NonemptyCompacts E) (x₀ x : ℝ) (y₀ : E) (hy₀ : y₀ ∈ F x₀) :
    NonemptyCompacts E :=
  ⟨⟨anchoredDividedDiffSet F x₀ x y₀, isCompact_anchoredDividedDiffSet F x₀ x y₀⟩,
    anchoredDividedDiffSet_nonempty hy₀⟩

theorem anchoredDividedDiff_def (F : ℝ → NonemptyCompacts E) (x₀ x : ℝ) (y₀ : E)
    (hy₀ : y₀ ∈ F x₀) : anchoredDividedDiff F x₀ x y₀ hy₀ =
      ⟨⟨anchoredDividedDiffSet F x₀ x y₀, isCompact_anchoredDividedDiffSet F x₀ x y₀⟩,
        anchoredDividedDiffSet_nonempty hy₀⟩ := rfl

@[simp, norm_cast]
theorem coe_anchoredDividedDiff (F : ℝ → NonemptyCompacts E) (x₀ x : ℝ) (y₀ : E)
    (hy₀ : y₀ ∈ F x₀) :
    (anchoredDividedDiff F x₀ x y₀ hy₀ : Set E) = anchoredDividedDiffSet F x₀ x y₀ := rfl

@[simp, grind =]
theorem mem_anchoredDividedDiff_iff {F : ℝ → NonemptyCompacts E} {x₀ x : ℝ} {y₀ : E}
    {hy₀ : y₀ ∈ F x₀} {v : E} : v ∈ anchoredDividedDiff F x₀ x y₀ hy₀ ↔
      ∃ y, (y₀, y) ∈ metricPairs (F x₀) (F x) ∧ v = (x - x₀)⁻¹ • (y - y₀) := Iff.rfl

/-- Interior points `(x₀, y₀) ∈ interior (graphOn F s)` have `[x₀, x]^M F|_{y₀} = {0}` near `x₀`. -/
theorem eventually_anchoredDividedDiffSet_eq_singleton_zero_of_mem_interior_graphOn
    {F : ℝ → NonemptyCompacts E} {s : Set ℝ} {x₀ : ℝ} {y₀ : E}
    (h : (x₀, y₀) ∈ interior (graphOn F s)) :
    ∀ᶠ x in nhdsWithin x₀ {x₀}ᶜ, anchoredDividedDiffSet F x₀ x y₀ = {0} := by
  have hev := eventually_mem_interior_of_mem_interior_graphOn h
  have hy₀_int : y₀ ∈ interior (F x₀ : Set E) := hev.self_of_nhds.2
  refine (hev.filter_mono nhdsWithin_le_nhds).mono fun x ⟨_, hyx_int⟩ ↦ ?_
  have hyx_mem : y₀ ∈ F x := interior_subset hyx_int
  ext v; rw [mem_anchoredDividedDiffSet_iff, mem_singleton_iff]
  refine ⟨?_, fun hv ↦ ⟨y₀, mem_metricPairs_iff_metricProj.mpr ⟨interior_subset hy₀_int, hyx_mem,
    Or.inr (by simp [metricProj_of_mem hyx_mem])⟩, by simp [hv]⟩⟩
  rintro ⟨y, hpair, rfl⟩
  have hy_eq : y = y₀ := by
    rcases (mem_metricPairs_iff_metricProj.mp hpair).2.2 with hy₀_proj | hy_proj
    · by_contra hne; exact notMem_metricProj_of_mem_interior hy₀_int hne hy₀_proj
    · simpa [metricProj_of_mem hyx_mem] using hy_proj
  simp [hy_eq]

/-- `NonemptyCompacts` form of interior vanishing for `anchoredDividedDiff`. -/
theorem eventually_anchoredDividedDiff_eq_singleton_zero_of_mem_interior_graphOn
    {F : ℝ → NonemptyCompacts E} {s : Set ℝ} {x₀ : ℝ} {y₀ : E} (hy₀ : y₀ ∈ F x₀)
    (h : (x₀, y₀) ∈ interior (graphOn F s)) :
    ∀ᶠ x in nhdsWithin x₀ {x₀}ᶜ, anchoredDividedDiff F x₀ x y₀ hy₀ = {0} :=
  (eventually_anchoredDividedDiffSet_eq_singleton_zero_of_mem_interior_graphOn h).mono
    fun _ hx ↦ NonemptyCompacts.ext hx

/-- Reconstruction of `F x` from `anchoredDividedDiffSet` for `x ≠ x₀`. -/
theorem coe_eq_biUnion_anchoredDividedDiffSet (F : ℝ → NonemptyCompacts E) {x₀ x : ℝ}
    (hne : x ≠ x₀) : (F x : Set E) =
      ⋃ y₀ ∈ (F x₀ : Set E), (({y₀} : Set E) + (x - x₀) • anchoredDividedDiffSet F x₀ x y₀) := by
  have hsub : x - x₀ ≠ 0 := sub_ne_zero.mpr hne
  ext y; rw [SetLike.mem_coe, mem_iUnion₂]
  refine ⟨fun hy ↦ ?_, ?_⟩
  · obtain ⟨y₀, hy₀, hpair⟩ := exists_left_mem_metricPairs (A := F x₀) hy
    exact ⟨y₀, hy₀, Set.mem_add.mpr ⟨y₀, rfl, y - y₀, Set.mem_smul_set.mpr
      ⟨(x - x₀)⁻¹ • (y - y₀), ⟨y, hpair, rfl⟩, smul_inv_smul₀ hsub (y - y₀)⟩,
      add_sub_cancel y₀ y⟩⟩
  · rintro ⟨y₀, _, hmem⟩
    rcases Set.mem_add.mp hmem with ⟨u, hu, w, hw, rfl⟩
    rw [mem_singleton_iff] at hu; subst hu
    rcases Set.mem_smul_set.mp hw with ⟨_, ⟨y', hpair, rfl⟩, rfl⟩
    rw [smul_inv_smul₀ hsub, add_sub_cancel]; exact (mem_metricPairs_iff.mp hpair).2.1

/-- Single-valued specialization of `anchoredDividedDiffSet`. -/
theorem anchoredDividedDiffSet_singleton (f : ℝ → E) (x₀ x₁ : ℝ) :
    anchoredDividedDiffSet (fun x ↦ {f x}) x₀ x₁ (f x₀) = {(x₁ - x₀)⁻¹ • (f x₁ - f x₀)} := by
  ext v; simp [mem_anchoredDividedDiffSet_iff]

end AnchoredDividedDiff

/-! ### First metric divided difference -/

section DividedDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The first metric divided difference $[x_0, x]^M F = \bigcup_{y \in F(x_0)} [x_0, x]^M F|_y$. -/
def dividedDiffSet (F : ℝ → NonemptyCompacts E) (x₀ x : ℝ) : Set E :=
  ⋃ y ∈ (F x₀ : Set E), anchoredDividedDiffSet F x₀ x y

theorem dividedDiffSet_def (F : ℝ → NonemptyCompacts E) (x₀ x : ℝ) :
    dividedDiffSet F x₀ x = ⋃ y ∈ (F x₀ : Set E), anchoredDividedDiffSet F x₀ x y := rfl

@[simp, grind =]
theorem mem_dividedDiffSet_iff {F : ℝ → NonemptyCompacts E} {x₀ x : ℝ} {v : E} :
    v ∈ dividedDiffSet F x₀ x ↔ ∃ y ∈ F x₀, v ∈ anchoredDividedDiffSet F x₀ x y := by
  simp [dividedDiffSet_def]

/-- Identity `[x₀, x₁]^M F = (x₁ - x₀)⁻¹ • (F x₁ ⊖ F x₀)` at the `Set` level. -/
theorem dividedDiffSet_eq_smul_metricDiff (F : ℝ → NonemptyCompacts E) (x₀ x₁ : ℝ) :
    dividedDiffSet F x₀ x₁ = (x₁ - x₀)⁻¹ • (metricDiff (F x₁) (F x₀) : Set E) := by
  ext v; simp only [mem_dividedDiffSet_iff, mem_anchoredDividedDiffSet_iff, Set.mem_smul_set,
    SetLike.mem_coe, mem_metricDiff_iff]
  refine ⟨fun ⟨y₀, _, y₁, hpair, hv⟩ ↦
      ⟨y₁ - y₀, ⟨(y₁, y₀), swap_mem_metricPairs_iff.mp hpair, rfl⟩, hv.symm⟩, ?_⟩
  rintro ⟨_, ⟨⟨y₁, y₀⟩, hpair, rfl⟩, rfl⟩
  have hpair' : (y₀, y₁) ∈ metricPairs (F x₀) (F x₁) := swap_mem_metricPairs_iff.mp hpair
  exact ⟨y₀, (mem_metricPairs_iff.mp hpair').1, y₁, hpair', rfl⟩

/-- For any `x₀, x : ℝ`, `dividedDiffSet F x₀ x` is compact. -/
theorem isCompact_dividedDiffSet (F : ℝ → NonemptyCompacts E) (x₀ x : ℝ) :
    IsCompact (dividedDiffSet F x₀ x) :=
  dividedDiffSet_eq_smul_metricDiff F x₀ x ▸ (metricDiff (F x) (F x₀)).isCompact.smul (x - x₀)⁻¹

/-- For any `x₀, x : ℝ`, `dividedDiffSet F x₀ x` is nonempty. -/
theorem dividedDiffSet_nonempty (F : ℝ → NonemptyCompacts E) (x₀ x : ℝ) :
    (dividedDiffSet F x₀ x).Nonempty :=
  dividedDiffSet_eq_smul_metricDiff F x₀ x ▸ (metricDiff (F x) (F x₀)).nonempty.smul_set

/-- The nonempty compact first metric divided difference $[x_0, x]^M F$. -/
def dividedDiff (F : ℝ → NonemptyCompacts E) (x₀ x : ℝ) : NonemptyCompacts E :=
  ⟨⟨dividedDiffSet F x₀ x, isCompact_dividedDiffSet F x₀ x⟩, dividedDiffSet_nonempty F x₀ x⟩

theorem dividedDiff_def (F : ℝ → NonemptyCompacts E) (x₀ x : ℝ) : dividedDiff F x₀ x =
    ⟨⟨dividedDiffSet F x₀ x, isCompact_dividedDiffSet F x₀ x⟩,
      dividedDiffSet_nonempty F x₀ x⟩ := rfl

@[simp, norm_cast]
theorem coe_dividedDiff (F : ℝ → NonemptyCompacts E) (x₀ x : ℝ) :
    (dividedDiff F x₀ x : Set E) = dividedDiffSet F x₀ x := rfl

@[simp, grind =]
theorem mem_dividedDiff_iff {F : ℝ → NonemptyCompacts E} {x₀ x : ℝ} {v : E} :
    v ∈ dividedDiff F x₀ x ↔ ∃ y ∈ F x₀, v ∈ anchoredDividedDiffSet F x₀ x y :=
  mem_dividedDiffSet_iff

/-- Identity `dividedDiff F x₀ x₁ = (x₁ - x₀)⁻¹ • metricDiff (F x₁) (F x₀)`. -/
theorem dividedDiff_eq_smul_metricDiff (F : ℝ → NonemptyCompacts E) (x₀ x₁ : ℝ) :
    dividedDiff F x₀ x₁ = (x₁ - x₀)⁻¹ • metricDiff (F x₁) (F x₀) :=
  NonemptyCompacts.ext (dividedDiffSet_eq_smul_metricDiff F x₀ x₁)

/-- Symmetry of the first metric divided difference: `dividedDiff F x₀ x₁ = dividedDiff F x₁ x₀`. -/
theorem dividedDiff_comm (F : ℝ → NonemptyCompacts E) (x₀ x₁ : ℝ) :
    dividedDiff F x₀ x₁ = dividedDiff F x₁ x₀ := by
  rw [dividedDiff_eq_smul_metricDiff, dividedDiff_eq_smul_metricDiff,
    ← neg_one_smul_metricDiff (F x₁) (F x₀), ← mul_smul_nonemptyCompacts,
    show (x₀ - x₁)⁻¹ * (-1 : ℝ) = (x₁ - x₀)⁻¹ by
      rw [show x₀ - x₁ = -(x₁ - x₀) by ring, inv_neg, neg_mul_neg, mul_one]]

/-- Set norm formula `setNorm (dividedDiff F x₀ x₁) = dist (F x₁) (F x₀) / |x₁ - x₀|` (`x₀ ≠ x₁`).
-/
theorem setNorm_dividedDiff (F : ℝ → NonemptyCompacts E) {x₀ x₁ : ℝ} (hne : x₀ ≠ x₁) :
    setNorm (dividedDiff F x₀ x₁) = dist (F x₁) (F x₀) / |x₁ - x₀| := by
  have hsub : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hsmul : (x₁ - x₀) • dividedDiff F x₀ x₁ = metricDiff (F x₁) (F x₀) := by
    rw [dividedDiff_eq_smul_metricDiff, ← mul_smul_nonemptyCompacts, mul_inv_cancel₀ hsub,
      one_smul_nonemptyCompacts]
  rw [eq_div_iff (abs_ne_zero.mpr hsub), mul_comm, ← setNorm_smul, hsmul, setNorm_metricDiff]

/-- `LipschitzOnWith L F s` iff `setNorm (dividedDiff F x₀ x₁) ≤ L` for distinct `x₀, x₁ ∈ s`. -/
theorem lipschitzOnWith_iff_setNorm_dividedDiff_le {F : ℝ → NonemptyCompacts E} {L : NNReal}
    {s : Set ℝ} : LipschitzOnWith L F s ↔
      ∀ x₀ ∈ s, ∀ x₁ ∈ s, x₀ ≠ x₁ → setNorm (dividedDiff F x₀ x₁) ≤ L := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  refine ⟨fun hL x₀ hx₀ x₁ hx₁ hne ↦ ?_, fun h x₀ hx₀ x₁ hx₁ ↦ ?_⟩
  · rw [setNorm_dividedDiff F hne, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne.symm)),
      ← Real.dist_eq]; exact hL x₁ hx₁ x₀ hx₀
  · by_cases hne : x₀ = x₁; · subst hne; simp
    have hle := h x₀ hx₀ x₁ hx₁ hne
    rw [setNorm_dividedDiff F hne, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))),
      dist_comm (F x₁) (F x₀), ← Real.dist_eq, dist_comm x₁ x₀] at hle; exact hle

/-- Single-valued specialization of `dividedDiff`. -/
theorem dividedDiff_singleton (f : ℝ → E) (x₀ x₁ : ℝ) :
    dividedDiff (fun x ↦ {f x}) x₀ x₁ = {(x₁ - x₀)⁻¹ • (f x₁ - f x₀)} :=
  NonemptyCompacts.ext (by rw [coe_dividedDiff, dividedDiffSet_def, NonemptyCompacts.coe_singleton,
    biUnion_singleton, anchoredDividedDiffSet_singleton, NonemptyCompacts.coe_singleton])

end DividedDiff

/-! ### One-sided and two-sided metric derivatives -/

section AnchoredGraphNonempty

variable {E : Type*} [TopologicalSpace E]

/-- Nonemptiness of `{p : E × E | p.1 ∈ A ∧ p.2 ∈ D p.1}`. -/
theorem anchoredDerivGraph_nonempty (A : NonemptyCompacts E) (D : E → NonemptyCompacts E) :
    {p : E × E | p.1 ∈ A ∧ p.2 ∈ D p.1}.Nonempty :=
  let ⟨y, hy⟩ := A.nonempty; let ⟨v, hv⟩ := (D y).nonempty; ⟨(y, v), hy, hv⟩

end AnchoredGraphNonempty

section MetricDerivDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform right metric derivative relation at `x₀`. -/
def HasRightMetricDerivAt (F : ℝ → NonemptyCompacts E) (D : E → NonemptyCompacts E)
    (x₀ : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x, 0 < x - x₀ → x - x₀ < δ →
    BddAbove ((fun y ↦ Metric.hausdorffDist (D y : Set E) (anchoredDividedDiffSet F x₀ x y)) ''
      (F x₀ : Set E)) ∧
    sSup ((fun y ↦ Metric.hausdorffDist (D y : Set E) (anchoredDividedDiffSet F x₀ x y)) ''
      (F x₀ : Set E)) < ε

theorem hasRightMetricDerivAt_def (F : ℝ → NonemptyCompacts E) (D : E → NonemptyCompacts E)
    (x₀ : ℝ) : HasRightMetricDerivAt F D x₀ = (∀ ε > 0, ∃ δ > 0, ∀ x, 0 < x - x₀ → x - x₀ < δ →
      BddAbove ((fun y ↦ Metric.hausdorffDist (D y : Set E) (anchoredDividedDiffSet F x₀ x y)) ''
        (F x₀ : Set E)) ∧
      sSup ((fun y ↦ Metric.hausdorffDist (D y : Set E) (anchoredDividedDiffSet F x₀ x y)) ''
        (F x₀ : Set E)) < ε) := rfl

private lemma forall_sSup_lt_iff {ι : Type*} {s : Set ι} (hs : s.Nonempty)
    (P : ℝ → ℝ → Prop) (f : ℝ → ι → ℝ) :
    (∀ ε > 0, ∃ δ > 0, ∀ x, P x δ → BddAbove (f x '' s) ∧ sSup (f x '' s) < ε) ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x, P x δ → ∀ y ∈ s, f x y < ε := by
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hsup⟩ := h ε hε
    exact ⟨δ, hδ, fun x hx y hy ↦ (le_csSup (hsup x hx).1 (mem_image_of_mem _ hy)).trans_lt
      (hsup x hx).2⟩
  · obtain ⟨δ, hδ, hpt⟩ := h (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    have hle : ∀ r ∈ f x '' s, r ≤ ε / 2 := by rintro _ ⟨y, hy, rfl⟩; exact (hpt x hx y hy).le
    exact ⟨⟨ε / 2, hle⟩, (csSup_le (hs.image _) hle).trans_lt (half_lt_self hε)⟩

/-- Pointwise-uniform characterization of `HasRightMetricDerivAt`. -/
theorem hasRightMetricDerivAt_iff_forall {F : ℝ → NonemptyCompacts E}
    {D : E → NonemptyCompacts E} {x₀ : ℝ} : HasRightMetricDerivAt F D x₀ ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x, 0 < x - x₀ → x - x₀ < δ →
        ∀ y ∈ F x₀, Metric.hausdorffDist (D y : Set E) (anchoredDividedDiffSet F x₀ x y) < ε := by
  simpa only [HasRightMetricDerivAt, and_imp, SetLike.mem_coe] using
    forall_sSup_lt_iff (F x₀).nonempty (fun x δ ↦ 0 < x - x₀ ∧ x - x₀ < δ)
      (fun x y ↦ Metric.hausdorffDist (D y : Set E) (anchoredDividedDiffSet F x₀ x y))

/-- Uniform left metric derivative relation at `x₀`. -/
def HasLeftMetricDerivAt (F : ℝ → NonemptyCompacts E) (D : E → NonemptyCompacts E)
    (x₀ : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x, 0 < x₀ - x → x₀ - x < δ →
    BddAbove ((fun y ↦ Metric.hausdorffDist (D y : Set E) (anchoredDividedDiffSet F x₀ x y)) ''
      (F x₀ : Set E)) ∧
    sSup ((fun y ↦ Metric.hausdorffDist (D y : Set E) (anchoredDividedDiffSet F x₀ x y)) ''
      (F x₀ : Set E)) < ε

theorem hasLeftMetricDerivAt_def (F : ℝ → NonemptyCompacts E) (D : E → NonemptyCompacts E)
    (x₀ : ℝ) : HasLeftMetricDerivAt F D x₀ = (∀ ε > 0, ∃ δ > 0, ∀ x, 0 < x₀ - x → x₀ - x < δ →
      BddAbove ((fun y ↦ Metric.hausdorffDist (D y : Set E) (anchoredDividedDiffSet F x₀ x y)) ''
        (F x₀ : Set E)) ∧
      sSup ((fun y ↦ Metric.hausdorffDist (D y : Set E) (anchoredDividedDiffSet F x₀ x y)) ''
        (F x₀ : Set E)) < ε) := rfl

/-- Pointwise-uniform characterization of `HasLeftMetricDerivAt`. -/
theorem hasLeftMetricDerivAt_iff_forall {F : ℝ → NonemptyCompacts E}
    {D : E → NonemptyCompacts E} {x₀ : ℝ} : HasLeftMetricDerivAt F D x₀ ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x, 0 < x₀ - x → x₀ - x < δ →
        ∀ y ∈ F x₀, Metric.hausdorffDist (D y : Set E) (anchoredDividedDiffSet F x₀ x y) < ε := by
  simpa only [HasLeftMetricDerivAt, and_imp, SetLike.mem_coe] using
    forall_sSup_lt_iff (F x₀).nonempty (fun x δ ↦ 0 < x₀ - x ∧ x₀ - x < δ)
      (fun x y ↦ Metric.hausdorffDist (D y : Set E) (anchoredDividedDiffSet F x₀ x y))

private lemma anchoredDividedDiffSet_comp_neg (F : ℝ → NonemptyCompacts E) (x₀ t : ℝ) (y₀ : E) :
    anchoredDividedDiffSet (fun s ↦ F (-s)) (-x₀) t y₀ =
      (-1 : ℝ) • anchoredDividedDiffSet F x₀ (-t) y₀ := by
  ext w; simp only [mem_anchoredDividedDiffSet_iff, neg_neg, Set.mem_smul_set, neg_one_smul]
  have hsub : t - -x₀ = -(-t - x₀) := by ring
  exact ⟨fun ⟨y, hp, hw⟩ ↦
      ⟨(-t - x₀)⁻¹ • (y - y₀), ⟨y, hp, rfl⟩, by rw [hw, hsub, inv_neg, neg_smul]⟩,
    fun ⟨_, ⟨y, hp, rfl⟩, hw⟩ ↦ ⟨y, hp, by rw [← hw, hsub, inv_neg, neg_smul]⟩⟩

private lemma hausdorffDist_neg_one_smul_anchoredDividedDiffSet (F : ℝ → NonemptyCompacts E)
    (D : E → NonemptyCompacts E) (x₀ x : ℝ) {y : E} (hy : y ∈ F x₀) :
    Metric.hausdorffDist (((-1 : ℝ) • D y : NonemptyCompacts E) : Set E)
      (anchoredDividedDiffSet (fun s ↦ F (-s)) (-x₀) (-x) y) =
      Metric.hausdorffDist (D y : Set E) (anchoredDividedDiffSet F x₀ x y) := by
  rw [anchoredDividedDiffSet_comp_neg, neg_neg, coe_smul_nonemptyCompacts,
    hausdorffDist_smul_of_nonempty_of_isBounded (-1 : ℝ) (D y).nonempty (D y).isCompact.isBounded
      (anchoredDividedDiffSet_nonempty hy) (isCompact_anchoredDividedDiffSet F x₀ x y).isBounded]
  simp

private lemma hasLeftMetricDerivAt_iff_hasRightMetricDerivAt_comp_neg
    {F : ℝ → NonemptyCompacts E} {D : E → NonemptyCompacts E} {x₀ : ℝ} :
    HasLeftMetricDerivAt F D x₀ ↔
      HasRightMetricDerivAt (fun s ↦ F (-s)) (fun y ↦ (-1 : ℝ) • D y) (-x₀) := by
  rw [hasLeftMetricDerivAt_iff_forall, hasRightMetricDerivAt_iff_forall]
  refine ⟨fun h ε hε ↦ let ⟨δ, hδ, hpt⟩ := h ε hε; ⟨δ, hδ, fun t htpos htlt y hy ↦ ?_⟩,
    fun h ε hε ↦ let ⟨δ, hδ, hpt⟩ := h ε hε; ⟨δ, hδ, fun x hxpos hxlt y hy ↦ ?_⟩⟩
  · rw [neg_neg] at hy
    have heq := hausdorffDist_neg_one_smul_anchoredDividedDiffSet F D x₀ (-t) hy
    rw [neg_neg] at heq; exact heq.trans_lt (hpt (-t) (by linarith) (by linarith) y hy)
  · rw [← hausdorffDist_neg_one_smul_anchoredDividedDiffSet F D x₀ x hy]
    exact hpt (-x) (by linarith) (by linarith) y (by simpa using hy)

/-- Locality of `HasRightMetricDerivAt` under `F₁ x₀ = F₂ x₀` and `F₁ =ᶠ[𝓝[>] x₀] F₂`. -/
theorem HasRightMetricDerivAt.congr_of_eventuallyEq_Ioi {F₁ F₂ : ℝ → NonemptyCompacts E}
    {D : E → NonemptyCompacts E} {x₀ : ℝ} (h : HasRightMetricDerivAt F₁ D x₀)
    (hx₀ : F₁ x₀ = F₂ x₀) (hF : F₁ =ᶠ[nhdsWithin x₀ (Set.Ioi x₀)] F₂) :
    HasRightMetricDerivAt F₂ D x₀ := by
  obtain ⟨δ₁, hδ₁, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hF
  refine fun ε hε ↦ let ⟨δ₀, hδ₀, hsup⟩ := h ε hε
    ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun x hxpos hxlt ↦ ?_⟩
  have hball : x ∈ Metric.ball x₀ δ₁ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos hxpos]; exact hxlt.trans_le (min_le_right _ _)
  have hFx : F₁ x = F₂ x := hsub ⟨hball, sub_pos.mp hxpos⟩
  have hset : ∀ y, anchoredDividedDiffSet F₁ x₀ x y = anchoredDividedDiffSet F₂ x₀ x y :=
    fun _ ↦ by rw [anchoredDividedDiffSet_def, anchoredDividedDiffSet_def, hx₀, hFx]
  simp_rw [← hset, ← hx₀]; exact hsup x hxpos (hxlt.trans_le (min_le_left _ _))

/-- Locality of `HasRightMetricDerivAt` on `[x₀, ∞)`. -/
theorem HasRightMetricDerivAt.congr_of_eventuallyEq {F₁ F₂ : ℝ → NonemptyCompacts E}
    {D : E → NonemptyCompacts E} {x₀ : ℝ} (h : HasRightMetricDerivAt F₁ D x₀)
    (hF : F₁ =ᶠ[nhdsWithin x₀ (Set.Ici x₀)] F₂) : HasRightMetricDerivAt F₂ D x₀ :=
  h.congr_of_eventuallyEq_Ioi (hF.eq_of_nhdsWithin (le_rfl : x₀ ∈ Set.Ici x₀))
    (hF.filter_mono (nhdsWithin_mono x₀ Set.Ioi_subset_Ici_self))

/-- Equivalence form of `HasRightMetricDerivAt.congr_of_eventuallyEq`. -/
theorem hasRightMetricDerivAt_congr_of_eventuallyEq {F₁ F₂ : ℝ → NonemptyCompacts E}
    {D : E → NonemptyCompacts E} {x₀ : ℝ} (hF : F₁ =ᶠ[nhdsWithin x₀ (Set.Ici x₀)] F₂) :
    HasRightMetricDerivAt F₁ D x₀ ↔ HasRightMetricDerivAt F₂ D x₀ :=
  ⟨fun h ↦ h.congr_of_eventuallyEq hF, fun h ↦ h.congr_of_eventuallyEq hF.symm⟩

/-- Locality of `HasLeftMetricDerivAt` under `F₁ x₀ = F₂ x₀` and `F₁ =ᶠ[𝓝[<] x₀] F₂`. -/
theorem HasLeftMetricDerivAt.congr_of_eventuallyEq_Iio {F₁ F₂ : ℝ → NonemptyCompacts E}
    {D : E → NonemptyCompacts E} {x₀ : ℝ} (h : HasLeftMetricDerivAt F₁ D x₀)
    (hx₀ : F₁ x₀ = F₂ x₀) (hF : F₁ =ᶠ[nhdsWithin x₀ (Set.Iio x₀)] F₂) :
    HasLeftMetricDerivAt F₂ D x₀ := by
  obtain ⟨δ₁, hδ₁, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hF
  refine fun ε hε ↦ let ⟨δ₀, hδ₀, hsup⟩ := h ε hε
    ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun x hxpos hxlt ↦ ?_⟩
  have hball : x ∈ Metric.ball x₀ δ₁ := by
    rw [Metric.mem_ball, dist_comm, Real.dist_eq, abs_of_pos hxpos]
    exact hxlt.trans_le (min_le_right _ _)
  have hFx : F₁ x = F₂ x := hsub ⟨hball, sub_pos.mp hxpos⟩
  have hset : ∀ y, anchoredDividedDiffSet F₁ x₀ x y = anchoredDividedDiffSet F₂ x₀ x y :=
    fun _ ↦ by rw [anchoredDividedDiffSet_def, anchoredDividedDiffSet_def, hx₀, hFx]
  simp_rw [← hset, ← hx₀]; exact hsup x hxpos (hxlt.trans_le (min_le_left _ _))

/-- Locality of `HasLeftMetricDerivAt` on `(-∞, x₀]`. -/
theorem HasLeftMetricDerivAt.congr_of_eventuallyEq {F₁ F₂ : ℝ → NonemptyCompacts E}
    {D : E → NonemptyCompacts E} {x₀ : ℝ} (h : HasLeftMetricDerivAt F₁ D x₀)
    (hF : F₁ =ᶠ[nhdsWithin x₀ (Set.Iic x₀)] F₂) : HasLeftMetricDerivAt F₂ D x₀ :=
  h.congr_of_eventuallyEq_Iio (hF.eq_of_nhdsWithin (le_rfl : x₀ ∈ Set.Iic x₀))
    (hF.filter_mono (nhdsWithin_mono x₀ Set.Iio_subset_Iic_self))

/-- Equivalence form of `HasLeftMetricDerivAt.congr_of_eventuallyEq`. -/
theorem hasLeftMetricDerivAt_congr_of_eventuallyEq {F₁ F₂ : ℝ → NonemptyCompacts E}
    {D : E → NonemptyCompacts E} {x₀ : ℝ} (hF : F₁ =ᶠ[nhdsWithin x₀ (Set.Iic x₀)] F₂) :
    HasLeftMetricDerivAt F₁ D x₀ ↔ HasLeftMetricDerivAt F₂ D x₀ :=
  ⟨fun h ↦ h.congr_of_eventuallyEq hF, fun h ↦ h.congr_of_eventuallyEq hF.symm⟩

/-- `HasRightMetricDerivAt F D x₀` depends on `D y` only for `y ∈ F x₀`. -/
theorem HasRightMetricDerivAt.congr_deriv {F : ℝ → NonemptyCompacts E}
    {D₁ D₂ : E → NonemptyCompacts E} {x₀ : ℝ} (h : HasRightMetricDerivAt F D₁ x₀)
    (hD : ∀ y ∈ F x₀, D₁ y = D₂ y) : HasRightMetricDerivAt F D₂ x₀ :=
  hasRightMetricDerivAt_iff_forall.mpr fun ε hε ↦
    let ⟨δ, hδ, hpt⟩ := hasRightMetricDerivAt_iff_forall.mp h ε hε
    ⟨δ, hδ, fun x hxpos hxlt y hy ↦ hD y hy ▸ hpt x hxpos hxlt y hy⟩

/-- `HasLeftMetricDerivAt F D x₀` depends on `D y` only for `y ∈ F x₀`. -/
theorem HasLeftMetricDerivAt.congr_deriv {F : ℝ → NonemptyCompacts E}
    {D₁ D₂ : E → NonemptyCompacts E} {x₀ : ℝ} (h : HasLeftMetricDerivAt F D₁ x₀)
    (hD : ∀ y ∈ F x₀, D₁ y = D₂ y) : HasLeftMetricDerivAt F D₂ x₀ :=
  hasLeftMetricDerivAt_iff_forall.mpr fun ε hε ↦
    let ⟨δ, hδ, hpt⟩ := hasLeftMetricDerivAt_iff_forall.mp h ε hε
    ⟨δ, hδ, fun x hxpos hxlt y hy ↦ hD y hy ▸ hpt x hxpos hxlt y hy⟩

/-- Right metric differentiability of `F` at `x₀`. -/
def IsRightMetricallyDiffAt (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) : Prop :=
  ∃ D, HasRightMetricDerivAt F D x₀

theorem isRightMetricallyDiffAt_def (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) :
    IsRightMetricallyDiffAt F x₀ = ∃ D, HasRightMetricDerivAt F D x₀ := rfl

/-- Left metric differentiability of `F` at `x₀`. -/
def IsLeftMetricallyDiffAt (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) : Prop :=
  ∃ D, HasLeftMetricDerivAt F D x₀

theorem isLeftMetricallyDiffAt_def (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) :
    IsLeftMetricallyDiffAt F x₀ = ∃ D, HasLeftMetricDerivAt F D x₀ := rfl

/-- Two-sided metric differentiability of `F` at `x₀`. -/
def IsMetricallyDiffAt (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) : Prop :=
  IsRightMetricallyDiffAt F x₀ ∧ IsLeftMetricallyDiffAt F x₀

theorem isMetricallyDiffAt_def (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) :
    IsMetricallyDiffAt F x₀ = (IsRightMetricallyDiffAt F x₀ ∧ IsLeftMetricallyDiffAt F x₀) := rfl

@[simp, grind =]
theorem isMetricallyDiffAt_iff {F : ℝ → NonemptyCompacts E} {x₀ : ℝ} :
    IsMetricallyDiffAt F x₀ ↔ IsRightMetricallyDiffAt F x₀ ∧ IsLeftMetricallyDiffAt F x₀ := Iff.rfl

private lemma isLeftMetricallyDiffAt_iff_isRightMetricallyDiffAt_comp_neg
    {F : ℝ → NonemptyCompacts E} {x₀ : ℝ} :
    IsLeftMetricallyDiffAt F x₀ ↔ IsRightMetricallyDiffAt (fun s ↦ F (-s)) (-x₀) :=
  ⟨fun ⟨_, hD⟩ ↦ ⟨_, hasLeftMetricDerivAt_iff_hasRightMetricDerivAt_comp_neg.mp hD⟩,
    fun ⟨D', hD'⟩ ↦ ⟨fun y ↦ (-1 : ℝ) • D' y,
      hasLeftMetricDerivAt_iff_hasRightMetricDerivAt_comp_neg.mpr (hD'.congr_deriv fun _ _ ↦ by
        rw [← mul_smul_nonemptyCompacts, neg_mul_neg, one_mul, one_smul_nonemptyCompacts])⟩⟩

/-- Uniqueness of the anchored right metric derivative `D y` for every `y ∈ F x₀`. -/
theorem HasRightMetricDerivAt.unique_on {F : ℝ → NonemptyCompacts E}
    {D₁ D₂ : E → NonemptyCompacts E} {x₀ : ℝ} (h₁ : HasRightMetricDerivAt F D₁ x₀)
    (h₂ : HasRightMetricDerivAt F D₂ x₀) {y : E} (hy : y ∈ F x₀) : D₁ y = D₂ y := by
  refine eq_of_dist_eq_zero (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) dist_nonneg)
  rw [zero_add]
  obtain ⟨δ₁, hδ₁, hpt₁⟩ := hasRightMetricDerivAt_iff_forall.mp h₁ (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hpt₂⟩ := hasRightMetricDerivAt_iff_forall.mp h₂ (ε / 2) (half_pos hε)
  set δ := min δ₁ δ₂; have hδ : 0 < δ := lt_min hδ₁ hδ₂; set x := x₀ + δ / 2 with hx_def
  have hd₁ : dist (D₁ y) (anchoredDividedDiff F x₀ x y hy) < ε / 2 :=
    hpt₁ x (by linarith) (by linarith [min_le_left δ₁ δ₂]) y hy
  have hd₂ : dist (D₂ y) (anchoredDividedDiff F x₀ x y hy) < ε / 2 :=
    hpt₂ x (by linarith) (by linarith [min_le_right δ₁ δ₂]) y hy
  linarith [dist_triangle_right (D₁ y) (D₂ y) (anchoredDividedDiff F x₀ x y hy)]

/-- Uniqueness of the anchored left metric derivative `D y` for every `y ∈ F x₀`. -/
theorem HasLeftMetricDerivAt.unique_on {F : ℝ → NonemptyCompacts E}
    {D₁ D₂ : E → NonemptyCompacts E} {x₀ : ℝ} (h₁ : HasLeftMetricDerivAt F D₁ x₀)
    (h₂ : HasLeftMetricDerivAt F D₂ x₀) {y : E} (hy : y ∈ F x₀) : D₁ y = D₂ y := by
  have heq := (hasLeftMetricDerivAt_iff_hasRightMetricDerivAt_comp_neg.mp h₁).unique_on
    (hasLeftMetricDerivAt_iff_hasRightMetricDerivAt_comp_neg.mp h₂) (by simpa using hy)
  have hinv : ∀ A : NonemptyCompacts E, (-1 : ℝ) • ((-1 : ℝ) • A) = A := fun A ↦ by
    rw [← mul_smul_nonemptyCompacts, neg_mul_neg, one_mul, one_smul_nonemptyCompacts]
  rw [← hinv (D₁ y), heq, hinv]

/-- The right metric derivative $D^M_+ F(x_0)|_y$ of `F` at `x₀` anchored at `y`. -/
def rightMetricDerivAnchored (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) (y : E) : NonemptyCompacts E :=
  @dite _ (IsRightMetricallyDiffAt F x₀) (Classical.propDecidable _) (fun h ↦ h.choose y)
    (fun _ ↦ {0})

theorem rightMetricDerivAnchored_def (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) (y : E) :
    rightMetricDerivAnchored F x₀ y = @dite _ (IsRightMetricallyDiffAt F x₀)
      (Classical.propDecidable _) (fun h ↦ h.choose y) (fun _ ↦ {0}) := rfl

/-- Extraction of `HasRightMetricDerivAt` for `rightMetricDerivAnchored F x₀`. -/
theorem IsRightMetricallyDiffAt.hasRightMetricDerivAt {F : ℝ → NonemptyCompacts E} {x₀ : ℝ}
    (h : IsRightMetricallyDiffAt F x₀) :
    HasRightMetricDerivAt F (rightMetricDerivAnchored F x₀) x₀ :=
  (funext fun _ ↦ dite_eq_left h : rightMetricDerivAnchored F x₀ = h.choose) ▸ h.choose_spec

/-- Evaluation of `rightMetricDerivAnchored F x₀ y` from a `HasRightMetricDerivAt` witness. -/
theorem HasRightMetricDerivAt.rightMetricDerivAnchored_eq {F : ℝ → NonemptyCompacts E}
    {D : E → NonemptyCompacts E} {x₀ : ℝ} (h : HasRightMetricDerivAt F D x₀) {y : E}
    (hy : y ∈ F x₀) : rightMetricDerivAnchored F x₀ y = D y :=
  (IsRightMetricallyDiffAt.hasRightMetricDerivAt ⟨D, h⟩).unique_on h hy

/-- The left metric derivative $D^M_- F(x_0)|_y$ of `F` at `x₀` anchored at `y`. -/
def leftMetricDerivAnchored (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) (y : E) : NonemptyCompacts E :=
  @dite _ (IsLeftMetricallyDiffAt F x₀) (Classical.propDecidable _) (fun h ↦ h.choose y)
    (fun _ ↦ {0})

theorem leftMetricDerivAnchored_def (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) (y : E) :
    leftMetricDerivAnchored F x₀ y = @dite _ (IsLeftMetricallyDiffAt F x₀)
      (Classical.propDecidable _) (fun h ↦ h.choose y) (fun _ ↦ {0}) := rfl

/-- Extraction of `HasLeftMetricDerivAt` for `leftMetricDerivAnchored F x₀`. -/
theorem IsLeftMetricallyDiffAt.hasLeftMetricDerivAt {F : ℝ → NonemptyCompacts E} {x₀ : ℝ}
    (h : IsLeftMetricallyDiffAt F x₀) :
    HasLeftMetricDerivAt F (leftMetricDerivAnchored F x₀) x₀ :=
  (funext fun _ ↦ dite_eq_left h : leftMetricDerivAnchored F x₀ = h.choose) ▸ h.choose_spec

/-- Evaluation of `leftMetricDerivAnchored F x₀ y` from a `HasLeftMetricDerivAt` witness. -/
theorem HasLeftMetricDerivAt.leftMetricDerivAnchored_eq {F : ℝ → NonemptyCompacts E}
    {D : E → NonemptyCompacts E} {x₀ : ℝ} (h : HasLeftMetricDerivAt F D x₀) {y : E}
    (hy : y ∈ F x₀) : leftMetricDerivAnchored F x₀ y = D y :=
  (IsLeftMetricallyDiffAt.hasLeftMetricDerivAt ⟨D, h⟩).unique_on h hy

private lemma leftMetricDerivAnchored_eq_neg_one_smul (F : ℝ → NonemptyCompacts E) (x₀ : ℝ)
    {y : E} (hy : y ∈ F x₀) : leftMetricDerivAnchored F x₀ y =
      (-1 : ℝ) • rightMetricDerivAnchored (fun s ↦ F (-s)) (-x₀) y := by
  classical
  by_cases h : IsLeftMetricallyDiffAt F x₀
  · have h' := hasLeftMetricDerivAt_iff_hasRightMetricDerivAt_comp_neg.mp h.hasLeftMetricDerivAt
    rw [h'.rightMetricDerivAnchored_eq (by simpa using hy), ← mul_smul_nonemptyCompacts,
      neg_mul_neg, one_mul, one_smul_nonemptyCompacts]
  · have h' := mt isLeftMetricallyDiffAt_iff_isRightMetricallyDiffAt_comp_neg.mpr h
    rw [leftMetricDerivAnchored_def, dite_eq_right h, rightMetricDerivAnchored_def,
      dite_eq_right h', smul_singleton_nonemptyCompacts, smul_zero]

/-- The set-valued vector field $\mathfrak{D}^M_+ F$ on `graphOn F s`. -/
def rightMetricDerivField (F : ℝ → NonemptyCompacts E) (s : Set ℝ) : Set (NonemptyCompacts E) :=
  (fun p : ℝ × E ↦ rightMetricDerivAnchored F p.1 p.2) '' graphOn F s

theorem rightMetricDerivField_def (F : ℝ → NonemptyCompacts E) (s : Set ℝ) :
    rightMetricDerivField F s =
      (fun p : ℝ × E ↦ rightMetricDerivAnchored F p.1 p.2) '' graphOn F s := rfl

@[simp, grind =]
theorem mem_rightMetricDerivField_iff {F : ℝ → NonemptyCompacts E} {s : Set ℝ}
    {A : NonemptyCompacts E} : A ∈ rightMetricDerivField F s ↔
      ∃ x ∈ s, ∃ y ∈ F x, rightMetricDerivAnchored F x y = A := by
  simp only [rightMetricDerivField_def, mem_image, mem_graphOn_iff, Prod.exists]
  exact ⟨fun ⟨x, y, ⟨hx, hy⟩, hA⟩ ↦ ⟨x, hx, y, hy, hA⟩,
    fun ⟨x, hx, y, hy, hA⟩ ↦ ⟨x, y, ⟨hx, hy⟩, hA⟩⟩

/-- The set-valued vector field $\mathfrak{D}^M_- F$ on `graphOn F s`. -/
def leftMetricDerivField (F : ℝ → NonemptyCompacts E) (s : Set ℝ) : Set (NonemptyCompacts E) :=
  (fun p : ℝ × E ↦ leftMetricDerivAnchored F p.1 p.2) '' graphOn F s

theorem leftMetricDerivField_def (F : ℝ → NonemptyCompacts E) (s : Set ℝ) :
    leftMetricDerivField F s =
      (fun p : ℝ × E ↦ leftMetricDerivAnchored F p.1 p.2) '' graphOn F s := rfl

@[simp, grind =]
theorem mem_leftMetricDerivField_iff {F : ℝ → NonemptyCompacts E} {s : Set ℝ}
    {A : NonemptyCompacts E} : A ∈ leftMetricDerivField F s ↔
      ∃ x ∈ s, ∃ y ∈ F x, leftMetricDerivAnchored F x y = A := by
  simp only [leftMetricDerivField_def, mem_image, mem_graphOn_iff, Prod.exists]
  exact ⟨fun ⟨x, y, ⟨hx, hy⟩, hA⟩ ↦ ⟨x, hx, y, hy, hA⟩,
    fun ⟨x, hx, y, hy, hA⟩ ↦ ⟨x, y, ⟨hx, hy⟩, hA⟩⟩

/-- The unanchored right metric derivative $D^M_+ F(x_0)$ at the `Set` level. -/
def rightMetricDerivSet (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) : Set E :=
  ⋃ y ∈ (F x₀ : Set E), (rightMetricDerivAnchored F x₀ y : Set E)

theorem rightMetricDerivSet_def (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) : rightMetricDerivSet F x₀ =
    ⋃ y ∈ (F x₀ : Set E), (rightMetricDerivAnchored F x₀ y : Set E) := rfl

@[simp, grind =]
theorem mem_rightMetricDerivSet_iff {F : ℝ → NonemptyCompacts E} {x₀ : ℝ} {v : E} :
    v ∈ rightMetricDerivSet F x₀ ↔ ∃ y ∈ F x₀, v ∈ rightMetricDerivAnchored F x₀ y := by
  simp [rightMetricDerivSet_def]

/-- `rightMetricDerivSet F x₀` is nonempty. -/
theorem rightMetricDerivSet_nonempty (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) :
    (rightMetricDerivSet F x₀).Nonempty :=
  let ⟨y, hy⟩ := (F x₀).nonempty; let ⟨v, hv⟩ := (rightMetricDerivAnchored F x₀ y).nonempty
  ⟨v, mem_rightMetricDerivSet_iff.mpr ⟨y, hy, hv⟩⟩

/-- The unanchored left metric derivative $D^M_- F(x_0)$ at the `Set` level. -/
def leftMetricDerivSet (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) : Set E :=
  ⋃ y ∈ (F x₀ : Set E), (leftMetricDerivAnchored F x₀ y : Set E)

theorem leftMetricDerivSet_def (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) : leftMetricDerivSet F x₀ =
    ⋃ y ∈ (F x₀ : Set E), (leftMetricDerivAnchored F x₀ y : Set E) := rfl

@[simp, grind =]
theorem mem_leftMetricDerivSet_iff {F : ℝ → NonemptyCompacts E} {x₀ : ℝ} {v : E} :
    v ∈ leftMetricDerivSet F x₀ ↔ ∃ y ∈ F x₀, v ∈ leftMetricDerivAnchored F x₀ y := by
  simp [leftMetricDerivSet_def]

/-- `leftMetricDerivSet F x₀` is nonempty. -/
theorem leftMetricDerivSet_nonempty (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) :
    (leftMetricDerivSet F x₀).Nonempty :=
  let ⟨y, hy⟩ := (F x₀).nonempty; let ⟨v, hv⟩ := (leftMetricDerivAnchored F x₀ y).nonempty
  ⟨v, mem_leftMetricDerivSet_iff.mpr ⟨y, hy, hv⟩⟩

private lemma exists_mem_anchoredDividedDiffSet_dist_lt {F : ℝ → NonemptyCompacts E}
    {D : E → NonemptyCompacts E} {x₀ x r : ℝ} {y u : E} (hy : y ∈ F x₀) (hu : u ∈ D y)
    (hdist : Metric.hausdorffDist (D y : Set E) (anchoredDividedDiffSet F x₀ x y) < r) :
    ∃ y', (y, y') ∈ metricPairs (F x₀) (F x) ∧ dist u ((x - x₀)⁻¹ • (y' - y)) < r := by
  have hfin : Metric.hausdorffEDist (D y : Set E) (anchoredDividedDiffSet F x₀ x y) ≠ ⊤ :=
    edist_ne_top (D y) (anchoredDividedDiff F x₀ x y hy)
  obtain ⟨w, hw, huw⟩ := (Metric.infDist_lt_iff (anchoredDividedDiffSet_nonempty hy)).mp
    ((Metric.infDist_le_hausdorffDist_of_mem hu hfin).trans_lt hdist)
  rcases mem_anchoredDividedDiffSet_iff.mp hw with ⟨y', hpair, rfl⟩
  exact ⟨y', hpair, huw⟩

private lemma totallyBounded_anchoredDerivGraph_of_hasRightMetricDerivAt
    {F : ℝ → NonemptyCompacts E} {D : E → NonemptyCompacts E} {x₀ : ℝ}
    (h : HasRightMetricDerivAt F D x₀) :
    TotallyBounded {p : E × E | p.1 ∈ F x₀ ∧ p.2 ∈ D p.1} := by
  rw [Metric.totallyBounded_iff]; intro ε hε
  obtain ⟨δ, hδ, hpt⟩ := hasRightMetricDerivAt_iff_forall.mp h (ε / 2) (half_pos hε)
  set x := x₀ + δ / 2 with hx_def
  let M : Set (E × E) := (fun p : E × E ↦ (p.1, (x - x₀)⁻¹ • (p.2 - p.1))) ''
    (metricPairs (F x₀) (F x) : Set (E × E))
  have hM_comp : IsCompact M := (metricPairs (F x₀) (F x)).isCompact.image (by fun_prop)
  obtain ⟨t, ht_fin, ht_cov⟩ :=
    Metric.totallyBounded_iff.mp hM_comp.totallyBounded (ε / 2) (half_pos hε)
  refine ⟨t, ht_fin, fun ⟨y, u⟩ ⟨hy, hu⟩ ↦ ?_⟩
  obtain ⟨y', hpair, huw⟩ := exists_mem_anchoredDividedDiffSet_dist_lt hy hu
    (hpt x (by linarith) (by linarith) y hy)
  obtain ⟨q, hqt, hq_ball⟩ := mem_iUnion₂.mp (ht_cov ⟨(y, y'), hpair, rfl⟩)
  refine mem_iUnion₂.mpr ⟨q, hqt, Metric.mem_ball.mpr ?_⟩
  have hdist_prod : dist (y, u) (y, (x - x₀)⁻¹ • (y' - y)) < ε / 2 := by
    rwa [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
  linarith [dist_triangle (y, u) (y, (x - x₀)⁻¹ • (y' - y)) q, Metric.mem_ball.mp hq_ball]

private lemma isClosed_anchoredDerivGraph_of_hasRightMetricDerivAt
    {F : ℝ → NonemptyCompacts E} {D : E → NonemptyCompacts E} {x₀ : ℝ}
    (h : HasRightMetricDerivAt F D x₀) : IsClosed {p : E × E | p.1 ∈ F x₀ ∧ p.2 ∈ D p.1} := by
  set G : Set (E × E) := {p : E × E | p.1 ∈ F x₀ ∧ p.2 ∈ D p.1}
  rw [← closure_subset_iff_isClosed]; rintro ⟨ystar, v⟩ hp_cl
  have hsubG : G ⊆ (F x₀ : Set E) ×ˢ Set.univ := fun q hq ↦ ⟨hq.1, trivial⟩
  have hystar : ystar ∈ F x₀ :=
    (closure_minimal hsubG ((F x₀).isCompact.isClosed.prod isClosed_univ) hp_cl).1
  refine ⟨hystar, ?_⟩; change v ∈ (D ystar : Set E)
  rw [(D ystar).isCompact.isClosed.mem_iff_infDist_zero (D ystar).nonempty]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) Metric.infDist_nonneg
  rw [zero_add]; set r := ε / 3 with hr_def
  have hr : 0 < r := by positivity
  obtain ⟨δ, hδ, hpt⟩ := hasRightMetricDerivAt_iff_forall.mp h r hr
  set x := x₀ + δ / 2 with hx_def
  have hxpos : 0 < x - x₀ := by linarith
  have hxlt : x - x₀ < δ := by linarith
  let M : Set (E × E) := (fun p : E × E ↦ (p.1, (x - x₀)⁻¹ • (p.2 - p.1))) ''
    (metricPairs (F x₀) (F x) : Set (E × E))
  let K : Set (E × E) := M ∩ (Set.univ ×ˢ Metric.closedBall v (2 * r))
  have hK_comp : IsCompact K :=
    ((metricPairs (F x₀) (F x)).isCompact.image (by fun_prop)).inter_right
      (isClosed_univ.prod Metric.isClosed_closedBall)
  have hystar_proj : ystar ∈ Prod.fst '' K := by
    rw [← (hK_comp.image continuous_fst).isClosed.closure_eq, Metric.mem_closure_iff]
    intro η hη
    obtain ⟨⟨y, u⟩, ⟨hy, hu⟩, hdist_yu⟩ := Metric.mem_closure_iff.mp hp_cl (min η r) (lt_min hη hr)
    rw [Prod.dist_eq] at hdist_yu
    have hy_lt : dist ystar y < η :=
      (le_max_left _ _).trans_lt (hdist_yu.trans_le (min_le_left _ _))
    have hu_lt : dist v u < r :=
      (le_max_right _ _).trans_lt (hdist_yu.trans_le (min_le_right _ _))
    obtain ⟨y', hpair, huw⟩ := exists_mem_anchoredDividedDiffSet_dist_lt hy hu
      (hpt x hxpos hxlt y hy)
    refine ⟨y, ⟨(y, (x - x₀)⁻¹ • (y' - y)), ⟨⟨(y, y'), hpair, rfl⟩, trivial,
      Metric.mem_closedBall.mpr ?_⟩, rfl⟩, hy_lt⟩
    have htri := dist_triangle ((x - x₀)⁻¹ • (y' - y)) u v
    rw [dist_comm ((x - x₀)⁻¹ • (y' - y)) u, dist_comm u v] at htri; linarith
  rcases hystar_proj with ⟨⟨_, _⟩, ⟨⟨⟨p₁, p₂⟩, hpair, hφ⟩, _, hw'_ball⟩, hy'_eq⟩
  dsimp only at hy'_eq; subst hy'_eq; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hφ
  have hfin_star : Metric.hausdorffEDist (anchoredDividedDiffSet F x₀ x p₁) (D p₁ : Set E) ≠ ⊤ := by
    rw [Metric.hausdorffEDist_comm]
    exact edist_ne_top (D p₁) (anchoredDividedDiff F x₀ x p₁ hystar)
  have hw'_mem : (x - x₀)⁻¹ • (p₂ - p₁) ∈ anchoredDividedDiffSet F x₀ x p₁ := ⟨p₂, hpair, rfl⟩
  have hinf_w' : Metric.infDist ((x - x₀)⁻¹ • (p₂ - p₁)) (D p₁ : Set E) ≤ r :=
    (Metric.infDist_le_hausdorffDist_of_mem hw'_mem hfin_star).trans
      (Metric.hausdorffDist_comm.trans_le (hpt x hxpos hxlt p₁ hystar).le)
  have htri_inf := Metric.infDist_le_infDist_add_dist (x := v)
    (y := (x - x₀)⁻¹ • (p₂ - p₁)) (s := (D p₁ : Set E))
  linarith [dist_comm v ((x - x₀)⁻¹ • (p₂ - p₁)) ▸ Metric.mem_closedBall.mp hw'_ball]

private lemma hausdorffEDist_neg_one_smul (A B : Set E) :
    Metric.hausdorffEDist ((-1 : ℝ) • A) ((-1 : ℝ) • B) = Metric.hausdorffEDist A B := by
  have hiso : Isometry (fun v : E ↦ (-1 : ℝ) • v) := by
    simpa [neg_one_smul] using isometry_neg (G := E)
  simpa only [Set.image_smul] using Metric.hausdorffEDist_image hiso (s := A) (t := B)

end MetricDerivDefs

/-! ### Completeness characterization and compactness of unanchored derivatives -/

section MetricDerivComplete

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- In a complete normed space, `IsRightMetricallyDiffAt F x₀` holds iff `anchoredDividedDiffSet`
converges uniformly on `F x₀` in extended Hausdorff distance to a family of nonempty sets `S y`. -/
theorem isRightMetricallyDiffAt_iff_exists_nonempty_set {F : ℝ → NonemptyCompacts E} {x₀ : ℝ} :
    IsRightMetricallyDiffAt F x₀ ↔
      ∃ S : E → Set E, (∀ y ∈ F x₀, (S y).Nonempty) ∧
        ∀ ε > 0, ∃ δ > 0, ∀ x, 0 < x - x₀ → x - x₀ < δ →
          ∀ y ∈ F x₀,
            Metric.hausdorffEDist (S y) (anchoredDividedDiffSet F x₀ x y) < ENNReal.ofReal ε := by
  refine ⟨fun ⟨D, hD⟩ ↦ ⟨fun y ↦ (D y : Set E), fun y _ ↦ (D y).nonempty, fun ε hε ↦ ?_⟩, ?_⟩
  · obtain ⟨δ, hδ, hpt⟩ := hasRightMetricDerivAt_iff_forall.mp hD ε hε
    exact ⟨δ, hδ, fun x hxpos hxlt y hy ↦ (ENNReal.lt_ofReal_iff_toReal_lt
      (edist_ne_top (D y) (anchoredDividedDiff F x₀ x y hy))).mpr (hpt x hxpos hxlt y hy)⟩
  · rintro ⟨S, hSne, hS⟩
    have hcomp : ∀ y ∈ F x₀, IsCompact (closure (S y)) := fun y hy ↦ by
      refine (totallyBounded_closure.mpr
        (Metric.totallyBounded_iff.mpr fun r hr ↦ ?_)).isCompact_of_isClosed isClosed_closure
      obtain ⟨δ, hδ, hpt⟩ := hS (r / 2) (half_pos hr)
      set x := x₀ + δ / 2 with hx_def
      obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp
        (isCompact_anchoredDividedDiffSet F x₀ x y).totallyBounded (r / 2) (half_pos hr)
      refine ⟨t, ht_fin, fun u hu ↦ ?_⟩
      obtain ⟨w, hw, huw⟩ := Metric.infEDist_lt_iff.mp
        ((Metric.infEDist_le_hausdorffEDist_of_mem hu).trans_lt
          (hpt x (by linarith) (by linarith) y hy))
      obtain ⟨z, hzt, hwz⟩ := mem_iUnion₂.mp (ht_cov hw)
      exact mem_iUnion₂.mpr ⟨z, hzt, Metric.mem_ball.mpr ((dist_triangle u w z).trans_lt
        (by linarith [edist_lt_ofReal.mp huw, Metric.mem_ball.mp hwz]))⟩
    let D : E → NonemptyCompacts E := fun y ↦
      @dite _ (y ∈ F x₀) (Classical.propDecidable _)
        (fun hy ↦ ⟨⟨closure (S y), hcomp y hy⟩, (hSne y hy).closure⟩) (fun _ ↦ {0})
    refine ⟨D, hasRightMetricDerivAt_iff_forall.mpr fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hpt⟩ := hS ε hε
    refine ⟨δ, hδ, fun x hxpos hxlt y hy ↦ ?_⟩
    have hDy : (D y : Set E) = closure (S y) := by dsimp only [D]; rw [dite_eq_left hy]; rfl
    have hed : Metric.hausdorffEDist (closure (S y)) (anchoredDividedDiffSet F x₀ x y) <
        ENNReal.ofReal ε := Metric.hausdorffEDist_closure_left.trans_lt (hpt x hxpos hxlt y hy)
    exact hDy ▸ (ENNReal.lt_ofReal_iff_toReal_lt (ne_top_of_lt hed)).mp hed

/-- Left counterpart of `isRightMetricallyDiffAt_iff_exists_nonempty_set`. -/
theorem isLeftMetricallyDiffAt_iff_exists_nonempty_set {F : ℝ → NonemptyCompacts E} {x₀ : ℝ} :
    IsLeftMetricallyDiffAt F x₀ ↔
      ∃ S : E → Set E, (∀ y ∈ F x₀, (S y).Nonempty) ∧
        ∀ ε > 0, ∃ δ > 0, ∀ x, 0 < x₀ - x → x₀ - x < δ →
          ∀ y ∈ F x₀,
            Metric.hausdorffEDist (S y) (anchoredDividedDiffSet F x₀ x y) < ENNReal.ofReal ε := by
  rw [isLeftMetricallyDiffAt_iff_isRightMetricallyDiffAt_comp_neg,
    isRightMetricallyDiffAt_iff_exists_nonempty_set]
  refine ⟨?_, ?_⟩
  · rintro ⟨S, hSne, hS⟩
    refine ⟨fun y ↦ (-1 : ℝ) • S y, fun y hy ↦ (hSne y (by simpa using hy)).smul_set,
      fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hpt⟩ := hS ε hε
    refine ⟨δ, hδ, fun x hxpos hxlt y hy ↦ ?_⟩
    have hed := hpt (-x) (by linarith) (by linarith) y (by simpa using hy)
    rw [anchoredDividedDiffSet_comp_neg, neg_neg] at hed
    have hinv : (-1 : ℝ) • ((-1 : ℝ) • anchoredDividedDiffSet F x₀ x y) =
        anchoredDividedDiffSet F x₀ x y := by rw [← mul_smul, neg_mul_neg, one_mul, one_smul]
    rwa [← hinv, hausdorffEDist_neg_one_smul]
  · rintro ⟨S, hSne, hS⟩
    refine ⟨fun y ↦ (-1 : ℝ) • S y, fun y hy ↦ (hSne y (by simpa using hy)).smul_set,
      fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hpt⟩ := hS ε hε
    refine ⟨δ, hδ, fun t htpos htlt y hy ↦ ?_⟩
    rw [neg_neg] at hy; rw [anchoredDividedDiffSet_comp_neg, hausdorffEDist_neg_one_smul]
    exact hpt (-t) (by linarith) (by linarith) y hy

/-- In a complete normed space, if `HasRightMetricDerivAt F D x₀`, then
`{p : E × E | p.1 ∈ F x₀ ∧ p.2 ∈ D p.1}` is compact. -/
theorem isCompact_anchoredDerivGraph_of_hasRightMetricDerivAt
    {F : ℝ → NonemptyCompacts E} {D : E → NonemptyCompacts E} {x₀ : ℝ}
    (h : HasRightMetricDerivAt F D x₀) : IsCompact {p : E × E | p.1 ∈ F x₀ ∧ p.2 ∈ D p.1} :=
  (totallyBounded_anchoredDerivGraph_of_hasRightMetricDerivAt h).isCompact_of_isClosed
    (isClosed_anchoredDerivGraph_of_hasRightMetricDerivAt h)

/-- In a complete normed space, if `HasLeftMetricDerivAt F D x₀`, then
`{p : E × E | p.1 ∈ F x₀ ∧ p.2 ∈ D p.1}` is compact. -/
theorem isCompact_anchoredDerivGraph_of_hasLeftMetricDerivAt
    {F : ℝ → NonemptyCompacts E} {D : E → NonemptyCompacts E} {x₀ : ℝ}
    (h : HasLeftMetricDerivAt F D x₀) : IsCompact {p : E × E | p.1 ∈ F x₀ ∧ p.2 ∈ D p.1} := by
  have hcomp := isCompact_anchoredDerivGraph_of_hasRightMetricDerivAt
    (hasLeftMetricDerivAt_iff_hasRightMetricDerivAt_comp_neg.mp h)
  have heq : {p : E × E | p.1 ∈ F x₀ ∧ p.2 ∈ D p.1} =
      (fun p : E × E ↦ (p.1, (-1 : ℝ) • p.2)) ''
        {p : E × E | p.1 ∈ (fun s ↦ F (-s)) (-x₀) ∧ p.2 ∈ (-1 : ℝ) • D p.1} := by
    ext ⟨y, v⟩; simp only [mem_ofPred_eq, neg_neg, mem_image, Prod.exists, Prod.mk.injEq,
      mem_smul_nonemptyCompacts_iff, neg_one_smul]
    exact ⟨fun ⟨hy, hv⟩ ↦ ⟨y, -v, ⟨hy, ⟨v, hv, rfl⟩⟩, rfl, neg_neg v⟩,
      fun ⟨_, _, ⟨hy, ⟨u, hu, hw⟩⟩, rfl, hv⟩ ↦ ⟨hy, by rwa [← hv, ← hw, neg_neg]⟩⟩
  exact heq ▸ hcomp.image (by fun_prop)

/-- Compactness of `⋃ y ∈ (F x₀ : Set E), (D y : Set E)` from `HasRightMetricDerivAt`. -/
theorem isCompact_biUnion_of_hasRightMetricDerivAt
    {F : ℝ → NonemptyCompacts E} {D : E → NonemptyCompacts E} {x₀ : ℝ}
    (h : HasRightMetricDerivAt F D x₀) : IsCompact (⋃ y ∈ (F x₀ : Set E), (D y : Set E)) :=
  (by ext v; simp [Prod.exists] : (⋃ y ∈ (F x₀ : Set E), (D y : Set E)) =
    Prod.snd '' {p : E × E | p.1 ∈ F x₀ ∧ p.2 ∈ D p.1}) ▸
    (isCompact_anchoredDerivGraph_of_hasRightMetricDerivAt h).image continuous_snd

/-- Compactness of `⋃ y ∈ (F x₀ : Set E), (D y : Set E)` from `HasLeftMetricDerivAt`. -/
theorem isCompact_biUnion_of_hasLeftMetricDerivAt
    {F : ℝ → NonemptyCompacts E} {D : E → NonemptyCompacts E} {x₀ : ℝ}
    (h : HasLeftMetricDerivAt F D x₀) : IsCompact (⋃ y ∈ (F x₀ : Set E), (D y : Set E)) :=
  (by ext v; simp [Prod.exists] : (⋃ y ∈ (F x₀ : Set E), (D y : Set E)) =
    Prod.snd '' {p : E × E | p.1 ∈ F x₀ ∧ p.2 ∈ D p.1}) ▸
    (isCompact_anchoredDerivGraph_of_hasLeftMetricDerivAt h).image continuous_snd

/-- The unanchored right metric derivative $D^M_+ F(x_0)$ in `NonemptyCompacts E`. -/
def rightMetricDeriv (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) : NonemptyCompacts E :=
  @dite _ (IsRightMetricallyDiffAt F x₀) (Classical.propDecidable _)
    (fun h ↦ ⟨⟨rightMetricDerivSet F x₀,
        isCompact_biUnion_of_hasRightMetricDerivAt h.hasRightMetricDerivAt⟩,
      rightMetricDerivSet_nonempty F x₀⟩) (fun _ ↦ {0})

theorem rightMetricDeriv_def (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) : rightMetricDeriv F x₀ =
    @dite _ (IsRightMetricallyDiffAt F x₀) (Classical.propDecidable _)
      (fun h ↦ ⟨⟨rightMetricDerivSet F x₀,
          isCompact_biUnion_of_hasRightMetricDerivAt h.hasRightMetricDerivAt⟩,
        rightMetricDerivSet_nonempty F x₀⟩) (fun _ ↦ {0}) := rfl

/-- Union formula for `rightMetricDeriv F x₀` when `IsRightMetricallyDiffAt F x₀`. -/
theorem coe_rightMetricDeriv_of_isRightMetricallyDiffAt {F : ℝ → NonemptyCompacts E} {x₀ : ℝ}
    (h : IsRightMetricallyDiffAt F x₀) : (rightMetricDeriv F x₀ : Set E) =
      ⋃ y ∈ (F x₀ : Set E), (rightMetricDerivAnchored F x₀ y : Set E) := by
  rw [rightMetricDeriv_def, dite_eq_left h]; rfl

@[simp, norm_cast]
theorem coe_rightMetricDeriv (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) :
    (rightMetricDeriv F x₀ : Set E) = rightMetricDerivSet F x₀ := by
  classical
  by_cases h : IsRightMetricallyDiffAt F x₀
  · exact coe_rightMetricDeriv_of_isRightMetricallyDiffAt h
  · rw [rightMetricDeriv_def, dite_eq_right h, NonemptyCompacts.coe_singleton,
      rightMetricDerivSet_def]
    ext v; simp only [mem_singleton_iff, mem_iUnion₂, SetLike.mem_coe, rightMetricDerivAnchored_def,
      dite_eq_right h, NonemptyCompacts.mem_singleton]
    exact ⟨fun hv ↦ let ⟨y, hy⟩ := (F x₀).nonempty; ⟨y, hy, hv⟩, fun ⟨_, _, hv⟩ ↦ hv⟩

@[simp, grind =]
theorem mem_rightMetricDeriv_iff {F : ℝ → NonemptyCompacts E} {x₀ : ℝ} {v : E} :
    v ∈ rightMetricDeriv F x₀ ↔ ∃ y ∈ F x₀, v ∈ rightMetricDerivAnchored F x₀ y := by
  rw [← SetLike.mem_coe, coe_rightMetricDeriv, mem_rightMetricDerivSet_iff]

/-- The unanchored left metric derivative $D^M_- F(x_0)$ in `NonemptyCompacts E`. -/
def leftMetricDeriv (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) : NonemptyCompacts E :=
  @dite _ (IsLeftMetricallyDiffAt F x₀) (Classical.propDecidable _)
    (fun h ↦ ⟨⟨leftMetricDerivSet F x₀,
        isCompact_biUnion_of_hasLeftMetricDerivAt h.hasLeftMetricDerivAt⟩,
      leftMetricDerivSet_nonempty F x₀⟩) (fun _ ↦ {0})

theorem leftMetricDeriv_def (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) : leftMetricDeriv F x₀ =
    @dite _ (IsLeftMetricallyDiffAt F x₀) (Classical.propDecidable _)
      (fun h ↦ ⟨⟨leftMetricDerivSet F x₀,
          isCompact_biUnion_of_hasLeftMetricDerivAt h.hasLeftMetricDerivAt⟩,
        leftMetricDerivSet_nonempty F x₀⟩) (fun _ ↦ {0}) := rfl

/-- Union formula for `leftMetricDeriv F x₀` when `IsLeftMetricallyDiffAt F x₀`. -/
theorem coe_leftMetricDeriv_of_isLeftMetricallyDiffAt {F : ℝ → NonemptyCompacts E} {x₀ : ℝ}
    (h : IsLeftMetricallyDiffAt F x₀) : (leftMetricDeriv F x₀ : Set E) =
      ⋃ y ∈ (F x₀ : Set E), (leftMetricDerivAnchored F x₀ y : Set E) := by
  rw [leftMetricDeriv_def, dite_eq_left h]; rfl

@[simp, norm_cast]
theorem coe_leftMetricDeriv (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) :
    (leftMetricDeriv F x₀ : Set E) = leftMetricDerivSet F x₀ := by
  classical
  by_cases h : IsLeftMetricallyDiffAt F x₀
  · exact coe_leftMetricDeriv_of_isLeftMetricallyDiffAt h
  · rw [leftMetricDeriv_def, dite_eq_right h, NonemptyCompacts.coe_singleton,
      leftMetricDerivSet_def]
    ext v; simp only [mem_singleton_iff, mem_iUnion₂, SetLike.mem_coe, leftMetricDerivAnchored_def,
      dite_eq_right h, NonemptyCompacts.mem_singleton]
    exact ⟨fun hv ↦ let ⟨y, hy⟩ := (F x₀).nonempty; ⟨y, hy, hv⟩, fun ⟨_, _, hv⟩ ↦ hv⟩

@[simp, grind =]
theorem mem_leftMetricDeriv_iff {F : ℝ → NonemptyCompacts E} {x₀ : ℝ} {v : E} :
    v ∈ leftMetricDeriv F x₀ ↔ ∃ y ∈ F x₀, v ∈ leftMetricDerivAnchored F x₀ y := by
  rw [← SetLike.mem_coe, coe_leftMetricDeriv, mem_leftMetricDerivSet_iff]

private lemma leftMetricDeriv_eq_neg_one_smul (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) :
    leftMetricDeriv F x₀ = (-1 : ℝ) • rightMetricDeriv (fun s ↦ F (-s)) (-x₀) := by
  refine SetLike.ext fun v ↦ ?_
  simp only [mem_leftMetricDeriv_iff, mem_smul_nonemptyCompacts_iff, mem_rightMetricDeriv_iff,
    neg_neg, neg_one_smul]
  refine ⟨fun ⟨y, hy, hv⟩ ↦ ?_, fun ⟨u, ⟨y, hy, hu⟩, hv⟩ ↦ ⟨y, hy, ?_⟩⟩
  · rw [leftMetricDerivAnchored_eq_neg_one_smul F x₀ hy, mem_smul_nonemptyCompacts_iff] at hv
    rcases hv with ⟨u, hu, rfl⟩; exact ⟨u, ⟨y, hy, hu⟩, neg_one_smul ℝ u ▸ rfl⟩
  · rw [← hv, leftMetricDerivAnchored_eq_neg_one_smul F x₀ hy, mem_smul_nonemptyCompacts_iff]
    exact ⟨u, hu, neg_one_smul ℝ u⟩

/-- Convergence of `(x - x₀)⁻¹ • (F x ⊖ F x₀)` to `rightMetricDeriv F x₀` as `x → x₀⁺`. -/
theorem IsRightMetricallyDiffAt.tendsto_dividedDiff {F : ℝ → NonemptyCompacts E} {x₀ : ℝ}
    (h : IsRightMetricallyDiffAt F x₀) :
    Filter.Tendsto (fun x ↦ (x - x₀)⁻¹ • metricDiff (F x) (F x₀))
      (nhdsWithin x₀ (Set.Ioi x₀)) (nhds (rightMetricDeriv F x₀)) :=
  Metric.tendsto_nhds.mpr fun ε hε ↦ let ⟨δ, hδ, hsup⟩ := h.hasRightMetricDerivAt ε hε
    Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ, fun x ⟨hball, hx_mem⟩ ↦ by
      have hxpos : 0 < x - x₀ := sub_pos.mpr hx_mem
      have hd := Metric.mem_ball.mp hball; rw [Real.dist_eq, abs_of_pos hxpos] at hd
      obtain ⟨hbdd, hlt⟩ := hsup x hxpos hd; dsimp only [mem_ofPred_eq]
      rw [← dividedDiff_eq_smul_metricDiff, dist_comm, NonemptyCompacts.dist_eq,
        coe_rightMetricDeriv_of_isRightMetricallyDiffAt h, coe_dividedDiff, dividedDiffSet_def]
      exact (hausdorffDist_biUnion_le (F x₀).nonempty (fun y hy ↦
        edist_ne_top (rightMetricDerivAnchored F x₀ y) (anchoredDividedDiff F x₀ x y hy))
        hbdd).trans_lt hlt⟩

/-- Convergence of `(x - x₀)⁻¹ • (F x ⊖ F x₀)` to `leftMetricDeriv F x₀` as `x → x₀⁻`. -/
theorem IsLeftMetricallyDiffAt.tendsto_dividedDiff {F : ℝ → NonemptyCompacts E} {x₀ : ℝ}
    (h : IsLeftMetricallyDiffAt F x₀) :
    Filter.Tendsto (fun x ↦ (x - x₀)⁻¹ • metricDiff (F x) (F x₀))
      (nhdsWithin x₀ (Set.Iio x₀)) (nhds (leftMetricDeriv F x₀)) :=
  Metric.tendsto_nhds.mpr fun ε hε ↦ let ⟨δ, hδ, hsup⟩ := h.hasLeftMetricDerivAt ε hε
    Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ, fun x ⟨hball, hx_mem⟩ ↦ by
      have hxpos : 0 < x₀ - x := sub_pos.mpr hx_mem
      have hd := Metric.mem_ball.mp hball; rw [dist_comm, Real.dist_eq, abs_of_pos hxpos] at hd
      obtain ⟨hbdd, hlt⟩ := hsup x hxpos hd; dsimp only [mem_ofPred_eq]
      rw [← dividedDiff_eq_smul_metricDiff, dist_comm, NonemptyCompacts.dist_eq,
        coe_leftMetricDeriv_of_isLeftMetricallyDiffAt h, coe_dividedDiff, dividedDiffSet_def]
      exact (hausdorffDist_biUnion_le (F x₀).nonempty (fun y hy ↦
        edist_ne_top (leftMetricDerivAnchored F x₀ y) (anchoredDividedDiff F x₀ x y hy))
        hbdd).trans_lt hlt⟩

end MetricDerivComplete

/-! ### Modulus-of-continuity characterization -/

section ModulusCharacterization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma exists_continuousOn_modulus_of_tendsto_zero {g : ℝ → ℝ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hg_nonneg : ∀ s, 0 < s → s < δ₀ → 0 ≤ g s)
    (hg_lim : ∀ ε > 0, ∃ δ > 0, ∀ s, 0 < s → s < δ → g s < ε) :
    ∃ (ω : ℝ → ℝ) (δ : ℝ), 0 < δ ∧ ContinuousOn ω (Set.Ici 0) ∧
      (∀ t ≥ 0, 0 ≤ ω t) ∧ ω 0 = 0 ∧ ∀ s, 0 < s → s < δ → g s ≤ ω s := by
  obtain ⟨δ₁, hδ₁, hg_one⟩ := hg_lim 1 one_pos
  set η₀ := min (δ₀ / 2) (δ₁ / 2); have hη₀ : 0 < η₀ := lt_min (half_pos hδ₀) (half_pos hδ₁)
  have hη₀_lt_δ₀ : η₀ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀)
  have hη₀_lt_δ₁ : η₀ < δ₁ := (min_le_right _ _).trans_lt (half_lt_self hδ₁)
  let gBar : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else sSup (g '' Set.Ioc 0 (min t η₀))
  have hgBar_ne : ∀ t > 0, (g '' Set.Ioc 0 (min t η₀)).Nonempty :=
    fun t ht ↦ ⟨g (min t η₀), mem_image_of_mem g ⟨lt_min ht hη₀, le_rfl⟩⟩
  have hgBar_bdd : ∀ t > 0, BddAbove (g '' Set.Ioc 0 (min t η₀)) := fun t _ ↦
    ⟨1, by rintro _ ⟨s, hs, rfl⟩; exact (hg_one s hs.1
      (hs.2.trans_lt ((min_le_right t η₀).trans_lt hη₀_lt_δ₁))).le⟩
  have hgBar_nonneg : ∀ t, 0 ≤ gBar t := fun t ↦ by
    dsimp only [gBar]; split_ifs with ht; · exact le_rfl
    push Not at ht
    exact (hg_nonneg _ (lt_min ht hη₀) ((min_le_right t η₀).trans_lt hη₀_lt_δ₀)).trans
      (le_csSup (hgBar_bdd t ht) (mem_image_of_mem g ⟨lt_min ht hη₀, le_rfl⟩))
  have hgBar_mono : Monotone gBar := fun t₁ t₂ ht₁₂ ↦ by
    by_cases ht₁ : t₁ ≤ 0
    · rw [show gBar t₁ = 0 from ite_eq_left ht₁]; exact hgBar_nonneg t₂
    · push Not at ht₁; have ht₂ : 0 < t₂ := ht₁.trans_le ht₁₂
      dsimp only [gBar]; rw [ite_eq_right ht₁.not_ge, ite_eq_right ht₂.not_ge]
      exact csSup_le_csSup (hgBar_bdd t₂ ht₂) (hgBar_ne t₁ ht₁)
        (image_mono (Set.Ioc_subset_Ioc_right (min_le_min_right η₀ ht₁₂)))
  have hg_le_gBar : ∀ s, 0 < s → s < η₀ → g s ≤ gBar s := fun s hspos hslt ↦ by
    dsimp only [gBar]; rw [ite_eq_right hspos.not_ge]
    exact le_csSup (hgBar_bdd s hspos) (mem_image_of_mem g ⟨hspos, le_min le_rfl hslt.le⟩)
  have hgBar_lim : ∀ ε > 0, ∃ δ > 0, ∀ t, 0 < t → t < δ → gBar t < ε := fun ε hε ↦ by
    obtain ⟨δ_ε, hδ_ε, hpt⟩ := hg_lim (ε / 2) (half_pos hε)
    refine ⟨min η₀ δ_ε, lt_min hη₀ hδ_ε, fun t htpos htlt ↦ ?_⟩
    dsimp only [gBar]; rw [ite_eq_right htpos.not_ge]
    refine (csSup_le (hgBar_ne t htpos) ?_).trans_lt (half_lt_self hε)
    rintro _ ⟨s, hs, rfl⟩
    exact (hpt s hs.1 (hs.2.trans_lt ((min_le_left t η₀).trans_lt
      (htlt.trans_le (min_le_right _ _))))).le
  have hInt : ∀ a b, IntervalIntegrable gBar MeasureTheory.volume a b :=
    fun _ _ ↦ hgBar_mono.intervalIntegrable
  let ω : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else t⁻¹ * ∫ s in t..(2 * t), gBar s
  have hω_zero : ω 0 = 0 := ite_eq_left le_rfl
  have hω_nonneg : ∀ t ≥ 0, 0 ≤ ω t := fun t _ ↦ by
    dsimp only [ω]; split_ifs with ht0; · exact le_rfl
    push Not at ht0
    exact mul_nonneg (inv_nonneg.mpr ht0.le)
      (intervalIntegral.integral_nonneg (by linarith) fun s _ ↦ hgBar_nonneg s)
  have hgBar_le_ω : ∀ t > 0, gBar t ≤ ω t := fun t ht ↦ by
    dsimp only [ω]; rw [ite_eq_right ht.not_ge]
    have hle_int : t * gBar t ≤ ∫ s in t..(2 * t), gBar s := by
      rw [show t * gBar t = ∫ _ in t..(2 * t), gBar t by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring]
      exact intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hInt t (2 * t)) fun s hs ↦ hgBar_mono hs.1
    exact (inv_mul_cancel_left₀ ht.ne' (gBar t)).symm.trans_le
      (mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr ht.le))
  have hω_le_gBar : ∀ t > 0, ω t ≤ gBar (2 * t) := fun t ht ↦ by
    dsimp only [ω]; rw [ite_eq_right ht.not_ge]
    have hle_int : ∫ s in t..(2 * t), gBar s ≤ t * gBar (2 * t) := by
      rw [show t * gBar (2 * t) = ∫ _ in t..(2 * t), gBar (2 * t) by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring]
      exact intervalIntegral.integral_mono_on (by linarith) (hInt t (2 * t))
        intervalIntegrable_const fun s hs ↦ hgBar_mono hs.2
    exact (mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr ht.le)).trans_eq
      (inv_mul_cancel_left₀ ht.ne' _)
  have hω_cont : ContinuousOn ω (Set.Ici 0) := fun t ht ↦ by
    rcases (Set.mem_Ici.mp ht).eq_or_lt with rfl | ht_pos
    · rw [Metric.continuousWithinAt_iff]; intro ε hε
      obtain ⟨δ', hδ', hlim⟩ := hgBar_lim ε hε
      refine ⟨δ' / 2, half_pos hδ', fun u hu_mem hdist ↦ ?_⟩
      rcases (Set.mem_Ici.mp hu_mem).eq_or_lt with rfl | hu_pos
      · simp [hω_zero, hε]
      · rw [Real.dist_eq, sub_zero, abs_of_pos hu_pos] at hdist
        rw [hω_zero, Real.dist_eq, sub_zero, abs_of_nonneg (hω_nonneg u hu_pos.le)]
        exact (hω_le_gBar u hu_pos).trans_lt (hlim (2 * u) (by positivity) (by linarith))
    · refine ContinuousAt.continuousWithinAt ?_
      let P : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, gBar s
      have hP_cont : Continuous P := intervalIntegral.continuous_primitive hInt 0
      have hfun_cont : ContinuousAt (fun u ↦ u⁻¹ * (P (2 * u) - P u)) t :=
        (continuousAt_inv₀ ht_pos.ne').mul
          (((hP_cont.comp (continuous_const.mul continuous_id)).sub hP_cont).continuousAt)
      refine hfun_cont.congr ?_
      filter_upwards [Ioi_mem_nhds ht_pos] with u hu
      dsimp only [ω, P]; rw [ite_eq_right (Set.mem_Ioi.mp hu).not_ge]; congr 1
      linarith [intervalIntegral.integral_add_adjacent_intervals (hInt 0 u) (hInt u (2 * u))]
  exact ⟨ω, η₀, hη₀, hω_cont, hω_nonneg, hω_zero,
    fun s hspos hslt ↦ (hg_le_gBar s hspos hslt).trans (hgBar_le_ω s hspos)⟩

/-- Modulus-of-continuity characterization of `HasRightMetricDerivAt`. -/
theorem hasRightMetricDerivAt_iff_exists_modulus {F : ℝ → NonemptyCompacts E}
    {D : E → NonemptyCompacts E} {x₀ : ℝ} : HasRightMetricDerivAt F D x₀ ↔
      ∃ (ω : ℝ → ℝ) (δ : ℝ), 0 < δ ∧ ContinuousOn ω (Set.Ici 0) ∧
        (∀ t ≥ 0, 0 ≤ ω t) ∧ ω 0 = 0 ∧ ∀ x, 0 < x - x₀ → x - x₀ < δ →
          BddAbove
            ((fun y ↦ Metric.hausdorffDist (anchoredDividedDiffSet F x₀ x y) (D y : Set E)) ''
              (F x₀ : Set E)) ∧
          sSup ((fun y ↦ Metric.hausdorffDist (anchoredDividedDiffSet F x₀ x y) (D y : Set E)) ''
            (F x₀ : Set E)) ≤ ω |x - x₀| := by
  have hcomm : ∀ x,
      ((fun y ↦ Metric.hausdorffDist (anchoredDividedDiffSet F x₀ x y) (D y : Set E)) ''
        (F x₀ : Set E)) =
      ((fun y ↦ Metric.hausdorffDist (D y : Set E) (anchoredDividedDiffSet F x₀ x y)) ''
        (F x₀ : Set E)) := fun _ ↦ by ext r; simp [Metric.hausdorffDist_comm]
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨δ₀, hδ₀, hbdd₀⟩ := h 1 one_pos
    let g : ℝ → ℝ := fun s ↦ sSup
      ((fun y ↦ Metric.hausdorffDist (anchoredDividedDiffSet F x₀ (x₀ + s) y) (D y : Set E)) ''
        (F x₀ : Set E))
    have hg_nonneg : ∀ s, 0 < s → s < δ₀ → 0 ≤ g s := fun s hspos hslt ↦ by
      obtain ⟨hbdd, _⟩ := hbdd₀ (x₀ + s) (by linarith) (by linarith)
      obtain ⟨y₀, hy₀⟩ := (F x₀).nonempty; dsimp only [g]; rw [hcomm]
      exact Metric.hausdorffDist_nonneg.trans (le_csSup hbdd (mem_image_of_mem _ hy₀))
    have hg_lim : ∀ ε > 0, ∃ δ > 0, ∀ s, 0 < s → s < δ → g s < ε := fun ε hε ↦
      let ⟨δ, hδ, hsup⟩ := h ε hε
      ⟨δ, hδ, fun s _ _ ↦ by
        dsimp only [g]; rw [hcomm]; exact (hsup (x₀ + s) (by linarith) (by linarith)).2⟩
    obtain ⟨ω, δ, hδ, hω_cont, hω_nonneg, hω_zero, hω_le⟩ :=
      exists_continuousOn_modulus_of_tendsto_zero hδ₀ hg_nonneg hg_lim
    refine ⟨ω, min δ δ₀, lt_min hδ hδ₀, hω_cont, hω_nonneg, hω_zero, fun x hxpos hxlt ↦
      ⟨hcomm x ▸ (hbdd₀ x hxpos (hxlt.trans_le (min_le_right _ _))).1, ?_⟩⟩
    rw [abs_of_pos hxpos]; simpa [g] using hω_le (x - x₀) hxpos (hxlt.trans_le (min_le_left _ _))
  · rintro ⟨ω, δ, hδ, hω_cont, _, hω_zero, hbound⟩ ε hε
    obtain ⟨δ₁, hδ₁, hω_lt⟩ :=
      Metric.continuousWithinAt_iff.mp (hω_cont 0 (le_rfl : (0 : ℝ) ∈ Set.Ici 0)) ε hε
    refine ⟨min δ δ₁, lt_min hδ hδ₁, fun x hxpos hxlt ↦ ?_⟩
    obtain ⟨hbdd, hle⟩ := hbound x hxpos (hxlt.trans_le (min_le_left _ _))
    rw [← hcomm]; refine ⟨hbdd, hle.trans_lt ?_⟩
    have hdist : dist |x - x₀| 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_abs, abs_of_pos hxpos]; exact hxlt.trans_le (min_le_right _ _)
    have hlt := hω_lt (abs_nonneg _) hdist
    rw [hω_zero, Real.dist_eq, sub_zero] at hlt; exact (le_abs_self _).trans_lt hlt

/-- Modulus-of-continuity characterization of `IsRightMetricallyDiffAt`. -/
theorem isRightMetricallyDiffAt_iff_exists_modulus {F : ℝ → NonemptyCompacts E} {x₀ : ℝ} :
    IsRightMetricallyDiffAt F x₀ ↔
      ∃ (D : E → NonemptyCompacts E) (ω : ℝ → ℝ) (δ : ℝ),
        0 < δ ∧ ContinuousOn ω (Set.Ici 0) ∧ (∀ t ≥ 0, 0 ≤ ω t) ∧ ω 0 = 0 ∧
        ∀ x, 0 < x - x₀ → x - x₀ < δ →
          BddAbove
            ((fun y ↦ Metric.hausdorffDist (anchoredDividedDiffSet F x₀ x y) (D y : Set E)) ''
              (F x₀ : Set E)) ∧
          sSup ((fun y ↦ Metric.hausdorffDist (anchoredDividedDiffSet F x₀ x y) (D y : Set E)) ''
            (F x₀ : Set E)) ≤ ω |x - x₀| :=
  exists_congr fun _ ↦ hasRightMetricDerivAt_iff_exists_modulus

/-- Modulus-of-continuity characterization of `HasLeftMetricDerivAt`. -/
theorem hasLeftMetricDerivAt_iff_exists_modulus {F : ℝ → NonemptyCompacts E}
    {D : E → NonemptyCompacts E} {x₀ : ℝ} : HasLeftMetricDerivAt F D x₀ ↔
      ∃ (ω : ℝ → ℝ) (δ : ℝ), 0 < δ ∧ ContinuousOn ω (Set.Ici 0) ∧
        (∀ t ≥ 0, 0 ≤ ω t) ∧ ω 0 = 0 ∧ ∀ x, 0 < x₀ - x → x₀ - x < δ →
          BddAbove
            ((fun y ↦ Metric.hausdorffDist (anchoredDividedDiffSet F x₀ x y) (D y : Set E)) ''
              (F x₀ : Set E)) ∧
          sSup ((fun y ↦ Metric.hausdorffDist (anchoredDividedDiffSet F x₀ x y) (D y : Set E)) ''
            (F x₀ : Set E)) ≤ ω |x - x₀| := by
  rw [hasLeftMetricDerivAt_iff_hasRightMetricDerivAt_comp_neg,
    hasRightMetricDerivAt_iff_exists_modulus]
  have hset_eq : ∀ x,
      ((fun y ↦ Metric.hausdorffDist (anchoredDividedDiffSet (fun s ↦ F (-s)) (-x₀) (-x) y)
        (((-1 : ℝ) • D y : NonemptyCompacts E) : Set E)) '' ((fun s ↦ F (-s)) (-x₀) : Set E)) =
      ((fun y ↦ Metric.hausdorffDist (anchoredDividedDiffSet F x₀ x y) (D y : Set E)) ''
        (F x₀ : Set E)) := fun x ↦ by
    ext r; simp only [mem_image, SetLike.mem_coe, neg_neg]
    exact exists_congr fun y ↦ and_congr_right fun hy ↦ by
      rw [Metric.hausdorffDist_comm,
        hausdorffDist_neg_one_smul_anchoredDividedDiffSet F D x₀ x hy, Metric.hausdorffDist_comm]
  refine ⟨?_, ?_⟩
  · rintro ⟨ω, δ, hδ, hω_cont, hω_nonneg, hω_zero, hbound⟩
    refine ⟨ω, δ, hδ, hω_cont, hω_nonneg, hω_zero, fun x hxpos hxlt ↦ ?_⟩
    obtain ⟨hbdd, hle⟩ := hbound (-x) (by linarith) (by linarith)
    rw [hset_eq x] at hbdd hle
    exact ⟨hbdd, (by rw [show -x - -x₀ = -(x - x₀) by ring, abs_neg] : |-x - -x₀| = |x - x₀|) ▸ hle⟩
  · rintro ⟨ω, δ, hδ, hω_cont, hω_nonneg, hω_zero, hbound⟩
    refine ⟨ω, δ, hδ, hω_cont, hω_nonneg, hω_zero, fun t htpos htlt ↦ ?_⟩
    obtain ⟨hbdd, hle⟩ := hbound (-t) (by linarith) (by linarith)
    have heq := hset_eq (-t); rw [neg_neg] at heq; rw [heq]
    exact ⟨hbdd, (by rw [show -t - x₀ = -(t - -x₀) by ring, abs_neg] : |-t - x₀| = |t - -x₀|) ▸ hle⟩

/-- Modulus-of-continuity characterization of `IsLeftMetricallyDiffAt`. -/
theorem isLeftMetricallyDiffAt_iff_exists_modulus {F : ℝ → NonemptyCompacts E} {x₀ : ℝ} :
    IsLeftMetricallyDiffAt F x₀ ↔
      ∃ (D : E → NonemptyCompacts E) (ω : ℝ → ℝ) (δ : ℝ),
        0 < δ ∧ ContinuousOn ω (Set.Ici 0) ∧ (∀ t ≥ 0, 0 ≤ ω t) ∧ ω 0 = 0 ∧
        ∀ x, 0 < x₀ - x → x₀ - x < δ →
          BddAbove
            ((fun y ↦ Metric.hausdorffDist (anchoredDividedDiffSet F x₀ x y) (D y : Set E)) ''
              (F x₀ : Set E)) ∧
          sSup ((fun y ↦ Metric.hausdorffDist (anchoredDividedDiffSet F x₀ x y) (D y : Set E)) ''
            (F x₀ : Set E)) ≤ ω |x - x₀| :=
  exists_congr fun _ ↦ hasLeftMetricDerivAt_iff_exists_modulus

end ModulusCharacterization

/-! ### Continuity, constant multifunctions, and boundary localization -/

section MetricDerivProperties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Right metric differentiability at `x₀` implies right continuity at `x₀`. -/
theorem IsRightMetricallyDiffAt.continuousWithinAt {F : ℝ → NonemptyCompacts E} {x₀ : ℝ}
    (h : IsRightMetricallyDiffAt F x₀) : ContinuousWithinAt F (Set.Ici x₀) x₀ := by
  obtain ⟨D, hD⟩ := h
  obtain ⟨δ₁, hδ₁, hpt₁⟩ := hasRightMetricDerivAt_iff_forall.mp hD 1 one_pos
  set x₁ := x₀ + δ₁ / 2 with hx₁_def
  set M := setNorm (dividedDiff F x₀ x₁) + 1 with hM_def
  have hM_pos : 0 < M + 1 := by linarith [setNorm_nonneg (dividedDiff F x₀ x₁)]
  have hD_norm : ∀ y₀ (hy₀ : y₀ ∈ F x₀), setNorm (D y₀) ≤ M := fun y₀ hy₀ ↦ by
    set A₁ := anchoredDividedDiff F x₀ x₁ y₀ hy₀
    have hA₁_le : setNorm A₁ ≤ setNorm (dividedDiff F x₀ x₁) :=
      setNorm_le_iff.mpr fun v hv ↦ norm_le_setNorm_of_mem (subset_biUnion_of_mem hy₀ hv)
    have hd₁ : dist (D y₀) A₁ < 1 := hpt₁ x₁ (by linarith) (by linarith) y₀ hy₀
    have htri := dist_triangle (D y₀) A₁ {0}
    rw [← setNorm_eq_dist_singleton_zero, ← setNorm_eq_dist_singleton_zero] at htri
    linarith
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  refine ⟨min δ₁ (ε / (M + 1)), lt_min hδ₁ (div_pos hε hM_pos), fun x hx_mem hdist ↦ ?_⟩
  rcases (Set.mem_Ici.mp hx_mem).eq_or_lt with rfl | hx_gt
  · simp [hε]
  · have hxpos : 0 < x - x₀ := sub_pos.mpr hx_gt
    rw [Real.dist_eq, abs_of_pos hxpos] at hdist
    obtain ⟨⟨y₀, y⟩, hpair, _, hpair_dist⟩ := exists_mem_metricPairs_dist_eq (F x₀) (F x)
    have hy₀ : y₀ ∈ F x₀ := (mem_metricPairs_iff.mp hpair).1
    set Ax := anchoredDividedDiff F x₀ x y₀ hy₀
    have hd_x : dist (D y₀) Ax < 1 := hpt₁ x hxpos (hdist.trans_le (min_le_left _ _)) y₀ hy₀
    have htri := dist_triangle Ax (D y₀) {0}
    rw [← setNorm_eq_dist_singleton_zero, ← setNorm_eq_dist_singleton_zero, dist_comm] at htri
    have hAx_norm : setNorm Ax ≤ M + 1 := by linarith [hD_norm y₀ hy₀]
    have hv_norm : ‖(x - x₀)⁻¹ • (y - y₀)‖ ≤ M + 1 :=
      (norm_le_setNorm_of_mem (⟨y, hpair, rfl⟩ : (x - x₀)⁻¹ • (y - y₀) ∈ Ax)).trans hAx_norm
    have hy_norm : ‖y - y₀‖ = (x - x₀) * ‖(x - x₀)⁻¹ • (y - y₀)‖ := by
      conv_lhs => rw [(smul_inv_smul₀ hxpos.ne' (y - y₀)).symm]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hxpos]
    calc
      dist (F x) (F x₀) = ‖y - y₀‖ :=
        (dist_comm _ _).trans (hpair_dist.symm.trans (dist_comm y₀ y ▸ dist_eq_norm y y₀))
      _ ≤ (x - x₀) * (M + 1) := hy_norm ▸ mul_le_mul_of_nonneg_left hv_norm hxpos.le
      _ < (ε / (M + 1)) * (M + 1) :=
        mul_lt_mul_of_pos_right (hdist.trans_le (min_le_right _ _)) hM_pos
      _ = ε := div_mul_cancel₀ ε hM_pos.ne'

/-- Left metric differentiability at `x₀` implies left continuity at `x₀`. -/
theorem IsLeftMetricallyDiffAt.continuousWithinAt {F : ℝ → NonemptyCompacts E} {x₀ : ℝ}
    (h : IsLeftMetricallyDiffAt F x₀) : ContinuousWithinAt F (Set.Iic x₀) x₀ := by
  have h' := (isLeftMetricallyDiffAt_iff_isRightMetricallyDiffAt_comp_neg.mp h).continuousWithinAt
  simpa [Function.comp_def] using
    h'.comp continuous_neg.continuousWithinAt (fun _ hx ↦ neg_le_neg hx)

/-- Two-sided metric differentiability at `x₀` implies continuity at `x₀`. -/
theorem IsMetricallyDiffAt.continuousAt {F : ℝ → NonemptyCompacts E} {x₀ : ℝ}
    (h : IsMetricallyDiffAt F x₀) : ContinuousAt F x₀ :=
  continuousAt_iff_continuous_left_right.mpr ⟨h.2.continuousWithinAt, h.1.continuousWithinAt⟩

/-- A globally constant multifunction `fun _ ↦ C` has right metric derivative `{0}` everywhere. -/
theorem hasRightMetricDerivAt_const (C : NonemptyCompacts E) (x₀ : ℝ) :
    HasRightMetricDerivAt (fun _ ↦ C) (fun _ ↦ {0}) x₀ :=
  hasRightMetricDerivAt_iff_forall.mpr fun ε hε ↦ ⟨1, one_pos, fun x _ _ y hy ↦ by
    have hset : anchoredDividedDiffSet (fun _ ↦ C) x₀ x y = {0} := by
      ext v; simp only [mem_anchoredDividedDiffSet_iff, mem_metricPairs_self_iff, mem_singleton_iff]
      exact ⟨fun ⟨_, ⟨_, rfl⟩, hv⟩ ↦ by simp [hv], fun hv ↦ ⟨y, ⟨hy, rfl⟩, by simp [hv]⟩⟩
    simpa [hset] using hε⟩

/-- A globally constant multifunction `fun _ ↦ C` has left metric derivative `{0}` everywhere. -/
theorem hasLeftMetricDerivAt_const (C : NonemptyCompacts E) (x₀ : ℝ) :
    HasLeftMetricDerivAt (fun _ ↦ C) (fun _ ↦ {0}) x₀ :=
  hasLeftMetricDerivAt_iff_hasRightMetricDerivAt_comp_neg.mpr
    ((hasRightMetricDerivAt_const C (-x₀)).congr_deriv fun _ _ ↦ by simp)

/-- A globally constant multifunction `fun _ ↦ C` is metrically differentiable everywhere. -/
theorem isMetricallyDiffAt_const (C : NonemptyCompacts E) (x₀ : ℝ) :
    IsMetricallyDiffAt (fun _ ↦ C) x₀ :=
  ⟨⟨_, hasRightMetricDerivAt_const C x₀⟩, ⟨_, hasLeftMetricDerivAt_const C x₀⟩⟩

/-- `rightMetricDerivAnchored` of a constant multifunction `fun _ ↦ C` is `{0}` on `C`. -/
theorem rightMetricDerivAnchored_const (C : NonemptyCompacts E) (x₀ : ℝ) {y : E} (hy : y ∈ C) :
    rightMetricDerivAnchored (fun _ ↦ C) x₀ y = {0} :=
  (hasRightMetricDerivAt_const C x₀).rightMetricDerivAnchored_eq hy

/-- `leftMetricDerivAnchored` of a constant multifunction `fun _ ↦ C` is `{0}` on `C`. -/
theorem leftMetricDerivAnchored_const (C : NonemptyCompacts E) (x₀ : ℝ) {y : E} (hy : y ∈ C) :
    leftMetricDerivAnchored (fun _ ↦ C) x₀ y = {0} :=
  (hasLeftMetricDerivAt_const C x₀).leftMetricDerivAnchored_eq hy

/-- Right metric derivative `{0}` for a multifunction constant on `Set.Ioo a b`. -/
theorem hasRightMetricDerivAt_of_eqOn_Ioo {F : ℝ → NonemptyCompacts E} {C : NonemptyCompacts E}
    {a b x₀ : ℝ} (hC : ∀ x ∈ Set.Ioo a b, F x = C) (hx₀ : x₀ ∈ Set.Ioo a b) :
    HasRightMetricDerivAt F (fun _ ↦ {0}) x₀ :=
  (hasRightMetricDerivAt_const C x₀).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
    (nhdsWithin_le_nhds (Ioo_mem_nhds hx₀.1 hx₀.2)) fun x hx ↦ (hC x hx).symm)

/-- Left metric derivative `{0}` for a multifunction constant on `Set.Ioo a b`. -/
theorem hasLeftMetricDerivAt_of_eqOn_Ioo {F : ℝ → NonemptyCompacts E} {C : NonemptyCompacts E}
    {a b x₀ : ℝ} (hC : ∀ x ∈ Set.Ioo a b, F x = C) (hx₀ : x₀ ∈ Set.Ioo a b) :
    HasLeftMetricDerivAt F (fun _ ↦ {0}) x₀ :=
  (hasLeftMetricDerivAt_const C x₀).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
    (nhdsWithin_le_nhds (Ioo_mem_nhds hx₀.1 hx₀.2)) fun x hx ↦ (hC x hx).symm)

/-- Metric differentiability on `Set.Ioo a b` of a multifunction constant on `Set.Ioo a b`. -/
theorem isMetricallyDiffAt_of_eqOn_Ioo {F : ℝ → NonemptyCompacts E} {C : NonemptyCompacts E}
    {a b x₀ : ℝ} (hC : ∀ x ∈ Set.Ioo a b, F x = C) (hx₀ : x₀ ∈ Set.Ioo a b) :
    IsMetricallyDiffAt F x₀ :=
  ⟨⟨_, hasRightMetricDerivAt_of_eqOn_Ioo hC hx₀⟩, ⟨_, hasLeftMetricDerivAt_of_eqOn_Ioo hC hx₀⟩⟩

/-- `rightMetricDerivAnchored F x₀ y = {0}` when `F` is constant on `Set.Ioo a b`. -/
theorem rightMetricDerivAnchored_eq_singleton_zero_of_eqOn_Ioo {F : ℝ → NonemptyCompacts E}
    {C : NonemptyCompacts E} {a b x₀ : ℝ} (hC : ∀ x ∈ Set.Ioo a b, F x = C)
    (hx₀ : x₀ ∈ Set.Ioo a b) {y : E} (hy : y ∈ F x₀) : rightMetricDerivAnchored F x₀ y = {0} :=
  (hasRightMetricDerivAt_of_eqOn_Ioo hC hx₀).rightMetricDerivAnchored_eq hy

/-- `leftMetricDerivAnchored F x₀ y = {0}` when `F` is constant on `Set.Ioo a b`. -/
theorem leftMetricDerivAnchored_eq_singleton_zero_of_eqOn_Ioo {F : ℝ → NonemptyCompacts E}
    {C : NonemptyCompacts E} {a b x₀ : ℝ} (hC : ∀ x ∈ Set.Ioo a b, F x = C)
    (hx₀ : x₀ ∈ Set.Ioo a b) {y : E} (hy : y ∈ F x₀) : leftMetricDerivAnchored F x₀ y = {0} :=
  (hasLeftMetricDerivAt_of_eqOn_Ioo hC hx₀).leftMetricDerivAnchored_eq hy

/-- At any interior point `(x₀, y₀)` of `graphOn F s`, a right metric derivative must equal `{0}`.
-/
theorem HasRightMetricDerivAt.eq_singleton_zero_of_mem_interior_graphOn
    {F : ℝ → NonemptyCompacts E} {D : E → NonemptyCompacts E} {s : Set ℝ} {x₀ : ℝ} {y₀ : E}
    (hD : HasRightMetricDerivAt F D x₀) (hint : (x₀, y₀) ∈ interior (graphOn F s)) :
    D y₀ = {0} := by
  have hy₀ : y₀ ∈ F x₀ := (interior_subset hint).2
  have hev : ∀ᶠ x in nhdsWithin x₀ (Set.Ioi x₀), anchoredDividedDiffSet F x₀ x y₀ = {0} :=
    (eventually_anchoredDividedDiffSet_eq_singleton_zero_of_mem_interior_graphOn hint).filter_mono
      (nhdsWithin_mono x₀ fun _ hx ↦ ne_of_gt hx)
  obtain ⟨δ₁, hδ₁, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hev
  refine eq_of_dist_eq_zero (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) dist_nonneg)
  rw [zero_add]
  obtain ⟨δ₂, hδ₂, hpt⟩ := hasRightMetricDerivAt_iff_forall.mp hD ε hε
  set δ := min δ₁ δ₂; have hδ : 0 < δ := lt_min hδ₁ hδ₂
  set x := x₀ + δ / 2 with hx_def; have hxpos : 0 < x - x₀ := by linarith
  have hball : x ∈ Metric.ball x₀ δ₁ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos hxpos]; linarith [min_le_left δ₁ δ₂]
  have hlt := hpt x hxpos (by linarith [min_le_right δ₁ δ₂]) y₀ hy₀
  rw [hsub ⟨hball, sub_pos.mp hxpos⟩] at hlt; exact hlt.le

/-- At any interior point `(x₀, y₀)` of `graphOn F s`, a left metric derivative must equal `{0}`. -/
theorem HasLeftMetricDerivAt.eq_singleton_zero_of_mem_interior_graphOn
    {F : ℝ → NonemptyCompacts E} {D : E → NonemptyCompacts E} {s : Set ℝ} {x₀ : ℝ} {y₀ : E}
    (hD : HasLeftMetricDerivAt F D x₀) (hint : (x₀, y₀) ∈ interior (graphOn F s)) :
    D y₀ = {0} := by
  have hint' : (-x₀, y₀) ∈ interior (graphOn (fun t ↦ F (-t)) ((fun t : ℝ ↦ -t) ⁻¹' s)) := by
    change (-x₀, y₀) ∈ interior ((Prod.map (fun t : ℝ ↦ -t) id) ⁻¹' graphOn F s)
    exact mem_interior_iff_mem_nhds.mpr
      ((continuous_neg.prodMap continuous_id).continuousAt.preimage_mem_nhds
        (by simpa using mem_interior_iff_mem_nhds.mp hint))
  have hzero := (hasLeftMetricDerivAt_iff_hasRightMetricDerivAt_comp_neg.mp
    hD).eq_singleton_zero_of_mem_interior_graphOn hint'
  calc D y₀ = (-1 : ℝ) • ((-1 : ℝ) • D y₀) := by
        rw [← mul_smul_nonemptyCompacts, neg_mul_neg, one_mul, one_smul_nonemptyCompacts]
    _ = {0} := by rw [hzero]; simp

/-- Nonzero `rightMetricDerivAnchored` implies `(x₀, y₀) ∈ frontier (graphOn F (Set.Ioo a b))`. -/
theorem mem_frontier_graphOn_of_rightMetricDerivAnchored_ne_singleton_zero
    {F : ℝ → NonemptyCompacts E} {a b x₀ : ℝ} {y₀ : E} (hx₀ : x₀ ∈ Set.Ioo a b)
    (hy₀ : y₀ ∈ F x₀) (hF : IsRightMetricallyDiffAt F x₀)
    (hne : rightMetricDerivAnchored F x₀ y₀ ≠ {0}) :
    (x₀, y₀) ∈ frontier (graphOn F (Set.Ioo a b)) :=
  ⟨subset_closure ⟨hx₀, hy₀⟩,
    fun hint ↦ hne (hF.hasRightMetricDerivAt.eq_singleton_zero_of_mem_interior_graphOn hint)⟩

/-- Nonzero `leftMetricDerivAnchored` implies `(x₀, y₀) ∈ frontier (graphOn F (Set.Ioo a b))`. -/
theorem mem_frontier_graphOn_of_leftMetricDerivAnchored_ne_singleton_zero
    {F : ℝ → NonemptyCompacts E} {a b x₀ : ℝ} {y₀ : E} (hx₀ : x₀ ∈ Set.Ioo a b)
    (hy₀ : y₀ ∈ F x₀) (hF : IsLeftMetricallyDiffAt F x₀)
    (hne : leftMetricDerivAnchored F x₀ y₀ ≠ {0}) :
    (x₀, y₀) ∈ frontier (graphOn F (Set.Ioo a b)) :=
  ⟨subset_closure ⟨hx₀, hy₀⟩,
    fun hint ↦ hne (hF.hasLeftMetricDerivAt.eq_singleton_zero_of_mem_interior_graphOn hint)⟩

/-- Global graph version of `mem_frontier_graphOn_of_rightMetricDerivAnchored_ne_singleton_zero`. -/
theorem mem_frontier_graphOn_univ_of_rightMetricDerivAnchored_ne_singleton_zero
    {F : ℝ → NonemptyCompacts E} {x₀ : ℝ} {y₀ : E} (hy₀ : y₀ ∈ F x₀)
    (hF : IsRightMetricallyDiffAt F x₀) (hne : rightMetricDerivAnchored F x₀ y₀ ≠ {0}) :
    (x₀, y₀) ∈ frontier (graphOn F Set.univ) :=
  ⟨subset_closure ⟨trivial, hy₀⟩,
    fun hint ↦ hne (hF.hasRightMetricDerivAt.eq_singleton_zero_of_mem_interior_graphOn hint)⟩

/-- Global graph version of `mem_frontier_graphOn_of_leftMetricDerivAnchored_ne_singleton_zero`. -/
theorem mem_frontier_graphOn_univ_of_leftMetricDerivAnchored_ne_singleton_zero
    {F : ℝ → NonemptyCompacts E} {x₀ : ℝ} {y₀ : E} (hy₀ : y₀ ∈ F x₀)
    (hF : IsLeftMetricallyDiffAt F x₀) (hne : leftMetricDerivAnchored F x₀ y₀ ≠ {0}) :
    (x₀, y₀) ∈ frontier (graphOn F Set.univ) :=
  ⟨subset_closure ⟨trivial, hy₀⟩,
    fun hint ↦ hne (hF.hasLeftMetricDerivAt.eq_singleton_zero_of_mem_interior_graphOn hint)⟩

end MetricDerivProperties

/-! ### Linear isometry transport -/

section LinearIsometryTransport

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- Transport of `anchoredDividedDiffSet` across `e : E ≃ₗᵢ[ℝ] E'`. -/
theorem anchoredDividedDiffSet_mapLinearIsometryEquiv (e : E ≃ₗᵢ[ℝ] E')
    (F : ℝ → NonemptyCompacts E) (x₀ x : ℝ) (y₀ : E) :
    anchoredDividedDiffSet (fun t ↦ mapLinearIsometryEquiv e (F t)) x₀ x (e y₀) =
      e '' anchoredDividedDiffSet F x₀ x y₀ := by
  ext w; simp only [mem_anchoredDividedDiffSet_iff, mem_metricPairs_mapLinearIsometryEquiv_iff,
    e.symm_apply_apply, mem_image]
  exact ⟨fun ⟨y', hp, hw⟩ ↦ ⟨(x - x₀)⁻¹ • (e.symm y' - y₀), ⟨e.symm y', hp, rfl⟩,
      by rw [hw, map_smul, map_sub, e.apply_symm_apply]⟩,
    fun ⟨_, ⟨y, hp, rfl⟩, hw⟩ ↦ ⟨e y, by rwa [e.symm_apply_apply], by rw [← hw, map_smul, map_sub]⟩⟩

@[simp]
theorem mapLinearIsometryEquiv_anchoredDividedDiff (e : E ≃ₗᵢ[ℝ] E')
    (F : ℝ → NonemptyCompacts E) (x₀ x : ℝ) (y₀ : E) (hy₀ : y₀ ∈ F x₀) :
    mapLinearIsometryEquiv e (anchoredDividedDiff F x₀ x y₀ hy₀) = anchoredDividedDiff
      (fun t ↦ mapLinearIsometryEquiv e (F t)) x₀ x (e y₀) (by simpa using hy₀) :=
  NonemptyCompacts.ext (anchoredDividedDiffSet_mapLinearIsometryEquiv e F x₀ x y₀).symm

@[simp]
theorem mapLinearIsometryEquiv_dividedDiff (e : E ≃ₗᵢ[ℝ] E')
    (F : ℝ → NonemptyCompacts E) (x₀ x : ℝ) : mapLinearIsometryEquiv e (dividedDiff F x₀ x) =
      dividedDiff (fun t ↦ mapLinearIsometryEquiv e (F t)) x₀ x := by
  rw [dividedDiff_eq_smul_metricDiff, dividedDiff_eq_smul_metricDiff, mapLinearIsometryEquiv_smul,
    mapLinearIsometryEquiv_metricDiff]

/-- Invariance of `HasRightMetricDerivAt` under `e : E ≃ₗᵢ[ℝ] E'`. -/
theorem hasRightMetricDerivAt_mapLinearIsometryEquiv_iff (e : E ≃ₗᵢ[ℝ] E')
    {F : ℝ → NonemptyCompacts E} {D : E → NonemptyCompacts E} {x₀ : ℝ} :
    HasRightMetricDerivAt (fun t ↦ mapLinearIsometryEquiv e (F t))
      (fun y' ↦ mapLinearIsometryEquiv e (D (e.symm y'))) x₀ ↔ HasRightMetricDerivAt F D x₀ := by
  rw [hasRightMetricDerivAt_iff_forall, hasRightMetricDerivAt_iff_forall]
  refine ⟨fun h ε hε ↦ let ⟨δ, hδ, hpt⟩ := h ε hε; ⟨δ, hδ, fun x hxpos hxlt y hy ↦ ?_⟩,
    fun h ε hε ↦ let ⟨δ, hδ, hpt⟩ := h ε hε; ⟨δ, hδ, fun x hxpos hxlt y' hy' ↦ ?_⟩⟩
  · have hlt := hpt x hxpos hxlt (e y) (by simpa using hy)
    rwa [e.symm_apply_apply, coe_mapLinearIsometryEquiv,
      anchoredDividedDiffSet_mapLinearIsometryEquiv, Metric.hausdorffDist_image e.isometry] at hlt
  · rw [mem_mapLinearIsometryEquiv_iff] at hy'
    conv_lhs => rw [← e.apply_symm_apply y', e.symm_apply_apply, coe_mapLinearIsometryEquiv,
      anchoredDividedDiffSet_mapLinearIsometryEquiv, Metric.hausdorffDist_image e.isometry]
    exact hpt x hxpos hxlt (e.symm y') hy'

/-- Invariance of `HasLeftMetricDerivAt` under `e : E ≃ₗᵢ[ℝ] E'`. -/
theorem hasLeftMetricDerivAt_mapLinearIsometryEquiv_iff (e : E ≃ₗᵢ[ℝ] E')
    {F : ℝ → NonemptyCompacts E} {D : E → NonemptyCompacts E} {x₀ : ℝ} :
    HasLeftMetricDerivAt (fun t ↦ mapLinearIsometryEquiv e (F t))
      (fun y' ↦ mapLinearIsometryEquiv e (D (e.symm y'))) x₀ ↔ HasLeftMetricDerivAt F D x₀ := by
  rw [hasLeftMetricDerivAt_iff_hasRightMetricDerivAt_comp_neg,
    hasLeftMetricDerivAt_iff_hasRightMetricDerivAt_comp_neg,
    ← hasRightMetricDerivAt_mapLinearIsometryEquiv_iff e]
  exact ⟨fun h ↦ h.congr_deriv fun _ _ ↦ by simp, fun h ↦ h.congr_deriv fun _ _ ↦ by simp⟩

@[simp]
theorem isRightMetricallyDiffAt_mapLinearIsometryEquiv_iff (e : E ≃ₗᵢ[ℝ] E')
    {F : ℝ → NonemptyCompacts E} {x₀ : ℝ} :
    IsRightMetricallyDiffAt (fun t ↦ mapLinearIsometryEquiv e (F t)) x₀ ↔
      IsRightMetricallyDiffAt F x₀ := by
  refine ⟨fun ⟨D', hD'⟩ ↦ ⟨fun y ↦ mapLinearIsometryEquiv e.symm (D' (e y)),
    (hasRightMetricDerivAt_mapLinearIsometryEquiv_iff e).mp (hD'.congr_deriv fun y' _ ↦ ?_)⟩,
    fun ⟨D, hD⟩ ↦ ⟨_, (hasRightMetricDerivAt_mapLinearIsometryEquiv_iff e).mpr hD⟩⟩
  rw [e.apply_symm_apply]; exact ((mapLinearIsometryEquiv e).apply_symm_apply (D' y')).symm

@[simp]
theorem isLeftMetricallyDiffAt_mapLinearIsometryEquiv_iff (e : E ≃ₗᵢ[ℝ] E')
    {F : ℝ → NonemptyCompacts E} {x₀ : ℝ} :
    IsLeftMetricallyDiffAt (fun t ↦ mapLinearIsometryEquiv e (F t)) x₀ ↔
      IsLeftMetricallyDiffAt F x₀ := by
  rw [isLeftMetricallyDiffAt_iff_isRightMetricallyDiffAt_comp_neg,
    isLeftMetricallyDiffAt_iff_isRightMetricallyDiffAt_comp_neg,
    isRightMetricallyDiffAt_mapLinearIsometryEquiv_iff e]

/-- Invariance of `IsMetricallyDiffAt` under `e : E ≃ₗᵢ[ℝ] E'`. -/
theorem isMetricallyDiffAt_mapLinearIsometryEquiv_iff (e : E ≃ₗᵢ[ℝ] E')
    {F : ℝ → NonemptyCompacts E} {x₀ : ℝ} :
    IsMetricallyDiffAt (fun t ↦ mapLinearIsometryEquiv e (F t)) x₀ ↔
      IsMetricallyDiffAt F x₀ := by simp

/-- Transport of `rightMetricDerivAnchored` across `e : E ≃ₗᵢ[ℝ] E'` at `y ∈ F x₀`. -/
theorem rightMetricDerivAnchored_mapLinearIsometryEquiv (e : E ≃ₗᵢ[ℝ] E')
    (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) {y : E} (hy : y ∈ F x₀) :
    rightMetricDerivAnchored (fun t ↦ mapLinearIsometryEquiv e (F t)) x₀ (e y) =
      mapLinearIsometryEquiv e (rightMetricDerivAnchored F x₀ y) := by
  classical
  by_cases h : IsRightMetricallyDiffAt F x₀
  · have h' := (hasRightMetricDerivAt_mapLinearIsometryEquiv_iff e).mpr h.hasRightMetricDerivAt
    rw [h'.rightMetricDerivAnchored_eq (by simpa using hy), e.symm_apply_apply]
  · have h' := mt (isRightMetricallyDiffAt_mapLinearIsometryEquiv_iff e).mp h
    rw [rightMetricDerivAnchored_def, dite_eq_right h', rightMetricDerivAnchored_def,
      dite_eq_right h, mapLinearIsometryEquiv_singleton, map_zero]

/-- Transport of `leftMetricDerivAnchored` across `e : E ≃ₗᵢ[ℝ] E'` at `y ∈ F x₀`. -/
theorem leftMetricDerivAnchored_mapLinearIsometryEquiv (e : E ≃ₗᵢ[ℝ] E')
    (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) {y : E} (hy : y ∈ F x₀) :
    leftMetricDerivAnchored (fun t ↦ mapLinearIsometryEquiv e (F t)) x₀ (e y) =
      mapLinearIsometryEquiv e (leftMetricDerivAnchored F x₀ y) := by
  rw [leftMetricDerivAnchored_eq_neg_one_smul _ x₀ (by simpa using hy),
    leftMetricDerivAnchored_eq_neg_one_smul F x₀ hy, mapLinearIsometryEquiv_smul,
    rightMetricDerivAnchored_mapLinearIsometryEquiv e (fun s ↦ F (-s)) (-x₀) (by simpa using hy)]

end LinearIsometryTransport

section LinearIsometryTransportComplete

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']

@[simp]
theorem mapLinearIsometryEquiv_rightMetricDeriv (e : E ≃ₗᵢ[ℝ] E')
    (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) : mapLinearIsometryEquiv e (rightMetricDeriv F x₀) =
      rightMetricDeriv (fun t ↦ mapLinearIsometryEquiv e (F t)) x₀ := by
  apply NonemptyCompacts.ext
  rw [coe_mapLinearIsometryEquiv, coe_rightMetricDeriv, coe_rightMetricDeriv,
    rightMetricDerivSet_def, rightMetricDerivSet_def]
  ext w; simp only [mem_image, mem_iUnion₂, SetLike.mem_coe, mem_mapLinearIsometryEquiv_iff]
  refine ⟨?_, fun ⟨y', hy', hw⟩ ↦ ?_⟩
  · rintro ⟨v, ⟨y, hy, hv⟩, rfl⟩; refine ⟨e y, by simpa using hy, ?_⟩
    rw [rightMetricDerivAnchored_mapLinearIsometryEquiv e F x₀ hy]; simpa using hv
  · rw [← e.apply_symm_apply y', rightMetricDerivAnchored_mapLinearIsometryEquiv e F x₀ hy',
      mem_mapLinearIsometryEquiv_iff] at hw
    exact ⟨e.symm w, ⟨e.symm y', hy', hw⟩, e.apply_symm_apply w⟩

@[simp]
theorem mapLinearIsometryEquiv_leftMetricDeriv (e : E ≃ₗᵢ[ℝ] E')
    (F : ℝ → NonemptyCompacts E) (x₀ : ℝ) : mapLinearIsometryEquiv e (leftMetricDeriv F x₀) =
      leftMetricDeriv (fun t ↦ mapLinearIsometryEquiv e (F t)) x₀ := by
  rw [leftMetricDeriv_eq_neg_one_smul, leftMetricDeriv_eq_neg_one_smul,
    mapLinearIsometryEquiv_smul, mapLinearIsometryEquiv_rightMetricDeriv]

end LinearIsometryTransportComplete

end Papers.arxiv_2403_02858.SetValuedMap
