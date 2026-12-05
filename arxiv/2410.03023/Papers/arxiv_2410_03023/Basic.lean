module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilgam Latypov, Yuriy Dorn,
   "$\gamma$-Competitiveness: An Approach to Multi-Objective Optimization with High Computation
   Costs in Lipschitz Functions", arXiv:2410.03023, https://arxiv.org/abs/2410.03023v1, DOI:
   https://doi.org/10.1007/s43069-024-00411-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Basic
public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.Order.Compact

import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $\gamma$-Competitiveness, SWCM Scalarization, and Problem $(T_2)$

This module formalizes Sections 1, 2, 2.1, and 3.1 (up to problem $(T_2)$) of Latypov and Dorn
(arXiv:2410.03023v1), using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Strictly and relatively $\gamma$-competitive solutions**: `IsStrictlyGammaCompetitive` and
  `IsRelativelyGammaCompetitive`, nonnegativity of $\gamma$ for positive criteria, bridges via
  universal lower bounds and `sInf`, and equivalence when reference points minimize the criteria.
- **Scalarization With Competitiveness Method (`SWCM`)**: `SwcmFeasible`, `IsSwcmOptimal`, the
  equivalence with relative $\gamma$-competitiveness, the reduction to Gembicki–Haimes goal
  attainment (`GoalAttainmentFeasible`, `IsGoalAttainmentOptimal`), connections to
  `Multiobjective.IsWeaklyEfficient`, `Multiobjective.IsEfficient`, and
  `Multiobjective.chebyshevObj`, and compactness-based existence (`exists_isSwcmOptimal`).
- **Lipschitz approximation problem $(T_2)$**: `T2Feasible`, `IsT2Optimal`, the bridge between
  `LipschitzOnWith` and norm-Lipschitz bounds, feasibility of $(T_2)$ solutions for `(SWCM)`,
  comparison of optimal $\gamma$-values, and existence (`exists_isT2Optimal`).

## Main declarations

- `Papers.arxiv_2410_03023.IsStrictlyGammaCompetitive`,
  `Papers.arxiv_2410_03023.IsRelativelyGammaCompetitive`,
  `Papers.arxiv_2410_03023.isStrictlyGammaCompetitive_nonneg`,
  `isStrictlyGammaCompetitive_iff_isRelativelyGammaCompetitive_of_isMinOn`.
- `Papers.arxiv_2410_03023.SwcmFeasible`, `Papers.arxiv_2410_03023.IsSwcmOptimal`,
  `Papers.arxiv_2410_03023.GoalAttainmentFeasible`, `Papers.arxiv_2410_03023.swcmObj`,
  `Papers.arxiv_2410_03023.IsSwcmOptimal.isWeaklyEfficient`,
  `Papers.arxiv_2410_03023.IsSwcmOptimal.isEfficient_of_unique`,
  `Papers.arxiv_2410_03023.exists_isSwcmOptimal`.
- `Papers.arxiv_2410_03023.T2Feasible`, `Papers.arxiv_2410_03023.IsT2Optimal`,
  `Papers.arxiv_2410_03023.t2Obj`, `Papers.arxiv_2410_03023.t2Feasible_implies_swcmFeasible`,
  `Papers.arxiv_2410_03023.exists_isT2Optimal`.
-/

public section

namespace Papers.arxiv_2410_03023

/-! ### Strictly and relatively $\gamma$-competitive solutions (Definitions 1 & 2) -/

section GammaCompetitiveness

variable {U ι : Type*}

/-- A point `x ∈ K` is a strictly `γ`-competitive solution for criteria `f : ι → U → ℝ` on `K`
if every coordinate `f i` attains a minimum on `K` and `f i x ≤ (1 + γ) * f i yStar` at that
minimum. -/
def IsStrictlyGammaCompetitive (K : Set U) (f : ι → U → ℝ) (γ : ℝ) (x : U) : Prop :=
  x ∈ K ∧ ∀ i : ι, ∃ yStar ∈ K, IsMinOn (f i) K yStar ∧ f i x ≤ (1 + γ) * f i yStar

/-- Definitional equality for `IsStrictlyGammaCompetitive`. -/
theorem isStrictlyGammaCompetitive_def (K : Set U) (f : ι → U → ℝ) (γ : ℝ) (x : U) :
    IsStrictlyGammaCompetitive K f γ x =
      (x ∈ K ∧ ∀ i : ι, ∃ yStar ∈ K, IsMinOn (f i) K yStar ∧ f i x ≤ (1 + γ) * f i yStar) :=
  (rfl)

/-- Logical characterization of `IsStrictlyGammaCompetitive`. -/
@[simp, grind =]
theorem isStrictlyGammaCompetitive_iff {K : Set U} {f : ι → U → ℝ} {γ : ℝ} {x : U} :
    IsStrictlyGammaCompetitive K f γ x ↔
      x ∈ K ∧ ∀ i : ι, ∃ yStar ∈ K, IsMinOn (f i) K yStar ∧ f i x ≤ (1 + γ) * f i yStar :=
  Iff.rfl

/-- Feasibility projection for `IsStrictlyGammaCompetitive`. -/
theorem IsStrictlyGammaCompetitive.mem {K : Set U} {f : ι → U → ℝ} {γ : ℝ} {x : U}
    (h : IsStrictlyGammaCompetitive K f γ x) : x ∈ K :=
  h.1

/-- If `x` is strictly `γ`-competitive on `K` with `0 ≤ 1 + γ`, then `f i x ≤ (1 + γ) * f i y`
holds for every feasible point `y ∈ K`. -/
theorem IsStrictlyGammaCompetitive.le_mul_of_mem {K : Set U} {f : ι → U → ℝ} {γ : ℝ} {x : U}
    (h : IsStrictlyGammaCompetitive K f γ x) (hγ : 0 ≤ 1 + γ) {i : ι} {y : U} (hy : y ∈ K) :
    f i x ≤ (1 + γ) * f i y := by
  obtain ⟨yStar, _, hmin, hle⟩ := h.2 i
  exact hle.trans (mul_le_mul_of_nonneg_left (hmin hy) hγ)

/-- Universal feasible comparison implies strict `γ`-competitiveness whenever each criterion
attains a minimum on `K`. -/
theorem isStrictlyGammaCompetitive_of_forall_le {K : Set U} {f : ι → U → ℝ} {γ : ℝ} {x : U}
    (hx : x ∈ K) (hmin : ∀ i : ι, ∃ yStar ∈ K, IsMinOn (f i) K yStar)
    (hle : ∀ i : ι, ∀ y ∈ K, f i x ≤ (1 + γ) * f i y) :
    IsStrictlyGammaCompetitive K f γ x := by
  refine ⟨hx, fun i ↦ ?_⟩
  obtain ⟨yStar, hyStar, hymin⟩ := hmin i
  exact ⟨yStar, hyStar, hymin, hle i yStar hyStar⟩

/-- Universal comparison equivalence for `IsStrictlyGammaCompetitive` when `0 ≤ 1 + γ` and every
criterion attains its minimum on `K`. -/
theorem isStrictlyGammaCompetitive_iff_forall_le {K : Set U} {f : ι → U → ℝ} {γ : ℝ} {x : U}
    (hγ : 0 ≤ 1 + γ) (hmin : ∀ i : ι, ∃ yStar ∈ K, IsMinOn (f i) K yStar) :
    IsStrictlyGammaCompetitive K f γ x ↔
      x ∈ K ∧ ∀ i : ι, ∀ y ∈ K, f i x ≤ (1 + γ) * f i y :=
  ⟨fun h ↦ ⟨h.mem, fun _ _ hy ↦ h.le_mul_of_mem hγ hy⟩,
    fun ⟨hx, hle⟩ ↦ isStrictlyGammaCompetitive_of_forall_le hx hmin hle⟩

/-- Characterization of `IsStrictlyGammaCompetitive` in terms of `sInf (f i '' K)` when each
criterion attains its minimum on `K`. -/
theorem isStrictlyGammaCompetitive_iff_sInf {K : Set U} {f : ι → U → ℝ} {γ : ℝ} {x : U}
    (hmin : ∀ i : ι, ∃ yStar ∈ K, IsMinOn (f i) K yStar) :
    IsStrictlyGammaCompetitive K f γ x ↔
      x ∈ K ∧ ∀ i : ι, f i x ≤ (1 + γ) * sInf (f i '' K) := by
  refine ⟨fun h ↦ ⟨h.mem, fun i ↦ ?_⟩, fun ⟨hx, hle⟩ ↦ ⟨hx, fun i ↦ ?_⟩⟩
  · obtain ⟨yStar, hyStar, hymin, hxy⟩ := h.2 i
    have hleast : IsLeast (f i '' K) (f i yStar) :=
      ⟨⟨yStar, hyStar, rfl⟩, fun z ⟨y, hy, hyz⟩ ↦ hyz ▸ hymin hy⟩
    rwa [hleast.csInf_eq]
  · obtain ⟨yStar, hyStar, hymin⟩ := hmin i
    have hleast : IsLeast (f i '' K) (f i yStar) :=
      ⟨⟨yStar, hyStar, rfl⟩, fun z ⟨y, hy, hyz⟩ ↦ hyz ▸ hymin hy⟩
    refine ⟨yStar, hyStar, hymin, ?_⟩
    simpa [hleast.csInf_eq] using hle i

/-- Characterization of `IsStrictlyGammaCompetitive` in terms of `sInf (f i '' K)` for continuous
criteria on a compact set `K`. -/
theorem isStrictlyGammaCompetitive_iff_sInf_of_isCompact [TopologicalSpace U] {K : Set U}
    (hK : IsCompact K) {f : ι → U → ℝ} (hf : ∀ i : ι, ContinuousOn (f i) K) {γ : ℝ} {x : U} :
    IsStrictlyGammaCompetitive K f γ x ↔
      x ∈ K ∧ ∀ i : ι, f i x ≤ (1 + γ) * sInf (f i '' K) := by
  by_cases hx : x ∈ K
  · have hmin : ∀ i : ι, ∃ yStar ∈ K, IsMinOn (f i) K yStar :=
      fun i ↦ hK.exists_isMinOn ⟨x, hx⟩ (hf i)
    exact isStrictlyGammaCompetitive_iff_sInf hmin
  · simp [isStrictlyGammaCompetitive_iff, hx]

/-- Any strictly `γ`-competitive solution for positive criteria over a nonempty index type
satisfies `0 ≤ γ`. -/
theorem isStrictlyGammaCompetitive_nonneg [Nonempty ι] {K : Set U} {f : ι → U → ℝ} {γ : ℝ}
    {x : U} (hpos : ∀ i : ι, ∀ y ∈ K, 0 < f i y) (h : IsStrictlyGammaCompetitive K f γ x) :
    0 ≤ γ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨yStar, hyStar, hymin, hle⟩ := h.2 i₀
  have h1 : f i₀ yStar ≤ (1 + γ) * f i₀ yStar := (hymin h.mem).trans hle
  have hposy : 0 < f i₀ yStar := hpos i₀ yStar hyStar
  nlinarith

/-- Monotonicity of strict `γ`-competitiveness in `γ` when criteria are nonnegative on `K`. -/
theorem IsStrictlyGammaCompetitive.mono {K : Set U} {f : ι → U → ℝ} {γ₁ γ₂ : ℝ} {x : U}
    (hnn : ∀ i : ι, ∀ y ∈ K, 0 ≤ f i y) (hγ : γ₁ ≤ γ₂)
    (h : IsStrictlyGammaCompetitive K f γ₁ x) :
    IsStrictlyGammaCompetitive K f γ₂ x := by
  refine ⟨h.mem, fun i ↦ ?_⟩
  obtain ⟨yStar, hyStar, hymin, hle⟩ := h.2 i
  refine ⟨yStar, hyStar, hymin, hle.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (hnn i yStar hyStar)

/-- A point `x ∈ K` is a relatively `γ`-competitive solution for criteria `f : ι → U → ℝ` at
reference points `xref : ι → U` if `f i x ≤ (1 + γ) * f i (xref i)` for every `i`. -/
def IsRelativelyGammaCompetitive (K : Set U) (f : ι → U → ℝ) (xref : ι → U) (γ : ℝ)
    (x : U) : Prop :=
  x ∈ K ∧ ∀ i : ι, f i x ≤ (1 + γ) * f i (xref i)

/-- Definitional equality for `IsRelativelyGammaCompetitive`. -/
theorem isRelativelyGammaCompetitive_def (K : Set U) (f : ι → U → ℝ) (xref : ι → U) (γ : ℝ)
    (x : U) :
    IsRelativelyGammaCompetitive K f xref γ x =
      (x ∈ K ∧ ∀ i : ι, f i x ≤ (1 + γ) * f i (xref i)) :=
  (rfl)

/-- Logical characterization of `IsRelativelyGammaCompetitive`. -/
@[simp, grind =]
theorem isRelativelyGammaCompetitive_iff {K : Set U} {f : ι → U → ℝ} {xref : ι → U} {γ : ℝ}
    {x : U} :
    IsRelativelyGammaCompetitive K f xref γ x ↔
      x ∈ K ∧ ∀ i : ι, f i x ≤ (1 + γ) * f i (xref i) :=
  Iff.rfl

/-- Feasibility projection for `IsRelativelyGammaCompetitive`. -/
theorem IsRelativelyGammaCompetitive.mem {K : Set U} {f : ι → U → ℝ} {xref : ι → U} {γ : ℝ}
    {x : U} (h : IsRelativelyGammaCompetitive K f xref γ x) : x ∈ K :=
  h.1

/-- Coordinate bound projection for `IsRelativelyGammaCompetitive`. -/
theorem IsRelativelyGammaCompetitive.le_mul {K : Set U} {f : ι → U → ℝ} {xref : ι → U} {γ : ℝ}
    {x : U} (h : IsRelativelyGammaCompetitive K f xref γ x) (i : ι) :
    f i x ≤ (1 + γ) * f i (xref i) :=
  h.2 i

/-- Monotonicity of relative `γ`-competitiveness in `γ` when reference values are nonnegative. -/
theorem IsRelativelyGammaCompetitive.mono {K : Set U} {f : ι → U → ℝ} {xref : ι → U}
    {γ₁ γ₂ : ℝ} {x : U} (hnn : ∀ i : ι, 0 ≤ f i (xref i)) (hγ : γ₁ ≤ γ₂)
    (h : IsRelativelyGammaCompetitive K f xref γ₁ x) :
    IsRelativelyGammaCompetitive K f xref γ₂ x :=
  ⟨h.mem, fun i ↦ (h.le_mul i).trans (mul_le_mul_of_nonneg_right (by linarith) (hnn i))⟩

/-- Every feasible point `x ∈ K` is relatively `γ`-competitive against itself for `0 ≤ γ` when
all criteria are nonnegative at `x`. -/
theorem isRelativelyGammaCompetitive_self {K : Set U} {f : ι → U → ℝ} {γ : ℝ} {x : U}
    (hx : x ∈ K) (hγ : 0 ≤ γ) (hnn : ∀ i : ι, 0 ≤ f i x) :
    IsRelativelyGammaCompetitive K f (fun _ ↦ x) γ x :=
  ⟨hx, fun i ↦ le_mul_of_one_le_left (hnn i) (by linarith)⟩

/-- When each reference point `xref i` minimizes `f i` on `K`, strict and relative
`γ`-competitiveness coincide. -/
theorem isStrictlyGammaCompetitive_iff_isRelativelyGammaCompetitive_of_isMinOn {K : Set U}
    {f : ι → U → ℝ} {xref : ι → U} {γ : ℝ} {x : U}
    (hmin : ∀ i : ι, xref i ∈ K ∧ IsMinOn (f i) K (xref i)) :
    IsStrictlyGammaCompetitive K f γ x ↔ IsRelativelyGammaCompetitive K f xref γ x := by
  refine ⟨fun h ↦ ⟨h.mem, fun i ↦ ?_⟩, fun h ↦ ⟨h.mem, fun i ↦ ?_⟩⟩
  · obtain ⟨yStar, hyStar, hymin, hle⟩ := h.2 i
    have heq : f i yStar = f i (xref i) :=
      le_antisymm (hymin (hmin i).1) ((hmin i).2 hyStar)
    rwa [← heq]
  · exact ⟨xref i, (hmin i).1, (hmin i).2, h.le_mul i⟩

/-- Any strictly `γ`-competitive solution with `-1 ≤ γ` is relatively `γ`-competitive at any
feasible family of reference points `xref`. -/
theorem IsStrictlyGammaCompetitive.isRelativelyGammaCompetitive {K : Set U} {f : ι → U → ℝ}
    {xref : ι → U} {γ : ℝ} {x : U} (h : IsStrictlyGammaCompetitive K f γ x) (hγ : -1 ≤ γ)
    (href : ∀ i : ι, xref i ∈ K) :
    IsRelativelyGammaCompetitive K f xref γ x :=
  ⟨h.mem, fun i ↦ h.le_mul_of_mem (by linarith) (href i)⟩

end GammaCompetitiveness

/-! ### Problem `(SWCM)` and Gembicki–Haimes goal attainment (Section 2 & 2.1) -/

section Swcm

variable {U ι : Type*}

/-- Feasibility for the Scalarization With Competitiveness Method `(SWCM)` with benchmark vector
`v : ι → ℝ`. -/
def SwcmFeasible (K : Set U) (f : ι → U → ℝ) (v : ι → ℝ) (γ : ℝ) (x : U) : Prop :=
  x ∈ K ∧ 0 ≤ γ ∧ ∀ i : ι, f i x ≤ (1 + γ) * v i

/-- Definitional equality for `SwcmFeasible`. -/
theorem swcmFeasible_def (K : Set U) (f : ι → U → ℝ) (v : ι → ℝ) (γ : ℝ) (x : U) :
    SwcmFeasible K f v γ x = (x ∈ K ∧ 0 ≤ γ ∧ ∀ i : ι, f i x ≤ (1 + γ) * v i) :=
  (rfl)

/-- Logical characterization of `SwcmFeasible`. -/
@[simp, grind =]
theorem swcmFeasible_iff {K : Set U} {f : ι → U → ℝ} {v : ι → ℝ} {γ : ℝ} {x : U} :
    SwcmFeasible K f v γ x ↔ x ∈ K ∧ 0 ≤ γ ∧ ∀ i : ι, f i x ≤ (1 + γ) * v i :=
  Iff.rfl

/-- Spatial feasibility projection for `SwcmFeasible`. -/
theorem SwcmFeasible.mem {K : Set U} {f : ι → U → ℝ} {v : ι → ℝ} {γ : ℝ} {x : U}
    (h : SwcmFeasible K f v γ x) : x ∈ K :=
  h.1

/-- Nonnegativity projection for `SwcmFeasible`. -/
theorem SwcmFeasible.nonneg {K : Set U} {f : ι → U → ℝ} {v : ι → ℝ} {γ : ℝ} {x : U}
    (h : SwcmFeasible K f v γ x) : 0 ≤ γ :=
  h.2.1

/-- Coordinate constraint projection for `SwcmFeasible`. -/
theorem SwcmFeasible.le_mul {K : Set U} {f : ι → U → ℝ} {v : ι → ℝ} {γ : ℝ} {x : U}
    (h : SwcmFeasible K f v γ x) (i : ι) : f i x ≤ (1 + γ) * v i :=
  h.2.2 i

/-- Monotonicity of `(SWCM)` feasibility in `γ` when benchmarks `v` are nonnegative. -/
theorem SwcmFeasible.mono_gamma {K : Set U} {f : ι → U → ℝ} {v : ι → ℝ} {γ₁ γ₂ : ℝ} {x : U}
    (hnn : ∀ i : ι, 0 ≤ v i) (hγ : γ₁ ≤ γ₂) (h : SwcmFeasible K f v γ₁ x) :
    SwcmFeasible K f v γ₂ x :=
  ⟨h.mem, h.nonneg.trans hγ,
    fun i ↦ (h.le_mul i).trans (mul_le_mul_of_nonneg_right (by linarith) (hnn i))⟩

/-- Optimality of `(γStar, xStar)` for `(SWCM)`. -/
def IsSwcmOptimal (K : Set U) (f : ι → U → ℝ) (v : ι → ℝ) (γStar : ℝ) (xStar : U) : Prop :=
  SwcmFeasible K f v γStar xStar ∧ ∀ x γ, SwcmFeasible K f v γ x → γStar ≤ γ

/-- Definitional equality for `IsSwcmOptimal`. -/
theorem isSwcmOptimal_def (K : Set U) (f : ι → U → ℝ) (v : ι → ℝ) (γStar : ℝ) (xStar : U) :
    IsSwcmOptimal K f v γStar xStar =
      (SwcmFeasible K f v γStar xStar ∧ ∀ x γ, SwcmFeasible K f v γ x → γStar ≤ γ) :=
  (rfl)

/-- Logical characterization of `IsSwcmOptimal`. -/
@[simp, grind =]
theorem isSwcmOptimal_iff {K : Set U} {f : ι → U → ℝ} {v : ι → ℝ} {γStar : ℝ} {xStar : U} :
    IsSwcmOptimal K f v γStar xStar ↔
      SwcmFeasible K f v γStar xStar ∧ ∀ x γ, SwcmFeasible K f v γ x → γStar ≤ γ :=
  Iff.rfl

/-- Feasibility projection for `IsSwcmOptimal`. -/
theorem IsSwcmOptimal.feasible {K : Set U} {f : ι → U → ℝ} {v : ι → ℝ} {γStar : ℝ} {xStar : U}
    (h : IsSwcmOptimal K f v γStar xStar) : SwcmFeasible K f v γStar xStar :=
  h.1

/-- Spatial feasibility projection for `IsSwcmOptimal`. -/
theorem IsSwcmOptimal.mem {K : Set U} {f : ι → U → ℝ} {v : ι → ℝ} {γStar : ℝ} {xStar : U}
    (h : IsSwcmOptimal K f v γStar xStar) : xStar ∈ K :=
  h.1.mem

/-- Nonnegativity projection for `IsSwcmOptimal`. -/
theorem IsSwcmOptimal.nonneg {K : Set U} {f : ι → U → ℝ} {v : ι → ℝ} {γStar : ℝ} {xStar : U}
    (h : IsSwcmOptimal K f v γStar xStar) : 0 ≤ γStar :=
  h.1.nonneg

/-- Minimality projection for `IsSwcmOptimal`. -/
theorem IsSwcmOptimal.le_gamma {K : Set U} {f : ι → U → ℝ} {v : ι → ℝ} {γStar : ℝ} {xStar : U}
    (h : IsSwcmOptimal K f v γStar xStar) {x : U} {γ : ℝ} (hx : SwcmFeasible K f v γ x) :
    γStar ≤ γ :=
  h.2 x γ hx

/-- Uniqueness of the optimal value `γStar` in `IsSwcmOptimal`. -/
theorem IsSwcmOptimal.gamma_unique {K : Set U} {f : ι → U → ℝ} {v : ι → ℝ} {γ₁ γ₂ : ℝ}
    {x₁ x₂ : U} (h₁ : IsSwcmOptimal K f v γ₁ x₁) (h₂ : IsSwcmOptimal K f v γ₂ x₂) :
    γ₁ = γ₂ :=
  le_antisymm (h₁.le_gamma h₂.feasible) (h₂.le_gamma h₁.feasible)

/-- When `v i = f i (xref i)`, `(SWCM)` feasibility coincides with nonnegativity of `γ` and
relative `γ`-competitiveness at `xref`. -/
theorem swcmFeasible_iff_isRelativelyGammaCompetitive {K : Set U} {f : ι → U → ℝ}
    {xref : ι → U} {v : ι → ℝ} (hv : ∀ i : ι, v i = f i (xref i)) {γ : ℝ} {x : U} :
    SwcmFeasible K f v γ x ↔ 0 ≤ γ ∧ IsRelativelyGammaCompetitive K f xref γ x := by
  simp only [swcmFeasible_iff, isRelativelyGammaCompetitive_iff, hv]
  tauto

/-- Every optimal `(SWCM)` solution with `v i = f i (xref i)` is relatively `γStar`-competitive
at `xref`. -/
theorem IsSwcmOptimal.isRelativelyGammaCompetitive {K : Set U} {f : ι → U → ℝ} {xref : ι → U}
    {v : ι → ℝ} (hv : ∀ i : ι, v i = f i (xref i)) {γStar : ℝ} {xStar : U}
    (h : IsSwcmOptimal K f v γStar xStar) :
    IsRelativelyGammaCompetitive K f xref γStar xStar :=
  ((swcmFeasible_iff_isRelativelyGammaCompetitive hv).mp h.feasible).2

/-- Any `(SWCM)`-optimal point whose feasible objective vector at level `γStar` is unique is
Pareto efficient. -/
theorem IsSwcmOptimal.isEfficient_of_obj_eq {K : Set U} {f : ι → U → ℝ} {v : ι → ℝ} {γStar : ℝ}
    {xStar : U} (hopt : IsSwcmOptimal K f v γStar xStar)
    (huniq : ∀ x ∈ K, SwcmFeasible K f v γStar x →
      (fun i ↦ f i x) = (fun i ↦ f i xStar)) :
    Multiobjective.IsEfficient K (fun x i ↦ f i x) xStar := by
  refine Multiobjective.isEfficient_iff.mpr ⟨hopt.mem, fun u hu hlt ↦ ?_⟩
  have hfeas : SwcmFeasible K f v γStar u :=
    ⟨hu, hopt.nonneg, fun i ↦ (hlt.le i).trans (hopt.feasible.le_mul i)⟩
  exact lt_irrefl (fun i ↦ f i xStar) (huniq u hu hfeas ▸ hlt)

/-- Any `(SWCM)`-optimal point that is the unique `K`-feasible point at level `γStar` is Pareto
efficient. -/
theorem IsSwcmOptimal.isEfficient_of_unique {K : Set U} {f : ι → U → ℝ} {v : ι → ℝ}
    {γStar : ℝ} {xStar : U} (hopt : IsSwcmOptimal K f v γStar xStar)
    (huniq : ∀ x ∈ K, SwcmFeasible K f v γStar x → x = xStar) :
    Multiobjective.IsEfficient K (fun x i ↦ f i x) xStar :=
  hopt.isEfficient_of_obj_eq fun x hx hfeas ↦ by rw [huniq x hx hfeas]

/-- Feasibility for the Gembicki–Haimes goal-attainment problem with weights `w` and targets
`fStar`. -/
def GoalAttainmentFeasible (K : Set U) (f : ι → U → ℝ) (w fStar : ι → ℝ) (γ : ℝ)
    (x : U) : Prop :=
  x ∈ K ∧ ∀ i : ι, f i x - w i * γ ≤ fStar i

/-- Definitional equality for `GoalAttainmentFeasible`. -/
theorem goalAttainmentFeasible_def (K : Set U) (f : ι → U → ℝ) (w fStar : ι → ℝ) (γ : ℝ)
    (x : U) :
    GoalAttainmentFeasible K f w fStar γ x = (x ∈ K ∧ ∀ i : ι, f i x - w i * γ ≤ fStar i) :=
  (rfl)

/-- Logical characterization of `GoalAttainmentFeasible`. -/
@[simp, grind =]
theorem goalAttainmentFeasible_iff {K : Set U} {f : ι → U → ℝ} {w fStar : ι → ℝ} {γ : ℝ}
    {x : U} :
    GoalAttainmentFeasible K f w fStar γ x ↔ x ∈ K ∧ ∀ i : ι, f i x - w i * γ ≤ fStar i :=
  Iff.rfl

/-- Optimality for the Gembicki–Haimes goal-attainment problem. -/
def IsGoalAttainmentOptimal (K : Set U) (f : ι → U → ℝ) (w fStar : ι → ℝ) (γStar : ℝ)
    (xStar : U) : Prop :=
  GoalAttainmentFeasible K f w fStar γStar xStar ∧
    ∀ x γ, GoalAttainmentFeasible K f w fStar γ x → γStar ≤ γ

/-- Definitional equality for `IsGoalAttainmentOptimal`. -/
theorem isGoalAttainmentOptimal_def (K : Set U) (f : ι → U → ℝ) (w fStar : ι → ℝ) (γStar : ℝ)
    (xStar : U) :
    IsGoalAttainmentOptimal K f w fStar γStar xStar =
      (GoalAttainmentFeasible K f w fStar γStar xStar ∧
        ∀ x γ, GoalAttainmentFeasible K f w fStar γ x → γStar ≤ γ) :=
  (rfl)

/-- Logical characterization of `IsGoalAttainmentOptimal`. -/
@[simp, grind =]
theorem isGoalAttainmentOptimal_iff {K : Set U} {f : ι → U → ℝ} {w fStar : ι → ℝ} {γStar : ℝ}
    {xStar : U} :
    IsGoalAttainmentOptimal K f w fStar γStar xStar ↔
      GoalAttainmentFeasible K f w fStar γStar xStar ∧
        ∀ x γ, GoalAttainmentFeasible K f w fStar γ x → γStar ≤ γ :=
  Iff.rfl

/-- Gembicki–Haimes reduction: `(SWCM)` feasibility is equivalent to `0 ≤ γ` together with goal
attainment feasibility for `w = fStar = v`. -/
theorem swcmFeasible_iff_goalAttainmentFeasible {K : Set U} {f : ι → U → ℝ} {v : ι → ℝ}
    {γ : ℝ} {x : U} :
    SwcmFeasible K f v γ x ↔ 0 ≤ γ ∧ GoalAttainmentFeasible K f v v γ x := by
  simp only [swcmFeasible_iff, goalAttainmentFeasible_iff]
  constructor
  · rintro ⟨hx, hγ, hle⟩
    refine ⟨hγ, hx, fun i ↦ ?_⟩
    have := hle i
    linarith
  · rintro ⟨hγ, hx, hle⟩
    refine ⟨hx, hγ, fun i ↦ ?_⟩
    have := hle i
    linarith

/-- Any goal-attainment optimum for `w = fStar = v` with nonnegative optimal value `0 ≤ γStar` is
an `(SWCM)` optimum. -/
theorem isSwcmOptimal_of_isGoalAttainmentOptimal {K : Set U} {f : ι → U → ℝ} {v : ι → ℝ}
    {γStar : ℝ} {xStar : U} (h : IsGoalAttainmentOptimal K f v v γStar xStar)
    (hγ : 0 ≤ γStar) :
    IsSwcmOptimal K f v γStar xStar := by
  refine ⟨swcmFeasible_iff_goalAttainmentFeasible.mpr ⟨hγ, h.1⟩, fun x γ hx ↦ ?_⟩
  exact h.2 x γ (swcmFeasible_iff_goalAttainmentFeasible.mp hx).2

/-- When `v` is nonnegative and the `(SWCM)` optimum satisfies `0 < γStar`, `(SWCM)` optimality
coincides with Gembicki–Haimes goal-attainment optimality for `w = fStar = v`. -/
theorem isSwcmOptimal_iff_isGoalAttainmentOptimal_of_pos {K : Set U} {f : ι → U → ℝ}
    {v : ι → ℝ} (hv : ∀ i : ι, 0 ≤ v i) {γStar : ℝ} (hγ : 0 < γStar) {xStar : U} :
    IsSwcmOptimal K f v γStar xStar ↔ IsGoalAttainmentOptimal K f v v γStar xStar := by
  refine ⟨fun h ↦ ⟨(swcmFeasible_iff_goalAttainmentFeasible.mp h.feasible).2, fun x γ hx ↦ ?_⟩,
    fun h ↦ isSwcmOptimal_of_isGoalAttainmentOptimal h hγ.le⟩
  by_cases hγ0 : 0 ≤ γ
  · exact h.le_gamma (swcmFeasible_iff_goalAttainmentFeasible.mpr ⟨hγ0, hx⟩)
  · have hx0 : SwcmFeasible K f v 0 x := by
      refine ⟨hx.1, le_rfl, fun i ↦ ?_⟩
      have h1 : f i x ≤ (1 + γ) * v i := by linarith [hx.2 i]
      exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (hv i))
    have hcontra : γStar ≤ 0 := h.le_gamma hx0
    linarith

section SwcmObj

variable [Fintype ι] [Nonempty ι]

/-- Single-objective scalarization `max 0 (sup_i (f i x - v i) / v i)` whose constrained
minimization on `K` is equivalent to `(SWCM)` when `∀ i, 0 < v i`. -/
noncomputable def swcmObj (f : ι → U → ℝ) (v : ι → ℝ) (x : U) : ℝ :=
  max 0 (Finset.univ.sup' Finset.univ_nonempty fun i ↦ (f i x - v i) / v i)

/-- Definitional equality for `swcmObj`. -/
theorem swcmObj_def (f : ι → U → ℝ) (v : ι → ℝ) (x : U) :
    swcmObj f v x =
      max 0 (Finset.univ.sup' Finset.univ_nonempty fun i ↦ (f i x - v i) / v i) :=
  (rfl)

/-- Evaluation rule for `swcmObj`. -/
@[simp, grind =]
theorem swcmObj_apply (f : ι → U → ℝ) (v : ι → ℝ) (x : U) :
    swcmObj f v x =
      max 0 (Finset.univ.sup' Finset.univ_nonempty fun i ↦ (f i x - v i) / v i) :=
  (rfl)

/-- Nonnegativity of `swcmObj`. -/
theorem zero_le_swcmObj (f : ι → U → ℝ) (v : ι → ℝ) (x : U) : 0 ≤ swcmObj f v x :=
  le_max_left _ _

/-- Coordinate lower bound for `swcmObj`. -/
theorem le_swcmObj (f : ι → U → ℝ) (v : ι → ℝ) (x : U) (i : ι) :
    (f i x - v i) / v i ≤ swcmObj f v x :=
  (Finset.le_sup' (fun j ↦ (f j x - v j) / v j) (Finset.mem_univ i)).trans (le_max_right _ _)

/-- Upper-bound characterization for `swcmObj`. -/
theorem swcmObj_le_iff {f : ι → U → ℝ} {v : ι → ℝ} {x : U} {c : ℝ} :
    swcmObj f v x ≤ c ↔ 0 ≤ c ∧ ∀ i : ι, (f i x - v i) / v i ≤ c := by
  simp only [swcmObj_apply, max_le_iff, Finset.sup'_le_iff, Finset.mem_univ, forall_const]

/-- When `∀ i, 0 < v i`, `(SWCM)` feasibility at `(γ, x)` is equivalent to `x ∈ K` and
`swcmObj f v x ≤ γ`. -/
theorem swcmFeasible_iff_swcmObj_le {K : Set U} {f : ι → U → ℝ} {v : ι → ℝ}
    (hv : ∀ i : ι, 0 < v i) {γ : ℝ} {x : U} :
    SwcmFeasible K f v γ x ↔ x ∈ K ∧ swcmObj f v x ≤ γ := by
  simp only [swcmFeasible_iff, swcmObj_le_iff]
  constructor
  · rintro ⟨hx, hγ, hle⟩
    refine ⟨hx, hγ, fun i ↦ (div_le_iff₀ (hv i)).mpr ?_⟩
    linarith [hle i]
  · rintro ⟨hx, hγ, hle⟩
    refine ⟨hx, hγ, fun i ↦ ?_⟩
    have := (div_le_iff₀ (hv i)).mp (hle i)
    linarith

/-- When `∀ i, 0 < v i`, `(SWCM)` optimality of `(γStar, xStar)` is equivalent to `xStar`
minimizing `swcmObj f v` on `K` with `γStar = swcmObj f v xStar`. -/
theorem isSwcmOptimal_iff_isMinOn_swcmObj {K : Set U} {f : ι → U → ℝ} {v : ι → ℝ}
    (hv : ∀ i : ι, 0 < v i) {γStar : ℝ} {xStar : U} :
    IsSwcmOptimal K f v γStar xStar ↔
      xStar ∈ K ∧ IsMinOn (swcmObj f v) K xStar ∧ γStar = swcmObj f v xStar := by
  constructor
  · intro h
    have hxStar : xStar ∈ K := h.mem
    have hle1 : swcmObj f v xStar ≤ γStar :=
      ((swcmFeasible_iff_swcmObj_le hv).mp h.feasible).2
    have hfeasSelf : SwcmFeasible K f v (swcmObj f v xStar) xStar :=
      (swcmFeasible_iff_swcmObj_le hv).mpr ⟨hxStar, le_rfl⟩
    have hle2 : γStar ≤ swcmObj f v xStar := h.le_gamma hfeasSelf
    have hγ : γStar = swcmObj f v xStar := le_antisymm hle2 hle1
    refine ⟨hxStar, fun x hx ↦ ?_, hγ⟩
    have hfeasx : SwcmFeasible K f v (swcmObj f v x) x :=
      (swcmFeasible_iff_swcmObj_le hv).mpr ⟨hx, le_rfl⟩
    exact hγ ▸ h.le_gamma hfeasx
  · rintro ⟨hxStar, hmin, rfl⟩
    refine ⟨(swcmFeasible_iff_swcmObj_le hv).mpr ⟨hxStar, le_rfl⟩, fun x γ hx ↦ ?_⟩
    obtain ⟨hxK, hγx⟩ := (swcmFeasible_iff_swcmObj_le hv).mp hx
    exact (hmin hxK).trans hγx

/-- When `∀ i, 0 < v i` and `∀ i, v i ≤ f i x`, `swcmObj f v x` equals the weighted Chebyshev
scalarization `Multiobjective.chebyshevObj` with weights `(v i)⁻¹` and reference `v`. -/
theorem swcmObj_eq_chebyshevObj_of_le {f : ι → U → ℝ} {v : ι → ℝ} (hv : ∀ i : ι, 0 < v i)
    {x : U} (hle : ∀ i : ι, v i ≤ f i x) :
    swcmObj f v x = Multiobjective.chebyshevObj (fun i ↦ (v i)⁻¹) v (fun u i ↦ f i u) x := by
  have hsup : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun i ↦ (f i x - v i) / v i := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have h0 : 0 ≤ (f i₀ x - v i₀) / v i₀ :=
      div_nonneg (sub_nonneg.mpr (hle i₀)) (hv i₀).le
    exact h0.trans (Finset.le_sup' (fun j ↦ (f j x - v j) / v j) (Finset.mem_univ i₀))
  rw [swcmObj_apply, max_eq_right hsup, Multiobjective.chebyshevObj_eq_sup'_sub hle]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
  ring

/-- When `∀ i, 0 < v i` and `∀ i, 0 ≤ f i x`, `swcmObj f v x` equals `max 0 (chebyshevObj - 1)`
with weights `(v i)⁻¹` and zero target `zStar = 0`. -/
theorem swcmObj_eq_max_chebyshevObj_zero_sub_one {f : ι → U → ℝ} {v : ι → ℝ}
    (hv : ∀ i : ι, 0 < v i) {x : U} (hf : ∀ i : ι, 0 ≤ f i x) :
    swcmObj f v x =
      max 0 (Multiobjective.chebyshevObj (fun i ↦ (v i)⁻¹) 0 (fun u i ↦ f i u) x - 1) := by
  rw [swcmObj_apply]
  congr 1
  rw [Multiobjective.chebyshevObj_eq_sup'_sub (fun i ↦ by simpa using hf i)]
  simp only [Pi.zero_apply, sub_zero]
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro i _
    have hi : (v i)⁻¹ * f i x ≤
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ (v j)⁻¹ * f j x :=
      Finset.le_sup' (fun j ↦ (v j)⁻¹ * f j x) (Finset.mem_univ i)
    have hne : v i ≠ 0 := (hv i).ne'
    have heq : (f i x - v i) / v i = (v i)⁻¹ * f i x - 1 := by
      field_simp [hne]
    linarith
  · rw [sub_le_iff_le_add, Finset.sup'_le_iff]
    intro i _
    have hi : (f i x - v i) / v i ≤
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ (f j x - v j) / v j :=
      Finset.le_sup' (fun j ↦ (f j x - v j) / v j) (Finset.mem_univ i)
    have hne : v i ≠ 0 := (hv i).ne'
    have heq : (v i)⁻¹ * f i x = (f i x - v i) / v i + 1 := by
      field_simp [hne]
      ring
    linarith

/-- When `∀ i, 0 < v i` and `∀ i, v i ≤ f i x`, `swcmObj f v x` equals `chebyshevObj - 1`
with weights `(v i)⁻¹` and zero target `zStar = 0`. -/
theorem swcmObj_eq_chebyshevObj_sub {f : ι → U → ℝ} {v : ι → ℝ} (hv : ∀ i : ι, 0 < v i)
    {x : U} (hle : ∀ i : ι, v i ≤ f i x) :
    swcmObj f v x =
      Multiobjective.chebyshevObj (fun i ↦ (v i)⁻¹) 0 (fun u i ↦ f i u) x - 1 := by
  rw [swcmObj_eq_max_chebyshevObj_zero_sub_one hv (fun i ↦ (hv i).le.trans (hle i))]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h1 : 1 ≤ Multiobjective.chebyshevObj (fun i ↦ (v i)⁻¹) 0 (fun u i ↦ f i u) x := by
    have hle0 := Multiobjective.le_chebyshevObj (fun i ↦ (v i)⁻¹) 0 (fun u i ↦ f i u) x i₀
    rw [Pi.zero_apply] at hle0
    have hge1 : 1 ≤ (v i₀)⁻¹ * |f i₀ x - 0| := by
      rw [sub_zero, abs_of_nonneg ((hv i₀).le.trans (hle i₀))]
      exact (one_le_inv_mul₀ (hv i₀)).mpr (hle i₀)
    exact hge1.trans hle0
  exact max_eq_right (sub_nonneg.mpr h1)

/-- Continuity of `swcmObj f v` on `K` when each criterion `f i` is continuous on `K`. -/
theorem continuousOn_swcmObj [TopologicalSpace U] {K : Set U} {f : ι → U → ℝ} {v : ι → ℝ}
    (hf : ∀ i : ι, ContinuousOn (f i) K) :
    ContinuousOn (swcmObj f v) K := by
  change ContinuousOn
    (fun x ↦ max 0 (Finset.univ.sup' Finset.univ_nonempty fun i ↦ (f i x - v i) / v i)) K
  refine continuousOn_const.sup ?_
  refine ContinuousOn.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ ?_
  exact ((hf i).sub continuousOn_const).div_const (v i)

end SwcmObj

/-- Any `(SWCM)`-optimal point with `∀ i, 0 < v i` and strictly positive optimal value
`0 < γStar` is weakly Pareto efficient. -/
theorem IsSwcmOptimal.isWeaklyEfficient [Finite ι] [Nonempty ι] {K : Set U} {f : ι → U → ℝ}
    {v : ι → ℝ} (hv : ∀ i : ι, 0 < v i) {γStar : ℝ} {xStar : U}
    (hopt : IsSwcmOptimal K f v γStar xStar) (hγ : 0 < γStar) :
    Multiobjective.IsWeaklyEfficient K (fun x i ↦ f i x) xStar := by
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨hxStar, hmin, hγeq⟩ := (isSwcmOptimal_iff_isMinOn_swcmObj hv).mp hopt
  refine Multiobjective.isWeaklyEfficient_iff.mpr ⟨hxStar, fun u hu hdom ↦ ?_⟩
  have hlt : swcmObj f v u < γStar := by
    rw [swcmObj_apply]
    refine max_lt hγ ((Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ ?_)
    have hdiv : (f i u - v i) / v i < (f i xStar - v i) / v i :=
      div_lt_div_of_pos_right (sub_lt_sub_right (hdom i) (v i)) (hv i)
    exact hdiv.trans_le ((le_swcmObj f v xStar i).trans_eq hγeq.symm)
  exact not_lt_of_ge (hmin hu) (hγeq ▸ hlt)

/-- Existence of an optimal `(SWCM)` solution `(γStar, xStar)` for continuous criteria on a
nonempty compact set `K` with strictly positive benchmarks `v`. -/
theorem exists_isSwcmOptimal [TopologicalSpace U] [Finite ι] [Nonempty ι] {K : Set U}
    (hKne : K.Nonempty) (hK : IsCompact K) {f : ι → U → ℝ} (hf : ∀ i : ι, ContinuousOn (f i) K)
    {v : ι → ℝ} (hv : ∀ i : ι, 0 < v i) :
    ∃ γStar xStar, IsSwcmOptimal K f v γStar xStar := by
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨xStar, hxStar, hmin⟩ := hK.exists_isMinOn hKne (continuousOn_swcmObj hf)
  exact ⟨swcmObj f v xStar, xStar,
    (isSwcmOptimal_iff_isMinOn_swcmObj hv).mpr ⟨hxStar, hmin, rfl⟩⟩

end Swcm

/-! ### Problem `(T_2)` and Lipschitz feasibility (Section 3.1) -/

section ProblemT2

variable {E ι : Type*}

/-- Feasibility for the Lipschitz approximation problem `(T_2)` over a normed space `E`:
`x ∈ K`, `0 ≤ γ`, and `‖x - xref i‖ ≤ (γ * v i) / M i` for all `i`. -/
def T2Feasible [NormedAddCommGroup E] (K : Set E) (xref : ι → E) (v M : ι → ℝ) (γ : ℝ)
    (x : E) : Prop :=
  x ∈ K ∧ 0 ≤ γ ∧ ∀ i : ι, ‖x - xref i‖ ≤ (γ * v i) / M i

/-- Definitional equality for `T2Feasible`. -/
theorem t2Feasible_def [NormedAddCommGroup E] (K : Set E) (xref : ι → E) (v M : ι → ℝ)
    (γ : ℝ) (x : E) :
    T2Feasible K xref v M γ x = (x ∈ K ∧ 0 ≤ γ ∧ ∀ i : ι, ‖x - xref i‖ ≤ (γ * v i) / M i) :=
  (rfl)

/-- Logical characterization of `T2Feasible`. -/
@[simp, grind =]
theorem t2Feasible_iff [NormedAddCommGroup E] {K : Set E} {xref : ι → E} {v M : ι → ℝ}
    {γ : ℝ} {x : E} :
    T2Feasible K xref v M γ x ↔ x ∈ K ∧ 0 ≤ γ ∧ ∀ i : ι, ‖x - xref i‖ ≤ (γ * v i) / M i :=
  Iff.rfl

/-- Spatial feasibility projection for `T2Feasible`. -/
theorem T2Feasible.mem [NormedAddCommGroup E] {K : Set E} {xref : ι → E} {v M : ι → ℝ}
    {γ : ℝ} {x : E} (h : T2Feasible K xref v M γ x) : x ∈ K :=
  h.1

/-- Nonnegativity projection for `T2Feasible`. -/
theorem T2Feasible.nonneg [NormedAddCommGroup E] {K : Set E} {xref : ι → E} {v M : ι → ℝ}
    {γ : ℝ} {x : E} (h : T2Feasible K xref v M γ x) : 0 ≤ γ :=
  h.2.1

/-- Norm-ball constraint projection for `T2Feasible`. -/
theorem T2Feasible.norm_sub_le [NormedAddCommGroup E] {K : Set E} {xref : ι → E} {v M : ι → ℝ}
    {γ : ℝ} {x : E} (h : T2Feasible K xref v M γ x) (i : ι) :
    ‖x - xref i‖ ≤ (γ * v i) / M i :=
  h.2.2 i

/-- Optimality of `(γStar, xStar)` for problem `(T_2)`. -/
def IsT2Optimal [NormedAddCommGroup E] (K : Set E) (xref : ι → E) (v M : ι → ℝ) (γStar : ℝ)
    (xStar : E) : Prop :=
  T2Feasible K xref v M γStar xStar ∧ ∀ x γ, T2Feasible K xref v M γ x → γStar ≤ γ

/-- Definitional equality for `IsT2Optimal`. -/
theorem isT2Optimal_def [NormedAddCommGroup E] (K : Set E) (xref : ι → E) (v M : ι → ℝ)
    (γStar : ℝ) (xStar : E) :
    IsT2Optimal K xref v M γStar xStar =
      (T2Feasible K xref v M γStar xStar ∧ ∀ x γ, T2Feasible K xref v M γ x → γStar ≤ γ) :=
  (rfl)

/-- Logical characterization of `IsT2Optimal`. -/
@[simp, grind =]
theorem isT2Optimal_iff [NormedAddCommGroup E] {K : Set E} {xref : ι → E} {v M : ι → ℝ}
    {γStar : ℝ} {xStar : E} :
    IsT2Optimal K xref v M γStar xStar ↔
      T2Feasible K xref v M γStar xStar ∧ ∀ x γ, T2Feasible K xref v M γ x → γStar ≤ γ :=
  Iff.rfl

/-- Feasibility projection for `IsT2Optimal`. -/
theorem IsT2Optimal.feasible [NormedAddCommGroup E] {K : Set E} {xref : ι → E} {v M : ι → ℝ}
    {γStar : ℝ} {xStar : E} (h : IsT2Optimal K xref v M γStar xStar) :
    T2Feasible K xref v M γStar xStar :=
  h.1

/-- Spatial feasibility projection for `IsT2Optimal`. -/
theorem IsT2Optimal.mem [NormedAddCommGroup E] {K : Set E} {xref : ι → E} {v M : ι → ℝ}
    {γStar : ℝ} {xStar : E} (h : IsT2Optimal K xref v M γStar xStar) : xStar ∈ K :=
  h.1.mem

/-- Nonnegativity projection for `IsT2Optimal`. -/
theorem IsT2Optimal.nonneg [NormedAddCommGroup E] {K : Set E} {xref : ι → E} {v M : ι → ℝ}
    {γStar : ℝ} {xStar : E} (h : IsT2Optimal K xref v M γStar xStar) : 0 ≤ γStar :=
  h.1.nonneg

/-- Minimality projection for `IsT2Optimal`. -/
theorem IsT2Optimal.le_gamma [NormedAddCommGroup E] {K : Set E} {xref : ι → E} {v M : ι → ℝ}
    {γStar : ℝ} {xStar : E} (h : IsT2Optimal K xref v M γStar xStar) {x : E} {γ : ℝ}
    (hx : T2Feasible K xref v M γ x) : γStar ≤ γ :=
  h.2 x γ hx

/-- Uniqueness of the optimal value `γStar` in `IsT2Optimal`. -/
theorem IsT2Optimal.gamma_unique [NormedAddCommGroup E] {K : Set E} {xref : ι → E}
    {v M : ι → ℝ} {γ₁ γ₂ : ℝ} {x₁ x₂ : E} (h₁ : IsT2Optimal K xref v M γ₁ x₁)
    (h₂ : IsT2Optimal K xref v M γ₂ x₂) : γ₁ = γ₂ :=
  le_antisymm (h₁.le_gamma h₂.feasible) (h₂.le_gamma h₁.feasible)

/-- Bridge between Mathlib's `LipschitzOnWith (Real.toNNReal M) g K` and the elementary norm
inequality `|g x - g y| ≤ M * ‖x - y‖` on `K` for `0 ≤ M`. -/
theorem lipschitzOnWith_iff_abs_sub_le [NormedAddCommGroup E] {K : Set E} {g : E → ℝ} {M : ℝ}
    (hM : 0 ≤ M) :
    LipschitzOnWith (Real.toNNReal M) g K ↔
      ∀ x ∈ K, ∀ y ∈ K, |g x - g y| ≤ M * ‖x - y‖ := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  simp only [Real.coe_toNNReal M hM, Real.norm_eq_abs, dist_eq_norm]

/-- Every `(T_2)`-feasible pair `(γ, x)` is `(SWCM)`-feasible under elementary Lipschitz bounds
`|f i x - f i y| ≤ M i * ‖x - y‖` on `K` when `xref i ∈ K`, `0 < M i`, and
`v i = f i (xref i)`. -/
theorem t2Feasible_implies_swcmFeasible_of_lip [NormedAddCommGroup E] {K : Set E}
    {f : ι → E → ℝ} {xref : ι → E} {v M : ι → ℝ} (href : ∀ i : ι, xref i ∈ K)
    (hM : ∀ i : ι, 0 < M i)
    (hlip : ∀ i : ι, ∀ x ∈ K, ∀ y ∈ K, |f i x - f i y| ≤ M i * ‖x - y‖)
    (hv : ∀ i : ι, v i = f i (xref i)) {γ : ℝ} {x : E} (h : T2Feasible K xref v M γ x) :
    SwcmFeasible K f v γ x := by
  refine ⟨h.mem, h.nonneg, fun i ↦ ?_⟩
  have h1 : f i x - v i ≤ |f i x - v i| := le_abs_self _
  have h2 : |f i x - v i| ≤ M i * ‖x - xref i‖ := by
    rw [hv i]
    exact hlip i x h.mem (xref i) (href i)
  have h3 : M i * ‖x - xref i‖ ≤ M i * ((γ * v i) / M i) :=
    mul_le_mul_of_nonneg_left (h.norm_sub_le i) (hM i).le
  have h4 : M i * ((γ * v i) / M i) = γ * v i := mul_div_cancel₀ _ (hM i).ne'
  have hsub : f i x - v i ≤ γ * v i := h1.trans (h2.trans (h3.trans_eq h4))
  linarith

/-- Every `(T_2)`-feasible pair `(γ, x)` is `(SWCM)`-feasible under `LipschitzOnWith` hypotheses
when `xref i ∈ K`, `0 < M i`, and `v i = f i (xref i)`. -/
theorem t2Feasible_implies_swcmFeasible [NormedAddCommGroup E] {K : Set E} {f : ι → E → ℝ}
    {xref : ι → E} {v M : ι → ℝ} (href : ∀ i : ι, xref i ∈ K) (hM : ∀ i : ι, 0 < M i)
    (hlip : ∀ i : ι, LipschitzOnWith (Real.toNNReal (M i)) (f i) K)
    (hv : ∀ i : ι, v i = f i (xref i)) {γ : ℝ} {x : E} (h : T2Feasible K xref v M γ x) :
    SwcmFeasible K f v γ x :=
  t2Feasible_implies_swcmFeasible_of_lip href hM
    (fun i ↦ (lipschitzOnWith_iff_abs_sub_le (hM i).le).mp (hlip i)) hv h

/-- Every `(T_2)`-feasible pair `(γ, x)` yields a relatively `γ`-competitive point under
elementary Lipschitz bounds on `K`. -/
theorem t2Feasible_implies_isRelativelyGammaCompetitive_of_lip [NormedAddCommGroup E]
    {K : Set E} {f : ι → E → ℝ} {xref : ι → E} {v M : ι → ℝ} (href : ∀ i : ι, xref i ∈ K)
    (hM : ∀ i : ι, 0 < M i)
    (hlip : ∀ i : ι, ∀ x ∈ K, ∀ y ∈ K, |f i x - f i y| ≤ M i * ‖x - y‖)
    (hv : ∀ i : ι, v i = f i (xref i)) {γ : ℝ} {x : E} (h : T2Feasible K xref v M γ x) :
    IsRelativelyGammaCompetitive K f xref γ x :=
  ((swcmFeasible_iff_isRelativelyGammaCompetitive hv).mp
    (t2Feasible_implies_swcmFeasible_of_lip href hM hlip hv h)).2

/-- Every `(T_2)`-feasible pair `(γ, x)` yields a relatively `γ`-competitive point under
`LipschitzOnWith` hypotheses on `K`. -/
theorem t2Feasible_implies_isRelativelyGammaCompetitive [NormedAddCommGroup E] {K : Set E}
    {f : ι → E → ℝ} {xref : ι → E} {v M : ι → ℝ} (href : ∀ i : ι, xref i ∈ K)
    (hM : ∀ i : ι, 0 < M i) (hlip : ∀ i : ι, LipschitzOnWith (Real.toNNReal (M i)) (f i) K)
    (hv : ∀ i : ι, v i = f i (xref i)) {γ : ℝ} {x : E} (h : T2Feasible K xref v M γ x) :
    IsRelativelyGammaCompetitive K f xref γ x :=
  ((swcmFeasible_iff_isRelativelyGammaCompetitive hv).mp
    (t2Feasible_implies_swcmFeasible href hM hlip hv h)).2

/-- The optimal value of `(SWCM)` never exceeds the optimal value of the Lipschitz approximation
`(T_2)`. -/
theorem isSwcmOptimal_le_isT2Optimal [NormedAddCommGroup E] {K : Set E} {f : ι → E → ℝ}
    {xref : ι → E} {v M : ι → ℝ} (href : ∀ i : ι, xref i ∈ K) (hM : ∀ i : ι, 0 < M i)
    (hlip : ∀ i : ι, LipschitzOnWith (Real.toNNReal (M i)) (f i) K)
    (hv : ∀ i : ι, v i = f i (xref i)) {γSwcm γT2 : ℝ} {xSwcm xT2 : E}
    (hSwcm : IsSwcmOptimal K f v γSwcm xSwcm) (hT2 : IsT2Optimal K xref v M γT2 xT2) :
    γSwcm ≤ γT2 :=
  hSwcm.le_gamma (t2Feasible_implies_swcmFeasible href hM hlip hv hT2.feasible)

section T2Obj

variable [NormedAddCommGroup E] [Fintype ι] [Nonempty ι]

/-- Single-objective scalarization `sup_i (M i * ‖x - xref i‖) / v i` whose minimization on `K`
characterizes `(T_2)` when `0 < M i` and `0 < v i`. -/
noncomputable def t2Obj (xref : ι → E) (v M : ι → ℝ) (x : E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ (M i * ‖x - xref i‖) / v i

/-- Definitional equality for `t2Obj`. -/
theorem t2Obj_def (xref : ι → E) (v M : ι → ℝ) (x : E) :
    t2Obj xref v M x =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ (M i * ‖x - xref i‖) / v i :=
  (rfl)

/-- Evaluation rule for `t2Obj`. -/
@[simp, grind =]
theorem t2Obj_apply (xref : ι → E) (v M : ι → ℝ) (x : E) :
    t2Obj xref v M x =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ (M i * ‖x - xref i‖) / v i :=
  (rfl)

/-- Nonnegativity of `t2Obj` when `∀ i, 0 ≤ M i` and `∀ i, 0 ≤ v i`. -/
theorem zero_le_t2Obj {xref : ι → E} {v M : ι → ℝ} (hM : ∀ i : ι, 0 ≤ M i)
    (hv : ∀ i : ι, 0 ≤ v i) (x : E) :
    0 ≤ t2Obj xref v M x := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h0 : 0 ≤ (M i₀ * ‖x - xref i₀‖) / v i₀ :=
    div_nonneg (mul_nonneg (hM i₀) (norm_nonneg _)) (hv i₀)
  exact h0.trans (Finset.le_sup' (fun j ↦ (M j * ‖x - xref j‖) / v j) (Finset.mem_univ i₀))

/-- Upper-bound characterization for `t2Obj`. -/
theorem t2Obj_le_iff {xref : ι → E} {v M : ι → ℝ} {x : E} {c : ℝ} :
    t2Obj xref v M x ≤ c ↔ ∀ i : ι, (M i * ‖x - xref i‖) / v i ≤ c := by
  simp only [t2Obj_apply, Finset.sup'_le_iff, Finset.mem_univ, forall_const]

/-- When `∀ i, 0 < M i` and `∀ i, 0 < v i`, `(T_2)` feasibility at `(γ, x)` is equivalent to
`x ∈ K` and `t2Obj xref v M x ≤ γ`. -/
theorem t2Feasible_iff_t2Obj_le {K : Set E} {xref : ι → E} {v M : ι → ℝ}
    (hM : ∀ i : ι, 0 < M i) (hv : ∀ i : ι, 0 < v i) {γ : ℝ} {x : E} :
    T2Feasible K xref v M γ x ↔ x ∈ K ∧ t2Obj xref v M x ≤ γ := by
  simp only [t2Feasible_iff, t2Obj_le_iff]
  constructor
  · rintro ⟨hx, _, hle⟩
    refine ⟨hx, fun i ↦ (div_le_iff₀ (hv i)).mpr ?_⟩
    exact (le_div_iff₀' (hM i)).mp (hle i)
  · rintro ⟨hx, hle⟩
    have hγ : 0 ≤ γ :=
      (zero_le_t2Obj (fun i ↦ (hM i).le) (fun i ↦ (hv i).le) x).trans
        (t2Obj_le_iff.mpr hle)
    refine ⟨hx, hγ, fun i ↦ (le_div_iff₀' (hM i)).mpr ?_⟩
    exact (div_le_iff₀ (hv i)).mp (hle i)

/-- When `∀ i, 0 < M i` and `∀ i, 0 < v i`, `(T_2)` optimality of `(γStar, xStar)` is equivalent
to `xStar` minimizing `t2Obj xref v M` on `K` with `γStar = t2Obj xref v M xStar`. -/
theorem isT2Optimal_iff_isMinOn_t2Obj {K : Set E} {xref : ι → E} {v M : ι → ℝ}
    (hM : ∀ i : ι, 0 < M i) (hv : ∀ i : ι, 0 < v i) {γStar : ℝ} {xStar : E} :
    IsT2Optimal K xref v M γStar xStar ↔
      xStar ∈ K ∧ IsMinOn (t2Obj xref v M) K xStar ∧ γStar = t2Obj xref v M xStar := by
  constructor
  · intro h
    have hxStar : xStar ∈ K := h.mem
    have hle1 : t2Obj xref v M xStar ≤ γStar :=
      ((t2Feasible_iff_t2Obj_le hM hv).mp h.feasible).2
    have hfeasSelf : T2Feasible K xref v M (t2Obj xref v M xStar) xStar :=
      (t2Feasible_iff_t2Obj_le hM hv).mpr ⟨hxStar, le_rfl⟩
    have hle2 : γStar ≤ t2Obj xref v M xStar := h.le_gamma hfeasSelf
    have hγ : γStar = t2Obj xref v M xStar := le_antisymm hle2 hle1
    refine ⟨hxStar, fun x hx ↦ ?_, hγ⟩
    have hfeasx : T2Feasible K xref v M (t2Obj xref v M x) x :=
      (t2Feasible_iff_t2Obj_le hM hv).mpr ⟨hx, le_rfl⟩
    exact hγ ▸ h.le_gamma hfeasx
  · rintro ⟨hxStar, hmin, rfl⟩
    refine ⟨(t2Feasible_iff_t2Obj_le hM hv).mpr ⟨hxStar, le_rfl⟩, fun x γ hx ↦ ?_⟩
    obtain ⟨hxK, hγx⟩ := (t2Feasible_iff_t2Obj_le hM hv).mp hx
    exact (hmin hxK).trans hγx

/-- Continuity of `t2Obj xref v M` on the whole normed space `E`. -/
theorem continuous_t2Obj (xref : ι → E) (v M : ι → ℝ) : Continuous (t2Obj xref v M) := by
  change Continuous
    (fun x ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ (M i * ‖x - xref i‖) / v i)
  refine Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ ?_
  exact (continuous_const.mul ((continuous_id.sub continuous_const).norm)).div_const (v i)

end T2Obj

/-- Existence of an optimal `(T_2)` solution `(γStar, xStar)` on any nonempty compact set `K`
with strictly positive Lipschitz constants `M` and strictly positive benchmarks `v`. -/
theorem exists_isT2Optimal [NormedAddCommGroup E] [Finite ι] [Nonempty ι] {K : Set E}
    (hKne : K.Nonempty) (hK : IsCompact K) (xref : ι → E) {v M : ι → ℝ}
    (hM : ∀ i : ι, 0 < M i) (hv : ∀ i : ι, 0 < v i) :
    ∃ γStar xStar, IsT2Optimal K xref v M γStar xStar := by
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨xStar, hxStar, hmin⟩ :=
    hK.exists_isMinOn hKne (continuous_t2Obj xref v M).continuousOn
  exact ⟨t2Obj xref v M xStar, xStar,
    (isT2Optimal_iff_isMinOn_t2Obj hM hv).mpr ⟨hxStar, hmin, rfl⟩⟩

end ProblemT2

end Papers.arxiv_2410_03023
