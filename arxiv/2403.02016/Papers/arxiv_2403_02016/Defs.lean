module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saak Gabriyelyan, "Limited type subsets of
   locally convex spaces", arXiv:2403.02016v1, https://arxiv.org/abs/2403.02016. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_02016/README.md.
-/

public import PaperLib.Analysis.LocallyConvex.Bornological
public import PaperLib.Analysis.LocallyConvex.FreeSpace.BuchwalterSchmets
public import PaperLib.Analysis.LocallyConvex.LocalCompleteness
public import PaperLib.Analysis.LocallyConvex.WeakSequence
public import Mathlib.Analysis.LocallyConvex.AbsConvex
public import Mathlib.Analysis.LocallyConvex.Polar
public import Mathlib.Analysis.LocallyConvex.StrongTopology
public import Mathlib.Basic.Real.ConjExponents
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Limited-Type, Coarse `p`-Limited, `(V*)`, and `(V)` Subset Definitions

Core subset definitions and dual supremum seminorms from Saak Gabriyelyan, *Limited type subsets of
locally convex spaces*, `arXiv:2403.02016v1` (Sections 1 and 2):

1. **Totalization-safe dual supremum norm** (`dualSupENorm`, `dualSupNorm`): modeling
   `‖χ‖_A := sup { |χ(x)| : x ∈ A ∪ {0} }` in `ℝ≥0∞` and `ℝ`, with finiteness under von Neumann
   boundedness, polar characterization, continuous linear image transport, and invariance under
   closed absolutely convex hulls.
2. **Limited-type, coarse `p`-limited, `(V*)`, and `(V)` subsets**: `(p, q)`-limited and
   `(p, q)`-`ℰ`-limited sets (`IsPQLimited`, `IsPQELimited`) with specializations (`IsPLimited`,
   `IsPELimited`, `IsLimited`, `IsELimited`), normed/LCS bridges, coarse `p`-limited sets
   (`IsCoarsePLimited`), and Pełczyński `(p, q)`-`(V*)`, `(p, q)`-`(EV*)`, and `(p, q)`-`(V)` sets.

## Main declarations

- `Papers.arxiv_2403_02016.dualSupENorm`, `Papers.arxiv_2403_02016.dualSupNorm`,
  `Papers.arxiv_2403_02016.dualSupENorm_closedAbsConvexHull`
- `Papers.arxiv_2403_02016.IsPQLimited`, `Papers.arxiv_2403_02016.IsPQELimited`,
  `Papers.arxiv_2403_02016.IsPLimited`, `Papers.arxiv_2403_02016.IsPELimited`,
  `Papers.arxiv_2403_02016.IsLimited`, `Papers.arxiv_2403_02016.IsELimited`,
  `Papers.arxiv_2403_02016.IsCoarsePLimited`
- `Papers.arxiv_2403_02016.IsPQVStarSet`, `Papers.arxiv_2403_02016.IsPQEVStarSet`,
  `Papers.arxiv_2403_02016.IsPVStarSet`, `Papers.arxiv_2403_02016.IsVStarSet`,
  `Papers.arxiv_2403_02016.IsPQVSet`, `Papers.arxiv_2403_02016.IsPVSet`,
  `Papers.arxiv_2403_02016.IsVSet`

## Source correspondence

`main.tex` (`arXiv:2403.02016v1`):
- `\label{def:limited-Banach-BD}`: `IsLimited`, `isLimited_iff_tendsto_of_isBounded`
- `\label{def:small-bounded-p}`: `IsPLimited`, `isPLimited_iff_sSup_of_nonempty_isBounded`,
  `IsCoarsePLimited`
- `\label{def:limited-lcs}`: `IsELimited`, `IsLimited`, `isELimited_iff_tendsto`,
  `isLimited_iff_tendsto`
- `\label{def:p-limit-coarse-set}`: `IsPQLimited`, `IsPQELimited`, `IsPLimited`, `IsPELimited`,
  `IsLimited`, `IsELimited`, `IsCoarsePLimited`
- `\label{def:qp-summable}`: `LinearMap.IsQPConvergent` (re-exported via
  `PaperLib.Analysis.LocallyConvex.WeakSequence`)
- `\label{def:tvs-V*-subset}`: `IsPQVStarSet`, `IsPQEVStarSet`, `IsPVStarSet`, `IsPEVStarSet`,
  `IsVStarSet`, `IsEVStarSet`, `IsPQVSet`, `IsPVSet`, `IsVSet`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_02016

open Bornology Filter Function LocallyConvex Metric Set TopologicalSpace Topology
open scoped BigOperators ComplexOrder ENNReal NNReal Pointwise UniformConvergenceCLM ZeroAtInfty

/-! ### 1. Totalization-Safe Dual Supremum Norm (`‖χ‖_A`) -/

section DualSupNorm
section SeminormedRing
variable {𝕜 E F : Type*} [SeminormedRing 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F]

/-- Extended-nonnegative-real dual supremum `‖χ‖_A := ⨆ x ∈ insert 0 A, ‖χ x‖₊` of a continuous
linear functional `χ : StrongDual 𝕜 E` over `A ∪ {0}`. -/
noncomputable def dualSupENorm (A : Set E) (χ : StrongDual 𝕜 E) : ℝ≥0∞ :=
  ⨆ x ∈ insert (0 : E) A, (‖χ x‖₊ : ℝ≥0∞)

/-- Real-valued dual supremum `‖χ‖_A := (dualSupENorm A χ).toReal`. Pair with
`dualSupENorm A χ ≠ ⊤` (automatic when `IsVonNBounded 𝕜 A`) to rule out collapse at `⊤`. -/
noncomputable def dualSupNorm (A : Set E) (χ : StrongDual 𝕜 E) : ℝ := (dualSupENorm A χ).toReal

theorem dualSupENorm_def (A : Set E) (χ : StrongDual 𝕜 E) :
    dualSupENorm A χ = ⨆ x ∈ insert (0 : E) A, (‖χ x‖₊ : ℝ≥0∞) := by rfl

theorem dualSupNorm_def (A : Set E) (χ : StrongDual 𝕜 E) :
    dualSupNorm A χ = (dualSupENorm A χ).toReal := by rfl

@[simp] theorem dualSupNorm_nonneg (A : Set E) (χ : StrongDual 𝕜 E) : 0 ≤ dualSupNorm A χ :=
  ENNReal.toReal_nonneg

@[simp] theorem dualSupENorm_empty (χ : StrongDual 𝕜 E) : dualSupENorm (∅ : Set E) χ = 0 := by
  simp [dualSupENorm]

@[simp] theorem dualSupNorm_empty (χ : StrongDual 𝕜 E) : dualSupNorm (∅ : Set E) χ = 0 := by
  simp [dualSupNorm]

@[simp] theorem dualSupENorm_zero (A : Set E) : dualSupENorm A (0 : StrongDual 𝕜 E) = 0 := by
  simp [dualSupENorm]

@[simp] theorem dualSupNorm_zero (A : Set E) : dualSupNorm A (0 : StrongDual 𝕜 E) = 0 := by
  simp [dualSupNorm]

@[simp] theorem dualSupENorm_insert_zero (A : Set E) (χ : StrongDual 𝕜 E) :
    dualSupENorm (insert (0 : E) A) χ = dualSupENorm A χ := by simp [dualSupENorm]

@[simp] theorem dualSupNorm_insert_zero (A : Set E) (χ : StrongDual 𝕜 E) :
    dualSupNorm (insert (0 : E) A) χ = dualSupNorm A χ := by simp [dualSupNorm]

/-- Pointwise bound `(‖χ x‖₊ : ℝ≥0∞) ≤ dualSupENorm A χ` for `x ∈ A`. -/
theorem le_dualSupENorm {A : Set E} {χ : StrongDual 𝕜 E} {x : E} (hx : x ∈ A) :
    (‖χ x‖₊ : ℝ≥0∞) ≤ dualSupENorm A χ :=
  le_biSup (fun y ↦ (‖χ y‖₊ : ℝ≥0∞)) (mem_insert_of_mem 0 hx)

/-- Upper-bound characterization of `dualSupENorm A χ`. -/
theorem dualSupENorm_le_iff {A : Set E} {χ : StrongDual 𝕜 E} {c : ℝ≥0∞} :
    dualSupENorm A χ ≤ c ↔ ∀ x ∈ A, (‖χ x‖₊ : ℝ≥0∞) ≤ c := by
  rw [dualSupENorm_def, iSup₂_le_iff, forall_mem_insert]; simp

@[simp] theorem dualSupENorm_singleton (x : E) (χ : StrongDual 𝕜 E) :
    dualSupENorm {x} χ = (‖χ x‖₊ : ℝ≥0∞) :=
  le_antisymm (dualSupENorm_le_iff.2 fun _ hy ↦ by simp [mem_singleton_iff.1 hy])
    (le_dualSupENorm (mem_singleton x))

@[simp] theorem dualSupNorm_singleton (x : E) (χ : StrongDual 𝕜 E) :
    dualSupNorm {x} χ = ‖χ x‖ := by simp [dualSupNorm]

/-- Monotonicity of `dualSupENorm` in the set `A ⊆ B`. -/
theorem dualSupENorm_mono {A B : Set E} (hAB : A ⊆ B) (χ : StrongDual 𝕜 E) :
    dualSupENorm A χ ≤ dualSupENorm B χ :=
  dualSupENorm_le_iff.2 fun _ hx ↦ le_dualSupENorm (hAB hx)

/-- `dualSupENorm` distributes as supremum over binary unions. -/
theorem dualSupENorm_union (A B : Set E) (χ : StrongDual 𝕜 E) :
    dualSupENorm (A ∪ B) χ = dualSupENorm A χ ⊔ dualSupENorm B χ := by
  refine le_antisymm (dualSupENorm_le_iff.2 ?_)
    (sup_le (dualSupENorm_mono subset_union_left χ) (dualSupENorm_mono subset_union_right χ))
  rintro x (hx | hx)
  · exact (le_dualSupENorm hx).trans le_sup_left
  · exact (le_dualSupENorm hx).trans le_sup_right

/-- Transport of `dualSupENorm` along a continuous linear map `T : E →L[𝕜] F`. -/
theorem dualSupENorm_image_clm (T : E →L[𝕜] F) (A : Set E) (χ : StrongDual 𝕜 F) :
    dualSupENorm (T '' A) χ = dualSupENorm A (χ.comp T) := by
  refine le_antisymm (dualSupENorm_le_iff.2 ?_) (dualSupENorm_le_iff.2 fun x hx ↦ ?_)
  · rintro _ ⟨x, hx, rfl⟩; exact le_dualSupENorm (χ := χ.comp T) hx
  · exact le_dualSupENorm (𝕜 := 𝕜) (mem_image_of_mem T hx)

/-- Transport of `dualSupNorm` along a continuous linear map `T : E →L[𝕜] F`. -/
theorem dualSupNorm_image_clm (T : E →L[𝕜] F) (A : Set E) (χ : StrongDual 𝕜 F) :
    dualSupNorm (T '' A) χ = dualSupNorm A (χ.comp T) := by
  rw [dualSupNorm_def, dualSupENorm_image_clm, dualSupNorm_def]

/-- Pointwise bound `‖χ x‖ ≤ dualSupNorm A χ` when `dualSupENorm A χ ≠ ⊤`. -/
theorem norm_apply_le_dualSupNorm {A : Set E} {χ : StrongDual 𝕜 E}
    (hfin : dualSupENorm A χ ≠ ⊤) {x : E} (hx : x ∈ A) : ‖χ x‖ ≤ dualSupNorm A χ := by
  have hle := ENNReal.toReal_mono hfin (le_dualSupENorm hx)
  rwa [ENNReal.coe_toReal, coe_nnNorm] at hle

/-- Upper-bound characterization of `dualSupNorm A χ` when `dualSupENorm A χ ≠ ⊤` and `0 ≤ C`. -/
theorem dualSupNorm_le_iff {A : Set E} {χ : StrongDual 𝕜 E} (hfin : dualSupENorm A χ ≠ ⊤)
    {C : ℝ} (hC : 0 ≤ C) : dualSupNorm A χ ≤ C ↔ ∀ x ∈ A, ‖χ x‖ ≤ C := by
  rw [dualSupNorm_def, ← ENNReal.le_ofReal_iff_toReal_le hfin hC, dualSupENorm_le_iff]
  refine forall₂_congr fun x _ ↦ ?_
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ENNReal.ofReal_le_ofReal_iff hC]

/-- Monotonicity of `dualSupNorm` under `A ⊆ B` when `dualSupENorm B χ ≠ ⊤`. -/
theorem dualSupNorm_mono {A B : Set E} (hAB : A ⊆ B) {χ : StrongDual 𝕜 E}
    (hB : dualSupENorm B χ ≠ ⊤) : dualSupNorm A χ ≤ dualSupNorm B χ :=
  ENNReal.toReal_mono hB (dualSupENorm_mono hAB χ)

/-- On a nonempty set `A` with `dualSupENorm A χ ≠ ⊤`, `dualSupNorm A χ` coincides with
`sSup ((fun x ↦ ‖χ x‖) '' A)`. -/
theorem dualSupNorm_eq_sSup_of_nonempty {A : Set E} (hAne : A.Nonempty) {χ : StrongDual 𝕜 E}
    (hfin : dualSupENorm A χ ≠ ⊤) : dualSupNorm A χ = sSup ((fun x ↦ ‖χ x‖) '' A) := by
  have hbdd : BddAbove ((fun x ↦ ‖χ x‖) '' A) :=
    ⟨dualSupNorm A χ, by rintro _ ⟨x, hx, rfl⟩; exact norm_apply_le_dualSupNorm hfin hx⟩
  have hsSup_nn : 0 ≤ sSup ((fun x ↦ ‖χ x‖) '' A) :=
    Real.sSup_nonneg fun _ ⟨_, _, heq⟩ ↦ heq ▸ norm_nonneg _
  exact le_antisymm
    ((dualSupNorm_le_iff hfin hsSup_nn).2 fun x hx ↦ le_csSup hbdd ⟨x, hx, rfl⟩)
    (csSup_le (hAne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact norm_apply_le_dualSupNorm hfin hx))
end SeminormedRing

/-- Polar membership `χ ∈ StrongDual.polar 𝕜 A` is equivalent to `dualSupENorm A χ ≤ 1`. -/
theorem mem_polar_iff_dualSupENorm_le_one {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E] {A : Set E} {χ : StrongDual 𝕜 E} :
    χ ∈ StrongDual.polar 𝕜 A ↔ dualSupENorm A χ ≤ 1 := by
  rw [StrongDual.mem_polar_iff, dualSupENorm_le_iff]
  exact forall₂_congr fun x _ ↦ by rw [ENNReal.coe_le_one_iff, ← NNReal.coe_le_coe]; simp

/-- Every von Neumann bounded subset `A ⊆ E` over a nontrivially normed field has finite
`dualSupENorm A χ` for every `χ : StrongDual 𝕜 E`. -/
theorem dualSupENorm_ne_top_of_isVonNBounded {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {A : Set E} (hA : IsVonNBounded 𝕜 A)
    (χ : StrongDual 𝕜 E) : dualSupENorm A χ ≠ ⊤ := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
    ((NormedSpace.isVonNBounded_iff 𝕜).1 (hA.image (χ : E →L[𝕜] 𝕜)))
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (max C 0)) ENNReal.ofReal_lt_top.ne
    (dualSupENorm_le_iff.2 fun x hx ↦ ?_)
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
  exact ENNReal.ofReal_le_ofReal ((hC (χ x) (mem_image_of_mem χ hx)).trans (le_max_left C 0))

/-- Pointwise bound `‖χ x‖ ≤ dualSupNorm A χ` on a von Neumann bounded set `A`. -/
theorem norm_apply_le_dualSupNorm_of_isVonNBounded {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {A : Set E} (hA : IsVonNBounded 𝕜 A)
    (χ : StrongDual 𝕜 E) {x : E} (hx : x ∈ A) : ‖χ x‖ ≤ dualSupNorm A χ :=
  norm_apply_le_dualSupNorm (dualSupENorm_ne_top_of_isVonNBounded hA χ) hx

/-- On a nonempty von Neumann bounded set `A`, `dualSupNorm A χ = sSup ((‖χ ·‖) '' A)`. -/
theorem dualSupNorm_eq_sSup_of_nonempty_isVonNBounded {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] {A : Set E} (hAne : A.Nonempty)
    (hA : IsVonNBounded 𝕜 A) (χ : StrongDual 𝕜 E) :
    dualSupNorm A χ = sSup ((fun x ↦ ‖χ x‖) '' A) :=
  dualSupNorm_eq_sSup_of_nonempty hAne (dualSupENorm_ne_top_of_isVonNBounded hA χ)

/-- `dualSupENorm` is invariant under closed `𝕜`-absolutely convex hulls (`RCLike 𝕜`). -/
theorem dualSupENorm_closedAbsConvexHull {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] (A : Set E) (χ : StrongDual 𝕜 E) :
    dualSupENorm (closedAbsConvexHull 𝕜 A) χ = dualSupENorm A χ := by
  refine le_antisymm ?_ (dualSupENorm_mono subset_closedAbsConvexHull χ)
  rcases eq_or_ne (dualSupENorm A χ) ⊤ with htop | hfin
  · simp [htop]
  · set c := (dualSupENorm A χ).toReal
    have hsub : closedAbsConvexHull 𝕜 A ⊆ {x : E | ‖χ x‖ ≤ c} := by
      refine closedAbsConvexHull_min (fun _ hx ↦ norm_apply_le_dualSupNorm hfin hx) ⟨?_, ?_⟩
        (isClosed_le χ.continuous.norm continuous_const)
      · rintro a ha _ ⟨x, hx, rfl⟩
        change ‖χ (a • x)‖ ≤ c
        calc ‖χ (a • x)‖ = ‖a‖ * ‖χ x‖ := by rw [map_smul, norm_smul]
          _ ≤ 1 * c := mul_le_mul ha hx (norm_nonneg _) zero_le_one
          _ = c := one_mul c
      · intro x hx y hy a b ha hb hab
        have ha' := RCLike.nonneg_iff.1 ha; have hb' := RCLike.nonneg_iff.1 hb
        have hare : ‖a‖ = RCLike.re a := by
          nth_rw 1 [← RCLike.re_add_im a]
          rw [ha'.2, RCLike.ofReal_zero, zero_mul, add_zero, RCLike.norm_ofReal,
            abs_of_nonneg ha'.1]
        have hbre : ‖b‖ = RCLike.re b := by
          nth_rw 1 [← RCLike.re_add_im b]
          rw [hb'.2, RCLike.ofReal_zero, zero_mul, add_zero, RCLike.norm_ofReal,
            abs_of_nonneg hb'.1]
        have hsum : RCLike.re a + RCLike.re b = 1 := by simpa using congrArg RCLike.re hab
        change ‖χ (a • x + b • y)‖ ≤ c
        calc ‖χ (a • x + b • y)‖ ≤ ‖a • χ x‖ + ‖b • χ y‖ := by
              simpa [map_add, map_smul] using norm_add_le (a • χ x) (b • χ y)
          _ = RCLike.re a * ‖χ x‖ + RCLike.re b * ‖χ y‖ := by simp [hare, hbre]
          _ ≤ RCLike.re a * c + RCLike.re b * c :=
              add_le_add (mul_le_mul_of_nonneg_left hx ha'.1) (mul_le_mul_of_nonneg_left hy hb'.1)
          _ = c := by rw [← add_mul, hsum, one_mul]
    refine dualSupENorm_le_iff.2 fun x hx ↦ ?_
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    exact ENNReal.ofReal_le_ofReal (hsub hx)

/-- `dualSupENorm` is invariant under `𝕜`-absolutely convex hulls (`RCLike 𝕜`). -/
theorem dualSupENorm_absConvexHull {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] (A : Set E) (χ : StrongDual 𝕜 E) :
    dualSupENorm (absConvexHull 𝕜 A) χ = dualSupENorm A χ :=
  le_antisymm ((dualSupENorm_mono absConvexHull_subset_closedAbsConvexHull χ).trans_eq
    (dualSupENorm_closedAbsConvexHull A χ)) (dualSupENorm_mono subset_absConvexHull χ)

/-- `dualSupNorm` is invariant under closed `𝕜`-absolutely convex hulls (`RCLike 𝕜`). -/
theorem dualSupNorm_closedAbsConvexHull {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] (A : Set E) (χ : StrongDual 𝕜 E) :
    dualSupNorm (closedAbsConvexHull 𝕜 A) χ = dualSupNorm A χ := by
  rw [dualSupNorm_def, dualSupENorm_closedAbsConvexHull, dualSupNorm_def]
end DualSupNorm

/-! ### 2. Limited-Type, Coarse `p`-Limited, `(V*)`, and `(V)` Subsets -/

section LimitedAndVStarSets

/-- Equicontinuity of `χ : ℕ → StrongDual 𝕜 E` is equivalent to uniform containment in the polar
`StrongDual.polar 𝕜 U` of a `0`-neighborhood `U ∈ 𝓝 (0 : E)`. -/
theorem equicontinuous_seq_iff_exists_mem_nhds_polar {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    {χ : ℕ → StrongDual 𝕜 E} : Equicontinuous (fun (n : ℕ) (x : E) ↦ χ n x) ↔
      ∃ U ∈ 𝓝 (0 : E), ∀ n, χ n ∈ StrongDual.polar 𝕜 U := by
  have heq : Equicontinuous (fun (n : ℕ) (x : E) ↦ χ n x) ↔
      Equicontinuous (fun (φ : Set.range χ) (x : E) ↦ (φ : StrongDual 𝕜 E) x) := by
    refine forall_congr' fun x₀ ↦ ?_
    rw [Metric.equicontinuousAt_iff_right, Metric.equicontinuousAt_iff_right]
    refine forall₂_congr fun ε _ ↦ Filter.eventually_congr (Eventually.of_forall fun x ↦ ?_)
    exact ⟨fun h ⟨_, n, rfl⟩ ↦ h n, fun h n ↦ h ⟨χ n, n, rfl⟩⟩
  rw [heq, StrongDual.equicontinuous_iff_exists_mem_nhds_polar]
  exact exists_congr fun U ↦ and_congr_right' Set.range_subset_iff

section LimitedDefs
variable (𝕜 : Type*) [RCLike 𝕜] {E : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- A subset `A ⊆ E` is *`(p, q)`-limited* if every weak-`*` `p`-summable sequence `χ` in
`StrongDual 𝕜 E` satisfies `dualSupENorm A (χ n) ≠ ⊤` for all `n` and `(‖χ n‖_A) ∈ ℓ_q / c₀`. -/
def IsPQLimited (p q : ℝ≥0∞) (A : Set E) : Prop :=
  ∀ χ : ℕ → StrongDual 𝕜 E, WeakDual.IsWeakStarPSummable 𝕜 p χ →
    (∀ n, dualSupENorm A (χ n) ≠ ⊤) ∧ lp.IsSeqInLpOrC0 q (fun n ↦ dualSupNorm A (χ n))

/-- A subset `A ⊆ E` is *`(p, q)`-`ℰ`-limited* if every equicontinuous weak-`*` `p`-summable
sequence `χ` in `StrongDual 𝕜 E` satisfies `dualSupENorm A (χ n) ≠ ⊤` and `(‖χ n‖_A) ∈ ℓ_q / c₀`. -/
def IsPQELimited (p q : ℝ≥0∞) (A : Set E) : Prop :=
  ∀ χ : ℕ → StrongDual 𝕜 E, Equicontinuous (fun (n : ℕ) (x : E) ↦ χ n x) →
    WeakDual.IsWeakStarPSummable 𝕜 p χ →
      (∀ n, dualSupENorm A (χ n) ≠ ⊤) ∧ lp.IsSeqInLpOrC0 q (fun n ↦ dualSupNorm A (χ n))

/-- A subset `A ⊆ E` is *`p`-limited* if it is `(p, p)`-limited. -/
def IsPLimited (p : ℝ≥0∞) (A : Set E) : Prop := IsPQLimited 𝕜 p p A

/-- A subset `A ⊆ E` is *`p`-`ℰ`-limited* if it is `(p, p)`-`ℰ`-limited. -/
def IsPELimited (p : ℝ≥0∞) (A : Set E) : Prop := IsPQELimited 𝕜 p p A

/-- A subset `A ⊆ E` is *limited* if it is `(∞, ∞)`-limited. -/
def IsLimited (A : Set E) : Prop := IsPQLimited 𝕜 ∞ ∞ A

/-- A subset `A ⊆ E` is *`ℰ`-limited* if it is `(∞, ∞)`-`ℰ`-limited. -/
def IsELimited (A : Set E) : Prop := IsPQELimited 𝕜 ∞ ∞ A

/-- A subset `A ⊆ E` is *coarse `p`-limited* (`1 ≤ p ≤ ∞`) if every continuous linear map `T` from
`E` into `ℓ_p` (`p < ∞`) or `C₀(ℕ, 𝕜)` (`p = ∞`) sends `A` to a relatively compact set. -/
def IsCoarsePLimited (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Set E) : Prop :=
  if p = ∞ then ∀ T : E →L[𝕜] C₀(ℕ, 𝕜), IsCompact (closure (T '' A))
  else ∀ T : E →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p, IsCompact (closure (T '' A))
end LimitedDefs

section LimitedAPI
variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  {p q : ℝ≥0∞} {A : Set E}

theorem isPQLimited_def (p q : ℝ≥0∞) (A : Set E) : IsPQLimited 𝕜 p q A =
    (∀ χ : ℕ → StrongDual 𝕜 E, WeakDual.IsWeakStarPSummable 𝕜 p χ →
      (∀ n, dualSupENorm A (χ n) ≠ ⊤) ∧ lp.IsSeqInLpOrC0 q (fun n ↦ dualSupNorm A (χ n))) := by rfl

theorem isPQLimited_iff : IsPQLimited 𝕜 p q A ↔
    ∀ χ : ℕ → StrongDual 𝕜 E, WeakDual.IsWeakStarPSummable 𝕜 p χ →
      (∀ n, dualSupENorm A (χ n) ≠ ⊤) ∧ lp.IsSeqInLpOrC0 q (fun n ↦ dualSupNorm A (χ n)) := Iff.rfl

@[simp] theorem isPQLimited_empty : IsPQLimited 𝕜 p q (∅ : Set E) := fun _ _ ↦
  ⟨fun _ ↦ by simp, by simpa only [dualSupNorm_empty, ← Pi.zero_def] using
    (lp.IsSeqInLpOrC0.zero (𝕜 := ℝ) q)⟩

theorem isPQELimited_def (p q : ℝ≥0∞) (A : Set E) : IsPQELimited 𝕜 p q A =
    (∀ χ : ℕ → StrongDual 𝕜 E, Equicontinuous (fun (n : ℕ) (x : E) ↦ χ n x) →
      WeakDual.IsWeakStarPSummable 𝕜 p χ →
        (∀ n, dualSupENorm A (χ n) ≠ ⊤) ∧ lp.IsSeqInLpOrC0 q (fun n ↦ dualSupNorm A (χ n))) := by
  rfl

theorem isPQELimited_iff : IsPQELimited 𝕜 p q A ↔
    ∀ χ : ℕ → StrongDual 𝕜 E, Equicontinuous (fun (n : ℕ) (x : E) ↦ χ n x) →
      WeakDual.IsWeakStarPSummable 𝕜 p χ →
        (∀ n, dualSupENorm A (χ n) ≠ ⊤) ∧ lp.IsSeqInLpOrC0 q (fun n ↦ dualSupNorm A (χ n)) :=
  Iff.rfl

/-- Polar-neighborhood formulation of `(p, q)`-`ℰ`-limitedness. -/
theorem isPQELimited_iff_polar [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] :
    IsPQELimited 𝕜 p q A ↔
      ∀ χ : ℕ → StrongDual 𝕜 E, (∃ U ∈ 𝓝 (0 : E), ∀ n, χ n ∈ StrongDual.polar 𝕜 U) →
        WeakDual.IsWeakStarPSummable 𝕜 p χ →
          (∀ n, dualSupENorm A (χ n) ≠ ⊤) ∧ lp.IsSeqInLpOrC0 q (fun n ↦ dualSupNorm A (χ n)) := by
  simp_rw [isPQELimited_iff, equicontinuous_seq_iff_exists_mem_nhds_polar]

@[simp] theorem isPQELimited_empty : IsPQELimited 𝕜 p q (∅ : Set E) := fun _ _ _ ↦
  ⟨fun _ ↦ by simp, by simpa only [dualSupNorm_empty, ← Pi.zero_def] using
    (lp.IsSeqInLpOrC0.zero (𝕜 := ℝ) q)⟩

/-- Every `(p, q)`-limited set is `(p, q)`-`ℰ`-limited. -/
theorem IsPQLimited.isPQELimited (hA : IsPQLimited 𝕜 p q A) : IsPQELimited 𝕜 p q A :=
  fun χ _ hχ ↦ hA χ hχ

theorem isPLimited_def (p : ℝ≥0∞) (A : Set E) : IsPLimited 𝕜 p A = IsPQLimited 𝕜 p p A := by rfl
theorem isPLimited_iff : IsPLimited 𝕜 p A ↔ IsPQLimited 𝕜 p p A := Iff.rfl
theorem isPELimited_def (p : ℝ≥0∞) (A : Set E) : IsPELimited 𝕜 p A = IsPQELimited 𝕜 p p A := by rfl
theorem isPELimited_iff : IsPELimited 𝕜 p A ↔ IsPQELimited 𝕜 p p A := Iff.rfl
theorem isLimited_def (A : Set E) : IsLimited 𝕜 A = IsPQLimited 𝕜 ∞ ∞ A := by rfl
theorem isLimited_iff : IsLimited 𝕜 A ↔ IsPQLimited 𝕜 ∞ ∞ A := Iff.rfl
theorem isELimited_def (A : Set E) : IsELimited 𝕜 A = IsPQELimited 𝕜 ∞ ∞ A := by rfl
theorem isELimited_iff : IsELimited 𝕜 A ↔ IsPQELimited 𝕜 ∞ ∞ A := Iff.rfl

/-- Characterization of `IsELimited 𝕜 A` via `‖χ_n‖_A → 0` along equicontinuous weak-`*` null
sequences. -/
theorem isELimited_iff_tendsto : IsELimited 𝕜 A ↔
    ∀ χ : ℕ → StrongDual 𝕜 E, Equicontinuous (fun (n : ℕ) (x : E) ↦ χ n x) →
      Tendsto (fun n ↦ (StrongDual.toWeakDual (χ n) : WeakDual 𝕜 E)) atTop (𝓝 0) →
        (∀ n, dualSupENorm A (χ n) ≠ ⊤) ∧ Tendsto (fun n ↦ dualSupNorm A (χ n)) atTop (𝓝 0) := by
  simp_rw [isELimited_iff, isPQELimited_iff, WeakDual.isWeakStarPSummable_top_iff,
    lp.isSeqInLpOrC0_top_iff]

/-- On a von Neumann bounded set `A`, `IsELimited 𝕜 A` reduces to `‖χ_n‖_A → 0` for every
equicontinuous weak-`*` null sequence `χ_n`. -/
theorem isELimited_iff_tendsto_of_isVonNBounded (hA : IsVonNBounded 𝕜 A) : IsELimited 𝕜 A ↔
    ∀ χ : ℕ → StrongDual 𝕜 E, Equicontinuous (fun (n : ℕ) (x : E) ↦ χ n x) →
      Tendsto (fun n ↦ (StrongDual.toWeakDual (χ n) : WeakDual 𝕜 E)) atTop (𝓝 0) →
        Tendsto (fun n ↦ dualSupNorm A (χ n)) atTop (𝓝 0) := by
  rw [isELimited_iff_tendsto]
  exact forall₃_congr fun _ _ _ ↦ and_iff_right fun _ ↦ dualSupENorm_ne_top_of_isVonNBounded hA _

/-- Characterization of `IsLimited 𝕜 A` via `‖χ_n‖_A → 0` along weak-`*` null sequences. -/
theorem isLimited_iff_tendsto : IsLimited 𝕜 A ↔
    ∀ χ : ℕ → StrongDual 𝕜 E,
      Tendsto (fun n ↦ (StrongDual.toWeakDual (χ n) : WeakDual 𝕜 E)) atTop (𝓝 0) →
        (∀ n, dualSupENorm A (χ n) ≠ ⊤) ∧ Tendsto (fun n ↦ dualSupNorm A (χ n)) atTop (𝓝 0) := by
  simp_rw [isLimited_iff, isPQLimited_iff, WeakDual.isWeakStarPSummable_top_iff,
    lp.isSeqInLpOrC0_top_iff]

/-- On a von Neumann bounded set `A`, `IsLimited 𝕜 A` reduces to `‖χ_n‖_A → 0` for every weak-`*`
null sequence `χ_n`. -/
theorem isLimited_iff_tendsto_of_isVonNBounded (hA : IsVonNBounded 𝕜 A) : IsLimited 𝕜 A ↔
    ∀ χ : ℕ → StrongDual 𝕜 E,
      Tendsto (fun n ↦ (StrongDual.toWeakDual (χ n) : WeakDual 𝕜 E)) atTop (𝓝 0) →
        Tendsto (fun n ↦ dualSupNorm A (χ n)) atTop (𝓝 0) := by
  rw [isLimited_iff_tendsto]
  exact forall₂_congr fun _ _ ↦ and_iff_right fun _ ↦ dualSupENorm_ne_top_of_isVonNBounded hA _

/-- On a nonempty von Neumann bounded set `A`, `IsPLimited 𝕜 p A` matches `sSup` over `A`. -/
theorem isPLimited_iff_sSup_of_nonempty_isVonNBounded (hAne : A.Nonempty)
    (hA : IsVonNBounded 𝕜 A) : IsPLimited 𝕜 p A ↔
      ∀ χ : ℕ → StrongDual 𝕜 E, WeakDual.IsWeakStarPSummable 𝕜 p χ →
        lp.IsSeqInLpOrC0 p (fun n ↦ sSup ((fun a ↦ ‖χ n a‖) '' A)) := by
  rw [isPLimited_iff, isPQLimited_iff]
  refine forall₂_congr fun χ _ ↦ ?_
  rw [and_iff_right (fun n ↦ dualSupENorm_ne_top_of_isVonNBounded hA (χ n))]
  simp_rw [dualSupNorm_eq_sSup_of_nonempty_isVonNBounded hAne hA]

theorem isCoarsePLimited_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Set E) : IsCoarsePLimited 𝕜 p A =
    (if p = ∞ then ∀ T : E →L[𝕜] C₀(ℕ, 𝕜), IsCompact (closure (T '' A))
      else ∀ T : E →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p, IsCompact (closure (T '' A))) := by rfl

theorem isCoarsePLimited_iff [Fact (1 ≤ p)] : IsCoarsePLimited 𝕜 p A ↔
    if p = ∞ then ∀ T : E →L[𝕜] C₀(ℕ, 𝕜), IsCompact (closure (T '' A))
    else ∀ T : E →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p, IsCompact (closure (T '' A)) := Iff.rfl

@[simp] theorem isCoarsePLimited_top_iff :
    IsCoarsePLimited 𝕜 ∞ A ↔ ∀ T : E →L[𝕜] C₀(ℕ, 𝕜), IsCompact (closure (T '' A)) := by
  simp [IsCoarsePLimited]

@[simp] theorem isCoarsePLimited_of_ne_top [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    IsCoarsePLimited 𝕜 p A ↔ ∀ T : E →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p, IsCompact (closure (T '' A)) := by
  simp [IsCoarsePLimited, hp]

@[simp] theorem isCoarsePLimited_empty [Fact (1 ≤ p)] : IsCoarsePLimited 𝕜 p (∅ : Set E) := by
  rcases eq_or_ne p ∞ with rfl | hp
  · simp
  · simp [hp]
end LimitedAPI

section NormedBridges
variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] {p : ℝ≥0∞} {A : Set X}

/-- On a normed space, `IsLimited 𝕜 A` for a bounded set `A` coincides with Bourgain--Diestel
limitedness. -/
theorem isLimited_iff_tendsto_of_isBounded (hA : IsBounded A) : IsLimited 𝕜 A ↔
    ∀ χ : ℕ → StrongDual 𝕜 X,
      Tendsto (fun n ↦ (StrongDual.toWeakDual (χ n) : WeakDual 𝕜 X)) atTop (𝓝 0) →
        Tendsto (fun n ↦ dualSupNorm A (χ n)) atTop (𝓝 0) :=
  isLimited_iff_tendsto_of_isVonNBounded ((NormedSpace.isVonNBounded_iff 𝕜).2 hA)

/-- On a normed space, `IsPLimited 𝕜 p A` for a nonempty bounded set `A` coincides with
Karn--Sinha `p`-limitedness. -/
theorem isPLimited_iff_sSup_of_nonempty_isBounded (hAne : A.Nonempty) (hA : IsBounded A) :
    IsPLimited 𝕜 p A ↔
      ∀ χ : ℕ → StrongDual 𝕜 X, WeakDual.IsWeakStarPSummable 𝕜 p χ →
        lp.IsSeqInLpOrC0 p (fun n ↦ sSup ((fun a ↦ ‖χ n a‖) '' A)) :=
  isPLimited_iff_sSup_of_nonempty_isVonNBounded hAne ((NormedSpace.isVonNBounded_iff 𝕜).2 hA)
end NormedBridges

section VStarAndVSets
variable (𝕜 : Type*) [RCLike 𝕜] {E : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- A subset `A ⊆ E` is a *`(p, q)`-`(V*)` set* if for every weakly `p`-summable sequence `χ` in
`StrongDual 𝕜 E`, each `dualSupENorm A (χ n)` is finite and `(‖χ n‖_A) ∈ ℓ_q / c₀`. -/
def IsPQVStarSet (p q : ℝ≥0∞) (A : Set E) : Prop :=
  ∀ χ : ℕ → StrongDual 𝕜 E, WeakSpace.IsWeaklyPSummable 𝕜 p χ →
    (∀ n, dualSupENorm A (χ n) ≠ ⊤) ∧ lp.IsSeqInLpOrC0 q (fun n ↦ dualSupNorm A (χ n))

/-- A subset `A ⊆ E` is a *`(p, q)`-`(EV*)` set* if every equicontinuous weakly `p`-summable
sequence `χ` in `StrongDual 𝕜 E` satisfies `dualSupENorm A (χ n) ≠ ⊤` and `(‖χ n‖_A) ∈ ℓ_q / c₀`. -/
def IsPQEVStarSet (p q : ℝ≥0∞) (A : Set E) : Prop :=
  ∀ χ : ℕ → StrongDual 𝕜 E, Equicontinuous (fun (n : ℕ) (x : E) ↦ χ n x) →
    WeakSpace.IsWeaklyPSummable 𝕜 p χ →
      (∀ n, dualSupENorm A (χ n) ≠ ⊤) ∧ lp.IsSeqInLpOrC0 q (fun n ↦ dualSupNorm A (χ n))

/-- A subset `A ⊆ E` is a *`p`-`(V*)` set* if it is a `(p, ∞)`-`(V*)` set. -/
def IsPVStarSet (p : ℝ≥0∞) (A : Set E) : Prop := IsPQVStarSet 𝕜 p ∞ A

/-- A subset `A ⊆ E` is a *`p`-`(EV*)` set* if it is a `(p, ∞)`-`(EV*)` set. -/
def IsPEVStarSet (p : ℝ≥0∞) (A : Set E) : Prop := IsPQEVStarSet 𝕜 p ∞ A

/-- A subset `A ⊆ E` is a *`(V*)` set* if it is a `(1, ∞)`-`(V*)` set. -/
def IsVStarSet (A : Set E) : Prop := IsPQVStarSet 𝕜 1 ∞ A

/-- A subset `A ⊆ E` is an *`(EV*)` set* if it is a `(1, ∞)`-`(EV*)` set. -/
def IsEVStarSet (A : Set E) : Prop := IsPQEVStarSet 𝕜 1 ∞ A
end VStarAndVSets

section VStarAPI
variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  {p q : ℝ≥0∞} {A : Set E}

theorem isPQVStarSet_def (p q : ℝ≥0∞) (A : Set E) : IsPQVStarSet 𝕜 p q A =
    (∀ χ : ℕ → StrongDual 𝕜 E, WeakSpace.IsWeaklyPSummable 𝕜 p χ →
      (∀ n, dualSupENorm A (χ n) ≠ ⊤) ∧ lp.IsSeqInLpOrC0 q (fun n ↦ dualSupNorm A (χ n))) := by
  rfl

theorem isPQVStarSet_iff : IsPQVStarSet 𝕜 p q A ↔
    ∀ χ : ℕ → StrongDual 𝕜 E, WeakSpace.IsWeaklyPSummable 𝕜 p χ →
      (∀ n, dualSupENorm A (χ n) ≠ ⊤) ∧ lp.IsSeqInLpOrC0 q (fun n ↦ dualSupNorm A (χ n)) := Iff.rfl

@[simp] theorem isPQVStarSet_empty : IsPQVStarSet 𝕜 p q (∅ : Set E) := fun _ _ ↦
  ⟨fun _ ↦ by simp, by simpa only [dualSupNorm_empty, ← Pi.zero_def] using
    (lp.IsSeqInLpOrC0.zero (𝕜 := ℝ) q)⟩

theorem isPQEVStarSet_def (p q : ℝ≥0∞) (A : Set E) : IsPQEVStarSet 𝕜 p q A =
    (∀ χ : ℕ → StrongDual 𝕜 E, Equicontinuous (fun (n : ℕ) (x : E) ↦ χ n x) →
      WeakSpace.IsWeaklyPSummable 𝕜 p χ →
        (∀ n, dualSupENorm A (χ n) ≠ ⊤) ∧ lp.IsSeqInLpOrC0 q (fun n ↦ dualSupNorm A (χ n))) := by
  rfl

theorem isPQEVStarSet_iff : IsPQEVStarSet 𝕜 p q A ↔
    ∀ χ : ℕ → StrongDual 𝕜 E, Equicontinuous (fun (n : ℕ) (x : E) ↦ χ n x) →
      WeakSpace.IsWeaklyPSummable 𝕜 p χ →
        (∀ n, dualSupENorm A (χ n) ≠ ⊤) ∧ lp.IsSeqInLpOrC0 q (fun n ↦ dualSupNorm A (χ n)) :=
  Iff.rfl

/-- Polar-neighborhood formulation of `(p, q)`-`(EV*)` sets. -/
theorem isPQEVStarSet_iff_polar [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] :
    IsPQEVStarSet 𝕜 p q A ↔
      ∀ χ : ℕ → StrongDual 𝕜 E, (∃ U ∈ 𝓝 (0 : E), ∀ n, χ n ∈ StrongDual.polar 𝕜 U) →
        WeakSpace.IsWeaklyPSummable 𝕜 p χ →
          (∀ n, dualSupENorm A (χ n) ≠ ⊤) ∧ lp.IsSeqInLpOrC0 q (fun n ↦ dualSupNorm A (χ n)) := by
  simp_rw [isPQEVStarSet_iff, equicontinuous_seq_iff_exists_mem_nhds_polar]

@[simp] theorem isPQEVStarSet_empty : IsPQEVStarSet 𝕜 p q (∅ : Set E) := fun _ _ _ ↦
  ⟨fun _ ↦ by simp, by simpa only [dualSupNorm_empty, ← Pi.zero_def] using
    (lp.IsSeqInLpOrC0.zero (𝕜 := ℝ) q)⟩

theorem isPVStarSet_def (p : ℝ≥0∞) (A : Set E) : IsPVStarSet 𝕜 p A = IsPQVStarSet 𝕜 p ∞ A := by rfl
theorem isPVStarSet_iff : IsPVStarSet 𝕜 p A ↔ IsPQVStarSet 𝕜 p ∞ A := Iff.rfl
theorem isPEVStarSet_def (p : ℝ≥0∞) (A : Set E) : IsPEVStarSet 𝕜 p A = IsPQEVStarSet 𝕜 p ∞ A := by
  rfl
theorem isPEVStarSet_iff : IsPEVStarSet 𝕜 p A ↔ IsPQEVStarSet 𝕜 p ∞ A := Iff.rfl
theorem isVStarSet_def (A : Set E) : IsVStarSet 𝕜 A = IsPQVStarSet 𝕜 1 ∞ A := by rfl
theorem isVStarSet_iff : IsVStarSet 𝕜 A ↔ IsPQVStarSet 𝕜 1 ∞ A := Iff.rfl
theorem isEVStarSet_def (A : Set E) : IsEVStarSet 𝕜 A = IsPQEVStarSet 𝕜 1 ∞ A := by rfl
theorem isEVStarSet_iff : IsEVStarSet 𝕜 A ↔ IsPQEVStarSet 𝕜 1 ∞ A := Iff.rfl
end VStarAPI

section DualVSets
/-- Extended-nonnegative-real evaluation supremum `⨆ χ ∈ insert 0 B, ‖χ x‖₊` of a dual subset
`B ⊆ StrongDual 𝕜 E` at `x : E`. -/
noncomputable def dualEvalSupENorm {𝕜 E : Type*} [SeminormedRing 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    [TopologicalSpace E] (B : Set (StrongDual 𝕜 E)) (x : E) : ℝ≥0∞ :=
  ⨆ χ ∈ insert (0 : StrongDual 𝕜 E) B, (‖χ x‖₊ : ℝ≥0∞)

/-- Real-valued evaluation supremum `(dualEvalSupENorm B x).toReal`. -/
noncomputable def dualEvalSupNorm {𝕜 E : Type*} [SeminormedRing 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    [TopologicalSpace E] (B : Set (StrongDual 𝕜 E)) (x : E) : ℝ := (dualEvalSupENorm B x).toReal

section DualEvalAPI
variable {𝕜 E : Type*} [SeminormedRing 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]

theorem dualEvalSupENorm_def (B : Set (StrongDual 𝕜 E)) (x : E) :
    dualEvalSupENorm B x = ⨆ χ ∈ insert (0 : StrongDual 𝕜 E) B, (‖χ x‖₊ : ℝ≥0∞) := by rfl

theorem dualEvalSupNorm_def (B : Set (StrongDual 𝕜 E)) (x : E) :
    dualEvalSupNorm B x = (dualEvalSupENorm B x).toReal := by rfl

@[simp] theorem dualEvalSupNorm_nonneg (B : Set (StrongDual 𝕜 E)) (x : E) :
    0 ≤ dualEvalSupNorm B x := ENNReal.toReal_nonneg

@[simp] theorem dualEvalSupENorm_empty (x : E) :
    dualEvalSupENorm (∅ : Set (StrongDual 𝕜 E)) x = 0 := by simp [dualEvalSupENorm]

@[simp] theorem dualEvalSupNorm_empty (x : E) :
    dualEvalSupNorm (∅ : Set (StrongDual 𝕜 E)) x = 0 := by simp [dualEvalSupNorm]

theorem le_dualEvalSupENorm {B : Set (StrongDual 𝕜 E)} {χ : StrongDual 𝕜 E} (hχ : χ ∈ B) (x : E) :
    (‖χ x‖₊ : ℝ≥0∞) ≤ dualEvalSupENorm B x :=
  le_biSup (fun φ : StrongDual 𝕜 E ↦ (‖φ x‖₊ : ℝ≥0∞)) (mem_insert_of_mem 0 hχ)

theorem dualEvalSupENorm_le_iff {B : Set (StrongDual 𝕜 E)} {x : E} {c : ℝ≥0∞} :
    dualEvalSupENorm B x ≤ c ↔ ∀ χ ∈ B, (‖χ x‖₊ : ℝ≥0∞) ≤ c := by
  rw [dualEvalSupENorm_def, iSup₂_le_iff, forall_mem_insert]; simp

theorem norm_apply_le_dualEvalSupNorm {B : Set (StrongDual 𝕜 E)} {x : E}
    (hfin : dualEvalSupENorm B x ≠ ⊤) {χ : StrongDual 𝕜 E} (hχ : χ ∈ B) :
    ‖χ x‖ ≤ dualEvalSupNorm B x := by
  have hle := ENNReal.toReal_mono hfin (le_dualEvalSupENorm hχ x)
  rwa [ENNReal.coe_toReal, coe_nnNorm] at hle

theorem dualEvalSupNorm_le_iff {B : Set (StrongDual 𝕜 E)} {x : E}
    (hfin : dualEvalSupENorm B x ≠ ⊤) {C : ℝ} (hC : 0 ≤ C) :
    dualEvalSupNorm B x ≤ C ↔ ∀ χ ∈ B, ‖χ x‖ ≤ C := by
  rw [dualEvalSupNorm_def, ← ENNReal.le_ofReal_iff_toReal_le hfin hC, dualEvalSupENorm_le_iff]
  refine forall₂_congr fun χ _ ↦ ?_
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ENNReal.ofReal_le_ofReal_iff hC]
end DualEvalAPI

/-- A subset `B ⊆ StrongDual 𝕜 E` is a *`(p, q)`-`(V)` set* if for every weakly `p`-summable
sequence `x : ℕ → E`, each `dualEvalSupENorm B (x n)` is finite and
`(dualEvalSupNorm B (x n)) ∈ ℓ_q / c₀`. -/
def IsPQVSet (𝕜 : Type*) [RCLike 𝕜] {E : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    (p q : ℝ≥0∞) (B : Set (StrongDual 𝕜 E)) : Prop :=
  ∀ x : ℕ → E, WeakSpace.IsWeaklyPSummable 𝕜 p x →
    (∀ n, dualEvalSupENorm B (x n) ≠ ⊤) ∧ lp.IsSeqInLpOrC0 q (fun n ↦ dualEvalSupNorm B (x n))

/-- A subset `B ⊆ StrongDual 𝕜 E` is a *`p`-`(V)` set* if it is a `(p, ∞)`-`(V)` set. -/
def IsPVSet (𝕜 : Type*) [RCLike 𝕜] {E : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    (p : ℝ≥0∞) (B : Set (StrongDual 𝕜 E)) : Prop := IsPQVSet 𝕜 p ∞ B

/-- A subset `B ⊆ StrongDual 𝕜 E` is a *`(V)` set* if it is a `(1, ∞)`-`(V)` set. -/
def IsVSet (𝕜 : Type*) [RCLike 𝕜] {E : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    (B : Set (StrongDual 𝕜 E)) : Prop := IsPQVSet 𝕜 1 ∞ B

section VSetAPI
variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  {p q : ℝ≥0∞} {B : Set (StrongDual 𝕜 E)}

theorem isPQVSet_def (p q : ℝ≥0∞) (B : Set (StrongDual 𝕜 E)) : IsPQVSet 𝕜 p q B =
    (∀ x : ℕ → E, WeakSpace.IsWeaklyPSummable 𝕜 p x →
      (∀ n, dualEvalSupENorm B (x n) ≠ ⊤) ∧ lp.IsSeqInLpOrC0 q (fun n ↦ dualEvalSupNorm B (x n))) :=
  by rfl

theorem isPQVSet_iff : IsPQVSet 𝕜 p q B ↔
    ∀ x : ℕ → E, WeakSpace.IsWeaklyPSummable 𝕜 p x →
      (∀ n, dualEvalSupENorm B (x n) ≠ ⊤) ∧ lp.IsSeqInLpOrC0 q (fun n ↦ dualEvalSupNorm B (x n)) :=
  Iff.rfl

@[simp] theorem isPQVSet_empty : IsPQVSet 𝕜 p q (∅ : Set (StrongDual 𝕜 E)) := fun _ _ ↦
  ⟨fun _ ↦ by simp, by simpa only [dualEvalSupNorm_empty, ← Pi.zero_def] using
    (lp.IsSeqInLpOrC0.zero (𝕜 := ℝ) q)⟩

theorem isPVSet_def (p : ℝ≥0∞) (B : Set (StrongDual 𝕜 E)) : IsPVSet 𝕜 p B = IsPQVSet 𝕜 p ∞ B := by
  rfl
theorem isPVSet_iff : IsPVSet 𝕜 p B ↔ IsPQVSet 𝕜 p ∞ B := Iff.rfl
theorem isVSet_def (B : Set (StrongDual 𝕜 E)) : IsVSet 𝕜 B = IsPQVSet 𝕜 1 ∞ B := by rfl
theorem isVSet_iff : IsVSet 𝕜 B ↔ IsPQVSet 𝕜 1 ∞ B := Iff.rfl
end VSetAPI
end DualVSets
end LimitedAndVStarSets

end Papers.arxiv_2403_02016
