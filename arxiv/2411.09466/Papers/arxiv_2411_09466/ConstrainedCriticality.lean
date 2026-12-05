module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Eduarda Pinheiro, Geovani Nunes
   Grapiglia, "Universal nonmonotone line search method for nonconvex multiobjective
   optimization problems with convex constraints", arXiv:2411.09466,
   https://arxiv.org/abs/2411.09466. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import PaperLib.Optimization.Multiobjective.SteepestDescent
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.Multiobjective.ProperEfficiency
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-!
# Problem Definition, Constrained Pareto Criticality, and Steepest Descent

Formalization under standard Lean axioms of Section 2 ("Problem Definition and Auxiliary
Results") of Maria Eduarda Pinheiro and Geovani Nunes Grapiglia, *"Universal nonmonotone line
search method for nonconvex multiobjective optimization problems with convex constraints"*,
`arXiv:2411.09466` (2024-11-14).

## Main declarations

- `paretoEfficient`, `weaklyParetoEfficient`, `locallyParetoEfficient`,
  `locallyWeaklyParetoEfficient` (Def 2.1 bridges to `Multiobjective.*`).
- `paretoCriticalOn`, `paretoCriticalOn_iff_disjoint`,
  `paretoCriticalOn_of_isLocallyWeaklyEfficient`, `paretoCriticalOn_univ_fin_one_iff`,
  `paretoCriticalOn_univ_iff_isParetoCritical` (Def 2.3, Lemma 2.2, Remark 2.4).
- `subproblemObj`, `existsUnique_isMinOn_subproblemObj`, `constrainedSteepestDir`,
  `subproblemObj_add_half_norm_sub_sq_le`, `constrainedSteepestDir_univ_eq`,
  `paretoCriticalOn_iff_constrainedSteepestDir_eq_zero`, `inner_constrainedSteepestDir_lt_zero`,
  `continuousWithinAt_constrainedSteepestDir`, `continuousOn_constrainedSteepestDir` (Lemma 2.5).
- `IsEpsParetoCritical`, `norm_steepestDescentDir_le_two_mul_neg_sInf`,
  `norm_constrainedSteepestDir_univ_le_two_mul_of_cocchi` (Def 2.6, eqs. (5)-(8)).

## Source correspondence

Anchored to `preprint.tex`, Section 2 (`\label{sec1}`, lines
199-308): Def 2.1, Lemma 2.2, Def 2.3 & (3), Remark 2.4, (4) &
Lemma 2.5, Def 2.6 & (5)-(8).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_09466

open Filter Set Topology
open scoped InnerProductSpace

/-! ### Constrained Pareto efficiency bridges (Definition 2.1) -/

section EfficiencyDefs

variable {n m : ℕ}

/-- Constrained Pareto efficiency on `Ω` for `f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ`. -/
def paretoEfficient (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  Multiobjective.IsEfficient Ω (fun x i ↦ f i x) xStar

/-- Definitional equality for `paretoEfficient`. -/
theorem paretoEfficient_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (xStar : EuclideanSpace ℝ (Fin n)) :
    paretoEfficient Ω f xStar = Multiobjective.IsEfficient Ω (fun x i ↦ f i x) xStar := rfl

/-- Constrained weak Pareto efficiency on `Ω` for `f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ`. -/
def weaklyParetoEfficient (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  Multiobjective.IsWeaklyEfficient Ω (fun x i ↦ f i x) xStar

/-- Definitional equality for `weaklyParetoEfficient`. -/
theorem weaklyParetoEfficient_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (xStar : EuclideanSpace ℝ (Fin n)) :
    weaklyParetoEfficient Ω f xStar =
      Multiobjective.IsWeaklyEfficient Ω (fun x i ↦ f i x) xStar := rfl

/-- Constrained local Pareto efficiency on `Ω` for `f`. -/
def locallyParetoEfficient (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  Multiobjective.IsLocallyEfficient Ω (fun x i ↦ f i x) xStar

/-- Definitional equality for `locallyParetoEfficient`. -/
theorem locallyParetoEfficient_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (xStar : EuclideanSpace ℝ (Fin n)) :
    locallyParetoEfficient Ω f xStar =
      Multiobjective.IsLocallyEfficient Ω (fun x i ↦ f i x) xStar := rfl

/-- Constrained local weak Pareto efficiency on `Ω` for `f`. -/
def locallyWeaklyParetoEfficient (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  Multiobjective.IsLocallyWeaklyEfficient Ω (fun x i ↦ f i x) xStar

/-- Definitional equality for `locallyWeaklyParetoEfficient`. -/
theorem locallyWeaklyParetoEfficient_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (xStar : EuclideanSpace ℝ (Fin n)) :
    locallyWeaklyParetoEfficient Ω f xStar =
      Multiobjective.IsLocallyWeaklyEfficient Ω (fun x i ↦ f i x) xStar := rfl

section EfficiencyAPI
variable {Ω : Set (EuclideanSpace ℝ (Fin n))} {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
  {xStar : EuclideanSpace ℝ (Fin n)}

/-- Characterization of `paretoEfficient` via `Multiobjective.IsEfficient`. -/
@[simp, grind =] theorem paretoEfficient_iff :
    paretoEfficient Ω f xStar ↔ Multiobjective.IsEfficient Ω (fun x i ↦ f i x) xStar := Iff.rfl

/-- Non-dominance characterization of `paretoEfficient`. -/
theorem paretoEfficient_iff_not_exists :
    paretoEfficient Ω f xStar ↔ xStar ∈ Ω ∧
      ¬ ∃ y ∈ Ω, (∀ i, f i y ≤ f i xStar) ∧ (fun i ↦ f i y) ≠ (fun i ↦ f i xStar) := by
  rw [paretoEfficient_iff, Multiobjective.isEfficient_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ⟨y, hy, hle, hne⟩ ↦ h y hy (Pi.lt_def.mpr ⟨hle, ?_⟩),
    fun h y hy hlt ↦ ?_⟩
  · by_contra hall; push Not at hall
    exact hne (funext fun i ↦ le_antisymm (hle i) (hall i))
  · obtain ⟨hle, i, hi⟩ := Pi.lt_def.mp hlt
    exact h ⟨y, hy, hle, fun heq ↦ hi.ne (congrFun heq i)⟩

/-- Feasibility projection for `paretoEfficient`. -/
theorem paretoEfficient.mem (h : paretoEfficient Ω f xStar) : xStar ∈ Ω := h.1

/-- Characterization of `weaklyParetoEfficient` via `Multiobjective.IsWeaklyEfficient`. -/
@[simp, grind =] theorem weaklyParetoEfficient_iff :
    weaklyParetoEfficient Ω f xStar ↔
      Multiobjective.IsWeaklyEfficient Ω (fun x i ↦ f i x) xStar := Iff.rfl

/-- Strict non-dominance characterization of `weaklyParetoEfficient`. -/
theorem weaklyParetoEfficient_iff_not_exists :
    weaklyParetoEfficient Ω f xStar ↔ xStar ∈ Ω ∧ ¬ ∃ y ∈ Ω, ∀ i, f i y < f i xStar := by
  simp only [weaklyParetoEfficient_iff, Multiobjective.isWeaklyEfficient_iff,
    Multiobjective.stronglyDominates_iff, not_exists, not_and]

/-- Feasibility projection for `weaklyParetoEfficient`. -/
theorem weaklyParetoEfficient.mem (h : weaklyParetoEfficient Ω f xStar) : xStar ∈ Ω := h.1

/-- On `[NeZero m]`, Pareto efficiency implies weak Pareto efficiency. -/
theorem paretoEfficient.weaklyParetoEfficient [NeZero m] (h : paretoEfficient Ω f xStar) :
    weaklyParetoEfficient Ω f xStar := Multiobjective.IsEfficient.isWeaklyEfficient h

/-- Characterization of `locallyParetoEfficient` via `Multiobjective.IsLocallyEfficient`. -/
@[simp, grind =] theorem locallyParetoEfficient_iff :
    locallyParetoEfficient Ω f xStar ↔
      Multiobjective.IsLocallyEfficient Ω (fun x i ↦ f i x) xStar := Iff.rfl

/-- Neighborhood non-dominance characterization of `locallyParetoEfficient`. -/
theorem locallyParetoEfficient_iff_not_exists :
    locallyParetoEfficient Ω f xStar ↔ xStar ∈ Ω ∧ ∃ N ∈ 𝓝 xStar,
      ¬ ∃ y ∈ N ∩ Ω, (∀ i, f i y ≤ f i xStar) ∧ (fun i ↦ f i y) ≠ (fun i ↦ f i xStar) := by
  simp only [locallyParetoEfficient_iff, Multiobjective.isLocallyEfficient_iff]
  refine and_congr_right fun hx ↦ exists_congr fun N ↦ and_congr_right fun hN ↦ ?_
  rw [Set.inter_comm, ← paretoEfficient_iff (Ω := N ∩ Ω), paretoEfficient_iff_not_exists]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨mem_of_mem_nhds hN, hx⟩, h⟩⟩

/-- Global Pareto efficiency implies local Pareto efficiency. -/
theorem paretoEfficient.locallyParetoEfficient (h : paretoEfficient Ω f xStar) :
    locallyParetoEfficient Ω f xStar := Multiobjective.IsEfficient.isLocallyEfficient h

/-- Characterization of `locallyWeaklyParetoEfficient`. -/
@[simp, grind =] theorem locallyWeaklyParetoEfficient_iff :
    locallyWeaklyParetoEfficient Ω f xStar ↔
      Multiobjective.IsLocallyWeaklyEfficient Ω (fun x i ↦ f i x) xStar := Iff.rfl

/-- Neighborhood strict non-dominance characterization of `locallyWeaklyParetoEfficient`. -/
theorem locallyWeaklyParetoEfficient_iff_not_exists :
    locallyWeaklyParetoEfficient Ω f xStar ↔
      xStar ∈ Ω ∧ ∃ N ∈ 𝓝 xStar, ¬ ∃ y ∈ N ∩ Ω, ∀ i, f i y < f i xStar := by
  simp only [locallyWeaklyParetoEfficient_iff, Multiobjective.isLocallyWeaklyEfficient_iff]
  refine and_congr_right fun hx ↦ exists_congr fun N ↦ and_congr_right fun hN ↦ ?_
  rw [Set.inter_comm, ← weaklyParetoEfficient_iff (Ω := N ∩ Ω),
    weaklyParetoEfficient_iff_not_exists]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨mem_of_mem_nhds hN, hx⟩, h⟩⟩

/-- Global weak Pareto efficiency implies local weak Pareto efficiency. -/
theorem weaklyParetoEfficient.locallyWeaklyParetoEfficient
    (h : weaklyParetoEfficient Ω f xStar) : locallyWeaklyParetoEfficient Ω f xStar :=
  Multiobjective.IsWeaklyEfficient.isLocallyWeaklyEfficient h

/-- On `[NeZero m]`, local Pareto efficiency implies local weak Pareto efficiency. -/
theorem locallyParetoEfficient.locallyWeaklyParetoEfficient [NeZero m]
    (h : locallyParetoEfficient Ω f xStar) : locallyWeaklyParetoEfficient Ω f xStar :=
  Multiobjective.IsLocallyEfficient.isLocallyWeaklyEfficient h

end EfficiencyAPI
end EfficiencyDefs

/-! ### Constrained Pareto criticality and first-order necessity -/

section ParetoCriticality

variable {n m : ℕ}

/-- Constrained Pareto criticality on `Ω` for gradient maps `g`: `x ∈ Ω` and no feasible
direction `y - x` (`y ∈ Ω`) yields `⟪g i x, y - x⟫_ℝ < 0` for all `i : Fin m`. -/
def paretoCriticalOn (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Prop := x ∈ Ω ∧ ∀ y ∈ Ω, ∃ i : Fin m, 0 ≤ ⟪g i x, y - x⟫_ℝ

/-- Definitional equality for `paretoCriticalOn`. -/
theorem paretoCriticalOn_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    paretoCriticalOn Ω g x = (x ∈ Ω ∧ ∀ y ∈ Ω, ∃ i : Fin m, 0 ≤ ⟪g i x, y - x⟫_ℝ) := rfl

section CriticalityAPI
variable {Ω : Set (EuclideanSpace ℝ (Fin n))} {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
  {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {x xStar : EuclideanSpace ℝ (Fin n)}

/-- Characterization of `paretoCriticalOn`. -/
@[simp, grind =] theorem paretoCriticalOn_iff :
    paretoCriticalOn Ω g x ↔ x ∈ Ω ∧ ∀ y ∈ Ω, ∃ i : Fin m, 0 ≤ ⟪g i x, y - x⟫_ℝ := Iff.rfl

/-- Feasibility projection for `paretoCriticalOn`. -/
theorem paretoCriticalOn.mem (h : paretoCriticalOn Ω g x) : x ∈ Ω := h.1

/-- Nonexistence of a feasible strict common-descent point characterization. -/
theorem paretoCriticalOn_iff_not_exists_lt :
    paretoCriticalOn Ω g x ↔ x ∈ Ω ∧ ¬ ∃ y ∈ Ω, ∀ i : Fin m, ⟪g i x, y - x⟫_ℝ < 0 := by
  simp only [paretoCriticalOn_iff, not_exists, not_and, not_forall, not_lt]

/-- Disjointness characterization of constrained Pareto criticality (`{z | ∀ i, z i < 0}` is
disjoint from the Jacobian image of `Ω - x`). -/
theorem paretoCriticalOn_iff_disjoint :
    paretoCriticalOn Ω g x ↔ x ∈ Ω ∧ Disjoint {z : Fin m → ℝ | ∀ i, z i < 0}
      {z | ∃ y ∈ Ω, ∀ i, z i = ⟪g i x, y - x⟫_ℝ} := by
  rw [paretoCriticalOn_iff_not_exists_lt, and_congr_right_iff]; intro _
  rw [Set.disjoint_left]
  exact ⟨fun h z hz ⟨y, hy, hzy⟩ ↦ h ⟨y, hy, fun i ↦ hzy i ▸ hz i⟩,
    fun h ⟨y, hy, hlt⟩ ↦ h hlt ⟨y, hy, fun _ ↦ rfl⟩⟩

/-- Empty-intersection form of `paretoCriticalOn_iff_disjoint`. -/
theorem paretoCriticalOn_iff_inter_eq_empty :
    paretoCriticalOn Ω g x ↔ x ∈ Ω ∧ ({z : Fin m → ℝ | ∀ i, z i < 0} ∩
      {z | ∃ y ∈ Ω, ∀ i, z i = ⟪g i x, y - x⟫_ℝ}) = ∅ := by
  rw [paretoCriticalOn_iff_disjoint, Set.disjoint_iff_inter_eq_empty]

/-- **First-order necessary condition for constrained local weak Pareto efficiency**: if `Ω` is
convex, `xStar` is locally weakly Pareto efficient on `Ω` for `f`, and each `f i` has gradient
`g i xStar` at `xStar`, then `paretoCriticalOn Ω g xStar`. -/
theorem paretoCriticalOn_of_isLocallyWeaklyEfficient (hΩ : Convex ℝ Ω)
    (hloc : Multiobjective.IsLocallyWeaklyEfficient Ω (fun x i ↦ f i x) xStar)
    (hf : ∀ i, HasFDerivAt (f i) (innerSL ℝ (g i xStar)) xStar) :
    paretoCriticalOn Ω g xStar := by
  obtain ⟨hxStar, N, hN, hWN⟩ := hloc
  refine ⟨hxStar, fun y hy ↦ ?_⟩
  by_contra hall; push Not at hall
  let d := y - xStar
  have hpath : HasDerivAt (fun t : ℝ ↦ xStar + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add xStar
  have hev_i : ∀ i : Fin m, ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), f i (xStar + t • d) < f i xStar :=
    fun i ↦ by
      have hf0 : HasFDerivAt (f i) (innerSL ℝ (g i xStar)) (xStar + (0 : ℝ) • d) := by
        simpa only [zero_smul, add_zero] using hf i
      have hcomp : HasDerivAt (fun t : ℝ ↦ f i (xStar + t • d)) ⟪g i xStar, d⟫_ℝ 0 := by
        simpa only [Function.comp_def, innerSL_apply_apply] using hf0.comp_hasDerivAt 0 hpath
      have hneg : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t⁻¹ * (f i (xStar + t • d) - f i xStar) < 0 := by
        simpa [smul_eq_mul] using hcomp.tendsto_slope_zero_right.eventually (Iio_mem_nhds (hall i))
      filter_upwards [hneg, self_mem_nhdsWithin] with t ht_neg ht_pos
      have : f i (xStar + t • d) - f i xStar < 0 := by
        nlinarith [inv_pos.mpr ht_pos, mul_inv_cancel₀ ht_pos.ne']
      linarith
  have htend0 : Tendsto (fun t : ℝ ↦ xStar + t • d) (𝓝 0) (𝓝 xStar) := by
    simpa using
      ((by fun_prop : Continuous fun t : ℝ ↦ xStar + t • d).continuousAt (x := (0 : ℝ))).tendsto
  have hIoo : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t, ⟨ht0, ht1⟩, htN, htlt⟩ := (hIoo.and
    (((htend0.mono_left nhdsWithin_le_nhds).eventually hN).and
      (Filter.eventually_all.mpr hev_i))).exists
  have hmem_Ω : xStar + t • d ∈ Ω :=
    (show (1 - t) • xStar + t • y = xStar + t • d by dsimp only [d]; module) ▸
      hΩ hxStar hy (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
  exact hWN.not_stronglyDominates ⟨hmem_Ω, htN⟩ htlt

/-- First-order necessary condition for constrained local Pareto efficiency on `[NeZero m]`. -/
theorem paretoCriticalOn_of_isLocallyEfficient [NeZero m] (hΩ : Convex ℝ Ω)
    (hloc : Multiobjective.IsLocallyEfficient Ω (fun x i ↦ f i x) xStar)
    (hf : ∀ i, HasFDerivAt (f i) (innerSL ℝ (g i xStar)) xStar) : paretoCriticalOn Ω g xStar :=
  paretoCriticalOn_of_isLocallyWeaklyEfficient hΩ hloc.isLocallyWeaklyEfficient hf

/-- First-order necessary condition for constrained global weak Pareto efficiency. -/
theorem paretoCriticalOn_of_isWeaklyEfficient (hΩ : Convex ℝ Ω)
    (hW : Multiobjective.IsWeaklyEfficient Ω (fun x i ↦ f i x) xStar)
    (hf : ∀ i, HasFDerivAt (f i) (innerSL ℝ (g i xStar)) xStar) : paretoCriticalOn Ω g xStar :=
  paretoCriticalOn_of_isLocallyWeaklyEfficient hΩ hW.isLocallyWeaklyEfficient hf

/-- First-order necessary condition for constrained global Pareto efficiency on `[NeZero m]`. -/
theorem paretoCriticalOn_of_isEfficient [NeZero m] (hΩ : Convex ℝ Ω)
    (hE : Multiobjective.IsEfficient Ω (fun x i ↦ f i x) xStar)
    (hf : ∀ i, HasFDerivAt (f i) (innerSL ℝ (g i xStar)) xStar) : paretoCriticalOn Ω g xStar :=
  paretoCriticalOn_of_isLocallyEfficient hΩ hE.isLocallyEfficient hf

/-- Unconstrained single-criterion collapse over `[Unique (Fin m)]`: `paretoCriticalOn Set.univ g x`
is equivalent to `g default x = 0`. -/
theorem paretoCriticalOn_univ_unique_iff [Unique (Fin m)] :
    paretoCriticalOn Set.univ g x ↔ g default x = 0 := by
  refine ⟨fun h ↦ ?_, fun hg ↦ ⟨Set.mem_univ x, fun y _ ↦ ⟨default, by rw [hg, inner_zero_left]⟩⟩⟩
  obtain ⟨i, hi⟩ := h.2 (x - g default x) (Set.mem_univ _)
  rw [Unique.eq_default i, sub_sub_cancel_left, inner_neg_right, real_inner_self_eq_norm_sq] at hi
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))

/-- On `Ω = Set.univ` with `[NeZero m]` and Fréchet gradients `g i x`, `paretoCriticalOn` is
equivalent to `Multiobjective.IsParetoCritical (fun y i ↦ f i y) x`. -/
theorem paretoCriticalOn_univ_iff_isParetoCritical [NeZero m]
    (hf : ∀ i, HasFDerivAt (f i) (innerSL ℝ (g i x)) x) :
    paretoCriticalOn Set.univ g x ↔ Multiobjective.IsParetoCritical (fun y i ↦ f i y) x := by
  have hconv : ∀ i : Fin m, ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
      (fun d ↦ ⟪g i x, d⟫_ℝ) := fun i ↦ ⟨convex_univ, fun u _ v _ a b _ _ _ ↦ by
    simp only [inner_add_right, real_inner_smul_right, smul_eq_mul, le_rfl]⟩
  have heq_fderiv : ∀ i : Fin m, fderiv ℝ (f i) x = innerSL ℝ (g i x) := fun i ↦ (hf i).fderiv
  have heq_sub :
      (x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) ∧
        ¬ ∃ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))), ∀ i : Fin m, ⟪g i x, y - x⟫_ℝ < 0) ↔
        ¬ ∃ d ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))), ∀ i : Fin m, ⟪g i x, d⟫_ℝ < 0 :=
    ⟨fun ⟨_, h⟩ ⟨d, _, hd⟩ ↦ h ⟨x + d, Set.mem_univ _, fun i ↦ by simpa using hd i⟩,
      fun h ↦ ⟨Set.mem_univ _, fun ⟨y, _, hy⟩ ↦ h ⟨y - x, Set.mem_univ _, hy⟩⟩⟩
  rw [paretoCriticalOn_iff_not_exists_lt, heq_sub,
    Multiobjective.not_exists_lt_iff_exists_nonneg_sum_one_nonneg convex_univ hconv,
    Multiobjective.isParetoCritical_iff]
  refine exists_congr fun w ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun hn ↦ ?_, ?_⟩
  · ext d
    simp only [sum_apply, smul_apply, zero_apply, smul_eq_mul, heq_fderiv, innerSL_apply_apply]
    have hpos := hn d (Set.mem_univ d); have hneg := hn (-d) (Set.mem_univ (-d))
    simp only [inner_neg_right, mul_neg, Finset.sum_neg_distrib] at hneg; linarith
  · intro hsum d _
    have h0 := DFunLike.congr_fun hsum d
    simp only [sum_apply, smul_apply, zero_apply, smul_eq_mul, heq_fderiv, innerSL_apply_apply]
      at h0
    linarith

end CriticalityAPI

/-- Unconstrained single-objective (`m = 1`) collapse: `paretoCriticalOn Set.univ g x` is
equivalent to `g 0 x = 0`. -/
theorem paretoCriticalOn_univ_fin_one_iff
    {g : Fin 1 → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} : paretoCriticalOn Set.univ g x ↔ g 0 x = 0 :=
  paretoCriticalOn_univ_unique_iff

/-- Single-objective (`m = 1`) equivalence between `Multiobjective.IsParetoCritical` and
`g 0 x = 0`. -/
theorem isParetoCritical_fin_one_iff
    {f : Fin 1 → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin 1 → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ∀ i, HasFDerivAt (f i) (innerSL ℝ (g i x)) x) :
    Multiobjective.IsParetoCritical (fun y i ↦ f i y) x ↔ g 0 x = 0 := by
  rw [← paretoCriticalOn_univ_iff_isParetoCritical hf, paretoCriticalOn_univ_fin_one_iff]

end ParetoCriticality

/-! ### Constrained steepest-descent subproblem and direction (Lemma 2.5) -/

section SteepestDescentSubproblem

variable {n m : ℕ} [NeZero m]

/-- The constrained multiobjective steepest-descent subproblem objective
`d ↦ max_i ⟪g i x, d⟫_ℝ + (1 / 2) * ‖d‖ ^ 2`. -/
noncomputable def subproblemObj
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x d : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪g i x, d⟫_ℝ) + (1 / 2 : ℝ) * ‖d‖ ^ 2

/-- Definitional equality for `subproblemObj`. -/
theorem subproblemObj_def (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x d : EuclideanSpace ℝ (Fin n)) :
    subproblemObj g x d =
      (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪g i x, d⟫_ℝ) + (1 / 2 : ℝ) * ‖d‖ ^ 2 := rfl

/-- The constrained multiobjective steepest-descent direction `s(x)` solving
`min_{d ∈ Ω - x} subproblemObj g x d` (defaulting to `0` when no constrained minimizer exists). -/
noncomputable def constrainedSteepestDir (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  @dite (EuclideanSpace ℝ (Fin n))
    (∃ d, x + d ∈ Ω ∧ IsMinOn (subproblemObj g x) {d' | x + d' ∈ Ω} d)
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

section SubproblemAPI

variable {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {x d : EuclideanSpace ℝ (Fin n)}

/-- Evaluation lemma for `subproblemObj`. -/
@[simp, grind =] theorem subproblemObj_apply
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x d : EuclideanSpace ℝ (Fin n)) :
    subproblemObj g x d =
      (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪g i x, d⟫_ℝ) + (1 / 2 : ℝ) * ‖d‖ ^ 2 := rfl

/-- Identification of `subproblemObj g x d` with `Multiobjective.steepestDescentSubObj`. -/
theorem subproblemObj_eq_steepestDescentSubObj
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x d : EuclideanSpace ℝ (Fin n)) :
    subproblemObj g x d = Multiobjective.steepestDescentSubObj (fun i ↦ g i x) d := by
  rw [subproblemObj_apply, Multiobjective.steepestDescentSubObj_apply]

/-- `subproblemObj` vanishes at `d = 0`. -/
theorem subproblemObj_zero
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : subproblemObj g x 0 = 0 := by
  simp [subproblemObj_apply]

/-- `subproblemObj g x` is `1`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_subproblemObj
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : StrongConvexOn Set.univ 1 (subproblemObj g x) := by
  rw [strongConvexOn_iff_convex]
  have hsub : (fun d : EuclideanSpace ℝ (Fin n) ↦ subproblemObj g x d - 1 / 2 * ‖d‖ ^ 2) =
      fun d ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪g i x, d⟫_ℝ := by
    ext d; simp [subproblemObj_apply]
  rw [hsub]
  refine ⟨convex_univ, fun d₁ _ d₂ _ a b ha hb _ ↦ Finset.sup'_le _ _ fun i _ ↦ ?_⟩
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, smul_eq_mul, smul_eq_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ ⟪g j x, d₁⟫_ℝ) (Finset.mem_univ i)) ha)
    (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ ⟪g j x, d₂⟫_ℝ) (Finset.mem_univ i)) hb)

/-- `subproblemObj g x` is globally continuous. -/
theorem continuous_subproblemObj (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Continuous (subproblemObj g x) :=
  continuousOn_univ.mp
    (((strongConvexOn_subproblemObj g x).convexOn (fun _ ↦ by positivity)).continuousOn
      isOpen_univ)

private lemma isClosed_shift (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsClosed Ω)
    (x : EuclideanSpace ℝ (Fin n)) : IsClosed {d : EuclideanSpace ℝ (Fin n) | x + d ∈ Ω} :=
  hΩ.preimage (continuous_const.add continuous_id)

private lemma convex_shift (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : Convex ℝ Ω)
    (x : EuclideanSpace ℝ (Fin n)) : Convex ℝ {d : EuclideanSpace ℝ (Fin n) | x + d ∈ Ω} := by
  intro d₁ hd₁ d₂ hd₂ a b ha hb hab
  have heq : a • (x + d₁) + b • (x + d₂) = x + (a • d₁ + b • d₂) := by
    calc a • (x + d₁) + b • (x + d₂) = (a + b) • x + (a • d₁ + b • d₂) := by module
      _ = x + (a • d₁ + b • d₂) := by rw [hab, one_smul]
  change x + (a • d₁ + b • d₂) ∈ Ω
  exact heq ▸ hΩ hd₁ hd₂ ha hb hab

private lemma subproblemObj_add_half_norm_sub_sq_le_of_isMinOn
    {x dStar d : EuclideanSpace ℝ (Fin n)} (hΩ_conv : Convex ℝ Ω)
    (hdStar : x + dStar ∈ Ω) (hd : x + d ∈ Ω)
    (hmin : IsMinOn (subproblemObj g x) {d' | x + d' ∈ Ω} dStar) :
    subproblemObj g x dStar + (1 / 2 : ℝ) * ‖d - dStar‖ ^ 2 ≤ subproblemObj g x d := by
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      (1 - t) * ((1 / 2 : ℝ) * ‖d - dStar‖ ^ 2) ≤
        subproblemObj g x d - subproblemObj g x dStar := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hmem : (1 - t) • dStar + t • d ∈ {d' | x + d' ∈ Ω} :=
      convex_shift Ω hΩ_conv x hdStar hd (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hmin_t : subproblemObj g x dStar ≤ subproblemObj g x ((1 - t) • dStar + t • d) :=
      hmin hmem
    have hsc := (strongConvexOn_subproblemObj g x).2 (Set.mem_univ dStar) (Set.mem_univ d)
      (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul, norm_sub_rev dStar d] at hsc
    exact le_of_mul_le_mul_left (by linarith :
      t * ((1 - t) * ((1 / 2 : ℝ) * ‖d - dStar‖ ^ 2)) ≤
        t * (subproblemObj g x d - subproblemObj g x dStar)) ht.1
  linarith [le_of_tendsto ((by fun_prop : Continuous fun t : ℝ ↦
    (1 - t) * ((1 / 2 : ℝ) * ‖d - dStar‖ ^ 2)).continuousWithinAt :
    Tendsto _ (𝓝[>] (0 : ℝ)) (𝓝 ((1 - 0) * ((1 / 2 : ℝ) * ‖d - dStar‖ ^ 2)))) hev]

/-- Existence and uniqueness of the minimizer of `subproblemObj g x` on `{d | x + d ∈ Ω}` when
`Ω` is nonempty, closed, and convex. -/
theorem existsUnique_isMinOn_subproblemObj (hΩ_ne : Ω.Nonempty) (hΩ_closed : IsClosed Ω)
    (hΩ_conv : Convex ℝ Ω) (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃! d, x + d ∈ Ω ∧ IsMinOn (subproblemObj g x) {d' | x + d' ∈ Ω} d := by
  obtain ⟨y₀, hy₀⟩ := hΩ_ne
  let d₀ := y₀ - x
  have hd₀ : x + d₀ ∈ Ω := by simpa [d₀, add_sub_cancel] using hy₀
  let c := subproblemObj g x d₀
  let S := {d | x + d ∈ Ω} ∩ {d | subproblemObj g x d ≤ c}
  have hmem₀ : d₀ ∈ S := ⟨hd₀, show subproblemObj g x d₀ ≤ c from le_rfl⟩
  have hS_comp : IsCompact S :=
    (PaperLib.Optimization.FirstOrder.isCompact_sublevel_of_strongConvexOn zero_lt_one
      (strongConvexOn_subproblemObj g x) c).of_isClosed_subset
      ((isClosed_shift Ω hΩ_closed x).inter (isClosed_Iic.preimage (continuous_subproblemObj g x)))
      Set.inter_subset_right
  obtain ⟨dStar, hdStar_mem, hdStar_min⟩ :=
    hS_comp.exists_isMinOn ⟨d₀, hmem₀⟩ (continuous_subproblemObj g x).continuousOn
  have hmin : IsMinOn (subproblemObj g x) {d' | x + d' ∈ Ω} dStar := fun d hd ↦
    if hdc : subproblemObj g x d ≤ c then hdStar_min ⟨hd, hdc⟩
    else (hdStar_min hmem₀).trans (lt_of_not_ge hdc).le
  refine ⟨dStar, ⟨hdStar_mem.1, hmin⟩, fun d ⟨hd, hd_min⟩ ↦ ?_⟩
  have hq := subproblemObj_add_half_norm_sub_sq_le_of_isMinOn hΩ_conv hdStar_mem.1 hd hmin
  have hle : subproblemObj g x d ≤ subproblemObj g x dStar := hd_min hdStar_mem.1
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (by linarith : ‖d - dStar‖ ^ 2 ≤ 0) (sq_nonneg _))))

/-- Feasibility of `x + constrainedSteepestDir Ω g x ∈ Ω`. -/
theorem constrainedSteepestDir_add_mem (hΩ_ne : Ω.Nonempty) (hΩ_closed : IsClosed Ω)
    (hΩ_conv : Convex ℝ Ω) (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : x + constrainedSteepestDir Ω g x ∈ Ω := by
  have hex : ∃ d, x + d ∈ Ω ∧ IsMinOn (subproblemObj g x) {d' | x + d' ∈ Ω} d :=
    let ⟨d, hd, _⟩ := existsUnique_isMinOn_subproblemObj hΩ_ne hΩ_closed hΩ_conv g x; ⟨d, hd⟩
  simpa only [constrainedSteepestDir, hex, ↓reduceDIte] using hex.choose_spec.1

/-- Optimality of `constrainedSteepestDir Ω g x` for `subproblemObj g x` on `{d | x + d ∈ Ω}`. -/
theorem isMinOn_constrainedSteepestDir (hΩ_ne : Ω.Nonempty) (hΩ_closed : IsClosed Ω)
    (hΩ_conv : Convex ℝ Ω) (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (subproblemObj g x) {d | x + d ∈ Ω} (constrainedSteepestDir Ω g x) := by
  have hex : ∃ d, x + d ∈ Ω ∧ IsMinOn (subproblemObj g x) {d' | x + d' ∈ Ω} d :=
    let ⟨d, hd, _⟩ := existsUnique_isMinOn_subproblemObj hΩ_ne hΩ_closed hΩ_conv g x; ⟨d, hd⟩
  simpa only [constrainedSteepestDir, hex, ↓reduceDIte] using hex.choose_spec.2

/-- Uniqueness of the constrained steepest-descent minimizer on `{d | x + d ∈ Ω}`. -/
theorem constrainedSteepestDir_unique (hΩ_ne : Ω.Nonempty) (hΩ_closed : IsClosed Ω)
    (hΩ_conv : Convex ℝ Ω) (hd : x + d ∈ Ω)
    (hmin : IsMinOn (subproblemObj g x) {d' | x + d' ∈ Ω} d) :
    d = constrainedSteepestDir Ω g x := by
  obtain ⟨dStar, _, huniq⟩ := existsUnique_isMinOn_subproblemObj hΩ_ne hΩ_closed hΩ_conv g x
  exact (huniq d ⟨hd, hmin⟩).trans (huniq (constrainedSteepestDir Ω g x)
    ⟨constrainedSteepestDir_add_mem hΩ_ne hΩ_closed hΩ_conv g x,
      isMinOn_constrainedSteepestDir hΩ_ne hΩ_closed hΩ_conv g x⟩).symm

/-- Characterization of `d = constrainedSteepestDir Ω g x` via constrained minimization. -/
theorem eq_constrainedSteepestDir_iff (hΩ_ne : Ω.Nonempty) (hΩ_closed : IsClosed Ω)
    (hΩ_conv : Convex ℝ Ω) :
    d = constrainedSteepestDir Ω g x ↔
      x + d ∈ Ω ∧ IsMinOn (subproblemObj g x) {d' | x + d' ∈ Ω} d :=
  ⟨fun h ↦ h ▸ ⟨constrainedSteepestDir_add_mem hΩ_ne hΩ_closed hΩ_conv g x,
      isMinOn_constrainedSteepestDir hΩ_ne hΩ_closed hΩ_conv g x⟩,
    fun ⟨hd, hmin⟩ ↦ constrainedSteepestDir_unique hΩ_ne hΩ_closed hΩ_conv hd hmin⟩

/-- `1`-strong-convexity quadratic growth bound around `constrainedSteepestDir Ω g x`. -/
theorem subproblemObj_add_half_norm_sub_sq_le (hΩ_ne : Ω.Nonempty) (hΩ_closed : IsClosed Ω)
    (hΩ_conv : Convex ℝ Ω) (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hd : x + d ∈ Ω) :
    subproblemObj g x (constrainedSteepestDir Ω g x) +
        (1 / 2 : ℝ) * ‖d - constrainedSteepestDir Ω g x‖ ^ 2 ≤ subproblemObj g x d :=
  subproblemObj_add_half_norm_sub_sq_le_of_isMinOn hΩ_conv
    (constrainedSteepestDir_add_mem hΩ_ne hΩ_closed hΩ_conv g x) hd
    (isMinOn_constrainedSteepestDir hΩ_ne hΩ_closed hΩ_conv g x)

/-- On `Ω = Set.univ`, `constrainedSteepestDir Set.univ g x` coincides with
`Multiobjective.steepestDescentDir (fun i ↦ g i x)`. -/
theorem constrainedSteepestDir_univ_eq
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    constrainedSteepestDir Set.univ g x = Multiobjective.steepestDescentDir (fun i ↦ g i x) := by
  symm
  refine constrainedSteepestDir_unique Set.univ_nonempty isClosed_univ convex_univ
    (Set.mem_univ _) fun d _ ↦ ?_
  simpa only [subproblemObj_eq_steepestDescentSubObj] using
    Multiobjective.isMinOn_steepestDescentSubObj (fun i ↦ g i x) (Set.mem_univ d)

/-! ### Criticality characterizations and descent bounds (Lemma 2.5(b)-(c)) -/

/-- Directional derivative bound `⟪g i x, s(x)⟫_ℝ ≤ -‖s(x)‖ ^ 2` for `x ∈ Ω`. -/
theorem inner_constrainedSteepestDir_le_neg_norm_sq (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hx : x ∈ Ω) (i : Fin m) :
    ⟪g i x, constrainedSteepestDir Ω g x⟫_ℝ ≤ -‖constrainedSteepestDir Ω g x‖ ^ 2 := by
  have hq := subproblemObj_add_half_norm_sub_sq_le ⟨x, hx⟩ hΩ_closed hΩ_conv g
    (by simpa using hx : x + 0 ∈ Ω)
  rw [subproblemObj_zero] at hq
  simp only [zero_sub, norm_neg, subproblemObj_apply] at hq
  have hle := Finset.le_sup' (fun j ↦ ⟪g j x, constrainedSteepestDir Ω g x⟫_ℝ) (Finset.mem_univ i)
  linarith

/-- Maximum directional derivative bound `max_i ⟪g i x, s(x)⟫_ℝ ≤ -‖s(x)‖ ^ 2` for `x ∈ Ω`. -/
theorem sup'_inner_constrainedSteepestDir_le_neg_norm_sq (hΩ_closed : IsClosed Ω)
    (hΩ_conv : Convex ℝ Ω) (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hx : x ∈ Ω) :
    (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪g i x, constrainedSteepestDir Ω g x⟫_ℝ) ≤
      -‖constrainedSteepestDir Ω g x‖ ^ 2 :=
  Finset.sup'_le _ _ fun i _ ↦ inner_constrainedSteepestDir_le_neg_norm_sq hΩ_closed hΩ_conv g hx i

/-- Nonpositivity of the optimal subproblem value `subproblemObj g x (s(x)) ≤ 0` for `x ∈ Ω`. -/
theorem subproblemObj_constrainedSteepestDir_nonpos (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hx : x ∈ Ω) :
    subproblemObj g x (constrainedSteepestDir Ω g x) ≤ 0 := by
  simpa using isMinOn_constrainedSteepestDir ⟨x, hx⟩ hΩ_closed hΩ_conv g x
    (by simpa using hx : x + 0 ∈ Ω)

/-- Vanishing equivalence `subproblemObj g x (s(x)) = 0 ↔ s(x) = 0` for `x ∈ Ω`. -/
theorem subproblemObj_constrainedSteepestDir_eq_zero_iff (hΩ_closed : IsClosed Ω)
    (hΩ_conv : Convex ℝ Ω) (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hx : x ∈ Ω) :
    subproblemObj g x (constrainedSteepestDir Ω g x) = 0 ↔
      constrainedSteepestDir Ω g x = 0 := by
  refine ⟨fun heq ↦ ?_, fun h0 ↦ by rw [h0, subproblemObj_zero]⟩
  have hq := subproblemObj_add_half_norm_sub_sq_le ⟨x, hx⟩ hΩ_closed hΩ_conv g
    (by simpa using hx : x + 0 ∈ Ω)
  rw [heq, subproblemObj_zero, zero_sub, norm_neg, zero_add] at hq
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))

/-- For `x ∈ Ω`, `x` is Pareto critical (`paretoCriticalOn Ω g x`) if and only if
`constrainedSteepestDir Ω g x = 0`. -/
theorem paretoCriticalOn_iff_constrainedSteepestDir_eq_zero (hΩ_closed : IsClosed Ω)
    (hΩ_conv : Convex ℝ Ω) (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hx : x ∈ Ω) : paretoCriticalOn Ω g x ↔ constrainedSteepestDir Ω g x = 0 := by
  constructor
  · intro hcrit
    obtain ⟨i₀, hi₀⟩ := hcrit.2 _ (constrainedSteepestDir_add_mem ⟨x, hx⟩ hΩ_closed hΩ_conv g x)
    rw [add_sub_cancel_left] at hi₀
    have hle := inner_constrainedSteepestDir_le_neg_norm_sq hΩ_closed hΩ_conv g hx i₀
    have hnorm : ‖constrainedSteepestDir Ω g x‖ ^ 2 ≤ 0 := by linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm (sq_nonneg _)))
  · intro hs0
    refine ⟨hx, fun y hy ↦ ?_⟩
    by_contra hall; push Not at hall
    let d : EuclideanSpace ℝ (Fin n) := y - x
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪g i x, d⟫_ℝ
    have hM_neg : M < 0 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hall i
    let t : ℝ := min (1 / 2 : ℝ) ((-M) / (‖d‖ ^ 2 + 1))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (neg_pos.mpr hM_neg) (by positivity))
    have ht_lt_one : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hmem : x + t • d ∈ Ω := by
      have heq : (1 - t) • x + t • y = x + t • d := by dsimp only [d]; module
      exact heq ▸ hΩ_conv hx hy (sub_nonneg.mpr ht_lt_one.le) ht_pos.le (sub_add_cancel 1 t)
    have hmin : 0 ≤ subproblemObj g x (t • d) := by
      simpa [hs0] using isMinOn_constrainedSteepestDir ⟨x, hx⟩ hΩ_closed hΩ_conv g x hmem
    have hsup : (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪g i x, t • d⟫_ℝ) = t * M := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun i _ ↦ ?_
        rw [real_inner_smul_right]
        exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ ⟪g j x, d⟫_ℝ) (Finset.mem_univ i))
          ht_pos.le
      · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i ↦ ⟪g i x, d⟫_ℝ
        have hle := Finset.le_sup' (fun i ↦ ⟪g i x, t • d⟫_ℝ) (Finset.mem_univ i₀)
        rw [real_inner_smul_right, ← hi₀] at hle; exact hle
    have hobj : subproblemObj g x (t • d) = t * (M + (1 / 2 : ℝ) * t * ‖d‖ ^ 2) := by
      rw [subproblemObj_apply, hsup, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow]; ring
    have h1 : t * (‖d‖ ^ 2 + 1) ≤ -M :=
      (le_div_iff₀ (by positivity : 0 < ‖d‖ ^ 2 + 1)).mp (min_le_right _ _)
    have hval_neg : subproblemObj g x (t • d) < 0 :=
      hobj ▸ mul_neg_of_pos_of_neg ht_pos (by nlinarith)
    linarith

/-- Non-critical points `x ∈ Ω` have nonzero steepest-descent direction. -/
theorem constrainedSteepestDir_ne_zero_of_not_paretoCriticalOn (hΩ_closed : IsClosed Ω)
    (hΩ_conv : Convex ℝ Ω) (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hx : x ∈ Ω) (hnot : ¬ paretoCriticalOn Ω g x) : constrainedSteepestDir Ω g x ≠ 0 :=
  fun h0 ↦ hnot
    ((paretoCriticalOn_iff_constrainedSteepestDir_eq_zero hΩ_closed hΩ_conv g hx).mpr h0)

/-- Non-critical points `x ∈ Ω` achieve strictly negative subproblem value. -/
theorem subproblemObj_constrainedSteepestDir_lt_zero (hΩ_closed : IsClosed Ω)
    (hΩ_conv : Convex ℝ Ω) (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hx : x ∈ Ω) (hnot : ¬ paretoCriticalOn Ω g x) :
    subproblemObj g x (constrainedSteepestDir Ω g x) < 0 :=
  lt_of_le_of_ne (subproblemObj_constrainedSteepestDir_nonpos hΩ_closed hΩ_conv g hx) fun heq ↦
    constrainedSteepestDir_ne_zero_of_not_paretoCriticalOn hΩ_closed hΩ_conv g hx hnot
      ((subproblemObj_constrainedSteepestDir_eq_zero_iff hΩ_closed hΩ_conv g hx).mp heq)

/-- At non-critical points `x ∈ Ω`, `constrainedSteepestDir Ω g x` is a strict common descent
direction across all objectives. -/
theorem inner_constrainedSteepestDir_lt_zero (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hx : x ∈ Ω)
    (hnot : ¬ paretoCriticalOn Ω g x) (i : Fin m) :
    ⟪g i x, constrainedSteepestDir Ω g x⟫_ℝ < 0 := by
  have hne := constrainedSteepestDir_ne_zero_of_not_paretoCriticalOn hΩ_closed hΩ_conv g hx hnot
  have hsq : 0 < ‖constrainedSteepestDir Ω g x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  exact lt_of_le_of_lt (inner_constrainedSteepestDir_le_neg_norm_sq hΩ_closed hΩ_conv g hx i)
    (neg_lt_zero.mpr hsq)

/-! ### Continuity of the steepest-descent direction (Lemma 2.5(d)) -/

private lemma sup'_inner_sub_le {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₁ x₂ u₁ u₂ : EuclideanSpace ℝ (Fin n)} (M η₂ : ℝ)
    (hM : ∀ i, ‖g i x₂‖ ≤ M) (hη₂ : ∀ i, ‖g i x₁ - g i x₂‖ ≤ η₂) :
    (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪g i x₁, u₁⟫_ℝ) -
        (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪g i x₂, u₂⟫_ℝ) ≤
      η₂ * ‖u₁‖ + M * ‖u₁ - u₂‖ := by
  rw [sub_le_iff_le_add]
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  have hsplit : ⟪g i x₁, u₁⟫_ℝ =
      ⟪g i x₂, u₂⟫_ℝ + ⟪g i x₁ - g i x₂, u₁⟫_ℝ + ⟪g i x₂, u₁ - u₂⟫_ℝ := by
    rw [inner_sub_left, inner_sub_right]; ring
  have h1 := Finset.le_sup' (fun j ↦ ⟪g j x₂, u₂⟫_ℝ) (Finset.mem_univ i)
  have h2 : ⟪g i x₁ - g i x₂, u₁⟫_ℝ ≤ η₂ * ‖u₁‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hη₂ i) (norm_nonneg _))
  have h3 : ⟪g i x₂, u₁ - u₂⟫_ℝ ≤ M * ‖u₁ - u₂‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM i) (norm_nonneg _))
  linarith

private lemma tendsto_constrainedSteepestDir_of_tendsto (hΩ_ne : Ω.Nonempty)
    (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    {x₀ : EuclideanSpace ℝ (Fin n)} {l : Filter (EuclideanSpace ℝ (Fin n))}
    (hl_id : Tendsto id l (𝓝 x₀)) (hl_g : ∀ i : Fin m, Tendsto (g i) l (𝓝 (g i x₀))) :
    Tendsto (constrainedSteepestDir Ω g) l (𝓝 (constrainedSteepestDir Ω g x₀)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let y₀ := x₀ + constrainedSteepestDir Ω g x₀
  have hy₀_mem : y₀ ∈ Ω := constrainedSteepestDir_add_mem hΩ_ne hΩ_closed hΩ_conv g x₀
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖g i x₀‖
  have hM_nn : 0 ≤ M :=
    (norm_nonneg _).trans (Finset.le_sup' (fun i ↦ ‖g i x₀‖) (Finset.mem_univ (0 : Fin m)))
  let ε' := ε / 2; have hε' : 0 < ε' := half_pos hε
  let η₁ := min (ε' / 4) (ε' ^ 2 / (8 * (M + 1)))
  let η₂ := min 1 (min (ε' / 4) (ε' ^ 2 / (8 * (‖y₀ - x₀‖ + 1))))
  have hη₁ : 0 < η₁ := lt_min (by positivity) (by positivity)
  have hη₂ : 0 < η₂ := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hx_ev : ∀ᶠ x in l, ‖x - x₀‖ < η₁ :=
    (hl_id.eventually (Metric.ball_mem_nhds x₀ hη₁)).mono fun x hx ↦ by
      simpa [dist_eq_norm] using hx
  have hg_ev : ∀ᶠ x in l, ∀ i : Fin m, ‖g i x - g i x₀‖ < η₂ := Filter.eventually_all.mpr fun i ↦
    ((hl_g i).eventually (Metric.ball_mem_nhds (g i x₀) hη₂)).mono fun x hx ↦ by
      simpa [dist_eq_norm] using hx
  filter_upwards [hx_ev, hg_ev] with x hx_norm hg_norm
  let y := x + constrainedSteepestDir Ω g x
  have hy_mem : y ∈ Ω := constrainedSteepestDir_add_mem hΩ_ne hΩ_closed hΩ_conv g x
  have hq₁ := subproblemObj_add_half_norm_sub_sq_le hΩ_ne hΩ_closed hΩ_conv g
    (x := x₀) (d := y - x₀) (by simpa [add_sub_cancel] using hy_mem)
  have hq₂ := subproblemObj_add_half_norm_sub_sq_le hΩ_ne hΩ_closed hΩ_conv g
    (x := x) (d := y₀ - x) (by simpa [add_sub_cancel] using hy₀_mem)
  rw [show (y - x₀) - constrainedSteepestDir Ω g x₀ = y - y₀ by dsimp only [y₀]; abel,
    show constrainedSteepestDir Ω g x₀ = y₀ - x₀ by dsimp only [y₀]; abel] at hq₁
  rw [show (y₀ - x) - constrainedSteepestDir Ω g x = -(y - y₀) by dsimp only [y]; abel,
    norm_neg, show constrainedSteepestDir Ω g x = y - x by dsimp only [y]; abel] at hq₂
  have hMx₀ : ∀ i : Fin m, ‖g i x₀‖ ≤ M := fun i ↦
    Finset.le_sup' (fun j ↦ ‖g j x₀‖) (Finset.mem_univ i)
  have hMx : ∀ i : Fin m, ‖g i x‖ ≤ M + η₂ := fun i ↦ by
    have htri := norm_add_le (g i x₀) (g i x - g i x₀); rw [add_sub_cancel] at htri
    linarith [hMx₀ i, (hg_norm i).le]
  have hS₁ := sup'_inner_sub_le (g := g) (x₁ := x₀) (x₂ := x) (u₁ := y - x₀) (u₂ := y - x)
    (M + η₂) η₂ hMx (fun i ↦ by rw [norm_sub_rev]; exact (hg_norm i).le)
  have hS₂ := sup'_inner_sub_le (g := g) (x₁ := x) (x₂ := x₀) (u₁ := y₀ - x) (u₂ := y₀ - x₀)
    M η₂ hMx₀ fun i ↦ (hg_norm i).le
  rw [show (y - x₀) - (y - x) = x - x₀ by abel] at hS₁
  rw [show (y₀ - x) - (y₀ - x₀) = x₀ - x by abel, norm_sub_rev x₀ x] at hS₂
  have htri_y : ‖y - x₀‖ ≤ ‖y - y₀‖ + ‖y₀ - x₀‖ :=
    by simpa [sub_add_sub_cancel] using norm_add_le (y - y₀) (y₀ - x₀)
  have htri_y0 : ‖y₀ - x‖ ≤ ‖y₀ - x₀‖ + ‖x - x₀‖ :=
    by simpa [sub_add_sub_cancel, norm_sub_rev] using norm_add_le (y₀ - x₀) (x₀ - x)
  have hquad_alg : (1 / 2 : ℝ) * (‖y - x₀‖ ^ 2 - ‖y - x‖ ^ 2 + ‖y₀ - x‖ ^ 2 - ‖y₀ - x₀‖ ^ 2) =
      ⟪y - y₀, x - x₀⟫_ℝ := by
    rw [norm_sub_sq_real y x₀, norm_sub_sq_real y x, norm_sub_sq_real y₀ x,
      norm_sub_sq_real y₀ x₀, inner_sub_left, inner_sub_right, inner_sub_right]; ring
  have hquad_le : ‖y - y₀‖ ^ 2 ≤
      (η₂ + ‖x - x₀‖) * ‖y - y₀‖ + (2 * η₂ * ‖y₀ - x₀‖ + 2 * (M + η₂) * ‖x - x₀‖) := by
    have hsum := add_le_add hq₁ hq₂; simp only [subproblemObj_apply] at hsum
    have hinner := real_inner_le_norm (y - y₀) (x - x₀)
    nlinarith [hη₂.le]
  have hη₂_le' : η₂ ≤ ε' / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hx_le' : ‖x - x₀‖ < ε' / 4 := hx_norm.trans_le (min_le_left _ _)
  have hA_lt : η₂ + ‖x - x₀‖ < ε' / 2 := by linarith
  have hB_lt : 2 * η₂ * ‖y₀ - x₀‖ + 2 * (M + η₂) * ‖x - x₀‖ < ε' ^ 2 / 2 := by
    have hη₂_le1 : η₂ ≤ 1 := min_le_left _ _
    have hmul₁ : η₂ * (8 * (‖y₀ - x₀‖ + 1)) ≤ ε' ^ 2 :=
      (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
    have hmul₂ : ‖x - x₀‖ * (8 * (M + 1)) < ε' ^ 2 :=
      (lt_div_iff₀ (by positivity)).mp (hx_norm.trans_le (min_le_right _ _))
    have h1 : 2 * η₂ * ‖y₀ - x₀‖ ≤ ε' ^ 2 / 4 := by nlinarith [norm_nonneg (y₀ - x₀)]
    have hMη : 2 * (M + η₂) * ‖x - x₀‖ ≤ 2 * (M + 1) * ‖x - x₀‖ := by gcongr
    nlinarith
  have hy_lt : ‖y - y₀‖ < ε' := by
    by_contra hy_ge; push Not at hy_ge
    have h1 := mul_lt_mul_of_pos_right hA_lt (hε'.trans_le hy_ge)
    nlinarith
  have htri : ‖constrainedSteepestDir Ω g x - constrainedSteepestDir Ω g x₀‖ ≤
      ‖y - y₀‖ + ‖x - x₀‖ :=
    (norm_add_le (y - y₀) (x₀ - x)).trans' (by
      rw [show constrainedSteepestDir Ω g x - constrainedSteepestDir Ω g x₀ =
        (y - y₀) + (x₀ - x) by dsimp only [y, y₀]; abel]) |>.trans (by rw [norm_sub_rev x₀ x])
  rw [dist_eq_norm]; dsimp only [ε'] at hy_lt hx_le'; linarith

/-- Continuity within `Ω` of `x ↦ constrainedSteepestDir Ω g x`. -/
theorem continuousWithinAt_constrainedSteepestDir (hΩ_ne : Ω.Nonempty) (hΩ_closed : IsClosed Ω)
    (hΩ_conv : Convex ℝ Ω) (hg : ∀ i, ContinuousWithinAt (g i) Ω x) :
    ContinuousWithinAt (constrainedSteepestDir Ω g) Ω x :=
  tendsto_constrainedSteepestDir_of_tendsto hΩ_ne hΩ_closed hΩ_conv
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) (fun i ↦ (hg i).tendsto)

/-- Continuity on `Ω` of `x ↦ constrainedSteepestDir Ω g x`. -/
theorem continuousOn_constrainedSteepestDir (hΩ_ne : Ω.Nonempty) (hΩ_closed : IsClosed Ω)
    (hΩ_conv : Convex ℝ Ω) (hg : ∀ i, ContinuousOn (g i) Ω) :
    ContinuousOn (constrainedSteepestDir Ω g) Ω := fun x hx ↦
  continuousWithinAt_constrainedSteepestDir hΩ_ne hΩ_closed hΩ_conv (fun i ↦ hg i x hx)

/-- Continuity at `x` of `x ↦ constrainedSteepestDir Ω g x`. -/
theorem continuousAt_constrainedSteepestDir (hΩ_ne : Ω.Nonempty) (hΩ_closed : IsClosed Ω)
    (hΩ_conv : Convex ℝ Ω) (hg : ∀ i, ContinuousAt (g i) x) :
    ContinuousAt (constrainedSteepestDir Ω g) x :=
  tendsto_constrainedSteepestDir_of_tendsto hΩ_ne hΩ_closed hΩ_conv tendsto_id
    (fun i ↦ (hg i).tendsto)

/-- Global continuity of `x ↦ constrainedSteepestDir Ω g x`. -/
theorem continuous_constrainedSteepestDir (hΩ_ne : Ω.Nonempty) (hΩ_closed : IsClosed Ω)
    (hΩ_conv : Convex ℝ Ω) (hg : ∀ i, Continuous (g i)) :
    Continuous (constrainedSteepestDir Ω g) :=
  continuous_iff_continuousAt.mpr fun _ ↦
    continuousAt_constrainedSteepestDir hΩ_ne hΩ_closed hΩ_conv fun i ↦ (hg i).continuousAt

end SubproblemAPI
end SteepestDescentSubproblem

/-! ### `ε`-approximate Pareto criticality and Cocchi et al. comparison (Def 2.6, eqs (5)-(8)) -/

section EpsParetoCritical

variable {n m : ℕ} [NeZero m]

/-- A point `x` is `ε`-approximate Pareto critical on `Ω` for `g` if `x ∈ Ω` and
`‖constrainedSteepestDir Ω g x‖ ≤ ε`. -/
def IsEpsParetoCritical (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Prop := x ∈ Ω ∧ ‖constrainedSteepestDir Ω g x‖ ≤ ε

/-- Definitional equality for `IsEpsParetoCritical`. -/
theorem isEpsParetoCritical_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsEpsParetoCritical Ω g ε x = (x ∈ Ω ∧ ‖constrainedSteepestDir Ω g x‖ ≤ ε) := rfl

section EpsAPI
variable {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {ε ε₁ ε₂ : ℝ} {x : EuclideanSpace ℝ (Fin n)}

/-- Characterization of `IsEpsParetoCritical`. -/
@[simp, grind =] theorem isEpsParetoCritical_iff :
    IsEpsParetoCritical Ω g ε x ↔ x ∈ Ω ∧ ‖constrainedSteepestDir Ω g x‖ ≤ ε := Iff.rfl

/-- Feasibility projection for `IsEpsParetoCritical`. -/
theorem IsEpsParetoCritical.mem (h : IsEpsParetoCritical Ω g ε x) : x ∈ Ω := h.1

/-- Norm-bound projection for `IsEpsParetoCritical`. -/
theorem IsEpsParetoCritical.norm_le (h : IsEpsParetoCritical Ω g ε x) :
    ‖constrainedSteepestDir Ω g x‖ ≤ ε := h.2

/-- Monotonicity of `IsEpsParetoCritical` in the tolerance `ε`. -/
theorem IsEpsParetoCritical.mono (hε : ε₁ ≤ ε₂) (h : IsEpsParetoCritical Ω g ε₁ x) :
    IsEpsParetoCritical Ω g ε₂ x := ⟨h.1, h.2.trans hε⟩

/-- `0`-approximate Pareto criticality coincides with exact Pareto criticality on closed convex
`Ω`. -/
theorem isEpsParetoCritical_zero_iff (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω) :
    IsEpsParetoCritical Ω g 0 x ↔ paretoCriticalOn Ω g x := by
  refine ⟨fun ⟨hx, hle⟩ ↦ ?_, fun hcrit ↦ ⟨hcrit.mem, ?_⟩⟩
  · rw [paretoCriticalOn_iff_constrainedSteepestDir_eq_zero hΩ_closed hΩ_conv g hx]
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  · rw [(paretoCriticalOn_iff_constrainedSteepestDir_eq_zero hΩ_closed hΩ_conv g hcrit.mem).mp
      hcrit, norm_zero]

/-- Any Pareto-critical point is `ε`-approximate Pareto critical for `ε ≥ 0`. -/
theorem IsEpsParetoCritical.of_paretoCriticalOn (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    (hε : 0 ≤ ε) (hcrit : paretoCriticalOn Ω g x) : IsEpsParetoCritical Ω g ε x :=
  ((isEpsParetoCritical_zero_iff hΩ_closed hΩ_conv).mpr hcrit).mono hε

/-- On `Ω = Set.univ`, `subproblemObj g x (s x) = -(1 / 2) * ‖s x‖ ^ 2`. -/
theorem subproblemObj_constrainedSteepestDir_univ
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    subproblemObj g x (constrainedSteepestDir Set.univ g x) =
      -(1 / 2 : ℝ) * ‖constrainedSteepestDir Set.univ g x‖ ^ 2 := by
  rw [subproblemObj_eq_steepestDescentSubObj, constrainedSteepestDir_univ_eq]
  exact Multiobjective.steepestDescentSubObj_steepestDescentDir (fun i ↦ g i x)

/-- Unconstrained identity `‖s(x)‖ ^ 2 = 2 * (-h_x(s(x)))` (Mita et al.). -/
theorem norm_sq_constrainedSteepestDir_univ_eq
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖constrainedSteepestDir Set.univ g x‖ ^ 2 =
      2 * (-subproblemObj g x (constrainedSteepestDir Set.univ g x)) := by
  rw [subproblemObj_constrainedSteepestDir_univ]; ring

private lemma bddBelow_ball_sup'_inner
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    BddBelow {v : ℝ | ∃ d : EuclideanSpace ℝ (Fin n), ‖d‖ ≤ 1 ∧
      v = Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪g i x, d⟫_ℝ} := by
  refine ⟨-‖g 0 x‖, ?_⟩
  rintro v ⟨d, hd, rfl⟩
  have h0 := Finset.le_sup' (fun i ↦ ⟪g i x, d⟫_ℝ) (Finset.mem_univ (0 : Fin m))
  have h2 : ‖g 0 x‖ * ‖d‖ ≤ ‖g 0 x‖ := by
    simpa using mul_le_mul_of_nonneg_left hd (norm_nonneg (g 0 x))
  linarith [(abs_le.mp (abs_real_inner_le_norm (g 0 x) d)).1]

/-- Upper bound `min_{‖d‖ ≤ 1} max_i ⟪g i x, d⟫_ℝ ≤ -‖s(x)‖ / 2` for `Ω = Set.univ`. -/
theorem sInf_sup'_inner_le_neg_half_norm_steepestDescentDir
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    sInf {v : ℝ | ∃ d : EuclideanSpace ℝ (Fin n), ‖d‖ ≤ 1 ∧
        v = Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪g i x, d⟫_ℝ} ≤
      -(‖Multiobjective.steepestDescentDir (fun i ↦ g i x)‖ / 2) := by
  let s := Multiobjective.steepestDescentDir (fun i ↦ g i x)
  have hbdd := bddBelow_ball_sup'_inner g x
  by_cases hs : s = 0
  · exact le_trans (csInf_le hbdd (show (0 : ℝ) ∈ _ from ⟨0, by simp, by simp⟩)) (by simp [s, hs])
  · have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs
    let d := (‖s‖⁻¹) • s
    have hd_norm : ‖d‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_cancel₀ hs_pos.ne']
    have hcsInf := csInf_le hbdd ⟨d, hd_norm, rfl⟩
    have hsup_d : (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪g i x, d⟫_ℝ) =
        ‖s‖⁻¹ * (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪g i x, s⟫_ℝ) := by
      apply le_antisymm
      · exact Finset.sup'_le _ _ fun i _ ↦ by
          rw [show d = ‖s‖⁻¹ • s from rfl, real_inner_smul_right]
          exact mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun j ↦ ⟪g j x, s⟫_ℝ) (Finset.mem_univ i)) (inv_nonneg.mpr hs_pos.le)
      · obtain ⟨i₀, _, hi₀⟩ :=
          Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i ↦ ⟪g i x, s⟫_ℝ
        have hle := Finset.le_sup' (fun i ↦ ⟪g i x, d⟫_ℝ) (Finset.mem_univ i₀)
        rw [show d = ‖s‖⁻¹ • s from rfl, real_inner_smul_right, ← hi₀] at hle; exact hle
    have hdiv : ‖s‖⁻¹ * (-‖s‖ ^ 2) = -‖s‖ := by field_simp [hs_pos.ne']
    rw [hsup_d, Multiobjective.sup'_inner_steepestDescentDir (fun i ↦ g i x), hdiv] at hcsInf
    linarith

/-- Comparison bound with Cocchi et al. on `Ω = Set.univ`. -/
theorem norm_steepestDescentDir_le_two_mul_neg_sInf
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖Multiobjective.steepestDescentDir (fun i ↦ g i x)‖ ≤
      2 * (-sInf {v : ℝ | ∃ d : EuclideanSpace ℝ (Fin n), ‖d‖ ≤ 1 ∧
        v = Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪g i x, d⟫_ℝ}) := by
  linarith [sInf_sup'_inner_le_neg_half_norm_steepestDescentDir g x]

/-- Constrained-notation version of `norm_steepestDescentDir_le_two_mul_neg_sInf` at `Set.univ`. -/
theorem norm_constrainedSteepestDir_univ_le_two_mul_neg_sInf
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖constrainedSteepestDir Set.univ g x‖ ≤
      2 * (-sInf {v : ℝ | ∃ d : EuclideanSpace ℝ (Fin n), ‖d‖ ≤ 1 ∧
        v = Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪g i x, d⟫_ℝ}) := by
  rw [constrainedSteepestDir_univ_eq]; exact norm_steepestDescentDir_le_two_mul_neg_sInf g x

/-- If `x` is `ε`-approximate Pareto critical in the sense of Cocchi et al. on `Set.univ`, then
`‖constrainedSteepestDir Set.univ g x‖ ≤ 2 * ε`. -/
theorem norm_constrainedSteepestDir_univ_le_two_mul_of_cocchi
    (hcocchi : ∀ d : EuclideanSpace ℝ (Fin n), ‖d‖ ≤ 1 →
      -ε ≤ Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪g i x, d⟫_ℝ) :
    ‖constrainedSteepestDir Set.univ g x‖ ≤ 2 * ε := by
  have hle_sInf : -ε ≤ sInf {v : ℝ | ∃ d : EuclideanSpace ℝ (Fin n), ‖d‖ ≤ 1 ∧
      v = Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪g i x, d⟫_ℝ} :=
    le_csInf ⟨0, 0, by simp, by simp⟩ fun _ ⟨d, hd, hEq⟩ ↦ hEq ▸ hcocchi d hd
  linarith [norm_constrainedSteepestDir_univ_le_two_mul_neg_sInf g x]

/-- Cocchi et al. `ε`-criticality on `Set.univ` implies `IsEpsParetoCritical Set.univ g (2*ε)`. -/
theorem isEpsParetoCritical_univ_two_mul_of_cocchi
    (hcocchi : ∀ d : EuclideanSpace ℝ (Fin n), ‖d‖ ≤ 1 →
      -ε ≤ Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪g i x, d⟫_ℝ) :
    IsEpsParetoCritical Set.univ g (2 * ε) x :=
  ⟨Set.mem_univ x, norm_constrainedSteepestDir_univ_le_two_mul_of_cocchi hcocchi⟩

end EpsAPI
end EpsParetoCritical

/-! ### Non-degenerate `n = 2, m = 2` constrained criticality witnesses -/

section Witnesses

private lemma inner_eucl2 (u v : EuclideanSpace ℝ (Fin 2)) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, mul_comm]

/-- Non-degenerate boundary witness on the nonnegative quadrant in `EuclideanSpace ℝ (Fin 2)`
with `m = 2`: `x = 0` is constrained Pareto critical for `g = ![(1, 1), (1, 2)]`, while `x = 0`
is not unconstrained Pareto critical. -/
theorem constrained_boundary_critical_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1}
    let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun i _ ↦ if i = 0 then WithLp.toLp 2 ![(1 : ℝ), 1] else WithLp.toLp 2 ![(1 : ℝ), 2]
    paretoCriticalOn Ω g 0 ∧ constrainedSteepestDir Ω g 0 = 0 ∧
      ¬ paretoCriticalOn Set.univ g 0 ∧ constrainedSteepestDir Set.univ g 0 ≠ 0 := by
  intro Ω g
  have hΩ_closed : IsClosed Ω := by
    simpa [Ω, Set.ofPred_and] using
      (isClosed_le continuous_const (EuclideanSpace.proj 0).continuous).inter
        (isClosed_le continuous_const (EuclideanSpace.proj 1).continuous)
  have hΩ_conv : Convex ℝ Ω := fun _ hx _ hy _ _ ha hb _ ↦
    ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
      add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)⟩
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Ω := ⟨le_rfl, le_rfl⟩
  have hcrit : paretoCriticalOn Ω g 0 := ⟨h0_mem, fun y hy ↦ ⟨0, by
    rw [sub_zero, inner_eucl2, show (g 0 0) 0 = 1 by simp [g], show (g 0 0) 1 = 1 by simp [g]]
    linarith [hy.1, hy.2]⟩⟩
  have hnot : ¬ paretoCriticalOn Set.univ g 0 := fun h ↦ by
    obtain ⟨i, hi⟩ := h.2 (WithLp.toLp 2 ![(-1 : ℝ), 0]) (Set.mem_univ _)
    rw [sub_zero, inner_eucl2] at hi; fin_cases i <;> simp [g] at hi <;> linarith
  exact ⟨hcrit, (paretoCriticalOn_iff_constrainedSteepestDir_eq_zero
      hΩ_closed hΩ_conv g h0_mem).mp hcrit,
    hnot, constrainedSteepestDir_ne_zero_of_not_paretoCriticalOn isClosed_univ convex_univ g
      (Set.mem_univ _) hnot⟩

end Witnesses

end Papers.arxiv_2411_09466
