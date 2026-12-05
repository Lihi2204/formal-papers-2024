module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Lampariello, Simone Sagratella,
   Valerio Giuseppe Sasso, Vladimir Shikhman, "Scalarization via utility functions in
   multi-objective optimization", arXiv:2401.13831, https://arxiv.org/abs/2401.13831. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.ProperEfficiency
public import Papers.arxiv_2401_13831.CES
public import Papers.arxiv_2401_13831.Defs
public import Papers.arxiv_2401_13831.Framework

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# CES Scalarization: Solvability, Uniqueness, Pareto Recovery, and Compromise Programming

Formalization of the scalarized problem results in Section 3.3 of
Lampariello–Sagratella–Sasso–Shikhman (`arXiv:2401.13831`) for the CES utility `uCES α κ ρ`
defined in `Papers/arxiv_2401_13831/CES.lean`, covering solvability, feasibility, Slater
interiority, objective uniqueness, Pareto recovery, inverse scalarization
for `ρ < 0` and `0 < ρ ≤ 1`, and the
compromise programming equivalence under standard Lean axioms.

## Main declarations (in `Papers.arxiv_2401_13831`)

- Solvability, feasibility, and Slater interiority:
  `exists_isScalarOpt_uCES`, `mem_disagFeasibleSet_of_isScalarOpt_uCES`,
  `isSlaterPoint_of_isScalarOpt_uCES`.
- Objective uniqueness and Pareto recovery:
  `apply_eq_of_isScalarOpt_uCES_of_pos_rho`, `apply_eq_of_isScalarOpt_uCES_of_neg_rho`,
  `isWeaklyEfficient_of_isScalarOpt_uCES`, `isEfficient_of_isScalarOpt_uCES_of_pos_rho`,
  `isEfficient_of_isScalarOpt_uCES_of_neg_rho`.
- Inverse scalarization:
  `exists_nonneg_weights_isScalarOpt_uCES_of_isWeaklyEfficient_of_neg`,
  `exists_pos_weights_isScalarOpt_uCES_of_isGeoffrionProperlyEfficient_of_neg`,
  `exists_pos_weights_isScalarOpt_uCES_of_isGeoffrionProperlyEfficient_of_pos`,
  `exists_nonneg_weights_isScalarOpt_uCES_of_isWeaklyEfficient_of_pos`.
- Compromise programming:
  `compromiseObj`, `compromiseObj_def`, `compromiseObj_apply`, `compromiseObj_nonneg`,
  `compromiseObj_pos_of_mem_slaterSet`, `convexOn_compromise_component`,
  `convexOn_compromiseObj`, `uCESVal_neg_eq_inv_compromiseObj`,
  `isScalarOpt_uCES_iff_isMinOn_compromise`.

## Source correspondence

- `main3.tex` (`arXiv:2401.13831`, Section 3.3, lines 962–1193):
  `\eqref{eq:sobjutil-ces}`, objective uniqueness, Pareto recovery, and `\label{rem:compr}`.

## Formalization Notes

- `\label{prop:sol-ces}` (iii) and Pareto recovery (ii) for `ρ < 0` omit
  `SatisfiesDisagSlater K f a`, which is needed to force solutions into `posOrthant ι`.
- The Section 3.3 objective-uniqueness proposition omits `SatisfiesDisagSlater K f a` (when
  `ρ < 0`) and falsely includes `ρ = 1` (linear CES does not yield unique objective vectors even
  for `κ ∈ (0, 1)`).
- `\label{thm:w-ces-neg}` (ii) and `\label{thm:w-ces-pos}` (i) assume only `IsEfficient` rather
  than `Multiobjective.IsGeoffrionProperlyEfficient`; moreover `\label{thm:w-ces-pos}` (i)
  requires `ρ = 1 ∨ IsSlaterPoint K f a xHat` because for `0 < ρ < 1`, boundary points
  `f_j(xHat) = a_j` have vertical tangents in `-(a_j - f_j(x))^ρ` and need not maximize any
  strictly weighted `uCES`.
-/

public section

namespace Papers.arxiv_2401_13831

open Filter Set Topology

/-! ### Solvability, uniqueness, and Pareto recovery -/

section CESScalarization

variable {E ι : Type*} [Fintype ι]

/-- Under closedness of `K`, continuity of `f · j` on `K`, nonemptiness and boundedness of
`disagFeasibleSet K f a`, `∀ j, 0 ≤ α j`, `0 < κ`, and `ρ ≠ 0`, the CES scalarized problem
admits a solution (`\label{prop:sol-ces}` (i)). -/
theorem exists_isScalarOpt_uCES [NormedAddCommGroup E] [ProperSpace E] {K : Set E}
    {f : E → ι → ℝ} {a α : ι → ℝ} {κ ρ : ℝ} (hK : IsClosed K)
    (hf : ∀ j, ContinuousOn (fun x ↦ f x j) K)
    (hbdd : Bornology.IsBounded (disagFeasibleSet K f a))
    (hne : (disagFeasibleSet K f a).Nonempty) (hα : ∀ j, 0 ≤ α j) (hκ : 0 < κ) (hρ0 : ρ ≠ 0) :
    ∃ xStar : E, IsScalarOpt K (scalarObj (uCES α κ ρ) a f) xStar :=
  exists_isScalarOpt hK hf hbdd hne (hasNonnegOrthantDom_uCES α κ ρ)
    (continuousOnDom_uCES hα hκ hρ0)

/-- Solutions of the CES scalarized problem belong to `disagFeasibleSet K f a` when
`disagFeasibleSet K f a` is nonempty (`\label{prop:sol-ces}` (ii)). -/
theorem mem_disagFeasibleSet_of_isScalarOpt_uCES {K : Set E} {f : E → ι → ℝ} {a α : ι → ℝ}
    (κ ρ : ℝ) (hne : (disagFeasibleSet K f a).Nonempty) {xStar : E}
    (hopt : IsScalarOpt K (scalarObj (uCES α κ ρ) a f) xStar) :
    xStar ∈ disagFeasibleSet K f a :=
  mem_disagFeasibleSet_of_isScalarOpt (hasNonnegOrthantDom_uCES α κ ρ) hne hopt

/-- Under `∀ j, 0 < α j`, `ρ < 0`, and `SatisfiesDisagSlater K f a`, every solution of the CES
scalarized problem is a Slater point (`\label{prop:sol-ces}` (iii)). -/
theorem isSlaterPoint_of_isScalarOpt_uCES {K : Set E} {f : E → ι → ℝ} {a α : ι → ℝ}
    (κ : ℝ) {ρ : ℝ} (hα : ∀ j, 0 < α j) (hρ : ρ < 0) (hsl : SatisfiesDisagSlater K f a)
    {xStar : E} (hopt : IsScalarOpt K (scalarObj (uCES α κ ρ) a f) xStar) :
    IsSlaterPoint K f a xStar := by
  rcases isEmpty_or_nonempty ι with hEmpty | _
  · exact isSlaterPoint_iff.mpr ⟨hopt.mem, fun j ↦ (hEmpty.false j).elim⟩
  · exact isSlaterPoint_of_isScalarOpt_of_isBarrier (isBarrierUtility_uCES hα κ hρ) hsl hopt

/-- Objective uniqueness for the CES scalarized problem when `0 < ρ < 1` and `0 < κ < 1`
(Section 3.3, objective uniqueness proposition for positive `ρ < 1`). -/
theorem apply_eq_of_isScalarOpt_uCES_of_pos_rho [AddCommMonoid E] [Module ℝ E] {K : Set E}
    {f : E → ι → ℝ} {a α : ι → ℝ} {κ ρ : ℝ} (hK : Convex ℝ K)
    (hf : ∀ j, ConvexOn ℝ K (fun x ↦ f x j)) (hα : ∀ j, 0 < α j) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hne : (disagFeasibleSet K f a).Nonempty) {xHat xTilde : E}
    (hxHat : IsScalarOpt K (scalarObj (uCES α κ ρ) a f) xHat)
    (hxTilde : IsScalarOpt K (scalarObj (uCES α κ ρ) a f) xTilde) : f xHat = f xTilde :=
  apply_eq_of_isScalarOpt hK hf (hasNonnegOrthantDom_uCES α κ ρ)
    (isUtilityMonoOn_uCES (fun j ↦ (hα j).le) hκ0 hρ0.ne')
    (isStrictConcaveUtilityOn_uCES_nonnegOrthant hα hκ0 hκ1 hρ0 hρ1) hne hxHat hxTilde

/-- Objective uniqueness for the CES scalarized problem when `ρ < 0`, `0 < κ < 1`, and
`SatisfiesDisagSlater K f a` (Section 3.3, objective uniqueness proposition for negative `ρ`). -/
theorem apply_eq_of_isScalarOpt_uCES_of_neg_rho [AddCommMonoid E] [Module ℝ E] {K : Set E}
    {f : E → ι → ℝ} {a α : ι → ℝ} {κ ρ : ℝ} (hK : Convex ℝ K)
    (hf : ∀ j, ConvexOn ℝ K (fun x ↦ f x j)) (hα : ∀ j, 0 < α j) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hρ : ρ < 0) (hsl : SatisfiesDisagSlater K f a) {xHat xTilde : E}
    (hxHat : IsScalarOpt K (scalarObj (uCES α κ ρ) a f) xHat)
    (hxTilde : IsScalarOpt K (scalarObj (uCES α κ ρ) a f) xTilde) : f xHat = f xTilde := by
  rcases isEmpty_or_nonempty ι with hEmpty | _
  · ext j; exact (hEmpty.false j).elim
  · have hmono_pos : IsUtilityMonoOn (uCES α κ ρ) (posOrthant ι) :=
      isUtilityMonoOn_iff.mpr fun y hy δ hδ hyd ↦
        (isUtilityMonoOn_iff.mp (isUtilityMonoOn_uCES (fun j ↦ (hα j).le) hκ0 hρ.ne)) y
          (posOrthant_subset_nonnegOrthant ι hy) δ hδ (posOrthant_subset_nonnegOrthant ι hyd)
    exact apply_eq_of_isScalarOpt_of_isSlaterPoint hK hf (hasNonnegOrthantDom_uCES α κ ρ)
      hmono_pos (isStrictConcaveUtilityOn_uCES_posOrthant hα hκ0 hκ1 hρ) hxHat hxTilde
      (isSlaterPoint_of_isScalarOpt_uCES κ hα hρ hsl hxHat)
      (isSlaterPoint_of_isScalarOpt_uCES κ hα hρ hsl hxTilde)

/-- Under `∀ j, 0 ≤ α j`, `∃ jBar, 0 < α jBar`, `0 < κ`, and `ρ ≠ 0`, every solution of the CES
scalarized problem is weakly Pareto optimal (Section 3.3, Pareto recovery (i)). -/
theorem isWeaklyEfficient_of_isScalarOpt_uCES {K : Set E} {f : E → ι → ℝ} {a α : ι → ℝ}
    {κ ρ : ℝ} (hα : ∀ j, 0 ≤ α j) (hpos : ∃ jBar, 0 < α jBar) (hκ : 0 < κ) (hρ0 : ρ ≠ 0)
    (hne : (disagFeasibleSet K f a).Nonempty) {xStar : E}
    (hopt : IsScalarOpt K (scalarObj (uCES α κ ρ) a f) xStar) :
    Multiobjective.IsWeaklyEfficient K f xStar :=
  isWeaklyEfficient_of_isScalarOpt (hasNonnegOrthantDom_uCES α κ ρ)
    (isUtilityWeaklyStrictMonoOn_uCES hα hpos hκ hρ0) hne hopt

/-- Under `∀ j, 0 < α j`, `0 < κ`, and `0 < ρ`, every solution of the CES scalarized problem is
Pareto optimal (Section 3.3, Pareto recovery (ii) for `ρ > 0`). -/
theorem isEfficient_of_isScalarOpt_uCES_of_pos_rho {K : Set E} {f : E → ι → ℝ} {a α : ι → ℝ}
    {κ ρ : ℝ} (hα : ∀ j, 0 < α j) (hκ : 0 < κ) (hρ : 0 < ρ)
    (hne : (disagFeasibleSet K f a).Nonempty) {xStar : E}
    (hopt : IsScalarOpt K (scalarObj (uCES α κ ρ) a f) xStar) :
    Multiobjective.IsEfficient K f xStar :=
  isEfficient_of_isScalarOpt (hasNonnegOrthantDom_uCES α κ ρ)
    (isUtilityStrictMonoOn_uCES_nonnegOrthant hα hκ hρ) hne hopt

/-- Under `∀ j, 0 < α j`, `0 < κ`, `ρ < 0`, and `SatisfiesDisagSlater K f a`, every solution of
the CES scalarized problem is Pareto optimal (Section 3.3, Pareto recovery (ii) for `ρ < 0`). -/
theorem isEfficient_of_isScalarOpt_uCES_of_neg_rho {K : Set E} {f : E → ι → ℝ} {a α : ι → ℝ}
    {κ ρ : ℝ} (hα : ∀ j, 0 < α j) (hκ : 0 < κ) (hρ : ρ < 0) (hsl : SatisfiesDisagSlater K f a)
    {xStar : E} (hopt : IsScalarOpt K (scalarObj (uCES α κ ρ) a f) xStar) :
    Multiobjective.IsEfficient K f xStar :=
  isEfficient_of_isScalarOpt_of_isSlaterPoint (isUtilityStrictMonoOn_uCES_posOrthant hα hκ hρ.ne)
    hopt (isSlaterPoint_of_isScalarOpt_uCES κ hα hρ hsl hopt)

end CESScalarization

/-! ### Inverse scalarization -/

section InverseScalarization

private lemma rpow_convexOn_Ioi_of_neg {ρ : ℝ} (hρ : ρ < 0) :
    ConvexOn ℝ (Ioi (0 : ℝ)) (fun t : ℝ ↦ t ^ ρ) :=
  MonotoneOn.convexOn_of_deriv (convex_Ioi (0 : ℝ))
    (fun _ hx ↦ (Real.continuousAt_rpow_const _ _
      (Or.inl (mem_Ioi.mp hx).ne')).continuousWithinAt)
    (fun _ hx ↦ (Real.hasDerivAt_rpow_const
      (Or.inl (mem_Ioi.mp (interior_subset hx)).ne')).differentiableAt.differentiableWithinAt)
    fun _ hx _ _ hxy ↦ by
      rw [Real.deriv_rpow_const, Real.deriv_rpow_const]
      exact mul_le_mul_of_nonpos_left
        (Real.rpow_le_rpow_of_nonpos (mem_Ioi.mp (interior_subset hx)) hxy (by linarith)) hρ.le

private lemma rpow_tangent_le_of_neg {ρ z₀ z : ℝ} (hρ : ρ < 0) (hz₀ : 0 < z₀) (hz : 0 < z) :
    z₀ ^ ρ + ρ * z₀ ^ (ρ - 1) * (z - z₀) ≤ z ^ ρ := by
  rcases lt_trichotomy z z₀ with hlt | rfl | hgt
  · have hs := (rpow_convexOn_Ioi_of_neg hρ).slope_le_of_hasDerivAt hz hz₀ hlt
      (Real.hasDerivAt_rpow_const (Or.inl hz₀.ne'))
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hlt)] at hs
    linarith
  · simp
  · have hs := (rpow_convexOn_Ioi_of_neg hρ).le_slope_of_hasDerivAt hz₀ hz hgt
      (Real.hasDerivAt_rpow_const (Or.inl hz₀.ne'))
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hgt)] at hs
    linarith

private lemma rpow_le_tangent_of_pos_le_one {ρ z₀ z : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hz₀ : 0 < z₀) (hz : 0 ≤ z) :
    z ^ ρ ≤ z₀ ^ ρ + ρ * z₀ ^ (ρ - 1) * (z - z₀) := by
  rcases lt_trichotomy z z₀ with hlt | rfl | hgt
  · have hs := (Real.concaveOn_rpow hρ0 hρ1).le_slope_of_hasDerivAt hz hz₀.le hlt
      (Real.hasDerivAt_rpow_const (Or.inl hz₀.ne'))
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at hs
    linarith
  · simp
  · have hs := (Real.concaveOn_rpow hρ0 hρ1).slope_le_of_hasDerivAt hz₀.le hz hgt
      (Real.hasDerivAt_rpow_const (Or.inl hz₀.ne'))
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hgt)] at hs
    linarith

variable {E ι : Type*} [Fintype ι]

/-- Under convexity and `SatisfiesDisagSlater K f a`, when `ρ < 0` and `0 < κ`, every feasible
weakly Pareto optimal point `xHat` solves the CES scalarized problem for suitable nonnegative,
not all zero, weights `α` (`\label{thm:w-ces-neg}` (i)). -/
theorem exists_nonneg_weights_isScalarOpt_uCES_of_isWeaklyEfficient_of_neg [AddCommMonoid E]
    [Module ℝ E] {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ} {κ ρ : ℝ} {xHat : E}
    (hK : Convex ℝ K) (hf : ∀ j, ConvexOn ℝ K (fun x ↦ f x j)) (hκ : 0 < κ) (hρ : ρ < 0)
    (hsl : SatisfiesDisagSlater K f a) (hxHat_feas : xHat ∈ disagFeasibleSet K f a)
    (hw : Multiobjective.IsWeaklyEfficient K f xHat) :
    ∃ α : ι → ℝ,
      (∀ j, 0 ≤ α j) ∧ (∃ jBar, 0 < α jBar) ∧
        IsScalarOpt K (scalarObj (uCES α κ ρ) a f) xHat := by
  classical
  let Jgt := {j : ι // f xHat j < a j}
  obtain ⟨j₀, hj₀⟩ := exists_lt_of_isWeaklyEfficient_of_slater hsl hxHat_feas hw
  have : Nonempty Jgt := ⟨⟨j₀, hj₀⟩⟩
  let Fsub : Set E := {x ∈ disagFeasibleSet K f a | ∀ j : Jgt, f x j.1 < a j.1}
  have hxHat_Fsub : xHat ∈ Fsub := ⟨hxHat_feas, fun j ↦ j.2⟩
  have hFsub_conv : Convex ℝ Fsub := by
    intro x hx y hy c₁ c₂ hc₁ hc₂ hcomb
    refine ⟨convex_disagFeasibleSet hK hf hx.1 hy.1 hc₁ hc₂ hcomb, fun j ↦ ?_⟩
    have hfj := (hf j.1).2 (disagFeasibleSet_subset hx.1) (disagFeasibleSet_subset hy.1)
      hc₁ hc₂ hcomb
    simp only [smul_eq_mul] at hfj
    rcases eq_or_lt_of_le hc₁ with rfl | hc₁'
    · rw [zero_add] at hcomb; subst hcomb; simpa using hy.2 j
    · have h1 : c₁ * f x j.1 < c₁ * a j.1 := mul_lt_mul_of_pos_left (hx.2 j) hc₁'
      have h2 : c₂ * f y j.1 ≤ c₂ * a j.1 := mul_le_mul_of_nonneg_left (hy.2 j).le hc₂
      have h3 : c₁ * a j.1 + c₂ * a j.1 = a j.1 := by linear_combination a j.1 * hcomb
      linarith
  let φ : E → Jgt → ℝ := fun x j ↦ (a j.1 - f x j.1) ^ ρ
  have hφ_conv : ∀ j : Jgt, ConvexOn ℝ Fsub (fun x ↦ φ x j) := fun j ↦ by
    refine ⟨hFsub_conv, fun x hx y hy c₁ c₂ hc₁ hc₂ hcomb ↦ ?_⟩
    have hx_pos : 0 < a j.1 - f x j.1 := sub_pos.mpr (hx.2 j)
    have hy_pos : 0 < a j.1 - f y j.1 := sub_pos.mpr (hy.2 j)
    have hcomb_pos : 0 < c₁ * (a j.1 - f x j.1) + c₂ * (a j.1 - f y j.1) := by
      rcases eq_or_lt_of_le hc₁ with rfl | hc₁'
      · rw [zero_add] at hcomb; subst hcomb; simpa using hy_pos
      · exact add_pos_of_pos_of_nonneg (mul_pos hc₁' hx_pos) (mul_nonneg hc₂ hy_pos.le)
    have hfj := (hf j.1).2 (disagFeasibleSet_subset hx.1) (disagFeasibleSet_subset hy.1)
      hc₁ hc₂ hcomb
    simp only [smul_eq_mul] at hfj
    have hgap_le : c₁ * (a j.1 - f x j.1) + c₂ * (a j.1 - f y j.1) ≤
        a j.1 - f (c₁ • x + c₂ • y) j.1 := by
      have ha : c₁ * a j.1 + c₂ * a j.1 = a j.1 := by linear_combination a j.1 * hcomb
      linarith
    have hmono := Real.rpow_le_rpow_of_nonpos hcomb_pos hgap_le hρ.le
    have hconv := (rpow_convexOn_Ioi_of_neg hρ).2 hx_pos hy_pos hc₁ hc₂ hcomb
    simp only [φ, smul_eq_mul] at hconv ⊢
    exact hmono.trans hconv
  obtain ⟨xBar, hxBarK, hxBar_lt⟩ := satisfiesDisagSlater_iff.mp hsl
  have hφ_weak : Multiobjective.IsWeaklyEfficient Fsub φ xHat := by
    refine Multiobjective.isWeaklyEfficient_iff.mpr ⟨hxHat_Fsub, fun x hxF hdom ↦ ?_⟩
    have hdom' := Multiobjective.stronglyDominates_iff.mp hdom
    have hf_lt : ∀ j : Jgt, f x j.1 < f xHat j.1 := fun j ↦ by
      have hrpow_lt : (a j.1 - f x j.1) ^ ρ < (a j.1 - f xHat j.1) ^ ρ := hdom' j
      have hdiff := (Real.rpow_lt_rpow_iff_of_neg (sub_pos.mpr (hxF.2 j))
        (sub_pos.mpr j.2) hρ).mp hrpow_lt
      linarith
    have h_ev : ∀ j : Jgt, ∀ᶠ t : ℝ in 𝓝[>] 0,
        (1 - t) * f x j.1 + t * f xBar j.1 < f xHat j.1 := fun j ↦ by
      have hc : Continuous (fun t : ℝ ↦ (1 - t) * f x j.1 + t * f xBar j.1) :=
        ((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)
      have htend : Tendsto (fun t : ℝ ↦ (1 - t) * f x j.1 + t * f xBar j.1) (𝓝[>] 0)
          (𝓝 (f x j.1)) := by
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      exact htend (Iio_mem_nhds (hf_lt j))
    obtain ⟨t, ht_j, ht_Ioo⟩ :=
      ((eventually_all.mpr h_ev).and (Ioo_mem_nhdsGT zero_lt_one)).exists
    have hxK : x ∈ K := disagFeasibleSet_subset hxF.1
    let z : E := (1 - t) • x + t • xBar
    have hzK : z ∈ K := hK hxK hxBarK (sub_nonneg.mpr ht_Ioo.2.le) ht_Ioo.1.le
      (sub_add_cancel 1 t)
    have hz_dom : Multiobjective.StronglyDominates (f z) (f xHat) :=
      Multiobjective.stronglyDominates_iff.mpr fun j ↦ by
        have hfj := (hf j).2 hxK hxBarK (sub_nonneg.mpr ht_Ioo.2.le) ht_Ioo.1.le
          (sub_add_cancel 1 t)
        simp only [smul_eq_mul] at hfj
        by_cases hj : f xHat j < a j
        · exact hfj.trans_lt (ht_j ⟨j, hj⟩)
        · have hxHat_eq : f xHat j = a j :=
            le_antisymm ((mem_disagFeasibleSet_iff.mp hxHat_feas).2 j) (not_lt.mp hj)
          have h1 : (1 - t) * f x j ≤ (1 - t) * a j :=
            mul_le_mul_of_nonneg_left ((mem_disagFeasibleSet_iff.mp hxF.1).2 j)
              (sub_nonneg.mpr ht_Ioo.2.le)
          have h2 : t * f xBar j < t * a j := mul_lt_mul_of_pos_left (hxBar_lt j) ht_Ioo.1
          linarith
    exact hw.not_stronglyDominates hzK hz_dom
  obtain ⟨_, w, hw_nn, hw_sum, hmin⟩ :=
    (Multiobjective.isWeaklyEfficient_iff_exists_nonneg_sum_one_isMinOn hFsub_conv hφ_conv).mp
      hφ_weak
  let α : ι → ℝ := fun j ↦ if hj : f xHat j < a j then w ⟨j, hj⟩ else 0
  have hα_nn : ∀ j, 0 ≤ α j := fun j ↦ by
    dsimp [α]; split_ifs with hj <;> [exact hw_nn ⟨j, hj⟩; exact le_rfl]
  have hk₀_ex : ∃ k₀ : Jgt, 0 < w k₀ := by
    by_contra hall; push Not at hall
    have hsum0 : ∑ k : Jgt, w k = 0 :=
      Finset.sum_eq_zero fun k _ ↦ le_antisymm (hall k) (hw_nn k)
    linarith
  obtain ⟨k₀, hk₀⟩ := hk₀_ex
  have hα_pos_k₀ : 0 < α k₀.1 := by
    dsimp [α]; split_ifs with h <;> [exact hk₀; exact absurd k₀.2 h]
  have hsum_eq : ∀ y : ι → ℝ, ∑ j : ι, α j * (y j) ^ ρ = ∑ k : Jgt, w k * (y k.1) ^ ρ :=
    fun y ↦ by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun j ↦ f xHat j < a j)
        (fun j ↦ α j * (y j) ^ ρ)]
      have h1 : ∑ k : Jgt, α k.1 * (y k.1) ^ ρ = ∑ k : Jgt, w k * (y k.1) ^ ρ :=
        Finset.sum_congr rfl fun k _ ↦ by
          dsimp [α]; split_ifs with h <;> [rfl; exact absurd k.2 h]
      have h2 : ∑ k : {j : ι // ¬ f xHat j < a j}, α k.1 * (y k.1) ^ ρ = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          dsimp [α]; split_ifs with h <;> [exact absurd h k.2; simp]
      rw [h1, h2, add_zero]
  refine ⟨α, hα_nn, ⟨k₀.1, hα_pos_k₀⟩, isScalarOpt_iff.mpr
    ⟨disagFeasibleSet_subset hxHat_feas, fun x hxK ↦ ?_⟩⟩
  by_cases hx_nn : a - f x ∈ nonnegOrthant ι
  · have hxHat_nn : a - f xHat ∈ nonnegOrthant ι :=
      (mem_disagFeasibleSet_iff_nonnegOrthant.mp hxHat_feas).2
    simp only [scalarObj_apply]
    rw [uCES_apply_of_mem α κ ρ hx_nn, uCES_apply_of_mem α κ ρ hxHat_nn, EReal.coe_le_coe_iff]
    have hhat_nz : ∀ j, 0 < α j → (a - f xHat) j ≠ 0 := fun j hjα ↦ by
      dsimp [α] at hjα; split_ifs at hjα with hj
      · exact (sub_pos.mpr hj).ne'
      · exact absurd hjα (lt_irrefl _)
    have hhat_sum_pos : 0 < ∑ j, α j * ((a - f xHat) j) ^ ρ := by
      rw [hsum_eq]
      have hterm : 0 < w k₀ * ((a - f xHat) k₀.1) ^ ρ :=
        mul_pos hk₀ (Real.rpow_pos_of_pos (sub_pos.mpr k₀.2) ρ)
      have hle := Finset.single_le_sum (f := fun k : Jgt ↦ w k * ((a - f xHat) k.1) ^ ρ)
        (fun k _ ↦ mul_nonneg (hw_nn k) (Real.rpow_nonneg (sub_pos.mpr k.2).le ρ))
        (Finset.mem_univ k₀)
      exact hterm.trans_le hle
    let y : ℝ → ι → ℝ := fun t j ↦ (1 - t) * (a j - f x j) + t * (a j - f xBar j)
    have h_Ioc : ∀ t ∈ Ioc (0 : ℝ) 1,
        uCESVal α κ ρ (y t) ≤ uCESVal α κ ρ (a - f xHat) := fun t ht ↦ by
      let xt : E := (1 - t) • x + t • xBar
      have hxtK : xt ∈ K := hK hxK hxBarK (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel 1 t)
      have hyt_pos : ∀ j, 0 < y t j := fun j ↦ by
        have hx_j : 0 ≤ a j - f x j := by
          simpa only [Pi.sub_apply] using mem_nonnegOrthant_iff.mp hx_nn j
        exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hx_j)
          (mul_pos ht.1 (sub_pos.mpr (hxBar_lt j)))
      have hyt_le : ∀ j, y t j ≤ a j - f xt j := fun j ↦ by
        have hfj := (hf j).2 hxK hxBarK (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel 1 t)
        simp only [smul_eq_mul] at hfj
        have ha : (1 - t) * a j + t * a j = a j := by linear_combination a j * sub_add_cancel 1 t
        dsimp [y, xt]; linarith
      have hxt_lt : ∀ j : ι, f xt j < a j := fun j ↦ by linarith [hyt_pos j, hyt_le j]
      have hxt_Fsub : xt ∈ Fsub :=
        ⟨mem_disagFeasibleSet_iff.mpr ⟨hxtK, fun j ↦ (hxt_lt j).le⟩, fun j ↦ hxt_lt j.1⟩
      have hmin_xt : ∑ k : Jgt, w k * (a k.1 - f xHat k.1) ^ ρ ≤
          ∑ k : Jgt, w k * (a k.1 - f xt k.1) ^ ρ := hmin hxt_Fsub
      have hxt_le_y : ∑ k : Jgt, w k * (a k.1 - f xt k.1) ^ ρ ≤
          ∑ k : Jgt, w k * (y t k.1) ^ ρ := Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (hyt_pos k.1) (hyt_le k.1) hρ.le) (hw_nn k)
      have hsum_le : ∑ j, α j * ((a - f xHat) j) ^ ρ ≤ ∑ j, α j * (y t j) ^ ρ := by
        rw [hsum_eq, hsum_eq]; exact hmin_xt.trans hxt_le_y
      rw [uCESVal_of_active_nonzero α κ ρ (fun j _ ↦ (hyt_pos j).ne'),
        uCESVal_of_active_nonzero α κ ρ hhat_nz]
      exact Real.rpow_le_rpow_of_nonpos hhat_sum_pos hsum_le (div_neg_of_pos_of_neg hκ hρ).le
    have hcont : ContinuousAt (fun t : ℝ ↦ y t) 0 := continuousAt_pi.mpr fun j ↦
      (((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)).continuousAt
    have hy0 : y 0 = a - f x := by ext j; simp [y]
    have htend : Tendsto (fun t : ℝ ↦ uCESVal α κ ρ (y t)) (𝓝[>] 0)
        (𝓝 (uCESVal α κ ρ (a - f x))) := by
      refine (continuousOn_uCESVal hα_nn hκ hρ.ne (a - f x) hx_nn).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
      · rw [← hy0]; exact hcont.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
        exact mem_nonnegOrthant_iff.mpr fun j ↦ by
          have hx_j : 0 ≤ a j - f x j := by
            simpa only [Pi.sub_apply] using mem_nonnegOrthant_iff.mp hx_nn j
          exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hx_j)
            (mul_nonneg ht.1.le (sub_pos.mpr (hxBar_lt j)).le)
    refine le_of_tendsto htend ?_
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    exact h_Ioc t ht
  · rw [scalarObj_apply, uCES_apply_of_notMem α κ ρ hx_nn]; exact bot_le

/-- Under convexity, when `ρ < 0` and `0 < κ`, every Geoffrion properly efficient Slater point
`xHat` solves the CES scalarized problem for strictly positive weights `α`
(`\label{thm:w-ces-neg}` (ii)). -/
theorem exists_pos_weights_isScalarOpt_uCES_of_isGeoffrionProperlyEfficient_of_neg
    [AddCommMonoid E] [Module ℝ E] {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ} {κ ρ : ℝ} {xHat : E}
    (hK : Convex ℝ K) (hf : ∀ j, ConvexOn ℝ K (fun x ↦ f x j)) (hκ : 0 < κ) (hρ : ρ < 0)
    (hsl : IsSlaterPoint K f a xHat) (hG : Multiobjective.IsGeoffrionProperlyEfficient K f xHat) :
    ∃ α : ι → ℝ, (∀ j, 0 < α j) ∧ IsScalarOpt K (scalarObj (uCES α κ ρ) a f) xHat := by
  obtain ⟨w, hw, hmin⟩ :=
    Multiobjective.exists_pos_weights_isMinOn_weightedObj_of_isGeoffrionProperlyEfficient hK hf hG
  obtain ⟨hxHatK, hxHat_lt⟩ := isSlaterPoint_iff.mp hsl
  let α : ι → ℝ := fun j ↦ w j / ((-ρ) * (a j - f xHat j) ^ (ρ - 1))
  have hα : ∀ j, 0 < α j := fun j ↦ div_pos (hw j)
    (mul_pos (neg_pos.mpr hρ) (Real.rpow_pos_of_pos (sub_pos.mpr (hxHat_lt j)) _))
  refine ⟨α, hα, isScalarOpt_iff.mpr ⟨hxHatK, fun x hxK ↦ ?_⟩⟩
  by_cases hx_nn : a - f x ∈ nonnegOrthant ι
  · have hxHat_nn : a - f xHat ∈ nonnegOrthant ι :=
      posOrthant_subset_nonnegOrthant ι (isSlaterPoint_iff_posOrthant.mp hsl).2
    simp only [scalarObj_apply]
    rw [uCES_apply_of_mem α κ ρ hx_nn, uCES_apply_of_mem α κ ρ hxHat_nn, EReal.coe_le_coe_iff]
    by_cases hex0 : ∃ j, 0 < α j ∧ (a - f x) j = 0
    · rw [uCESVal_eq_zero_of_neg_rho_of_exists α κ hρ hex0]
      exact uCESVal_nonneg (fun j ↦ (hα j).le) κ ρ hxHat_nn
    · push Not at hex0
      have hx_pos : ∀ j, 0 < a j - f x j := fun j ↦ lt_of_le_of_ne
        (by simpa only [Pi.sub_apply] using mem_nonnegOrthant_iff.mp hx_nn j)
        (Ne.symm (hex0 j (hα j)))
      rcases isEmpty_or_nonempty ι with hEmpty | _
      · rw [uCESVal_of_active_nonzero α κ ρ (fun j ↦ (hEmpty.false j).elim),
          uCESVal_of_active_nonzero α κ ρ (fun j ↦ (hEmpty.false j).elim)]
        simp
      · have hterm : ∀ j, α j * (a j - f xHat j) ^ ρ + w j * (f x j - f xHat j) ≤
            α j * (a j - f x j) ^ ρ := fun j ↦ by
          have hz₀ : 0 < a j - f xHat j := sub_pos.mpr (hxHat_lt j)
          have htang := mul_le_mul_of_nonneg_left
            (rpow_tangent_le_of_neg hρ hz₀ (hx_pos j)) (hα j).le
          have hlin : α j * (ρ * (a j - f xHat j) ^ (ρ - 1) *
              ((a j - f x j) - (a j - f xHat j))) = w j * (f x j - f xHat j) := by
            have hpow_ne : (a j - f xHat j) ^ (ρ - 1) ≠ 0 :=
              (Real.rpow_pos_of_pos hz₀ _).ne'
            dsimp [α]; field_simp [hρ.ne, hpow_ne]; ring
          linarith
        have hsum_w : 0 ≤ ∑ j, w j * (f x j - f xHat j) := by
          have hmin_le :
              Multiobjective.weightedObj w f xHat ≤ Multiobjective.weightedObj w f x := hmin hxK
          simp only [Multiobjective.weightedObj_apply] at hmin_le
          rw [show ∑ j, w j * (f x j - f xHat j) = ∑ j, w j * f x j - ∑ j, w j * f xHat j by
            simp only [mul_sub, Finset.sum_sub_distrib]]
          linarith
        have hsum_le : ∑ j, α j * ((a - f xHat) j) ^ ρ ≤ ∑ j, α j * ((a - f x) j) ^ ρ := by
          have hadd := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hterm j
          rw [Finset.sum_add_distrib] at hadd
          simpa only [Pi.sub_apply] using (le_add_of_nonneg_right hsum_w).trans hadd
        have hhat_pos : 0 < ∑ j, α j * ((a - f xHat) j) ^ ρ :=
          Finset.sum_pos (fun j _ ↦ mul_pos (hα j)
            (Real.rpow_pos_of_pos (sub_pos.mpr (hxHat_lt j)) _)) Finset.univ_nonempty
        rw [uCESVal_of_active_nonzero α κ ρ (fun j _ ↦ by
              simpa only [Pi.sub_apply] using (hx_pos j).ne'),
          uCESVal_of_active_nonzero α κ ρ (fun j _ ↦ by
            simpa only [Pi.sub_apply] using (sub_pos.mpr (hxHat_lt j)).ne')]
        exact Real.rpow_le_rpow_of_nonpos hhat_pos hsum_le (div_neg_of_pos_of_neg hκ hρ).le
  · rw [scalarObj_apply, uCES_apply_of_notMem α κ ρ hx_nn]; exact bot_le

private lemma scalarOpt_uCES_of_weightedObj_min_of_pos {K : Set E} {f : E → ι → ℝ} {a w : ι → ℝ}
    {κ ρ : ℝ} {xHat : E} (hκ : 0 < κ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hw : ∀ j, 0 ≤ w j)
    (hsl : IsSlaterPoint K f a xHat) (hmin : IsMinOn (Multiobjective.weightedObj w f) K xHat) :
    IsScalarOpt K
      (scalarObj (uCES (fun j ↦ w j / (ρ * (a j - f xHat j) ^ (ρ - 1))) κ ρ) a f) xHat := by
  obtain ⟨hxHatK, hxHat_lt⟩ := isSlaterPoint_iff.mp hsl
  let α : ι → ℝ := fun j ↦ w j / (ρ * (a j - f xHat j) ^ (ρ - 1))
  have hα_nn : ∀ j, 0 ≤ α j := fun j ↦ div_nonneg (hw j)
    (mul_pos hρ0 (Real.rpow_pos_of_pos (sub_pos.mpr (hxHat_lt j)) _)).le
  refine isScalarOpt_iff.mpr ⟨hxHatK, fun x hxK ↦ ?_⟩
  by_cases hx_nn : a - f x ∈ nonnegOrthant ι
  · have hxHat_nn : a - f xHat ∈ nonnegOrthant ι :=
      posOrthant_subset_nonnegOrthant ι (isSlaterPoint_iff_posOrthant.mp hsl).2
    simp only [scalarObj_apply]
    rw [uCES_apply_of_mem α κ ρ hx_nn, uCES_apply_of_mem α κ ρ hxHat_nn, EReal.coe_le_coe_iff,
      uCESVal_of_nonneg_rho α κ hρ0.le, uCESVal_of_nonneg_rho α κ hρ0.le]
    have hterm : ∀ j, α j * ((a - f x) j) ^ ρ ≤
        α j * (a j - f xHat j) ^ ρ + w j * (f xHat j - f x j) := fun j ↦ by
      have hz₀ : 0 < a j - f xHat j := sub_pos.mpr (hxHat_lt j)
      have hz : 0 ≤ a j - f x j := by
        simpa only [Pi.sub_apply] using mem_nonnegOrthant_iff.mp hx_nn j
      have htang := mul_le_mul_of_nonneg_left
        (rpow_le_tangent_of_pos_le_one hρ0.le hρ1 hz₀ hz) (hα_nn j)
      have hlin : α j * (ρ * (a j - f xHat j) ^ (ρ - 1) *
          ((a j - f x j) - (a j - f xHat j))) = w j * (f xHat j - f x j) := by
        have hpow_ne : (a j - f xHat j) ^ (ρ - 1) ≠ 0 := (Real.rpow_pos_of_pos hz₀ _).ne'
        dsimp [α]; field_simp [hρ0.ne', hpow_ne]; ring
      simpa only [Pi.sub_apply] using htang.trans_eq (by rw [mul_add, hlin])
    have hsum_w : ∑ j, w j * (f xHat j - f x j) ≤ 0 := by
      have hmin_le :
          Multiobjective.weightedObj w f xHat ≤ Multiobjective.weightedObj w f x := hmin hxK
      simp only [Multiobjective.weightedObj_apply] at hmin_le
      rw [show ∑ j, w j * (f xHat j - f x j) = ∑ j, w j * f xHat j - ∑ j, w j * f x j by
        simp only [mul_sub, Finset.sum_sub_distrib]]
      linarith
    have hsum_le : ∑ j, α j * ((a - f x) j) ^ ρ ≤ ∑ j, α j * ((a - f xHat) j) ^ ρ := by
      have hadd := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hterm j
      rw [Finset.sum_add_distrib] at hadd
      simpa only [Pi.sub_apply] using hadd.trans (add_le_of_nonpos_right hsum_w)
    have hx_sum_nn : 0 ≤ ∑ j, α j * ((a - f x) j) ^ ρ := Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hα_nn j) (Real.rpow_nonneg (mem_nonnegOrthant_iff.mp hx_nn j) _)
    exact Real.rpow_le_rpow hx_sum_nn hsum_le (div_pos hκ hρ0).le
  · rw [scalarObj_apply, uCES_apply_of_notMem α κ ρ hx_nn]; exact bot_le

/-- Under convexity, when `0 < ρ ≤ 1` and `0 < κ`, every Geoffrion properly efficient feasible
point `xHat` satisfying `ρ = 1 ∨ IsSlaterPoint K f a xHat` solves the CES scalarized problem for
strictly positive weights `α` (`\label{thm:w-ces-pos}` (i)). -/
theorem exists_pos_weights_isScalarOpt_uCES_of_isGeoffrionProperlyEfficient_of_pos
    [AddCommMonoid E] [Module ℝ E] {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ} {κ ρ : ℝ} {xHat : E}
    (hK : Convex ℝ K) (hf : ∀ j, ConvexOn ℝ K (fun x ↦ f x j)) (hκ : 0 < κ)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hxHat_feas : xHat ∈ disagFeasibleSet K f a)
    (hsl_or_one : ρ = 1 ∨ IsSlaterPoint K f a xHat)
    (hG : Multiobjective.IsGeoffrionProperlyEfficient K f xHat) :
    ∃ α : ι → ℝ, (∀ j, 0 < α j) ∧ IsScalarOpt K (scalarObj (uCES α κ ρ) a f) xHat := by
  obtain ⟨w, hw, hmin⟩ :=
    Multiobjective.exists_pos_weights_isMinOn_weightedObj_of_isGeoffrionProperlyEfficient hK hf hG
  rcases hsl_or_one with rfl | hsl
  · refine ⟨w, hw, isScalarOpt_iff.mpr ⟨disagFeasibleSet_subset hxHat_feas, fun x hxK ↦ ?_⟩⟩
    by_cases hx_nn : a - f x ∈ nonnegOrthant ι
    · have hxHat_nn : a - f xHat ∈ nonnegOrthant ι :=
        (mem_disagFeasibleSet_iff_nonnegOrthant.mp hxHat_feas).2
      simp only [scalarObj_apply]
      rw [uCES_apply_of_mem w κ 1 hx_nn, uCES_apply_of_mem w κ 1 hxHat_nn, EReal.coe_le_coe_iff,
        uCESVal_of_nonneg_rho w κ zero_le_one, uCESVal_of_nonneg_rho w κ zero_le_one]
      have hmin_le :
          Multiobjective.weightedObj w f xHat ≤ Multiobjective.weightedObj w f x := hmin hxK
      simp only [Multiobjective.weightedObj_apply] at hmin_le
      have hsum_le : ∑ j, w j * ((a - f x) j) ^ (1 : ℝ) ≤
          ∑ j, w j * ((a - f xHat) j) ^ (1 : ℝ) := by
        simp only [Real.rpow_one, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
        linarith
      have hx_sum_nn : 0 ≤ ∑ j, w j * ((a - f x) j) ^ (1 : ℝ) := Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hw j).le (Real.rpow_nonneg (mem_nonnegOrthant_iff.mp hx_nn j) _)
      simpa only [div_one] using Real.rpow_le_rpow hx_sum_nn hsum_le hκ.le
    · rw [scalarObj_apply, uCES_apply_of_notMem w κ 1 hx_nn]; exact bot_le
  · refine ⟨fun j ↦ w j / (ρ * (a j - f xHat j) ^ (ρ - 1)), fun j ↦ div_pos (hw j)
        (mul_pos hρ0 (Real.rpow_pos_of_pos (sub_pos.mpr ((isSlaterPoint_iff.mp hsl).2 j)) _)),
      scalarOpt_uCES_of_weightedObj_min_of_pos hκ hρ0 hρ1 (fun j ↦ (hw j).le) hsl hmin⟩

/-- Under convexity and `[Nonempty ι]`, when `0 < ρ ≤ 1` and `0 < κ`, every weakly Pareto
optimal Slater point `xHat` solves the CES scalarized problem for suitable nonnegative, not all
zero, weights `α` (`\label{thm:w-ces-pos}` (ii)). -/
theorem exists_nonneg_weights_isScalarOpt_uCES_of_isWeaklyEfficient_of_pos [AddCommMonoid E]
    [Module ℝ E] [Nonempty ι] {K : Set E} {f : E → ι → ℝ} {a : ι → ℝ} {κ ρ : ℝ} {xHat : E}
    (hK : Convex ℝ K) (hf : ∀ j, ConvexOn ℝ K (fun x ↦ f x j)) (hκ : 0 < κ)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hsl : IsSlaterPoint K f a xHat)
    (hw : Multiobjective.IsWeaklyEfficient K f xHat) :
    ∃ α : ι → ℝ,
      (∀ j, 0 ≤ α j) ∧ (∃ jBar, 0 < α jBar) ∧
        IsScalarOpt K (scalarObj (uCES α κ ρ) a f) xHat := by
  obtain ⟨_, w, hw_nn, hw_sum, hmin⟩ :=
    (Multiobjective.isWeaklyEfficient_iff_exists_nonneg_sum_one_isMinOn hK hf).mp hw
  have hjBar_ex : ∃ jBar, 0 < w jBar := by
    by_contra hall; push Not at hall
    have hsum0 : ∑ j, w j = 0 := Finset.sum_eq_zero fun j _ ↦ le_antisymm (hall j) (hw_nn j)
    linarith
  obtain ⟨jBar, hjBar⟩ := hjBar_ex
  have hden_pos : ∀ j, 0 < ρ * (a j - f xHat j) ^ (ρ - 1) := fun j ↦
    mul_pos hρ0 (Real.rpow_pos_of_pos (sub_pos.mpr ((isSlaterPoint_iff.mp hsl).2 j)) _)
  exact ⟨fun j ↦ w j / (ρ * (a j - f xHat j) ^ (ρ - 1)),
    fun j ↦ div_nonneg (hw_nn j) (hden_pos j).le,
    ⟨jBar, div_pos hjBar (hden_pos jBar)⟩,
    scalarOpt_uCES_of_weightedObj_min_of_pos hκ hρ0 hρ1 hw_nn hsl hmin⟩

end InverseScalarization

/-! ### Compromise programming connection -/

section CompromiseProgramming

/-- Under convexity of `K` and each `f · j` on `K`, the compromise objective component
`x ↦ 1 / (a j - f x j)` is convex on `slaterSet K f a`. -/
theorem convexOn_compromise_component {E ι : Type*} [AddCommMonoid E] [Module ℝ E] {K : Set E}
    {f : E → ι → ℝ} {a : ι → ℝ} (hK : Convex ℝ K) (hf : ∀ j, ConvexOn ℝ K (fun x ↦ f x j))
    (j : ι) : ConvexOn ℝ (slaterSet K f a) (fun x ↦ 1 / (a j - f x j)) := by
  refine ⟨convex_slaterSet hK hf, fun x hx y hy c₁ c₂ hc₁ hc₂ hcomb ↦ ?_⟩
  obtain ⟨hxK, hx_lt⟩ := isSlaterPoint_iff.mp (mem_slaterSet_iff.mp hx)
  obtain ⟨hyK, hy_lt⟩ := isSlaterPoint_iff.mp (mem_slaterSet_iff.mp hy)
  have hx_pos : 0 < a j - f x j := sub_pos.mpr (hx_lt j)
  have hy_pos : 0 < a j - f y j := sub_pos.mpr (hy_lt j)
  have hcomb_pos : 0 < c₁ * (a j - f x j) + c₂ * (a j - f y j) := by
    rcases eq_or_lt_of_le hc₁ with rfl | hc₁'
    · rw [zero_add] at hcomb; subst hcomb; simpa using hy_pos
    · exact add_pos_of_pos_of_nonneg (mul_pos hc₁' hx_pos) (mul_nonneg hc₂ hy_pos.le)
  have hfj := (hf j).2 hxK hyK hc₁ hc₂ hcomb
  simp only [smul_eq_mul] at hfj
  have hgap_le : c₁ * (a j - f x j) + c₂ * (a j - f y j) ≤ a j - f (c₁ • x + c₂ • y) j := by
    have ha : c₁ * a j + c₂ * a j = a j := by linear_combination a j * hcomb
    linarith
  have hinv_le : (a j - f (c₁ • x + c₂ • y) j)⁻¹ ≤ (c₁ * (a j - f x j) + c₂ * (a j - f y j))⁻¹ :=
    (inv_le_inv₀ (hcomb_pos.trans_le hgap_le) hcomb_pos).mpr hgap_le
  have hconv := (rpow_convexOn_Ioi_of_neg (by norm_num : (-1 : ℝ) < 0)).2
    hx_pos hy_pos hc₁ hc₂ hcomb
  simp only [Real.rpow_neg_one, smul_eq_mul] at hconv
  simpa only [one_div, smul_eq_mul] using hinv_le.trans hconv

variable {E ι : Type*} [Fintype ι]

/-- Weighted `p`-norm compromise programming objective
`(∑ j, α j * (1 / (a j - f x j)) ^ p) ^ (1 / p)` with reference point `b = 0` for
`g j x = 1 / (a j - f x j)`. -/
noncomputable def compromiseObj (α : ι → ℝ) (p : ℝ) (a : ι → ℝ) (f : E → ι → ℝ) (x : E) : ℝ :=
  (∑ j, α j * (1 / (a j - f x j)) ^ p) ^ (1 / p)

/-- Definitional equality for `compromiseObj`. -/
theorem compromiseObj_def (α : ι → ℝ) (p : ℝ) (a : ι → ℝ) (f : E → ι → ℝ) (x : E) :
    compromiseObj α p a f x = (∑ j, α j * (1 / (a j - f x j)) ^ p) ^ (1 / p) := by rfl

/-- Evaluation lemma for `compromiseObj` in `simp`-normal form. -/
@[simp, grind =]
theorem compromiseObj_apply (α : ι → ℝ) (p : ℝ) (a : ι → ℝ) (f : E → ι → ℝ) (x : E) :
    compromiseObj α p a f x = (∑ j, α j * (a j - f x j)⁻¹ ^ p) ^ p⁻¹ := by
  simp only [compromiseObj_def, one_div]

/-- Nonnegativity of `compromiseObj` when `∀ j, 0 ≤ α j` and `x ∈ slaterSet K f a`. -/
theorem compromiseObj_nonneg {K : Set E} {α : ι → ℝ} (hα : ∀ j, 0 ≤ α j) (p : ℝ)
    {a : ι → ℝ} {f : E → ι → ℝ} {x : E} (hx : x ∈ slaterSet K f a) :
    0 ≤ compromiseObj α p a f x := by
  have hx_lt := (isSlaterPoint_iff.mp (mem_slaterSet_iff.mp hx)).2
  rw [compromiseObj_apply]
  exact Real.rpow_nonneg (Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hα j) (Real.rpow_nonneg (inv_nonneg.mpr (sub_pos.mpr (hx_lt j)).le) p)) _

/-- Strict positivity of `compromiseObj` on `slaterSet K f a` when `[Nonempty ι]` and
`∀ j, 0 < α j`. -/
theorem compromiseObj_pos_of_mem_slaterSet [Nonempty ι] {K : Set E} {α : ι → ℝ}
    (hα : ∀ j, 0 < α j) (p : ℝ) {a : ι → ℝ} {f : E → ι → ℝ} {x : E}
    (hx : x ∈ slaterSet K f a) : 0 < compromiseObj α p a f x := by
  have hx_lt := (isSlaterPoint_iff.mp (mem_slaterSet_iff.mp hx)).2
  rw [compromiseObj_apply]
  exact Real.rpow_pos_of_pos (Finset.sum_pos (fun j _ ↦
    mul_pos (hα j) (Real.rpow_pos_of_pos (inv_pos.mpr (sub_pos.mpr (hx_lt j))) p))
    Finset.univ_nonempty) _

/-- Under convexity of `K` and `f · j`, `∀ j, 0 ≤ α j`, and `1 ≤ p`, `compromiseObj α p a f` is
convex on `slaterSet K f a`. -/
theorem convexOn_compromiseObj [AddCommMonoid E] [Module ℝ E] {K : Set E} {f : E → ι → ℝ}
    {a α : ι → ℝ} {p : ℝ} (hK : Convex ℝ K) (hf : ∀ j, ConvexOn ℝ K (fun x ↦ f x j))
    (hα : ∀ j, 0 ≤ α j) (hp : 1 ≤ p) :
    ConvexOn ℝ (slaterSet K f a) (compromiseObj α p a f) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  refine ⟨convex_slaterSet hK hf, fun x hx y hy c₁ c₂ hc₁ hc₂ hcomb ↦ ?_⟩
  have hx_lt := (isSlaterPoint_iff.mp (mem_slaterSet_iff.mp hx)).2
  have hy_lt := (isSlaterPoint_iff.mp (mem_slaterSet_iff.mp hy)).2
  let u : ι → ℝ := fun j ↦ (α j) ^ p⁻¹ * (c₁ * (a j - f x j)⁻¹)
  let v : ι → ℝ := fun j ↦ (α j) ^ p⁻¹ * (c₂ * (a j - f y j)⁻¹)
  have hu_nn : ∀ j ∈ Finset.univ, 0 ≤ u j := fun j _ ↦ mul_nonneg
    (Real.rpow_nonneg (hα j) _) (mul_nonneg hc₁ (inv_nonneg.mpr (sub_pos.mpr (hx_lt j)).le))
  have hv_nn : ∀ j ∈ Finset.univ, 0 ≤ v j := fun j _ ↦ mul_nonneg
    (Real.rpow_nonneg (hα j) _) (mul_nonneg hc₂ (inv_nonneg.mpr (sub_pos.mpr (hy_lt j)).le))
  have hz_pos : ∀ j, 0 < a j - f (c₁ • x + c₂ • y) j := fun j ↦ sub_pos.mpr
    ((isSlaterPoint_iff.mp (mem_slaterSet_iff.mp
      (convex_slaterSet hK hf hx hy hc₁ hc₂ hcomb))).2 j)
  have hcomp_le : ∀ j, (α j) ^ p⁻¹ * (a j - f (c₁ • x + c₂ • y) j)⁻¹ ≤ u j + v j := fun j ↦ by
    have hle := (convexOn_compromise_component hK hf j).2 hx hy hc₁ hc₂ hcomb
    simp only [one_div, smul_eq_mul] at hle
    calc (α j) ^ p⁻¹ * (a j - f (c₁ • x + c₂ • y) j)⁻¹
        ≤ (α j) ^ p⁻¹ * (c₁ * (a j - f x j)⁻¹ + c₂ * (a j - f y j)⁻¹) :=
          mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (hα j) _)
      _ = u j + v j := by dsimp [u, v]; ring
  have hsum_le : ∑ j, α j * (a j - f (c₁ • x + c₂ • y) j)⁻¹ ^ p ≤
      ∑ j, (u j + v j) ^ p := Finset.sum_le_sum fun j _ ↦ by
    have hpow := Real.rpow_le_rpow
      (mul_nonneg (Real.rpow_nonneg (hα j) _) (inv_nonneg.mpr (hz_pos j).le))
      (hcomp_le j) hp_pos.le
    rwa [Real.mul_rpow (Real.rpow_nonneg (hα j) _) (inv_nonneg.mpr (hz_pos j).le),
      Real.rpow_inv_rpow (hα j) hp_pos.ne'] at hpow
  have hsum_nn : 0 ≤ ∑ j, α j * (a j - f (c₁ • x + c₂ • y) j)⁻¹ ^ p :=
    Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hα j) (Real.rpow_nonneg (inv_nonneg.mpr (hz_pos j).le) p)
  have hmink := Real.Lp_add_le_of_nonneg (s := Finset.univ) (f := u) (g := v) hp hu_nn hv_nn
  have hu_eq : (∑ j, (u j) ^ p) ^ (1 / p) = c₁ * (∑ j, α j * (a j - f x j)⁻¹ ^ p) ^ p⁻¹ := by
    have hterm : ∀ j, (u j) ^ p = c₁ ^ p * (α j * (a j - f x j)⁻¹ ^ p) := fun j ↦ by
      dsimp [u]
      rw [Real.mul_rpow (Real.rpow_nonneg (hα j) _)
          (mul_nonneg hc₁ (inv_nonneg.mpr (sub_pos.mpr (hx_lt j)).le)),
        Real.rpow_inv_rpow (hα j) hp_pos.ne',
        Real.mul_rpow hc₁ (inv_nonneg.mpr (sub_pos.mpr (hx_lt j)).le)]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hx_sum_nn : 0 ≤ ∑ j, α j * (a j - f x j)⁻¹ ^ p := Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hα j) (Real.rpow_nonneg (inv_nonneg.mpr (sub_pos.mpr (hx_lt j)).le) p)
    rw [one_div, Real.mul_rpow (Real.rpow_nonneg hc₁ p) hx_sum_nn,
      Real.rpow_rpow_inv hc₁ hp_pos.ne']
  have hv_eq : (∑ j, (v j) ^ p) ^ (1 / p) = c₂ * (∑ j, α j * (a j - f y j)⁻¹ ^ p) ^ p⁻¹ := by
    have hterm : ∀ j, (v j) ^ p = c₂ ^ p * (α j * (a j - f y j)⁻¹ ^ p) := fun j ↦ by
      dsimp [v]
      rw [Real.mul_rpow (Real.rpow_nonneg (hα j) _)
          (mul_nonneg hc₂ (inv_nonneg.mpr (sub_pos.mpr (hy_lt j)).le)),
        Real.rpow_inv_rpow (hα j) hp_pos.ne',
        Real.mul_rpow hc₂ (inv_nonneg.mpr (sub_pos.mpr (hy_lt j)).le)]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hy_sum_nn : 0 ≤ ∑ j, α j * (a j - f y j)⁻¹ ^ p := Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hα j) (Real.rpow_nonneg (inv_nonneg.mpr (sub_pos.mpr (hy_lt j)).le) p)
    rw [one_div, Real.mul_rpow (Real.rpow_nonneg hc₂ p) hy_sum_nn,
      Real.rpow_rpow_inv hc₂ hp_pos.ne']
  simp only [compromiseObj_apply, smul_eq_mul]
  calc (∑ j, α j * (a j - f (c₁ • x + c₂ • y) j)⁻¹ ^ p) ^ p⁻¹
      ≤ (∑ j, (u j + v j) ^ p) ^ (1 / p) := by
        simpa only [one_div] using Real.rpow_le_rpow hsum_nn hsum_le (inv_nonneg.mpr hp_pos.le)
    _ ≤ (∑ j, (u j) ^ p) ^ (1 / p) + (∑ j, (v j) ^ p) ^ (1 / p) := hmink
    _ = c₁ * (∑ j, α j * (a j - f x j)⁻¹ ^ p) ^ p⁻¹ +
        c₂ * (∑ j, α j * (a j - f y j)⁻¹ ^ p) ^ p⁻¹ := by rw [hu_eq, hv_eq]

/-- On `slaterSet K f a` with `∀ j, 0 ≤ α j`, the CES utility with `κ = 1` and `ρ = -p` equals
the reciprocal of the `p`-norm compromise objective. -/
theorem uCESVal_neg_eq_inv_compromiseObj {K : Set E} {α : ι → ℝ} (hα : ∀ j, 0 ≤ α j) (p : ℝ)
    {a : ι → ℝ} {f : E → ι → ℝ} {x : E} (hx : x ∈ slaterSet K f a) :
    uCESVal α 1 (-p) (a - f x) = (compromiseObj α p a f x)⁻¹ := by
  have hx_lt := (isSlaterPoint_iff.mp (mem_slaterSet_iff.mp hx)).2
  have hx_pos : ∀ j, 0 < a j - f x j := fun j ↦ sub_pos.mpr (hx_lt j)
  rw [uCESVal_of_active_nonzero α 1 (-p) (fun j _ ↦ by
      simpa only [Pi.sub_apply] using (hx_pos j).ne'), compromiseObj_apply]
  have hsum_eq : ∑ j, α j * ((a - f x) j) ^ (-p) = ∑ j, α j * (a j - f x j)⁻¹ ^ p :=
    Finset.sum_congr rfl fun j _ ↦ by
      simp only [Pi.sub_apply]
      rw [Real.rpow_neg (hx_pos j).le, Real.inv_rpow (hx_pos j).le]
  have hsum_nn : 0 ≤ ∑ j, α j * (a j - f x j)⁻¹ ^ p := Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hα j) (Real.rpow_nonneg (inv_nonneg.mpr (hx_pos j).le) p)
  rw [hsum_eq, one_div, inv_neg, Real.rpow_neg hsum_nn]

/-- Equivalence between maximizing the CES utility with `κ = 1, ρ = -p` (`1 ≤ p`, `∀ j, 0 < α j`)
over `K` and minimizing the weighted `p`-norm compromise objective over `slaterSet K f a`. -/
theorem isScalarOpt_uCES_iff_isMinOn_compromise [Nonempty ι] {K : Set E} {f : E → ι → ℝ}
    {a α : ι → ℝ} {p : ℝ} (hα : ∀ j, 0 < α j) (hp : 1 ≤ p)
    (hsl : SatisfiesDisagSlater K f a) {xStar : E} :
    IsScalarOpt K (scalarObj (uCES α 1 (-p)) a f) xStar ↔
      xStar ∈ slaterSet K f a ∧ IsMinOn (compromiseObj α p a f) (slaterSet K f a) xStar := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hneg_p : -p < 0 := neg_lt_zero.mpr hp_pos
  constructor
  · intro hopt
    have hxStar_sl : xStar ∈ slaterSet K f a :=
      mem_slaterSet_iff.mpr (isSlaterPoint_of_isScalarOpt_uCES 1 hα hneg_p hsl hopt)
    refine ⟨hxStar_sl, fun x hx_sl ↦ ?_⟩
    have hx_sl' := mem_slaterSet_iff.mp hx_sl
    have hxStar_sl' := mem_slaterSet_iff.mp hxStar_sl
    have hle := hopt.le (isSlaterPoint_iff.mp hx_sl').1
    simp only [scalarObj_apply] at hle
    rw [uCES_apply_of_mem α 1 (-p) (posOrthant_subset_nonnegOrthant ι
          (isSlaterPoint_iff_posOrthant.mp hx_sl').2),
      uCES_apply_of_mem α 1 (-p) (posOrthant_subset_nonnegOrthant ι
          (isSlaterPoint_iff_posOrthant.mp hxStar_sl').2),
      EReal.coe_le_coe_iff, uCESVal_neg_eq_inv_compromiseObj (fun j ↦ (hα j).le) p hx_sl,
      uCESVal_neg_eq_inv_compromiseObj (fun j ↦ (hα j).le) p hxStar_sl] at hle
    exact (inv_le_inv₀ (compromiseObj_pos_of_mem_slaterSet hα p hx_sl)
      (compromiseObj_pos_of_mem_slaterSet hα p hxStar_sl)).mp hle
  · rintro ⟨hxStar_sl, hmin⟩
    have hxStar_sl' := mem_slaterSet_iff.mp hxStar_sl
    refine isScalarOpt_iff.mpr ⟨(isSlaterPoint_iff.mp hxStar_sl').1, fun x hxK ↦ ?_⟩
    by_cases hx_nn : a - f x ∈ nonnegOrthant ι
    · have hxStar_nn : a - f xStar ∈ nonnegOrthant ι :=
        posOrthant_subset_nonnegOrthant ι (isSlaterPoint_iff_posOrthant.mp hxStar_sl').2
      simp only [scalarObj_apply]
      rw [uCES_apply_of_mem α 1 (-p) hx_nn, uCES_apply_of_mem α 1 (-p) hxStar_nn,
        EReal.coe_le_coe_iff]
      by_cases hx_pos : a - f x ∈ posOrthant ι
      · have hx_sl : x ∈ slaterSet K f a :=
          mem_slaterSet_iff.mpr (isSlaterPoint_iff_posOrthant.mpr ⟨hxK, hx_pos⟩)
        rw [uCESVal_neg_eq_inv_compromiseObj (fun j ↦ (hα j).le) p hx_sl,
          uCESVal_neg_eq_inv_compromiseObj (fun j ↦ (hα j).le) p hxStar_sl]
        exact (inv_le_inv₀ (compromiseObj_pos_of_mem_slaterSet hα p hx_sl)
          (compromiseObj_pos_of_mem_slaterSet hα p hxStar_sl)).mpr (hmin hx_sl)
      · have hex0 : ∃ j, 0 < α j ∧ (a - f x) j = 0 := by
          have hnot : ¬ ∀ j, 0 < (a - f x) j := fun h ↦ hx_pos (mem_posOrthant_iff.mpr h)
          push Not at hnot; obtain ⟨j, hj⟩ := hnot
          exact ⟨j, hα j, le_antisymm hj (mem_nonnegOrthant_iff.mp hx_nn j)⟩
        rw [uCESVal_eq_zero_of_neg_rho_of_exists α 1 hneg_p hex0]
        exact uCESVal_nonneg (fun j ↦ (hα j).le) 1 (-p) hxStar_nn
    · rw [scalarObj_apply, uCES_apply_of_notMem α 1 (-p) hx_nn]; exact bot_le

end CompromiseProgramming

end Papers.arxiv_2401_13831
