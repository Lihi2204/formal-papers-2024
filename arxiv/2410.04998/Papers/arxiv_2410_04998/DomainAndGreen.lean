module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas DeFilippis, Shari Moskow, John C
   Schotland, "Nonlinearity helps the convergence of the inverse Born series", arXiv:2410.04998v2,
   https://arxiv.org/abs/2410.04998v2, DOI: https://doi.org/10.1088/1361-6420/ad92a1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Geometry.SmoothBoundary.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient

/-!
# Domain Setup, Integral Operators, and Neumann Green's Kernels (`arXiv:2410.04998` §2)

This module sets up the canonical Euclidean smooth-domain function spaces, integral kernel
operators, and classical Helmholtz / Kerr / polynomial Neumann PDE definitions for Section 2 of
DeFilippis–Moskow–Schotland (`arXiv:2410.04998`):

1. **Function spaces on smooth bounded domains**: `C(closure Ω, ℝ)`, `C(closure Ω × frontier Ω, ℝ)`,
   `C(frontier Ω × frontier Ω, ℝ)`, and `LInfty Ω := Lp ℝ ⊤ (volume.restrict Ω)` for a nonempty
   smooth bounded domain `Ω ⊆ EuclideanSpace ℝ (Fin d)` (`2 ≤ d`).
2. **$L^1$-continuous integral kernels and bilinear operator `b`**: defines `IsL1ContinuousKernel`,
   the kernel norm constant `kernelMu Ω k G = k^2 * ⨆ x : closure Ω, ∫ y in Ω, |G x.1 y|` (shown
   to equal `k^2 * sSup ((fun x ↦ ∫ y in Ω, |G x y|) '' Ω)`), the continuous bilinear integral
   operator `bornBilinearSingleOp` (carrying the negative sign `-k^2` matching the integral
   equation) and its boundary-source-parameterized lift `bornBilinearOp`, together with the
   literal unsigned variants `bornBilinearSingleOpUnsigned` / `bornBilinearOpUnsigned` for errata
   verification, and `boundaryRestrictCLM`.
3. **Classical Neumann PDEs and Green's identity**: defines `IsClassicalBackgroundNeumannSolution`,
   `IsClassicalKerrNeumannSolution`, `IsClassicalPolyNeumannSolution`,
   `IsVarLinearNeumannGreenKernel`, and `IsNeumannHelmholtzGreenKernel`, proving
   `1 ≤ kernelMu` for `k ≠ 0` and the PDE-to-integral-equation theorems.

## Main declarations

* `Papers.«arxiv-2410.04998».LInfty`
* `Papers.«arxiv-2410.04998».IsL1ContinuousKernel`
* `Papers.«arxiv-2410.04998».kernelMu`
* `Papers.«arxiv-2410.04998».bornBilinearSingleOp`
* `Papers.«arxiv-2410.04998».bornBilinearSingleOpUnsigned`
* `Papers.«arxiv-2410.04998».bornBilinearOp`
* `Papers.«arxiv-2410.04998».bornBilinearOpUnsigned`
* `Papers.«arxiv-2410.04998».boundaryRestrictCLM`
* `Papers.«arxiv-2410.04998».IsClassicalBackgroundNeumannSolution`
* `Papers.«arxiv-2410.04998».IsClassicalKerrNeumannSolution`
* `Papers.«arxiv-2410.04998».IsClassicalPolyNeumannSolution`
* `Papers.«arxiv-2410.04998».IsVarLinearNeumannGreenKernel`
* `Papers.«arxiv-2410.04998».IsNeumannHelmholtzGreenKernel`
* `Papers.«arxiv-2410.04998».IsNeumannHelmholtzGreenKernel.integralEquation_of_solution`
* `Papers.«arxiv-2410.04998».IsNeumannHelmholtzGreenKernel.one_le_kernelMu`

## Source correspondence

* `nonlninearonly.tex` (`arXiv:2410.04998`, Section 2,
  lines 67–101, Section 3, lines 124–125, and Section 5, lines 233–238, 246–247).

## Formalization notes

* `nonlninearonly.tex:125` (`\label{beq}`) and `nonlninearonly.tex:247` (`\label{bleq}`) define
  `b(v, β)` / `b^{(l)}(v, β⃗)` with `+k^2` without the minus sign present at `nonlninearonly.tex:89`
  and `98`. `bornBilinearSingleOp` / `bornBilinearOp` carry `-k^2` (repaired), while
  `bornBilinearSingleOpUnsigned` / `bornBilinearOpUnsigned` preserve `+k^2` for explicit
  refutation in `ErrataAndWitnesses`.
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Gradient InnerProductSpace Laplacian NNReal

namespace Papers.arxiv_2410_04998

section DomainSpaces

variable {d : ℕ}

/-- The Banach space `L^∞(Ω)` of essentially bounded real-valued measurable functions on
`Ω ⊆ ℝ^d` with respect to Lebesgue measure restricted to `Ω`. -/
abbrev LInfty (Ω : Set (EuclideanSpace ℝ (Fin d))) : Type :=
  MeasureTheory.Lp ℝ ⊤ (MeasureTheory.volume.restrict Ω)

/-- Every smooth bounded domain `Ω` has a compact closure. -/
theorem isCompact_closure_of_smooth {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) : IsCompact (closure Ω) :=
  hΩ.isCompact_closure

/-- Every smooth bounded domain `Ω` has a compact topological frontier `∂Ω`. -/
theorem isCompact_frontier_of_smooth {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) : IsCompact (frontier Ω) :=
  IsCompact.of_isClosed_subset hΩ.isCompact_closure isClosed_frontier frontier_subset_closure

/-- A nonempty smooth bounded domain in `ℝ^d` (`d ≥ 1`) has a nonempty frontier `∂Ω`. -/
theorem nonempty_frontier_of_smooth (hd : 1 ≤ d) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (hne : Ω.Nonempty) :
    (frontier Ω).Nonempty := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hne_univ : Ω ≠ Set.univ := by
    intro huniv
    have hbdd : Bornology.IsBounded (Set.univ : Set (EuclideanSpace ℝ (Fin d))) :=
      huniv ▸ hΩ.isBounded
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd⟩
    have he : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.norm_eq_one ⟨0, hd⟩
    have hmem : ((|R| + 1) • e) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R :=
      hR (Set.mem_univ _)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, he, mul_one,
      Real.norm_of_nonneg (by positivity)] at hmem
    linarith [le_abs_self R]
  by_contra hfr
  rw [Set.not_nonempty_iff_eq_empty] at hfr
  have hcl : IsClopen Ω := isClopen_iff_frontier_eq_empty.mpr hfr
  rcases isClopen_iff.mp hcl with rfl | rfl
  · exact hne.ne_empty rfl
  · exact hne_univ rfl

/-- Lebesgue measure restricted to a smooth bounded domain `Ω` is finite. -/
theorem isFiniteMeasure_restrict_of_smooth {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) :
    MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict Ω) :=
  ⟨by simpa [Measure.restrict_apply_univ] using hΩ.isBounded.measure_lt_top⟩

/-- The topological frontier of a smooth bounded domain in `ℝ^d` (`2 ≤ d`) has zero volume. -/
theorem volume_frontier_eq_zero (hd : 2 ≤ d) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) :
    MeasureTheory.volume (frontier Ω) = 0 := by
  have hlt : MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1) (frontier Ω) < ⊤ := by
    simpa [TauCeti.PDE.surfaceMeasure_def] using TauCeti.PDE.surfaceMeasure_lt_top hd hΩ
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume d]
  exact (MeasureTheory.Measure.euclideanHausdorffMeasure_zero_or_top
    (by omega : d - 1 < d) (frontier Ω)).resolve_right hlt.ne

/-- An element `β : LInfty Ω` satisfies `|β y| ≤ ‖β‖` almost everywhere on `Ω`. -/
theorem ae_abs_le_norm_LInfty {Ω : Set (EuclideanSpace ℝ (Fin d))} (β : LInfty Ω) :
    ∀ᵐ y ∂(MeasureTheory.volume.restrict Ω), |β y| ≤ ‖β‖ := by
  have h := MeasureTheory.eNorm_ae_le_eLpNormEssSup
    (β : EuclideanSpace ℝ (Fin d) → ℝ) (MeasureTheory.volume.restrict Ω)
  have hnorm : ‖β‖ = (eLpNorm (β : EuclideanSpace ℝ (Fin d) → ℝ) ⊤
      (MeasureTheory.volume.restrict Ω)).toReal :=
    MeasureTheory.Lp.norm_def β
  have hlt : eLpNorm (β : EuclideanSpace ℝ (Fin d) → ℝ) ⊤
      (MeasureTheory.volume.restrict Ω) < ⊤ :=
    MeasureTheory.Lp.eLpNorm_lt_top β
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable β)] at hlt hnorm
  filter_upwards [h] with y hy
  have hy_toReal : ‖β y‖ ≤
      (eLpNormEssSup (β : EuclideanSpace ℝ (Fin d) → ℝ)
        (MeasureTheory.volume.restrict Ω)).toReal :=
    ENNReal.toReal_mono hlt.ne hy
  rw [Real.norm_eq_abs] at hy_toReal
  linarith

end DomainSpaces

section KernelRegularity

variable {d : ℕ}

/-- A real integral kernel `G : ℝ^d × ℝ^d → ℝ` is **$L^1$-continuous on `closure Ω`** if
`y ↦ G x y` is Lebesgue integrable on `Ω` for every `x ∈ closure Ω` and the map
`x ↦ G x ·` is continuous from `closure Ω` into `L¹(Ω)`. -/
def IsL1ContinuousKernel (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ x ∈ closure Ω, IntegrableOn (G x) Ω MeasureTheory.volume) ∧
    (∀ x₀ ∈ closure Ω,
      Tendsto (fun x ↦ ∫ y in Ω, |G x y - G x₀ y|) (𝓝[closure Ω] x₀) (𝓝 0))

theorem isL1ContinuousKernel_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsL1ContinuousKernel Ω G =
      ((∀ x ∈ closure Ω, IntegrableOn (G x) Ω MeasureTheory.volume) ∧
        (∀ x₀ ∈ closure Ω,
          Tendsto (fun x ↦ ∫ y in Ω, |G x y - G x₀ y|) (𝓝[closure Ω] x₀) (𝓝 0))) := by
  rw [IsL1ContinuousKernel]

theorem isL1ContinuousKernel_iff {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsL1ContinuousKernel Ω G ↔
      (∀ x ∈ closure Ω, IntegrableOn (G x) Ω MeasureTheory.volume) ∧
        (∀ x₀ ∈ closure Ω,
          Tendsto (fun x ↦ ∫ y in Ω, |G x y - G x₀ y|) (𝓝[closure Ω] x₀) (𝓝 0)) := by
  rw [isL1ContinuousKernel_def]

theorem IsL1ContinuousKernel.integrableOn {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure Ω) :
    IntegrableOn (G x) Ω MeasureTheory.volume :=
  hG.1 x hx

theorem IsL1ContinuousKernel.tendsto_l1 {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ closure Ω) :
    Tendsto (fun x ↦ ∫ y in Ω, |G x y - G x₀ y|) (𝓝[closure Ω] x₀) (𝓝 0) :=
  hG.2 x₀ hx₀

/-- For an $L^1$-continuous kernel `G`, the $L^1$-norm map `x ↦ ∫ y in Ω, |G x y|` is
continuous on `closure Ω`. -/
theorem IsL1ContinuousKernel.continuousOn_l1Norm {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) :
    ContinuousOn (fun x ↦ ∫ y in Ω, |G x y|) (closure Ω) := by
  intro x₀ hx₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have ht := (Metric.tendsto_nhdsWithin_nhds.mp (hG.tendsto_l1 hx₀)) ε hε
  rcases ht with ⟨δ, hδ, hmem⟩
  refine ⟨δ, hδ, fun x hx hdist ↦ ?_⟩
  have h_le : |(∫ y in Ω, |G x y|) - (∫ y in Ω, |G x₀ y|)| ≤ ∫ y in Ω, |G x y - G x₀ y| := by
    have hi1 : Integrable (fun y ↦ |G x y|) (MeasureTheory.volume.restrict Ω) :=
      (hG.integrableOn hx).norm
    have hi0 : Integrable (fun y ↦ |G x₀ y|) (MeasureTheory.volume.restrict Ω) :=
      (hG.integrableOn hx₀).norm
    have hdiff_int : Integrable (fun y ↦ |G x y - G x₀ y|) (MeasureTheory.volume.restrict Ω) :=
      ((hG.integrableOn hx).sub (hG.integrableOn hx₀)).norm
    calc
      |(∫ y in Ω, |G x y|) - (∫ y in Ω, |G x₀ y|)|
          = |∫ y in Ω, (|G x y| - |G x₀ y|)| := by rw [← integral_sub hi1 hi0]
      _ ≤ ∫ y in Ω, |(|G x y| - |G x₀ y|)| := abs_integral_le_integral_abs
      _ ≤ ∫ y in Ω, |G x y - G x₀ y| := by
            refine integral_mono (hi1.sub hi0).norm hdiff_int (fun y ↦ ?_)
            exact abs_abs_sub_abs_le_abs_sub (G x y) (G x₀ y)
  have hlt := hmem hx hdist
  rw [Real.dist_eq, sub_zero] at hlt
  have hnn : 0 ≤ ∫ y in Ω, |G x y - G x₀ y| := integral_nonneg (fun _ ↦ abs_nonneg _)
  rw [abs_of_nonneg hnn] at hlt
  rw [Real.dist_eq]
  exact lt_of_le_of_lt h_le hlt

/-- The integral-operator norm constant `μ = k^2 sup_{x ∈ Ω̄} ∫_Ω |G(x, y)| dy` from
equations (106) and (138). -/
noncomputable def kernelMu (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  k ^ 2 * ⨆ x : closure Ω, ∫ y in Ω, |G x.1 y|

theorem kernelMu_def (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    kernelMu Ω k G = k ^ 2 * ⨆ x : closure Ω, ∫ y in Ω, |G x.1 y| := by
  rw [kernelMu]

/-- `kernelMu Ω k G` is always nonnegative. -/
theorem kernelMu_nonneg (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ kernelMu Ω k G := by
  rw [kernelMu_def]
  exact mul_nonneg (sq_nonneg k) (Real.iSup_nonneg fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)

/-- For any $L^1$-continuous kernel `G` on a smooth bounded domain `Ω`, every `x ∈ closure Ω`
satisfies `k^2 ∫_Ω |G(x, y)| dy ≤ kernelMu Ω k G`. -/
theorem mul_integral_abs_le_kernelMu {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure Ω) :
    k ^ 2 * ∫ y in Ω, |G x y| ≤ kernelMu Ω k G := by
  rw [kernelMu_def]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg k)
  have hcont : Continuous (fun z : closure Ω ↦ ∫ y in Ω, |G z.1 y|) :=
    continuousOn_iff_continuous_domRestrict.mp hG.continuousOn_l1Norm
  have : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hΩ.isCompact_closure
  have hbdd : BddAbove (Set.range (fun z : closure Ω ↦ ∫ y in Ω, |G z.1 y|)) :=
    (isCompact_univ.image hcont).bddAbove.mono (by simp)
  exact le_ciSup hbdd ⟨x, hx⟩

/-- Equality of the supremum over `Ω` (`sSup` in (106)/(138)) and `kernelMu` over `closure Ω`. -/
theorem kernelMu_eq_sSup {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (hne : Ω.Nonempty) (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) :
    kernelMu Ω k G = k ^ 2 * sSup ((fun x ↦ ∫ y in Ω, |G x y|) '' Ω) := by
  rw [kernelMu_def]
  congr 1
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∫ y in Ω, |G x y|
  have hcont_on : ContinuousOn f (closure Ω) := hG.continuousOn_l1Norm
  have hcont : Continuous (fun z : closure Ω ↦ f z.1) :=
    continuousOn_iff_continuous_domRestrict.mp hcont_on
  have : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hΩ.isCompact_closure
  have hne_cl : (closure Ω).Nonempty := hne.mono subset_closure
  have : Nonempty (closure Ω) := hne_cl.to_subtype
  have hbdd_cl : BddAbove (Set.range (fun z : closure Ω ↦ f z.1)) :=
    (isCompact_univ.image hcont).bddAbove.mono (by simp)
  have hbdd_Ω : BddAbove (f '' Ω) := by
    refine ⟨⨆ z : closure Ω, f z.1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact le_ciSup hbdd_cl ⟨x, subset_closure hx⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨x₀, hx₀_cl, hx₀_max⟩ := hΩ.isCompact_closure.exists_isMaxOn hne_cl hcont_on
    have hiSup_le : ⨆ z : closure Ω, f z.1 ≤ f x₀ :=
      ciSup_le (fun z ↦ hx₀_max z.2)
    have hfx₀_le : f x₀ ≤ sSup (f '' Ω) := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hnhds := (Metric.continuousWithinAt_iff.mp (hcont_on x₀ hx₀_cl)) ε hε
      rcases hnhds with ⟨δ, hδ, hδ_lt⟩
      obtain ⟨x, hxΩ, hxd⟩ := Metric.mem_closure_iff.mp hx₀_cl δ hδ
      have hsub : f x₀ - ε ≤ f x := by
        have := abs_sub_lt_iff.mp (by
          simpa [Real.dist_eq, dist_comm] using hδ_lt (subset_closure hxΩ)
            (by simpa [dist_comm] using hxd))
        linarith
      have hfx_le : f x ≤ sSup (f '' Ω) := le_csSup hbdd_Ω ⟨x, hxΩ, rfl⟩
      linarith
    exact hiSup_le.trans hfx₀_le
  · refine csSup_le (hne.image f) ?_
    rintro _ ⟨x, hxΩ, rfl⟩
    exact le_ciSup hbdd_cl ⟨x, subset_closure hxΩ⟩

end KernelRegularity

section IntegralOperators

variable {d : ℕ}

private noncomputable def extClosure (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (v : C(closure Ω, ℝ)) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  by classical exact if hy : y ∈ closure Ω then v ⟨y, hy⟩ else 0

private lemma extClosure_of_mem {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (v : C(closure Ω, ℝ)) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ closure Ω) :
    extClosure Ω v y = v ⟨y, hy⟩ := by
  simp [extClosure, hy]

private lemma extClosure_add {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (v₁ v₂ : C(closure Ω, ℝ)) (y : EuclideanSpace ℝ (Fin d)) :
    extClosure Ω (v₁ + v₂) y = extClosure Ω v₁ y + extClosure Ω v₂ y := by
  classical
  by_cases hy : y ∈ closure Ω <;> simp [extClosure, hy]

private lemma extClosure_smul {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (c : ℝ) (v : C(closure Ω, ℝ)) (y : EuclideanSpace ℝ (Fin d)) :
    extClosure Ω (c • v) y = c * extClosure Ω v y := by
  classical
  by_cases hy : y ∈ closure Ω <;> simp [extClosure, hy]

private lemma continuousOn_extClosure {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (v : C(closure Ω, ℝ)) : ContinuousOn (extClosure Ω v) (closure Ω) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hfun : (closure Ω).domRestrict (extClosure Ω v) = v := by
    ext y
    simp [Set.domRestrict, extClosure, y.2]
  rw [hfun]
  exact v.continuous

private lemma aestronglyMeasurable_extClosure {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (v : C(closure Ω, ℝ)) :
    AEStronglyMeasurable (extClosure Ω v) (MeasureTheory.volume.restrict Ω) :=
  ((continuousOn_extClosure v).aestronglyMeasurable isClosed_closure.measurableSet).mono_set
    subset_closure

private lemma abs_extClosure_le_norm {Ω : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace (closure Ω)] (v : C(closure Ω, ℝ)) (y : EuclideanSpace ℝ (Fin d)) :
    |extClosure Ω v y| ≤ ‖v‖ := by
  classical
  by_cases hy : y ∈ closure Ω
  · rw [extClosure_of_mem v hy]
    simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm v ⟨y, hy⟩
  · simp [extClosure, hy, norm_nonneg]

private lemma integrable_kernel_mul_LInfty_mul_cont {Ω : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace (closure Ω)]
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure Ω)
    (β : LInfty Ω) (v : C(closure Ω, ℝ)) :
    Integrable (fun y ↦ G x y * β y * extClosure Ω v y) (MeasureTheory.volume.restrict Ω) := by
  have hβ_aesm : AEStronglyMeasurable (fun y ↦ β y) (MeasureTheory.volume.restrict Ω) :=
    Lp.aestronglyMeasurable β
  have hv_aesm : AEStronglyMeasurable (extClosure Ω v) (MeasureTheory.volume.restrict Ω) :=
    aestronglyMeasurable_extClosure v
  have hprod_aesm :
      AEStronglyMeasurable (fun y ↦ β y * extClosure Ω v y) (MeasureTheory.volume.restrict Ω) :=
    hβ_aesm.mul hv_aesm
  have hbound : ∀ᵐ y ∂(MeasureTheory.volume.restrict Ω),
      ‖β y * extClosure Ω v y‖ ≤ ‖β‖ * ‖v‖ := by
    filter_upwards [ae_abs_le_norm_LInfty β] with y hyβ
    calc
      ‖β y * extClosure Ω v y‖ = |β y| * |extClosure Ω v y| := by
        rw [Real.norm_eq_abs, abs_mul]
      _ ≤ ‖β‖ * ‖v‖ :=
        mul_le_mul hyβ (abs_extClosure_le_norm v y) (abs_nonneg _) (norm_nonneg β)
  have hint := (hG.integrableOn hx).bdd_mul hprod_aesm hbound
  exact hint.congr (Eventually.of_forall fun y ↦ by ring)

private lemma integrable_kernel_diff_mul_LInfty_mul_cont {Ω : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace (closure Ω)]
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) {x x₀ : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closure Ω) (hx₀ : x₀ ∈ closure Ω)
    (β : LInfty Ω) (v : C(closure Ω, ℝ)) :
    Integrable (fun y ↦ (G x y - G x₀ y) * β y * extClosure Ω v y)
      (MeasureTheory.volume.restrict Ω) := by
  have h1 := integrable_kernel_mul_LInfty_mul_cont hG hx β v
  have h2 := integrable_kernel_mul_LInfty_mul_cont hG hx₀ β v
  exact (h1.sub h2).congr (Eventually.of_forall fun y ↦ by dsimp only [Pi.sub_apply]; ring)

private lemma continuous_integral_kernel_mul {Ω : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace (closure Ω)]
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (β : LInfty Ω) (v : C(closure Ω, ℝ)) :
    Continuous (fun x : closure Ω ↦ ∫ y in Ω, G x.1 y * β y * extClosure Ω v y) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hC_nn : 0 ≤ ‖β‖ * ‖v‖ + 1 := by positivity
  have hε' : 0 < ε / (‖β‖ * ‖v‖ + 1) := div_pos hε (by positivity)
  have ht := (Metric.tendsto_nhdsWithin_nhds.mp (hG.tendsto_l1 x₀.2)) _ hε'
  rcases ht with ⟨δ, hδ, hmem⟩
  refine ⟨δ, hδ, fun x hx_dist ↦ ?_⟩
  have h1 := integrable_kernel_mul_LInfty_mul_cont hG x.2 β v
  have h0 := integrable_kernel_mul_LInfty_mul_cont hG x₀.2 β v
  have hdiff_int := integrable_kernel_diff_mul_LInfty_mul_cont hG x.2 x₀.2 β v
  have h_abs_int : Integrable (fun y ↦ |G x.1 y - G x₀.1 y|)
      (MeasureTheory.volume.restrict Ω) :=
    ((hG.integrableOn x.2).sub (hG.integrableOn x₀.2)).norm
  have h_bound : |(∫ y in Ω, G x.1 y * β y * extClosure Ω v y) -
      (∫ y in Ω, G x₀.1 y * β y * extClosure Ω v y)| ≤
      (‖β‖ * ‖v‖) * ∫ y in Ω, |G x.1 y - G x₀.1 y| := by
    calc
      |(∫ y in Ω, G x.1 y * β y * extClosure Ω v y) -
          (∫ y in Ω, G x₀.1 y * β y * extClosure Ω v y)|
          = |∫ y in Ω, (G x.1 y - G x₀.1 y) * β y * extClosure Ω v y| := by
            rw [← integral_sub h1 h0]
            congr 1
            refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
            ring
      _ ≤ ∫ y in Ω, |(G x.1 y - G x₀.1 y) * β y * extClosure Ω v y| :=
            abs_integral_le_integral_abs
      _ ≤ ∫ y in Ω, (‖β‖ * ‖v‖) * |G x.1 y - G x₀.1 y| := by
            refine integral_mono_ae hdiff_int.norm (h_abs_int.const_mul _) ?_
            filter_upwards [ae_abs_le_norm_LInfty β] with y hyβ
            have hv_le : |extClosure Ω v y| ≤ ‖v‖ := abs_extClosure_le_norm v y
            calc
              |(G x.1 y - G x₀.1 y) * β y * extClosure Ω v y|
                  = |G x.1 y - G x₀.1 y| * (|β y| * |extClosure Ω v y|) := by
                    rw [abs_mul, abs_mul, mul_assoc]
              _ ≤ |G x.1 y - G x₀.1 y| * (‖β‖ * ‖v‖) := by
                    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                    exact mul_le_mul hyβ hv_le (abs_nonneg _) (norm_nonneg β)
              _ = (‖β‖ * ‖v‖) * |G x.1 y - G x₀.1 y| := mul_comm _ _
      _ = (‖β‖ * ‖v‖) * ∫ y in Ω, |G x.1 y - G x₀.1 y| := integral_const_mul _ _
  have hlt := hmem x.2 (by simpa [Subtype.dist_eq] using hx_dist)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hlt
  rw [Real.dist_eq]
  have h_nn_int : 0 ≤ ∫ y in Ω, |G x.1 y - G x₀.1 y| := integral_nonneg fun _ ↦ abs_nonneg _
  calc
    |(∫ y in Ω, G x.1 y * β y * extClosure Ω v y) -
        (∫ y in Ω, G x₀.1 y * β y * extClosure Ω v y)|
        ≤ (‖β‖ * ‖v‖) * ∫ y in Ω, |G x.1 y - G x₀.1 y| := h_bound
    _ ≤ (‖β‖ * ‖v‖ + 1) * ∫ y in Ω, |G x.1 y - G x₀.1 y| := by
          exact mul_le_mul_of_nonneg_right (by linarith) h_nn_int
    _ < (‖β‖ * ‖v‖ + 1) * (ε / (‖β‖ * ‖v‖ + 1)) := by
          exact mul_lt_mul_of_pos_left hlt (by positivity)
    _ = ε := mul_div_cancel₀ _ (by positivity)

private noncomputable def bornBilinearSingleLinearMap
    {Ω : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace (closure Ω)] (c : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) :
    C(closure Ω, ℝ) →ₗ[ℝ] LInfty Ω →ₗ[ℝ] C(closure Ω, ℝ) where
  toFun v :=
    { toFun := fun β ↦
        ⟨fun x ↦ c * ∫ y in Ω, G x.1 y * β y * extClosure Ω v y,
          continuous_const.mul (continuous_integral_kernel_mul hG β v)⟩
      map_add' := fun β₁ β₂ ↦ by
        ext x
        have h1 := integrable_kernel_mul_LInfty_mul_cont hG x.2 β₁ v
        have h2 := integrable_kernel_mul_LInfty_mul_cont hG x.2 β₂ v
        have hae : (fun y ↦ G x.1 y * (β₁ + β₂ : LInfty Ω) y * extClosure Ω v y) =ᵐ[
            MeasureTheory.volume.restrict Ω]
            fun y ↦ G x.1 y * β₁ y * extClosure Ω v y +
              G x.1 y * β₂ y * extClosure Ω v y := by
          filter_upwards [Lp.coeFn_add β₁ β₂] with y hy
          simp only [Pi.add_apply] at hy
          rw [hy]
          ring
        dsimp only [ContinuousMap.coe_mk, ContinuousMap.add_apply]
        rw [integral_congr_ae hae, integral_add h1 h2, mul_add]
      map_smul' := fun r β ↦ by
        ext x
        have hae : (fun y ↦ G x.1 y * (r • β : LInfty Ω) y * extClosure Ω v y) =ᵐ[
            MeasureTheory.volume.restrict Ω]
            fun y ↦ r * (G x.1 y * β y * extClosure Ω v y) := by
          filter_upwards [Lp.coeFn_smul r β] with y hy
          simp only [Pi.smul_apply, smul_eq_mul] at hy
          rw [hy]
          ring
        dsimp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [integral_congr_ae hae, integral_const_mul]
        ring }
  map_add' v₁ v₂ := by
    ext β x
    have h1 := integrable_kernel_mul_LInfty_mul_cont hG x.2 β v₁
    have h2 := integrable_kernel_mul_LInfty_mul_cont hG x.2 β v₂
    have hae : (fun y ↦ G x.1 y * β y * extClosure Ω (v₁ + v₂) y) =ᵐ[
        MeasureTheory.volume.restrict Ω]
        fun y ↦ G x.1 y * β y * extClosure Ω v₁ y + G x.1 y * β y * extClosure Ω v₂ y := by
      refine Eventually.of_forall fun y ↦ ?_
      dsimp only
      rw [extClosure_add]
      ring
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk, ContinuousMap.add_apply,
      LinearMap.add_apply]
    rw [integral_congr_ae hae, integral_add h1 h2, mul_add]
  map_smul' r v := by
    ext β x
    have hae : (fun y ↦ G x.1 y * β y * extClosure Ω (r • v) y) =ᵐ[
        MeasureTheory.volume.restrict Ω]
        fun y ↦ r * (G x.1 y * β y * extClosure Ω v y) := by
      refine Eventually.of_forall fun y ↦ ?_
      dsimp only
      rw [extClosure_smul]
      ring
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk, ContinuousMap.smul_apply,
      LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [integral_congr_ae hae, integral_const_mul]
    ring

private lemma norm_bornBilinearSingleLinearMap_le {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k sgn : ℝ)
    (hsgn : |sgn| = 1)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (v : C(closure Ω, ℝ)) (β : LInfty Ω) :
    ‖bornBilinearSingleLinearMap (sgn * k ^ 2) hG v β‖ ≤ kernelMu Ω k G * ‖v‖ * ‖β‖ := by
  rw [ContinuousMap.norm_le _
    (mul_nonneg (mul_nonneg (kernelMu_nonneg Ω k G) (norm_nonneg v)) (norm_nonneg β))]
  intro x
  have h1 := integrable_kernel_mul_LInfty_mul_cont hG x.2 β v
  have h_abs_int : Integrable (fun y ↦ |G x.1 y|) (MeasureTheory.volume.restrict Ω) :=
    (hG.integrableOn x.2).norm
  have h_int_le : |∫ y in Ω, G x.1 y * β y * extClosure Ω v y| ≤
      (‖β‖ * ‖v‖) * ∫ y in Ω, |G x.1 y| := by
    calc
      |∫ y in Ω, G x.1 y * β y * extClosure Ω v y|
          ≤ ∫ y in Ω, |G x.1 y * β y * extClosure Ω v y| := abs_integral_le_integral_abs
      _ ≤ ∫ y in Ω, (‖β‖ * ‖v‖) * |G x.1 y| := by
            refine integral_mono_ae h1.norm (h_abs_int.const_mul _) ?_
            filter_upwards [ae_abs_le_norm_LInfty β] with y hyβ
            calc
              |G x.1 y * β y * extClosure Ω v y| = |G x.1 y| * (|β y| * |extClosure Ω v y|) := by
                rw [abs_mul, abs_mul, mul_assoc]
              _ ≤ |G x.1 y| * (‖β‖ * ‖v‖) := by
                refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                exact mul_le_mul hyβ (abs_extClosure_le_norm v y) (abs_nonneg _) (norm_nonneg β)
              _ = (‖β‖ * ‖v‖) * |G x.1 y| := mul_comm _ _
      _ = (‖β‖ * ‖v‖) * ∫ y in Ω, |G x.1 y| := integral_const_mul _ _
  have hμ := mul_integral_abs_le_kernelMu hΩ k hG x.2
  dsimp only [bornBilinearSingleLinearMap, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, hsgn, one_mul, abs_of_nonneg (sq_nonneg k)]
  calc
    k ^ 2 * |∫ y in Ω, G x.1 y * β y * extClosure Ω v y|
        ≤ k ^ 2 * ((‖β‖ * ‖v‖) * ∫ y in Ω, |G x.1 y|) :=
          mul_le_mul_of_nonneg_left h_int_le (sq_nonneg k)
    _ = (k ^ 2 * ∫ y in Ω, |G x.1 y|) * ‖v‖ * ‖β‖ := by ring
    _ ≤ kernelMu Ω k G * ‖v‖ * ‖β‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg β)
          exact mul_le_mul_of_nonneg_right hμ (norm_nonneg v)

/-- The continuous bilinear integral operator `b(v, β)(x) = -k^2 ∫_Ω G(x, y) β(y) v(y) dy`
on `C(closure Ω, ℝ) × LInfty Ω`, carrying the repaired minus sign matching equations (89)
and (98). -/
noncomputable def bornBilinearSingleOp {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) :
    C(closure Ω, ℝ) →L[ℝ] LInfty Ω →L[ℝ] C(closure Ω, ℝ) :=
  LinearMap.mkContinuous₂ (bornBilinearSingleLinearMap ((-1 : ℝ) * k ^ 2) hG)
    (kernelMu Ω k G) (norm_bornBilinearSingleLinearMap_le hΩ k (-1) (by norm_num) hG)

@[simp]
theorem bornBilinearSingleOp_apply {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (v : C(closure Ω, ℝ)) (β : LInfty Ω) (x : closure Ω) :
    bornBilinearSingleOp hΩ k hG v β x =
      -k ^ 2 * ∫ y in Ω, G x.1 y * β y *
        (by classical exact if hy : y ∈ closure Ω then v ⟨y, hy⟩ else 0) := by
  rw [bornBilinearSingleOp, LinearMap.mkContinuous₂_apply]
  simp [bornBilinearSingleLinearMap, extClosure]

theorem bornBilinearSingleOp_apply_of_continuousOn {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (v : C(closure Ω, ℝ))
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : ∀ y (hy : y ∈ Ω), v ⟨y, subset_closure hy⟩ = w y)
    (β : LInfty Ω) (x : closure Ω) :
    bornBilinearSingleOp hΩ k hG v β x = -k ^ 2 * ∫ y in Ω, G x.1 y * β y * w y := by
  rw [bornBilinearSingleOp_apply]
  congr 1
  refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun y hy ↦ ?_
  have hycl : y ∈ closure Ω := subset_closure hy
  simp only [hycl, ↓reduceDIte, hw y hy]

theorem norm_bornBilinearSingleOp_le {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) :
    ‖bornBilinearSingleOp hΩ k hG‖ ≤ kernelMu Ω k G :=
  LinearMap.mkContinuous₂_norm_le _ (kernelMu_nonneg Ω k G) _

theorem norm_bornBilinearSingleOp_apply_le {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (v : C(closure Ω, ℝ)) (β : LInfty Ω) :
    ‖bornBilinearSingleOp hΩ k hG v β‖ ≤ kernelMu Ω k G * ‖v‖ * ‖β‖ :=
  norm_bornBilinearSingleLinearMap_le hΩ k (-1) (by norm_num) hG v β

/-- The literal unsigned bilinear operator `b(v, β)(x) = +k^2 ∫_Ω G(x, y) β(y) v(y) dy`
printed in equation (125) (preserving the sign typo for errata refutation). -/
noncomputable def bornBilinearSingleOpUnsigned {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) :
    C(closure Ω, ℝ) →L[ℝ] LInfty Ω →L[ℝ] C(closure Ω, ℝ) :=
  LinearMap.mkContinuous₂ (bornBilinearSingleLinearMap ((1 : ℝ) * k ^ 2) hG)
    (kernelMu Ω k G) (norm_bornBilinearSingleLinearMap_le hΩ k 1 (by norm_num) hG)

@[simp]
theorem bornBilinearSingleOpUnsigned_apply {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (v : C(closure Ω, ℝ)) (β : LInfty Ω) (x : closure Ω) :
    bornBilinearSingleOpUnsigned hΩ k hG v β x =
      k ^ 2 * ∫ y in Ω, G x.1 y * β y *
        (by classical exact if hy : y ∈ closure Ω then v ⟨y, hy⟩ else 0) := by
  rw [bornBilinearSingleOpUnsigned, LinearMap.mkContinuous₂_apply]
  simp [bornBilinearSingleLinearMap, extClosure]

theorem norm_bornBilinearSingleOpUnsigned_le {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) :
    ‖bornBilinearSingleOpUnsigned hΩ k hG‖ ≤ kernelMu Ω k G :=
  LinearMap.mkContinuous₂_norm_le _ (kernelMu_nonneg Ω k G) _

theorem norm_bornBilinearSingleOpUnsigned_apply_le {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) [CompactSpace (closure Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (v : C(closure Ω, ℝ)) (β : LInfty Ω) :
    ‖bornBilinearSingleOpUnsigned hΩ k hG v β‖ ≤ kernelMu Ω k G * ‖v‖ * ‖β‖ :=
  norm_bornBilinearSingleLinearMap_le hΩ k 1 (by norm_num) hG v β

private def fiberSlice {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (v : C(closure Ω × frontier Ω, ℝ)) (z : frontier Ω) : C(closure Ω, ℝ) :=
  ⟨fun x ↦ v (x, z), v.continuous.comp (continuous_id.prodMk continuous_const)⟩

private lemma continuous_fiberSlice {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (v : C(closure Ω × frontier Ω, ℝ)) :
    Continuous (fiberSlice v) := by
  let w : C(frontier Ω × closure Ω, ℝ) := v.comp ⟨Prod.swap, continuous_swap⟩
  have h : fiberSlice v = w.curry := by
    ext z x
    rfl
  rw [h]
  exact w.curry.continuous

private noncomputable def bornBilinearProdLinearMap
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] (k sgn : ℝ)
    (hsgn : |sgn| = 1)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) :
    C(closure Ω × frontier Ω, ℝ) →ₗ[ℝ] LInfty Ω →ₗ[ℝ] C(closure Ω × frontier Ω, ℝ) where
  toFun v :=
    { toFun := fun β ↦
        let clm := LinearMap.mkContinuous₂ (bornBilinearSingleLinearMap (sgn * k ^ 2) hG)
          (kernelMu Ω k G) (norm_bornBilinearSingleLinearMap_le hΩ k sgn hsgn hG)
        let S : C(frontier Ω, C(closure Ω, ℝ)) := ⟨fiberSlice v, continuous_fiberSlice v⟩
        let mapZ : frontier Ω → C(closure Ω, ℝ) := fun z ↦ clm (S z) β
        have hmapZ : Continuous mapZ := (clm.flip β).continuous.comp S.continuous
        ⟨fun p ↦ mapZ p.2 p.1,
          continuous_eval.comp ((hmapZ.comp continuous_snd).prodMk continuous_fst)⟩
      map_add' := fun β₁ β₂ ↦ by
        ext p
        dsimp only [ContinuousMap.coe_mk, ContinuousMap.add_apply]
        simp only [LinearMap.mkContinuous₂_apply, map_add, ContinuousMap.add_apply]
      map_smul' := fun r β ↦ by
        ext p
        dsimp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        simp only [LinearMap.mkContinuous₂_apply, map_smul, ContinuousMap.smul_apply, smul_eq_mul] }
  map_add' v₁ v₂ := by
    ext β p
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk, LinearMap.add_apply,
      ContinuousMap.add_apply]
    simp only [LinearMap.mkContinuous₂_apply]
    have hS : fiberSlice (v₁ + v₂) p.2 = fiberSlice v₁ p.2 + fiberSlice v₂ p.2 := by
      ext x
      rfl
    rw [hS, map_add, LinearMap.add_apply, ContinuousMap.add_apply]
  map_smul' r v := by
    ext β p
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk, LinearMap.smul_apply,
      ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp only [LinearMap.mkContinuous₂_apply]
    have hS : fiberSlice (r • v) p.2 = r • fiberSlice v p.2 := by
      ext x
      rfl
    rw [hS, map_smul, LinearMap.smul_apply, ContinuousMap.smul_apply, smul_eq_mul]

private lemma norm_bornBilinearProdLinearMap_le
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k sgn : ℝ) (hsgn : |sgn| = 1)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (v : C(closure Ω × frontier Ω, ℝ)) (β : LInfty Ω) :
    ‖bornBilinearProdLinearMap hΩ k sgn hsgn hG v β‖ ≤ kernelMu Ω k G * ‖v‖ * ‖β‖ := by
  rw [ContinuousMap.norm_le _
    (mul_nonneg (mul_nonneg (kernelMu_nonneg Ω k G) (norm_nonneg v)) (norm_nonneg β))]
  intro p
  have hS_le : ‖fiberSlice v p.2‖ ≤ ‖v‖ := by
    rw [ContinuousMap.norm_le _ (norm_nonneg v)]
    intro x
    exact ContinuousMap.norm_coe_le_norm v (x, p.2)
  have hsingle := norm_bornBilinearSingleLinearMap_le hΩ k sgn hsgn hG (fiberSlice v p.2) β
  have hpt : ‖bornBilinearSingleLinearMap (sgn * k ^ 2) hG (fiberSlice v p.2) β p.1‖ ≤
      ‖bornBilinearSingleLinearMap (sgn * k ^ 2) hG (fiberSlice v p.2) β‖ :=
    ContinuousMap.norm_coe_le_norm _ p.1
  dsimp only [bornBilinearProdLinearMap, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk]
  rw [LinearMap.mkContinuous₂_apply]
  refine hpt.trans (hsingle.trans ?_)
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg β)
  exact mul_le_mul_of_nonneg_left hS_le (kernelMu_nonneg Ω k G)

/-- The continuous bilinear integral operator `b : C(Ω̄ × ∂Ω) × L^∞(Ω) → C(Ω̄ × ∂Ω)` acting
pointwise in the boundary source variable with the repaired sign `-k^2`. -/
noncomputable def bornBilinearOp {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) :
    C(closure Ω × frontier Ω, ℝ) →L[ℝ] LInfty Ω →L[ℝ] C(closure Ω × frontier Ω, ℝ) :=
  LinearMap.mkContinuous₂ (bornBilinearProdLinearMap hΩ k (-1) (by norm_num) hG)
    (kernelMu Ω k G) (norm_bornBilinearProdLinearMap_le hΩ k (-1) (by norm_num) hG)

@[simp]
theorem bornBilinearOp_apply {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (v : C(closure Ω × frontier Ω, ℝ)) (β : LInfty Ω)
    (p : closure Ω × frontier Ω) :
    bornBilinearOp hΩ k hG v β p =
      -k ^ 2 * ∫ y in Ω, G p.1.1 y * β y *
        (by classical exact if hy : y ∈ closure Ω then v (⟨y, hy⟩, p.2) else 0) := by
  rw [bornBilinearOp, LinearMap.mkContinuous₂_apply]
  dsimp only [bornBilinearProdLinearMap, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk]
  rw [LinearMap.mkContinuous₂_apply]
  simp [bornBilinearSingleLinearMap, fiberSlice, extClosure]

theorem norm_bornBilinearOp_le {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) :
    ‖bornBilinearOp hΩ k hG‖ ≤ kernelMu Ω k G :=
  LinearMap.mkContinuous₂_norm_le _ (kernelMu_nonneg Ω k G) _

theorem norm_bornBilinearOp_apply_le {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (v : C(closure Ω × frontier Ω, ℝ)) (β : LInfty Ω) :
    ‖bornBilinearOp hΩ k hG v β‖ ≤ kernelMu Ω k G * ‖v‖ * ‖β‖ :=
  norm_bornBilinearProdLinearMap_le hΩ k (-1) (by norm_num) hG v β

/-- The literal unsigned bilinear operator `b(v, β)(x, z) = +k^2 ∫_Ω G(x, y) β(y) v(y, z) dy`
printed in equation (125), lifted to `C(Ω̄ × ∂Ω, ℝ)`. -/
noncomputable def bornBilinearOpUnsigned {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) :
    C(closure Ω × frontier Ω, ℝ) →L[ℝ] LInfty Ω →L[ℝ] C(closure Ω × frontier Ω, ℝ) :=
  LinearMap.mkContinuous₂ (bornBilinearProdLinearMap hΩ k 1 (by norm_num) hG)
    (kernelMu Ω k G) (norm_bornBilinearProdLinearMap_le hΩ k 1 (by norm_num) hG)

@[simp]
theorem bornBilinearOpUnsigned_apply {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) (v : C(closure Ω × frontier Ω, ℝ)) (β : LInfty Ω)
    (p : closure Ω × frontier Ω) :
    bornBilinearOpUnsigned hΩ k hG v β p =
      k ^ 2 * ∫ y in Ω, G p.1.1 y * β y *
        (by classical exact if hy : y ∈ closure Ω then v (⟨y, hy⟩, p.2) else 0) := by
  rw [bornBilinearOpUnsigned, LinearMap.mkContinuous₂_apply]
  dsimp only [bornBilinearProdLinearMap, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk]
  rw [LinearMap.mkContinuous₂_apply]
  simp [bornBilinearSingleLinearMap, fiberSlice, extClosure]

theorem norm_bornBilinearOpUnsigned_le {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] (k : ℝ)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) :
    ‖bornBilinearOpUnsigned hΩ k hG‖ ≤ kernelMu Ω k G :=
  LinearMap.mkContinuous₂_norm_le _ (kernelMu_nonneg Ω k G) _

/-- Restriction from `C(closure Ω × frontier Ω, ℝ)` to `C(frontier Ω × frontier Ω, ℝ)`. -/
noncomputable def boundaryRestrictCLM (Ω : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] :
    C(closure Ω × frontier Ω, ℝ) →L[ℝ] C(frontier Ω × frontier Ω, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦
        ⟨fun p ↦ v (⟨p.1.1, frontier_subset_closure p.1.2⟩, p.2),
          v.continuous.comp
            ((continuous_subtype_val.subtype_mk
              (fun x : frontier Ω ↦ frontier_subset_closure x.2)).prodMap continuous_id)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun v ↦ by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg v)]
      intro p
      exact ContinuousMap.norm_coe_le_norm v (⟨p.1.1, frontier_subset_closure p.1.2⟩, p.2))

@[simp]
theorem boundaryRestrictCLM_apply (Ω : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)]
    (v : C(closure Ω × frontier Ω, ℝ)) (p : frontier Ω × frontier Ω) :
    boundaryRestrictCLM Ω v p = v (⟨p.1.1, frontier_subset_closure p.1.2⟩, p.2) := by
  rw [boundaryRestrictCLM, LinearMap.mkContinuous_apply]
  rfl

theorem norm_boundaryRestrictCLM_le (Ω : Set (EuclideanSpace ℝ (Fin d)))
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] :
    ‖boundaryRestrictCLM Ω‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem norm_boundaryRestrictCLM_eq_one (hd : 1 ≤ d) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (hne : Ω.Nonempty)
    [CompactSpace (closure Ω)] [CompactSpace (frontier Ω)] :
    ‖boundaryRestrictCLM Ω‖ = 1 := by
  refine le_antisymm (norm_boundaryRestrictCLM_le Ω) ?_
  obtain ⟨z, hz⟩ := nonempty_frontier_of_smooth hd hΩ hne
  let oneMap : C(closure Ω × frontier Ω, ℝ) := ContinuousMap.const _ (1 : ℝ)
  have hone_norm : ‖oneMap‖ = 1 := by
    refine le_antisymm ?_ ?_
    · rw [ContinuousMap.norm_le _ zero_le_one]
      intro _
      simp [oneMap]
    · have hle := ContinuousMap.norm_coe_le_norm oneMap (⟨z, frontier_subset_closure hz⟩, ⟨z, hz⟩)
      simpa [oneMap] using hle
  have hres_norm : 1 ≤ ‖boundaryRestrictCLM Ω oneMap‖ := by
    have hle := ContinuousMap.norm_coe_le_norm (boundaryRestrictCLM Ω oneMap) (⟨z, hz⟩, ⟨z, hz⟩)
    simpa [oneMap] using hle
  have hle_op := (boundaryRestrictCLM Ω).le_opNorm oneMap
  rw [hone_norm, mul_one] at hle_op
  linarith

end IntegralOperators

section ClassicalPDEAndGreen

variable {d : ℕ}

/-- Classical solution `u₀` to the linear background Neumann problem (84)–(86) with variable
linear coefficient `q`: `Δ u₀ + k^2 q u₀ = 0` in `Ω`, `∂u₀/∂ν = g` on `∂Ω`. -/
def IsClassicalVarLinearBackgroundNeumannSolution
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℝ) (q g u₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    Prop :=
  (∃ W, IsOpen W ∧ closure Ω ⊆ W ∧ ContDiffOn ℝ 2 u₀ W) ∧
    (∀ x ∈ Ω, Δ u₀ x + k ^ 2 * q x * u₀ x = 0) ∧
    ∀ x ∈ frontier Ω,
      ⟪gradient u₀ x, TauCeti.PDE.boundaryOutwardUnitNormal (closure Ω) x⟫_ℝ = g x

/-- Classical solution `u₀` to the linear background Helmholtz Neumann problem (84)–(86):
`Δ u₀ + k^2 u₀ = 0` in `Ω`, `∂u₀/∂ν = g` on `∂Ω`. -/
def IsClassicalBackgroundNeumannSolution
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℝ) (g u₀ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsClassicalVarLinearBackgroundNeumannSolution Ω k (fun _ ↦ 1) g u₀

/-- Classical solution `u` to the Kerr nonlinear PDE (71)–(74) with variable linear coefficient
`q`: `Δ u + k^2 q u + k^2 β |u|^2 u = 0` in `Ω`, `∂u/∂ν = g` on `∂Ω`. -/
def IsClassicalVarLinearKerrNeumannSolution
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℝ) (q β g u : EuclideanSpace ℝ (Fin d) → ℝ) :
    Prop :=
  (∃ W, IsOpen W ∧ closure Ω ⊆ W ∧ ContDiffOn ℝ 2 u W) ∧
    (∀ x ∈ Ω, Δ u x + k ^ 2 * q x * u x + k ^ 2 * β x * (|u x| ^ 2 * u x) = 0) ∧
    ∀ x ∈ frontier Ω,
      ⟪gradient u x, TauCeti.PDE.boundaryOutwardUnitNormal (closure Ω) x⟫_ℝ = g x

/-- Classical solution `u` to the Kerr nonlinear Helmholtz PDE (71)–(74):
`Δ u + k^2 u + k^2 β |u|^2 u = 0` in `Ω`, `∂u/∂ν = g` on `∂Ω`. -/
def IsClassicalKerrNeumannSolution
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℝ) (β g u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsClassicalVarLinearKerrNeumannSolution Ω k (fun _ ↦ 1) β g u

/-- Classical solution `u` to the general polynomial nonlinear PDE (236)–(238):
`Δ u + k^2 u + k^2 ∑_{l=2}^L β^{(l)}(x) u^l = 0` in `Ω`, `∂u/∂ν = g` on `∂Ω`. -/
def IsClassicalPolyNeumannSolution
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℝ) (L : ℕ)
    (β : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (g u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∃ W, IsOpen W ∧ closure Ω ⊆ W ∧ ContDiffOn ℝ 2 u W) ∧
    (∀ x ∈ Ω,
      Δ u x + k ^ 2 * u x + k ^ 2 * ∑ l ∈ Finset.Icc 2 L, β l x * u x ^ l = 0) ∧
    ∀ x ∈ frontier Ω,
      ⟪gradient u x, TauCeti.PDE.boundaryOutwardUnitNormal (closure Ω) x⟫_ℝ = g x

theorem isClassicalVarLinearBackgroundNeumannSolution_def
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℝ) (q g u₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsClassicalVarLinearBackgroundNeumannSolution Ω k q g u₀ =
      ((∃ W, IsOpen W ∧ closure Ω ⊆ W ∧ ContDiffOn ℝ 2 u₀ W) ∧
        (∀ x ∈ Ω, Δ u₀ x + k ^ 2 * q x * u₀ x = 0) ∧
        ∀ x ∈ frontier Ω,
          ⟪gradient u₀ x, TauCeti.PDE.boundaryOutwardUnitNormal (closure Ω) x⟫_ℝ = g x) := by
  rw [IsClassicalVarLinearBackgroundNeumannSolution]

@[simp]
theorem isClassicalVarLinearBackgroundNeumannSolution_iff
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {k : ℝ} {q g u₀ : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsClassicalVarLinearBackgroundNeumannSolution Ω k q g u₀ ↔
      (∃ W, IsOpen W ∧ closure Ω ⊆ W ∧ ContDiffOn ℝ 2 u₀ W) ∧
        (∀ x ∈ Ω, Δ u₀ x + k ^ 2 * q x * u₀ x = 0) ∧
        ∀ x ∈ frontier Ω,
          ⟪gradient u₀ x, TauCeti.PDE.boundaryOutwardUnitNormal (closure Ω) x⟫_ℝ = g x := by
  rw [isClassicalVarLinearBackgroundNeumannSolution_def]

theorem isClassicalBackgroundNeumannSolution_def
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℝ) (g u₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsClassicalBackgroundNeumannSolution Ω k g u₀ =
      IsClassicalVarLinearBackgroundNeumannSolution Ω k (fun _ ↦ 1) g u₀ := by
  rw [IsClassicalBackgroundNeumannSolution]

@[simp]
theorem isClassicalBackgroundNeumannSolution_iff
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {k : ℝ} {g u₀ : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsClassicalBackgroundNeumannSolution Ω k g u₀ ↔
      (∃ W, IsOpen W ∧ closure Ω ⊆ W ∧ ContDiffOn ℝ 2 u₀ W) ∧
        (∀ x ∈ Ω, Δ u₀ x + k ^ 2 * u₀ x = 0) ∧
        ∀ x ∈ frontier Ω,
          ⟪gradient u₀ x, TauCeti.PDE.boundaryOutwardUnitNormal (closure Ω) x⟫_ℝ = g x := by
  rw [isClassicalBackgroundNeumannSolution_def, isClassicalVarLinearBackgroundNeumannSolution_iff]
  simp

theorem isClassicalVarLinearKerrNeumannSolution_def
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℝ) (q β g u : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsClassicalVarLinearKerrNeumannSolution Ω k q β g u =
      ((∃ W, IsOpen W ∧ closure Ω ⊆ W ∧ ContDiffOn ℝ 2 u W) ∧
        (∀ x ∈ Ω, Δ u x + k ^ 2 * q x * u x + k ^ 2 * β x * (|u x| ^ 2 * u x) = 0) ∧
        ∀ x ∈ frontier Ω,
          ⟪gradient u x, TauCeti.PDE.boundaryOutwardUnitNormal (closure Ω) x⟫_ℝ = g x) := by
  rw [IsClassicalVarLinearKerrNeumannSolution]

@[simp]
theorem isClassicalVarLinearKerrNeumannSolution_iff
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {k : ℝ} {q β g u : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsClassicalVarLinearKerrNeumannSolution Ω k q β g u ↔
      (∃ W, IsOpen W ∧ closure Ω ⊆ W ∧ ContDiffOn ℝ 2 u W) ∧
        (∀ x ∈ Ω, Δ u x + k ^ 2 * q x * u x + k ^ 2 * β x * (|u x| ^ 2 * u x) = 0) ∧
        ∀ x ∈ frontier Ω,
          ⟪gradient u x, TauCeti.PDE.boundaryOutwardUnitNormal (closure Ω) x⟫_ℝ = g x := by
  rw [isClassicalVarLinearKerrNeumannSolution_def]

theorem isClassicalKerrNeumannSolution_def
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℝ) (β g u : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsClassicalKerrNeumannSolution Ω k β g u =
      IsClassicalVarLinearKerrNeumannSolution Ω k (fun _ ↦ 1) β g u := by
  rw [IsClassicalKerrNeumannSolution]

@[simp]
theorem isClassicalKerrNeumannSolution_iff
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {k : ℝ} {β g u : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsClassicalKerrNeumannSolution Ω k β g u ↔
      (∃ W, IsOpen W ∧ closure Ω ⊆ W ∧ ContDiffOn ℝ 2 u W) ∧
        (∀ x ∈ Ω, Δ u x + k ^ 2 * u x + k ^ 2 * β x * (|u x| ^ 2 * u x) = 0) ∧
        ∀ x ∈ frontier Ω,
          ⟪gradient u x, TauCeti.PDE.boundaryOutwardUnitNormal (closure Ω) x⟫_ℝ = g x := by
  rw [isClassicalKerrNeumannSolution_def, isClassicalVarLinearKerrNeumannSolution_iff]
  simp

theorem isClassicalPolyNeumannSolution_def
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℝ) (L : ℕ)
    (β : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (g u : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsClassicalPolyNeumannSolution Ω k L β g u =
      ((∃ W, IsOpen W ∧ closure Ω ⊆ W ∧ ContDiffOn ℝ 2 u W) ∧
        (∀ x ∈ Ω,
          Δ u x + k ^ 2 * u x + k ^ 2 * ∑ l ∈ Finset.Icc 2 L, β l x * u x ^ l = 0) ∧
        ∀ x ∈ frontier Ω,
          ⟪gradient u x, TauCeti.PDE.boundaryOutwardUnitNormal (closure Ω) x⟫_ℝ = g x) := by
  rw [IsClassicalPolyNeumannSolution]

@[simp]
theorem isClassicalPolyNeumannSolution_iff
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {k : ℝ} {L : ℕ}
    {β : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {g u : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsClassicalPolyNeumannSolution Ω k L β g u ↔
      (∃ W, IsOpen W ∧ closure Ω ⊆ W ∧ ContDiffOn ℝ 2 u W) ∧
        (∀ x ∈ Ω,
          Δ u x + k ^ 2 * u x + k ^ 2 * ∑ l ∈ Finset.Icc 2 L, β l x * u x ^ l = 0) ∧
        ∀ x ∈ frontier Ω,
          ⟪gradient u x, TauCeti.PDE.boundaryOutwardUnitNormal (closure Ω) x⟫_ℝ = g x := by
  rw [isClassicalPolyNeumannSolution_def]

/-- Neumann Green's kernel `G` for the variable-coefficient Helmholtz operator `Δ + k^2 q(y)` on
`Ω`: `L¹`-continuous on `closure Ω`, `C²` off the diagonal solving `Δ_y G(x, y) + k^2 q(y) G(x, y)
= 0` in `Ω \ {x}` with `∂G/∂ν_y = 0` on `∂Ω`, and satisfying the distributional Dirac equation
`∫_Ω G(x, y) (Δφ(y) + k^2 q(y) φ(y)) dy = φ(x)` for `φ ∈ C²_c(Ω)`. -/
def IsVarLinearNeumannGreenKernel (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℝ)
    (q : EuclideanSpace ℝ (Fin d) → ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsL1ContinuousKernel Ω G ∧
    (∀ x ∈ Ω, ∃ W, IsOpen W ∧ closure Ω ⊆ W ∧ ContDiffOn ℝ 2 (G x) (W \ {x}) ∧
      (∀ y ∈ Ω \ {x}, Δ (G x) y + k ^ 2 * q y * G x y = 0) ∧
      (∀ y ∈ frontier Ω,
        ⟪gradient (G x) y, TauCeti.PDE.boundaryOutwardUnitNormal (closure Ω) y⟫_ℝ = 0)) ∧
    (∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ y in Ω, G x y * (Δ φ y + k ^ 2 * q y * φ y) = φ x)

/-- Constant-coefficient Neumann Helmholtz Green's kernel (93)–(94):
`Δ_y G(x, y) + k^2 G(x, y) = δ(x - y)` in `Ω`, `∂G/∂ν_y = 0` on `∂Ω`. -/
def IsNeumannHelmholtzGreenKernel (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsVarLinearNeumannGreenKernel Ω k (fun _ ↦ 1) G

theorem isVarLinearNeumannGreenKernel_def (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℝ)
    (q : EuclideanSpace ℝ (Fin d) → ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsVarLinearNeumannGreenKernel Ω k q G =
      (IsL1ContinuousKernel Ω G ∧
        (∀ x ∈ Ω, ∃ W, IsOpen W ∧ closure Ω ⊆ W ∧ ContDiffOn ℝ 2 (G x) (W \ {x}) ∧
          (∀ y ∈ Ω \ {x}, Δ (G x) y + k ^ 2 * q y * G x y = 0) ∧
          (∀ y ∈ frontier Ω,
            ⟪gradient (G x) y, TauCeti.PDE.boundaryOutwardUnitNormal (closure Ω) y⟫_ℝ = 0)) ∧
        (∀ x ∈ Ω, ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ,
          ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
          ∫ y in Ω, G x y * (Δ φ y + k ^ 2 * q y * φ y) = φ x)) := by
  rw [IsVarLinearNeumannGreenKernel]

theorem isNeumannHelmholtzGreenKernel_def (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℝ)
    (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsNeumannHelmholtzGreenKernel Ω k G = IsVarLinearNeumannGreenKernel Ω k (fun _ ↦ 1) G := by
  rw [IsNeumannHelmholtzGreenKernel]

theorem IsVarLinearNeumannGreenKernel.isL1ContinuousKernel
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {k : ℝ} {q : EuclideanSpace ℝ (Fin d) → ℝ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsVarLinearNeumannGreenKernel Ω k q G) : IsL1ContinuousKernel Ω G :=
  hG.1

theorem IsNeumannHelmholtzGreenKernel.isL1ContinuousKernel
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {k : ℝ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsNeumannHelmholtzGreenKernel Ω k G) : IsL1ContinuousKernel Ω G :=
  hG.1

private lemma integrableOn_kernel_mul_continuousOn
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsL1ContinuousKernel Ω G) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure Ω)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f (closure Ω)) :
    IntegrableOn (fun y ↦ G x y * f y) Ω MeasureTheory.volume := by
  obtain ⟨C, hC⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hf
  have hf_aesm : AEStronglyMeasurable f (MeasureTheory.volume.restrict Ω) :=
    (hf.aestronglyMeasurable isClosed_closure.measurableSet).mono_set subset_closure
  have hf_bdd : ∀ᵐ y ∂(MeasureTheory.volume.restrict Ω), ‖f y‖ ≤ C := by
    filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with y hy
    exact hC y (subset_closure hy)
  exact ((hG.integrableOn hx).bdd_mul hf_aesm hf_bdd).congr
    (Eventually.of_forall fun y ↦ mul_comm _ _)

/-- Green's representation formula for a `C²(Ω̄)` test function `w` with homogeneous Neumann
boundary condition `∂w/∂ν = 0` on `∂Ω`: `w(x) = ∫_Ω G(x, y) (Δw(y) + k^2 q(y) w(y)) dy`. -/
theorem IsVarLinearNeumannGreenKernel.representation_zeroNeumann
    (hd : 2 ≤ d) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {k : ℝ} {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : ContinuousOn q (closure Ω))
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsVarLinearNeumannGreenKernel Ω k q G)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} {Ww : Set (EuclideanSpace ℝ (Fin d))}
    (hWw : IsOpen Ww) (hsub_w : closure Ω ⊆ Ww) (hw : ContDiffOn ℝ 2 w Ww)
    (hw_bc : ∀ y ∈ frontier Ω,
      ⟪gradient w y, TauCeti.PDE.boundaryOutwardUnitNormal (closure Ω) y⟫_ℝ = 0)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    ∫ y in Ω, G x y * (Δ w y + k ^ 2 * q y * w y) = w x := by
  have hΩ_open : IsOpen Ω := hΩ.isOpen
  have hxcl : x ∈ closure Ω := subset_closure hx
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hΩ_open x hx
  let r : ℝ := R / 2
  have hr_pos : 0 < r := half_pos hR_pos
  have hcr_sub : Metric.closedBall x r ⊆ Ω :=
    (Metric.closedBall_subset_ball (half_lt_self hR_pos)).trans hR_sub
  obtain ⟨η, hη_cd, _, hη_one, hη_cs, hη_supp⟩ :=
    (isCompact_closedBall x r).exists_contDiff_cutoff hΩ_open hcr_sub
  have hx_int : x ∈ interior (η ⁻¹' {1}) := hη_one (Metric.mem_closedBall_self hr_pos.le)
  have hηx : η x = 1 := interior_subset hx_int
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ η y * w y
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (1 - η y) * w y
  have hφ_cd : ContDiff ℝ 2 φ :=
    hw.contDiff_smul_of_tsupport_subset hWw
      ((hη_cd.of_le (m := (2 : ℕ)) (by norm_num)).contDiffOn)
      (hη_supp.trans (subset_closure.trans hsub_w))
  have hφ_cs : HasCompactSupport φ := hη_cs.mul_right
  have hφ_supp : tsupport φ ⊆ Ω :=
    Subset.trans (tsupport_mul_subset_left (f := η) (g := w)) hη_supp
  have hφ_int := hG.2.2 x hx φ hφ_cd hφ_cs hφ_supp
  have hψ_cd : ContDiffOn ℝ 2 ψ Ww :=
    (((contDiff_const (c := (1 : ℝ))).sub hη_cd).of_le
      (m := (2 : ℕ)) (by norm_num)).contDiffOn.mul hw
  obtain ⟨W, hW_open, hcl_W, hGx_cd, hGx_pde, hGx_bc⟩ := hG.2.1 x hx
  let U : Set (EuclideanSpace ℝ (Fin d)) := W ∩ Ww
  have hU_open : IsOpen U := hW_open.inter hWw
  have hcl_U : closure Ω ⊆ U := subset_inter hcl_W hsub_w
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ ψ y • gradient (G x) y - G x y • gradient ψ y
  have hF_cd : ContDiffOn ℝ 1 F U := by
    rw [hU_open.contDiffOn_iff]
    intro y hyU
    by_cases hyx : y = x
    · subst hyx
      have hevF : F =ᶠ[𝓝 y] 0 := by
        filter_upwards [isOpen_interior.mem_nhds hx_int] with z hz
        have hηz : η z = 1 := interior_subset hz
        have hevψ_z : ψ =ᶠ[𝓝 z] 0 := by
          filter_upwards [isOpen_interior.mem_nhds hz] with u hu
          have hηu : η u = 1 := interior_subset hu
          simp [ψ, hηu]
        have hgrad_z : gradient ψ z = 0 := by
          simp [gradient, hevψ_z.fderiv_eq]
        simp [F, ψ, hηz, hgrad_z]
      exact (contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin d)))).congr_of_eventuallyEq hevF
    · have hy_mem : y ∈ U \ {x} := ⟨hyU, hyx⟩
      have hUx_open : IsOpen (U \ {x}) := hU_open.sdiff isClosed_singleton
      have hGx_at : ContDiffAt ℝ 2 (G x) y :=
        (hGx_cd.mono (sdiff_subset_sdiff_left inter_subset_left)).contDiffAt
          (hUx_open.mem_nhds hy_mem)
      have hψ_at : ContDiffAt ℝ 2 ψ y :=
        (hψ_cd.mono (sdiff_subset.trans inter_subset_right)).contDiffAt
          (hUx_open.mem_nhds hy_mem)
      have hgradGx_at : ContDiffAt ℝ 1 (gradient (G x)) y := hGx_at.gradient_right (by norm_num)
      have hgradψ_at : ContDiffAt ℝ 1 (gradient ψ) y := hψ_at.gradient_right (by norm_num)
      exact ((hψ_at.of_le (by simp)).smul hgradGx_at).sub
        ((hGx_at.of_le (by simp)).smul hgradψ_at)
  have hgg := TauCeti.PDE.gaussGreen_outward hd
    (TauCeti.PDE.IsCompactSmoothDomain.of_isSmoothBoundedDomain hΩ) hU_open hcl_U hF_cd
  have hvol_ae : (closure Ω : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[MeasureTheory.volume] Ω := by
    have hnull : MeasureTheory.volume (closure Ω \ Ω) = 0 :=
      measure_mono_null
        (show closure Ω \ Ω ⊆ frontier Ω from fun y hy ↦
          ⟨hy.1, by rw [hΩ_open.interior_eq]; exact hy.2⟩)
        (volume_frontier_eq_zero hd hΩ)
    refine eventuallyEqSet_iff.mpr ?_
    filter_upwards [compl_mem_ae_iff.mpr hnull] with y hy
    exact ⟨fun h ↦ by_contra fun hnΩ ↦ hy ⟨h, hnΩ⟩, fun h ↦ subset_closure h⟩
  have h_no_atom : MeasureTheory.volume ({x} : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
    have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
    exact MeasureTheory.measure_singleton x
  have hpt_ae : (Ω : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[MeasureTheory.volume] (Ω \ {x}) := by
    refine eventuallyEqSet_iff.mpr ?_
    filter_upwards [compl_mem_ae_iff.mpr h_no_atom] with y hy
    exact ⟨fun h ↦ ⟨h, hy⟩, fun h ↦ h.1⟩
  have hdiv_eq : ∀ y ∈ Ω \ {x},
      TauCeti.PDE.divVec F y = -(G x y * (Δ ψ y + k ^ 2 * q y * ψ y)) := by
    intro y hy
    have hyU : y ∈ U \ {x} := ⟨hcl_U (subset_closure hy.1), hy.2⟩
    have hUx_open : IsOpen (U \ {x}) := hU_open.sdiff isClosed_singleton
    have hGx_at : ContDiffAt ℝ 2 (G x) y :=
      (hGx_cd.mono (sdiff_subset_sdiff_left inter_subset_left)).contDiffAt (hUx_open.mem_nhds hyU)
    have hψ_at : ContDiffAt ℝ 2 ψ y :=
      (hψ_cd.mono (sdiff_subset.trans inter_subset_right)).contDiffAt (hUx_open.mem_nhds hyU)
    have hgradGx_at : ContDiffAt ℝ 1 (gradient (G x)) y := hGx_at.gradient_right (by norm_num)
    have hgradψ_at : ContDiffAt ℝ 1 (gradient ψ) y := hψ_at.gradient_right (by norm_num)
    have hF_fun : F = fun z ↦ ψ z • gradient (G x) z + (-G x z) • gradient ψ z := by
      ext z i
      simp [F, sub_eq_add_neg, neg_smul]
    rw [hF_fun]
    have hd1 : DifferentiableAt ℝ (fun z ↦ ψ z • gradient (G x) z) y :=
      (hψ_at.differentiableAt (by simp)).smul (hgradGx_at.differentiableAt (by simp))
    have hd2 : DifferentiableAt ℝ (fun z ↦ (-G x z) • gradient ψ z) y :=
      (hGx_at.differentiableAt (by simp)).neg.smul (hgradψ_at.differentiableAt (by simp))
    rw [TauCeti.PDE.divVec_add hd1 hd2,
      TauCeti.PDE.divVec_smul_fun (hψ_at.differentiableAt (by simp))
        (hgradGx_at.differentiableAt (by simp)),
      TauCeti.PDE.divVec_smul_fun (f := fun z ↦ -G x z)
        (hGx_at.differentiableAt (by simp)).neg
        (hgradψ_at.differentiableAt (by simp)),
      TauCeti.PDE.divVec_gradient_eq_laplacian hGx_at,
      TauCeti.PDE.divVec_gradient_eq_laplacian hψ_at]
    have hgrad_neg : gradient (fun z ↦ -G x z) y = -gradient (G x) y := by
      simp [gradient]
    rw [hgrad_neg, inner_neg_left, real_inner_comm (gradient ψ y) (gradient (G x) y)]
    have hpde := hGx_pde y hy
    have hlapG : Δ (G x) y = -(k ^ 2 * q y * G x y) := by linarith
    rw [hlapG]
    ring
  have hsurf_zero : ∫ y, ⟪F y, TauCeti.PDE.boundaryOutwardUnitNormal (closure Ω) y⟫_ℝ ∂(
      TauCeti.PDE.surfaceMeasure (closure Ω)) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier (closure Ω)] with y hyfr_cl
    have hyfr : y ∈ frontier Ω := frontier_closure_subset hyfr_cl
    have hy_not_Ω : y ∉ Ω := by
      intro hmem
      exact hyfr.2 (hΩ_open.interior_eq.symm ▸ hmem)
    have hy_not_supp : y ∉ tsupport η := fun h ↦ hy_not_Ω (hη_supp h)
    have hevη : η =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hy_not_supp
    have hηy : η y = 0 := hevη.eq_of_nhds
    have hevψ : ψ =ᶠ[𝓝 y] w := by
      filter_upwards [hevη] with z hz
      simp [ψ, hz]
    have hψy : ψ y = w y := by simp [ψ, hηy]
    have hgradψ : gradient ψ y = gradient w y := by
      simp [gradient, hevψ.fderiv_eq]
    change ⟪F y, TauCeti.PDE.boundaryOutwardUnitNormal (closure Ω) y⟫_ℝ = 0
    simp only [F, inner_sub_left, real_inner_smul_left, hψy, hgradψ, hGx_bc y hyfr, hw_bc y hyfr,
      mul_zero, sub_self]
  rw [Measure.restrict_congr_set hvol_ae, Measure.restrict_congr_set hpt_ae] at hgg
  rw [setIntegral_congr_fun (hΩ_open.measurableSet.diff (measurableSet_singleton x)) hdiv_eq] at hgg
  rw [← Measure.restrict_congr_set hpt_ae, integral_neg, hsurf_zero] at hgg
  have hψ_int_eq : ∫ y in Ω, G x y * (Δ ψ y + k ^ 2 * q y * ψ y) = 0 := by linarith
  have hφ_cont : ContinuousOn (fun y ↦ Δ φ y + k ^ 2 * q y * φ y) (closure Ω) :=
    (hφ_cd.continuous_laplacian.continuousOn).add
      ((continuousOn_const.mul hq).mul hφ_cd.continuous.continuousOn)
  have hψ_cont : ContinuousOn (fun y ↦ Δ ψ y + k ^ 2 * q y * ψ y) (closure Ω) :=
    ((hψ_cd.continuousOn_laplacian hWw).mono hsub_w).add
      ((continuousOn_const.mul hq).mul (hψ_cd.continuousOn.mono hsub_w))
  have hint_φ := integrableOn_kernel_mul_continuousOn hΩ hG.1 hxcl hφ_cont
  have hint_ψ := integrableOn_kernel_mul_continuousOn hΩ hG.1 hxcl hψ_cont
  have hsum_eq : ∀ y ∈ Ω, G x y * (Δ w y + k ^ 2 * q y * w y) =
      G x y * (Δ φ y + k ^ 2 * q y * φ y) + G x y * (Δ ψ y + k ^ 2 * q y * ψ y) := by
    intro y hy
    have hw_eq : w = φ + ψ := by
      ext z
      simp [φ, ψ]
      ring
    have hφ_at : ContDiffAt ℝ 2 φ y := hφ_cd.contDiffAt
    have hψ_at : ContDiffAt ℝ 2 ψ y := hψ_cd.contDiffAt (hWw.mem_nhds (hsub_w (subset_closure hy)))
    have hlap : Δ w y = Δ φ y + Δ ψ y := by
      rw [hw_eq]
      exact hφ_at.laplacian_add hψ_at
    have hval : w y = φ y + ψ y := by simp [φ, ψ]; ring
    rw [hlap, hval]
    ring
  rw [setIntegral_congr_fun hΩ.isOpen.measurableSet hsum_eq,
    integral_add hint_φ hint_ψ, hφ_int, hψ_int_eq, add_zero]
  simp [φ, hηx]

/-- Variable-coefficient Kerr PDE-to-integral-equation theorem (`Remark`, lines 77–79):
if `u₀` solves the variable-coefficient background Neumann problem and `u` solves the
variable-coefficient Kerr PDE with the same boundary data `g`, then `u` obeys the integral
equation `u(x) = u₀(x) - k^2 ∫_Ω G(x, y) β(y) u(y)^3 dy` on `Ω`. -/
theorem IsVarLinearNeumannGreenKernel.integralEquation_of_kerr_solution
    (hd : 2 ≤ d) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {k : ℝ} {q β g u₀ u : EuclideanSpace ℝ (Fin d) → ℝ} (hq : ContinuousOn q (closure Ω))
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsVarLinearNeumannGreenKernel Ω k q G)
    (hu₀ : IsClassicalVarLinearBackgroundNeumannSolution Ω k q g u₀)
    (hu : IsClassicalVarLinearKerrNeumannSolution Ω k q β g u)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    u x = u₀ x - k ^ 2 * ∫ y in Ω, G x y * β y * u y ^ 3 := by
  obtain ⟨W₀, hW₀, hsub₀, hu₀_cd⟩ := hu₀.1
  obtain ⟨Wu, hWu, hsub_u, hu_cd⟩ := hu.1
  let Ww : Set (EuclideanSpace ℝ (Fin d)) := Wu ∩ W₀
  have hWw : IsOpen Ww := hWu.inter hW₀
  have hsub_w : closure Ω ⊆ Ww := subset_inter hsub_u hsub₀
  let w : EuclideanSpace ℝ (Fin d) → ℝ := u - u₀
  have hw_cd : ContDiffOn ℝ 2 w Ww :=
    (hu_cd.mono inter_subset_left).sub (hu₀_cd.mono inter_subset_right)
  have hw_bc : ∀ y ∈ frontier Ω,
      ⟪gradient w y, TauCeti.PDE.boundaryOutwardUnitNormal (closure Ω) y⟫_ℝ = 0 := by
    intro y hy
    have hwu : ContDiffAt ℝ 2 u y :=
      hu_cd.contDiffAt (hWu.mem_nhds (hsub_u (frontier_subset_closure hy)))
    have hwu₀ : ContDiffAt ℝ 2 u₀ y :=
      hu₀_cd.contDiffAt (hW₀.mem_nhds (hsub₀ (frontier_subset_closure hy)))
    have hgrad : gradient w y = gradient u y - gradient u₀ y := by
      simp [w, gradient, fderiv_sub (hwu.differentiableAt (by simp))
        (hwu₀.differentiableAt (by simp))]
    rw [hgrad, inner_sub_left, hu.2.2 y hy, hu₀.2.2 y hy, sub_self]
  have hrep := hG.representation_zeroNeumann hd hΩ hq hWw hsub_w hw_cd hw_bc hx
  have h_integrand : ∀ y ∈ Ω,
      G x y * (Δ w y + k ^ 2 * q y * w y) = -k ^ 2 * (G x y * β y * u y ^ 3) := by
    intro y hy
    have hwu : ContDiffAt ℝ 2 u y := hu_cd.contDiffAt (hWu.mem_nhds (hsub_u (subset_closure hy)))
    have hwu₀ : ContDiffAt ℝ 2 u₀ y :=
      hu₀_cd.contDiffAt (hW₀.mem_nhds (hsub₀ (subset_closure hy)))
    have hlap : Δ w y = Δ u y - Δ u₀ y := hwu.laplacian_sub hwu₀
    have hpde := hu.2.1 y hy
    have hpde₀ := hu₀.2.1 y hy
    have hcub : |u y| ^ 2 * u y = u y ^ 3 := by
      rw [sq_abs]
      ring
    rw [hcub] at hpde
    have hwy : w y = u y - u₀ y := rfl
    rw [hlap, hwy]
    have hlhs : Δ u y - Δ u₀ y + k ^ 2 * q y * (u y - u₀ y) =
        (Δ u y + k ^ 2 * q y * u y) - (Δ u₀ y + k ^ 2 * q y * u₀ y) := by ring
    rw [hlhs, hpde₀, sub_zero]
    have hval : Δ u y + k ^ 2 * q y * u y = -(k ^ 2 * β y * u y ^ 3) := by linarith
    rw [hval]
    ring
  rw [setIntegral_congr_fun hΩ.isOpen.measurableSet h_integrand, integral_const_mul] at hrep
  change -k ^ 2 * ∫ y in Ω, G x y * β y * u y ^ 3 = u x - u₀ x at hrep
  linarith

/-- Kerr PDE-to-integral-equation theorem (eq. (89)): if `u₀` solves (84)–(86), `u` solves
(71)–(74), and `G` is a Neumann Helmholtz Green's kernel (93)–(94), then
`u(x) = u₀(x) - k^2 ∫_Ω G(x, y) β(y) u(y)^3 dy` for all `x ∈ Ω`. -/
theorem IsNeumannHelmholtzGreenKernel.integralEquation_of_solution
    (hd : 2 ≤ d) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {k : ℝ} {β g u₀ u : EuclideanSpace ℝ (Fin d) → ℝ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsNeumannHelmholtzGreenKernel Ω k G)
    (hu₀ : IsClassicalBackgroundNeumannSolution Ω k g u₀)
    (hu : IsClassicalKerrNeumannSolution Ω k β g u)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    u x = u₀ x - k ^ 2 * ∫ y in Ω, G x y * β y * u y ^ 3 :=
  hG.integralEquation_of_kerr_solution hd hΩ continuousOn_const hu₀ hu hx

/-- General polynomial PDE-to-integral-equation theorem (§5 eq. (236)):
`u(x) = u₀(x) - k^2 ∫_Ω G(x, y) (∑_{l=2}^L β^{(l)}(y) u(y)^l) dy` for all `x ∈ Ω`. -/
theorem IsNeumannHelmholtzGreenKernel.integralEquation_of_poly_solution
    (hd : 2 ≤ d) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {k : ℝ} {L : ℕ} {β : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {g u₀ u : EuclideanSpace ℝ (Fin d) → ℝ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsNeumannHelmholtzGreenKernel Ω k G)
    (hu₀ : IsClassicalBackgroundNeumannSolution Ω k g u₀)
    (hu : IsClassicalPolyNeumannSolution Ω k L β g u)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    u x = u₀ x - k ^ 2 * ∫ y in Ω, G x y * ∑ l ∈ Finset.Icc 2 L, β l y * u y ^ l := by
  obtain ⟨W₀, hW₀, hsub₀, hu₀_cd⟩ := hu₀.1
  obtain ⟨Wu, hWu, hsub_u, hu_cd⟩ := hu.1
  let Ww : Set (EuclideanSpace ℝ (Fin d)) := Wu ∩ W₀
  have hWw : IsOpen Ww := hWu.inter hW₀
  have hsub_w : closure Ω ⊆ Ww := subset_inter hsub_u hsub₀
  let w : EuclideanSpace ℝ (Fin d) → ℝ := u - u₀
  have hw_cd : ContDiffOn ℝ 2 w Ww :=
    (hu_cd.mono inter_subset_left).sub (hu₀_cd.mono inter_subset_right)
  have hw_bc : ∀ y ∈ frontier Ω,
      ⟪gradient w y, TauCeti.PDE.boundaryOutwardUnitNormal (closure Ω) y⟫_ℝ = 0 := by
    intro y hy
    have hwu : ContDiffAt ℝ 2 u y :=
      hu_cd.contDiffAt (hWu.mem_nhds (hsub_u (frontier_subset_closure hy)))
    have hwu₀ : ContDiffAt ℝ 2 u₀ y :=
      hu₀_cd.contDiffAt (hW₀.mem_nhds (hsub₀ (frontier_subset_closure hy)))
    have hgrad : gradient w y = gradient u y - gradient u₀ y := by
      simp [w, gradient, fderiv_sub (hwu.differentiableAt (by simp))
        (hwu₀.differentiableAt (by simp))]
    rw [hgrad, inner_sub_left, hu.2.2 y hy, hu₀.2.2 y hy, sub_self]
  have hrep := hG.representation_zeroNeumann hd hΩ continuousOn_const hWw hsub_w hw_cd hw_bc hx
  have h_integrand : ∀ y ∈ Ω,
      G x y * (Δ w y + k ^ 2 * (1 : ℝ) * w y) =
        -k ^ 2 * (G x y * ∑ l ∈ Finset.Icc 2 L, β l y * u y ^ l) := by
    intro y hy
    have hwu : ContDiffAt ℝ 2 u y := hu_cd.contDiffAt (hWu.mem_nhds (hsub_u (subset_closure hy)))
    have hwu₀ : ContDiffAt ℝ 2 u₀ y :=
      hu₀_cd.contDiffAt (hW₀.mem_nhds (hsub₀ (subset_closure hy)))
    have hlap : Δ w y = Δ u y - Δ u₀ y := hwu.laplacian_sub hwu₀
    have hpde := hu.2.1 y hy
    have hpde₀ := hu₀.2.1 y hy
    have hwy : w y = u y - u₀ y := rfl
    rw [hlap, hwy, mul_one]
    have h0 : Δ u₀ y + k ^ 2 * u₀ y = 0 := by simpa using hpde₀
    have hval : Δ u y - Δ u₀ y + k ^ 2 * (u y - u₀ y) =
        -(k ^ 2 * ∑ l ∈ Finset.Icc 2 L, β l y * u y ^ l) := by linarith
    rw [hval]
    ring
  rw [setIntegral_congr_fun hΩ.isOpen.measurableSet h_integrand, integral_const_mul] at hrep
  change -k ^ 2 * ∫ y in Ω, G x y * ∑ l ∈ Finset.Icc 2 L, β l y * u y ^ l = u x - u₀ x at hrep
  linarith

/-- Any Neumann Helmholtz Green's kernel on a nonempty smooth bounded domain (`2 ≤ d`) with
`k ≠ 0` satisfies `1 ≤ kernelMu Ω k G` (in particular `0 < kernelMu Ω k G`). -/
theorem IsNeumannHelmholtzGreenKernel.one_le_kernelMu
    (hd : 2 ≤ d) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    (hne : Ω.Nonempty) {k : ℝ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : IsNeumannHelmholtzGreenKernel Ω k G) :
    1 ≤ kernelMu Ω k G := by
  obtain ⟨x, hx⟩ := hne
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ 1
  have hw_cd : ContDiffOn ℝ 2 w Set.univ := (contDiff_const (c := (1 : ℝ))).contDiffOn
  have hw_bc : ∀ y ∈ frontier Ω,
      ⟪gradient w y, TauCeti.PDE.boundaryOutwardUnitNormal (closure Ω) y⟫_ℝ = 0 := by
    intro y _
    simp [w]
  have hrep := hG.representation_zeroNeumann hd hΩ continuousOn_const isOpen_univ (subset_univ _)
    hw_cd hw_bc hx
  have h_integrand : ∀ y ∈ Ω, G x y * (Δ w y + k ^ 2 * (1 : ℝ) * w y) = k ^ 2 * G x y := by
    intro y _
    have hlap : Δ w y = 0 := by simp [w, InnerProductSpace.laplacian_const]
    simp [w, hlap, mul_comm]
  rw [setIntegral_congr_fun hΩ.isOpen.measurableSet h_integrand, integral_const_mul] at hrep
  have hw1 : w x = 1 := rfl
  rw [hw1] at hrep
  have h_le : k ^ 2 * ∫ y in Ω, G x y ≤ k ^ 2 * ∫ y in Ω, |G x y| := by
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg k)
    exact integral_mono (hG.1.integrableOn (subset_closure hx))
      (hG.1.integrableOn (subset_closure hx)).norm (fun y ↦ le_abs_self (G x y))
  have hμ := mul_integral_abs_le_kernelMu hΩ k hG.1 (subset_closure hx)
  linarith

end ClassicalPDEAndGreen

end Papers.arxiv_2410_04998
