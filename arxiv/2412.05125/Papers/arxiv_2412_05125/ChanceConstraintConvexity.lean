module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rene Henrion, Georg Stadler, Florian
   Wechsung, "Optimal control under uncertainty with joint chance state constraints:
   almost-everywhere bounds, variance reduction, and application to (bi-)linear elliptic PDEs",
   arXiv:2412.05125, https://arxiv.org/abs/2412.05125. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.Duality.Basic
public import PaperLib.Analysis.Variational.DirectMethod
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.Convex.LogConcave

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Convexity, Weak Semicontinuity, and Existence for Joint Chance State Constraints

This module formalizes Section 2 and the Appendix of R. Henrion, G. Stadler, and F. Wechsung,
*Optimal control under uncertainty with joint chance state constraints: almost-everywhere bounds,
variance reduction, and application to (bi-)linear elliptic PDEs* (`arXiv:2412.05125`).

## Main declarations

* `Papers.arxiv_2412_05125.IsWeakSeqContinuousMap`,
  `Papers.arxiv_2412_05125.IsWeakSeqUpperSemicontinuous`: weak sequential continuity and weak
  sequential upper semicontinuity API.
* `Papers.arxiv_2412_05125.convexitylemma_measure`,
  `Papers.arxiv_2412_05125.convexitylemma_real`,
  `Papers.arxiv_2412_05125.convexitylemma`: convexity of superlevel sets
  `{u | P(g(u, ζ) ∈ K) ≥ p}` for linear `g : U × ℝ^n → Ytilde`, convex `K`, and random vectors
  `ζ` with log-concave density via Prékopa–Leindler on open convex interiors.
* `Papers.arxiv_2412_05125.wsus_limsup`,
  `Papers.arxiv_2412_05125.wsus_isWeakSeqUpperSemicontinuous`,
  `Papers.arxiv_2412_05125.wsus`: measurability and weak sequential upper semicontinuity of
  `u ↦ P(g(u, ζ) ∈ K)` when `K` is weakly closed and `g` is weakly sequentially continuous.
* `Papers.arxiv_2412_05125.randomParameter`, `Papers.arxiv_2412_05125.stateResponse`,
  `Papers.arxiv_2412_05125.solutionOp`, `Papers.arxiv_2412_05125.kHat`,
  `Papers.arxiv_2412_05125.chanceEvent`, `Papers.arxiv_2412_05125.probFunc`,
  `Papers.arxiv_2412_05125.probFeasible`: Section 2 linear PDE chance-constraint formulation with
  almost-everywhere `L^2` bounds and Banach/Sobolev embedding `ιY : Y →L[ℝ] Lp ℝ 2 μ`.
* `Papers.arxiv_2412_05125.structprop`, `Papers.arxiv_2412_05125.optprob`: well-definedness,
  weak sequential upper semicontinuity, weak sequential closedness, convexity under log-concave
  densities, and existence/uniqueness of optimal controls in `L^2(𝒟)` under standard Lean axioms.
* `Papers.arxiv_2412_05125.sobolev_gaussian_chanceConstraint_witness`,
  `Papers.arxiv_2412_05125.not_convex_probFeasible_of_non_logConcave`,
  `Papers.arxiv_2412_05125.not_unique_optprob_of_not_strictConvex`: non-degenerate Sobolev-PDE
  and multivariate-Gaussian instantiation on `W1p0` over `(0, 1) ⊂ ℝ`, plus sharpness
  counterexamples.

## Source correspondence

* `chance-notes.tex`, Appendix (`convexitylemma`):
  `linearPreimageSlice`, `prekopaLeindler_withDensity_convex`, `convexitylemma_measure`,
  `convexitylemma`.
* `chance-notes.tex`, Appendix (`wsus`):
  `isClosed_preimage_of_isWeakSeqContinuous`, `wsus_limsup`, `wsus_isWeakSeqUpperSemicontinuous`,
  `wsus`.
* `chance-notes.tex`, Section 2 (`structprop`, `optprob`):
  `randomParameter`, `stateResponse`, `solutionOp`, `kHat`, `chanceEvent`, `probFunc`,
  `probFeasible`, `structprop`, `optprob`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Bornology Filter MeasureTheory MeasureTheory.Measure Metric Set Topology
open scoped BigOperators ENNReal InnerProductSpace Pointwise

namespace Papers.arxiv_2412_05125

/-! ### Weak sequential continuity and upper semicontinuity -/

section WeakSeqAPI

/-- A map `g : X → Y` between real topological vector spaces is weakly sequentially continuous if
weak convergence `x_k ⇀ x` in `X` implies `g(x_k) ⇀ g(x)` in `Y`. -/
def IsWeakSeqContinuousMap {X Y : Type*} [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]
    [AddCommMonoid Y] [Module ℝ Y] [TopologicalSpace Y] (g : X → Y) : Prop :=
  ∀ ⦃x : ℕ → X⦄ ⦃x_bar : X⦄,
    Tendsto (fun k ↦ toWeakSpace ℝ X (x k)) atTop (𝓝 (toWeakSpace ℝ X x_bar)) →
    Tendsto (fun k ↦ toWeakSpace ℝ Y (g (x k))) atTop (𝓝 (toWeakSpace ℝ Y (g x_bar)))

/-- Definitional characterization of `IsWeakSeqContinuousMap`. -/
theorem isWeakSeqContinuousMap_def {X Y : Type*} [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]
    [AddCommMonoid Y] [Module ℝ Y] [TopologicalSpace Y] (g : X → Y) :
    IsWeakSeqContinuousMap g ↔
      ∀ ⦃x : ℕ → X⦄ ⦃x_bar : X⦄,
        Tendsto (fun k ↦ toWeakSpace ℝ X (x k)) atTop (𝓝 (toWeakSpace ℝ X x_bar)) →
        Tendsto (fun k ↦ toWeakSpace ℝ Y (g (x k))) atTop (𝓝 (toWeakSpace ℝ Y (g x_bar))) :=
  Iff.rfl

/-- Simp characterization of `IsWeakSeqContinuousMap`. -/
@[simp, grind =]
theorem isWeakSeqContinuousMap_iff {X Y : Type*} [AddCommMonoid X] [Module ℝ X]
    [TopologicalSpace X] [AddCommMonoid Y] [Module ℝ Y] [TopologicalSpace Y] {g : X → Y} :
    IsWeakSeqContinuousMap g ↔
      ∀ ⦃x : ℕ → X⦄ ⦃x_bar : X⦄,
        Tendsto (fun k ↦ toWeakSpace ℝ X (x k)) atTop (𝓝 (toWeakSpace ℝ X x_bar)) →
        Tendsto (fun k ↦ toWeakSpace ℝ Y (g (x k))) atTop (𝓝 (toWeakSpace ℝ Y (g x_bar))) :=
  Iff.rfl

/-- Every continuous linear map between real locally convex topological vector spaces is weakly
sequentially continuous. -/
theorem isWeakSeqContinuousMap_of_clm {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] (g : X →L[ℝ] Y) :
    IsWeakSeqContinuousMap g := by
  intro x x_bar hx
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hx ⊢
  intro ℓ
  simpa only [ContinuousLinearMap.comp_apply] using hx (ℓ.comp g)

/-- Weak convergence in `U × ℝ^n` is equivalent to weak convergence in `U` and norm convergence
in `ℝ^n`. -/
theorem tendsto_toWeakSpace_prod_iff {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {n : ℕ} {u : ℕ → U} {u_bar : U} {z : ℕ → EuclideanSpace ℝ (Fin n)}
    {z_bar : EuclideanSpace ℝ (Fin n)} :
    Tendsto (fun k ↦ toWeakSpace ℝ (U × EuclideanSpace ℝ (Fin n)) (u k, z k)) atTop
        (𝓝 (toWeakSpace ℝ (U × EuclideanSpace ℝ (Fin n)) (u_bar, z_bar))) ↔
      Tendsto (fun k ↦ toWeakSpace ℝ U (u k)) atTop (𝓝 (toWeakSpace ℝ U u_bar)) ∧
        Tendsto z atTop (𝓝 z_bar) := by
  constructor
  · intro h
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at h
    refine ⟨?_, ?_⟩
    · rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
      intro f
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst'] using
        h (f.comp (ContinuousLinearMap.fst ℝ U (EuclideanSpace ℝ (Fin n))))
    · have hcoord : ∀ i : Fin n, Tendsto (fun k ↦ z k i) atTop (𝓝 (z_bar i)) := fun i ↦ by
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
          EuclideanSpace.coe_proj] using
          h ((EuclideanSpace.proj i).comp
            (ContinuousLinearMap.snd ℝ U (EuclideanSpace ℝ (Fin n))))
      have hpi := ((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).tendsto
        (WithLp.ofLp z_bar)).comp (tendsto_pi_nhds.mpr hcoord)
      simpa only [Function.comp_def, WithLp.toLp_ofLp] using hpi
  · rintro ⟨hu, hz⟩
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hu ⊢
    intro ℓ
    have h1 := hu (ℓ.comp (ContinuousLinearMap.inl ℝ U (EuclideanSpace ℝ (Fin n))))
    have h2 := ((ℓ.comp (ContinuousLinearMap.inr ℝ U (EuclideanSpace ℝ (Fin n)))).continuous
      |>.tendsto z_bar).comp hz
    have hadd := h1.add h2
    have hdecomp (a : U) (b : EuclideanSpace ℝ (Fin n)) :
        (ℓ.comp (ContinuousLinearMap.inl ℝ U (EuclideanSpace ℝ (Fin n)))) a +
          (ℓ.comp (ContinuousLinearMap.inr ℝ U (EuclideanSpace ℝ (Fin n)))) b = ℓ (a, b) := by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
        ContinuousLinearMap.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
    simpa only [Function.comp_def, hdecomp] using hadd

/-- Componentwise characterization of weak sequential continuity on `U × ℝ^n`. -/
theorem isWeakSeqContinuousMap_prod_iff {U Ytilde : Type*} [NormedAddCommGroup U]
    [NormedSpace ℝ U] [AddCommMonoid Ytilde] [Module ℝ Ytilde] [TopologicalSpace Ytilde] {n : ℕ}
    {g : U × EuclideanSpace ℝ (Fin n) → Ytilde} :
    IsWeakSeqContinuousMap g ↔
      ∀ ⦃u : ℕ → U⦄ ⦃u_bar : U⦄ ⦃z : ℕ → EuclideanSpace ℝ (Fin n)⦄
        ⦃z_bar : EuclideanSpace ℝ (Fin n)⦄,
        Tendsto (fun k ↦ toWeakSpace ℝ U (u k)) atTop (𝓝 (toWeakSpace ℝ U u_bar)) →
        Tendsto z atTop (𝓝 z_bar) →
        Tendsto (fun k ↦ toWeakSpace ℝ Ytilde (g (u k, z k))) atTop
          (𝓝 (toWeakSpace ℝ Ytilde (g (u_bar, z_bar)))) := by
  constructor
  · intro hg u u_bar z z_bar hu hz
    exact hg (tendsto_toWeakSpace_prod_iff.mpr ⟨hu, hz⟩)
  · intro hg x x_bar hx
    have hx' := tendsto_toWeakSpace_prod_iff (u := fun k ↦ (x k).1) (u_bar := x_bar.1)
      (z := fun k ↦ (x k).2) (z_bar := x_bar.2) |>.mp hx
    exact hg hx'.1 hx'.2

/-- A real-valued functional `φ : U → ℝ` is weakly sequentially upper semicontinuous if
`limsup_{k → ∞} φ(u_k) ≤ φ(u_bar)` in `EReal` whenever `u_k ⇀ u_bar`. -/
def IsWeakSeqUpperSemicontinuous {U : Type*} [AddCommMonoid U] [Module ℝ U] [TopologicalSpace U]
    (φ : U → ℝ) : Prop :=
  ∀ ⦃u : ℕ → U⦄ ⦃u_bar : U⦄,
    Tendsto (fun k ↦ toWeakSpace ℝ U (u k)) atTop (𝓝 (toWeakSpace ℝ U u_bar)) →
    Filter.limsup (fun k ↦ (φ (u k) : EReal)) atTop ≤ (φ u_bar : EReal)

/-- Definitional characterization of `IsWeakSeqUpperSemicontinuous`. -/
theorem isWeakSeqUpperSemicontinuous_def {U : Type*} [AddCommMonoid U] [Module ℝ U]
    [TopologicalSpace U] (φ : U → ℝ) :
    IsWeakSeqUpperSemicontinuous φ ↔
      ∀ ⦃u : ℕ → U⦄ ⦃u_bar : U⦄,
        Tendsto (fun k ↦ toWeakSpace ℝ U (u k)) atTop (𝓝 (toWeakSpace ℝ U u_bar)) →
        Filter.limsup (fun k ↦ (φ (u k) : EReal)) atTop ≤ (φ u_bar : EReal) :=
  Iff.rfl

/-- Simp characterization of `IsWeakSeqUpperSemicontinuous`. -/
@[simp, grind =]
theorem isWeakSeqUpperSemicontinuous_iff {U : Type*} [AddCommMonoid U] [Module ℝ U]
    [TopologicalSpace U] {φ : U → ℝ} :
    IsWeakSeqUpperSemicontinuous φ ↔
      ∀ ⦃u : ℕ → U⦄ ⦃u_bar : U⦄,
        Tendsto (fun k ↦ toWeakSpace ℝ U (u k)) atTop (𝓝 (toWeakSpace ℝ U u_bar)) →
        Filter.limsup (fun k ↦ (φ (u k) : EReal)) atTop ≤ (φ u_bar : EReal) :=
  Iff.rfl

/-- Superlevel sets `{u : U | p ≤ φ u}` of a weakly sequentially upper semicontinuous functional
are sequentially weakly closed. -/
theorem isWeakSeqClosed_superlevel_of_isWeakSeqUpperSemicontinuous {U : Type*}
    [SeminormedAddCommGroup U] [NormedSpace ℝ U] {φ : U → ℝ}
    (hφ : IsWeakSeqUpperSemicontinuous φ) (p : ℝ) :
    TauCeti.IsWeakSeqClosed {u : U | p ≤ φ u} := by
  refine TauCeti.isWeakSeqClosed_iff.mpr fun u u_bar hu hlim ↦ ?_
  have hle : (p : EReal) ≤ Filter.limsup (fun k ↦ (φ (u k) : EReal)) atTop :=
    Filter.le_limsup_of_frequently_le
      (Frequently.of_forall fun k ↦ EReal.coe_le_coe_iff.mpr (hu k))
  exact EReal.coe_le_coe_iff.mp (hle.trans (hφ hlim))

end WeakSeqAPI

/-! ### Appendix: Convexity lemma for linear chance constraints -/

section ConvexityLemma

/-- The slice `{z ∈ ℝ^n | g(u, z) ∈ K}` associated to a control `u : U` and a target set `K`. -/
def linearPreimageSlice {U Ytilde : Type*} [AddCommMonoid U] [Module ℝ U] [AddCommMonoid Ytilde]
    [Module ℝ Ytilde] {n : ℕ} (g : (U × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] Ytilde)
    (K : Set Ytilde) (u : U) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z | g (u, z) ∈ K}

/-- Definitional formula for `linearPreimageSlice`. -/
theorem linearPreimageSlice_def {U Ytilde : Type*} [AddCommMonoid U] [Module ℝ U]
    [AddCommMonoid Ytilde] [Module ℝ Ytilde] {n : ℕ}
    (g : (U × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] Ytilde) (K : Set Ytilde) (u : U) :
    linearPreimageSlice g K u = {z | g (u, z) ∈ K} :=
  rfl

/-- Membership characterization for `linearPreimageSlice`. -/
@[simp, grind =]
theorem linearPreimageSlice_apply {U Ytilde : Type*} [AddCommMonoid U] [Module ℝ U]
    [AddCommMonoid Ytilde] [Module ℝ Ytilde] {n : ℕ}
    (g : (U × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] Ytilde) (K : Set Ytilde) (u : U)
    (z : EuclideanSpace ℝ (Fin n)) :
    z ∈ linearPreimageSlice g K u ↔ g (u, z) ∈ K :=
  Iff.rfl

/-- For convex `K` and linear `g`, every slice `H(u) = {z ∈ ℝ^n | g(u, z) ∈ K}` is convex. -/
theorem convex_linearPreimageSlice {U Ytilde : Type*} [AddCommMonoid U] [Module ℝ U]
    [AddCommMonoid Ytilde] [Module ℝ Ytilde] {n : ℕ} {K : Set Ytilde} (hK : Convex ℝ K)
    (g : (U × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] Ytilde) (u : U) :
    Convex ℝ (linearPreimageSlice g K u) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  have hu : a • u + b • u = u := by rw [← add_smul, hab, one_smul]
  have hcomb : (u, a • z₁ + b • z₂) = a • (u, z₁) + b • (u, z₂) := by
    ext <;> simp [hu]
  rw [linearPreimageSlice_apply, hcomb, map_add, map_smul, map_smul]
  exact hK hz₁ hz₂ ha hb hab

/-- Weighted Minkowski sum inclusion `a • H(u₁) + b • H(u₂) ⊆ H(a • u₁ + b • u₂)`. -/
theorem weightedSum_linearPreimageSlice_subset {U Ytilde : Type*} [AddCommMonoid U] [Module ℝ U]
    [AddCommMonoid Ytilde] [Module ℝ Ytilde] {n : ℕ} {K : Set Ytilde} (hK : Convex ℝ K)
    (g : (U × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] Ytilde) {u₁ u₂ : U} {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) :
    a • linearPreimageSlice g K u₁ + b • linearPreimageSlice g K u₂ ⊆
      linearPreimageSlice g K (a • u₁ + b • u₂) := by
  rintro z ⟨_, ⟨z₁, hz₁, rfl⟩, _, ⟨z₂, hz₂, rfl⟩, rfl⟩
  have hcomb : (a • u₁ + b • u₂, a • z₁ + b • z₂) = a • (u₁, z₁) + b • (u₂, z₂) := rfl
  rw [linearPreimageSlice_apply, hcomb, map_add, map_smul, map_smul]
  exact hK hz₁ hz₂ ha hb hab

/-- A convex subset `s ⊆ ℝ^n` pulls back under a measurable random vector `ζ` whose law has a
density w.r.t. `volume` to a `P`-null-measurable event whose probability coincides with
`(volume.withDensity f) s` and `(volume.withDensity f) (interior s)`. -/
theorem nullMeasurableSet_preimage_of_convex {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ζ : Ω → EuclideanSpace ℝ (Fin n)} (hζ : Measurable ζ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hPζ : P.map ζ = volume.withDensity f)
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : Convex ℝ s) :
    NullMeasurableSet (ζ ⁻¹' s) P ∧ P (ζ ⁻¹' s) = P (ζ ⁻¹' interior s) ∧
      P (ζ ⁻¹' s) = (volume.withDensity f) s ∧
      (volume.withDensity f) s = (volume.withDensity f) (interior s) := by
  have hfront_vol : (volume : Measure (EuclideanSpace ℝ (Fin n))) (frontier s) = 0 :=
    hs.addHaar_frontier volume
  have hfront_dens : (volume.withDensity f) (frontier s) = 0 :=
    withDensity_absolutelyContinuous volume f hfront_vol
  have hfront_P : P (ζ ⁻¹' frontier s) = 0 := by
    rw [← Measure.map_apply hζ measurableSet_frontier, hPζ, hfront_dens]
  have hs_ae_int : (volume.withDensity f) s = (volume.withDensity f) (interior s) := by
    have hae : s =ᵐ[volume] interior s := (interior_ae_eq_of_null_frontier hfront_vol).symm
    exact measure_congr (withDensity_absolutelyContinuous volume f hae)
  have hP_ae_int : ζ ⁻¹' s =ᵐ[P] ζ ⁻¹' interior s := by
    refine ae_eq_set.2 ⟨measure_mono_null (fun ω (hω : ζ ω ∈ s ∧ ζ ω ∉ interior s) ↦
      (⟨subset_closure hω.1, hω.2⟩ : ζ ω ∈ frontier s)) hfront_P, ?_⟩
    rw [Set.sdiff_eq_empty.2 (Set.preimage_mono interior_subset), measure_empty]
  have hP_eq_int : P (ζ ⁻¹' s) = P (ζ ⁻¹' interior s) := measure_congr hP_ae_int
  have hP_null : NullMeasurableSet (ζ ⁻¹' s) P :=
    (hζ isOpen_interior.measurableSet).nullMeasurableSet.congr hP_ae_int.symm
  have hP_eq_dens : P (ζ ⁻¹' s) = (volume.withDensity f) s := by
    rw [hP_eq_int, ← Measure.map_apply hζ isOpen_interior.measurableSet, hPζ, ← hs_ae_int]
  exact ⟨hP_null, hP_eq_int, hP_eq_dens, hs_ae_int⟩

/-- **Prékopa–Leindler inequality for convex sets under a log-concave density**: passing to open
convex interiors avoids Borel-measurability assumptions on `A, B, C`. -/
theorem prekopaLeindler_withDensity_convex {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hf_meas : Measurable f) (hf_lc : TauCeti.LogConcave f)
    {A B C : Set (EuclideanSpace ℝ (Fin n))} (hA : Convex ℝ A) (hB : Convex ℝ B) (hC : Convex ℝ C)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hsub : (1 - θ) • A + θ • B ⊆ C) :
    ((volume.withDensity f) A) ^ (1 - θ) * ((volume.withDensity f) B) ^ θ ≤
      (volume.withDensity f) C := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ₁
  have hint_sub : (1 - θ) • interior A + θ • interior B ⊆ interior C := by
    rintro z ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun v ↦ (1 - θ)⁻¹ • (v - θ • y)
    have hφ_cont : Continuous φ := by fun_prop
    refine mem_interior.mpr ⟨φ ⁻¹' interior A, fun v hv ↦ hsub ?_,
      isOpen_interior.preimage hφ_cont, ?_⟩
    · refine ⟨(1 - θ) • φ v, ⟨φ v, interior_subset hv, rfl⟩, θ • y, ⟨y, interior_subset hy, rfl⟩,
        ?_⟩
      dsimp only [φ]
      rw [smul_inv_smul₀ h1θ.ne', sub_add_cancel]
    · simp only [mem_preimage, φ, add_sub_cancel_right, inv_smul_smul₀ h1θ.ne', hx]
  have hPL := ((Measure.hasPrekopaLeindler_def _ _).mp
    ((TauCeti.hasPrekopaLeindler_volume (EuclideanSpace ℝ (Fin n)) hθ₀.le hθ₁.le).withDensity
      hθ₀.le hθ₁.le hf_meas hf_lc))
    (measurable_one.indicator (isOpen_interior (s := A)).measurableSet)
    (measurable_one.indicator (isOpen_interior (s := B)).measurableSet)
    (measurable_one.indicator (isOpen_interior (s := C)).measurableSet) fun x y ↦ ?_
  · have heq (S : Set (EuclideanSpace ℝ (Fin n))) (hS : Convex ℝ S) :
        ∫⁻ x, (interior S).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) x
          ∂(volume.withDensity f) = (volume.withDensity f) S := by
      rw [lintegral_indicator_one isOpen_interior.measurableSet]
      exact measure_congr (withDensity_absolutelyContinuous volume f
        (interior_ae_eq_of_null_frontier (hS.addHaar_frontier volume)))
    simpa only [heq A hA, heq B hB, heq C hC, ENNReal.rpow_eq_pow] using hPL
  · by_cases hx : x ∈ interior A
    · by_cases hy : y ∈ interior B
      · have hz : (1 - θ) • x + θ • y ∈ interior C :=
          hint_sub ⟨(1 - θ) • x, ⟨x, hx, rfl⟩, θ • y, ⟨y, hy, rfl⟩, rfl⟩
        simp [indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem hz]
      · simp [indicator_of_notMem hy, ENNReal.zero_rpow_of_pos hθ₀]
    · simp [indicator_of_notMem hx, ENNReal.zero_rpow_of_pos h1θ]

/-- The `(volume.withDensity f)`-measure of the convex slice `u ↦ {z ∈ ℝ^n | g(u, z) ∈ K}` is
log-concave on `U`. -/
theorem logConcave_withDensity_linearPreimageSlice {U Ytilde : Type*} [AddCommMonoid U]
    [Module ℝ U] [AddCommMonoid Ytilde] [Module ℝ Ytilde] {n : ℕ} {K : Set Ytilde}
    (hK : Convex ℝ K) (g : (U × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] Ytilde)
    {f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hf_meas : Measurable f)
    (hf_lc : TauCeti.LogConcave f) :
    TauCeti.LogConcave (fun u : U ↦ (volume.withDensity f) (linearPreimageSlice g K u)) := by
  refine TauCeti.logConcave_def.mpr fun u₁ u₂ a b ha hb hab ↦ ?_
  rcases ha.eq_or_lt with rfl | ha_pos
  · obtain rfl : b = 1 := by linarith
    simp
  rcases hb.eq_or_lt with rfl | hb_pos
  · obtain rfl : a = 1 := by linarith
    simp
  have hb_lt : b < 1 := by linarith
  obtain rfl : a = 1 - b := by linarith
  exact prekopaLeindler_withDensity_convex hf_meas hf_lc
    (convex_linearPreimageSlice hK g u₁) (convex_linearPreimageSlice hK g u₂)
    (convex_linearPreimageSlice hK g ((1 - b) • u₁ + b • u₂)) hb_pos hb_lt
    (weightedSum_linearPreimageSlice_subset hK g ha_pos.le hb_pos.le hab)

/-- Measure-level version of Appendix `convexitylemma`: for a log-concave density `f` on `ℝ^n`,
linear `g : U × ℝ^n → Ytilde`, and convex `K ⊆ Ytilde`, every superlevel set
`{u : U | p ≤ (volume.withDensity f) {z | g(u, z) ∈ K}}` is convex. -/
theorem convexitylemma_measure {U Ytilde : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Ytilde] [NormedSpace ℝ Ytilde] {n : ℕ} {K : Set Ytilde}
    (hK : Convex ℝ K) (g : (U × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] Ytilde)
    {f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hf_meas : Measurable f) (hf_lc : TauCeti.LogConcave f)
    (p : ℝ≥0∞) :
    Convex ℝ {u : U | p ≤ (volume.withDensity f) {z | g (u, z) ∈ K}} :=
  (logConcave_withDensity_linearPreimageSlice hK g hf_meas hf_lc).convex_ge p

/-- Real-threshold probability version of Appendix `convexitylemma` valid for all `p : ℝ`. -/
theorem convexitylemma_real {U Ytilde : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Ytilde] [NormedSpace ℝ Ytilde] {n : ℕ} {K : Set Ytilde}
    (hK : Convex ℝ K) (g : (U × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] Ytilde)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : Ω → EuclideanSpace ℝ (Fin n)} (hζ : Measurable ζ)
    (h_density : ∃ f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞,
      Measurable f ∧ TauCeti.LogConcave f ∧ P.map ζ = volume.withDensity f)
    (p : ℝ) :
    Convex ℝ {u : U | p ≤ P.real {ω : Ω | g (u, ζ ω) ∈ K}} := by
  obtain ⟨f, hf_meas, hf_lc, hPζ⟩ := h_density
  by_cases hp : 0 ≤ p
  · have hset : {u : U | p ≤ P.real {ω : Ω | g (u, ζ ω) ∈ K}} =
        {u : U | ENNReal.ofReal p ≤ (volume.withDensity f) {z | g (u, z) ∈ K}} := by
      ext u
      have hconv_u := convex_linearPreimageSlice hK g u
      have hpre := (nullMeasurableSet_preimage_of_convex hζ hPζ hconv_u).2.2.1
      simp only [mem_ofPred_eq]
      change p ≤ P.real (ζ ⁻¹' linearPreimageSlice g K u) ↔
        ENNReal.ofReal p ≤ (volume.withDensity f) (linearPreimageSlice g K u)
      rw [← hpre, Measure.real, ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P _)]
    rw [hset]
    exact convexitylemma_measure hK g hf_meas hf_lc (ENNReal.ofReal p)
  · have huniv : {u : U | p ≤ P.real {ω : Ω | g (u, ζ ω) ∈ K}} = univ := by
      ext u
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact (le_of_not_ge hp).trans measureReal_nonneg
    exact huniv ▸ convex_univ

/-- **Appendix Convexity Lemma**: if `K ⊆ Ytilde` is convex, `g : U × ℝ^n → Ytilde` is linear,
and `ζ` has a log-concave density on `(Ω, P)`, then `{u ∈ U | P(g(u, ζ) ∈ K) ≥ p}` is convex for
every `p ∈ [0, 1]`. -/
theorem convexitylemma {U Ytilde : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Ytilde] [NormedSpace ℝ Ytilde] {n : ℕ} {K : Set Ytilde}
    (hK : Convex ℝ K) (g : (U × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] Ytilde)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : Ω → EuclideanSpace ℝ (Fin n)} (hζ : Measurable ζ)
    (h_density : ∃ f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞,
      Measurable f ∧ TauCeti.LogConcave f ∧ P.map ζ = volume.withDensity f)
    {p : ℝ} (_hp : p ∈ Set.Icc (0 : ℝ) 1) :
    Convex ℝ {u : U | p ≤ P.real {ω : Ω | g (u, ζ ω) ∈ K}} :=
  convexitylemma_real hK g hζ h_density p

end ConvexityLemma

/-! ### Appendix: Weak sequential upper semicontinuity lemma -/

section WSUSLemma

/-- Every weakly closed subset of a real normed space is sequentially weakly closed. -/
theorem isWeakSeqClosed_of_isClosed_toWeakSpace {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK : IsClosed (toWeakSpace ℝ E '' K)) :
    TauCeti.IsWeakSeqClosed K := by
  refine TauCeti.isWeakSeqClosed_iff.mpr fun u x hu hlim ↦ ?_
  have hx : toWeakSpace ℝ E x ∈ closure (toWeakSpace ℝ E '' K) :=
    mem_closure_of_tendsto hlim (.of_forall fun n ↦ mem_image_of_mem _ (hu n))
  rw [hK.closure_eq] at hx
  exact (toWeakSpace ℝ E).injective.mem_set_image.mp hx

/-- For weakly closed `K` and weakly sequentially continuous `g : U × ℝ^n → Ytilde`, the slices
`{z ∈ ℝ^n | g(u, z) ∈ K}` are closed in `ℝ^n`. -/
theorem isClosed_preimage_of_isWeakSeqContinuous {U Ytilde : Type*} [NormedAddCommGroup U]
    [NormedSpace ℝ U] [NormedAddCommGroup Ytilde] [NormedSpace ℝ Ytilde] {n : ℕ}
    {K : Set Ytilde} (hK : IsClosed (toWeakSpace ℝ Ytilde '' K))
    {g : U × EuclideanSpace ℝ (Fin n) → Ytilde} (hg : IsWeakSeqContinuousMap g) (u : U) :
    IsClosed {z : EuclideanSpace ℝ (Fin n) | g (u, z) ∈ K} := by
  refine isSeqClosed_iff_isClosed.mp fun z z_bar hz hlim ↦ ?_
  have hw := (isWeakSeqContinuousMap_prod_iff.mp hg)
    (tendsto_const_nhds (x := toWeakSpace ℝ U u)) hlim
  exact (TauCeti.isWeakSeqClosed_iff.mp (isWeakSeqClosed_of_isClosed_toWeakSpace hK)) hz hw

/-- For weakly closed `K`, weakly sequentially continuous `g`, and measurable `ζ`, the event
`{ω ∈ Ω | g(u, ζ ω) ∈ K}` is measurable for every `u : U`. -/
theorem measurableSet_event_of_isWeakSeqContinuous {U Ytilde : Type*} [NormedAddCommGroup U]
    [NormedSpace ℝ U] [NormedAddCommGroup Ytilde] [NormedSpace ℝ Ytilde] {n : ℕ}
    {K : Set Ytilde} (hK : IsClosed (toWeakSpace ℝ Ytilde '' K))
    {g : U × EuclideanSpace ℝ (Fin n) → Ytilde} (hg : IsWeakSeqContinuousMap g)
    {Ω : Type*} [MeasurableSpace Ω] {ζ : Ω → EuclideanSpace ℝ (Fin n)} (hζ : Measurable ζ)
    (u : U) :
    MeasurableSet {ω : Ω | g (u, ζ ω) ∈ K} :=
  hζ (isClosed_preimage_of_isWeakSeqContinuous hK hg u).measurableSet

private lemma tendsto_measureReal_sdiff_zero {U Ytilde : Type*} [NormedAddCommGroup U]
    [NormedSpace ℝ U] [NormedAddCommGroup Ytilde] [NormedSpace ℝ Ytilde] {n : ℕ}
    {K : Set Ytilde} (hK : IsClosed (toWeakSpace ℝ Ytilde '' K))
    {g : U × EuclideanSpace ℝ (Fin n) → Ytilde} (hg : IsWeakSeqContinuousMap g)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : Ω → EuclideanSpace ℝ (Fin n)} (hζ : Measurable ζ)
    {u : ℕ → U} {u_bar : U}
    (hu : Tendsto (fun k ↦ toWeakSpace ℝ U (u k)) atTop (𝓝 (toWeakSpace ℝ U u_bar))) :
    Tendsto (fun k ↦ P.real ({ω : Ω | g (u k, ζ ω) ∈ K} \ {ω : Ω | g (u_bar, ζ ω) ∈ K}))
      atTop (𝓝 0) := by
  let A : Set Ω := {ω : Ω | g (u_bar, ζ ω) ∈ K}
  let A_k : ℕ → Set Ω := fun k ↦ {ω : Ω | g (u k, ζ ω) ∈ K}
  let F : ℕ → Ω → ℝ := fun k ↦ (A_k k \ A).indicator (1 : Ω → ℝ)
  have hA_meas : MeasurableSet A := measurableSet_event_of_isWeakSeqContinuous hK hg hζ u_bar
  have hAk_meas (k : ℕ) : MeasurableSet (A_k k) :=
    measurableSet_event_of_isWeakSeqContinuous hK hg hζ (u k)
  have hF_meas (k : ℕ) : AEStronglyMeasurable (F k) P :=
    (measurable_const.indicator ((hAk_meas k).diff hA_meas)).aestronglyMeasurable
  have hF_bound (k : ℕ) : ∀ᵐ ω ∂P, ‖F k ω‖ ≤ (1 : ℝ) := Eventually.of_forall fun ω ↦ by
    dsimp only [F]
    by_cases hω : ω ∈ A_k k \ A
    · simp [indicator_of_mem hω]
    · simp [indicator_of_notMem hω]
  have hF_lim : ∀ᵐ ω ∂P, Tendsto (fun k ↦ F k ω) atTop (𝓝 (0 : ℝ)) := by
    refine Eventually.of_forall fun ω ↦ ?_
    by_cases hωA : ω ∈ A
    · have hzero (k : ℕ) : F k ω = 0 :=
        indicator_of_notMem (fun h ↦ ((mem_sdiff ω).mp h).2 hωA) _
      simp only [hzero, tendsto_const_nhds_iff]
    · have hlim_y : Tendsto (fun k ↦ toWeakSpace ℝ Ytilde (g (u k, ζ ω))) atTop
          (𝓝 (toWeakSpace ℝ Ytilde (g (u_bar, ζ ω)))) :=
        (isWeakSeqContinuousMap_prod_iff.mp hg) hu (tendsto_const_nhds (x := ζ ω))
      have hopen : (toWeakSpace ℝ Ytilde '' K)ᶜ ∈ 𝓝 (toWeakSpace ℝ Ytilde (g (u_bar, ζ ω))) :=
        hK.isOpen_compl.mem_nhds fun hmem ↦
          hωA ((toWeakSpace ℝ Ytilde).injective.mem_set_image.mp hmem)
      have hev_not : ∀ᶠ k in atTop, g (u k, ζ ω) ∉ K := by
        filter_upwards [hlim_y.eventually hopen] with k hk hmem
        exact hk (mem_image_of_mem _ hmem)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev_not] with k hk
      symm
      exact indicator_of_notMem (fun hmem ↦ hk ((mem_sdiff ω).mp hmem).1) _
  have hdct := MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ : Ω ↦ (1 : ℝ))
    hF_meas (integrable_const (1 : ℝ)) hF_bound hF_lim
  simpa only [F, integral_indicator_one ((hAk_meas _).diff hA_meas), integral_zero] using hdct

/-- Real-valued `limsup` form of Appendix `wsus`. -/
theorem wsus_limsup {U Ytilde : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Ytilde] [NormedSpace ℝ Ytilde] {n : ℕ}
    {K : Set Ytilde} (hK : IsClosed (toWeakSpace ℝ Ytilde '' K))
    {g : U × EuclideanSpace ℝ (Fin n) → Ytilde} (hg : IsWeakSeqContinuousMap g)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : Ω → EuclideanSpace ℝ (Fin n)} (hζ : Measurable ζ)
    {u : ℕ → U} {u_bar : U}
    (hu : Tendsto (fun k ↦ toWeakSpace ℝ U (u k)) atTop (𝓝 (toWeakSpace ℝ U u_bar))) :
    Filter.limsup (fun k ↦ P.real {ω : Ω | g (u k, ζ ω) ∈ K}) atTop ≤
      P.real {ω : Ω | g (u_bar, ζ ω) ∈ K} := by
  let A : Set Ω := {ω : Ω | g (u_bar, ζ ω) ∈ K}
  let A_k : ℕ → Set Ω := fun k ↦ {ω : Ω | g (u k, ζ ω) ∈ K}
  have hlim_rhs : Tendsto (fun k ↦ P.real (A_k k \ A) + P.real A) atTop (𝓝 (P.real A)) := by
    simpa only [zero_add] using
      (tendsto_measureReal_sdiff_zero hK hg hζ hu).add tendsto_const_nhds
  have hle (k : ℕ) : P.real (A_k k) ≤ P.real (A_k k \ A) + P.real A :=
    (measureReal_mono (subset_sdiff_union (A_k k) A)).trans (measureReal_union_le _ _)
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop (fun k ↦ P.real (A_k k)) :=
    IsCoboundedUnder.of_frequently_ge (a := (0 : ℝ))
      (Frequently.of_forall fun _ ↦ measureReal_nonneg)
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ P.real (A_k k \ A) + P.real A) :=
    hlim_rhs.isBoundedUnder_le
  exact (Filter.limsup_le_limsup (Eventually.of_forall hle) hcobdd hbdd).trans_eq
    hlim_rhs.limsup_eq

/-- Weak sequential upper semicontinuity (`EReal`-valued) in Appendix `wsus`. -/
theorem wsus_isWeakSeqUpperSemicontinuous {U Ytilde : Type*} [NormedAddCommGroup U]
    [NormedSpace ℝ U] [NormedAddCommGroup Ytilde] [NormedSpace ℝ Ytilde] {n : ℕ}
    {K : Set Ytilde} (hK : IsClosed (toWeakSpace ℝ Ytilde '' K))
    {g : U × EuclideanSpace ℝ (Fin n) → Ytilde} (hg : IsWeakSeqContinuousMap g)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : Ω → EuclideanSpace ℝ (Fin n)} (hζ : Measurable ζ) :
    IsWeakSeqUpperSemicontinuous (fun u : U ↦ P.real {ω : Ω | g (u, ζ ω) ∈ K}) := by
  intro u u_bar hu
  let A : Set Ω := {ω : Ω | g (u_bar, ζ ω) ∈ K}
  let A_k : ℕ → Set Ω := fun k ↦ {ω : Ω | g (u k, ζ ω) ∈ K}
  have hlim_rhs : Tendsto (fun k ↦ ((P.real (A_k k \ A) + P.real A : ℝ) : EReal)) atTop
      (𝓝 (P.real A : EReal)) := by
    have hreal : Tendsto (fun k ↦ P.real (A_k k \ A) + P.real A) atTop (𝓝 (P.real A)) := by
      simpa only [zero_add] using
        (tendsto_measureReal_sdiff_zero hK hg hζ hu).add tendsto_const_nhds
    exact (continuous_coe_real_ereal.tendsto (P.real A)).comp hreal
  have hle (k : ℕ) : (P.real (A_k k) : EReal) ≤ ((P.real (A_k k \ A) + P.real A : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.mpr
      ((measureReal_mono (subset_sdiff_union (A_k k) A)).trans (measureReal_union_le _ _))
  exact (Filter.limsup_le_limsup (Eventually.of_forall hle)).trans_eq hlim_rhs.limsup_eq

/-- **Appendix Weak Sequential Upper Semicontinuity Lemma**: if `K ⊆ Ytilde` is weakly closed,
`g : U × ℝ^n → Ytilde` is weakly sequentially continuous, and `ζ` is a random vector on `(Ω, P)`,
then the events `{ω | g(u, ζ ω) ∈ K}` are measurable and `u ↦ P(g(u, ζ) ∈ K)` is `[0, 1]`-valued
and weakly sequentially upper semicontinuous. -/
theorem wsus {U Ytilde : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Ytilde] [NormedSpace ℝ Ytilde] {n : ℕ}
    {K : Set Ytilde} (hK : IsClosed (toWeakSpace ℝ Ytilde '' K))
    {g : U × EuclideanSpace ℝ (Fin n) → Ytilde} (hg : IsWeakSeqContinuousMap g)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : Ω → EuclideanSpace ℝ (Fin n)} (hζ : Measurable ζ) :
    (∀ u : U, MeasurableSet {ω : Ω | g (u, ζ ω) ∈ K}) ∧
      (∀ u : U, P.real {ω : Ω | g (u, ζ ω) ∈ K} ∈ Set.Icc (0 : ℝ) 1) ∧
      IsWeakSeqUpperSemicontinuous (fun u : U ↦ P.real {ω : Ω | g (u, ζ ω) ∈ K}) ∧
      (∀ ⦃u : ℕ → U⦄ ⦃u_bar : U⦄,
        Tendsto (fun k ↦ toWeakSpace ℝ U (u k)) atTop (𝓝 (toWeakSpace ℝ U u_bar)) →
        Filter.limsup (fun k ↦ P.real {ω : Ω | g (u k, ζ ω) ∈ K}) atTop ≤
          P.real {ω : Ω | g (u_bar, ζ ω) ∈ K}) :=
  ⟨fun u ↦ measurableSet_event_of_isWeakSeqContinuous hK hg hζ u,
    fun u ↦ ⟨measureReal_nonneg, (measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩,
    wsus_isWeakSeqUpperSemicontinuous hK hg hζ,
    fun _ _ hu ↦ wsus_limsup hK hg hζ hu⟩

end WSUSLemma

/-! ### Section 2: Structural properties of linear PDE chance constraints -/

section LinearPDEChanceConstraint

/-- Random parameter expansion `ξ(ω) = ξ₀ + ∑ k, ζ_k(ω) • e_k` in `H`. -/
def randomParameter {H Ω : Type*} [AddCommMonoid H] [Module ℝ H] {K : ℕ}
    (ξ₀ : H) (e : Fin K → H) (ζ : Ω → EuclideanSpace ℝ (Fin K)) (ω : Ω) : H :=
  ξ₀ + ∑ k : Fin K, ζ ω k • e k

/-- Definitional formula for `randomParameter`. -/
theorem randomParameter_def {H Ω : Type*} [AddCommMonoid H] [Module ℝ H] {K : ℕ}
    (ξ₀ : H) (e : Fin K → H) (ζ : Ω → EuclideanSpace ℝ (Fin K)) :
    randomParameter ξ₀ e ζ = fun ω ↦ ξ₀ + ∑ k : Fin K, ζ ω k • e k :=
  rfl

/-- Evaluation formula for `randomParameter`. -/
@[simp, grind =]
theorem randomParameter_apply {H Ω : Type*} [AddCommMonoid H] [Module ℝ H] {K : ℕ}
    (ξ₀ : H) (e : Fin K → H) (ζ : Ω → EuclideanSpace ℝ (Fin K)) (ω : Ω) :
    randomParameter ξ₀ e ζ ω = ξ₀ + ∑ k : Fin K, ζ ω k • e k :=
  rfl

/-- Random state response `y^u(ω) = A⁻¹(f - C u - B ξ(ω))` in `Y`. -/
def stateResponse {𝒟 Y V H Ω : Type*} [MeasurableSpace 𝒟] {μ : Measure 𝒟}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {K : ℕ}
    (A : Y ≃L[ℝ] V) (B : H →L[ℝ] V) (C : Lp ℝ 2 μ →L[ℝ] V) (f : V)
    (ξ₀ : H) (e : Fin K → H) (ζ : Ω → EuclideanSpace ℝ (Fin K))
    (u : Lp ℝ 2 μ) (ω : Ω) : Y :=
  A.symm (f - C u - B (randomParameter ξ₀ e ζ ω))

/-- Definitional formula for `stateResponse`. -/
theorem stateResponse_def {𝒟 Y V H Ω : Type*} [MeasurableSpace 𝒟] {μ : Measure 𝒟}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {K : ℕ}
    (A : Y ≃L[ℝ] V) (B : H →L[ℝ] V) (C : Lp ℝ 2 μ →L[ℝ] V) (f : V)
    (ξ₀ : H) (e : Fin K → H) (ζ : Ω → EuclideanSpace ℝ (Fin K)) :
    stateResponse A B C f ξ₀ e ζ = fun u ω ↦ A.symm (f - C u - B (randomParameter ξ₀ e ζ ω)) :=
  rfl

/-- Evaluation formula for `stateResponse`. -/
@[simp, grind =]
theorem stateResponse_apply {𝒟 Y V H Ω : Type*} [MeasurableSpace 𝒟] {μ : Measure 𝒟}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {K : ℕ}
    (A : Y ≃L[ℝ] V) (B : H →L[ℝ] V) (C : Lp ℝ 2 μ →L[ℝ] V) (f : V)
    (ξ₀ : H) (e : Fin K → H) (ζ : Ω → EuclideanSpace ℝ (Fin K))
    (u : Lp ℝ 2 μ) (ω : Ω) :
    stateResponse A B C f ξ₀ e ζ u ω = A.symm (f - C u - B (randomParameter ξ₀ e ζ ω)) :=
  rfl

section
variable {𝒟 Y V H : Type*} [MeasurableSpace 𝒟] {μ : Measure 𝒟}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Continuous linear solution operator `S : L^2(𝒟) × ℝ^K →L[ℝ] Y` given by
`S(u, z) = A⁻¹(C u + ∑ k, z_k B e_k)`. -/
def solutionOp {K : ℕ} (A : Y ≃L[ℝ] V) (B : H →L[ℝ] V) (C : Lp ℝ 2 μ →L[ℝ] V)
    (e : Fin K → H) : (Lp ℝ 2 μ × EuclideanSpace ℝ (Fin K)) →L[ℝ] Y :=
  A.symm.toContinuousLinearMap.comp
    (C.coprod (∑ k : Fin K, (EuclideanSpace.proj k).smulRight (B (e k))))

/-- Definitional formula for `solutionOp`. -/
theorem solutionOp_def {K : ℕ} (A : Y ≃L[ℝ] V) (B : H →L[ℝ] V) (C : Lp ℝ 2 μ →L[ℝ] V)
    (e : Fin K → H) :
    solutionOp A B C e = A.symm.toContinuousLinearMap.comp
      (C.coprod (∑ k : Fin K, (EuclideanSpace.proj k).smulRight (B (e k)))) :=
  rfl

/-- Explicit evaluation formula for `solutionOp`. -/
@[simp, grind =]
theorem solutionOp_apply {K : ℕ} (A : Y ≃L[ℝ] V) (B : H →L[ℝ] V) (C : Lp ℝ 2 μ →L[ℝ] V)
    (e : Fin K → H) (u : Lp ℝ 2 μ) (z : EuclideanSpace ℝ (Fin K)) :
    solutionOp A B C e (u, z) = A.symm (C u + ∑ k : Fin K, z k • B (e k)) := by
  simp [solutionOp]

/-- `L^2(𝒟)` functions satisfying almost-everywhere lower and upper bounds `a ≤ w ≤ b`. -/
def aeBoundsSet (a b : Lp ℝ 2 μ) : Set (Lp ℝ 2 μ) :=
  {w : Lp ℝ 2 μ | ∀ᵐ x ∂μ, a x ≤ w x ∧ w x ≤ b x}

/-- Definitional characterization of `aeBoundsSet`. -/
theorem aeBoundsSet_def (a b : Lp ℝ 2 μ) :
    aeBoundsSet a b = {w : Lp ℝ 2 μ | ∀ᵐ x ∂μ, a x ≤ w x ∧ w x ≤ b x} :=
  rfl

/-- Membership characterization for `aeBoundsSet`. -/
@[simp, grind =]
theorem mem_aeBoundsSet_iff (a b w : Lp ℝ 2 μ) :
    w ∈ aeBoundsSet a b ↔ ∀ᵐ x ∂μ, a x ≤ w x ∧ w x ≤ b x :=
  Iff.rfl

/-- The set of `L^2(𝒟)` functions satisfying almost-everywhere bounds `a ≤ w ≤ b` is norm-closed,
since `L^2`-convergence yields an almost-everywhere convergent subsequence. -/
theorem isClosed_aeBoundsSet (a b : Lp ℝ 2 μ) : IsClosed (aeBoundsSet a b) := by
  refine isSeqClosed_iff_isClosed.mp fun w w_bar hw hlim ↦ ?_
  obtain ⟨φ, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hbounds : ∀ᵐ x ∂μ, ∀ k : ℕ, a x ≤ w (φ k) x ∧ w (φ k) x ≤ b x :=
    ae_all_iff.mpr fun k ↦ hw (φ k)
  filter_upwards [hae, hbounds] with x hx_lim hx_bd
  exact ⟨ge_of_tendsto hx_lim (Eventually.of_forall fun k ↦ (hx_bd k).1),
    le_of_tendsto hx_lim (Eventually.of_forall fun k ↦ (hx_bd k).2)⟩

/-- The set of `L^2(𝒟)` functions satisfying almost-everywhere bounds `a ≤ w ≤ b` is convex. -/
theorem convex_aeBoundsSet (a b : Lp ℝ 2 μ) : Convex ℝ (aeBoundsSet a b) := by
  intro w₁ hw₁ w₂ hw₂ s t hs ht hst
  filter_upwards [hw₁, hw₂, Lp.coeFn_add (s • w₁) (t • w₂), Lp.coeFn_smul s w₁,
    Lp.coeFn_smul t w₂] with x h₁ h₂ hadd hsx htx
  change a x ≤ (s • w₁ + t • w₂) x ∧ (s • w₁ + t • w₂) x ≤ b x
  rw [hadd, Pi.add_apply, hsx, htx, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have h1a : s * a x ≤ s * w₁ x := mul_le_mul_of_nonneg_left h₁.1 hs
  have h2a : t * a x ≤ t * w₂ x := mul_le_mul_of_nonneg_left h₂.1 ht
  have h1b : s * w₁ x ≤ s * b x := mul_le_mul_of_nonneg_left h₁.2 hs
  have h2b : t * w₂ x ≤ t * b x := mul_le_mul_of_nonneg_left h₂.2 ht
  exact ⟨calc a x = (s + t) * a x := by rw [hst, one_mul]
      _ = s * a x + t * a x := add_mul s t (a x)
      _ ≤ s * w₁ x + t * w₂ x := add_le_add h1a h2a,
    calc s * w₁ x + t * w₂ x ≤ s * b x + t * b x := add_le_add h1b h2b
      _ = (s + t) * b x := (add_mul s t (b x)).symm
      _ = b x := by rw [hst, one_mul]⟩

/-- The shifted bound set `\hat{K} ⊆ Y`:
`{y_tilde ∈ Y | ιY(A⁻¹(f - B ξ₀)) - y_up ≤ ιY y_tilde ≤ ιY(A⁻¹(f - B ξ₀)) - y_low a.e.}`. -/
def kHat (ιY : Y →L[ℝ] Lp ℝ 2 μ) (A : Y ≃L[ℝ] V) (B : H →L[ℝ] V)
    (f : V) (ξ₀ : H) (y_low y_up : Lp ℝ 2 μ) : Set Y :=
  {y_tilde : Y | ∀ᵐ x ∂μ,
    (ιY (A.symm (f - B ξ₀))) x - y_up x ≤ (ιY y_tilde) x ∧
      (ιY y_tilde) x ≤ (ιY (A.symm (f - B ξ₀))) x - y_low x}

/-- Definitional formula for `kHat`. -/
theorem kHat_def (ιY : Y →L[ℝ] Lp ℝ 2 μ) (A : Y ≃L[ℝ] V) (B : H →L[ℝ] V)
    (f : V) (ξ₀ : H) (y_low y_up : Lp ℝ 2 μ) :
    kHat ιY A B f ξ₀ y_low y_up = {y_tilde : Y | ∀ᵐ x ∂μ,
      (ιY (A.symm (f - B ξ₀))) x - y_up x ≤ (ιY y_tilde) x ∧
        (ιY y_tilde) x ≤ (ιY (A.symm (f - B ξ₀))) x - y_low x} :=
  rfl

/-- Membership characterization for `kHat`. -/
@[simp, grind =]
theorem mem_kHat_iff (ιY : Y →L[ℝ] Lp ℝ 2 μ) (A : Y ≃L[ℝ] V) (B : H →L[ℝ] V)
    (f : V) (ξ₀ : H) (y_low y_up : Lp ℝ 2 μ) (y_tilde : Y) :
    y_tilde ∈ kHat ιY A B f ξ₀ y_low y_up ↔
      ∀ᵐ x ∂μ, (ιY (A.symm (f - B ξ₀))) x - y_up x ≤ (ιY y_tilde) x ∧
        (ιY y_tilde) x ≤ (ιY (A.symm (f - B ξ₀))) x - y_low x :=
  Iff.rfl

/-- `kHat` is the preimage under `ιY` of an `aeBoundsSet` in `L^2(𝒟)`. -/
theorem kHat_eq_preimage_aeBoundsSet (ιY : Y →L[ℝ] Lp ℝ 2 μ) (A : Y ≃L[ℝ] V) (B : H →L[ℝ] V)
    (f : V) (ξ₀ : H) (y_low y_up : Lp ℝ 2 μ) :
    kHat ιY A B f ξ₀ y_low y_up =
      ιY ⁻¹' aeBoundsSet (ιY (A.symm (f - B ξ₀)) - y_up) (ιY (A.symm (f - B ξ₀)) - y_low) := by
  ext y_tilde
  simp only [mem_kHat_iff, mem_preimage, mem_aeBoundsSet_iff]
  constructor
  · intro h
    filter_upwards [h, Lp.coeFn_sub (ιY (A.symm (f - B ξ₀))) y_up,
      Lp.coeFn_sub (ιY (A.symm (f - B ξ₀))) y_low] with x hx hsub1 hsub2
    rw [hsub1, hsub2, Pi.sub_apply, Pi.sub_apply]
    exact hx
  · intro h
    filter_upwards [h, Lp.coeFn_sub (ιY (A.symm (f - B ξ₀))) y_up,
      Lp.coeFn_sub (ιY (A.symm (f - B ξ₀))) y_low] with x hx hsub1 hsub2
    rw [hsub1, hsub2, Pi.sub_apply, Pi.sub_apply] at hx
    exact hx

/-- `kHat` is norm-closed in `Y`. -/
theorem isClosed_kHat (ιY : Y →L[ℝ] Lp ℝ 2 μ) (A : Y ≃L[ℝ] V) (B : H →L[ℝ] V)
    (f : V) (ξ₀ : H) (y_low y_up : Lp ℝ 2 μ) :
    IsClosed (kHat ιY A B f ξ₀ y_low y_up) := by
  rw [kHat_eq_preimage_aeBoundsSet]
  exact (isClosed_aeBoundsSet _ _).preimage ιY.continuous

/-- `kHat` is convex in `Y`. -/
theorem convex_kHat (ιY : Y →L[ℝ] Lp ℝ 2 μ) (A : Y ≃L[ℝ] V) (B : H →L[ℝ] V)
    (f : V) (ξ₀ : H) (y_low y_up : Lp ℝ 2 μ) :
    Convex ℝ (kHat ιY A B f ξ₀ y_low y_up) := by
  rw [kHat_eq_preimage_aeBoundsSet]
  exact (convex_aeBoundsSet _ _).linear_preimage ιY.toLinearMap

/-- `kHat` is weakly closed in `Y`, being closed and convex. -/
theorem isClosed_toWeakSpace_kHat (ιY : Y →L[ℝ] Lp ℝ 2 μ) (A : Y ≃L[ℝ] V) (B : H →L[ℝ] V)
    (f : V) (ξ₀ : H) (y_low y_up : Lp ℝ 2 μ) :
    IsClosed (toWeakSpace ℝ Y '' kHat ιY A B f ξ₀ y_low y_up) := by
  have hc := isClosed_kHat ιY A B f ξ₀ y_low y_up
  have hconv := convex_kHat ιY A B f ξ₀ y_low y_up
  rw [← hc.closure_eq, hconv.toWeakSpace_closure ℝ]
  exact isClosed_closure

end

section
variable {𝒟 Y V H Ω : Type*} [MeasurableSpace 𝒟] {μ : Measure 𝒟}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {K : ℕ}

/-- The joint almost-everywhere state constraint event
`{ω ∈ Ω | y_low(x) ≤ y^u(x, ω) ≤ y_up(x) for a.a. x ∈ 𝒟}`. -/
def chanceEvent (y_low y_up : Lp ℝ 2 μ) (ιY : Y →L[ℝ] Lp ℝ 2 μ)
    (A : Y ≃L[ℝ] V) (B : H →L[ℝ] V) (C : Lp ℝ 2 μ →L[ℝ] V) (f : V)
    (ξ₀ : H) (e : Fin K → H) (ζ : Ω → EuclideanSpace ℝ (Fin K)) (u : Lp ℝ 2 μ) : Set Ω :=
  {ω : Ω | ∀ᵐ x ∂μ,
    y_low x ≤ (ιY (stateResponse A B C f ξ₀ e ζ u ω)) x ∧
      (ιY (stateResponse A B C f ξ₀ e ζ u ω)) x ≤ y_up x}

/-- Definitional formula for `chanceEvent`. -/
theorem chanceEvent_def (y_low y_up : Lp ℝ 2 μ) (ιY : Y →L[ℝ] Lp ℝ 2 μ)
    (A : Y ≃L[ℝ] V) (B : H →L[ℝ] V) (C : Lp ℝ 2 μ →L[ℝ] V) (f : V)
    (ξ₀ : H) (e : Fin K → H) (ζ : Ω → EuclideanSpace ℝ (Fin K)) (u : Lp ℝ 2 μ) :
    chanceEvent y_low y_up ιY A B C f ξ₀ e ζ u =
      {ω : Ω | ∀ᵐ x ∂μ,
        y_low x ≤ (ιY (stateResponse A B C f ξ₀ e ζ u ω)) x ∧
          (ιY (stateResponse A B C f ξ₀ e ζ u ω)) x ≤ y_up x} :=
  rfl

/-- Membership characterization for `chanceEvent`. -/
@[simp, grind =]
theorem mem_chanceEvent_iff (y_low y_up : Lp ℝ 2 μ) (ιY : Y →L[ℝ] Lp ℝ 2 μ)
    (A : Y ≃L[ℝ] V) (B : H →L[ℝ] V) (C : Lp ℝ 2 μ →L[ℝ] V) (f : V)
    (ξ₀ : H) (e : Fin K → H) (ζ : Ω → EuclideanSpace ℝ (Fin K)) (u : Lp ℝ 2 μ) (ω : Ω) :
    ω ∈ chanceEvent y_low y_up ιY A B C f ξ₀ e ζ u ↔
      ∀ᵐ x ∂μ, y_low x ≤ (ιY (stateResponse A B C f ξ₀ e ζ u ω)) x ∧
        (ιY (stateResponse A B C f ξ₀ e ζ u ω)) x ≤ y_up x :=
  Iff.rfl

/-- Event identity `{ω | y_low ≤ y^u(ω) ≤ y_up a.e.} = {ω | S(u, ζ(ω)) ∈ \hat{K}}`. -/
theorem chanceEvent_eq_solutionOp_preimage (y_low y_up : Lp ℝ 2 μ) (ιY : Y →L[ℝ] Lp ℝ 2 μ)
    (A : Y ≃L[ℝ] V) (B : H →L[ℝ] V) (C : Lp ℝ 2 μ →L[ℝ] V) (f : V)
    (ξ₀ : H) (e : Fin K → H) (ζ : Ω → EuclideanSpace ℝ (Fin K)) (u : Lp ℝ 2 μ) :
    chanceEvent y_low y_up ιY A B C f ξ₀ e ζ u =
      {ω : Ω | solutionOp A B C e (u, ζ ω) ∈ kHat ιY A B f ξ₀ y_low y_up} := by
  ext ω
  simp only [mem_chanceEvent_iff, mem_ofPred_eq, mem_kHat_iff]
  have hstate : stateResponse A B C f ξ₀ e ζ u ω =
      A.symm (f - B ξ₀) - solutionOp A B C e (u, ζ ω) := by
    rw [stateResponse_apply, randomParameter_apply, solutionOp_apply]
    simp only [_root_.map_sub, _root_.map_add, _root_.map_sum, _root_.map_smul]
    abel
  have hLp : ιY (stateResponse A B C f ξ₀ e ζ u ω) =
      ιY (A.symm (f - B ξ₀)) - ιY (solutionOp A B C e (u, ζ ω)) := by
    rw [hstate, map_sub]
  have hae := Lp.coeFn_sub (ιY (A.symm (f - B ξ₀))) (ιY (solutionOp A B C e (u, ζ ω)))
  rw [← hLp] at hae
  constructor
  · intro h
    filter_upwards [h, hae] with x hx hsub
    rw [hsub, Pi.sub_apply] at hx
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  · intro h
    filter_upwards [h, hae] with x hx hsub
    rw [hsub, Pi.sub_apply]
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- The probability function `φ(u) = P(y_low ≤ y^u(ω) ≤ y_up a.e.)` on `L^2(𝒟)`. -/
def probFunc (y_low y_up : Lp ℝ 2 μ) (ιY : Y →L[ℝ] Lp ℝ 2 μ)
    (A : Y ≃L[ℝ] V) (B : H →L[ℝ] V) (C : Lp ℝ 2 μ →L[ℝ] V) (f : V)
    (ξ₀ : H) (e : Fin K → H) [MeasurableSpace Ω] (P : Measure Ω)
    (ζ : Ω → EuclideanSpace ℝ (Fin K)) (u : Lp ℝ 2 μ) : ℝ :=
  P.real (chanceEvent y_low y_up ιY A B C f ξ₀ e ζ u)

/-- Definitional formula for `probFunc`. -/
theorem probFunc_def (y_low y_up : Lp ℝ 2 μ) (ιY : Y →L[ℝ] Lp ℝ 2 μ)
    (A : Y ≃L[ℝ] V) (B : H →L[ℝ] V) (C : Lp ℝ 2 μ →L[ℝ] V) (f : V)
    (ξ₀ : H) (e : Fin K → H) [MeasurableSpace Ω] (P : Measure Ω)
    (ζ : Ω → EuclideanSpace ℝ (Fin K)) :
    probFunc y_low y_up ιY A B C f ξ₀ e P ζ =
      fun u ↦ P.real (chanceEvent y_low y_up ιY A B C f ξ₀ e ζ u) :=
  rfl

/-- Evaluation formula for `probFunc`. -/
@[simp, grind =]
theorem probFunc_apply (y_low y_up : Lp ℝ 2 μ) (ιY : Y →L[ℝ] Lp ℝ 2 μ)
    (A : Y ≃L[ℝ] V) (B : H →L[ℝ] V) (C : Lp ℝ 2 μ →L[ℝ] V) (f : V)
    (ξ₀ : H) (e : Fin K → H) [MeasurableSpace Ω] (P : Measure Ω)
    (ζ : Ω → EuclideanSpace ℝ (Fin K)) (u : Lp ℝ 2 μ) :
    probFunc y_low y_up ιY A B C f ξ₀ e P ζ u =
      P.real (chanceEvent y_low y_up ιY A B C f ξ₀ e ζ u) :=
  rfl

/-- Chance-constrained feasible set `U_pr := {u ∈ L^2(𝒟) | φ(u) ≥ p}`. -/
def probFeasible (y_low y_up : Lp ℝ 2 μ) (ιY : Y →L[ℝ] Lp ℝ 2 μ)
    (A : Y ≃L[ℝ] V) (B : H →L[ℝ] V) (C : Lp ℝ 2 μ →L[ℝ] V) (f : V)
    (ξ₀ : H) (e : Fin K → H) [MeasurableSpace Ω] (P : Measure Ω)
    (ζ : Ω → EuclideanSpace ℝ (Fin K)) (p : ℝ) : Set (Lp ℝ 2 μ) :=
  {u : Lp ℝ 2 μ | p ≤ probFunc y_low y_up ιY A B C f ξ₀ e P ζ u}

/-- Definitional formula for `probFeasible`. -/
theorem probFeasible_def (y_low y_up : Lp ℝ 2 μ) (ιY : Y →L[ℝ] Lp ℝ 2 μ)
    (A : Y ≃L[ℝ] V) (B : H →L[ℝ] V) (C : Lp ℝ 2 μ →L[ℝ] V) (f : V)
    (ξ₀ : H) (e : Fin K → H) [MeasurableSpace Ω] (P : Measure Ω)
    (ζ : Ω → EuclideanSpace ℝ (Fin K)) (p : ℝ) :
    probFeasible y_low y_up ιY A B C f ξ₀ e P ζ p =
      {u : Lp ℝ 2 μ | p ≤ probFunc y_low y_up ιY A B C f ξ₀ e P ζ u} :=
  rfl

/-- Membership characterization for `probFeasible`. -/
@[simp, grind =]
theorem mem_probFeasible_iff (y_low y_up : Lp ℝ 2 μ) (ιY : Y →L[ℝ] Lp ℝ 2 μ)
    (A : Y ≃L[ℝ] V) (B : H →L[ℝ] V) (C : Lp ℝ 2 μ →L[ℝ] V) (f : V)
    (ξ₀ : H) (e : Fin K → H) [MeasurableSpace Ω] (P : Measure Ω)
    (ζ : Ω → EuclideanSpace ℝ (Fin K)) (p : ℝ) (u : Lp ℝ 2 μ) :
    u ∈ probFeasible y_low y_up ιY A B C f ξ₀ e P ζ p ↔
      p ≤ probFunc y_low y_up ιY A B C f ξ₀ e P ζ u :=
  Iff.rfl

/-- Well-definedness of `chanceEvent`: for every control `u ∈ L^2(𝒟)`, the almost-everywhere
bound event belongs to the σ-algebra of `Ω`. -/
theorem structprop_measurableSet (y_low y_up : Lp ℝ 2 μ) (ιY : Y →L[ℝ] Lp ℝ 2 μ)
    (A : Y ≃L[ℝ] V) (B : H →L[ℝ] V) (C : Lp ℝ 2 μ →L[ℝ] V) (f : V)
    (ξ₀ : H) (e : Fin K → H) [MeasurableSpace Ω]
    {ζ : Ω → EuclideanSpace ℝ (Fin K)} (hζ : Measurable ζ) (u : Lp ℝ 2 μ) :
    MeasurableSet (chanceEvent y_low y_up ιY A B C f ξ₀ e ζ u) := by
  rw [chanceEvent_eq_solutionOp_preimage]
  exact measurableSet_event_of_isWeakSeqContinuous
    (isClosed_toWeakSpace_kHat ιY A B f ξ₀ y_low y_up)
    (isWeakSeqContinuousMap_of_clm (solutionOp A B C e)) hζ u

/-- Weak sequential upper semicontinuity (`EReal`-valued) of the chance probability function
`probFunc`. -/
theorem structprop_wsus (y_low y_up : Lp ℝ 2 μ) (ιY : Y →L[ℝ] Lp ℝ 2 μ)
    (A : Y ≃L[ℝ] V) (B : H →L[ℝ] V) (C : Lp ℝ 2 μ →L[ℝ] V) (f : V)
    (ξ₀ : H) (e : Fin K → H) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ζ : Ω → EuclideanSpace ℝ (Fin K)} (hζ : Measurable ζ) :
    IsWeakSeqUpperSemicontinuous (probFunc y_low y_up ιY A B C f ξ₀ e P ζ) := by
  have hfun : probFunc y_low y_up ιY A B C f ξ₀ e P ζ =
      fun u ↦ P.real {ω : Ω | solutionOp A B C e (u, ζ ω) ∈ kHat ιY A B f ξ₀ y_low y_up} := by
    ext u
    rw [probFunc_apply, chanceEvent_eq_solutionOp_preimage]
  rw [hfun]
  exact wsus_isWeakSeqUpperSemicontinuous (isClosed_toWeakSpace_kHat ιY A B f ξ₀ y_low y_up)
    (isWeakSeqContinuousMap_of_clm (solutionOp A B C e)) hζ

/-- Real-valued `limsup` form of weak sequential upper semicontinuity of `probFunc`. -/
theorem structprop_limsup (y_low y_up : Lp ℝ 2 μ) (ιY : Y →L[ℝ] Lp ℝ 2 μ)
    (A : Y ≃L[ℝ] V) (B : H →L[ℝ] V) (C : Lp ℝ 2 μ →L[ℝ] V) (f : V)
    (ξ₀ : H) (e : Fin K → H) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ζ : Ω → EuclideanSpace ℝ (Fin K)} (hζ : Measurable ζ)
    {u : ℕ → Lp ℝ 2 μ} {u_bar : Lp ℝ 2 μ}
    (hu : Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 2 μ) (u k)) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ 2 μ) u_bar))) :
    Filter.limsup (fun k ↦ probFunc y_low y_up ιY A B C f ξ₀ e P ζ (u k)) atTop ≤
      probFunc y_low y_up ιY A B C f ξ₀ e P ζ u_bar := by
  have hfun (v : Lp ℝ 2 μ) : probFunc y_low y_up ιY A B C f ξ₀ e P ζ v =
      P.real {ω : Ω | solutionOp A B C e (v, ζ ω) ∈ kHat ιY A B f ξ₀ y_low y_up} := by
    rw [probFunc_apply, chanceEvent_eq_solutionOp_preimage]
  simp_rw [hfun]
  exact wsus_limsup (isClosed_toWeakSpace_kHat ιY A B f ξ₀ y_low y_up)
    (isWeakSeqContinuousMap_of_clm (solutionOp A B C e)) hζ hu

/-- Weak sequential closedness of `U_pr` for arbitrary `p ∈ [0, 1]`. -/
theorem structprop_isWeakSeqClosed (y_low y_up : Lp ℝ 2 μ) (ιY : Y →L[ℝ] Lp ℝ 2 μ)
    (A : Y ≃L[ℝ] V) (B : H →L[ℝ] V) (C : Lp ℝ 2 μ →L[ℝ] V) (f : V)
    (ξ₀ : H) (e : Fin K → H) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ζ : Ω → EuclideanSpace ℝ (Fin K)} (hζ : Measurable ζ) {p : ℝ} (_hp : p ∈ Set.Icc (0 : ℝ) 1) :
    TauCeti.IsWeakSeqClosed (probFeasible y_low y_up ιY A B C f ξ₀ e P ζ p) :=
  isWeakSeqClosed_superlevel_of_isWeakSeqUpperSemicontinuous
    (structprop_wsus y_low y_up ιY A B C f ξ₀ e P hζ) p

/-- Convexity of `U_pr` for arbitrary `p ∈ [0, 1]` when `ζ` has a log-concave density. -/
theorem structprop_convex (y_low y_up : Lp ℝ 2 μ) (ιY : Y →L[ℝ] Lp ℝ 2 μ)
    (A : Y ≃L[ℝ] V) (B : H →L[ℝ] V) (C : Lp ℝ 2 μ →L[ℝ] V) (f : V)
    (ξ₀ : H) (e : Fin K → H) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ζ : Ω → EuclideanSpace ℝ (Fin K)} (hζ : Measurable ζ)
    (h_density : ∃ f_dens : EuclideanSpace ℝ (Fin K) → ℝ≥0∞,
      Measurable f_dens ∧ TauCeti.LogConcave f_dens ∧ P.map ζ = volume.withDensity f_dens)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    Convex ℝ (probFeasible y_low y_up ιY A B C f ξ₀ e P ζ p) := by
  have hset : probFeasible y_low y_up ιY A B C f ξ₀ e P ζ p =
      {u : Lp ℝ 2 μ | p ≤ P.real {ω : Ω | solutionOp A B C e (u, ζ ω) ∈
        kHat ιY A B f ξ₀ y_low y_up}} := by
    ext u
    rw [mem_probFeasible_iff, probFunc_apply, chanceEvent_eq_solutionOp_preimage]
    rfl
  rw [hset]
  exact convexitylemma (convex_kHat ιY A B f ξ₀ y_low y_up)
    (solutionOp A B C e).toLinearMap hζ h_density hp

/-- **Structural properties of linear PDE chance constraints**: the probability function
`probFunc` is well-defined and weakly sequentially upper semicontinuous, `probFeasible` is weakly
sequentially closed for any `p ∈ [0, 1]`, and if `ζ` has a log-concave density then `probFeasible`
is convex for any `p ∈ [0, 1]`. -/
theorem structprop (y_low y_up : Lp ℝ 2 μ) (ιY : Y →L[ℝ] Lp ℝ 2 μ)
    (A : Y ≃L[ℝ] V) (B : H →L[ℝ] V) (C : Lp ℝ 2 μ →L[ℝ] V) (f : V)
    (ξ₀ : H) (e : Fin K → H) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ζ : Ω → EuclideanSpace ℝ (Fin K)} (hζ : Measurable ζ) :
    (∀ u : Lp ℝ 2 μ, MeasurableSet (chanceEvent y_low y_up ιY A B C f ξ₀ e ζ u)) ∧
      IsWeakSeqUpperSemicontinuous (probFunc y_low y_up ιY A B C f ξ₀ e P ζ) ∧
      (∀ ⦃u : ℕ → Lp ℝ 2 μ⦄ ⦃u_bar : Lp ℝ 2 μ⦄,
        Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 2 μ) (u k)) atTop
          (𝓝 (toWeakSpace ℝ (Lp ℝ 2 μ) u_bar)) →
        Filter.limsup (fun k ↦ probFunc y_low y_up ιY A B C f ξ₀ e P ζ (u k)) atTop ≤
          probFunc y_low y_up ιY A B C f ξ₀ e P ζ u_bar) ∧
      (∀ {p : ℝ}, p ∈ Set.Icc (0 : ℝ) 1 →
        TauCeti.IsWeakSeqClosed (probFeasible y_low y_up ιY A B C f ξ₀ e P ζ p)) ∧
      ((∃ f_dens : EuclideanSpace ℝ (Fin K) → ℝ≥0∞,
        Measurable f_dens ∧ TauCeti.LogConcave f_dens ∧ P.map ζ = volume.withDensity f_dens) →
        ∀ {p : ℝ}, p ∈ Set.Icc (0 : ℝ) 1 →
          Convex ℝ (probFeasible y_low y_up ιY A B C f ξ₀ e P ζ p)) :=
  ⟨fun u ↦ structprop_measurableSet y_low y_up ιY A B C f ξ₀ e hζ u,
    structprop_wsus y_low y_up ιY A B C f ξ₀ e P hζ,
    fun _ _ hu ↦ structprop_limsup y_low y_up ιY A B C f ξ₀ e P hζ hu,
    fun hp ↦ structprop_isWeakSeqClosed y_low y_up ιY A B C f ξ₀ e P hζ hp,
    fun hd _ hp ↦ structprop_convex y_low y_up ιY A B C f ξ₀ e P hζ hd hp⟩

end

end LinearPDEChanceConstraint

/-! ### Section 2: Existence and uniqueness for the reduced optimization problem -/

section ReducedOptimization

/-- For a real-valued functional `J : E → ℝ`, `TauCeti.IsNormCoercive (fun x ↦ (J x : EReal))`
is equivalent to `J(x) → +∞` along the cobounded filter `Bornology.cobounded E`. -/
theorem isNormCoercive_coe_iff_tendsto_atTop {E : Type*} [SeminormedAddCommGroup E] (J : E → ℝ) :
    TauCeti.IsNormCoercive (fun x ↦ (J x : EReal)) ↔ Tendsto J (cobounded E) atTop := by
  rw [TauCeti.isNormCoercive_iff_tendsto_cobounded, Filter.tendsto_atTop, tendsto_def]
  constructor
  · intro h b
    have hmem : {y : EReal | (b : EReal) < y} ∈ 𝓝 (⊤ : EReal) := Ioi_mem_nhds (EReal.coe_lt_top b)
    filter_upwards [h _ hmem] with x hx
    exact (EReal.coe_lt_coe_iff.mp hx).le
  · intro h s hs
    obtain ⟨t, ht⟩ := EReal.mem_nhds_top_iff.mp hs
    filter_upwards [h (t + 1)] with x hx
    exact ht (EReal.coe_lt_coe_iff.mpr (lt_of_lt_of_le (lt_add_one t) hx))

section
variable {𝒟 Y V H Ω : Type*} [MeasurableSpace 𝒟] {μ : Measure 𝒟}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {K : ℕ}

/-- Existence of a minimizer for the reduced chance-constrained problem under either norm
coercivity of `J_hat` or boundedness of `U_ad`. -/
theorem optprob_exists (y_low y_up : Lp ℝ 2 μ) (ιY : Y →L[ℝ] Lp ℝ 2 μ)
    (A : Y ≃L[ℝ] V) (B : H →L[ℝ] V) (C : Lp ℝ 2 μ →L[ℝ] V) (f : V)
    (ξ₀ : H) (e : Fin K → H) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ζ : Ω → EuclideanSpace ℝ (Fin K)} (hζ : Measurable ζ)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {U_ad : Set (Lp ℝ 2 μ)} (hUad_conv : Convex ℝ U_ad) (hUad_closed : IsClosed U_ad)
    {J_hat : Lp ℝ 2 μ → ℝ} (hJ_conv : ConvexOn ℝ univ J_hat) (hJ_lsc : LowerSemicontinuous J_hat)
    (h_ne : (U_ad ∩ probFeasible y_low y_up ιY A B C f ξ₀ e P ζ p).Nonempty)
    (h_setting : Tendsto J_hat (cobounded (Lp ℝ 2 μ)) atTop ∨ IsBounded U_ad) :
    ∃ u₀ ∈ U_ad ∩ probFeasible y_low y_up ιY A B C f ξ₀ e P ζ p,
      IsMinOn J_hat (U_ad ∩ probFeasible y_low y_up ιY A B C f ξ₀ e P ζ p) u₀ := by
  let U_pr := probFeasible y_low y_up ιY A B C f ξ₀ e P ζ p
  have hUpr_wsc : TauCeti.IsWeakSeqClosed U_pr :=
    structprop_isWeakSeqClosed y_low y_up ιY A B C f ξ₀ e P hζ hp
  have hC_wsc : TauCeti.IsWeakSeqClosed (U_ad ∩ U_pr) :=
    (hUad_closed.isWeakSeqClosed_of_convex hUad_conv).inter hUpr_wsc
  have hJ_wlsc : TauCeti.IsWeakSeqLowerSemicontinuousOn (fun u ↦ (J_hat u : EReal)) (U_ad ∩ U_pr) :=
    (hJ_conv.isWeakSeqLowerSemicontinuousOn_coe isClosed_univ
      (hJ_lsc.lowerSemicontinuousOn univ)).mono (subset_univ _)
  have hcoerc : IsBounded (U_ad ∩ U_pr) ∨
      TauCeti.IsNormCoerciveOn (fun u ↦ (J_hat u : EReal)) (U_ad ∩ U_pr) := by
    rcases h_setting with hcoerc | hbdd
    · exact Or.inr (((isNormCoercive_coe_iff_tendsto_atTop J_hat).mpr hcoerc).isNormCoerciveOn _)
    · exact Or.inl (hbdd.subset inter_subset_left)
  obtain ⟨u₀, hu₀_mem, hu₀_min, -⟩ := TauCeti.exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace h_ne hC_wsc hJ_wlsc hcoerc
  refine ⟨u₀, hu₀_mem, isMinOn_iff.mpr fun u hu ↦ ?_⟩
  exact EReal.coe_le_coe_iff.mp (isMinOn_iff.mp hu₀_min u hu)

/-- Uniqueness of the minimizer for the reduced chance-constrained problem under strict convexity of
`J_hat` and a log-concave density for `ζ`. -/
theorem optprob_existsUnique (y_low y_up : Lp ℝ 2 μ) (ιY : Y →L[ℝ] Lp ℝ 2 μ)
    (A : Y ≃L[ℝ] V) (B : H →L[ℝ] V) (C : Lp ℝ 2 μ →L[ℝ] V) (f : V)
    (ξ₀ : H) (e : Fin K → H) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ζ : Ω → EuclideanSpace ℝ (Fin K)} (hζ : Measurable ζ)
    (h_density : ∃ f_dens : EuclideanSpace ℝ (Fin K) → ℝ≥0∞,
      Measurable f_dens ∧ TauCeti.LogConcave f_dens ∧ P.map ζ = volume.withDensity f_dens)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {U_ad : Set (Lp ℝ 2 μ)} (hUad_conv : Convex ℝ U_ad) (hUad_closed : IsClosed U_ad)
    {J_hat : Lp ℝ 2 μ → ℝ} (hJ_strict : StrictConvexOn ℝ univ J_hat)
    (hJ_lsc : LowerSemicontinuous J_hat)
    (h_ne : (U_ad ∩ probFeasible y_low y_up ιY A B C f ξ₀ e P ζ p).Nonempty)
    (h_setting : Tendsto J_hat (cobounded (Lp ℝ 2 μ)) atTop ∨ IsBounded U_ad) :
    ∃! u₀ : Lp ℝ 2 μ, u₀ ∈ U_ad ∩ probFeasible y_low y_up ιY A B C f ξ₀ e P ζ p ∧
      IsMinOn J_hat (U_ad ∩ probFeasible y_low y_up ιY A B C f ξ₀ e P ζ p) u₀ := by
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := optprob_exists y_low y_up ιY A B C f ξ₀ e P hζ hp hUad_conv
    hUad_closed hJ_strict.convexOn hJ_lsc h_ne h_setting
  have hUpr_conv : Convex ℝ (probFeasible y_low y_up ιY A B C f ξ₀ e P ζ p) :=
    structprop_convex y_low y_up ιY A B C f ξ₀ e P hζ h_density hp
  have hC_conv : Convex ℝ (U_ad ∩ probFeasible y_low y_up ιY A B C f ξ₀ e P ζ p) :=
    hUad_conv.inter hUpr_conv
  have hJ_strict_C :
      StrictConvexOn ℝ (U_ad ∩ probFeasible y_low y_up ιY A B C f ξ₀ e P ζ p) J_hat :=
    hJ_strict.subset (subset_univ _) hC_conv
  exact ⟨u₀, ⟨hu₀_mem, hu₀_min⟩, fun u ⟨hu_mem, hu_min⟩ ↦
    hJ_strict_C.eq_of_isMinOn hu_min hu₀_min hu_mem hu₀_mem⟩

/-- **Existence and uniqueness for the reduced chance-constrained optimal control problem**:
if `J_hat` is convex and lower semicontinuous, `U_ad` is closed and convex, `U_ad ∩ U_pr ≠ ∅`,
and either `J_hat` is coercive or `U_ad` is bounded, then the reduced chance-constrained optimal
control problem admits a minimizer; if additionally `J_hat` is strictly convex and `ζ` has a
log-concave density, the minimizer is unique. -/
theorem optprob (y_low y_up : Lp ℝ 2 μ) (ιY : Y →L[ℝ] Lp ℝ 2 μ)
    (A : Y ≃L[ℝ] V) (B : H →L[ℝ] V) (C : Lp ℝ 2 μ →L[ℝ] V) (f : V)
    (ξ₀ : H) (e : Fin K → H) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ζ : Ω → EuclideanSpace ℝ (Fin K)} (hζ : Measurable ζ)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {U_ad : Set (Lp ℝ 2 μ)} (hUad_conv : Convex ℝ U_ad) (hUad_closed : IsClosed U_ad)
    {J_hat : Lp ℝ 2 μ → ℝ} (hJ_conv : ConvexOn ℝ univ J_hat) (hJ_lsc : LowerSemicontinuous J_hat)
    (h_ne : (U_ad ∩ probFeasible y_low y_up ιY A B C f ξ₀ e P ζ p).Nonempty)
    (h_setting : Tendsto J_hat (cobounded (Lp ℝ 2 μ)) atTop ∨ IsBounded U_ad) :
    (∃ u₀ ∈ U_ad ∩ probFeasible y_low y_up ιY A B C f ξ₀ e P ζ p,
      IsMinOn J_hat (U_ad ∩ probFeasible y_low y_up ιY A B C f ξ₀ e P ζ p) u₀) ∧
      (StrictConvexOn ℝ univ J_hat →
        (∃ f_dens : EuclideanSpace ℝ (Fin K) → ℝ≥0∞,
          Measurable f_dens ∧ TauCeti.LogConcave f_dens ∧ P.map ζ = volume.withDensity f_dens) →
        ∃! u₀ : Lp ℝ 2 μ, u₀ ∈ U_ad ∩ probFeasible y_low y_up ιY A B C f ξ₀ e P ζ p ∧
          IsMinOn J_hat (U_ad ∩ probFeasible y_low y_up ιY A B C f ξ₀ e P ζ p) u₀) :=
  ⟨optprob_exists y_low y_up ιY A B C f ξ₀ e P hζ hp hUad_conv hUad_closed hJ_conv hJ_lsc h_ne
      h_setting,
    fun hJ_strict h_density ↦ optprob_existsUnique y_low y_up ιY A B C f ξ₀ e P hζ h_density hp
      hUad_conv hUad_closed hJ_strict hJ_lsc h_ne h_setting⟩

end

end ReducedOptimization

/-! ### Non-vacuity witness on `W^{1,2}_0(0, 1)` with multivariate Gaussian uncertainty -/

section Witnesses

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private lemma strictConvexOn_half_norm_sq_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u_d : E) :
    StrictConvexOn ℝ univ (fun u : E ↦ (1 / 2 : ℝ) * ‖u - u_d‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hdecomp : a • x + b • y - u_d = a • (x - u_d) + b • (y - u_d) := by
    calc a • x + b • y - u_d = a • x + b • y - (a + b) • u_d := by rw [hab, one_smul]
      _ = a • (x - u_d) + b • (y - u_d) := by rw [add_smul, smul_sub, smul_sub]; abel
  have h_inner : 2 * ⟪x - u_d, y - u_d⟫_ℝ = ‖x - u_d‖ ^ 2 + ‖y - u_d‖ ^ 2 - ‖x - y‖ ^ 2 := by
    rw [← show (x - u_d) - (y - u_d) = x - y by abel, norm_sub_sq_real (x - u_d) (y - u_d)]; ring
  have hnorm_sq : ‖a • (x - u_d) + b • (y - u_d)‖ ^ 2 =
      a * ‖x - u_d‖ ^ 2 + b * ‖y - u_d‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
      Real.norm_of_nonneg hb.le, real_inner_smul_left, real_inner_smul_right,
      show 2 * (a * (b * ⟪x - u_d, y - u_d⟫_ℝ)) = a * b * (2 * ⟪x - u_d, y - u_d⟫_ℝ) by ring,
      h_inner]
    calc (a * ‖x - u_d‖) ^ 2 + a * b * (‖x - u_d‖ ^ 2 + ‖y - u_d‖ ^ 2 - ‖x - y‖ ^ 2) +
          (b * ‖y - u_d‖) ^ 2
        = a * (a + b) * ‖x - u_d‖ ^ 2 + b * (a + b) * ‖y - u_d‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
            ring
      _ = a * ‖x - u_d‖ ^ 2 + b * ‖y - u_d‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
            rw [hab, mul_one, mul_one]
  have hpos : 0 < a * b * ‖x - y‖ ^ 2 := by
    have hnorm_pos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
    positivity
  dsimp only [smul_eq_mul]
  rw [hdecomp, hnorm_sq]
  linarith

private lemma logConcave_stdGaussian_density :
    ∃ g_dens : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞,
      Measurable g_dens ∧ TauCeti.LogConcave g_dens ∧
        Measure.map id (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))) =
          volume.withDensity g_dens := by
  let f_dens : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal ((2 * Real.pi) ^ (-(Fintype.card (Fin 2) : ℝ) / 2) *
      Real.exp (-‖x‖ ^ 2 / 2))
  have hf_lc : TauCeti.LogConcave f_dens := by
    have hconst := TauCeti.logConcave_const (E := EuclideanSpace ℝ (Fin 2))
      (ENNReal.ofReal ((2 * Real.pi) ^ (-(Fintype.card (Fin 2) : ℝ) / 2)))
    have hexp := TauCeti.logConcave_ofReal_exp_neg_mul_sq_norm (G := EuclideanSpace ℝ (Fin 2))
      (c := 1 / 2) (by norm_num)
    convert hconst.mul hexp using 1
    ext x
    simp only [Pi.mul_apply, f_dens]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
    congr 1
    rw [show -‖x‖ ^ 2 / 2 = -(1 / 2) * ‖x‖ ^ 2 by ring]
  exact ⟨f_dens, by dsimp only [f_dens]; fun_prop, hf_lc, by
    simpa only [Measure.map_id] using
      (TauCeti.Probability.stdGaussian_eq_withDensity (ι := Fin 2))⟩

private lemma witness_zero_mem_probFeasible :
    let Ω_dom : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
    let μ : Measure ℝ := volume.restrict (Ω_dom : Set ℝ)
    let Y := TauCeti.W1p0 (volume : Measure ℝ) Ω_dom 2
    let ιY : Y →L[ℝ] Lp ℝ 2 μ := TauCeti.W1p0.valueL
    let A : Y ≃L[ℝ] StrongDual ℝ Y := (InnerProductSpace.toDual ℝ Y).toContinuousLinearEquiv
    let B : Y →L[ℝ] StrongDual ℝ Y := A.toContinuousLinearMap
    let C : Lp ℝ 2 μ →L[ℝ] StrongDual ℝ Y :=
      (TauCeti.W1p0.divergencePairing (mu := volume) (Omega := Ω_dom) 2 2).comp
        (ContinuousLinearMap.inl ℝ (Lp ℝ 2 μ) (Lp ℝ 2 μ))
    let P : Measure (EuclideanSpace ℝ (Fin 2)) :=
      ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))
    ∃ (y_low y_up : Lp ℝ 2 μ) (e : Fin 2 → Y),
      (∀ᵐ x ∂μ, y_low x < y_up x) ∧ e ≠ 0 ∧
      (0 : Lp ℝ 2 μ) ∈ probFeasible y_low y_up ιY A B C (0 : StrongDual ℝ Y) (0 : Y) e P id
        (1 / 2) := by
  intro Ω_dom μ Y ιY A B C P
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ, Ω_dom]⟩
  let y_low : Lp ℝ 2 μ := (memLp_const (-2 : ℝ)).toLp _
  let y_up : Lp ℝ 2 μ := (memLp_const (2 : ℝ)).toLp _
  have hy_lt : ∀ᵐ x ∂μ, y_low x < y_up x := by
    filter_upwards [(memLp_const (-2 : ℝ)).coeFn_toLp,
      (memLp_const (2 : ℝ)).coeFn_toLp] with x h1 h2
    rw [h1, h2]
    norm_num
  obtain ⟨φ_fun, hsupp, hcomp, hdiff, hrange, hval⟩ := exists_contDiff_tsupport_subset
    (s := (Ω_dom : Set ℝ)) (x := (1 / 2 : ℝ)) (n := (⊤ : ℕ∞))
    (Ω_dom.isOpen.mem_nhds (mem_Ioo.mpr ⟨by norm_num, by norm_num⟩))
  let φ : TestFunction Ω_dom ℝ ⊤ := ⟨φ_fun, hdiff, hcomp, hsupp⟩
  let w : Y :=
    ⟨TauCeti.W1p.ofTestFunctionₗ volume Ω_dom 2 φ,
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  have hw_ne : w ≠ 0 := by
    intro hzero
    have hw0 : TauCeti.W1p.ofTestFunctionₗ volume Ω_dom 2 φ =
        TauCeti.W1p.ofTestFunctionₗ volume Ω_dom 2 0 := by
      have hw' : (w : TauCeti.W1p volume Ω_dom 2) = 0 := congrArg Subtype.val hzero
      simpa only [w, map_zero] using hw'
    have hphi : φ = 0 := TauCeti.W1p.ofTestFunctionₗ_injective hw0
    have h0 : φ_fun (1 / 2) = 0 := by
      simpa [φ] using congrArg (fun q : TestFunction Ω_dom ℝ ⊤ ↦ q (1 / 2)) hphi
    linarith
  let e : Fin 2 → Y := fun k ↦ if k = 0 then w else 0
  refine ⟨y_low, y_up, e, hy_lt, fun h ↦ hw_ne (by simpa [e] using congrFun h 0), ?_⟩
  rw [mem_probFeasible_iff, probFunc_apply, chanceEvent_eq_solutionOp_preimage]
  have hιY_w : ∀ᵐ x ∂μ, (ιY w) x = φ_fun x := by
    have hval_eq : ιY w = TauCeti.testFunctionLp (mu := volume) (Omega := Ω_dom) 2 φ := by
      dsimp only [ιY, w]
      rw [TauCeti.W1p0.valueL_apply, TauCeti.W1p.value_ofTestFunctionₗ]
    rw [hval_eq]
    exact TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := Ω_dom) 2 φ
  have hsub : {ω : EuclideanSpace ℝ (Fin 2) | |ω 0| ≤ 2} ⊆
      {ω : EuclideanSpace ℝ (Fin 2) |
        solutionOp A B C e ((0 : Lp ℝ 2 μ), id ω) ∈
          kHat ιY A B (0 : StrongDual ℝ Y) (0 : Y) y_low y_up} := by
    intro ω hω
    have hsol : solutionOp A B C e ((0 : Lp ℝ 2 μ), id ω) = (ω 0) • w := by
      simp [solutionOp_apply, B, e]
    have h0_rhs : ιY (A.symm ((0 : StrongDual ℝ Y) - B (0 : Y))) = (0 : Lp ℝ 2 μ) := by simp
    have hsmul_val : ιY ((ω 0) • w) = (ω 0) • ιY w := ιY.map_smul (ω 0) w
    rw [mem_ofPred_eq, hsol, mem_kHat_iff, h0_rhs, hsmul_val]
    filter_upwards [(memLp_const (-2 : ℝ)).coeFn_toLp, (memLp_const (2 : ℝ)).coeFn_toLp,
      Lp.coeFn_zero ℝ 2 μ, Lp.coeFn_smul (ω 0) (ιY w), hιY_w] with x hy1 hy2 hz hsmul hφx
    have hφ_bd := hrange (mem_range_self x)
    have hprod : |ω 0 * φ_fun x| ≤ 2 := by
      rw [abs_mul, abs_of_nonneg hφ_bd.1]
      exact (mul_le_of_le_one_right (abs_nonneg _) hφ_bd.2).trans hω
    rw [hz, Pi.zero_apply, hsmul, Pi.smul_apply, smul_eq_mul, hφx, hy1, hy2]
    exact ⟨by linarith [(abs_le.mp hprod).1], by linarith [(abs_le.mp hprod).2]⟩
  let X : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj 0
  have hX_norm : ‖X‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ω ↦ by
    simpa only [X, EuclideanSpace.coe_proj, one_mul, Real.norm_eq_abs] using
      PiLp.norm_apply_le ω 0
  have hX_memLp : MemLp X 2 P :=
    ((ProbabilityTheory.IsGaussian.memLp_two_id (μ := P)).norm.const_mul ‖X‖).mono'
      X.continuous.aestronglyMeasurable (.of_forall fun ω ↦ X.le_opNorm ω)
  have hcheb : P {ω | 2 ≤ |X ω - ∫ z, X z ∂P|} ≤
      ENNReal.ofReal (ProbabilityTheory.variance X P / 2 ^ 2) :=
    ProbabilityTheory.meas_ge_le_variance_div_sq hX_memLp (by norm_num)
  rw [ProbabilityTheory.integral_strongDual_stdGaussian,
    ProbabilityTheory.variance_dual_stdGaussian] at hcheb
  have hcompl_sub : ({ω : EuclideanSpace ℝ (Fin 2) | |ω 0| ≤ 2})ᶜ ⊆
      {ω : EuclideanSpace ℝ (Fin 2) | 2 ≤ |X ω - 0|} := by
    intro ω hω
    simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hω
    simpa only [mem_ofPred_eq, X, EuclideanSpace.coe_proj, sub_zero] using hω.le
  have hcompl_le : P ({ω : EuclideanSpace ℝ (Fin 2) | |ω 0| ≤ 2})ᶜ ≤ ENNReal.ofReal (1 / 4) := by
    refine (measure_mono hcompl_sub).trans (hcheb.trans (ENNReal.ofReal_le_ofReal ?_))
    have hsq : ‖X‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg X]
    linarith
  have hball_ge : (3 / 4 : ℝ) ≤ P.real {ω : EuclideanSpace ℝ (Fin 2) | |ω 0| ≤ 2} := by
    have hm : MeasurableSet {ω : EuclideanSpace ℝ (Fin 2) | |ω 0| ≤ 2} :=
      isClosed_le (continuous_abs.comp (EuclideanSpace.proj 0).continuous) continuous_const
        |>.measurableSet
    have hsum := measureReal_add_measureReal_compl hm (μ := P)
    rw [probReal_univ] at hsum
    have hle_real : P.real ({ω : EuclideanSpace ℝ (Fin 2) | |ω 0| ≤ 2})ᶜ ≤ 1 / 4 := by
      rw [Measure.real, ← ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hcompl_le
    linarith
  exact le_trans (by norm_num) (hball_ge.trans (measureReal_mono hsub))

/-- Non-vacuity benchmark instantiation of `structprop` and `optprob`: on the open interval
`Ω_dom = (0, 1) ⊂ ℝ`, with Sobolev state space `Y = W^{1,2}_0(Ω_dom)` (`TauCeti.W1p0`), weak
elliptic isomorphism `A = (I - Δ) : Y ≃L[ℝ] StrongDual ℝ Y`, canonical Sobolev-to-`L^2`
embedding `ιY = W1p0.valueL`, `L^2`-control pairing `C = W1p0.divergencePairing 2 2 (·, 0)`,
nonzero test-function random mode `e ≠ 0`, `L^2` target `u_d ≠ 0`, strict state bounds
`y_low < y_up` a.e., and 2-dimensional standard Gaussian random vector `ζ = id`, the feasible set
`U_ad ∩ U_pr` is nonempty, convex, and sequentially weakly closed, and `optprob` yields a unique
optimal control. -/
theorem sobolev_gaussian_chanceConstraint_witness :
    let Ω_dom : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
    let μ : Measure ℝ := volume.restrict (Ω_dom : Set ℝ)
    let Y := TauCeti.W1p0 (volume : Measure ℝ) Ω_dom 2
    let ιY : Y →L[ℝ] Lp ℝ 2 μ := TauCeti.W1p0.valueL
    let A : Y ≃L[ℝ] StrongDual ℝ Y := (InnerProductSpace.toDual ℝ Y).toContinuousLinearEquiv
    let C : Lp ℝ 2 μ →L[ℝ] StrongDual ℝ Y :=
      (TauCeti.W1p0.divergencePairing (mu := volume) (Omega := Ω_dom) 2 2).comp
        (ContinuousLinearMap.inl ℝ (Lp ℝ 2 μ) (Lp ℝ 2 μ))
    let B : Y →L[ℝ] StrongDual ℝ Y := A.toContinuousLinearMap
    let P : Measure (EuclideanSpace ℝ (Fin 2)) :=
      ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))
    let ζ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    let U_ad : Set (Lp ℝ 2 μ) := closedBall 0 1
    IsProbabilityMeasure P ∧
      ∃ (y_low y_up : Lp ℝ 2 μ) (e : Fin 2 → Y) (u_d : Lp ℝ 2 μ),
        (∀ᵐ x ∂μ, y_low x < y_up x) ∧ e ≠ 0 ∧ u_d ≠ 0 ∧
        TauCeti.IsWeakSeqClosed
          (probFeasible y_low y_up ιY A B C (0 : StrongDual ℝ Y) (0 : Y) e P ζ (1 / 2)) ∧
        Convex ℝ
          (probFeasible y_low y_up ιY A B C (0 : StrongDual ℝ Y) (0 : Y) e P ζ (1 / 2)) ∧
        ∃! u₀ : Lp ℝ 2 μ,
          u₀ ∈ U_ad ∩
            probFeasible y_low y_up ιY A B C (0 : StrongDual ℝ Y) (0 : Y) e P ζ (1 / 2) ∧
          IsMinOn (fun u ↦ (1 / 2 : ℝ) * ‖u - u_d‖ ^ 2)
            (U_ad ∩
              probFeasible y_low y_up ιY A B C (0 : StrongDual ℝ Y) (0 : Y) e P ζ (1 / 2)) u₀ := by
  intro Ω_dom μ Y ιY A C B P ζ U_ad
  have hP_prob : IsProbabilityMeasure P := ProbabilityTheory.isProbabilityMeasure_stdGaussian
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ, Ω_dom]⟩
  have hζ : Measurable ζ := measurable_id
  obtain ⟨y_low, y_up, e, hy_lt, he_ne, h0_pr⟩ := witness_zero_mem_probFeasible
  let u_d : Lp ℝ 2 μ := (memLp_const (1 / 2 : ℝ)).toLp _
  have hu_d_ne : u_d ≠ 0 := by
    intro h0
    have hμ0 : μ univ ≠ 0 := by simp [μ, Ω_dom]
    have hae : ∀ᵐ x ∂μ, (1 / 2 : ℝ) = 0 := by
      filter_upwards [(memLp_const (1 / 2 : ℝ)).coeFn_toLp,
        show (u_d : ℝ → ℝ) =ᵐ[μ] 0 from h0 ▸ Lp.coeFn_zero ℝ 2 μ] with x h1 h2
      rw [← h1, h2, Pi.zero_apply]
    rw [ae_iff, show {a : ℝ | ¬(1 / 2 : ℝ) = 0} = univ from
      eq_univ_of_forall fun _ ↦ by norm_num] at hae
    exact hμ0 hae
  have h_dens := logConcave_stdGaussian_density
  have hp : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hwsc :=
    structprop_isWeakSeqClosed y_low y_up ιY A B C (0 : StrongDual ℝ Y) (0 : Y) e P hζ hp
  have hconv :=
    structprop_convex y_low y_up ιY A B C (0 : StrongDual ℝ Y) (0 : Y) e P hζ h_dens hp
  have h0_mem : (0 : Lp ℝ 2 μ) ∈
      U_ad ∩ probFeasible y_low y_up ιY A B C (0 : StrongDual ℝ Y) (0 : Y) e P ζ (1 / 2) :=
    ⟨mem_closedBall_self zero_le_one, h0_pr⟩
  let J_hat : Lp ℝ 2 μ → ℝ := fun u ↦ (1 / 2 : ℝ) * ‖u - u_d‖ ^ 2
  have hJ_strict : StrictConvexOn ℝ univ J_hat := strictConvexOn_half_norm_sq_sub u_d
  have hJ_cont : Continuous J_hat := by dsimp only [J_hat]; fun_prop
  have hcoerc : Tendsto J_hat (cobounded (Lp ℝ 2 μ)) atTop := by
    refine (isNormCoercive_coe_iff_tendsto_atTop J_hat).mp ?_
    refine TauCeti.isNormCoercive_of_rpow_norm_le (α := 1 / 4) (β := (1 / 2 : ℝ) * ‖u_d‖ ^ 2)
      (p := 2) (by norm_num) (by norm_num) fun u ↦ ?_
    have htri : ‖u‖ ≤ ‖u - u_d‖ + ‖u_d‖ := by
      simpa only [sub_add_cancel] using norm_add_le (u - u_d) u_d
    have hsq : ‖u‖ ^ 2 ≤ 2 * ‖u - u_d‖ ^ 2 + 2 * ‖u_d‖ ^ 2 := by
      nlinarith [sq_nonneg (‖u - u_d‖ - ‖u_d‖), norm_nonneg u]
    dsimp only [J_hat]
    rw [Real.rpow_two]
    exact EReal.coe_le_coe_iff.mpr (by linarith)
  exact ⟨hP_prob, y_low, y_up, e, u_d, hy_lt, he_ne, hu_d_ne, hwsc, hconv,
    optprob_existsUnique y_low y_up ιY A B C (0 : StrongDual ℝ Y) (0 : Y) e P hζ h_dens hp
      (convex_closedBall 0 1) isClosed_closedBall hJ_strict hJ_cont.lowerSemicontinuous
      ⟨0, h0_mem⟩ (Or.inl hcoerc)⟩

/-- Sharpness witness for `convexitylemma`: without log-concavity of the density, a superlevel set
`{u | p ≤ P(g(u, ζ) ∈ K)}` need not be convex (demonstrated on a symmetric bimodal mixture). -/
theorem not_convex_probFeasible_of_non_logConcave :
    let f₀ : ℝ → ℝ≥0∞ := fun t ↦
      (Icc (-3 : ℝ) (-2)).indicator (fun _ ↦ (1 / 2 : ℝ≥0∞)) t +
        (Icc (2 : ℝ) 3).indicator (fun _ ↦ (1 / 2 : ℝ≥0∞)) t
    let P : Measure ℝ := volume.withDensity f₀
    let ζ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ ↦ t)
    let g : (ℝ × EuclideanSpace ℝ (Fin 1)) →ₗ[ℝ] ℝ :=
      { toFun := fun p ↦ p.1 + p.2 0
        map_add' := fun p q ↦ by simp [add_add_add_comm]
        map_smul' := fun c p ↦ by simp [mul_add] }
    IsProbabilityMeasure P ∧
      ¬ Convex ℝ {u : ℝ | (1 / 2 : ℝ) ≤ P.real {ω : ℝ | g (u, ζ ω) ∈ Icc (-1 : ℝ) 1}} := by
  intro f₀ P ζ g
  have hIcc1 : (volume (Icc (-3 : ℝ) (-2)) : ℝ≥0∞) = 1 := by rw [Real.volume_Icc]; norm_num
  have hIcc2 : (volume (Icc (2 : ℝ) 3) : ℝ≥0∞) = 1 := by rw [Real.volume_Icc]; norm_num
  have hlintegral_f₀ : ∫⁻ t, f₀ t ∂volume = 1 := by
    simp only [f₀]
    rw [lintegral_add_left (measurable_const.indicator measurableSet_Icc),
      lintegral_indicator_const measurableSet_Icc, lintegral_indicator_const measurableSet_Icc,
      hIcc1, hIcc2]
    simpa only [smul_eq_mul, mul_one] using ENNReal.add_halves 1
  have hP_prob : IsProbabilityMeasure P :=
    ⟨by dsimp only [P]; rw [withDensity_apply _ MeasurableSet.univ, restrict_univ, hlintegral_f₀]⟩
  refine ⟨hP_prob, fun hconv ↦ ?_⟩
  have hm2 : (-2 : ℝ) ∈ {u : ℝ | (1 / 2 : ℝ) ≤ P.real {ω : ℝ | g (u, ζ ω) ∈ Icc (-1 : ℝ) 1}} := by
    have hsub : Icc (2 : ℝ) 3 ⊆ {ω : ℝ | g (-2, ζ ω) ∈ Icc (-1 : ℝ) 1} := fun ω ⟨h1, h2⟩ ↦ by
      change -1 ≤ (-2 : ℝ) + ω ∧ (-2 : ℝ) + ω ≤ 1
      exact ⟨by linarith, by linarith⟩
    have hge : (1 / 2 : ℝ≥0∞) ≤ P (Icc (2 : ℝ) 3) := by
      dsimp only [P]
      rw [withDensity_apply _ measurableSet_Icc]
      have hle := setLIntegral_mono' (μ := volume) (s := Icc (2 : ℝ) 3) measurableSet_Icc
        (f := fun _ ↦ (1 / 2 : ℝ≥0∞)) (g := f₀) fun t ht ↦ by
        simp only [f₀, indicator_of_mem ht]
        exact le_add_self
      rwa [setLIntegral_const, hIcc2, mul_one] at hle
    have hr : (1 / 2 : ℝ) ≤ P.real (Icc (2 : ℝ) 3) := by
      rw [Measure.real, ← ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact ENNReal.toReal_mono (measure_ne_top P _) (by simpa using hge)
    exact hr.trans (measureReal_mono hsub)
  have hp2 : (2 : ℝ) ∈ {u : ℝ | (1 / 2 : ℝ) ≤ P.real {ω : ℝ | g (u, ζ ω) ∈ Icc (-1 : ℝ) 1}} := by
    have hsub : Icc (-3 : ℝ) (-2) ⊆ {ω : ℝ | g (2, ζ ω) ∈ Icc (-1 : ℝ) 1} := fun ω ⟨h1, h2⟩ ↦ by
      change -1 ≤ (2 : ℝ) + ω ∧ (2 : ℝ) + ω ≤ 1
      exact ⟨by linarith, by linarith⟩
    have hge : (1 / 2 : ℝ≥0∞) ≤ P (Icc (-3 : ℝ) (-2)) := by
      dsimp only [P]
      rw [withDensity_apply _ measurableSet_Icc]
      have hle := setLIntegral_mono' (μ := volume) (s := Icc (-3 : ℝ) (-2)) measurableSet_Icc
        (f := fun _ ↦ (1 / 2 : ℝ≥0∞)) (g := f₀) fun t ht ↦ by
        simp only [f₀, indicator_of_mem ht]
        exact le_self_add
      rwa [setLIntegral_const, hIcc1, mul_one] at hle
    have hr : (1 / 2 : ℝ) ≤ P.real (Icc (-3 : ℝ) (-2)) := by
      rw [Measure.real, ← ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact ENNReal.toReal_mono (measure_ne_top P _) (by simpa using hge)
    exact hr.trans (measureReal_mono hsub)
  have h0 := hconv hm2 hp2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  rw [smul_eq_mul, smul_eq_mul, show (1 / 2 : ℝ) * (-2) + 1 / 2 * 2 = 0 by ring] at h0
  dsimp only [mem_ofPred_eq] at h0
  have hevent0 : {ω : ℝ | g (0, ζ ω) ∈ Icc (-1 : ℝ) 1} = Icc (-1 : ℝ) 1 := by
    ext ω; simp [g, ζ]
  have hP0 : P (Icc (-1 : ℝ) 1) = 0 := by
    dsimp only [P]
    rw [withDensity_apply _ measurableSet_Icc]
    have heq : ∫⁻ t in Icc (-1 : ℝ) 1, f₀ t ∂volume = ∫⁻ _ in Icc (-1 : ℝ) 1, (0 : ℝ≥0∞) := by
      refine setLIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
      simp [f₀, show t ∉ Icc (-3 : ℝ) (-2) from fun h ↦ by linarith [ht.1, h.2],
        show t ∉ Icc (2 : ℝ) 3 from fun h ↦ by linarith [ht.2, h.1]]
    rw [heq, lintegral_zero]
  rw [hevent0, Measure.real, hP0] at h0
  norm_num at h0

/-- Sharpness witness for `optprob`: dropping strict convexity of `J_hat` allows multiple distinct
minimizers on a nonempty closed convex chance-constrained feasible set. -/
theorem not_unique_optprob_of_not_strictConvex :
    let Ω_dom : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
    let μ : Measure ℝ := volume.restrict (Ω_dom : Set ℝ)
    let U_ad : Set (Lp ℝ 2 μ) := closedBall 0 1
    let J_hat : Lp ℝ 2 μ → ℝ := fun _ ↦ 0
    ConvexOn ℝ univ J_hat ∧ LowerSemicontinuous J_hat ∧
      ∃ u₁ u₂ : Lp ℝ 2 μ, u₁ ≠ u₂ ∧ u₁ ∈ U_ad ∧ u₂ ∈ U_ad ∧
        IsMinOn J_hat U_ad u₁ ∧ IsMinOn J_hat U_ad u₂ := by
  intro Ω_dom μ U_ad J_hat
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ, Ω_dom]⟩
  let u₁ : Lp ℝ 2 μ := 0
  let u₂ : Lp ℝ 2 μ := (memLp_const (1 / 2 : ℝ)).toLp _
  have hne : u₁ ≠ u₂ := by
    intro h0
    have hμ0 : μ univ ≠ 0 := by simp [μ, Ω_dom]
    have hae : ∀ᵐ x ∂μ, (1 / 2 : ℝ) = 0 := by
      filter_upwards [(memLp_const (1 / 2 : ℝ)).coeFn_toLp,
        show (u₂ : ℝ → ℝ) =ᵐ[μ] 0 from h0 ▸ Lp.coeFn_zero ℝ 2 μ] with x h1 h2
      rw [← h1, h2, Pi.zero_apply]
    rw [ae_iff, show {a : ℝ | ¬(1 / 2 : ℝ) = 0} = univ from
      eq_univ_of_forall fun _ ↦ by norm_num] at hae
    exact hμ0 hae
  have hu₂_norm : ‖u₂‖ ≤ 1 := by
    have hbd : eLpNorm (u₂ : ℝ → ℝ) 2 μ ≤
        μ univ ^ (ENNReal.toReal 2)⁻¹ * ENNReal.ofReal (1 / 2 : ℝ) := by
      refine eLpNorm_le_of_ae_bound (C := 1 / 2) (Lp.aestronglyMeasurable u₂) ?_
      filter_upwards [(memLp_const (1 / 2 : ℝ)).coeFn_toLp] with x hx
      rw [hx]
      norm_num
    have hμ_univ : μ univ = 1 := by simp [μ, Ω_dom]
    rw [Lp.norm_def]
    calc (eLpNorm (u₂ : ℝ → ℝ) 2 μ).toReal
        ≤ (μ univ ^ (ENNReal.toReal 2)⁻¹ * ENNReal.ofReal (1 / 2 : ℝ)).toReal :=
          ENNReal.toReal_mono (by rw [hμ_univ]; simp) hbd
      _ ≤ 1 := by rw [hμ_univ]; norm_num
  exact ⟨convexOn_const 0 convex_univ, continuous_const.lowerSemicontinuous,
    u₁, u₂, hne, mem_closedBall_self zero_le_one, mem_closedBall_zero_iff.mpr hu₂_norm,
    isMinOn_const, isMinOn_const⟩

end Witnesses

end Papers.arxiv_2412_05125
