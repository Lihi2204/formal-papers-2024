module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Chaudhary, Ujjwal Koley, Emil
   Wiedemann, "Dissipative measure-valued solutions and weak-strong uniqueness for the Euler
   alignment system", arXiv:2412.09590, https://arxiv.org/abs/2412.09590, DOI:
   https://doi.org/10.1007/s00028-025-01150-1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.09590/README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Convolution
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2412_09590.PeriodicTorusKernel

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.Sequences

/-!
# Periodic Torus Mollification, Arzelà–Ascoli Compactness, and Product Approximation

This module develops spatial mollification, uniform-in-time weak compactness, and separable
lower-approximation tools on $\mathbb{T}^d = (\mathbb{R} / 2\pi\mathbb{Z})^d$ for the
vanishing-viscosity passage to dissipative measure-valued solutions under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2412.09590».torusBump`, `Papers.«arxiv-2412.09590».torusKernel`,
  `Papers.«arxiv-2412.09590».torusMollify`, `Papers.«arxiv-2412.09590».isSmoothTorus_torusMollify`,
  `Papers.«arxiv-2412.09590».tendstoUniformly_torusMollify`
- `Papers.«arxiv-2412.09590».HasSmoothSpatialLift`,
  `Papers.«arxiv-2412.09590».exists_smoothSpace_approx_of_isC1SpaceTime`
- `Papers.«arxiv-2412.09590».exists_subseq_tendsto_uniformOn_torus_inner`,
  `Papers.«arxiv-2412.09590».exists_subseq_tendsto_uniformOn_torus_integral`
- `Papers.«arxiv-2412.09590».exists_finset_nonneg_prod_approx_le`

## Source correspondence

- `arXiv:2412.09590` (`main.tex`), Section 2
  (`\label{dissipative weak solution}`, `\label{DD1}`) and Section 3 (`\label{Section 3}`,
  `\eqref{energy bounds}`–`\eqref{energy bounds_01}`, `\eqref{today9}`–`\eqref{today13}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2412_09590

open ContinuousLinearMap Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Convolution ENNReal RealInnerProductSpace

/-! ### 1. Periodic spatial mollification and smooth approximation of `IsC1SpaceTime` tests -/

/-- Smooth radial bump on $\mathbb{R}^d$ supported in the ball of radius $1 / (k + 1)$. -/
noncomputable def torusBump (d : ℕ) (k : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) where
  rIn := 1 / (2 * ((k : ℝ) + 1))
  rOut := 1 / ((k : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := div_lt_div_of_pos_left one_pos (by positivity) (by linarith)

@[simp] lemma torusBump_rIn (d k : ℕ) : (torusBump d k).rIn = 1 / (2 * ((k : ℝ) + 1)) := by rfl
@[simp] lemma torusBump_rOut (d k : ℕ) : (torusBump d k).rOut = 1 / ((k : ℝ) + 1) := by rfl

/-- Unit-mass $C_c^\infty(\mathbb{R}^d)$ mollifier kernel of radius $1 / (k + 1)$. -/
noncomputable def torusKernel (d : ℕ) (k : ℕ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  (torusBump d k).normed volume
lemma torusKernel_def (d : ℕ) (k : ℕ) : torusKernel d k = (torusBump d k).normed volume := by rfl

private lemma tendsto_torusBump_rOut (d : ℕ) :
    Tendsto (fun k ↦ (torusBump d k).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
private lemma torusBump_rOut_le_one (d : ℕ) (k : ℕ) : (torusBump d k).rOut ≤ 1 :=
  div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)

private lemma convolution_eq_setIntegral_tsupport {d : ℕ} {F₁ E F₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] (L : F₁ →L[ℝ] E →L[ℝ] F₂)
    (f : EuclideanSpace ℝ (Fin d) → F₁) (g : EuclideanSpace ℝ (Fin d) → E)
    (x : EuclideanSpace ℝ (Fin d)) :
    (f ⋆[L, volume] g) x = ∫ y in tsupport f, L (f y) (g (x - y)) := by
  symm; refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
  have hfy : f y = 0 := by by_contra hne; exact hy (subset_tsupport f hne)
  simp [hfy]

private lemma contDiff_uncurry_convolution_left {d : ℕ} {P F₁ E F₂ : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (L : F₁ →L[ℝ] E →L[ℝ] F₂) {f : EuclideanSpace ℝ (Fin d) → F₁} (hcf : HasCompactSupport f)
    {n : ℕ∞} (hf : ContDiff ℝ n f) {g : P → EuclideanSpace ℝ (Fin d) → E}
    (hg : ContDiff ℝ n (uncurry g)) :
    ContDiff ℝ n (fun q : P × EuclideanSpace ℝ (Fin d) ↦ (f ⋆[L, volume] g q.1) q.2) := by
  have heq : (fun q : P × EuclideanSpace ℝ (Fin d) ↦ (f ⋆[L, volume] g q.1) q.2) =
      fun q ↦ ∫ y in tsupport f, L (f y) (g q.1 (q.2 - y)) := by
    ext q; exact convolution_eq_setIntegral_tsupport L f (g q.1) q.2
  have harg : ContDiff ℝ n
      (fun r : (P × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦ (r.1.1, r.1.2 - r.2)) :=
    (contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).sub contDiff_snd)
  have hint := L.isBoundedBilinearMap.contDiff.comp₂ (hf.comp contDiff_snd) (hg.comp harg)
  rw [heq]; exact ContDiff.parametric_integral hcf Subset.rfl (hcf.measure_lt_top).ne hint

private lemma continuous_iteratedFDeriv_convolution_left {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → EuclideanSpace ℝ (Fin d) → E}
    (hg : Continuous (uncurry g)) :
    ∀ (m : ℕ) {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
      [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] (L : F₁ →L[ℝ] E →L[ℝ] F₂)
      {f : EuclideanSpace ℝ (Fin d) → F₁}, HasCompactSupport f → ContDiff ℝ (⊤ : ℕ∞) f →
      Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        iteratedFDeriv ℝ m (f ⋆[L, volume] g q.1) q.2)
  | 0, _, _, _, _, _, _, L, f, hcf, hf =>
    (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin d)) _).symm.continuous.comp <|
      contDiff_zero.mp <| contDiff_uncurry_convolution_left L hcf (hf.of_le zero_le)
        (contDiff_zero.mpr hg)
  | m + 1, _, _, _, _, _, _, L, f, hcf, hf => by
    have hfd : ∀ t : ℝ, fderiv ℝ (f ⋆[L, volume] g t) =
        (fderiv ℝ f ⋆[L.precompL (EuclideanSpace ℝ (Fin d)), volume] g t) := fun t ↦ by
      funext x; have hgt := (hg.comp (Continuous.prodMk_right t)).locallyIntegrable (μ := volume)
      exact (hcf.hasFDerivAt_convolution_left L (hf.of_le (by norm_cast)) hgt x).fderiv
    have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        iteratedFDeriv ℝ (m + 1) (f ⋆[L, volume] g q.1) q.2) =
        fun q ↦ (continuousMultilinearCurryRightEquiv' ℝ m (EuclideanSpace ℝ (Fin d)) _).symm
          (iteratedFDeriv ℝ m
            (fderiv ℝ f ⋆[L.precompL (EuclideanSpace ℝ (Fin d)), volume] g q.1) q.2) := by
      funext q; rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, hfd q.1]
    rw [heq]
    exact (continuousMultilinearCurryRightEquiv' ℝ m (EuclideanSpace ℝ (Fin d))
      _).symm.continuous.comp <| continuous_iteratedFDeriv_convolution_left hg m
        (L.precompL (EuclideanSpace ℝ (Fin d))) (hcf.fderiv ℝ) (hf.fderiv_right (by norm_cast))

private lemma tendstoUniformlyOn_torusKernel_convolution {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {T : ℝ}
    {H : ℝ → EuclideanSpace ℝ (Fin d) → E} (hH : Continuous (uncurry H)) :
    TendstoUniformlyOn
      (fun k (p : ℝ × PeriodicTorus d) ↦
        (torusKernel d k ⋆[lsmul ℝ ℝ, volume] H p.1) (torusCenteredRep p.2))
      (fun p : ℝ × PeriodicTorus d ↦ H p.1 (torusCenteredRep p.2)) atTop (Icc 0 T ×ˢ univ) := by
  let K : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Icc 0 T ×ˢ closedBall 0 (Real.sqrt d * Real.pi + 1)
  have huK := (isCompact_Icc.prod (isCompact_closedBall _ _)).uniformContinuousOn_of_continuous
    (s := K) hH.continuousOn
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp huK (ε / 2) (half_pos hε)
  filter_upwards [(tendsto_torusBump_rOut d).eventually (gt_mem_nhds hδ)] with k hk ⟨t, z⟩ hp
  set x := torusCenteredRep z
  have hxK : (t, x) ∈ K :=
    ⟨hp.1, by rw [mem_closedBall_zero_iff]; linarith [norm_torusCenteredRep_le z]⟩
  have hHt := (hH.comp (Continuous.prodMk_right t)).aestronglyMeasurable (μ := volume)
  have hball : ∀ y ∈ ball x (torusBump d k).rOut, dist (H t y) (H t x) ≤ ε / 2 := fun y hy ↦ by
    have hyx : dist y x < (torusBump d k).rOut := hy
    have hyK : (t, y) ∈ K := ⟨hp.1, by
      rw [mem_closedBall_zero_iff]; have htri := norm_le_insert' y x
      rw [← dist_eq_norm] at htri; linarith [norm_torusCenteredRep_le z, torusBump_rOut_le_one d k]⟩
    have hdK : dist (t, y) (t, x) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hyx.trans hk
    exact (hdist (t, y) hyK (t, x) hxK hdK).le
  rw [dist_comm]
  exact lt_of_le_of_lt ((torusBump d k).dist_normed_convolution_le (μ := volume) hHt hball)
    (half_lt_self hε)
private lemma exists_latticePoint_eq' {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    ∃ m : Fin d → ℤ, y = torusCenteredRep (torusQuot y) + latticePoint m := by
  have hcoord : ∀ i : Fin d, ∃ m : ℤ,
      y i = torusCenteredRep (torusQuot y) i + 2 * Real.pi * (m : ℝ) := fun i ↦ by
    have hq : ((y i : ℝ) : AddCircle (2 * Real.pi)) =
        ((torusCenteredRep (torusQuot y) i : ℝ) : AddCircle (2 * Real.pi)) := by
      simpa only [torusQuot_apply] using
        (congrFun (torusQuot_torusCenteredRep (torusQuot y)) i).symm
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hq
    rcases hq with ⟨m, hm⟩; refine ⟨-m, ?_⟩
    have hm' : (m : ℝ) * (2 * Real.pi) = -y i + torusCenteredRep (torusQuot y) i := by
      simpa [zsmul_eq_mul] using hm
    push_cast; linarith
  choose m hm using hcoord; exact ⟨m, by ext i; simpa using hm i⟩

/-- Spatial mollification of $f : \mathbb{T}^d \to E$ at scale $1 / (k + 1)$ by convolution of its
periodic lift with `torusKernel d k` on $\mathbb{R}^d$. -/
noncomputable def torusMollify {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (f : PeriodicTorus d → E) (z : PeriodicTorus d) : E :=
  (torusKernel d k ⋆[lsmul ℝ ℝ, volume] torusLift f) (torusCenteredRep z)
lemma torusMollify_def {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (f : PeriodicTorus d → E) (z : PeriodicTorus d) :
    torusMollify k f z =
      (torusKernel d k ⋆[lsmul ℝ ℝ, volume] torusLift f) (torusCenteredRep z) := by rfl
@[simp] lemma torusMollify_torusQuot {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (f : PeriodicTorus d → E) (x : EuclideanSpace ℝ (Fin d)) :
    torusMollify k f (torusQuot x) = (torusKernel d k ⋆[lsmul ℝ ℝ, volume] torusLift f) x := by
  rcases exists_latticePoint_eq' x with ⟨m, hm⟩; rw [torusMollify_def]; conv_rhs => rw [hm]
  simp only [convolution_def, lsmul_apply]; congr 1; ext y
  have hshift : torusCenteredRep (torusQuot x) + latticePoint m - y =
      (torusCenteredRep (torusQuot x) - y) + latticePoint m := by abel
  rw [hshift, torusLift_add_latticePoint]

/-- Spatial mollification of any continuous function on $\mathbb{T}^d$ is $C^\infty$. -/
theorem isSmoothTorus_torusMollify {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) {f : PeriodicTorus d → E} (hf : Continuous f) :
    IsSmoothTorus (torusMollify k f) := by
  have hl : torusLift (torusMollify k f) =
      (torusKernel d k ⋆[lsmul ℝ ℝ, volume] torusLift f) := by
    ext x; rw [torusLift_apply]; exact torusMollify_torusQuot k f x
  rw [isSmoothTorus_iff, hl]
  exact (torusBump d k).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
    (torusBump d k).contDiff_normed (continuous_torusLift_iff.mpr hf).locallyIntegrable

/-- For every continuous $f : \mathbb{T}^d \to E$ into a Banach space, `torusMollify k f` converges
uniformly to $f$ on $\mathbb{T}^d$ as $k \to \infty$. -/
theorem tendstoUniformly_torusMollify {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : PeriodicTorus d → E} (hf : Continuous f) :
    TendstoUniformly (fun k ↦ torusMollify k f) f atTop := by
  have hH : Continuous (uncurry fun (_ : ℝ) (x : EuclideanSpace ℝ (Fin d)) ↦ torusLift f x) :=
    (continuous_torusLift_iff.mpr hf).comp continuous_snd
  have h0 := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_torusKernel_convolution (T := 0) hH)
  rw [Metric.tendstoUniformly_iff]; intro ε hε; filter_upwards [h0 ε hε] with k hk z
  simpa only [torusMollify_def, torusLift_torusCenteredRep] using
    hk (0, z) ⟨⟨le_rfl, le_rfl⟩, mem_univ z⟩

/-- Predicate that $\varphi : \mathbb{R} \to \mathbb{T}^d \to E$ admits a globally $C^1$, spatially
$(2\pi\mathbb{Z})^d$-periodic lift on $\mathbb{R} \times \mathbb{R}^d$ whose spatial slices are
$C^\infty$ with jointly continuous iterated spatial Fréchet derivatives of every order. -/
def HasSmoothSpatialLift {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (φ : ℝ → PeriodicTorus d → E) : Prop :=
  ∃ Φ : ℝ → EuclideanSpace ℝ (Fin d) → E,
    ContDiff ℝ 1 (uncurry Φ) ∧ (∀ t, ContDiff ℝ (⊤ : ℕ∞) (Φ t)) ∧
    (∀ n : ℕ, Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      iteratedFDeriv ℝ n (Φ p.1) p.2)) ∧
    (∀ t (m : Fin d → ℤ) x, Φ t (x + latticePoint m) = Φ t x) ∧
    ∀ t ∈ Icc 0 T, ∀ x, φ t (torusQuot x) = Φ t x
@[simp] lemma hasSmoothSpatialLift_iff {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} {φ : ℝ → PeriodicTorus d → E} :
    HasSmoothSpatialLift T φ ↔
      ∃ Φ : ℝ → EuclideanSpace ℝ (Fin d) → E,
        ContDiff ℝ 1 (uncurry Φ) ∧ (∀ t, ContDiff ℝ (⊤ : ℕ∞) (Φ t)) ∧
        (∀ n : ℕ, Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          iteratedFDeriv ℝ n (Φ p.1) p.2)) ∧
        (∀ t (m : Fin d → ℤ) x, Φ t (x + latticePoint m) = Φ t x) ∧
        ∀ t ∈ Icc 0 T, ∀ x, φ t (torusQuot x) = Φ t x := by rfl

/-- Every function satisfying `HasSmoothSpatialLift T φ` satisfies `IsC1SpaceTime T φ`. -/
theorem HasSmoothSpatialLift.isC1SpaceTime {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} {φ : ℝ → PeriodicTorus d → E} (hφ : HasSmoothSpatialLift T φ) :
    IsC1SpaceTime T φ := by
  rcases hφ with ⟨Φ, hC1, _, _, hper, heq⟩; exact isC1SpaceTime_iff.mpr ⟨Φ, hC1, hper, heq⟩

/-- Every function with `HasSmoothSpatialLift T φ` has $C^\infty$ spatial slices on $[0, T]$. -/
theorem HasSmoothSpatialLift.isSmoothTorus {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} {φ : ℝ → PeriodicTorus d → E} (hφ : HasSmoothSpatialLift T φ)
    {t : ℝ} (ht : t ∈ Icc 0 T) : IsSmoothTorus (φ t) := by
  rcases hφ with ⟨Φ, _, hsm, _, _, heq⟩
  have hl : torusLift (φ t) = Φ t := by ext x; rw [torusLift_apply]; exact heq t ht x
  rw [isSmoothTorus_iff, hl]; exact hsm t
private lemma iteratedFDeriv_comp_add_const_eq {d : ℕ} :
    ∀ (n : ℕ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {g : EuclideanSpace ℝ (Fin d) → F}, ContDiff ℝ (⊤ : ℕ∞) g →
      ∀ y c : EuclideanSpace ℝ (Fin d),
        iteratedFDeriv ℝ n (fun z ↦ g (z + c)) y = iteratedFDeriv ℝ n g (y + c)
  | 0, _, _, _, _, _, _, _ => rfl
  | n + 1, _, _, _, g, hg, y, c => by
    rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right,
      Function.comp_apply, Function.comp_apply]; congr 1
    have hfd : (fun z ↦ fderiv ℝ (fun w ↦ g (w + c)) z) = fun z ↦ fderiv ℝ g (z + c) := by
      funext z
      exact (((hg.of_le (by norm_cast : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable one_ne_zero
        (z + c)).hasFDerivAt.comp z ((hasFDerivAt_id z).add_const c)).fderiv
    rw [hfd]; exact iteratedFDeriv_comp_add_const_eq n (hg.fderiv_right (by norm_cast)) y c
private noncomputable def localSection {d : ℕ} (z₀ w : PeriodicTorus d) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (AddCircle.equivIoc (2 * Real.pi) (torusCenteredRep z₀ i - Real.pi) (w i))
private lemma torusQuot_localSection {d : ℕ} (z₀ w : PeriodicTorus d) :
    torusQuot (localSection z₀ w) = w := by
  ext i; rw [torusQuot_apply]; exact (AddCircle.equivIoc (2 * Real.pi) _).symm_apply_apply (w i)
private lemma continuousAt_localSection {d : ℕ} (z₀ : PeriodicTorus d) :
    ContinuousAt (localSection z₀) z₀ := by
  refine (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.continuousAt.comp
    (continuousAt_pi.mpr fun i ↦ ?_)
  have hne : z₀ i ≠ ((torusCenteredRep z₀ i - Real.pi : ℝ) : AddCircle (2 * Real.pi)) := by
    intro heq
    have hcoe : ((torusCenteredRep z₀ i : ℝ) : AddCircle (2 * Real.pi)) = z₀ i := by
      simpa only [torusQuot_apply] using congrFun (torusQuot_torusCenteredRep z₀) i
    have h0 : ((Real.pi : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
      simpa [← AddCircle.coe_sub] using sub_eq_zero.mpr (hcoe.trans heq)
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at h0; rcases h0 with ⟨k, hk⟩
    have hk' : (k : ℝ) * (2 * Real.pi) = Real.pi := by simpa [zsmul_eq_mul] using hk
    rcases le_or_gt k 0 with hk0 | hk0
    · have hk_le : (k : ℝ) ≤ 0 := Int.cast_nonpos.mpr hk0; nlinarith [Real.pi_pos]
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
      nlinarith [Real.pi_pos]
  exact continuous_subtype_val.continuousAt.comp <|
    (AddCircle.continuousAt_equivIoc (2 * Real.pi) _ hne).comp
      (f := fun p : PeriodicTorus d ↦ p i) ((continuous_apply i).continuousAt)

/-- Under `HasSmoothSpatialLift T φ`, every $n$-th order spatial Fréchet derivative of
`torusLift (φ t)` at `torusCenteredRep z` is jointly continuous on $[0, T] \times \mathbb{T}^d$. -/
theorem HasSmoothSpatialLift.continuousOn_iteratedFDeriv_torusLift {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ} {φ : ℝ → PeriodicTorus d → E}
    (hφ : HasSmoothSpatialLift T φ) (n : ℕ) :
    ContinuousOn
      (fun p : ℝ × PeriodicTorus d ↦ iteratedFDeriv ℝ n (torusLift (φ p.1)) (torusCenteredRep p.2))
      (Icc 0 T ×ˢ univ) := by
  rcases hφ with ⟨Φ, _, hsm, hcont, hper, heq⟩; intro ⟨t₀, z₀⟩ hp₀
  have hsec : ContinuousAt (fun p : ℝ × PeriodicTorus d ↦ (p.1, localSection z₀ p.2)) (t₀, z₀) :=
    continuousAt_fst.prodMk <| ContinuousAt.comp (f := Prod.snd) (g := localSection z₀)
      (continuousAt_localSection z₀) continuousAt_snd
  have heqF : ∀ p ∈ Icc 0 T ×ˢ (univ : Set (PeriodicTorus d)),
      iteratedFDeriv ℝ n (torusLift (φ p.1)) (torusCenteredRep p.2) =
        iteratedFDeriv ℝ n (Φ p.1) (localSection z₀ p.2) := by
    rintro ⟨t, z⟩ hp
    have hl : torusLift (φ t) = Φ t := by ext x; rw [torusLift_apply]; exact heq t hp.1 x
    rcases exists_latticePoint_eq' (localSection z₀ z) with ⟨m, hm⟩
    rw [torusQuot_localSection] at hm
    have hshift : (fun w ↦ Φ t (w + latticePoint m)) = Φ t := by ext w; exact hper t m w
    rw [hl, hm, ← iteratedFDeriv_comp_add_const_eq n (hsm t) (torusCenteredRep z)
      (latticePoint m), hshift]
  exact ((hcont n).continuousAt.comp hsec).continuousWithinAt.congr heqF (heqF (t₀, z₀) hp₀)

private lemma fderiv_uncurry_torusKernel_convolution_apply {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ)
    {Ψ : ℝ → EuclideanSpace ℝ (Fin d) → E} (hΨ : ContDiff ℝ 1 (uncurry Ψ))
    (q v : ℝ × EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        (torusKernel d k ⋆[lsmul ℝ ℝ, volume] Ψ p.1) p.2) q v =
      (torusKernel d k ⋆[lsmul ℝ ℝ, volume] fun y ↦ fderiv ℝ (uncurry Ψ) (q.1, y) v) q.2 := by
  let K : Set (EuclideanSpace ℝ (Fin d)) := tsupport (torusKernel d k)
  have hK : IsCompact K := (torusBump d k).hasCompactSupport_normed
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      (torusKernel d k ⋆[lsmul ℝ ℝ, volume] Ψ p.1) p.2) =
      fun p ↦ ∫ y in K, torusKernel d k y • Ψ p.1 (p.2 - y) := by
    ext p; exact convolution_eq_setIntegral_tsupport (lsmul ℝ ℝ) (torusKernel d k) (Ψ p.1) p.2
  have harg : ContDiff ℝ 1
      (fun r : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦ (r.1.1, r.1.2 - r.2)) :=
    (contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).sub contDiff_snd)
  have hint : ContDiffOn ℝ 1
      (uncurry fun (p : ℝ × EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) ↦
        torusKernel d k y • Ψ p.1 (p.2 - y)) (univ ×ˢ K) :=
    ((torusBump d k).contDiff_normed.comp contDiff_snd |>.smul (hΨ.comp harg)).contDiffOn
  have hfd := (hasFDerivAt_integral_of_contDiffOn (μ := volume) (x₀ := q) univ_mem hK
    (hK.measure_lt_top (μ := volume)).ne Subset.rfl hint).fderiv
  have hpt : ∀ y : EuclideanSpace ℝ (Fin d),
      fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ torusKernel d k y • Ψ p.1 (p.2 - y)) q =
        torusKernel d k y • fderiv ℝ (uncurry Ψ) (q.1, q.2 - y) := fun y ↦ by
    have hsub : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ (p.1, p.2 - y))
        (ContinuousLinearMap.id ℝ (ℝ × EuclideanSpace ℝ (Fin d))) q := by
      have hid : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ (p.1, p.2 - y)) =
          fun p ↦ p - (0, y) := by ext p <;> simp
      rw [hid]; exact (hasFDerivAt_id q).sub_const (0, y)
    have hcomp := (hΨ.differentiable one_ne_zero (q.1, q.2 - y)).hasFDerivAt.comp q hsub
    exact ((hcomp.const_smul (torusKernel d k y)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).fderiv
  have hint_clm : IntegrableOn
      (fun y ↦ fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        torusKernel d k y • Ψ p.1 (p.2 - y)) q) K volume := by
    simp_rw [hpt]; refine ContinuousOn.integrableOn_compact hK (Continuous.continuousOn ?_)
    exact (torusBump d k).continuous_normed.smul <| (hΨ.continuous_fderiv one_ne_zero).comp
      (continuous_const.prodMk (continuous_const.sub continuous_id))
  rw [heq, hfd, ContinuousLinearMap.integral_apply hint_clm v]; simp_rw [hpt, smul_apply]
  exact (convolution_eq_setIntegral_tsupport (lsmul ℝ ℝ) (torusKernel d k)
    (fun y ↦ fderiv ℝ (uncurry Ψ) (q.1, y) v) q.2).symm

private lemma spaceTimeDt_eq_fderiv_lift {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} (hT : 0 < T) {ψ : ℝ → PeriodicTorus d → E}
    {Ψ : ℝ → EuclideanSpace ℝ (Fin d) → E} (hΨ : ContDiff ℝ 1 (uncurry Ψ))
    (heq : ∀ t ∈ Icc 0 T, ∀ x, ψ t (torusQuot x) = Ψ t x) {t : ℝ} (ht : t ∈ Icc 0 T)
    (z : PeriodicTorus d) :
    spaceTimeDt T ψ t z = fderiv ℝ (uncurry Ψ) (t, torusCenteredRep z) (1, 0) := by
  set w := torusCenteredRep z
  have hd0 := ((hΨ.differentiable one_ne_zero (t, w)).hasFDerivAt.comp t
    ((hasFDerivAt_id t).prodMk (hasFDerivAt_const w t))).hasDerivAt
  have hdw := (hd0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).hasDerivWithinAt.congr
    (s := Icc 0 T) (fun s hs ↦ by simpa [w] using heq s hs w) (by simpa [w] using heq t ht w)
  rw [spaceTimeDt_def]; exact hdw.derivWithin (uniqueDiffOn_Icc hT t ht)

private lemma torusPartDeriv_eq_fderiv_lift {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} {ψ : ℝ → PeriodicTorus d → E}
    {Ψ : ℝ → EuclideanSpace ℝ (Fin d) → E} (hΨ : ContDiff ℝ 1 (uncurry Ψ))
    (heq : ∀ t ∈ Icc 0 T, ∀ x, ψ t (torusQuot x) = Ψ t x) {t : ℝ} (ht : t ∈ Icc 0 T)
    (j : Fin d) (z : PeriodicTorus d) :
    torusPartDeriv j (ψ t) z =
      fderiv ℝ (uncurry Ψ) (t, torusCenteredRep z) (0, EuclideanSpace.single j (1 : ℝ)) := by
  set w := torusCenteredRep z
  have hfun : torusLift (ψ t) = uncurry Ψ ∘ Prod.mk t := by
    ext u; rw [torusLift_apply]; exact heq t ht u
  have hfd := ((hΨ.differentiable one_ne_zero (t, w)).hasFDerivAt.comp w
    ((hasFDerivAt_const t w).prodMk (hasFDerivAt_id w))).fderiv
  rw [torusPartDeriv_def, hfun, hfd]; rfl

/-- Smooth spatial approximation of `IsC1SpaceTime` test functions: given $0 \le T$ and
$\varphi : \mathbb{R} \to \mathbb{T}^d \to E$ satisfying `IsC1SpaceTime T φ` into a Banach space
$E$, spatial mollification gives $\varphi_k : \mathbb{N} \to \mathbb{R} \to \mathbb{T}^d \to E$
satisfying `HasSmoothSpatialLift T (φ_k k)`, `IsC1SpaceTime T (φ_k k)`, and
`IsSmoothTorus (φ_k k t)` on $[0, T]$, with $\varphi_k$, $\partial_t \varphi_k$, and all
$\partial_{x_j} \varphi_k$ converging uniformly on $[0, T] \times \mathbb{T}^d$. -/
theorem exists_smoothSpace_approx_of_isC1SpaceTime {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T : ℝ} (hT : 0 ≤ T)
    {φ : ℝ → PeriodicTorus d → E} (hφ : IsC1SpaceTime T φ) :
    ∃ φ_seq : ℕ → ℝ → PeriodicTorus d → E,
      (∀ k, HasSmoothSpatialLift T (φ_seq k)) ∧ (∀ k, IsC1SpaceTime T (φ_seq k)) ∧
      (∀ k, ∀ t ∈ Icc 0 T, IsSmoothTorus (φ_seq k t)) ∧
      TendstoUniformlyOn (fun k p ↦ φ_seq k p.1 p.2) (uncurry φ) atTop (Icc 0 T ×ˢ univ) ∧
      TendstoUniformlyOn (fun k p ↦ spaceTimeDt T (φ_seq k) p.1 p.2)
        (uncurry (spaceTimeDt T φ)) atTop (Icc 0 T ×ˢ univ) ∧
      ∀ j : Fin d, TendstoUniformlyOn (fun k p ↦ torusPartDeriv j (φ_seq k p.1) p.2)
        (uncurry fun t ↦ torusPartDeriv j (φ t)) atTop (Icc 0 T ×ˢ univ) := by
  rw [isC1SpaceTime_iff] at hφ; rcases hφ with ⟨Ψ, hΨ, hpΨ, heΨ⟩
  let Φ_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → E :=
    fun k t x ↦ (torusKernel d k ⋆[lsmul ℝ ℝ, volume] Ψ t) x
  let φ_seq : ℕ → ℝ → PeriodicTorus d → E := fun k t z ↦ Φ_seq k t (torusCenteredRep z)
  have hΦ_per : ∀ k t (m : Fin d → ℤ) x, Φ_seq k t (x + latticePoint m) = Φ_seq k t x := by
    intro k t m x; simp only [Φ_seq, convolution_def, lsmul_apply]; congr 1; ext y
    have hshift : x + latticePoint m - y = (x - y) + latticePoint m := by abel
    rw [hshift, hpΨ t m (x - y)]
  have hΦ_quot : ∀ k t x, φ_seq k t (torusQuot x) = Φ_seq k t x := by
    intro k t x; rcases exists_latticePoint_eq' x with ⟨m, hm⟩
    dsimp only [φ_seq]; conv_rhs => rw [hm, hΦ_per k t m (torusCenteredRep (torusQuot x))]
  have hΦ_C1 : ∀ k, ContDiff ℝ 1 (uncurry (Φ_seq k)) := fun k ↦
    contDiff_uncurry_convolution_left (lsmul ℝ ℝ) (torusBump d k).hasCompactSupport_normed
      (torusBump d k).contDiff_normed hΨ
  have hlift : ∀ k, HasSmoothSpatialLift T (φ_seq k) := fun k ↦
    ⟨Φ_seq k, hΦ_C1 k,
      fun t ↦ (torusBump d k).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
        (torusBump d k).contDiff_normed
        (hΨ.continuous.comp (Continuous.prodMk_right t)).locallyIntegrable,
      fun n ↦ continuous_iteratedFDeriv_convolution_left hΨ.continuous n (lsmul ℝ ℝ)
        (torusBump d k).hasCompactSupport_normed (torusBump d k).contDiff_normed,
      hΦ_per k, fun t _ x ↦ hΦ_quot k t x⟩
  refine ⟨φ_seq, hlift, fun k ↦ (hlift k).isC1SpaceTime, fun k t ht ↦ (hlift k).isSmoothTorus ht,
    ?_, ?_, ?_⟩
  · refine (tendstoUniformlyOn_torusKernel_convolution (T := T) hΨ.continuous).congr_right ?_
    rintro ⟨t, z⟩ hp; simpa [uncurry] using (heΨ t hp.1 (torusCenteredRep z)).symm
  · rcases eq_or_lt_of_le hT with rfl | hTpos
    · have hzero : ∀ ψ : ℝ → PeriodicTorus d → E,
          ∀ p ∈ Icc (0 : ℝ) 0 ×ˢ (univ : Set (PeriodicTorus d)), spaceTimeDt 0 ψ p.1 p.2 = 0 := by
        rintro ψ ⟨t, z⟩ hp; rw [spaceTimeDt_def, (by simpa using hp.1 : t = 0), Icc_self]
        refine derivWithin_zero_of_not_accPt fun h ↦
          (accPt_iff_clusterPt.mp h).ne <| empty_mem_iff_bot.mp <| mem_inf_of_right ?_
        simpa using inter_mem_inf (mem_principal_self {(0 : ℝ)}ᶜ) (mem_principal_self {(0 : ℝ)})
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε; refine Eventually.of_forall fun k p hp ↦ ?_
      simp [uncurry, hzero (φ_seq k) p hp, hzero φ p hp, hε]
    · let H_dt : ℝ → EuclideanSpace ℝ (Fin d) → E := fun t y ↦ fderiv ℝ (uncurry Ψ) (t, y) (1, 0)
      have hH_dt : Continuous (uncurry H_dt) :=
        (ContinuousLinearMap.apply ℝ E (1, 0)).continuous.comp (hΨ.continuous_fderiv one_ne_zero)
      refine ((tendstoUniformlyOn_torusKernel_convolution (T := T) hH_dt).congr
        (Eventually.of_forall fun k ⟨t, z⟩ hp ↦ ?_)).congr_right ?_
      · dsimp only; rw [spaceTimeDt_eq_fderiv_lift hTpos (hΦ_C1 k) (fun s _ x ↦ hΦ_quot k s x) hp.1]
        exact (fderiv_uncurry_torusKernel_convolution_apply k hΨ
          (t, torusCenteredRep z) (1, 0)).symm
      · rintro ⟨t, z⟩ hp; exact (spaceTimeDt_eq_fderiv_lift hTpos hΨ heΨ hp.1 z).symm
  · intro j; set v : ℝ × EuclideanSpace ℝ (Fin d) := (0, EuclideanSpace.single j (1 : ℝ))
    let H_dx : ℝ → EuclideanSpace ℝ (Fin d) → E := fun t y ↦ fderiv ℝ (uncurry Ψ) (t, y) v
    have hH_dx : Continuous (uncurry H_dx) :=
      (ContinuousLinearMap.apply ℝ E v).continuous.comp (hΨ.continuous_fderiv one_ne_zero)
    refine ((tendstoUniformlyOn_torusKernel_convolution (T := T) hH_dx).congr
      (Eventually.of_forall fun k ⟨t, z⟩ hp ↦ ?_)).congr_right ?_
    · dsimp only; rw [torusPartDeriv_eq_fderiv_lift (hΦ_C1 k) (fun s _ x ↦ hΦ_quot k s x) hp.1 j z]
      exact (fderiv_uncurry_torusKernel_convolution_apply k hΨ (t, torusCenteredRep z) v).symm
    · rintro ⟨t, z⟩ hp; exact (torusPartDeriv_eq_fderiv_lift hΨ heΨ hp.1 j z).symm

/-! ### 2. Uniform-in-time `C_weak([0, T]; C(𝕋^d)*)` Arzelà–Ascoli extraction -/

private lemma integrable_inner_continuous_torus {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {u : PeriodicTorus d → H} (hu : Integrable u volume)
    (ψ : C(PeriodicTorus d, H)) : Integrable (fun x ↦ ⟪u x, ψ x⟫) volume := by
  refine (hu.norm.mul_const ‖ψ‖).mono' (continuous_inner.comp_aestronglyMeasurable
    (hu.aestronglyMeasurable.prodMk ψ.continuous.aestronglyMeasurable))
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm (u x) (ψ x)).trans
    (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm ψ x) (norm_nonneg _))

private lemma abs_integral_inner_le_mul_norm {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {u : PeriodicTorus d → H} {M : ℝ} (huM : ∫ x, ‖u x‖ ≤ M)
    (hu : Integrable u volume) (ψ : C(PeriodicTorus d, H)) : |∫ x, ⟪u x, ψ x⟫| ≤ M * ‖ψ‖ := by
  calc |∫ x, ⟪u x, ψ x⟫|
      ≤ ∫ x, ‖⟪u x, ψ x⟫‖ := by rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖u x‖ * ‖ψ‖ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hu.norm.mul_const ‖ψ‖) (Eventually.of_forall fun x ↦ ?_)
        dsimp only; rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm (u x) (ψ x)).trans
          (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm ψ x) (norm_nonneg _))
    _ = (∫ x, ‖u x‖) * ‖ψ‖ := integral_mul_const ‖ψ‖ _
    _ ≤ M * ‖ψ‖ := mul_le_mul_of_nonneg_right huM (norm_nonneg ψ)

private lemma abs_integral_inner_sub_le {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {u : PeriodicTorus d → H} {M : ℝ} (huM : ∫ x, ‖u x‖ ≤ M)
    (hu : Integrable u volume) (ψ₁ ψ₂ : C(PeriodicTorus d, H)) :
    |(∫ x, ⟪u x, ψ₁ x⟫) - (∫ x, ⟪u x, ψ₂ x⟫)| ≤ M * ‖ψ₁ - ψ₂‖ := by
  have hsub : (∫ x, ⟪u x, ψ₁ x⟫) - (∫ x, ⟪u x, ψ₂ x⟫) = ∫ x, ⟪u x, (ψ₁ - ψ₂) x⟫ := by
    rw [← integral_sub (integrable_inner_continuous_torus hu ψ₁)
      (integrable_inner_continuous_torus hu ψ₂)]
    congr 1; ext x; rw [ContinuousMap.sub_apply, inner_sub_right]
  rw [hsub]; exact abs_integral_inner_le_mul_norm huM hu (ψ₁ - ψ₂)

private lemma mul_lt_of_le_div_add_one {M x c : ℝ} (hM : 0 ≤ M) (hc : 0 < c)
    (hx : x ≤ c / (M + 1)) : M * x < c := by
  have h1 : M * x ≤ M * (c / (M + 1)) := mul_le_mul_of_nonneg_left hx hM
  have h2 : M * (c / (M + 1)) < (M + 1) * (c / (M + 1)) :=
    mul_lt_mul_of_pos_right (lt_add_one M) (div_pos hc (by positivity))
  linarith [mul_div_cancel₀ c (by positivity : M + 1 ≠ 0)]

private lemma asymp_equicontinuous_torus_inner {d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {T M : ℝ} (hM0 : 0 ≤ M)
    {g : ℕ → ℝ → PeriodicTorus d → H}
    (hbdd : ∀ n, ∀ t ∈ Icc 0 T, Integrable (g n t) volume ∧ ∫ x, ‖g n t x‖ ≤ M)
    (hequi : ∀ ψ : PeriodicTorus d → H, IsSmoothTorus ψ →
      ∃ L ≥ 0, ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
        ∀ n, ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
          |(∫ x, ⟪g n t₁ x, ψ x⟫) - (∫ x, ⟪g n t₂ x, ψ x⟫)| ≤
            L * (|t₁ - t₂| + Real.sqrt |t₁ - t₂|) + e n)
    (ψ : C(PeriodicTorus d, H)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
      |t₁ - t₂| < δ → |(∫ x, ⟪g n t₁ x, ψ x⟫) - (∫ x, ⟪g n t₂ x, ψ x⟫)| < ε := by
  have hη : 0 < (ε / 4) / (M + 1) := div_pos (by positivity) (by positivity)
  obtain ⟨k, hk⟩ := (Metric.tendstoUniformly_iff.mp (tendstoUniformly_torusMollify ψ.continuous)
    ((ε / 4) / (M + 1)) hη).exists
  let ψs : C(PeriodicTorus d, H) :=
    ⟨torusMollify k ψ, (isSmoothTorus_torusMollify k ψ.continuous).isC2Torus.isC1Torus.continuous⟩
  have hnorm_diff : ‖ψ - ψs‖ ≤ (ε / 4) / (M + 1) := by
    rw [ContinuousMap.norm_le _ hη.le]
    intro x; rw [ContinuousMap.sub_apply, ← dist_eq_norm]; exact (hk x).le
  have hMdiff : M * ‖ψ - ψs‖ < ε / 4 := mul_lt_of_le_div_add_one hM0 (by positivity) hnorm_diff
  obtain ⟨L, _, e, he0, heq_s⟩ := hequi ψs (isSmoothTorus_torusMollify k ψ.continuous)
  have hmod : Continuous (fun u : ℝ ↦ L * (|u| + Real.sqrt |u|)) := by fun_prop
  have hmod0 : Tendsto (fun u : ℝ ↦ L * (|u| + Real.sqrt |u|)) (𝓝 0) (𝓝 0) := by
    simpa using hmod.tendsto 0
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhds_nhds.mp hmod0 (ε / 4) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp he0 (ε / 4) (by positivity)
  refine ⟨δ, hδ, N, fun n hn t₁ ht₁ t₂ ht₂ hdt ↦ ?_⟩
  have hm1 : L * (|t₁ - t₂| + Real.sqrt |t₁ - t₂|) < ε / 4 := by
    have hd0 := hδ_lt (by simpa [Real.dist_eq] using hdt)
    rw [Real.dist_eq, sub_zero] at hd0; exact (le_abs_self _).trans_lt hd0
  have hm2 : e n < ε / 4 := by
    have heN := hN n hn; rw [Real.dist_eq, sub_zero] at heN; exact (le_abs_self _).trans_lt heN
  have hs1 := (abs_integral_inner_sub_le (hbdd n t₁ ht₁).2 (hbdd n t₁ ht₁).1 ψ ψs).trans_lt hMdiff
  have hs2 := (abs_integral_inner_sub_le (hbdd n t₂ ht₂).2 (hbdd n t₂ ht₂).1 ψ ψs).trans_lt hMdiff
  linarith [heq_s n t₁ ht₁ t₂ ht₂,
    abs_sub_le (∫ x, ⟪g n t₁ x, ψ x⟫) (∫ x, ⟪g n t₁ x, ψs x⟫) (∫ x, ⟪g n t₂ x, ψ x⟫),
    abs_sub_le (∫ x, ⟪g n t₁ x, ψs x⟫) (∫ x, ⟪g n t₂ x, ψs x⟫) (∫ x, ⟪g n t₂ x, ψ x⟫),
    abs_sub_comm (∫ x, ⟪g n t₂ x, ψ x⟫) (∫ x, ⟪g n t₂ x, ψs x⟫)]

/-- Uniform-in-time $C_{\mathrm{weak}}([0, T]; C(\mathbb{T}^d; H)^*)$ Arzelà–Ascoli extraction for
finite-dimensional real inner product spaces $H$: from a uniform $L^\infty_t L^1_x$ bound,
asymptotic equicontinuity against smooth spatial test fields, and space-time weak identification on
$(0, T) \times \mathbb{T}^d$, there exists a strictly increasing subsequence $\varphi$ along which
$t \mapsto \int_{\mathbb{T}^d} \langle g_{\varphi(k)}(t, x), \psi(x) \rangle\,dx$ converges
uniformly on $[0, T]$ for **every** $\psi \in C(\mathbb{T}^d, H)$ to a continuous $G_\psi$
coinciding a.e. on $(0, T)$ with $t \mapsto \int_{\mathbb{T}^d} \langle g_{\mathrm{lim}}(t, x),
\psi(x) \rangle\,dx$. -/
theorem exists_subseq_tendsto_uniformOn_torus_inner {d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {T : ℝ} (hT : 0 ≤ T)
    {g : ℕ → ℝ → PeriodicTorus d → H} {g_lim : ℝ → PeriodicTorus d → H}
    (hmeas : ∀ n, AEStronglyMeasurable (uncurry (g n)) (volume.restrict (Ioo 0 T ×ˢ univ)))
    (hbdd : ∃ M ≥ 0, ∀ n, ∀ t ∈ Icc 0 T, Integrable (g n t) volume ∧ ∫ x, ‖g n t x‖ ≤ M)
    (hlim_int : IntegrableOn (uncurry g_lim) (Ioo 0 T ×ˢ univ) volume)
    (hequi : ∀ ψ : PeriodicTorus d → H, IsSmoothTorus ψ →
      ∃ L ≥ 0, ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
        ∀ n, ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
          |(∫ x, ⟪g n t₁ x, ψ x⟫) - (∫ x, ⟪g n t₂ x, ψ x⟫)| ≤
            L * (|t₁ - t₂| + Real.sqrt |t₁ - t₂|) + e n)
    (hweak : ∀ η : ℝ → ℝ, Continuous η → HasCompactSupport η → ∀ ψ : C(PeriodicTorus d, H),
      Tendsto (fun n ↦ ∫ t in Ioo 0 T, η t * ∫ x, ⟪g n t x, ψ x⟫) atTop
        (𝓝 (∫ t in Ioo 0 T, η t * ∫ x, ⟪g_lim t x, ψ x⟫))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ψ : C(PeriodicTorus d, H),
      ∃ G_ψ : ℝ → ℝ, ContinuousOn G_ψ (Icc 0 T) ∧
        TendstoUniformlyOn (fun k t ↦ ∫ x, ⟪g (φ k) t x, ψ x⟫) G_ψ atTop (Icc 0 T) ∧
        ∀ᵐ t ∂volume.restrict (Ioo 0 T), G_ψ t = ∫ x, ⟪g_lim t x, ψ x⟫ := by
  obtain ⟨M, hM0, hM⟩ := hbdd
  have hne_Icc : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT⟩⟩
  let ψ_seq : ℕ → C(PeriodicTorus d, H) := TopologicalSpace.denseSeq C(PeriodicTorus d, H)
  have hψ_dense : DenseRange ψ_seq := TopologicalSpace.denseRange_denseSeq C(PeriodicTorus d, H)
  let t_seq : ℕ → Icc (0 : ℝ) T := TopologicalSpace.denseSeq (Icc (0 : ℝ) T)
  have ht_dense : DenseRange t_seq := TopologicalSpace.denseRange_denseSeq (Icc (0 : ℝ) T)
  let F : C(PeriodicTorus d, H) → ℕ → ℝ → ℝ := fun ψ n t ↦ ∫ x, ⟪g n t x, ψ x⟫
  let a : ℕ → ℕ → ℝ := fun n q ↦ F (ψ_seq q.unpair.1) n (t_seq q.unpair.2).1
  let B : ℕ → ℝ := fun q ↦ M * ‖ψ_seq q.unpair.1‖
  have ha_mem : ∀ n, a n ∈ univ.pi fun q : ℕ ↦ Icc (-B q) (B q) := fun n q _ ↦
    abs_le.mp (abs_integral_inner_le_mul_norm (hM n _ (t_seq q.unpair.2).2).2
      (hM n _ (t_seq q.unpair.2).2).1 (ψ_seq q.unpair.1))
  obtain ⟨L_pt, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_univ_pi fun q : ℕ ↦ isCompact_Icc (a := -B q) (b := B q)).tendsto_subseq ha_mem
  have hpt_conv : ∀ m r : ℕ, CauchySeq (fun k ↦ F (ψ_seq m) (φ k) (t_seq r).1) := fun m r ↦ by
    have hq := tendsto_pi_nhds.mp hφ_lim (Nat.pair m r)
    simp only [Function.comp_def, a, Nat.unpair_pair] at hq; exact hq.cauchySeq
  refine ⟨φ, hφ_mono, fun ψ ↦ ?_⟩
  have hcauchy : UniformCauchySeqOn (fun k t ↦ F ψ (φ k) t) atTop (Icc 0 T) := by
    rw [Metric.uniformCauchySeqOn_iff]; intro ε hε
    have hε6 : 0 < (ε / 6) / (M + 1) := div_pos (by positivity) (by positivity)
    obtain ⟨m, hm⟩ := Metric.denseRange_iff.mp hψ_dense ψ ((ε / 6) / (M + 1)) hε6
    rw [dist_eq_norm] at hm
    have hM_psi := mul_lt_of_le_div_add_one hM0 (by positivity : 0 < ε / 6) hm.le
    obtain ⟨δ, hδ, N₁, hN₁⟩ :=
      asymp_equicontinuous_torus_inner hM0 hM hequi (ψ_seq m) (by positivity : 0 < ε / 6)
    have hcov : Icc (0 : ℝ) T ⊆ ⋃ r : ℕ, ball (t_seq r).1 δ := fun t ht ↦ by
      obtain ⟨r, hr⟩ := Metric.denseRange_iff.mp ht_dense ⟨t, ht⟩ δ hδ
      exact mem_iUnion.mpr ⟨r, by simpa [Subtype.dist_eq, dist_comm] using hr⟩
    obtain ⟨S, hS_cov⟩ := isCompact_Icc.elim_finite_subcover (fun r : ℕ ↦ ball (t_seq r).1 δ)
      (fun _ ↦ isOpen_ball) hcov
    have hS_cauchy : ∀ r : ℕ, ∃ K : ℕ, ∀ k₁ ≥ K, ∀ k₂ ≥ K,
        |F (ψ_seq m) (φ k₁) (t_seq r).1 - F (ψ_seq m) (φ k₂) (t_seq r).1| < ε / 6 := fun r ↦ by
      obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp (hpt_conv m r) (ε / 6) (by positivity)
      exact ⟨K, fun k₁ hk₁ k₂ hk₂ ↦ by simpa [Real.dist_eq] using hK k₁ hk₁ k₂ hk₂⟩
    choose Kr hKr using hS_cauchy
    refine ⟨max N₁ (S.sup Kr), fun k₁ hk₁ k₂ hk₂ t ht ↦ ?_⟩
    have hts := hS_cov ht; rw [mem_iUnion₂] at hts; rcases hts with ⟨r, hrS, htr⟩
    have hK_le : Kr r ≤ max N₁ (S.sup Kr) := (Finset.le_sup hrS).trans (le_max_right _ _)
    have hφ1 : N₁ ≤ φ k₁ := (le_max_left _ _).trans (hk₁.trans (hφ_mono.id_le k₁))
    have hφ2 : N₁ ≤ φ k₂ := (le_max_left _ _).trans (hk₂.trans (hφ_mono.id_le k₂))
    have hd_tr : |t - (t_seq r).1| < δ := by simpa [Real.dist_eq] using htr
    have hd_rt : |(t_seq r).1 - t| < δ := by rwa [abs_sub_comm]
    have hd1 := (abs_integral_inner_sub_le (hM (φ k₁) t ht).2 (hM (φ k₁) t ht).1
      ψ (ψ_seq m)).trans_lt hM_psi
    have hd2 := (abs_integral_inner_sub_le (hM (φ k₂) t ht).2 (hM (φ k₂) t ht).1
      ψ (ψ_seq m)).trans_lt hM_psi
    rw [Real.dist_eq]; linarith [hd1, hd2, hN₁ (φ k₁) hφ1 t ht (t_seq r).1 (t_seq r).2 hd_tr,
      hKr r k₁ (hK_le.trans hk₁) k₂ (hK_le.trans hk₂),
      hN₁ (φ k₂) hφ2 (t_seq r).1 (t_seq r).2 t ht hd_rt,
      abs_sub_le (F ψ (φ k₁) t) (F (ψ_seq m) (φ k₁) t) (F ψ (φ k₂) t),
      abs_sub_le (F (ψ_seq m) (φ k₁) t) (F (ψ_seq m) (φ k₁) (t_seq r).1) (F ψ (φ k₂) t),
      abs_sub_le (F (ψ_seq m) (φ k₁) (t_seq r).1) (F (ψ_seq m) (φ k₂) (t_seq r).1)
        (F ψ (φ k₂) t),
      abs_sub_le (F (ψ_seq m) (φ k₂) (t_seq r).1) (F (ψ_seq m) (φ k₂) t) (F ψ (φ k₂) t),
      abs_sub_comm (F ψ (φ k₂) t) (F (ψ_seq m) (φ k₂) t)]
  let G_ψ : ℝ → ℝ := fun t ↦ limUnder atTop (fun k ↦ F ψ (φ k) t)
  have hpt : ∀ t ∈ Icc 0 T, Tendsto (fun k ↦ F ψ (φ k) t) atTop (𝓝 (G_ψ t)) :=
    fun t ht ↦ (hcauchy.cauchySeq ht).tendsto_limUnder
  have hunif : TendstoUniformlyOn (fun k t ↦ F ψ (φ k) t) G_ψ atTop (Icc 0 T) :=
    hcauchy.tendstoUniformlyOn_of_tendsto hpt
  have hcont : ContinuousOn G_ψ (Icc 0 T) := by
    rw [Metric.continuousOn_iff]; intro t₀ ht₀ ε hε
    obtain ⟨δ, hδ, N, hN⟩ :=
      asymp_equicontinuous_torus_inner hM0 hM hequi ψ (by positivity : 0 < ε / 3)
    have hunif3 := (Metric.tendstoUniformlyOn_iff.mp hunif) (ε / 3) (by positivity)
    obtain ⟨k, hk⟩ := (hunif3.and (hφ_mono.tendsto_atTop.eventually_ge_atTop N)).exists
    refine ⟨δ, hδ, fun t ht hdt ↦ ?_⟩
    have h1 : |G_ψ t - F ψ (φ k) t| < ε / 3 := by simpa [Real.dist_eq] using hk.1 t ht
    have h2 : |F ψ (φ k) t - F ψ (φ k) t₀| < ε / 3 :=
      hN (φ k) hk.2 t ht t₀ ht₀ (by simpa [Real.dist_eq] using hdt)
    have h3 : |F ψ (φ k) t₀ - G_ψ t₀| < ε / 3 := by
      simpa [Real.dist_eq, abs_sub_comm] using hk.1 t₀ ht₀
    rw [Real.dist_eq]; linarith [abs_sub_le (G_ψ t) (F ψ (φ k) t) (G_ψ t₀),
      abs_sub_le (F ψ (φ k) t) (F ψ (φ k) t₀) (G_ψ t₀)]
  refine ⟨G_ψ, hcont, hunif, ?_⟩
  have hprod_eq : (volume : Measure (ℝ × PeriodicTorus d)).restrict (Ioo 0 T ×ˢ univ) =
      (volume.restrict (Ioo 0 T)).prod volume := by
    change (volume.prod volume).restrict (Ioo 0 T ×ˢ univ) = _
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hG_int : Integrable G_ψ (volume.restrict (Ioo 0 T)) :=
    (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  let H_ψ : ℝ → ℝ := fun t ↦ ∫ x, ⟪g_lim t x, ψ x⟫
  have hH_int : Integrable H_ψ (volume.restrict (Ioo 0 T)) := by
    have h1 : Integrable (uncurry g_lim) ((volume.restrict (Ioo 0 T)).prod volume) := by
      rwa [IntegrableOn, hprod_eq] at hlim_int
    refine (Integrable.mono' (h1.norm.mul_const ‖ψ‖)
      ((continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable
        (h1.aestronglyMeasurable.prodMk (ψ.continuous.comp continuous_snd).aestronglyMeasurable))
      (Eventually.of_forall fun p ↦ ?_)).integral_prod_left
    rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm ψ p.2) (norm_nonneg _))
  refine ae_eq_of_integral_contDiff_smul_eq hG_int.locallyIntegrable hH_int.locallyIntegrable
    fun η hη_diff hη_supp ↦ ?_
  obtain ⟨Cη, hCη⟩ := hη_supp.exists_bound_of_continuous hη_diff.continuous
  have hCη0 : 0 ≤ Cη := (norm_nonneg (η 0)).trans (hCη 0)
  have hlim1 : Tendsto (fun k ↦ ∫ t in Ioo 0 T, η t * F ψ (φ k) t) atTop
      (𝓝 (∫ t in Ioo 0 T, η t * G_ψ t)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Cη * (M * ‖ψ‖))
      (fun k ↦ ?_) (integrableOn_const (by simp : volume (Ioo 0 T) < ⊤).ne) (fun k ↦ ?_) ?_
    · have hm_k : AEStronglyMeasurable (uncurry (g (φ k)))
          ((volume.restrict (Ioo 0 T)).prod volume) := by simpa [hprod_eq] using hmeas (φ k)
      have hm_in := (continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable
        (hm_k.prodMk (ψ.continuous.comp continuous_snd).aestronglyMeasurable)
      exact hη_diff.continuous.aestronglyMeasurable.mul hm_in.integral_prod_right'
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using hCη t)
        (abs_integral_inner_le_mul_norm (hM (φ k) t (Ioo_subset_Icc_self ht)).2
          (hM (φ k) t (Ioo_subset_Icc_self ht)).1 ψ) (abs_nonneg _) hCη0
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact tendsto_const_nhds.mul (hpt t (Ioo_subset_Icc_self ht))
  have hlim2 := (hweak η hη_diff.continuous hη_supp ψ).comp hφ_mono.tendsto_atTop
  simpa [smul_eq_mul] using tendsto_nhds_unique hlim1 hlim2

/-- Scalar $C_{\mathrm{weak}}([0, T]; C(\mathbb{T}^d)^*)$ Arzelà–Ascoli extraction: under a uniform
$L^\infty_t L^1_x$ bound, asymptotic equicontinuity against smooth scalar test functions, and
space-time weak identification on $(0, T) \times \mathbb{T}^d$, there exists a strictly increasing
subsequence $\varphi$ along which $t \mapsto \int_{\mathbb{T}^d} g_{\varphi(k)}(t, x)\,\psi(x)\,dx$
converges uniformly on $[0, T]$ for **every** $\psi \in C(\mathbb{T}^d, \mathbb{R})$ to a
continuous $G_\psi$ coinciding a.e. on $(0, T)$ with
$t \mapsto \int_{\mathbb{T}^d} g_{\mathrm{lim}}(t, x)\,\psi(x)\,dx$. -/
theorem exists_subseq_tendsto_uniformOn_torus_integral {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {g : ℕ → ℝ → PeriodicTorus d → ℝ} {g_lim : ℝ → PeriodicTorus d → ℝ}
    (hmeas : ∀ n, AEStronglyMeasurable (uncurry (g n)) (volume.restrict (Ioo 0 T ×ˢ univ)))
    (hbdd : ∃ M ≥ 0, ∀ n, ∀ t ∈ Icc 0 T, Integrable (g n t) volume ∧ ∫ x, ‖g n t x‖ ≤ M)
    (hlim_int : IntegrableOn (uncurry g_lim) (Ioo 0 T ×ˢ univ) volume)
    (hequi : ∀ ψ : PeriodicTorus d → ℝ, IsSmoothTorus ψ →
      ∃ L ≥ 0, ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
        ∀ n, ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
          |(∫ x, g n t₁ x * ψ x) - (∫ x, g n t₂ x * ψ x)| ≤
            L * (|t₁ - t₂| + Real.sqrt |t₁ - t₂|) + e n)
    (hweak : ∀ η : ℝ → ℝ, Continuous η → HasCompactSupport η → ∀ ψ : C(PeriodicTorus d, ℝ),
      Tendsto (fun n ↦ ∫ t in Ioo 0 T, η t * ∫ x, g n t x * ψ x) atTop
        (𝓝 (∫ t in Ioo 0 T, η t * ∫ x, g_lim t x * ψ x))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ψ : C(PeriodicTorus d, ℝ),
      ∃ G_ψ : ℝ → ℝ, ContinuousOn G_ψ (Icc 0 T) ∧
        TendstoUniformlyOn (fun k t ↦ ∫ x, g (φ k) t x * ψ x) G_ψ atTop (Icc 0 T) ∧
        ∀ᵐ t ∂volume.restrict (Ioo 0 T), G_ψ t = ∫ x, g_lim t x * ψ x := by
  have hmul : ∀ a b : ℝ, (⟪a, b⟫ : ℝ) = a * b := fun a b ↦ by simp [mul_comm]
  simpa only [hmul] using exists_subseq_tendsto_uniformOn_torus_inner (H := ℝ) hT hmeas hbdd
    hlim_int (fun ψ hψ ↦ by simpa only [hmul] using hequi ψ hψ)
    (fun η hηc hηs ψ ↦ by simpa only [hmul] using hweak η hηc hηs ψ)

/-! ### 3. Nonnegative separable continuous lower approximation on `𝕋^d × 𝕋^d` -/

/-- Every nonnegative continuous kernel $K : \mathbb{T}^d \times \mathbb{T}^d \to \mathbb{R}$ can
be approximated from below within $\varepsilon > 0$ by a finite sum
$\sum_{i=1}^N \varphi_1(i, x)\,\varphi_2(i, y)$ of products of nonnegative continuous functions on
$\mathbb{T}^d$. -/
theorem exists_finset_nonneg_prod_approx_le {d : ℕ}
    {K : PeriodicTorus d × PeriodicTorus d → ℝ} (hK_cont : Continuous K)
    (hK_nonneg : ∀ p, 0 ≤ K p) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (φ₁ φ₂ : Fin N → C(PeriodicTorus d, ℝ)),
      (∀ i x, 0 ≤ φ₁ i x ∧ 0 ≤ φ₂ i x) ∧
      (∀ x y, ∑ i : Fin N, φ₁ i x * φ₂ i y ≤ K (x, y)) ∧
      ∀ x y, K (x, y) - ε ≤ ∑ i : Fin N, φ₁ i x * φ₂ i y := by
  classical
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hK_cont) (ε / 2) (half_pos hε)
  obtain ⟨S, hS_cov⟩ := isCompact_univ.elim_finite_subcover (fun z : PeriodicTorus d ↦ ball z δ)
    (fun _ ↦ isOpen_ball) (fun x _ ↦ mem_iUnion.mpr ⟨x, mem_ball_self hδ⟩)
  let eS : Fin S.card ≃ S := S.equivFin.symm
  let z : Fin S.card → PeriodicTorus d := fun i ↦ (eS i).1
  have hfin_cov : (univ : Set (PeriodicTorus d)) ⊆ ⋃ i : Fin S.card, ball (z i) δ := fun x hx ↦ by
    have hmem := hS_cov hx; rw [mem_iUnion₂] at hmem; rcases hmem with ⟨w, hwS, hxw⟩
    exact mem_iUnion.mpr ⟨eS.symm ⟨w, hwS⟩, by simpa [z] using hxw⟩
  obtain ⟨ψ, hsupp, hsum_one, hIcc, _⟩ := exists_continuous_sum_one_of_isOpen_isCompact
    (fun _ : Fin S.card ↦ isOpen_ball) isCompact_univ hfin_cov
  have hsum : ∀ x : PeriodicTorus d, ∑ i : Fin S.card, ψ i x = 1 := fun x ↦ by
    simpa using hsum_one (mem_univ x)
  let c : Fin S.card → Fin S.card → ℝ := fun i j ↦ max (K (z i, z j) - ε / 2) 0
  have hterm : ∀ (i j : Fin S.card) (x y : PeriodicTorus d),
      (K (x, y) - ε) * (ψ i x * ψ j y) ≤ c i j * (ψ i x * ψ j y) ∧
        c i j * (ψ i x * ψ j y) ≤ K (x, y) * (ψ i x * ψ j y) := fun i j x y ↦ by
    have hψ_nn : 0 ≤ ψ i x * ψ j y := mul_nonneg (hIcc i x).1 (hIcc j y).1
    by_cases h0 : ψ i x = 0 ∨ ψ j y = 0
    · rcases h0 with h0 | h0 <;> simp [h0]
    · push Not at h0
      have hpq : dist (x, y) (z i, z j) < δ := by
        rw [Prod.dist_eq]
        exact max_lt (hsupp i (subset_tsupport (ψ i) h0.1)) (hsupp j (subset_tsupport (ψ j) h0.2))
      have hK_diff : |K (x, y) - K (z i, z j)| < ε / 2 := by simpa [Real.dist_eq] using hdist hpq
      have hlo : K (x, y) - ε ≤ c i j :=
        (by linarith [(abs_lt.mp hK_diff).2] : K (x, y) - ε ≤ K (z i, z j) - ε / 2).trans
          (le_max_left _ _)
      have hhi : c i j ≤ K (x, y) :=
        max_le (by linarith [(abs_lt.mp hK_diff).1]) (hK_nonneg (x, y))
      exact ⟨mul_le_mul_of_nonneg_right hlo hψ_nn, mul_le_mul_of_nonneg_right hhi hψ_nn⟩
  let eqv : Fin (S.card * S.card) ≃ Fin S.card × Fin S.card := finProdFinEquiv.symm
  let φ₁ : Fin (S.card * S.card) → C(PeriodicTorus d, ℝ) :=
    fun q ↦ c (eqv q).1 (eqv q).2 • ψ (eqv q).1
  let φ₂ : Fin (S.card * S.card) → C(PeriodicTorus d, ℝ) := fun q ↦ ψ (eqv q).2
  have hsum_prod : ∀ x y : PeriodicTorus d,
      ∑ i : Fin S.card, ∑ j : Fin S.card, ψ i x * ψ j y = 1 := fun x y ↦ by
    simp_rw [← Finset.mul_sum, hsum y, mul_one, hsum x]
  have hreindex : ∀ x y : PeriodicTorus d,
      ∑ q : Fin (S.card * S.card), φ₁ q x * φ₂ q y =
        ∑ i : Fin S.card, ∑ j : Fin S.card, c i j * (ψ i x * ψ j y) := fun x y ↦ by
    rw [Equiv.sum_comp eqv (fun p : Fin S.card × Fin S.card ↦
      (c p.1 p.2 • ψ p.1) x * ψ p.2 y), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; simp [mul_assoc]
  refine ⟨S.card * S.card, φ₁, φ₂, fun q x ↦
    ⟨mul_nonneg (le_max_right _ _) (hIcc _ x).1, (hIcc _ x).1⟩, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · rw [hreindex x y]
    calc ∑ i : Fin S.card, ∑ j : Fin S.card, c i j * (ψ i x * ψ j y)
        ≤ ∑ i : Fin S.card, ∑ j : Fin S.card, K (x, y) * (ψ i x * ψ j y) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ (hterm i j x y).2
      _ = K (x, y) * ∑ i : Fin S.card, ∑ j : Fin S.card, ψ i x * ψ j y := by
          simp_rw [← Finset.mul_sum]
      _ = K (x, y) := by rw [hsum_prod x y, mul_one]
  · rw [hreindex x y]
    calc K (x, y) - ε
        = (K (x, y) - ε) * ∑ i : Fin S.card, ∑ j : Fin S.card, ψ i x * ψ j y := by
          rw [hsum_prod x y, mul_one]
      _ = ∑ i : Fin S.card, ∑ j : Fin S.card, (K (x, y) - ε) * (ψ i x * ψ j y) := by
          simp_rw [Finset.mul_sum]
      _ ≤ ∑ i : Fin S.card, ∑ j : Fin S.card, c i j * (ψ i x * ψ j y) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ (hterm i j x y).1

end Papers.arxiv_2412_09590
