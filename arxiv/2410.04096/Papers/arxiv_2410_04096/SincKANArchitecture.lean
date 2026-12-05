module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tianchi Yu, Jingwei Qiu, Jiang Yang, Ivan Oseledets, "Sinc Kolmogorov-Arnold network and its
application for solving PDEs with singularities", arXiv:2410.04096 (v1),
https://arxiv.org/abs/2410.04096, DOI: https://doi.org/10.1016/j.neunet.2026.109033. Original
paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2410_04096/README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.BSpline
public import PaperLib.NumericalAnalysis.Approximation.SincInterpolation.Convergence
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# SincKAN Architecture, Multi-Step Mixture, and Normalization (`arXiv:2410.04096v1`, §2.3)

This module formalizes the Kolmogorov–Arnold network abstractions, B-spline KAN edges, and the
SincKAN architecture in Section 2.3 and Appendix F.3 of Tianchi Yu, Jingwei Qiu, Jiang Yang, and
Ivan Oseledets, *Sinc Kolmogorov-Arnold network and its application for solving PDEs with
singularities* (`arXiv:2410.04096v1`):

1. **General KAN and B-spline KAN (`\label{eq: def phi}`, Appendix F.3)**: `KANLayer`, `KANChain`,
   `KANNetwork`, `silu`, and `BSplineKANEdge` (built on `BSpline.basis`) with `ContDiff ℝ k`
   regularity and `@[simp]`/`@[ext]` APIs.
2. **Single- and multi-step Sinc activations**: `singleSincActivation`,
   exact nodal interpolation `singleSincActivation_grid`, and multi-step mixture
   `multiSincActivation`, together with `ContDiff ℝ k` smoothness.
3. **Affine normalization and normalized coordinate transformation (Section 2.3)**:
   `affineNormalize`, `affineDenormalize`, `normalizedTransform`, `normalizedTransformInv`,
   mapping an ordered grid `[ξ₁, ξ_N]` into `[-1, 1]`
   (`normalizedTransformInv_maps_ordered_grid`), and preserving Stenger convergence
   (`transformed_convergence_normalized` with $d^\star = d' / \sigma$,
   $\beta^\star = \beta' \sigma$, $\alpha^\star = \alpha' \exp(\beta' |\mu|)$).
4. **Full SincKAN activation and network realization**:
   `sincKANActivation`, the `tanh` coordinate map `tanhCoordMap` / `tanhCoordInv`, structured
   `SincKANEdge`, `SincKANLayer`, `SincKANChain`, `SincKANNetwork`, the linear-skip endpoint
   subtraction theorem `sincKANActivation_stenger_approximation`, and the concrete non-degenerate
   `[2, 8, 1]` network witness `sampleSincKANNetwork`.

## Main declarations

* `Papers.arxiv_2410_04096.KANLayer`, `KANChain`, `KANNetwork`, `silu`, `BSplineKANEdge`,
  `bsplineKANLayer`.
* `Papers.arxiv_2410_04096.singleSincActivation`, `singleSincActivation_eq_sincApprox`,
  `singleSincActivation_grid`, `multiSincActivation`.
* `Papers.arxiv_2410_04096.affineNormalize`, `affineDenormalize`, `normalizedTransform`,
  `normalizedTransformInv`, `normalizedTransformInv_maps_ordered_grid`,
  `transformed_convergence_normalized`.
* `Papers.arxiv_2410_04096.sincKANActivation`, `tanhCoordMap`, `tanhCoordInv`, `SincKANEdge`,
  `SincKANLayer`, `SincKANChain`, `SincKANNetwork`, `sampleSincKANNetwork`,
  `sincKANActivation_stenger_approximation`, `SincKANEdge.exists_stenger_approximation`.

## Source correspondence

`main/sinckan.tex` and
`main/appendix.tex`:
* `\label{eq: def phi}` & Appendix F.3: `KANLayer`, `KANChain`, `KANNetwork`, `silu`,
  `BSplineKANEdge`, `bsplineKANLayer`.
* `\label{eq: old_sinckan}`: `singleSincActivation`, `singleSincActivation_eq_sincApprox`,
  `singleSincActivation_grid`.
* Section 2.3 (multi-$h$, affine normalization, exponential-decay endpoint skip):
  `multiSincActivation`, `affineNormalize`, `affineDenormalize`,
  `normalizedTransformInv_maps_ordered_grid`, `transformed_convergence_normalized`,
  `sincKANActivation_stenger_approximation`, `SincKANEdge.exists_stenger_approximation`.
* `\label{eq: Sinc activation function}`: `sincKANActivation`, `tanhCoordMap`, `tanhCoordInv`,
  `SincKANEdge`, `SincKANLayer`, `SincKANChain`, `SincKANNetwork`.

## Formalization Notes

None.
-/

@[expose] public section

open Complex MeasureTheory Filter Set
open scoped Topology

namespace Papers.arxiv_2410_04096

/-! ### 1. General Kolmogorov–Arnold Networks and Vanilla B-Spline KAN -/

section GeneralKAN

/-- A single Kolmogorov–Arnold network layer `\mathbf{\Phi} = \{\phi_{j, i}\}` mapping
`ℝ^inDim` to `ℝ^outDim` via $\Phi(\boldsymbol{x})_j = \sum_{i=1}^{n_{\mathrm{in}}}
\phi_{j,i}(x_i)$. -/
@[ext]
structure KANLayer (inDim outDim : ℕ) where
  /-- Univariate edge activation functions `act j i : ℝ → ℝ`. -/
  act : Fin outDim → Fin inDim → ℝ → ℝ

namespace KANLayer

/-- Evaluation of a `KANLayer` on `x : Fin inDim → ℝ`:
`eval L x j = ∑ i, L.act j i (x i)`. -/
def eval {m n : ℕ} (L : KANLayer m n) (x : Fin m → ℝ) : Fin n → ℝ :=
  fun j ↦ ∑ i : Fin m, L.act j i (x i)

/-- Defining formula for `KANLayer.eval`. -/
theorem eval_def {m n : ℕ} (L : KANLayer m n) (x : Fin m → ℝ) :
    L.eval x = fun j ↦ ∑ i : Fin m, L.act j i (x i) := rfl

/-- Coordinatewise evaluation of `KANLayer.eval`. -/
@[simp, grind =]
theorem eval_apply {m n : ℕ} (L : KANLayer m n) (x : Fin m → ℝ) (j : Fin n) :
    L.eval x j = ∑ i : Fin m, L.act j i (x i) := rfl

/-- If every univariate edge activation `L.act j i` is `ContDiff ℝ k`, then `L.eval` is
`ContDiff ℝ k`. -/
theorem contDiff_eval {m n : ℕ} (L : KANLayer m n) {k : WithTop ℕ∞}
    (hact : ∀ j i, ContDiff ℝ k (L.act j i)) :
    ContDiff ℝ k L.eval := by
  refine contDiff_pi.mpr fun j ↦ ?_
  change ContDiff ℝ k fun x : Fin m → ℝ ↦ ∑ i : Fin m, L.act j i (x i)
  exact ContDiff.sum fun i _ ↦ (hact j i).comp (contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) i)

end KANLayer

/-- Nonempty chain of dimension-compatible `KANLayer`s forming an `L`-layer KAN. -/
inductive KANChain : ℕ → ℕ → Type
  /-- A single KAN layer `ℝ^m → ℝ^n`. -/
  | single {m n : ℕ} (layer : KANLayer m n) : KANChain m n
  /-- Prepending a KAN layer `head : ℝ^m → ℝ^k` before `tail : ℝ^k → ℝ^n`. -/
  | cons {m k n : ℕ} (head : KANLayer m k) (tail : KANChain k n) : KANChain m n

namespace KANChain

/-- Realization `(\mathbf{\Phi}_{L-1} \circ \cdots \circ \mathbf{\Phi}_0)(x)` of a `KANChain`.
-/
def realize {m n : ℕ} : KANChain m n → (Fin m → ℝ) → (Fin n → ℝ)
  | single L, x => L.eval x
  | cons head tail, x => tail.realize (head.eval x)

/-- Single-layer realization of `KANChain`. -/
@[simp, grind =]
lemma realize_single {m n : ℕ} (L : KANLayer m n) (x : Fin m → ℝ) :
    (single L).realize x = L.eval x := rfl

/-- Cons realization of `KANChain`. -/
@[simp, grind =]
lemma realize_cons {m k n : ℕ} (head : KANLayer m k) (tail : KANChain k n) (x : Fin m → ℝ) :
    (cons head tail).realize x = tail.realize (head.eval x) := rfl

/-- Predicate asserting that every univariate edge activation across all layers of a `KANChain`
has regularity `ContDiff ℝ k`. -/
def HasContDiff {m n : ℕ} (k : WithTop ℕ∞) : KANChain m n → Prop
  | single L => ∀ j i, ContDiff ℝ k (L.act j i)
  | cons head tail => (∀ j i, ContDiff ℝ k (head.act j i)) ∧ tail.HasContDiff k

/-- If every edge activation in a `KANChain` is `ContDiff ℝ k`, then `c.realize` is
`ContDiff ℝ k`. -/
theorem contDiff_realize {m n : ℕ} (c : KANChain m n) {k : WithTop ℕ∞}
    (hc : c.HasContDiff k) :
    ContDiff ℝ k c.realize := by
  induction c with
  | single L => exact L.contDiff_eval hc
  | cons head tail ih => exact (ih hc.2).comp (head.contDiff_eval hc.1)

end KANChain

/-- Bundled Kolmogorov–Arnold network mapping `ℝ^inDim` to `ℝ^outDim`. -/
structure KANNetwork where
  /-- Input dimension. -/
  inDim : ℕ
  /-- Output dimension. -/
  outDim : ℕ
  /-- Chain of KAN layers. -/
  chain : KANChain inDim outDim

namespace KANNetwork

/-- Realization `ℝ^Φ.inDim → ℝ^Φ.outDim` of a `KANNetwork`. -/
def realize (Φ : KANNetwork) : (Fin Φ.inDim → ℝ) → (Fin Φ.outDim → ℝ) :=
  Φ.chain.realize

/-- Defining formula for `KANNetwork.realize`. -/
theorem realize_def (Φ : KANNetwork) : Φ.realize = Φ.chain.realize := rfl

/-- Smoothness `ContDiff ℝ k` of `Φ.realize` when all univariate edge activations are
`ContDiff ℝ k`. -/
theorem contDiff_realize (Φ : KANNetwork) {k : WithTop ℕ∞} (hΦ : Φ.chain.HasContDiff k) :
    ContDiff ℝ k Φ.realize :=
  Φ.chain.contDiff_realize hΦ

end KANNetwork

/-- Sigmoid Linear Unit (SiLU / Swish) basis function $\mathrm{silu}(x) = x / (1 + \mathrm{e}^{-x})$
used in vanilla B-spline KANs. -/
noncomputable def silu (x : ℝ) : ℝ :=
  x * (1 + Real.exp (-x))⁻¹

/-- Defining formula for `silu`. -/
theorem silu_def (x : ℝ) : silu x = x * (1 + Real.exp (-x))⁻¹ := rfl

/-- Value of `silu` at `0`. -/
@[simp, grind =]
theorem silu_zero : silu 0 = 0 := by
  rw [silu_def, zero_mul]

/-- `silu` is `ContDiff ℝ k` for every regularity order `k` (including `k = ⊤`). -/
theorem contDiff_silu {k : WithTop ℕ∞} : ContDiff ℝ k silu := by
  have hfun : silu = fun x : ℝ ↦ x * (1 + Real.exp (-x))⁻¹ := rfl
  rw [hfun]
  exact contDiff_id.mul
    ((contDiff_const.add (Real.contDiff_exp.comp contDiff_neg)).inv
      fun x ↦ (by positivity : (0 : ℝ) < 1 + Real.exp (-x)).ne')

/-- Univariate edge activation $\phi_{\mathrm{spline}}(x) = w_b\,\mathrm{silu}(x) +
w_s \sum_{i=1}^B c_i B_i(x)$ of a vanilla B-spline KAN (`BSpline.basis`). -/
@[ext]
structure BSplineKANEdge (numBasis degree : ℕ) where
  /-- Residual SiLU weight `w_b`. -/
  wb : ℝ
  /-- Spline scale weight `w_s`. -/
  ws : ℝ
  /-- Knot vector `k : ℕ → ℝ`. -/
  knots : ℕ → ℝ
  /-- B-spline control coefficients `c_i`. -/
  coeff : Fin numBasis → ℝ

namespace BSplineKANEdge

/-- Evaluation of a `BSplineKANEdge` at `x : ℝ`. -/
noncomputable def eval {B p : ℕ} (e : BSplineKANEdge B p) (x : ℝ) : ℝ :=
  e.wb * silu x + e.ws * ∑ i : Fin B, e.coeff i * BSpline.basis e.knots p i.1 x

/-- Defining formula for `BSplineKANEdge.eval`. -/
theorem eval_def {B p : ℕ} (e : BSplineKANEdge B p) (x : ℝ) :
    e.eval x = e.wb * silu x + e.ws * ∑ i : Fin B, e.coeff i * BSpline.basis e.knots p i.1 x :=
  rfl

end BSplineKANEdge

/-- Construct a `KANLayer` from a matrix of vanilla B-spline KAN edges. -/
noncomputable def bsplineKANLayer {inDim outDim numBasis degree : ℕ}
    (edges : Fin outDim → Fin inDim → BSplineKANEdge numBasis degree) :
    KANLayer inDim outDim where
  act j i x := (edges j i).eval x

/-- Coordinatewise evaluation of `bsplineKANLayer`. -/
@[simp]
theorem bsplineKANLayer_apply {inDim outDim numBasis degree : ℕ}
    (edges : Fin outDim → Fin inDim → BSplineKANEdge numBasis degree)
    (j : Fin outDim) (i : Fin inDim) (x : ℝ) :
    (bsplineKANLayer edges).act j i x = (edges j i).eval x := rfl

end GeneralKAN

/-! ### 2. Single/Multi-Step Sinc Activations and Affine Normalization -/

section SincKANArch

/-- Unnormalized `Real.sinc` is `ContDiff ℝ k` for every regularity order `k` (including `k = ⊤`).
-/
theorem contDiff_sinc {k : WithTop ℕ∞} : ContDiff ℝ k Real.sinc := by
  rw [Real.sinc_eq_dslope]
  have hana : AnalyticOnNhd ℝ (dslope Real.sin 0) Set.univ :=
    fun x _ ↦ (Real.analyticAt_sin (x := x)).dslope 0
  exact hana.contDiff.of_le le_top

/-- Every cardinal Sinc series `Approximation.sincSeries j h` is `ContDiff ℝ k` for every `k`. -/
theorem contDiff_sincSeries (j : ℤ) (h : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (Approximation.sincSeries j h) := by
  have hfun : Approximation.sincSeries j h =
      fun x : ℝ ↦ Real.sinc ((Real.pi / h) * (x - (j : ℝ) * h)) :=
    funext (Approximation.sincSeries_eq_sinc j h)
  rw [hfun]
  exact contDiff_sinc.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const))

/-- Single-step-size SincKAN activation `\label{eq: old_sinckan}`:
$$\phi_{\mathrm{single}}(x) = \sum_{i=-N}^N c_i\,S(i, h)(x).$$ -/
noncomputable def singleSincActivation (c : ℤ → ℝ) (h : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c i * Approximation.sincSeries i h x

/-- Defining formula for `singleSincActivation`. -/
theorem singleSincActivation_def (c : ℤ → ℝ) (h : ℝ) (N : ℕ) (x : ℝ) :
    singleSincActivation c h N x =
      ∑ i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c i * Approximation.sincSeries i h x := rfl

/-- When `c i = f (i * h)`, `singleSincActivation` equals `Approximation.sincApprox f h N`. -/
theorem singleSincActivation_eq_sincApprox (f : ℝ → ℝ) (h : ℝ) (N : ℕ) (x : ℝ) :
    singleSincActivation (fun i ↦ f (i * h)) h N x = Approximation.sincApprox f h N x :=
  (Approximation.sincApprox_def f h N x).symm

/-- Exact nodal interpolation of `singleSincActivation`: for `h ≠ 0` and `-N ≤ k ≤ N`,
`singleSincActivation c h N (k * h) = c k`. -/
theorem singleSincActivation_grid (c : ℤ → ℝ) {h : ℝ} (hh : h ≠ 0) {N : ℕ} {k : ℤ}
    (hk : k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)) :
    singleSincActivation c h N (k * h) = c k := by
  rw [singleSincActivation_def]
  have hterm : ∀ i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      c i * Approximation.sincSeries i h (k * h) = if i = k then c i else 0 := by
    intro i _
    rw [Approximation.sincSeries_intCast_mul i k hh]
    by_cases hik : i = k
    · subst hik; simp
    · have hki : k ≠ i := Ne.symm hik
      simp [hik, hki]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp [hk]

/-- `singleSincActivation c h N` is `ContDiff ℝ k` for every `k`. -/
theorem contDiff_singleSincActivation (c : ℤ → ℝ) (h : ℝ) (N : ℕ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (singleSincActivation c h N) := by
  have hfun : singleSincActivation c h N =
      fun x : ℝ ↦ ∑ i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c i * Approximation.sincSeries i h x := rfl
  rw [hfun]
  exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_sincSeries i h)

/-- Multi-step-size Sinc mixture activation (Section 2.3):
$$\phi_{\mathrm{multi}}(x) = \sum_{j=1}^M \sum_{i=-N}^N c_{i,j}\,S(i, h_j)(x).$$ -/
noncomputable def multiSincActivation (c : ℕ → ℤ → ℝ) (h : ℕ → ℝ) (M N : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 M, ∑ i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    c j i * Approximation.sincSeries i (h j) x

/-- Defining formula for `multiSincActivation`. -/
theorem multiSincActivation_def (c : ℕ → ℤ → ℝ) (h : ℕ → ℝ) (M N : ℕ) (x : ℝ) :
    multiSincActivation c h M N x =
      ∑ j ∈ Finset.Icc 1 M, ∑ i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        c j i * Approximation.sincSeries i (h j) x := rfl

/-- Evaluating `multiSincActivation` with `M = 1` reduces to `singleSincActivation`. -/
@[simp]
theorem multiSincActivation_one (c : ℕ → ℤ → ℝ) (h : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    multiSincActivation c h 1 N x = singleSincActivation (c 1) (h 1) N x := by
  rw [multiSincActivation_def, singleSincActivation_def]
  simp

/-- `multiSincActivation c h M N` is `ContDiff ℝ k` for every `k`. -/
theorem contDiff_multiSincActivation (c : ℕ → ℤ → ℝ) (h : ℕ → ℝ) (M N : ℕ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (multiSincActivation c h M N) := by
  have hfun : multiSincActivation c h M N =
      fun x : ℝ ↦ ∑ j ∈ Finset.Icc 1 M, ∑ i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        c j i * Approximation.sincSeries i (h j) x := rfl
  rw [hfun]
  exact ContDiff.sum fun j _ ↦ ContDiff.sum fun i _ ↦
    contDiff_const.mul (contDiff_sincSeries i (h j))

/-- Affine input normalization $\phi(x) = (x - \mu) / \sigma$. -/
noncomputable def affineNormalize (μ σ x : ℝ) : ℝ :=
  (x - μ) / σ

/-- Defining formula for `affineNormalize`. -/
theorem affineNormalize_def (μ σ x : ℝ) : affineNormalize μ σ x = (x - μ) / σ := rfl

/-- Inverse affine normalization $\phi^{-1}(\zeta) = \sigma \zeta + \mu$. -/
noncomputable def affineDenormalize (μ σ ζ : ℝ) : ℝ :=
  σ * ζ + μ

/-- Defining formula for `affineDenormalize`. -/
theorem affineDenormalize_def (μ σ ζ : ℝ) : affineDenormalize μ σ ζ = σ * ζ + μ := rfl

/-- Left-inverse identity `affineDenormalize μ σ (affineNormalize μ σ x) = x` for `σ ≠ 0`. -/
@[simp]
theorem affineNormalize_left_inv {μ σ : ℝ} (hσ : σ ≠ 0) (x : ℝ) :
    affineDenormalize μ σ (affineNormalize μ σ x) = x := by
  rw [affineDenormalize_def, affineNormalize_def]
  field_simp [hσ]
  ring

/-- Right-inverse identity `affineNormalize μ σ (affineDenormalize μ σ ζ) = ζ` for `σ ≠ 0`. -/
@[simp]
theorem affineDenormalize_right_inv {μ σ : ℝ} (hσ : σ ≠ 0) (ζ : ℝ) :
    affineNormalize μ σ (affineDenormalize μ σ ζ) = ζ := by
  rw [affineNormalize_def, affineDenormalize_def]
  field_simp [hσ]
  ring

/-- Smoothness `ContDiff ℝ k` of `affineNormalize μ σ`. -/
theorem contDiff_affineNormalize (μ σ : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (affineNormalize μ σ) := by
  have hfun : affineNormalize μ σ = fun x : ℝ ↦ (x - μ) / σ := rfl
  rw [hfun]
  exact (contDiff_id.sub contDiff_const).div_const σ

/-- Normalized coordinate transformation $\gamma = \psi \circ \phi^{-1}$. -/
noncomputable def normalizedTransform (ψ : ℝ → ℝ) (μ σ : ℝ) : ℝ → ℝ :=
  ψ ∘ affineDenormalize μ σ

/-- Defining formula for `normalizedTransform`. -/
theorem normalizedTransform_def (ψ : ℝ → ℝ) (μ σ : ℝ) :
    normalizedTransform ψ μ σ = ψ ∘ affineDenormalize μ σ := rfl

/-- Normalized inverse coordinate transformation $\gamma^{-1} = \phi \circ \psi^{-1}$. -/
noncomputable def normalizedTransformInv (ψInv : ℝ → ℝ) (μ σ : ℝ) : ℝ → ℝ :=
  affineNormalize μ σ ∘ ψInv

/-- Defining formula for `normalizedTransformInv`. -/
theorem normalizedTransformInv_def (ψInv : ℝ → ℝ) (μ σ : ℝ) :
    normalizedTransformInv ψInv μ σ = affineNormalize μ σ ∘ ψInv := rfl

/-- `normalizedTransform ψ μ σ` maps `ℝ` into `(a, b)` whenever `ψ` maps `ℝ` into `(a, b)`. -/
theorem normalizedTransform_mem_Ioo {ψ : ℝ → ℝ} {a b : ℝ}
    (hψ : ∀ ξ : ℝ, ψ ξ ∈ Set.Ioo a b) (μ σ ζ : ℝ) :
    normalizedTransform ψ μ σ ζ ∈ Set.Ioo a b :=
  hψ (affineDenormalize μ σ ζ)

/-- Right-inverse identity for `normalizedTransform` and `normalizedTransformInv` on `(a, b)`
whenever `σ ≠ 0`. -/
theorem normalizedTransform_right_inv {ψ ψInv : ℝ → ℝ} {a b μ σ : ℝ} (hσ : σ ≠ 0)
    (hψ_right : ∀ x ∈ Set.Ioo a b, ψ (ψInv x) = x) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    normalizedTransform ψ μ σ (normalizedTransformInv ψInv μ σ x) = x := by
  rw [normalizedTransform_def, normalizedTransformInv_def, Function.comp_apply,
    Function.comp_apply, affineNormalize_left_inv hσ, hψ_right x hx]

/-- Left-inverse identity for `normalizedTransform` and `normalizedTransformInv` whenever
`σ ≠ 0`. -/
theorem normalizedTransformInv_left_inv {ψ ψInv : ℝ → ℝ} {μ σ : ℝ} (hσ : σ ≠ 0)
    (hψ_left : ∀ ξ : ℝ, ψInv (ψ ξ) = ξ) (ζ : ℝ) :
    normalizedTransformInv ψInv μ σ (normalizedTransform ψ μ σ ζ) = ζ := by
  rw [normalizedTransformInv_def, normalizedTransform_def, Function.comp_apply,
    Function.comp_apply, hψ_left, affineDenormalize_right_inv hσ]

/-- Given an ordered grid $x_1 \le \cdots \le x_N$ inside $(a, b)$ and a monotone inverse map
$\psi^{-1}$ on $(a, b)$ with $\xi_1 = \psi^{-1}(x_1), \xi_N = \psi^{-1}(x_N)$, centering
$\mu = (\xi_1 + \xi_N) / 2$ and choosing scale $\sigma \ge (\xi_N - \xi_1) / 2$ ($\sigma > 0$)
maps $[\xi_1, \xi_N]$ (and every $\psi^{-1}(x_k)$) into $[-1, 1]$. -/
theorem normalizedTransformInv_maps_ordered_grid {ψInv : ℝ → ℝ} {a b x₁ xN σ : ℝ}
    (hax₁ : a < x₁) (hx₁N : x₁ ≤ xN) (hxNb : xN < b)
    (hmono : MonotoneOn ψInv (Set.Ioo a b))
    (hσ_pos : 0 < σ) (hσ_lb : (ψInv xN - ψInv x₁) / 2 ≤ σ) :
    let μ : ℝ := (ψInv x₁ + ψInv xN) / 2
    Set.Icc (ψInv x₁) (ψInv xN) ⊆ (affineNormalize μ σ) ⁻¹' Set.Icc (-1 : ℝ) 1 ∧
      ∀ x ∈ Set.Icc x₁ xN, normalizedTransformInv ψInv μ σ x ∈ Set.Icc (-1 : ℝ) 1 := by
  intro μ
  have hx₁_mem : x₁ ∈ Set.Ioo a b := ⟨hax₁, hx₁N.trans_lt hxNb⟩
  have hxN_mem : xN ∈ Set.Ioo a b := ⟨hax₁.trans_le hx₁N, hxNb⟩
  have hsub1 : Set.Icc (ψInv x₁) (ψInv xN) ⊆ (affineNormalize μ σ) ⁻¹' Set.Icc (-1 : ℝ) 1 := by
    intro ξ hξ
    rw [Set.mem_preimage, affineNormalize_def, Set.mem_Icc, le_div_iff₀ hσ_pos, div_le_iff₀ hσ_pos]
    dsimp only [μ]
    constructor <;> linarith [hξ.1, hξ.2, hσ_lb]
  refine ⟨hsub1, fun x hx ↦ ?_⟩
  have hx_mem : x ∈ Set.Ioo a b := ⟨hax₁.trans_le hx.1, hx.2.trans_lt hxNb⟩
  have hξx : ψInv x ∈ Set.Icc (ψInv x₁) (ψInv xN) :=
    ⟨hmono hx₁_mem hx_mem hx.1, hmono hx_mem hxN_mem hx.2⟩
  exact hsub1 hξx

private lemma isStripHardyOne_comp_affine {F : ℂ → ℂ} {d' μ σ : ℝ}
    (hd' : 0 < d') (hσ : 0 < σ) (hFH1 : Approximation.IsStripHardyOne F d') :
    Approximation.IsStripHardyOne (fun w : ℂ ↦ F ((σ : ℂ) * w + (μ : ℂ))) (d' / σ) := by
  rw [Approximation.isStripHardyOne_iff]
  obtain ⟨M, hM0, hM⟩ := hFH1.exists_horiz_l1_bound hd'
  have hdiff : DifferentiableOn ℂ (fun w : ℂ ↦ F ((σ : ℂ) * w + (μ : ℂ)))
      {w : ℂ | |w.im| < d' / σ} := by
    refine hFH1.differentiableOn.comp (by fun_prop) fun w hw ↦ ?_
    change |((σ : ℂ) * w + (μ : ℂ)).im| < d'
    have him : ((σ : ℂ) * w + (μ : ℂ)).im = σ * w.im := by simp
    rw [him, abs_mul, abs_of_pos hσ]
    exact (mul_lt_mul_of_pos_left hw hσ).trans_eq (mul_div_cancel₀ d' hσ.ne')
  have him_scaled : ∀ y ∈ Set.Ioo (-(d' / σ)) (d' / σ), σ * y ∈ Set.Ioo (-d') d' := by
    intro y hy
    constructor
    · calc -d' = σ * (-(d' / σ)) := by field_simp [hσ.ne']
        _ < σ * y := mul_lt_mul_of_pos_left hy.1 hσ
    · calc σ * y < σ * (d' / σ) := mul_lt_mul_of_pos_left hy.2 hσ
        _ = d' := mul_div_cancel₀ d' hσ.ne'
  have heq_line : ∀ y t : ℝ,
      F ((σ : ℂ) * ((t : ℂ) + (y : ℂ) * I) + (μ : ℂ)) =
        F (((σ * t + μ : ℝ) : ℂ) + ((σ * y : ℝ) : ℂ) * I) := by
    intro y t
    congr 1
    push_cast
    ring
  refine ⟨hdiff, ?_, σ⁻¹ * M, ?_⟩
  · intro y hy
    have hint1 : Integrable (fun u : ℝ ↦ F ((u : ℂ) + ((σ * y : ℝ) : ℂ) * I)) :=
      hFH1.integrable_horiz (him_scaled y hy)
    have hint2 : Integrable (fun t : ℝ ↦ F (((σ * t + μ : ℝ) : ℂ) + ((σ * y : ℝ) : ℂ) * I)) := by
      have hadd : Integrable (fun u : ℝ ↦ F (((u + μ : ℝ) : ℂ) + ((σ * y : ℝ) : ℂ) * I)) :=
        hint1.comp_add_right μ
      exact hadd.comp_mul_left' hσ.ne'
    exact hint2.congr (ae_of_all _ fun t ↦ (heq_line y t).symm)
  · intro y hy
    have hint_eq : (∫ t : ℝ, ‖F ((σ : ℂ) * ((t : ℂ) + (y : ℂ) * I) + (μ : ℂ))‖) =
        ∫ t : ℝ, ‖F (((σ * t + μ : ℝ) : ℂ) + ((σ * y : ℝ) : ℂ) * I)‖ :=
      integral_congr_ae (ae_of_all _ fun t ↦ congrArg norm (heq_line y t))
    rw [hint_eq]
    have hcomp_mul := Measure.integral_comp_mul_left
      (fun u : ℝ ↦ ‖F (((u + μ : ℝ) : ℂ) + ((σ * y : ℝ) : ℂ) * I)‖) σ
    have hcomp_add := MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun u : ℝ ↦ ‖F ((u : ℂ) + ((σ * y : ℝ) : ℂ) * I)‖) μ
    have hleft : (∫ t : ℝ, ‖F (((σ * t + μ : ℝ) : ℂ) + ((σ * y : ℝ) : ℂ) * I)‖) =
        |σ|⁻¹ * ∫ u : ℝ, ‖F ((u : ℂ) + ((σ * y : ℝ) : ℂ) * I)‖ := by
      rw [← hcomp_add, hcomp_mul, smul_eq_mul, abs_inv]
    rw [hleft, abs_of_pos hσ]
    exact mul_le_mul_of_nonneg_left (hM (σ * y) (him_scaled y hy)) (inv_nonneg.mpr hσ.le)

/-- **Normalized Coordinate-Transformed Sinc Convergence Theorem (Section 2.3)**:
If $f \circ \psi$ extends holomorphically to $F \in H^1(\mathcal{D}_{d'})$ with exponential
decay $\|F(\xi)\| \le \alpha' \exp(-\beta' |\xi|)$ on $\mathbb{R}$ ($\alpha', \beta', d' > 0$),
then for any normalizing shift $\mu \in \mathbb{R}$ and scale $\sigma > 0$, the normalized
transformation $\gamma = \psi \circ \phi^{-1}$ ($\phi(x) = (x - \mu)/\sigma$) satisfies Stenger's
convergence theorem on $(a, b)$ with rescaled parameters
$$d^\star = \frac{d'}{\sigma}, \qquad \beta^\star = \beta' \sigma, \qquad
\alpha^\star = \alpha' \exp(\beta' |\mu|), \qquad
h^\star = \left(\frac{\pi d^\star}{\beta^\star N}\right)^{1/2}.$$ -/
theorem transformed_convergence_normalized {f ψ ψInv : ℝ → ℝ} {F : ℂ → ℂ}
    {a b α' β' d' μ σ : ℝ}
    (hα' : 0 < α') (hβ' : 0 < β') (hd' : 0 < d') (hσ : 0 < σ)
    (hψ_mem : ∀ ξ : ℝ, ψ ξ ∈ Set.Ioo a b)
    (hψ_right : ∀ x ∈ Set.Ioo a b, ψ (ψInv x) = x)
    (hF_eq : ∀ ξ : ℝ, F (ξ : ℂ) = (f (ψ ξ) : ℂ))
    (hFH1 : Approximation.IsStripHardyOne F d')
    (hFexp : ∀ ξ : ℝ, ‖F (ξ : ℂ)‖ ≤ α' * Real.exp (-β' * |ξ|)) :
    let αStar : ℝ := α' * Real.exp (β' * |μ|)
    let βStar : ℝ := β' * σ
    let dStar : ℝ := d' / σ
    let γ : ℝ → ℝ := normalizedTransform ψ μ σ
    let γInv : ℝ → ℝ := normalizedTransformInv ψInv μ σ
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ ζ : ℝ, |f (γ ζ)| ≤ αStar * Real.exp (-βStar * |ζ|)) ∧
      ∀ N : ℕ, 0 < N →
      let h := Approximation.stengerOptimalStep dStar βStar N
      (∀ x ∈ Set.Ioo a b, |f x - PaperLib.Approximation.transformedSincApprox f γ γInv h N x| ≤
        C * (N : ℝ) ^ (1 / 2 : ℝ) *
          Real.exp (-((Real.pi * dStar * βStar * N) ^ (1 / 2 : ℝ)))) ∧
      (⨆ x : Set.Ioo a b, |f x - PaperLib.Approximation.transformedSincApprox f γ γInv h N x|) ≤
        C * (N : ℝ) ^ (1 / 2 : ℝ) *
          Real.exp (-((Real.pi * dStar * βStar * N) ^ (1 / 2 : ℝ))) := by
  intro αStar βStar dStar γ γInv
  let G : ℂ → ℂ := fun w ↦ F ((σ : ℂ) * w + (μ : ℂ))
  have hαStar : 0 < αStar := mul_pos hα' (Real.exp_pos _)
  have hβStar : 0 < βStar := mul_pos hβ' hσ
  have hdStar : 0 < dStar := div_pos hd' hσ
  have hG_eq : ∀ ζ : ℝ, G (ζ : ℂ) = (f (γ ζ) : ℂ) := by
    intro ζ
    have hcast : ((σ : ℂ) * (ζ : ℂ) + (μ : ℂ)) = ((affineDenormalize μ σ ζ : ℝ) : ℂ) := by
      rw [affineDenormalize_def]
      push_cast
      ring
    change F ((σ : ℂ) * (ζ : ℂ) + (μ : ℂ)) = (f (ψ (affineDenormalize μ σ ζ)) : ℂ)
    rw [hcast, hF_eq]
  have hGH1 : Approximation.IsStripHardyOne G dStar := isStripHardyOne_comp_affine hd' hσ hFH1
  have hGexp : ∀ ζ : ℝ, ‖G (ζ : ℂ)‖ ≤ αStar * Real.exp (-βStar * |ζ|) := by
    intro ζ
    have hcast : ((σ : ℂ) * (ζ : ℂ) + (μ : ℂ)) = ((σ * ζ + μ : ℝ) : ℂ) := by
      push_cast
      ring
    change ‖F ((σ : ℂ) * (ζ : ℂ) + (μ : ℂ))‖ ≤ αStar * Real.exp (-βStar * |ζ|)
    rw [hcast]
    have hbase := hFexp (σ * ζ + μ)
    have habs : σ * |ζ| - |μ| ≤ |σ * ζ + μ| := by
      have h1 : |σ * ζ| = σ * |ζ| := by rw [abs_mul, abs_of_pos hσ]
      have h2 := abs_sub_abs_le_abs_sub (σ * ζ) (-μ)
      rw [abs_neg, sub_neg_eq_add, h1] at h2
      exact h2
    have hexp_le : Real.exp (-β' * |σ * ζ + μ|) ≤
        Real.exp (β' * |μ|) * Real.exp (-βStar * |ζ|) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      dsimp only [βStar]
      nlinarith
    calc ‖F ((σ * ζ + μ : ℝ) : ℂ)‖
        ≤ α' * Real.exp (-β' * |σ * ζ + μ|) := hbase
      _ ≤ α' * (Real.exp (β' * |μ|) * Real.exp (-βStar * |ζ|)) :=
          mul_le_mul_of_nonneg_left hexp_le hα'.le
      _ = αStar * Real.exp (-βStar * |ζ|) := by dsimp only [αStar]; ring
  obtain ⟨C, hC0, hconv⟩ :=
    PaperLib.Approximation.transformed_sinc_convergence hαStar hβStar hdStar
    (normalizedTransform_mem_Ioo hψ_mem μ σ)
    (fun x hx ↦ normalizedTransform_right_inv hσ.ne' hψ_right hx)
    hG_eq hGH1 hGexp
  refine ⟨C, hC0, fun ζ ↦ ?_, hconv⟩
  have hζ := hGexp ζ
  rwa [hG_eq ζ, Complex.norm_real, Real.norm_eq_abs] at hζ

end SincKANArch

/-! ### 3. Full SincKAN Activation, Skip-Connection Endpoint Subtraction, and Networks -/

section SincKANFull

/-- Full SincKAN learnable activation function `\label{eq: Sinc activation function}`:
$$\phi_{\mathrm{sinc}}(x) = c_1 x + c_2 + \sum_{j=1}^M \sum_{i=-N}^N
c_{i, j}\,S(i, h_j)(\gamma^{-1}(x)).$$ -/
noncomputable def sincKANActivation (c₁ c₂ : ℝ) (c : ℕ → ℤ → ℝ) (h : ℕ → ℝ)
    (γInv : ℝ → ℝ) (M N : ℕ) (x : ℝ) : ℝ :=
  c₁ * x + c₂ + multiSincActivation c h M N (γInv x)

/-- Defining formula for `sincKANActivation`. -/
theorem sincKANActivation_def (c₁ c₂ : ℝ) (c : ℕ → ℤ → ℝ) (h : ℕ → ℝ)
    (γInv : ℝ → ℝ) (M N : ℕ) (x : ℝ) :
    sincKANActivation c₁ c₂ c h γInv M N x =
      c₁ * x + c₂ + multiSincActivation c h M N (γInv x) := rfl

/-- Evaluating `sincKANActivation` when `c₁ = 0`, `c₂ = 0`, and `M = 1` reduces to
`singleSincActivation (c 1) (h 1) N (γInv x)`. -/
@[simp]
theorem sincKANActivation_zero_linear_one (c : ℕ → ℤ → ℝ) (h : ℕ → ℝ)
    (γInv : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    sincKANActivation 0 0 c h γInv 1 N x = singleSincActivation (c 1) (h 1) N (γInv x) := by
  simp [sincKANActivation_def]

/-- If the normalized inverse coordinate map `γInv : ℝ → ℝ` is `ContDiff ℝ k`, then
`sincKANActivation c₁ c₂ c h γInv M N` is `ContDiff ℝ k`. -/
theorem contDiff_sincKANActivation (c₁ c₂ : ℝ) (c : ℕ → ℤ → ℝ) (h : ℕ → ℝ)
    {γInv : ℝ → ℝ} {k : WithTop ℕ∞} (hγ : ContDiff ℝ k γInv) (M N : ℕ) :
    ContDiff ℝ k (sincKANActivation c₁ c₂ c h γInv M N) := by
  have hfun : sincKANActivation c₁ c₂ c h γInv M N =
      fun x : ℝ ↦ c₁ * x + c₂ + multiSincActivation c h M N (γInv x) := rfl
  rw [hfun]
  exact ((contDiff_const.mul contDiff_id).add contDiff_const).add
    ((contDiff_multiSincActivation c h M N).comp hγ)

/-- Linear endpoint interpolant $g(x) = f(a) + \frac{f(b) - f(a)}{b - a}(x - a)$ matching $f$ at
both endpoints $a$ and $b$ (`Section 2.3`, exponential-decay subtraction). -/
noncomputable def linearEndpointInterp (f : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  ((f b - f a) / (b - a)) * x + (f a - ((f b - f a) / (b - a)) * a)

/-- Defining formula for `linearEndpointInterp`. -/
theorem linearEndpointInterp_def (f : ℝ → ℝ) (a b x : ℝ) :
    linearEndpointInterp f a b x =
      ((f b - f a) / (b - a)) * x + (f a - ((f b - f a) / (b - a)) * a) := rfl

/-- Left-endpoint interpolation `linearEndpointInterp f a b a = f a`. -/
@[simp]
theorem linearEndpointInterp_left (f : ℝ → ℝ) (a b : ℝ) :
    linearEndpointInterp f a b a = f a := by
  rw [linearEndpointInterp_def]
  ring

/-- Right-endpoint interpolation `linearEndpointInterp f a b b = f b` for `a ≠ b`. -/
@[simp]
theorem linearEndpointInterp_right (f : ℝ → ℝ) {a b : ℝ} (hab : a ≠ b) :
    linearEndpointInterp f a b b = f b := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [linearEndpointInterp_def]
  field_simp [hba]
  ring

/-- **Linear Skip-Connection Stenger Approximation Theorem (Section 2.3)**:
If $f : \mathbb{R} \to \mathbb{R}$ does not necessarily vanish at endpoints $a < b$, subtracting the
unique linear endpoint interpolant $g(x) = c_1 x + c_2$ produces $f_{\mathrm{sub}} = f - g$ with
$f_{\mathrm{sub}}(a) = f_{\mathrm{sub}}(b) = 0$. Whenever $f_{\mathrm{sub}} \circ \gamma$ admits
an $H^1(\mathscr{D}_{d'})$ strip extension with exponential decay, there exists $C \ge 0$ such
that for every $N \ge 1$, choosing the linear skip parameters $(c_1, c_2)$ and single-scale
($M = 1$) Sinc coefficients $c_{i, 1} = f_{\mathrm{sub}}(\gamma(i h))$ with
$h = (\pi d' / (\beta' N))^{1/2}$ makes `sincKANActivation` converge uniformly to $f$ on $(a, b)$
at rate $O(N^{1/2} \exp[-(\pi d' \beta' N)^{1/2}])$ and match $f$ at $a$ and $b$ when the basis is
zero-extended at the endpoints. -/
theorem sincKANActivation_stenger_approximation {f γ γInv : ℝ → ℝ} {F : ℂ → ℂ} {a b α' β' d' : ℝ}
    (hab : a < b) (hα' : 0 < α') (hβ' : 0 < β') (hd' : 0 < d')
    (hγ_mem : ∀ ξ : ℝ, γ ξ ∈ Set.Ioo a b)
    (hγ_right : ∀ x ∈ Set.Ioo a b, γ (γInv x) = x)
    (hF_eq : ∀ ξ : ℝ, F (ξ : ℂ) = ((f (γ ξ) - linearEndpointInterp f a b (γ ξ) : ℝ) : ℂ))
    (hFH1 : Approximation.IsStripHardyOne F d')
    (hFexp : ∀ ξ : ℝ, ‖F (ξ : ℂ)‖ ≤ α' * Real.exp (-β' * |ξ|)) :
    let c₁ : ℝ := (f b - f a) / (b - a)
    let c₂ : ℝ := f a - c₁ * a
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N →
      let h := Approximation.stengerOptimalStep d' β' N
      let coeff : ℕ → ℤ → ℝ := fun _ i ↦
        f (γ (i * h)) - linearEndpointInterp f a b (γ (i * h))
      (∀ x ∈ Set.Ioo a b,
        |f x - sincKANActivation c₁ c₂ coeff (fun _ ↦ h) γInv 1 N x| ≤
          C * (N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-((Real.pi * d' * β' * N) ^ (1 / 2 : ℝ)))) ∧
      (∀ x ∈ Set.Icc a b,
        |f x - (if x ∈ Set.Ioo a b then
          sincKANActivation c₁ c₂ coeff (fun _ ↦ h) γInv 1 N x else c₁ * x + c₂)| ≤
          C * (N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-((Real.pi * d' * β' * N) ^ (1 / 2 : ℝ)))) := by
  intro c₁ c₂
  let fSub : ℝ → ℝ := fun x ↦ f x - linearEndpointInterp f a b x
  have hfSub_a : fSub a = 0 := by
    dsimp only [fSub]
    rw [linearEndpointInterp_left, sub_self]
  have hfSub_b : fSub b = 0 := by
    dsimp only [fSub]
    rw [linearEndpointInterp_right f hab.ne, sub_self]
  obtain ⟨C, hC0, hconv_open⟩ :=
    PaperLib.Approximation.transformed_sinc_convergence (f := fSub) hα' hβ'
    hd' hγ_mem hγ_right hF_eq hFH1 hFexp
  obtain ⟨C', hC'0, hconv_closed⟩ :=
    PaperLib.Approximation.transformed_sinc_convergence_closed (f := fSub)
    hα' hβ' hd' hγ_mem hγ_right hfSub_a hfSub_b hF_eq hFH1 hFexp
  refine ⟨max C C', le_max_of_le_left hC0, fun N hN ↦ ?_⟩
  intro h coeff
  have heq_open : ∀ x : ℝ,
      f x - sincKANActivation c₁ c₂ coeff (fun _ ↦ h) γInv 1 N x =
        fSub x - PaperLib.Approximation.transformedSincApprox fSub γ γInv h N x := by
    intro x
    rw [sincKANActivation_def, multiSincActivation_one, singleSincActivation_def,
      PaperLib.Approximation.transformedSincApprox_def]
    have hlin : c₁ * x + c₂ = linearEndpointInterp f a b x := by
      dsimp only [c₁, c₂]; rw [linearEndpointInterp_def]
    dsimp only [fSub, coeff, Function.comp_apply]
    linarith
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [heq_open x]
    exact ((hconv_open N hN).1 x hx).trans (by
      gcongr
      exact le_max_left C C')
  · split_ifs with hxIoo
    · rw [heq_open x]
      exact ((hconv_open N hN).1 x hxIoo).trans (by
        gcongr
        exact le_max_left C C')
    · have hfx : fSub x = 0 := by
        rcases eq_or_lt_of_le hx.1 with rfl | hax
        · exact hfSub_a
        · rcases eq_or_lt_of_le hx.2 with rfl | hxb
          · exact hfSub_b
          · exact False.elim (hxIoo ⟨hax, hxb⟩)
      have hlin : c₁ * x + c₂ = linearEndpointInterp f a b x := by
        dsimp only [c₁, c₂]; rw [linearEndpointInterp_def]
      rw [hlin]
      change |fSub x| ≤ _
      rw [hfx, abs_zero]
      positivity

/-- Canonical `tanh` coordinate map $\gamma(\xi) = \tanh(\xi)$ used in SincKAN experiments
(Section 3). -/
noncomputable def tanhCoordMap (ξ : ℝ) : ℝ :=
  Real.tanh ξ

/-- Defining formula for `tanhCoordMap`. -/
theorem tanhCoordMap_def (ξ : ℝ) : tanhCoordMap ξ = Real.tanh ξ := rfl

/-- Inverse `tanh` coordinate map $\gamma^{-1}(x) = \frac{1}{2} \log\!\left(\frac{1 + x}{1 -
x}\right)$ mapping `(-1, 1)` onto `ℝ`. -/
noncomputable def tanhCoordInv (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x))

/-- Defining formula for `tanhCoordInv`. -/
theorem tanhCoordInv_def (x : ℝ) :
    tanhCoordInv x = (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x)) := rfl

/-- `tanhCoordMap` maps every `ξ : ℝ` into the open interval `(-1, 1)`. -/
theorem tanhCoordMap_mem_Ioo (ξ : ℝ) : tanhCoordMap ξ ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [tanhCoordMap_def, Real.tanh_eq_sinh_div_cosh]
  have hcosh : 0 < Real.cosh ξ := Real.cosh_pos ξ
  have habs : |Real.sinh ξ| < Real.cosh ξ := by
    have hsq : |Real.sinh ξ| ^ 2 < Real.cosh ξ ^ 2 := by
      rw [sq_abs]
      linarith [Real.cosh_sq_sub_sinh_sq ξ]
    exact (sq_lt_sq₀ (abs_nonneg _) hcosh.le).mp hsq
  obtain ⟨hlo, hhi⟩ := abs_lt.mp habs
  exact ⟨(lt_div_iff₀ hcosh).mpr (by linarith), (div_lt_one hcosh).mpr hhi⟩

/-- Left-inverse identity `tanhCoordInv (tanhCoordMap ξ) = ξ` for all `ξ : ℝ`. -/
@[simp]
theorem tanhCoordInv_left_inv (ξ : ℝ) : tanhCoordInv (tanhCoordMap ξ) = ξ := by
  rw [tanhCoordInv_def, tanhCoordMap_def, Real.tanh_eq_sinh_div_cosh]
  have hcosh : Real.cosh ξ ≠ 0 := (Real.cosh_pos ξ).ne'
  have hsum : Real.cosh ξ + Real.sinh ξ = Real.exp ξ := Real.cosh_add_sinh ξ
  have hdiff : Real.cosh ξ - Real.sinh ξ = Real.exp (-ξ) := Real.cosh_sub_sinh ξ
  have hratio : (1 + Real.sinh ξ / Real.cosh ξ) / (1 - Real.sinh ξ / Real.cosh ξ) =
      Real.exp (2 * ξ) := by
    have h1 : 1 + Real.sinh ξ / Real.cosh ξ = Real.exp ξ / Real.cosh ξ := by
      field_simp [hcosh]
      linarith [hsum]
    have h2 : 1 - Real.sinh ξ / Real.cosh ξ = Real.exp (-ξ) / Real.cosh ξ := by
      field_simp [hcosh]
      linarith [hdiff]
    rw [h1, h2, div_div_div_cancel_right₀ hcosh, ← Real.exp_sub]
    congr 1
    ring
  rw [hratio, Real.log_exp]
  ring

/-- Right-inverse identity `tanhCoordMap (tanhCoordInv x) = x` for every `x ∈ Set.Ioo (-1) 1`. -/
theorem tanhCoordMap_right_inv {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    tanhCoordMap (tanhCoordInv x) = x := by
  have h1px : 0 < 1 + x := by linarith [hx.1]
  have h1mx : 0 < 1 - x := by linarith [hx.2]
  have hr : 0 < (1 + x) / (1 - x) := div_pos h1px h1mx
  set r : ℝ := (1 + x) / (1 - x)
  have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hexp_pos : Real.exp (tanhCoordInv x) = Real.sqrt r := by
    rw [tanhCoordInv_def, mul_comm, Real.exp_mul, Real.exp_log hr, Real.sqrt_eq_rpow]
  have hexp_neg : Real.exp (-tanhCoordInv x) = (Real.sqrt r)⁻¹ := by
    rw [Real.exp_neg, hexp_pos]
  rw [tanhCoordMap_def, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
    hexp_pos, hexp_neg]
  have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
  field_simp [hsqrt_pos.ne']
  rw [hsq]
  dsimp only [r]
  field_simp [h1mx.ne']
  ring

/-- `tanhCoordMap` is `ContDiff ℝ k` for every regularity order `k` (including `k = ⊤`). -/
theorem contDiff_tanhCoordMap {k : WithTop ℕ∞} : ContDiff ℝ k tanhCoordMap := by
  have hfun : tanhCoordMap = fun x : ℝ ↦ Real.sinh x / Real.cosh x :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [hfun]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun x ↦ (Real.cosh_pos x).ne'

/-- Structured univariate SincKAN edge storing linear skip weights `c₁, c₂`, multi-step Sinc
coefficients `c : Fin M → Fin (2 * N + 1) → ℝ`, step sizes `h : Fin M → ℝ`, and normalized
inverse coordinate map `γInv : ℝ → ℝ`. -/
@[ext]
structure SincKANEdge (M N : ℕ) where
  /-- Linear skip-connection slope `c₁`. -/
  c₁ : ℝ
  /-- Linear skip-connection bias `c₂`. -/
  c₂ : ℝ
  /-- Sinc basis coefficients `c_{i, j}` indexed by step index `j : Fin M` and frequency index
  `i : Fin (2 * N + 1)` corresponding to `-(N : ℤ) + i`. -/
  coeff : Fin M → Fin (2 * N + 1) → ℝ
  /-- Step sizes `h_j` for `j : Fin M`. -/
  step : Fin M → ℝ
  /-- Normalized inverse coordinate map `γ⁻¹ : ℝ → ℝ`. -/
  γInv : ℝ → ℝ

namespace SincKANEdge

/-- Evaluation of a `SincKANEdge` at `x : ℝ`:
`c₁ * x + c₂ + ∑ j : Fin M, ∑ i : Fin (2 * N + 1), coeff j i * S(i - N, step j)(γInv x)`. -/
noncomputable def eval {M N : ℕ} (e : SincKANEdge M N) (x : ℝ) : ℝ :=
  e.c₁ * x + e.c₂ +
    ∑ j : Fin M, ∑ i : Fin (2 * N + 1),
      e.coeff j i * Approximation.sincSeries ((i.1 : ℤ) - (N : ℤ)) (e.step j) (e.γInv x)

/-- Defining formula for `SincKANEdge.eval`. -/
theorem eval_def {M N : ℕ} (e : SincKANEdge M N) (x : ℝ) :
    e.eval x = e.c₁ * x + e.c₂ +
      ∑ j : Fin M, ∑ i : Fin (2 * N + 1),
        e.coeff j i * Approximation.sincSeries ((i.1 : ℤ) - (N : ℤ)) (e.step j) (e.γInv x) := rfl

/-- If `e.γInv` is `ContDiff ℝ k`, then `e.eval` is `ContDiff ℝ k`. -/
theorem contDiff_eval {M N : ℕ} (e : SincKANEdge M N) {k : WithTop ℕ∞}
    (hγ : ContDiff ℝ k e.γInv) :
    ContDiff ℝ k e.eval := by
  have hfun : e.eval = fun x : ℝ ↦ e.c₁ * x + e.c₂ +
      ∑ j : Fin M, ∑ i : Fin (2 * N + 1),
        e.coeff j i * Approximation.sincSeries ((i.1 : ℤ) - (N : ℤ)) (e.step j) (e.γInv x) := rfl
  rw [hfun]
  refine ((contDiff_const.mul contDiff_id).add contDiff_const).add ?_
  exact ContDiff.sum fun j _ ↦ ContDiff.sum fun i _ ↦
    contDiff_const.mul ((contDiff_sincSeries ((i.1 : ℤ) - (N : ℤ)) (e.step j)).comp hγ)

/-- Parameter count `2 + M * (2 * N + 1)` of a single `SincKANEdge M N` from Eq.
`\label{eq: Sinc activation function}` (`c₁, c₂` plus `M * (2 * N + 1)` Sinc coefficients). -/
def paramCount {M N : ℕ} (_ : SincKANEdge M N) : ℕ :=
  2 + M * (2 * N + 1)

/-- Defining formula for `SincKANEdge.paramCount`. -/
@[simp]
theorem paramCount_eq {M N : ℕ} (e : SincKANEdge M N) :
    e.paramCount = 2 + M * (2 * N + 1) := rfl

/-- A `SincKANEdge 1 N` equipped with optimal step size $h = (\pi d' / (\beta' N))^{1/2}$ and
linear-skip endpoint subtraction achieves Stenger's exponential-root approximation rate
$O(N^{1/2} \exp[-(\pi d' \beta' N)^{1/2}])$ on $(a, b)$. -/
theorem exists_stenger_approximation {f γ γInv : ℝ → ℝ} {F : ℂ → ℂ} {a b α' β' d' : ℝ}
    (hab : a < b) (hα' : 0 < α') (hβ' : 0 < β') (hd' : 0 < d')
    (hγ_mem : ∀ ξ : ℝ, γ ξ ∈ Set.Ioo a b)
    (hγ_right : ∀ x ∈ Set.Ioo a b, γ (γInv x) = x)
    (hF_eq : ∀ ξ : ℝ, F (ξ : ℂ) = ((f (γ ξ) - linearEndpointInterp f a b (γ ξ) : ℝ) : ℂ))
    (hFH1 : Approximation.IsStripHardyOne F d')
    (hFexp : ∀ ξ : ℝ, ‖F (ξ : ℂ)‖ ≤ α' * Real.exp (-β' * |ξ|)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N →
      ∃ e : SincKANEdge 1 N,
        ∀ x ∈ Set.Ioo a b,
          |f x - e.eval x| ≤
            C * (N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-((Real.pi * d' * β' * N) ^ (1 / 2 : ℝ))) := by
  obtain ⟨C, hC0, happrox⟩ := sincKANActivation_stenger_approximation hab hα' hβ' hd' hγ_mem
    hγ_right hF_eq hFH1 hFexp
  refine ⟨C, hC0, fun N hN ↦ ?_⟩
  let h := Approximation.stengerOptimalStep d' β' N
  let e : SincKANEdge 1 N := {
    c₁ := (f b - f a) / (b - a)
    c₂ := f a - ((f b - f a) / (b - a)) * a
    coeff := fun _ i ↦
      f (γ (((i.1 : ℤ) - (N : ℤ)) * h)) -
        linearEndpointInterp f a b (γ (((i.1 : ℤ) - (N : ℤ)) * h))
    step := fun _ ↦ h
    γInv := γInv
  }
  refine ⟨e, fun x hx ↦ ?_⟩
  have heq : e.eval x =
      sincKANActivation e.c₁ e.c₂
        (fun _ i ↦ f (γ (i * h)) - linearEndpointInterp f a b (γ (i * h)))
        (fun _ ↦ h) γInv 1 N x := by
    rw [SincKANEdge.eval_def, sincKANActivation_def, multiSincActivation_one,
      singleSincActivation_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    congr 1
    have hsum : (∑ i : Fin (2 * N + 1),
          e.coeff 0 i * Approximation.sincSeries ((i.1 : ℤ) - (N : ℤ)) (e.step 0) (e.γInv x)) =
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (f (γ (k * h)) - linearEndpointInterp f a b (γ (k * h))) *
            Approximation.sincSeries k h (γInv x) := by
      refine Finset.sum_bij (fun (i : Fin (2 * N + 1)) _ ↦ (i.1 : ℤ) - (N : ℤ))
        (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun i₁ _ i₂ _ h12 ↦ Fin.ext (by omega))
        (fun k hk ↦ ?_) (fun i _ ↦ by simp [e])
      obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
      refine ⟨⟨(k + N).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
      simp only
      omega
    exact hsum
  rw [heq]
  exact (happrox N hN).1 x hx

end SincKANEdge

/-- A layer of a SincKAN mapping `ℝ^inDim` to `ℝ^outDim` via an `outDim × inDim` matrix of
`SincKANEdge M N` activations. -/
@[ext]
structure SincKANLayer (inDim outDim M N : ℕ) where
  /-- Matrix of SincKAN univariate edge activations. -/
  edges : Fin outDim → Fin inDim → SincKANEdge M N

namespace SincKANLayer

/-- Embed a `SincKANLayer` into a general `KANLayer`. -/
noncomputable def toKANLayer {inDim outDim M N : ℕ} (L : SincKANLayer inDim outDim M N) :
    KANLayer inDim outDim where
  act j i x := (L.edges j i).eval x

/-- Evaluation of a `SincKANLayer` on `x : Fin inDim → ℝ`. -/
noncomputable def eval {inDim outDim M N : ℕ} (L : SincKANLayer inDim outDim M N)
    (x : Fin inDim → ℝ) : Fin outDim → ℝ :=
  L.toKANLayer.eval x

/-- Defining formula for `SincKANLayer.eval`. -/
theorem eval_def {inDim outDim M N : ℕ} (L : SincKANLayer inDim outDim M N)
    (x : Fin inDim → ℝ) :
    L.eval x = fun j ↦ ∑ i : Fin inDim, (L.edges j i).eval (x i) := rfl

/-- Coordinatewise evaluation of `SincKANLayer.eval`. -/
@[simp, grind =]
theorem eval_apply {inDim outDim M N : ℕ} (L : SincKANLayer inDim outDim M N)
    (x : Fin inDim → ℝ) (j : Fin outDim) :
    L.eval x j = ∑ i : Fin inDim, (L.edges j i).eval (x i) := rfl

/-- If every edge coordinate inverse map `(L.edges j i).γInv` is `ContDiff ℝ k`, then `L.eval`
is `ContDiff ℝ k`. -/
theorem contDiff_eval {inDim outDim M N : ℕ} (L : SincKANLayer inDim outDim M N)
    {k : WithTop ℕ∞} (hγ : ∀ j i, ContDiff ℝ k (L.edges j i).γInv) :
    ContDiff ℝ k L.eval :=
  L.toKANLayer.contDiff_eval fun j i ↦ (L.edges j i).contDiff_eval (hγ j i)

/-- Parameter count `inDim * outDim * (2 + M * (2 * N + 1))` of a `SincKANLayer`. -/
def paramCount {inDim outDim M N : ℕ} (_ : SincKANLayer inDim outDim M N) : ℕ :=
  inDim * outDim * (2 + M * (2 * N + 1))

/-- Defining formula for `SincKANLayer.paramCount`. -/
@[simp]
theorem paramCount_eq {inDim outDim M N : ℕ} (L : SincKANLayer inDim outDim M N) :
    L.paramCount = inDim * outDim * (2 + M * (2 * N + 1)) := rfl

end SincKANLayer

/-- Nonempty chain of dimension-compatible `SincKANLayer`s forming a multi-layer SincKAN. -/
inductive SincKANChain : ℕ → ℕ → Type
  /-- A single SincKAN layer `ℝ^m → ℝ^n`. -/
  | single {m n M N : ℕ} (layer : SincKANLayer m n M N) : SincKANChain m n
  /-- Prepending a SincKAN layer `head : ℝ^m → ℝ^k` before `tail : ℝ^k → ℝ^n`. -/
  | cons {m k n M N : ℕ} (head : SincKANLayer m k M N) (tail : SincKANChain k n) :
      SincKANChain m n

namespace SincKANChain

/-- Convert a `SincKANChain` to a `KANChain`. -/
noncomputable def toKANChain {m n : ℕ} : SincKANChain m n → KANChain m n
  | single L => KANChain.single L.toKANLayer
  | cons head tail => KANChain.cons head.toKANLayer tail.toKANChain

/-- Realization `ℝ^m → ℝ^n` of a `SincKANChain`. -/
noncomputable def realize {m n : ℕ} (c : SincKANChain m n) : (Fin m → ℝ) → (Fin n → ℝ) :=
  c.toKANChain.realize

/-- Single-layer realization of `SincKANChain`. -/
@[simp]
lemma realize_single {m n M N : ℕ} (L : SincKANLayer m n M N) (x : Fin m → ℝ) :
    (single L).realize x = L.eval x := rfl

/-- Cons realization of `SincKANChain`. -/
@[simp]
lemma realize_cons {m k n M N : ℕ} (head : SincKANLayer m k M N) (tail : SincKANChain k n)
    (x : Fin m → ℝ) :
    (cons head tail).realize x = tail.realize (head.eval x) := rfl

/-- Predicate asserting that every inverse coordinate map in a `SincKANChain` is `ContDiff ℝ k`.
-/
def HasContDiffCoord {m n : ℕ} (k : WithTop ℕ∞) : SincKANChain m n → Prop
  | single L => ∀ j i, ContDiff ℝ k (L.edges j i).γInv
  | cons head tail => (∀ j i, ContDiff ℝ k (head.edges j i).γInv) ∧ tail.HasContDiffCoord k

/-- If every inverse coordinate map in `c : SincKANChain m n` is `ContDiff ℝ k`, then
`c.realize` is `ContDiff ℝ k`. -/
theorem contDiff_realize {m n : ℕ} (c : SincKANChain m n) {k : WithTop ℕ∞}
    (hc : c.HasContDiffCoord k) :
    ContDiff ℝ k c.realize := by
  induction c with
  | single L => exact L.contDiff_eval hc
  | cons head tail ih => exact (ih hc.2).comp (head.contDiff_eval hc.1)

/-- Total parameter count of a `SincKANChain` with per-edge linear skip connections. -/
def paramCount {m n : ℕ} : SincKANChain m n → ℕ
  | single L => L.paramCount
  | cons head tail => head.paramCount + tail.paramCount

end SincKANChain

/-- Bundled Sinc Kolmogorov–Arnold network mapping `ℝ^inDim` to `ℝ^outDim`. -/
structure SincKANNetwork where
  /-- Input dimension. -/
  inDim : ℕ
  /-- Output dimension. -/
  outDim : ℕ
  /-- Chain of SincKAN layers. -/
  chain : SincKANChain inDim outDim

namespace SincKANNetwork

/-- Underlying `KANNetwork` of a `SincKANNetwork`. -/
noncomputable def toKANNetwork (Φ : SincKANNetwork) : KANNetwork :=
  ⟨Φ.inDim, Φ.outDim, Φ.chain.toKANChain⟩

/-- Realization `ℝ^Φ.inDim → ℝ^Φ.outDim` of a `SincKANNetwork`. -/
noncomputable def realize (Φ : SincKANNetwork) : (Fin Φ.inDim → ℝ) → (Fin Φ.outDim → ℝ) :=
  Φ.chain.realize

/-- Defining formula for `SincKANNetwork.realize`. -/
theorem realize_def (Φ : SincKANNetwork) : Φ.realize = Φ.chain.realize := rfl

/-- If every inverse coordinate map in `Φ.chain` is `ContDiff ℝ k`, then `Φ.realize` is
`ContDiff ℝ k`. -/
theorem contDiff_realize (Φ : SincKANNetwork) {k : WithTop ℕ∞}
    (hΦ : Φ.chain.HasContDiffCoord k) :
    ContDiff ℝ k Φ.realize :=
  Φ.chain.contDiff_realize hΦ

/-- Total parameter count of a `SincKANNetwork` with per-edge linear skip connections. -/
def paramCount (Φ : SincKANNetwork) : ℕ :=
  Φ.chain.paramCount

end SincKANNetwork

/-- Sample univariate `SincKANEdge 6 4` with inverse-decay step sizes and `tanhCoordMap`. -/
noncomputable def sampleSincKANEdge : SincKANEdge 6 4 where
  c₁ := 1
  c₂ := 0
  coeff := fun j i ↦ 1 / ((j.1 + 1 : ℝ) * ((i.1 : ℝ) + 1))
  step := fun j ↦ 1 / ((j.1 + 1 : ℝ) * 10)
  γInv := tanhCoordMap

/-- Concrete non-degenerate two-layer `SincKANNetwork` instance (`[2, 8, 1]`, `M = 6`, `N = 4`)
equipped with smooth `tanhCoordMap` coordinate maps. -/
noncomputable def sampleSincKANNetwork : SincKANNetwork where
  inDim := 2
  outDim := 1
  chain :=
    SincKANChain.cons (SincKANLayer.mk (inDim := 2) (outDim := 8) (fun _ _ ↦ sampleSincKANEdge))
      (SincKANChain.single
        (SincKANLayer.mk (inDim := 8) (outDim := 1) (fun _ _ ↦ sampleSincKANEdge)))

/-- `sampleSincKANNetwork` realizes a globally smooth (`ContDiff ℝ ⊤`) map `ℝ^2 → ℝ^1`. -/
theorem contDiff_sampleSincKANNetwork :
    ContDiff ℝ ⊤ sampleSincKANNetwork.realize := by
  dsimp only [sampleSincKANNetwork]
  exact SincKANChain.contDiff_realize _
    ⟨fun _ _ ↦ contDiff_tanhCoordMap, fun _ _ ↦ contDiff_tanhCoordMap⟩

end SincKANFull

end Papers.arxiv_2410_04096

end
