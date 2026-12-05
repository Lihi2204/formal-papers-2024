module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Forrest Laine, "Mathematical Program
   Networks", arXiv:2404.03767, https://arxiv.org/abs/2404.03767. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.FourierMotzkin
public import PaperLib.Optimization.VariationalAnalysis.PolyhedralOptimality
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2404_03767.Formulation
public import Papers.arxiv_2404_03767.ParametricOpt

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Polyhedral Solution Graphs and Equilibrium Sets of Quadratic Program Networks

Formalizes Section 4.2 (`dev.tex:203-310`) of Forrest Laine, *Mathematical Program Networks*
(`arXiv:2404.03767v2`), under standard Lean axioms:

- **Parametric convex QP solution graphs**: closed halfspaces `qpHalfspace`, partial gradients
  `partialGradX` (`Q x + R w + q`), dual-cone optimality, active-boundary conic-hull powerset
  unions, Minkowski–Weyl dual-cone halfspace representations, and
  `isPolyhedralUnion_parametricSolGraph_qp`.
- **Closure of mixed halfspace polyhedra**: `closure_iInter_halfspace_of_nonempty` and
  `closure_iInter_halfspace_of_interior_nonempty`.
- **Coordinate-split Euclidean isometry bridge**: `coordSplitL2` and `coordSplit` identifying
  `subvectorSolGraph` on `ℝ^n` with `parametricSolGraph` on `ℝ^{|I|} × ℝ^{|Iᶜ|}`.
- **Polyhedral-union closure of acyclic QPNs**: unconditional
  `MPN.IsQPN.isPolyhedralUnion_solutionGraph` and `MPN.IsQPN.isPolyhedralUnion_equilibriumSet`.

## Main declarations

- `Papers.arxiv_2404_03767.qpHalfspace`, `Papers.arxiv_2404_03767.partialGradX`,
  `Papers.arxiv_2404_03767.IsQuadraticFunc.exists_partialGradX_eq_affine`,
  `Papers.arxiv_2404_03767.IsQuadraticFunc.hasGradientAt_partialGradX`,
  `Papers.arxiv_2404_03767.parametricSolGraph_qp_eq_dualCone`,
  `Papers.arxiv_2404_03767.parametricSolGraph_qp_eq_biUnion_frontier`,
  `Papers.arxiv_2404_03767.exists_finset_mem_conicHull_iff_inner_nonneg`,
  `Papers.arxiv_2404_03767.exists_parametricSolGraph_qp_eq_biUnion_hrep`,
  `Papers.arxiv_2404_03767.isPolyhedralUnion_parametricSolGraph_qp`.
- `Papers.arxiv_2404_03767.closure_iInter_halfspace_of_nonempty`,
  `Papers.arxiv_2404_03767.closure_iInter_halfspace_of_interior_nonempty`,
  `Papers.arxiv_2404_03767.coordSplitL2`, `Papers.arxiv_2404_03767.coordSplit`,
  `Papers.arxiv_2404_03767.subvectorSolGraph_eq_preimage_parametricSolGraph`,
  `Papers.arxiv_2404_03767.isPolyhedralUnion_subvectorSolGraph_of_isQuadraticFunc`,
  `Papers.arxiv_2404_03767.MPN.IsQPN.isPolyhedralUnion_solutionGraph`,
  `Papers.arxiv_2404_03767.MPN.IsQPN.isPolyhedralUnion_equilibriumSet`.

## Source correspondence

- `dev.tex:207-278`: `qpHalfspace`, `partialGradX`,
  `parametricSolGraph_qp_eq_dualCone`, `parametricSolGraph_qp_eq_biUnion_frontier`,
  `exists_finset_mem_conicHull_iff_inner_nonneg`, `exists_parametricSolGraph_qp_eq_biUnion_hrep`,
  `isPolyhedralUnion_parametricSolGraph_qp`.
- `dev.tex:280-288`: `closure_iInter_halfspace_of_nonempty`,
  `closure_iInter_halfspace_of_interior_nonempty`.
- `dev.tex:290-308`:
  `MPN.IsQPN.isPolyhedralUnion_solutionGraph`, `MPN.IsQPN.isPolyhedralUnion_equilibriumSet`.

## Formalization Notes

All theorem statements in Section 4.2 hold unconditionally; `\label{lemma:QPN_sol}` (`dev.tex:300`)
is proved unconditionally via `parametricSolGraph_biUnion_eq_of_isMixedPolyhedron` and
`sliceClosureDomain` from `ParametricOpt`.
-/

public section

namespace Papers.arxiv_2404_03767

open Filter Set Topology
open scoped RealInnerProductSpace

/-! ### 1. Parametric convex QP solution graphs -/

section ParametricQP

variable {n m l : ℕ}

/-- Closed parametric halfspace `H = {(x, w) ∈ ℝ^n × ℝ^m | c ≤ ⟪x, a⟫ + ⟪w, b⟫}`. -/
def qpHalfspace (a : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m)) (c : ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  {p | c ≤ ⟪p.1, a⟫ + ⟪p.2, b⟫}

theorem qpHalfspace_def (a : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m)) (c : ℝ) :
    qpHalfspace a b c = {p | c ≤ ⟪p.1, a⟫ + ⟪p.2, b⟫} := by rfl

@[simp, grind =]
theorem mem_qpHalfspace_iff {a : EuclideanSpace ℝ (Fin n)} {b : EuclideanSpace ℝ (Fin m)}
    {c : ℝ} {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)} :
    p ∈ qpHalfspace a b c ↔ c ≤ ⟪p.1, a⟫ + ⟪p.2, b⟫ := by rfl

/-- Every closed parametric halfspace `qpHalfspace a b c` is a closed convex polyhedron. -/
theorem isConvexPolyhedron_qpHalfspace (a : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (c : ℝ) :
    TauCeti.IsConvexPolyhedron (qpHalfspace a b c) := by
  let Ex := EuclideanSpace ℝ (Fin n); let Ew := EuclideanSpace ℝ (Fin m)
  let g : (Ex × Ew) →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ (Ex × Ew) c -
    ((innerSL ℝ a).comp (ContinuousLinearMap.fst ℝ Ex Ew) +
      (innerSL ℝ b).comp (ContinuousLinearMap.snd ℝ Ex Ew)).toContinuousAffineMap
  have heq : qpHalfspace a b c = {p | g p ≤ 0} := by
    ext p; change c ≤ ⟪p.1, a⟫ + ⟪p.2, b⟫ ↔ g p ≤ 0; simp [g, real_inner_comm]
  exact heq ▸ TauCeti.isConvexPolyhedron_setOf_le g

private theorem isConvexPolyhedron_iInter_finite {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [Finite ι] (P : ι → Set E)
    (hP : ∀ i, TauCeti.IsConvexPolyhedron (P i)) :
    TauCeti.IsConvexPolyhedron (⋂ i, P i) := by
  choose k g hg using fun i ↦ TauCeti.isConvexPolyhedron_iff.mp (hP i)
  have heq : (⋂ i, P i) = {x : E | ∀ p : (Σ i : ι, Fin (k i)), g p.1 p.2 x ≤ 0} := by
    ext x; simp [hg, Sigma.forall]
  exact heq ▸ TauCeti.isConvexPolyhedron_setOf_forall fun p : (Σ i : ι, Fin (k i)) ↦ g p.1 p.2

/-- When `(a, b) = 0`, the boundary `frontier (qpHalfspace a b c)` is empty. -/
theorem frontier_qpHalfspace_zero (c : ℝ) :
    frontier (qpHalfspace (0 : EuclideanSpace ℝ (Fin n)) (0 : EuclideanSpace ℝ (Fin m)) c) = ∅ := by
  by_cases hc : c ≤ 0
  · rw [show qpHalfspace (0 : EuclideanSpace ℝ (Fin n)) (0 : EuclideanSpace ℝ (Fin m)) c =
      Set.univ by ext p; simp [hc], frontier_univ]
  · rw [show qpHalfspace (0 : EuclideanSpace ℝ (Fin n)) (0 : EuclideanSpace ℝ (Fin m)) c = ∅ by
      ext p; simp [hc], frontier_empty]

/-- When `(a, b) ≠ 0`, `frontier (qpHalfspace a b c) = {(x, w) | ⟪x, a⟫ + ⟪w, b⟫ = c}`. -/
theorem frontier_qpHalfspace_of_ne_zero {a : EuclideanSpace ℝ (Fin n)}
    {b : EuclideanSpace ℝ (Fin m)} (hab : (a, b) ≠ 0) (c : ℝ) :
    frontier (qpHalfspace a b c) = {p | ⟪p.1, a⟫ + ⟪p.2, b⟫ = c} := by
  have hcl := (isConvexPolyhedron_qpHalfspace a b c).isClosed.closure_eq
  have hint : interior (qpHalfspace a b c) = {p | c < ⟪p.1, a⟫ + ⟪p.2, b⟫} := by
    refine Subset.antisymm (fun p hp ↦ show c < ⟪p.1, a⟫ + ⟪p.2, b⟫ from
      lt_of_le_of_ne (interior_subset hp) fun heq ↦ ?_)
      (interior_maximal (fun _ (hp : c < _) ↦ mem_qpHalfspace_iff.mpr hp.le)
        (isOpen_lt continuous_const
          ((continuous_fst.inner continuous_const).add (continuous_snd.inner continuous_const))))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
    have hnorm : 0 < ‖(a, b)‖ := norm_pos_iff.mpr hab
    have hsq : 0 < ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
      by_contra hle0; push Not at hle0
      exact hab (Prod.ext (norm_eq_zero.mp (by nlinarith [norm_nonneg a, sq_nonneg ‖b‖]))
        (norm_eq_zero.mp (by nlinarith [norm_nonneg b, sq_nonneg ‖a‖])))
    let δ : ℝ := (r / 2) / ‖(a, b)‖
    have hδ : 0 < δ := div_pos (half_pos hr) hnorm
    have hq : p - δ • (a, b) ∈ qpHalfspace a b c := hball <| by
      rw [Metric.mem_ball, dist_eq_norm, show p - δ • (a, b) - p = -(δ • (a, b)) by simp,
        norm_neg, norm_smul, Real.norm_of_nonneg hδ.le, div_mul_cancel₀ _ hnorm.ne']; linarith
    rw [mem_qpHalfspace_iff] at hq
    have hval : ⟪(p - δ • (a, b)).1, a⟫ + ⟪(p - δ • (a, b)).2, b⟫ =
        (⟪p.1, a⟫ + ⟪p.2, b⟫) - δ * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
    nlinarith [heq]
  rw [frontier, hcl, hint]; ext p
  simp only [Set.mem_sdiff, mem_qpHalfspace_iff, mem_ofPred_eq, not_lt]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- Partial `x`-gradient `∇_x f(x, w)` of `f : ℝ^n × ℝ^m → ℝ` at `p = (x, w)`. -/
noncomputable def partialGradX (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  gradient (fun y ↦ f (y, p.2)) p.1

theorem partialGradX_def (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ) :
    partialGradX f = fun p ↦ gradient (fun y ↦ f (y, p.2)) p.1 := by rfl

@[simp, grind =]
theorem partialGradX_apply (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    partialGradX f p = gradient (fun y ↦ f (y, p.2)) p.1 := by rfl

/-- Block affine gradient formula `∇_x f(x, w) = Q x + R w + q` for any quadratic function `f` on
`WithLp 2 (ℝ^n × ℝ^m)`. -/
theorem IsQuadraticFunc.exists_partialGradX_eq_affine
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : IsQuadraticFunc fun p : WithLp 2 _ ↦ f p.ofLp) :
    ∃ (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
      (R : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
      (q : EuclideanSpace ℝ (Fin n)),
      (∀ u v, ⟪Q u, v⟫ = ⟪u, Q v⟫) ∧
      (∀ x w, HasGradientAt (fun y ↦ f (y, w)) (Q x + R w + q) x) ∧
      ∀ p, partialGradX f p = Q p.1 + R p.2 + q := by
  let Ex := EuclideanSpace ℝ (Fin n); let Ew := EuclideanSpace ℝ (Fin m)
  let Ep := WithLp 2 (Ex × Ew)
  obtain ⟨Qp, qp, cp, hQp, hfeq⟩ := isQuadraticFunc_iff.mp hf
  let eLp : Ep ≃L[ℝ] Ex × Ew := WithLp.prodContinuousLinearEquiv 2 ℝ Ex Ew
  let inlL : Ex →L[ℝ] Ep := eLp.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ Ex Ew)
  let inrL : Ew →L[ℝ] Ep := eLp.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ Ex Ew)
  let fstL : Ep →L[ℝ] Ex := WithLp.fstL 2 ℝ Ex Ew
  let Q : Ex →L[ℝ] Ex := fstL.comp (Qp.comp inlL)
  let R : Ew →L[ℝ] Ex := fstL.comp (Qp.comp inrL)
  let q : Ex := qp.ofLp.1
  have hinl : ∀ (u : Ex) (z : Ep), ⟪inlL u, z⟫ = ⟪u, fstL z⟫ := fun u z ↦ by
    rw [WithLp.prod_inner_apply]; change ⟪u, z.ofLp.1⟫ + ⟪(0 : Ew), z.ofLp.2⟫ = ⟪u, z.ofLp.1⟫; simp
  have hQ_symm : ∀ u v : Ex, ⟪Q u, v⟫ = ⟪u, Q v⟫ := fun u v ↦ by
    change ⟪fstL (Qp (inlL u)), v⟫ = ⟪u, fstL (Qp (inlL v))⟫
    rw [real_inner_comm v, ← hinl v (Qp (inlL u)), ← hQp (inlL v) (inlL u),
      real_inner_comm (inlL u), hinl u (Qp (inlL v))]
  have hgrad : ∀ (x : Ex) (w : Ew), HasGradientAt (fun y ↦ f (y, w)) (Q x + R w + q) x := by
    intro x w
    have hF : HasFDerivAt (fun z : Ep ↦ f z.ofLp)
        ((InnerProductSpace.toDual ℝ Ep) (Qp (inlL x + inrL w) + qp)) (inlL x + inrL w) := by
      rw [show (fun z : Ep ↦ f z.ofLp) = fun z ↦ (1 / 2 : ℝ) * ⟪z, Qp z⟫ + ⟪qp, z⟫ + cp from
        funext hfeq]
      exact hasGradientAt_iff_hasFDerivAt.mp (IsQuadraticFunc.hasGradientAt hQp (inlL x + inrL w))
    have hcomp := hF.comp x (inlL.hasFDerivAt.add_const (inrL w))
    have hfun : (fun z : Ep ↦ f z.ofLp) ∘ (fun y : Ex ↦ inlL y + inrL w) = fun y ↦ f (y, w) := by
      ext y; dsimp only [Function.comp_apply]
      have hyw : inlL y + inrL w = eLp.symm (y, w) := by
        change eLp.symm (y, 0) + eLp.symm (0, w) = eLp.symm (y, w); rw [← map_add]; simp
      rw [hyw]; rfl
    rw [hfun] at hcomp
    refine hasGradientAt_iff_hasFDerivAt.mpr (hcomp.congr_fderiv ?_)
    ext v; simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
    rw [real_inner_comm, hinl, map_add, map_add, real_inner_comm]; rfl
  exact ⟨Q, R, q, hQ_symm, hgrad, fun p ↦ (hgrad p.1 p.2).gradient⟩

/-- Every quadratic function on `WithLp 2 (ℝ^n × ℝ^m)` has slice gradient `partialGradX f (x, w)`
at `x` for each parameter `w`. -/
theorem IsQuadraticFunc.hasGradientAt_partialGradX
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : IsQuadraticFunc fun p : WithLp 2 _ ↦ f p.ofLp)
    (x : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (fun y ↦ f (y, w)) (partialGradX f (x, w)) x := by
  obtain ⟨Q, R, q, _, hgrad, hfg⟩ := hf.exists_partialGradX_eq_affine
  exact hfg (x, w) ▸ hgrad x w

/-- For a quadratic function `f`, `partialGradX f` coincides with a continuous affine map. -/
theorem IsQuadraticFunc.exists_continuousAffineMap_partialGradX
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : IsQuadraticFunc fun p : WithLp 2 _ ↦ f p.ofLp) :
    ∃ A : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →ᴬ[ℝ] EuclideanSpace ℝ (Fin n),
      partialGradX f = ⇑A := by
  obtain ⟨Q, R, q, _, _, hfg⟩ := hf.exists_partialGradX_eq_affine
  let Ex := EuclideanSpace ℝ (Fin n); let Ew := EuclideanSpace ℝ (Fin m)
  exact ⟨(Q.comp (ContinuousLinearMap.fst ℝ Ex Ew) +
      R.comp (ContinuousLinearMap.snd ℝ Ex Ew)).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (Ex × Ew) q, funext fun p ↦ by rw [hfg p]; rfl⟩

private theorem subgradient_of_convexOn_hasGradientAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {g : E → ℝ} {x y g' : E}
    (hconv : ConvexOn ℝ Set.univ g) (hgrad : HasGradientAt g g' x) :
    g x + ⟪g', y - x⟫ ≤ g y := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
  have hderiv : HasDerivAt (g ∘ fun t : ℝ ↦ x + t • (y - x)) ⟪g', y - x⟫ 0 := by
    have hfderiv : HasFDerivAt g ((InnerProductSpace.toDual ℝ E) g') (x + (0 : ℝ) • (y - x)) := by
      simpa using hasGradientAt_iff_hasFDerivAt.mp hgrad
    simpa [InnerProductSpace.toDual_apply_apply] using hfderiv.comp_hasDerivAt (0 : ℝ) hline
  have hslope : Tendsto (fun t : ℝ ↦ (g (x + t • (y - x)) - g x) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪g', y - x⟫) := by
    refine ((hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ ht ↦ ne_of_gt ht)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _; simp [slope_def_field]
  have hle : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (g (x + t • (y - x)) - g x) / t ≤ g y - g x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
    have hc := hconv.2 (mem_univ x) (mem_univ y) (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    rw [show (1 - t) • x + t • y = x + t • (y - x) by rw [sub_smul, one_smul, smul_sub]; abel,
      smul_eq_mul, smul_eq_mul] at hc
    rw [div_le_iff₀ ht0]; linarith
  linarith [le_of_tendsto hslope hle]

/-- First-order dual-cone optimality characterization of the parametric convex QP solution graph
via secant directions `slice C w - x`. -/
theorem parametricSolGraph_qp_eq_dualCone
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : IsQuadraticFunc fun p : WithLp 2 _ ↦ f p.ofLp)
    (hconv : ∀ w, ConvexOn ℝ Set.univ (fun x ↦ f (x, w)))
    (a : Fin l → EuclideanSpace ℝ (Fin n)) (b : Fin l → EuclideanSpace ℝ (Fin m)) (c : Fin l → ℝ) :
    parametricSolGraph f (⋂ i : Fin l, qpHalfspace (a i) (b i) (c i)) =
      {p | p ∈ ⋂ i : Fin l, qpHalfspace (a i) (b i) (c i) ∧
        partialGradX f p ∈
          dualCone {d | ∃ y ∈ slice (⋂ i : Fin l, qpHalfspace (a i) (b i) (c i)) p.2,
            d = y - p.1}} := by
  let C := ⋂ i : Fin l, qpHalfspace (a i) (b i) (c i)
  have hC : TauCeti.IsConvexPolyhedron C :=
    isConvexPolyhedron_iInter_finite _ fun i ↦ isConvexPolyhedron_qpHalfspace (a i) (b i) (c i)
  have hslice : ∀ w, Convex ℝ (slice C w) := fun w x hx y hy u v hu hv huv ↦ by
    rw [mem_slice_iff] at hx hy ⊢
    simpa [Prod.smul_mk, Prod.mk_add_mk, ← add_smul, huv] using hC.convex hx hy hu hv huv
  ext p; simp only [mem_parametricSolGraph_iff, mem_ofPred_eq, mem_dualCone_iff]
  refine ⟨fun ⟨hpC, ε, hε, hopt⟩ ↦ ⟨hpC, fun d hd ↦ ?_⟩, fun ⟨hpC, hdual⟩ ↦ ?_⟩
  · rcases hd with ⟨y, hy, rfl⟩
    have hloc : IsLocalMinOn (fun z ↦ f (z, p.2)) (slice C p.2) p.1 := by
      rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
      filter_upwards [Metric.ball_mem_nhds p.1 hε] with z hz hzC
      exact hopt z (by simpa [Metric.mem_ball, dist_eq_norm] using hz) hzC
    exact VariationalAnalysis.inner_grad_nonneg_of_isLocalMinOn_feasibleDirCone
      (mem_slice_iff.mpr hpC) (hslice p.2) hloc (hf.hasGradientAt_partialGradX p.1 p.2)
      (y - p.1) (VariationalAnalysis.sub_mem_feasibleDirCone hy)
  · refine ⟨hpC, 1, zero_lt_one, fun y _ hyC ↦ ?_⟩
    linarith [hdual (y - p.1) ⟨y, hyC, rfl⟩, subgradient_of_convexOn_hasGradientAt (hconv p.2)
      (hf.hasGradientAt_partialGradX p.1 p.2) (y := y)]

/-- Active-boundary conic-hull powerset decomposition of the solution graph of a parametric convex
quadratic program. -/
theorem parametricSolGraph_qp_eq_biUnion_frontier
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : IsQuadraticFunc fun p : WithLp 2 _ ↦ f p.ofLp)
    (hconv : ∀ w, ConvexOn ℝ Set.univ (fun x ↦ f (x, w)))
    (a : Fin l → EuclideanSpace ℝ (Fin n)) (b : Fin l → EuclideanSpace ℝ (Fin m)) (c : Fin l → ℝ) :
    parametricSolGraph f (⋂ i : Fin l, qpHalfspace (a i) (b i) (c i)) =
      ⋃ L ∈ (Finset.univ : Finset (Fin l)).powerset,
        {p | p ∈ (⋂ i : Fin l, qpHalfspace (a i) (b i) (c i)) ∧
          (∀ i ∈ L, p ∈ frontier (qpHalfspace (a i) (b i) (c i))) ∧
          partialGradX f p ∈ conicHull L a} := by
  classical
  let C := ⋂ i : Fin l, qpHalfspace (a i) (b i) (c i)
  ext p; simp only [mem_iUnion, Finset.mem_powerset, mem_ofPred_eq, mem_conicHull_iff]
  constructor
  · intro hp
    obtain ⟨hpC, ε, hε, hopt⟩ := mem_parametricSolGraph_iff.mp hp
    have hslice_eq : Set.univ ∩ {x : EuclideanSpace ℝ (Fin n) |
        ∀ i : Fin l, (c i - ⟪p.2, b i⟫) - ⟪a i, x⟫ ≤ 0} = slice C p.2 := by
      ext x; simp only [C, mem_inter_iff, mem_univ, true_and, mem_ofPred_eq, mem_slice_iff,
        mem_iInter, mem_qpHalfspace_iff]
      refine forall_congr' fun i ↦ ?_; rw [real_inner_comm x (a i)]
      constructor <;> intro h <;> linarith
    have hx₀ : p.1 ∈ Set.univ ∩ {x : EuclideanSpace ℝ (Fin n) |
        ∀ i : Fin l, (c i - ⟪p.2, b i⟫) - ⟪a i, x⟫ ≤ 0} := by rwa [hslice_eq, mem_slice_iff]
    have hmin : IsLocalMinOn (fun y ↦ f (y, p.2))
        (Set.univ ∩ {x : EuclideanSpace ℝ (Fin n) |
          ∀ i : Fin l, (c i - ⟪p.2, b i⟫) - ⟪a i, x⟫ ≤ 0}) p.1 := by
      rw [hslice_eq, IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
      filter_upwards [Metric.ball_mem_nhds p.1 hε] with z hz hzC
      exact hopt z (by simpa [Metric.mem_ball, dist_eq_norm] using hz) hzC
    obtain ⟨t, ht_nn, ht_comp, hvi, _⟩ :=
      VariationalAnalysis.exists_kkt_multipliers_of_isLocalMinOn_polyhedron_sub
        TauCeti.isConvexPolyhedron_univ a (fun i ↦ c i - ⟪p.2, b i⟫) hx₀ hmin
        (hf.hasGradientAt_partialGradX p.1 p.2)
    have hgrad_eq : partialGradX f p = ∑ i : Fin l, t i • a i := by
      let v := partialGradX f p - ∑ i : Fin l, t i • a i
      have hv := hvi (p.1 - v) (mem_univ _)
      rw [show p.1 - v - p.1 = -v by abel, inner_neg_right, real_inner_self_eq_norm_sq] at hv
      exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg v]))
    let L := Finset.univ.filter fun i : Fin l ↦ ⟪p.1, a i⟫ + ⟪p.2, b i⟫ = c i ∧ a i ≠ 0
    refine ⟨L, Finset.subset_univ L, hpC, fun i hi ↦ ?_, t, fun i _ ↦ ht_nn i, ?_⟩
    · obtain ⟨heq, hai⟩ := (Finset.mem_filter.mp hi).2
      rw [frontier_qpHalfspace_of_ne_zero (fun h0 ↦ hai (congrArg Prod.fst h0)) (c i)]; exact heq
    · rw [hgrad_eq, ← Finset.sum_subset (Finset.subset_univ L)]
      intro i _ hiL
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_ne_iff] at hiL
      rcases hiL with hne | ha0
      · have hne' : (c i - ⟪p.2, b i⟫) - ⟪a i, p.1⟫ ≠ 0 := by
          rw [real_inner_comm p.1 (a i)]; intro h0; exact hne (by linarith)
        simp [(mul_eq_zero.mp (ht_comp i)).resolve_right hne']
      · simp [ha0]
  · rintro ⟨L, _, hpC, hfront, t, ht_nn, hgrad_eq⟩
    rw [parametricSolGraph_qp_eq_dualCone hf hconv a b c]
    refine ⟨hpC, mem_dualCone_iff.mpr fun d hd ↦ ?_⟩
    rcases hd with ⟨y, hyC, rfl⟩
    rw [hgrad_eq, sum_inner]; refine Finset.sum_nonneg fun i hi ↦ ?_
    rw [real_inner_smul_left]
    by_cases hab : (a i, b i) = 0
    · simp [(Prod.mk_eq_zero.mp hab).1]
    · have hp_front := hfront i hi
      rw [frontier_qpHalfspace_of_ne_zero hab (c i), mem_ofPred_eq] at hp_front
      have hy_hi : c i ≤ ⟪y, a i⟫ + ⟪p.2, b i⟫ := mem_iInter.mp (mem_slice_iff.mp hyC) i
      have hdiff : 0 ≤ ⟪a i, y - p.1⟫ := by
        rw [inner_sub_right, real_inner_comm y (a i), real_inner_comm p.1 (a i)]; linarith
      exact mul_nonneg (ht_nn i hi) hdiff

private theorem conicHull_eq_pointedCone_hull {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (L : Finset ι) (a : ι → E) :
    conicHull L a = (PointedCone.hull ℝ (a '' (L : Set ι)) : Set E) := by
  classical
  ext v; rw [mem_conicHull_iff]; refine ⟨?_, fun hv ↦ ?_⟩
  · rintro ⟨t, ht, rfl⟩
    exact Submodule.sum_mem (PointedCone.hull ℝ (a '' (L : Set ι))) fun i hi ↦
      PointedCone.smul_mem _ (ht i hi) (PointedCone.subset_hull ⟨i, hi, rfl⟩)
  · change v ∈ Submodule.span (Nonneg ℝ) (a '' (L : Set ι)) at hv
    refine Submodule.span_induction
      (p := fun v _ ↦ ∃ t : ι → ℝ, (∀ i ∈ L, 0 ≤ t i) ∧ v = ∑ i ∈ L, t i • a i) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨i, hi, rfl⟩
      exact ⟨fun j ↦ if j = i then 1 else 0, fun _ _ ↦ by dsimp only; split_ifs <;> norm_num,
        by simp [Finset.mem_coe.mp hi]⟩
    · exact mem_conicHull_iff.mp (zero_mem_conicHull L a)
    · rintro _ _ _ _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, rfl⟩
      exact ⟨fun i ↦ t₁ i + t₂ i, fun i hi ↦ add_nonneg (ht₁ i hi) (ht₂ i hi),
        by simp [add_smul, Finset.sum_add_distrib]⟩
    · rintro r _ _ ⟨t, ht, rfl⟩
      exact ⟨fun i ↦ (r : ℝ) * t i, fun i hi ↦ mul_nonneg r.2 (ht i hi),
        by simp [Nonneg.coe_smul, mul_smul, Finset.smul_sum]⟩

/-- Minkowski–Weyl dual-cone halfspace representation of a finitely generated conic hull. -/
theorem exists_finset_mem_conicHull_iff_inner_nonneg {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L : Finset ι) (a : ι → E) :
    ∃ Y : Finset E, ∀ g : E, g ∈ conicHull L a ↔ ∀ y ∈ Y, 0 ≤ ⟪g, y⟫ := by
  classical
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨s, hs⟩ := (Submodule.fg_span (L.finite_toSet.image a) :
    (PointedCone.hull ℝ (a '' (L : Set ι))).FG).cone_dualFG
  let toVec : Module.Dual ℝ E → E :=
    fun φ ↦ (InnerProductSpace.toDual ℝ E).symm φ.toContinuousLinearMap
  refine ⟨s.image toVec, fun g ↦ ?_⟩
  rw [conicHull_eq_pointedCone_hull, PointedCone.hull, SetLike.mem_coe, ← hs, PointedCone.mem_dual]
  simp only [Finset.mem_coe, LinearMap.id_apply, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine forall_congr' fun φ ↦ imp_congr_right fun _ ↦ ?_
  have h1 : (InnerProductSpace.toDual ℝ E) (toVec φ) g = φ g := by simp [toVec]
  rw [InnerProductSpace.toDual_apply_apply, real_inner_comm] at h1; rw [← h1]

/-- Halfspace representation of the parametric convex QP solution graph via dual-cone generators
`Y L` and adjoint gradient operators. -/
theorem exists_parametricSolGraph_qp_eq_biUnion_hrep
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : IsQuadraticFunc fun p : WithLp 2 _ ↦ f p.ofLp)
    (hconv : ∀ w, ConvexOn ℝ Set.univ (fun x ↦ f (x, w)))
    (a : Fin l → EuclideanSpace ℝ (Fin n)) (b : Fin l → EuclideanSpace ℝ (Fin m)) (c : Fin l → ℝ) :
    ∃ (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
      (R : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n))
      (q : EuclideanSpace ℝ (Fin n))
      (Y : Finset (Fin l) → Finset (EuclideanSpace ℝ (Fin n))),
      parametricSolGraph f (⋂ i : Fin l, qpHalfspace (a i) (b i) (c i)) =
        ⋃ L ∈ (Finset.univ : Finset (Fin l)).powerset,
          {p | p ∈ (⋂ i : Fin l, qpHalfspace (a i) (b i) (c i)) ∧
            (∀ i ∈ L, ⟪p.1, a i⟫ + ⟪p.2, b i⟫ = c i) ∧
            (∀ y ∈ Y L, -⟪q, y⟫ ≤ ⟪p.1, ContinuousLinearMap.adjoint Q y⟫ +
              ⟪p.2, ContinuousLinearMap.adjoint R y⟫)} := by
  obtain ⟨Q, R, q, _, _, hfg⟩ := hf.exists_partialGradX_eq_affine
  choose Y hY using fun L : Finset (Fin l) ↦ exists_finset_mem_conicHull_iff_inner_nonneg L a
  refine ⟨Q, R, q, Y, Subset.antisymm ?_ ?_⟩
  · rw [parametricSolGraph_qp_eq_biUnion_frontier hf hconv a b c]
    intro p hp; simp only [mem_iUnion, Finset.mem_powerset, mem_ofPred_eq] at hp ⊢
    rcases hp with ⟨L, hL, hpC, hfront, hconi⟩
    refine ⟨L, hL, hpC, fun i hi ↦ ?_, fun y hy ↦ ?_⟩
    · by_cases hab : (a i, b i) = 0
      · have hmem := hfront i hi
        rw [(Prod.mk_eq_zero.mp hab).1, (Prod.mk_eq_zero.mp hab).2, frontier_qpHalfspace_zero]
          at hmem
        exact False.elim hmem
      · have hmem := hfront i hi
        rwa [frontier_qpHalfspace_of_ne_zero hab (c i), mem_ofPred_eq] at hmem
    · rw [hfg p, hY L] at hconi; have h0 := hconi y hy
      rw [inner_add_left, inner_add_left, ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.adjoint_inner_right] at h0; linarith
  · rw [parametricSolGraph_qp_eq_dualCone hf hconv a b c]
    intro p hp; simp only [mem_iUnion, Finset.mem_powerset, mem_ofPred_eq] at hp
    rcases hp with ⟨L, _, hpC, hact, hineq⟩
    have hconi : partialGradX f p ∈ conicHull L a := by
      rw [hfg p, hY L]; intro y hy; have h0 := hineq y hy
      rw [inner_add_left, inner_add_left, ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.adjoint_inner_right]; linarith
    obtain ⟨t, ht, hsum⟩ := mem_conicHull_iff.mp hconi
    refine ⟨hpC, mem_dualCone_iff.mpr fun d hd ↦ ?_⟩
    rcases hd with ⟨y, hyC, rfl⟩
    rw [hsum, sum_inner]; refine Finset.sum_nonneg fun i hi ↦ ?_
    have hy_hi : c i ≤ ⟪y, a i⟫ + ⟪p.2, b i⟫ := mem_iInter.mp (mem_slice_iff.mp hyC) i
    rw [real_inner_smul_left, inner_sub_right, real_inner_comm y (a i), real_inner_comm p.1 (a i)]
    exact mul_nonneg (ht i hi) (by linarith [hact i hi])

/-- For any closed convex polyhedron `C ⊆ ℝ^n × ℝ^m` and quadratic function `f` convex in `x` for
every `w`, `parametricSolGraph f C` satisfies `Convex.IsPolyhedralUnion`. -/
theorem isPolyhedralUnion_parametricSolGraph_qp
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hf : IsQuadraticFunc fun p : WithLp 2 _ ↦ f p.ofLp)
    (hconv : ∀ w, ConvexOn ℝ Set.univ (fun x ↦ f (x, w)))
    (hC : TauCeti.IsConvexPolyhedron C) :
    Convex.IsPolyhedralUnion (parametricSolGraph f C) := by
  classical
  let Ex := EuclideanSpace ℝ (Fin n); let Ew := EuclideanSpace ℝ (Fin m)
  obtain ⟨k, g, rfl⟩ := TauCeti.isConvexPolyhedron_iff.mp hC
  let a : Fin k → Ex := fun i ↦ -(InnerProductSpace.toDual ℝ Ex).symm
    ((g i).contLinear.comp (ContinuousLinearMap.inl ℝ Ex Ew))
  let b : Fin k → Ew := fun i ↦ -(InnerProductSpace.toDual ℝ Ew).symm
    ((g i).contLinear.comp (ContinuousLinearMap.inr ℝ Ex Ew))
  let c : Fin k → ℝ := fun i ↦ g i 0
  have hC_eq : {p : Ex × Ew | ∀ i : Fin k, g i p ≤ 0} =
      ⋂ i : Fin k, qpHalfspace (a i) (b i) (c i) := by
    ext ⟨x, w⟩; simp only [mem_ofPred_eq, mem_iInter]; refine forall_congr' fun i ↦ ?_
    rw [mem_qpHalfspace_iff]
    have hlin : g i (x, w) = (g i).contLinear (x, w) + c i := by
      have hv : (x, w) = (x, w) +ᵥ (0 : Ex × Ew) := by simp
      conv_lhs => rw [hv]
      simpa [c, vadd_eq_add] using (g i).toAffineMap.map_vadd 0 (x, w)
    have hsplit : (g i).contLinear (x, w) =
        (g i).contLinear (ContinuousLinearMap.inl ℝ Ex Ew x) +
          (g i).contLinear (ContinuousLinearMap.inr ℝ Ex Ew w) := by
      rw [← map_add]; congr 1; ext <;> simp
    have hx : ⟪x, a i⟫ = -(g i).contLinear (ContinuousLinearMap.inl ℝ Ex Ew x) := by
      rw [real_inner_comm]; simp [a, InnerProductSpace.toDual_symm_apply]
    have hw : ⟪w, b i⟫ = -(g i).contLinear (ContinuousLinearMap.inr ℝ Ex Ew w) := by
      rw [real_inner_comm]; simp [b, InnerProductSpace.toDual_symm_apply]
    rw [hlin, hsplit]; constructor <;> intro h <;> linarith
  rw [hC_eq]
  obtain ⟨Q, R, q, Y, hhrep⟩ := exists_parametricSolGraph_qp_eq_biUnion_hrep hf hconv a b c
  let piece : Finset (Fin k) → Set (Ex × Ew) := fun L ↦
    {p | p ∈ (⋂ i : Fin k, qpHalfspace (a i) (b i) (c i)) ∧
      (∀ i ∈ L, ⟪p.1, a i⟫ + ⟪p.2, b i⟫ = c i) ∧
      (∀ y ∈ Y L, -⟪q, y⟫ ≤
        ⟪p.1, ContinuousLinearMap.adjoint Q y⟫ + ⟪p.2, ContinuousLinearMap.adjoint R y⟫)}
  have hpiece : ∀ L : Finset (Fin k), TauCeti.IsConvexPolyhedron (piece L) := fun L ↦ by
    have heq : piece L = (⋂ i : Fin k, qpHalfspace (a i) (b i) (c i)) ∩
        ((⋂ i : L, qpHalfspace (-a i.1) (-b i.1) (-c i.1)) ∩
          (⋂ y : Y L, qpHalfspace (ContinuousLinearMap.adjoint Q y.1)
            (ContinuousLinearMap.adjoint R y.1) (-⟪q, y.1⟫))) := by
      ext p; simp only [piece, mem_ofPred_eq, mem_inter_iff, mem_iInter, Subtype.forall]
      refine ⟨fun ⟨hp1, hp2, hp3⟩ ↦ ⟨hp1, fun i hi ↦ ?_, hp3⟩,
        fun ⟨hp1, hp2, hp3⟩ ↦ ⟨hp1, fun i hi ↦ ?_, hp3⟩⟩
      · rw [mem_qpHalfspace_iff, inner_neg_right p.1 (a i), inner_neg_right p.2 (b i)]
        linarith [hp2 i hi]
      · have h1 := mem_qpHalfspace_iff.mp (hp1 i); have h2 := mem_qpHalfspace_iff.mp (hp2 i hi)
        rw [inner_neg_right p.1 (a i), inner_neg_right p.2 (b i)] at h2; linarith
    rw [heq]
    exact (isConvexPolyhedron_iInter_finite _ fun i ↦ isConvexPolyhedron_qpHalfspace _ _ _).inter
      ((isConvexPolyhedron_iInter_finite _ fun _ ↦ isConvexPolyhedron_qpHalfspace _ _ _).inter
        (isConvexPolyhedron_iInter_finite _ fun _ ↦ isConvexPolyhedron_qpHalfspace _ _ _))
  rw [hhrep, show (⋃ L ∈ (Finset.univ : Finset (Fin k)).powerset, piece L) =
    ⋃ L : Finset (Fin k), piece L by ext p; simp]
  exact Convex.isPolyhedralUnion_iUnion _ fun L ↦
    Convex.IsMixedPolyhedron.of_isConvexPolyhedron (hpiece L)

end ParametricQP

/-! ### 2. Closure of mixed halfspace polyhedra -/

section PolyhedronClosure

variable {n m : ℕ}

private theorem closure_iInter_halfspace_eq_ge {k : ℕ} (a : Fin k → EuclideanSpace ℝ (Fin n))
    (b : Fin k → ℝ) (strict : Fin k → Bool)
    (hne : (⋂ r, if strict r then halfspaceGt (a r) (b r) else halfspaceGe (a r) (b r)).Nonempty) :
    closure (⋂ r, if strict r then halfspaceGt (a r) (b r) else halfspaceGe (a r) (b r)) =
      ⋂ r, halfspaceGe (a r) (b r) := by
  have hP_eq : (⋂ r, if strict r then halfspaceGt (a r) (b r) else halfspaceGe (a r) (b r)) =
      {x | (∀ r : {r : Fin k // strict r = false}, halfspaceAffineMap (a r.1) (b r.1) x ≤ 0) ∧
        (∀ r : {r : Fin k // strict r = true}, halfspaceAffineMap (a r.1) (b r.1) x < 0)} := by
    ext x; simp only [mem_iInter, mem_ofPred_eq, Subtype.forall, halfspaceAffineMap_apply,
      sub_nonpos, sub_lt_zero]
    refine ⟨fun hx ↦ ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩, fun ⟨hf, ht⟩ r ↦ ?_⟩
    · have h := hx r; simp only [hr, Bool.false_eq_true, ↓reduceIte, mem_halfspaceGe_iff] at h
      exact h
    · have h := hx r; simp only [hr, ↓reduceIte, mem_halfspaceGt_iff] at h; exact h
    · cases hsr : strict r <;> [simpa [hsr] using hf r hsr; simpa [hsr] using ht r hsr]
  rw [Convex.IsMixedPolyhedron.closure_eq_of_nonempty hP_eq hne]
  ext x; simp only [mem_ofPred_eq, Subtype.forall, halfspaceAffineMap_apply, sub_nonpos,
    mem_iInter, mem_halfspaceGe_iff]
  exact ⟨fun ⟨hf, ht⟩ r ↦ by cases hsr : strict r <;> [exact hf r hsr; exact ht r hsr],
    fun hx ↦ ⟨fun r _ ↦ hx r, fun r _ ↦ hx r⟩⟩

/-- Closure of a nonempty finite intersection of open and closed halfspaces equals the intersection
of the closures of the individual halfspaces. -/
theorem closure_iInter_halfspace_of_nonempty (a : Fin m → EuclideanSpace ℝ (Fin n))
    (b : Fin m → ℝ) (strict : Fin m → Bool)
    (hne : (⋂ r, if strict r then halfspaceGt (a r) (b r) else halfspaceGe (a r) (b r)).Nonempty) :
    closure (⋂ r, if strict r then halfspaceGt (a r) (b r) else halfspaceGe (a r) (b r)) =
      ⋂ r, closure (if strict r then halfspaceGt (a r) (b r) else halfspaceGe (a r) (b r)) := by
  rw [closure_iInter_halfspace_eq_ge a b strict hne]; refine iInter_congr fun r ↦ ?_
  obtain ⟨x₀, hx₀⟩ := hne
  have h1 := closure_iInter_halfspace_eq_ge (fun _ : Fin 1 ↦ a r) (fun _ ↦ b r) (fun _ ↦ strict r)
    ⟨x₀, mem_iInter.mpr fun _ ↦ mem_iInter.mp hx₀ r⟩
  have hconst : ∀ s : Set (EuclideanSpace ℝ (Fin n)), (⋂ _ : Fin 1, s) = s := fun s ↦ by ext; simp
  rw [hconst, hconst] at h1; exact h1.symm

/-- If a mixed halfspace polyhedron `P = ⋂ r, H^r` has nonempty interior, then
`closure P = ⋂ r, closure H^r`. -/
theorem closure_iInter_halfspace_of_interior_nonempty (a : Fin m → EuclideanSpace ℝ (Fin n))
    (b : Fin m → ℝ) (strict : Fin m → Bool)
    (hint : (interior (⋂ r,
      if strict r then halfspaceGt (a r) (b r) else halfspaceGe (a r) (b r))).Nonempty) :
    closure (⋂ r, if strict r then halfspaceGt (a r) (b r) else halfspaceGe (a r) (b r)) =
      ⋂ r, closure (if strict r then halfspaceGt (a r) (b r) else halfspaceGe (a r) (b r)) :=
  closure_iInter_halfspace_of_nonempty a b strict (hint.mono interior_subset)

end PolyhedronClosure

/-! ### 3. Coordinate-split Euclidean isometry bridge -/

section CoordinateSplit

variable {n : ℕ}

private noncomputable def coordIdxEquiv (I : Finset (Fin n)) :
    Fin I.card ⊕ Fin Iᶜ.card ≃ Fin n where
  toFun s := s.elim (fun k ↦ (I.equivFin.symm k).1) (fun k ↦ (Iᶜ.equivFin.symm k).1)
  invFun j := if hj : j ∈ I then Sum.inl (I.equivFin ⟨j, hj⟩)
    else Sum.inr (Iᶜ.equivFin ⟨j, Finset.mem_compl.mpr hj⟩)
  left_inv s := by
    rcases s with k | k <;> [simp [(I.equivFin.symm k).2];
      simp [Finset.mem_compl.mp (Iᶜ.equivFin.symm k).2]]
  right_inv j := by by_cases hj : j ∈ I <;> simp [hj]

/-- Linear isometry equivalence splitting `EuclideanSpace ℝ (Fin n)` along `I : Finset (Fin n)`
and its complement `Iᶜ` into `WithLp 2 (ℝ^{|I|} × ℝ^{|Iᶜ|})`. -/
noncomputable def coordSplitL2 (I : Finset (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin I.card) × EuclideanSpace ℝ (Fin Iᶜ.card)) where
  toFun x := WithLp.toLp 2 (WithLp.toLp 2 fun k ↦ x (I.equivFin.symm k).1,
    WithLp.toLp 2 fun k ↦ x (Iᶜ.equivFin.symm k).1)
  invFun p := WithLp.toLp 2 fun j ↦ if hj : j ∈ I then p.ofLp.1 (I.equivFin ⟨j, hj⟩)
    else p.ofLp.2 (Iᶜ.equivFin ⟨j, Finset.mem_compl.mpr hj⟩)
  map_add' x y := by apply WithLp.ofLp_injective 2; ext <;> simp
  map_smul' r x := by apply WithLp.ofLp_injective 2; ext <;> simp
  left_inv x := by ext j; by_cases hj : j ∈ I <;> simp [hj]
  right_inv p := by
    apply WithLp.ofLp_injective 2; ext k <;> [simp [(I.equivFin.symm k).2];
      simp [Finset.mem_compl.mp (Iᶜ.equivFin.symm k).2]]
  norm_map' x := by
    dsimp only
    let z : WithLp 2 (EuclideanSpace ℝ (Fin I.card) × EuclideanSpace ℝ (Fin Iᶜ.card)) :=
      WithLp.toLp 2 (WithLp.toLp 2 fun k ↦ x (I.equivFin.symm k).1,
        WithLp.toLp 2 fun k ↦ x (Iᶜ.equivFin.symm k).1)
    have hsq : ‖z‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp (coordIdxEquiv I) (fun j ↦ ‖x j‖ ^ 2),
        Fintype.sum_sum_type]; rfl
    change ‖z‖ = ‖x‖; nlinarith [norm_nonneg z, norm_nonneg x]

/-- Continuous linear equivalence splitting `EuclideanSpace ℝ (Fin n)` into
`EuclideanSpace ℝ (Fin I.card) × EuclideanSpace ℝ (Fin Iᶜ.card)`. -/
noncomputable def coordSplit (I : Finset (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ]
      EuclideanSpace ℝ (Fin I.card) × EuclideanSpace ℝ (Fin Iᶜ.card) :=
  (coordSplitL2 I).toContinuousLinearEquiv.trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ
      (EuclideanSpace ℝ (Fin I.card)) (EuclideanSpace ℝ (Fin Iᶜ.card)))

@[simp] private theorem coordSplit_symm_apply (I : Finset (Fin n))
    (p : EuclideanSpace ℝ (Fin I.card) × EuclideanSpace ℝ (Fin Iᶜ.card)) (j : Fin n) :
    (coordSplit I).symm p j = if hj : j ∈ I then p.1 (I.equivFin ⟨j, hj⟩)
      else p.2 (Iᶜ.equivFin ⟨j, Finset.mem_compl.mpr hj⟩) := by rfl

/-- Coordinate recombination `recombineByIndices I x xStar` equals recombining the `I`-block of `x`
with the `Iᶜ`-block of `xStar` via `coordSplit I`. -/
theorem recombineByIndices_eq_coordSplit (I : Finset (Fin n))
    (x xStar : EuclideanSpace ℝ (Fin n)) :
    recombineByIndices I x xStar =
      (coordSplit I).symm ((coordSplit I x).1, (coordSplit I xStar).2) := by
  ext j; rw [recombineByIndices_apply, coordSplit_symm_apply]
  by_cases hj : j ∈ I <;> simp [coordSplit, coordSplitL2, hj]

private theorem norm_coordSplit_symm_sub_snd_eq (I : Finset (Fin n))
    (y₁ y₂ : EuclideanSpace ℝ (Fin I.card)) (w : EuclideanSpace ℝ (Fin Iᶜ.card)) :
    ‖(coordSplit I).symm (y₁, w) - (coordSplit I).symm (y₂, w)‖ = ‖y₁ - y₂‖ := by
  have hsub : (coordSplit I).symm (y₁, w) - (coordSplit I).symm (y₂, w) =
      (coordSplitL2 I).symm (WithLp.toLp 2 (y₁ - y₂, 0)) := by
    change (coordSplitL2 I).symm (WithLp.toLp 2 (y₁, w)) -
      (coordSplitL2 I).symm (WithLp.toLp 2 (y₂, w)) = _
    rw [← map_sub]; congr 1; apply WithLp.ofLp_injective 2; ext <;> simp
  rw [hsub, LinearIsometryEquiv.norm_map]
  let z : WithLp 2 (EuclideanSpace ℝ (Fin I.card) × EuclideanSpace ℝ (Fin Iᶜ.card)) :=
    WithLp.toLp 2 (y₁ - y₂, 0)
  have hsq : ‖z‖ ^ 2 = ‖y₁ - y₂‖ ^ 2 := by rw [WithLp.prod_norm_sq_eq_of_L2]; simp [z]
  change ‖z‖ = ‖y₁ - y₂‖; nlinarith [norm_nonneg z, norm_nonneg (y₁ - y₂)]

/-- Exact correspondence between `subvectorSolGraph f F I` and `parametricSolGraph` under
`coordSplit I`. -/
theorem subvectorSolGraph_eq_preimage_parametricSolGraph
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (F : Set (EuclideanSpace ℝ (Fin n))) (I : Finset (Fin n)) :
    subvectorSolGraph f F I =
      coordSplit I ⁻¹'
        parametricSolGraph (f ∘ (coordSplit I).symm) ((coordSplit I).symm ⁻¹' F) := by
  ext xStar
  simp only [mem_subvectorSolGraph_iff, mem_preimage, mem_parametricSolGraph_iff, mem_slice_iff,
    Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
  have hxStar : xStar = (coordSplit I).symm ((coordSplit I xStar).1, (coordSplit I xStar).2) := by
    simp
  refine and_congr_right fun _ ↦ ⟨fun ⟨ε, hε, hopt⟩ ↦ ⟨ε, hε, fun y hy hyF ↦ ?_⟩,
    fun ⟨ε, hε, hopt⟩ ↦ ⟨ε, hε, fun x hx hxF ↦ ?_⟩⟩
  · let x := (coordSplit I).symm (y, (coordSplit I xStar).2)
    have hrec : recombineByIndices I x xStar = x := by
      rw [recombineByIndices_eq_coordSplit]; simp [x]
    have hnorm : ‖recombineByIndices I x xStar - xStar‖ < ε := by
      rw [hrec]; conv_lhs => rw [hxStar]
      rwa [norm_coordSplit_symm_sub_snd_eq]
    simpa [hrec, x] using hopt x hnorm (hrec.symm ▸ hyF)
  · have hnorm : ‖(coordSplit I x).1 - (coordSplit I xStar).1‖ < ε := by
      rw [← norm_coordSplit_symm_sub_snd_eq I (coordSplit I x).1 (coordSplit I xStar).1
        (coordSplit I xStar).2, ← recombineByIndices_eq_coordSplit, ← hxStar]; exact hx
    rw [recombineByIndices_eq_coordSplit] at hxF ⊢
    exact hopt (coordSplit I x).1 hnorm hxF

/-- Image form of the `subvectorSolGraph` ↔ `parametricSolGraph` bridge. -/
theorem image_coordSplit_subvectorSolGraph
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (F : Set (EuclideanSpace ℝ (Fin n))) (I : Finset (Fin n)) :
    coordSplit I '' subvectorSolGraph f F I =
      parametricSolGraph (f ∘ (coordSplit I).symm) ((coordSplit I).symm ⁻¹' F) := by
  rw [subvectorSolGraph_eq_preimage_parametricSolGraph]
  exact (coordSplit I).toEquiv.image_preimage _

/-- `IsQuadraticFunc` transfers across `(coordSplit I).symm` to `WithLp 2`. -/
theorem IsQuadraticFunc.comp_coordSplit_symm {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsQuadraticFunc f) (I : Finset (Fin n)) :
    IsQuadraticFunc
      (fun p : WithLp 2 (EuclideanSpace ℝ (Fin I.card) × EuclideanSpace ℝ (Fin Iᶜ.card)) ↦
        f ((coordSplit I).symm p.ofLp)) :=
  hf.comp_continuousAffineMap (coordSplitL2 I).symm.toContinuousLinearMap.toContinuousAffineMap

/-- Subvector convexity along `I` transfers to parameter-wise convexity along `coordSplit I`. -/
theorem convexOn_comp_coordSplit_symm {f : EuclideanSpace ℝ (Fin n) → ℝ} {I : Finset (Fin n)}
    (hconv : ∀ xStar, ConvexOn ℝ Set.univ (fun x ↦ f (recombineByIndices I x xStar)))
    (w : EuclideanSpace ℝ (Fin Iᶜ.card)) :
    ConvexOn ℝ Set.univ (fun y ↦ f ((coordSplit I).symm (y, w))) := by
  let xStar := (coordSplit I).symm (0, w)
  let L := ((coordSplit I).symm.toLinearMap).comp (LinearMap.inl ℝ _ _)
  have heq : (fun y ↦ f ((coordSplit I).symm (y, w))) =
      (fun x ↦ f (recombineByIndices I x xStar)) ∘ L := by
    ext y; change f ((coordSplit I).symm (y, w)) =
      f (recombineByIndices I ((coordSplit I).symm (y, 0)) xStar)
    rw [recombineByIndices_eq_coordSplit]; simp [xStar]
  rw [heq]; simpa using (hconv xStar).comp_linearMap L

/-- `Convex.IsMixedPolyhedron` is invariant under `coordSplit I ⁻¹' ·`. -/
theorem isMixedPolyhedron_preimage_coordSplit_iff {I : Finset (Fin n)}
    {G : Set (EuclideanSpace ℝ (Fin I.card) × EuclideanSpace ℝ (Fin Iᶜ.card))} :
    Convex.IsMixedPolyhedron (coordSplit I ⁻¹' G) ↔ Convex.IsMixedPolyhedron G :=
  ⟨fun h ↦ by simpa [Set.preimage_preimage] using
      h.preimage (coordSplit I).symm.toContinuousLinearMap.toContinuousAffineMap,
   fun h ↦ h.preimage (coordSplit I).toContinuousLinearMap.toContinuousAffineMap⟩

/-- `Convex.IsPolyhedralUnion` is invariant under `coordSplit I ⁻¹' ·`. -/
theorem isPolyhedralUnion_preimage_coordSplit_iff {I : Finset (Fin n)}
    {G : Set (EuclideanSpace ℝ (Fin I.card) × EuclideanSpace ℝ (Fin Iᶜ.card))} :
    Convex.IsPolyhedralUnion (coordSplit I ⁻¹' G) ↔ Convex.IsPolyhedralUnion G :=
  ⟨fun h ↦ by simpa [Set.preimage_preimage] using
      h.preimage (coordSplit I).symm.toContinuousLinearMap.toContinuousAffineMap,
   fun h ↦ h.preimage (coordSplit I).toContinuousLinearMap.toContinuousAffineMap⟩

end CoordinateSplit

/-! ### 4. Polyhedral-union solution graphs and equilibria of acyclic QPNs -/

section AcyclicQPN

/-- If `f : ℝ^n → ℝ` is quadratic and convex in decision coordinates `I` and `U ⊆ ℝ^n` is a finite
union of mixed halfspace polyhedra, then `subvectorSolGraph f U I` satisfies
`Convex.IsPolyhedralUnion`. -/
theorem isPolyhedralUnion_subvectorSolGraph_of_isQuadraticFunc {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {I : Finset (Fin n)} (hf : IsQuadraticFunc f)
    (hconv : ∀ xStar, ConvexOn ℝ Set.univ (fun x ↦ f (recombineByIndices I x xStar)))
    (hU : Convex.IsPolyhedralUnion U) :
    Convex.IsPolyhedralUnion (subvectorSolGraph f U I) := by
  rw [subvectorSolGraph_eq_preimage_parametricSolGraph, isPolyhedralUnion_preimage_coordSplit_iff]
  have hf' := hf.comp_coordSplit_symm I
  have hconv' := convexOn_comp_coordSplit_symm hconv
  have hU' : Convex.IsPolyhedralUnion ((coordSplit I).symm ⁻¹' U) :=
    hU.preimage (coordSplit I).symm.toContinuousLinearMap.toContinuousAffineMap
  obtain ⟨K, P, hP, hU'_eq⟩ := Convex.isPolyhedralUnion_iff.mp hU'
  have hcont : ∀ w, Continuous fun y ↦ (f ∘ (coordSplit I).symm) (y, w) := fun w ↦
    hf.continuous.comp ((coordSplit I).symm.continuous.comp
      (continuous_id.prodMk continuous_const))
  have hbi : (⋃ r : Fin K, P r) = ⋃ r ∈ (Finset.univ : Finset (Fin K)), P r := by simp
  rw [hU'_eq, hbi, parametricSolGraph_biUnion_eq_of_isMixedPolyhedron hcont (fun r _ ↦ hP r),
    ← hbi, ← hU'_eq]
  refine hU'.inter ?_
  rw [show (⋂ r ∈ (Finset.univ : Finset (Fin K)),
      (parametricSolGraph (f ∘ (coordSplit I).symm) (closure (P r)) ∪
        (sliceClosureDomain (P r))ᶜ)) =
    ⋂ r : Fin K, (parametricSolGraph (f ∘ (coordSplit I).symm) (closure (P r)) ∪
      (sliceClosureDomain (P r))ᶜ) by simp]
  exact Convex.isPolyhedralUnion_iInter _ fun r ↦
    (isPolyhedralUnion_parametricSolGraph_qp hf' hconv' (hP r).isConvexPolyhedron_closure).union
      (isMixedPolyhedron_sliceClosureDomain (hP r)).compl_isPolyhedralUnion

/-- In any acyclic Quadratic Program Network, the solution graph `M.solutionGraph hacyc i` of every
node `i` satisfies `Convex.IsPolyhedralUnion`. -/
theorem MPN.IsQPN.isPolyhedralUnion_solutionGraph {N n : ℕ} {M : MPN N n}
    (hacyc : M.IsAcyclic) (hqpn : M.IsQPN) (i : Fin N) :
    Convex.IsPolyhedralUnion (M.solutionGraph hacyc i) := by
  refine WellFounded.induction (C := fun k ↦ Convex.IsPolyhedralUnion (M.solutionGraph hacyc k))
    hacyc.wellFounded_child i fun k ih ↦ ?_
  rw [M.solutionGraph_eq_nodeSolGraphStep hacyc k, M.nodeSolGraphStep_def]
  obtain ⟨hf, hconv, hfeas⟩ := MPN.isQPN_iff.mp hqpn k
  have hU : Convex.IsPolyhedralUnion (M.nodeFeasibleSet (M.solutionGraph hacyc) k) := by
    rw [M.nodeFeasibleSet_def,
      show (⋂ (j : Fin N) (_ : M.graph.Adj k j), M.solutionGraph hacyc j) =
        ⋂ p : {j : Fin N // M.graph.Adj k j}, M.solutionGraph hacyc p.1 by ext x; simp]
    exact hfeas.isPolyhedralUnion.inter (Convex.isPolyhedralUnion_iInter _ fun p ↦ ih p.1 p.2)
  exact isPolyhedralUnion_subvectorSolGraph_of_isQuadraticFunc hf
    (fun xStar ↦ by simpa [MPN.recombine_def] using hconv xStar) hU

/-- The equilibrium set `M.equilibriumSet hacyc` of any acyclic Quadratic Program Network satisfies
`Convex.IsPolyhedralUnion`. -/
theorem MPN.IsQPN.isPolyhedralUnion_equilibriumSet {N n : ℕ} {M : MPN N n}
    (hacyc : M.IsAcyclic) (hqpn : M.IsQPN) :
    Convex.IsPolyhedralUnion (M.equilibriumSet hacyc) := by
  rw [M.equilibriumSet_def]
  exact Convex.isPolyhedralUnion_iInter _ fun i ↦ hqpn.isPolyhedralUnion_solutionGraph hacyc i

end AcyclicQPN

end Papers.arxiv_2404_03767
