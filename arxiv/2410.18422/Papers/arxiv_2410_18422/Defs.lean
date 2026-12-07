module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Casey, "Quantitative control on the
   Carleson $\varepsilon$-function determines regularity", arXiv:2410.18422 (v2),
   https://arxiv.org/abs/2410.18422v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.Complex.Conformal.Jordan.Domain

import PaperLib.MeasureTheory.Geometric.CylinderProduct
import PaperLib.Topology.Circle.Geodesic
import PaperLib.Topology.JordanCurve.Enclosure
import Mathlib.Analysis.Convex.Segment
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Quantitative Control on the Carleson $\varepsilon$-Function: Definitions

Planar Jordan domains, circular parametrizations, Carleson's $\varepsilon$-function and
$\varepsilon^2$-conjecture, Jones and bilateral $\beta$-numbers, Reifenberg-flatness, and
$C^{1,\gamma}$ 1-dimensional submanifolds from Section 1 of Emily Casey, *"Quantitative control
on the Carleson $\varepsilon$-function determines regularity"*, `arXiv:2410.18422v2`.

## Main declarations
- `Plane`, `complexPlaneEquiv`, `IsPlanarJordanDomain`, `exteriorDomain`, `circlePt`,
  `IsOpenCircleArc`, `maxOpenArcMeasure`, `exists_maxOpenArcMeasure_attained`, `carlesonEpsilon`.
- `IsAffineLine`, `jonesBeta`, `directedExcess`, `bilateralExcess`, `IsTangentPoint`,
  `CarlesonEpsilonSqConjecture`, `bilateralBeta`, `IsReifenbergFlat`, `IsVanishingReifenbergFlat`,
  `IsC1HolderSubmanifoldOne`.

## Source correspondence
- `main.tex`, Section 1 (lines 88–350):
  - `\label{epsilon}`: `carlesonEpsilon`.
  - `\label{c: carleson's conjecture}`: `CarlesonEpsilonSqConjecture`.
  - `\label{d: beta numbers}`: `jonesBeta`.
  - `\label{e: bilateral beta}`: `bilateralBeta`.
  - `\label{def: Reifenberg flat}`: `IsReifenbergFlat`, `IsVanishingReifenbergFlat`.

## Formalization Notes
None.
-/
public section
namespace Papers.arxiv_2410_18422
open Bornology Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal RealInnerProductSpace Topology

/-! ### 1. Planar Euclidean carrier and Jordan domains -/
/-- The Euclidean plane $\mathbb{R}^2$ modeled as `EuclideanSpace ℝ (Fin 2)`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)
variable {Ω Γ U : Set Plane} {x x₀ y z p q u v w : Plane} {r t a b c δ ε α C₀ r₀ : ℝ}
variable {L L₁ L₂ L₃ : AffineSubspace ℝ Plane}
/-- Canonical $\mathbb{R}$-linear isometric equivalence $\mathbb{C} \simeq \mathbb{R}^2$. -/
noncomputable def complexPlaneEquiv : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr
/-- Defining unfolding of `complexPlaneEquiv`. -/
theorem complexPlaneEquiv_def : complexPlaneEquiv = Complex.orthonormalBasisOneI.repr := by rfl
/-- First coordinate of `complexPlaneEquiv z`. -/
@[simp, grind =] theorem complexPlaneEquiv_apply_zero (z : ℂ) : complexPlaneEquiv z 0 = z.re := by
  simp [complexPlaneEquiv, Complex.orthonormalBasisOneI_repr_apply]
/-- Second coordinate of `complexPlaneEquiv z`. -/
@[simp, grind =] theorem complexPlaneEquiv_apply_one (z : ℂ) : complexPlaneEquiv z 1 = z.im := by
  simp [complexPlaneEquiv, Complex.orthonormalBasisOneI_repr_apply]
/-- Evaluation of `complexPlaneEquiv.symm` on a planar vector. -/
theorem complexPlaneEquiv_symm_apply (p : Plane) :
    complexPlaneEquiv.symm p = (p 0 : ℂ) + (p 1 : ℂ) * Complex.I :=
  Complex.orthonormalBasisOneI_repr_symm_apply p
/-- Planar Jordan domain predicate on $\Omega \subseteq \mathbb{R}^2$. -/
def IsPlanarJordanDomain (Ω : Set Plane) : Prop :=
  TauCeti.IsJordanDomain (complexPlaneEquiv.symm '' Ω)
/-- Unfolding characterization of `IsPlanarJordanDomain`. -/
theorem isPlanarJordanDomain_def (Ω : Set Plane) :
    IsPlanarJordanDomain Ω ↔ TauCeti.IsJordanDomain (complexPlaneEquiv.symm '' Ω) := by rfl
/-- The exterior complementary domain $\Omega^- = \mathbb{R}^2 \setminus \overline{\Omega}$. -/
def exteriorDomain (Ω : Set Plane) : Set Plane := (closure Ω)ᶜ
/-- Unfolding identity for `exteriorDomain`. -/
theorem exteriorDomain_def (Ω : Set Plane) : exteriorDomain Ω = (closure Ω)ᶜ := by rfl
/-- Membership characterization for `exteriorDomain`. -/
@[simp, grind =] theorem mem_exteriorDomain_iff : p ∈ exteriorDomain Ω ↔ p ∉ closure Ω := by rfl
/-- The exterior domain $\mathbb{R}^2 \setminus \overline{\Omega}$ is open. -/
theorem isOpen_exteriorDomain (Ω : Set Plane) : IsOpen (exteriorDomain Ω) :=
  isClosed_closure.isOpen_compl
/-- Every subset $\Omega \subseteq \mathbb{R}^2$ is disjoint from `exteriorDomain Ω`. -/
theorem disjoint_exteriorDomain (Ω : Set Plane) : Disjoint Ω (exteriorDomain Ω) :=
  disjoint_compl_right.mono_left subset_closure
/-- For every $\Omega \subseteq \mathbb{R}^2$, `frontier Ω` is disjoint from `exteriorDomain Ω`. -/
theorem disjoint_frontier_exteriorDomain (Ω : Set Plane) :
    Disjoint (frontier Ω) (exteriorDomain Ω) :=
  disjoint_compl_right.mono_left frontier_subset_closure
private lemma equiv_image_symm_image (S : Set Plane) :
    complexPlaneEquiv '' (complexPlaneEquiv.symm '' S) = S := by ext p; simp
private lemma symm_image_frontier (Ω : Set Plane) :
    complexPlaneEquiv.symm '' frontier Ω = frontier (complexPlaneEquiv.symm '' Ω) :=
  complexPlaneEquiv.symm.toHomeomorph.image_frontier Ω
private lemma symm_image_exteriorDomain (hΩ : IsPlanarJordanDomain Ω) :
    complexPlaneEquiv.symm '' exteriorDomain Ω =
      TauCeti.jordanOutside (frontier (complexPlaneEquiv.symm '' Ω)) := by
  have hU : TauCeti.IsJordanDomain (complexPlaneEquiv.symm '' Ω) := hΩ
  have hcl : closure (complexPlaneEquiv.symm '' Ω) =
      TauCeti.filledHull (frontier (complexPlaneEquiv.symm '' Ω)) := by
    have h1 := hU.isJordanCurve_frontier.closure_jordanInside; rwa [hU.jordanInside_frontier] at h1
  have hcompl : complexPlaneEquiv.symm '' (closure Ω)ᶜ =
      (complexPlaneEquiv.symm '' closure Ω)ᶜ := by
    ext z; simp only [mem_image, mem_compl_iff]; exact
      ⟨fun ⟨p, hp, h⟩ ⟨q, hq, h'⟩ ↦ hp (complexPlaneEquiv.symm.injective (h.trans h'.symm) ▸ hq),
       fun hz ↦ ⟨complexPlaneEquiv z, fun h ↦ hz ⟨_, h, by simp⟩, by simp⟩⟩
  have hcl2 := complexPlaneEquiv.symm.toHomeomorph.image_closure Ω
  rw [exteriorDomain_def, hcompl, show complexPlaneEquiv.symm '' closure Ω =
    closure (complexPlaneEquiv.symm '' Ω) from hcl2, hcl, TauCeti.jordanOutside_def]
/-- A planar Jordan domain is open. -/
theorem IsPlanarJordanDomain.isOpen (hΩ : IsPlanarJordanDomain Ω) : IsOpen Ω :=
  equiv_image_symm_image Ω ▸
    complexPlaneEquiv.toHomeomorph.isOpenMap _ (TauCeti.IsJordanDomain.isOpen hΩ)
/-- A planar Jordan domain is connected. -/
theorem IsPlanarJordanDomain.isConnected (hΩ : IsPlanarJordanDomain Ω) : IsConnected Ω :=
  equiv_image_symm_image Ω ▸
    (TauCeti.IsJordanDomain.isConnected hΩ).image _ complexPlaneEquiv.continuous.continuousOn
/-- A planar Jordan domain is bounded. -/
theorem IsPlanarJordanDomain.isBounded (hΩ : IsPlanarJordanDomain Ω) : Bornology.IsBounded Ω :=
  equiv_image_symm_image Ω ▸
    complexPlaneEquiv.lipschitzWith.isBounded_image (TauCeti.IsJordanDomain.isBounded hΩ)
/-- The exterior domain of a planar Jordan domain is connected. -/
theorem IsPlanarJordanDomain.isConnected_exteriorDomain (hΩ : IsPlanarJordanDomain Ω) :
    IsConnected (exteriorDomain Ω) := by
  rw [← equiv_image_symm_image (exteriorDomain Ω), symm_image_exteriorDomain hΩ]
  exact hΩ.isJordanCurve_frontier.isConnected_jordanOutside.image _
    complexPlaneEquiv.continuous.continuousOn
/-- The exterior domain of a planar Jordan domain is unbounded. -/
theorem IsPlanarJordanDomain.not_isBounded_exteriorDomain (hΩ : IsPlanarJordanDomain Ω) :
    ¬ Bornology.IsBounded (exteriorDomain Ω) := fun hb ↦
  hΩ.isJordanCurve_frontier.not_isBounded_jordanOutside
    (symm_image_exteriorDomain hΩ ▸ complexPlaneEquiv.symm.lipschitzWith.isBounded_image hb)
/-- The frontier of a planar Jordan domain is compact. -/
theorem IsPlanarJordanDomain.isCompact_frontier (hΩ : IsPlanarJordanDomain Ω) :
    IsCompact (frontier Ω) :=
  hΩ.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
/-- The frontier of a planar Jordan domain is connected. -/
theorem IsPlanarJordanDomain.isConnected_frontier (hΩ : IsPlanarJordanDomain Ω) :
    IsConnected (frontier Ω) := by
  rw [← equiv_image_symm_image (frontier Ω), symm_image_frontier]
  exact hΩ.isJordanCurve_frontier.isConnected.image _ complexPlaneEquiv.continuous.continuousOn
/-- The exterior domain of a planar Jordan domain shares the frontier $\partial\Omega$. -/
@[simp] theorem IsPlanarJordanDomain.frontier_exteriorDomain (hΩ : IsPlanarJordanDomain Ω) :
    frontier (exteriorDomain Ω) = frontier Ω := by
  apply complexPlaneEquiv.symm.injective.image_injective
  rw [symm_image_frontier, symm_image_frontier, symm_image_exteriorDomain hΩ,
    hΩ.isJordanCurve_frontier.frontier_jordanOutside]
/-- A planar Jordan domain is disjoint from its frontier. -/
theorem IsPlanarJordanDomain.disjoint_frontier (hΩ : IsPlanarJordanDomain Ω) :
    Disjoint Ω (frontier Ω) := by rw [frontier, hΩ.isOpen.interior_eq]; exact disjoint_sdiff_right
/-- Planar Jordan domain tripartition: $\Omega \cup \partial\Omega \cup \Omega^- = \mathbb{R}^2$. -/
theorem IsPlanarJordanDomain.union_frontier_union_exteriorDomain (hΩ : IsPlanarJordanDomain Ω) :
    Ω ∪ frontier Ω ∪ exteriorDomain Ω = Set.univ := by
  rw [frontier, hΩ.isOpen.interior_eq, Set.union_sdiff_cancel subset_closure, exteriorDomain_def,
    union_compl_self]
/-- Characterization $p \notin \partial\Omega \leftrightarrow p \in \Omega \lor p \in \Omega^-$. -/
theorem IsPlanarJordanDomain.notMem_frontier_iff (hΩ : IsPlanarJordanDomain Ω) :
    p ∉ frontier Ω ↔ p ∈ Ω ∨ p ∈ exteriorDomain Ω :=
  ⟨fun hp ↦ ((hΩ.union_frontier_union_exteriorDomain ▸ mem_univ p :
      p ∈ Ω ∪ frontier Ω ∪ exteriorDomain Ω).elim (fun h ↦ h.elim Or.inl fun h2 ↦ (hp h2).elim)
      Or.inr),
   fun h hf ↦ h.elim (fun h1 ↦ disjoint_left.mp hΩ.disjoint_frontier h1 hf)
      fun h3 ↦ disjoint_left.mp (disjoint_frontier_exteriorDomain Ω) hf h3⟩
/-- Any preconnected set meeting both $\Omega$ and $\Omega^-$ intersects $\partial\Omega$. -/
theorem IsPlanarJordanDomain.inter_frontier_nonempty_of_isPreconnected {S : Set Plane}
    (hΩ : IsPlanarJordanDomain Ω) (hS : IsPreconnected S) (h1 : (S ∩ Ω).Nonempty)
    (h2 : (S ∩ exteriorDomain Ω).Nonempty) : (S ∩ frontier Ω).Nonempty := by
  by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp; obtain ⟨q, hqS, hqExt⟩ := h2
  exact disjoint_left.mp (disjoint_exteriorDomain Ω)
    (hS.subset_left_of_subset_union hΩ.isOpen (isOpen_exteriorDomain Ω) (disjoint_exteriorDomain Ω)
      (fun p hp ↦ hΩ.notMem_frontier_iff.mp fun hf ↦
        eq_empty_iff_forall_notMem.mp hemp p ⟨hp, hf⟩) h1 hqS) hqExt
/-- Any closed segment joining $p \in \Omega$ to $q \in \Omega^-$ intersects $\partial\Omega$. -/
theorem IsPlanarJordanDomain.segment_inter_frontier_nonempty (hΩ : IsPlanarJordanDomain Ω)
    (hp : p ∈ Ω) (hq : q ∈ exteriorDomain Ω) : (segment ℝ p q ∩ frontier Ω).Nonempty :=
  hΩ.inter_frontier_nonempty_of_isPreconnected (convex_segment p q).isPreconnected
    ⟨p, left_mem_segment ℝ p q, hp⟩ ⟨q, right_mem_segment ℝ p q, hq⟩
/-- Every open Euclidean disk of positive radius in $\mathbb{R}^2$ is a planar Jordan domain. -/
theorem isPlanarJordanDomain_ball (x : Plane) (hr : 0 < r) :
    IsPlanarJordanDomain (Metric.ball x r) := by
  have himg : complexPlaneEquiv.symm '' Metric.ball x r =
      Metric.ball (complexPlaneEquiv.symm x) r := by
    ext z; simp only [mem_image, mem_ball]
    exact ⟨fun ⟨p, hp, h⟩ ↦ by rwa [← h, complexPlaneEquiv.symm.isometry.dist_eq],
      fun hz ↦ ⟨complexPlaneEquiv z, by simpa [← complexPlaneEquiv.symm.isometry.dist_eq] using hz,
        complexPlaneEquiv.symm_apply_apply z⟩⟩
  rw [isPlanarJordanDomain_def, himg]
  exact TauCeti.isJordanDomain_ball (complexPlaneEquiv.symm x) hr
/-! ### 2. Circular parametrizations, open arcs, 1D Hausdorff measure, and Carleson $\varepsilon$ -/
/-- Polar parametrization $\theta \mapsto x + r (\cos\theta, \sin\theta)$ of $\partial B(x, r)$. -/
noncomputable def circlePt (x : Plane) (r θ : ℝ) : Plane :=
  x + r • complexPlaneEquiv (Circle.exp θ : ℂ)
/-- Unfolding identity for `circlePt`. -/
theorem circlePt_def (x : Plane) (r θ : ℝ) :
    circlePt x r θ = x + r • complexPlaneEquiv (Circle.exp θ : ℂ) := by rfl
/-- Continuity of `circlePt x r` in the angle parameter. -/
@[continuity, fun_prop] theorem continuous_circlePt (x : Plane) (r : ℝ) :
    Continuous (circlePt x r) := by unfold circlePt; fun_prop
/-- Every point `circlePt x r θ` with $r \ge 0$ lies on `Metric.sphere x r`. -/
theorem circlePt_mem_sphere (x : Plane) (hr : 0 ≤ r) (θ : ℝ) :
    circlePt x r θ ∈ Metric.sphere x r := by simp [circlePt, norm_smul, abs_of_nonneg hr]
/-- Adding $2\pi$ to the angle leaves `circlePt` unchanged. -/
@[simp] theorem circlePt_add_two_pi (x : Plane) (r θ : ℝ) :
    circlePt x r (θ + 2 * Real.pi) = circlePt x r θ := by simp [circlePt]
/-- Adding an integer multiple of $2\pi$ to the angle leaves `circlePt` unchanged. -/
theorem circlePt_add_int_mul_two_pi (x : Plane) (r θ : ℝ) (k : ℤ) :
    circlePt x r (θ + k * (2 * Real.pi)) = circlePt x r θ :=
  Function.Periodic.int_mul (circlePt_add_two_pi x r) k θ
/-- Adding $\pi$ to the angle sends `circlePt x r θ` to its antipode $2x - \mathrm{circlePt}$. -/
theorem circlePt_add_pi (x : Plane) (r θ : ℝ) :
    circlePt x r (θ + Real.pi) = (2 : ℝ) • x - circlePt x r θ := by
  rw [circlePt, circlePt, show (Circle.exp (θ + Real.pi) : ℂ) = -(Circle.exp θ : ℂ) by
    rw [Circle.coe_exp, Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add,
      Complex.exp_pi_mul_I, mul_neg_one], map_neg, smul_neg]; module
private lemma exp_div_exp (u₁ u₂ : ℝ) : Circle.exp u₂ * (Circle.exp u₁)⁻¹ = Circle.exp (u₂ - u₁) :=
  mul_right_cancel (b := Circle.exp u₁)
    (by rw [inv_mul_cancel_right, ← Circle.exp_add, sub_add_cancel])
private lemma lipschitzWith_circlePt (x : Plane) (hr : 0 ≤ r) :
    LipschitzWith (⟨r, hr⟩ : ℝ≥0) (circlePt x r) :=
  LipschitzWith.of_dist_le_mul fun θ₁ θ₂ ↦ by
    change dist (circlePt x r θ₁) (circlePt x r θ₂) ≤ r * dist θ₁ θ₂
    have hd : dist (circlePt x r θ₁) (circlePt x r θ₂) =
        r * dist (Circle.exp θ₁) (Circle.exp θ₂) := by
      rw [dist_eq_norm, show circlePt x r θ₁ - circlePt x r θ₂ =
        r • (complexPlaneEquiv (Circle.exp θ₁ : ℂ) - complexPlaneEquiv (Circle.exp θ₂ : ℂ)) by
          rw [circlePt, circlePt]; module,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, ← map_sub, complexPlaneEquiv.norm_map,
        ← dist_eq_norm]; rfl
    rw [hd, Real.dist_eq]
    refine mul_le_mul_of_nonneg_left ((Circle.dist_le_geodesicDist _ _).trans ?_) hr
    rw [Circle.geodesicDist_eq_abs_arg_div, exp_div_exp, abs_sub_comm]
    rcases le_or_gt Real.pi |θ₂ - θ₁| with hπ | hπ
    · exact (Complex.abs_arg_le_pi _).trans hπ
    · rw [Circle.arg_exp (neg_lt_of_abs_lt hπ) (lt_of_abs_lt hπ).le]
/-- Injectivity of `circlePt x r` on $[a, a + 2\pi)$ for $r > 0$. -/
theorem injOn_circlePt_Ico (x : Plane) (hr : 0 < r) (a : ℝ) :
    InjOn (circlePt x r) (Set.Ico a (a + 2 * Real.pi)) := fun _ h₁ _ h₂ heq ↦
  Circle.exp_injOn_Ico (by simp) h₁ h₂ <| Subtype.ext <|
    complexPlaneEquiv.injective (smul_right_injective Plane hr.ne' (add_left_cancel heq))
/-- Every point of `Metric.sphere x r` ($r \ge 0$) is attained on $[a, a + 2\pi]$. -/
theorem circlePt_image_Icc_two_pi (x : Plane) (hr : 0 ≤ r) (a : ℝ) :
    circlePt x r '' Set.Icc a (a + 2 * Real.pi) = Metric.sphere x r := by
  refine Subset.antisymm (image_subset_iff.mpr fun θ _ ↦ circlePt_mem_sphere x hr θ) fun p hp ↦ ?_
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · simp only [Metric.sphere_zero, mem_singleton_iff] at hp
    exact ⟨a, left_mem_Icc.mpr (by linarith [Real.pi_pos]), by simp [circlePt, hp]⟩
  · have hnorm : ‖r⁻¹ • complexPlaneEquiv.symm (p - x)‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hrpos, LinearIsometryEquiv.norm_map,
        ← dist_eq_norm, mem_sphere.mp hp, inv_mul_cancel₀ hrpos.ne']
    let z : Circle := ⟨r⁻¹ • complexPlaneEquiv.symm (p - x), mem_sphere_zero_iff_norm.mpr hnorm⟩
    have hz : z ∈ Circle.exp '' Set.Icc a (a + 2 * Real.pi) := by
      rw [Circle.periodic_exp.image_Icc Real.two_pi_pos a, Circle.exp_surjective.range_eq]; trivial
    obtain ⟨θ, hθ, hexp⟩ := hz; refine ⟨θ, hθ, ?_⟩; rw [circlePt, hexp]
    change x + r • complexPlaneEquiv (r⁻¹ • complexPlaneEquiv.symm (p - x)) = p
    rw [map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ hrpos.ne',
      one_smul, add_sub_cancel]
private lemma hausdorffMeasure_circlePt_image_Icc_le (x : Plane) (hr : 0 ≤ r) (a b : ℝ) :
    μH[1] (circlePt x r '' Set.Icc a b) ≤ ENNReal.ofReal ((b - a) * r) := by
  let kr : ℝ≥0 := ⟨r, hr⟩
  have hkr : (kr : ℝ≥0∞) = ENNReal.ofReal r := (ENNReal.ofReal_eq_coe_nnreal hr).symm
  exact ((lipschitzWith_circlePt x hr).hausdorffMeasure_image_le zero_le_one (Set.Icc a b)).trans_eq
    (by rw [ENNReal.rpow_one, hausdorffMeasure_real, Real.volume_Icc, hkr,
      ← ENNReal.ofReal_mul hr, mul_comm])
/-- Exact $\mathcal{H}^1$-measure of `circlePt x r '' Set.Icc a b` ($0 \le b - a \le 2\pi$). -/
theorem hausdorffMeasure_circlePt_image_Icc (x : Plane) (hr : 0 ≤ r) (hab : a ≤ b)
    (hlen : b - a ≤ 2 * Real.pi) :
    μH[1] (circlePt x r '' Set.Icc a b) = ENNReal.ofReal ((b - a) * r) := by
  set A := circlePt x r '' Set.Icc a b; set B := circlePt x r '' Set.Icc b (a + 2 * Real.pi)
  have hA := hausdorffMeasure_circlePt_image_Icc_le x hr a b
  have hB := hausdorffMeasure_circlePt_image_Icc_le x hr b (a + 2 * Real.pi)
  have hsum : ENNReal.ofReal ((b - a) * r) + ENNReal.ofReal ((a + 2 * Real.pi - b) * r) =
      ENNReal.ofReal (2 * Real.pi * r) := by
    rw [← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hab) hr) (mul_nonneg (by linarith) hr)]
    congr 1; ring
  have htot : ENNReal.ofReal (2 * Real.pi * r) ≤ μH[1] A + μH[1] B := by
    rw [← MeasureTheory.hausdorffMeasure_one_sphere_euclideanTwo x r,
      ← circlePt_image_Icc_two_pi x hr a, ← Icc_union_Icc_eq_Icc hab (by linarith), image_union]
    exact measure_union_le A B
  exact le_antisymm hA (le_of_not_gt fun hlt ↦
    (hsum ▸ ENNReal.add_lt_add_of_lt_of_le (hB.trans_lt ENNReal.ofReal_lt_top).ne hlt hB).not_ge
      htot)
/-- Exact $\mathcal{H}^1$-measure of `circlePt x r '' Set.Ioo a b` ($0 \le b - a \le 2\pi$). -/
theorem hausdorffMeasure_circlePt_image_Ioo (x : Plane) (hr : 0 ≤ r) (hab : a ≤ b)
    (hlen : b - a ≤ 2 * Real.pi) :
    μH[1] (circlePt x r '' Set.Ioo a b) = ENNReal.ofReal ((b - a) * r) := by
  rcases eq_or_lt_of_le hab with rfl | _
  · simp
  · have : NullSingletonClass (μH[1] : Measure Plane) :=
      Measure.nullSingletonClass_hausdorff Plane zero_lt_one
    have hIcc : Set.Icc a b = Set.Ioo a b ∪ {a, b} := by
      ext t; simp only [mem_Icc, mem_union, mem_Ioo, mem_insert_iff, mem_singleton_iff]; grind
    have hnull : μH[1] (circlePt x r '' ({a, b} : Set ℝ)) = 0 :=
      ((Set.toFinite {a, b}).image (circlePt x r)).measure_zero μH[1]
    rw [← hausdorffMeasure_circlePt_image_Icc x hr hab hlen]
    refine le_antisymm (measure_mono (image_mono Ioo_subset_Icc_self)) ?_
    rw [hIcc, image_union]; exact (measure_union_le _ _).trans_eq (by rw [hnull, add_zero])
/-- An open circular arc on $\partial B(x, r)$ ($r > 0$) of angular length $b - a \le 2\pi$. -/
def IsOpenCircleArc (x : Plane) (r : ℝ) (I : Set Plane) : Prop :=
  0 < r ∧ ∃ a b : ℝ, a < b ∧ b - a ≤ 2 * Real.pi ∧ I = circlePt x r '' Set.Ioo a b
/-- Unfolding characterization of `IsOpenCircleArc`. -/
theorem isOpenCircleArc_def (x : Plane) (r : ℝ) (I : Set Plane) :
    IsOpenCircleArc x r I ↔
      0 < r ∧ ∃ a b : ℝ, a < b ∧ b - a ≤ 2 * Real.pi ∧ I = circlePt x r '' Set.Ioo a b := by rfl
/-- Maximum $\mathcal{H}^1$-measure among open circular arcs on $\partial B(x, r)$ inside $U$. -/
noncomputable def maxOpenArcMeasure (U : Set Plane) (x : Plane) (r : ℝ) : ℝ :=
  sSup ((fun I ↦ (μH[1] I).toReal) '' {I : Set Plane | IsOpenCircleArc x r I ∧ I ⊆ U})
/-- Unfolding identity for `maxOpenArcMeasure`. -/
theorem maxOpenArcMeasure_def (U : Set Plane) (x : Plane) (r : ℝ) :
    maxOpenArcMeasure U x r =
      sSup ((fun I ↦ (μH[1] I).toReal) '' {I : Set Plane | IsOpenCircleArc x r I ∧ I ⊆ U}) := by rfl
/-- Every open circular arc $I \subseteq U$ has measure at most `maxOpenArcMeasure U x r`. -/
theorem le_maxOpenArcMeasure {I : Set Plane} (hI : IsOpenCircleArc x r I) (hIU : I ⊆ U) :
    (μH[1] I).toReal ≤ maxOpenArcMeasure U x r :=
  le_csSup ⟨max 0 (2 * Real.pi * r), by
    rintro _ ⟨_, ⟨⟨hr, a, b, hab, hlen, rfl⟩, _⟩, rfl⟩; dsimp only
    rw [hausdorffMeasure_circlePt_image_Ioo x hr.le hab.le hlen,
      ENNReal.toReal_ofReal (by positivity)]
    exact (by nlinarith : (b - a) * r ≤ 2 * Real.pi * r).trans (le_max_right _ _)⟩
    ⟨I, ⟨hI, hIU⟩, rfl⟩
/-- If `maxOpenArcMeasure U x r > 0`, then $r > 0$ and $\partial B(x, r) \cap U$ is nonempty. -/
theorem nonempty_sphere_inter_of_maxOpenArcMeasure_pos (hpos : 0 < maxOpenArcMeasure U x r) :
    0 < r ∧ (Metric.sphere x r ∩ U).Nonempty := by
  rw [maxOpenArcMeasure_def] at hpos
  have hne : ((fun I ↦ (μH[1] I).toReal) '' {I | IsOpenCircleArc x r I ∧ I ⊆ U}).Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty.mp hemp, Real.sSup_empty] at hpos; linarith
  obtain ⟨_, ⟨_, ⟨⟨hr, a, b, hab, _, rfl⟩, hIU⟩, rfl⟩⟩ := hne
  exact ⟨hr, ⟨circlePt x r ((a + b) / 2), circlePt_mem_sphere x hr.le _,
    hIU ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, rfl⟩⟩⟩
/-- Shift an open arc avoiding `circlePt x r θ₀` into $[\theta_0, \theta_0 + 2\pi]$. -/
theorem circlePt_shift_arc {θ₀ a' b' : ℝ} (hab : a' < b')
    (havoid : circlePt x r θ₀ ∉ circlePt x r '' Set.Ioo a' b') :
    ∃ a'' b'' : ℝ, θ₀ ≤ a'' ∧ a'' < b'' ∧ b'' ≤ θ₀ + 2 * Real.pi ∧ b'' - a'' = b' - a' ∧
      circlePt x r '' Set.Ioo a'' b'' = circlePt x r '' Set.Ioo a' b' := by
  let k : ℤ := ⌊(a' - θ₀) / (2 * Real.pi)⌋
  have hk_le : (k : ℝ) * (2 * Real.pi) ≤ a' - θ₀ :=
    (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le _)
  have hk_lt : a' - θ₀ < ((k : ℝ) + 1) * (2 * Real.pi) :=
    (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one _)
  let a'' := a' - k * (2 * Real.pi); let b'' := b' - k * (2 * Real.pi)
  have hb''_le : b'' ≤ θ₀ + 2 * Real.pi := le_of_not_gt fun hgt ↦ havoid
    ⟨θ₀ + (k + 1 : ℤ) * (2 * Real.pi),
      ⟨by push_cast; linarith, by dsimp [b''] at hgt; push_cast; linarith⟩,
      circlePt_add_int_mul_two_pi x r θ₀ (k + 1)⟩
  refine ⟨a'', b'', by dsimp [a'']; linarith, by dsimp [a'', b'']; linarith, hb''_le,
    by dsimp [a'', b'']; ring, ?_⟩
  ext p; simp only [mem_image, mem_Ioo]; exact
    ⟨fun ⟨t, ⟨h1, h2⟩, hp⟩ ↦ ⟨t + k * (2 * Real.pi),
      ⟨by dsimp [a''] at h1; linarith, by dsimp [b''] at h2; linarith⟩,
      hp ▸ circlePt_add_int_mul_two_pi x r t k⟩,
     fun ⟨t, ⟨h1, h2⟩, hp⟩ ↦ ⟨t - k * (2 * Real.pi),
      ⟨by dsimp [a'']; linarith, by dsimp [b'']; linarith⟩,
      hp ▸ by simpa [sub_eq_add_neg] using circlePt_add_int_mul_two_pi x r t (-k)⟩⟩
/-- **Attainment of `maxOpenArcMeasure` on open sets.** -/
theorem exists_maxOpenArcMeasure_attained (hU : IsOpen U) (hr : 0 < r)
    (hinter : (Metric.sphere x r ∩ U).Nonempty) (hcompl : (Metric.sphere x r \ U).Nonempty) :
    ∃ a b : ℝ, a < b ∧ b - a ≤ 2 * Real.pi ∧
      circlePt x r '' Set.Ioo a b ⊆ Metric.sphere x r ∩ U ∧
      circlePt x r a ∈ Metric.sphere x r \ U ∧ circlePt x r b ∈ Metric.sphere x r \ U ∧
      (∀ p ∈ circlePt x r '' Set.Ioo a b,
        connectedComponentIn (Metric.sphere x r ∩ U) p = circlePt x r '' Set.Ioo a b) ∧
      (μH[1] (circlePt x r '' Set.Ioo a b)).toReal = maxOpenArcMeasure U x r := by
  obtain ⟨p₀, hp₀S, hp₀U⟩ := hcompl
  obtain ⟨θ₀, _, hθ₀⟩ := circlePt_image_Icc_two_pi x hr.le 0 ▸ hp₀S
  let W : Set ℝ := Set.Ioo θ₀ (θ₀ + 2 * Real.pi) ∩ circlePt x r ⁻¹' U
  have hWopen : IsOpen W := isOpen_Ioo.inter (hU.preimage (continuous_circlePt x r))
  obtain ⟨p₁, hp₁S, hp₁U⟩ := hinter
  obtain ⟨θ₁, hθ₁Icc, hθ₁⟩ := circlePt_image_Icc_two_pi x hr.le θ₀ ▸ hp₁S
  have hθ₁W : θ₁ ∈ W := ⟨⟨hθ₁Icc.1.lt_of_ne fun h ↦ hp₀U (by rwa [← hθ₀, h, hθ₁]),
    hθ₁Icc.2.lt_of_ne fun h ↦ hp₀U (by rwa [← hθ₀, ← circlePt_add_two_pi x r θ₀, ← h, hθ₁])⟩,
    by simpa [mem_preimage, hθ₁] using hp₁U⟩
  let P : Set (ℝ × ℝ) := (Set.Icc θ₀ (θ₀ + 2 * Real.pi) ×ˢ Set.Icc θ₀ (θ₀ + 2 * Real.pi)) ∩
    ({q : ℝ × ℝ | q.1 ≤ q.2} ∩ {q : ℝ × ℝ | Set.Ioo q.1 q.2 ⊆ W})
  have hclosed_sub : IsClosed {q : ℝ × ℝ | Set.Ioo q.1 q.2 ⊆ W} := by
    rw [show {q : ℝ × ℝ | Set.Ioo q.1 q.2 ⊆ W} =
        ⋂ (t : ℝ) (_ : t ∉ W), ({q : ℝ × ℝ | q.1 < t ∧ t < q.2})ᶜ by
      ext q; simp only [mem_ofPred_eq, subset_def, mem_Ioo, mem_iInter, mem_compl_iff]
      exact ⟨fun h t htW htq ↦ htW (h t htq), fun h t htq ↦ by_contra fun htW ↦ h t htW htq⟩]
    exact isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦
      ((isOpen_lt (f := Prod.fst) continuous_fst continuous_const).inter
        (isOpen_lt (g := Prod.snd) continuous_const continuous_snd)).isClosed_compl
  have hmemP {u v : ℝ} (hu : θ₀ ≤ u ∧ u ≤ θ₀ + 2 * Real.pi)
      (hv : θ₀ ≤ v ∧ v ≤ θ₀ + 2 * Real.pi) (huv : u ≤ v) (hw : Set.Ioo u v ⊆ W) : (u, v) ∈ P :=
    ⟨⟨hu, hv⟩, huv, hw⟩
  obtain ⟨⟨a, b⟩, hPab, hmax⟩ := ((isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_le continuous_fst continuous_snd).inter hclosed_sub)).exists_isMaxOn
    ⟨(θ₀, θ₀), hmemP ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨le_rfl, by linarith [Real.pi_pos]⟩
      le_rfl (by simp)⟩ (f := fun q ↦ q.2 - q.1) (continuous_snd.sub continuous_fst).continuousOn
  have haIcc : θ₀ ≤ a ∧ a ≤ θ₀ + 2 * Real.pi := hPab.1.1
  have hbIcc : θ₀ ≤ b ∧ b ≤ θ₀ + 2 * Real.pi := hPab.1.2
  have habW : Set.Ioo a b ⊆ W := hPab.2.2
  have ball_W {c : ℝ} (hc : c ∈ W) :
      ∃ δ > 0, θ₀ ≤ c - δ ∧ c + δ ≤ θ₀ + 2 * Real.pi ∧ Set.Ioo (c - δ) (c + δ) ⊆ W := by
    obtain ⟨δ, hδ, hI⟩ := Metric.isOpen_iff.mp hWopen c hc; rw [Real.ball_eq_Ioo] at hI
    have he := (Set.Ioo_subset_Ioo_iff (by linarith)).mp (hI.trans inter_subset_left)
    exact ⟨δ, hδ, he.1, he.2, hI⟩
  obtain ⟨δ₁, hδ₁, hδ₁_lo, hδ₁_hi, hI₁⟩ := ball_W hθ₁W
  have hab : a < b := by
    have hle : (θ₁ + δ₁) - (θ₁ - δ₁) ≤ b - a :=
      hmax (hmemP ⟨hδ₁_lo, by linarith [hθ₁W.1.2]⟩
        ⟨by linarith [hθ₁W.1.1], hδ₁_hi⟩ (by linarith) hI₁)
    linarith
  have hlen_ab : b - a ≤ 2 * Real.pi := by linarith [haIcc.1, hbIcc.2]
  have ha_notW : a ∉ W := fun haW ↦ by
    obtain ⟨δ, hδ, hlo, _, hIa⟩ := ball_W haW
    have hle : b - (a - δ) ≤ b - a :=
      hmax (hmemP ⟨hlo, by linarith [haIcc.2]⟩ hbIcc (by linarith)
        fun u hu ↦ (le_or_gt u a).elim (fun h ↦ hIa ⟨hu.1, by linarith⟩) fun h ↦ habW ⟨h, hu.2⟩)
    linarith
  have hb_notW : b ∉ W := fun hbW ↦ by
    obtain ⟨δ, hδ, _, hhi, hIb⟩ := ball_W hbW
    have hle : (b + δ) - a ≤ b - a :=
      hmax (hmemP haIcc ⟨by linarith [hbIcc.1], hhi⟩ (by linarith)
        fun u hu ↦ (lt_or_ge u b).elim (fun h ↦ habW ⟨hu.1, h⟩) fun h ↦ hIb ⟨by linarith, hu.2⟩)
    linarith
  have ha_notU : circlePt x r a ∉ U := (eq_or_lt_of_le haIcc.1).elim (fun h ↦ h ▸ hθ₀ ▸ hp₀U)
    fun h haU ↦ ha_notW ⟨⟨h, hab.trans_le hbIcc.2⟩, haU⟩
  have hb_notU : circlePt x r b ∉ U := (eq_or_lt_of_le hbIcc.2).elim
    (fun h ↦ by rwa [h, circlePt_add_two_pi, hθ₀])
    fun h hbU ↦ hb_notW ⟨⟨haIcc.1.trans_lt hab, h⟩, hbU⟩
  let I₀ := circlePt x r '' Set.Ioo a b
  have hI₀_sub : I₀ ⊆ Metric.sphere x r ∩ U := fun _ ⟨θ, hθ, h⟩ ↦
    h ▸ ⟨circlePt_mem_sphere x hr.le θ, (habW hθ).2⟩
  have hI₀_comp : ∀ p ∈ I₀, connectedComponentIn (Metric.sphere x r ∩ U) p = I₀ := fun p hp ↦ by
    refine Subset.antisymm ?_ (((isConnected_Ioo hab).image _
      (continuous_circlePt x r).continuousOn).isPreconnected.subset_connectedComponentIn hp hI₀_sub)
    let S := connectedComponentIn (Metric.sphere x r ∩ U) p
    have hS_sub : S ⊆ Metric.sphere x r ∩ U := connectedComponentIn_subset _ p
    let K₁ := circlePt x r '' Set.Icc a b; let K₂ := circlePt x r '' Set.Icc b (a + 2 * Real.pi)
    have hS_union : S ⊆ K₁ ∪ K₂ := fun q hq ↦ by
      have hqS := (hS_sub hq).1
      rwa [← circlePt_image_Icc_two_pi x hr.le a, ← Icc_union_Icc_eq_Icc hab.le (by linarith),
        image_union] at hqS
    obtain ⟨θp, hθp, hpeq⟩ := hp
    have hSK₁_ne : (S ∩ K₁).Nonempty :=
      ⟨p, mem_connectedComponentIn (hI₀_sub ⟨θp, hθp, hpeq⟩), ⟨θp, Ioo_subset_Icc_self hθp, hpeq⟩⟩
    have hSK₁K₂ : S ∩ (K₁ ∩ K₂) = ∅ := eq_empty_of_forall_notMem fun q
        ⟨hqS, ⟨u₁, hu₁, hqu₁⟩, ⟨u₂, hu₂, hqu₂⟩⟩ ↦ by
      have hqU := (hS_sub hqS).2
      rcases eq_or_lt_of_le hu₁.1 with rfl | hu₁_gt; · exact ha_notU (hqu₁.symm ▸ hqU)
      rcases eq_or_lt_of_le hu₁.2 with rfl | hu₁_lt; · exact hb_notU (hqu₁.symm ▸ hqU)
      rcases eq_or_lt_of_le hu₂.2 with rfl | hu₂_lt
      · rw [circlePt_add_two_pi] at hqu₂
        linarith [injOn_circlePt_Ico x hr a ⟨hu₁_gt.le, hu₁_lt.trans_le (by linarith)⟩
          ⟨le_rfl, by linarith [Real.pi_pos]⟩ (hqu₁.trans hqu₂.symm)]
      · linarith [hu₂.1, injOn_circlePt_Ico x hr a ⟨hu₁_gt.le, hu₁_lt.trans_le (by linarith)⟩
          ⟨hab.le.trans hu₂.1, hu₂_lt⟩ (hqu₁.trans hqu₂.symm)]
    have hSK₂ : ¬ (S ∩ K₂).Nonempty := fun hne₂ ↦ not_nonempty_empty (hSK₁K₂ ▸
      isPreconnected_closed_iff.mp isPreconnected_connectedComponentIn K₁ K₂
        (isCompact_Icc.image (continuous_circlePt x r)).isClosed
        (isCompact_Icc.image (continuous_circlePt x r)).isClosed hS_union hSK₁_ne hne₂)
    intro q hq; rcases hS_union hq with ⟨θ, hθ, rfl⟩ | hqK₂
    · exact ⟨θ, ⟨hθ.1.lt_of_ne fun h ↦ ha_notU (h ▸ (hS_sub hq).2),
        hθ.2.lt_of_ne fun h ↦ hb_notU (h ▸ (hS_sub hq).2)⟩, rfl⟩
    · exact (hSK₂ ⟨q, hq, hqK₂⟩).elim
  have hI₀_arc : IsOpenCircleArc x r I₀ := ⟨hr, a, b, hab, hlen_ab, rfl⟩
  have hI₀_meas : (μH[1] I₀).toReal = (b - a) * r := by
    rw [hausdorffMeasure_circlePt_image_Ioo x hr.le hab.le hlen_ab,
      ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hab.le) hr.le)]
  refine ⟨a, b, hab, hlen_ab, hI₀_sub, ⟨circlePt_mem_sphere x hr.le a, ha_notU⟩,
    ⟨circlePt_mem_sphere x hr.le b, hb_notU⟩, hI₀_comp,
    le_antisymm (le_maxOpenArcMeasure hI₀_arc (hI₀_sub.trans inter_subset_right)) ?_⟩
  rw [maxOpenArcMeasure_def]
  refine csSup_le ⟨(μH[1] I₀).toReal, ⟨I₀, ⟨hI₀_arc, hI₀_sub.trans inter_subset_right⟩, rfl⟩⟩ ?_
  rintro _ ⟨I', ⟨⟨_, a', b', hab', hlen', rfl⟩, hI'U⟩, rfl⟩
  obtain ⟨a'', b'', ha'', hab'', hb'', hdiff_eq, himg_eq⟩ :=
    circlePt_shift_arc hab' (fun hmem ↦ hp₀U (hθ₀ ▸ hI'U hmem))
  change (μH[1] (circlePt x r '' Set.Ioo a' b')).toReal ≤ (μH[1] I₀).toReal
  rw [hausdorffMeasure_circlePt_image_Ioo x hr.le hab'.le hlen',
    ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hab'.le) hr.le), hI₀_meas, ← hdiff_eq]
  exact mul_le_mul_of_nonneg_right (hmax (hmemP ⟨ha'', hab''.le.trans hb''⟩
    ⟨ha''.trans hab''.le, hb''⟩ hab''.le fun u hu ↦
    ⟨⟨ha''.trans_lt hu.1, hu.2.trans_le hb''⟩, hI'U (himg_eq ▸ ⟨u, hu, rfl⟩)⟩)) hr.le

/-- **The Carleson $\varepsilon$-function** on a planar domain $\Omega \subseteq \mathbb{R}^2$. -/
noncomputable def carlesonEpsilon (Ω : Set Plane) (x : Plane) (r : ℝ) : ℝ :=
  r⁻¹ * max |Real.pi * r - maxOpenArcMeasure Ω x r|
    |Real.pi * r - maxOpenArcMeasure (exteriorDomain Ω) x r|
/-- Unfolding identity for `carlesonEpsilon`. -/
theorem carlesonEpsilon_def (Ω : Set Plane) (x : Plane) (r : ℝ) :
    carlesonEpsilon Ω x r = r⁻¹ * max |Real.pi * r - maxOpenArcMeasure Ω x r|
      |Real.pi * r - maxOpenArcMeasure (exteriorDomain Ω) x r| := by rfl
/-- For $r \ge 0$, `carlesonEpsilon Ω x r` is nonnegative. -/
theorem carlesonEpsilon_nonneg (Ω : Set Plane) (x : Plane) (hr : 0 ≤ r) :
    0 ≤ carlesonEpsilon Ω x r :=
  mul_nonneg (inv_nonneg.mpr hr) ((abs_nonneg _).trans (le_max_left _ _))
/-- Bounding `carlesonEpsilon Ω x r ≤ c` for $r > 0$ bounds both `maxOpenArcMeasure` terms. -/
theorem maxOpenArcMeasure_bounds_of_carlesonEpsilon_le (hr : 0 < r)
    (hε : carlesonEpsilon Ω x r ≤ c) :
    (Real.pi * r - c * r ≤ maxOpenArcMeasure Ω x r ∧
      maxOpenArcMeasure Ω x r ≤ Real.pi * r + c * r) ∧
    (Real.pi * r - c * r ≤ maxOpenArcMeasure (exteriorDomain Ω) x r ∧
      maxOpenArcMeasure (exteriorDomain Ω) x r ≤ Real.pi * r + c * r) := by
  have hmul : max |Real.pi * r - maxOpenArcMeasure Ω x r|
      |Real.pi * r - maxOpenArcMeasure (exteriorDomain Ω) x r| ≤ c * r := by
    have h1 := mul_le_mul_of_nonneg_left hε hr.le
    rw [carlesonEpsilon_def, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at h1; linarith
  have hplus := abs_le.mp ((le_max_left _ _).trans hmul)
  have hminus := abs_le.mp ((le_max_right _ _).trans hmul)
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-! ### 3. $\beta$-numbers, tangent points, Reifenberg-flatness, and $C^{1,\gamma}$ manifolds -/

/-- Predicate that an affine subspace $L \subseteq \mathbb{R}^2$ is a 1-dimensional affine line. -/
def IsAffineLine (L : AffineSubspace ℝ Plane) : Prop := Module.finrank ℝ L.direction = 1
/-- Unfolding characterization of `IsAffineLine`. -/
@[simp, grind =] theorem isAffineLine_iff :
    IsAffineLine L ↔ Module.finrank ℝ L.direction = 1 := by rfl
/-- The direction of an affine line is nontrivial. -/
theorem IsAffineLine.direction_ne_bot (hL : IsAffineLine L) : L.direction ≠ ⊥ := fun h ↦ by
  rw [isAffineLine_iff, h, finrank_bot] at hL; exact zero_ne_one hL
private lemma finrank_span_stdUnitVec :
    Module.finrank ℝ (ℝ ∙ (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ) : Plane)) = 1 :=
  finrank_span_singleton fun h ↦ by have h0 := congrArg (fun v : Plane ↦ v 0) h; norm_num at h0
/-- **Jones $\beta$-numbers** of $\Gamma \subseteq \mathbb{R}^2$ at $(x, r)$. -/
noncomputable def jonesBeta (Γ : Set Plane) (x : Plane) (r : ℝ) : ℝ :=
  r⁻¹ * sInf ((fun L : AffineSubspace ℝ Plane ↦
    sSup ((fun y ↦ Metric.infDist y (L : Set Plane)) '' (Γ ∩ Metric.ball x r))) ''
    {L | IsAffineLine L ∧ ((L : Set Plane) ∩ Metric.ball x r).Nonempty})
/-- Unfolding identity for `jonesBeta`. -/
theorem jonesBeta_def (Γ : Set Plane) (x : Plane) (r : ℝ) :
    jonesBeta Γ x r = r⁻¹ * sInf ((fun L : AffineSubspace ℝ Plane ↦
      sSup ((fun y ↦ Metric.infDist y (L : Set Plane)) '' (Γ ∩ Metric.ball x r))) ''
      {L | IsAffineLine L ∧ ((L : Set Plane) ∩ Metric.ball x r).Nonempty}) := by rfl
/-- For $r \ge 0$, `jonesBeta Γ x r` is nonnegative. -/
theorem jonesBeta_nonneg (Γ : Set Plane) (x : Plane) (hr : 0 ≤ r) : 0 ≤ jonesBeta Γ x r :=
  mul_nonneg (inv_nonneg.mpr hr) (Real.sInf_nonneg (by
    rintro _ ⟨_, _, rfl⟩; exact Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact infDist_nonneg)))
/-- Upper bound on `jonesBeta Γ x r` from a single affine line $L$ meeting $B(x, r)$. -/
theorem jonesBeta_le_of_affineLine {B : ℝ} (hr : 0 < r) (hB : 0 ≤ B) (hL : IsAffineLine L)
    (hinter : ((L : Set Plane) ∩ Metric.ball x r).Nonempty)
    (hdist : ∀ y ∈ Γ ∩ Metric.ball x r, Metric.infDist y (L : Set Plane) ≤ B) :
    jonesBeta Γ x r ≤ r⁻¹ * B := by
  rw [jonesBeta_def]
  have hbdd : BddBelow ((fun L' : AffineSubspace ℝ Plane ↦
      sSup ((fun y ↦ Metric.infDist y (L' : Set Plane)) '' (Γ ∩ Metric.ball x r))) ''
      {L' | IsAffineLine L' ∧ ((L' : Set Plane) ∩ Metric.ball x r).Nonempty}) := ⟨0, by
    rintro _ ⟨_, _, rfl⟩; exact Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact infDist_nonneg)⟩
  exact mul_le_mul_of_nonneg_left ((csInf_le hbdd ⟨L, ⟨hL, hinter⟩, rfl⟩).trans
    (Real.sSup_le (by rintro _ ⟨y, hy, rfl⟩; exact hdist y hy) hB)) (inv_nonneg.mpr hr.le)
/-- Extraction of an approximating affine line from a strict bound `jonesBeta Γ x r < ε`. -/
theorem exists_affineLine_of_jonesBeta_lt (hr : 0 < r) (hβ : jonesBeta Γ x r < ε) :
    ∃ L : AffineSubspace ℝ Plane, IsAffineLine L ∧ ((L : Set Plane) ∩ Metric.ball x r).Nonempty ∧
      ∀ y ∈ Γ ∩ Metric.ball x r, Metric.infDist y (L : Set Plane) ≤ r * ε := by
  rw [jonesBeta_def, inv_mul_lt_iff₀ hr] at hβ
  have hne : ({L : AffineSubspace ℝ Plane |
      IsAffineLine L ∧ ((L : Set Plane) ∩ Metric.ball x r).Nonempty}).Nonempty :=
    ⟨AffineSubspace.mk' x (ℝ ∙ (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ) : Plane)),
      by rw [isAffineLine_iff, AffineSubspace.direction_mk']; exact finrank_span_stdUnitVec,
      ⟨x, AffineSubspace.self_mem_mk' _ _, mem_ball_self hr⟩⟩
  obtain ⟨_, ⟨L, hLmem, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hne.image _) hβ
  obtain ⟨q, hqL, _⟩ := hLmem.2
  have hbdd : BddAbove ((fun y ↦ Metric.infDist y (L : Set Plane)) '' (Γ ∩ Metric.ball x r)) :=
    ⟨dist x q + r, by
      rintro _ ⟨z, ⟨_, hzB⟩, rfl⟩
      exact (infDist_le_dist_of_mem hqL).trans
        ((dist_triangle z x q).trans (by linarith [mem_ball.mp hzB]))⟩
  exact ⟨L, hLmem.1, hLmem.2, fun y hy ↦ (le_csSup hbdd ⟨y, hy, rfl⟩).trans hlt.le⟩
/-- Directed Hausdorff excess $\sup_{y \in E} \mathrm{dist}(y, F)$. -/
noncomputable def directedExcess (E F : Set Plane) : ℝ := sSup ((fun y ↦ Metric.infDist y F) '' E)
/-- Unfolding identity for `directedExcess`. -/
theorem directedExcess_def (E F : Set Plane) :
    directedExcess E F = sSup ((fun y ↦ Metric.infDist y F) '' E) := by rfl
/-- Upper bound on `directedExcess E F` from a pointwise `infDist` bound ($B \ge 0$). -/
theorem directedExcess_le {E F : Set Plane} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ y ∈ E, Metric.infDist y F ≤ B) : directedExcess E F ≤ B :=
  Real.sSup_le (by rintro _ ⟨y, hy, rfl⟩; exact h y hy) hB
/-- Pointwise `infDist` bound from `directedExcess E F` when $E$ is bounded. -/
theorem infDist_le_directedExcess {E F : Set Plane} (hE : Bornology.IsBounded E) (hy : y ∈ E) :
    Metric.infDist y F ≤ directedExcess E F := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · simp [directedExcess, Real.sSup_nonneg]
  · obtain ⟨R, hR⟩ := hE.subset_ball q
    exact le_csSup ⟨max 0 R, by
      rintro _ ⟨z, hz, rfl⟩
      exact (infDist_le_dist_of_mem hq).trans ((mem_ball.mp (hR hz)).le.trans (le_max_right 0 R))⟩
      ⟨y, hy, rfl⟩
/-- Bilateral Hausdorff excess $D[E, F] = \sup_{y \in E} d(y, F) + \sup_{y \in F} d(y, E)$. -/
noncomputable def bilateralExcess (E F : Set Plane) : ℝ := directedExcess E F + directedExcess F E
/-- Unfolding identity for `bilateralExcess`. -/
theorem bilateralExcess_def (E F : Set Plane) :
    bilateralExcess E F = directedExcess E F + directedExcess F E := by rfl
/-- `bilateralExcess` is nonnegative. -/
theorem bilateralExcess_nonneg (E F : Set Plane) : 0 ≤ bilateralExcess E F :=
  add_nonneg (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact infDist_nonneg))
    (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact infDist_nonneg))
/-- A point $x \in \Gamma$ is a **tangent point** of $\Gamma \subseteq \mathbb{R}^2$ if there is a
1-dimensional subspace $L \subseteq \mathbb{R}^2$ such that the normalized bilateral Hausdorff
excess between $\Gamma \cap B(x, r)$ and $(x + L) \cap B(x, r)$ tends to $0$ as $r \to 0^+$. -/
def IsTangentPoint (Γ : Set Plane) (x : Plane) : Prop :=
  x ∈ Γ ∧ ∃ L : Submodule ℝ Plane, Module.finrank ℝ L = 1 ∧
    Tendsto (fun r : ℝ ↦ r⁻¹ * bilateralExcess (Γ ∩ Metric.ball x r)
      ((AffineSubspace.mk' x L : Set Plane) ∩ Metric.ball x r)) (𝓝[>] 0) (𝓝 0)
/-- Unfolding characterization of `IsTangentPoint`. -/
theorem isTangentPoint_def (Γ : Set Plane) (x : Plane) :
    IsTangentPoint Γ x ↔ x ∈ Γ ∧ ∃ L : Submodule ℝ Plane, Module.finrank ℝ L = 1 ∧
      Tendsto (fun r : ℝ ↦ r⁻¹ * bilateralExcess (Γ ∩ Metric.ball x r)
        ((AffineSubspace.mk' x L : Set Plane) ∩ Metric.ball x r)) (𝓝[>] 0) (𝓝 0) := by rfl
/-- **Carleson's $\varepsilon^2$-conjecture**: for every planar Jordan domain $\Omega$,
$\mathcal{H}^1$-almost every $x \in \partial\Omega$ is a tangent point of $\partial\Omega$ if and
only if $\int_0^1 \varepsilon(x, r)^2 \frac{dr}{r} < \infty$. -/
def CarlesonEpsilonSqConjecture : Prop :=
  ∀ Ω : Set Plane, IsPlanarJordanDomain Ω → ∀ᵐ x ∂(μH[1].restrict (frontier Ω)),
    IsTangentPoint (frontier Ω) x ↔
      ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (carlesonEpsilon Ω x r ^ 2 / r) < ⊤
/-- Unfolding characterization of `CarlesonEpsilonSqConjecture`. -/
theorem carlesonEpsilonSqConjecture_def :
    CarlesonEpsilonSqConjecture ↔ ∀ Ω : Set Plane, IsPlanarJordanDomain Ω →
      ∀ᵐ x ∂(μH[1].restrict (frontier Ω)), IsTangentPoint (frontier Ω) x ↔
        ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (carlesonEpsilon Ω x r ^ 2 / r) < ⊤ := by rfl
/-- **Bilateral $\beta$-numbers** $b\beta(x, r)$ minimizing bilateral excess over 1D subspaces. -/
noncomputable def bilateralBeta (Γ : Set Plane) (x : Plane) (r : ℝ) : ℝ :=
  r⁻¹ * sInf ((fun V : Submodule ℝ Plane ↦ bilateralExcess (Γ ∩ Metric.ball x r)
    ((AffineSubspace.mk' x V : Set Plane) ∩ Metric.ball x r)) ''
    {V : Submodule ℝ Plane | Module.finrank ℝ V = 1})
/-- Unfolding identity for `bilateralBeta`. -/
theorem bilateralBeta_def (Γ : Set Plane) (x : Plane) (r : ℝ) :
    bilateralBeta Γ x r = r⁻¹ * sInf ((fun V : Submodule ℝ Plane ↦
      bilateralExcess (Γ ∩ Metric.ball x r)
        ((AffineSubspace.mk' x V : Set Plane) ∩ Metric.ball x r)) ''
      {V : Submodule ℝ Plane | Module.finrank ℝ V = 1}) := by rfl
/-- For $r \ge 0$, `bilateralBeta Γ x r` is nonnegative. -/
theorem bilateralBeta_nonneg (Γ : Set Plane) (x : Plane) (hr : 0 ≤ r) : 0 ≤ bilateralBeta Γ x r :=
  mul_nonneg (inv_nonneg.mpr hr)
    (Real.sInf_nonneg (by rintro _ ⟨_, _, rfl⟩; exact bilateralExcess_nonneg _ _))
/-- Upper bound on `bilateralBeta Γ x r` from a 1D subspace $V \subseteq \mathbb{R}^2$. -/
theorem bilateralBeta_le_of_submodule (hr : 0 ≤ r) {V : Submodule ℝ Plane}
    (hV : Module.finrank ℝ V = 1) :
    bilateralBeta Γ x r ≤ r⁻¹ * bilateralExcess (Γ ∩ Metric.ball x r)
      ((AffineSubspace.mk' x V : Set Plane) ∩ Metric.ball x r) :=
  mul_le_mul_of_nonneg_left
    (csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact bilateralExcess_nonneg _ _⟩ ⟨V, hV, rfl⟩)
    (inv_nonneg.mpr hr)
/-- Extraction of a 1D subspace from a strict bound `bilateralBeta Γ x r < δ` ($r > 0$). -/
theorem exists_submodule_of_bilateralBeta_lt (hr : 0 < r) (hβ : bilateralBeta Γ x r < δ) :
    ∃ V : Submodule ℝ Plane, Module.finrank ℝ V = 1 ∧ bilateralExcess (Γ ∩ Metric.ball x r)
      ((AffineSubspace.mk' x V : Set Plane) ∩ Metric.ball x r) < r * δ := by
  rw [bilateralBeta_def, inv_mul_lt_iff₀ hr] at hβ
  have hne : ({V : Submodule ℝ Plane | Module.finrank ℝ V = 1}).Nonempty :=
    ⟨ℝ ∙ (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ) : Plane), finrank_span_stdUnitVec⟩
  obtain ⟨_, ⟨V, hV, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hne.image _) hβ
  exact ⟨V, hV, hlt⟩
private lemma bilateralBeta_le_three (Γ : Set Plane) (x : Plane) (hr : 0 < r) :
    bilateralBeta Γ x r ≤ 3 := by
  let V₀ := ℝ ∙ (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ) : Plane)
  have hxF : x ∈ (AffineSubspace.mk' x V₀ : Set Plane) ∩ Metric.ball x r :=
    ⟨AffineSubspace.self_mem_mk' x V₀, mem_ball_self hr⟩
  have hd1 := directedExcess_le hr.le fun y (hy : y ∈ Γ ∩ Metric.ball x r) ↦
    (infDist_le_dist_of_mem hxF).trans (mem_ball.mp hy.2).le
  have hd2 : directedExcess ((AffineSubspace.mk' x V₀ : Set Plane) ∩ Metric.ball x r)
      (Γ ∩ Metric.ball x r) ≤ 2 * r := directedExcess_le (by positivity) fun z hz ↦ by
    rcases (Γ ∩ Metric.ball x r).eq_empty_or_nonempty with hemp | ⟨w, hw⟩
    · rw [hemp]; simp [hr.le]
    · exact (infDist_le_dist_of_mem hw).trans ((dist_triangle z x w).trans
        (by linarith [mem_ball.mp hz.2, mem_ball.mp hw.2, dist_comm x w]))
  calc bilateralBeta Γ x r ≤ r⁻¹ * (r + 2 * r) :=
        (bilateralBeta_le_of_submodule hr.le finrank_span_stdUnitVec).trans
          (mul_le_mul_of_nonneg_left (add_le_add hd1 hd2) (inv_nonneg.mpr hr.le))
    _ = 3 := by field_simp; ring
/-- A closed set $\Gamma \subseteq \mathbb{R}^2$ is **$\delta$-Reifenberg-flat** of dimension 1. -/
def IsReifenbergFlat (δ : ℝ) (Γ : Set Plane) : Prop :=
  IsClosed Γ ∧ ∀ K ⊆ Γ, IsCompact K → ∃ r_K > 0, ∀ x ∈ K, ∀ r, 0 < r → r ≤ r_K →
    bilateralBeta Γ x r ≤ δ
/-- Unfolding characterization of `IsReifenbergFlat`. -/
theorem isReifenbergFlat_def (δ : ℝ) (Γ : Set Plane) :
    IsReifenbergFlat δ Γ ↔ IsClosed Γ ∧ ∀ K ⊆ Γ, IsCompact K →
      ∃ r_K > 0, ∀ x ∈ K, ∀ r, 0 < r → r ≤ r_K → bilateralBeta Γ x r ≤ δ := by rfl
/-- **Reifenberg-flat set with vanishing constant**: $\delta$-Reifenberg-flat for $\delta > 0$. -/
def IsVanishingReifenbergFlat (Γ : Set Plane) : Prop :=
  IsClosed Γ ∧ ∀ K ⊆ Γ, IsCompact K → ∀ δ > 0, ∃ r_K > 0, ∀ x ∈ K, ∀ r, 0 < r → r ≤ r_K →
    bilateralBeta Γ x r ≤ δ
/-- Unfolding characterization of `IsVanishingReifenbergFlat`. -/
theorem isVanishingReifenbergFlat_def (Γ : Set Plane) :
    IsVanishingReifenbergFlat Γ ↔ IsClosed Γ ∧ ∀ K ⊆ Γ, IsCompact K → ∀ δ > 0,
      ∃ r_K > 0, ∀ x ∈ K, ∀ r, 0 < r → r ≤ r_K → bilateralBeta Γ x r ≤ δ := by rfl
/-- Equivalence of `IsVanishingReifenbergFlat` with uniform vanishing on compact subsets. -/
theorem isVanishingReifenbergFlat_iff_tendsto (Γ : Set Plane) :
    IsVanishingReifenbergFlat Γ ↔ IsClosed Γ ∧ ∀ K ⊆ Γ, IsCompact K →
      Tendsto (fun r : ℝ ↦ sSup ((fun x ↦ bilateralBeta Γ x r) '' K)) (𝓝[>] 0) (𝓝 0) := by
  rw [isVanishingReifenbergFlat_def]
  refine and_congr_right fun _ ↦ forall₂_congr fun K _ ↦ imp_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro hall; rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨r_K, hr_K, hbound⟩ := hall (ε / 2) (half_pos hε)
    filter_upwards [Ioc_mem_nhdsGT hr_K] with r hr
    have hnn : 0 ≤ sSup ((fun x ↦ bilateralBeta Γ x r) '' K) :=
      Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; exact bilateralBeta_nonneg Γ x hr.1.le)
    have hle : sSup ((fun x ↦ bilateralBeta Γ x r) '' K) ≤ ε / 2 :=
      Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact hbound x hx r hr.1 hr.2) (by positivity)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]; linarith
  · intro htend δ hδ
    obtain ⟨ε₀, hε₀, hsub⟩ := Metric.mem_nhdsWithin_iff.mp (htend (Metric.ball_mem_nhds 0 hδ))
    refine ⟨ε₀ / 2, half_pos hε₀, fun x hx r hr0 hrle ↦ ?_⟩
    have hlt : dist (sSup ((fun y ↦ bilateralBeta Γ y r) '' K)) 0 < δ :=
      hsub ⟨by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr0]; linarith, hr0⟩
    rw [Real.dist_eq, sub_zero] at hlt
    have hbdd : BddAbove ((fun y ↦ bilateralBeta Γ y r) '' K) :=
      ⟨3, by rintro _ ⟨y, _, rfl⟩; exact bilateralBeta_le_three Γ y hr0⟩
    exact (le_csSup hbdd ⟨x, hx, rfl⟩).trans (lt_of_abs_lt hlt).le
/-- **$C^{1,\gamma}$ 1D submanifold** ($0 < \gamma \le 1$) of $\mathbb{R}^2$. -/
def IsC1HolderSubmanifoldOne (γ : ℝ) (Γ : Set Plane) : Prop :=
  0 < γ ∧ γ ≤ 1 ∧ ∀ x ∈ Γ, ∃ e : OpenPartialHomeomorph Plane (ℝ × ℝ),
    x ∈ e.source ∧ TauCeti.IsSliceChart e (Set.univ ×ˢ {0}) Γ ∧
    ContDiffOn ℝ 1 e e.source ∧ ContDiffOn ℝ 1 e.symm e.target ∧
    (∃ U ∈ 𝓝 x, U ⊆ e.source ∧ ∃ C : ℝ≥0, HolderOnWith C γ.toNNReal (fderiv ℝ e) U) ∧
    (∃ V ∈ 𝓝 (e x), V ⊆ e.target ∧ ∃ C' : ℝ≥0, HolderOnWith C' γ.toNNReal (fderiv ℝ e.symm) V)
/-- Unfolding characterization of `IsC1HolderSubmanifoldOne`. -/
theorem isC1HolderSubmanifoldOne_def (γ : ℝ) (Γ : Set Plane) :
    IsC1HolderSubmanifoldOne γ Γ ↔ 0 < γ ∧ γ ≤ 1 ∧
      ∀ x ∈ Γ, ∃ e : OpenPartialHomeomorph Plane (ℝ × ℝ),
        x ∈ e.source ∧ TauCeti.IsSliceChart e (Set.univ ×ˢ {0}) Γ ∧
        ContDiffOn ℝ 1 e e.source ∧ ContDiffOn ℝ 1 e.symm e.target ∧
        (∃ U ∈ 𝓝 x, U ⊆ e.source ∧ ∃ C : ℝ≥0, HolderOnWith C γ.toNNReal (fderiv ℝ e) U) ∧
        (∃ V ∈ 𝓝 (e x), V ⊆ e.target ∧
          ∃ C' : ℝ≥0, HolderOnWith C' γ.toNNReal (fderiv ℝ e.symm) V) := by rfl
/-- Every $C^{1,\gamma}$ 1D submanifold of $\mathbb{R}^2$ is a $C^1$ embedded 1D submanifold. -/
theorem IsC1HolderSubmanifoldOne.isEmbeddedSubmanifold {γ : ℝ} (hΓ : IsC1HolderSubmanifoldOne γ Γ) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Plane) 1 1 Γ := by
  refine Manifold.isEmbeddedSubmanifold_of_sliceCharts (F := ℝ) (G := ℝ)
    (Module.finrank_self ℝ) (by simp) fun y hy ↦ ?_
  obtain ⟨e, hysrc, hslice, he, hesymm, _, _⟩ := hΓ.2.2 y hy
  exact ⟨e, hysrc, hslice, he.contMDiffOn, hesymm.contMDiffOn⟩

end Papers.arxiv_2410_18422
