module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Slapar, "Polynomial convexity with
   degree bounds", arXiv:2403.14529, https://arxiv.org/abs/2403.14529. Original paper copyright
   (c) 2024 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.PolynomialHull.DegreeHull
public import PaperLib.Analysis.Complex.PolynomialHull.DegreeOne
public import PaperLib.Analysis.Complex.PolynomialHull.Stolzenberg
public import TauCeti.Topology.ComplexProjectiveSpace.Charts

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.UnitInterval

/-!
# Section 1: Introduction — Degree-Bounded Polynomial Hulls and Stolzenberg's Characterization

Formalization of Section 1 of Marko Slapar, *"Polynomial convexity with degree bounds"*
(`arXiv:2403.14529v1`).

## Main declarations

* `Papers.arxiv_2403_14529.isPolynomiallyConvex_iff_curve_tendsToInfinity`: Proposition 1
  (Stolzenberg's Oka characterization of polynomial convexity for compact subsets of
  $\mathbb{C}^n$).
* `Papers.arxiv_2403_14529.polynomialHull_eq_deg_top_eq_geom_eq_oka`: equality of the classical,
  $\infty$-degree, geometric $\infty$-degree, and Oka $\infty$-degree polynomial hulls on compact
  sets.
* `Papers.arxiv_2403_14529.okaPolyHullDeg_subset_geomPolyHullDeg_subset_polyHullDeg`: the
  inclusion chain
  $\mathcal{P}^{\mathrm{Oka}}_d(K) \subseteq \mathcal{P}^g_d(K) \subseteq \mathcal{P}_d(K)$.
* `Papers.arxiv_2403_14529.polyHullDeg_anti_of_le`,
  `Papers.arxiv_2403_14529.polynomialHull_eq_iInter_hulls`: monotonicity in degree and
  intersection identities $\mathcal{P}(K) = \bigcap_{d \in \mathbb{N}} \mathcal{P}_d(K) =
  \bigcap_{d \in \mathbb{N}} \mathcal{P}^g_d(K) = \bigcap_{d \in \mathbb{N}}
  \mathcal{P}^{\mathrm{Oka}}_d(K)$.
* `Papers.arxiv_2403_14529.polyHullDeg_one_eq_convexHull`,
  `Papers.arxiv_2403_14529.isPolynomiallyConvexDeg_one_iff_convex`: Remark 3 sentence 1
  (polynomial $1$-convexity is standard real convexity in $\mathbb{C}^n$).
* `Papers.arxiv_2403_14529.affineEmbed`, `Papers.arxiv_2403_14529.inftyHyperplane`,
  `Papers.arxiv_2403_14529.projHyperplane`, `Papers.arxiv_2403_14529.dualCompl`,
  `Papers.arxiv_2403_14529.IsLinearlyConvex`: affine embedding $\mathbb{C}^n \hookrightarrow
  \mathbb{CP}^n$, hyperplane at infinity $H_\infty$, projective hyperplanes, projective dual
  complement $K^* \subset \mathbb{CP}^{n*}$, and linear convexity.
* `Papers.arxiv_2403_14529.mem_okaPolyHullDeg_one_iff_dual`,
  `Papers.arxiv_2403_14529.isOkaPolynomiallyConvexDeg_one_iff_dual`,
  `Papers.arxiv_2403_14529.isOkaPolynomiallyConvexDeg_one_of_linearlyConvex_of_isPreconnected`:
  Remark 3 sentence 2 (projective-dual characterization of $\mathcal{P}^{\mathrm{Oka}}_1(K)$ and
  Oka $1$-polynomial convexity via the component of $H_\infty$ in $K^*$, and sufficiency of linear
  convexity with connected $K^*$).
* `Papers.arxiv_2403_14529.okaPolyHullDeg₁_one_eq_filledHull`,
  `Papers.arxiv_2403_14529.okaPolyHullDeg₁_one_eq_self_of_isPolynomiallyConvex`: Remark 4 (for
  compact $K \subseteq \mathbb{C}$, $\mathcal{P}^{\mathrm{Oka}}_1(K) = \mathbb{C} \setminus V$,
  and polynomial convexity implies Oka $1$-polynomial convexity).

## Source correspondence

In `main.tex` (Section 1, `arXiv:2403.14529v1`):
* Proposition 1 (`main.tex:160`):
  `Papers.arxiv_2403_14529.isPolynomiallyConvex_iff_curve_tendsToInfinity`.
* Definition 2 (`main.tex:176–197`): `Complex.polyHullDeg`, `Complex.IsPolynomiallyConvexDeg`,
  `Complex.okaPolyHullDeg`, `Complex.IsOkaPolynomiallyConvexDeg`, `Complex.geomPolyHullDeg`,
  `Complex.IsGeomPolynomiallyConvexDeg` (from
  `PaperLib.Analysis.Complex.PolynomialHull.DegreeHull`).
* Unnumbered identities (`main.tex:198–206`):
  `Papers.arxiv_2403_14529.polynomialHull_eq_deg_top_eq_geom_eq_oka`,
  `Papers.arxiv_2403_14529.okaPolyHullDeg_subset_geomPolyHullDeg_subset_polyHullDeg`,
  `Papers.arxiv_2403_14529.polyHullDeg_anti_of_le`,
  `Papers.arxiv_2403_14529.polynomialHull_eq_iInter_hulls`.
* Remark 3 (`main.tex:209–210`, polynomial $1$-convexity and Oka $1$-convexity):
  `Papers.arxiv_2403_14529.polyHullDeg_one_eq_convexHull`,
  `Papers.arxiv_2403_14529.isPolynomiallyConvexDeg_one_iff_convex`,
  `Papers.arxiv_2403_14529.affineEmbed`, `Papers.arxiv_2403_14529.inftyHyperplane`,
  `Papers.arxiv_2403_14529.projHyperplane`, `Papers.arxiv_2403_14529.dualCompl`,
  `Papers.arxiv_2403_14529.IsLinearlyConvex`,
  `Papers.arxiv_2403_14529.mem_okaPolyHullDeg_one_iff_dual`,
  `Papers.arxiv_2403_14529.isOkaPolynomiallyConvexDeg_one_iff_dual`,
  `Papers.arxiv_2403_14529.isOkaPolynomiallyConvexDeg_one_of_linearlyConvex_of_isPreconnected`.
* Remark 4 (`main.tex:211–215`, planar Oka $1$-hull):
  `Papers.arxiv_2403_14529.okaPolyHullDeg₁_one_eq_filledHull`,
  `Papers.arxiv_2403_14529.okaPolyHullDeg₁_one_eq_self_of_isPolynomiallyConvex`.

## Formalization Notes

Note minor typographical slips in Definition 2 of `arXiv:2403.14529v1` (`main.tex:183–186`), where
the Oka $d$-polynomial hull is printed once as $\mathcal{P}^g_d(K)$ and $z_0 \in H_s$ as
$z_0 \in V_0$, while the geometric $d$-polynomial hull is printed cleanly on lines 190–196 and all
subsequent displays use $\mathcal{P}^{\mathrm{Oka}}_d(K)$. In addition, Remark 3 sentence 2
(`main.tex:209–210`, citing `[APS, Remark 2.1.10]`) phrases the condition on $K^* \subset
\mathbb{CP}^{n*}$ as "$K^*$ is the convex hull of a connected set"; in projective space, the
precise sufficient criterion proved here is that $K$ is linearly convex and $K^*$ is connected
(`isOkaPolynomiallyConvexDeg_one_of_linearlyConvex_of_isPreconnected`), while the exact
necessary-and-sufficient characterization uses the connected component of $H_\infty$ in $K^*$
(`connectedComponentIn (dualCompl K) (inftyHyperplane n)`, in
`isOkaPolynomiallyConvexDeg_one_iff_dual`).
-/

public section

namespace Papers.arxiv_2403_14529

open Complex Filter Metric Set Topology

section DimensionN

variable {n : ℕ}

/-- **Proposition 1** (Stolzenberg's Oka characterization of polynomial convexity): a compact set
$K \subseteq \mathbb{C}^n$ is polynomially convex if and only if for every
$z_0 \in \mathbb{C}^n \setminus K$ there exists a curve of algebraic hypersurfaces
$(H_t)_{t \ge s}$ tending to infinity such that $z_0 \in H_s$ and $H_t \cap K = \emptyset$ for
all $t \ge s$. -/
theorem isPolynomiallyConvex_iff_curve_tendsToInfinity {K : Set (Fin n → ℂ)} (hK : IsCompact K) :
    TauCeti.IsPolynomiallyConvex K ↔
      ∀ z₀ ∉ K, ∃ (s : ℝ) (F : ℝ → (Fin n → ℂ) → ℂ),
        IsAlgebraicHypersurfaceCurve ⊤ s F ∧ F s z₀ = 0 ∧
        CurveTendsToInfinity (fun t ↦ {z | F t z = 0}) s ∧
        ∀ t ≥ s, {z | F t z = 0} ∩ K = ∅ :=
  isPolynomiallyConvex_iff_oka hK

/-- Unbounded-degree hull coincidences for a compact set $K \subseteq \mathbb{C}^n$:
$\mathcal{P}(K) = \mathcal{P}_\infty(K) = \mathcal{P}^g_\infty(K) =
\mathcal{P}^{\mathrm{Oka}}_\infty(K)$. -/
theorem polynomialHull_eq_deg_top_eq_geom_eq_oka {K : Set (Fin n → ℂ)} (hK : IsCompact K) :
    TauCeti.polynomialHull K = polyHullDeg ⊤ K ∧
      polyHullDeg ⊤ K = geomPolyHullDeg ⊤ K ∧
      geomPolyHullDeg ⊤ K = okaPolyHullDeg ⊤ K :=
  ⟨(polyHullDeg_top K).symm,
    (polyHullDeg_top K).trans (geomPolyHullDeg_top hK).symm,
    (geomPolyHullDeg_top hK).trans (okaPolyHullDeg_top hK).symm⟩

/-- Inclusion chain $\mathcal{P}^{\mathrm{Oka}}_d(K) \subseteq \mathcal{P}^g_d(K) \subseteq
\mathcal{P}_d(K)$ for every $d \in \mathbb{N}$ and $K \subseteq \mathbb{C}^n$. -/
theorem okaPolyHullDeg_subset_geomPolyHullDeg_subset_polyHullDeg (d : ℕ) (K : Set (Fin n → ℂ)) :
    okaPolyHullDeg (d : ℕ∞) K ⊆ geomPolyHullDeg (d : ℕ∞) K ∧
      geomPolyHullDeg (d : ℕ∞) K ⊆ polyHullDeg (d : ℕ∞) K :=
  ⟨okaPolyHullDeg_subset_geomPolyHullDeg (d : ℕ∞) K,
    geomPolyHullDeg_subset_polyHullDeg (d : ℕ∞) K⟩

/-- Antitonicity of the $d$-polynomial, geometric $d$-polynomial, and Oka $d$-polynomial hulls in
the degree bound $d_1 \le d_2$. -/
theorem polyHullDeg_anti_of_le {d₁ d₂ : ℕ∞} (h : d₁ ≤ d₂) (K : Set (Fin n → ℂ)) :
    polyHullDeg d₂ K ⊆ polyHullDeg d₁ K ∧
      geomPolyHullDeg d₂ K ⊆ geomPolyHullDeg d₁ K ∧
      okaPolyHullDeg d₂ K ⊆ okaPolyHullDeg d₁ K :=
  ⟨polyHullDeg_anti h K, geomPolyHullDeg_anti h K, okaPolyHullDeg_anti h K⟩

/-- Countable intersection identities over $d \in \mathbb{N}$ for compact
$K \subseteq \mathbb{C}^n$:
$\mathcal{P}(K) = \bigcap_{d \in \mathbb{N}} \mathcal{P}_d(K) =
\bigcap_{d \in \mathbb{N}} \mathcal{P}^g_d(K) =
\bigcap_{d \in \mathbb{N}} \mathcal{P}^{\mathrm{Oka}}_d(K)$. -/
theorem polynomialHull_eq_iInter_hulls {K : Set (Fin n → ℂ)} (hK : IsCompact K) :
    TauCeti.polynomialHull K = (⋂ d : ℕ, polyHullDeg (d : ℕ∞) K) ∧
      TauCeti.polynomialHull K = (⋂ d : ℕ, geomPolyHullDeg (d : ℕ∞) K) ∧
      TauCeti.polynomialHull K = (⋂ d : ℕ, okaPolyHullDeg (d : ℕ∞) K) :=
  ⟨(polyHullDeg_iInter K).symm, (geomPolyHullDeg_iInter hK).symm, (okaPolyHullDeg_iInter hK).symm⟩

/-- **Remark 3** (`main.tex:209`, sentence 1): in any dimension $n$, the $1$-polynomial hull of a
compact set $K \subseteq \mathbb{C}^n$ equals its standard real convex hull
$\mathrm{conv}_{\mathbb{R}}(K)$. -/
theorem polyHullDeg_one_eq_convexHull {K : Set (Fin n → ℂ)} (hK : IsCompact K) :
    polyHullDeg 1 K = convexHull ℝ K :=
  Complex.polyHullDeg_one_eq_convexHull hK

/-- **Remark 3** (`main.tex:209`, sentence 1): a compact set $K \subseteq \mathbb{C}^n$ is
$1$-polynomially convex if and only if it is convex over $\mathbb{R}$. -/
theorem isPolynomiallyConvexDeg_one_iff_convex {K : Set (Fin n → ℂ)} (hK : IsCompact K) :
    IsPolynomiallyConvexDeg 1 K ↔ Convex ℝ K :=
  Complex.isPolynomiallyConvexDeg_one_iff_convex hK

end DimensionN

section ProjectiveDuality

open MvPolynomial
open scoped unitInterval
open TauCeti.ComplexProjectiveSpace

noncomputable section

/-- Standard affine embedding $\mathbb{C}^n \hookrightarrow \mathbb{CP}^n$, sending $z$ to
$[1 : z_0 : \dots : z_{n-1}]$. -/
def affineEmbed (n : ℕ) (z : Fin n → ℂ) : TauCeti.ComplexProjectiveSpace n :=
  affineParam 0 z

/-- Unfolding identity for `affineEmbed`. -/
theorem affineEmbed_def (n : ℕ) :
    affineEmbed n = affineParam (n := n) 0 := by
  unfold affineEmbed
  rfl

/-- Applied unfolding identity for `affineEmbed`. -/
theorem affineEmbed_apply (n : ℕ) (z : Fin n → ℂ) :
    affineEmbed n z = affineParam 0 z := by
  unfold affineEmbed
  rfl

/-- The hyperplane at infinity $H_\infty = [1 : 0 : \dots : 0] \in \mathbb{CP}^{n*}$, whose
projective hyperplane is $\{[0 : w_1 : \dots : w_n]\}$. -/
def inftyHyperplane (n : ℕ) : TauCeti.ComplexProjectiveSpace n :=
  affineParam 0 0

/-- Unfolding identity for `inftyHyperplane`. -/
theorem inftyHyperplane_def (n : ℕ) :
    inftyHyperplane n = affineParam (n := n) 0 0 := by
  unfold inftyHyperplane
  rfl

/-- The projective hyperplane in $\mathbb{CP}^n$ dual to a point $a = [u_0 : \dots : u_n] \in
\mathbb{CP}^{n*}$: the locus $\sum_{j=0}^n u_j v_j = 0$. -/
def projHyperplane {n : ℕ} (a : TauCeti.ComplexProjectiveSpace n) :
    Set (TauCeti.ComplexProjectiveSpace n) :=
  Set.ofPred <|
    TauCeti.ComplexProjectiveSpace.lift n
      (fun u ↦ TauCeti.ComplexProjectiveSpace.lift n
        (fun v ↦ ∑ j : Fin (n + 1), u.1 j * v.1 j = 0)
        (fun c v ↦ propext <| by
          have hc : (c : ℂ) ≠ 0 := ne_zero_of_mem_unit_sphere c
          have hsum : (∑ j : Fin (n + 1), u.1 j * (c • v).1 j) =
              (c : ℂ) * ∑ j : Fin (n + 1), u.1 j * v.1 j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hcv : (c • v).1 j = (c : ℂ) * v.1 j := rfl
            rw [hcv]
            ring
          rw [hsum, mul_eq_zero, or_iff_right hc]))
      (fun c u ↦ by
        funext p
        induction p using TauCeti.ComplexProjectiveSpace.inductionOn with | h v =>
        have hc : (c : ℂ) ≠ 0 := ne_zero_of_mem_unit_sphere c
        rw [TauCeti.ComplexProjectiveSpace.lift_mk, TauCeti.ComplexProjectiveSpace.lift_mk]
        apply propext
        have hsum : (∑ j : Fin (n + 1), (c • u).1 j * v.1 j) =
            (c : ℂ) * ∑ j : Fin (n + 1), u.1 j * v.1 j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hcu : (c • u).1 j = (c : ℂ) * u.1 j := rfl
          rw [hcu]
          ring
        rw [hsum, mul_eq_zero, or_iff_right hc]) a

/-- Membership in `projHyperplane` on unit-sphere representatives reduces to vanishing of the
complex bilinear pairing $\sum_{j=0}^n u_j v_j = 0$. -/
@[simp]
theorem mk_mem_projHyperplane_iff {n : ℕ}
    (u v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    TauCeti.ComplexProjectiveSpace.mk n v ∈
        projHyperplane (TauCeti.ComplexProjectiveSpace.mk n u) ↔
      ∑ j : Fin (n + 1), u.1 j * v.1 j = 0 := by
  unfold projHyperplane
  rw [Set.mem_ofPred_eq, TauCeti.ComplexProjectiveSpace.lift_mk,
    TauCeti.ComplexProjectiveSpace.lift_mk]

private lemma toLp_ne_zero {n : ℕ} {v : Fin (n + 1) → ℂ} (hv : v ≠ 0) :
    (WithLp.toLp 2 v : EuclideanSpace ℂ (Fin (n + 1))) ≠ 0 :=
  fun h ↦ hv (funext fun j ↦ congrArg (fun x : EuclideanSpace ℂ (Fin (n + 1)) ↦ x j) h)

private def toUnit {n : ℕ} (v : Fin (n + 1) → ℂ) (hv : v ≠ 0) :
    sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 :=
  ⟨NormedSpace.normalize (WithLp.toLp 2 v),
    mem_sphere_zero_iff_norm.2 <| NormedSpace.norm_normalize (toLp_ne_zero hv)⟩

private lemma toUnit_apply {n : ℕ} (v : Fin (n + 1) → ℂ) (hv : v ≠ 0) (j : Fin (n + 1)) :
    (toUnit v hv).1 j = (‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin (n + 1)))‖⁻¹ : ℂ) * v j := by
  simp [toUnit, NormedSpace.normalize, Complex.real_smul]

private lemma toUnit_congr {n : ℕ} {u v : Fin (n + 1) → ℂ} (h : u = v)
    (hu : u ≠ 0) (hv : v ≠ 0) : toUnit u hu = toUnit v hv := by
  subst h
  rfl

private lemma norm_inv_toLp_ne_zero {n : ℕ} {v : Fin (n + 1) → ℂ} (hv : v ≠ 0) :
    (‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin (n + 1)))‖ : ℂ)⁻¹ ≠ 0 :=
  inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (toLp_ne_zero hv)))

private lemma affineParam_zero_eq_mk_toUnit {n : ℕ} (z : Fin n → ℂ) :
    affineParam 0 z =
      TauCeti.ComplexProjectiveSpace.mk n (toUnit (Fin.insertNth 0 1 z) (fun h ↦ by
        have := congrFun h 0
        simp at this)) := by
  set w : Fin (n + 1) → ℂ := Fin.insertNth 0 1 z
  have hw : w ≠ 0 := fun h ↦ by
    have := congrFun h 0
    simp [w] at this
  have hmem : TauCeti.ComplexProjectiveSpace.mk n (toUnit w hw) ∈ affineOpen 0 := by
    rw [mk_mem_affineOpen_iff, toUnit_apply]
    exact mul_ne_zero (by simpa using norm_inv_toLp_ne_zero hw) (by simp [w])
  have hrat : (fun j : Fin n ↦
      ratio 0 ((0 : Fin (n + 1)).succAbove j)
        (TauCeti.ComplexProjectiveSpace.mk n (toUnit w hw))) = z := by
    ext j
    rw [ratio_mk, toUnit_apply, toUnit_apply]
    rw [mul_div_mul_left _ _ (by simpa using norm_inv_toLp_ne_zero hw)]
    dsimp [w]
    rw [Fin.insertNth_apply_same, div_one]
    rfl
  calc
    affineParam 0 z =
        affineParam 0 (fun j ↦ ratio 0 ((0 : Fin (n + 1)).succAbove j)
          (TauCeti.ComplexProjectiveSpace.mk n (toUnit w hw))) := by rw [hrat]
    _ = TauCeti.ComplexProjectiveSpace.mk n (toUnit w hw) := affineParam_ratio 0 hmem

private lemma affineEmbed_eq_mk_toUnit {n : ℕ} (z : Fin n → ℂ) :
    affineEmbed n z =
      TauCeti.ComplexProjectiveSpace.mk n (toUnit (Fin.insertNth 0 1 z) (fun h ↦ by
        have := congrFun h 0
        simp at this)) :=
  (affineEmbed_apply n z).trans (affineParam_zero_eq_mk_toUnit z)

/-- Criterion for an affine point $z \in \mathbb{C}^n$ to lie on the projective hyperplane
$[u_0 : u_1 : \dots : u_n] \in \mathbb{CP}^{n*}$: $u_0 + \sum_{j=0}^{n-1} u_{j+1} z_j = 0$. -/
theorem affineEmbed_mem_projHyperplane_iff_mk {n : ℕ} (z : Fin n → ℂ)
    (u : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    affineEmbed n z ∈ projHyperplane (TauCeti.ComplexProjectiveSpace.mk n u) ↔
      u.1 0 + ∑ j : Fin n, u.1 j.succ * z j = 0 := by
  set w : Fin (n + 1) → ℂ := Fin.insertNth 0 1 z
  have hw : w ≠ 0 := fun h ↦ by
    have := congrFun h 0
    simp [w] at this
  rw [affineEmbed_eq_mk_toUnit z, mk_mem_projHyperplane_iff]
  have hsum : (∑ j : Fin (n + 1), u.1 j * (toUnit w hw).1 j) =
      (‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Fin (n + 1)))‖ : ℂ)⁻¹ *
        (u.1 0 + ∑ j : Fin n, u.1 j.succ * z j) := by
    rw [Fin.sum_univ_succ, mul_add, Finset.mul_sum]
    simp only [toUnit_apply, w, Fin.insertNth_apply_same]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Fin.succAbove_zero_apply, Fin.insertNth_apply_succAbove]
      ring
  rw [hsum, mul_eq_zero, or_iff_right (norm_inv_toLp_ne_zero hw)]

private lemma affineEmbed_mem_projHyperplane_iff_toUnit {n : ℕ} (z : Fin n → ℂ)
    {v : Fin (n + 1) → ℂ} (hv : v ≠ 0) :
    affineEmbed n z ∈ projHyperplane (TauCeti.ComplexProjectiveSpace.mk n (toUnit v hv)) ↔
      v 0 + ∑ j : Fin n, v j.succ * z j = 0 := by
  rw [affineEmbed_mem_projHyperplane_iff_mk]
  have hsum : (toUnit v hv).1 0 + ∑ j : Fin n, (toUnit v hv).1 j.succ * z j =
      (‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin (n + 1)))‖ : ℂ)⁻¹ *
        (v 0 + ∑ j : Fin n, v j.succ * z j) := by
    simp only [toUnit_apply]
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum, mul_eq_zero, or_iff_right (norm_inv_toLp_ne_zero hv)]

private lemma affineEmbed_mem_projHyperplane_iff_affineParam_zero {n : ℕ} (z w : Fin n → ℂ) :
    affineEmbed n z ∈ projHyperplane (affineParam 0 w) ↔
      1 + ∑ j : Fin n, w j * z j = 0 := by
  rw [affineParam_zero_eq_mk_toUnit w, affineEmbed_mem_projHyperplane_iff_toUnit]
  have hsum : Fin.insertNth (α := fun _ ↦ ℂ) 0 1 w 0 +
      ∑ j : Fin n, Fin.insertNth (α := fun _ ↦ ℂ) 0 1 w j.succ * z j =
      1 + ∑ j : Fin n, w j * z j := by
    rw [Fin.insertNth_apply_same]
    rfl
  rw [hsum]

/-- No affine point $z \in \mathbb{C}^n$ lies on the hyperplane at infinity $H_\infty$. -/
@[simp]
theorem affineEmbed_notMem_projHyperplane_infty {n : ℕ} (z : Fin n → ℂ) :
    affineEmbed n z ∉ projHyperplane (inftyHyperplane n) := by
  rw [inftyHyperplane_def, affineEmbed_mem_projHyperplane_iff_affineParam_zero]
  simp

/-- The projective dual complement $K^* \subset \mathbb{CP}^{n*}$: the set of hyperplanes in
$\mathbb{CP}^n$ disjoint from the affine embedding of $K \subseteq \mathbb{C}^n$. -/
def dualCompl {n : ℕ} (K : Set (Fin n → ℂ)) : Set (TauCeti.ComplexProjectiveSpace n) :=
  {a | ∀ z ∈ K, affineEmbed n z ∉ projHyperplane a}

/-- Unfolding identity for `dualCompl`. -/
theorem dualCompl_def {n : ℕ} (K : Set (Fin n → ℂ)) :
    dualCompl K = {a | ∀ z ∈ K, affineEmbed n z ∉ projHyperplane a} := by
  unfold dualCompl
  rfl

/-- Membership characterization for `dualCompl`. -/
@[simp]
theorem mem_dualCompl_iff {n : ℕ} {K : Set (Fin n → ℂ)}
    {a : TauCeti.ComplexProjectiveSpace n} :
    a ∈ dualCompl K ↔ ∀ z ∈ K, affineEmbed n z ∉ projHyperplane a := by
  unfold dualCompl
  exact Iff.rfl

/-- The hyperplane at infinity always belongs to $K^*$. -/
theorem inftyHyperplane_mem_dualCompl {n : ℕ} (K : Set (Fin n → ℂ)) :
    inftyHyperplane n ∈ dualCompl K :=
  fun z _ ↦ affineEmbed_notMem_projHyperplane_infty z

/-- If $K \subseteq \mathbb{C}^n$ is compact, then $K^*$ is open in $\mathbb{CP}^{n*}$. -/
theorem isOpen_dualCompl {n : ℕ} {K : Set (Fin n → ℂ)} (hK : IsCompact K) :
    IsOpen (dualCompl K) := by
  rw [← (isOpenQuotientMap_mk n).isQuotientMap.isOpen_preimage]
  have hcomp_space : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let Z : Set (sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 × K) :=
    {p | p.1.1 0 + ∑ j : Fin n, p.1.1 j.succ * p.2.1 j = 0}
  have hZ_closed : IsClosed Z := by
    refine isClosed_singleton.preimage ?_
    have h0 : Continuous fun p : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 × K ↦
        p.1.1 0 :=
      (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℂ) 0).comp
        (continuous_subtype_val.comp continuous_fst)
    have hsum : Continuous fun p : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 × K ↦
        ∑ j : Fin n, p.1.1 j.succ * p.2.1 j := by
      rw [← continuousOn_univ]
      refine continuousOn_finsetSum _ fun j _ ↦ ?_
      exact (((PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℂ) j.succ).comp
        (continuous_subtype_val.comp continuous_fst)).mul
        ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd))).continuousOn
    exact h0.add hsum
  have hcompl : TauCeti.ComplexProjectiveSpace.mk n ⁻¹' dualCompl K =
      (Prod.fst '' Z)ᶜ := by
    ext u
    rw [mem_compl_iff, mem_preimage, mem_dualCompl_iff]
    constructor
    · rintro hu ⟨⟨v, z⟩, hz, rfl⟩
      exact hu z.1 z.2 ((affineEmbed_mem_projHyperplane_iff_mk z.1 v).2 hz)
    · intro hu z hz hmem
      exact hu ⟨(u, ⟨z, hz⟩), (affineEmbed_mem_projHyperplane_iff_mk z u).1 hmem, rfl⟩
  rw [hcompl, isOpen_compl_iff]
  exact isClosedMap_fst_of_compactSpace Z hZ_closed

/-- A set $K \subseteq \mathbb{C}^n$ is linearly convex if every point $z_0 \notin K$ lies on
some complex hyperplane in $K^*$ (i.e., disjoint from $K$). -/
def IsLinearlyConvex {n : ℕ} (K : Set (Fin n → ℂ)) : Prop :=
  ∀ z₀ ∉ K, ∃ a ∈ dualCompl K, affineEmbed n z₀ ∈ projHyperplane a

/-- Unfolding identity for `IsLinearlyConvex`. -/
theorem isLinearlyConvex_def {n : ℕ} (K : Set (Fin n → ℂ)) :
    IsLinearlyConvex K =
      ∀ z₀ ∉ K, ∃ a ∈ dualCompl K, affineEmbed n z₀ ∈ projHyperplane a := by
  unfold IsLinearlyConvex
  rfl

/-- Equivalence characterization for `IsLinearlyConvex`. -/
@[simp]
theorem isLinearlyConvex_iff {n : ℕ} {K : Set (Fin n → ℂ)} :
    IsLinearlyConvex K ↔
      ∀ z₀ ∉ K, ∃ a ∈ dualCompl K, affineEmbed n z₀ ∈ projHyperplane a := by
  unfold IsLinearlyConvex
  exact Iff.rfl

private lemma mk_toUnit_smul {n : ℕ} {α : ℂ} (hα : α ≠ 0) {v : Fin (n + 1) → ℂ} (hv : v ≠ 0)
    (hαv : α • v ≠ 0) :
    TauCeti.ComplexProjectiveSpace.mk n (toUnit (α • v) hαv) =
      TauCeti.ComplexProjectiveSpace.mk n (toUnit v hv) := by
  let c : ℂ := (‖α‖ : ℂ)⁻¹ * α
  have hc_norm : ‖c‖ = 1 := by
    dsimp [c]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg α),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hα)]
  have heq : (⟨c, mem_sphere_zero_iff_norm.2 hc_norm⟩ : sphere (0 : ℂ) 1) • toUnit v hv =
      toUnit (α • v) hαv := by
    ext j
    have hsm : ((⟨c, mem_sphere_zero_iff_norm.2 hc_norm⟩ : sphere (0 : ℂ) 1) •
        toUnit v hv).1 j = c * (toUnit v hv).1 j := rfl
    rw [hsm, toUnit_apply, toUnit_apply]
    have hnorm : ‖(WithLp.toLp 2 (α • v) : EuclideanSpace ℂ (Fin (n + 1)))‖ =
        ‖α‖ * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin (n + 1)))‖ := by
      have hlp : (WithLp.toLp 2 (α • v) : EuclideanSpace ℂ (Fin (n + 1))) =
          α • (WithLp.toLp 2 v : EuclideanSpace ℂ (Fin (n + 1))) := rfl
      rw [hlp, norm_smul]
    rw [hnorm, Complex.ofReal_mul, mul_inv, Pi.smul_apply, smul_eq_mul]
    simp only [c]
    ring
  rw [← heq, mk_smul]

private lemma eq_smul_of_mk_toUnit_eq {n : ℕ} {u v : Fin (n + 1) → ℂ}
    (hu : u ≠ 0) (hv : v ≠ 0)
    (h : TauCeti.ComplexProjectiveSpace.mk n (toUnit u hu) =
      TauCeti.ComplexProjectiveSpace.mk n (toUnit v hv)) :
    ∃ α : ℂ, α ≠ 0 ∧ u = α • v := by
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff n _ _).1 h
  let α : ℂ :=
    (‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Fin (n + 1)))‖ : ℂ) * (c : ℂ) *
      (‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin (n + 1)))‖ : ℂ)⁻¹
  have hα : α ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ (ne_zero_of_mem_unit_sphere c)) (norm_inv_toLp_ne_zero hv)
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (toLp_ne_zero hu))
  refine ⟨α, hα, funext fun j ↦ ?_⟩
  have hj := congrArg (fun x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 ↦ x.1 j) hc
  have hsm : (c • toUnit v hv).1 j = (c : ℂ) * (toUnit v hv).1 j := rfl
  rw [hsm, toUnit_apply, toUnit_apply] at hj
  have hmul := congrArg
    (fun z : ℂ ↦ (‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Fin (n + 1)))‖ : ℂ) * z) hj
  have hcancel : (‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Fin (n + 1)))‖ : ℂ) *
      ((‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Fin (n + 1)))‖⁻¹ : ℂ) * u j) = u j := by
    rw [← mul_assoc, mul_inv_cancel₀
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (toLp_ne_zero hu))), one_mul]
  rw [hcancel] at hmul
  rw [← hmul]
  simp only [α, Pi.smul_apply, smul_eq_mul]
  ring

private lemma mk_toUnit_ratio_eq {n : ℕ} (k : Fin (n + 1))
    {p : TauCeti.ComplexProjectiveSpace n} (hp : p ∈ affineOpen k)
    (hsec : (fun j : Fin (n + 1) ↦ ratio k j p) ≠ 0) :
    TauCeti.ComplexProjectiveSpace.mk n (toUnit (fun j ↦ ratio k j p) hsec) = p := by
  induction p using TauCeti.ComplexProjectiveSpace.inductionOn with | h u =>
  have huk : u.1 k ≠ 0 := (mk_mem_affineOpen_iff k u).1 hp
  have hsec_eq : (fun j : Fin (n + 1) ↦ ratio k j (TauCeti.ComplexProjectiveSpace.mk n u)) =
      (u.1 k)⁻¹ • fun j ↦ u.1 j := by
    ext j
    rw [ratio_mk, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  have hu1 : (fun j ↦ u.1 j) ≠ 0 := fun h ↦ huk (congrFun h k)
  have hsm1 : (u.1 k)⁻¹ • (fun j ↦ u.1 j) ≠ 0 := smul_ne_zero (inv_ne_zero huk) hu1
  have htoUnit : toUnit (fun j ↦ u.1 j) hu1 = u := by
    ext j
    have hnorm : ‖(WithLp.toLp 2 (fun j ↦ u.1 j) : EuclideanSpace ℂ (Fin (n + 1)))‖ = 1 :=
      mem_sphere_zero_iff_norm.1 u.2
    simp [toUnit_apply, hnorm]
  rw [congrArg (TauCeti.ComplexProjectiveSpace.mk n) (toUnit_congr hsec_eq hsec hsm1),
    mk_toUnit_smul (inv_ne_zero huk) hu1 hsm1, htoUnit]

private lemma exists_lift_of_path {n : ℕ} {a : TauCeti.ComplexProjectiveSpace n}
    (γ : Path a (inftyHyperplane n)) :
    ∃ c : I → (Fin (n + 1) → ℂ), Continuous c ∧
      (∀ τ : I, ∃ hτ : c τ ≠ 0,
        TauCeti.ComplexProjectiveSpace.mk n (toUnit (c τ) hτ) = γ τ) ∧
      c 1 0 = 1 ∧ ∀ j : Fin n, c 1 j.succ = 0 := by
  have hc₁ : ∀ k : Fin (n + 1), IsOpen (γ ⁻¹' affineOpen k) := fun k ↦
    (isOpen_affineOpen k).preimage γ.continuous
  have hc₂ : Set.univ ⊆ ⋃ k : Fin (n + 1), γ ⁻¹' affineOpen k := fun τ _ ↦ by
    obtain ⟨k, hk⟩ := exists_mem_affineOpen (γ τ)
    exact mem_iUnion.mpr ⟨k, hk⟩
  obtain ⟨t, ht0, htmono, ⟨M, hM⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hc₁ hc₂
  have hind : ∀ m : ℕ, ∃ f : I → (Fin (n + 1) → ℂ), ContinuousOn f (Icc (0 : I) (t m)) ∧
      ∀ τ ∈ Icc (0 : I) (t m),
        ∃ hτ : f τ ≠ 0, TauCeti.ComplexProjectiveSpace.mk n (toUnit (f τ) hτ) = γ τ := by
    intro m
    induction m with
    | zero =>
      obtain ⟨k₀, hk₀⟩ := exists_mem_affineOpen (γ 0)
      let v₀ : Fin (n + 1) → ℂ := fun j ↦ ratio k₀ j (γ 0)
      have hv₀ : v₀ ≠ 0 := fun h ↦ by
        have h1 := congrFun h k₀
        dsimp [v₀] at h1
        rw [ratio_self_eq_one k₀ hk₀] at h1
        exact one_ne_zero h1
      refine ⟨fun _ ↦ v₀, continuousOn_const, fun τ hτ ↦ ?_⟩
      have hτ0 : τ = 0 := le_antisymm (ht0 ▸ hτ.2) unitInterval.nonneg'
      subst hτ0
      exact ⟨hv₀, mk_toUnit_ratio_eq k₀ hk₀ hv₀⟩
    | succ m ih =>
      obtain ⟨f, hf_cont, hf_lift⟩ := ih
      obtain ⟨k, hk_sub⟩ := hsub m
      have htm_mem : t m ∈ Icc (0 : I) (t m) := ⟨unitInterval.nonneg', le_rfl⟩
      obtain ⟨htm_ne, htm_lift⟩ := hf_lift (t m) htm_mem
      have htm_aff : γ (t m) ∈ affineOpen k := hk_sub ⟨le_rfl, htmono (Nat.le_succ m)⟩
      let g : I → (Fin (n + 1) → ℂ) := fun τ j ↦ ratio k j (γ τ)
      have hg_cont : ContinuousOn g (Icc (t m) (t (m + 1))) := by
        refine continuousOn_pi.2 fun j ↦ ?_
        exact (continuousOn_ratio k j).comp γ.continuous.continuousOn fun τ hτ ↦ hk_sub hτ
      have hgm_ne : g (t m) ≠ 0 := fun h ↦ by
        have h1 := congrFun h k
        dsimp [g] at h1
        rw [ratio_self_eq_one k htm_aff] at h1
        exact one_ne_zero h1
      have hgm_lift :
          TauCeti.ComplexProjectiveSpace.mk n (toUnit (g (t m)) hgm_ne) = γ (t m) :=
        mk_toUnit_ratio_eq k htm_aff hgm_ne
      obtain ⟨α, hα_ne, hα_eq⟩ :=
        eq_smul_of_mk_toUnit_eq htm_ne hgm_ne (htm_lift.trans hgm_lift.symm)
      let f' : I → (Fin (n + 1) → ℂ) := fun τ ↦ if τ ≤ t m then f τ else α • g τ
      have hf'_left : ContinuousOn f' (Icc (0 : I) (t m)) :=
        hf_cont.congr fun τ hτ ↦ by simp [f', hτ.2]
      have hf'_right : ContinuousOn f' (Icc (t m) (t (m + 1))) := by
        refine (hg_cont.const_smul α).congr fun τ hτ ↦ ?_
        by_cases hle : τ ≤ t m
        · have heq : τ = t m := le_antisymm hle hτ.1
          subst heq
          simp [f', hα_eq]
        · simp [f', hle]
      have hunion : Icc (0 : I) (t (m + 1)) = Icc (0 : I) (t m) ∪ Icc (t m) (t (m + 1)) := by
        ext τ
        simp only [mem_Icc, mem_union]
        constructor
        · intro ⟨h0, h1⟩
          rcases le_total τ (t m) with h | h
          · exact Or.inl ⟨h0, h⟩
          · exact Or.inr ⟨h, h1⟩
        · rintro (⟨h0, h1⟩ | ⟨_, h1⟩)
          · exact ⟨h0, h1.trans (htmono (Nat.le_succ m))⟩
          · exact ⟨unitInterval.nonneg', h1⟩
      refine ⟨f', ?_, fun τ hτ ↦ ?_⟩
      · rw [hunion]
        exact hf'_left.union_of_isClosed hf'_right isClosed_Icc isClosed_Icc
      · by_cases hle : τ ≤ t m
        · obtain ⟨hτ_ne, hτ_lift⟩ := hf_lift τ ⟨unitInterval.nonneg', hle⟩
          have hf'_eq : f' τ = f τ := by simp [f', hle]
          refine ⟨by simpa [hf'_eq] using hτ_ne, ?_⟩
          rw [congrArg (TauCeti.ComplexProjectiveSpace.mk n) (toUnit_congr hf'_eq _ hτ_ne)]
          exact hτ_lift
        · have hτ_in : τ ∈ Icc (t m) (t (m + 1)) := ⟨(lt_of_not_ge hle).le, hτ.2⟩
          have hγτ_aff : γ τ ∈ affineOpen k := hk_sub hτ_in
          have hgτ_ne : g τ ≠ 0 := fun h ↦ by
            have h1 := congrFun h k
            dsimp [g] at h1
            rw [ratio_self_eq_one k hγτ_aff] at h1
            exact one_ne_zero h1
          have hf'_eq : f' τ = α • g τ := by simp [f', hle]
          have hαg_ne : α • g τ ≠ 0 := smul_ne_zero hα_ne hgτ_ne
          refine ⟨by simpa [hf'_eq] using hαg_ne, ?_⟩
          rw [congrArg (TauCeti.ComplexProjectiveSpace.mk n)
            (toUnit_congr hf'_eq _ hαg_ne), mk_toUnit_smul hα_ne hgτ_ne hαg_ne]
          exact mk_toUnit_ratio_eq k hγτ_aff hgτ_ne
  obtain ⟨f, hf_cont, hf_lift⟩ := hind M
  have huniv : Icc (0 : I) (t M) = Set.univ := by
    rw [hM M le_rfl]
    ext τ
    simp [unitInterval.le_one']
  rw [huniv, continuousOn_univ] at hf_cont
  have hf_lift' : ∀ τ : I, ∃ hτ : f τ ≠ 0,
      TauCeti.ComplexProjectiveSpace.mk n (toUnit (f τ) hτ) = γ τ := fun τ ↦
    hf_lift τ (huniv ▸ mem_univ τ)
  obtain ⟨hf1_ne, hf1_lift⟩ := hf_lift' 1
  let e₀ : Fin (n + 1) → ℂ := Fin.insertNth 0 1 (0 : Fin n → ℂ)
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have := congrFun h 0
    simp [e₀] at this
  have hinfty_eq : inftyHyperplane n =
      TauCeti.ComplexProjectiveSpace.mk n (toUnit e₀ he₀_ne) := by
    rw [inftyHyperplane_def, affineParam_zero_eq_mk_toUnit]
  obtain ⟨β, hβ_ne, hβ_eq⟩ :=
    eq_smul_of_mk_toUnit_eq hf1_ne he₀_ne (hf1_lift.trans (γ.target.trans hinfty_eq))
  refine ⟨fun τ ↦ β⁻¹ • f τ, hf_cont.const_smul β⁻¹, fun τ ↦ ?_, ?_, ?_⟩
  · obtain ⟨hτ_ne, hτ_lift⟩ := hf_lift' τ
    have hsm_ne : β⁻¹ • f τ ≠ 0 := smul_ne_zero (inv_ne_zero hβ_ne) hτ_ne
    exact ⟨hsm_ne, (mk_toUnit_smul (inv_ne_zero hβ_ne) hτ_ne hsm_ne).trans hτ_lift⟩
  · simp [hβ_eq, e₀, hβ_ne]
  · intro j
    dsimp only
    rw [Pi.smul_apply, hβ_eq, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    dsimp [e₀]
    rw [← Fin.succAbove_zero_apply, Fin.insertNth_apply_succAbove]
    simp

private lemma locallyPathConnectedSpace_cpn (n : ℕ) :
    LocallyPathConnectedSpace (TauCeti.ComplexProjectiveSpace n) := by
  refine ⟨fun p ↦ hasBasis_self.mpr fun U hU ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_mem_affineOpen p
  have hk_src : p ∈ (affineChart k).source := by simpa using hk
  let z : Fin n → ℂ := affineChart k p
  have hz_eq : affineParam k z = p := by
    simpa [z] using (affineChart k).left_inv hk_src
  have hpre : affineParam k ⁻¹' U ∈ 𝓝 z :=
    (continuous_affineParam k).continuousAt.preimage_mem_nhds (hz_eq ▸ hU)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
  let V : Set (TauCeti.ComplexProjectiveSpace n) :=
    (affineChart k).source ∩ affineChart k ⁻¹' Metric.ball z ε
  have hV_open : IsOpen V :=
    (affineChart k).continuousOn.isOpen_inter_preimage (affineChart k).open_source isOpen_ball
  have hpV : p ∈ V := ⟨hk_src, Metric.mem_ball_self hε⟩
  have hVU : V ⊆ U := fun q ⟨hq_src, hq_ball⟩ ↦ by
    have hq_eq : affineParam k (affineChart k q) = q := by
      simpa using (affineChart k).left_inv hq_src
    exact hq_eq ▸ hball hq_ball
  have hV_eq : V = affineParam k '' Metric.ball z ε := by
    ext q
    refine ⟨fun ⟨hq_src, hq_ball⟩ ↦
      ⟨affineChart k q, hq_ball, by simpa using (affineChart k).left_inv hq_src⟩, ?_⟩
    rintro ⟨w, hw, rfl⟩
    refine ⟨by simp, ?_⟩
    have hw_eq : affineChart k (affineParam k w) = w := by
      simpa using (affineChart k).right_inv (by simp : w ∈ (affineChart k).target)
    simpa [hw_eq] using hw
  have hV_pc : IsPathConnected V := by
    rw [hV_eq]
    exact (isPathConnected_ball hε).image (continuous_affineParam k)
  exact ⟨V, hV_open.mem_nhds hpV, hV_pc, hVU⟩

private lemma pathComponentIn_eq_connectedComponentIn_of_isOpen {n : ℕ}
    {U : Set (TauCeti.ComplexProjectiveSpace n)} (hU : IsOpen U)
    (x : TauCeti.ComplexProjectiveSpace n) :
    pathComponentIn U x = connectedComponentIn U x := by
  have := locallyPathConnectedSpace_cpn n
  by_cases hx : x ∈ U
  · refine Subset.antisymm ?_ ?_
    · exact (isPathConnected_pathComponentIn
        hx).isConnected.isPreconnected.subset_connectedComponentIn
        (mem_pathComponentIn_self hx) pathComponentIn_subset
    · let V : Set (TauCeti.ComplexProjectiveSpace n) := pathComponentIn U x
      let W : Set (TauCeti.ComplexProjectiveSpace n) :=
        ⋃ y ∈ U \ V, pathComponentIn U y
      have hV_open : IsOpen V := hU.pathComponentIn x
      have hW_open : IsOpen W := isOpen_biUnion fun y _ ↦ hU.pathComponentIn y
      have hVW_disj : V ∩ W = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro z ⟨hzV, hzW⟩
        rw [mem_iUnion₂] at hzW
        obtain ⟨y, hy, hzy⟩ := hzW
        refine hy.2 ?_
        change y ∈ pathComponentIn U x
        rw [← pathComponentIn_congr hzV, pathComponentIn_congr hzy]
        exact mem_pathComponentIn_self hy.1
      have hU_cov : connectedComponentIn U x ⊆ V ∪ W := fun y hy ↦ by
        have hyU : y ∈ U := connectedComponentIn_subset U x hy
        by_cases hyV : y ∈ V
        · exact Or.inl hyV
        · exact Or.inr (mem_iUnion₂.mpr ⟨y, ⟨hyU, hyV⟩, mem_pathComponentIn_self hyU⟩)
      exact isPreconnected_connectedComponentIn.subset_left_of_subset_union
        hV_open hW_open (Set.disjoint_iff_inter_eq_empty.mpr hVW_disj) hU_cov
        ⟨x, mem_connectedComponentIn hx, mem_pathComponentIn_self hx⟩
  · ext y
    simp only [connectedComponentIn_eq_empty hx, mem_empty_iff_false, iff_false]
    intro hy
    exact hx hy.source_mem

/-- **Remark 3** (`main.tex:209`, sentence 2 — exact characterization): for $n \ge 1$, a compact
set $K \subseteq \mathbb{C}^n$, and $z_0 \in \mathbb{C}^n$, we have
$z_0 \notin \mathcal{P}^{\mathrm{Oka}}_1(K)$ if and only if there exists a projective hyperplane
$a \in K^*$ in the path component of $H_\infty$ inside $K^*$ passing through $z_0$. -/
theorem mem_okaPolyHullDeg_one_iff_dual {n : ℕ} (hn : 1 ≤ n) {K : Set (Fin n → ℂ)}
    (hK : IsCompact K) {z₀ : Fin n → ℂ} :
    z₀ ∉ okaPolyHullDeg 1 K ↔
      ∃ a ∈ pathComponentIn (dualCompl K) (inftyHyperplane n),
        affineEmbed n z₀ ∈ projHyperplane a := by
  constructor
  · intro hz₀
    rw [mem_okaPolyHullDeg_iff] at hz₀
    push Not at hz₀
    obtain ⟨s, F, hF, hFs, hinf, hdisj⟩ := hz₀
    rcases K.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
    · let j₀ : Fin n := ⟨0, hn⟩
      let v : Fin (n + 1) → ℂ := fun j ↦
        if j = 0 then -z₀ j₀ else if j = j₀.succ then 1 else 0
      have hv : v ≠ 0 := fun h ↦ by
        have h1 := congrFun h j₀.succ
        simp [v, Fin.succ_ne_zero j₀] at h1
      let a : TauCeti.ComplexProjectiveSpace n :=
        TauCeti.ComplexProjectiveSpace.mk n (toUnit v hv)
      refine ⟨a, ?_, ?_⟩
      · have hdual : dualCompl (∅ : Set (Fin n → ℂ)) = Set.univ := by ext p; simp
        rw [hdual, pathComponentIn_univ, mem_pathComponent_iff]
        exact PathConnectedSpace.joined (inftyHyperplane n) a
      · rw [affineEmbed_mem_projHyperplane_iff_toUnit]
        have hsum : (∑ j : Fin n, v j.succ * z₀ j) = z₀ j₀ := by
          rw [Finset.sum_eq_single j₀]
          · simp [v, Fin.succ_ne_zero j₀]
          · intro j _ hj
            simp [v, Fin.succ_ne_zero j, hj]
          · intro hj
            exact (hj (Finset.mem_univ j₀)).elim
        rw [hsum]
        simp [v]
    · let c : ℝ → (Fin (n + 1) → ℂ) := fun t ↦
        Fin.cases (F t 0) (fun j ↦ F t (Pi.single j 1) - F t 0)
      have hc_eval : ∀ t ≥ s, ∀ z : Fin n → ℂ,
          F t z = c t 0 + ∑ j : Fin n, c t j.succ * z j := fun t ht z ↦ by
        obtain ⟨P, hP, hFt⟩ := hF.2 t ht
        have hP' : P.totalDegree ≤ 1 := by exact_mod_cast hP
        obtain ⟨c₀, a, heval⟩ := eval_affine_of_totalDegree_le_one hP'
        have h0 : c t 0 = c₀ := by
          have := congrFun hFt 0
          rw [heval 0] at this
          simpa [c] using this
        have hj (j : Fin n) : c t j.succ = a j := by
          have h1 := congrFun hFt (Pi.single j 1)
          have h0' := congrFun hFt 0
          rw [heval (Pi.single j 1), Finset.sum_eq_single j
            (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi])
            (fun h ↦ (h (Finset.mem_univ j)).elim), Pi.single_eq_same, mul_one] at h1
          rw [heval 0] at h0'
          simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h0'
          simp [c, h1, h0']
        rw [congrFun hFt z, heval z, h0]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ by rw [hj j]
      have hc_cont : ContinuousOn (fun t ↦ (WithLp.toLp 2 (c t) :
          EuclideanSpace ℂ (Fin (n + 1)))) (Set.Ici s) := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) ↦ ℂ)).comp_continuousOn ?_
        refine continuousOn_pi.2 fun j ↦ Fin.cases ?_ (fun i ↦ ?_) j
        · exact hF.1.comp (continuous_id.prodMk continuous_const).continuousOn
            fun t ht ↦ ⟨ht, mem_univ _⟩
        · exact (hF.1.comp (continuous_id.prodMk continuous_const).continuousOn
              fun t ht ↦ ⟨ht, mem_univ _⟩).sub
            (hF.1.comp (continuous_id.prodMk continuous_const).continuousOn
              fun t ht ↦ ⟨ht, mem_univ _⟩)
      have hc_ne : ∀ t ≥ s, c t ≠ 0 := fun t ht hc0 ↦ by
        have hFw₀ : F t w₀ = 0 := by rw [hc_eval t ht w₀, hc0]; simp
        exact Set.eq_empty_iff_forall_notMem.mp (hdisj t ht) w₀ ⟨hFw₀, hw₀⟩
      let e : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 :=
        ⟨EuclideanSpace.single 0 1, by simp⟩
      let p : ℝ → TauCeti.ComplexProjectiveSpace n := fun t ↦
        TauCeti.ComplexProjectiveSpace.mk n
          (TauCeti.sphereDirection e (WithLp.toLp 2 (c t)))
      have hp_eq (t : ℝ) (ht : s ≤ t) : p t =
          TauCeti.ComplexProjectiveSpace.mk n (toUnit (c t) (hc_ne t ht)) := by
        dsimp [p]
        congr 1
        ext j
        rw [TauCeti.coe_sphereDirection_of_ne_zero e (toLp_ne_zero (hc_ne t ht)), toUnit_apply]
        simp [NormedSpace.normalize, Complex.real_smul]
      have hp_cont : ContinuousOn p (Set.Ici s) := by
        intro t ht
        have hcont_dir : ContinuousWithinAt
            (fun u ↦ TauCeti.sphereDirection e (WithLp.toLp 2 (c u))) (Set.Ici s) t :=
          (TauCeti.continuousAt_sphereDirection e
            (toLp_ne_zero (hc_ne t ht))).comp_continuousWithinAt
              (f := fun u ↦ WithLp.toLp 2 (c u)) (hc_cont t ht)
        exact (continuous_mk n).continuousAt.comp_continuousWithinAt hcont_dir
      have hp_dual : ∀ t ≥ s, p t ∈ dualCompl K := fun t ht z hzK ↦ by
        rw [hp_eq t ht, affineEmbed_mem_projHyperplane_iff_toUnit, ← hc_eval t ht z]
        intro hFz
        exact Set.eq_empty_iff_forall_notMem.mp (hdisj t ht) z ⟨hFz, hzK⟩
      have hp_z₀ : affineEmbed n z₀ ∈ projHyperplane (p s) := by
        rw [hp_eq s le_rfl, affineEmbed_mem_projHyperplane_iff_toUnit, ← hc_eval s le_rfl z₀]
        exact hFs
      obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : Fin n → ℂ)
      let M : ℝ := max R₀ 1
      have hM_ge : 1 ≤ M := le_max_right R₀ 1
      have hKM : ∀ z ∈ K, ‖z‖ ≤ M := fun z hzK ↦
        (mem_closedBall_zero_iff.mp (hR₀ hzK)).trans (le_max_left R₀ 1)
      let R : ℝ := 2 * (n : ℝ) * M + 1
      have hR_pos : 0 < R := by positivity
      let δ₀ : ℝ := 1 / R
      have hδ₀_pos : 0 < δ₀ := one_div_pos.mpr hR_pos
      have hball_dual : ∀ w : Fin n → ℂ, ‖w‖ < δ₀ → affineParam 0 w ∈ dualCompl K :=
        fun w hw z hzK ↦ by
          rw [affineEmbed_mem_projHyperplane_iff_affineParam_zero]
          intro hsum0
          have hsum_eq : ∑ j : Fin n, w j * z j = -1 := eq_neg_of_add_eq_zero_right hsum0
          have hnorm1 : ‖∑ j : Fin n, w j * z j‖ = 1 := by rw [hsum_eq, norm_neg, norm_one]
          have hnorm_le : ‖∑ j : Fin n, w j * z j‖ ≤ (n : ℝ) * (δ₀ * M) := by
            calc
              ‖∑ j : Fin n, w j * z j‖ ≤ ∑ j : Fin n, ‖w j * z j‖ := norm_sum_le _ _
              _ = ∑ j : Fin n, ‖w j‖ * ‖z j‖ := by simp
              _ ≤ ∑ _j : Fin n, δ₀ * M := Finset.sum_le_sum fun j _ ↦
                mul_le_mul ((norm_le_pi_norm w j).trans hw.le)
                  ((norm_le_pi_norm z j).trans (hKM z hzK)) (norm_nonneg _) hδ₀_pos.le
              _ = (n : ℝ) * (δ₀ * M) := by simp
          have hlt1 : (n : ℝ) * (δ₀ * M) < 1 := by
            have hnm : 0 ≤ (n : ℝ) * M := by positivity
            calc
              (n : ℝ) * (δ₀ * M) = ((n : ℝ) * M) / R := by simp [δ₀]; ring
              _ < R / R := div_lt_div_of_pos_right (by linarith [hnm]) hR_pos
              _ = 1 := div_self hR_pos.ne'
          linarith
      obtain ⟨T, hTs, hT_inf⟩ := hinf R
      have hcT0 : c T 0 ≠ 0 := fun hc0 ↦ by
        have hFT0 : F T 0 = 0 := by rw [hc_eval T hTs 0, hc0]; simp
        have hlt := hT_inf T le_rfl 0 hFT0
        rw [norm_zero] at hlt
        linarith
      let w : Fin n → ℂ := fun j ↦ c T j.succ / c T 0
      have hw_norm : ‖w‖ < δ₀ := by
        rw [pi_norm_lt_iff hδ₀_pos]
        intro j
        by_cases hcj : c T j.succ = 0
        · simpa [w, hcj] using hδ₀_pos
        · let zj : Fin n → ℂ := Pi.single j (-c T 0 / c T j.succ)
          have hFzj : F T zj = 0 := by
            rw [hc_eval T hTs zj, Finset.sum_eq_single j
              (fun i _ hi ↦ by simp [zj, Pi.single_eq_of_ne hi])
              (fun h ↦ (h (Finset.mem_univ j)).elim)]
            simp [zj, mul_div_cancel₀ _ hcj]
          have hR_lt := hT_inf T le_rfl zj hFzj
          have hzj_norm : ‖zj‖ = ‖c T 0‖ / ‖c T j.succ‖ := by
            simp [zj, Pi.norm_single]
          have hwj_pos : 0 < ‖w j‖ := norm_pos_iff.mpr (div_ne_zero hcj hcT0)
          have hinv_gt : R < ‖w j‖⁻¹ := by simpa [w, norm_div, hzj_norm] using hR_lt
          calc
            ‖w j‖ = (‖w j‖⁻¹)⁻¹ := (inv_inv _).symm
            _ < R⁻¹ := inv_strictAnti₀ hR_pos hinv_gt
            _ = δ₀ := by simp [δ₀]
      have hpT_eq : p T = affineParam 0 w := by
        rw [hp_eq T hTs, affineParam_zero_eq_mk_toUnit]
        have hcT_eq : c T = c T 0 • Fin.insertNth 0 1 w := by
          ext j
          refine Fin.cases ?_ (fun i ↦ ?_) j
          · simp
          · simp only [Pi.smul_apply, smul_eq_mul]
            rw [← Fin.succAbove_zero_apply, Fin.insertNth_apply_succAbove]
            simp [w, mul_div_cancel₀ _ hcT0]
        have hins_ne : Fin.insertNth (α := fun _ ↦ ℂ) 0 1 w ≠ 0 := fun h ↦ by
          have := congrFun h 0
          simp at this
        have hsm_ne := smul_ne_zero hcT0 hins_ne
        rw [congrArg (TauCeti.ComplexProjectiveSpace.mk n)
          (toUnit_congr hcT_eq (hc_ne T hTs) hsm_ne)]
        exact mk_toUnit_smul hcT0 hins_ne hsm_ne
      let γ₁ : Path (inftyHyperplane n) (p T) :=
        { toFun := fun τ ↦ affineParam 0 ((τ : ℝ) • w)
          continuous_toFun :=
            (continuous_affineParam 0).comp (continuous_subtype_val.smul continuous_const)
          source' := by simp [inftyHyperplane_def]
          target' := by simp [hpT_eq] }
      have hγ₁_mem : ∀ τ : I, γ₁ τ ∈ dualCompl K := fun τ ↦ by
        refine hball_dual ((τ : ℝ) • w) ?_
        calc
          ‖(τ : ℝ) • w‖ = ‖(τ : ℝ)‖ * ‖w‖ := norm_smul _ _
          _ ≤ 1 * ‖w‖ := by
            gcongr
            rw [Real.norm_of_nonneg τ.2.1]
            exact τ.2.2
          _ = ‖w‖ := one_mul _
          _ < δ₀ := hw_norm
      let φ : I → ℝ := fun τ ↦ (1 - (τ : ℝ)) * T + (τ : ℝ) * s
      have hφ_mem : ∀ τ : I, φ τ ∈ Set.Ici s := fun τ ↦ by
        rw [Set.mem_Ici]
        dsimp [φ]
        have h0 : (0 : ℝ) ≤ 1 - (τ : ℝ) := sub_nonneg.mpr τ.2.2
        have hmul := mul_le_mul_of_nonneg_left hTs h0
        have hs_eq : s = (1 - (τ : ℝ)) * s + (τ : ℝ) * s := by ring
        linarith
      let γ₂ : Path (p T) (p s) :=
        { toFun := fun τ ↦ p (φ τ)
          continuous_toFun :=
            hp_cont.comp_continuous
              ((continuous_const.sub continuous_subtype_val).mul continuous_const |>.add
                (continuous_subtype_val.mul continuous_const)) hφ_mem
          source' := by simp [φ]
          target' := by simp [φ] }
      have hγ₂_mem : ∀ τ : I, γ₂ τ ∈ dualCompl K := fun τ ↦ hp_dual (φ τ) (hφ_mem τ)
      exact ⟨p s, JoinedIn.trans ⟨γ₁, hγ₁_mem⟩ ⟨γ₂, hγ₂_mem⟩, hp_z₀⟩
  · rintro ⟨a, ha_comp, ha_z₀⟩
    obtain ⟨γ, hγ_mem⟩ := ha_comp
    obtain ⟨c, hc_cont, hc_lift, hc1_0, hc1_succ⟩ := exists_lift_of_path γ.symm
    let rep : ℝ → I := fun t ↦
      ⟨(Set.projIcc 0 1 zero_le_one (t / (t + 1))).1,
        (Set.projIcc 0 1 zero_le_one (t / (t + 1))).2⟩
    have hrep_val : ContinuousOn (fun t ↦ (rep t : ℝ)) (Set.Ici (0 : ℝ)) := by
      have hproj : Continuous (fun x : ℝ ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one x).1) :=
        continuous_subtype_val.comp continuous_projIcc
      exact hproj.comp_continuousOn
        (continuousOn_id.div (continuousOn_id.add continuousOn_const) fun t ht ↦ by
          have ht0 : 0 ≤ t := ht
          linarith)
    have hrep_cont : ContinuousOn rep (Set.Ici (0 : ℝ)) := fun t ht ↦
      tendsto_subtype_rng.mpr (hrep_val t ht)
    have hrep_zero : rep 0 = 0 := Subtype.ext (by simp [rep])
    have hrep_tendsto : Tendsto rep atTop (𝓝 1) := by
      have hdiv : Tendsto (fun t : ℝ ↦ t / (t + 1)) atTop (𝓝 1) := by
        have hrew : (fun t : ℝ ↦ t / (t + 1)) =ᶠ[atTop] fun t : ℝ ↦ 1 - 1 / (t + 1) := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          field_simp
          ring
        refine Tendsto.congr' hrew.symm ?_
        have hlim : Tendsto (fun t : ℝ ↦ 1 / (t + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 1 tendsto_id)
        simpa using tendsto_const_nhds.sub hlim
      have hproj : ContinuousAt (fun x : ℝ ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one x).1) 1 :=
        (continuous_subtype_val.comp continuous_projIcc).continuousAt
      have hlim1 : Tendsto (fun t : ℝ ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one (t / (t + 1))).1)
          atTop (𝓝 (Set.projIcc (0 : ℝ) 1 zero_le_one 1).1) :=
        hproj.tendsto.comp hdiv
      refine tendsto_subtype_rng.mpr ?_
      simpa [rep, Set.projIcc_right zero_le_one] using hlim1
    let F : ℝ → (Fin n → ℂ) → ℂ := fun t z ↦
      c (rep t) 0 + ∑ j : Fin n, c (rep t) j.succ * z j
    have hF_curve : IsAlgebraicHypersurfaceCurve 1 0 F := by
      refine ⟨?_, fun t _ ↦ ?_⟩
      · have hrep_prod : ContinuousOn (fun p : ℝ × (Fin n → ℂ) ↦ rep p.1)
            (Set.Ici (0 : ℝ) ×ˢ Set.univ) :=
          hrep_cont.comp continuous_fst.continuousOn fun p hp ↦ hp.1
        have h0 : ContinuousOn (fun p : ℝ × (Fin n → ℂ) ↦ c (rep p.1) 0)
            (Set.Ici (0 : ℝ) ×ˢ Set.univ) :=
          ((continuous_apply 0).comp hc_cont).comp_continuousOn hrep_prod
        have hsum : ContinuousOn
            (fun p : ℝ × (Fin n → ℂ) ↦ ∑ j : Fin n, c (rep p.1) j.succ * p.2 j)
            (Set.Ici (0 : ℝ) ×ˢ Set.univ) := by
          refine continuousOn_finsetSum _ fun j _ ↦ ?_
          exact (((continuous_apply j.succ).comp hc_cont).comp_continuousOn hrep_prod).mul
            ((continuous_apply j).comp continuous_snd).continuousOn
        exact h0.add hsum
      · refine ⟨C (c (rep t) 0) + ∑ j : Fin n, C (c (rep t) j.succ) * X j, ?_, ?_⟩
        · refine Nat.cast_le.mpr ((MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_))
          refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ ?_
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          simp
        · funext z
          simp [F]
    have hFs : F 0 z₀ = 0 := by
      obtain ⟨h0_ne, h0_lift⟩ := hc_lift 0
      have h0_eq : TauCeti.ComplexProjectiveSpace.mk n (toUnit (c 0) h0_ne) = a := by
        simpa using h0_lift
      have hmem : affineEmbed n z₀ ∈
          projHyperplane (TauCeti.ComplexProjectiveSpace.mk n (toUnit (c 0) h0_ne)) :=
        h0_eq ▸ ha_z₀
      rw [affineEmbed_mem_projHyperplane_iff_toUnit] at hmem
      simpa [F, hrep_zero] using hmem
    have hdisj : ∀ t ≥ (0 : ℝ), {z | F t z = 0} ∩ K = ∅ := by
      intro t _
      rw [Set.eq_empty_iff_forall_notMem]
      rintro z ⟨hFz, hzK⟩
      obtain ⟨hσt_ne, hσt_lift⟩ := hc_lift (rep t)
      have hmem_dual : TauCeti.ComplexProjectiveSpace.mk n (toUnit (c (rep t)) hσt_ne) ∈
          dualCompl K := by
        rw [hσt_lift]
        exact hγ_mem (unitInterval.symm (rep t))
      have hnot : affineEmbed n z ∉
          projHyperplane (TauCeti.ComplexProjectiveSpace.mk n (toUnit (c (rep t)) hσt_ne)) :=
        hmem_dual z hzK
      rw [affineEmbed_mem_projHyperplane_iff_toUnit] at hnot
      exact hnot hFz
    have hinf : CurveTendsToInfinity (fun t ↦ {z | F t z = 0}) 0 := by
      intro R
      let R' : ℝ := max R 0 + 1
      have hR'_pos : 0 < R' := by positivity
      have hc0_lim : Tendsto (fun t : ℝ ↦ ‖c (rep t) 0‖) atTop (𝓝 1) := by
        have h1 : Tendsto (fun t : ℝ ↦ c (rep t) 0) atTop (𝓝 (c 1 0)) :=
          ((continuous_apply 0).comp hc_cont).continuousAt.tendsto.comp hrep_tendsto
        simpa [hc1_0] using h1.norm
      have hcsucc_lim : Tendsto (fun t : ℝ ↦ ∑ j : Fin n, ‖c (rep t) j.succ‖) atTop (𝓝 0) := by
        have hterm (j : Fin n) : Tendsto (fun t : ℝ ↦ ‖c (rep t) j.succ‖) atTop (𝓝 0) := by
          have h1 : Tendsto (fun t : ℝ ↦ c (rep t) j.succ) atTop (𝓝 (c 1 j.succ)) :=
            ((continuous_apply j.succ).comp hc_cont).continuousAt.tendsto.comp hrep_tendsto
          simpa [hc1_succ j] using h1.norm
        simpa using tendsto_finsetSum Finset.univ fun j _ ↦ hterm j
      have hev1 : ∀ᶠ t in atTop, 1 / 2 < ‖c (rep t) 0‖ :=
        hc0_lim.eventually (lt_mem_nhds (by norm_num))
      have hev2 : ∀ᶠ t in atTop, (∑ j : Fin n, ‖c (rep t) j.succ‖) < 1 / (2 * R') :=
        hcsucc_lim.eventually (gt_mem_nhds (by positivity))
      obtain ⟨T, hT⟩ := eventually_atTop.mp (hev1.and (hev2.and (eventually_ge_atTop (0 : ℝ))))
      refine ⟨T, (hT T le_rfl).2.2, fun t ht z hFz ↦ ?_⟩
      obtain ⟨h1, h2, _⟩ := hT t ht
      have hFz0 : c (rep t) 0 = -∑ j : Fin n, c (rep t) j.succ * z j :=
        eq_neg_of_add_eq_zero_left hFz
      have hnorm_le : ‖c (rep t) 0‖ ≤ (∑ j : Fin n, ‖c (rep t) j.succ‖) * ‖z‖ := by
        calc
          ‖c (rep t) 0‖ = ‖∑ j : Fin n, c (rep t) j.succ * z j‖ := by rw [hFz0, norm_neg]
          _ ≤ ∑ j : Fin n, ‖c (rep t) j.succ * z j‖ := norm_sum_le _ _
          _ = ∑ j : Fin n, ‖c (rep t) j.succ‖ * ‖z j‖ := by simp
          _ ≤ ∑ j : Fin n, ‖c (rep t) j.succ‖ * ‖z‖ := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (norm_le_pi_norm z j) (norm_nonneg _)
          _ = (∑ j : Fin n, ‖c (rep t) j.succ‖) * ‖z‖ := (Finset.sum_mul _ _ _).symm
      by_contra! hle
      have hle' : ‖z‖ ≤ R' := hle.trans (by linarith [le_max_left R 0])
      have hprod : (∑ j : Fin n, ‖c (rep t) j.succ‖) * ‖z‖ ≤
          (∑ j : Fin n, ‖c (rep t) j.succ‖) * R' :=
        mul_le_mul_of_nonneg_left hle' (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      have hlt_half : (∑ j : Fin n, ‖c (rep t) j.succ‖) * R' < 1 / 2 := by
        calc
          (∑ j : Fin n, ‖c (rep t) j.succ‖) * R' < (1 / (2 * R')) * R' :=
            mul_lt_mul_of_pos_right h2 hR'_pos
          _ = 1 / 2 := by field_simp
      linarith
    rw [mem_okaPolyHullDeg_iff]
    push Not
    refine ⟨0, F, hF_curve, hFs, hinf, hdisj⟩

/-- **Remark 3** (`main.tex:209`, sentence 2 — projective-dual iff): for $n \ge 1$ and compact
$K \subseteq \mathbb{C}^n$, $K$ is Oka $1$-polynomially convex if and only if every point
$z_0 \notin K$ lies on some projective hyperplane in the connected component of $H_\infty$ inside
$K^*$. -/
theorem isOkaPolynomiallyConvexDeg_one_iff_dual {n : ℕ} (hn : 1 ≤ n) {K : Set (Fin n → ℂ)}
    (hK : IsCompact K) :
    IsOkaPolynomiallyConvexDeg 1 K ↔
      ∀ z₀ ∉ K, ∃ a ∈ connectedComponentIn (dualCompl K) (inftyHyperplane n),
        affineEmbed n z₀ ∈ projHyperplane a := by
  have hcomp : pathComponentIn (dualCompl K) (inftyHyperplane n) =
      connectedComponentIn (dualCompl K) (inftyHyperplane n) :=
    pathComponentIn_eq_connectedComponentIn_of_isOpen (isOpen_dualCompl hK) (inftyHyperplane n)
  rw [isOkaPolynomiallyConvexDeg_iff]
  constructor
  · intro hsub z₀ hz₀
    have hnot : z₀ ∉ okaPolyHullDeg 1 K := fun hmem ↦ hz₀ (hsub hmem)
    rw [mem_okaPolyHullDeg_one_iff_dual hn hK, hcomp] at hnot
    exact hnot
  · intro h z₀ hz₀
    by_contra hz₀K
    have hnot : z₀ ∉ okaPolyHullDeg 1 K := by
      rw [mem_okaPolyHullDeg_one_iff_dual hn hK, hcomp]
      exact h z₀ hz₀K
    exact hnot hz₀

/-- **Remark 3** (`main.tex:209`, sentence 2 — sufficient criterion): for $n \ge 1$, if a compact
set $K \subseteq \mathbb{C}^n$ is linearly convex and its projective dual complement
$K^* \subset \mathbb{CP}^{n*}$ is connected (`IsPreconnected (dualCompl K)`), then $K$ is Oka
$1$-polynomially convex. -/
theorem isOkaPolynomiallyConvexDeg_one_of_linearlyConvex_of_isPreconnected {n : ℕ} (hn : 1 ≤ n)
    {K : Set (Fin n → ℂ)} (hK : IsCompact K) (hlc : IsLinearlyConvex K)
    (hconn : IsPreconnected (dualCompl K)) :
    IsOkaPolynomiallyConvexDeg 1 K := by
  rw [isOkaPolynomiallyConvexDeg_one_iff_dual hn hK]
  intro z₀ hz₀
  obtain ⟨a, ha_dual, ha_z₀⟩ := hlc z₀ hz₀
  refine ⟨a, ?_, ha_z₀⟩
  rwa [hconn.connectedComponentIn (inftyHyperplane_mem_dualCompl K)]

end

end ProjectiveDuality

section DimensionOne

/-- **Remark 4** (`main.tex:211–215`): for any compact set $K \subseteq \mathbb{C}$, the planar
Oka $1$-polynomial hull $\mathcal{P}^{\mathrm{Oka}}_1(K)$ equals the filled hull
$\widehat{K} = \mathbb{C} \setminus V$ (the complement of the unbounded connected component(s) of
$\mathbb{C} \setminus K$). -/
theorem okaPolyHullDeg₁_one_eq_filledHull {K : Set ℂ} (hK : IsCompact K) :
    okaPolyHullDeg₁ 1 K = TauCeti.filledHull K :=
  Complex.okaPolyHullDeg₁_one_eq_filledHull hK

/-- **Remark 4** (`main.tex:211–212`): if $K \subseteq \mathbb{C}$ is compact and polynomially
convex, then $\mathcal{P}^{\mathrm{Oka}}_1(K) = K$. -/
theorem okaPolyHullDeg₁_one_eq_self_of_isPolynomiallyConvex {K : Set ℂ} (hK : IsCompact K)
    (hconv : IsPolynomiallyConvexDeg₁ ⊤ K) : okaPolyHullDeg₁ 1 K = K :=
  isOkaPolynomiallyConvexDeg₁_one_of_isPolynomiallyConvexDeg₁_top hK hconv

end DimensionOne

end Papers.arxiv_2403_14529
