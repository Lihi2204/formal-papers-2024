module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shu-Yu Hsu, "A note on the radially
   symmetry in the moving plane method", arXiv:2409.10834, https://arxiv.org/abs/2409.10834.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shu-Yu Hsu, "A note on the radially symmetry in
the moving plane method", arXiv:2409.10834 (v1), https://arxiv.org/abs/2409.10834. Original paper
copyright (c) 2024 Shu-Yu Hsu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2409_10834/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.Isometry

import TauCeti.Geometry.Sphere.LinearIsometry

/-!
# Moving-Plane Geometry and Radial Symmetry Predicates in Euclidean Space

Under standard Lean axioms, this module develops the affine-hyperplane reflection geometry,
moving-plane caps, plane-reflection symmetry predicates, and radial symmetry characterizations on
`EuclideanSpace ℝ (Fin n)` underlying the moving plane method:

1. **Moving-plane hyperplanes, caps, and reflections**:
   * `Papers.arxiv_2409_10834.movingPlane`: the affine hyperplane $T_\lambda^\nu = \{x \in
     \mathbb{R}^n : \langle x, \nu \rangle = \lambda\}$.
   * `Papers.arxiv_2409_10834.movingCap`: the open half-space cap $\Sigma_\lambda^\nu = \{x \in
     \Omega : \langle x, \nu \rangle < \lambda\}$.
   * `Papers.arxiv_2409_10834.movingPlaneReflect` and
     `Papers.arxiv_2409_10834.movingPlaneReflectEquiv`: the affine reflection
     $x^\ast = x - 2(\langle x, \nu \rangle - \lambda)\nu$ across $T_\lambda^\nu$, packaged as an
     ambient Euclidean affine isometry equivalence for unit vectors $\nu$.
   * `Papers.arxiv_2409_10834.reflectedCap`: the reflected cap $\widetilde{\Sigma}_\lambda^\nu =
     \{x \in \Omega : x^\ast \in \Sigma_\lambda^\nu\}$.
2. **Plane-reflection and radial symmetry predicates**:
   * `Papers.arxiv_2409_10834.IsPlaneSymmetricSet` and
     `Papers.arxiv_2409_10834.IsPlaneSymmetricFunOn`: domain invariance and cap-reflection
     symmetry $u(x) = u(x^\ast)$ across $T_\lambda^\nu$.
   * `Papers.arxiv_2409_10834.IsRadiallySymmetricSet`,
     `Papers.arxiv_2409_10834.IsRadiallySymmetricOn`, and
     `Papers.arxiv_2409_10834.IsRadiallySymmetric`: radial symmetry of domains and scalar
     functions about a center $x_0 \in \mathbb{R}^n$, together with equivalences to
     $\mathrm{O}(n)$-invariance and radial profile factorization.
   * `Papers.arxiv_2409_10834.isRadiallySymmetricSet_of_forall_unit_plane`,
     `Papers.arxiv_2409_10834.isRadiallySymmetricOn_of_forall_unit_plane`, and
     `Papers.arxiv_2409_10834.isRadiallySymmetric_of_forall_unit_plane`: bisector-reflection
     deduction of radial symmetry about $x_0$ once all unit-normal reflection hyperplanes pass
     through $x_0$.

## Main declarations

* `Papers.arxiv_2409_10834.movingPlane`, `Papers.arxiv_2409_10834.movingCap`,
  `Papers.arxiv_2409_10834.movingPlaneReflect`,
  `Papers.arxiv_2409_10834.movingPlaneReflectEquiv`, `Papers.arxiv_2409_10834.reflectedCap`.
* `Papers.arxiv_2409_10834.IsPlaneSymmetricSet`,
  `Papers.arxiv_2409_10834.IsPlaneSymmetricFunOn`,
  `Papers.arxiv_2409_10834.IsPlaneSymmetricFunOn.eq_on_domain`.
* `Papers.arxiv_2409_10834.IsRadiallySymmetricSet`,
  `Papers.arxiv_2409_10834.IsRadiallySymmetricOn`,
  `Papers.arxiv_2409_10834.IsRadiallySymmetric`,
  `Papers.arxiv_2409_10834.isRadiallySymmetric_iff_forall_linearIsometryEquiv`,
  `Papers.arxiv_2409_10834.isRadiallySymmetric_iff_exists_radial_fn`.
* `Papers.arxiv_2409_10834.isRadiallySymmetricSet_of_forall_unit_plane`,
  `Papers.arxiv_2409_10834.isRadiallySymmetricOn_of_forall_unit_plane`,
  `Papers.arxiv_2409_10834.isRadiallySymmetric_of_forall_unit_plane`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.10834v1`), Abstract and
Section 1 (lines 78–80, 123–145, 222–225, 295–297):
* Definitions of $T_\lambda^\nu$, $\Sigma_\lambda^\nu$, $x^\ast$, and
  $\widetilde{\Sigma}_\lambda^\nu$ (`main.tex:124–130`), reflection symmetry condition
  `\label{u-reflection-symmetric}` (`main.tex:143–145`), and the deduction of radial symmetry from
  common-point hyperplane reflections (`main.tex:222–225`, `295–297`).

## Formalization Notes

None in this module (see `README.md#formalization-notes` for the spherical-shell discrepancy on
bounded domains).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_10834

open Metric Set
open scoped RealInnerProductSpace

section MovingPlaneGeometry

variable {n : ℕ}

/-- Affine moving hyperplane $T_\lambda^\nu = \{x \in \mathbb{R}^n : \langle x, \nu \rangle =
\lambda\}$. -/
def movingPlane (ν : EuclideanSpace ℝ (Fin n)) (l : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ⟪x, ν⟫ = l}

/-- Definitional unfolding of `movingPlane`. -/
theorem movingPlane_def (ν : EuclideanSpace ℝ (Fin n)) (l : ℝ) :
    movingPlane ν l = {x | ⟪x, ν⟫ = l} := by
  rfl

@[simp, grind =]
theorem mem_movingPlane_iff {ν : EuclideanSpace ℝ (Fin n)} {l : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ movingPlane ν l ↔ ⟪x, ν⟫ = l := by
  rfl

/-- Open half-space cap $\Sigma_\lambda^\nu = \{x \in \Omega : \langle x, \nu \rangle < \lambda\}$
cut off from $\Omega \subseteq \mathbb{R}^n$ by $T_\lambda^\nu$. -/
def movingCap (ν : EuclideanSpace ℝ (Fin n)) (l : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ Ω | ⟪x, ν⟫ < l}

/-- Definitional unfolding of `movingCap`. -/
theorem movingCap_def (ν : EuclideanSpace ℝ (Fin n)) (l : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    movingCap ν l Ω = {x ∈ Ω | ⟪x, ν⟫ < l} := by
  rfl

@[simp, grind =]
theorem mem_movingCap_iff {ν : EuclideanSpace ℝ (Fin n)} {l : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ movingCap ν l Ω ↔ x ∈ Ω ∧ ⟪x, ν⟫ < l := by
  rfl

/-- Every cap $\Sigma_\lambda^\nu$ is contained in the ambient domain $\Omega$. -/
theorem movingCap_subset (ν : EuclideanSpace ℝ (Fin n)) (l : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    movingCap ν l Ω ⊆ Ω :=
  fun _ hx ↦ hx.1

/-- Affine reflection $x^\ast = x - 2(\langle x, \nu \rangle - \lambda)\nu$ of $x \in \mathbb{R}^n$
across the hyperplane $T_\lambda^\nu$. -/
def movingPlaneReflect (ν : EuclideanSpace ℝ (Fin n)) (l : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x - (2 * (⟪x, ν⟫ - l)) • ν

/-- Definitional unfolding of `movingPlaneReflect`. -/
theorem movingPlaneReflect_def (ν : EuclideanSpace ℝ (Fin n)) (l : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    movingPlaneReflect ν l x = x - (2 * (⟪x, ν⟫ - l)) • ν := by
  rfl

/-- Linear reflection $x \mapsto x - 2\langle x, \nu \rangle \nu$ across $\nu^\perp$ for a unit
vector $\nu \in \mathbb{R}^n$, packaged as a linear isometry equivalence. -/
def movingPlaneLinearReflect {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := x - (2 * ⟪x, ν⟫) • ν
  invFun x := x - (2 * ⟪x, ν⟫) • ν
  map_add' x y := by
    rw [inner_add_left, mul_add, add_smul]
    abel
  map_smul' c x := by
    simp only [real_inner_smul_left, RingHom.id_apply, smul_sub, smul_smul]
    congr 2
    ring
  left_inv x := by
    have hν2 : ⟪ν, ν⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
    dsimp only
    rw [inner_sub_left, real_inner_smul_left, hν2, mul_one,
      show 2 * (⟪x, ν⟫ - 2 * ⟪x, ν⟫) = -(2 * ⟪x, ν⟫) by ring, neg_smul, sub_neg_eq_add,
      sub_add_cancel]
  right_inv x := by
    have hν2 : ⟪ν, ν⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
    dsimp only
    rw [inner_sub_left, real_inner_smul_left, hν2, mul_one,
      show 2 * (⟪x, ν⟫ - 2 * ⟪x, ν⟫) = -(2 * ⟪x, ν⟫) by ring, neg_smul, sub_neg_eq_add,
      sub_add_cancel]
  norm_map' x := by
    change ‖x - (2 * ⟪x, ν⟫) • ν‖ = ‖x‖
    have hν2 : ‖ν‖ ^ 2 = 1 := by rw [hν, one_pow]
    have hsq : ‖x - (2 * ⟪x, ν⟫) • ν‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        hν2]
      ring
    nlinarith [norm_nonneg (x - (2 * ⟪x, ν⟫) • ν), norm_nonneg x]

@[simp, grind =]
theorem movingPlaneLinearReflect_apply {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    movingPlaneLinearReflect hν x = x - (2 * ⟪x, ν⟫) • ν := by
  rfl

@[simp]
theorem movingPlaneLinearReflect_symm {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) :
    (movingPlaneLinearReflect hν).symm = movingPlaneLinearReflect hν := by
  rfl

/-- Affine reflection across $T_\lambda^\nu$ for a unit vector $\nu \in \mathbb{R}^n$, packaged as
an ambient Euclidean affine isometry equivalence. -/
def movingPlaneReflectEquiv {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) (l : ℝ) :
    EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n) :=
  AffineIsometryEquiv.mk' (movingPlaneReflect ν l) (movingPlaneLinearReflect hν) 0 fun x ↦ by
    simp only [vsub_eq_sub, sub_zero, vadd_eq_add, movingPlaneLinearReflect_apply,
      movingPlaneReflect_def, inner_zero_left, zero_sub, mul_neg, neg_smul]
    rw [mul_sub, sub_smul]
    abel

@[simp, grind =]
theorem movingPlaneReflectEquiv_apply {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) (l : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    movingPlaneReflectEquiv hν l x = movingPlaneReflect ν l x := by
  rfl

/-- `movingPlaneReflect ν l` is involutive whenever $\|\nu\| = 1$. -/
theorem movingPlaneReflect_involutive {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) (l : ℝ) :
    Function.Involutive (movingPlaneReflect ν l) := fun x ↦ by
  have hν2 : ⟪ν, ν⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
  simp only [movingPlaneReflect_def]
  rw [inner_sub_left, real_inner_smul_left, hν2, mul_one, sub_sub, ← add_smul]
  have hzero : 2 * (⟪x, ν⟫ - l) + 2 * (⟪x, ν⟫ - 2 * (⟪x, ν⟫ - l) - l) = 0 := by ring
  rw [hzero, zero_smul, sub_zero]

@[simp]
theorem movingPlaneReflect_idem {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) (l : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    movingPlaneReflect ν l (movingPlaneReflect ν l x) = x :=
  movingPlaneReflect_involutive hν l x

@[simp]
theorem movingPlaneReflectEquiv_symm {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) (l : ℝ) :
    (movingPlaneReflectEquiv hν l).symm = movingPlaneReflectEquiv hν l :=
  AffineIsometryEquiv.ext fun x ↦
    (movingPlaneReflectEquiv hν l).symm_apply_eq.mpr
      (by simpa only [movingPlaneReflectEquiv_apply] using (movingPlaneReflect_idem hν l x).symm)

/-- Inner product of $x^\ast$ with a unit normal $\nu$: $\langle x^\ast, \nu \rangle =
2\lambda - \langle x, \nu \rangle$. -/
theorem inner_movingPlaneReflect {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) (l : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ⟪movingPlaneReflect ν l x, ν⟫ = 2 * l - ⟪x, ν⟫ := by
  have hν2 : ⟪ν, ν⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
  rw [movingPlaneReflect_def, inner_sub_left, real_inner_smul_left, hν2, mul_one]
  ring

/-- Points on the hyperplane $T_\lambda^\nu$ are fixed by `movingPlaneReflect ν l`. -/
theorem movingPlaneReflect_of_mem_movingPlane {ν : EuclideanSpace ℝ (Fin n)} {l : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ movingPlane ν l) :
    movingPlaneReflect ν l x = x := by
  rw [movingPlaneReflect_def, mem_movingPlane_iff.mp hx, sub_self, mul_zero, zero_smul, sub_zero]

/-- For a unit normal $\nu$, `movingPlaneReflect ν l x = x` holds if and only if
$x \in T_\lambda^\nu$. -/
theorem movingPlaneReflect_eq_self_iff {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) {l : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    movingPlaneReflect ν l x = x ↔ x ∈ movingPlane ν l := by
  refine ⟨fun h ↦ ?_, movingPlaneReflect_of_mem_movingPlane⟩
  have h0 : (2 * (⟪x, ν⟫ - l)) • ν = 0 := by
    have hsub := congrArg (fun z ↦ x - z) h
    simpa [movingPlaneReflect_def] using hsub
  have hν0 : ν ≠ 0 := norm_ne_zero_iff.mp (by rw [hν]; exact one_ne_zero)
  have hsc : 2 * (⟪x, ν⟫ - l) = 0 := (smul_eq_zero.mp h0).resolve_right hν0
  rw [mem_movingPlane_iff]
  linarith

/-- Reflection across a hyperplane $T_\lambda^\nu$ passing through $x_0$ preserves distance to
$x_0$. -/
theorem norm_movingPlaneReflect_sub_of_mem_movingPlane {ν : EuclideanSpace ℝ (Fin n)}
    (hν : ‖ν‖ = 1) {l : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ movingPlane ν l)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖movingPlaneReflect ν l x - x₀‖ = ‖x - x₀‖ := by
  have hx₀' : movingPlaneReflectEquiv hν l x₀ = x₀ := movingPlaneReflect_of_mem_movingPlane hx₀
  calc ‖movingPlaneReflect ν l x - x₀‖
      = dist (movingPlaneReflectEquiv hν l x) (movingPlaneReflectEquiv hν l x₀) := by
          rw [movingPlaneReflectEquiv_apply, hx₀', dist_eq_norm]
    _ = dist x x₀ := (movingPlaneReflectEquiv hν l).isometry.dist_eq x x₀
    _ = ‖x - x₀‖ := dist_eq_norm x x₀

/-- Bisector hyperplane reflection: if $x \ne y$ satisfy $\|x - x_0\| = \|y - x_0\|$, then the unit
vector $\nu = \|x - y\|^{-1}(x - y)$ reflects $x$ across $T_{\langle x_0, \nu \rangle}^\nu$ to
$y$. -/
theorem movingPlaneReflect_bisector {x y x₀ : EuclideanSpace ℝ (Fin n)} (hne : x ≠ y)
    (hnorm : ‖x - x₀‖ = ‖y - x₀‖) :
    let ν := ‖x - y‖⁻¹ • (x - y)
    ν ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∧
      movingPlaneReflect ν ⟪x₀, ν⟫ x = y := by
  dsimp only
  have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let ν : EuclideanSpace ℝ (Fin n) := ‖x - y‖⁻¹ • (x - y)
  have hν : ‖ν‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxy_pos.le), inv_mul_cancel₀ hxy_pos.ne']
  refine ⟨mem_sphere_zero_iff_norm.mpr hν, ?_⟩
  have h2in : 2 * ⟪x - x₀, x - y⟫ = ‖x - y‖ ^ 2 := by
    have hsub : x - y = (x - x₀) - (y - x₀) := by abel
    have h1 : ‖x - y‖ ^ 2 = ‖x - x₀‖ ^ 2 - 2 * ⟪x - x₀, y - x₀⟫ + ‖y - x₀‖ ^ 2 := by
      rw [hsub, norm_sub_sq_real]
    have h2 : ⟪x - x₀, x - y⟫ = ‖x - x₀‖ ^ 2 - ⟪x - x₀, y - x₀⟫ := by
      rw [hsub, inner_sub_right, real_inner_self_eq_norm_sq]
    rw [hnorm] at h1 h2
    linarith
  rw [movingPlaneReflect_def, ← inner_sub_left]
  change x - (2 * ⟪x - x₀, ‖x - y‖⁻¹ • (x - y)⟫) • (‖x - y‖⁻¹ • (x - y)) = y
  rw [real_inner_smul_right, smul_smul]
  have hcoeff : 2 * (‖x - y‖⁻¹ * ⟪x - x₀, x - y⟫) * ‖x - y‖⁻¹ = 1 := by
    calc 2 * (‖x - y‖⁻¹ * ⟪x - x₀, x - y⟫) * ‖x - y‖⁻¹
        = (2 * ⟪x - x₀, x - y⟫) * (‖x - y‖⁻¹ * ‖x - y‖⁻¹) := by ring
      _ = ‖x - y‖ ^ 2 * (‖x - y‖⁻¹ * ‖x - y‖⁻¹) := by rw [h2in]
      _ = 1 := by field_simp [hxy_pos.ne']
  rw [hcoeff, one_smul, sub_sub_cancel]

/-- Reflected cap $\widetilde{\Sigma}_\lambda^\nu = \{x \in \Omega : x^\ast \in
\Sigma_\lambda^\nu\}$. -/
def reflectedCap (ν : EuclideanSpace ℝ (Fin n)) (l : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ Ω | movingPlaneReflect ν l x ∈ movingCap ν l Ω}

/-- Definitional unfolding of `reflectedCap`. -/
theorem reflectedCap_def (ν : EuclideanSpace ℝ (Fin n)) (l : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    reflectedCap ν l Ω = {x ∈ Ω | movingPlaneReflect ν l x ∈ movingCap ν l Ω} := by
  rfl

@[simp, grind =]
theorem mem_reflectedCap_iff {ν : EuclideanSpace ℝ (Fin n)} {l : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ reflectedCap ν l Ω ↔ x ∈ Ω ∧ movingPlaneReflect ν l x ∈ movingCap ν l Ω := by
  rfl

/-- Every reflected cap $\widetilde{\Sigma}_\lambda^\nu$ is contained in $\Omega$. -/
theorem reflectedCap_subset (ν : EuclideanSpace ℝ (Fin n)) (l : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    reflectedCap ν l Ω ⊆ Ω :=
  fun _ hx ↦ hx.1

/-- On the whole space $\mathbb{R}^n$, membership in $\widetilde{\Sigma}_\lambda^\nu$
($\|\nu\| = 1$) is equivalent to $\lambda < \langle x, \nu \rangle$. -/
theorem mem_reflectedCap_univ_iff {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) {l : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ reflectedCap ν l univ ↔ l < ⟪x, ν⟫ := by
  rw [mem_reflectedCap_iff, mem_movingCap_iff, inner_movingPlaneReflect hν]
  simp only [mem_univ, true_and]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end MovingPlaneGeometry

section SymmetryPredicates

variable {n : ℕ}

/-- A subset $\Omega \subseteq \mathbb{R}^n$ is symmetric about the hyperplane $T_\lambda^\nu$ if
$x \in \Omega \iff x^\ast \in \Omega$ for all $x \in \mathbb{R}^n$. -/
def IsPlaneSymmetricSet (ν : EuclideanSpace ℝ (Fin n)) (l : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin n), x ∈ Ω ↔ movingPlaneReflect ν l x ∈ Ω

/-- Definitional unfolding of `IsPlaneSymmetricSet`. -/
theorem isPlaneSymmetricSet_def (ν : EuclideanSpace ℝ (Fin n)) (l : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsPlaneSymmetricSet ν l Ω =
      ∀ x : EuclideanSpace ℝ (Fin n), x ∈ Ω ↔ movingPlaneReflect ν l x ∈ Ω := by
  rfl

@[simp, grind =]
theorem isPlaneSymmetricSet_iff {ν : EuclideanSpace ℝ (Fin n)} {l : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} :
    IsPlaneSymmetricSet ν l Ω ↔
      ∀ x : EuclideanSpace ℝ (Fin n), x ∈ Ω ↔ movingPlaneReflect ν l x ∈ Ω := by
  rfl

/-- The whole space $\mathbb{R}^n$ is symmetric about every hyperplane $T_\lambda^\nu$. -/
theorem isPlaneSymmetricSet_univ (ν : EuclideanSpace ℝ (Fin n)) (l : ℝ) :
    IsPlaneSymmetricSet ν l univ :=
  fun _ ↦ by simp

/-- When $\Omega$ is symmetric about $T_\lambda^\nu$ ($\|\nu\| = 1$),
$\widetilde{\Sigma}_\lambda^\nu$ coincides with the opposite cap
$\{x \in \Omega : \lambda < \langle x, \nu \rangle\}$. -/
theorem mem_reflectedCap_iff_inner_gt {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) {l : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsPlaneSymmetricSet ν l Ω)
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ reflectedCap ν l Ω ↔ x ∈ Ω ∧ l < ⟪x, ν⟫ := by
  rw [mem_reflectedCap_iff, mem_movingCap_iff, inner_movingPlaneReflect hν]
  exact ⟨fun ⟨hx, _, hlt⟩ ↦ ⟨hx, by linarith⟩,
    fun ⟨hx, hgt⟩ ↦ ⟨hx, (hΩ x).mp hx, by linarith⟩⟩

/-- A function $u : \mathbb{R}^n \to \mathbb{R}$ satisfies the cap-reflection symmetry condition
$u(x) = u(x^\ast)$ for all $x \in \Sigma_\lambda^\nu$. -/
def IsPlaneSymmetricFunOn (ν : EuclideanSpace ℝ (Fin n)) (l : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x ∈ movingCap ν l Ω, u x = u (movingPlaneReflect ν l x)

/-- Definitional unfolding of `IsPlaneSymmetricFunOn`. -/
theorem isPlaneSymmetricFunOn_def (ν : EuclideanSpace ℝ (Fin n)) (l : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsPlaneSymmetricFunOn ν l Ω u =
      ∀ x ∈ movingCap ν l Ω, u x = u (movingPlaneReflect ν l x) := by
  rfl

@[simp, grind =]
theorem isPlaneSymmetricFunOn_iff {ν : EuclideanSpace ℝ (Fin n)} {l : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsPlaneSymmetricFunOn ν l Ω u ↔
      ∀ x ∈ movingCap ν l Ω, u x = u (movingPlaneReflect ν l x) := by
  rfl

/-- If $\Omega$ is symmetric about $T_\lambda^\nu$ ($\|\nu\| = 1$) and $u$ satisfies
`IsPlaneSymmetricFunOn ν l Ω u`, then $u(x^\ast) = u(x)$ for every $x \in \Omega$. -/
theorem IsPlaneSymmetricFunOn.eq_on_domain {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1)
    {l : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsPlaneSymmetricSet ν l Ω) (hu : IsPlaneSymmetricFunOn ν l Ω u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    u (movingPlaneReflect ν l x) = u x := by
  rcases lt_trichotomy ⟪x, ν⟫ l with hlt | heq | hgt
  · exact (hu x ⟨hx, hlt⟩).symm
  · rw [movingPlaneReflect_of_mem_movingPlane heq]
  · have hmem : movingPlaneReflect ν l x ∈ movingCap ν l Ω := by
      rw [mem_movingCap_iff, inner_movingPlaneReflect hν]
      exact ⟨(hΩ x).mp hx, by linarith⟩
    have hsym := hu (movingPlaneReflect ν l x) hmem
    rwa [movingPlaneReflect_idem hν l x] at hsym

/-- A subset $\Omega \subseteq \mathbb{R}^n$ is radially symmetric about $x_0 \in \mathbb{R}^n$ if
membership in $\Omega$ depends only on Euclidean distance to $x_0$. -/
def IsRadiallySymmetricSet (x₀ : EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x y : EuclideanSpace ℝ (Fin n), ‖x - x₀‖ = ‖y - x₀‖ → (x ∈ Ω ↔ y ∈ Ω)

/-- Definitional unfolding of `IsRadiallySymmetricSet`. -/
theorem isRadiallySymmetricSet_def (x₀ : EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsRadiallySymmetricSet x₀ Ω =
      ∀ x y : EuclideanSpace ℝ (Fin n), ‖x - x₀‖ = ‖y - x₀‖ → (x ∈ Ω ↔ y ∈ Ω) := by
  rfl

@[simp, grind =]
theorem isRadiallySymmetricSet_iff {x₀ : EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} :
    IsRadiallySymmetricSet x₀ Ω ↔
      ∀ x y : EuclideanSpace ℝ (Fin n), ‖x - x₀‖ = ‖y - x₀‖ → (x ∈ Ω ↔ y ∈ Ω) := by
  rfl

/-- A function $u : \mathbb{R}^n \to \mathbb{R}$ is radially symmetric on $\Omega \subseteq
\mathbb{R}^n$ about $x_0 \in \mathbb{R}^n$ if $u(x) = u(y)$ for all $x, y \in \Omega$ with
$\|x - x_0\| = \|y - x_0\|$. -/
def IsRadiallySymmetricOn (x₀ : EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ y ∈ Ω, ‖x - x₀‖ = ‖y - x₀‖ → u x = u y

/-- Definitional unfolding of `IsRadiallySymmetricOn`. -/
theorem isRadiallySymmetricOn_def (x₀ : EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsRadiallySymmetricOn x₀ Ω u =
      ∀ x ∈ Ω, ∀ y ∈ Ω, ‖x - x₀‖ = ‖y - x₀‖ → u x = u y := by
  rfl

@[simp, grind =]
theorem isRadiallySymmetricOn_iff {x₀ : EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsRadiallySymmetricOn x₀ Ω u ↔
      ∀ x ∈ Ω, ∀ y ∈ Ω, ‖x - x₀‖ = ‖y - x₀‖ → u x = u y := by
  rfl

/-- A function $u : \mathbb{R}^n \to \mathbb{R}$ is radially symmetric on $\mathbb{R}^n$ about
$x_0 \in \mathbb{R}^n$ if $u(x) = u(y)$ whenever $\|x - x_0\| = \|y - x_0\|$. -/
def IsRadiallySymmetric (x₀ : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x y : EuclideanSpace ℝ (Fin n), ‖x - x₀‖ = ‖y - x₀‖ → u x = u y

/-- Definitional unfolding of `IsRadiallySymmetric`. -/
theorem isRadiallySymmetric_def (x₀ : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsRadiallySymmetric x₀ u =
      ∀ x y : EuclideanSpace ℝ (Fin n), ‖x - x₀‖ = ‖y - x₀‖ → u x = u y := by
  rfl

@[simp, grind =]
theorem isRadiallySymmetric_iff {x₀ : EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsRadiallySymmetric x₀ u ↔
      ∀ x y : EuclideanSpace ℝ (Fin n), ‖x - x₀‖ = ‖y - x₀‖ → u x = u y := by
  rfl

/-- Radial symmetry on `Set.univ` coincides with global radial symmetry `IsRadiallySymmetric`. -/
theorem isRadiallySymmetricOn_univ_iff {x₀ : EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsRadiallySymmetricOn x₀ univ u ↔ IsRadiallySymmetric x₀ u := by
  simp [IsRadiallySymmetricOn, IsRadiallySymmetric]

/-- Radial symmetry about $x_0$ is equivalent to invariance under every orthogonal transformation
$Q \in \mathrm{O}(n)$ centered at $x_0$. -/
theorem isRadiallySymmetric_iff_forall_linearIsometryEquiv {x₀ : EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsRadiallySymmetric x₀ u ↔
      ∀ (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
        (v : EuclideanSpace ℝ (Fin n)), u (x₀ + Q v) = u (x₀ + v) := by
  refine ⟨fun h Q v ↦ h (x₀ + Q v) (x₀ + v) (by simp), fun h x y hnorm ↦ ?_⟩
  rcases eq_or_ne (x - x₀) 0 with hx0 | hx0
  · have hy0 : y - x₀ = 0 := norm_eq_zero.mp (hnorm.symm.trans (norm_eq_zero.mpr hx0))
    rw [sub_eq_zero.mp hx0, sub_eq_zero.mp hy0]
  · set r := ‖x - x₀‖
    have hr : 0 < r := norm_pos_iff.mpr hx0
    let ux : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨r⁻¹ • (x - x₀), mem_sphere_zero_iff_norm.mpr <| by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']⟩
    let uy : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨r⁻¹ • (y - x₀), mem_sphere_zero_iff_norm.mpr <| by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← hnorm,
          inv_mul_cancel₀ hr.ne']⟩
    obtain ⟨Q, hQ⟩ := MulAction.exists_smul_eq
      (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) ux uy
    have hQv : Q (x - x₀) = y - x₀ := by
      have hval : Q (r⁻¹ • (x - x₀)) = r⁻¹ • (y - x₀) := by
        simpa only [LinearIsometryEquiv.coe_smul_unitSphere, ux, uy] using congrArg Subtype.val hQ
      calc Q (x - x₀) = r • Q (r⁻¹ • (x - x₀)) := by
            rw [← map_smul, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
        _ = r • (r⁻¹ • (y - x₀)) := by rw [hval]
        _ = y - x₀ := by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    calc u x = u (x₀ + (x - x₀)) := by rw [add_sub_cancel]
      _ = u (x₀ + Q (x - x₀)) := (h Q (x - x₀)).symm
      _ = u (x₀ + (y - x₀)) := by rw [hQv]
      _ = u y := by rw [add_sub_cancel]

/-- Radial symmetry about $x_0$ is equivalent to factoring as $u(x) = \varphi(\|x - x_0\|)$ for
some radial function $\varphi : \mathbb{R} \to \mathbb{R}$. -/
theorem isRadiallySymmetric_iff_exists_radial_fn {x₀ : EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsRadiallySymmetric x₀ u ↔ ∃ φ : ℝ → ℝ, ∀ x : EuclideanSpace ℝ (Fin n), u x = φ ‖x - x₀‖ := by
  refine ⟨fun h ↦ ?_, fun ⟨φ, hφ⟩ x y hnorm ↦ by rw [hφ x, hφ y, hnorm]⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun _ ↦ u x₀, fun x ↦ congrArg u (Subsingleton.elim x x₀)⟩
  · let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    refine ⟨fun r ↦ u (x₀ + r • e₀), fun x ↦ h x (x₀ + ‖x - x₀‖ • e₀) ?_⟩
    rw [add_sub_cancel_left, norm_smul, he₀, mul_one, Real.norm_of_nonneg (norm_nonneg _)]

/-- If $\Omega \subseteq \mathbb{R}^n$ is symmetric about $T_{\langle x_0, \nu \rangle}^\nu$ for
every unit vector $\nu \in S^{n-1}$, then $\Omega$ is radially symmetric about $x_0$. -/
theorem isRadiallySymmetricSet_of_forall_unit_plane {x₀ : EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : ∀ ν ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, IsPlaneSymmetricSet ν ⟪x₀, ν⟫ Ω) :
    IsRadiallySymmetricSet x₀ Ω := by
  intro x y hnorm
  rcases eq_or_ne x y with rfl | hne
  · exact Iff.rfl
  · obtain ⟨hν, href⟩ := movingPlaneReflect_bisector hne hnorm
    rw [← href]
    exact hΩ _ hν x

/-- If $\Omega \subseteq \mathbb{R}^n$ and $u : \mathbb{R}^n \to \mathbb{R}$ are symmetric about
$T_{\langle x_0, \nu \rangle}^\nu$ for every unit vector $\nu \in S^{n-1}$, then $u$ is radially
symmetric on $\Omega$ about $x_0$. -/
theorem isRadiallySymmetricOn_of_forall_unit_plane {x₀ : EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : ∀ ν ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, IsPlaneSymmetricSet ν ⟪x₀, ν⟫ Ω)
    (hu : ∀ ν ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, IsPlaneSymmetricFunOn ν ⟪x₀, ν⟫ Ω u) :
    IsRadiallySymmetricOn x₀ Ω u := by
  intro x hx y _ hnorm
  rcases eq_or_ne x y with rfl | hne
  · rfl
  · obtain ⟨hν, href⟩ := movingPlaneReflect_bisector hne hnorm
    have hν1 : ‖‖x - y‖⁻¹ • (x - y)‖ = 1 := mem_sphere_zero_iff_norm.mp hν
    rw [← href]
    exact ((hu _ hν).eq_on_domain hν1 (hΩ _ hν) hx).symm

/-- If $u : \mathbb{R}^n \to \mathbb{R}$ satisfies $u(x) = u(x^\ast)$ on $\Sigma_{\langle x_0,
\nu \rangle}^\nu$ for every unit vector $\nu \in S^{n-1}$, then $u$ is radially symmetric about
$x_0$ on $\mathbb{R}^n$. -/
theorem isRadiallySymmetric_of_forall_unit_plane {x₀ : EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ∀ ν ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      IsPlaneSymmetricFunOn ν ⟪x₀, ν⟫ univ u) :
    IsRadiallySymmetric x₀ u :=
  isRadiallySymmetricOn_univ_iff.mp <|
    isRadiallySymmetricOn_of_forall_unit_plane (fun ν _ ↦ isPlaneSymmetricSet_univ ν _) hu

/-- Benchmark witness: $x \mapsto \|x - x_0\|^2$ is radially symmetric about $x_0$. -/
theorem isRadiallySymmetric_norm_sub_sq (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsRadiallySymmetric x₀ (fun x ↦ ‖x - x₀‖ ^ 2) := by
  intro x y h
  dsimp only
  rw [h]

/-- Negative benchmark witness: for any nonzero $v \in \mathbb{R}^n$, the linear functional
$x \mapsto \langle x - x_0, v \rangle$ is not radially symmetric about $x_0$. -/
theorem not_isRadiallySymmetric_inner_sub_of_ne_zero {x₀ v : EuclideanSpace ℝ (Fin n)}
    (hv : v ≠ 0) :
    ¬ IsRadiallySymmetric x₀ (fun x ↦ ⟪x - x₀, v⟫) := by
  intro hrad
  have h := hrad (x₀ + v) (x₀ - v) (by simp)
  have hsq : ⟪v, v⟫ = 0 := by
    simp only [add_sub_cancel_left, sub_sub_cancel_left, inner_neg_left] at h
    linarith
  exact hv (inner_self_eq_zero.mp hsq)

end SymmetryPredicates

end Papers.arxiv_2409_10834
