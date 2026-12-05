module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaston A. Brouwer, Jonathan Joe,
   Abby A. Noble, Matt Noble, "Problems on the Triangular Lattice", arXiv:2405.12321 (v1),
   https://arxiv.org/abs/2405.12321v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Geometry.Euclidean.EquilateralTriangle

/-!
# Planar Sixty-Degree Rotations and Stripe-Region Equilateral Separation

This module formalizes the planar Euclidean geometry of $\pm 60^\circ$ rotations around an
arbitrary center in $\mathbb{R}^2$, the third-vertex classification of planar equilateral
triangles, and the stripe-region separation theorem for equilateral triangles:

* **Planar $\pm 60^\circ$ rotations and third-vertex classification**: explicit coordinate maps
  `Papers.arxiv_2405_12321.rotSixtyCCW` and `Papers.arxiv_2405_12321.rotSixtyCW` on
  `EuclideanSpace ℝ (Fin 2)`, their center-point swap duality
  `rotSixtyCW c p = rotSixtyCCW p c`, mutual inversion, translation equivariance, preservation of
  all pairwise distances among `{c, p, rotSixty c p}`, and the equivalence characterizing the
  third vertex of any planar equilateral triangle on distinct base vertices `x ≠ y`.
* **Infinite planar stripe regions and reflection symmetry**: the left and right infinite planar
  stripes `leftStripeRegion` ($R_1$) and `rightStripeRegion`
  ($R_2$), together with the isometric horizontal reflection `reflectStripeAxis`
  across $x = \frac{\sqrt{3}}{4}\,m$ exchanging $R_1(n)$ and $R_2(m, n)$.
* **Stripe-region equilateral separation and translation invariance**: when $0 < m$, $0 < n$, and
  $\frac{4}{3}\,n < m$, no equilateral triangle in $\mathbb{R}^2$ whose vertices lie in
  $R_1(n) \cup R_2(m, n)$ can meet both $R_1(n)$ and $R_2(m, n)$, nor can it span any simultaneous
  translate $(t +_{\mathrm{v}} R_1(n)) \cup (t +_{\mathrm{v}} R_2(m, n))$.
* **Non-vacuity and sharpness**: nonemptiness of $R_1(n)$ and $R_2(m, n)$ for $0 \le n$, explicit
  equilateral triangles spanning $R_1(n)$ and $R_2(n, n)$ for every $n > 0$ ($m = n$), and an
  explicit boundary equilateral triangle spanning $R_1(n)$ and $R_2(\frac{4}{3}\,n, n)$ showing
  that the strict threshold $\frac{4}{3}\,n < m$ is sharp.

## Main declarations

* `rotSixtyCCW`, `rotSixtyCW`: counterclockwise and clockwise
  planar rotations by $\pi / 3$ around a center $c \in \mathbb{R}^2$.
* `Papers.arxiv_2405_12321.rotSixtyCW_eq_rotSixtyCCW_swap`,
  `Papers.arxiv_2405_12321.dist_eq_and_dist_eq_iff_eq_rotSixty`,
  `Papers.arxiv_2405_12321.equilateral_iff_points_eq_rotSixty`,
  `Papers.arxiv_2405_12321.equilateral_iff_points_two_eq_rotSixty`: center-swap identity and exact
  characterization of planar equilateral triangles via $\pm 60^\circ$ rotations.
* `equilateralTriangleOfPoints`: bundled `Affine.Triangle` constructed from any
  triple of planar points `(x, y, z)` with `x ≠ y` and `dist x z = dist y z = dist x y`.
* `Papers.arxiv_2405_12321.leftStripeRegion`, `Papers.arxiv_2405_12321.rightStripeRegion`,
  `Papers.arxiv_2405_12321.reflectStripeAxis`, `Papers.arxiv_2405_12321.isometry_reflectStripeAxis`,
  `Papers.arxiv_2405_12321.reflectStripeAxis_mem_rightStripeRegion_iff`: the infinite planar stripes
  $R_1(n)$ and $R_2(m, n)$ and the isometric vertical-axis reflection exchanging them.
* `Papers.arxiv_2405_12321.not_mem_rightStripeRegion_of_equilateral_points`,
  `Papers.arxiv_2405_12321.not_mem_leftStripeRegion_of_equilateral_points`,
  `Papers.arxiv_2405_12321.not_mem_rightStripeRegion_of_equilateral`,
  `Papers.arxiv_2405_12321.not_mem_leftStripeRegion_of_equilateral`,
  `Papers.arxiv_2405_12321.not_equilateral_spanning_stripeRegions`,
  `Papers.arxiv_2405_12321.not_equilateral_spanning_translated_stripeRegions`: impossibility of an
  equilateral triangle spanning $R_1(n)$ and $R_2(m, n)$ (or a common translate thereof) whenever
  $\frac{4}{3}\,n < m$.
* `Papers.arxiv_2405_12321.spanningStripeTriangleSelf`,
  `Papers.arxiv_2405_12321.exists_equilateral_spanning_stripeRegions_self`,
  `Papers.arxiv_2405_12321.exists_equilateral_spanning_stripeRegions_four_thirds`: explicit spanning
  equilateral counterexamples at $m = n$ and right at the critical threshold $m = \frac{4}{3}\,n$.

## Source correspondence

* Source paper: Gaston A. Brouwer, Jonathan Joe, Abby A. Noble, and Matt Noble, *Problems on the
  Triangular Lattice*, `arXiv:2405.12321v1`, Section 2.
* Lemma 2.3 (`\label{existenceofd}`):
  - Region definitions $R_1$ and $R_2$: `Papers.arxiv_2405_12321.leftStripeRegion`,
    `Papers.arxiv_2405_12321.rightStripeRegion`.
  - Symmetry across $x = \frac{\sqrt{3}}{4}\,m$: `Papers.arxiv_2405_12321.reflectStripeAxis`,
    `Papers.arxiv_2405_12321.isometry_reflectStripeAxis`,
    `Papers.arxiv_2405_12321.reflectStripeAxis_mem_rightStripeRegion_iff`,
    `Papers.arxiv_2405_12321.reflectStripeAxis_mem_leftStripeRegion_iff`.
  - Third-vertex $\pm 60^\circ$ rotation reduction: `Papers.arxiv_2405_12321.rotSixtyCCW`,
    `rotSixtyCW`, `dist_eq_and_dist_eq_iff_eq_rotSixty`,
    `Papers.arxiv_2405_12321.equilateral_iff_points_eq_rotSixty`,
    `Papers.arxiv_2405_12321.equilateral_iff_points_two_eq_rotSixty`.
  - Main separation lemma and translated corollaries:
    `Papers.arxiv_2405_12321.not_mem_rightStripeRegion_of_equilateral_points`,
    `Papers.arxiv_2405_12321.not_mem_leftStripeRegion_of_equilateral_points`,
    `Papers.arxiv_2405_12321.not_mem_rightStripeRegion_of_equilateral`,
    `Papers.arxiv_2405_12321.not_mem_leftStripeRegion_of_equilateral`,
    `Papers.arxiv_2405_12321.not_equilateral_spanning_stripeRegions`,
    `Papers.arxiv_2405_12321.not_mem_vadd_rightStripeRegion_of_equilateral_points`,
    `Papers.arxiv_2405_12321.not_mem_vadd_leftStripeRegion_of_equilateral_points`,
    `Papers.arxiv_2405_12321.not_mem_vadd_rightStripeRegion_of_equilateral`,
    `Papers.arxiv_2405_12321.not_mem_vadd_leftStripeRegion_of_equilateral`,
    `Papers.arxiv_2405_12321.not_equilateral_spanning_translated_stripeRegions`.
-/

@[expose] public section

open scoped EuclideanGeometry Pointwise

namespace Papers.arxiv_2405_12321

/-! ### Planar $\pm 60^\circ$ rotations and third-vertex classification -/

private lemma dist_sq_fin_two (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [PiLp.sub_apply]

private lemma ext_fin_two {p q : EuclideanSpace ℝ (Fin 2)} (h0 : p 0 = q 0) (h1 : p 1 = q 1) :
    p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma pair_apply_zero (a b : ℝ) : (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) 0 = a := rfl

private lemma pair_apply_one (a b : ℝ) : (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) 1 = b := rfl

/-- Counterclockwise rotation by $\pi / 3$ ($60^\circ$) in $\mathbb{R}^2$ of a point $p$ around a
center $c$. -/
noncomputable def rotSixtyCCW (c p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[c 0 + 1 / 2 * (p 0 - c 0) - Real.sqrt 3 / 2 * (p 1 - c 1),
     c 1 + Real.sqrt 3 / 2 * (p 0 - c 0) + 1 / 2 * (p 1 - c 1)]

/-- Definitional unfolding of `EuclideanGeometry.rotSixtyCCW`. -/
theorem rotSixtyCCW_def (c p : EuclideanSpace ℝ (Fin 2)) :
    rotSixtyCCW c p =
      !₂[c 0 + 1 / 2 * (p 0 - c 0) - Real.sqrt 3 / 2 * (p 1 - c 1),
         c 1 + Real.sqrt 3 / 2 * (p 0 - c 0) + 1 / 2 * (p 1 - c 1)] :=
  rfl

/-- First coordinate of `rotSixtyCCW c p`. -/
@[simp, grind =]
theorem rotSixtyCCW_apply_zero (c p : EuclideanSpace ℝ (Fin 2)) :
    rotSixtyCCW c p 0 = c 0 + 1 / 2 * (p 0 - c 0) - Real.sqrt 3 / 2 * (p 1 - c 1) :=
  rfl

/-- Second coordinate of `rotSixtyCCW c p`. -/
@[simp, grind =]
theorem rotSixtyCCW_apply_one (c p : EuclideanSpace ℝ (Fin 2)) :
    rotSixtyCCW c p 1 = c 1 + Real.sqrt 3 / 2 * (p 0 - c 0) + 1 / 2 * (p 1 - c 1) :=
  rfl

/-- Rotating a center $c$ counterclockwise by $\pi / 3$ around itself fixes $c$. -/
@[simp]
theorem rotSixtyCCW_self (c : EuclideanSpace ℝ (Fin 2)) : rotSixtyCCW c c = c := by
  apply ext_fin_two <;> simp

/-- Clockwise rotation by $\pi / 3$ ($60^\circ$) in $\mathbb{R}^2$ of a point $p$ around a center
$c$. -/
noncomputable def rotSixtyCW (c p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[c 0 + 1 / 2 * (p 0 - c 0) + Real.sqrt 3 / 2 * (p 1 - c 1),
     c 1 - Real.sqrt 3 / 2 * (p 0 - c 0) + 1 / 2 * (p 1 - c 1)]

/-- Definitional unfolding of `EuclideanGeometry.rotSixtyCW`. -/
theorem rotSixtyCW_def (c p : EuclideanSpace ℝ (Fin 2)) :
    rotSixtyCW c p =
      !₂[c 0 + 1 / 2 * (p 0 - c 0) + Real.sqrt 3 / 2 * (p 1 - c 1),
         c 1 - Real.sqrt 3 / 2 * (p 0 - c 0) + 1 / 2 * (p 1 - c 1)] :=
  rfl

/-- First coordinate of `rotSixtyCW c p`. -/
@[simp, grind =]
theorem rotSixtyCW_apply_zero (c p : EuclideanSpace ℝ (Fin 2)) :
    rotSixtyCW c p 0 = c 0 + 1 / 2 * (p 0 - c 0) + Real.sqrt 3 / 2 * (p 1 - c 1) :=
  rfl

/-- Second coordinate of `rotSixtyCW c p`. -/
@[simp, grind =]
theorem rotSixtyCW_apply_one (c p : EuclideanSpace ℝ (Fin 2)) :
    rotSixtyCW c p 1 = c 1 - Real.sqrt 3 / 2 * (p 0 - c 0) + 1 / 2 * (p 1 - c 1) :=
  rfl

/-- Rotating a center $c$ clockwise by $\pi / 3$ around itself fixes $c$. -/
@[simp]
theorem rotSixtyCW_self (c : EuclideanSpace ℝ (Fin 2)) : rotSixtyCW c c = c := by
  apply ext_fin_two <;> simp

/-- Rotating $p$ clockwise by $\pi / 3$ around $c$ produces the same point as rotating $c$
counterclockwise by $\pi / 3$ around $p$. -/
theorem rotSixtyCW_eq_rotSixtyCCW_swap (c p : EuclideanSpace ℝ (Fin 2)) :
    rotSixtyCW c p = rotSixtyCCW p c := by
  apply ext_fin_two
  · simp only [rotSixtyCW_apply_zero, rotSixtyCCW_apply_zero]
    ring
  · simp only [rotSixtyCW_apply_one, rotSixtyCCW_apply_one]
    ring

/-- Rotating $p$ counterclockwise by $\pi / 3$ around $c$ produces the same point as rotating $c$
clockwise by $\pi / 3$ around $p$. -/
theorem rotSixtyCCW_eq_rotSixtyCW_swap (c p : EuclideanSpace ℝ (Fin 2)) :
    rotSixtyCCW c p = rotSixtyCW p c :=
  (rotSixtyCW_eq_rotSixtyCCW_swap p c).symm

/-- Counterclockwise and clockwise $\pi / 3$ rotations around the same center $c$ are mutual
inverses: `rotSixtyCCW c (rotSixtyCW c p) = p`. -/
@[simp]
theorem rotSixtyCCW_rotSixtyCW (c p : EuclideanSpace ℝ (Fin 2)) :
    rotSixtyCCW c (rotSixtyCW c p) = p := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by positivity)
  apply ext_fin_two
  · simp only [rotSixtyCCW_apply_zero, rotSixtyCW_apply_zero, rotSixtyCW_apply_one]
    linear_combination (1 / 4 * (p 0 - c 0)) * hsq
  · simp only [rotSixtyCCW_apply_one, rotSixtyCW_apply_zero, rotSixtyCW_apply_one]
    linear_combination (1 / 4 * (p 1 - c 1)) * hsq

/-- Clockwise and counterclockwise $\pi / 3$ rotations around the same center $c$ are mutual
inverses: `rotSixtyCW c (rotSixtyCCW c p) = p`. -/
@[simp]
theorem rotSixtyCW_rotSixtyCCW (c p : EuclideanSpace ℝ (Fin 2)) :
    rotSixtyCW c (rotSixtyCCW c p) = p := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by positivity)
  apply ext_fin_two
  · simp only [rotSixtyCW_apply_zero, rotSixtyCCW_apply_zero, rotSixtyCCW_apply_one]
    linear_combination (1 / 4 * (p 0 - c 0)) * hsq
  · simp only [rotSixtyCW_apply_one, rotSixtyCCW_apply_zero, rotSixtyCCW_apply_one]
    linear_combination (1 / 4 * (p 1 - c 1)) * hsq

/-- Counterclockwise $\pi / 3$ rotation commutes with simultaneous vector translation of center and
point. -/
theorem rotSixtyCCW_vadd (t c p : EuclideanSpace ℝ (Fin 2)) :
    rotSixtyCCW (t +ᵥ c) (t +ᵥ p) = t +ᵥ rotSixtyCCW c p := by
  apply ext_fin_two
  · simp only [rotSixtyCCW_apply_zero, vadd_eq_add, PiLp.add_apply]
    ring
  · simp only [rotSixtyCCW_apply_one, vadd_eq_add, PiLp.add_apply]
    ring

/-- Clockwise $\pi / 3$ rotation commutes with simultaneous vector translation of center and
point. -/
theorem rotSixtyCW_vadd (t c p : EuclideanSpace ℝ (Fin 2)) :
    rotSixtyCW (t +ᵥ c) (t +ᵥ p) = t +ᵥ rotSixtyCW c p := by
  rw [rotSixtyCW_eq_rotSixtyCCW_swap, rotSixtyCCW_vadd, rotSixtyCW_eq_rotSixtyCCW_swap]

/-- Counterclockwise $\pi / 3$ rotation around $c$ preserves the distance from $c$ to $p$. -/
@[simp]
theorem dist_rotSixtyCCW_left (c p : EuclideanSpace ℝ (Fin 2)) :
    dist c (rotSixtyCCW c p) = dist c p := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  have hsq : dist c (rotSixtyCCW c p) ^ 2 = dist c p ^ 2 := by
    rw [dist_sq_fin_two, dist_sq_fin_two, rotSixtyCCW_apply_zero, rotSixtyCCW_apply_one]
    nlinarith [hsq3]
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq

/-- The chord between $p$ and its counterclockwise $\pi / 3$ rotation around $c$ has length
`dist c p`. -/
@[simp]
theorem dist_rotSixtyCCW_right (c p : EuclideanSpace ℝ (Fin 2)) :
    dist p (rotSixtyCCW c p) = dist c p := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  have hsq : dist p (rotSixtyCCW c p) ^ 2 = dist c p ^ 2 := by
    rw [dist_sq_fin_two, dist_sq_fin_two, rotSixtyCCW_apply_zero, rotSixtyCCW_apply_one]
    nlinarith [hsq3]
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq

/-- Clockwise $\pi / 3$ rotation around $c$ preserves the distance from $c$ to $p$. -/
@[simp]
theorem dist_rotSixtyCW_left (c p : EuclideanSpace ℝ (Fin 2)) :
    dist c (rotSixtyCW c p) = dist c p := by
  rw [rotSixtyCW_eq_rotSixtyCCW_swap, dist_rotSixtyCCW_right, dist_comm]

/-- The chord between $p$ and its clockwise $\pi / 3$ rotation around $c$ has length `dist c p`. -/
@[simp]
theorem dist_rotSixtyCW_right (c p : EuclideanSpace ℝ (Fin 2)) :
    dist p (rotSixtyCW c p) = dist c p := by
  rw [rotSixtyCW_eq_rotSixtyCCW_swap, dist_rotSixtyCCW_left, dist_comm]

/-- For distinct planar points $x \ne y$ in $\mathbb{R}^2$, a point $z$ lies at distance `dist x y`
from both $x$ and $y$ if and only if $z$ is obtained by rotating $y$ around $x$ by $\pi / 3$ either
counterclockwise or clockwise. -/
theorem dist_eq_and_dist_eq_iff_eq_rotSixty {x y z : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    dist x z = dist x y ∧ dist y z = dist x y ↔ z = rotSixtyCCW x y ∨ z = rotSixtyCW x y := by
  refine ⟨fun ⟨hxz, hyz⟩ ↦ ?_, ?_⟩
  · set dx := y 0 - x 0
    set dy := y 1 - x 1
    set ux := z 0 - x 0
    set uy := z 1 - x 1
    have hd_pos : 0 < dx ^ 2 + dy ^ 2 := by
      have hpos : 0 < dist x y ^ 2 := sq_pos_of_pos (dist_pos.mpr hxy)
      rw [dist_sq_fin_two] at hpos
      linarith
    have hnorm_u : ux ^ 2 + uy ^ 2 = dx ^ 2 + dy ^ 2 := by
      have h := congrArg (· ^ 2) hxz
      rw [dist_sq_fin_two, dist_sq_fin_two] at h
      linarith
    have hdot : dx * ux + dy * uy = 1 / 2 * (dx ^ 2 + dy ^ 2) := by
      have h := congrArg (· ^ 2) hyz
      rw [dist_sq_fin_two, dist_sq_fin_two] at h
      have hsub : (y 0 - z 0) ^ 2 + (y 1 - z 1) ^ 2 = (ux - dx) ^ 2 + (uy - dy) ^ 2 := by ring
      linarith
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by positivity)
    have hcross_sq : (dx * uy - dy * ux) ^ 2 = (Real.sqrt 3 / 2 * (dx ^ 2 + dy ^ 2)) ^ 2 := by
      have hlagr : (dx ^ 2 + dy ^ 2) * (ux ^ 2 + uy ^ 2) =
          (dx * ux + dy * uy) ^ 2 + (dx * uy - dy * ux) ^ 2 := by ring
      rw [hnorm_u, hdot] at hlagr
      have rhs_eq : (Real.sqrt 3 / 2 * (dx ^ 2 + dy ^ 2)) ^ 2 =
          3 / 4 * (dx ^ 2 + dy ^ 2) ^ 2 := by
        linear_combination (1 / 4 * (dx ^ 2 + dy ^ 2) ^ 2) * hsq3
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hcross_sq with hcross | hcross
    · left
      have hux : ux = 1 / 2 * dx - Real.sqrt 3 / 2 * dy :=
        mul_left_cancel₀ hd_pos.ne' (by linear_combination dx * hdot - dy * hcross)
      have huy : uy = Real.sqrt 3 / 2 * dx + 1 / 2 * dy :=
        mul_left_cancel₀ hd_pos.ne' (by linear_combination dy * hdot + dx * hcross)
      apply ext_fin_two
      · rw [rotSixtyCCW_apply_zero]
        linarith [hux]
      · rw [rotSixtyCCW_apply_one]
        linarith [huy]
    · right
      have hux : ux = 1 / 2 * dx + Real.sqrt 3 / 2 * dy :=
        mul_left_cancel₀ hd_pos.ne' (by linear_combination dx * hdot - dy * hcross)
      have huy : uy = -Real.sqrt 3 / 2 * dx + 1 / 2 * dy :=
        mul_left_cancel₀ hd_pos.ne' (by linear_combination dy * hdot + dx * hcross)
      apply ext_fin_two
      · rw [rotSixtyCW_apply_zero]
        linarith [hux]
      · rw [rotSixtyCW_apply_one]
        linarith [huy]
  · rintro (rfl | rfl)
    · exact ⟨dist_rotSixtyCCW_left x y, dist_rotSixtyCCW_right x y⟩
    · exact ⟨dist_rotSixtyCW_left x y, dist_rotSixtyCW_right x y⟩

private lemma affineIndependent_pair_rotSixtyCCW {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y) :
    AffineIndependent ℝ ![x, y, rotSixtyCCW x y] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0, Fintype.linearIndependent_iff]
  intro g hg i
  have huniv : (Finset.univ : Finset {k : Fin 3 // k ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by
    ext ⟨k, hk⟩
    fin_cases k
    · exact (hk rfl).elim
    · simp
    · simp
  change ∑ k ∈ (Finset.univ : Finset {k : Fin 3 // k ≠ 0}),
    g k • (![x, y, rotSixtyCCW x y] k -ᵥ ![x, y, rotSixtyCCW x y] 0) = 0 at hg
  rw [huniv, Finset.sum_pair (by decide)] at hg
  change g ⟨1, by decide⟩ • (y -ᵥ x) + g ⟨2, by decide⟩ • (rotSixtyCCW x y -ᵥ x) = 0 at hg
  set dx := y 0 - x 0
  set dy := y 1 - x 1
  set g₁ := g ⟨1, by decide⟩
  set g₂ := g ⟨2, by decide⟩
  have hd_pos : 0 < dx ^ 2 + dy ^ 2 := by
    have hpos : 0 < dist x y ^ 2 := sq_pos_of_pos (dist_pos.mpr hxy)
    rw [dist_sq_fin_two] at hpos
    linarith
  have hc0 : g₁ * dx + g₂ * (1 / 2 * dx - Real.sqrt 3 / 2 * dy) = 0 := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg
    simp only [vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
      smul_eq_mul, rotSixtyCCW_apply_zero] at h
    linarith
  have hc1 : g₁ * dy + g₂ * (Real.sqrt 3 / 2 * dx + 1 / 2 * dy) = 0 := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg
    simp only [vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
      smul_eq_mul, rotSixtyCCW_apply_one] at h
    linarith
  have hcoef : Real.sqrt 3 / 2 * (dx ^ 2 + dy ^ 2) ≠ 0 := by positivity
  have hg₂_mul : Real.sqrt 3 / 2 * (dx ^ 2 + dy ^ 2) * g₂ = 0 := by
    linear_combination dx * hc1 - dy * hc0
  have hg₂ : g₂ = 0 := (mul_eq_zero.mp hg₂_mul).resolve_left hcoef
  have hg₁_mul : (dx ^ 2 + dy ^ 2) * g₁ = 0 := by
    rw [hg₂] at hc0 hc1
    linear_combination dx * hc0 + dy * hc1
  have hg₁ : g₁ = 0 := (mul_eq_zero.mp hg₁_mul).resolve_left hd_pos.ne'
  rcases i with ⟨k, hk⟩
  fin_cases k
  · exact (hk rfl).elim
  · exact hg₁
  · exact hg₂

/-- Any three planar points $(x, y, z)$ in $\mathbb{R}^2$ with $x \ne y$ and
`dist x z = dist y z = dist x y` are affinely independent over $\mathbb{R}$. -/
theorem affineIndependent_of_dist_eq {x y z : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y)
    (hxz : dist x z = dist x y) (hyz : dist y z = dist x y) :
    AffineIndependent ℝ ![x, y, z] := by
  rcases (dist_eq_and_dist_eq_iff_eq_rotSixty hxy).mp ⟨hxz, hyz⟩ with rfl | rfl
  · exact affineIndependent_pair_rotSixtyCCW hxy
  · rw [rotSixtyCW_eq_rotSixtyCCW_swap]
    have hind := affineIndependent_pair_rotSixtyCCW hxy.symm
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    have hcomp : ![y, x, rotSixtyCCW y x] ∘ σ = ![x, y, rotSixtyCCW y x] := by
      ext i
      fin_cases i <;> rfl
    exact hcomp ▸ hind.comp_embedding σ.toEmbedding

/-- Bundled planar `Affine.Triangle` on vertices `![x, y, z]` constructed from any three points in
$\mathbb{R}^2$ with $x \ne y$, `dist x z = dist x y`, and `dist y z = dist x y`. -/
noncomputable def equilateralTriangleOfPoints {x y z : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y)
    (hxz : dist x z = dist x y) (hyz : dist y z = dist x y) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨![x, y, z], affineIndependent_of_dist_eq hxy hxz hyz⟩

/-- Definitional unfolding of `EuclideanGeometry.equilateralTriangleOfPoints`. -/
theorem equilateralTriangleOfPoints_def {x y z : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y)
    (hxz : dist x z = dist x y) (hyz : dist y z = dist x y) :
    equilateralTriangleOfPoints hxy hxz hyz =
      ⟨![x, y, z], affineIndependent_of_dist_eq hxy hxz hyz⟩ :=
  rfl

/-- Vertex map of `equilateralTriangleOfPoints hxy hxz hyz`. -/
@[simp, grind =]
theorem equilateralTriangleOfPoints_points {x y z : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y)
    (hxz : dist x z = dist x y) (hyz : dist y z = dist x y) :
    (equilateralTriangleOfPoints hxy hxz hyz).points = ![x, y, z] :=
  rfl

/-- The triangle `equilateralTriangleOfPoints hxy hxz hyz` is equilateral. -/
theorem equilateral_equilateralTriangleOfPoints {x y z : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y)
    (hxz : dist x z = dist x y) (hyz : dist y z = dist x y) :
    (equilateralTriangleOfPoints hxy hxz hyz).Equilateral := by
  rw [Affine.Triangle.equilateral_iff_dist_01_eq_02_and_dist_01_eq_12]
  exact ⟨hxz.symm, hyz.symm⟩

/-- For any pairwise distinct vertex indices $i, j, k \in \{0, 1, 2\}$, a planar triangle $T$ in
$\mathbb{R}^2$ is equilateral if and only if $T_k$ is obtained by rotating $T_j$ around $T_i$ by
$\pm \pi / 3$. -/
theorem equilateral_iff_points_eq_rotSixty (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    T.Equilateral ↔
      T.points k = rotSixtyCCW (T.points i) (T.points j) ∨
        T.points k = rotSixtyCW (T.points i) (T.points j) := by
  rw [Affine.Triangle.equilateral_iff_dist_eq_and_dist_eq hij hik hjk,
    eq_comm (a := dist (T.points i) (T.points j)),
    eq_comm (a := dist (T.points i) (T.points j)),
    dist_eq_and_dist_eq_iff_eq_rotSixty (T.independent.injective.ne hij)]

/-- A planar triangle $T$ in $\mathbb{R}^2$ is equilateral if and only if its third vertex
`T.points 2` equals `rotSixtyCCW (T.points 0) (T.points 1)` or
`rotSixtyCW (T.points 0) (T.points 1)`. -/
theorem equilateral_iff_points_two_eq_rotSixty
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    T.Equilateral ↔
      T.points 2 = rotSixtyCCW (T.points 0) (T.points 1) ∨
        T.points 2 = rotSixtyCW (T.points 0) (T.points 1) :=
  equilateral_iff_points_eq_rotSixty T (by decide) (by decide) (by decide)

/-! ### Planar stripe regions $R_1$, $R_2$ and vertical-axis reflection -/

/-- The left infinite planar stripe region $R_1(n) \subseteq \mathbb{R}^2$, bounded to the right by
$x \le 0$, below by $y \ge \sqrt{3}\,x - n$, and above by $y \le \sqrt{3}\,x$. -/
def leftStripeRegion (n : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ≤ 0 ∧ Real.sqrt 3 * p 0 - n ≤ p 1 ∧ p 1 ≤ Real.sqrt 3 * p 0}

/-- Definitional unfolding of `EuclideanGeometry.leftStripeRegion`. -/
theorem leftStripeRegion_def (n : ℝ) :
    leftStripeRegion n =
      {p | p 0 ≤ 0 ∧ Real.sqrt 3 * p 0 - n ≤ p 1 ∧ p 1 ≤ Real.sqrt 3 * p 0} :=
  rfl

/-- Membership characterization for `EuclideanGeometry.leftStripeRegion`. -/
@[simp, grind =]
theorem mem_leftStripeRegion {n : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ leftStripeRegion n ↔
      p 0 ≤ 0 ∧ Real.sqrt 3 * p 0 - n ≤ p 1 ∧ p 1 ≤ Real.sqrt 3 * p 0 :=
  Iff.rfl

/-- The right infinite planar stripe region $R_2(m, n) \subseteq \mathbb{R}^2$, bounded to the left
by $x \ge \frac{\sqrt{3}}{2}\,m$, below by $y \ge -\sqrt{3}(x - \frac{\sqrt{3}}{2}\,m) - n$, and
above by $y \le -\sqrt{3}(x - \frac{\sqrt{3}}{2}\,m)$. -/
def rightStripeRegion (m n : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | Real.sqrt 3 / 2 * m ≤ p 0 ∧
    -Real.sqrt 3 * (p 0 - Real.sqrt 3 / 2 * m) - n ≤ p 1 ∧
    p 1 ≤ -Real.sqrt 3 * (p 0 - Real.sqrt 3 / 2 * m)}

/-- Definitional unfolding of `EuclideanGeometry.rightStripeRegion`. -/
theorem rightStripeRegion_def (m n : ℝ) :
    rightStripeRegion m n =
      {p | Real.sqrt 3 / 2 * m ≤ p 0 ∧
        -Real.sqrt 3 * (p 0 - Real.sqrt 3 / 2 * m) - n ≤ p 1 ∧
        p 1 ≤ -Real.sqrt 3 * (p 0 - Real.sqrt 3 / 2 * m)} :=
  rfl

/-- Membership characterization for `EuclideanGeometry.rightStripeRegion`. -/
@[simp, grind =]
theorem mem_rightStripeRegion {m n : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ rightStripeRegion m n ↔
      Real.sqrt 3 / 2 * m ≤ p 0 ∧
        -Real.sqrt 3 * (p 0 - Real.sqrt 3 / 2 * m) - n ≤ p 1 ∧
        p 1 ≤ -Real.sqrt 3 * (p 0 - Real.sqrt 3 / 2 * m) :=
  Iff.rfl

/-- For every $m > 0$ and $n \in \mathbb{R}$, the stripe regions $R_1(n)$ and $R_2(m, n)$ are
disjoint. -/
theorem disjoint_leftStripeRegion_rightStripeRegion {m : ℝ} (hm : 0 < m) (n : ℝ) :
    Disjoint (leftStripeRegion n) (rightStripeRegion m n) := by
  rw [Set.disjoint_left]
  intro p hpL hpR
  have hpos : 0 < Real.sqrt 3 / 2 * m := by positivity
  linarith [hpL.1, hpR.1]

/-- Horizontal reflection across the vertical line $x = \frac{\sqrt{3}}{4}\,m$ in $\mathbb{R}^2$. -/
noncomputable def reflectStripeAxis (m : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.sqrt 3 / 2 * m - p 0, p 1]

/-- Definitional unfolding of `EuclideanGeometry.reflectStripeAxis`. -/
theorem reflectStripeAxis_def (m : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    reflectStripeAxis m p = !₂[Real.sqrt 3 / 2 * m - p 0, p 1] :=
  rfl

/-- First coordinate of `reflectStripeAxis m p`. -/
@[simp, grind =]
theorem reflectStripeAxis_apply_zero (m : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    reflectStripeAxis m p 0 = Real.sqrt 3 / 2 * m - p 0 :=
  rfl

/-- Second coordinate of `reflectStripeAxis m p`. -/
@[simp, grind =]
theorem reflectStripeAxis_apply_one (m : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    reflectStripeAxis m p 1 = p 1 :=
  rfl

/-- Horizontal reflection across $x = \frac{\sqrt{3}}{4}\,m$ is an involution. -/
@[simp]
theorem reflectStripeAxis_involutive (m : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    reflectStripeAxis m (reflectStripeAxis m p) = p := by
  apply ext_fin_two <;> simp

/-- Horizontal reflection across $x = \frac{\sqrt{3}}{4}\,m$ is a Euclidean metric isometry of
$\mathbb{R}^2$. -/
theorem isometry_reflectStripeAxis (m : ℝ) : Isometry (reflectStripeAxis m) := by
  refine Isometry.of_dist_eq fun p q ↦ ?_
  have hsq : dist (reflectStripeAxis m p) (reflectStripeAxis m q) ^ 2 = dist p q ^ 2 := by
    rw [dist_sq_fin_two, dist_sq_fin_two]
    simp only [reflectStripeAxis_apply_zero, reflectStripeAxis_apply_one]
    ring
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq

/-- `reflectStripeAxis m` preserves pairwise Euclidean distances. -/
@[simp]
theorem dist_reflectStripeAxis (m : ℝ) (p q : EuclideanSpace ℝ (Fin 2)) :
    dist (reflectStripeAxis m p) (reflectStripeAxis m q) = dist p q :=
  (isometry_reflectStripeAxis m).dist_eq p q

/-- `reflectStripeAxis m` is injective on $\mathbb{R}^2$. -/
theorem reflectStripeAxis_injective (m : ℝ) : Function.Injective (reflectStripeAxis m) :=
  (isometry_reflectStripeAxis m).injective

/-- Horizontal reflection across $x = \frac{\sqrt{3}}{4}\,m$ maps a point $p$ into $R_2(m, n)$ if
and only if $p \in R_1(n)$. -/
@[grind =]
theorem reflectStripeAxis_mem_rightStripeRegion_iff {m n : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    reflectStripeAxis m p ∈ rightStripeRegion m n ↔ p ∈ leftStripeRegion n := by
  simp only [mem_rightStripeRegion, mem_leftStripeRegion, reflectStripeAxis_apply_zero,
    reflectStripeAxis_apply_one]
  constructor <;> rintro ⟨h0, h1, h2⟩ <;> refine ⟨by linarith, by linarith, by linarith⟩

/-- Horizontal reflection across $x = \frac{\sqrt{3}}{4}\,m$ maps a point $p$ into $R_1(n)$ if and
only if $p \in R_2(m, n)$. -/
@[grind =]
theorem reflectStripeAxis_mem_leftStripeRegion_iff {m n : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    reflectStripeAxis m p ∈ leftStripeRegion n ↔ p ∈ rightStripeRegion m n := by
  rw [← reflectStripeAxis_mem_rightStripeRegion_iff (m := m), reflectStripeAxis_involutive]

/-! ### Stripe-region separation for equilateral triangles and translated corollaries -/

private lemma not_mem_rightStripeRegion_of_rot_le {m n : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hmn : 4 / 3 * n < m) {x y z : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ leftStripeRegion n)
    (hy : y ∈ leftStripeRegion n) (hxy_le : x 1 ≤ y 1)
    (hrot : z = rotSixtyCCW x y ∨ z = rotSixtyCW x y) :
    z ∉ rightStripeRegion m n := by
  rcases hx with ⟨hx0, hx1, _⟩
  rcases hy with ⟨hy0, _, hy2⟩
  rcases hrot with rfl | rfl
  · rintro ⟨hz0, _, _⟩
    have hs_nonneg : 0 ≤ Real.sqrt 3 / 2 * (y 1 - x 1) :=
      mul_nonneg (by positivity) (by linarith)
    have hm_pos : 0 < Real.sqrt 3 / 2 * m := by positivity
    rw [rotSixtyCCW_apply_zero] at hz0
    linarith
  · have hy1_nonpos : y 1 ≤ 0 :=
      hy2.trans (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg 3) hy0)
    rcases eq_or_lt_of_le hx0 with hx0_eq | hx0_lt
    · rintro ⟨hz0, _, _⟩
      have hx1' : -n ≤ x 1 := by
        rw [hx0_eq] at hx1
        linarith
      have hdiff_le : y 1 - x 1 ≤ n := by linarith [hy1_nonpos, hx1']
      have hmul_le : Real.sqrt 3 / 2 * (y 1 - x 1) ≤ Real.sqrt 3 / 2 * n :=
        mul_le_mul_of_nonneg_left hdiff_le (by positivity)
      have hz0_le : rotSixtyCW x y 0 ≤ Real.sqrt 3 / 2 * n := by
        rw [rotSixtyCW_apply_zero, hx0_eq]
        linarith [hy0, hmul_le]
      have hs_pos : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
      have hm_le_n : m ≤ n := (mul_le_mul_iff_right₀ hs_pos).mp (hz0.trans hz0_le)
      linarith [hm_le_n, hmn, hn]
    · rintro ⟨_, hz1, _⟩
      have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by positivity)
      have hsum_eq : Real.sqrt 3 * rotSixtyCW x y 0 + rotSixtyCW x y 1 =
          (Real.sqrt 3 * x 0 - x 1) + 2 * y 1 := by
        rw [rotSixtyCW_apply_zero, rotSixtyCW_apply_one]
        linear_combination (1 / 2 * (y 1 - x 1)) * hsq
      have hlow : 3 / 2 * m - n ≤ Real.sqrt 3 * rotSixtyCW x y 0 + rotSixtyCW x y 1 := by
        have hid : -Real.sqrt 3 * (rotSixtyCW x y 0 - Real.sqrt 3 / 2 * m) - n =
            -Real.sqrt 3 * rotSixtyCW x y 0 + 3 / 2 * m - n := by
          linear_combination (1 / 2 * m) * hsq
        linarith [hz1, hid]
      linarith [hx0_lt, hx1, hy1_nonpos, hsum_eq, hlow, hmn]

/-- If $0 < m$, $0 < n$, and $\frac{4}{3}\,n < m$, and two distinct vertices $x \ne y$ of an
equilateral point triple $(x, y, z)$ in $\mathbb{R}^2$ lie in `leftStripeRegion n`, then the third
vertex $z$ cannot lie in `rightStripeRegion m n`. -/
theorem not_mem_rightStripeRegion_of_equilateral_points {m n : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hmn : 4 / 3 * n < m) {x y z : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y)
    (hxz : dist x z = dist x y) (hyz : dist y z = dist x y)
    (hx : x ∈ leftStripeRegion n) (hy : y ∈ leftStripeRegion n) :
    z ∉ rightStripeRegion m n := by
  rcases le_total (x 1) (y 1) with hle | hle
  · exact not_mem_rightStripeRegion_of_rot_le hm hn hmn hx hy hle
      ((dist_eq_and_dist_eq_iff_eq_rotSixty hxy).mp ⟨hxz, hyz⟩)
  · have hyx : y ≠ x := hxy.symm
    have hyz' : dist y z = dist y x := hyz.trans (dist_comm x y)
    have hxz' : dist x z = dist y x := hxz.trans (dist_comm x y)
    exact not_mem_rightStripeRegion_of_rot_le hm hn hmn hy hx hle
      ((dist_eq_and_dist_eq_iff_eq_rotSixty hyx).mp ⟨hyz', hxz'⟩)

/-- Symmetric counterpart to `not_mem_rightStripeRegion_of_equilateral_points`: if $0 < m$,
$0 < n$, and $\frac{4}{3}\,n < m$, and two distinct vertices $x \ne y$ of an equilateral point
triple $(x, y, z)$ in $\mathbb{R}^2$ lie in `rightStripeRegion m n`, then $z$ cannot lie in
`leftStripeRegion n`. -/
theorem not_mem_leftStripeRegion_of_equilateral_points {m n : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hmn : 4 / 3 * n < m) {x y z : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y)
    (hxz : dist x z = dist x y) (hyz : dist y z = dist x y)
    (hx : x ∈ rightStripeRegion m n) (hy : y ∈ rightStripeRegion m n) :
    z ∉ leftStripeRegion n := by
  intro hz
  have hxy' : reflectStripeAxis m x ≠ reflectStripeAxis m y :=
    (reflectStripeAxis_injective m).ne hxy
  have hxz' : dist (reflectStripeAxis m x) (reflectStripeAxis m z) =
      dist (reflectStripeAxis m x) (reflectStripeAxis m y) := by
    simpa using hxz
  have hyz' : dist (reflectStripeAxis m y) (reflectStripeAxis m z) =
      dist (reflectStripeAxis m x) (reflectStripeAxis m y) := by
    simpa using hyz
  exact not_mem_rightStripeRegion_of_equilateral_points hm hn hmn hxy' hxz' hyz'
    (reflectStripeAxis_mem_leftStripeRegion_iff.mpr hx)
    (reflectStripeAxis_mem_leftStripeRegion_iff.mpr hy)
    (reflectStripeAxis_mem_rightStripeRegion_iff.mpr hz)

/-- If $0 < m$, $0 < n$, and $\frac{4}{3}\,n < m$, and two distinct vertices $T_i, T_j$ ($i \ne j$)
of an equilateral triangle $T$ in $\mathbb{R}^2$ belong to `leftStripeRegion n`, then no vertex
$T_k$ belongs to `rightStripeRegion m n`. -/
theorem not_mem_rightStripeRegion_of_equilateral {m n : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hmn : 4 / 3 * n < m) {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hT : T.Equilateral)
    {i j k : Fin 3} (hi : T.points i ∈ leftStripeRegion n)
    (hj : T.points j ∈ leftStripeRegion n) (hij : i ≠ j) :
    T.points k ∉ rightStripeRegion m n := by
  by_cases hki : k = i
  · subst hki
    exact Set.disjoint_left.mp (disjoint_leftStripeRegion_rightStripeRegion hm n) hi
  by_cases hkj : k = j
  · subst hkj
    exact Set.disjoint_left.mp (disjoint_leftStripeRegion_rightStripeRegion hm n) hj
  exact not_mem_rightStripeRegion_of_equilateral_points hm hn hmn
    (T.independent.injective.ne hij) (hT.dist_eq (Ne.symm hki) hij)
    (hT.dist_eq (Ne.symm hkj) hij) hi hj

/-- Symmetric counterpart to `not_mem_rightStripeRegion_of_equilateral`: if $0 < m$, $0 < n$, and
$\frac{4}{3}\,n < m$, and two distinct vertices $T_i, T_j$ ($i \ne j$) of an equilateral triangle
$T$ in $\mathbb{R}^2$ belong to `rightStripeRegion m n`, then no vertex $T_k$ belongs to
`leftStripeRegion n`. -/
theorem not_mem_leftStripeRegion_of_equilateral {m n : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hmn : 4 / 3 * n < m) {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hT : T.Equilateral)
    {i j k : Fin 3} (hi : T.points i ∈ rightStripeRegion m n)
    (hj : T.points j ∈ rightStripeRegion m n) (hij : i ≠ j) :
    T.points k ∉ leftStripeRegion n := by
  by_cases hki : k = i
  · subst hki
    exact Set.disjoint_right.mp (disjoint_leftStripeRegion_rightStripeRegion hm n) hi
  by_cases hkj : k = j
  · subst hkj
    exact Set.disjoint_right.mp (disjoint_leftStripeRegion_rightStripeRegion hm n) hj
  exact not_mem_leftStripeRegion_of_equilateral_points hm hn hmn
    (T.independent.injective.ne hij) (hT.dist_eq (Ne.symm hki) hij)
    (hT.dist_eq (Ne.symm hkj) hij) hi hj

/-- For positive real numbers $m, n > 0$ satisfying $\frac{4}{3}\,n < m$, no equilateral triangle in
$\mathbb{R}^2$ whose vertices lie in `leftStripeRegion n ∪ rightStripeRegion m n` can have vertices
in both `leftStripeRegion n` and `rightStripeRegion m n`. -/
theorem not_equilateral_spanning_stripeRegions {m n : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hmn : 4 / 3 * n < m) {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hT : T.Equilateral)
    (hsub : Set.range T.points ⊆ leftStripeRegion n ∪ rightStripeRegion m n) :
    ¬ ((∃ i, T.points i ∈ leftStripeRegion n) ∧ (∃ j, T.points j ∈ rightStripeRegion m n)) := by
  rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  have hij : i ≠ j := by
    rintro rfl
    exact Set.disjoint_left.mp (disjoint_leftStripeRegion_rightStripeRegion hm n) hi hj
  obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    fin_cases i <;> fin_cases j
    all_goals try exact (hij rfl).elim
    all_goals first
      | exact ⟨2, by decide, by decide⟩
      | exact ⟨1, by decide, by decide⟩
      | exact ⟨0, by decide, by decide⟩
  rcases hsub ⟨k, rfl⟩ with hk | hk
  · exact not_mem_rightStripeRegion_of_equilateral hm hn hmn hT hi hk (Ne.symm hki) hj
  · exact not_mem_leftStripeRegion_of_equilateral hm hn hmn hT hj hk (Ne.symm hkj) hi

/-- Translation-invariant point version of `not_mem_rightStripeRegion_of_equilateral_points`: for
any shift $t \in \mathbb{R}^2$ and $\frac{4}{3}\,n < m$ ($m, n > 0$), two distinct points of an
equilateral triple in $t +_{\mathrm{v}} R_1(n)$ force the third point outside
$t +_{\mathrm{v}} R_2(m, n)$. -/
theorem not_mem_vadd_rightStripeRegion_of_equilateral_points {m n : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hmn : 4 / 3 * n < m) (t : EuclideanSpace ℝ (Fin 2))
    {x y z : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y)
    (hxz : dist x z = dist x y) (hyz : dist y z = dist x y)
    (hx : x ∈ t +ᵥ leftStripeRegion n) (hy : y ∈ t +ᵥ leftStripeRegion n) :
    z ∉ t +ᵥ rightStripeRegion m n := by
  rcases hx with ⟨x₀, hx₀, rfl⟩
  rcases hy with ⟨y₀, hy₀, rfl⟩
  rintro ⟨z₀, hz₀, rfl⟩
  have hx₀y₀ : x₀ ≠ y₀ := fun h ↦ hxy (congrArg (t +ᵥ ·) h)
  have hxz₀ : dist x₀ z₀ = dist x₀ y₀ := by simpa [dist_vadd_left] using hxz
  have hyz₀ : dist y₀ z₀ = dist x₀ y₀ := by simpa [dist_vadd_left] using hyz
  exact not_mem_rightStripeRegion_of_equilateral_points hm hn hmn hx₀y₀ hxz₀ hyz₀ hx₀ hy₀ hz₀

/-- Translation-invariant point version of `not_mem_leftStripeRegion_of_equilateral_points`: for
any shift $t \in \mathbb{R}^2$ and $\frac{4}{3}\,n < m$ ($m, n > 0$), two distinct points of an
equilateral triple in $t +_{\mathrm{v}} R_2(m, n)$ force the third point outside
$t +_{\mathrm{v}} R_1(n)$. -/
theorem not_mem_vadd_leftStripeRegion_of_equilateral_points {m n : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hmn : 4 / 3 * n < m) (t : EuclideanSpace ℝ (Fin 2))
    {x y z : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y)
    (hxz : dist x z = dist x y) (hyz : dist y z = dist x y)
    (hx : x ∈ t +ᵥ rightStripeRegion m n) (hy : y ∈ t +ᵥ rightStripeRegion m n) :
    z ∉ t +ᵥ leftStripeRegion n := by
  rcases hx with ⟨x₀, hx₀, rfl⟩
  rcases hy with ⟨y₀, hy₀, rfl⟩
  rintro ⟨z₀, hz₀, rfl⟩
  have hx₀y₀ : x₀ ≠ y₀ := fun h ↦ hxy (congrArg (t +ᵥ ·) h)
  have hxz₀ : dist x₀ z₀ = dist x₀ y₀ := by simpa [dist_vadd_left] using hxz
  have hyz₀ : dist y₀ z₀ = dist x₀ y₀ := by simpa [dist_vadd_left] using hyz
  exact not_mem_leftStripeRegion_of_equilateral_points hm hn hmn hx₀y₀ hxz₀ hyz₀ hx₀ hy₀ hz₀

private lemma disjoint_vadd_stripeRegions {m : ℝ} (hm : 0 < m) (n : ℝ)
    (t : EuclideanSpace ℝ (Fin 2)) :
    Disjoint (t +ᵥ leftStripeRegion n) (t +ᵥ rightStripeRegion m n) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, hpL, rfl⟩ ⟨q, hpR, hpq⟩
  obtain rfl : q = p := vadd_left_cancel t hpq
  exact Set.disjoint_left.mp (disjoint_leftStripeRegion_rightStripeRegion hm n) hpL hpR

/-- Translation-invariant triangle version of `not_mem_rightStripeRegion_of_equilateral`: for
$m, n > 0$ with $\frac{4}{3}\,n < m$ and any shift $t \in \mathbb{R}^2$, if two distinct vertices
$T_i, T_j$ ($i \ne j$) of an equilateral triangle $T$ belong to `t +ᵥ leftStripeRegion n`, then no
vertex $T_k$ belongs to `t +ᵥ rightStripeRegion m n`. -/
theorem not_mem_vadd_rightStripeRegion_of_equilateral {m n : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hmn : 4 / 3 * n < m) (t : EuclideanSpace ℝ (Fin 2))
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hT : T.Equilateral)
    {i j k : Fin 3} (hi : T.points i ∈ t +ᵥ leftStripeRegion n)
    (hj : T.points j ∈ t +ᵥ leftStripeRegion n) (hij : i ≠ j) :
    T.points k ∉ t +ᵥ rightStripeRegion m n := by
  by_cases hki : k = i
  · subst hki
    exact Set.disjoint_left.mp (disjoint_vadd_stripeRegions hm n t) hi
  by_cases hkj : k = j
  · subst hkj
    exact Set.disjoint_left.mp (disjoint_vadd_stripeRegions hm n t) hj
  exact not_mem_vadd_rightStripeRegion_of_equilateral_points hm hn hmn t
    (T.independent.injective.ne hij) (hT.dist_eq (Ne.symm hki) hij)
    (hT.dist_eq (Ne.symm hkj) hij) hi hj

/-- Translation-invariant triangle version of `not_mem_leftStripeRegion_of_equilateral`: for
$m, n > 0$ with $\frac{4}{3}\,n < m$ and any shift $t \in \mathbb{R}^2$, if two distinct vertices
$T_i, T_j$ ($i \ne j$) of an equilateral triangle $T$ belong to `t +ᵥ rightStripeRegion m n`, then
no vertex $T_k$ belongs to `t +ᵥ leftStripeRegion n`. -/
theorem not_mem_vadd_leftStripeRegion_of_equilateral {m n : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hmn : 4 / 3 * n < m) (t : EuclideanSpace ℝ (Fin 2))
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hT : T.Equilateral)
    {i j k : Fin 3} (hi : T.points i ∈ t +ᵥ rightStripeRegion m n)
    (hj : T.points j ∈ t +ᵥ rightStripeRegion m n) (hij : i ≠ j) :
    T.points k ∉ t +ᵥ leftStripeRegion n := by
  by_cases hki : k = i
  · subst hki
    exact Set.disjoint_right.mp (disjoint_vadd_stripeRegions hm n t) hi
  by_cases hkj : k = j
  · subst hkj
    exact Set.disjoint_right.mp (disjoint_vadd_stripeRegions hm n t) hj
  exact not_mem_vadd_leftStripeRegion_of_equilateral_points hm hn hmn t
    (T.independent.injective.ne hij) (hT.dist_eq (Ne.symm hki) hij)
    (hT.dist_eq (Ne.symm hkj) hij) hi hj

/-- Translation-invariant corollary of `not_equilateral_spanning_stripeRegions`: for $m, n > 0$
with $\frac{4}{3}\,n < m$ and any translation vector $t \in \mathbb{R}^2$, no equilateral triangle
in $\mathbb{R}^2$ with vertices in
`(t +ᵥ leftStripeRegion n) ∪ (t +ᵥ rightStripeRegion m n)` can meet both translated stripe
regions. -/
theorem not_equilateral_spanning_translated_stripeRegions {m n : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hmn : 4 / 3 * n < m) (t : EuclideanSpace ℝ (Fin 2))
    {T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))} (hT : T.Equilateral)
    (hsub : Set.range T.points ⊆ (t +ᵥ leftStripeRegion n) ∪ (t +ᵥ rightStripeRegion m n)) :
    ¬ ((∃ i, T.points i ∈ t +ᵥ leftStripeRegion n) ∧
      (∃ j, T.points j ∈ t +ᵥ rightStripeRegion m n)) := by
  let e := AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 2)) (-t)
  let T' : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ⟨e ∘ T.points, e.affineIndependent_iff.mpr T.independent⟩
  have hT' : T'.Equilateral := by
    rcases hT with ⟨r, hr⟩
    refine ⟨r, fun i j hij ↦ ?_⟩
    simpa [T', e, dist_vadd_left] using hr i j hij
  have hmem_left :
      ∀ i, T.points i ∈ t +ᵥ leftStripeRegion n ↔ T'.points i ∈ leftStripeRegion n := by
    intro i
    change T.points i ∈ t +ᵥ leftStripeRegion n ↔ -t +ᵥ T.points i ∈ leftStripeRegion n
    rw [Set.mem_vadd_set_iff_neg_vadd_mem]
  have hmem_right :
      ∀ i, T.points i ∈ t +ᵥ rightStripeRegion m n ↔ T'.points i ∈ rightStripeRegion m n := by
    intro i
    change T.points i ∈ t +ᵥ rightStripeRegion m n ↔ -t +ᵥ T.points i ∈ rightStripeRegion m n
    rw [Set.mem_vadd_set_iff_neg_vadd_mem]
  have hsub' : Set.range T'.points ⊆ leftStripeRegion n ∪ rightStripeRegion m n := by
    rintro _ ⟨i, rfl⟩
    rcases hsub ⟨i, rfl⟩ with hi | hi
    · exact Or.inl ((hmem_left i).mp hi)
    · exact Or.inr ((hmem_right i).mp hi)
  rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  exact not_equilateral_spanning_stripeRegions hm hn hmn hT' hsub'
    ⟨⟨i, (hmem_left i).mp hi⟩, ⟨j, (hmem_right j).mp hj⟩⟩

/-! ### Non-vacuity and hypothesis-sharpness witnesses -/

/-- For every $n \ge 0$, the left stripe region `leftStripeRegion n` is nonempty, containing the
origin `(0, 0)`. -/
theorem leftStripeRegion_nonempty {n : ℝ} (hn : 0 ≤ n) : (leftStripeRegion n).Nonempty :=
  ⟨!₂[0, 0], by simp [hn]⟩

/-- For every $m \in \mathbb{R}$ and $n \ge 0$, the right stripe region `rightStripeRegion m n` is
nonempty, containing $(\frac{\sqrt{3}}{2}\,m, 0)$. -/
theorem rightStripeRegion_nonempty (m : ℝ) {n : ℝ} (hn : 0 ≤ n) :
    (rightStripeRegion m n).Nonempty :=
  ⟨!₂[Real.sqrt 3 / 2 * m, 0], by simp [hn]⟩

private lemma origin_ne_zero_neg_of_pos {n : ℝ} (hn : 0 < n) :
    (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[0, -n] := by
  intro h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  rw [pair_apply_one, pair_apply_one] at h1
  linarith

private lemma spanning_apex_eq_rotSixtyCCW (n : ℝ) :
    (!₂[Real.sqrt 3 / 2 * n, -n / 2] : EuclideanSpace ℝ (Fin 2)) =
      rotSixtyCCW !₂[0, 0] !₂[0, -n] := by
  apply ext_fin_two
  · rw [pair_apply_zero, rotSixtyCCW_apply_zero, pair_apply_zero, pair_apply_zero, pair_apply_one,
      pair_apply_one]
    ring
  · rw [pair_apply_one, rotSixtyCCW_apply_one, pair_apply_zero, pair_apply_zero, pair_apply_one,
      pair_apply_one]
    ring

/-- Ordered vertex triple `((0, 0), (0, -n), (\frac{\sqrt{3}}{2} n, -n / 2))` in $\mathbb{R}^2$ of
an equilateral triangle spanning `leftStripeRegion n` and `rightStripeRegion n n` for $n > 0$. -/
noncomputable def spanningStripeVerticesSelf (n : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[0, 0], !₂[0, -n], !₂[Real.sqrt 3 / 2 * n, -n / 2]]

/-- Definitional unfolding of `EuclideanGeometry.spanningStripeVerticesSelf`. -/
theorem spanningStripeVerticesSelf_def (n : ℝ) :
    spanningStripeVerticesSelf n = ![!₂[0, 0], !₂[0, -n], !₂[Real.sqrt 3 / 2 * n, -n / 2]] :=
  rfl

/-- Evaluation of `spanningStripeVerticesSelf n` at vertex index `0`. -/
@[simp, grind =]
theorem spanningStripeVerticesSelf_zero (n : ℝ) :
    spanningStripeVerticesSelf n 0 = !₂[0, 0] :=
  rfl

/-- Evaluation of `spanningStripeVerticesSelf n` at vertex index `1`. -/
@[simp, grind =]
theorem spanningStripeVerticesSelf_one (n : ℝ) :
    spanningStripeVerticesSelf n 1 = !₂[0, -n] :=
  rfl

/-- Evaluation of `spanningStripeVerticesSelf n` at vertex index `2`. -/
@[simp, grind =]
theorem spanningStripeVerticesSelf_two (n : ℝ) :
    spanningStripeVerticesSelf n 2 = !₂[Real.sqrt 3 / 2 * n, -n / 2] :=
  rfl

/-- For every $n > 0$, `spanningStripeVerticesSelf n` is affinely independent over $\mathbb{R}$. -/
theorem affineIndependent_spanningStripeVerticesSelf {n : ℝ} (hn : 0 < n) :
    AffineIndependent ℝ (spanningStripeVerticesSelf n) := by
  have hrot := spanning_apex_eq_rotSixtyCCW n
  exact affineIndependent_of_dist_eq (origin_ne_zero_neg_of_pos hn)
    (hrot ▸ dist_rotSixtyCCW_left !₂[0, 0] !₂[0, -n])
    (hrot ▸ dist_rotSixtyCCW_right !₂[0, 0] !₂[0, -n])

/-- Bundled equilateral `Affine.Triangle` on `(0, 0)`, `(0, -n)`, and
`(\frac{\sqrt{3}}{2} n, -n / 2)` spanning `leftStripeRegion n` and `rightStripeRegion n n` for any
$n > 0$ (where $m = n$ violates $\frac{4}{3}\,n < m$). -/
noncomputable def spanningStripeTriangleSelf {n : ℝ} (hn : 0 < n) :
    Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ⟨spanningStripeVerticesSelf n, affineIndependent_spanningStripeVerticesSelf hn⟩

/-- Definitional unfolding of `EuclideanGeometry.spanningStripeTriangleSelf`. -/
theorem spanningStripeTriangleSelf_def {n : ℝ} (hn : 0 < n) :
    spanningStripeTriangleSelf hn =
      ⟨spanningStripeVerticesSelf n, affineIndependent_spanningStripeVerticesSelf hn⟩ :=
  rfl

/-- The vertex family of `spanningStripeTriangleSelf hn` is `spanningStripeVerticesSelf n`. -/
@[simp, grind =]
theorem spanningStripeTriangleSelf_points {n : ℝ} (hn : 0 < n) :
    (spanningStripeTriangleSelf hn).points = spanningStripeVerticesSelf n :=
  rfl

/-- For every $n > 0$, `spanningStripeTriangleSelf hn` is equilateral. -/
theorem equilateral_spanningStripeTriangleSelf {n : ℝ} (hn : 0 < n) :
    (spanningStripeTriangleSelf hn).Equilateral := by
  have hrot := spanning_apex_eq_rotSixtyCCW n
  rw [Affine.Triangle.equilateral_iff_dist_01_eq_02_and_dist_01_eq_12]
  simp only [spanningStripeTriangleSelf_points, spanningStripeVerticesSelf_zero,
    spanningStripeVerticesSelf_one, spanningStripeVerticesSelf_two, hrot]
  exact ⟨(dist_rotSixtyCCW_left _ _).symm, (dist_rotSixtyCCW_right _ _).symm⟩

/-- Hypothesis sharpness at $m = n > 0$: dropping $\frac{4}{3}\,n < m$ permits the equilateral
triangle `spanningStripeTriangleSelf hn` to have two vertices in `leftStripeRegion n` and its third
vertex in `rightStripeRegion n n`. -/
theorem exists_equilateral_spanning_stripeRegions_self {n : ℝ} (hn : 0 < n) :
    ∃ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      T.Equilateral ∧
      Set.range T.points ⊆ leftStripeRegion n ∪ rightStripeRegion n n ∧
      T.points 0 ∈ leftStripeRegion n ∧
      T.points 1 ∈ leftStripeRegion n ∧
      T.points 2 ∈ rightStripeRegion n n := by
  have hp0 : (spanningStripeTriangleSelf hn).points 0 ∈ leftStripeRegion n := by
    rw [spanningStripeTriangleSelf_points, spanningStripeVerticesSelf_zero, mem_leftStripeRegion,
      pair_apply_zero, pair_apply_one]
    exact ⟨le_rfl, by linarith, by linarith⟩
  have hp1 : (spanningStripeTriangleSelf hn).points 1 ∈ leftStripeRegion n := by
    rw [spanningStripeTriangleSelf_points, spanningStripeVerticesSelf_one, mem_leftStripeRegion,
      pair_apply_zero, pair_apply_one]
    exact ⟨le_rfl, by linarith, by linarith⟩
  have hp2 : (spanningStripeTriangleSelf hn).points 2 ∈ rightStripeRegion n n := by
    rw [spanningStripeTriangleSelf_points, spanningStripeVerticesSelf_two, mem_rightStripeRegion,
      pair_apply_zero, pair_apply_one]
    exact ⟨le_rfl, by linarith, by linarith⟩
  refine ⟨spanningStripeTriangleSelf hn, equilateral_spanningStripeTriangleSelf hn, ?_,
    hp0, hp1, hp2⟩
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact Or.inl hp0
  · exact Or.inl hp1
  · exact Or.inr hp2

/-- Exact threshold sharpness at $m = \frac{4}{3}\,n$ ($n > 0$): relaxing the strict inequality
$\frac{4}{3}\,n < m$ even to equality $m = \frac{4}{3}\,n$ allows an equilateral triangle with two
vertices in `leftStripeRegion n` and its third vertex in `rightStripeRegion (4 / 3 * n) n`. -/
theorem exists_equilateral_spanning_stripeRegions_four_thirds {n : ℝ} (hn : 0 < n) :
    ∃ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      T.Equilateral ∧
      Set.range T.points ⊆ leftStripeRegion n ∪ rightStripeRegion (4 / 3 * n) n ∧
      (∃ i, T.points i ∈ leftStripeRegion n) ∧
      (∃ j, T.points j ∈ rightStripeRegion (4 / 3 * n) n) := by
  let p₀ : EuclideanSpace ℝ (Fin 2) := !₂[-Real.sqrt 3 / 6 * n, -(3 / 2) * n]
  let p₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
  let p₂ : EuclideanSpace ℝ (Fin 2) := rotSixtyCW p₀ p₁
  have hp₀₁ : p₀ ≠ p₁ := fun h ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    rw [show p₀ 1 = -(3 / 2) * n from rfl, show p₁ 1 = 0 from rfl] at h1
    linarith
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by positivity)
  have hid : Real.sqrt 3 * (-Real.sqrt 3 / 6 * n) = -(1 / 2) * n := by
    linear_combination -(1 / 6 * n) * hsq
  have hp₀_mem : p₀ ∈ leftStripeRegion n := by
    rw [mem_leftStripeRegion, show p₀ 0 = -Real.sqrt 3 / 6 * n from rfl,
      show p₀ 1 = -(3 / 2) * n from rfl, hid]
    have hs : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    exact ⟨by nlinarith, by linarith, by linarith⟩
  have hp₁_mem : p₁ ∈ leftStripeRegion n := by
    rw [mem_leftStripeRegion, show p₁ 0 = 0 from rfl, show p₁ 1 = 0 from rfl]
    exact ⟨le_rfl, by linarith, by linarith⟩
  have hp₂_zero : p₂ 0 = Real.sqrt 3 / 2 * (4 / 3 * n) := by
    change rotSixtyCW p₀ p₁ 0 = Real.sqrt 3 / 2 * (4 / 3 * n)
    rw [rotSixtyCW_apply_zero, show p₀ 0 = -Real.sqrt 3 / 6 * n from rfl,
      show p₀ 1 = -(3 / 2) * n from rfl, show p₁ 0 = 0 from rfl, show p₁ 1 = 0 from rfl]
    ring
  have hp₂_one : p₂ 1 = -n := by
    change rotSixtyCW p₀ p₁ 1 = -n
    rw [rotSixtyCW_apply_one, show p₀ 0 = -Real.sqrt 3 / 6 * n from rfl,
      show p₀ 1 = -(3 / 2) * n from rfl, show p₁ 0 = 0 from rfl, show p₁ 1 = 0 from rfl]
    linear_combination -(1 / 12 * n) * hsq
  have hp₂_mem : p₂ ∈ rightStripeRegion (4 / 3 * n) n := by
    rw [mem_rightStripeRegion, hp₂_zero, hp₂_one]
    exact ⟨le_rfl, by linarith, by linarith⟩
  let T := equilateralTriangleOfPoints hp₀₁ (dist_rotSixtyCW_left p₀ p₁)
    (dist_rotSixtyCW_right p₀ p₁)
  refine ⟨T, equilateral_equilateralTriangleOfPoints hp₀₁ _ _, ?_, ⟨0, hp₀_mem⟩, ⟨2, hp₂_mem⟩⟩
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact Or.inl hp₀_mem
  · exact Or.inl hp₁_mem
  · exact Or.inr hp₂_mem

end Papers.arxiv_2405_12321
