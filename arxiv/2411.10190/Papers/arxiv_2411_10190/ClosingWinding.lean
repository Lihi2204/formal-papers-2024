module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Burkart, Alastair N. Fletcher, Daniel
   A. Nicks, "Interpolating quasiregular power mappings", arXiv:2411.10190,
   https://arxiv.org/abs/2411.10190, DOI: https://doi.org/10.1090/tran/9529. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Quasiregular.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Möbius Inversion $\mu$ and Angle-Tripling Map $\nu$ for the Closing Map

This module constructs the two ingredients of the $9$-quasiconformal closing map
$\beta = \mu \circ \nu \circ \mu$ in Section 3 of Burkart, Fletcher, and Nicks
(*Interpolating quasiregular power mappings*, `arXiv:2411.10190`): the self-inverse Möbius
inversion `closingMu` centered at $(1, 0, 0)$ of radius $\sqrt{2}$ and the piecewise-algebraic
angle-tripling map `closingNu` on the half-space $\{w_0 > 0\}$. The conjugated closing map
`closingBeta` is assembled in `Papers.arxiv_2411_10190.ClosingMap`.

## Main declarations

- `Papers.arxiv_2411_10190.closingCenter`, `closedUnitDisc`, `closingSupportX`, `closingMu`,
  `closingMu_apply`, `closingMu_involutive`, `closingMu_zero_coord`, `closingMu_of_norm_eq_one`,
  `closingMu_wedge_iff`, `closingMu_slit_iff`, `isQuasiconformalMapOn_closingMu_ext`,
  `isQuasiconformalMapOn_closingMu_slit`: the self-inverse Möbius inversion $\mu$ and its
  geometric $1$-quasiconformality.
- `Papers.arxiv_2411_10190.closingNu`, `closingNuInv`, `closingNu_of_wedge`,
  `closingNu_boundary`, `closingNu_cylindrical_pos`, `closingNu_cylindrical_neg`,
  `bijOn_closingNu`, `lipschitzOnWith_closingNu`, `locallyLipschitzOn_closingNu`,
  `locallyLipschitzOn_closingNuInv`, `closingNu_fderiv_off_null`,
  `isQuasiconformalMapOn_closingNu`, `isQuasiregularOn_closingNu`: the angle-tripling map $\nu$,
  its inverse, bi-Lipschitz regularity, geometric $9$-quasiconformality, and analytic
  $(9, 3)$-quasiregularity.

## Source correspondence

- `BFN_interp.tex`:
  - `\label{mu_when_|x|=1}`: `closingMu_of_norm_eq_one`.
  - `\label{eq:X}`: `closingSupportX`, `closingMu_wedge_iff`.
  - `\label{lem:3}` (ingredients $\mu$ and $\nu$): `closingMu`, `closingNu`, `bijOn_closingNu`,
    `isQuasiconformalMapOn_closingMu_ext`, `isQuasiconformalMapOn_closingMu_slit`,
    `isQuasiconformalMapOn_closingNu`, `isQuasiregularOn_closingNu`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2411_10190

section Helpers

private lemma norm_sq_fin3 (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]

private lemma dist_sq_fin3 (x y : EuclideanSpace ℝ (Fin 3)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
  rw [dist_eq_norm, norm_sq_fin3]; simp

private lemma fin3_ext {x y : EuclideanSpace ℝ (Fin 3)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i; fin_cases i <;> assumption

private lemma locallyLipschitzOn_of_lipschitzOnWith {K : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {s : Set (EuclideanSpace ℝ (Fin 3))} (hf : LipschitzOnWith K f s) :
    LocallyLipschitzOn s f := fun _ _ ↦ ⟨K, s, self_mem_nhdsWithin, hf⟩

private lemma lipschitzOnWith_union_of_linear_sep
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {S : Set (EuclideanSpace ℝ (Fin 3))} {K : ℝ≥0}
    (φ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) (hS : Convex ℝ S)
    (hA : LipschitzOnWith K f {x ∈ S | φ x ≤ 0})
    (hB : LipschitzOnWith K f {x ∈ S | 0 ≤ φ x}) :
    LipschitzOnWith K f S := by
  rw [lipschitzOnWith_iff_dist_le_mul] at hA hB ⊢
  intro x hx y hy
  have hcross : ∀ a ∈ S, ∀ b ∈ S, φ a ≤ 0 → 0 ≤ φ b → dist (f a) (f b) ≤ K * dist a b := by
    intro a ha b hb hφa hφb
    rcases eq_or_lt_of_le (hφa.trans hφb) with hEq | hlt
    · exact hB a ⟨ha, by linarith⟩ b ⟨hb, hφb⟩
    · have hden : 0 < φ b - φ a := sub_pos.mpr hlt
      let t : ℝ := (-φ a) / (φ b - φ a)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hden).mpr (by linarith))
      let z : EuclideanSpace ℝ (Fin 3) := (1 - t) • a + t • b
      have hzS : z ∈ S := hS ha hb h1t ht0 (by ring)
      have hφz : φ z = 0 := by
        simp only [z, map_add, map_smul, smul_eq_mul, t]; field_simp [hden.ne']; ring
      have haz : dist a z = t * dist a b := by
        rw [dist_eq_norm, dist_eq_norm, show a - z = t • (a - b) by simp only [z]; module,
          norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
      have hzb : dist z b = (1 - t) * dist a b := by
        rw [dist_eq_norm, dist_eq_norm, show z - b = (1 - t) • (a - b) by simp only [z]; module,
          norm_smul, Real.norm_eq_abs, abs_of_nonneg h1t]
      calc dist (f a) (f b) ≤ dist (f a) (f z) + dist (f z) (f b) := dist_triangle _ _ _
        _ ≤ K * dist a z + K * dist z b :=
            add_le_add (hA a ⟨ha, hφa⟩ z ⟨hzS, hφz.le⟩) (hB z ⟨hzS, hφz.ge⟩ b ⟨hb, hφb⟩)
        _ = K * dist a b := by rw [haz, hzb]; ring
  rcases le_total (φ x) 0 with hx0 | hx0 <;> rcases le_total (φ y) 0 with hy0 | hy0
  · exact hA x ⟨hx, hx0⟩ y ⟨hy, hy0⟩
  · exact hcross x hx y hy hx0 hy0
  · rw [dist_comm, dist_comm x y]; exact hcross y hy x hx hy0 hx0
  · exact hB x ⟨hx, hx0⟩ y ⟨hy, hy0⟩

private noncomputable def rot02CS (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  { toLinearEquiv :=
      { toFun := fun v ↦ WithLp.toLp 2 ![a * v 0 - b * v 2, v 1, b * v 0 + a * v 2]
        invFun := fun v ↦ WithLp.toLp 2 ![a * v 0 + b * v 2, v 1, -b * v 0 + a * v 2]
        map_add' := fun u v ↦ by apply fin3_ext <;> simp <;> ring
        map_smul' := fun c v ↦ by apply fin3_ext <;> simp <;> ring
        left_inv := fun v ↦ by
          apply fin3_ext
          · change a * (a * v 0 - b * v 2) + b * (b * v 0 + a * v 2) = v 0
            linear_combination v 0 * hab
          · rfl
          · change -b * (a * v 0 - b * v 2) + a * (b * v 0 + a * v 2) = v 2
            linear_combination v 2 * hab
        right_inv := fun v ↦ by
          apply fin3_ext
          · change a * (a * v 0 + b * v 2) - b * (-b * v 0 + a * v 2) = v 0
            linear_combination v 0 * hab
          · rfl
          · change b * (a * v 0 + b * v 2) + a * (-b * v 0 + a * v 2) = v 2
            linear_combination v 2 * hab }
    norm_map' := fun v ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [norm_sq_fin3, norm_sq_fin3]
      change (a * v 0 - b * v 2) ^ 2 + v 1 ^ 2 + (b * v 0 + a * v 2) ^ 2 =
        v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2
      linear_combination (v 0 ^ 2 + v 2 ^ 2) * hab }

private lemma det_rot02CS (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    ((rot02CS a b hab).toLinearEquiv :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).det = 1 := by
  let bas := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix bas, Matrix.det_fin_three]
  have hmat : ∀ i j : Fin 3, LinearMap.toMatrix bas bas
      ((rot02CS a b hab).toLinearEquiv :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) i j =
      (rot02CS a b hab (EuclideanSpace.single j 1)) i := fun _ _ ↦ by
    rw [LinearMap.toMatrix_apply]
    change (rot02CS a b hab (EuclideanSpace.basisFun (Fin 3) ℝ _)) _ = _
    rw [EuclideanSpace.basisFun_apply]
  have hval : ∀ i j : Fin 3, (rot02CS a b hab (EuclideanSpace.single j 1)) i =
      ![![a, 0, -b], ![0, 1, 0], ![b, 0, a]] i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [rot02CS]
  simp only [hmat, hval, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination hab

private lemma det_spatialStretchEquiv_three :
    ((ContinuousLinearEquiv.spatialStretchEquiv 3 (by norm_num) :
      EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)) :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).det = 3 := by
  let bas := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix bas, Matrix.det_fin_three]
  have hmat : ∀ i j : Fin 3, LinearMap.toMatrix bas bas
      ((ContinuousLinearEquiv.spatialStretchEquiv 3 (by norm_num) :
        EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) i j =
      (ContinuousLinearEquiv.spatialStretchEquiv 3 (by norm_num)
        (EuclideanSpace.basisFun (Fin 3) ℝ j)) i := fun _ _ ↦ by
    rw [LinearMap.toMatrix_apply]; rfl
  simp only [hmat, ContinuousLinearEquiv.spatialStretchEquiv_apply, EuclideanSpace.basisFun_apply]
  norm_num

private lemma opNorm_spatialStretchEquiv_three_le :
    ‖(ContinuousLinearEquiv.spatialStretchEquiv 3 (by norm_num) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))‖ ≤ 3 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, norm_sq_fin3, norm_sq_fin3]
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.spatialStretchEquiv_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]

end Helpers

section ClosingMu

/-- The center $(1, 0, 0) \in \mathbb{R}^3$ of the Möbius involution $\mu$ used to construct the
closing map. -/
def closingCenter : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]

/-- Coordinate evaluation of `closingCenter`. -/
@[simp] lemma closingCenter_apply (i : Fin 3) : closingCenter i = ![1, 0, 0] i := rfl

/-- The center `closingCenter` lies on the unit sphere in $\mathbb{R}^3$. -/
@[simp] theorem norm_closingCenter : ‖closingCenter‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_; rw [norm_sq_fin3]; norm_num

/-- The closed unit disc $\{x \in \mathbb{R}^3 : x_1^2 + x_2^2 \le 1,\; x_3 = 0\}$ in the
horizontal plane. -/
def closedUnitDisc : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 ^ 2 + x 1 ^ 2 ≤ 1 ∧ x 2 = 0}

/-- Membership characterization for `closedUnitDisc`. -/
@[simp, grind =] lemma mem_closedUnitDisc_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ closedUnitDisc ↔ x 0 ^ 2 + x 1 ^ 2 ≤ 1 ∧ x 2 = 0 := Iff.rfl

/-- The support set $X = (B((0, 0, 1), \sqrt{2}) \cup B((0, 0, -1), \sqrt{2})) \setminus B(0, 1)$
outside which the closing map $\beta$ equals the identity on $\{\lVert x \rVert \ge 1\}$. -/
noncomputable def closingSupportX : Set (EuclideanSpace ℝ (Fin 3)) :=
  (ball (WithLp.toLp 2 ![0, 0, 1]) (Real.sqrt 2) ∪
    ball (WithLp.toLp 2 ![0, 0, -1]) (Real.sqrt 2)) \ ball 0 1

/-- The self-inverse orientation-reversing Möbius map $\mu$ on $\mathbb{R}^3$ given by spherical
inversion centered at $(1, 0, 0)$ of radius $\sqrt{2}$. -/
noncomputable def closingMu (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanGeometry.inversion closingCenter (Real.sqrt 2) x

/-- Defining formula for `closingMu` as spherical inversion. -/
lemma closingMu_def (x : EuclideanSpace ℝ (Fin 3)) :
    closingMu x = EuclideanGeometry.inversion closingCenter (Real.sqrt 2) x := rfl

/-- Explicit vector formula $\mu(x) = e_0 + \frac{2}{\lVert x - e_0 \rVert^2}(x - e_0)$ for
`closingMu`. -/
theorem closingMu_apply (x : EuclideanSpace ℝ (Fin 3)) :
    closingMu x = closingCenter + (2 / ‖x - closingCenter‖ ^ 2) • (x - closingCenter) := by
  simp only [closingMu, EuclideanGeometry.inversion, vadd_eq_add, vsub_eq_sub, dist_eq_norm,
    div_pow, Real.sq_sqrt zero_le_two, add_comm]

/-- `closingMu` is an involution on $\mathbb{R}^3$. -/
@[simp] theorem closingMu_involutive (x : EuclideanSpace ℝ (Fin 3)) :
    closingMu (closingMu x) = x :=
  EuclideanGeometry.inversion_inversion closingCenter (Real.sqrt_ne_zero'.mpr two_pos) x

/-- `closingMu` fixes `closingCenter` and maps its complement into itself. -/
@[simp] theorem closingMu_eq_closingCenter_iff {x : EuclideanSpace ℝ (Fin 3)} :
    closingMu x = closingCenter ↔ x = closingCenter :=
  EuclideanGeometry.inversion_eq_center (Real.sqrt_ne_zero'.mpr two_pos)

/-- Distance to `closingCenter` under `closingMu`. -/
theorem dist_closingMu_center (x : EuclideanSpace ℝ (Fin 3)) :
    dist (closingMu x) closingCenter = 2 / dist x closingCenter := by
  rw [closingMu, EuclideanGeometry.dist_inversion_center, Real.sq_sqrt zero_le_two]

/-- First coordinate of $\mu(x)$ away from the center:
$\mu(x)_0 = (\lVert x \rVert^2 - 1) / \lVert x - e_0 \rVert^2$. -/
theorem closingMu_zero_coord {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ closingCenter) :
    (closingMu x) 0 = (‖x‖ ^ 2 - 1) / ‖x - closingCenter‖ ^ 2 := by
  have hden : ‖x - closingCenter‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))
  rw [closingMu_apply]
  have hsq : ‖x - closingCenter‖ ^ 2 = (x 0 - 1) ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [norm_sq_fin3]; simp
  have hnorm : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := norm_sq_fin3 x
  change 1 + (2 / ‖x - closingCenter‖ ^ 2) * (x 0 - 1) = (‖x‖ ^ 2 - 1) / ‖x - closingCenter‖ ^ 2
  rw [eq_div_iff hden, add_mul, one_mul, mul_right_comm, div_mul_cancel₀ _ hden]
  linarith [hsq, hnorm]

/-- Away from `closingCenter`, $\lVert x \rVert > 1$ if and only if $\mu(x)_0 > 0$. -/
theorem closingMu_one_lt_norm_iff {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ closingCenter) :
    1 < ‖x‖ ↔ 0 < (closingMu x) 0 := by
  have hden : 0 < ‖x - closingCenter‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hx)
  rw [closingMu_zero_coord hx, div_pos_iff_of_pos_right hden, sub_pos]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith [norm_nonneg x]⟩

/-- Away from `closingCenter`, $\lVert x \rVert \ge 1$ if and only if $\mu(x)_0 \ge 0$. -/
theorem closingMu_one_le_norm_iff {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ closingCenter) :
    1 ≤ ‖x‖ ↔ 0 ≤ (closingMu x) 0 := by
  have hden : 0 < ‖x - closingCenter‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hx)
  rw [closingMu_zero_coord hx, div_nonneg_iff]
  exact ⟨fun h ↦ Or.inl ⟨by nlinarith, hden.le⟩,
    fun h ↦ by rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> nlinarith [norm_nonneg x]⟩

/-- Explicit formula for $\mu(x)$ on the punctured unit sphere $\partial B(0, 1) \setminus \{e_0\}$:
$\mu(x) = (0, x_1 / (1 - x_0), x_2 / (1 - x_0))$. -/
theorem closingMu_of_norm_eq_one {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ = 1)
    (hne : x ≠ closingCenter) :
    closingMu x = WithLp.toLp 2 ![0, x 1 / (1 - x 0), x 2 / (1 - x 0)] := by
  have hnorm : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by rw [← norm_sq_fin3, hx, one_pow]
  have hden_pos : 0 < ‖x - closingCenter‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
  have hden_eq : ‖x - closingCenter‖ ^ 2 = 2 * (1 - x 0) := by
    rw [norm_sq_fin3]; simp only [PiLp.sub_apply, closingCenter_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, sub_zero]; linarith
  have h1x0 : 1 - x 0 ≠ 0 := by linarith
  apply fin3_ext
  · rw [closingMu_zero_coord hne, hx]; simp
  · rw [closingMu_apply]; change 0 + (2 / ‖x - closingCenter‖ ^ 2) * (x 1 - 0) = x 1 / (1 - x 0)
    rw [hden_eq]; field_simp [h1x0]; ring
  · rw [closingMu_apply]; change 0 + (2 / ‖x - closingCenter‖ ^ 2) * (x 2 - 0) = x 2 / (1 - x 0)
    rw [hden_eq]; field_simp [h1x0]; ring

/-- Difference $(\mu(x))_0 - (\mu(x))_2$ expressed via distance to $(0, 0, 1)$. -/
lemma closingMu_zero_sub_two {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ closingCenter) :
    (closingMu x) 0 - (closingMu x) 2 =
      (dist x (WithLp.toLp 2 ![0, 0, 1]) ^ 2 - 2) / ‖x - closingCenter‖ ^ 2 := by
  have hnorm : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := norm_sq_fin3 x
  have hdist : dist x (WithLp.toLp 2 ![0, 0, 1]) ^ 2 = x 0 ^ 2 + x 1 ^ 2 + (x 2 - 1) ^ 2 := by
    rw [dist_sq_fin3]; simp
  have h2 : (closingMu x) 2 = (2 * x 2) / ‖x - closingCenter‖ ^ 2 := by
    rw [closingMu_apply]; change 0 + (2 / ‖x - closingCenter‖ ^ 2) * (x 2 - 0) = _; ring
  rw [closingMu_zero_coord hx, h2, ← sub_div]; congr 1; linarith [hnorm, hdist]

/-- Sum $(\mu(x))_0 + (\mu(x))_2$ expressed via distance to $(0, 0, -1)$. -/
lemma closingMu_zero_add_two {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ closingCenter) :
    (closingMu x) 0 + (closingMu x) 2 =
      (dist x (WithLp.toLp 2 ![0, 0, -1]) ^ 2 - 2) / ‖x - closingCenter‖ ^ 2 := by
  have hnorm : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := norm_sq_fin3 x
  have hdist : dist x (WithLp.toLp 2 ![0, 0, -1]) ^ 2 = x 0 ^ 2 + x 1 ^ 2 + (x 2 + 1) ^ 2 := by
    rw [dist_sq_fin3]; simp
  have h2 : (closingMu x) 2 = (2 * x 2) / ‖x - closingCenter‖ ^ 2 := by
    rw [closingMu_apply]; change 0 + (2 / ‖x - closingCenter‖ ^ 2) * (x 2 - 0) = _; ring
  rw [closingMu_zero_coord hx, h2, ← add_div]; congr 1; linarith [hnorm, hdist]

/-- Away from `closingCenter`, $\mu(x)$ lies in the closed wedge $\{w_0 \ge |w_2|\}$ if and only
if $x$ lies outside $B((0, 0, 1), \sqrt{2}) \cup B((0, 0, -1), \sqrt{2})$. -/
theorem closingMu_wedge_iff {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ closingCenter) :
    0 ≤ (closingMu x) 0 - |(closingMu x) 2| ↔
      x ∉ ball (WithLp.toLp 2 ![0, 0, 1]) (Real.sqrt 2) ∪
        ball (WithLp.toLp 2 ![0, 0, -1]) (Real.sqrt 2) := by
  have hden : 0 < ‖x - closingCenter‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hx)
  have hsub := closingMu_zero_sub_two hx
  have hadd := closingMu_zero_add_two hx
  have hsq : ∀ p : EuclideanSpace ℝ (Fin 3), Real.sqrt 2 ≤ dist x p ↔ 2 ≤ dist x p ^ 2 := fun p ↦
    ⟨fun h ↦ by nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2],
      fun h ↦ by rw [← Real.sqrt_sq dist_nonneg]; exact Real.sqrt_le_sqrt h⟩
  simp only [mem_union, mem_ball, not_or, not_lt, sub_nonneg, abs_le, hsq]
  constructor
  · rintro ⟨h1, h2⟩
    have hp1 : 0 ≤ (dist x (WithLp.toLp 2 ![0, 0, 1]) ^ 2 - 2) / ‖x - closingCenter‖ ^ 2 := by
      linarith
    have hp2 : 0 ≤ (dist x (WithLp.toLp 2 ![0, 0, -1]) ^ 2 - 2) / ‖x - closingCenter‖ ^ 2 := by
      linarith
    rw [div_nonneg_iff] at hp1 hp2
    exact ⟨by rcases hp1 with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith,
      by rcases hp2 with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith⟩
  · rintro ⟨h1, h2⟩
    have hp1 : 0 ≤ (closingMu x) 0 - (closingMu x) 2 :=
      hsub ▸ div_nonneg (sub_nonneg.mpr h1) hden.le
    have hp2 : 0 ≤ (closingMu x) 0 + (closingMu x) 2 :=
      hadd ▸ div_nonneg (sub_nonneg.mpr h2) hden.le
    constructor <;> linarith

/-- Away from `closingCenter`, $\mu$ exchanges the half-line slit $\{y_0 \le 0,\; y_2 = 0\}$ with
the closed horizontal unit disc $\{x_0^2 + x_1^2 \le 1,\; x_2 = 0\}$. -/
theorem closingMu_slit_iff {y : EuclideanSpace ℝ (Fin 3)} (hy : y ≠ closingCenter) :
    (y 0 ≤ 0 ∧ y 2 = 0) ↔
      ((closingMu y) 0 ^ 2 + (closingMu y) 1 ^ 2 ≤ 1 ∧ (closingMu y) 2 = 0) := by
  have hden : 0 < ‖y - closingCenter‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hy)
  have h2 : (closingMu y) 2 = 2 / ‖y - closingCenter‖ ^ 2 * y 2 := by rw [closingMu_apply]; simp
  have h2_iff : (closingMu y) 2 = 0 ↔ y 2 = 0 := by
    rw [h2, mul_eq_zero, or_iff_right (div_ne_zero two_ne_zero hden.ne')]
  have hmy_ne : closingMu y ≠ closingCenter := closingMu_eq_closingCenter_iff.not.mpr hy
  have hy0 : y 0 = (‖closingMu y‖ ^ 2 - 1) / ‖closingMu y - closingCenter‖ ^ 2 := by
    simpa only [closingMu_involutive] using closingMu_zero_coord hmy_ne
  have hden' : 0 < ‖closingMu y - closingCenter‖ ^ 2 :=
    sq_pos_of_pos (norm_sub_pos_iff.mpr hmy_ne)
  have hy0_iff : y 0 ≤ 0 ↔ ‖closingMu y‖ ^ 2 ≤ 1 := by
    rw [hy0, div_nonpos_iff]
    exact ⟨fun h ↦ by rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith,
      fun h ↦ Or.inr ⟨by linarith, hden'.le⟩⟩
  constructor
  · rintro ⟨h0, hz⟩
    have hmz : (closingMu y) 2 = 0 := h2_iff.mpr hz
    have hnorm : ‖closingMu y‖ ^ 2 ≤ 1 := hy0_iff.mp h0
    rw [norm_sq_fin3, hmz] at hnorm; exact ⟨by linarith, hmz⟩
  · rintro ⟨hsq, hmz⟩
    exact ⟨hy0_iff.mpr (by rw [norm_sq_fin3, hmz]; linarith), h2_iff.mp hmz⟩

/-- `closingMu` is $1$-quasiconformal from the exterior of the unit ball
$\{x \in \mathbb{R}^3 : \lVert x \rVert > 1\}$ onto the punctured half-space
$\{y \in \mathbb{R}^3 : y_0 > 0\} \setminus \{e_0\}$. -/
theorem isQuasiconformalMapOn_closingMu_ext :
    IsQuasiconformalMapOn 1 closingMu
      {x : EuclideanSpace ℝ (Fin 3) | 1 < ‖x‖}
      ({y : EuclideanSpace ℝ (Fin 3) | 0 < y 0} \ {closingCenter}) := by
  have hinv : IsQuasiconformalMapOn 1 closingMu {closingCenter}ᶜ {closingCenter}ᶜ :=
    isQuasiconformalMapOn_inversion (by norm_num : 0 < 3) closingCenter
      (Real.sqrt_ne_zero'.mpr two_pos)
  have hU_open : IsOpen {x : EuclideanSpace ℝ (Fin 3) | 1 < ‖x‖} :=
    isOpen_lt continuous_const continuous_norm
  have hsub : {x : EuclideanSpace ℝ (Fin 3) | 1 < ‖x‖} ⊆ {closingCenter}ᶜ := by
    intro x hx hEq; have h1 : 1 < ‖x‖ := hx
    rw [mem_singleton_iff.mp hEq, norm_closingCenter] at h1; exact lt_irrefl 1 h1
  have himg : closingMu '' {x : EuclideanSpace ℝ (Fin 3) | 1 < ‖x‖} =
      {y : EuclideanSpace ℝ (Fin 3) | 0 < y 0} \ {closingCenter} := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; have hne : x ≠ closingCenter := hsub hx
      exact ⟨(closingMu_one_lt_norm_iff hne).mp hx, closingMu_eq_closingCenter_iff.not.mpr hne⟩
    · rintro ⟨hy0, hyne⟩
      have hy0' : 0 < y 0 := hy0
      have hne : closingMu y ≠ closingCenter := closingMu_eq_closingCenter_iff.not.mpr hyne
      refine ⟨closingMu y, ?_, closingMu_involutive y⟩
      exact (closingMu_one_lt_norm_iff hne).mpr (by simpa only [closingMu_involutive] using hy0')
  exact himg ▸ hinv.restrict_open hsub hU_open

/-- `closingMu` is $1$-quasiconformal from the punctured slit space
$(\mathbb{R}^3 \setminus \{y_0 \le 0,\; y_2 = 0\}) \setminus \{e_0\}$ onto
$\mathbb{R}^3 \setminus \mathrm{closedUnitDisc}$. -/
theorem isQuasiconformalMapOn_closingMu_slit :
    IsQuasiconformalMapOn 1 closingMu
      ((univ \ {y : EuclideanSpace ℝ (Fin 3) | y 0 ≤ 0 ∧ y 2 = 0}) \ {closingCenter})
      (univ \ closedUnitDisc) := by
  have hinv : IsQuasiconformalMapOn 1 closingMu {closingCenter}ᶜ {closingCenter}ᶜ :=
    isQuasiconformalMapOn_inversion (by norm_num : 0 < 3) closingCenter
      (Real.sqrt_ne_zero'.mpr two_pos)
  have hslit_closed : IsClosed {y : EuclideanSpace ℝ (Fin 3) | y 0 ≤ 0 ∧ y 2 = 0} :=
    (isClosed_le (EuclideanSpace.proj 0).continuous continuous_const).inter
      (isClosed_eq (EuclideanSpace.proj 2).continuous continuous_const)
  have hU_open :
      IsOpen ((univ \ {y : EuclideanSpace ℝ (Fin 3) | y 0 ≤ 0 ∧ y 2 = 0}) \ {closingCenter}) :=
    (isOpen_univ.sdiff hslit_closed).sdiff isClosed_singleton
  have himg : closingMu ''
      ((univ \ {y : EuclideanSpace ℝ (Fin 3) | y 0 ≤ 0 ∧ y 2 = 0}) \ {closingCenter}) =
      univ \ closedUnitDisc := by
    ext x; constructor
    · rintro ⟨y, ⟨⟨_, hyslit⟩, hyne⟩, rfl⟩
      exact ⟨trivial, (closingMu_slit_iff hyne).not.mp hyslit⟩
    · rintro ⟨_, hxdisc⟩
      have hxdisc' : ¬ (x 0 ^ 2 + x 1 ^ 2 ≤ 1 ∧ x 2 = 0) := hxdisc
      have hxne : x ≠ closingCenter := fun hEq ↦ hxdisc' (by simp [hEq])
      have hmx_ne : closingMu x ≠ closingCenter := closingMu_eq_closingCenter_iff.not.mpr hxne
      refine ⟨closingMu x, ⟨⟨trivial, ?_⟩, hmx_ne⟩, closingMu_involutive x⟩
      exact (closingMu_slit_iff hmx_ne).not.mpr
        (by simpa only [closingMu_involutive] using hxdisc')
  exact himg ▸ hinv.restrict_open (fun _ hy ↦ hy.2) hU_open

end ClosingMu

section ClosingNu

/-- The piecewise-algebraic angle-tripling map $\nu$ on $\{w \in \mathbb{R}^3 : w_0 \ge 0\}$:
it is the identity in the wedge $\{|w_2| \le w_0\}$ and triples the polar angle from the rays
$w_0 = \pm w_2$ in the remaining wedges $\{0 \le w_0 < |w_2|\}$. -/
noncomputable def closingNu (w : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  if |w 2| ≤ w 0 then w
  else WithLp.toLp 2 ![
    |w 2| * (3 * w 0 ^ 2 - w 2 ^ 2) / (w 0 ^ 2 + w 2 ^ 2),
    w 1,
    (if 0 ≤ w 2 then (1 : ℝ) else -1) * w 0 * (3 * w 2 ^ 2 - w 0 ^ 2) / (w 0 ^ 2 + w 2 ^ 2)]

/-- `closingNu` is the identity on the closed wedge $\{|w_2| \le w_0\}$. -/
theorem closingNu_of_wedge {w : EuclideanSpace ℝ (Fin 3)} (hw : |w 2| ≤ w 0) :
    closingNu w = w := ite_eq_left hw

/-- `closingNu` fixes `closingCenter`. -/
@[simp] theorem closingNu_closingCenter : closingNu closingCenter = closingCenter :=
  closingNu_of_wedge (by norm_num)

/-- `closingNu` leaves the middle coordinate unchanged. -/
@[simp] theorem closingNu_apply_one (w : EuclideanSpace ℝ (Fin 3)) :
    (closingNu w) 1 = w 1 := by unfold closingNu; split_ifs <;> simp

/-- `closingNu` preserves $w_0^2 + w_2^2$ on all of $\mathbb{R}^3$. -/
theorem closingNu_sq_add_sq (w : EuclideanSpace ℝ (Fin 3)) :
    (closingNu w) 0 ^ 2 + (closingNu w) 2 ^ 2 = w 0 ^ 2 + w 2 ^ 2 := by
  by_cases h : |w 2| ≤ w 0
  · rw [closingNu_of_wedge h]
  · have hpos : 0 < w 0 ^ 2 + w 2 ^ 2 := by
      rcases eq_or_ne (w 2) 0 with h0 | h0
      · have h0' : w 0 < 0 := by rw [h0, abs_zero] at h; exact not_le.mp h
        nlinarith
      · positivity
    rw [show closingNu w = _ from ite_eq_right h]
    change (|w 2| * (3 * w 0 ^ 2 - w 2 ^ 2) / (w 0 ^ 2 + w 2 ^ 2)) ^ 2 +
      ((if 0 ≤ w 2 then (1 : ℝ) else -1) * w 0 * (3 * w 2 ^ 2 - w 0 ^ 2) /
        (w 0 ^ 2 + w 2 ^ 2)) ^ 2 = w 0 ^ 2 + w 2 ^ 2
    by_cases h2 : 0 ≤ w 2
    · rw [ite_eq_left h2, abs_of_nonneg h2]; field_simp [hpos.ne']; ring
    · rw [ite_eq_right h2, abs_of_neg (not_le.mp h2)]; field_simp [hpos.ne']; ring

/-- `closingNu` preserves the Euclidean norm on all of $\mathbb{R}^3$. -/
@[simp] theorem norm_closingNu (w : EuclideanSpace ℝ (Fin 3)) : ‖closingNu w‖ = ‖w‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_fin3, norm_sq_fin3, closingNu_apply_one]; linarith [closingNu_sq_add_sq w]

/-- On the boundary plane $\{w_0 = 0\}$, $\nu(0, w_1, w_2) = (-|w_2|, w_1, 0)$. -/
theorem closingNu_boundary {w : EuclideanSpace ℝ (Fin 3)} (hw : w 0 = 0) :
    closingNu w = WithLp.toLp 2 ![-|w 2|, w 1, 0] := by
  by_cases hz : w 2 = 0
  · rw [closingNu_of_wedge (by simp [hw, hz])]; apply fin3_ext <;> simp [hw, hz]
  · have hlt : ¬ |w 2| ≤ w 0 := by rw [hw, not_le]; exact abs_pos.mpr hz
    rw [show closingNu w = _ from ite_eq_right hlt]
    apply fin3_ext
    · change |w 2| * (3 * w 0 ^ 2 - w 2 ^ 2) / (w 0 ^ 2 + w 2 ^ 2) = -|w 2|
      rw [hw]; field_simp [pow_ne_zero 2 hz]; ring
    · rfl
    · change (if 0 ≤ w 2 then (1 : ℝ) else -1) * w 0 * (3 * w 2 ^ 2 - w 0 ^ 2) /
        (w 0 ^ 2 + w 2 ^ 2) = 0
      simp [hw]

/-- Cylindrical-coordinate verification of `closingNu` in the upper wedge
$\pi/4 < \phi < \pi/2$: $\nu(\rho\cos\phi, y_1, \rho\sin\phi) =
(\rho\cos(3\phi - \pi/2), y_1, \rho\sin(3\phi - \pi/2))$. -/
theorem closingNu_cylindrical_pos {ρ φ y₁ : ℝ} (hρ : 0 < ρ)
    (hφ1 : Real.pi / 4 < φ) (hφ2 : φ < Real.pi / 2) :
    closingNu (WithLp.toLp 2 ![ρ * Real.cos φ, y₁, ρ * Real.sin φ]) =
      WithLp.toLp 2 ![ρ * Real.cos (3 * φ - Real.pi / 2), y₁,
        ρ * Real.sin (3 * φ - Real.pi / 2)] := by
  let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![ρ * Real.cos φ, y₁, ρ * Real.sin φ]
  have hsin_pos : 0 < Real.sin φ :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hlt_trig : Real.cos φ < Real.sin φ := by
    have hdiff : Real.sin (φ - Real.pi / 4) > 0 :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    rw [Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four] at hdiff
    have hsq2 : 0 < Real.sqrt 2 / 2 := by positivity
    nlinarith
  have hw2_pos : 0 < ρ * Real.sin φ := mul_pos hρ hsin_pos
  have hnot : ¬ |w 2| ≤ w 0 := by
    change ¬ |ρ * Real.sin φ| ≤ ρ * Real.cos φ
    rw [abs_of_pos hw2_pos, not_le]; exact mul_lt_mul_of_pos_left hlt_trig hρ
  have hcs : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have hsum : w 0 ^ 2 + w 2 ^ 2 = ρ ^ 2 := by
    change (ρ * Real.cos φ) ^ 2 + (ρ * Real.sin φ) ^ 2 = ρ ^ 2; linear_combination ρ ^ 2 * hcs
  change closingNu w = _; rw [show closingNu w = _ from ite_eq_right hnot]
  apply fin3_ext
  · change |w 2| * (3 * w 0 ^ 2 - w 2 ^ 2) / (w 0 ^ 2 + w 2 ^ 2) =
      ρ * Real.cos (3 * φ - Real.pi / 2)
    rw [hsum, Real.cos_sub_pi_div_two, Real.sin_three_mul]
    change |ρ * Real.sin φ| * (3 * (ρ * Real.cos φ) ^ 2 - (ρ * Real.sin φ) ^ 2) / ρ ^ 2 = _
    rw [abs_of_pos hw2_pos, div_eq_iff (pow_ne_zero 2 hρ.ne')]
    linear_combination 3 * ρ ^ 3 * Real.sin φ * hcs
  · rfl
  · change (if 0 ≤ w 2 then (1 : ℝ) else -1) * w 0 * (3 * w 2 ^ 2 - w 0 ^ 2) /
        (w 0 ^ 2 + w 2 ^ 2) = ρ * Real.sin (3 * φ - Real.pi / 2)
    rw [hsum, Real.sin_sub_pi_div_two, Real.cos_three_mul]
    change (if 0 ≤ ρ * Real.sin φ then (1 : ℝ) else -1) * (ρ * Real.cos φ) *
      (3 * (ρ * Real.sin φ) ^ 2 - (ρ * Real.cos φ) ^ 2) / ρ ^ 2 = _
    rw [ite_eq_left hw2_pos.le, one_mul, div_eq_iff (pow_ne_zero 2 hρ.ne')]
    linear_combination 3 * ρ ^ 3 * Real.cos φ * hcs

/-- Cylindrical-coordinate verification of `closingNu` in the lower wedge
$-\pi/2 < \phi < -\pi/4$: $\nu(\rho\cos\phi, y_1, \rho\sin\phi) =
(\rho\cos(3\phi + \pi/2), y_1, \rho\sin(3\phi + \pi/2))$. -/
theorem closingNu_cylindrical_neg {ρ φ y₁ : ℝ} (hρ : 0 < ρ)
    (hφ1 : -(Real.pi / 2) < φ) (hφ2 : φ < -(Real.pi / 4)) :
    closingNu (WithLp.toLp 2 ![ρ * Real.cos φ, y₁, ρ * Real.sin φ]) =
      WithLp.toLp 2 ![ρ * Real.cos (3 * φ + Real.pi / 2), y₁,
        ρ * Real.sin (3 * φ + Real.pi / 2)] := by
  let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![ρ * Real.cos φ, y₁, ρ * Real.sin φ]
  have hsin_neg : Real.sin φ < 0 := by
    have := Real.sin_pos_of_pos_of_lt_pi (x := -φ) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
    rw [Real.sin_neg] at this; linarith
  have hlt_trig : Real.cos φ < -Real.sin φ := by
    have hdiff : Real.sin (-φ - Real.pi / 4) > 0 :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    rw [Real.sin_sub, Real.sin_neg, Real.cos_neg, Real.sin_pi_div_four,
      Real.cos_pi_div_four] at hdiff
    have hsq2 : 0 < Real.sqrt 2 / 2 := by positivity
    nlinarith
  have hw2_neg : ρ * Real.sin φ < 0 := mul_neg_of_pos_of_neg hρ hsin_neg
  have hnot : ¬ |w 2| ≤ w 0 := by
    change ¬ |ρ * Real.sin φ| ≤ ρ * Real.cos φ; rw [abs_of_neg hw2_neg, not_le]; nlinarith
  have hcs : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have hsum : w 0 ^ 2 + w 2 ^ 2 = ρ ^ 2 := by
    change (ρ * Real.cos φ) ^ 2 + (ρ * Real.sin φ) ^ 2 = ρ ^ 2; linear_combination ρ ^ 2 * hcs
  change closingNu w = _; rw [show closingNu w = _ from ite_eq_right hnot]
  apply fin3_ext
  · change |w 2| * (3 * w 0 ^ 2 - w 2 ^ 2) / (w 0 ^ 2 + w 2 ^ 2) =
      ρ * Real.cos (3 * φ + Real.pi / 2)
    rw [hsum, Real.cos_add_pi_div_two, Real.sin_three_mul]
    change |ρ * Real.sin φ| * (3 * (ρ * Real.cos φ) ^ 2 - (ρ * Real.sin φ) ^ 2) / ρ ^ 2 = _
    rw [abs_of_neg hw2_neg, div_eq_iff (pow_ne_zero 2 hρ.ne')]
    linear_combination -3 * ρ ^ 3 * Real.sin φ * hcs
  · rfl
  · change (if 0 ≤ w 2 then (1 : ℝ) else -1) * w 0 * (3 * w 2 ^ 2 - w 0 ^ 2) /
        (w 0 ^ 2 + w 2 ^ 2) = ρ * Real.sin (3 * φ + Real.pi / 2)
    rw [hsum, Real.sin_add_pi_div_two, Real.cos_three_mul]
    change (if 0 ≤ ρ * Real.sin φ then (1 : ℝ) else -1) * (ρ * Real.cos φ) *
      (3 * (ρ * Real.sin φ) ^ 2 - (ρ * Real.cos φ) ^ 2) / ρ ^ 2 = _
    rw [ite_eq_right (not_le.mpr hw2_neg), div_eq_iff (pow_ne_zero 2 hρ.ne')]
    linear_combination -3 * ρ ^ 3 * Real.cos φ * hcs

/-- The explicit inverse of `closingNu` on the slit space
$\mathbb{R}^3 \setminus \{y_0 \le 0,\; y_2 = 0\}$, reversing the angle tripling via
`Complex.arg`. -/
noncomputable def closingNuInv (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  if |y 2| ≤ y 0 then y
  else WithLp.toLp 2 ![
    Real.sqrt (y 0 ^ 2 + y 2 ^ 2) *
      Real.cos ((Complex.arg ⟨y 0, y 2⟩ + (if 0 ≤ y 2 then 1 else -1) * (Real.pi / 2)) / 3),
    y 1,
    Real.sqrt (y 0 ^ 2 + y 2 ^ 2) *
      Real.sin ((Complex.arg ⟨y 0, y 2⟩ + (if 0 ≤ y 2 then 1 else -1) * (Real.pi / 2)) / 3)]

private lemma complex_norm_mk (a b : ℝ) : ‖(⟨a, b⟩ : ℂ)‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]; simp [sq]

private lemma arg_mk_polar {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    Complex.arg (⟨ρ * Real.cos θ, ρ * Real.sin θ⟩ : ℂ) = θ := by
  have hmk : (⟨ρ * Real.cos θ, ρ * Real.sin θ⟩ : ℂ) =
      (ρ : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I) := by
    apply Complex.ext <;> simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hmk]; exact Complex.arg_mul_cos_add_sin_mul_I hρ hθ

private lemma arg_bounds_pos {a b : ℝ} (hb : 0 < b) (hab : a < b) :
    Real.pi / 4 < Complex.arg ⟨a, b⟩ ∧ Complex.arg ⟨a, b⟩ < Real.pi := by
  let z : ℂ := ⟨a, b⟩
  have hz : z ≠ 0 := fun h ↦ hb.ne' (congrArg Complex.im h)
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have harg_nonneg : 0 ≤ Complex.arg z := Complex.arg_nonneg_iff.mpr hb.le
  have harg_lt_pi : Complex.arg z < Real.pi :=
    Complex.arg_lt_pi_iff.mpr (Or.inr (show z.im ≠ 0 from hb.ne'))
  have hdiff : 0 < Real.sin (Complex.arg z - Real.pi / 4) := by
    rw [Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four, Complex.sin_arg z,
      Complex.cos_arg hz]
    have hlt : a / ‖z‖ < b / ‖z‖ := div_lt_div_of_pos_right hab hnorm
    have hsq2 : 0 < Real.sqrt 2 / 2 := by positivity
    nlinarith
  have hgt : Real.pi / 4 < Complex.arg z := by
    by_contra hle; push Not at hle
    have := Real.sin_nonneg_of_nonneg_of_le_pi (x := Real.pi / 4 - Complex.arg z)
      (by linarith) (by linarith [Real.pi_pos])
    rw [show Real.pi / 4 - Complex.arg z = -(Complex.arg z - Real.pi / 4) by ring,
      Real.sin_neg] at this
    linarith
  exact ⟨hgt, harg_lt_pi⟩

private lemma arg_bounds_neg {a b : ℝ} (hb : b < 0) (hab : a < -b) :
    -Real.pi < Complex.arg ⟨a, b⟩ ∧ Complex.arg ⟨a, b⟩ < -(Real.pi / 4) := by
  let z : ℂ := ⟨a, b⟩
  have hz : z ≠ 0 := fun h ↦ hb.ne (congrArg Complex.im h)
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have harg_neg : Complex.arg z < 0 := Complex.arg_neg_iff.mpr hb
  have hdiff : Real.sin (Complex.arg z + Real.pi / 4) < 0 := by
    rw [Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four, Complex.sin_arg z,
      Complex.cos_arg hz, ← add_mul, ← add_div]
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith) hnorm) (by positivity)
  have hlt : Complex.arg z < -(Real.pi / 4) := by
    by_contra hge; push Not at hge
    have := Real.sin_nonneg_of_nonneg_of_le_pi (x := Complex.arg z + Real.pi / 4)
      (by linarith) (by linarith [Real.pi_pos])
    linarith
  exact ⟨Complex.neg_pi_lt_arg z, hlt⟩

/-- `closingNu` maps the outer half-space wedges $\{0 \le w_0 < |w_2|\}$ into the complement
$\{y_0 < |y_2|\}$ of the central wedge. -/
lemma closingNu_out_wedge {w : EuclideanSpace ℝ (Fin 3)}
    (hw0 : 0 ≤ w 0) (hlt : w 0 < |w 2|) :
    (closingNu w) 0 < |(closingNu w) 2| := by
  have hpos : 0 < w 0 ^ 2 + w 2 ^ 2 := by
    have : 0 < |w 2| := hw0.trans_lt hlt; nlinarith [sq_abs (w 2), sq_nonneg (w 0)]
  have h3 : 0 ≤ w 0 * (3 * w 2 ^ 2 - w 0 ^ 2) := by
    have : w 0 ^ 2 ≤ w 2 ^ 2 := by rw [← sq_abs (w 2)]; exact pow_le_pow_left₀ hw0 hlt.le 2
    nlinarith
  rw [show closingNu w = _ from ite_eq_right (not_le.mpr hlt)]
  change |w 2| * (3 * w 0 ^ 2 - w 2 ^ 2) / (w 0 ^ 2 + w 2 ^ 2) <
    |(if 0 ≤ w 2 then (1 : ℝ) else -1) * w 0 * (3 * w 2 ^ 2 - w 0 ^ 2) / (w 0 ^ 2 + w 2 ^ 2)|
  have habs2 : |(if 0 ≤ w 2 then (1 : ℝ) else -1) * w 0 * (3 * w 2 ^ 2 - w 0 ^ 2) /
      (w 0 ^ 2 + w 2 ^ 2)| = w 0 * (3 * w 2 ^ 2 - w 0 ^ 2) / (w 0 ^ 2 + w 2 ^ 2) := by
    rw [abs_div, abs_of_pos hpos, mul_assoc, abs_mul]
    have hs : |(if 0 ≤ w 2 then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
    rw [hs, one_mul, abs_of_nonneg h3]
  rw [habs2, div_lt_div_iff_of_pos_right hpos, ← sq_abs (w 2)]
  have h1 : 0 < (|w 2| - w 0) * ((|w 2| - w 0) ^ 2 + 6 * w 0 * |w 2|) :=
    mul_pos (sub_pos.mpr hlt)
      (by nlinarith [sq_nonneg (|w 2| - w 0), mul_nonneg hw0 (abs_nonneg (w 2))])
  have hid : w 0 * (3 * |w 2| ^ 2 - w 0 ^ 2) - |w 2| * (3 * w 0 ^ 2 - |w 2| ^ 2) =
      (|w 2| - w 0) * ((|w 2| - w 0) ^ 2 + 6 * w 0 * |w 2|) := by ring
  linarith

private lemma closingNu_sign_two {w : EuclideanSpace ℝ (Fin 3)}
    (hw0 : 0 < w 0) (hlt : w 0 < |w 2|) :
    (0 < w 2 → 0 < (closingNu w) 2) ∧ (w 2 < 0 → (closingNu w) 2 < 0) := by
  have hpos : 0 < w 0 ^ 2 + w 2 ^ 2 := by positivity
  have h3 : 0 < 3 * w 2 ^ 2 - w 0 ^ 2 := by
    have : w 0 ^ 2 < w 2 ^ 2 := by
      rw [← sq_abs (w 2)]; exact pow_lt_pow_left₀ hlt hw0.le two_ne_zero
    nlinarith
  have hnu : (closingNu w) 2 = (if 0 ≤ w 2 then (1 : ℝ) else -1) * w 0 *
      (3 * w 2 ^ 2 - w 0 ^ 2) / (w 0 ^ 2 + w 2 ^ 2) := by
    rw [show closingNu w = _ from ite_eq_right (not_le.mpr hlt)]; rfl
  rw [hnu]
  exact ⟨fun h2 ↦ by rw [ite_eq_left h2.le, one_mul]; exact div_pos (mul_pos hw0 h3) hpos,
    fun h2 ↦ by
      rw [ite_eq_right (not_le.mpr h2)]
      have : 0 < w 0 * (3 * w 2 ^ 2 - w 0 ^ 2) / (w 0 ^ 2 + w 2 ^ 2) :=
        div_pos (mul_pos hw0 h3) hpos
      linarith [show (-1 : ℝ) * w 0 * (3 * w 2 ^ 2 - w 0 ^ 2) / (w 0 ^ 2 + w 2 ^ 2) =
        -(w 0 * (3 * w 2 ^ 2 - w 0 ^ 2) / (w 0 ^ 2 + w 2 ^ 2)) by ring]⟩

/-- `closingNuInv` is a left inverse of `closingNu` on $\{w_0 > 0\}$. -/
theorem closingNuInv_closingNu {w : EuclideanSpace ℝ (Fin 3)} (hw : 0 < w 0) :
    closingNuInv (closingNu w) = w := by
  by_cases hwedge : |w 2| ≤ w 0
  · rw [closingNu_of_wedge hwedge]; exact ite_eq_left hwedge
  · have hlt : w 0 < |w 2| := not_le.mp hwedge
    let z : ℂ := ⟨w 0, w 2⟩; let ρ : ℝ := Real.sqrt (w 0 ^ 2 + w 2 ^ 2); let φ : ℝ := Complex.arg z
    have hz : z ≠ 0 := fun h ↦ hw.ne' (congrArg Complex.re h)
    have hρ : 0 < ρ := Real.sqrt_pos.mpr (by positivity)
    have hnorm : ‖z‖ = ρ := complex_norm_mk (w 0) (w 2)
    have hw_polar : w = WithLp.toLp 2 ![ρ * Real.cos φ, w 1, ρ * Real.sin φ] := by
      apply fin3_ext
      · change w 0 = ρ * Real.cos (Complex.arg z)
        rw [Complex.cos_arg hz, hnorm]; exact (mul_div_cancel₀ _ hρ.ne').symm
      · rfl
      · change w 2 = ρ * Real.sin (Complex.arg z)
        rw [Complex.sin_arg z, hnorm]; exact (mul_div_cancel₀ _ hρ.ne').symm
    have hout : ¬ |(closingNu w) 2| ≤ (closingNu w) 0 := not_le.mpr (closingNu_out_wedge hw.le hlt)
    have hsq : (closingNu w) 0 ^ 2 + (closingNu w) 2 ^ 2 = w 0 ^ 2 + w 2 ^ 2 :=
      closingNu_sq_add_sq w
    have hw2_ne : w 2 ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hlt; linarith
    rcases lt_or_gt_of_ne hw2_ne with h2 | h2
    · have hφ2 : φ < -(Real.pi / 4) := (arg_bounds_neg h2 (by rwa [abs_of_neg h2] at hlt)).2
      have hφ1 : -(Real.pi / 2) < φ := Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hw)
      have hnu : closingNu w = WithLp.toLp 2 ![ρ * Real.cos (3 * φ + Real.pi / 2), w 1,
          ρ * Real.sin (3 * φ + Real.pi / 2)] := by
        conv_lhs => rw [hw_polar]; exact closingNu_cylindrical_neg hρ hφ1 hφ2
      have harg_eq : Complex.arg ⟨(closingNu w) 0, (closingNu w) 2⟩ = 3 * φ + Real.pi / 2 := by
        have h0 : (closingNu w) 0 = ρ * Real.cos (3 * φ + Real.pi / 2) := by rw [hnu]; rfl
        have h2' : (closingNu w) 2 = ρ * Real.sin (3 * φ + Real.pi / 2) := by rw [hnu]; rfl
        rw [h0, h2']; exact arg_mk_polar hρ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      rw [show closingNuInv (closingNu w) = _ from ite_eq_right hout]
      simp only [hsq, harg_eq, ite_eq_right (not_le.mpr ((closingNu_sign_two hw hlt).2 h2)),
        closingNu_apply_one, show (3 * φ + Real.pi / 2 + -1 * (Real.pi / 2)) / 3 = φ by ring]
      exact hw_polar.symm
    · have hφ1 : Real.pi / 4 < φ := (arg_bounds_pos h2 (by rwa [abs_of_pos h2] at hlt)).1
      have hφ2 : φ < Real.pi / 2 := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hw)
      have hnu : closingNu w = WithLp.toLp 2 ![ρ * Real.cos (3 * φ - Real.pi / 2), w 1,
          ρ * Real.sin (3 * φ - Real.pi / 2)] := by
        conv_lhs => rw [hw_polar]; exact closingNu_cylindrical_pos hρ hφ1 hφ2
      have harg_eq : Complex.arg ⟨(closingNu w) 0, (closingNu w) 2⟩ = 3 * φ - Real.pi / 2 := by
        have h0 : (closingNu w) 0 = ρ * Real.cos (3 * φ - Real.pi / 2) := by rw [hnu]; rfl
        have h2' : (closingNu w) 2 = ρ * Real.sin (3 * φ - Real.pi / 2) := by rw [hnu]; rfl
        rw [h0, h2']; exact arg_mk_polar hρ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      rw [show closingNuInv (closingNu w) = _ from ite_eq_right hout]
      simp only [hsq, harg_eq, ite_eq_left ((closingNu_sign_two hw hlt).1 h2).le,
        closingNu_apply_one, show (3 * φ - Real.pi / 2 + 1 * (Real.pi / 2)) / 3 = φ by ring]
      exact hw_polar.symm

/-- `closingNuInv` is a right inverse of `closingNu` on the slit space
$\mathbb{R}^3 \setminus \{y_0 \le 0,\; y_2 = 0\}$. -/
theorem closingNu_closingNuInv {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ univ \ {y : EuclideanSpace ℝ (Fin 3) | y 0 ≤ 0 ∧ y 2 = 0}) :
    closingNu (closingNuInv y) = y := by
  by_cases hwedge : |y 2| ≤ y 0
  · rw [show closingNuInv y = y from ite_eq_left hwedge]; exact closingNu_of_wedge hwedge
  · have hlt : y 0 < |y 2| := not_le.mp hwedge
    have hy2_ne : y 2 ≠ 0 := fun h0 ↦ hy.2 ⟨by rw [h0, abs_zero] at hlt; linarith, h0⟩
    let z : ℂ := ⟨y 0, y 2⟩; let ρ : ℝ := Real.sqrt (y 0 ^ 2 + y 2 ^ 2); let θ : ℝ := Complex.arg z
    have hz : z ≠ 0 := fun h ↦ hy2_ne (congrArg Complex.im h)
    have hρ : 0 < ρ := Real.sqrt_pos.mpr (by positivity)
    have hnorm : ‖z‖ = ρ := complex_norm_mk (y 0) (y 2)
    have hy_polar : y = WithLp.toLp 2 ![ρ * Real.cos θ, y 1, ρ * Real.sin θ] := by
      apply fin3_ext
      · change y 0 = ρ * Real.cos (Complex.arg z)
        rw [Complex.cos_arg hz, hnorm]; exact (mul_div_cancel₀ _ hρ.ne').symm
      · rfl
      · change y 2 = ρ * Real.sin (Complex.arg z)
        rw [Complex.sin_arg z, hnorm]; exact (mul_div_cancel₀ _ hρ.ne').symm
    rcases lt_or_gt_of_ne hy2_ne with h2 | h2
    · have hab : y 0 < -y 2 := by rwa [abs_of_neg h2] at hlt
      have hθ := arg_bounds_neg h2 hab
      rw [show closingNuInv y = _ from ite_eq_right hwedge, ite_eq_right (not_le.mpr h2)]
      rw [closingNu_cylindrical_neg (y₁ := y 1) hρ (φ := (θ + -1 * (Real.pi / 2)) / 3)
        (by linarith [hθ.1]) (by linarith [hθ.2])]
      rw [show 3 * ((θ + -1 * (Real.pi / 2)) / 3) + Real.pi / 2 = θ by ring]; exact hy_polar.symm
    · have hab : y 0 < y 2 := by rwa [abs_of_pos h2] at hlt
      have hθ := arg_bounds_pos h2 hab
      rw [show closingNuInv y = _ from ite_eq_right hwedge, ite_eq_left h2.le]
      rw [closingNu_cylindrical_pos (y₁ := y 1) hρ (φ := (θ + 1 * (Real.pi / 2)) / 3)
        (by linarith [hθ.1]) (by linarith [hθ.2])]
      rw [show 3 * ((θ + 1 * (Real.pi / 2)) / 3) - Real.pi / 2 = θ by ring]; exact hy_polar.symm

private lemma closingNuInv_mapsTo :
    MapsTo closingNuInv (univ \ {y : EuclideanSpace ℝ (Fin 3) | y 0 ≤ 0 ∧ y 2 = 0})
      {w : EuclideanSpace ℝ (Fin 3) | 0 < w 0} := by
  intro y hy
  by_cases hwedge : |y 2| ≤ y 0
  · change 0 < (closingNuInv y) 0; rw [show closingNuInv y = y from ite_eq_left hwedge]
    by_contra hle; push Not at hle
    exact hy.2 ⟨hle, abs_eq_zero.mp (le_antisymm (hwedge.trans hle) (abs_nonneg _))⟩
  · have hlt : y 0 < |y 2| := not_le.mp hwedge
    have hy2_ne : y 2 ≠ 0 := fun h0 ↦ hy.2 ⟨by rw [h0, abs_zero] at hlt; linarith, h0⟩
    have hρ : 0 < Real.sqrt (y 0 ^ 2 + y 2 ^ 2) := Real.sqrt_pos.mpr (by positivity)
    change 0 < (closingNuInv y) 0; rw [show closingNuInv y = _ from ite_eq_right hwedge]
    rcases lt_or_gt_of_ne hy2_ne with h2 | h2
    · rw [ite_eq_right (not_le.mpr h2)]
      have hθ := arg_bounds_neg h2 (by rwa [abs_of_neg h2] at hlt)
      exact mul_pos hρ
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2, Real.pi_pos]⟩)
    · rw [ite_eq_left h2.le]
      have hθ := arg_bounds_pos h2 (by rwa [abs_of_pos h2] at hlt)
      exact mul_pos hρ
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩)

/-- `closingNu` is a bijection from $\{w_0 > 0\}$ onto
$\mathbb{R}^3 \setminus \{y_0 \le 0,\; y_2 = 0\}$. -/
theorem bijOn_closingNu :
    BijOn closingNu {w : EuclideanSpace ℝ (Fin 3) | 0 < w 0}
      (univ \ {y : EuclideanSpace ℝ (Fin 3) | y 0 ≤ 0 ∧ y 2 = 0}) := by
  refine ⟨fun w hw ↦ ⟨trivial, ?_⟩,
    fun w₁ hw₁ w₂ hw₂ hEq ↦ by
      rw [← closingNuInv_closingNu hw₁, ← closingNuInv_closingNu hw₂, hEq],
    fun y hy ↦ ⟨closingNuInv y, closingNuInv_mapsTo hy, closingNu_closingNuInv hy⟩⟩
  have hw' : 0 < w 0 := hw
  by_cases hwedge : |w 2| ≤ w 0
  · rw [closingNu_of_wedge hwedge]; rintro ⟨h0, _⟩; linarith
  · have hlt : w 0 < |w 2| := not_le.mp hwedge
    rintro ⟨_, h2⟩
    have hw2_ne : w 2 ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hlt; linarith
    rcases lt_or_gt_of_ne hw2_ne with hw2 | hw2
    · linarith [(closingNu_sign_two hw' hlt).2 hw2]
    · linarith [(closingNu_sign_two hw' hlt).1 hw2]

private noncomputable def closingNuBranch (σ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![
    σ * w 2 * (3 * w 0 ^ 2 - w 2 ^ 2) / (w 0 ^ 2 + w 2 ^ 2),
    w 1,
    σ * w 0 * (3 * w 2 ^ 2 - w 0 ^ 2) / (w 0 ^ 2 + w 2 ^ 2)]

private noncomputable def closingNuRot1 (w : EuclideanSpace ℝ (Fin 3))
    (hd : 0 < w 0 ^ 2 + w 2 ^ 2) : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  rot02CS (-(w 2 / Real.sqrt (w 0 ^ 2 + w 2 ^ 2))) (-(w 0 / Real.sqrt (w 0 ^ 2 + w 2 ^ 2))) (by
    simp only [neg_sq, div_pow, Real.sq_sqrt hd.le]
    rw [← add_div, add_comm]; exact div_self hd.ne')

private noncomputable def closingNuRot2 (σ : ℝ) (w : EuclideanSpace ℝ (Fin 3))
    (hσ : σ ^ 2 = 1) (hd : 0 < w 0 ^ 2 + w 2 ^ 2) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  rot02CS
    (-(σ * w 0 * (3 * w 2 ^ 2 - w 0 ^ 2) / (Real.sqrt (w 0 ^ 2 + w 2 ^ 2) * (w 0 ^ 2 + w 2 ^ 2))))
    (σ * w 2 * (3 * w 0 ^ 2 - w 2 ^ 2) / (Real.sqrt (w 0 ^ 2 + w 2 ^ 2) * (w 0 ^ 2 + w 2 ^ 2)))
    (by
      simp only [neg_sq, div_pow, mul_pow, Real.sq_sqrt hd.le]
      rw [← add_div, div_eq_iff (mul_ne_zero hd.ne' (pow_ne_zero 2 hd.ne')), one_mul]
      have hpoly : σ ^ 2 * w 0 ^ 2 * (3 * w 2 ^ 2 - w 0 ^ 2) ^ 2 +
          σ ^ 2 * w 2 ^ 2 * (3 * w 0 ^ 2 - w 2 ^ 2) ^ 2 = σ ^ 2 * (w 0 ^ 2 + w 2 ^ 2) ^ 3 := by
        ring
      rw [hpoly, hσ, one_mul]; ring)

private noncomputable def closingNuBranchEquiv (σ : ℝ) (w : EuclideanSpace ℝ (Fin 3))
    (hσ : σ ^ 2 = 1) (hd : 0 < w 0 ^ 2 + w 2 ^ 2) :
    EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (closingNuRot1 w hd).toContinuousLinearEquiv.trans
    ((ContinuousLinearEquiv.spatialStretchEquiv 3 (by norm_num)).trans
      (closingNuRot2 σ w hσ hd).toContinuousLinearEquiv)

private lemma outerDilatation_closingNuBranchEquiv (σ : ℝ) (w : EuclideanSpace ℝ (Fin 3))
    (hσ : σ ^ 2 = 1) (hd : 0 < w 0 ^ 2 + w 2 ^ 2) :
    (closingNuBranchEquiv σ w hσ hd).outerDilatation = 9 := by
  simp only [closingNuBranchEquiv,
    ContinuousLinearEquiv.outerDilatation_toContinuousLinearEquiv_trans,
    ContinuousLinearEquiv.outerDilatation_trans_toContinuousLinearEquiv,
    ContinuousLinearEquiv.outerDilatation_spatialStretchEquiv (by norm_num : (1 : ℝ) ≤ 3)]
  norm_num

private lemma innerDilatation_closingNuBranchEquiv (σ : ℝ) (w : EuclideanSpace ℝ (Fin 3))
    (hσ : σ ^ 2 = 1) (hd : 0 < w 0 ^ 2 + w 2 ^ 2) :
    (closingNuBranchEquiv σ w hσ hd).innerDilatation = 3 := by
  simp only [closingNuBranchEquiv,
    ContinuousLinearEquiv.innerDilatation_toContinuousLinearEquiv_trans,
    ContinuousLinearEquiv.innerDilatation_trans_toContinuousLinearEquiv,
    ContinuousLinearEquiv.innerDilatation_spatialStretchEquiv (by norm_num : (1 : ℝ) ≤ 3)]

private lemma det_closingNuBranchEquiv (σ : ℝ) (w : EuclideanSpace ℝ (Fin 3))
    (hσ : σ ^ 2 = 1) (hd : 0 < w 0 ^ 2 + w 2 ^ 2) :
    ((closingNuBranchEquiv σ w hσ hd :
      EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)) :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).det = 3 := by
  let R1 := closingNuRot1 w hd
  let R2 := closingNuRot2 σ w hσ hd
  let S := ContinuousLinearEquiv.spatialStretchEquiv 3 (by norm_num)
  have heq : ((closingNuBranchEquiv σ w hσ hd : _ ≃L[ℝ] _) :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      R2.toLinearEquiv.toLinearMap.comp
        (S.toLinearMap.comp R1.toLinearEquiv.toLinearMap) :=
    LinearMap.ext fun _ ↦ rfl
  rw [heq, LinearMap.det_comp, LinearMap.det_comp]
  simp only [R1, R2, S, closingNuRot1, closingNuRot2, det_rot02CS, det_spatialStretchEquiv_three,
    one_mul, mul_one]

private lemma opNorm_closingNuBranchEquiv_le (σ : ℝ) (w : EuclideanSpace ℝ (Fin 3))
    (hσ : σ ^ 2 = 1) (hd : 0 < w 0 ^ 2 + w 2 ^ 2) :
    ‖(closingNuBranchEquiv σ w hσ hd :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))‖ ≤ 3 := by
  let R1 := closingNuRot1 w hd
  let R2 := closingNuRot2 σ w hσ hd
  let S := ContinuousLinearEquiv.spatialStretchEquiv 3 (by norm_num)
  have heq : (closingNuBranchEquiv σ w hσ hd :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
      (R2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
        (S.toContinuousLinearMap.comp
          (R1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))) :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  rw [heq, ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]
  exact opNorm_spatialStretchEquiv_three_le

private lemma hasFDerivAt_closingNuBranch (σ : ℝ) (w : EuclideanSpace ℝ (Fin 3))
    (hσ : σ ^ 2 = 1) (hd : 0 < w 0 ^ 2 + w 2 ^ 2) :
    HasFDerivAt (closingNuBranch σ) (closingNuBranchEquiv σ w hσ hd : _ →L[ℝ] _) w := by
  let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 2
  have hp0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) p0 w := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) p1 w := p1.hasFDerivAt
  have hp2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) p2 w := p2.hasFDerivAt
  have hden := (hp0.pow 2).add (hp2.pow 2)
  have hinv := (hasFDerivAt_inv hd.ne').comp w hden
  have hN0 := (hp2.const_mul σ).mul (((hp0.pow 2).const_mul 3).sub (hp2.pow 2))
  have hN2 := (hp0.const_mul σ).mul (((hp2.pow 2).const_mul 3).sub (hp0.pow 2))
  have hcoord0 := hN0.mul hinv
  have hcoord2 := hN2.mul hinv
  let f0 : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
    σ * x 2 * (3 * x 0 ^ 2 - x 2 ^ 2) / (x 0 ^ 2 + x 2 ^ 2)
  let f2 : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
    σ * x 0 * (3 * x 2 ^ 2 - x 0 ^ 2) / (x 0 ^ 2 + x 2 ^ 2)
  have hf0_eq : f0 = (fun y : EuclideanSpace ℝ (Fin 3) ↦ σ * y 2) *
      ((fun y ↦ 3 * y 0 ^ 2) - fun x ↦ x 2 ^ 2) *
      ((fun x ↦ x⁻¹) ∘ ((fun x ↦ x 0 ^ 2) + fun x ↦ x 2 ^ 2)) := by
    ext x; simp [f0, div_eq_mul_inv]
  have hf2_eq : f2 = (fun y : EuclideanSpace ℝ (Fin 3) ↦ σ * y 0) *
      ((fun y ↦ 3 * y 2 ^ 2) - fun x ↦ x 0 ^ 2) *
      ((fun x ↦ x⁻¹) ∘ ((fun x ↦ x 0 ^ 2) + fun x ↦ x 2 ^ 2)) := by
    ext x; simp [f2, div_eq_mul_inv]
  have h0_fd : HasFDerivAt f0 (fderiv ℝ f0 w) w := by
    rw [hf0_eq]; exact hcoord0.differentiableAt.hasFDerivAt
  have h2_fd : HasFDerivAt f2 (fderiv ℝ f2 w) w := by
    rw [hf2_eq]; exact hcoord2.differentiableAt.hasFDerivAt
  have hpi : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ ![f0 x, x 1, f2 x])
      (ContinuousLinearMap.pi ![fderiv ℝ f0 w, p1, fderiv ℝ f2 w]) w := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · exact h0_fd
    · exact hp1
    · exact h2_fd
  have hcomp := ((EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt).comp w hpi
  have hfun : closingNuBranch σ =
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) ∘
        fun x ↦ ![f0 x, x 1, f2 x] := rfl
  have hderiv : (closingNuBranchEquiv σ w hσ hd :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
        (ContinuousLinearMap.pi ![fderiv ℝ f0 w, p1, fderiv ℝ f2 w]) := by
    ext h i
    have hr2 : Real.sqrt (w 0 ^ 2 + w 2 ^ 2) ^ 2 = w 0 ^ 2 + w 2 ^ 2 := Real.sq_sqrt hd.le
    have hr_ne : Real.sqrt (w 0 ^ 2 + w 2 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
    fin_cases i
    · change ((closingNuBranchEquiv σ w hσ hd) h) 0 = (fderiv ℝ f0 w) h
      rw [hf0_eq, hcoord0.fderiv]
      simp only [closingNuBranchEquiv, closingNuRot1, closingNuRot2, rot02CS,
        ContinuousLinearEquiv.trans_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        ContinuousLinearEquiv.spatialStretchEquiv_apply, ContinuousLinearMap.comp_apply,
        add_apply, sub_apply, smul_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
        Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Function.comp_apply,
        WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, p0, p2]
      simp only [EuclideanSpace.proj, PiLp.proj_apply]
      field_simp [hr_ne, hd.ne']; rw [hr2]; ring
    · change ((closingNuBranchEquiv σ w hσ hd) h) 1 = p1 h
      simp [closingNuBranchEquiv, closingNuRot1, closingNuRot2, rot02CS, p1]
    · change ((closingNuBranchEquiv σ w hσ hd) h) 2 = (fderiv ℝ f2 w) h
      rw [hf2_eq, hcoord2.fderiv]
      simp only [closingNuBranchEquiv, closingNuRot1, closingNuRot2, rot02CS,
        ContinuousLinearEquiv.trans_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        ContinuousLinearEquiv.spatialStretchEquiv_apply, ContinuousLinearMap.comp_apply,
        add_apply, sub_apply, smul_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
        Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Function.comp_apply,
        WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, p0, p2]
      simp only [EuclideanSpace.proj, PiLp.proj_apply]
      field_simp [hr_ne, hd.ne']; rw [hr2]; ring
  rwa [hfun, hderiv]

private lemma closingNu_eq_branch {s : ℝ} (hs : s = 1 ∨ s = -1) {w : EuclideanSpace ℝ (Fin 3)}
    (h2 : 0 < s * w 2) (h02 : w 0 ≤ s * w 2) :
    closingNu w = closingNuBranch s w := by
  have habs : |w 2| = s * w 2 := by
    rcases hs with rfl | rfl
    · rw [one_mul] at h2 ⊢; exact abs_of_pos h2
    · rw [abs_of_neg (by linarith)]; ring
  rcases eq_or_lt_of_le h02 with hEq | hlt
  · rw [closingNu_of_wedge (by rw [habs, hEq])]
    have hd : 0 < (s * w 2) ^ 2 + w 2 ^ 2 := by
      have : w 2 ≠ 0 := fun h0 ↦ by simp [h0] at h2
      positivity
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    apply fin3_ext
    · change w 0 = s * w 2 * (3 * w 0 ^ 2 - w 2 ^ 2) / (w 0 ^ 2 + w 2 ^ 2)
      rw [hEq, eq_div_iff hd.ne']
      have : s * w 2 * ((s * w 2) ^ 2 + w 2 ^ 2) - s * w 2 * (3 * (s * w 2) ^ 2 - w 2 ^ 2) =
          2 * s * w 2 ^ 3 * (1 - s ^ 2) := by ring
      rw [hs2] at this; linarith
    · rfl
    · change w 2 = s * w 0 * (3 * w 2 ^ 2 - w 0 ^ 2) / (w 0 ^ 2 + w 2 ^ 2)
      rw [hEq, eq_div_iff hd.ne']
      have : w 2 * ((s * w 2) ^ 2 + w 2 ^ 2) - s * (s * w 2) * (3 * w 2 ^ 2 - (s * w 2) ^ 2) =
          w 2 ^ 3 * (1 - s ^ 2) * (1 - s ^ 2) := by ring
      rw [hs2] at this; linarith
  · rw [show closingNu w = _ from ite_eq_right (by rw [habs]; linarith), habs]
    have hsign : (if 0 ≤ w 2 then (1 : ℝ) else -1) = s := by
      rcases hs with rfl | rfl
      · exact ite_eq_left (by linarith)
      · exact ite_eq_right (by linarith)
    rw [hsign]; rfl

private lemma dist_closingNu_of_zero_zero (x y : EuclideanSpace ℝ (Fin 3))
    (hy0 : y 0 = 0) (hy2 : y 2 = 0) :
    dist (closingNu x) (closingNu y) = dist x y := by
  have hy_fix : closingNu y = y := closingNu_of_wedge (by simp [hy0, hy2])
  rw [hy_fix]; refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
  rw [dist_sq_fin3, dist_sq_fin3, hy0, hy2, closingNu_apply_one]; simp only [sub_zero]
  linarith [closingNu_sq_add_sq x]

/-- `closingNu` is globally $3$-Lipschitz on the closed half-space $\{w_0 \ge 0\}$. -/
theorem lipschitzOnWith_closingNu :
    LipschitzOnWith 3 closingNu {w : EuclideanSpace ℝ (Fin 3) | 0 ≤ w 0} := by
  have hbranch : ∀ s : ℝ, s = 1 ∨ s = -1 →
      LipschitzOnWith 3 (closingNuBranch s) {w : EuclideanSpace ℝ (Fin 3) | 0 < s * w 2} := by
    intro s hs
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hconv : Convex ℝ {w : EuclideanSpace ℝ (Fin 3) | 0 < s * w 2} := by
      intro x hx y hy a b ha hb hab
      change 0 < s * (a • x + b • y) 2; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hx' : 0 < s * x 2 := hx; have hy' : 0 < s * y 2 := hy
      rcases ha.eq_or_lt with rfl | ha'
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hy'
      · nlinarith [mul_pos ha' hx', mul_nonneg hb hy'.le]
    refine hconv.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le (f' := fun w ↦
      if hw : 0 < w 0 ^ 2 + w 2 ^ 2 then (closingNuBranchEquiv s w hs2 hw : _ →L[ℝ] _) else 0)
      (fun w hw ↦ ?_) (fun w hw ↦ ?_)
    · have hw2 : w 2 ≠ 0 := fun h0 ↦ by have : 0 < s * w 2 := hw; simp [h0] at this
      have hd : 0 < w 0 ^ 2 + w 2 ^ 2 := by positivity
      rw [dite_eq_left hd]; exact (hasFDerivAt_closingNuBranch s w hs2 hd).hasFDerivWithinAt
    · have hw2 : w 2 ≠ 0 := fun h0 ↦ by have : 0 < s * w 2 := hw; simp [h0] at this
      have hd : 0 < w 0 ^ 2 + w 2 ^ 2 := by positivity
      rw [dite_eq_left hd, ← NNReal.coe_le_coe, coe_nnNorm]
      exact opNorm_closingNuBranchEquiv_le s w hs2 hd
  have hC0 : LipschitzOnWith 3 closingNu
      {w : EuclideanSpace ℝ (Fin 3) | 0 ≤ w 0 ∧ |w 2| ≤ w 0} := by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro x hx y hy
    rw [closingNu_of_wedge hx.2, closingNu_of_wedge hy.2]
    norm_num; linarith [dist_nonneg (x := x) (y := y)]
  have hCs : ∀ s : ℝ, s = 1 ∨ s = -1 →
      LipschitzOnWith 3 closingNu {w : EuclideanSpace ℝ (Fin 3) | 0 ≤ w 0 ∧ w 0 ≤ s * w 2} := by
    intro s hs
    have hb := lipschitzOnWith_iff_dist_le_mul.mp (hbranch s hs)
    rw [lipschitzOnWith_iff_dist_le_mul]; intro x hx y hy
    have hx0 : 0 ≤ x 0 := hx.1; have hx2 : x 0 ≤ s * x 2 := hx.2
    have hy0 : 0 ≤ y 0 := hy.1; have hy2 : y 0 ≤ s * y 2 := hy.2
    have hsne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    rcases eq_or_lt_of_le (hx0.trans hx2) with hxs | hxs
    · have hx20 : x 2 = 0 := (mul_eq_zero.mp hxs.symm).resolve_left hsne
      rw [dist_comm, dist_closingNu_of_zero_zero y x (by linarith) hx20, dist_comm]
      norm_num; linarith [dist_nonneg (x := x) (y := y)]
    · rcases eq_or_lt_of_le (hy0.trans hy2) with hys | hys
      · have hy20 : y 2 = 0 := (mul_eq_zero.mp hys.symm).resolve_left hsne
        rw [dist_closingNu_of_zero_zero x y (by linarith) hy20]
        norm_num; linarith [dist_nonneg (x := x) (y := y)]
      · rw [closingNu_eq_branch hs hxs hx2, closingNu_eq_branch hs hys hy2]
        exact hb x hxs y hys
  let S1 : Set (EuclideanSpace ℝ (Fin 3)) := {w | 0 ≤ w 0 ∧ -w 0 ≤ w 2}
  have hS1_conv : Convex ℝ S1 := fun x hx y hy a b ha hb _ ↦
    ⟨by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith [hx.1, hy.1],
      by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith [hx.2, hy.2]⟩
  let φ1 : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj 0 - EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap
  have hS1 : LipschitzOnWith 3 closingNu S1 :=
    lipschitzOnWith_union_of_linear_sep φ1 hS1_conv
      ((hCs 1 (Or.inl rfl)).mono fun w ⟨hw, hφ⟩ ↦ ⟨hw.1, by simp [φ1] at hφ; linarith⟩)
      (hC0.mono fun w ⟨hw, hφ⟩ ↦ ⟨hw.1, abs_le.mpr ⟨hw.2, by simp [φ1] at hφ; linarith⟩⟩)
  have hH_conv : Convex ℝ {w : EuclideanSpace ℝ (Fin 3) | 0 ≤ w 0} := fun x hx y hy a b ha hb _ ↦ by
    have hx' : 0 ≤ x 0 := hx; have hy' : 0 ≤ y 0 := hy
    change 0 ≤ (a • x + b • y) 0; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith
  let φ2 : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj 0 + EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap
  exact lipschitzOnWith_union_of_linear_sep φ2 hH_conv
    ((hCs (-1) (Or.inr rfl)).mono fun w ⟨hw, hφ⟩ ↦ ⟨hw, by simp [φ2] at hφ; linarith⟩)
    (hS1.mono fun w ⟨hw, hφ⟩ ↦ ⟨hw, by simp [φ2] at hφ; linarith⟩)

/-- `closingNu` is locally Lipschitz on the closed half-space $\{w_0 \ge 0\}$. -/
theorem locallyLipschitzOn_closingNu :
    LocallyLipschitzOn {w : EuclideanSpace ℝ (Fin 3) | 0 ≤ w 0} closingNu :=
  locallyLipschitzOn_of_lipschitzOnWith lipschitzOnWith_closingNu

private lemma dist_closingNuInv_le_of_arg_diff {y₁ y₂ : EuclideanSpace ℝ (Fin 3)}
    (hy₁ : y₁ ∈ univ \ {y : EuclideanSpace ℝ (Fin 3) | y 0 ≤ 0 ∧ y 2 = 0})
    (hy₂ : y₂ ∈ univ \ {y : EuclideanSpace ℝ (Fin 3) | y 0 ≤ 0 ∧ y 2 = 0})
    (harg : |Complex.arg ⟨y₁ 0, y₁ 2⟩ - Complex.arg ⟨y₂ 0, y₂ 2⟩| ≤ Real.pi) :
    dist (closingNuInv y₁) (closingNuInv y₂) ≤ dist y₁ y₂ := by
  let θ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ Complex.arg ⟨y 0, y 2⟩
  let φ : ℝ → ℝ := fun t ↦
    if |t| ≤ Real.pi / 4 then t
    else if 0 ≤ t then (t + Real.pi / 2) / 3 else (t - Real.pi / 2) / 3
  have hpol : ∀ y ∈ univ \ {y : EuclideanSpace ℝ (Fin 3) | y 0 ≤ 0 ∧ y 2 = 0},
      let ρ := Real.sqrt (y 0 ^ 2 + y 2 ^ 2)
      (y 0 = ρ * Real.cos (θ y) ∧ y 2 = ρ * Real.sin (θ y)) ∧
      ((closingNuInv y) 0 = ρ * Real.cos (φ (θ y)) ∧
        (closingNuInv y) 1 = y 1 ∧
        (closingNuInv y) 2 = ρ * Real.sin (φ (θ y))) := by
    intro y hy
    let z : ℂ := ⟨y 0, y 2⟩
    let ρ := Real.sqrt (y 0 ^ 2 + y 2 ^ 2)
    have hz : z ≠ 0 := fun h ↦ hy.2
      ⟨by have hre : y 0 = 0 := congrArg Complex.re h; linarith, congrArg Complex.im h⟩
    have hρ : 0 < ρ := by
      change 0 < Real.sqrt (y 0 ^ 2 + y 2 ^ 2)
      rw [← complex_norm_mk (y 0) (y 2)]; exact norm_pos_iff.mpr hz
    have hnorm : ‖z‖ = ρ := complex_norm_mk (y 0) (y 2)
    have hy0_eq : y 0 = ρ * Real.cos (θ y) := by
      change y 0 = ρ * Real.cos (Complex.arg z)
      rw [Complex.cos_arg hz, hnorm]; exact (mul_div_cancel₀ _ hρ.ne').symm
    have hy2_eq : y 2 = ρ * Real.sin (θ y) := by
      change y 2 = ρ * Real.sin (Complex.arg z)
      rw [Complex.sin_arg z, hnorm]; exact (mul_div_cancel₀ _ hρ.ne').symm
    refine ⟨⟨hy0_eq, hy2_eq⟩, ?_⟩
    by_cases hwedge : |y 2| ≤ y 0
    · have hy0_pos : 0 < y 0 := by
        by_contra hle; push Not at hle
        exact hy.2 ⟨hle, abs_eq_zero.mp (le_antisymm (hwedge.trans hle) (abs_nonneg _))⟩
      have hle : |θ y| ≤ Real.pi / 4 := by
        change |Complex.arg z| ≤ Real.pi / 4
        have h1 : Complex.arg z ≤ Real.pi / 2 :=
          Complex.arg_le_pi_div_two_iff.mpr (Or.inl hy0_pos.le)
        have h2 : -(Real.pi / 2) ≤ Complex.arg z :=
          Complex.neg_pi_div_two_le_arg_iff.mpr (Or.inl hy0_pos.le)
        rw [abs_le]; constructor
        · by_contra hlt; push Not at hlt
          have hneg : y 2 < 0 := Complex.arg_neg_iff.mp (by linarith [Real.pi_pos])
          have hsin : Real.sin (Complex.arg z + Real.pi / 4) < 0 := by
            have := Real.sin_pos_of_pos_of_lt_pi (x := -(Complex.arg z + Real.pi / 4))
              (by linarith) (by linarith [Real.pi_pos])
            rw [Real.sin_neg] at this; linarith
          rw [Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four, Complex.sin_arg z,
            Complex.cos_arg hz] at hsin
          have hsq2 : 0 < Real.sqrt 2 / 2 := by positivity
          have : y 2 + y 0 ≥ 0 := by rw [abs_of_neg hneg] at hwedge; linarith
          have : 0 ≤ (y 2 / ‖z‖ + y 0 / ‖z‖) * (Real.sqrt 2 / 2) :=
            mul_nonneg (by rw [← add_div]; exact div_nonneg this (norm_nonneg _)) hsq2.le
          linarith
        · by_contra hlt; push Not at hlt
          have hpos : 0 < y 2 := by
            have hnn : 0 ≤ y 2 := Complex.arg_nonneg_iff.mp (by linarith [Real.pi_pos])
            rcases hnn.eq_or_lt with h0 | hpos
            · have := Complex.arg_eq_zero_iff.mpr
                (show 0 ≤ z.re ∧ z.im = 0 from ⟨hy0_pos.le, h0.symm⟩)
              linarith [Real.pi_pos]
            · exact hpos
          have hsin : 0 < Real.sin (Complex.arg z - Real.pi / 4) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
          rw [Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four, Complex.sin_arg z,
            Complex.cos_arg hz] at hsin
          have hsq2 : 0 < Real.sqrt 2 / 2 := by positivity
          have : y 2 - y 0 ≤ 0 := by rw [abs_of_pos hpos] at hwedge; linarith
          have : (y 2 / ‖z‖ - y 0 / ‖z‖) * (Real.sqrt 2 / 2) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg
              (by rw [← sub_div]; exact div_nonpos_of_nonpos_of_nonneg this (norm_nonneg _))
              hsq2.le
          linarith
      rw [show closingNuInv y = y from ite_eq_left hwedge, show φ (θ y) = θ y from ite_eq_left hle]
      exact ⟨hy0_eq, rfl, hy2_eq⟩
    · have hlt : y 0 < |y 2| := not_le.mp hwedge
      have hy2_ne : y 2 ≠ 0 := fun h0 ↦ hy.2 ⟨by rw [h0, abs_zero] at hlt; linarith, h0⟩
      rw [show closingNuInv y = _ from ite_eq_right hwedge]
      rcases lt_or_gt_of_ne hy2_ne with h2 | h2
      · have hθ := arg_bounds_neg h2 (by rwa [abs_of_neg h2] at hlt)
        have hφ : φ (θ y) = (θ y - Real.pi / 2) / 3 := by
          have hlt0 : θ y < 0 := by change Complex.arg z < 0; linarith [hθ.2, Real.pi_pos]
          have habs : ¬ |θ y| ≤ Real.pi / 4 := by
            rw [abs_of_neg hlt0]; change ¬ -Complex.arg z ≤ Real.pi / 4; linarith [hθ.2]
          simp only [φ, ite_eq_right habs, ite_eq_right (not_le.mpr hlt0)]
        rw [ite_eq_right (not_le.mpr h2), hφ]
        have heq : (θ y + -1 * (Real.pi / 2)) / 3 = (θ y - Real.pi / 2) / 3 := by ring
        refine ⟨?_, rfl, ?_⟩ <;> simp only [Matrix.cons_val_zero, Matrix.cons_val, heq, θ]
      · have hθ := arg_bounds_pos h2 (by rwa [abs_of_pos h2] at hlt)
        have hφ : φ (θ y) = (θ y + Real.pi / 2) / 3 := by
          have hgt0 : 0 < θ y := by change 0 < Complex.arg z; linarith [hθ.1, Real.pi_pos]
          have habs : ¬ |θ y| ≤ Real.pi / 4 := by
            rw [abs_of_pos hgt0]; change ¬ Complex.arg z ≤ Real.pi / 4; linarith [hθ.1]
          simp only [φ, ite_eq_right habs, ite_eq_left hgt0.le]
        rw [ite_eq_left h2.le, hφ]
        have heq : (θ y + 1 * (Real.pi / 2)) / 3 = (θ y + Real.pi / 2) / 3 := by ring
        refine ⟨?_, rfl, ?_⟩ <;> simp only [Matrix.cons_val_zero, Matrix.cons_val, heq, θ]
  have hφ_lip : ∀ t₁ t₂ : ℝ, |φ t₁ - φ t₂| ≤ |t₁ - t₂| := by
    have hsub : ∀ t : ℝ,
        (t ≤ -(Real.pi / 4) → φ t = (t - Real.pi / 2) / 3) ∧
        (-(Real.pi / 4) ≤ t → t ≤ Real.pi / 4 → φ t = t) ∧
        (Real.pi / 4 ≤ t → φ t = (t + Real.pi / 2) / 3) := fun t ↦ by
      refine ⟨fun h ↦ ?_, fun h1 h2 ↦ ite_eq_left (abs_le.mpr ⟨h1, h2⟩), fun h ↦ ?_⟩
      · rcases eq_or_lt_of_le h with rfl | hlt
        · rw [show φ (-(Real.pi / 4)) = -(Real.pi / 4) from
            ite_eq_left (by rw [abs_neg, abs_of_pos (by positivity)])]; ring
        · simp only [φ, abs_of_neg (show t < 0 by linarith [Real.pi_pos]),
            ite_eq_right (show ¬ -t ≤ Real.pi / 4 by linarith),
            ite_eq_right (show ¬ 0 ≤ t by linarith [Real.pi_pos])]
      · rcases eq_or_lt_of_le h with rfl | hlt
        · rw [show φ (Real.pi / 4) = Real.pi / 4 from
            ite_eq_left (by rw [abs_of_pos (by positivity)])]; ring
        · simp only [φ, abs_of_pos (show 0 < t by linarith [Real.pi_pos]),
            ite_eq_right (show ¬ t ≤ Real.pi / 4 by linarith),
            ite_eq_left (show 0 ≤ t by linarith [Real.pi_pos])]
    have hmono : ∀ a b : ℝ, a ≤ b → 0 ≤ φ b - φ a ∧ φ b - φ a ≤ b - a := fun a b hab ↦ by
      obtain ⟨ha1, ha2, ha3⟩ := hsub a; obtain ⟨hb1, hb2, hb3⟩ := hsub b
      by_cases h1 : a ≤ -(Real.pi / 4)
      · by_cases h2 : b ≤ -(Real.pi / 4)
        · rw [ha1 h1, hb1 h2]; exact ⟨by linarith, by linarith⟩
        · by_cases h3 : b ≤ Real.pi / 4
          · rw [ha1 h1, hb2 (by linarith) h3]; exact ⟨by linarith, by linarith⟩
          · rw [ha1 h1, hb3 (by linarith)]; exact ⟨by linarith [Real.pi_pos], by linarith⟩
      · by_cases h2 : a ≤ Real.pi / 4
        · by_cases h3 : b ≤ Real.pi / 4
          · rw [ha2 (by linarith) h2, hb2 (by linarith) h3]; exact ⟨by linarith, by linarith⟩
          · rw [ha2 (by linarith) h2, hb3 (by linarith)]; exact ⟨by linarith, by linarith⟩
        · rw [ha3 (by linarith), hb3 (by linarith)]; exact ⟨by linarith, by linarith⟩
    intro t₁ t₂
    rcases le_total t₁ t₂ with hle | hle
    · have ⟨h0, h1⟩ := hmono t₁ t₂ hle
      rw [abs_sub_comm t₁ t₂, abs_of_nonneg (sub_nonneg.mpr hle), abs_sub_comm (φ t₁),
        abs_of_nonneg h0]; exact h1
    · have ⟨h0, h1⟩ := hmono t₂ t₁ hle
      rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg h0]; exact h1
  have hcos : Real.cos (θ y₁ - θ y₂) ≤ Real.cos (φ (θ y₁) - φ (θ y₂)) := by
    rw [← Real.cos_abs (θ y₁ - θ y₂), ← Real.cos_abs (φ (θ y₁) - φ (θ y₂))]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) harg (hφ_lip (θ y₁) (θ y₂))
  obtain ⟨⟨hy1c, hy1s⟩, ⟨hi1c, hi11, hi1s⟩⟩ := hpol y₁ hy₁
  obtain ⟨⟨hy2c, hy2s⟩, ⟨hi2c, hi21, hi2s⟩⟩ := hpol y₂ hy₂
  set ρ₁ := Real.sqrt (y₁ 0 ^ 2 + y₁ 2 ^ 2)
  set ρ₂ := Real.sqrt (y₂ 0 ^ 2 + y₂ 2 ^ 2)
  have hsq1 : (closingNuInv y₁) 0 ^ 2 + (closingNuInv y₁) 2 ^ 2 = y₁ 0 ^ 2 + y₁ 2 ^ 2 := by
    rw [hi1c, hi1s, mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one,
      Real.sq_sqrt (by positivity)]
  have hsq2 : (closingNuInv y₂) 0 ^ 2 + (closingNuInv y₂) 2 ^ 2 = y₂ 0 ^ 2 + y₂ 2 ^ 2 := by
    rw [hi2c, hi2s, mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one,
      Real.sq_sqrt (by positivity)]
  have hdot_y : y₁ 0 * y₂ 0 + y₁ 2 * y₂ 2 = ρ₁ * ρ₂ * Real.cos (θ y₁ - θ y₂) := by
    rw [Real.cos_sub]; linear_combination y₂ 0 * hy1c + ρ₁ * Real.cos (θ y₁) * hy2c +
      y₂ 2 * hy1s + ρ₁ * Real.sin (θ y₁) * hy2s
  have hdot_i : (closingNuInv y₁) 0 * (closingNuInv y₂) 0 +
      (closingNuInv y₁) 2 * (closingNuInv y₂) 2 = ρ₁ * ρ₂ * Real.cos (φ (θ y₁) - φ (θ y₂)) := by
    rw [hi1c, hi1s, hi2c, hi2s, Real.cos_sub]; ring
  have hdot : y₁ 0 * y₂ 0 + y₁ 2 * y₂ 2 ≤
      (closingNuInv y₁) 0 * (closingNuInv y₂) 0 + (closingNuInv y₁) 2 * (closingNuInv y₂) 2 := by
    rw [hdot_y, hdot_i]; exact mul_le_mul_of_nonneg_left hcos (by positivity)
  refine (sq_le_sq₀ dist_nonneg dist_nonneg).mp ?_
  rw [dist_sq_fin3, dist_sq_fin3, hi11, hi21]
  linarith

/-- `closingNuInv` is locally $1$-Lipschitz on the slit space
$\mathbb{R}^3 \setminus \{y_0 \le 0,\; y_2 = 0\}$. -/
theorem locallyLipschitzOn_closingNuInv :
    LocallyLipschitzOn
      (univ \ {y : EuclideanSpace ℝ (Fin 3) | y 0 ≤ 0 ∧ y 2 = 0}) closingNuInv := by
  let S : Set (EuclideanSpace ℝ (Fin 3)) :=
    univ \ {y : EuclideanSpace ℝ (Fin 3) | y 0 ≤ 0 ∧ y 2 = 0}
  intro y hy
  by_cases hy0 : 0 < y 0
  · let U : Set (EuclideanSpace ℝ (Fin 3)) := {z | 0 < z 0}
    have hU_open : IsOpen U := isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous
    have hUS : U ⊆ S := fun z hz ↦ ⟨trivial, fun h ↦ not_lt_of_ge h.1 hz⟩
    refine ⟨1, U, nhdsWithin_le_nhds (hU_open.mem_nhds hy0), ?_⟩
    rw [lipschitzOnWith_iff_dist_le_mul]; intro y₁ hy₁ y₂ hy₂
    rw [NNReal.coe_one, one_mul]
    have h1 := Complex.neg_pi_div_two_lt_arg_iff.mpr
      (Or.inl (show 0 < (⟨y₁ 0, y₁ 2⟩ : ℂ).re from hy₁))
    have h2 := Complex.arg_lt_pi_div_two_iff.mpr
      (Or.inl (show 0 < (⟨y₁ 0, y₁ 2⟩ : ℂ).re from hy₁))
    have h3 := Complex.neg_pi_div_two_lt_arg_iff.mpr
      (Or.inl (show 0 < (⟨y₂ 0, y₂ 2⟩ : ℂ).re from hy₂))
    have h4 := Complex.arg_lt_pi_div_two_iff.mpr
      (Or.inl (show 0 < (⟨y₂ 0, y₂ 2⟩ : ℂ).re from hy₂))
    exact dist_closingNuInv_le_of_arg_diff (hUS hy₁) (hUS hy₂)
      (abs_le.mpr ⟨by linarith, by linarith⟩)
  · have hy2_ne : y 2 ≠ 0 := fun h0 ↦ hy.2 ⟨not_lt.mp hy0, h0⟩
    rcases lt_or_gt_of_ne hy2_ne with hy2 | hy2
    · let U : Set (EuclideanSpace ℝ (Fin 3)) := {z | z 2 < 0}
      have hU_open : IsOpen U := isOpen_lt (EuclideanSpace.proj 2).continuous continuous_const
      have hUS : U ⊆ S := fun z hz ↦ ⟨trivial, fun h ↦ ne_of_lt hz h.2⟩
      refine ⟨1, U, nhdsWithin_le_nhds (hU_open.mem_nhds hy2), ?_⟩
      rw [lipschitzOnWith_iff_dist_le_mul]; intro y₁ hy₁ y₂ hy₂
      rw [NNReal.coe_one, one_mul]
      have h1 := Complex.neg_pi_lt_arg ⟨y₁ 0, y₁ 2⟩
      have h2 := Complex.arg_neg_iff.mpr (show (⟨y₁ 0, y₁ 2⟩ : ℂ).im < 0 from hy₁)
      have h3 := Complex.neg_pi_lt_arg ⟨y₂ 0, y₂ 2⟩
      have h4 := Complex.arg_neg_iff.mpr (show (⟨y₂ 0, y₂ 2⟩ : ℂ).im < 0 from hy₂)
      exact dist_closingNuInv_le_of_arg_diff (hUS hy₁) (hUS hy₂)
        (abs_le.mpr ⟨by linarith, by linarith⟩)
    · let U : Set (EuclideanSpace ℝ (Fin 3)) := {z | 0 < z 2}
      have hU_open : IsOpen U := isOpen_lt continuous_const (EuclideanSpace.proj 2).continuous
      have hUS : U ⊆ S := fun z hz ↦ ⟨trivial, fun h ↦ ne_of_gt hz h.2⟩
      refine ⟨1, U, nhdsWithin_le_nhds (hU_open.mem_nhds hy2), ?_⟩
      rw [lipschitzOnWith_iff_dist_le_mul]; intro y₁ hy₁ y₂ hy₂
      rw [NNReal.coe_one, one_mul]
      have h1 := Complex.arg_nonneg_iff.mpr (show 0 ≤ (⟨y₁ 0, y₁ 2⟩ : ℂ).im from le_of_lt hy₁)
      have h2 := Complex.arg_le_pi ⟨y₁ 0, y₁ 2⟩
      have h3 := Complex.arg_nonneg_iff.mpr (show 0 ≤ (⟨y₂ 0, y₂ 2⟩ : ℂ).im from le_of_lt hy₂)
      have h4 := Complex.arg_le_pi ⟨y₂ 0, y₂ 2⟩
      exact dist_closingNuInv_le_of_arg_diff (hUS hy₁) (hUS hy₂)
        (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- Off the measure-zero plane union $\{w_0 = \pm w_2\}$, `closingNu` is Fréchet differentiable
with invertible linear derivative of outer dilatation $\le 9$ and inner dilatation $\le 3$. -/
lemma closingNu_fderiv_off_null :
    let Z : Set (EuclideanSpace ℝ (Fin 3)) := {w | w 0 = w 2} ∪ {w | w 0 = -w 2}
    MeasurableSet Z ∧ volume Z = 0 ∧
      ∃ df : EuclideanSpace ℝ (Fin 3) →
          EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
        ∀ w ∈ {w : EuclideanSpace ℝ (Fin 3) | 0 < w 0} \ Z,
          HasFDerivAt closingNu (df w : _ →L[ℝ] _) w ∧
          0 < ((df w : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)) :
            EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).det ∧
          (df w).outerDilatation ≤ 9 ∧
          (df w).innerDilatation ≤ 3 := by
  classical
  let Z : Set (EuclideanSpace ℝ (Fin 3)) := {w | w 0 = w 2} ∪ {w | w 0 = -w 2}
  have hZm : MeasurableSet Z :=
    (isClosed_eq (EuclideanSpace.proj 0).continuous
      (EuclideanSpace.proj 2).continuous).measurableSet.union
      (isClosed_eq (EuclideanSpace.proj 0).continuous
        (EuclideanSpace.proj 2).continuous.neg).measurableSet
  have hZ0 : volume Z = 0 := by
    let S₁ : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
      LinearMap.ker (EuclideanSpace.proj 0 - EuclideanSpace.proj 2 :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap
    let S₂ : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
      LinearMap.ker (EuclideanSpace.proj 0 + EuclideanSpace.proj 2 :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap
    have hS₁_ne : S₁ ≠ ⊤ := fun h ↦ by
      have hmem : closingCenter ∈ S₁ := by rw [h]; trivial
      have hval : closingCenter 0 - closingCenter 2 = 0 := hmem
      norm_num [closingCenter] at hval
    have hS₂_ne : S₂ ≠ ⊤ := fun h ↦ by
      have hmem : closingCenter ∈ S₂ := by rw [h]; trivial
      have hval : closingCenter 0 + closingCenter 2 = 0 := hmem
      norm_num [closingCenter] at hval
    have hZ_eq : Z = (S₁ : Set _) ∪ (S₂ : Set _) := by
      ext w
      simp only [Z, S₁, S₂, mem_union, mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_ker,
        ContinuousLinearMap.coe_coe, sub_apply, add_apply, sub_eq_zero, add_eq_zero_iff_eq_neg]
      rfl
    rw [hZ_eq]
    exact measure_union_null (Measure.addHaar_submodule volume S₁ hS₁_ne)
      (Measure.addHaar_submodule volume S₂ hS₂_ne)
  let df : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := fun w ↦
    if |w 2| < w 0 then ContinuousLinearEquiv.refl ℝ _
    else if hd : 0 < w 0 ^ 2 + w 2 ^ 2 then
      if 0 ≤ w 2 then closingNuBranchEquiv 1 w (by norm_num) hd
      else closingNuBranchEquiv (-1) w (by norm_num) hd
    else ContinuousLinearEquiv.refl ℝ _
  refine ⟨hZm, hZ0, df, fun w ⟨hw0, hwZ⟩ ↦ ?_⟩
  have hw0' : 0 < w 0 := hw0
  by_cases hlt : |w 2| < w 0
  · rw [show df w = ContinuousLinearEquiv.refl ℝ _ from ite_eq_left hlt]
    have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 3) | |z 2| < z 0} :=
      isOpen_lt (EuclideanSpace.proj 2).continuous.abs (EuclideanSpace.proj 0).continuous
    refine ⟨(hasFDerivAt_id w).congr_of_eventuallyEq ?_,
      by change 0 < (LinearMap.id : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _).det; simp,
      by simp, by simp⟩
    filter_upwards [hopen.mem_nhds hlt] with z hz; exact closingNu_of_wedge hz.le
  · have hgt : w 0 < |w 2| := by
      rcases lt_or_eq_of_le (not_lt.mp hlt) with h | h
      · exact h
      · exfalso; rcases le_or_gt 0 (w 2) with h2 | h2
        · rw [abs_of_nonneg h2] at h; exact hwZ (Or.inl h)
        · rw [abs_of_neg h2] at h; exact hwZ (Or.inr h)
    have hd : 0 < w 0 ^ 2 + w 2 ^ 2 := by positivity
    have hw2_ne : w 2 ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hgt; linarith
    rcases lt_or_gt_of_ne hw2_ne with h2 | h2
    · rw [show df w = closingNuBranchEquiv (-1) w (by norm_num) hd by
          simp only [df, ite_eq_right hlt, dite_eq_left hd, ite_eq_right (not_le.mpr h2)]]
      have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 3) |
          0 < (-1 : ℝ) * z 2 ∧ z 0 < (-1 : ℝ) * z 2} :=
        (isOpen_lt continuous_const (continuous_const.mul (EuclideanSpace.proj 2).continuous)).inter
          (isOpen_lt (EuclideanSpace.proj 0).continuous
            (continuous_const.mul (EuclideanSpace.proj 2).continuous))
      have hfd : HasFDerivAt closingNu
          (closingNuBranchEquiv (-1) w (by norm_num) hd : _ →L[ℝ] _) w := by
        refine (hasFDerivAt_closingNuBranch (-1) w (by norm_num) hd).congr_of_eventuallyEq ?_
        have hmem : w ∈ {z : EuclideanSpace ℝ (Fin 3) |
            0 < (-1 : ℝ) * z 2 ∧ z 0 < (-1 : ℝ) * z 2} :=
          ⟨by linarith, by rw [abs_of_neg h2] at hgt; linarith⟩
        filter_upwards [hopen.mem_nhds hmem] with z hz
        exact closingNu_eq_branch (Or.inr rfl) hz.1 hz.2.le
      exact ⟨hfd, by rw [det_closingNuBranchEquiv]; norm_num,
        (outerDilatation_closingNuBranchEquiv _ _ _ _).le,
        (innerDilatation_closingNuBranchEquiv _ _ _ _).le⟩
    · rw [show df w = closingNuBranchEquiv 1 w (by norm_num) hd by
          simp only [df, ite_eq_right hlt, dite_eq_left hd, ite_eq_left h2.le]]
      have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 3) |
          0 < (1 : ℝ) * z 2 ∧ z 0 < (1 : ℝ) * z 2} :=
        (isOpen_lt continuous_const (continuous_const.mul (EuclideanSpace.proj 2).continuous)).inter
          (isOpen_lt (EuclideanSpace.proj 0).continuous
            (continuous_const.mul (EuclideanSpace.proj 2).continuous))
      have hfd : HasFDerivAt closingNu
          (closingNuBranchEquiv 1 w (by norm_num) hd : _ →L[ℝ] _) w := by
        refine (hasFDerivAt_closingNuBranch 1 w (by norm_num) hd).congr_of_eventuallyEq ?_
        have hmem : w ∈ {z : EuclideanSpace ℝ (Fin 3) |
            0 < (1 : ℝ) * z 2 ∧ z 0 < (1 : ℝ) * z 2} :=
          ⟨by linarith, by rw [abs_of_pos h2] at hgt; linarith⟩
        filter_upwards [hopen.mem_nhds hmem] with z hz
        exact closingNu_eq_branch (Or.inl rfl) hz.1 hz.2.le
      exact ⟨hfd, by rw [det_closingNuBranchEquiv]; norm_num,
        (outerDilatation_closingNuBranchEquiv _ _ _ _).le,
        (innerDilatation_closingNuBranchEquiv _ _ _ _).le⟩

/-- `closingNu` is geometrically $9$-quasiconformal from $\{w_0 > 0\}$ onto
$\mathbb{R}^3 \setminus \{y_0 \le 0,\; y_2 = 0\}$. -/
theorem isQuasiconformalMapOn_closingNu :
    IsQuasiconformalMapOn 9 closingNu
      {w : EuclideanSpace ℝ (Fin 3) | 0 < w 0}
      (univ \ {y : EuclideanSpace ℝ (Fin 3) | y 0 ≤ 0 ∧ y 2 = 0}) := by
  obtain ⟨hZm, hZ0, df, hdf⟩ := closingNu_fderiv_off_null
  have hU_open : IsOpen {w : EuclideanSpace ℝ (Fin 3) | 0 < w 0} :=
    isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous
  have hV_open : IsOpen (univ \ {y : EuclideanSpace ℝ (Fin 3) | y 0 ≤ 0 ∧ y 2 = 0}) :=
    isOpen_univ.sdiff ((isClosed_le (EuclideanSpace.proj 0).continuous continuous_const).inter
      (isClosed_eq (EuclideanSpace.proj 2).continuous continuous_const))
  have hinv_eq : EqOn (Function.invFunOn closingNu {w | 0 < w 0}) closingNuInv
      (univ \ {y : EuclideanSpace ℝ (Fin 3) | y 0 ≤ 0 ∧ y 2 = 0}) := fun y hy ↦
    bijOn_closingNu.injOn (bijOn_closingNu.surjOn.mapsTo_invFunOn hy) (closingNuInv_mapsTo hy)
      ((bijOn_closingNu.surjOn.rightInvOn_invFunOn hy).trans (closingNu_closingNuInv hy).symm)
  have hlip_inv : LocallyLipschitzOn
      (univ \ {y : EuclideanSpace ℝ (Fin 3) | y 0 ≤ 0 ∧ y 2 = 0})
      (Function.invFunOn closingNu {w | 0 < w 0}) := by
    intro y hy
    obtain ⟨K, t, ht, hK⟩ := locallyLipschitzOn_closingNuInv hy
    rw [hV_open.nhdsWithin_eq hy] at ht
    obtain ⟨W, hWt, hW_open, hyW⟩ := _root_.mem_nhds_iff.mp ht
    refine ⟨K, W ∩ (univ \ {y | y 0 ≤ 0 ∧ y 2 = 0}),
      nhdsWithin_le_nhds ((hW_open.inter hV_open).mem_nhds ⟨hyW, hy⟩), ?_⟩
    rw [lipschitzOnWith_iff_dist_le_mul]; intro a ha b hb
    rw [hinv_eq ha.2, hinv_eq hb.2]
    exact (lipschitzOnWith_iff_dist_le_mul.mp (hK.mono (inter_subset_left.trans hWt))) a ha b hb
  exact isQuasiconformalMapOn_of_locallyLipschitz_off_null (by norm_num : 0 < 3) hU_open hV_open
    bijOn_closingNu (locallyLipschitzOn_closingNu.mono fun _ (h : 0 < _) ↦ le_of_lt h) hlip_inv
    hZm hZ0 (fun w hw ↦ (hdf w hw).1) (by norm_num) (fun w hw ↦ (hdf w hw).2.2.1)
    (fun w hw ↦ (hdf w hw).2.2.2.trans (by norm_num))

/-- `closingNu` is analytically $(9, 3)$-quasiregular on $\{w_0 > 0\}$. -/
theorem isQuasiregularOn_closingNu :
    IsQuasiregularOn 9 3 closingNu {w : EuclideanSpace ℝ (Fin 3) | 0 < w 0} := by
  obtain ⟨_, hZ0, df, hdf⟩ := closingNu_fderiv_off_null
  exact isQuasiregularOn_of_locallyLipschitzOn_off_null_equiv (by norm_num) (by norm_num)
    (isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous)
    (locallyLipschitzOn_closingNu.mono fun _ (h : 0 < _) ↦ le_of_lt h) hZ0
    fun w hw ↦ ⟨df w, hdf w hw⟩

end ClosingNu

end Papers.arxiv_2411_10190
