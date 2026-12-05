module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Taha Shah, Gourab Ghatak, Shobha
   Sundar Ram, "Fine Grained Analysis and Optimization of Large Scale Automotive Radar
   Networks", arXiv:2412.00441 (v1), https://arxiv.org/abs/2412.00441. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Integral.BuffonNeedle
public import PaperLib.Geometry.Integral.DirectionalProjection

/-!
# Automotive Radar Network Geometry and Mutual Interference

This module formalizes the planar street-line parameterization, directional radar sectors, mutual
interference predicate, and interfering vehicle distance geometry from Shah, Ghatak, and Ram,
*"Fine Grained Analysis and Optimization of Large Scale Automotive Radar Networks"*
(`arXiv:2412.00441v1`), Sections 2.1, 2.2, and 2.4, in Lean with standard axioms.

## Main declarations

- **Oriented street lines**: `mem_carrier_needleOrientedLine_iff`,
  `param_needleOrientedLine_apply` bridging `needleOrientedLine θ r` to the Euclidean line
  $x \cos\theta + y \sin\theta = r$ and its arc-length parameterization.
- **Radar sectors & mutual interference**: `radarSectorPlus`, `radarSectorMinus`,
  `mem_radarSectorPlus_iff_div`, `disjoint_radarSectorPlus_radarSectorMinus`, Euclidean
  translation/isometry equivariance, `isMutuallyInterfering`, `isMutuallyInterfering_symm`, and
  `isMutuallyInterfering_iff_indicator_eq_one`.
- **Interfering distance geometry**: `yAxisIntercept`, `intersectionOffset`,
  `linePointAtOffset`, `interferingDistance`, `mem_carrier_linePointAtOffset`, and
  `dist_linePointAtOffset_ego_eq`.

## Source correspondence

- `main.tex` (`arXiv:2412.00441v1`):
  - Section 2.1 (`\label{sec:sys}`): `mem_carrier_needleOrientedLine_iff`,
    `param_needleOrientedLine_apply`.
  - Section 2.2, Definition 1 (`\label{def:def_1}`): `radarSectorPlus`, `radarSectorMinus`,
    `mem_radarSectorPlus_iff_div`, `disjoint_radarSectorPlus_radarSectorMinus`, and Euclidean
    equivariance lemmas.
  - Section 2.2, Definition 2 (`\label{def:def_2}`): `isMutuallyInterfering`,
    `isMutuallyInterfering_symm`, `isMutuallyInterfering_iff_indicator_eq_one`.
  - Section 2.4 (`eq:eq_w_p`): `yAxisIntercept`, `intersectionOffset`, `linePointAtOffset`,
    `interferingDistance`, `mem_carrier_linePointAtOffset`, `dist_linePointAtOffset_ego_eq`.
-/

public section

namespace Papers.arxiv_2412_00441

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

section OrientedStreetLines

/-- Coordinate equation for `needleOrientedLine θ r`: a point `p : EuclideanSpace ℝ (Fin 2)`
lies on `(needleOrientedLine θ r).carrier` if and only if
`p 0 * Real.cos θ + p 1 * Real.sin θ = r`. -/
@[simp, grind =]
theorem mem_carrier_needleOrientedLine_iff {θ r : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ (needleOrientedLine θ r).carrier ↔ p 0 * Real.cos θ + p 1 * Real.sin θ = r := by
  rw [carrier_needleOrientedLine]
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa [mem_orthNeedleLine_iff, lineProjCoord_def] using hz
  · intro hp
    refine ⟨complexEuclideanEquiv.symm p, ?_, complexEuclideanEquiv.apply_symm_apply p⟩
    simpa [mem_orthNeedleLine_iff, lineProjCoord_def] using hp

/-- Coordinate expansion of the arc-length parameterization `(needleOrientedLine θ r).param s`. -/
@[grind =]
theorem param_needleOrientedLine_apply (θ r s : ℝ) :
    (needleOrientedLine θ r).param s =
      !₂[r * Real.cos θ - s * Real.sin θ, r * Real.sin θ + s * Real.cos θ] := by
  ext i
  fin_cases i <;>
    simp [OrientedLine.param_apply, orthBase_needleOrientedLine, dir_needleOrientedLine,
      polarUnitVec_def, polarOrthVec_def, sub_eq_add_neg]

end OrientedStreetLines

section RadarSectors

/-- Forward radar sector $\mathcal{R}^{+}_{x, a}(\Omega, R)$ centered at `x` with unit boresight
`a`, half-beamwidth `Ω`, and operational range `R` (Definition 1, `\label{def:def_1}`). -/
def radarSectorPlus (x a : EuclideanSpace ℝ (Fin 2)) (Ω R : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p ≠ x ∧ ⟪p - x, a⟫ > Real.cos Ω * ‖p - x‖ ∧ ‖p - x‖ ≤ R}

/-- Defining set-builder expression for `radarSectorPlus`. -/
lemma radarSectorPlus_def (x a : EuclideanSpace ℝ (Fin 2)) (Ω R : ℝ) :
    radarSectorPlus x a Ω R =
      {p | p ≠ x ∧ ⟪p - x, a⟫ > Real.cos Ω * ‖p - x‖ ∧ ‖p - x‖ ≤ R} := (rfl)

/-- Membership characterization for `radarSectorPlus`. -/
@[simp, grind =]
theorem mem_radarSectorPlus_iff {x a p : EuclideanSpace ℝ (Fin 2)} {Ω R : ℝ} :
    p ∈ radarSectorPlus x a Ω R ↔
      p ≠ x ∧ ⟪p - x, a⟫ > Real.cos Ω * ‖p - x‖ ∧ ‖p - x‖ ≤ R := Iff.rfl

/-- Rear radar sector $\mathcal{R}^{-}_{x, a}(\Omega, R) = \mathcal{R}^{+}_{x, -a}(\Omega, R)$
(Definition 1). -/
def radarSectorMinus (x a : EuclideanSpace ℝ (Fin 2)) (Ω R : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  radarSectorPlus x (-a) Ω R

/-- Defining equation for `radarSectorMinus`. -/
lemma radarSectorMinus_def (x a : EuclideanSpace ℝ (Fin 2)) (Ω R : ℝ) :
    radarSectorMinus x a Ω R = radarSectorPlus x (-a) Ω R := (rfl)

/-- Membership characterization for `radarSectorMinus`. -/
@[simp, grind =]
theorem mem_radarSectorMinus_iff {x a p : EuclideanSpace ℝ (Fin 2)} {Ω R : ℝ} :
    p ∈ radarSectorMinus x a Ω R ↔
      p ≠ x ∧ -⟪p - x, a⟫ > Real.cos Ω * ‖p - x‖ ∧ ‖p - x‖ ≤ R := by
  simp [radarSectorMinus_def, inner_neg_right]

/-- Ratio characterization of `radarSectorPlus` for `p ≠ x`, matching `\label{def:def_1}`. -/
theorem mem_radarSectorPlus_iff_div {x a p : EuclideanSpace ℝ (Fin 2)} {Ω R : ℝ}
    (hpx : p ≠ x) :
    p ∈ radarSectorPlus x a Ω R ↔
      ⟪p - x, a⟫ / ‖p - x‖ > Real.cos Ω ∧ ‖p - x‖ ≤ R := by
  have hnorm : 0 < ‖p - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpx)
  rw [mem_radarSectorPlus_iff, gt_iff_lt, gt_iff_lt, (lt_div_iff₀ hnorm).symm]
  exact and_iff_right hpx

/-- For `Real.cos Ω ≥ 0` (in particular, half-beamwidth `0 ≤ Ω ≤ π / 2`), the forward and rear
radar sectors `radarSectorPlus x a Ω R` and `radarSectorMinus x a Ω R` are disjoint. -/
theorem disjoint_radarSectorPlus_radarSectorMinus {x a : EuclideanSpace ℝ (Fin 2)} {Ω R : ℝ}
    (hcos : 0 ≤ Real.cos Ω) :
    Disjoint (radarSectorPlus x a Ω R) (radarSectorMinus x a Ω R) := by
  rw [Set.disjoint_left]
  intro p hpPlus hpMinus
  rw [mem_radarSectorPlus_iff] at hpPlus
  rw [mem_radarSectorMinus_iff] at hpMinus
  have hnonneg : 0 ≤ Real.cos Ω * ‖p - x‖ := mul_nonneg hcos (norm_nonneg _)
  linarith [hpPlus.2.1, hpMinus.2.1]

/-- Translation equivariance of `radarSectorPlus`. -/
@[grind =]
theorem mem_radarSectorPlus_translate_iff {x a p v : EuclideanSpace ℝ (Fin 2)} {Ω R : ℝ} :
    p + v ∈ radarSectorPlus (x + v) a Ω R ↔ p ∈ radarSectorPlus x a Ω R := by
  simp [mem_radarSectorPlus_iff, add_sub_add_right_eq_sub]

/-- Translation image formula for `radarSectorPlus`. -/
theorem radarSectorPlus_translate (x a v : EuclideanSpace ℝ (Fin 2)) (Ω R : ℝ) :
    radarSectorPlus (x + v) a Ω R = (· + v) '' radarSectorPlus x a Ω R := by
  ext q
  simp only [Set.mem_image]
  refine ⟨fun hq ↦ ⟨q - v, ?_, sub_add_cancel q v⟩, ?_⟩
  · have hsub : q - v - x = q - (x + v) := by rw [sub_sub, add_comm v x]
    have hne : q - v ≠ x ↔ q ≠ x + v := by rw [ne_eq, ne_eq, sub_eq_iff_eq_add]
    rw [mem_radarSectorPlus_iff, hsub, hne]
    exact hq
  · rintro ⟨p, hp, rfl⟩
    exact mem_radarSectorPlus_translate_iff.mpr hp

/-- Translation equivariance of `radarSectorMinus`. -/
@[grind =]
theorem mem_radarSectorMinus_translate_iff {x a p v : EuclideanSpace ℝ (Fin 2)} {Ω R : ℝ} :
    p + v ∈ radarSectorMinus (x + v) a Ω R ↔ p ∈ radarSectorMinus x a Ω R :=
  mem_radarSectorPlus_translate_iff

/-- Translation image formula for `radarSectorMinus`. -/
theorem radarSectorMinus_translate (x a v : EuclideanSpace ℝ (Fin 2)) (Ω R : ℝ) :
    radarSectorMinus (x + v) a Ω R = (· + v) '' radarSectorMinus x a Ω R :=
  radarSectorPlus_translate x (-a) v Ω R

/-- Linear isometry equivariance of `radarSectorPlus`. -/
@[grind =]
theorem mem_radarSectorPlus_linearIsometryEquiv_iff
    (U : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    {x a p : EuclideanSpace ℝ (Fin 2)} {Ω R : ℝ} :
    U p ∈ radarSectorPlus (U x) (U a) Ω R ↔ p ∈ radarSectorPlus x a Ω R := by
  simp [mem_radarSectorPlus_iff, ← map_sub, U.inner_map_map, U.norm_map]

/-- Linear isometry image formula for `radarSectorPlus`. -/
theorem radarSectorPlus_linearIsometryEquiv
    (U : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (x a : EuclideanSpace ℝ (Fin 2)) (Ω R : ℝ) :
    radarSectorPlus (U x) (U a) Ω R = U '' radarSectorPlus x a Ω R := by
  ext q
  simp only [Set.mem_image]
  refine ⟨fun hq ↦ ⟨U.symm q, ?_, U.apply_symm_apply q⟩, ?_⟩
  · simpa using (mem_radarSectorPlus_linearIsometryEquiv_iff U).mp (by simpa using hq)
  · rintro ⟨p, hp, rfl⟩
    exact (mem_radarSectorPlus_linearIsometryEquiv_iff U).mpr hp

/-- Linear isometry equivariance of `radarSectorMinus`. -/
@[grind =]
theorem mem_radarSectorMinus_linearIsometryEquiv_iff
    (U : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    {x a p : EuclideanSpace ℝ (Fin 2)} {Ω R : ℝ} :
    U p ∈ radarSectorMinus (U x) (U a) Ω R ↔ p ∈ radarSectorMinus x a Ω R := by
  simpa [radarSectorMinus_def, map_neg] using
    (mem_radarSectorPlus_linearIsometryEquiv_iff U (x := x) (a := -a) (p := p))

/-- Affine isometry (Euclidean rigid motion) equivariance of `radarSectorPlus`. -/
@[grind =]
theorem mem_radarSectorPlus_affineIsometryEquiv_iff
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    {x a p : EuclideanSpace ℝ (Fin 2)} {Ω R : ℝ} :
    f p ∈ radarSectorPlus (f x) (f.linear a) Ω R ↔ p ∈ radarSectorPlus x a Ω R := by
  have hsub : f p - f x = f.linearIsometryEquiv (p - x) := by
    simpa [vsub_eq_sub] using (f.map_vsub p x).symm
  change f p ≠ f x ∧ ⟪f p - f x, f.linearIsometryEquiv a⟫ > Real.cos Ω * ‖f p - f x‖ ∧
      ‖f p - f x‖ ≤ R ↔
    p ≠ x ∧ ⟪p - x, a⟫ > Real.cos Ω * ‖p - x‖ ∧ ‖p - x‖ ≤ R
  rw [hsub, f.injective.ne_iff, f.linearIsometryEquiv.inner_map_map,
    f.linearIsometryEquiv.norm_map]

/-- Affine isometry image formula for `radarSectorPlus`. -/
theorem radarSectorPlus_affineIsometryEquiv
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    (x a : EuclideanSpace ℝ (Fin 2)) (Ω R : ℝ) :
    radarSectorPlus (f x) (f.linear a) Ω R = f '' radarSectorPlus x a Ω R := by
  ext q
  simp only [Set.mem_image]
  refine ⟨fun hq ↦ ⟨f.symm q, ?_, f.apply_symm_apply q⟩, ?_⟩
  · simpa using (mem_radarSectorPlus_affineIsometryEquiv_iff f).mp (by simpa using hq)
  · rintro ⟨p, hp, rfl⟩
    exact (mem_radarSectorPlus_affineIsometryEquiv_iff f).mpr hp

/-- Affine isometry equivariance of `radarSectorMinus`. -/
@[grind =]
theorem mem_radarSectorMinus_affineIsometryEquiv_iff
    (f : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    {x a p : EuclideanSpace ℝ (Fin 2)} {Ω R : ℝ} :
    f p ∈ radarSectorMinus (f x) (f.linear a) Ω R ↔ p ∈ radarSectorMinus x a Ω R := by
  simpa [radarSectorMinus_def, map_neg] using
    (mem_radarSectorPlus_affineIsometryEquiv_iff f (x := x) (a := -a) (p := p))

/-- Every `radarSectorPlus x a Ω R` is Borel measurable in `EuclideanSpace ℝ (Fin 2)`. -/
theorem measurableSet_radarSectorPlus (x a : EuclideanSpace ℝ (Fin 2)) (Ω R : ℝ) :
    MeasurableSet (radarSectorPlus x a Ω R) := by
  have heq : radarSectorPlus x a Ω R =
      {p | p ≠ x} ∩ {p | Real.cos Ω * ‖p - x‖ < ⟪p - x, a⟫} ∩ Metric.closedBall x R := by
    ext p
    simp [radarSectorPlus_def, Metric.mem_closedBall, dist_eq_norm, and_assoc]
  rw [heq]
  refine ((isOpen_ne.measurableSet).inter ?_).inter Metric.isClosed_closedBall.measurableSet
  exact (isOpen_lt (continuous_const.mul (continuous_id.sub continuous_const).norm)
    (Continuous.inner (continuous_id.sub continuous_const) continuous_const)).measurableSet

/-- Every `radarSectorMinus x a Ω R` is Borel measurable in `EuclideanSpace ℝ (Fin 2)`. -/
theorem measurableSet_radarSectorMinus (x a : EuclideanSpace ℝ (Fin 2)) (Ω R : ℝ) :
    MeasurableSet (radarSectorMinus x a Ω R) :=
  measurableSet_radarSectorPlus x (-a) Ω R

end RadarSectors

section MutualInterference

/-- Mutual interference predicate between an ego radar at `(egoPos, egoDir)` and another radar
at `(ptPos, ptDir)` with half-beamwidth `Ω` and range `R` (Definition 2, `\label{def:def_2}`). -/
def isMutuallyInterfering
    (egoPos egoDir ptPos ptDir : EuclideanSpace ℝ (Fin 2)) (Ω R : ℝ) : Prop :=
  (ptPos ∈ radarSectorPlus egoPos egoDir Ω R ∨ ptPos ∈ radarSectorMinus egoPos egoDir Ω R) ∧
    (egoPos ∈ radarSectorPlus ptPos ptDir Ω R ∨ egoPos ∈ radarSectorMinus ptPos ptDir Ω R)

/-- Defining conjunction for `isMutuallyInterfering`. -/
lemma isMutuallyInterfering_def
    (egoPos egoDir ptPos ptDir : EuclideanSpace ℝ (Fin 2)) (Ω R : ℝ) :
    isMutuallyInterfering egoPos egoDir ptPos ptDir Ω R ↔
      (ptPos ∈ radarSectorPlus egoPos egoDir Ω R ∨ ptPos ∈ radarSectorMinus egoPos egoDir Ω R) ∧
        (egoPos ∈ radarSectorPlus ptPos ptDir Ω R ∨ egoPos ∈ radarSectorMinus ptPos ptDir Ω R) :=
  Iff.rfl

/-- Mutual interference is symmetric between the ego radar and the interfering radar. -/
theorem isMutuallyInterfering_symm
    (egoPos egoDir ptPos ptDir : EuclideanSpace ℝ (Fin 2)) (Ω R : ℝ) :
    isMutuallyInterfering egoPos egoDir ptPos ptDir Ω R ↔
      isMutuallyInterfering ptPos ptDir egoPos egoDir Ω R :=
  and_comm

private lemma indicator_union_add_eq_one_iff {α : Type*} {A B : Set α} (hAB : Disjoint A B)
    (x : α) :
    A.indicator (1 : α → ℝ) x + B.indicator (1 : α → ℝ) x = 1 ↔ x ∈ A ∨ x ∈ B := by
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B
  · exact False.elim ((Set.disjoint_left.mp hAB) hxA hxB)
  · simp [hxA, hxB]
  · simp [hxA, hxB]
  · simp [hxA, hxB]

private lemma indicator_union_add_eq_zero_iff {α : Type*} {A B : Set α} (hAB : Disjoint A B)
    (x : α) :
    A.indicator (1 : α → ℝ) x + B.indicator (1 : α → ℝ) x = 0 ↔ ¬(x ∈ A ∨ x ∈ B) := by
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B
  · exact False.elim ((Set.disjoint_left.mp hAB) hxA hxB)
  · simp [hxA, hxB]
  · simp [hxA, hxB]
  · simp [hxA, hxB]

/-- Indicator product characterization of `isMutuallyInterfering` for `0 ≤ Real.cos Ω`,
matching Definition 2 (`\label{def:def_2}`). -/
theorem isMutuallyInterfering_iff_indicator_eq_one
    {egoPos egoDir ptPos ptDir : EuclideanSpace ℝ (Fin 2)} {Ω R : ℝ}
    (hcos : 0 ≤ Real.cos Ω) :
    ((radarSectorPlus egoPos egoDir Ω R).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) ptPos +
        (radarSectorMinus egoPos egoDir Ω R).indicator
          (1 : EuclideanSpace ℝ (Fin 2) → ℝ) ptPos) *
      ((radarSectorPlus ptPos ptDir Ω R).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) egoPos +
        (radarSectorMinus ptPos ptDir Ω R).indicator
          (1 : EuclideanSpace ℝ (Fin 2) → ℝ) egoPos) = 1 ↔
      isMutuallyInterfering egoPos egoDir ptPos ptDir Ω R := by
  have hd1 := disjoint_radarSectorPlus_radarSectorMinus (x := egoPos) (a := egoDir) (R := R) hcos
  have hd2 := disjoint_radarSectorPlus_radarSectorMinus (x := ptPos) (a := ptDir) (R := R) hcos
  by_cases h1 : ptPos ∈ radarSectorPlus egoPos egoDir Ω R ∨
      ptPos ∈ radarSectorMinus egoPos egoDir Ω R <;>
    by_cases h2 : egoPos ∈ radarSectorPlus ptPos ptDir Ω R ∨
      egoPos ∈ radarSectorMinus ptPos ptDir Ω R
  · have hs1 := (indicator_union_add_eq_one_iff hd1 ptPos).mpr h1
    have hs2 := (indicator_union_add_eq_one_iff hd2 egoPos).mpr h2
    rw [hs1, hs2, mul_one, isMutuallyInterfering_def]
    exact iff_of_true rfl ⟨h1, h2⟩
  · have hs2 := (indicator_union_add_eq_zero_iff hd2 egoPos).mpr h2
    rw [hs2, mul_zero, isMutuallyInterfering_def]
    exact iff_of_false zero_ne_one (fun h ↦ h2 h.2)
  · have hs1 := (indicator_union_add_eq_zero_iff hd1 ptPos).mpr h1
    rw [hs1, zero_mul, isMutuallyInterfering_def]
    exact iff_of_false zero_ne_one (fun h ↦ h1 h.1)
  · have hs1 := (indicator_union_add_eq_zero_iff hd1 ptPos).mpr h1
    rw [hs1, zero_mul, isMutuallyInterfering_def]
    exact iff_of_false zero_ne_one (fun h ↦ h1 h.1)

end MutualInterference

section InterferingDistanceGeometry

/-- The $y$-axis intercept $u = r / \sin\theta$ of the line $x\cos\theta + y\sin\theta = r$
(Section 2.4). -/
noncomputable def yAxisIntercept (θ r : ℝ) : ℝ := r / Real.sin θ

/-- Defining formula for `yAxisIntercept`. -/
lemma yAxisIntercept_def (θ r : ℝ) : yAxisIntercept θ r = r / Real.sin θ := (rfl)

/-- Signed offset $d = u - r_0 = r / \sin\theta - r_0$ from the ego radar at $(0, r_0)$ to the
$y$-axis intercept $(0, u)$ of the line $(\theta, r)$ (Section 2.4). -/
noncomputable def intersectionOffset (θ r r₀ : ℝ) : ℝ := yAxisIntercept θ r - r₀

/-- Defining formula for `intersectionOffset`. -/
lemma intersectionOffset_def (θ r r₀ : ℝ) :
    intersectionOffset θ r r₀ = yAxisIntercept θ r - r₀ := (rfl)

/-- Point on `needleOrientedLine θ r` at signed upward arc-length `v` from `(0, r / Real.sin θ)`
(Section 2.4). -/
noncomputable def linePointAtOffset (θ r v : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[if 0 ≤ Real.cos θ then -v * Real.sin θ else v * Real.sin θ,
     yAxisIntercept θ r + v * |Real.cos θ|]

/-- Defining coordinate formula for `linePointAtOffset`. -/
lemma linePointAtOffset_def (θ r v : ℝ) :
    linePointAtOffset θ r v =
      !₂[if 0 ≤ Real.cos θ then -v * Real.sin θ else v * Real.sin θ,
         yAxisIntercept θ r + v * |Real.cos θ|] := (rfl)

@[simp, grind =]
lemma linePointAtOffset_apply_zero (θ r v : ℝ) :
    linePointAtOffset θ r v 0 = if 0 ≤ Real.cos θ then -v * Real.sin θ else v * Real.sin θ := (rfl)

@[simp, grind =]
lemma linePointAtOffset_apply_one (θ r v : ℝ) :
    linePointAtOffset θ r v 1 = yAxisIntercept θ r + v * |Real.cos θ| := (rfl)

/-- Euclidean distance $w_{k, i}$ from the ego radar at $(0, r_0)$ to an interfering radar on line
$L_i$ at signed offset $v$ (Section 2.4, `eq:eq_w_p`). -/
noncomputable def interferingDistance (i : ℕ) (θ r r₀ v : ℝ) : ℝ :=
  if i = 0 then |v|
  else √((intersectionOffset θ r r₀ + v * |Real.cos θ|) ^ 2 + (v * Real.sin θ) ^ 2)

/-- Defining formula for `interferingDistance`. -/
lemma interferingDistance_def (i : ℕ) (θ r r₀ v : ℝ) :
    interferingDistance i θ r r₀ v =
      if i = 0 then |v|
      else √((intersectionOffset θ r r₀ + v * |Real.cos θ|) ^ 2 + (v * Real.sin θ) ^ 2) := (rfl)

/-- When `Real.sin θ ≠ 0`, `linePointAtOffset θ r v` lies on `(needleOrientedLine θ r).carrier`. -/
theorem mem_carrier_linePointAtOffset {θ r v : ℝ} (hsin : Real.sin θ ≠ 0) :
    linePointAtOffset θ r v ∈ (needleOrientedLine θ r).carrier := by
  rw [mem_carrier_needleOrientedLine_iff, linePointAtOffset_apply_zero,
    linePointAtOffset_apply_one, yAxisIntercept_def]
  split_ifs with hcos
  · rw [abs_of_nonneg hcos]
    field_simp [hsin]
    ring
  · rw [abs_of_neg (not_le.mp hcos)]
    field_simp [hsin]
    ring

/-- For `Real.sin θ ≠ 0` and `i ≠ 0`, the Euclidean distance from `linePointAtOffset θ r v` to
the ego radar at `!₂[0, r₀]` equals `interferingDistance i θ r r₀ v` (`eq:eq_w_p`). -/
theorem dist_linePointAtOffset_ego_eq {i : ℕ} (hi : i ≠ 0) {θ r r₀ v : ℝ}
    (_hsin : Real.sin θ ≠ 0) :
    dist (linePointAtOffset θ r v) !₂[0, r₀] = interferingDistance i θ r r₀ v := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, interferingDistance_def]
  split_ifs with h
  · exact False.elim (hi h)
  · simp only [Real.dist_eq, linePointAtOffset_apply_zero, linePointAtOffset_apply_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, intersectionOffset_def, sq_abs]
    have hxsq : (if 0 ≤ Real.cos θ then -v * Real.sin θ else v * Real.sin θ) ^ 2 =
        (v * Real.sin θ) ^ 2 := by
      split_ifs <;> ring
    rw [hxsq, add_comm]
    congr 1
    ring

end InterferingDistanceGeometry

end Papers.arxiv_2412_00441

end
