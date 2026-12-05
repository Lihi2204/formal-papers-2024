module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Roche-Newton, "A Lower Bound for the
   Number of Pinned Angles Determined by a Cartesian Product Set", arXiv:2406.06206,
   https://arxiv.org/abs/2406.06206, DOI: https://doi.org/10.1007/s00493-025-00135-5. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PlanarIncidence.RichLines
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2406_06206.Defs

/-!
# Arctan Angle Formula, Logarithmic Bridge, and Pencil-to-Angle Bounds

Arithmetic-geometric bridge lemmas and concrete planar angle witnesses formalized under standard
Lean axioms for Oliver Roche-Newton, *"A Lower Bound for the Number of Pinned Angles Determined by
a Cartesian Product Set"*, `arXiv:2406.06206v1` (`main.tex`):

1. **Right-half-plane `arctan` angle formula and slope-difference bounds**
   (`angle_euclideanPair_eq_abs_arctan_sub_arctan`, `card_sub_arctan_div_le_pinnedAngleSet`,
   `card_sub_arctan_div_le_angleSet`, `card_image_arctan_div_eq`): expresses the unoriented
   Euclidean angle at `(a, b)` between points strictly to the right of `a` as the absolute
   difference of their `arctan` slopes, and bounds the cardinality of the slope-difference set
   `T - T` above by `2 * (pinnedAngleSet (B × B) (a, b)).card + 1`.
2. **Logarithmic difference-set bridge** (`image_arctan_div_eq_image_arctan_exp_sub`): when `B₂`
   lies strictly above both `a` and `b`, the shifted logarithmic images `X = log(B₂ - b)` and
   `Y = log(B₂ - a)` preserve `#B₂` and identify the `arctan` slope set over `B₂ × B₂` with the
   `arctan ∘ exp` image of `X - Y`.
3. **Planar pencil-to-angle and off-line collinearity bounds**
   (`card_planarPencilLines_le_two_mul_card_pinnedAngleSet_add_one`,
   `card_le_two_mul_card_pinnedAngleSet_add_one_of_notMem_affineSpan`): bounds the size of the
   point pencil `AffineSubspace.planarPencilLines q S` and of any subset `T ⊆ S` whose affine span
   avoids `q` by `2 * (pinnedAngleSet S q).card + 1`.
4. **Non-collinear and collinear planar witnesses** (`rightIsoscelesWitness`,
   `collinearTripleWitness`): explicit three-point witnesses computing exact pinned and unpinned
   angle sets `{π / 4, π / 2}` and `{0, π}`.

## Main declarations

- **Arctan angle formula and logarithmic bridge**: `angle_euclideanPair_eq_abs_arctan_sub_arctan`,
  `card_sub_arctan_div_le_pinnedAngleSet`, `card_sub_arctan_div_le_angleSet`,
  `card_image_arctan_div_eq`, `image_arctan_div_eq_image_arctan_exp_sub`.
- **Pencil-to-angle and off-line bounds**:
  `card_planarPencilLines_le_two_mul_card_pinnedAngleSet_add_one`,
  `card_le_two_mul_card_pinnedAngleSet_add_one_of_notMem_affineSpan`.
- **Planar witnesses**: `rightIsoscelesWitness`, `rightIsoscelesWitness_def`,
  `card_rightIsoscelesWitness`, `pinnedAngleSet_rightIsoscelesWitness_origin`,
  `angleSet_rightIsoscelesWitness`, `card_angleSet_rightIsoscelesWitness`,
  `not_collinear_rightIsoscelesWitness`, `collinearTripleWitness`, `collinearTripleWitness_def`,
  `card_collinearTripleWitness`, `collinear_collinearTripleWitness`,
  `angleSet_collinearTripleWitness`, `card_angleSet_collinearTripleWitness`.

## Source correspondence

Corresponds to `arXiv:2406.06206v1` (`main.tex`):
- Section 1 (`lines 67–72`, off-line collinearity and direction-pencil angle bounds in the proof
  of Eq. (1), together with three-point collinear and non-collinear examples):
  `card_planarPencilLines_le_two_mul_card_pinnedAngleSet_add_one`,
  `card_le_two_mul_card_pinnedAngleSet_add_one_of_notMem_affineSpan`,
  `rightIsoscelesWitness`, `collinearTripleWitness`.
- Section 3 (`lines 351–366`, right-half-plane `arctan` angle formula, Eq. (6) comparison
  between `T - T` and pinned angles, and positive logarithmic sets $X = \log(B_2 - b)$,
  $Y = \log(B_2 - a)$): `angle_euclideanPair_eq_abs_arctan_sub_arctan`,
  `card_sub_arctan_div_le_pinnedAngleSet`, `card_sub_arctan_div_le_angleSet`,
  `card_image_arctan_div_eq`, `image_arctan_div_eq_image_arctan_exp_sub`.
-/

public section

namespace Papers.arxiv_2406_06206

open EuclideanGeometry Finset AffineSubspace
open scoped Pointwise RealInnerProductSpace

/-! ### 1. Right-Half-Plane Arctan Formula and Logarithmic Difference-Set Bridge -/

/-- For points `p = (x, y)` and `r = (x', y')` strictly to the right of `q = (a, b)` (`a < x` and
`a < x'`), the unoriented Euclidean angle `EuclideanGeometry.angle p q r` equals the absolute
difference of their `arctan` slopes from `q`. -/
theorem angle_euclideanPair_eq_abs_arctan_sub_arctan
    {a b x y x' y' : ℝ} (hx : a < x) (hx' : a < x') :
    EuclideanGeometry.angle (euclideanPair x y) (euclideanPair a b) (euclideanPair x' y') =
      |Real.arctan ((y - b) / (x - a)) - Real.arctan ((y' - b) / (x' - a))| := by
  let dx := x - a
  let dy := y - b
  let dx' := x' - a
  let dy' := y' - b
  have hdx : 0 < dx := sub_pos.mpr hx
  have hdx' : 0 < dx' := sub_pos.mpr hx'
  let θ₁ := Real.arctan (dy / dx)
  let θ₂ := Real.arctan (dy' / dx')
  let u₁ := euclideanPair (Real.cos θ₁) (Real.sin θ₁)
  let u₂ := euclideanPair (Real.cos θ₂) (Real.sin θ₂)
  have hc₁ : 0 < Real.cos θ₁ := Real.cos_arctan_pos _
  have hc₂ : 0 < Real.cos θ₂ := Real.cos_arctan_pos _
  have hr₁ : 0 < dx / Real.cos θ₁ := div_pos hdx hc₁
  have hr₂ : 0 < dx' / Real.cos θ₂ := div_pos hdx' hc₂
  have hu₁ : (dx / Real.cos θ₁) • u₁ = euclideanPair dx dy := by
    rw [euclideanPair_smul, div_mul_cancel₀ dx hc₁.ne']
    congr 1
    rw [div_mul_eq_mul_div, mul_div_assoc, ← Real.tan_eq_sin_div_cos,
      Real.tan_arctan, mul_div_cancel₀ dy hdx.ne']
  have hu₂ : (dx' / Real.cos θ₂) • u₂ = euclideanPair dx' dy' := by
    rw [euclideanPair_smul, div_mul_cancel₀ dx' hc₂.ne']
    congr 1
    rw [div_mul_eq_mul_div, mul_div_assoc, ← Real.tan_eq_sin_div_cos,
      Real.tan_arctan, mul_div_cancel₀ dy' hdx'.ne']
  rw [EuclideanGeometry.angle, euclideanPair_vsub, euclideanPair_vsub]
  change InnerProductGeometry.angle (euclideanPair dx dy) (euclideanPair dx' dy') = |θ₁ - θ₂|
  rw [← hu₁, ← hu₂, InnerProductGeometry.angle_smul_left_of_pos _ _ hr₁,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hr₂, InnerProductGeometry.angle,
    inner_euclideanPair, norm_euclideanPair, norm_euclideanPair,
    Real.cos_sq_add_sin_sq, Real.cos_sq_add_sin_sq, Real.sqrt_one, mul_one, div_one,
    ← Real.cos_sub, ← Real.cos_abs]
  have hmem₁ := Real.arctan_mem_Ioo (dy / dx)
  have hmem₂ := Real.arctan_mem_Ioo (dy' / dx')
  have habs_le : |θ₁ - θ₂| ≤ Real.pi :=
    abs_le.mpr ⟨by linarith [hmem₁.1, hmem₂.2], by linarith [hmem₁.2, hmem₂.1]⟩
  exact Real.arccos_cos (abs_nonneg _) habs_le

/-- If `B₂ ⊆ B` lies strictly to the right of `a`, then the difference set `T - T` of `arctan`
slopes from `(a, b)` to `B₂ × B₂` has cardinality at most
`2 * (pinnedAngleSet (euclideanProd B B) (euclideanPair a b)).card + 1`. -/
theorem card_sub_arctan_div_le_pinnedAngleSet
    {B₂ B : Finset ℝ} (hB₂ : B₂ ⊆ B) {a : ℝ} (ha : ∀ x ∈ B₂, a < x) (b : ℝ) :
    let T := (B₂ ×ˢ B₂).image fun xy ↦ Real.arctan ((xy.2 - b) / (xy.1 - a))
    (T - T).card ≤
      2 * (pinnedAngleSet (euclideanProd B B) (euclideanPair a b)).card + 1 := by
  intro T
  set q := euclideanPair a b
  set A_pin := pinnedAngleSet (euclideanProd B B) q
  set S₀ := (T - T).erase 0 with hS₀_def
  have hcard_erase : (T - T).card ≤ S₀.card + 1 := by
    by_cases h0 : (0 : ℝ) ∈ T - T
    · exact le_of_eq (Finset.card_erase_add_one h0).symm
    · rw [hS₀_def, Finset.erase_eq_of_notMem h0]
      omega
  have hmaps : ∀ δ ∈ S₀, |δ| ∈ A_pin := by
    intro δ hδ
    rcases Finset.mem_erase.mp hδ with ⟨hδ0, hδ_sub⟩
    rcases Finset.mem_sub.mp hδ_sub with ⟨t₁, ht₁, t₂, ht₂, rfl⟩
    have ht_ne : t₁ ≠ t₂ := sub_ne_zero.mp hδ0
    rcases Finset.mem_image.mp ht₁ with ⟨⟨x, y⟩, hxy, rfl⟩
    rcases Finset.mem_image.mp ht₂ with ⟨⟨x', y'⟩, hxy', rfl⟩
    rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
    rcases Finset.mem_product.mp hxy' with ⟨hx', hy'⟩
    have hp_mem : euclideanPair x y ∈ euclideanProd B B :=
      euclideanPair_mem_euclideanProd.mpr ⟨hB₂ hx, hB₂ hy⟩
    have hr_mem : euclideanPair x' y' ∈ euclideanProd B B :=
      euclideanPair_mem_euclideanProd.mpr ⟨hB₂ hx', hB₂ hy'⟩
    have hp_ne_q : euclideanPair x y ≠ q := fun hEq ↦
      (ha x hx).ne' (euclideanPair_inj.mp hEq).1
    have hr_ne_q : euclideanPair x' y' ≠ q := fun hEq ↦
      (ha x' hx').ne' (euclideanPair_inj.mp hEq).1
    have hp_ne_r : euclideanPair x y ≠ euclideanPair x' y' := fun hEq ↦ by
      rcases euclideanPair_inj.mp hEq with ⟨rfl, rfl⟩
      exact ht_ne rfl
    rw [← angle_euclideanPair_eq_abs_arctan_sub_arctan (ha x hx) (ha x' hx')]
    exact angle_mem_pinnedAngleSet hp_mem hr_mem hp_ne_q hr_ne_q hp_ne_r
  have hfib : ∀ θ ∈ A_pin, (S₀.filter fun δ ↦ |δ| = θ).card ≤ 2 := by
    intro θ _
    have hsub : S₀.filter (fun δ ↦ |δ| = θ) ⊆ ({θ, -θ} : Finset ℝ) := by
      intro δ hδ
      have hEq : |δ| = θ := (Finset.mem_filter.mp hδ).2
      have hθ0 : 0 ≤ θ := hEq ▸ abs_nonneg δ
      rcases (abs_eq hθ0).mp hEq with rfl | rfl <;> simp
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le θ {-θ})
  have hS₀_le : S₀.card ≤ 2 * A_pin.card :=
    Finset.card_le_mul_card_image_of_maps_to hmaps 2 hfib
  omega

/-- For order-separated subsets `B₁, B₂ ⊆ B` and `(a, b) ∈ B₁ × B₁`, the vertex
`euclideanPair a b` belongs to `euclideanProd B B` and the `arctan` slope-difference set `T - T`
is bounded above in cardinality by both
`2 * (pinnedAngleSet (euclideanProd B B) (euclideanPair a b)).card + 1` and
`2 * (angleSet (euclideanProd B B)).card + 1`. -/
theorem card_sub_arctan_div_le_angleSet
    {B₁ B₂ B : Finset ℝ} (hB₁ : B₁ ⊆ B) (hB₂ : B₂ ⊆ B)
    (hlt : ∀ x ∈ B₁, ∀ y ∈ B₂, x < y) {a b : ℝ} (ha : a ∈ B₁) (hb : b ∈ B₁) :
    let T := (B₂ ×ˢ B₂).image fun xy ↦ Real.arctan ((xy.2 - b) / (xy.1 - a))
    euclideanPair a b ∈ euclideanProd B B ∧
      (T - T).card ≤
        2 * (pinnedAngleSet (euclideanProd B B) (euclideanPair a b)).card + 1 ∧
      (T - T).card ≤ 2 * (angleSet (euclideanProd B B)).card + 1 := by
  intro T
  have hq : euclideanPair a b ∈ euclideanProd B B :=
    euclideanPair_mem_euclideanProd.mpr ⟨hB₁ ha, hB₁ hb⟩
  have hpin : (T - T).card ≤
      2 * (pinnedAngleSet (euclideanProd B B) (euclideanPair a b)).card + 1 :=
    card_sub_arctan_div_le_pinnedAngleSet hB₂ (hlt a ha) b
  have hle : (pinnedAngleSet (euclideanProd B B) (euclideanPair a b)).card ≤
      (angleSet (euclideanProd B B)).card :=
    card_pinnedAngleSet_le_card_angleSet hq
  exact ⟨hq, hpin, by omega⟩

/-- Injectivity of `Real.arctan` preserves the cardinality of the slope set from `(a, b)` to
`B₂ × B₂`. -/
theorem card_image_arctan_div_eq (B₂ : Finset ℝ) (a b : ℝ) :
    ((B₂ ×ˢ B₂).image fun xy ↦ Real.arctan ((xy.2 - b) / (xy.1 - a))).card =
      ((B₂ ×ˢ B₂).image fun xy ↦ (xy.2 - b) / (xy.1 - a)).card := by
  have hcomp : ((B₂ ×ˢ B₂).image fun xy ↦ Real.arctan ((xy.2 - b) / (xy.1 - a))) =
      ((B₂ ×ˢ B₂).image fun xy ↦ (xy.2 - b) / (xy.1 - a)).image Real.arctan := by
    rw [Finset.image_image]
    rfl
  rw [hcomp, Finset.card_image_of_injective _ Real.arctan_injective]

/-- When `B₂` lies strictly above `a` and `b`, the shifted logarithmic sets
`X = B₂.image (fun y ↦ Real.log (y - b))` and `Y = B₂.image (fun x ↦ Real.log (x - a))` preserve
the cardinality of `B₂` and rewrite the `arctan` slope set over `B₂ × B₂` as
`(X - Y).image (fun u ↦ Real.arctan (Real.exp u))`. -/
theorem image_arctan_div_eq_image_arctan_exp_sub
    {B₂ : Finset ℝ} {a b : ℝ} (ha : ∀ x ∈ B₂, a < x) (hb : ∀ y ∈ B₂, b < y) :
    let X := B₂.image fun y ↦ Real.log (y - b)
    let Y := B₂.image fun x ↦ Real.log (x - a)
    X.card = B₂.card ∧ Y.card = B₂.card ∧
      ((B₂ ×ˢ B₂).image fun xy ↦ Real.arctan ((xy.2 - b) / (xy.1 - a))) =
        (X - Y).image fun u ↦ Real.arctan (Real.exp u) := by
  intro X Y
  have hinjX : Set.InjOn (fun y : ℝ ↦ Real.log (y - b)) (B₂ : Set ℝ) := by
    intro y₁ hy₁ y₂ hy₂ hlog
    have h₁ : 0 < y₁ - b := sub_pos.mpr (hb y₁ hy₁)
    have h₂ : 0 < y₂ - b := sub_pos.mpr (hb y₂ hy₂)
    have hexp := congrArg Real.exp hlog
    rw [Real.exp_log h₁, Real.exp_log h₂] at hexp
    linarith
  have hinjY : Set.InjOn (fun x : ℝ ↦ Real.log (x - a)) (B₂ : Set ℝ) := by
    intro x₁ hx₁ x₂ hx₂ hlog
    have h₁ : 0 < x₁ - a := sub_pos.mpr (ha x₁ hx₁)
    have h₂ : 0 < x₂ - a := sub_pos.mpr (ha x₂ hx₂)
    have hexp := congrArg Real.exp hlog
    rw [Real.exp_log h₁, Real.exp_log h₂] at hexp
    linarith
  refine ⟨Finset.card_image_of_injOn hinjX, Finset.card_image_of_injOn hinjY, ?_⟩
  ext w
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_sub, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩
    refine ⟨Real.log (y - b) - Real.log (x - a), ?_, ?_⟩
    · exact ⟨Real.log (y - b), Finset.mem_image_of_mem _ hy,
        Real.log (x - a), Finset.mem_image_of_mem _ hx, rfl⟩
    · rw [Real.exp_sub, Real.exp_log (sub_pos.mpr (hb y hy)),
        Real.exp_log (sub_pos.mpr (ha x hx))]
  · rintro ⟨u, ⟨u₁, hu₁, u₂, hu₂, rfl⟩, rfl⟩
    rcases Finset.mem_image.mp hu₁ with ⟨y, hy, rfl⟩
    rcases Finset.mem_image.mp hu₂ with ⟨x, hx, rfl⟩
    refine ⟨x, y, ⟨hx, hy⟩, ?_⟩
    rw [Real.exp_sub, Real.exp_log (sub_pos.mpr (hb y hy)),
      Real.exp_log (sub_pos.mpr (ha x hx))]

/-! ### 2. Planar Pencil-to-Angle Bounds and Non-Vacuity Witnesses -/

private lemma unit_eq_cos_smul_add_or_sub_sin_smul_perp
    {u₀ u : EuclideanSpace ℝ (Fin 2)} (hu₀ : ‖u₀‖ = 1) (hu : ‖u‖ = 1) :
    let w₀ := euclideanPair (-u₀ 1) (u₀ 0)
    let θ := InnerProductGeometry.angle u₀ u
    u = Real.cos θ • u₀ + Real.sin θ • w₀ ∨ u = Real.cos θ • u₀ - Real.sin θ • w₀ := by
  intro w₀ θ
  have hu₀_sq : u₀ 0 ^ 2 + u₀ 1 ^ 2 = 1 := by
    have h := norm_sq_euclideanPair (u₀ 0) (u₀ 1)
    rw [euclideanPair_eta, hu₀, one_pow] at h
    exact h.symm
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h := norm_sq_euclideanPair (u 0) (u 1)
    rw [euclideanPair_eta, hu, one_pow] at h
    exact h.symm
  have hcos : Real.cos θ = ⟪u₀, u⟫ := by
    rw [InnerProductGeometry.cos_angle, hu₀, hu, mul_one, div_one]
  have hinner_u₀ : ⟪u₀, u⟫ = u₀ 0 * u 0 + u₀ 1 * u 1 := by
    conv_lhs => rw [← euclideanPair_eta u₀, ← euclideanPair_eta u]
    exact inner_euclideanPair _ _ _ _
  have hinner_w₀ : ⟪w₀, u⟫ = -u₀ 1 * u 0 + u₀ 0 * u 1 := by
    conv_lhs => rw [← euclideanPair_eta u]
    exact inner_euclideanPair _ _ _ _
  have hpyth : ⟪u₀, u⟫ ^ 2 + ⟪w₀, u⟫ ^ 2 = 1 := by
    rw [hinner_u₀, hinner_w₀]
    calc
      (u₀ 0 * u 0 + u₀ 1 * u 1) ^ 2 + (-u₀ 1 * u 0 + u₀ 0 * u 1) ^ 2
        = (u₀ 0 ^ 2 + u₀ 1 ^ 2) * (u 0 ^ 2 + u 1 ^ 2) := by ring
      _ = 1 * 1 := by rw [hu₀_sq, hu_sq]
      _ = 1 := one_mul 1
  have hsin_sq : ⟪w₀, u⟫ ^ 2 = Real.sin θ ^ 2 := by
    have hcs := Real.cos_sq_add_sin_sq θ
    rw [hcos] at hcs
    linarith
  have hdecomp : u = ⟪u₀, u⟫ • u₀ + ⟪w₀, u⟫ • w₀ := by
    rw [hinner_u₀, hinner_w₀]
    conv_lhs => rw [← euclideanPair_eta u]
    conv_rhs =>
      enter [1, 2]
      rw [← euclideanPair_eta u₀]
    dsimp only [w₀]
    rw [euclideanPair_smul, euclideanPair_smul, euclideanPair_add]
    congr 1
    · calc
        u 0 = (u₀ 0 ^ 2 + u₀ 1 ^ 2) * u 0 := by rw [hu₀_sq, one_mul]
        _ = (u₀ 0 * u 0 + u₀ 1 * u 1) * u₀ 0 + (-u₀ 1 * u 0 + u₀ 0 * u 1) * -u₀ 1 := by ring
    · calc
        u 1 = (u₀ 0 ^ 2 + u₀ 1 ^ 2) * u 1 := by rw [hu₀_sq, one_mul]
        _ = (u₀ 0 * u 0 + u₀ 1 * u 1) * u₀ 1 + (-u₀ 1 * u 0 + u₀ 0 * u 1) * u₀ 0 := by ring
  rw [hdecomp, ← hcos]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsin_sq with hw | hw
  · exact Or.inl (by rw [hw])
  · exact Or.inr (by rw [hw, neg_smul, ← sub_eq_add_neg])

/-- In `EuclideanSpace ℝ (Fin 2)`, the number of distinct affine lines in the point pencil
`AffineSubspace.planarPencilLines q S` through `q` is at most
`2 * (pinnedAngleSet S q).card + 1`. -/
theorem card_planarPencilLines_le_two_mul_card_pinnedAngleSet_add_one
    (q : EuclideanSpace ℝ (Fin 2)) (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    (planarPencilLines q S).card ≤ 2 * (pinnedAngleSet S q).card + 1 := by
  classical
  set L := planarPencilLines q S with hL_def
  rcases L.eq_empty_or_nonempty with hemp | ⟨ℓ₀, hℓ₀_mem⟩
  · rw [hemp, Finset.card_empty]
    omega
  · have hcard_L : L.card = (L.erase ℓ₀).card + 1 := (Finset.card_erase_add_one hℓ₀_mem).symm
    obtain ⟨p₀, hp₀_S, hp₀_ne, hℓ₀_eq⟩ := mem_planarPencilLines_iff.mp hℓ₀_mem
    let u₀ : EuclideanSpace ℝ (Fin 2) := ‖p₀ - q‖⁻¹ • (p₀ - q)
    have hp₀_sub_ne : p₀ - q ≠ 0 := sub_ne_zero.mpr hp₀_ne
    have hu₀_norm : ‖u₀‖ = 1 := norm_smul_inv_norm hp₀_sub_ne
    let w₀ := euclideanPair (-u₀ 1) (u₀ 0)
    have hex_rep : ∃ rep : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2),
        ∀ ℓ ∈ L.erase ℓ₀, rep ℓ ∈ S ∧ rep ℓ ≠ q ∧ rep ℓ ≠ p₀ ∧ line[ℝ, q, rep ℓ] = ℓ := by
      have hpoint : ∀ ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
          ∃ r : EuclideanSpace ℝ (Fin 2),
            ℓ ∈ L.erase ℓ₀ → r ∈ S ∧ r ≠ q ∧ r ≠ p₀ ∧ line[ℝ, q, r] = ℓ := by
        intro ℓ
        by_cases hℓ : ℓ ∈ L.erase ℓ₀
        · rcases Finset.mem_erase.mp hℓ with ⟨hℓ_ne, hℓ_L⟩
          obtain ⟨r, hr_S, hr_ne, rfl⟩ := mem_planarPencilLines_iff.mp hℓ_L
          refine ⟨r, fun _ ↦ ⟨hr_S, hr_ne, ?_, rfl⟩⟩
          rintro rfl
          exact hℓ_ne hℓ₀_eq
        · exact ⟨q, fun hm ↦ False.elim (hℓ hm)⟩
      exact ⟨fun ℓ ↦ (hpoint ℓ).choose, fun ℓ hℓ ↦ (hpoint ℓ).choose_spec hℓ⟩
    rcases hex_rep with ⟨rep, hrep⟩
    let ang : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) → ℝ :=
      fun ℓ ↦ EuclideanGeometry.angle p₀ q (rep ℓ)
    have hmaps : ∀ ℓ ∈ L.erase ℓ₀, ang ℓ ∈ pinnedAngleSet S q := by
      intro ℓ hℓ
      rcases hrep ℓ hℓ with ⟨hr_S, hr_ne_q, hr_ne_p₀, -⟩
      exact angle_mem_pinnedAngleSet hp₀_S hr_S hp₀_ne hr_ne_q hr_ne_p₀.symm
    have hL_erase_le : (L.erase ℓ₀).card ≤ 2 * (pinnedAngleSet S q).card := by
      refine Finset.card_le_mul_card_image_of_maps_to hmaps 2 fun θ _ ↦ ?_
      let u_map : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) :=
        fun ℓ ↦ ‖rep ℓ - q‖⁻¹ • (rep ℓ - q)
      let cand : Finset (EuclideanSpace ℝ (Fin 2)) :=
        {Real.cos θ • u₀ + Real.sin θ • w₀, Real.cos θ • u₀ - Real.sin θ • w₀}
      have hu_maps : Set.MapsTo u_map (((L.erase ℓ₀).filter fun ℓ ↦ ang ℓ = θ) : Set _)
          (cand : Set _) := by
        intro ℓ hℓ
        rcases Finset.mem_filter.mp hℓ with ⟨hℓ_mem, hθ_eq⟩
        have hrep_ne : rep ℓ ≠ q := (hrep ℓ hℓ_mem).2.1
        have hu_norm : ‖u_map ℓ‖ = 1 := norm_smul_inv_norm (sub_ne_zero.mpr hrep_ne)
        have hang_u : InnerProductGeometry.angle u₀ (u_map ℓ) = θ := by
          have hpos₀ : 0 < ‖p₀ - q‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hp₀_sub_ne)
          have hpos₁ : 0 < ‖rep ℓ - q‖⁻¹ :=
            inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hrep_ne))
          dsimp only [u₀, u_map]
          rw [InnerProductGeometry.angle_smul_left_of_pos _ _ hpos₀,
            InnerProductGeometry.angle_smul_right_of_pos _ _ hpos₁]
          exact hθ_eq
        rcases unit_eq_cos_smul_add_or_sub_sin_smul_perp hu₀_norm hu_norm with hplus | hminus
        · rw [hang_u] at hplus
          exact Finset.mem_coe.mpr (Finset.mem_insert.mpr (Or.inl hplus))
        · rw [hang_u] at hminus
          exact Finset.mem_coe.mpr
            (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hminus)))
      have hu_inj : Set.InjOn u_map (((L.erase ℓ₀).filter fun ℓ ↦ ang ℓ = θ) : Set _) := by
        intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hu_eq
        have hℓ₁_mem : ℓ₁ ∈ L.erase ℓ₀ := (Finset.mem_filter.mp hℓ₁).1
        have hℓ₂_mem : ℓ₂ ∈ L.erase ℓ₀ := (Finset.mem_filter.mp hℓ₂).1
        rcases hrep ℓ₁ hℓ₁_mem with ⟨-, hrep₁_ne, -, hrep₁_eq⟩
        rcases hrep ℓ₂ hℓ₂_mem with ⟨-, hrep₂_ne, -, hrep₂_eq⟩
        have hn₁ : ‖rep ℓ₁ - q‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hrep₁_ne)
        have hn₂ : ‖rep ℓ₂ - q‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hrep₂_ne)
        have hrel : rep ℓ₂ = (‖rep ℓ₂ - q‖ * ‖rep ℓ₁ - q‖⁻¹) • (rep ℓ₁ -ᵥ q) +ᵥ q := by
          have hsub₂ : rep ℓ₂ - q = ‖rep ℓ₂ - q‖ • u_map ℓ₂ := by
            dsimp only [u_map]
            rw [smul_smul, mul_inv_cancel₀ hn₂, one_smul]
          have hsub₁ : u_map ℓ₂ = ‖rep ℓ₁ - q‖⁻¹ • (rep ℓ₁ - q) := hu_eq.symm
          rw [hsub₁, smul_smul] at hsub₂
          change rep ℓ₂ = (‖rep ℓ₂ - q‖ * ‖rep ℓ₁ - q‖⁻¹) • (rep ℓ₁ - q) + q
          rw [← hsub₂, sub_add_cancel]
        have hmem₂₁ : rep ℓ₂ ∈ line[ℝ, q, rep ℓ₁] := by
          rw [hrel, vadd_left_mem_affineSpan_pair]
          exact ⟨‖rep ℓ₂ - q‖ * ‖rep ℓ₁ - q‖⁻¹, rfl⟩
        have hcol_q12 : Collinear ℝ ({q, rep ℓ₁, rep ℓ₂} : Set (EuclideanSpace ℝ (Fin 2))) := by
          have h := collinear_insert_of_mem_affineSpan_pair hmem₂₁
          have hset : ({q, rep ℓ₁, rep ℓ₂} : Set (EuclideanSpace ℝ (Fin 2))) =
              {rep ℓ₂, q, rep ℓ₁} := by
            ext x
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            tauto
          rwa [hset]
        rw [← hrep₁_eq, ← hrep₂_eq]
        exact (hcol_q12.affineSpan_eq_of_ne (by simp) (by simp) hrep₁_ne.symm).trans
          (hcol_q12.affineSpan_eq_of_ne (by simp) (by simp) hrep₂_ne.symm).symm
      exact (Finset.card_le_card_of_injOn u_map hu_maps hu_inj).trans (Finset.card_insert_le _ _)
    omega

/-- In `EuclideanSpace ℝ (Fin 2)`, if `T ⊆ S` and `q` does not lie in the affine span of `T`, then
`T.card ≤ 2 * (pinnedAngleSet S q).card + 1`. -/
theorem card_le_two_mul_card_pinnedAngleSet_add_one_of_notMem_affineSpan
    {S T : Finset (EuclideanSpace ℝ (Fin 2))} (hTS : T ⊆ S)
    {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∉ affineSpan ℝ (T : Set (EuclideanSpace ℝ (Fin 2)))) :
    T.card ≤ 2 * (pinnedAngleSet S q).card + 1 := by
  have hmem_T_span : ∀ r ∈ T, r ∈ affineSpan ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hsub := subset_affineSpan ℝ (T : Set (EuclideanSpace ℝ (Fin 2)))
    exact fun r hr ↦ hsub (Finset.mem_coe.mpr hr)
  have hmaps : Set.MapsTo (fun r ↦ line[ℝ, q, r]) (T : Set (EuclideanSpace ℝ (Fin 2)))
      (planarPencilLines q S : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))) := by
    intro r hr
    have hr_ne : r ≠ q := fun hEq ↦ hq (hEq ▸ hmem_T_span r hr)
    exact Finset.mem_coe.mpr (mem_planarPencilLines_iff.mpr ⟨r, hTS hr, hr_ne, rfl⟩)
  have hinj : Set.InjOn (fun r ↦ line[ℝ, q, r]) (T : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro r₁ hr₁ r₂ hr₂ hline_eq
    by_contra hne
    have hline_eq' : line[ℝ, q, r₁] = line[ℝ, q, r₂] := hline_eq
    have hr₂_on : r₂ ∈ line[ℝ, q, r₁] := by rw [hline_eq']; exact right_mem_affineSpan_pair ℝ q r₂
    have hcol_qr : Collinear ℝ ({r₂, q, r₁} : Set (EuclideanSpace ℝ (Fin 2))) :=
      collinear_insert_of_mem_affineSpan_pair hr₂_on
    have hq_on : q ∈ line[ℝ, r₁, r₂] :=
      hcol_qr.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hne
    have hline_le : line[ℝ, r₁, r₂] ≤ affineSpan ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) :=
      affineSpan_mono ℝ (Set.insert_subset_iff.mpr ⟨hr₁, Set.singleton_subset_iff.mpr hr₂⟩)
    exact hq (hline_le hq_on)
  exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans
    (card_planarPencilLines_le_two_mul_card_pinnedAngleSet_add_one q S)

/-- Planar right isosceles triangle `{(0, 0), (1, 0), (0, 1)}` in `EuclideanSpace ℝ (Fin 2)`,
serving as a non-collinear witness for `pinnedAngleSet` and `angleSet`. -/
noncomputable def rightIsoscelesWitness : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {euclideanPair 0 0, euclideanPair 1 0, euclideanPair 0 1}

/-- Definitional expansion of `rightIsoscelesWitness`. -/
theorem rightIsoscelesWitness_def :
    rightIsoscelesWitness = {euclideanPair 0 0, euclideanPair 1 0, euclideanPair 0 1} := by
  rfl

private lemma pair00_ne_pair10 : euclideanPair 0 0 ≠ euclideanPair 1 0 :=
  fun h ↦ by have := (euclideanPair_inj.mp h).1; norm_num at this

private lemma pair00_ne_pair01 : euclideanPair 0 0 ≠ euclideanPair 0 1 :=
  fun h ↦ by have := (euclideanPair_inj.mp h).2; norm_num at this

private lemma pair10_ne_pair01 : euclideanPair 1 0 ≠ euclideanPair 0 1 :=
  fun h ↦ by have := (euclideanPair_inj.mp h).1; norm_num at this

/-- The planar right isosceles triangle witness has cardinality `3`. -/
theorem card_rightIsoscelesWitness : rightIsoscelesWitness.card = 3 := by
  rw [rightIsoscelesWitness_def, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · exact Finset.notMem_singleton.mpr pair10_ne_pair01
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨pair00_ne_pair10, pair00_ne_pair01⟩

private lemma arccos_inv_sqrt_two : Real.arccos (Real.sqrt 2)⁻¹ = Real.pi / 4 := by
  have hcos : (Real.sqrt 2)⁻¹ = Real.cos (Real.pi / 4) := by
    rw [Real.cos_pi_div_four]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hne]; linarith
  rw [hcos]
  exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])

private lemma angle_rightIsosceles_origin :
    EuclideanGeometry.angle (euclideanPair 1 0) (euclideanPair 0 0) (euclideanPair 0 1) =
      Real.pi / 2 := by
  rw [EuclideanGeometry.angle, euclideanPair_vsub, euclideanPair_vsub, sub_zero, sub_zero]
  refine (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mp ?_
  rw [inner_euclideanPair]; ring

private lemma angle_rightIsosceles_leg_x :
    EuclideanGeometry.angle (euclideanPair 0 0) (euclideanPair 1 0) (euclideanPair 0 1) =
      Real.pi / 4 := by
  rw [EuclideanGeometry.angle, euclideanPair_vsub, euclideanPair_vsub,
    InnerProductGeometry.angle, inner_euclideanPair, norm_euclideanPair, norm_euclideanPair]
  norm_num [arccos_inv_sqrt_two]

private lemma angle_rightIsosceles_leg_y :
    EuclideanGeometry.angle (euclideanPair 0 0) (euclideanPair 0 1) (euclideanPair 1 0) =
      Real.pi / 4 := by
  rw [EuclideanGeometry.angle, euclideanPair_vsub, euclideanPair_vsub,
    InnerProductGeometry.angle, inner_euclideanPair, norm_euclideanPair, norm_euclideanPair]
  norm_num [arccos_inv_sqrt_two]

/-- At the right-angle vertex `(0, 0)`, `rightIsoscelesWitness` determines the singleton angle set
`{π / 2}`. -/
theorem pinnedAngleSet_rightIsoscelesWitness_origin :
    pinnedAngleSet rightIsoscelesWitness (euclideanPair 0 0) = {Real.pi / 2} := by
  ext θ
  rw [mem_pinnedAngleSet_iff, Finset.mem_singleton]
  have hmem : ∀ x, x ∈ rightIsoscelesWitness ↔
      x = euclideanPair 0 0 ∨ x = euclideanPair 1 0 ∨ x = euclideanPair 0 1 :=
    fun x ↦ by rw [rightIsoscelesWitness_def]; simp
  constructor
  · rintro ⟨p, hp, r, hr, hp0, hr0, hpr, rfl⟩
    rcases (hmem p).mp hp with rfl | rfl | rfl
    · exact False.elim (hp0 rfl)
    · rcases (hmem r).mp hr with rfl | rfl | rfl
      · exact False.elim (hr0 rfl)
      · exact False.elim (hpr rfl)
      · exact angle_rightIsosceles_origin
    · rcases (hmem r).mp hr with rfl | rfl | rfl
      · exact False.elim (hr0 rfl)
      · rw [angle_comm, angle_rightIsosceles_origin]
      · exact False.elim (hpr rfl)
  · rintro rfl
    exact ⟨euclideanPair 1 0, (hmem _).mpr (Or.inr (Or.inl rfl)),
      euclideanPair 0 1, (hmem _).mpr (Or.inr (Or.inr rfl)),
      pair00_ne_pair10.symm, pair00_ne_pair01.symm, pair10_ne_pair01, angle_rightIsosceles_origin⟩

/-- Across all vertices, `rightIsoscelesWitness` determines the angle set `{π / 4, π / 2}`. -/
theorem angleSet_rightIsoscelesWitness :
    angleSet rightIsoscelesWitness = {Real.pi / 4, Real.pi / 2} := by
  have hmem : ∀ x, x ∈ rightIsoscelesWitness ↔
      x = euclideanPair 0 0 ∨ x = euclideanPair 1 0 ∨ x = euclideanPair 0 1 :=
    fun x ↦ by rw [rightIsoscelesWitness_def]; simp
  ext θ
  rw [mem_angleSet_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨p, hp, q, hq, r, hr, hpq, hrq, hpr, rfl⟩
    rcases (hmem q).mp hq with rfl | rfl | rfl
    · right
      have hpin := angle_mem_pinnedAngleSet hp hr hpq hrq hpr
      rwa [pinnedAngleSet_rightIsoscelesWitness_origin, Finset.mem_singleton] at hpin
    · left
      rcases (hmem p).mp hp with rfl | rfl | rfl <;>
        rcases (hmem r).mp hr with rfl | rfl | rfl
      all_goals first
        | exact False.elim (hpq rfl) | exact False.elim (hrq rfl) | exact False.elim (hpr rfl)
        | exact angle_rightIsosceles_leg_x
        | (rw [angle_comm]; exact angle_rightIsosceles_leg_x)
    · left
      rcases (hmem p).mp hp with rfl | rfl | rfl <;>
        rcases (hmem r).mp hr with rfl | rfl | rfl
      all_goals first
        | exact False.elim (hpq rfl) | exact False.elim (hrq rfl) | exact False.elim (hpr rfl)
        | exact angle_rightIsosceles_leg_y
        | (rw [angle_comm]; exact angle_rightIsosceles_leg_y)
  · rintro (rfl | rfl)
    · exact ⟨euclideanPair 0 0, (hmem _).mpr (Or.inl rfl),
        euclideanPair 1 0, (hmem _).mpr (Or.inr (Or.inl rfl)),
        euclideanPair 0 1, (hmem _).mpr (Or.inr (Or.inr rfl)),
        pair00_ne_pair10, pair10_ne_pair01.symm, pair00_ne_pair01, angle_rightIsosceles_leg_x⟩
    · exact ⟨euclideanPair 1 0, (hmem _).mpr (Or.inr (Or.inl rfl)),
        euclideanPair 0 0, (hmem _).mpr (Or.inl rfl),
        euclideanPair 0 1, (hmem _).mpr (Or.inr (Or.inr rfl)),
        pair00_ne_pair10.symm, pair00_ne_pair01.symm, pair10_ne_pair01,
        angle_rightIsosceles_origin⟩

/-- The planar right isosceles triangle witness determines exactly `2` distinct angles. -/
theorem card_angleSet_rightIsoscelesWitness : (angleSet rightIsoscelesWitness).card = 2 := by
  rw [angleSet_rightIsoscelesWitness, Finset.card_pair (by linarith [Real.pi_pos])]

/-- The planar right isosceles triangle witness is not collinear. -/
theorem not_collinear_rightIsoscelesWitness :
    ¬ Collinear ℝ (rightIsoscelesWitness : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hcol
  have hmem : Real.pi / 2 ∈ (angleSet rightIsoscelesWitness : Set ℝ) := by
    rw [angleSet_rightIsoscelesWitness]; simp
  rcases angleSet_subset_zero_pi_of_collinear hcol hmem with h0 | hpi
  · linarith [Real.pi_pos]
  · linarith [Real.pi_pos, Set.mem_singleton_iff.mp hpi]

/-- Collinear planar triple `{(0, 0), (1, 0), (2, 0)}` in `EuclideanSpace ℝ (Fin 2)`, serving as a
collinear sharpness witness achieving `(angleSet S).card = 2`. -/
noncomputable def collinearTripleWitness : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {euclideanPair 0 0, euclideanPair 1 0, euclideanPair 2 0}

/-- Definitional expansion of `collinearTripleWitness`. -/
theorem collinearTripleWitness_def :
    collinearTripleWitness = {euclideanPair 0 0, euclideanPair 1 0, euclideanPair 2 0} := by
  rfl

private lemma pair00_ne_pair20 : euclideanPair 0 0 ≠ euclideanPair 2 0 :=
  fun h ↦ by have := (euclideanPair_inj.mp h).1; norm_num at this

private lemma pair10_ne_pair20 : euclideanPair 1 0 ≠ euclideanPair 2 0 :=
  fun h ↦ by have := (euclideanPair_inj.mp h).1; norm_num at this

/-- The collinear planar triple witness has cardinality `3`. -/
theorem card_collinearTripleWitness : collinearTripleWitness.card = 3 := by
  rw [collinearTripleWitness_def, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · exact Finset.notMem_singleton.mpr pair10_ne_pair20
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨pair00_ne_pair10, pair00_ne_pair20⟩

/-- The planar triple `{(0, 0), (1, 0), (2, 0)}` is collinear. -/
theorem collinear_collinearTripleWitness :
    Collinear ℝ (collinearTripleWitness : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨euclideanPair 0 0, euclideanPair 1 0, fun p hp ↦ ?_⟩
  have hp' : p ∈ collinearTripleWitness := hp
  rw [collinearTripleWitness_def, Finset.mem_insert, Finset.mem_insert,
    Finset.mem_singleton] at hp'
  rcases hp' with rfl | rfl | rfl
  · refine ⟨0, ?_⟩
    change euclideanPair 0 0 = (0 : ℝ) • euclideanPair 1 0 + euclideanPair 0 0
    rw [euclideanPair_smul, euclideanPair_add]
    congr 1 <;> norm_num
  · refine ⟨1, ?_⟩
    change euclideanPair 1 0 = (1 : ℝ) • euclideanPair 1 0 + euclideanPair 0 0
    rw [euclideanPair_smul, euclideanPair_add]
    congr 1 <;> norm_num
  · refine ⟨2, ?_⟩
    change euclideanPair 2 0 = (2 : ℝ) • euclideanPair 1 0 + euclideanPair 0 0
    rw [euclideanPair_smul, euclideanPair_add]
    congr 1 <;> norm_num

/-- The collinear triple `{(0, 0), (1, 0), (2, 0)}` determines the exact angle set `{0, π}`. -/
theorem angleSet_collinearTripleWitness :
    angleSet collinearTripleWitness = {0, Real.pi} := by
  apply Finset.Subset.antisymm
  · intro θ hθ
    have hmem := angleSet_subset_zero_pi_of_collinear collinear_collinearTripleWitness hθ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl <;> simp
  · have hmem : ∀ x, x ∈ collinearTripleWitness ↔
        x = euclideanPair 0 0 ∨ x = euclideanPair 1 0 ∨ x = euclideanPair 2 0 :=
      fun x ↦ by rw [collinearTripleWitness_def]; simp
    intro θ hθ
    rcases Finset.mem_insert.mp hθ with rfl | hpi
    · have hang0 :
        EuclideanGeometry.angle (euclideanPair 1 0) (euclideanPair 0 0) (euclideanPair 2 0) =
          0 := by
        rw [angle_euclideanPair_eq_abs_arctan_sub_arctan (by norm_num) (by norm_num)]; norm_num
      rw [← hang0]
      exact angle_mem_angleSet ((hmem _).mpr (Or.inr (Or.inl rfl)))
        ((hmem _).mpr (Or.inl rfl)) ((hmem _).mpr (Or.inr (Or.inr rfl)))
        pair00_ne_pair10.symm pair00_ne_pair20.symm pair10_ne_pair20
    · rw [Finset.mem_singleton.mp hpi]
      have hang_pi :
          EuclideanGeometry.angle (euclideanPair 0 0) (euclideanPair 1 0) (euclideanPair 2 0) =
            Real.pi := by
        rw [EuclideanGeometry.angle, euclideanPair_vsub, euclideanPair_vsub]
        have hneg : euclideanPair (2 - 1) (0 - 0) = -euclideanPair (0 - 1) (0 - 0) := by
          rw [← neg_one_smul ℝ (euclideanPair (0 - 1) (0 - 0)), euclideanPair_smul]
          congr 1 <;> norm_num
        have hne : euclideanPair (0 - 1) (0 - 0) ≠ 0 := by
          rw [← euclideanPair_zero]
          intro h
          have h0 := (euclideanPair_inj.mp h).1
          norm_num at h0
        change InnerProductGeometry.angle (euclideanPair (0 - 1) (0 - 0))
          (euclideanPair (2 - 1) (0 - 0)) = Real.pi
        rw [hneg, InnerProductGeometry.angle_self_neg_of_ne_zero hne]
      rw [← hang_pi]
      exact angle_mem_angleSet ((hmem _).mpr (Or.inl rfl))
        ((hmem _).mpr (Or.inr (Or.inl rfl))) ((hmem _).mpr (Or.inr (Or.inr rfl)))
        pair00_ne_pair10 pair10_ne_pair20.symm pair00_ne_pair20

/-- The collinear planar triple witness achieves the maximum collinear angle count `2`. -/
theorem card_angleSet_collinearTripleWitness : (angleSet collinearTripleWitness).card = 2 := by
  rw [angleSet_collinearTripleWitness, Finset.card_pair Real.pi_ne_zero.symm]

end Papers.arxiv_2406_06206
