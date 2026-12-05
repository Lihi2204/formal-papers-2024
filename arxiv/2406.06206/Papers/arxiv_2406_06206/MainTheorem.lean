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

public import PaperLib.Combinatorics.PlanarIncidence.Beck
public import Papers.arxiv_2406_06206.AngleBridges

import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Papers.arxiv_2406_06206.ArctanExpExpander

/-!
# Superquadratic Pinned and Distinct Angle Bounds for Planar Cartesian Products

Formalization of the main superquadratic angle bounds and arithmetic-geometric reduction steps of
Oliver Roche-Newton, *"A Lower Bound for the Number of Pinned Angles Determined by a Cartesian
Product Set"*, `arXiv:2406.06206v1` (`main.tex`, Section 1
`lines 129–138` `\label{thm:main}` and Section 3 `lines 339–373` `\label{quad}`),
proved under standard Lean axioms:

1. **Arithmetic-geometric reduction steps** (`main.tex`, Section 3, `lines 339–373`): the
   `4T - 3T` Plünnecke–Ruzsa inequality `#(4 • T - 3 • T) * #T ^ 6 ≤ #(T - T) ^ 7`, the quadratic
   slope-set lower bound `\label{quad}` across order-separated halves via the bipartite Beck
   theorem, and the two-sided unoriented pinned-angle comparison `\label{defn}` against `T - T`.
2. **Superquadratic Cartesian-product pinned and unpinned angle bounds** (`main.tex`, Section 1
   `lines 129–138` `\label{thm:main}` and Section 3 `lines 339–373`): for every finite set
   `B ⊆ ℝ` with `2 ≤ B.card`, there exists `q ∈ B × B` determining at least
   `2 ^ (-42) * B.card ^ (2 + 1 / 14)` distinct pinned angles (in both log-free and logarithmic
   forms), hence at least `2 ^ (-42) * B.card ^ (2 + 1 / 14)` unpinned distinct angles in `B × B`,
   accompanied by `B.card = 1` and `B = ∅` boundary counterexamples and a concrete `3 × 3`
   Cartesian grid non-vacuity witness.

## Main declarations

- **Plünnecke–Ruzsa `4T - 3T` bound, quadratic slopes, and pinned-angle comparison**:
  `card_four_nsmul_sub_three_nsmul_mul_pow_six_le`,
  `exists_mem_card_div_sub_ge_of_order_separated`, `card_pinnedAngleSet_insert_bounds`.
- **Cartesian-product main theorem, logarithmic corollary, boundary sharpness, and grid witness**:
  `cartesianAngleConst`, `cartesianAngleConst_def`, `cartesianAngleConst_pos`,
  `exists_mem_euclideanProd_card_pinnedAngleSet_ge`, `card_angleSet_euclideanProd_ge`,
  `exists_const_card_angleSet_and_pinnedAngleSet_euclideanProd_ge`,
  `exists_mem_euclideanProd_card_pinnedAngleSet_ge_div_log_rpow`,
  `not_card_angleSet_euclideanProd_ge_of_card_eq_one`, `not_exists_mem_euclideanProd_empty`,
  `cartesianGridThree_witness`.

## Source correspondence

Corresponds to `arXiv:2406.06206v1` (`main.tex`):
- Section 1 & Section 3 (`lines 129–138` & `339–373`):
  `exists_mem_euclideanProd_card_pinnedAngleSet_ge`, `card_angleSet_euclideanProd_ge`,
  `exists_const_card_angleSet_and_pinnedAngleSet_euclideanProd_ge`,
  `exists_mem_euclideanProd_card_pinnedAngleSet_ge_div_log_rpow`.
- Section 3 (`lines 347–373`, Plünnecke–Ruzsa step):
  `exists_mem_card_div_sub_ge_of_order_separated`, `card_pinnedAngleSet_insert_bounds`,
  `card_four_nsmul_sub_three_nsmul_mul_pow_six_le`.

## Formalization Notes

In Section 1, Theorem 1 (`\label{thm:main}`, `arXiv:2406.06206v1`, `main.tex`, `lines 129–138`),
line 130 writes $B \subset \mathbb{R}^2$ instead of $B \subset \mathbb{R}$ (compare the abstract
on line 49 and Section 3 on `lines 341–347` where $B \subset \mathbb{R}$ and
$B \times B \subset \mathbb{R}^2$), and omits $|B| \ge 2$: at $|B| = 1$, $B \times B$ is a
singleton determining $0$ angles whereas $c \cdot 1^{2 + 1 / 14} = c > 0$ for every $c > 0$
(`not_card_angleSet_euclideanProd_ge_of_card_eq_one`), and at $|B| = 0$, $B \times B = \emptyset$
contains no centre $q$ (`not_exists_mem_euclideanProd_empty`). Requiring `2 ≤ B.card` repairs both
bounds (`card_angleSet_euclideanProd_ge`, `exists_mem_euclideanProd_card_pinnedAngleSet_ge`).
-/

public section

namespace Papers.arxiv_2406_06206

open EuclideanGeometry Finset AffineSubspace
open scoped Pointwise

/-! ### 1. Plünnecke–Ruzsa `4T - 3T` Inequality, Quadratic Slopes, and Angle Comparison -/

/-- Special case of the Plünnecke–Ruzsa inequality for `4 • T - 3 • T` in any commutative group:
for every nonempty `T : Finset G`, `#(4 • T - 3 • T) * #T ^ 6 ≤ #(T - T) ^ 7`. -/
theorem card_four_nsmul_sub_three_nsmul_mul_pow_six_le {G : Type*} [AddCommGroup G]
    [DecidableEq G] {T : Finset G} (hT : T.Nonempty) :
    #(4 • T - 3 • T) * #T ^ 6 ≤ #(T - T) ^ 7 := by
  have hpr := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hT T 4 3
  have hT_pos : (0 : ℚ≥0) < (#T : ℚ≥0) := Nat.cast_pos.mpr hT.card_pos
  have hT_ne : (#T : ℚ≥0) ≠ 0 := hT_pos.ne'
  have hrat : (#(4 • T - 3 • T) : ℚ≥0) * (#T : ℚ≥0) ^ 6 ≤ (#(T - T) : ℚ≥0) ^ 7 := by
    calc
      (#(4 • T - 3 • T) : ℚ≥0) * (#T : ℚ≥0) ^ 6
        ≤ ((#(T - T) / #T : ℚ≥0) ^ (4 + 3) * #T) * (#T : ℚ≥0) ^ 6 :=
          mul_le_mul_of_nonneg_right hpr (by positivity)
      _ = (#(T - T) : ℚ≥0) ^ 7 := by
          change ((#(T - T) / #T : ℚ≥0) ^ 7 * #T) * (#T : ℚ≥0) ^ 6 = _
          field_simp [hT_ne]
  exact_mod_cast hrat

/-- **Quadratic slope bound across order-separated sets**: if `B₁, B₂ : Finset ℝ` have cardinality
`m ≥ 2 ^ 19` and every element of `B₁` is strictly smaller than every element of `B₂`, then there
exist `a ∈ B₁` and `b ∈ B₁` determining at least `AffineSubspace.bipartiteBeckConst * m ^ 2`
distinct ratios `(y - b) / (x - a)` with `(x, y) ∈ B₂ ×ˢ B₂`. -/
theorem exists_mem_card_div_sub_ge_of_order_separated
    {B₁ B₂ : Finset ℝ} {m : ℕ} (hB₁ : B₁.card = m) (hB₂ : B₂.card = m)
    (hm : 2 ^ 19 ≤ m) (hlt : ∀ x ∈ B₁, ∀ y ∈ B₂, x < y) :
    ∃ a ∈ B₁, ∃ b ∈ B₁,
      AffineSubspace.bipartiteBeckConst * (m ^ 2 : ℝ) ≤
        (((B₂ ×ˢ B₂).image fun xy ↦ (xy.2 - b) / (xy.1 - a)).card : ℝ) := by
  let P := euclideanProd B₁ B₁
  let Q := euclideanProd B₂ B₂
  let N := m ^ 2
  have hN_pos : 1 ≤ N := Nat.pow_pos (by omega)
  have hdisj_B : Disjoint B₁ B₂ :=
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ (hlt x hx₁ x hx₂).false
  have hdisj_PQ : Disjoint P Q := disjoint_euclideanProd_of_disjoint_left hdisj_B
  have hP_card : P.card = N := by rw [card_euclideanProd, hB₁, ← sq]
  have hQ_card : Q.card = N := by rw [card_euclideanProd, hB₂, ← sq]
  have hm_real : (2 ^ 19 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hcol_Q : ∀ T ⊆ Q, Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) →
      (T.card : ℝ) ≤ AffineSubspace.bipartiteBeckConst * (N : ℝ) := by
    intro T hTQ hTcol
    have hT_le : T.card ≤ m :=
      hB₂ ▸ card_collinear_subset_euclideanProd_self_le hTQ hTcol
    have hT_real : (T.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hT_le
    have hm_le_bip : (m : ℝ) ≤ AffineSubspace.bipartiteBeckConst * (N : ℝ) := by
      rw [AffineSubspace.bipartiteBeckConst_def, show (N : ℝ) = (m : ℝ) ^ 2 by push_cast [N]; rfl]
      nlinarith
    exact hT_real.trans hm_le_bip
  obtain ⟨p, hpP, hslopes⟩ :=
    AffineSubspace.exists_card_slopes_ge_bipartiteBeck P Q hN_pos hdisj_PQ hP_card.ge hQ_card.ge
      hcol_Q
  have hfull : AffineSubspace.bipartiteBeckConst * (N : ℝ) ≤
      ((Q.image fun q ↦ (p 1 - q 1) / (p 0 - q 0)).card : ℝ) :=
    hslopes.trans (Nat.cast_le.mpr
      (Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))))
  rcases mem_euclideanProd_iff.mp hpP with ⟨ha, hb⟩
  refine ⟨p 0, ha, p 1, hb, ?_⟩
  have himg_eq :
      (Q.image fun q ↦ (p 1 - q 1) / (p 0 - q 0)) =
        (B₂ ×ˢ B₂).image fun xy ↦ (xy.2 - p 1) / (xy.1 - p 0) := by
    ext s
    simp only [Q, Finset.mem_image, mem_euclideanProd_iff, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨q, ⟨hq0, hq1⟩, rfl⟩
      refine ⟨q 0, q 1, ⟨hq0, hq1⟩, ?_⟩
      rw [show q 1 - p 1 = -(p 1 - q 1) by ring, show q 0 - p 0 = -(p 0 - q 0) by ring,
        neg_div_neg_eq]
    · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩
      refine ⟨euclideanPair x y, ⟨by simpa using hx, by simpa using hy⟩, ?_⟩
      simp only [euclideanPair_apply_zero, euclideanPair_apply_one]
      rw [show y - p 1 = -(p 1 - y) by ring, show x - p 0 = -(p 0 - x) by ring, neg_div_neg_eq]
  rw [← himg_eq, show (m ^ 2 : ℝ) = (N : ℝ) by push_cast [N]; rfl]
  exact hfull

/-- **Two-sided pinned-angle and `arctan`-difference comparison**: when every element of `B₂` lies
strictly above `a`, the vertex `q = (a, b)` does not belong to `Q = B₂ × B₂`, and the difference
set `T - T` of `arctan` slopes from `q` to `Q` satisfies both
`(T - T).card ≤ 2 * (pinnedAngleSet (insert q Q) q).card + 1` and
`(pinnedAngleSet (insert q Q) q).card ≤ (T - T).card`. -/
theorem card_pinnedAngleSet_insert_bounds
    {B₂ : Finset ℝ} {a : ℝ} (ha : ∀ x ∈ B₂, a < x) (b : ℝ) :
    let q := euclideanPair a b
    let Q := euclideanProd B₂ B₂
    let T := (B₂ ×ˢ B₂).image fun xy ↦ Real.arctan ((xy.2 - b) / (xy.1 - a))
    q ∉ Q ∧
      (T - T).card ≤ 2 * (pinnedAngleSet (insert q Q) q).card + 1 ∧
      (pinnedAngleSet (insert q Q) q).card ≤ (T - T).card := by
  intro q Q T
  have hq_not_Q : q ∉ Q := fun hq ↦
    (ha a (by simpa [q] using (mem_euclideanProd_iff.mp hq).1)).false
  set A_pin := pinnedAngleSet (insert q Q) q
  have hupper : (T - T).card ≤ 2 * A_pin.card + 1 := by
    set S₀ := (T - T).erase 0 with hS₀_def
    have hcard_erase : (T - T).card ≤ S₀.card + 1 := by
      by_cases h0 : (0 : ℝ) ∈ T - T
      · exact le_of_eq (Finset.card_erase_add_one h0).symm
      · rw [hS₀_def, Finset.erase_eq_of_notMem h0]; omega
    have hmaps : ∀ δ ∈ S₀, |δ| ∈ A_pin := by
      intro δ hδ
      rcases Finset.mem_erase.mp hδ with ⟨hδ0, hδ_sub⟩
      rcases Finset.mem_sub.mp hδ_sub with ⟨t₁, ht₁, t₂, ht₂, rfl⟩
      have ht_ne : t₁ ≠ t₂ := sub_ne_zero.mp hδ0
      rcases Finset.mem_image.mp ht₁ with ⟨⟨x, y⟩, hxy, rfl⟩
      rcases Finset.mem_image.mp ht₂ with ⟨⟨x', y'⟩, hxy', rfl⟩
      rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
      rcases Finset.mem_product.mp hxy' with ⟨hx', hy'⟩
      have hp_mem : euclideanPair x y ∈ insert q Q :=
        Finset.mem_insert_of_mem (euclideanPair_mem_euclideanProd.mpr ⟨hx, hy⟩)
      have hr_mem : euclideanPair x' y' ∈ insert q Q :=
        Finset.mem_insert_of_mem (euclideanPair_mem_euclideanProd.mpr ⟨hx', hy'⟩)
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
      rintro θ -
      have hsub : S₀.filter (fun δ ↦ |δ| = θ) ⊆ ({θ, -θ} : Finset ℝ) := by
        intro δ hδ
        have hEq : |δ| = θ := (Finset.mem_filter.mp hδ).2
        have hθ0 : 0 ≤ θ := hEq ▸ abs_nonneg δ
        rcases (abs_eq hθ0).mp hEq with rfl | rfl <;> simp
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le θ {-θ})
    have hS₀_le : S₀.card ≤ 2 * A_pin.card :=
      Finset.card_le_mul_card_image_of_maps_to hmaps 2 hfib
    omega
  have hlower : A_pin.card ≤ (T - T).card := Finset.card_le_card fun θ hθ ↦ by
    rcases mem_pinnedAngleSet_iff.mp hθ with ⟨p, hp, r, hr, hpq, hrq, -, rfl⟩
    rcases mem_euclideanProd_iff.mp (Finset.mem_of_mem_insert_of_ne hp hpq) with ⟨hp0, hp1⟩
    rcases mem_euclideanProd_iff.mp (Finset.mem_of_mem_insert_of_ne hr hrq) with ⟨hr0, hr1⟩
    have hang : EuclideanGeometry.angle p q r =
        |Real.arctan ((p 1 - b) / (p 0 - a)) - Real.arctan ((r 1 - b) / (r 0 - a))| := by
      conv_lhs => rw [← euclideanPair_eta p, ← euclideanPair_eta r]
      exact angle_euclideanPair_eq_abs_arctan_sub_arctan (ha _ hp0) (ha _ hr0)
    rw [hang]
    have ht₁ : Real.arctan ((p 1 - b) / (p 0 - a)) ∈ T :=
      Finset.mem_image.mpr ⟨(p 0, p 1), Finset.mem_product.mpr ⟨hp0, hp1⟩, rfl⟩
    have ht₂ : Real.arctan ((r 1 - b) / (r 0 - a)) ∈ T :=
      Finset.mem_image.mpr ⟨(r 0, r 1), Finset.mem_product.mpr ⟨hr0, hr1⟩, rfl⟩
    rcases le_or_gt (Real.arctan ((r 1 - b) / (r 0 - a)))
        (Real.arctan ((p 1 - b) / (p 0 - a))) with hle | hgt
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact Finset.sub_mem_sub ht₁ ht₂
    · rw [abs_of_neg (sub_neg.mpr hgt), neg_sub]; exact Finset.sub_mem_sub ht₂ ht₁
  exact ⟨hq_not_Q, hupper, hlower⟩

/-! ### 2. Superquadratic Cartesian-Product Pinned and Unpinned Main Theorem -/

/-- Explicit absolute constant `1 / 2 ^ 42` in the superquadratic lower bound on pinned and
distinct angles determined by planar Cartesian products `B × B`. -/
noncomputable def cartesianAngleConst : ℝ := 1 / 2 ^ 42

/-- Definitional expansion of `cartesianAngleConst`. -/
theorem cartesianAngleConst_def : cartesianAngleConst = 1 / 2 ^ 42 := by rfl

/-- Positivity of `cartesianAngleConst`. -/
theorem cartesianAngleConst_pos : 0 < cartesianAngleConst := by
  rw [cartesianAngleConst_def]; positivity

/-- **Superquadratic pinned-angle bound for planar Cartesian products**: for every finite set
`B ⊆ ℝ` with `2 ≤ B.card`, there exists a centre `q ∈ B × B` determining at least
`cartesianAngleConst * B.card ^ (2 + 1 / 14)` distinct pinned angles in `B × B`. -/
theorem exists_mem_euclideanProd_card_pinnedAngleSet_ge {B : Finset ℝ} (hB : 2 ≤ B.card) :
    ∃ q ∈ euclideanProd B B,
      cartesianAngleConst * (B.card : ℝ) ^ (2 + 1 / 14 : ℝ) ≤
        ((pinnedAngleSet (euclideanProd B B) q).card : ℝ) := by
  have hnot_col := not_collinear_euclideanProd_self_of_two_le hB
  set m := B.card / 2
  rcases lt_or_ge m (2 ^ 19) with hm_lt | hm_ge
  · obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    let q := euclideanPair b₀ b₀
    have hq_mem : q ∈ euclideanProd B B := euclideanPair_mem_euclideanProd.mpr ⟨hb₀, hb₀⟩
    have h1_le : (1 : ℝ) ≤ ((pinnedAngleSet (euclideanProd B B) q).card : ℝ) := by
      exact_mod_cast (pinnedAngleSet_nonempty_of_not_collinear hnot_col q).card_pos
    have hB_le : (B.card : ℝ) ≤ (2 : ℝ) ^ (20 : ℝ) :=
      (Nat.cast_le.mpr (by omega : B.card ≤ 2 ^ 20)).trans_eq (by norm_num)
    have hrpow_le : (B.card : ℝ) ^ (2 + 1 / 14 : ℝ) ≤ (2 : ℝ) ^ 42 :=
      calc (B.card : ℝ) ^ (2 + 1 / 14 : ℝ)
          ≤ ((2 : ℝ) ^ (20 : ℝ)) ^ (2 + 1 / 14 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hB_le (by norm_num)
        _ = (2 : ℝ) ^ (20 * (2 + 1 / 14) : ℝ) := (Real.rpow_mul zero_le_two _ _).symm
        _ ≤ (2 : ℝ) ^ (42 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
        _ = (2 : ℝ) ^ 42 := by norm_num
    exact ⟨q, hq_mem, by rw [cartesianAngleConst_def]; linarith⟩
  · obtain ⟨B₁, B₂, hB₁, hB₂, -, hcard₁, hcard₂, hlt⟩ :=
      exists_disjoint_subsets_card_eq_div_two_lt B
    obtain ⟨a, ha, b, hb, hquad⟩ :=
      exists_mem_card_div_sub_ge_of_order_separated hcard₁ hcard₂ hm_ge hlt
    let q := euclideanPair a b
    let T := (B₂ ×ˢ B₂).image fun xy ↦ Real.arctan ((xy.2 - b) / (xy.1 - a))
    obtain ⟨hq_mem, hT_pin, -⟩ := card_sub_arctan_div_le_angleSet hB₁ hB₂ hlt ha hb
    have hT_card_ge : (m : ℝ) ^ 2 / (2 : ℝ) ^ 19 ≤ (T.card : ℝ) := by
      rw [AffineSubspace.bipartiteBeckConst_def, ← card_image_arctan_div_eq B₂ a b] at hquad
      linarith [show (1 / (2 : ℝ) ^ 19) * ((m ^ 2 : ℕ) : ℝ) = (m : ℝ) ^ 2 / (2 : ℝ) ^ 19 by
        push_cast; ring]
    have hm_pos_real : (0 : ℝ) < (m : ℝ) := by
      exact_mod_cast le_trans (by decide : 1 ≤ 2 ^ 19) hm_ge
    have hT_pos : 0 < T.card := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hT_card_ge)
    obtain ⟨hX_card, hY_card, hT_exp⟩ :=
      image_arctan_div_eq_image_arctan_exp_sub (hlt a ha) (hlt b hb)
    have hexp := card_four_nsmul_sub_three_nsmul_arctan_exp_ge
      (B₂.image fun y ↦ Real.log (y - b)) (B₂.image fun x ↦ Real.log (x - a))
    dsimp only at hexp
    rw [hX_card, hY_card, hcard₂, min_self, ← hT_exp] at hexp
    have hpr_real : ((4 • T - 3 • T).card : ℝ) * (T.card : ℝ) ^ 6 ≤ ((T - T).card : ℝ) ^ 7 := by
      exact_mod_cast card_four_nsmul_sub_three_nsmul_mul_pow_six_le (Finset.card_pos.mp hT_pos)
    have hT6 : ((m : ℝ) ^ 2 / (2 : ℝ) ^ 19) ^ 6 ≤ (T.card : ℝ) ^ 6 :=
      pow_le_pow_left₀ (by positivity) hT_card_ge 6
    have hexp_pow2 : (m : ℝ) ^ (5 / 2 : ℝ) / (2 : ℝ) ^ 11 ≤ ((4 • T - 3 • T).card : ℝ) := by
      simpa [show (2048 : ℝ) = (2 : ℝ) ^ 11 by norm_num] using hexp
    have hprod_le :
        ((m : ℝ) ^ (5 / 2 : ℝ) / (2 : ℝ) ^ 11) * (((m : ℝ) ^ 2 / (2 : ℝ) ^ 19) ^ 6) ≤
          ((T - T).card : ℝ) ^ 7 :=
      (mul_le_mul hexp_pow2 hT6 (by positivity) (Nat.cast_nonneg _)).trans hpr_real
    have hm_rpow_eq :
        (((m : ℝ) ^ (29 / 14 : ℝ)) ^ 7) = (m : ℝ) ^ (5 / 2 : ℝ) * ((m : ℝ) ^ 2) ^ 6 := by
      rw [← Real.rpow_natCast ((m : ℝ) ^ (29 / 14 : ℝ)) 7, ← Real.rpow_mul hm_pos_real.le,
        ← pow_mul, ← Real.rpow_natCast (m : ℝ) (2 * 6), ← Real.rpow_add hm_pos_real]
      congr 1; norm_num
    have hpow7 : ((m : ℝ) ^ (29 / 14 : ℝ) / (2 : ℝ) ^ 18) ^ 7 ≤ ((T - T).card : ℝ) ^ 7 := by
      have hden : (2 : ℝ) ^ 11 * ((2 : ℝ) ^ 19) ^ 6 ≤ ((2 : ℝ) ^ 18) ^ 7 := by
        rw [← pow_mul, ← pow_add, ← pow_mul]; exact pow_le_pow_right₀ one_le_two (by omega)
      have hlhs_eq :
          ((m : ℝ) ^ (5 / 2 : ℝ) / (2 : ℝ) ^ 11) * (((m : ℝ) ^ 2 / (2 : ℝ) ^ 19) ^ 6) =
            (((m : ℝ) ^ (29 / 14 : ℝ)) ^ 7) / ((2 : ℝ) ^ 11 * ((2 : ℝ) ^ 19) ^ 6) := by
        rw [div_pow, div_mul_div_comm, hm_rpow_eq]
      rw [div_pow]
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans
        (hlhs_eq ▸ hprod_le)
    have hTT_ge : (m : ℝ) ^ (29 / 14 : ℝ) / (2 : ℝ) ^ 18 ≤ ((T - T).card : ℝ) :=
      le_of_pow_le_pow_left₀ (by decide : 7 ≠ 0) (Nat.cast_nonneg _) hpow7
    have h1_pin : 1 ≤ (pinnedAngleSet (euclideanProd B B) q).card :=
      (pinnedAngleSet_nonempty_of_not_collinear hnot_col q).card_pos
    change (T - T).card ≤ 2 * (pinnedAngleSet (euclideanProd B B) q).card + 1 at hT_pin
    have hTT_le_pin :
        ((T - T).card : ℝ) ≤ 4 * ((pinnedAngleSet (euclideanProd B B) q).card : ℝ) := by
      exact_mod_cast (by omega : (T - T).card ≤ 4 * (pinnedAngleSet (euclideanProd B B) q).card)
    have hpin_ge_m : (m : ℝ) ^ (29 / 14 : ℝ) / (2 : ℝ) ^ 20 ≤
        ((pinnedAngleSet (euclideanProd B B) q).card : ℝ) := by
      have h20 : (2 : ℝ) ^ 20 = (2 : ℝ) ^ 18 * 4 := by norm_num
      linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < 4)).mpr
        (show (m : ℝ) ^ (29 / 14 : ℝ) / (2 : ℝ) ^ 18 ≤
            ((pinnedAngleSet (euclideanProd B B) q).card : ℝ) * 4 by linarith),
        show ((m : ℝ) ^ (29 / 14 : ℝ) / (2 : ℝ) ^ 18) / 4 =
            (m : ℝ) ^ (29 / 14 : ℝ) / (2 : ℝ) ^ 20 by rw [div_div, h20]]
    have hB_le_4m : (B.card : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast (by omega : B.card ≤ 4 * m)
    have h4_rpow : (4 : ℝ) ^ (29 / 14 : ℝ) ≤ (2 : ℝ) ^ 6 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (29 / 14 : ℝ) ≤ 3)).trans_eq
        (by norm_num)
    have hB_rpow :
        (B.card : ℝ) ^ (2 + 1 / 14 : ℝ) ≤ (2 : ℝ) ^ 6 * (m : ℝ) ^ (29 / 14 : ℝ) := by
      rw [show (2 + 1 / 14 : ℝ) = 29 / 14 by norm_num]
      calc (B.card : ℝ) ^ (29 / 14 : ℝ)
          ≤ (4 * (m : ℝ)) ^ (29 / 14 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hB_le_4m (by norm_num)
        _ = (4 : ℝ) ^ (29 / 14 : ℝ) * (m : ℝ) ^ (29 / 14 : ℝ) :=
            Real.mul_rpow (by norm_num) hm_pos_real.le
        _ ≤ (2 : ℝ) ^ 6 * (m : ℝ) ^ (29 / 14 : ℝ) :=
            mul_le_mul_of_nonneg_right h4_rpow (Real.rpow_nonneg hm_pos_real.le _)
    have hstep_c : cartesianAngleConst * (B.card : ℝ) ^ (2 + 1 / 14 : ℝ) ≤
        (m : ℝ) ^ (29 / 14 : ℝ) / (2 : ℝ) ^ 20 := by
      rw [cartesianAngleConst_def]
      calc (1 / (2 : ℝ) ^ 42) * (B.card : ℝ) ^ (2 + 1 / 14 : ℝ)
          ≤ (1 / (2 : ℝ) ^ 42) * ((2 : ℝ) ^ 6 * (m : ℝ) ^ (29 / 14 : ℝ)) :=
            mul_le_mul_of_nonneg_left hB_rpow (by positivity)
        _ = (m : ℝ) ^ (29 / 14 : ℝ) / (2 : ℝ) ^ 36 := by ring
        _ ≤ (m : ℝ) ^ (29 / 14 : ℝ) / (2 : ℝ) ^ 20 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (pow_le_pow_right₀ one_le_two (by omega))
    exact ⟨q, hq_mem, hstep_c.trans hpin_ge_m⟩

/-- **Superquadratic unpinned angle bound for planar Cartesian products**: for every finite set
`B ⊆ ℝ` with `2 ≤ B.card`, the Cartesian product `B × B` determines at least
`cartesianAngleConst * B.card ^ (2 + 1 / 14)` distinct angles. -/
theorem card_angleSet_euclideanProd_ge {B : Finset ℝ} (hB : 2 ≤ B.card) :
    cartesianAngleConst * (B.card : ℝ) ^ (2 + 1 / 14 : ℝ) ≤
      ((angleSet (euclideanProd B B)).card : ℝ) := by
  obtain ⟨q, hq_mem, hpin⟩ := exists_mem_euclideanProd_card_pinnedAngleSet_ge hB
  exact hpin.trans (Nat.cast_le.mpr (card_pinnedAngleSet_le_card_angleSet hq_mem))

/-- Combined existential-constant formulation of the unpinned and pinned superquadratic angle
lower bounds for planar Cartesian products `B × B` over all finite `B ⊆ ℝ` with `2 ≤ B.card`. -/
theorem exists_const_card_angleSet_and_pinnedAngleSet_euclideanProd_ge :
    ∃ c : ℝ, 0 < c ∧
      ∀ B : Finset ℝ, 2 ≤ B.card →
        c * (B.card : ℝ) ^ (2 + 1 / 14 : ℝ) ≤ ((angleSet (euclideanProd B B)).card : ℝ) ∧
        ∃ q ∈ euclideanProd B B,
          c * (B.card : ℝ) ^ (2 + 1 / 14 : ℝ) ≤
            ((pinnedAngleSet (euclideanProd B B) q).card : ℝ) :=
  ⟨cartesianAngleConst, cartesianAngleConst_pos, fun B hB ↦
    ⟨card_angleSet_euclideanProd_ge (B := B) hB,
      exists_mem_euclideanProd_card_pinnedAngleSet_ge (B := B) hB⟩⟩

/-- Logarithmic-factor form of the Cartesian-product pinned-angle lower bound for `2 ≤ B.card`,
with explicit denominator `(Real.log B.card) ^ (3 / 7)`. -/
theorem exists_mem_euclideanProd_card_pinnedAngleSet_ge_div_log_rpow
    {B : Finset ℝ} (hB : 2 ≤ B.card) :
    ∃ q ∈ euclideanProd B B,
      cartesianAngleConst * (Real.log 2) ^ (3 / 7 : ℝ) *
          (B.card : ℝ) ^ (2 + 1 / 14 : ℝ) / (Real.log (B.card : ℝ)) ^ (3 / 7 : ℝ) ≤
        ((pinnedAngleSet (euclideanProd B B) q).card : ℝ) := by
  obtain ⟨q, hq_mem, hpin⟩ := exists_mem_euclideanProd_card_pinnedAngleSet_ge hB
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_le : Real.log 2 ≤ Real.log (B.card : ℝ) :=
    Real.log_le_log zero_lt_two (Nat.ofNat_le_cast.mpr hB)
  have hlogB_pos : 0 < Real.log (B.card : ℝ) := hlog2_pos.trans_le hlog_le
  have hdiv_le : (Real.log 2) ^ (3 / 7 : ℝ) / (Real.log (B.card : ℝ)) ^ (3 / 7 : ℝ) ≤ 1 :=
    (div_le_one (Real.rpow_pos_of_pos hlogB_pos _)).mpr
      (Real.rpow_le_rpow hlog2_pos.le hlog_le (by norm_num))
  have hbase_nn : 0 ≤ cartesianAngleConst * (B.card : ℝ) ^ (2 + 1 / 14 : ℝ) :=
    mul_nonneg cartesianAngleConst_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine ⟨q, hq_mem, ?_⟩
  rw [show cartesianAngleConst * (Real.log 2) ^ (3 / 7 : ℝ) *
      (B.card : ℝ) ^ (2 + 1 / 14 : ℝ) / (Real.log (B.card : ℝ)) ^ (3 / 7 : ℝ) =
    ((Real.log 2) ^ (3 / 7 : ℝ) / (Real.log (B.card : ℝ)) ^ (3 / 7 : ℝ)) *
      (cartesianAngleConst * (B.card : ℝ) ^ (2 + 1 / 14 : ℝ)) by ring]
  exact (mul_le_of_le_one_left hbase_nn hdiv_le).trans hpin

/-! ### 3. Singleton and Empty Boundary Counterexamples and `3 × 3` Grid Witness -/

/-- Counterexample at `B.card = 1` showing that `2 ≤ B.card` is indispensable for the Cartesian
product angle bound: for any singleton `B : Finset ℝ` and any `c > 0`, `B × B` determines `0`
distinct and pinned angles while `c * B.card ^ (2 + 1 / 14) = c > 0`. -/
theorem not_card_angleSet_euclideanProd_ge_of_card_eq_one {B : Finset ℝ} (hB : B.card = 1)
    {c : ℝ} (hc : 0 < c) :
    (angleSet (euclideanProd B B)).card = 0 ∧
      (∀ q ∈ euclideanProd B B, (pinnedAngleSet (euclideanProd B B) q).card = 0) ∧
      ¬ (c * (B.card : ℝ) ^ (2 + 1 / 14 : ℝ) ≤
        ((angleSet (euclideanProd B B)).card : ℝ)) := by
  have hcard_prod : (euclideanProd B B).card ≤ 2 := by rw [card_euclideanProd, hB]; decide
  have hang_zero : (angleSet (euclideanProd B B)).card = 0 := by
    rw [angleSet_eq_empty_of_card_le_two hcard_prod, Finset.card_empty]
  refine ⟨hang_zero, fun q hq ↦ ?_, ?_⟩
  · have hle := card_pinnedAngleSet_le_card_angleSet hq; omega
  · rw [hang_zero, Nat.cast_zero, hB, Nat.cast_one, Real.one_rpow, mul_one]; linarith

/-- Counterexample at `B = ∅` showing that the existential pinned-angle claim `∃ q ∈ B × B, ...`
fails on the empty Cartesian product for every `c : ℝ`. -/
theorem not_exists_mem_euclideanProd_empty :
    euclideanProd (∅ : Finset ℝ) ∅ = ∅ ∧
      ∀ c : ℝ, ¬ ∃ q ∈ euclideanProd (∅ : Finset ℝ) ∅,
        c * ((∅ : Finset ℝ).card : ℝ) ^ (2 + 1 / 14 : ℝ) ≤
          ((pinnedAngleSet (euclideanProd (∅ : Finset ℝ) ∅) q).card : ℝ) := by
  refine ⟨euclideanProd_empty_left ∅, fun _ ⟨q, hq, _⟩ ↦ ?_⟩
  rw [euclideanProd_empty_left] at hq; exact Finset.notMem_empty q hq

/-- Concrete intended-domain joint witness on the `3 × 3` planar grid `B = {0, 1, 2}`: `B` has
cardinality `3 ≥ 2`, `B × B` has `9` non-collinear points, determines at least `4` distinct angles
(`0, π / 4, π / 2, π`), and satisfies the superquadratic pinned-angle bound. -/
theorem cartesianGridThree_witness :
    let B : Finset ℝ := {0, 1, 2}
    B.card = 3 ∧ 2 ≤ B.card ∧ (euclideanProd B B).card = 9 ∧
      ¬ Collinear ℝ (euclideanProd B B : Set (EuclideanSpace ℝ (Fin 2))) ∧
      4 ≤ (angleSet (euclideanProd B B)).card ∧
      ∃ q ∈ euclideanProd B B,
        cartesianAngleConst * (3 : ℝ) ^ (2 + 1 / 14 : ℝ) ≤
          ((pinnedAngleSet (euclideanProd B B) q).card : ℝ) := by
  intro B
  have hB_card : B.card = 3 := by
    dsimp only [B]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · norm_num
    · simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num
  have hB2 : 2 ≤ B.card := by omega
  have hprod_card : (euclideanProd B B).card = 9 := by rw [card_euclideanProd, hB_card]
  have h0B : (0 : ℝ) ∈ B := by simp [B]
  have h1B : (1 : ℝ) ∈ B := by simp [B]
  have h2B : (2 : ℝ) ∈ B := by simp [B]
  have hright_sub : rightIsoscelesWitness ⊆ euclideanProd B B := fun p hp ↦ by
    rw [rightIsoscelesWitness_def] at hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact euclideanPair_mem_euclideanProd.mpr ⟨h0B, h0B⟩
    · rcases Finset.mem_insert.mp hp with rfl | hp
      · exact euclideanPair_mem_euclideanProd.mpr ⟨h1B, h0B⟩
      · rw [Finset.mem_singleton.mp hp]; exact euclideanPair_mem_euclideanProd.mpr ⟨h0B, h1B⟩
  have hcol_sub : collinearTripleWitness ⊆ euclideanProd B B := fun p hp ↦ by
    rw [collinearTripleWitness_def] at hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact euclideanPair_mem_euclideanProd.mpr ⟨h0B, h0B⟩
    · rcases Finset.mem_insert.mp hp with rfl | hp
      · exact euclideanPair_mem_euclideanProd.mpr ⟨h1B, h0B⟩
      · rw [Finset.mem_singleton.mp hp]; exact euclideanPair_mem_euclideanProd.mpr ⟨h2B, h0B⟩
  have hfour_sub :
      ({0, Real.pi / 4, Real.pi / 2, Real.pi} : Finset ℝ) ⊆ angleSet (euclideanProd B B) := by
    have hr := angleSet_rightIsoscelesWitness ▸ angleSet_mono hright_sub
    have hc := angleSet_collinearTripleWitness ▸ angleSet_mono hcol_sub
    intro θ hθ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hθ
    rcases hθ with rfl | rfl | rfl | rfl
    · exact hc (by simp)
    · exact hr (by simp)
    · exact hr (by simp)
    · exact hc (by simp)
  have hfour_card : ({0, Real.pi / 4, Real.pi / 2, Real.pi} : Finset ℝ).card = 4 := by
    have hpi := Real.pi_pos
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]; linarith
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨by linarith, by linarith⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨by linarith, by linarith, by linarith⟩
  have h4_le : 4 ≤ (angleSet (euclideanProd B B)).card :=
    hfour_card ▸ Finset.card_le_card hfour_sub
  obtain ⟨q, hq_mem, hpin⟩ := exists_mem_euclideanProd_card_pinnedAngleSet_ge hB2
  rw [hB_card, Nat.cast_ofNat] at hpin
  exact ⟨hB_card, hB2, hprod_card, not_collinear_euclideanProd_self_of_two_le hB2,
    h4_le, ⟨q, hq_mem, hpin⟩⟩

end Papers.arxiv_2406_06206
