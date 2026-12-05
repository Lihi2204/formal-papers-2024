module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine Nabou, Francois Glineur, Ion
   Necoara, "Proximal gradient methods with inexact oracle of degree q for composite
   optimization", arXiv:2401.10624, https://arxiv.org/abs/2401.10624. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yassine Nabou, François Glineur, and Ion Necoara,
"Proximal gradient methods with inexact oracle of degree q for composite optimization",
arXiv:2401.10624 (arXiv:2401.10624v1), https://arxiv.org/abs/2401.10624 (Optimization Letters,
2024). Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2401_10624/README.md.
-/

public import Papers.arxiv_2401_10624.Preliminaries

import TauCeti.Analysis.Convex.Strong

/-!
# Inexact First-Order Oracles of Degree `q` and the Inexact Proximal Gradient Method

Core definitions, structural properties, and per-iteration proximal-gradient mechanics for
composite optimization `min_x F(x) + h(x)` on a real inner product space `H` using an inexact
first-order `(δ, L)`-oracle of degree `q ∈ [0, 2)`.

## Main declarations

* **Inexact first-order `(δ, L)`-oracle of degree `q` (nonconvex and convex)**:
  `Papers.arxiv_2401_10624.IsInexactOracleOfDegree`,
  `Papers.arxiv_2401_10624.IsInexactOracleOfDegree.quad_upper_bound`,
  `Papers.arxiv_2401_10624.isInexactOracleOfDegree_zero_of_lipschitz_grad`,
  `Papers.arxiv_2401_10624.IsConvexInexactOracleOfDegree`,
  `Papers.arxiv_2401_10624.IsConvexInexactOracleOfDegree.toIsInexactOracleOfDegree`,
  `Papers.arxiv_2401_10624.IsConvexInexactOracleOfDegree.quad_bounds`,
  `Papers.arxiv_2401_10624.isConvexInexactOracleOfDegree_zero_of_convexOn_lipschitz_grad`.
* **Inexact Proximal Gradient Method (I-PGM) iterates and optimality subgradients**:
  `Papers.arxiv_2401_10624.ipgmIter`, `Papers.arxiv_2401_10624.ipgmSubgrad`,
  `Papers.arxiv_2401_10624.ipgmIter_const`, `Papers.arxiv_2401_10624.ipgmIter_const_coe`,
  `Papers.arxiv_2401_10624.add_ipgmSubgrad_eq`,
  `Papers.arxiv_2401_10624.norm_ipgmIter_succ_sub_le`,
  `Papers.arxiv_2401_10624.ipgmIter_ne_top`,
  `Papers.arxiv_2401_10624.ipgmSubgrad_mem_subdifferential`,
  `Papers.arxiv_2401_10624.ipgmSubgrad_mem_innerLimitingSubdiff`.
* **Non-vacuity and sharpness witnesses**:
  `Papers.arxiv_2401_10624.isInexactOracleOfDegree_half_norm_sq_add_const`,
  `Papers.arxiv_2401_10624.not_isInexactOracleOfDegree_half_norm_sq_add_const_of_lt`,
  `Papers.arxiv_2401_10624.not_isInexactOracleOfDegree_degree_zero_half_norm_sq_add_const`,
  `Papers.arxiv_2401_10624.exists_nontrivial_isInexactOracleOfDegree`,
  `Papers.arxiv_2401_10624.exists_nontrivial_isConvexInexactOracleOfDegree_and_not`.

## Source correspondence

Read against `sn-article.tex` (`arXiv:2401.10624v1`):

* `\label{eq:def1}`, `\label{eq:inx2}` (Section 3, Definition 2, lines 163–168):
  `IsInexactOracleOfDegree`, `isInexactOracleOfDegree_def`, `isInexactOracleOfDegree_iff`,
  `IsInexactOracleOfDegree.subset`, `IsInexactOracleOfDegree.mono_delta`,
  `IsInexactOracleOfDegree.mono_L`, `IsInexactOracleOfDegree.mono`, and
  `isInexactOracleOfDegree_zero_of_lipschitz_grad`.
* `\label{algo1}` (Section 4, Algorithm 1, lines 318–329 & line 358): `ipgmIter`, `ipgmIter_def`,
  `ipgmIter_zero`, `ipgmIter_succ`, `ipgmIter_succ_eq_proximalMap`, `ipgmIter_const`,
  `ipgmIter_const_coe`, `ipgmSubgrad`, `ipgmSubgrad_def`, `add_ipgmSubgrad_eq`,
  `add_ipgmSubgrad_eq_gradMapping`, `ipgmSubgrad_eq_gradMapping_sub`, `ipgmIter_ne_top`,
  `ipgmSubgrad_mem_subdifferential`, `ipgmSubgrad_mem_innerFrechetSubdiff`, and
  `ipgmSubgrad_mem_innerLimitingSubdiff`.
* `\label{eq:inx3}` (Section 4.1, lines 341–344): `IsInexactOracleOfDegree.quad_upper_bound` and
  `IsInexactOracleOfDegree.apply_le_quad_add`.
* Section 4.1 step-displacement inequality (lines 556–560): `norm_ipgmIter_succ_sub_eq` and
  `norm_ipgmIter_succ_sub_le`.
* `\label{eq:def2}`, `\label{def:inx-q2}` (Section 4.2, Definition 3,
  lines 603–622): `IsConvexInexactOracleOfDegree`, `isConvexInexactOracleOfDegree_def`,
  `isConvexInexactOracleOfDegree_iff`, `isConvexInexactOracleOfDegree_iff_norm_sub_rev`,
  `IsConvexInexactOracleOfDegree.toIsInexactOracleOfDegree`,
  `IsConvexInexactOracleOfDegree.quad_upper_bound`, `IsConvexInexactOracleOfDegree.quad_bounds`,
  and `isConvexInexactOracleOfDegree_zero_of_convexOn_lipschitz_grad`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2401_10624

open Filter Set Topology
open scoped NNReal InnerProductSpace

/-! ### Inexact first-order `(δ, L)`-oracle of degree `q` (nonconvex setting) -/

section InexactOracle

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A map `g : H → H` is an *inexact first-order `(δ, L)`-oracle of degree `q`* for `F : H → ℝ` on
`S : Set H` if `0 ≤ δ`, `0 ≤ L`, `0 ≤ q < 2`, and
`F x - (F y + ⟪g y, x - y⟫_ℝ) ≤ (L / 2) * ‖x - y‖ ^ 2 + δ * ‖x - y‖ ^ q` for all `x, y ∈ S`. -/
def IsInexactOracleOfDegree (F : H → ℝ) (S : Set H) (δ L q : ℝ) (g : H → H) : Prop :=
  0 ≤ δ ∧ 0 ≤ L ∧ 0 ≤ q ∧ q < 2 ∧
    ∀ y ∈ S, ∀ x ∈ S, F x - (F y + ⟪g y, x - y⟫_ℝ) ≤ (L / 2) * ‖x - y‖ ^ 2 + δ * ‖x - y‖ ^ q

/-- Definitional unfolding of `IsInexactOracleOfDegree`. -/
theorem isInexactOracleOfDegree_def (F : H → ℝ) (S : Set H) (δ L q : ℝ) (g : H → H) :
    IsInexactOracleOfDegree F S δ L q g =
      (0 ≤ δ ∧ 0 ≤ L ∧ 0 ≤ q ∧ q < 2 ∧
        ∀ y ∈ S, ∀ x ∈ S,
          F x - (F y + ⟪g y, x - y⟫_ℝ) ≤ (L / 2) * ‖x - y‖ ^ 2 + δ * ‖x - y‖ ^ q) := rfl

/-- Unfolding equivalence for `IsInexactOracleOfDegree`. -/
@[simp, grind =]
theorem isInexactOracleOfDegree_iff {F : H → ℝ} {S : Set H} {δ L q : ℝ} {g : H → H} :
    IsInexactOracleOfDegree F S δ L q g ↔
      0 ≤ δ ∧ 0 ≤ L ∧ 0 ≤ q ∧ q < 2 ∧
        ∀ y ∈ S, ∀ x ∈ S,
          F x - (F y + ⟪g y, x - y⟫_ℝ) ≤ (L / 2) * ‖x - y‖ ^ 2 + δ * ‖x - y‖ ^ q := Iff.rfl

namespace IsInexactOracleOfDegree

variable {F : H → ℝ} {S S' : Set H} {δ δ' L L' q : ℝ} {g : H → H}

/-- The oracle accuracy parameter `δ` is nonnegative. -/
theorem δ_nonneg (h : IsInexactOracleOfDegree F S δ L q g) : 0 ≤ δ := h.1

/-- The curvature parameter `L` is nonnegative. -/
theorem L_nonneg (h : IsInexactOracleOfDegree F S δ L q g) : 0 ≤ L := h.2.1

/-- The oracle degree `q` is nonnegative. -/
theorem q_nonneg (h : IsInexactOracleOfDegree F S δ L q g) : 0 ≤ q := h.2.2.1

/-- The oracle degree `q` is strictly less than `2`. -/
theorem q_lt_two (h : IsInexactOracleOfDegree F S δ L q g) : q < 2 := h.2.2.2.1

/-- Strict positivity `0 < 2 - q` of the complementary exponent `2 - q`. -/
theorem two_sub_q_pos (h : IsInexactOracleOfDegree F S δ L q g) : 0 < 2 - q :=
  sub_pos.2 h.q_lt_two

/-- Degree-`q` upper model bound `F x - (F y + ⟪g y, x - y⟫_ℝ) ≤ (L / 2) * ‖x - y‖ ^ 2 +
δ * ‖x - y‖ ^ q` for `y ∈ S` and `x ∈ S`. -/
theorem upper_bound (h : IsInexactOracleOfDegree F S δ L q g) {y x : H} (hy : y ∈ S)
    (hx : x ∈ S) :
    F x - (F y + ⟪g y, x - y⟫_ℝ) ≤ (L / 2) * ‖x - y‖ ^ 2 + δ * ‖x - y‖ ^ q :=
  h.2.2.2.2 y hy x hx

/-- Rearranged upper bound `F x ≤ F y + ⟪g y, x - y⟫_ℝ + (L / 2) * ‖x - y‖ ^ 2 + δ * ‖x - y‖ ^ q`
for `y ∈ S` and `x ∈ S`. -/
theorem apply_le (h : IsInexactOracleOfDegree F S δ L q g) {y x : H} (hy : y ∈ S) (hx : x ∈ S) :
    F x ≤ F y + ⟪g y, x - y⟫_ℝ + (L / 2) * ‖x - y‖ ^ 2 + δ * ‖x - y‖ ^ q := by
  linarith [h.upper_bound hy hx]

/-- Restriction of `IsInexactOracleOfDegree` to any subset `S' ⊆ S`. -/
theorem subset (h : IsInexactOracleOfDegree F S δ L q g) (hS : S' ⊆ S) :
    IsInexactOracleOfDegree F S' δ L q g :=
  ⟨h.δ_nonneg, h.L_nonneg, h.q_nonneg, h.q_lt_two,
    fun _ hy _ hx ↦ h.upper_bound (hS hy) (hS hx)⟩

/-- Monotonicity of `IsInexactOracleOfDegree` in the accuracy parameter `δ ≤ δ'`. -/
theorem mono_delta (h : IsInexactOracleOfDegree F S δ L q g) (hδ : δ ≤ δ') :
    IsInexactOracleOfDegree F S δ' L q g :=
  ⟨h.δ_nonneg.trans hδ, h.L_nonneg, h.q_nonneg, h.q_lt_two,
    fun _ hy _ hx ↦ (h.upper_bound hy hx).trans (by gcongr)⟩

/-- Monotonicity of `IsInexactOracleOfDegree` in the curvature parameter `L ≤ L'`. -/
theorem mono_L (h : IsInexactOracleOfDegree F S δ L q g) (hL : L ≤ L') :
    IsInexactOracleOfDegree F S δ L' q g :=
  ⟨h.δ_nonneg, h.L_nonneg.trans hL, h.q_nonneg, h.q_lt_two,
    fun _ hy _ hx ↦ (h.upper_bound hy hx).trans (by gcongr)⟩

/-- Joint monotonicity of `IsInexactOracleOfDegree` in `δ ≤ δ'` and `L ≤ L'`. -/
theorem mono (h : IsInexactOracleOfDegree F S δ L q g) (hδ : δ ≤ δ') (hL : L ≤ L') :
    IsInexactOracleOfDegree F S δ' L' q g :=
  (h.mono_delta hδ).mono_L hL

/-- **Quadratic upper bound from an inexact `(δ, L)`-oracle of degree `q`:** for any `ρ > 0` and
`x, y ∈ S`,
`F x - (F y + ⟪g y, x - y⟫_ℝ) ≤ ((L + q * ρ) / 2) * ‖x - y‖ ^ 2 +
  (2 - q) * δ ^ (2 / (2 - q)) / (2 * ρ ^ (q / (2 - q)))`. -/
theorem quad_upper_bound (h : IsInexactOracleOfDegree F S δ L q g) {ρ : ℝ} (hρ : 0 < ρ)
    {y x : H} (hy : y ∈ S) (hx : x ∈ S) :
    F x - (F y + ⟪g y, x - y⟫_ℝ) ≤
      ((L + q * ρ) / 2) * ‖x - y‖ ^ 2 +
        (2 - q) * δ ^ (2 / (2 - q)) / (2 * ρ ^ (q / (2 - q))) := by
  have h1 := h.upper_bound hy hx
  have h2 := inexactOracle_rpow_le_quad_add h.δ_nonneg hρ h.q_nonneg h.q_lt_two x y
  linarith

/-- Rearranged quadratic upper bound
`F x ≤ F y + ⟪g y, x - y⟫_ℝ + ((L + q * ρ) / 2) * ‖x - y‖ ^ 2 +
  (2 - q) * δ ^ (2 / (2 - q)) / (2 * ρ ^ (q / (2 - q)))` for `ρ > 0` and `x, y ∈ S`. -/
theorem apply_le_quad_add (h : IsInexactOracleOfDegree F S δ L q g) {ρ : ℝ} (hρ : 0 < ρ)
    {y x : H} (hy : y ∈ S) (hx : x ∈ S) :
    F x ≤ F y + ⟪g y, x - y⟫_ℝ + ((L + q * ρ) / 2) * ‖x - y‖ ^ 2 +
      (2 - q) * δ ^ (2 / (2 - q)) / (2 * ρ ^ (q / (2 - q))) := by
  linarith [h.quad_upper_bound hρ hy hx]

end IsInexactOracleOfDegree

/-- Any globally `L`-smooth function `F : H → ℝ` (`0 ≤ L`) with gradient `gradF` admits an exact
`(0, L)`-oracle of every degree `q ∈ [0, 2)` on every subset `S : Set H`. -/
theorem isInexactOracleOfDegree_zero_of_lipschitz_grad {F : H → ℝ} {gradF : H → H} {L q : ℝ}
    (S : Set H) (hL : 0 ≤ L) (hq0 : 0 ≤ q) (hq2 : q < 2)
    (hderiv : ∀ z : H, HasFDerivAt F (innerSL ℝ (gradF z)) z)
    (hlip : ∀ x y : H, ‖gradF x - gradF y‖ ≤ L * ‖x - y‖) :
    IsInexactOracleOfDegree F S 0 L q gradF := by
  refine ⟨le_rfl, hL, hq0, hq2, fun y _ x _ ↦ ?_⟩
  rw [zero_mul, add_zero]
  linarith [TauCeti.apply_le_add_inner_add_div_norm_sq hderiv hlip y x]

end InexactOracle

/-! ### Convex inexact first-order `(δ, L)`-oracle of degree `q` -/

section ConvexInexactOracle

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A map `g : H → H` is a *convex inexact first-order `(δ, L)`-oracle of degree `q`* for
`F : H → ℝ` on `S : Set H` if `0 ≤ δ`, `0 ≤ L`, `0 ≤ q < 2`, and for all `x, y ∈ S`,
`0 ≤ F x - (F y + ⟪g y, x - y⟫_ℝ)` and
`F x - (F y + ⟪g y, x - y⟫_ℝ) ≤ (L / 2) * ‖x - y‖ ^ 2 + δ * ‖x - y‖ ^ q`. -/
def IsConvexInexactOracleOfDegree (F : H → ℝ) (S : Set H) (δ L q : ℝ) (g : H → H) : Prop :=
  0 ≤ δ ∧ 0 ≤ L ∧ 0 ≤ q ∧ q < 2 ∧
    ∀ y ∈ S, ∀ x ∈ S,
      0 ≤ F x - (F y + ⟪g y, x - y⟫_ℝ) ∧
        F x - (F y + ⟪g y, x - y⟫_ℝ) ≤ (L / 2) * ‖x - y‖ ^ 2 + δ * ‖x - y‖ ^ q

/-- Definitional unfolding of `IsConvexInexactOracleOfDegree`. -/
theorem isConvexInexactOracleOfDegree_def (F : H → ℝ) (S : Set H) (δ L q : ℝ) (g : H → H) :
    IsConvexInexactOracleOfDegree F S δ L q g =
      (0 ≤ δ ∧ 0 ≤ L ∧ 0 ≤ q ∧ q < 2 ∧
        ∀ y ∈ S, ∀ x ∈ S,
          0 ≤ F x - (F y + ⟪g y, x - y⟫_ℝ) ∧
            F x - (F y + ⟪g y, x - y⟫_ℝ) ≤ (L / 2) * ‖x - y‖ ^ 2 + δ * ‖x - y‖ ^ q) := rfl

/-- Unfolding equivalence for `IsConvexInexactOracleOfDegree`. -/
@[simp, grind =]
theorem isConvexInexactOracleOfDegree_iff {F : H → ℝ} {S : Set H} {δ L q : ℝ} {g : H → H} :
    IsConvexInexactOracleOfDegree F S δ L q g ↔
      0 ≤ δ ∧ 0 ≤ L ∧ 0 ≤ q ∧ q < 2 ∧
        ∀ y ∈ S, ∀ x ∈ S,
          0 ≤ F x - (F y + ⟪g y, x - y⟫_ℝ) ∧
            F x - (F y + ⟪g y, x - y⟫_ℝ) ≤ (L / 2) * ‖x - y‖ ^ 2 + δ * ‖x - y‖ ^ q := Iff.rfl

/-- Characterization of `IsConvexInexactOracleOfDegree` writing the degree-`q` error
term with reversed norm difference `‖y - x‖ ^ q`. -/
theorem isConvexInexactOracleOfDegree_iff_norm_sub_rev
    {F : H → ℝ} {S : Set H} {δ L q : ℝ} {g : H → H} :
    IsConvexInexactOracleOfDegree F S δ L q g ↔
      0 ≤ δ ∧ 0 ≤ L ∧ 0 ≤ q ∧ q < 2 ∧
        ∀ y ∈ S, ∀ x ∈ S,
          0 ≤ F x - (F y + ⟪g y, x - y⟫_ℝ) ∧
            F x - (F y + ⟪g y, x - y⟫_ℝ) ≤ (L / 2) * ‖x - y‖ ^ 2 + δ * ‖y - x‖ ^ q := by
  rw [isConvexInexactOracleOfDegree_iff]
  refine and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right' ?_)))
  exact forall₂_congr fun y _ ↦ forall₂_congr fun x _ ↦ by rw [norm_sub_rev y x]

namespace IsConvexInexactOracleOfDegree

variable {F : H → ℝ} {S S' : Set H} {δ δ' L L' q : ℝ} {g : H → H}

/-- Every convex inexact `(δ, L)`-oracle of degree `q` is an inexact `(δ, L)`-oracle of degree
`q`. -/
theorem toIsInexactOracleOfDegree (h : IsConvexInexactOracleOfDegree F S δ L q g) :
    IsInexactOracleOfDegree F S δ L q g :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun y hy x hx ↦ (h.2.2.2.2 y hy x hx).2⟩

/-- The oracle accuracy parameter `δ` is nonnegative. -/
theorem δ_nonneg (h : IsConvexInexactOracleOfDegree F S δ L q g) : 0 ≤ δ := h.1

/-- The curvature parameter `L` is nonnegative. -/
theorem L_nonneg (h : IsConvexInexactOracleOfDegree F S δ L q g) : 0 ≤ L := h.2.1

/-- The oracle degree `q` is nonnegative. -/
theorem q_nonneg (h : IsConvexInexactOracleOfDegree F S δ L q g) : 0 ≤ q := h.2.2.1

/-- The oracle degree `q` is strictly less than `2`. -/
theorem q_lt_two (h : IsConvexInexactOracleOfDegree F S δ L q g) : q < 2 := h.2.2.2.1

/-- Strict positivity `0 < 2 - q` of `2 - q`. -/
theorem two_sub_q_pos (h : IsConvexInexactOracleOfDegree F S δ L q g) : 0 < 2 - q :=
  sub_pos.2 h.q_lt_two

/-- Convex supporting-hyperplane lower bound `0 ≤ F x - (F y + ⟪g y, x - y⟫_ℝ)` on `S`. -/
theorem lower_bound (h : IsConvexInexactOracleOfDegree F S δ L q g) {y x : H} (hy : y ∈ S)
    (hx : x ∈ S) : 0 ≤ F x - (F y + ⟪g y, x - y⟫_ℝ) :=
  (h.2.2.2.2 y hy x hx).1

/-- Rearranged first-order lower bound `F y + ⟪g y, x - y⟫_ℝ ≤ F x` for `y, x ∈ S`. -/
theorem add_inner_le (h : IsConvexInexactOracleOfDegree F S δ L q g) {y x : H} (hy : y ∈ S)
    (hx : x ∈ S) : F y + ⟪g y, x - y⟫_ℝ ≤ F x :=
  sub_nonneg.1 (h.lower_bound hy hx)

/-- Degree-`q` upper model bound `F x - (F y + ⟪g y, x - y⟫_ℝ) ≤ (L / 2) * ‖x - y‖ ^ 2 +
δ * ‖x - y‖ ^ q` for `y, x ∈ S`. -/
theorem upper_bound (h : IsConvexInexactOracleOfDegree F S δ L q g) {y x : H} (hy : y ∈ S)
    (hx : x ∈ S) :
    F x - (F y + ⟪g y, x - y⟫_ℝ) ≤ (L / 2) * ‖x - y‖ ^ 2 + δ * ‖x - y‖ ^ q :=
  (h.2.2.2.2 y hy x hx).2

/-- Degree-`q` upper model bound written with `‖y - x‖ ^ q`. -/
theorem upper_bound_norm_sub_rev (h : IsConvexInexactOracleOfDegree F S δ L q g) {y x : H}
    (hy : y ∈ S) (hx : x ∈ S) :
    F x - (F y + ⟪g y, x - y⟫_ℝ) ≤ (L / 2) * ‖x - y‖ ^ 2 + δ * ‖y - x‖ ^ q := by
  rw [norm_sub_rev y x]
  exact h.upper_bound hy hx

/-- Restriction of `IsConvexInexactOracleOfDegree` to any subset `S' ⊆ S`. -/
theorem subset (h : IsConvexInexactOracleOfDegree F S δ L q g) (hS : S' ⊆ S) :
    IsConvexInexactOracleOfDegree F S' δ L q g :=
  ⟨h.δ_nonneg, h.L_nonneg, h.q_nonneg, h.q_lt_two,
    fun _ hy _ hx ↦ ⟨h.lower_bound (hS hy) (hS hx), h.upper_bound (hS hy) (hS hx)⟩⟩

/-- Monotonicity of `IsConvexInexactOracleOfDegree` in the accuracy parameter `δ ≤ δ'`. -/
theorem mono_delta (h : IsConvexInexactOracleOfDegree F S δ L q g) (hδ : δ ≤ δ') :
    IsConvexInexactOracleOfDegree F S δ' L q g :=
  ⟨h.δ_nonneg.trans hδ, h.L_nonneg, h.q_nonneg, h.q_lt_two, fun _ hy _ hx ↦
    ⟨h.lower_bound hy hx, (h.toIsInexactOracleOfDegree.mono_delta hδ).upper_bound hy hx⟩⟩

/-- Monotonicity of `IsConvexInexactOracleOfDegree` in the curvature parameter `L ≤ L'`. -/
theorem mono_L (h : IsConvexInexactOracleOfDegree F S δ L q g) (hL : L ≤ L') :
    IsConvexInexactOracleOfDegree F S δ L' q g :=
  ⟨h.δ_nonneg, h.L_nonneg.trans hL, h.q_nonneg, h.q_lt_two, fun _ hy _ hx ↦
    ⟨h.lower_bound hy hx, (h.toIsInexactOracleOfDegree.mono_L hL).upper_bound hy hx⟩⟩

/-- Joint monotonicity of `IsConvexInexactOracleOfDegree` in `δ ≤ δ'` and `L ≤ L'`. -/
theorem mono (h : IsConvexInexactOracleOfDegree F S δ L q g) (hδ : δ ≤ δ') (hL : L ≤ L') :
    IsConvexInexactOracleOfDegree F S δ' L' q g :=
  (h.mono_delta hδ).mono_L hL

/-- Quadratic upper bound for a convex inexact `(δ, L)`-oracle of degree `q` and any `ρ > 0`. -/
theorem quad_upper_bound (h : IsConvexInexactOracleOfDegree F S δ L q g) {ρ : ℝ} (hρ : 0 < ρ)
    {y x : H} (hy : y ∈ S) (hx : x ∈ S) :
    F x - (F y + ⟪g y, x - y⟫_ℝ) ≤
      ((L + q * ρ) / 2) * ‖x - y‖ ^ 2 +
        (2 - q) * δ ^ (2 / (2 - q)) / (2 * ρ ^ (q / (2 - q))) :=
  h.toIsInexactOracleOfDegree.quad_upper_bound hρ hy hx

/-- **Two-sided quadratic sandwich for a convex inexact `(δ, L)`-oracle of degree `q`:** for any
`ρ > 0` and `x, y ∈ S`,
`0 ≤ F x - (F y + ⟪g y, x - y⟫_ℝ)` and
`F x - (F y + ⟪g y, x - y⟫_ℝ) ≤ ((L + q * ρ) / 2) * ‖x - y‖ ^ 2 +
  (2 - q) * δ ^ (2 / (2 - q)) / (2 * ρ ^ (q / (2 - q)))`. -/
theorem quad_bounds (h : IsConvexInexactOracleOfDegree F S δ L q g) {ρ : ℝ} (hρ : 0 < ρ)
    {y x : H} (hy : y ∈ S) (hx : x ∈ S) :
    0 ≤ F x - (F y + ⟪g y, x - y⟫_ℝ) ∧
      F x - (F y + ⟪g y, x - y⟫_ℝ) ≤
        ((L + q * ρ) / 2) * ‖x - y‖ ^ 2 +
          (2 - q) * δ ^ (2 / (2 - q)) / (2 * ρ ^ (q / (2 - q))) :=
  ⟨h.lower_bound hy hx, h.quad_upper_bound hρ hy hx⟩

end IsConvexInexactOracleOfDegree

/-- Any `F : H → ℝ` that is convex on `S` and globally `L`-smooth (`0 ≤ L`) with gradient `gradF`
admits an exact `(0, L)` convex oracle of every degree `q ∈ [0, 2)` on `S`. -/
theorem isConvexInexactOracleOfDegree_zero_of_convexOn_lipschitz_grad {F : H → ℝ} {gradF : H → H}
    {S : Set H} {L q : ℝ} (hconv : ConvexOn ℝ S F) (hL : 0 ≤ L) (hq0 : 0 ≤ q) (hq2 : q < 2)
    (hderiv : ∀ z : H, HasFDerivAt F (innerSL ℝ (gradF z)) z)
    (hlip : ∀ x y : H, ‖gradF x - gradF y‖ ≤ L * ‖x - y‖) :
    IsConvexInexactOracleOfDegree F S 0 L q gradF := by
  have hinex := isInexactOracleOfDegree_zero_of_lipschitz_grad S hL hq0 hq2 hderiv hlip
  refine ⟨le_rfl, hL, hq0, hq2, fun y hy x hx ↦ ⟨?_, hinex.upper_bound hy hx⟩⟩
  have hlow := (strongConvexOn_zero.2 hconv).add_add_le_of_hasFDerivWithinAt hy hx
    (hderiv y).hasFDerivWithinAt
  simp only [innerSL_apply_apply, zero_div, zero_mul, add_zero] at hlow
  linarith

end ConvexInexactOracle

/-! ### Inexact Proximal Gradient Method (I-PGM) iterates and optimality subgradients -/

section IPGMDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Per-iteration Inexact Proximal Gradient Method (I-PGM) iterate sequence starting at `x₀ : H`
with per-step oracle fields `g : ℕ → H → H`, regularizer `h : H → EReal`, and stepsizes
`α : ℕ → ℝ`:
`x_0 = x₀` and `x_{k+1} = proxGradStep (g k) h (Real.toNNReal (α k)) x_k`. -/
def ipgmIter (g : ℕ → H → H) (h : H → EReal) (α : ℕ → ℝ) (x₀ : H) : ℕ → H
  | 0 => x₀
  | k + 1 => TauCeti.proxGradStep (g k) h (Real.toNNReal (α k)) (ipgmIter g h α x₀ k)

/-- Initial iterate `ipgmIter g h α x₀ 0 = x₀`. -/
@[simp, grind =]
theorem ipgmIter_zero (g : ℕ → H → H) (h : H → EReal) (α : ℕ → ℝ) (x₀ : H) :
    ipgmIter g h α x₀ 0 = x₀ := rfl

/-- Successor step `ipgmIter g h α x₀ (k + 1) = proxGradStep (g k) h (Real.toNNReal (α k))
(ipgmIter g h α x₀ k)`. -/
@[simp, grind =]
theorem ipgmIter_succ (g : ℕ → H → H) (h : H → EReal) (α : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    ipgmIter g h α x₀ (k + 1) =
      TauCeti.proxGradStep (g k) h (Real.toNNReal (α k)) (ipgmIter g h α x₀ k) := rfl

/-- Recursive `Nat.casesOn` unfolding of `ipgmIter`. -/
theorem ipgmIter_def (g : ℕ → H → H) (h : H → EReal) (α : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    ipgmIter g h α x₀ k =
      Nat.casesOn k x₀
        (fun m ↦ TauCeti.proxGradStep (g m) h (Real.toNNReal (α m)) (ipgmIter g h α x₀ m)) := by
  cases k <;> rfl

/-- For `0 ≤ α k`, `ipgmIter g h α x₀ (k + 1)` equals
`TauCeti.proximalMap h (Real.toNNReal (α k)) (ipgmIter g h α x₀ k - α k • g k (ipgmIter ... k))`. -/
theorem ipgmIter_succ_eq_proximalMap (g : ℕ → H → H) (h : H → EReal) {α : ℕ → ℝ} (x₀ : H)
    {k : ℕ} (hα : 0 ≤ α k) :
    ipgmIter g h α x₀ (k + 1) =
      TauCeti.proximalMap h (Real.toNNReal (α k))
        (ipgmIter g h α x₀ k - α k • g k (ipgmIter g h α x₀ k)) := by
  rw [ipgmIter_succ, TauCeti.proxGradStep_def, Real.coe_toNNReal (α k) hα]

/-- When the oracle `g₀` and stepsize `α₀ : ℝ` are iteration-invariant, `ipgmIter` reduces to
`TauCeti.proxGradIter g₀ h (Real.toNNReal α₀) x₀`. -/
theorem ipgmIter_const (g₀ : H → H) (h : H → EReal) (α₀ : ℝ) (x₀ : H) (k : ℕ) :
    ipgmIter (fun _ ↦ g₀) h (fun _ ↦ α₀) x₀ k =
      TauCeti.proxGradIter g₀ h (Real.toNNReal α₀) x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ipgmIter_succ, TauCeti.proxGradIter_succ, ih]

/-- When the oracle `g₀` and nonnegative stepsize `(γ : ℝ)` (`γ : ℝ≥0`) are iteration-invariant,
`ipgmIter` reduces to `TauCeti.proxGradIter g₀ h γ x₀`. -/
@[simp]
theorem ipgmIter_const_coe (g₀ : H → H) (h : H → EReal) (γ : ℝ≥0) (x₀ : H) (k : ℕ) :
    ipgmIter (fun _ ↦ g₀) h (fun _ ↦ (γ : ℝ)) x₀ k = TauCeti.proxGradIter g₀ h γ x₀ k := by
  rw [ipgmIter_const, Real.toNNReal_coe]

/-- For proper `h`, `h (ipgmIter g h α x₀ k)` is never `⊥`. -/
theorem ipgmIter_ne_bot (g : ℕ → H → H) {h : H → EReal} (α : ℕ → ℝ) (hh : TauCeti.IsProper h)
    (x₀ : H) (k : ℕ) : h (ipgmIter g h α x₀ k) ≠ ⊥ :=
  hh.ne_bot _

/-- Proximal optimality subgradient `p_{k+1}` at iteration `k` of I-PGM:
`p_{k+1} = -(α k)⁻¹ • (x_{k+1} - x_k) - g k x_k`. -/
def ipgmSubgrad (g : ℕ → H → H) (h : H → EReal) (α : ℕ → ℝ) (x₀ : H) (k : ℕ) : H :=
  -(α k)⁻¹ • (ipgmIter g h α x₀ (k + 1) - ipgmIter g h α x₀ k) - g k (ipgmIter g h α x₀ k)

/-- Definitional unfolding of `ipgmSubgrad`. -/
theorem ipgmSubgrad_def (g : ℕ → H → H) (h : H → EReal) (α : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    ipgmSubgrad g h α x₀ k =
      -(α k)⁻¹ • (ipgmIter g h α x₀ (k + 1) - ipgmIter g h α x₀ k) -
        g k (ipgmIter g h α x₀ k) := rfl

/-- Exact I-PGM gradient-mapping decomposition:
`g k (ipgmIter g h α x₀ k) + ipgmSubgrad g h α x₀ k =
  -(α k)⁻¹ • (ipgmIter g h α x₀ (k + 1) - ipgmIter g h α x₀ k)`. -/
@[simp, grind =]
theorem add_ipgmSubgrad_eq (g : ℕ → H → H) (h : H → EReal) (α : ℕ → ℝ) (x₀ : H) (k : ℕ) :
    g k (ipgmIter g h α x₀ k) + ipgmSubgrad g h α x₀ k =
      -(α k)⁻¹ • (ipgmIter g h α x₀ (k + 1) - ipgmIter g h α x₀ k) := by
  rw [ipgmSubgrad_def, add_sub_cancel]

/-- For `0 < α k`, `g k (ipgmIter g h α x₀ k) + ipgmSubgrad g h α x₀ k` agrees with
`TauCeti.gradMapping (g k) h (Real.toNNReal (α k)) (ipgmIter g h α x₀ k)`. -/
theorem add_ipgmSubgrad_eq_gradMapping (g : ℕ → H → H) (h : H → EReal) {α : ℕ → ℝ} (x₀ : H)
    {k : ℕ} (hα : 0 < α k) :
    g k (ipgmIter g h α x₀ k) + ipgmSubgrad g h α x₀ k =
      TauCeti.gradMapping (g k) h (Real.toNNReal (α k)) (ipgmIter g h α x₀ k) := by
  have hγ : 0 < Real.toNNReal (α k) := Real.toNNReal_pos.2 hα
  rw [add_ipgmSubgrad_eq, TauCeti.gradMapping_of_pos (g k) h hγ, Real.coe_toNNReal (α k) hα.le,
    ipgmIter_succ, neg_smul, ← smul_neg, neg_sub]

/-- For `0 < α k`, `ipgmSubgrad g h α x₀ k` equals
`TauCeti.gradMapping (g k) h (Real.toNNReal (α k)) (ipgmIter g h α x₀ k) - g k (ipgmIter ... k)`. -/
theorem ipgmSubgrad_eq_gradMapping_sub (g : ℕ → H → H) (h : H → EReal) {α : ℕ → ℝ} (x₀ : H)
    {k : ℕ} (hα : 0 < α k) :
    ipgmSubgrad g h α x₀ k =
      TauCeti.gradMapping (g k) h (Real.toNNReal (α k)) (ipgmIter g h α x₀ k) -
        g k (ipgmIter g h α x₀ k) := by
  rw [← add_ipgmSubgrad_eq_gradMapping g h x₀ hα, add_sub_cancel_left]

/-- For `α k ≠ 0`, `ipgmIter g h α x₀ (k + 1) - ipgmIter g h α x₀ k =
-(α k) • (g k (ipgmIter g h α x₀ k) + ipgmSubgrad g h α x₀ k)`. -/
theorem ipgmIter_succ_sub_eq (g : ℕ → H → H) (h : H → EReal) {α : ℕ → ℝ} (x₀ : H) {k : ℕ}
    (hα : α k ≠ 0) :
    ipgmIter g h α x₀ (k + 1) - ipgmIter g h α x₀ k =
      -(α k) • (g k (ipgmIter g h α x₀ k) + ipgmSubgrad g h α x₀ k) := by
  rw [add_ipgmSubgrad_eq, neg_smul, neg_smul, smul_neg, neg_neg, smul_inv_smul₀ hα]

/-- For `0 < α k`, `‖ipgmIter g h α x₀ (k + 1) - ipgmIter g h α x₀ k‖ =
α k * ‖g k (ipgmIter g h α x₀ k) + ipgmSubgrad g h α x₀ k‖`. -/
theorem norm_ipgmIter_succ_sub_eq (g : ℕ → H → H) (h : H → EReal) {α : ℕ → ℝ} (x₀ : H) {k : ℕ}
    (hα : 0 < α k) :
    ‖ipgmIter g h α x₀ (k + 1) - ipgmIter g h α x₀ k‖ =
      α k * ‖g k (ipgmIter g h α x₀ k) + ipgmSubgrad g h α x₀ k‖ := by
  rw [ipgmIter_succ_sub_eq g h x₀ hα.ne', neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg hα.le]

/-- **I-PGM step-displacement bound:** if `0 < L`, `0 ≤ q`, `0 ≤ ρ`, `0 < α k`, and
`α k ≤ 1 / (L + q * ρ)`, then
`‖ipgmIter g h α x₀ (k + 1) - ipgmIter g h α x₀ k‖ ≤
  L⁻¹ * ‖g k (ipgmIter g h α x₀ k) + ipgmSubgrad g h α x₀ k‖`. -/
theorem norm_ipgmIter_succ_sub_le (g : ℕ → H → H) (h : H → EReal) {α : ℕ → ℝ} (x₀ : H) {k : ℕ}
    {L q ρ : ℝ} (hL : 0 < L) (hq : 0 ≤ q) (hρ : 0 ≤ ρ) (hα_pos : 0 < α k)
    (hα_le : α k ≤ 1 / (L + q * ρ)) :
    ‖ipgmIter g h α x₀ (k + 1) - ipgmIter g h α x₀ k‖ ≤
      L⁻¹ * ‖g k (ipgmIter g h α x₀ k) + ipgmSubgrad g h α x₀ k‖ := by
  rw [norm_ipgmIter_succ_sub_eq g h x₀ hα_pos]
  have hα_le_inv : α k ≤ L⁻¹ := by
    refine hα_le.trans ?_
    rw [← one_div]
    exact one_div_le_one_div_of_le hL (by linarith [mul_nonneg hq hρ])
  exact mul_le_mul_of_nonneg_right hα_le_inv (norm_nonneg _)

end IPGMDefs

section IPGMComplete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Under Hilbert proximal hypotheses and `0 < α k`, `h (ipgmIter g h α x₀ (k + 1)) ≠ ⊤`. -/
theorem ipgmIter_succ_ne_top (g : ℕ → H → H) {h : H → EReal} {α : ℕ → ℝ}
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (x₀ : H) {k : ℕ} (hα : 0 < α k) :
    h (ipgmIter g h α x₀ (k + 1)) ≠ ⊤ := by
  rw [ipgmIter_succ]
  exact TauCeti.apply_proxGradStep_ne_top (g k) hh hlsc hconv (Real.toNNReal_pos.2 hα) _

/-- **Effective-domain invariance of I-PGM iterates:** if `h` is proper, lower semicontinuous, and
convex on a complete real inner product space `H`, `h x₀ ≠ ⊤`, and `0 < α j` for all `j`, then
`h (ipgmIter g h α x₀ k) ≠ ⊤` for all `k : ℕ`. -/
theorem ipgmIter_ne_top (g : ℕ → H → H) {h : H → EReal} {α : ℕ → ℝ}
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) {x₀ : H} (hx₀ : h x₀ ≠ ⊤)
    (hα : ∀ j, 0 < α j) (k : ℕ) :
    h (ipgmIter g h α x₀ k) ≠ ⊤ := by
  induction k with
  | zero => exact hx₀
  | succ k _ => exact ipgmIter_succ_ne_top g hh hlsc hconv x₀ (hα k)

/-- **Proximal subdifferential optimality of `ipgmSubgrad`:** for proper lower semicontinuous
convex `h` on a complete real inner product space `H` and `0 < α k`,
`ipgmSubgrad g h α x₀ k ∈ TauCeti.subdifferential (innerₗ H) h (ipgmIter g h α x₀ (k + 1))`. -/
theorem ipgmSubgrad_mem_subdifferential (g : ℕ → H → H) {h : H → EReal} {α : ℕ → ℝ}
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (x₀ : H) {k : ℕ} (hα : 0 < α k) :
    ipgmSubgrad g h α x₀ k ∈
      TauCeti.subdifferential (innerₗ H) h (ipgmIter g h α x₀ (k + 1)) := by
  rw [ipgmSubgrad_eq_gradMapping_sub g h x₀ hα, ipgmIter_succ]
  exact TauCeti.gradMapping_sub_mem_subdifferential (g k) hh hlsc hconv (Real.toNNReal_pos.2 hα) _

/-- Under Hilbert proximal hypotheses and `0 < α k`, `ipgmSubgrad g h α x₀ k` belongs to
`VariationalAnalysis.innerFrechetSubdiff h (ipgmIter g h α x₀ (k + 1))`. -/
theorem ipgmSubgrad_mem_innerFrechetSubdiff (g : ℕ → H → H) {h : H → EReal} {α : ℕ → ℝ}
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (x₀ : H) {k : ℕ} (hα : 0 < α k) :
    ipgmSubgrad g h α x₀ k ∈
      VariationalAnalysis.innerFrechetSubdiff h (ipgmIter g h α x₀ (k + 1)) :=
  subdifferential_subset_innerFrechetSubdiff h _
    (ipgmSubgrad_mem_subdifferential g hh hlsc hconv x₀ hα)

/-- Under Hilbert proximal hypotheses and `0 < α k`, `ipgmSubgrad g h α x₀ k` belongs to
`VariationalAnalysis.innerLimitingSubdiff h (ipgmIter g h α x₀ (k + 1))`. -/
theorem ipgmSubgrad_mem_innerLimitingSubdiff (g : ℕ → H → H) {h : H → EReal} {α : ℕ → ℝ}
    (hh : TauCeti.IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (x₀ : H) {k : ℕ} (hα : 0 < α k) :
    ipgmSubgrad g h α x₀ k ∈
      VariationalAnalysis.innerLimitingSubdiff h (ipgmIter g h α x₀ (k + 1)) :=
  VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff h _
    (ipgmSubgrad_mem_innerFrechetSubdiff g hh hlsc hconv x₀ hα)

end IPGMComplete

/-! ### Non-vacuity and sharpness benchmark witnesses -/

section Benchmarks

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For the quadratic objective `x ↦ (1 / 2) * ‖x‖ ^ 2` on `H`, perturbing the exact gradient by
any constant bias vector `u : H` yields a global `(‖u‖, 1)`-oracle of degree `q = 1`. -/
theorem isInexactOracleOfDegree_half_norm_sq_add_const (u : H) :
    IsInexactOracleOfDegree (fun x : H ↦ (1 / 2) * ‖x‖ ^ 2) univ ‖u‖ 1 1 (fun y ↦ y + u) := by
  refine ⟨norm_nonneg u, zero_le_one, zero_le_one, one_lt_two, fun y _ x _ ↦ ?_⟩
  have hsq : ‖x‖ ^ 2 - ‖y‖ ^ 2 - 2 * ⟪y, x - y⟫_ℝ = ‖x - y‖ ^ 2 := by
    have h1 := norm_add_sq_real (x - y) y
    rw [sub_add_cancel, real_inner_comm] at h1
    linarith
  have hcs : -⟪u, x - y⟫_ℝ ≤ ‖u‖ * ‖x - y‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm u (x - y))
  rw [inner_add_left, Real.rpow_one]
  linarith

/-- Sharpness of the accuracy `‖u‖` at degree `q = 1`: for any `δ < ‖u‖`, `y ↦ y + u` fails to be
a `(δ, 1)`-oracle of degree `1` for `x ↦ (1 / 2) * ‖x‖ ^ 2` on `univ`. -/
theorem not_isInexactOracleOfDegree_half_norm_sq_add_const_of_lt {u : H} {δ : ℝ} (hδ : δ < ‖u‖) :
    ¬ IsInexactOracleOfDegree (fun x : H ↦ (1 / 2) * ‖x‖ ^ 2) univ δ 1 1 (fun y ↦ y + u) := by
  intro horacle
  have hu_pos : 0 < ‖u‖ := horacle.δ_nonneg.trans_lt hδ
  have hbd := horacle.upper_bound (mem_univ (0 : H)) (mem_univ (-u))
  simp only [zero_add, norm_neg, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, sub_zero, inner_neg_right, real_inner_self_eq_norm_sq, Real.rpow_one]
    at hbd
  have hmul : ‖u‖ * ‖u‖ ≤ δ * ‖u‖ := by nlinarith
  linarith [le_of_mul_le_mul_right hmul hu_pos]

/-- Failure of degree `q = 0` on an unbounded domain: for any nonzero bias `u ≠ 0` and any accuracy
`δ : ℝ`, `y ↦ y + u` is not a `(δ, 1)`-oracle of degree `0` for `x ↦ (1 / 2) * ‖x‖ ^ 2` on `univ`.
-/
theorem not_isInexactOracleOfDegree_degree_zero_half_norm_sq_add_const {u : H} (hu : u ≠ 0)
    (δ : ℝ) :
    ¬ IsInexactOracleOfDegree (fun x : H ↦ (1 / 2) * ‖x‖ ^ 2) univ δ 1 0 (fun y ↦ y + u) := by
  intro horacle
  have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hu)
  let t : ℝ := (δ + 1) / ‖u‖ ^ 2
  have ht_pos : 0 < t := div_pos (by linarith [horacle.δ_nonneg]) hu_pos
  have hbd := horacle.upper_bound (mem_univ (0 : H)) (mem_univ (-(t • u)))
  simp only [zero_add, norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero, inner_neg_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, Real.rpow_zero, mul_one] at hbd
  have hcancel : t * ‖u‖ ^ 2 = δ + 1 := div_mul_cancel₀ (δ + 1) hu_pos.ne'
  have hsq : (t * ‖u‖) ^ 2 = t ^ 2 * ‖u‖ ^ 2 := by ring
  linarith

/-- On any nontrivial real inner product space `H`, there exist `F : H → ℝ`, an inexact gradient
field `g : H → H`, and `δ > 0` admitting a `(δ, 1)`-oracle of degree `1` on `univ` while admitting
neither an exact `(0, 1)`-oracle of degree `1` nor any `(δ₀, 1)`-oracle of degree `0` on `univ`. -/
theorem exists_nontrivial_isInexactOracleOfDegree [Nontrivial H] :
    ∃ (F : H → ℝ) (g : H → H) (δ : ℝ),
      0 < δ ∧
        IsInexactOracleOfDegree F univ δ 1 1 g ∧
        ¬ IsInexactOracleOfDegree F univ 0 1 1 g ∧
        ∀ δ₀ : ℝ, ¬ IsInexactOracleOfDegree F univ δ₀ 1 0 g := by
  obtain ⟨u, hu⟩ := exists_ne (0 : H)
  refine ⟨fun x ↦ (1 / 2) * ‖x‖ ^ 2, fun y ↦ y + u, ‖u‖, norm_pos_iff.2 hu,
    isInexactOracleOfDegree_half_norm_sq_add_const u,
    not_isInexactOracleOfDegree_half_norm_sq_add_const_of_lt (norm_pos_iff.2 hu),
    not_isInexactOracleOfDegree_degree_zero_half_norm_sq_add_const hu⟩

/-- On any nontrivial real inner product space `H`, `x ↦ (1 / 2) * ‖x‖ ^ 2` with `id` satisfies
`IsConvexInexactOracleOfDegree` for every `q ∈ [0, 2)`, whereas the nonconvex quadratic
`x ↦ -(1 / 2) * ‖x‖ ^ 2` with `y ↦ -y` fails `IsConvexInexactOracleOfDegree` for all `δ, L, q`. -/
theorem exists_nontrivial_isConvexInexactOracleOfDegree_and_not [Nontrivial H] {q : ℝ}
    (hq0 : 0 ≤ q) (hq2 : q < 2) :
    IsConvexInexactOracleOfDegree (fun x : H ↦ (1 / 2) * ‖x‖ ^ 2) univ 0 1 q id ∧
      ∀ δ L : ℝ, ¬ IsConvexInexactOracleOfDegree
        (fun x : H ↦ -(1 / 2) * ‖x‖ ^ 2) univ δ L q (fun y ↦ -y) := by
  constructor
  · refine ⟨le_rfl, zero_le_one, hq0, hq2, fun y _ x _ ↦ ?_⟩
    have hsq : (1 / 2 : ℝ) * ‖x‖ ^ 2 - ((1 / 2) * ‖y‖ ^ 2 + ⟪y, x - y⟫_ℝ) =
        (1 / 2) * ‖x - y‖ ^ 2 := by
      have h1 := norm_add_sq_real (x - y) y
      rw [sub_add_cancel, real_inner_comm] at h1
      linarith
    simp only [id_eq, zero_mul, add_zero]
    exact ⟨by linarith [sq_nonneg ‖x - y‖], by linarith⟩
  · intro δ L hconv
    obtain ⟨u, hu⟩ := exists_ne (0 : H)
    have hlow := hconv.lower_bound (mem_univ (0 : H)) (mem_univ u)
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      neg_zero, inner_zero_left, add_zero, sub_zero] at hlow
    linarith [sq_pos_of_pos (norm_pos_iff.2 hu)]

end Benchmarks

end Papers.arxiv_2401_10624
