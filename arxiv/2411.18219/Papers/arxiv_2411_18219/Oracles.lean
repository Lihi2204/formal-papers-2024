/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaap Eising, Florian Dörfler, "On analysis
   of open optimization algorithms", arXiv:2411.18219, https://arxiv.org/abs/2411.18219.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_18219.LMIs
public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.FirstOrder.ConvexProjection
public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Oracle Properties, Variational Characterizations, and Quadratic Supply Equivalences

This module establishes the Section 4.1 and Section 6 oracle characterizations from Jaap Eising
and Florian Dörfler, *"On analysis of open optimization algorithms"* (`arXiv:2411.18219`),
connecting canonical operator and variational predicates to the quadratic incremental supply rates
defined in `Papers.arxiv_2411_18219.LMIs` under standard Lean axioms.

## Main declarations

* **Operator & dot-product links**: `lipschitz_sq_iff_lipschitzWith`,
  `isStronglyMonotoneOperator_iff_dotProduct`, `isFirmlyNonexpansive_iff_dotProduct`.
* **Section 4.1 Lemma (gradient, proximal, and projection oracles)**:
  `strongConvexOn_iff_isStronglyMonotoneOperator_of_hasFDerivAt`,
  `strongConvexOn_iff_isStronglyMonotoneOperator_gradient`,
  `convexOn_iff_isMonotoneOperator_gradient`, `isFirmlyNonexpansive_proximalMap_of_continuous`,
  `isFirmlyNonexpansive_proximalMap`, `eq_proximalMap_one_iff_isMin_of_continuous`,
  `eq_proximalMap_one_iff_isMin`, `isFirmlyNonexpansive_convexProj`, `eq_convexProj_iff_isMinOn`.
* **Quadratic supply equivalences**: `isStronglyMonotoneOperator_iff_quadSupply`,
  `isFirmlyNonexpansive_iff_quadSupply`, `lipschitz_sq_iff_quadSupply`,
  `lipschitzWith_iff_quadSupply`,
  `quadSupply_cocoerciveSectorSupplyMatrix_le_zero_of_hasFDerivAt`,
  `quadSupply_cocoerciveSectorSupplyMatrix_le_zero`.

## Source correspondence

Read against `onlineopt.tex` (`arXiv:2411.18219`):
* Section 2 (lines 236–240): variational definitions of Euclidean projection and proximal
  operator (`eq_convexProj_iff_isMinOn`, `eq_proximalMap_one_iff_isMin`).
* Section 4.1 (`\label{ssec:oracles}`, lines 354–386, Lemma 1 and `\eqref{eq:mu str mon in quad
  form}`): all operator characterizations and quadratic supply equivalences.
* Section 6 (lines 577–578): cocoercive-sector supply bound for gradients of strongly convex
  smooth potentials (`quadSupply_cocoerciveSectorSupplyMatrix_le_zero`).

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2411_18219

/-! ### Operator and dot-product links -/

section OracleLinks

private lemma dotProduct_ofLp_eq_inner {q : ℕ} (u v : EuclideanSpace ℝ (Fin q)) :
    u.ofLp ⬝ᵥ v.ofLp = ⟪u, v⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- Squared-norm Lipschitz inequality `‖φ x₁ - φ x₂‖² ≤ L² ‖x₁ - x₂‖²` is equivalent to
`LipschitzWith (Real.toNNReal L) φ` whenever `0 ≤ L`. -/
theorem lipschitz_sq_iff_lipschitzWith {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] {L : ℝ} (hL : 0 ≤ L) (φ : E → F) :
    (∀ x₁ x₂ : E, ‖φ x₁ - φ x₂‖ ^ 2 ≤ L ^ 2 * ‖x₁ - x₂‖ ^ 2) ↔
      LipschitzWith (Real.toNNReal L) φ := by
  rw [lipschitzWith_iff_dist_le_mul]
  simp only [Real.coe_toNNReal L hL, dist_eq_norm]
  refine forall₂_congr fun x₁ x₂ ↦ ?_
  have hsq : ‖φ x₁ - φ x₂‖ ≤ L * ‖x₁ - x₂‖ ↔
      ‖φ x₁ - φ x₂‖ ^ 2 ≤ (L * ‖x₁ - x₂‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))).symm
  rw [hsq, mul_pow]

/-- Strong monotonicity on `EuclideanSpace ℝ (Fin q)` in transpose dot-product form
`(φ x₁ - φ x₂)ᵀ (x₁ - x₂) ≥ μ ‖x₁ - x₂‖²`. -/
theorem isStronglyMonotoneOperator_iff_dotProduct {q : ℕ} {μ : ℝ}
    {φ : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)} :
    IsStronglyMonotoneOperator μ φ ↔
      ∀ x₁ x₂ : EuclideanSpace ℝ (Fin q),
        μ * ‖x₁ - x₂‖ ^ 2 ≤ (φ x₁ - φ x₂).ofLp ⬝ᵥ (x₁ - x₂).ofLp := by
  simp only [isStronglyMonotoneOperator_iff, dotProduct_ofLp_eq_inner]

/-- Firm nonexpansiveness on `EuclideanSpace ℝ (Fin q)` in transpose dot-product form
`(φ x₁ - φ x₂)ᵀ (x₁ - x₂) ≥ ‖φ x₁ - φ x₂‖²`. -/
theorem isFirmlyNonexpansive_iff_dotProduct {q : ℕ}
    {φ : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)} :
    IsFirmlyNonexpansive φ ↔
      ∀ x₁ x₂ : EuclideanSpace ℝ (Fin q),
        ‖φ x₁ - φ x₂‖ ^ 2 ≤ (φ x₁ - φ x₂).ofLp ⬝ᵥ (x₁ - x₂).ofLp := by
  simp only [isFirmlyNonexpansive_iff_isCocoercive_one, isCocoercive_iff, one_mul,
    dotProduct_ofLp_eq_inner]

end OracleLinks

/-! ### Oracle characterizations (gradient, proximal, and projection) -/

section SectionFourOneLemmas

private lemma hasFDerivAt_innerSL_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {c : E → ℝ} (hc : Differentiable ℝ c) (z : E) :
    HasFDerivAt c (innerSL ℝ (gradient c z)) z := by
  refine ((hc z).hasGradientAt.hasFDerivAt).congr_fderiv ?_
  ext v
  simp

private lemma first_order_of_isMonotoneOperator {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {h : E → ℝ} {gh : E → E}
    (hh : ∀ z : E, HasFDerivAt h (innerSL ℝ (gh z)) z)
    (hmono : IsMonotoneOperator gh) (u v : E) :
    h u + ⟪gh u, v - u⟫_ℝ ≤ h v := by
  let ψ : ℝ → ℝ := fun t ↦ -h (u + t • (v - u))
  let B : ℝ → ℝ := fun t ↦ -(h u + t * ⟪gh u, v - u⟫_ℝ)
  have hψ : ∀ t : ℝ, HasDerivAt ψ (-⟪gh (u + t • (v - u)), v - u⟫_ℝ) t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ u + s • (v - u)) (v - u) t := by
      simpa using ((hasDerivAt_id t).smul_const (v - u)).const_add u
    have hcomp : HasDerivAt (fun s : ℝ ↦ h (u + s • (v - u)))
        ⟪gh (u + t • (v - u)), v - u⟫_ℝ t := by
      simpa [Function.comp_def] using (hh (u + t • (v - u))).comp_hasDerivAt t hline
    exact hcomp.neg
  have hB : ∀ t : ℝ, HasDerivAt B (-⟪gh u, v - u⟫_ℝ) t := fun t ↦ by
    have hid : HasDerivAt (fun s : ℝ ↦ h u + s * ⟪gh u, v - u⟫_ℝ) ⟪gh u, v - u⟫_ℝ t := by
      simpa using ((hasDerivAt_id t).mul_const ⟪gh u, v - u⟫_ℝ).const_add (h u)
    exact hid.neg
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      -⟪gh (u + t • (v - u)), v - u⟫_ℝ ≤ -⟪gh u, v - u⟫_ℝ := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · simp
    · have hmon : 0 ≤ ⟪gh (u + t • (v - u)) - gh u, (u + t • (v - u)) - u⟫_ℝ :=
        hmono (u + t • (v - u)) u
      rw [add_sub_cancel_left, real_inner_smul_right] at hmon
      have hnonneg : 0 ≤ ⟪gh (u + t • (v - u)) - gh u, v - u⟫_ℝ :=
        nonneg_of_mul_nonneg_right hmon ht_pos
      rw [inner_sub_left] at hnonneg
      linarith
  have hle := image_le_of_deriv_right_le_deriv_boundary
    (fun t _ ↦ (hψ t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hψ t).hasDerivWithinAt) (by simp [ψ, B])
    (fun t _ ↦ (hB t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hB t).hasDerivWithinAt) hbound (Set.right_mem_Icc.2 zero_le_one)
  simp only [ψ, B, one_smul, add_sub_cancel, one_mul] at hle
  linarith

private lemma convexOn_univ_of_isMonotoneOperator {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {h : E → ℝ} {gh : E → E}
    (hh : ∀ z : E, HasFDerivAt h (innerSL ℝ (gh z)) z)
    (hmono : IsMonotoneOperator gh) :
    ConvexOn ℝ Set.univ h := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set z : E := a • x + b • y
  have hx := first_order_of_isMonotoneOperator hh hmono z x
  have hy := first_order_of_isMonotoneOperator hh hmono z y
  have hcomb : a • (x - z) + b • (y - z) = 0 := by
    calc a • (x - z) + b • (y - z)
        = (a • x + b • y) - (a + b) • z := by module
      _ = z - z := by rw [hab, one_smul]
      _ = 0 := sub_self z
  have hinner : a * ⟪gh z, x - z⟫_ℝ + b * ⟪gh z, y - z⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hcomb,
      inner_zero_right]
  have hsum : a * (h z + ⟪gh z, x - z⟫_ℝ) + b * (h z + ⟪gh z, y - z⟫_ℝ) ≤
      a * h x + b * h y :=
    add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  have hlhs : a * (h z + ⟪gh z, x - z⟫_ℝ) + b * (h z + ⟪gh z, y - z⟫_ℝ) = h z := by
    calc a * (h z + ⟪gh z, x - z⟫_ℝ) + b * (h z + ⟪gh z, y - z⟫_ℝ)
        = (a + b) * h z + (a * ⟪gh z, x - z⟫_ℝ + b * ⟪gh z, y - z⟫_ℝ) := by ring
      _ = h z := by rw [hab, one_mul, hinner, add_zero]
  simpa only [smul_eq_mul, hlhs] using hsum

/-- A Fréchet-differentiable function `c` with gradient field `g` on a real inner product space
is `μ`-strongly convex on `Set.univ` if and only if `g` is `μ`-strongly monotone. -/
theorem strongConvexOn_iff_isStronglyMonotoneOperator_of_hasFDerivAt {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : ℝ} {c : E → ℝ} {g : E → E}
    (hc : ∀ z : E, HasFDerivAt c (innerSL ℝ (g z)) z) :
    StrongConvexOn Set.univ μ c ↔ IsStronglyMonotoneOperator μ g := by
  constructor
  · intro hconv x y
    exact TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn hconv hc x y
  · intro hsm
    rw [strongConvexOn_iff_convex]
    have hderiv : ∀ z : E,
        HasFDerivAt (fun w ↦ c w - μ / 2 * ‖w‖ ^ 2) (innerSL ℝ (g z - μ • z)) z :=
      fun z ↦ TauCeti.hasFDerivAt_sub_half_mul_norm_sq (hc z)
    have hmono : IsMonotoneOperator (fun z ↦ g z - μ • z) :=
      isStronglyMonotoneOperator_iff_sub_smul_id.mp hsm
    exact convexOn_univ_of_isMonotoneOperator hderiv hmono

/-- A differentiable function `c` on a Hilbert space is `μ`-strongly convex on `Set.univ` if
and only if `gradient c` is `μ`-strongly monotone. -/
theorem strongConvexOn_iff_isStronglyMonotoneOperator_gradient {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {μ : ℝ} {c : E → ℝ}
    (hc : Differentiable ℝ c) :
    StrongConvexOn Set.univ μ c ↔ IsStronglyMonotoneOperator μ (gradient c) :=
  strongConvexOn_iff_isStronglyMonotoneOperator_of_hasFDerivAt
    (hasFDerivAt_innerSL_gradient hc)

/-- A differentiable function `c` on a Hilbert space is convex on `Set.univ` if and only if
`gradient c` is a monotone operator. -/
theorem convexOn_iff_isMonotoneOperator_gradient {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {c : E → ℝ}
    (hc : Differentiable ℝ c) :
    ConvexOn ℝ Set.univ c ↔ IsMonotoneOperator (gradient c) := by
  rw [← strongConvexOn_zero, ← isStronglyMonotoneOperator_zero]
  exact strongConvexOn_iff_isStronglyMonotoneOperator_gradient hc

private lemma convex_epigraph_coe {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : E → ℝ} (hc : ConvexOn ℝ Set.univ c) :
    Convex ℝ {p : E × ℝ | (c p.1 : EReal) ≤ p.2} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, EReal.coe_le_coe_iff] at hp hq ⊢
  have hle := hc.2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hb hab
  simp only [smul_eq_mul] at hle
  linarith [mul_le_mul_of_nonneg_left hp ha, mul_le_mul_of_nonneg_left hq hb]

/-- The proximal operator of a continuous convex function `c : E → ℝ` on a Hilbert space is
firmly nonexpansive. -/
theorem isFirmlyNonexpansive_proximalMap_of_continuous {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {c : E → ℝ}
    (hcont : Continuous c) (hc : ConvexOn ℝ Set.univ c) :
    IsFirmlyNonexpansive (TauCeti.proximalMap (fun x ↦ (c x : EReal)) 1) := by
  intro x y
  exact TauCeti.norm_proximalMap_sub_sq_add_norm_sub_sq_le (TauCeti.isProper_coe c)
    (convex_epigraph_coe hc) (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous
    zero_lt_one x y

/-- The proximal operator of a convex function `c : E → ℝ` on a finite-dimensional real inner
product space is firmly nonexpansive. -/
theorem isFirmlyNonexpansive_proximalMap {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {c : E → ℝ}
    (hc : ConvexOn ℝ Set.univ c) :
    IsFirmlyNonexpansive (TauCeti.proximalMap (fun x ↦ (c x : EReal)) 1) :=
  isFirmlyNonexpansive_proximalMap_of_continuous hc.locallyLipschitz.continuous hc

/-- Variational minimizer characterization of the unit-step proximal operator for a continuous
convex function `c : E → ℝ` on a Hilbert space. -/
theorem eq_proximalMap_one_iff_isMin_of_continuous {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {c : E → ℝ}
    (hcont : Continuous c) (hc : ConvexOn ℝ Set.univ c) {u y : E} :
    u = TauCeti.proximalMap (fun x ↦ (c x : EReal)) 1 y ↔
      ∀ v : E, c u + ‖u - y‖ ^ 2 / 2 ≤ c v + ‖v - y‖ ^ 2 / 2 := by
  have hproper : TauCeti.IsProper (fun x ↦ (c x : EReal)) := TauCeti.isProper_coe c
  have hepi : Convex ℝ {p : E × ℝ | (c p.1 : EReal) ≤ p.2} := convex_epigraph_coe hc
  have hlsc : LowerSemicontinuous (fun x ↦ (c x : EReal)) :=
    (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hproper hepi hlsc zero_lt_one]
  constructor
  · intro hu v
    have hle := TauCeti.add_toReal_sq_div_le_of_mem_moreauYosidaResolvent zero_lt_one hu
      (edist_ne_top y v) rfl rfl
    simpa only [← dist_edist, dist_eq_norm, norm_sub_rev y u, norm_sub_rev y v,
      NNReal.coe_one, mul_one] using hle
  · intro hmin
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
    intro v
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div zero_lt_one,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div zero_lt_one,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    simpa only [dist_eq_norm, norm_sub_rev y u, norm_sub_rev y v, NNReal.coe_one, mul_one] using
      hmin v

/-- Variational minimizer characterization of the unit-step proximal operator for a convex
function `c : E → ℝ` on a finite-dimensional real inner product space. -/
theorem eq_proximalMap_one_iff_isMin {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {c : E → ℝ}
    (hc : ConvexOn ℝ Set.univ c) {u y : E} :
    u = TauCeti.proximalMap (fun x ↦ (c x : EReal)) 1 y ↔
      ∀ v : E, c u + ‖u - y‖ ^ 2 / 2 ≤ c v + ‖v - y‖ ^ 2 / 2 :=
  eq_proximalMap_one_iff_isMin_of_continuous hc.locallyLipschitz.continuous hc

/-- The metric projection onto a nonempty closed convex subset of a Hilbert space is firmly
nonexpansive. -/
theorem isFirmlyNonexpansive_convexProj {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {C : Set E}
    (hCne : C.Nonempty) (hCcl : IsClosed C) (hC : Convex ℝ C) :
    IsFirmlyNonexpansive (PaperLib.Optimization.convexProj C) :=
  PaperLib.Optimization.isFirmlyNonexpansive_convexProj hCne hCcl hC

/-- Variational minimizer characterization of the metric projection
`PaperLib.Optimization.convexProj C` onto a nonempty closed convex set `C`. -/
theorem eq_convexProj_iff_isMinOn {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {C : Set E}
    (hCne : C.Nonempty) (hCcl : IsClosed C) (hC : Convex ℝ C) {u y : E} :
    u = PaperLib.Optimization.convexProj C y ↔ u ∈ C ∧ ∀ v ∈ C, ‖u - y‖ ^ 2 ≤ ‖v - y‖ ^ 2 := by
  constructor
  · rintro rfl
    refine ⟨PaperLib.Optimization.convexProj_mem hCne hCcl hC y, fun v hv ↦ ?_⟩
    have hpyth := PaperLib.Optimization.norm_convexProj_sub_sq_add_norm_sq_le hCne hCcl hC y hv
    rw [norm_sub_rev y v] at hpyth
    linarith [sq_nonneg ‖PaperLib.Optimization.convexProj C y - v‖]
  · rintro ⟨hu, hmin⟩
    have hpyth := PaperLib.Optimization.norm_convexProj_sub_sq_add_norm_sq_le hCne hCcl hC y hu
    have hmem := PaperLib.Optimization.convexProj_mem hCne hCcl hC y
    have hle := hmin (PaperLib.Optimization.convexProj C y) hmem
    rw [norm_sub_rev y u] at hpyth
    have hsq : ‖PaperLib.Optimization.convexProj C y - u‖ ^ 2 ≤ 0 := by linarith
    have hzero : ‖PaperLib.Optimization.convexProj C y - u‖ = 0 :=
      le_antisymm (by nlinarith [norm_nonneg (PaperLib.Optimization.convexProj C y - u)])
        (norm_nonneg _)
    exact (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm

end SectionFourOneLemmas

/-! ### Quadratic supply equivalences on Euclidean spaces -/

section QuadraticSupplyEquivalences

/-- An operator `φ : ℝ^q → ℝ^q` is `μ`-strongly monotone if and only if its increments satisfy
the quadratic supply bound `quadSupply (strongMonotoneSupplyMatrix q μ) (Δy) (Δu) ≤ 0`. -/
theorem isStronglyMonotoneOperator_iff_quadSupply {q : ℕ} {μ : ℝ}
    {φ : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)} :
    IsStronglyMonotoneOperator μ φ ↔
      ∀ y₁ y₂ : EuclideanSpace ℝ (Fin q),
        quadSupply (strongMonotoneSupplyMatrix q μ) (y₁ - y₂) (φ y₁ - φ y₂) ≤ 0 := by
  simp only [isStronglyMonotoneOperator_iff, quadSupply_strongMonotoneSupplyMatrix]
  refine forall₂_congr fun y₁ y₂ ↦ ?_
  constructor <;> intro h <;> linarith

/-- An operator `φ : ℝ^q → ℝ^q` is firmly nonexpansive if and only if its increments satisfy the
quadratic supply bound `quadSupply (firmlyNonexpansiveSupplyMatrix q) (Δy) (Δu) ≤ 0`. -/
theorem isFirmlyNonexpansive_iff_quadSupply {q : ℕ}
    {φ : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)} :
    IsFirmlyNonexpansive φ ↔
      ∀ y₁ y₂ : EuclideanSpace ℝ (Fin q),
        quadSupply (firmlyNonexpansiveSupplyMatrix q) (y₁ - y₂) (φ y₁ - φ y₂) ≤ 0 := by
  simp only [isFirmlyNonexpansive_iff_isCocoercive_one, isCocoercive_iff, one_mul,
    quadSupply_firmlyNonexpansiveSupplyMatrix]
  refine forall₂_congr fun y₁ y₂ ↦ ?_
  constructor <;> intro h <;> linarith

/-- Squared-norm `L`-Lipschitz continuity on `EuclideanSpace ℝ (Fin q)` is equivalent to the
quadratic supply bound `quadSupply (lipschitzSupplyMatrix q p L) (Δy) (Δu) ≤ 0`. -/
theorem lipschitz_sq_iff_quadSupply {q p : ℕ} (L : ℝ)
    (φ : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin p)) :
    (∀ y₁ y₂ : EuclideanSpace ℝ (Fin q), ‖φ y₁ - φ y₂‖ ^ 2 ≤ L ^ 2 * ‖y₁ - y₂‖ ^ 2) ↔
      ∀ y₁ y₂ : EuclideanSpace ℝ (Fin q),
        quadSupply (lipschitzSupplyMatrix q p L) (y₁ - y₂) (φ y₁ - φ y₂) ≤ 0 := by
  simp only [quadSupply_lipschitzSupplyMatrix]
  refine forall₂_congr fun y₁ y₂ ↦ ?_
  constructor <;> intro h <;> linarith

/-- For `0 ≤ L`, `LipschitzWith (Real.toNNReal L) φ` is equivalent to the quadratic supply
bound `quadSupply (lipschitzSupplyMatrix q p L) (Δy) (Δu) ≤ 0`. -/
theorem lipschitzWith_iff_quadSupply {q p : ℕ} {L : ℝ} (hL : 0 ≤ L)
    {φ : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin p)} :
    LipschitzWith (Real.toNNReal L) φ ↔
      ∀ y₁ y₂ : EuclideanSpace ℝ (Fin q),
        quadSupply (lipschitzSupplyMatrix q p L) (y₁ - y₂) (φ y₁ - φ y₂) ≤ 0 :=
  (lipschitz_sq_iff_lipschitzWith hL φ).symm.trans (lipschitz_sq_iff_quadSupply L φ)

/-- Cocoercive-sector quadratic supply bound for an `m`-strongly convex potential `c` (`0 ≤ m`)
admitting an `L`-Lipschitz Fréchet gradient field `g` (`0 < L`). -/
theorem quadSupply_cocoerciveSectorSupplyMatrix_le_zero_of_hasFDerivAt {q : ℕ} {m L : ℝ}
    (hm : 0 ≤ m) (hL : 0 < L)
    {c : EuclideanSpace ℝ (Fin q) → ℝ}
    {g : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q)}
    (hc : StrongConvexOn Set.univ m c) (hsmooth : TauCeti.HasLipschitzGrad L c g) :
    ∀ y₁ y₂ : EuclideanSpace ℝ (Fin q),
      quadSupply (cocoerciveSectorSupplyMatrix q m L) (y₁ - y₂) (g y₁ - g y₂) ≤ 0 := by
  intro y₁ y₂
  rw [quadSupply_cocoerciveSectorSupplyMatrix]
  rcases hm.eq_or_lt with rfl | hm_pos
  · have hbh := TauCeti.baillon_haddad_of_convexOn_of_quad_upper_bound hL
      (strongConvexOn_zero.mp hc) hsmooth.hasFDerivAt
      hsmooth.apply_le_add_inner_add_div_norm_sq y₁ y₂
    linarith
  · have hnest := TauCeti.nesterov_coercivity_of_strongConvexOn_of_hasLipschitzGrad
      hm_pos hL hc hsmooth y₁ y₂
    have hsum : 0 < m + L := add_pos hm_pos hL
    have hmul := mul_le_mul_of_nonneg_left hnest hsum.le
    have hlhs : (m + L) * (m * L / (m + L) * ‖y₁ - y₂‖ ^ 2 +
        1 / (m + L) * ‖g y₁ - g y₂‖ ^ 2) =
        m * L * ‖y₁ - y₂‖ ^ 2 + ‖g y₁ - g y₂‖ ^ 2 := by
      have hne : m + L ≠ 0 := hsum.ne'
      field_simp
    linarith

/-- Cocoercive-sector quadratic supply bound for the gradient `gradient c` of a differentiable
`m`-strongly convex function `c` (`0 ≤ m`) with `L`-Lipschitz gradient (`0 < L`). -/
theorem quadSupply_cocoerciveSectorSupplyMatrix_le_zero {q : ℕ} {m L : ℝ}
    (hm : 0 ≤ m) (hL : 0 < L)
    {c : EuclideanSpace ℝ (Fin q) → ℝ}
    (hc : StrongConvexOn Set.univ m c) (hdiff : Differentiable ℝ c)
    (hlip : LipschitzWith (Real.toNNReal L) (gradient c)) :
    ∀ y₁ y₂ : EuclideanSpace ℝ (Fin q),
      quadSupply (cocoerciveSectorSupplyMatrix q m L)
        (y₁ - y₂) (gradient c y₁ - gradient c y₂) ≤ 0 := by
  have hsmooth : TauCeti.HasLipschitzGrad L c (gradient c) := by
    refine TauCeti.hasLipschitzGrad_iff.mpr ⟨hL.le, hasFDerivAt_innerSL_gradient hdiff, ?_⟩
    intro x y
    simpa only [dist_eq_norm, Real.coe_toNNReal L hL.le] using hlip.dist_le_mul x y
  exact quadSupply_cocoerciveSectorSupplyMatrix_le_zero_of_hasFDerivAt hm hL hc hsmooth

end QuadraticSupplyEquivalences

end Papers.arxiv_2411_18219
