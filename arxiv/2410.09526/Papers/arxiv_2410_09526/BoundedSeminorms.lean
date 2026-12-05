module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hristina Topalova and Nadia Zlateva, "Generic continuity of the perturbed minima of certain
parametric optimization problems", arXiv:2410.09526 (v1), https://arxiv.org/abs/2410.09526v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Module.Seminorm.Norm

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Bounded Seminorms, Equivalent Norms, and the Stechkin Renorming Lemma

This module formalizes the complete metric cone $(\mathcal{N}, \rho)$ of bounded real seminorms on
a real seminormed or normed space $E$, the open dense cone $\mathcal{N}_0 \subseteq \mathcal{N}$ of
equivalent norms, the one-dimensional line-distance seminorm
$x \mapsto \inf_{t \in \mathbb{R}} \|x - t v\|$, and the key Stechkin renorming perturbation lemma
showing that any bounded seminorm with strictly positive infimum on a nonempty closed, convex,
bounded subset $M \subseteq E$ admits arbitrarily close bounded seminorms whose near-minimizer
slices on $M$ have arbitrarily small diameter.

## Main declarations

* `Papers.arxiv_2410_09526.BoundedSeminorm`: bundled real seminorms on $E$ bounded
  above on `Metric.closedBall (0 : E) 1`, equipped with `FunLike`, `SeminormClass`,
  `AddCommMonoid`, `Module ℝ≥0`, `MetricSpace`, and `CompleteSpace`.
* `Papers.arxiv_2410_09526.boundedOn_closedBall_iff_exists_le_mul_norm`,
  `Papers.arxiv_2410_09526.BoundedSeminorm.ofLeMulNorm`,
  `Papers.arxiv_2410_09526.BoundedSeminorm.exists_le_mul_norm`: equivalence between
  boundedness on the closed unit ball and global domination by a multiple of the ambient norm.
* `Papers.arxiv_2410_09526.BoundedSeminorm.dist_def`,
  `Papers.arxiv_2410_09526.BoundedSeminorm.dist_le_iff`,
  `Papers.arxiv_2410_09526.BoundedSeminorm.abs_sub_le_dist_mul_norm`,
  `Papers.arxiv_2410_09526.BoundedSeminorm.apply_le_dist_zero_mul_norm`,
  `Papers.arxiv_2410_09526.BoundedSeminorm.dist_add_right`,
  `Papers.arxiv_2410_09526.BoundedSeminorm.dist_add_left`,
  `Papers.arxiv_2410_09526.BoundedSeminorm.dist_smul`,
  `Papers.arxiv_2410_09526.BoundedSeminorm.abs_sub_apply_le`,
  `Papers.arxiv_2410_09526.BoundedSeminorm.abs_sub_apply_le_dist_zero_mul_norm`,
  `Papers.arxiv_2410_09526.BoundedSeminorm.lipschitzWith`,
  `Papers.arxiv_2410_09526.BoundedSeminorm.continuous`,
  `Papers.arxiv_2410_09526.BoundedSeminorm.uniformContinuous`,
  `Papers.arxiv_2410_09526.BoundedSeminorm.eq_of_forall_sub_eq`: metric and Lipschitz
  API on `BoundedSeminorm E`.
* `Papers.arxiv_2410_09526.normBoundedSeminorm`,
  `Papers.arxiv_2410_09526.dist_normBoundedSeminorm_zero_le`,
  `Papers.arxiv_2410_09526.dist_add_smul_normBoundedSeminorm_le`: the ambient norm
  $x \mapsto \|x\|$ as an element of `BoundedSeminorm E`.
* `Papers.arxiv_2410_09526.equivNorms`,
  `Papers.arxiv_2410_09526.sphereInf`,
  `Papers.arxiv_2410_09526.mem_equivNorms_iff_sphereInf_pos`,
  `Papers.arxiv_2410_09526.sphereInf_mul_norm_le`,
  `Papers.arxiv_2410_09526.add_mem_equivNorms_left`,
  `Papers.arxiv_2410_09526.add_mem_equivNorms_right`,
  `Papers.arxiv_2410_09526.smul_mem_equivNorms`,
  `Papers.arxiv_2410_09526.add_smul_normBoundedSeminorm_mem_equivNorms`,
  `Papers.arxiv_2410_09526.dense_equivNorms`,
  `Papers.arxiv_2410_09526.ball_sphereInf_subset_equivNorms`,
  `Papers.arxiv_2410_09526.isOpen_equivNorms`,
  `Papers.arxiv_2410_09526.closure_equivNorms`,
  `Papers.arxiv_2410_09526.interior_equivNorms`,
  `Papers.arxiv_2410_09526.eq_zero_of_mem_equivNorms`,
  `Papers.arxiv_2410_09526.sInf_image_pos_of_mem_equivNorms`,
  `Papers.arxiv_2410_09526.tendsto_sub_zero_iff_of_mem_equivNorms`: the open dense cone
  $\mathcal{N}_0$ of equivalent norms and its unit-sphere infimum characterization $a_\nu > 0$.
* `Papers.arxiv_2410_09526.lineDistSeminorm`,
  `Papers.arxiv_2410_09526.exists_min_lineDist`,
  `Papers.arxiv_2410_09526.lineDistSeminorm_self`,
  `Papers.arxiv_2410_09526.lineDistSeminorm_le_norm`,
  `Papers.arxiv_2410_09526.dist_add_smul_lineDistSeminorm_le`: the line-distance
  seminorm $x \mapsto \inf_{t \in \mathbb{R}} \|x - t v\|$ and its attainment and metric bounds.
* `Papers.arxiv_2410_09526.nonempty_sublevel_inf_add`,
  `Papers.arxiv_2410_09526.exists_boundedSeminorm_ediam_lt_of_pos_inf`,
  `Papers.arxiv_2410_09526.lem_stech_key`: the Stechkin renorming perturbation lemma in
  both `Metric.ediam` and `Metric.diam` forms.

## Source correspondence

* `arXiv:2410.09526v1`, Section 1 (`intro-a.tex`, lines 141–154) and Section 5 (`stech-a.tex`,
  lines 1–96):
  - `\label{rho}` (cone $\mathcal{N}$ of bounded seminorms and uniform unit-ball metric $\rho$):
    `BoundedSeminorm`, `normBoundedSeminorm`, `BoundedSeminorm.instMetricSpace`,
    `BoundedSeminorm.instCompleteSpace`, `BoundedSeminorm.dist_def`,
    `BoundedSeminorm.abs_sub_le_dist_mul_norm`, `BoundedSeminorm.apply_le_dist_zero_mul_norm`,
    `BoundedSeminorm.dist_add_right`, `BoundedSeminorm.lipschitzWith`.
  - `\label{eq:a-nu}` (cone $\mathcal{N}_0$ of equivalent norms, $a_\nu := \inf \nu(S_E)$, density,
    and cone absorption): `equivNorms`, `sphereInf`, `mem_equivNorms_iff_sphereInf_pos`,
    `sphereInf_mul_norm_le`, `add_mem_equivNorms_left`, `add_mem_equivNorms_right`,
    `add_smul_normBoundedSeminorm_mem_equivNorms`, `dense_equivNorms`, `closure_equivNorms`,
    `interior_equivNorms`, `eq_zero_of_mem_equivNorms`.
  - `\label{lem:N0-open}` ($B^\circ_{a_\nu}(\nu) \subseteq \mathcal{N}_0$ and openness of
    $\mathcal{N}_0$): `ball_sphereInf_subset_equivNorms`, `isOpen_equivNorms`.
  - `\label{lem:stech-key}`, `\label{eq:stech-key}` (small-diameter slices under bounded-seminorm
    perturbation): `lineDistSeminorm`, `exists_min_lineDist`,
    `exists_boundedSeminorm_ediam_lt_of_pos_inf`, `lem_stech_key`.

## Formalization Notes

* Minor prose typo in `stech-a.tex`, line 19: after noting that $\mathcal{N}_0$ is open in
  $\mathcal{N}$, the text writes $\mathcal{N}_0 = \mathcal{N}^\circ$ ("the interior of
  $\mathcal{N}$") where $\mathcal{N}_0 = \mathcal{N}_0^\circ$ (the interior of $\mathcal{N}_0$ in
  $\mathcal{N}$) is meant, since $\mathcal{N}$ is the ambient space (with
  $0 \in \mathcal{N} \setminus \mathcal{N}_0$ whenever $E$ is nontrivial). Formalized as
  `interior_equivNorms : interior (equivNorms E) = equivNorms E`.
-/

@[expose] public section

open Set Filter
open scoped NNReal Topology

namespace Papers.arxiv_2410_09526

/-! ### 1. Bounded real seminorms and their complete metric structure -/

section SeminormedSpace

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- If a real seminorm `p` is bounded above on the closed unit ball `Metric.closedBall 0 1`, then
`p x = 0` whenever `‖x‖ = 0`. -/
private lemma seminorm_eq_zero_of_norm_eq_zero {p : Seminorm ℝ E}
    (hb : ∃ C : ℝ, ∀ y ∈ Metric.closedBall (0 : E) 1, p y ≤ C) {x : E} (hx : ‖x‖ = 0) :
    p x = 0 := by
  rcases hb with ⟨C, hC⟩
  have hC0 : 0 ≤ C := by
    have h0 : (0 : E) ∈ Metric.closedBall (0 : E) 1 := Metric.mem_closedBall_self zero_le_one
    simpa only [map_zero] using hC 0 h0
  by_contra hne
  have hpos : 0 < p x := lt_of_le_of_ne (apply_nonneg p x) (Ne.symm hne)
  let t : ℝ := (C + 1) / p x
  have ht_pos : 0 < t := div_pos (by linarith) hpos
  have hmem : t • x ∈ Metric.closedBall (0 : E) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, hx, mul_zero]
    exact zero_le_one
  have hle : p (t • x) ≤ C := hC (t • x) hmem
  rw [map_smul_eq_mul, Real.norm_of_nonneg ht_pos.le, div_mul_cancel₀ _ hpos.ne'] at hle
  linarith

/-- A real seminorm on `E` is bounded above on `Metric.closedBall (0 : E) 1` if and only if it is
globally dominated by a real multiple of the ambient norm. -/
theorem boundedOn_closedBall_iff_exists_le_mul_norm {p : Seminorm ℝ E} :
    (∃ C : ℝ, ∀ x ∈ Metric.closedBall (0 : E) 1, p x ≤ C) ↔
      ∃ k : ℝ, ∀ x : E, p x ≤ k * ‖x‖ := by
  constructor
  · intro hb
    rcases hb with ⟨C, hC⟩
    refine ⟨C, fun x ↦ ?_⟩
    by_cases hx : ‖x‖ = 0
    · rw [seminorm_eq_zero_of_norm_eq_zero ⟨C, hC⟩ hx, hx, mul_zero]
    · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
      have hy : ‖x‖⁻¹ • x ∈ Metric.closedBall (0 : E) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hx_pos), inv_mul_cancel₀ hx]
      have hpy : p (‖x‖⁻¹ • x) ≤ C := hC _ hy
      have hscale : p x = ‖x‖ * p (‖x‖⁻¹ • x) := by
        calc
          p x = p (‖x‖ • (‖x‖⁻¹ • x)) := by rw [smul_inv_smul₀ hx]
          _ = ‖x‖ * p (‖x‖⁻¹ • x) := by
            rw [map_smul_eq_mul, Real.norm_of_nonneg hx_pos.le]
      rw [hscale, mul_comm C]
      exact mul_le_mul_of_nonneg_left hpy hx_pos.le
  · rintro ⟨k, hk⟩
    refine ⟨max k 0, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    calc
      p x ≤ k * ‖x‖ := hk x
      _ ≤ max k 0 * ‖x‖ := mul_le_mul_of_nonneg_right (le_max_left k 0) (norm_nonneg x)
      _ ≤ max k 0 * 1 := mul_le_mul_of_nonneg_left hx (le_max_right k 0)
      _ = max k 0 := mul_one _

variable (E) in
/-- A bounded real seminorm on a real seminormed space `E`: a bundled `Seminorm ℝ E` that is
bounded above on the closed unit ball `Metric.closedBall (0 : E) 1`. -/
structure BoundedSeminorm where
  /-- The underlying `ℝ`-seminorm on `E`. -/
  toSeminorm : Seminorm ℝ E
  /-- Existence of an upper bound on the closed unit ball `Metric.closedBall (0 : E) 1`. -/
  exists_bound : ∃ C : ℝ, ∀ x ∈ Metric.closedBall (0 : E) 1, toSeminorm x ≤ C

namespace BoundedSeminorm

/-- Coercion of a `BoundedSeminorm E` to a function `E → ℝ`. -/
instance instFunLike : FunLike (BoundedSeminorm E) E ℝ where
  coe ν := ν.toSeminorm
  coe_injective ν₁ ν₂ h := by
    cases ν₁
    cases ν₂
    congr
    exact DFunLike.coe_injective h

/-- `BoundedSeminorm E` satisfies `SeminormClass` over `ℝ`. -/
instance instSeminormClass : SeminormClass (BoundedSeminorm E) ℝ E where
  map_zero ν := map_zero ν.toSeminorm
  map_add_le_add ν := map_add_le_add ν.toSeminorm
  map_neg_eq_map ν := map_neg_eq_map ν.toSeminorm
  map_smul_eq_mul ν := map_smul_eq_mul ν.toSeminorm

@[simp, grind =]
lemma coe_toSeminorm (ν : BoundedSeminorm E) : (ν.toSeminorm : E → ℝ) = ν :=
  rfl

@[simp, grind =]
lemma mk_apply (p : Seminorm ℝ E)
    (h : ∃ C : ℝ, ∀ x ∈ Metric.closedBall (0 : E) 1, p x ≤ C) (x : E) :
    (⟨p, h⟩ : BoundedSeminorm E) x = p x :=
  rfl

/-- Two bounded seminorms are equal if they agree pointwise on `E`. -/
@[ext]
theorem ext {ν₁ ν₂ : BoundedSeminorm E} (h : ∀ x : E, ν₁ x = ν₂ x) : ν₁ = ν₂ :=
  DFunLike.ext ν₁ ν₂ h

/-- Construct a `BoundedSeminorm E` from a `Seminorm ℝ E` dominated by `k * ‖x‖`. -/
def ofLeMulNorm (p : Seminorm ℝ E) (k : ℝ) (hk : ∀ x : E, p x ≤ k * ‖x‖) : BoundedSeminorm E where
  toSeminorm := p
  exists_bound := boundedOn_closedBall_iff_exists_le_mul_norm.mpr ⟨k, hk⟩

@[simp, grind =]
lemma ofLeMulNorm_apply (p : Seminorm ℝ E) (k : ℝ) (hk : ∀ x : E, p x ≤ k * ‖x‖) (x : E) :
    ofLeMulNorm p k hk x = p x :=
  rfl

/-- Every bounded seminorm is globally dominated by a real multiple of the norm. -/
theorem exists_le_mul_norm (ν : BoundedSeminorm E) : ∃ k : ℝ, ∀ x : E, ν x ≤ k * ‖x‖ :=
  boundedOn_closedBall_iff_exists_le_mul_norm.mp ν.exists_bound

/-- A bounded seminorm vanishes on every vector of norm zero. -/
theorem apply_eq_zero_of_norm_eq_zero (ν : BoundedSeminorm E) {x : E} (hx : ‖x‖ = 0) : ν x = 0 :=
  seminorm_eq_zero_of_norm_eq_zero ν.exists_bound hx

/-- The zero bounded seminorm. -/
instance instZero : Zero (BoundedSeminorm E) where
  zero := ⟨0, 0, fun _ _ ↦ le_rfl⟩

/-- Pointwise evaluation of `(0 : BoundedSeminorm E)` is `0`. -/
instance instIsZeroApply : IsZeroApply (BoundedSeminorm E) where

/-- `BoundedSeminorm E` is inhabited by `0`. -/
instance instInhabited : Inhabited (BoundedSeminorm E) :=
  ⟨0⟩

/-- Pointwise sum of two bounded seminorms. -/
instance instAdd : Add (BoundedSeminorm E) where
  add ν₁ ν₂ :=
    ⟨ν₁.toSeminorm + ν₂.toSeminorm, by
      rcases ν₁.exists_bound with ⟨C₁, hC₁⟩
      rcases ν₂.exists_bound with ⟨C₂, hC₂⟩
      exact ⟨C₁ + C₂, fun x hx ↦ add_le_add (hC₁ x hx) (hC₂ x hx)⟩⟩

/-- Pointwise evaluation of `ν₁ + ν₂` is `ν₁ x + ν₂ x`. -/
instance instIsAddApply : IsAddApply (BoundedSeminorm E) where

/-- Scalar multiplication on `BoundedSeminorm E` by any scalar factoring through `ℝ≥0`. -/
instance instSMul {R : Type*} [SMul R ℝ] [SMul R ℝ≥0] [IsScalarTower R ℝ≥0 ℝ] :
    SMul R (BoundedSeminorm E) where
  smul c ν :=
    ⟨c • ν.toSeminorm, by
      rcases ν.exists_bound with ⟨C, hC⟩
      refine ⟨((c • (1 : ℝ≥0) : ℝ≥0) : ℝ) * max C 0, fun x hx ↦ ?_⟩
      have hsmul : (c • ν.toSeminorm) x = ((c • (1 : ℝ≥0) : ℝ≥0) : ℝ) * ν x := by
        change c • ν x = ((c • (1 : ℝ≥0) : ℝ≥0) : ℝ) * ν x
        rw [← smul_one_smul ℝ≥0 c (ν x), NNReal.smul_def, smul_eq_mul]
      rw [hsmul]
      exact mul_le_mul_of_nonneg_left ((hC x hx).trans (le_max_left C 0)) (NNReal.coe_nonneg _)⟩

/-- Pointwise evaluation of `c • ν` is `c • ν x`. -/
instance instIsSMulApply {R : Type*} [SMul R ℝ] [SMul R ℝ≥0] [IsScalarTower R ℝ≥0 ℝ] :
    IsSMulApply R (BoundedSeminorm E) where

/-- Commutative additive monoid structure on `BoundedSeminorm E`. -/
instance instAddCommMonoid : AddCommMonoid (BoundedSeminorm E) :=
  fast_instance% FunLike.addCommMonoid

/-- `ℝ≥0`-module (convex cone) structure on `BoundedSeminorm E`. -/
instance instModuleNNReal : Module ℝ≥0 (BoundedSeminorm E) :=
  fast_instance% FunLike.module

private lemma nonempty_abs_sub_image_closedBall (ν₁ ν₂ : BoundedSeminorm E) :
    ((fun x ↦ |ν₁ x - ν₂ x|) '' Metric.closedBall (0 : E) 1).Nonempty :=
  ⟨|ν₁ 0 - ν₂ 0|, 0, Metric.mem_closedBall_self zero_le_one, rfl⟩

private lemma bddAbove_abs_sub_image_closedBall (ν₁ ν₂ : BoundedSeminorm E) :
    BddAbove ((fun x ↦ |ν₁ x - ν₂ x|) '' Metric.closedBall (0 : E) 1) := by
  rcases ν₁.exists_bound with ⟨C₁, hC₁⟩
  rcases ν₂.exists_bound with ⟨C₂, hC₂⟩
  refine ⟨C₁ + C₂, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have h₁ : 0 ≤ ν₁ x := apply_nonneg ν₁ x
  have h₂ : 0 ≤ ν₂ x := apply_nonneg ν₂ x
  have hb₁ : ν₁ x ≤ C₁ := hC₁ x hx
  have hb₂ : ν₂ x ≤ C₂ := hC₂ x hx
  rw [abs_le]
  constructor <;> linarith

/-- Uniform distance on `BoundedSeminorm E` over the closed unit ball `Metric.closedBall 0 1`:
`dist ν₁ ν₂ = sSup ((fun x ↦ |ν₁ x - ν₂ x|) '' Metric.closedBall (0 : E) 1)`. -/
noncomputable instance instDist : Dist (BoundedSeminorm E) where
  dist ν₁ ν₂ := sSup ((fun x ↦ |ν₁ x - ν₂ x|) '' Metric.closedBall (0 : E) 1)

/-- Explicit formula for the metric on `BoundedSeminorm E`. -/
theorem dist_def (ν₁ ν₂ : BoundedSeminorm E) :
    dist ν₁ ν₂ = sSup ((fun x ↦ |ν₁ x - ν₂ x|) '' Metric.closedBall (0 : E) 1) :=
  rfl

private lemma dist_nonneg_aux (ν₁ ν₂ : BoundedSeminorm E) : 0 ≤ dist ν₁ ν₂ := by
  have h0 : (0 : ℝ) ∈ (fun x ↦ |ν₁ x - ν₂ x|) '' Metric.closedBall (0 : E) 1 :=
    ⟨0, Metric.mem_closedBall_self zero_le_one, by simp⟩
  exact le_csSup (bddAbove_abs_sub_image_closedBall ν₁ ν₂) h0

/-- Characterization of `dist ν₁ ν₂ ≤ C` by pointwise bounds on the closed unit ball. -/
theorem dist_le_iff {ν₁ ν₂ : BoundedSeminorm E} {C : ℝ} :
    dist ν₁ ν₂ ≤ C ↔ ∀ x ∈ Metric.closedBall (0 : E) 1, |ν₁ x - ν₂ x| ≤ C := by
  rw [dist_def, csSup_le_iff (bddAbove_abs_sub_image_closedBall ν₁ ν₂)
    (nonempty_abs_sub_image_closedBall ν₁ ν₂)]
  constructor
  · intro h x hx
    exact h _ ⟨x, hx, rfl⟩
  · rintro h _ ⟨x, hx, rfl⟩
    exact h x hx

/-- Pointwise bound `|ν₁ x - ν₂ x| ≤ dist ν₁ ν₂` on the closed unit ball. -/
theorem abs_sub_le_dist {ν₁ ν₂ : BoundedSeminorm E} {x : E}
    (hx : x ∈ Metric.closedBall (0 : E) 1) :
    |ν₁ x - ν₂ x| ≤ dist ν₁ ν₂ :=
  le_csSup (bddAbove_abs_sub_image_closedBall ν₁ ν₂) ⟨x, hx, rfl⟩

/-- Global homogeneous bound `|ν₁ x - ν₂ x| ≤ dist ν₁ ν₂ * ‖x‖` for all `x : E`. -/
theorem abs_sub_le_dist_mul_norm (ν₁ ν₂ : BoundedSeminorm E) (x : E) :
    |ν₁ x - ν₂ x| ≤ dist ν₁ ν₂ * ‖x‖ := by
  by_cases hx : ‖x‖ = 0
  · rw [ν₁.apply_eq_zero_of_norm_eq_zero hx, ν₂.apply_eq_zero_of_norm_eq_zero hx, hx,
      sub_self, abs_zero, mul_zero]
  · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
    have hy : ‖x‖⁻¹ • x ∈ Metric.closedBall (0 : E) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hx_pos), inv_mul_cancel₀ hx]
    have hbd : |ν₁ (‖x‖⁻¹ • x) - ν₂ (‖x‖⁻¹ • x)| ≤ dist ν₁ ν₂ :=
      abs_sub_le_dist hy
    have hscale : ∀ ν : BoundedSeminorm E, ν x = ‖x‖ * ν (‖x‖⁻¹ • x) := fun ν ↦ by
      calc
        ν x = ν (‖x‖ • (‖x‖⁻¹ • x)) := by rw [smul_inv_smul₀ hx]
        _ = ‖x‖ * ν (‖x‖⁻¹ • x) := by
          rw [map_smul_eq_mul, Real.norm_of_nonneg hx_pos.le]
    rw [hscale ν₁, hscale ν₂, ← mul_sub, abs_mul, abs_of_pos hx_pos, mul_comm (dist ν₁ ν₂)]
    exact mul_le_mul_of_nonneg_left hbd hx_pos.le

/-- Metric space structure on `BoundedSeminorm E` induced by uniform convergence on the closed
unit ball `Metric.closedBall (0 : E) 1`. -/
noncomputable instance instMetricSpace : MetricSpace (BoundedSeminorm E) where
  toDist := instDist
  dist_self ν := by
    apply le_antisymm
    · rw [dist_le_iff]
      intro x _
      simp
    · exact dist_nonneg_aux ν ν
  dist_comm ν₁ ν₂ := by
    simp only [dist_def, abs_sub_comm]
  dist_triangle ν₁ ν₂ ν₃ := by
    rw [dist_le_iff]
    intro x hx
    calc
      |ν₁ x - ν₃ x| = |(ν₁ x - ν₂ x) + (ν₂ x - ν₃ x)| := by ring_nf
      _ ≤ |ν₁ x - ν₂ x| + |ν₂ x - ν₃ x| := abs_add_le _ _
      _ ≤ dist ν₁ ν₂ + dist ν₂ ν₃ :=
        add_le_add (abs_sub_le_dist hx) (abs_sub_le_dist hx)
  eq_of_dist_eq_zero {ν₁ ν₂} h := by
    ext x
    have hle : |ν₁ x - ν₂ x| ≤ 0 := by
      have hmul := abs_sub_le_dist_mul_norm ν₁ ν₂ x
      rw [h, zero_mul] at hmul
      exact hmul
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

/-- Every bounded seminorm `ν` satisfies `ν x ≤ dist ν 0 * ‖x‖` for all `x : E`. -/
theorem apply_le_dist_zero_mul_norm (ν : BoundedSeminorm E) (x : E) :
    ν x ≤ dist ν 0 * ‖x‖ := by
  have h := abs_sub_le_dist_mul_norm ν 0 x
  simpa only [zero_apply, sub_zero, abs_of_nonneg (apply_nonneg ν x)] using h

/-- Right translation invariance of the metric on `BoundedSeminorm E`. -/
@[simp, grind =]
theorem dist_add_right (ν₁ ν₂ μ : BoundedSeminorm E) :
    dist (ν₁ + μ) (ν₂ + μ) = dist ν₁ ν₂ := by
  simp only [dist_def, add_apply, add_sub_add_right_eq_sub]

/-- Left translation invariance of the metric on `BoundedSeminorm E`. -/
@[simp, grind =]
theorem dist_add_left (μ ν₁ ν₂ : BoundedSeminorm E) :
    dist (μ + ν₁) (μ + ν₂) = dist ν₁ ν₂ := by
  rw [add_comm μ ν₁, add_comm μ ν₂, dist_add_right]

/-- Positive homogeneity of the metric on `BoundedSeminorm E` under `ℝ≥0`-scaling. -/
theorem dist_smul (c : ℝ≥0) (ν₁ ν₂ : BoundedSeminorm E) :
    dist (c • ν₁) (c • ν₂) = (c : ℝ) * dist ν₁ ν₂ := by
  apply le_antisymm
  · rw [dist_le_iff]
    intro x hx
    change |(c : ℝ) * ν₁ x - (c : ℝ) * ν₂ x| ≤ (c : ℝ) * dist ν₁ ν₂
    rw [← mul_sub, abs_mul, abs_of_nonneg c.coe_nonneg]
    exact mul_le_mul_of_nonneg_left (abs_sub_le_dist hx) c.coe_nonneg
  · by_cases hc : c = 0
    · subst hc
      simp
    · have hc_pos : (0 : ℝ) < c := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc)
      rw [← le_div_iff₀' hc_pos, dist_le_iff]
      intro x hx
      rw [le_div_iff₀' hc_pos]
      have hbd : |(c • ν₁) x - (c • ν₂) x| ≤ dist (c • ν₁) (c • ν₂) := abs_sub_le_dist hx
      simpa only [smul_apply, NNReal.smul_def, smul_eq_mul, ← mul_sub, abs_mul,
        abs_of_pos hc_pos] using hbd

/-- Reverse triangle inequality `|ν x - ν y| ≤ ν (x - y)` for a bounded seminorm `ν`. -/
theorem abs_sub_apply_le (ν : BoundedSeminorm E) (x y : E) :
    |ν x - ν y| ≤ ν (x - y) :=
  abs_sub_map_le_sub ν x y

/-- Explicit real Lipschitz estimate `|ν x - ν y| ≤ dist ν 0 * ‖x - y‖`. -/
theorem abs_sub_apply_le_dist_zero_mul_norm (ν : BoundedSeminorm E) (x y : E) :
    |ν x - ν y| ≤ dist ν 0 * ‖x - y‖ :=
  (ν.abs_sub_apply_le x y).trans (ν.apply_le_dist_zero_mul_norm (x - y))

/-- Every bounded seminorm `ν` is `LipschitzWith` with constant `dist ν 0`. -/
theorem lipschitzWith (ν : BoundedSeminorm E) :
    LipschitzWith ⟨dist ν 0, dist_nonneg⟩ ν := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  exact ν.abs_sub_apply_le_dist_zero_mul_norm x y

/-- Every bounded seminorm is continuous on `E`. -/
theorem continuous (ν : BoundedSeminorm E) : Continuous ν :=
  ν.lipschitzWith.continuous

/-- Every bounded seminorm is uniformly continuous on `E`. -/
theorem uniformContinuous (ν : BoundedSeminorm E) : UniformContinuous ν :=
  ν.lipschitzWith.uniformContinuous

/-- Two bounded seminorms whose difference-shifts `νᵢ (p - x)` agree for all `p : E` and `x ∈ M`
(with `M` nonempty) are identical. -/
theorem eq_of_forall_sub_eq {M : Set E} (hM : M.Nonempty) {ν₁ ν₂ : BoundedSeminorm E}
    (h : ∀ p : E, ∀ x ∈ M, ν₁ (p - x) = ν₂ (p - x)) : ν₁ = ν₂ := by
  rcases hM with ⟨x₀, hx₀⟩
  ext z
  simpa only [add_sub_cancel_right] using h (z + x₀) x₀ hx₀

/-- The space `BoundedSeminorm E` is complete under the unit-ball uniform metric. -/
instance instCompleteSpace : CompleteSpace (BoundedSeminorm E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hpt_cauchy : ∀ x : E, CauchySeq (fun n ↦ u n x) := by
    intro x
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    rcases hu (ε / (‖x‖ + 1)) (div_pos hε (by positivity)) with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq]
    calc
      |u m x - u n x| ≤ dist (u m) (u n) * ‖x‖ := abs_sub_le_dist_mul_norm (u m) (u n) x
      _ ≤ dist (u m) (u n) * (‖x‖ + 1) := by
        gcongr
        linarith
      _ < (ε / (‖x‖ + 1)) * (‖x‖ + 1) := by
        gcongr
        exact hN m hm n hn
      _ = ε := div_mul_cancel₀ ε (by positivity)
  have hex : ∀ x : E, ∃ y : ℝ, Tendsto (fun n ↦ u n x) atTop (𝓝 y) :=
    fun x ↦ cauchySeq_tendsto_of_complete (hpt_cauchy x)
  choose f hf using hex
  let pLim : Seminorm ℝ E :=
    Seminorm.of f
      (fun x y ↦ le_of_tendsto_of_tendsto (hf (x + y)) ((hf x).add (hf y))
        (Eventually.of_forall fun n ↦ map_add_le_add (u n) x y))
      (fun a x ↦ tendsto_nhds_unique (hf (a • x))
        (((hf x).const_mul ‖a‖).congr fun n ↦ (map_smul_eq_mul (u n) a x).symm))
  rcases Metric.cauchySeq_iff.mp hu 1 one_pos with ⟨N₀, hN₀⟩
  have hlim_bound : ∃ C : ℝ, ∀ x ∈ Metric.closedBall (0 : E) 1, pLim x ≤ C := by
    refine ⟨dist (u N₀) 0 + 1, fun x hx ↦ ?_⟩
    refine le_of_tendsto (hf x) (eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩)
    have hdiff : |u n x - u N₀ x| ≤ 1 :=
      (abs_sub_le_dist hx).trans (hN₀ n hn N₀ le_rfl).le
    have huN₀ : u N₀ x ≤ dist (u N₀) 0 := by
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      calc
        u N₀ x ≤ dist (u N₀) 0 * ‖x‖ := (u N₀).apply_le_dist_zero_mul_norm x
        _ ≤ dist (u N₀) 0 * 1 := mul_le_mul_of_nonneg_left hx dist_nonneg
        _ = dist (u N₀) 0 := mul_one _
    linarith [(abs_le.mp hdiff).2]
  let νLim : BoundedSeminorm E := ⟨pLim, hlim_bound⟩
  refine ⟨νLim, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  rcases Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε) with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  have hle : dist (u n) νLim ≤ ε / 2 := by
    rw [dist_le_iff]
    intro x hx
    have htend : Tendsto (fun m ↦ |u n x - u m x|) atTop (𝓝 |u n x - νLim x|) :=
      (tendsto_const_nhds.sub (hf x)).abs
    refine le_of_tendsto htend (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
    exact (abs_sub_le_dist hx).trans (hN n hn m hm).le
  linarith

end BoundedSeminorm

variable (E) in
/-- The ambient norm `x ↦ ‖x‖` on `E` bundled as a `BoundedSeminorm E`. -/
noncomputable def normBoundedSeminorm : BoundedSeminorm E :=
  BoundedSeminorm.ofLeMulNorm (normSeminorm ℝ E) 1 (fun x ↦ by simp)

/-- Explicit unfolding of `normBoundedSeminorm E` on vectors. -/
@[simp, grind =]
theorem normBoundedSeminorm_apply (x : E) : normBoundedSeminorm E x = ‖x‖ :=
  rfl

/-- The distance from `normBoundedSeminorm E` to `0` is at most `1`. -/
theorem dist_normBoundedSeminorm_zero_le : dist (normBoundedSeminorm E) 0 ≤ 1 := by
  rw [BoundedSeminorm.dist_le_iff]
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  simpa only [normBoundedSeminorm_apply, zero_apply, sub_zero, abs_norm] using hx

/-- Perturbing `ν` by `c • normBoundedSeminorm E` moves `ν` by at most `c` in metric distance. -/
theorem dist_add_smul_normBoundedSeminorm_le (ν : BoundedSeminorm E) (c : ℝ≥0) :
    dist (ν + c • normBoundedSeminorm E) ν ≤ c := by
  calc
    dist (ν + c • normBoundedSeminorm E) ν
        = dist (ν + c • normBoundedSeminorm E) (ν + 0) := by rw [add_zero]
    _ = dist (c • normBoundedSeminorm E) 0 := BoundedSeminorm.dist_add_left ν _ _
    _ = (c : ℝ) * dist (normBoundedSeminorm E) 0 := by
      simpa only [smul_zero] using BoundedSeminorm.dist_smul c (normBoundedSeminorm E) 0
    _ ≤ (c : ℝ) * 1 := mul_le_mul_of_nonneg_left dist_normBoundedSeminorm_zero_le c.coe_nonneg
    _ = c := mul_one _

/-! ### 2. The open dense cone of equivalent norms -/

variable (E) in
/-- The cone `𝒩₀` of bounded seminorms on `E` that are two-sided equivalent to the ambient norm:
`∃ a > 0, ∃ b > 0, ∀ x, a * ‖x‖ ≤ ν x ∧ ν x ≤ b * ‖x‖`. -/
def equivNorms : Set (BoundedSeminorm E) :=
  {ν | ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ x : E, a * ‖x‖ ≤ ν x ∧ ν x ≤ b * ‖x‖}

variable (E) in
/-- Explicit set-builder unfolding of `equivNorms E`. -/
theorem equivNorms_def :
    equivNorms E = {ν | ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ x : E, a * ‖x‖ ≤ ν x ∧ ν x ≤ b * ‖x‖} :=
  rfl

@[simp, grind =]
lemma mem_equivNorms_iff {ν : BoundedSeminorm E} :
    ν ∈ equivNorms E ↔ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ x : E, a * ‖x‖ ≤ ν x ∧ ν x ≤ b * ‖x‖ :=
  Iff.rfl

/-- Since every `BoundedSeminorm E` already admits an upper norm bound, `ν ∈ equivNorms E` holds
if and only if `ν` admits a strictly positive lower norm bound `a * ‖x‖ ≤ ν x`. -/
theorem mem_equivNorms_iff_exists_lower {ν : BoundedSeminorm E} :
    ν ∈ equivNorms E ↔ ∃ a : ℝ, 0 < a ∧ ∀ x : E, a * ‖x‖ ≤ ν x := by
  constructor
  · rintro ⟨a, _, ha, _, h⟩
    exact ⟨a, ha, fun x ↦ (h x).1⟩
  · rintro ⟨a, ha, hlow⟩
    refine ⟨a, dist ν 0 + 1, ha, by positivity, fun x ↦ ⟨hlow x, ?_⟩⟩
    calc
      ν x ≤ dist ν 0 * ‖x‖ := ν.apply_le_dist_zero_mul_norm x
      _ ≤ (dist ν 0 + 1) * ‖x‖ := by
        gcongr
        linarith

/-- The ambient norm `normBoundedSeminorm E` belongs to `equivNorms E`. -/
theorem normBoundedSeminorm_mem_equivNorms : normBoundedSeminorm E ∈ equivNorms E :=
  ⟨1, 1, one_pos, one_pos, fun x ↦ by simp⟩

/-- Infimum `a_ν := inf_{x ∈ S_E} ν(x)` of a bounded seminorm `ν` over the unit sphere
`Metric.sphere (0 : E) 1`. -/
noncomputable def sphereInf (ν : BoundedSeminorm E) : ℝ :=
  sInf (ν '' Metric.sphere (0 : E) 1)

/-- Explicit definition of `sphereInf`. -/
theorem sphereInf_def (ν : BoundedSeminorm E) :
    sphereInf ν = sInf (ν '' Metric.sphere (0 : E) 1) :=
  rfl

/-- `sphereInf ν` is always nonnegative. -/
theorem sphereInf_nonneg (ν : BoundedSeminorm E) : 0 ≤ sphereInf ν := by
  rw [sphereInf_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨x, _, rfl⟩
  exact apply_nonneg ν x

/-- Lower norm bound `sphereInf ν * ‖x‖ ≤ ν x` valid for every vector `x : E` without any
nontriviality hypothesis on `E`. -/
theorem sphereInf_mul_norm_le (ν : BoundedSeminorm E) (x : E) :
    sphereInf ν * ‖x‖ ≤ ν x := by
  by_cases hx : ‖x‖ = 0
  · rw [hx, mul_zero]
    exact apply_nonneg ν x
  · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
    have hy_mem : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hx_pos), inv_mul_cancel₀ hx]
    have hbdd : BddBelow (ν '' Metric.sphere (0 : E) 1) :=
      ⟨0, by rintro _ ⟨z, _, rfl⟩; exact apply_nonneg ν z⟩
    have hinf_le : sphereInf ν ≤ ν (‖x‖⁻¹ • x) :=
      csInf_le hbdd ⟨‖x‖⁻¹ • x, hy_mem, rfl⟩
    have hscale : ν x = ν (‖x‖⁻¹ • x) * ‖x‖ := by
      calc
        ν x = ν (‖x‖ • (‖x‖⁻¹ • x)) := by rw [smul_inv_smul₀ hx]
        _ = ‖x‖ * ν (‖x‖⁻¹ • x) := by
          rw [map_smul_eq_mul, Real.norm_of_nonneg hx_pos.le]
        _ = ν (‖x‖⁻¹ • x) * ‖x‖ := mul_comm _ _
    rw [hscale]
    exact mul_le_mul_of_nonneg_right hinf_le hx_pos.le

/-- Any bounded seminorm with `0 < sphereInf ν` belongs to `equivNorms E`. -/
theorem mem_equivNorms_of_sphereInf_pos {ν : BoundedSeminorm E} (h : 0 < sphereInf ν) :
    ν ∈ equivNorms E :=
  mem_equivNorms_iff_exists_lower.mpr ⟨sphereInf ν, h, sphereInf_mul_norm_le ν⟩

/-- Adding any bounded seminorm on the right preserves membership in `equivNorms E`. -/
theorem add_mem_equivNorms_left {ν μ : BoundedSeminorm E} (hν : ν ∈ equivNorms E) :
    ν + μ ∈ equivNorms E := by
  rw [mem_equivNorms_iff_exists_lower] at hν ⊢
  rcases hν with ⟨a, ha, hlow⟩
  refine ⟨a, ha, fun x ↦ ?_⟩
  calc
    a * ‖x‖ ≤ ν x := hlow x
    _ ≤ ν x + μ x := le_add_of_nonneg_right (apply_nonneg μ x)

/-- Adding any bounded seminorm on the left preserves membership in `equivNorms E`. -/
theorem add_mem_equivNorms_right {ν μ : BoundedSeminorm E} (hμ : μ ∈ equivNorms E) :
    ν + μ ∈ equivNorms E := by
  rw [add_comm]
  exact add_mem_equivNorms_left hμ

/-- Scaling an equivalent norm by a positive `ℝ≥0` scalar preserves membership in `equivNorms E`. -/
theorem smul_mem_equivNorms {c : ℝ≥0} (hc : 0 < c) {ν : BoundedSeminorm E}
    (hν : ν ∈ equivNorms E) :
    c • ν ∈ equivNorms E := by
  rw [mem_equivNorms_iff_exists_lower] at hν ⊢
  rcases hν with ⟨a, ha, hlow⟩
  have hc_pos : (0 : ℝ) < c := hc
  refine ⟨(c : ℝ) * a, mul_pos hc_pos ha, fun x ↦ ?_⟩
  change (c : ℝ) * a * ‖x‖ ≤ (c : ℝ) * ν x
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hlow x) hc_pos.le

/-- Perturbing any bounded seminorm `ν` by `ε • normBoundedSeminorm E` with `0 < ε` produces an
equivalent norm in `equivNorms E`. -/
theorem add_smul_normBoundedSeminorm_mem_equivNorms (ν : BoundedSeminorm E) {ε : ℝ≥0}
    (hε : 0 < ε) :
    ν + ε • normBoundedSeminorm E ∈ equivNorms E :=
  add_mem_equivNorms_right (smul_mem_equivNorms hε normBoundedSeminorm_mem_equivNorms)

/-- The cone `equivNorms E` is dense in `BoundedSeminorm E`. -/
theorem dense_equivNorms : Dense (equivNorms E) := by
  rw [Metric.dense_iff]
  intro ν r hr
  let ε : ℝ≥0 := ⟨r / 2, (half_pos hr).le⟩
  have hε : 0 < ε := NNReal.coe_pos.mp (half_pos hr)
  refine ⟨ν + ε • normBoundedSeminorm E, ?_, add_smul_normBoundedSeminorm_mem_equivNorms ν hε⟩
  rw [Metric.mem_ball]
  have hle : dist (ν + ε • normBoundedSeminorm E) ν ≤ r / 2 :=
    dist_add_smul_normBoundedSeminorm_le ν ε
  linarith

/-- For every `ν ∈ equivNorms E`, the open ball `Metric.ball ν (sphereInf ν)` is contained in
`equivNorms E` (valid for all `E` without any nontriviality assumption). -/
theorem ball_sphereInf_subset_equivNorms {ν : BoundedSeminorm E} (hν : ν ∈ equivNorms E) :
    Metric.ball ν (sphereInf ν) ⊆ equivNorms E := by
  intro ν' hν'
  by_cases hE : ∃ x : E, ‖x‖ ≠ 0
  · rw [Metric.mem_ball] at hν'
    rw [mem_equivNorms_iff_exists_lower]
    refine ⟨sphereInf ν - dist ν' ν, sub_pos.mpr hν', fun x ↦ ?_⟩
    have hsph : sphereInf ν * ‖x‖ ≤ ν x := sphereInf_mul_norm_le ν x
    have hdiff : ν x - ν' x ≤ dist ν' ν * ‖x‖ := by
      have habs := BoundedSeminorm.abs_sub_le_dist_mul_norm ν' ν x
      linarith [(abs_le.mp habs).1]
    calc
      (sphereInf ν - dist ν' ν) * ‖x‖ = sphereInf ν * ‖x‖ - dist ν' ν * ‖x‖ := sub_mul _ _ _
      _ ≤ ν x - (ν x - ν' x) := sub_le_sub hsph hdiff
      _ = ν' x := sub_sub_cancel _ _
  · push Not at hE
    have heq : ν' = ν := by
      ext x
      rw [ν'.apply_eq_zero_of_norm_eq_zero (hE x), ν.apply_eq_zero_of_norm_eq_zero (hE x)]
    rwa [heq]

/-- The cone `equivNorms E` is open in `BoundedSeminorm E` for every real seminormed space `E`. -/
theorem isOpen_equivNorms : IsOpen (equivNorms E) := by
  by_cases hE : ∃ x : E, ‖x‖ ≠ 0
  · rcases hE with ⟨x₀, hx₀⟩
    have hx₀_pos : 0 < ‖x₀‖ := lt_of_le_of_ne (norm_nonneg x₀) (Ne.symm hx₀)
    have hsph_ne : (Metric.sphere (0 : E) 1).Nonempty := by
      refine ⟨‖x₀‖⁻¹ • x₀, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hx₀_pos), inv_mul_cancel₀ hx₀]
    rw [Metric.isOpen_iff]
    intro ν hν
    rcases hν with ⟨a, b, ha, hb, hab⟩
    have hpos : 0 < sphereInf ν := by
      have ha_le : a ≤ sphereInf ν := by
        rw [sphereInf_def]
        refine le_csInf (hsph_ne.image ν) ?_
        rintro _ ⟨y, hy, rfl⟩
        rw [Metric.mem_sphere, dist_zero_right] at hy
        simpa only [hy, mul_one] using (hab y).1
      exact ha.trans_le ha_le
    exact ⟨sphereInf ν, hpos, ball_sphereInf_subset_equivNorms ⟨a, b, ha, hb, hab⟩⟩
  · push Not at hE
    have huniv : equivNorms E = Set.univ := by
      ext ν
      simp only [mem_univ, iff_true, mem_equivNorms_iff_exists_lower]
      refine ⟨1, one_pos, fun x ↦ ?_⟩
      rw [hE x, mul_zero]
      exact apply_nonneg ν x
    rw [huniv]
    exact isOpen_univ

/-- The closure of `equivNorms E` in `BoundedSeminorm E` is the entire space. -/
theorem closure_equivNorms : closure (equivNorms E) = Set.univ :=
  dense_equivNorms.closure_eq

/-- Since `equivNorms E` is open, it coincides with its interior in `BoundedSeminorm E`. -/
theorem interior_equivNorms : interior (equivNorms E) = equivNorms E :=
  isOpen_equivNorms.interior_eq

/-! ### 3. Line-distance seminorm -/

/-- Auxiliary attainment lemma: for any `v, x : E`, the continuous map `t ↦ ‖x - t • v‖` on `ℝ`
attains its global minimum on `ℝ`. -/
private lemma exists_forall_le_norm_sub_smul (v x : E) :
    ∃ t₀ : ℝ, ∀ t : ℝ, ‖x - t₀ • v‖ ≤ ‖x - t • v‖ := by
  by_cases hv : ‖v‖ = 0
  · refine ⟨0, fun t ↦ ?_⟩
    have htv : ‖t • v‖ = 0 := by rw [norm_smul, hv, mul_zero]
    have hle : ‖x‖ ≤ ‖x - t • v‖ + ‖t • v‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x - t • v) (t • v)
    rw [zero_smul, sub_zero]
    rw [htv, add_zero] at hle
    exact hle
  · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
    let R : ℝ := 2 * ‖x‖ / ‖v‖
    have hR : 0 ≤ R := div_nonneg (by positivity) hv_pos.le
    have hne : (Set.Icc (-R) R).Nonempty := nonempty_Icc.mpr (by linarith)
    have hcont : ContinuousOn (fun t : ℝ ↦ ‖x - t • v‖) (Set.Icc (-R) R) := by
      fun_prop
    rcases isCompact_Icc.exists_isMinOn hne hcont with ⟨t₀, _, ht₀_min⟩
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-R) R := ⟨by linarith, hR⟩
    have ht₀_le_norm : ‖x - t₀ • v‖ ≤ ‖x‖ := by
      have hmin0 : ‖x - t₀ • v‖ ≤ ‖x - (0 : ℝ) • v‖ := isMinOn_iff.mp ht₀_min 0 h0_mem
      simpa only [zero_smul, sub_zero] using hmin0
    refine ⟨t₀, fun t ↦ ?_⟩
    by_cases ht : |t| ≤ R
    · exact isMinOn_iff.mp ht₀_min t (abs_le.mp ht)
    · push Not at ht
      have hmul : 2 * ‖x‖ < |t| * ‖v‖ := by
        rwa [div_lt_iff₀ hv_pos] at ht
      have htv : |t| * ‖v‖ = ‖t • v‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      have htri : ‖t • v‖ - ‖x‖ ≤ ‖x - t • v‖ := by
        rw [norm_sub_rev]
        exact norm_sub_norm_le (t • v) x
      linarith

/-- The line-distance seminorm `x ↦ inf_{t ∈ ℝ} ‖x - t • v‖` measuring the norm distance from `x`
to the real line spanned by `v : E`. -/
noncomputable def lineDistSeminorm (v : E) : BoundedSeminorm E :=
  BoundedSeminorm.ofLeMulNorm
    (Seminorm.ofSMulLE (fun x ↦ sInf (Set.range fun t : ℝ ↦ ‖x - t • v‖))
      (by
        apply le_antisymm
        · exact csInf_le ⟨0, by rintro _ ⟨t, rfl⟩; exact norm_nonneg _⟩
            ⟨0, by simp⟩
        · exact Real.sInf_nonneg (by rintro _ ⟨t, rfl⟩; exact norm_nonneg _))
      (fun x y ↦ by
        rcases exists_forall_le_norm_sub_smul v x with ⟨t₁, ht₁⟩
        rcases exists_forall_le_norm_sub_smul v y with ⟨t₂, ht₂⟩
        have h₁ : ‖x - t₁ • v‖ ≤ sInf (Set.range fun t : ℝ ↦ ‖x - t • v‖) :=
          le_csInf (range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact ht₁ t)
        have h₂ : ‖y - t₂ • v‖ ≤ sInf (Set.range fun t : ℝ ↦ ‖y - t • v‖) :=
          le_csInf (range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact ht₂ t)
        have hsum : sInf (Set.range fun t : ℝ ↦ ‖(x + y) - t • v‖) ≤
            ‖(x + y) - (t₁ + t₂) • v‖ :=
          csInf_le ⟨0, by rintro _ ⟨t, rfl⟩; exact norm_nonneg _⟩ ⟨t₁ + t₂, rfl⟩
        have heq : (x + y) - (t₁ + t₂) • v = (x - t₁ • v) + (y - t₂ • v) := by
          rw [add_smul]
          abel
        calc
          sInf (Set.range fun t : ℝ ↦ ‖(x + y) - t • v‖)
              ≤ ‖(x - t₁ • v) + (y - t₂ • v)‖ := by rwa [heq] at hsum
          _ ≤ ‖x - t₁ • v‖ + ‖y - t₂ • v‖ := norm_add_le _ _
          _ ≤ sInf (Set.range fun t : ℝ ↦ ‖x - t • v‖) +
                sInf (Set.range fun t : ℝ ↦ ‖y - t • v‖) := add_le_add h₁ h₂)
      (fun r x ↦ by
        rcases exists_forall_le_norm_sub_smul v x with ⟨t₀, ht₀⟩
        have h₀ : ‖x - t₀ • v‖ ≤ sInf (Set.range fun t : ℝ ↦ ‖x - t • v‖) :=
          le_csInf (range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact ht₀ t)
        have hle : sInf (Set.range fun t : ℝ ↦ ‖r • x - t • v‖) ≤ ‖r • x - (r * t₀) • v‖ :=
          csInf_le ⟨0, by rintro _ ⟨t, rfl⟩; exact norm_nonneg _⟩ ⟨r * t₀, rfl⟩
        have heq : r • x - (r * t₀) • v = r • (x - t₀ • v) := by
          rw [mul_smul, smul_sub]
        calc
          sInf (Set.range fun t : ℝ ↦ ‖r • x - t • v‖)
              ≤ ‖r • (x - t₀ • v)‖ := by rwa [heq] at hle
          _ = ‖r‖ * ‖x - t₀ • v‖ := norm_smul r _
          _ ≤ ‖r‖ * sInf (Set.range fun t : ℝ ↦ ‖x - t • v‖) :=
            mul_le_mul_of_nonneg_left h₀ (norm_nonneg r)))
    1
    (fun x ↦ by
      rw [one_mul]
      exact csInf_le ⟨0, by rintro _ ⟨t, rfl⟩; exact norm_nonneg _⟩
        ⟨0, by simp⟩)

/-- Explicit formula for `lineDistSeminorm v x`. -/
theorem lineDistSeminorm_def (v x : E) :
    lineDistSeminorm v x = sInf (Set.range fun t : ℝ ↦ ‖x - t • v‖) :=
  rfl

/-- Upper bound `lineDistSeminorm v x ≤ ‖x - t • v‖` for every scalar `t : ℝ`. -/
theorem lineDistSeminorm_le_sub_smul (v x : E) (t : ℝ) :
    lineDistSeminorm v x ≤ ‖x - t • v‖ :=
  csInf_le ⟨0, by rintro _ ⟨s, rfl⟩; exact norm_nonneg _⟩ ⟨t, rfl⟩

/-- Attainment of the line-distance infimum: for every `v, x : E`, there exists `t : ℝ` such that
`‖x - t • v‖ = lineDistSeminorm v x`. -/
theorem exists_min_lineDist (v x : E) :
    ∃ t : ℝ, ‖x - t • v‖ = lineDistSeminorm v x := by
  rcases exists_forall_le_norm_sub_smul v x with ⟨t₀, ht₀⟩
  refine ⟨t₀, le_antisymm ?_ (lineDistSeminorm_le_sub_smul v x t₀)⟩
  rw [lineDistSeminorm_def]
  exact le_csInf (range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact ht₀ t)

/-- The line-distance seminorm along `v` vanishes at `v`. -/
@[simp, grind =]
theorem lineDistSeminorm_self (v : E) : lineDistSeminorm v v = 0 := by
  apply le_antisymm
  · simpa only [one_smul, sub_self, norm_zero] using lineDistSeminorm_le_sub_smul v v 1
  · exact apply_nonneg (lineDistSeminorm v) v

/-- The line-distance seminorm along `0` is the ambient norm. -/
@[simp, grind =]
theorem lineDistSeminorm_zero_left (x : E) : lineDistSeminorm (0 : E) x = ‖x‖ := by
  rw [lineDistSeminorm_def]
  simp only [smul_zero, sub_zero, range_const, csInf_singleton]

/-- `lineDistSeminorm v x` never exceeds `‖x‖`. -/
theorem lineDistSeminorm_le_norm (v x : E) : lineDistSeminorm v x ≤ ‖x‖ := by
  simpa only [zero_smul, sub_zero] using lineDistSeminorm_le_sub_smul v x 0

/-- The metric distance from `lineDistSeminorm v` to `0` is at most `1`. -/
theorem dist_lineDistSeminorm_zero_le (v : E) : dist (lineDistSeminorm v) 0 ≤ 1 := by
  rw [BoundedSeminorm.dist_le_iff]
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  rw [zero_apply, sub_zero, abs_of_nonneg (apply_nonneg (lineDistSeminorm v) x)]
  exact (lineDistSeminorm_le_norm v x).trans hx

/-- Perturbing `ν` by `c • lineDistSeminorm v` changes `ν` by at most `c` in `dist`. -/
theorem dist_add_smul_lineDistSeminorm_le (ν : BoundedSeminorm E) (c : ℝ≥0) (v : E) :
    dist (ν + c • lineDistSeminorm v) ν ≤ c := by
  calc
    dist (ν + c • lineDistSeminorm v) ν
        = dist (ν + c • lineDistSeminorm v) (ν + 0) := by rw [add_zero]
    _ = dist (c • lineDistSeminorm v) 0 := BoundedSeminorm.dist_add_left ν _ _
    _ = (c : ℝ) * dist (lineDistSeminorm v) 0 := by
      simpa only [smul_zero] using BoundedSeminorm.dist_smul c (lineDistSeminorm v) 0
    _ ≤ (c : ℝ) * 1 := mul_le_mul_of_nonneg_left (dist_lineDistSeminorm_zero_le v) c.coe_nonneg
    _ = c := mul_one _

/-- Every positive `δ`-slice `{x ∈ M | ν x ≤ sInf (ν '' M) + δ}` of a nonempty set `M` is
nonempty. -/
theorem nonempty_sublevel_inf_add {M : Set E} (hM : M.Nonempty) (ν : BoundedSeminorm E) {δ : ℝ}
    (hδ : 0 < δ) :
    {x ∈ M | ν x ≤ sInf (ν '' M) + δ}.Nonempty := by
  rcases exists_lt_of_csInf_lt (hM.image ν) (lt_add_of_pos_right (sInf (ν '' M)) hδ) with
    ⟨_, ⟨x, hxM, rfl⟩, hxlt⟩
  exact ⟨x, hxM, hxlt.le⟩

end SeminormedSpace

/-! ### 4. Equivalent norms on normed spaces and the Stechkin renorming lemma -/

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An equivalent norm on a normed space `E` separates `0`: `ν x = 0` implies `x = 0`. -/
theorem eq_zero_of_mem_equivNorms {ν : BoundedSeminorm E} (hν : ν ∈ equivNorms E) {x : E}
    (hx : ν x = 0) :
    x = 0 := by
  rcases hν with ⟨a, _, ha, _, hab⟩
  have hle : a * ‖x‖ ≤ 0 := by simpa only [hx] using (hab x).1
  have hnorm0 : ‖x‖ ≤ 0 := nonpos_of_mul_nonpos_right hle ha
  exact norm_le_zero_iff.mp hnorm0

/-- For `ν ∈ equivNorms E`, `ν x = 0` holds if and only if `x = 0`. -/
theorem apply_eq_zero_iff_of_mem_equivNorms {ν : BoundedSeminorm E} (hν : ν ∈ equivNorms E)
    {x : E} :
    ν x = 0 ↔ x = 0 :=
  ⟨eq_zero_of_mem_equivNorms hν, fun hx ↦ by rw [hx, map_zero]⟩

/-- Any equivalent norm `ν ∈ equivNorms E` has strictly positive infimum on every nonempty closed
set `K ⊆ E` avoiding `0`. -/
theorem sInf_image_pos_of_mem_equivNorms {K : Set E} (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    (h0 : (0 : E) ∉ K) {ν : BoundedSeminorm E} (hν : ν ∈ equivNorms E) :
    0 < sInf (ν '' K) := by
  rcases Metric.isOpen_iff.mp hK_closed.isOpen_compl 0 h0 with ⟨r, hr, hball⟩
  rcases hν with ⟨a, _, ha, _, hab⟩
  refine lt_of_lt_of_le (mul_pos ha hr) (le_csInf (hK_ne.image ν) ?_)
  rintro _ ⟨z, hzK, rfl⟩
  have hrz : r ≤ ‖z‖ := by
    by_contra hlt
    push Not at hlt
    have hz_ball : z ∈ Metric.ball (0 : E) r := by
      rwa [Metric.mem_ball, dist_zero_right]
    exact hball hz_ball hzK
  exact (mul_le_mul_of_nonneg_left hrz ha.le).trans (hab z).1

/-- Convergence `ν (u i - x) → 0` under an equivalent norm `ν ∈ equivNorms E` is equivalent to
convergence `u i → x` in the ambient norm topology on `E`. -/
theorem tendsto_sub_zero_iff_of_mem_equivNorms {ι : Type*} {l : Filter ι}
    {ν : BoundedSeminorm E} (hν : ν ∈ equivNorms E) {u : ι → E} {x : E} :
    Tendsto (fun i ↦ ν (u i - x)) l (𝓝 0) ↔ Tendsto u l (𝓝 x) := by
  rcases hν with ⟨a, b, ha, _, hab⟩
  constructor
  · intro h
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun i ↦ norm_nonneg _) (fun i ↦ ?_)
      (by simpa only [zero_div] using h.div_const a)
    rw [le_div_iff₀' ha]
    exact (hab (u i - x)).1
  · intro h
    rw [tendsto_iff_norm_sub_tendsto_zero] at h
    refine squeeze_zero (fun i ↦ apply_nonneg ν _) (fun i ↦ (hab (u i - x)).2) ?_
    simpa only [mul_zero] using h.const_mul b

section Nontrivial

variable [Nontrivial E]

/-- On a nontrivial real normed space `E`, a bounded seminorm `ν` is an equivalent norm if and
only if its unit-sphere infimum `sphereInf ν` is strictly positive. -/
theorem mem_equivNorms_iff_sphereInf_pos {ν : BoundedSeminorm E} :
    ν ∈ equivNorms E ↔ 0 < sphereInf ν := by
  constructor
  · rintro ⟨a, _, ha, _, hab⟩
    rcases exists_ne (0 : E) with ⟨x₀, hx₀⟩
    have hx₀_norm : ‖x₀‖ ≠ 0 := norm_ne_zero_iff.mpr hx₀
    have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
    have hsph_ne : (Metric.sphere (0 : E) 1).Nonempty := by
      refine ⟨‖x₀‖⁻¹ • x₀, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hx₀_pos), inv_mul_cancel₀ hx₀_norm]
    refine ha.trans_le (le_csInf (hsph_ne.image ν) ?_)
    rintro _ ⟨y, hy, rfl⟩
    rw [Metric.mem_sphere, dist_zero_right] at hy
    simpa only [hy, mul_one] using (hab y).1
  · exact mem_equivNorms_of_sphereInf_pos

/-- On a nontrivial real normed space `E`, `sphereInf (normBoundedSeminorm E) = 1`. -/
@[simp, grind =]
theorem sphereInf_normBoundedSeminorm : sphereInf (normBoundedSeminorm E) = 1 := by
  rcases exists_ne (0 : E) with ⟨x₀, hx₀⟩
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  have hmem : ‖x₀‖⁻¹ • x₀ ∈ Metric.sphere (0 : E) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hx₀_pos), inv_mul_cancel₀ hx₀_pos.ne']
  apply le_antisymm
  · exact csInf_le ⟨0, by rintro _ ⟨z, _, rfl⟩; exact norm_nonneg z⟩
      ⟨‖x₀‖⁻¹ • x₀, hmem, by
        rw [Metric.mem_sphere, dist_zero_right] at hmem
        simpa only [normBoundedSeminorm_apply] using hmem⟩
  · refine le_csInf ⟨1, ‖x₀‖⁻¹ • x₀, hmem, ?_⟩ ?_
    · rw [Metric.mem_sphere, dist_zero_right] at hmem
      simpa only [normBoundedSeminorm_apply] using hmem
    · rintro _ ⟨z, hz, rfl⟩
      rw [Metric.mem_sphere, dist_zero_right] at hz
      simp [hz]

/-- On a nontrivial real normed space `E`, `dist (normBoundedSeminorm E) 0 = 1`. -/
@[simp, grind =]
theorem dist_normBoundedSeminorm_zero : dist (normBoundedSeminorm E) 0 = 1 := by
  rcases exists_ne (0 : E) with ⟨x₀, hx₀⟩
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  have hmem : ‖x₀‖⁻¹ • x₀ ∈ Metric.closedBall (0 : E) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hx₀_pos), inv_mul_cancel₀ hx₀_pos.ne']
  have hnorm1 : ‖‖x₀‖⁻¹ • x₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx₀_pos), inv_mul_cancel₀ hx₀_pos.ne']
  apply le_antisymm dist_normBoundedSeminorm_zero_le
  have hbd := BoundedSeminorm.abs_sub_le_dist (ν₁ := normBoundedSeminorm E) (ν₂ := 0) hmem
  simpa only [normBoundedSeminorm_apply, zero_apply, sub_zero, abs_norm, hnorm1, abs_one] using hbd

/-- On a nontrivial real normed space `E`, the zero seminorm is not an equivalent norm. -/
theorem zero_notMem_equivNorms : (0 : BoundedSeminorm E) ∉ equivNorms E := by
  intro h0
  rcases exists_ne (0 : E) with ⟨x₀, hx₀⟩
  have hx := eq_zero_of_mem_equivNorms h0 (rfl : (0 : BoundedSeminorm E) x₀ = 0)
  exact hx₀ hx

end Nontrivial

/-- Asymptotic contradiction core for the Stechkin renorming lemma: if `x n, y n ∈ M` are both
`ν`-minimizing sequences with `‖y n - t n • x n‖ → 0` while `c < ‖x n - y n‖` for some `c > 0`,
then `t n → -1`, forcing `(1 / 2 : ℝ) • (x n + y n) → 0` and contradicting `0 ∉ M`. -/
private lemma stechkin_minimizing_pair_false {M : Set E} (hM_closed : IsClosed M)
    (hM_conv : Convex ℝ M) (hM_bdd : Bornology.IsBounded M) (ν : BoundedSeminorm E)
    (hinf : 0 < sInf (ν '' M)) (h0_notMem : (0 : E) ∉ M) {x y : ℕ → E}
    (hxM : ∀ n : ℕ, x n ∈ M) (hyM : ∀ n : ℕ, y n ∈ M)
    (hx_ge : ∀ n : ℕ, sInf (ν '' M) ≤ ν (x n))
    (hx_tendsto : Tendsto (fun n ↦ ν (x n)) atTop (𝓝 (sInf (ν '' M))))
    (hy_tendsto : Tendsto (fun n ↦ ν (y n)) atTop (𝓝 (sInf (ν '' M))))
    {t : ℕ → ℝ} (hline_tendsto : Tendsto (fun n ↦ ‖y n - t n • x n‖) atTop (𝓝 0))
    {c : ℝ} (hc_pos : 0 < c) (hy_dist : ∀ n : ℕ, c < ‖x n - y n‖) : False := by
  have hdiff_ν : Tendsto (fun n ↦ ν (y n) - |t n| * ν (x n)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa only [mul_zero] using hline_tendsto.const_mul (dist ν 0)))
    rw [Real.norm_eq_abs]
    have hsmul : |t n| * ν (x n) = ν (t n • x n) := by rw [map_smul_eq_mul, Real.norm_eq_abs]
    rw [hsmul]
    exact ν.abs_sub_apply_le_dist_zero_mul_norm (y n) (t n • x n)
  have habs_t_mul : Tendsto (fun n ↦ |t n| * ν (x n)) atTop (𝓝 (sInf (ν '' M))) := by
    simpa only [sub_zero, sub_sub_cancel] using hy_tendsto.sub hdiff_ν
  have habs_t : Tendsto (fun n ↦ |t n|) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun n ↦ (|t n| * ν (x n)) / ν (x n)) atTop
        (𝓝 (sInf (ν '' M) / sInf (ν '' M))) :=
      habs_t_mul.div hx_tendsto hinf.ne'
    rw [div_self hinf.ne'] at hdiv
    exact hdiv.congr fun n ↦ mul_div_cancel_right₀ |t n| (hinf.trans_le (hx_ge n)).ne'
  rcases isBounded_iff_forall_norm_le.mp hM_bdd with ⟨B, hB⟩
  let B' : ℝ := max B 0
  have hx_norm_le : ∀ n : ℕ, ‖x n‖ ≤ B' := fun n ↦ (hB (x n) (hxM n)).trans (le_max_left B 0)
  have ht_neg_one : Tendsto t atTop (𝓝 (-1)) := by
    have hw_tendsto :
        Tendsto (fun n ↦ |1 - (|t n|)| * B' + ‖y n - t n • x n‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ |1 - (|t n|)|) atTop (𝓝 0) := by
        simpa only [sub_self, abs_zero] using
          ((tendsto_const_nhds (x := (1 : ℝ))).sub habs_t).abs
      simpa only [zero_mul, add_zero] using (h1.mul_const B').add hline_tendsto
    have hev : ∀ᶠ n in atTop, |1 - (|t n|)| * B' + ‖y n - t n • x n‖ < c :=
      hw_tendsto.eventually (gt_mem_nhds hc_pos)
    refine (habs_t.neg).congr' (hev.mono fun n hn ↦ ?_)
    have htn_neg : t n < 0 := by
      by_contra htn_nonneg
      push Not at htn_nonneg
      have habs_eq : |t n| = t n := abs_of_nonneg htn_nonneg
      have hdecomp : x n - y n = (1 - t n) • x n - (y n - t n • x n) := by
        rw [sub_smul, one_smul]; abel
      have hbound : ‖x n - y n‖ ≤ |1 - (|t n|)| * B' + ‖y n - t n • x n‖ := by
        calc
          ‖x n - y n‖ = ‖(1 - t n) • x n - (y n - t n • x n)‖ := by rw [hdecomp]
          _ ≤ ‖(1 - t n) • x n‖ + ‖y n - t n • x n‖ := norm_sub_le _ _
          _ = |1 - t n| * ‖x n‖ + ‖y n - t n • x n‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ |1 - t n| * B' + ‖y n - t n • x n‖ := by gcongr; exact hx_norm_le n
          _ = |1 - (|t n|)| * B' + ‖y n - t n • x n‖ := by rw [habs_eq]
      linarith [hy_dist n]
    simp [abs_of_neg htn_neg]
  have hsum_zero : Tendsto (fun n ↦ x n + y n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun n ↦ ‖y n - t n • x n‖ + |1 + t n| * B')
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
    · have hdecomp : x n + y n = (y n - t n • x n) + (1 + t n) • x n := by
        rw [add_smul, one_smul]; abel
      calc
        ‖x n + y n‖ = ‖(y n - t n • x n) + (1 + t n) • x n‖ := by rw [hdecomp]
        _ ≤ ‖y n - t n • x n‖ + ‖(1 + t n) • x n‖ := norm_add_le _ _
        _ = ‖y n - t n • x n‖ + |1 + t n| * ‖x n‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖y n - t n • x n‖ + |1 + t n| * B' := by gcongr; exact hx_norm_le n
    · have h1 : Tendsto (fun n ↦ |1 + t n|) atTop (𝓝 0) := by
        simpa only [add_neg_cancel, abs_zero] using
          ((tendsto_const_nhds (x := (1 : ℝ))).add ht_neg_one).abs
      simpa only [zero_mul, add_zero] using hline_tendsto.add (h1.mul_const B')
  have hmid_zero : Tendsto (fun n ↦ (1 / 2 : ℝ) • (x n + y n)) atTop (𝓝 0) := by
    simpa only [smul_zero] using hsum_zero.const_smul (1 / 2 : ℝ)
  have hmid_mem : ∀ n : ℕ, (1 / 2 : ℝ) • (x n + y n) ∈ M := fun n ↦ by
    rw [smul_add]
    exact hM_conv (hxM n) (hyM n) (by positivity) (by positivity) (by ring)
  exact h0_notMem (hM_closed.mem_of_tendsto hmid_zero (Eventually.of_forall hmid_mem))

/-- Key Stechkin renorming perturbation lemma (`Metric.ediam` form): if `M ⊆ E` is nonempty,
closed, convex, and bounded, and `ν : BoundedSeminorm E` satisfies `0 < sInf (ν '' M)`, then for
every `ε > 0` there exist `ν' : BoundedSeminorm E` with `dist ν' ν < ε` and `δ > 0` such that
`Metric.ediam {x ∈ M | ν' x ≤ sInf (ν' '' M) + δ} < ENNReal.ofReal ε`. -/
theorem exists_boundedSeminorm_ediam_lt_of_pos_inf {M : Set E} (hM_ne : M.Nonempty)
    (hM_closed : IsClosed M) (hM_conv : Convex ℝ M) (hM_bdd : Bornology.IsBounded M)
    (ν : BoundedSeminorm E) (hinf : 0 < sInf (ν '' M)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν' : BoundedSeminorm E, dist ν' ν < ε ∧
      ∃ δ > 0, Metric.ediam {x ∈ M | ν' x ≤ sInf (ν' '' M) + δ} < ENNReal.ofReal ε := by
  classical
  have hbdd_ν : BddBelow (ν '' M) := ⟨0, by rintro _ ⟨z, _, rfl⟩; exact apply_nonneg ν z⟩
  have h0_notMem : (0 : E) ∉ M := fun h0M ↦ by
    have hle0 : sInf (ν '' M) ≤ 0 := by simpa only [map_zero] using csInf_le hbdd_ν ⟨0, h0M, rfl⟩
    linarith
  let δSeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hδ_pos : ∀ n : ℕ, 0 < δSeq n := fun n ↦ by positivity
  have hδ_tendsto : Tendsto δSeq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hex_x : ∀ n : ℕ, ∃ x ∈ M, ν x < sInf (ν '' M) + δSeq n := fun n ↦ by
    rcases exists_lt_of_csInf_lt (hM_ne.image ν)
      (lt_add_of_pos_right (sInf (ν '' M)) (hδ_pos n)) with ⟨_, ⟨x, hxM, rfl⟩, hxlt⟩
    exact ⟨x, hxM, hxlt⟩
  choose x hxM hx_lt using hex_x
  have hx_ge : ∀ n : ℕ, sInf (ν '' M) ≤ ν (x n) := fun n ↦ csInf_le hbdd_ν ⟨x n, hxM n, rfl⟩
  have hx_tendsto : Tendsto (fun n ↦ ν (x n)) atTop (𝓝 (sInf (ν '' M))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using tendsto_const_nhds.add hδ_tendsto) hx_ge
      (fun n ↦ (hx_lt n).le)
  let η : ℝ≥0 := ⟨ε / 2, (half_pos hε).le⟩
  let νSeq : ℕ → BoundedSeminorm E := fun n ↦ ν + η • lineDistSeminorm (x n)
  have hνSeq_dist : ∀ n : ℕ, dist (νSeq n) ν < ε := fun n ↦ by
    have hle : dist (νSeq n) ν ≤ ε / 2 := dist_add_smul_lineDistSeminorm_le ν η (x n)
    linarith
  by_contra h_not
  push Not at h_not
  let S : ℕ → Set E := fun n ↦ {z ∈ M | νSeq n z ≤ sInf (νSeq n '' M) + δSeq n}
  have hS_ediam : ∀ n : ℕ, ENNReal.ofReal ε ≤ Metric.ediam (S n) :=
    fun n ↦ h_not (νSeq n) (hνSeq_dist n) (δSeq n) (hδ_pos n)
  let c : ℝ := ε / 3
  have hc_pos : 0 < c := by positivity
  have hex_y : ∀ n : ℕ, ∃ y ∈ S n, c < ‖x n - y‖ := fun n ↦ by
    have hnot_le : ¬ Metric.ediam (S n) ≤ ENNReal.ofReal (2 * c) := by
      refine not_le_of_gt ?_
      have h2c : 2 * c < ε := by dsimp [c]; linarith
      exact ((ENNReal.ofReal_lt_ofReal_iff hε).mpr h2c).trans_le (hS_ediam n)
    rw [Metric.ediam_le_iff] at hnot_le
    push Not at hnot_le
    rcases hnot_le with ⟨u, huS, w, hwS, hdist_uw⟩
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)] at hdist_uw
    have htri : dist u w ≤ dist (x n) u + dist (x n) w := dist_triangle_left u w (x n)
    rw [dist_eq_norm] at hdist_uw
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at htri
    by_cases hxu : c < ‖x n - u‖
    · exact ⟨u, huS, hxu⟩
    · exact ⟨w, hwS, by linarith⟩
  choose y hyS hy_dist using hex_y
  have hyM : ∀ n : ℕ, y n ∈ M := fun n ↦ (hyS n).1
  choose t ht using fun n ↦ exists_min_lineDist (x n) (y n)
  have hνSeq_yn : ∀ n : ℕ, νSeq n (y n) = ν (y n) + (ε / 2) * ‖y n - t n • x n‖ := fun n ↦ by
    change ν (y n) + (ε / 2) * lineDistSeminorm (x n) (y n) = _
    rw [← ht n]
  have htrd : ∀ n : ℕ, νSeq n (y n) ≤ ν (x n) + δSeq n := fun n ↦ by
    have hbdd_n : BddBelow (νSeq n '' M) :=
      ⟨0, by rintro _ ⟨z, _, rfl⟩; exact apply_nonneg (νSeq n) z⟩
    have hinf_le_xn : sInf (νSeq n '' M) ≤ νSeq n (x n) := csInf_le hbdd_n ⟨x n, hxM n, rfl⟩
    have hxn : νSeq n (x n) = ν (x n) := by simp [νSeq]
    linarith [(hyS n).2]
  have hy_tendsto : Tendsto (fun n ↦ ν (y n)) atTop (𝓝 (sInf (ν '' M))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using hx_tendsto.add hδ_tendsto)
      (fun n ↦ csInf_le hbdd_ν ⟨y n, hyM n, rfl⟩) (fun n ↦ ?_)
    have h1 := htrd n
    rw [hνSeq_yn n] at h1
    have hnn : 0 ≤ (ε / 2) * ‖y n - t n • x n‖ := by positivity
    linarith
  have hline_tendsto : Tendsto (fun n ↦ ‖y n - t n • x n‖) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun n ↦ (ν (x n) - ν (y n) + δSeq n) / (ε / 2))
      (fun n ↦ norm_nonneg _) (fun n ↦ ?_) ?_
    · rw [le_div_iff₀' (half_pos hε)]
      have h1 := htrd n
      rw [hνSeq_yn n] at h1
      linarith
    · have hnum : Tendsto (fun n ↦ ν (x n) - ν (y n) + δSeq n) atTop (𝓝 0) := by
        simpa only [sub_self, zero_add] using (hx_tendsto.sub hy_tendsto).add hδ_tendsto
      simpa only [zero_div] using hnum.div_const (ε / 2)
  exact stechkin_minimizing_pair_false hM_closed hM_conv hM_bdd ν hinf h0_notMem hxM hyM
    hx_ge hx_tendsto hy_tendsto hline_tendsto hc_pos hy_dist

/-- Key Stechkin renorming perturbation lemma (`Metric.diam` form): if `M ⊆ E` is nonempty,
closed, convex, and bounded, and `ν : BoundedSeminorm E` satisfies `0 < sInf (ν '' M)`, then for
every `ε > 0` there exist `ν' ∈ Metric.closedBall ν ε` and `δ > 0` such that
`Metric.diam {x ∈ M | ν' x ≤ sInf (ν' '' M) + δ} < ε`. -/
theorem lem_stech_key {M : Set E} (hM_ne : M.Nonempty) (hM_closed : IsClosed M)
    (hM_conv : Convex ℝ M) (hM_bdd : Bornology.IsBounded M) (ν : BoundedSeminorm E)
    (hinf : 0 < sInf (ν '' M)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν' ∈ Metric.closedBall ν ε,
      ∃ δ > 0, Metric.diam {x ∈ M | ν' x ≤ sInf (ν' '' M) + δ} < ε := by
  rcases exists_boundedSeminorm_ediam_lt_of_pos_inf hM_ne hM_closed hM_conv hM_bdd ν hinf hε with
    ⟨ν', hdist, δ, hδ, hediam⟩
  refine ⟨ν', Metric.mem_closedBall.mpr hdist.le, δ, hδ, ?_⟩
  rw [Metric.diam]
  exact ENNReal.toReal_lt_of_lt_ofReal hediam

end NormedSpace

end Papers.arxiv_2410_09526
