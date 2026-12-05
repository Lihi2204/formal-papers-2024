module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Lüchtrath, Christian Mönch, "A very
   short proof of Sidorenko's inequality for counts of homomorphism between graphs",
   arXiv:2408.01478, https://arxiv.org/abs/2408.01478, DOI:
   https://doi.org/10.1017/S000497272500019X. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_01478.HomCount
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Sidorenko's Inequality for Graph Homomorphism Counts and Hoffman's Matrix Inequality

Formalization of the main theorem (`thm:sidoalt`), both the Hölder-based and weighted AM-GM-based
leaf-regrouping proofs, the leaf-count maximum monotonicity lemma (`eq:Cor28`), the double-star
reduction for non-star trees, and Hoffman's matrix inequality from `arXiv:2408.01478v2`
(`sidosimplev2.tex`).

## Main declarations

* `Papers.«arxiv-2408.01478».holder_leaf_step`: Hölder inequality step (`eq:finaleq`).
* `Papers.«arxiv-2408.01478».amgm_leaf_step`: alternative weighted AM-GM step (`L206-212`).
* `Papers.«arxiv-2408.01478».treesWithLeaves`, `maxHomOfLeaves`, `maxHomOfLeaves_le_succ`:
  leaf-count classes `\mathcal{T}(k, \ell)` and monotonicity (`eq:Cor28`).
* `Papers.«arxiv-2408.01478».sidorenko_tree`: `#hom(T, H) ≤ #hom(S_k, H)` (`eq:targetineq`).
* `Papers.«arxiv-2408.01478».sidorenko_connected`, `sidorenko_homLe`: Theorem 1 (`thm:sidoalt`).
* `Papers.«arxiv-2408.01478».hoffman_matrix_ineq`: Hoffman's matrix inequality (`L132-135`).

## Source correspondence

Corresponds to `sidosimplev2.tex` (`arXiv:2408.01478v2`):
* Theorem 1 (`sidosimplev2.tex:123-128`, `thm:sidoalt`): `sidorenko_connected`, `sidorenko_homLe`.
* Spanning tree reduction (`sidosimplev2.tex:147-150`, `eq:targetineq`): `sidorenko_tree`.
* Leaf-count monotonicity (`sidosimplev2.tex:151-154`, `eq:Cor28`): `maxHomOfLeaves_le_succ`.
* Hölder step (`sidosimplev2.tex:162-179`, `eq:finaleq`, `eq:forkoff`): `holder_leaf_step`,
  `regroup_hom_le_max`.
* Alternative AM-GM step (`sidosimplev2.tex:205-212`): `amgm_leaf_step`,
  `leaf_push_bound_of_amgm`, `regroup_hom_le_max_of_amgm`.
* Hoffman's matrix inequality (`sidosimplev2.tex:132-135`): `hoffman_matrix_ineq`,
  `hoffman_matrix_ineq_pos`.

-/

public section

namespace Papers.arxiv_2408_01478

open SimpleGraph Filter Topology

/-! ### 1. Hölder and Weighted AM-GM Leaf-Regrouping Inequalities -/

section LeafInequalities

/-- Hölder's inequality step (`eq:finaleq`): for nonnegative weights `w u v` and degrees `deg u`,
`d₁, d₂ ≥ 1`, the weighted sum of `deg u ^ d₁ * deg v ^ d₂` is bounded by the weighted geometric
mean of the marginal `(d₁ + d₂)`-th moments. -/
theorem holder_leaf_step {W : Type*} [Fintype W] (w : W → W → ℕ) (deg : W → ℕ)
    {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) :
    ((∑ u : W, ∑ v : W, w u v * deg u ^ d₁ * deg v ^ d₂ : ℕ) : ℝ) ≤
      ((∑ u : W, (∑ v : W, w u v) * deg u ^ (d₁ + d₂) : ℕ) : ℝ) ^
          ((d₁ : ℝ) / ((d₁ : ℝ) + d₂)) *
        ((∑ v : W, (∑ u : W, w u v) * deg v ^ (d₁ + d₂) : ℕ) : ℝ) ^
          ((d₂ : ℝ) / ((d₁ : ℝ) + d₂)) := by
  have hd1pos : (0 : ℝ) < d₁ := by positivity
  have hd2pos : (0 : ℝ) < d₂ := by positivity
  have hsumpos : (0 : ℝ) < (d₁ : ℝ) + d₂ := by positivity
  set p : ℝ := ((d₁ : ℝ) + d₂) / d₁
  set q : ℝ := ((d₁ : ℝ) + d₂) / d₂
  have hp1 : 1 < p := by
    rw [one_lt_div hd1pos]
    linarith
  have hq1 : 1 < q := by
    rw [one_lt_div hd2pos]
    linarith
  have hpq_inv : p⁻¹ + q⁻¹ = 1 := by
    simp only [p, q, inv_div]
    field_simp
  have hpq : Real.HolderConjugate p q :=
    ⟨by simpa using hpq_inv, by positivity, by positivity⟩
  let f : W × W → ℝ := fun z ↦ (w z.1 z.2 : ℝ) ^ p⁻¹ * (deg z.1 : ℝ) ^ d₁
  let g : W × W → ℝ := fun z ↦ (w z.1 z.2 : ℝ) ^ q⁻¹ * (deg z.2 : ℝ) ^ d₂
  have hf_nn : ∀ z ∈ (Finset.univ : Finset (W × W)), 0 ≤ f z := fun z _ ↦ by
    dsimp [f]
    positivity
  have hg_nn : ∀ z ∈ (Finset.univ : Finset (W × W)), 0 ≤ g z := fun z _ ↦ by
    dsimp [g]
    positivity
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ) hpq hf_nn hg_nn
  have hlhs : ∑ z : W × W, f z * g z =
      ((∑ u : W, ∑ v : W, w u v * deg u ^ d₁ * deg v ^ d₂ : ℕ) : ℝ) := by
    rw [Nat.cast_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    dsimp [f, g]
    have hmul : ((w u v : ℝ) ^ p⁻¹ * (deg u : ℝ) ^ d₁) *
        ((w u v : ℝ) ^ q⁻¹ * (deg v : ℝ) ^ d₂) =
        ((w u v : ℝ) ^ p⁻¹ * (w u v : ℝ) ^ q⁻¹) * ((deg u : ℝ) ^ d₁ * (deg v : ℝ) ^ d₂) := by
      ring
    rw [hmul, ← Real.rpow_add' (Nat.cast_nonneg _) (by rw [hpq_inv]; norm_num), hpq_inv,
      Real.rpow_one]
    push_cast
    ring
  have hrhs1 : ∑ z : W × W, f z ^ p =
      ((∑ u : W, (∑ v : W, w u v) * deg u ^ (d₁ + d₂) : ℕ) : ℝ) := by
    rw [Nat.cast_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Nat.cast_mul, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    dsimp [f]
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (Nat.cast_nonneg _), inv_mul_cancel₀ (by positivity), Real.rpow_one,
      ← Real.rpow_natCast (deg u : ℝ) d₁, ← Real.rpow_mul (Nat.cast_nonneg _)]
    have hexp : (d₁ : ℝ) * p = ((d₁ + d₂ : ℕ) : ℝ) := by
      simp only [p, Nat.cast_add]
      field_simp
    rw [hexp, Real.rpow_natCast, ← Nat.cast_pow]
  have hrhs2 : ∑ z : W × W, g z ^ q =
      ((∑ v : W, (∑ u : W, w u v) * deg v ^ (d₁ + d₂) : ℕ) : ℝ) := by
    rw [Nat.cast_sum, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Nat.cast_mul, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    dsimp [g]
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (Nat.cast_nonneg _), inv_mul_cancel₀ (by positivity), Real.rpow_one,
      ← Real.rpow_natCast (deg v : ℝ) d₂, ← Real.rpow_mul (Nat.cast_nonneg _)]
    have hexp : (d₂ : ℝ) * q = ((d₁ + d₂ : ℕ) : ℝ) := by
      simp only [q, Nat.cast_add]
      field_simp
    rw [hexp, Real.rpow_natCast, ← Nat.cast_pow]
  have h1p : 1 / p = (d₁ : ℝ) / ((d₁ : ℝ) + d₂) := by simp [p, one_div, inv_div]
  have h1q : 1 / q = (d₂ : ℝ) / ((d₁ : ℝ) + d₂) := by simp [q, one_div, inv_div]
  rw [hlhs, hrhs1, hrhs2, h1p, h1q] at hholder
  exact hholder

private lemma leaf_weight_add_eq_one {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) :
    (d₁ : ℝ) / ((d₁ : ℝ) + d₂) + (d₂ : ℝ) / ((d₁ : ℝ) + d₂) = 1 := by
  have hd1pos : (0 : ℝ) < d₁ := by positivity
  have hd2pos : (0 : ℝ) < d₂ := by positivity
  have hsumpos : (0 : ℝ) < (d₁ : ℝ) + d₂ := by positivity
  field_simp

/-- Alternative weighted AM-GM step (`sidosimplev2.tex:206-212`): bounds the cross-term sum
by the convex combination of the two marginal `(d₁ + d₂)`-th moments. -/
theorem amgm_leaf_step {W : Type*} [Fintype W] (w : W → W → ℕ) (deg : W → ℕ)
    {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) :
    ((∑ u : W, ∑ v : W, w u v * deg u ^ d₁ * deg v ^ d₂ : ℕ) : ℝ) ≤
      ((d₁ : ℝ) / ((d₁ : ℝ) + d₂)) *
          ((∑ u : W, (∑ v : W, w u v) * deg u ^ (d₁ + d₂) : ℕ) : ℝ) +
        ((d₂ : ℝ) / ((d₁ : ℝ) + d₂)) *
          ((∑ v : W, (∑ u : W, w u v) * deg v ^ (d₁ + d₂) : ℕ) : ℝ) := by
  set θ₁ : ℝ := (d₁ : ℝ) / ((d₁ : ℝ) + d₂)
  set θ₂ : ℝ := (d₂ : ℝ) / ((d₁ : ℝ) + d₂)
  have hθ₁ : 0 ≤ θ₁ := by positivity
  have hθ₂ : 0 ≤ θ₂ := by positivity
  have hθ : θ₁ + θ₂ = 1 := leaf_weight_add_eq_one hd₁ hd₂
  have hd1pos : (0 : ℝ) < d₁ := by positivity
  have hd2pos : (0 : ℝ) < d₂ := by positivity
  have hsumpos : (0 : ℝ) < (d₁ : ℝ) + d₂ := by positivity
  have hpoint : ∀ u v : W,
      (w u v : ℝ) * (deg u : ℝ) ^ d₁ * (deg v : ℝ) ^ d₂ ≤
        (w u v : ℝ) * (θ₁ * (deg u : ℝ) ^ (d₁ + d₂) + θ₂ * (deg v : ℝ) ^ (d₁ + d₂)) := by
    intro u v
    have hpow1 : (deg u : ℝ) ^ d₁ = ((deg u : ℝ) ^ (d₁ + d₂)) ^ θ₁ := by
      rw [← Real.rpow_natCast (deg u : ℝ) (d₁ + d₂), ← Real.rpow_mul (Nat.cast_nonneg _)]
      have hexp : ((d₁ + d₂ : ℕ) : ℝ) * θ₁ = (d₁ : ℝ) := by
        simp only [θ₁, Nat.cast_add]
        field_simp
      rw [hexp, Real.rpow_natCast]
    have hpow2 : (deg v : ℝ) ^ d₂ = ((deg v : ℝ) ^ (d₁ + d₂)) ^ θ₂ := by
      rw [← Real.rpow_natCast (deg v : ℝ) (d₁ + d₂), ← Real.rpow_mul (Nat.cast_nonneg _)]
      have hexp : ((d₁ + d₂ : ℕ) : ℝ) * θ₂ = (d₂ : ℝ) := by
        simp only [θ₂, Nat.cast_add]
        field_simp
      rw [hexp, Real.rpow_natCast]
    have hamgm := Real.geom_mean_le_arith_mean2_weighted hθ₁ hθ₂
      (pow_nonneg (Nat.cast_nonneg (deg u)) (d₁ + d₂))
      (pow_nonneg (Nat.cast_nonneg (deg v)) (d₁ + d₂)) hθ
    rw [← hpow1, ← hpow2] at hamgm
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hamgm (Nat.cast_nonneg _)
  have hsum : ((∑ u : W, ∑ v : W, w u v * deg u ^ d₁ * deg v ^ d₂ : ℕ) : ℝ) ≤
      ∑ u : W, ∑ v : W,
        (w u v : ℝ) * (θ₁ * (deg u : ℝ) ^ (d₁ + d₂) + θ₂ * (deg v : ℝ) ^ (d₁ + d₂)) := by
    rw [Nat.cast_sum]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [Nat.cast_sum]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    push_cast
    exact hpoint u v
  refine hsum.trans_eq ?_
  have hsplit : ∑ u : W, ∑ v : W,
      (w u v : ℝ) * (θ₁ * (deg u : ℝ) ^ (d₁ + d₂) + θ₂ * (deg v : ℝ) ^ (d₁ + d₂)) =
      (∑ u : W, ∑ v : W, θ₁ * ((w u v : ℝ) * (deg u : ℝ) ^ (d₁ + d₂))) +
      (∑ u : W, ∑ v : W, θ₂ * ((w u v : ℝ) * (deg v : ℝ) ^ (d₁ + d₂))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hsplit]
  congr 1
  · simp_rw [← Finset.mul_sum]
    congr 1
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Nat.cast_mul, Nat.cast_sum, Finset.sum_mul]
    simp only [Nat.cast_pow]
  · rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    congr 1
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Nat.cast_mul, Nat.cast_sum, Finset.sum_mul]
    simp only [Nat.cast_pow]

/-- Natural-number upper bound deduced from `holder_leaf_step` (matching `eq:forkoff`). -/
theorem leaf_push_bound {W : Type*} [Fintype W] (w : W → W → ℕ) (deg : W → ℕ)
    {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) :
    ∑ u : W, ∑ v : W, w u v * deg u ^ d₁ * deg v ^ d₂ ≤
      max (∑ u : W, (∑ v : W, w u v) * deg u ^ (d₁ + d₂))
        (∑ v : W, (∑ u : W, w u v) * deg v ^ (d₁ + d₂)) := by
  set S₁ : ℕ := ∑ u : W, (∑ v : W, w u v) * deg u ^ (d₁ + d₂)
  set S₂ : ℕ := ∑ v : W, (∑ u : W, w u v) * deg v ^ (d₁ + d₂)
  set M : ℕ := max S₁ S₂
  have h1 : (S₁ : ℝ) ≤ M := Nat.cast_le.mpr (le_max_left S₁ S₂)
  have h2 : (S₂ : ℝ) ≤ M := Nat.cast_le.mpr (le_max_right S₁ S₂)
  have hhold := holder_leaf_step w deg hd₁ hd₂
  set θ₁ : ℝ := (d₁ : ℝ) / ((d₁ : ℝ) + d₂)
  set θ₂ : ℝ := (d₂ : ℝ) / ((d₁ : ℝ) + d₂)
  have hθ₁ : 0 ≤ θ₁ := by positivity
  have hθ₂ : 0 ≤ θ₂ := by positivity
  have hθ : θ₁ + θ₂ = 1 := leaf_weight_add_eq_one hd₁ hd₂
  have hrhs : (S₁ : ℝ) ^ θ₁ * (S₂ : ℝ) ^ θ₂ ≤ (M : ℝ) := by
    calc
      (S₁ : ℝ) ^ θ₁ * (S₂ : ℝ) ^ θ₂
          ≤ (M : ℝ) ^ θ₁ * (M : ℝ) ^ θ₂ :=
        mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg _) h1 hθ₁)
          (Real.rpow_le_rpow (Nat.cast_nonneg _) h2 hθ₂) (by positivity) (by positivity)
      _ = (M : ℝ) ^ (θ₁ + θ₂) :=
        (Real.rpow_add' (Nat.cast_nonneg _) (by rw [hθ]; norm_num)).symm
      _ = (M : ℝ) := by rw [hθ, Real.rpow_one]
  exact Nat.cast_le.mp (hhold.trans hrhs)

/-- Regrouping bound (`eq:finaleq` + `eq:forkoff`): for any finite tree `T` and two distinct
skeleton leaves `b₁, b₂`, `#hom(T, H) ≤ max #hom(regroupLeaves T b₁ b₂, H)
#hom(regroupLeaves T b₂ b₁, H)`. -/
theorem regroup_hom_le_max {V W : Type*} [Finite V] [Finite W] {T : SimpleGraph V}
    {b₁ b₂ : V} (hb₁ : T.IsNonLeaf b₁) (hb₂ : T.IsNonLeaf b₂) (hne : b₁ ≠ b₂)
    (hsk₁ : (T.induce T.leafSetᶜ).IsLeaf ⟨b₁, hb₁.not_isLeaf⟩)
    (hsk₂ : (T.induce T.leafSetᶜ).IsLeaf ⟨b₂, hb₂.not_isLeaf⟩)
    (H : SimpleGraph W) :
    Nat.card (T →g H) ≤
      max (Nat.card (regroupLeaves T b₁ b₂ →g H))
        (Nat.card (regroupLeaves T b₂ b₁ →g H)) := by
  classical
  have : Fintype W := Fintype.ofFinite W
  have hd₁ : 1 ≤ (T.leafNeighbors b₁).ncard :=
    one_le_ncard_leafNeighbors_of_isLeaf_skeleton hb₁ hsk₁
  have hd₂ : 1 ≤ (T.leafNeighbors b₂).ncard :=
    one_le_ncard_leafNeighbors_of_isLeaf_skeleton hb₂ hsk₂
  rw [natCard_hom_eq_sum_baseTree T hb₁ hb₂ hne H,
    natCard_hom_regroupLeaves_eq_sum_baseTree T hb₁ hb₂ hne H,
    natCard_hom_regroupLeaves_swap_eq_sum_baseTree T hb₁ hb₂ hne H]
  exact leaf_push_bound (baseFiberCard T hb₁ hb₂ H) (fun v ↦ H.degree v) hd₁ hd₂

/-- Alternative proof of `leaf_push_bound` via weighted AM-GM (`sidosimplev2.tex:206-212`). -/
theorem leaf_push_bound_of_amgm {W : Type*} [Fintype W] (w : W → W → ℕ) (deg : W → ℕ)
    {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) :
    ∑ u : W, ∑ v : W, w u v * deg u ^ d₁ * deg v ^ d₂ ≤
      max (∑ u : W, (∑ v : W, w u v) * deg u ^ (d₁ + d₂))
        (∑ v : W, (∑ u : W, w u v) * deg v ^ (d₁ + d₂)) := by
  have hamgm := amgm_leaf_step w deg hd₁ hd₂
  have hθ := leaf_weight_add_eq_one hd₁ hd₂
  have h1 : ((∑ u : W, (∑ v : W, w u v) * deg u ^ (d₁ + d₂) : ℕ) : ℝ) ≤
      (max (∑ u : W, (∑ v : W, w u v) * deg u ^ (d₁ + d₂))
        (∑ v : W, (∑ u : W, w u v) * deg v ^ (d₁ + d₂)) : ℕ) :=
    Nat.cast_le.mpr (le_max_left _ _)
  have h2 : ((∑ v : W, (∑ u : W, w u v) * deg v ^ (d₁ + d₂) : ℕ) : ℝ) ≤
      (max (∑ u : W, (∑ v : W, w u v) * deg u ^ (d₁ + d₂))
        (∑ v : W, (∑ u : W, w u v) * deg v ^ (d₁ + d₂)) : ℕ) :=
    Nat.cast_le.mpr (le_max_right _ _)
  have hcomb : ((d₁ : ℝ) / ((d₁ : ℝ) + d₂)) *
        ((∑ u : W, (∑ v : W, w u v) * deg u ^ (d₁ + d₂) : ℕ) : ℝ) +
      ((d₂ : ℝ) / ((d₁ : ℝ) + d₂)) *
        ((∑ v : W, (∑ u : W, w u v) * deg v ^ (d₁ + d₂) : ℕ) : ℝ) ≤
      (max (∑ u : W, (∑ v : W, w u v) * deg u ^ (d₁ + d₂))
        (∑ v : W, (∑ u : W, w u v) * deg v ^ (d₁ + d₂)) : ℕ) := by
    calc
      ((d₁ : ℝ) / ((d₁ : ℝ) + d₂)) *
            ((∑ u : W, (∑ v : W, w u v) * deg u ^ (d₁ + d₂) : ℕ) : ℝ) +
          ((d₂ : ℝ) / ((d₁ : ℝ) + d₂)) *
            ((∑ v : W, (∑ u : W, w u v) * deg v ^ (d₁ + d₂) : ℕ) : ℝ)
          ≤ ((d₁ : ℝ) / ((d₁ : ℝ) + d₂)) *
              ((max (∑ u : W, (∑ v : W, w u v) * deg u ^ (d₁ + d₂))
                (∑ v : W, (∑ u : W, w u v) * deg v ^ (d₁ + d₂)) : ℕ) : ℝ) +
            ((d₂ : ℝ) / ((d₁ : ℝ) + d₂)) *
              ((max (∑ u : W, (∑ v : W, w u v) * deg u ^ (d₁ + d₂))
                (∑ v : W, (∑ u : W, w u v) * deg v ^ (d₁ + d₂)) : ℕ) : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
          (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = (((d₁ : ℝ) / ((d₁ : ℝ) + d₂)) + ((d₂ : ℝ) / ((d₁ : ℝ) + d₂))) *
            ((max (∑ u : W, (∑ v : W, w u v) * deg u ^ (d₁ + d₂))
              (∑ v : W, (∑ u : W, w u v) * deg v ^ (d₁ + d₂)) : ℕ) : ℝ) := by ring
      _ = ((max (∑ u : W, (∑ v : W, w u v) * deg u ^ (d₁ + d₂))
            (∑ v : W, (∑ u : W, w u v) * deg v ^ (d₁ + d₂)) : ℕ) : ℝ) := by
        rw [hθ, one_mul]
  exact Nat.cast_le.mp (hamgm.trans hcomb)

/-- Alternative proof of the leaf-regrouping inequality (`sidosimplev2.tex:206-212`) using
weighted AM-GM rather than Hölder's inequality. -/
theorem regroup_hom_le_max_of_amgm {V W : Type*} [Finite V] [Finite W] {T : SimpleGraph V}
    {b₁ b₂ : V} (hb₁ : T.IsNonLeaf b₁) (hb₂ : T.IsNonLeaf b₂) (hne : b₁ ≠ b₂)
    (hsk₁ : (T.induce T.leafSetᶜ).IsLeaf ⟨b₁, hb₁.not_isLeaf⟩)
    (hsk₂ : (T.induce T.leafSetᶜ).IsLeaf ⟨b₂, hb₂.not_isLeaf⟩)
    (H : SimpleGraph W) :
    Nat.card (T →g H) ≤
      max (Nat.card (regroupLeaves T b₁ b₂ →g H))
        (Nat.card (regroupLeaves T b₂ b₁ →g H)) := by
  classical
  have : Fintype W := Fintype.ofFinite W
  have hd₁ : 1 ≤ (T.leafNeighbors b₁).ncard :=
    one_le_ncard_leafNeighbors_of_isLeaf_skeleton hb₁ hsk₁
  have hd₂ : 1 ≤ (T.leafNeighbors b₂).ncard :=
    one_le_ncard_leafNeighbors_of_isLeaf_skeleton hb₂ hsk₂
  rw [natCard_hom_eq_sum_baseTree T hb₁ hb₂ hne H,
    natCard_hom_regroupLeaves_eq_sum_baseTree T hb₁ hb₂ hne H,
    natCard_hom_regroupLeaves_swap_eq_sum_baseTree T hb₁ hb₂ hne H]
  exact leaf_push_bound_of_amgm (baseFiberCard T hb₁ hb₂ H) (fun v ↦ H.degree v) hd₁ hd₂

end LeafInequalities

/-! ### 2. Leaf-Count Classes `\mathcal{T}(k, \ell)` and Sidorenko's Inequality -/

section SidorenkoMain

private lemma iso_isTree {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (hG₁ : G₁.IsTree) : G₂.IsTree := by
  have hconn : G₂.Connected := by
    have : Nonempty V₂ := ⟨e hG₁.nonempty.some⟩
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨w⟩ := hG₁.connected.preconnected (e.symm x) (e.symm y)
    exact ⟨(w.map e.toHom).copy (e.apply_symm_apply x) (e.apply_symm_apply y)⟩
  refine ⟨hconn, isAcyclic_iff_forall_adj_isBridge.mpr fun u v huv ↦ ?_⟩
  have huv₁ : G₁.Adj (e.symm u) (e.symm v) := e.symm.map_rel_iff.mpr huv
  have hbr := isAcyclic_iff_forall_adj_isBridge.mp hG₁.isAcyclic huv₁
  refine isBridge_iff.mpr fun ⟨q⟩ ↦ (isBridge_iff.mp hbr) ?_
  have hmap : ∀ {x y : V₂}, (G₂.deleteEdges {s(u, v)}).Walk x y →
      (G₁.deleteEdges {s(e.symm u, e.symm v)}).Walk (e.symm x) (e.symm y) := fun q ↦ by
    induction q with
    | nil => exact .nil
    | @cons a b c hadj _ ih =>
      obtain ⟨hab, hne⟩ := deleteEdges_adj.mp hadj
      have hne1 : s(e.symm a, e.symm b) ∉
          ({s(e.symm u, e.symm v)} : Set (Sym2 V₁)) := by
        intro heq
        rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
        apply hne
        rw [Set.mem_singleton_iff, Sym2.eq_iff]
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨e.symm.injective h1, e.symm.injective h2⟩
        · exact Or.inr ⟨e.symm.injective h1, e.symm.injective h2⟩
      exact .cons (deleteEdges_adj.mpr ⟨e.symm.map_rel_iff.mpr hab, hne1⟩) ih
  exact ⟨hmap q⟩

private lemma starGraph_iso_zero {V : Type*} [Fintype V] (k : ℕ) (hk : Fintype.card V = k + 1)
    (r : V) : Nonempty (starGraph r ≃g starGraph (0 : Fin (k + 1))) := by
  let e₀ : V ≃ Fin (k + 1) := Fintype.equivFinOfCardEq hk
  let e : V ≃ Fin (k + 1) := e₀.trans (Equiv.swap (e₀ r) 0)
  have her : e r = 0 := by simp [e]
  refine ⟨⟨e, fun {x y} ↦ ?_⟩⟩
  rw [starGraph_adj, starGraph_adj, ← her]
  simp [e.injective.eq_iff]

/-- The finite set `\mathcal{T}(k, \ell)` of `k`-edge trees on `Fin (k + 1)` having exactly `ℓ`
leaves. -/
noncomputable def treesWithLeaves (k ℓ : ℕ) : Finset (SimpleGraph (Fin (k + 1))) := by
  classical
  exact Finset.univ.filter fun T ↦ T.IsTree ∧ T.leafFinset.card = ℓ

theorem mem_treesWithLeaves_iff {k ℓ : ℕ} {T : SimpleGraph (Fin (k + 1))} :
    T ∈ treesWithLeaves k ℓ ↔ T.IsTree ∧ T.leafFinset.card = ℓ := by
  classical
  simp [treesWithLeaves]

/-- The maximum homomorphism count `\max_{T ∈ \mathcal{T}(k, \ell)} \sharp\mathrm{hom}(T, H)`.
-/
noncomputable def maxHomOfLeaves (k ℓ : ℕ) {W : Type*} (H : SimpleGraph W) : ℕ :=
  (treesWithLeaves k ℓ).sup fun T ↦ Nat.card (T →g H)

theorem le_maxHomOfLeaves {k ℓ : ℕ} {T : SimpleGraph (Fin (k + 1))}
    (hmem : T ∈ treesWithLeaves k ℓ) {W : Type*} (H : SimpleGraph W) :
    Nat.card (T →g H) ≤ maxHomOfLeaves k ℓ H :=
  Finset.le_sup (f := fun T ↦ Nat.card (T →g H)) hmem

/-- Leaf-count maximum monotonicity (`eq:Cor28`): for `2 ≤ k` and `ℓ < k`,
`max_{T ∈ T(k, ℓ)} #hom(T, H) ≤ max_{T ∈ T(k, ℓ + 1)} #hom(T, H)`. -/
theorem maxHomOfLeaves_le_succ {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : ℓ < k)
    {W : Type*} [Finite W] (H : SimpleGraph W) :
    maxHomOfLeaves k ℓ H ≤ maxHomOfLeaves k (ℓ + 1) H := by
  refine Finset.sup_le fun T hT ↦ ?_
  rw [mem_treesWithLeaves_iff] at hT
  rcases hT with ⟨hTtree, hTcard⟩
  have h3 : 3 ≤ Nat.card (Fin (k + 1)) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  have : Nontrivial (Fin (k + 1)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  have hcompl : T.leafSetᶜ = {u : Fin (k + 1) | T.IsNonLeaf u} :=
    Set.ext fun _ ↦ (isNonLeaf_iff_not_isLeaf hTtree.connected).symm
  have hnl_card : {u : Fin (k + 1) | T.IsNonLeaf u}.ncard = (k + 1) - ℓ := by
    rw [← hcompl, Set.ncard_compl, Nat.card_eq_fintype_card, Fintype.card_fin,
      ← card_leafFinset_eq_ncard_leafSet, hTcard]
  have h2 : 2 ≤ {u : Fin (k + 1) | T.IsNonLeaf u}.ncard := by omega
  obtain ⟨b₁, b₂, hb₁, hb₂, hne, hsk₁, hsk₂⟩ := exists_skeleton_two_leaves hTtree h2
  have hbound := regroup_hom_le_max hb₁ hb₂ hne hsk₁ hsk₂ H
  have hmem1 : regroupLeaves T b₁ b₂ ∈ treesWithLeaves k (ℓ + 1) := by
    rw [mem_treesWithLeaves_iff]
    exact ⟨isTree_regroupLeaves hTtree hb₁,
      by rw [card_leafFinset_regroupLeaves hTtree hb₁ hb₂ hne hsk₁ hsk₂, hTcard]⟩
  have hmem2 : regroupLeaves T b₂ b₁ ∈ treesWithLeaves k (ℓ + 1) := by
    rw [mem_treesWithLeaves_iff]
    exact ⟨isTree_regroupLeaves hTtree hb₂,
      by rw [card_leafFinset_regroupLeaves hTtree hb₂ hb₁ hne.symm hsk₂ hsk₁, hTcard]⟩
  exact hbound.trans (max_le (le_maxHomOfLeaves hmem1 H) (le_maxHomOfLeaves hmem2 H))

theorem maxHomOfLeaves_mono {k ℓ₁ ℓ₂ : ℕ} (hk : 2 ≤ k) (h₁₂ : ℓ₁ ≤ ℓ₂) (h₂ : ℓ₂ ≤ k)
    {W : Type*} [Finite W] (H : SimpleGraph W) :
    maxHomOfLeaves k ℓ₁ H ≤ maxHomOfLeaves k ℓ₂ H := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h₁₂
  clear h₁₂
  induction m with
  | zero => simp
  | succ m ih =>
    have hlt : ℓ₁ + m < k := by omega
    exact (ih (by omega)).trans (maxHomOfLeaves_le_succ hk hlt H)

private lemma card_leafFinset_starGraph {k : ℕ} (hk : 2 ≤ k) (r : Fin (k + 1)) :
    (starGraph r).leafFinset.card = k := by
  have hset : (starGraph r).leafSet = ({r} : Set (Fin (k + 1)))ᶜ := by
    ext x
    rw [mem_leafSet_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
    by_cases hxr : x = r
    · subst hxr
      refine iff_of_false ?_ (by simp)
      have hnt : 2 ≤ Fintype.card {y : Fin (k + 1) // y ≠ x} := by
        rw [Fintype.card_subtype_compl, Fintype.card_unique (α := {y // y = x}),
          Fintype.card_fin]
        omega
      obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp hnt
      have hnl : (starGraph x).IsNonLeaf x :=
        ⟨a.1, starGraph_center_adj a.2.symm, b.1, starGraph_center_adj b.2.symm,
          fun h ↦ hab (Subtype.ext h)⟩
      exact hnl.not_isLeaf
    · refine iff_of_true ⟨r, starGraph_center_adj' (Ne.symm hxr), fun y hy ↦ ?_⟩ hxr
      dsimp only at hy
      rw [starGraph_adj] at hy
      rcases hy with ⟨_, h1 | h2⟩
      · exact absurd h1 hxr
      · exact h2
  rw [card_leafFinset_eq_ncard_leafSet, hset, Set.ncard_compl,
    Set.ncard_singleton, Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

theorem starGraph_mem_treesWithLeaves {k : ℕ} (hk : 2 ≤ k) (r : Fin (k + 1)) :
    starGraph r ∈ treesWithLeaves k k := by
  rw [mem_treesWithLeaves_iff]
  exact ⟨isTree_starGraph r, card_leafFinset_starGraph hk r⟩

theorem eq_starGraph_of_mem_treesWithLeaves_self {k : ℕ} (hk : 2 ≤ k)
    {T : SimpleGraph (Fin (k + 1))} (hT : T ∈ treesWithLeaves k k) :
    ∃ r : Fin (k + 1), T = starGraph r := by
  rw [mem_treesWithLeaves_iff] at hT
  have h3 : 3 ≤ Nat.card (Fin (k + 1)) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  have : Nontrivial (Fin (k + 1)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  have hcompl : T.leafSetᶜ = {u : Fin (k + 1) | T.IsNonLeaf u} :=
    Set.ext fun _ ↦ (isNonLeaf_iff_not_isLeaf hT.1.connected).symm
  have h1 : {u : Fin (k + 1) | T.IsNonLeaf u}.ncard = 1 := by
    rw [← hcompl, Set.ncard_compl, Nat.card_eq_fintype_card, Fintype.card_fin,
      ← card_leafFinset_eq_ncard_leafSet, hT.2]
    omega
  obtain ⟨c, _, heq, _⟩ := hT.1.eq_starGraph_of_ncard_isNonLeaf_eq_one h1
  exact ⟨c, heq⟩

theorem maxHomOfLeaves_self {k : ℕ} (hk : 2 ≤ k) {W : Type*} (H : SimpleGraph W) :
    maxHomOfLeaves k k H = Nat.card (starGraph (0 : Fin (k + 1)) →g H) := by
  refine le_antisymm ?_ (le_maxHomOfLeaves (starGraph_mem_treesWithLeaves hk 0) H)
  refine Finset.sup_le fun T hT ↦ ?_
  obtain ⟨r, rfl⟩ := eq_starGraph_of_mem_treesWithLeaves_self hk hT
  obtain ⟨iso⟩ := starGraph_iso_zero k (Fintype.card_fin (k + 1)) r
  rw [natCard_hom_congr_left iso H]

/-- Sidorenko's inequality for trees (`eq:targetineq`): for any tree `T` on `k + 1` vertices and any
finite graph `H`, `#hom(T, H) ≤ #hom(S_k, H)`. -/
theorem sidorenko_tree {V W : Type*} [Finite V] [Finite W] {T : SimpleGraph V} (hT : T.IsTree)
    {k : ℕ} (hk : Nat.card V = k + 1) (H : SimpleGraph W) :
    Nat.card (T →g H) ≤ Nat.card (starGraph (0 : Fin (k + 1)) →g H) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hcardV : Fintype.card V = k + 1 := by rwa [← Nat.card_eq_fintype_card]
  rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
  · have hk' : k = 0 := by omega
    subst hk'
    have hsubV : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    let e : V ≃ Fin 1 := Fintype.equivFinOfCardEq hcardV
    have hiso : T ≃g starGraph (0 : Fin 1) :=
      ⟨e, fun {x y} ↦ by
        rw [Subsingleton.elim x y]
        simp⟩
    rw [natCard_hom_congr_left hiso H]
  · have hiso : T ≃g starGraph (0 : Fin 2) := by
      let e : V ≃ Fin 2 := Fintype.equivFinOfCardEq hcardV
      have hadj01 : T.Adj (e.symm 0) (e.symm 1) := by
        obtain ⟨u, hu⟩ : ∃ u, e.symm 0 = u := ⟨_, rfl⟩
        obtain ⟨v, hv⟩ : ∃ v, e.symm 1 = v := ⟨_, rfl⟩
        obtain ⟨p⟩ := hT.connected.preconnected u v
        cases p with
        | nil => exact absurd (e.symm.injective (hu.trans hv.symm)) (by decide)
        | @cons _ w _ h0w _ =>
          have hwe : w = e.symm 1 := by
            have h0ne : w ≠ e.symm 0 := (hu ▸ T.ne_of_adj h0w).symm
            have hfi : e w ≠ 0 := fun h ↦ h0ne (e.injective (by simp [h]))
            obtain ⟨i, hi⟩ : ∃ i : Fin 2, e w = i := ⟨e w, rfl⟩
            have h1 : i = 1 := by fin_cases i <;> simp_all
            exact e.eq_symm_apply.mpr (hi.trans h1)
          exact hu ▸ hwe ▸ h0w
      refine ⟨e, fun {x y} ↦ ?_⟩
      obtain ⟨a, ha⟩ : ∃ a : Fin 2, e x = a := ⟨e x, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b : Fin 2, e y = b := ⟨e y, rfl⟩
      fin_cases a <;> fin_cases b
      · have hxy : x = y := e.injective (ha.trans hb.symm)
        subst hxy
        simp [ha]
      · have hx0 : x = e.symm 0 := e.injective (by simp [ha])
        have hy1 : y = e.symm 1 := e.injective (by simp [hb])
        subst hx0 hy1
        simp [hadj01, starGraph_adj]
      · have hx1 : x = e.symm 1 := e.injective (by simp [ha])
        have hy0 : y = e.symm 0 := e.injective (by simp [hb])
        subst hx1 hy0
        simp [hadj01.symm, starGraph_adj]
      · have hxy : x = y := e.injective (ha.trans hb.symm)
        subst hxy
        simp [ha]
    rw [natCard_hom_congr_left hiso H]
  · have hk_ge : 2 ≤ k := by omega
    let e : V ≃ Fin (k + 1) := Fintype.equivFinOfCardEq hcardV
    let T₀ : SimpleGraph (Fin (k + 1)) := T.comap e.symm
    have hiso : T ≃g T₀ := ⟨e, fun {x y} ↦ by simp [T₀]⟩
    have hT₀ : T₀.IsTree := iso_isTree hiso hT
    have h3 : 3 ≤ Nat.card (Fin (k + 1)) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fin]
      omega
    obtain ⟨vnl, hvnl⟩ := hT₀.connected.exists_isNonLeaf h3
    have hlt : T₀.leafFinset.card < Fintype.card (Fin (k + 1)) := by
      refine Finset.card_lt_card ⟨Finset.subset_univ _, fun hsub ↦ ?_⟩
      have hmem : vnl ∈ T₀.leafFinset := hsub (Finset.mem_univ vnl)
      exact hvnl.not_isLeaf (mem_leafFinset.mp hmem)
    have hle : T₀.leafFinset.card ≤ k := by
      rw [Fintype.card_fin] at hlt
      omega
    have hmem : T₀ ∈ treesWithLeaves k T₀.leafFinset.card :=
      mem_treesWithLeaves_iff.mpr ⟨hT₀, rfl⟩
    rw [natCard_hom_congr_left hiso H, ← maxHomOfLeaves_self hk_ge H]
    exact (le_maxHomOfLeaves hmem H).trans (maxHomOfLeaves_mono hk_ge hle le_rfl H)

/-- Sidorenko's inequality (`thm:sidoalt`, `sidosimplev2.tex:123-128`): for any connected finite
graph `G` on `k + 1` vertices and any finite graph `H`, `#hom(G, H) ≤ #hom(S_k, H)`. -/
theorem sidorenko_connected {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V}
    (hG : G.Connected) {k : ℕ} (hk : Nat.card V = k + 1) (H : SimpleGraph W) :
    Nat.card (G →g H) ≤ Nat.card (starGraph (0 : Fin (k + 1)) →g H) := by
  obtain ⟨T, hTG, hTtree⟩ := hG.exists_isTree_le
  exact (natCard_hom_mono_left hTG H).trans (sidorenko_tree hTtree hk H)

/-- Preorder form of Theorem 1 (`thm:sidoalt`): `G ≼ starGraph r` for any connected finite graph
`G` and any star on a matching number of vertices. -/
theorem sidorenko_homLe {V V' : Type*} [Finite V] [Finite V'] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : Nat.card V = Nat.card V') (r : V') :
    G ≼ starGraph r := by
  rw [homLe_def]
  intro W _ H
  have hpos : 0 < Nat.card V := by
    have : Nonempty V := hG.nonempty
    exact Nat.card_pos
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have : Fintype V' := Fintype.ofFinite V'
  have hcard' : Fintype.card V' = k + 1 := by
    rw [← Nat.card_eq_fintype_card, ← hcard, hk]
  obtain ⟨iso⟩ := starGraph_iso_zero k hcard' r
  rw [natCard_hom_congr_left iso H]
  exact sidorenko_connected hG hk H

/-- Double-star reduction for `Corollary 2`: for `k ≥ 3`, every non-star `k`-edge tree `T` has
`#hom(T, H) ≤ #hom(doubleStar d₁ d₂, H)` for some `d₁, d₂ ≥ 1` with `d₁ + d₂ = k - 1`. -/
theorem exists_doubleStar_hom_le {V W : Type*} [Finite V] [Finite W]
    {T : SimpleGraph V} (hT : T.IsTree) {k : ℕ} (hk : 3 ≤ k) (hcard : Nat.card V = k + 1)
    (hnotstar : ¬ Nonempty (T ≃g starGraph (0 : Fin (k + 1)))) (H : SimpleGraph W) :
    ∃ d₁ d₂ : ℕ, 1 ≤ d₁ ∧ 1 ≤ d₂ ∧ d₁ + d₂ = k - 1 ∧
      Nat.card (T →g H) ≤ Nat.card (doubleStar d₁ d₂ →g H) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hcardV : Fintype.card V = k + 1 := by rwa [← Nat.card_eq_fintype_card]
  let e : V ≃ Fin (k + 1) := Fintype.equivFinOfCardEq hcardV
  let T₀ : SimpleGraph (Fin (k + 1)) := T.comap e.symm
  have hiso : T ≃g T₀ := ⟨e, fun {x y} ↦ by simp [T₀]⟩
  have hT₀ : T₀.IsTree := iso_isTree hiso hT
  have h3 : 3 ≤ Nat.card (Fin (k + 1)) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  have : Nontrivial (Fin (k + 1)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  obtain ⟨vnl, hvnl⟩ := hT₀.connected.exists_isNonLeaf h3
  have hlt : T₀.leafFinset.card < k + 1 := by
    have hlt' : T₀.leafFinset.card < Fintype.card (Fin (k + 1)) := by
      refine Finset.card_lt_card ⟨Finset.subset_univ _, fun hsub ↦ ?_⟩
      exact hvnl.not_isLeaf (mem_leafFinset.mp (hsub (Finset.mem_univ vnl)))
    rw [Fintype.card_fin] at hlt'
    exact hlt'
  have hne_k : T₀.leafFinset.card ≠ k := by
    intro hck
    have hcompl : T₀.leafSetᶜ = {u : Fin (k + 1) | T₀.IsNonLeaf u} :=
      Set.ext fun _ ↦ (isNonLeaf_iff_not_isLeaf hT₀.connected).symm
    have h1 : {u : Fin (k + 1) | T₀.IsNonLeaf u}.ncard = 1 := by
      rw [← hcompl, Set.ncard_compl, Nat.card_eq_fintype_card, Fintype.card_fin,
        ← card_leafFinset_eq_ncard_leafSet, hck]
      omega
    obtain ⟨c, _, heq, _⟩ := hT₀.eq_starGraph_of_ncard_isNonLeaf_eq_one h1
    obtain ⟨iso0⟩ := starGraph_iso_zero k (Fintype.card_fin (k + 1)) c
    exact hnotstar ⟨hiso.trans (heq ▸ iso0)⟩
  have hle : T₀.leafFinset.card ≤ k - 1 := by omega
  have hmem₀ : T₀ ∈ treesWithLeaves k T₀.leafFinset.card :=
    mem_treesWithLeaves_iff.mpr ⟨hT₀, rfl⟩
  have hmax : Nat.card (T →g H) ≤ maxHomOfLeaves k (k - 1) H := by
    rw [natCard_hom_congr_left hiso H]
    exact (le_maxHomOfLeaves hmem₀ H).trans
      (maxHomOfLeaves_mono (by omega) hle (by omega) H)
  have hne_trees : (treesWithLeaves k (k - 1)).Nonempty := by
    have hcardD : Fintype.card (Option (Fin (k - 2)) ⊕ Option (Fin 1)) = k + 1 := by
      simp [Fintype.card_sum]
      omega
    let eD := Fintype.equivFinOfCardEq hcardD
    let D₀ : SimpleGraph (Fin (k + 1)) := (doubleStar (k - 2) 1).comap eD.symm
    have hisoD : doubleStar (k - 2) 1 ≃g D₀ := ⟨eD, fun {x y} ↦ by simp [D₀]⟩
    have hD₀ : D₀.IsTree := iso_isTree hisoD (isTree_doubleStar (k - 2) 1)
    have hDleaves : D₀.leafFinset.card = k - 1 := by
      rw [card_leafFinset_eq_ncard_leafSet, ← hisoD.image_leafSet,
        Set.ncard_image_of_injective _ hisoD.injective,
        ncard_leafSet_doubleStar (by omega) le_rfl]
      omega
    exact ⟨D₀, mem_treesWithLeaves_iff.mpr ⟨hD₀, hDleaves⟩⟩
  obtain ⟨T', hT'mem, hT'sup⟩ := Finset.exists_mem_eq_sup _ hne_trees
    (fun G ↦ Nat.card (G →g H))
  have hT'_le : Nat.card (T →g H) ≤ Nat.card (T' →g H) := by
    refine hmax.trans ?_
    change (treesWithLeaves k (k - 1)).sup (fun G ↦ Nat.card (G →g H)) ≤ Nat.card (T' →g H)
    rw [hT'sup]
  rw [mem_treesWithLeaves_iff] at hT'mem
  have hcompl' : T'.leafSetᶜ = {u : Fin (k + 1) | T'.IsNonLeaf u} :=
    Set.ext fun _ ↦ (isNonLeaf_iff_not_isLeaf hT'mem.1.connected).symm
  have h2 : {u : Fin (k + 1) | T'.IsNonLeaf u}.ncard = 2 := by
    rw [← hcompl', Set.ncard_compl, Nat.card_eq_fintype_card, Fintype.card_fin,
      ← card_leafFinset_eq_ncard_leafSet, hT'mem.2]
    omega
  obtain ⟨u₁, u₂, hne12, hu₁, hu₂, hsum, ⟨hiso'⟩⟩ :=
    hT'mem.1.exists_iso_doubleStar_of_ncard_isNonLeaf_eq_two h2
  have hset2 : {u : Fin (k + 1) | T'.IsNonLeaf u} = {u₁, u₂} := by
    have hsub : ({u₁, u₂} : Set (Fin (k + 1))) ⊆ {u | T'.IsNonLeaf u} := by
      intro x hx
      rcases hx with rfl | rfl <;> assumption
    exact (Set.eq_of_subset_of_ncard_le hsub (by rw [h2, Set.ncard_pair hne12])
      (Set.toFinite _)).symm
  have hpos_ln : ∀ {a b : Fin (k + 1)}, a ≠ b → T'.IsNonLeaf a →
      (∀ w, T'.IsNonLeaf w → w = a ∨ w = b) → 1 ≤ (T'.leafNeighbors a).ncard := by
    intro a b hab ha hall
    refine Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr ?_)
    obtain ⟨x, hx, y, hy, hxy⟩ := ha
    by_cases hxl : T'.IsLeaf x
    · exact ⟨x, hx, hxl⟩
    · by_cases hyl : T'.IsLeaf y
      · exact ⟨y, hy, hyl⟩
      · exfalso
        have hxnl : T'.IsNonLeaf x := (isNonLeaf_iff_not_isLeaf hT'mem.1.connected).mpr hxl
        have hynl : T'.IsNonLeaf y := (isNonLeaf_iff_not_isLeaf hT'mem.1.connected).mpr hyl
        have hxb : x = b := (hall x hxnl).resolve_left (T'.ne_of_adj hx).symm
        have hyb : y = b := (hall y hynl).resolve_left (T'.ne_of_adj hy).symm
        exact hxy (hxb.trans hyb.symm)
  have hall : ∀ w : Fin (k + 1), T'.IsNonLeaf w → w = u₁ ∨ w = u₂ := fun w hw ↦ by
    have : w ∈ ({u₁, u₂} : Set (Fin (k + 1))) := hset2 ▸ hw
    simpa using this
  have hd₁ : 1 ≤ (T'.leafNeighbors u₁).ncard := hpos_ln hne12 hu₁ hall
  have hd₂ : 1 ≤ (T'.leafNeighbors u₂).ncard :=
    hpos_ln hne12.symm hu₂ (fun w hw ↦ (hall w hw).symm)
  refine ⟨(T'.leafNeighbors u₁).ncard, (T'.leafNeighbors u₂).ncard, hd₁, hd₂, ?_, ?_⟩
  · rw [hsum, ← card_leafFinset_eq_ncard_leafSet, hT'mem.2]
  · rw [← natCard_hom_congr_left hiso' H]
    exact hT'_le

end SidorenkoMain

/-! ### 3. Hoffman's Matrix Inequality -/

section HoffmanMatrix

private def shiftAddFin (M : ℕ) (hM : 0 < M) (a : Fin M) : Fin M ≃ Fin M where
  toFun b := ⟨(a.val + b.val) % M, Nat.mod_lt _ hM⟩
  invFun x := ⟨(M + x.val - a.val) % M, Nat.mod_lt _ hM⟩
  left_inv b := by
    apply Fin.ext
    dsimp
    have ha : a.val < M := a.isLt
    have hb : b.val < M := b.isLt
    rcases lt_or_ge (a.val + b.val) M with h | h
    · rw [Nat.mod_eq_of_lt h, show M + (a.val + b.val) - a.val = M + b.val by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt hb]
    · have hlt : a.val + b.val - M < M := by omega
      have hmod : (a.val + b.val) % M = a.val + b.val - M := by
        rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt hlt]
      rw [hmod, show M + (a.val + b.val - M) - a.val = b.val by omega, Nat.mod_eq_of_lt hb]
  right_inv x := by
    apply Fin.ext
    dsimp
    have ha : a.val < M := a.isLt
    have hx : x.val < M := x.isLt
    rcases le_or_gt a.val x.val with h | h
    · have hlt : x.val - a.val < M := by omega
      have hmod : (M + x.val - a.val) % M = x.val - a.val := by
        rw [show M + x.val - a.val = M + (x.val - a.val) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
      rw [hmod, show a.val + (x.val - a.val) = x.val by omega, Nat.mod_eq_of_lt hx]
    · have hlt : M + x.val - a.val < M := by omega
      rw [Nat.mod_eq_of_lt hlt, show a.val + (M + x.val - a.val) = M + x.val by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt hx]

private lemma blowupGraph_symm {n M : ℕ} (B : Matrix (Fin n) (Fin n) ℕ)
    (hsym : B.IsSymm) {u v : Fin n × Fin 2 × Fin M} :
    u.2.1 ≠ v.2.1 ∧ (u.2.2.val + v.2.2.val) % M < B u.1 v.1 →
      v.2.1 ≠ u.2.1 ∧ (v.2.2.val + u.2.2.val) % M < B v.1 u.1 := by
  rintro ⟨hcd, hlt⟩
  refine ⟨hcd.symm, ?_⟩
  have hB : B v.1 u.1 = B u.1 v.1 := congrFun (congrFun hsym u.1) v.1
  rw [add_comm, hB]
  exact hlt

private def symmBlowupGraph {n : ℕ} (M : ℕ) (B : Matrix (Fin n) (Fin n) ℕ) (hsym : B.IsSymm) :
    SimpleGraph (Fin n × Fin 2 × Fin M) where
  Adj u v := u.2.1 ≠ v.2.1 ∧ (u.2.2.val + v.2.2.val) % M < B u.1 v.1
  symm.symm _ _ h := blowupGraph_symm B hsym h
  loopless.irrefl _ h := h.1 rfl

private instance instDecidableRelSymmBlowupGraph {n : ℕ} (M : ℕ)
    (B : Matrix (Fin n) (Fin n) ℕ) (hsym : B.IsSymm) :
    DecidableRel (symmBlowupGraph M B hsym).Adj := fun u v ↦
  inferInstanceAs (Decidable (u.2.1 ≠ v.2.1 ∧ (u.2.2.val + v.2.2.val) % M < B u.1 v.1))

private lemma card_blowup_fiber {n M : ℕ} (hM : 0 < M) (B : Matrix (Fin n) (Fin n) ℕ)
    (hsym : B.IsSymm) (hbound : ∀ i j, B i j ≤ M)
    (u : Fin n × Fin 2 × Fin M) (i' : Fin n) :
    (Finset.univ.filter fun p : Fin 2 × Fin M ↦
      (symmBlowupGraph M B hsym).Adj u (i', p)).card = B u.1 i' := by
  let d₀ : Fin 2 := if u.2.1 = 0 then 1 else 0
  obtain ⟨c, hc⟩ : ∃ c : Fin 2, u.2.1 = c := ⟨u.2.1, rfl⟩
  have hd₀_ne : u.2.1 ≠ d₀ := by
    dsimp [d₀]
    rw [hc]
    fin_cases c <;> decide
  have hd_uniq : ∀ d : Fin 2, u.2.1 ≠ d ↔ d = d₀ := fun d ↦ by
    dsimp [d₀]
    rw [hc]
    fin_cases c <;> fin_cases d <;> decide
  let s₁ : Finset (Fin 2 × Fin M) :=
    Finset.univ.filter fun p : Fin 2 × Fin M ↦ (symmBlowupGraph M B hsym).Adj u (i', p)
  let s₂ : Finset (Fin (B u.1 i')) := Finset.univ
  have heq : s₁.card = s₂.card := by
    refine Finset.card_bij
      (fun p hp ↦ ⟨(u.2.2.val + p.2.val) % M,
        (Finset.mem_filter.mp hp).2.2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro ⟨d₁, b₁⟩ h1 ⟨d₂, b₂⟩ h2 heqval
      have hd1 : d₁ = d₀ := (hd_uniq d₁).mp (Finset.mem_filter.mp h1).2.1
      have hd2 : d₂ = d₀ := (hd_uniq d₂).mp (Finset.mem_filter.mp h2).2.1
      have hfin : shiftAddFin M hM u.2.2 b₁ = shiftAddFin M hM u.2.2 b₂ := by
        apply Fin.ext
        exact Fin.mk.inj heqval
      have hb : b₁ = b₂ := (shiftAddFin M hM u.2.2).injective hfin
      exact Prod.ext (hd1.trans hd2.symm) hb
    · intro x _
      let b := (shiftAddFin M hM u.2.2).symm ⟨x.val, lt_of_lt_of_le x.isLt (hbound u.1 i')⟩
      refine ⟨(d₀, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd₀_ne, ?_⟩, ?_⟩
      · have hmod : (u.2.2.val + b.val) % M = x.val := by
          have := congrArg Fin.val ((shiftAddFin M hM u.2.2).apply_symm_apply
            ⟨x.val, lt_of_lt_of_le x.isLt (hbound u.1 i')⟩)
          exact this
        rw [hmod]
        exact x.isLt
      · apply Fin.ext
        have := congrArg Fin.val ((shiftAddFin M hM u.2.2).apply_symm_apply
          ⟨x.val, lt_of_lt_of_le x.isLt (hbound u.1 i')⟩)
        exact this
  simpa [s₁, s₂] using heq

private lemma walk_count_blowup {n M : ℕ} (hM : 0 < M) (B : Matrix (Fin n) (Fin n) ℕ)
    (hsym : B.IsSymm) (hbound : ∀ i j, B i j ≤ M)
    (k : ℕ) (u : Fin n × Fin 2 × Fin M) :
    ∑ v : Fin n × Fin 2 × Fin M,
        ((symmBlowupGraph M B hsym).adjMatrix ℕ ^ k) u v =
      ∑ j : Fin n, (B ^ k) u.1 j := by
  induction k generalizing u with
  | zero =>
    classical
    simp only [pow_zero, Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  | succ k ih =>
    have hstep : ∀ (x : Fin n × Fin 2 × Fin M),
        ∑ v : Fin n × Fin 2 × Fin M,
          ((symmBlowupGraph M B hsym).adjMatrix ℕ ^ (k + 1)) x v =
        ∑ w : Fin n × Fin 2 × Fin M,
          (symmBlowupGraph M B hsym).adjMatrix ℕ x w *
            ∑ v : Fin n × Fin 2 × Fin M,
              ((symmBlowupGraph M B hsym).adjMatrix ℕ ^ k) w v := by
      intro x
      rw [pow_succ']
      simp only [Matrix.mul_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
    have hsplit : ∑ w : Fin n × Fin 2 × Fin M,
        (symmBlowupGraph M B hsym).adjMatrix ℕ u w *
          ∑ v : Fin n × Fin 2 × Fin M,
            ((symmBlowupGraph M B hsym).adjMatrix ℕ ^ k) w v =
        ∑ i' : Fin n, ∑ p : Fin 2 × Fin M,
          (symmBlowupGraph M B hsym).adjMatrix ℕ u (i', p) *
            ∑ j : Fin n, (B ^ k) i' j := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
      rw [ih (i', p)]
    rw [hstep u, hsplit]
    have hinner : ∀ i' : Fin n,
        ∑ p : Fin 2 × Fin M,
          (symmBlowupGraph M B hsym).adjMatrix ℕ u (i', p) *
            ∑ j : Fin n, (B ^ k) i' j =
        B u.1 i' * ∑ j : Fin n, (B ^ k) i' j := fun i' ↦ by
      rw [← Finset.sum_mul]
      congr 1
      have hadj_sum : ∑ p : Fin 2 × Fin M,
          (symmBlowupGraph M B hsym).adjMatrix ℕ u (i', p) =
          (Finset.univ.filter fun p : Fin 2 × Fin M ↦
            (symmBlowupGraph M B hsym).Adj u (i', p)).card := by
        simp [adjMatrix_apply, Finset.sum_boole]
      rw [hadj_sum, card_blowup_fiber hM B hsym hbound u i']
    simp_rw [hinner]
    simp only [pow_succ', Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]

private lemma hoffman_nat {n : ℕ} (B : Matrix (Fin n) (Fin n) ℕ) (hsym : B.IsSymm) (k : ℕ) :
    ∑ i : Fin n, ∑ j : Fin n, (B ^ k) i j ≤
      ∑ i : Fin n, (∑ j : Fin n, B i j) ^ k := by
  classical
  set M : ℕ := 1 + ∑ i : Fin n, ∑ j : Fin n, B i j
  have hM : 0 < M := by omega
  have hbound : ∀ i j, B i j ≤ M := fun i j ↦ by
    have hij : B i j ≤ ∑ i' : Fin n, ∑ j' : Fin n, B i' j' :=
      Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i) |>.trans'
        (Finset.single_le_sum (fun j' _ ↦ Nat.zero_le _) (Finset.mem_univ j))
    omega
  let H := symmBlowupGraph M B hsym
  have hsid := sidorenko_connected (isTree_pathGraph.mpr (Nat.succ_ne_zero k)).connected
    (by rw [Nat.card_eq_fintype_card, Fintype.card_fin] :
      Nat.card (Fin (k + 1)) = k + 1) H
  rw [natCard_hom_pathGraph H k, natCard_hom_starGraph H 0, Fintype.card_fin,
    Nat.add_sub_cancel] at hsid
  have hlhs : ∑ u : Fin n × Fin 2 × Fin M, ∑ v : Fin n × Fin 2 × Fin M,
      (H.adjMatrix ℕ ^ k) u v =
      (2 * M) * ∑ i : Fin n, ∑ j : Fin n, (B ^ k) i j := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ i : Fin n,
        ∑ p : Fin 2 × Fin M, ∑ v : Fin n × Fin 2 × Fin M, (H.adjMatrix ℕ ^ k) (i, p) v =
        (2 * M) * ∑ j : Fin n, (B ^ k) i j := fun i ↦ by
      have hterm : ∀ p : Fin 2 × Fin M,
          ∑ v : Fin n × Fin 2 × Fin M, (H.adjMatrix ℕ ^ k) (i, p) v =
          ∑ j : Fin n, (B ^ k) i j := fun p ↦ walk_count_blowup hM B hsym hbound k (i, p)
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        smul_eq_mul]
    simp_rw [hinner, ← Finset.mul_sum]
  have hrhs : ∑ u : Fin n × Fin 2 × Fin M, H.degree u ^ k =
      (2 * M) * ∑ i : Fin n, (∑ j : Fin n, B i j) ^ k := by
    rw [Fintype.sum_prod_type]
    have hdeg : ∀ (i : Fin n) (p : Fin 2 × Fin M), H.degree (i, p) = ∑ j : Fin n, B i j := by
      intro i p
      have h1 : H.degree (i, p) =
          ∑ v : Fin n × Fin 2 × Fin M, (H.adjMatrix ℕ ^ 1) (i, p) v := by
        rw [pow_one, ← card_neighborFinset_eq_degree]
        have hcard_eq : (H.neighborFinset (i, p)).card =
            (Finset.univ.filter fun v ↦ H.Adj (i, p) v).card := by
          congr 1
          ext v
          simp
        rw [hcard_eq]
        simp [adjMatrix_apply, Finset.sum_boole]
      rw [h1, walk_count_blowup hM B hsym hbound 1 (i, p)]
      simp [pow_one]
    have hinner : ∀ i : Fin n,
        ∑ p : Fin 2 × Fin M, H.degree (i, p) ^ k = (2 * M) * (∑ j : Fin n, B i j) ^ k := by
      intro i
      simp_rw [hdeg i, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        smul_eq_mul]
    simp_rw [hinner, ← Finset.mul_sum]
  rw [hlhs, hrhs] at hsid
  exact Nat.le_of_mul_le_mul_left hsid (by positivity)

private lemma hoffman_rat {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℚ)
    (hsym : Q.IsSymm) (hnn : ∀ i j, 0 ≤ Q i j) (k : ℕ) :
    ∑ i : Fin n, ∑ j : Fin n, (Q ^ k) i j ≤
      ∑ i : Fin n, (∑ j : Fin n, Q i j) ^ k := by
  let D : ℕ := ∏ i : Fin n, ∏ j : Fin n, (Q i j).den
  have hDpos : 0 < D := Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j _ ↦ (Q i j).pos
  have hdiv : ∀ i j : Fin n, (Q i j).den ∣ D := fun i j ↦
    dvd_trans (Finset.dvd_prod_of_mem (fun j' ↦ (Q i j').den) (Finset.mem_univ j))
      (Finset.dvd_prod_of_mem (fun i' ↦ ∏ j', (Q i' j').den) (Finset.mem_univ i))
  let B : Matrix (Fin n) (Fin n) ℕ := Matrix.of fun i j ↦ ((D : ℚ) * Q i j).num.toNat
  have hBQ : ∀ i j : Fin n, (B i j : ℚ) = (D : ℚ) * Q i j := by
    intro i j
    obtain ⟨c, hc⟩ := hdiv i j
    have hq_mul : ((Q i j).den : ℚ) * Q i j = ((Q i j).num : ℚ) := by
      have hdn : ((Q i j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Q i j).den_nz
      conv_lhs =>
        rhs
        rw [← Rat.num_div_den (Q i j)]
      exact mul_div_cancel₀ _ hdn
    have hq : (D : ℚ) * Q i j = (((c : ℤ) * (Q i j).num : ℤ) : ℚ) := by
      calc
        (D : ℚ) * Q i j = (c : ℚ) * (((Q i j).den : ℚ) * Q i j) := by
          rw [hc]
          push_cast
          ring
        _ = (((c : ℤ) * (Q i j).num : ℤ) : ℚ) := by
          rw [hq_mul]
          push_cast
          rfl
    have hnn_int : 0 ≤ (c : ℤ) * (Q i j).num := by
      have hnnq : (0 : ℚ) ≤ (((c : ℤ) * (Q i j).num : ℤ) : ℚ) :=
        hq ▸ mul_nonneg (Nat.cast_nonneg D) (hnn i j)
      exact_mod_cast hnnq
    dsimp [B]
    rw [hq, Rat.num_intCast]
    exact_mod_cast Int.toNat_of_nonneg hnn_int
  have hBsym : B.IsSymm := by
    ext i j
    have hq : Q j i = Q i j := congrFun (congrFun hsym i) j
    dsimp [B]
    rw [hq]
  have hBpow : ∀ m (i j : Fin n), ((B ^ m) i j : ℚ) = (D : ℚ) ^ m * ((Q ^ m) i j) := by
    intro m
    induction m with
    | zero =>
      intro i j
      simp [Matrix.one_apply]
    | succ m ih =>
      intro i j
      have hBmul : ((B ^ (m + 1)) i j : ℚ) =
          ∑ x : Fin n, (B i x : ℚ) * ((B ^ m) x j : ℚ) := by
        rw [pow_succ', Matrix.mul_apply]
        push_cast
        rfl
      have hQmul : (Q ^ (m + 1)) i j = ∑ x : Fin n, Q i x * (Q ^ m) x j := by
        rw [pow_succ', Matrix.mul_apply]
      rw [hBmul, hQmul, pow_succ']
      simp_rw [hBQ, ih]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
  have hnat := hoffman_nat B hBsym k
  have hrat : ((∑ i : Fin n, ∑ j : Fin n, (B ^ k) i j : ℕ) : ℚ) ≤
      ((∑ i : Fin n, (∑ j : Fin n, B i j) ^ k : ℕ) : ℚ) := Nat.cast_le.mpr hnat
  push_cast at hrat
  simp_rw [hBpow k, hBQ] at hrat
  have hl : ∑ i : Fin n, ∑ j : Fin n, (D : ℚ) ^ k * (Q ^ k) i j =
      (D : ℚ) ^ k * ∑ i : Fin n, ∑ j : Fin n, (Q ^ k) i j := by
    simp_rw [← Finset.mul_sum]
  have hr : ∑ i : Fin n, (∑ j : Fin n, (D : ℚ) * Q i j) ^ k =
      (D : ℚ) ^ k * ∑ i : Fin n, (∑ j : Fin n, Q i j) ^ k := by
    simp_rw [← Finset.mul_sum, mul_pow, ← Finset.mul_sum]
  rw [hl, hr] at hrat
  have hDkpos : (0 : ℚ) < (D : ℚ) ^ k := pow_pos (Nat.cast_pos.mpr hDpos) k
  exact le_of_mul_le_mul_left hrat hDkpos

private lemma matrix_pow_le_of_nonneg_le {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hAnn : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j) (k : ℕ) :
    ∀ i j, 0 ≤ (A ^ k) i j ∧ (A ^ k) i j ≤ (B ^ k) i j := by
  induction k with
  | zero =>
    intro i j
    by_cases hij : i = j <;> simp [hij]
  | succ k ih =>
    intro i j
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    refine ⟨Finset.sum_nonneg fun x _ ↦ mul_nonneg (hAnn i x) (ih x j).1,
      Finset.sum_le_sum fun x _ ↦ ?_⟩
    exact mul_le_mul (hAB i x) (ih x j).2 (ih x j).1 (le_trans (hAnn i x) (hAB i x))

private lemma matrix_map_ratCast_pow {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) :
    M.map (Rat.cast : ℚ → ℝ) ^ k = (M ^ k).map (Rat.cast : ℚ → ℝ) := by
  induction k with
  | zero =>
    ext i j
    by_cases hij : i = j <;> simp [hij]
  | succ k ih =>
    rw [pow_succ', pow_succ', ih]
    ext i j
    simp [Matrix.mul_apply]

private lemma tendsto_sum_atTop {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (g : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun m : ℕ ↦ ∑ i ∈ s, f i m) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha' : Tendsto (f a) atTop (𝓝 (g a)) := hf a (Finset.mem_insert_self a s)
    have hs' : Tendsto (fun m ↦ ∑ i ∈ s, f i m) atTop (𝓝 (∑ i ∈ s, g i)) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using ha'.add hs'

/-- Hoffman's matrix inequality (`sidosimplev2.tex:132-135`): for every symmetric entrywise
nonnegative real `n × n` matrix `A` and `k : ℕ`,
`∑ i, ∑ j, (A ^ k) i j ≤ ∑ i, (∑ j, A i j) ^ k`. -/
theorem hoffman_matrix_ineq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hsym : A.IsSymm) (hnn : ∀ i j, 0 ≤ A i j) (k : ℕ) :
    ∑ i : Fin n, ∑ j : Fin n, (A ^ k) i j ≤
      ∑ i : Fin n, (∑ j : Fin n, A i j) ^ k := by
  have happrox : ∀ m : ℕ, ∃ Q : Matrix (Fin n) (Fin n) ℚ,
      Q.IsSymm ∧ (∀ i j, 0 ≤ Q i j) ∧
      (∀ i j, A i j ≤ Q i j ∧ (Q i j : ℝ) < A i j + 1 / ((m : ℝ) + 1)) := by
    intro m
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := one_div_pos.mpr (by positivity)
    have hq : ∀ i j : Fin n, ∃ q : ℚ, A i j < q ∧ (q : ℝ) < A i j + 1 / ((m : ℝ) + 1) :=
      fun i j ↦ exists_rat_btwn (lt_add_of_pos_right (A i j) hpos)
    choose q hq1 hq2 using hq
    let Q : Matrix (Fin n) (Fin n) ℚ :=
      Matrix.of fun i j ↦ if i ≤ j then q i j else q j i
    refine ⟨Q, ?_, ?_, ?_⟩
    · ext i j
      simp only [Q, Matrix.transpose_apply, Matrix.of_apply]
      split_ifs with h1 h2 h3
      · rcases le_antisymm h1 h2 with rfl
        rfl
      · rfl
      · rfl
      · exact absurd (le_total i j) (by simp [h1, h3])
    · intro i j
      have hreal : (0 : ℝ) ≤ (Q i j : ℝ) := by
        dsimp [Q]
        split_ifs
        · exact le_trans (hnn i j) (le_of_lt (hq1 i j))
        · exact le_trans (hnn j i) (le_of_lt (hq1 j i))
      exact Rat.cast_nonneg.mp hreal
    · intro i j
      have hAji : A j i = A i j := congrFun (congrFun hsym i) j
      dsimp [Q]
      split_ifs
      · exact ⟨le_of_lt (hq1 i j), hq2 i j⟩
      · rw [← hAji]
        exact ⟨le_of_lt (hq1 j i), hq2 j i⟩
  choose Q hQsym hQnn hQbd using happrox
  have hle_seq : ∀ m : ℕ,
      ∑ i : Fin n, ∑ j : Fin n, (A ^ k) i j ≤
        ∑ i : Fin n, (∑ j : Fin n, (Q m i j : ℝ)) ^ k := by
    intro m
    have hpow : ∑ i : Fin n, ∑ j : Fin n, (A ^ k) i j ≤
        ∑ i : Fin n, ∑ j : Fin n, (((Q m).map (Rat.cast : ℚ → ℝ)) ^ k) i j :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        (matrix_pow_le_of_nonneg_le hnn (fun x y ↦ (hQbd m x y).1) k i j).2
    have hmap : ∀ (m' : ℕ),
        ∑ i : Fin n, ∑ j : Fin n, (((Q m').map (Rat.cast : ℚ → ℝ)) ^ k) i j =
          ∑ i : Fin n, ∑ j : Fin n, ((Q m' ^ k) i j : ℝ) := by
      intro m'
      rw [matrix_map_ratCast_pow]
      rfl
    have hq_ineq := hoffman_rat (Q m) (hQsym m) (hQnn m) k
    have hq_real : ∑ i : Fin n, ∑ j : Fin n, ((Q m ^ k) i j : ℝ) ≤
        ∑ i : Fin n, (∑ j : Fin n, (Q m i j : ℝ)) ^ k := by
      exact_mod_cast hq_ineq
    exact hpow.trans (by rw [hmap m]; exact hq_real)
  have htend_entry : ∀ i j : Fin n,
      Tendsto (fun m : ℕ ↦ (Q m i j : ℝ)) atTop (𝓝 (A i j)) := by
    intro i j
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      (fun m ↦ (hQbd m i j).1) (fun m ↦ le_of_lt (hQbd m i j).2)
  have htend_rhs : Tendsto (fun m : ℕ ↦ ∑ i : Fin n, (∑ j : Fin n, (Q m i j : ℝ)) ^ k)
      atTop (𝓝 (∑ i : Fin n, (∑ j : Fin n, A i j) ^ k)) :=
    tendsto_sum_atTop Finset.univ _ _ fun i _ ↦
      (tendsto_sum_atTop Finset.univ _ _ fun j _ ↦ htend_entry i j).pow k
  exact ge_of_tendsto' htend_rhs hle_seq

/-- Hoffman's matrix inequality for entrywise positive symmetric matrices
(`sidosimplev2.tex:132-135`). -/
theorem hoffman_matrix_ineq_pos {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hsym : A.IsSymm) (hpos : ∀ i j, 0 < A i j) (k : ℕ) :
    ∑ i : Fin n, ∑ j : Fin n, (A ^ k) i j ≤
      ∑ i : Fin n, (∑ j : Fin n, A i j) ^ k :=
  hoffman_matrix_ineq A hsym (fun i j ↦ le_of_lt (hpos i j)) k

end HoffmanMatrix

end Papers.arxiv_2408_01478
