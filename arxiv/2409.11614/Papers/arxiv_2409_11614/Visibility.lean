module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo A. Akitaya, Ahmad Biniaz, Erik D.
   Demaine, Linda Kleist, Frederick Stock, Csaba D. Tóth, "Minimum Plane Bichromatic Spanning
   Trees", arXiv:2409.11614, https://arxiv.org/abs/2409.11614. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11614.Defs

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Finset.Sort
import PaperLib.Geometry.Euclidean.AnnulusTrilateration

/-!
# External Edge Visibility for Plane Geometric Graphs

This module formalizes Lemma 2 (`\label{merge-point-cor}`, `main.tex:238-242`) of Akitaya, Biniaz,
Demaine, Kleist, Stock, and Tóth, *Minimum Plane Bichromatic Spanning Trees* (`arXiv:2409.11614`):

* `exists_seesEdge_and_noncrossing`: for every connected plane geometric graph $G$ on $n \ge 2$
  vertices and every point $q \notin \mathrm{conv}(V(G))$ with $V(G) \cup \{q\}$ in general
  position, there is an edge $(a, b)$ of $G$ seen by $q$ such that neither segment $(q, a)$ nor
  $(q, b)$ crosses any edge of $G$.
* `exists_seesEdge`: direct statement of Lemma 2.
* `exists_noncrossing_proper_attachment`: application to properly colored plane graphs
  (`main.tex:242`).
-/

public section

open SimpleGraph Set
open scoped Convex InnerProductSpace

namespace Papers.arxiv_2409_11614

/-! ### Private Separating-Halfplane, Triangle-Interior, and Projective Helpers -/

private lemma exists_separating_dir_nonempty {V : Type*} [Finite V] [Nonempty V]
    {pos : V → EuclideanSpace ℝ (Fin 2)} {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∉ convexHull ℝ (Set.range pos)) :
    ∃ e₁ : EuclideanSpace ℝ (Fin 2), e₁ ≠ 0 ∧ ∀ v : V, 0 < ⟪e₁, pos v - q⟫_ℝ := by
  have hcomp : IsCompact (convexHull ℝ (Set.range pos)) :=
    (Set.finite_range pos).isCompact_convexHull (𝕜 := ℝ)
  obtain ⟨f, u, hfq, hf_gt⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hcomp.isClosed hq
  let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![f u₀, f u₁]
  have hf_eq : ∀ x : EuclideanSpace ℝ (Fin 2), f x = ⟪e₁, x⟫_ℝ := by
    intro x
    have hx : x = x 0 • u₀ + x 1 • u₁ := by
      ext i
      fin_cases i <;> simp [u₀, u₁]
    conv_lhs => rw [hx]
    rw [map_add, map_smul, map_smul, PiLp.inner_apply, Fin.sum_univ_two]
    simp [e₁]
  have hpos : ∀ v : V, 0 < ⟪e₁, pos v - q⟫_ℝ := by
    intro v
    have hmem : pos v ∈ convexHull ℝ (Set.range pos) := subset_convexHull ℝ _ ⟨v, rfl⟩
    have hlt : f q < f (pos v) := hfq.trans (hf_gt _ hmem)
    rw [inner_sub_right, ← hf_eq, ← hf_eq]
    linarith
  have he₁_ne : e₁ ≠ 0 := by
    intro heq
    obtain ⟨v⟩ := ‹Nonempty V›
    have := hpos v
    simp [heq] at this
  exact ⟨e₁, he₁_ne, hpos⟩

private lemma mem_interior_convexHull_triple_pos_bary {q a b p : EuclideanSpace ℝ (Fin 2)}
    (hnc : ¬ Collinear ℝ ({q, a, b} : Set (EuclideanSpace ℝ (Fin 2))))
    (hp : p ∈ interior (convexHull ℝ ({q, a, b} : Set (EuclideanSpace ℝ (Fin 2))))) :
    ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
      p = α • q + β • a + γ • b := by
  classical
  have hqa : q ≠ a := by
    rintro rfl
    have hpair : ({q, q, b} : Set (EuclideanSpace ℝ (Fin 2))) = {q, b} := by ext x; simp
    rw [hpair] at hnc; exact hnc (collinear_pair ℝ q b)
  have hqb : q ≠ b := by
    rintro rfl
    have hpair : ({q, a, q} : Set (EuclideanSpace ℝ (Fin 2))) = {q, a} := by ext x; simp [or_comm]
    rw [hpair] at hnc; exact hnc (collinear_pair ℝ q a)
  have hab : a ≠ b := by
    rintro rfl
    have hpair : ({q, a, a} : Set (EuclideanSpace ℝ (Fin 2))) = {q, a} := by ext x; simp
    rw [hpair] at hnc; exact hnc (collinear_pair ℝ q a)
  let s : Finset (EuclideanSpace ℝ (Fin 2)) := {q, a, b}
  have hs_coe : (s : Set (EuclideanSpace ℝ (Fin 2))) = {q, a, b} := by simp [s]
  have hp_hull : p ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [hs_coe]; exact interior_subset hp
  rw [Finset.mem_convexHull'] at hp_hull
  obtain ⟨w, hw0, hw1, hwsum⟩ := hp_hull
  let α := w q; let β := w a; let γ := w b
  have hα0 : 0 ≤ α := hw0 q (by simp [s])
  have hβ0 : 0 ≤ β := hw0 a (by simp [s])
  have hγ0 : 0 ≤ γ := hw0 b (by simp [s])
  have hsum : α + β + γ = 1 := by
    have h1 : ∑ x ∈ s, w x = w q + (w a + w b) := by
      simp [s, Finset.sum_insert, hqa, hqb, hab]
    dsimp [α, β, γ]; linarith
  have hp_eq : p = α • q + β • a + γ • b := by
    have h1 : ∑ x ∈ s, w x • x = w q • q + (w a • a + w b • b) := by
      simp [s, Finset.sum_insert, hqa, hqb, hab]
    rw [← hwsum, h1, add_assoc]
  obtain ⟨U, hU_sub, hU_open, hpU⟩ := mem_interior.mp hp
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hU_open p hpU
  have hball_hull : Metric.ball p r ⊆ convexHull ℝ ({q, a, b} : Set (EuclideanSpace ℝ (Fin 2))) :=
    hball.trans hU_sub
  have hcr : EuclideanGeometry.planarCross (a - q) (b - q) ≠ 0 :=
    (EuclideanGeometry.planarCross_ne_zero_iff_not_collinear q a b).mpr hnc
  have hside_ne_zero : ∀ (x₀ x₁ x₂ : EuclideanSpace ℝ (Fin 2)),
      ({x₀, x₁, x₂} : Set _) = {q, a, b} →
      EuclideanGeometry.planarCross (x₂ - x₁) (x₀ - x₁) ≠ 0 →
      EuclideanGeometry.planarCross (x₂ - x₁) (p - x₁) ≠ 0 := by
    intro x₀ x₁ x₂ hset hne0 hzero
    have hnorm_pos : 0 < ‖x₀ - x₁‖ := norm_pos_iff.mpr fun h0 ↦ hne0 (by
      rw [h0, EuclideanGeometry.planarCross_zero_right])
    let δ := (r / 2) / ‖x₀ - x₁‖
    have hδ_pos : 0 < δ := div_pos (half_pos hr_pos) hnorm_pos
    let p_neg := p - δ • (x₀ - x₁)
    have hp_neg_hull : p_neg ∈ convexHull ℝ ({x₀, x₁, x₂} : Set _) := by
      rw [hset]
      refine hball_hull ?_
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : p_neg - p = (-δ) • (x₀ - x₁) := by dsimp [p_neg]; module
      rw [hsub, norm_smul, Real.norm_of_nonpos (neg_nonpos.mpr hδ_pos.le)]
      have : δ * ‖x₀ - x₁‖ = r / 2 := div_mul_cancel₀ _ hnorm_pos.ne'
      linarith
    let c₀ := EuclideanGeometry.planarCross (x₂ - x₁) (x₀ - x₁)
    let H : Set (EuclideanSpace ℝ (Fin 2)) :=
      {z | 0 ≤ c₀ * EuclideanGeometry.planarCross (x₂ - x₁) (z - x₁)}
    have hH_conv : Convex ℝ H := by
      intro z₁ hz₁ z₂ hz₂ t₁ t₂ ht₁ ht₂ ht12
      change 0 ≤ c₀ * EuclideanGeometry.planarCross (x₂ - x₁) (t₁ • z₁ + t₂ • z₂ - x₁)
      have hsub : t₁ • z₁ + t₂ • z₂ - x₁ = t₁ • (z₁ - x₁) + t₂ • (z₂ - x₁) := by
        calc
          t₁ • z₁ + t₂ • z₂ - x₁ = t₁ • z₁ + t₂ • z₂ - (t₁ + t₂) • x₁ := by rw [ht12, one_smul]
          _ = t₁ • (z₁ - x₁) + t₂ • (z₂ - x₁) := by module
      rw [hsub, EuclideanGeometry.planarCross_add_right,
        EuclideanGeometry.planarCross_smul_right, EuclideanGeometry.planarCross_smul_right]
      have h1 : 0 ≤ t₁ * (c₀ * EuclideanGeometry.planarCross (x₂ - x₁) (z₁ - x₁)) :=
        mul_nonneg ht₁ hz₁
      have h2 : 0 ≤ t₂ * (c₀ * EuclideanGeometry.planarCross (x₂ - x₁) (z₂ - x₁)) :=
        mul_nonneg ht₂ hz₂
      linarith
    have hsub_H : ({x₀, x₁, x₂} : Set _) ⊆ H := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with h | h | h
      · rw [h]; exact mul_self_nonneg c₀
      · change 0 ≤ c₀ * EuclideanGeometry.planarCross (x₂ - x₁) (z - x₁)
        rw [h, sub_self, EuclideanGeometry.planarCross_zero_right, mul_zero]
      · change 0 ≤ c₀ * EuclideanGeometry.planarCross (x₂ - x₁) (z - x₁)
        rw [h, EuclideanGeometry.planarCross_self, mul_zero]
    have hneg_mem : 0 ≤ c₀ * EuclideanGeometry.planarCross (x₂ - x₁) (p_neg - x₁) :=
      convexHull_min hsub_H hH_conv hp_neg_hull
    have hcr_neg : EuclideanGeometry.planarCross (x₂ - x₁) (p_neg - x₁) = -δ * c₀ := by
      have hsub_neg : p_neg - x₁ = (p - x₁) - δ • (x₀ - x₁) := by dsimp [p_neg]; module
      rw [hsub_neg, EuclideanGeometry.planarCross_sub_right, hzero, zero_sub,
        EuclideanGeometry.planarCross_smul_right]
      dsimp [c₀]; ring
    rw [hcr_neg] at hneg_mem
    have hsq_pos : 0 < c₀ ^ 2 := sq_pos_of_ne_zero hne0
    nlinarith
  have hcr_ab : EuclideanGeometry.planarCross (b - a) (q - a) ≠ 0 := by
    have : EuclideanGeometry.planarCross (b - a) (q - a) =
        EuclideanGeometry.planarCross (a - q) (b - q) := by
      simp only [EuclideanGeometry.planarCross_def, PiLp.sub_apply]; ring
    rw [this]; exact hcr
  have hcr_bq : EuclideanGeometry.planarCross (q - b) (a - b) ≠ 0 := by
    have : EuclideanGeometry.planarCross (q - b) (a - b) =
        EuclideanGeometry.planarCross (a - q) (b - q) := by
      simp only [EuclideanGeometry.planarCross_def, PiLp.sub_apply]; ring
    rw [this]; exact hcr
  have hα_pos : 0 < α := by
    refine lt_of_le_of_ne hα0 fun h0 ↦ ?_
    have hp_sub : p - a = α • (q - a) + γ • (b - a) := by
      rw [hp_eq]
      calc
        α • q + β • a + γ • b - a = α • q + β • a + γ • b - (α + β + γ) • a := by
          rw [hsum, one_smul]
        _ = α • (q - a) + γ • (b - a) := by module
    have hz : EuclideanGeometry.planarCross (b - a) (p - a) = 0 := by
      rw [hp_sub, ← h0, zero_smul, zero_add, EuclideanGeometry.planarCross_smul_right,
        EuclideanGeometry.planarCross_self, mul_zero]
    exact hside_ne_zero q a b rfl hcr_ab hz
  have hβ_pos : 0 < β := by
    refine lt_of_le_of_ne hβ0 fun h0 ↦ ?_
    have hp_sub : p - b = β • (a - b) + α • (q - b) := by
      rw [hp_eq]
      calc
        α • q + β • a + γ • b - b = α • q + β • a + γ • b - (α + β + γ) • b := by
          rw [hsum, one_smul]
        _ = β • (a - b) + α • (q - b) := by module
    have hz : EuclideanGeometry.planarCross (q - b) (p - b) = 0 := by
      rw [hp_sub, ← h0, zero_smul, zero_add, EuclideanGeometry.planarCross_smul_right,
        EuclideanGeometry.planarCross_self, mul_zero]
    exact hside_ne_zero a b q (by ext x; simp [or_comm, or_left_comm]) hcr_bq hz
  have hγ_pos : 0 < γ := by
    refine lt_of_le_of_ne hγ0 fun h0 ↦ ?_
    have hp_sub : p - q = γ • (b - q) + β • (a - q) := by
      rw [hp_eq]
      calc
        α • q + β • a + γ • b - q = α • q + β • a + γ • b - (α + β + γ) • q := by
          rw [hsum, one_smul]
        _ = γ • (b - q) + β • (a - q) := by module
    have hz : EuclideanGeometry.planarCross (a - q) (p - q) = 0 := by
      rw [hp_sub, ← h0, zero_smul, zero_add, EuclideanGeometry.planarCross_smul_right,
        EuclideanGeometry.planarCross_self, mul_zero]
    exact hside_ne_zero b q a (by ext x; simp [or_comm, or_left_comm]) hcr hz
  exact ⟨α, β, γ, hα_pos, hβ_pos, hγ_pos, hsum, hp_eq⟩

/-! ### Projective Ray-Depth Coordinates -/

private noncomputable def projDepth (q e₁ x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪e₁, x - q⟫_ℝ

private noncomputable def projRay (q e₁ x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪EuclideanGeometry.rot90 e₁, x - q⟫_ℝ / ⟪e₁, x - q⟫_ℝ

private noncomputable def projZ (q e₁ x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(1 / ⟪e₁, x - q⟫_ℝ)

private lemma projFrame_cross (e₁ x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪e₁, x⟫_ℝ * ⟪EuclideanGeometry.rot90 e₁, y⟫_ℝ -
        ⟪EuclideanGeometry.rot90 e₁, x⟫_ℝ * ⟪e₁, y⟫_ℝ =
      ‖e₁‖ ^ 2 * EuclideanGeometry.planarCross x y := by
  rw [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply,
    PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [EuclideanGeometry.rot90_apply_zero, EuclideanGeometry.rot90_apply_one,
    EuclideanGeometry.planarCross_def, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs,
    sq_abs]
  ring

private lemma proj_seg_forward {q e₁ x y p : EuclideanSpace ℝ (Fin 2)}
    (hdx : 0 < projDepth q e₁ x) (hdy : 0 < projDepth q e₁ y) (hp : p ∈ segment ℝ x y) :
    0 < projDepth q e₁ p ∧
      ∃ s ∈ Set.Icc (0 : ℝ) 1,
        projRay q e₁ p = (1 - s) * projRay q e₁ x + s * projRay q e₁ y ∧
        projZ q e₁ p = (1 - s) * projZ q e₁ x + s * projZ q e₁ y := by
  rcases hp with ⟨a, b, ha, hb, hab, rfl⟩
  have hsub : a • x + b • y - q = a • (x - q) + b • (y - q) := by
    calc
      a • x + b • y - q = a • x + b • y - (a + b) • q := by rw [hab, one_smul]
      _ = a • (x - q) + b • (y - q) := by module
  have hdp : projDepth q e₁ (a • x + b • y) = a * projDepth q e₁ x + b * projDepth q e₁ y := by
    simp only [projDepth, hsub, inner_add_right, inner_smul_right]
  have hdp_pos : 0 < projDepth q e₁ (a • x + b • y) := by
    rw [hdp]
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · nlinarith
  have he2 : ⟪EuclideanGeometry.rot90 e₁, a • x + b • y - q⟫_ℝ =
      a * ⟪EuclideanGeometry.rot90 e₁, x - q⟫_ℝ +
      b * ⟪EuclideanGeometry.rot90 e₁, y - q⟫_ℝ := by
    rw [hsub, inner_add_right, inner_smul_right, inner_smul_right]
  let s := b * projDepth q e₁ y / projDepth q e₁ (a • x + b • y)
  have h1s : 1 - s = a * projDepth q e₁ x / projDepth q e₁ (a • x + b • y) := by
    dsimp [s]; rw [one_sub_div hdp_pos.ne', hdp]; ring
  refine ⟨hdp_pos, s, ⟨div_nonneg (mul_nonneg hb hdy.le) hdp_pos.le,
      (div_le_one hdp_pos).mpr (by rw [hdp]; nlinarith)⟩, ?_, ?_⟩
  · simp only [projRay]
    rw [h1s]
    dsimp [s, projDepth] at hdp_pos hdx hdy ⊢
    rw [he2]
    field_simp [hdx.ne', hdy.ne', hdp_pos.ne']
  · simp only [projZ]
    rw [h1s]
    dsimp [s, projDepth] at hdp_pos hdx hdy ⊢
    field_simp [hdx.ne', hdy.ne', hdp_pos.ne']
    linarith

private lemma proj_seg_inverse {q e₁ x y : EuclideanSpace ℝ (Fin 2)}
    (hdx : 0 < projDepth q e₁ x) (hdy : 0 < projDepth q e₁ y)
    (hxy : projRay q e₁ x < projRay q e₁ y)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (projRay q e₁ x) (projRay q e₁ y)) :
    ∃ p ∈ segment ℝ x y, 0 < projDepth q e₁ p ∧ projRay q e₁ p = θ ∧
      projZ q e₁ p = projZ q e₁ x +
        ((θ - projRay q e₁ x) / (projRay q e₁ y - projRay q e₁ x)) *
          (projZ q e₁ y - projZ q e₁ x) ∧
      (projRay q e₁ x < θ → θ < projRay q e₁ y → p ∈ openSegment ℝ x y) := by
  let s := (θ - projRay q e₁ x) / (projRay q e₁ y - projRay q e₁ x)
  have hden_pos : 0 < projRay q e₁ y - projRay q e₁ x := sub_pos.mpr hxy
  have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hθ.1) hden_pos.le
  have hs1 : s ≤ 1 := (div_le_one hden_pos).mpr (by linarith [hθ.2])
  let w₁ := (1 - s) * projDepth q e₁ y
  let w₂ := s * projDepth q e₁ x
  have hw_pos : 0 < w₁ + w₂ := by
    dsimp [w₁, w₂]
    rcases hs0.eq_or_lt with hs0' | hs0'
    · rw [← hs0']; linarith
    · nlinarith
  let a := w₁ / (w₁ + w₂)
  let b := w₂ / (w₁ + w₂)
  have ha0 : 0 ≤ a := div_nonneg (mul_nonneg (sub_nonneg.mpr hs1) hdy.le) hw_pos.le
  have hb0 : 0 ≤ b := div_nonneg (mul_nonneg hs0 hdx.le) hw_pos.le
  have hab : a + b = 1 := by dsimp [a, b]; rw [← add_div, div_self hw_pos.ne']
  let p := a • x + b • y
  have hsub : p - q = a • (x - q) + b • (y - q) := by
    dsimp [p]
    calc
      a • x + b • y - q = a • x + b • y - (a + b) • q := by rw [hab, one_smul]
      _ = a • (x - q) + b • (y - q) := by module
  have hdp : projDepth q e₁ p = a * projDepth q e₁ x + b * projDepth q e₁ y := by
    simp only [projDepth, hsub, inner_add_right, inner_smul_right]
  have hdp_eq : projDepth q e₁ p = projDepth q e₁ x * projDepth q e₁ y / (w₁ + w₂) := by
    rw [hdp]; dsimp [a, b, w₁, w₂]; field_simp [hw_pos.ne']; ring
  have hdp_pos : 0 < projDepth q e₁ p := by
    rw [hdp_eq]; exact div_pos (mul_pos hdx hdy) hw_pos
  have he2 : ⟪EuclideanGeometry.rot90 e₁, p - q⟫_ℝ =
      a * ⟪EuclideanGeometry.rot90 e₁, x - q⟫_ℝ +
      b * ⟪EuclideanGeometry.rot90 e₁, y - q⟫_ℝ := by
    rw [hsub, inner_add_right, inner_smul_right, inner_smul_right]
  have hθ_eq : (1 - s) * projRay q e₁ x + s * projRay q e₁ y = θ := by
    dsimp [s]; field_simp [hden_pos.ne']; ring
  have hray_p : projRay q e₁ p = θ := by
    rw [← hθ_eq]; simp only [projRay]; rw [he2]
    have hdp' : ⟪e₁, p - q⟫_ℝ = projDepth q e₁ x * projDepth q e₁ y / (w₁ + w₂) := hdp_eq
    rw [hdp']; dsimp [a, b, w₁, w₂, projDepth] at hdx hdy hw_pos ⊢
    field_simp [hdx.ne', hdy.ne', hw_pos.ne']
  have hproj_p : projZ q e₁ p = projZ q e₁ x + s * (projZ q e₁ y - projZ q e₁ x) := by
    simp only [projZ]
    have hdp' : ⟪e₁, p - q⟫_ℝ = projDepth q e₁ x * projDepth q e₁ y / (w₁ + w₂) := hdp_eq
    rw [hdp']; dsimp [w₁, w₂, projDepth] at hdx hdy hw_pos ⊢
    field_simp [hdx.ne', hdy.ne', hw_pos.ne']; ring
  refine ⟨p, ⟨a, b, ha0, hb0, hab, rfl⟩, hdp_pos, hray_p, hproj_p, fun hlt₁ hlt₂ ↦ ?_⟩
  have hs_pos : 0 < s := div_pos (sub_pos.mpr hlt₁) hden_pos
  have hs_lt1 : s < 1 := (div_lt_one hden_pos).mpr (by linarith)
  exact ⟨a, b, div_pos (mul_pos (sub_pos.mpr hs_lt1) hdy) hw_pos,
    div_pos (mul_pos hs_pos hdx) hw_pos, hab, rfl⟩

private lemma proj_inj {q e₁ x y : EuclideanSpace ℝ (Fin 2)} (he₁ : e₁ ≠ 0)
    (hdy : 0 < projDepth q e₁ y)
    (hray : projRay q e₁ x = projRay q e₁ y) (hz : projZ q e₁ x = projZ q e₁ y) :
    x = y := by
  have he₁_sq : 0 < ‖e₁‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr he₁)
  have hd_eq : projDepth q e₁ x = projDepth q e₁ y := by
    simp only [projZ] at hz
    have hinv : (projDepth q e₁ x)⁻¹ = (projDepth q e₁ y)⁻¹ := by
      simp only [projDepth, ← one_div]; linarith
    exact inv_injective hinv
  have he2_eq : ⟪EuclideanGeometry.rot90 e₁, x - q⟫_ℝ =
      ⟪EuclideanGeometry.rot90 e₁, y - q⟫_ℝ := by
    simp only [projRay] at hray
    change ⟪e₁, x - q⟫_ℝ = ⟪e₁, y - q⟫_ℝ at hd_eq
    rw [hd_eq] at hray
    exact (div_left_inj₀ hdy.ne').mp hray
  have hdiff1 : ⟪e₁, x - y⟫_ℝ = 0 := by
    have : x - y = (x - q) - (y - q) := by abel
    rw [this, inner_sub_right]; dsimp [projDepth] at hd_eq; linarith
  have hdiff2 : ⟪EuclideanGeometry.rot90 e₁, x - y⟫_ℝ = 0 := by
    have : x - y = (x - q) - (y - q) := by abel
    rw [this, inner_sub_right]; linarith
  have hnorm : ‖e₁‖ ^ 2 * ‖x - y‖ ^ 2 =
      ⟪e₁, x - y⟫_ℝ ^ 2 + ⟪EuclideanGeometry.rot90 e₁, x - y⟫_ℝ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, PiLp.inner_apply, PiLp.inner_apply,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [EuclideanGeometry.rot90_apply_zero, EuclideanGeometry.rot90_apply_one,
      RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    ring
  rw [hdiff1, hdiff2] at hnorm
  have hxy0 : ‖x - y‖ ^ 2 = 0 := (mul_eq_zero.mp (by linarith)).resolve_left he₁_sq.ne'
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hxy0))

private noncomputable def projEdgeZ (q e₁ u v : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) : ℝ :=
  projZ q e₁ u +
    ((θ - projRay q e₁ u) / (projRay q e₁ v - projRay q e₁ u)) *
      (projZ q e₁ v - projZ q e₁ u)

private lemma projEdgeZ_eq_of_mem {q e₁ u v p : EuclideanSpace ℝ (Fin 2)}
    (hdu : 0 < projDepth q e₁ u) (hdv : 0 < projDepth q e₁ v)
    (hlt : projRay q e₁ u < projRay q e₁ v) (hp : p ∈ segment ℝ u v) :
    projZ q e₁ p = projEdgeZ q e₁ u v (projRay q e₁ p) := by
  obtain ⟨_, s, _, hray_p, hproj_p⟩ := proj_seg_forward hdu hdv hp
  have hden : projRay q e₁ v - projRay q e₁ u ≠ 0 := (sub_pos.mpr hlt).ne'
  have hs_eq : (projRay q e₁ p - projRay q e₁ u) / (projRay q e₁ v - projRay q e₁ u) = s := by
    rw [hray_p]; field_simp [hden]; ring
  simp only [projEdgeZ, hs_eq, hproj_p]; ring

private lemma projEdgeZ_left {q e₁ u v : EuclideanSpace ℝ (Fin 2)} :
    projEdgeZ q e₁ u v (projRay q e₁ u) = projZ q e₁ u := by
  simp [projEdgeZ]

private lemma projEdgeZ_right {q e₁ u v : EuclideanSpace ℝ (Fin 2)}
    (hlt : projRay q e₁ u < projRay q e₁ v) :
    projEdgeZ q e₁ u v (projRay q e₁ v) = projZ q e₁ v := by
  simp only [projEdgeZ]
  rw [div_self (sub_pos.mpr hlt).ne']; ring

private lemma proj_tri_interior {q e₁ a b p : EuclideanSpace ℝ (Fin 2)}
    (hda : 0 < projDepth q e₁ a) (hdb : 0 < projDepth q e₁ b)
    (hlt : projRay q e₁ a < projRay q e₁ b)
    (hnc : ¬ Collinear ℝ ({q, a, b} : Set (EuclideanSpace ℝ (Fin 2))))
    (hp : p ∈ interior (convexHull ℝ ({q, a, b} : Set (EuclideanSpace ℝ (Fin 2))))) :
    0 < projDepth q e₁ p ∧
      projRay q e₁ a < projRay q e₁ p ∧ projRay q e₁ p < projRay q e₁ b ∧
      projZ q e₁ p < projEdgeZ q e₁ a b (projRay q e₁ p) := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := mem_interior_convexHull_triple_pos_bary hnc hp
  have hsub : α • q + β • a + γ • b - q = β • (a - q) + γ • (b - q) := by
    calc
      α • q + β • a + γ • b - q = α • q + β • a + γ • b - (α + β + γ) • q := by
        rw [hsum, one_smul]
      _ = β • (a - q) + γ • (b - q) := by module
  have hdp : projDepth q e₁ (α • q + β • a + γ • b) =
      β * projDepth q e₁ a + γ * projDepth q e₁ b := by
    simp only [projDepth, hsub, inner_add_right, inner_smul_right]
  have hdp_pos : 0 < projDepth q e₁ (α • q + β • a + γ • b) := by rw [hdp]; nlinarith
  have he2 : ⟪EuclideanGeometry.rot90 e₁, α • q + β • a + γ • b - q⟫_ℝ =
      β * ⟪EuclideanGeometry.rot90 e₁, a - q⟫_ℝ + γ * ⟪EuclideanGeometry.rot90 e₁, b - q⟫_ℝ := by
    rw [hsub, inner_add_right, inner_smul_right, inner_smul_right]
  let s := γ * projDepth q e₁ b / projDepth q e₁ (α • q + β • a + γ • b)
  have hs_pos : 0 < s := div_pos (mul_pos hγ hdb) hdp_pos
  have hs_lt1 : s < 1 := (div_lt_one hdp_pos).mpr (by rw [hdp]; nlinarith)
  have h1s : 1 - s = β * projDepth q e₁ a / projDepth q e₁ (α • q + β • a + γ • b) := by
    dsimp [s]; rw [one_sub_div hdp_pos.ne', hdp]; ring
  have hray_p : projRay q e₁ (α • q + β • a + γ • b) =
      (1 - s) * projRay q e₁ a + s * projRay q e₁ b := by
    simp only [projRay]; rw [h1s]
    dsimp [s, projDepth] at hdp_pos hda hdb ⊢; rw [he2]
    field_simp [hda.ne', hdb.ne', hdp_pos.ne']
  have hray_lo : projRay q e₁ a < projRay q e₁ (α • q + β • a + γ • b) := by
    rw [hray_p]; nlinarith
  have hray_hi : projRay q e₁ (α • q + β • a + γ • b) < projRay q e₁ b := by
    rw [hray_p]; nlinarith
  have hedge_val : projEdgeZ q e₁ a b (projRay q e₁ (α • q + β • a + γ • b)) =
      -((β + γ) / projDepth q e₁ (α • q + β • a + γ • b)) := by
    simp only [projEdgeZ]
    have hs_eq : (projRay q e₁ (α • q + β • a + γ • b) - projRay q e₁ a) /
        (projRay q e₁ b - projRay q e₁ a) = s := by
      rw [hray_p]; field_simp [(sub_pos.mpr hlt).ne']; ring
    rw [hs_eq]
    dsimp [projZ, s, projDepth] at hdp_pos hda hdb hdp ⊢
    field_simp [hda.ne', hdb.ne', hdp_pos.ne']; linarith
  have hproj_lt : projZ q e₁ (α • q + β • a + γ • b) <
      projEdgeZ q e₁ a b (projRay q e₁ (α • q + β • a + γ • b)) := by
    rw [hedge_val]
    simp only [projZ, projDepth] at hdp_pos ⊢
    rw [neg_lt_neg_iff, div_lt_div_iff_of_pos_right hdp_pos]
    linarith
  exact ⟨hdp_pos, hray_lo, hray_hi, hproj_lt⟩

private lemma proj_openSegment_ray_bounds {q e₁ x y p : EuclideanSpace ℝ (Fin 2)}
    (hdx : 0 < projDepth q e₁ x) (hdy : 0 < projDepth q e₁ y)
    (hlt : projRay q e₁ x < projRay q e₁ y) (hp : p ∈ openSegment ℝ x y) :
    projRay q e₁ x < projRay q e₁ p ∧ projRay q e₁ p < projRay q e₁ y := by
  rcases hp with ⟨t₁, t₂, ht₁, ht₂, ht12, rfl⟩
  have hsub : t₁ • x + t₂ • y - q = t₁ • (x - q) + t₂ • (y - q) := by
    calc
      t₁ • x + t₂ • y - q = t₁ • x + t₂ • y - (t₁ + t₂) • q := by rw [ht12, one_smul]
      _ = t₁ • (x - q) + t₂ • (y - q) := by module
  have hdp : projDepth q e₁ (t₁ • x + t₂ • y) = t₁ * projDepth q e₁ x + t₂ * projDepth q e₁ y := by
    simp only [projDepth, hsub, inner_add_right, inner_smul_right]
  have hdp_pos : 0 < projDepth q e₁ (t₁ • x + t₂ • y) := by rw [hdp]; nlinarith
  let s := t₂ * projDepth q e₁ y / projDepth q e₁ (t₁ • x + t₂ • y)
  have hs0 : 0 < s := div_pos (mul_pos ht₂ hdy) hdp_pos
  have hs1 : s < 1 := (div_lt_one hdp_pos).mpr (by rw [hdp]; nlinarith)
  have h1s : 1 - s = t₁ * projDepth q e₁ x / projDepth q e₁ (t₁ • x + t₂ • y) := by
    dsimp [s]; rw [one_sub_div hdp_pos.ne', hdp]; ring
  have he2 : ⟪EuclideanGeometry.rot90 e₁, t₁ • x + t₂ • y - q⟫_ℝ =
      t₁ * ⟪EuclideanGeometry.rot90 e₁, x - q⟫_ℝ +
      t₂ * ⟪EuclideanGeometry.rot90 e₁, y - q⟫_ℝ := by
    rw [hsub, inner_add_right, inner_smul_right, inner_smul_right]
  have hray : projRay q e₁ (t₁ • x + t₂ • y) = (1 - s) * projRay q e₁ x + s * projRay q e₁ y := by
    simp only [projRay]; rw [h1s]
    dsimp [s, projDepth] at hdp_pos hdx hdy ⊢; rw [he2]
    field_simp [hdx.ne', hdy.ne', hdp_pos.ne']
  rw [hray]; constructor <;> nlinarith

private lemma proj_ray_stub_lt {q e₁ ep p : EuclideanSpace ℝ (Fin 2)}
    (hdep : 0 < projDepth q e₁ ep) (hp : p ∈ openSegment ℝ q ep) :
    projRay q e₁ p = projRay q e₁ ep ∧ projZ q e₁ p < projZ q e₁ ep := by
  rcases hp with ⟨a, b, ha, hb, hab, rfl⟩
  have hsub : a • q + b • ep - q = b • (ep - q) := by
    calc
      a • q + b • ep - q = a • q + b • ep - (a + b) • q := by rw [hab, one_smul]
      _ = b • (ep - q) := by module
  have hdp : projDepth q e₁ (a • q + b • ep) = b * projDepth q e₁ ep := by
    simp only [projDepth, hsub, inner_smul_right]
  refine ⟨?_, ?_⟩
  · simp only [projRay, hsub, inner_smul_right]
    exact mul_div_mul_left _ _ hb.ne'
  · simp only [projZ]
    have hdp' : ⟪e₁, a • q + b • ep - q⟫_ℝ = b * projDepth q e₁ ep := hdp
    rw [hdp']
    have hb1 : b < 1 := by linarith
    have hdiv : 1 / projDepth q e₁ ep < 1 / (b * projDepth q e₁ ep) :=
      one_div_lt_one_div_of_lt (mul_pos hb hdep) (by nlinarith)
    dsimp [projDepth] at hdiv ⊢
    linarith

/-! ### Lemma 2 (`merge-point-cor`) -/

/-- **Lemma 2 (`\label{merge-point-cor}`, `main.tex:238-242`, strengthened with noncrossing rays)**:
Let $G$ be a connected plane geometric graph on $n \ge 2$ vertices and $q$ be a point outside the
convex hull of the vertices of $G$ such that $V(G) \cup \{q\}$ is in general position. Then there
exists an edge $(a, b)$ of $G$ that $q$ sees, and connecting $q$ to either $a$ or $b$ does not
cross any edge of $G$. -/
theorem exists_seesEdge_and_noncrossing {V : Type*} [Fintype V]
    {pos : V → EuclideanSpace ℝ (Fin 2)} {G : SimpleGraph V}
    {q : EuclideanSpace ℝ (Fin 2)}
    (hn : 2 ≤ Fintype.card V)
    (hp : EuclideanSpace.InGeneralPosition (Option.elim' q pos))
    (hconn : G.Connected) (hplane : IsPlane pos G)
    (hq : q ∉ convexHull ℝ (Set.range pos)) :
    ∃ a b : V, SeesEdge pos G q a b ∧
      (∀ u v : V, G.Adj u v →
        ¬ EdgesCross (Option.elim' q pos) s(none, some a) s(some u, some v)) ∧
      (∀ u v : V, G.Adj u v →
        ¬ EdgesCross (Option.elim' q pos) s(none, some b) s(some u, some v)) := by
  classical
  have hq_ncol : ∀ u v : V, u ≠ v →
      ¬ Collinear ℝ ({q, pos u, pos v} : Set (EuclideanSpace ℝ (Fin 2))) :=
    (inGeneralPosition_option_iff.mp hp).2.2
  have : Nonempty V := hconn.nonempty
  obtain ⟨e₁, he₁_ne, hdepth_pos⟩ := exists_separating_dir_nonempty hq
  have he₁_sq : 0 < ‖e₁‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr he₁_ne)
  have hray_inj : Function.Injective (fun v : V ↦ projRay q e₁ (pos v)) := by
    intro u v heq
    by_contra huv
    have hdu : 0 < projDepth q e₁ (pos u) := hdepth_pos u
    have hdv : 0 < projDepth q e₁ (pos v) := hdepth_pos v
    have hmul : ⟪EuclideanGeometry.rot90 e₁, pos u - q⟫_ℝ * projDepth q e₁ (pos v) =
        ⟪EuclideanGeometry.rot90 e₁, pos v - q⟫_ℝ * projDepth q e₁ (pos u) := by
      simp only [projRay, projDepth] at heq hdu hdv ⊢
      exact (div_eq_div_iff hdu.ne' hdv.ne').mp heq
    have hcr0 : EuclideanGeometry.planarCross (pos u - q) (pos v - q) = 0 := by
      have hid := projFrame_cross e₁ (pos u - q) (pos v - q)
      have hlhs : ⟪e₁, pos u - q⟫_ℝ * ⟪EuclideanGeometry.rot90 e₁, pos v - q⟫_ℝ -
          ⟪EuclideanGeometry.rot90 e₁, pos u - q⟫_ℝ * ⟪e₁, pos v - q⟫_ℝ = 0 := by
        dsimp [projDepth] at hmul; linarith
      rw [hlhs] at hid
      exact (mul_eq_zero.mp hid.symm).resolve_left he₁_sq.ne'
    exact hq_ncol u v huv
      (not_not.mp
        ((EuclideanGeometry.planarCross_ne_zero_iff_not_collinear q (pos u) (pos v)).not.mp
          (not_not.mpr hcr0)))
  -- Sort vertices by increasing `projRay q e₁`.
  let n := Fintype.card V
  let img := Finset.univ.image (fun v : V ↦ projRay q e₁ (pos v))
  have himg_card : img.card = n := by
    rw [Finset.card_image_of_injective _ hray_inj, Finset.card_univ]
  let ordVal : Fin n ≃o img := img.orderIsoOfFin himg_card
  have hval_ex : ∀ i : Fin n, ∃ v : V, projRay q e₁ (pos v) = (ordVal i).1 := fun i ↦ by
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (ordVal i).2
    exact ⟨v, hv⟩
  let ord : Fin n → V := fun i ↦ (hval_ex i).choose
  have hord_ray : ∀ i : Fin n, projRay q e₁ (pos (ord i)) = (ordVal i).1 :=
    fun i ↦ (hval_ex i).choose_spec
  have hord_strict : StrictMono (fun i : Fin n ↦ projRay q e₁ (pos (ord i))) := by
    intro i j hij
    dsimp only
    rw [hord_ray i, hord_ray j]
    exact ordVal.strictMono hij
  have hord_inj : Function.Injective ord := fun i j hij ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact ((hord_strict hlt).ne (congrArg (fun v ↦ projRay q e₁ (pos v)) hij)).elim
    · rfl
    · exact ((hord_strict hgt).ne' (congrArg (fun v ↦ projRay q e₁ (pos v)) hij)).elim
  have hord_bij : Function.Bijective ord :=
    (Fintype.bijective_iff_injective_and_card ord).mpr ⟨hord_inj, Fintype.card_fin n⟩
  let idxEquiv : Fin n ≃ V := Equiv.ofBijective ord hord_bij
  let idx : V → Fin n := idxEquiv.symm
  have hidx_ord : ∀ i : Fin n, idx (ord i) = i := idxEquiv.symm_apply_apply
  have hord_idx : ∀ v : V, ord (idx v) = v := idxEquiv.apply_symm_apply
  have hidx_lt_iff : ∀ u v : V, idx u < idx v ↔ projRay q e₁ (pos u) < projRay q e₁ (pos v) := by
    intro u v
    conv_rhs => rw [← hord_idx u, ← hord_idx v]
    exact hord_strict.lt_iff_lt.symm
  let EdgeDir := {e : V × V // G.Adj e.1 e.2 ∧ idx e.1 < idx e.2}
  let eZ (e : EdgeDir) (θ : ℝ) : ℝ := projEdgeZ q e₁ (pos e.1.1) (pos e.1.2) θ
  have hedgeZ_ne_on_open : ∀ (e₁' e₂' : EdgeDir) (j : Fin (n - 1)),
      e₁' ≠ e₂' →
      (idx e₁'.1.1).1 ≤ j.1 → j.1 + 1 ≤ (idx e₁'.1.2).1 →
      (idx e₂'.1.1).1 ≤ j.1 → j.1 + 1 ≤ (idx e₂'.1.2).1 →
      ∀ θ : ℝ, projRay q e₁ (pos (ord ⟨j.1, by omega⟩)) < θ →
        θ < projRay q e₁ (pos (ord ⟨j.1 + 1, by omega⟩)) →
        eZ e₁' θ ≠ eZ e₂' θ := by
    intro e₁' e₂' j hne hl₁ hr₁ hl₂ hr₂ θ hθl hθr heq
    have hlt₁ : projRay q e₁ (pos e₁'.1.1) < θ := by
      have hle : projRay q e₁ (pos e₁'.1.1) ≤ projRay q e₁ (pos (ord ⟨j.1, by omega⟩)) := by
        rw [← hord_idx e₁'.1.1]; exact hord_strict.monotone (Fin.mk_le_mk.mpr hl₁)
      linarith
    have hrt₁ : θ < projRay q e₁ (pos e₁'.1.2) := by
      have hle : projRay q e₁ (pos (ord ⟨j.1 + 1, by omega⟩)) ≤ projRay q e₁ (pos e₁'.1.2) := by
        rw [← hord_idx e₁'.1.2]; exact hord_strict.monotone (Fin.mk_le_mk.mpr hr₁)
      linarith
    have hlt₂ : projRay q e₁ (pos e₂'.1.1) < θ := by
      have hle : projRay q e₁ (pos e₂'.1.1) ≤ projRay q e₁ (pos (ord ⟨j.1, by omega⟩)) := by
        rw [← hord_idx e₂'.1.1]; exact hord_strict.monotone (Fin.mk_le_mk.mpr hl₂)
      linarith
    have hrt₂ : θ < projRay q e₁ (pos e₂'.1.2) := by
      have hle : projRay q e₁ (pos (ord ⟨j.1 + 1, by omega⟩)) ≤ projRay q e₁ (pos e₂'.1.2) := by
        rw [← hord_idx e₂'.1.2]; exact hord_strict.monotone (Fin.mk_le_mk.mpr hr₂)
      linarith
    obtain ⟨p₁, _, hdp₁, hray₁, hz₁, hopen₁⟩ :=
      proj_seg_inverse (hdepth_pos e₁'.1.1) (hdepth_pos e₁'.1.2)
        ((hidx_lt_iff _ _).mp e₁'.2.2) ⟨hlt₁.le, hrt₁.le⟩
    obtain ⟨p₂, _, hdp₂, hray₂, hz₂, hopen₂⟩ :=
      proj_seg_inverse (hdepth_pos e₂'.1.1) (hdepth_pos e₂'.1.2)
        ((hidx_lt_iff _ _).mp e₂'.2.2) ⟨hlt₂.le, hrt₂.le⟩
    have hp_eq : p₁ = p₂ :=
      proj_inj he₁_ne hdp₂ (hray₁.trans hray₂.symm) (hz₁.trans (heq.trans hz₂.symm))
    have hsym_ne : s(e₁'.1.1, e₁'.1.2) ≠ s(e₂'.1.1, e₂'.1.2) := by
      intro hsym
      rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hne (Subtype.ext (Prod.ext h1 h2))
      · have hlt1 := e₁'.2.2; have hlt2 := e₂'.2.2; rw [h1, h2] at hlt1
        exact (lt_asymm hlt1 hlt2).elim
    refine (isPlane_iff.mp hplane) e₁'.2.1 e₂'.2.1 (edgesCross_iff.mpr ⟨hsym_ne, p₁, ?_, ?_⟩)
    · rw [edgeOpenSegment_mk]; exact hopen₁ hlt₁ hrt₁
    · rw [edgeOpenSegment_mk, hp_eq]; exact hopen₂ hlt₂ hrt₂
  let spanSet (j : Fin (n - 1)) : Finset EdgeDir :=
    Finset.univ.filter fun e ↦ (idx e.1.1).1 ≤ j.1 ∧ j.1 + 1 ≤ (idx e.1.2).1
  have hspan_nonempty : ∀ j : Fin (n - 1), (spanSet j).Nonempty := by
    intro j
    obtain ⟨w⟩ := hconn (ord ⟨0, by omega⟩) (ord ⟨n - 1, by omega⟩)
    have hcross_walk : ∀ {x y : V} (p : G.Walk x y),
        (idx x).1 ≤ j.1 → j.1 + 1 ≤ (idx y).1 →
        ∃ a b : V, G.Adj a b ∧ (idx a).1 ≤ j.1 ∧ j.1 + 1 ≤ (idx b).1 := by
      intro x y p
      induction p with
      | nil => intro h1 h2; omega
      | @cons u v z huv rest ih =>
        intro hu hz
        by_cases hv : (idx v).1 ≤ j.1
        · exact ih hv hz
        · exact ⟨u, v, huv, hu, by omega⟩
    obtain ⟨a, b, hab, ha, hb⟩ := hcross_walk w
      (by rw [hidx_ord]; simp) (by rw [hidx_ord]; dsimp only; omega)
    exact ⟨⟨(a, b), hab, Fin.lt_def.mpr (by dsimp only; omega)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hb⟩⟩
  let mid (j : Fin (n - 1)) : ℝ :=
    (projRay q e₁ (pos (ord ⟨j.1, by omega⟩)) + projRay q e₁ (pos (ord ⟨j.1 + 1, by omega⟩))) / 2
  have hmid_mem : ∀ j : Fin (n - 1),
      projRay q e₁ (pos (ord ⟨j.1, by omega⟩)) < mid j ∧
      mid j < projRay q e₁ (pos (ord ⟨j.1 + 1, by omega⟩)) := fun j ↦ by
    have hlt : projRay q e₁ (pos (ord ⟨j.1, by omega⟩)) <
        projRay q e₁ (pos (ord ⟨j.1 + 1, by omega⟩)) :=
      hord_strict (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.1))
    constructor <;> dsimp [mid] <;> linarith
  let lowEdge (j : Fin (n - 1)) : EdgeDir :=
    ((spanSet j).exists_min_image (fun e ↦ eZ e (mid j)) (hspan_nonempty j)).choose
  have hlow_mem : ∀ j, lowEdge j ∈ spanSet j :=
    fun j ↦ ((spanSet j).exists_min_image (fun e ↦ eZ e (mid j))
      (hspan_nonempty j)).choose_spec.1
  have hlow_min_mid : ∀ j, ∀ e ∈ spanSet j, eZ (lowEdge j) (mid j) ≤ eZ e (mid j) :=
    fun j ↦ ((spanSet j).exists_min_image (fun e ↦ eZ e (mid j))
      (hspan_nonempty j)).choose_spec.2
  have hlow_le_interval : ∀ (j : Fin (n - 1)) (e : EdgeDir), e ∈ spanSet j →
      ∀ θ : ℝ, projRay q e₁ (pos (ord ⟨j.1, by omega⟩)) ≤ θ →
        θ ≤ projRay q e₁ (pos (ord ⟨j.1 + 1, by omega⟩)) →
        eZ (lowEdge j) θ ≤ eZ e θ := by
    intro j e he θ hθl hθr
    by_cases heq : e = lowEdge j
    · subst heq; exact le_rfl
    · have hne_mid := hedgeZ_ne_on_open (lowEdge j) e j (Ne.symm heq)
        (Finset.mem_filter.mp (hlow_mem j)).2.1 (Finset.mem_filter.mp (hlow_mem j)).2.2
        (Finset.mem_filter.mp he).2.1 (Finset.mem_filter.mp he).2.2
        (mid j) (hmid_mem j).1 (hmid_mem j).2
      have hlt_mid : eZ (lowEdge j) (mid j) < eZ e (mid j) :=
        lt_of_le_of_ne (hlow_min_mid j e he) hne_mid
      let d (t : ℝ) : ℝ := eZ e t - eZ (lowEdge j) t
      have hd_aff : ∀ t₁ t₂ t : ℝ,
          d ((1 - t) * t₁ + t * t₂) = (1 - t) * d t₁ + t * d t₂ := by
        intro t₁ t₂ t
        dsimp [d, eZ, projEdgeZ]
        have hd1 : projRay q e₁ (pos e.1.2) - projRay q e₁ (pos e.1.1) ≠ 0 :=
          (sub_pos.mpr ((hidx_lt_iff _ _).mp e.2.2)).ne'
        have hd2 : projRay q e₁ (pos (lowEdge j).1.2) -
            projRay q e₁ (pos (lowEdge j).1.1) ≠ 0 :=
          (sub_pos.mpr ((hidx_lt_iff _ _).mp (lowEdge j).2.2)).ne'
        field_simp [hd1, hd2]; ring
      by_contra hneg
      push Not at hneg
      have hd_θ : d θ < 0 := sub_neg.mpr hneg
      have hd_m : 0 < d (mid j) := sub_pos.mpr hlt_mid
      let t := d (mid j) / (d (mid j) - d θ)
      have hden_pos : 0 < d (mid j) - d θ := by linarith
      have ht0 : 0 < t := div_pos hd_m hden_pos
      have ht1 : t < 1 := (div_lt_one hden_pos).mpr (by linarith)
      let θ₀ := (1 - t) * mid j + t * θ
      have hθ₀_l : projRay q e₁ (pos (ord ⟨j.1, by omega⟩)) < θ₀ := by
        dsimp [θ₀]; nlinarith [(hmid_mem j).1]
      have hθ₀_r : θ₀ < projRay q e₁ (pos (ord ⟨j.1 + 1, by omega⟩)) := by
        dsimp [θ₀]; nlinarith [(hmid_mem j).2]
      have hd_zero : d θ₀ = 0 := by
        rw [hd_aff]; dsimp [t]; field_simp [hden_pos.ne']; ring
      exact hedgeZ_ne_on_open (lowEdge j) e j (Ne.symm heq)
        (Finset.mem_filter.mp (hlow_mem j)).2.1 (Finset.mem_filter.mp (hlow_mem j)).2.2
        (Finset.mem_filter.mp he).2.1 (Finset.mem_filter.mp he).2.2
        θ₀ hθ₀_l hθ₀_r (sub_eq_zero.mp hd_zero).symm
  -- Extremal choice: rightmost index `iStar` where `lowEdge iStar` begins at `iStar`.
  let A : Finset (Fin (n - 1)) :=
    Finset.univ.filter fun i ↦ (idx (lowEdge i).1.1).1 = i.1
  have h0_mem : (⟨0, by omega⟩ : Fin (n - 1)) ∈ A := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hle := (Finset.mem_filter.mp (hlow_mem ⟨0, by omega⟩)).2.1
    dsimp only at hle ⊢
    omega
  have hA_nonempty : A.Nonempty := ⟨⟨0, by omega⟩, h0_mem⟩
  let iStar : Fin (n - 1) := A.max' hA_nonempty
  let eStar : EdgeDir := lowEdge iStar
  have hiStar_start : (idx eStar.1.1).1 = iStar.1 :=
    (Finset.mem_filter.mp (A.max'_mem hA_nonempty)).2
  have hiStar_end : iStar.1 + 1 ≤ (idx eStar.1.2).1 :=
    (Finset.mem_filter.mp (hlow_mem iStar)).2.2
  have hiStar_max : ∀ j : Fin (n - 1), (idx (lowEdge j).1.1).1 = j.1 → j.1 ≤ iStar.1 :=
    fun j hj ↦ A.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
  have hlow_const : ∀ j : Fin (n - 1), iStar.1 ≤ j.1 → j.1 < (idx eStar.1.2).1 →
      lowEdge j = eStar := by
    intro j hj_lo hj_hi
    suffices ∀ d : ℕ, ∀ j : Fin (n - 1), j.1 = iStar.1 + d → j.1 < (idx eStar.1.2).1 →
        lowEdge j = eStar from this (j.1 - iStar.1) j (by omega) hj_hi
    intro d
    induction d with
    | zero =>
      intro j hj _
      have : j = iStar := Fin.ext (by omega)
      subst this; rfl
    | succ d ih =>
      intro j hj hj_hi
      let jPrev : Fin (n - 1) := ⟨iStar.1 + d, by omega⟩
      have hprev : lowEdge jPrev = eStar := ih jPrev rfl (by dsimp [jPrev]; omega)
      by_contra hne
      let e' := lowEdge j
      have he'_span : e' ∈ spanSet j := hlow_mem j
      have heStar_span : eStar ∈ spanSet j :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
      have hl_e' : (idx e'.1.1).1 ≤ j.1 := (Finset.mem_filter.mp he'_span).2.1
      by_cases hstart : (idx e'.1.1).1 = j.1
      · have hle := hiStar_max j hstart; omega
      · have he'_prev : e' ∈ spanSet jPrev :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [jPrev]; omega,
            by have := (Finset.mem_filter.mp he'_span).2.2; dsimp [jPrev]; omega⟩
        let xj := projRay q e₁ (pos (ord ⟨j.1, by omega⟩))
        have hle1 : eZ eStar xj ≤ eZ e' xj := by
          have := hlow_le_interval jPrev e' he'_prev xj
            (hord_strict.monotone (Fin.mk_le_mk.mpr (by dsimp [jPrev]; omega)))
            (by
              have hjj : (⟨jPrev.1 + 1, by omega⟩ : Fin n) = ⟨j.1, by omega⟩ :=
                Fin.ext (by dsimp [jPrev]; omega)
              rw [hjj])
          rwa [hprev] at this
        have hle2 : eZ e' xj ≤ eZ eStar xj :=
          hlow_le_interval j eStar heStar_span xj le_rfl
            (hord_strict.monotone (Fin.mk_le_mk.mpr (Nat.le_succ _)))
        have hz_eq : eZ eStar xj = eZ e' xj := le_antisymm hle1 hle2
        have hx_lt_l : projRay q e₁ (pos eStar.1.1) < xj := by
          rw [← hord_idx eStar.1.1]
          exact hord_strict (Fin.lt_def.mpr (by dsimp; omega))
        have hx_lt_r : xj < projRay q e₁ (pos eStar.1.2) := by
          rw [← hord_idx eStar.1.2]
          exact hord_strict (Fin.lt_def.mpr (by dsimp; omega))
        have hx'_lt_l : projRay q e₁ (pos e'.1.1) < xj := by
          rw [← hord_idx e'.1.1]
          exact hord_strict (Fin.lt_def.mpr (by dsimp; omega))
        have hx'_lt_r : xj < projRay q e₁ (pos e'.1.2) := by
          rw [← hord_idx e'.1.2]
          have := (Finset.mem_filter.mp he'_span).2.2
          exact hord_strict (Fin.lt_def.mpr (by dsimp; omega))
        obtain ⟨p₁, _, hdp₁, hray₁, hz₁, hopen₁⟩ :=
          proj_seg_inverse (hdepth_pos eStar.1.1) (hdepth_pos eStar.1.2)
            ((hidx_lt_iff _ _).mp eStar.2.2) ⟨hx_lt_l.le, hx_lt_r.le⟩
        obtain ⟨p₂, _, hdp₂, hray₂, hz₂, hopen₂⟩ :=
          proj_seg_inverse (hdepth_pos e'.1.1) (hdepth_pos e'.1.2)
            ((hidx_lt_iff _ _).mp e'.2.2) ⟨hx'_lt_l.le, hx'_lt_r.le⟩
        have hp_eq : p₁ = p₂ :=
          proj_inj he₁_ne hdp₂ (hray₁.trans hray₂.symm) (hz₁.trans (hz_eq.trans hz₂.symm))
        have hsym_ne : s(eStar.1.1, eStar.1.2) ≠ s(e'.1.1, e'.1.2) := by
          intro hsym
          rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hne (Subtype.ext (Prod.ext h1.symm h2.symm))
          · have h1' := eStar.2.2; have h2' := e'.2.2; rw [h1, h2] at h1'
            exact (lt_asymm h1' h2').elim
        refine (isPlane_iff.mp hplane) eStar.2.1 e'.2.1
          (edgesCross_iff.mpr ⟨hsym_ne, p₁, ?_, ?_⟩)
        · rw [edgeOpenSegment_mk]; exact hopen₁ hx_lt_l hx_lt_r
        · rw [edgeOpenSegment_mk, hp_eq]; exact hopen₂ hx'_lt_l hx'_lt_r
  -- Every edge `e` lies weakly above `eStar` over the open span of `eStar`.
  have hedge_above_eStar : ∀ (e : EdgeDir) (θ : ℝ),
      projRay q e₁ (pos eStar.1.1) < θ → θ < projRay q e₁ (pos eStar.1.2) →
      projRay q e₁ (pos e.1.1) ≤ θ → θ ≤ projRay q e₁ (pos e.1.2) →
      eZ eStar θ ≤ eZ e θ := by
    intro e θ hθl hθr hel her
    let S_le : Finset (Fin n) := Finset.univ.filter fun k ↦ projRay q e₁ (pos (ord k)) ≤ θ
    have hS_ne : S_le.Nonempty :=
      ⟨idx eStar.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hord_idx]; exact hθl.le⟩⟩
    let k := S_le.max' hS_ne
    have hk_le : projRay q e₁ (pos (ord k)) ≤ θ := (Finset.mem_filter.mp (S_le.max'_mem hS_ne)).2
    have hi_le_k : iStar.1 ≤ k.1 := by
      have : idx eStar.1.1 ≤ k := S_le.le_max' (idx eStar.1.1)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hord_idx]; exact hθl.le⟩)
      exact hiStar_start ▸ this
    have hk_lt_end : k.1 < (idx eStar.1.2).1 := by
      by_contra hge; push Not at hge
      have hle := hord_strict.monotone (show idx eStar.1.2 ≤ k from Fin.le_def.mpr hge)
      rw [hord_idx] at hle; linarith
    have he1_le_k : (idx e.1.1).1 ≤ k.1 :=
      S_le.le_max' (idx e.1.1) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hord_idx]⟩)
    have hk_le_e2 : k.1 ≤ (idx e.1.2).1 := by
      by_contra hgt; push Not at hgt
      have hlt := hord_strict (show idx e.1.2 < k from Fin.lt_def.mpr (by omega))
      dsimp only at hlt
      rw [hord_idx] at hlt; linarith
    by_cases hk_eq_e2 : k.1 = (idx e.1.2).1
    · have hk_gt_i : iStar.1 < k.1 := by
        by_contra hle; push Not at hle
        have hkeq : k = idx eStar.1.1 := Fin.ext (by omega)
        have h1 : projRay q e₁ (pos (ord k)) = projRay q e₁ (pos eStar.1.1) := by
          rw [hkeq, hord_idx]
        have h2 : projRay q e₁ (pos (ord k)) = projRay q e₁ (pos e.1.2) := by
          rw [← hord_idx e.1.2]; congr 3; exact Fin.ext hk_eq_e2
        linarith
      let j : Fin (n - 1) := ⟨k.1 - 1, by omega⟩
      have hj_eq : lowEdge j = eStar :=
        hlow_const j (by dsimp [j]; omega) (by dsimp [j]; omega)
      have he_sp : e ∈ spanSet j := by
        have he_lt : (idx e.1.1).1 < (idx e.1.2).1 := e.2.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [j]; omega, by dsimp [j]; omega⟩
      have h := hlow_le_interval j e he_sp θ
        (by
          have : projRay q e₁ (pos (ord ⟨j.1, by omega⟩)) < projRay q e₁ (pos (ord k)) :=
            hord_strict (Fin.lt_def.mpr (by dsimp [j]; omega))
          linarith)
        (by
          have : (⟨j.1 + 1, by omega⟩ : Fin n) = idx e.1.2 := Fin.ext (by dsimp [j]; omega)
          rw [this, hord_idx]; exact her)
      rwa [hj_eq] at h
    · let j : Fin (n - 1) := ⟨k.1, by omega⟩
      have hj_eq : lowEdge j = eStar :=
        hlow_const j (by dsimp [j]; omega) (by dsimp [j]; omega)
      have he_sp : e ∈ spanSet j :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, he1_le_k, by dsimp [j]; omega⟩
      have hθ_lt_next : θ < projRay q e₁ (pos (ord ⟨j.1 + 1, by omega⟩)) := by
        by_contra hge; push Not at hge
        have hle := S_le.le_max' (⟨j.1 + 1, by omega⟩ : Fin n)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
        change j.1 + 1 ≤ k.1 at hle; dsimp [j] at hle; omega
      have h := hlow_le_interval j e he_sp θ hk_le hθ_lt_next.le
      rwa [hj_eq] at h
  -- Unified ray-crossing refutation for an endpoint `ep ∈ {eStar.1.1, eStar.1.2}`.
  have hray_no_cross : ∀ (ep : V) (j : Fin (n - 1)),
      lowEdge j = eStar →
      eZ eStar (projRay q e₁ (pos ep)) = projZ q e₁ (pos ep) →
      projRay q e₁ (pos (ord ⟨j.1, by omega⟩)) ≤ projRay q e₁ (pos ep) →
      projRay q e₁ (pos ep) ≤ projRay q e₁ (pos (ord ⟨j.1 + 1, by omega⟩)) →
      (∀ x y : V, idx x < idx ep → idx ep < idx y →
        (idx x).1 ≤ j.1 ∧ j.1 + 1 ≤ (idx y).1) →
      ∀ u v : V, G.Adj u v →
        ¬ EdgesCross (Option.elim' q pos) s(none, some ep) s(some u, some v) := by
    intro ep j hj_eq hep_val hj_lo hj_hi hspan_ep u v huv hcr
    obtain ⟨_, p, hp_ray, hp_uv⟩ := edgesCross_iff.mp hcr
    rw [edgeOpenSegment_mk] at hp_ray hp_uv
    simp only [Option.elim'] at hp_ray hp_uv
    obtain ⟨hray_p, hproj_lt⟩ := proj_ray_stub_lt (hdepth_pos ep) hp_ray
    have hcontra : ∀ x y : V, G.Adj x y → idx x < idx y →
        p ∈ openSegment ℝ (pos x) (pos y) → False := by
      intro x y hxy hlt hp_xy
      let e : EdgeDir := ⟨(x, y), hxy, hlt⟩
      have hlt_xy : projRay q e₁ (pos x) < projRay q e₁ (pos y) := (hidx_lt_iff _ _).mp hlt
      obtain ⟨hrx_lt, hry_gt⟩ :=
        proj_openSegment_ray_bounds (hdepth_pos x) (hdepth_pos y) hlt_xy hp_xy
      rw [hray_p] at hrx_lt hry_gt
      have he_sp : e ∈ spanSet j :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hspan_ep x y ((hidx_lt_iff _ _).mpr hrx_lt) ((hidx_lt_iff _ _).mpr hry_gt)⟩
      have hle := hlow_le_interval j e he_sp (projRay q e₁ (pos ep)) hj_lo hj_hi
      rw [hj_eq, hep_val] at hle
      have he_val : projZ q e₁ p = eZ e (projRay q e₁ (pos ep)) := by
        rw [← hray_p]
        exact projEdgeZ_eq_of_mem (hdepth_pos x) (hdepth_pos y) hlt_xy
          (openSegment_subset_segment ℝ _ _ hp_xy)
      linarith
    rcases lt_or_gt_of_ne (fun heq ↦ huv.ne (idxEquiv.symm.injective heq)) with hlt | hgt
    · exact hcontra u v huv hlt hp_uv
    · exact hcontra v u huv.symm hgt ((openSegment_symm ℝ (pos u) (pos v)).subset hp_uv)
  -- Assemble `SeesEdge` and both noncrossing rays!
  have heStar_lt : projRay q e₁ (pos eStar.1.1) < projRay q e₁ (pos eStar.1.2) :=
    (hidx_lt_iff _ _).mp eStar.2.2
  refine ⟨eStar.1.1, eStar.1.2, seesEdge_iff.mpr ⟨eStar.2.1, ?_, ?_⟩, ?_, ?_⟩
  · intro v hv_int
    obtain ⟨_, hray_lo, hray_hi, hproj_lt⟩ := proj_tri_interior (hdepth_pos eStar.1.1)
      (hdepth_pos eStar.1.2) heStar_lt (hq_ncol eStar.1.1 eStar.1.2 eStar.2.1.ne) hv_int
    obtain ⟨w, hvw⟩ : ∃ w, G.Adj v w := by
      obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hn)
      have hne : ∃ z, z ≠ v := if hxv : x = v then ⟨y, hxv ▸ hxy.symm⟩ else ⟨x, hxv⟩
      obtain ⟨z, hzv⟩ := hne
      obtain ⟨p⟩ := hconn v z
      cases p with
      | nil => exact (hzv rfl).elim
      | cons hadj _ => exact ⟨_, hadj⟩
    rcases lt_or_gt_of_ne (fun heq ↦ hvw.ne (idxEquiv.symm.injective heq)) with hlt | hgt
    · let e : EdgeDir := ⟨(v, w), hvw, hlt⟩
      have hge := hedge_above_eStar e (projRay q e₁ (pos v)) hray_lo hray_hi le_rfl
        ((hidx_lt_iff _ _).mp hlt).le
      have hv_eq : eZ e (projRay q e₁ (pos v)) = projZ q e₁ (pos v) := projEdgeZ_left
      linarith
    · let e : EdgeDir := ⟨(w, v), hvw.symm, hgt⟩
      have hge := hedge_above_eStar e (projRay q e₁ (pos v)) hray_lo hray_hi
        ((hidx_lt_iff _ _).mp hgt).le le_rfl
      have hv_eq : eZ e (projRay q e₁ (pos v)) = projZ q e₁ (pos v) :=
        projEdgeZ_right ((hidx_lt_iff _ _).mp hgt)
      linarith
  · intro u v huv
    rw [Set.disjoint_left]
    intro p hp_int hp_seg
    obtain ⟨_, hray_lo, hray_hi, hproj_lt⟩ := proj_tri_interior (hdepth_pos eStar.1.1)
      (hdepth_pos eStar.1.2) heStar_lt (hq_ncol eStar.1.1 eStar.1.2 eStar.2.1.ne) hp_int
    have hdir : ∀ a b : V, G.Adj a b → idx a < idx b → p ∈ segment ℝ (pos a) (pos b) → False := by
      intro a b hab hlt hp_ab
      let e : EdgeDir := ⟨(a, b), hab, hlt⟩
      obtain ⟨_, s, ⟨hs0, hs1⟩, hray_p, _⟩ :=
        proj_seg_forward (hdepth_pos a) (hdepth_pos b) hp_ab
      have hlt_ab : projRay q e₁ (pos a) < projRay q e₁ (pos b) := (hidx_lt_iff _ _).mp hlt
      have hge := hedge_above_eStar e (projRay q e₁ p) hray_lo hray_hi
        (by rw [hray_p]; nlinarith) (by rw [hray_p]; nlinarith)
      have hp_eq := projEdgeZ_eq_of_mem (hdepth_pos a) (hdepth_pos b) hlt_ab hp_ab
      linarith
    rcases lt_or_gt_of_ne (fun heq ↦ huv.ne (idxEquiv.symm.injective heq)) with hlt | hgt
    · exact hdir u v huv hlt hp_seg
    · exact hdir v u huv.symm hgt ((segment_symm ℝ (pos u) (pos v)).subset hp_seg)
  · exact hray_no_cross eStar.1.1 iStar rfl projEdgeZ_left
      (by
        have : (⟨iStar.1, by omega⟩ : Fin n) = idx eStar.1.1 := Fin.ext hiStar_start.symm
        rw [this, hord_idx])
      (by
        have hlt' : projRay q e₁ (pos (ord (idx eStar.1.1))) <
            projRay q e₁ (pos (ord ⟨iStar.1 + 1, by omega⟩)) :=
          hord_strict (Fin.lt_def.mpr (by dsimp; omega))
        rw [hord_idx] at hlt'; exact hlt'.le)
      (fun x y hx hy ↦ ⟨by change (idx x).1 < (idx eStar.1.1).1 at hx; omega,
        by change (idx eStar.1.1).1 < (idx y).1 at hy; omega⟩)
  · let jLast : Fin (n - 1) := ⟨(idx eStar.1.2).1 - 1, by omega⟩
    exact hray_no_cross eStar.1.2 jLast
      (hlow_const jLast (by dsimp [jLast]; omega) (by dsimp [jLast]; omega))
      (projEdgeZ_right heStar_lt)
      (by
        have hlt' : projRay q e₁ (pos (ord ⟨jLast.1, by omega⟩)) <
            projRay q e₁ (pos (ord (idx eStar.1.2))) :=
          hord_strict (Fin.lt_def.mpr (by dsimp [jLast]; omega))
        rw [hord_idx] at hlt'; exact hlt'.le)
      (by
        have : (⟨jLast.1 + 1, by omega⟩ : Fin n) = idx eStar.1.2 :=
          Fin.ext (by dsimp [jLast]; omega)
        rw [this, hord_idx])
      (fun x y hx hy ↦ ⟨by change (idx x).1 < (idx eStar.1.2).1 at hx; dsimp [jLast]; omega,
        by change (idx eStar.1.2).1 < (idx y).1 at hy; dsimp [jLast]; omega⟩)

/-- **Lemma 2 (`\label{merge-point-cor}`, `main.tex:238-241`)**:
Let $G$ be a connected plane geometric graph with $n \ge 2$ vertices and $q$ be a point outside the
convex hull of the vertices of $G$ (with $V(G) \cup \{q\}$ in general position). Then $q$ sees an
edge of $G$. -/
theorem exists_seesEdge {V : Type*} [Fintype V]
    {pos : V → EuclideanSpace ℝ (Fin 2)} {G : SimpleGraph V}
    {q : EuclideanSpace ℝ (Fin 2)}
    (hn : 2 ≤ Fintype.card V)
    (hp : EuclideanSpace.InGeneralPosition (Option.elim' q pos))
    (hconn : G.Connected) (hplane : IsPlane pos G)
    (hq : q ∉ convexHull ℝ (Set.range pos)) :
    ∃ a b : V, SeesEdge pos G q a b := by
  obtain ⟨a, b, hsees, _, _⟩ := exists_seesEdge_and_noncrossing hn hp hconn hplane hq
  exact ⟨a, b, hsees⟩

/-- **Application of Lemma 2 (`main.tex:242`)**:
If $G$ is a connected plane properly colored graph on $n \ge 2$ vertices and $q$ is a colored
point outside $\mathrm{conv}(V(G))$ (with $V(G) \cup \{q\}$ in general position), then there is a
vertex $a \in V(G)$ of a different color than $q$ such that adding edge $(q, a)$ creates no
crossings with $G$. -/
theorem exists_noncrossing_proper_attachment {V κ : Type*} [Fintype V]
    {pos : V → EuclideanSpace ℝ (Fin 2)} {c : V → κ} {G : SimpleGraph V}
    {q : EuclideanSpace ℝ (Fin 2)} (cq : κ)
    (hn : 2 ≤ Fintype.card V)
    (hp : EuclideanSpace.InGeneralPosition (Option.elim' q pos))
    (hconn : G.Connected) (hproper : IsProperlyColored c G) (hplane : IsPlane pos G)
    (hq : q ∉ convexHull ℝ (Set.range pos)) :
    ∃ a : V, cq ≠ c a ∧
      ∀ u v : V, G.Adj u v →
        ¬ EdgesCross (Option.elim' q pos) s(none, some a) s(some u, some v) := by
  obtain ⟨a, b, hsees, hna, hnb⟩ := exists_seesEdge_and_noncrossing hn hp hconn hplane hq
  have hcol_ab : c a ≠ c b := hproper.ne_color (seesEdge_iff.mp hsees).1
  by_cases hca : cq = c a
  · exact ⟨b, fun hcb ↦ hcol_ab (hca.symm.trans hcb), hnb⟩
  · exact ⟨a, hca, hna⟩

end Papers.arxiv_2409_11614
