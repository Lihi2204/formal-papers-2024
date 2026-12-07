module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akhilesh Badra, Hemant Kumar Singh, "Center
   and radius of a subset of metric space", arXiv:2406.15772 (v1, 2024-06-22),
   https://arxiv.org/abs/2406.15772. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2406_15772.Union

/-!
# Sphere and Great-Circle Separated-Union Analysis

This module analyzes the Euclidean 2-sphere and great-circle example from Section 5 of Badra and
Singh, *Center and radius of a subset of metric space* (`arXiv:2406.15772v2`), proved under
standard Lean axioms.

In the unit 2-sphere `S2 = Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`, the subsets
`A = {p ∈ S2 | p.1 1 = 0 ∧ 0.1 ≤ dist p.1 !₂[1, 0, 0]}` and
`B = {p ∈ S2 | p.1 2 = 0 ∧ 0.1 ≤ dist p.1 !₂[-1, 0, 0]}` are nonclopen with disjoint closures,
but both are 1-dimensional arcs with empty interior in `S2`. Consequently, in `S2`,
`subsetCenter A = A`, `subsetCenter B = B`, `subsetRadius A = subsetRadius B = 0`, both trimmed
sets `centerTrim A B` and `centerTrim B A` are empty, and `subsetSemiRadius (A ∪ B) = 0`. Passing
to the intrinsic 1-dimensional great circle `C_y = {p ∈ ℝ³ | ‖p‖ = 1 ∧ p 1 = 0}` gives the center
`{!₂[-1, 0, 0]}` and exact radius `ENNReal.ofReal (Real.sqrt 3.99)` (which lies strictly between
`1.99` and `2`).

## Main declarations

- `Papers.arxiv_2406_15772.erratum_sphere_example`: verifies the ambient `S2` properties of `A`
  and `B` (empty interiors, full centers, zero radii, empty `centerTrim` sets, and zero
  semi-radius).
- `Papers.arxiv_2406_15772.repaired_sphere_greatCircle`: computes the exact frontier, center
  `{!₂[-1, 0, 0]}`, and radius `ENNReal.ofReal (Real.sqrt 3.99)` of `A` inside the intrinsic great
  circle `C_y`, together with `1.99 < Real.sqrt 3.99 < 2`.

## Source correspondence

- `arXiv:2406.15772v2`, Section 5, unnumbered example at lines 729–731.

## Formalization Notes

In `arXiv:2406.15772v2`, Section 5 (lines 729–731), the subsets `A` and `B` of `S²` have empty
interior in the 2-sphere topology, collapsing their ambient radii to `0`; inside the 1-dimensional
great circle `C_y`, the Euclidean chord distance from `(-1, 0, 0)` to the endpoints is
`Real.sqrt 3.99 ≈ 1.9975` rather than `1.97`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2406_15772

open Metric Set Topology Filter
open scoped ENNReal

section SphereGeometry

private lemma euc3_norm_sq (p : EuclideanSpace ℝ (Fin 3)) :
    ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

private lemma euc3_dist_sq (p q : EuclideanSpace ℝ (Fin 3)) :
    (dist p q) ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  simp only [Real.dist_eq, sq_abs]

private lemma euc3_ext {p q : EuclideanSpace ℝ (Fin 3)}
    (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma euc3_subtype_coord_continuous (i : Fin 3)
    {P : EuclideanSpace ℝ (Fin 3) → Prop} :
    Continuous (fun p : Subtype P ↦ p.1 i) := by
  exact (EuclideanSpace.proj i).continuous.comp continuous_subtype_val

private lemma sphere2_isClosed_coord_zero_ge_dist (i : Fin 3) (r : ℝ)
    (c : EuclideanSpace ℝ (Fin 3)) :
    IsClosed {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
      p.1 i = 0 ∧ r ≤ dist p.1 c} := by
  change IsClosed ({p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | p.1 i = 0} ∩
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | r ≤ dist p.1 c})
  exact (isClosed_eq (euc3_subtype_coord_continuous i) continuous_const).inter
    (isClosed_le continuous_const (continuous_subtype_val.dist continuous_const))

private lemma sphere2_empty_interior_of_coord_zero (i : Fin 3)
    {S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    (hS : ∀ p ∈ S, p.1 i = 0) : interior S = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro p hp
  have hpi : p.1 i = 0 := hS p (interior_subset hp)
  have hp_norm : ‖p.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1
  let w : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ p.1 + t • e
  let u : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ (‖w t‖)⁻¹ • w t
  have hw_cont : Continuous w := continuous_const.add (continuous_id.smul continuous_const)
  have hw0 : w 0 = p.1 := by simp [w]
  have hw_norm_sq : ∀ t : ℝ, ‖w t‖ ^ 2 = 1 + t ^ 2 := by
    intro t
    have hinner : @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ p.1 (t • e) = 0 := by
      simp [e, inner_smul_right, EuclideanSpace.inner_single_right, hpi]
    have he_norm : ‖e‖ = 1 := by
      simp [e, (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).norm_eq_one i]
    calc
      ‖w t‖ ^ 2 = ‖p.1‖ ^ 2 + 2 * @inner ℝ _ _ p.1 (t • e) + ‖t • e‖ ^ 2 :=
        norm_add_sq_real p.1 (t • e)
      _ = 1 + t ^ 2 := by
        rw [hp_norm, hinner, norm_smul, he_norm, Real.norm_eq_abs, mul_one, sq_abs]
        ring
  have hw_norm_pos : ∀ t : ℝ, 0 < ‖w t‖ := by
    intro t
    have hsq_pos : 0 < ‖w t‖ ^ 2 := by rw [hw_norm_sq]; positivity
    exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm (sq_pos_iff.mp hsq_pos))
  have hu_cont : ContinuousAt u 0 := by
    have hne : ((fun a ↦ ‖a‖) ∘ w) 0 ≠ 0 := by simp [hw0, hp_norm]
    exact ((continuous_norm.comp hw_cont).continuousAt.inv₀ hne).smul hw_cont.continuousAt
  have hu0 : u 0 = p.1 := by simp [u, hw0, hp_norm]
  have hu_tendsto : Tendsto u (𝓝 0) (𝓝 p.1) := hu0 ▸ hu_cont
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.mem_nhds_iff.mp (Metric.tendsto_nhds.mp hu_tendsto r hr_pos)
  let t : ℝ := δ / 2
  have ht_pos : 0 < t := half_pos hδ_pos
  have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact half_lt_self hδ_pos
  have hu_sphere : u t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [mem_sphere_zero_iff_norm]
    simp [u, norm_smul, inv_mul_cancel₀ (hw_norm_pos t).ne']
  let q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨u t, hu_sphere⟩
  have hqd : dist q p < r := hδ_ball ht_ball
  have hqi : q.1 i = 0 := hS q (interior_subset (hr_sub hqd))
  have hwi : w t i = t := by simp [w, e, hpi]
  have hui_pos : 0 < u t i := by
    have hui : u t i = (‖w t‖)⁻¹ * t := by simp [u, hwi]
    rw [hui]
    exact mul_pos (inv_pos.mpr (hw_norm_pos t)) ht_pos
  exact hui_pos.ne' hqi

/-- On the unit 2-sphere `S2 = Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`, the circular arcs
`A = {p ∈ S2 | p.1 1 = 0 ∧ 0.1 ≤ dist p.1 !₂[1, 0, 0]}` and
`B = {p ∈ S2 | p.1 2 = 0 ∧ 0.1 ≤ dist p.1 !₂[-1, 0, 0]}` are nonclopen with disjoint closures, yet
in the ambient subspace metric on `S2` both have empty interior, yielding `subsetCenter A = A`,
`subsetCenter B = B`, `subsetRadius A = subsetRadius B = 0`,
`centerTrim A B = centerTrim B A = ∅`, `(subsetCenter A \ centerTrim A B) ≠ ∅`, and
`subsetSemiRadius (A ∪ B) = 0`. -/
theorem erratum_sphere_example :
    let S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    let A : Set S2 := {p | p.1 1 = 0 ∧ 0.1 ≤ dist p.1 !₂[1, 0, 0]}
    let B : Set S2 := {p | p.1 2 = 0 ∧ 0.1 ≤ dist p.1 !₂[-1, 0, 0]}
    have hm1 : (!₂[-1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ S2 := by
      dsimp only [S2]
      rw [EuclideanSpace.sphere_zero_eq _ zero_le_one]
      simp [Fin.sum_univ_three]
    have h1 : (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ S2 := by
      dsimp only [S2]
      rw [EuclideanSpace.sphere_zero_eq _ zero_le_one]
      simp [Fin.sum_univ_three]
    have h001 : (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) ∈ S2 := by
      dsimp only [S2]
      rw [EuclideanSpace.sphere_zero_eq _ zero_le_one]
      simp [Fin.sum_univ_three]
    ¬ IsClopen A ∧ ¬ IsClopen B ∧
      Disjoint (closure A) (closure B) ∧
      (Disjoint (closure A) B ∧ Disjoint A (closure B)) ∧
      interior A = ∅ ∧ interior B = ∅ ∧
      subsetCenter A = A ∧ subsetRadius A = 0 ∧
      (⟨!₂[0, 0, 1], h001⟩ : S2) ∈ subsetCenter A ∧
      subsetCenter A ≠ ({⟨!₂[-1, 0, 0], hm1⟩} : Set S2) ∧
      subsetRadius A ≠ ENNReal.ofReal 1.97 ∧
      subsetCenter B = B ∧ subsetRadius B = 0 ∧
      subsetCenter B ≠ ({⟨!₂[1, 0, 0], h1⟩} : Set S2) ∧
      centerTrim A B = ∅ ∧ centerTrim B A = ∅ ∧
      (subsetCenter A \ centerTrim A B) ≠ ∅ ∧
      subsetSemiRadius (A ∪ B) = 0 := by
  intro S2 A B hm1 h1 h001
  have h010 : (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) ∈ S2 := by
    dsimp only [S2]
    rw [EuclideanSpace.sphere_zero_eq _ zero_le_one]
    simp [Fin.sum_univ_three]
  have hA_closed : IsClosed A := sphere2_isClosed_coord_zero_ge_dist 1 0.1 !₂[1, 0, 0]
  have hB_closed : IsClosed B := sphere2_isClosed_coord_zero_ge_dist 2 0.1 !₂[-1, 0, 0]
  have hA_int : interior A = ∅ := sphere2_empty_interior_of_coord_zero 1 fun _ h ↦ h.1
  have hB_int : interior B = ∅ := sphere2_empty_interior_of_coord_zero 2 fun _ h ↦ h.1
  have h001_A : (⟨!₂[0, 0, 1], h001⟩ : S2) ∈ A := by
    refine ⟨by simp, (sq_le_sq₀ (by norm_num) dist_nonneg).mp ?_⟩
    rw [euc3_dist_sq]
    norm_num
  have h010_B : (⟨!₂[0, 1, 0], h010⟩ : S2) ∈ B := by
    refine ⟨by simp, (sq_le_sq₀ (by norm_num) dist_nonneg).mp ?_⟩
    rw [euc3_dist_sq]
    norm_num
  have hAnclop : ¬ IsClopen A := fun hcl ↦ by
    have hemp := isClopen_iff_frontier_eq_empty.mp hcl
    rw [frontier, hA_closed.closure_eq, hA_int, sdiff_empty] at hemp
    exact Set.Nonempty.ne_empty ⟨_, h001_A⟩ hemp
  have hBnclop : ¬ IsClopen B := fun hcl ↦ by
    have hemp := isClopen_iff_frontier_eq_empty.mp hcl
    rw [frontier, hB_closed.closure_eq, hB_int, sdiff_empty] at hemp
    exact Set.Nonempty.ne_empty ⟨_, h010_B⟩ hemp
  have hdisj : Disjoint (closure A) (closure B) := by
    rw [hA_closed.closure_eq, hB_closed.closure_eq, disjoint_left]
    intro p hpA hpB
    have hp_sq : (p.1 0) ^ 2 + (p.1 1) ^ 2 + (p.1 2) ^ 2 = 1 := by
      rw [← euc3_norm_sq, mem_sphere_zero_iff_norm.mp p.2, one_pow]
    rw [hpA.1, hpB.1] at hp_sq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : (p.1 0) ^ 2 = 1 ^ 2) with hpos | hneg
    · have hp_eq : p.1 = !₂[1, 0, 0] := euc3_ext hpos hpA.1 hpB.1
      have hd0 : dist p.1 !₂[1, 0, 0] = 0 := by rw [hp_eq, dist_self]
      linarith [hpA.2]
    · have hp_eq : p.1 = !₂[-1, 0, 0] := euc3_ext hneg hpA.1 hpB.1
      have hd0 : dist p.1 !₂[-1, 0, 0] = 0 := by rw [hp_eq, dist_self]
      linarith [hpB.2]
  have hsep : Disjoint (closure A) B ∧ Disjoint A (closure B) :=
    ⟨hdisj.mono_right subset_closure, hdisj.mono_left subset_closure⟩
  have hAcent : subsetCenter A = A := subsetCenter_of_interior_eq_empty hA_int
  have hArad : subsetRadius A = 0 := subsetRadius_of_interior_eq_empty ⟨_, h001_A⟩ hA_int
  have hBcent : subsetCenter B = B := subsetCenter_of_interior_eq_empty hB_int
  have hBrad : subsetRadius B = 0 := subsetRadius_of_interior_eq_empty ⟨_, h010_B⟩ hB_int
  have h001_cent : (⟨!₂[0, 0, 1], h001⟩ : S2) ∈ subsetCenter A := by
    rw [hAcent]; exact h001_A
  have hAcent_ne : subsetCenter A ≠ ({⟨!₂[-1, 0, 0], hm1⟩} : Set S2) := fun heq ↦ by
    have hmem : (⟨!₂[0, 0, 1], h001⟩ : S2) ∈ ({⟨!₂[-1, 0, 0], hm1⟩} : Set S2) := heq ▸ h001_cent
    have h0_eq := congr_arg (fun q : S2 ↦ q.1 0) (mem_singleton_iff.mp hmem)
    norm_num at h0_eq
  have hArad_ne : subsetRadius A ≠ ENNReal.ofReal 1.97 := by
    rw [hArad]
    exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne
  have hBcent_ne : subsetCenter B ≠ ({⟨!₂[1, 0, 0], h1⟩} : Set S2) := fun heq ↦ by
    have hmem : (⟨!₂[0, 1, 0], h010⟩ : S2) ∈ ({⟨!₂[1, 0, 0], h1⟩} : Set S2) := by
      rw [← heq, hBcent]; exact h010_B
    have h0_eq := congr_arg (fun q : S2 ↦ q.1 0) (mem_singleton_iff.mp hmem)
    norm_num at h0_eq
  have htrimAB : centerTrim A B = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro p hp
    rw [mem_centerTrim_iff, hArad] at hp
    exact not_lt_zero hp.2
  have htrimBA : centerTrim B A = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro p hp
    rw [mem_centerTrim_iff, hBrad] at hp
    exact not_lt_zero hp.2
  have hsdiff_ne : (subsetCenter A \ centerTrim A B) ≠ ∅ := by
    rw [hAcent, htrimAB, sdiff_empty]
    exact Set.Nonempty.ne_empty ⟨_, h001_A⟩
  have hsrad : subsetSemiRadius (A ∪ B) = 0 := by
    refine le_antisymm ?_ bot_le
    refine (subsetSemiRadius_union_le hsep).trans ?_
    rw [hArad, hBrad, max_self]
  exact ⟨hAnclop, hBnclop, hdisj, hsep, hA_int, hB_int, hAcent, hArad, h001_cent, hAcent_ne,
    hArad_ne, hBcent, hBrad, hBcent_ne, htrimAB, htrimBA, hsdiff_ne, hsrad⟩

end SphereGeometry

section GreatCircleRepaired

private lemma cy_coord_sq_sum (p : {p : EuclideanSpace ℝ (Fin 3) // ‖p‖ = 1 ∧ p 1 = 0}) :
    (p.1 0) ^ 2 + (p.1 2) ^ 2 = 1 := by
  have h := euc3_norm_sq p.1
  rw [p.2.1, p.2.2] at h
  linarith

private lemma cy_mem_arc_iff (p : {p : EuclideanSpace ℝ (Fin 3) // ‖p‖ = 1 ∧ p 1 = 0}) :
    0.1 ≤ dist p.1 !₂[1, 0, 0] ↔ p.1 0 ≤ 0.995 := by
  have hsq : dist p.1 !₂[1, 0, 0] ^ 2 = 2 - 2 * p.1 0 := by
    rw [euc3_dist_sq, p.2.2]
    have hsum := cy_coord_sq_sum p
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination hsum
  rw [← sq_le_sq₀ (by norm_num) dist_nonneg, hsq]
  constructor <;> intro h <;> linarith

private lemma cy_endpoint_mem (σ : ℝ) (hσ : σ ^ 2 = 1) :
    ‖(!₂[0.995, 0, σ * Real.sqrt (1 - 0.995 ^ 2)] : EuclideanSpace ℝ (Fin 3))‖ = 1 ∧
      (!₂[0.995, 0, σ * Real.sqrt (1 - 0.995 ^ 2)] : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by
  refine ⟨?_, by simp⟩
  have hsq : ‖(!₂[0.995, 0, σ * Real.sqrt (1 - 0.995 ^ 2)] :
      EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 ^ 2 := by
    rw [euc3_norm_sq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [mul_pow, hσ, Real.sq_sqrt (by norm_num)]
    linarith [show (0 : ℝ) ^ 2 = 0 by norm_num, show (1 : ℝ) ^ 2 = 1 by norm_num]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private lemma cy_endpoint_notMem_interior (σ : ℝ) (hσ : σ ^ 2 = 1)
    (hend : ‖(!₂[0.995, 0, σ * Real.sqrt (1 - 0.995 ^ 2)] : EuclideanSpace ℝ (Fin 3))‖ = 1 ∧
      (!₂[0.995, 0, σ * Real.sqrt (1 - 0.995 ^ 2)] : EuclideanSpace ℝ (Fin 3)) 1 = 0) :
    (⟨!₂[0.995, 0, σ * Real.sqrt (1 - 0.995 ^ 2)], hend⟩ :
      {p : EuclideanSpace ℝ (Fin 3) // ‖p‖ = 1 ∧ p 1 = 0}) ∉
      interior ({p : {p : EuclideanSpace ℝ (Fin 3) // ‖p‖ = 1 ∧ p 1 = 0} |
        0.1 ≤ dist p.1 !₂[1, 0, 0]}) := by
  intro hint
  let C_y := {p : EuclideanSpace ℝ (Fin 3) // ‖p‖ = 1 ∧ p 1 = 0}
  let A_cy : Set C_y := {p | 0.1 ≤ dist p.1 !₂[1, 0, 0]}
  let f : C_y := ⟨!₂[0.995, 0, σ * Real.sqrt (1 - 0.995 ^ 2)], hend⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior f hint
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦
    t • EuclideanSpace.single 0 1 + (σ * Real.sqrt (1 - t ^ 2)) • EuclideanSpace.single 2 1
  have hγ_cont : Continuous γ :=
    (continuous_id.smul continuous_const).add
      ((continuous_const.mul ((continuous_const.sub (continuous_id.pow 2)).sqrt)).smul
        continuous_const)
  have hγ_0 : γ 0.995 = f.1 := by apply euc3_ext <;> simp [γ, f]
  have hγ_tendsto : Tendsto γ (𝓝 0.995) (𝓝 f.1) := hγ_0 ▸ hγ_cont.tendsto 0.995
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.mem_nhds_iff.mp (Metric.tendsto_nhds.mp hγ_tendsto r hr_pos)
  let t : ℝ := 0.995 + min (0.005 / 2) (δ / 2)
  have ht_eq : t = 0.995 + min (0.005 / 2) (δ / 2) := rfl
  have hmin_pos : 0 < min (0.005 / 2 : ℝ) (δ / 2) := lt_min (by norm_num) (half_pos hδ_pos)
  have ht_gt : 0.995 < t := by linarith
  have ht_lt1 : t < 1 := by linarith [min_le_left (0.005 / 2 : ℝ) (δ / 2)]
  have ht_ball : t ∈ Metric.ball (0.995 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, ht_eq, add_sub_cancel_left, abs_of_pos hmin_pos]
    linarith [min_le_right (0.005 / 2 : ℝ) (δ / 2)]
  have ht_cy : ‖γ t‖ = 1 ∧ γ t 1 = 0 := by
    have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith
    refine ⟨?_, by simp [γ]⟩
    have hsq : ‖γ t‖ ^ 2 = 1 ^ 2 := by
      have hγ0 : γ t 0 = t := by simp [γ]
      have hγ1 : γ t 1 = 0 := by simp [γ]
      have hγ2 : γ t 2 = σ * Real.sqrt (1 - t ^ 2) := by simp [γ]
      rw [euc3_norm_sq, hγ0, hγ1, hγ2, mul_pow, hσ, Real.sq_sqrt h1t]
      linarith [show (0 : ℝ) ^ 2 = 0 by norm_num, show (1 : ℝ) ^ 2 = 1 by norm_num]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  let q : C_y := ⟨γ t, ht_cy⟩
  have hqd : dist q f < r := by
    rw [Subtype.dist_eq]
    exact hδ_ball ht_ball
  have hq0 : q.1 0 ≤ 0.995 := (cy_mem_arc_iff q).mp (interior_subset (hr_sub hqd))
  have hγ0 : q.1 0 = t := by simp [q, γ]
  linarith

private lemma cy_dist_boundary_sq (p q : {p : EuclideanSpace ℝ (Fin 3) // ‖p‖ = 1 ∧ p 1 = 0}) :
    dist p q ^ 2 = 2 - 2 * (p.1 0 * q.1 0 + p.1 2 * q.1 2) := by
  change dist p.1 q.1 ^ 2 = _
  rw [euc3_dist_sq, p.2.2, q.2.2]
  linear_combination cy_coord_sq_sum p + cy_coord_sq_sum q

/-- Inside the unit great circle `C_y = {p : EuclideanSpace ℝ (Fin 3) // ‖p‖ = 1 ∧ p 1 = 0}`,
the subset `A_cy = {p : C_y | 0.1 ≤ dist p.1 !₂[1, 0, 0]}` is nonclopen with two-point frontier
`{!₂[0.995, 0, Real.sqrt (1 - 0.995 ^ 2)], !₂[0.995, 0, -Real.sqrt (1 - 0.995 ^ 2)]}`, unique
center `{!₂[-1, 0, 0]}`, and radius `ENNReal.ofReal (Real.sqrt 3.99)`, satisfying
`1.99 < Real.sqrt 3.99 < 2` and `subsetRadius A_cy ≠ ENNReal.ofReal 1.97`. -/
theorem repaired_sphere_greatCircle :
    let C_y := {p : EuclideanSpace ℝ (Fin 3) // ‖p‖ = 1 ∧ p 1 = 0}
    let A_cy : Set C_y := {p | 0.1 ≤ dist p.1 !₂[1, 0, 0]}
    have hf_pos : ‖(!₂[0.995, 0, Real.sqrt (1 - 0.995 ^ 2)] : EuclideanSpace ℝ (Fin 3))‖ = 1 ∧
        (!₂[0.995, 0, Real.sqrt (1 - 0.995 ^ 2)] : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by
      simpa using cy_endpoint_mem 1 (by norm_num)
    have hf_neg : ‖(!₂[0.995, 0, -Real.sqrt (1 - 0.995 ^ 2)] : EuclideanSpace ℝ (Fin 3))‖ = 1 ∧
        (!₂[0.995, 0, -Real.sqrt (1 - 0.995 ^ 2)] : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by
      simpa using cy_endpoint_mem (-1) (by norm_num)
    have hm1 : ‖(!₂[-1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 ∧
        (!₂[-1, 0, 0] : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by
      refine ⟨?_, by simp⟩
      have hsq : ‖(!₂[-1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 ^ 2 := by
        rw [euc3_norm_sq]; norm_num
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    ¬ IsClopen A_cy ∧
      frontier A_cy =
        {⟨!₂[0.995, 0, Real.sqrt (1 - 0.995 ^ 2)], hf_pos⟩,
          ⟨!₂[0.995, 0, -Real.sqrt (1 - 0.995 ^ 2)], hf_neg⟩} ∧
      subsetCenter A_cy = {⟨!₂[-1, 0, 0], hm1⟩} ∧
      subsetRadius A_cy = ENNReal.ofReal (Real.sqrt 3.99) ∧
      1.99 < Real.sqrt 3.99 ∧ Real.sqrt 3.99 < 2 ∧
      subsetRadius A_cy ≠ ENNReal.ofReal 1.97 := by
  intro C_y A_cy hf_pos hf_neg hm1
  let fpos : C_y := ⟨!₂[0.995, 0, Real.sqrt (1 - 0.995 ^ 2)], hf_pos⟩
  let fneg : C_y := ⟨!₂[0.995, 0, -Real.sqrt (1 - 0.995 ^ 2)], hf_neg⟩
  let pneg1 : C_y := ⟨!₂[-1, 0, 0], hm1⟩
  have hA_closed : IsClosed A_cy := by
    rw [show A_cy = {p : C_y | p.1 0 ≤ 0.995} from Set.ext cy_mem_arc_iff]
    exact isClosed_le (euc3_subtype_coord_continuous 0) continuous_const
  have hopen_sub : {p : C_y | p.1 0 < 0.995} ⊆ interior A_cy :=
    interior_maximal (fun p hp ↦ (cy_mem_arc_iff p).mpr hp.le)
      (isOpen_lt (euc3_subtype_coord_continuous 0) continuous_const)
  have hfr_sub : frontier A_cy ⊆ {fpos, fneg} := by
    intro p ⟨hp_cl, hp_nint⟩
    have hp_le : p.1 0 ≤ 0.995 :=
      (cy_mem_arc_iff p).mp (hA_closed.closure_subset_iff.mpr subset_rfl hp_cl)
    have hp0_eq : p.1 0 = 0.995 := by
      by_contra hne
      exact hp_nint (hopen_sub (lt_of_le_of_ne hp_le hne))
    have hp2_sq : (p.1 2) ^ 2 = (Real.sqrt (1 - 0.995 ^ 2)) ^ 2 := by
      have hsum := cy_coord_sq_sum p
      rw [hp0_eq] at hsum
      rw [Real.sq_sqrt (by norm_num)]
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hp2_sq with hp2_pos | hp2_neg
    · exact Or.inl (Subtype.ext (euc3_ext (by simpa [fpos] using hp0_eq)
        (by simpa [fpos] using p.2.2) (by simpa [fpos] using hp2_pos)))
    · exact Or.inr (Subtype.ext (euc3_ext (by simpa [fneg] using hp0_eq)
        (by simpa [fneg] using p.2.2) (by simpa [fneg] using hp2_neg)))
  have hfpos_nint : fpos ∉ interior A_cy := by
    simpa [fpos] using cy_endpoint_notMem_interior 1 (by norm_num) (by simpa using hf_pos)
  have hfneg_nint : fneg ∉ interior A_cy := by
    simpa [fneg] using cy_endpoint_notMem_interior (-1) (by norm_num) (by simpa using hf_neg)
  have hsub_fr : {fpos, fneg} ⊆ frontier A_cy := by
    rintro p (rfl | rfl)
    · exact ⟨subset_closure ((cy_mem_arc_iff fpos).mpr (by simp [fpos])), hfpos_nint⟩
    · exact ⟨subset_closure ((cy_mem_arc_iff fneg).mpr (by simp [fneg])), hfneg_nint⟩
  have hfr_eq : frontier A_cy = {fpos, fneg} := subset_antisymm hfr_sub hsub_fr
  have hnclop : ¬ IsClopen A_cy := fun hcl ↦ by
    have hemp := isClopen_iff_frontier_eq_empty.mp hcl
    rw [hfr_eq] at hemp
    exact (Set.insert_nonempty fpos _).ne_empty hemp
  have hs0_pos : 0 < Real.sqrt (1 - 0.995 ^ 2) := Real.sqrt_pos.mpr (by norm_num)
  have hpneg1_A : pneg1 ∈ A_cy := (cy_mem_arc_iff pneg1).mpr (by simp [pneg1]; norm_num)
  have hpneg1_dist : infEDist pneg1 (frontier A_cy) = ENNReal.ofReal (Real.sqrt 3.99) := by
    have hd_pos : dist pneg1 fpos = Real.sqrt 3.99 := by
      have hsq : dist pneg1 fpos ^ 2 = 3.99 := by
        rw [cy_dist_boundary_sq]; simp [pneg1, fpos]; norm_num
      rw [← Real.sqrt_sq dist_nonneg, hsq]
    have hd_neg : dist pneg1 fneg = Real.sqrt 3.99 := by
      have hsq : dist pneg1 fneg ^ 2 = 3.99 := by
        rw [cy_dist_boundary_sq]; simp [pneg1, fneg]; norm_num
      rw [← Real.sqrt_sq dist_nonneg, hsq]
    rw [hfr_eq, Set.insert_eq, infEDist_union, infEDist_singleton, infEDist_singleton,
      edist_dist, edist_dist, hd_pos, hd_neg, min_self]
  have hle_sqrt : ∀ p : C_y, infEDist p (frontier A_cy) ≤ ENNReal.ofReal (Real.sqrt 3.99) := by
    intro p
    rw [hfr_eq, Set.insert_eq, infEDist_union, infEDist_singleton, infEDist_singleton,
      edist_dist, edist_dist]
    have hsum := cy_coord_sq_sum p
    have hp0_ge : -1 ≤ p.1 0 := by nlinarith [sq_nonneg (p.1 2)]
    rcases le_total 0 (p.1 2) with hp2 | hp2
    · refine (min_le_left _ _).trans (ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_))
      rw [cy_dist_boundary_sq]
      have hf0 : fpos.1 0 = 0.995 := by simp [fpos]
      have hf2 : fpos.1 2 = Real.sqrt (1 - 0.995 ^ 2) := by simp [fpos]
      rw [hf0, hf2]
      have hprod : 0 ≤ p.1 2 * Real.sqrt (1 - 0.995 ^ 2) := mul_nonneg hp2 hs0_pos.le
      linarith
    · refine (min_le_right _ _).trans (ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_))
      rw [cy_dist_boundary_sq]
      have hf0 : fneg.1 0 = 0.995 := by simp [fneg]
      have hf2 : fneg.1 2 = -Real.sqrt (1 - 0.995 ^ 2) := by simp [fneg]
      rw [hf0, hf2]
      have hprod : 0 ≤ p.1 2 * (-Real.sqrt (1 - 0.995 ^ 2)) :=
        mul_nonneg_of_nonpos_of_nonpos hp2 (neg_nonpos.mpr hs0_pos.le)
      linarith
  have hlt_sqrt : ∀ p : C_y, p ≠ pneg1 →
      infEDist p (frontier A_cy) < ENNReal.ofReal (Real.sqrt 3.99) := by
    intro p hp_ne
    have hsum := cy_coord_sq_sum p
    have hp0_gt : -1 < p.1 0 := by
      have hp0_ge : -1 ≤ p.1 0 := by nlinarith [sq_nonneg (p.1 2)]
      refine lt_of_le_of_ne hp0_ge fun heq ↦ hp_ne ?_
      rw [← heq] at hsum
      have hp2_zero : p.1 2 = 0 := sq_eq_zero_iff.mp (by linarith)
      exact Subtype.ext (euc3_ext (by simpa [pneg1] using heq.symm)
        (by simpa [pneg1] using p.2.2) (by simpa [pneg1] using hp2_zero))
    rw [hfr_eq, Set.insert_eq, infEDist_union, infEDist_singleton, infEDist_singleton,
      edist_dist, edist_dist, ← ENNReal.ofReal_min]
    refine (ENNReal.ofReal_lt_ofReal_iff (Real.sqrt_pos.mpr (by norm_num))).mpr ?_
    rcases le_total 0 (p.1 2) with hp2 | hp2
    · refine min_lt_of_left_lt ?_
      have hsq : dist p fpos ^ 2 < 3.99 := by
        rw [cy_dist_boundary_sq]
        have hf0 : fpos.1 0 = 0.995 := by simp [fpos]
        have hf2 : fpos.1 2 = Real.sqrt (1 - 0.995 ^ 2) := by simp [fpos]
        rw [hf0, hf2]
        have hprod : 0 ≤ p.1 2 * Real.sqrt (1 - 0.995 ^ 2) := mul_nonneg hp2 hs0_pos.le
        linarith
      rw [← Real.sqrt_sq dist_nonneg]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    · refine min_lt_of_right_lt ?_
      have hsq : dist p fneg ^ 2 < 3.99 := by
        rw [cy_dist_boundary_sq]
        have hf0 : fneg.1 0 = 0.995 := by simp [fneg]
        have hf2 : fneg.1 2 = -Real.sqrt (1 - 0.995 ^ 2) := by simp [fneg]
        rw [hf0, hf2]
        have hprod : 0 ≤ p.1 2 * (-Real.sqrt (1 - 0.995 ^ 2)) :=
          mul_nonneg_of_nonpos_of_nonpos hp2 (neg_nonpos.mpr hs0_pos.le)
        linarith
      rw [← Real.sqrt_sq dist_nonneg]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  have hcent : subsetCenter A_cy = {pneg1} := by
    ext p
    simp only [mem_subsetCenter_iff, mem_singleton_iff]
    constructor
    · intro hp
      by_contra hne
      exact (hlt_sqrt p hne).not_ge (hpneg1_dist ▸ hp.2 pneg1 hpneg1_A)
    · rintro rfl
      exact ⟨hpneg1_A, fun q _ ↦ hpneg1_dist ▸ hle_sqrt q⟩
  have hrad : subsetRadius A_cy = ENNReal.ofReal (Real.sqrt 3.99) := by
    have hm : pneg1 ∈ subsetCenter A_cy := by rw [hcent]; rfl
    rw [subsetRadius_eq_infEDist_of_mem hm, hpneg1_dist]
  have h199_lt : (1.99 : ℝ) < Real.sqrt 3.99 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.99)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt_2 : Real.sqrt 3.99 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hrad_ne : subsetRadius A_cy ≠ ENNReal.ofReal 1.97 := by
    rw [hrad]
    exact ((ENNReal.ofReal_lt_ofReal_iff (Real.sqrt_pos.mpr (by norm_num))).mpr
      (by linarith)).ne'
  exact ⟨hnclop, hfr_eq, hcent, hrad, h199_lt, hlt_2, hrad_ne⟩

end GreatCircleRepaired

end Papers.arxiv_2406_15772
