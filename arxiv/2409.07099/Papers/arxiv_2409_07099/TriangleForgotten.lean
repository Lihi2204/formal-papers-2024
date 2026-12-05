/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Mohammadi, Hasan Barzegar, "New
   boundes for Sombor index of Graphs", arXiv:2409.07099, https://arxiv.org/abs/2409.07099.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_07099.Defs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Triangle Inequality, Forgotten Index, Harmonic Mean, and Product Bounds for the Sombor Index

Formalization of the triangle-inequality bounds, weighted power-mean and forgotten-index bounds,
arithmetic-harmonic mean bounds, and Cauchy-Schwarz / Chebyshev product bounds for the Sombor
index from Maryam Mohammadi and Hasan Barzegar, *New Boundes for Sombor Index of Graphs*
(`arXiv:2409.07099`). All proofs use standard Lean axioms only.

## Main declarations

- **Triangle inequality and shifted Sombor bridges**: `sqrt_two_mul_norm_dPoint_ge_add`,
  `sqrt_two_mul_dRadius_ge_add`, `dist_dPoint_eq`, `norm_sum_dPoint_le`,
  `sum_norm_reducedDPoint_eq_reducedSomborIndex`, `sum_norm_averageDPoint_eq_averageSomborIndex`,
  `norm_sum_reducedDPoint_le_reducedSomborIndex`, `norm_sum_averageDPoint_le_averageSomborIndex`,
  and `theorem_2_4`.
- **Weighted means, AM-GM, and forgotten-index bounds**: `geomMean_le_sampleMean`,
  `geomMean_eq_sampleMean_iff`, `weighted_geom_le_power_mean`, `power_mean_le_weighted_arith`,
  `power_mean_eq_weighted_arith_iff`, `power_mean_lt_weighted_arith_of_exists_ne`,
  `weighted_geom_le_power_mean_le_arith`, `card_mul_somborGeomMean_le_somborIndex`,
  `card_mul_somborGeomMean_eq_somborIndex_iff`, and `somborIndex_le_sqrt_forgottenIndex_mul_card`.
- **Harmonic-mean bounds**: `harmMean_le_sampleMean`, `harmMean_eq_sampleMean_iff`,
  `theorem_6_1`, and `theorem_6_1_eq_iff`.
- **Product bounds for two graphs**: `sq_sum_mul_le_sum_sq_mul_sum_sq`,
  `sum_mul_sum_le_card_mul_sum_mul`, `sum_mul_sum_le_card_mul_sum_mul_of_antitone`,
  `theorem_7_1`, and `theorem_7_1_of_strictAnti`.
-/

public section

open scoped BigOperators Finset
open ProbabilityTheory SimpleGraph

namespace Papers.arxiv_2409_07099

/-! ### Triangle inequality and Sombor index bounds -/

section TriangleBounds

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The degree-radius bound $\sqrt{2}\,\|z\| \ge d(u) + d(v)$ for any vertex pair `(u, v)`. -/
theorem sqrt_two_mul_norm_dPoint_ge_add (u v : V) :
    (G.degree u : ℝ) + (G.degree v : ℝ) ≤ Real.sqrt 2 * ‖dPoint G u v‖ := by
  rw [norm_dPoint, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [sq_nonneg ((G.degree u : ℝ) - (G.degree v : ℝ))]

/-- The edge-radius bound $\sqrt{2}\,|z_e| \ge d(u) + d(v)$ for an edge `e = {u, v}`. -/
theorem sqrt_two_mul_dRadius_ge_add {u v : V} {e : G.edgeFinset} (h : s(u, v) = e.1) :
    (G.degree u : ℝ) + (G.degree v : ℝ) ≤ Real.sqrt 2 * dRadius G e := by
  rw [← norm_dPoint_eq_dRadius G h]
  exact sqrt_two_mul_norm_dPoint_ge_add G u v

/-- Euclidean distance formula between two degree-points in $\mathbb{R}^2$. -/
theorem dist_dPoint_eq (u₁ v₁ u₂ v₂ : V) :
    ‖dPoint G u₁ v₁ - dPoint G u₂ v₂‖ =
      Real.sqrt (((G.degree u₁ : ℝ) - (G.degree u₂ : ℝ)) ^ 2 +
        ((G.degree v₁ : ℝ) - (G.degree v₂ : ℝ)) ^ 2) := by
  rw [norm_euclidean_fin2]
  simp only [PiLp.sub_apply, dPoint_apply_zero, dPoint_apply_one]

/-- Triangle inequality for a finite sum of degree-points. -/
theorem norm_sum_dPoint_le {ι : Type*} (s : Finset ι) (u v : ι → V) :
    ‖∑ i ∈ s, dPoint G (u i) (v i)‖ ≤ ∑ i ∈ s, ‖dPoint G (u i) (v i)‖ :=
  norm_sum_le s fun i ↦ dPoint G (u i) (v i)

/-- The sum of Euclidean norms of reduced degree-points over all edges equals the reduced Sombor
index `G.reducedSomborIndex`. -/
theorem sum_norm_reducedDPoint_eq_reducedSomborIndex (u v : G.edgeFinset → V)
    (huv : ∀ e, s(u e, v e) = e.1) :
    ∑ e : G.edgeFinset, ‖reducedDPoint G (u e) (v e)‖ = G.reducedSomborIndex := by
  rw [G.reducedSomborIndex_def, G.shiftedSomborIndex_eq_sum_edgeFinset,
    ← Finset.sum_attach (s := G.edgeFinset)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [norm_reducedDPoint, ← huv e]
  rfl

/-- The sum of Euclidean norms of averaged degree-points over all edges equals the averaged Sombor
index `G.averageSomborIndex`. -/
theorem sum_norm_averageDPoint_eq_averageSomborIndex (u v : G.edgeFinset → V)
    (huv : ∀ e, s(u e, v e) = e.1) :
    ∑ e : G.edgeFinset, ‖averageDPoint G (u e) (v e)‖ = G.averageSomborIndex := by
  rw [G.averageSomborIndex_eq, G.shiftedSomborIndex_eq_sum_edgeFinset,
    ← Finset.sum_attach (s := G.edgeFinset)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [norm_averageDPoint, ← huv e]
  rfl

/-- Triangle-inequality lower bound for the reduced Sombor index `G.reducedSomborIndex`. -/
theorem norm_sum_reducedDPoint_le_reducedSomborIndex (u v : G.edgeFinset → V)
    (huv : ∀ e, s(u e, v e) = e.1) :
    ‖∑ e : G.edgeFinset, reducedDPoint G (u e) (v e)‖ ≤ G.reducedSomborIndex := by
  calc
    ‖∑ e : G.edgeFinset, reducedDPoint G (u e) (v e)‖
        ≤ ∑ e : G.edgeFinset, ‖reducedDPoint G (u e) (v e)‖ := norm_sum_le _ _
    _ = G.reducedSomborIndex := sum_norm_reducedDPoint_eq_reducedSomborIndex G u v huv

/-- Triangle-inequality lower bound for the averaged Sombor index `G.averageSomborIndex`. -/
theorem norm_sum_averageDPoint_le_averageSomborIndex (u v : G.edgeFinset → V)
    (huv : ∀ e, s(u e, v e) = e.1) :
    ‖∑ e : G.edgeFinset, averageDPoint G (u e) (v e)‖ ≤ G.averageSomborIndex := by
  calc
    ‖∑ e : G.edgeFinset, averageDPoint G (u e) (v e)‖
        ≤ ∑ e : G.edgeFinset, ‖averageDPoint G (u e) (v e)‖ := norm_sum_le _ _
    _ = G.averageSomborIndex := sum_norm_averageDPoint_eq_averageSomborIndex G u v huv

/-- Two-sided triangle-inequality and radius bound for the Sombor index:
$\|\sum_e z_e\| \le SO(G) \le \sum_e \sqrt{2(|z_e|^2 - d(u_e)d(v_e))}$. -/
theorem theorem_2_4 (u v : G.edgeFinset → V) (huv : ∀ e, s(u e, v e) = e.1) :
    ‖∑ e : G.edgeFinset, dPoint G (u e) (v e)‖ ≤ G.somborIndex ∧
      G.somborIndex ≤
        ∑ e : G.edgeFinset,
          Real.sqrt (2 * (dRadius G e ^ 2 - (G.degree (u e) : ℝ) * (G.degree (v e) : ℝ))) := by
  constructor
  · calc
      ‖∑ e : G.edgeFinset, dPoint G (u e) (v e)‖
          ≤ ∑ e : G.edgeFinset, ‖dPoint G (u e) (v e)‖ := norm_sum_le _ _
      _ = ∑ e : G.edgeFinset, dRadius G e :=
          Finset.sum_congr rfl fun e _ ↦ norm_dPoint_eq_dRadius G (huv e)
      _ = G.somborIndex := sum_dRadius_eq_somborIndex G
  · rw [← sum_dRadius_eq_somborIndex]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    have hrad : dRadius G e =
        Real.sqrt ((G.degree (u e) : ℝ) ^ 2 + (G.degree (v e) : ℝ) ^ 2) := by
      rw [← norm_dPoint_eq_dRadius G (huv e), norm_dPoint]
    have hle : (G.degree (u e) : ℝ) + (G.degree (v e) : ℝ) ≤ Real.sqrt 2 * dRadius G e :=
      sqrt_two_mul_dRadius_ge_add G (huv e)
    have hsq : ((G.degree (u e) : ℝ) + (G.degree (v e) : ℝ)) ^ 2 ≤
        (Real.sqrt 2 * dRadius G e) ^ 2 := by
      exact pow_le_pow_left₀ (by positivity) hle 2
    have hsq' : (Real.sqrt 2 * dRadius G e) ^ 2 = 2 * dRadius G e ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    conv_lhs => rw [hrad]
    refine Real.sqrt_le_sqrt ?_
    nlinarith

end TriangleBounds

/-! ### Weighted means, AM-GM, and forgotten-index bounds -/

section MeansAndForgotten

private theorem finset_prod_rpow_eq {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem rpow_inv_eq_iff_eq_rpow {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < s) :
    a ^ s⁻¹ = b ↔ a = b ^ s := by
  constructor
  · intro h
    rw [← h, ← Real.rpow_mul ha, inv_mul_cancel₀ hs.ne', Real.rpow_one]
  · intro h
    rw [h, ← Real.rpow_mul hb, mul_inv_cancel₀ hs.ne', Real.rpow_one]

private theorem isEmpty_edgeFinset_of_eq_empty {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hemp : G.edgeFinset = ∅) : IsEmpty G.edgeFinset :=
  ⟨fun ⟨_, he⟩ ↦ Finset.notMem_empty _ (hemp ▸ he)⟩

variable {ι : Type*} [Fintype ι]

/-- The unweighted AM-GM inequality `geomMean x ≤ sampleMean x` for nonnegative reals. -/
theorem geomMean_le_sampleMean [Nonempty ι] {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    geomMean x ≤ sampleMean x := by
  have hm_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hw_nonneg : ∀ i ∈ (Finset.univ : Finset ι), (0 : ℝ) ≤ (Fintype.card ι : ℝ)⁻¹ :=
    fun _ _ ↦ inv_nonneg.mpr hm_pos.le
  have hw_sum : ∑ _i ∈ (Finset.univ : Finset ι), (Fintype.card ι : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hm_pos.ne']
  have h := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ ↦ (Fintype.card ι : ℝ)⁻¹) x hw_nonneg hw_sum (fun i _ ↦ hx i)
  rw [geomMean_def, sampleMean_def]
  dsimp only
  rw [div_eq_inv_mul, Finset.mul_sum]
  exact h

/-- Equality in the unweighted AM-GM inequality holds if and only if all entries are equal. -/
theorem geomMean_eq_sampleMean_iff [Nonempty ι] {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    geomMean x = sampleMean x ↔ ∀ i j, x i = x j := by
  have hm_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hw_pos : ∀ i ∈ (Finset.univ : Finset ι), (0 : ℝ) < (Fintype.card ι : ℝ)⁻¹ :=
    fun _ _ ↦ inv_pos.mpr hm_pos
  have hw_sum : ∑ _i ∈ (Finset.univ : Finset ι), (Fintype.card ι : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hm_pos.ne']
  rw [geomMean_def, sampleMean_def]
  dsimp only
  rw [div_eq_inv_mul, Finset.mul_sum]
  simpa using Real.geom_mean_eq_arith_mean_weighted_iff_of_pos Finset.univ
    (fun _ ↦ (Fintype.card ι : ℝ)⁻¹) x hw_pos hw_sum (fun i _ ↦ hx i)

/-- Weighted geometric mean is bounded above by the weighted $s$-power mean for every $s > 0$. -/
theorem weighted_geom_le_power_mean {s : ℝ} (hs : 0 < s) {α y : ι → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hα_sum : ∑ i : ι, α i = 1) (hy : ∀ i, 0 ≤ y i) :
    ∏ i : ι, y i ^ α i ≤ (∑ i : ι, α i * y i ^ s) ^ s⁻¹ := by
  have hbase : ∏ i : ι, (y i ^ s) ^ α i ≤ ∑ i : ι, α i * y i ^ s :=
    Real.geom_mean_le_arith_mean_weighted Finset.univ α (fun i ↦ y i ^ s)
      (fun i _ ↦ hα i) hα_sum (fun i _ ↦ Real.rpow_nonneg (hy i) s)
  have hprod : (∏ i : ι, y i ^ α i) ^ s = ∏ i : ι, (y i ^ s) ^ α i := by
    rw [finset_prod_rpow_eq (fun i _ ↦ Real.rpow_nonneg (hy i) _)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_mul (hy i), ← Real.rpow_mul (hy i), mul_comm]
  have hp_nonneg : 0 ≤ ∏ i : ι, y i ^ α i :=
    Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hy i) _
  have hle : ((∏ i : ι, y i ^ α i) ^ s) ^ s⁻¹ ≤ (∑ i : ι, α i * y i ^ s) ^ s⁻¹ := by
    rw [hprod]
    exact Real.rpow_le_rpow
      (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (Real.rpow_nonneg (hy i) s) _)
      hbase (inv_nonneg.mpr hs.le)
  rwa [← Real.rpow_mul hp_nonneg, mul_inv_cancel₀ hs.ne', Real.rpow_one] at hle

/-- Weighted $s$-power mean is bounded above by the weighted arithmetic mean for $0 < s < 1$. -/
theorem power_mean_le_weighted_arith {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {α y : ι → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hα_sum : ∑ i : ι, α i = 1) (hy : ∀ i, 0 ≤ y i) :
    (∑ i : ι, α i * y i ^ s) ^ s⁻¹ ≤ ∑ i : ι, α i * y i := by
  have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ s) :=
    Real.concaveOn_rpow hs0.le hs1.le
  have hjensen : ∑ i : ι, α i * y i ^ s ≤ (∑ i : ι, α i * y i) ^ s := by
    simpa [smul_eq_mul] using hconc.le_map_sum (t := Finset.univ)
      (fun i _ ↦ hα i) hα_sum (fun i _ ↦ hy i)
  have hsum_nonneg : 0 ≤ ∑ i : ι, α i * y i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hα i) (hy i)
  have hpow_nonneg : 0 ≤ ∑ i : ι, α i * y i ^ s :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hα i) (Real.rpow_nonneg (hy i) s)
  have hle := Real.rpow_le_rpow hpow_nonneg hjensen (inv_nonneg.mpr hs0.le)
  rwa [← Real.rpow_mul hsum_nonneg, mul_inv_cancel₀ hs0.ne', Real.rpow_one] at hle

/-- Equality between the weighted $s$-power mean ($0 < s < 1$) and the weighted arithmetic mean
for strictly positive weights holds if and only if all entries are equal. -/
theorem power_mean_eq_weighted_arith_iff {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {α y : ι → ℝ}
    (hα : ∀ i, 0 < α i) (hα_sum : ∑ i : ι, α i = 1) (hy : ∀ i, 0 ≤ y i) :
    (∑ i : ι, α i * y i ^ s) ^ s⁻¹ = ∑ i : ι, α i * y i ↔ ∀ i j, y i = y j := by
  have hsum_nonneg : 0 ≤ ∑ i : ι, α i * y i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hα i).le (hy i)
  have hpow_nonneg : 0 ≤ ∑ i : ι, α i * y i ^ s :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hα i).le (Real.rpow_nonneg (hy i) s)
  rw [rpow_inv_eq_iff_eq_rpow hpow_nonneg hsum_nonneg hs0, eq_comm]
  have hsc : StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ s) :=
    Real.strictConcaveOn_rpow hs0 hs1
  have hiff := hsc.map_sum_eq_iff (t := Finset.univ)
    (fun i _ ↦ hα i) hα_sum (fun i _ ↦ hy i)
  simp only [smul_eq_mul, Finset.mem_univ, forall_true_left] at hiff
  rw [hiff]
  constructor
  · intro h i j
    rw [h i, h j]
  · intro h i
    calc
      y i = (∑ j : ι, α j) * y i := by rw [hα_sum, one_mul]
      _ = ∑ j : ι, α j * y i := by rw [Finset.sum_mul]
      _ = ∑ j : ι, α j * y j := Finset.sum_congr rfl fun j _ ↦ by rw [h i j]

/-- Strict inequality between the weighted $s$-power mean ($0 < s < 1$) and the weighted
arithmetic mean whenever the weights are strictly positive and two entries differ. -/
theorem power_mean_lt_weighted_arith_of_exists_ne {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {α y : ι → ℝ} (hα : ∀ i, 0 < α i) (hα_sum : ∑ i : ι, α i = 1) (hy : ∀ i, 0 ≤ y i)
    (hne : ∃ i j, y i ≠ y j) :
    (∑ i : ι, α i * y i ^ s) ^ s⁻¹ < ∑ i : ι, α i * y i := by
  refine lt_of_le_of_ne
    (power_mean_le_weighted_arith hs0 hs1 (fun i ↦ (hα i).le) hα_sum hy) ?_
  rw [ne_eq, power_mean_eq_weighted_arith_iff hs0 hs1 hα hα_sum hy]
  push Not
  exact hne

/-- Combined weighted geometric-mean, $s$-power-mean, and arithmetic-mean chain for $0 < s < 1$. -/
theorem weighted_geom_le_power_mean_le_arith {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {α y : ι → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hα_sum : ∑ i : ι, α i = 1) (hy : ∀ i, 0 ≤ y i) :
    ∏ i : ι, y i ^ α i ≤ (∑ i : ι, α i * y i ^ s) ^ s⁻¹ ∧
      (∑ i : ι, α i * y i ^ s) ^ s⁻¹ ≤ ∑ i : ι, α i * y i :=
  ⟨weighted_geom_le_power_mean hs0 hα hα_sum hy,
    power_mean_le_weighted_arith hs0 hs1 hα hα_sum hy⟩

section GraphForgotten

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Lower bound $m R_g \le SO(G)$ for the Sombor index via the AM-GM inequality. -/
theorem card_mul_somborGeomMean_le_somborIndex :
    (#G.edgeFinset : ℝ) * somborGeomMean G ≤ G.somborIndex := by
  rcases G.edgeFinset.eq_empty_or_nonempty with hemp | hne
  · rw [← sum_dRadius_eq_somborIndex]
    have : IsEmpty G.edgeFinset := isEmpty_edgeFinset_of_eq_empty G hemp
    simp [hemp]
  · have : Nonempty G.edgeFinset := hne.to_subtype
    have hle : somborGeomMean G ≤ somborArithMean G := by
      rw [somborGeomMean_def, somborArithMean_def]
      exact geomMean_le_sampleMean (dRadius_nonneg G)
    calc
      (#G.edgeFinset : ℝ) * somborGeomMean G
          ≤ (#G.edgeFinset : ℝ) * somborArithMean G :=
            mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
      _ = G.somborIndex := card_mul_somborArithMean G hne

/-- Equality $m R_g = SO(G)$ holds for a graph with at least one edge if and only if all edge
degree-radii are equal. -/
theorem card_mul_somborGeomMean_eq_somborIndex_iff (hne : G.edgeFinset.Nonempty) :
    (#G.edgeFinset : ℝ) * somborGeomMean G = G.somborIndex ↔
      ∀ e₁ e₂ : G.edgeFinset, dRadius G e₁ = dRadius G e₂ := by
  have : Nonempty G.edgeFinset := hne.to_subtype
  have hm : (#G.edgeFinset : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
  rw [← card_mul_somborArithMean G hne, mul_right_inj' hm,
    somborGeomMean_def, somborArithMean_def]
  exact geomMean_eq_sampleMean_iff (dRadius_nonneg G)

/-- Upper bound $SO(G) \le \sqrt{F(G)\,m}$ relating the Sombor index and the forgotten index. -/
theorem somborIndex_le_sqrt_forgottenIndex_mul_card :
    G.somborIndex ≤ Real.sqrt (G.forgottenIndex * (#G.edgeFinset : ℝ)) := by
  rcases G.edgeFinset.eq_empty_or_nonempty with hemp | hne
  · rw [← sum_dRadius_eq_somborIndex]
    have : IsEmpty G.edgeFinset := isEmpty_edgeFinset_of_eq_empty G hemp
    simp [hemp]
  · have hm_pos : (0 : ℝ) < (#G.edgeFinset : ℝ) := Nat.cast_pos.mpr hne.card_pos
    have hcard : (Fintype.card G.edgeFinset : ℝ) = (#G.edgeFinset : ℝ) := by
      rw [Fintype.card_coe]
    have hα_nonneg : ∀ _e : G.edgeFinset, (0 : ℝ) ≤ (#G.edgeFinset : ℝ)⁻¹ :=
      fun _ ↦ inv_nonneg.mpr hm_pos.le
    have hα_sum : ∑ _e : G.edgeFinset, (#G.edgeFinset : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, mul_inv_cancel₀ hm_pos.ne']
    have hpow := power_mean_le_weighted_arith (s := (1 / 2 : ℝ))
      (y := fun e : G.edgeFinset ↦ dRadius G e ^ 2) (by norm_num) (by norm_num)
      hα_nonneg hα_sum (fun _ ↦ sq_nonneg _)
    have hhalf_inv : ((1 / 2 : ℝ))⁻¹ = (2 : ℝ) := by norm_num
    have hterm : ∀ e : G.edgeFinset, (dRadius G e ^ 2) ^ (1 / 2 : ℝ) = dRadius G e := fun e ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (dRadius_nonneg G e)]
      norm_num
    have hlhs : ∑ e : G.edgeFinset, (#G.edgeFinset : ℝ)⁻¹ * (dRadius G e ^ 2) ^ (1 / 2 : ℝ) =
        (#G.edgeFinset : ℝ)⁻¹ * G.somborIndex := by
      rw [← Finset.mul_sum, ← sum_dRadius_eq_somborIndex]
      congr 1
      exact Finset.sum_congr rfl fun e _ ↦ hterm e
    have hrhs : ∑ e : G.edgeFinset, (#G.edgeFinset : ℝ)⁻¹ * dRadius G e ^ 2 =
        (#G.edgeFinset : ℝ)⁻¹ * G.forgottenIndex := by
      rw [← Finset.mul_sum, ← sum_dRadius_sq_eq_forgottenIndex]
    rw [hhalf_inv, hlhs, hrhs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hpow
    refine Real.le_sqrt_of_sq_le ?_
    have hmul : (#G.edgeFinset : ℝ) ^ 2 * ((#G.edgeFinset : ℝ)⁻¹ * G.somborIndex) ^ 2 ≤
        (#G.edgeFinset : ℝ) ^ 2 * ((#G.edgeFinset : ℝ)⁻¹ * G.forgottenIndex) :=
      mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
    have hm_ne : (#G.edgeFinset : ℝ) ≠ 0 := hm_pos.ne'
    have h1 : (#G.edgeFinset : ℝ) ^ 2 * ((#G.edgeFinset : ℝ)⁻¹ * G.somborIndex) ^ 2 =
        G.somborIndex ^ 2 := by
      field_simp [hm_ne]
    have h2 : (#G.edgeFinset : ℝ) ^ 2 * ((#G.edgeFinset : ℝ)⁻¹ * G.forgottenIndex) =
        G.forgottenIndex * (#G.edgeFinset : ℝ) := by
      field_simp [hm_ne]
    rwa [h1, h2] at hmul

end GraphForgotten

end MeansAndForgotten

/-! ### Arithmetic-harmonic mean and Sombor index bounds -/

section HarmonicBounds

variable {ι : Type*} [Fintype ι]

private theorem geomMean_inv_eq_inv_geomMean {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    geomMean (fun i ↦ (x i)⁻¹) = (geomMean x)⁻¹ := by
  rw [geomMean_def, geomMean_def, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Real.inv_rpow (hx i).le]

private theorem harmMean_le_geomMean [Nonempty ι] {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    harmMean x ≤ geomMean x := by
  have hle : geomMean (fun i ↦ (x i)⁻¹) ≤ sampleMean (fun i ↦ (x i)⁻¹) :=
    geomMean_le_sampleMean fun i ↦ inv_nonneg.mpr (hx i).le
  rw [geomMean_inv_eq_inv_geomMean hx, sampleMean_def] at hle
  dsimp only at hle
  have hsm_eq : (∑ i : ι, (x i)⁻¹) / (Fintype.card ι : ℝ) = (harmMean x)⁻¹ := by
    rw [harmMean_def, inv_div]
  rw [hsm_eq] at hle
  have hgp : 0 < geomMean x := geomMean_pos hx
  have hhp : 0 < harmMean x := harmMean_pos hx
  exact (inv_le_inv₀ hgp hhp).mp hle

/-- The arithmetic-harmonic mean inequality `harmMean x ≤ sampleMean x` for positive reals. -/
theorem harmMean_le_sampleMean [Nonempty ι] {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    harmMean x ≤ sampleMean x :=
  le_trans (harmMean_le_geomMean hx) (geomMean_le_sampleMean fun i ↦ (hx i).le)

/-- Equality in the arithmetic-harmonic mean inequality holds if and only if all entries are
equal. -/
theorem harmMean_eq_sampleMean_iff [Nonempty ι] {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    harmMean x = sampleMean x ↔ ∀ i j, x i = x j := by
  constructor
  · intro heq
    have hge : geomMean x = sampleMean x :=
      le_antisymm (geomMean_le_sampleMean fun i ↦ (hx i).le)
        (heq ▸ harmMean_le_geomMean hx)
    exact (geomMean_eq_sampleMean_iff fun i ↦ (hx i).le).mp hge
  · intro hconst
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hfun : x = fun _ : ι ↦ x i₀ := funext fun j ↦ hconst j i₀
    rw [hfun, harmMean_const (hx i₀).ne', sampleMean_const]

section GraphHarmonic

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Lower bound $m R_h \le SO(G)$ for the Sombor index via the arithmetic-harmonic mean
inequality. -/
theorem theorem_6_1 :
    (#G.edgeFinset : ℝ) * somborHarmMean G ≤ G.somborIndex := by
  rcases G.edgeFinset.eq_empty_or_nonempty with hemp | hne
  · rw [← sum_dRadius_eq_somborIndex]
    have : IsEmpty G.edgeFinset := isEmpty_edgeFinset_of_eq_empty G hemp
    simp [hemp]
  · have : Nonempty G.edgeFinset := hne.to_subtype
    have hle : somborHarmMean G ≤ somborArithMean G := by
      rw [somborHarmMean_def, somborArithMean_def]
      exact harmMean_le_sampleMean (dRadius_pos G)
    calc
      (#G.edgeFinset : ℝ) * somborHarmMean G
          ≤ (#G.edgeFinset : ℝ) * somborArithMean G :=
            mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
      _ = G.somborIndex := card_mul_somborArithMean G hne

/-- Equality $m R_h = SO(G)$ holds for a graph with at least one edge if and only if all edge
degree-radii are equal. -/
theorem theorem_6_1_eq_iff (hne : G.edgeFinset.Nonempty) :
    (#G.edgeFinset : ℝ) * somborHarmMean G = G.somborIndex ↔
      ∀ e₁ e₂ : G.edgeFinset, dRadius G e₁ = dRadius G e₂ := by
  have : Nonempty G.edgeFinset := hne.to_subtype
  have hm : (#G.edgeFinset : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
  rw [← card_mul_somborArithMean G hne, mul_right_inj' hm,
    somborHarmMean_def, somborArithMean_def]
  exact harmMean_eq_sampleMean_iff (dRadius_pos G)

end GraphHarmonic

end HarmonicBounds

/-! ### Product of Sombor indices of two graphs -/

section ProductBounds

private theorem sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  calc
    ∑ i ∈ s, f i ^ 2 = ∑ i ∈ s, f i * f i := by simp only [sq]
    _ ≤ ∑ i ∈ s, f i * ∑ j ∈ s, f j :=
        Finset.sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_left (Finset.single_le_sum hf hi) (hf i hi)
    _ = (∑ i ∈ s, f i) * (∑ j ∈ s, f j) := by rw [← Finset.sum_mul]
    _ = (∑ i ∈ s, f i) ^ 2 := by rw [sq]

/-- Cauchy-Schwarz inequality for finite sums of real numbers. -/
theorem sq_sum_mul_le_sum_sq_mul_sum_sq {ι : Type*} (s : Finset ι) (x y : ι → ℝ) :
    (∑ i ∈ s, x i * y i) ^ 2 ≤ (∑ i ∈ s, x i ^ 2) * (∑ i ∈ s, y i ^ 2) :=
  Finset.sum_mul_sq_le_sq_mul_sq s x y

/-- Chebyshev's sum inequality for two monotone real sequences indexed by `Fin m`. -/
theorem sum_mul_sum_le_card_mul_sum_mul {m : ℕ} {x y : Fin m → ℝ}
    (hx : Monotone x) (hy : Monotone y) :
    (∑ i : Fin m, x i) * (∑ i : Fin m, y i) ≤ (m : ℝ) * ∑ i : Fin m, x i * y i := by
  have h := (hx.monovary hy).sum_mul_sum_le_card_mul_sum
  simpa [Fintype.card_fin] using h

/-- Chebyshev's sum inequality for two antitone real sequences indexed by `Fin m`. -/
theorem sum_mul_sum_le_card_mul_sum_mul_of_antitone {m : ℕ} {x y : Fin m → ℝ}
    (hx : Antitone x) (hy : Antitone y) :
    (∑ i : Fin m, x i) * (∑ i : Fin m, y i) ≤ (m : ℝ) * ∑ i : Fin m, x i * y i := by
  have h := (hx.monovary hy).sum_mul_sum_le_card_mul_sum
  simpa [Fintype.card_fin] using h

/-- Two-sided bound for the product `G₁.somborIndex * G₂.somborIndex` of two graphs with the same
number of edges, ordered with non-increasing degree-radii. -/
theorem theorem_7_1 {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {m : ℕ} (e₁ : Fin m ≃ G₁.edgeFinset) (e₂ : Fin m ≃ G₂.edgeFinset)
    (h₁ : Antitone (dRadius G₁ ∘ e₁)) (h₂ : Antitone (dRadius G₂ ∘ e₂)) :
    (∑ i : Fin m, dRadius G₁ (e₁ i) * dRadius G₂ (e₂ i) ≤ G₁.somborIndex * G₂.somborIndex) ∧
      (G₁.somborIndex * G₂.somborIndex ≤
        (m : ℝ) * ∑ i : Fin m, dRadius G₁ (e₁ i) * dRadius G₂ (e₂ i)) := by
  have hSO₁ : ∑ i : Fin m, dRadius G₁ (e₁ i) = G₁.somborIndex := by
    rw [← sum_dRadius_eq_somborIndex G₁]
    exact Fintype.sum_equiv e₁ (fun i ↦ dRadius G₁ (e₁ i)) (dRadius G₁) fun _ ↦ rfl
  have hSO₂ : ∑ i : Fin m, dRadius G₂ (e₂ i) = G₂.somborIndex := by
    rw [← sum_dRadius_eq_somborIndex G₂]
    exact Fintype.sum_equiv e₂ (fun i ↦ dRadius G₂ (e₂ i)) (dRadius G₂) fun _ ↦ rfl
  constructor
  · let a : Fin m → ℝ := fun i ↦ Real.sqrt (dRadius G₁ (e₁ i))
    let b : Fin m → ℝ := fun i ↦ Real.sqrt (dRadius G₂ (e₂ i))
    have ha_sq : ∀ i : Fin m, a i ^ 2 = dRadius G₁ (e₁ i) :=
      fun i ↦ Real.sq_sqrt (dRadius_nonneg G₁ (e₁ i))
    have hb_sq : ∀ i : Fin m, b i ^ 2 = dRadius G₂ (e₂ i) :=
      fun i ↦ Real.sq_sqrt (dRadius_nonneg G₂ (e₂ i))
    have hab_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 ≤ a i * b i :=
      fun i _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    calc
      ∑ i : Fin m, dRadius G₁ (e₁ i) * dRadius G₂ (e₂ i)
          = ∑ i : Fin m, (a i * b i) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [mul_pow, ha_sq i, hb_sq i]
      _ ≤ (∑ i : Fin m, a i * b i) ^ 2 := sum_sq_le_sq_sum_of_nonneg Finset.univ hab_nonneg
      _ ≤ (∑ i : Fin m, a i ^ 2) * (∑ i : Fin m, b i ^ 2) :=
          sq_sum_mul_le_sum_sq_mul_sum_sq Finset.univ a b
      _ = (∑ i : Fin m, dRadius G₁ (e₁ i)) * (∑ i : Fin m, dRadius G₂ (e₂ i)) := by
          simp only [ha_sq, hb_sq]
      _ = G₁.somborIndex * G₂.somborIndex := by rw [hSO₁, hSO₂]
  · rw [← hSO₁, ← hSO₂]
    exact sum_mul_sum_le_card_mul_sum_mul_of_antitone h₁ h₂

/-- Two-sided product bound for the Sombor indices of two graphs with strictly decreasing edge
degree-radii. -/
theorem theorem_7_1_of_strictAnti {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {m : ℕ} (e₁ : Fin m ≃ G₁.edgeFinset) (e₂ : Fin m ≃ G₂.edgeFinset)
    (h₁ : StrictAnti (dRadius G₁ ∘ e₁)) (h₂ : StrictAnti (dRadius G₂ ∘ e₂)) :
    (∑ i : Fin m, dRadius G₁ (e₁ i) * dRadius G₂ (e₂ i) ≤ G₁.somborIndex * G₂.somborIndex) ∧
      (G₁.somborIndex * G₂.somborIndex ≤
        (m : ℝ) * ∑ i : Fin m, dRadius G₁ (e₁ i) * dRadius G₂ (e₂ i)) :=
  theorem_7_1 G₁ G₂ e₁ e₂ h₁.antitone h₂.antitone

end ProductBounds

end Papers.arxiv_2409_07099

end
