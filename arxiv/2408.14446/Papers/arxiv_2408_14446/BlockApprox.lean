module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vadim Gorin, Richard Kenyon, "Six-vertex
   model with rare corners and random restricted permutations", arXiv:2408.14446,
   https://arxiv.org/abs/2408.14446. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14446.Energy

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Piecewise-Bilinear Block Height Functions, Entropy, and Jensen Discretization

This module develops in Lean with standard axioms the piecewise-bilinear block height functions
`blockHeightFun x y B` associated to `blockMeasure x y B` on arbitrary partitions `(x, y)` of
`[0, 1]²`, establishing:

1. **Grid-vertex evaluation and uniform `L^∞` approximation**: `blockMeasure_cellIcc`,
   `blockHeightFun_grid_vertex`, and `dist_le_of_grid_vertex_bound`.
2. **Exact `r = 0` entropy formula and Jensen cell-averaging inequality**:
   `permutonEnergy_zero_blockHeightFun`, `permutonEnergy_zero_le_discretized_blockHeightFun`, and
   `exists_gt_bot_permutonEnergy_of_isNonDegenerate`.

These tools underpin both the Section 3.2 large deviation principle (`LargeDeviation.lean`) and the
Section 4.3 `r = 0` Sinkhorn maximizer characterization (`AlgebraicReduction.lean`).

## Main declarations

* `Papers.arxiv_2408_14446.blockHeightFun`, `Papers.arxiv_2408_14446.blockMeasure_cellIcc`,
  `Papers.arxiv_2408_14446.blockHeightFun_grid_vertex`,
  `Papers.arxiv_2408_14446.dist_le_of_grid_vertex_bound`: piecewise-bilinear height functions and
  quantitative uniform approximation from grid vertices.
* `Papers.arxiv_2408_14446.permutonEnergy_zero_blockHeightFun`,
  `Papers.arxiv_2408_14446.permutonEnergy_zero_le_discretized_blockHeightFun`,
  `Papers.arxiv_2408_14446.exists_gt_bot_permutonEnergy_of_isNonDegenerate`: exact discrete
  entropy evaluation, Jensen cell discretization, and finite-energy witness from non-degeneracy.

## Source correspondence

Corresponds to `6v_perm4.tex` (`arXiv:2408.14446v2`):
* `\label{Definition_non_degenerate}`, `\label{eq_energy}`: `blockHeightFun`,
  `permutonEnergy_zero_blockHeightFun`, `permutonEnergy_zero_le_discretized_blockHeightFun`,
  `exists_gt_bot_permutonEnergy_of_isNonDegenerate`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function InformationTheory Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2408_14446

/-- Closed grid cells `cellIcc x y u v` are Borel measurable. -/
theorem measurableSet_cellIcc {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l)
    (u : Fin k) (v : Fin l) : MeasurableSet (cellIcc x y u v) := by
  rw [cellIcc_def]
  exact measurableSet_Icc.prod measurableSet_Icc

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, ih]

/-- Normalized height function associated to `blockMeasure x y B` for a nonnegative `k × l` matrix
`B` with row sums `x.step` and column sums `y.step`. -/
def blockHeightFun {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l) (B : Matrix (Fin k) (Fin l) ℝ)
    (hB0 : ∀ u v, 0 ≤ B u v) (hrow : ∀ u, ∑ v, B u v = x.step u)
    (hcol : ∀ v, ∑ u, B u v = y.step v) : HeightFun :=
  HeightFun.equivPermuton.symm ⟨blockMeasure x y B, isPermuton_blockMeasure x y hB0 hrow hcol⟩

/-- Definitional unfolding of `blockHeightFun`. -/
theorem blockHeightFun_def {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l)
    (B : Matrix (Fin k) (Fin l) ℝ) (hB0 : ∀ u v, 0 ≤ B u v)
    (hrow : ∀ u, ∑ v, B u v = x.step u) (hcol : ∀ v, ∑ u, B u v = y.step v) :
    blockHeightFun x y B hB0 hrow hcol =
      HeightFun.equivPermuton.symm ⟨blockMeasure x y B,
        isPermuton_blockMeasure x y hB0 hrow hcol⟩ := rfl

@[simp]
theorem toMeasure_blockHeightFun {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l)
    (B : Matrix (Fin k) (Fin l) ℝ) (hB0 : ∀ u v, 0 ≤ B u v)
    (hrow : ∀ u, ∑ v, B u v = x.step u) (hcol : ∀ v, ∑ u, B u v = y.step v) :
    (blockHeightFun x y B hB0 hrow hcol).toPermuton.toMeasure = blockMeasure x y B := by
  rw [blockHeightFun_def, HeightFun.toPermuton_equivPermuton_symm]

private lemma volume_Icc_inter_Icc_grid_disjoint {k : ℕ} (x : UnitGrid k) {u₁ u₂ : Fin k}
    (hne : u₁ ≠ u₂) :
    volume (Set.Icc (x u₁.castSucc) (x u₁.succ) ∩ Set.Icc (x u₂.castSucc) (x u₂.succ)) = 0 := by
  rw [Set.Icc_inter_Icc, Real.volume_Icc, ENNReal.ofReal_eq_zero, sub_nonpos]
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (min_le_left _ _).trans
      ((x.monotone (Fin.succ_le_castSucc_iff.mpr hlt)).trans (le_max_right _ _))
  · exact (min_le_right _ _).trans
      ((x.monotone (Fin.succ_le_castSucc_iff.mpr hlt)).trans (le_max_left _ _))

/-- Evaluation of `blockMeasure x y B` on any single grid cell `cellIcc x y u v`. -/
theorem blockMeasure_cellIcc {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l)
    {B : Matrix (Fin k) (Fin l) ℝ} (hB0 : ∀ u v, 0 ≤ B u v) (u : Fin k) (v : Fin l) :
    blockMeasure x y B (cellIcc x y u v) = ENNReal.ofReal (B u v) := by
  rw [blockMeasure_def]
  simp only [finset_sum_measure_apply, smul_apply, smul_eq_mul]
  have hterm : ∀ u' v',
      ENNReal.ofReal (B u' v' / (x.step u' * y.step v')) *
        (volume.restrict (cellIcc x y u' v')) (cellIcc x y u v) =
      if u' = u ∧ v' = v then ENNReal.ofReal (B u v) else 0 := fun u' v' ↦ by
    rw [Measure.restrict_apply (measurableSet_cellIcc x y u v)]
    by_cases huv : u' = u ∧ v' = v
    · rcases huv with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, Set.inter_self, cellIcc_def, Measure.volume_eq_prod,
        Measure.prod_prod, Real.volume_Icc, ← UnitGrid.step_def]
      have hxy : 0 < x.step u' * y.step v' := mul_pos (x.step_pos u') (y.step_pos v')
      rw [← ENNReal.ofReal_mul (x.step_pos u').le,
        ← ENNReal.ofReal_mul (div_nonneg (hB0 u' v') hxy.le), div_mul_cancel₀ _ hxy.ne']
    · simp only [huv, ↓reduceIte]
      rw [Set.inter_comm, cellIcc_def, cellIcc_def, Set.prod_inter_prod, Measure.volume_eq_prod,
        Measure.prod_prod]
      by_cases hu : u' = u
      · subst hu
        have hv : v' ≠ v := fun h ↦ huv ⟨rfl, h⟩
        rw [volume_Icc_inter_Icc_grid_disjoint y hv, mul_zero, mul_zero]
      · rw [volume_Icc_inter_Icc_grid_disjoint x hu, zero_mul, mul_zero]
  simp_rw [hterm, ite_and]
  simp

/-- Grid-vertex evaluation of `blockHeightFun x y B`: at `(x p, y q)`, its value equals
`∑_{u : p ≤ u} ∑_{v : v < q} B u v`. -/
theorem blockHeightFun_grid_vertex {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l)
    (B : Matrix (Fin k) (Fin l) ℝ) (hB0 : ∀ u v, 0 ≤ B u v)
    (hrow : ∀ u, ∑ v, B u v = x.step u) (hcol : ∀ v, ∑ u, B u v = y.step v)
    (p : Fin (k + 1)) (q : Fin (l + 1)) :
    blockHeightFun x y B hB0 hrow hcol (x p) (y q) =
      ∑ u : Fin k, ∑ v : Fin l, if p.val ≤ u.val ∧ v.val < q.val then B u v else 0 := by
  rw [← (blockHeightFun x y B hB0 hrow hcol).measureReal_Icc_one_prod_zero_toPermuton
      (x.mem_Icc_zero_one p) (y.mem_Icc_zero_one q), toMeasure_blockHeightFun]
  have hval : blockMeasure x y B (Set.Icc (x p) 1 ×ˢ Set.Icc 0 (y q)) =
      ∑ u : Fin k, ∑ v : Fin l,
        ENNReal.ofReal (if p.val ≤ u.val ∧ v.val < q.val then B u v else 0) := by
    rw [blockMeasure_def]
    simp only [finset_sum_measure_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Measure.restrict_apply (measurableSet_Icc.prod measurableSet_Icc), cellIcc_def,
      Set.prod_inter_prod, Measure.volume_eq_prod, Measure.prod_prod]
    by_cases hcond : p.val ≤ u.val ∧ v.val < q.val
    · simp only [hcond, and_self, ↓reduceIte]
      have hxu : Set.Icc (x p) 1 ∩ Set.Icc (x u.castSucc) (x u.succ) =
          Set.Icc (x u.castSucc) (x u.succ) :=
        Set.inter_eq_right.mpr (Set.Icc_subset_Icc (x.monotone (Fin.le_def.mpr hcond.1))
          (x.mem_Icc_zero_one u.succ).2)
      have hyv : Set.Icc 0 (y q) ∩ Set.Icc (y v.castSucc) (y v.succ) =
          Set.Icc (y v.castSucc) (y v.succ) :=
        Set.inter_eq_right.mpr (Set.Icc_subset_Icc (y.mem_Icc_zero_one v.castSucc).1
          (y.monotone (Fin.le_def.mpr (Nat.succ_le_of_lt hcond.2))))
      have hxy : 0 < x.step u * y.step v := mul_pos (x.step_pos u) (y.step_pos v)
      rw [hxu, hyv, Real.volume_Icc, Real.volume_Icc, ← UnitGrid.step_def, ← UnitGrid.step_def,
        ← ENNReal.ofReal_mul (x.step_pos u).le,
        ← ENNReal.ofReal_mul (div_nonneg (hB0 u v) hxy.le), div_mul_cancel₀ _ hxy.ne']
    · simp only [hcond, ↓reduceIte, ENNReal.ofReal_zero]
      by_cases hp_le : p.val ≤ u.val
      · have hq_le : q.val ≤ v.val := Nat.le_of_not_lt fun hlt ↦ hcond ⟨hp_le, hlt⟩
        have hyv0 : volume (Set.Icc 0 (y q) ∩ Set.Icc (y v.castSucc) (y v.succ)) = 0 := by
          rw [Set.Icc_inter_Icc, Real.volume_Icc, ENNReal.ofReal_eq_zero, sub_nonpos]
          exact (min_le_left _ _).trans
            ((y.monotone (Fin.le_def.mpr hq_le)).trans (le_max_right _ _))
        rw [hyv0, mul_zero, mul_zero]
      · have hu_lt : u.succ ≤ p := Fin.le_def.mpr (Nat.succ_le_of_lt (Nat.lt_of_not_ge hp_le))
        have hxu0 : volume (Set.Icc (x p) 1 ∩ Set.Icc (x u.castSucc) (x u.succ)) = 0 := by
          rw [Set.Icc_inter_Icc, Real.volume_Icc, ENNReal.ofReal_eq_zero, sub_nonpos]
          exact (min_le_right _ _).trans ((x.monotone hu_lt).trans (le_max_left _ _))
        rw [hxu0, zero_mul, mul_zero]
  rw [measureReal_def, hval]
  have hfin_u : ∀ u ∈ (Finset.univ : Finset (Fin k)),
      (∑ v : Fin l, ENNReal.ofReal (if p.val ≤ u.val ∧ v.val < q.val then B u v else 0)) ≠ ⊤ :=
    fun _ _ ↦ ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_sum hfin_u]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [ENNReal.toReal_sum fun _ _ ↦ ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs
  · exact ENNReal.toReal_ofReal (hB0 u v)
  · simp

/-- Uniform `L^∞` bound between two `HeightFun`s from pointwise bounds at the vertices of `(x, y)`:
if `|h₁ (x p) (y q) - h₂ (x p) (y q)| ≤ ε` at all grid vertices and grid steps are `≤ δ`, then
`dist h₁ h₂ ≤ ε + 4 * δ`. -/
theorem dist_le_of_grid_vertex_bound {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l)
    {h₁ h₂ : HeightFun} {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hx_step : ∀ u : Fin k, x.step u ≤ δ) (hy_step : ∀ v : Fin l, y.step v ≤ δ)
    (hvert : ∀ (p : Fin (k + 1)) (q : Fin (l + 1)), |h₁ (x p) (y q) - h₂ (x p) (y q)| ≤ ε) :
    dist h₁ h₂ ≤ ε + 4 * δ := by
  have hex_near : ∀ {m : ℕ} (z : UnitGrid m), (∀ w : Fin m, z.step w ≤ δ) →
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ p : Fin (m + 1), |s - z p| ≤ δ := by
    intro m z hz s hs
    by_cases hs1 : s = 1
    · exact ⟨Fin.last m, by rw [hs1, z.apply_last, sub_self, abs_zero]; exact hδ⟩
    · have hs_lt1 : s < 1 := lt_of_le_of_ne hs.2 hs1
      let u := z.rightCellIdx s hs.1 hs_lt1
      obtain ⟨hu1, hu2⟩ := z.mem_rightCellIdx hs.1 hs_lt1
      refine ⟨u.castSucc, ?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hu1)]
      exact (sub_le_sub_right hu2.le _).trans (hz u)
  rw [HeightFun.dist_le_iff (by linarith)]
  intro s hs t ht
  obtain ⟨p, hp⟩ := hex_near x hx_step s hs
  obtain ⟨q, hq⟩ := hex_near y hy_step t ht
  have h1 := h₁.abs_sub_le_add s (x p) t (y q)
  have h2 := h₂.abs_sub_le_add (x p) s (y q) t
  rw [abs_sub_comm (x p) s, abs_sub_comm (y q) t] at h2
  have hv := hvert p q
  have habs2 := abs_add_le (h₁ s t - h₁ (x p) (y q)) (h₁ (x p) (y q) - h₂ (x p) (y q))
  have hdecomp : h₁ s t - h₂ s t =
      (h₁ s t - h₁ (x p) (y q)) + (h₁ (x p) (y q) - h₂ (x p) (y q)) +
        (h₂ (x p) (y q) - h₂ s t) := by ring
  rw [hdecomp]
  calc |(h₁ s t - h₁ (x p) (y q)) + (h₁ (x p) (y q) - h₂ (x p) (y q)) +
          (h₂ (x p) (y q) - h₂ s t)|
      ≤ |(h₁ s t - h₁ (x p) (y q)) + (h₁ (x p) (y q) - h₂ (x p) (y q))| +
          |h₂ (x p) (y q) - h₂ s t| := abs_add_le _ _
    _ ≤ |h₁ s t - h₁ (x p) (y q)| + |h₁ (x p) (y q) - h₂ (x p) (y q)| +
          |h₂ (x p) (y q) - h₂ s t| := by linarith
    _ ≤ (|s - x p| + |t - y q|) + ε + (|s - x p| + |t - y q|) := by linarith
    _ ≤ ε + 4 * δ := by linarith

private lemma indep_eq_volume_restrict_square :
    Permuton.indep.toMeasure = volume.restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
  rw [Permuton.indep_def, unitUniformMeasure_def, Measure.prod_restrict, ← Measure.volume_eq_prod]

/-- Pairwise a.e.-disjointness of `cellIcc x y` with respect to any measure whose marginals are
uniform on `[0, 1]` (or directly `Permuton.indep.toMeasure`). -/
theorem ae_disjoint_cellIcc {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l) :
    Pairwise fun p₁ p₂ : Fin k × Fin l ↦
      AEDisjoint Permuton.indep.toMeasure (cellIcc x y p₁.1 p₁.2) (cellIcc x y p₂.1 p₂.2) := by
  intro p₁ p₂ hne
  have hvol0 : volume (cellIcc x y p₁.1 p₁.2 ∩ cellIcc x y p₂.1 p₂.2) = 0 := by
    rw [cellIcc_def, cellIcc_def, Set.prod_inter_prod, Measure.volume_eq_prod, Measure.prod_prod]
    by_cases hu : p₁.1 = p₂.1
    · have hv : p₁.2 ≠ p₂.2 := fun h ↦ hne (Prod.ext hu h)
      rw [volume_Icc_inter_Icc_grid_disjoint y hv, mul_zero]
    · rw [volume_Icc_inter_Icc_grid_disjoint x hu, zero_mul]
  change Permuton.indep.toMeasure (cellIcc x y p₁.1 p₁.2 ∩ cellIcc x y p₂.1 p₂.2) = 0
  rw [indep_eq_volume_restrict_square,
    Measure.restrict_apply ((measurableSet_cellIcc x y p₁.1 p₁.2).inter
      (measurableSet_cellIcc x y p₂.1 p₂.2))]
  exact measure_mono_null Set.inter_subset_left hvol0

private lemma iUnion_cellIcc_eq_square {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l) :
    (⋃ p : Fin k × Fin l, cellIcc x y p.1 p.2) = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  have h1d : ∀ {m : ℕ} (z : UnitGrid m),
      (⋃ u : Fin m, Set.Icc (z u.castSucc) (z u.succ)) = Set.Icc (0 : ℝ) 1 := by
    intro m z
    ext s; simp only [Set.mem_iUnion, Set.mem_Icc]
    refine ⟨fun ⟨u, h1, h2⟩ ↦ ⟨(z.mem_Icc_zero_one u.castSucc).1.trans h1,
      h2.trans (z.mem_Icc_zero_one u.succ).2⟩, fun hs ↦ ?_⟩
    by_cases hs1 : s = 1
    · have hm : 0 < m := z.pos_len
      let u : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
      have hsucc : u.succ = Fin.last m := Fin.ext (Nat.sub_add_cancel hm)
      exact ⟨u, hs1 ▸ (z.mem_Icc_zero_one u.castSucc).2, by rw [hs1, hsucc, z.apply_last]⟩
    · let u := z.rightCellIdx s hs.1 (lt_of_le_of_ne hs.2 hs1)
      obtain ⟨hu1, hu2⟩ := z.mem_rightCellIdx hs.1 (lt_of_le_of_ne hs.2 hs1)
      exact ⟨u, hu1, hu2.le⟩
  have hprod : Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 =
      (⋃ u : Fin k, Set.Icc (x u.castSucc) (x u.succ)) ×ˢ
        (⋃ v : Fin l, Set.Icc (y v.castSucc) (y v.succ)) := by
    rw [h1d x, h1d y]
  rw [hprod]
  ext ⟨s, t⟩
  simp only [Set.mem_iUnion, Prod.exists, cellIcc_def, Set.mem_prod]
  exact ⟨fun ⟨u, v, hu, hv⟩ ↦ ⟨⟨u, hu⟩, ⟨v, hv⟩⟩, fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ↦ ⟨u, v, hu, hv⟩⟩

private lemma cellIcc_subset_square {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l)
    (u : Fin k) (v : Fin l) :
    cellIcc x y u v ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
  fun _ hz ↦ iUnion_cellIcc_eq_square x y ▸ Set.mem_iUnion.mpr ⟨(u, v), hz⟩

private lemma pairwise_disjoint_cellIoo {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l) :
    Pairwise fun p₁ p₂ : Fin k × Fin l ↦
      Disjoint (cellIoo x y p₁.1 p₁.2) (cellIoo x y p₂.1 p₂.2) := fun p₁ p₂ hne ↦ by
  dsimp only
  rw [Set.disjoint_left, cellIoo_def, cellIoo_def]
  intro z hz1 hz2
  by_cases hu : p₁.1 = p₂.1
  · have hv : p₁.2 ≠ p₂.2 := fun h ↦ hne (Prod.ext hu h)
    rcases lt_or_gt_of_ne hv with hlt | hlt
    · exact lt_irrefl z.2 ((hz1.2.2.trans_le
        (y.monotone (Fin.succ_le_castSucc_iff.mpr hlt))).trans hz2.2.1)
    · exact lt_irrefl z.2 ((hz2.2.2.trans_le
        (y.monotone (Fin.succ_le_castSucc_iff.mpr hlt))).trans hz1.2.1)
  · rcases lt_or_gt_of_ne hu with hlt | hlt
    · exact lt_irrefl z.1 ((hz1.1.2.trans_le
        (x.monotone (Fin.succ_le_castSucc_iff.mpr hlt))).trans hz2.1.1)
    · exact lt_irrefl z.1 ((hz2.1.2.trans_le
        (x.monotone (Fin.succ_le_castSucc_iff.mpr hlt))).trans hz1.1.1)

private lemma cellIoo_ae_eq_cellIcc {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l)
    (u : Fin k) (v : Fin l) :
    (cellIoo x y u v : Set (ℝ × ℝ)) =ᵐ[volume] cellIcc x y u v := by
  rw [ae_eq_set]
  have hsub := cellIoo_subset_cellIcc x y u v
  refine ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty], ?_⟩
  have hfin : volume (cellIoo x y u v) ≠ ⊤ := by
    rw [cellIoo_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  rw [measure_sdiff hsub (isOpen_cellIoo x y u v).measurableSet.nullMeasurableSet
    hfin, cellIcc_def, cellIoo_def, Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod,
    Real.volume_Icc, Real.volume_Icc, Real.volume_Ioo, Real.volume_Ioo, tsub_self]

private lemma indep_withDensity_blockDensity {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l)
    {B : Matrix (Fin k) (Fin l) ℝ} (_hB0 : ∀ u v, 0 ≤ B u v) :
    blockMeasure x y B = Permuton.indep.toMeasure.withDensity (fun p ↦ ENNReal.ofReal
      (∑ u : Fin k, ∑ v : Fin l,
        (cellIoo x y u v).indicator (fun _ ↦ B u v / (x.step u * y.step v)) p)) := by
  classical
  let g : ℝ × ℝ → ℝ := fun p ↦ ∑ u : Fin k, ∑ v : Fin l,
    (cellIoo x y u v).indicator (fun _ ↦ B u v / (x.step u * y.step v)) p
  have hdisj_oo := pairwise_disjoint_cellIoo x y
  have hcompl_null : volume ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) \
      ⋃ p : Fin k × Fin l, cellIoo x y p.1 p.2) = 0 := by
    rw [← iUnion_cellIcc_eq_square x y]
    refine measure_mono_null (fun z hz ↦ ?_)
      (measure_iUnion_null fun p : Fin k × Fin l ↦
        (ae_eq_set.mp (cellIoo_ae_eq_cellIcc x y p.1 p.2)).2)
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hz.1
    exact Set.mem_iUnion.mpr ⟨p, hp, fun hoo ↦ hz.2 (Set.mem_iUnion.mpr ⟨p, hoo⟩)⟩
  ext S hS
  rw [withDensity_apply _ hS, indep_eq_volume_restrict_square, Measure.restrict_restrict hS]
  set Sq := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  set U := ⋃ p : Fin k × Fin l, cellIoo x y p.1 p.2
  have hU_sub : U ⊆ Sq := iUnion_subset fun p ↦
    (cellIoo_subset_cellIcc x y p.1 p.2).trans (cellIcc_subset_square x y p.1 p.2)
  have hae_set : (S ∩ Sq : Set (ℝ × ℝ)) =ᵐ[volume] S ∩ U := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null ?_ hcompl_null, measure_mono_null ?_ measure_empty⟩
    · intro z hz
      exact ⟨hz.1.2, fun h ↦ hz.2 ⟨hz.1.1, h⟩⟩
    · intro z hz
      exact hz.2 ⟨hz.1.1, hU_sub hz.1.2⟩
  rw [Measure.restrict_congr_set hae_set]
  have hinter_union : S ∩ U = ⋃ p : Fin k × Fin l, (S ∩ cellIoo x y p.1 p.2) :=
    Set.inter_iUnion S _
  rw [hinter_union,
    lintegral_iUnion
      (fun p ↦ hS.inter (isOpen_cellIoo x y p.1 p.2).measurableSet)
      (fun p₁ p₂ hne ↦ (hdisj_oo hne).mono inf_le_right inf_le_right),
    tsum_fintype,
    Fintype.sum_prod_type' (fun u v ↦ ∫⁻ a in S ∩ cellIoo x y u v, ENNReal.ofReal (g a)),
    blockMeasure_def]
  simp only [finset_sum_measure_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  have hg_on : ∀ z ∈ S ∩ cellIoo x y u v,
      ENNReal.ofReal (g z) = ENNReal.ofReal (B u v / (x.step u * y.step v)) := fun z ⟨_, hz⟩ ↦ by
    congr 1
    dsimp [g]
    rw [← Fintype.sum_prod_type']
    have huniq : ∀ p : Fin k × Fin l,
        (cellIoo x y p.1 p.2).indicator (fun _ ↦ B p.1 p.2 / (x.step p.1 * y.step p.2)) z =
        if p = (u, v) then B u v / (x.step u * y.step v) else 0 := fun p ↦ by
      rw [Set.indicator_apply]
      by_cases hp : p = (u, v)
      · subst hp; simp [hz]
      · have hnot : z ∉ cellIoo x y p.1 p.2 :=
          fun hm ↦ Set.disjoint_left.mp (hdisj_oo hp) hm hz
        simp [hp, hnot]
    simp_rw [huniq]; simp
  rw [setLIntegral_congr_fun (hS.inter (isOpen_cellIoo x y u v).measurableSet)
      hg_on, lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  have hvol_eq : volume (S ∩ cellIoo x y u v) = volume (S ∩ cellIcc x y u v) := by
    refine measure_congr ?_
    rw [ae_eq_set]
    refine ⟨?_, measure_mono_null ?_ (ae_eq_set.mp (cellIoo_ae_eq_cellIcc x y u v)).2⟩
    · rw [Set.sdiff_eq_empty.mpr (Set.inter_subset_inter_right S (cellIoo_subset_cellIcc x y u v)),
        measure_empty]
    · intro z hz
      exact ⟨hz.1.2, fun hoo ↦ hz.2 ⟨hz.1.1, hoo⟩⟩
  rw [hvol_eq, Measure.restrict_apply hS]

/-- Exact formula for `permutonEnergy 0 (blockHeightFun x y B ...)` on any grid `(x, y)` and
marginal-compatible nonnegative matrix `B`:
`permutonEnergy 0 h_B = (- ∑ u, ∑ v, B u v * log (B u v / (x.step u * y.step v)))`. -/
theorem permutonEnergy_zero_blockHeightFun {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l)
    (B : Matrix (Fin k) (Fin l) ℝ) (hB0 : ∀ u v, 0 ≤ B u v)
    (hrow : ∀ u, ∑ v, B u v = x.step u) (hcol : ∀ v, ∑ u, B u v = y.step v) :
    permutonEnergy 0 (blockHeightFun x y B hB0 hrow hcol) =
      ((-(∑ u : Fin k, ∑ v : Fin l,
        B u v * Real.log (B u v / (x.step u * y.step v))) : ℝ) : EReal) := by
  classical
  let g : ℝ × ℝ → ℝ := fun p ↦ ∑ u : Fin k, ∑ v : Fin l,
    (cellIoo x y u v).indicator (fun _ ↦ B u v / (x.step u * y.step v)) p
  have hg_meas : Measurable g :=
    Finset.measurable_sum _ fun u _ ↦ Finset.measurable_sum _ fun v _ ↦
      measurable_const.indicator (isOpen_cellIoo x y u v).measurableSet
  have hg_nonneg : ∀ p, 0 ≤ g p := fun p ↦
    Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ by
      rw [Set.indicator_apply]
      split_ifs
      · exact div_nonneg (hB0 u v) (mul_pos (x.step_pos u) (y.step_pos v)).le
      · exact le_rfl
  have hdens : (blockHeightFun x y B hB0 hrow hcol).toPermuton.toMeasure =
      Permuton.indep.toMeasure.withDensity (fun p ↦ ENNReal.ofReal (g p)) := by
    rw [toMeasure_blockHeightFun]; exact indep_withDensity_blockDensity x y hB0
  let M : ℝ := ∑ u : Fin k, ∑ v : Fin l, |B u v / (x.step u * y.step v) *
    Real.log (B u v / (x.step u * y.step v))|
  have hdisj_oo := pairwise_disjoint_cellIoo x y
  have hg_log_sum : ∀ p : ℝ × ℝ, g p * Real.log (g p) =
      ∑ u : Fin k, ∑ v : Fin l, (cellIoo x y u v).indicator (fun _ ↦
        (B u v / (x.step u * y.step v)) * Real.log (B u v / (x.step u * y.step v))) p := by
    intro p
    by_cases hex : ∃ uv : Fin k × Fin l, p ∈ cellIoo x y uv.1 uv.2
    · rcases hex with ⟨⟨u₀, v₀⟩, hp₀⟩
      have hg_eq : g p = B u₀ v₀ / (x.step u₀ * y.step v₀) := by
        dsimp [g]; rw [← Fintype.sum_prod_type']
        have h1 : ∀ q : Fin k × Fin l,
            (cellIoo x y q.1 q.2).indicator (fun _ ↦ B q.1 q.2 / (x.step q.1 * y.step q.2)) p =
            if q = (u₀, v₀) then B u₀ v₀ / (x.step u₀ * y.step v₀) else 0 := fun q ↦ by
          rw [Set.indicator_apply]
          by_cases hq : q = (u₀, v₀)
          · subst hq; simp [hp₀]
          · have hnot : p ∉ cellIoo x y q.1 q.2 :=
              fun hm ↦ Set.disjoint_left.mp (hdisj_oo hq) hm hp₀
            simp [hq, hnot]
        simp_rw [h1]; simp
      rw [hg_eq, ← Fintype.sum_prod_type']
      have h2 : ∀ q : Fin k × Fin l,
          (cellIoo x y q.1 q.2).indicator (fun _ ↦
            (B q.1 q.2 / (x.step q.1 * y.step q.2)) *
              Real.log (B q.1 q.2 / (x.step q.1 * y.step q.2))) p =
          if q = (u₀, v₀) then
            (B u₀ v₀ / (x.step u₀ * y.step v₀)) *
              Real.log (B u₀ v₀ / (x.step u₀ * y.step v₀)) else 0 := fun q ↦ by
        rw [Set.indicator_apply]
        by_cases hq : q = (u₀, v₀)
        · subst hq; simp [hp₀]
        · have hnot : p ∉ cellIoo x y q.1 q.2 := fun hm ↦ Set.disjoint_left.mp (hdisj_oo hq) hm hp₀
          simp [hq, hnot]
      simp_rw [h2]; simp
    · push Not at hex
      have hg0 : g p = 0 := Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ by
        simp [Set.indicator_of_notMem (hex (u, v))]
      rw [hg0, zero_mul]
      symm
      exact Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ by
        simp [Set.indicator_of_notMem (hex (u, v))]
  have hint : Integrable (fun p ↦ g p * Real.log (g p)) Permuton.indep.toMeasure := by
    refine Integrable.of_bound (hg_meas.mul (Real.measurable_log.comp hg_meas)).aestronglyMeasurable
      M (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, hg_log_sum p]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ ↦ ?_))
    rw [Set.indicator_apply]
    split_ifs
    · exact le_rfl
    · rw [abs_zero]; exact abs_nonneg _
  rw [permutonEnergy_eq_of_withDensity 0 _ hg_meas hg_nonneg hdens hint, zero_mul, add_zero]
  congr 1; congr 1
  have hint' : Integrable (fun p ↦ g p * Real.log (g p))
      (unitUniformMeasure.prod unitUniformMeasure) := Permuton.indep_def ▸ hint
  have h_it : (∫ b in (0 : ℝ)..1, ∫ a in (0 : ℝ)..1, g (a, b) * Real.log (g (a, b))) =
      ∫ p, g p * Real.log (g p) ∂Permuton.indep.toMeasure := by
    rw [Permuton.indep_def, integral_prod_symm _ hint']
    simp_rw [integral_unitUniformMeasure]
  rw [h_it]
  simp_rw [hg_log_sum]
  have hsum_int : ∀ (s : Finset (Fin k × Fin l)),
      Integrable (fun p ↦ ∑ uv ∈ s, (cellIoo x y uv.1 uv.2).indicator (fun _ ↦
        (B uv.1 uv.2 / (x.step uv.1 * y.step uv.2)) *
          Real.log (B uv.1 uv.2 / (x.step uv.1 * y.step uv.2))) p)
        Permuton.indep.toMeasure ∧
      (∫ p, (∑ uv ∈ s, (cellIoo x y uv.1 uv.2).indicator (fun _ ↦
        (B uv.1 uv.2 / (x.step uv.1 * y.step uv.2)) *
          Real.log (B uv.1 uv.2 / (x.step uv.1 * y.step uv.2))) p)
        ∂Permuton.indep.toMeasure) =
      ∑ uv ∈ s, B uv.1 uv.2 * Real.log (B uv.1 uv.2 / (x.step uv.1 * y.step uv.2)) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert uv s huv ih =>
      set c := (B uv.1 uv.2 / (x.step uv.1 * y.step uv.2)) *
        Real.log (B uv.1 uv.2 / (x.step uv.1 * y.step uv.2))
      have hterm_int : Integrable ((cellIoo x y uv.1 uv.2).indicator (fun _ ↦ c))
          Permuton.indep.toMeasure :=
        (integrable_const c).indicator (isOpen_cellIoo x y uv.1 uv.2).measurableSet
      simp_rw [Finset.sum_insert huv]
      refine ⟨hterm_int.add ih.1, ?_⟩
      rw [integral_add hterm_int ih.1, ih.2,
        integral_indicator (isOpen_cellIoo x y uv.1 uv.2).measurableSet,
        setIntegral_const, smul_eq_mul, measureReal_def, indep_eq_volume_restrict_square,
        Measure.restrict_apply (isOpen_cellIoo x y uv.1 uv.2).measurableSet,
        Set.inter_eq_left.mpr ((cellIoo_subset_cellIcc x y uv.1 uv.2).trans
          (cellIcc_subset_square x y uv.1 uv.2)),
        cellIoo_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
        ← UnitGrid.step_def, ← UnitGrid.step_def, ← ENNReal.ofReal_mul (x.step_pos uv.1).le,
        ENNReal.toReal_ofReal (mul_pos (x.step_pos uv.1) (y.step_pos uv.2)).le]
      have hxy : x.step uv.1 * y.step uv.2 ≠ 0 :=
        (mul_pos (x.step_pos uv.1) (y.step_pos uv.2)).ne'
      dsimp [c]
      rw [← mul_assoc, mul_div_cancel₀ _ hxy]
  simp_rw [← Fintype.sum_prod_type']
  exact (hsum_int Finset.univ).2

/-- Jensen inequality for cell discretization: replacing `h₀ : HeightFun` by its cell-averaged
block height function on ANY grid `(x, y)` never decreases `permutonEnergy 0`. -/
theorem permutonEnergy_zero_le_discretized_blockHeightFun {k l : ℕ} (x : UnitGrid k)
    (y : UnitGrid l) (h₀ : HeightFun) :
    let B : Matrix (Fin k) (Fin l) ℝ :=
      Matrix.of fun u v ↦ h₀.toPermuton.toMeasure.real (cellIcc x y u v)
    ∃ (hB0 : ∀ u v, 0 ≤ B u v) (hrow : ∀ u, ∑ v, B u v = x.step u)
      (hcol : ∀ v, ∑ u, B u v = y.step v),
      permutonEnergy 0 h₀ ≤ permutonEnergy 0 (blockHeightFun x y B hB0 hrow hcol) := by
  intro B
  let μ₀ := h₀.toPermuton.toMeasure
  have hB0 : ∀ u v, 0 ≤ B u v := fun u v ↦ measureReal_nonneg
  have hrow : ∀ u, ∑ v, B u v = x.step u := fun u ↦ by
    have hunion : (⋃ v : Fin l, cellIcc x y u v) =
        Set.Icc (x u.castSucc) (x u.succ) ×ˢ Set.Icc (0 : ℝ) 1 := by
      ext ⟨s, t⟩
      simp only [Set.mem_iUnion, cellIcc_def, Set.mem_prod]
      refine ⟨fun ⟨v, hs, ht⟩ ↦ ⟨hs, (y.mem_Icc_zero_one v.castSucc).1.trans ht.1,
        ht.2.trans (y.mem_Icc_zero_one v.succ).2⟩, fun ⟨hs, ht⟩ ↦ ?_⟩
      by_cases ht1 : t = 1
      · let v : Fin l := ⟨l - 1, Nat.sub_lt y.pos_len zero_lt_one⟩
        have hsucc : v.succ = Fin.last l := Fin.ext (Nat.sub_add_cancel y.pos_len)
        exact ⟨v, hs, ht1 ▸ (y.mem_Icc_zero_one v.castSucc).2, by rw [ht1, hsucc, y.apply_last]⟩
      · let v := y.rightCellIdx t ht.1 (lt_of_le_of_ne ht.2 ht1)
        obtain ⟨hv1, hv2⟩ := y.mem_rightCellIdx ht.1 (lt_of_le_of_ne ht.2 ht1)
        exact ⟨v, hs, hv1, hv2.le⟩
    have hdisj : Pairwise fun v₁ v₂ : Fin l ↦ AEDisjoint μ₀ (cellIcc x y u v₁)
        (cellIcc x y u v₂) := fun v₁ v₂ hne ↦ by
      have hsub : cellIcc x y u v₁ ∩ cellIcc x y u v₂ ⊆
          Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (y v₁.castSucc) (y v₁.succ) ∩
            Set.Icc (y v₂.castSucc) (y v₂.succ)) := fun z ⟨h1, h2⟩ ↦
        ⟨⟨(x.mem_Icc_zero_one u.castSucc).1.trans h1.1.1,
          h1.1.2.trans (x.mem_Icc_zero_one u.succ).2⟩, h1.2, h2.2⟩
      refine measure_mono_null hsub ?_
      have hstrip := h₀.toPermuton.isPermuton.snd_eq
      have hpre : Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (y v₁.castSucc) (y v₁.succ) ∩
          Set.Icc (y v₂.castSucc) (y v₂.succ)) ⊆
          Prod.snd ⁻¹' (Set.Icc (y v₁.castSucc) (y v₁.succ) ∩
            Set.Icc (y v₂.castSucc) (y v₂.succ)) := fun _ hz ↦ hz.2
      refine measure_mono_null hpre ?_
      rw [← Measure.map_apply measurable_snd (measurableSet_Icc.inter measurableSet_Icc)]
      change μ₀.snd _ = 0
      rw [hstrip, unitUniformMeasure_def,
        Measure.restrict_apply (measurableSet_Icc.inter measurableSet_Icc)]
      exact measure_mono_null Set.inter_subset_left (volume_Icc_inter_Icc_grid_disjoint y hne)
    have hv := measure_iUnion₀ hdisj fun v ↦ (measurableSet_cellIcc x y u v).nullMeasurableSet
    rw [hunion, tsum_fintype] at hv
    have hreal := congrArg ENNReal.toReal hv
    rw [ENNReal.toReal_sum fun v _ ↦ measure_ne_top μ₀ _, ← measureReal_def,
      h₀.toPermuton.isPermuton.measureReal_Icc_prod_Icc_fst (x.mem_Icc_zero_one u.castSucc).1
        (x.strictMono u.castSucc_lt_succ).le (x.mem_Icc_zero_one u.succ).2] at hreal
    exact hreal.symm
  have hcol : ∀ v, ∑ u, B u v = y.step v := fun v ↦ by
    have hunion : (⋃ u : Fin k, cellIcc x y u v) =
        Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (y v.castSucc) (y v.succ) := by
      ext ⟨s, t⟩
      simp only [Set.mem_iUnion, cellIcc_def, Set.mem_prod]
      refine ⟨fun ⟨u, hs, ht⟩ ↦ ⟨⟨(x.mem_Icc_zero_one u.castSucc).1.trans hs.1,
        hs.2.trans (x.mem_Icc_zero_one u.succ).2⟩, ht⟩, fun ⟨hs, ht⟩ ↦ ?_⟩
      by_cases hs1 : s = 1
      · let u : Fin k := ⟨k - 1, Nat.sub_lt x.pos_len zero_lt_one⟩
        have hsucc : u.succ = Fin.last k := Fin.ext (Nat.sub_add_cancel x.pos_len)
        exact ⟨u, ⟨hs1 ▸ (x.mem_Icc_zero_one u.castSucc).2, by rw [hs1, hsucc, x.apply_last]⟩, ht⟩
      · let u := x.rightCellIdx s hs.1 (lt_of_le_of_ne hs.2 hs1)
        obtain ⟨hu1, hu2⟩ := x.mem_rightCellIdx hs.1 (lt_of_le_of_ne hs.2 hs1)
        exact ⟨u, ⟨hu1, hu2.le⟩, ht⟩
    have hdisj : Pairwise fun u₁ u₂ : Fin k ↦ AEDisjoint μ₀ (cellIcc x y u₁ v)
        (cellIcc x y u₂ v) := fun u₁ u₂ hne ↦ by
      have hpre : cellIcc x y u₁ v ∩ cellIcc x y u₂ v ⊆
          Prod.fst ⁻¹' (Set.Icc (x u₁.castSucc) (x u₁.succ) ∩
            Set.Icc (x u₂.castSucc) (x u₂.succ)) := fun _ ⟨h1, h2⟩ ↦ ⟨h1.1, h2.1⟩
      refine measure_mono_null hpre ?_
      rw [← Measure.map_apply measurable_fst (measurableSet_Icc.inter measurableSet_Icc)]
      change μ₀.fst _ = 0
      rw [h₀.toPermuton.isPermuton.fst_eq, unitUniformMeasure_def,
        Measure.restrict_apply (measurableSet_Icc.inter measurableSet_Icc)]
      exact measure_mono_null Set.inter_subset_left (volume_Icc_inter_Icc_grid_disjoint x hne)
    have hv := measure_iUnion₀ hdisj fun u ↦ (measurableSet_cellIcc x y u v).nullMeasurableSet
    rw [hunion, tsum_fintype] at hv
    have hreal := congrArg ENNReal.toReal hv
    rw [ENNReal.toReal_sum fun u _ ↦ measure_ne_top μ₀ _, ← measureReal_def,
      h₀.toPermuton.isPermuton.measureReal_Icc_prod_Icc_snd (y.mem_Icc_zero_one v.castSucc).1
        (y.strictMono v.castSucc_lt_succ).le (y.mem_Icc_zero_one v.succ).2] at hreal
    exact hreal.symm
  refine ⟨hB0, hrow, hcol, ?_⟩
  by_cases hbot : permutonEnergy 0 h₀ = ⊥
  · rw [hbot]; exact bot_le
  let lam2 := Permuton.indep.toMeasure
  have hkl_ne_top : klDiv μ₀ lam2 ≠ ⊤ := fun htop ↦ hbot (by
    rw [permutonEnergy_def, zero_mul, EReal.coe_zero, add_zero]
    change -(klDiv μ₀ lam2 : EReal) = ⊥
    rw [htop, EReal.coe_ennreal_top, EReal.neg_top])
  have hac : μ₀ ≪ lam2 := by
    by_contra hnac; exact hkl_ne_top (klDiv_of_not_ac hnac)
  let f : ℝ × ℝ → ℝ := fun p ↦ (μ₀.rnDeriv lam2 p).toReal
  have hf_int : Integrable f lam2 := Measure.integrable_toReal_rnDeriv
  have hkl_int : Integrable (klFun ∘ f) lam2 := by
    by_contra hnint
    have hllr : ¬ Integrable (llr μ₀ lam2) μ₀ := fun hl ↦
      hnint ((integrable_klFun_rnDeriv_iff hac).mpr hl)
    exact hkl_ne_top (klDiv_of_not_integrable hllr)
  have hcell_jensen : ∀ (u : Fin k) (v : Fin l),
      B u v * Real.log (B u v / (x.step u * y.step v)) + x.step u * y.step v - B u v ≤
        ∫ p in cellIcc x y u v, klFun (f p) ∂lam2 := fun u v ↦ by
    set C := cellIcc x y u v
    have hC_meas : MeasurableSet C := measurableSet_cellIcc x y u v
    have hlamC : lam2.real C = x.step u * y.step v := by
      dsimp only [lam2]
      rw [measureReal_def, indep_eq_volume_restrict_square, Measure.restrict_apply hC_meas,
        Set.inter_eq_left.mpr (cellIcc_subset_square x y u v), cellIcc_def,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
        ← UnitGrid.step_def, ← UnitGrid.step_def, ← ENNReal.ofReal_mul (x.step_pos u).le,
        ENNReal.toReal_ofReal (mul_pos (x.step_pos u) (y.step_pos v)).le]
    have hxy_pos : 0 < x.step u * y.step v := mul_pos (x.step_pos u) (y.step_pos v)
    have hC_ne0 : lam2 C ≠ 0 := fun h0 ↦ by
      rw [measureReal_def, h0, ENNReal.toReal_zero] at hlamC; linarith
    have hC_top : lam2 C ≠ ⊤ := measure_ne_top lam2 C
    have hint_fC : ∫ p in C, f p ∂lam2 = B u v := by
      dsimp [f, B]
      rw [Measure.setIntegral_toReal_rnDeriv hac C]
    have hj := ConvexOn.map_set_average_le convexOn_klFun continuous_klFun.continuousOn
      isClosed_Ici hC_ne0 hC_top (ae_of_all _ fun p ↦ ENNReal.toReal_nonneg)
      hf_int.integrableOn hkl_int.integrableOn
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, hlamC, hint_fC,
      inv_mul_eq_div] at hj
    have hmul := mul_le_mul_of_nonneg_left hj hxy_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hxy_pos.ne', one_mul, klFun_apply] at hmul
    set q := B u v / (x.step u * y.step v)
    have hq : (x.step u * y.step v) * q = B u v := mul_div_cancel₀ (B u v) hxy_pos.ne'
    calc B u v * Real.log q + x.step u * y.step v - B u v
        = (x.step u * y.step v) * (q * Real.log q + 1 - q) := by
          linear_combination (1 - Real.log q) * hq
      _ ≤ ∫ p in C, klFun (f p) ∂lam2 := hmul
  have hsum_cells : (∑ u : Fin k, ∑ v : Fin l, ∫ p in cellIcc x y u v, klFun (f p) ∂lam2) =
      ∫ p, klFun (f p) ∂lam2 := by
    rw [← Fintype.sum_prod_type']
    have hunion_ae : (⋃ p : Fin k × Fin l, cellIcc x y p.1 p.2 : Set (ℝ × ℝ)) =ᵐ[lam2]
        Set.univ := by
      rw [iUnion_cellIcc_eq_square x y, ae_eq_set]
      refine ⟨measure_mono_null (fun _ ⟨_, h⟩ ↦ absurd (Set.mem_univ _) h) measure_empty, ?_⟩
      rw [← Set.compl_eq_univ_sdiff]
      exact Permuton.indep.isPermuton.measure_compl_Icc_prod_Icc
    conv_rhs => rw [← Measure.restrict_univ (μ := lam2), ← Measure.restrict_congr_set hunion_ae]
    have hkl_int' : Integrable (fun p ↦ klFun (f p)) Permuton.indep.toMeasure := hkl_int
    dsimp only [lam2]
    rw [integral_iUnion_ae
        (fun p : Fin k × Fin l ↦ (measurableSet_cellIcc x y p.1 p.2).nullMeasurableSet)
        (ae_disjoint_cellIcc x y) hkl_int'.integrableOn, tsum_fintype]
  have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun u _ ↦
    Finset.sum_le_sum (s := Finset.univ) fun v _ ↦ hcell_jensen u v
  rw [hsum_cells] at hsum_le
  have hsum_B : ∑ u : Fin k, ∑ v : Fin l, B u v = 1 := by
    simp_rw [hrow]; exact x.sum_step_eq_one
  have hsum_xy : ∑ u : Fin k, ∑ v : Fin l, x.step u * y.step v = 1 := by
    simp_rw [← Finset.mul_sum, y.sum_step_eq_one, mul_one, x.sum_step_eq_one]
  have hlhs_simp : (∑ u : Fin k, ∑ v : Fin l,
      (B u v * Real.log (B u v / (x.step u * y.step v)) + x.step u * y.step v - B u v)) =
      ∑ u : Fin k, ∑ v : Fin l, B u v * Real.log (B u v / (x.step u * y.step v)) := by
    simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, hsum_xy, hsum_B]
    ring
  rw [hlhs_simp, ← toReal_klDiv_eq_integral_klFun hac] at hsum_le
  have hkl_ereal : (klDiv μ₀ lam2 : EReal) = ((klDiv μ₀ lam2).toReal : EReal) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hkl_ne_top]
    rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
  rw [permutonEnergy_zero_blockHeightFun x y B hB0 hrow hcol, permutonEnergy_def,
    zero_mul, EReal.coe_zero, add_zero]
  change -((klDiv μ₀ lam2 : EReal)) ≤ _
  rw [hkl_ereal, ← EReal.coe_neg, EReal.coe_le_coe_iff]
  linarith

/-- The cell-averaged block height function of `h₀` on any grid `(x, y)` agrees identically with
`h₀` at every vertex `(x p, y q)`. -/
theorem discretized_blockHeightFun_grid_vertex {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l)
    (h₀ : HeightFun)
    (B : Matrix (Fin k) (Fin l) ℝ)
    (hB_eq : ∀ u v, B u v = h₀.toPermuton.toMeasure.real (cellIcc x y u v))
    (hB0 : ∀ u v, 0 ≤ B u v) (hrow : ∀ u, ∑ v, B u v = x.step u)
    (hcol : ∀ v, ∑ u, B u v = y.step v)
    (p : Fin (k + 1)) (q : Fin (l + 1)) :
    blockHeightFun x y B hB0 hrow hcol (x p) (y q) = h₀ (x p) (y q) := by
  have hpref : ∀ {m : ℕ} (f : Fin (m + 1) → ℝ) (r : Fin (m + 1)),
      (∑ b : Fin m, if b.val < r.val then f b.succ - f b.castSucc else 0) = f r - f 0 := by
    intro m f r
    induction r using Fin.induction with
    | zero => simp
    | succ r₀ ih =>
      have hsplit : ∀ b : Fin m,
          (if b.val < r₀.succ.val then f b.succ - f b.castSucc else 0) =
          (if b.val < r₀.castSucc.val then f b.succ - f b.castSucc else 0) +
          (if b = r₀ then f b.succ - f b.castSucc else 0) := fun b ↦ by
        simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
        split_ifs <;> (try (exfalso; omega)) <;> ring
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, ih, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      ring
  have hsuff : ∀ {m : ℕ} (g : Fin (m + 1) → ℝ) (s : Fin (m + 1)),
      (∑ a : Fin m, if s.val ≤ a.val then g a.castSucc - g a.succ else 0) =
        g s - g (Fin.last m) := by
    intro m g s
    induction s using Fin.reverseInduction with
    | last =>
      have h0 : ∀ a ∈ (Finset.univ : Finset (Fin m)),
          (if (Fin.last m).val ≤ a.val then g a.castSucc - g a.succ else 0) = 0 := fun a _ ↦ by
        split_ifs with h
        · exfalso; rw [Fin.val_last] at h; exact Nat.not_le_of_gt a.isLt h
        · rfl
      rw [Finset.sum_eq_zero h0, sub_self]
    | cast s₀ ih =>
      have hsplit : ∀ a : Fin m,
          (if s₀.castSucc.val ≤ a.val then g a.castSucc - g a.succ else 0) =
          (if a = s₀ then g a.castSucc - g a.succ else 0) +
          (if s₀.succ.val ≤ a.val then g a.castSucc - g a.succ else 0) := fun a ↦ by
        simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
        split_ifs <;> (try (exfalso; omega)) <;> ring
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, ih, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      ring
  rw [blockHeightFun_grid_vertex x y B hB0 hrow hcol p q]
  have hinner : ∀ u : Fin k,
      (∑ v : Fin l, if p.val ≤ u.val ∧ v.val < q.val then B u v else 0) =
      if p.val ≤ u.val then h₀ (x u.castSucc) (y q) - h₀ (x u.succ) (y q) else 0 := fun u ↦ by
    by_cases hpu : p.val ≤ u.val
    · simp only [hpu, true_and, ↓reduceIte]
      have hB_rect : ∀ v : Fin l, B u v =
          (h₀ (x u.castSucc) (y v.succ) - h₀ (x u.succ) (y v.succ)) -
          (h₀ (x u.castSucc) (y v.castSucc) - h₀ (x u.succ) (y v.castSucc)) := fun v ↦ by
        rw [hB_eq u v, cellIcc_def,
          h₀.measureReal_rect_toPermuton (x.mem_Icc_zero_one u.castSucc).1
            (x.strictMono u.castSucc_lt_succ).le (x.mem_Icc_zero_one u.succ).2
            (y.mem_Icc_zero_one v.castSucc).1
            (y.strictMono v.castSucc_lt_succ).le (y.mem_Icc_zero_one v.succ).2]
        ring
      simp_rw [hB_rect]
      rw [hpref (fun r ↦ h₀ (x u.castSucc) (y r) - h₀ (x u.succ) (y r)) q,
        y.apply_zero, h₀.apply_zero_right, h₀.apply_zero_right, sub_zero, sub_zero]
    · simp [hpu]
  simp_rw [hinner]
  rw [hsuff (fun s ↦ h₀ (x s) (y q)) p, x.apply_last, h₀.apply_one_left, sub_zero]

/-- Under `IsNonDegenerate x.toRealGrid y.toRealGrid I`, there exists
`h ∈ restrictedHeightSet x y I` whose `permutonEnergy r h` is strictly greater than `⊥` (finite). -/
theorem exists_gt_bot_permutonEnergy_of_isNonDegenerate {k l : ℕ} (x : UnitGrid k)
    (y : UnitGrid l) (I : Matrix (Fin k) (Fin l) Bool)
    (hnd : IsNonDegenerate x.toRealGrid y.toRealGrid I) (r : ℝ) :
    ∃ h ∈ restrictedHeightSet x y I, ⊥ < permutonEnergy r h := by
  obtain ⟨B, hB0, hBpos, hrow, hcol⟩ := hnd
  have hrow' : ∀ u, ∑ v, B u v = x.step u := fun u ↦ by rw [UnitGrid.step_def]; exact hrow u
  have hcol' : ∀ v, ∑ u, B u v = y.step v := fun v ↦ by rw [UnitGrid.step_def]; exact hcol v
  let hB := blockHeightFun x y B hB0 hrow' hcol'
  have hhB_mem : hB ∈ restrictedHeightSet x y I := by
    rw [mem_restrictedHeightSet_iff_measure_cellIcc_eq_zero]
    intro u v hIfalse
    dsimp only [hB]
    rw [toMeasure_blockHeightFun, blockMeasure_cellIcc x y hB0 u v, ENNReal.ofReal_eq_zero]
    exact le_of_not_gt fun hp ↦ Bool.false_ne_true (hIfalse ▸ (hBpos u v).mp hp)
  refine ⟨hB, hhB_mem, ?_⟩
  have he0 := permutonEnergy_zero_blockHeightFun x y B hB0 hrow' hcol'
  rw [permutonEnergy_def, zero_mul, EReal.coe_zero, add_zero] at he0
  rw [permutonEnergy_def, he0, ← EReal.coe_add]
  exact EReal.bot_lt_coe _

end Papers.arxiv_2408_14446
end
