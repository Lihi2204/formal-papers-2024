module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bernard Akwei, Bobita Atkins, Rachel Bailey, Ashka Dalal, Natalie Dinin, Jonathan Kerby-White,
Tess McGuinness, Tonya Patricks, Luke Rogers, Genevieve Romanelli, Yiheng Su, Alexander Teplyaev,
"Convergence, optimization and stability of singular eigenmaps", arXiv:2406.19510v2 (2024-08-06),
https://arxiv.org/abs/2406.19510. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2406_19510.MetricSpaces

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.ProductMeasure

/-!
# Sierpiński Gasket Geometry, Self-Similar Measure, and Cellular Semimetric

Structural properties and uniform self-similar measure of the Sierpiński gasket, sharp bi-Lipschitz
estimates and counterexamples for the cellular semimetric, and cellular Laplacians from Section 6.3
of Akwei et al., *Convergence, optimization and stability of singular eigenmaps*
(`arXiv:2406.19510v2`), under standard Lean axioms.

- **Geometry, PCF structure, and measure**: `sierpinskiTriangle`, `sierpinskiBarycentric`,
  `sierpinskiCodingMap`, `isInjectiveIFS_sierpinskiGasketIFS`, `isCodingMap_sierpinskiGasketIFS`,
  `diam_sierpinskiGasket`, `ediam_sierpinskiGasket`, `image_sierpinskiGasket_inter_eq`,
  `ifsBoundary_sierpinskiGasket`, `isPcfIFS_sierpinskiGasketIFS`, `sierpinskiMeasure`,
  `isSelfSimilarMeasure_sierpinskiMeasure`,
  `exists_averaging_and_graphLaplacian_approx_sierpinskiGasket`.
- **Cellular semimetric and Laplacians**: `cellularSemimetric_le_half`,
  `cellularSemimetric_pos_of_ne`, `cellularSemimetric_bilipschitz` (sharp constant $\sqrt{3}/4$),
  `exists_cellularSemimetric_triangle_fail`, `exists_dist_lt_half_cellularSemimetric`,
  `cellularBall`, `isCompact_cellularBall`, `sierpinskiMeasure_cellularBall_pos`,
  `cellularAveragingLaplacian`, `cellularGraphLaplacian`, and `cellularRandomGraphLaplacian`.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2406_19510

/-! ### 1. Sierpiński Gasket Geometry, PCF Structure, and Self-Similar Measure -/

section SierpinskiStructure

open Dynamics MeasureTheory Metric Set Filter
open scoped NNReal Topology ENNReal

/-- Closed equilateral triangle with vertices `p₀ = (0, 0)`, `p₁ = (1, 0)`, `p₂ = (1/2, √3/2)`. -/
def sierpinskiTriangle : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 1 ∧ x 1 ≤ Real.sqrt 3 * x 0 ∧ x 1 ≤ Real.sqrt 3 * (1 - x 0)}

/-- Barycentric coordinates of a point `x ∈ ℝ²` with respect to `sierpinskiVertex 0, 1, 2`. -/
def sierpinskiBarycentric (x : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ
  | 0 => 1 - x 0 - x 1 / Real.sqrt 3
  | 1 => x 0 - x 1 / Real.sqrt 3
  | 2 => 2 * x 1 / Real.sqrt 3

private lemma sqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
private lemma sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma sum_sierpinskiBarycentric (x : EuclideanSpace ℝ (Fin 2)) :
    ∑ i : Fin 3, sierpinskiBarycentric x i = 1 := by
  rw [Fin.sum_univ_three]; simp only [sierpinskiBarycentric]; ring

lemma sierpinskiBarycentric_nonneg_iff {x : EuclideanSpace ℝ (Fin 2)} :
    (∀ i : Fin 3, 0 ≤ sierpinskiBarycentric x i) ↔ x ∈ sierpinskiTriangle := by
  have hs := sqrt3_pos
  refine ⟨fun h ↦ ?_, fun ⟨hy, hl, hr⟩ i ↦ ?_⟩
  · have h0 := h 0; have h1 := h 1; have h2 := h 2
    simp only [sierpinskiBarycentric] at h0 h1 h2
    refine ⟨by linarith [(div_nonneg_iff.mp h2).resolve_right (fun a ↦ hs.not_ge a.2) |>.1],
      ((div_le_iff₀ hs).mp (by linarith)).trans_eq (mul_comm _ _),
      ((div_le_iff₀ hs).mp (by linarith)).trans_eq (mul_comm _ _)⟩
  · have hd1 : x 1 / Real.sqrt 3 ≤ x 0 := (div_le_iff₀ hs).mpr (by linarith)
    have hd2 : x 1 / Real.sqrt 3 ≤ 1 - x 0 := (div_le_iff₀ hs).mpr (by linarith)
    fin_cases i <;> simp only [sierpinskiBarycentric] <;> first | linarith | positivity

lemma sierpinskiBarycentric_ifs (j : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    sierpinskiBarycentric (sierpinskiGasketIFS j x) i =
      (1 / 2 : ℝ) * sierpinskiBarycentric x i + if i = j then 1 / 2 else 0 := by
  have hs : Real.sqrt 3 ≠ 0 := sqrt3_pos.ne'
  fin_cases j <;> fin_cases i <;>
    simp [sierpinskiGasketIFS_apply, sierpinskiVertex_def, sierpinskiBarycentric] <;>
    field_simp [hs] <;> ring

lemma sierpinskiBarycentric_vertex (j i : Fin 3) :
    sierpinskiBarycentric (sierpinskiVertex j) i = if i = j then 1 else 0 := by
  have hs : Real.sqrt 3 ≠ 0 := sqrt3_pos.ne'
  fin_cases j <;> fin_cases i <;> simp [sierpinskiVertex_def, sierpinskiBarycentric] <;>
    field_simp [hs] <;> ring

private lemma norm_sq_eq_half_sum_sq_bary (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖x - y‖ ^ 2 =
      (1 / 2 : ℝ) * ∑ i : Fin 3, (sierpinskiBarycentric x i - sierpinskiBarycentric y i) ^ 2 := by
  have hs : Real.sqrt 3 ≠ 0 := sqrt3_pos.ne'
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, sierpinskiBarycentric]
  field_simp [hs]; nlinarith [sqrt3_sq]

private lemma norm_sq_shift_eq_half_sum_sq (a b : EuclideanSpace ℝ (Fin 2)) (i j : Fin 3) :
    ‖(a - sierpinskiVertex j) - (b - sierpinskiVertex i)‖ ^ 2 = (1 / 2 : ℝ) * ∑ r : Fin 3,
      ((sierpinskiBarycentric a r - sierpinskiBarycentric b r) +
        (if r = i then (1 : ℝ) else 0) - (if r = j then 1 else 0)) ^ 2 := by
  have hs : Real.sqrt 3 ≠ 0 := sqrt3_pos.ne'
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, sierpinskiVertex_def,
      sierpinskiBarycentric] <;>
    field_simp [hs] <;> nlinarith [sqrt3_sq]

/-- Explicit symbolic coding map `π(ω) = ∑' n, (1 / 2) ^ (n + 1) • p_{ω n}` for `SG`. -/
def sierpinskiCodingMap (ω : ℕ → Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  ∑' n : ℕ, ((1 / 2 : ℝ) ^ (n + 1)) • sierpinskiVertex (ω n)

lemma sierpinskiCodingMap_def (ω : ℕ → Fin 3) :
    sierpinskiCodingMap ω = ∑' n : ℕ, ((1 / 2 : ℝ) ^ (n + 1)) • sierpinskiVertex (ω n) := rfl

private lemma norm_sierpinskiVertex_le_one (i : Fin 3) : ‖sierpinskiVertex i‖ ≤ 1 := by
  have hsq : ‖sierpinskiVertex i‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    fin_cases i <;>
      norm_num [sierpinskiVertex_zero, sierpinskiVertex_one, sierpinskiVertex_two,
        Real.norm_eq_abs, sq_abs, div_pow, sqrt3_sq]
  nlinarith [norm_nonneg (sierpinskiVertex i)]

private lemma summable_half_pow_succ : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) :=
  summable_geometric_two.comp_injective Nat.succ_injective

private lemma tsum_half_pow_succ : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) = 1 := by
  rw [show (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) = fun n ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n from
    funext fun n ↦ pow_succ' .., tsum_mul_left, tsum_geometric_two]; norm_num

private lemma summable_sierpinskiCodingMap (ω : ℕ → Fin 3) :
    Summable fun n : ℕ ↦ ((1 / 2 : ℝ) ^ (n + 1)) • sierpinskiVertex (ω n) :=
  Summable.of_norm_bounded summable_half_pow_succ fun n ↦ by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (norm_sierpinskiVertex_le_one (ω n))

/-- `sierpinskiGasketIFS` is an injective IFS. -/
theorem isInjectiveIFS_sierpinskiGasketIFS : IsInjectiveIFS sierpinskiGasketIFS :=
  fun j _ _ hxy ↦ by
    simpa [sierpinskiGasketIFS_apply] using congrArg (· - sierpinskiVertex j) hxy

lemma sierpinskiCodingMap_seqPrepend (i : Fin 3) (ω : ℕ → Fin 3) :
    sierpinskiCodingMap (seqPrepend i ω) = sierpinskiGasketIFS i (sierpinskiCodingMap ω) := by
  rw [sierpinskiCodingMap_def, (summable_sierpinskiCodingMap (seqPrepend i ω)).tsum_eq_zero_add,
    show (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ (n + 1 + 1)) • sierpinskiVertex (seqPrepend i ω (n + 1))) =
      fun n ↦ (1 / 2 : ℝ) • (((1 / 2 : ℝ) ^ (n + 1)) • sierpinskiVertex (ω n)) from
      funext fun n ↦ by rw [seqPrepend_succ, pow_succ', mul_smul],
    (summable_sierpinskiCodingMap ω).tsum_const_smul, ← sierpinskiCodingMap_def,
    seqPrepend_zero, zero_add, pow_one, sierpinskiGasketIFS_apply]; module

lemma sierpinskiCodingMap_const (j : Fin 3) :
    sierpinskiCodingMap (fun _ ↦ j) = sierpinskiVertex j := by
  rw [sierpinskiCodingMap_def, (summable_half_pow_succ.hasSum.smul_const _).tsum_eq,
    tsum_half_pow_succ, one_smul]

/-- `sierpinskiCodingMap` is the unique symbolic coding map of `sierpinskiGasketIFS`. -/
theorem isCodingMap_sierpinskiGasketIFS :
    IsCodingMap sierpinskiGasketIFS sierpinskiGasket sierpinskiCodingMap := by
  obtain ⟨π, hπ, _⟩ := existsUnique_codingMap isHyperbolicIFSWith_sierpinskiGasketIFS
  have hπ' : IsCodingMap sierpinskiGasketIFS sierpinskiGasket π := by
    simpa [sierpinskiGasket_def] using hπ
  suffices sierpinskiCodingMap = π from this ▸ hπ'
  funext ω
  have hstep : ∀ (w : Word (Fin 3)) (τ : ℕ → Fin 3),
      sierpinskiCodingMap (seqAppendWord w τ) =
        wordMap sierpinskiGasketIFS w (sierpinskiCodingMap τ) := fun w τ ↦ by
    induction w with | nil => rfl | cons a w ih => simp [sierpinskiCodingMap_seqPrepend, ih]
  refine dist_le_zero.mp (ge_of_tendsto' (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (1 + Metric.diam sierpinskiGasket))
    fun m ↦ ?_)
  rw [← seqAppendWord_seqRestrict_seqShift ω m, hstep, hπ'.map_seqAppendWord]
  have hlip := (lipschitzWith_wordMap isHyperbolicIFSWith_sierpinskiGasketIFS.lipschitzWith
    (seqRestrict ω m)).dist_le_mul (sierpinskiCodingMap (seqShift^[m] ω)) (π (seqShift^[m] ω))
  rw [length_seqRestrict] at hlip
  have hnorm_c : ‖sierpinskiCodingMap (seqShift^[m] ω)‖ ≤ 1 :=
    (norm_tsum_le_tsum_norm (summable_sierpinskiCodingMap _).norm).trans
      ((Summable.tsum_le_tsum (fun n ↦ by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (norm_sierpinskiVertex_le_one _))
        (summable_sierpinskiCodingMap _).norm summable_half_pow_succ).trans_eq tsum_half_pow_succ)
  have hbase : dist (sierpinskiCodingMap (seqShift^[m] ω)) (π (seqShift^[m] ω)) ≤
      1 + Metric.diam sierpinskiGasket :=
    (dist_triangle _ (sierpinskiVertex 0) _).trans (add_le_add
      (by simpa [show sierpinskiVertex 0 = 0 by ext i; fin_cases i <;> rfl, dist_zero_right]
        using hnorm_c)
      (Metric.dist_le_diam_of_mem isCompact_sierpinskiGasket.isBounded
        (sierpinskiVertex_mem_sierpinskiGasket 0) (hπ'.mem_attractor _)))
  exact hlip.trans (by rw [show (((1 / 2 : ℝ≥0) ^ m : ℝ≥0) : ℝ) = (2 ^ m : ℝ)⁻¹ by
    push_cast; rw [one_div, inv_pow]]; gcongr)

/-- The Sierpiński gasket is contained in the closed equilateral triangle `sierpinskiTriangle`. -/
theorem sierpinskiGasket_subset_sierpinskiTriangle : sierpinskiGasket ⊆ sierpinskiTriangle := by
  intro x hx; rcases isCodingMap_sierpinskiGasketIFS.range_eq ▸ hx with ⟨ω, rfl⟩
  have hsum : ∀ k : Fin 2, HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * sierpinskiVertex (ω n) k)
      (sierpinskiCodingMap ω k) := fun k ↦ by
    simpa [sierpinskiCodingMap_def, Function.comp_def, PiLp.smul_apply, smul_eq_mul] using
      (summable_sierpinskiCodingMap ω).hasSum.map
        (EuclideanSpace.proj (𝕜 := ℝ) k).toAddMonoidHom (EuclideanSpace.proj k).continuous
  have hv : ∀ j : Fin 3, 0 ≤ sierpinskiVertex j 1 ∧
      sierpinskiVertex j 1 ≤ Real.sqrt 3 * sierpinskiVertex j 0 ∧
      sierpinskiVertex j 1 ≤ Real.sqrt 3 * (1 - sierpinskiVertex j 0) := fun j ↦ by
    fin_cases j <;> refine ⟨?_, ?_, ?_⟩ <;> simp <;> nlinarith [sqrt3_pos]
  refine ⟨(hsum 1).tsum_eq ▸ tsum_nonneg fun n ↦ mul_nonneg (by positivity) (hv (ω n)).1, ?_, ?_⟩
  · rw [← (hsum 1).tsum_eq, ← (hsum 0).tsum_eq, ← tsum_mul_left]
    exact (hsum 1).summable.tsum_le_tsum (fun n ↦ by
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (n + 1), (hv (ω n)).2.1])
      ((hsum 0).summable.mul_left _)
  · have h1 : 1 - sierpinskiCodingMap ω 0 =
        ∑' n : ℕ, ((1 / 2 : ℝ) ^ (n + 1) - (1 / 2 : ℝ) ^ (n + 1) * sierpinskiVertex (ω n) 0) := by
      rw [← (hsum 0).tsum_eq, summable_half_pow_succ.tsum_sub (hsum 0).summable,
        tsum_half_pow_succ]
    rw [h1, ← (hsum 1).tsum_eq, ← tsum_mul_left]
    exact (hsum 1).summable.tsum_le_tsum (fun n ↦ by
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (n + 1), (hv (ω n)).2.2])
      ((summable_half_pow_succ.sub (hsum 0).summable).mul_left _)

/-- The Euclidean diameter of the Sierpiński gasket equals `1`. -/
theorem diam_sierpinskiGasket : Metric.diam sierpinskiGasket = 1 := by
  refine le_antisymm (Metric.diam_le_of_forall_dist_le zero_le_one fun x hx y hy ↦ ?_) ?_
  · have hx0 := sierpinskiBarycentric_nonneg_iff.mpr (sierpinskiGasket_subset_sierpinskiTriangle hx)
    have hy0 := sierpinskiBarycentric_nonneg_iff.mpr (sierpinskiGasket_subset_sierpinskiTriangle hy)
    have hxs := sum_sierpinskiBarycentric x; have hys := sum_sierpinskiBarycentric y
    rw [Fin.sum_univ_three] at hxs hys
    have hxs2 : (sierpinskiBarycentric x 0 + sierpinskiBarycentric x 1 +
        sierpinskiBarycentric x 2) ^ 2 = 1 := by rw [hxs]; norm_num
    have hys2 : (sierpinskiBarycentric y 0 + sierpinskiBarycentric y 1 +
        sierpinskiBarycentric y 2) ^ 2 = 1 := by rw [hys]; norm_num
    have hdist_sq : dist x y ^ 2 ≤ 1 := by
      rw [dist_eq_norm, norm_sq_eq_half_sum_sq_bary, Fin.sum_univ_three]
      nlinarith [hx0 0, hx0 1, hx0 2, hy0 0, hy0 1, hy0 2, hxs2, hys2]
    nlinarith [dist_nonneg (x := x) (y := y)]
  · exact (dist_sierpinskiVertex (by decide : (0 : Fin 3) ≠ 1)).symm.trans_le
      (Metric.dist_le_diam_of_mem isCompact_sierpinskiGasket.isBounded
        (sierpinskiVertex_mem_sierpinskiGasket 0) (sierpinskiVertex_mem_sierpinskiGasket 1))

/-- The extended diameter of the Sierpiński gasket equals `1`. -/
theorem ediam_sierpinskiGasket : Metric.ediam sierpinskiGasket = 1 := by
  rw [← ENNReal.ofReal_toReal isCompact_sierpinskiGasket.isBounded.ediam_ne_top, ← Metric.diam,
    diam_sierpinskiGasket, ENNReal.ofReal_one]

lemma sierpinskiGasketIFS_vertex_symm (i j : Fin 3) :
    sierpinskiGasketIFS i (sierpinskiVertex j) = sierpinskiGasketIFS j (sierpinskiVertex i) := by
  simp only [sierpinskiGasketIFS_apply]; module

/-- Any two distinct `1`-cells `F_i(SG)` and `F_j(SG)` intersect in `F_i(p_j) = F_j(p_i)`. -/
theorem image_sierpinskiGasket_inter_eq {i j : Fin 3} (hij : i ≠ j) :
    sierpinskiGasketIFS i '' sierpinskiGasket ∩ sierpinskiGasketIFS j '' sierpinskiGasket =
      {sierpinskiGasketIFS i (sierpinskiVertex j)} := by
  ext z; simp only [mem_inter_iff, mem_singleton_iff]; constructor
  · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, hyz⟩⟩
    have hxT := sierpinskiBarycentric_nonneg_iff.mpr (sierpinskiGasket_subset_sierpinskiTriangle hx)
    have hyT := sierpinskiBarycentric_nonneg_iff.mpr (sierpinskiGasket_subset_sierpinskiTriangle hy)
    have hzT := sierpinskiBarycentric_nonneg_iff.mpr (sierpinskiGasket_subset_sierpinskiTriangle
      (image_sierpinskiGasket_subset i ⟨x, hx, rfl⟩))
    have hbi : 1 / 2 ≤ sierpinskiBarycentric (sierpinskiGasketIFS i x) i := by
      rw [sierpinskiBarycentric_ifs]; simp; linarith [hxT i]
    have hbj : 1 / 2 ≤ sierpinskiBarycentric (sierpinskiGasketIFS i x) j := by
      rw [← hyz, sierpinskiBarycentric_ifs]; simp; linarith [hyT j]
    have hpair : sierpinskiBarycentric (sierpinskiGasketIFS i x) i +
        sierpinskiBarycentric (sierpinskiGasketIFS i x) j ≤ 1 := by
      have h := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ ({i, j} : Finset (Fin 3))) fun r _ _ ↦ hzT r
      rwa [Finset.sum_pair hij, sum_sierpinskiBarycentric] at h
    have hxj : sierpinskiBarycentric x j = 1 := by
      have h := sierpinskiBarycentric_ifs i x j
      rw [ite_eq_right_iff.mpr fun h ↦ (hij h.symm).elim, add_zero] at h; linarith
    have hxs := sum_sierpinskiBarycentric x; rw [Fin.sum_univ_three] at hxs
    have hx_bary : ∀ r : Fin 3, sierpinskiBarycentric x r = if r = j then 1 else 0 := fun r ↦ by
      fin_cases j <;> fin_cases r <;> simp at hxj ⊢ <;> linarith [hxT 0, hxT 1, hxT 2, hxs, hxj]
    have hdist0 : ‖x - sierpinskiVertex j‖ ^ 2 = 0 := by
      rw [norm_sq_eq_half_sum_sq_bary]; simp [hx_bary, sierpinskiBarycentric_vertex]
    rw [sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdist0))]
  · rintro rfl
    exact ⟨⟨sierpinskiVertex j, sierpinskiVertex_mem_sierpinskiGasket j, rfl⟩,
      ⟨sierpinskiVertex i, sierpinskiVertex_mem_sierpinskiGasket i,
        (sierpinskiGasketIFS_vertex_symm i j).symm⟩⟩

private lemma sierpinskiVertex_notMem_image_of_ne {i j : Fin 3} (hij : i ≠ j) :
    sierpinskiVertex j ∉ sierpinskiGasketIFS i '' sierpinskiGasket := by
  rintro ⟨x, hx, hfx⟩
  have h1 := congrArg (fun z ↦ sierpinskiBarycentric z i) hfx
  rw [sierpinskiBarycentric_ifs, sierpinskiBarycentric_vertex] at h1
  simp only [↓reduceIte, hij] at h1
  linarith [sierpinskiBarycentric_nonneg_iff.mpr (sierpinskiGasket_subset_sierpinskiTriangle hx) i]

private lemma sierpinskiCodingMap_eq_vertex_iff (ω : ℕ → Fin 3) (j : Fin 3) :
    sierpinskiCodingMap ω = sierpinskiVertex j ↔ ω = fun _ ↦ j := by
  refine ⟨fun h ↦ funext fun n ↦ ?_, fun h ↦ h ▸ sierpinskiCodingMap_const j⟩
  have hhead : ∀ τ : ℕ → Fin 3, sierpinskiCodingMap τ = sierpinskiVertex j → τ 0 = j :=
    fun τ hτ ↦ by
      by_contra hne
      exact sierpinskiVertex_notMem_image_of_ne hne (by
        rw [← hτ, ← seqPrepend_zero_seqShift τ, sierpinskiCodingMap_seqPrepend]
        exact ⟨_, isCodingMap_sierpinskiGasketIFS.mem_attractor _, rfl⟩)
  induction n generalizing ω with
  | zero => exact hhead ω h
  | succ n ih =>
    refine ih (seqShift ω) (isInjectiveIFS_sierpinskiGasketIFS j ?_)
    rw [← hhead ω h, ← sierpinskiCodingMap_seqPrepend, seqPrepend_zero_seqShift, h,
      hhead ω h, sierpinskiGasketIFS_self]

/-- The post-critically finite boundary `ifsBoundary` of `SG` equals `{p₀, p₁, p₂}`. -/
theorem ifsBoundary_sierpinskiGasket :
    ifsBoundary sierpinskiGasketIFS sierpinskiGasket sierpinskiCodingMap =
      Set.range sierpinskiVertex := by
  ext z
  simp only [mem_ifsBoundary_iff, mem_postCriticalSet_iff, mem_criticalSet_iff,
    mem_criticalOverlap_iff, Set.mem_range]; constructor
  · rintro ⟨_, ⟨m, ω, ⟨i, j, hij, hmem1, hmem2⟩, rfl⟩, rfl⟩
    have hmid : sierpinskiCodingMap ω = sierpinskiGasketIFS i (sierpinskiVertex j) :=
      mem_singleton_iff.mp ((image_sierpinskiGasket_inter_eq hij).subset ⟨hmem1, hmem2⟩)
    have h0 : ω 0 = i ∨ ω 0 = j := by
      by_contra hnot; push Not at hnot
      have hmem0 : sierpinskiGasketIFS i (sierpinskiVertex j) ∈
          sierpinskiGasketIFS (ω 0) '' sierpinskiGasket := by
        rw [← hmid, ← seqPrepend_zero_seqShift ω, sierpinskiCodingMap_seqPrepend]
        exact ⟨_, isCodingMap_sierpinskiGasketIFS.mem_attractor _, rfl⟩
      have hv : sierpinskiVertex j = sierpinskiVertex (ω 0) :=
        isInjectiveIFS_sierpinskiGasketIFS i
          (mem_singleton_iff.mp ((image_sierpinskiGasket_inter_eq (Ne.symm hnot.1)).subset
            ⟨⟨sierpinskiVertex j, sierpinskiVertex_mem_sierpinskiGasket j, rfl⟩, hmem0⟩))
      exact hnot.2 (by
        by_contra hne; have hd := dist_sierpinskiVertex (Ne.symm hne); rw [hv, dist_self] at hd
        norm_num at hd)
    have hshift : ∃ r : Fin 3, seqShift ω = fun _ ↦ r := by
      rcases h0 with h0i | h0j
      · exact ⟨j, (sierpinskiCodingMap_eq_vertex_iff _ j).mp (isInjectiveIFS_sierpinskiGasketIFS i
          (by conv_lhs => rw [← h0i, ← sierpinskiCodingMap_seqPrepend, seqPrepend_zero_seqShift]
              exact hmid))⟩
      · exact ⟨i, (sierpinskiCodingMap_eq_vertex_iff _ i).mp (isInjectiveIFS_sierpinskiGasketIFS j
          (by conv_lhs => rw [← h0j, ← sierpinskiCodingMap_seqPrepend, seqPrepend_zero_seqShift]
              exact hmid.trans (sierpinskiGasketIFS_vertex_symm i j)))⟩
    rcases hshift with ⟨r, hr⟩
    have hiter : ∀ k : ℕ, seqShift^[k] (fun _ : ℕ ↦ r) = fun _ ↦ r := fun k ↦ by
      induction k with | zero => rfl | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl
    rw [Function.iterate_succ_apply, hr, hiter, sierpinskiCodingMap_const]; exact ⟨r, rfl⟩
  · rintro ⟨j, rfl⟩
    let i : Fin 3 := if j = 0 then 1 else 0
    have hij : i ≠ j := by fin_cases j <;> decide
    refine ⟨fun _ ↦ j, ⟨0, seqPrepend i (fun _ ↦ j), ⟨i, j, hij, ?_⟩, by simp⟩,
      sierpinskiCodingMap_const j⟩
    exact (image_sierpinskiGasket_inter_eq hij).symm.subset
      (by simp [sierpinskiCodingMap_seqPrepend, sierpinskiCodingMap_const])

/-- The Sierpiński gasket is a post-critically finite (p.c.f.) self-similar set. -/
theorem isPcfIFS_sierpinskiGasketIFS :
    IsPcfIFS (1 / 2) sierpinskiGasketIFS sierpinskiGasket sierpinskiCodingMap := by
  refine ⟨isHyperbolicIFSWith_sierpinskiGasketIFS, isInjectiveIFS_sierpinskiGasketIFS,
    isCodingMap_sierpinskiGasketIFS, (Set.finite_range fun r : Fin 3 ↦ fun _ : ℕ ↦ r).subset ?_⟩
  intro τ hτ
  have hmem : sierpinskiCodingMap τ ∈ Set.range sierpinskiVertex :=
    ifsBoundary_sierpinskiGasket ▸ ⟨τ, hτ, rfl⟩
  rcases hmem with ⟨r, hr⟩; exact ⟨r, ((sierpinskiCodingMap_eq_vertex_iff τ r).mp hr.symm).symm⟩

/-- Uniform self-similar measure on `SG`, pushed forward from the uniform `Fin 3` product. -/
def sierpinskiMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (Measure.infinitePi fun _ : ℕ ↦ Measure.uniformOfFinset (Finset.univ : Finset (Fin 3))).map
    sierpinskiCodingMap

lemma sierpinskiMeasure_def :
    sierpinskiMeasure =
      (Measure.infinitePi fun _ : ℕ ↦ Measure.uniformOfFinset (Finset.univ : Finset (Fin 3))).map
        sierpinskiCodingMap := rfl

private lemma measurable_sierpinskiCodingMap : Measurable sierpinskiCodingMap :=
  measurable_of_tendsto_metrizable (fun N ↦ Finset.measurable_sum (Finset.range N) fun k _ ↦
      ((continuous_const_smul ((1 / 2 : ℝ) ^ (k + 1))).measurable.comp
        (measurable_from_top (f := sierpinskiVertex))).comp (measurable_pi_apply k))
    (tendsto_pi_nhds.mpr fun ω ↦ (summable_sierpinskiCodingMap ω).hasSum.tendsto_sum_nat)

/-- `sierpinskiMeasure` is the uniform self-similar probability measure on `sierpinskiGasket`. -/
theorem isSelfSimilarMeasure_sierpinskiMeasure :
    IsSelfSimilarMeasure sierpinskiGasketIFS sierpinskiGasket
      (ifsBoundary sierpinskiGasketIFS sierpinskiGasket sierpinskiCodingMap)
      (fun _ : Fin 3 ↦ (3 : ℝ)⁻¹) sierpinskiMeasure := by
  let ν : Measure (Fin 3) := Measure.uniformOfFinset (Finset.univ : Finset (Fin 3))
  let β : Measure (ℕ → Fin 3) := Measure.infinitePi fun _ : ℕ ↦ ν
  have : IsProbabilityMeasure ν := ⟨by rw [Measure.uniformOfFinset_apply]; simp [ENNReal.div_self]⟩
  have : IsProbabilityMeasure β := inferInstance
  have hmeas_π : Measurable sierpinskiCodingMap := measurable_sierpinskiCodingMap
  have hprob : IsProbabilityMeasure sierpinskiMeasure :=
    (Measure.isProbabilityMeasure_map_iff hmeas_π.aemeasurable).mpr inferInstance
  have hcompl : sierpinskiMeasure sierpinskiGasketᶜ = 0 := by
    rw [sierpinskiMeasure_def,
      Measure.map_apply hmeas_π isClosed_sierpinskiGasket.measurableSet.compl,
      show sierpinskiCodingMap ⁻¹' sierpinskiGasketᶜ = ∅ by
        ext ω; simp [isCodingMap_sierpinskiGasketIFS.mem_attractor ω], measure_empty]
  have hbdry : sierpinskiMeasure
      (ifsBoundary sierpinskiGasketIFS sierpinskiGasket sierpinskiCodingMap) = 0 := by
    rw [ifsBoundary_sierpinskiGasket, sierpinskiMeasure_def,
      Measure.map_apply hmeas_π (Set.finite_range _).measurableSet,
      show sierpinskiCodingMap ⁻¹' Set.range sierpinskiVertex = ⋃ j : Fin 3, {(fun _ : ℕ ↦ j)} by
        ext ω; simp only [mem_preimage, mem_range, mem_iUnion, mem_singleton_iff]
        exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, (sierpinskiCodingMap_eq_vertex_iff ω j).mp hj.symm⟩,
          fun ⟨j, hj⟩ ↦ ⟨j, ((sierpinskiCodingMap_eq_vertex_iff ω j).mpr hj).symm⟩⟩]
    refine le_antisymm ((measure_iUnion_le _).trans (by
      rw [tsum_fintype]
      refine (Finset.sum_eq_zero fun j _ ↦ le_antisymm (ge_of_tendsto'
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (3 : ℝ≥0∞)⁻¹ < 1))
        fun n ↦ ?_) bot_le).le
      calc β {(fun _ : ℕ ↦ j)}
          ≤ β (Set.pi (Finset.range n : Set ℕ) fun _ ↦ ({j} : Set (Fin 3))) :=
            measure_mono fun ω hω _ _ ↦ by rw [mem_singleton_iff.mp hω]; exact mem_singleton j
        _ = ∏ _k ∈ Finset.range n, ν {j} :=
            Measure.infinitePi_pi (μ := fun _ ↦ ν) fun _ _ ↦ measurableSet_singleton j
        _ = ((3 : ℝ≥0∞)⁻¹) ^ n := by
            simp [ν, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ j)])) bot_le
  refine ⟨hprob, hcompl, hbdry, fun _ ↦ by norm_num, by norm_num, fun {s} hs ↦ ?_⟩
  let e : Option ℕ ≃ ℕ :=
    { toFun := fun o ↦ Option.elim o 0 (· + 1)
      invFun := fun n ↦ match n with | 0 => none | k + 1 => some k
      left_inv := fun o ↦ by cases o <;> rfl
      right_inv := fun n ↦ by cases n <;> rfl }
  have hsplit_meas : Measurable fun ω : ℕ → Fin 3 ↦ (ω 0, seqShift ω) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (n + 1))
  have hsplit : β.map (fun ω : ℕ → Fin 3 ↦ (ω 0, seqShift ω)) = ν.prod β := by
    conv_lhs =>
      dsimp only [β]
      rw [← Measure.infinitePi_map_piCongrLeft (μ := fun _ : ℕ ↦ ν) e]
    rw [Measure.map_map hsplit_meas (MeasurableEquiv.piCongrLeft (fun _ : ℕ ↦ Fin 3) e).measurable,
      show ((fun ω : ℕ → Fin 3 ↦ (ω 0, seqShift ω)) ∘
        MeasurableEquiv.piCongrLeft (fun _ : ℕ ↦ Fin 3) e) =
        fun x : Option ℕ → Fin 3 ↦ (x none, fun n : ℕ ↦ x (some n)) from by funext x; ext <;> rfl,
      TauCeti.MeasureTheory.Measure.infinitePi_map_none_some]
  let Pset : Set (Fin 3 × (ℕ → Fin 3)) :=
    {p | sierpinskiGasketIFS p.1 (sierpinskiCodingMap p.2) ∈ s}
  have hpre : sierpinskiCodingMap ⁻¹' s = (fun ω : ℕ → Fin 3 ↦ (ω 0, seqShift ω)) ⁻¹' Pset := by
    ext ω; change sierpinskiCodingMap ω ∈ s ↔ _
    conv_lhs => rw [← seqPrepend_zero_seqShift ω, sierpinskiCodingMap_seqPrepend]
    rfl
  have hmeas_P : MeasurableSet Pset := by
    rw [show Pset = ⋃ i : Fin 3, ({i} : Set (Fin 3)) ×ˢ
        ((fun ω ↦ sierpinskiGasketIFS i (sierpinskiCodingMap ω)) ⁻¹' s) by ext ⟨i, ω⟩; simp [Pset]]
    exact MeasurableSet.iUnion fun i ↦ (measurableSet_singleton i).prod
      (((isHyperbolicIFSWith_sierpinskiGasketIFS.continuous i).measurable.comp hmeas_π) hs)
  rw [sierpinskiMeasure_def, Measure.map_apply hmeas_π hs, hpre,
    ← Measure.map_apply hsplit_meas hmeas_P, hsplit, Measure.prod_apply hmeas_P, lintegral_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hνi : ν {i} = ENNReal.ofReal (3 : ℝ)⁻¹ := by
    rw [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, Nat.cast_ofNat, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 3),
      ENNReal.ofReal_ofNat]
  rw [mul_comm, hνi, Measure.map_apply hmeas_π
    ((isHyperbolicIFSWith_sierpinskiGasketIFS.continuous i).measurable hs)]; rfl

/-- Existence of well-spaced sample points approximating the averaging Laplacian on `(SG, μ)`. -/
theorem exists_averaging_and_graphLaplacian_approx_sierpinskiGasket {ε : ℝ} (hε : 0 < ε)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ (N : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)))
      (S : EuclideanSpace ℝ (Fin 2) → Fin n → EuclideanSpace ℝ (Fin 2)),
      (∀ x ∈ sierpinskiGasket, x ∈ N x) ∧ (∀ x ∈ sierpinskiGasket, N x ⊆ Metric.ball x ε) ∧
      (∀ x, Metric.ediam (N x) ≤ ENNReal.ofReal ε) ∧
      (∀ x, 0 < sierpinskiMeasure (N x) ∧ sierpinskiMeasure (N x) < ⊤) ∧
      (∀ (x : EuclideanSpace ℝ (Fin 2)) (j : Fin n), S x j ∈ sierpinskiGasket) ∧
      (∀ x ∈ sierpinskiGasket, ∀ j : Fin n, dist x (S x j) < ε) ∧
      (∀ x, Function.Injective (S x)) ∧
      (∀ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)),
        x ∈ sierpinskiGasket → IntegrableOn f (N x) sierpinskiMeasure →
        BddAbove {r : ℝ | ∃ a ∈ sierpinskiGasket, ∃ b ∈ sierpinskiGasket,
          dist a b < ε / n ∧ r = |f a - f b|} →
        |averagingLaplacianSet sierpinskiMeasure N f x -
            ((n : ℝ)⁻¹ * ∑ j : Fin n, (f (S x j) - f x))| ≤
          sSup {r : ℝ | ∃ a ∈ sierpinskiGasket, ∃ b ∈ sierpinskiGasket,
            dist a b < ε / n ∧ r = |f a - f b|}) ∧
      (∀ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (C α : ℝ) (x : EuclideanSpace ℝ (Fin 2)),
        x ∈ sierpinskiGasket → 0 ≤ C → 0 ≤ α → IntegrableOn f (N x) sierpinskiMeasure →
        (∀ a ∈ sierpinskiGasket, ∀ b ∈ sierpinskiGasket, |f a - f b| ≤ C * dist a b ^ α) →
        |averagingLaplacianSet sierpinskiMeasure N f x -
            ((n : ℝ)⁻¹ * ∑ j : Fin n, (f (S x j) - f x))| ≤ C * (ε / n) ^ α) :=
  exists_averaging_and_graphLaplacian_approx_of_selfSimilar
    isHyperbolicIFSWith_sierpinskiGasketIFS isHyperbolicIFSWith_sierpinskiGasketIFS.continuous
    isInjectiveIFS_sierpinskiGasketIFS isCodingMap_sierpinskiGasketIFS isCompact_sierpinskiGasket
    ediam_sierpinskiGasket.ge (by simpa using isSelfSimilarMeasure_sierpinskiMeasure) hε hn

end SierpinskiStructure

/-! ### 2. Cellular Semimetric Estimates, Errata Counterexamples, and Cellular Laplacians -/

section CellularSemimetricAnalysis

open Dynamics MeasureTheory Metric Set
open scoped NNReal Topology

private def inIntersectingCells (m : ℕ) (x y : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ w₁ ∈ wordsOfLength (Fin 3) m, ∃ w₂ ∈ wordsOfLength (Fin 3) m,
    x ∈ ifsCell sierpinskiGasketIFS sierpinskiGasket w₁ ∧
    y ∈ ifsCell sierpinskiGasketIFS sierpinskiGasket w₂ ∧
    (ifsCell sierpinskiGasketIFS sierpinskiGasket w₁ ∩
      ifsCell sierpinskiGasketIFS sierpinskiGasket w₂).Nonempty

private lemma cellularSemimetric_eq_sInf_inIntersectingCells (x y : EuclideanSpace ℝ (Fin 2)) :
    cellularSemimetric x y =
      sInf {r : ℝ | ∃ m : ℕ, inIntersectingCells m x y ∧ r = (2 : ℝ)⁻¹ ^ m} := by
  rw [cellularSemimetric_def]; congr 1; ext r; simp only [Set.mem_ofPred_eq, inIntersectingCells]
  exact ⟨fun ⟨m, w₁, h1, w₂, h2, hx, hy, hi, hr⟩ ↦ ⟨m, ⟨w₁, h1, w₂, h2, hx, hy, hi⟩, hr⟩,
    fun ⟨m, ⟨w₁, h1, w₂, h2, hx, hy, hi⟩, hr⟩ ↦ ⟨m, w₁, h1, w₂, h2, hx, hy, hi, hr⟩⟩

private lemma cellularSemimetric_le_of_inIntersectingCells {m : ℕ}
    {x y : EuclideanSpace ℝ (Fin 2)} (h : inIntersectingCells m x y) :
    cellularSemimetric x y ≤ (2 : ℝ)⁻¹ ^ m :=
  (cellularSemimetric_eq_sInf_inIntersectingCells x y).symm ▸
    csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ by positivity⟩ ⟨m, h, rfl⟩

private lemma inIntersectingCells_one {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ sierpinskiGasket) (hy : y ∈ sierpinskiGasket) :
    inIntersectingCells 1 x y := by
  rcases mem_iUnion.mp (iUnion_image_sierpinskiGasket.symm ▸ hx) with ⟨i, hx'⟩
  rcases mem_iUnion.mp (iUnion_image_sierpinskiGasket.symm ▸ hy) with ⟨j, hy'⟩
  refine ⟨[i], rfl, [j], rfl, by simpa [ifsCell_singleton] using hx',
    by simpa [ifsCell_singleton] using hy', sierpinskiGasketIFS i (sierpinskiVertex j),
    by simpa [ifsCell_singleton] using
      mem_image_of_mem (sierpinskiGasketIFS i) (sierpinskiVertex_mem_sierpinskiGasket j),
    by rw [sierpinskiGasketIFS_vertex_symm]; simpa [ifsCell_singleton] using
      mem_image_of_mem (sierpinskiGasketIFS j) (sierpinskiVertex_mem_sierpinskiGasket i)⟩

/-- **Upper diameter bound for the cellular semimetric**: `cellularSemimetric x y ≤ 1 / 2` for all
`x, y ∈ ℝ²` because all three `1`-cells of the Sierpiński gasket pairwise intersect. -/
theorem cellularSemimetric_le_half (x y : EuclideanSpace ℝ (Fin 2)) :
    cellularSemimetric x y ≤ 1 / 2 := by
  by_cases hxy : x ∈ sierpinskiGasket ∧ y ∈ sierpinskiGasket
  · simpa using cellularSemimetric_le_of_inIntersectingCells (inIntersectingCells_one hxy.1 hxy.2)
  · rw [cellularSemimetric_eq_sInf_inIntersectingCells,
      show {r : ℝ | ∃ m : ℕ, inIntersectingCells m x y ∧ r = (2 : ℝ)⁻¹ ^ m} = ∅ by
        ext r; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨_, ⟨w₁, _, w₂, _, hxw, hyw, _⟩, _⟩
        exact hxy ⟨ifsCell_subset_of_mapsTo image_sierpinskiGasket_subset w₁ hxw,
          ifsCell_subset_of_mapsTo image_sierpinskiGasket_subset w₂ hyw⟩,
      Real.sInf_empty]; norm_num

private lemma dist_le_two_mul_pow_of_inIntersectingCells {m : ℕ} {x y : EuclideanSpace ℝ (Fin 2)}
    (h : inIntersectingCells m x y) : dist x y ≤ 2 * (2 : ℝ)⁻¹ ^ m := by
  rcases h with ⟨w₁, hw₁, w₂, hw₂, hx, hy, z, hz₁, hz₂⟩
  have hd : ∀ w : Word (Fin 3), w.length = m →
      Metric.diam (ifsCell sierpinskiGasketIFS sierpinskiGasket w) ≤ (2 : ℝ)⁻¹ ^ m :=
    fun w hw ↦ by
      have h1 := diam_ifsCell_le isHyperbolicIFSWith_sierpinskiGasketIFS
        isCompact_sierpinskiGasket.isBounded w
      rw [hw, diam_sierpinskiGasket, mul_one] at h1; simpa using h1
  have hb : ∀ w, Bornology.IsBounded (ifsCell sierpinskiGasketIFS sierpinskiGasket w) := fun w ↦
    (isCompact_ifsCell isHyperbolicIFSWith_sierpinskiGasketIFS.continuous
      isCompact_sierpinskiGasket w).isBounded
  linarith [dist_triangle x z y, (Metric.dist_le_diam_of_mem (hb w₁) hx hz₁).trans (hd w₁ hw₁),
    (Metric.dist_le_diam_of_mem (hb w₂) hz₂ hy).trans (hd w₂ hw₂)]

private lemma inIntersectingCells_mono {m m' : ℕ} {x y : EuclideanSpace ℝ (Fin 2)} (hmm' : m' ≤ m)
    (h : inIntersectingCells m x y) : inIntersectingCells m' x y := by
  rcases h with ⟨w₁, hw₁, w₂, hw₂, hx, hy, z, hz₁, hz₂⟩
  have hsub : ∀ w : Word (Fin 3),
      ifsCell sierpinskiGasketIFS sierpinskiGasket w ⊆
        ifsCell sierpinskiGasketIFS sierpinskiGasket (w.take m') := fun w ↦ by
    conv_lhs => rw [← List.take_append_drop m' w, ifsCell_append]
    exact image_mono (ifsCell_subset_of_mapsTo image_sierpinskiGasket_subset _)
  exact ⟨w₁.take m', by simp [mem_wordsOfLength_iff, mem_wordsOfLength_iff.mp hw₁, hmm'],
    w₂.take m', by simp [mem_wordsOfLength_iff, mem_wordsOfLength_iff.mp hw₂, hmm'],
    hsub w₁ hx, hsub w₂ hy, z, hsub w₁ hz₁, hsub w₂ hz₂⟩

private lemma exists_max_inIntersectingCells {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ sierpinskiGasket) (hy : y ∈ sierpinskiGasket) (hne : x ≠ y) :
    ∃ m₀ : ℕ, inIntersectingCells m₀ x y ∧ ¬ inIntersectingCells (m₀ + 1) x y ∧
      cellularSemimetric x y = (2 : ℝ)⁻¹ ^ m₀ := by
  classical
  have htend : Filter.Tendsto (fun m : ℕ ↦ 2 * (2 : ℝ)⁻¹ ^ m) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul 2
  obtain ⟨M, hM⟩ := ((tendsto_order.mp htend).2 (dist x y) (dist_pos.mpr hne)).exists
  have hbdd : ∀ m, inIntersectingCells m x y → m < M := fun m hm ↦ by
    by_contra hge
    linarith [dist_le_two_mul_pow_of_inIntersectingCells
      (inIntersectingCells_mono (not_lt.mp hge) hm)]
  let s : Finset ℕ := (Finset.range M).filter fun m ↦ inIntersectingCells m x y
  have hs_ne : s.Nonempty := ⟨1, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (hbdd 1 (inIntersectingCells_one hx hy)), inIntersectingCells_one hx hy⟩⟩
  let m₀ := s.max' hs_ne
  have hm₀ : inIntersectingCells m₀ x y := (Finset.mem_filter.mp (Finset.max'_mem s hs_ne)).2
  have hm₀_succ : ¬ inIntersectingCells (m₀ + 1) x y := fun hsucc ↦ by
    have := Finset.le_max' s (m₀ + 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hbdd (m₀ + 1) hsucc), hsucc⟩); omega
  refine ⟨m₀, hm₀, hm₀_succ, le_antisymm (cellularSemimetric_le_of_inIntersectingCells hm₀) ?_⟩
  rw [cellularSemimetric_eq_sInf_inIntersectingCells]
  refine le_csInf ⟨(2 : ℝ)⁻¹ ^ m₀, m₀, hm₀, rfl⟩ fun _ ⟨m, hm, hr⟩ ↦ hr ▸
    pow_le_pow_of_le_one (by positivity) (by norm_num)
      (le_of_not_gt fun hgt ↦ hm₀_succ (inIntersectingCells_mono (Nat.succ_le_of_lt hgt) hm))

/-- Distinct points of the Sierpiński gasket have strictly positive cellular semimetric. -/
theorem cellularSemimetric_pos_of_ne {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ sierpinskiGasket) (hy : y ∈ sierpinskiGasket) (hne : x ≠ y) :
    0 < cellularSemimetric x y := by
  obtain ⟨m₀, _, _, heq⟩ := exists_max_inIntersectingCells hx hy hne; rw [heq]; positivity

private lemma mem_ifsCell_vertex_eq_replicate {k : ℕ} {v : Word (Fin 3)} (hv : v.length = k)
    {j : Fin 3} (hmem : sierpinskiVertex j ∈ ifsCell sierpinskiGasketIFS sierpinskiGasket v) :
    v = List.replicate k j := by
  induction k generalizing v with
  | zero => exact List.eq_nil_of_length_eq_zero hv
  | succ k ih =>
    cases v with | nil => simp at hv | cons a u =>
      rw [ifsCell_cons] at hmem
      have haj : a = j := by
        by_contra hne; exact sierpinskiVertex_notMem_image_of_ne hne
          (image_mono (ifsCell_subset_of_mapsTo image_sierpinskiGasket_subset u) hmem)
      subst haj; rcases hmem with ⟨z, hz, hfz⟩
      rw [List.replicate_succ, ih (Nat.succ.inj hv)
        (isInjectiveIFS_sierpinskiGasketIFS a (hfz.trans (sierpinskiGasketIFS_self a).symm) ▸ hz)]

private lemma wordMap_cons_replicate_apply (i j : Fin 3) (k : ℕ) (z : EuclideanSpace ℝ (Fin 2)) :
    wordMap sierpinskiGasketIFS (i :: List.replicate k j) z =
      ((2 : ℝ)⁻¹ ^ (k + 1)) • (z - sierpinskiVertex j) +
        sierpinskiGasketIFS i (sierpinskiVertex j) := by
  have hrep : wordMap sierpinskiGasketIFS (List.replicate k j) z =
      ((2 : ℝ)⁻¹ ^ k) • (z - sierpinskiVertex j) + sierpinskiVertex j := by
    induction k with | zero => simp | succ k ih =>
      rw [List.replicate_succ, wordMap_cons, Function.comp_apply, ih, sierpinskiGasketIFS_apply,
        pow_succ', show ((2 : ℝ)⁻¹) = (1 / 2 : ℝ) by norm_num]; module
  rw [wordMap_cons, Function.comp_apply, hrep, sierpinskiGasketIFS_apply,
    sierpinskiGasketIFS_apply, pow_succ', show ((2 : ℝ)⁻¹) = (1 / 2 : ℝ) by norm_num]; module

private lemma dist_wordMap_eq (w : Word (Fin 3)) (x y : EuclideanSpace ℝ (Fin 2)) :
    dist (wordMap sierpinskiGasketIFS w x) (wordMap sierpinskiGasketIFS w y) =
      (2 : ℝ)⁻¹ ^ w.length * dist x y := by
  induction w with | nil => simp | cons a w ih =>
    rw [wordMap_cons, Function.comp_apply, Function.comp_apply, dist_sierpinskiGasketIFS, ih,
      List.length_cons, pow_succ']; ring

private lemma split_common_prefix {α : Type*} :
    ∀ {w₁ w₂ : List α}, w₁.length = w₂.length → w₁ ≠ w₂ →
      ∃ (u v₁ v₂ : List α) (i j : α),
        i ≠ j ∧ v₁.length = v₂.length ∧ w₁ = u ++ i :: v₁ ∧ w₂ = u ++ j :: v₂
  | [], [], _, hne => (hne rfl).elim
  | a :: t₁, b :: t₂, hlen, hne => by
    by_cases hab : a = b
    · subst hab; obtain ⟨u, v₁, v₂, i, j, hij, hvlen, h1, h2⟩ :=
        split_common_prefix (Nat.succ.inj hlen) (fun h ↦ hne (congr_arg (a :: ·) h))
      exact ⟨a :: u, v₁, v₂, i, j, hij, hvlen, by simp [h1], by simp [h2]⟩
    · exact ⟨[], t₁, t₂, a, b, hab, Nat.succ.inj hlen, rfl, rfl⟩

private lemma norm_shift_ge_sqrt3_div_four {i j : Fin 3} (hij : i ≠ j)
    {a b : EuclideanSpace ℝ (Fin 2)} (hb : b ∈ sierpinskiTriangle)
    (hnot : sierpinskiBarycentric a j ≤ 1 / 2) :
    Real.sqrt 3 / 4 ≤ ‖(a - sierpinskiVertex j) - (b - sierpinskiVertex i)‖ := by
  have hbn := sierpinskiBarycentric_nonneg_iff.mpr hb j
  let d : Fin 3 → ℝ := fun r ↦ (sierpinskiBarycentric a r - sierpinskiBarycentric b r) +
    (if r = i then (1 : ℝ) else 0) - (if r = j then 1 else 0)
  have hd_sum : ∑ r : Fin 3, d r = 0 := by
    simp only [d, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, sum_sierpinskiBarycentric]; ring
  have hdj : d j ≤ -1 / 2 := by simp only [d, hij.symm, ↓reduceIte, add_zero]; linarith
  have hrest : ∑ r ∈ Finset.univ.erase j, d r = -d j := by
    linarith [Finset.add_sum_erase Finset.univ d (Finset.mem_univ j)]
  have hcs : (-d j) ^ 2 ≤ 2 * ∑ r ∈ Finset.univ.erase j, (d r) ^ 2 := by
    rw [← hrest, show (2 : ℝ) = ((Finset.univ.erase j).card : ℝ) by simp]
    exact sq_sum_le_card_mul_sum_sq
  have hsq_ge : 3 / 16 ≤ ‖(a - sierpinskiVertex j) - (b - sierpinskiVertex i)‖ ^ 2 := by
    rw [norm_sq_shift_eq_half_sum_sq]
    change (3 / 16 : ℝ) ≤ (1 / 2 : ℝ) * ∑ r : Fin 3, (d r) ^ 2
    rw [← Finset.add_sum_erase Finset.univ (fun r ↦ (d r) ^ 2) (Finset.mem_univ j)]; nlinarith
  have hrt : (Real.sqrt 3 / 4) ^ 2 = 3 / 16 := by rw [div_pow, sqrt3_sq]; norm_num
  nlinarith [norm_nonneg ((a - sierpinskiVertex j) - (b - sierpinskiVertex i)), sqrt3_pos]

/-- **Sharp bi-Lipschitz equivalence between Euclidean distance and `cellularSemimetric`**:
for all `x, y ∈ sierpinskiGasket`,
`(√3 / 4) * cellularSemimetric x y ≤ dist x y ≤ 2 * cellularSemimetric x y`. -/
theorem cellularSemimetric_bilipschitz {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ sierpinskiGasket) (hy : y ∈ sierpinskiGasket) :
    (Real.sqrt 3 / 4) * cellularSemimetric x y ≤ dist x y ∧
      dist x y ≤ 2 * cellularSemimetric x y := by
  by_cases hxy : x = y
  · subst hxy; simp [cellularSemimetric_self]
  obtain ⟨m₀, hm₀, hm₀_succ, hdcell⟩ := exists_max_inIntersectingCells hx hy hxy
  rw [hdcell]; refine ⟨?_, dist_le_two_mul_pow_of_inIntersectingCells hm₀⟩
  rcases hm₀ with ⟨w₁, hw₁, w₂, hw₂, hxw₁, hyw₂, p, hpw₁, hpw₂⟩
  have hw₁_len : w₁.length = m₀ := mem_wordsOfLength_iff.mp hw₁
  have hw₂_len : w₂.length = m₀ := mem_wordsOfLength_iff.mp hw₂
  have hne_w : w₁ ≠ w₂ := by
    rintro rfl; rcases hxw₁ with ⟨x', hx', rfl⟩; rcases hyw₂ with ⟨y', hy', rfl⟩
    rcases mem_iUnion.mp (iUnion_image_sierpinskiGasket.symm ▸ hx') with ⟨r, hxr⟩
    rcases mem_iUnion.mp (iUnion_image_sierpinskiGasket.symm ▸ hy') with ⟨s, hys⟩
    refine hm₀_succ ⟨w₁ ++ [r], by simp [mem_wordsOfLength_iff, hw₁_len], w₁ ++ [s],
      by simp [mem_wordsOfLength_iff, hw₁_len],
      by rw [ifsCell_append, ifsCell_singleton]; exact ⟨x', hxr, rfl⟩,
      by rw [ifsCell_append, ifsCell_singleton]; exact ⟨y', hys, rfl⟩,
      wordMap sierpinskiGasketIFS w₁ (sierpinskiGasketIFS r (sierpinskiVertex s)),
      by rw [ifsCell_append, ifsCell_singleton]
         exact ⟨_, mem_image_of_mem _ (sierpinskiVertex_mem_sierpinskiGasket s), rfl⟩,
      by rw [ifsCell_append, ifsCell_singleton, sierpinskiGasketIFS_vertex_symm]
         exact ⟨_, mem_image_of_mem _ (sierpinskiVertex_mem_sierpinskiGasket r), rfl⟩⟩
  obtain ⟨u, v₁, v₂, i, j, hij, hvlen, rfl, rfl⟩ :=
    split_common_prefix (hw₁_len.trans hw₂_len.symm) hne_w
  let k : ℕ := v₁.length
  have hm₀_eq : u.length + (k + 1) = m₀ := by
    simp only [List.length_append, List.length_cons] at hw₁_len; omega
  rcases hpw₁ with ⟨p₁, hp₁, hp₁_eq⟩; rcases hpw₂ with ⟨p₂, hp₂, hp₂_eq⟩
  rw [wordMap_append, Function.comp_apply] at hp₁_eq hp₂_eq
  have hp_eq := injective_wordMap isInjectiveIFS_sierpinskiGasketIFS u (hp₁_eq.trans hp₂_eq.symm)
  have hp_mid : wordMap sierpinskiGasketIFS (i :: v₁) p₁ =
      sierpinskiGasketIFS i (sierpinskiVertex j) := by
    simpa using (image_sierpinskiGasket_inter_eq hij).subset
      ⟨⟨_, ifsCell_subset_of_mapsTo image_sierpinskiGasket_subset v₁ ⟨p₁, hp₁, rfl⟩, rfl⟩,
       ⟨_, ifsCell_subset_of_mapsTo image_sierpinskiGasket_subset v₂ ⟨p₂, hp₂, rfl⟩, hp_eq.symm⟩⟩
  have hv₁_eq : v₁ = List.replicate k j := mem_ifsCell_vertex_eq_replicate rfl
    ⟨p₁, hp₁, isInjectiveIFS_sierpinskiGasketIFS i (by simpa [wordMap_cons] using hp_mid)⟩
  have hv₂_eq : v₂ = List.replicate k i := mem_ifsCell_vertex_eq_replicate hvlen.symm
    ⟨p₂, hp₂, isInjectiveIFS_sierpinskiGasketIFS j (by
      simpa [wordMap_cons] using
        (hp_eq.symm.trans (hp_mid.trans (sierpinskiGasketIFS_vertex_symm i j))))⟩
  rcases hxw₁ with ⟨a, haSG, hxa⟩; rcases hyw₂ with ⟨b, hbSG, hyb⟩
  have hnot_both : ¬ (a ∈ sierpinskiGasketIFS j '' sierpinskiGasket ∧
      b ∈ sierpinskiGasketIFS i '' sierpinskiGasket) := by
    rintro ⟨ha_j, hb_i⟩
    refine hm₀_succ ⟨(u ++ i :: v₁) ++ [j],
      mem_wordsOfLength_iff.mpr (by rw [List.length_append, hw₁_len]; rfl),
      (u ++ j :: v₂) ++ [i], mem_wordsOfLength_iff.mpr (by rw [List.length_append, hw₂_len]; rfl),
      by rw [ifsCell_append, ifsCell_singleton]; exact ⟨a, ha_j, hxa⟩,
      by rw [ifsCell_append, ifsCell_singleton]; exact ⟨b, hb_i, hyb⟩,
      wordMap sierpinskiGasketIFS u (sierpinskiGasketIFS i (sierpinskiVertex j)),
      by rw [ifsCell_append, ifsCell_singleton]; exact ⟨sierpinskiVertex j,
           ⟨_, sierpinskiVertex_mem_sierpinskiGasket j, sierpinskiGasketIFS_self j⟩,
           by rw [wordMap_append, Function.comp_apply, hv₁_eq, wordMap_cons_replicate_apply,
               sub_self, smul_zero, zero_add]⟩,
      by rw [ifsCell_append, ifsCell_singleton]; exact ⟨sierpinskiVertex i,
           ⟨_, sierpinskiVertex_mem_sierpinskiGasket i, sierpinskiGasketIFS_self i⟩,
           by rw [wordMap_append, Function.comp_apply, hv₂_eq, wordMap_cons_replicate_apply,
               sub_self, smul_zero, zero_add, sierpinskiGasketIFS_vertex_symm]⟩⟩
  rw [show dist x y = (2 : ℝ)⁻¹ ^ m₀ * ‖(a - sierpinskiVertex j) - (b - sierpinskiVertex i)‖ by
    rw [← hxa, ← hyb, wordMap_append, wordMap_append, Function.comp_apply, Function.comp_apply,
      dist_wordMap_eq, hv₁_eq, hv₂_eq, wordMap_cons_replicate_apply, wordMap_cons_replicate_apply,
      sierpinskiGasketIFS_vertex_symm j i, dist_add_right, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (by positivity), ← mul_assoc, ← pow_add, hm₀_eq],
    mul_comm (Real.sqrt 3 / 4)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hbary_le_half : ∀ {c : EuclideanSpace ℝ (Fin 2)} {t : Fin 3}, c ∈ sierpinskiGasket →
      c ∉ sierpinskiGasketIFS t '' sierpinskiGasket →
      sierpinskiBarycentric c t ≤ 1 / 2 := fun {c t} hc hnot ↦ by
    rcases mem_iUnion.mp (iUnion_image_sierpinskiGasket.symm ▸ hc) with ⟨r, c', hc', rfl⟩
    have hrt : r ≠ t := fun h ↦ hnot (h ▸ ⟨c', hc', rfl⟩)
    rw [sierpinskiBarycentric_ifs]; simp only [hrt.symm, ↓reduceIte, add_zero]
    linarith [(Finset.single_le_sum (fun s _ ↦ sierpinskiBarycentric_nonneg_iff.mpr
      (sierpinskiGasket_subset_sierpinskiTriangle hc') s) (Finset.mem_univ t)).trans_eq
      (sum_sierpinskiBarycentric c')]
  by_cases ha_j : a ∈ sierpinskiGasketIFS j '' sierpinskiGasket
  · rw [norm_sub_rev]; exact norm_shift_ge_sqrt3_div_four hij.symm
      (sierpinskiGasket_subset_sierpinskiTriangle haSG)
      (hbary_le_half hbSG fun hbi ↦ hnot_both ⟨ha_j, hbi⟩)
  · exact norm_shift_ge_sqrt3_div_four hij (sierpinskiGasket_subset_sierpinskiTriangle hbSG)
      (hbary_le_half haSG ha_j)

private lemma unique_two_cell_of_bary_lt_half {r s : Fin 3} {z : EuclideanSpace ℝ (Fin 2)}
    (h1 : ∀ d ≠ r, sierpinskiBarycentric (sierpinskiGasketIFS r (sierpinskiGasketIFS s z)) d <
      1 / 2)
    (h2 : ∀ d ≠ s, sierpinskiBarycentric (sierpinskiGasketIFS s z) d < 1 / 2)
    {w : Word (Fin 3)} (hw : w ∈ wordsOfLength (Fin 3) 2)
    (hmem : sierpinskiGasketIFS r (sierpinskiGasketIFS s z) ∈
      ifsCell sierpinskiGasketIFS sierpinskiGasket w) : w = [r, s] := by
  rcases List.length_eq_two.mp (mem_wordsOfLength_iff.mp hw) with ⟨a, b, rfl⟩
  rw [ifsCell_cons, ifsCell_singleton] at hmem; rcases hmem with ⟨u, ⟨v, hv, rfl⟩, huv⟩
  have hstep : ∀ {c d : Fin 3} {q t : EuclideanSpace ℝ (Fin 2)}, t ∈ sierpinskiGasket →
      (∀ e ≠ c, sierpinskiBarycentric q e < 1 / 2) → sierpinskiGasketIFS d t = q → d = c :=
    fun {c d q t} ht hlt hqt ↦ by
      by_contra hne
      have hge : 1 / 2 ≤ sierpinskiBarycentric q d := by
        rw [← hqt, sierpinskiBarycentric_ifs]; simp only [↓reduceIte]
        linarith [sierpinskiBarycentric_nonneg_iff.mpr
          (sierpinskiGasket_subset_sierpinskiTriangle ht) d]
      linarith [hlt d hne]
  have har : a = r := hstep (image_sierpinskiGasket_subset b ⟨v, hv, rfl⟩) h1 huv
  subst har; rw [hstep hv h2 (isInjectiveIFS_sierpinskiGasketIFS a huv)]

private lemma two_cells_disjoint_of_ne {a b c d : Fin 3} (hab : a ≠ b) (hcb : c ≠ b) :
    ¬ (ifsCell sierpinskiGasketIFS sierpinskiGasket [a, c] ∩
        ifsCell sierpinskiGasketIFS sierpinskiGasket [b, d]).Nonempty := by
  rintro ⟨z, hz₁, hz₂⟩
  have hz_eq : z = sierpinskiGasketIFS a (sierpinskiVertex b) := by
    rw [ifsCell_cons] at hz₁ hz₂; simpa using (image_sierpinskiGasket_inter_eq hab).subset
      ⟨image_mono (ifsCell_subset_of_mapsTo image_sierpinskiGasket_subset [c]) hz₁,
       image_mono (ifsCell_subset_of_mapsTo image_sierpinskiGasket_subset [d]) hz₂⟩
  rw [hz_eq, ifsCell_cons, ifsCell_singleton] at hz₁; rcases hz₁ with ⟨u, hu, hfu⟩
  exact sierpinskiVertex_notMem_image_of_ne hcb (isInjectiveIFS_sierpinskiGasketIFS a hfu ▸ hu)

private lemma cellularSemimetric_eq_half_of_not_two {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ sierpinskiGasket) (hy : y ∈ sierpinskiGasket)
    (hnot2 : ¬ inIntersectingCells 2 x y) : cellularSemimetric x y = 1 / 2 := by
  refine le_antisymm (cellularSemimetric_le_half x y) ?_
  rw [cellularSemimetric_eq_sInf_inIntersectingCells]
  refine le_csInf ⟨(2 : ℝ)⁻¹ ^ 1, 1, inIntersectingCells_one hx hy, rfl⟩ fun _ ⟨m, hm, hr⟩ ↦ ?_
  have hle : (2 : ℝ)⁻¹ ^ 1 ≤ (2 : ℝ)⁻¹ ^ m := pow_le_pow_of_le_one (by positivity)
    (by norm_num : (2 : ℝ)⁻¹ ≤ 1)
    (Nat.lt_succ_iff.mp (by by_contra h; exact hnot2 (inIntersectingCells_mono (not_lt.mp h) hm)))
  rw [hr, one_div]; simpa only [pow_one] using hle

/-- **Failure of the triangle inequality for `cellularSemimetric`**: explicit points
`p₀, x, y ∈ SG` satisfy `d_cell(p₀, x) ≤ 1/4`, `d_cell(x, y) ≤ 1/8`, and `d_cell(p₀, y) = 1/2`,
so `d_cell(p₀, x) + d_cell(x, y) < d_cell(p₀, y)`. -/
theorem exists_cellularSemimetric_triangle_fail :
    ∃ p₀ ∈ sierpinskiGasket, ∃ x ∈ sierpinskiGasket, ∃ y ∈ sierpinskiGasket,
      cellularSemimetric p₀ x ≤ 1 / 4 ∧ cellularSemimetric x y ≤ 1 / 8 ∧
      cellularSemimetric p₀ y = 1 / 2 ∧
      cellularSemimetric p₀ x + cellularSemimetric x y < cellularSemimetric p₀ y := by
  let p₀ := sierpinskiVertex 0; let p₁ := sierpinskiVertex 1
  let x := sierpinskiGasketIFS 0 (sierpinskiGasketIFS 1 (sierpinskiGasketIFS 1 p₀))
  let y := sierpinskiGasketIFS 1 (sierpinskiGasketIFS 0 (sierpinskiGasketIFS 0 p₁))
  have hp₀ := sierpinskiVertex_mem_sierpinskiGasket 0
  have hp₁ := sierpinskiVertex_mem_sierpinskiGasket 1
  have hx : x ∈ sierpinskiGasket :=
    ifsCell_subset_of_mapsTo image_sierpinskiGasket_subset [0, 1, 1] ⟨p₀, hp₀, rfl⟩
  have hy : y ∈ sierpinskiGasket :=
    ifsCell_subset_of_mapsTo image_sierpinskiGasket_subset [1, 0, 0] ⟨p₁, hp₁, rfl⟩
  have hpx : cellularSemimetric p₀ x ≤ 1 / 4 := (cellularSemimetric_le_of_inIntersectingCells
    ⟨[0, 0], rfl, [0, 1], rfl, ⟨p₀, hp₀, by simp [p₀, wordMap_cons]⟩,
     ⟨sierpinskiGasketIFS 1 p₀, image_sierpinskiGasket_subset 1 ⟨p₀, hp₀, rfl⟩, rfl⟩,
     sierpinskiGasketIFS 0 (sierpinskiGasketIFS 0 p₁), ⟨p₁, hp₁, rfl⟩, ⟨p₀, hp₀, by
       dsimp only [p₀, p₁]
       rw [wordMap_cons, wordMap_singleton, Function.comp_apply,
         sierpinskiGasketIFS_vertex_symm]⟩⟩).trans_eq (by norm_num)
  have hxy : cellularSemimetric x y ≤ 1 / 8 := (cellularSemimetric_le_of_inIntersectingCells
    ⟨[0, 1, 1], rfl, [1, 0, 0], rfl, ⟨p₀, hp₀, rfl⟩, ⟨p₁, hp₁, rfl⟩, sierpinskiGasketIFS 0 p₁,
     ⟨p₁, hp₁, by
       dsimp only [p₁]
       rw [wordMap_cons, wordMap_cons, wordMap_singleton, Function.comp_apply,
         Function.comp_apply, sierpinskiGasketIFS_self, sierpinskiGasketIFS_self]⟩,
     ⟨p₀, hp₀, by
       dsimp only [p₀, p₁]
       rw [wordMap_cons, wordMap_cons, wordMap_singleton, Function.comp_apply,
         Function.comp_apply, sierpinskiGasketIFS_self, sierpinskiGasketIFS_self,
         sierpinskiGasketIFS_vertex_symm]⟩⟩).trans_eq (by norm_num)
  have hnot2 : ¬ inIntersectingCells 2 p₀ y := by
    rintro ⟨w₁, hw₁, w₂, hw₂, h1, h2, hinter⟩
    have hw₁_eq : w₁ = [0, 0] := mem_ifsCell_vertex_eq_replicate (mem_wordsOfLength_iff.mp hw₁) h1
    have hw₂_eq : w₂ = [1, 0] := unique_two_cell_of_bary_lt_half
      (fun d hd ↦ by fin_cases d <;> (try exact (hd rfl).elim) <;>
        (simp only [p₁, sierpinskiBarycentric_ifs, sierpinskiBarycentric_vertex]; norm_num))
      (fun d hd ↦ by fin_cases d <;> (try exact (hd rfl).elim) <;>
        (simp only [p₁, sierpinskiBarycentric_ifs, sierpinskiBarycentric_vertex]; norm_num)) hw₂ h2
    subst hw₁_eq hw₂_eq
    exact two_cells_disjoint_of_ne (by decide : (0 : Fin 3) ≠ 1) (by decide) hinter
  have hpy := cellularSemimetric_eq_half_of_not_two hp₀ hy hnot2
  exact ⟨p₀, hp₀, x, hx, y, hy, hpx, hxy, hpy, by linarith⟩

/-- **Erratum counterexample for the lower bi-Lipschitz constant**: `(1 / 2) d_cell(x, y) ≤ |x - y|`
fails on `sierpinskiGasket`: there exist explicit points `x, y ∈ SG` with `d_cell(x, y) = 1 / 2`
and `dist x y < (1 / 2) * d_cell(x, y)`. -/
theorem exists_dist_lt_half_cellularSemimetric :
    ∃ x ∈ sierpinskiGasket, ∃ y ∈ sierpinskiGasket,
      cellularSemimetric x y = 1 / 2 ∧ dist x y < (1 / 2 : ℝ) * cellularSemimetric x y := by
  let p₂ := sierpinskiVertex 2
  let a' := sierpinskiGasketIFS 1 (sierpinskiGasketIFS 1 (sierpinskiGasketIFS 1 p₂))
  let x := sierpinskiGasketIFS 0 (sierpinskiGasketIFS 2 a')
  let y := sierpinskiGasketIFS 1 (sierpinskiGasketIFS 0 (sierpinskiGasketIFS 0 p₂))
  have hp₂ := sierpinskiVertex_mem_sierpinskiGasket 2
  have hx : x ∈ sierpinskiGasket :=
    ifsCell_subset_of_mapsTo image_sierpinskiGasket_subset [0, 2, 1, 1, 1] ⟨p₂, hp₂, rfl⟩
  have hy : y ∈ sierpinskiGasket :=
    ifsCell_subset_of_mapsTo image_sierpinskiGasket_subset [1, 0, 0] ⟨p₂, hp₂, rfl⟩
  have hnot2 : ¬ inIntersectingCells 2 x y := by
    rintro ⟨w₁, hw₁, w₂, hw₂, h1, h2, hinter⟩
    have hw₁_eq : w₁ = [0, 2] := unique_two_cell_of_bary_lt_half
      (fun d hd ↦ by fin_cases d <;> (try exact (hd rfl).elim) <;>
        (simp only [a', p₂, sierpinskiBarycentric_ifs, sierpinskiBarycentric_vertex]; norm_num))
      (fun d hd ↦ by fin_cases d <;> (try exact (hd rfl).elim) <;>
        (simp only [a', p₂, sierpinskiBarycentric_ifs, sierpinskiBarycentric_vertex]; norm_num))
      hw₁ h1
    have hw₂_eq : w₂ = [1, 0] := unique_two_cell_of_bary_lt_half
      (fun d hd ↦ by fin_cases d <;> (try exact (hd rfl).elim) <;>
        (simp only [p₂, sierpinskiBarycentric_ifs, sierpinskiBarycentric_vertex]; norm_num))
      (fun d hd ↦ by fin_cases d <;> (try exact (hd rfl).elim) <;>
        (simp only [p₂, sierpinskiBarycentric_ifs, sierpinskiBarycentric_vertex]; norm_num)) hw₂ h2
    subst hw₁_eq hw₂_eq
    exact two_cells_disjoint_of_ne (by decide : (0 : Fin 3) ≠ 1) (by decide) hinter
  have hdcell := cellularSemimetric_eq_half_of_not_two hx hy hnot2
  have hdist_sq : dist x y ^ 2 = 61 / 1024 := by
    rw [dist_eq_norm, norm_sq_eq_half_sum_sq_bary, Fin.sum_univ_three]
    simp only [x, y, a', p₂, sierpinskiBarycentric_ifs, sierpinskiBarycentric_vertex]; norm_num
  exact ⟨x, hx, y, hy, hdcell, by rw [hdcell]; nlinarith [dist_nonneg (x := x) (y := y), hdist_sq]⟩

/-- Closed `ε`-ball `{y ∈ SG | d_cell(x, y) ≤ ε}` for the cellular semimetric on `SG`. -/
def cellularBall (x : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y ∈ sierpinskiGasket | cellularSemimetric x y ≤ ε}

@[simp, grind =]
lemma mem_cellularBall_iff {x y : EuclideanSpace ℝ (Fin 2)} {ε : ℝ} :
    y ∈ cellularBall x ε ↔ y ∈ sierpinskiGasket ∧ cellularSemimetric x y ≤ ε := Iff.rfl

/-- For `x ∈ SG` and `ε > 0`, `cellularBall x ε` is a finite union of `m`-cells. -/
theorem isCompact_cellularBall {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ sierpinskiGasket)
    {ε : ℝ} (hε : 0 < ε) : IsCompact (cellularBall x ε) := by
  classical
  have hex : ∃ m : ℕ, (2 : ℝ)⁻¹ ^ m ≤ ε :=
    let ⟨m, hm⟩ := ((tendsto_order.mp (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (2 : ℝ)⁻¹ < 1))).2 ε hε).exists; ⟨m, hm.le⟩
  let m := Nat.find hex
  have hm_le : (2 : ℝ)⁻¹ ^ m ≤ ε := Nat.find_spec hex
  have hm_min : ∀ k < m, ε < (2 : ℝ)⁻¹ ^ k := fun k hk ↦ not_le.mp (Nat.find_min hex hk)
  rw [show cellularBall x ε = ⋃ w₁ ∈ wordsOfLengthFinset (Fin 3) m,
      ⋃ w₂ ∈ wordsOfLengthFinset (Fin 3) m,
        ⋃ (_ : x ∈ ifsCell sierpinskiGasketIFS sierpinskiGasket w₁ ∧
          (ifsCell sierpinskiGasketIFS sierpinskiGasket w₁ ∩
            ifsCell sierpinskiGasketIFS sierpinskiGasket w₂).Nonempty),
          ifsCell sierpinskiGasketIFS sierpinskiGasket w₂ by
    ext y; simp only [mem_cellularBall_iff, mem_iUnion]
    refine ⟨fun ⟨hy, hle⟩ ↦ ?_, fun ⟨w₁, hw₁, w₂, hw₂, ⟨hx₁, hinter⟩, hy₂⟩ ↦
      ⟨ifsCell_subset_of_mapsTo image_sierpinskiGasket_subset w₂ hy₂,
       (cellularSemimetric_le_of_inIntersectingCells
         ⟨w₁, mem_wordsOfLength_iff.mpr (mem_wordsOfLengthFinset_iff.mp hw₁), w₂,
          mem_wordsOfLength_iff.mpr (mem_wordsOfLengthFinset_iff.mp hw₂),
          hx₁, hy₂, hinter⟩).trans hm_le⟩⟩
    have hin : inIntersectingCells m x y := by
      by_cases hxy : x = y
      · subst hxy; rcases mem_iUnion₂.mp (attractor_eq_iUnion_ifsCell
          iUnion_image_sierpinskiGasket.symm m ▸ hx) with ⟨w, hw, hxw⟩
        exact ⟨w, hw, w, hw, hxw, hxw, x, hxw, hxw⟩
      · obtain ⟨m₀, hm₀, _, hd⟩ := exists_max_inIntersectingCells hx hy hxy; rw [hd] at hle
        exact inIntersectingCells_mono (le_of_not_gt fun hgt ↦ (hm_min m₀ hgt).not_ge hle) hm₀
    rcases hin with ⟨w₁, hw₁, w₂, hw₂, hx₁, hy₂, hinter⟩
    exact ⟨w₁, mem_wordsOfLengthFinset_iff.mpr (mem_wordsOfLength_iff.mp hw₁),
      w₂, mem_wordsOfLengthFinset_iff.mpr (mem_wordsOfLength_iff.mp hw₂), ⟨hx₁, hinter⟩, hy₂⟩]
  refine (wordsOfLengthFinset (Fin 3) m).finite_toSet.isCompact_biUnion fun w₁ _ ↦
    (wordsOfLengthFinset (Fin 3) m).finite_toSet.isCompact_biUnion fun w₂ _ ↦ ?_
  by_cases h : x ∈ ifsCell sierpinskiGasketIFS sierpinskiGasket w₁ ∧
      (ifsCell sierpinskiGasketIFS sierpinskiGasket w₁ ∩
        ifsCell sierpinskiGasketIFS sierpinskiGasket w₂).Nonempty
  · simpa [h] using isCompact_ifsCell isHyperbolicIFSWith_sierpinskiGasketIFS.continuous
      isCompact_sierpinskiGasket w₂
  · simp [h]

/-- For `x ∈ SG` and `ε > 0`, `cellularBall x ε` has strictly positive `sierpinskiMeasure`. -/
theorem sierpinskiMeasure_cellularBall_pos {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ sierpinskiGasket) {ε : ℝ} (hε : 0 < ε) :
    0 < sierpinskiMeasure (cellularBall x ε) := by
  obtain ⟨m, hm⟩ := ((tendsto_order.mp (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    (by norm_num : (2 : ℝ)⁻¹ < 1))).2 ε hε).exists
  rcases mem_iUnion₂.mp (attractor_eq_iUnion_ifsCell iUnion_image_sierpinskiGasket.symm m ▸ hx)
    with ⟨w, hw, hxw⟩
  have hsub : ifsCell sierpinskiGasketIFS sierpinskiGasket w ⊆ cellularBall x ε := fun y hy ↦
    ⟨ifsCell_subset_of_mapsTo image_sierpinskiGasket_subset w hy,
      (cellularSemimetric_le_of_inIntersectingCells ⟨w, hw, w, hw, hxw, hy, x, hxw, hxw⟩).trans
        hm.le⟩
  have hcell_real :
      0 < sierpinskiMeasure.real (ifsCell sierpinskiGasketIFS sierpinskiGasket w) := by
    rw [isSelfSimilarMeasure_sierpinskiMeasure.measureReal_ifsCell
      isHyperbolicIFSWith_sierpinskiGasketIFS.continuous isCompact_sierpinskiGasket
      isCodingMap_sierpinskiGasketIFS isInjectiveIFS_sierpinskiGasketIFS w]
    exact wordProd_pos (fun _ ↦ by norm_num) w
  exact (ENNReal.toReal_pos_iff.mp hcell_real).1.trans_le (measure_mono hsub)

/-- Cellular averaging Laplacian on the Sierpiński gasket. -/
def cellularAveragingLaplacian (μ : Measure (EuclideanSpace ℝ (Fin 2))) (ε : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  averagingLaplacianSet μ (fun z ↦ cellularBall z ε) f x

@[simp, grind =]
lemma cellularAveragingLaplacian_apply (μ : Measure (EuclideanSpace ℝ (Fin 2))) (ε : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    cellularAveragingLaplacian μ ε f x =
      (μ.real (cellularBall x ε))⁻¹ * ∫ y in cellularBall x ε, (f y - f x) ∂μ := rfl

lemma cellularAveragingLaplacian_const (μ : Measure (EuclideanSpace ℝ (Fin 2))) (ε c : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : cellularAveragingLaplacian μ ε (fun _ ↦ c) x = 0 := by simp

/-- For any measure supported on `sierpinskiGasket`, `cellularAveragingLaplacian` agrees with
averaging over `{y | cellularSemimetric x y ≤ ε}`. -/
theorem cellularAveragingLaplacian_eq_unrestricted {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    (hμ : μ sierpinskiGasketᶜ = 0) (ε : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    cellularAveragingLaplacian μ ε f x =
      averagingLaplacianSet μ (fun z ↦ {y | cellularSemimetric z y ≤ ε}) f x := by
  have hae : cellularBall x ε =ᵐ[μ] {y | cellularSemimetric x y ≤ ε} := by
    filter_upwards [ae_iff.mpr hμ] with y hy; simp [cellularBall, hy]
  rw [cellularAveragingLaplacian_apply, averagingLaplacianSet_apply,
    Measure.real, measure_congr hae, ← Measure.real, setIntegral_congr_set hae]

/-- Cellular `ε`-neighborhood indices `{j : Fin n | cellularSemimetric x (S j) ≤ ε}`. -/
def cellularNeighborFinset {n : ℕ} (S : Fin n → EuclideanSpace ℝ (Fin 2)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun j ↦ cellularSemimetric x (S j) ≤ ε

@[simp, grind =]
lemma mem_cellularNeighborFinset_iff {n : ℕ} {S : Fin n → EuclideanSpace ℝ (Fin 2)} {ε : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {j : Fin n} :
    j ∈ cellularNeighborFinset S ε x ↔ cellularSemimetric x (S j) ≤ ε := by
  classical simp [cellularNeighborFinset]

/-- Deterministic cellular graph Laplacian on `S : Fin n → ℝ²` (guarded by `0` when empty). -/
def cellularGraphLaplacian {n : ℕ} (S : Fin n → EuclideanSpace ℝ (Fin 2)) (ε : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((cellularNeighborFinset S ε x).card : ℝ)⁻¹ *
    ∑ j ∈ cellularNeighborFinset S ε x, (f (S j) - f x)

@[simp, grind =]
lemma cellularGraphLaplacian_apply {n : ℕ} (S : Fin n → EuclideanSpace ℝ (Fin 2)) (ε : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    cellularGraphLaplacian S ε f x = ((cellularNeighborFinset S ε x).card : ℝ)⁻¹ *
      ∑ j ∈ cellularNeighborFinset S ε x, (f (S j) - f x) := rfl

lemma cellularGraphLaplacian_const {n : ℕ} (S : Fin n → EuclideanSpace ℝ (Fin 2)) (ε c : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : cellularGraphLaplacian S ε (fun _ ↦ c) x = 0 := by simp

/-- Cellular random graph Laplacian on `SG` with `≤ ε` neighborhood and `f (S j ω) - f x`
summand. -/
def cellularRandomGraphLaplacian {Ω : Type*} {n : ℕ} (S : Fin n → Ω → EuclideanSpace ℝ (Fin 2))
    (ε : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) (ω : Ω) : ℝ :=
  cellularGraphLaplacian (fun j ↦ S j ω) ε f x

@[simp, grind =]
lemma cellularRandomGraphLaplacian_apply {Ω : Type*} {n : ℕ}
    (S : Fin n → Ω → EuclideanSpace ℝ (Fin 2)) (ε : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) (ω : Ω) :
    cellularRandomGraphLaplacian S ε f x ω =
      ((cellularNeighborFinset (fun j ↦ S j ω) ε x).card : ℝ)⁻¹ *
        ∑ j ∈ cellularNeighborFinset (fun j ↦ S j ω) ε x, (f (S j ω) - f x) := rfl

lemma cellularRandomGraphLaplacian_const {Ω : Type*} {n : ℕ}
    (S : Fin n → Ω → EuclideanSpace ℝ (Fin 2)) (ε c : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (ω : Ω) : cellularRandomGraphLaplacian S ε (fun _ ↦ c) x ω = 0 := by simp

end CellularSemimetricAnalysis

end Papers.arxiv_2406_19510

end
