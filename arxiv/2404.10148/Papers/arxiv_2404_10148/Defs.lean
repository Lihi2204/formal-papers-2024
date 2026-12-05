module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tvrtko Tadić, Cassiano Becker, Jennifer
   Neville, "Node Similarities under Random Projections: Limits and Pathological Cases",
   arXiv:2404.10148 (v1), https://arxiv.org/abs/2404.10148. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.JohnsonLindenstrauss
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Shared Definitions and Canonical Carriers for `arXiv:2404.10148v1`

This module defines the shared mathematical objects used throughout the formalization of
*Node Similarities under Random Projections: Limits and Pathological Cases*
(`arXiv:2404.10148v1`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

* `Papers.«arxiv-2404.10148».cosineSimilarity`, `Papers.«arxiv-2404.10148».unitVec`: cosine
  similarity and unit normalization on real inner product spaces.
* `Papers.«arxiv-2404.10148».unnormalizedProjLinearMap`: unnormalized `q × n` Gaussian matrix map
  `Q = √q · R`, paired with `ProbabilityTheory.gaussianProjectionLinearMap` and
  `ProbabilityTheory.jlGaussianMatrixMeasure`.
* `Papers.«arxiv-2404.10148».AsymptoticallyNormal`: `Y_q ~ᵃ N(μ, σ²/q)` convergence in
  distribution (`TendstoInDistribution`).
* `Papers.«arxiv-2404.10148».adjDegree`, `Papers.«arxiv-2404.10148».twoHopConn`,
  `Papers.«arxiv-2404.10148».matRowVec`, `Papers.«arxiv-2404.10148».rowVecA`,
  `Papers.«arxiv-2404.10148».rowVecT`, `Papers.«arxiv-2404.10148».transitionMatrix`,
  `Papers.«arxiv-2404.10148».graphGamma`, `Papers.«arxiv-2404.10148».lowDegreeSet`,
  `Papers.«arxiv-2404.10148».highDegreeSet`: weighted graph adjacency and degree structures.
* `Papers.«arxiv-2404.10148».nodeRelevance`, `Papers.«arxiv-2404.10148».rpNodeRelevance`,
  `Papers.«arxiv-2404.10148».cosineNodeRelevance`,
  `Papers.«arxiv-2404.10148».rpCosineNodeRelevance`, `Papers.«arxiv-2404.10148».rankScore`,
  `Papers.«arxiv-2404.10148».dcgAt`, `Papers.«arxiv-2404.10148».ndcgAt`: node relevance and
  ranking metrics.

## Source correspondence

* `paper_main_part.tex` (§2–§3, lines 150–241, 264–265, 417–424).
* `paper_appendix.tex` (§A.1, lines 250–284, 321–325).

## Formalization notes

None in this definitions module.
-/

public section

namespace Papers.arxiv_2404_10148

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal RealInnerProductSpace Topology

/-! ### 1. Cosine similarity and unit vector normalization -/

section CosineSimilarity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cosine similarity `⟪x, y⟫ / (‖x‖ * ‖y‖)` between vectors `x, y : E` in a real inner product
space, returning `0` if either vector is `0`. -/
noncomputable def cosineSimilarity (x y : E) : ℝ :=
  ⟪x, y⟫ / (‖x‖ * ‖y‖)

/-- Definitional formula for `cosineSimilarity`. -/
lemma cosineSimilarity_def (x y : E) :
    cosineSimilarity x y = ⟪x, y⟫ / (‖x‖ * ‖y‖) := by rfl

/-- Unit normalization `‖x‖⁻¹ • x` (returning `0` when `x = 0`). -/
noncomputable def unitVec (x : E) : E :=
  ‖x‖⁻¹ • x

/-- Definitional formula for `unitVec`. -/
lemma unitVec_def (x : E) : unitVec x = ‖x‖⁻¹ • x := by rfl

@[simp] lemma unitVec_zero : unitVec (0 : E) = 0 := by simp [unitVec]

lemma norm_unitVec_of_ne_zero {x : E} (hx : x ≠ 0) : ‖unitVec x‖ = 1 := by
  rw [unitVec_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

lemma unitVec_ne_zero_of_ne_zero {x : E} (hx : x ≠ 0) : unitVec x ≠ 0 := by
  intro h
  have h1 := norm_unitVec_of_ne_zero hx
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

lemma inner_unitVec_eq_cosineSimilarity (x y : E) :
    ⟪unitVec x, unitVec y⟫ = cosineSimilarity x y := by
  simp only [unitVec_def, inner_smul_left, inner_smul_right, conj_trivial, cosineSimilarity_def]
  ring

lemma cosineSimilarity_symm (x y : E) :
    cosineSimilarity x y = cosineSimilarity y x := by
  simp only [cosineSimilarity_def, real_inner_comm, mul_comm]

@[simp] lemma cosineSimilarity_zero_left (y : E) : cosineSimilarity (0 : E) y = 0 := by
  simp [cosineSimilarity_def]

@[simp] lemma cosineSimilarity_zero_right (x : E) : cosineSimilarity x (0 : E) = 0 := by
  simp [cosineSimilarity_def]

lemma cosineSimilarity_self_of_ne_zero {x : E} (hx : x ≠ 0) :
    cosineSimilarity x x = 1 := by
  rw [cosineSimilarity_def, real_inner_self_eq_norm_sq, sq, div_self]
  exact mul_ne_zero (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hx)

lemma cosineSimilarity_smul_left_pos {c : ℝ} (hc : 0 < c) (x y : E) :
    cosineSimilarity (c • x) y = cosineSimilarity x y := by
  rw [cosineSimilarity_def, cosineSimilarity_def, inner_smul_left, conj_trivial,
    norm_smul, Real.norm_of_nonneg hc.le]
  have hc0 : c ≠ 0 := hc.ne'
  field_simp [hc0]

lemma cosineSimilarity_smul_right_pos {c : ℝ} (hc : 0 < c) (x y : E) :
    cosineSimilarity x (c • y) = cosineSimilarity x y := by
  rw [cosineSimilarity_symm, cosineSimilarity_smul_left_pos hc, cosineSimilarity_symm]

lemma cosineSimilarity_smul_left_neg {c : ℝ} (hc : c < 0) (x y : E) :
    cosineSimilarity (c • x) y = -cosineSimilarity x y := by
  rw [cosineSimilarity_def, cosineSimilarity_def, inner_smul_left, conj_trivial,
    norm_smul, Real.norm_of_nonpos hc.le]
  have hc0 : c ≠ 0 := hc.ne
  field_simp [hc0]

lemma cosineSimilarity_unitVec (x y : E) :
    cosineSimilarity (unitVec x) (unitVec y) = cosineSimilarity x y := by
  by_cases hx : x = 0
  · subst hx; simp
  by_cases hy : y = 0
  · subst hy; simp
  rw [unitVec_def, unitVec_def,
    cosineSimilarity_smul_left_pos (inv_pos.mpr (norm_pos_iff.mpr hx)),
    cosineSimilarity_smul_right_pos (inv_pos.mpr (norm_pos_iff.mpr hy))]

lemma abs_cosineSimilarity_le_one (x y : E) : |cosineSimilarity x y| ≤ 1 := by
  by_cases hx : x = 0
  · subst hx; simp
  by_cases hy : y = 0
  · subst hy; simp
  rw [cosineSimilarity_def, abs_div, abs_of_nonneg (mul_nonneg (norm_nonneg x) (norm_nonneg y))]
  exact div_le_one_of_le₀ (abs_real_inner_le_norm x y)
    (mul_nonneg (norm_nonneg x) (norm_nonneg y))

lemma cosineSimilarity_mem_Icc (x y : E) : cosineSimilarity x y ∈ Set.Icc (-1 : ℝ) 1 :=
  abs_le.mp (abs_cosineSimilarity_le_one x y)

lemma cosineSimilarity_eq_one_iff {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    cosineSimilarity x y = 1 ↔ ∃ α : ℝ, 0 < α ∧ x = α • y := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hn : 0 < ‖x‖ * ‖y‖ := mul_pos hx0 hy0
  rw [cosineSimilarity_def, div_eq_one_iff_eq hn.ne', inner_eq_norm_mul_iff_real]
  refine ⟨fun hxy ↦ ⟨‖x‖ / ‖y‖, div_pos hx0 hy0, ?_⟩, fun ⟨α, hα, hxy⟩ ↦ ?_⟩
  · have h1 : x = (‖y‖⁻¹ * ‖x‖) • y := by
      calc x = ‖y‖⁻¹ • (‖y‖ • x) := by rw [smul_smul, inv_mul_cancel₀ hy0.ne', one_smul]
        _ = ‖y‖⁻¹ • (‖x‖ • y) := by rw [hxy]
        _ = (‖y‖⁻¹ * ‖x‖) • y := by rw [smul_smul]
    simpa [div_eq_mul_inv, mul_comm] using h1
  · rw [hxy, norm_smul, Real.norm_of_nonneg hα.le, smul_smul, mul_comm ‖y‖ α]

lemma cosineSimilarity_eq_neg_one_iff {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    cosineSimilarity x y = -1 ↔ ∃ α : ℝ, 0 < α ∧ x = -(α • y) := by
  have h1 : cosineSimilarity x y = -1 ↔ cosineSimilarity (-x) y = 1 := by
    rw [cosineSimilarity_def, cosineSimilarity_def, inner_neg_left, norm_neg, neg_div]
    constructor <;> intro h <;> linarith
  rw [h1, cosineSimilarity_eq_one_iff (neg_ne_zero.mpr hx) hy]
  constructor
  · rintro ⟨α, hα, hxy⟩
    exact ⟨α, hα, by rw [← neg_neg x, hxy]⟩
  · rintro ⟨α, hα, hxy⟩
    exact ⟨α, hα, by rw [hxy, neg_neg]⟩

end CosineSimilarity

/-! ### 2. Unnormalized and normalized random projection maps -/

section RandomProjectionMaps

/-- Unnormalized `q × n` linear projection map `v ↦ Q v` in `EuclideanSpace`, related to
`ProbabilityTheory.gaussianProjectionLinearMap Q` by scaling by `√q`. -/
noncomputable def unnormalizedProjLinearMap {q n : ℕ} (Q : Fin q → Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin q) where
  toFun v := WithLp.toLp 2 fun i : Fin q ↦ ∑ j : Fin n, Q i j * v j
  map_add' x y := by
    ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext i
    simp only [RingHom.id_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring

lemma unnormalizedProjLinearMap_def {q n : ℕ} (Q : Fin q → Fin n → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    unnormalizedProjLinearMap Q v =
      WithLp.toLp 2 fun i : Fin q ↦ ∑ j : Fin n, Q i j * v j := by rfl

@[simp] lemma unnormalizedProjLinearMap_apply {q n : ℕ} (Q : Fin q → Fin n → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin q) :
    unnormalizedProjLinearMap Q v i = ∑ j : Fin n, Q i j * v j := by
  rw [unnormalizedProjLinearMap_def]

lemma measurable_unnormalizedProjLinearMap {q n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    Measurable fun Q : Fin q → Fin n → ℝ ↦ unnormalizedProjLinearMap Q v := by
  have heq : (fun Q : Fin q → Fin n → ℝ ↦ unnormalizedProjLinearMap Q v) =
      (EuclideanSpace.equiv (Fin q) ℝ).symm ∘
        fun (Q : Fin q → Fin n → ℝ) (i : Fin q) ↦ ∑ j : Fin n, Q i j * v j := by
    ext Q i; simp
  rw [heq]
  refine (EuclideanSpace.equiv (Fin q) ℝ).symm.continuous.measurable.comp ?_
  refine measurable_pi_iff.mpr fun i ↦ Finset.measurable_sum _ fun j _ ↦ ?_
  exact (measurable_pi_apply j |>.comp
    (measurable_pi_apply (X := fun _ : Fin q ↦ Fin n → ℝ) i)).mul measurable_const

lemma measurable_gaussianProjectionLinearMap {q n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    Measurable fun Q : Fin q → Fin n → ℝ ↦ gaussianProjectionLinearMap Q v := by
  have heq : (fun Q : Fin q → Fin n → ℝ ↦ gaussianProjectionLinearMap Q v) =
      (EuclideanSpace.equiv (Fin q) ℝ).symm ∘
        fun (Q : Fin q → Fin n → ℝ) (i : Fin q) ↦
          (1 / √(q : ℝ)) * ∑ j : Fin n, Q i j * v j := by
    ext Q i; simp [gaussianProjectionLinearMap_apply]
  rw [heq]
  refine (EuclideanSpace.equiv (Fin q) ℝ).symm.continuous.measurable.comp ?_
  refine measurable_pi_iff.mpr fun i ↦ measurable_const.mul ?_
  refine Finset.measurable_sum _ fun j _ ↦ ?_
  exact (measurable_pi_apply j |>.comp
    (measurable_pi_apply (X := fun _ : Fin q ↦ Fin n → ℝ) i)).mul measurable_const

lemma unnormalizedProjLinearMap_eq_smul {q n : ℕ} (hq : 0 < q) (Q : Fin q → Fin n → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    unnormalizedProjLinearMap Q v = √(q : ℝ) • gaussianProjectionLinearMap Q v := by
  ext i
  rw [unnormalizedProjLinearMap_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    gaussianProjectionLinearMap_apply, ← mul_assoc, mul_one_div,
    div_self (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hq)), one_mul]

lemma gaussianProjectionLinearMap_eq_smul {q n : ℕ} (Q : Fin q → Fin n → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    gaussianProjectionLinearMap Q v = (1 / √(q : ℝ)) • unnormalizedProjLinearMap Q v := by
  ext i
  simp [gaussianProjectionLinearMap_apply, unnormalizedProjLinearMap_apply]

lemma inner_unnormalizedProjLinearMap {q n : ℕ} (hq : 0 < q) (Q : Fin q → Fin n → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪unnormalizedProjLinearMap Q x, unnormalizedProjLinearMap Q y⟫ =
      (q : ℝ) * ⟪gaussianProjectionLinearMap Q x, gaussianProjectionLinearMap Q y⟫ := by
  simp only [unnormalizedProjLinearMap_eq_smul hq, inner_smul_left, inner_smul_right, conj_trivial]
  rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg q)]

lemma cosineSimilarity_gaussianProjectionLinearMap {q n : ℕ} (hq : 0 < q)
    (Q : Fin q → Fin n → ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    cosineSimilarity (gaussianProjectionLinearMap Q x) (gaussianProjectionLinearMap Q y) =
      cosineSimilarity (unnormalizedProjLinearMap Q x) (unnormalizedProjLinearMap Q y) := by
  rw [unnormalizedProjLinearMap_eq_smul hq, unnormalizedProjLinearMap_eq_smul hq,
    cosineSimilarity_smul_left_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq)),
    cosineSimilarity_smul_right_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq))]

end RandomProjectionMaps

/-! ### 3. Asymptotic normality notation (`~ᵃ N(μ, σ² / q)`) -/

section AsymptoticNormality

/-- `AsymptoticallyNormal Y P μ σSq` formalizes `Y_q ~ᵃ N(μ, σSq / q)` as `q → ∞`, meaning
`√q · (Y_q - μ) →ᵈ N(0, σSq)`. -/
def AsymptoticallyNormal {Ω : ℕ → Type*} [∀ q, MeasurableSpace (Ω q)]
    (Y : (q : ℕ) → Ω q → ℝ) (P : (q : ℕ) → Measure (Ω q))
    [∀ q, IsProbabilityMeasure (P q)] (μ σSq : ℝ) : Prop :=
  TendstoInDistribution (fun (q : ℕ) (ω : Ω q) ↦ √(q : ℝ) * (Y q ω - μ)) atTop
    (id : ℝ → ℝ) P (gaussianReal 0 σSq.toNNReal)

lemma asymptoticallyNormal_def {Ω : ℕ → Type*} [∀ q, MeasurableSpace (Ω q)]
    (Y : (q : ℕ) → Ω q → ℝ) (P : (q : ℕ) → Measure (Ω q))
    [∀ q, IsProbabilityMeasure (P q)] (μ σSq : ℝ) :
    AsymptoticallyNormal Y P μ σSq ↔
      TendstoInDistribution (fun (q : ℕ) (ω : Ω q) ↦ √(q : ℝ) * (Y q ω - μ)) atTop
        (id : ℝ → ℝ) P (gaussianReal 0 σSq.toNNReal) := by rfl

lemma asymptoticallyNormal_iff_div_std {Ω : ℕ → Type*} [∀ q, MeasurableSpace (Ω q)]
    (Y : (q : ℕ) → Ω q → ℝ) (P : (q : ℕ) → Measure (Ω q))
    [∀ q, IsProbabilityMeasure (P q)] {μ σSq : ℝ} (hσ : 0 < σSq) :
    AsymptoticallyNormal Y P μ σSq ↔
      TendstoInDistribution (fun (q : ℕ) (ω : Ω q) ↦ √(q : ℝ) * (Y q ω - μ) / √σSq) atTop
        (id : ℝ → ℝ) P (gaussianReal 0 1) := by
  have hσ_sqrt_pos : 0 < √σSq := Real.sqrt_pos.mpr hσ
  let f : ℝ → ℝ := fun x ↦ x / √σSq
  let g : ℝ → ℝ := fun x ↦ √σSq * x
  have hf : Continuous f := continuous_id.div_const _
  have hg : Continuous g := continuous_const.mul continuous_id
  have hmap_f : (gaussianReal 0 σSq.toNNReal).map f = gaussianReal 0 1 := by
    have heq : f = fun x ↦ 0 + (√σSq)⁻¹ * x := funext fun x ↦ by simp [f, div_eq_inv_mul]
    rw [heq, TauCeti.Probability.gaussianReal_map_const_add_const_mul]
    congr 1
    · ring
    · ext; push_cast
      rw [inv_pow, Real.sq_sqrt hσ.le, Real.coe_toNNReal _ hσ.le, inv_mul_cancel₀ hσ.ne']
  have hmap_g : (gaussianReal 0 1).map g = gaussianReal 0 σSq.toNNReal := by
    have heq : g = fun x ↦ 0 + √σSq * x := funext fun x ↦ by simp [g]
    rw [heq, TauCeti.Probability.gaussianReal_map_const_add_const_mul]
    congr 1
    · ring
    · ext; push_cast; rw [mul_one, Real.sq_sqrt hσ.le, Real.coe_toNNReal _ hσ.le]
  constructor
  · intro h
    have hc := h.continuous_comp hf
    refine ⟨hc.forall_aemeasurable, measurable_id.aemeasurable, ?_⟩
    have ht := hc.tendsto
    have hcomp_f : ∀ (q : ℕ),
        (fun ω : Ω q ↦ √(q : ℝ) * (Y q ω - μ) / √σSq) =
          f ∘ (fun ω : Ω q ↦ √(q : ℝ) * (Y q ω - μ)) := fun q ↦ by
      ext ω; rfl
    simp only [← hcomp_f] at ht
    convert ht using 3
    ext1; simp [hmap_f]
  · intro h
    have hc := h.continuous_comp hg
    have hcomp_eq : ∀ (q : ℕ),
        (fun ω : Ω q ↦ √(q : ℝ) * (Y q ω - μ)) =
          g ∘ (fun ω : Ω q ↦ √(q : ℝ) * (Y q ω - μ) / √σSq) := fun q ↦ by
      ext ω; simp [g, mul_div_cancel₀ _ hσ_sqrt_pos.ne']
    have hae : ∀ q : ℕ, AEMeasurable (fun ω : Ω q ↦ √(q : ℝ) * (Y q ω - μ)) (P q) := fun q ↦ by
      rw [hcomp_eq q]; exact hc.forall_aemeasurable q
    refine ⟨hae, measurable_id.aemeasurable, ?_⟩
    have ht := hc.tendsto
    simp only [← hcomp_eq] at ht
    convert ht using 2
    ext1; simp [hmap_g]

end AsymptoticNormality

/-! ### 4. Graph adjacency, connectivity, transition matrices, and ranking -/

section GraphsAndRanking

variable {V : Type*} [Fintype V]

/-- Row vector `P_{u*}` in `EuclideanSpace ℝ (Fin (Fintype.card V))` using the canonical
enumeration `Fintype.equivFin V`. -/
noncomputable def matRowVec (P : Matrix V V ℝ) (u : V) :
    EuclideanSpace ℝ (Fin (Fintype.card V)) :=
  WithLp.toLp 2 fun i ↦ P u ((Fintype.equivFin V).symm i)

lemma matRowVec_def (P : Matrix V V ℝ) (u : V) :
    matRowVec P u = WithLp.toLp 2 fun i ↦ P u ((Fintype.equivFin V).symm i) := by rfl

@[simp] lemma matRowVec_apply (P : Matrix V V ℝ) (u : V) (i : Fin (Fintype.card V)) :
    matRowVec P u i = P u ((Fintype.equivFin V).symm i) := by
  rw [matRowVec_def]

lemma inner_matRowVec (P : Matrix V V ℝ) (u v : V) :
    ⟪matRowVec P u, matRowVec P v⟫ = ∑ w : V, P u w * P v w := by
  rw [PiLp.inner_apply]
  simp only [matRowVec_apply, RCLike.inner_apply, conj_trivial]
  rw [Fintype.sum_equiv (Fintype.equivFin V).symm _ (fun w ↦ P v w * P u w) (fun _ ↦ rfl)]
  exact Finset.sum_congr rfl fun w _ ↦ mul_comm _ _

lemma norm_sq_matRowVec (P : Matrix V V ℝ) (u : V) :
    ‖matRowVec P u‖ ^ 2 = ∑ w : V, P u w ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_matRowVec]
  refine Finset.sum_congr rfl fun w _ ↦ (sq (P u w)).symm

/-- Vertex degree `d_u = ∑_w A_{uw}` for a nonnegative integer adjacency matrix `A`. -/
def adjDegree (A : Matrix V V ℕ) (u : V) : ℕ :=
  ∑ w : V, A u w

lemma adjDegree_def (A : Matrix V V ℕ) (u : V) :
    adjDegree A u = ∑ w : V, A u w := by rfl

/-- Two-hop connectivity `n_{uv} = ∑_w A_{uw} A_{vw}` between vertices `u, v`. -/
def twoHopConn (A : Matrix V V ℕ) (u v : V) : ℕ :=
  ∑ w : V, A u w * A v w

lemma twoHopConn_def (A : Matrix V V ℕ) (u v : V) :
    twoHopConn A u v = ∑ w : V, A u w * A v w := by rfl

lemma twoHopConn_comm (A : Matrix V V ℕ) (u v : V) :
    twoHopConn A u v = twoHopConn A v u := by
  simp only [twoHopConn_def, mul_comm]

/-- Row-normalized transition matrix `T_{uw} = A_{uw} / d_u`. -/
noncomputable def transitionMatrix (A : Matrix V V ℕ) : Matrix V V ℝ :=
  Matrix.of fun u w ↦ (A u w : ℝ) / (adjDegree A u : ℝ)

lemma transitionMatrix_def (A : Matrix V V ℕ) :
    transitionMatrix A = Matrix.of fun u w ↦ (A u w : ℝ) / (adjDegree A u : ℝ) := by rfl

@[simp] lemma transitionMatrix_apply (A : Matrix V V ℕ) (u w : V) :
    transitionMatrix A u w = (A u w : ℝ) / (adjDegree A u : ℝ) := by
  rw [transitionMatrix_def, Matrix.of_apply]

/-- Row vector `A_{u*}` in `EuclideanSpace ℝ (Fin (Fintype.card V))`. -/
noncomputable def rowVecA (A : Matrix V V ℕ) (u : V) :
    EuclideanSpace ℝ (Fin (Fintype.card V)) :=
  matRowVec (A.map Nat.cast) u

lemma rowVecA_def (A : Matrix V V ℕ) (u : V) :
    rowVecA A u = matRowVec (A.map Nat.cast) u := by rfl

/-- Row vector `T_{u*}` in `EuclideanSpace ℝ (Fin (Fintype.card V))`. -/
noncomputable def rowVecT (A : Matrix V V ℕ) (u : V) :
    EuclideanSpace ℝ (Fin (Fintype.card V)) :=
  matRowVec (transitionMatrix A) u

lemma rowVecT_def (A : Matrix V V ℕ) (u : V) :
    rowVecT A u = matRowVec (transitionMatrix A) u := by rfl

lemma rowVecT_eq_smul_rowVecA (A : Matrix V V ℕ) (u : V) :
    rowVecT A u = (adjDegree A u : ℝ)⁻¹ • rowVecA A u := by
  ext i
  simp [rowVecT_def, rowVecA_def, transitionMatrix_apply, div_eq_inv_mul]

lemma rowVecA_ne_zero {A : Matrix V V ℕ} {u : V} (hu : 0 < adjDegree A u) :
    rowVecA A u ≠ 0 := by
  intro h0
  have hsum : ∑ w : V, ((A u w : ℝ) ^ 2) = 0 := by
    have hnorm : ‖rowVecA A u‖ ^ 2 = 0 := by simp [h0]
    rw [rowVecA_def, norm_sq_matRowVec] at hnorm
    simpa using hnorm
  have hsum_nat : ∑ w : V, A u w ^ 2 = 0 := by exact_mod_cast hsum
  have hzero : ∀ w ∈ (Finset.univ : Finset V), A u w = 0 := fun w _ ↦
    sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff.mp hsum_nat) w (Finset.mem_univ w))
  have hd0 : adjDegree A u = 0 := Finset.sum_eq_zero hzero
  omega

lemma rowVecT_ne_zero {A : Matrix V V ℕ} {u : V} (hu : 0 < adjDegree A u) :
    rowVecT A u ≠ 0 := by
  rw [rowVecT_eq_smul_rowVecA]
  exact smul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr hu.ne')) (rowVecA_ne_zero hu)

lemma inner_rowVecA (A : Matrix V V ℕ) (u v : V) :
    ⟪rowVecA A u, rowVecA A v⟫ = (twoHopConn A u v : ℝ) := by
  simp only [rowVecA_def, inner_matRowVec, Matrix.map_apply, twoHopConn_def, Nat.cast_sum,
    Nat.cast_mul]

lemma norm_sq_rowVecA (A : Matrix V V ℕ) (u : V) :
    ‖rowVecA A u‖ ^ 2 = (twoHopConn A u u : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_rowVecA]

/-- Graph-wide 2-hop ratio `γ = max_{u, v ∈ V} n_{uv} / d_v`. -/
noncomputable def graphGamma [Nonempty V] (A : Matrix V V ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : V × V ↦
    (twoHopConn A p.1 p.2 : ℝ) / (adjDegree A p.2 : ℝ)

lemma graphGamma_def [Nonempty V] (A : Matrix V V ℕ) :
    graphGamma A = Finset.univ.sup' Finset.univ_nonempty fun p : V × V ↦
      (twoHopConn A p.1 p.2 : ℝ) / (adjDegree A p.2 : ℝ) := by rfl

lemma div_le_graphGamma [Nonempty V] (A : Matrix V V ℕ) (u v : V) :
    (twoHopConn A u v : ℝ) / (adjDegree A v : ℝ) ≤ graphGamma A :=
  Finset.le_sup' (fun p : V × V ↦ (twoHopConn A p.1 p.2 : ℝ) / (adjDegree A p.2 : ℝ))
    (Finset.mem_univ (u, v))

lemma exists_eq_graphGamma [Nonempty V] (A : Matrix V V ℕ) :
    ∃ u v : V, (twoHopConn A u v : ℝ) / (adjDegree A v : ℝ) = graphGamma A := by
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun p : V × V ↦ (twoHopConn A p.1 p.2 : ℝ) / (adjDegree A p.2 : ℝ)
  exact ⟨p.1, p.2, hp.symm⟩

/-- Set of low-degree vertices `L_c = {v ∈ V | d_v ≤ c}`. -/
def lowDegreeSet (A : Matrix V V ℕ) (c : ℝ) : Set V :=
  {v : V | (adjDegree A v : ℝ) ≤ c}

@[simp] lemma mem_lowDegreeSet_iff (A : Matrix V V ℕ) (c : ℝ) (v : V) :
    v ∈ lowDegreeSet A c ↔ (adjDegree A v : ℝ) ≤ c := by rfl

/-- Set of high-degree vertices `H^γ_c = {u ∈ V | d_u ≥ γ² c q}`. -/
def highDegreeSet [Nonempty V] (A : Matrix V V ℕ) (c : ℝ) (q : ℕ) : Set V :=
  {u : V | graphGamma A ^ 2 * c * (q : ℝ) ≤ (adjDegree A u : ℝ)}

@[simp] lemma mem_highDegreeSet_iff [Nonempty V] (A : Matrix V V ℕ) (c : ℝ) (q : ℕ) (u : V) :
    u ∈ highDegreeSet A c q ↔ graphGamma A ^ 2 * c * (q : ℝ) ≤ (adjDegree A u : ℝ) := by rfl

/-- Bridge from `SimpleGraph.degree` to `adjDegree (G.adjMatrix ℕ)`. -/
lemma adjDegree_simpleGraph (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    adjDegree (G.adjMatrix ℕ) u = G.degree u := by
  rw [adjDegree_def, ← G.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones]
  rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset u))]
  · refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [SimpleGraph.mem_neighborFinset] at hw
    simp [SimpleGraph.adjMatrix_apply, hw]
  · intro w _ hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    simp [SimpleGraph.adjMatrix_apply, hw]

/-- For a simple graph with at least one edge, `γ = 1`. -/
lemma graphGamma_simpleGraph [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hpos : ∃ u : V, 0 < G.degree u) :
    graphGamma (G.adjMatrix ℕ) = 1 := by
  refine le_antisymm ?_ ?_
  · rw [graphGamma_def, Finset.sup'_le_iff]
    rintro ⟨u, v⟩ _
    by_cases hv : adjDegree (G.adjMatrix ℕ) v = 0
    · simp [hv]
    · have hvpos : 0 < (adjDegree (G.adjMatrix ℕ) v : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hv)
      rw [div_le_one hvpos]
      have hle : twoHopConn (G.adjMatrix ℕ) u v ≤ adjDegree (G.adjMatrix ℕ) v := by
        rw [twoHopConn_def, adjDegree_def]
        refine Finset.sum_le_sum fun w _ ↦ ?_
        by_cases huw : G.Adj u w <;> simp [SimpleGraph.adjMatrix_apply, huw]
      exact_mod_cast hle
  · obtain ⟨u, hu⟩ := hpos
    have hu' : 0 < adjDegree (G.adjMatrix ℕ) u := by rwa [adjDegree_simpleGraph]
    have huu : twoHopConn (G.adjMatrix ℕ) u u = adjDegree (G.adjMatrix ℕ) u := by
      rw [twoHopConn_def, adjDegree_def]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases huw : G.Adj u w <;> simp [SimpleGraph.adjMatrix_apply, huw]
    have h1 : (twoHopConn (G.adjMatrix ℕ) u u : ℝ) / (adjDegree (G.adjMatrix ℕ) u : ℝ) = 1 := by
      rw [huu, div_self (Nat.cast_ne_zero.mpr hu'.ne')]
    exact h1 ▸ div_le_graphGamma (G.adjMatrix ℕ) u u

/-- Exact dot-product node relevance `rel_{uv} = P_{v*} P_{u*}^T`. -/
noncomputable def nodeRelevance (P : Matrix V V ℝ) (u v : V) : ℝ :=
  ⟪matRowVec P v, matRowVec P u⟫

lemma nodeRelevance_def (P : Matrix V V ℝ) (u v : V) :
    nodeRelevance P u v = ⟪matRowVec P v, matRowVec P u⟫ := by rfl

/-- Random-projection dot-product relevance `rel^R_{uv} = X_{v*} X_{u*}^T` for `X = P R^T`. -/
noncomputable def rpNodeRelevance {q : ℕ} (P : Matrix V V ℝ)
    (Q : Fin q → Fin (Fintype.card V) → ℝ) (u v : V) : ℝ :=
  ⟪gaussianProjectionLinearMap Q (matRowVec P v),
    gaussianProjectionLinearMap Q (matRowVec P u)⟫

lemma rpNodeRelevance_def {q : ℕ} (P : Matrix V V ℝ)
    (Q : Fin q → Fin (Fintype.card V) → ℝ) (u v : V) :
    rpNodeRelevance P Q u v =
      ⟪gaussianProjectionLinearMap Q (matRowVec P v),
        gaussianProjectionLinearMap Q (matRowVec P u)⟫ := by rfl

/-- Exact cosine-similarity node relevance `cos(P_{u*}, P_{v*})`. -/
noncomputable def cosineNodeRelevance (P : Matrix V V ℝ) (u v : V) : ℝ :=
  cosineSimilarity (matRowVec P u) (matRowVec P v)

lemma cosineNodeRelevance_def (P : Matrix V V ℝ) (u v : V) :
    cosineNodeRelevance P u v = cosineSimilarity (matRowVec P u) (matRowVec P v) := by rfl

/-- Random-projection cosine-similarity relevance `cos(X_{u*}, X_{v*})`. -/
noncomputable def rpCosineNodeRelevance {q : ℕ} (P : Matrix V V ℝ)
    (Q : Fin q → Fin (Fintype.card V) → ℝ) (u v : V) : ℝ :=
  cosineSimilarity (gaussianProjectionLinearMap Q (matRowVec P u))
    (gaussianProjectionLinearMap Q (matRowVec P v))

lemma rpCosineNodeRelevance_def {q : ℕ} (P : Matrix V V ℝ)
    (Q : Fin q → Fin (Fintype.card V) → ℝ) (u v : V) :
    rpCosineNodeRelevance P Q u v =
      cosineSimilarity (gaussianProjectionLinearMap Q (matRowVec P u))
        (gaussianProjectionLinearMap Q (matRowVec P v)) := by rfl

/-- Induced integer rank of `h` relative to `w` (`1` + count of strictly more relevant nodes). -/
noncomputable def rankScore (rel : V → V → ℝ) (w h : V) : ℕ :=
  1 + (Finset.univ.filter fun v ↦ rel w h < rel w v).card

lemma rankScore_def (rel : V → V → ℝ) (w h : V) :
    rankScore rel w h = 1 + (Finset.univ.filter fun v ↦ rel w h < rel w v).card := by rfl

/-- Discounted cumulative gain at cutoff `l` with respect to a ranking `rk : V → ℕ`. -/
noncomputable def dcgAt (rel : V → V → ℝ) (rk : V → ℕ) (w : V) (l : ℕ) : ℝ :=
  ∑ h ∈ Finset.univ.filter (fun h ↦ rk h ≤ l),
    rel w h / Real.log ((rk h : ℝ) + 1)

lemma dcgAt_def (rel : V → V → ℝ) (rk : V → ℕ) (w : V) (l : ℕ) :
    dcgAt rel rk w l =
      ∑ h ∈ Finset.univ.filter (fun h ↦ rk h ≤ l),
        rel w h / Real.log ((rk h : ℝ) + 1) := by rfl

/-- Normalized discounted cumulative gain `NDCG_w@l = DCG^R_w@l / DCG_w@l`. -/
noncomputable def ndcgAt (rel : V → V → ℝ) (rkR rk : V → ℕ) (w : V) (l : ℕ) : ℝ :=
  dcgAt rel rkR w l / dcgAt rel rk w l

lemma ndcgAt_def (rel : V → V → ℝ) (rkR rk : V → ℕ) (w : V) (l : ℕ) :
    ndcgAt rel rkR rk w l = dcgAt rel rkR w l / dcgAt rel rk w l := by rfl

end GraphsAndRanking

end Papers.arxiv_2404_10148
