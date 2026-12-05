module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ling Long, Yifan Yang, "Hodge numbers of
   hypergeometric data", arXiv:2404.02834v1, https://arxiv.org/abs/2404.02834v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02834.Defs
public import Papers.arxiv_2404_02834.PadicOrder
public import Papers.arxiv_2404_02834.ZigZag
public import Papers.arxiv_2404_02834.ZigZagWeights

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ceiling Vectors and Primitive Elements for Hypergeometric Cones

This module formalizes Sections 4.1–4.2 of Ling Long and Yifan Yang, *Hodge numbers of
hypergeometric data* (`arXiv:2404.02834`):

1. **Ceiling vectors (`eq:ceil`, `eq:wt-ceil`, `eq:wt-mu`, `eq:wt-mu-before`)**: `ceilVec`,
   `ceilVec_eq_comb`, `ceilVec_mem_conePoints`, `depth_ceilVec`, `weight_ceilVec_of_lt_one`,
   `weight_ceilVec_eq_padicValRat`, `weight_ceilVec_eq_zigZagHeight_last_beta`, and
   `zigZagHeight_sub_eq_add_of_last_beta`.
2. **Primitive elements (`lem:1`, `lem:2`)**: `isPrimitive`, `betaHitSet`, `ceilVec_isPrimitive`,
   `ceilVec_injOn_beta`, `ceilVec_add_hitSum_sub_mem_subconeH`, `maxNegRatio`,
   `primitive_decomp_via_maxNegRatio`, and `exists_beta_mem_ceilVec_add_gen`.

## Formalization notes

See `README.md#formalization-notes` and `Examples.lean` for verified
counterexamples to `dep(u_1) = -L` and the subscript `e_{r+j}` in Lemma 2(3) (`lem:1`). All
results below are stated in their exact repaired forms.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2404_02834

/-! ### Coordinate and Vertex Indexing Helpers -/

/-- Numerator-side coordinate index `i + 1` in `Fin γ.dim` for `i : Fin (γ.r - 1)`. -/
def pCoord (γ : GammaVec) (i : Fin (γ.r - 1)) : Fin γ.dim :=
  ⟨i.1 + 1, by have := γ.r_le_dim; omega⟩

/-- Definitional unfolding of `pCoord`. -/
theorem pCoord_def (γ : GammaVec) (i : Fin (γ.r - 1)) :
    pCoord γ i = ⟨i.1 + 1, by have := γ.r_le_dim; omega⟩ := by rfl

/-- Underlying natural number value of `pCoord γ i`. -/
@[simp] theorem val_pCoord (γ : GammaVec) (i : Fin (γ.r - 1)) :
    (pCoord γ i).1 = i.1 + 1 := by rfl

/-- Denominator-side coordinate index `γ.r + j` in `Fin γ.dim` for `j : Fin (γ.s - 1)`. -/
def qCoord (γ : GammaVec) (j : Fin (γ.s - 1)) : Fin γ.dim :=
  ⟨γ.r + j.1, by have := γ.dim_def; have := j.isLt; have := γ.hs; omega⟩

/-- Definitional unfolding of `qCoord`. -/
theorem qCoord_def (γ : GammaVec) (j : Fin (γ.s - 1)) :
    qCoord γ j = ⟨γ.r + j.1, by have := γ.dim_def; have := j.isLt; have := γ.hs; omega⟩ := by rfl

/-- Underlying natural number value of `qCoord γ j`. -/
@[simp] theorem val_qCoord (γ : GammaVec) (j : Fin (γ.s - 1)) :
    (qCoord γ j).1 = γ.r + j.1 := by rfl

private def pVert (γ : GammaVec) (i : Fin (γ.r - 1)) : Fin (γ.dim + 1) := (pCoord γ i).castSucc

/-- Denominator-side vertex index `(qCoord γ j).castSucc` in `Fin (γ.dim + 1)`. -/
def qVert (γ : GammaVec) (j : Fin (γ.s - 1)) : Fin (γ.dim + 1) := (qCoord γ j).castSucc

/-- Definitional unfolding of `qVert`. -/
theorem qVert_def (γ : GammaVec) (j : Fin (γ.s - 1)) :
    qVert γ j = (qCoord γ j).castSucc := by rfl

/-- Underlying natural number value of `qVert γ j`. -/
@[simp] theorem val_qVert (γ : GammaVec) (j : Fin (γ.s - 1)) :
    (qVert γ j).1 = γ.r + j.1 := by rfl

/-- Explicit `Fin.mk` form of `qVert γ j`. -/
theorem qVert_eq_mk (γ : GammaVec) (j : Fin (γ.s - 1)) :
    qVert γ j = ⟨γ.r + j.1, by have := γ.dim_def; have := j.isLt; have := γ.hs; omega⟩ := by rfl

private theorem vertexVec_pVert_apply (γ : GammaVec) (i : Fin (γ.r - 1)) (k : Fin γ.dim) :
    vertexVec γ (pVert γ i) k = if k.1 = 0 ∨ k.1 = i.1 + 1 then 1 else 0 :=
  vertexVec_mid_apply γ (by simp [pVert, pCoord]) (pCoord γ i).isLt k

/-- Coordinate evaluation of the denominator-side vertex vector `vertexVec γ (qVert γ j)`. -/
theorem vertexVec_qVert_apply (γ : GammaVec) (j : Fin (γ.s - 1)) (k : Fin γ.dim) :
    vertexVec γ (qVert γ j) k = if k.1 = 0 ∨ k.1 = γ.r + j.1 then 1 else 0 :=
  vertexVec_mid_apply γ (by simp [qVert, qCoord]; have := γ.hr; omega) (qCoord γ j).isLt k

/-- The cone functional vanishes on every denominator-side vertex vector `vertexVec γ (qVert γ j)`.
-/
theorem coneFunctional_qVert (γ : GammaVec) (j : Fin (γ.s - 1)) :
    coneFunctional γ (vertexVec γ (qVert γ j)) = 0 :=
  coneFunctional_vertexVec_mid γ (by simp [qVert, qCoord]; have := γ.hr; omega) (qCoord γ j).isLt

private theorem sum_p_split {M : Type*} [AddCommMonoid M] (γ : GammaVec) (f : Fin γ.r → M) :
    (∑ i : Fin γ.r, f i) =
      f ⟨γ.r - 1, Nat.sub_lt γ.hr Nat.one_pos⟩ + ∑ i : Fin (γ.r - 1), f ⟨i.1, by omega⟩ := by
  have h := Fintype.sum_equiv (finCongr (Nat.sub_add_cancel γ.hr).symm) f
    (fun i : Fin (γ.r - 1 + 1) ↦ f ⟨i.1, by have := i.isLt; have := γ.hr; omega⟩) (fun _ ↦ rfl)
  rw [h, Fin.sum_univ_castSucc, add_comm]; congr 1

private theorem sum_q_split {M : Type*} [AddCommMonoid M] (γ : GammaVec) (f : Fin γ.s → M) :
    (∑ j : Fin γ.s, f j) =
      (∑ j : Fin (γ.s - 1), f ⟨j.1, by omega⟩) + f ⟨γ.s - 1, Nat.sub_lt γ.hs Nat.one_pos⟩ := by
  have h := Fintype.sum_equiv (finCongr (Nat.sub_add_cancel γ.hs).symm) f
    (fun j : Fin (γ.s - 1 + 1) ↦ f ⟨j.1, by have := j.isLt; have := γ.hs; omega⟩) (fun _ ↦ rfl)
  rw [h, Fin.sum_univ_castSucc]; congr 1

/-- Splits a sum over `Fin γ.dim` into coordinate `0`, numerator-side `pCoord`, and
denominator-side `qCoord` coordinates. -/
theorem sum_fin_dim_split {M : Type*} [AddCommMonoid M] (γ : GammaVec)
    (f : Fin γ.dim → M) :
    (∑ k : Fin γ.dim, f k) =
      f ⟨0, γ.dim_pos⟩ + (∑ i : Fin (γ.r - 1), f (pCoord γ i)) +
        ∑ j : Fin (γ.s - 1), f (qCoord γ j) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin γ.dim ↦ k.1 < γ.r)]; congr 1
  · have h0 : (⟨0, γ.dim_pos⟩ : Fin γ.dim) ∈
        Finset.univ.filter (fun k : Fin γ.dim ↦ k.1 < γ.r) := by simp [γ.hr]
    rw [← Finset.add_sum_erase _ _ h0]; congr 1; symm
    refine Finset.sum_bij (fun i _ ↦ pCoord γ i)
      (fun i _ ↦ by simp [pCoord, Fin.ext_iff]; omega)
      (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; simp [pCoord] at this; omega))
      (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hk0 : k.1 ≠ 0 := fun h ↦ hk.1 (Fin.ext h)
    exact ⟨⟨k.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by simp [pCoord]; omega)⟩
  · symm
    refine Finset.sum_bij (fun j _ ↦ qCoord γ j) (fun j _ ↦ by simp [qCoord])
      (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; simp [qCoord] at this; omega))
      (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
    exact ⟨⟨k.1 - γ.r, by have := k.isLt; have := γ.dim_def; omega⟩, Finset.mem_univ _,
      Fin.ext (by simp [qCoord]; omega)⟩

/-! ### 1. Ceiling Vectors $\mathbf{u}_\mu$ and Weight/Depth Identities -/

/-- Ceiling lattice vector `u_μ ∈ ℤ^n` attached to `μ : ℚ` as in `eq:ceil`. -/
def ceilVec (γ : GammaVec) (μ : ℚ) : Fin γ.dim → ℤ := fun k ↦
  if k.1 = 0 then
    (∑ i : Fin γ.r, ⌈μ * (γ.p i : ℚ)⌉) -
      ∑ j : Fin (γ.s - 1), ⌊μ * (γ.q ⟨j.1, by omega⟩ : ℚ)⌋
  else if hkr : k.1 < γ.r then ⌈μ * (γ.p ⟨k.1 - 1, by omega⟩ : ℚ)⌉
  else -⌊μ * (γ.q ⟨k.1 - γ.r, by have := k.isLt; have := γ.dim_def; omega⟩ : ℚ)⌋

/-- Definitional unfolding of `ceilVec`. -/
theorem ceilVec_def (γ : GammaVec) (μ : ℚ) (k : Fin γ.dim) :
    ceilVec γ μ k =
      if k.1 = 0 then
        (∑ i : Fin γ.r, ⌈μ * (γ.p i : ℚ)⌉) -
          ∑ j : Fin (γ.s - 1), ⌊μ * (γ.q ⟨j.1, by omega⟩ : ℚ)⌋
      else if hkr : k.1 < γ.r then ⌈μ * (γ.p ⟨k.1 - 1, by omega⟩ : ℚ)⌉
      else -⌊μ * (γ.q ⟨k.1 - γ.r, by have := k.isLt; have := γ.dim_def; omega⟩ : ℚ)⌋ := by rfl

/-- `0`-th coordinate of `ceilVec γ μ`. -/
theorem ceilVec_coord_zero (γ : GammaVec) (μ : ℚ) :
    ceilVec γ μ ⟨0, γ.dim_pos⟩ =
      (∑ i : Fin γ.r, ⌈μ * (γ.p i : ℚ)⌉) -
        ∑ j : Fin (γ.s - 1), ⌊μ * (γ.q ⟨j.1, by omega⟩ : ℚ)⌋ := by simp [ceilVec_def]

/-- Numerator-side coordinates `1 ≤ k < γ.r` of `ceilVec γ μ`. -/
theorem ceilVec_p_coord (γ : GammaVec) (μ : ℚ) {k : Fin γ.dim} (hk0 : 1 ≤ k.1) (hkr : k.1 < γ.r) :
    ceilVec γ μ k = ⌈μ * (γ.p ⟨k.1 - 1, by omega⟩ : ℚ)⌉ := by
  rw [ceilVec_def]; simp [show k.1 ≠ 0 by omega, hkr]

/-- Denominator-side coordinates `γ.r ≤ k < γ.dim` of `ceilVec γ μ`. -/
theorem ceilVec_q_coord (γ : GammaVec) (μ : ℚ) {k : Fin γ.dim} (hkr : γ.r ≤ k.1) :
    ceilVec γ μ k =
      -⌊μ * (γ.q ⟨k.1 - γ.r, by have := k.isLt; have := γ.dim_def; omega⟩ : ℚ)⌋ := by
  rw [ceilVec_def]; simp [show k.1 ≠ 0 by have := γ.hr; omega, not_lt.mpr hkr]

/-- Denominator-side coordinate indexed directly by `j : Fin (γ.s - 1)`. -/
theorem ceilVec_q_apply (γ : GammaVec) (μ : ℚ) (j : Fin (γ.s - 1)) :
    ceilVec γ μ ⟨γ.r + j.1, by have := γ.dim_def; have := j.isLt; have := γ.hs; omega⟩ =
      -⌊μ * (γ.q ⟨j.1, by omega⟩ : ℚ)⌋ := by
  rw [ceilVec_q_coord γ μ (by simp)]; simp

/-- Evaluation of `ceilVec γ μ` at `qCoord γ j`. -/
@[simp] theorem ceilVec_qCoord (γ : GammaVec) (μ : ℚ) (j : Fin (γ.s - 1)) :
    ceilVec γ μ (qCoord γ j) = -⌊μ * (γ.q ⟨j.1, by omega⟩ : ℚ)⌋ :=
  ceilVec_q_apply γ μ j

private theorem rat_fract_neg_mul_eq (a b : ℚ) :
    a * b + Int.fract (-a * b) = (⌈a * b⌉ : ℚ) := by
  rw [Int.fract, show -a * b = -(a * b) by ring, Int.floor_neg]; push_cast; ring

/-- Conical-combination representation (`eq:ceil`) of `ceilVec γ μ` over `ℚ`. -/
theorem ceilVec_eq_comb (γ : GammaVec) (μ : ℚ) (k : Fin γ.dim) :
    (ceilVec γ μ k : ℚ) =
      μ * vertexVecQ γ (Fin.last γ.dim) k +
        Int.fract (-μ * (γ.p ⟨γ.r - 1, Nat.sub_lt γ.hr Nat.one_pos⟩ : ℚ)) *
          vertexVecQ γ 0 k +
        (∑ i : Fin (γ.r - 1),
          Int.fract (-μ * (γ.p ⟨i.1, by omega⟩ : ℚ)) *
            vertexVecQ γ ⟨i.1 + 1, by have := γ.r_le_dim; omega⟩ k) +
        (∑ j : Fin (γ.s - 1),
          Int.fract (μ * (γ.q ⟨j.1, by omega⟩ : ℚ)) *
            vertexVecQ γ
              ⟨γ.r + j.1, by have := γ.dim_def; have := j.isLt; have := γ.hs; omega⟩ k) := by
  by_cases hk0 : k.1 = 0
  · obtain rfl : k = ⟨0, γ.dim_pos⟩ := Fin.ext hk0
    simp only [vertexVecQ_apply, vertexVec_coord_zero, Int.cast_one, mul_one, ceilVec_coord_zero,
      Int.cast_sub, Int.cast_sum]
    have hfp : Int.fract (-μ * (γ.p ⟨γ.r - 1, Nat.sub_lt γ.hr Nat.one_pos⟩ : ℚ)) +
        ∑ i : Fin (γ.r - 1), Int.fract (-μ * (γ.p ⟨i.1, by omega⟩ : ℚ)) =
        -μ * (∑ i : Fin γ.r, (γ.p i : ℚ)) + ∑ i : Fin γ.r, (⌈μ * (γ.p i : ℚ)⌉ : ℚ) := by
      rw [← sum_p_split γ fun i ↦ Int.fract (-μ * (γ.p i : ℚ))]
      simp_rw [show ∀ i : Fin γ.r, Int.fract (-μ * (γ.p i : ℚ)) =
        -μ * (γ.p i : ℚ) + (⌈μ * (γ.p i : ℚ)⌉ : ℚ) from
          fun i ↦ by linarith [rat_fract_neg_mul_eq μ (γ.p i : ℚ)],
        Finset.sum_add_distrib, ← Finset.mul_sum]
    have hfq : (∑ j : Fin (γ.s - 1), Int.fract (μ * (γ.q ⟨j.1, by omega⟩ : ℚ))) =
        μ * (∑ j : Fin (γ.s - 1), (γ.q ⟨j.1, by omega⟩ : ℚ)) -
          ∑ j : Fin (γ.s - 1), (⌊μ * (γ.q ⟨j.1, by omega⟩ : ℚ)⌋ : ℚ) := by
      simp_rw [Int.fract, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hbal : (∑ i : Fin γ.r, (γ.p i : ℚ)) =
        (∑ j : Fin (γ.s - 1), (γ.q ⟨j.1, by omega⟩ : ℚ)) + 1 := by
      have hq : (∑ i : Fin γ.r, (γ.p i : ℚ)) = ∑ j : Fin γ.s, (γ.q j : ℚ) := by
        exact_mod_cast γ.h_sum
      rw [hq, sum_q_split γ fun j ↦ (γ.q j : ℚ), γ.hq_last, Nat.cast_one]
    have hre : μ + Int.fract (-μ * (γ.p ⟨γ.r - 1, Nat.sub_lt γ.hr Nat.one_pos⟩ : ℚ)) +
        (∑ i : Fin (γ.r - 1), Int.fract (-μ * (γ.p ⟨i.1, by omega⟩ : ℚ))) +
        (∑ j : Fin (γ.s - 1), Int.fract (μ * (γ.q ⟨j.1, by omega⟩ : ℚ))) =
        μ + (Int.fract (-μ * (γ.p ⟨γ.r - 1, Nat.sub_lt γ.hr Nat.one_pos⟩ : ℚ)) +
          ∑ i : Fin (γ.r - 1), Int.fract (-μ * (γ.p ⟨i.1, by omega⟩ : ℚ))) +
        ∑ j : Fin (γ.s - 1), Int.fract (μ * (γ.q ⟨j.1, by omega⟩ : ℚ)) := by ring
    rw [hre, hfp, hfq, hbal]; ring
  · have hzero : vertexVecQ γ 0 k = 0 := by simp [vertexVecQ_apply, hk0]
    have hpsum : (∑ i : Fin (γ.r - 1), Int.fract (-μ * (γ.p ⟨i.1, by omega⟩ : ℚ)) *
        vertexVecQ γ (pVert γ i) k) =
        if hkr : k.1 < γ.r then Int.fract (-μ * (γ.p ⟨k.1 - 1, by omega⟩ : ℚ)) else 0 := by
      by_cases hkr : k.1 < γ.r
      · simp only [hkr, ↓reduceDIte]; rw [Finset.sum_eq_single ⟨k.1 - 1, by omega⟩]
        · rw [vertexVecQ_apply, vertexVec_pVert_apply]; simp [show k.1 - 1 + 1 = k.1 by omega]
        · intro i _ hi; rw [vertexVecQ_apply, vertexVec_pVert_apply]
          simp [hk0, show k.1 ≠ i.1 + 1 from fun h ↦ hi (Fin.ext (by simp; omega))]
        · simp
      · simp only [hkr, ↓reduceDIte]
        exact Finset.sum_eq_zero fun i _ ↦ by
          rw [vertexVecQ_apply, vertexVec_pVert_apply]; simp [hk0, show k.1 ≠ i.1 + 1 by omega]
    have hqsum : (∑ j : Fin (γ.s - 1), Int.fract (μ * (γ.q ⟨j.1, by omega⟩ : ℚ)) *
        vertexVecQ γ (qVert γ j) k) =
        if hkr : k.1 < γ.r then 0
        else Int.fract
          (μ * (γ.q ⟨k.1 - γ.r, by have := k.isLt; have := γ.dim_def; omega⟩ : ℚ)) := by
      by_cases hkr : k.1 < γ.r
      · simp only [hkr, ↓reduceDIte]
        exact Finset.sum_eq_zero fun j _ ↦ by
          rw [vertexVecQ_apply, vertexVec_qVert_apply]; simp [hk0, show k.1 ≠ γ.r + j.1 by omega]
      · simp only [hkr, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨k.1 - γ.r, by have := k.isLt; have := γ.dim_def; omega⟩]
        · rw [vertexVecQ_apply, vertexVec_qVert_apply]; simp [show γ.r + (k.1 - γ.r) = k.1 by omega]
        · intro j _ hj; rw [vertexVecQ_apply, vertexVec_qVert_apply]
          simp [hk0, show k.1 ≠ γ.r + j.1 from fun h ↦ hj (Fin.ext (by simp; omega))]
        · simp
    change _ = μ * vertexVecQ γ (Fin.last γ.dim) k + _ * vertexVecQ γ 0 k +
      (∑ i : Fin (γ.r - 1), Int.fract (-μ * (γ.p ⟨i.1, by omega⟩ : ℚ)) *
        vertexVecQ γ (pVert γ i) k) +
      (∑ j : Fin (γ.s - 1), Int.fract (μ * (γ.q ⟨j.1, by omega⟩ : ℚ)) *
        vertexVecQ γ (qVert γ j) k)
    rw [hzero, mul_zero, add_zero, hpsum, hqsum]
    by_cases hkr : k.1 < γ.r
    · simp only [hkr, ↓reduceDIte, add_zero, ceilVec_p_coord γ μ (Nat.pos_of_ne_zero hk0) hkr,
        vertexVecQ_apply, vertexVec_last_apply, hk0]
      exact (rat_fract_neg_mul_eq μ (γ.p ⟨k.1 - 1, by omega⟩ : ℚ)).symm
    · simp only [hkr, ↓reduceDIte, add_zero, ceilVec_q_coord γ μ (not_lt.mp hkr),
        vertexVecQ_apply, vertexVec_last_apply, hk0, Int.fract]
      push_cast; ring

/-- The cone functional evaluates `ceilVec γ μ` to `⌈μ * p_{r-1}⌉`. -/
@[simp]
theorem coneFunctional_ceilVec (γ : GammaVec) (μ : ℚ) :
    coneFunctional γ (ceilVec γ μ) =
      ⌈μ * (γ.p ⟨γ.r - 1, Nat.sub_lt γ.hr Nat.one_pos⟩ : ℚ)⌉ := by
  rw [coneFunctional_def, ceilVec_coord_zero, sum_fin_dim_split γ]; simp only [↓reduceIte, zero_add]
  have hp : (∑ i : Fin (γ.r - 1), if (pCoord γ i).1 = 0 then 0 else ceilVec γ μ (pCoord γ i)) =
      ∑ i : Fin (γ.r - 1), ⌈μ * (γ.p ⟨i.1, by omega⟩ : ℚ)⌉ :=
    Finset.sum_congr rfl fun i _ ↦ by
      simp only [pCoord, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      rw [ceilVec_p_coord γ μ (by simp) (by simp; omega)]; simp
  have hq : (∑ j : Fin (γ.s - 1), if (qCoord γ j).1 = 0 then 0 else ceilVec γ μ (qCoord γ j)) =
      -∑ j : Fin (γ.s - 1), ⌊μ * (γ.q ⟨j.1, by omega⟩ : ℚ)⌋ := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [qCoord, show γ.r + j.1 ≠ 0 by have := γ.hr; omega, ↓reduceIte]
      exact ceilVec_q_apply γ μ j
  rw [hp, hq, sum_p_split γ fun i ↦ ⌈μ * (γ.p i : ℚ)⌉]; ring

/-- At `μ = 0`, `ceilVec γ 0 = 0`. -/
@[simp] theorem ceilVec_zero (γ : GammaVec) : ceilVec γ 0 = 0 := by
  ext k; rw [ceilVec_def]; split_ifs <;> simp

/-- At `μ = 1`, `ceilVec γ 1 = vertexVec γ (Fin.last γ.dim)`. -/
@[simp] theorem ceilVec_one (γ : GammaVec) : ceilVec γ 1 = vertexVec γ (Fin.last γ.dim) := by
  ext k; rw [ceilVec_def, vertexVec_last_apply]; split_ifs
  · simp only [one_mul, Int.ceil_natCast, Int.floor_natCast]
    have hq : (∑ i : Fin γ.r, (γ.p i : ℤ)) = ∑ j : Fin γ.s, (γ.q j : ℤ) := by
      exact_mod_cast γ.h_sum
    rw [hq, sum_q_split γ fun j ↦ (γ.q j : ℤ), γ.hq_last, Nat.cast_one]; ring
  · simp
  · simp

/-- `weight (ceilVec γ 1) = 1`. -/
theorem weight_ceilVec_one (γ : GammaVec) : weight (ceilVec γ 1) = 1 := by
  rw [ceilVec_one, weight_vertexVec]

/-- `depth (ceilVec γ 1) = -(L - 1)`. -/
theorem depth_ceilVec_one (γ : GammaVec) :
    depth (ceilVec γ 1) = -((γ.natLength : ℤ) - 1) := by rw [ceilVec_one, depth_vertexVec_last]

/-- Every ceiling vector `ceilVec γ μ` with `0 ≤ μ` belongs to `conePoints γ`. -/
theorem ceilVec_mem_conePoints (γ : GammaVec) {μ : ℚ} (hμ : 0 ≤ μ) :
    ceilVec γ μ ∈ conePoints γ := by
  rw [mem_conePoints_iff, mem_coneDelta_iff]
  let cQ : Fin (γ.dim + 1) → ℚ := fun i ↦
    if i.1 = 0 then Int.fract (-μ * (γ.p ⟨γ.r - 1, Nat.sub_lt γ.hr Nat.one_pos⟩ : ℚ))
    else if hir : i.1 < γ.r then Int.fract (-μ * (γ.p ⟨i.1 - 1, by omega⟩ : ℚ))
    else if hid : i.1 < γ.dim then
      Int.fract (μ * (γ.q ⟨i.1 - γ.r, by have := γ.dim_def; omega⟩ : ℚ))
    else μ
  refine ⟨fun i ↦ (cQ i : ℝ), fun i ↦ ?_, ?_⟩
  · have : 0 ≤ cQ i := by dsimp only [cQ]; split_ifs <;> first | exact Int.fract_nonneg _ | exact hμ
    exact Rat.cast_nonneg.mpr this
  · ext k
    rw [Finset.sum_apply, intEmbed_apply, Fin.sum_univ_castSucc, sum_fin_dim_split γ]
    have hq := congrArg (Rat.cast (K := ℝ)) (ceilVec_eq_comb γ μ k)
    simp only [Rat.cast_intCast, Rat.cast_add, Rat.cast_mul, Rat.cast_sum, vertexVecQ_apply] at hq
    have hc0 : cQ (⟨0, γ.dim_pos⟩ : Fin γ.dim).castSucc =
        Int.fract (-μ * (γ.p ⟨γ.r - 1, Nat.sub_lt γ.hr Nat.one_pos⟩ : ℚ)) := by simp [cQ]
    have hcl : cQ (Fin.last γ.dim) = μ := by simp [cQ, γ.dim_pos.ne', not_lt.mpr γ.r_le_dim]
    have hcp : ∀ i : Fin (γ.r - 1), cQ (pVert γ i) = Int.fract (-μ * (γ.p ⟨i.1, by omega⟩ : ℚ)) :=
      fun i ↦ by simp [cQ, pVert, pCoord, show i.1 + 1 < γ.r by omega]
    have hcq : ∀ j : Fin (γ.s - 1), cQ (qVert γ j) = Int.fract (μ * (γ.q ⟨j.1, by omega⟩ : ℚ)) :=
      fun j ↦ by
        simp only [cQ, qVert, qCoord, Fin.val_castSucc, show γ.r + j.1 ≠ 0 by have := γ.hr; omega,
          ↓reduceIte, show ¬ γ.r + j.1 < γ.r by omega, ↓reduceDIte,
          show γ.r + j.1 < γ.dim from (qCoord γ j).isLt, Nat.add_sub_cancel_left]
    simp only [Pi.smul_apply, smul_eq_mul, vertexVecR_apply]
    rw [hq, hc0, hcl, show (⟨0, γ.dim_pos⟩ : Fin γ.dim).castSucc = 0 from Fin.ext rfl]
    simp_rw [show ∀ i : Fin (γ.r - 1), (pCoord γ i).castSucc = pVert γ i from fun _ ↦ rfl,
      show ∀ j : Fin (γ.s - 1), (qCoord γ j).castSucc = qVert γ j from fun _ ↦ rfl, hcp, hcq]
    simp only [pVert, qVert, pCoord, qCoord, Fin.castSucc_mk]
    ring

/-- Depth of `ceilVec γ μ` for `0 ≤ μ` is `-∑_{j < s-1} ⌊μ * q_j⌋`. -/
theorem depth_ceilVec (γ : GammaVec) {μ : ℚ} (hμ : 0 ≤ μ) :
    depth (ceilVec γ μ) = -∑ j : Fin (γ.s - 1), ⌊μ * (γ.q ⟨j.1, by omega⟩ : ℚ)⌋ := by
  rw [depth_def, sum_fin_dim_split γ]
  have h0 : min (ceilVec γ μ ⟨0, γ.dim_pos⟩) 0 = 0 :=
    min_eq_right (vertexVec_coord_nonneg_of_mem_conePoints γ (ceilVec_mem_conePoints γ hμ) γ.hr)
  have hp : (∑ i : Fin (γ.r - 1), min (ceilVec γ μ (pCoord γ i)) 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ min_eq_right (vertexVec_coord_nonneg_of_mem_conePoints γ
      (ceilVec_mem_conePoints γ hμ) (by simp [pCoord]; omega))
  have hq : (∑ j : Fin (γ.s - 1), min (ceilVec γ μ (qCoord γ j)) 0) =
      -∑ j : Fin (γ.s - 1), ⌊μ * (γ.q ⟨j.1, by omega⟩ : ℚ)⌋ := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [qCoord, ceilVec_q_apply]
      exact min_eq_left (neg_nonpos.mpr (Int.floor_nonneg.mpr (mul_nonneg hμ (Nat.cast_nonneg _))))
  rw [h0, hp, hq, add_zero, zero_add]

/-- Weight of `ceilVec γ μ` for `0 ≤ μ < 1` equals `fracWeightInt γ.p γ.q μ`. -/
theorem weight_ceilVec_of_lt_one (γ : GammaVec) {μ : ℚ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) :
    weight (ceilVec γ μ) = fracWeightInt γ.p γ.q μ := by
  rw [weight_of_pos γ.dim_pos, ceilVec_coord_zero, fracWeightInt_def,
    sum_q_split γ fun j ↦ ⌊(γ.q j : ℚ) * μ⌋]
  have hlast : ⌊(γ.q ⟨γ.s - 1, Nat.sub_lt γ.hs Nat.one_pos⟩ : ℚ) * μ⌋ = 0 := by
    rw [γ.hq_last, Nat.cast_one, one_mul]; exact Int.floor_eq_zero_iff.mpr ⟨hμ0, hμ1⟩
  rw [hlast, add_zero]
  have hp : (∑ i : Fin γ.r, ⌈μ * (γ.p i : ℚ)⌉) = -∑ i : Fin γ.r, ⌊-(γ.p i : ℚ) * μ⌋ := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [show -(γ.p i : ℚ) * μ = -(μ * (γ.p i : ℚ)) by ring, Int.floor_neg, neg_neg]
  have hq : (∑ j : Fin (γ.s - 1), ⌊μ * (γ.q ⟨j.1, by omega⟩ : ℚ)⌋) =
      ∑ j : Fin (γ.s - 1), ⌊(γ.q ⟨j.1, by omega⟩ : ℚ) * μ⌋ :=
    Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]
  rw [hp, hq]

/-- Rational form (`eq:wt-ceil` line 1): `(weight (ceilVec γ μ) : ℚ) = fracWeight γ.p γ.q μ`
for `0 ≤ μ < 1`. -/
theorem weight_ceilVec_rat_of_lt_one (γ : GammaVec) {μ : ℚ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) :
    (weight (ceilVec γ μ) : ℚ) = fracWeight γ.p γ.q μ := by
  rw [weight_ceilVec_of_lt_one γ hμ0 hμ1, ← fracWeight_eq_fracWeightInt γ.h_sum]

/-- $p$-adic valuation formula (`eq:wt-ceil` line 3) for `weight (ceilVec γ μ)`. -/
theorem weight_ceilVec_eq_padicValRat (γ : GammaVec) {P : ℕ} [Fact P.Prime]
    (hP : P ≡ 1 [MOD γ.level]) {μ : ℚ}
    (hμ : μ ∈ alphaMultiset γ.p + betaMultiset γ.q) (hμ1 : μ < 1) :
    weight (ceilVec γ μ) =
      (γ.r : ℤ) + padicValRat P (hypergeomCoeff (alphaList γ.p) (betaList γ.q)
        (μ.num.toNat * (P - 1) / μ.den)) - ((betaMultiset γ.q).count μ : ℤ) := by
  have hp_mod : ∀ i, P ≡ 1 [MOD γ.p i] := fun i ↦ hP.of_dvd (γ.p_dvd_level i)
  have hq_mod : ∀ j, P ≡ 1 [MOD γ.q j] := fun j ↦ hP.of_dvd (γ.q_dvd_level j)
  have hμ_props : 0 < μ ∧ μ ≤ 1 ∧ P ≡ 1 [MOD μ.den] := by
    rcases Multiset.mem_add.mp hμ with ha | hb
    · exact mem_alphaList_props γ.hp_pos hp_mod
        (by rwa [← Multiset.mem_coe, alphaList_coe_eq_alphaMultiset])
    · exact mem_betaList_props γ.hq_pos hq_mod
        (by rwa [← Multiset.mem_coe, betaList_coe_eq_betaMultiset])
  have hnd : ¬ P ∣ (-μ).den := by
    have hdvd : μ.den ∣ P - 1 := (Nat.modEq_iff_dvd' (Fact.out : P.Prime).pos).mp hμ_props.2.2.symm
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt (Fact.out : P.Prime).one_lt) hdvd
    have := (Fact.out : P.Prime).pos
    simpa using fun h ↦ by have := Nat.le_of_dvd μ.den_pos h; omega
  have hk : ((μ.num.toNat * (P - 1) / μ.den : ℕ) : ℚ) = μ * ((P : ℚ) - 1) := by
    rw [← firstPadicDigit_ratToPadicInt_neg hμ_props.1.le hμ_props.2.1 hμ_props.2.2 hnd]
    exact firstPadicDigit_neg_rat hμ_props.1.le hμ_props.2.1 hμ_props.2.2
      (coe_ratToPadicInt P (-μ) hnd)
  have hsum := sum_fract_neg_add_sum_fract_eq γ.hp_pos γ.hq_pos γ.h_sum hp_mod hq_mod
    hμ_props.1 hμ_props.2.1 hk
  have hcnt : (betaList γ.q).count μ = (betaMultiset γ.q).count μ := by
    rw [← Multiset.coe_count, betaList_coe_eq_betaMultiset]
  have hfw : fracWeight γ.p γ.q μ =
      (∑ i : Fin γ.r, Int.fract (-μ * (γ.p i : ℚ))) +
        ∑ j : Fin γ.s, Int.fract (μ * (γ.q j : ℚ)) := by
    rw [fracWeight_def]; congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [show -(γ.p i : ℚ) * μ = -μ * (γ.p i : ℚ) by ring]
    · exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]
  have hQ : (weight (ceilVec γ μ) : ℚ) =
      (((γ.r : ℤ) + padicValRat P (hypergeomCoeff (alphaList γ.p) (betaList γ.q)
        (μ.num.toNat * (P - 1) / μ.den)) - ((betaMultiset γ.q).count μ : ℤ) : ℤ) : ℚ) := by
    rw [weight_ceilVec_rat_of_lt_one γ hμ_props.1.le hμ1, hfw, hsum, hcnt]; push_cast; rfl
  exact Int.cast_injective (α := ℚ) hQ

private theorem combinedList_le_beta_iff_le {r s : ℕ} (p : Fin r → ℕ) (q : Fin s → ℕ)
    {μ : ℚ} {i : ℕ} (hi : i < (combinedList p q).length)
    (hget : (combinedList p q)[i] = ⟨μ, .beta⟩)
    (hlast : ∀ j (hj : j < (combinedList p q).length), i < j → (combinedList p q)[j] ≠ ⟨μ, .beta⟩)
    {j : ℕ} (hj : j < (combinedList p q).length) :
    (combinedList p q)[j] ≤ ⟨μ, .beta⟩ ↔ j ≤ i := by
  constructor
  · intro hle; by_contra hgt; push Not at hgt
    have hge : ⟨μ, .beta⟩ ≤ (combinedList p q)[j] :=
      hget ▸ List.pairwise_iff_getElem.mp (combinedList_pairwise_le p q) i j hi hj hgt
    exact hlast j hj hgt (le_antisymm hle hge)
  · intro hji; rcases eq_or_lt_of_le hji with rfl | hlt
    · exact hget.le
    · exact hget ▸ List.pairwise_iff_getElem.mp (combinedList_pairwise_le p q) j i hj hi hlt

/-- `eq:wt-mu-before`: stepping back `l ≤ n_{μ, β}` places from the last occurrence of `⟨μ, .beta⟩`
increases the zig-zag height by `l`. -/
theorem zigZagHeight_sub_eq_add_of_last_beta (γ : GammaVec) {μ : ℚ} {i : ℕ}
    (hi : i < (combinedList γ.p γ.q).length)
    (hget : (combinedList γ.p γ.q)[i] = ⟨μ, .beta⟩)
    (hlast : ∀ j (hj : j < (combinedList γ.p γ.q).length), i < j →
      (combinedList γ.p γ.q)[j] ≠ ⟨μ, .beta⟩)
    {l : ℕ} (hl : l ≤ (betaMultiset γ.q).count μ) :
    zigZagHeight (γ.r : ℤ) (combinedList γ.p γ.q) (i + 1 - l) =
      zigZagHeight (γ.r : ℤ) (combinedList γ.p γ.q) (i + 1) + (l : ℤ) := by
  have hcnt : ((combinedList γ.p γ.q).take (i + 1)).count ⟨μ, .beta⟩ =
      (betaMultiset γ.q).count μ := by
    have hall : (combinedList γ.p γ.q).count ⟨μ, .beta⟩ = (betaMultiset γ.q).count μ := by
      rw [← Multiset.coe_count, combinedList_def, coe_zigZagList, count_taggedMultiset_beta]
    rw [← hall]; conv_rhs => rw [← List.take_append_drop (i + 1) (combinedList γ.p γ.q)]
    rw [List.count_append]
    have hdrop : ((combinedList γ.p γ.q).drop (i + 1)).count ⟨μ, .beta⟩ = 0 := by
      rw [List.count_eq_zero]; intro hmem
      rcases List.mem_iff_getElem.mp hmem with ⟨j, hj, hjeq⟩; rw [List.getElem_drop] at hjeq
      exact hlast (i + 1 + j) (by rw [List.length_drop] at hj; omega) (by omega) hjeq
    omega
  have hle_i : (betaMultiset γ.q).count μ ≤ i + 1 := by
    have := List.count_le_length (a := (⟨μ, .beta⟩ : DatumItem))
      (l := (combinedList γ.p γ.q).take (i + 1))
    rw [hcnt, List.length_take] at this; omega
  have hblock : ∀ t, i + 1 - (betaMultiset γ.q).count μ ≤ t → (ht2 : t ≤ i) →
      (combinedList γ.p γ.q)[t]'(by omega) = ⟨μ, .beta⟩ := fun t ht1 ht2 ↦ by
    by_contra hne
    have hlt_item : (combinedList γ.p γ.q)[t]'(by omega) < ⟨μ, .beta⟩ :=
      lt_of_le_of_ne ((combinedList_le_beta_iff_le γ.p γ.q hi hget hlast (by omega)).mpr ht2) hne
    have hpref : (((combinedList γ.p γ.q).take (i + 1)).take (t + 1)).count ⟨μ, .beta⟩ = 0 := by
      rw [List.count_eq_zero]; intro hmem
      rcases List.mem_iff_getElem.mp hmem with ⟨u, hu, hueq⟩
      rw [List.getElem_take, List.getElem_take] at hueq
      have hu_le : u ≤ t := by rw [List.length_take, List.length_take] at hu; omega
      have hle_t : (combinedList γ.p γ.q)[u]'(by omega) ≤ (combinedList γ.p γ.q)[t]'(by omega) :=
        (eq_or_lt_of_le hu_le).elim (fun h ↦ by subst h; exact le_rfl) fun hlt ↦
          List.pairwise_iff_getElem.mp (combinedList_pairwise_le γ.p γ.q)
            u t (by omega) (by omega) hlt
      exact not_lt_of_ge (hueq ▸ hle_t) hlt_item
    have hbd := List.count_le_length (a := (⟨μ, .beta⟩ : DatumItem))
      (l := ((combinedList γ.p γ.q).take (i + 1)).drop (t + 1))
    have htd : ((combinedList γ.p γ.q).take (i + 1)).count ⟨μ, .beta⟩ =
        (((combinedList γ.p γ.q).take (i + 1)).drop (t + 1)).count ⟨μ, .beta⟩ := by
      conv_lhs => rw [← List.take_append_drop (t + 1) ((combinedList γ.p γ.q).take (i + 1))]
      rw [List.count_append, hpref, zero_add]
    rw [← htd, hcnt, List.length_drop, List.length_take] at hbd; omega
  induction l with
  | zero => simp
  | succ l ih =>
    have hstep := zigZagHeight_succ (γ.r : ℤ) (combinedList γ.p γ.q) (k := i - l) (by omega)
    rw [show i - l + 1 = i + 1 - l by omega, hblock (i - l) (by omega) (by omega),
      DatumKind.step_beta] at hstep
    have hprev := ih (Nat.le_of_succ_le hl) hblock
    rw [hprev] at hstep
    rw [show i + 1 - (l + 1) = i - l by omega]; push_cast; omega

/-- `eq:wt-mu`: for `μ < 1`, `weight (ceilVec γ μ)` equals the zig-zag height immediately after the
last occurrence of `⟨μ, .beta⟩` in `combinedList γ.p γ.q`. -/
theorem weight_ceilVec_eq_zigZagHeight_last_beta (γ : GammaVec) {μ : ℚ} (hμ1 : μ < 1) {i : ℕ}
    (hi : i < (combinedList γ.p γ.q).length)
    (hget : (combinedList γ.p γ.q)[i] = ⟨μ, .beta⟩)
    (hlast : ∀ j (hj : j < (combinedList γ.p γ.q).length), i < j →
      (combinedList γ.p γ.q)[j] ≠ ⟨μ, .beta⟩) :
    weight (ceilVec γ μ) = zigZagHeight (γ.r : ℤ) (combinedList γ.p γ.q) (i + 1) := by
  have hμ_mem : μ ∈ betaMultiset γ.q := by
    have h := List.getElem_mem hi; rw [hget, mem_combinedList] at h
    exact h.resolve_left (fun h' ↦ by cases h'.1) |>.2
  have hμ_ioc := mem_Ioc_of_mem_betaMultiset hμ_mem
  rw [weight_ceilVec_of_lt_one γ hμ_ioc.1.le hμ1,
    fracWeightInt_eq_card_filter γ.hp_pos γ.hq_pos hμ_ioc.1 hμ_ioc.2,
    zigZagHeight_eq_init_add_count_sub]
  have hle_iff : ∀ {j : ℕ} (hj : j < (combinedList γ.p γ.q).length),
      (combinedList γ.p γ.q)[j]'hj ≤ ⟨μ, .beta⟩ ↔ j ≤ i :=
    fun hj ↦ combinedList_le_beta_iff_le γ.p γ.q hi hget hlast hj
  have hcount_split : ∀ (kd : DatumKind) (P : ℚ → Bool),
      (∀ x : DatumItem, x.kind = kd → (P x.val = true ↔ x ≤ ⟨μ, .beta⟩)) →
      ((combinedList γ.p γ.q).take (i + 1)).countP (·.kind == kd) =
        (combinedList γ.p γ.q).countP (fun x ↦ x.kind == kd && P x.val) := fun kd P hP ↦ by
    conv_rhs => rw [← List.take_append_drop (i + 1) (combinedList γ.p γ.q), List.countP_append]
    have hdrop :
        ((combinedList γ.p γ.q).drop (i + 1)).countP (fun x ↦ x.kind == kd && P x.val) = 0 := by
      rw [List.countP_eq_zero]; intro y hy
      rcases List.mem_iff_getElem.mp hy with ⟨j, hj, rfl⟩; rw [List.getElem_drop]
      have hlt : i + 1 + j < (combinedList γ.p γ.q).length := by rw [List.length_drop] at hj; omega
      have hnot : ¬ (combinedList γ.p γ.q)[i + 1 + j] ≤ ⟨μ, .beta⟩ := mt (hle_iff hlt).mp (by omega)
      by_cases hkd : (combinedList γ.p γ.q)[i + 1 + j].kind = kd
      · simp [hkd, show P (combinedList γ.p γ.q)[i + 1 + j].val = false from
          Bool.eq_false_iff.mpr fun ht ↦ hnot ((hP _ hkd).mp ht)]
      · simp [hkd]
    rw [hdrop, add_zero]
    refine List.countP_congr fun x hx ↦ ?_
    rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩; rw [List.getElem_take]
    have hj_le : j ≤ i := by rw [List.length_take] at hj; omega
    have hle := (hle_iff (by omega)).mpr hj_le
    by_cases hkd : (combinedList γ.p γ.q)[j].kind = kd
    · simp [hkd, (hP _ hkd).mpr hle]
    · simp [hkd]
  have hα : ((combinedList γ.p γ.q).take (i + 1)).countP (·.kind == .alpha) =
      ((alphaMultiset γ.p).filter (· < μ)).card := by
    rw [hcount_split .alpha (fun a ↦ decide (a < μ)) (fun x hx ↦ by
      simp only [decide_eq_true_eq, DatumItem.le_iff, hx, DatumKind.not_alpha_le_beta, and_false,
        or_false])]
    simpa [combinedList_def] using
      zigZagList_countP_kind_and (alphaMultiset γ.p) (betaMultiset γ.q) .alpha
        (fun a ↦ decide (a < μ))
  have hβ : ((combinedList γ.p γ.q).take (i + 1)).countP (·.kind == .beta) =
      ((betaMultiset γ.q).filter (· ≤ μ)).card := by
    rw [hcount_split .beta (fun b ↦ decide (b ≤ μ)) (fun x hx ↦ by
      rw [decide_eq_true_eq, DatumItem.le_iff, hx]; simp [le_iff_lt_or_eq])]
    simpa [combinedList_def] using
      zigZagList_countP_kind_and (alphaMultiset γ.p) (betaMultiset γ.q) .beta
        (fun b ↦ decide (b ≤ μ))
  rw [hα, hβ]

/-- Combined $p$-adic and zig-zag identity (`eq:wt-mu`) for any prime `P ≡ 1 [MOD γ.level]`. -/
theorem weight_ceilVec_eq_zigZagHeight_via_padicValRat (γ : GammaVec) {P : ℕ} [Fact P.Prime]
    (hP : P ≡ 1 [MOD γ.level]) {μ : ℚ} (hμ1 : μ < 1) {i : ℕ}
    (hi : i < (combinedList γ.p γ.q).length)
    (hget : (combinedList γ.p γ.q)[i] = ⟨μ, .beta⟩)
    (hlast : ∀ j (hj : j < (combinedList γ.p γ.q).length), i < j →
      (combinedList γ.p γ.q)[j] ≠ ⟨μ, .beta⟩) :
    weight (ceilVec γ μ) =
      zigZagHeight (γ.r : ℤ) (combinedList γ.p γ.q) (i + 1 - (betaMultiset γ.q).count μ) -
        ((betaMultiset γ.q).count μ : ℤ) ∧
    zigZagHeight (γ.r : ℤ) (combinedList γ.p γ.q) (i + 1 - (betaMultiset γ.q).count μ) =
      (γ.r : ℤ) + padicValRat P (hypergeomCoeff (alphaList γ.p) (betaList γ.q)
        (μ.num.toNat * (P - 1) / μ.den)) := by
  have h1 := weight_ceilVec_eq_zigZagHeight_last_beta γ hμ1 hi hget hlast
  have h2 := zigZagHeight_sub_eq_add_of_last_beta γ hi hget hlast le_rfl
  have hμ_mem : μ ∈ betaMultiset γ.q :=
    ((mem_combinedList.mp (hget ▸ List.getElem_mem hi)).resolve_left fun h ↦ by cases h.1).2
  have h3 := weight_ceilVec_eq_padicValRat γ hP (Multiset.mem_add.mpr (Or.inr hμ_mem)) hμ1
  exact ⟨by omega, by omega⟩

/-! ### 2. Primitive Elements and Generating Lemmas (`lem:1`, `lem:2`) -/

/-- A lattice vector is primitive if its depth is strictly negative. -/
def isPrimitive {n : ℕ} (v : Fin n → ℤ) : Prop := depth v < 0
/-- Definitional unfolding of `isPrimitive`. -/
theorem isPrimitive_def {n : ℕ} (v : Fin n → ℤ) : isPrimitive v = (depth v < 0) := by rfl
/-- Characterization of `isPrimitive`. -/
@[simp] theorem isPrimitive_iff {n : ℕ} (v : Fin n → ℤ) : isPrimitive v ↔ depth v < 0 := Iff.rfl

/-- An element of `conePoints γ` is primitive iff it does not lie in `subconeH γ`. -/
theorem isPrimitive_iff_notMem_subconeH (γ : GammaVec) {v : Fin γ.dim → ℤ}
    (hv : v ∈ conePoints γ) : isPrimitive v ↔ v ∉ subconeH γ := by
  rw [isPrimitive_iff, mem_subconeH_iff_depth_eq_zero γ hv]; have := depth_nonpos v; omega

/-- Index set `S_b = {j < s - 1 | b * q_j ∈ ℤ}` of denominator entries hit by `b`. -/
def betaHitSet (γ : GammaVec) (b : ℚ) : Finset (Fin (γ.s - 1)) :=
  Finset.univ.filter fun j ↦ (b * (γ.q ⟨j.1, by omega⟩ : ℚ)).den = 1

/-- Definitional unfolding of `betaHitSet`. -/
theorem betaHitSet_def (γ : GammaVec) (b : ℚ) :
    betaHitSet γ b =
      Finset.univ.filter fun j ↦ (b * (γ.q ⟨j.1, by omega⟩ : ℚ)).den = 1 := by rfl

/-- Membership in `betaHitSet γ b` iff `b * q_j ∈ ℤ`. -/
@[simp] theorem mem_betaHitSet_iff (γ : GammaVec) (b : ℚ) (j : Fin (γ.s - 1)) :
    j ∈ betaHitSet γ b ↔ ∃ m : ℤ, b * (γ.q ⟨j.1, by omega⟩ : ℚ) = m := by
  rw [betaHitSet_def, Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
  exact ⟨fun h ↦ ⟨(b * (γ.q ⟨j.1, by omega⟩ : ℚ)).num, ((Rat.den_eq_one_iff _).mp h).symm⟩,
    fun ⟨m, hm⟩ ↦ by rw [hm, Rat.den_intCast]⟩

/-- Membership in `betaHitSet γ b` iff `b * q_j = ⌊b * q_j⌋`. -/
theorem mem_betaHitSet_iff_eq_floor (γ : GammaVec) (b : ℚ) (j : Fin (γ.s - 1)) :
    j ∈ betaHitSet γ b ↔
      b * (γ.q ⟨j.1, by omega⟩ : ℚ) = (⌊b * (γ.q ⟨j.1, by omega⟩ : ℚ)⌋ : ℚ) := by
  rw [mem_betaHitSet_iff]
  exact ⟨fun ⟨m, hm⟩ ↦ by rw [hm, Int.floor_intCast], fun h ↦ ⟨⌊b * (γ.q ⟨j.1, by omega⟩ : ℚ)⌋, h⟩⟩

/-- At `b = 1`, `betaHitSet γ 1 = Finset.univ`. -/
@[simp] theorem betaHitSet_one (γ : GammaVec) : betaHitSet γ 1 = Finset.univ := by
  ext j; simp only [mem_betaHitSet_iff, Finset.mem_univ, iff_true, one_mul]
  exact ⟨γ.q ⟨j.1, by omega⟩, by simp⟩

/-- At `b = 1`, `(betaHitSet γ 1).card = γ.s - 1`. -/
theorem card_betaHitSet_one (γ : GammaVec) : (betaHitSet γ 1).card = γ.s - 1 := by
  rw [betaHitSet_one, Finset.card_univ, Fintype.card_fin]

/-- For `b ∈ (0, 1)`, `(betaHitSet γ b).card = (betaMultiset γ.q).count b`. -/
theorem card_betaHitSet_of_lt_one (γ : GammaVec) {b : ℚ} (hb0 : 0 < b) (hb1 : b < 1) :
    (betaHitSet γ b).card = (betaMultiset γ.q).count b := by
  rw [count_betaMultiset_of_lt_one γ.hq_pos hb0 hb1]
  refine Finset.card_bij (fun j _ ↦ ⟨j.1, by omega⟩)
    (fun j hj ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (mem_betaHitSet_iff_eq_floor γ b j).mp hj⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)) (fun k hk ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  have hk_lt : k.1 < γ.s - 1 := by
    by_contra hge
    have hkeq : k = ⟨γ.s - 1, Nat.sub_lt γ.hs Nat.one_pos⟩ :=
      Fin.ext (by dsimp; have := k.isLt; omega)
    rw [hkeq, γ.hq_last, Nat.cast_one, mul_one, Int.floor_eq_zero_iff.mpr ⟨hb0.le, hb1⟩,
      Int.cast_zero] at hk
    exact hb0.ne' hk
  exact ⟨⟨k.1, hk_lt⟩, (mem_betaHitSet_iff_eq_floor γ b ⟨k.1, hk_lt⟩).mpr hk, Fin.ext rfl⟩

/-- Every `b ∈ betaMultiset γ.q` has nonempty `betaHitSet γ b`. -/
theorem betaHitSet_nonempty_of_mem (γ : GammaVec) {b : ℚ} (hb : b ∈ betaMultiset γ.q) :
    (betaHitSet γ b).Nonempty := by
  have hioc := mem_Ioc_of_mem_betaMultiset hb
  rcases eq_or_lt_of_le hioc.2 with rfl | hb1
  · rw [betaHitSet_one]; exact ⟨⟨0, by have := γ.two_le_s; omega⟩, Finset.mem_univ _⟩
  · rw [← Finset.card_pos, card_betaHitSet_of_lt_one γ hioc.1 hb1]; exact Multiset.count_pos.mpr hb

/-- Exact floor-increment formula across an interval `(b₁, b₂)` containing no elements of `β`. -/
theorem floor_mul_q_eq_add_ite_of_no_beta_between (γ : GammaVec) {b₁ b₂ : ℚ}
    (hb₁ : 0 ≤ b₁) (h12 : b₁ < b₂) (hb₂ : b₂ ≤ 1)
    (hgap : ∀ b ∈ betaMultiset γ.q, ¬ (b₁ < b ∧ b < b₂)) (j : Fin (γ.s - 1)) :
    ⌊b₂ * (γ.q ⟨j.1, by omega⟩ : ℚ)⌋ =
      ⌊b₁ * (γ.q ⟨j.1, by omega⟩ : ℚ)⌋ + if j ∈ betaHitSet γ b₂ then 1 else 0 := by
  set qj : ℕ := γ.q ⟨j.1, by omega⟩
  have hqj_pos : (0 : ℚ) < qj := Nat.cast_pos.mpr (γ.hq_pos _)
  have hlt : b₁ * (qj : ℚ) < b₂ * (qj : ℚ) := mul_lt_mul_of_pos_right h12 hqj_pos
  have hno : ∀ m : ℤ, b₁ * (qj : ℚ) < (m : ℚ) → (m : ℚ) < b₂ * (qj : ℚ) → False := fun m h1 h2 ↦ by
    have hm_pos : 0 < m := by exact_mod_cast (mul_nonneg hb₁ hqj_pos.le).trans_lt h1
    have hm_le : m ≤ qj := by exact_mod_cast h2.le.trans (mul_le_of_le_one_left hqj_pos.le hb₂)
    have hmem : (m : ℚ) / (qj : ℚ) ∈ betaMultiset γ.q :=
      mem_betaMultiset.mpr ⟨⟨j.1, by omega⟩, mem_unitFractions.mpr ⟨m.toNat, by omega, by omega,
        by rw [show ((m.toNat : ℕ) : ℚ) = (m : ℚ) by exact_mod_cast Int.toNat_of_nonneg hm_pos.le]⟩⟩
    exact hgap _ hmem ⟨(lt_div_iff₀ hqj_pos).mpr h1, (div_lt_iff₀ hqj_pos).mpr h2⟩
  by_cases hj : j ∈ betaHitSet γ b₂
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hj).elim)]
    have heq := (mem_betaHitSet_iff_eq_floor γ b₂ j).mp hj
    have hlt_fl : ⌊b₁ * (qj : ℚ)⌋ < ⌊b₂ * (qj : ℚ)⌋ := by
      exact_mod_cast (Int.floor_le _).trans_lt (heq ▸ hlt)
    by_contra hne
    have h1 : b₁ * (qj : ℚ) < ((⌊b₂ * (qj : ℚ)⌋ - 1 : ℤ) : ℚ) :=
      lt_of_lt_of_le (Int.lt_floor_add_one _)
        (by exact_mod_cast (by omega : ⌊b₁ * (qj : ℚ)⌋ + 1 ≤ _))
    have h2 : ((⌊b₂ * (qj : ℚ)⌋ - 1 : ℤ) : ℚ) < b₂ * (qj : ℚ) := by
      have : (⌊b₂ * (qj : ℚ)⌋ : ℚ) = b₂ * (qj : ℚ) := heq.symm
      push_cast; linarith
    exact hno (⌊b₂ * (qj : ℚ)⌋ - 1) h1 h2
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hj h).elim), add_zero]
    have hfl_lt : (⌊b₂ * (qj : ℚ)⌋ : ℚ) < b₂ * (qj : ℚ) :=
      lt_of_le_of_ne (Int.floor_le _)
        (Ne.symm fun h ↦ hj ((mem_betaHitSet_iff_eq_floor γ b₂ j).mpr h))
    have hle_fl : ⌊b₁ * (qj : ℚ)⌋ ≤ ⌊b₂ * (qj : ℚ)⌋ := Int.floor_mono hlt.le
    by_contra hne
    have h1 : b₁ * (qj : ℚ) < (⌊b₂ * (qj : ℚ)⌋ : ℚ) :=
      lt_of_lt_of_le (Int.lt_floor_add_one _)
        (by exact_mod_cast (by omega : ⌊b₁ * (qj : ℚ)⌋ + 1 ≤ _))
    exact hno ⌊b₂ * (qj : ℚ)⌋ h1 hfl_lt

/-- For every `b ∈ β`, the ceiling vector `ceilVec γ b` is primitive (`lem:1`). -/
theorem ceilVec_isPrimitive (γ : GammaVec) {b : ℚ} (hb : b ∈ betaMultiset γ.q) :
    isPrimitive (ceilVec γ b) := by
  have hioc := mem_Ioc_of_mem_betaMultiset hb
  obtain ⟨j₀, hj₀⟩ := betaHitSet_nonempty_of_mem γ hb
  obtain ⟨m, hm⟩ := (mem_betaHitSet_iff γ b j₀).mp hj₀
  have hm_pos : 0 < m := by
    exact_mod_cast (hm ▸ mul_pos hioc.1 (Nat.cast_pos.mpr (γ.hq_pos _)) : (0 : ℚ) < m)
  rw [isPrimitive_iff, depth_ceilVec γ hioc.1.le]
  have hle := Finset.single_le_sum (f := fun j : Fin (γ.s - 1) ↦ ⌊b * (γ.q ⟨j.1, by omega⟩ : ℚ)⌋)
    (fun j _ ↦ Int.floor_nonneg.mpr (mul_nonneg hioc.1.le (Nat.cast_nonneg _))) (Finset.mem_univ j₀)
  rw [hm, Int.floor_intCast] at hle; omega

/-- The ceiling-vector map `b ↦ ceilVec γ b` is injective on `β` (`lem:1`). -/
theorem ceilVec_injOn_beta (γ : GammaVec) :
    Set.InjOn (ceilVec γ) {b | b ∈ betaMultiset γ.q} := by
  intro b₁ hb₁ b₂ hb₂ heq; by_contra hne
  have haux : ∀ {x y : ℚ}, y ∈ betaMultiset γ.q → x < y → ceilVec γ x ≠ ceilVec γ y := by
    intro x y hy hxy hxy_eq
    obtain ⟨j, hj⟩ := betaHitSet_nonempty_of_mem γ hy
    obtain ⟨m, hm⟩ := (mem_betaHitSet_iff γ y j).mp hj
    have hfl_lt : ⌊x * (γ.q ⟨j.1, by omega⟩ : ℚ)⌋ < ⌊y * (γ.q ⟨j.1, by omega⟩ : ℚ)⌋ := by
      rw [hm, Int.floor_intCast]
      exact_mod_cast (Int.floor_le _).trans_lt
        (hm ▸ mul_lt_mul_of_pos_right hxy (Nat.cast_pos.mpr (γ.hq_pos _)))
    have hc := congrArg (fun v : Fin γ.dim → ℤ ↦ v (qCoord γ j)) hxy_eq
    simp only [qCoord, ceilVec_q_apply] at hc; omega
  exact (lt_or_gt_of_ne hne).elim (fun h ↦ haux hb₂ h heq) (fun h ↦ haux hb₁ h heq.symm)

/-- Across any consecutive step `b₁ < b₂` with no element of `β` strictly between `b₁` and `b₂`,
`u_{b₂} + ∑_{j ∈ S_{b₂}} e_{r-1+j} - u_{b₁} ∈ H` (`lem:1`, repaired to `e_{r-1+j}`). -/
theorem ceilVec_add_hitSum_sub_mem_subconeH (γ : GammaVec) {b₁ b₂ : ℚ}
    (hb₁ : 0 ≤ b₁) (h12 : b₁ < b₂) (hb₂ : b₂ ≤ 1)
    (hgap : ∀ b ∈ betaMultiset γ.q, ¬ (b₁ < b ∧ b < b₂)) :
    ceilVec γ b₂ +
      (∑ j ∈ betaHitSet γ b₂,
        vertexVec γ ⟨γ.r + j.1, by have := γ.dim_def; have := j.isLt; have := γ.hs; omega⟩) -
      ceilVec γ b₁ ∈ subconeH γ := by
  set Ssum : Fin γ.dim → ℤ := ∑ j ∈ betaHitSet γ b₂, vertexVec γ (qVert γ j)
  change ceilVec γ b₂ + Ssum - ceilVec γ b₁ ∈ subconeH γ
  rw [mem_subconeH_iff]
  have hSsum_cf : coneFunctional γ Ssum = 0 := by
    have h : ∀ s : Finset (Fin (γ.s - 1)),
        coneFunctional γ (∑ j ∈ s, vertexVec γ (qVert γ j)) = 0 :=
      fun s ↦ Finset.induction_on s (by simp) fun a s ha ih ↦ by
        rw [Finset.sum_insert ha, coneFunctional_add, coneFunctional_qVert, ih, zero_add]
    exact h _
  refine ⟨fun k hk0 ↦ ?_, ?_⟩
  · simp only [Pi.sub_apply, Pi.add_apply]
    by_cases hkr : k.1 < γ.r
    · have hS0 : Ssum k = 0 := by
        dsimp only [Ssum]; rw [Finset.sum_apply]
        exact Finset.sum_eq_zero fun j _ ↦ by
          rw [vertexVec_qVert_apply]; simp [hk0, show k.1 ≠ γ.r + j.1 by omega]
      rw [hS0, add_zero, ceilVec_p_coord γ b₂ (Nat.pos_of_ne_zero hk0) hkr,
        ceilVec_p_coord γ b₁ (Nat.pos_of_ne_zero hk0) hkr]
      have := Int.ceil_mono (mul_le_mul_of_nonneg_right h12.le
        (Nat.cast_nonneg (α := ℚ) (γ.p ⟨k.1 - 1, by omega⟩)))
      omega
    · have hge : γ.r ≤ k.1 := not_lt.mp hkr
      let jk : Fin (γ.s - 1) := ⟨k.1 - γ.r, by have := k.isLt; have := γ.dim_def; omega⟩
      have hSk : Ssum k = if jk ∈ betaHitSet γ b₂ then 1 else 0 := by
        dsimp only [Ssum]; rw [Finset.sum_apply]
        by_cases hmem : jk ∈ betaHitSet γ b₂
        · rw [ite_eq_left_iff.mpr (fun h ↦ (h hmem).elim), Finset.sum_eq_single jk]
          · rw [vertexVec_qVert_apply]; simp [jk, show γ.r + (k.1 - γ.r) = k.1 by omega]
          · intro j _ hjne; rw [vertexVec_qVert_apply]
            simp [hk0, show k.1 ≠ γ.r + j.1 from fun h ↦ hjne (Fin.ext (by simp [jk]; omega))]
          · intro h; exact absurd hmem h
        · rw [ite_eq_right_iff.mpr (fun h ↦ (hmem h).elim)]
          exact Finset.sum_eq_zero fun j hj ↦ by
            rw [vertexVec_qVert_apply]
            have hne : k.1 ≠ γ.r + j.1 := fun h ↦
              hmem (by convert hj using 1; exact Fin.ext (by simp [jk]; omega))
            simp [hk0, hne]
      rw [hSk, ceilVec_q_coord γ b₂ hge, ceilVec_q_coord γ b₁ hge]
      have hfl := floor_mul_q_eq_add_ite_of_no_beta_between γ hb₁ h12 hb₂ hgap jk
      dsimp only [jk] at hfl ⊢; omega
  · have hcf : 0 ≤ coneFunctional γ (ceilVec γ b₂ + Ssum - ceilVec γ b₁) := by
      rw [coneFunctional_sub, coneFunctional_add, hSsum_cf, add_zero, coneFunctional_ceilVec,
        coneFunctional_ceilVec]
      have := Int.ceil_mono (mul_le_mul_of_nonneg_right h12.le
        (Nat.cast_nonneg (α := ℚ) (γ.p ⟨γ.r - 1, Nat.sub_lt γ.hr Nat.one_pos⟩)))
      omega
    rw [coneFunctional_def] at hcf; omega

/-- Maximum negative denominator ratio `max_{j < s-1} (-v_{r+j} / q_j)` of `v : Fin γ.dim → ℤ`. -/
def maxNegRatio (γ : GammaVec) (v : Fin γ.dim → ℤ) : ℚ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by have := γ.two_le_s; omega⟩⟩)
    fun j : Fin (γ.s - 1) ↦ (-(v (qCoord γ j) : ℚ)) / (γ.q ⟨j.1, by omega⟩ : ℚ)

/-- Definitional unfolding of `maxNegRatio`. -/
theorem maxNegRatio_def (γ : GammaVec) (v : Fin γ.dim → ℤ) :
    maxNegRatio γ v =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by have := γ.two_le_s; omega⟩⟩)
        fun j : Fin (γ.s - 1) ↦ (-(v (qCoord γ j) : ℚ)) / (γ.q ⟨j.1, by omega⟩ : ℚ) := by rfl

/-- Each denominator ratio `-v_{r+j} / q_j` is bounded above by `maxNegRatio γ v`. -/
theorem le_maxNegRatio (γ : GammaVec) (v : Fin γ.dim → ℤ) (j : Fin (γ.s - 1)) :
    (-(v (qCoord γ j) : ℚ)) / (γ.q ⟨j.1, by omega⟩ : ℚ) ≤ maxNegRatio γ v :=
  Finset.le_sup' (f := fun j : Fin (γ.s - 1) ↦
    (-(v (qCoord γ j) : ℚ)) / (γ.q ⟨j.1, by omega⟩ : ℚ)) (Finset.mem_univ j)

/-- Upper-bound characterization of `maxNegRatio γ v`. -/
theorem maxNegRatio_le (γ : GammaVec) (v : Fin γ.dim → ℤ) {M : ℚ}
    (h : ∀ j : Fin (γ.s - 1), (-(v (qCoord γ j) : ℚ)) / (γ.q ⟨j.1, by omega⟩ : ℚ) ≤ M) :
    maxNegRatio γ v ≤ M :=
  Finset.sup'_le _ _ fun j _ ↦ h j

/-- `maxNegRatio γ v` is attained at some denominator index `j : Fin (γ.s - 1)`. -/
theorem exists_eq_maxNegRatio (γ : GammaVec) (v : Fin γ.dim → ℤ) :
    ∃ j : Fin (γ.s - 1),
      (-(v (qCoord γ j) : ℚ)) / (γ.q ⟨j.1, by omega⟩ : ℚ) = maxNegRatio γ v :=
  let ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, by have := γ.two_le_s; omega⟩⟩)
    (fun j : Fin (γ.s - 1) ↦ (-(v (qCoord γ j) : ℚ)) / (γ.q ⟨j.1, by omega⟩ : ℚ))
  ⟨j, hj.symm⟩

/-- For `v ∈ conePoints γ`, `0 < maxNegRatio γ v` holds iff `v` is primitive. -/
theorem maxNegRatio_pos_iff_isPrimitive (γ : GammaVec) {v : Fin γ.dim → ℤ}
    (hv : v ∈ conePoints γ) : 0 < maxNegRatio γ v ↔ isPrimitive v := by
  rw [isPrimitive_iff]; constructor
  · intro hpos; obtain ⟨j, hj⟩ := exists_eq_maxNegRatio γ v
    have hvneg : v (qCoord γ j) < 0 := by
      have : (0 : ℚ) < -(v (qCoord γ j) : ℚ) / (γ.q ⟨j.1, by omega⟩ : ℚ) := hj.symm ▸ hpos
      exact_mod_cast (by linarith [(lt_div_iff₀ (Nat.cast_pos.mpr (γ.hq_pos _))).mp this] :
        (v (qCoord γ j) : ℚ) < 0)
    have hle := Finset.single_le_sum (f := fun k : Fin γ.dim ↦ -min (v k) 0)
      (fun _ _ ↦ neg_nonneg.mpr (min_le_right _ _)) (Finset.mem_univ (qCoord γ j))
    rw [Finset.sum_neg_distrib, ← depth_def, min_eq_left hvneg.le] at hle; omega
  · intro hd
    have hnot : ¬ ∀ k : Fin γ.dim, 0 ≤ v k := fun h ↦ by have := (depth_eq_zero_iff v).mpr h; omega
    push Not at hnot; obtain ⟨k, hk⟩ := hnot
    have hge : γ.r ≤ k.1 := by
      by_contra hlt; push Not at hlt
      have := vertexVec_coord_nonneg_of_mem_conePoints γ hv hlt; omega
    let j : Fin (γ.s - 1) := ⟨k.1 - γ.r, by have := k.isLt; have := γ.dim_def; omega⟩
    have hkj : qCoord γ j = k := Fin.ext (by simp [qCoord, j]; omega)
    have hpos : (0 : ℚ) < (-(v (qCoord γ j) : ℚ)) / (γ.q ⟨j.1, by omega⟩ : ℚ) := by
      rw [hkj]; exact div_pos (neg_pos.mpr (by exact_mod_cast hk)) (Nat.cast_pos.mpr (γ.hq_pos _))
    exact hpos.trans_le (le_maxNegRatio γ v j)

private theorem ceil_mul_p_le_of_mem_conePoints (γ : GammaVec) {v : Fin γ.dim → ℤ}
    (hv : v ∈ conePoints γ) :
    (∀ (k : Fin γ.dim), 1 ≤ k.1 → (hkr : k.1 < γ.r) →
      ⌈maxNegRatio γ v * (γ.p ⟨k.1 - 1, by omega⟩ : ℚ)⌉ ≤ v k) ∧
    ⌈maxNegRatio γ v * (γ.p ⟨γ.r - 1, Nat.sub_lt γ.hr Nat.one_pos⟩ : ℚ)⌉ ≤ coneFunctional γ v := by
  rw [mem_conePoints_iff, mem_coneDelta_iff] at hv; obtain ⟨c, hc0, hcsum⟩ := hv
  have hk_coord : ∀ k : Fin γ.dim, (v k : ℝ) = ∑ i, c i * (vertexVec γ i k : ℝ) := fun k ↦ by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      (congrArg (fun f : Fin γ.dim → ℝ ↦ f k) hcsum).symm
  have hcast_nn : ∀ (i k : Fin γ.dim), 0 ≤ (vertexVec γ i.castSucc k : ℝ) := fun i k ↦ by
    have : 0 ≤ vertexVec γ i.castSucc k := by
      rw [vertexVec_def]; simp only [Fin.val_castSucc, i.isLt, ↓reduceIte]; split_ifs <;> decide
    exact_mod_cast this
  have hM_le_cn : (maxNegRatio γ v : ℝ) ≤ c (Fin.last γ.dim) := by
    obtain ⟨j, hj⟩ := exists_eq_maxNegRatio γ v; rw [← hj]
    have hvk := hk_coord (qCoord γ j); rw [Fin.sum_univ_castSucc] at hvk
    have hrest : 0 ≤ ∑ i : Fin γ.dim, c i.castSucc * (vertexVec γ i.castSucc (qCoord γ j) : ℝ) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc0 _) (hcast_nn i _)
    have hlast : (vertexVec γ (Fin.last γ.dim) (qCoord γ j) : ℝ) = -(γ.q ⟨j.1, by omega⟩ : ℝ) := by
      rw [vertexVec_last_apply]; simp [qCoord, γ.hr.ne', show ¬ γ.r + j.1 < γ.r by omega]
    rw [hlast] at hvk
    simpa using (div_le_iff₀ (Nat.cast_pos (α := ℝ).mpr (γ.hq_pos _))).mpr
      (by linarith : -(v (qCoord γ j) : ℝ) ≤ _)
  constructor
  · intro k hk1 hkr
    have hvk := hk_coord k; rw [Fin.sum_univ_castSucc] at hvk
    have hrest : 0 ≤ ∑ i : Fin γ.dim, c i.castSucc * (vertexVec γ i.castSucc k : ℝ) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc0 _) (hcast_nn i k)
    have hlast : (vertexVec γ (Fin.last γ.dim) k : ℝ) = (γ.p ⟨k.1 - 1, by omega⟩ : ℝ) := by
      rw [vertexVec_last_apply]; simp [show k.1 ≠ 0 by omega, hkr]
    rw [hlast] at hvk
    have hR : (maxNegRatio γ v : ℝ) * (γ.p ⟨k.1 - 1, by omega⟩ : ℝ) ≤ (v k : ℝ) :=
      (mul_le_mul_of_nonneg_right hM_le_cn (Nat.cast_nonneg _)).trans (by linarith)
    exact Int.ceil_le.mpr (by exact_mod_cast hR)
  · have hcf_eq : (coneFunctional γ v : ℝ) =
        ∑ i, c i * (coneFunctional γ (vertexVec γ i) : ℝ) := by
      simp only [coneFunctional_def, Int.cast_sub, Int.cast_sum]; rw [hk_coord ⟨0, γ.dim_pos⟩]
      have hs : (∑ k : Fin γ.dim, ((if k.1 = 0 then (0 : ℤ) else v k : ℤ) : ℝ)) =
          ∑ i, c i * ∑ k : Fin γ.dim,
            ((if k.1 = 0 then (0 : ℤ) else vertexVec γ i k : ℤ) : ℝ) := by
        trans ∑ k : Fin γ.dim, ∑ i, c i * ((if k.1 = 0 then (0 : ℤ) else vertexVec γ i k : ℤ) : ℝ)
        · exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp [hk_coord k]
        · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hs, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [Fin.sum_univ_castSucc, coneFunctional_vertexVec_last] at hcf_eq
    have hrest : 0 ≤ ∑ i : Fin γ.dim, c i.castSucc *
        (coneFunctional γ (vertexVec γ i.castSucc) : ℝ) :=
      Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hc0 _) (by exact_mod_cast coneFunctional_vertexVec_nonneg γ _)
    have hR : (maxNegRatio γ v : ℝ) * (γ.p ⟨γ.r - 1, Nat.sub_lt γ.hr Nat.one_pos⟩ : ℝ) ≤
        (coneFunctional γ v : ℝ) := by
      have := mul_le_mul_of_nonneg_right hM_le_cn
        (Nat.cast_nonneg (α := ℝ) (γ.p ⟨γ.r - 1, Nat.sub_lt γ.hr Nat.one_pos⟩))
      push_cast at hcf_eq; linarith
    exact Int.ceil_le.mpr (by exact_mod_cast hR)

/-- Canonical decomposition of a primitive element `v ∈ conePoints γ` via `maxNegRatio γ v`. -/
theorem primitive_decomp_via_maxNegRatio (γ : GammaVec) {v : Fin γ.dim → ℤ}
    (hv : v ∈ conePoints γ) (hprim : isPrimitive v) :
    let M := maxNegRatio γ v
    let c : ℕ := (⌈M⌉ - 1).toNat
    let b : ℚ := M - (c : ℚ)
    let h := v - ceilVec γ b - c • vertexVec γ (Fin.last γ.dim)
    0 < b ∧ b ≤ 1 ∧ b ∈ betaMultiset γ.q ∧ h ∈ subconeH γ ∧
      (∀ j : Fin (γ.s - 1),
        h (qCoord γ j) = v (qCoord γ j) + ⌊M * (γ.q ⟨j.1, by omega⟩ : ℚ)⌋) ∧
      v = ceilVec γ b + h + c • vertexVec γ (Fin.last γ.dim) := by
  set M := maxNegRatio γ v
  have hM_pos : 0 < M := (maxNegRatio_pos_iff_isPrimitive γ hv).mpr hprim
  have hceil_pos : 1 ≤ ⌈M⌉ := Int.lt_ceil.mpr (by exact_mod_cast hM_pos)
  set c : ℕ := (⌈M⌉ - 1).toNat
  have hcQ : (c : ℚ) = (⌈M⌉ : ℚ) - 1 := by
    exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ ⌈M⌉ - 1)
  set b : ℚ := M - (c : ℚ)
  have hb_pos : 0 < b := by dsimp only [b]; rw [hcQ]; linarith [Int.ceil_lt_add_one M]
  have hb_le : b ≤ 1 := by dsimp only [b]; rw [hcQ]; linarith [Int.le_ceil M]
  have hM_eq : M = b + (c : ℚ) := by ring
  obtain ⟨j₀, hj₀⟩ := exists_eq_maxNegRatio γ v
  have hb_mem : b ∈ betaMultiset γ.q := by
    have hqj : (0 : ℚ) < γ.q ⟨j₀.1, by omega⟩ := Nat.cast_pos.mpr (γ.hq_pos _)
    have hMq : M * (γ.q ⟨j₀.1, by omega⟩ : ℚ) = -(v (qCoord γ j₀) : ℚ) := by
      dsimp only [M]; rw [← hj₀, div_mul_cancel₀ _ hqj.ne']
    exact mem_betaMultiset.mpr ⟨⟨j₀.1, by omega⟩,
      (mem_unitFractions_iff_exists_int (γ.hq_pos _) hb_pos hb_le).mpr
        ⟨-v (qCoord γ j₀) - (c : ℤ) * (γ.q ⟨j₀.1, by omega⟩ : ℤ), by
          dsimp only [b]; push_cast; linarith⟩⟩
  set h := v - ceilVec γ b - c • vertexVec γ (Fin.last γ.dim)
  have hceil_shift : ∀ n : ℕ, ⌈M * (n : ℚ)⌉ = ⌈b * (n : ℚ)⌉ + (c : ℤ) * (n : ℤ) := fun n ↦ by
    rw [hM_eq, add_mul, show (c : ℚ) * (n : ℚ) = (((c : ℤ) * (n : ℤ) : ℤ) : ℚ) by push_cast; ring,
      Int.ceil_add_intCast]
  have hq_eq : ∀ j : Fin (γ.s - 1),
      h (qCoord γ j) = v (qCoord γ j) + ⌊M * (γ.q ⟨j.1, by omega⟩ : ℚ)⌋ := fun j ↦ by
    dsimp only [h]; rw [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul]
    rw [qCoord, ceilVec_q_apply, vertexVec_last_apply]
    simp only [show γ.r + j.1 ≠ 0 by have := γ.hr; omega, ↓reduceDIte,
      show ¬ γ.r + j.1 < γ.r by omega, Nat.add_sub_cancel_left]
    have hfl : ⌊M * (γ.q ⟨j.1, by omega⟩ : ℚ)⌋ =
        ⌊b * (γ.q ⟨j.1, by omega⟩ : ℚ)⌋ + (c : ℤ) * (γ.q ⟨j.1, by omega⟩ : ℤ) := by
      rw [hM_eq, add_mul, show (c : ℚ) * (γ.q ⟨j.1, by omega⟩ : ℚ) =
        (((c : ℤ) * (γ.q ⟨j.1, by omega⟩ : ℤ) : ℤ) : ℚ) by push_cast; ring, Int.floor_add_intCast]
    rw [hfl]; ring
  have hbounds := ceil_mul_p_le_of_mem_conePoints γ hv
  have hh_mem : h ∈ subconeH γ := by
    rw [mem_subconeH_iff]; refine ⟨fun k hk0 ↦ ?_, ?_⟩
    · by_cases hkr : k.1 < γ.r
      · dsimp only [h]; rw [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul]
        rw [ceilVec_p_coord γ b (Nat.pos_of_ne_zero hk0) hkr, vertexVec_last_apply]
        simp only [hk0, ↓reduceDIte, hkr]
        have hb1 := hbounds.1 k (Nat.pos_of_ne_zero hk0) hkr
        have hcs := hceil_shift (γ.p ⟨k.1 - 1, by omega⟩)
        dsimp only [M] at hcs; omega
      · let j : Fin (γ.s - 1) := ⟨k.1 - γ.r, by have := k.isLt; have := γ.dim_def; omega⟩
        have hkj : qCoord γ j = k := Fin.ext (by simp [qCoord, j]; omega)
        rw [← hkj, hq_eq j]
        have hmul : ((-v (qCoord γ j) : ℤ) : ℚ) ≤ M * (γ.q ⟨j.1, by omega⟩ : ℚ) := by
          have := (div_le_iff₀ (Nat.cast_pos (α := ℚ).mpr (γ.hq_pos _))).mp (le_maxNegRatio γ v j)
          push_cast; exact this
        have := Int.le_floor.mpr hmul; omega
    · have hcf : 0 ≤ coneFunctional γ h := by
        dsimp only [h]
        rw [coneFunctional_sub, coneFunctional_sub, coneFunctional_ceilVec, coneFunctional_nsmul,
          coneFunctional_vertexVec_last]
        have hb2 := hbounds.2
        have hcs := hceil_shift (γ.p ⟨γ.r - 1, Nat.sub_lt γ.hr Nat.one_pos⟩)
        dsimp only [M] at hcs; omega
      rw [coneFunctional_def] at hcf; omega
  refine ⟨hb_pos, hb_le, hb_mem, hh_mem, hq_eq, ?_⟩
  ext k; simp only [Pi.add_apply, Pi.sub_apply]; ring

/-- Every primitive element `v ∈ conePoints γ` has the form `u_b + h + c • e_n` for some
`b ∈ β`, `h ∈ subconeH γ`, and `c : ℕ` (`lem:2`). -/
theorem exists_beta_mem_ceilVec_add_gen (γ : GammaVec) {v : Fin γ.dim → ℤ}
    (hv : v ∈ conePoints γ) (hprim : isPrimitive v) :
    ∃ b ∈ betaMultiset γ.q, ∃ h ∈ subconeH γ, ∃ c : ℕ,
      v = ceilVec γ b + h + c • vertexVec γ (Fin.last γ.dim) := by
  have hd := primitive_decomp_via_maxNegRatio γ hv hprim
  exact ⟨_, hd.2.2.1, _, hd.2.2.2.1, _, hd.2.2.2.2.2⟩

end Papers.arxiv_2404_02834
