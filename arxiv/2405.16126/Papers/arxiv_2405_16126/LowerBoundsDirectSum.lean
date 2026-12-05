module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qihao Zhou, Haishan Ye, Luo Luo,
   "Near-Optimal Distributed Minimax Optimization under the Second-Order Similarity",
   arXiv:2405.16126, https://arxiv.org/abs/2405.16126. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16126.Basic
public import Papers.arxiv_2405_16126.DFOBatchTrace
public import Papers.arxiv_2405_16126.OptimalityCriteria

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Orthogonal Direct-Sum Splitting for Distributed Minimax Lower Bounds

Orthogonal projections and isometric embeddings between `Vec (d₁ + d₂)` and `Vec d₁`, `Vec d₂`,
their lifted counterparts on `SaddleSpace`, direct-sum preservation of smoothness,
convexity-concavity, strong convexity-concavity, mean-squared second-order similarity, and
duality-gap additivity, together with DFO memory/trace/execution projections and a tightened
finite-space Markov lower bound.

## Main declarations

- `splitFst`, `splitSnd`, `embedFst`, `embedSnd`: orthogonal projections and isometric embeddings
  on `Vec (d₁ + d₂)`.
- `saddleSplitFst`, `saddleSplitSnd`, `saddleEmbedFst`, `saddleEmbedSnd`: lifted projections and
  embeddings on `SaddleSpace`.
- `directSumObj`, `directSumSet`: decoupled objectives and constraint sets with smoothness,
  convex-concave, mean-squared similarity, and duality-gap additivity lemmas.
- `DFOMemory.mapSplitFst`, `LocalGradClosure.mapSplitFst`, `BatchDFORoundStep.mapSplitFst`,
  `BatchDFOExecution.mapSplitFst`, `BatchDFOTrace.mapSplitFst` (and `Snd` counterparts):
  projections of DFO memories, executions, and traces onto direct-sum blocks.
- `batchDFOExp_markov_lower_succ`: tightened Markov lower bound valid for every `M₀ : ℕ`.

## Formalization notes

None.
-/

public section

open Filter Set Topology Finset
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2405_16126

/-! ### Orthogonal Projections and Embeddings on `Vec (d₁ + d₂)` -/

section VecDirectSum

/-- Orthogonal projection of `Vec (d₁ + d₂)` onto its first `d₁` coordinates. -/
noncomputable def splitFst (d₁ d₂ : ℕ) : Vec (d₁ + d₂) →L[ℝ] Vec d₁ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (fun j : Fin d₁ ↦ v.ofLp (Fin.castAdd d₂ j))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Coordinate evaluation of `splitFst`. -/
@[simp] theorem splitFst_apply (d₁ d₂ : ℕ) (v : Vec (d₁ + d₂)) (j : Fin d₁) :
    (splitFst d₁ d₂ v).ofLp j = v.ofLp (Fin.castAdd d₂ j) := by rfl

/-- Orthogonal projection of `Vec (d₁ + d₂)` onto its last `d₂` coordinates. -/
noncomputable def splitSnd (d₁ d₂ : ℕ) : Vec (d₁ + d₂) →L[ℝ] Vec d₂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (fun j : Fin d₂ ↦ v.ofLp (Fin.natAdd d₁ j))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Coordinate evaluation of `splitSnd`. -/
@[simp] theorem splitSnd_apply (d₁ d₂ : ℕ) (v : Vec (d₁ + d₂)) (j : Fin d₂) :
    (splitSnd d₁ d₂ v).ofLp j = v.ofLp (Fin.natAdd d₁ j) := by rfl

/-- Isometric embedding of `Vec d₁` into the first `d₁` coordinates of `Vec (d₁ + d₂)`. -/
noncomputable def embedFst (d₁ d₂ : ℕ) : Vec d₁ →L[ℝ] Vec (d₁ + d₂) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 fun j : Fin (d₁ + d₂) ↦
        if h : j.val < d₁ then u.ofLp ⟨j.val, h⟩ else 0
      map_add' := fun u₁ u₂ ↦ by
        apply WithLp.ofLp_injective 2; ext j; by_cases h : j.val < d₁ <;> simp [h]
      map_smul' := fun c u ↦ by
        apply WithLp.ofLp_injective 2; ext j; by_cases h : j.val < d₁ <;> simp [h] }

/-- Coordinate evaluation of `embedFst`. -/
@[simp] theorem embedFst_apply (d₁ d₂ : ℕ) (u : Vec d₁) (j : Fin (d₁ + d₂)) :
    (embedFst d₁ d₂ u).ofLp j = if h : j.val < d₁ then u.ofLp ⟨j.val, h⟩ else 0 := by rfl

/-- Isometric embedding of `Vec d₂` into the last `d₂` coordinates of `Vec (d₁ + d₂)`. -/
noncomputable def embedSnd (d₁ d₂ : ℕ) : Vec d₂ →L[ℝ] Vec (d₁ + d₂) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ WithLp.toLp 2 fun j : Fin (d₁ + d₂) ↦
        if h : d₁ ≤ j.val then w.ofLp ⟨j.val - d₁, by omega⟩ else 0
      map_add' := fun w₁ w₂ ↦ by
        apply WithLp.ofLp_injective 2; ext j; by_cases h : d₁ ≤ j.val <;> simp [h]
      map_smul' := fun c w ↦ by
        apply WithLp.ofLp_injective 2; ext j; by_cases h : d₁ ≤ j.val <;> simp [h] }

/-- Coordinate evaluation of `embedSnd`. -/
@[simp] theorem embedSnd_apply (d₁ d₂ : ℕ) (w : Vec d₂) (j : Fin (d₁ + d₂)) :
    (embedSnd d₁ d₂ w).ofLp j =
      if h : d₁ ≤ j.val then w.ofLp ⟨j.val - d₁, by omega⟩ else 0 := by rfl

/-- `splitFst` is left inverse to `embedFst`. -/
@[simp] theorem splitFst_embedFst (d₁ d₂ : ℕ) (u : Vec d₁) :
    splitFst d₁ d₂ (embedFst d₁ d₂ u) = u := by
  apply WithLp.ofLp_injective 2; ext j; simp [Fin.castAdd]

/-- `splitFst` annihilates the image of `embedSnd`. -/
@[simp] theorem splitFst_embedSnd (d₁ d₂ : ℕ) (w : Vec d₂) :
    splitFst d₁ d₂ (embedSnd d₁ d₂ w) = 0 := by
  apply WithLp.ofLp_injective 2; ext j
  have hlt : ¬ d₁ ≤ j.val := not_le.mpr j.isLt; simp [hlt]

/-- `splitSnd` annihilates the image of `embedFst`. -/
@[simp] theorem splitSnd_embedFst (d₁ d₂ : ℕ) (u : Vec d₁) :
    splitSnd d₁ d₂ (embedFst d₁ d₂ u) = 0 := by
  apply WithLp.ofLp_injective 2; ext j
  have hlt : ¬ (d₁ + j.val) < d₁ := by omega
  simp [hlt]

/-- `splitSnd` is left inverse to `embedSnd`. -/
@[simp] theorem splitSnd_embedSnd (d₁ d₂ : ℕ) (w : Vec d₂) :
    splitSnd d₁ d₂ (embedSnd d₁ d₂ w) = w := by
  apply WithLp.ofLp_injective 2; ext j
  have hle : d₁ ≤ d₁ + j.val := Nat.le_add_right d₁ j.val; simp [hle]

/-- Orthogonal direct-sum decomposition of a vector into its two coordinate blocks. -/
theorem embedFst_add_embedSnd (d₁ d₂ : ℕ) (v : Vec (d₁ + d₂)) :
    embedFst d₁ d₂ (splitFst d₁ d₂ v) + embedSnd d₁ d₂ (splitSnd d₁ d₂ v) = v := by
  apply WithLp.ofLp_injective 2; ext j
  change (embedFst d₁ d₂ (splitFst d₁ d₂ v)).ofLp j +
      (embedSnd d₁ d₂ (splitSnd d₁ d₂ v)).ofLp j = v.ofLp j
  rw [embedFst_apply, embedSnd_apply]
  by_cases hj : j.val < d₁
  · have hnot : ¬ d₁ ≤ j.val := not_le.mpr hj
    simp only [hj, ↓reduceDIte, hnot, add_zero, splitFst_apply]
    exact congrArg v.ofLp (Fin.ext rfl)
  · have hle : d₁ ≤ j.val := not_lt.mp hj
    simp only [hj, ↓reduceDIte, hle, zero_add, splitSnd_apply]
    exact congrArg v.ofLp (Fin.ext (by dsimp; omega))

/-- Inner product decomposition across the two coordinate blocks of `Vec (d₁ + d₂)`. -/
theorem inner_split_eq (d₁ d₂ : ℕ) (v₁ v₂ : Vec (d₁ + d₂)) :
    inner ℝ v₁ v₂ = inner ℝ (splitFst d₁ d₂ v₁) (splitFst d₁ d₂ v₂) +
      inner ℝ (splitSnd d₁ d₂ v₁) (splitSnd d₁ d₂ v₂) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  rw [Fin.sum_univ_add]; simp only [splitFst_apply, splitSnd_apply]

/-- Adjointness of `embedFst` and `splitFst` in the left argument. -/
theorem inner_embedFst_left (d₁ d₂ : ℕ) (u : Vec d₁) (v : Vec (d₁ + d₂)) :
    inner ℝ (embedFst d₁ d₂ u) v = inner ℝ u (splitFst d₁ d₂ v) := by
  rw [inner_split_eq d₁ d₂, splitFst_embedFst, splitSnd_embedFst, inner_zero_left, add_zero]

/-- Adjointness of `embedSnd` and `splitSnd` in the left argument. -/
theorem inner_embedSnd_left (d₁ d₂ : ℕ) (w : Vec d₂) (v : Vec (d₁ + d₂)) :
    inner ℝ (embedSnd d₁ d₂ w) v = inner ℝ w (splitSnd d₁ d₂ v) := by
  rw [inner_split_eq d₁ d₂, splitFst_embedSnd, splitSnd_embedSnd, inner_zero_left, zero_add]

/-- Orthogonality of the embedded subspaces `embedFst` and `embedSnd`. -/
theorem inner_embedFst_embedSnd (d₁ d₂ : ℕ) (u : Vec d₁) (w : Vec d₂) :
    inner ℝ (embedFst d₁ d₂ u) (embedSnd d₁ d₂ w) = 0 := by
  rw [inner_embedFst_left, splitFst_embedSnd, inner_zero_right]

/-- Pythagorean squared-norm identity on `Vec (d₁ + d₂)`. -/
theorem norm_sq_split_eq (d₁ d₂ : ℕ) (v : Vec (d₁ + d₂)) :
    ‖v‖ ^ 2 = ‖splitFst d₁ d₂ v‖ ^ 2 + ‖splitSnd d₁ d₂ v‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq]; exact inner_split_eq d₁ d₂ v v

/-- `embedFst` is an isometry. -/
theorem norm_embedFst (d₁ d₂ : ℕ) (u : Vec d₁) : ‖embedFst d₁ d₂ u‖ = ‖u‖ := by
  have hsq : ‖embedFst d₁ d₂ u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_sq_split_eq d₁ d₂, splitFst_embedFst, splitSnd_embedFst, norm_zero]; ring
  nlinarith [norm_nonneg (embedFst d₁ d₂ u), norm_nonneg u]

/-- `embedSnd` is an isometry. -/
theorem norm_embedSnd (d₁ d₂ : ℕ) (w : Vec d₂) : ‖embedSnd d₁ d₂ w‖ = ‖w‖ := by
  have hsq : ‖embedSnd d₁ d₂ w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [norm_sq_split_eq d₁ d₂, splitFst_embedSnd, splitSnd_embedSnd, norm_zero]; ring
  nlinarith [norm_nonneg (embedSnd d₁ d₂ w), norm_nonneg w]

/-- Squared norm of a direct sum `embedFst u + embedSnd w`. -/
theorem norm_embedFst_add_embedSnd_sq (d₁ d₂ : ℕ) (u : Vec d₁) (w : Vec d₂) :
    ‖embedFst d₁ d₂ u + embedSnd d₁ d₂ w‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
  rw [norm_sq_split_eq d₁ d₂, map_add, map_add, splitFst_embedFst, splitFst_embedSnd,
    splitSnd_embedFst, splitSnd_embedSnd, add_zero, zero_add]

/-- Contraction bound `‖splitFst d₁ d₂ v‖ ≤ ‖v‖`. -/
theorem norm_splitFst_le (d₁ d₂ : ℕ) (v : Vec (d₁ + d₂)) : ‖splitFst d₁ d₂ v‖ ≤ ‖v‖ := by
  have hsq := norm_sq_split_eq d₁ d₂ v
  nlinarith [norm_nonneg (splitFst d₁ d₂ v), norm_nonneg v, sq_nonneg ‖splitSnd d₁ d₂ v‖]

/-- Contraction bound `‖splitSnd d₁ d₂ v‖ ≤ ‖v‖`. -/
theorem norm_splitSnd_le (d₁ d₂ : ℕ) (v : Vec (d₁ + d₂)) : ‖splitSnd d₁ d₂ v‖ ≤ ‖v‖ := by
  have hsq := norm_sq_split_eq d₁ d₂ v
  nlinarith [norm_nonneg (splitSnd d₁ d₂ v), norm_nonneg v, sq_nonneg ‖splitFst d₁ d₂ v‖]

/-- Operator norm bound `‖splitFst d₁ d₂‖ ≤ 1`. -/
theorem opNorm_splitFst_le (d₁ d₂ : ℕ) : ‖splitFst d₁ d₂‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [one_mul]; exact norm_splitFst_le d₁ d₂ v

/-- Operator norm bound `‖splitSnd d₁ d₂‖ ≤ 1`. -/
theorem opNorm_splitSnd_le (d₁ d₂ : ℕ) : ‖splitSnd d₁ d₂‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [one_mul]; exact norm_splitSnd_le d₁ d₂ v

end VecDirectSum

/-! ### Saddle-Space Direct Sums, Objectives, and Constraint Sets -/

section SaddleDirectSum

/-- Projection of `SaddleSpace (Vec (d₁ + d₂)) (Vec (d₁ + d₂))` onto the first block. -/
noncomputable def saddleSplitFst (d₁ d₂ : ℕ) :
    SaddleSpace (Vec (d₁ + d₂)) (Vec (d₁ + d₂)) →L[ℝ] SaddleSpace (Vec d₁) (Vec d₁) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ mkZ (splitFst d₁ d₂ z.fst) (splitFst d₁ d₂ z.snd)
      map_add' := fun _ _ ↦ by apply saddleSpace_ext <;> exact map_add (splitFst d₁ d₂) _ _
      map_smul' := fun c _ ↦ by apply saddleSpace_ext <;> exact map_smul (splitFst d₁ d₂) c _ }

/-- First component of `saddleSplitFst`. -/
@[simp] theorem saddleSplitFst_fst (d₁ d₂ : ℕ) (z : SaddleSpace (Vec (d₁ + d₂)) (Vec (d₁ + d₂))) :
    (saddleSplitFst d₁ d₂ z).fst = splitFst d₁ d₂ z.fst := by rfl

/-- Second component of `saddleSplitFst`. -/
@[simp] theorem saddleSplitFst_snd (d₁ d₂ : ℕ) (z : SaddleSpace (Vec (d₁ + d₂)) (Vec (d₁ + d₂))) :
    (saddleSplitFst d₁ d₂ z).snd = splitFst d₁ d₂ z.snd := by rfl

/-- Action of `saddleSplitFst` on `mkZ`. -/
@[simp] theorem saddleSplitFst_mkZ (d₁ d₂ : ℕ) (x y : Vec (d₁ + d₂)) :
    saddleSplitFst d₁ d₂ (mkZ x y) = mkZ (splitFst d₁ d₂ x) (splitFst d₁ d₂ y) := by rfl

/-- Projection of `SaddleSpace (Vec (d₁ + d₂)) (Vec (d₁ + d₂))` onto the second block. -/
noncomputable def saddleSplitSnd (d₁ d₂ : ℕ) :
    SaddleSpace (Vec (d₁ + d₂)) (Vec (d₁ + d₂)) →L[ℝ] SaddleSpace (Vec d₂) (Vec d₂) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ mkZ (splitSnd d₁ d₂ z.fst) (splitSnd d₁ d₂ z.snd)
      map_add' := fun _ _ ↦ by apply saddleSpace_ext <;> exact map_add (splitSnd d₁ d₂) _ _
      map_smul' := fun c _ ↦ by apply saddleSpace_ext <;> exact map_smul (splitSnd d₁ d₂) c _ }

/-- First component of `saddleSplitSnd`. -/
@[simp] theorem saddleSplitSnd_fst (d₁ d₂ : ℕ) (z : SaddleSpace (Vec (d₁ + d₂)) (Vec (d₁ + d₂))) :
    (saddleSplitSnd d₁ d₂ z).fst = splitSnd d₁ d₂ z.fst := by rfl

/-- Second component of `saddleSplitSnd`. -/
@[simp] theorem saddleSplitSnd_snd (d₁ d₂ : ℕ) (z : SaddleSpace (Vec (d₁ + d₂)) (Vec (d₁ + d₂))) :
    (saddleSplitSnd d₁ d₂ z).snd = splitSnd d₁ d₂ z.snd := by rfl

/-- Action of `saddleSplitSnd` on `mkZ`. -/
@[simp] theorem saddleSplitSnd_mkZ (d₁ d₂ : ℕ) (x y : Vec (d₁ + d₂)) :
    saddleSplitSnd d₁ d₂ (mkZ x y) = mkZ (splitSnd d₁ d₂ x) (splitSnd d₁ d₂ y) := by rfl

/-- Isometric embedding of `SaddleSpace (Vec d₁) (Vec d₁)` into the first block. -/
noncomputable def saddleEmbedFst (d₁ d₂ : ℕ) :
    SaddleSpace (Vec d₁) (Vec d₁) →L[ℝ] SaddleSpace (Vec (d₁ + d₂)) (Vec (d₁ + d₂)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ mkZ (embedFst d₁ d₂ z.fst) (embedFst d₁ d₂ z.snd)
      map_add' := fun _ _ ↦ by apply saddleSpace_ext <;> exact map_add (embedFst d₁ d₂) _ _
      map_smul' := fun c _ ↦ by apply saddleSpace_ext <;> exact map_smul (embedFst d₁ d₂) c _ }

/-- First component of `saddleEmbedFst`. -/
@[simp] theorem saddleEmbedFst_fst (d₁ d₂ : ℕ) (z : SaddleSpace (Vec d₁) (Vec d₁)) :
    (saddleEmbedFst d₁ d₂ z).fst = embedFst d₁ d₂ z.fst := by rfl

/-- Second component of `saddleEmbedFst`. -/
@[simp] theorem saddleEmbedFst_snd (d₁ d₂ : ℕ) (z : SaddleSpace (Vec d₁) (Vec d₁)) :
    (saddleEmbedFst d₁ d₂ z).snd = embedFst d₁ d₂ z.snd := by rfl

/-- Isometric embedding of `SaddleSpace (Vec d₂) (Vec d₂)` into the second block. -/
noncomputable def saddleEmbedSnd (d₁ d₂ : ℕ) :
    SaddleSpace (Vec d₂) (Vec d₂) →L[ℝ] SaddleSpace (Vec (d₁ + d₂)) (Vec (d₁ + d₂)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ mkZ (embedSnd d₁ d₂ z.fst) (embedSnd d₁ d₂ z.snd)
      map_add' := fun _ _ ↦ by apply saddleSpace_ext <;> exact map_add (embedSnd d₁ d₂) _ _
      map_smul' := fun c _ ↦ by apply saddleSpace_ext <;> exact map_smul (embedSnd d₁ d₂) c _ }

/-- First component of `saddleEmbedSnd`. -/
@[simp] theorem saddleEmbedSnd_fst (d₁ d₂ : ℕ) (z : SaddleSpace (Vec d₂) (Vec d₂)) :
    (saddleEmbedSnd d₁ d₂ z).fst = embedSnd d₁ d₂ z.fst := by rfl

/-- Second component of `saddleEmbedSnd`. -/
@[simp] theorem saddleEmbedSnd_snd (d₁ d₂ : ℕ) (z : SaddleSpace (Vec d₂) (Vec d₂)) :
    (saddleEmbedSnd d₁ d₂ z).snd = embedSnd d₁ d₂ z.snd := by rfl

/-- `saddleSplitFst` is left inverse to `saddleEmbedFst`. -/
@[simp] theorem saddleSplitFst_saddleEmbedFst (d₁ d₂ : ℕ) (z : SaddleSpace (Vec d₁) (Vec d₁)) :
    saddleSplitFst d₁ d₂ (saddleEmbedFst d₁ d₂ z) = z := by apply saddleSpace_ext <;> simp

/-- `saddleSplitFst` annihilates `saddleEmbedSnd`. -/
@[simp] theorem saddleSplitFst_saddleEmbedSnd (d₁ d₂ : ℕ) (z : SaddleSpace (Vec d₂) (Vec d₂)) :
    saddleSplitFst d₁ d₂ (saddleEmbedSnd d₁ d₂ z) = 0 := by apply saddleSpace_ext <;> simp

/-- `saddleSplitSnd` annihilates `saddleEmbedFst`. -/
@[simp] theorem saddleSplitSnd_saddleEmbedFst (d₁ d₂ : ℕ) (z : SaddleSpace (Vec d₁) (Vec d₁)) :
    saddleSplitSnd d₁ d₂ (saddleEmbedFst d₁ d₂ z) = 0 := by apply saddleSpace_ext <;> simp

/-- `saddleSplitSnd` is left inverse to `saddleEmbedSnd`. -/
@[simp] theorem saddleSplitSnd_saddleEmbedSnd (d₁ d₂ : ℕ) (z : SaddleSpace (Vec d₂) (Vec d₂)) :
    saddleSplitSnd d₁ d₂ (saddleEmbedSnd d₁ d₂ z) = z := by apply saddleSpace_ext <;> simp

/-- Pythagorean squared-norm identity on `SaddleSpace (Vec (d₁ + d₂)) (Vec (d₁ + d₂))`. -/
theorem norm_sq_saddleSplit_eq (d₁ d₂ : ℕ) (z : SaddleSpace (Vec (d₁ + d₂)) (Vec (d₁ + d₂))) :
    ‖z‖ ^ 2 = ‖saddleSplitFst d₁ d₂ z‖ ^ 2 + ‖saddleSplitSnd d₁ d₂ z‖ ^ 2 := by
  rw [norm_sq_eq, norm_sq_eq, norm_sq_eq, saddleSplitFst_fst, saddleSplitFst_snd,
    saddleSplitSnd_fst, saddleSplitSnd_snd, norm_sq_split_eq d₁ d₂ z.fst,
    norm_sq_split_eq d₁ d₂ z.snd]
  ring

/-- `saddleEmbedFst` preserves norms. -/
theorem norm_saddleEmbedFst (d₁ d₂ : ℕ) (z : SaddleSpace (Vec d₁) (Vec d₁)) :
    ‖saddleEmbedFst d₁ d₂ z‖ = ‖z‖ := by
  have hsq : ‖saddleEmbedFst d₁ d₂ z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [norm_sq_saddleSplit_eq d₁ d₂, saddleSplitFst_saddleEmbedFst,
      saddleSplitSnd_saddleEmbedFst, norm_zero]; ring
  nlinarith [norm_nonneg (saddleEmbedFst d₁ d₂ z), norm_nonneg z]

/-- `saddleEmbedSnd` preserves norms. -/
theorem norm_saddleEmbedSnd (d₁ d₂ : ℕ) (z : SaddleSpace (Vec d₂) (Vec d₂)) :
    ‖saddleEmbedSnd d₁ d₂ z‖ = ‖z‖ := by
  have hsq : ‖saddleEmbedSnd d₁ d₂ z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [norm_sq_saddleSplit_eq d₁ d₂, saddleSplitFst_saddleEmbedSnd,
      saddleSplitSnd_saddleEmbedSnd, norm_zero]; ring
  nlinarith [norm_nonneg (saddleEmbedSnd d₁ d₂ z), norm_nonneg z]

/-- Direct-sum decomposition of a point in `SaddleSpace (Vec (d₁ + d₂)) (Vec (d₁ + d₂))`. -/
theorem saddleEmbedFst_add_saddleEmbedSnd_eq (d₁ d₂ : ℕ)
    (z : SaddleSpace (Vec (d₁ + d₂)) (Vec (d₁ + d₂))) :
    saddleEmbedFst d₁ d₂ (saddleSplitFst d₁ d₂ z) +
      saddleEmbedSnd d₁ d₂ (saddleSplitSnd d₁ d₂ z) = z :=
  saddleSpace_ext (embedFst_add_embedSnd d₁ d₂ z.fst) (embedFst_add_embedSnd d₁ d₂ z.snd)

private lemma inner_saddleEmbedFst_left (d₁ d₂ : ℕ) (u : SaddleSpace (Vec d₁) (Vec d₁))
    (z : SaddleSpace (Vec (d₁ + d₂)) (Vec (d₁ + d₂))) :
    inner ℝ (saddleEmbedFst d₁ d₂ u) z = inner ℝ u (saddleSplitFst d₁ d₂ z) := by
  rw [inner_eq, inner_eq, saddleEmbedFst_fst, saddleEmbedFst_snd, saddleSplitFst_fst,
    saddleSplitFst_snd, inner_embedFst_left, inner_embedFst_left]

private lemma inner_saddleEmbedSnd_left (d₁ d₂ : ℕ) (w : SaddleSpace (Vec d₂) (Vec d₂))
    (z : SaddleSpace (Vec (d₁ + d₂)) (Vec (d₁ + d₂))) :
    inner ℝ (saddleEmbedSnd d₁ d₂ w) z = inner ℝ w (saddleSplitSnd d₁ d₂ z) := by
  rw [inner_eq, inner_eq, saddleEmbedSnd_fst, saddleEmbedSnd_snd, saddleSplitSnd_fst,
    saddleSplitSnd_snd, inner_embedSnd_left, inner_embedSnd_left]

/-- Decoupled direct-sum objective `f₁(z₁) + f₂(z₂)` on `SaddleSpace (Vec (d₁ + d₂))`. -/
@[expose] noncomputable def directSumObj {d₁ d₂ : ℕ}
    (f₁ : SaddleSpace (Vec d₁) (Vec d₁) → ℝ) (f₂ : SaddleSpace (Vec d₂) (Vec d₂) → ℝ)
    (z : SaddleSpace (Vec (d₁ + d₂)) (Vec (d₁ + d₂))) : ℝ :=
  f₁ (saddleSplitFst d₁ d₂ z) + f₂ (saddleSplitSnd d₁ d₂ z)

/-- Evaluation of `directSumObj`. -/
@[simp] theorem directSumObj_apply {d₁ d₂ : ℕ}
    (f₁ : SaddleSpace (Vec d₁) (Vec d₁) → ℝ) (f₂ : SaddleSpace (Vec d₂) (Vec d₂) → ℝ)
    (z : SaddleSpace (Vec (d₁ + d₂)) (Vec (d₁ + d₂))) :
    directSumObj f₁ f₂ z = f₁ (saddleSplitFst d₁ d₂ z) + f₂ (saddleSplitSnd d₁ d₂ z) := rfl

/-- Direct-sum constraint set `{v | splitFst v ∈ S₁ ∧ splitSnd v ∈ S₂}` in `Vec (d₁ + d₂)`. -/
@[expose] def directSumSet {d₁ d₂ : ℕ} (S₁ : Set (Vec d₁)) (S₂ : Set (Vec d₂)) :
    Set (Vec (d₁ + d₂)) :=
  {v | splitFst d₁ d₂ v ∈ S₁ ∧ splitSnd d₁ d₂ v ∈ S₂}

/-- Membership characterization for `directSumSet`. -/
@[simp] theorem mem_directSumSet_iff {d₁ d₂ : ℕ} {S₁ : Set (Vec d₁)} {S₂ : Set (Vec d₂)}
    {v : Vec (d₁ + d₂)} :
    v ∈ directSumSet S₁ S₂ ↔ splitFst d₁ d₂ v ∈ S₁ ∧ splitSnd d₁ d₂ v ∈ S₂ := Iff.rfl

/-- `directSumSet S₁ S₂` is nonempty whenever both factors are nonempty. -/
theorem directSumSet_nonempty {d₁ d₂ : ℕ} {S₁ : Set (Vec d₁)} {S₂ : Set (Vec d₂)}
    (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty) : (directSumSet S₁ S₂).Nonempty := by
  obtain ⟨x₁, hx₁⟩ := h₁; obtain ⟨x₂, hx₂⟩ := h₂
  refine ⟨embedFst d₁ d₂ x₁ + embedSnd d₁ d₂ x₂, ?_, ?_⟩ <;> simp [hx₁, hx₂]

/-- `directSumSet S₁ S₂` is closed whenever both factors are closed. -/
theorem directSumSet_isClosed {d₁ d₂ : ℕ} {S₁ : Set (Vec d₁)} {S₂ : Set (Vec d₂)}
    (h₁ : IsClosed S₁) (h₂ : IsClosed S₂) : IsClosed (directSumSet S₁ S₂) :=
  (h₁.preimage (splitFst d₁ d₂).continuous).inter (h₂.preimage (splitSnd d₁ d₂).continuous)

/-- `directSumSet S₁ S₂` is convex whenever both factors are convex. -/
theorem directSumSet_convex {d₁ d₂ : ℕ} {S₁ : Set (Vec d₁)} {S₂ : Set (Vec d₂)}
    (h₁ : Convex ℝ S₁) (h₂ : Convex ℝ S₂) : Convex ℝ (directSumSet S₁ S₂) := by
  intro u hu v hv a b ha hb hab
  exact ⟨by simpa [map_add, map_smul] using h₁ hu.1 hv.1 ha hb hab,
    by simpa [map_add, map_smul] using h₂ hu.2 hv.2 ha hb hab⟩

/-- Product diameter bound for direct-sum constraints: `D₁² + D₂² ≤ D²` yields diameter `≤ D`. -/
theorem directSumSet_hasDiameterBound {d₁ d₂ : ℕ}
    {X₁ Y₁ : Set (Vec d₁)} {X₂ Y₂ : Set (Vec d₂)} {D₁ D₂ D : ℝ}
    (hD₁ : HasDiameterBound (prodConstraint X₁ Y₁) D₁)
    (hD₂ : HasDiameterBound (prodConstraint X₂ Y₂) D₂)
    (hD : 0 ≤ D) (hsq : D₁ ^ 2 + D₂ ^ 2 ≤ D ^ 2) :
    HasDiameterBound (prodConstraint (directSumSet X₁ X₂) (directSumSet Y₁ Y₂)) D := by
  intro z hz z' hz'
  have h1 : ‖saddleSplitFst d₁ d₂ (z - z')‖ ≤ D₁ := by
    rw [map_sub]
    exact hD₁ (saddleSplitFst d₁ d₂ z) ⟨hz.1.1, hz.2.1⟩
      (saddleSplitFst d₁ d₂ z') ⟨hz'.1.1, hz'.2.1⟩
  have h2 : ‖saddleSplitSnd d₁ d₂ (z - z')‖ ≤ D₂ := by
    rw [map_sub]
    exact hD₂ (saddleSplitSnd d₁ d₂ z) ⟨hz.1.2, hz.2.2⟩
      (saddleSplitSnd d₁ d₂ z') ⟨hz'.1.2, hz'.2.2⟩
  have htot : ‖z - z'‖ ^ 2 ≤ D ^ 2 := by
    rw [norm_sq_saddleSplit_eq d₁ d₂]
    nlinarith [norm_nonneg (saddleSplitFst d₁ d₂ (z - z')),
      norm_nonneg (saddleSplitSnd d₁ d₂ (z - z'))]
  nlinarith [norm_nonneg (z - z')]

/-- Gradient of a direct-sum objective decouples into the orthogonal sum of block gradients. -/
theorem gradient_directSumObj {d₁ d₂ : ℕ}
    {f₁ : SaddleSpace (Vec d₁) (Vec d₁) → ℝ} {f₂ : SaddleSpace (Vec d₂) (Vec d₂) → ℝ}
    (hf₁ : Differentiable ℝ f₁) (hf₂ : Differentiable ℝ f₂)
    (z : SaddleSpace (Vec (d₁ + d₂)) (Vec (d₁ + d₂))) :
    gradient (directSumObj f₁ f₂) z =
      saddleEmbedFst d₁ d₂ (gradient f₁ (saddleSplitFst d₁ d₂ z)) +
      saddleEmbedSnd d₁ d₂ (gradient f₂ (saddleSplitSnd d₁ d₂ z)) := by
  set g₁ := gradient f₁ (saddleSplitFst d₁ d₂ z)
  set g₂ := gradient f₂ (saddleSplitSnd d₁ d₂ z)
  have hsum : HasFDerivAt (directSumObj f₁ f₂)
      ((InnerProductSpace.toDual ℝ _ g₁).comp (saddleSplitFst d₁ d₂) +
       (InnerProductSpace.toDual ℝ _ g₂).comp (saddleSplitSnd d₁ d₂)) z :=
    ((hf₁ _).hasGradientAt.hasFDerivAt.comp z (saddleSplitFst d₁ d₂).hasFDerivAt).add
      ((hf₂ _).hasGradientAt.hasFDerivAt.comp z (saddleSplitSnd d₁ d₂).hasFDerivAt)
  have hdual :
      InnerProductSpace.toDual ℝ (SaddleSpace (Vec (d₁ + d₂)) (Vec (d₁ + d₂)))
        (saddleEmbedFst d₁ d₂ g₁ + saddleEmbedSnd d₁ d₂ g₂) =
      (InnerProductSpace.toDual ℝ _ g₁).comp (saddleSplitFst d₁ d₂) +
      (InnerProductSpace.toDual ℝ _ g₂).comp (saddleSplitSnd d₁ d₂) := by
    ext h
    simp only [InnerProductSpace.toDual_apply_apply, add_apply, ContinuousLinearMap.comp_apply,
      inner_add_left, inner_saddleEmbedFst_left, inner_saddleEmbedSnd_left]
  rw [← hdual] at hsum
  exact (hasGradientAt_iff_hasFDerivAt.mpr hsum).gradient

/-- Canonical saddle operator of a direct-sum objective decouples across blocks. -/
theorem canonicalSaddleOp_directSumObj {d₁ d₂ : ℕ}
    {f₁ : SaddleSpace (Vec d₁) (Vec d₁) → ℝ} {f₂ : SaddleSpace (Vec d₂) (Vec d₂) → ℝ}
    (hf₁ : Differentiable ℝ f₁) (hf₂ : Differentiable ℝ f₂)
    (z : SaddleSpace (Vec (d₁ + d₂)) (Vec (d₁ + d₂))) :
    canonicalSaddleOp (directSumObj f₁ f₂) z =
      saddleEmbedFst d₁ d₂ (canonicalSaddleOp f₁ (saddleSplitFst d₁ d₂ z)) +
      saddleEmbedSnd d₁ d₂ (canonicalSaddleOp f₂ (saddleSplitSnd d₁ d₂ z)) := by
  rw [canonicalSaddleOp_def, gradient_directSumObj hf₁ hf₂, map_add]
  congr 1
  · apply saddleSpace_ext
    · simp only [canonicalSaddleOp_def, signFlip_apply_fst, saddleEmbedFst_fst]
    · simp only [canonicalSaddleOp_def, signFlip_apply_snd, saddleEmbedFst_snd, map_neg]
  · apply saddleSpace_ext
    · simp only [canonicalSaddleOp_def, signFlip_apply_fst, saddleEmbedSnd_fst]
    · simp only [canonicalSaddleOp_def, signFlip_apply_snd, saddleEmbedSnd_snd, map_neg]

/-- Averaging commutes with `directSumObj`. -/
theorem avgObjective_directSumObj {n d₁ d₂ : ℕ}
    (f₁ : Fin n → SaddleSpace (Vec d₁) (Vec d₁) → ℝ)
    (f₂ : Fin n → SaddleSpace (Vec d₂) (Vec d₂) → ℝ)
    (z : SaddleSpace (Vec (d₁ + d₂)) (Vec (d₁ + d₂))) :
    avgObjective (fun i ↦ directSumObj (f₁ i) (f₂ i)) z =
      directSumObj (avgObjective f₁) (avgObjective f₂) z := by
  simp only [avgObjective_def, directSumObj_apply, Finset.sum_add_distrib, mul_add]

/-- Direct sum of $L$-smooth objectives is $L$-smooth. -/
theorem isSmoothOp_directSumObj {d₁ d₂ : ℕ}
    {f₁ : SaddleSpace (Vec d₁) (Vec d₁) → ℝ} {f₂ : SaddleSpace (Vec d₂) (Vec d₂) → ℝ} {L : ℝ}
    (hf₁ : Differentiable ℝ f₁) (hf₂ : Differentiable ℝ f₂)
    (h₁ : IsSmoothOp (canonicalSaddleOp f₁) L) (h₂ : IsSmoothOp (canonicalSaddleOp f₂) L) :
    IsSmoothOp (canonicalSaddleOp (directSumObj f₁ f₂)) L := by
  intro z z'
  by_cases heq : z = z'
  · subst heq; simp only [sub_self, norm_zero, mul_zero, le_refl]
  · have hL : 0 ≤ L := by
      have hne : saddleSplitFst d₁ d₂ z ≠ saddleSplitFst d₁ d₂ z' ∨
          saddleSplitSnd d₁ d₂ z ≠ saddleSplitSnd d₁ d₂ z' := by
        by_contra h; push Not at h; apply heq
        rw [← saddleEmbedFst_add_saddleEmbedSnd_eq d₁ d₂ z,
          ← saddleEmbedFst_add_saddleEmbedSnd_eq d₁ d₂ z', h.1, h.2]
      rcases hne with hne1 | hne2
      · have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hne1)
        have hle := h₁ (saddleSplitFst d₁ d₂ z) (saddleSplitFst d₁ d₂ z')
        nlinarith [norm_nonneg (canonicalSaddleOp f₁ (saddleSplitFst d₁ d₂ z) -
          canonicalSaddleOp f₁ (saddleSplitFst d₁ d₂ z'))]
      · have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hne2)
        have hle := h₂ (saddleSplitSnd d₁ d₂ z) (saddleSplitSnd d₁ d₂ z')
        nlinarith [norm_nonneg (canonicalSaddleOp f₂ (saddleSplitSnd d₁ d₂ z) -
          canonicalSaddleOp f₂ (saddleSplitSnd d₁ d₂ z'))]
    have hsplit1 : saddleSplitFst d₁ d₂
        (canonicalSaddleOp (directSumObj f₁ f₂) z - canonicalSaddleOp (directSumObj f₁ f₂) z') =
        canonicalSaddleOp f₁ (saddleSplitFst d₁ d₂ z) -
          canonicalSaddleOp f₁ (saddleSplitFst d₁ d₂ z') := by
      simp only [map_sub, canonicalSaddleOp_directSumObj hf₁ hf₂, map_add,
        saddleSplitFst_saddleEmbedFst, saddleSplitFst_saddleEmbedSnd, add_zero]
    have hsplit2 : saddleSplitSnd d₁ d₂
        (canonicalSaddleOp (directSumObj f₁ f₂) z - canonicalSaddleOp (directSumObj f₁ f₂) z') =
        canonicalSaddleOp f₂ (saddleSplitSnd d₁ d₂ z) -
          canonicalSaddleOp f₂ (saddleSplitSnd d₁ d₂ z') := by
      simp only [map_sub, canonicalSaddleOp_directSumObj hf₁ hf₂, map_add,
        saddleSplitSnd_saddleEmbedFst, saddleSplitSnd_saddleEmbedSnd, zero_add]
    have hsq1 : ‖canonicalSaddleOp f₁ (saddleSplitFst d₁ d₂ z) -
        canonicalSaddleOp f₁ (saddleSplitFst d₁ d₂ z')‖ ^ 2 ≤
        L ^ 2 * ‖saddleSplitFst d₁ d₂ z - saddleSplitFst d₁ d₂ z'‖ ^ 2 := by
      calc ‖canonicalSaddleOp f₁ (saddleSplitFst d₁ d₂ z) -
            canonicalSaddleOp f₁ (saddleSplitFst d₁ d₂ z')‖ ^ 2
          ≤ (L * ‖saddleSplitFst d₁ d₂ z - saddleSplitFst d₁ d₂ z'‖) ^ 2 := by
            gcongr; exact h₁ _ _
        _ = L ^ 2 * ‖saddleSplitFst d₁ d₂ z - saddleSplitFst d₁ d₂ z'‖ ^ 2 := mul_pow _ _ _
    have hsq2 : ‖canonicalSaddleOp f₂ (saddleSplitSnd d₁ d₂ z) -
        canonicalSaddleOp f₂ (saddleSplitSnd d₁ d₂ z')‖ ^ 2 ≤
        L ^ 2 * ‖saddleSplitSnd d₁ d₂ z - saddleSplitSnd d₁ d₂ z'‖ ^ 2 := by
      calc ‖canonicalSaddleOp f₂ (saddleSplitSnd d₁ d₂ z) -
            canonicalSaddleOp f₂ (saddleSplitSnd d₁ d₂ z')‖ ^ 2
          ≤ (L * ‖saddleSplitSnd d₁ d₂ z - saddleSplitSnd d₁ d₂ z'‖) ^ 2 := by
            gcongr; exact h₂ _ _
        _ = L ^ 2 * ‖saddleSplitSnd d₁ d₂ z - saddleSplitSnd d₁ d₂ z'‖ ^ 2 := mul_pow _ _ _
    have hsq : ‖canonicalSaddleOp (directSumObj f₁ f₂) z -
        canonicalSaddleOp (directSumObj f₁ f₂) z'‖ ^ 2 ≤ (L * ‖z - z'‖) ^ 2 := by
      rw [norm_sq_saddleSplit_eq d₁ d₂, hsplit1, hsplit2, mul_pow, norm_sq_saddleSplit_eq d₁ d₂,
        map_sub, map_sub]
      linarith
    nlinarith [norm_nonneg (canonicalSaddleOp (directSumObj f₁ f₂) z -
      canonicalSaddleOp (directSumObj f₁ f₂) z'), mul_nonneg hL (norm_nonneg (z - z'))]

/-- Direct sum of $\mu$-strongly-convex-$\mu$-strongly-concave objectives is $\mu$-SCSC. -/
theorem isStronglyConvexConcave_directSumObj {d₁ d₂ : ℕ}
    {f₁ : SaddleSpace (Vec d₁) (Vec d₁) → ℝ} {f₂ : SaddleSpace (Vec d₂) (Vec d₂) → ℝ} {μ : ℝ}
    (hf₁ : Differentiable ℝ f₁) (hf₂ : Differentiable ℝ f₂)
    (h₁ : IsStronglyConvexConcave f₁ (canonicalSaddleOp f₁) μ)
    (h₂ : IsStronglyConvexConcave f₂ (canonicalSaddleOp f₂) μ) :
    IsStronglyConvexConcave (directSumObj f₁ f₂) (canonicalSaddleOp (directSumObj f₁ f₂)) μ := by
  refine ⟨fun x x' y ↦ ?_, fun x y y' ↦ ?_⟩
  · have hcx₁ := h₁.1 (splitFst d₁ d₂ x) (splitFst d₁ d₂ x') (splitFst d₁ d₂ y)
    have hcx₂ := h₂.1 (splitSnd d₁ d₂ x) (splitSnd d₁ d₂ x') (splitSnd d₁ d₂ y)
    have hinner : inner ℝ (canonicalSaddleOp (directSumObj f₁ f₂) (mkZ x' y)).fst (x - x') =
        inner ℝ (canonicalSaddleOp f₁ (mkZ (splitFst d₁ d₂ x') (splitFst d₁ d₂ y))).fst
          (splitFst d₁ d₂ x - splitFst d₁ d₂ x') +
        inner ℝ (canonicalSaddleOp f₂ (mkZ (splitSnd d₁ d₂ x') (splitSnd d₁ d₂ y))).fst
          (splitSnd d₁ d₂ x - splitSnd d₁ d₂ x') := by
      rw [canonicalSaddleOp_directSumObj hf₁ hf₂]
      change inner ℝ (embedFst d₁ d₂ _ + embedSnd d₁ d₂ _) (x - x') = _
      rw [inner_add_left, inner_embedFst_left, inner_embedSnd_left, map_sub, map_sub]
      simp only [saddleSplitFst_mkZ, saddleSplitSnd_mkZ]
    have hnorm : ‖x - x'‖ ^ 2 = ‖splitFst d₁ d₂ x - splitFst d₁ d₂ x'‖ ^ 2 +
        ‖splitSnd d₁ d₂ x - splitSnd d₁ d₂ x'‖ ^ 2 := by
      rw [norm_sq_split_eq d₁ d₂, map_sub, map_sub]
    simp only [directSumObj_apply, saddleSplitFst_mkZ, saddleSplitSnd_mkZ]
    rw [hinner, hnorm]; linarith
  · have hcc₁ := h₁.2 (splitFst d₁ d₂ x) (splitFst d₁ d₂ y) (splitFst d₁ d₂ y')
    have hcc₂ := h₂.2 (splitSnd d₁ d₂ x) (splitSnd d₁ d₂ y) (splitSnd d₁ d₂ y')
    have hinner : inner ℝ (canonicalSaddleOp (directSumObj f₁ f₂) (mkZ x y')).snd (y - y') =
        inner ℝ (canonicalSaddleOp f₁ (mkZ (splitFst d₁ d₂ x) (splitFst d₁ d₂ y'))).snd
          (splitFst d₁ d₂ y - splitFst d₁ d₂ y') +
        inner ℝ (canonicalSaddleOp f₂ (mkZ (splitSnd d₁ d₂ x) (splitSnd d₁ d₂ y'))).snd
          (splitSnd d₁ d₂ y - splitSnd d₁ d₂ y') := by
      rw [canonicalSaddleOp_directSumObj hf₁ hf₂]
      change inner ℝ (embedFst d₁ d₂ _ + embedSnd d₁ d₂ _) (y - y') = _
      rw [inner_add_left, inner_embedFst_left, inner_embedSnd_left, map_sub, map_sub]
      simp only [saddleSplitFst_mkZ, saddleSplitSnd_mkZ]
    have hnorm : ‖y - y'‖ ^ 2 = ‖splitFst d₁ d₂ y - splitFst d₁ d₂ y'‖ ^ 2 +
        ‖splitSnd d₁ d₂ y - splitSnd d₁ d₂ y'‖ ^ 2 := by
      rw [norm_sq_split_eq d₁ d₂, map_sub, map_sub]
    simp only [directSumObj_apply, saddleSplitFst_mkZ, saddleSplitSnd_mkZ]
    rw [hinner, hnorm]; linarith

/-- Direct sum of convex-concave objectives is convex-concave. -/
theorem isConvexConcave_directSumObj {d₁ d₂ : ℕ}
    {f₁ : SaddleSpace (Vec d₁) (Vec d₁) → ℝ} {f₂ : SaddleSpace (Vec d₂) (Vec d₂) → ℝ}
    (hf₁ : Differentiable ℝ f₁) (hf₂ : Differentiable ℝ f₂)
    (h₁ : IsConvexConcave f₁ (canonicalSaddleOp f₁))
    (h₂ : IsConvexConcave f₂ (canonicalSaddleOp f₂)) :
    IsConvexConcave (directSumObj f₁ f₂) (canonicalSaddleOp (directSumObj f₁ f₂)) :=
  (isConvexConcave_iff_strongly_zero _ _).mpr <|
    isStronglyConvexConcave_directSumObj hf₁ hf₂
      ((isConvexConcave_iff_strongly_zero _ _).mp h₁)
      ((isConvexConcave_iff_strongly_zero _ _).mp h₂)

/-- Direct sum preserves mean-squared second-order similarity with constant `max δ₁ δ₂`. -/
theorem isMeanSquaredSimilar_directSumObj {n d₁ d₂ : ℕ}
    {f₁ : Fin n → SaddleSpace (Vec d₁) (Vec d₁) → ℝ}
    {f₂ : Fin n → SaddleSpace (Vec d₂) (Vec d₂) → ℝ} {δ₁ δ₂ : ℝ}
    (hf₁ : ∀ i, Differentiable ℝ (f₁ i)) (hf₂ : ∀ i, Differentiable ℝ (f₂ i))
    (h₁ : IsMeanSquaredSimilar (fun i ↦ canonicalSaddleOp (f₁ i)) δ₁)
    (h₂ : IsMeanSquaredSimilar (fun i ↦ canonicalSaddleOp (f₂ i)) δ₂)
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) :
    IsMeanSquaredSimilar (fun i ↦ canonicalSaddleOp (directSumObj (f₁ i) (f₂ i))) (max δ₁ δ₂) := by
  intro z z'
  let F := fun i ↦ canonicalSaddleOp (directSumObj (f₁ i) (f₂ i))
  let F₁ := fun i ↦ canonicalSaddleOp (f₁ i)
  let F₂ := fun i ↦ canonicalSaddleOp (f₂ i)
  have hF1 : ∀ i w, saddleSplitFst d₁ d₂ (F i w) = F₁ i (saddleSplitFst d₁ d₂ w) := fun i w ↦ by
    simp only [F, F₁, canonicalSaddleOp_directSumObj (hf₁ i) (hf₂ i), map_add,
      saddleSplitFst_saddleEmbedFst, saddleSplitFst_saddleEmbedSnd, add_zero]
  have hF2 : ∀ i w, saddleSplitSnd d₁ d₂ (F i w) = F₂ i (saddleSplitSnd d₁ d₂ w) := fun i w ↦ by
    simp only [F, F₂, canonicalSaddleOp_directSumObj (hf₁ i) (hf₂ i), map_add,
      saddleSplitSnd_saddleEmbedFst, saddleSplitSnd_saddleEmbedSnd, zero_add]
  have havg1 : ∀ w, saddleSplitFst d₁ d₂ (avgOp F w) = avgOp F₁ (saddleSplitFst d₁ d₂ w) :=
    fun w ↦ by simp only [avgOp_def, map_smul, map_sum, hF1]
  have havg2 : ∀ w, saddleSplitSnd d₁ d₂ (avgOp F w) = avgOp F₂ (saddleSplitSnd d₁ d₂ w) :=
    fun w ↦ by simp only [avgOp_def, map_smul, map_sum, hF2]
  have hterm : ∀ i : Fin n,
      ‖(F i z - avgOp F z) - (F i z' - avgOp F z')‖ ^ 2 =
      ‖(F₁ i (saddleSplitFst d₁ d₂ z) - avgOp F₁ (saddleSplitFst d₁ d₂ z)) -
        (F₁ i (saddleSplitFst d₁ d₂ z') - avgOp F₁ (saddleSplitFst d₁ d₂ z'))‖ ^ 2 +
      ‖(F₂ i (saddleSplitSnd d₁ d₂ z) - avgOp F₂ (saddleSplitSnd d₁ d₂ z)) -
        (F₂ i (saddleSplitSnd d₁ d₂ z') - avgOp F₂ (saddleSplitSnd d₁ d₂ z'))‖ ^ 2 := fun i ↦ by
    rw [norm_sq_saddleSplit_eq d₁ d₂]; simp only [map_sub, hF1, hF2, havg1, havg2]
  have hle1 : δ₁ ^ 2 ≤ (max δ₁ δ₂) ^ 2 := by nlinarith [le_max_left δ₁ δ₂]
  have hle2 : δ₂ ^ 2 ≤ (max δ₁ δ₂) ^ 2 := by nlinarith [le_max_right δ₁ δ₂]
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, ‖(F i z - avgOp F z) - (F i z' - avgOp F z')‖ ^ 2
      = (n : ℝ)⁻¹ * ∑ i : Fin n,
          ‖(F₁ i (saddleSplitFst d₁ d₂ z) - avgOp F₁ (saddleSplitFst d₁ d₂ z)) -
            (F₁ i (saddleSplitFst d₁ d₂ z') - avgOp F₁ (saddleSplitFst d₁ d₂ z'))‖ ^ 2 +
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          ‖(F₂ i (saddleSplitSnd d₁ d₂ z) - avgOp F₂ (saddleSplitSnd d₁ d₂ z)) -
            (F₂ i (saddleSplitSnd d₁ d₂ z') - avgOp F₂ (saddleSplitSnd d₁ d₂ z'))‖ ^ 2 := by
        simp_rw [hterm]; rw [Finset.sum_add_distrib, mul_add]
    _ ≤ δ₁ ^ 2 * ‖saddleSplitFst d₁ d₂ z - saddleSplitFst d₁ d₂ z'‖ ^ 2 +
        δ₂ ^ 2 * ‖saddleSplitSnd d₁ d₂ z - saddleSplitSnd d₁ d₂ z'‖ ^ 2 :=
        add_le_add (h₁ _ _) (h₂ _ _)
    _ ≤ (max δ₁ δ₂) ^ 2 * ‖saddleSplitFst d₁ d₂ (z - z')‖ ^ 2 +
        (max δ₁ δ₂) ^ 2 * ‖saddleSplitSnd d₁ d₂ (z - z')‖ ^ 2 := by
        rw [map_sub, map_sub]
        exact add_le_add (mul_le_mul_of_nonneg_right hle1 (sq_nonneg _))
          (mul_le_mul_of_nonneg_right hle2 (sq_nonneg _))
    _ = (max δ₁ δ₂) ^ 2 * ‖z - z'‖ ^ 2 := by
        rw [← mul_add, ← norm_sq_saddleSplit_eq d₁ d₂]

private lemma bddAbove_slice_of_convexConcave
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {Xset : Set X} {Yset : Set Y} {g : SaddleSpace X Y → ℝ}
    {F : SaddleSpace X Y → SaddleSpace X Y} {D : ℝ}
    (hcc : IsConvexConcave g F) (hX : Xset.Nonempty) (hY : Yset.Nonempty)
    (hD : HasDiameterBound (prodConstraint Xset Yset) D) (x : X) :
    BddAbove ((fun y' ↦ g (mkZ x y')) '' Yset) := by
  obtain ⟨x₀, hx₀⟩ := hX; obtain ⟨y₀, hy₀⟩ := hY
  refine ⟨g (mkZ x y₀) + ‖(F (mkZ x y₀)).snd‖ * D, ?_⟩
  rintro _ ⟨y', hy', rfl⟩
  have h1 := hcc.2 x y' y₀
  have hcs : -inner ℝ (F (mkZ x y₀)).snd (y' - y₀) ≤ ‖(F (mkZ x y₀)).snd‖ * ‖y' - y₀‖ := by
    rw [← inner_neg_left]; simpa [norm_neg] using real_inner_le_norm (-(F (mkZ x y₀)).snd) (y' - y₀)
  have hdist : ‖y' - y₀‖ ≤ D := by
    have h := hD (mkZ x₀ y') ⟨hx₀, hy'⟩ (mkZ x₀ y₀) ⟨hx₀, hy₀⟩
    have hsq : ‖mkZ x₀ y' - mkZ x₀ y₀‖ ^ 2 = ‖y' - y₀‖ ^ 2 := by
      rw [mkZ_sub, sub_self, norm_mkZ_sq, norm_zero]; ring
    nlinarith [norm_nonneg (mkZ x₀ y' - mkZ x₀ y₀), norm_nonneg (y' - y₀)]
  nlinarith [mul_le_mul_of_nonneg_left hdist (norm_nonneg (F (mkZ x y₀)).snd)]

private lemma bddBelow_slice_of_convexConcave
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {Xset : Set X} {Yset : Set Y} {g : SaddleSpace X Y → ℝ}
    {F : SaddleSpace X Y → SaddleSpace X Y} {D : ℝ}
    (hcc : IsConvexConcave g F) (hX : Xset.Nonempty) (hY : Yset.Nonempty)
    (hD : HasDiameterBound (prodConstraint Xset Yset) D) (y : Y) :
    BddBelow ((fun x' ↦ g (mkZ x' y)) '' Xset) := by
  obtain ⟨x₀, hx₀⟩ := hX; obtain ⟨y₀, hy₀⟩ := hY
  refine ⟨g (mkZ x₀ y) - ‖(F (mkZ x₀ y)).fst‖ * D, ?_⟩
  rintro _ ⟨x', hx', rfl⟩
  have h1 := hcc.1 x' x₀ y
  have hcs : -inner ℝ (F (mkZ x₀ y)).fst (x' - x₀) ≤ ‖(F (mkZ x₀ y)).fst‖ * ‖x' - x₀‖ := by
    rw [← inner_neg_left]; simpa [norm_neg] using real_inner_le_norm (-(F (mkZ x₀ y)).fst) (x' - x₀)
  have hdist : ‖x' - x₀‖ ≤ D := by
    have h := hD (mkZ x' y₀) ⟨hx', hy₀⟩ (mkZ x₀ y₀) ⟨hx₀, hy₀⟩
    have hsq : ‖mkZ x' y₀ - mkZ x₀ y₀‖ ^ 2 = ‖x' - x₀‖ ^ 2 := by
      rw [mkZ_sub, sub_self, norm_mkZ_sq, norm_zero]; ring
    nlinarith [norm_nonneg (mkZ x' y₀ - mkZ x₀ y₀), norm_nonneg (x' - x₀)]
  nlinarith [mul_le_mul_of_nonneg_left hdist (norm_nonneg (F (mkZ x₀ y)).fst)]

/-- Nonnegativity of the duality gap of a convex-concave function at any feasible point of a
bounded product constraint set. -/
theorem dualityGap_nonneg_of_convexConcave_bounded
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {Xset : Set X} {Yset : Set Y} {g : SaddleSpace X Y → ℝ}
    {F : SaddleSpace X Y → SaddleSpace X Y} {D : ℝ}
    (hcc : IsConvexConcave g F) (hD : HasDiameterBound (prodConstraint Xset Yset) D)
    {z : SaddleSpace X Y} (hz : z ∈ prodConstraint Xset Yset) :
    0 ≤ dualityGap Xset Yset g z :=
  dualityGap_nonneg hz
    (bddAbove_slice_of_convexConcave hcc ⟨z.fst, hz.1⟩ ⟨z.snd, hz.2⟩ hD z.fst)
    (bddBelow_slice_of_convexConcave hcc ⟨z.fst, hz.1⟩ ⟨z.snd, hz.2⟩ hD z.snd)

private lemma sSup_directSumSet {d₁ d₂ : ℕ} {S₁ : Set (Vec d₁)} {S₂ : Set (Vec d₂)}
    {h₁ : Vec d₁ → ℝ} {h₂ : Vec d₂ → ℝ} (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty)
    (hb₁ : BddAbove (h₁ '' S₁)) (hb₂ : BddAbove (h₂ '' S₂)) :
    sSup ((fun v ↦ h₁ (splitFst d₁ d₂ v) + h₂ (splitSnd d₁ d₂ v)) '' directSumSet S₁ S₂) =
      sSup (h₁ '' S₁) + sSup (h₂ '' S₂) := by
  have hbdd : BddAbove
      ((fun v ↦ h₁ (splitFst d₁ d₂ v) + h₂ (splitSnd d₁ d₂ v)) '' directSumSet S₁ S₂) :=
    ⟨sSup (h₁ '' S₁) + sSup (h₂ '' S₂), by
      rintro _ ⟨v, hv, rfl⟩
      exact add_le_add (le_csSup hb₁ ⟨splitFst d₁ d₂ v, hv.1, rfl⟩)
        (le_csSup hb₂ ⟨splitSnd d₁ d₂ v, hv.2, rfl⟩)⟩
  apply le_antisymm
  · refine csSup_le ((directSumSet_nonempty hS₁ hS₂).image _) ?_
    rintro _ ⟨v, hv, rfl⟩
    exact add_le_add (le_csSup hb₁ ⟨splitFst d₁ d₂ v, hv.1, rfl⟩)
      (le_csSup hb₂ ⟨splitSnd d₁ d₂ v, hv.2, rfl⟩)
  · have hstep : ∀ v₂ ∈ S₂, sSup (h₁ '' S₁) ≤
        sSup ((fun v ↦ h₁ (splitFst d₁ d₂ v) + h₂ (splitSnd d₁ d₂ v)) '' directSumSet S₁ S₂) -
          h₂ v₂ := fun v₂ hv₂ ↦ csSup_le (hS₁.image _) <| by
      rintro _ ⟨v₁, hv₁, rfl⟩
      have hle := le_csSup hbdd
        ⟨embedFst d₁ d₂ v₁ + embedSnd d₁ d₂ v₂, by simp [hv₁, hv₂], rfl⟩
      simp only [map_add, splitFst_embedFst, splitFst_embedSnd, splitSnd_embedFst,
        splitSnd_embedSnd, add_zero, zero_add] at hle
      linarith
    have hstep2 : sSup (h₂ '' S₂) ≤
        sSup ((fun v ↦ h₁ (splitFst d₁ d₂ v) + h₂ (splitSnd d₁ d₂ v)) '' directSumSet S₁ S₂) -
          sSup (h₁ '' S₁) := csSup_le (hS₂.image _) <| by
      rintro _ ⟨v₂, hv₂, rfl⟩; linarith [hstep v₂ hv₂]
    linarith

private lemma sInf_directSumSet {d₁ d₂ : ℕ} {S₁ : Set (Vec d₁)} {S₂ : Set (Vec d₂)}
    {h₁ : Vec d₁ → ℝ} {h₂ : Vec d₂ → ℝ} (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty)
    (hb₁ : BddBelow (h₁ '' S₁)) (hb₂ : BddBelow (h₂ '' S₂)) :
    sInf ((fun v ↦ h₁ (splitFst d₁ d₂ v) + h₂ (splitSnd d₁ d₂ v)) '' directSumSet S₁ S₂) =
      sInf (h₁ '' S₁) + sInf (h₂ '' S₂) := by
  have hbdd : BddBelow
      ((fun v ↦ h₁ (splitFst d₁ d₂ v) + h₂ (splitSnd d₁ d₂ v)) '' directSumSet S₁ S₂) :=
    ⟨sInf (h₁ '' S₁) + sInf (h₂ '' S₂), by
      rintro _ ⟨v, hv, rfl⟩
      exact add_le_add (csInf_le hb₁ ⟨splitFst d₁ d₂ v, hv.1, rfl⟩)
        (csInf_le hb₂ ⟨splitSnd d₁ d₂ v, hv.2, rfl⟩)⟩
  apply le_antisymm
  · have hstep : ∀ v₂ ∈ S₂,
        sInf ((fun v ↦ h₁ (splitFst d₁ d₂ v) + h₂ (splitSnd d₁ d₂ v)) '' directSumSet S₁ S₂) -
          h₂ v₂ ≤ sInf (h₁ '' S₁) := fun v₂ hv₂ ↦ le_csInf (hS₁.image _) <| by
      rintro _ ⟨v₁, hv₁, rfl⟩
      have hle := csInf_le hbdd
        ⟨embedFst d₁ d₂ v₁ + embedSnd d₁ d₂ v₂, by simp [hv₁, hv₂], rfl⟩
      simp only [map_add, splitFst_embedFst, splitFst_embedSnd, splitSnd_embedFst,
        splitSnd_embedSnd, add_zero, zero_add] at hle
      linarith
    have hstep2 :
        sInf ((fun v ↦ h₁ (splitFst d₁ d₂ v) + h₂ (splitSnd d₁ d₂ v)) '' directSumSet S₁ S₂) -
          sInf (h₁ '' S₁) ≤ sInf (h₂ '' S₂) := le_csInf (hS₂.image _) <| by
      rintro _ ⟨v₂, hv₂, rfl⟩; linarith [hstep v₂ hv₂]
    linarith
  · refine le_csInf ((directSumSet_nonempty hS₁ hS₂).image _) ?_
    rintro _ ⟨v, hv, rfl⟩
    exact add_le_add (csInf_le hb₁ ⟨splitFst d₁ d₂ v, hv.1, rfl⟩)
      (csInf_le hb₂ ⟨splitSnd d₁ d₂ v, hv.2, rfl⟩)

/-- Additivity of the duality gap for a direct sum of convex-concave functions on nonempty
bounded product constraint sets. -/
theorem dualityGap_directSumObj_eq {d₁ d₂ : ℕ}
    {X₁ Y₁ : Set (Vec d₁)} {X₂ Y₂ : Set (Vec d₂)}
    {g₁ : SaddleSpace (Vec d₁) (Vec d₁) → ℝ} {F₁ : SaddleSpace (Vec d₁) (Vec d₁) → _}
    {g₂ : SaddleSpace (Vec d₂) (Vec d₂) → ℝ} {F₂ : SaddleSpace (Vec d₂) (Vec d₂) → _}
    {D₁ D₂ : ℝ}
    (hcc₁ : IsConvexConcave g₁ F₁) (hcc₂ : IsConvexConcave g₂ F₂)
    (hX₁ : X₁.Nonempty) (hY₁ : Y₁.Nonempty) (hX₂ : X₂.Nonempty) (hY₂ : Y₂.Nonempty)
    (hD₁ : HasDiameterBound (prodConstraint X₁ Y₁) D₁)
    (hD₂ : HasDiameterBound (prodConstraint X₂ Y₂) D₂)
    (z : SaddleSpace (Vec (d₁ + d₂)) (Vec (d₁ + d₂))) :
    dualityGap (directSumSet X₁ X₂) (directSumSet Y₁ Y₂) (directSumObj g₁ g₂) z =
      dualityGap X₁ Y₁ g₁ (saddleSplitFst d₁ d₂ z) +
      dualityGap X₂ Y₂ g₂ (saddleSplitSnd d₁ d₂ z) := by
  have hsup := sSup_directSumSet (d₁ := d₁) (d₂ := d₂)
    (h₁ := fun y₁' ↦ g₁ (mkZ (splitFst d₁ d₂ z.fst) y₁'))
    (h₂ := fun y₂' ↦ g₂ (mkZ (splitSnd d₁ d₂ z.fst) y₂')) hY₁ hY₂
    (bddAbove_slice_of_convexConcave hcc₁ hX₁ hY₁ hD₁ (splitFst d₁ d₂ z.fst))
    (bddAbove_slice_of_convexConcave hcc₂ hX₂ hY₂ hD₂ (splitSnd d₁ d₂ z.fst))
  have hinf := sInf_directSumSet (d₁ := d₁) (d₂ := d₂)
    (h₁ := fun x₁' ↦ g₁ (mkZ x₁' (splitFst d₁ d₂ z.snd)))
    (h₂ := fun x₂' ↦ g₂ (mkZ x₂' (splitSnd d₁ d₂ z.snd))) hX₁ hX₂
    (bddBelow_slice_of_convexConcave hcc₁ hX₁ hY₁ hD₁ (splitFst d₁ d₂ z.snd))
    (bddBelow_slice_of_convexConcave hcc₂ hX₂ hY₂ hD₂ (splitSnd d₁ d₂ z.snd))
  simp only [dualityGap_def, directSumObj_apply, saddleSplitFst_mkZ, saddleSplitSnd_mkZ,
    saddleSplitFst_fst, saddleSplitFst_snd, saddleSplitSnd_fst, saddleSplitSnd_snd, hsup, hinf]
  ring

end SaddleDirectSum

/-! ### DFO Memory, Execution, and Trace Projections and Tightened Markov Bound -/

section DFOProjections

private def mapDFOMemory {n d d' : ℕ} (L : Vec d →ₗ[ℝ] Vec d') (M : DFOMemory n d) :
    DFOMemory n d' :=
  ⟨fun i ↦ (M.memX i).map L, fun i ↦ (M.memY i).map L⟩

private lemma dfoMemory_ext {n d : ℕ} {A B : DFOMemory n d}
    (hx : A.memX = B.memX) (hy : A.memY = B.memY) : A = B := by
  cases A; cases B; cases hx; cases hy; rfl

private lemma mapDFOMemory_init {n d d' : ℕ} (L : Vec d →ₗ[ℝ] Vec d') :
    mapDFOMemory L (DFOMemory.init n d) = DFOMemory.init n d' :=
  dfoMemory_ext (funext fun _ ↦ by simp [mapDFOMemory]) (funext fun _ ↦ by simp [mapDFOMemory])

private lemma map_finset_sup_submodule {ι d d' : ℕ} (L : Vec d →ₗ[ℝ] Vec d')
    (S : Finset (Fin ι)) (f : Fin ι → Submodule ℝ (Vec d)) :
    (S.sup f).map L = S.sup (fun j ↦ (f j).map L) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Submodule.map_bot]
  | insert a s ha ih => simp [Finset.sup_insert, Submodule.map_sup, ih]

private lemma mapDFOMemory_commClientToServer {n d d' : ℕ} (hn : 0 < n)
    (L : Vec d →ₗ[ℝ] Vec d') (M : DFOMemory n d) (S : Finset (Fin n)) :
    mapDFOMemory L (M.commClientToServer hn S) = (mapDFOMemory L M).commClientToServer hn S := by
  refine dfoMemory_ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · simp only [mapDFOMemory, DFOMemory.commClientToServer_memX]
    split_ifs
    · rw [Submodule.map_sup, map_finset_sup_submodule]
    · rfl
  · simp only [mapDFOMemory, DFOMemory.commClientToServer_memY]
    split_ifs
    · rw [Submodule.map_sup, map_finset_sup_submodule]
    · rfl

private lemma mapDFOMemory_commServerToClient {n d d' : ℕ} (hn : 0 < n)
    (L : Vec d →ₗ[ℝ] Vec d') (M : DFOMemory n d) (S : Finset (Fin n)) :
    mapDFOMemory L (M.commServerToClient hn S) = (mapDFOMemory L M).commServerToClient hn S := by
  refine dfoMemory_ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · simp only [mapDFOMemory, DFOMemory.commServerToClient_memX]
    split_ifs
    · rw [Submodule.map_sup]
    · rfl
  · simp only [mapDFOMemory, DFOMemory.commServerToClient_memY]
    split_ifs
    · rw [Submodule.map_sup]
    · rfl

private lemma mapDFOMemory_localGradCall {n d d' : ℕ} (L : Vec d →ₗ[ℝ] Vec d')
    {gX gY : Fin n → Vec d → Vec d → Vec d} {g₁X g₁Y : Fin n → Vec d' → Vec d' → Vec d'}
    (hX : ∀ i x y, L (gX i x y) = g₁X i (L x) (L y))
    (hY : ∀ i x y, L (gY i x y) = g₁Y i (L x) (L y))
    (M : DFOMemory n d) (i : Fin n) (x' y' : Vec d) :
    mapDFOMemory L (M.localGradCall gX gY i x' y') =
      (mapDFOMemory L M).localGradCall g₁X g₁Y i (L x') (L y') := by
  refine dfoMemory_ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
  · simp only [mapDFOMemory, DFOMemory.localGradCall_memX]
    split_ifs
    · rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton, hX]
    · rfl
  · simp only [mapDFOMemory, DFOMemory.localGradCall_memY]
    split_ifs
    · rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton, hY]
    · rfl

private lemma map_localGradClosure {n d d' : ℕ} (L : Vec d →ₗ[ℝ] Vec d')
    {gX gY : Fin n → Vec d → Vec d → Vec d} {g₁X g₁Y : Fin n → Vec d' → Vec d' → Vec d'}
    (hX : ∀ i x y, L (gX i x y) = g₁X i (L x) (L y))
    (hY : ∀ i x y, L (gY i x y) = g₁Y i (L x) (L y))
    {M₁ M₂ : DFOMemory n d} {c : ℕ} (hc : LocalGradClosure gX gY M₁ M₂ c) :
    LocalGradClosure g₁X g₁Y (mapDFOMemory L M₁) (mapDFOMemory L M₂) c := by
  induction hc with
  | refl => exact .refl _
  | step i x' y' hx hy _ ih =>
    rw [mapDFOMemory_localGradCall L hX hY]
    exact .step i (L x') (L y') (Submodule.mem_map_of_mem hx) (Submodule.mem_map_of_mem hy) ih

private lemma map_batchDFORoundStep {n d d' : ℕ} {hn : 0 < n} (L : Vec d →ₗ[ℝ] Vec d')
    {gX gY : Fin n → Vec d → Vec d → Vec d} {g₁X g₁Y : Fin n → Vec d' → Vec d' → Vec d'}
    (hX : ∀ i x y, L (gX i x y) = g₁X i (L x) (L y))
    (hY : ∀ i x y, L (gY i x y) = g₁Y i (L x) (L y))
    {S : Finset (Fin n)} {M₁ M₂ : DFOMemory n d} {c : ℕ}
    (hs : BatchDFORoundStep hn gX gY S M₁ M₂ c) :
    BatchDFORoundStep hn g₁X g₁Y S (mapDFOMemory L M₁) (mapDFOMemory L M₂) c := by
  cases hs with
  | clientToServer hc =>
    have hc' := map_localGradClosure L hX hY hc
    rw [mapDFOMemory_commClientToServer] at hc'; exact .clientToServer hc'
  | serverToClient hc =>
    have hc' := map_localGradClosure L hX hY hc
    rw [mapDFOMemory_commServerToClient] at hc'; exact .serverToClient hc'
  | bidirectional h1 h2 =>
    have h1' := map_localGradClosure L hX hY h1
    have h2' := map_localGradClosure L hX hY h2
    rw [mapDFOMemory_commServerToClient] at h1'
    rw [mapDFOMemory_commClientToServer] at h2'
    exact .bidirectional h1' h2'

private lemma map_batchDFOTrace {n d d' R : ℕ} {hn : 0 < n} {bs : Fin R → ℕ}
    (L : Vec d →ₗ[ℝ] Vec d')
    {gX gY : Fin n → Vec d → Vec d → Vec d} {g₁X g₁Y : Fin n → Vec d' → Vec d' → Vec d'}
    (hX : ∀ i x y, L (gX i x y) = g₁X i (L x) (L y))
    (hY : ∀ i x y, L (gY i x y) = g₁Y i (L x) (L y))
    {ω : BatchDFOOutcome hn bs} {M : DFOMemory n d} {r : ℕ} {hr : r ≤ R} {comm grads : ℕ}
    (htr : BatchDFOTrace hn bs gX gY ω M r hr comm grads) :
    BatchDFOTrace hn bs g₁X g₁Y ω (mapDFOMemory L M) r hr comm grads := by
  induction htr with
  | init => rw [mapDFOMemory_init]; exact .init
  | clientToServer hlt _ ih => rw [mapDFOMemory_commClientToServer]; exact .clientToServer hlt ih
  | serverToClient hlt _ ih => rw [mapDFOMemory_commServerToClient]; exact .serverToClient hlt ih
  | localCall i x' y' hx hy _ ih =>
    rw [mapDFOMemory_localGradCall L hX hY]
    exact .localCall i (L x') (L y') (Submodule.mem_map_of_mem hx) (Submodule.mem_map_of_mem hy) ih

/-- Project a DFO memory state in dimension `d₁ + d₂` onto the first `d₁` coordinates. -/
noncomputable def DFOMemory.mapSplitFst {n d₁ d₂ : ℕ} (M : DFOMemory n (d₁ + d₂)) :
    DFOMemory n d₁ :=
  mapDFOMemory (splitFst d₁ d₂).toLinearMap M

/-- First-block projected $x$-memory. -/
@[simp] theorem DFOMemory.mapSplitFst_memX {n d₁ d₂ : ℕ} (M : DFOMemory n (d₁ + d₂)) (i : Fin n) :
    M.mapSplitFst.memX i = (M.memX i).map (splitFst d₁ d₂).toLinearMap := by rfl

/-- First-block projected $y$-memory. -/
@[simp] theorem DFOMemory.mapSplitFst_memY {n d₁ d₂ : ℕ} (M : DFOMemory n (d₁ + d₂)) (i : Fin n) :
    M.mapSplitFst.memY i = (M.memY i).map (splitFst d₁ d₂).toLinearMap := by rfl

/-- Project a DFO memory state in dimension `d₁ + d₂` onto the last `d₂` coordinates. -/
noncomputable def DFOMemory.mapSplitSnd {n d₁ d₂ : ℕ} (M : DFOMemory n (d₁ + d₂)) :
    DFOMemory n d₂ :=
  mapDFOMemory (splitSnd d₁ d₂).toLinearMap M

/-- Second-block projected $x$-memory. -/
@[simp] theorem DFOMemory.mapSplitSnd_memX {n d₁ d₂ : ℕ} (M : DFOMemory n (d₁ + d₂)) (i : Fin n) :
    M.mapSplitSnd.memX i = (M.memX i).map (splitSnd d₁ d₂).toLinearMap := by rfl

/-- Second-block projected $y$-memory. -/
@[simp] theorem DFOMemory.mapSplitSnd_memY {n d₁ d₂ : ℕ} (M : DFOMemory n (d₁ + d₂)) (i : Fin n) :
    M.mapSplitSnd.memY i = (M.memY i).map (splitSnd d₁ d₂).toLinearMap := by rfl

/-- Projection of `LocalGradClosure` onto the first coordinate block. -/
theorem LocalGradClosure.mapSplitFst {n d₁ d₂ : ℕ}
    {gX gY : Fin n → Vec (d₁ + d₂) → Vec (d₁ + d₂) → Vec (d₁ + d₂)}
    {g₁X g₁Y : Fin n → Vec d₁ → Vec d₁ → Vec d₁}
    (hX : ∀ i x y, splitFst d₁ d₂ (gX i x y) = g₁X i (splitFst d₁ d₂ x) (splitFst d₁ d₂ y))
    (hY : ∀ i x y, splitFst d₁ d₂ (gY i x y) = g₁Y i (splitFst d₁ d₂ x) (splitFst d₁ d₂ y))
    {M₁ M₂ : DFOMemory n (d₁ + d₂)} {c : ℕ} (hc : LocalGradClosure gX gY M₁ M₂ c) :
    LocalGradClosure g₁X g₁Y M₁.mapSplitFst M₂.mapSplitFst c :=
  map_localGradClosure (splitFst d₁ d₂).toLinearMap hX hY hc

/-- Projection of `LocalGradClosure` onto the second coordinate block. -/
theorem LocalGradClosure.mapSplitSnd {n d₁ d₂ : ℕ}
    {gX gY : Fin n → Vec (d₁ + d₂) → Vec (d₁ + d₂) → Vec (d₁ + d₂)}
    {g₂X g₂Y : Fin n → Vec d₂ → Vec d₂ → Vec d₂}
    (hX : ∀ i x y, splitSnd d₁ d₂ (gX i x y) = g₂X i (splitSnd d₁ d₂ x) (splitSnd d₁ d₂ y))
    (hY : ∀ i x y, splitSnd d₁ d₂ (gY i x y) = g₂Y i (splitSnd d₁ d₂ x) (splitSnd d₁ d₂ y))
    {M₁ M₂ : DFOMemory n (d₁ + d₂)} {c : ℕ} (hc : LocalGradClosure gX gY M₁ M₂ c) :
    LocalGradClosure g₂X g₂Y M₁.mapSplitSnd M₂.mapSplitSnd c :=
  map_localGradClosure (splitSnd d₁ d₂).toLinearMap hX hY hc

/-- Projection of `BatchDFORoundStep` onto the first coordinate block. -/
theorem BatchDFORoundStep.mapSplitFst {n d₁ d₂ : ℕ} {hn : 0 < n}
    {gX gY : Fin n → Vec (d₁ + d₂) → Vec (d₁ + d₂) → Vec (d₁ + d₂)}
    {g₁X g₁Y : Fin n → Vec d₁ → Vec d₁ → Vec d₁}
    (hX : ∀ i x y, splitFst d₁ d₂ (gX i x y) = g₁X i (splitFst d₁ d₂ x) (splitFst d₁ d₂ y))
    (hY : ∀ i x y, splitFst d₁ d₂ (gY i x y) = g₁Y i (splitFst d₁ d₂ x) (splitFst d₁ d₂ y))
    {S : Finset (Fin n)} {M₁ M₂ : DFOMemory n (d₁ + d₂)} {c : ℕ}
    (hs : BatchDFORoundStep hn gX gY S M₁ M₂ c) :
    BatchDFORoundStep hn g₁X g₁Y S M₁.mapSplitFst M₂.mapSplitFst c :=
  map_batchDFORoundStep (splitFst d₁ d₂).toLinearMap hX hY hs

/-- Projection of `BatchDFORoundStep` onto the second coordinate block. -/
theorem BatchDFORoundStep.mapSplitSnd {n d₁ d₂ : ℕ} {hn : 0 < n}
    {gX gY : Fin n → Vec (d₁ + d₂) → Vec (d₁ + d₂) → Vec (d₁ + d₂)}
    {g₂X g₂Y : Fin n → Vec d₂ → Vec d₂ → Vec d₂}
    (hX : ∀ i x y, splitSnd d₁ d₂ (gX i x y) = g₂X i (splitSnd d₁ d₂ x) (splitSnd d₁ d₂ y))
    (hY : ∀ i x y, splitSnd d₁ d₂ (gY i x y) = g₂Y i (splitSnd d₁ d₂ x) (splitSnd d₁ d₂ y))
    {S : Finset (Fin n)} {M₁ M₂ : DFOMemory n (d₁ + d₂)} {c : ℕ}
    (hs : BatchDFORoundStep hn gX gY S M₁ M₂ c) :
    BatchDFORoundStep hn g₂X g₂Y S M₁.mapSplitSnd M₂.mapSplitSnd c :=
  map_batchDFORoundStep (splitSnd d₁ d₂).toLinearMap hX hY hs

/-- Projection of a `BatchDFOExecution` onto the first coordinate block, preserving `totalGrads`
identically. -/
noncomputable def BatchDFOExecution.mapSplitFst {n d₁ d₂ R : ℕ} {hn : 0 < n} {bs : Fin R → ℕ}
    {gX gY : Fin n → Vec (d₁ + d₂) → Vec (d₁ + d₂) → Vec (d₁ + d₂)}
    {g₁X g₁Y : Fin n → Vec d₁ → Vec d₁ → Vec d₁}
    (hX : ∀ i x y, splitFst d₁ d₂ (gX i x y) = g₁X i (splitFst d₁ d₂ x) (splitFst d₁ d₂ y))
    (hY : ∀ i x y, splitFst d₁ d₂ (gY i x y) = g₁Y i (splitFst d₁ d₂ x) (splitFst d₁ d₂ y))
    (exec : BatchDFOExecution hn bs gX gY) : BatchDFOExecution hn bs g₁X g₁Y where
  mem := fun r hr ω ↦ (exec.mem r hr ω).mapSplitFst
  initGrads := exec.initGrads
  roundGrads := exec.roundGrads
  hinit := fun ω ↦ by
    have h := (exec.hinit ω).mapSplitFst hX hY
    rwa [DFOMemory.mapSplitFst, mapDFOMemory_init] at h
  hstep := fun r ω ↦ (exec.hstep r ω).mapSplitFst hX hY

/-- Memory state of `BatchDFOExecution.mapSplitFst`. -/
@[simp] theorem BatchDFOExecution.mapSplitFst_mem {n d₁ d₂ R : ℕ} {hn : 0 < n} {bs : Fin R → ℕ}
    {gX gY : Fin n → Vec (d₁ + d₂) → Vec (d₁ + d₂) → Vec (d₁ + d₂)}
    {g₁X g₁Y : Fin n → Vec d₁ → Vec d₁ → Vec d₁}
    (hX : ∀ i x y, splitFst d₁ d₂ (gX i x y) = g₁X i (splitFst d₁ d₂ x) (splitFst d₁ d₂ y))
    (hY : ∀ i x y, splitFst d₁ d₂ (gY i x y) = g₁Y i (splitFst d₁ d₂ x) (splitFst d₁ d₂ y))
    (exec : BatchDFOExecution hn bs gX gY) (r : ℕ) (hr : r ≤ R) (ω : BatchDFOOutcome hn bs) :
    (exec.mapSplitFst hX hY).mem r hr ω = (exec.mem r hr ω).mapSplitFst := by rfl

/-- `BatchDFOExecution.mapSplitFst` preserves `totalGrads` identically. -/
@[simp] theorem BatchDFOExecution.mapSplitFst_totalGrads {n d₁ d₂ R : ℕ} {hn : 0 < n}
    {bs : Fin R → ℕ}
    {gX gY : Fin n → Vec (d₁ + d₂) → Vec (d₁ + d₂) → Vec (d₁ + d₂)}
    {g₁X g₁Y : Fin n → Vec d₁ → Vec d₁ → Vec d₁}
    (hX : ∀ i x y, splitFst d₁ d₂ (gX i x y) = g₁X i (splitFst d₁ d₂ x) (splitFst d₁ d₂ y))
    (hY : ∀ i x y, splitFst d₁ d₂ (gY i x y) = g₁Y i (splitFst d₁ d₂ x) (splitFst d₁ d₂ y))
    (exec : BatchDFOExecution hn bs gX gY) :
    (exec.mapSplitFst hX hY).totalGrads = exec.totalGrads := by rfl

/-- Projection of a `BatchDFOExecution` onto the second coordinate block, preserving `totalGrads`
identically. -/
noncomputable def BatchDFOExecution.mapSplitSnd {n d₁ d₂ R : ℕ} {hn : 0 < n} {bs : Fin R → ℕ}
    {gX gY : Fin n → Vec (d₁ + d₂) → Vec (d₁ + d₂) → Vec (d₁ + d₂)}
    {g₂X g₂Y : Fin n → Vec d₂ → Vec d₂ → Vec d₂}
    (hX : ∀ i x y, splitSnd d₁ d₂ (gX i x y) = g₂X i (splitSnd d₁ d₂ x) (splitSnd d₁ d₂ y))
    (hY : ∀ i x y, splitSnd d₁ d₂ (gY i x y) = g₂Y i (splitSnd d₁ d₂ x) (splitSnd d₁ d₂ y))
    (exec : BatchDFOExecution hn bs gX gY) : BatchDFOExecution hn bs g₂X g₂Y where
  mem := fun r hr ω ↦ (exec.mem r hr ω).mapSplitSnd
  initGrads := exec.initGrads
  roundGrads := exec.roundGrads
  hinit := fun ω ↦ by
    have h := (exec.hinit ω).mapSplitSnd hX hY
    rwa [DFOMemory.mapSplitSnd, mapDFOMemory_init] at h
  hstep := fun r ω ↦ (exec.hstep r ω).mapSplitSnd hX hY

/-- Memory state of `BatchDFOExecution.mapSplitSnd`. -/
@[simp] theorem BatchDFOExecution.mapSplitSnd_mem {n d₁ d₂ R : ℕ} {hn : 0 < n} {bs : Fin R → ℕ}
    {gX gY : Fin n → Vec (d₁ + d₂) → Vec (d₁ + d₂) → Vec (d₁ + d₂)}
    {g₂X g₂Y : Fin n → Vec d₂ → Vec d₂ → Vec d₂}
    (hX : ∀ i x y, splitSnd d₁ d₂ (gX i x y) = g₂X i (splitSnd d₁ d₂ x) (splitSnd d₁ d₂ y))
    (hY : ∀ i x y, splitSnd d₁ d₂ (gY i x y) = g₂Y i (splitSnd d₁ d₂ x) (splitSnd d₁ d₂ y))
    (exec : BatchDFOExecution hn bs gX gY) (r : ℕ) (hr : r ≤ R) (ω : BatchDFOOutcome hn bs) :
    (exec.mapSplitSnd hX hY).mem r hr ω = (exec.mem r hr ω).mapSplitSnd := by rfl

/-- `BatchDFOExecution.mapSplitSnd` preserves `totalGrads` identically. -/
@[simp] theorem BatchDFOExecution.mapSplitSnd_totalGrads {n d₁ d₂ R : ℕ} {hn : 0 < n}
    {bs : Fin R → ℕ}
    {gX gY : Fin n → Vec (d₁ + d₂) → Vec (d₁ + d₂) → Vec (d₁ + d₂)}
    {g₂X g₂Y : Fin n → Vec d₂ → Vec d₂ → Vec d₂}
    (hX : ∀ i x y, splitSnd d₁ d₂ (gX i x y) = g₂X i (splitSnd d₁ d₂ x) (splitSnd d₁ d₂ y))
    (hY : ∀ i x y, splitSnd d₁ d₂ (gY i x y) = g₂Y i (splitSnd d₁ d₂ x) (splitSnd d₁ d₂ y))
    (exec : BatchDFOExecution hn bs gX gY) :
    (exec.mapSplitSnd hX hY).totalGrads = exec.totalGrads := by rfl

/-- Projection of a `BatchDFOTrace` onto the first coordinate block, preserving `r, comm, grads`.
-/
theorem BatchDFOTrace.mapSplitFst {n d₁ d₂ R : ℕ} {hn : 0 < n} {bs : Fin R → ℕ}
    {gX gY : Fin n → Vec (d₁ + d₂) → Vec (d₁ + d₂) → Vec (d₁ + d₂)}
    {g₁X g₁Y : Fin n → Vec d₁ → Vec d₁ → Vec d₁}
    (hX : ∀ i x y, splitFst d₁ d₂ (gX i x y) = g₁X i (splitFst d₁ d₂ x) (splitFst d₁ d₂ y))
    (hY : ∀ i x y, splitFst d₁ d₂ (gY i x y) = g₁Y i (splitFst d₁ d₂ x) (splitFst d₁ d₂ y))
    {ω : BatchDFOOutcome hn bs} {M : DFOMemory n (d₁ + d₂)} {r : ℕ} {hr : r ≤ R}
    {comm grads : ℕ} (htr : BatchDFOTrace hn bs gX gY ω M r hr comm grads) :
    BatchDFOTrace hn bs g₁X g₁Y ω M.mapSplitFst r hr comm grads :=
  map_batchDFOTrace (splitFst d₁ d₂).toLinearMap hX hY htr

/-- Projection of a `BatchDFOTrace` onto the second coordinate block, preserving `r, comm, grads`.
-/
theorem BatchDFOTrace.mapSplitSnd {n d₁ d₂ R : ℕ} {hn : 0 < n} {bs : Fin R → ℕ}
    {gX gY : Fin n → Vec (d₁ + d₂) → Vec (d₁ + d₂) → Vec (d₁ + d₂)}
    {g₂X g₂Y : Fin n → Vec d₂ → Vec d₂ → Vec d₂}
    (hX : ∀ i x y, splitSnd d₁ d₂ (gX i x y) = g₂X i (splitSnd d₁ d₂ x) (splitSnd d₁ d₂ y))
    (hY : ∀ i x y, splitSnd d₁ d₂ (gY i x y) = g₂Y i (splitSnd d₁ d₂ x) (splitSnd d₁ d₂ y))
    {ω : BatchDFOOutcome hn bs} {M : DFOMemory n (d₁ + d₂)} {r : ℕ} {hr : r ≤ R}
    {comm grads : ℕ} (htr : BatchDFOTrace hn bs gX gY ω M r hr comm grads) :
    BatchDFOTrace hn bs g₂X g₂Y ω M.mapSplitSnd r hr comm grads :=
  map_batchDFOTrace (splitSnd d₁ d₂).toLinearMap hX hY htr

/-- Tightened finite-space Markov lower bound valid for every `M₀ : ℕ` (including `M₀ = 0`):
if `loss ω ≥ 0`, `ε₀ ≤ loss ω` whenever `coord ω ≤ M₀`, and `𝔼[coord] ≤ (M₀ + 1) / 2`, then
`𝔼[loss] ≥ ε₀ / 2`. -/
theorem batchDFOExp_markov_lower_succ {n R : ℕ} (hn : 0 < n) (bs : Fin R → ℕ)
    {M₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (coord : BatchDFOOutcome hn bs → ℕ) (loss : BatchDFOOutcome hn bs → ℝ)
    (hloss_nn : ∀ ω, 0 ≤ loss ω) (hloss_ge : ∀ ω, coord ω ≤ M₀ → ε₀ ≤ loss ω)
    (hexp_coord : batchDFOExp hn bs (fun ω ↦ (coord ω : ℝ)) ≤ ((M₀ + 1 : ℕ) : ℝ) / 2) :
    ε₀ / 2 ≤ batchDFOExp hn bs loss := by
  have hMpos : (0 : ℝ) < ((M₀ + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos M₀)
  have hpt : ∀ ω : BatchDFOOutcome hn bs,
      ε₀ ≤ loss ω + ε₀ * ((coord ω : ℝ) / ((M₀ + 1 : ℕ) : ℝ)) := fun ω ↦ by
    by_cases hle : coord ω ≤ M₀
    · have h1 := hloss_ge ω hle
      have h2 : 0 ≤ ε₀ * ((coord ω : ℝ) / ((M₀ + 1 : ℕ) : ℝ)) := by positivity
      linarith
    · have hgt : ((M₀ + 1 : ℕ) : ℝ) ≤ (coord ω : ℝ) := by
        exact_mod_cast (show M₀ + 1 ≤ coord ω by omega)
      have hdiv : 1 ≤ (coord ω : ℝ) / ((M₀ + 1 : ℕ) : ℝ) := (one_le_div hMpos).mpr hgt
      nlinarith [hloss_nn ω]
  have hprod_pos : 0 < ∏ r : Fin R, ((batchSampleSpace hn (bs r)).card : ℝ) :=
    Finset.prod_pos fun r _ ↦ Nat.cast_pos.mpr (batchSampleSpace_card_pos hn)
  have hexp_le : batchDFOExp hn bs (fun _ ↦ ε₀) ≤
      batchDFOExp hn bs (fun ω ↦ loss ω + ε₀ * ((coord ω : ℝ) / ((M₀ + 1 : ℕ) : ℝ))) := by
    rw [batchDFOExp_def, batchDFOExp_def]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ ↦ hpt ω)
      (inv_nonneg.mpr hprod_pos.le)
  have hR : batchDFOExp hn bs (fun ω ↦ loss ω + ε₀ * ((coord ω : ℝ) / ((M₀ + 1 : ℕ) : ℝ))) =
      batchDFOExp hn bs loss +
        (ε₀ / ((M₀ + 1 : ℕ) : ℝ)) * batchDFOExp hn bs (fun ω ↦ (coord ω : ℝ)) := by
    simp only [batchDFOExp_def, Finset.sum_add_distrib, mul_add]
    congr 1; rw [← mul_assoc, mul_comm (ε₀ / ((M₀ + 1 : ℕ) : ℝ)), mul_assoc]; congr 1
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ ↦ by ring
  rw [batchDFOExp_const, hR] at hexp_le
  have hbound : (ε₀ / ((M₀ + 1 : ℕ) : ℝ)) * batchDFOExp hn bs (fun ω ↦ (coord ω : ℝ)) ≤
      ε₀ / 2 := by
    calc (ε₀ / ((M₀ + 1 : ℕ) : ℝ)) * batchDFOExp hn bs (fun ω ↦ (coord ω : ℝ))
        ≤ (ε₀ / ((M₀ + 1 : ℕ) : ℝ)) * (((M₀ + 1 : ℕ) : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hexp_coord (by positivity)
      _ = ε₀ / 2 := by field_simp [hMpos.ne']
  linarith

end DFOProjections

end Papers.arxiv_2405_16126
