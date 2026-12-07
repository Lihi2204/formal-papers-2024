module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Bernal, Jim Lawrence, Gunay Dogan,
   Charles Hagwood, "On Computing Elastic Shape Distances between Curves in d-dimensional
   Space", arXiv:2409.19380, https://arxiv.org/abs/2409.19380, DOI:
   https://doi.org/10.6028/NIST.TN.2164. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SpecialOrthogonalProcrustes

import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Algebraic Justification of the Kabsch–Umeyama Algorithm and Rigid-Motion Alignment

This module formalizes under standard Lean axioms the purely algebraic justification of the
Kabsch–Umeyama rotation alignment algorithm for discretized curves in `d`-dimensional Euclidean
space, together with the centroid reduction of the orientation-preserving Euclidean rigid-motion
problem to centered rotation alignment.

Given sampled shape values `q₁, q₂ : Fin N → EuclideanSpace ℝ (Fin d)` and quadrature weights
`h : Fin N → ℝ`, minimizing the discretized rotational mismatch energy
`∑ l, h l * ‖q₁ l - R (q₂ l)‖ ^ 2` over `R ∈ SO(d)` reduces to maximizing `(R * Aᵀ).trace` for
`A_{kj} = ∑ l, h l * (q₁ l k * q₂ l j)`. Every orthogonal matrix `W ∈ O(d)` with `W.det = -1`
admits `-1` as an eigenvalue for both `W` and `Wᵀ`, admits an orthogonal conjugation isolating `-1`
in the `(d - 1, d - 1)` entry, and obeys `(W * diagonal σ).trace ≤ ∑_{j ≠ d - 1} σ_j - σ_{d - 1}`
whenever `σ ≥ 0` attains its minimum at `d - 1`. Combined with an SVD `M = U * S * Vᵀ`, this
justifies the Kabsch–Umeyama algorithm across both signs of `(U * Vᵀ).det`. In the second part,
re-centering any Euclidean rigid motion `φ(q) = R q + t` so that `τ(q̄₂) = q̄₁` lowers the weighted
mismatch energy by `‖φ(q̄₂) - q̄₁‖ ^ 2` when `∑ l, h l = 1`, reducing global optimization over
orientation-preserving rigid motions to Kabsch–Umeyama alignment of the centered sequences.

## Main declarations

* **Discretized Wahba / rotation alignment energy & cross-covariance**:
  `discrRotEnergy`, `kuTrapezoidalWeights`, `sum_trapezoidal_norm_sq_eq_discrRotEnergy`,
  `discrCrossCov`, `sum_weighted_inner_toEuclideanLin_eq_trace`,
  `discrRotEnergy_eq_sum_sub_two_trace`, `minimizes_discrRotEnergy_iff_maximizes_trace`.
* **Algebraic diagonal trace bounds & negative-determinant block reduction**:
  `trace_mul_diagonal_le_sum`, `trace_orthConj_diagonal`, `trace_mul_orthConj_diagonal_le_trace`,
  `det_add_one_eq_zero_and_exists_neg_fixed_of_det_neg_one`,
  `exists_orthogonal_conj_last_neg_one_of_det_neg_one`,
  `trace_mul_diagonal_le_sum_sub_last_of_det_neg_one`.
* **Singular value decomposition, Kabsch–Umeyama theorem & KU algorithm**:
  `IsSVD`, `exists_isSVD`, `det_mul_transpose_eq_det_mul`,
  `kabsch_umeyama_pos_det_maximizes_trace`, `kabsch_umeyama_neg_det_maximizes_trace`,
  `kabsch_umeyama_maximizes_trace`, `kabschUmeyama`, `kabschUmeyama_maximizes_trace`,
  `kabschUmeyama_minimizes_discrRotEnergy`, `specialOrthogonalGroup_fin_one_eq_singleton_one`,
  `kabschUmeyama_fst_fin_one`.
* **Orientation-preserving Euclidean rigid motions & centroid reduction**:
  `RigidMotion`, `RigidMotion.IsOrientationPreserving`, `rigidMotionEnergy`, `weightedCentroid`,
  `recenterRigidMotion`, `rigidMotionEnergy_sub_recenterRigidMotion`,
  `recenterRigidMotion_strict_decrease`, `centeredSamples`,
  `minimizes_rigidMotionEnergy_of_minimizes_centered_rot`, `kabschUmeyamaRigidMotion`,
  `kabschUmeyamaRigidMotion_minimizes_rigidMotionEnergy`.

## Source correspondence

`paperesdistd.tex` (arXiv:2409.19380v1), Section 3 (lines 556–936):
* Dimension `d = 1` rotation remark (lines 562–563, 705–706):
  `specialOrthogonalGroup_fin_one_eq_singleton_one`, `kabschUmeyama_fst_fin_one`,
  `kabschUmeyama_snd_fin_one`.
* Discretized energy Equation (5), trapezoidal weights, and trace identity
  Equation (6) (lines 615–678): `discrRotEnergy`, `kuTrapezoidalWeights`,
  `kuTrapezoidalWeights_pos`, `sum_kuTrapezoidalWeights_eq_one`,
  `sum_trapezoidal_norm_sq_eq_discrRotEnergy`, `discrCrossCov`,
  `sum_weighted_inner_toEuclideanLin_eq_trace`, `discrRotEnergy_eq_sum_sub_two_trace`,
  `minimizes_discrRotEnergy_iff_maximizes_trace`.
* Algorithm Kabsch–Umeyama (lines 682–706): `det_mul_transpose_eq_det_mul`, `kabschUmeyama`,
  `kabschUmeyama_fst_mem_specialOrthogonalGroup`, `kabschUmeyama_snd`,
  `kabschUmeyama_maximizes_trace`, `kabschUmeyama_minimizes_discrRotEnergy`.
* Proposition 1 and algebraic proof steps (lines 721–801): `trace_mul_diagonal_le_sum`,
  `trace_orthConj_diagonal`, `trace_mul_orthConj_diagonal_le_trace`,
  `det_add_one_eq_zero_and_exists_neg_fixed_of_det_neg_one`,
  `exists_orthogonal_conj_last_neg_one_of_det_neg_one`,
  `trace_mul_diagonal_le_sum_sub_last_of_det_neg_one`.
* Kabsch–Umeyama optimality theorem (lines 807–829): `IsSVD`, `exists_isSVD`,
  `kabsch_umeyama_pos_det_maximizes_trace`, `kabsch_umeyama_neg_det_maximizes_trace`,
  `kabsch_umeyama_maximizes_trace`.
* Rigid-motion problem Equation (7), Proposition 2, and Corollary (lines 831–936):
  `RigidMotion`, `RigidMotion.IsOrientationPreserving`, `rigidMotionEnergy`, `weightedCentroid`,
  `recenterRigidMotion`, `rigidMotionEnergy_sub_recenterRigidMotion`,
  `recenterRigidMotion_strict_decrease`, `map_weightedCentroid_eq_of_minimizes_rigidMotionEnergy`,
  `map_weightedCentroid_eq_of_minimizes_orientationPreserving`, `centeredSamples`,
  `weightedCentroid_centeredSamples_eq_zero`,
  `minimizes_rigidMotionEnergy_of_minimizes_centered_rot`, `kabschUmeyamaRigidMotion`,
  `kabschUmeyamaRigidMotion_minimizes_rigidMotionEnergy`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2409_19380

/-! ### 1. Discretized Wahba / Rotation Alignment Energy and Cross-Covariance Matrix -/

/-- Discrete weighted rotation alignment energy `∑ l, h l * ‖q₁ l - R (q₂ l)‖ ^ 2` of two sampled
point sequences `q₁, q₂ : Fin N → EuclideanSpace ℝ (Fin d)` at a matrix `R`. -/
@[expose] noncomputable def discrRotEnergy {d N : ℕ} (h : Fin N → ℝ)
    (q₁ q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (R : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ l : Fin N, h l * ‖q₁ l - Matrix.toEuclideanLin R (q₂ l)‖ ^ 2

/-- Definitional expansion of `discrRotEnergy`. -/
theorem discrRotEnergy_def {d N : ℕ} (h : Fin N → ℝ)
    (q₁ q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (R : Matrix (Fin d) (Fin d) ℝ) :
    discrRotEnergy h q₁ q₂ R =
      ∑ l : Fin N, h l * ‖q₁ l - Matrix.toEuclideanLin R (q₂ l)‖ ^ 2 := rfl

/-- When the weight vector is identically zero, `discrRotEnergy` vanishes. -/
@[simp, grind =]
theorem discrRotEnergy_zero_weights {d N : ℕ} (q₁ q₂ : Fin N → EuclideanSpace ℝ (Fin d))
    (R : Matrix (Fin d) (Fin d) ℝ) : discrRotEnergy 0 q₁ q₂ R = 0 := by
  simp [discrRotEnergy_def]

/-- Over an empty index family `Fin 0`, `discrRotEnergy` vanishes. -/
@[simp, grind =]
theorem discrRotEnergy_zero_samples {d : ℕ} (h : Fin 0 → ℝ)
    (q₁ q₂ : Fin 0 → EuclideanSpace ℝ (Fin d)) (R : Matrix (Fin d) (Fin d) ℝ) :
    discrRotEnergy h q₁ q₂ R = 0 := by
  simp [discrRotEnergy_def]

/-- At the identity matrix `1`, `discrRotEnergy` reduces to `∑ l, h l * ‖q₁ l - q₂ l‖ ^ 2`. -/
@[simp, grind =]
theorem discrRotEnergy_one {d N : ℕ} (h : Fin N → ℝ) (q₁ q₂ : Fin N → EuclideanSpace ℝ (Fin d)) :
    discrRotEnergy h q₁ q₂ 1 = ∑ l : Fin N, h l * ‖q₁ l - q₂ l‖ ^ 2 := by
  simp [discrRotEnergy_def]

/-- Aligning any sampled sequence with itself under the identity matrix has zero energy. -/
@[grind =]
theorem discrRotEnergy_self_one {d N : ℕ} (h : Fin N → ℝ) (q : Fin N → EuclideanSpace ℝ (Fin d)) :
    discrRotEnergy h q q 1 = 0 := by
  simp [discrRotEnergy_def]

/-- For nonnegative weights `h`, `discrRotEnergy h q₁ q₂ R` is nonnegative. -/
theorem discrRotEnergy_nonneg {d N : ℕ} {h : Fin N → ℝ} (hh : ∀ l, 0 ≤ h l)
    (q₁ q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (R : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ discrRotEnergy h q₁ q₂ R :=
  Finset.sum_nonneg fun l _ ↦ mul_nonneg (hh l) (sq_nonneg _)

/-- Nodal trapezoidal quadrature weights associated with an `(M + 2)`-point partition `t`:
`(t 1 - t 0) / 2` at `0`, `(t (M + 1) - t M) / 2` at `M + 1`, and `(t (l + 1) - t (l - 1)) / 2` at
interior nodes. -/
@[expose]
noncomputable def kuTrapezoidalWeights {M : ℕ} (t : Fin (M + 2) → ℝ) (l : Fin (M + 2)) : ℝ :=
  if h0 : l.1 = 0 then (t ⟨1, by omega⟩ - t ⟨0, by omega⟩) / 2
  else if hlast : l.1 = M + 1 then (t ⟨M + 1, by omega⟩ - t ⟨M, by omega⟩) / 2
  else (t ⟨l.1 + 1, by omega⟩ - t ⟨l.1 - 1, by omega⟩) / 2

/-- Definitional expansion of `kuTrapezoidalWeights`. -/
theorem kuTrapezoidalWeights_def {M : ℕ} (t : Fin (M + 2) → ℝ) (l : Fin (M + 2)) :
    kuTrapezoidalWeights t l =
      if h0 : l.1 = 0 then (t ⟨1, by omega⟩ - t ⟨0, by omega⟩) / 2
      else if hlast : l.1 = M + 1 then (t ⟨M + 1, by omega⟩ - t ⟨M, by omega⟩) / 2
      else (t ⟨l.1 + 1, by omega⟩ - t ⟨l.1 - 1, by omega⟩) / 2 := rfl

private lemma sum_trapezoidal_eq_sum_kuTrapezoidalWeights {M : ℕ} (t f : Fin (M + 2) → ℝ) :
    ∑ m : Fin (M + 1), (1 / 2 : ℝ) * (t m.succ - t m.castSucc) * (f m.castSucc + f m.succ) =
      ∑ l : Fin (M + 2), kuTrapezoidalWeights t l * f l := by
  have hsplit :
      ∑ m : Fin (M + 1), (1 / 2 : ℝ) * (t m.succ - t m.castSucc) * (f m.castSucc + f m.succ) =
        (∑ m : Fin (M + 1), (t m.succ - t m.castSucc) / 2 * f m.castSucc) +
          ∑ m : Fin (M + 1), (t m.succ - t m.castSucc) / 2 * f m.succ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hleft :
      ∑ l : Fin (M + 2),
          (if hl : l.1 < M + 1 then (t ⟨l.1 + 1, by omega⟩ - t l) / 2 else 0) * f l =
        ∑ m : Fin (M + 1), (t m.succ - t m.castSucc) / 2 * f m.castSucc := by
    rw [Fin.sum_univ_castSucc, dite_eq_right (by simp : ¬ (Fin.last (M + 1)).1 < M + 1),
      zero_mul, add_zero]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm : m.castSucc.1 < M + 1 := m.2
    rw [dite_eq_left hm]
    rfl
  have hright :
      ∑ l : Fin (M + 2),
          (if hl : 0 < l.1 then (t l - t ⟨l.1 - 1, by omega⟩) / 2 else 0) * f l =
        ∑ m : Fin (M + 1), (t m.succ - t m.castSucc) / 2 * f m.succ := by
    have h0 : ¬ 0 < (0 : Fin (M + 2)).1 := Nat.lt_irrefl 0
    rw [Fin.sum_univ_succ, dite_eq_right h0, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm : 0 < m.succ.1 := Nat.succ_pos m.1
    rw [dite_eq_left hm]
    have hpred : (⟨m.succ.1 - 1, by omega⟩ : Fin (M + 2)) = m.castSucc :=
      Fin.ext (Nat.succ_sub_one m.1)
    rw [hpred]
  rw [hsplit, ← hleft, ← hright, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← add_mul]
  congr 1
  rw [kuTrapezoidalWeights_def]
  by_cases h0 : l.1 = 0
  · rw [dite_eq_left (by omega : l.1 < M + 1), dite_eq_right (by omega : ¬ 0 < l.1),
      dite_eq_left h0, add_zero]
    have ha : (⟨l.1 + 1, by omega⟩ : Fin (M + 2)) = ⟨1, Nat.one_lt_succ_succ M⟩ :=
      Fin.ext (by simp [h0])
    have hb : l = ⟨0, Nat.zero_lt_succ (M + 1)⟩ := Fin.ext h0
    rw [ha, hb]
  · rw [dite_eq_right h0]
    by_cases hlast : l.1 = M + 1
    · rw [dite_eq_right (by omega : ¬ l.1 < M + 1), dite_eq_left (by omega : 0 < l.1),
        dite_eq_left hlast, zero_add]
      have ha : (⟨l.1 - 1, by omega⟩ : Fin (M + 2)) = ⟨M, Nat.lt_add_of_pos_right two_pos⟩ :=
        Fin.ext (by simp [hlast])
      have hb : l = ⟨M + 1, Nat.lt_succ_self (M + 1)⟩ := Fin.ext hlast
      rw [ha, hb]
    · rw [dite_eq_left (by omega : l.1 < M + 1), dite_eq_left (by omega : 0 < l.1),
        dite_eq_right hlast]
      ring

/-- Every trapezoidal weight of a strictly increasing partition is strictly positive. -/
theorem kuTrapezoidalWeights_pos {M : ℕ} {t : Fin (M + 2) → ℝ} (ht : StrictMono t)
    (l : Fin (M + 2)) : 0 < kuTrapezoidalWeights t l := by
  rw [kuTrapezoidalWeights_def]
  by_cases h0 : l.1 = 0
  · rw [dite_eq_left h0]
    linarith [ht (by simp : (⟨0, by omega⟩ : Fin (M + 2)) < ⟨1, by omega⟩)]
  · rw [dite_eq_right h0]
    by_cases hlast : l.1 = M + 1
    · rw [dite_eq_left hlast]
      linarith [ht (by simp [Fin.lt_def] : (⟨M, by omega⟩ : Fin (M + 2)) < ⟨M + 1, by omega⟩)]
    · rw [dite_eq_right hlast]
      linarith [ht (show (⟨l.1 - 1, by omega⟩ : Fin (M + 2)) < ⟨l.1 + 1, by omega⟩ by
        simp only [Fin.lt_def]; omega)]

private lemma sum_sub_castSucc_eq_last_sub_zero :
    ∀ {K : ℕ} (g : Fin (K + 1) → ℝ),
      ∑ m : Fin K, (g m.succ - g m.castSucc) = g (Fin.last K) - g 0
  | 0, g => by simp [Fin.last]
  | K + 1, g => by
      rw [Fin.sum_univ_castSucc]
      have ih : ∑ m : Fin K, (g m.castSucc.succ - g m.castSucc.castSucc) =
          g (Fin.last K).castSucc - g 0 :=
        sum_sub_castSucc_eq_last_sub_zero (fun i ↦ g i.castSucc)
      rw [ih]
      change g (Fin.last K).castSucc - g 0 + (g (Fin.last (K + 1)) - g (Fin.last K).castSucc) =
        g (Fin.last (K + 1)) - g 0
      ring

/-- For any partition `t` of `[0, 1]` with `t 0 = 0` and `t (Fin.last (M + 1)) = 1`, the
trapezoidal weights sum to `1`. -/
theorem sum_kuTrapezoidalWeights_eq_one {M : ℕ} {t : Fin (M + 2) → ℝ}
    (ht0 : t 0 = 0) (ht1 : t (Fin.last (M + 1)) = 1) :
    ∑ l : Fin (M + 2), kuTrapezoidalWeights t l = 1 := by
  have h1 := sum_trapezoidal_eq_sum_kuTrapezoidalWeights t (fun _ ↦ (1 : ℝ))
  simp only [mul_one] at h1
  rw [← h1]
  have htel : ∑ m : Fin (M + 1), (1 / 2 : ℝ) * (t m.succ - t m.castSucc) * ((1 : ℝ) + 1) =
      ∑ m : Fin (M + 1), (t m.succ - t m.castSucc) :=
    Finset.sum_congr rfl fun m _ ↦ by ring
  rw [htel, sum_sub_castSucc_eq_last_sub_zero, ht1, ht0, sub_zero]

/-- Rewriting the interval-by-interval trapezoidal discretization into the nodal weighted energy
`discrRotEnergy (kuTrapezoidalWeights t) q₁ q₂ R`. -/
theorem sum_trapezoidal_norm_sq_eq_discrRotEnergy {d M : ℕ} (t : Fin (M + 2) → ℝ)
    (q₁ q₂ : Fin (M + 2) → EuclideanSpace ℝ (Fin d)) (R : Matrix (Fin d) (Fin d) ℝ) :
    ∑ m : Fin (M + 1),
      (1 / 2 : ℝ) * (t m.succ - t m.castSucc) *
        (‖q₁ m.castSucc - Matrix.toEuclideanLin R (q₂ m.castSucc)‖ ^ 2 +
          ‖q₁ m.succ - Matrix.toEuclideanLin R (q₂ m.succ)‖ ^ 2) =
      discrRotEnergy (kuTrapezoidalWeights t) q₁ q₂ R :=
  sum_trapezoidal_eq_sum_kuTrapezoidalWeights t
    (fun l ↦ ‖q₁ l - Matrix.toEuclideanLin R (q₂ l)‖ ^ 2)

/-- Discrete cross-covariance matrix `A` with entries `A_{kj} = ∑ l, h l * (q₁ l k * q₂ l j)`
associated with `discrRotEnergy`. -/
@[expose] noncomputable def discrCrossCov {d N : ℕ} (h : Fin N → ℝ)
    (q₁ q₂ : Fin N → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun k j ↦ ∑ l : Fin N, h l * (q₁ l k * q₂ l j)

/-- Definitional expansion of `discrCrossCov`. -/
theorem discrCrossCov_def {d N : ℕ} (h : Fin N → ℝ) (q₁ q₂ : Fin N → EuclideanSpace ℝ (Fin d)) :
    discrCrossCov h q₁ q₂ = Matrix.of fun k j ↦ ∑ l : Fin N, h l * (q₁ l k * q₂ l j) := rfl

/-- Entrywise evaluation of `discrCrossCov`. -/
@[simp, grind =]
theorem discrCrossCov_apply {d N : ℕ} (h : Fin N → ℝ)
    (q₁ q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (k j : Fin d) :
    discrCrossCov h q₁ q₂ k j = ∑ l : Fin N, h l * (q₁ l k * q₂ l j) := rfl

/-- Identification of `discrCrossCov` with `Matrix.weightedCrossCov`. -/
theorem discrCrossCov_eq_weightedCrossCov {d N : ℕ} (h : Fin N → ℝ)
    (q₁ q₂ : Fin N → EuclideanSpace ℝ (Fin d)) :
    discrCrossCov h q₁ q₂ = Matrix.weightedCrossCov h q₁ q₂ := by
  ext k j
  simp [mul_assoc]

/-- Trace identity rewriting the weighted inner-product sum `∑ l, h l * ⟪q₁ l, R (q₂ l)⟫` as
`(R * (discrCrossCov h q₁ q₂)ᵀ).trace`. -/
theorem sum_weighted_inner_toEuclideanLin_eq_trace {d N : ℕ} (h : Fin N → ℝ)
    (q₁ q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (R : Matrix (Fin d) (Fin d) ℝ) :
    ∑ l : Fin N, h l * inner ℝ (q₁ l) (Matrix.toEuclideanLin R (q₂ l)) =
      (R * (discrCrossCov h q₁ q₂)ᵀ).trace := by
  calc
    ∑ l : Fin N, h l * inner ℝ (q₁ l) (Matrix.toEuclideanLin R (q₂ l))
        = ∑ l : Fin N, ∑ k : Fin d, ∑ j : Fin d, R k j * (h l * (q₁ l k * q₂ l j)) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
            Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ k : Fin d, ∑ l : Fin N, ∑ j : Fin d, R k j * (h l * (q₁ l k * q₂ l j)) := Finset.sum_comm
    _ = ∑ k : Fin d, ∑ j : Fin d, ∑ l : Fin N, R k j * (h l * (q₁ l k * q₂ l j)) :=
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
    _ = (R * (discrCrossCov h q₁ q₂)ᵀ).trace := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
            discrCrossCov_apply, Finset.mul_sum]

/-- For any orthogonal matrix `R ∈ O(d)`, `discrRotEnergy h q₁ q₂ R` decomposes into the
`R`-independent norm sum minus `2 * (R * (discrCrossCov h q₁ q₂)ᵀ).trace`. -/
theorem discrRotEnergy_eq_sum_sub_two_trace {d N : ℕ} (h : Fin N → ℝ)
    (q₁ q₂ : Fin N → EuclideanSpace ℝ (Fin d)) {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    discrRotEnergy h q₁ q₂ R =
      (∑ l : Fin N, h l * (‖q₁ l‖ ^ 2 + ‖q₂ l‖ ^ 2)) -
        2 * (R * (discrCrossCov h q₁ q₂)ᵀ).trace := by
  rw [discrRotEnergy_def, discrCrossCov_eq_weightedCrossCov]
  exact Matrix.sum_weighted_norm_sub_toEuclideanLin_sq h q₁ q₂ hR

/-- Minimizing `discrRotEnergy h q₁ q₂` over `SO(d)` is equivalent to maximizing
`R ↦ (R * (discrCrossCov h q₁ q₂)ᵀ).trace` over `SO(d)`. -/
theorem minimizes_discrRotEnergy_iff_maximizes_trace {d N : ℕ} (h : Fin N → ℝ)
    (q₁ q₂ : Fin N → EuclideanSpace ℝ (Fin d)) {R₀ : Matrix (Fin d) (Fin d) ℝ}
    (hR₀ : R₀ ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    (∀ R ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ,
      discrRotEnergy h q₁ q₂ R₀ ≤ discrRotEnergy h q₁ q₂ R) ↔
    (∀ R ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ,
      (R * (discrCrossCov h q₁ q₂)ᵀ).trace ≤ (R₀ * (discrCrossCov h q₁ q₂)ᵀ).trace) := by
  have hR₀_orth := (Matrix.mem_specialOrthogonalGroup_iff.mp hR₀).1
  constructor <;> intro hopt R hR
  · have hle := hopt R hR
    rw [discrRotEnergy_eq_sum_sub_two_trace h q₁ q₂ hR₀_orth,
      discrRotEnergy_eq_sum_sub_two_trace h q₁ q₂
        (Matrix.mem_specialOrthogonalGroup_iff.mp hR).1] at hle
    linarith
  · have hle := hopt R hR
    rw [discrRotEnergy_eq_sum_sub_two_trace h q₁ q₂ hR₀_orth,
      discrRotEnergy_eq_sum_sub_two_trace h q₁ q₂ (Matrix.mem_specialOrthogonalGroup_iff.mp hR).1]
    linarith

/-! ### 2. Purely Algebraic Diagonal Trace Bounds and Negative-Determinant Reduction -/

private lemma transpose_mem_orthogonal {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B ∈ Matrix.orthogonalGroup (Fin d) ℝ) : Bᵀ ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
  exact (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hB

/-- If `σ` has nonnegative entries and `W ∈ O(d)`, then `(W * diagonal σ).trace ≤ ∑ j, σ j`. -/
theorem trace_mul_diagonal_le_sum {d : ℕ} {σ : Fin d → ℝ} (hσ : ∀ j, 0 ≤ σ j)
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : W ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    (W * Matrix.diagonal σ).trace ≤ ∑ j : Fin d, σ j := by
  have htr : (W * Matrix.diagonal σ).trace = ∑ j : Fin d, σ j * W j j := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [htr]
  exact Matrix.sum_mul_diag_le_of_mem_orthogonalGroup hσ hW

/-- Orthogonal conjugation preserves the trace of a diagonal matrix:
`(Bᵀ * diagonal σ * B).trace = ∑ j, σ j`. -/
theorem trace_orthConj_diagonal {d : ℕ} (σ : Fin d → ℝ) {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    (Bᵀ * Matrix.diagonal σ * B).trace = ∑ j : Fin d, σ j := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hB,
    Matrix.one_mul, Matrix.trace_diagonal]

/-- For nonnegative `σ` and orthogonal matrices `W, B ∈ O(d)`, setting
`S = Bᵀ * diagonal σ * B` gives `(W * S).trace ≤ S.trace`. -/
theorem trace_mul_orthConj_diagonal_le_trace {d : ℕ} {σ : Fin d → ℝ} (hσ : ∀ j, 0 ≤ σ j)
    {W B : Matrix (Fin d) (Fin d) ℝ} (hW : W ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hB : B ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    (W * (Bᵀ * Matrix.diagonal σ * B)).trace ≤ (Bᵀ * Matrix.diagonal σ * B).trace := by
  have hBWBt : B * W * Bᵀ ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hB hW) (transpose_mem_orthogonal hB)
  have hcyc :
      (W * (Bᵀ * Matrix.diagonal σ * B)).trace = (B * W * Bᵀ * Matrix.diagonal σ).trace := by
    calc
      (W * (Bᵀ * Matrix.diagonal σ * B)).trace
          = ((W * Bᵀ * Matrix.diagonal σ) * B).trace := by simp only [Matrix.mul_assoc]
      _ = (B * (W * Bᵀ * Matrix.diagonal σ)).trace := Matrix.trace_mul_comm _ _
      _ = (B * W * Bᵀ * Matrix.diagonal σ).trace := by simp only [Matrix.mul_assoc]
  rw [hcyc, trace_orthConj_diagonal σ hB]
  exact trace_mul_diagonal_le_sum hσ hBWBt

/-- Every orthogonal matrix `W ∈ O(d)` with `W.det = -1` satisfies `(W + 1).det = 0` and admits a
nonzero vector `x : EuclideanSpace ℝ (Fin d)` negated by both `W` and `Wᵀ`. -/
theorem det_add_one_eq_zero_and_exists_neg_fixed_of_det_neg_one {d : ℕ}
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : W ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hdet : W.det = -1) :
    (W + 1).det = 0 ∧
      ∃ x : EuclideanSpace ℝ (Fin d),
        x ≠ 0 ∧ Matrix.toEuclideanLin W x = -x ∧ Matrix.toEuclideanLin Wᵀ x = -x := by
  have hWWt : W * Wᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hW
  have hWtW : Wᵀ * W = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hW
  have hdet_add : (W + 1).det = 0 := by
    have hmul : W * (1 + Wᵀ) = W + 1 := by rw [Matrix.mul_add, Matrix.mul_one, hWWt]
    have hneg : (W + 1).det = -(W + 1).det := by
      calc
        (W + 1).det = (W * (1 + Wᵀ)).det := by rw [hmul]
        _ = W.det * (1 + Wᵀ).det := Matrix.det_mul W (1 + Wᵀ)
        _ = (-1) * (1 + Wᵀ)ᵀ.det := by rw [hdet, Matrix.det_transpose]
        _ = -(W + 1).det := by
          rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_transpose, add_comm,
            neg_one_mul]
    linarith
  refine ⟨hdet_add, ?_⟩
  obtain ⟨v, hv_ne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet_add
  have hWv : W *ᵥ v = -v :=
    eq_neg_of_add_eq_zero_left (by simpa only [Matrix.add_mulVec, Matrix.one_mulVec] using hv)
  have hWtv : Wᵀ *ᵥ v = -v := by
    have h1 : Wᵀ *ᵥ (W *ᵥ v) = v := by rw [Matrix.mulVec_mulVec, hWtW, Matrix.one_mulVec]
    rw [hWv, Matrix.mulVec_neg] at h1
    exact neg_eq_iff_eq_neg.mp h1
  let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
  have hx_ne : x ≠ 0 := fun hx0 ↦ hv_ne <| funext fun i ↦ by
    simpa only [x, WithLp.ofLp_toLp, WithLp.ofLp_zero, Pi.zero_apply] using
      congrFun (congrArg WithLp.ofLp hx0) i
  refine ⟨x, hx_ne, ?_, ?_⟩
  · ext i
    simpa only [x, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      WithLp.ofLp_neg, Pi.neg_apply] using congrFun hWv i
  · ext i
    simpa only [x, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      WithLp.ofLp_neg, Pi.neg_apply] using congrFun hWtv i

/-- Orthogonal block-diagonalization at `-1`: for `0 < d` and `W ∈ O(d)` with `W.det = -1`, there
exists `B ∈ O(d)` such that `Bᵀ * W * B` has `-1` in its `(d - 1, d - 1)` entry and zeros
everywhere else along its final row and final column. -/
theorem exists_orthogonal_conj_last_neg_one_of_det_neg_one {d : ℕ} (hd : 0 < d)
    {W : Matrix (Fin d) (Fin d) ℝ} (hW : W ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hdet : W.det = -1) :
    let last : Fin d := ⟨d - 1, by omega⟩
    ∃ B ∈ Matrix.orthogonalGroup (Fin d) ℝ,
      (Bᵀ * W * B) last last = -1 ∧
        ∀ j : Fin d, j ≠ last → (Bᵀ * W * B) j last = 0 ∧ (Bᵀ * W * B) last j = 0 := by
  intro last
  obtain ⟨-, x, hx_ne, hWx, hWtx⟩ := det_add_one_eq_zero_and_exists_neg_fixed_of_det_neg_one hW hdet
  let u : EuclideanSpace ℝ (Fin d) := ‖x‖⁻¹ • x
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx_ne)]
  have hu_W : Matrix.toEuclideanLin W u = -u := by
    change Matrix.toEuclideanLin W (‖x‖⁻¹ • x) = -(‖x‖⁻¹ • x)
    rw [map_smul, hWx, smul_neg]
  have hu_Wt : Matrix.toEuclideanLin Wᵀ u = -u := by
    change Matrix.toEuclideanLin Wᵀ (‖x‖⁻¹ • x) = -(‖x‖⁻¹ • x)
    rw [map_smul, hWtx, smul_neg]
  have hortho : Orthonormal ℝ (({last} : Set (Fin d)).domRestrict fun _ ↦ u) := by
    rw [orthonormal_iff_ite]
    intro a b
    have hab : a = b := Subtype.ext ((Set.mem_singleton_iff.mp a.2).trans
      (Set.mem_singleton_iff.mp b.2).symm)
    subst hab
    simp only [↓reduceIte, Set.domRestrict_apply, real_inner_self_eq_norm_sq, hu_norm, one_pow]
  obtain ⟨b, hb⟩ := hortho.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace])
  have hblast : b last = u := hb last (Set.mem_singleton last)
  let B : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun k j ↦ (b j).ofLp k
  have hB_orth : B ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext i j
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, B, Matrix.of_apply, Matrix.one_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using
      orthonormal_iff_ite.mp b.orthonormal i j
  have hentry_right : ∀ (M : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d),
      (Bᵀ * M * B) i j = inner ℝ (b i) (Matrix.toEuclideanLin M (b j)) := by
    intro M i j
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, B, Matrix.of_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  refine ⟨B, hB_orth, ?_, fun j hj ↦ ⟨?_, ?_⟩⟩
  · rw [hentry_right, hblast, hu_W, inner_neg_right, real_inner_self_eq_norm_sq, hu_norm, one_pow]
  · rw [hentry_right, hblast, hu_W, inner_neg_right, ← hblast, b.orthonormal.2 hj, neg_zero]
  · have htr_eq : (Bᵀ * W * B) last j = (Bᵀ * Wᵀ * B) j last := by
      have ht : (Bᵀ * Wᵀ * B)ᵀ = Bᵀ * W * B := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [← ht, Matrix.transpose_apply]
    rw [htr_eq, hentry_right, hblast, hu_Wt, inner_neg_right, ← hblast, b.orthonormal.2 hj,
      neg_zero]

/-- Sharp negative-determinant diagonal trace bound: for `0 < d`, nonnegative `σ : Fin d → ℝ`
attaining its minimum at `last = ⟨d - 1, _⟩`, and `W ∈ O(d)` with `W.det = -1`,
`(W * diagonal σ).trace ≤ (∑ j ≠ last, σ j) - σ last`. -/
theorem trace_mul_diagonal_le_sum_sub_last_of_det_neg_one {d : ℕ} (hd : 0 < d)
    {σ : Fin d → ℝ} (hσ : ∀ j, 0 ≤ σ j) {W : Matrix (Fin d) (Fin d) ℝ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hdet : W.det = -1)
    (hmin : ∀ j : Fin d, σ ⟨d - 1, by omega⟩ ≤ σ j) :
    (W * Matrix.diagonal σ).trace ≤
      (∑ j ∈ Finset.univ.erase ⟨d - 1, by omega⟩, σ j) - σ ⟨d - 1, by omega⟩ := by
  let last : Fin d := ⟨d - 1, by omega⟩
  obtain ⟨B, hB, hlast_eq, hoff⟩ := exists_orthogonal_conj_last_neg_one_of_det_neg_one hd hW hdet
  let W_bar : Matrix (Fin d) (Fin d) ℝ := Bᵀ * W * B
  let S : Matrix (Fin d) (Fin d) ℝ := Bᵀ * Matrix.diagonal σ * B
  let W_hat : Matrix (Fin d) (Fin d) ℝ := Matrix.kabschDiag d (-1) * W_bar
  let γ : ℝ := S last last
  have hBBt : B * Bᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hB
  have hBtB : Bᵀ * B = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hB
  have hW_bar_orth : W_bar ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ (transpose_mem_orthogonal hB) hW) hB
  have hW_hat_orth : W_hat ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
    Submonoid.mul_mem _ (Matrix.kabschDiag_mem_orthogonalGroup (by norm_num)) hW_bar_orth
  have htr_WD : (W * Matrix.diagonal σ).trace = (W_bar * S).trace := by
    calc
      (W * Matrix.diagonal σ).trace = ((B * Bᵀ) * (W * Matrix.diagonal σ)).trace := by
        rw [hBBt, Matrix.one_mul]
      _ = (Bᵀ * (W * Matrix.diagonal σ) * B).trace := by
        rw [Matrix.mul_assoc B Bᵀ _, Matrix.trace_mul_comm B _]
      _ = (Bᵀ * W * (B * Bᵀ) * Matrix.diagonal σ * B).trace := by
        rw [hBBt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (W_bar * S).trace := by simp only [W_bar, S, Matrix.mul_assoc]
  have hlast_iff : ∀ i : Fin d, (i : ℕ) + 1 = d ↔ i = last := fun i ↦
    ⟨fun h ↦ Fin.ext (show (i : ℕ) = d - 1 by omega),
      fun h ↦ by subst h; change d - 1 + 1 = d; omega⟩
  have hW_bar_last : (W_bar * S) last last = -γ := by
    rw [Matrix.mul_apply, Finset.sum_eq_single last]
    · change (Bᵀ * W * B) last last * γ = -γ
      rw [hlast_eq, neg_one_mul]
    · intro k _ hk
      change (Bᵀ * W * B) last k * S k last = 0
      rw [(hoff k hk).2, zero_mul]
    · exact fun hmem ↦ absurd (Finset.mem_univ last) hmem
  have hW_hat_last : (W_hat * S) last last = γ := by
    change ((Matrix.kabschDiag d (-1) * W_bar) * S) last last = γ
    rw [Matrix.mul_assoc, Matrix.kabschDiag_def, Matrix.diagonal_mul,
      ite_eq_left ((hlast_iff last).mpr rfl), hW_bar_last]
    ring
  have hW_hat_erase : ∀ i ∈ Finset.univ.erase last, (W_hat * S) i i = (W_bar * S) i i := by
    intro i hi
    change ((Matrix.kabschDiag d (-1) * W_bar) * S) i i = (W_bar * S) i i
    rw [Matrix.mul_assoc, Matrix.kabschDiag_def, Matrix.diagonal_mul,
      ite_eq_right (mt (hlast_iff i).mp (Finset.ne_of_mem_erase hi)), one_mul]
  have htr_diff : (W_bar * S).trace = (W_hat * S).trace - 2 * γ := by
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last),
      ← Finset.add_sum_erase _ (fun i ↦ (W_hat * S) i i) (Finset.mem_univ last),
      hW_bar_last, hW_hat_last, Finset.sum_congr rfl hW_hat_erase]
    ring
  have hW_hat_le : (W_hat * S).trace ≤ ∑ j : Fin d, σ j := by
    simpa only [S, trace_orthConj_diagonal σ hB] using
      trace_mul_orthConj_diagonal_le_trace hσ hW_hat_orth hB
  have hγ_ge : σ last ≤ γ := by
    have hcol_sq : ∑ k : Fin d, B k last ^ 2 = 1 := by
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, sq] using
        congrFun (congrFun hBtB last) last
    have hγ_eq : γ = ∑ k : Fin d, B k last ^ 2 * σ k := by
      change (Bᵀ * Matrix.diagonal σ * B) last last = _
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mul_diagonal, Matrix.transpose_apply]
      ring
    calc
      σ last = (∑ k : Fin d, B k last ^ 2) * σ last := by rw [hcol_sq, one_mul]
      _ = ∑ k : Fin d, B k last ^ 2 * σ last := Finset.sum_mul _ _ _
      _ ≤ ∑ k : Fin d, B k last ^ 2 * σ k :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hmin k) (sq_nonneg _)
      _ = γ := hγ_eq.symm
  have hsum_split : ∑ j : Fin d, σ j = σ last + ∑ j ∈ Finset.univ.erase last, σ j :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ last)).symm
  linarith

/-! ### 3. Singular Value Decomposition, Kabsch–Umeyama Theorem, and KU Algorithm -/

/-- Predicate asserting that `M = U * diagonal σ * Vᵀ` is a singular value decomposition of a
`d × d` real matrix `M`, with `U, V ∈ O(d)` and nonnegative singular values `σ` ordered
descendingly (`Antitone σ`). -/
@[expose] def IsSVD {d : ℕ} (M U : Matrix (Fin d) (Fin d) ℝ) (σ : Fin d → ℝ)
    (V : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  U ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧ V ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧
    (∀ j, 0 ≤ σ j) ∧ Antitone σ ∧ M = U * Matrix.diagonal σ * Vᵀ

/-- Definitional expansion of `IsSVD`. -/
theorem isSVD_def {d : ℕ} (M U : Matrix (Fin d) (Fin d) ℝ) (σ : Fin d → ℝ)
    (V : Matrix (Fin d) (Fin d) ℝ) :
    IsSVD M U σ V ↔
      U ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧ V ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧
        (∀ j, 0 ≤ σ j) ∧ Antitone σ ∧ M = U * Matrix.diagonal σ * Vᵀ := Iff.rfl

private lemma fullSVD_sigmaMatrix_square {d : ℕ} (D : Matrix.FullSVD d d) :
    D.sigmaMatrix = Matrix.diagonal fun j : Fin d ↦ D.s (Fin.cast (min_self d).symm j) := by
  ext i j
  rw [Matrix.FullSVD.sigmaMatrix_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceDIte, ↓reduceIte]; rfl
  · simp [hij, show i.1 ≠ j.1 from fun hv ↦ hij (Fin.ext hv)]

/-- Every square `Matrix.FullSVD` satisfying `IsFullSVD` yields an `IsSVD` decomposition. -/
theorem isSVD_of_isFullSVD {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {D : Matrix.FullSVD d d}
    (hD : D.IsFullSVD M) :
    IsSVD M D.U (fun j ↦ D.s (Fin.cast (min_self d).symm j)) D.V := by
  rcases hD with ⟨hU, hV, hs, hanti, hM⟩
  refine ⟨hU, hV, fun j ↦ hs _, fun i j hij ↦ hanti (show Fin.cast (min_self d).symm i ≤
    Fin.cast (min_self d).symm j from hij), ?_⟩
  rwa [Matrix.FullSVD.eval_def, fullSVD_sigmaMatrix_square] at hM

/-- Every `d × d` real matrix admits a singular value decomposition satisfying `IsSVD`. -/
theorem exists_isSVD {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    ∃ (U : Matrix (Fin d) (Fin d) ℝ) (σ : Fin d → ℝ) (V : Matrix (Fin d) (Fin d) ℝ),
      IsSVD M U σ V :=
  ⟨(Matrix.canonicalFullSVD M).U,
    fun j ↦ (Matrix.canonicalFullSVD M).s (Fin.cast (min_self d).symm j),
    (Matrix.canonicalFullSVD M).V,
    isSVD_of_isFullSVD (Matrix.isFullSVD_canonicalFullSVD M)⟩

/-- For any square matrices `U` and `V`, `(U * Vᵀ).det = (U * V).det`. -/
theorem det_mul_transpose_eq_det_mul {d : ℕ} (U V : Matrix (Fin d) (Fin d) ℝ) :
    (U * Vᵀ).det = (U * V).det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]

/-- In any singular value decomposition `IsSVD M U σ V`, `(U * Vᵀ).det` is either `1` or `-1`. -/
theorem IsSVD.det_mul_transpose_eq_one_or_neg_one {d : ℕ} {M U : Matrix (Fin d) (Fin d) ℝ}
    {σ : Fin d → ℝ} {V : Matrix (Fin d) (Fin d) ℝ} (hSVD : IsSVD M U σ V) :
    (U * Vᵀ).det = 1 ∨ (U * Vᵀ).det = -1 :=
  TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup
    (Submonoid.mul_mem _ hSVD.1 (transpose_mem_orthogonal hSVD.2.1))

/-- Sign dichotomy for `(U * Vᵀ).det` in any singular value decomposition `IsSVD M U σ V`. -/
theorem IsSVD.det_mul_transpose_pos_or_neg {d : ℕ} {M U : Matrix (Fin d) (Fin d) ℝ}
    {σ : Fin d → ℝ} {V : Matrix (Fin d) (Fin d) ℝ} (hSVD : IsSVD M U σ V) :
    0 < (U * Vᵀ).det ∨ (U * Vᵀ).det < 0 := by
  rcases hSVD.det_mul_transpose_eq_one_or_neg_one with h | h <;> rw [h] <;> norm_num

private lemma trace_mul_svd_transpose {d : ℕ} {M U : Matrix (Fin d) (Fin d) ℝ} {σ : Fin d → ℝ}
    {V : Matrix (Fin d) (Fin d) ℝ} (hM : M = U * Matrix.diagonal σ * Vᵀ)
    (R : Matrix (Fin d) (Fin d) ℝ) :
    (R * Mᵀ).trace = ((Uᵀ * R * V) * Matrix.diagonal σ).trace := by
  rw [hM, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose]
  calc
    (R * (V * (Matrix.diagonal σ * Uᵀ))).trace
        = ((R * V * Matrix.diagonal σ) * Uᵀ).trace := by simp only [Matrix.mul_assoc]
    _ = (Uᵀ * (R * V * Matrix.diagonal σ)).trace := Matrix.trace_mul_comm _ _
    _ = ((Uᵀ * R * V) * Matrix.diagonal σ).trace := by simp only [Matrix.mul_assoc]

/-- Positive-determinant case of the Kabsch–Umeyama theorem: if `IsSVD M U σ V` and
`0 < (U * Vᵀ).det`, then `R = U * Vᵀ ∈ SO(d)` achieves trace `∑ j, σ j` and globally maximizes
`(R * Mᵀ).trace` over `SO(d)`. -/
theorem kabsch_umeyama_pos_det_maximizes_trace {d : ℕ} {M U : Matrix (Fin d) (Fin d) ℝ}
    {σ : Fin d → ℝ} {V : Matrix (Fin d) (Fin d) ℝ} (hSVD : IsSVD M U σ V)
    (hdet : 0 < (U * Vᵀ).det) :
    U * Vᵀ ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ ∧
      ((U * Vᵀ) * Mᵀ).trace = ∑ j : Fin d, σ j ∧
      ∀ R ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ,
        (R * Mᵀ).trace ≤ ((U * Vᵀ) * Mᵀ).trace := by
  have hSVD' := hSVD
  rcases hSVD with ⟨hU, hV, hσ, -, hM⟩
  have hUVt_orth : U * Vᵀ ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
    Submonoid.mul_mem _ hU (transpose_mem_orthogonal hV)
  have hUVt_det : (U * Vᵀ).det = 1 :=
    hSVD'.det_mul_transpose_eq_one_or_neg_one.resolve_right (by linarith)
  have hUtU : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hU
  have hVtV : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hV
  have htr_opt : ((U * Vᵀ) * Mᵀ).trace = ∑ j : Fin d, σ j := by
    rw [trace_mul_svd_transpose hM]
    have h1 : Uᵀ * (U * Vᵀ) * V = 1 := by
      calc
        Uᵀ * (U * Vᵀ) * V = (Uᵀ * U) * (Vᵀ * V) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hUtU, hVtV, Matrix.mul_one]
    rw [h1, Matrix.one_mul, Matrix.trace_diagonal]
  refine ⟨Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hUVt_orth, hUVt_det⟩, htr_opt, fun R hR ↦ ?_⟩
  have hR_orth := (Matrix.mem_specialOrthogonalGroup_iff.mp hR).1
  have hW_orth : Uᵀ * R * V ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ (transpose_mem_orthogonal hU) hR_orth) hV
  rw [htr_opt, trace_mul_svd_transpose hM]
  exact trace_mul_diagonal_le_sum hσ hW_orth

/-- Negative-determinant case of the Kabsch–Umeyama theorem: if `0 < d`, `IsSVD M U σ V`, and
`(U * Vᵀ).det < 0`, then `R = U * kabschDiag d (-1) * Vᵀ ∈ SO(d)` achieves trace
`(∑ j ≠ last, σ j) - σ last` and globally maximizes `(R * Mᵀ).trace` over `SO(d)`. -/
theorem kabsch_umeyama_neg_det_maximizes_trace {d : ℕ} (hd : 0 < d)
    {M U : Matrix (Fin d) (Fin d) ℝ} {σ : Fin d → ℝ} {V : Matrix (Fin d) (Fin d) ℝ}
    (hSVD : IsSVD M U σ V) (hdet : (U * Vᵀ).det < 0) :
    let S_tilde := Matrix.kabschDiag d (-1)
    U * S_tilde * Vᵀ ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ ∧
      ((U * S_tilde * Vᵀ) * Mᵀ).trace =
        (∑ j ∈ Finset.univ.erase ⟨d - 1, by omega⟩, σ j) - σ ⟨d - 1, by omega⟩ ∧
      ∀ R ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ,
        (R * Mᵀ).trace ≤ ((U * S_tilde * Vᵀ) * Mᵀ).trace := by
  intro S_tilde
  let last : Fin d := ⟨d - 1, by omega⟩
  have hSVD' := hSVD
  rcases hSVD with ⟨hU, hV, hσ, hanti, hM⟩
  have hUVt_det : (U * Vᵀ).det = -1 :=
    hSVD'.det_mul_transpose_eq_one_or_neg_one.resolve_left (by linarith)
  have hS_orth : S_tilde ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
    Matrix.kabschDiag_mem_orthogonalGroup (by norm_num)
  have hUSVt_orth : U * S_tilde * Vᵀ ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hU hS_orth) (transpose_mem_orthogonal hV)
  have hUSVt_det : (U * S_tilde * Vᵀ).det = 1 := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_kabschDiag hd, Matrix.det_transpose]
    have hUV : U.det * V.det = -1 := by
      simpa only [Matrix.det_mul, Matrix.det_transpose] using hUVt_det
    linarith
  have hUtU : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hU
  have hVtV : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hV
  have hlast_iff : ∀ j : Fin d, (j : ℕ) + 1 = d ↔ j = last := fun j ↦
    ⟨fun h ↦ Fin.ext (show (j : ℕ) = d - 1 by omega),
      fun h ↦ by subst h; change d - 1 + 1 = d; omega⟩
  have htr_opt :
      ((U * S_tilde * Vᵀ) * Mᵀ).trace = (∑ j ∈ Finset.univ.erase last, σ j) - σ last := by
    rw [trace_mul_svd_transpose hM]
    have hS : Uᵀ * (U * S_tilde * Vᵀ) * V = S_tilde := by
      calc
        Uᵀ * (U * S_tilde * Vᵀ) * V = (Uᵀ * U) * S_tilde * (Vᵀ * V) := by
          simp only [Matrix.mul_assoc]
        _ = S_tilde := by rw [hUtU, hVtV, Matrix.one_mul, Matrix.mul_one]
    rw [hS, show S_tilde = Matrix.kabschDiag d (-1) from rfl, Matrix.kabschDiag_def,
      Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ last), ite_eq_left ((hlast_iff last).mpr rfl)]
    have herase :
        ∑ j ∈ Finset.univ.erase last, (if (j : ℕ) + 1 = d then (-1 : ℝ) else 1) * σ j =
          ∑ j ∈ Finset.univ.erase last, σ j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [ite_eq_right (mt (hlast_iff j).mp (Finset.ne_of_mem_erase hj)), one_mul]
    rw [herase]; ring
  refine ⟨Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hUSVt_orth, hUSVt_det⟩, htr_opt, fun R hR ↦ ?_⟩
  rcases Matrix.mem_specialOrthogonalGroup_iff.mp hR with ⟨hR_orth, hR_det⟩
  let W : Matrix (Fin d) (Fin d) ℝ := Uᵀ * R * V
  have hW_orth : W ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ (transpose_mem_orthogonal hU) hR_orth) hV
  have hW_det : W.det = -1 := by
    simp only [W, Matrix.det_mul, Matrix.det_transpose, hR_det, mul_one]
    simpa only [Matrix.det_mul, Matrix.det_transpose] using hUVt_det
  have hmin : ∀ j : Fin d, σ last ≤ σ j := fun j ↦
    hanti (show j ≤ last by simp only [Fin.le_def, last]; omega)
  rw [htr_opt, trace_mul_svd_transpose hM]
  exact trace_mul_diagonal_le_sum_sub_last_of_det_neg_one hd hσ hW_orth hW_det hmin

/-- Unified Kabsch–Umeyama trace optimality theorem: for any `IsSVD M U σ V`,
`Matrix.kabschRotation U V` belongs to `SO(d)` and globally maximizes `(R * Mᵀ).trace` over all
`R ∈ SO(d)`. -/
theorem kabsch_umeyama_maximizes_trace {d : ℕ} {M U : Matrix (Fin d) (Fin d) ℝ}
    {σ : Fin d → ℝ} {V : Matrix (Fin d) (Fin d) ℝ} (hSVD : IsSVD M U σ V) :
    Matrix.kabschRotation U V ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ ∧
      ∀ R ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ,
        (R * Mᵀ).trace ≤ (Matrix.kabschRotation U V * Mᵀ).trace := by
  rcases hSVD.det_mul_transpose_pos_or_neg with hpos | hneg
  · have hpos' : 0 < (U * V).det := by rwa [← det_mul_transpose_eq_det_mul]
    have hrot : Matrix.kabschRotation U V = U * Vᵀ := by
      rw [Matrix.kabschRotation_def, Matrix.kabschSign_def, ite_eq_left hpos',
        Matrix.kabschDiag_one, Matrix.mul_one]
    rw [hrot]
    exact ⟨(kabsch_umeyama_pos_det_maximizes_trace hSVD hpos).1,
      (kabsch_umeyama_pos_det_maximizes_trace hSVD hpos).2.2⟩
  · have hd : 0 < d := by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · linarith [Matrix.det_isEmpty (A := U * Vᵀ)]
      · exact hd
    have hnotpos : ¬ 0 < (U * V).det := by rw [← det_mul_transpose_eq_det_mul]; linarith
    have hrot : Matrix.kabschRotation U V = U * Matrix.kabschDiag d (-1) * Vᵀ := by
      rw [Matrix.kabschRotation_def, Matrix.kabschSign_def, ite_eq_right hnotpos]
    rw [hrot]
    exact ⟨(kabsch_umeyama_neg_det_maximizes_trace hd hSVD hneg).1,
      (kabsch_umeyama_neg_det_maximizes_trace hd hSVD hneg).2.2⟩

/-- The Kabsch–Umeyama algorithm returning `(R, maxtrace)`, where `R ∈ SO(d)` is computed from
the canonical full SVD of `A = discrCrossCov h q₁ q₂` and `maxtrace = (R * Aᵀ).trace`. -/
@[expose] noncomputable def kabschUmeyama {d N : ℕ} (h : Fin N → ℝ)
    (q₁ q₂ : Fin N → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ × ℝ :=
  let A := discrCrossCov h q₁ q₂
  let svd := Matrix.canonicalFullSVD A
  let R := Matrix.kabschRotation svd.U svd.V
  (R, (R * Aᵀ).trace)

/-- Definitional expansion of `kabschUmeyama`. -/
theorem kabschUmeyama_def {d N : ℕ} (h : Fin N → ℝ) (q₁ q₂ : Fin N → EuclideanSpace ℝ (Fin d)) :
    kabschUmeyama h q₁ q₂ =
      (Matrix.kabschRotation (Matrix.canonicalFullSVD (discrCrossCov h q₁ q₂)).U
          (Matrix.canonicalFullSVD (discrCrossCov h q₁ q₂)).V,
        (Matrix.kabschRotation (Matrix.canonicalFullSVD (discrCrossCov h q₁ q₂)).U
            (Matrix.canonicalFullSVD (discrCrossCov h q₁ q₂)).V *
          (discrCrossCov h q₁ q₂)ᵀ).trace) := rfl

/-- The matrix output `(kabschUmeyama h q₁ q₂).1` always belongs to `SO(d)`. -/
theorem kabschUmeyama_fst_mem_specialOrthogonalGroup {d N : ℕ} (h : Fin N → ℝ)
    (q₁ q₂ : Fin N → EuclideanSpace ℝ (Fin d)) :
    (kabschUmeyama h q₁ q₂).1 ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ :=
  (kabsch_umeyama_maximizes_trace
    (isSVD_of_isFullSVD (Matrix.isFullSVD_canonicalFullSVD (discrCrossCov h q₁ q₂)))).1

/-- The scalar output `(kabschUmeyama h q₁ q₂).2` equals the optimal trace
`((kabschUmeyama h q₁ q₂).1 * (discrCrossCov h q₁ q₂)ᵀ).trace`. -/
@[simp, grind =]
theorem kabschUmeyama_snd {d N : ℕ} (h : Fin N → ℝ) (q₁ q₂ : Fin N → EuclideanSpace ℝ (Fin d)) :
    (kabschUmeyama h q₁ q₂).2 =
      ((kabschUmeyama h q₁ q₂).1 * (discrCrossCov h q₁ q₂)ᵀ).trace := rfl

/-- `(kabschUmeyama h q₁ q₂).1` globally maximizes `(R * (discrCrossCov h q₁ q₂)ᵀ).trace` over
all rotation matrices `R ∈ SO(d)`. -/
theorem kabschUmeyama_maximizes_trace {d N : ℕ} (h : Fin N → ℝ)
    (q₁ q₂ : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∀ R ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ,
      (R * (discrCrossCov h q₁ q₂)ᵀ).trace ≤
        ((kabschUmeyama h q₁ q₂).1 * (discrCrossCov h q₁ q₂)ᵀ).trace :=
  (kabsch_umeyama_maximizes_trace
    (isSVD_of_isFullSVD (Matrix.isFullSVD_canonicalFullSVD (discrCrossCov h q₁ q₂)))).2

/-- `(kabschUmeyama h q₁ q₂).1` globally minimizes `discrRotEnergy h q₁ q₂ R` over all rotation
matrices `R ∈ SO(d)`. -/
theorem kabschUmeyama_minimizes_discrRotEnergy {d N : ℕ} (h : Fin N → ℝ)
    (q₁ q₂ : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∀ R ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ,
      discrRotEnergy h q₁ q₂ (kabschUmeyama h q₁ q₂).1 ≤ discrRotEnergy h q₁ q₂ R :=
  (minimizes_discrRotEnergy_iff_maximizes_trace h q₁ q₂
    (kabschUmeyama_fst_mem_specialOrthogonalGroup h q₁ q₂)).mpr
    (kabschUmeyama_maximizes_trace h q₁ q₂)

/-- In dimension `d = 1`, the identity matrix `1` is the unique element of `SO(1)`. -/
theorem specialOrthogonalGroup_fin_one_eq_singleton_one (R : Matrix (Fin 1) (Fin 1) ℝ) :
    R ∈ Matrix.specialOrthogonalGroup (Fin 1) ℝ ↔ R = 1 := by
  refine ⟨fun hR ↦ ?_, fun h ↦ h ▸ OneMemClass.one_mem _⟩
  have hdet : R.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp hR).2
  rw [Matrix.det_fin_one] at hdet
  ext i j; fin_cases i; fin_cases j
  simpa only [Fin.zero_eta, Matrix.one_apply_eq] using hdet

/-- In dimension `d = 1`, the Kabsch–Umeyama algorithm always returns the rotation `1`. -/
@[simp, grind =]
theorem kabschUmeyama_fst_fin_one {N : ℕ} (h : Fin N → ℝ)
    (q₁ q₂ : Fin N → EuclideanSpace ℝ (Fin 1)) :
    (kabschUmeyama h q₁ q₂).1 = 1 :=
  (specialOrthogonalGroup_fin_one_eq_singleton_one _).mp
    (kabschUmeyama_fst_mem_specialOrthogonalGroup h q₁ q₂)

/-- In dimension `d = 1`, the maximum trace returned by `kabschUmeyama` is the weighted scalar
product `∑ l, h l * (q₁ l 0 * q₂ l 0)`. -/
theorem kabschUmeyama_snd_fin_one {N : ℕ} (h : Fin N → ℝ)
    (q₁ q₂ : Fin N → EuclideanSpace ℝ (Fin 1)) :
    (kabschUmeyama h q₁ q₂).2 = ∑ l : Fin N, h l * (q₁ l 0 * q₂ l 0) := by
  rw [kabschUmeyama_snd, kabschUmeyama_fst_fin_one, Matrix.one_mul, Matrix.trace_fin_one,
    Matrix.transpose_apply, discrCrossCov_apply]

/-! ### 4. Orientation-Preserving Rigid Motion Problem and Centroid Reduction -/

/-- A Euclidean rigid motion `φ(q) = R q + t` of `ℝ^d`, represented by an orthogonal matrix
`rot ∈ O(d)` and a translation vector `trans : EuclideanSpace ℝ (Fin d)`. -/
@[ext]
structure RigidMotion (d : ℕ) where
  /-- Orthogonal matrix component `R ∈ O(d)` of the rigid motion. -/
  rot : Matrix (Fin d) (Fin d) ℝ
  /-- Membership witness confirming `rot ∈ O(d)`. -/
  rot_mem : rot ∈ Matrix.orthogonalGroup (Fin d) ℝ
  /-- Translation vector `t ∈ ℝ^d` of the rigid motion. -/
  trans : EuclideanSpace ℝ (Fin d)

instance {d : ℕ} :
    CoeFun (RigidMotion d) (fun _ ↦ EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) where
  coe φ q := Matrix.toEuclideanLin φ.rot q + φ.trans

/-- Evaluation of a rigid motion `φ` at `q` as `φ.rot q + φ.trans`. -/
theorem RigidMotion.apply_eq {d : ℕ} (φ : RigidMotion d) (q : EuclideanSpace ℝ (Fin d)) :
    φ q = Matrix.toEuclideanLin φ.rot q + φ.trans := rfl

/-- Evaluation of an explicitly constructed rigid motion `⟨rot, rot_mem, trans⟩`. -/
@[simp, grind =]
theorem RigidMotion.coe_mk {d : ℕ} (rot : Matrix (Fin d) (Fin d) ℝ)
    (rot_mem : rot ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (trans q : EuclideanSpace ℝ (Fin d)) :
    (RigidMotion.mk rot rot_mem trans) q = Matrix.toEuclideanLin rot q + trans := rfl

/-- Every `RigidMotion d` preserves Euclidean distances between points. -/
theorem RigidMotion.norm_sub_map {d : ℕ} (φ : RigidMotion d) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖φ x - φ y‖ = ‖x - y‖ := by
  have hsub : φ x - φ y = Matrix.toEuclideanLin φ.rot (x - y) := by
    rw [RigidMotion.apply_eq, RigidMotion.apply_eq, add_sub_add_right_eq_sub, ← map_sub]
  rw [hsub]
  have hsq : ‖Matrix.toEuclideanLin φ.rot (x - y)‖ ^ 2 = ‖x - y‖ ^ 2 := by
    have hdot := (Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.mp φ.rot_mem)
      (x - y).ofLp (x - y).ofLp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simpa only [Real.norm_eq_abs, sq_abs, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      WithLp.ofLp_toLp, dotProduct, ← sq] using hdot
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- A rigid motion `φ` is orientation preserving if `φ.rot.det = 1`. -/
@[expose]
def RigidMotion.IsOrientationPreserving {d : ℕ} (φ : RigidMotion d) : Prop := φ.rot.det = 1

/-- Definitional expansion of `RigidMotion.IsOrientationPreserving`. -/
theorem RigidMotion.isOrientationPreserving_def {d : ℕ} (φ : RigidMotion d) :
    φ.IsOrientationPreserving ↔ φ.rot.det = 1 := Iff.rfl

/-- Characterization of orientation-preserving rigid motions via `φ.rot ∈ SO(d)`. -/
theorem RigidMotion.isOrientationPreserving_iff_mem_specialOrthogonalGroup {d : ℕ}
    (φ : RigidMotion d) :
    φ.IsOrientationPreserving ↔ φ.rot ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ := by
  rw [RigidMotion.isOrientationPreserving_def, Matrix.mem_specialOrthogonalGroup_iff]
  exact ⟨fun h ↦ ⟨φ.rot_mem, h⟩, fun h ↦ h.2⟩

/-- Top-level alias for `RigidMotion.isOrientationPreserving_iff_mem_specialOrthogonalGroup`. -/
theorem isOrientationPreserving_iff_mem_specialOrthogonalGroup {d : ℕ} (φ : RigidMotion d) :
    φ.IsOrientationPreserving ↔ φ.rot ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ :=
  φ.isOrientationPreserving_iff_mem_specialOrthogonalGroup

/-- Weighted Euclidean alignment energy `∑ l, h l * ‖q₁ l - φ (q₂ l)‖ ^ 2` of a rigid motion `φ`. -/
@[expose] noncomputable def rigidMotionEnergy {d N : ℕ} (h : Fin N → ℝ)
    (q₁ q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (φ : RigidMotion d) : ℝ :=
  ∑ l : Fin N, h l * ‖q₁ l - φ (q₂ l)‖ ^ 2

/-- Definitional expansion of `rigidMotionEnergy`. -/
theorem rigidMotionEnergy_def {d N : ℕ} (h : Fin N → ℝ)
    (q₁ q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (φ : RigidMotion d) :
    rigidMotionEnergy h q₁ q₂ φ = ∑ l : Fin N, h l * ‖q₁ l - φ (q₂ l)‖ ^ 2 := rfl

/-- When the translation component is zero, `rigidMotionEnergy` reduces to `discrRotEnergy`. -/
@[simp, grind =]
theorem rigidMotionEnergy_zero_trans {d N : ℕ} (h : Fin N → ℝ)
    (q₁ q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (R : Matrix (Fin d) (Fin d) ℝ)
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    rigidMotionEnergy h q₁ q₂ ⟨R, hR, 0⟩ = discrRotEnergy h q₁ q₂ R := by
  simp [rigidMotionEnergy_def, discrRotEnergy_def]

/-- Weighted centroid `∑ l, h l • q l` of a finite family of points in `ℝ^d`. -/
@[expose] noncomputable def weightedCentroid {d N : ℕ} (h : Fin N → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ l : Fin N, h l • q l

/-- Definitional expansion of `weightedCentroid`. -/
theorem weightedCentroid_def {d N : ℕ} (h : Fin N → ℝ) (q : Fin N → EuclideanSpace ℝ (Fin d)) :
    weightedCentroid h q = ∑ l : Fin N, h l • q l := rfl

/-- Coordinatewise evaluation of `weightedCentroid`. -/
@[simp, grind =]
theorem weightedCentroid_apply {d N : ℕ} (h : Fin N → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    weightedCentroid h q k = ∑ l : Fin N, h l * q l k := by
  simp [weightedCentroid_def]

/-- Re-centered rigid motion `τ(q) = φ(q) - φ(q̄₂) + q̄₁`, retaining `φ.rot` while shifting the
translation so that `q̄₂` maps to `q̄₁`. -/
@[expose] noncomputable def recenterRigidMotion {d : ℕ} (φ : RigidMotion d)
    (qBar₁ qBar₂ : EuclideanSpace ℝ (Fin d)) : RigidMotion d where
  rot := φ.rot
  rot_mem := by exact φ.rot_mem
  trans := φ.trans - φ qBar₂ + qBar₁

/-- Definitional expansion of `recenterRigidMotion`. -/
theorem recenterRigidMotion_def {d : ℕ} (φ : RigidMotion d)
    (qBar₁ qBar₂ : EuclideanSpace ℝ (Fin d)) :
    recenterRigidMotion φ qBar₁ qBar₂ = ⟨φ.rot, φ.rot_mem, φ.trans - φ qBar₂ + qBar₁⟩ := rfl

/-- Re-centering preserves the orthogonal linear part `rot`. -/
@[simp, grind =]
theorem recenterRigidMotion_rot {d : ℕ} (φ : RigidMotion d)
    (qBar₁ qBar₂ : EuclideanSpace ℝ (Fin d)) :
    (recenterRigidMotion φ qBar₁ qBar₂).rot = φ.rot := rfl

/-- Pointwise formula `(recenterRigidMotion φ qBar₁ qBar₂) q = φ q - φ qBar₂ + qBar₁`. -/
@[grind =]
theorem recenterRigidMotion_apply {d : ℕ} (φ : RigidMotion d)
    (qBar₁ qBar₂ q : EuclideanSpace ℝ (Fin d)) :
    recenterRigidMotion φ qBar₁ qBar₂ q = φ q - φ qBar₂ + qBar₁ := by
  ext k
  simp only [recenterRigidMotion_def, RigidMotion.apply_eq, PiLp.add_apply, PiLp.sub_apply]
  ring

/-- Pointwise formula expressing `recenterRigidMotion` directly in terms of `φ.rot`:
`τ(q) = R q - R qBar₂ + qBar₁`. -/
theorem recenterRigidMotion_eq_rot_sub {d : ℕ} (φ : RigidMotion d)
    (qBar₁ qBar₂ q : EuclideanSpace ℝ (Fin d)) :
    recenterRigidMotion φ qBar₁ qBar₂ q =
      Matrix.toEuclideanLin φ.rot q - Matrix.toEuclideanLin φ.rot qBar₂ + qBar₁ := by
  ext k
  simp only [recenterRigidMotion_apply, RigidMotion.apply_eq, PiLp.add_apply, PiLp.sub_apply]
  ring

/-- Re-centering preserves orientation-preservation. -/
@[simp, grind =]
theorem recenterRigidMotion_isOrientationPreserving_iff {d : ℕ} (φ : RigidMotion d)
    (qBar₁ qBar₂ : EuclideanSpace ℝ (Fin d)) :
    (recenterRigidMotion φ qBar₁ qBar₂).IsOrientationPreserving ↔ φ.IsOrientationPreserving :=
  Iff.rfl

/-- Exact centroid variance-bias identity: when `∑ l, h l = 1`, re-centering any rigid motion `φ`
to map `weightedCentroid h q₂` to `weightedCentroid h q₁` reduces `rigidMotionEnergy` by the exact
squared centroid discrepancy `‖φ (weightedCentroid h q₂) - weightedCentroid h q₁‖ ^ 2`. -/
theorem rigidMotionEnergy_sub_recenterRigidMotion {d N : ℕ} {h : Fin N → ℝ}
    (hh : ∑ l : Fin N, h l = 1) (q₁ q₂ : Fin N → EuclideanSpace ℝ (Fin d))
    (φ : RigidMotion d) :
    rigidMotionEnergy h q₁ q₂ φ -
        rigidMotionEnergy h q₁ q₂
          (recenterRigidMotion φ (weightedCentroid h q₁) (weightedCentroid h q₂)) =
      ‖φ (weightedCentroid h q₂) - weightedCentroid h q₁‖ ^ 2 := by
  let qBar₁ := weightedCentroid h q₁
  let qBar₂ := weightedCentroid h q₂
  let τ := recenterRigidMotion φ qBar₁ qBar₂
  let δ := φ qBar₂ - qBar₁
  let u : Fin N → EuclideanSpace ℝ (Fin d) := fun l ↦ q₁ l - τ (q₂ l)
  have hdiff_l : ∀ l : Fin N, q₁ l - φ (q₂ l) = u l - δ := fun l ↦ by
    ext k
    simp only [u, τ, δ, recenterRigidMotion_apply, PiLp.add_apply, PiLp.sub_apply]
    ring
  have hpoint : ∀ l : Fin N,
      h l * ‖q₁ l - φ (q₂ l)‖ ^ 2 - h l * ‖q₁ l - τ (q₂ l)‖ ^ 2 =
        -2 * inner ℝ (h l • u l) δ + h l * ‖δ‖ ^ 2 := fun l ↦ by
    rw [hdiff_l l, show q₁ l - τ (q₂ l) = u l from rfl, norm_sub_sq_real, inner_smul_left,
      RCLike.conj_to_real]
    ring
  have hu_sum : ∑ l : Fin N, h l • u l = 0 := by
    have hu_eq : ∀ l : Fin N, h l • u l =
        (h l • q₁ l - h l • qBar₁) - Matrix.toEuclideanLin φ.rot (h l • q₂ l - h l • qBar₂) := by
      intro l
      have hτl := recenterRigidMotion_eq_rot_sub φ qBar₁ qBar₂ (q₂ l)
      ext k
      simp only [u, τ, hτl, map_sub, map_smul, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul]
      ring
    rw [Finset.sum_congr rfl fun l _ ↦ hu_eq l, Finset.sum_sub_distrib, ← map_sum]
    have hc : ∀ q : Fin N → EuclideanSpace ℝ (Fin d),
        ∑ l : Fin N, (h l • q l - h l • weightedCentroid h q) = 0 := fun q ↦ by
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hh, one_smul]
      exact sub_self (weightedCentroid h q)
    rw [hc q₁, hc q₂, map_zero, sub_zero]
  calc
    rigidMotionEnergy h q₁ q₂ φ - rigidMotionEnergy h q₁ q₂ τ
        = ∑ l : Fin N, (h l * ‖q₁ l - φ (q₂ l)‖ ^ 2 - h l * ‖q₁ l - τ (q₂ l)‖ ^ 2) := by
          rw [rigidMotionEnergy_def, rigidMotionEnergy_def, ← Finset.sum_sub_distrib]
    _ = ∑ l : Fin N, (-2 * inner ℝ (h l • u l) δ + h l * ‖δ‖ ^ 2) :=
          Finset.sum_congr rfl fun l _ ↦ hpoint l
    _ = -2 * inner ℝ (∑ l : Fin N, h l • u l) δ + (∑ l : Fin N, h l) * ‖δ‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner, ← Finset.sum_mul]
    _ = ‖δ‖ ^ 2 := by rw [hu_sum, inner_zero_left, hh]; ring

/-- If `∑ l, h l = 1` and a rigid motion `φ` does not map `weightedCentroid h q₂` to
`weightedCentroid h q₁`, then the re-centered rigid motion `τ` maps `weightedCentroid h q₂` to
`weightedCentroid h q₁`, strictly lowers `rigidMotionEnergy`, and preserves orientation whenever
`φ` does. -/
theorem recenterRigidMotion_strict_decrease {d N : ℕ} {h : Fin N → ℝ}
    (hh : ∑ l : Fin N, h l = 1) (q₁ q₂ : Fin N → EuclideanSpace ℝ (Fin d))
    (φ : RigidMotion d) (hne : φ (weightedCentroid h q₂) ≠ weightedCentroid h q₁) :
    let τ := recenterRigidMotion φ (weightedCentroid h q₁) (weightedCentroid h q₂)
    τ (weightedCentroid h q₂) = weightedCentroid h q₁ ∧
      rigidMotionEnergy h q₁ q₂ τ < rigidMotionEnergy h q₁ q₂ φ ∧
      (φ.IsOrientationPreserving → τ.IsOrientationPreserving) := by
  intro τ
  have hτ : τ (weightedCentroid h q₂) = weightedCentroid h q₁ := by
    change recenterRigidMotion φ (weightedCentroid h q₁) (weightedCentroid h q₂)
      (weightedCentroid h q₂) = weightedCentroid h q₁
    rw [recenterRigidMotion_apply, sub_self, zero_add]
  refine ⟨hτ, ?_, fun hop ↦ hop⟩
  have hpos : 0 < ‖φ (weightedCentroid h q₂) - weightedCentroid h q₁‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  linarith [rigidMotionEnergy_sub_recenterRigidMotion hh q₁ q₂ φ]

/-- Any global minimizer of `rigidMotionEnergy` over all `RigidMotion d` (with `∑ l, h l = 1`)
necessarily maps `weightedCentroid h q₂` to `weightedCentroid h q₁`. -/
theorem map_weightedCentroid_eq_of_minimizes_rigidMotionEnergy {d N : ℕ} {h : Fin N → ℝ}
    (hh : ∑ l : Fin N, h l = 1) {q₁ q₂ : Fin N → EuclideanSpace ℝ (Fin d)} {φ : RigidMotion d}
    (hmin : ∀ ψ : RigidMotion d, rigidMotionEnergy h q₁ q₂ φ ≤ rigidMotionEnergy h q₁ q₂ ψ) :
    φ (weightedCentroid h q₂) = weightedCentroid h q₁ := by
  by_contra hne
  linarith [(recenterRigidMotion_strict_decrease hh q₁ q₂ φ hne).2.1,
    hmin (recenterRigidMotion φ (weightedCentroid h q₁) (weightedCentroid h q₂))]

/-- Any minimizer of `rigidMotionEnergy` among orientation-preserving rigid motions (with
`∑ l, h l = 1`) necessarily maps `weightedCentroid h q₂` to `weightedCentroid h q₁`. -/
theorem map_weightedCentroid_eq_of_minimizes_orientationPreserving {d N : ℕ} {h : Fin N → ℝ}
    (hh : ∑ l : Fin N, h l = 1) {q₁ q₂ : Fin N → EuclideanSpace ℝ (Fin d)}
    {φ : RigidMotion d} (hφ : φ.IsOrientationPreserving)
    (hmin : ∀ ψ : RigidMotion d, ψ.IsOrientationPreserving →
      rigidMotionEnergy h q₁ q₂ φ ≤ rigidMotionEnergy h q₁ q₂ ψ) :
    φ (weightedCentroid h q₂) = weightedCentroid h q₁ := by
  by_contra hne
  have h := recenterRigidMotion_strict_decrease hh q₁ q₂ φ hne
  linarith [h.2.1, hmin _ (h.2.2 hφ)]

/-- Centered sample sequence `p^l = q^l - weightedCentroid h q`. -/
@[expose] noncomputable def centeredSamples {d N : ℕ} (h : Fin N → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin d)) (l : Fin N) : EuclideanSpace ℝ (Fin d) :=
  q l - weightedCentroid h q

/-- Definitional expansion of `centeredSamples`. -/
theorem centeredSamples_def {d N : ℕ} (h : Fin N → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin d)) (l : Fin N) :
    centeredSamples h q l = q l - weightedCentroid h q := rfl

/-- Coordinatewise evaluation of `centeredSamples`. -/
@[simp, grind =]
theorem centeredSamples_apply {d N : ℕ} (h : Fin N → ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin d)) (l : Fin N) (k : Fin d) :
    centeredSamples h q l k = q l k - weightedCentroid h q k := rfl

/-- When `∑ l, h l = 1`, the weighted centroid of `centeredSamples h q` is zero. -/
theorem weightedCentroid_centeredSamples_eq_zero {d N : ℕ} {h : Fin N → ℝ}
    (hh : ∑ l : Fin N, h l = 1) (q : Fin N → EuclideanSpace ℝ (Fin d)) :
    weightedCentroid h (centeredSamples h q) = 0 := by
  simp only [weightedCentroid_def, centeredSamples_def, smul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_smul, hh, one_smul, sub_self]

/-- For any orthogonal matrix `R ∈ O(d)` and centroid-matching translation `t = q̄₁ - R q̄₂`,
`rigidMotionEnergy` equals `discrRotEnergy` on the centered sequences. -/
theorem rigidMotionEnergy_centroid_trans_eq_discrRotEnergy_centered {d N : ℕ} (h : Fin N → ℝ)
    (q₁ q₂ : Fin N → EuclideanSpace ℝ (Fin d)) {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    rigidMotionEnergy h q₁ q₂
        ⟨R, hR, weightedCentroid h q₁ - Matrix.toEuclideanLin R (weightedCentroid h q₂)⟩ =
      discrRotEnergy h (centeredSamples h q₁) (centeredSamples h q₂) R := by
  rw [rigidMotionEnergy_def, discrRotEnergy_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hvec :
      q₁ l - (RigidMotion.mk R hR
          (weightedCentroid h q₁ - Matrix.toEuclideanLin R (weightedCentroid h q₂))) (q₂ l) =
        centeredSamples h q₁ l - Matrix.toEuclideanLin R (centeredSamples h q₂ l) := by
    ext k
    simp only [centeredSamples_def, map_sub, PiLp.add_apply, PiLp.sub_apply]
    ring
  rw [hvec]

/-- Reduction of the orientation-preserving rigid-motion alignment problem to centered rotational
alignment: if `∑ l, h l = 1` and `R_hat ∈ SO(d)` minimizes `discrRotEnergy` on the centered
sequences `p₁ = centeredSamples h q₁` and `p₂ = centeredSamples h q₂` over `SO(d)`, then
`φ_hat(q) = R_hat q + (q̄₁ - R_hat q̄₂)` is orientation preserving and globally minimizes
`rigidMotionEnergy h q₁ q₂` over all orientation-preserving rigid motions of `ℝ^d`. -/
theorem minimizes_rigidMotionEnergy_of_minimizes_centered_rot {d N : ℕ} {h : Fin N → ℝ}
    (hh : ∑ l : Fin N, h l = 1) (q₁ q₂ : Fin N → EuclideanSpace ℝ (Fin d))
    {R_hat : Matrix (Fin d) (Fin d) ℝ} (hR_hat : R_hat ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (hmin : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ,
      discrRotEnergy h (centeredSamples h q₁) (centeredSamples h q₂) R_hat ≤
        discrRotEnergy h (centeredSamples h q₁) (centeredSamples h q₂) R) :
    let t_hat := weightedCentroid h q₁ - Matrix.toEuclideanLin R_hat (weightedCentroid h q₂)
    let φ_hat : RigidMotion d :=
      ⟨R_hat, (Matrix.mem_specialOrthogonalGroup_iff.mp hR_hat).1, t_hat⟩
    φ_hat.IsOrientationPreserving ∧
      ∀ φ : RigidMotion d, φ.IsOrientationPreserving →
        rigidMotionEnergy h q₁ q₂ φ_hat ≤ rigidMotionEnergy h q₁ q₂ φ := by
  intro t_hat φ_hat
  refine ⟨(Matrix.mem_specialOrthogonalGroup_iff.mp hR_hat).2, fun φ hφ_op ↦ ?_⟩
  have hφ_so := φ.isOrientationPreserving_iff_mem_specialOrthogonalGroup.mp hφ_op
  let τ := recenterRigidMotion φ (weightedCentroid h q₁) (weightedCentroid h q₂)
  have hτ_eq : τ = ⟨φ.rot, φ.rot_mem,
      weightedCentroid h q₁ - Matrix.toEuclideanLin φ.rot (weightedCentroid h q₂)⟩ := by
    ext k
    · rfl
    · simp only [τ, recenterRigidMotion_def, RigidMotion.apply_eq, PiLp.add_apply, PiLp.sub_apply]
      ring
  have hE_hat := rigidMotionEnergy_centroid_trans_eq_discrRotEnergy_centered h q₁ q₂
    (Matrix.mem_specialOrthogonalGroup_iff.mp hR_hat).1
  have hE_τ : rigidMotionEnergy h q₁ q₂ τ =
      discrRotEnergy h (centeredSamples h q₁) (centeredSamples h q₂) φ.rot := by
    rw [hτ_eq]
    exact rigidMotionEnergy_centroid_trans_eq_discrRotEnergy_centered h q₁ q₂ φ.rot_mem
  have hnorm_nonneg : 0 ≤ ‖φ (weightedCentroid h q₂) - weightedCentroid h q₁‖ ^ 2 := sq_nonneg _
  linarith [hmin φ.rot hφ_so, rigidMotionEnergy_sub_recenterRigidMotion hh q₁ q₂ φ]

/-- Orientation-preserving rigid motion computed by centering `q₁` and `q₂`, running the
Kabsch–Umeyama algorithm on the centered sequences, and setting `t_hat = q̄₁ - R_hat q̄₂`. -/
@[expose] noncomputable def kabschUmeyamaRigidMotion {d N : ℕ} (h : Fin N → ℝ)
    (q₁ q₂ : Fin N → EuclideanSpace ℝ (Fin d)) : RigidMotion d :=
  let R_hat := (kabschUmeyama h (centeredSamples h q₁) (centeredSamples h q₂)).1
  have hSO := kabschUmeyama_fst_mem_specialOrthogonalGroup h
    (centeredSamples h q₁) (centeredSamples h q₂)
  ⟨R_hat, by exact (Matrix.mem_specialOrthogonalGroup_iff.mp hSO).1,
    weightedCentroid h q₁ - Matrix.toEuclideanLin R_hat (weightedCentroid h q₂)⟩

/-- `kabschUmeyamaRigidMotion h q₁ q₂` is always orientation preserving. -/
theorem kabschUmeyamaRigidMotion_isOrientationPreserving {d N : ℕ} (h : Fin N → ℝ)
    (q₁ q₂ : Fin N → EuclideanSpace ℝ (Fin d)) :
    (kabschUmeyamaRigidMotion h q₁ q₂).IsOrientationPreserving :=
  (Matrix.mem_specialOrthogonalGroup_iff.mp
    (kabschUmeyama_fst_mem_specialOrthogonalGroup h
      (centeredSamples h q₁) (centeredSamples h q₂))).2

/-- When `∑ l, h l = 1`, `kabschUmeyamaRigidMotion h q₁ q₂` globally minimizes
`rigidMotionEnergy h q₁ q₂` over all orientation-preserving rigid motions of `ℝ^d`. -/
theorem kabschUmeyamaRigidMotion_minimizes_rigidMotionEnergy {d N : ℕ} {h : Fin N → ℝ}
    (hh : ∑ l : Fin N, h l = 1) (q₁ q₂ : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∀ φ : RigidMotion d, φ.IsOrientationPreserving →
      rigidMotionEnergy h q₁ q₂ (kabschUmeyamaRigidMotion h q₁ q₂) ≤
        rigidMotionEnergy h q₁ q₂ φ :=
  (minimizes_rigidMotionEnergy_of_minimizes_centered_rot hh q₁ q₂
    (kabschUmeyama_fst_mem_specialOrthogonalGroup h (centeredSamples h q₁) (centeredSamples h q₂))
    (kabschUmeyama_minimizes_discrRotEnergy h (centeredSamples h q₁) (centeredSamples h q₂))).2

/-! ### 5. Non-Degenerate Intended-Domain Witness in `ℝ³` -/

/-- Concrete `3`-point sampled curve witness in `ℝ³` on the partition `t = ![0, 1/2, 1]`,
simultaneously inhabiting `kuTrapezoidalWeights`, `kabschUmeyama`, `recenterRigidMotion`, and
`kabschUmeyamaRigidMotion` with zero optimal alignment residual against a rotated-and-translated
copy in `SO(3) ⋉ ℝ³`. -/
theorem kabschUmeyamaRigidMotion_witness_fin_three :
    let t : Fin 3 → ℝ := ![0, (1 / 2 : ℝ), 1]
    let h : Fin 3 → ℝ := kuTrapezoidalWeights (M := 1) t
    let q₂ : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
      ![WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0], WithLp.toLp 2 ![0, 0, 1]]
    let R₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![(0 : ℝ), -1, 0], ![1, 0, 0], ![0, 0, 1]]
    let shift : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, -1, 3]
    let q₁ : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun l ↦ Matrix.toEuclideanLin R₀ (q₂ l) + shift
    (∀ l, 0 < h l) ∧ (∑ l, h l = 1) ∧ R₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      rigidMotionEnergy h q₁ q₂ (kabschUmeyamaRigidMotion h q₁ q₂) = 0 := by
  intro t h q₂ R₀ shift q₁
  have ht_mono : StrictMono t := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [t] at hij ⊢ ; norm_num
  have hh_pos : ∀ l, 0 < h l := kuTrapezoidalWeights_pos ht_mono
  have hh_sum : ∑ l, h l = 1 :=
    sum_kuTrapezoidalWeights_eq_one (by simp [t]) (by simp [t, Fin.last])
  have hR₀_orth : R₀ ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [R₀, Matrix.mul_apply, Fin.sum_univ_three]
  have hR₀_det : R₀.det = 1 := by simp [R₀, Matrix.det_fin_three]
  let φ₀ : RigidMotion 3 := ⟨R₀, hR₀_orth, shift⟩
  have hE₀ : rigidMotionEnergy h q₁ q₂ φ₀ = 0 := by
    rw [rigidMotionEnergy_def]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [show q₁ l - φ₀ (q₂ l) = 0 from sub_self _, norm_zero]; ring
  have hle := kabschUmeyamaRigidMotion_minimizes_rigidMotionEnergy hh_sum q₁ q₂ φ₀ hR₀_det
  have hnonneg : 0 ≤ rigidMotionEnergy h q₁ q₂ (kabschUmeyamaRigidMotion h q₁ q₂) :=
    Finset.sum_nonneg fun l _ ↦ mul_nonneg (le_of_lt (hh_pos l)) (sq_nonneg _)
  exact ⟨hh_pos, hh_sum, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hR₀_orth, hR₀_det⟩,
    le_antisymm (hle.trans_eq hE₀) hnonneg⟩

end Papers.arxiv_2409_19380
