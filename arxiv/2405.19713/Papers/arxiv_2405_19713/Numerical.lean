module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongbiao Wang, JungHo Lee, Lek-Heng Lim,
   "Summing divergent matrix series", arXiv:2405.19713v2, https://arxiv.org/abs/2405.19713v2,
   journal DOI: https://doi.org/10.1007/s00211-025-01493-4. Original preprint copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19713.Defs
public import Papers.arxiv_2405_19713.PowerSeries
public import PaperLib.Analysis.EquiangularTightFrame.Basic

/-!
# Numerical Matrix Summation and Floating-Point Error Analysis

Formalization of Section 6 (repaired Hadamard bounds, floating-point arithmetic model, recursive
summation, Algorithm 1 block summation, Algorithm 2 Kahan compensated summation, Algorithm 3 mixed
block summation, and repaired Corollary 6.1) of Rongbiao Wang, JungHo Lee, and Lek-Heng Lim,
*Summing divergent matrix series* (`arXiv:2405.19713v2`, Numerische Mathematik, 2025), under
standard Lean axioms. Also publicly re-exports `Papers.arxiv_2405_19713.PowerSeries` (Section 7
and Sections 8.4 and 8.6 algebraic identities).

## Main declarations

* **Hadamard product and Frobenius/spectral norm bounds**: `l2OpNorm_le_frobeniusNorm`,
  `frobeniusNorm_le_sqrt_card_mul_l2OpNorm`, `frobeniusNorm_hadamard_le`, `l2OpNorm_hadamard_le`,
  `frobeniusNorm_hadamard_le_maxNorm`, `l2OpNorm_hadamard_le_maxNorm` (using `maxEntryNorm` and
  `frobeniusNorm` from `Papers.arxiv_2405_19713.Defs`).
* **Floating-point arithmetic, stopping-criterion example, and recursive summation**:
  `exists_nonExact_floatArith`, `naiveStopSum_padded_zero_eq_zero`, `naiveStopSum_geom_approx`,
  `recursiveScalarSum`, `recursiveMatSum`, `recursiveScalarSum_backward_error`,
  `recursiveMatSum_backward_error`, `recursiveMatSum_frobenius_error_le`,
  `recursiveMatSum_l2OpNorm_error_le` (using `FloatArith`, `exactFloatArith`,
  `roundedFloatArith`, `naiveStopLoop`, and `naiveStopSum` from `Papers.arxiv_2405_19713.Defs`).
* **Algorithm 1 (block summation)**: `blockScalarSum`, `blockMatSum`,
  `blockMatSum_backward_error`, `blockMatSum_frobenius_error_le`, `blockMatSum_l2OpNorm_error_le`,
  `optimal_blockSize_am_gm`.
* **Algorithm 2 (Kahan compensated summation)**: `kahanStep`, `kahanScalarState`,
  `kahanScalarSum`, `kahanMatSum`, `kahanScalarSum_error_le`,
  `kahanMatSum_frobenius_error_le`, `kahanMatSum_l2OpNorm_error_le`.
* **Algorithm 3 (mixed block summation) and Corollary 6.1**: `mixedBlockMatSum`,
  `mixedBlockMatSum_eq_blockMatSum`, `mixedBlockMatSum_backward_error`,
  `mixedBlockMatSum_frobenius_error_le`, `mixedBlockMatSum_l2OpNorm_error_le`.

## Source correspondence

Corresponds to Section 5 (floating-point model, `arXiv.tex:1059–1062`, defined in
`Papers.arxiv_2405_19713.Defs`) and Section 6 (stopping-criterion failure example
`arXiv.tex:1076–1089`, Eqs. (6.1)–(6.5), Algorithms 1–3, Corollary 6.1) of
`arXiv.tex`; shared norm definitions (`maxEntryNorm`,
`frobeniusNorm`) and floating-point/stopping definitions (`FloatArith`, `exactFloatArith`,
`roundedFloatArith`, `naiveStopLoop`, `naiveStopSum`) live in `Papers.arxiv_2405_19713.Defs`.

## Formalization notes

See `Papers/arxiv_2405_19713/README.md` (`## Formalization Notes`) for the Frobenius and
`√d`-spectral repairs of Equation (6.4) and Corollary 6.1, and the repaired
`(3 u + 20 (n + 1) u^2)` bound for Equation (6.5) under the floating-point model of Section 5.
-/

public section

namespace Papers.arxiv_2405_19713

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

/-! ### Section 6.0: Matrix Norm Bridges and Hadamard Product Bounds -/

section MatrixNormBounds

/-- The spectral (`L2Operator`) norm is bounded above by the Frobenius norm. -/
theorem l2OpNorm_le_frobeniusNorm {m n 𝕜 : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [RCLike 𝕜] (A : Matrix m n 𝕜) :
    ‖A‖ ≤ frobeniusNorm A := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (frobeniusNorm_nonneg A) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (frobeniusNorm_nonneg A) (norm_nonneg x))).mp ?_
  rw [mul_pow, frobeniusNorm_sq]
  have hx : ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A x :
      EuclideanSpace 𝕜 m) = (EuclideanSpace.equiv m 𝕜).symm (A *ᵥ x.ofLp) := rfl
  rw [hx, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let rowVec : EuclideanSpace 𝕜 n := WithLp.toLp 2 fun j ↦ star (A i j)
  have hinner : ⟪rowVec, x⟫_𝕜 = ∑ j : n, A i j * x.ofLp j := by
    simp only [PiLp.inner_apply, RCLike.inner_apply', starRingEnd_apply, star_star, rowVec]
  have hrow : ((EuclideanSpace.equiv m 𝕜).symm (A *ᵥ x.ofLp)).ofLp i =
      ∑ j : n, A i j * x.ofLp j := by
    simp [Matrix.mulVec, dotProduct]
  have hsq : ‖((EuclideanSpace.equiv m 𝕜).symm (A *ᵥ x.ofLp)).ofLp i‖ ^ 2 ≤
      (‖rowVec‖ * ‖x‖) ^ 2 := by
    rw [hrow]
    have h1 : ‖∑ j : n, A i j * x.ofLp j‖ ≤ ‖rowVec‖ * ‖x‖ := by
      rw [← hinner]
      exact norm_inner_le_norm rowVec x
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hrow_sq : ‖rowVec‖ ^ 2 = ∑ j : n, ‖A i j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [rowVec]
  simpa only [mul_pow, hrow_sq] using hsq

/-- The Frobenius norm is bounded by `√|n|` times the spectral (`L2Operator`) norm. -/
theorem frobeniusNorm_le_sqrt_card_mul_l2OpNorm {m n 𝕜 : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [RCLike 𝕜] (A : Matrix m n 𝕜) :
    frobeniusNorm A ≤ Real.sqrt (Fintype.card n : ℝ) * ‖A‖ := by
  refine (sq_le_sq₀ (frobeniusNorm_nonneg A)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg A))).mp ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), frobeniusNorm_sq, Finset.sum_comm]
  calc
    ∑ j : n, ∑ i : m, ‖A i j‖ ^ 2
        ≤ ∑ _j : n, ‖A‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          let ej : EuclideanSpace 𝕜 n := PiLp.single 2 j (1 : 𝕜)
          have heq : ∑ i : m, ‖A i j‖ ^ 2 =
              ‖(EuclideanSpace.equiv m 𝕜).symm (A *ᵥ ej.ofLp)‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [ej, Matrix.mulVec_single]
          rw [heq]
          have hle := A.l2_opNorm_mulVec ej
          simpa [ej, PiLp.norm_single] using pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = (Fintype.card n : ℝ) * ‖A‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Sharp Frobenius norm bound for the Hadamard product (repaired Eq. (6.4)):
`‖A ⊙ B‖_F ≤ ‖A‖_F * max_{i,j} ‖B i j‖`. -/
theorem frobeniusNorm_hadamard_le {m n 𝕜 : Type*} [Fintype m] [Fintype n] [RCLike 𝕜]
    (A B : Matrix m n 𝕜) :
    frobeniusNorm (A ⊙ B) ≤ frobeniusNorm A * maxEntryNorm B := by
  refine (sq_le_sq₀ (frobeniusNorm_nonneg _)
    (mul_nonneg (frobeniusNorm_nonneg A) (maxEntryNorm_nonneg B))).mp ?_
  rw [mul_pow, frobeniusNorm_sq, frobeniusNorm_sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [Matrix.hadamard_apply, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le_maxEntryNorm B i j) 2) (sq_nonneg _)

/-- Sharp spectral (`L2Operator`) norm bound for the Hadamard product (repaired Eq. (6.4)):
`‖A ⊙ B‖_2 ≤ √d * ‖A‖_2 * max_{i,j} ‖B i j‖`. -/
theorem l2OpNorm_hadamard_le {d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A B : Matrix (Fin d) (Fin d) 𝕜) :
    ‖A ⊙ B‖ ≤ Real.sqrt d * ‖A‖ * maxEntryNorm B := by
  calc
    ‖A ⊙ B‖ ≤ frobeniusNorm (A ⊙ B) := l2OpNorm_le_frobeniusNorm (A ⊙ B)
    _ ≤ frobeniusNorm A * maxEntryNorm B := frobeniusNorm_hadamard_le A B
    _ ≤ (Real.sqrt d * ‖A‖) * maxEntryNorm B := by
        refine mul_le_mul_of_nonneg_right ?_ (maxEntryNorm_nonneg B)
        simpa only [Fintype.card_fin] using frobeniusNorm_le_sqrt_card_mul_l2OpNorm A
    _ = Real.sqrt d * ‖A‖ * maxEntryNorm B := rfl

/-- Real-matrix Frobenius norm bound for the Hadamard product stated directly with canonical
`Matrix.maxNorm`. -/
theorem frobeniusNorm_hadamard_le_maxNorm {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) :
    frobeniusNorm (A ⊙ B) ≤ frobeniusNorm A * Matrix.maxNorm B := by
  rw [← maxEntryNorm_eq_maxNorm]
  exact frobeniusNorm_hadamard_le A B

/-- Real-matrix spectral (`L2Operator`) norm bound for the Hadamard product stated directly with
canonical `Matrix.maxNorm`. -/
theorem l2OpNorm_hadamard_le_maxNorm {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    ‖A ⊙ B‖ ≤ Real.sqrt d * ‖A‖ * Matrix.maxNorm B := by
  rw [← maxEntryNorm_eq_maxNorm]
  exact l2OpNorm_hadamard_le A B

end MatrixNormBounds

/-! ### Section 6: Standard Floating-Point Model, Stopping Criterion, and Summation Algorithms -/

section FloatingPointSummation

/-- Non-vacuity witness for `FloatArith u`: whenever `u > 0`, worst-case directed rounding
(matching `roundedFloatArith u hu.le`) exhibits non-exact addition and subtraction. -/
theorem exists_nonExact_floatArith {u : ℝ} (hu : 0 < u) :
    ∃ fl : FloatArith u, fl.flAdd 1 1 ≠ 2 ∧ fl.flSub 2 1 ≠ 1 := by
  let fl : FloatArith u :=
    { flAdd := fun a b ↦ (a + b) * (1 + u)
      flSub := fun a b ↦ (a - b) * (1 - u)
      u_nonneg := hu.le
      flAdd_spec := fun a b ↦ ⟨u, by rw [abs_of_nonneg hu.le], rfl⟩
      flSub_spec := fun a b ↦ ⟨-u, by rw [abs_neg, abs_of_nonneg hu.le], by ring⟩ }
  refine ⟨fl, ?_, ?_⟩
  · change ((1 : ℝ) + 1) * (1 + u) ≠ 2
    linarith
  · change ((2 : ℝ) - 1) * (1 - u) ≠ 1
    linarith

/-- Prepending a single zero term `b_0 = 0` to any series causes naive `|a_k| < ε` termination
(`arXiv.tex:1076–1087`) to halt at `k = 0` and return `0`. -/
theorem naiveStopSum_padded_zero_eq_zero {u : ℝ} (fl : FloatArith u) (a : ℕ → ℝ)
    {ε : ℝ} (hε : 0 < ε) (maxSteps : ℕ) :
    naiveStopSum fl (fun k ↦ if k = 0 then 0 else a (k - 1)) ε maxSteps = 0 := by
  rw [naiveStopSum_def]
  cases maxSteps with
  | zero => simp [naiveStopLoop_zero]
  | succ m =>
    rw [naiveStopLoop_succ]
    simp [hε]

private lemma abs_mul_one_add_sub_one_le {u p δ : ℝ} (hu : 0 ≤ u) {k : ℕ}
    (hp : |p - 1| ≤ (1 + u) ^ k - 1) (hδ : |δ| ≤ u) :
    |p * (1 + δ) - 1| ≤ (1 + u) ^ (k + 1) - 1 := by
  have hrew : p * (1 + δ) - 1 = (p - 1) * (1 + δ) + δ := by ring
  have h1δ : |1 + δ| ≤ 1 + u := (abs_add_le 1 δ).trans (by
    rw [abs_one]
    exact add_le_add_right hδ 1)
  rw [hrew]
  calc
    |(p - 1) * (1 + δ) + δ| ≤ |(p - 1) * (1 + δ)| + |δ| := abs_add_le _ _
    _ = |p - 1| * |1 + δ| + |δ| := by rw [abs_mul]
    _ ≤ ((1 + u) ^ k - 1) * (1 + u) + u := by
        refine add_le_add (mul_le_mul hp h1δ (abs_nonneg _) ?_) hδ
        have hpow : 1 ≤ (1 + u) ^ k := one_le_pow₀ (by linarith)
        linarith
    _ = (1 + u) ^ (k + 1) - 1 := by rw [pow_succ]; ring

private lemma one_le_one_add_pow {u : ℝ} (hu : 0 ≤ u) (k : ℕ) : 1 ≤ (1 + u) ^ k :=
  one_le_pow₀ (by linarith)

/-- Entrywise recursive scalar summation `((a_0 + a_1) + ⋯) + a_{n-1}`. -/
def recursiveScalarSum {u : ℝ} (fl : FloatArith u) : {n : ℕ} → (Fin n → ℝ) → ℝ
  | 0, _ => 0
  | 1, a => a 0
  | n + 2, a => fl.flAdd (recursiveScalarSum fl (Fin.init a)) (a (Fin.last (n + 1)))

@[simp]
theorem recursiveScalarSum_zero {u : ℝ} (fl : FloatArith u) (a : Fin 0 → ℝ) :
    recursiveScalarSum fl a = 0 := by rfl

@[simp]
theorem recursiveScalarSum_one {u : ℝ} (fl : FloatArith u) (a : Fin 1 → ℝ) :
    recursiveScalarSum fl a = a 0 := by rfl

theorem recursiveScalarSum_succ_succ {u : ℝ} (fl : FloatArith u) {n : ℕ}
    (a : Fin (n + 2) → ℝ) :
    recursiveScalarSum fl a =
      fl.flAdd (recursiveScalarSum fl (Fin.init a)) (a (Fin.last (n + 1))) := by rfl

/-- Exact multiplicative backward error for `recursiveScalarSum`:
there exist factors `|p k - 1| ≤ (1 + u)^(n - 1) - 1` such that
`recursiveScalarSum fl a = ∑ k, a k * p k`. -/
private lemma recursiveScalarSum_mul_backward {u : ℝ} (fl : FloatArith u) :
    ∀ {n : ℕ} (a : Fin n → ℝ),
      ∃ p : Fin n → ℝ, (∀ k, |p k - 1| ≤ (1 + u) ^ (n - 1) - 1) ∧
        recursiveScalarSum fl a = ∑ k, a k * p k
  | 0, _ => ⟨Fin.elim0, fun k ↦ Fin.elim0 k, by simp⟩
  | 1, a => ⟨fun _ ↦ 1, fun _ ↦ by simp, by simp⟩
  | n + 2, a => by
    obtain ⟨p', hp', hsum'⟩ := recursiveScalarSum_mul_backward fl (Fin.init a)
    obtain ⟨δ, hδ, hfl⟩ :=
      fl.flAdd_spec (recursiveScalarSum fl (Fin.init a)) (a (Fin.last (n + 1)))
    refine ⟨Fin.snoc (fun k ↦ p' k * (1 + δ)) (1 + δ), fun k ↦ ?_, ?_⟩
    · refine Fin.lastCases ?_ ?_ k
      · simp only [Fin.snoc_last]
        have hp1 : |(1 : ℝ) - 1| ≤ (1 + u) ^ n - 1 := by
          simpa [sub_self] using sub_nonneg.mpr (one_le_one_add_pow fl.u_nonneg n)
        simpa [one_mul] using abs_mul_one_add_sub_one_le fl.u_nonneg hp1 hδ
      · intro j
        simp only [Fin.snoc_castSucc]
        exact abs_mul_one_add_sub_one_le fl.u_nonneg (by simpa using hp' j) hδ
    · rw [recursiveScalarSum_succ_succ, hfl, hsum', add_mul]
      conv_rhs => rw [Fin.sum_univ_castSucc]
      congr 1
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [Fin.init_def, mul_assoc]
      · simp

/-- Backward error of `recursiveScalarSum` on `Fin (n + 1)` with bound `(1 + u)^n - 1`. -/
theorem recursiveScalarSum_backward_error {u : ℝ} (fl : FloatArith u) {n : ℕ}
    (a : Fin (n + 1) → ℝ) :
    ∃ δ : Fin (n + 1) → ℝ, (∀ k, |δ k| ≤ (1 + u) ^ n - 1) ∧
      recursiveScalarSum fl a = ∑ k, a k * (1 + δ k) := by
  obtain ⟨p, hp, hsum⟩ := recursiveScalarSum_mul_backward fl a
  refine ⟨fun k ↦ p k - 1, fun k ↦ by simpa using hp k, ?_⟩
  rw [hsum]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma geom_two_fin_sum : ∀ n : ℕ,
    ∑ i : Fin (n + 1), (2 : ℝ) ^ (-(i : ℤ)) = 2 - (2 : ℝ) ^ (-(n : ℤ))
  | 0 => by simp; norm_num
  | n + 1 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [geom_two_fin_sum n]
    have hpow : (2 : ℝ) ^ (-(n : ℤ)) = 2 * (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := by
      rw [show -(n : ℤ) = -((n + 1 : ℕ) : ℤ) + 1 by push_cast; ring,
        zpow_add_one₀ (by norm_num)]
      ring
    rw [hpow]
    ring

private noncomputable def geomTwoPartialRec {u : ℝ} (fl : FloatArith u) (k : ℕ) : ℝ :=
  recursiveScalarSum fl (fun i : Fin (k + 1) ↦ (2 : ℝ) ^ (-(i : ℤ)))

private lemma naiveStopLoop_geom_step {u : ℝ} (fl : FloatArith u) :
    ∀ {m rem k : ℕ}, m ≤ rem → k + m ≤ 20 →
      naiveStopLoop fl (fun n ↦ (2 : ℝ) ^ (-(n : ℤ))) (10 ^ (-6 : ℤ)) rem k
        (geomTwoPartialRec fl k) =
      naiveStopLoop fl (fun n ↦ (2 : ℝ) ^ (-(n : ℤ))) (10 ^ (-6 : ℤ)) (rem - m) (k + m)
        (geomTwoPartialRec fl (k + m))
  | 0, rem, k, _, _ => by simp
  | m + 1, rem, k, hrem, hkm => by
    obtain ⟨rem', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : rem ≠ 0)
    have hk19 : k ≤ 19 := by omega
    have hge : (10 : ℝ) ^ (-6 : ℤ) ≤ |(2 : ℝ) ^ (-(k : ℤ))| := by
      rw [abs_of_pos (zpow_pos (by norm_num) _)]
      have h1 : (2 : ℝ) ^ (-19 : ℤ) ≤ (2 : ℝ) ^ (-(k : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      exact (by norm_num : (10 : ℝ) ^ (-6 : ℤ) ≤ (2 : ℝ) ^ (-19 : ℤ)).trans h1
    rw [naiveStopLoop_succ, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hge)]
    have hrec : fl.flAdd (geomTwoPartialRec fl k) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) =
        geomTwoPartialRec fl (k + 1) := rfl
    rw [hrec]
    have ih := naiveStopLoop_geom_step fl (m := m) (rem := rem') (k := k + 1)
      (by omega) (by omega)
    have hsub : rem' + 1 - (m + 1) = rem' - m := Nat.succ_sub_succ_eq_sub rem' m
    have hadd : k + 1 + m = k + (m + 1) := by omega
    rw [hsub, ← hadd]
    exact ih

private lemma naiveStopSum_geom_eq_recursive {u : ℝ} (fl : FloatArith u)
    {maxSteps : ℕ} (hsteps : 20 ≤ maxSteps) :
    naiveStopSum fl (fun k ↦ (2 : ℝ) ^ (-(k : ℤ))) (10 ^ (-6 : ℤ)) maxSteps =
      recursiveScalarSum fl (fun i : Fin 21 ↦ (2 : ℝ) ^ (-(i : ℤ))) := by
  rw [naiveStopSum_def]
  have h0 : (2 : ℝ) ^ (-(0 : ℕ) : ℤ) = geomTwoPartialRec fl 0 := rfl
  rw [h0, naiveStopLoop_geom_step fl hsteps (by omega)]
  cases hrem : maxSteps - 20 with
  | zero =>
    rw [naiveStopLoop_zero]
    rfl
  | succ r =>
    rw [naiveStopLoop_succ, ite_eq_left_iff.mpr fun hnot ↦ absurd (by norm_num) hnot]
    rfl

/-- For the unpadded geometric series `a_k = 2^{-k}` with `ε = 10^{-6}` and roundoff
`u ≤ 10^{-9}`, `naiveStopSum` runs `20` steps (`k = 0, …, 20`) and approximates `2` within
`10^{-6}` (`arXiv.tex:1076–1080`). -/
theorem naiveStopSum_geom_approx {u : ℝ} (fl : FloatArith u) (hu : u ≤ 10 ^ (-9 : ℤ))
    {maxSteps : ℕ} (hsteps : 20 ≤ maxSteps) :
    |naiveStopSum fl (fun k ↦ (2 : ℝ) ^ (-(k : ℤ))) (10 ^ (-6 : ℤ)) maxSteps - 2| <
      10 ^ (-6 : ℤ) := by
  rw [naiveStopSum_geom_eq_recursive fl hsteps]
  let b : Fin 21 → ℝ := fun i ↦ (2 : ℝ) ^ (-(i : ℤ))
  obtain ⟨δ, hδ, hsum⟩ := recursiveScalarSum_backward_error fl b
  have hexact : ∑ i : Fin 21, b i = 2 - (2 : ℝ) ^ (-20 : ℤ) := geom_two_fin_sum 20
  have hdiff : recursiveScalarSum fl b - 2 =
      (∑ i : Fin 21, b i * δ i) - (2 : ℝ) ^ (-20 : ℤ) := by
    rw [hsum]
    have hsplit : ∑ i : Fin 21, b i * (1 + δ i) =
        (∑ i : Fin 21, b i) + ∑ i : Fin 21, b i * δ i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit, hexact]
    ring
  have hpow_le : (1 + u) ^ 20 - 1 ≤ (1 + (10 : ℝ) ^ (-9 : ℤ)) ^ 20 - 1 := by
    have hbase : 0 ≤ 1 + u := by linarith [fl.u_nonneg]
    have hle : 1 + u ≤ 1 + (10 : ℝ) ^ (-9 : ℤ) := by linarith
    exact sub_le_sub_right (pow_le_pow_left₀ hbase hle 20) 1
  have herr : |∑ i : Fin 21, b i * δ i| ≤
      ((1 + (10 : ℝ) ^ (-9 : ℤ)) ^ 20 - 1) * (2 - (2 : ℝ) ^ (-20 : ℤ)) := by
    calc
      |∑ i : Fin 21, b i * δ i|
          ≤ ∑ i : Fin 21, |b i * δ i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin 21, b i * |δ i| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [abs_mul, abs_of_pos (zpow_pos (by norm_num) _)]
      _ ≤ ∑ i : Fin 21, b i * ((1 + (10 : ℝ) ^ (-9 : ℤ)) ^ 20 - 1) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_left ((hδ i).trans hpow_le) (zpow_nonneg (by norm_num) _)
      _ = ((1 + (10 : ℝ) ^ (-9 : ℤ)) ^ 20 - 1) * ∑ i : Fin 21, b i := by
          rw [← Finset.sum_mul, mul_comm]
      _ = ((1 + (10 : ℝ) ^ (-9 : ℤ)) ^ 20 - 1) * (2 - (2 : ℝ) ^ (-20 : ℤ)) := by
          rw [hexact]
  change |recursiveScalarSum fl b - 2| < (10 : ℝ) ^ (-6 : ℤ)
  rw [hdiff]
  calc
    |(∑ i : Fin 21, b i * δ i) - (2 : ℝ) ^ (-20 : ℤ)|
        ≤ |∑ i : Fin 21, b i * δ i| + |(2 : ℝ) ^ (-20 : ℤ)| := abs_sub _ _
    _ = |∑ i : Fin 21, b i * δ i| + (2 : ℝ) ^ (-20 : ℤ) := by
        rw [abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) (-20 : ℤ))]
    _ ≤ ((1 + (10 : ℝ) ^ (-9 : ℤ)) ^ 20 - 1) * (2 - (2 : ℝ) ^ (-20 : ℤ)) +
          (2 : ℝ) ^ (-20 : ℤ) := by linarith
    _ < (10 : ℝ) ^ (-6 : ℤ) := by norm_num

/-- Entrywise recursive matrix summation (Section 6, Eq. (6.1)/(6.3)). -/
def recursiveMatSum {u : ℝ} (fl : FloatArith u) {d n : ℕ}
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ recursiveScalarSum fl fun k ↦ A k i j

theorem recursiveMatSum_apply {u : ℝ} (fl : FloatArith u) {d n : ℕ}
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    recursiveMatSum fl A i j = recursiveScalarSum fl fun k ↦ A k i j := by rfl

/-- Backward error representation (6.3) for recursive matrix summation:
`recursiveMatSum fl A = ∑ k, A k ⊙ (𝟙 + Δ k)` with `|Δ k i j| ≤ (1 + u)^n - 1`. -/
theorem recursiveMatSum_backward_error {u : ℝ} (fl : FloatArith u) {d n : ℕ}
    (A : Fin (n + 1) → Matrix (Fin d) (Fin d) ℝ) :
    ∃ Δ : Fin (n + 1) → Matrix (Fin d) (Fin d) ℝ,
      (∀ k i j, |Δ k i j| ≤ (1 + u) ^ n - 1) ∧
      recursiveMatSum fl A = ∑ k, A k ⊙ (Matrix.allOnesMatrix (Fin d) (Fin d) + Δ k) := by
  have hentry : ∀ i j : Fin d, ∃ δ : Fin (n + 1) → ℝ,
      (∀ k, |δ k| ≤ (1 + u) ^ n - 1) ∧
      recursiveScalarSum fl (fun k ↦ A k i j) = ∑ k, A k i j * (1 + δ k) :=
    fun i j ↦ recursiveScalarSum_backward_error fl fun k ↦ A k i j
  choose δ hδ_bound hδ_sum using hentry
  refine ⟨fun k ↦ Matrix.of fun i j ↦ δ i j k, fun k i j ↦ hδ_bound i j k, ?_⟩
  ext i j
  simp [recursiveMatSum_apply, hδ_sum i j, Matrix.sum_apply]

private lemma frobeniusNorm_error_of_backward {d N : ℕ} (ε : ℝ) (hε : 0 ≤ ε)
    (A : Fin N → Matrix (Fin d) (Fin d) ℝ) (Shat : Matrix (Fin d) (Fin d) ℝ)
    (hback : ∃ Δ : Fin N → Matrix (Fin d) (Fin d) ℝ,
      (∀ k i j, |Δ k i j| ≤ ε) ∧
        Shat = ∑ k, A k ⊙ (Matrix.allOnesMatrix (Fin d) (Fin d) + Δ k)) :
    frobeniusNorm (∑ k, A k - Shat) ≤ ε * ∑ k, frobeniusNorm (A k) := by
  obtain ⟨Δ, hΔ, hShat⟩ := hback
  have hdiff : ∑ k, A k - Shat = -∑ k, A k ⊙ Δ k := by
    rw [hShat, sub_eq_neg_add]
    have hsum :
        ∑ k, A k ⊙ (Matrix.allOnesMatrix (Fin d) (Fin d) + Δ k) =
          ∑ k, A k + ∑ k, A k ⊙ Δ k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ext i j
      simp [mul_add]
    rw [hsum]
    abel
  rw [hdiff, frobeniusNorm_neg]
  calc
    frobeniusNorm (∑ k, A k ⊙ Δ k)
        ≤ ∑ k, frobeniusNorm (A k ⊙ Δ k) := frobeniusNorm_sum_le _ _
    _ ≤ ∑ k, frobeniusNorm (A k) * maxEntryNorm (Δ k) :=
        Finset.sum_le_sum fun k _ ↦ frobeniusNorm_hadamard_le (A k) (Δ k)
    _ ≤ ∑ k, frobeniusNorm (A k) * ε := by
        refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (frobeniusNorm_nonneg _)
        rw [maxEntryNorm_le_iff hε]
        intro i j
        simpa only [Real.norm_eq_abs] using hΔ k i j
    _ = ε * ∑ k, frobeniusNorm (A k) := by rw [← Finset.sum_mul, mul_comm]

private lemma l2OpNorm_error_of_backward {d N : ℕ} (ε : ℝ) (hε : 0 ≤ ε)
    (A : Fin N → Matrix (Fin d) (Fin d) ℝ) (Shat : Matrix (Fin d) (Fin d) ℝ)
    (hback : ∃ Δ : Fin N → Matrix (Fin d) (Fin d) ℝ,
      (∀ k i j, |Δ k i j| ≤ ε) ∧
        Shat = ∑ k, A k ⊙ (Matrix.allOnesMatrix (Fin d) (Fin d) + Δ k)) :
    ‖∑ k, A k - Shat‖ ≤ Real.sqrt d * ε * ∑ k, ‖A k‖ := by
  calc
    ‖∑ k, A k - Shat‖
        ≤ frobeniusNorm (∑ k, A k - Shat) := l2OpNorm_le_frobeniusNorm _
    _ ≤ ε * ∑ k, frobeniusNorm (A k) := frobeniusNorm_error_of_backward ε hε A Shat hback
    _ ≤ ε * ∑ k, Real.sqrt d * ‖A k‖ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) hε
        simpa only [Fintype.card_fin] using frobeniusNorm_le_sqrt_card_mul_l2OpNorm (A k)
    _ = Real.sqrt d * ε * ∑ k, ‖A k‖ := by
        rw [← Finset.mul_sum]; ring

/-- Frobenius forward error bound for recursive matrix summation. -/
theorem recursiveMatSum_frobenius_error_le {u : ℝ} (fl : FloatArith u) {d n : ℕ}
    (A : Fin (n + 1) → Matrix (Fin d) (Fin d) ℝ) :
    frobeniusNorm (∑ k, A k - recursiveMatSum fl A) ≤
      ((1 + u) ^ n - 1) * ∑ k, frobeniusNorm (A k) :=
  frobeniusNorm_error_of_backward ((1 + u) ^ n - 1)
    (sub_nonneg.mpr (one_le_one_add_pow fl.u_nonneg n))
    A (recursiveMatSum fl A) (recursiveMatSum_backward_error fl A)

/-- Repaired spectral (`L2Operator`) forward error bound for recursive matrix summation. -/
theorem recursiveMatSum_l2OpNorm_error_le {u : ℝ} (fl : FloatArith u) {d n : ℕ}
    (A : Fin (n + 1) → Matrix (Fin d) (Fin d) ℝ) :
    ‖∑ k, A k - recursiveMatSum fl A‖ ≤
      Real.sqrt d * ((1 + u) ^ n - 1) * ∑ k, ‖A k‖ :=
  l2OpNorm_error_of_backward ((1 + u) ^ n - 1)
    (sub_nonneg.mpr (one_le_one_add_pow fl.u_nonneg n))
    A (recursiveMatSum fl A) (recursiveMatSum_backward_error fl A)

/-! ### Section 6.1: Algorithm 1 (Block Summation) -/

/-- Scalar block summation of `m` blocks of size `b` via recursive summation (Algorithm 1). -/
def blockScalarSum {u : ℝ} (fl : FloatArith u) (m b : ℕ) (a : Fin (m * b) → ℝ) : ℝ :=
  recursiveScalarSum fl fun i : Fin m ↦
    recursiveScalarSum fl fun j : Fin b ↦ a (finProdFinEquiv (i, j))

theorem blockScalarSum_def {u : ℝ} (fl : FloatArith u) (m b : ℕ) (a : Fin (m * b) → ℝ) :
    blockScalarSum fl m b a =
      recursiveScalarSum fl fun i : Fin m ↦
        recursiveScalarSum fl fun j : Fin b ↦ a (finProdFinEquiv (i, j)) := by rfl

/-- Matrix block summation of `m` blocks of size `b` (Algorithm 1). -/
def blockMatSum {u : ℝ} (fl : FloatArith u) {d : ℕ} (m b : ℕ)
    (A : Fin (m * b) → Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun r c ↦ blockScalarSum fl m b fun k ↦ A k r c

theorem blockMatSum_apply {u : ℝ} (fl : FloatArith u) {d : ℕ} (m b : ℕ)
    (A : Fin (m * b) → Matrix (Fin d) (Fin d) ℝ) (r c : Fin d) :
    blockMatSum fl m b A r c = blockScalarSum fl m b fun k ↦ A k r c := by rfl

private lemma blockScalarSum_backward_error {u : ℝ} (fl : FloatArith u) {m b : ℕ}
    (hm : 1 ≤ m) (hb : 1 ≤ b) (a : Fin (m * b) → ℝ) :
    ∃ δ : Fin (m * b) → ℝ, (∀ k, |δ k| ≤ (1 + u) ^ (b + m - 2) - 1) ∧
      blockScalarSum fl m b a = ∑ k, a k * (1 + δ k) := by
  have hinner : ∀ i : Fin m, ∃ p : Fin b → ℝ,
      (∀ j, |p j - 1| ≤ (1 + u) ^ (b - 1) - 1) ∧
      recursiveScalarSum fl (fun j : Fin b ↦ a (finProdFinEquiv (i, j))) =
        ∑ j : Fin b, a (finProdFinEquiv (i, j)) * p j :=
    fun i ↦ recursiveScalarSum_mul_backward fl fun j : Fin b ↦ a (finProdFinEquiv (i, j))
  choose pInner hpInner hsumInner using hinner
  obtain ⟨pOuter, hpOuter, hsumOuter⟩ :=
    recursiveScalarSum_mul_backward fl
      (fun i : Fin m ↦ recursiveScalarSum fl fun j : Fin b ↦ a (finProdFinEquiv (i, j)))
  let prodFactor : Fin (m * b) → ℝ := fun k ↦
    let ij := finProdFinEquiv.symm k
    pInner ij.1 ij.2 * pOuter ij.1
  refine ⟨fun k ↦ prodFactor k - 1, fun k ↦ ?_, ?_⟩
  · set ij := finProdFinEquiv.symm k
    have h1 := hpInner ij.1 ij.2
    have h2 := hpOuter ij.1
    have hrew : pInner ij.1 ij.2 * pOuter ij.1 - 1 =
        (pInner ij.1 ij.2 - 1) * (pOuter ij.1 - 1) + (pInner ij.1 ij.2 - 1) +
          (pOuter ij.1 - 1) := by ring
    have hpow_exp : b + m - 2 = (b - 1) + (m - 1) := by omega
    have hb0 : 0 ≤ (1 + u) ^ (b - 1) - 1 := sub_nonneg.mpr (one_le_one_add_pow fl.u_nonneg _)
    change |pInner ij.1 ij.2 * pOuter ij.1 - 1| ≤ (1 + u) ^ (b + m - 2) - 1
    rw [hrew]
    calc
      |(pInner ij.1 ij.2 - 1) * (pOuter ij.1 - 1) + (pInner ij.1 ij.2 - 1) + (pOuter ij.1 - 1)|
          ≤ |(pInner ij.1 ij.2 - 1) * (pOuter ij.1 - 1)| + |pInner ij.1 ij.2 - 1| +
            |pOuter ij.1 - 1| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = |pInner ij.1 ij.2 - 1| * |pOuter ij.1 - 1| + |pInner ij.1 ij.2 - 1| +
            |pOuter ij.1 - 1| := by rw [abs_mul]
      _ ≤ ((1 + u) ^ (b - 1) - 1) * ((1 + u) ^ (m - 1) - 1) + ((1 + u) ^ (b - 1) - 1) +
            ((1 + u) ^ (m - 1) - 1) :=
          add_le_add (add_le_add (mul_le_mul h1 h2 (abs_nonneg _) hb0) h1) h2
      _ = (1 + u) ^ ((b - 1) + (m - 1)) - 1 := by rw [pow_add]; ring
      _ = (1 + u) ^ (b + m - 2) - 1 := by rw [hpow_exp]
  · rw [blockScalarSum_def, hsumOuter, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsumInner i, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [prodFactor]
    rw [finProdFinEquiv.symm_apply_apply]
    ring

/-- Backward error bound for block matrix summation (Algorithm 1):
`|Δ k i j| ≤ (1 + u)^(b + m - 2) - 1`. -/
theorem blockMatSum_backward_error {u : ℝ} (fl : FloatArith u) {d m b : ℕ}
    (hm : 1 ≤ m) (hb : 1 ≤ b) (A : Fin (m * b) → Matrix (Fin d) (Fin d) ℝ) :
    ∃ Δ : Fin (m * b) → Matrix (Fin d) (Fin d) ℝ,
      (∀ k i j, |Δ k i j| ≤ (1 + u) ^ (b + m - 2) - 1) ∧
      blockMatSum fl m b A = ∑ k, A k ⊙ (Matrix.allOnesMatrix (Fin d) (Fin d) + Δ k) := by
  have hentry : ∀ r c : Fin d, ∃ δ : Fin (m * b) → ℝ,
      (∀ k, |δ k| ≤ (1 + u) ^ (b + m - 2) - 1) ∧
      blockScalarSum fl m b (fun k ↦ A k r c) = ∑ k, A k r c * (1 + δ k) :=
    fun r c ↦ blockScalarSum_backward_error fl hm hb fun k ↦ A k r c
  choose δ hδ_bound hδ_sum using hentry
  refine ⟨fun k ↦ Matrix.of fun r c ↦ δ r c k, fun k r c ↦ hδ_bound r c k, ?_⟩
  ext r c
  simp [blockMatSum_apply, hδ_sum r c, Matrix.sum_apply]

/-- Frobenius forward error bound for Algorithm 1 (block matrix summation). -/
theorem blockMatSum_frobenius_error_le {u : ℝ} (fl : FloatArith u) {d m b : ℕ}
    (hm : 1 ≤ m) (hb : 1 ≤ b) (A : Fin (m * b) → Matrix (Fin d) (Fin d) ℝ) :
    frobeniusNorm (∑ k, A k - blockMatSum fl m b A) ≤
      ((1 + u) ^ (b + m - 2) - 1) * ∑ k, frobeniusNorm (A k) :=
  frobeniusNorm_error_of_backward ((1 + u) ^ (b + m - 2) - 1)
    (sub_nonneg.mpr (one_le_one_add_pow fl.u_nonneg _))
    A (blockMatSum fl m b A) (blockMatSum_backward_error fl hm hb A)

/-- Repaired spectral (`L2Operator`) forward error bound for Algorithm 1. -/
theorem blockMatSum_l2OpNorm_error_le {u : ℝ} (fl : FloatArith u) {d m b : ℕ}
    (hm : 1 ≤ m) (hb : 1 ≤ b) (A : Fin (m * b) → Matrix (Fin d) (Fin d) ℝ) :
    ‖∑ k, A k - blockMatSum fl m b A‖ ≤
      Real.sqrt d * ((1 + u) ^ (b + m - 2) - 1) * ∑ k, ‖A k‖ :=
  l2OpNorm_error_of_backward ((1 + u) ^ (b + m - 2) - 1)
    (sub_nonneg.mpr (one_le_one_add_pow fl.u_nonneg _))
    A (blockMatSum fl m b A) (blockMatSum_backward_error fl hm hb A)

/-- Optimal block-size AM-GM inequality (Section 6.1, `arXiv.tex:1139`):
`2 * √N - 2 ≤ b + N / b - 2` for every block size `b ≥ 1`. -/
theorem optimal_blockSize_am_gm {N b : ℕ} (hb : 1 ≤ b) :
    2 * Real.sqrt N - 2 ≤ (b : ℝ) + (N : ℝ) / b - 2 := by
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  have hN_nonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hsq : 0 ≤ (Real.sqrt b - Real.sqrt ((N : ℝ) / b)) ^ 2 := sq_nonneg _
  have hmul : Real.sqrt b * Real.sqrt ((N : ℝ) / b) = Real.sqrt N := by
    rw [← Real.sqrt_mul hb_pos.le, mul_div_cancel₀ _ hb_pos.ne']
  nlinarith [Real.sq_sqrt hb_pos.le, Real.sq_sqrt (div_nonneg hN_nonneg hb_pos.le)]

/-! ### Section 6.2: Algorithm 2 (Compensated / Kahan Summation) -/

/-- One iteration of Kahan compensated summation (Algorithm 2, lines 3–6). -/
def kahanStep {u : ℝ} (fl : FloatArith u) (sc : ℝ × ℝ) (x : ℝ) : ℝ × ℝ :=
  let y := fl.flSub x sc.2
  let t := fl.flAdd sc.1 y
  let c := fl.flSub (fl.flSub t sc.1) y
  (t, c)

theorem kahanStep_def {u : ℝ} (fl : FloatArith u) (sc : ℝ × ℝ) (x : ℝ) :
    kahanStep fl sc x =
      (fl.flAdd sc.1 (fl.flSub x sc.2),
        fl.flSub (fl.flSub (fl.flAdd sc.1 (fl.flSub x sc.2)) sc.1) (fl.flSub x sc.2)) := by rfl

/-- Running state `(S, C)` of Kahan compensated scalar summation over `Fin n`. -/
def kahanScalarState {u : ℝ} (fl : FloatArith u) : {n : ℕ} → (Fin n → ℝ) → ℝ × ℝ
  | 0, _ => (0, 0)
  | n + 1, a => kahanStep fl (kahanScalarState fl (Fin.init a)) (a (Fin.last n))

@[simp]
theorem kahanScalarState_zero {u : ℝ} (fl : FloatArith u) (a : Fin 0 → ℝ) :
    kahanScalarState fl a = (0, 0) := by rfl

theorem kahanScalarState_succ {u : ℝ} (fl : FloatArith u) {n : ℕ} (a : Fin (n + 1) → ℝ) :
    kahanScalarState fl a =
      kahanStep fl (kahanScalarState fl (Fin.init a)) (a (Fin.last n)) := by rfl

/-- Scalar compensated (Kahan) summation (Algorithm 2). -/
def kahanScalarSum {u : ℝ} (fl : FloatArith u) {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  (kahanScalarState fl a).1

theorem kahanScalarSum_def {u : ℝ} (fl : FloatArith u) {n : ℕ} (a : Fin n → ℝ) :
    kahanScalarSum fl a = (kahanScalarState fl a).1 := by rfl

/-- Entrywise matrix compensated (Kahan) summation (Algorithm 2). -/
def kahanMatSum {u : ℝ} (fl : FloatArith u) {d n : ℕ}
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ kahanScalarSum fl fun k ↦ A k i j

theorem kahanMatSum_apply {u : ℝ} (fl : FloatArith u) {d n : ℕ}
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    kahanMatSum fl A i j = kahanScalarSum fl fun k ↦ A k i j := by rfl

private lemma kahanStep_general_step {u : ℝ} (fl : FloatArith u)
    (hu8 : u ≤ 1 / 8) (K_E : ℝ) (hKE : K_E ≤ 7)
    {s c r absSum : ℝ}
    (hE : |s - c - r| ≤ K_E * u * absSum)
    (hC : |c| ≤ 5 * u * absSum)
    (hr : |r| ≤ absSum)
    (habs : 0 ≤ absSum) (x : ℝ) :
    |(kahanStep fl (s, c) x).2| ≤ 5 * u * (absSum + |x|) ∧
      |((kahanStep fl (s, c) x).1 - (kahanStep fl (s, c) x).2 - (r + x)) - (s - c - r)| ≤
        2 * u * |x| + 20 * u ^ 2 * (absSum + |x|) ∧
      |(kahanStep fl (s, c) x).1 - (r + x)| ≤
        |s - c - r| + u * |x| + 5 * u ^ 2 * absSum + (u + 8 * u ^ 2) * (absSum + |x|) := by
  have hu0 : 0 ≤ u := fl.u_nonneg
  have hu2 : u ^ 2 ≤ (1 / 8) * u := by rw [sq]; exact mul_le_mul_of_nonneg_right hu8 hu0
  obtain ⟨δ1, hδ1, hy⟩ := fl.flSub_spec x c
  set y := fl.flSub x c
  obtain ⟨δ2, hδ2, ht⟩ := fl.flAdd_spec s y
  set t := fl.flAdd s y
  obtain ⟨δ3, hδ3, hu⟩ := fl.flSub_spec t s
  set uVal := fl.flSub t s
  obtain ⟨δ4, hδ4, hc'⟩ := fl.flSub_spec uVal y
  set c' := fl.flSub uVal y
  set e1 := δ1 * (x - c)
  set e2 := δ2 * (s + y)
  set e3 := δ3 * (y + e2)
  set e4 := δ4 * (e2 + e3)
  have hy_eq : y = x - c + e1 := by rw [hy]; ring
  have ht_eq : t = s + y + e2 := by rw [ht]; ring
  have hu_eq : uVal = y + e2 + e3 := by
    have hts : t - s = y + e2 := by rw [ht_eq]; ring
    rw [hu, hts]; ring
  have huy : uVal - y = e2 + e3 := by rw [hu_eq]; ring
  have hc'_eq : c' = e2 + e3 + e4 := by rw [hc', huy]; ring
  have hsc_step : kahanStep fl (s, c) x = (t, c') := rfl
  have hA' : 0 ≤ absSum + |x| := add_nonneg habs (abs_nonneg x)
  have he1 : |e1| ≤ u * |x| + 5 * u ^ 2 * absSum := by
    calc
      |e1| = |δ1| * |x - c| := abs_mul _ _
      _ ≤ u * (|x| + |c|) := mul_le_mul hδ1 (abs_sub x c) (abs_nonneg _) hu0
      _ ≤ u * (|x| + 5 * u * absSum) :=
          mul_le_mul_of_nonneg_left (add_le_add_right hC _) hu0
      _ = u * |x| + 5 * u ^ 2 * absSum := by ring
  have hsy_eq : s + y = r + x + (s - c - r) + e1 := by rw [hy_eq]; ring
  have hsy : |s + y| ≤ (1 + 8 * u) * (absSum + |x|) := by
    have h1 : |s + y| ≤ |r| + |x| + |s - c - r| + |e1| := by
      calc
        |s + y| = |(r + x) + ((s - c - r) + e1)| := by rw [hsy_eq]; ring_nf
        _ ≤ |r + x| + |(s - c - r) + e1| := abs_add_le _ _
        _ ≤ (|r| + |x|) + (|s - c - r| + |e1|) := add_le_add (abs_add_le _ _) (abs_add_le _ _)
        _ = |r| + |x| + |s - c - r| + |e1| := by ring
    have hKEu : K_E * u * absSum ≤ 7 * u * absSum :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKE hu0) habs
    have h5u2 : 5 * u ^ 2 * absSum ≤ u * absSum :=
      mul_le_mul_of_nonneg_right (by linarith) habs
    have hux : u * |x| ≤ 8 * u * |x| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg x)
    linarith
  have he2 : |e2| ≤ (u + 8 * u ^ 2) * (absSum + |x|) := by
    calc
      |e2| = |δ2| * |s + y| := abs_mul _ _
      _ ≤ u * ((1 + 8 * u) * (absSum + |x|)) := mul_le_mul hδ2 hsy (abs_nonneg _) hu0
      _ = (u + 8 * u ^ 2) * (absSum + |x|) := by ring
  have he2_lin : |e2| ≤ 2 * u * (absSum + |x|) :=
    he2.trans (mul_le_mul_of_nonneg_right (by linarith) hA')
  have hy_bd : |y| ≤ |x| + 6 * u * (absSum + |x|) := by
    have h1δ : |1 + δ1| ≤ 1 + u := (abs_add_le 1 δ1).trans (by rw [abs_one]; linarith)
    have hy_raw : |y| ≤ (|x| + |c|) * (1 + u) := by
      rw [hy, abs_mul]
      exact mul_le_mul (abs_sub x c) h1δ (abs_nonneg _) (by positivity)
    have hy_step : |y| ≤ (|x| + 5 * u * absSum) * (1 + u) :=
      hy_raw.trans (mul_le_mul_of_nonneg_right (add_le_add_right hC _) (by linarith))
    have h5u2 : 5 * u ^ 2 * absSum ≤ u * absSum :=
      mul_le_mul_of_nonneg_right (by linarith) habs
    have hux : u * |x| ≤ 6 * u * |x| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg x)
    linarith
  have he3 : |e3| ≤ u * |x| + 8 * u ^ 2 * (absSum + |x|) := by
    have hy2 : |y + e2| ≤ |x| + 8 * u * (absSum + |x|) :=
      (abs_add_le y e2).trans (by linarith)
    calc
      |e3| = |δ3| * |y + e2| := abs_mul _ _
      _ ≤ u * (|x| + 8 * u * (absSum + |x|)) := mul_le_mul hδ3 hy2 (abs_nonneg _) hu0
      _ = u * |x| + 8 * u ^ 2 * (absSum + |x|) := by ring
  have he3_lin : |e3| ≤ 2 * u * (absSum + |x|) := by
    have hux : u * |x| ≤ u * (absSum + |x|) := mul_le_mul_of_nonneg_left (by linarith) hu0
    have h8u2 : 8 * u ^ 2 * (absSum + |x|) ≤ u * (absSum + |x|) :=
      mul_le_mul_of_nonneg_right (by linarith) hA'
    linarith
  have he23 : |e2 + e3| ≤ 4 * u * (absSum + |x|) :=
    (abs_add_le e2 e3).trans (by linarith)
  have he4 : |e4| ≤ 4 * u ^ 2 * (absSum + |x|) := by
    calc
      |e4| = |δ4| * |e2 + e3| := abs_mul _ _
      _ ≤ u * (4 * u * (absSum + |x|)) := mul_le_mul hδ4 he23 (abs_nonneg _) hu0
      _ = 4 * u ^ 2 * (absSum + |x|) := by ring
  have hc'_bd : |c'| ≤ 5 * u * (absSum + |x|) := by
    have h1δ : |1 + δ4| ≤ 1 + u := (abs_add_le 1 δ4).trans (by rw [abs_one]; linarith)
    have hraw : |c'| ≤ (4 * u * (absSum + |x|)) * (1 + u) := by
      rw [hc', huy, abs_mul]
      exact mul_le_mul he23 h1δ (abs_nonneg _) (by positivity)
    have h4u2 : 4 * u ^ 2 * (absSum + |x|) ≤ u * (absSum + |x|) :=
      mul_le_mul_of_nonneg_right (by linarith) hA'
    linarith
  have hE_step : |(t - c' - (r + x)) - (s - c - r)| ≤
      2 * u * |x| + 20 * u ^ 2 * (absSum + |x|) := by
    have hdiff : (t - c' - (r + x)) - (s - c - r) = e1 - e3 - e4 := by
      rw [ht_eq, hy_eq, hc'_eq]; ring
    rw [hdiff]
    have htri : |e1 - e3 - e4| ≤ |e1| + |e3| + |e4| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    have h5 : 5 * u ^ 2 * absSum ≤ 5 * u ^ 2 * (absSum + |x|) :=
      mul_le_mul_of_nonneg_left (by linarith [abs_nonneg x]) (by positivity)
    have h3u2 : 0 ≤ 3 * u ^ 2 * (absSum + |x|) := by positivity
    linarith
  have ht_bd : |t - (r + x)| ≤
      |s - c - r| + u * |x| + 5 * u ^ 2 * absSum + (u + 8 * u ^ 2) * (absSum + |x|) := by
    have hteq : t - (r + x) = (s - c - r) + e1 + e2 := by rw [ht_eq, hy_eq]; ring
    rw [hteq]
    have htri : |(s - c - r) + e1 + e2| ≤ |s - c - r| + |e1| + |e2| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    linarith
  rw [hsc_step]
  exact ⟨hc'_bd, hE_step, ht_bd⟩

private lemma kahanScalarState_general_inv {u : ℝ} (fl : FloatArith u) (hu8 : u ≤ 1 / 8) :
    ∀ {m : ℕ}, (m : ℝ) * u ≤ 1 / 4 → ∀ (a : Fin m → ℝ),
      |(kahanScalarState fl a).1 - (kahanScalarState fl a).2 - ∑ k, a k| ≤
        (2 * u + 20 * (m : ℝ) * u ^ 2) * ∑ k, |a k| ∧
      |(kahanScalarState fl a).2| ≤ 5 * u * ∑ k, |a k|
  | 0, _, a => by simp
  | m + 1, hm, a => by
    have hm' : (m : ℝ) * u ≤ 1 / 4 := by
      have h1 : (m : ℝ) * u ≤ ((m + 1 : ℕ) : ℝ) * u :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ m) fl.u_nonneg
      exact h1.trans hm
    obtain ⟨ihE, ihC⟩ := kahanScalarState_general_inv fl hu8 hm' (Fin.init a)
    set s := (kahanScalarState fl (Fin.init a)).1
    set c := (kahanScalarState fl (Fin.init a)).2
    set r := ∑ k, Fin.init a k
    set absSum := ∑ k, |Fin.init a k|
    set x := a (Fin.last m)
    have hr : |r| ≤ absSum := Finset.abs_sum_le_sum_abs _ _
    have habs : 0 ≤ absSum := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hKE : 2 + 20 * (m : ℝ) * u ≤ 7 := by linarith
    have hE' : |s - c - r| ≤ (2 + 20 * (m : ℝ) * u) * u * absSum := by
      simpa only [show (2 + 20 * (m : ℝ) * u) * u = 2 * u + 20 * (m : ℝ) * u ^ 2 by ring]
        using ihE
    obtain ⟨hc', hstep, _⟩ := kahanStep_general_step fl hu8 (2 + 20 * (m : ℝ) * u) hKE
      hE' ihC hr habs x
    have hsum_eq : ∑ k, a k = r + x := Fin.sum_univ_castSucc a
    have habs_eq : ∑ k, |a k| = absSum + |x| := Fin.sum_univ_castSucc (fun k ↦ |a k|)
    rw [kahanScalarState_succ, hsum_eq, habs_eq]
    refine ⟨?_, hc'⟩
    have htri : |(kahanStep fl (s, c) x).1 - (kahanStep fl (s, c) x).2 - (r + x)| ≤
        |s - c - r| + |((kahanStep fl (s, c) x).1 - (kahanStep fl (s, c) x).2 - (r + x)) -
          (s - c - r)| := by
      calc
        |(kahanStep fl (s, c) x).1 - (kahanStep fl (s, c) x).2 - (r + x)|
            = |(s - c - r) +
                (((kahanStep fl (s, c) x).1 - (kahanStep fl (s, c) x).2 - (r + x)) -
                  (s - c - r))| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have h20 : (2 * u + 20 * (m : ℝ) * u ^ 2) * absSum +
        (2 * u * |x| + 20 * u ^ 2 * (absSum + |x|)) ≤
        (2 * u + 20 * ((m + 1 : ℕ) : ℝ) * u ^ 2) * (absSum + |x|) := by
      push_cast
      have hmn : 0 ≤ 20 * (m : ℝ) * u ^ 2 * |x| := by positivity
      linarith
    linarith

/-- Repaired scalar forward error bound for Kahan compensated summation (Eq. `(6.5)`,
`arXiv.tex:1165–1166`) under the standard floating-point model of Section 5 (`arXiv.tex:1059–1062`):
`|kahanScalarSum fl a - ∑ k, a k| ≤ (3 * u + 20 * (n + 1) * u^2) * ∑ k, |a k|`. -/
theorem kahanScalarSum_error_le {u : ℝ} (fl : FloatArith u) {n : ℕ}
    (hu : (n + 1 : ℝ) * u ≤ 1 / 4) (a : Fin (n + 1) → ℝ) :
    |kahanScalarSum fl a - ∑ k, a k| ≤
      (3 * u + 20 * (n + 1 : ℝ) * u ^ 2) * ∑ k, |a k| := by
  have hu0 : 0 ≤ u := fl.u_nonneg
  cases n with
  | zero =>
    obtain ⟨δ1, hδ1, hy⟩ := fl.flSub_spec (a 0) 0
    obtain ⟨δ2, hδ2, ht⟩ := fl.flAdd_spec 0 (fl.flSub (a 0) 0)
    have hsum : ∑ k : Fin 1, a k = a 0 := by simp
    have habs : ∑ k : Fin 1, |a k| = |a 0| := by simp
    have hkt : kahanScalarSum fl a = fl.flAdd 0 (fl.flSub (a 0) 0) := rfl
    rw [hkt, ht, hy, hsum, habs]
    have hrew : (0 + (a 0 - 0) * (1 + δ1)) * (1 + δ2) - a 0 =
        a 0 * (δ1 + δ2 + δ1 * δ2) := by ring
    rw [hrew, abs_mul, mul_comm |a 0|]
    have htri : |δ1 + δ2 + δ1 * δ2| ≤ u + u + u ^ 2 := by
      calc
        |δ1 + δ2 + δ1 * δ2| ≤ |δ1 + δ2| + |δ1 * δ2| := abs_add_le _ _
        _ ≤ |δ1| + |δ2| + |δ1| * |δ2| := by
            rw [abs_mul]; exact add_le_add (abs_add_le _ _) le_rfl
        _ ≤ u + u + u * u := add_le_add (add_le_add hδ1 hδ2) (mul_le_mul hδ1 hδ2 (abs_nonneg _) hu0)
        _ = u + u + u ^ 2 := by ring
    have hbd : u + u + u ^ 2 ≤ 3 * u + 20 * (((0 : ℕ) : ℝ) + 1) * u ^ 2 := by
      have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
      push_cast
      linarith
    exact mul_le_mul_of_nonneg_right (htri.trans hbd) (abs_nonneg _)
  | succ m =>
    have hu8 : u ≤ 1 / 8 := by
      have h2 : (2 : ℝ) * u ≤ ((m + 1 : ℕ) + 1 : ℝ) * u :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_left 2 m) hu0
      have hu' : ((m + 1 : ℕ) + 1 : ℝ) * u ≤ 1 / 4 := by push_cast at hu ⊢; exact hu
      linarith
    have hm : ((m + 1 : ℕ) : ℝ) * u ≤ 1 / 4 := by
      have h1 : ((m + 1 : ℕ) : ℝ) * u ≤ ((m + 1 : ℕ) + 1 : ℝ) * u :=
        mul_le_mul_of_nonneg_right (by linarith) hu0
      have hu' : ((m + 1 : ℕ) + 1 : ℝ) * u ≤ 1 / 4 := by push_cast at hu ⊢; exact hu
      exact h1.trans hu'
    obtain ⟨ihE, ihC⟩ := kahanScalarState_general_inv fl hu8 hm (Fin.init a)
    set s := (kahanScalarState fl (Fin.init a)).1
    set c := (kahanScalarState fl (Fin.init a)).2
    set r := ∑ k, Fin.init a k
    set absSum := ∑ k, |Fin.init a k|
    set x := a (Fin.last (m + 1))
    have hKE : 2 + 20 * ((m + 1 : ℕ) : ℝ) * u ≤ 7 := by linarith
    have hE' : |s - c - r| ≤ (2 + 20 * ((m + 1 : ℕ) : ℝ) * u) * u * absSum := by
      simpa only [show (2 + 20 * ((m + 1 : ℕ) : ℝ) * u) * u =
        2 * u + 20 * ((m + 1 : ℕ) : ℝ) * u ^ 2 by ring] using ihE
    obtain ⟨_, _, ht_bd⟩ := kahanStep_general_step fl hu8 (2 + 20 * ((m + 1 : ℕ) : ℝ) * u)
      hKE hE' ihC (Finset.abs_sum_le_sum_abs _ _)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) x
    have hsum_eq : ∑ k, a k = r + x := Fin.sum_univ_castSucc a
    have habs_eq : ∑ k, |a k| = absSum + |x| := Fin.sum_univ_castSucc (fun k ↦ |a k|)
    rw [kahanScalarSum_def, kahanScalarState_succ, hsum_eq, habs_eq]
    have h58 : (2 * u + 20 * ((m + 1 : ℕ) : ℝ) * u ^ 2) * absSum + u * |x| + 5 * u ^ 2 * absSum +
        (u + 8 * u ^ 2) * (absSum + |x|) ≤
        (3 * u + 20 * ((m + 1 : ℕ) + 1 : ℝ) * u ^ 2) * (absSum + |x|) := by
      have h1 : 0 ≤ absSum := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have h2 : 0 ≤ |x| := abs_nonneg _
      have hux : 0 ≤ u * |x| := by positivity
      have hmn : 0 ≤ 20 * ((m + 1 : ℕ) : ℝ) * u ^ 2 * |x| := by positivity
      have hrem : 0 ≤ 7 * u ^ 2 * absSum + 12 * u ^ 2 * |x| := by positivity
      linarith
    have hgoal : |(kahanStep fl (s, c) x).1 - (r + x)| ≤
        (3 * u + 20 * ((m + 1 : ℕ) + 1 : ℝ) * u ^ 2) * (absSum + |x|) := by linarith
    simpa only [Nat.cast_add, Nat.cast_one] using hgoal

private lemma frobeniusNorm_kahan_of_entrywise {d n : ℕ} (κ : ℝ) (hκ : 0 ≤ κ)
    (A : Fin (n + 1) → Matrix (Fin d) (Fin d) ℝ) (Shat : Matrix (Fin d) (Fin d) ℝ)
    (hentry : ∀ i j, |Shat i j - ∑ k, A k i j| ≤ κ * ∑ k, |A k i j|) :
    frobeniusNorm (∑ k, A k - Shat) ≤ κ * ∑ k, frobeniusNorm (A k) := by
  let absMat : Fin (n + 1) → Matrix (Fin d) (Fin d) ℝ := fun k ↦ Matrix.of fun i j ↦ |A k i j|
  have hfrob_abs (k : Fin (n + 1)) : frobeniusNorm (absMat k) = frobeniusNorm (A k) := by
    refine (sq_eq_sq₀ (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _)).mp ?_
    rw [frobeniusNorm_sq, frobeniusNorm_sq]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [absMat]
  have hsq : frobeniusNorm (∑ k, A k - Shat) ^ 2 ≤
      (κ * frobeniusNorm (∑ k, absMat k)) ^ 2 := by
    rw [frobeniusNorm_sq, mul_pow, frobeniusNorm_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hdiff : ‖(∑ k, A k - Shat) i j‖ = |Shat i j - ∑ k, A k i j| := by
      simp only [Matrix.sub_apply, Matrix.sum_apply, Real.norm_eq_abs, abs_sub_comm]
    rw [hdiff, ← mul_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    have hsum_abs : (∑ k, absMat k) i j = ∑ k, |A k i j| := by
      rw [Matrix.sum_apply]
      rfl
    calc
      |Shat i j - ∑ k, A k i j| ≤ κ * ∑ k, |A k i j| := hentry i j
      _ = κ * (∑ k, absMat k) i j := by rw [hsum_abs]
      _ = κ * |(∑ k, absMat k) i j| := by
          rw [abs_of_nonneg]
          rw [hsum_abs]
          exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      _ = κ * ‖(∑ k, absMat k) i j‖ := by rw [Real.norm_eq_abs]
  have h1 : frobeniusNorm (∑ k, A k - Shat) ≤ κ * frobeniusNorm (∑ k, absMat k) :=
    (sq_le_sq₀ (frobeniusNorm_nonneg _) (mul_nonneg hκ (frobeniusNorm_nonneg _))).mp hsq
  calc
    frobeniusNorm (∑ k, A k - Shat)
        ≤ κ * frobeniusNorm (∑ k, absMat k) := h1
    _ ≤ κ * ∑ k, frobeniusNorm (absMat k) :=
        mul_le_mul_of_nonneg_left (frobeniusNorm_sum_le _ _) hκ
    _ = κ * ∑ k, frobeniusNorm (A k) := by
        congr 1
        exact Finset.sum_congr rfl fun k _ ↦ hfrob_abs k

/-- Repaired Frobenius forward error bound for Kahan matrix summation (Eq. `(6.5)` /
`arXiv.tex:1165–1170`) under the standard floating-point model of Section 5. -/
theorem kahanMatSum_frobenius_error_le {u : ℝ} (fl : FloatArith u) {d n : ℕ}
    (hu : (n + 1 : ℝ) * u ≤ 1 / 4) (A : Fin (n + 1) → Matrix (Fin d) (Fin d) ℝ) :
    frobeniusNorm (∑ k, A k - kahanMatSum fl A) ≤
      (3 * u + 20 * (n + 1 : ℝ) * u ^ 2) * ∑ k, frobeniusNorm (A k) :=
  frobeniusNorm_kahan_of_entrywise (3 * u + 20 * (n + 1 : ℝ) * u ^ 2)
    (by have := fl.u_nonneg; positivity) A (kahanMatSum fl A)
    (fun i j ↦ kahanScalarSum_error_le fl hu fun k ↦ A k i j)

/-- Repaired spectral (`L2Operator`) forward error bound for Kahan matrix summation
(`arXiv.tex:1170`, supplying the missing `√d` factor and `(3 u + 20 (n + 1) u^2)` constant). -/
theorem kahanMatSum_l2OpNorm_error_le {u : ℝ} (fl : FloatArith u) {d n : ℕ}
    (hu : (n + 1 : ℝ) * u ≤ 1 / 4) (A : Fin (n + 1) → Matrix (Fin d) (Fin d) ℝ) :
    ‖∑ k, A k - kahanMatSum fl A‖ ≤
      Real.sqrt d * (3 * u + 20 * (n + 1 : ℝ) * u ^ 2) * ∑ k, ‖A k‖ := by
  have hκ : 0 ≤ 3 * u + 20 * (n + 1 : ℝ) * u ^ 2 := by have := fl.u_nonneg; positivity
  calc
    ‖∑ k, A k - kahanMatSum fl A‖
        ≤ frobeniusNorm (∑ k, A k - kahanMatSum fl A) := l2OpNorm_le_frobeniusNorm _
    _ ≤ (3 * u + 20 * (n + 1 : ℝ) * u ^ 2) * ∑ k, frobeniusNorm (A k) :=
        kahanMatSum_frobenius_error_le fl hu A
    _ ≤ (3 * u + 20 * (n + 1 : ℝ) * u ^ 2) * ∑ k, Real.sqrt d * ‖A k‖ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) hκ
        simpa only [Fintype.card_fin] using frobeniusNorm_le_sqrt_card_mul_l2OpNorm (A k)
    _ = Real.sqrt d * (3 * u + 20 * (n + 1 : ℝ) * u ^ 2) * ∑ k, ‖A k‖ := by
        rw [← Finset.mul_sum]; ring

/-! ### Section 6.3: Algorithm 3 (Mixed Block Summation) and Corollary 6.1 -/

/-- Mixed block matrix summation (Algorithm 3): applies `fastSum` within each of `m` blocks of
size `b` and `accurateSum` across the block sums. -/
def mixedBlockMatSum {d : ℕ} (m b : ℕ)
    (fastSum : (Fin b → Matrix (Fin d) (Fin d) ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (accurateSum : (Fin m → Matrix (Fin d) (Fin d) ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : Fin (m * b) → Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  accurateSum fun i : Fin m ↦ fastSum fun j : Fin b ↦ A (finProdFinEquiv (i, j))

theorem mixedBlockMatSum_def {d : ℕ} (m b : ℕ)
    (fastSum : (Fin b → Matrix (Fin d) (Fin d) ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (accurateSum : (Fin m → Matrix (Fin d) (Fin d) ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : Fin (m * b) → Matrix (Fin d) (Fin d) ℝ) :
    mixedBlockMatSum m b fastSum accurateSum A =
      accurateSum fun i : Fin m ↦ fastSum fun j : Fin b ↦ A (finProdFinEquiv (i, j)) := by rfl

/-- When both subroutines are recursive summation, Algorithm 3 reduces to Algorithm 1. -/
theorem mixedBlockMatSum_eq_blockMatSum {u : ℝ} (fl : FloatArith u) {d m b : ℕ}
    (A : Fin (m * b) → Matrix (Fin d) (Fin d) ℝ) :
    mixedBlockMatSum m b (recursiveMatSum fl) (recursiveMatSum fl) A =
      blockMatSum fl m b A := by
  ext r c
  simp [mixedBlockMatSum_def, blockMatSum_apply, blockScalarSum_def, recursiveMatSum_apply]

/-- Corollary 6.1 (entrywise backward error of mixed block summation):
if `fastSum` has componentwise error `≤ εF` and `accurateSum` has componentwise error `≤ εA`,
then `mixedBlockMatSum` has componentwise error `≤ εF + εA + εF * εA`. -/
theorem mixedBlockMatSum_backward_error {d m b : ℕ} {εF εA : ℝ}
    (fastSum : (Fin b → Matrix (Fin d) (Fin d) ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (accurateSum : (Fin m → Matrix (Fin d) (Fin d) ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (hfast : ∀ B : Fin b → Matrix (Fin d) (Fin d) ℝ,
      ∃ ΔF : Fin b → Matrix (Fin d) (Fin d) ℝ,
        (∀ j r c, |ΔF j r c| ≤ εF) ∧
          fastSum B = ∑ j, B j ⊙ (Matrix.allOnesMatrix (Fin d) (Fin d) + ΔF j))
    (hacc : ∀ C : Fin m → Matrix (Fin d) (Fin d) ℝ,
      ∃ ΔA : Fin m → Matrix (Fin d) (Fin d) ℝ,
        (∀ i r c, |ΔA i r c| ≤ εA) ∧
          accurateSum C = ∑ i, C i ⊙ (Matrix.allOnesMatrix (Fin d) (Fin d) + ΔA i))
    (A : Fin (m * b) → Matrix (Fin d) (Fin d) ℝ) :
    ∃ Δ : Fin (m * b) → Matrix (Fin d) (Fin d) ℝ,
      (∀ k r c, |Δ k r c| ≤ εF + εA + εF * εA) ∧
      mixedBlockMatSum m b fastSum accurateSum A =
        ∑ k, A k ⊙ (Matrix.allOnesMatrix (Fin d) (Fin d) + Δ k) := by
  have hblocks : ∀ i : Fin m, ∃ ΔF : Fin b → Matrix (Fin d) (Fin d) ℝ,
      (∀ j r c, |ΔF j r c| ≤ εF) ∧
      fastSum (fun j : Fin b ↦ A (finProdFinEquiv (i, j))) =
        ∑ j : Fin b,
          A (finProdFinEquiv (i, j)) ⊙ (Matrix.allOnesMatrix (Fin d) (Fin d) + ΔF j) :=
    fun i ↦ hfast fun j : Fin b ↦ A (finProdFinEquiv (i, j))
  choose ΔF hΔF_bd hΔF_sum using hblocks
  obtain ⟨ΔA, hΔA_bd, hΔA_sum⟩ :=
    hacc fun i : Fin m ↦ fastSum fun j : Fin b ↦ A (finProdFinEquiv (i, j))
  let Δ : Fin (m * b) → Matrix (Fin d) (Fin d) ℝ := fun k ↦
    let ij := finProdFinEquiv.symm k
    ΔF ij.1 ij.2 + ΔA ij.1 + ΔF ij.1 ij.2 ⊙ ΔA ij.1
  refine ⟨Δ, fun k r c ↦ ?_, ?_⟩
  · set ij := finProdFinEquiv.symm k
    have h1 := hΔF_bd ij.1 ij.2 r c
    have h2 := hΔA_bd ij.1 r c
    have hεF_nn : 0 ≤ εF := (abs_nonneg _).trans h1
    change |ΔF ij.1 ij.2 r c + ΔA ij.1 r c + ΔF ij.1 ij.2 r c * ΔA ij.1 r c| ≤ εF + εA + εF * εA
    calc
      |ΔF ij.1 ij.2 r c + ΔA ij.1 r c + ΔF ij.1 ij.2 r c * ΔA ij.1 r c|
          ≤ |ΔF ij.1 ij.2 r c + ΔA ij.1 r c| + |ΔF ij.1 ij.2 r c * ΔA ij.1 r c| := abs_add_le _ _
      _ ≤ |ΔF ij.1 ij.2 r c| + |ΔA ij.1 r c| + |ΔF ij.1 ij.2 r c| * |ΔA ij.1 r c| := by
          rw [abs_mul]; exact add_le_add (abs_add_le _ _) le_rfl
      _ ≤ εF + εA + εF * εA :=
          add_le_add (add_le_add h1 h2) (mul_le_mul h1 h2 (abs_nonneg _) hεF_nn)
  · rw [mixedBlockMatSum_def, hΔA_sum, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hΔF_sum i]
    ext r c
    simp only [Matrix.sum_apply, Matrix.hadamard_apply, Matrix.add_apply,
      Matrix.allOnesMatrix_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [Δ]
    rw [finProdFinEquiv.symm_apply_apply]
    simp only [Matrix.add_apply, Matrix.hadamard_apply]
    ring

/-- Corollary 6.1 (Frobenius forward error bound for Algorithm 3). -/
theorem mixedBlockMatSum_frobenius_error_le {d m b : ℕ} {εF εA : ℝ}
    (hεF : 0 ≤ εF) (hεA : 0 ≤ εA)
    (fastSum : (Fin b → Matrix (Fin d) (Fin d) ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (accurateSum : (Fin m → Matrix (Fin d) (Fin d) ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (hfast : ∀ B : Fin b → Matrix (Fin d) (Fin d) ℝ,
      ∃ ΔF : Fin b → Matrix (Fin d) (Fin d) ℝ,
        (∀ j r c, |ΔF j r c| ≤ εF) ∧
          fastSum B = ∑ j, B j ⊙ (Matrix.allOnesMatrix (Fin d) (Fin d) + ΔF j))
    (hacc : ∀ C : Fin m → Matrix (Fin d) (Fin d) ℝ,
      ∃ ΔA : Fin m → Matrix (Fin d) (Fin d) ℝ,
        (∀ i r c, |ΔA i r c| ≤ εA) ∧
          accurateSum C = ∑ i, C i ⊙ (Matrix.allOnesMatrix (Fin d) (Fin d) + ΔA i))
    (A : Fin (m * b) → Matrix (Fin d) (Fin d) ℝ) :
    frobeniusNorm (∑ k, A k - mixedBlockMatSum m b fastSum accurateSum A) ≤
      (εF + εA + εF * εA) * ∑ k, frobeniusNorm (A k) :=
  frobeniusNorm_error_of_backward (εF + εA + εF * εA) (by positivity)
    A (mixedBlockMatSum m b fastSum accurateSum A)
    (mixedBlockMatSum_backward_error fastSum accurateSum hfast hacc A)

/-- Repaired Corollary 6.1 (spectral `L2Operator` forward error bound for Algorithm 3). -/
theorem mixedBlockMatSum_l2OpNorm_error_le {d m b : ℕ} {εF εA : ℝ}
    (hεF : 0 ≤ εF) (hεA : 0 ≤ εA)
    (fastSum : (Fin b → Matrix (Fin d) (Fin d) ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (accurateSum : (Fin m → Matrix (Fin d) (Fin d) ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (hfast : ∀ B : Fin b → Matrix (Fin d) (Fin d) ℝ,
      ∃ ΔF : Fin b → Matrix (Fin d) (Fin d) ℝ,
        (∀ j r c, |ΔF j r c| ≤ εF) ∧
          fastSum B = ∑ j, B j ⊙ (Matrix.allOnesMatrix (Fin d) (Fin d) + ΔF j))
    (hacc : ∀ C : Fin m → Matrix (Fin d) (Fin d) ℝ,
      ∃ ΔA : Fin m → Matrix (Fin d) (Fin d) ℝ,
        (∀ i r c, |ΔA i r c| ≤ εA) ∧
          accurateSum C = ∑ i, C i ⊙ (Matrix.allOnesMatrix (Fin d) (Fin d) + ΔA i))
    (A : Fin (m * b) → Matrix (Fin d) (Fin d) ℝ) :
    ‖∑ k, A k - mixedBlockMatSum m b fastSum accurateSum A‖ ≤
      Real.sqrt d * (εF + εA + εF * εA) * ∑ k, ‖A k‖ :=
  l2OpNorm_error_of_backward (εF + εA + εF * εA) (by positivity)
    A (mixedBlockMatSum m b fastSum accurateSum A)
    (mixedBlockMatSum_backward_error fastSum accurateSum hfast hacc A)

end FloatingPointSummation

end Papers.arxiv_2405_19713
