module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théophile Dolmaire, Eleni Hübner-Rosenau,
   "One-dimensional inelastic collapse of four particles: asymmetric collision sequences and
   spherical billiard reduction", arXiv:2411.10324, https://arxiv.org/abs/2411.10324, DOI:
   https://doi.org/10.1088/1361-6544/adc9ee. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_10324.Model
public import Papers.arxiv_2411_10324.PatternAbabcb.Certificates
public import PaperLib.Algebra.Polynomial.RealCubic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Spectral and Eigenvector Algebra for the `ababcb` Return Matrix

Algebraic characterization of the six-collision return matrix $M = B C B A B A$ and operator
`ababcbOp r` for the `ababcb` pattern on `EuclideanSpace ℝ (Fin 3)`, including its entry
formulas, determinant, characteristic polynomial, discriminant identity, full real-spectrum
classification on $(0, 1)$, branch continuity on $(0, r_*)$, rational enclosures at $r = 1/20$,
explicit double-root and critical-point factorizations at `ababcbDoubleRootR` and `ababcbCritR`,
and unique eigenvector formulas `ababcbInitVel`. All results hold under standard Lean axioms.

## Main declarations

- **Matrix and operator**: `ababcbMatrix`, `ababcbOp`, `ababcbOp_eq_comp`, `ababcbMatrix_entries`,
  `det_ababcbMatrix`, `det_ababcbOp`.
- **Characteristic polynomial and discriminant**: `ababcbCharPolyNum`,
  `charpoly_eval_ababcbMatrix`, `evalCubic_ababcbCharPoly`,
  `ababcbCharPolyNum_eq_zero_iff_exists_eigenvec`, `cubicDisc_ababcbCharPoly`.
- **Spectrum classification**: `ababcbCritPtLower`, `ababcbCritPtUpper`, `ababcbLowerLam`,
  `ababcbMiddleLam`, `ababcbUpperLam`, `ababcbCharPolyNum_factor_of_mem_Ioo`,
  `critical_points_interleave_of_mem_Ioo`, `continuousOn_ababcbLowerLam`,
  `continuousOn_ababcbMiddleLam`, `continuousOn_ababcbUpperLam`,
  `ababcbLowerLam_one_twentieth_mem`, `ababcbMiddleLam_one_twentieth_mem`,
  `ababcbUpperLam_one_twentieth_mem`, `ncard_cubicRootSet_ababcbSpecSplitR`,
  `existsUnique_root_ababcbCharPolyNum_of_gt_specSplitR`,
  `ababcbCharPolyNum_ababcbDoubleRootR_factor`,
  `pos_of_ababcbCharPolyNum_eq_zero_of_ne_doubleRootR`, `ababcbUpperLam_pos`,
  `ababcbUpperLam_lt_one`, `le_ababcbUpperLam`.
- **Eigenvectors**: `ababcbEigDen`, `ababcbU`, `ababcbV`, `ababcbInitVel`,
  `ababcbEigDen_resultant_eq`, `ababcbEigDen_ne_zero_of_ne_critR`,
  `ababcbCharPolyNum_ababcbCritR_factor`, `ababcbEigDen_ababcbLowerLam_ne_zero`,
  `ababcbEigDen_ababcbUpperLam_ne_zero`, `ababcbOp_ababcbInitVel`,
  `eq_ababcbU_and_ababcbV_of_eigenvec`.

## Source correspondence

- `asymmetric_patterns_eleni.tex` (`arXiv:2411.10324`):
  lines 4–72 (`M = BCBABA`, `\eqref{eq:expressions for uvx}`), and lines 110–146 (Step 1).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_10324

open Matrix WithLp

/-! ### The return matrix `M = BCBABA` and operator `ababcbOp` -/

section MatrixAndOperator

/-- Six-collision return matrix $M = B C B A B A$ for the `ababcb` pattern. -/
noncomputable def ababcbMatrix (r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  collisionMatrixB r * collisionMatrixC r * collisionMatrixB r *
    collisionMatrixA r * collisionMatrixB r * collisionMatrixA r

theorem ababcbMatrix_def (r : ℝ) :
    ababcbMatrix r = collisionMatrixB r * collisionMatrixC r * collisionMatrixB r *
      collisionMatrixA r * collisionMatrixB r * collisionMatrixA r := by rfl

/-- Linear return operator `ababcbOp r` on `EuclideanSpace ℝ (Fin 3)` for the `ababcb` pattern. -/
noncomputable def ababcbOp (r : ℝ) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Matrix.toEuclideanLin (ababcbMatrix r)

theorem ababcbOp_def (r : ℝ) : ababcbOp r = Matrix.toEuclideanLin (ababcbMatrix r) := by rfl

/-- Composition factorization of `ababcbOp` into the six binary collision operators. -/
theorem ababcbOp_eq_comp (r : ℝ) :
    ababcbOp r = collisionOp r .b ∘ₗ collisionOp r .c ∘ₗ collisionOp r .b ∘ₗ
      collisionOp r .a ∘ₗ collisionOp r .b ∘ₗ collisionOp r .a := by
  rw [ababcbOp_def, ababcbMatrix_def]
  simp only [collisionOp_def, collisionMatrix_a, collisionMatrix_b, collisionMatrix_c,
    ← Matrix.toLpLin_mul_same, Matrix.mul_assoc]

/-- Explicit $3 \times 3$ matrix entries of `ababcbMatrix r`. -/
theorem ababcbMatrix_entries (r : ℝ) :
    ababcbMatrix r = Matrix.of
      ![![(r - 1) ^ 3 * (r ^ 3 - 3 * r ^ 2 - 5 * r - 9) / 64,
          (r - 1) ^ 2 * (r ^ 3 - r ^ 2 + 7 * r + 9) / 32,
          (r + 1) ^ 2 / 4],
        ![-r * (r ^ 5 - 7 * r ^ 4 + 10 * r ^ 3 + 18 * r ^ 2 + 5 * r + 5) / 32,
          -r * (r ^ 4 - 4 * r ^ 3 + 10 * r ^ 2 + 4 * r + 5) / 16,
          -r * (r + 1) / 2],
        ![(r + 1) ^ 2 * (r ^ 4 - 12 * r ^ 3 + 42 * r ^ 2 - 20 * r + 5) / 64,
          (r - 1) ^ 3 * (r ^ 2 - 4 * r - 5) / 32,
          (r - 1) ^ 2 / 4]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ababcbMatrix_def, collisionMatrixA_def, collisionMatrixB_def, collisionMatrixC_def,
      Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- Determinant of `ababcbMatrix r` equals $r^6$. -/
@[simp] theorem det_ababcbMatrix (r : ℝ) : (ababcbMatrix r).det = r ^ 6 := by
  rw [ababcbMatrix_def]
  simp only [Matrix.det_mul, det_collisionMatrixA, det_collisionMatrixB, det_collisionMatrixC]
  ring

/-- Determinant of `ababcbOp r` equals $r^6$. -/
@[simp] theorem det_ababcbOp (r : ℝ) : (ababcbOp r).det = r ^ 6 := by
  rw [ababcbOp_def, LinearMap.det_toLpLin, det_ababcbMatrix]

end MatrixAndOperator

/-! ### Characteristic polynomial and discriminant -/

section CharPolyAndDiscriminant

/-- Numerator $64 \cdot \mathrm{cp}(M)(\lambda)$ of the characteristic polynomial of `M`. -/
noncomputable def ababcbCharPolyNum (r lam : ℝ) : ℝ :=
  64 * lam ^ 3 - ababcbTraceNum r * lam ^ 2 + ababcbQuadNum r * lam - 64 * r ^ 6

theorem ababcbCharPolyNum_def (r lam : ℝ) :
    ababcbCharPolyNum r lam =
      64 * lam ^ 3 - ababcbTraceNum r * lam ^ 2 + ababcbQuadNum r * lam - 64 * r ^ 6 := by rfl

theorem ababcbCharPolyNum_apply (r lam : ℝ) :
    ababcbCharPolyNum r lam =
      64 * lam ^ 3 - ababcbTraceNum r * lam ^ 2 + ababcbQuadNum r * lam - 64 * r ^ 6 := by rfl

/-- Evaluation of the characteristic polynomial of `ababcbMatrix r` at `lam`. -/
theorem charpoly_eval_ababcbMatrix (r lam : ℝ) :
    (ababcbMatrix r).charpoly.eval lam = ababcbCharPolyNum r lam / 64 := by
  rw [Matrix.eval_charpoly, ababcbMatrix_entries, Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.of_apply, Matrix.diagonal_apply,
    Fin.isValue, Fin.reduceEq, ↓reduceIte, cons_val_zero, cons_val_one, cons_val_two,
    tail_cons, head_cons, ababcbCharPolyNum_apply, ababcbTraceNum_apply, ababcbQuadNum_apply]
  ring

/-- Bridge between `Polynomial.evalCubic` and `ababcbCharPolyNum`. -/
theorem evalCubic_ababcbCharPoly (r lam : ℝ) :
    Polynomial.evalCubic 1 (-ababcbTraceNum r / 64) (ababcbQuadNum r / 64) (-r ^ 6) lam =
      ababcbCharPolyNum r lam / 64 := by
  rw [Polynomial.evalCubic_apply, ababcbCharPolyNum_apply]; ring

/-- Membership in `Polynomial.cubicRootSet` for the characteristic cubic equals vanishing of
`ababcbCharPolyNum`. -/
theorem mem_cubicRootSet_ababcbCharPoly_iff (r lam : ℝ) :
    lam ∈ Polynomial.cubicRootSet 1 (-ababcbTraceNum r / 64) (ababcbQuadNum r / 64) (-r ^ 6) ↔
      ababcbCharPolyNum r lam = 0 := by
  rw [Polynomial.mem_cubicRootSet_iff, ← Polynomial.evalCubic_apply, evalCubic_ababcbCharPoly]
  constructor
  · intro h; linarith
  · intro h; rw [h, zero_div]

private lemma toEuclideanLin_eq_smul_iff (M : Matrix (Fin 3) (Fin 3) ℝ) (lam : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) :
    Matrix.toEuclideanLin M q = lam • q ↔
      (Matrix.scalar (Fin 3) lam - M) *ᵥ WithLp.ofLp q = 0 := by
  rw [toLpLin_apply]
  have h1 : WithLp.toLp 2 (M *ᵥ WithLp.ofLp q) = lam • q ↔
      M *ᵥ WithLp.ofLp q = lam • WithLp.ofLp q :=
    ⟨fun h ↦ by ext i; exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) h,
      fun h ↦ by ext i; exact congrFun h i⟩
  rw [h1, Matrix.sub_mulVec, Matrix.scalar_apply]
  have hsmul : Matrix.diagonal (fun _ : Fin 3 ↦ lam) *ᵥ WithLp.ofLp q =
      lam • WithLp.ofLp q := by
    ext i; simp [Matrix.mulVec_diagonal]
  rw [hsmul, sub_eq_zero, eq_comm]

/-- Any eigenvalue `lam` of `ababcbOp r` is a root of `ababcbCharPolyNum r`. -/
theorem ababcbCharPolyNum_eq_zero_of_eigenvec {r lam : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ≠ 0) (heig : ababcbOp r q = lam • q) : ababcbCharPolyNum r lam = 0 := by
  rw [ababcbOp_def, toEuclideanLin_eq_smul_iff] at heig
  have hdet : (Matrix.scalar (Fin 3) lam - ababcbMatrix r).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    exact ⟨WithLp.ofLp q, fun h0 ↦ hq (by ext i; simpa using congrFun h0 i), heig⟩
  rw [← Matrix.eval_charpoly, charpoly_eval_ababcbMatrix] at hdet
  linarith

/-- Any root `lam` of `ababcbCharPolyNum r` admits a nonzero eigenvector of `ababcbOp r`. -/
theorem exists_eigenvec_of_ababcbCharPolyNum_eq_zero {r lam : ℝ}
    (h : ababcbCharPolyNum r lam = 0) :
    ∃ q : EuclideanSpace ℝ (Fin 3), q ≠ 0 ∧ ababcbOp r q = lam • q := by
  have hdet : (Matrix.scalar (Fin 3) lam - ababcbMatrix r).det = 0 := by
    rw [← Matrix.eval_charpoly, charpoly_eval_ababcbMatrix, h, zero_div]
  obtain ⟨v, hv, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨WithLp.toLp 2 v, fun h0 ↦ hv (by simpa using congrArg WithLp.ofLp h0), ?_⟩
  rw [ababcbOp_def, toEuclideanLin_eq_smul_iff]
  simpa using hmul

/-- Eigenvalue characterization for `ababcbOp r` via `ababcbCharPolyNum`. -/
theorem ababcbCharPolyNum_eq_zero_iff_exists_eigenvec (r lam : ℝ) :
    ababcbCharPolyNum r lam = 0 ↔
      ∃ q : EuclideanSpace ℝ (Fin 3), q ≠ 0 ∧ ababcbOp r q = lam • q :=
  ⟨exists_eigenvec_of_ababcbCharPolyNum_eq_zero,
    fun ⟨_, hq, heig⟩ ↦ ababcbCharPolyNum_eq_zero_of_eigenvec hq heig⟩

/-- Exact factorization of `Polynomial.cubicDisc` for the characteristic polynomial of `M`. -/
theorem cubicDisc_ababcbCharPoly (r : ℝ) :
    Polynomial.cubicDisc 1 (-ababcbTraceNum r / 64) (ababcbQuadNum r / 64) (-r ^ 6) =
      (1 / 64 ^ 4) * (r - 1) ^ 4 * (r + 1) ^ 6 * (3 * r ^ 2 - 14 * r + 3) ^ 2 * ababcbP0 r := by
  rw [Polynomial.cubicDisc_def, ababcbTraceNum_apply, ababcbQuadNum_apply, ababcbP0_apply]; ring

end CharPolyAndDiscriminant

/-! ### Full spectrum classification on `(0, 1)` -/

section SpectrumClassification

private lemma ababcbCharPolyNum_shifted_one (r lam : ℝ) :
    ababcbCharPolyNum r lam = 64 * (lam - 1) ^ 3 +
      (3 * 64 - ababcbTraceNum r) * (lam - 1) ^ 2 +
      (3 * 64 - 2 * ababcbTraceNum r + ababcbQuadNum r) * (lam - 1) +
      (64 - ababcbTraceNum r + ababcbQuadNum r - 64 * r ^ 6) := by
  rw [ababcbCharPolyNum_apply]; ring

/-- For `r ∈ (0, 1)` and `lam ≥ 1`, `ababcbCharPolyNum r lam > 0`. -/
theorem ababcbCharPolyNum_pos_of_ge_one {r lam : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hlam : 1 ≤ lam) : 0 < ababcbCharPolyNum r lam := by
  rw [ababcbCharPolyNum_shifted_one]
  have h0 : 0 ≤ lam - 1 := sub_nonneg.mpr hlam
  have h1 := cp_eval_one_num_pos_of_mem_Ioo hr
  have h2 := cp_shift_linear_coeff_pos hr
  have h3 := three_mul_sixty_four_sub_ababcbTraceNum_pos hr
  nlinarith [pow_nonneg h0 2, pow_nonneg h0 3]

/-- Every real root of `ababcbCharPolyNum r` for `r ∈ (0, 1)` satisfies `lam < 1`. -/
theorem lt_one_of_ababcbCharPolyNum_eq_zero {r lam : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hcp : ababcbCharPolyNum r lam = 0) : lam < 1 := by
  by_contra hge; push Not at hge
  exact (ababcbCharPolyNum_pos_of_ge_one hr hge).ne' hcp

/-- For every `r ∈ (0, 1)`, `ababcbCharPolyNum r` admits at least one positive real root. -/
theorem exists_pos_ababcbCharPolyNum_eq_zero {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ lam : ℝ, 0 < lam ∧ ababcbCharPolyNum r lam = 0 := by
  obtain ⟨lam, hmem, hpos⟩ := Polynomial.exists_pos_mem_cubicRootSet_of_pos_of_neg
    (a := 1) (b := -ababcbTraceNum r / 64) (c := ababcbQuadNum r / 64) (d := -r ^ 6)
    one_pos (neg_lt_zero.mpr (pow_pos hr.1 6))
  exact ⟨lam, hpos, (mem_cubicRootSet_ababcbCharPoly_iff r lam).mp hmem⟩

private lemma doubleRootR_ne_of_mem_Ioo_specSplit {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) ababcbSpecSplitR) : 3 * r ^ 2 - 14 * r + 3 ≠ 0 := by
  have hlt : r < ababcbDoubleRootR :=
    hr.2.trans (by linarith [ababcbSpecSplitR_bounds.2, ababcbDoubleRootR_bounds.1])
  intro h0
  have heq := (three_mul_sq_sub_fourteen_add_three_eq_zero_iff
    ⟨hr.1, hr.2.trans ababcbSpecSplitR_mem_Ioo.2⟩).mp h0
  linarith

/-- On `(0, ababcbSpecSplitR)`, the cubic discriminant is strictly positive. -/
theorem cubicDisc_ababcbCharPoly_pos_of_mem_Ioo {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) ababcbSpecSplitR) :
    0 < Polynomial.cubicDisc 1 (-ababcbTraceNum r / 64) (ababcbQuadNum r / 64) (-r ^ 6) := by
  rw [cubicDisc_ababcbCharPoly]
  have hr1 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans ababcbSpecSplitR_mem_Ioo.2⟩
  have h1 : 0 < (1 / 64 ^ 4 : ℝ) := by norm_num
  have h2 : 0 < (r - 1) ^ 4 := pow_pos (sub_pos.mpr hr1.2) 4 |> fun h ↦ by
    have : (r - 1) ^ 4 = (1 - r) ^ 4 := by ring
    rw [this]; exact pow_pos (sub_pos.mpr hr1.2) 4
  have h3 : 0 < (r + 1) ^ 6 := pow_pos (by linarith [hr1.1]) 6
  have h4 : 0 < (3 * r ^ 2 - 14 * r + 3) ^ 2 :=
    sq_pos_of_ne_zero (doubleRootR_ne_of_mem_Ioo_specSplit hr)
  have h5 : 0 < ababcbP0 r := ababcbP0_pos_of_mem_Ioo hr
  positivity

/-- At `r = ababcbSpecSplitR`, the cubic discriminant vanishes. -/
theorem cubicDisc_ababcbCharPoly_eq_zero_at_specSplitR :
    Polynomial.cubicDisc 1 (-ababcbTraceNum ababcbSpecSplitR / 64)
      (ababcbQuadNum ababcbSpecSplitR / 64) (-ababcbSpecSplitR ^ 6) = 0 := by
  rw [cubicDisc_ababcbCharPoly, ababcbP0_ababcbSpecSplitR, mul_zero]

/-- On `(ababcbSpecSplitR, 1) \ {ababcbDoubleRootR}`, the cubic discriminant is negative. -/
theorem cubicDisc_ababcbCharPoly_neg_of_mem_Ioo {r : ℝ}
    (hr : r ∈ Set.Ioo ababcbSpecSplitR 1) (hdbl : r ≠ ababcbDoubleRootR) :
    Polynomial.cubicDisc 1 (-ababcbTraceNum r / 64) (ababcbQuadNum r / 64) (-r ^ 6) < 0 := by
  rw [cubicDisc_ababcbCharPoly]
  have hr1 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨ababcbSpecSplitR_mem_Ioo.1.trans hr.1, hr.2⟩
  have hpos1 : 0 < (1 / 64 ^ 4 : ℝ) * (r - 1) ^ 4 * (r + 1) ^ 6 *
      (3 * r ^ 2 - 14 * r + 3) ^ 2 := by
    have hrm1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr1.2.ne
    have hquad : 3 * r ^ 2 - 14 * r + 3 ≠ 0 :=
      mt (three_mul_sq_sub_fourteen_add_three_eq_zero_iff hr1).mp hdbl
    positivity [pow_pos (by linarith [hr1.1] : 0 < r + 1) 6,
      sq_pos_of_ne_zero ((sub_ne_zero.mpr hr1.2.ne)),
      sq_pos_of_ne_zero hquad]
  have hp0 : ababcbP0 r < 0 := ababcbP0_neg_of_mem_Ioo hr
  nlinarith

/-- At `r = ababcbDoubleRootR`, the cubic discriminant vanishes. -/
theorem cubicDisc_ababcbCharPoly_eq_zero_at_doubleRootR :
    Polynomial.cubicDisc 1 (-ababcbTraceNum ababcbDoubleRootR / 64)
      (ababcbQuadNum ababcbDoubleRootR / 64) (-ababcbDoubleRootR ^ 6) = 0 := by
  rw [cubicDisc_ababcbCharPoly, three_mul_ababcbDoubleRootR_sq]; ring

/-- Lower critical point of the characteristic cubic of `M`. -/
noncomputable def ababcbCritPtLower (r : ℝ) : ℝ :=
  (ababcbTraceNum r - Real.sqrt (ababcbTraceNum r ^ 2 - 192 * ababcbQuadNum r)) / 192

theorem ababcbCritPtLower_def (r : ℝ) :
    ababcbCritPtLower r =
      (ababcbTraceNum r - Real.sqrt (ababcbTraceNum r ^ 2 - 192 * ababcbQuadNum r)) / 192 := by
  rfl

theorem ababcbCritPtLower_apply (r : ℝ) :
    ababcbCritPtLower r =
      (ababcbTraceNum r - Real.sqrt (ababcbTraceNum r ^ 2 - 192 * ababcbQuadNum r)) / 192 := by
  rfl

/-- Upper critical point of the characteristic cubic of `M`. -/
noncomputable def ababcbCritPtUpper (r : ℝ) : ℝ :=
  (ababcbTraceNum r + Real.sqrt (ababcbTraceNum r ^ 2 - 192 * ababcbQuadNum r)) / 192

theorem ababcbCritPtUpper_def (r : ℝ) :
    ababcbCritPtUpper r =
      (ababcbTraceNum r + Real.sqrt (ababcbTraceNum r ^ 2 - 192 * ababcbQuadNum r)) / 192 := by
  rfl

theorem ababcbCritPtUpper_apply (r : ℝ) :
    ababcbCritPtUpper r =
      (ababcbTraceNum r + Real.sqrt (ababcbTraceNum r ^ 2 - 192 * ababcbQuadNum r)) / 192 := by
  rfl

private lemma critPtLower_eq_realCubic (r : ℝ) :
    (-(-ababcbTraceNum r / 64) - Real.sqrt ((-ababcbTraceNum r / 64) ^ 2 -
        3 * 1 * (ababcbQuadNum r / 64))) / (3 * 1) = ababcbCritPtLower r := by
  rw [ababcbCritPtLower_apply]
  have hrad : (-ababcbTraceNum r / 64) ^ 2 - 3 * 1 * (ababcbQuadNum r / 64) =
      (ababcbTraceNum r ^ 2 - 192 * ababcbQuadNum r) / 64 ^ 2 := by ring
  rw [hrad, Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 64 ^ 2),
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 64)]
  ring

private lemma critPtUpper_eq_realCubic (r : ℝ) :
    (-(-ababcbTraceNum r / 64) + Real.sqrt ((-ababcbTraceNum r / 64) ^ 2 -
        3 * 1 * (ababcbQuadNum r / 64))) / (3 * 1) = ababcbCritPtUpper r := by
  rw [ababcbCritPtUpper_apply]
  have hrad : (-ababcbTraceNum r / 64) ^ 2 - 3 * 1 * (ababcbQuadNum r / 64) =
      (ababcbTraceNum r ^ 2 - 192 * ababcbQuadNum r) / 64 ^ 2 := by ring
  rw [hrad, Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 64 ^ 2),
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 64)]
  ring

/-- Largest real eigenvalue branch of `ababcbOp r`, defined on all of `(0, 1)`. -/
noncomputable def ababcbUpperLam (r : ℝ) : ℝ :=
  sSup {lam : ℝ | ababcbCharPolyNum r lam = 0}

theorem ababcbUpperLam_def (r : ℝ) :
    ababcbUpperLam r = sSup {lam : ℝ | ababcbCharPolyNum r lam = 0} := by rfl

/-- Smallest real eigenvalue branch of `ababcbOp r`, defined on `(0, ababcbSpecSplitR)`. -/
noncomputable def ababcbLowerLam (r : ℝ) : ℝ :=
  sInf {lam : ℝ | ababcbCharPolyNum r lam = 0}

theorem ababcbLowerLam_def (r : ℝ) :
    ababcbLowerLam r = sInf {lam : ℝ | ababcbCharPolyNum r lam = 0} := by rfl

/-- Middle real eigenvalue branch of `ababcbOp r`, defined on `(0, ababcbSpecSplitR)`. -/
noncomputable def ababcbMiddleLam (r : ℝ) : ℝ :=
  sSup ({lam : ℝ | ababcbCharPolyNum r lam = 0} \ {ababcbUpperLam r})

theorem ababcbMiddleLam_def (r : ℝ) :
    ababcbMiddleLam r = sSup ({lam : ℝ | ababcbCharPolyNum r lam = 0} \ {ababcbUpperLam r}) := by
  rfl

private lemma rootSet_eq_triple_implies_branches {r r₁ r₂ r₃ : ℝ}
    (h12 : r₁ < r₂) (h23 : r₂ < r₃)
    (hset : {lam : ℝ | ababcbCharPolyNum r lam = 0} = {r₁, r₂, r₃}) :
    ababcbLowerLam r = r₁ ∧ ababcbMiddleLam r = r₂ ∧ ababcbUpperLam r = r₃ := by
  have hup : ababcbUpperLam r = r₃ := by
    rw [ababcbUpperLam_def, hset]
    exact le_antisymm (csSup_le (by simp) (by rintro x (rfl | rfl | rfl) <;> linarith))
      (le_csSup ⟨r₃, by rintro x (rfl | rfl | rfl) <;> linarith⟩ (by simp))
  have hlo : ababcbLowerLam r = r₁ := by
    rw [ababcbLowerLam_def, hset]
    exact le_antisymm (csInf_le ⟨r₁, by rintro x (rfl | rfl | rfl) <;> linarith⟩ (by simp))
      (le_csInf (by simp) (by rintro x (rfl | rfl | rfl) <;> linarith))
  have hdiff : ({r₁, r₂, r₃} : Set ℝ) \ {r₃} = {r₁, r₂} := by
    ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl, hne⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hne
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, (h12.trans h23).ne⟩
      · exact ⟨Or.inr (Or.inl rfl), h23.ne⟩
  have hmid : ababcbMiddleLam r = r₂ := by
    rw [ababcbMiddleLam_def, hset, hup, hdiff]
    exact le_antisymm (csSup_le (by simp) (by rintro x (rfl | rfl) <;> linarith))
      (le_csSup ⟨r₂, by rintro x (rfl | rfl) <;> linarith⟩ (by simp))
  exact ⟨hlo, hmid, hup⟩

/-- Complete three-branch eigenvalue factorization on `(0, ababcbSpecSplitR)`. -/
theorem ababcbCharPolyNum_factor_of_mem_Ioo {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) ababcbSpecSplitR) :
    0 < ababcbLowerLam r ∧ ababcbLowerLam r < ababcbMiddleLam r ∧
      ababcbMiddleLam r < ababcbUpperLam r ∧ ababcbUpperLam r < 1 ∧
      {lam : ℝ | ababcbCharPolyNum r lam = 0} =
        {ababcbLowerLam r, ababcbMiddleLam r, ababcbUpperLam r} ∧
      ∀ lam : ℝ, ababcbCharPolyNum r lam =
        64 * (lam - ababcbLowerLam r) * (lam - ababcbMiddleLam r) * (lam - ababcbUpperLam r) := by
  have hΔ := cubicDisc_ababcbCharPoly_pos_of_mem_Ioo hr
  obtain ⟨r₁, r₂, r₃, h12, h23, hset, hfac⟩ :=
    Polynomial.exists_ordered_roots_of_cubicDisc_pos one_ne_zero hΔ
  have hset' : {lam : ℝ | ababcbCharPolyNum r lam = 0} = {r₁, r₂, r₃} := by
    ext lam; rw [Set.mem_ofPred_eq, ← mem_cubicRootSet_ababcbCharPoly_iff, hset]
  obtain ⟨hlo, hmid, hup⟩ := rootSet_eq_triple_implies_branches h12 h23 hset'
  have hr_icc : r ∈ Set.Icc (0 : ℝ) (119 / 1000) :=
    ⟨hr.1.le, hr.2.le.trans (by linarith [ababcbSpecSplitR_bounds.2])⟩
  have hb : -ababcbTraceNum r / 64 ≤ 0 := by
    linarith [ababcbTraceNum_pos_of_mem_Icc
      ⟨hr_icc.1, hr_icc.2.trans (by norm_num : (119 : ℝ) / 1000 ≤ 33 / 100)⟩]
  have hc : 0 ≤ ababcbQuadNum r / 64 := by linarith [ababcbQuadNum_pos_of_mem_Icc hr_icc]
  have hd : -r ^ 6 < 0 := neg_lt_zero.mpr (pow_pos hr.1 6)
  have hr1_mem : r₁ ∈ Polynomial.cubicRootSet 1 (-ababcbTraceNum r / 64)
      (ababcbQuadNum r / 64) (-r ^ 6) := by rw [hset]; simp
  have hr1_pos : 0 < r₁ :=
    Polynomial.pos_of_mem_cubicRootSet_of_alternating one_pos hb hc hd hr1_mem
  have hr3_lt : r₃ < 1 := lt_one_of_ababcbCharPolyNum_eq_zero
    ⟨hr.1, hr.2.trans ababcbSpecSplitR_mem_Ioo.2⟩
    ((mem_cubicRootSet_ababcbCharPoly_iff r r₃).mp (by rw [hset]; simp))
  refine ⟨hlo ▸ hr1_pos, by rw [hlo, hmid]; exact h12, by rw [hmid, hup]; exact h23,
    hup ▸ hr3_lt, by rw [hlo, hmid, hup]; exact hset', fun lam ↦ ?_⟩
  have hev := congrArg (fun p : Polynomial ℝ ↦ p.eval lam) hfac
  rw [Polynomial.eval_cubicPoly, evalCubic_ababcbCharPoly] at hev
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
    one_mul] at hev
  rw [hlo, hmid, hup]; linarith

theorem ababcbLowerLam_pos {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) ababcbSpecSplitR) :
    0 < ababcbLowerLam r := (ababcbCharPolyNum_factor_of_mem_Ioo hr).1

theorem ababcbLowerLam_lt_middleLam {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) ababcbSpecSplitR) :
    ababcbLowerLam r < ababcbMiddleLam r := (ababcbCharPolyNum_factor_of_mem_Ioo hr).2.1

theorem ababcbMiddleLam_lt_upperLam {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) ababcbSpecSplitR) :
    ababcbMiddleLam r < ababcbUpperLam r := (ababcbCharPolyNum_factor_of_mem_Ioo hr).2.2.1

theorem ababcbCharPolyNum_ababcbLowerLam {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) ababcbSpecSplitR) :
    ababcbCharPolyNum r (ababcbLowerLam r) = 0 := by
  rw [(ababcbCharPolyNum_factor_of_mem_Ioo hr).2.2.2.2.2]; ring

theorem ababcbCharPolyNum_ababcbMiddleLam {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) ababcbSpecSplitR) :
    ababcbCharPolyNum r (ababcbMiddleLam r) = 0 := by
  rw [(ababcbCharPolyNum_factor_of_mem_Ioo hr).2.2.2.2.2]; ring

theorem ababcbCharPolyNum_ababcbUpperLam_of_lt_specSplitR {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) ababcbSpecSplitR) :
    ababcbCharPolyNum r (ababcbUpperLam r) = 0 := by
  rw [(ababcbCharPolyNum_factor_of_mem_Ioo hr).2.2.2.2.2]; ring

/-- Critical-point interleaving `0 < lower < x₁ < middle < x₂ < upper < 1` on
`(0, ababcbSpecSplitR)`. -/
theorem critical_points_interleave_of_mem_Ioo {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) ababcbSpecSplitR) :
    0 < ababcbTraceNum r ^ 2 - 192 * ababcbQuadNum r ∧
      0 < ababcbLowerLam r ∧
      ababcbLowerLam r < ababcbCritPtLower r ∧
      ababcbCritPtLower r < ababcbMiddleLam r ∧
      ababcbMiddleLam r < ababcbCritPtUpper r ∧
      ababcbCritPtUpper r < ababcbUpperLam r ∧
      ababcbUpperLam r < 1 ∧
      0 < ababcbCharPolyNum r (ababcbCritPtLower r) ∧
      ababcbCharPolyNum r (ababcbCritPtUpper r) < 0 := by
  obtain ⟨hpos, h12, h23, hlt, hset, _⟩ := ababcbCharPolyNum_factor_of_mem_Ioo hr
  have hroots : Polynomial.cubicRootSet 1 (-ababcbTraceNum r / 64) (ababcbQuadNum r / 64)
      (-r ^ 6) = {ababcbLowerLam r, ababcbMiddleLam r, ababcbUpperLam r} := by
    ext lam; rw [mem_cubicRootSet_ababcbCharPoly_iff]
    change lam ∈ {x | ababcbCharPolyNum r x = 0} ↔ _; rw [hset]
  obtain ⟨hdisc, hr1, hx1, hx2, hr3, hmax, hmin⟩ :=
    Polynomial.critical_points_sep_of_ordered_roots one_pos h12 h23 hroots
  rw [critPtLower_eq_realCubic] at hr1 hx1 hmax
  rw [critPtUpper_eq_realCubic] at hx2 hr3 hmin
  rw [evalCubic_ababcbCharPoly] at hmax hmin
  have hrad : 0 < ababcbTraceNum r ^ 2 - 192 * ababcbQuadNum r := by
    have : (-ababcbTraceNum r / 64) ^ 2 - 3 * 1 * (ababcbQuadNum r / 64) =
        (ababcbTraceNum r ^ 2 - 192 * ababcbQuadNum r) / 64 ^ 2 := by ring
    linarith
  exact ⟨hrad, hpos, hr1, hx1, hx2, hr3, hlt, by linarith, by linarith⟩

private lemma continuous_ababcbCharPolyNum (lam : ℝ) :
    Continuous (fun r : ℝ ↦ ababcbCharPolyNum r lam) := by
  simp only [ababcbCharPolyNum_apply, ababcbTraceNum_apply, ababcbQuadNum_apply]; fun_prop

private lemma continuous_ababcbCharPolyNum_at (r : ℝ) :
    Continuous (fun lam : ℝ ↦ ababcbCharPolyNum r lam) := by
  simp only [ababcbCharPolyNum_apply]; fun_prop

private lemma continuousOn_branch {branch lo hi : ℝ → ℝ}
    (hlo : ContinuousOn lo (Set.Ioo (0 : ℝ) ababcbSpecSplitR))
    (hhi : ContinuousOn hi (Set.Ioo (0 : ℝ) ababcbSpecSplitR))
    (hmem : ∀ r ∈ Set.Ioo (0 : ℝ) ababcbSpecSplitR, lo r < branch r ∧ branch r < hi r)
    (hsign : ∀ r ∈ Set.Ioo (0 : ℝ) ababcbSpecSplitR, ∀ a b : ℝ,
      lo r < a → a < branch r → branch r < b → b < hi r →
      ababcbCharPolyNum r a * ababcbCharPolyNum r b < 0)
    (huniq : ∀ r ∈ Set.Ioo (0 : ℝ) ababcbSpecSplitR, ∀ μ : ℝ,
      lo r < μ → μ < hi r → ababcbCharPolyNum r μ = 0 → μ = branch r) :
    ContinuousOn branch (Set.Ioo (0 : ℝ) ababcbSpecSplitR) := by
  rw [Metric.continuousOn_iff]
  intro r₀ hr₀ ε hε
  obtain ⟨hlo₀, hhi₀⟩ := hmem r₀ hr₀
  set a : ℝ := max ((lo r₀ + branch r₀) / 2) (branch r₀ - ε / 2)
  set b : ℝ := min ((branch r₀ + hi r₀) / 2) (branch r₀ + ε / 2)
  have hla : lo r₀ < a := lt_max_of_lt_left (by linarith)
  have ha_lam : a < branch r₀ := max_lt (by linarith) (by linarith)
  have hlam_b : branch r₀ < b := lt_min (by linarith) (by linarith)
  have hbh : b < hi r₀ := min_lt_of_left_lt (by linarith)
  have hprod₀ : ababcbCharPolyNum r₀ a * ababcbCharPolyNum r₀ b < 0 :=
    hsign r₀ hr₀ a b hla ha_lam hlam_b hbh
  have hIoo_open : IsOpen (Set.Ioo (0 : ℝ) ababcbSpecSplitR) := isOpen_Ioo
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.isOpen_iff.mp hIoo_open r₀ hr₀
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousOn_iff.mp hlo r₀ hr₀ (a - lo r₀) (by linarith)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousOn_iff.mp hhi r₀ hr₀ (hi r₀ - b) (by linarith)
  have hcont_prod : Continuous (fun r : ℝ ↦ ababcbCharPolyNum r a * ababcbCharPolyNum r b) :=
    (continuous_ababcbCharPolyNum a).mul (continuous_ababcbCharPolyNum b)
  obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := Metric.continuousAt_iff.mp hcont_prod.continuousAt
    (-(ababcbCharPolyNum r₀ a * ababcbCharPolyNum r₀ b) / 2) (by linarith)
  refine ⟨min (min δ₀ δ₁) (min δ₂ δ₃), by positivity, fun r hr hdist ↦ ?_⟩
  have hdist0 : dist r r₀ < δ₀ := hdist.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hdist1 : dist r r₀ < δ₁ := hdist.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hdist2 : dist r r₀ < δ₂ := hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hdist3 : dist r r₀ < δ₃ := hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hlor : lo r < a := by
    have := (abs_lt.mp (Real.dist_eq (lo r) (lo r₀) ▸ hδ₁ r hr hdist1)).2; linarith
  have hhir : b < hi r := by
    have := (abs_lt.mp (Real.dist_eq (hi r) (hi r₀) ▸ hδ₂ r hr hdist2)).1; linarith
  have hprod : ababcbCharPolyNum r a * ababcbCharPolyNum r b < 0 := by
    have := (abs_lt.mp (Real.dist_eq _ _ ▸ hδ₃ hdist3)).2; linarith
  have hab : a ≤ b := (ha_lam.trans hlam_b).le
  have hcont_r : ContinuousOn (fun lam : ℝ ↦ ababcbCharPolyNum r lam) (Set.Icc a b) :=
    (continuous_ababcbCharPolyNum_at r).continuousOn
  obtain ⟨μ, hμ_mem, hμ_root⟩ : ∃ μ ∈ Set.Icc a b, ababcbCharPolyNum r μ = 0 := by
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul hprod.ne) with ha_neg | ha_pos
    · have hb_pos : 0 < ababcbCharPolyNum r b := by nlinarith
      exact intermediate_value_Icc hab hcont_r ⟨ha_neg.le, hb_pos.le⟩
    · have hb_neg : ababcbCharPolyNum r b < 0 := by nlinarith
      exact intermediate_value_Icc' hab hcont_r ⟨hb_neg.le, ha_pos.le⟩
  have hμ_eq : μ = branch r :=
    huniq r hr μ (lt_of_lt_of_le hlor hμ_mem.1) (lt_of_le_of_lt hμ_mem.2 hhir) hμ_root
  rw [← hμ_eq, Real.dist_eq, abs_lt]
  have ha_ge : branch r₀ - ε / 2 ≤ a := le_max_right _ _
  have hb_le : b ≤ branch r₀ + ε / 2 := min_le_right _ _
  exact ⟨by linarith [hμ_mem.1], by linarith [hμ_mem.2]⟩

private lemma continuous_critPtLower : Continuous ababcbCritPtLower := by
  have heq : ababcbCritPtLower = fun r : ℝ ↦
      (ababcbTraceNum r - Real.sqrt (ababcbTraceNum r ^ 2 - 192 * ababcbQuadNum r)) / 192 :=
    funext ababcbCritPtLower_apply
  rw [heq]; simp only [ababcbTraceNum_apply, ababcbQuadNum_apply]; fun_prop

private lemma continuous_critPtUpper : Continuous ababcbCritPtUpper := by
  have heq : ababcbCritPtUpper = fun r : ℝ ↦
      (ababcbTraceNum r + Real.sqrt (ababcbTraceNum r ^ 2 - 192 * ababcbQuadNum r)) / 192 :=
    funext ababcbCritPtUpper_apply
  rw [heq]; simp only [ababcbTraceNum_apply, ababcbQuadNum_apply]; fun_prop

/-- Continuity of the lower eigenvalue branch `ababcbLowerLam` on `(0, ababcbSpecSplitR)`. -/
theorem continuousOn_ababcbLowerLam :
    ContinuousOn ababcbLowerLam (Set.Ioo (0 : ℝ) ababcbSpecSplitR) := by
  refine continuousOn_branch continuousOn_const continuous_critPtLower.continuousOn
    (fun r hr ↦ ⟨(critical_points_interleave_of_mem_Ioo hr).2.1,
      (critical_points_interleave_of_mem_Ioo hr).2.2.1⟩)
    (fun r hr a b ha ha_lt hb_lt hb ↦ ?_) (fun r hr μ hlo hhi hμ ↦ ?_)
  · obtain ⟨_, h12, h23, _, _, hfac⟩ := ababcbCharPolyNum_factor_of_mem_Ioo hr
    have hx1_lt_mid := (critical_points_interleave_of_mem_Ioo hr).2.2.2.1
    rw [hfac a, hfac b]
    have hfa : 64 * (a - ababcbLowerLam r) * (a - ababcbMiddleLam r) *
        (a - ababcbUpperLam r) < 0 := by
      have h1 : a - ababcbLowerLam r < 0 := sub_neg.mpr ha_lt
      have h2 : a - ababcbMiddleLam r < 0 := sub_neg.mpr (ha_lt.trans h12)
      have h3 : a - ababcbUpperLam r < 0 := sub_neg.mpr (ha_lt.trans (h12.trans h23))
      have h12' : 0 < 64 * (a - ababcbLowerLam r) * (a - ababcbMiddleLam r) := by nlinarith
      exact mul_neg_of_pos_of_neg h12' h3
    have hfb : 0 < 64 * (b - ababcbLowerLam r) * (b - ababcbMiddleLam r) *
        (b - ababcbUpperLam r) := by
      have h1 : 0 < b - ababcbLowerLam r := sub_pos.mpr hb_lt
      have h2 : b - ababcbMiddleLam r < 0 := sub_neg.mpr (hb.trans hx1_lt_mid)
      have h3 : b - ababcbUpperLam r < 0 := sub_neg.mpr ((hb.trans hx1_lt_mid).trans h23)
      have h23' : 0 < (b - ababcbMiddleLam r) * (b - ababcbUpperLam r) := by nlinarith
      rw [mul_assoc (64 * (b - ababcbLowerLam r))]
      exact mul_pos (by linarith) h23'
    exact mul_neg_of_neg_of_pos hfa hfb
  · have hset := (ababcbCharPolyNum_factor_of_mem_Ioo hr).2.2.2.2.1
    have hcrit := critical_points_interleave_of_mem_Ioo hr
    have hmem : μ ∈ ({ababcbLowerLam r, ababcbMiddleLam r, ababcbUpperLam r} : Set ℝ) := by
      rw [← hset]; exact hμ
    rcases hmem with rfl | rfl | rfl
    · rfl
    · linarith [hcrit.2.2.2.1]
    · linarith [hcrit.2.2.2.1, hcrit.2.2.2.2.1, hcrit.2.2.2.2.2.1]

/-- Continuity of the middle eigenvalue branch `ababcbMiddleLam` on
`(0, ababcbSpecSplitR)`. -/
theorem continuousOn_ababcbMiddleLam :
    ContinuousOn ababcbMiddleLam (Set.Ioo (0 : ℝ) ababcbSpecSplitR) := by
  refine continuousOn_branch continuous_critPtLower.continuousOn
    continuous_critPtUpper.continuousOn
    (fun r hr ↦ ⟨(critical_points_interleave_of_mem_Ioo hr).2.2.2.1,
      (critical_points_interleave_of_mem_Ioo hr).2.2.2.2.1⟩)
    (fun r hr a b ha ha_lt hb_lt hb ↦ ?_) (fun r hr μ hlo hhi hμ ↦ ?_)
  · obtain ⟨_, h12, h23, _, _, hfac⟩ := ababcbCharPolyNum_factor_of_mem_Ioo hr
    have hcrit := critical_points_interleave_of_mem_Ioo hr
    rw [hfac a, hfac b]
    have hfa : 0 < 64 * (a - ababcbLowerLam r) * (a - ababcbMiddleLam r) *
        (a - ababcbUpperLam r) := by
      have h1 : 0 < a - ababcbLowerLam r := sub_pos.mpr (hcrit.2.2.1.trans ha)
      have h2 : a - ababcbMiddleLam r < 0 := sub_neg.mpr ha_lt
      have h3 : a - ababcbUpperLam r < 0 := sub_neg.mpr (ha_lt.trans h23)
      have h23' : 0 < (a - ababcbMiddleLam r) * (a - ababcbUpperLam r) := by nlinarith
      rw [mul_assoc (64 * (a - ababcbLowerLam r))]
      exact mul_pos (by linarith) h23'
    have hfb : 64 * (b - ababcbLowerLam r) * (b - ababcbMiddleLam r) *
        (b - ababcbUpperLam r) < 0 := by
      have h1 : 0 < b - ababcbLowerLam r := sub_pos.mpr (h12.trans hb_lt)
      have h2 : 0 < b - ababcbMiddleLam r := sub_pos.mpr hb_lt
      have h3 : b - ababcbUpperLam r < 0 := sub_neg.mpr (hb.trans hcrit.2.2.2.2.2.1)
      have h12' : 0 < 64 * (b - ababcbLowerLam r) * (b - ababcbMiddleLam r) := by nlinarith
      exact mul_neg_of_pos_of_neg h12' h3
    exact mul_neg_of_pos_of_neg hfa hfb
  · have hset := (ababcbCharPolyNum_factor_of_mem_Ioo hr).2.2.2.2.1
    have hcrit := critical_points_interleave_of_mem_Ioo hr
    have hmem : μ ∈ ({ababcbLowerLam r, ababcbMiddleLam r, ababcbUpperLam r} : Set ℝ) := by
      rw [← hset]; exact hμ
    rcases hmem with rfl | rfl | rfl
    · linarith [hcrit.2.2.1]
    · rfl
    · linarith [hcrit.2.2.2.2.2.1]

/-- Continuity of the upper eigenvalue branch `ababcbUpperLam` on `(0, ababcbSpecSplitR)`. -/
theorem continuousOn_ababcbUpperLam :
    ContinuousOn ababcbUpperLam (Set.Ioo (0 : ℝ) ababcbSpecSplitR) := by
  refine continuousOn_branch continuous_critPtUpper.continuousOn continuousOn_const
    (fun r hr ↦ ⟨(critical_points_interleave_of_mem_Ioo hr).2.2.2.2.2.1,
      (critical_points_interleave_of_mem_Ioo hr).2.2.2.2.2.2.1⟩)
    (fun r hr a b ha ha_lt hb_lt _ ↦ ?_) (fun r hr μ hlo hhi hμ ↦ ?_)
  · obtain ⟨_, h12, h23, _, _, hfac⟩ := ababcbCharPolyNum_factor_of_mem_Ioo hr
    have hcrit := critical_points_interleave_of_mem_Ioo hr
    rw [hfac a, hfac b]
    have hfa : 64 * (a - ababcbLowerLam r) * (a - ababcbMiddleLam r) *
        (a - ababcbUpperLam r) < 0 := by
      have h1 : 0 < a - ababcbLowerLam r :=
        sub_pos.mpr (hcrit.2.2.1.trans (hcrit.2.2.2.1.trans (hcrit.2.2.2.2.1.trans ha)))
      have h2 : 0 < a - ababcbMiddleLam r := sub_pos.mpr (hcrit.2.2.2.2.1.trans ha)
      have h3 : a - ababcbUpperLam r < 0 := sub_neg.mpr ha_lt
      have h12' : 0 < 64 * (a - ababcbLowerLam r) * (a - ababcbMiddleLam r) := by nlinarith
      exact mul_neg_of_pos_of_neg h12' h3
    have hfb : 0 < 64 * (b - ababcbLowerLam r) * (b - ababcbMiddleLam r) *
        (b - ababcbUpperLam r) := by
      have h1 : 0 < b - ababcbLowerLam r := sub_pos.mpr ((h12.trans h23).trans hb_lt)
      have h2 : 0 < b - ababcbMiddleLam r := sub_pos.mpr (h23.trans hb_lt)
      have h3 : 0 < b - ababcbUpperLam r := sub_pos.mpr hb_lt
      have h12' : 0 < 64 * (b - ababcbLowerLam r) * (b - ababcbMiddleLam r) := by nlinarith
      exact mul_pos h12' h3
    exact mul_neg_of_neg_of_pos hfa hfb
  · have hset := (ababcbCharPolyNum_factor_of_mem_Ioo hr).2.2.2.2.1
    have hcrit := critical_points_interleave_of_mem_Ioo hr
    have hmem : μ ∈ ({ababcbLowerLam r, ababcbMiddleLam r, ababcbUpperLam r} : Set ℝ) := by
      rw [← hset]; exact hμ
    rcases hmem with rfl | rfl | rfl
    · linarith [hcrit.2.2.1, hcrit.2.2.2.1, hcrit.2.2.2.2.1]
    · linarith [hcrit.2.2.2.2.1]
    · rfl

private lemma one_twentieth_mem_Ioo_specSplitR :
    (1 : ℝ) / 20 ∈ Set.Ioo (0 : ℝ) ababcbSpecSplitR :=
  ⟨by norm_num, by linarith [ababcbSpecSplitR_bounds.1]⟩

private lemma exists_roots_one_twentieth :
    ∃ r₁ ∈ Set.Ioo ((18 : ℝ) / 10 ^ 7) (19 / 10 ^ 7),
      ∃ r₂ ∈ Set.Ioo ((282 : ℝ) / 10 ^ 4) (283 / 10 ^ 4),
        ∃ r₃ ∈ Set.Ioo ((305 : ℝ) / 10 ^ 3) (306 / 10 ^ 3),
          ababcbCharPolyNum (1 / 20) r₁ = 0 ∧
          ababcbCharPolyNum (1 / 20) r₂ = 0 ∧
          ababcbCharPolyNum (1 / 20) r₃ = 0 := by
  have ha1 : ababcbCharPolyNum (1 / 20) (18 / 10 ^ 7) < 0 := by
    simp only [ababcbCharPolyNum_apply, ababcbTraceNum_apply, ababcbQuadNum_apply]; norm_num
  have hb1 : 0 < ababcbCharPolyNum (1 / 20) (19 / 10 ^ 7) := by
    simp only [ababcbCharPolyNum_apply, ababcbTraceNum_apply, ababcbQuadNum_apply]; norm_num
  have ha2 : 0 < ababcbCharPolyNum (1 / 20) (282 / 10 ^ 4) := by
    simp only [ababcbCharPolyNum_apply, ababcbTraceNum_apply, ababcbQuadNum_apply]; norm_num
  have hb2 : ababcbCharPolyNum (1 / 20) (283 / 10 ^ 4) < 0 := by
    simp only [ababcbCharPolyNum_apply, ababcbTraceNum_apply, ababcbQuadNum_apply]; norm_num
  have ha3 : ababcbCharPolyNum (1 / 20) (305 / 10 ^ 3) < 0 := by
    simp only [ababcbCharPolyNum_apply, ababcbTraceNum_apply, ababcbQuadNum_apply]; norm_num
  have hb3 : 0 < ababcbCharPolyNum (1 / 20) (306 / 10 ^ 3) := by
    simp only [ababcbCharPolyNum_apply, ababcbTraceNum_apply, ababcbQuadNum_apply]; norm_num
  obtain ⟨r₁, hr₁, h0₁⟩ := intermediate_value_Icc
    (by norm_num : (18 : ℝ) / 10 ^ 7 ≤ 19 / 10 ^ 7)
    (continuous_ababcbCharPolyNum_at (1 / 20)).continuousOn ⟨ha1.le, hb1.le⟩
  obtain ⟨r₂, hr₂, h0₂⟩ := intermediate_value_Icc'
    (by norm_num : (282 : ℝ) / 10 ^ 4 ≤ 283 / 10 ^ 4)
    (continuous_ababcbCharPolyNum_at (1 / 20)).continuousOn ⟨hb2.le, ha2.le⟩
  obtain ⟨r₃, hr₃, h0₃⟩ := intermediate_value_Icc
    (by norm_num : (305 : ℝ) / 10 ^ 3 ≤ 306 / 10 ^ 3)
    (continuous_ababcbCharPolyNum_at (1 / 20)).continuousOn ⟨ha3.le, hb3.le⟩
  refine ⟨r₁, ⟨lt_of_le_of_ne hr₁.1 fun h ↦ by rw [← h] at h0₁; linarith,
      lt_of_le_of_ne hr₁.2 fun h ↦ by rw [h] at h0₁; linarith⟩,
    r₂, ⟨lt_of_le_of_ne hr₂.1 fun h ↦ by rw [← h] at h0₂; linarith,
      lt_of_le_of_ne hr₂.2 fun h ↦ by rw [h] at h0₂; linarith⟩,
    r₃, ⟨lt_of_le_of_ne hr₃.1 fun h ↦ by rw [← h] at h0₃; linarith,
      lt_of_le_of_ne hr₃.2 fun h ↦ by rw [h] at h0₃; linarith⟩, h0₁, h0₂, h0₃⟩

private lemma branches_one_twentieth_eq :
    ∃ r₁ ∈ Set.Ioo ((18 : ℝ) / 10 ^ 7) (19 / 10 ^ 7),
      ∃ r₂ ∈ Set.Ioo ((282 : ℝ) / 10 ^ 4) (283 / 10 ^ 4),
        ∃ r₃ ∈ Set.Ioo ((305 : ℝ) / 10 ^ 3) (306 / 10 ^ 3),
          ababcbLowerLam (1 / 20) = r₁ ∧
          ababcbMiddleLam (1 / 20) = r₂ ∧
          ababcbUpperLam (1 / 20) = r₃ := by
  obtain ⟨r₁, hr₁, r₂, hr₂, r₃, hr₃, h0₁, h0₂, h0₃⟩ := exists_roots_one_twentieth
  obtain ⟨_, h12, h23, _, hset, _⟩ :=
    ababcbCharPolyNum_factor_of_mem_Ioo one_twentieth_mem_Ioo_specSplitR
  have hr12 : r₁ < r₂ := hr₁.2.trans (by linarith [hr₂.1])
  have hr23 : r₂ < r₃ := hr₂.2.trans (by linarith [hr₃.1])
  have hm₁ : r₁ ∈ ({ababcbLowerLam (1 / 20), ababcbMiddleLam (1 / 20),
      ababcbUpperLam (1 / 20)} : Set ℝ) := by rw [← hset]; exact h0₁
  have hm₂ : r₂ ∈ ({ababcbLowerLam (1 / 20), ababcbMiddleLam (1 / 20),
      ababcbUpperLam (1 / 20)} : Set ℝ) := by rw [← hset]; exact h0₂
  have hm₃ : r₃ ∈ ({ababcbLowerLam (1 / 20), ababcbMiddleLam (1 / 20),
      ababcbUpperLam (1 / 20)} : Set ℝ) := by rw [← hset]; exact h0₃
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm₁ hm₂ hm₃
  refine ⟨r₁, hr₁, r₂, hr₂, r₃, hr₃, ?_⟩
  rcases hm₁ with h1 | h1 | h1 <;> rcases hm₂ with h2 | h2 | h2 <;>
    rcases hm₃ with h3 | h3 | h3 <;> first | exact ⟨h1.symm, h2.symm, h3.symm⟩ | linarith

/-- Tight rational bracket for `ababcbLowerLam (1 / 20)`. -/
theorem ababcbLowerLam_one_twentieth_mem :
    ababcbLowerLam (1 / 20) ∈ Set.Ioo ((18 : ℝ) / 10 ^ 7) (19 / 10 ^ 7) := by
  obtain ⟨r₁, hr₁, _, _, _, _, hlo, _, _⟩ := branches_one_twentieth_eq
  rwa [hlo]

/-- Tight rational bracket for `ababcbMiddleLam (1 / 20)`. -/
theorem ababcbMiddleLam_one_twentieth_mem :
    ababcbMiddleLam (1 / 20) ∈ Set.Ioo ((282 : ℝ) / 10 ^ 4) (283 / 10 ^ 4) := by
  obtain ⟨_, _, r₂, hr₂, _, _, _, hmid, _⟩ := branches_one_twentieth_eq
  rwa [hmid]

/-- Tight rational bracket for `ababcbUpperLam (1 / 20)`. -/
theorem ababcbUpperLam_one_twentieth_mem :
    ababcbUpperLam (1 / 20) ∈ Set.Ioo ((305 : ℝ) / 10 ^ 3) (306 / 10 ^ 3) := by
  obtain ⟨_, _, _, _, r₃, hr₃, _, _, hup⟩ := branches_one_twentieth_eq
  rwa [hup]

private lemma ababcbSpecSplitR_T_Q_bounds :
    16 < ababcbTraceNum ababcbSpecSplitR ∧ ababcbTraceNum ababcbSpecSplitR < 25 ∧
      0 < ababcbQuadNum ababcbSpecSplitR ∧ ababcbQuadNum ababcbSpecSplitR < 1 / 4 := by
  have hr0 : 0 ≤ ababcbSpecSplitR := ababcbSpecSplitR_mem_Ioo.1.le
  have hlo : (1138 : ℝ) / 10000 < ababcbSpecSplitR := ababcbSpecSplitR_bounds.1
  have hhi : ababcbSpecSplitR < 1139 / 10000 := ababcbSpecSplitR_bounds.2
  have hp : ∀ k : ℕ, ababcbSpecSplitR ^ k ≤ ((1139 : ℝ) / 10000) ^ k :=
    fun k ↦ pow_le_pow_left₀ hr0 hhi.le k
  have h2 := hp 2; norm_num at h2
  have h3 := hp 3; norm_num at h3
  have h4 := hp 4; norm_num at h4
  have h5 := hp 5; norm_num at h5
  have h6 := hp 6; norm_num at h6
  have hn2 : 0 ≤ ababcbSpecSplitR ^ 2 := pow_nonneg hr0 2
  have hn3 : 0 ≤ ababcbSpecSplitR ^ 3 := pow_nonneg hr0 3
  have hn4 : 0 ≤ ababcbSpecSplitR ^ 4 := pow_nonneg hr0 4
  have hn5 : 0 ≤ ababcbSpecSplitR ^ 5 := pow_nonneg hr0 5
  have hn6 : 0 ≤ ababcbSpecSplitR ^ 6 := pow_nonneg hr0 6
  have hT_lo : 16 < ababcbTraceNum ababcbSpecSplitR := by rw [ababcbTraceNum_apply]; linarith
  have hT_hi : ababcbTraceNum ababcbSpecSplitR < 25 := by rw [ababcbTraceNum_apply]; linarith
  have hQ_pos : 0 < ababcbQuadNum ababcbSpecSplitR := ababcbQuadNum_pos_of_mem_Icc
    ⟨hr0, hhi.le.trans (by norm_num)⟩
  have hQ_hi : ababcbQuadNum ababcbSpecSplitR < 1 / 4 := by rw [ababcbQuadNum_apply]; linarith
  exact ⟨hT_lo, hT_hi, hQ_pos, hQ_hi⟩

/-- At `r = ababcbSpecSplitR`, the depressed quadratic invariant $b^2 - 3 a c$ is positive. -/
theorem ababcbSpecSplitR_b_sq_sub_three_ac_pos :
    0 < (-ababcbTraceNum ababcbSpecSplitR / 64) ^ 2 -
      3 * 1 * (ababcbQuadNum ababcbSpecSplitR / 64) := by
  obtain ⟨hT_lo, _, _, hQ_hi⟩ := ababcbSpecSplitR_T_Q_bounds
  nlinarith

/-- At `r = ababcbSpecSplitR`, the characteristic cubic has exactly two distinct real roots. -/
theorem ncard_cubicRootSet_ababcbSpecSplitR :
    (Polynomial.cubicRootSet 1 (-ababcbTraceNum ababcbSpecSplitR / 64)
      (ababcbQuadNum ababcbSpecSplitR / 64) (-ababcbSpecSplitR ^ 6)).ncard = 2 :=
  (Polynomial.ncard_cubicRootSet_real_eq_two_iff one_ne_zero _ _ _).mpr
    ⟨cubicDisc_ababcbCharPoly_eq_zero_at_specSplitR, ababcbSpecSplitR_b_sq_sub_three_ac_pos.ne'⟩

/-- Every real root of `ababcbCharPolyNum ababcbSpecSplitR` lies strictly in `(0, 1)`. -/
theorem pos_and_lt_one_of_ababcbCharPolyNum_ababcbSpecSplitR {lam : ℝ}
    (hcp : ababcbCharPolyNum ababcbSpecSplitR lam = 0) : 0 < lam ∧ lam < 1 := by
  have hmem := (mem_cubicRootSet_ababcbCharPoly_iff ababcbSpecSplitR lam).mpr hcp
  have hr_icc : ababcbSpecSplitR ∈ Set.Icc (0 : ℝ) (119 / 1000) :=
    ⟨ababcbSpecSplitR_mem_Ioo.1.le, by linarith [ababcbSpecSplitR_bounds.2]⟩
  have hb : -ababcbTraceNum ababcbSpecSplitR / 64 ≤ 0 := by
    linarith [ababcbTraceNum_pos_of_mem_Icc
      ⟨hr_icc.1, hr_icc.2.trans (by norm_num : (119 : ℝ) / 1000 ≤ 33 / 100)⟩]
  have hc : 0 ≤ ababcbQuadNum ababcbSpecSplitR / 64 := by
    linarith [ababcbQuadNum_pos_of_mem_Icc hr_icc]
  have hd : -ababcbSpecSplitR ^ 6 < 0 :=
    neg_lt_zero.mpr (pow_pos ababcbSpecSplitR_mem_Ioo.1 6)
  exact ⟨Polynomial.pos_of_mem_cubicRootSet_of_alternating one_pos hb hc hd hmem,
    lt_one_of_ababcbCharPolyNum_eq_zero ababcbSpecSplitR_mem_Ioo hcp⟩

/-- At `r = ababcbSpecSplitR`, the simple eigenvalue is strictly larger than the double
eigenvalue, so `ababcbUpperLam ababcbSpecSplitR` equals the simple eigenvalue. -/
theorem ababcbSpecSplitR_double_simple_roots :
    let b := -ababcbTraceNum ababcbSpecSplitR / 64
    let c := ababcbQuadNum ababcbSpecSplitR / 64
    let d := -ababcbSpecSplitR ^ 6
    let r_dbl := (9 * d - b * c) / (2 * (b ^ 2 - 3 * c))
    let r_sgl := -b - 2 * r_dbl
    0 < r_dbl ∧ r_dbl < r_sgl ∧ r_sgl < 1 ∧
      {lam : ℝ | ababcbCharPolyNum ababcbSpecSplitR lam = 0} = {r_dbl, r_sgl} ∧
      ababcbUpperLam ababcbSpecSplitR = r_sgl := by
  intro b c d r_dbl r_sgl
  obtain ⟨_, _, hset⟩ := Polynomial.cubicPoly_eq_double_root_of_cubicDisc_eq_zero
    one_ne_zero cubicDisc_ababcbCharPoly_eq_zero_at_specSplitR
    ababcbSpecSplitR_b_sq_sub_three_ac_pos.ne'
  simp only [mul_one, div_one] at hset
  have hset' : {lam : ℝ | ababcbCharPolyNum ababcbSpecSplitR lam = 0} = {r_dbl, r_sgl} := by
    ext lam; rw [Set.mem_ofPred_eq, ← mem_cubicRootSet_ababcbCharPoly_iff, hset]
  have hr_dbl_mem : ababcbCharPolyNum ababcbSpecSplitR r_dbl = 0 := by
    change r_dbl ∈ {lam : ℝ | ababcbCharPolyNum ababcbSpecSplitR lam = 0}; rw [hset']; simp
  have hr_sgl_mem : ababcbCharPolyNum ababcbSpecSplitR r_sgl = 0 := by
    change r_sgl ∈ {lam : ℝ | ababcbCharPolyNum ababcbSpecSplitR lam = 0}; rw [hset']; simp
  obtain ⟨hT_lo, hT_hi, hQ_pos, hQ_hi⟩ := ababcbSpecSplitR_T_Q_bounds
  have hbc : 0 < b ^ 2 - 3 * c := by
    simpa [b, c] using ababcbSpecSplitR_b_sq_sub_three_ac_pos
  have hbc_lo : 1 / 32 < b ^ 2 - 3 * c := by
    have hb_sq : (16 / 64 : ℝ) ^ 2 < b ^ 2 := by dsimp [b]; nlinarith
    have hc_hi : c < 1 / 256 := by dsimp [c]; linarith
    linarith
  have hdbl_hi : r_dbl < 1 / 16 := by
    have hnum : 9 * d - b * c < 25 / 16384 := by
      have hd_neg : d < 0 := by
        dsimp [d]; exact neg_lt_zero.mpr (pow_pos ababcbSpecSplitR_mem_Ioo.1 6)
      have hbc_hi : -b * c < 25 / 16384 := by dsimp [b, c]; nlinarith
      linarith
    dsimp [r_dbl]; rw [div_lt_iff₀ (by linarith)]; nlinarith
  have hlt : r_dbl < r_sgl := by
    have hb_hi : 1 / 4 < -b := by dsimp [b]; linarith
    dsimp [r_sgl]; linarith
  have hup : ababcbUpperLam ababcbSpecSplitR = r_sgl := by
    rw [ababcbUpperLam_def, hset']
    exact le_antisymm (csSup_le (by simp) (by rintro x (rfl | rfl) <;> linarith))
      (le_csSup ⟨r_sgl, by rintro x (rfl | rfl) <;> linarith⟩ (by simp))
  exact ⟨(pos_and_lt_one_of_ababcbCharPolyNum_ababcbSpecSplitR hr_dbl_mem).1, hlt,
    (pos_and_lt_one_of_ababcbCharPolyNum_ababcbSpecSplitR hr_sgl_mem).2, hset', hup⟩

/-- On `(ababcbSpecSplitR, 1) \ {ababcbDoubleRootR}`, `ababcbCharPolyNum r` has a unique real
root, equal to `ababcbUpperLam r` and strictly in `(0, 1)`. -/
theorem existsUnique_root_ababcbCharPolyNum_of_gt_specSplitR {r : ℝ}
    (hr : r ∈ Set.Ioo ababcbSpecSplitR 1) (hdbl : r ≠ ababcbDoubleRootR) :
    (∃! lam : ℝ, ababcbCharPolyNum r lam = 0) ∧
      (∀ lam : ℝ, ababcbCharPolyNum r lam = 0 ↔ lam = ababcbUpperLam r) ∧
      0 < ababcbUpperLam r ∧ ababcbUpperLam r < 1 := by
  have hΔ := cubicDisc_ababcbCharPoly_neg_of_mem_Ioo hr hdbl
  obtain ⟨lam₀, hmem₀, huniq⟩ :=
    Polynomial.existsUnique_mem_cubicRootSet_of_cubicDisc_neg one_ne_zero hΔ
  have hr1 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨ababcbSpecSplitR_mem_Ioo.1.trans hr.1, hr.2⟩
  have hpos : 0 < lam₀ := Polynomial.pos_of_mem_cubicRootSet_of_cubicDisc_neg
    one_pos (neg_lt_zero.mpr (pow_pos hr1.1 6)) hΔ hmem₀
  have hset : {lam : ℝ | ababcbCharPolyNum r lam = 0} = {lam₀} := by
    ext lam; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    rw [← mem_cubicRootSet_ababcbCharPoly_iff]
    exact ⟨fun hm ↦ huniq lam hm, fun heq ↦ heq ▸ hmem₀⟩
  have hup : ababcbUpperLam r = lam₀ := by rw [ababcbUpperLam_def, hset, csSup_singleton]
  have hlt : lam₀ < 1 := lt_one_of_ababcbCharPolyNum_eq_zero hr1
    ((mem_cubicRootSet_ababcbCharPoly_iff r lam₀).mp hmem₀)
  refine ⟨⟨lam₀, (mem_cubicRootSet_ababcbCharPoly_iff r lam₀).mp hmem₀,
      fun lam hcp ↦ by
        change lam ∈ {x | ababcbCharPolyNum r x = 0} at hcp; rw [hset] at hcp; exact hcp⟩,
    fun lam ↦ ?_, hup ▸ hpos, hup ▸ hlt⟩
  change lam ∈ {x | ababcbCharPolyNum r x = 0} ↔ _; rw [hset, hup]; rfl

/-- Explicit cubic factorization of `ababcbCharPolyNum` at `r = ababcbDoubleRootR`. -/
theorem ababcbCharPolyNum_ababcbDoubleRootR_factor (lam : ℝ) :
    ababcbCharPolyNum ababcbDoubleRootR lam =
      64 * (lam - (2009 - 592 * Real.sqrt 10) / 729) *
        (lam - (6 * Real.sqrt 10 - 19)) ^ 2 := by
  rw [ababcbCharPolyNum_apply, ababcbTraceNum_apply, ababcbQuadNum_apply, ababcbDoubleRootR_def]
  set s := Real.sqrt 10
  have hs2 : s ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hs3 : s ^ 3 = 10 * s := by calc s ^ 3 = s ^ 2 * s := by ring
    _ = 10 * s := by rw [hs2]
  have hs4 : s ^ 4 = 100 := by calc s ^ 4 = (s ^ 2) ^ 2 := by ring
    _ = 100 := by rw [hs2]; norm_num
  have hs5 : s ^ 5 = 100 * s := by calc s ^ 5 = s ^ 4 * s := by ring
    _ = 100 * s := by rw [hs4]
  have hs6 : s ^ 6 = 1000 := by calc s ^ 6 = (s ^ 2) ^ 3 := by ring
    _ = 1000 := by rw [hs2]; norm_num
  ring_nf; simp only [hs2, hs3, hs4, hs5, hs6]; ring

/-- At `r = ababcbDoubleRootR`, the simple eigenvalue is strictly positive and less than `1`. -/
theorem ababcbDoubleRootR_simple_pos :
    0 < (2009 - 592 * Real.sqrt 10) / 729 ∧ (2009 - 592 * Real.sqrt 10) / 729 < 1 := by
  have hsq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 10 := Real.sqrt_nonneg 10
  constructor
  · have hpos : 0 < 2009 - 592 * Real.sqrt 10 := by
      by_contra hle; push Not at hle; nlinarith
    linarith
  · have hlt : 1280 < 592 * Real.sqrt 10 := by
      by_contra hle; push Not at hle; nlinarith
    linarith

/-- At `r = ababcbDoubleRootR`, the double eigenvalue `6 * √10 - 19` is strictly negative. -/
theorem ababcbDoubleRootR_double_neg : 6 * Real.sqrt 10 - 19 < 0 := by
  have hsq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 10 := Real.sqrt_nonneg 10
  by_contra hge; push Not at hge; nlinarith

/-- At `r = ababcbDoubleRootR`, `ababcbUpperLam` equals the unique positive simple
eigenvalue. -/
theorem ababcbUpperLam_ababcbDoubleRootR :
    ababcbUpperLam ababcbDoubleRootR = (2009 - 592 * Real.sqrt 10) / 729 := by
  have hset : {lam : ℝ | ababcbCharPolyNum ababcbDoubleRootR lam = 0} =
      {(2009 - 592 * Real.sqrt 10) / 729, 6 * Real.sqrt 10 - 19} := by
    ext lam
    rw [Set.mem_ofPred_eq, ababcbCharPolyNum_ababcbDoubleRootR_factor]
    simp [mul_eq_zero, sub_eq_zero, pow_eq_zero_iff]
  have hlt : 6 * Real.sqrt 10 - 19 < (2009 - 592 * Real.sqrt 10) / 729 :=
    ababcbDoubleRootR_double_neg.trans ababcbDoubleRootR_simple_pos.1
  rw [ababcbUpperLam_def, hset]
  exact le_antisymm (csSup_le (by simp) (by rintro x (rfl | rfl) <;> linarith))
    (le_csSup ⟨(2009 - 592 * Real.sqrt 10) / 729,
      by rintro x (rfl | rfl) <;> linarith⟩ (by simp))

/-- For all `r ∈ (0, 1)` with `r ≠ ababcbDoubleRootR`, every real eigenvalue is strictly
positive. -/
theorem pos_of_ababcbCharPolyNum_eq_zero_of_ne_doubleRootR {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hdbl : r ≠ ababcbDoubleRootR)
    {lam : ℝ} (hcp : ababcbCharPolyNum r lam = 0) : 0 < lam := by
  rcases lt_trichotomy r ababcbSpecSplitR with hlt | rfl | hgt
  · obtain ⟨hlo, h12, h23, _, hset, _⟩ := ababcbCharPolyNum_factor_of_mem_Ioo ⟨hr.1, hlt⟩
    change lam ∈ {x | ababcbCharPolyNum r x = 0} at hcp; rw [hset] at hcp
    rcases hcp with rfl | rfl | rfl <;> linarith
  · exact (pos_and_lt_one_of_ababcbCharPolyNum_ababcbSpecSplitR hcp).1
  · obtain ⟨_, hiff, hpos, _⟩ :=
      existsUnique_root_ababcbCharPolyNum_of_gt_specSplitR ⟨hgt, hr.2⟩ hdbl
    rw [(hiff lam).mp hcp]; exact hpos

/-- For every `r ∈ (0, 1)`, `ababcbUpperLam r` is a root of `ababcbCharPolyNum r`. -/
theorem ababcbCharPolyNum_ababcbUpperLam {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ababcbCharPolyNum r (ababcbUpperLam r) = 0 := by
  rcases lt_trichotomy r ababcbSpecSplitR with hlt | rfl | hgt
  · exact ababcbCharPolyNum_ababcbUpperLam_of_lt_specSplitR ⟨hr.1, hlt⟩
  · obtain ⟨_, _, _, hset, hup⟩ := ababcbSpecSplitR_double_simple_roots
    rw [hup]
    change _ ∈ {lam : ℝ | ababcbCharPolyNum ababcbSpecSplitR lam = 0}
    rw [hset]; simp
  · by_cases hdbl : r = ababcbDoubleRootR
    · subst hdbl
      rw [ababcbUpperLam_ababcbDoubleRootR, ababcbCharPolyNum_ababcbDoubleRootR_factor]
      simp
    · exact ((existsUnique_root_ababcbCharPolyNum_of_gt_specSplitR ⟨hgt, hr.2⟩ hdbl).2.1
        (ababcbUpperLam r)).mpr rfl

/-- For every `r ∈ (0, 1)`, `0 < ababcbUpperLam r`. -/
theorem ababcbUpperLam_pos {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) : 0 < ababcbUpperLam r := by
  by_cases hdbl : r = ababcbDoubleRootR
  · subst hdbl; rw [ababcbUpperLam_ababcbDoubleRootR]; exact ababcbDoubleRootR_simple_pos.1
  · exact pos_of_ababcbCharPolyNum_eq_zero_of_ne_doubleRootR hr hdbl
      (ababcbCharPolyNum_ababcbUpperLam hr)

/-- For every `r ∈ (0, 1)`, `ababcbUpperLam r < 1`. -/
theorem ababcbUpperLam_lt_one {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) : ababcbUpperLam r < 1 :=
  lt_one_of_ababcbCharPolyNum_eq_zero hr (ababcbCharPolyNum_ababcbUpperLam hr)

/-- For every `r ∈ (0, 1)`, `ababcbUpperLam r` bounds every real eigenvalue from above. -/
theorem le_ababcbUpperLam {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) {lam : ℝ}
    (hcp : ababcbCharPolyNum r lam = 0) : lam ≤ ababcbUpperLam r := by
  rw [ababcbUpperLam_def]
  exact le_csSup ⟨1, fun x hx ↦ (lt_one_of_ababcbCharPolyNum_eq_zero hr hx).le⟩ hcp

/-- For every `r ∈ (ababcbSpecSplitR, 1)`, `ababcbUpperLam r` is the unique positive real
eigenvalue of `M`. -/
theorem ababcbUpperLam_unique_pos_of_gt_specSplitR {r : ℝ}
    (hr : r ∈ Set.Ioo ababcbSpecSplitR 1) {lam : ℝ} (hpos : 0 < lam)
    (hcp : ababcbCharPolyNum r lam = 0) : lam = ababcbUpperLam r := by
  by_cases hdbl : r = ababcbDoubleRootR
  · subst hdbl
    rw [ababcbCharPolyNum_ababcbDoubleRootR_factor] at hcp
    rcases mul_eq_zero.mp hcp with h1 | h2
    · rcases mul_eq_zero.mp h1 with h64 | heq
      · norm_num at h64
      · rw [sub_eq_zero.mp heq, ababcbUpperLam_ababcbDoubleRootR]
    · have heq := sub_eq_zero.mp (eq_zero_of_pow_eq_zero h2)
      linarith [ababcbDoubleRootR_double_neg]
  · exact ((existsUnique_root_ababcbCharPolyNum_of_gt_specSplitR hr hdbl).2.1 lam).mp hcp

end SpectrumClassification

/-! ### Explicit eigenvectors `u, v` and denominator nonvanishing -/

section Eigenvectors

/-- Denominator `-r ^ 3 + 6 * r ^ 2 - r + 4 * lam` in the explicit eigenvector formulas. -/
noncomputable def ababcbEigDen (r lam : ℝ) : ℝ := -r ^ 3 + 6 * r ^ 2 - r + 4 * lam

theorem ababcbEigDen_def (r lam : ℝ) :
    ababcbEigDen r lam = -r ^ 3 + 6 * r ^ 2 - r + 4 * lam := by rfl

@[simp, grind =] theorem ababcbEigDen_apply (r lam : ℝ) :
    ababcbEigDen r lam = -r ^ 3 + 6 * r ^ 2 - r + 4 * lam := by rfl

/-- Second coordinate `u` of the explicit normalized eigenvector `![-1, u, v]`. -/
noncomputable def ababcbU (r lam : ℝ) : ℝ :=
  r * (16 * lam - r ^ 4 + 8 * r ^ 3 + 2 * r ^ 2 + 8 * r - 1) /
    (2 * (r + 1) * ababcbEigDen r lam)

theorem ababcbU_def (r lam : ℝ) :
    ababcbU r lam = r * (16 * lam - r ^ 4 + 8 * r ^ 3 + 2 * r ^ 2 + 8 * r - 1) /
      (2 * (r + 1) * ababcbEigDen r lam) := by rfl

theorem ababcbU_apply (r lam : ℝ) :
    ababcbU r lam = r * (16 * lam - r ^ 4 + 8 * r ^ 3 + 2 * r ^ 2 + 8 * r - 1) /
      (2 * (r + 1) * ababcbEigDen r lam) := by rfl

/-- Third coordinate `v` of the explicit normalized eigenvector `![-1, u, v]`. -/
noncomputable def ababcbV (r lam : ℝ) : ℝ :=
  -(lam * (64 * lam - r ^ 6 + 10 * r ^ 5 - 23 * r ^ 4 + 44 * r ^ 3 + r ^ 2 + 42 * r - 9) +
      r ^ 2 * (20 * r ^ 4 - 32 * r ^ 3 + 8 * r ^ 2 + 4)) /
    (4 * (r + 1) ^ 2 * ababcbEigDen r lam)

theorem ababcbV_def (r lam : ℝ) :
    ababcbV r lam = -(lam * (64 * lam - r ^ 6 + 10 * r ^ 5 - 23 * r ^ 4 + 44 * r ^ 3 + r ^ 2 +
        42 * r - 9) + r ^ 2 * (20 * r ^ 4 - 32 * r ^ 3 + 8 * r ^ 2 + 4)) /
      (4 * (r + 1) ^ 2 * ababcbEigDen r lam) := by rfl

theorem ababcbV_apply (r lam : ℝ) :
    ababcbV r lam = -(lam * (64 * lam - r ^ 6 + 10 * r ^ 5 - 23 * r ^ 4 + 44 * r ^ 3 + r ^ 2 +
        42 * r - 9) + r ^ 2 * (20 * r ^ 4 - 32 * r ^ 3 + 8 * r ^ 2 + 4)) /
      (4 * (r + 1) ^ 2 * ababcbEigDen r lam) := by rfl

/-- Normalized eigenvector candidate `!₂[-1, ababcbU r lam, ababcbV r lam]`. -/
noncomputable def ababcbInitVel (r lam : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-1, ababcbU r lam, ababcbV r lam]

theorem ababcbInitVel_def (r lam : ℝ) :
    ababcbInitVel r lam = !₂[-1, ababcbU r lam, ababcbV r lam] := by rfl

@[simp, grind =] theorem ababcbInitVel_zero (r lam : ℝ) :
    ababcbInitVel r lam 0 = -1 := by rfl

@[simp, grind =] theorem ababcbInitVel_one (r lam : ℝ) :
    ababcbInitVel r lam 1 = ababcbU r lam := by rfl

@[simp, grind =] theorem ababcbInitVel_two (r lam : ℝ) :
    ababcbInitVel r lam 2 = ababcbV r lam := by rfl

theorem ababcbInitVel_ne_zero (r lam : ℝ) : ababcbInitVel r lam ≠ 0 := by
  intro h0
  have hzero := congrArg (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 0) h0
  simp at hzero

/-- Exact resultant identity eliminating `lam` between `ababcbCharPolyNum` and `ababcbEigDen`. -/
theorem ababcbEigDen_resultant_eq (r lam : ℝ) :
    r * (r - 1) ^ 4 * (r ^ 2 - 10 * r + 1) * ababcbQDen r =
      -16 * ababcbCharPolyNum r lam -
        ababcbEigDen r lam * (-256 * lam ^ 2 +
          lam * (4 * r ^ 6 - 40 * r ^ 5 + 92 * r ^ 4 - 240 * r ^ 3 +
            444 * r ^ 2 - 360 * r + 100) +
          r ^ 9 - 16 * r ^ 8 + 84 * r ^ 7 - 308 * r ^ 6 + 790 * r ^ 5 -
            876 * r ^ 4 + 852 * r ^ 3 - 332 * r ^ 2 + 65 * r - 4) := by
  simp only [ababcbQDen_apply, ababcbCharPolyNum_apply, ababcbTraceNum_apply,
    ababcbQuadNum_apply, ababcbEigDen_apply]
  ring

/-- Resultant consequence: common vanishing of `ababcbCharPolyNum` and `ababcbEigDen` forces
`r * (r - 1) ^ 4 * (r ^ 2 - 10 * r + 1) * ababcbQDen r = 0`. -/
theorem mul_quadCrit_mul_ababcbQDen_eq_zero_of_ababcbEigDen_eq_zero {r lam : ℝ}
    (hcp : ababcbCharPolyNum r lam = 0) (hden : ababcbEigDen r lam = 0) :
    r * (r - 1) ^ 4 * (r ^ 2 - 10 * r + 1) * ababcbQDen r = 0 := by
  rw [ababcbEigDen_resultant_eq r lam, hcp, hden]; ring

/-- For `r ∈ (0, 1)` with `r ≠ ababcbCritR`, `ababcbEigDen r lam ≠ 0` at every eigenvalue
`lam`. -/
theorem ababcbEigDen_ne_zero_of_ne_critR {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hcrit : r ≠ ababcbCritR) {lam : ℝ} (hcp : ababcbCharPolyNum r lam = 0) :
    ababcbEigDen r lam ≠ 0 := by
  intro hden
  have hres := mul_quadCrit_mul_ababcbQDen_eq_zero_of_ababcbEigDen_eq_zero hcp hden
  have hqden : ababcbQDen r ≠ 0 := (ababcbQDen_neg_of_mem_Icc_zero_one ⟨hr.1.le, hr.2.le⟩).ne
  have hquad : r ^ 2 - 10 * r + 1 ≠ 0 := mt (quadCrit_eq_zero_iff hr).mp hcrit
  have hr1 : (r - 1) ^ 4 ≠ 0 := pow_ne_zero 4 (sub_ne_zero.mpr hr.2.ne)
  rcases mul_eq_zero.mp hres with h12 | h4
  · rcases mul_eq_zero.mp h12 with h1 | h3
    · rcases mul_eq_zero.mp h1 with hr0 | hr1'
      · exact hr.1.ne' hr0
      · exact hr1 hr1'
    · exact hquad h3
  · exact hqden h4

/-- At `r = ababcbCritR`, `ababcbEigDen` equals `4 * (lam - ababcbCritR ^ 2)`. -/
theorem ababcbEigDen_ababcbCritR_eq (lam : ℝ) :
    ababcbEigDen ababcbCritR lam = 4 * (lam - ababcbCritR ^ 2) := by
  rw [ababcbEigDen_apply]
  linear_combination -ababcbCritR * ababcbCritR_sq_sub_ten_add_one

/-- At `r = ababcbCritR`, `ababcbEigDen` vanishes iff `lam = ababcbCritR ^ 2`. -/
theorem ababcbEigDen_ababcbCritR_eq_zero_iff (lam : ℝ) :
    ababcbEigDen ababcbCritR lam = 0 ↔ lam = ababcbCritR ^ 2 := by
  rw [ababcbEigDen_ababcbCritR_eq]; constructor <;> intro h <;> linarith

/-- Explicit factorization of `ababcbCharPolyNum` at `r = ababcbCritR`. -/
theorem ababcbCharPolyNum_ababcbCritR_factor (lam : ℝ) :
    ababcbCharPolyNum ababcbCritR lam =
      64 * (lam - ababcbCritR ^ 2) *
        (lam ^ 2 + (-1274 + 520 * Real.sqrt 6) * lam + (4801 - 1960 * Real.sqrt 6)) := by
  rw [ababcbCharPolyNum_apply, ababcbTraceNum_apply, ababcbQuadNum_apply, ababcbCritR_def]
  set s := Real.sqrt 6
  have hs2 : s ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs3 : s ^ 3 = 6 * s := by calc s ^ 3 = s ^ 2 * s := by ring
    _ = 6 * s := by rw [hs2]
  have hs4 : s ^ 4 = 36 := by calc s ^ 4 = (s ^ 2) ^ 2 := by ring
    _ = 36 := by rw [hs2]; norm_num
  have hs5 : s ^ 5 = 36 * s := by calc s ^ 5 = s ^ 4 * s := by ring
    _ = 36 * s := by rw [hs4]
  have hs6 : s ^ 6 = 216 := by calc s ^ 6 = (s ^ 2) ^ 3 := by ring
    _ = 216 := by rw [hs2]; norm_num
  ring_nf; simp only [hs2, hs3, hs4, hs5, hs6]; ring

private lemma ababcbCritR_poly_factor :
    let l := ababcbLowerLam ababcbCritR
    let m := ababcbMiddleLam ababcbCritR
    let u := ababcbUpperLam ababcbCritR
    let q : Polynomial ℝ := Polynomial.X ^ 2 +
      Polynomial.C (-1274 + 520 * Real.sqrt 6) * Polynomial.X +
      Polynomial.C (4801 - 1960 * Real.sqrt 6)
    Polynomial.C 64 * (Polynomial.X - Polynomial.C l) *
        (Polynomial.X - Polynomial.C m) * (Polynomial.X - Polynomial.C u) =
      Polynomial.C 64 * (Polynomial.X - Polynomial.C (ababcbCritR ^ 2)) * q := by
  intro l m u q
  have hr : ababcbCritR ∈ Set.Ioo (0 : ℝ) ababcbSpecSplitR :=
    ⟨ababcbCritR_pos, ababcbCritR_lt_ababcbSpecSplitR⟩
  have hfac := (ababcbCharPolyNum_factor_of_mem_Ioo hr).2.2.2.2.2
  have heq : ∀ lam : ℝ,
      64 * (lam - l) * (lam - m) * (lam - u) =
      64 * (lam - ababcbCritR ^ 2) *
        (lam ^ 2 + (-1274 + 520 * Real.sqrt 6) * lam + (4801 - 1960 * Real.sqrt 6)) := by
    intro lam; rw [← hfac lam, ababcbCharPolyNum_ababcbCritR_factor]
  apply Polynomial.funext; intro lam
  simpa [q] using heq lam

/-- At `r = ababcbCritR`, `ababcbCritR ^ 2` equals `ababcbMiddleLam ababcbCritR` and lies
strictly between `ababcbLowerLam ababcbCritR` and `ababcbUpperLam ababcbCritR`. -/
theorem ababcbMiddleLam_ababcbCritR :
    ababcbMiddleLam ababcbCritR = ababcbCritR ^ 2 ∧
      ababcbLowerLam ababcbCritR < ababcbCritR ^ 2 ∧
      ababcbCritR ^ 2 < ababcbUpperLam ababcbCritR := by
  have hr : ababcbCritR ∈ Set.Ioo (0 : ℝ) ababcbSpecSplitR :=
    ⟨ababcbCritR_pos, ababcbCritR_lt_ababcbSpecSplitR⟩
  obtain ⟨_, h12, h23, _, hset, _⟩ := ababcbCharPolyNum_factor_of_mem_Ioo hr
  set l := ababcbLowerLam ababcbCritR
  set m := ababcbMiddleLam ababcbCritR
  set u := ababcbUpperLam ababcbCritR
  set lam₀ := ababcbCritR ^ 2
  have hroot : lam₀ ∈ ({l, m, u} : Set ℝ) := by
    rw [← hset, Set.mem_ofPred_eq, ababcbCharPolyNum_ababcbCritR_factor]; simp [lam₀]
  have hq_neg :
      lam₀ ^ 2 + (-1274 + 520 * Real.sqrt 6) * lam₀ + (4801 - 1960 * Real.sqrt 6) < 0 := by
    have hlam₀ : lam₀ = 49 - 20 * Real.sqrt 6 := by
      dsimp [lam₀]; rw [ababcbCritR_def]
      linear_combination 4 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
    have hsq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have hval : lam₀ ^ 2 + (-1274 + 520 * Real.sqrt 6) * lam₀ + (4801 - 1960 * Real.sqrt 6) =
        -115224 + 47040 * Real.sqrt 6 := by
      rw [hlam₀]; linear_combination -10000 * hsq
    rw [hval]
    have hnn : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg 6
    by_contra hge; push Not at hge; nlinarith
  have hpoly := ababcbCritR_poly_factor
  have h64 : (Polynomial.C (64 : ℝ) : Polynomial ℝ) ≠ 0 := by norm_num
  have hlin_ne : ∀ c : ℝ, Polynomial.X - Polynomial.C c ≠ 0 := Polynomial.X_sub_C_ne_zero
  rcases hroot with hlo | hmid | hup
  · exfalso
    have hq_eq : Polynomial.X ^ 2 + Polynomial.C (-1274 + 520 * Real.sqrt 6) * Polynomial.X +
        Polynomial.C (4801 - 1960 * Real.sqrt 6) =
        (Polynomial.X - Polynomial.C m) * (Polynomial.X - Polynomial.C u) := by
      have h1 : Polynomial.C 64 * (Polynomial.X - Polynomial.C lam₀) *
          ((Polynomial.X - Polynomial.C m) * (Polynomial.X - Polynomial.C u)) =
          Polynomial.C 64 * (Polynomial.X - Polynomial.C lam₀) *
            (Polynomial.X ^ 2 + Polynomial.C (-1274 + 520 * Real.sqrt 6) * Polynomial.X +
              Polynomial.C (4801 - 1960 * Real.sqrt 6)) := by
        calc Polynomial.C 64 * (Polynomial.X - Polynomial.C lam₀) *
              ((Polynomial.X - Polynomial.C m) * (Polynomial.X - Polynomial.C u))
            = Polynomial.C 64 * (Polynomial.X - Polynomial.C l) *
                (Polynomial.X - Polynomial.C m) * (Polynomial.X - Polynomial.C u) := by
              rw [hlo]; ring
          _ = _ := hpoly
      exact (mul_left_cancel₀ (mul_ne_zero h64 (hlin_ne lam₀)) h1).symm
    have hev := congrArg (fun p : Polynomial ℝ ↦ p.eval lam₀) hq_eq
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] at hev
    rw [hev] at hq_neg
    have hpos := mul_pos_of_neg_of_neg (sub_neg.mpr (hlo ▸ h12))
      (sub_neg.mpr (hlo ▸ h12.trans h23))
    linarith
  · exact ⟨hmid.symm, hmid.symm ▸ h12, hmid.symm ▸ h23⟩
  · exfalso
    have hq_eq : Polynomial.X ^ 2 + Polynomial.C (-1274 + 520 * Real.sqrt 6) * Polynomial.X +
        Polynomial.C (4801 - 1960 * Real.sqrt 6) =
        (Polynomial.X - Polynomial.C l) * (Polynomial.X - Polynomial.C m) := by
      have h1 : Polynomial.C 64 * (Polynomial.X - Polynomial.C lam₀) *
          ((Polynomial.X - Polynomial.C l) * (Polynomial.X - Polynomial.C m)) =
          Polynomial.C 64 * (Polynomial.X - Polynomial.C lam₀) *
            (Polynomial.X ^ 2 + Polynomial.C (-1274 + 520 * Real.sqrt 6) * Polynomial.X +
              Polynomial.C (4801 - 1960 * Real.sqrt 6)) := by
        calc Polynomial.C 64 * (Polynomial.X - Polynomial.C lam₀) *
              ((Polynomial.X - Polynomial.C l) * (Polynomial.X - Polynomial.C m))
            = Polynomial.C 64 * (Polynomial.X - Polynomial.C l) *
                (Polynomial.X - Polynomial.C m) * (Polynomial.X - Polynomial.C u) := by
              rw [hup]; ring
          _ = _ := hpoly
      exact (mul_left_cancel₀ (mul_ne_zero h64 (hlin_ne lam₀)) h1).symm
    have hev := congrArg (fun p : Polynomial ℝ ↦ p.eval lam₀) hq_eq
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] at hev
    rw [hev] at hq_neg
    have hpos := mul_pos (sub_pos.mpr (hup ▸ h12.trans h23)) (sub_pos.mpr (hup ▸ h23))
    linarith

/-- On `(0, ababcbSpecSplitR)`, `ababcbEigDen r (ababcbLowerLam r)` is everywhere nonzero. -/
theorem ababcbEigDen_ababcbLowerLam_ne_zero {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) ababcbSpecSplitR) :
    ababcbEigDen r (ababcbLowerLam r) ≠ 0 := by
  by_cases hcrit : r = ababcbCritR
  · subst hcrit; rw [ne_eq, ababcbEigDen_ababcbCritR_eq_zero_iff]
    exact ababcbMiddleLam_ababcbCritR.2.1.ne
  · exact ababcbEigDen_ne_zero_of_ne_critR ⟨hr.1, hr.2.trans ababcbSpecSplitR_mem_Ioo.2⟩
      hcrit (ababcbCharPolyNum_ababcbLowerLam hr)

/-- On `(0, 1)`, `ababcbEigDen r (ababcbUpperLam r)` is everywhere nonzero. -/
theorem ababcbEigDen_ababcbUpperLam_ne_zero {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ababcbEigDen r (ababcbUpperLam r) ≠ 0 := by
  by_cases hcrit : r = ababcbCritR
  · subst hcrit; rw [ne_eq, ababcbEigDen_ababcbCritR_eq_zero_iff]
    exact ababcbMiddleLam_ababcbCritR.2.2.ne'
  · exact ababcbEigDen_ne_zero_of_ne_critR hr hcrit (ababcbCharPolyNum_ababcbUpperLam hr)

private lemma ababcbOp_vec_sub_smul_entries (r lam u v : ℝ) :
    let q : EuclideanSpace ℝ (Fin 3) := !₂[-1, u, v]
    let d := ababcbOp r q - lam • q
    d 0 = ((r - 1) ^ 3 * (r ^ 3 - 3 * r ^ 2 - 5 * r - 9) / 64) * (-1) +
        ((r - 1) ^ 2 * (r ^ 3 - r ^ 2 + 7 * r + 9) / 32) * u +
        ((r + 1) ^ 2 / 4) * v - lam * (-1) ∧
      d 1 = (-r * (r ^ 5 - 7 * r ^ 4 + 10 * r ^ 3 + 18 * r ^ 2 + 5 * r + 5) / 32) * (-1) +
        (-r * (r ^ 4 - 4 * r ^ 3 + 10 * r ^ 2 + 4 * r + 5) / 16) * u +
        (-r * (r + 1) / 2) * v - lam * u ∧
      d 2 = ((r + 1) ^ 2 * (r ^ 4 - 12 * r ^ 3 + 42 * r ^ 2 - 20 * r + 5) / 64) * (-1) +
        ((r - 1) ^ 3 * (r ^ 2 - 4 * r - 5) / 32) * u +
        ((r - 1) ^ 2 / 4) * v - lam * v := by
  intro q d
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [d, q, ababcbOp_def, toLpLin_apply, ababcbMatrix_entries] <;> ring

/-- For `r ∈ (0, 1)`, if `ababcbCharPolyNum r lam = 0` and `ababcbEigDen r lam ≠ 0`, then
`ababcbInitVel r lam` is an eigenvector of `ababcbOp r` with eigenvalue `lam`. -/
theorem ababcbOp_ababcbInitVel {r lam : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hcp : ababcbCharPolyNum r lam = 0) (hden : ababcbEigDen r lam ≠ 0) :
    ababcbOp r (ababcbInitVel r lam) = lam • ababcbInitVel r lam := by
  have hr1 : r + 1 ≠ 0 := by linarith [hr.1]
  rw [← sub_eq_zero, ababcbInitVel_def]
  set d := ababcbOp r !₂[-1, ababcbU r lam, ababcbV r lam] -
    lam • !₂[-1, ababcbU r lam, ababcbV r lam]
  obtain ⟨hd0, hd1, hd2⟩ := ababcbOp_vec_sub_smul_entries r lam (ababcbU r lam) (ababcbV r lam)
  have h0 : d 0 = 0 := by
    change (ababcbOp r !₂[-1, ababcbU r lam, ababcbV r lam] -
      lam • !₂[-1, ababcbU r lam, ababcbV r lam]) 0 = 0
    rw [hd0, ababcbU_apply, ababcbV_apply]; field_simp [hr1, hden]; rw [ababcbEigDen_apply]; ring
  have h1 : d 1 = 0 := by
    change (ababcbOp r !₂[-1, ababcbU r lam, ababcbV r lam] -
      lam • !₂[-1, ababcbU r lam, ababcbV r lam]) 1 = 0
    rw [hd1, ababcbU_apply, ababcbV_apply]; field_simp [hr1, hden]; rw [ababcbEigDen_apply]; ring
  have h2 : d 2 = 0 := by
    change (ababcbOp r !₂[-1, ababcbU r lam, ababcbV r lam] -
      lam • !₂[-1, ababcbU r lam, ababcbV r lam]) 2 = 0
    have h2_eq : ((r + 1) ^ 2 * (r ^ 4 - 12 * r ^ 3 + 42 * r ^ 2 - 20 * r + 5) / 64) * (-1) +
        ((r - 1) ^ 3 * (r ^ 2 - 4 * r - 5) / 32) * ababcbU r lam +
        ((r - 1) ^ 2 / 4) * ababcbV r lam - lam * ababcbV r lam =
        ababcbCharPolyNum r lam / (4 * (r + 1) ^ 2 * ababcbEigDen r lam) := by
      rw [ababcbU_apply, ababcbV_apply, ababcbCharPolyNum_apply, ababcbTraceNum_apply,
        ababcbQuadNum_apply]
      field_simp [hr1, hden]; rw [ababcbEigDen_apply]; ring
    rw [hd2, h2_eq, hcp, zero_div]
  ext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Uniqueness of the normalized eigenvector coordinates
`(u, v) = (ababcbU r lam, ababcbV r lam)`. -/
theorem eq_ababcbU_and_ababcbV_of_eigenvec {r lam u v : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hden : ababcbEigDen r lam ≠ 0)
    (heig : ababcbOp r !₂[-1, u, v] = lam • !₂[-1, u, v]) :
    u = ababcbU r lam ∧ v = ababcbV r lam := by
  have hr1 : r + 1 ≠ 0 := by linarith [hr.1]
  have hsub : ababcbOp r !₂[-1, u, v] - lam • !₂[-1, u, v] = 0 := sub_eq_zero.mpr heig
  obtain ⟨hd0, hd1, _⟩ := ababcbOp_vec_sub_smul_entries r lam u v
  have h0 : (ababcbOp r !₂[-1, u, v] - lam • !₂[-1, u, v]) 0 = 0 := by rw [hsub]; rfl
  have h1 : (ababcbOp r !₂[-1, u, v] - lam • !₂[-1, u, v]) 1 = 0 := by rw [hsub]; rfl
  rw [hd0] at h0; rw [hd1] at h1
  have hu : u = ababcbU r lam := by
    have heq : 2 * (r + 1) * ababcbEigDen r lam * (u - ababcbU r lam) =
        -16 * r * (((r - 1) ^ 3 * (r ^ 3 - 3 * r ^ 2 - 5 * r - 9) / 64) * (-1) +
            ((r - 1) ^ 2 * (r ^ 3 - r ^ 2 + 7 * r + 9) / 32) * u +
            ((r + 1) ^ 2 / 4) * v - lam * (-1)) -
          8 * (r + 1) * ((-r * (r ^ 5 - 7 * r ^ 4 + 10 * r ^ 3 + 18 * r ^ 2 + 5 * r + 5) / 32) *
              (-1) +
            (-r * (r ^ 4 - 4 * r ^ 3 + 10 * r ^ 2 + 4 * r + 5) / 16) * u +
            (-r * (r + 1) / 2) * v - lam * u) := by
      rw [ababcbU_apply]; field_simp [hr1, hden]; rw [ababcbEigDen_apply]; ring
    rw [h0, h1, mul_zero, mul_zero, sub_zero] at heq
    exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left
      (mul_ne_zero (mul_ne_zero two_ne_zero hr1) hden))
  have hv : v = ababcbV r lam := by
    rw [hu] at h0
    have heq : (r + 1) ^ 2 / 4 * (v - ababcbV r lam) =
        ((r - 1) ^ 3 * (r ^ 3 - 3 * r ^ 2 - 5 * r - 9) / 64) * (-1) +
          ((r - 1) ^ 2 * (r ^ 3 - r ^ 2 + 7 * r + 9) / 32) * ababcbU r lam +
          ((r + 1) ^ 2 / 4) * v - lam * (-1) := by
      rw [ababcbU_apply, ababcbV_apply]; field_simp [hr1, hden]; rw [ababcbEigDen_apply]; ring
    rw [h0] at heq
    exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left
      (div_ne_zero (pow_ne_zero 2 hr1) (by norm_num)))
  exact ⟨hu, hv⟩

/-- Normalized eigenvector uniqueness in vector form. -/
theorem eq_ababcbInitVel_of_eigenvec {r lam u v : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hden : ababcbEigDen r lam ≠ 0)
    (heig : ababcbOp r !₂[-1, u, v] = lam • !₂[-1, u, v]) :
    !₂[-1, u, v] = ababcbInitVel r lam := by
  obtain ⟨hu, hv⟩ := eq_ababcbU_and_ababcbV_of_eigenvec hr hden heig
  rw [hu, hv, ababcbInitVel_def]

end Eigenvectors

end Papers.arxiv_2411_10324
