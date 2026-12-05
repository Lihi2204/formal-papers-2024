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
public import Papers.arxiv_2411_10324.PatternAbabcb.Homography
public import Papers.arxiv_2411_10324.PatternAbabcb.Certificates
public import Papers.arxiv_2411_10324.PatternAbabcb.CipraThresholds
public import PaperLib.Algebra.Polynomial.RealCubic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import PaperLib.Algebra.Polynomial.SturmInterval
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Spectral and Eigenvector Theory for the `abcab` Return Matrix

Matrix `abcabMatrix r = B * A * C * B * A`, linear operator `abcabOp r`, scaled characteristic
polynomial `abcabCp32 r`, unique eigenvector coordinates `(abcabU, abcabV)`, complete root
trichotomy `abcabLowerLam`, `abcabUpperLam` on `(0, cipraMaxR2)` (`3 - 2√2`), and branch
continuity on `(0, cipraMaxR2)`.

All results hold under standard Lean axioms.

## Source correspondence

- `asymmetric_patterns_eleni.tex` (`arXiv:2411.10324`):
  Remark on the infeasibility of self-similar `abcab` trajectories (lines 321–326).

## Formalization Notes

None.
-/

public section

open Matrix WithLp

namespace Papers.arxiv_2411_10324

section AbcabMatrixAndSpectrum

/-- Five-collision return matrix $M = B A C B A$ for the `abcab` pattern. -/
noncomputable def abcabMatrix (r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  collisionMatrixB r * collisionMatrixA r * collisionMatrixC r *
    collisionMatrixB r * collisionMatrixA r
theorem abcabMatrix_def (r : ℝ) : abcabMatrix r = collisionMatrixB r * collisionMatrixA r *
    collisionMatrixC r * collisionMatrixB r * collisionMatrixA r := by rfl

/-- Explicit $3 \times 3$ matrix entries of `abcabMatrix r`. -/
theorem abcabMatrix_entries (r : ℝ) :
    abcabMatrix r = Matrix.of
      ![![(r - 1) ^ 2 * (r ^ 2 + 1) / 8, (r - 1) ^ 2 * (r + 1) / 4, (r + 1) ^ 2 / 4],
        ![-r * (r - 1) ^ 2 * (r + 1) / 4, -r * (r ^ 2 + 1) / 2, -r * (r + 1) / 2],
        ![(r + 1) ^ 2 * (r ^ 2 - 4 * r + 1) / 8, (r - 1) ^ 2 * (r + 1) / 4, (r - 1) ^ 2 / 4]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [abcabMatrix_def, collisionMatrixA_def, collisionMatrixB_def, collisionMatrixC_def,
      Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- Linear return operator `abcabOp r` for the `abcab` pattern. -/
noncomputable def abcabOp (r : ℝ) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Matrix.toEuclideanLin (abcabMatrix r)
theorem abcabOp_def (r : ℝ) : abcabOp r = Matrix.toEuclideanLin (abcabMatrix r) := by rfl

theorem abcabOp_eq_comp (r : ℝ) :
    abcabOp r = collisionOp r .b ∘ₗ collisionOp r .a ∘ₗ collisionOp r .c ∘ₗ
      collisionOp r .b ∘ₗ collisionOp r .a := by
  rw [abcabOp_def, abcabMatrix_def]
  simp only [collisionOp_def, collisionMatrix_a, collisionMatrix_b, collisionMatrix_c,
    ← Matrix.toLpLin_mul_same, Matrix.mul_assoc]

/-- Determinant of `abcabMatrix r` equals `-r ^ 5` (product of five `-r` collision matrices). -/
@[simp] theorem det_abcabMatrix (r : ℝ) : (abcabMatrix r).det = -r ^ 5 := by
  rw [abcabMatrix_def]
  simp only [Matrix.det_mul, det_collisionMatrixA, det_collisionMatrixB, det_collisionMatrixC]
  ring

@[simp] theorem det_abcabOp (r : ℝ) : (abcabOp r).det = -r ^ 5 := by
  rw [abcabOp_def, LinearMap.det_toLpLin, det_abcabMatrix]

/-- Scaled characteristic polynomial `32 * det(λ I - B A C B A)` for `abcab`. -/
noncomputable def abcabCp32 (r lam : ℝ) : ℝ :=
  32 * lam ^ 3 + (-4 * r ^ 4 + 24 * r ^ 3 - 16 * r ^ 2 + 40 * r - 12) * lam ^ 2 +
    (-12 * r ^ 5 + 40 * r ^ 4 - 16 * r ^ 3 + 24 * r ^ 2 - 4 * r) * lam + 32 * r ^ 5
theorem abcabCp32_def : abcabCp32 = fun r lam : ℝ ↦
    32 * lam ^ 3 + (-4 * r ^ 4 + 24 * r ^ 3 - 16 * r ^ 2 + 40 * r - 12) * lam ^ 2 +
      (-12 * r ^ 5 + 40 * r ^ 4 - 16 * r ^ 3 + 24 * r ^ 2 - 4 * r) * lam + 32 * r ^ 5 := by rfl
@[simp, grind =] theorem abcabCp32_apply (r lam : ℝ) : abcabCp32 r lam =
    32 * lam ^ 3 + (-4 * r ^ 4 + 24 * r ^ 3 - 16 * r ^ 2 + 40 * r - 12) * lam ^ 2 +
      (-12 * r ^ 5 + 40 * r ^ 4 - 16 * r ^ 3 + 24 * r ^ 2 - 4 * r) * lam + 32 * r ^ 5 := by rfl

theorem charpoly_eval_abcabMatrix (r lam : ℝ) :
    32 * (abcabMatrix r).charpoly.eval lam = abcabCp32 r lam := by
  rw [Matrix.eval_charpoly, abcabMatrix_entries, Matrix.det_fin_three]
  simp [abcabCp32_apply]; ring

private lemma abcab_toEuclid_iff (M : Matrix (Fin 3) (Fin 3) ℝ) (lam : ℝ)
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
      lam • WithLp.ofLp q := by ext i; simp [Matrix.mulVec_diagonal]
  rw [hsmul, sub_eq_zero, eq_comm]

theorem abcabCp32_eq_zero_iff_exists_eigenvec (r lam : ℝ) :
    abcabCp32 r lam = 0 ↔ ∃ q : EuclideanSpace ℝ (Fin 3), q ≠ 0 ∧ abcabOp r q = lam • q := by
  have hdet : abcabCp32 r lam = 0 ↔ (Matrix.scalar (Fin 3) lam - abcabMatrix r).det = 0 := by
    rw [← charpoly_eval_abcabMatrix, mul_eq_zero]
    simp [Matrix.eval_charpoly]
  rw [hdet, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨v, hv, hmul⟩
    refine ⟨WithLp.toLp 2 v, fun h0 ↦ hv (by simpa using congrArg WithLp.ofLp h0), ?_⟩
    rw [abcabOp_def, abcab_toEuclid_iff]; simpa using hmul
  · rintro ⟨q, hq, heig⟩
    rw [abcabOp_def, abcab_toEuclid_iff] at heig
    exact ⟨WithLp.ofLp q, fun h0 ↦ hq (by ext i; simpa using congrFun h0 i), heig⟩

/-- Eigenvector denominator `2 * (r + 1) * (λ + r^2)`, strictly positive for `r > 0, λ > 0`. -/
noncomputable def abcabEigDen (r lam : ℝ) : ℝ := 2 * (r + 1) * (lam + r ^ 2)
@[simp, grind =] theorem abcabEigDen_apply (r lam : ℝ) :
    abcabEigDen r lam = 2 * (r + 1) * (lam + r ^ 2) := by rfl

theorem abcabEigDen_pos {r lam : ℝ} (hr : 0 < r) (hlam : 0 < lam) : 0 < abcabEigDen r lam := by
  rw [abcabEigDen_apply]; positivity

/-- Second coordinate `u` of the `abcab` eigenvector `!₂[-1, u, v]`. -/
noncomputable def abcabU (r lam : ℝ) : ℝ :=
  r * (r * (r - 1) ^ 2 + 4 * lam) / (2 * (r + 1) * (lam + r ^ 2))
theorem abcabU_def : abcabU = fun r lam : ℝ ↦
    r * (r * (r - 1) ^ 2 + 4 * lam) / (2 * (r + 1) * (lam + r ^ 2)) := by rfl
@[simp, grind =] theorem abcabU_apply (r lam : ℝ) : abcabU r lam =
    r * (r * (r - 1) ^ 2 + 4 * lam) / (2 * (r + 1) * (lam + r ^ 2)) := by rfl

/-- Numerator polynomial for `v` in the `abcab` eigenvector `!₂[-1, u, v]`. -/
noncomputable def abcabVNum (r lam : ℝ) : ℝ :=
  2 * r ^ 5 + r ^ 4 * lam - 4 * r ^ 4 - 6 * r ^ 3 * lam + 2 * r ^ 3 + 2 * r ^ 2 * lam -
    6 * r * lam - 8 * lam ^ 2 + lam
@[simp, grind =] theorem abcabVNum_apply (r lam : ℝ) : abcabVNum r lam =
    2 * r ^ 5 + r ^ 4 * lam - 4 * r ^ 4 - 6 * r ^ 3 * lam + 2 * r ^ 3 + 2 * r ^ 2 * lam -
      6 * r * lam - 8 * lam ^ 2 + lam := by rfl

/-- Third coordinate `v` of the `abcab` eigenvector `!₂[-1, u, v]`. -/
noncomputable def abcabV (r lam : ℝ) : ℝ :=
  abcabVNum r lam / (2 * (r + 1) ^ 2 * (lam + r ^ 2))
theorem abcabV_def : abcabV = fun r lam : ℝ ↦
    abcabVNum r lam / (2 * (r + 1) ^ 2 * (lam + r ^ 2)) := by rfl
@[simp, grind =] theorem abcabV_apply (r lam : ℝ) : abcabV r lam =
    abcabVNum r lam / (2 * (r + 1) ^ 2 * (lam + r ^ 2)) := by rfl

private lemma abcabOp_vec_sub_smul (r lam u v : ℝ) :
    let q : EuclideanSpace ℝ (Fin 3) := !₂[-1, u, v]
    let d := abcabOp r q - lam • q
    d 0 = ((r - 1) ^ 2 * (r ^ 2 + 1) / 8) * (-1) + ((r - 1) ^ 2 * (r + 1) / 4) * u +
        ((r + 1) ^ 2 / 4) * v - lam * (-1) ∧
      d 1 = (-r * (r - 1) ^ 2 * (r + 1) / 4) * (-1) + (-r * (r ^ 2 + 1) / 2) * u +
        (-r * (r + 1) / 2) * v - lam * u ∧
      d 2 = ((r + 1) ^ 2 * (r ^ 2 - 4 * r + 1) / 8) * (-1) + ((r - 1) ^ 2 * (r + 1) / 4) * u +
        ((r - 1) ^ 2 / 4) * v - lam * v := by
  intro q d; refine ⟨?_, ?_, ?_⟩ <;>
    simp [d, q, abcabOp_def, toLpLin_apply, abcabMatrix_entries] <;> ring

/-- `!₂[-1, abcabU r lam, abcabV r lam]` is a `lam`-eigenvector of `abcabOp r` when
`abcabCp32 r lam = 0`, `0 < r`, and `0 < lam`. -/
theorem abcabOp_initVel {r lam : ℝ} (hr : 0 < r) (hlam : 0 < lam)
    (hcp : abcabCp32 r lam = 0) :
    abcabOp r !₂[-1, abcabU r lam, abcabV r lam] = lam • !₂[-1, abcabU r lam, abcabV r lam] := by
  have hr1 : r + 1 ≠ 0 := by linarith
  have hlr : lam + r ^ 2 ≠ 0 := by positivity
  rw [← sub_eq_zero]
  set d := abcabOp r !₂[-1, abcabU r lam, abcabV r lam] -
    lam • !₂[-1, abcabU r lam, abcabV r lam]
  obtain ⟨hd0, hd1, hd2⟩ := abcabOp_vec_sub_smul r lam (abcabU r lam) (abcabV r lam)
  have h0 : d 0 = 0 := by
    change (abcabOp r !₂[-1, abcabU r lam, abcabV r lam] -
      lam • !₂[-1, abcabU r lam, abcabV r lam]) 0 = 0
    rw [hd0, abcabU_apply, abcabV_apply, abcabVNum_apply]
    field_simp [hr1, hlr]; ring
  have h1 : d 1 = 0 := by
    change (abcabOp r !₂[-1, abcabU r lam, abcabV r lam] -
      lam • !₂[-1, abcabU r lam, abcabV r lam]) 1 = 0
    rw [hd1, abcabU_apply, abcabV_apply, abcabVNum_apply]
    field_simp [hr1, hlr]; ring
  have h2 : d 2 = 0 := by
    change (abcabOp r !₂[-1, abcabU r lam, abcabV r lam] -
      lam • !₂[-1, abcabU r lam, abcabV r lam]) 2 = 0
    have hid : (abcabOp r !₂[-1, abcabU r lam, abcabV r lam] -
          lam • !₂[-1, abcabU r lam, abcabV r lam]) 2 =
          abcabCp32 r lam / (8 * (r + 1) ^ 2 * (lam + r ^ 2)) := by
      rw [hd2, abcabU_apply, abcabV_apply, abcabVNum_apply, abcabCp32_apply]
      field_simp [hr1, hlr]; ring
    rw [hid, hcp, zero_div]
  ext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Uniqueness of `(u, v) = (abcabU r lam, abcabV r lam)` for any `abcabOp r` eigenvector
`!₂[-1, u, v]` with `0 < r` and `0 < lam`. -/
theorem eq_abcabU_and_abcabV_of_eigenvec {r lam u v : ℝ} (hr : 0 < r) (hlam : 0 < lam)
    (heig : abcabOp r !₂[-1, u, v] = lam • !₂[-1, u, v]) :
    u = abcabU r lam ∧ v = abcabV r lam := by
  have hr1 : r + 1 ≠ 0 := by linarith
  have hlr : lam + r ^ 2 ≠ 0 := by positivity
  have hsub : abcabOp r !₂[-1, u, v] - lam • !₂[-1, u, v] = 0 := sub_eq_zero.mpr heig
  obtain ⟨hd0, hd1, _⟩ := abcabOp_vec_sub_smul r lam u v
  have h0 : (abcabOp r !₂[-1, u, v] - lam • !₂[-1, u, v]) 0 = 0 := by rw [hsub]; rfl
  have h1 : (abcabOp r !₂[-1, u, v] - lam • !₂[-1, u, v]) 1 = 0 := by rw [hsub]; rfl
  rw [hd0] at h0; rw [hd1] at h1
  have hu : u = abcabU r lam := by
    have heq : 2 * (r + 1) * (lam + r ^ 2) * (u - abcabU r lam) =
        -(4 * r * (((r - 1) ^ 2 * (r ^ 2 + 1) / 8) * (-1) +
            ((r - 1) ^ 2 * (r + 1) / 4) * u + ((r + 1) ^ 2 / 4) * v - lam * (-1)) +
          2 * (r + 1) * ((-r * (r - 1) ^ 2 * (r + 1) / 4) * (-1) +
            (-r * (r ^ 2 + 1) / 2) * u + (-r * (r + 1) / 2) * v - lam * u)) := by
      rw [abcabU_apply]; field_simp [hr1, hlr]; ring
    rw [h0, h1, mul_zero, mul_zero, add_zero, neg_zero] at heq
    exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left (abcabEigDen_pos hr hlam).ne')
  have hv : v = abcabV r lam := by
    rw [hu] at h0
    have heq : (r + 1) ^ 2 / 4 * (v - abcabV r lam) =
        ((r - 1) ^ 2 * (r ^ 2 + 1) / 8) * (-1) +
          ((r - 1) ^ 2 * (r + 1) / 4) * abcabU r lam +
          ((r + 1) ^ 2 / 4) * v - lam * (-1) := by
      rw [abcabU_apply, abcabV_apply, abcabVNum_apply]; field_simp [hr1, hlr]; ring
    rw [h0] at heq
    exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left
      (div_ne_zero (pow_ne_zero 2 hr1) (by norm_num)))
  exact ⟨hu, hv⟩

private lemma abcabCp32_shifted_one (r lam : ℝ) :
    abcabCp32 r lam = 32 * (lam - 1) ^ 3 +
      (84 + 40 * r - 16 * r ^ 2 + 24 * r ^ 3 - 4 * r ^ 4) * (lam - 1) ^ 2 +
      (72 + 76 * r - 8 * r ^ 2 + 32 * r ^ 3 + 32 * r ^ 4 - 12 * r ^ 5) * (lam - 1) +
      (20 + 36 * r + 8 * r ^ 2 + 8 * r ^ 3 + 36 * r ^ 4 + 20 * r ^ 5) := by
  rw [abcabCp32_apply]; ring

/-- On `r ∈ (0, 1)`, `abcabCp32 r lam > 0` for all `lam ≥ 1`. -/
theorem abcabCp32_pos_of_ge_one {r lam : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hlam : 1 ≤ lam) :
    0 < abcabCp32 r lam := by
  rw [abcabCp32_shifted_one]
  have hr0 : 0 ≤ r := hr.1.le; have hr1 : r ≤ 1 := hr.2.le
  have ht : 0 ≤ lam - 1 := sub_nonneg.mpr hlam
  have hc2 : 0 < 84 + 40 * r - 16 * r ^ 2 + 24 * r ^ 3 - 4 * r ^ 4 := by
    have := pow_le_one₀ hr0 hr1 (n := 2); have := pow_le_one₀ hr0 hr1 (n := 4); nlinarith
  have hc1 : 0 < 72 + 76 * r - 8 * r ^ 2 + 32 * r ^ 3 + 32 * r ^ 4 - 12 * r ^ 5 := by
    have := pow_le_one₀ hr0 hr1 (n := 2); have := pow_le_one₀ hr0 hr1 (n := 5); nlinarith
  have hc0 : 0 < 20 + 36 * r + 8 * r ^ 2 + 8 * r ^ 3 + 36 * r ^ 4 + 20 * r ^ 5 := by positivity
  nlinarith [pow_nonneg ht 2, pow_nonneg ht 3]

private lemma cp32_at_half_r_neg {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) cipraMaxR2) :
    abcabCp32 r (r / 2) < 0 := by
  have hfac : abcabCp32 r (r / 2) =
      r ^ 2 * (-7 * r ^ 4 + 58 * r ^ 3 - 12 * r ^ 2 + 26 * r - 5) := by
    rw [abcabCp32_apply]; ring
  have hneg : -7 * r ^ 4 + 58 * r ^ 3 - 12 * r ^ 2 + 26 * r - 5 < 0 := by
    have hrcc : r ∈ Set.Icc ((0 : ℚ) : ℝ) ((Rat.divInt 17158 100000 : ℚ) : ℝ) := by
      simpa only [Rat.cast_zero, Rat.cast_divInt, Int.cast_ofNat] using
        ⟨hr.1.le, (hr.2.trans cipraMaxR2_bounds.2).le⟩
    have heval : ((Polynomial.ratListToPoly [-5, 26, -12, 58, -7]).map (Rat.castHom ℝ)).eval r =
        -7 * r ^ 4 + 58 * r ^ 3 - 12 * r ^ 2 + 26 * r - 5 := by
      simp [Polynomial.ratListToPoly_cons, Polynomial.ratListToPoly_nil]; ring
    rw [← heval]
    exact (Polynomial.polyNegOnIccBool_eq_true_iff [-5, 26, -12, 58, -7] 0
      (Rat.divInt 17158 100000)).mp (by decide) r hrcc
  rw [hfac]; exact mul_neg_of_pos_of_neg (sq_pos_of_pos hr.1) hneg

private lemma abcabCp32_at_zero_pos {r : ℝ} (hr : 0 < r) : 0 < abcabCp32 r 0 := by
  rw [abcabCp32_apply]; ring_nf; positivity

private lemma continuous_abcabCp32_r (lam : ℝ) : Continuous (fun r : ℝ ↦ abcabCp32 r lam) := by
  simp only [abcabCp32_apply]; fun_prop

private lemma continuous_abcabCp32_lam (r : ℝ) : Continuous (fun lam : ℝ ↦ abcabCp32 r lam) := by
  simp only [abcabCp32_apply]; fun_prop

private lemma abcabCp32_three_roots_of_mem_Ioo {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) cipraMaxR2) :
    ∃ l0 l1 l2 : ℝ, l0 < 0 ∧ 0 < l1 ∧ l1 < r / 2 ∧ r / 2 < l2 ∧ l2 < 1 ∧
      {lam : ℝ | abcabCp32 r lam = 0} = {l0, l1, l2} := by
  have hr01 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans cipraMaxR2_lt_one⟩
  have hc := continuous_abcabCp32_lam r
  have h0 : 0 < abcabCp32 r 0 := abcabCp32_at_zero_pos hr.1
  have hr2 : abcabCp32 r (r / 2) < 0 := cp32_at_half_r_neg hr
  have h1 : 0 < abcabCp32 r 1 := abcabCp32_pos_of_ge_one hr01 le_rfl
  obtain ⟨M, hM_neg, hM⟩ : ∃ M : ℝ, M < 0 ∧ abcabCp32 r M < 0 := by
    let c2 : ℝ := -4 * r ^ 4 + 24 * r ^ 3 - 16 * r ^ 2 + 40 * r - 12
    let c1 : ℝ := -12 * r ^ 5 + 40 * r ^ 4 - 16 * r ^ 3 + 24 * r ^ 2 - 4 * r
    let c0 : ℝ := 32 * r ^ 5
    let B : ℝ := |c2| + |c1| + |c0| + 1
    have hB_pos : 0 < B := by
      dsimp [B]; linarith [abs_nonneg c2, abs_nonneg c1, abs_nonneg c0]
    refine ⟨-(B + 1), by linarith, ?_⟩
    set M := -(B + 1)
    have hM1 : 1 ≤ -M := by dsimp [M, B]; linarith [abs_nonneg c2, abs_nonneg c1, abs_nonneg c0]
    have hc2_le : c2 ≤ B := by dsimp [B]; linarith [le_abs_self c2, abs_nonneg c1, abs_nonneg c0]
    have hc1_ge : -B ≤ c1 := by dsimp [B]; linarith [neg_abs_le c1, abs_nonneg c2, abs_nonneg c0]
    have hc0_le : c0 ≤ B := by dsimp [B]; linarith [le_abs_self c0, abs_nonneg c2, abs_nonneg c1]
    have hc_mul : c2 * M ^ 2 ≤ B * (-M) ^ 2 := by
      rw [show (-M) ^ 2 = M ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right hc2_le (sq_nonneg M)
    have hc1_mul : c1 * M ≤ B * (-M) := by
      have hsub : 0 ≤ (B + c1) * (-M) := mul_nonneg (by linarith) (by linarith)
      linarith
    have hcub : (-M) ^ 3 ≥ B * (-M) ^ 2 + B * (-M) + B := by
      have hm_gt : B < -M := by dsimp [M]; linarith
      have hsq : B * (-M) ^ 2 + B * (-M) + B < (-M) ^ 3 + (-M) * (-M) + (-M) := by nlinarith
      nlinarith
    rw [abcabCp32_apply]
    change 32 * M ^ 3 + c2 * M ^ 2 + c1 * M + c0 < 0
    have h32 : 32 * M ^ 3 = -32 * (-M) ^ 3 := by ring
    nlinarith
  obtain ⟨l0, hl0_m, hl0_z⟩ := intermediate_value_Icc hM_neg.le hc.continuousOn ⟨hM.le, h0.le⟩
  obtain ⟨l1, hl1_m, hl1_z⟩ := intermediate_value_Icc' (half_pos hr.1).le hc.continuousOn
    ⟨hr2.le, h0.le⟩
  obtain ⟨l2, hl2_m, hl2_z⟩ := intermediate_value_Icc (by linarith [hr01.2] : r / 2 ≤ 1)
    hc.continuousOn ⟨hr2.le, h1.le⟩
  have hl0_lt : l0 < 0 := lt_of_le_of_ne hl0_m.2 fun h ↦ by rw [h] at hl0_z; linarith
  have hl1_pos : 0 < l1 := lt_of_le_of_ne hl1_m.1 fun h ↦ by rw [← h] at hl1_z; linarith
  have hl1_lt : l1 < r / 2 := lt_of_le_of_ne hl1_m.2 fun h ↦ by rw [h] at hl1_z; linarith
  have hl2_gt : r / 2 < l2 := lt_of_le_of_ne hl2_m.1 fun h ↦ by rw [← h] at hl2_z; linarith
  have hl2_lt : l2 < 1 := lt_of_le_of_ne hl2_m.2 fun h ↦ by rw [h] at hl2_z; linarith
  let P : Polynomial ℝ :=
    Polynomial.C 32 * Polynomial.X ^ 3 +
      Polynomial.C (-4 * r ^ 4 + 24 * r ^ 3 - 16 * r ^ 2 + 40 * r - 12) * Polynomial.X ^ 2 +
      Polynomial.C (-12 * r ^ 5 + 40 * r ^ 4 - 16 * r ^ 3 + 24 * r ^ 2 - 4 * r) * Polynomial.X +
      Polynomial.C (32 * r ^ 5)
  have hP_eval (y : ℝ) : P.eval y = abcabCp32 r y := by simp [P, abcabCp32_apply]
  have hP_deg : P.natDegree ≤ 3 := by dsimp [P]; compute_degree!
  have hP_ne : P ≠ 0 := fun h0' ↦ by
    have := congrArg (fun p : Polynomial ℝ ↦ p.eval 0) h0'
    rw [Polynomial.eval_zero, hP_eval] at this; linarith
  have hsub : {lam : ℝ | abcabCp32 r lam = 0} = {l0, l1, l2} := by
    ext y; rw [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hy ↦ ?_, ?_⟩
    · by_contra hnot
      have hy0 : y ≠ l0 := fun h ↦ hnot (Or.inl h)
      have hy1 : y ≠ l1 := fun h ↦ hnot (Or.inr (Or.inl h))
      have hy2 : y ≠ l2 := fun h ↦ hnot (Or.inr (Or.inr h))
      have h01_ne : l0 ≠ l1 := (hl0_lt.trans hl1_pos).ne
      have h02_ne : l0 ≠ l2 := (hl0_lt.trans (hl1_pos.trans (hl1_lt.trans hl2_gt))).ne
      have h12_ne : l1 ≠ l2 := (hl1_lt.trans hl2_gt).ne
      have h4 : ({l0, l1, l2, y} : Finset ℝ).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [h01_ne, h02_ne, hy0.symm]),
          Finset.card_insert_of_notMem (by simp [h12_ne, hy1.symm]),
          Finset.card_pair hy2.symm]
      have hle : ({l0, l1, l2, y} : Finset ℝ).card ≤ P.roots.toFinset.card := by
        refine Finset.card_le_card fun z hz ↦ ?_
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def, hP_eval]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> assumption
      have := h4.symm.trans_le (hle.trans ((Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' P).trans hP_deg)))
      omega
    · rintro (rfl | rfl | rfl) <;> assumption
  exact ⟨l0, l1, l2, hl0_lt, hl1_pos, hl1_lt, hl2_gt, hl2_lt, hsub⟩

/-- Lower positive eigenvalue branch of `abcabOp r` on `(0, cipraMaxR2)`. -/
noncomputable def abcabLowerLam (r : ℝ) : ℝ := sInf {lam : ℝ | 0 < lam ∧ abcabCp32 r lam = 0}
theorem abcabLowerLam_def (r : ℝ) :
    abcabLowerLam r = sInf {lam : ℝ | 0 < lam ∧ abcabCp32 r lam = 0} := by rfl

/-- Upper positive eigenvalue branch of `abcabOp r` on `(0, cipraMaxR2)`. -/
noncomputable def abcabUpperLam (r : ℝ) : ℝ := sSup {lam : ℝ | abcabCp32 r lam = 0}
theorem abcabUpperLam_def (r : ℝ) :
    abcabUpperLam r = sSup {lam : ℝ | abcabCp32 r lam = 0} := by rfl

/-- Complete characterization of positive roots of `abcabCp32 r` on `(0, cipraMaxR2)`. -/
theorem abcabCp32_roots_trichotomy {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) cipraMaxR2) :
    0 < abcabLowerLam r ∧ abcabLowerLam r < r / 2 ∧
      r / 2 < abcabUpperLam r ∧ abcabUpperLam r < 1 ∧
      abcabCp32 r (abcabLowerLam r) = 0 ∧ abcabCp32 r (abcabUpperLam r) = 0 ∧
      ∀ lam : ℝ, 0 < lam → abcabCp32 r lam = 0 →
        lam = abcabLowerLam r ∨ lam = abcabUpperLam r := by
  obtain ⟨l0, l1, l2, hl0, hl1_pos, hl1_lt, hl2_gt, hl2_lt, hset⟩ :=
    abcabCp32_three_roots_of_mem_Ioo hr
  have hcp1 : abcabCp32 r l1 = 0 := by
    change l1 ∈ {lam : ℝ | abcabCp32 r lam = 0}; rw [hset]; simp
  have hcp2 : abcabCp32 r l2 = 0 := by
    change l2 ∈ {lam : ℝ | abcabCp32 r lam = 0}; rw [hset]; simp
  have hpos_set : {lam : ℝ | 0 < lam ∧ abcabCp32 r lam = 0} = {l1, l2} := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hy_pos, hy_z⟩
      have hm : y ∈ ({l0, l1, l2} : Set ℝ) := by rw [← hset]; exact hy_z
      rcases hm with rfl | rfl | rfl <;> [linarith; exact Or.inl rfl; exact Or.inr rfl]
    · rintro (rfl | rfl)
      · exact ⟨hl1_pos, hcp1⟩
      · exact ⟨(half_pos hr.1).trans hl2_gt, hcp2⟩
  have hlo : abcabLowerLam r = l1 := by
    rw [abcabLowerLam_def, hpos_set]
    exact le_antisymm (csInf_le ⟨l1, by rintro x (rfl | rfl) <;> linarith⟩ (by simp))
      (le_csInf (by simp) (by rintro x (rfl | rfl) <;> linarith))
  have hup : abcabUpperLam r = l2 := by
    rw [abcabUpperLam_def, hset]
    exact le_antisymm (csSup_le (by simp) (by rintro x (rfl | rfl | rfl) <;> linarith))
      (le_csSup ⟨l2, by rintro x (rfl | rfl | rfl) <;> linarith⟩ (by simp))
  refine ⟨hlo ▸ hl1_pos, hlo ▸ hl1_lt, hup ▸ hl2_gt, hup ▸ hl2_lt, hlo ▸ hcp1, hup ▸ hcp2, ?_⟩
  intro lam hpos hcp
  have hm : lam ∈ ({l1, l2} : Set ℝ) := by rw [← hpos_set]; exact ⟨hpos, hcp⟩
  rcases hm with rfl | rfl <;> [exact Or.inl hlo.symm; exact Or.inr hup.symm]

private lemma continuousOn_uniqueRoot_Ioo {F : ℝ → ℝ → ℝ} {a₀ b₀ : ℝ}
    (hFr : ∀ y, Continuous (fun r : ℝ ↦ F r y))
    (hFy : ∀ r, Continuous (fun y : ℝ ↦ F r y))
    {lo hi branch : ℝ → ℝ}
    (hlo : ContinuousOn lo (Set.Ioo a₀ b₀)) (hhi : ContinuousOn hi (Set.Ioo a₀ b₀))
    (hmem : ∀ r ∈ Set.Ioo a₀ b₀, lo r < branch r ∧ branch r < hi r)
    (hsign : ∀ r ∈ Set.Ioo a₀ b₀, ∀ a b : ℝ,
      lo r < a → a < branch r → branch r < b → b < hi r → F r a * F r b < 0)
    (huniq : ∀ r ∈ Set.Ioo a₀ b₀, ∀ y : ℝ,
      lo r < y → y < hi r → F r y = 0 → y = branch r) :
    ContinuousOn branch (Set.Ioo a₀ b₀) := by
  rw [Metric.continuousOn_iff]
  intro r₀ hr₀ ε hε
  obtain ⟨hlo₀, hhi₀⟩ := hmem r₀ hr₀
  set a : ℝ := max ((lo r₀ + branch r₀) / 2) (branch r₀ - ε / 2)
  set b : ℝ := min ((branch r₀ + hi r₀) / 2) (branch r₀ + ε / 2)
  have hla : lo r₀ < a := lt_max_of_lt_left (by linarith)
  have ha_y : a < branch r₀ := max_lt (by linarith) (by linarith)
  have hy_b : branch r₀ < b := lt_min (by linarith) (by linarith)
  have hbh : b < hi r₀ := min_lt_of_left_lt (by linarith)
  have hprod₀ : F r₀ a * F r₀ b < 0 := hsign r₀ hr₀ a b hla ha_y hy_b hbh
  obtain ⟨δ₀, hδ₀_pos, _⟩ := Metric.isOpen_iff.mp isOpen_Ioo r₀ hr₀
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousOn_iff.mp hlo r₀ hr₀ (a - lo r₀) (by linarith)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousOn_iff.mp hhi r₀ hr₀ (hi r₀ - b) (by linarith)
  obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := Metric.continuousAt_iff.mp ((hFr a).mul (hFr b)).continuousAt
    (-(F r₀ a * F r₀ b) / 2) (by linarith)
  refine ⟨min (min δ₀ δ₁) (min δ₂ δ₃), by positivity, fun r hr hdist ↦ ?_⟩
  have hdist1 : dist r r₀ < δ₁ := hdist.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hdist2 : dist r r₀ < δ₂ := hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hdist3 : dist r r₀ < δ₃ := hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hlor : lo r < a := by
    have h1 := hδ₁ r hr hdist1; rw [Real.dist_eq, abs_lt] at h1; linarith
  have hhir : b < hi r := by
    have h2 := hδ₂ r hr hdist2; rw [Real.dist_eq, abs_lt] at h2; linarith
  have hprod : F r a * F r b < 0 := by
    have h3 := hδ₃ hdist3; dsimp at h3; rw [Real.dist_eq, abs_lt] at h3; linarith
  obtain ⟨y, hy_mem, hy_root⟩ : ∃ y ∈ Set.Icc a b, F r y = 0 := by
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul hprod.ne) with ha_neg | ha_pos
    · exact intermediate_value_Icc (ha_y.trans hy_b).le (hFy r).continuousOn
        ⟨ha_neg.le, (by nlinarith : 0 < F r b).le⟩
    · exact intermediate_value_Icc' (ha_y.trans hy_b).le (hFy r).continuousOn
        ⟨(by nlinarith : F r b < 0).le, ha_pos.le⟩
  have hy_eq : y = branch r :=
    huniq r hr y (lt_of_lt_of_le hlor hy_mem.1) (lt_of_le_of_lt hy_mem.2 hhir) hy_root
  rw [← hy_eq, Real.dist_eq, abs_lt]
  exact ⟨by linarith [hy_mem.1, le_max_right ((lo r₀ + branch r₀) / 2) (branch r₀ - ε / 2)],
    by linarith [hy_mem.2, min_le_right ((branch r₀ + hi r₀) / 2) (branch r₀ + ε / 2)]⟩

/-- Continuity of `abcabLowerLam` on `(0, cipraMaxR2)`. -/
theorem continuousOn_abcabLowerLam : ContinuousOn abcabLowerLam (Set.Ioo (0 : ℝ) cipraMaxR2) := by
  refine continuousOn_uniqueRoot_Ioo continuous_abcabCp32_r continuous_abcabCp32_lam
    continuousOn_const (by fun_prop : ContinuousOn (fun r : ℝ ↦ r / 2) (Set.Ioo 0 cipraMaxR2))
    (fun r hr ↦ ⟨(abcabCp32_roots_trichotomy hr).1, (abcabCp32_roots_trichotomy hr).2.1⟩)
    (fun r hr a b ha hal hlb hb ↦ ?_) (fun r hr y hlo hhi hy ↦ ?_)
  · obtain ⟨l0, l1, l2, hl0, hl1_pos, hl1_lt, hl2_gt, _, hset⟩ :=
      abcabCp32_three_roots_of_mem_Ioo hr
    have htri := abcabCp32_roots_trichotomy hr
    have hl1_eq : l1 = abcabLowerLam r := by
      rcases htri.2.2.2.2.2.2 l1 hl1_pos
        (by change l1 ∈ {lam | abcabCp32 r lam = 0}; rw [hset]; simp) with h | h
      · exact h
      · linarith [hl1_lt, htri.2.2.1]
    have hfa : 0 < abcabCp32 r a := by
      by_contra hle; push Not at hle
      obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc' ha.le (continuous_abcabCp32_lam r).continuousOn
        ⟨hle, (abcabCp32_at_zero_pos hr.1).le⟩
      have hm : c ∈ ({l0, l1, l2} : Set ℝ) := by rw [← hset]; exact hcz
      rcases hm with rfl | rfl | rfl <;> linarith [hc.1, hc.2]
    have hfb : abcabCp32 r b < 0 := by
      by_contra hge; push Not at hge
      obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc' hb.le (continuous_abcabCp32_lam r).continuousOn
        ⟨(cp32_at_half_r_neg hr).le, hge⟩
      have hm : c ∈ ({l0, l1, l2} : Set ℝ) := by rw [← hset]; exact hcz
      rcases hm with rfl | rfl | rfl <;> linarith [hc.1, hc.2]
    exact mul_neg_of_pos_of_neg hfa hfb
  · rcases (abcabCp32_roots_trichotomy hr).2.2.2.2.2.2 y hlo hy with rfl | rfl
    · rfl
    · linarith [(abcabCp32_roots_trichotomy hr).2.2.1]

/-- Continuity of `abcabUpperLam` on `(0, cipraMaxR2)`. -/
theorem continuousOn_abcabUpperLam : ContinuousOn abcabUpperLam (Set.Ioo (0 : ℝ) cipraMaxR2) := by
  refine continuousOn_uniqueRoot_Ioo continuous_abcabCp32_r continuous_abcabCp32_lam
    (by fun_prop : ContinuousOn (fun r : ℝ ↦ r / 2) (Set.Ioo 0 cipraMaxR2)) continuousOn_const
    (fun r hr ↦ ⟨(abcabCp32_roots_trichotomy hr).2.2.1, (abcabCp32_roots_trichotomy hr).2.2.2.1⟩)
    (fun r hr a b ha hau hub hb ↦ ?_) (fun r hr y hlo hhi hy ↦ ?_)
  · obtain ⟨l0, l1, l2, hl0, hl1_pos, hl1_lt, hl2_gt, hl2_lt, hset⟩ :=
      abcabCp32_three_roots_of_mem_Ioo hr
    have htri := abcabCp32_roots_trichotomy hr
    have hr01 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans cipraMaxR2_lt_one⟩
    have hl2_eq : l2 = abcabUpperLam r := by
      rcases htri.2.2.2.2.2.2 l2 ((half_pos hr.1).trans hl2_gt)
        (by change l2 ∈ {lam | abcabCp32 r lam = 0}; rw [hset]; simp) with h | h
      · linarith [htri.2.1, hl2_gt]
      · exact h
    have hfa : abcabCp32 r a < 0 := by
      by_contra hge; push Not at hge
      obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc ha.le (continuous_abcabCp32_lam r).continuousOn
        ⟨(cp32_at_half_r_neg hr).le, hge⟩
      have hm : c ∈ ({l0, l1, l2} : Set ℝ) := by rw [← hset]; exact hcz
      rcases hm with rfl | rfl | rfl <;> linarith [hc.1, hc.2, hr.1, hl1_lt]
    have hfb : 0 < abcabCp32 r b := by
      by_contra hle; push Not at hle
      obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc hb.le (continuous_abcabCp32_lam r).continuousOn
        ⟨hle, (abcabCp32_pos_of_ge_one hr01 le_rfl).le⟩
      have hm : c ∈ ({l0, l1, l2} : Set ℝ) := by rw [← hset]; exact hcz
      rcases hm with rfl | rfl | rfl <;> linarith [hc.1, hc.2, hr.1, hl1_lt]
    exact mul_neg_of_neg_of_pos hfa hfb
  · rcases (abcabCp32_roots_trichotomy hr).2.2.2.2.2.2 y ((half_pos hr.1).trans hlo) hy with
      rfl | rfl
    · linarith [(abcabCp32_roots_trichotomy hr).2.1]
    · rfl

end AbcabMatrixAndSpectrum

end Papers.arxiv_2411_10324
