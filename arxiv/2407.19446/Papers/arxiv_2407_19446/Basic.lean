module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianming Wang, Ke Wei, "Leave-One-Out
   Analysis for Nonconvex Robust Matrix Completion with General Thresholding Functions",
   arXiv:2407.19446 (v1), https://arxiv.org/abs/2407.19446v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.Optimization.MatrixCompletion.Basic
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Papers.arxiv_2407_19446.Observations

import PaperLib.Analysis.Matrix.MatrixSign.EckartYoung

/-!
# General Thresholding, RMC Model, and Algorithm 1 LOO Iterates (`arXiv:2407.19446v1`)

General thresholding properties `(P.1)`–`(P.3)`, verification for soft-thresholding and SCAD,
ground-truth RMC problem model (`RMCProblem`) with Assumption 1 incoherence and Assumption 3
outlier sparsity, transpose symmetry, and Algorithm 1 with its leave-one-out iterates and
perturbation errors.

## Main declarations

* `IsGeneralThreshold`, `matThreshold`, `scadThreshold`, `generalThreshold_softThreshold`,
  `generalThreshold_scad`: properties `(P.1)`–`(P.3)` and `\label{lem:general_threh}`.
* `RMCProblem`, `RMCProblem.transpose`, `RMCProblem.IsIncoherent`, `IsRowColSparse`,
  `IsOutlierSparse`: ground-truth SVD model, Assumptions 1 and 3, and transpose symmetry.
* `rmcThresholdParam`, `rmcSeq`, `rmcSeqS`, `rmcLooL`, `rmcLooS`, `rmcLooE1`, `rmcLooE2`,
  `rmcLooE`, `rmcSeq_eq_rmcLooL_zero`, `truncatedSVD_transpose_of_gap`: iterates.

## Source correspondence

Compiled source `main.tex` (`arXiv:2407.19446v1`):
* Section 1.2 (`Assumptions 1, 3`), Section 2.1 (`Algorithm 1`, `P.1`–`P.3`), Section 3
  (`Proof Outline`), and Appendix A.1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_19446

open Matrix
open scoped Matrix.Norms.Frobenius

/-! ### 1. General Thresholding Functions (`P.1`–`P.3` and Lemma 13) -/

section Thresholding

/-- General thresholding properties `(P.1)`–`(P.3)`: vanishing on $|x| \le \lambda$, global
$K$-Lipschitz continuity, and bounded bias $|T_\lambda(x) - x| \le B\lambda$. -/
def IsGeneralThreshold (T : ℝ → ℝ → ℝ) (K B : ℝ) : Prop :=
  0 < K ∧ 0 < B ∧
    (∀ {lam : ℝ}, 0 < lam → ∀ x, |x| ≤ lam → T lam x = 0) ∧
    (∀ {lam : ℝ}, 0 < lam → ∀ x y, |T lam x - T lam y| ≤ K * |x - y|) ∧
    (∀ {lam : ℝ}, 0 < lam → ∀ x, |T lam x - x| ≤ B * lam)

theorem isGeneralThreshold_def (T : ℝ → ℝ → ℝ) (K B : ℝ) :
    IsGeneralThreshold T K B ↔ 0 < K ∧ 0 < B ∧
      (∀ {lam : ℝ}, 0 < lam → ∀ x, |x| ≤ lam → T lam x = 0) ∧
      (∀ {lam : ℝ}, 0 < lam → ∀ x y, |T lam x - T lam y| ≤ K * |x - y|) ∧
      (∀ {lam : ℝ}, 0 < lam → ∀ x, |T lam x - x| ≤ B * lam) := Iff.rfl

@[simp] theorem isGeneralThreshold_iff (T : ℝ → ℝ → ℝ) (K B : ℝ) :
    IsGeneralThreshold T K B ↔ 0 < K ∧ 0 < B ∧
      (∀ {lam : ℝ}, 0 < lam → ∀ x, |x| ≤ lam → T lam x = 0) ∧
      (∀ {lam : ℝ}, 0 < lam → ∀ x y, |T lam x - T lam y| ≤ K * |x - y|) ∧
      (∀ {lam : ℝ}, 0 < lam → ∀ x, |T lam x - x| ≤ B * lam) := Iff.rfl

lemma IsGeneralThreshold.hK {T : ℝ → ℝ → ℝ} {K B : ℝ} (h : IsGeneralThreshold T K B) : 0 < K :=
  h.1

lemma IsGeneralThreshold.hB {T : ℝ → ℝ → ℝ} {K B : ℝ} (h : IsGeneralThreshold T K B) : 0 < B :=
  h.2.1

lemma IsGeneralThreshold.vanish {T : ℝ → ℝ → ℝ} {K B : ℝ} (h : IsGeneralThreshold T K B)
    {lam : ℝ} (hlam : 0 < lam) {x : ℝ} (hx : |x| ≤ lam) : T lam x = 0 :=
  h.2.2.1 hlam x hx

lemma IsGeneralThreshold.lipschitz {T : ℝ → ℝ → ℝ} {K B : ℝ} (h : IsGeneralThreshold T K B)
    {lam : ℝ} (hlam : 0 < lam) (x y : ℝ) : |T lam x - T lam y| ≤ K * |x - y| :=
  h.2.2.2.1 hlam x y

lemma IsGeneralThreshold.bias_bound {T : ℝ → ℝ → ℝ} {K B : ℝ} (h : IsGeneralThreshold T K B)
    {lam : ℝ} (hlam : 0 < lam) (x : ℝ) : |T lam x - x| ≤ B * lam :=
  h.2.2.2.2 hlam x

/-- Entrywise application of a scalar thresholding map $f : \mathbb{R} \to \mathbb{R}$ to a
matrix. -/
def matThreshold {m n : Type*} (f : ℝ → ℝ) (A : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ f (A i j)

theorem matThreshold_def {m n : Type*} (f : ℝ → ℝ) (A : Matrix m n ℝ) :
    matThreshold f A = Matrix.of fun i j ↦ f (A i j) := by rfl

@[simp] lemma matThreshold_apply {m n : Type*} (f : ℝ → ℝ) (A : Matrix m n ℝ) (i : m) (j : n) :
    matThreshold f A i j = f (A i j) := by rfl

@[simp] lemma matThreshold_transpose {m n : Type*} (f : ℝ → ℝ) (A : Matrix m n ℝ) :
    (matThreshold f A)ᵀ = matThreshold f Aᵀ := by
  ext j i; simp

/-- Soft-thresholding satisfies `(P.1)`–`(P.3)` with constants $K = 1$, $B = 1$. -/
theorem generalThreshold_softThreshold : IsGeneralThreshold Real.softThreshold 1 1 :=
  ⟨zero_lt_one, zero_lt_one,
    fun _ x hx ↦ Real.softThreshold_of_abs_le hx,
    fun hlam x y ↦ by
      simpa only [one_mul] using Real.abs_softThreshold_sub_softThreshold_le hlam.le x y,
    fun hlam x ↦ by simpa only [one_mul] using Real.abs_softThreshold_sub_self_le hlam.le x⟩

/-- SCAD thresholding operator $T_{\lambda,a}^{\mathrm{scad}}$ for parameter $a > 2$. -/
noncomputable def scadThreshold (a lam x : ℝ) : ℝ :=
  if |x| ≤ 2 * lam then Real.softThreshold lam x
  else if |x| < a * lam then
    ((a - 1) * x - (if 0 < x then (1 : ℝ) else if x < 0 then -1 else 0) * (a * lam)) / (a - 2)
  else x

theorem scadThreshold_def (a lam x : ℝ) :
    scadThreshold a lam x = if |x| ≤ 2 * lam then Real.softThreshold lam x
      else if |x| < a * lam then
        ((a - 1) * x - (if 0 < x then (1 : ℝ) else if x < 0 then -1 else 0) * (a * lam)) / (a - 2)
      else x := by rfl

private lemma scadThreshold_eq_clamped_ramp {a lam x : ℝ} (ha : 2 < a) (hlam : 0 < lam)
    (hx : 0 ≤ x) :
    scadThreshold a lam x =
      Real.softThreshold lam x + (1 / (a - 2)) * max (min x (a * lam) - 2 * lam) 0 := by
  rw [scadThreshold_def, abs_of_nonneg hx]
  have ha2 : a - 2 ≠ 0 := by linarith
  by_cases h2 : x ≤ 2 * lam
  · have hmin : min x (a * lam) - 2 * lam ≤ 0 := by linarith [min_le_left x (a * lam)]
    simp only [h2, ↓reduceIte, max_eq_right hmin, mul_zero, add_zero]
  · simp only [h2, ↓reduceIte]
    have h2lt : 2 * lam < x := lt_of_not_ge h2
    have hlamle : lam ≤ x := by linarith
    have hxpos : 0 < x := by linarith
    rw [Real.softThreshold_of_ge hlam.le hlamle]
    by_cases ha_lt : x < a * lam
    · have hmin : min x (a * lam) = x := min_eq_left ha_lt.le
      have hmax : max (min x (a * lam) - 2 * lam) 0 = x - 2 * lam := by
        rw [hmin, max_eq_left (by linarith)]
      simp only [ha_lt, ↓reduceIte, hxpos, hmax]
      field_simp [ha2]; ring
    · have hale : a * lam ≤ x := le_of_not_gt ha_lt
      have hmin : min x (a * lam) = a * lam := min_eq_right hale
      have hmax : max (min x (a * lam) - 2 * lam) 0 = a * lam - 2 * lam := by
        rw [hmin, max_eq_left (by nlinarith)]
      simp only [ha_lt, ↓reduceIte, hmax]
      field_simp [ha2]; ring

@[simp] lemma scadThreshold_neg (a lam x : ℝ) :
    scadThreshold a lam (-x) = -scadThreshold a lam x := by
  rw [scadThreshold_def, scadThreshold_def, abs_neg, Real.softThreshold_neg]
  by_cases h2 : |x| ≤ 2 * lam
  · simp only [h2, ↓reduceIte]
  · by_cases ha_lt : |x| < a * lam
    · simp only [h2, ↓reduceIte, ha_lt]
      rcases lt_trichotomy x 0 with hx | rfl | hx
      · have hxneg : 0 < -x := by linarith
        have hxnot : ¬ (0 < x) := by linarith
        simp only [hxneg, ↓reduceIte, hxnot, hx]
        ring
      · simp
      · have hxpos : 0 < x := hx
        have hxnot : ¬ (0 < -x) := by linarith
        have hxneg : -x < 0 := by linarith
        simp only [hxnot, ↓reduceIte, hxneg, hxpos]
        ring
    · simp only [h2, ↓reduceIte, ha_lt]

private lemma ramp_lipschitz (B A x y : ℝ) :
    |max (min x B - A) 0 - max (min y B - A) 0| ≤ |x - y| := by
  have h1 : |min x B - min y B| ≤ |x - y| := by
    rw [abs_le]
    rcases le_total x B with hx | hx <;> rcases le_total y B with hy | hy
    · simp only [min_eq_left hx, min_eq_left hy]
      exact ⟨by linarith [neg_le_abs (x - y)], le_abs_self (x - y)⟩
    · simp only [min_eq_left hx, min_eq_right hy]
      exact ⟨by linarith [neg_le_abs (x - y)], by linarith [abs_nonneg (x - y)]⟩
    · simp only [min_eq_right hx, min_eq_left hy]
      exact ⟨by linarith [abs_nonneg (x - y)], by linarith [le_abs_self (x - y)]⟩
    · simp [min_eq_right hx, min_eq_right hy]
  exact (abs_max_sub_max_le_abs (min x B - A) (min y B - A) 0).trans
    (by simpa [sub_sub_sub_cancel_right] using h1)

/-- SCAD thresholding satisfies `(P.1)`–`(P.3)` for $a > 2$ with $K = \frac{a-1}{a-2}$ and
$B = 1$. -/
theorem generalThreshold_scad {a : ℝ} (ha : 2 < a) :
    IsGeneralThreshold (scadThreshold a) ((a - 1) / (a - 2)) 1 := by
  have ha2_pos : 0 < a - 2 := by linarith
  have hK : 0 < (a - 1) / (a - 2) := div_pos (by linarith) ha2_pos
  refine ⟨hK, zero_lt_one, ?_, ?_, ?_⟩
  · intro lam hlam x hx
    have h2 : |x| ≤ 2 * lam := hx.trans (by linarith)
    rw [scadThreshold_def]; simp only [h2, ↓reduceIte]
    exact Real.softThreshold_of_abs_le hx
  · intro lam hlam x y
    have h_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
        |scadThreshold a lam u - scadThreshold a lam v| ≤ ((a - 1) / (a - 2)) * |u - v| := by
      rw [scadThreshold_eq_clamped_ramp ha hlam hu, scadThreshold_eq_clamped_ramp ha hlam hv]
      have hsub :
          Real.softThreshold lam u + 1 / (a - 2) * max (min u (a * lam) - 2 * lam) 0 -
              (Real.softThreshold lam v + 1 / (a - 2) * max (min v (a * lam) - 2 * lam) 0) =
            (Real.softThreshold lam u - Real.softThreshold lam v) +
              (1 / (a - 2)) * (max (min u (a * lam) - 2 * lam) 0 -
                max (min v (a * lam) - 2 * lam) 0) := by ring
      rw [hsub]
      have hst := Real.abs_softThreshold_sub_softThreshold_le hlam.le u v
      have hramp := ramp_lipschitz (a * lam) (2 * lam) u v
      have htri : |Real.softThreshold lam u - Real.softThreshold lam v +
              1 / (a - 2) * (max (min u (a * lam) - 2 * lam) 0 -
                max (min v (a * lam) - 2 * lam) 0)| ≤
            |Real.softThreshold lam u - Real.softThreshold lam v| +
              |1 / (a - 2)| * |max (min u (a * lam) - 2 * lam) 0 -
                max (min v (a * lam) - 2 * lam) 0| := by
        simpa only [abs_mul] using abs_add_le
          (Real.softThreshold lam u - Real.softThreshold lam v)
          ((1 / (a - 2)) * (max (min u (a * lam) - 2 * lam) 0 -
            max (min v (a * lam) - 2 * lam) 0))
      calc |Real.softThreshold lam u - Real.softThreshold lam v +
              1 / (a - 2) * (max (min u (a * lam) - 2 * lam) 0 -
                max (min v (a * lam) - 2 * lam) 0)|
          ≤ |Real.softThreshold lam u - Real.softThreshold lam v| +
              |1 / (a - 2)| * |max (min u (a * lam) - 2 * lam) 0 -
                max (min v (a * lam) - 2 * lam) 0| := htri
        _ ≤ |u - v| + (1 / (a - 2)) * |u - v| := by
            rw [abs_of_pos (one_div_pos.mpr ha2_pos)]
            exact add_le_add hst (mul_le_mul_of_nonneg_left hramp (by positivity))
        _ = ((a - 1) / (a - 2)) * |u - v| := by field_simp [ha2_pos.ne']; ring
    have h_scad_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ scadThreshold a lam u := by
      rw [scadThreshold_eq_clamped_ramp ha hlam hu]
      have hsoft : 0 ≤ Real.softThreshold lam u := by
        rcases le_or_gt u lam with hle | hlt
        · rw [Real.softThreshold_of_abs_le (by rwa [abs_of_nonneg hu])]
        · rw [Real.softThreshold_of_ge hlam.le hlt.le]; linarith
      exact add_nonneg hsoft (mul_nonneg (one_div_nonneg.mpr ha2_pos.le) (le_max_right _ _))
    have h_scad_le {u : ℝ} (hu : 0 ≤ u) : scadThreshold a lam u ≤ ((a - 1) / (a - 2)) * u := by
      have h0 : scadThreshold a lam 0 = 0 := by
        have hle0 : |(0 : ℝ)| ≤ 2 * lam := by rw [abs_zero]; linarith
        rw [scadThreshold_def]; simp only [hle0, ↓reduceIte,
          Real.softThreshold_zero_right_of_nonneg hlam.le]
      have hb := h_nonneg hu le_rfl
      rw [h0, sub_zero, sub_zero, abs_of_nonneg (h_scad_nonneg hu), abs_of_nonneg hu] at hb
      exact hb
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · exact h_nonneg hx hy
    · have h1 : scadThreshold a lam (-y) = -scadThreshold a lam y := scadThreshold_neg a lam y
      rw [abs_of_nonneg (by linarith [h_scad_nonneg hx, h_scad_nonneg (by linarith : 0 ≤ -y)]),
        abs_of_nonneg (by linarith)]
      have hbx := h_scad_le hx
      have hby := h_scad_le (by linarith : 0 ≤ -y)
      linarith
    · have h1 : scadThreshold a lam (-x) = -scadThreshold a lam x := scadThreshold_neg a lam x
      have hx_le : scadThreshold a lam x ≤ 0 := by linarith [h_scad_nonneg (by linarith : 0 ≤ -x)]
      rw [abs_of_nonpos (by linarith [h_scad_nonneg hy]),
        abs_of_nonpos (by linarith)]
      have hbx := h_scad_le (by linarith : 0 ≤ -x)
      have hby := h_scad_le hy
      linarith
    · have hsym : scadThreshold a lam x - scadThreshold a lam y =
          -(scadThreshold a lam (-x) - scadThreshold a lam (-y)) := by
        rw [scadThreshold_neg, scadThreshold_neg]; ring
      rw [hsym, abs_neg]
      have hxy : |(-x) - (-y)| = |x - y| := by rw [← abs_neg ((-x) - (-y))]; ring_nf
      rw [← hxy]
      exact h_nonneg (by linarith) (by linarith)
  · intro lam hlam x
    have h_bias_nonneg {u : ℝ} (hu : 0 ≤ u) : |scadThreshold a lam u - u| ≤ 1 * lam := by
      rw [scadThreshold_eq_clamped_ramp ha hlam hu, one_mul]
      have h1_nn : 0 ≤ u - Real.softThreshold lam u := by
        have := Real.abs_softThreshold_le_abs hlam.le u
        rw [abs_of_nonneg hu] at this
        linarith [le_abs_self (Real.softThreshold lam u)]
      have h1_le : u - Real.softThreshold lam u ≤ lam := by
        have hst := (abs_le.mp (Real.abs_softThreshold_sub_self_le hlam.le u)).1
        linarith
      have h2_nn : 0 ≤ (1 / (a - 2)) * max (min u (a * lam) - 2 * lam) 0 :=
        mul_nonneg (one_div_nonneg.mpr ha2_pos.le) (le_max_right _ _)
      have h2_le : (1 / (a - 2)) * max (min u (a * lam) - 2 * lam) 0 ≤ lam := by
        have hm : max (min u (a * lam) - 2 * lam) 0 ≤ (a - 2) * lam := by
          refine max_le ?_ (by nlinarith)
          linarith [min_le_right u (a * lam)]
        calc (1 / (a - 2)) * max (min u (a * lam) - 2 * lam) 0
            ≤ (1 / (a - 2)) * ((a - 2) * lam) :=
              mul_le_mul_of_nonneg_left hm (one_div_nonneg.mpr ha2_pos.le)
          _ = lam := by field_simp [ha2_pos.ne']
      rw [abs_le]
      constructor <;> linarith
    rcases le_total 0 x with hx | hx
    · exact h_bias_nonneg hx
    · have h := h_bias_nonneg (by linarith : 0 ≤ -x)
      rw [scadThreshold_neg, show -scadThreshold a lam x - -x = -(scadThreshold a lam x - x) by
        ring, abs_neg] at h
      exact h

end Thresholding

/-! ### 2. RMC Problem Model, Sparsity, and Algorithm 1 LOO Iterates -/

section RMCModelAndIterates

/-- Ground-truth robust matrix completion model on $\mathbb{R}^{n \times n}$ with rank-$r$
low-rank component $L^\star = U^\star \Sigma^\star (V^\star)^{\mathsf{T}}$ and outlier matrix
$S^\star$. -/
@[ext]
structure RMCProblem (n r : ℕ) where
  /-- Ground-truth low-rank matrix $L^\star \in \mathbb{R}^{n \times n}$. -/
  Lstar : Matrix (Fin n) (Fin n) ℝ
  /-- Orthonormal left singular vector matrix $U^\star \in \mathbb{R}^{n \times r}$. -/
  Ustar : Matrix (Fin n) (Fin r) ℝ
  /-- Ordered positive singular values $\sigma_1^\star \ge \dots \ge \sigma_r^\star > 0$. -/
  σstar : Fin r → ℝ
  /-- Orthonormal right singular vector matrix $V^\star \in \mathbb{R}^{n \times r}$. -/
  Vstar : Matrix (Fin n) (Fin r) ℝ
  /-- Ground-truth sparse outlier matrix $S^\star \in \mathbb{R}^{n \times n}$. -/
  Sstar : Matrix (Fin n) (Fin n) ℝ
  /-- Positive target rank $1 \le r$. -/
  hr_pos : 1 ≤ r
  /-- Strict rank bound $r < n$. -/
  hr_lt : r < n
  /-- Orthonormality $(U^\star)^{\mathsf{T}} U^\star = I_r$. -/
  hU_orth : Ustarᵀ * Ustar = 1
  /-- Orthonormality $(V^\star)^{\mathsf{T}} V^\star = I_r$. -/
  hV_orth : Vstarᵀ * Vstar = 1
  /-- Non-increasing singular value ordering. -/
  hσ_anti : Antitone σstar
  /-- Strictly positive singular values. -/
  hσ_pos : ∀ k, 0 < σstar k
  /-- Compact SVD factorization $L^\star = U^\star \Sigma^\star (V^\star)^{\mathsf{T}}$. -/
  hL_eq : Lstar = Ustar * Matrix.diagonal σstar * Vstarᵀ

namespace RMCProblem

variable {n r : ℕ} (P : RMCProblem n r)

/-- Largest singular value $\sigma_1^\star$ of $L^\star$. -/
noncomputable def σ1 : ℝ := P.σstar ⟨0, P.hr_pos⟩

/-- Smallest positive singular value $\sigma_r^\star$ of $L^\star$. -/
noncomputable def σr : ℝ := P.σstar ⟨r - 1, Nat.sub_lt P.hr_pos Nat.one_pos⟩

/-- Condition number $\kappa = \sigma_1^\star / \sigma_r^\star$. -/
noncomputable def κ : ℝ := P.σ1 / P.σr

theorem σ1_def : P.σ1 = P.σstar ⟨0, P.hr_pos⟩ := by rfl
theorem σr_def : P.σr = P.σstar ⟨r - 1, Nat.sub_lt P.hr_pos Nat.one_pos⟩ := by rfl
theorem κ_def : P.κ = P.σ1 / P.σr := by rfl

lemma σ1_pos : 0 < P.σ1 := P.hσ_pos _
lemma σr_pos : 0 < P.σr := P.hσ_pos _
lemma σr_le_σ1 : P.σr ≤ P.σ1 := P.hσ_anti (Nat.zero_le _)
lemma one_le_κ : 1 ≤ P.κ := (one_le_div P.σr_pos).mpr P.σr_le_σ1
lemma κ_pos : 0 < P.κ := lt_of_lt_of_le zero_lt_one P.one_le_κ
lemma σstar_le_σ1 (k : Fin r) : P.σstar k ≤ P.σ1 := P.hσ_anti (Nat.zero_le _)
lemma σr_le_σstar (k : Fin r) : P.σr ≤ P.σstar k :=
  P.hσ_anti (show k ≤ ⟨r - 1, Nat.sub_lt P.hr_pos Nat.one_pos⟩ from Nat.le_pred_of_lt k.2)

lemma zero_lt_n (P : RMCProblem n r) : 0 < n := Nat.lt_trans P.hr_pos P.hr_lt

/-- Positive compact SVD certificate for $L^\star$ (`PaperLib.Optimization.MatrixCompletion`). -/
theorem isPosCompactSVD : Matrix.IsPosCompactSVD P.Ustar P.σstar P.Vstar P.Lstar :=
  ⟨P.hU_orth, P.hV_orth, P.hσ_pos, P.hL_eq⟩

/-- Exact rank $\mathrm{rank}(L^\star) = r$. -/
theorem rank_Lstar : P.Lstar.rank = r := P.isPosCompactSVD.rank_eq

/-- Diagonal $\Sigma^\star$ spectral norm equals $\sigma_1^\star$. -/
theorem spectralNorm_diagonal_σstar : Matrix.spectralNorm (Matrix.diagonal P.σstar) = P.σ1 := by
  have h1 : Matrix.spectralNorm (Matrix.diagonal P.σstar) ≤ P.σ1 := by
    rw [Matrix.spectralNorm_le_iff P.σ1_pos.le]
    intro x
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg P.σ1_pos.le (norm_nonneg _))).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hcoord : ((Matrix.diagonal P.σstar).toEuclideanLin x) k = P.σstar k * x k := by
      change ((Matrix.diagonal P.σstar) *ᵥ x.ofLp) k = P.σstar k * x.ofLp k
      rw [Matrix.mulVec_diagonal]
    rw [hcoord, Real.norm_eq_abs, sq_abs, mul_pow, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (P.hσ_pos k).le (P.σstar_le_σ1 k) 2) (sq_nonneg _)
  have h2 : P.σ1 ≤ Matrix.spectralNorm (Matrix.diagonal P.σstar) := by
    have hk := abs_apply_le_spectralNorm (Matrix.diagonal P.σstar) ⟨0, P.hr_pos⟩ ⟨0, P.hr_pos⟩
    rw [Matrix.diagonal_apply_eq] at hk
    change |P.σ1| ≤ Matrix.spectralNorm (Matrix.diagonal P.σstar) at hk
    rwa [abs_of_pos P.σ1_pos] at hk
  exact le_antisymm h1 h2

/-- Spectral norm of $(\Sigma^\star)^{-1}$ equals $(\sigma_r^\star)^{-1}$. -/
theorem spectralNorm_diagonal_σstar_inv :
    Matrix.spectralNorm (Matrix.diagonal fun k ↦ (P.σstar k)⁻¹) = P.σr⁻¹ := by
  have h1 : Matrix.spectralNorm (Matrix.diagonal fun k ↦ (P.σstar k)⁻¹) ≤ P.σr⁻¹ := by
    rw [Matrix.spectralNorm_le_iff (inv_nonneg.mpr P.σr_pos.le)]
    intro x
    refine (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (inv_nonneg.mpr P.σr_pos.le) (norm_nonneg _))).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hcoord :
        ((Matrix.diagonal fun j ↦ (P.σstar j)⁻¹).toEuclideanLin x) k = (P.σstar k)⁻¹ * x k := by
      change ((Matrix.diagonal fun j ↦ (P.σstar j)⁻¹) *ᵥ x.ofLp) k = (P.σstar k)⁻¹ * x.ofLp k
      rw [Matrix.mulVec_diagonal]
    rw [hcoord, Real.norm_eq_abs, sq_abs, mul_pow, Real.norm_eq_abs, sq_abs]
    have hinv : (P.σstar k)⁻¹ ≤ P.σr⁻¹ :=
      (inv_le_inv₀ (P.hσ_pos k) P.σr_pos).mpr (P.σr_le_σstar k)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr (P.hσ_pos k).le) hinv 2)
      (sq_nonneg _)
  have h2 : P.σr⁻¹ ≤ Matrix.spectralNorm (Matrix.diagonal fun k ↦ (P.σstar k)⁻¹) := by
    have hk := abs_apply_le_spectralNorm (Matrix.diagonal fun j ↦ (P.σstar j)⁻¹)
      ⟨r - 1, Nat.sub_lt P.hr_pos Nat.one_pos⟩ ⟨r - 1, Nat.sub_lt P.hr_pos Nat.one_pos⟩
    rw [Matrix.diagonal_apply_eq] at hk
    change |P.σr⁻¹| ≤ Matrix.spectralNorm (Matrix.diagonal fun k ↦ (P.σstar k)⁻¹) at hk
    rwa [abs_of_pos (inv_pos.mpr P.σr_pos)] at hk
  exact le_antisymm h1 h2

/-- Spectral norm of $L^\star$ equals $\sigma_1^\star$. -/
theorem spectralNorm_Lstar : Matrix.spectralNorm P.Lstar = P.σ1 := by
  have h1 : Matrix.spectralNorm P.Lstar ≤ P.σ1 := by
    rw [P.hL_eq, Matrix.mul_assoc]
    have hU : Matrix.spectralNorm P.Ustar ≤ 1 := spectralNorm_le_one_of_orthonormalCols P.hU_orth
    have hV : Matrix.spectralNorm P.Vstar ≤ 1 := spectralNorm_le_one_of_orthonormalCols P.hV_orth
    have hD : Matrix.spectralNorm (Matrix.diagonal P.σstar) ≤ P.σ1 :=
      P.spectralNorm_diagonal_σstar.le
    calc Matrix.spectralNorm (P.Ustar * (Matrix.diagonal P.σstar * P.Vstarᵀ))
        ≤ Matrix.spectralNorm P.Ustar *
            Matrix.spectralNorm (Matrix.diagonal P.σstar * P.Vstarᵀ) :=
          Matrix.spectralNorm_mul_le _ _
      _ ≤ 1 * (Matrix.spectralNorm (Matrix.diagonal P.σstar) * Matrix.spectralNorm P.Vstarᵀ) :=
          mul_le_mul hU (Matrix.spectralNorm_mul_le _ _) (Matrix.spectralNorm_nonneg _) zero_le_one
      _ ≤ 1 * (P.σ1 * 1) := by
          rw [Matrix.spectralNorm_transpose]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hD hV (Matrix.spectralNorm_nonneg _) P.σ1_pos.le) zero_le_one
      _ = P.σ1 := by ring
  have h2 : P.σ1 ≤ Matrix.spectralNorm P.Lstar := by
    let k0 : Fin r := ⟨0, P.hr_pos⟩
    let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ P.Vstar j k0)
    have hv_norm : ‖v‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [EuclideanSpace.norm_sq_eq, one_pow]
      have hvdot := congrFun (congrFun P.hV_orth k0) k0
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte] at hvdot
      rw [← hvdot]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [v, Real.norm_eq_abs, sq]
    have hLv : P.Lstar *ᵥ v.ofLp = P.σ1 • (fun i ↦ P.Ustar i k0) := by
      have hVt : P.Vstarᵀ *ᵥ v.ofLp = Pi.single k0 1 := by
        ext k
        have hdot := congrFun (congrFun P.hV_orth k) k0
        simpa [v, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
          Matrix.one_apply, Pi.single_apply, eq_comm] using hdot
      rw [P.hL_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hVt,
        Matrix.diagonal_mulVec_single]
      ext i
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, σ1, k0]
      ring
    have hu_norm : ‖WithLp.toLp 2 (fun i ↦ P.Ustar i k0)‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [EuclideanSpace.norm_sq_eq, one_pow]
      have hudot := congrFun (congrFun P.hU_orth k0) k0
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte] at hudot
      rw [← hudot]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Real.norm_eq_abs, sq]
    have hnorm_Lv : ‖P.Lstar.toEuclideanLin v‖ = P.σ1 := by
      have heq : P.Lstar.toEuclideanLin v =
          P.σ1 • WithLp.toLp 2 (fun i ↦ P.Ustar i k0) := by
        ext i; exact congrFun hLv i
      rw [heq, norm_smul, hu_norm, mul_one, Real.norm_eq_abs, abs_of_pos P.σ1_pos]
    have hlin := Matrix.norm_toEuclideanLin_le_spectralNorm P.Lstar v
    rw [hnorm_Lv, hv_norm, mul_one] at hlin
    exact hlin
  exact le_antisymm h1 h2

/-- Transposed RMC problem swapping $(U^\star, V^\star)$ and transposing $(L^\star, S^\star)$. -/
def transpose : RMCProblem n r where
  Lstar := P.Lstarᵀ
  Ustar := P.Vstar
  σstar := P.σstar
  Vstar := P.Ustar
  Sstar := P.Sstarᵀ
  hr_pos := P.hr_pos
  hr_lt := P.hr_lt
  hU_orth := P.hV_orth
  hV_orth := P.hU_orth
  hσ_anti := P.hσ_anti
  hσ_pos := P.hσ_pos
  hL_eq := by rw [P.hL_eq]; simp [Matrix.transpose_mul, Matrix.mul_assoc]

@[simp] lemma transpose_Lstar : P.transpose.Lstar = P.Lstarᵀ := by rfl
@[simp] lemma transpose_Sstar : P.transpose.Sstar = P.Sstarᵀ := by rfl
@[simp] lemma transpose_Ustar : P.transpose.Ustar = P.Vstar := by rfl
@[simp] lemma transpose_Vstar : P.transpose.Vstar = P.Ustar := by rfl
@[simp] lemma transpose_σstar : P.transpose.σstar = P.σstar := by rfl
@[simp] lemma transpose_σ1 : P.transpose.σ1 = P.σ1 := by rfl
@[simp] lemma transpose_σr : P.transpose.σr = P.σr := by rfl
@[simp] lemma transpose_κ : P.transpose.κ = P.κ := by rfl

/-- Assumption 1: $\mu$-incoherence of $L^\star$, $\max\{\lVert U^\star\rVert_{2,\infty},
\lVert V^\star\rVert_{2,\infty}\} \le \sqrt{\mu r / n}$. -/
def IsIncoherent (μ : ℝ) : Prop :=
  0 < μ ∧ P.Ustar.maxRowEuclideanNorm ≤ Real.sqrt (μ * r / n) ∧
    P.Vstar.maxRowEuclideanNorm ≤ Real.sqrt (μ * r / n)

theorem isIncoherent_def (μ : ℝ) :
    P.IsIncoherent μ ↔ 0 < μ ∧ P.Ustar.maxRowEuclideanNorm ≤ Real.sqrt (μ * r / n) ∧
      P.Vstar.maxRowEuclideanNorm ≤ Real.sqrt (μ * r / n) := Iff.rfl

@[simp] theorem isIncoherent_iff (μ : ℝ) :
    P.IsIncoherent μ ↔ 0 < μ ∧ P.Ustar.maxRowEuclideanNorm ≤ Real.sqrt (μ * r / n) ∧
      P.Vstar.maxRowEuclideanNorm ≤ Real.sqrt (μ * r / n) := Iff.rfl

/-- Bridge to canonical `Matrix.HasSubspaceCoherence` from `PaperLib`. -/
theorem isIncoherent_iff_hasSubspaceCoherence {μ : ℝ} (hμ : 0 < μ) :
    P.IsIncoherent μ ↔ P.Lstar.HasSubspaceCoherence r μ := by
  rw [isIncoherent_def, P.isPosCompactSVD.hasSubspaceCoherence_iff]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr P.zero_lt_n
  have hrow_iff (M : Matrix (Fin n) (Fin r) ℝ) :
      M.maxRowEuclideanNorm ≤ Real.sqrt (μ * r / n) ↔
        ∀ i : Fin n, (n : ℝ) * (M * Mᵀ) i i ≤ μ * (r : ℝ) := by
    rw [M.maxRowEuclideanNorm_le_iff_rowL2Norm (Real.sqrt_nonneg _)]
    refine forall_congr' fun i ↦ ?_
    have hdiag : (M * Mᵀ) i i = M.rowL2Norm i ^ 2 := by
      rw [M.rowL2Norm_sq, Matrix.mul_apply]; simp [Matrix.transpose_apply, sq]
    rw [hdiag, ← sq_le_sq₀ (M.rowL2Norm_nonneg i) (Real.sqrt_nonneg _),
      Real.sq_sqrt (div_nonneg (mul_nonneg hμ.le (Nat.cast_nonneg r)) hn_pos.le)]
    exact le_div_iff₀' hn_pos
  rw [hrow_iff, hrow_iff]
  exact ⟨fun ⟨_, h⟩ ↦ ⟨hμ.le, h⟩, fun ⟨_, h⟩ ↦ ⟨hμ, h⟩⟩

/-- Incoherence implies `1 ≤ μ`. -/
theorem IsIncoherent.one_le {μ : ℝ} (h : P.IsIncoherent μ) : 1 ≤ μ :=
  ((P.isIncoherent_iff_hasSubspaceCoherence h.1).mp h).one_le P.zero_lt_n P.hr_pos

theorem IsIncoherent.transpose {μ : ℝ} (h : P.IsIncoherent μ) : P.transpose.IsIncoherent μ :=
  ⟨h.1, h.2.2, h.2.1⟩

/-- Consequence of Assumption 1 (`main.tex:120`): $\lVert L^\star\rVert_\infty \le
\frac{\mu r}{n}\sigma_1^\star$. -/
theorem IsIncoherent.maxAbsNorm_Lstar_le {μ : ℝ} (h : P.IsIncoherent μ) :
    maxAbsNorm P.Lstar ≤ (μ * r / n) * P.σ1 := by
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hr_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hsqrt_nn : 0 ≤ Real.sqrt (μ * r / n) := Real.sqrt_nonneg _
  rw [P.hL_eq]
  refine (maxAbsNorm_mul_transpose_le (P.Ustar * Matrix.diagonal P.σstar) P.Vstar).trans ?_
  have hU : (P.Ustar * Matrix.diagonal P.σstar).maxRowEuclideanNorm ≤
      Real.sqrt (μ * r / n) * P.σ1 := by
    refine (maxRowEuclideanNorm_mul_le _ _).trans ?_
    rw [P.spectralNorm_diagonal_σstar]
    exact mul_le_mul_of_nonneg_right h.2.1 P.σ1_pos.le
  calc (P.Ustar * Matrix.diagonal P.σstar).maxRowEuclideanNorm * P.Vstar.maxRowEuclideanNorm
      ≤ (Real.sqrt (μ * r / n) * P.σ1) * Real.sqrt (μ * r / n) :=
        mul_le_mul hU h.2.2 P.Vstar.maxRowEuclideanNorm_nonneg (mul_nonneg hsqrt_nn P.σ1_pos.le)
    _ = (Real.sqrt (μ * r / n) ^ 2) * P.σ1 := by ring
    _ = (μ * r / n) * P.σ1 := by
        rw [Real.sq_sqrt (div_nonneg (mul_nonneg h.1.le hr_nn) hn_nn)]

/-- Consequence of Assumption 1 (`main.tex:120`):
$\max\{\lVert L^\star\rVert_{2,\infty},\lVert (L^\star)^{\mathsf{T}}\rVert_{2,\infty}\} \le
\sqrt{\frac{\mu r}{n}}\sigma_1^\star$. -/
theorem IsIncoherent.maxRowColEuclideanNorm_Lstar_le {μ : ℝ} (h : P.IsIncoherent μ) :
    max P.Lstar.maxRowEuclideanNorm P.Lstarᵀ.maxRowEuclideanNorm ≤
      Real.sqrt (μ * r / n) * P.σ1 := by
  have hV_norm : Matrix.spectralNorm P.Vstarᵀ ≤ 1 := by
    rw [Matrix.spectralNorm_transpose]; exact spectralNorm_le_one_of_orthonormalCols P.hV_orth
  have hU_norm : Matrix.spectralNorm P.Ustarᵀ ≤ 1 := by
    rw [Matrix.spectralNorm_transpose]; exact spectralNorm_le_one_of_orthonormalCols P.hU_orth
  refine max_le ?_ ?_
  · rw [P.hL_eq]
    calc (P.Ustar * Matrix.diagonal P.σstar * P.Vstarᵀ).maxRowEuclideanNorm
        ≤ (P.Ustar * Matrix.diagonal P.σstar).maxRowEuclideanNorm * Matrix.spectralNorm P.Vstarᵀ :=
          maxRowEuclideanNorm_mul_le _ _
      _ ≤ (P.Ustar.maxRowEuclideanNorm * Matrix.spectralNorm (Matrix.diagonal P.σstar)) * 1 :=
          mul_le_mul (maxRowEuclideanNorm_mul_le _ _) hV_norm (Matrix.spectralNorm_nonneg _)
            (mul_nonneg P.Ustar.maxRowEuclideanNorm_nonneg (Matrix.spectralNorm_nonneg _))
      _ ≤ Real.sqrt (μ * r / n) * P.σ1 := by
          rw [P.spectralNorm_diagonal_σstar, mul_one]
          exact mul_le_mul_of_nonneg_right h.2.1 P.σ1_pos.le
  · rw [← P.transpose_Lstar, P.transpose.hL_eq]
    calc (P.Vstar * Matrix.diagonal P.σstar * P.Ustarᵀ).maxRowEuclideanNorm
        ≤ (P.Vstar * Matrix.diagonal P.σstar).maxRowEuclideanNorm * Matrix.spectralNorm P.Ustarᵀ :=
          maxRowEuclideanNorm_mul_le _ _
      _ ≤ (P.Vstar.maxRowEuclideanNorm * Matrix.spectralNorm (Matrix.diagonal P.σstar)) * 1 :=
          mul_le_mul (maxRowEuclideanNorm_mul_le _ _) hU_norm (Matrix.spectralNorm_nonneg _)
            (mul_nonneg P.Vstar.maxRowEuclideanNorm_nonneg (Matrix.spectralNorm_nonneg _))
      _ ≤ Real.sqrt (μ * r / n) * P.σ1 := by
          rw [P.spectralNorm_diagonal_σstar, mul_one]
          exact mul_le_mul_of_nonneg_right h.2.2 P.σ1_pos.le

end RMCProblem

/-- Row- and column-sparsity bound: each row and column of `A` has at most `s` nonzero
entries. -/
def IsRowColSparse {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) : Prop :=
  (∀ i : Fin n, ((Finset.univ.filter fun j : Fin n ↦ A i j ≠ 0).card : ℝ) ≤ s) ∧
    (∀ j : Fin n, ((Finset.univ.filter fun i : Fin n ↦ A i j ≠ 0).card : ℝ) ≤ s)

theorem isRowColSparse_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    IsRowColSparse A s ↔
      (∀ i : Fin n, ((Finset.univ.filter fun j : Fin n ↦ A i j ≠ 0).card : ℝ) ≤ s) ∧
        (∀ j : Fin n, ((Finset.univ.filter fun i : Fin n ↦ A i j ≠ 0).card : ℝ) ≤ s) := Iff.rfl

@[simp] theorem isRowColSparse_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    IsRowColSparse A s ↔
      (∀ i : Fin n, ((Finset.univ.filter fun j : Fin n ↦ A i j ≠ 0).card : ℝ) ≤ s) ∧
        (∀ j : Fin n, ((Finset.univ.filter fun i : Fin n ↦ A i j ≠ 0).card : ℝ) ≤ s) := Iff.rfl

lemma IsRowColSparse.transpose {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {s : ℝ}
    (h : IsRowColSparse A s) : IsRowColSparse Aᵀ s :=
  ⟨h.2, h.1⟩

lemma IsRowColSparse.of_support_subset {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} {s : ℝ}
    (hB : IsRowColSparse B s) (hsub : ∀ i j, A i j ≠ 0 → B i j ≠ 0) : IsRowColSparse A s := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · have hle : (Finset.univ.filter fun j ↦ A i j ≠ 0).card ≤
        (Finset.univ.filter fun j ↦ B i j ≠ 0).card :=
      Finset.card_le_card fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hsub i j hj
    exact (Nat.cast_le.mpr hle).trans (hB.1 i)
  · have hle : (Finset.univ.filter fun i ↦ A i j ≠ 0).card ≤
        (Finset.univ.filter fun i ↦ B i j ≠ 0).card :=
      Finset.card_le_card fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hsub i j hi
    exact (Nat.cast_le.mpr hle).trans (hB.2 j)

/-- Assumption 3: $\mathcal{P}_\Omega(S^\star)$ has at most $2\alpha p n$ nonzero entries per
row and column. -/
def IsOutlierSparse {n : ℕ} (Ω : Fin n → Fin n → Bool) (Sstar : Matrix (Fin n) (Fin n) ℝ)
    (α p : ℝ) : Prop :=
  IsRowColSparse (obsProj Ω Sstar) (2 * α * p * n)

theorem isOutlierSparse_def {n : ℕ} (Ω : Fin n → Fin n → Bool) (Sstar : Matrix (Fin n) (Fin n) ℝ)
    (α p : ℝ) : IsOutlierSparse Ω Sstar α p ↔ IsRowColSparse (obsProj Ω Sstar) (2 * α * p * n) :=
  Iff.rfl

@[simp] theorem isOutlierSparse_iff {n : ℕ} (Ω : Fin n → Fin n → Bool)
    (Sstar : Matrix (Fin n) (Fin n) ℝ) (α p : ℝ) :
    IsOutlierSparse Ω Sstar α p ↔ IsRowColSparse (obsProj Ω Sstar) (2 * α * p * n) := Iff.rfl

lemma IsOutlierSparse.transpose {n : ℕ} {Ω : Fin n → Fin n → Bool}
    {Sstar : Matrix (Fin n) (Fin n) ℝ} {α p : ℝ} (h : IsOutlierSparse Ω Sstar α p) :
    IsOutlierSparse (fun j i ↦ Ω i j) Sstarᵀ α p := by
  rw [isOutlierSparse_iff, ← obsProj_transpose]; exact IsRowColSparse.transpose h

/-- Threshold schedule $\xi^t = \beta \gamma^t$ of Algorithm 1. -/
noncomputable def rmcThresholdParam (β γ : ℝ) (t : ℕ) : ℝ := β * γ ^ t

theorem rmcThresholdParam_def (β γ : ℝ) (t : ℕ) :
    rmcThresholdParam β γ t = β * γ ^ t := by rfl

lemma rmcThresholdParam_pos {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (t : ℕ) :
    0 < rmcThresholdParam β γ t :=
  mul_pos hβ (pow_pos hγ t)

/-- Leave-one-out low-rank iterates $L^{t,i}$ (`L^{0,i} = 0`) for $i \in \{0,\dots,2n\}$. -/
noncomputable def rmcLooL {n : ℕ} (Lstar Sstar : Matrix (Fin n) (Fin n) ℝ)
    (Ω : Fin n → Fin n → Bool) (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (r : ℕ)
    (i : Fin (2 * n + 1)) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 0
  | t + 1 =>
    let Lt := rmcLooL Lstar Sstar Ω T p β γ r i t
    let St := matThreshold (T (rmcThresholdParam β γ t))
      (obsProjLOO Ω i (Lstar + Sstar - Lt))
    (Lstar - p⁻¹ • obsProjLOO Ω i (St - Sstar) + centeredObsOpLOO Ω p i (Lt - Lstar)).truncatedSVD r

/-- Leave-one-out outlier iterates $S^{t,i}$. -/
noncomputable def rmcLooS {n : ℕ} (Lstar Sstar : Matrix (Fin n) (Fin n) ℝ)
    (Ω : Fin n → Fin n → Bool) (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (r : ℕ)
    (i : Fin (2 * n + 1)) (t : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  matThreshold (T (rmcThresholdParam β γ t))
    (obsProjLOO Ω i (Lstar + Sstar - rmcLooL Lstar Sstar Ω T p β γ r i t))

/-- Algorithm 1 primary low-rank iterate $L^t$ (`L^0 = 0`). -/
noncomputable def rmcSeq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (r : ℕ) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 0
  | t + 1 =>
    let Lt := rmcSeq M Ω T p β γ r t
    let St := matThreshold (T (rmcThresholdParam β γ t)) (obsProj Ω (M - Lt))
    (Lt - p⁻¹ • obsProj Ω (Lt + St - M)).truncatedSVD r

/-- Algorithm 1 primary outlier iterate $S^t$. -/
noncomputable def rmcSeqS {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (r : ℕ) (t : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  matThreshold (T (rmcThresholdParam β γ t)) (obsProj Ω (M - rmcSeq M Ω T p β γ r t))

/-- Outlier perturbation error $E_1^{t,i} = p^{-1}\mathcal{P}_\Omega^{(-i)}(S^{t,i} - S^\star)$. -/
noncomputable def rmcLooE1 {n : ℕ} (Lstar Sstar : Matrix (Fin n) (Fin n) ℝ)
    (Ω : Fin n → Fin n → Bool) (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (r : ℕ)
    (i : Fin (2 * n + 1)) (t : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  p⁻¹ • obsProjLOO Ω i (rmcLooS Lstar Sstar Ω T p β γ r i t - Sstar)

/-- Sampling perturbation error $E_2^{t,i} = \mathcal{H}_\Omega^{(-i)}(L^{t,i} - L^\star)$. -/
noncomputable def rmcLooE2 {n : ℕ} (Lstar Sstar : Matrix (Fin n) (Fin n) ℝ)
    (Ω : Fin n → Fin n → Bool) (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (r : ℕ)
    (i : Fin (2 * n + 1)) (t : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  centeredObsOpLOO Ω p i (rmcLooL Lstar Sstar Ω T p β γ r i t - Lstar)

/-- Total perturbation error $E^{t,i} = E_2^{t,i} - E_1^{t,i}$. -/
noncomputable def rmcLooE {n : ℕ} (Lstar Sstar : Matrix (Fin n) (Fin n) ℝ)
    (Ω : Fin n → Fin n → Bool) (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (r : ℕ)
    (i : Fin (2 * n + 1)) (t : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  rmcLooE2 Lstar Sstar Ω T p β γ r i t - rmcLooE1 Lstar Sstar Ω T p β γ r i t

@[simp] lemma rmcLooL_zero_step {n : ℕ} (Lstar Sstar : Matrix (Fin n) (Fin n) ℝ)
    (Ω : Fin n → Fin n → Bool) (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (r : ℕ) (i : Fin (2 * n + 1)) :
    rmcLooL Lstar Sstar Ω T p β γ r i 0 = 0 := by rfl

lemma rmcLooL_succ {n : ℕ} (Lstar Sstar : Matrix (Fin n) (Fin n) ℝ)
    (Ω : Fin n → Fin n → Bool) (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (r : ℕ)
    (i : Fin (2 * n + 1)) (t : ℕ) :
    rmcLooL Lstar Sstar Ω T p β γ r i (t + 1) =
      (Lstar + rmcLooE Lstar Sstar Ω T p β γ r i t).truncatedSVD r := by
  simp only [rmcLooL, rmcLooE, rmcLooE1, rmcLooE2, rmcLooS]
  congr 1; abel

theorem rmcLooS_def {n : ℕ} (Lstar Sstar : Matrix (Fin n) (Fin n) ℝ)
    (Ω : Fin n → Fin n → Bool) (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (r : ℕ)
    (i : Fin (2 * n + 1)) (t : ℕ) :
    rmcLooS Lstar Sstar Ω T p β γ r i t =
      matThreshold (T (rmcThresholdParam β γ t))
        (obsProjLOO Ω i (Lstar + Sstar - rmcLooL Lstar Sstar Ω T p β γ r i t)) := by rfl

theorem rmcLooE1_def {n : ℕ} (Lstar Sstar : Matrix (Fin n) (Fin n) ℝ)
    (Ω : Fin n → Fin n → Bool) (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (r : ℕ)
    (i : Fin (2 * n + 1)) (t : ℕ) :
    rmcLooE1 Lstar Sstar Ω T p β γ r i t =
      p⁻¹ • obsProjLOO Ω i (rmcLooS Lstar Sstar Ω T p β γ r i t - Sstar) := by rfl

theorem rmcLooE2_def {n : ℕ} (Lstar Sstar : Matrix (Fin n) (Fin n) ℝ)
    (Ω : Fin n → Fin n → Bool) (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (r : ℕ)
    (i : Fin (2 * n + 1)) (t : ℕ) :
    rmcLooE2 Lstar Sstar Ω T p β γ r i t =
      centeredObsOpLOO Ω p i (rmcLooL Lstar Sstar Ω T p β γ r i t - Lstar) := by rfl

theorem rmcLooE_def {n : ℕ} (Lstar Sstar : Matrix (Fin n) (Fin n) ℝ)
    (Ω : Fin n → Fin n → Bool) (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (r : ℕ)
    (i : Fin (2 * n + 1)) (t : ℕ) :
    rmcLooE Lstar Sstar Ω T p β γ r i t =
      rmcLooE2 Lstar Sstar Ω T p β γ r i t - rmcLooE1 Lstar Sstar Ω T p β γ r i t := by rfl

/-- Algorithm 1 (`rmcSeq`) agrees identically with the $i = 0$ leave-one-out sequence (`rmcLooL
... 0`). -/
theorem rmcSeq_eq_rmcLooL_zero {n : ℕ} (Lstar Sstar : Matrix (Fin n) (Fin n) ℝ)
    (Ω : Fin n → Fin n → Bool) (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (r : ℕ) (t : ℕ) :
    rmcSeq (Lstar + Sstar) Ω T p β γ r t = rmcLooL Lstar Sstar Ω T p β γ r 0 t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [rmcSeq, rmcLooL, ← ih, obsProjLOO_zero, centeredObsOpLOO_zero]
    congr 1
    ext j k
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      centeredObsOp_apply, obsProj_apply]
    by_cases h : Ω j k <;> simp [h]; ring

theorem rmcSeqS_eq_rmcLooS_zero {n : ℕ} (Lstar Sstar : Matrix (Fin n) (Fin n) ℝ)
    (Ω : Fin n → Fin n → Bool) (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (r : ℕ) (t : ℕ) :
    rmcSeqS (Lstar + Sstar) Ω T p β γ r t = rmcLooS Lstar Sstar Ω T p β γ r 0 t := by
  rw [rmcSeqS, rmcLooS, obsProjLOO_zero, rmcSeq_eq_rmcLooL_zero]

/-- Rank of `rmcLooL` at step `t + 1` is at most `r`. -/
theorem rmcLooL_rank_le {n : ℕ} (Lstar Sstar : Matrix (Fin n) (Fin n) ℝ)
    (Ω : Fin n → Fin n → Bool) (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (r : ℕ)
    (i : Fin (2 * n + 1)) (t : ℕ) :
    (rmcLooL Lstar Sstar Ω T p β γ r i (t + 1)).rank ≤ r := by
  rw [rmcLooL_succ]; exact Matrix.rank_truncatedSVD_le _ r

/-- Transposition commutes with `truncatedSVD r` whenever there is a spectral gap
$\sigma_r(M) < \sigma_{r-1}(M)$. -/
theorem truncatedSVD_transpose_of_gap {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (M : Matrix m n ℝ) {r : ℕ} (hr : 1 ≤ r)
    (hgap : Matrix.singularValue M r < Matrix.singularValue M (r - 1)) :
    (M.truncatedSVD r)ᵀ = Mᵀ.truncatedSVD r := by
  have hgap' : (Mᵀ.toEuclideanLin).singularValues r <
      (Mᵀ.toEuclideanLin).singularValues (r - 1) := by
    rw [← Matrix.singularValue_def, ← Matrix.singularValue_def,
      Matrix.singularValue_transpose, Matrix.singularValue_transpose]
    exact hgap
  have hrank : ((M.truncatedSVD r)ᵀ).rank ≤ r := by
    rw [Matrix.rank_transpose]; exact Matrix.rank_truncatedSVD_le M r
  have hfrob : ‖Mᵀ - (M.truncatedSVD r)ᵀ‖ ≤ ‖Mᵀ - Mᵀ.truncatedSVD r‖ := by
    rw [← Matrix.transpose_sub, Matrix.frobenius_norm_transpose,
      ← Matrix.frobenius_norm_transpose (Mᵀ - Mᵀ.truncatedSVD r), Matrix.transpose_sub,
      Matrix.transpose_transpose]
    exact PaperLib.Matrix.frobenius_norm_sub_truncatedSVD_le_of_rank_le M
      (B := (Mᵀ.truncatedSVD r)ᵀ)
      (by rw [Matrix.rank_transpose]; exact Matrix.rank_truncatedSVD_le Mᵀ r)
  exact PaperLib.Matrix.eq_truncatedSVD_of_rank_le_of_frobenius_norm_le Mᵀ hr hgap' hrank hfrob

end RMCModelAndIterates

end Papers.arxiv_2407_19446
