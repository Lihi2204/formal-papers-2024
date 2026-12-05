module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Foivos Alimisis, Bart Vandereycken, "A
   geodesic convexity-like structure for the polar decomposition of a square matrix",
   arXiv:2412.13990, https://arxiv.org/abs/2412.13990. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_13990.CanonicalForm
public import Papers.arxiv_2412_13990.OrthogonalDistanceFormula
public import Papers.arxiv_2412_13990.OrthogonalExpInjectivity
public import Papers.arxiv_2412_13990.OrthogonalGeometry
public import Papers.arxiv_2412_13990.OrthogonalLogarithm

import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Connected Components and Minimal Geodesics on $\mathbb{O}(n)$

This module completes the characterization of connected components and minimal geodesics on
$\mathbb{O}(n)$ from Lemma 1 of Alimisis and Vandereycken
(`arXiv:2412.13990`).

## Main declarations

* `Papers.arxiv_2412_13990.exists_orthSmoothCurve_iff_even_n_pi`: two points
  $X, Y \in \mathbb{O}(n)$ lie in the same connected component (joined by a $C^1$ curve in
  $\mathbb{O}(n)$) if and only if `Even D.n_pi`, equivalently $\det(X Y) = 1$.
* `Papers.arxiv_2412_13990.unique_minimal_geodesic_of_n_pi_eq_zero`: when $X^T Y$ has no $-1$
  eigenvalue (`D.n_pi = 0`), $\log_X(Y)$ is the unique minimal geodesic generator connecting $X$
  to $Y$.
* `Papers.arxiv_2412_13990.exists_two_minimal_geodesics_of_even_pos_n_pi`: when `Even D.n_pi`
  and `0 < D.n_pi`, at least two distinct minimal geodesic tangent vectors connect $X$ to $Y$.

## Source correspondence

* `main.tex` Section 3: Lemma 1 (`\label{lem:orth_group_misc}`,
  lines 159–170).

## Formalization Notes

None.
-/

public section

open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2412_13990

section ConnectedAndGeodesics

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Connected components of $\mathbb{O}(n)$ (`\label{lem:orth_group_misc}`, Lemma 1):
two orthogonal matrices $X, Y \in \mathbb{O}(n)$ are connected by a $C^1$ curve in $\mathbb{O}(n)$
if and only if `Even D.n_pi` for any canonical block decomposition $X^T Y = P D P^T$. -/
theorem exists_orthSmoothCurve_iff_even_n_pi (X Y : Matrix.orthogonalGroup n ℝ)
    (D : OrthBlockData n) (P : Matrix.orthogonalGroup n ℝ)
    (hdecomp : ((X⁻¹ * Y : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) =
      (P : Matrix n n ℝ) * D.blockDiag * (P : Matrix n n ℝ)ᵀ) :
    (∃ γ : ℝ → Matrix n n ℝ,
      IsOrthSmoothCurve γ ∧ γ 0 = (X : Matrix n n ℝ) ∧ γ 1 = (Y : Matrix n n ℝ)) ↔
      Even D.n_pi := by
  constructor
  · intro hconn
    by_contra heven
    rw [Nat.not_even_iff_odd] at heven
    exact (no_orthSmoothCurve_of_odd_n_pi X Y D P hdecomp heven).2 hconn
  · intro heven
    obtain ⟨Ω_X, hΩ_X, hexp_Y, _⟩ :=
      exists_geodesic_generator_of_even X Y D P hdecomp heven
    let γ : ℝ → Matrix n n ℝ := fun t ↦ (X : Matrix n n ℝ) * NormedSpace.exp (t • Ω_X)
    refine ⟨γ, isOrthSmoothCurve_mul_exp_smul X hΩ_X, by simp [γ], ?_⟩
    have h1 : γ 1 = (orthExp X ((X : Matrix n n ℝ) * Ω_X) : Matrix n n ℝ) := by
      simp [γ, coe_orthExp_mul_of_transpose_eq_neg X hΩ_X]
    rw [h1, hexp_Y]

/-- Uniqueness of the minimal geodesic generator inside the injectivity domain
(`\label{lem:orth_group_misc}`, Lemma 1): if $X^T Y = P D P^T$ has no eigenvalues equal to $-1$
(`D.n_pi = 0`), then `orthLog X Y` is the unique tangent vector $V = X \Omega$ with
`orthExp X V = Y` and Frobenius length `‖V‖ = orthDist X Y`. -/
theorem unique_minimal_geodesic_of_n_pi_eq_zero (X Y : Matrix.orthogonalGroup n ℝ)
    (D : OrthBlockData n) (P : Matrix.orthogonalGroup n ℝ)
    (hdecomp : ((X⁻¹ * Y : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) =
      (P : Matrix n n ℝ) * D.blockDiag * (P : Matrix n n ℝ)ᵀ)
    (hpi : D.n_pi = 0) {Ω : Matrix n n ℝ} (hΩ : Ωᵀ = -Ω)
    (hexp : orthExp X ((X : Matrix n n ℝ) * Ω) = Y)
    (hdist : ‖Ω‖ = orthDist X Y) :
    (X : Matrix n n ℝ) * Ω = orthLog X Y := by
  obtain ⟨hT, hln, hexp_log⟩ := orthExp_orthLog X Y D P hdecomp hpi
  let Ω_X := (X : Matrix n n ℝ)ᵀ * orthLog X Y
  have hXΩ : (X : Matrix n n ℝ) * Ω_X = orthLog X Y := by
    dsimp only [Ω_X]
    rw [← Matrix.mul_assoc, orth_mul_transpose_self X, Matrix.one_mul]
  have hΩ_X_skew : Ω_Xᵀ = -Ω_X := hT
  have hnorm_dist : ‖Ω_X‖ = orthDist X Y := by
    dsimp only [Ω_X]
    rw [← frobenius_norm_mul_left_orth X ((X : Matrix n n ℝ)ᵀ * orthLog X Y),
      ← Matrix.mul_assoc, orth_mul_transpose_self X, Matrix.one_mul,
      orthDist_eq_norm_orthLog X Y D P hdecomp hpi]
  have hln' : (open scoped Matrix.Norms.L2Operator in ‖Ω_X‖) < Real.pi := hln
  have hexp_mat : NormedSpace.exp Ω = NormedSpace.exp Ω_X := by
    have h1 : (X : Matrix n n ℝ) * NormedSpace.exp Ω =
        (X : Matrix n n ℝ) * NormedSpace.exp Ω_X := by
      rw [← coe_orthExp_mul_of_transpose_eq_neg X hΩ, hexp,
        ← coe_orthExp_mul_of_transpose_eq_neg X hΩ_X_skew, hXΩ, hexp_log]
    have h2 := congrArg ((X : Matrix n n ℝ)ᵀ * ·) h1
    simpa only [← Matrix.mul_assoc, orth_transpose_mul_self X, Matrix.one_mul] using h2
  obtain ⟨U, lam, _, hlam_sum_sq, hΩC, hexp_C_diag⟩ := realToComplexMat_skew_spectral hΩ
  obtain ⟨V, μ, hμ_le, hμ_sum_sq, hΩXC, hexp_XC_diag⟩ :=
    realToComplexMat_skew_spectral hΩ_X_skew
  have hμ_lt : ∀ j : n, |μ j| < Real.pi := fun j ↦ lt_of_le_of_lt (hμ_le j) hln'
  have hU_sm : star (U : Matrix n n ℂ) * (U : Matrix n n ℂ) = 1 :=
    congrArg Subtype.val (Unitary.star_mul_self U)
  have hU_ms : (U : Matrix n n ℂ) * star (U : Matrix n n ℂ) = 1 :=
    congrArg Subtype.val (Unitary.mul_star_self U)
  have hV_sm : star (V : Matrix n n ℂ) * (V : Matrix n n ℂ) = 1 :=
    congrArg Subtype.val (Unitary.star_mul_self V)
  have hV_ms : (V : Matrix n n ℂ) * star (V : Matrix n n ℂ) = 1 :=
    congrArg Subtype.val (Unitary.mul_star_self V)
  let W : Matrix n n ℂ := star (U : Matrix n n ℂ) * (V : Matrix n n ℂ)
  have hW_unit1 : W * star W = 1 := by
    dsimp only [W]
    rw [star_mul, star_star]
    calc star (U : Matrix n n ℂ) * (V : Matrix n n ℂ) *
          (star (V : Matrix n n ℂ) * (U : Matrix n n ℂ))
        = star (U : Matrix n n ℂ) * ((V : Matrix n n ℂ) * star (V : Matrix n n ℂ)) *
            (U : Matrix n n ℂ) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hV_ms, Matrix.mul_one, hU_sm]
  have hW_unit2 : star W * W = 1 := by
    dsimp only [W]
    rw [star_mul, star_star]
    calc star (V : Matrix n n ℂ) * (U : Matrix n n ℂ) *
          (star (U : Matrix n n ℂ) * (V : Matrix n n ℂ))
        = star (V : Matrix n n ℂ) * ((U : Matrix n n ℂ) * star (U : Matrix n n ℂ)) *
            (V : Matrix n n ℂ) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU_ms, Matrix.mul_one, hV_sm]
  let E₁ := Matrix.diagonal (fun i : n ↦ Complex.exp (-Complex.I * (lam i : ℂ)))
  let E₂ := Matrix.diagonal (fun j : n ↦ Complex.exp (-Complex.I * (μ j : ℂ)))
  have hexp_C_eq : (U : Matrix n n ℂ) * E₁ * star (U : Matrix n n ℂ) =
      (V : Matrix n n ℂ) * E₂ * star (V : Matrix n n ℂ) := by
    rw [← hexp_C_diag, ← hexp_XC_diag, ← realToComplexMat_exp, ← realToComplexMat_exp, hexp_mat]
  have hcomm_exp : E₁ * W = W * E₂ := calc
    E₁ * W = (star (U : Matrix n n ℂ) * (U : Matrix n n ℂ)) * E₁ *
        (star (U : Matrix n n ℂ) * (V : Matrix n n ℂ)) := by rw [hU_sm, Matrix.one_mul]
      _ = star (U : Matrix n n ℂ) * ((U : Matrix n n ℂ) * E₁ * star (U : Matrix n n ℂ)) *
          (V : Matrix n n ℂ) := by simp only [Matrix.mul_assoc]
      _ = star (U : Matrix n n ℂ) * ((V : Matrix n n ℂ) * E₂ * star (V : Matrix n n ℂ)) *
          (V : Matrix n n ℂ) := by rw [hexp_C_eq]
      _ = W * E₂ * (star (V : Matrix n n ℂ) * (V : Matrix n n ℂ)) := by
          simp only [W, Matrix.mul_assoc]
      _ = W * E₂ := by rw [hV_sm, Matrix.mul_one]
  have hlam_eq_shift : ∀ i j : n, W i j ≠ 0 →
      ∃ m : ℤ, lam i = μ j - (m : ℝ) * (2 * Real.pi) := by
    intro i j hWij
    have hij_exp :
        Complex.exp (-Complex.I * (lam i : ℂ)) = Complex.exp (-Complex.I * (μ j : ℂ)) := by
      have h2 := congrFun (congrFun hcomm_exp i) j
      dsimp only [E₁, E₂] at h2
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at h2
      rw [mul_comm (W i j)] at h2
      exact mul_right_cancel₀ hWij h2
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hij_exp
    have him : -lam i = -μ j + (m : ℝ) * (2 * Real.pi) := by
      simpa using congrArg Complex.im hm
    exact ⟨m, by linarith⟩
  have hnsq_sum_eq : ∑ i : n, ∑ j : n, (lam i ^ 2 - μ j ^ 2) * Complex.normSq (W i j) = 0 := by
    have hrow : ∀ i : n, ∑ j : n, Complex.normSq (W i j) = 1 := by
      intro i
      have h1 := congrFun (congrFun hW_unit1 i) i
      simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.one_apply_eq] at h1
      have heq : ((∑ j : n, Complex.normSq (W i j) : ℝ) : ℂ) = (1 : ℂ) := by
        push_cast
        rw [← h1]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Complex.star_def, Complex.mul_conj]
      exact Complex.ofReal_injective heq
    have hcol : ∀ j : n, ∑ i : n, Complex.normSq (W i j) = 1 := by
      intro j
      have h1 := congrFun (congrFun hW_unit2 j) j
      simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.one_apply_eq] at h1
      have heq : ((∑ i : n, Complex.normSq (W i j) : ℝ) : ℂ) = (1 : ℂ) := by
        push_cast
        rw [← h1]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Complex.star_def, mul_comm, Complex.mul_conj]
      exact Complex.ofReal_injective heq
    have hs1 : ∑ i : n, ∑ j : n, lam i ^ 2 * Complex.normSq (W i j) = ∑ i : n, lam i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.mul_sum, hrow i, mul_one]
    have hs2 : ∑ i : n, ∑ j : n, μ j ^ 2 * Complex.normSq (W i j) = ∑ j : n, μ j ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.mul_sum, hcol j, mul_one]
    simp_rw [sub_mul, Finset.sum_sub_distrib, hs1, hs2]
    rw [hlam_sum_sq, hμ_sum_sq, hdist, hnorm_dist, sub_self]
  have hterm_nonneg : ∀ i j : n, 0 ≤ (lam i ^ 2 - μ j ^ 2) * Complex.normSq (W i j) := by
    intro i j
    by_cases hWij : W i j = 0
    · simp [hWij]
    · obtain ⟨m, hlam_eq⟩ := hlam_eq_shift i j hWij
      have hdiff_sq : μ j ^ 2 ≤ lam i ^ 2 := by
        rcases Int.lt_trichotomy m 0 with hm_neg | rfl | hm_pos
        · have hm_le : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm_neg
          have h1 : lam i = μ j + (-m : ℝ) * (2 * Real.pi) := by rw [hlam_eq]; ring
          have hlt := abs_lt.mp (hμ_lt j)
          have hpos : Real.pi < lam i := by nlinarith [Real.pi_pos]
          nlinarith [hlt.1, hlt.2, Real.pi_pos]
        · simp [hlam_eq]
        · have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
          have hlt := abs_lt.mp (hμ_lt j)
          have hneg : lam i < -Real.pi := by nlinarith [Real.pi_pos]
          nlinarith [hlt.1, hlt.2, Real.pi_pos]
      exact mul_nonneg (sub_nonneg.mpr hdiff_sq) (Complex.normSq_nonneg _)
  have hzero_term : ∀ i j : n, (lam i ^ 2 - μ j ^ 2) * Complex.normSq (W i j) = 0 := by
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ hterm_nonneg i j)).mp hnsq_sum_eq
    intro i j
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ hterm_nonneg i k)).mp
      (h1 i (Finset.mem_univ i)) j (Finset.mem_univ j)
  have hlam_eq_μ : ∀ i j : n, W i j ≠ 0 → lam i = μ j := by
    intro i j hWij
    obtain ⟨m, hlam_eq⟩ := hlam_eq_shift i j hWij
    have hnsq_pos : 0 < Complex.normSq (W i j) := Complex.normSq_pos.mpr hWij
    have hsq_eq : lam i ^ 2 = μ j ^ 2 := by
      rcases mul_eq_zero.mp (hzero_term i j) with hs | hns
      · linarith
      · exact absurd hns hnsq_pos.ne'
    have hm_zero : m = 0 := by
      by_contra hm_ne
      rcases Int.lt_trichotomy m 0 with hm_neg | rfl | hm_pos
      · have hm_le : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm_neg
        have hlt := abs_lt.mp (hμ_lt j)
        have hpos : Real.pi < lam i := by nlinarith [hlt.1, Real.pi_pos]
        nlinarith [hlt.1, hlt.2, Real.pi_pos]
      · exact hm_ne rfl
      · have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
        have hlt := abs_lt.mp (hμ_lt j)
        have hneg : lam i < -Real.pi := by nlinarith [hlt.2, Real.pi_pos]
        nlinarith [hlt.1, hlt.2, Real.pi_pos]
    subst hm_zero
    simp [hlam_eq]
  have hcomm_log :
      Matrix.diagonal (fun i ↦ -Complex.I * (lam i : ℂ)) * W =
        W * Matrix.diagonal (fun j ↦ -Complex.I * (μ j : ℂ)) := by
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hWij : W i j = 0
    · simp [hWij]
    · rw [hlam_eq_μ i j hWij]; ring
  have htoC_eq : realToComplexMat Ω = realToComplexMat Ω_X := by
    rw [hΩC, hΩXC]
    let D₁ := Matrix.diagonal (fun i : n ↦ -Complex.I * (lam i : ℂ))
    let D₂ := Matrix.diagonal (fun j : n ↦ -Complex.I * (μ j : ℂ))
    calc
      (U : Matrix n n ℂ) * D₁ * star (U : Matrix n n ℂ)
        = ((U : Matrix n n ℂ) * D₁ * star (U : Matrix n n ℂ)) *
            ((V : Matrix n n ℂ) * star (V : Matrix n n ℂ)) := by rw [hV_ms, Matrix.mul_one]
      _ = (U : Matrix n n ℂ) * (D₁ * W) * star (V : Matrix n n ℂ) := by
          simp only [W, Matrix.mul_assoc]
      _ = (U : Matrix n n ℂ) * (W * D₂) * star (V : Matrix n n ℂ) := by rw [hcomm_log]
      _ = ((U : Matrix n n ℂ) * star (U : Matrix n n ℂ)) *
            ((V : Matrix n n ℂ) * D₂ * star (V : Matrix n n ℂ)) := by
          simp only [W, Matrix.mul_assoc]
      _ = (V : Matrix n n ℂ) * D₂ * star (V : Matrix n n ℂ) := by rw [hU_ms, Matrix.one_mul]
  rw [realToComplexMat_injective htoC_eq, hXΩ]

/-- Multiplicity of minimal geodesics when `Even D.n_pi` and `0 < D.n_pi`
(`\label{lem:orth_group_misc}`, Lemma 1): there exist at least two distinct minimal geodesic
tangent vectors `V₁ ≠ V₂` at `X` satisfying `orthExp X Vᵢ = Y` and `‖Vᵢ‖ = orthDist X Y`. -/
theorem exists_two_minimal_geodesics_of_even_pos_n_pi (X Y : Matrix.orthogonalGroup n ℝ)
    (D : OrthBlockData n) (P : Matrix.orthogonalGroup n ℝ)
    (hdecomp : ((X⁻¹ * Y : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) =
      (P : Matrix n n ℝ) * D.blockDiag * (P : Matrix n n ℝ)ᵀ)
    (heven : Even D.n_pi) (hpi_pos : 0 < D.n_pi) :
    ∃ V₁ V₂ : Matrix n n ℝ,
      V₁ ≠ V₂ ∧
      IsOrthTangent X V₁ ∧ IsOrthTangent X V₂ ∧
      orthExp X V₁ = Y ∧ orthExp X V₂ = Y ∧
      ‖V₁‖ = orthDist X Y ∧ ‖V₂‖ = orthDist X Y := by
  obtain ⟨p, hp⟩ := heven
  have hp_pos : 0 < p := by omega
  let ePi : (_ : Fin p) × Fin 2 ≃ Fin D.n_pi :=
    { toFun := fun q ↦ ⟨2 * q.1.1 + q.2.1, by omega⟩
      invFun := fun i ↦ ⟨⟨i.1 / 2, by omega⟩, ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩⟩
      left_inv := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ by ext <;> simp <;> omega
      right_inv := fun ⟨i, hi⟩ ↦ by ext; simp; omega }
  let mkΩpi : ℝ → Matrix (Fin D.n_pi) (Fin D.n_pi) ℝ := fun s ↦
    Matrix.reindex ePi ePi
      (Matrix.blockDiagonal' fun q : Fin p ↦ skew2Block (if q = ⟨0, hp_pos⟩ then s else Real.pi))
  let mkΩ : ℝ → Matrix n n ℝ := fun s ↦
    let Ω_raw : Matrix (BlockIdx D.n₀ D.n_pi D.m) (BlockIdx D.n₀ D.n_pi D.m) ℝ :=
      Matrix.fromBlocks
        (Matrix.fromBlocks (0 : Matrix (Fin D.n₀) (Fin D.n₀) ℝ) 0 0 (mkΩpi s))
        0 0
        (Matrix.blockDiagonal' fun k : Fin D.m ↦ skew2Block (D.angles k))
    Matrix.reindex D.equiv D.equiv Ω_raw
  have hprops : ∀ s : ℝ, (s = Real.pi ∨ s = -Real.pi) →
      (mkΩ s)ᵀ = -mkΩ s ∧
      NormedSpace.exp (mkΩ s) = D.blockDiag ∧
      ‖mkΩ s‖ = Real.sqrt (∑ i, (D.signedAngles i) ^ 2) := by
    intro s hs
    have hs_sq : s ^ 2 = Real.pi ^ 2 := by rcases hs with rfl | rfl <;> ring
    have hs_rot : rot2Block s = -1 := by
      rcases hs with rfl | rfl
      · exact rot2Block_pi
      · ext i j; fin_cases i <;> fin_cases j <;> simp
    have hΩ_pi_skew : (mkΩpi s)ᵀ = -mkΩpi s := by
      ext i j
      simp only [mkΩpi, Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.blockDiagonal'_apply, Matrix.neg_apply]
      by_cases h : (ePi.symm j).1 = (ePi.symm i).1
      · simp only [h, ↓reduceDIte]
        have hsk := congrFun (congrFun (transpose_skew2Block
          (if (ePi.symm i).1 = ⟨0, hp_pos⟩ then s else Real.pi)) (ePi.symm i).2)
          (ePi.symm j).2
        simpa [h] using hsk
      · simp [h, Ne.symm h]
    let Ω_raw : Matrix (BlockIdx D.n₀ D.n_pi D.m) (BlockIdx D.n₀ D.n_pi D.m) ℝ :=
      Matrix.fromBlocks
        (Matrix.fromBlocks (0 : Matrix (Fin D.n₀) (Fin D.n₀) ℝ) 0 0 (mkΩpi s))
        0 0
        (Matrix.blockDiagonal' fun k : Fin D.m ↦ skew2Block (D.angles k))
    have hΩ_raw_skew : Ω_rawᵀ = -Ω_raw := by
      ext a b
      rcases a with (i₀ | ipi) | ⟨k₁, j₁⟩ <;> rcases b with (j₀ | jpi) | ⟨k₂, j₂⟩ <;>
        simp only [Ω_raw, Matrix.transpose_apply, Matrix.neg_apply, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.zero_apply, neg_zero]
      · simpa using congrFun (congrFun hΩ_pi_skew ipi) jpi
      · simp only [Matrix.blockDiagonal'_apply]
        by_cases h : k₂ = k₁
        · simp only [h, ↓reduceDIte]
          simpa [h] using congrFun (congrFun (transpose_skew2Block (D.angles k₂)) j₁) j₂
        · simp [h, Ne.symm h]
    have hskew : (mkΩ s)ᵀ = -mkΩ s := by
      ext i j
      change Ω_raw (D.equiv.symm j) (D.equiv.symm i) =
        -Ω_raw (D.equiv.symm i) (D.equiv.symm j)
      simpa using congrFun (congrFun hΩ_raw_skew (D.equiv.symm i)) (D.equiv.symm j)
    have hexp_pi : NormedSpace.exp (mkΩpi s) = (-1 : Matrix (Fin D.n_pi) (Fin D.n_pi) ℝ) := by
      dsimp only [mkΩpi]
      rw [exp_reindex_self, exp_blockDiagonal'_two]
      have hrb : ∀ q : Fin p,
          NormedSpace.exp (skew2Block (if q = ⟨0, hp_pos⟩ then s else Real.pi)) = -1 := by
        intro q
        rw [exp_skew2Block]
        split_ifs <;> [exact hs_rot; exact rot2Block_pi]
      have hblk :
          (Matrix.blockDiagonal' fun q : Fin p ↦
              NormedSpace.exp (skew2Block (if q = ⟨0, hp_pos⟩ then s else Real.pi))) =
            Matrix.blockDiagonal' fun _ : Fin p ↦ (-1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        congr 1
        funext q
        exact hrb q
      rw [hblk]
      ext i j
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.blockDiagonal'_apply,
        Matrix.neg_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        simp
      · have hne : ePi.symm i ≠ ePi.symm j := fun h ↦ hij (ePi.symm.injective h)
        by_cases h1 : (ePi.symm i).1 = (ePi.symm j).1
        · have h2 : (ePi.symm i).2 ≠ (ePi.symm j).2 := fun h2 ↦
            hne (Sigma.ext h1 (heq_of_eq h2))
          simp [h1, hij, h2]
        · simp [h1, hij]
    have hexp : NormedSpace.exp (mkΩ s) = D.blockDiag := by
      rw [D.blockDiag_def]
      dsimp only [mkΩ]
      rw [exp_reindex_self]
      congr 1
      rw [exp_fromBlocks_diag, exp_fromBlocks_diag, NormedSpace.exp_zero, hexp_pi,
        exp_blockDiagonal'_two]
      congr 2
      funext k
      exact exp_skew2Block (D.angles k)
    have hnorm_sq : ‖mkΩ s‖ ^ 2 = ∑ i, (D.signedAngles i) ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_sq]
      have h1 : (∑ i : n, ∑ j : n, mkΩ s i j ^ 2) =
          ∑ a : BlockIdx D.n₀ D.n_pi D.m, ∑ b : BlockIdx D.n₀ D.n_pi D.m, Ω_raw a b ^ 2 := by
        rw [← D.equiv.sum_comp]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← D.equiv.sum_comp]
        simp [mkΩ, Ω_raw, Matrix.reindex_apply, Matrix.submatrix_apply]
      have h0_part : (∑ i₀ : Fin D.n₀,
          (((∑ j₀ : Fin D.n₀, Ω_raw (Sum.inl (Sum.inl i₀)) (Sum.inl (Sum.inl j₀)) ^ 2) +
            ∑ jpi : Fin D.n_pi, Ω_raw (Sum.inl (Sum.inl i₀)) (Sum.inl (Sum.inr jpi)) ^ 2) +
          ∑ k : Fin D.m, ∑ j2 : Fin 2, Ω_raw (Sum.inl (Sum.inl i₀)) (Sum.inr ⟨k, j2⟩) ^ 2)) =
          ∑ i₀ : Fin D.n₀, D.signedAngles (Sum.inl (Sum.inl i₀)) ^ 2 := by
        refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
        simp [Ω_raw]
      have hpi_part : (∑ ipi : Fin D.n_pi,
          (((∑ j₀ : Fin D.n₀, Ω_raw (Sum.inl (Sum.inr ipi)) (Sum.inl (Sum.inl j₀)) ^ 2) +
            ∑ jpi : Fin D.n_pi, Ω_raw (Sum.inl (Sum.inr ipi)) (Sum.inl (Sum.inr jpi)) ^ 2) +
          ∑ k : Fin D.m, ∑ j2 : Fin 2, Ω_raw (Sum.inl (Sum.inr ipi)) (Sum.inr ⟨k, j2⟩) ^ 2)) =
          ∑ ipi : Fin D.n_pi, D.signedAngles (Sum.inl (Sum.inr ipi)) ^ 2 := by
        have hsub : (∑ ipi : Fin D.n_pi, ∑ jpi : Fin D.n_pi, mkΩpi s ipi jpi ^ 2) =
            ∑ _ipi : Fin D.n_pi, Real.pi ^ 2 := by
          rw [← ePi.sum_comp]
          have hL : (∑ q : (_ : Fin p) × Fin 2, ∑ jpi : Fin D.n_pi, mkΩpi s (ePi q) jpi ^ 2) =
              ∑ _q : (_ : Fin p) × Fin 2, Real.pi ^ 2 := by
            refine Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ ?_
            rw [← ePi.sum_comp]
            simp_rw [Fintype.sum_sigma]
            rw [Finset.sum_eq_single a]
            · rw [Fin.sum_univ_two]
              fin_cases b <;> by_cases ha : a = ⟨0, hp_pos⟩ <;>
                simp [mkΩpi, Matrix.reindex_apply, Matrix.blockDiagonal'_apply, ha, hs_sq]
            · intro a' _ ha'
              simp [mkΩpi, Matrix.reindex_apply, Matrix.blockDiagonal'_apply, Ne.symm ha']
            · intro hmem; exact absurd (Finset.mem_univ a) hmem
          have hR : (∑ _ipi : Fin D.n_pi, Real.pi ^ 2) =
              ∑ _q : (_ : Fin p) × Fin 2, Real.pi ^ 2 := by
            rw [← ePi.sum_comp]
          exact hL.trans hR.symm
        calc
          _ = ∑ ipi : Fin D.n_pi, ∑ jpi : Fin D.n_pi, mkΩpi s ipi jpi ^ 2 := by
            simp [Ω_raw]
          _ = ∑ _ipi : Fin D.n_pi, Real.pi ^ 2 := hsub
          _ = ∑ ipi : Fin D.n_pi, D.signedAngles (Sum.inl (Sum.inr ipi)) ^ 2 := rfl
      have hm_part : (∑ k : Fin D.m, ∑ j2 : Fin 2,
          (((∑ j₀ : Fin D.n₀, Ω_raw (Sum.inr ⟨k, j2⟩) (Sum.inl (Sum.inl j₀)) ^ 2) +
            ∑ jpi : Fin D.n_pi, Ω_raw (Sum.inr ⟨k, j2⟩) (Sum.inl (Sum.inr jpi)) ^ 2) +
          ∑ k' : Fin D.m, ∑ j2' : Fin 2, Ω_raw (Sum.inr ⟨k, j2⟩) (Sum.inr ⟨k', j2'⟩) ^ 2)) =
          ∑ k : Fin D.m, ∑ j2 : Fin 2, D.signedAngles (Sum.inr ⟨k, j2⟩) ^ 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [Ω_raw, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero,
          zero_add]
        rw [Finset.sum_eq_single k, Finset.sum_eq_single k, Fin.sum_univ_two, Fin.sum_univ_two]
        · simp [Matrix.blockDiagonal'_apply, skew2Block_apply]
        · intro k' _ hk'; simp [Matrix.blockDiagonal'_apply, Ne.symm hk']
        · intro hmem; exact absurd (Finset.mem_univ k) hmem
        · intro k' _ hk'; simp [Matrix.blockDiagonal'_apply, Ne.symm hk']
        · intro hmem; exact absurd (Finset.mem_univ k) hmem
      rw [h1, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
        Fintype.sum_sum_type]
      simp_rw [Fintype.sum_sum_type, Fintype.sum_sigma]
      rw [h0_part, hpi_part, hm_part]
    refine ⟨hskew, hexp, ?_⟩
    rw [eq_comm,
      Real.sqrt_eq_iff_eq_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (norm_nonneg _),
      hnorm_sq]
  obtain ⟨hskew1, hexp1, hnorm1⟩ := hprops Real.pi (Or.inl rfl)
  obtain ⟨hskew2, hexp2, hnorm2⟩ := hprops (-Real.pi) (Or.inr rfl)
  let Ω₁ := (P : Matrix n n ℝ) * mkΩ Real.pi * (P : Matrix n n ℝ)ᵀ
  let Ω₂ := (P : Matrix n n ℝ) * mkΩ (-Real.pi) * (P : Matrix n n ℝ)ᵀ
  have hΩ₁_skew : Ω₁ᵀ = -Ω₁ := by
    simp only [Ω₁, Matrix.transpose_mul, Matrix.transpose_transpose, hskew1,
      Matrix.mul_neg, neg_mul, Matrix.mul_assoc]
  have hΩ₂_skew : Ω₂ᵀ = -Ω₂ := by
    simp only [Ω₂, Matrix.transpose_mul, Matrix.transpose_transpose, hskew2,
      Matrix.mul_neg, neg_mul, Matrix.mul_assoc]
  have hexp_eval : ∀ (Ω : Matrix n n ℝ),
      Ωᵀ = -Ω → NormedSpace.exp Ω = D.blockDiag →
      orthExp X ((X : Matrix n n ℝ) * ((P : Matrix n n ℝ) * Ω * (P : Matrix n n ℝ)ᵀ)) = Y := by
    intro Ω hΩ he
    have hsk : ((P : Matrix n n ℝ) * Ω * (P : Matrix n n ℝ)ᵀ)ᵀ =
        -((P : Matrix n n ℝ) * Ω * (P : Matrix n n ℝ)ᵀ) := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hΩ,
        Matrix.mul_neg, neg_mul, Matrix.mul_assoc]
    ext1
    rw [coe_orthExp_mul_of_transpose_eq_neg X hsk, ← orth_inv_eq_transpose P,
      Matrix.exp_conj _ _ (orth_isUnit P), he, orth_inv_eq_transpose P, ← hdecomp]
    have hmul_val : ((X⁻¹ * Y : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) =
        (X : Matrix n n ℝ)ᵀ * (Y : Matrix n n ℝ) := rfl
    rw [hmul_val, ← Matrix.mul_assoc, orth_mul_transpose_self X, Matrix.one_mul]
  have hne : (X : Matrix n n ℝ) * Ω₁ ≠ (X : Matrix n n ℝ) * Ω₂ := by
    intro h
    have h1 : Ω₁ = Ω₂ := by
      have h2 := congrArg ((X : Matrix n n ℝ)ᵀ * ·) h
      simpa only [← Matrix.mul_assoc, orth_transpose_mul_self X, Matrix.one_mul] using h2
    have h3 : mkΩ Real.pi = mkΩ (-Real.pi) := by
      have h4 := congrArg (fun M ↦ (P : Matrix n n ℝ)ᵀ * M * (P : Matrix n n ℝ)) h1
      dsimp only [Ω₁, Ω₂] at h4
      simp only [← Matrix.mul_assoc, orth_transpose_mul_self P, Matrix.one_mul] at h4
      simp only [Matrix.mul_assoc, orth_transpose_mul_self P, Matrix.mul_one] at h4
      exact h4
    let a := D.equiv (Sum.inl (Sum.inr (ePi ⟨⟨0, hp_pos⟩, 0⟩)))
    let b := D.equiv (Sum.inl (Sum.inr (ePi ⟨⟨0, hp_pos⟩, 1⟩)))
    have hentry := congrFun (congrFun h3 a) b
    have hval1 : mkΩ Real.pi a b = -Real.pi := by
      simp [mkΩ, mkΩpi, a, b, Matrix.reindex_apply]
    have hval2 : mkΩ (-Real.pi) a b = Real.pi := by
      simp [mkΩ, mkΩpi, a, b, Matrix.reindex_apply]
    linarith [Real.pi_pos]
  refine ⟨(X : Matrix n n ℝ) * Ω₁, (X : Matrix n n ℝ) * Ω₂, hne,
    isOrthTangent_mul_of_transpose_eq_neg X hΩ₁_skew,
    isOrthTangent_mul_of_transpose_eq_neg X hΩ₂_skew,
    hexp_eval _ hskew1 hexp1, hexp_eval _ hskew2 hexp2, ?_, ?_⟩
  · rw [orthDist_eq_norm_signedAngles X Y D P hdecomp ⟨p, hp⟩,
      frobenius_norm_mul_left_orth X Ω₁]
    dsimp only [Ω₁]
    rw [show (P : Matrix n n ℝ)ᵀ = ((P⁻¹ : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) from rfl,
      frobenius_norm_mul_right_orth P⁻¹, frobenius_norm_mul_left_orth P, hnorm1]
  · rw [orthDist_eq_norm_signedAngles X Y D P hdecomp ⟨p, hp⟩,
      frobenius_norm_mul_left_orth X Ω₂]
    dsimp only [Ω₂]
    rw [show (P : Matrix n n ℝ)ᵀ = ((P⁻¹ : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) from rfl,
      frobenius_norm_mul_right_orth P⁻¹, frobenius_norm_mul_left_orth P, hnorm2]

end ConnectedAndGeodesics

end Papers.arxiv_2412_13990
