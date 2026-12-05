module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anil Damle, Silke Glas, Alex Townsend,
   Annan Yu, "How to reveal the rank of a matrix?", arXiv:2405.04330,
   https://arxiv.org/abs/2405.04330. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04330.NecessaryConditions

/-!
# Sharpness Examples for GE Necessity (`arXiv:2405.04330`)

Formalizes the two sharpness witnesses (`ex:FirstOne` and `ex:AnotherOne`) from Section 6.1 of
Anil Damle, Silke Glas, Alex Townsend, and Annan Yu, *"How to reveal the rank of a matrix?"*
(`arXiv:2405.04330`), showing that the `ν² + μ²` bound in `necessaryLU` cannot be lowered below
`max(ν², μ²)`:

- `necessaryLU_mu_sharp_witness` (`ex:FirstOne`): `4 × 4` diagonal family achieving ratio `μ²`
  with `ν = 0`.
- `necessaryLU_nu_sharp_witness` (`ex:AnotherOne`): `5 × 5` family achieving ratio `ν²` with
  `μ = 1`.

## Formalization Notes

In `ex:AnotherOne` (`§6.1`), `F.schur = Matrix.diagonal ![0, 1]` rather than the `2 × 2` identity
`I_2` stated in prose, though `l2OpNorm F.schur = 1` and all claims of the example still hold.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2405_04330

/-! ### Sharpness Examples for GE Necessity (`ex:FirstOne`, `ex:AnotherOne`) -/

section GENecessitySharpness

private lemma l2OpNorm_diagonal_le {n : ℕ} (d : Fin n → ℝ) (B : ℝ)
    (hB : ∀ i, |d i| ≤ B) (hB0 : 0 ≤ B) : l2OpNorm (Matrix.diagonal d) ≤ B := by
  rw [l2OpNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hB0 fun x ↦ ?_
  have hsq : ‖(Matrix.toEuclideanLin (Matrix.diagonal d)) x‖ ^ 2 ≤ (B * ‖x‖) ^ 2 := by
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have happ : ((Matrix.toEuclideanLin (Matrix.diagonal d)) x).ofLp i = d i * x.ofLp i := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, happ, sq_abs, sq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.mp (hB i)).1 (abs_le.mp (hB i)).2)
      (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB0 (norm_nonneg x))).mp hsq

private lemma l2OpNorm_diagonal_ge {n : ℕ} (d : Fin n → ℝ) (i : Fin n) :
    |d i| ≤ l2OpNorm (Matrix.diagonal d) := by
  have h := Matrix.abs_entry_le_entryMaxNorm (Matrix.diagonal d) i i
  rw [Matrix.diagonal_apply_eq] at h
  exact h.trans (entryMaxNorm_le_l2OpNorm _)

/-- **`ex:FirstOne`**: for `μ > 1`, `A = diag(1, μ⁻¹, μ, 1)` and principal `2 × 2` pivot `A₁₁`
satisfy the three conditions of `necessaryLU` with `ν = 0`, yet swapping `(1, 1) ↔ (2, 2)` gives
volume ratio `μ²`, so `A₁₁` is not `γ`-near-local maximum volume for any `γ < μ²`. -/
theorem necessaryLU_mu_sharp_witness {μ : ℝ} (hμ : 1 < μ) :
    let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, μ⁻¹, μ, 1]
    let u0 : SubmatrixNode 4 4 2 2 :=
      nodeOfEmb (headEmb (by decide : 2 ≤ 4)) (headEmb (by decide : 2 ≤ 4))
    ∃ F : PartialLU A 2,
      F.rowPerm = 1 ∧ F.colPerm = 1 ∧
      Matrix.matrixSingularValue A 1 ≤ μ * Matrix.matrixSingularValue F.A11 1 ∧
      l2OpNorm F.schur ≤ μ * Matrix.matrixSingularValue A 2 ∧
      InterpolativeBoundsGE F 0 ∧
      (∀ γ : ℝ, γ < μ ^ 2 → ¬ IsNearLocalMaxVolSubmatrix A u0 γ) := by
  intro A u0
  have hμ_pos : 0 < μ := by linarith
  have hdet_A11 : IsUnit (((1 : Equiv.Perm (Fin 4)).permMatrix ℝ * A *
      (1 : Equiv.Perm (Fin 4)).permMatrix ℝ).submatrix
      (headEmb (by decide : 2 ≤ 4)) (headEmb (by decide : 2 ≤ 4))).det := by
    have hsub : ((1 : Equiv.Perm (Fin 4)).permMatrix ℝ * A *
        (1 : Equiv.Perm (Fin 4)).permMatrix ℝ).submatrix
        (headEmb (by decide : 2 ≤ 4)) (headEmb (by decide : 2 ≤ 4)) =
        Matrix.diagonal ![1, μ⁻¹] := by
      ext i j
      rw [Matrix.permMatrix_one, Matrix.one_mul, Matrix.mul_one, Matrix.submatrix_apply]
      fin_cases i <;> fin_cases j <;> simp [A]
    rw [hsub, Matrix.det_diagonal]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_mul, isUnit_iff_ne_zero, ne_eq, inv_eq_zero]
    exact hμ_pos.ne'
  let F : PartialLU A 2 := ⟨by decide, by decide, 1, 1, hdet_A11⟩
  have hF_perm : F.permuted = A := by
    rw [PartialLU.permuted_def]; simp [F, Matrix.permMatrix_one]
  have hF_A11 : F.A11 = Matrix.diagonal ![1, μ⁻¹] := by
    ext i j
    rw [PartialLU.A11_def, hF_perm, Matrix.submatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [A]
  have hF_A12 : F.A12 = 0 := by
    ext i j
    rw [PartialLU.A12_def, hF_perm, Matrix.submatrix_apply]
    fin_cases i <;> fin_cases j <;> rfl
  have hF_A21 : F.A21 = 0 := by
    ext i j
    rw [PartialLU.A21_def, hF_perm, Matrix.submatrix_apply]
    fin_cases i <;> fin_cases j <;> rfl
  have hF_A22 : F.A22 = Matrix.diagonal ![μ, 1] := by
    ext i j
    rw [PartialLU.A22_def, hF_perm, Matrix.submatrix_apply]
    fin_cases i <;> fin_cases j <;> rfl
  have hF_schur : F.schur = Matrix.diagonal ![μ, 1] := by
    rw [PartialLU.schur_def, hF_A21, hF_A12, Matrix.zero_mul, Matrix.zero_mul, sub_zero, hF_A22]
  have hA11_det : IsUnit F.A11.det := F.hA11_det
  have hA11_sv : Matrix.matrixSingularValue F.A11 1 = μ⁻¹ := by
    have hinv : F.A11⁻¹ = Matrix.diagonal ![1, μ] := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hF_A11, Matrix.diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> simp [hμ_pos.ne']
    have hl2 : l2OpNorm F.A11⁻¹ = μ := by
      refine le_antisymm ?_ ?_
      · rw [hinv]
        refine l2OpNorm_diagonal_le _ μ (fun i ↦ ?_) hμ_pos.le
        fin_cases i <;> simp [abs_of_pos hμ_pos, hμ.le]
      · rw [hinv]
        simpa [abs_of_pos hμ_pos] using l2OpNorm_diagonal_ge ![1, μ] 1
    have h1 := l2OpNorm_inv_eq_inv_last_sv (by decide : 1 ≤ 2) hA11_det
    rw [hl2, one_div] at h1
    calc Matrix.matrixSingularValue F.A11 (2 - 1)
        = (Matrix.matrixSingularValue F.A11 (2 - 1))⁻¹⁻¹ := (inv_inv _).symm
      _ = μ⁻¹ := by rw [← h1]
  have hA_sv1_le : Matrix.matrixSingularValue A 1 ≤ 1 := by
    let B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.single 2 2 μ
    have hB_rk : B.rank ≤ 1 := by
      let u : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 2 then μ else 0
      let v : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of fun _ j ↦ if j = 2 then 1 else 0
      have hBu : B = u * v := by
        ext i j
        by_cases hi : i = 2 <;> by_cases hj : j = 2
        · subst hi; subst hj; simp [B, u, v, Matrix.mul_apply]
        · subst hi; simp [B, u, v, Matrix.mul_apply, hj, Ne.symm hj]
        · subst hj; simp [B, u, v, Matrix.mul_apply, hi, Ne.symm hi]
        · simp [B, u, v, Matrix.mul_apply, hi, Ne.symm hi]
      rw [hBu]
      exact (Matrix.rank_mul_le_right u v).trans (by simpa using v.rank_le_card_height)
    have hAB : A - B = Matrix.diagonal ![1, μ⁻¹, 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, B]
    have hey := (Matrix.eckartYoung_isLeast_l2OpNorm_sub A 1).2 ⟨B, hB_rk, rfl⟩
    change Matrix.matrixSingularValue A 1 ≤ l2OpNorm (A - B) at hey
    refine hey.trans ?_
    rw [hAB]
    refine l2OpNorm_diagonal_le _ 1 (fun i ↦ ?_) zero_le_one
    have hinv_le1 : μ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hμ.le
    fin_cases i <;> simp [abs_of_pos (inv_pos.mpr hμ_pos), hinv_le1]
  have hA_sv2_ge : 1 ≤ Matrix.matrixSingularValue A 2 := by
    let e : Fin 3 ↪ Fin 4 := ⟨![0, 2, 3], by decide⟩
    let D3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, μ, 1]
    have hsub3 : A.submatrix e e = D3 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, e, D3]
    have hD3_det : IsUnit D3.det := by
      rw [Matrix.det_diagonal]; simp [Fin.prod_univ_three, hμ_pos.ne']
    have hD3_inv : D3⁻¹ = Matrix.diagonal ![1, μ⁻¹, 1] := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> simp [hμ_pos.ne']
    have hl2 : l2OpNorm D3⁻¹ ≤ 1 := by
      rw [hD3_inv]
      refine l2OpNorm_diagonal_le _ 1 (fun i ↦ ?_) zero_le_one
      have hinv_le1 : μ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hμ.le
      fin_cases i <;> simp [abs_of_pos (inv_pos.mpr hμ_pos), hinv_le1]
    have hinv_eq := l2OpNorm_inv_eq_inv_last_sv (by decide : 1 ≤ 3) hD3_det
    rw [one_div] at hinv_eq
    have hpos3 := matrixSingularValue_last_pos_of_isUnit (by decide : 1 ≤ 3) hD3_det
    have h1_D3 : 1 ≤ Matrix.matrixSingularValue D3 2 := by
      have hl2' : (Matrix.matrixSingularValue D3 2)⁻¹ ≤ 1 := hinv_eq ▸ hl2
      exact (inv_le_one_iff₀.mp hl2').resolve_left (not_le_of_gt hpos3)
    exact h1_D3.trans (hsub3 ▸ Matrix.matrixSingularValue_submatrix_le A e.injective e.injective 2)
  have hSchur_l2 : l2OpNorm F.schur ≤ μ := by
    rw [hF_schur]
    refine l2OpNorm_diagonal_le _ μ (fun i ↦ ?_) hμ_pos.le
    fin_cases i <;> simp [abs_of_pos hμ_pos, hμ.le]
  refine ⟨F, rfl, rfl, ?_, ?_, ?_, fun γ hγ hnear ↦ ?_⟩
  · rw [hA11_sv, mul_inv_cancel₀ hμ_pos.ne']; exact hA_sv1_le
  · exact hSchur_l2.trans (le_mul_of_one_le_right hμ_pos.le hA_sv2_ge)
  · rw [interpolativeBoundsGE_def, hF_A21, hF_A12, Matrix.zero_mul, Matrix.mul_zero]
    simp
  · let e : Fin 2 ↪ Fin 4 := ⟨![0, 2], by decide⟩
    let v : SubmatrixNode 4 4 2 2 := nodeOfEmb e e
    have hvr : (v.1.1 \ u0.1.1).card ≤ 1 := by
      have hsub : v.1.1 \ u0.1.1 ⊆ {2} := by
        intro x hx
        have hx1 := (Finset.mem_sdiff.mp hx).1
        have hx2 := (Finset.mem_sdiff.mp hx).2
        simp only [v, nodeOfEmb_fst_val, Finset.mem_image, Finset.mem_univ, true_and, e] at hx1
        simp only [u0, nodeOfEmb_fst_val, Finset.mem_image, Finset.mem_univ, true_and] at hx2
        rcases hx1 with ⟨a, rfl⟩
        fin_cases a
        · exfalso; apply hx2; exact ⟨0, rfl⟩
        · exact Finset.mem_singleton_self _
      exact (Finset.card_le_card hsub).trans (by simp)
    have hvc : (v.2.1 \ u0.2.1).card ≤ 1 := hvr
    have hle := hnear.2 v hvr hvc
    have hvol_v : Matrix.matrixVolume (submatrixOf A v) = μ := by
      rw [matrixVolume_submatrixOf_nodeOfEmb, Matrix.matrixVolume_eq_abs_det]
      have hsub : A.submatrix e e = Matrix.diagonal ![1, μ] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [A, e]
      rw [hsub, Matrix.det_diagonal]
      simp [Fin.prod_univ_two, abs_of_pos hμ_pos]
    have hvol_u : Matrix.matrixVolume (submatrixOf A u0) = μ⁻¹ := by
      rw [matrixVolume_submatrixOf_nodeOfEmb, Matrix.matrixVolume_eq_abs_det]
      have hsub : A.submatrix (headEmb (by decide : 2 ≤ 4))
          (headEmb (by decide : 2 ≤ 4)) = Matrix.diagonal ![1, μ⁻¹] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [A]
      rw [hsub, Matrix.det_diagonal]
      simp [Fin.prod_univ_two, abs_of_pos (inv_pos.mpr hμ_pos)]
    rw [hvol_v, hvol_u] at hle
    have hle' : μ ^ 2 ≤ γ := by
      calc μ ^ 2 = μ * μ := sq μ
        _ ≤ (γ * μ⁻¹) * μ := mul_le_mul_of_nonneg_right hle hμ_pos.le
        _ = γ := by field_simp [hμ_pos.ne']
    linarith

/-- **`ex:AnotherOne`**: for `ν > 1`, the explicit `5 × 5` matrix with principal `3 × 3` identity
block `A₁₁ = I₃` satisfies `σ₃(A) = σ₄(A) = 1`, `‖S(A₁₁)‖₂ = 1`, and `InterpolativeBoundsGE F ν`,
yet swapping rows/cols to `[1, 2, 3] × [0, 2, 3]` yields volume `ν²`. (Note `F.schur = diag(0, 1)`
rather than `I₂`.) -/
theorem necessaryLU_nu_sharp_witness {ν : ℝ} (hν : 1 < ν) :
    let A : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of ![
      ![1, 0, 0, 1, 0],
      ![0, 1, 0, ν, 0],
      ![0, 0, 1, 0, 0],
      ![-ν, 1, 0, 0, 0],
      ![0, 0, 0, 0, 1]]
    let u0 : SubmatrixNode 5 5 3 3 :=
      nodeOfEmb (headEmb (by decide : 3 ≤ 5)) (headEmb (by decide : 3 ≤ 5))
    ∃ F : PartialLU A 3,
      F.rowPerm = 1 ∧ F.colPerm = 1 ∧
      F.schur = Matrix.diagonal ![0, 1] ∧
      Matrix.matrixSingularValue A 2 ≤ 1 * Matrix.matrixSingularValue F.A11 2 ∧
      l2OpNorm F.schur ≤ 1 * Matrix.matrixSingularValue A 3 ∧
      InterpolativeBoundsGE F ν ∧
      (∀ γ : ℝ, γ < ν ^ 2 → ¬ IsNearLocalMaxVolSubmatrix A u0 γ) := by
  intro A u0
  have hν_pos : 0 < ν := by linarith
  have hdet_A11 : IsUnit (((1 : Equiv.Perm (Fin 5)).permMatrix ℝ * A *
      (1 : Equiv.Perm (Fin 5)).permMatrix ℝ).submatrix
      (headEmb (by decide : 3 ≤ 5)) (headEmb (by decide : 3 ≤ 5))).det := by
    have hsub : ((1 : Equiv.Perm (Fin 5)).permMatrix ℝ * A *
        (1 : Equiv.Perm (Fin 5)).permMatrix ℝ).submatrix
        (headEmb (by decide : 3 ≤ 5)) (headEmb (by decide : 3 ≤ 5)) = 1 := by
      ext i j
      rw [Matrix.permMatrix_one, Matrix.one_mul, Matrix.mul_one, Matrix.submatrix_apply]
      fin_cases i <;> fin_cases j <;> simp [A]
    rw [hsub, Matrix.det_one]
    exact isUnit_one
  let F : PartialLU A 3 := ⟨by decide, by decide, 1, 1, hdet_A11⟩
  have hF_perm : F.permuted = A := by
    rw [PartialLU.permuted_def]; simp [F, Matrix.permMatrix_one]
  have hF_A11 : F.A11 = 1 := by
    ext i j
    rw [PartialLU.A11_def, hF_perm, Matrix.submatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [A]
  have hF_A12 : F.A12 = Matrix.of ![![1, 0], ![ν, 0], ![0, 0]] := by
    ext i j
    rw [PartialLU.A12_def, hF_perm, Matrix.submatrix_apply]
    fin_cases i <;> fin_cases j <;> rfl
  have hF_A21 : F.A21 = Matrix.of ![![-ν, 1, 0], ![0, 0, 0]] := by
    ext i j
    rw [PartialLU.A21_def, hF_perm, Matrix.submatrix_apply]
    fin_cases i <;> fin_cases j <;> rfl
  have hF_A22 : F.A22 = Matrix.diagonal ![0, 1] := by
    ext i j
    rw [PartialLU.A22_def, hF_perm, Matrix.submatrix_apply]
    fin_cases i <;> fin_cases j <;> rfl
  have hF_schur : F.schur = Matrix.diagonal ![0, 1] := by
    rw [PartialLU.schur_def, hF_A11, inv_one, Matrix.mul_one, hF_A21, hF_A12, hF_A22]
    have hzero : Matrix.of ![![-ν, 1, 0], ![0, 0, 0]] *
        Matrix.of ![![1, 0], ![ν, 0], ![0, 0]] = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
    rw [hzero, sub_zero]
  have hA11_det : IsUnit F.A11.det := F.hA11_det
  have hA11_sv : Matrix.matrixSingularValue F.A11 2 = 1 := by
    have hinv := l2OpNorm_inv_eq_inv_last_sv (by decide : 1 ≤ 3) hA11_det
    rw [hF_A11, inv_one, l2OpNorm_one, one_div] at hinv
    calc Matrix.matrixSingularValue F.A11 2
        = (Matrix.matrixSingularValue F.A11 2)⁻¹⁻¹ := (inv_inv _).symm
      _ = (Matrix.matrixSingularValue (1 : Matrix (Fin 3) (Fin 3) ℝ) (3 - 1))⁻¹⁻¹ := by
          rw [hF_A11]
      _ = 1 := by rw [← hinv, inv_one]
  have hA_sv2_le : Matrix.matrixSingularValue A 2 ≤ 1 := by
    let u : Matrix (Fin 5) (Fin 2) ℝ := Matrix.of ![
      ![1, 0], ![0, 1], ![0, 0], ![-ν, 1], ![0, 0]]
    let v : Matrix (Fin 2) (Fin 5) ℝ := Matrix.of ![
      ![1, 0, 0, 1, 0], ![0, 1, 0, ν, 0]]
    let A2 : Matrix (Fin 5) (Fin 5) ℝ := u * v
    have hA2_rk : A2.rank ≤ 2 :=
      (Matrix.rank_mul_le_right u v).trans (by simpa using v.rank_le_card_height)
    have hdiff : A - A2 = Matrix.diagonal ![0, 0, 1, 0, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, A2, u, v]
    have hey := (Matrix.eckartYoung_isLeast_l2OpNorm_sub A 2).2 ⟨A2, hA2_rk, rfl⟩
    change Matrix.matrixSingularValue A 2 ≤ l2OpNorm (A - A2) at hey
    refine hey.trans ?_
    rw [hdiff]
    refine l2OpNorm_diagonal_le _ 1 (fun i ↦ ?_) zero_le_one
    fin_cases i <;> simp
  have hA_sv3_ge : 1 ≤ Matrix.matrixSingularValue A 3 := by
    let e : Fin 4 ↪ Fin 5 := ⟨![0, 1, 2, 4], by decide⟩
    have hsub4 : A.submatrix e e = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, e]
    have h1_det : IsUnit (1 : Matrix (Fin 4) (Fin 4) ℝ).det := by
      rw [Matrix.det_one]; exact isUnit_one
    have hinv := l2OpNorm_inv_eq_inv_last_sv (by decide : 1 ≤ 4) h1_det
    rw [inv_one, l2OpNorm_one, one_div] at hinv
    have h1_sv : Matrix.matrixSingularValue (1 : Matrix (Fin 4) (Fin 4) ℝ) 3 = 1 := by
      calc Matrix.matrixSingularValue (1 : Matrix (Fin 4) (Fin 4) ℝ) (4 - 1)
          = (Matrix.matrixSingularValue (1 : Matrix (Fin 4) (Fin 4) ℝ) (4 - 1))⁻¹⁻¹ :=
            (inv_inv _).symm
        _ = 1 := by rw [← hinv, inv_one]
    calc (1 : ℝ) = Matrix.matrixSingularValue (1 : Matrix (Fin 4) (Fin 4) ℝ) 3 := h1_sv.symm
      _ = Matrix.matrixSingularValue (A.submatrix e e) 3 := by rw [hsub4]
      _ ≤ Matrix.matrixSingularValue A 3 :=
          Matrix.matrixSingularValue_submatrix_le A e.injective e.injective 3
  have hSchur_l2 : l2OpNorm F.schur ≤ 1 := by
    rw [hF_schur]
    refine l2OpNorm_diagonal_le _ 1 (fun i ↦ ?_) zero_le_one
    fin_cases i <;> simp
  have hinterp : InterpolativeBoundsGE F ν := by
    rw [interpolativeBoundsGE_def, hF_A11, inv_one, Matrix.mul_one, Matrix.one_mul,
      hF_A21, hF_A12, Matrix.entryMaxNorm_le_iff, Matrix.entryMaxNorm_le_iff]
    refine ⟨⟨by linarith, fun i j ↦ ?_⟩, ⟨by linarith, fun i j ↦ ?_⟩⟩
    · fin_cases i <;> fin_cases j <;> simp [abs_of_pos hν_pos, hν_pos.le, hν.le]
    · fin_cases i <;> fin_cases j <;> simp [abs_of_pos hν_pos, hν_pos.le, hν.le]
  refine ⟨F, rfl, rfl, hF_schur, ?_, ?_, hinterp, fun γ hγ hnear ↦ ?_⟩
  · rw [hA11_sv, mul_one]; exact hA_sv2_le
  · rw [one_mul]; exact hSchur_l2.trans hA_sv3_ge
  · let er : Fin 3 ↪ Fin 5 := ⟨![1, 2, 3], by decide⟩
    let ec : Fin 3 ↪ Fin 5 := ⟨![0, 2, 3], by decide⟩
    let v : SubmatrixNode 5 5 3 3 := nodeOfEmb er ec
    have hvr : (v.1.1 \ u0.1.1).card ≤ 1 := by
      have hsub : v.1.1 \ u0.1.1 ⊆ {3} := by
        intro x hx
        have hx1 := (Finset.mem_sdiff.mp hx).1
        have hx2 := (Finset.mem_sdiff.mp hx).2
        simp only [v, nodeOfEmb_fst_val, Finset.mem_image, Finset.mem_univ, true_and, er] at hx1
        simp only [u0, nodeOfEmb_fst_val, Finset.mem_image, Finset.mem_univ, true_and] at hx2
        rcases hx1 with ⟨a, rfl⟩
        fin_cases a
        · exfalso; apply hx2; exact ⟨1, rfl⟩
        · exfalso; apply hx2; exact ⟨2, rfl⟩
        · exact Finset.mem_singleton_self _
      exact (Finset.card_le_card hsub).trans (by simp)
    have hvc : (v.2.1 \ u0.2.1).card ≤ 1 := by
      have hsub : v.2.1 \ u0.2.1 ⊆ {3} := by
        intro x hx
        have hx1 := (Finset.mem_sdiff.mp hx).1
        have hx2 := (Finset.mem_sdiff.mp hx).2
        simp only [v, nodeOfEmb_snd_val, Finset.mem_image, Finset.mem_univ, true_and, ec] at hx1
        simp only [u0, nodeOfEmb_snd_val, Finset.mem_image, Finset.mem_univ, true_and] at hx2
        rcases hx1 with ⟨a, rfl⟩
        fin_cases a
        · exfalso; apply hx2; exact ⟨0, rfl⟩
        · exfalso; apply hx2; exact ⟨2, rfl⟩
        · exact Finset.mem_singleton_self _
      exact (Finset.card_le_card hsub).trans (by simp)
    have hle := hnear.2 v hvr hvc
    have hvol_v : Matrix.matrixVolume (submatrixOf A v) = ν ^ 2 := by
      rw [matrixVolume_submatrixOf_nodeOfEmb, Matrix.matrixVolume_eq_abs_det]
      have hsub : A.submatrix er ec = Matrix.of ![![0, 0, ν], ![0, 1, 0], ![-ν, 0, 0]] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [A, er, ec]
      have hdet : (Matrix.of ![![0, 0, ν], ![0, 1, 0], ![-ν, 0, 0]]).det = ν ^ 2 := by
        rw [Matrix.det_fin_three]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two]
        norm_num
        ring
      rw [hsub, hdet, abs_of_nonneg (sq_nonneg ν)]
    have hvol_u : Matrix.matrixVolume (submatrixOf A u0) = 1 := by
      rw [matrixVolume_submatrixOf_nodeOfEmb, Matrix.matrixVolume_eq_abs_det]
      have hsub : A.submatrix (headEmb (by decide : 3 ≤ 5))
          (headEmb (by decide : 3 ≤ 5)) = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [A]
      rw [hsub, Matrix.det_one, abs_one]
    rw [hvol_v, hvol_u, mul_one] at hle
    linarith

end GENecessitySharpness

end Papers.arxiv_2405_04330
