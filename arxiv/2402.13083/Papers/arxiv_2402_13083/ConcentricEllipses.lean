module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregor Dolinar, Dijana Ilišević, Bojan
   Kuzma, Janko Marovt, "Bi-monotone maps on the set of all variance-covariance matrices with
   respect to minus partial order", arXiv:2402.13083 (v1), https://arxiv.org/abs/2402.13083,
   DOI: https://doi.org/10.1016/j.laa.2024.10.025. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2402_13083.PlanarEllipses
import Mathlib.Data.Set.Card

/-!
# Incidence Relations Among Concentric Ellipses (`arXiv:2402.13083v1`, Section 3 Part 1b)

This module builds on `Papers.arxiv_2402_13083.PlanarEllipses` to formalize the second half of
the geometric concentric-ellipse lemmas in Section 3 (lines 406–663) of G. Dolinar, D. Ilišević,
B. Kuzma, and J. Marovt, *"Bi-monotone maps on the set of all variance-covariance matrices with
respect to minus partial order"* (`arXiv:2402.13083v1`,
`MPO-PSD1.tex`): uniform containment preservation or reversal
(Lemma 3.2), unit-circle diagonal invariance (Lemma 3.3), and existence and closed-form formulas
for tilted unit-touching ellipses (Lemma 3.4 and Remark 3.5). All results in this module are
proved under standard Lean axioms.

## Main declarations

- **Containment preservation or reversal (Lemma 3.2)**:
  `Papers.arxiv_2402_13083.MapsConcentricEllipsesInto.preserves_or_reverses_containment`,
  `Papers.arxiv_2402_13083.MapsConcentricEllipsesInto.image_ellipseInt_eq_of_preserves`,
  `Papers.arxiv_2402_13083.MapsConcentricEllipsesInto.image_ellipseInt_diff_zero_eq_of_reverses`.
- **Unit-circle diagonal invariance (Lemma 3.3)**:
  `Papers.arxiv_2402_13083.exists_bijective_mapsConcentricEllipses_not_fix_unitVec`,
  `Papers.arxiv_2402_13083.mapsConcentricEllipses_unitCircle_diag_int_eq`,
  `Papers.arxiv_2402_13083.mapsConcentricEllipses_unitCircle_pos_diag`.
- **Tilted unit-touching ellipses (Lemma 3.4 & Remark 3.5)**:
  `Papers.arxiv_2402_13083.tiltedUnitEllipseMatrix`,
  `Papers.arxiv_2402_13083.tiltedUnitEllipseMatrix_eq_of`,
  `Papers.arxiv_2402_13083.posDef_tiltedUnitEllipseMatrix_iff`,
  `Papers.arxiv_2402_13083.touchesEllipse_tiltedUnitEllipseMatrix_unitCircle2D_iff`,
  `Papers.arxiv_2402_13083.tiltedTouchParam`,
  `Papers.arxiv_2402_13083.existsUnique_tiltedUnitEllipse_touching`,
  `Papers.arxiv_2402_13083.tiltedTouchParam_diagonal_sub_one`,
  `Papers.arxiv_2402_13083.tiltedTouchParam_diagonal_eq`,
  `Papers.arxiv_2402_13083.tiltedUnitEllipseMatrix_tiltedTouchParam_diagonal`.

## Source correspondence

- `\label{lem:preserves-containment}`:
  `Papers.arxiv_2402_13083.MapsConcentricEllipsesInto.preserves_or_reverses_containment`,
  `Papers.arxiv_2402_13083.MapsConcentricEllipsesInto.image_ellipseInt_eq_of_preserves`,
  `Papers.arxiv_2402_13083.MapsConcentricEllipsesInto.image_ellipseInt_diff_zero_eq_of_reverses`.
- `\label{lem:Phi(interior)=interior}`:
  `Papers.arxiv_2402_13083.mapsConcentricEllipses_unitCircle_diag_int_eq`,
  `Papers.arxiv_2402_13083.mapsConcentricEllipses_unitCircle_pos_diag`,
  `Papers.arxiv_2402_13083.exists_bijective_mapsConcentricEllipses_not_fix_unitVec`.
- `\label{Lemma_first_existence}`:
  `Papers.arxiv_2402_13083.existsUnique_tiltedUnitEllipse_touching`.
- `\label{Rmatrix}`, `\label{Rmatrixwithr}`:
  `Papers.arxiv_2402_13083.tiltedUnitEllipseMatrix_eq_of`,
  `Papers.arxiv_2402_13083.tiltedTouchParam_diagonal_sub_one`,
  `Papers.arxiv_2402_13083.tiltedTouchParam_diagonal_eq`,
  `Papers.arxiv_2402_13083.tiltedUnitEllipseMatrix_tiltedTouchParam_diagonal`.

## Formalization Notes

- Note 2 (`README.md#formalization-notes` Erratum 2; Lemma 3.3, lines 432–433 of
  `arXiv:2402.13083v1`): the statement asserts pointwise fixing of `(±1, 0)` and `(0, ±1)` for any
  invertible `T = diag(μ, λ)`. For `μ = λ = -1` (`T = -I₂`), `Φ x = -x` satisfies all hypotheses
  while negating the coordinate unit vectors
  (`Papers.arxiv_2402_13083.exists_bijective_mapsConcentricEllipses_not_fix_unitVec`). Setwise
  invariance of the unit circle, coordinate-axis unit pairs, and unit-disk interior holds for all
  `μ ≠ 0, λ ≠ 0` (`Papers.arxiv_2402_13083.mapsConcentricEllipses_unitCircle_diag_int_eq`), and
  pointwise fixing holds when `0 < μ` and `0 < λ` as assumed later in line 669
  (`Papers.arxiv_2402_13083.mapsConcentricEllipses_unitCircle_pos_diag`).
-/

public section

namespace Papers.arxiv_2402_13083

open Matrix Set
open scoped Matrix

/-! ### 5. Uniform preservation or reversal of strict containment -/

private lemma isUnit_mul_posDef_transpose_iff {M X : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsUnit M) :
    (M * X * Mᵀ).PosDef ↔ X.PosDef := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.IsUnit.posDef_star_right_conjugate_iff hM

private lemma conj_cancel_of_mul_eq_one {W L : Matrix (Fin 2) (Fin 2) ℝ} (hWL : W * L = 1)
    (X : Matrix (Fin 2) (Fin 2) ℝ) : W * (L * X * Lᵀ) * Wᵀ = X := by
  calc W * (L * X * Lᵀ) * Wᵀ = (W * L) * X * (W * L)ᵀ := by simp [transpose_mul, Matrix.mul_assoc]
    _ = X := by rw [hWL, transpose_one, one_mul, mul_one]

private lemma not_both_sub_posDef {X Y : Matrix (Fin 2) (Fin 2) ℝ}
    (h1 : (X - Y).PosDef) (h2 : (Y - X).PosDef) : False := by
  have h0 : (0 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by simpa using h1.add h2
  exact lt_irrefl (0 : ℝ) (h0.diag_pos (i := 0))

private lemma inter_eq_empty_iff_image {Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hbij : Function.Bijective Φ) {S T : Set (Fin 2 → ℝ)} :
    S ∩ T = ∅ ↔ Φ '' S ∩ Φ '' T = ∅ := by
  rw [← Set.image_inter hbij.injective, Set.image_eq_empty]

private lemma exists_touching_and_four_inter_of_nested {Q₁ Q₂ Q₃ : Matrix (Fin 2) (Fin 2) ℝ}
    (h₁ : Q₁.PosDef) (h₂ : Q₂.PosDef) (h₃ : Q₃.PosDef)
    (h12 : (Q₁ - Q₂).PosDef) (h23 : (Q₂ - Q₃).PosDef) :
    ∃ Q : Matrix (Fin 2) (Fin 2) ℝ, Q.PosDef ∧
      TouchesEllipse (planarEllipse Q) (planarEllipse Q₁) ∧
      TouchesEllipse (planarEllipse Q) (planarEllipse Q₃) ∧
      (planarEllipse Q ∩ planarEllipse Q₂).ncard = 4 := by
  have h13 : (Q₁ - Q₃).PosDef := by simpa only [sub_add_sub_cancel] using h12.add h23
  let U₃ : Matrix (Fin 2) (Fin 2) ℝ :=
    (h₃.isHermitian.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)
  let d₃ := h₃.isHermitian.eigenvalues
  have hd₃ : ∀ i, 0 < d₃ i := fun i ↦ h₃.eigenvalues_pos i
  let S₃ : Matrix (Fin 2) (Fin 2) ℝ := U₃ * Matrix.diagonal (fun i ↦ Real.sqrt (d₃ i))
  have hS₃_sq : S₃ * S₃ᵀ = Q₃ := by
    have hspec : Q₃ = U₃ * Matrix.diagonal d₃ * U₃ᵀ := by
      simpa [U₃, d₃, Matrix.star_eq_conjTranspose] using h₃.isHermitian.spectral_theorem
    have hdsq : Matrix.diagonal (fun i ↦ Real.sqrt (d₃ i)) *
        (Matrix.diagonal (fun i ↦ Real.sqrt (d₃ i)))ᵀ = Matrix.diagonal d₃ := by
      rw [diagonal_transpose, diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j <;> simp [hij, Real.mul_self_sqrt (hd₃ _).le]
    calc S₃ * S₃ᵀ = U₃ * (Matrix.diagonal (fun i ↦ Real.sqrt (d₃ i)) *
            (Matrix.diagonal (fun i ↦ Real.sqrt (d₃ i)))ᵀ) * U₃ᵀ := by
          simp only [S₃, transpose_mul, Matrix.mul_assoc]
      _ = Q₃ := by rw [hdsq, ← hspec]
  have hS₃_det : IsUnit S₃.det := by
    rw [det_mul, det_diagonal, Fin.prod_univ_two]
    exact ((Matrix.isUnit_iff_isUnit_det U₃).mp Unitary.isUnit_coe).mul
      (isUnit_iff_ne_zero.mpr (mul_ne_zero (Real.sqrt_pos.mpr (hd₃ 0)).ne'
        (Real.sqrt_pos.mpr (hd₃ 1)).ne'))
  let K : Matrix (Fin 2) (Fin 2) ℝ := S₃⁻¹
  have hKS : K * S₃ = 1 := nonsing_inv_mul S₃ hS₃_det
  have hSK : S₃ * K = 1 := mul_nonsing_inv S₃ hS₃_det
  have hK : IsUnit K := (Matrix.isUnit_iff_isUnit_det K).mpr
    (.of_mul_eq_one S₃.det (by rw [← det_mul, hKS, det_one]))
  have hKQ₃ : K * Q₃ * Kᵀ = 1 := by
    rw [← hS₃_sq]
    calc K * (S₃ * S₃ᵀ) * Kᵀ = (K * S₃) * (K * S₃)ᵀ := by simp [transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hKS, transpose_one, mul_one]
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := K * Q₁ * Kᵀ
  have hA₁ : A₁.PosDef := (isUnit_mul_posDef_transpose_iff hK).mpr h₁
  have hA₁_sub : (A₁ - 1).PosDef := by
    have heq : A₁ - 1 = K * (Q₁ - Q₃) * Kᵀ := by rw [mul_sub, sub_mul, hKQ₃]
    exact heq ▸ (isUnit_mul_posDef_transpose_iff hK).mpr h13
  let V : Matrix (Fin 2) (Fin 2) ℝ :=
    (hA₁.isHermitian.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)
  let a := hA₁.isHermitian.eigenvalues
  have ha1 : 1 < a 1 := (sub_one_posDef_iff_one_lt_eigenvalues hA₁ |>.mp hA₁_sub) 1
  have hVVt : V * Vᵀ = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hA₁.isHermitian.eigenvectorUnitary
  have hVtV : Vᵀ * V = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using
      Unitary.star_mul_self_of_mem hA₁.isHermitian.eigenvectorUnitary.2
  let L : Matrix (Fin 2) (Fin 2) ℝ := S₃ * V
  let W : Matrix (Fin 2) (Fin 2) ℝ := Vᵀ * K
  have hL : IsUnit L := ((Matrix.isUnit_iff_isUnit_det S₃).mpr hS₃_det).mul Unitary.isUnit_coe
  have hWL : W * L = 1 := by
    calc Vᵀ * K * (S₃ * V) = Vᵀ * (K * S₃) * V := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hKS, mul_one, hVtV]
  have hLW : L * W = 1 := by
    calc S₃ * V * (Vᵀ * K) = S₃ * (V * Vᵀ) * K := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hVVt, mul_one, hSK]
  have hW : IsUnit W := (Matrix.isUnit_iff_isUnit_det W).mpr
    (.of_mul_eq_one L.det (by rw [← det_mul, hWL, det_one]))
  have hLQ₃ : L * 1 * Lᵀ = Q₃ := by
    calc S₃ * V * 1 * (S₃ * V)ᵀ = S₃ * (V * Vᵀ) * S₃ᵀ := by simp [transpose_mul, Matrix.mul_assoc]
      _ = Q₃ := by rw [hVVt, mul_one, hS₃_sq]
  have hLQ₁ : L * Matrix.diagonal a * Lᵀ = Q₁ := by
    have hA₁_spec : A₁ = V * Matrix.diagonal a * Vᵀ := by
      simpa [V, a, Matrix.star_eq_conjTranspose] using hA₁.isHermitian.spectral_theorem
    calc S₃ * V * Matrix.diagonal a * (S₃ * V)ᵀ
        = S₃ * A₁ * S₃ᵀ := by rw [hA₁_spec]; simp [transpose_mul, Matrix.mul_assoc]
      _ = Q₁ := conj_cancel_of_mul_eq_one hSK Q₁
  let Q : Matrix (Fin 2) (Fin 2) ℝ := L * Matrix.diagonal ![1, a 1] * Lᵀ
  have hQ : Q.PosDef := (isUnit_mul_posDef_transpose_iff hL).mpr
    (posDef_diagonal_iff.mpr fun i ↦ by
      fin_cases i <;> [exact zero_lt_one; exact zero_lt_one.trans ha1])
  have htouch : ∀ {P D : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef), L * D * Lᵀ = P →
      Matrix.diagonal ![1, a 1] ≠ D → (Matrix.diagonal ![1, a 1] - D).det = 0 →
      TouchesEllipse (planarEllipse Q) (planarEllipse P) := by
    intro P D hP hLD hneD hdetD
    refine (touchesEllipse_planarEllipse_iff hQ hP).mpr ⟨fun heq ↦ hneD ?_, ?_⟩
    · have h0 : W * (Q - P) * Wᵀ = 0 := by rw [heq, sub_self, mul_zero, zero_mul]
      have hl : W * (Q - P) * Wᵀ = Matrix.diagonal ![1, a 1] - D := by
        rw [← hLD, ← sub_mul, ← mul_sub, conj_cancel_of_mul_eq_one hWL]
      exact sub_eq_zero.mp (hl.symm.trans h0)
    · have hsub : Q - P = L * (Matrix.diagonal ![1, a 1] - D) * Lᵀ := by
        rw [← hLD, mul_sub, sub_mul]
      rw [hsub, det_mul, det_mul, hdetD, mul_zero, zero_mul]
  have ha0 : 1 < a 0 := (sub_one_posDef_iff_one_lt_eigenvalues hA₁ |>.mp hA₁_sub) 0
  refine ⟨Q, hQ,
    htouch h₁ hLQ₁ (fun h ↦ by have := congrFun (congrFun h 0) 0; simp at this; linarith)
      (by rw [Matrix.det_fin_two]; simp),
    htouch h₃ hLQ₃ (fun h ↦ by have := congrFun (congrFun h 1) 1; simp at this; linarith)
      (by rw [Matrix.det_fin_two]; simp),
    (ncard_inter_planarEllipse_eq_four_iff hQ h₂).mpr ?_⟩
  let B : Matrix (Fin 2) (Fin 2) ℝ := W * Q₂ * Wᵀ
  have hB_symm : B 0 1 = B 1 0 := by
    have hBh : B.IsHermitian := by
      simpa [B, conjTranspose_eq_transpose_of_trivial] using
        isHermitian_mul_mul_conjTranspose W h₂.isHermitian
    simpa using congrFun (congrFun hBh 1) 0
  have hB_sub_one : (B - 1).PosDef := by
    have heq : B - 1 = W * (Q₂ - Q₃) * Wᵀ := by
      rw [mul_sub, sub_mul, ← hLQ₃, conj_cancel_of_mul_eq_one hWL]
    exact heq ▸ (isUnit_mul_posDef_transpose_iff hW).mpr h23
  have hdiag_sub_B : (Matrix.diagonal a - B).PosDef := by
    have heq : Matrix.diagonal a - B = W * (Q₁ - Q₂) * Wᵀ := by
      rw [mul_sub, sub_mul, ← hLQ₁, conj_cancel_of_mul_eq_one hWL]
    exact heq ▸ (isUnit_mul_posDef_transpose_iff hW).mpr h12
  have hd0 : 0 < B 0 0 - 1 := hB_sub_one.diag_pos (i := 0)
  have hd1 : 0 < a 1 - B 1 1 := by
    have h := hdiag_sub_B.diag_pos (i := 1)
    have heq : (Matrix.diagonal a - B) 1 1 = a 1 - B 1 1 := rfl
    linarith
  have hdet_B : (Matrix.diagonal ![1, a 1] - B).det < 0 := by
    have h00 : (Matrix.diagonal ![1, a 1] - B) 0 0 = 1 - B 0 0 := rfl
    have h01 : (Matrix.diagonal ![1, a 1] - B) 0 1 = -B 0 1 := by simp
    have h10 : (Matrix.diagonal ![1, a 1] - B) 1 0 = -B 1 0 := by simp
    have h11 : (Matrix.diagonal ![1, a 1] - B) 1 1 = a 1 - B 1 1 := rfl
    rw [Matrix.det_fin_two, h00, h01, h10, h11, ← hB_symm]
    linarith [mul_neg_of_neg_of_pos (by linarith : 1 - B 0 0 < 0) hd1, mul_self_nonneg (B 0 1)]
  have hQ_sub : Q - Q₂ = L * (Matrix.diagonal ![1, a 1] - B) * Lᵀ := by
    rw [← conj_cancel_of_mul_eq_one hLW Q₂, mul_sub, sub_mul]
  have hLdet_ne : L.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det L).mp hL)
  rw [hQ_sub, det_mul, det_mul, det_transpose]
  have hdet2 : L.det * (Matrix.diagonal ![1, a 1] - B).det * L.det =
      L.det ^ 2 * (Matrix.diagonal ![1, a 1] - B).det := by ring
  rw [hdet2]; exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hLdet_ne) hdet_B

private lemma nested_of_disjoint_and_touching_ordered {P₁ P₂ P₃ P' : Matrix (Fin 2) (Fin 2) ℝ}
    (h₁ : P₁.PosDef) (h₂ : P₂.PosDef) (h₃ : P₃.PosDef) (h' : P'.PosDef) (h13 : (P₁ - P₃).PosDef)
    (hd12 : planarEllipse P₁ ∩ planarEllipse P₂ = ∅)
    (hd23 : planarEllipse P₂ ∩ planarEllipse P₃ = ∅)
    (ht1 : TouchesEllipse (planarEllipse P') (planarEllipse P₁))
    (ht3 : TouchesEllipse (planarEllipse P') (planarEllipse P₃))
    (hc2 : (planarEllipse P' ∩ planarEllipse P₂).ncard = 4) :
    (P₁ - P₂).PosDef ∧ (P₂ - P₃).PosDef := by
  have not_empty : ∀ {A B : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef) (hB : B.PosDef),
      (A - B).PosDef → planarEllipse A ∩ planarEllipse B = ∅ := fun hA hB hAB ↦
    (planarEllipse_inter_eq_empty_iff_subset_int hA hB).mpr
      (Or.inl ((planarEllipse_subset_planarEllipseInt_iff hA hB.isHermitian).mpr hAB))
  obtain ⟨_, hdet1⟩ := (touchesEllipse_planarEllipse_iff h' h₁).mp ht1
  obtain ⟨_, hdet3⟩ := (touchesEllipse_planarEllipse_iff h' h₃).mp ht3
  have hpsd1 : (P₁ - P').PosSemidef := by
    rcases subset_union_planarEllipseInt_of_det_eq_zero h' h₁ hdet1 with hsub | hsub
    · have hpsd := (planarEllipse_subset_union_planarEllipseInt_iff h' h₁.isHermitian).mp hsub
      have hc := ht3.2.2; rw [not_empty h' h₃ (by simpa using h13.posSemidef_add hpsd),
        Set.encard_empty] at hc; exact absurd hc (by decide)
    · exact (planarEllipse_subset_union_planarEllipseInt_iff h₁ h'.isHermitian).mp hsub
  have hpsd3 : (P' - P₃).PosSemidef := by
    rcases subset_union_planarEllipseInt_of_det_eq_zero h' h₃ hdet3 with hsub | hsub
    · exact (planarEllipse_subset_union_planarEllipseInt_iff h' h₃.isHermitian).mp hsub
    · have hpsd := (planarEllipse_subset_union_planarEllipseInt_iff h₃ h'.isHermitian).mp hsub
      have hc := ht1.symm.2.2; rw [not_empty h₁ h' (by simpa using h13.add_posSemidef hpsd),
        Set.encard_empty] at hc; exact absurd hc (by decide)
  refine ⟨?_, ?_⟩
  · rcases (planarEllipse_inter_eq_empty_iff_subset_int h₁ h₂).mp hd12 with hsub | hsub
    · exact (planarEllipse_subset_planarEllipseInt_iff h₁ h₂.isHermitian).mp hsub
    · have h21 := (planarEllipse_subset_planarEllipseInt_iff h₂ h₁.isHermitian).mp hsub
      rw [Set.inter_comm, not_empty h₂ h' (by simpa using h21.add_posSemidef hpsd1),
        Set.ncard_empty] at hc2; omega
  · rcases (planarEllipse_inter_eq_empty_iff_subset_int h₂ h₃).mp hd23 with hsub | hsub
    · exact (planarEllipse_subset_planarEllipseInt_iff h₂ h₃.isHermitian).mp hsub
    · have h32 := (planarEllipse_subset_planarEllipseInt_iff h₃ h₂.isHermitian).mp hsub
      rw [not_empty h' h₂ (by simpa using h32.posSemidef_add hpsd3), Set.ncard_empty] at hc2; omega

private lemma posDef_scalar_sub_and_sub_scalar {Q₁ Q₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (h₁ : Q₁.PosDef) (h₂ : Q₂.PosDef) :
    (∃ C : ℝ, 0 < C ∧ (C • 1 - Q₁).PosDef ∧ (C • 1 - Q₂).PosDef) ∧
      (∃ c : ℝ, 0 < c ∧ (Q₁ - c • 1).PosDef ∧ (Q₂ - c • 1).PosDef) := by
  have hspec_shift : ∀ {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.PosDef) (a b : ℝ),
      (∀ i, 0 < a * hQ.isHermitian.eigenvalues i + b) → (a • Q + b • 1).PosDef := by
    intro Q hQ a b hab
    let U : Matrix (Fin 2) (Fin 2) ℝ :=
      (hQ.isHermitian.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)
    have hU : U * Uᵀ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using
        Unitary.coe_mul_star_self hQ.isHermitian.eigenvectorUnitary
    have hspec : Q = U * Matrix.diagonal hQ.isHermitian.eigenvalues * Uᵀ := by
      simpa [U, Matrix.star_eq_conjTranspose] using hQ.isHermitian.spectral_theorem
    have heq : a • Q + b • 1 =
        U * Matrix.diagonal (fun i ↦ a * hQ.isHermitian.eigenvalues i + b) * Uᵀ := by
      have hd : Matrix.diagonal (fun i ↦ a * hQ.isHermitian.eigenvalues i + b) =
          a • Matrix.diagonal hQ.isHermitian.eigenvalues + b • 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hd, mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc, hU, ← hspec]
    rw [heq, isUnit_mul_posDef_transpose_iff Unitary.isUnit_coe, posDef_diagonal_iff]
    exact hab
  let e10 := h₁.isHermitian.eigenvalues 0; let e11 := h₁.isHermitian.eigenvalues 1
  let e20 := h₂.isHermitian.eigenvalues 0; let e21 := h₂.isHermitian.eigenvalues 1
  let M : ℝ := max (max e10 e11) (max e20 e21)
  let m : ℝ := min (min e10 e11) (min e20 e21)
  have hm : 0 < m := lt_min (lt_min (h₁.eigenvalues_pos 0) (h₁.eigenvalues_pos 1))
    (lt_min (h₂.eigenvalues_pos 0) (h₂.eigenvalues_pos 1))
  have hM : 0 < M + 1 := by
    have : m ≤ M := (min_le_left _ _).trans ((min_le_left _ _).trans
      ((le_max_left _ _).trans (le_max_left _ _)))
    linarith
  refine ⟨⟨M + 1, hM, ?_, ?_⟩, ⟨2⁻¹ * m, mul_pos (by norm_num) hm, ?_, ?_⟩⟩
  · simpa [sub_eq_neg_add] using hspec_shift h₁ (-1) (M + 1) fun i ↦ by
      fin_cases i
      · have : e10 ≤ M := (le_max_left e10 e11).trans (le_max_left _ _)
        change 0 < -1 * e10 + _; linarith
      · have : e11 ≤ M := (le_max_right e10 e11).trans (le_max_left _ _)
        change 0 < -1 * e11 + _; linarith
  · simpa [sub_eq_neg_add] using hspec_shift h₂ (-1) (M + 1) fun i ↦ by
      fin_cases i
      · have : e20 ≤ M := (le_max_left e20 e21).trans (le_max_right _ _)
        change 0 < -1 * e20 + _; linarith
      · have : e21 ≤ M := (le_max_right e20 e21).trans (le_max_right _ _)
        change 0 < -1 * e21 + _; linarith
  · simpa [sub_eq_add_neg] using hspec_shift h₁ 1 (-(2⁻¹ * m)) fun i ↦ by
      fin_cases i
      · have : m ≤ e10 := (min_le_left _ _).trans (min_le_left e10 e11)
        change 0 < 1 * e10 + _; linarith
      · have : m ≤ e11 := (min_le_left _ _).trans (min_le_right e10 e11)
        change 0 < 1 * e11 + _; linarith
  · simpa [sub_eq_add_neg] using hspec_shift h₂ 1 (-(2⁻¹ * m)) fun i ↦ by
      fin_cases i
      · have : m ≤ e20 := (min_le_right _ _).trans (min_le_left e20 e21)
        change 0 < 1 * e20 + _; linarith
      · have : m ≤ e21 := (min_le_right _ _).trans (min_le_right e20 e21)
        change 0 < 1 * e21 + _; linarith

/-- Any bijection `Φ : ℝ² → ℝ²` mapping concentric ellipses into concentric ellipses either
uniformly preserves or uniformly reverses strict containment of concentric ellipses. -/
theorem MapsConcentricEllipsesInto.preserves_or_reverses_containment
    {Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hbij : Function.Bijective Φ)
    (hΦ : MapsConcentricEllipsesInto Φ) :
    (∀ E₁ E₂ : Set (Fin 2 → ℝ), IsConcentricEllipse E₁ → IsConcentricEllipse E₂ →
        (E₁ ⊆ ellipseInt E₂ ↔ Φ '' E₁ ⊆ ellipseInt (Φ '' E₂))) ∨
      (∀ E₁ E₂ : Set (Fin 2 → ℝ), IsConcentricEllipse E₁ → IsConcentricEllipse E₂ →
        (E₁ ⊆ ellipseInt E₂ ↔ Φ '' E₂ ⊆ ellipseInt (Φ '' E₁))) := by
  let imgMat {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.PosDef) : Matrix (Fin 2) (Fin 2) ℝ :=
    (hΦ.isConcentricEllipse_image hbij (isConcentricEllipse_planarEllipse hQ)).matrix
  have himg_pos {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.PosDef) : (imgMat hQ).PosDef :=
    (hΦ.isConcentricEllipse_image hbij (isConcentricEllipse_planarEllipse hQ)).posDef_matrix
  have himg_eq {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.PosDef) :
      planarEllipse (imgMat hQ) = Φ '' planarEllipse Q :=
    (hΦ.isConcentricEllipse_image hbij (isConcentricEllipse_planarEllipse hQ)).planarEllipse_matrix
  have hdisj_img : ∀ {A B : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef) (hB : B.PosDef),
      (A - B).PosDef → planarEllipse (imgMat hA) ∩ planarEllipse (imgMat hB) = ∅ := by
    intro A B hA hB hAB
    rw [himg_eq hA, himg_eq hB, ← inter_eq_empty_iff_image hbij]
    exact (planarEllipse_inter_eq_empty_iff_subset_int hA hB).mpr
      (Or.inl ((planarEllipse_subset_planarEllipseInt_iff hA hB.isHermitian).mpr hAB))
  have hchain : ∀ {A B C : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef) (hB : B.PosDef)
      (hC : C.PosDef), (A - B).PosDef → (B - C).PosDef →
      (((imgMat hA - imgMat hB).PosDef ↔ (imgMat hB - imgMat hC).PosDef) ∧
        ((imgMat hA - imgMat hB).PosDef ↔ (imgMat hA - imgMat hC).PosDef)) := by
    intro A B C hA hB hC hAB hBC
    have hAC : (A - C).PosDef := by simpa only [sub_add_sub_cancel] using hAB.add hBC
    rcases exists_touching_and_four_inter_of_nested hA hB hC hAB hBC with
      ⟨Q, hQ, htA, htC, hcB⟩
    have htA' : TouchesEllipse (planarEllipse (imgMat hQ)) (planarEllipse (imgMat hA)) := by
      rw [himg_eq hQ, himg_eq hA]; exact (hΦ.touchesEllipse_iff hbij
        (isConcentricEllipse_planarEllipse hQ) (isConcentricEllipse_planarEllipse hA)).mp htA
    have htC' : TouchesEllipse (planarEllipse (imgMat hQ)) (planarEllipse (imgMat hC)) := by
      rw [himg_eq hQ, himg_eq hC]; exact (hΦ.touchesEllipse_iff hbij
        (isConcentricEllipse_planarEllipse hQ) (isConcentricEllipse_planarEllipse hC)).mp htC
    have hcB' : (planarEllipse (imgMat hQ) ∩ planarEllipse (imgMat hB)).ncard = 4 := by
      rw [himg_eq hQ, himg_eq hB, ← Set.image_inter hbij.injective,
        Set.ncard_image_of_injective _ hbij.injective]
      exact hcB
    rcases (planarEllipse_inter_eq_empty_iff_subset_int (himg_pos hA) (himg_pos hC)).mp
      (hdisj_img hA hC hAC) with hsub | hsub
    · obtain ⟨h1, h2⟩ := nested_of_disjoint_and_touching_ordered (himg_pos hA) (himg_pos hB)
        (himg_pos hC) (himg_pos hQ) ((planarEllipse_subset_planarEllipseInt_iff (himg_pos hA)
          (himg_pos hC).isHermitian).mp hsub)
        (hdisj_img hA hB hAB) (hdisj_img hB hC hBC) htA' htC' hcB'
      exact ⟨iff_of_true h1 h2, iff_of_true h1 (by simpa using h1.add h2)⟩
    · obtain ⟨h1, h2⟩ := nested_of_disjoint_and_touching_ordered (himg_pos hC) (himg_pos hB)
        (himg_pos hA) (himg_pos hQ) ((planarEllipse_subset_planarEllipseInt_iff (himg_pos hC)
          (himg_pos hA).isHermitian).mp hsub)
        (Set.inter_comm _ _ ▸ hdisj_img hB hC hBC) (Set.inter_comm _ _ ▸ hdisj_img hA hB hAB)
        htC' htA' hcB'
      have h3 : (imgMat hC - imgMat hA).PosDef := by simpa using h1.add h2
      exact ⟨iff_of_false (fun h ↦ not_both_sub_posDef h h2) (fun h ↦ not_both_sub_posDef h h1),
        iff_of_false (fun h ↦ not_both_sub_posDef h h2) (fun h ↦ not_both_sub_posDef h h3)⟩
  let Q_r1 : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
  have hr1 : Q_r1.PosDef := PosDef.one.smul zero_lt_two
  have hr2 : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := PosDef.one
  have hr12 : (Q_r1 - 1).PosDef := by
    have : Q_r1 - 1 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Q_r1] <;> norm_num
    rw [this]; exact PosDef.one
  have hunif : ∀ {Q₁ Q₂ : Matrix (Fin 2) (Fin 2) ℝ} (h₁ : Q₁.PosDef) (h₂ : Q₂.PosDef),
      (Q₁ - Q₂).PosDef → ((imgMat h₁ - imgMat h₂).PosDef ↔ (imgMat hr1 - imgMat hr2).PosDef) := by
    intro Q₁ Q₂ h₁ h₂ h12
    rcases posDef_scalar_sub_and_sub_scalar h₁ hr1 with ⟨⟨C, hC_pos, hCQ₁, hCr⟩, _⟩
    rcases posDef_scalar_sub_and_sub_scalar h₂ hr2 with ⟨_, ⟨c, hc_pos, hQ₂c, hrc⟩⟩
    have hC : (C • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := PosDef.one.smul hC_pos
    have hc : (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := PosDef.one.smul hc_pos
    have h1 := hchain hC h₁ h₂ hCQ₁ h12
    have h2 := (hchain hC h₂ hc (by simpa using hCQ₁.add h12) hQ₂c).2
    have h3 := hchain hC hr1 hr2 hCr hr12
    have h4 := (hchain hC hr2 hc (by simpa using hCr.add hr12) hrc).2
    exact h1.1.symm.trans (h1.2.trans (h2.trans (h4.symm.trans (h3.2.symm.trans h3.1))))
  rcases (planarEllipse_inter_eq_empty_iff_subset_int (himg_pos hr1) (himg_pos hr2)).mp
    (hdisj_img hr1 hr2 hr12) with hpres_r | hrev_r
  · left; rintro E₁ E₂ ⟨Q₁, h₁, rfl⟩ ⟨Q₂, h₂, rfl⟩
    have hpr := (planarEllipse_subset_planarEllipseInt_iff (himg_pos hr1)
      (himg_pos hr2).isHermitian).mp hpres_r
    rw [ellipseInt_planarEllipse h₂, ← himg_eq h₁, ← himg_eq h₂,
      ellipseInt_planarEllipse (himg_pos h₂),
      planarEllipse_subset_planarEllipseInt_iff h₁ h₂.isHermitian,
      planarEllipse_subset_planarEllipseInt_iff (himg_pos h₁) (himg_pos h₂).isHermitian]
    refine ⟨fun h12 ↦ (hunif h₁ h₂ h12).mpr hpr, fun himg12 ↦ ?_⟩
    have hemp : planarEllipse Q₁ ∩ planarEllipse Q₂ = ∅ := by
      rw [inter_eq_empty_iff_image hbij, ← himg_eq h₁, ← himg_eq h₂]
      exact (planarEllipse_inter_eq_empty_iff_subset_int (himg_pos h₁) (himg_pos h₂)).mpr
        (Or.inl ((planarEllipse_subset_planarEllipseInt_iff (himg_pos h₁)
          (himg_pos h₂).isHermitian).mpr himg12))
    rcases (planarEllipse_inter_eq_empty_iff_subset_int h₁ h₂).mp hemp with hs | hs
    · exact (planarEllipse_subset_planarEllipseInt_iff h₁ h₂.isHermitian).mp hs
    · exact absurd ((hunif h₂ h₁
        ((planarEllipse_subset_planarEllipseInt_iff h₂ h₁.isHermitian).mp hs)).mpr hpr)
        (not_both_sub_posDef himg12)
  · right; rintro E₁ E₂ ⟨Q₁, h₁, rfl⟩ ⟨Q₂, h₂, rfl⟩
    have hrr := (planarEllipse_subset_planarEllipseInt_iff (himg_pos hr2)
      (himg_pos hr1).isHermitian).mp hrev_r
    have hrev_of : ∀ {A B : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef) (hB : B.PosDef),
        (A - B).PosDef → (imgMat hB - imgMat hA).PosDef := fun hA hB hAB ↦ by
      rcases (planarEllipse_inter_eq_empty_iff_subset_int (himg_pos hA) (himg_pos hB)).mp
        (hdisj_img hA hB hAB) with hs | hs
      · exact absurd ((hunif hA hB hAB).mp
          ((planarEllipse_subset_planarEllipseInt_iff (himg_pos hA)
            (himg_pos hB).isHermitian).mp hs)) (fun hp ↦ not_both_sub_posDef hp hrr)
      · exact (planarEllipse_subset_planarEllipseInt_iff (himg_pos hB)
          (himg_pos hA).isHermitian).mp hs
    rw [ellipseInt_planarEllipse h₂, ← himg_eq h₁, ← himg_eq h₂,
      ellipseInt_planarEllipse (himg_pos h₁),
      planarEllipse_subset_planarEllipseInt_iff h₁ h₂.isHermitian,
      planarEllipse_subset_planarEllipseInt_iff (himg_pos h₂) (himg_pos h₁).isHermitian]
    refine ⟨hrev_of h₁ h₂, fun himg21 ↦ ?_⟩
    have hemp : planarEllipse Q₁ ∩ planarEllipse Q₂ = ∅ := by
      rw [inter_eq_empty_iff_image hbij, ← himg_eq h₁, ← himg_eq h₂]
      exact (planarEllipse_inter_eq_empty_iff_subset_int (himg_pos h₁) (himg_pos h₂)).mpr
        (Or.inr ((planarEllipse_subset_planarEllipseInt_iff (himg_pos h₂)
          (himg_pos h₁).isHermitian).mpr himg21))
    rcases (planarEllipse_inter_eq_empty_iff_subset_int h₁ h₂).mp hemp with hs | hs
    · exact (planarEllipse_subset_planarEllipseInt_iff h₁ h₂.isHermitian).mp hs
    · exact absurd (hrev_of h₂ h₁
        ((planarEllipse_subset_planarEllipseInt_iff h₂ h₁.isHermitian).mp hs))
        (not_both_sub_posDef himg21)

private lemma point_image_ext_of_image_subset_int {Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hbij : Function.Bijective Φ) (hΦ : MapsConcentricEllipsesInto Φ)
    {Q Q_x Q' : Matrix (Fin 2) (Fin 2) ℝ} (hQx : Q_x.PosDef) (hQ' : Q'.PosDef)
    {x : Fin 2 → ℝ} (hx_mem : x ∈ planarEllipse Q_x)
    (hEq' : Φ '' planarEllipse Q = planarEllipse Q')
    (himg_sub : Φ '' planarEllipse Q ⊆ ellipseInt (Φ '' planarEllipse Q_x)) :
    Φ x ∈ planarEllipseExt Q' := by
  let hImg_c := hΦ.isConcentricEllipse_image hbij (isConcentricEllipse_planarEllipse hQx)
  rw [hEq', ← hImg_c.planarEllipse_matrix,
    ellipseInt_planarEllipse hImg_c.posDef_matrix] at himg_sub
  have hpos := (planarEllipse_subset_planarEllipseInt_iff hQ'
    hImg_c.posDef_matrix.isHermitian).mp himg_sub
  have hΦx_mem : Φ x ∈ planarEllipse hImg_c.matrix :=
    hImg_c.planarEllipse_matrix.symm ▸ ⟨x, hx_mem, rfl⟩
  have hp := hpos.dotProduct_mulVec_pos (x := Φ x)
    (fun h ↦ zero_notMem_planarEllipse _ (h ▸ hΦx_mem))
  rw [mem_planarEllipse_iff] at hΦx_mem
  simp only [star_trivial, sub_mulVec, dotProduct_sub, hΦx_mem, sub_pos] at hp
  exact hp

private lemma ray_scale_planarEllipse {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.PosDef)
    {x : Fin 2 → ℝ} (hx0 : x ≠ 0) :
    let c := x ⬝ᵥ (Q *ᵥ x)
    0 < c ∧ (c⁻¹ • Q).PosDef ∧ x ∈ planarEllipse (c⁻¹ • Q) ∧
      (c < 1 → planarEllipse (c⁻¹ • Q) ⊆ ellipseInt (planarEllipse Q)) ∧
      (1 < c → planarEllipse Q ⊆ ellipseInt (planarEllipse (c⁻¹ • Q))) := by
  intro c; have hc : 0 < c := hQ.dotProduct_mulVec_pos hx0
  have hQc : (c⁻¹ • Q).PosDef := hQ.smul (inv_pos.mpr hc)
  have hx_mem : x ∈ planarEllipse (c⁻¹ • Q) := by
    rw [mem_planarEllipse_iff, smul_mulVec, dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hc.ne']
  refine ⟨hc, hQc, hx_mem, fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · rw [ellipseInt_planarEllipse hQ,
      planarEllipse_subset_planarEllipseInt_iff hQc hQ.isHermitian]
    have heq : c⁻¹ • Q - Q = (c⁻¹ - 1) • Q := by rw [sub_smul, one_smul]
    exact heq ▸ hQ.smul (sub_pos.mpr (one_lt_inv_iff₀.mpr ⟨hc, hlt⟩))
  · rw [ellipseInt_planarEllipse hQc,
      planarEllipse_subset_planarEllipseInt_iff hQ hQc.isHermitian]
    have heq : Q - c⁻¹ • Q = (1 - c⁻¹) • Q := by rw [sub_smul, one_smul]
    exact heq ▸ hQ.smul (sub_pos.mpr (inv_lt_one_of_one_lt₀ hgt))

/-- When a bijection `Φ : ℝ² → ℝ²` mapping concentric ellipses into concentric ellipses uniformly
preserves strict containment, `Φ` maps `ellipseInt E` onto `ellipseInt (Φ '' E)`. -/
theorem MapsConcentricEllipsesInto.image_ellipseInt_eq_of_preserves
    {Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hbij : Function.Bijective Φ)
    (hΦ : MapsConcentricEllipsesInto Φ)
    (hpres : ∀ E₁ E₂ : Set (Fin 2 → ℝ), IsConcentricEllipse E₁ → IsConcentricEllipse E₂ →
      (E₁ ⊆ ellipseInt E₂ ↔ Φ '' E₁ ⊆ ellipseInt (Φ '' E₂)))
    {E : Set (Fin 2 → ℝ)} (hE : IsConcentricEllipse E) :
    Φ '' ellipseInt E = ellipseInt (Φ '' E) := by
  rcases hE with ⟨Q, hQ, rfl⟩
  let hImg := hΦ.isConcentricEllipse_image hbij (isConcentricEllipse_planarEllipse hQ)
  let Q' := hImg.matrix; have hQ' : Q'.PosDef := hImg.posDef_matrix
  have hEq' : Φ '' planarEllipse Q = planarEllipse Q' := hImg.planarEllipse_matrix.symm
  rw [ellipseInt_planarEllipse hQ, hEq', ellipseInt_planarEllipse hQ']
  have hfwd : ∀ x ∈ planarEllipseInt Q, Φ x ∈ planarEllipseInt Q' := fun x hx ↦ by
    by_cases hx0 : x = 0
    · rw [hx0, hΦ.map_zero hbij]; exact zero_mem_planarEllipseInt Q'
    · obtain ⟨_, hQc, hx_mem, hsub1, _⟩ := ray_scale_planarEllipse hQ hx0
      have himg := (hpres _ _ (isConcentricEllipse_planarEllipse hQc)
        (isConcentricEllipse_planarEllipse hQ)).mp (hsub1 hx)
      rw [hEq', ellipseInt_planarEllipse hQ'] at himg; exact himg ⟨x, hx_mem, rfl⟩
  have hext : ∀ x ∈ planarEllipseExt Q, Φ x ∈ planarEllipseExt Q' := fun x hx ↦ by
    have hx0 : x ≠ 0 := fun h ↦ by rw [mem_planarEllipseExt_iff, h] at hx; norm_num at hx
    obtain ⟨_, hQc, hx_mem, _, hsub2⟩ := ray_scale_planarEllipse hQ hx0
    exact point_image_ext_of_image_subset_int hbij hΦ hQc hQ' hx_mem hEq'
      ((hpres _ _ (isConcentricEllipse_planarEllipse hQ)
        (isConcentricEllipse_planarEllipse hQc)).mp (hsub2 hx))
  ext y; refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hfwd x hx, fun hy ↦ ?_⟩
  rcases hbij.surjective y with ⟨x, rfl⟩
  rcases lt_trichotomy (x ⬝ᵥ (Q *ᵥ x)) 1 with hlt | heq | hgt
  · exact ⟨x, hlt, rfl⟩
  · have hm : Φ x ∈ planarEllipse Q' := hEq' ▸ ⟨x, heq, rfl⟩
    exact absurd (mem_planarEllipse_iff.mp hm) hy.ne
  · exact absurd (mem_planarEllipseExt_iff.mp (hext x hgt)) (not_lt_of_gt hy)

/-- When a bijection `Φ : ℝ² → ℝ²` mapping concentric ellipses into concentric ellipses uniformly
reverses strict containment, `Φ` maps `ellipseInt E \ {0}` onto `planarEllipseExt` of the matrix
of `Φ '' E`. -/
theorem MapsConcentricEllipsesInto.image_ellipseInt_diff_zero_eq_of_reverses
    {Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hbij : Function.Bijective Φ)
    (hΦ : MapsConcentricEllipsesInto Φ)
    (hrev : ∀ E₁ E₂ : Set (Fin 2 → ℝ), IsConcentricEllipse E₁ → IsConcentricEllipse E₂ →
      (E₁ ⊆ ellipseInt E₂ ↔ Φ '' E₂ ⊆ ellipseInt (Φ '' E₁)))
    {E : Set (Fin 2 → ℝ)} (hE : IsConcentricEllipse E) :
    Φ '' (ellipseInt E \ {0}) =
      planarEllipseExt (hΦ.isConcentricEllipse_image hbij hE).matrix := by
  let Q := hE.matrix; have hQ : Q.PosDef := hE.posDef_matrix
  have hEQ : planarEllipse Q = E := hE.planarEllipse_matrix
  let hImg := hΦ.isConcentricEllipse_image hbij hE
  let Q' := hImg.matrix; have hQ' : Q'.PosDef := hImg.posDef_matrix
  have hEq' : Φ '' E = planarEllipse Q' := hImg.planarEllipse_matrix.symm
  rw [hE.ellipseInt_eq]
  have hfwd : ∀ x ∈ planarEllipseInt Q \ {0}, Φ x ∈ planarEllipseExt Q' := by
    rintro x ⟨hx, hx0⟩; simp only [Set.mem_singleton_iff] at hx0
    obtain ⟨_, hQc, hx_mem, hsub1, _⟩ := ray_scale_planarEllipse hQ hx0
    exact point_image_ext_of_image_subset_int hbij hΦ hQc hQ' hx_mem (hEQ ▸ hEq')
      (hEQ ▸ (hrev _ _ (isConcentricEllipse_planarEllipse hQc) hE).mp (hEQ ▸ hsub1 hx))
  have hext : ∀ x ∈ planarEllipseExt Q, Φ x ∈ planarEllipseInt Q' := fun x hx ↦ by
    have hx0 : x ≠ 0 := fun h ↦ by rw [mem_planarEllipseExt_iff, h] at hx; norm_num at hx
    obtain ⟨_, hQc, hx_mem, _, hsub2⟩ := ray_scale_planarEllipse hQ hx0
    have himg := (hrev _ _ hE (isConcentricEllipse_planarEllipse hQc)).mp (hEQ ▸ hsub2 hx)
    rw [hEq', ellipseInt_planarEllipse hQ'] at himg; exact himg ⟨x, hx_mem, rfl⟩
  ext y; refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hfwd x hx, fun hy ↦ ?_⟩
  rcases hbij.surjective y with ⟨x, rfl⟩
  have hx0 : x ≠ 0 := fun h ↦ by
    rw [mem_planarEllipseExt_iff, h, hΦ.map_zero hbij] at hy; norm_num at hy
  rcases lt_trichotomy (x ⬝ᵥ (Q *ᵥ x)) 1 with hlt | heq | hgt
  · exact ⟨x, ⟨hlt, hx0⟩, rfl⟩
  · have hm : Φ x ∈ planarEllipse Q' := hEq' ▸ hEQ ▸ ⟨x, heq, rfl⟩
    exact absurd (mem_planarEllipse_iff.mp hm) hy.ne'
  · exact absurd (mem_planarEllipseExt_iff.mp hy) (not_lt_of_gt (hext x hgt))

/-! ### 6. Unit-circle diagonal restriction and interior invariance -/

/-- The antipodal map `Φ x = -x` with `μ = λ = -1` (`T = diag(-1, -1)`) is a bijection mapping
concentric ellipses into concentric ellipses and acting as `x ↦ T x / ‖T x‖` on `unitCircle2D`,
yet fixes neither `(1, 0)` nor `(0, 1)` pointwise. -/
theorem exists_bijective_mapsConcentricEllipses_not_fix_unitVec :
    ∃ (Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (μ lam : ℝ),
      let T := Matrix.diagonal ![μ, lam]
      IsUnit T ∧ Function.Bijective Φ ∧ MapsConcentricEllipsesInto Φ ∧
        (∀ x ∈ unitCircle2D, Φ x = (‖WithLp.toLp 2 (T *ᵥ x)‖)⁻¹ • (T *ᵥ x)) ∧
        Φ ![1, 0] ≠ ![1, 0] ∧ Φ ![0, 1] ≠ ![0, 1] := by
  refine ⟨fun x ↦ -x, -1, -1, ?_, Function.Involutive.bijective neg_involutive, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]; simp
  · rintro E ⟨Q, hQ, rfl⟩
    refine ⟨planarEllipse Q, isConcentricEllipse_planarEllipse hQ, ?_⟩
    rintro _ ⟨x, hx, rfl⟩; exact neg_mem_planarEllipse_iff.mpr hx
  · intro x hx
    have hTx : Matrix.diagonal ![-1, -1] *ᵥ x = -x := by
      ext i; fin_cases i <;> simp [mulVec_diagonal]
    have hnorm : ‖WithLp.toLp 2 x‖ = 1 :=
      mem_planarCircle_iff.mp (unitCircle2D_eq_planarCircle_one ▸ hx)
    rw [hTx]
    have hneg_norm : ‖WithLp.toLp 2 (-x)‖ = 1 := by
      have : WithLp.toLp 2 (-x) = -WithLp.toLp 2 x := rfl
      rw [this, norm_neg, hnorm]
    rw [hneg_norm, inv_one, one_smul]
  · intro h; have h0 := congrFun h 0; norm_num at h0
  · intro h; have h1 := congrFun h 1; norm_num at h1

private lemma norm_toLp_two_sq (x : Fin 2 → ℝ) : ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
  rw [PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_two, dotProduct, sq]

private lemma std_outer_of_touches_e0 {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef)
    (he0 : ![1, 0] ∈ planarEllipse P) (hne : P ≠ 1) (hpsd : (1 - P).PosSemidef) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧ P = Matrix.diagonal ![1, β] := by
  have hP00 : P 0 0 = 1 := by
    simpa [mem_planarEllipse_iff, mulVec, dotProduct, Fin.sum_univ_two] using he0
  have hsymm : P 1 0 = P 0 1 := by simpa using congrFun (congrFun hP.isHermitian 0) 1
  have hP01 : P 0 1 = 0 := by
    by_contra h01
    let t : ℝ := (2 - P 1 1) / (2 * P 0 1)
    have hnn := hpsd.dotProduct_mulVec_nonneg ![t, 1]
    have h00 : (1 - P) 0 0 = 0 := by change 1 - P 0 0 = 0; linarith
    have h01' : (1 - P) 0 1 = -P 0 1 := by simp
    have h10' : (1 - P) 1 0 = -P 0 1 := by rw [← hsymm]; simp
    have h11' : (1 - P) 1 1 = 1 - P 1 1 := rfl
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, mulVec, cons_val_zero, cons_val_one,
      h00, h01', h10', h11'] at hnn
    have hcalc : t * (0 * t + -P 0 1 * 1) + 1 * (-P 0 1 * t + (1 - P 1 1) * 1) = -1 := by
      dsimp [t]; field_simp [h01]; ring
    linarith
  have hP11_le : P 1 1 ≤ 1 := by
    have := hpsd.diag_nonneg (i := 1); change 0 ≤ 1 - P 1 1 at this; linarith
  have hdiag : P = Matrix.diagonal ![1, P 1 1] := by
    ext i j; fin_cases i <;> fin_cases j
    · exact hP00
    · exact hP01
    · exact hsymm.trans hP01
    · rfl
  have hP11_ne : P 1 1 ≠ 1 := fun h1 ↦ hne <| hdiag.trans <| by
    ext i j; fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · rfl
    · exact h1
  exact ⟨P 1 1, hP.diag_pos, lt_of_le_of_ne hP11_le hP11_ne, hdiag⟩

private lemma std_outer_of_touches_e1 {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef)
    (he1 : ![0, 1] ∈ planarEllipse P) (hne : P ≠ 1) (hpsd : (1 - P).PosSemidef) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ P = Matrix.diagonal ![α, 1] := by
  have hP11 : P 1 1 = 1 := by
    simpa [mem_planarEllipse_iff, mulVec, dotProduct, Fin.sum_univ_two] using he1
  have hsymm : P 1 0 = P 0 1 := by simpa using congrFun (congrFun hP.isHermitian 0) 1
  have hP01 : P 0 1 = 0 := by
    by_contra h01
    let t : ℝ := (2 - P 0 0) / (2 * P 0 1)
    have hnn := hpsd.dotProduct_mulVec_nonneg ![1, t]
    have h00' : (1 - P) 0 0 = 1 - P 0 0 := rfl
    have h01' : (1 - P) 0 1 = -P 0 1 := by simp
    have h10' : (1 - P) 1 0 = -P 0 1 := by rw [← hsymm]; simp
    have h11 : (1 - P) 1 1 = 0 := by change 1 - P 1 1 = 0; linarith
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, mulVec, cons_val_zero, cons_val_one,
      h00', h01', h10', h11] at hnn
    have hcalc : 1 * ((1 - P 0 0) * 1 + -P 0 1 * t) + t * (-P 0 1 * 1 + 0 * t) = -1 := by
      dsimp [t]; field_simp [h01]; ring
    linarith
  have hP00_le : P 0 0 ≤ 1 := by
    have := hpsd.diag_nonneg (i := 0); change 0 ≤ 1 - P 0 0 at this; linarith
  have hdiag : P = Matrix.diagonal ![P 0 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j
    · rfl
    · exact hP01
    · exact hsymm.trans hP01
    · exact hP11
  have hP00_ne : P 0 0 ≠ 1 := fun h1 ↦ hne <| hdiag.trans <| by
    ext i j; fin_cases i <;> fin_cases j
    · exact h1
    · rfl
    · rfl
    · rfl
  exact ⟨P 0 0, hP.diag_pos, lt_of_le_of_ne hP00_le hP00_ne, hdiag⟩

private lemma unitCircle_diag_action {Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {μ lam : ℝ}
    (hμ : μ ≠ 0) (hlam : lam ≠ 0) (hbij : Function.Bijective Φ)
    (hΦ : MapsConcentricEllipsesInto Φ)
    (hunit : ∀ x ∈ unitCircle2D, Φ x =
      (‖WithLp.toLp 2 (Matrix.diagonal ![μ, lam] *ᵥ x)‖)⁻¹ • (Matrix.diagonal ![μ, lam] *ᵥ x)) :
    Φ '' unitCircle2D = unitCircle2D ∧
      Φ '' {![1, 0], ![-1, 0]} = {![1, 0], ![-1, 0]} ∧
      Φ '' {![0, 1], ![0, -1]} = {![0, 1], ![0, -1]} := by
  have hsub : Φ '' unitCircle2D ⊆ unitCircle2D := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hunit x hx, unitCircle2D_eq_planarCircle_one, mem_planarCircle_iff]
    have hx0 : x ≠ 0 := fun h ↦ zero_notMem_planarEllipse 1 (h ▸ hx)
    have hTx0 : Matrix.diagonal ![μ, lam] *ᵥ x ≠ 0 := fun h ↦ hx0 <| by
      ext i; fin_cases i
      · exact (mul_eq_zero.mp (by simpa [mulVec_diagonal] using congrFun h 0)).resolve_left hμ
      · exact (mul_eq_zero.mp (by simpa [mulVec_diagonal] using congrFun h 1)).resolve_left hlam
    have hLp0 : WithLp.toLp 2 (Matrix.diagonal ![μ, lam] *ᵥ x) ≠ 0 :=
      fun h ↦ hTx0 (congrArg WithLp.ofLp h)
    have hn : 0 < ‖WithLp.toLp 2 (Matrix.diagonal ![μ, lam] *ᵥ x)‖ := norm_pos_iff.mpr hLp0
    have hsmul : WithLp.toLp 2 ((‖WithLp.toLp 2 (Matrix.diagonal ![μ, lam] *ᵥ x)‖)⁻¹ •
        (Matrix.diagonal ![μ, lam] *ᵥ x)) =
        (‖WithLp.toLp 2 (Matrix.diagonal ![μ, lam] *ᵥ x)‖)⁻¹ •
          WithLp.toLp 2 (Matrix.diagonal ![μ, lam] *ᵥ x) := rfl
    rw [hsmul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  have hImg := hΦ.isConcentricEllipse_image hbij isConcentricEllipse_unitCircle2D
  have hmat1 : hImg.matrix = 1 := eq_of_five_le_encard_inter_planarEllipse hImg.posDef_matrix
    PosDef.one (by
      have hsub' : planarEllipse hImg.matrix ⊆ planarEllipse 1 :=
        hImg.planarEllipse_matrix.trans_subset (unitCircle2D_def ▸ hsub)
      rw [Set.inter_eq_self_of_subset_left hsub', encard_planarEllipse hImg.posDef_matrix]
      exact le_top)
  have hK_eq : Φ '' unitCircle2D = unitCircle2D := by
    rw [← hImg.planarEllipse_matrix, hmat1, unitCircle2D_def]
  have he0_val : ∀ s : ℝ, s ^ 2 = 1 →
      Φ ![s, 0] = ![|μ|⁻¹ * (μ * s), 0] := fun s hs ↦ by
    have hm : ![s, 0] ∈ unitCircle2D := by
      simp [mem_unitCircle2D_iff, dotProduct, Fin.sum_univ_two]; linear_combination hs
    rw [hunit _ hm]
    have hTv : Matrix.diagonal ![μ, lam] *ᵥ ![s, 0] = ![μ * s, 0] := by
      ext i; fin_cases i <;> simp [mulVec_diagonal]
    have hn : ‖WithLp.toLp 2 ![μ * s, 0]‖ = |μ| := by
      have hsq : ‖WithLp.toLp 2 ![μ * s, 0]‖ ^ 2 = μ ^ 2 := by
        rw [norm_toLp_two_sq]; simp only [dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one]
        linear_combination μ ^ 2 * hs
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs]
    rw [hTv, hn]; ext i; fin_cases i <;> simp
  have he1_val : ∀ s : ℝ, s ^ 2 = 1 →
      Φ ![0, s] = ![0, |lam|⁻¹ * (lam * s)] := fun s hs ↦ by
    have hm : ![0, s] ∈ unitCircle2D := by
      simp [mem_unitCircle2D_iff, dotProduct, Fin.sum_univ_two]; linear_combination hs
    rw [hunit _ hm]
    have hTv : Matrix.diagonal ![μ, lam] *ᵥ ![0, s] = ![0, lam * s] := by
      ext i; fin_cases i <;> simp [mulVec_diagonal]
    have hn : ‖WithLp.toLp 2 ![0, lam * s]‖ = |lam| := by
      have hsq : ‖WithLp.toLp 2 ![0, lam * s]‖ ^ 2 = lam ^ 2 := by
        rw [norm_toLp_two_sq]; simp only [dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one]
        linear_combination lam ^ 2 * hs
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs]
    rw [hTv, hn]; ext i; fin_cases i <;> simp
  refine ⟨hK_eq, ?_, ?_⟩
  · rw [Set.image_pair, he0_val 1 (by norm_num), he0_val (-1) (by norm_num)]
    rcases lt_or_gt_of_ne hμ with hlt | hgt
    · rw [abs_of_neg hlt]; have h1 : (-μ)⁻¹ * (μ * 1) = -1 := by field_simp [hμ]
      have h2 : (-μ)⁻¹ * (μ * -1) = 1 := by field_simp [hμ]
      rw [h1, h2, Set.pair_comm]
    · rw [abs_of_pos hgt]; simp [inv_mul_cancel₀ hμ]
  · rw [Set.image_pair, he1_val 1 (by norm_num), he1_val (-1) (by norm_num)]
    rcases lt_or_gt_of_ne hlam with hlt | hgt
    · rw [abs_of_neg hlt]; have h1 : (-lam)⁻¹ * (lam * 1) = -1 := by field_simp [hlam]
      have h2 : (-lam)⁻¹ * (lam * -1) = 1 := by field_simp [hlam]
      rw [h1, h2, Set.pair_comm]
    · rw [abs_of_pos hgt]; simp [inv_mul_cancel₀ hlam]

private lemma image_touches_unit_psd {Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hbij : Function.Bijective Φ) (hΦ : MapsConcentricEllipsesInto Φ)
    (hK_eq : Φ '' unitCircle2D = unitCircle2D)
    {Q_i : Matrix (Fin 2) (Fin 2) ℝ} (hQi : Q_i.PosDef) (hne_i : Q_i ≠ 1)
    (hdet_i : (Q_i - 1).det = 0) {p : Fin 2 → ℝ} (hp_Ei : p ∈ planarEllipse Q_i)
    (hΦp_ext : Φ p ∈ planarEllipseExt 1) :
    let hImg := hΦ.isConcentricEllipse_image hbij (isConcentricEllipse_planarEllipse hQi)
    hImg.matrix ≠ 1 ∧ (1 - hImg.matrix).PosSemidef := by
  intro hImg
  have ht : TouchesEllipse (planarEllipse hImg.matrix) unitCircle2D := by
    rw [hImg.planarEllipse_matrix, ← hK_eq]
    exact (hΦ.touchesEllipse_iff hbij (isConcentricEllipse_planarEllipse hQi)
      isConcentricEllipse_unitCircle2D).mp
      ((touchesEllipse_planarEllipse_iff hQi PosDef.one).mpr ⟨hne_i, hdet_i⟩)
  obtain ⟨hne, hdet⟩ := (touchesEllipse_planarEllipse_iff hImg.posDef_matrix PosDef.one).mp ht
  refine ⟨hne, ?_⟩
  rcases subset_union_planarEllipseInt_of_det_eq_zero hImg.posDef_matrix PosDef.one hdet with
    hs | hs
  · exfalso
    have hmem : Φ p ∈ planarEllipse hImg.matrix := hImg.planarEllipse_matrix.symm ▸ ⟨p, hp_Ei, rfl⟩
    rcases hs hmem with hK | hint
    · exact (mem_planarEllipseExt_iff.mp hΦp_ext).ne' (mem_planarEllipse_iff.mp hK)
    · exact absurd (mem_planarEllipseExt_iff.mp hΦp_ext) (not_lt_of_gt hint)
  · exact (planarEllipse_subset_union_planarEllipseInt_iff PosDef.one
      hImg.posDef_matrix.isHermitian).mp hs

private lemma circle_image_std_of_reverses {Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hbij : Function.Bijective Φ) (hΦ : MapsConcentricEllipsesInto Φ)
    (hK_eq : Φ '' unitCircle2D = unitCircle2D)
    (he0_eq : Φ '' {![1, 0], ![-1, 0]} = {![1, 0], ![-1, 0]})
    (he1_eq : Φ '' {![0, 1], ![0, -1]} = {![0, 1], ![0, -1]})
    (hInt_Ext : Φ '' (planarEllipseInt 1 \ {0}) = planarEllipseExt 1)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    let Q_ρ := (hΦ.isConcentricEllipse_image hbij (isConcentricEllipse_planarCircle hρ0)).matrix
    Q_ρ = Matrix.diagonal ![Q_ρ 0 0, Q_ρ 1 1] ∧ 0 < Q_ρ 0 0 ∧ 0 < Q_ρ 1 1 ∧
      1 < Q_ρ 0 0 + Q_ρ 1 1 := by
  intro Q_ρ
  have hImgρ := hΦ.isConcentricEllipse_image hbij (isConcentricEllipse_planarCircle hρ0)
  have hQρ : Q_ρ.PosDef := hImgρ.posDef_matrix
  have hEqρ : Φ '' planarCircle ρ = planarEllipse Q_ρ := hImgρ.planarEllipse_matrix.symm
  have hρ2_pos : 0 < ρ ^ 2 := sq_pos_of_pos hρ0
  have hρ2_lt1 : ρ ^ 2 < 1 := by
    calc ρ ^ 2 = ρ * ρ := sq ρ
      _ < 1 * 1 := mul_lt_mul'' hρ1 hρ1 hρ0.le hρ0.le
      _ = 1 := mul_one 1
  let c : ℝ := 2 / ρ ^ 2 - 1
  have hc1 : 1 < c := lt_sub_iff_add_lt.mpr ((lt_div_iff₀ hρ2_pos).mpr (by linarith))
  have hQ1 : (Matrix.diagonal ![1, c]).PosDef := posDef_diagonal_iff.mpr fun i ↦ by
    fin_cases i <;> [exact zero_lt_one; exact zero_lt_one.trans hc1]
  have hQ2 : (Matrix.diagonal ![c, 1]).PosDef := posDef_diagonal_iff.mpr fun i ↦ by
    fin_cases i <;> [exact zero_lt_one.trans hc1; exact zero_lt_one]
  let s : ℝ := ρ / Real.sqrt 2
  have hs_pos : 0 < s := div_pos hρ0 (Real.sqrt_pos.mpr zero_lt_two)
  have hs2 : s ^ 2 = ρ ^ 2 / 2 := by dsimp [s]; rw [div_pow, Real.sq_sqrt zero_le_two]
  have hp_E1 : ![s, s] ∈ planarEllipse (Matrix.diagonal ![1, c]) := by
    rw [mem_planarEllipse_iff]; simp only [dotProduct, Fin.sum_univ_two, mulVec_diagonal,
      cons_val_zero, cons_val_one]
    calc s * (1 * s) + s * (c * s) = (1 + c) * s ^ 2 := by ring
      _ = 1 := by rw [hs2]; dsimp [c]; field_simp [hρ2_pos.ne']; ring
  have hp_E2 : ![s, s] ∈ planarEllipse (Matrix.diagonal ![c, 1]) := by
    rw [mem_planarEllipse_iff]; simp only [dotProduct, Fin.sum_univ_two, mulVec_diagonal,
      cons_val_zero, cons_val_one]
    calc s * (c * s) + s * (1 * s) = (1 + c) * s ^ 2 := by ring
      _ = 1 := by rw [hs2]; dsimp [c]; field_simp [hρ2_pos.ne']; ring
  have hp_int : ![s, s] ∈ planarEllipseInt 1 \ {0} := by
    refine ⟨?_, fun h0 ↦ hs_pos.ne' (congrFun h0 0)⟩
    rw [mem_planarEllipseInt_iff, one_mulVec]
    simp only [dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one]
    have : s * s + s * s = ρ ^ 2 := by linear_combination 2 * hs2
    linarith
  have hΦp_ext : Φ ![s, s] ∈ planarEllipseExt 1 := hInt_Ext ▸ ⟨![s, s], hp_int, rfl⟩
  have hinter_sub : planarEllipse (Matrix.diagonal ![1, c]) ∩
      planarEllipse (Matrix.diagonal ![c, 1]) ⊆ planarCircle ρ := by
    intro x ⟨hx1, hx2⟩; rw [mem_planarEllipse_iff] at hx1 hx2
    simp only [dotProduct, Fin.sum_univ_two, mulVec_diagonal,
      cons_val_zero, cons_val_one] at hx1 hx2
    have hx_eq : x 0 ^ 2 = x 1 ^ 2 := by
      have hdiff : (c - 1) * (x 0 ^ 2 - x 1 ^ 2) = 0 := by linear_combination hx2 - hx1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hc1.ne'))
    have hx0_sq : x 0 ^ 2 = ρ ^ 2 / 2 := by
      have hsum : (1 + c) * x 0 ^ 2 = 1 := by linear_combination hx1 + c * hx_eq
      have h1c : 1 + c = 2 / ρ ^ 2 := by dsimp [c]; ring
      rw [h1c] at hsum; field_simp [hρ2_pos.ne'] at hsum ⊢; linarith
    rw [mem_planarCircle_iff]; refine (sq_eq_sq₀ (norm_nonneg _) hρ0.le).mp ?_
    rw [norm_toLp_two_sq]; simp only [dotProduct, Fin.sum_univ_two]
    linear_combination 2 * hx0_sq - hx_eq
  let hImg1 := hΦ.isConcentricEllipse_image hbij (isConcentricEllipse_planarEllipse hQ1)
  obtain ⟨hne1, hpsd1⟩ := image_touches_unit_psd hbij hΦ hK_eq hQ1
    (fun h ↦ by have := congrFun (congrFun h 1) 1; simp at this; linarith)
    (by rw [Matrix.det_fin_two]; simp) hp_E1 hΦp_ext
  have he0_P1 : ![1, 0] ∈ planarEllipse hImg1.matrix := by
    have hsub0 : ({![1, 0], ![-1, 0]} : Set (Fin 2 → ℝ)) ⊆
        planarEllipse (Matrix.diagonal ![1, c]) := by
      rintro x (rfl | rfl) <;> simp [mem_planarEllipse_iff, dotProduct, Fin.sum_univ_two,
        mulVec_diagonal]
    have := Set.image_mono (f := Φ) hsub0
    rw [he0_eq, ← hImg1.planarEllipse_matrix] at this; exact this (Or.inl rfl)
  rcases std_outer_of_touches_e0 hImg1.posDef_matrix he0_P1 hne1 hpsd1 with ⟨β₁, hβ₁0, hβ₁1, hP₁_eq⟩
  let hImg2 := hΦ.isConcentricEllipse_image hbij (isConcentricEllipse_planarEllipse hQ2)
  obtain ⟨hne2, hpsd2⟩ := image_touches_unit_psd hbij hΦ hK_eq hQ2
    (fun h ↦ by have := congrFun (congrFun h 0) 0; simp at this; linarith)
    (by rw [Matrix.det_fin_two]; simp) hp_E2 hΦp_ext
  have he1_P2 : ![0, 1] ∈ planarEllipse hImg2.matrix := by
    have hsub1 : ({![0, 1], ![0, -1]} : Set (Fin 2 → ℝ)) ⊆
        planarEllipse (Matrix.diagonal ![c, 1]) := by
      rintro x (rfl | rfl) <;> simp [mem_planarEllipse_iff, dotProduct, Fin.sum_univ_two,
        mulVec_diagonal]
    have := Set.image_mono (f := Φ) hsub1
    rw [he1_eq, ← hImg2.planarEllipse_matrix] at this; exact this (Or.inl rfl)
  rcases std_outer_of_touches_e1 hImg2.posDef_matrix he1_P2 hne2 hpsd2 with ⟨α₂, hα₂0, hα₂1, hP₂_eq⟩
  have hden : 0 < 1 - α₂ * β₁ := by linarith [mul_lt_mul'' hα₂1 hβ₁1 hα₂0.le hβ₁0.le]
  have hu2_pos : 0 < (1 - β₁) / (1 - α₂ * β₁) := div_pos (by linarith) hden
  have hv2_pos : 0 < (1 - α₂) / (1 - α₂ * β₁) := div_pos (by linarith) hden
  let u := Real.sqrt ((1 - β₁) / (1 - α₂ * β₁)); let v := Real.sqrt ((1 - α₂) / (1 - α₂ * β₁))
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hu2_pos; have hv_pos : 0 < v := Real.sqrt_pos.mpr hv2_pos
  have hu2 : u ^ 2 = (1 - β₁) / (1 - α₂ * β₁) := Real.sq_sqrt hu2_pos.le
  have hv2 : v ^ 2 = (1 - α₂) / (1 - α₂ * β₁) := Real.sq_sqrt hv2_pos.le
  have hu2_lt1 : u ^ 2 < 1 := by
    rw [hu2, div_lt_one hden]; linarith [mul_lt_of_lt_one_left hβ₁0 hα₂1]
  have hv2_lt1 : v ^ 2 < 1 := by
    rw [hv2, div_lt_one hden]; linarith [mul_lt_of_lt_one_right hα₂0 hβ₁1]
  have hP_sub_Qρ : planarEllipse hImg1.matrix ∩ planarEllipse hImg2.matrix ⊆ planarEllipse Q_ρ := by
    rw [hImg1.planarEllipse_matrix, hImg2.planarEllipse_matrix, ← Set.image_inter hbij.injective,
      ← hEqρ]
    exact Set.image_mono hinter_sub
  have hden' : 1 - β₁ * α₂ ≠ 0 := by linarith
  have huv_mem : ∀ sv : ℝ, sv ^ 2 = v ^ 2 → ![u, sv] ∈ planarEllipse Q_ρ := fun sv hsv ↦ by
    apply hP_sub_Qρ; rw [hP₁_eq, hP₂_eq]
    refine ⟨?_, ?_⟩ <;> rw [mem_planarEllipse_iff] <;>
      simp only [dotProduct, Fin.sum_univ_two, mulVec_diagonal, cons_val_zero, cons_val_one]
    · calc u * (1 * u) + sv * (β₁ * sv) = u ^ 2 + β₁ * sv ^ 2 := by ring
        _ = 1 := by rw [hsv, hu2, hv2]; field_simp [hden.ne', hden']; ring
    · calc u * (α₂ * u) + sv * (1 * sv) = α₂ * u ^ 2 + sv ^ 2 := by ring
        _ = 1 := by rw [hsv, hu2, hv2]; field_simp [hden.ne', hden']; ring
  have hp_pos := mem_planarEllipse_iff.mp (huv_mem v rfl)
  have hp_neg := mem_planarEllipse_iff.mp (huv_mem (-v) (neg_sq v))
  have hQρ_symm : Q_ρ 1 0 = Q_ρ 0 1 := by simpa using congrFun (congrFun hQρ.isHermitian 0) 1
  simp only [dotProduct, Fin.sum_univ_two, mulVec, cons_val_zero, cons_val_one,
    hQρ_symm] at hp_pos hp_neg
  have hQρ_01 : Q_ρ 0 1 = 0 := by
    have h4 : 4 * u * v * Q_ρ 0 1 = 0 := by linear_combination hp_pos - hp_neg
    exact (mul_eq_zero.mp h4).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) hu_pos.ne') hv_pos.ne')
  have hQρ_diag : Q_ρ = Matrix.diagonal ![Q_ρ 0 0, Q_ρ 1 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hQρ_01, hQρ_symm]
  have hA_pos : 0 < Q_ρ 0 0 := hQρ.diag_pos; have hB_pos : 0 < Q_ρ 1 1 := hQρ.diag_pos
  have hAB_eq : Q_ρ 0 0 * u ^ 2 + Q_ρ 1 1 * v ^ 2 = 1 := by linear_combination (hp_pos + hp_neg) / 2
  have hAu : Q_ρ 0 0 * u ^ 2 < Q_ρ 0 0 := by simpa using mul_lt_mul_of_pos_left hu2_lt1 hA_pos
  have hBv : Q_ρ 1 1 * v ^ 2 < Q_ρ 1 1 := by simpa using mul_lt_mul_of_pos_left hv2_lt1 hB_pos
  exact ⟨hQρ_diag, hA_pos, hB_pos, by linarith⟩

/-- For any `μ ≠ 0` and `lam ≠ 0`, a bijection `Φ : ℝ² → ℝ²` mapping concentric ellipses into
concentric ellipses whose restriction to `unitCircle2D` equals `x ↦ T x / ‖T x‖`
(`T = diag(μ, lam)`) fixes `unitCircle2D`, `{±e₁}`, `{±e₂}`, and `planarEllipseInt 1` setwise. -/
theorem mapsConcentricEllipses_unitCircle_diag_int_eq {Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {μ lam : ℝ} (hμ : μ ≠ 0) (hlam : lam ≠ 0) (hbij : Function.Bijective Φ)
    (hΦ : MapsConcentricEllipsesInto Φ)
    (hunit : ∀ x ∈ unitCircle2D, Φ x =
      (‖WithLp.toLp 2 (Matrix.diagonal ![μ, lam] *ᵥ x)‖)⁻¹ • (Matrix.diagonal ![μ, lam] *ᵥ x)) :
    Φ '' unitCircle2D = unitCircle2D ∧
      Φ '' {![1, 0], ![-1, 0]} = {![1, 0], ![-1, 0]} ∧
      Φ '' {![0, 1], ![0, -1]} = {![0, 1], ![0, -1]} ∧
      Φ '' planarEllipseInt 1 = planarEllipseInt 1 := by
  obtain ⟨hK_eq, he0_eq, he1_eq⟩ := unitCircle_diag_action hμ hlam hbij hΦ hunit
  refine ⟨hK_eq, he0_eq, he1_eq, ?_⟩
  rcases hΦ.preserves_or_reverses_containment hbij with hpres | hrev
  · have h := hΦ.image_ellipseInt_eq_of_preserves hbij hpres isConcentricEllipse_unitCircle2D
    rwa [hK_eq, unitCircle2D_def, ellipseInt_planarEllipse PosDef.one] at h
  · exfalso
    have hK_img := hΦ.isConcentricEllipse_image hbij isConcentricEllipse_unitCircle2D
    have hK_mat : hK_img.matrix = 1 :=
      hK_img.matrix_eq_of_planarEllipse_eq PosDef.one hK_eq
    have hInt_Ext : Φ '' (planarEllipseInt 1 \ {0}) = planarEllipseExt 1 := by
      have h := hΦ.image_ellipseInt_diff_zero_eq_of_reverses hbij hrev
        isConcentricEllipse_unitCircle2D
      have hK_int : ellipseInt unitCircle2D = planarEllipseInt 1 :=
        ellipseInt_planarEllipse PosDef.one
      rw [hK_int] at h; exact h.trans (congrArg planarEllipseExt hK_mat)
    have hstd := fun {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) ↦
      circle_image_std_of_reverses hbij hΦ hK_eq he0_eq he1_eq hInt_Ext hρ0 hρ1
    let matAt (ρ : ℝ) (h0 : 0 < ρ) : Matrix (Fin 2) (Fin 2) ℝ :=
      (hΦ.isConcentricEllipse_image hbij (isConcentricEllipse_planarCircle h0)).matrix
    have hunif_axis : (∀ (ρ : ℝ) (h0 : 0 < ρ), ρ < 1 → 2⁻¹ < (matAt ρ h0) 0 0) ∨
        (∀ (ρ : ℝ) (h0 : 0 < ρ), ρ < 1 → 2⁻¹ < (matAt ρ h0) 1 1) := by
      by_contra hnot; push Not at hnot
      rcases hnot with ⟨⟨ρ₁, h10, h11, hA1⟩, ⟨ρ₂, h20, h21, hB2⟩⟩
      obtain ⟨hd1, _, _, hsum1⟩ := hstd h10 h11
      obtain ⟨hd2, _, _, hsum2⟩ := hstd h20 h21
      have hB1 : 2⁻¹ < (matAt ρ₁ h10) 1 1 := by linarith
      have hA2 : 2⁻¹ < (matAt ρ₂ h20) 0 0 := by linarith
      have hρ_ne : ρ₁ ≠ ρ₂ := fun h ↦ by
        subst h; linarith
      have hdisj_K : planarCircle ρ₁ ∩ planarCircle ρ₂ = ∅ := by
        ext x; simp only [Set.mem_inter_iff, mem_planarCircle_iff, Set.mem_empty_iff_false,
          iff_false, not_and]
        exact fun hx1 hx2 ↦ hρ_ne (hx1.symm.trans hx2)
      have hImg1 := hΦ.isConcentricEllipse_image hbij (isConcentricEllipse_planarCircle h10)
      have hImg2 := hΦ.isConcentricEllipse_image hbij (isConcentricEllipse_planarCircle h20)
      have hdisj_img : planarEllipse (matAt ρ₁ h10) ∩ planarEllipse (matAt ρ₂ h20) = ∅ := by
        rw [hImg1.planarEllipse_matrix, hImg2.planarEllipse_matrix,
          ← inter_eq_empty_iff_image hbij]
        exact hdisj_K
      have hdet_neg : (matAt ρ₁ h10 - matAt ρ₂ h20).det < 0 := by
        dsimp only [matAt]
        rw [hd1, hd2, Matrix.det_fin_two]
        have h00 : (Matrix.diagonal ![matAt ρ₁ h10 0 0, matAt ρ₁ h10 1 1] -
            Matrix.diagonal ![matAt ρ₂ h20 0 0, matAt ρ₂ h20 1 1]) 0 0 =
            matAt ρ₁ h10 0 0 - matAt ρ₂ h20 0 0 := rfl
        have h01 : (Matrix.diagonal ![matAt ρ₁ h10 0 0, matAt ρ₁ h10 1 1] -
            Matrix.diagonal ![matAt ρ₂ h20 0 0, matAt ρ₂ h20 1 1]) 0 1 = 0 := by simp
        have h11 : (Matrix.diagonal ![matAt ρ₁ h10 0 0, matAt ρ₁ h10 1 1] -
            Matrix.diagonal ![matAt ρ₂ h20 0 0, matAt ρ₂ h20 1 1]) 1 1 =
            matAt ρ₁ h10 1 1 - matAt ρ₂ h20 1 1 := rfl
        dsimp only [matAt] at h00 h01 h11
        rw [h00, h01, h11, zero_mul, sub_zero]
        exact mul_neg_of_neg_of_pos (by dsimp only [matAt] at hA1 hA2; linarith)
          (by dsimp only [matAt] at hB1 hB2; linarith)
      have hc4 := (ncard_inter_planarEllipse_eq_four_iff hImg1.posDef_matrix
        hImg2.posDef_matrix).mpr hdet_neg
      rw [hdisj_img, Set.ncard_empty] at hc4; omega
    have hcontra_pt : ∀ (y : Fin 2 → ℝ), y ∈ planarEllipseExt 1 →
        (∀ (ρ : ℝ) (h0 : 0 < ρ), ρ < 1 → y ∉ planarEllipse (matAt ρ h0)) → False := by
      intro y hy hnot_mem
      rw [← hInt_Ext] at hy
      rcases hy with ⟨x, ⟨hx_int, hx0⟩, hxΦ⟩
      simp only [Set.mem_singleton_iff] at hx0
      let ρ := ‖WithLp.toLp 2 x‖
      have hρ0 : 0 < ρ := norm_pos_iff.mpr fun h ↦ hx0 (congrArg WithLp.ofLp h)
      have hρ1 : ρ < 1 := by
        by_contra hge; push Not at hge
        have hge2 : 1 ≤ ρ ^ 2 := by
          calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
            _ ≤ ρ * ρ := mul_le_mul hge hge zero_le_one hρ0.le
            _ = ρ ^ 2 := (sq ρ).symm
        rw [norm_toLp_two_sq] at hge2
        have hx1 : x ⬝ᵥ x < 1 := by simpa [mem_planarEllipseInt_iff] using hx_int
        linarith
      have hImgρ := hΦ.isConcentricEllipse_image hbij (isConcentricEllipse_planarCircle hρ0)
      refine hnot_mem ρ hρ0 hρ1 ?_
      dsimp only [matAt]; rw [hImgρ.planarEllipse_matrix, ← hxΦ]; exact ⟨x, rfl, rfl⟩
    rcases hunif_axis with hallA | hallB
    · refine hcontra_pt ![4, 0]
        (by simp [mem_planarEllipseExt_iff, dotProduct, Fin.sum_univ_two]; norm_num)
        fun ρ hρ0 hρ1 hmem ↦ ?_
      obtain ⟨hd, _, _, _⟩ := hstd hρ0 hρ1
      dsimp only [matAt] at hmem; rw [hd, mem_planarEllipse_iff] at hmem
      simp only [dotProduct, Fin.sum_univ_two, mulVec_diagonal, cons_val_zero,
        cons_val_one] at hmem
      have hgt := hallA ρ hρ0 hρ1; dsimp only [matAt] at hgt; linarith
    · refine hcontra_pt ![0, 4]
        (by simp [mem_planarEllipseExt_iff, dotProduct, Fin.sum_univ_two]; norm_num)
        fun ρ hρ0 hρ1 hmem ↦ ?_
      obtain ⟨hd, _, _, _⟩ := hstd hρ0 hρ1
      dsimp only [matAt] at hmem; rw [hd, mem_planarEllipse_iff] at hmem
      simp only [dotProduct, Fin.sum_univ_two, mulVec_diagonal, cons_val_zero,
        cons_val_one] at hmem
      have hgt := hallB ρ hρ0 hρ1; dsimp only [matAt] at hgt; linarith

/-- When `0 < μ` and `0 < lam`, a bijection `Φ : ℝ² → ℝ²` mapping concentric ellipses into
concentric ellipses whose restriction to `unitCircle2D` equals `x ↦ T x / ‖T x‖`
(`T = diag(μ, lam)`) fixes `(±1, 0)` and `(0, ±1)` pointwise in addition to fixing `unitCircle2D`
and `planarEllipseInt 1` setwise. -/
theorem mapsConcentricEllipses_unitCircle_pos_diag {Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) (hbij : Function.Bijective Φ)
    (hΦ : MapsConcentricEllipsesInto Φ)
    (hunit : ∀ x ∈ unitCircle2D, Φ x =
      (‖WithLp.toLp 2 (Matrix.diagonal ![μ, lam] *ᵥ x)‖)⁻¹ • (Matrix.diagonal ![μ, lam] *ᵥ x)) :
    Φ '' unitCircle2D = unitCircle2D ∧
      Φ ![1, 0] = ![1, 0] ∧ Φ ![-1, 0] = ![-1, 0] ∧
      Φ ![0, 1] = ![0, 1] ∧ Φ ![0, -1] = ![0, -1] ∧
      Φ '' planarEllipseInt 1 = planarEllipseInt 1 := by
  obtain ⟨hK, _, _, hint⟩ :=
    mapsConcentricEllipses_unitCircle_diag_int_eq hμ.ne' hlam.ne' hbij hΦ hunit
  have he0 : ∀ s : ℝ, s ^ 2 = 1 → Φ ![s, 0] = ![s, 0] := fun s hs ↦ by
    have hm : ![s, 0] ∈ unitCircle2D := by
      simp [mem_unitCircle2D_iff, dotProduct, Fin.sum_univ_two]; linear_combination hs
    rw [hunit _ hm]
    have hTv : Matrix.diagonal ![μ, lam] *ᵥ ![s, 0] = ![μ * s, 0] := by
      ext i; fin_cases i <;> simp [mulVec_diagonal]
    have hn : ‖WithLp.toLp 2 ![μ * s, 0]‖ = μ := by
      refine (sq_eq_sq₀ (norm_nonneg _) hμ.le).mp ?_
      rw [norm_toLp_two_sq]; simp only [dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one]
      linear_combination μ ^ 2 * hs
    rw [hTv, hn]; ext i; fin_cases i <;> simp [inv_mul_cancel_left₀ hμ.ne']
  have he1 : ∀ s : ℝ, s ^ 2 = 1 → Φ ![0, s] = ![0, s] := fun s hs ↦ by
    have hm : ![0, s] ∈ unitCircle2D := by
      simp [mem_unitCircle2D_iff, dotProduct, Fin.sum_univ_two]; linear_combination hs
    rw [hunit _ hm]
    have hTv : Matrix.diagonal ![μ, lam] *ᵥ ![0, s] = ![0, lam * s] := by
      ext i; fin_cases i <;> simp [mulVec_diagonal]
    have hn : ‖WithLp.toLp 2 ![0, lam * s]‖ = lam := by
      refine (sq_eq_sq₀ (norm_nonneg _) hlam.le).mp ?_
      rw [norm_toLp_two_sq]; simp only [dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one]
      linear_combination lam ^ 2 * hs
    rw [hTv, hn]; ext i; fin_cases i <;> simp [inv_mul_cancel_left₀ hlam.ne']
  exact ⟨hK, he0 1 (by norm_num), he0 (-1) (by norm_num),
    he1 1 (by norm_num), he1 (-1) (by norm_num), hint⟩

/-! ### 7. Tilted unit-touching ellipses and closed-form tangency parameters -/

/-- The `2 × 2` symmetric matrix `R_φ diag(1, r) R_φᵀ` inducing a concentric ellipse with one
semi-axis of length `1` at angle `φ` to the `x`-axis. -/
noncomputable def tiltedUnitEllipseMatrix (φ r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  rot2 φ * Matrix.diagonal ![1, r] * (rot2 φ)ᵀ

lemma tiltedUnitEllipseMatrix_def (φ r : ℝ) :
    tiltedUnitEllipseMatrix φ r = rot2 φ * Matrix.diagonal ![1, r] * (rot2 φ)ᵀ := by rfl

/-- Explicit `2 × 2` matrix entries of `tiltedUnitEllipseMatrix φ r`. -/
theorem tiltedUnitEllipseMatrix_eq_of (φ r : ℝ) :
    tiltedUnitEllipseMatrix φ r = Matrix.of
      ![![(r - 1) * Real.sin φ ^ 2 + 1, -(r - 1) * Real.sin φ * Real.cos φ],
        ![-(r - 1) * Real.sin φ * Real.cos φ, (r - 1) * Real.cos φ ^ 2 + 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [tiltedUnitEllipseMatrix_def, Matrix.mul_apply, Fin.sum_univ_two, transpose_apply,
      diagonal_apply, of_apply, Fin.zero_eta, Fin.mk_one, cons_val_zero, cons_val_one, ↓reduceIte,
      (by decide : ¬((0 : Fin 2) = 1)), (by decide : ¬((1 : Fin 2) = 0)),
      rot2_zero_zero, rot2_zero_one, rot2_one_zero, rot2_one_one]
  · linear_combination Real.sin_sq_add_cos_sq φ
  · ring
  · ring
  · linear_combination Real.sin_sq_add_cos_sq φ

@[simp] theorem tiltedUnitEllipseMatrix_zero_zero (φ r : ℝ) :
    tiltedUnitEllipseMatrix φ r 0 0 = (r - 1) * Real.sin φ ^ 2 + 1 := by
  rw [tiltedUnitEllipseMatrix_eq_of]; rfl

@[simp] theorem tiltedUnitEllipseMatrix_zero_one (φ r : ℝ) :
    tiltedUnitEllipseMatrix φ r 0 1 = -(r - 1) * Real.sin φ * Real.cos φ := by
  rw [tiltedUnitEllipseMatrix_eq_of]; rfl

@[simp] theorem tiltedUnitEllipseMatrix_one_zero (φ r : ℝ) :
    tiltedUnitEllipseMatrix φ r 1 0 = -(r - 1) * Real.sin φ * Real.cos φ := by
  rw [tiltedUnitEllipseMatrix_eq_of]; rfl

@[simp] theorem tiltedUnitEllipseMatrix_one_one (φ r : ℝ) :
    tiltedUnitEllipseMatrix φ r 1 1 = (r - 1) * Real.cos φ ^ 2 + 1 := by
  rw [tiltedUnitEllipseMatrix_eq_of]; rfl

/-- `tiltedUnitEllipseMatrix φ r` is positive-definite iff `0 < r`. -/
@[simp] theorem posDef_tiltedUnitEllipseMatrix_iff {φ r : ℝ} :
    (tiltedUnitEllipseMatrix φ r).PosDef ↔ 0 < r := by
  rw [tiltedUnitEllipseMatrix_def, isUnit_mul_posDef_transpose_iff (isUnit_rot2 φ),
    posDef_diagonal_iff]
  exact ⟨fun h ↦ h 1, fun hr i ↦ by fin_cases i <;> [exact zero_lt_one; exact hr]⟩

private lemma rot2_conj_cancel (φ : ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ) :
    (rot2 φ)ᵀ * (rot2 φ * X * (rot2 φ)ᵀ) * rot2 φ = X := by
  simpa using conj_cancel_of_mul_eq_one (transpose_mul_rot2 φ) X

/-- `planarEllipse (tiltedUnitEllipseMatrix φ r)` touches `unitCircle2D` iff `0 < r` and
`r ≠ 1`. -/
theorem touchesEllipse_tiltedUnitEllipseMatrix_unitCircle2D_iff {φ r : ℝ} :
    TouchesEllipse (planarEllipse (tiltedUnitEllipseMatrix φ r)) unitCircle2D ↔
      0 < r ∧ r ≠ 1 := by
  constructor
  · intro ht
    obtain ⟨Q, hQ, heq⟩ := ht.1
    have hr_pos : 0 < r := by
      by_contra hr_le; push Not at hr_le
      have ht_all : ∀ t : ℝ, rot2 φ *ᵥ ![Real.sqrt (1 - r * t ^ 2), t] ∈
          planarEllipse (tiltedUnitEllipseMatrix φ r) := fun t ↦ by
        have hrt : 0 ≤ 1 - r * t ^ 2 := by
          have : r * t ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hr_le (sq_nonneg t)
          linarith
        rw [mem_planarEllipse_iff, tiltedUnitEllipseMatrix_def, ← mulVec_mulVec, ← mulVec_mulVec,
          dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, transpose_mul_rot2, one_mulVec]
        simp only [dotProduct, Fin.sum_univ_two, mulVec_diagonal, cons_val_zero, cons_val_one]
        calc Real.sqrt (1 - r * t ^ 2) * (1 * Real.sqrt (1 - r * t ^ 2)) + t * (r * t)
            = Real.sqrt (1 - r * t ^ 2) ^ 2 + r * t ^ 2 := by ring
          _ = 1 := by rw [Real.sq_sqrt hrt]; ring
      obtain ⟨_, ⟨c, hc_pos, hQc, _⟩⟩ := posDef_scalar_sub_and_sub_scalar hQ PosDef.one
      let t₀ : ℝ := Real.sqrt (c⁻¹ + 1)
      have hm := ht_all t₀; rw [heq] at hm
      have hpos := hQc.dotProduct_mulVec_pos (x := rot2 φ *ᵥ ![Real.sqrt (1 - r * t₀ ^ 2), t₀])
        (fun h0 ↦ zero_notMem_planarEllipse Q (h0 ▸ hm))
      rw [mem_planarEllipse_iff] at hm
      simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, hm, sub_pos] at hpos
      have hnorm_ge : t₀ ^ 2 ≤ (rot2 φ *ᵥ ![Real.sqrt (1 - r * t₀ ^ 2), t₀]) ⬝ᵥ
          (rot2 φ *ᵥ ![Real.sqrt (1 - r * t₀ ^ 2), t₀]) := by
        rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, transpose_mul_rot2, one_mulVec]
        simp only [dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one]
        linarith [mul_self_nonneg (Real.sqrt (1 - r * t₀ ^ 2))]
      have ht₀_sq : t₀ ^ 2 = c⁻¹ + 1 := Real.sq_sqrt (by positivity)
      have : c * (c⁻¹ + 1) < 1 := by
        calc c * (c⁻¹ + 1) ≤ c * ((rot2 φ *ᵥ ![Real.sqrt (1 - r * t₀ ^ 2), t₀]) ⬝ᵥ
              (rot2 φ *ᵥ ![Real.sqrt (1 - r * t₀ ^ 2), t₀])) := by
              rw [← ht₀_sq]; exact mul_le_mul_of_nonneg_left hnorm_ge hc_pos.le
          _ < 1 := hpos
      rw [mul_add, mul_inv_cancel₀ hc_pos.ne', mul_one] at this; linarith
    have hT := posDef_tiltedUnitEllipseMatrix_iff (φ := φ).mpr hr_pos
    obtain ⟨hne, _⟩ := (touchesEllipse_planarEllipse_iff hT PosDef.one).mp ht
    refine ⟨hr_pos, fun hr1 ↦ hne ?_⟩
    rw [tiltedUnitEllipseMatrix_def, hr1]
    have hd1 : Matrix.diagonal (![1, (1 : ℝ)]) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hd1, mul_one, rot2_mul_transpose]
  · rintro ⟨hr_pos, hr_ne⟩
    have hT := posDef_tiltedUnitEllipseMatrix_iff (φ := φ).mpr hr_pos
    rw [unitCircle2D_def, touchesEllipse_planarEllipse_iff hT PosDef.one]
    have hsub : tiltedUnitEllipseMatrix φ r - 1 =
        rot2 φ * (Matrix.diagonal ![1, r] - 1) * (rot2 φ)ᵀ := by
      rw [tiltedUnitEllipseMatrix_def, mul_sub, sub_mul, mul_one, rot2_mul_transpose]
    refine ⟨fun heq ↦ hr_ne ?_, ?_⟩
    · have h0 : (rot2 φ)ᵀ * (tiltedUnitEllipseMatrix φ r - 1) * rot2 φ = 0 := by
        rw [heq, sub_self, mul_zero, zero_mul]
      rw [hsub, rot2_conj_cancel] at h0
      have h11 := congrFun (congrFun h0 1) 1; simp at h11; linarith
    · have hd0 : (Matrix.diagonal ![1, r] - 1).det = 0 := by rw [Matrix.det_fin_two]; simp
      rw [hsub, det_mul, det_mul, hd0, mul_zero, zero_mul]

/-- The unique parameter `r` for which `tiltedUnitEllipseMatrix φ r` touches an inner concentric
ellipse `planarEllipse Q` (`planarEllipse Q ⊆ planarEllipseInt 1`). -/
noncomputable def tiltedTouchParam {Q : Matrix (Fin 2) (Fin 2) ℝ} (_hQ : Q.PosDef)
    (φ : ℝ) : ℝ :=
  let M := (rot2 φ)ᵀ * Q * rot2 φ
  M 1 1 - M 0 1 * M 1 0 / (M 0 0 - 1)

lemma tiltedTouchParam_def {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.PosDef) (φ : ℝ) :
    tiltedTouchParam hQ φ =
      ((rot2 φ)ᵀ * Q * rot2 φ) 1 1 -
        ((rot2 φ)ᵀ * Q * rot2 φ) 0 1 * ((rot2 φ)ᵀ * Q * rot2 φ) 1 0 /
          (((rot2 φ)ᵀ * Q * rot2 φ) 0 0 - 1) := by rfl

/-- For any positive-definite `Q` with `planarEllipse Q ⊆ planarEllipseInt 1` and any angle
`φ : ℝ`, there exists a unique `r : ℝ` with `(Q - tiltedUnitEllipseMatrix φ r).det = 0`, namely
`tiltedTouchParam hQ φ`; it satisfies `1 < r`, `(tiltedUnitEllipseMatrix φ r).PosDef`, touches
`unitCircle2D`, and is the unique `r' > 0` whose tilted ellipse touches `planarEllipse Q`. -/
theorem existsUnique_tiltedUnitEllipse_touching {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q.PosDef) (hInt : planarEllipse Q ⊆ planarEllipseInt 1) (φ : ℝ) :
    (∀ r' : ℝ, (Q - tiltedUnitEllipseMatrix φ r').det = 0 ↔ r' = tiltedTouchParam hQ φ) ∧
      1 < tiltedTouchParam hQ φ ∧
      (tiltedUnitEllipseMatrix φ (tiltedTouchParam hQ φ)).PosDef ∧
      TouchesEllipse (planarEllipse (tiltedUnitEllipseMatrix φ (tiltedTouchParam hQ φ)))
        unitCircle2D ∧
      (∀ r' > 0, TouchesEllipse (planarEllipse (tiltedUnitEllipseMatrix φ r'))
          (planarEllipse Q) ↔ r' = tiltedTouchParam hQ φ) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := (rot2 φ)ᵀ * Q * rot2 φ
  have hQ_sub : (Q - 1).PosDef :=
    (planarEllipse_subset_int_one_iff_sub_one_posDef hQ).mp hInt
  have hM_sub : (M - 1).PosDef := by
    have heq : M - 1 = (rot2 φ)ᵀ * (Q - 1) * ((rot2 φ)ᵀ)ᵀ := by
      rw [transpose_transpose, mul_sub, sub_mul, mul_one, transpose_mul_rot2]
    have hRt : IsUnit (rot2 φ)ᵀ := (Matrix.isUnit_iff_isUnit_det _).mpr
      (by rw [det_transpose, det_rot2]; exact isUnit_one)
    exact heq ▸ (isUnit_mul_posDef_transpose_iff hRt).mpr hQ_sub
  have hM00 : 0 < M 0 0 - 1 := hM_sub.diag_pos (i := 0)
  have hM_det_pos : 0 < (M 0 0 - 1) * (M 1 1 - 1) - M 0 1 * M 1 0 := by
    have hp := hM_sub.det_pos
    have h00 : (M - 1) 0 0 = M 0 0 - 1 := rfl
    have h01 : (M - 1) 0 1 = M 0 1 := by simp
    have h10 : (M - 1) 1 0 = M 1 0 := by simp
    have h11 : (M - 1) 1 1 = M 1 1 - 1 := rfl
    rwa [Matrix.det_fin_two, h00, h01, h10, h11] at hp
  have hdet_eq : ∀ r' : ℝ, (Q - tiltedUnitEllipseMatrix φ r').det =
      (M 0 0 - 1) * (M 1 1 - r') - M 0 1 * M 1 0 := fun r' ↦ by
    have hrot : (rot2 φ)ᵀ * (Q - tiltedUnitEllipseMatrix φ r') * rot2 φ =
        M - Matrix.diagonal ![1, r'] := by
      rw [mul_sub, sub_mul, tiltedUnitEllipseMatrix_def, rot2_conj_cancel]
    have h1 : ((rot2 φ)ᵀ * (Q - tiltedUnitEllipseMatrix φ r') * rot2 φ).det =
        (Q - tiltedUnitEllipseMatrix φ r').det := by
      rw [det_mul, det_mul, det_transpose, det_rot2, one_mul, mul_one]
    rw [← h1, hrot, Matrix.det_fin_two]; simp
  have hdet_iff : ∀ r' : ℝ,
      (Q - tiltedUnitEllipseMatrix φ r').det = 0 ↔ r' = tiltedTouchParam hQ φ := fun r' ↦ by
    rw [hdet_eq r', tiltedTouchParam_def]
    change (M 0 0 - 1) * (M 1 1 - r') - M 0 1 * M 1 0 = 0 ↔
      r' = M 1 1 - M 0 1 * M 1 0 / (M 0 0 - 1)
    constructor
    · intro h
      have hdiv : M 1 1 - r' = M 0 1 * M 1 0 / (M 0 0 - 1) :=
        (eq_div_iff hM00.ne').mpr (by linarith)
      linarith
    · rintro rfl; field_simp [hM00.ne']; ring
  have hr_gt1 : 1 < tiltedTouchParam hQ φ := by
    have hsub1 : tiltedTouchParam hQ φ - 1 =
        ((M 0 0 - 1) * (M 1 1 - 1) - M 0 1 * M 1 0) / (M 0 0 - 1) := by
      rw [tiltedTouchParam_def]
      change M 1 1 - M 0 1 * M 1 0 / (M 0 0 - 1) - 1 = _
      field_simp [hM00.ne']; ring
    linarith [div_pos hM_det_pos hM00]
  have hr_pos : 0 < tiltedTouchParam hQ φ := zero_lt_one.trans hr_gt1
  have hT_pos : (tiltedUnitEllipseMatrix φ (tiltedTouchParam hQ φ)).PosDef :=
    posDef_tiltedUnitEllipseMatrix_iff.mpr hr_pos
  have hT_unit : TouchesEllipse
      (planarEllipse (tiltedUnitEllipseMatrix φ (tiltedTouchParam hQ φ))) unitCircle2D :=
    touchesEllipse_tiltedUnitEllipseMatrix_unitCircle2D_iff.mpr ⟨hr_pos, hr_gt1.ne'⟩
  refine ⟨hdet_iff, hr_gt1, hT_pos, hT_unit, fun r' hr' ↦ ?_⟩
  have hTr' := posDef_tiltedUnitEllipseMatrix_iff (φ := φ).mpr hr'
  rw [touchesEllipse_comm, touchesEllipse_planarEllipse_iff hQ hTr', hdet_iff]
  refine ⟨And.right, fun heq ↦ ⟨fun hQeq ↦ ?_, heq⟩⟩
  have h0 : (rot2 φ)ᵀ * (Q - tiltedUnitEllipseMatrix φ r') * rot2 φ = 0 := by
    rw [hQeq, sub_self, mul_zero, zero_mul]
  have hrot : (rot2 φ)ᵀ * (Q - tiltedUnitEllipseMatrix φ r') * rot2 φ =
      M - Matrix.diagonal ![1, r'] := by
    rw [mul_sub, sub_mul, tiltedUnitEllipseMatrix_def, rot2_conj_cancel]
  have h00 := congrFun (congrFun (hrot.symm.trans h0) 0) 0
  simp at h00; linarith

/-- For `Q = diag(a, b)` with `1 < a` and `1 < b`,
`tiltedTouchParam hQ φ - 1 = (a - 1)(b - 1) / ((a - 1) cos² φ + (b - 1) sin² φ)`. -/
theorem tiltedTouchParam_diagonal_sub_one {a b : ℝ} (ha : 1 < a) (hb : 1 < b)
    (hQ : (Matrix.diagonal ![a, b]).PosDef) (φ : ℝ) :
    tiltedTouchParam hQ φ - 1 =
      (a - 1) * (b - 1) / ((a - 1) * Real.cos φ ^ 2 + (b - 1) * Real.sin φ ^ 2) := by
  have hInt : planarEllipse (Matrix.diagonal ![a, b]) ⊆ planarEllipseInt 1 := by
    rw [planarEllipse_subset_int_one_iff_sub_one_posDef hQ]
    have hd : Matrix.diagonal ![a, b] - 1 = Matrix.diagonal ![a - 1, b - 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hd, posDef_diagonal_iff]; intro i
    fin_cases i <;> [exact sub_pos.mpr ha; exact sub_pos.mpr hb]
  have hdet0 := ((existsUnique_tiltedUnitEllipse_touching hQ hInt φ).1
    (tiltedTouchParam hQ φ)).mpr rfl
  set r := tiltedTouchParam hQ φ
  rw [tiltedUnitEllipseMatrix_eq_of, Matrix.det_fin_two] at hdet0
  let R := Matrix.of ![![(r - 1) * Real.sin φ ^ 2 + 1, -(r - 1) * Real.sin φ * Real.cos φ],
    ![-(r - 1) * Real.sin φ * Real.cos φ, (r - 1) * Real.cos φ ^ 2 + 1]]
  have he00 : (Matrix.diagonal ![a, b] - R) 0 0 = a - ((r - 1) * Real.sin φ ^ 2 + 1) := rfl
  have he01 : (Matrix.diagonal ![a, b] - R) 0 1 = 0 - -(r - 1) * Real.sin φ * Real.cos φ := rfl
  have he10 : (Matrix.diagonal ![a, b] - R) 1 0 = 0 - -(r - 1) * Real.sin φ * Real.cos φ := rfl
  have he11 : (Matrix.diagonal ![a, b] - R) 1 1 = b - ((r - 1) * Real.cos φ ^ 2 + 1) := rfl
  rw [he00, he01, he10, he11] at hdet0
  have hsc := Real.sin_sq_add_cos_sq φ
  have hlin : (r - 1) * ((a - 1) * Real.cos φ ^ 2 + (b - 1) * Real.sin φ ^ 2) =
      (a - 1) * (b - 1) := by
    linear_combination -hdet0
  have hden : 0 < (a - 1) * Real.cos φ ^ 2 + (b - 1) * Real.sin φ ^ 2 := by
    rcases eq_or_ne (Real.cos φ) 0 with hc0 | hc0
    · have hs1 : Real.sin φ ^ 2 = 1 := by linear_combination hsc - Real.cos φ * hc0
      rw [hc0, sq, mul_zero, mul_zero, zero_add, hs1, mul_one]; linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (sq_pos_of_ne_zero hc0))
        (mul_nonneg (by linarith) (sq_nonneg _))
  exact (eq_div_iff hden.ne').mpr hlin

/-- For `Q = diag(a, b)` (`1 < a`, `1 < b`) and `φ ∈ Set.Ioo 0 (Real.pi / 2)`,
`tiltedTouchParam hQ φ = ((a - 1) b + a (b - 1) tan² φ) / ((a - 1) + (b - 1) tan² φ)`. -/
theorem tiltedTouchParam_diagonal_eq {a b : ℝ} (ha : 1 < a) (hb : 1 < b)
    (hQ : (Matrix.diagonal ![a, b]).PosDef) {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 (Real.pi / 2)) :
    tiltedTouchParam hQ φ =
      ((a - 1) * b + a * (b - 1) * Real.tan φ ^ 2) / ((a - 1) + (b - 1) * Real.tan φ ^ 2) := by
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
  have hsub := tiltedTouchParam_diagonal_sub_one ha hb hQ φ
  have hr : tiltedTouchParam hQ φ =
      (a - 1) * (b - 1) / ((a - 1) * Real.cos φ ^ 2 + (b - 1) * Real.sin φ ^ 2) + 1 :=
    eq_add_of_sub_eq hsub
  have hden_cs : 0 < (a - 1) * Real.cos φ ^ 2 + (b - 1) * Real.sin φ ^ 2 :=
    add_pos_of_pos_of_nonneg (mul_pos (by linarith) (sq_pos_of_pos hcos))
      (mul_nonneg (by linarith) (sq_nonneg _))
  rw [hr, Real.tan_eq_sin_div_cos, div_pow]
  field_simp [hcos.ne', hden_cs.ne']
  linear_combination -(a - 1) * (b - 1) * Real.sin_sq_add_cos_sq φ

/-- Closed-form `2 × 2` matrix of the unique tilted unit-touching ellipse at angle
`φ ∈ (0, π / 2)` touching `planarEllipse (diag(a, b))` (`1 < a`, `1 < b`). -/
theorem tiltedUnitEllipseMatrix_tiltedTouchParam_diagonal {a b : ℝ} (ha : 1 < a) (hb : 1 < b)
    (hQ : (Matrix.diagonal ![a, b]).PosDef) {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 (Real.pi / 2)) :
    tiltedUnitEllipseMatrix φ (tiltedTouchParam hQ φ) =
      ((a - 1) + (b - 1) * Real.tan φ ^ 2)⁻¹ • Matrix.of
        ![![(a - 1) + a * (b - 1) * Real.tan φ ^ 2, -(a - 1) * (b - 1) * Real.tan φ],
          ![-(a - 1) * (b - 1) * Real.tan φ, (a - 1) * b + (b - 1) * Real.tan φ ^ 2]] := by
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
  have hsub := tiltedTouchParam_diagonal_sub_one ha hb hQ φ
  have hden_cs : 0 < (a - 1) * Real.cos φ ^ 2 + (b - 1) * Real.sin φ ^ 2 :=
    add_pos_of_pos_of_nonneg (mul_pos (by linarith) (sq_pos_of_pos hcos))
      (mul_nonneg (by linarith) (sq_nonneg _))
  rw [tiltedUnitEllipseMatrix_eq_of, hsub]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.smul_apply, of_apply, Fin.zero_eta, Fin.mk_one, cons_val_zero, cons_val_one,
      smul_eq_mul, Real.tan_eq_sin_div_cos] <;>
    field_simp [hcos.ne', hden_cs.ne'] <;>
    ring

end Papers.arxiv_2402_13083
