module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toghrul Karimov, "Verification of Linear
   Dynamical Systems via O-Minimality of the Real Numbers", arXiv:2410.13053,
   https://arxiv.org/abs/2410.13053. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_13053.Decomposition

import PaperLib.LinearAlgebra.Matrix.Diagonalizable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Effective First-Order Scaling–Rotation Decomposition (Section 3, Lemma L386)

This module proves first-order characterizations of rotation and scaling matrices in `langOR` and
constructs the computable matrix decomposition algorithm `computeDecomposition`:

1. `isRotationMatrix_iff_exists_posDef`: `D` is a rotation matrix iff there exists a symmetric
   positive-definite matrix `Q` such that `Dᵀ Q D = Q`.
2. `isScalingMatrix_iff_exists_charpoly_roots`: `C` is a scaling matrix iff its characteristic
   polynomial factors completely over `ℝ_{≥ 0}`.
3. Computable `langOR` matrix/vector term and formula builders (`orExistsMany`, `orForallMany`,
   `orSumTerm`, `orProdTerm`, `orMatMul`, `orMatPow`, `orMatDet`, `isRotationMatrixFormula`,
   `isScalingMatrixFormula`, `isCanonicalDecompFormula`).
4. `computeDecomposition` and `computeDecomposition_spec`: given any `langOR` representation of a
   real matrix `M`, computes `langOR` representations of the canonical scaling–rotation factors
   `(C, D)` and certifies that `C` and `D` have real algebraic entries.

## Main definitions

* `Papers.arxiv_2410_13053.orExistsMany`, `orForallMany`: iterated computable quantifiers.
* `Papers.arxiv_2410_13053.orSumTerm`, `orProdTerm`: computable sums and products of terms.
* `Papers.arxiv_2410_13053.orMatMul`, `orMatPow`, `orMatMulVec`, `orDotProduct`, `orMatDet`:
  computable matrix algebra terms in `langOR`.
* `Papers.arxiv_2410_13053.isRotationMatrixFormula`, `isScalingMatrixFormula`,
  `isCanonicalDecompFormula`: computable `langOR` characterizations.
* `Papers.arxiv_2410_13053.computeDecomposition`: computable Section 3 decomposition extractor.

## Main results

* `Papers.arxiv_2410_13053.isRotationMatrix_iff_exists_posDef`: algebraic characterization of
  rotation matrices via invariant positive-definite quadratic forms.
* `Papers.arxiv_2410_13053.isScalingMatrix_iff_exists_charpoly_roots`: algebraic characterization
  of scaling matrices via nonnegative characteristic roots.
* `Papers.arxiv_2410_13053.isRealAlgMatrix_of_representsMatrix`: every `langOR`-represented
  matrix has real algebraic entries.
* `Papers.arxiv_2410_13053.computeDecomposition_spec`: Section 3 Lemma (L386).
-/

namespace Papers.arxiv_2410_13053

open FirstOrder FirstOrder.Language Polynomial
open scoped Matrix

public section

/-! ### First-order algebraic characterizations of rotation and scaling matrices -/

/-- A real matrix `D` is a rotation matrix iff there exists a symmetric positive-definite matrix
`Q` with `Dᵀ * Q * D = Q`. -/
theorem isRotationMatrix_iff_exists_posDef {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ) :
    IsRotationMatrix D ↔
      ∃ Q : Matrix (Fin d) (Fin d) ℝ, Q = Qᵀ ∧
        (∀ v : Fin d → ℝ, v ≠ 0 → 0 < dotProduct v (Q *ᵥ v)) ∧
        Dᵀ * Q * D = Q := by
  constructor
  · intro ⟨hdiag, hspec⟩
    obtain ⟨r, l, hrl, lam, α, ω, T, hω, hT⟩ :=
      Matrix.exists_realJordanFin_pos_of_isComplexificationDiagonalizable hdiag
    let e : Fin (r + 2 * l) ≃ Fin d := finCongr hrl
    have hspec_rj : spectrum ℂ ((Matrix.realJordanFin lam α ω).map Complex.ofReal) =
        spectrum ℂ (D.map Complex.ofReal) := by
      obtain ⟨Tc, hTc, hTc_inv⟩ := gl_map_ofReal T
      have h1 : (T⁻¹.1 * D * T.1).map Complex.ofReal = Tc⁻¹.1 * D.map Complex.ofReal * Tc.1 := by
        change Complex.ofRealHom.mapMatrix (T⁻¹.1 * D * T.1) = _
        rw [map_mul, map_mul, hTc, hTc_inv]; rfl
      rw [← conj_matrix_spectrum Tc (D.map Complex.ofReal), ← h1, hT]
      have hre : ((Matrix.realJordanFin lam α ω).reindex e e).map Complex.ofReal =
          ((Matrix.realJordanFin lam α ω).map Complex.ofReal).reindex e e := rfl
      rw [hre, reindex_matrix_spectrum]
    have hlam_sq : ∀ i : Fin r, lam i ^ 2 = 1 := by
      intro i
      have hmem : (lam i : ℂ) ∈ spectrum ℂ (D.map Complex.ofReal) := by
        rw [← hspec_rj, Matrix.spectrum_map_ofReal_realJordanFin]
        exact Or.inl (Or.inl ⟨i, rfl⟩)
      have hn := hspec _ hmem
      rw [Complex.norm_real, Real.norm_eq_abs] at hn
      nlinarith [sq_abs (lam i)]
    have hαω_sq : ∀ j : Fin l, α j ^ 2 + ω j ^ 2 = 1 := by
      intro j
      have hmem : (α j : ℂ) + Complex.I * ω j ∈ spectrum ℂ (D.map Complex.ofReal) := by
        rw [← hspec_rj, Matrix.spectrum_map_ofReal_realJordanFin]
        exact Or.inl (Or.inr ⟨j, rfl⟩)
      have hn := hspec _ hmem
      have hnsq := congrArg (· ^ 2) hn
      rw [one_pow, Complex.sq_norm, Complex.normSq_apply] at hnsq
      simpa [sq] using hnsq
    have hR_orth : (Matrix.realJordanFin lam α ω)ᵀ * Matrix.realJordanFin lam α ω = 1 := by
      rw [Matrix.transpose_realJordanFin, Matrix.realJordanFin_mul]
      have h1 : Matrix.realJordanFin (1 : Fin r → ℝ) (1 : Fin l → ℝ) 0 = 1 := by
        ext p q
        simp only [Matrix.realJordanFin_def, Matrix.realJordanSum_def,
          Matrix.realJordanTwoBlock_def, Matrix.reindex_apply, Matrix.submatrix_apply,
          Matrix.one_apply]
        have heq : (Matrix.realJordanIndexEquiv r l).symm p =
            (Matrix.realJordanIndexEquiv r l).symm q ↔ p = q :=
          (Matrix.realJordanIndexEquiv r l).symm.injective.eq_iff
        cases hp : (Matrix.realJordanIndexEquiv r l).symm p with
        | inl i₁ =>
          cases hq : (Matrix.realJordanIndexEquiv r l).symm q with
          | inl i₂ =>
            have : i₁ = i₂ ↔ p = q := by rw [← heq, hp, hq]; simp
            simp [Matrix.one_apply, this]
          | inr _ =>
            have : p ≠ q := fun h ↦ by rw [h, hq] at hp; cases hp
            simp [this]
        | inr jk₁ =>
          cases hq : (Matrix.realJordanIndexEquiv r l).symm q with
          | inl _ =>
            have : p ≠ q := fun h ↦ by rw [h, hq] at hp; cases hp
            simp [this]
          | inr jk₂ =>
            have : jk₁ = jk₂ ↔ p = q := by rw [← heq, hp, hq]; simp
            rcases jk₁ with ⟨j₁, k₁⟩; rcases jk₂ with ⟨j₂, k₂⟩
            by_cases hj : j₁ = j₂
            · subst hj; fin_cases k₁ <;> fin_cases k₂ <;> simp_all
            · have hne : p ≠ q := fun h ↦ hj (congrArg Prod.fst (this.mpr h))
              simp [Matrix.blockDiagonal_apply, hj, hne]
      rw [← h1]
      congr 1
      · funext i; simpa [sq] using hlam_sq i
      · funext j; simp only [Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.one_apply]
        linarith [hαω_sq j]
      · funext j; simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply, Pi.zero_apply]; ring
    let Q : Matrix (Fin d) (Fin d) ℝ := (T⁻¹.1)ᵀ * T⁻¹.1
    refine ⟨Q, by simp [Q, Matrix.transpose_mul], ?_, ?_⟩
    · intro v hv
      have hw : T⁻¹.1 *ᵥ v ≠ 0 := by
        intro h0
        apply hv
        calc v = (T.1 * T⁻¹.1) *ᵥ v := by simp
          _ = T.1 *ᵥ (T⁻¹.1 *ᵥ v) := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [h0, Matrix.mulVec_zero]
      have hdot : dotProduct v (Q *ᵥ v) = ∑ i : Fin d, (T⁻¹.1 *ᵥ v) i ^ 2 := by
        calc dotProduct v (Q *ᵥ v)
            = dotProduct v ((T⁻¹.1)ᵀ *ᵥ (T⁻¹.1 *ᵥ v)) := by
              simp only [Q, Matrix.mulVec_mulVec]
          _ = dotProduct (v ᵥ* (T⁻¹.1)ᵀ) (T⁻¹.1 *ᵥ v) := Matrix.dotProduct_mulVec _ _ _
          _ = dotProduct (T⁻¹.1 *ᵥ v) (T⁻¹.1 *ᵥ v) := by rw [Matrix.vecMul_transpose]
          _ = ∑ i : Fin d, (T⁻¹.1 *ᵥ v) i ^ 2 := by simp [dotProduct, sq]
      rw [hdot]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
      exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
    · have hDT : T⁻¹.1 * D = (Matrix.realJordanFin lam α ω).reindex e e * T⁻¹.1 := by
        calc T⁻¹.1 * D = (T⁻¹.1 * D * T.1) * T⁻¹.1 := by simp [Matrix.mul_assoc]
          _ = (Matrix.realJordanFin lam α ω).reindex e e * T⁻¹.1 := by rw [hT]
      have hre_one : (1 : Matrix (Fin (r + 2 * l)) (Fin (r + 2 * l)) ℝ).reindex e e = 1 := by
        ext i j; simp [Matrix.reindex_apply, Matrix.one_apply]
      have hR_re : ((Matrix.realJordanFin lam α ω).reindex e e)ᵀ *
          (Matrix.realJordanFin lam α ω).reindex e e = 1 := by
        rw [Matrix.reindex_apply, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
          hR_orth, ← Matrix.reindex_apply, hre_one]
      calc Dᵀ * Q * D
          = (T⁻¹.1 * D)ᵀ * (T⁻¹.1 * D) := by
            simp only [Q, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = ((Matrix.realJordanFin lam α ω).reindex e e * T⁻¹.1)ᵀ *
              ((Matrix.realJordanFin lam α ω).reindex e e * T⁻¹.1) := by rw [hDT]
        _ = (T⁻¹.1)ᵀ * (((Matrix.realJordanFin lam α ω).reindex e e)ᵀ *
              (Matrix.realJordanFin lam α ω).reindex e e) * T⁻¹.1 := by
            rw [Matrix.transpose_mul]
            simp only [Matrix.mul_assoc]
        _ = Q := by rw [hR_re, Matrix.mul_one]
  · rintro ⟨Q, hQsym, hQpos, hDQD⟩
    let Qc : Matrix (Fin d) (Fin d) ℂ := Q.map Complex.ofReal
    let Dc : Matrix (Fin d) (Fin d) ℂ := D.map Complex.ofReal
    have hDQDc : Dcᴴ * Qc * Dc = Qc := by
      have hD_conj : Dcᴴ = Dᵀ.map Complex.ofReal := by
        ext i j; simp [Dc, Matrix.conjTranspose_apply]
      rw [hD_conj]
      change Complex.ofRealHom.mapMatrix Dᵀ * Complex.ofRealHom.mapMatrix Q *
        Complex.ofRealHom.mapMatrix D = Complex.ofRealHom.mapMatrix Q
      rw [← map_mul, ← map_mul, hDQD]
    have hQ_cpos : ∀ w : Fin d → ℂ, w ≠ 0 →
        0 < (dotProduct (star w) (Qc *ᵥ w)).re ∧ (dotProduct (star w) (Qc *ᵥ w)).im = 0 := by
      intro w hw
      let u : Fin d → ℝ := fun i ↦ (w i).re
      let v : Fin d → ℝ := fun i ↦ (w i).im
      have hsym_uv : dotProduct u (Q *ᵥ v) = dotProduct v (Q *ᵥ u) := by
        calc dotProduct u (Q *ᵥ v) = dotProduct (u ᵥ* Q) v := Matrix.dotProduct_mulVec u Q v
          _ = dotProduct (u ᵥ* Qᵀ) v := by rw [← hQsym]
          _ = dotProduct (Q *ᵥ u) v := by rw [Matrix.vecMul_transpose]
          _ = dotProduct v (Q *ᵥ u) := dotProduct_comm _ _
      have hexp : dotProduct (star w) (Qc *ᵥ w) =
          ((dotProduct u (Q *ᵥ u) + dotProduct v (Q *ᵥ v) : ℝ) : ℂ) := by
        simp only [dotProduct, Matrix.mulVec, Qc, Matrix.map_apply, Pi.star_apply, Complex.star_def]
        apply Complex.ext
        · simp only [Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
            Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.ofReal_add, zero_mul, sub_zero, add_zero]
          calc ∑ i, ((w i).re * ∑ j, Q i j * (w j).re - -(w i).im * ∑ j, Q i j * (w j).im)
              = ∑ i, (u i * ∑ j, Q i j * u j + v i * ∑ j, Q i j * v j) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                ring
            _ = (∑ i, u i * ∑ j, Q i j * u j) + ∑ i, v i * ∑ j, Q i j * v j :=
                Finset.sum_add_distrib
        · simp only [Complex.im_sum, Complex.re_sum, Complex.mul_im, Complex.mul_re,
            Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
            sub_zero, add_zero]
          have h2 : ∑ i, ((w i).re * ∑ j, Q i j * (w j).im + -(w i).im * ∑ j, Q i j * (w j).re) =
              dotProduct u (Q *ᵥ v) - dotProduct v (Q *ᵥ u) := by
            simp only [dotProduct, Matrix.mulVec, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            change (w i).re * ∑ j, Q i j * (w j).im + -(w i).im * ∑ j, Q i j * (w j).re =
              (w i).re * ∑ j, Q i j * (w j).im - (w i).im * ∑ j, Q i j * (w j).re
            ring
          rw [h2, hsym_uv, sub_self]
      rw [hexp]
      refine ⟨?_, Complex.ofReal_im _⟩
      rw [Complex.ofReal_re]
      by_cases hu : u = 0
      · have hv : v ≠ 0 := by
          intro hv0
          apply hw
          ext i
          apply Complex.ext
          · exact congrFun hu i
          · exact congrFun hv0 i
        have := hQpos v hv
        simp only [hu, zero_dotProduct, zero_add]
        exact this
      · have h1 := hQpos u hu
        have h2 : 0 ≤ dotProduct v (Q *ᵥ v) := by
          by_cases hv : v = 0
          · simp [hv]
          · exact (hQpos v hv).le
        linarith
    have hDc_pres : ∀ u w : Fin d → ℂ,
        dotProduct (star (Dc *ᵥ u)) (Qc *ᵥ (Dc *ᵥ w)) = dotProduct (star u) (Qc *ᵥ w) := by
      intro u w
      calc dotProduct (star (Dc *ᵥ u)) (Qc *ᵥ (Dc *ᵥ w))
          = dotProduct (star u ᵥ* Dcᴴ) (Qc *ᵥ (Dc *ᵥ w)) := by rw [Matrix.star_mulVec]
        _ = dotProduct (star u) (Dcᴴ *ᵥ (Qc *ᵥ (Dc *ᵥ w))) :=
            (Matrix.dotProduct_mulVec _ _ _).symm
        _ = dotProduct (star u) ((Dcᴴ * Qc * Dc) *ᵥ w) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = dotProduct (star u) (Qc *ᵥ w) := by rw [hDQDc]
    have hspec : ∀ μ ∈ spectrum ℂ Dc, ‖μ‖ = 1 := by
      intro μ hμ
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly] at hμ
      have hker : LinearMap.ker (Matrix.scalar (Fin d) μ - Dc).mulVecLin ≠ ⊥ := by
        intro hbot
        have hinj := LinearMap.ker_eq_bot.mp hbot
        have hbij := LinearMap.injective_iff_surjective.mp hinj
        have hunit : IsUnit (Matrix.scalar (Fin d) μ - Dc) := by
          let e := LinearEquiv.ofBijective _ ⟨hinj, hbij⟩
          exact (Matrix.isUnit_iff_isUnit_det _).mpr
            (isUnit_iff_ne_zero.mpr (by
              intro hdet
              have hAB : (Matrix.scalar (Fin d) μ - Dc) *
                  LinearMap.toMatrix' e.symm.toLinearMap = 1 := by
                apply Matrix.toLin'.injective
                rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
                exact LinearMap.ext fun v ↦ e.apply_symm_apply v
              exact Matrix.det_ne_zero_of_right_inverse hAB hdet))
        exact (Matrix.isUnit_iff_isUnit_det _).mp hunit |>.ne_zero hμ
      obtain ⟨w, hw_mem, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
      have hDw : Dc *ᵥ w = μ • w := by
        have h0 : (Matrix.scalar (Fin d) μ - Dc) *ᵥ w = 0 := hw_mem
        ext i
        have hi := congrFun h0 i
        simp only [Matrix.sub_mulVec, Matrix.scalar_apply, Pi.sub_apply, Matrix.mulVec_diagonal,
          Pi.zero_apply, sub_eq_zero] at hi
        exact hi.symm
      have hpres := hDc_pres w w
      rw [hDw, star_smul, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, ← mul_assoc] at hpres
      have hpos := hQ_cpos w hw0
      have hne : dotProduct (star w) (Qc *ᵥ w) ≠ 0 := fun h0 ↦ by
        have hre := congrArg Complex.re h0
        rw [Complex.zero_re] at hre
        linarith [hpos.1]
      have h1 : star μ * μ = 1 := mul_right_cancel₀ hne (by simpa using hpres)
      have hnsq : ‖μ‖ ^ 2 = 1 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, ← Complex.sq_norm] at h1
        exact_mod_cast h1
      nlinarith [norm_nonneg μ]
    have hDc_unit : IsUnit Dc := by
      have h0_not : (0 : ℂ) ∉ spectrum ℂ Dc := fun h0 ↦ by
        have := hspec 0 h0; simp at this
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot,
        Matrix.eval_charpoly] at h0_not
      have hdet0 : Dc.det ≠ 0 := by
        intro h0
        apply h0_not
        simp [Matrix.det_neg, h0]
      exact (Matrix.isUnit_iff_isUnit_det Dc).mpr (isUnit_iff_ne_zero.mpr hdet0)
    have hDc_ss : Module.End.IsSemisimple Dc.mulVecLin := by
      rw [Module.End.isSemisimple_iff]
      intro W hW
      let Wperp : Submodule ℂ (Fin d → ℂ) :=
        { carrier := {x | ∀ y ∈ W, dotProduct (star y) (Qc *ᵥ x) = 0}
          add_mem' := fun hx hy y hyW ↦ by
            rw [Matrix.mulVec_add, dotProduct_add, hx y hyW, hy y hyW, add_zero]
          zero_mem' := fun y _ ↦ by simp
          smul_mem' := fun c x hx y hyW ↦ by
            rw [Matrix.mulVec_smul, dotProduct_smul, hx y hyW, smul_zero] }
      have hWperp_inv : Wperp ∈ Module.End.invtSubmodule Dc.mulVecLin := by
        rw [Module.End.mem_invtSubmodule]
        intro x hx
        change ∀ y ∈ W, dotProduct (star y) (Qc *ᵥ (Dc *ᵥ x)) = 0
        intro y hyW
        let fW : W →ₗ[ℂ] W := LinearMap.restrict Dc.mulVecLin (fun z hz ↦ hW hz)
        have hfW_inj : Function.Injective fW := by
          intro a b hab
          apply Subtype.ext
          obtain ⟨U, hU⟩ := hDc_unit
          have h1 : Dc *ᵥ a.1 = Dc *ᵥ b.1 := congrArg Subtype.val hab
          calc a.1 = (U⁻¹.1 * U.1) *ᵥ a.1 := by simp
            _ = U⁻¹.1 *ᵥ (Dc *ᵥ a.1) := by rw [hU, Matrix.mulVec_mulVec]
            _ = U⁻¹.1 *ᵥ (Dc *ᵥ b.1) := by rw [h1]
            _ = (U⁻¹.1 * U.1) *ᵥ b.1 := by rw [Matrix.mulVec_mulVec, hU]
            _ = b.1 := by simp
        obtain ⟨⟨y', hy'W⟩, hy'eq⟩ := LinearMap.injective_iff_surjective.mp hfW_inj ⟨y, hyW⟩
        have hDy' : Dc *ᵥ y' = y := congrArg Subtype.val hy'eq
        rw [← hDy', hDc_pres]
        exact hx y' hy'W
      refine ⟨Wperp, hWperp_inv, ?_⟩
      rw [isCompl_iff]
      refine ⟨?_, ?_⟩
      · rw [Submodule.disjoint_def]
        intro x hxW hxP
        by_contra hx0
        have h0 := hxP x hxW
        have hpos := (hQ_cpos x hx0).1
        rw [h0, Complex.zero_re] at hpos
        exact lt_irrefl 0 hpos
      · rw [codisjoint_iff]
        let b := Module.finBasis ℂ W
        let ψ : (Fin d → ℂ) →ₗ[ℂ] (Fin (Module.finrank ℂ W) → ℂ) :=
          { toFun := fun x i ↦ dotProduct (star (b i).1) (Qc *ᵥ x)
            map_add' := fun x₁ x₂ ↦ by
              ext i; simp only [Pi.add_apply, Matrix.mulVec_add, dotProduct_add]
            map_smul' := fun c x ↦ by
              ext i
              simp only [Pi.smul_apply, RingHom.id_apply, Matrix.mulVec_smul, dotProduct_smul] }
        have hker_eq : LinearMap.ker ψ = Wperp := by
          ext x
          simp only [LinearMap.mem_ker, funext_iff, Pi.zero_apply]
          constructor
          · intro hx y hyW
            have hrepr : (⟨y, hyW⟩ : W) = ∑ i, (b.repr ⟨y, hyW⟩ i) • b i :=
              (b.sum_repr ⟨y, hyW⟩).symm
            have hy_sum : y = ∑ i, (b.repr ⟨y, hyW⟩ i) • (b i).1 := by
              have := congrArg Subtype.val hrepr
              simpa only [Submodule.coe_sum, Submodule.coe_smul] using this
            rw [hy_sum, star_sum, sum_dotProduct]
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            have hxi : dotProduct (star (b i).1) (Qc *ᵥ x) = 0 := hx i
            rw [star_smul, smul_dotProduct, hxi, smul_zero]
          · intro hx i
            exact hx (b i).1 (b i).2
        have hrank := LinearMap.finrank_range_add_finrank_ker ψ
        rw [hker_eq, Module.finrank_fin_fun] at hrank
        have hrange_le : Module.finrank ℂ (LinearMap.range ψ) ≤ Module.finrank ℂ W := by
          have := Submodule.finrank_le (LinearMap.range ψ)
          rwa [Module.finrank_fin_fun] at this
        have hdisj : W ⊓ Wperp = ⊥ := by
          rw [eq_bot_iff]
          intro x ⟨hxW, hxP⟩
          rw [Submodule.mem_bot]
          by_contra hx0
          have h0 := hxP x hxW
          have hpos := (hQ_cpos x hx0).1
          rw [h0, Complex.zero_re] at hpos
          exact lt_irrefl 0 hpos
        have hsup := Submodule.finrank_sup_add_finrank_inf_eq W Wperp
        rw [hdisj, finrank_bot, add_zero] at hsup
        have hle_top : Module.finrank ℂ (W ⊔ Wperp : Submodule ℂ (Fin d → ℂ)) ≤ d := by
          have := Submodule.finrank_le (W ⊔ Wperp : Submodule ℂ (Fin d → ℂ))
          rwa [Module.finrank_fin_fun] at this
        have hge_d : d ≤ Module.finrank ℂ (W ⊔ Wperp : Submodule ℂ (Fin d → ℂ)) := by omega
        exact Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega)
    have hDc_diag : Dc.IsDiagonalizable :=
      Matrix.isDiagonalizable_iff_isSemisimple_and_splits_minpoly.mpr
        ⟨hDc_ss, IsAlgClosed.splits _⟩
    exact ⟨Matrix.isComplexificationDiagonalizable_iff.mpr
      (Matrix.isDiagonalizable_iff.mp hDc_diag), hspec⟩

/-! ### Characterization of scaling matrices via characteristic polynomial -/

/-- A real matrix `C` is a scaling matrix iff its characteristic polynomial factors over `ℝ_{≥ 0}`.
-/
theorem isScalingMatrix_iff_exists_charpoly_roots {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ) :
    IsScalingMatrix C ↔
      ∃ r : Fin d → ℝ, (∀ i, 0 ≤ r i) ∧
        ∀ t : ℝ, (t • (1 : Matrix (Fin d) (Fin d) ℝ) - C).det = ∏ i : Fin d, (t - r i) := by
  have hchar_map : (C.map Complex.ofReal).charpoly = C.charpoly.map Complex.ofRealHom :=
    Matrix.charpoly_map C Complex.ofRealHom
  constructor
  · intro hC
    have hmon : (C.map Complex.ofReal).charpoly.Monic := Matrix.charpoly_monic _
    have hdeg : (C.map Complex.ofReal).charpoly.natDegree = d := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hsplit : (C.map Complex.ofReal).charpoly.Splits := IsAlgClosed.splits _
    have hcard : (C.map Complex.ofReal).charpoly.roots.card = d := by
      rw [← Polynomial.Splits.natDegree_eq_card_roots hsplit, hdeg]
    let e : Fin d ≃ Fin (C.map Complex.ofReal).charpoly.roots.toList.length :=
      finCongr (by rw [Multiset.length_toList, hcard])
    let r : Fin d → ℝ := fun i ↦
      ((C.map Complex.ofReal).charpoly.roots.toList.get (e i)).re
    have hroot_real : ∀ i : Fin d,
        (C.map Complex.ofReal).charpoly.roots.toList.get (e i) = (r i : ℂ) ∧ 0 ≤ r i := by
      intro i
      set μ := (C.map Complex.ofReal).charpoly.roots.toList.get (e i)
      have hμ_mem : μ ∈ (C.map Complex.ofReal).charpoly.roots := by
        rw [← Multiset.mem_toList]
        exact List.get_mem _ _
      have hμ_spec : μ ∈ spectrum ℂ (C.map Complex.ofReal) := by
        rw [Matrix.mem_spectrum_iff_isRoot_charpoly]
        exact (Polynomial.mem_roots hmon.ne_zero).mp hμ_mem
      have hsc := hC μ hμ_spec
      refine ⟨Complex.ext rfl hsc.1, hsc.2⟩
    refine ⟨r, fun i ↦ (hroot_real i).2, fun t ↦ ?_⟩
    apply Complex.ofReal_injective
    have hfac := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon
      (by rw [hcard, hdeg])
    have hev := congrArg (Polynomial.eval (t : ℂ)) hfac
    rw [Polynomial.eval_multiset_prod, Multiset.map_map] at hev
    have hL : ((t • (1 : Matrix (Fin d) (Fin d) ℝ) - C).det : ℂ) =
        (C.map Complex.ofReal).charpoly.eval (t : ℂ) := by
      have hsc_eq : t • (1 : Matrix (Fin d) (Fin d) ℝ) = Matrix.scalar (Fin d) t := by
        ext i j; simp [Matrix.scalar_apply, Matrix.one_apply, Matrix.diagonal_apply]
      rw [hsc_eq, ← Matrix.eval_charpoly, hchar_map]
      exact (Polynomial.eval_map_apply Complex.ofRealHom t).symm
    rw [hL, ← hev]
    have hprod_eq : ((C.map Complex.ofReal).charpoly.roots.map
        (Polynomial.eval (t : ℂ) ∘ fun a ↦ Polynomial.X - Polynomial.C a)).prod =
        ∏ i : Fin d, ((t : ℂ) - (r i : ℂ)) := by
      rw [← Multiset.coe_toList (C.map Complex.ofReal).charpoly.roots, Multiset.map_coe,
        Multiset.prod_coe]
      have hlist : (C.map Complex.ofReal).charpoly.roots.toList =
          List.ofFn (fun j : Fin (C.map Complex.ofReal).charpoly.roots.toList.length ↦
            (C.map Complex.ofReal).charpoly.roots.toList.get j) :=
        (List.ofFn_get _).symm
      rw [hlist, List.map_ofFn, List.ofFn_eq_map, ← Fin.prod_univ_def]
      refine Fintype.prod_equiv e.symm _ _ fun j ↦ ?_
      simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      have := (hroot_real (e.symm j)).1
      simpa using congrArg ((t : ℂ) - ·) this
    rw [hprod_eq]
    push_cast
    rfl
  · rintro ⟨r, hr, hdet⟩
    have hcp : C.charpoly = ∏ i : Fin d, (Polynomial.X - Polynomial.C (r i)) := by
      apply Polynomial.funext
      intro t
      have hsc_eq : Matrix.scalar (Fin d) t = t • (1 : Matrix (Fin d) (Fin d) ℝ) := by
        ext i j; simp [Matrix.scalar_apply, Matrix.one_apply, Matrix.diagonal_apply]
      rw [Matrix.eval_charpoly, hsc_eq, hdet, Polynomial.eval_prod]
      simp
    intro μ hμ
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hchar_map, hcp, Polynomial.IsRoot,
      Polynomial.map_prod, Polynomial.eval_prod] at hμ
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hμ
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
    rw [hi]
    exact ⟨Complex.ofReal_im _, hr i⟩

/-! ### Computable iterated quantifiers and term sums/products in `langOR` -/

/-- Iterated computable existential quantifier binding the first `k` coordinates. -/
def orExistsMany : (k : ℕ) → {n : ℕ} → langOR.Formula (Fin (k + n)) → langOR.Formula (Fin n)
  | 0, _, φ => orRelabel (Fin.cast (Nat.zero_add _)) φ
  | k + 1, _, φ =>
    orExistsMany k (orExists0 (orRelabel (Fin.cast (Nat.succ_add k _)) φ))

/-- Iterated computable universal quantifier binding the first `k` coordinates. -/
def orForallMany : (k : ℕ) → {n : ℕ} → langOR.Formula (Fin (k + n)) → langOR.Formula (Fin n)
  | 0, _, φ => orRelabel (Fin.cast (Nat.zero_add _)) φ
  | k + 1, _, φ =>
    orForallMany k (orForall0 (orRelabel (Fin.cast (Nat.succ_add k _)) φ))

private theorem finAddCases_cons {k n : ℕ} (a : ℝ) (w : Fin k → ℝ) (v : Fin n → ℝ) :
    Fin.addCases (Fin.cons a w) v =
      Fin.cons a (Fin.addCases w v) ∘ Fin.cast (Nat.succ_add k n) := by
  ext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · rw [Fin.addCases_left]
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero, Function.comp_apply]
      have h0 : Fin.cast (Nat.succ_add k n) (Fin.castAdd n (0 : Fin (k + 1))) = 0 := by
        ext; rfl
      rw [h0, Fin.cons_zero]
    | succ j' =>
      simp only [Fin.cons_succ, Function.comp_apply]
      have hs : Fin.cast (Nat.succ_add k n) (Fin.castAdd n j'.succ) = (Fin.castAdd n j').succ := by
        ext; simp
      rw [hs, Fin.cons_succ, Fin.addCases_left]
  · rw [Fin.addCases_right]
    simp only [Function.comp_apply]
    have hs : Fin.cast (Nat.succ_add k n) (Fin.natAdd (k + 1) j) = (Fin.natAdd k j).succ := by
      ext; simp [Nat.add_right_comm]
    rw [hs, Fin.cons_succ, Fin.addCases_right]

/-- Realization of `orExistsMany`. -/
@[simp]
theorem realizeOR_orExistsMany : ∀ (k : ℕ) {n : ℕ} (φ : langOR.Formula (Fin (k + n)))
    (v : Fin n → ℝ),
    RealizeOR (orExistsMany k φ) v ↔ ∃ w : Fin k → ℝ, RealizeOR φ (Fin.addCases w v)
  | 0, n, φ, v => by
    simp only [orExistsMany, realizeOR_orRelabel]
    have heq : ∀ w : Fin 0 → ℝ, Fin.addCases w v = v ∘ Fin.cast (Nat.zero_add n) := fun w ↦ by
      ext i
      refine Fin.addCases (fun j ↦ Fin.elim0 j) (fun j ↦ ?_) i
      rw [Fin.addCases_right]
      simp only [Function.comp_apply]
      congr 1; ext; simp
    constructor
    · intro h; exact ⟨Fin.elim0, by rwa [heq]⟩
    · rintro ⟨w, hw⟩; rwa [heq] at hw
  | k + 1, n, φ, v => by
    simp only [orExistsMany, realizeOR_orExistsMany k, realizeOR_orExists0, realizeOR_orRelabel]
    constructor
    · rintro ⟨w, a, ha⟩
      refine ⟨Fin.cons a w, ?_⟩
      rwa [finAddCases_cons]
    · rintro ⟨w, hw⟩
      refine ⟨Fin.tail w, w 0, ?_⟩
      have hcons : Fin.cons (w 0) (Fin.tail w) = w := Fin.cons_self_tail w
      rwa [← finAddCases_cons, hcons]

/-- Realization of `orForallMany`. -/
@[simp]
theorem realizeOR_orForallMany : ∀ (k : ℕ) {n : ℕ} (φ : langOR.Formula (Fin (k + n)))
    (v : Fin n → ℝ),
    RealizeOR (orForallMany k φ) v ↔ ∀ w : Fin k → ℝ, RealizeOR φ (Fin.addCases w v)
  | 0, n, φ, v => by
    simp only [orForallMany, realizeOR_orRelabel]
    have heq : ∀ w : Fin 0 → ℝ, Fin.addCases w v = v ∘ Fin.cast (Nat.zero_add n) := fun w ↦ by
      ext i
      refine Fin.addCases (fun j ↦ Fin.elim0 j) (fun j ↦ ?_) i
      rw [Fin.addCases_right]
      simp only [Function.comp_apply]
      congr 1; ext; simp
    constructor
    · intro h w; rwa [heq]
    · intro hw; have h0 := hw Fin.elim0; rwa [heq] at h0
  | k + 1, n, φ, v => by
    simp only [orForallMany, realizeOR_orForallMany k, realizeOR_orForall0, realizeOR_orRelabel]
    constructor
    · intro h w
      have hcons : Fin.cons (w 0) (Fin.tail w) = w := Fin.cons_self_tail w
      rw [← hcons, finAddCases_cons]
      exact h (Fin.tail w) (w 0)
    · intro h w a
      rw [← finAddCases_cons]
      exact h (Fin.cons a w)

/-- Computable sum of a list of `langOR` terms. -/
def orSumTerm {α : Type*} : List (langOR.Term α) → langOR.Term α
  | [] => orZero
  | t :: ts => orAdd t (orSumTerm ts)

/-- Realization of `orSumTerm`. -/
@[simp]
theorem realizeTermOR_orSumTerm {α : Type*} (ts : List (langOR.Term α)) (v : α → ℝ) :
    RealizeTermOR (orSumTerm ts) v = (ts.map (fun t ↦ RealizeTermOR t v)).sum := by
  induction ts with
  | nil => simp [orSumTerm]
  | cons t ts ih => simp [orSumTerm, ih]

/-- Computable finite sum over `Fin m` as a `langOR` term. -/
def orFinSumTerm {α : Type*} (m : ℕ) (f : Fin m → langOR.Term α) : langOR.Term α :=
  orSumTerm (List.ofFn f)

/-- Realization of `orFinSumTerm`. -/
@[simp]
theorem realizeTermOR_orFinSumTerm {α : Type*} (m : ℕ) (f : Fin m → langOR.Term α) (v : α → ℝ) :
    RealizeTermOR (orFinSumTerm m f) v = ∑ i : Fin m, RealizeTermOR (f i) v := by
  simp only [orFinSumTerm, realizeTermOR_orSumTerm, List.ofFn_eq_map, List.map_map,
    Fin.sum_univ_def, Function.comp_def]

/-- Computable product of a list of `langOR` terms. -/
def orProdTerm {α : Type*} : List (langOR.Term α) → langOR.Term α
  | [] => orOne
  | t :: ts => orMul t (orProdTerm ts)

/-- Realization of `orProdTerm`. -/
@[simp]
theorem realizeTermOR_orProdTerm {α : Type*} (ts : List (langOR.Term α)) (v : α → ℝ) :
    RealizeTermOR (orProdTerm ts) v = (ts.map (fun t ↦ RealizeTermOR t v)).prod := by
  induction ts with
  | nil => simp [orProdTerm]
  | cons t ts ih => simp [orProdTerm, ih]

/-- Computable finite product over `Fin m` as a `langOR` term. -/
def orFinProdTerm {α : Type*} (m : ℕ) (f : Fin m → langOR.Term α) : langOR.Term α :=
  orProdTerm (List.ofFn f)

/-- Realization of `orFinProdTerm`. -/
@[simp]
theorem realizeTermOR_orFinProdTerm {α : Type*} (m : ℕ) (f : Fin m → langOR.Term α) (v : α → ℝ) :
    RealizeTermOR (orFinProdTerm m f) v = ∏ i : Fin m, RealizeTermOR (f i) v := by
  simp only [orFinProdTerm, realizeTermOR_orProdTerm, List.ofFn_eq_map, List.map_map,
    Fin.prod_univ_def, Function.comp_def]

/-! ### Computable matrix and vector algebra in `langOR` -/

/-- Entrywise realization of a matrix of formula-level `langOR` terms (`α ⊕ Fin 0`). -/
noncomputable def realizeMatTerm {α : Type*} {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (langOR.Term (α ⊕ Fin 0))) (v : α → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j ↦ RealizeTermOR (A i j) (Sum.elim v default)

/-- Entrywise evaluation of `realizeMatTerm`. -/
theorem realizeMatTerm_apply {α : Type*} {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (langOR.Term (α ⊕ Fin 0))) (v : α → ℝ) (i : Fin m) (j : Fin n) :
    realizeMatTerm A v i j = RealizeTermOR (A i j) (Sum.elim v default) := by
  rfl

/-- Entrywise realization of a vector of formula-level `langOR` terms (`α ⊕ Fin 0`). -/
noncomputable def realizeVecTerm {α : Type*} {m : ℕ} (u : Fin m → langOR.Term (α ⊕ Fin 0))
    (v : α → ℝ) : Fin m → ℝ :=
  fun i ↦ RealizeTermOR (u i) (Sum.elim v default)

/-- Coordinate evaluation of `realizeVecTerm`. -/
theorem realizeVecTerm_apply {α : Type*} {m : ℕ} (u : Fin m → langOR.Term (α ⊕ Fin 0))
    (v : α → ℝ) (i : Fin m) :
    realizeVecTerm u v i = RealizeTermOR (u i) (Sum.elim v default) := by
  rfl

/-- Free variable term at index `i : Fin n` for formula-level terms (`Fin n ⊕ Fin 0`). -/
def orFreeVar {n : ℕ} (i : Fin n) : langOR.Term (Fin n ⊕ Fin 0) :=
  Term.var (Sum.inl i)

@[simp]
theorem realizeTermOR_orFreeVar {n : ℕ} (i : Fin n) (v : Fin n → ℝ) (xs : Fin 0 → ℝ) :
    RealizeTermOR (orFreeVar i) (Sum.elim v xs) = v i := by
  simp [orFreeVar]

/-- Variable matrix occupying coordinates `[offset, offset + d * d)` of `Fin n`. -/
def orMatVar {n : ℕ} (d : ℕ) (offset : ℕ) (h : offset + d * d ≤ n) :
    Matrix (Fin d) (Fin d) (langOR.Term (Fin n ⊕ Fin 0)) :=
  fun i j ↦ orFreeVar ⟨offset + (finProdFinEquiv (i, j)).val,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (finProdFinEquiv (i, j)).isLt offset) h⟩

/-- Variable vector occupying coordinates `[offset, offset + d)` of `Fin n`. -/
def orVecVar {n : ℕ} (d : ℕ) (offset : ℕ) (h : offset + d ≤ n) :
    Fin d → langOR.Term (Fin n ⊕ Fin 0) :=
  fun i ↦ orFreeVar ⟨offset + i.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt offset) h⟩

/-- Entrywise realization of `orMatVar`. -/
@[simp]
theorem realizeMatTerm_orMatVar {n d offset : ℕ} (h : offset + d * d ≤ n) (v : Fin n → ℝ)
    (i j : Fin d) :
    realizeMatTerm (orMatVar d offset h) v i j =
      v ⟨offset + (finProdFinEquiv (i, j)).val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (finProdFinEquiv (i, j)).isLt offset) h⟩ := by
  simp [realizeMatTerm, orMatVar]

/-- Coordinate realization of `orVecVar`. -/
@[simp]
theorem realizeVecTerm_orVecVar {n d offset : ℕ} (h : offset + d ≤ n) (v : Fin n → ℝ)
    (i : Fin d) :
    realizeVecTerm (orVecVar d offset h) v i =
      v ⟨offset + i.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt offset) h⟩ := by
  simp [realizeVecTerm, orVecVar]

/-- Identity matrix of `langOR` terms. -/
def orMatOne {α : Type*} (d : ℕ) : Matrix (Fin d) (Fin d) (langOR.Term α) :=
  fun i j ↦ if i = j then orOne else orZero

/-- Scalar multiple of a matrix of `langOR` terms. -/
def orMatSmul {α : Type*} {d : ℕ} (t : langOR.Term α)
    (A : Matrix (Fin d) (Fin d) (langOR.Term α)) : Matrix (Fin d) (Fin d) (langOR.Term α) :=
  fun i j ↦ orMul t (A i j)

/-- Difference of matrices of `langOR` terms. -/
def orMatSub {α : Type*} {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) (langOR.Term α)) : Matrix (Fin d) (Fin d) (langOR.Term α) :=
  fun i j ↦ orSub (A i j) (B i j)

/-- Transpose of a matrix of `langOR` terms. -/
def orMatTranspose {α : Type*} {d : ℕ}
    (A : Matrix (Fin d) (Fin d) (langOR.Term α)) : Matrix (Fin d) (Fin d) (langOR.Term α) :=
  fun i j ↦ A j i

/-- Product of matrices of `langOR` terms. -/
def orMatMul {α : Type*} {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) (langOR.Term α)) : Matrix (Fin d) (Fin d) (langOR.Term α) :=
  fun i j ↦ orFinSumTerm d (fun k ↦ orMul (A i k) (B k j))

/-- Nonnegative integer power of a matrix of `langOR` terms. -/
def orMatPow {α : Type*} {d : ℕ} (A : Matrix (Fin d) (Fin d) (langOR.Term α)) :
    ℕ → Matrix (Fin d) (Fin d) (langOR.Term α)
  | 0 => orMatOne d
  | k + 1 => orMatMul (orMatPow A k) A

/-- Matrix–vector product of `langOR` terms. -/
def orMatMulVec {α : Type*} {d : ℕ}
    (A : Matrix (Fin d) (Fin d) (langOR.Term α)) (u : Fin d → langOR.Term α) :
    Fin d → langOR.Term α :=
  fun i ↦ orFinSumTerm d (fun j ↦ orMul (A i j) (u j))

/-- Dot product of vectors of `langOR` terms. -/
def orDotProduct {α : Type*} {d : ℕ} (u w : Fin d → langOR.Term α) : langOR.Term α :=
  orFinSumTerm d (fun i ↦ orMul (u i) (w i))

/-- Computable determinant of a `langOR` term matrix via Laplace expansion along row `0`. -/
def orMatDet {α : Type*} : {m : ℕ} → Matrix (Fin m) (Fin m) (langOR.Term α) → langOR.Term α
  | 0, _ => orOne
  | m + 1, A =>
    orFinSumTerm (m + 1) fun j ↦
      let term := orMul (A 0 j) (orMatDet (A.submatrix Fin.succ j.succAbove))
      if j.val % 2 = 0 then term else orNeg term

@[simp]
theorem realizeMatTerm_orMatOne {α : Type*} (d : ℕ) (v : α → ℝ) :
    realizeMatTerm (orMatOne (α := α ⊕ Fin 0) d) v = 1 := by
  ext i j
  simp only [realizeMatTerm, orMatOne, Matrix.one_apply]
  split_ifs <;> simp

@[simp]
theorem realizeMatTerm_orMatSmul {α : Type*} {d : ℕ} (t : langOR.Term (α ⊕ Fin 0))
    (A : Matrix (Fin d) (Fin d) (langOR.Term (α ⊕ Fin 0))) (v : α → ℝ) :
    realizeMatTerm (orMatSmul t A) v =
      RealizeTermOR t (Sum.elim v default) • realizeMatTerm A v := by
  ext i j
  simp [realizeMatTerm, orMatSmul]

@[simp]
theorem realizeMatTerm_orMatSub {α : Type*} {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) (langOR.Term (α ⊕ Fin 0))) (v : α → ℝ) :
    realizeMatTerm (orMatSub A B) v = realizeMatTerm A v - realizeMatTerm B v := by
  ext i j
  simp [realizeMatTerm, orMatSub]

@[simp]
theorem realizeMatTerm_orMatTranspose {α : Type*} {d : ℕ}
    (A : Matrix (Fin d) (Fin d) (langOR.Term (α ⊕ Fin 0))) (v : α → ℝ) :
    realizeMatTerm (orMatTranspose A) v = (realizeMatTerm A v)ᵀ := by
  ext i j
  simp [realizeMatTerm, orMatTranspose]

@[simp]
theorem realizeMatTerm_orMatMul {α : Type*} {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) (langOR.Term (α ⊕ Fin 0))) (v : α → ℝ) :
    realizeMatTerm (orMatMul A B) v = realizeMatTerm A v * realizeMatTerm B v := by
  ext i j
  simp [realizeMatTerm, orMatMul, Matrix.mul_apply]

@[simp]
theorem realizeMatTerm_orMatPow {α : Type*} {d : ℕ}
    (A : Matrix (Fin d) (Fin d) (langOR.Term (α ⊕ Fin 0))) (k : ℕ) (v : α → ℝ) :
    realizeMatTerm (orMatPow A k) v = realizeMatTerm A v ^ k := by
  induction k with
  | zero => simp [orMatPow]
  | succ k ih => simp [orMatPow, pow_succ, ih]

@[simp]
theorem realizeVecTerm_orMatMulVec {α : Type*} {d : ℕ}
    (A : Matrix (Fin d) (Fin d) (langOR.Term (α ⊕ Fin 0)))
    (u : Fin d → langOR.Term (α ⊕ Fin 0)) (v : α → ℝ) :
    realizeVecTerm (orMatMulVec A u) v = realizeMatTerm A v *ᵥ realizeVecTerm u v := by
  ext i
  simp [realizeVecTerm, realizeMatTerm, orMatMulVec, Matrix.mulVec, dotProduct]

theorem realizeTermOR_orDotProduct {α : Type*} {d : ℕ}
    (u w : Fin d → langOR.Term (α ⊕ Fin 0)) (v : α → ℝ) :
    RealizeTermOR (orDotProduct u w) (Sum.elim v default) =
      dotProduct (realizeVecTerm u v) (realizeVecTerm w v) := by
  simp [orDotProduct, realizeVecTerm, dotProduct]

theorem realizeTermOR_orMatDet {α : Type*} :
    ∀ {m : ℕ} (A : Matrix (Fin m) (Fin m) (langOR.Term (α ⊕ Fin 0))) (v : α → ℝ),
      RealizeTermOR (orMatDet A) (Sum.elim v default) = (realizeMatTerm A v).det
  | 0, A, v => by simp [orMatDet]
  | m + 1, A, v => by
    rw [orMatDet, realizeTermOR_orFinSumTerm, Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub : realizeMatTerm (A.submatrix Fin.succ j.succAbove) v =
        (realizeMatTerm A v).submatrix Fin.succ j.succAbove := rfl
    have ih := realizeTermOR_orMatDet (A.submatrix Fin.succ j.succAbove) v
    rw [hsub] at ih
    split_ifs with hev
    · have hsign : (-1 : ℝ) ^ (j : ℕ) = 1 :=
        Even.neg_one_pow (Nat.even_iff.mpr hev)
      rw [realizeTermOR_orMul, ih, hsign, one_mul]
      rfl
    · have hodd : Odd (j : ℕ) := Nat.odd_iff.mpr (by omega)
      have hsign : (-1 : ℝ) ^ (j : ℕ) = -1 := hodd.neg_one_pow
      rw [realizeTermOR_orNeg, realizeTermOR_orMul, ih, hsign, neg_one_mul, ← neg_mul]
      rfl

/-- Entrywise equality of matrices of `langOR` terms. -/
def orMatEq {α : Type*} {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) (langOR.Term (α ⊕ Fin 0))) : langOR.Formula α :=
  orAndList ((List.finRange (d * d)).map fun k ↦
    let ij := finProdFinEquiv.symm k
    orEq (A ij.1 ij.2) (B ij.1 ij.2))

@[simp]
theorem realizeOR_orMatEq {α : Type*} {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) (langOR.Term (α ⊕ Fin 0))) (v : α → ℝ) :
    RealizeOR (orMatEq A B) v ↔ realizeMatTerm A v = realizeMatTerm B v := by
  simp only [orMatEq, realizeOR_orAndList, List.mem_map, List.mem_finRange, true_and,
    forall_exists_index, forall_apply_eq_imp_iff, realizeOR_orEq]
  constructor
  · intro h
    ext i j
    have hk := h (finProdFinEquiv (i, j))
    simpa [realizeMatTerm] using hk
  · intro h k
    have := congrFun (congrFun h (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2
    exact this

/-- Entrywise equality of vectors of `langOR` terms. -/
def orVecEq {α : Type*} {d : ℕ} (u w : Fin d → langOR.Term (α ⊕ Fin 0)) : langOR.Formula α :=
  orAndList ((List.finRange d).map fun i ↦ orEq (u i) (w i))

@[simp]
theorem realizeOR_orVecEq {α : Type*} {d : ℕ} (u w : Fin d → langOR.Term (α ⊕ Fin 0))
    (v : α → ℝ) :
    RealizeOR (orVecEq u w) v ↔ realizeVecTerm u v = realizeVecTerm w v := by
  simp only [orVecEq, realizeOR_orAndList, List.mem_map, List.mem_finRange, true_and,
    forall_exists_index, forall_apply_eq_imp_iff, realizeOR_orEq, funext_iff, realizeVecTerm]

/-- Nonzero vector predicate in `langOR`. -/
def orVecNeZero {α : Type*} {d : ℕ} (u : Fin d → langOR.Term (α ⊕ Fin 0)) : langOR.Formula α :=
  orOrList ((List.finRange d).map fun i ↦ orNot (orEq (u i) orZero))

@[simp]
theorem realizeOR_orVecNeZero {α : Type*} {d : ℕ} (u : Fin d → langOR.Term (α ⊕ Fin 0))
    (v : α → ℝ) :
    RealizeOR (orVecNeZero u) v ↔ realizeVecTerm u v ≠ 0 := by
  simp only [orVecNeZero, realizeOR_orOrList, List.mem_map, List.mem_finRange, true_and,
    exists_exists_eq_and, realizeOR_orNot, realizeOR_orEq, realizeTermOR_orZero, Function.ne_iff,
    Pi.zero_apply, realizeVecTerm]

private theorem realizeMatTerm_orMatVar_addLeft {d m : ℕ} (w : Fin (d * d) → ℝ) (v : Fin m → ℝ) :
    realizeMatTerm (orMatVar (n := d * d + m) d 0 (by omega)) (Fin.addCases w v) =
      unflattenMatrix w := by
  ext i j
  simp only [realizeMatTerm, orMatVar, realizeTermOR_orFreeVar, Nat.zero_add, unflattenMatrix_apply]
  have hcast : (⟨(finProdFinEquiv (i, j)).val,
      Nat.lt_of_lt_of_le (finProdFinEquiv (i, j)).isLt (by omega)⟩ : Fin (d * d + m)) =
      Fin.castAdd m (finProdFinEquiv (i, j)) := rfl
  rw [hcast, Fin.addCases_left]

private theorem realizeMatTerm_orMatVar_addRight {d k : ℕ} (w : Fin k → ℝ) (v : Fin (d * d) → ℝ) :
    realizeMatTerm (orMatVar (n := k + d * d) d k (by omega)) (Fin.addCases w v) =
      unflattenMatrix v := by
  ext i j
  simp only [realizeMatTerm, orMatVar, realizeTermOR_orFreeVar, unflattenMatrix_apply]
  have hcast : (⟨k + (finProdFinEquiv (i, j)).val,
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (finProdFinEquiv (i, j)).isLt k) (by omega)⟩ :
        Fin (k + d * d)) = Fin.natAdd k (finProdFinEquiv (i, j)) := rfl
  rw [hcast, Fin.addCases_right]

private theorem realizeVecTerm_orVecVar_addLeft {d m : ℕ} (w : Fin d → ℝ) (v : Fin m → ℝ) :
    realizeVecTerm (orVecVar (n := d + m) d 0 (by omega)) (Fin.addCases w v) = w := by
  ext i
  simp only [realizeVecTerm, orVecVar, realizeTermOR_orFreeVar, Nat.zero_add]
  have hcast : (⟨i.val, Nat.lt_of_lt_of_le i.isLt (by omega)⟩ : Fin (d + m)) = Fin.castAdd m i :=
    rfl
  rw [hcast, Fin.addCases_left]

/-! ### Computable `langOR` formulas for rotation, scaling, and canonical decomposition -/

/-- Computable `langOR` formula characterizing `IsRotationMatrix (unflattenMatrix v)`. -/
def isRotationMatrixFormula (d : ℕ) : langOR.Formula (Fin (d * d)) :=
  let Q := orMatVar (n := d * d + d * d) d 0 (by omega)
  let D := orMatVar (n := d * d + d * d) d (d * d) (by omega)
  let Qv := orMatVar (n := d + (d * d + d * d)) d d (by omega)
  let x := orVecVar (n := d + (d * d + d * d)) d 0 (by omega)
  let hpos : langOR.Formula (Fin (d * d + d * d)) :=
    orForallMany d (orImp (orVecNeZero x) (orLt orZero (orDotProduct x (orMatMulVec Qv x))))
  orExistsMany (d * d)
    (orAnd (orMatEq Q (orMatTranspose Q))
      (orAnd hpos (orMatEq (orMatMul (orMatMul (orMatTranspose D) Q) D) Q)))

/-- Soundness of `isRotationMatrixFormula`. -/
@[simp]
theorem realizeOR_isRotationMatrixFormula (d : ℕ) (v : Fin (d * d) → ℝ) :
    RealizeOR (isRotationMatrixFormula d) v ↔ IsRotationMatrix (unflattenMatrix v) := by
  rw [isRotationMatrix_iff_exists_posDef]
  simp only [isRotationMatrixFormula, realizeOR_orExistsMany, realizeOR_orAnd, realizeOR_orMatEq,
    realizeOR_orForallMany, realizeOR_orImp, realizeOR_orVecNeZero, realizeOR_orLt,
    realizeTermOR_orZero, realizeTermOR_orDotProduct, realizeVecTerm_orMatMulVec,
    realizeMatTerm_orMatTranspose, realizeMatTerm_orMatMul, realizeMatTerm_orMatVar_addLeft,
    realizeMatTerm_orMatVar_addRight, realizeVecTerm_orVecVar_addLeft]
  have hQv : ∀ (w : Fin (d * d) → ℝ) (x : Fin d → ℝ),
      realizeMatTerm (orMatVar (n := d + (d * d + d * d)) d d (by omega))
        (Fin.addCases x (Fin.addCases w v)) = unflattenMatrix w := by
    intro w x
    ext i j
    simp only [realizeMatTerm, orMatVar, realizeTermOR_orFreeVar, unflattenMatrix_apply]
    have h1 : (⟨d + (finProdFinEquiv (i, j)).val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (finProdFinEquiv (i, j)).isLt d) (by omega)⟩ :
          Fin (d + (d * d + d * d))) =
        Fin.natAdd d (Fin.castAdd (d * d) (finProdFinEquiv (i, j))) := rfl
    rw [h1, Fin.addCases_right, Fin.addCases_left]
  simp only [hQv]
  constructor
  · rintro ⟨w, hsym, hpos, hDQD⟩
    exact ⟨unflattenMatrix w, hsym, hpos, hDQD⟩
  · rintro ⟨Q, hsym, hpos, hDQD⟩
    refine ⟨flattenMatrix Q, ?_⟩
    simpa [unflattenMatrix_flattenMatrix] using ⟨hsym, hpos, hDQD⟩

/-- Computable `langOR` formula characterizing `IsScalingMatrix (unflattenMatrix v)`. -/
def isScalingMatrixFormula (d : ℕ) : langOR.Formula (Fin (d * d)) :=
  let r := orVecVar (n := d + d * d) d 0 (by omega)
  let hnonneg : langOR.Formula (Fin (d + d * d)) :=
    orAndList ((List.finRange d).map fun i ↦ orLe orZero (r i))
  let t : langOR.Term (Fin (1 + (d + d * d)) ⊕ Fin 0) := orFreeVar ⟨0, by omega⟩
  let rt := orVecVar (n := 1 + (d + d * d)) d 1 (by omega)
  let Ct := orMatVar (n := 1 + (d + d * d)) d (1 + d) (by omega)
  let hchar : langOR.Formula (Fin (d + d * d)) :=
    orForallMany 1
      (orEq (orMatDet (orMatSub (orMatSmul t (orMatOne d)) Ct))
        (orFinProdTerm d fun i ↦ orSub t (rt i)))
  orExistsMany d (orAnd hnonneg hchar)

/-- Soundness of `isScalingMatrixFormula`. -/
@[simp]
theorem realizeOR_isScalingMatrixFormula (d : ℕ) (v : Fin (d * d) → ℝ) :
    RealizeOR (isScalingMatrixFormula d) v ↔ IsScalingMatrix (unflattenMatrix v) := by
  rw [isScalingMatrix_iff_exists_charpoly_roots]
  simp only [isScalingMatrixFormula, realizeOR_orExistsMany, realizeOR_orAnd, realizeOR_orAndList,
    List.mem_map, List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff,
    realizeOR_orLe, realizeTermOR_orZero, realizeOR_orForallMany, realizeOR_orEq,
    realizeTermOR_orMatDet, realizeMatTerm_orMatSub, realizeMatTerm_orMatSmul,
    realizeMatTerm_orMatOne, realizeTermOR_orFinProdTerm, realizeTermOR_orSub,
    realizeTermOR_orFreeVar]
  have hr_eq : ∀ (r : Fin d → ℝ) (i : Fin d),
      RealizeTermOR (orVecVar (n := d + d * d) d 0 (by omega) i)
        (Sum.elim (Fin.addCases r v) default) = r i := by
    intro r i
    exact congrFun (realizeVecTerm_orVecVar_addLeft r v) i
  have hrt_eq : ∀ (r : Fin d → ℝ) (t : Fin 1 → ℝ) (i : Fin d),
      RealizeTermOR (orVecVar (n := 1 + (d + d * d)) d 1 (by omega) i)
        (Sum.elim (Fin.addCases t (Fin.addCases r v)) default) = r i := by
    intro r t i
    simp only [orVecVar, realizeTermOR_orFreeVar]
    have h1 : (⟨1 + i.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt 1) (by omega)⟩ :
        Fin (1 + (d + d * d))) = Fin.natAdd 1 (Fin.castAdd (d * d) i) := rfl
    rw [h1, Fin.addCases_right, Fin.addCases_left]
  have hCt_eq : ∀ (r : Fin d → ℝ) (t : Fin 1 → ℝ),
      realizeMatTerm (orMatVar (n := 1 + (d + d * d)) d (1 + d) (by omega))
        (Fin.addCases t (Fin.addCases r v)) = unflattenMatrix v := by
    intro r t
    ext i j
    simp only [realizeMatTerm, orMatVar, realizeTermOR_orFreeVar, unflattenMatrix_apply]
    have h1 : (⟨1 + d + (finProdFinEquiv (i, j)).val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (finProdFinEquiv (i, j)).isLt (1 + d)) (by omega)⟩ :
          Fin (1 + (d + d * d))) =
        Fin.natAdd 1 (Fin.natAdd d (finProdFinEquiv (i, j))) := by
      ext; simp [Nat.add_assoc]
    rw [h1, Fin.addCases_right, Fin.addCases_right]
  have ht0 : ∀ (r : Fin d → ℝ) (t : Fin 1 → ℝ),
      Fin.addCases t (Fin.addCases r v) ⟨0, by omega⟩ = t 0 := by
    intro r t
    have h1 : (⟨0, by omega⟩ : Fin (1 + (d + d * d))) = Fin.castAdd (d + d * d) 0 := rfl
    rw [h1, Fin.addCases_left]
  simp only [hr_eq, hrt_eq, hCt_eq, ht0]
  constructor
  · rintro ⟨r, hr, hdet⟩
    exact ⟨r, hr, fun s ↦ hdet (fun _ ↦ s)⟩
  · rintro ⟨r, hr, hdet⟩
    exact ⟨r, hr, fun t ↦ hdet (t 0)⟩

/-- Computable `langOR` formula characterizing `IsCanonicalDecomposition M C D` on variables
`(C, D, M) ∈ ℝ^{d²} × ℝ^{d²} × ℝ^{d²}`. -/
def isCanonicalDecompFormula (d : ℕ) : langOR.Formula (Fin (d * d + (d * d + d * d))) :=
  let N := d * d + (d * d + d * d)
  let embC : Fin (d * d) → Fin N := fun k ↦ ⟨k.val, by omega⟩
  let embD : Fin (d * d) → Fin N := fun k ↦ ⟨d * d + k.val, by omega⟩
  let C := orMatVar (n := N) d 0 (by omega)
  let D := orMatVar (n := N) d (d * d) (by omega)
  let M := orMatVar (n := N) d (d * d + d * d) (by omega)
  let xv := orVecVar (n := d + N) d 0 (by omega)
  let Dv := orMatVar (n := d + N) d (d + d * d) (by omega)
  let Mv := orMatVar (n := d + N) d (d + (d * d + d * d)) (by omega)
  let hcanon : langOR.Formula (Fin N) :=
    orForallMany d
      (orImp (orVecEq (orMatMulVec (orMatPow Mv d) xv) (fun _ ↦ orZero))
        (orVecEq (orMatMulVec Dv xv) xv))
  orAnd (orRelabel embC (isScalingMatrixFormula d))
    (orAnd (orRelabel embD (isRotationMatrixFormula d))
      (orAnd (orMatEq M (orMatMul C D))
        (orAnd (orMatEq (orMatMul C D) (orMatMul D C)) hcanon)))

/-- Soundness of `isCanonicalDecompFormula`. -/
@[simp]
theorem realizeOR_isCanonicalDecompFormula (d : ℕ) (vC vD vM : Fin (d * d) → ℝ) :
    RealizeOR (isCanonicalDecompFormula d) (Fin.addCases vC (Fin.addCases vD vM)) ↔
      IsCanonicalDecomposition (unflattenMatrix vM) (unflattenMatrix vC) (unflattenMatrix vD) := by
  let N := d * d + (d * d + d * d)
  let v : Fin N → ℝ := Fin.addCases vC (Fin.addCases vD vM)
  have hvC : v ∘ (fun k : Fin (d * d) ↦ (⟨k.val, by omega⟩ : Fin N)) = vC := by
    ext k
    have h1 : (⟨k.val, by omega⟩ : Fin N) = Fin.castAdd (d * d + d * d) k := rfl
    simp only [Function.comp_apply, v, h1, Fin.addCases_left]
  have hvD : v ∘ (fun k : Fin (d * d) ↦ (⟨d * d + k.val, by omega⟩ : Fin N)) = vD := by
    ext k
    have h1 : (⟨d * d + k.val, by omega⟩ : Fin N) =
        Fin.natAdd (d * d) (Fin.castAdd (d * d) k) := rfl
    simp only [Function.comp_apply, v, h1, Fin.addCases_right, Fin.addCases_left]
  have hMC : realizeMatTerm (orMatVar (n := N) d 0 (by omega)) v = unflattenMatrix vC :=
    realizeMatTerm_orMatVar_addLeft vC (Fin.addCases vD vM)
  have hMD : realizeMatTerm (orMatVar (n := N) d (d * d) (by omega)) v = unflattenMatrix vD := by
    ext i j
    simp only [realizeMatTerm, orMatVar, realizeTermOR_orFreeVar, v, unflattenMatrix_apply]
    have h1 : (⟨d * d + (finProdFinEquiv (i, j)).val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (finProdFinEquiv (i, j)).isLt (d * d)) (by omega)⟩ :
          Fin N) = Fin.natAdd (d * d) (Fin.castAdd (d * d) (finProdFinEquiv (i, j))) := rfl
    rw [h1, Fin.addCases_right, Fin.addCases_left]
  have hMM : realizeMatTerm (orMatVar (n := N) d (d * d + d * d) (by omega)) v =
      unflattenMatrix vM := by
    ext i j
    simp only [realizeMatTerm, orMatVar, realizeTermOR_orFreeVar, v, unflattenMatrix_apply]
    have h1 : (⟨d * d + d * d + (finProdFinEquiv (i, j)).val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (finProdFinEquiv (i, j)).isLt (d * d + d * d))
          (by omega)⟩ : Fin N) =
        Fin.natAdd (d * d) (Fin.natAdd (d * d) (finProdFinEquiv (i, j))) := by
      ext; dsimp; omega
    rw [h1, Fin.addCases_right, Fin.addCases_right]
  have hDv : ∀ x : Fin d → ℝ,
      realizeMatTerm (orMatVar (n := d + N) d (d + d * d) (by omega)) (Fin.addCases x v) =
        unflattenMatrix vD := by
    intro x
    ext i j
    simp only [realizeMatTerm, orMatVar, realizeTermOR_orFreeVar, v, unflattenMatrix_apply]
    have h1 : (⟨d + d * d + (finProdFinEquiv (i, j)).val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (finProdFinEquiv (i, j)).isLt (d + d * d))
          (by omega)⟩ : Fin (d + N)) =
        Fin.natAdd d (Fin.natAdd (d * d) (Fin.castAdd (d * d) (finProdFinEquiv (i, j)))) := by
      ext; dsimp; omega
    rw [h1, Fin.addCases_right, Fin.addCases_right, Fin.addCases_left]
  have hMv : ∀ x : Fin d → ℝ,
      realizeMatTerm (orMatVar (n := d + N) d (d + (d * d + d * d)) (by omega)) (Fin.addCases x v) =
        unflattenMatrix vM := by
    intro x
    ext i j
    simp only [realizeMatTerm, orMatVar, realizeTermOR_orFreeVar, v, unflattenMatrix_apply]
    have h1 : (⟨d + (d * d + d * d) + (finProdFinEquiv (i, j)).val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (finProdFinEquiv (i, j)).isLt
          (d + (d * d + d * d))) (by omega)⟩ : Fin (d + N)) =
        Fin.natAdd d (Fin.natAdd (d * d) (Fin.natAdd (d * d) (finProdFinEquiv (i, j)))) := by
      ext; dsimp; omega
    rw [h1, Fin.addCases_right, Fin.addCases_right, Fin.addCases_right]
  have hzero : ∀ (x : Fin d → ℝ),
      realizeVecTerm (fun _ : Fin d ↦ (orZero : langOR.Term (Fin (d + N) ⊕ Fin 0)))
        (Fin.addCases x v) = 0 := by
    intro x; ext i; simp [realizeVecTerm]
  change RealizeOR (isCanonicalDecompFormula d) v ↔ _
  simp only [isCanonicalDecompFormula, realizeOR_orAnd, realizeOR_orRelabel,
    realizeOR_isScalingMatrixFormula, realizeOR_isRotationMatrixFormula, realizeOR_orMatEq,
    realizeOR_orForallMany, realizeOR_orImp, realizeOR_orVecEq, realizeVecTerm_orMatMulVec,
    realizeMatTerm_orMatPow, realizeMatTerm_orMatMul, realizeVecTerm_orVecVar_addLeft,
    hvC, hvD, hMC, hMD, hMM]
  have hker : (∀ x : Fin d → ℝ,
      (realizeMatTerm (orMatVar (n := d + N) d (d + (d * d + d * d)) (by omega))
        (Fin.addCases x v)) ^ d *ᵥ x =
        realizeVecTerm (fun _ : Fin d ↦ (orZero : langOR.Term (Fin (d + N) ⊕ Fin 0)))
          (Fin.addCases x v) →
      (realizeMatTerm (orMatVar (n := d + N) d (d + d * d) (by omega)) (Fin.addCases x v)) *ᵥ x =
        x) ↔
      ∀ x : Fin d → ℝ, (unflattenMatrix vM ^ d) *ᵥ x = 0 → unflattenMatrix vD *ᵥ x = x :=
    forall_congr' fun x ↦ by rw [hMv x, hDv x, hzero x]
  rw [hker]
  exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨⟨h1, h2, h3, h4⟩, h5⟩,
    fun ⟨⟨h1, h2, h3, h4⟩, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-! ### Matrix representation bundling, real-algebraicity, and computable decomposition -/

/-- Bundle entrywise matrix representations `φ : Fin d → Fin d → langOR.Formula (Fin 1)` into a
single `langOR.Formula (Fin (d * d))` characterizing `flattenMatrix M`. -/
def bundleMatrixFormula {d : ℕ} (φ : Fin d → Fin d → langOR.Formula (Fin 1)) :
    langOR.Formula (Fin (d * d)) :=
  orAndList ((List.finRange (d * d)).map fun k ↦
    let ij := finProdFinEquiv.symm k
    orRelabel (fun _ : Fin 1 ↦ k) (φ ij.1 ij.2))

/-- Soundness of `bundleMatrixFormula`. -/
theorem realizeOR_bundleMatrixFormula {d : ℕ} {φ : Fin d → Fin d → langOR.Formula (Fin 1)}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : RepresentsMatrix φ M) (v : Fin (d * d) → ℝ) :
    RealizeOR (bundleMatrixFormula φ) v ↔ v = flattenMatrix M := by
  simp only [bundleMatrixFormula, realizeOR_orAndList, List.mem_map, List.mem_finRange, true_and,
    forall_exists_index, forall_apply_eq_imp_iff, realizeOR_orRelabel]
  constructor
  · intro h
    ext k
    have hk := h k
    have hrep := (hM (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 (v ∘ fun _ : Fin 1 ↦ k))
    exact hrep.mp hk
  · intro hv k
    subst hv
    exact (hM (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
      (flattenMatrix M ∘ fun _ : Fin 1 ↦ k)).mpr rfl

/-- Project a single `langOR.Formula (Fin (d * d))` defining a unique matrix `A` to entrywise
`langOR.Formula (Fin 1)` representations of `A i j`. -/
def projectMatrixFormula {d : ℕ} (ψ : langOR.Formula (Fin (d * d))) :
    Fin d → Fin d → langOR.Formula (Fin 1) :=
  fun i j ↦
    let k0 : Fin (d * d) := finProdFinEquiv (i, j)
    orExistsMany (d * d)
      (orAnd (orRelabel (Fin.castAdd 1) ψ)
        (orEq (orFreeVar (Fin.castAdd 1 k0)) (orFreeVar (Fin.natAdd (d * d) 0))))

/-- Soundness of `projectMatrixFormula`. -/
theorem representsMatrix_projectMatrixFormula {d : ℕ} {ψ : langOR.Formula (Fin (d * d))}
    {A : Matrix (Fin d) (Fin d) ℝ} (hψ : ∀ v, RealizeOR ψ v ↔ v = flattenMatrix A) :
    RepresentsMatrix (projectMatrixFormula ψ) A := by
  intro i j x
  let k0 : Fin (d * d) := finProdFinEquiv (i, j)
  simp only [projectMatrixFormula, realizeOR_orExistsMany, realizeOR_orAnd, realizeOR_orRelabel,
    realizeOR_orEq, realizeTermOR_orFreeVar, Fin.addCases_left, Fin.addCases_right]
  constructor
  · rintro ⟨w, hw, heq⟩
    have hcomp : Fin.addCases w x ∘ Fin.castAdd 1 = w := by
      ext m; simp [Function.comp_apply, Fin.addCases_left]
    rw [hcomp, hψ] at hw
    rw [hw] at heq
    have hk0 : flattenMatrix A k0 = A i j := flattenMatrix_finProdFinEquiv A i j
    rw [hk0] at heq
    exact heq.symm
  · intro hx
    refine ⟨flattenMatrix A, ?_, ?_⟩
    · have hcomp : Fin.addCases (flattenMatrix A) x ∘ Fin.castAdd 1 = flattenMatrix A := by
        ext m; simp [Function.comp_apply, Fin.addCases_left]
      rw [hcomp, hψ]
    · rw [hx]; exact flattenMatrix_finProdFinEquiv A i j

/-- Every matrix uniquely represented by entrywise `langOR` formulas has real algebraic entries. -/
theorem isRealAlgMatrix_of_representsMatrix {d : ℕ} {φ : Fin d → Fin d → langOR.Formula (Fin 1)}
    {A : Matrix (Fin d) (Fin d) ℝ} (hφ : RepresentsMatrix φ A) : IsRealAlgMatrix A :=
  fun i j ↦ isAlgebraic_of_representsRealAlg (hφ i j)

/-- Computable extraction of entrywise `langOR` formulas `(φC, φD)` representing the canonical
scaling and rotation factors `(C, D)` of the matrix represented by `φM`. -/
def computeDecomposition {d : ℕ} (φM : Fin d → Fin d → langOR.Formula (Fin 1)) :
    (Fin d → Fin d → langOR.Formula (Fin 1)) × (Fin d → Fin d → langOR.Formula (Fin 1)) :=
  let ψM := bundleMatrixFormula φM
  let N := (d * d + d * d) + d * d
  let permC : Fin (d * d + (d * d + d * d)) → Fin N := fun k ↦
    if hk : k.val < d * d then ⟨(d * d + d * d) + k.val, by omega⟩
    else ⟨k.val - d * d, by omega⟩
  let embM : Fin (d * d) → Fin N := fun k ↦ ⟨d * d + k.val, by omega⟩
  let ψC : langOR.Formula (Fin (d * d)) :=
    orExistsMany (d * d + d * d)
      (orAnd (orRelabel embM ψM) (orRelabel permC (isCanonicalDecompFormula d)))
  let permD : Fin (d * d + (d * d + d * d)) → Fin N := fun k ↦
    if hk1 : k.val < d * d then ⟨k.val, by omega⟩
    else if hk2 : k.val < d * d + d * d then ⟨(d * d + d * d) + (k.val - d * d), by omega⟩
    else ⟨k.val - d * d, by omega⟩
  let ψD : langOR.Formula (Fin (d * d)) :=
    orExistsMany (d * d + d * d)
      (orAnd (orRelabel embM ψM) (orRelabel permD (isCanonicalDecompFormula d)))
  (projectMatrixFormula ψC, projectMatrixFormula ψD)

/-- **Section 3 Lemma (L386)**: Given a `langOR` representation `φM` of `M`,
`computeDecomposition φM` computably produces `langOR` representations of the unique canonical
scaling–rotation decomposition `(C, D)` of `M`, and both `C` and `D` have real algebraic entries. -/
theorem computeDecomposition_spec {d : ℕ} {φM : Fin d → Fin d → langOR.Formula (Fin 1)}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : RepresentsMatrix φM M) :
    ∃ C D : Matrix (Fin d) (Fin d) ℝ,
      IsCanonicalDecomposition M C D ∧
      RepresentsMatrix (computeDecomposition φM).1 C ∧
      RepresentsMatrix (computeDecomposition φM).2 D ∧
      IsRealAlgMatrix C ∧ IsRealAlgMatrix D := by
  obtain ⟨C, D, hCD⟩ := exists_canonicalDecomposition M
  have hψM : ∀ v, RealizeOR (bundleMatrixFormula φM) v ↔ v = flattenMatrix M :=
    realizeOR_bundleMatrixFormula hM
  let N := (d * d + d * d) + d * d
  let permC : Fin (d * d + (d * d + d * d)) → Fin N := fun k ↦
    if hk : k.val < d * d then ⟨(d * d + d * d) + k.val, by omega⟩
    else ⟨k.val - d * d, by omega⟩
  let embM : Fin (d * d) → Fin N := fun k ↦ ⟨d * d + k.val, by omega⟩
  let ψC : langOR.Formula (Fin (d * d)) :=
    orExistsMany (d * d + d * d)
      (orAnd (orRelabel embM (bundleMatrixFormula φM))
        (orRelabel permC (isCanonicalDecompFormula d)))
  let permD : Fin (d * d + (d * d + d * d)) → Fin N := fun k ↦
    if hk1 : k.val < d * d then ⟨k.val, by omega⟩
    else if hk2 : k.val < d * d + d * d then ⟨(d * d + d * d) + (k.val - d * d), by omega⟩
    else ⟨k.val - d * d, by omega⟩
  let ψD : langOR.Formula (Fin (d * d)) :=
    orExistsMany (d * d + d * d)
      (orAnd (orRelabel embM (bundleMatrixFormula φM))
        (orRelabel permD (isCanonicalDecompFormula d)))
  have hψC : ∀ vC, RealizeOR ψC vC ↔ vC = flattenMatrix C := by
    intro vC
    simp only [ψC, realizeOR_orExistsMany, realizeOR_orAnd, realizeOR_orRelabel]
    constructor
    · rintro ⟨wDM, hwM, hwDecomp⟩
      let wD : Fin (d * d) → ℝ := fun k ↦ wDM (Fin.castAdd (d * d) k)
      let wM : Fin (d * d) → ℝ := fun k ↦ wDM (Fin.natAdd (d * d) k)
      have hM_arg : Fin.addCases wDM vC ∘ embM = wM := by
        ext k
        have h1 : embM k = Fin.castAdd (d * d) (Fin.natAdd (d * d) k) := rfl
        simp only [Function.comp_apply, h1, Fin.addCases_left, wM]
      rw [hM_arg, hψM] at hwM
      have harg : Fin.addCases wDM vC ∘ permC = Fin.addCases vC (Fin.addCases wD wM) := by
        ext k
        simp only [Function.comp_apply, permC]
        by_cases hk1 : k.val < d * d
        · simp only [hk1, ↓reduceDIte]
          have hL : (⟨d * d + d * d + k.val, by omega⟩ : Fin N) =
              Fin.natAdd (d * d + d * d) ⟨k.val, hk1⟩ := rfl
          have hR : k = Fin.castAdd (d * d + d * d) ⟨k.val, hk1⟩ := rfl
          rw [hL, Fin.addCases_right]
          conv_rhs => rw [hR]
          rw [Fin.addCases_left]
        · simp only [hk1, ↓reduceDIte]
          by_cases hk2 : k.val < d * d + d * d
          · have hL : (⟨k.val - d * d, by omega⟩ : Fin N) =
                Fin.castAdd (d * d) (Fin.castAdd (d * d) ⟨k.val - d * d, by omega⟩) := rfl
            have hR : k = Fin.natAdd (d * d) (Fin.castAdd (d * d) ⟨k.val - d * d, by omega⟩) := by
              ext; dsimp; omega
            rw [hL, Fin.addCases_left]
            conv_rhs => rw [hR]
            rw [Fin.addCases_right, Fin.addCases_left]
          · have hL : (⟨k.val - d * d, by omega⟩ : Fin N) =
                Fin.castAdd (d * d) (Fin.natAdd (d * d) ⟨k.val - (d * d + d * d), by omega⟩) := by
              ext; dsimp; omega
            have hR : k = Fin.natAdd (d * d)
                (Fin.natAdd (d * d) ⟨k.val - (d * d + d * d), by omega⟩) := by
              ext; dsimp; omega
            rw [hL, Fin.addCases_left]
            conv_rhs => rw [hR]
            rw [Fin.addCases_right, Fin.addCases_right]
      rw [harg, realizeOR_isCanonicalDecompFormula, hwM, unflattenMatrix_flattenMatrix] at hwDecomp
      have huniq := isCanonicalDecomposition_unique hwDecomp hCD
      rw [← flattenMatrix_unflattenMatrix vC, huniq.1]
    · intro hvC
      subst hvC
      let wDM : Fin (d * d + d * d) → ℝ := Fin.addCases (flattenMatrix D) (flattenMatrix M)
      refine ⟨wDM, ?_, ?_⟩
      · have hM_arg : Fin.addCases wDM (flattenMatrix C) ∘ embM = flattenMatrix M := by
          ext k
          have h1 : embM k = Fin.castAdd (d * d) (Fin.natAdd (d * d) k) := rfl
          simp only [Function.comp_apply, h1, Fin.addCases_left, wDM, Fin.addCases_right]
        rw [hM_arg, hψM]
      · have harg : Fin.addCases wDM (flattenMatrix C) ∘ permC =
            Fin.addCases (flattenMatrix C) (Fin.addCases (flattenMatrix D) (flattenMatrix M)) := by
          ext k
          simp only [Function.comp_apply, permC]
          by_cases hk1 : k.val < d * d
          · simp only [hk1, ↓reduceDIte]
            have hL : (⟨d * d + d * d + k.val, by omega⟩ : Fin N) =
                Fin.natAdd (d * d + d * d) ⟨k.val, hk1⟩ := rfl
            have hR : k = Fin.castAdd (d * d + d * d) ⟨k.val, hk1⟩ := rfl
            rw [hL, Fin.addCases_right]
            conv_rhs => rw [hR]
            rw [Fin.addCases_left]
          · simp only [hk1, ↓reduceDIte]
            by_cases hk2 : k.val < d * d + d * d
            · have hL : (⟨k.val - d * d, by omega⟩ : Fin N) =
                  Fin.castAdd (d * d) (Fin.castAdd (d * d) ⟨k.val - d * d, by omega⟩) := rfl
              have hR : k = Fin.natAdd (d * d)
                  (Fin.castAdd (d * d) ⟨k.val - d * d, by omega⟩) := by
                ext; dsimp; omega
              rw [hL, Fin.addCases_left]
              dsimp only [wDM]
              rw [Fin.addCases_left]
              conv_rhs => rw [hR]
              rw [Fin.addCases_right, Fin.addCases_left]
            · have hL : (⟨k.val - d * d, by omega⟩ : Fin N) =
                  Fin.castAdd (d * d) (Fin.natAdd (d * d) ⟨k.val - (d * d + d * d), by omega⟩) := by
                ext; dsimp; omega
              have hR : k = Fin.natAdd (d * d)
                  (Fin.natAdd (d * d) ⟨k.val - (d * d + d * d), by omega⟩) := by
                ext; dsimp; omega
              rw [hL, Fin.addCases_left]
              dsimp only [wDM]
              rw [Fin.addCases_right]
              conv_rhs => rw [hR]
              rw [Fin.addCases_right, Fin.addCases_right]
        rw [harg, realizeOR_isCanonicalDecompFormula, unflattenMatrix_flattenMatrix,
          unflattenMatrix_flattenMatrix, unflattenMatrix_flattenMatrix]
        exact hCD
  have hψD : ∀ vD, RealizeOR ψD vD ↔ vD = flattenMatrix D := by
    intro vD
    simp only [ψD, realizeOR_orExistsMany, realizeOR_orAnd, realizeOR_orRelabel]
    constructor
    · rintro ⟨wCM, hwM, hwDecomp⟩
      let wC : Fin (d * d) → ℝ := fun k ↦ wCM (Fin.castAdd (d * d) k)
      let wM : Fin (d * d) → ℝ := fun k ↦ wCM (Fin.natAdd (d * d) k)
      have hM_arg : Fin.addCases wCM vD ∘ embM = wM := by
        ext k
        have h1 : embM k = Fin.castAdd (d * d) (Fin.natAdd (d * d) k) := rfl
        simp only [Function.comp_apply, h1, Fin.addCases_left, wM]
      rw [hM_arg, hψM] at hwM
      have harg : Fin.addCases wCM vD ∘ permD = Fin.addCases wC (Fin.addCases vD wM) := by
        ext k
        simp only [Function.comp_apply, permD]
        by_cases hk1 : k.val < d * d
        · simp only [hk1, ↓reduceDIte]
          have hL : (⟨k.val, by omega⟩ : Fin N) =
              Fin.castAdd (d * d) (Fin.castAdd (d * d) ⟨k.val, hk1⟩) := rfl
          have hR : k = Fin.castAdd (d * d + d * d) ⟨k.val, hk1⟩ := rfl
          rw [hL, Fin.addCases_left]
          conv_rhs => rw [hR]
          rw [Fin.addCases_left]
        · simp only [hk1, ↓reduceDIte]
          by_cases hk2 : k.val < d * d + d * d
          · simp only [hk2, ↓reduceDIte]
            have hL : (⟨d * d + d * d + (k.val - d * d), by omega⟩ : Fin N) =
                Fin.natAdd (d * d + d * d) ⟨k.val - d * d, by omega⟩ := rfl
            have hR : k = Fin.natAdd (d * d) (Fin.castAdd (d * d) ⟨k.val - d * d, by omega⟩) := by
              ext; dsimp; omega
            rw [hL, Fin.addCases_right]
            conv_rhs => rw [hR]
            rw [Fin.addCases_right, Fin.addCases_left]
          · simp only [hk2, ↓reduceDIte]
            have hL : (⟨k.val - d * d, by omega⟩ : Fin N) =
                Fin.castAdd (d * d) (Fin.natAdd (d * d) ⟨k.val - (d * d + d * d), by omega⟩) := by
              ext; dsimp; omega
            have hR : k = Fin.natAdd (d * d)
                (Fin.natAdd (d * d) ⟨k.val - (d * d + d * d), by omega⟩) := by
              ext; dsimp; omega
            rw [hL, Fin.addCases_left]
            conv_rhs => rw [hR]
            rw [Fin.addCases_right, Fin.addCases_right]
      rw [harg, realizeOR_isCanonicalDecompFormula, hwM, unflattenMatrix_flattenMatrix] at hwDecomp
      have huniq := isCanonicalDecomposition_unique hwDecomp hCD
      rw [← flattenMatrix_unflattenMatrix vD, huniq.2]
    · intro hvD
      subst hvD
      let wCM : Fin (d * d + d * d) → ℝ := Fin.addCases (flattenMatrix C) (flattenMatrix M)
      refine ⟨wCM, ?_, ?_⟩
      · have hM_arg : Fin.addCases wCM (flattenMatrix D) ∘ embM = flattenMatrix M := by
          ext k
          have h1 : embM k = Fin.castAdd (d * d) (Fin.natAdd (d * d) k) := rfl
          simp only [Function.comp_apply, h1, Fin.addCases_left, wCM, Fin.addCases_right]
        rw [hM_arg, hψM]
      · have harg : Fin.addCases wCM (flattenMatrix D) ∘ permD =
            Fin.addCases (flattenMatrix C) (Fin.addCases (flattenMatrix D) (flattenMatrix M)) := by
          ext k
          simp only [Function.comp_apply, permD]
          by_cases hk1 : k.val < d * d
          · simp only [hk1, ↓reduceDIte]
            have hL : (⟨k.val, by omega⟩ : Fin N) =
                Fin.castAdd (d * d) (Fin.castAdd (d * d) ⟨k.val, hk1⟩) := rfl
            have hR : k = Fin.castAdd (d * d + d * d) ⟨k.val, hk1⟩ := rfl
            rw [hL, Fin.addCases_left]
            dsimp only [wCM]
            rw [Fin.addCases_left]
            conv_rhs => rw [hR]
            rw [Fin.addCases_left]
          · simp only [hk1, ↓reduceDIte]
            by_cases hk2 : k.val < d * d + d * d
            · simp only [hk2, ↓reduceDIte]
              have hL : (⟨d * d + d * d + (k.val - d * d), by omega⟩ : Fin N) =
                  Fin.natAdd (d * d + d * d) ⟨k.val - d * d, by omega⟩ := rfl
              have hR : k = Fin.natAdd (d * d)
                  (Fin.castAdd (d * d) ⟨k.val - d * d, by omega⟩) := by
                ext; dsimp; omega
              rw [hL, Fin.addCases_right]
              conv_rhs => rw [hR]
              rw [Fin.addCases_right, Fin.addCases_left]
            · simp only [hk2, ↓reduceDIte]
              have hL : (⟨k.val - d * d, by omega⟩ : Fin N) =
                  Fin.castAdd (d * d) (Fin.natAdd (d * d) ⟨k.val - (d * d + d * d), by omega⟩) := by
                ext; dsimp; omega
              have hR : k = Fin.natAdd (d * d)
                  (Fin.natAdd (d * d) ⟨k.val - (d * d + d * d), by omega⟩) := by
                ext; dsimp; omega
              rw [hL, Fin.addCases_left]
              dsimp only [wCM]
              rw [Fin.addCases_right]
              conv_rhs => rw [hR]
              rw [Fin.addCases_right, Fin.addCases_right]
        rw [harg, realizeOR_isCanonicalDecompFormula, unflattenMatrix_flattenMatrix,
          unflattenMatrix_flattenMatrix, unflattenMatrix_flattenMatrix]
        exact hCD
  have hrepC : RepresentsMatrix (computeDecomposition φM).1 C :=
    representsMatrix_projectMatrixFormula hψC
  have hrepD : RepresentsMatrix (computeDecomposition φM).2 D :=
    representsMatrix_projectMatrixFormula hψD
  exact ⟨C, D, hCD, hrepC, hrepD, isRealAlgMatrix_of_representsMatrix hrepC,
    isRealAlgMatrix_of_representsMatrix hrepD⟩

end

end Papers.arxiv_2410_13053
