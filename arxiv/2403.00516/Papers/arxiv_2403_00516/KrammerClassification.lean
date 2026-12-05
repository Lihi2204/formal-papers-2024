module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valeriy G. Bardakov, Nafaa Chbili, Tatyana
   A. Kozlovskaya, "Extensions of braid group representations to the monoid of singular braids",
   arXiv:2403.00516, https://arxiv.org/abs/2403.00516v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Papers.arxiv_2403_00516.KrammerExtension
public import Papers.arxiv_2403_00516.KrammerRep
public import Papers.arxiv_2403_00516.SingularBraid

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three-Parameter Classification and Counterexamples for LKB Singular Extensions

This module formalizes the uniqueness disproof and sharp three-parameter classification of matrix
extensions of the Lawrence–Krammer–Bigelow (LKB) representation from Section 3 of
Valeriy G. Bardakov, Nafaa Chbili, and Tatyana A. Kozlovskaya, *Extensions of braid group
representations to the monoid of singular braids* (`arXiv:2403.00516v1`), in Lean with standard
axioms:

1. **Two-parameter uniqueness counterexamples (`n = 3, 4`)**: for algebraically independent
   transcendental complex parameters `t, q : ℂ` over `ℚ`, the inverse-crossing extension
   `lkbSingularExtThreeParam qU tU 0 1 0` (mapping `τ_i ↦ φ_{LKB}(σ_i)⁻¹`) extends `lkbRep`,
   promotes to `SingularBraidGroup n`, and lies outside the two-parameter family
   `lkbSingularExt qU tU u v` (`exists_lkb_extension_not_two_param_three`,
   `exists_lkb_extension_not_two_param_four`).
2. **Sharp three-parameter classification (`n = 3, 4`)**: over any field `K`, every matrix extension
   of `lkbRep` to `SM_3` (when `1, -q, t q^2` are pairwise distinct) or `SM_4` (when additionally
   `q ≠ 1` and `t q^3 ≠ -1`) belongs to the three-parameter family
   `lkbSingularExtThreeParam q t a b c` (`lkb_extension_iff_three_param_three`,
   `lkb_extension_iff_three_param_four`, `lkb_extension_iff_three_param_complex`).
3. **Reducibility-hyperbola sharpness witness (`t q^3 = -1`)**: at `q = 2, t = -1 / 8` over `ℚ`,
   all four eigenvalue inequalities hold while `t q^3 = -1`, and a rank-one singular extension
   exists outside `lkbSingularExtThreeParam`
   (`exists_lkb_extension_not_three_param_four_at_reducibility_locus`).

## Main declarations

- `Papers.arxiv_2403_00516.SingularBraidMonoid.ext_of_isBraidRepExtension_of_tau`:
  two extensions of a braid representation agree once they agree on one singular generator `τ_{i₀}`.
- `Papers.arxiv_2403_00516.not_two_param_of_algebraicIndependent_three`,
  `Papers.arxiv_2403_00516.exists_lkb_extension_not_two_param_three`,
  `Papers.arxiv_2403_00516.not_two_param_of_algebraicIndependent_four`,
  `Papers.arxiv_2403_00516.exists_lkb_extension_not_two_param_four`:
  unconditional complex counterexamples showing `lkbSingularExt` omits invertible extensions.
- `Papers.arxiv_2403_00516.lkb_extension_iff_three_param_three`,
  `Papers.arxiv_2403_00516.lkb_extension_iff_three_param_four`,
  `Papers.arxiv_2403_00516.lkb_extension_iff_three_param_complex`:
  sharp repaired three-parameter classification theorems for `SM_3` and `SM_4`.
- `Papers.arxiv_2403_00516.exists_lkb_extension_not_three_param_four_at_reducibility_locus`:
  rank-one witness showing necessity of `t q^3 ≠ -1` for `n = 4`.

## Source correspondence

- `LBKR17.tex` (`arXiv:2403.00516v1`):
  - Section 3, Theorem 3.2 (, lines 367–434): uniqueness proof method via simultaneous
    diagonalization of `S_0, S_2` and conjugation by `P = S_1 S_0^2 S_1`, repaired to the
    three-parameter family `lkbSingularExtThreeParam`.

## Formalization Notes

1. **Theorem 3.2 (, `LBKR17.tex` lines 367–381, `arXiv:2403.00516v1`)**: The uniqueness
   sentence states that for `n = 3, 4` any extension of `φ_{LKB}` to `SM_n` has the two-parameter
   form `u φ_{LKB}(σ_i) + v I`. Because `φ_{LKB}(σ_i)` has cubic minimal polynomial, the
   inverse-crossing map `Φ(τ_i) = φ_{LKB}(σ_i)⁻¹` (`lkbSingularExtThreeParam q t 0 1 0`) is a valid
   invertible extension outside `u φ_{LKB}(σ_i) + v I` (`exists_lkb_extension_not_two_param_three`,
   `exists_lkb_extension_not_two_param_four`), and the sharp classification is the three-parameter
   family `a φ_{LKB}(σ_i) + b φ_{LKB}(σ_i)⁻¹ + c I` (`lkb_extension_iff_three_param_three`,
   `lkb_extension_iff_three_param_four`, `lkb_extension_iff_three_param_complex`).
-/

@[expose] public section

open Matrix TauCeti.BraidGroup

namespace Papers.arxiv_2403_00516

/-! ### Uniqueness Counterexamples and Sharp Three-Parameter Classification (`n = 3, 4`) -/

section UniquenessAndClassification

/-- Two extensions of the same braid representation `φ` to `SingularBraidMonoid n` are equal as
soon as they agree on a single singular generator `tau i₀`. -/
theorem SingularBraidMonoid.ext_of_isBraidRepExtension_of_tau {n : ℕ} {M : Type*} [Monoid M]
    {φ : TauCeti.BraidGroup n →* Mˣ} {Φ Ψ : SingularBraidMonoid n →* M}
    (hΦ : IsBraidRepExtension φ Φ) (hΨ : IsBraidRepExtension φ Ψ) (i₀ : Fin (n - 1))
    (htau : Φ (SingularBraidMonoid.tau i₀) = Ψ (SingularBraidMonoid.tau i₀)) :
    Φ = Ψ := by
  refine SingularBraidMonoid.hom_ext (fun i ↦ (hΦ.map_sigma i).trans (hΨ.map_sigma i).symm) ?_
  intro j
  obtain ⟨b, hb⟩ := SingularBraidMonoid.exists_braid_conj_tau i₀ j
  calc
    Φ (SingularBraidMonoid.tau j) =
        Φ (SingularBraidMonoid.ofBraid b) * Φ (SingularBraidMonoid.tau i₀) *
          Φ (SingularBraidMonoid.ofBraid b⁻¹) := by rw [← hb, map_mul, map_mul]
    _ = Ψ (SingularBraidMonoid.ofBraid b) * Ψ (SingularBraidMonoid.tau i₀) *
          Ψ (SingularBraidMonoid.ofBraid b⁻¹) := by
      rw [hΦ.map_ofBraid, hΨ.map_ofBraid, htau, hΦ.map_ofBraid, hΨ.map_ofBraid]
    _ = Ψ (SingularBraidMonoid.tau j) := by rw [← map_mul, ← map_mul, hb]

private lemma isUnit_det_lkbSingularExtThreeParam_inv {R : Type*} [CommRing R] (q t : Rˣ)
    {n : ℕ} (i : Fin (n - 1)) :
    IsUnit ((lkbSingularExtThreeParam q t (n := n) (0 : R) 1 0
      (SingularBraidMonoid.tau i)).det) := by
  have hmul : (lkbMatrix (q : R) (t : R) i).det * (lkbInvMatrix q t i).det = 1 := by
    rw [← Matrix.det_mul, lkbMatrix_mul_lkbInvMatrix, Matrix.det_one]
  have htau : lkbSingularExtThreeParam q t (n := n) (0 : R) 1 0 (SingularBraidMonoid.tau i) =
      lkbInvMatrix q t i := by simp
  rw [htau]
  have hu : (lkbInvMatrix q t i).det * (lkbMatrix (q : R) (t : R) i).det = 1 := by
    rw [mul_comm, hmul]
  exact ⟨⟨(lkbInvMatrix q t i).det, (lkbMatrix (q : R) (t : R) i).det, hu, hmul⟩, rfl⟩

private lemma eq_zero_of_inv_eq_two_param_eqns {R : Type*} [CommRing R] {q t u v : R}
    (h1 : u * (1 - q) + v = 0) (h2 : u * q = 1)
    (h3 : u * (t * q ^ 2) ^ 2 + v * (t * q ^ 2) = 1) :
    (t * q ^ 2 - 1) * (t * q ^ 2 + q) = 0 := by
  have hid : (t * q ^ 2 - 1) * (t * q ^ 2 + q) =
      q * (u * (t * q ^ 2) ^ 2 + v * (t * q ^ 2) - 1) +
        (t ^ 2 * q ^ 4 - t * q ^ 2 + t * q ^ 3) * (1 - u * q) -
        t * q ^ 3 * (u * (1 - q) + v) := by ring
  rw [h3, sub_self, mul_zero, h2, sub_self, mul_zero, h1, mul_zero] at hid
  simpa using hid

/-- For any `t, q : ℂ` algebraically independent over `ℚ`, the inverse-crossing extension
`lkbSingularExtThreeParam qU tU 0 1 0` on `3` strands extends `lkbRep qU tU`, maps every `tau i`
to an invertible matrix (promoting to `SingularBraidGroup 3`), and is not of the two-parameter
form `lkbSingularExt qU tU u v`. -/
theorem not_two_param_of_algebraicIndependent_three {t q : ℂ}
    (hind : AlgebraicIndependent ℚ ![t, q]) :
    let qU := Units.mk0 q (ne_zero_right_of_algebraicIndependent hind)
    let tU := Units.mk0 t (ne_zero_left_of_algebraicIndependent hind)
    let Φ := lkbSingularExtThreeParam qU tU (n := 3) 0 1 0
    IsBraidRepExtension (lkbRep qU tU) Φ ∧
      (∀ i : Fin 2, IsUnit ((Φ (SingularBraidMonoid.tau i)).det)) ∧
      ¬ ∃ u v : ℂ, Φ = lkbSingularExt qU tU u v := by
  intro qU tU Φ
  refine ⟨isBraidRepExtension_lkbSingularExtThreeParam qU tU 0 1 0,
    isUnit_det_lkbSingularExtThreeParam_inv qU tU (n := 3), ?_⟩
  rintro ⟨u, v, huv⟩
  have htau : lkbInvMatrix qU tU (n := 3) (0 : Fin 2) = u • lkbMatrix q t 0 + v • 1 := by
    simpa [Φ, qU, tU] using DFunLike.congr_fun huv (SingularBraidMonoid.tau 0)
  have hmul : (1 : Matrix (Fin 3) (Fin 3) ℂ) =
      u • (lkbMatrixThree q t 0 * lkbMatrixThree q t 0) + v • lkbMatrixThree q t 0 := by
    have hm' := congrArg (fun M ↦ M * lkbMatrix (qU : ℂ) (tU : ℂ) (0 : Fin 2)) htau
    rw [lkbInvMatrix_mul_lkbMatrix, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul] at hm'
    have hr := congrArg (Matrix.reindexRingEquiv ℂ strandPairThreeEquiv.symm) hm'
    ext a b; simpa [qU, tU, lkbMatrixThree_def, Matrix.mul_apply, Matrix.one_apply,
      strandPairThreeEquiv.injective.eq_iff] using congrArg (fun M ↦ M a b) hr
  have he00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 0) hmul
  have he21 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 2 1) hmul
  have he22 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 2 2) hmul
  rw [lkbMatrixThree_zero] at he00 he21 he22
  simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 1),
    Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul] at he00 he21 he22
  have hzero := eq_zero_of_inv_eq_two_param_eqns (q := q) (t := t) (u := u) (v := v)
    (by linear_combination -he21) (by linear_combination -he22) (by linear_combination -he00)
  rcases mul_eq_zero.mp hzero with htq1 | htqq
  · exact one_ne_mul_sq_of_algebraicIndependent hind (by linear_combination -htq1)
  · exact neg_ne_mul_sq_of_algebraicIndependent hind (by linear_combination -htqq)

/-- Unconditional complex counterexample for `n = 3`: there exist algebraically independent
transcendental parameters `t, q : ℂ` and an invertible representation extension `Φ` of `φ_{LKB}` to
`SM_3` that does not belong to the two-parameter family `Φ^{u,v}_{LKB}`. -/
theorem exists_lkb_extension_not_two_param_three :
    ∃ (t q : ℂ) (ht : t ≠ 0) (hq : q ≠ 0)
      (Φ : SingularBraidMonoid 3 →* Matrix (StrandPair 3) (StrandPair 3) ℂ),
      Transcendental ℚ t ∧ Transcendental ℚ q ∧ AlgebraicIndependent ℚ ![t, q] ∧
        IsBraidRepExtension (lkbRep (Units.mk0 q hq) (Units.mk0 t ht)) Φ ∧
        (∀ i : Fin 2, IsUnit ((Φ (SingularBraidMonoid.tau i)).det)) ∧
        ¬ ∃ u v : ℂ, Φ = lkbSingularExt (Units.mk0 q hq) (Units.mk0 t ht) u v := by
  obtain ⟨t, q, hind⟩ := exists_algebraicIndependent_complex
  obtain ⟨hext, hdet, hnot⟩ := not_two_param_of_algebraicIndependent_three hind
  exact ⟨t, q, ne_zero_left_of_algebraicIndependent hind,
    ne_zero_right_of_algebraicIndependent hind, _,
    transcendental_left_of_algebraicIndependent hind,
    transcendental_right_of_algebraicIndependent hind, hind, hext, hdet, hnot⟩

/-- For any `t, q : ℂ` algebraically independent over `ℚ`, the inverse-crossing extension
`lkbSingularExtThreeParam qU tU 0 1 0` on `4` strands extends `lkbRep qU tU`, maps every `tau i`
to an invertible matrix (promoting to `SingularBraidGroup 4`), and is not of the two-parameter
form `lkbSingularExt qU tU u v`. -/
theorem not_two_param_of_algebraicIndependent_four {t q : ℂ}
    (hind : AlgebraicIndependent ℚ ![t, q]) :
    let qU := Units.mk0 q (ne_zero_right_of_algebraicIndependent hind)
    let tU := Units.mk0 t (ne_zero_left_of_algebraicIndependent hind)
    let Φ := lkbSingularExtThreeParam qU tU (n := 4) 0 1 0
    IsBraidRepExtension (lkbRep qU tU) Φ ∧
      (∀ i : Fin 3, IsUnit ((Φ (SingularBraidMonoid.tau i)).det)) ∧
      ¬ ∃ u v : ℂ, Φ = lkbSingularExt qU tU u v := by
  intro qU tU Φ
  refine ⟨isBraidRepExtension_lkbSingularExtThreeParam qU tU 0 1 0,
    isUnit_det_lkbSingularExtThreeParam_inv qU tU (n := 4), ?_⟩
  rintro ⟨u, v, huv⟩
  have htau : lkbInvMatrix qU tU (n := 4) (0 : Fin 3) = u • lkbMatrix q t 0 + v • 1 := by
    simpa [Φ, qU, tU] using DFunLike.congr_fun huv (SingularBraidMonoid.tau 0)
  have hmul : (1 : Matrix (Fin 6) (Fin 6) ℂ) =
      u • (lkbMatrixFour q t 0 * lkbMatrixFour q t 0) + v • lkbMatrixFour q t 0 := by
    have hm' := congrArg (fun M ↦ M * lkbMatrix (qU : ℂ) (tU : ℂ) (0 : Fin 3)) htau
    rw [lkbInvMatrix_mul_lkbMatrix, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul] at hm'
    have hr := congrArg (Matrix.reindexRingEquiv ℂ strandPairFourEquiv.symm) hm'
    ext a b; simpa [qU, tU, lkbMatrixFour_def, Matrix.mul_apply, Matrix.one_apply,
      strandPairFourEquiv.injective.eq_iff] using congrArg (fun M ↦ M a b) hr
  have he00 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ ↦ M 0 0) hmul
  have he31 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ ↦ M 3 1) hmul
  have he33 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ ↦ M 3 3) hmul
  rw [lkbMatrixFour_zero] at he00 he31 he33
  simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (3 : Fin 6) ≠ 1),
    Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_six, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul] at he00 he31 he33
  have hzero := eq_zero_of_inv_eq_two_param_eqns (q := q) (t := t) (u := u) (v := v)
    (by linear_combination -he31) (by linear_combination -he33) (by linear_combination -he00)
  rcases mul_eq_zero.mp hzero with htq1 | htqq
  · exact one_ne_mul_sq_of_algebraicIndependent hind (by linear_combination -htq1)
  · exact neg_ne_mul_sq_of_algebraicIndependent hind (by linear_combination -htqq)

/-- Unconditional complex counterexample for `n = 4`: there exist algebraically independent
transcendental parameters `t, q : ℂ` and an invertible representation extension `Φ` of `φ_{LKB}` to
`SM_4` that does not belong to the two-parameter family `Φ^{u,v}_{LKB}`. -/
theorem exists_lkb_extension_not_two_param_four :
    ∃ (t q : ℂ) (ht : t ≠ 0) (hq : q ≠ 0)
      (Φ : SingularBraidMonoid 4 →* Matrix (StrandPair 4) (StrandPair 4) ℂ),
      Transcendental ℚ t ∧ Transcendental ℚ q ∧ AlgebraicIndependent ℚ ![t, q] ∧
        IsBraidRepExtension (lkbRep (Units.mk0 q hq) (Units.mk0 t ht)) Φ ∧
        (∀ i : Fin 3, IsUnit ((Φ (SingularBraidMonoid.tau i)).det)) ∧
        ¬ ∃ u v : ℂ, Φ = lkbSingularExt (Units.mk0 q hq) (Units.mk0 t ht) u v := by
  obtain ⟨t, q, hind⟩ := exists_algebraicIndependent_complex
  obtain ⟨hext, hdet, hnot⟩ := not_two_param_of_algebraicIndependent_four hind
  exact ⟨t, q, ne_zero_left_of_algebraicIndependent hind,
    ne_zero_right_of_algebraicIndependent hind, _,
    transcendental_left_of_algebraicIndependent hind,
    transcendental_right_of_algebraicIndependent hind, hind, hext, hdet, hnot⟩

/-! #### Simultaneous Eigenbasis Helpers for the `n = 3` and `n = 4` Classifications -/

private lemma exists_laurent_interp_three {K : Type*} [Field K] {l0 l1 l2 : K}
    (h0 : l0 ≠ 0) (h1 : l1 ≠ 0) (h2 : l2 ≠ 0)
    (h01 : l0 ≠ l1) (h02 : l0 ≠ l2) (h12 : l1 ≠ l2) (y0 y1 y2 : K) :
    ∃ a b c : K,
      a * l0 + b * l0⁻¹ + c = y0 ∧ a * l1 + b * l1⁻¹ + c = y1 ∧ a * l2 + b * l2⁻¹ + c = y2 := by
  have hd0 : (l0 - l1) * (l0 - l2) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr h01) (sub_ne_zero.mpr h02)
  have hd1 : (l1 - l0) * (l1 - l2) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr h01.symm) (sub_ne_zero.mpr h12)
  have hd2 : (l2 - l0) * (l2 - l1) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr h02.symm) (sub_ne_zero.mpr h12.symm)
  let z0 := l0 * y0; let z1 := l1 * y1; let z2 := l2 * y2
  let d0 := (l0 - l1) * (l0 - l2); let d1 := (l1 - l0) * (l1 - l2)
  let d2 := (l2 - l0) * (l2 - l1)
  refine ⟨z0 / d0 + z1 / d1 + z2 / d2,
    z0 * l1 * l2 / d0 + z1 * l0 * l2 / d1 + z2 * l0 * l1 / d2,
    -(z0 * (l1 + l2) / d0 + z1 * (l0 + l2) / d1 + z2 * (l0 + l1) / d2), ?_, ?_, ?_⟩ <;>
    { dsimp only [z0, z1, z2, d0, d1, d2]; field_simp; ring }

private lemma offDiag_zero_of_comm_eigen {K m : Type*} [Field K] [Fintype m] [DecidableEq m]
    {W V S X : Matrix m m K} {lam : m → K}
    (hW : W * S = Matrix.diagonal lam * W) (hV : S * V = V * Matrix.diagonal lam)
    (hcomm : X * S = S * X) {i j : m} (hl : lam i ≠ lam j) :
    (W * X * V) i j = 0 := by
  have heq : (W * X * S * V) i j = (W * S * X * V) i j := by simp only [Matrix.mul_assoc, hcomm]
  have hlhs : (W * X * S * V) i j = (W * X * V) i j * lam j := by
    have h1 : W * X * S * V = (W * X * V) * Matrix.diagonal lam := by
      calc W * X * S * V = W * X * (S * V) := by simp only [Matrix.mul_assoc]
        _ = (W * X * V) * Matrix.diagonal lam := by rw [hV]; simp only [Matrix.mul_assoc]
    rw [h1, Matrix.mul_diagonal]
  have hrhs : (W * S * X * V) i j = lam i * (W * X * V) i j := by
    have h1 : W * S * X * V = Matrix.diagonal lam * (W * X * V) := by
      rw [hW]; simp only [Matrix.mul_assoc]
    rw [h1, Matrix.diagonal_mul]
  rw [hlhs, hrhs] at heq
  exact (mul_eq_zero.mp (by linear_combination -heq : (lam i - lam j) * (W * X * V) i j = 0))
    |>.resolve_left (sub_ne_zero.mpr hl)

private lemma inv_eigen_right {K m : Type*} [Field K] [Fintype m] [DecidableEq m]
    {S Sinv V : Matrix m m K} {lam : m → K} (h0 : ∀ i, lam i ≠ 0)
    (hinv : Sinv * S = 1) (hV : S * V = V * Matrix.diagonal lam) :
    Sinv * V = V * Matrix.diagonal (fun i ↦ (lam i)⁻¹) := by
  have hdiag : Matrix.diagonal lam * Matrix.diagonal (fun i ↦ (lam i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 2; ext i; exact mul_inv_cancel₀ (h0 i)
  calc
    Sinv * V = Sinv * (V * (Matrix.diagonal lam * Matrix.diagonal (fun i ↦ (lam i)⁻¹))) := by
      rw [hdiag, Matrix.mul_one]
    _ = Sinv * (S * V) * Matrix.diagonal (fun i ↦ (lam i)⁻¹) := by
      rw [← Matrix.mul_assoc V, ← hV]; simp only [Matrix.mul_assoc]
    _ = V * Matrix.diagonal (fun i ↦ (lam i)⁻¹) := by
      rw [← Matrix.mul_assoc Sinv, hinv, Matrix.one_mul]

private lemma eq_zero_of_diag_conj {K m : Type*} [Field K] [Fintype m] [DecidableEq m]
    {W V X : Matrix m m K} {δ : m → K} (hδ : ∀ i, δ i ≠ 0)
    (hWV : W * V = Matrix.diagonal δ) (hWXV : W * X * V = 0) : X = 0 := by
  let Dinv : Matrix m m K := Matrix.diagonal (fun i ↦ (δ i)⁻¹)
  have hD : Dinv * (W * V) = 1 := by
    rw [hWV, Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 2; ext i; exact inv_mul_cancel₀ (hδ i)
  have hVDW : V * (Dinv * W) = 1 := mul_eq_one_comm.mp (by rwa [← Matrix.mul_assoc] at hD)
  calc
    X = (V * (Dinv * W)) * X * (V * (Dinv * W)) := by rw [hVDW, Matrix.one_mul, Matrix.mul_one]
    _ = V * Dinv * (W * X * V) * (Dinv * W) := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hWXV, Matrix.mul_zero, Matrix.zero_mul]

private lemma comm_diag_conj_entry {K m : Type*} [Field K] [Fintype m] [DecidableEq m]
    {W V X P : Matrix m m K} {δ d : m → K} (hδ : ∀ i, δ i ≠ 0)
    (hWV : W * V = Matrix.diagonal δ)
    (hWXV : W * X * V = Matrix.diagonal (fun i ↦ d i * δ i))
    (hcomm : X * P = P * X) (i j : m) :
    (d i - d j) * (W * P * V) i j = 0 := by
  let Dinv : Matrix m m K := Matrix.diagonal (fun i ↦ (δ i)⁻¹)
  have hD : Dinv * (W * V) = 1 := by
    rw [hWV, Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 2; ext k; exact inv_mul_cancel₀ (hδ k)
  have hVDW : V * (Dinv * W) = 1 := mul_eq_one_comm.mp (by rwa [← Matrix.mul_assoc] at hD)
  have hWX : W * X = Matrix.diagonal d * W := by
    calc
      W * X = W * X * (V * (Dinv * W)) := by rw [hVDW, Matrix.mul_one]
      _ = (W * X * V * Dinv) * W := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal d * W := by
        rw [hWXV, Matrix.diagonal_mul_diagonal]; congr 2; ext k
        exact mul_inv_cancel_right₀ (hδ k) (d k)
  have hXV : X * V = V * Matrix.diagonal d := by
    calc
      X * V = (V * (Dinv * W)) * X * V := by rw [hVDW, Matrix.one_mul]
      _ = V * (Dinv * (W * X * V)) := by simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal d := by
        rw [hWXV, Matrix.diagonal_mul_diagonal]; congr 2; ext k
        rw [mul_comm (d k), inv_mul_cancel_left₀ (hδ k)]
  have heq : (W * X * P * V) i j = (W * P * X * V) i j := by simp only [Matrix.mul_assoc, hcomm]
  have hlhs : (W * X * P * V) i j = d i * (W * P * V) i j := by
    have h1 : W * X * P * V = Matrix.diagonal d * (W * P * V) := by
      rw [hWX]; simp only [Matrix.mul_assoc]
    rw [h1, Matrix.diagonal_mul]
  have hrhs : (W * P * X * V) i j = (W * P * V) i j * d j := by
    have h1 : W * P * X * V = (W * P * V) * Matrix.diagonal d := by
      calc W * P * X * V = W * P * (X * V) := by simp only [Matrix.mul_assoc]
        _ = (W * P * V) * Matrix.diagonal d := by rw [hXV]; simp only [Matrix.mul_assoc]
    rw [h1, Matrix.mul_diagonal]
  rw [hlhs, hrhs] at heq; linear_combination heq

/-- Sharp repaired three-parameter classification of extensions of the Lawrence–Krammer–Bigelow
representation to `SingularBraidMonoid 3`: over any field `K` with units `q, t : Kˣ` whose
elementary eigenvalues `1, -q, t q^2` are pairwise distinct, a monoid homomorphism
`Φ : SingularBraidMonoid 3 →* Matrix (StrandPair 3) (StrandPair 3) K` extends `lkbRep q t` if and
only if `Φ = lkbSingularExtThreeParam q t a b c` for some `a, b, c : K`. -/
theorem lkb_extension_iff_three_param_three {K : Type*} [Field K] (q t : Kˣ)
    (h1q : (1 : K) ≠ -(q : K)) (h1tq : (1 : K) ≠ (t : K) * (q : K) ^ 2)
    (hqtq : -(q : K) ≠ (t : K) * (q : K) ^ 2)
    (Φ : SingularBraidMonoid 3 →* Matrix (StrandPair 3) (StrandPair 3) K) :
    IsBraidRepExtension (lkbRep q t) Φ ↔
      ∃ a b c : K, Φ = lkbSingularExtThreeParam q t a b c := by
  refine ⟨fun hΦ ↦ ?_, ?_⟩
  · set qv : K := (q : K); set tv : K := (t : K)
    have hq0 : qv ≠ 0 := q.ne_zero
    have htq2_0 : tv * qv ^ 2 ≠ 0 := mul_ne_zero t.ne_zero (pow_ne_zero 2 hq0)
    let rEq := Matrix.reindexRingEquiv K strandPairThreeEquiv.symm
    let S0 : Matrix (Fin 3) (Fin 3) K := lkbMatrixThree qv tv 0
    let S0inv : Matrix (Fin 3) (Fin 3) K := rEq (lkbInvMatrix q t 0)
    let T0 : Matrix (Fin 3) (Fin 3) K := rEq (Φ (SingularBraidMonoid.tau 0))
    have hS0_inv : S0inv * S0 = 1 := by
      change rEq (lkbInvMatrix q t 0) * rEq (lkbMatrix qv tv 0) = 1
      rw [← map_mul, lkbInvMatrix_mul_lkbMatrix, map_one]
    have hT0_comm : T0 * S0 = S0 * T0 := by
      have hm := congrArg (fun x ↦ rEq (Φ x)) (SingularBraidMonoid.tau_mul_sigma_self (0 : Fin 2))
      have hS0_re : rEq (lkbMatrix (q : K) (t : K) 0) = S0 := by
        ext i j; simp [rEq, S0, lkbMatrixThree_def, qv, tv]
      simpa only [map_mul, hΦ.map_sigma, coe_lkbRep_sigma, hS0_re] using hm
    let lam : Fin 3 → K := ![tv * qv ^ 2, 1, -qv]
    let W : Matrix (Fin 3) (Fin 3) K :=
      Matrix.of ![![1, 0, 0],
                  ![-tv * qv * (qv - 1), tv * qv ^ 2 - 1, qv * (tv * qv ^ 2 - 1)],
                  ![-tv * (qv - 1), tv * qv + 1, -(tv * qv + 1)]]
    let V : Matrix (Fin 3) (Fin 3) K :=
      Matrix.of ![![(tv * qv ^ 2 - 1) * (tv * qv ^ 2 + qv), 0, 0],
                  ![tv ^ 2 * qv ^ 3 * (qv - 1), 1, -qv],
                  ![tv * qv * (qv - 1), 1, 1]]
    let δ : Fin 3 → K :=
      ![(tv * qv ^ 2 - 1) * (tv * qv ^ 2 + qv),
        (tv * qv ^ 2 - 1) * (1 + qv),
        -(1 + qv) * (tv * qv + 1)]
    have hWS0 : W * S0 = Matrix.diagonal lam * W := by
      dsimp only [W, S0, lam]; rw [lkbMatrixThree_zero]
      ext i j; rw [Matrix.diagonal_mul, Matrix.mul_apply, Fin.sum_univ_three]
      simp only [Matrix.of_apply]; fin_cases i <;> fin_cases j <;> simp <;> ring
    have hS0V : S0 * V = V * Matrix.diagonal lam := by
      dsimp only [V, S0, lam]; rw [lkbMatrixThree_zero]
      ext i j; rw [Matrix.mul_diagonal, Matrix.mul_apply, Fin.sum_univ_three]
      simp only [Matrix.of_apply]; fin_cases i <;> fin_cases j <;> simp <;> ring
    have hWV : W * V = Matrix.diagonal δ := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
      simp only [W, V, δ, Matrix.of_apply]; fin_cases i <;> fin_cases j <;> simp <;> ring
    have h1pq : 1 + qv ≠ 0 := fun h ↦ h1q (by linear_combination h)
    have htq2m1 : tv * qv ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr h1tq.symm
    have htq2pq : tv * qv ^ 2 + qv ≠ 0 := fun h ↦ hqtq (by linear_combination -h)
    have htqp1 : tv * qv + 1 ≠ 0 := fun h ↦ htq2pq (by linear_combination qv * h)
    have hδ : ∀ i : Fin 3, δ i ≠ 0 := fun i ↦ by
      fin_cases i
      · exact mul_ne_zero htq2m1 htq2pq
      · exact mul_ne_zero htq2m1 h1pq
      · exact mul_ne_zero (neg_ne_zero.mpr h1pq) htqp1
    obtain ⟨a, b, c, ha0, ha1, ha2⟩ := exists_laurent_interp_three
      htq2_0 one_ne_zero (neg_ne_zero.mpr hq0) h1tq.symm hqtq.symm h1q
      ((W * T0 * V) 0 0 * (δ 0)⁻¹) ((W * T0 * V) 1 1 * (δ 1)⁻¹) ((W * T0 * V) 2 2 * (δ 2)⁻¹)
    refine ⟨a, b, c, SingularBraidMonoid.ext_of_isBraidRepExtension_of_tau hΦ
      (isBraidRepExtension_lkbSingularExtThreeParam q t a b c) 0 ?_⟩
    apply rEq.injective
    have hrhs : rEq (lkbSingularExtThreeParam q t (n := 3) a b c (SingularBraidMonoid.tau 0)) =
        a • S0 + b • S0inv + c • 1 := by
      have hS0_re : rEq (lkbMatrix (q : K) (t : K) 0) = S0 := by
        ext i j; simp [rEq, S0, lkbMatrixThree_def, qv, tv]
      rw [lkbSingularExtThreeParam_tau, ← hS0_re]
      ext i j
      simp [rEq, S0inv, Matrix.one_apply, strandPairThreeEquiv.injective.eq_iff]
    rw [hrhs]
    change T0 = a • S0 + b • S0inv + c • 1
    set X := T0 - (a • S0 + b • S0inv + c • 1)
    suffices hX : X = 0 from sub_eq_zero.mp hX
    have hX_comm : X * S0 = S0 * X := by
      have hpsi_comm : (a • S0 + b • S0inv + c • 1) * S0 = S0 * (a • S0 + b • S0inv + c • 1) := by
        have hS0_inv_r : S0 * S0inv = 1 := mul_eq_one_comm.mp hS0_inv
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
          hS0_inv, hS0_inv_r]
      simp only [X, sub_mul, mul_sub, hT0_comm, hpsi_comm]
    have hS0invV := inv_eigen_right
      (fun i ↦ by fin_cases i; exacts [htq2_0, one_ne_zero, neg_ne_zero.mpr hq0]) hS0_inv hS0V
    have hPV : (a • S0 + b • S0inv + c • 1) * V =
        V * Matrix.diagonal (fun i ↦ a * lam i + b * (lam i)⁻¹ + c) := by
      simp only [add_mul, smul_mul_assoc, one_mul, hS0V, hS0invV]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul]
      ring
    have hWPV : W * (a • S0 + b • S0inv + c • 1) * V =
        Matrix.diagonal (fun i ↦ (a * lam i + b * (lam i)⁻¹ + c) * δ i) := by
      rw [Matrix.mul_assoc W, hPV, ← Matrix.mul_assoc, hWV, Matrix.diagonal_mul_diagonal]
      congr 1; ext i; ring
    have hWXV : W * X * V = 0 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        have hsub : (W * X * V) i i =
            (W * T0 * V) i i - (W * (a • S0 + b • S0inv + c • 1) * V) i i := by
          simp only [X, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]
        rw [hsub, hWPV, Matrix.diagonal_apply_eq]
        fin_cases i
        · have h0 : lam 0 = tv * qv ^ 2 := rfl
          change (W * T0 * V) 0 0 - (a * lam 0 + b * (lam 0)⁻¹ + c) * δ 0 = 0
          rw [h0, ha0, inv_mul_cancel_right₀ (hδ 0), sub_self]
        · have h1 : lam 1 = 1 := rfl
          change (W * T0 * V) 1 1 - (a * lam 1 + b * (lam 1)⁻¹ + c) * δ 1 = 0
          rw [h1, ha1, inv_mul_cancel_right₀ (hδ 1), sub_self]
        · have h2 : lam 2 = -qv := rfl
          change (W * T0 * V) 2 2 - (a * lam 2 + b * (lam 2)⁻¹ + c) * δ 2 = 0
          rw [h2, ha2, inv_mul_cancel_right₀ (hδ 2), sub_self]
      · refine offDiag_zero_of_comm_eigen hWS0 hS0V hX_comm ?_
        fin_cases i <;> fin_cases j <;> simp_all [lam, h1tq.symm, hqtq.symm, h1q.symm]
    exact eq_zero_of_diag_conj hδ hWV hWXV
  · rintro ⟨a, b, c, rfl⟩
    exact isBraidRepExtension_lkbSingularExtThreeParam q t a b c

/-! #### Eigenmatrices and `P`-Matrix Couplings for `n = 4` -/

private def eigLamFour {R : Type*} [CommRing R] (q t : R) : Fin 6 → R :=
  ![t * q ^ 2, 1, 1, 1, -q, -q]

private def eigMuFour {R : Type*} [CommRing R] (q t : R) : Fin 6 → R :=
  ![1, t * q ^ 2, 1, -q, 1, -q]

private def eigDeltaFour {R : Type*} [CommRing R] (q t : R) : Fin 6 → R :=
  ![(t * q ^ 2 - 1) * (t * q ^ 2 + q), (t * q ^ 2 - 1) * (t * q ^ 2 + q),
    (t * q ^ 2 - 1) * (1 + q) ^ 2, -(t * q + 1) * (1 + q) ^ 2,
    -(t * q + 1) * (1 + q) ^ 2, (1 + q) ^ 2]

private def eigWFour {R : Type*} [CommRing R] (q t : R) : Matrix (Fin 6) (Fin 6) R :=
  Matrix.of
    ![![1, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 1],
      ![-t * q * (q ^ 2 - 1), t * q ^ 2 - 1, q * (t * q ^ 2 - 1),
        q * (t * q ^ 2 - 1), q ^ 2 * (t * q ^ 2 - 1), -q * (q ^ 2 - 1)],
      ![0, t * q + 1, -(t * q + 1), q * (t * q + 1), -q * (t * q + 1), -(q - 1) * (1 + q)],
      ![-t * (q - 1) * (1 + q), t * q + 1, q * (t * q + 1), -(t * q + 1), -q * (t * q + 1), 0],
      ![0, 1, -1, -1, 1, 0]]

private def eigVFour {R : Type*} [CommRing R] (q t : R) : Matrix (Fin 6) (Fin 6) R :=
  Matrix.of
    ![![(t * q ^ 2 - 1) * (t * q ^ 2 + q), 0, 0, 0, 0, 0],
      ![t ^ 2 * q ^ 3 * (q - 1), t * q ^ 3 * (q - 1), 1, -q, -q, q ^ 2],
      ![t ^ 2 * q ^ 3 * (q - 1), q * (q - 1), 1, 1, -q, -q],
      ![t * q * (q - 1), t * q ^ 3 * (q - 1), 1, -q, 1, -q],
      ![t * q * (q - 1), q * (q - 1), 1, 1, 1, 1],
      ![0, (t * q ^ 2 - 1) * (t * q ^ 2 + q), 0, 0, 0, 0]]

private lemma eigWFour_mul_S0 {R : Type*} [CommRing R] (q t : R) :
    eigWFour q t * lkbMatrixFour q t 0 = Matrix.diagonal (eigLamFour q t) * eigWFour q t := by
  rw [eigWFour, eigLamFour, lkbMatrixFour_zero]
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_apply, Fin.sum_univ_six]
  simp only [Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma S0_mul_eigVFour {R : Type*} [CommRing R] (q t : R) :
    lkbMatrixFour q t 0 * eigVFour q t = eigVFour q t * Matrix.diagonal (eigLamFour q t) := by
  rw [eigVFour, eigLamFour, lkbMatrixFour_zero]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.mul_apply, Fin.sum_univ_six]
  simp only [Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma eigWFour_mul_S2 {R : Type*} [CommRing R] (q t : R) :
    eigWFour q t * lkbMatrixFour q t 2 = Matrix.diagonal (eigMuFour q t) * eigWFour q t := by
  rw [eigWFour, eigMuFour, lkbMatrixFour_two]
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_apply, Fin.sum_univ_six]
  simp only [Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma S2_mul_eigVFour {R : Type*} [CommRing R] (q t : R) :
    lkbMatrixFour q t 2 * eigVFour q t = eigVFour q t * Matrix.diagonal (eigMuFour q t) := by
  rw [eigVFour, eigMuFour, lkbMatrixFour_two]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.mul_apply, Fin.sum_univ_six]
  simp only [Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma eigWFour_mul_eigVFour {R : Type*} [CommRing R] (q t : R) :
    eigWFour q t * eigVFour q t = Matrix.diagonal (eigDeltaFour q t) := by
  rw [eigWFour, eigVFour, eigDeltaFour]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_six]
  simp only [Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma eigConjPFour_apply {R : Type*} [CommRing R] (q t : R) (i j : Fin 6) :
    (eigWFour q t * (lkbMatrixFour q t 1 * (lkbMatrixFour q t 0 * lkbMatrixFour q t 0) *
      lkbMatrixFour q t 1) * eigVFour q t) i j =
      (((eigWFour q t).row i ᵥ* lkbMatrixFour q t 1 ᵥ* lkbMatrixFour q t 0 ᵥ*
        lkbMatrixFour q t 0) ⬝ᵥ (lkbMatrixFour q t 1 *ᵥ (eigVFour q t).col j)) := by
  have h1 : eigWFour q t * (lkbMatrixFour q t 1 * (lkbMatrixFour q t 0 * lkbMatrixFour q t 0) *
      lkbMatrixFour q t 1) * eigVFour q t =
      (eigWFour q t * lkbMatrixFour q t 1 * lkbMatrixFour q t 0 * lkbMatrixFour q t 0) *
        (lkbMatrixFour q t 1 * eigVFour q t) := by simp only [Matrix.mul_assoc]
  rw [h1, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hrw : ∀ (A B : Matrix (Fin 6) (Fin 6) R) (r : Fin 6), (A * B).row r = A.row r ᵥ* B :=
    fun A B r ↦ by ext s; rfl
  have hrow : (eigWFour q t * lkbMatrixFour q t 1 * lkbMatrixFour q t 0 * lkbMatrixFour q t 0) i k =
      ((eigWFour q t).row i ᵥ* lkbMatrixFour q t 1 ᵥ* lkbMatrixFour q t 0 ᵥ*
        lkbMatrixFour q t 0) k := by
    change (eigWFour q t * lkbMatrixFour q t 1 * lkbMatrixFour q t 0 *
      lkbMatrixFour q t 0).row i k = _
    rw [hrw, hrw, hrw]
  rw [hrow]
  rfl

private lemma eigConjPFour_12 {R : Type*} [CommRing R] (q t : R) :
    (eigWFour q t * (lkbMatrixFour q t 1 * (lkbMatrixFour q t 0 * lkbMatrixFour q t 0) *
      lkbMatrixFour q t 1) * eigVFour q t) 1 2 = (1 - q) * (1 + q) * (1 - t * q ^ 2) := by
  rw [eigConjPFour_apply, eigWFour, eigVFour, lkbMatrixFour_zero, lkbMatrixFour_one]
  simp only [Matrix.row_apply, Matrix.col_apply, Matrix.vecMul, Matrix.mulVec, dotProduct,
    Fin.sum_univ_six, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma eigConjPFour_13 {R : Type*} [CommRing R] (q t : R) :
    (eigWFour q t * (lkbMatrixFour q t 1 * (lkbMatrixFour q t 0 * lkbMatrixFour q t 0) *
      lkbMatrixFour q t 1) * eigVFour q t) 1 3 = (1 - q) * (1 + q) * (1 + t * q ^ 3) := by
  rw [eigConjPFour_apply, eigWFour, eigVFour, lkbMatrixFour_zero, lkbMatrixFour_one]
  simp only [Matrix.row_apply, Matrix.col_apply, Matrix.vecMul, Matrix.mulVec, dotProduct,
    Fin.sum_univ_six, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma eigConjPFour_54 {R : Type*} [CommRing R] (q t : R) :
    (eigWFour q t * (lkbMatrixFour q t 1 * (lkbMatrixFour q t 0 * lkbMatrixFour q t 0) *
      lkbMatrixFour q t 1) * eigVFour q t) 5 4 = q * (1 + q) * (1 + t * q) * (1 - t * q) := by
  rw [eigConjPFour_apply, eigWFour, eigVFour, lkbMatrixFour_zero, lkbMatrixFour_one]
  simp only [Matrix.row_apply, Matrix.col_apply, Matrix.vecMul, Matrix.mulVec, dotProduct,
    Fin.sum_univ_six, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma eigConjPFour_45 {R : Type*} [CommRing R] (q t : R) :
    (eigWFour q t * (lkbMatrixFour q t 1 * (lkbMatrixFour q t 0 * lkbMatrixFour q t 0) *
      lkbMatrixFour q t 1) * eigVFour q t) 4 5 =
      q ^ 2 * (1 + q) * (1 + t * q) * (t * q ^ 2 - 1) * (t * q ^ 2 + 1) := by
  rw [eigConjPFour_apply, eigWFour, eigVFour, lkbMatrixFour_zero, lkbMatrixFour_one]
  simp only [Matrix.row_apply, Matrix.col_apply, Matrix.vecMul, Matrix.mulVec, dotProduct,
    Fin.sum_univ_six, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Sharp repaired three-parameter classification of extensions of the Lawrence–Krammer–Bigelow
representation to `SingularBraidMonoid 4`: over any field `K` with units `q, t : Kˣ` satisfying
`q ≠ 1`, pairwise distinct eigenvalues `1, -q, t q^2`, and `t q^3 ≠ -1` (excluding Krammer's
`B_4` reducibility hyperbola), a monoid homomorphism
`Φ : SingularBraidMonoid 4 →* Matrix (StrandPair 4) (StrandPair 4) K` extends `lkbRep q t` if and
only if `Φ = lkbSingularExtThreeParam q t a b c` for some `a, b, c : K`. -/
theorem lkb_extension_iff_three_param_four {K : Type*} [Field K] (q t : Kˣ)
    (hq1 : (q : K) ≠ 1) (h1q : (1 : K) ≠ -(q : K))
    (h1tq : (1 : K) ≠ (t : K) * (q : K) ^ 2) (hqtq : -(q : K) ≠ (t : K) * (q : K) ^ 2)
    (htq3 : (t : K) * (q : K) ^ 3 ≠ -1)
    (Φ : SingularBraidMonoid 4 →* Matrix (StrandPair 4) (StrandPair 4) K) :
    IsBraidRepExtension (lkbRep q t) Φ ↔
      ∃ a b c : K, Φ = lkbSingularExtThreeParam q t a b c := by
  refine ⟨fun hΦ ↦ ?_, ?_⟩
  · set qv : K := (q : K); set tv : K := (t : K)
    have hq0 : qv ≠ 0 := q.ne_zero
    have htq2_0 : tv * qv ^ 2 ≠ 0 := mul_ne_zero t.ne_zero (pow_ne_zero 2 hq0)
    let rEq := Matrix.reindexRingEquiv K strandPairFourEquiv.symm
    let S0 : Matrix (Fin 6) (Fin 6) K := lkbMatrixFour qv tv 0
    let S1 : Matrix (Fin 6) (Fin 6) K := lkbMatrixFour qv tv 1
    let S2 : Matrix (Fin 6) (Fin 6) K := lkbMatrixFour qv tv 2
    let S0inv : Matrix (Fin 6) (Fin 6) K := rEq (lkbInvMatrix q t 0)
    let T0 : Matrix (Fin 6) (Fin 6) K := rEq (Φ (SingularBraidMonoid.tau 0))
    let P : Matrix (Fin 6) (Fin 6) K := S1 * (S0 * S0) * S1
    let W := eigWFour qv tv; let V := eigVFour qv tv
    let lam := eigLamFour qv tv; let mu := eigMuFour qv tv; let δ := eigDeltaFour qv tv
    have hS0_inv : S0inv * S0 = 1 := by
      change rEq (lkbInvMatrix q t 0) * rEq (lkbMatrix qv tv 0) = 1
      rw [← map_mul, lkbInvMatrix_mul_lkbMatrix, map_one]
    have hmap_sigma : ∀ i : Fin 3, rEq (Φ (SingularBraidMonoid.sigma i)) =
        lkbMatrixFour qv tv i := fun i ↦ by rw [hΦ.map_sigma, coe_lkbRep_sigma]; rfl
    have hT0_S0 : T0 * S0 = S0 * T0 := by
      have hm := congrArg (fun x ↦ rEq (Φ x)) (SingularBraidMonoid.tau_mul_sigma_self (0 : Fin 3))
      simpa only [map_mul, hmap_sigma] using hm
    have hT0_S2 : T0 * S2 = S2 * T0 := by
      have hm := congrArg (fun x ↦ rEq (Φ x))
        (SingularBraidMonoid.tau_mul_sigma_comm (n := 4) (i := 0) (j := 2) (Or.inl (by decide)))
      simpa only [map_mul, hmap_sigma] using hm
    have hT0_P : T0 * P = P * T0 := by
      have hm := congrArg (fun x ↦ rEq (Φ x))
        (SingularBraidMonoid.sigma_sq_conj_comm_tau (n := 4) (i := 0) (j := 1) (Or.inl rfl)).symm
      simpa only [map_mul, hmap_sigma, P, S0, S1] using hm
    have hWS0 : W * S0 = Matrix.diagonal lam * W := eigWFour_mul_S0 qv tv
    have hS0V : S0 * V = V * Matrix.diagonal lam := S0_mul_eigVFour qv tv
    have hWS2 : W * S2 = Matrix.diagonal mu * W := eigWFour_mul_S2 qv tv
    have hS2V : S2 * V = V * Matrix.diagonal mu := S2_mul_eigVFour qv tv
    have hWV : W * V = Matrix.diagonal δ := eigWFour_mul_eigVFour qv tv
    have h1mq : 1 - qv ≠ 0 := sub_ne_zero.mpr hq1.symm
    have h1pq : 1 + qv ≠ 0 := fun h ↦ h1q (by linear_combination h)
    have htq2m1 : tv * qv ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr h1tq.symm
    have htq2pq : tv * qv ^ 2 + qv ≠ 0 := fun h ↦ hqtq (by linear_combination -h)
    have htqp1 : tv * qv + 1 ≠ 0 := fun h ↦ htq2pq (by linear_combination qv * h)
    have h1ptq3 : 1 + tv * qv ^ 3 ≠ 0 := fun h ↦ htq3 (by linear_combination h)
    have hδ : ∀ i : Fin 6, δ i ≠ 0 := fun i ↦ by
      fin_cases i
      · exact mul_ne_zero htq2m1 htq2pq
      · exact mul_ne_zero htq2m1 htq2pq
      · exact mul_ne_zero htq2m1 (pow_ne_zero 2 h1pq)
      · exact mul_ne_zero (neg_ne_zero.mpr htqp1) (pow_ne_zero 2 h1pq)
      · exact mul_ne_zero (neg_ne_zero.mpr htqp1) (pow_ne_zero 2 h1pq)
      · exact pow_ne_zero 2 h1pq
    obtain ⟨a, b, c, ha0, ha2, ha4⟩ := exists_laurent_interp_three
      htq2_0 one_ne_zero (neg_ne_zero.mpr hq0) h1tq.symm hqtq.symm h1q
      ((W * T0 * V) 0 0 * (δ 0)⁻¹) ((W * T0 * V) 2 2 * (δ 2)⁻¹) ((W * T0 * V) 4 4 * (δ 4)⁻¹)
    let Ψ := lkbSingularExtThreeParam q t (n := 4) a b c
    refine ⟨a, b, c, SingularBraidMonoid.ext_of_isBraidRepExtension_of_tau hΦ
      (isBraidRepExtension_lkbSingularExtThreeParam q t a b c) 0 ?_⟩
    apply rEq.injective
    have hΨ_tau0 : rEq (Ψ (SingularBraidMonoid.tau 0)) = a • S0 + b • S0inv + c • 1 := by
      have hS0_re : rEq (lkbMatrix (q : K) (t : K) 0) = S0 := by
        ext i j; simp [rEq, S0, lkbMatrixFour_def, qv, tv]
      rw [lkbSingularExtThreeParam_tau, ← hS0_re]
      ext i j
      simp [rEq, S0inv, Matrix.one_apply, strandPairFourEquiv.injective.eq_iff]
    rw [hΨ_tau0]
    change T0 = a • S0 + b • S0inv + c • 1
    set X := T0 - (a • S0 + b • S0inv + c • 1)
    suffices hX : X = 0 from sub_eq_zero.mp hX
    have hΨ_map_sigma : ∀ i : Fin 3, rEq (Ψ (SingularBraidMonoid.sigma i)) =
        lkbMatrixFour qv tv i := fun i ↦ by rw [lkbSingularExtThreeParam_sigma]; rfl
    have hΨ_S0 : (a • S0 + b • S0inv + c • 1) * S0 = S0 * (a • S0 + b • S0inv + c • 1) := by
      have hm := congrArg (fun x ↦ rEq (Ψ x)) (SingularBraidMonoid.tau_mul_sigma_self (0 : Fin 3))
      simpa only [map_mul, hΨ_tau0, hΨ_map_sigma] using hm
    have hΨ_S2 : (a • S0 + b • S0inv + c • 1) * S2 = S2 * (a • S0 + b • S0inv + c • 1) := by
      have hm := congrArg (fun x ↦ rEq (Ψ x))
        (SingularBraidMonoid.tau_mul_sigma_comm (n := 4) (i := 0) (j := 2) (Or.inl (by decide)))
      simpa only [map_mul, hΨ_tau0, hΨ_map_sigma] using hm
    have hΨ_P : (a • S0 + b • S0inv + c • 1) * P = P * (a • S0 + b • S0inv + c • 1) := by
      have hm := congrArg (fun x ↦ rEq (Ψ x))
        (SingularBraidMonoid.sigma_sq_conj_comm_tau (n := 4) (i := 0) (j := 1) (Or.inl rfl)).symm
      simpa only [map_mul, hΨ_tau0, hΨ_map_sigma, P, S0, S1] using hm
    have hX_S0 : X * S0 = S0 * X := by simp only [X, sub_mul, mul_sub, hT0_S0, hΨ_S0]
    have hX_S2 : X * S2 = S2 * X := by simp only [X, sub_mul, mul_sub, hT0_S2, hΨ_S2]
    have hX_P : X * P = P * X := by simp only [X, sub_mul, mul_sub, hT0_P, hΨ_P]
    have hlam0 : lam 0 = tv * qv ^ 2 := rfl
    have hlam1 : lam 1 = 1 := rfl
    have hlam2 : lam 2 = 1 := rfl
    have hlam3 : lam 3 = 1 := rfl
    have hlam4 : lam 4 = -qv := rfl
    have hlam5 : lam 5 = -qv := rfl
    have hmu0 : mu 0 = 1 := rfl
    have hmu1 : mu 1 = tv * qv ^ 2 := rfl
    have hmu2 : mu 2 = 1 := rfl
    have hmu3 : mu 3 = -qv := rfl
    have hmu4 : mu 4 = 1 := rfl
    have hmu5 : mu 5 = -qv := rfl
    have hX_off : ∀ i j : Fin 6, i ≠ j → (W * X * V) i j = 0 := by
      intro i j hij
      have hpair : lam i ≠ lam j ∨ mu i ≠ mu j := by
        fin_cases i <;> fin_cases j <;>
          first
          | exact absurd rfl hij
          | exact Or.inl h1tq.symm
          | exact Or.inl h1tq
          | exact Or.inl hqtq.symm
          | exact Or.inl hqtq
          | exact Or.inl h1q
          | exact Or.inl h1q.symm
          | exact Or.inr h1tq.symm
          | exact Or.inr h1tq
          | exact Or.inr hqtq.symm
          | exact Or.inr hqtq
          | exact Or.inr h1q
          | exact Or.inr h1q.symm
      rcases hpair with hl | hm
      · exact offDiag_zero_of_comm_eigen hWS0 hS0V hX_S0 hl
      · exact offDiag_zero_of_comm_eigen hWS2 hS2V hX_S2 hm
    let d : Fin 6 → K := fun i ↦ (W * X * V) i i * (δ i)⁻¹
    have hWXV_diag : W * X * V = Matrix.diagonal (fun i ↦ d i * δ i) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp only [d, Matrix.diagonal_apply_eq, inv_mul_cancel_right₀ (hδ i)]
      · rw [hX_off i j hij, Matrix.diagonal_apply_ne _ hij]
    have hS0invV := inv_eigen_right
      (fun i ↦ by
        fin_cases i <;> first | exact htq2_0 | exact one_ne_zero | exact neg_ne_zero.mpr hq0)
      hS0_inv hS0V
    have hWPV_diag : ∀ i : Fin 6,
        (W * (a • S0 + b • S0inv + c • 1) * V) i i =
          (a * lam i + b * (lam i)⁻¹ + c) * δ i := by
      intro i
      have hPV : (a • S0 + b • S0inv + c • 1) * V =
          V * Matrix.diagonal (fun k ↦ a * lam k + b * (lam k)⁻¹ + c) := by
        simp only [add_mul, smul_mul_assoc, one_mul, hS0V, hS0invV]
        ext r s; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul]
        ring
      have hWPV : W * (a • S0 + b • S0inv + c • 1) * V =
          Matrix.diagonal (fun k ↦ (a * lam k + b * (lam k)⁻¹ + c) * δ k) := by
        rw [Matrix.mul_assoc W, hPV, ← Matrix.mul_assoc, hWV, Matrix.diagonal_mul_diagonal]
        congr 1; ext k; ring
      rw [hWPV, Matrix.diagonal_apply_eq]
    have hd_vanish : ∀ i : Fin 6, a * lam i + b * (lam i)⁻¹ + c = (W * T0 * V) i i * (δ i)⁻¹ →
        d i = 0 := by
      intro i hi
      have hsub : (W * X * V) i i =
          (W * T0 * V) i i - (W * (a • S0 + b • S0inv + c • 1) * V) i i := by
        simp only [X, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]
      simp only [d, hsub, hWPV_diag, hi, inv_mul_cancel_right₀ (hδ i), sub_self, zero_mul]
    have hd0 : d 0 = 0 := hd_vanish 0 ha0
    have hd2 : d 2 = 0 := hd_vanish 2 ha2
    have hd4 : d 4 = 0 := hd_vanish 4 ha4
    have hd1 : d 1 = 0 := by
      have hc := comm_diag_conj_entry hδ hWV hWXV_diag hX_P 1 2
      rw [hd2, sub_zero, eigConjPFour_12 qv tv] at hc
      exact (mul_eq_zero.mp hc).resolve_right
        (mul_ne_zero (mul_ne_zero h1mq h1pq) (sub_ne_zero.mpr h1tq))
    have hd3 : d 3 = 0 := by
      have hc := comm_diag_conj_entry hδ hWV hWXV_diag hX_P 1 3
      rw [hd1, zero_sub, eigConjPFour_13 qv tv] at hc
      exact neg_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right
        (mul_ne_zero (mul_ne_zero h1mq h1pq) h1ptq3))
    have hd5 : d 5 = 0 := by
      by_cases htq_one : 1 - tv * qv = 0
      · have hc := comm_diag_conj_entry hδ hWV hWXV_diag hX_P 4 5
        rw [hd4, zero_sub, eigConjPFour_45 qv tv] at hc
        have htq2p1 : tv * qv ^ 2 + 1 ≠ 0 := fun h0 ↦ h1pq (by linear_combination h0 + qv * htq_one)
        have hnz : qv ^ 2 * (1 + qv) * (1 + tv * qv) * (tv * qv ^ 2 - 1) * (tv * qv ^ 2 + 1) ≠
            0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hq0) h1pq)
              (by rwa [add_comm])) htq2m1) htq2p1
        exact neg_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right hnz)
      · have hc := comm_diag_conj_entry hδ hWV hWXV_diag hX_P 5 4
        rw [hd4, sub_zero, eigConjPFour_54 qv tv] at hc
        have hnz : qv * (1 + qv) * (1 + tv * qv) * (1 - tv * qv) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero hq0 h1pq) (by rwa [add_comm])) htq_one
        exact (mul_eq_zero.mp hc).resolve_right hnz
    have hd_all : ∀ i : Fin 6, d i = 0 := fun i ↦ by
      fin_cases i; exacts [hd0, hd1, hd2, hd3, hd4, hd5]
    have hWXV0 : W * X * V = 0 := by
      rw [hWXV_diag]; ext i j
      by_cases hij : i = j
      · subst hij; simp [hd_all i]
      · simp [Matrix.diagonal_apply_ne _ hij]
    exact eq_zero_of_diag_conj hδ hWV hWXV0
  · rintro ⟨a, b, c, rfl⟩
    exact isBraidRepExtension_lkbSingularExtThreeParam q t a b c

/-- Specialized complex three-parameter classification for `n = 3` and `n = 4`: for any complex
parameters `t, q : ℂ` algebraically independent over `ℚ`, every matrix extension of `lkbRep` to
`SM_3` and `SM_4` belongs to the three-parameter family `lkbSingularExtThreeParam`. -/
theorem lkb_extension_iff_three_param_complex {t q : ℂ} (hind : AlgebraicIndependent ℚ ![t, q]) :
    let qU := Units.mk0 q (ne_zero_right_of_algebraicIndependent hind)
    let tU := Units.mk0 t (ne_zero_left_of_algebraicIndependent hind)
    (∀ Φ : SingularBraidMonoid 3 →* Matrix (StrandPair 3) (StrandPair 3) ℂ,
      IsBraidRepExtension (lkbRep qU tU) Φ ↔
        ∃ a b c : ℂ, Φ = lkbSingularExtThreeParam qU tU a b c) ∧
    (∀ Φ : SingularBraidMonoid 4 →* Matrix (StrandPair 4) (StrandPair 4) ℂ,
      IsBraidRepExtension (lkbRep qU tU) Φ ↔
        ∃ a b c : ℂ, Φ = lkbSingularExtThreeParam qU tU a b c) :=
  ⟨lkb_extension_iff_three_param_three _ _
      (one_ne_neg_right_of_algebraicIndependent hind)
      (one_ne_mul_sq_of_algebraicIndependent hind)
      (neg_ne_mul_sq_of_algebraicIndependent hind),
    lkb_extension_iff_three_param_four _ _
      (ne_one_right_of_algebraicIndependent hind)
      (one_ne_neg_right_of_algebraicIndependent hind)
      (one_ne_mul_sq_of_algebraicIndependent hind)
      (neg_ne_mul_sq_of_algebraicIndependent hind)
      (mul_cube_ne_neg_one_of_algebraicIndependent hind)⟩

/-! #### Rank-One Sharpness Witness on the `B_4` Reducibility Hyperbola `t q^3 = -1` -/

private def redS : Fin 3 → Matrix (Fin 6) (Fin 6) ℚ
  | 0 => Matrix.of
      ![![-1 / 2, 0, 0, 0, 0, 0], ![-1 / 4, -1, 0, 2, 0, 0], ![-1 / 4, 0, -1, 0, 2, 0],
        ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1]]
  | 1 => Matrix.of
      ![![-1, 2, 0, 2, 0, 0], ![1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0],
        ![0, 0, 0, -1 / 2, 0, 0], ![0, 0, 0, -1 / 4, -1, 2], ![0, 0, 0, 0, 1, 0]]
  | 2 => Matrix.of
      ![![1, 0, 0, 0, 0, 0], ![0, -1, 2, 0, 0, 2], ![0, 1, 0, 0, 0, 0],
        ![0, 0, 0, -1, 2, 2], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, -1 / 2]]

private lemma lkbMatrixFour_redS (i : Fin 3) : lkbMatrixFour (2 : ℚ) (-1 / 8) i = redS i := by
  fin_cases i
  · change lkbMatrixFour (2 : ℚ) (-1 / 8) 0 = redS 0
    rw [lkbMatrixFour_zero, redS]; ext a b; fin_cases a <;> fin_cases b <;> norm_num
  · change lkbMatrixFour (2 : ℚ) (-1 / 8) 1 = redS 1
    rw [lkbMatrixFour_one, redS]; ext a b; fin_cases a <;> fin_cases b <;> norm_num
  · change lkbMatrixFour (2 : ℚ) (-1 / 8) 2 = redS 2
    rw [lkbMatrixFour_two, redS]; ext a b; fin_cases a <;> fin_cases b <;> norm_num

private def redCol : Fin 3 → Fin 6 → ℚ
  | 0 => ![0, -2, 1, -2, 1, 0]
  | 1 => ![4, 4, 0, 0, 1, 1]
  | 2 => ![0, 4, 4, -2, -2, 0]

private def redRow : Fin 3 → Fin 6 → ℚ
  | 0 => ![0, 4, -4, 8, -8, -16]
  | 1 => ![-1, -2, -4, 0, -8, -16]
  | 2 => ![-1, -2, -4, 2, 4, 0]

private lemma mul_vecMulVec_eq {R m : Type*} [CommRing R] [Fintype m]
    (M : Matrix m m R) (u w : m → R) :
    M * Matrix.vecMulVec u w = Matrix.vecMulVec (M *ᵥ u) w := by
  ext i j
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul,
    mul_assoc]

private lemma vecMulVec_mul_eq {R m : Type*} [CommRing R] [Fintype m]
    (u w : m → R) (M : Matrix m m R) :
    Matrix.vecMulVec u w * M = Matrix.vecMulVec u (w ᵥ* M) := by
  ext i j
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.vecMul, dotProduct, Finset.mul_sum,
    mul_assoc]

private lemma red_disjoint_dot (i j : Fin 3) (hij : i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1) :
    redRow i ⬝ᵥ redCol j = 0 := by
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) |
    norm_num [redRow, redCol, dotProduct, Fin.sum_univ_six]

private lemma red_disjoint_comm (i j : Fin 3) (hij : i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1) :
    Matrix.vecMulVec (redCol i) (redRow i) * redS j =
      redS j * Matrix.vecMulVec (redCol i) (redRow i) := by
  have h02 : Matrix.vecMulVec (redCol 0) (redRow 0) * redS 2 =
      redS 2 * Matrix.vecMulVec (redCol 0) (redRow 0) := by
    rw [vecMulVec_mul_eq, mul_vecMulVec_eq]
    have hv : redRow 0 ᵥ* redS 2 = (-2 : ℚ) • redRow 0 := by
      ext k; fin_cases k <;> norm_num [redS, redRow, Matrix.vecMul, dotProduct, Fin.sum_univ_six]
    have hu : redS 2 *ᵥ redCol 0 = (-2 : ℚ) • redCol 0 := by
      ext k; fin_cases k <;> norm_num [redS, redCol, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    rw [hv, hu]; ext r s; simp [Matrix.vecMulVec_apply]; ring
  have h20 : Matrix.vecMulVec (redCol 2) (redRow 2) * redS 0 =
      redS 0 * Matrix.vecMulVec (redCol 2) (redRow 2) := by
    rw [vecMulVec_mul_eq, mul_vecMulVec_eq]
    have hv : redRow 2 ᵥ* redS 0 = (-2 : ℚ) • redRow 2 := by
      ext k; fin_cases k <;> norm_num [redS, redRow, Matrix.vecMul, dotProduct, Fin.sum_univ_six]
    have hu : redS 0 *ᵥ redCol 2 = (-2 : ℚ) • redCol 2 := by
      ext k; fin_cases k <;> norm_num [redS, redCol, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    rw [hv, hu]; ext r s; simp [Matrix.vecMulVec_apply]; ring
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact h02 | exact h20

private lemma red_self_comm (i : Fin 3) :
    Matrix.vecMulVec (redCol i) (redRow i) * redS i =
      redS i * Matrix.vecMulVec (redCol i) (redRow i) := by
  rw [vecMulVec_mul_eq, mul_vecMulVec_eq]
  have hc : redS i *ᵥ redCol i = redCol i := by
    fin_cases i <;> ext k <;> fin_cases k <;>
      norm_num [redS, redCol, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  have hr : redRow i ᵥ* redS i = redRow i := by
    fin_cases i <;> ext k <;> fin_cases k <;>
      norm_num [redS, redRow, Matrix.vecMul, dotProduct, Fin.sum_univ_six]
  rw [hc, hr]

private lemma red_braid_comm (i j : Fin 3) (hij : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) :
    redS i * redS j * Matrix.vecMulVec (redCol i) (redRow i) =
      Matrix.vecMulVec (redCol j) (redRow j) * redS i * redS j := by
  have h01 : redS 0 * redS 1 * Matrix.vecMulVec (redCol 0) (redRow 0) =
      Matrix.vecMulVec (redCol 1) (redRow 1) * redS 0 * redS 1 := by
    rw [Matrix.mul_assoc, mul_vecMulVec_eq, mul_vecMulVec_eq, vecMulVec_mul_eq, vecMulVec_mul_eq]
    have hc : redS 0 *ᵥ redS 1 *ᵥ redCol 0 = redCol 1 := by
      ext k; fin_cases k <;> norm_num [redS, redCol, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    have hr : redRow 1 ᵥ* redS 0 ᵥ* redS 1 = redRow 0 := by
      ext k; fin_cases k <;> norm_num [redS, redRow, Matrix.vecMul, dotProduct, Fin.sum_univ_six]
    rw [hc, hr]
  have h10 : redS 1 * redS 0 * Matrix.vecMulVec (redCol 1) (redRow 1) =
      Matrix.vecMulVec (redCol 0) (redRow 0) * redS 1 * redS 0 := by
    rw [Matrix.mul_assoc, mul_vecMulVec_eq, mul_vecMulVec_eq, vecMulVec_mul_eq, vecMulVec_mul_eq]
    have hc : redS 1 *ᵥ redS 0 *ᵥ redCol 1 = redCol 0 := by
      ext k; fin_cases k <;> norm_num [redS, redCol, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    have hr : redRow 0 ᵥ* redS 1 ᵥ* redS 0 = redRow 1 := by
      ext k; fin_cases k <;> norm_num [redS, redRow, Matrix.vecMul, dotProduct, Fin.sum_univ_six]
    rw [hc, hr]
  have h12 : redS 1 * redS 2 * Matrix.vecMulVec (redCol 1) (redRow 1) =
      Matrix.vecMulVec (redCol 2) (redRow 2) * redS 1 * redS 2 := by
    rw [Matrix.mul_assoc, mul_vecMulVec_eq, mul_vecMulVec_eq, vecMulVec_mul_eq, vecMulVec_mul_eq]
    have hc : redS 1 *ᵥ redS 2 *ᵥ redCol 1 = redCol 2 := by
      ext k; fin_cases k <;> norm_num [redS, redCol, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    have hr : redRow 2 ᵥ* redS 1 ᵥ* redS 2 = redRow 1 := by
      ext k; fin_cases k <;> norm_num [redS, redRow, Matrix.vecMul, dotProduct, Fin.sum_univ_six]
    rw [hc, hr]
  have h21 : redS 2 * redS 1 * Matrix.vecMulVec (redCol 2) (redRow 2) =
      Matrix.vecMulVec (redCol 1) (redRow 1) * redS 2 * redS 1 := by
    rw [Matrix.mul_assoc, mul_vecMulVec_eq, mul_vecMulVec_eq, vecMulVec_mul_eq, vecMulVec_mul_eq]
    have hc : redS 2 *ᵥ redS 1 *ᵥ redCol 2 = redCol 1 := by
      ext k; fin_cases k <;> norm_num [redS, redCol, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    have hr : redRow 1 ᵥ* redS 2 ᵥ* redS 1 = redRow 2 := by
      ext k; fin_cases k <;> norm_num [redS, redRow, Matrix.vecMul, dotProduct, Fin.sum_univ_six]
    rw [hc, hr]
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hij (by decide)
    | exact h01
    | exact h10
    | exact h12
    | exact h21

/-- Hypothesis-sharpness witness on Krammer's `B_4` reducibility hyperbola `t q^3 = -1`: at
`q = 2` and `t = -1 / 8` over `ℚ`, all four eigenvalue inequalities `q ≠ 1`, `1 ≠ -q`,
`1 ≠ t q^2`, and `-q ≠ t q^2` hold, yet there exists a valid monoid extension
`Φ : SingularBraidMonoid 4 →* Matrix (StrandPair 4) (StrandPair 4) ℚ` of `lkbRep q t` that is not
of the three-parameter form `lkbSingularExtThreeParam q t a b c`. -/
theorem exists_lkb_extension_not_three_param_four_at_reducibility_locus :
    let q : ℚˣ := Units.mk0 2 (by norm_num)
    let t : ℚˣ := Units.mk0 (-1 / 8) (by norm_num)
    (q : ℚ) ≠ 1 ∧ (1 : ℚ) ≠ -(q : ℚ) ∧ (1 : ℚ) ≠ (t : ℚ) * (q : ℚ) ^ 2 ∧
      -(q : ℚ) ≠ (t : ℚ) * (q : ℚ) ^ 2 ∧ (t : ℚ) * (q : ℚ) ^ 3 = -1 ∧
      ∃ Φ : SingularBraidMonoid 4 →* Matrix (StrandPair 4) (StrandPair 4) ℚ,
        IsBraidRepExtension (lkbRep q t) Φ ∧
          ¬ ∃ a b c : ℚ, Φ = lkbSingularExtThreeParam q t a b c := by
  intro q t
  refine ⟨by norm_num [q], by norm_num [q], by norm_num [q, t], by norm_num [q, t],
    by norm_num [q, t], ?_⟩
  let tf : Fin 3 → Matrix (Fin 6) (Fin 6) ℚ := fun i ↦ Matrix.vecMulVec (redCol i) (redRow i)
  have hS_eq : ∀ i : Fin 3, (lkbRepFour q t (sigma i) : Matrix (Fin 6) (Fin 6) ℚ) = redS i :=
    fun i ↦ by simpa [q, t, lkbMatrixFour_redS] using coe_lkbRepFour_sigma q t i
  let Φ_fin : SingularBraidMonoid 4 →* Matrix (Fin 6) (Fin 6) ℚ :=
    SingularBraidMonoid.liftOfBraid (lkbRepFour q t) tf
      (fun {i j} hij ↦ by
        dsimp only [tf]; rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_mul_vecMulVec,
          red_disjoint_dot i j hij, red_disjoint_dot j i hij.symm]; simp)
      (fun {i j} hij ↦ by simpa only [tf, hS_eq j] using red_disjoint_comm i j hij)
      (fun i ↦ by simpa only [tf, hS_eq i] using red_self_comm i)
      (fun {i j} hij ↦ by simpa only [tf, hS_eq i, hS_eq j] using red_braid_comm i j hij)
  let rSymm := Matrix.reindexRingEquiv ℚ strandPairFourEquiv
  let Φ : SingularBraidMonoid 4 →* Matrix (StrandPair 4) (StrandPair 4) ℚ :=
    rSymm.toMonoidHom.comp Φ_fin
  refine ⟨Φ, ?_, ?_⟩
  · rw [isBraidRepExtension_iff_sigma]; intro i
    change rSymm (Φ_fin (SingularBraidMonoid.sigma i)) = lkbRep q t (sigma i)
    rw [SingularBraidMonoid.liftOfBraid_sigma, coe_lkbRep_sigma, coe_lkbRepFour_sigma]
    ext p r; simp [rSymm, lkbMatrixFour_def]
  · rintro ⟨a, b, c, habc⟩
    let rEq := Matrix.reindexRingEquiv ℚ strandPairFourEquiv.symm
    have htau0 : tf 0 = rEq (lkbSingularExtThreeParam q t a b c (SingularBraidMonoid.tau 0)) := by
      simpa [Φ, Φ_fin, rSymm, rEq] using
        congrArg rEq (DFunLike.congr_fun habc (SingularBraidMonoid.tau 0))
    have hS0_re : rEq (lkbMatrix (q : ℚ) (t : ℚ) 0) = redS 0 := by
      ext i j; simp [q, t, rEq, ← lkbMatrixFour_redS]
    have hmul : tf 0 * redS 0 = a • (redS 0 * redS 0) + b • 1 + c • redS 0 := by
      have h1 := congrArg (fun M ↦ M * redS 0) htau0
      have h2 : tf 0 * redS 0 =
          rEq (a • (lkbMatrix (q : ℚ) (t : ℚ) 0 * lkbMatrix (q : ℚ) (t : ℚ) 0) +
            b • 1 + c • lkbMatrix (q : ℚ) (t : ℚ) 0) := by
        calc
          tf 0 * redS 0 =
              rEq (a • lkbMatrix (q : ℚ) (t : ℚ) 0 + b • lkbInvMatrix q t 0 + c • 1) *
                rEq (lkbMatrix (q : ℚ) (t : ℚ) 0) := by
            simpa only [lkbSingularExtThreeParam_tau, hS0_re] using h1
          _ = rEq ((a • lkbMatrix (q : ℚ) (t : ℚ) 0 + b • lkbInvMatrix q t 0 + c • 1) *
                lkbMatrix (q : ℚ) (t : ℚ) 0) := (map_mul rEq _ _).symm
          _ = rEq (a • (lkbMatrix (q : ℚ) (t : ℚ) 0 * lkbMatrix (q : ℚ) (t : ℚ) 0) +
                b • 1 + c • lkbMatrix (q : ℚ) (t : ℚ) 0) := by
            simp only [add_mul, smul_mul_assoc, one_mul, lkbInvMatrix_mul_lkbMatrix]
      have hlin : ∀ (s : ℚ) (M : Matrix (StrandPair 4) (StrandPair 4) ℚ),
          rEq (s • M) = s • rEq M := fun s M ↦ by ext i j; rfl
      rw [h2, map_add, map_add, hlin, hlin, hlin, map_mul, map_one, hS0_re]
    have he55 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℚ ↦ M 5 5) hmul
    have he25 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℚ ↦ M 2 5) hmul
    norm_num [tf, redS, redCol, redRow, Matrix.vecMulVec_apply, Matrix.mul_apply, Fin.sum_univ_six,
      Matrix.one_apply] at he55 he25

end UniquenessAndClassification

end Papers.arxiv_2403_00516
