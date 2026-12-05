module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. Bekbaev, "On finite dimensional algebras
   with only trivial derivations(automorphisms) and simple algebras", arXiv:2403.15104,
   https://arxiv.org/abs/2403.15104. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_15104/README.md.
-/

public import Papers.arxiv_2403_15104.Defs

import PaperLib.Algebra.TwoDimAlgebra.CanonicalForms
import PaperLib.Algebra.TwoDimAlgebra.ClassificationCharNe
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_15104.Automorphisms
import Papers.arxiv_2403_15104.Derivations

/-!
# Classification of Two-Dimensional Algebras in Characteristic `≠ 2, 3` (`arXiv:2403.15104`)

Section 7 (`Char ≠ 2, 3`) of U. Bekbaev (`arXiv:2403.15104`): coordinate criteria
(`hasTrivDer_structMatrix_iff`, `hasTrivAut_structMatrix_iff`), family characterizations for
`mscPaperA2`–`mscPaperA12`, classifications (`thm_7_1_iff`, `thm_7_4_iff`,
`thm_7_11_charNe_inclusion`, `thm_7_11_charNe_ssubset`, `thm_7_11_charNe_diff_iff`), and Case-2
refutations over `ℚ` (`thm_7_1_uniqueness_refuted`, `thm_7_4_uniqueness_refuted`,
`thm_7_7_refuted`, `cor_7_10_refuted`) corresponding to `main.tex`
lines 257–312, 418–458, 573–629, 752–791, and 797–828.

## Formalization Notes

- Uniqueness (`"only one"`) in Theorems 7.1, 7.4, and Corollary 7.10 fails over `ℚ`
  (`A₃(0,1,0) ≅ A₃(0,4,0)`, `A₁₁(2) ≅ A₁₁(4)`, `A₁₂(1) ≅ A₁₂(4)`).
- Theorem 7.7 and Corollary 7.10 include non-simple `A₂(0, 1, 1)` over `ℚ`, and Theorem 7.7
  excludes simple `A₃(1/2, -1, 1/2)` over `ℚ`.
-/

public section

namespace Papers.arxiv_2403_15104

open TwoDimAlgebra TwoDimAlgebra.StructMatrix

/-! ### 1. Exact Two-Dimensional Derivation and Automorphism Criteria -/

private lemma algStruct_to_mat_der_iff {R : Type*} [CommRing R] (M : StructMatrix R)
    (D : Matrix (Fin 2) (Fin 2) R) :
    (∀ i : Fin 2, D * leftMulMat (structMatrixToAlgStruct M) i =
        leftMulMat (structMatrixToAlgStruct M) i * D +
        ∑ j : Fin 2, D j i • leftMulMat (structMatrixToAlgStruct M) j) ↔
      (D 0 0 * M.α₁ + D 1 0 * (M.α₂ + M.α₃) - D 0 1 * M.β₁ = 0 ∧
       (2 * D 0 0 - D 1 1) * M.β₁ + D 1 0 * (M.β₂ + M.β₃ - M.α₁) = 0 ∧
       D 0 1 * M.α₁ + D 1 1 * M.α₂ + D 1 0 * M.α₄ - D 0 1 * M.β₂ = 0 ∧
       D 0 1 * M.β₁ + D 0 0 * M.β₂ + D 1 0 * M.β₄ - D 1 0 * M.α₂ = 0 ∧
       D 0 1 * M.α₁ + D 1 1 * M.α₃ + D 1 0 * M.α₄ - D 0 1 * M.β₃ = 0 ∧
       D 0 1 * M.β₁ + D 0 0 * M.β₃ + D 1 0 * M.β₄ - D 1 0 * M.α₃ = 0 ∧
       (2 * D 1 1 - D 0 0) * M.α₄ + D 0 1 * (M.α₂ + M.α₃ - M.β₄) = 0 ∧
       D 0 1 * (M.β₂ + M.β₃) + D 1 1 * M.β₄ - D 1 0 * M.α₄ = 0) := by
  constructor
  · intro h
    have mk (i k j : Fin 2) :
        D k 0 * structMatrixToAlgStruct M (i, j, 0) +
          D k 1 * structMatrixToAlgStruct M (i, j, 1) =
        structMatrixToAlgStruct M (i, 0, k) * D 0 j +
          structMatrixToAlgStruct M (i, 1, k) * D 1 j +
        (D 0 i * structMatrixToAlgStruct M (0, j, k) +
          D 1 i * structMatrixToAlgStruct M (1, j, k)) := by
      have hi := congrFun (congrFun (h i) k) j
      simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        leftMulMat_apply, Fin.sum_univ_two] at hi
      exact hi
    have e00 := mk 0 0 0; have e01 := mk 0 1 0; have e02 := mk 0 0 1; have e03 := mk 0 1 1
    have e10 := mk 1 0 0; have e11 := mk 1 1 0; have e12 := mk 1 0 1; have e13 := mk 1 1 1
    simp only [structMatrixToAlgStruct_000, structMatrixToAlgStruct_010,
      structMatrixToAlgStruct_100, structMatrixToAlgStruct_110, structMatrixToAlgStruct_001,
      structMatrixToAlgStruct_011, structMatrixToAlgStruct_101,
      structMatrixToAlgStruct_111] at e00 e01 e02 e03 e10 e11 e12 e13
    exact ⟨by linear_combination -e00, by linear_combination -e01,
      by linear_combination -e02, by linear_combination -e03,
      by linear_combination -e10, by linear_combination -e11,
      by linear_combination -e12, by linear_combination -e13⟩
  · rintro ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩
    have mk_eq (i k j : Fin 2)
        (h : D k 0 * structMatrixToAlgStruct M (i, j, 0) +
            D k 1 * structMatrixToAlgStruct M (i, j, 1) =
          structMatrixToAlgStruct M (i, 0, k) * D 0 j +
            structMatrixToAlgStruct M (i, 1, k) * D 1 j +
          (D 0 i * structMatrixToAlgStruct M (0, j, k) +
            D 1 i * structMatrixToAlgStruct M (1, j, k))) :
        (D * leftMulMat (structMatrixToAlgStruct M) i) k j =
          (leftMulMat (structMatrixToAlgStruct M) i * D +
            ∑ r : Fin 2, D r i • leftMulMat (structMatrixToAlgStruct M) r) k j := by
      simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        leftMulMat_apply, Fin.sum_univ_two]
      exact h
    refine fun i ↦ Matrix.ext ?_
    revert i
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩ <;> rw [Fin.forall_fin_two] <;> refine ⟨?_, ?_⟩ <;>
      rw [Fin.forall_fin_two] <;> refine ⟨?_, ?_⟩ <;> refine mk_eq _ _ _ ?_
    · rw [structMatrixToAlgStruct_000, structMatrixToAlgStruct_001, structMatrixToAlgStruct_010,
        structMatrixToAlgStruct_100]; linear_combination -e1
    · rw [structMatrixToAlgStruct_010, structMatrixToAlgStruct_011, structMatrixToAlgStruct_000,
        structMatrixToAlgStruct_110]; linear_combination -e3
    · rw [structMatrixToAlgStruct_000, structMatrixToAlgStruct_001, structMatrixToAlgStruct_011,
        structMatrixToAlgStruct_101]; linear_combination -e2
    · rw [structMatrixToAlgStruct_010, structMatrixToAlgStruct_011, structMatrixToAlgStruct_001,
        structMatrixToAlgStruct_111]; linear_combination -e4
    · rw [structMatrixToAlgStruct_100, structMatrixToAlgStruct_101, structMatrixToAlgStruct_110,
        structMatrixToAlgStruct_000]; linear_combination -e5
    · rw [structMatrixToAlgStruct_110, structMatrixToAlgStruct_111, structMatrixToAlgStruct_100,
        structMatrixToAlgStruct_010]; linear_combination -e7
    · rw [structMatrixToAlgStruct_100, structMatrixToAlgStruct_101, structMatrixToAlgStruct_111,
        structMatrixToAlgStruct_001]; linear_combination -e6
    · rw [structMatrixToAlgStruct_110, structMatrixToAlgStruct_111, structMatrixToAlgStruct_101,
        structMatrixToAlgStruct_011]; linear_combination -e8

/-- Exact coordinate criterion for `M.Alg` to have only trivial derivations. -/
theorem hasTrivDer_structMatrix_iff {R : Type*} [CommRing R] (M : StructMatrix R) :
    HasTrivDer R M.Alg ↔
      ∀ a b c d : R,
        a * M.α₁ + c * (M.α₂ + M.α₃) - b * M.β₁ = 0 →
        (2 * a - d) * M.β₁ + c * (M.β₂ + M.β₃ - M.α₁) = 0 →
        b * M.α₁ + d * M.α₂ + c * M.α₄ - b * M.β₂ = 0 →
        b * M.β₁ + a * M.β₂ + c * M.β₄ - c * M.α₂ = 0 →
        b * M.α₁ + d * M.α₃ + c * M.α₄ - b * M.β₃ = 0 →
        b * M.β₁ + a * M.β₃ + c * M.β₄ - c * M.α₃ = 0 →
        (2 * d - a) * M.α₄ + b * (M.α₂ + M.α₃ - M.β₄) = 0 →
        b * (M.β₂ + M.β₃) + d * M.β₄ - c * M.α₄ = 0 →
        a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  rw [← hasTrivDer_congr (structMatrixAlgEquiv M),
    hasTrivDer_iff_forall_matrix_eq_zero (structMatrixToAlgStruct M)]
  refine ⟨fun h a b c d h1 h2 h3 h4 h5 h6 h7 h8 ↦ ?_, fun h D hD ↦ ?_⟩
  · have hc (i j : Fin 2) := congrFun (congrFun (h (Matrix.of ![![a, b], ![c, d]])
      ((algStruct_to_mat_der_iff M _).mpr ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩)) i) j
    exact ⟨by simpa using hc 0 0, by simpa using hc 0 1,
      by simpa using hc 1 0, by simpa using hc 1 1⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := (algStruct_to_mat_der_iff M D).mp hD
    obtain ⟨ha, hb, hc, hd⟩ := h (D 0 0) (D 0 1) (D 1 0) (D 1 1) h1 h2 h3 h4 h5 h6 h7 h8
    ext i j; fin_cases i <;> fin_cases j <;> assumption

private lemma changeBasis_gl2Mk_eq_iff {F : Type*} [Field F] (M N : StructMatrix F)
    (a b c d : F) (hdet : a * d - b * c ≠ 0) :
    M.changeBasis (gl2Mk a b c d hdet) = N ↔
      M.mkVec a c * M.mkVec a c = N.α₁ • M.mkVec a c + N.β₁ • M.mkVec b d ∧
      M.mkVec a c * M.mkVec b d = N.α₂ • M.mkVec a c + N.β₂ • M.mkVec b d ∧
      M.mkVec b d * M.mkVec a c = N.α₃ • M.mkVec a c + N.β₃ • M.mkVec b d ∧
      M.mkVec b d * M.mkVec b d = N.α₄ • M.mkVec a c + N.β₄ • M.mkVec b d := by
  have hcoord (p : M.Alg) (x y : F) :
      ((d * p.fst - b * p.snd) * (a * d - b * c)⁻¹ = x ∧
       (-c * p.fst + a * p.snd) * (a * d - b * c)⁻¹ = y) ↔
        p = x • M.mkVec a c + y • M.mkVec b d := by
    rw [Alg.ext_iff]; simp only [add_fst, add_snd, smul_fst, smul_snd, mkVec_fst, mkVec_snd]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
    · have hc1 := (mul_inv_eq_iff_eq_mul₀ hdet).mp h1
      have hc2 := (mul_inv_eq_iff_eq_mul₀ hdet).mp h2
      exact ⟨mul_left_cancel₀ hdet (by linear_combination a * hc1 + b * hc2),
        mul_left_cancel₀ hdet (by linear_combination c * hc1 + d * hc2)⟩
    · rw [h1, h2]; constructor <;> exact (mul_inv_eq_iff_eq_mul₀ hdet).mpr (by ring)
  have hf (x₁ y₁ x₂ y₂ : F) : (M.mkVec x₁ y₁ * M.mkVec x₂ y₂).fst =
      M.α₁ * x₁ * x₂ + M.α₂ * x₁ * y₂ + M.α₃ * y₁ * x₂ + M.α₄ * y₁ * y₂ := by simp; ring
  have hs (x₁ y₁ x₂ y₂ : F) : (M.mkVec x₁ y₁ * M.mkVec x₂ y₂).snd =
      M.β₁ * x₁ * x₂ + M.β₂ * x₁ * y₂ + M.β₃ * y₁ * x₂ + M.β₄ * y₁ * y₂ := by simp; ring
  rw [StructMatrix.ext_iff, changeBasis_gl2Mk_α₁, changeBasis_gl2Mk_α₂, changeBasis_gl2Mk_α₃,
    changeBasis_gl2Mk_α₄, changeBasis_gl2Mk_β₁, changeBasis_gl2Mk_β₂, changeBasis_gl2Mk_β₃,
    changeBasis_gl2Mk_β₄, ← hf a c a c, ← hs a c a c, ← hf a c b d, ← hs a c b d, ← hf b d a c,
    ← hs b d a c, ← hf b d b d, ← hs b d b d, ← hcoord (M.mkVec a c * M.mkVec a c) N.α₁ N.β₁,
    ← hcoord (M.mkVec a c * M.mkVec b d) N.α₂ N.β₂, ← hcoord (M.mkVec b d * M.mkVec a c) N.α₃ N.β₃,
    ← hcoord (M.mkVec b d * M.mkVec b d) N.α₄ N.β₄]; tauto

private def castAlgEquiv {F : Type*} [CommRing F] {M N : StructMatrix F} (h : M = N) :
    M.Alg ≃ₙₐ[F] N.Alg where
  toFun u := ⟨u.fst, u.snd⟩; invFun u := ⟨u.fst, u.snd⟩
  left_inv _ := rfl; right_inv _ := rfl
  map_mul' _ _ := by cases h; rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl

private lemma gl2_det {F : Type*} [Field F] (g : GL (Fin 2) F) :
    g 0 0 * g 1 1 - g 0 1 * g 1 0 ≠ 0 := by
  simpa [Matrix.det_fin_two] using Matrix.GeneralLinearGroup.det_ne_zero g
private lemma gl2_ext_eq {F : Type*} [Field F] {g : GL (Fin 2) F} {a b c d : F}
    (ha : g 0 0 = a) (hb : g 0 1 = b) (hc : g 1 0 = c) (hd : g 1 1 = d)
    (hdet : a * d - b * c ≠ 0) : g = gl2Mk a b c d hdet := by
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]
private lemma gl2_eq_one {F : Type*} [Field F] {g : GL (Fin 2) F}
    (ha : g 0 0 = 1) (hb : g 0 1 = 0) (hc : g 1 0 = 0) (hd : g 1 1 = 1) : g = 1 := by
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]
private lemma gl2_eq_mk {F : Type*} [Field F] (g : GL (Fin 2) F) :
    g = gl2Mk (g 0 0) (g 0 1) (g 1 0) (g 1 1) (gl2_det g) := gl2_ext_eq rfl rfl rfl rfl (gl2_det g)

private lemma hasTrivAut_iff_forall_changeBasis_eq_one {F : Type*} [Field F] (M : StructMatrix F) :
    HasTrivAut F M.Alg ↔ ∀ g : GL (Fin 2) F, M.changeBasis g = M → g = 1 := by
  rw [hasTrivAut_iff]; constructor
  · intro h g hg; have he := h ((M.changeBasisAlgEquiv g).trans (castAlgEquiv hg))
    have hs (u : M.Alg) : (M.changeBasisAlgEquiv g).symm ⟨u.fst, u.snd⟩ = u :=
      congrArg (·.symm u) he
    exact gl2_eq_one
      (by simpa using congrArg Alg.fst (hs M.e₁)) (by simpa using congrArg Alg.fst (hs M.e₂))
      (by simpa using congrArg Alg.snd (hs M.e₁)) (by simpa using congrArg Alg.snd (hs M.e₂))
  · intro h φ
    let mkM (f : M.Alg ≃ₙₐ[F] M.Alg) : Matrix (Fin 2) (Fin 2) F := Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then (f M.e₁).fst else (f M.e₂).fst)
      else (if j = 0 then (f M.e₁).snd else (f M.e₂).snd)
    have hlin (f : M.Alg ≃ₙₐ[F] M.Alg) (u : M.Alg) : f u = u.fst • f M.e₁ + u.snd • f M.e₂ := by
      conv_lhs => rw [show u = u.fst • M.e₁ + u.snd • M.e₂ by ext <;> simp]
      simp [map_add, map_smul]
    have hmul (f₁ f₂ : M.Alg ≃ₙₐ[F] M.Alg) (hf : ∀ u, f₁ (f₂ u) = u) : mkM f₁ * mkM f₂ = 1 := by
      have h1 := hf M.e₁; have h2 := hf M.e₂; rw [hlin f₁] at h1 h2
      ext i j; fin_cases i <;> fin_cases j <;>
        [simpa [mkM, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using congrArg Alg.fst h1;
         simpa [mkM, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using congrArg Alg.fst h2;
         simpa [mkM, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using congrArg Alg.snd h1;
         simpa [mkM, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using congrArg Alg.snd h2]
    let g : GL (Fin 2) F :=
      ⟨mkM φ.symm, mkM φ, hmul _ _ φ.symm_apply_apply, hmul _ _ φ.apply_symm_apply⟩
    have hm (u v : M.Alg) (x y : F) (huv : u * v = x • M.e₁ + y • M.e₂) :
        φ.symm u * φ.symm v = x • φ.symm M.e₁ + y • φ.symm M.e₂ := by
      simpa [map_mul, map_add, map_smul] using congrArg φ.symm huv
    have hcb : M.changeBasis g = M := by
      rw [gl2_eq_mk g, changeBasis_gl2Mk_eq_iff,
        show M.mkVec (g 0 0) (g 1 0) = φ.symm M.e₁ by ext <;> simp [g, mkM],
        show M.mkVec (g 0 1) (g 1 1) = φ.symm M.e₂ by ext <;> simp [g, mkM]]
      exact ⟨hm _ _ M.α₁ M.β₁ (by ext <;> simp), hm _ _ M.α₂ M.β₂ (by ext <;> simp),
        hm _ _ M.α₃ M.β₃ (by ext <;> simp), hm _ _ M.α₄ M.β₄ (by ext <;> simp)⟩
    have hc (i j : Fin 2) :=
      congrArg (fun x : GL (Fin 2) F ↦ x.val i j) (by rw [h g hcb, inv_one] : g⁻¹ = 1)
    have he1 : φ M.e₁ = M.e₁ :=
      Alg.ext (by simpa [g, mkM] using hc 0 0) (by simpa [g, mkM] using hc 1 0)
    have he2 : φ M.e₂ = M.e₂ :=
      Alg.ext (by simpa [g, mkM] using hc 0 1) (by simpa [g, mkM] using hc 1 1)
    exact NonUnitalAlgEquiv.ext fun u ↦ by
      rw [NonUnitalAlgEquiv.one_apply, hlin φ u, he1, he2]; ext <;> simp

/-- Exact coordinate criterion for `M.Alg` to have only trivial automorphisms. -/
theorem hasTrivAut_structMatrix_iff {F : Type*} [Field F] (M : StructMatrix F) :
    HasTrivAut F M.Alg ↔
      ∀ (a b c d : F), a * d - b * c ≠ 0 →
        M.mkVec a c * M.mkVec a c = M.α₁ • M.mkVec a c + M.β₁ • M.mkVec b d →
        M.mkVec a c * M.mkVec b d = M.α₂ • M.mkVec a c + M.β₂ • M.mkVec b d →
        M.mkVec b d * M.mkVec a c = M.α₃ • M.mkVec a c + M.β₃ • M.mkVec b d →
        M.mkVec b d * M.mkVec b d = M.α₄ • M.mkVec a c + M.β₄ • M.mkVec b d →
        a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1 := by
  rw [hasTrivAut_iff_forall_changeBasis_eq_one]
  refine ⟨fun h a b c d hdet h1 h2 h3 h4 ↦ ?_, fun h g hg ↦ ?_⟩
  · have hc (i j : Fin 2) := congrArg (fun x : GL (Fin 2) F ↦ x.val i j)
      (h _ ((changeBasis_gl2Mk_eq_iff M M a b c d hdet).mpr ⟨h1, h2, h3, h4⟩))
    exact ⟨by simpa using hc 0 0, by simpa using hc 0 1,
      by simpa using hc 1 0, by simpa using hc 1 1⟩
  · rw [gl2_eq_mk g, changeBasis_gl2Mk_eq_iff] at hg
    obtain ⟨ha, hb, hc, hd⟩ := h _ _ _ _ (gl2_det g) hg.1 hg.2.1 hg.2.2.1 hg.2.2.2
    exact gl2_eq_one ha hb hc hd

private lemma changeBasis_eq_self_upper_of_rightTrace {F : Type*} [Field F] {M N : StructMatrix F}
    {g : GL (Fin 2) F} (hg : M.changeBasis g = N) (hMr1 : M.rightTrace₁ = 1)
    (hMr2 : M.rightTrace₂ = 0) (hNr1 : N.rightTrace₁ = 1) (hNr2 : N.rightTrace₂ = 0) :
    g 0 0 = 1 ∧ g 0 1 = 0 ∧ g 1 1 ≠ 0 := by
  have h1 : g 0 0 = 1 := by
    simpa [rightTrace₁_changeBasis, hMr1, hMr2, hNr1] using congrArg StructMatrix.rightTrace₁ hg
  have h2 : g 0 1 = 0 := by
    simpa [rightTrace₂_changeBasis, hMr1, hMr2, hNr2] using congrArg StructMatrix.rightTrace₂ hg
  exact ⟨h1, h2, by simpa [h1, h2] using gl2_det g⟩

private lemma changeBasis_eq_self_upper_of_leftTrace {F : Type*} [Field F] {M N : StructMatrix F}
    {g : GL (Fin 2) F} (hg : M.changeBasis g = N) (hMl1 : M.leftTrace₁ = 1)
    (hMl2 : M.leftTrace₂ = 0) (hNl1 : N.leftTrace₁ = 1) (hNl2 : N.leftTrace₂ = 0) :
    g 0 0 = 1 ∧ g 0 1 = 0 ∧ g 1 1 ≠ 0 := by
  have h1 : g 0 0 = 1 := by
    simpa [leftTrace₁_changeBasis, hMl1, hMl2, hNl1] using congrArg StructMatrix.leftTrace₁ hg
  have h2 : g 0 1 = 0 := by
    simpa [leftTrace₂_changeBasis, hMl1, hMl2, hNl2] using congrArg StructMatrix.leftTrace₂ hg
  exact ⟨h1, h2, by simpa [h1, h2] using gl2_det g⟩

/-! ### 2. Predicates for `A₁₀`, Section 7 Family Lists, and Family Characterizations -/

section FamilyConditions

/-- Non-root condition for `(β₁ t³ - 3t - 1)(β₁ t² + β₁ t + 1)(β₁² t³ + 6β₁ t² + 3β₁ t + β₁ - 2)`
over `K`. -/
def a10PolyNoRoot (K : Type*) [CommRing K] (β₁ : K) : Prop :=
  ¬ ∃ t : K, (β₁ * t ^ 3 - 3 * t - 1) * (β₁ * t ^ 2 + β₁ * t + 1) *
    (β₁ ^ 2 * t ^ 3 + 6 * β₁ * t ^ 2 + 3 * β₁ * t + β₁ - 2) = 0

/-- Definitional unfolding of `a10PolyNoRoot`. -/
theorem a10PolyNoRoot_def (K : Type*) [CommRing K] (β₁ : K) :
    a10PolyNoRoot K β₁ =
      (¬ ∃ t : K, (β₁ * t ^ 3 - 3 * t - 1) * (β₁ * t ^ 2 + β₁ * t + 1) *
        (β₁ ^ 2 * t ^ 3 + 6 * β₁ * t ^ 2 + 3 * β₁ * t + β₁ - 2) = 0) := (rfl)

@[simp] theorem a10PolyNoRoot_iff {K : Type*} [CommRing K] {β₁ : K} :
    a10PolyNoRoot K β₁ ↔
      ¬ ∃ t : K, (β₁ * t ^ 3 - 3 * t - 1) * (β₁ * t ^ 2 + β₁ * t + 1) *
        (β₁ ^ 2 * t ^ 3 + 6 * β₁ * t ^ 2 + 3 * β₁ * t + β₁ - 2) = 0 := Iff.rfl

/-- First rational parameter equation `β₁ = (2d + 1)² / (d² + d + 1)` for `A₁₀(β₁)`. -/
def HasA10AutEq1 (K : Type*) [Field K] (β₁ : K) : Prop :=
  ∃ d : K, d ^ 2 + d + 1 ≠ 0 ∧ β₁ = (2 * d + 1) ^ 2 / (d ^ 2 + d + 1)

/-- Definitional unfolding of `HasA10AutEq1`. -/
theorem hasA10AutEq1_def (K : Type*) [Field K] (β₁ : K) :
    HasA10AutEq1 K β₁ =
      (∃ d : K, d ^ 2 + d + 1 ≠ 0 ∧ β₁ = (2 * d + 1) ^ 2 / (d ^ 2 + d + 1)) := (rfl)

@[simp] theorem hasA10AutEq1_iff {K : Type*} [Field K] {β₁ : K} :
    HasA10AutEq1 K β₁ ↔
      ∃ d : K, d ^ 2 + d + 1 ≠ 0 ∧ β₁ = (2 * d + 1) ^ 2 / (d ^ 2 + d + 1) := Iff.rfl

/-- Second rational parameter equation `β₁ = (2d + 1)²(d - 1) / d³` for `A₁₀(β₁)`. -/
def HasA10AutEq2 (K : Type*) [Field K] (β₁ : K) : Prop :=
  ∃ d : K, d ≠ 0 ∧ β₁ = (2 * d + 1) ^ 2 * (d - 1) / d ^ 3

/-- Definitional unfolding of `HasA10AutEq2`. -/
theorem hasA10AutEq2_def (K : Type*) [Field K] (β₁ : K) :
    HasA10AutEq2 K β₁ = (∃ d : K, d ≠ 0 ∧ β₁ = (2 * d + 1) ^ 2 * (d - 1) / d ^ 3) := (rfl)

@[simp] theorem hasA10AutEq2_iff {K : Type*} [Field K] {β₁ : K} :
    HasA10AutEq2 K β₁ ↔ ∃ d : K, d ≠ 0 ∧ β₁ = (2 * d + 1) ^ 2 * (d - 1) / d ^ 3 := Iff.rfl

/-- Membership in the Theorem 7.1 list (`Char ≠ 2, 3`) of trivial-derivation representatives. -/
def InThm7_1List (K : Type*) [Field K] (M : StructMatrix K) : Prop :=
  (∃ α₁ α₂ α₄ β₁ : K, Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA1 α₁ α₂ α₄ β₁).Alg)) ∨
  (∃ α₁ α₄ β₂ : K, α₄ ≠ 0 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA2 α₁ α₄ β₂).Alg)) ∨
  (∃ α₁ α₄ β₂ : K, α₄ ≠ 0 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA3 α₁ α₄ β₂).Alg)) ∨
  (∃ β₁ β₂ : K, Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA4 β₁ β₂).Alg)) ∨
  (∃ α₁ α₄ : K, α₄ ≠ 0 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA6 α₁ α₄).Alg)) ∨
  (∃ α₁ α₄ : K, α₄ ≠ 0 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA7 α₁ α₄).Alg)) ∨
  (∃ β₁ : K, Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA8 β₁).Alg)) ∨
  (∃ β₁ : K, a10PolyNoRoot K β₁ ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA10 β₁).Alg)) ∨
  (∃ β₁ : K, (¬ ∃ t : K, β₁ - t ^ 3 = 0) ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA11 β₁).Alg)) ∨
  (∃ β₁ : K, β₁ ≠ 0 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA12 β₁).Alg))

/-- Definitional unfolding of `InThm7_1List`. -/
theorem inThm7_1List_def (K : Type*) [Field K] (M : StructMatrix K) :
    InThm7_1List K M =
      ((∃ α₁ α₂ α₄ β₁ : K, Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA1 α₁ α₂ α₄ β₁).Alg)) ∨
      (∃ α₁ α₄ β₂ : K, α₄ ≠ 0 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA2 α₁ α₄ β₂).Alg)) ∨
      (∃ α₁ α₄ β₂ : K, α₄ ≠ 0 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA3 α₁ α₄ β₂).Alg)) ∨
      (∃ β₁ β₂ : K, Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA4 β₁ β₂).Alg)) ∨
      (∃ α₁ α₄ : K, α₄ ≠ 0 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA6 α₁ α₄).Alg)) ∨
      (∃ α₁ α₄ : K, α₄ ≠ 0 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA7 α₁ α₄).Alg)) ∨
      (∃ β₁ : K, Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA8 β₁).Alg)) ∨
      (∃ β₁ : K, a10PolyNoRoot K β₁ ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA10 β₁).Alg)) ∨
      (∃ β₁ : K, (¬ ∃ t : K, β₁ - t ^ 3 = 0) ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA11 β₁).Alg)) ∨
      (∃ β₁ : K, β₁ ≠ 0 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA12 β₁).Alg))) := (rfl)

/-- Membership in the Theorem 7.4 list (`Char ≠ 2, 3`) of trivial-automorphism representatives. -/
def InThm7_4List (K : Type*) [Field K] (M : StructMatrix K) : Prop :=
  (∃ α₁ α₂ α₄ β₁ : K, Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA1 α₁ α₂ α₄ β₁).Alg)) ∨
  (∃ α₁ α₄ β₂ : K, α₄ ≠ 0 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA2 α₁ α₄ β₂).Alg)) ∨
  (∃ β₁ β₂ : K, Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA4 β₁ β₂).Alg)) ∨
  (∃ α₁ α₄ : K, α₄ ≠ 0 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA6 α₁ α₄).Alg)) ∨
  (∃ β₁ : K, Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA8 β₁).Alg)) ∨
  (∃ β₁ : K, a10PolyNoRoot K β₁ ∧ ¬ HasA10AutEq1 K β₁ ∧ ¬ HasA10AutEq2 K β₁ ∧
    Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA10 β₁).Alg)) ∨
  (∃ β₁ : K, (¬ ∃ t : K, β₁ - t ^ 3 = 0) ∧ β₁ ≠ 0 ∧ (∀ d : K, d ^ 3 = 1 → d = 1) ∧
    Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA11 β₁).Alg))

/-- Definitional unfolding of `InThm7_4List`. -/
theorem inThm7_4List_def (K : Type*) [Field K] (M : StructMatrix K) :
    InThm7_4List K M =
      ((∃ α₁ α₂ α₄ β₁ : K, Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA1 α₁ α₂ α₄ β₁).Alg)) ∨
      (∃ α₁ α₄ β₂ : K, α₄ ≠ 0 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA2 α₁ α₄ β₂).Alg)) ∨
      (∃ β₁ β₂ : K, Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA4 β₁ β₂).Alg)) ∨
      (∃ α₁ α₄ : K, α₄ ≠ 0 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA6 α₁ α₄).Alg)) ∨
      (∃ β₁ : K, Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA8 β₁).Alg)) ∨
      (∃ β₁ : K, a10PolyNoRoot K β₁ ∧ ¬ HasA10AutEq1 K β₁ ∧ ¬ HasA10AutEq2 K β₁ ∧
        Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA10 β₁).Alg)) ∨
      (∃ β₁ : K, (¬ ∃ t : K, β₁ - t ^ 3 = 0) ∧ β₁ ≠ 0 ∧ (∀ d : K, d ^ 3 = 1 → d = 1) ∧
        Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA11 β₁).Alg))) := (rfl)

/-- Membership in the literal Theorem 7.7 list (`Char ≠ 2, 3`) of simple representatives. -/
def InThm7_7List (K : Type*) [Field K] (M : StructMatrix K) : Prop :=
  (∃ α₁ α₂ α₄ β₁ : K, (β₁ ≠ 2 * α₁ + α₂ ∨ α₄ ≠ -α₁ - 2 * α₂) ∧
    Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA1 α₁ α₂ α₄ β₁).Alg)) ∨
  (∃ α₁ α₄ β₂ : K, α₄ ≠ 0 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA2 α₁ α₄ β₂).Alg)) ∨
  (∃ α₁ α₄ β₂ : K, ((β₂ ≠ 1 - α₁ ∧ α₄ ≠ 0) ∨
      (β₂ = 1 - α₁ ∧ α₄ ≠ 0 ∧ α₁ ≠ 1 ∧ α₁ ≠ (1 : K) / 2)) ∧
    Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA3 α₁ α₄ β₂).Alg)) ∨
  (∃ β₁ β₂ : K, (β₂ ≠ 1 ∨ (β₁ ≠ -((1 : K) / 4) ∧ β₂ = 1)) ∧
    Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA4 β₁ β₂).Alg)) ∨
  (∃ α₁ α₄ : K, α₄ ≠ 0 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA6 α₁ α₄).Alg)) ∨
  (∃ α₁ α₄ : K, α₄ ≠ 0 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA7 α₁ α₄).Alg)) ∨
  (∃ β₁ : K, Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA8 β₁).Alg)) ∨
  (∃ β₁ : K, a10PolyNoRoot K β₁ ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA10 β₁).Alg)) ∨
  (∃ β₁ : K, (¬ ∃ t : K, β₁ - t ^ 3 = 0) ∧ β₁ ≠ 0 ∧
    Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA11 β₁).Alg)) ∨
  (∃ β₁ : K, β₁ ≠ 0 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA12 β₁).Alg))

/-- Definitional unfolding of `InThm7_7List`. -/
theorem inThm7_7List_def (K : Type*) [Field K] (M : StructMatrix K) :
    InThm7_7List K M =
      ((∃ α₁ α₂ α₄ β₁ : K, (β₁ ≠ 2 * α₁ + α₂ ∨ α₄ ≠ -α₁ - 2 * α₂) ∧
        Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA1 α₁ α₂ α₄ β₁).Alg)) ∨
      (∃ α₁ α₄ β₂ : K, α₄ ≠ 0 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA2 α₁ α₄ β₂).Alg)) ∨
      (∃ α₁ α₄ β₂ : K, ((β₂ ≠ 1 - α₁ ∧ α₄ ≠ 0) ∨
          (β₂ = 1 - α₁ ∧ α₄ ≠ 0 ∧ α₁ ≠ 1 ∧ α₁ ≠ (1 : K) / 2)) ∧
        Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA3 α₁ α₄ β₂).Alg)) ∨
      (∃ β₁ β₂ : K, (β₂ ≠ 1 ∨ (β₁ ≠ -((1 : K) / 4) ∧ β₂ = 1)) ∧
        Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA4 β₁ β₂).Alg)) ∨
      (∃ α₁ α₄ : K, α₄ ≠ 0 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA6 α₁ α₄).Alg)) ∨
      (∃ α₁ α₄ : K, α₄ ≠ 0 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA7 α₁ α₄).Alg)) ∨
      (∃ β₁ : K, Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA8 β₁).Alg)) ∨
      (∃ β₁ : K, a10PolyNoRoot K β₁ ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA10 β₁).Alg)) ∨
      (∃ β₁ : K, (¬ ∃ t : K, β₁ - t ^ 3 = 0) ∧ β₁ ≠ 0 ∧
        Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA11 β₁).Alg)) ∨
      (∃ β₁ : K, β₁ ≠ 0 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA12 β₁).Alg))) := (rfl)

/-- Membership in the literal Corollary 7.10 list (`Char ≠ 2, 3`). -/
def InCor7_10List (K : Type*) [Field K] (M : StructMatrix K) : Prop :=
  (∃ α₁ α₂ α₄ β₁ : K, (β₁ ≠ 2 * α₁ + α₂ ∨ α₄ ≠ -α₁ - 2 * α₂) ∧
    Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA1 α₁ α₂ α₄ β₁).Alg)) ∨
  (∃ α₁ α₄ β₂ : K, α₄ ≠ 0 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA2 α₁ α₄ β₂).Alg)) ∨
  (∃ β₁ β₂ : K, (β₂ ≠ 1 ∨ (β₁ ≠ -((1 : K) / 4) ∧ β₂ = 1)) ∧
    Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA4 β₁ β₂).Alg)) ∨
  (∃ α₁ α₄ : K, α₄ ≠ 0 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA6 α₁ α₄).Alg)) ∨
  (∃ β₁ : K, Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA8 β₁).Alg)) ∨
  (∃ β₁ : K, a10PolyNoRoot K β₁ ∧ ¬ HasA10AutEq1 K β₁ ∧ ¬ HasA10AutEq2 K β₁ ∧
    Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA10 β₁).Alg)) ∨
  (∃ β₁ : K, (¬ ∃ t : K, β₁ - t ^ 3 = 0) ∧ β₁ ≠ 0 ∧ (∀ d : K, d ^ 3 = 1 → d = 1) ∧
    Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA11 β₁).Alg))

/-- Definitional unfolding of `InCor7_10List`. -/
theorem inCor7_10List_def (K : Type*) [Field K] (M : StructMatrix K) :
    InCor7_10List K M =
      ((∃ α₁ α₂ α₄ β₁ : K, (β₁ ≠ 2 * α₁ + α₂ ∨ α₄ ≠ -α₁ - 2 * α₂) ∧
        Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA1 α₁ α₂ α₄ β₁).Alg)) ∨
      (∃ α₁ α₄ β₂ : K, α₄ ≠ 0 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA2 α₁ α₄ β₂).Alg)) ∨
      (∃ β₁ β₂ : K, (β₂ ≠ 1 ∨ (β₁ ≠ -((1 : K) / 4) ∧ β₂ = 1)) ∧
        Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA4 β₁ β₂).Alg)) ∨
      (∃ α₁ α₄ : K, α₄ ≠ 0 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA6 α₁ α₄).Alg)) ∨
      (∃ β₁ : K, Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA8 β₁).Alg)) ∨
      (∃ β₁ : K, a10PolyNoRoot K β₁ ∧ ¬ HasA10AutEq1 K β₁ ∧ ¬ HasA10AutEq2 K β₁ ∧
        Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA10 β₁).Alg)) ∨
      (∃ β₁ : K, (¬ ∃ t : K, β₁ - t ^ 3 = 0) ∧ β₁ ≠ 0 ∧ (∀ d : K, d ^ 3 = 1 → d = 1) ∧
        Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA11 β₁).Alg))) := (rfl)

/-- Membership in the Theorem 7.11 (`Char ≠ 2, 3`) list for `𝒜_{2,triv.der} \ 𝒜_{2,triv.aut}`. -/
def InThm7_11CharNeList (K : Type*) [Field K] (M : StructMatrix K) : Prop :=
  (∃ α₁ α₄ β₂ : K, α₄ ≠ 0 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA3 α₁ α₄ β₂).Alg)) ∨
  (∃ α₁ α₄ : K, α₄ ≠ 0 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA7 α₁ α₄).Alg)) ∨
  (∃ β₁ : K, a10PolyNoRoot K β₁ ∧ (HasA10AutEq1 K β₁ ∨ HasA10AutEq2 K β₁) ∧
    Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA10 β₁).Alg)) ∨
  (∃ β₁ : K, (¬ ∃ t : K, β₁ - t ^ 3 = 0) ∧ β₁ ≠ 0 ∧ (∃ d : K, d ≠ 1 ∧ d ^ 3 = 1) ∧
    Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA11 β₁).Alg)) ∨
  (∃ β₁ : K, β₁ ≠ 0 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA12 β₁).Alg))

/-- Definitional unfolding of `InThm7_11CharNeList`. -/
theorem inThm7_11CharNeList_def (K : Type*) [Field K] (M : StructMatrix K) :
    InThm7_11CharNeList K M =
      ((∃ α₁ α₄ β₂ : K, α₄ ≠ 0 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA3 α₁ α₄ β₂).Alg)) ∨
      (∃ α₁ α₄ : K, α₄ ≠ 0 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA7 α₁ α₄).Alg)) ∨
      (∃ β₁ : K, a10PolyNoRoot K β₁ ∧ (HasA10AutEq1 K β₁ ∨ HasA10AutEq2 K β₁) ∧
        Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA10 β₁).Alg)) ∨
      (∃ β₁ : K, (¬ ∃ t : K, β₁ - t ^ 3 = 0) ∧ β₁ ≠ 0 ∧ (∃ d : K, d ≠ 1 ∧ d ^ 3 = 1) ∧
        Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA11 β₁).Alg)) ∨
      (∃ β₁ : K, β₁ ≠ 0 ∧ Nonempty (M.Alg ≃ₙₐ[K] (mscPaperA12 β₁).Alg))) := (rfl)

end FamilyConditions

section FamilyDerivationsAndAuts

variable {K : Type*} [Field K]

private lemma eq_zero_of_mul_right {x y : K} (hy : y ≠ 0) (h : x * y = 0) : x = 0 :=
  (mul_eq_zero.mp h).resolve_right hy

private lemma not_hasTrivDer_stratumII_alpha2_alpha4_zero {M : StructMatrix K}
    (hα₂ : M.α₂ = 0) (hα₃ : M.α₃ = 0) (hα₄ : M.α₄ = 0) (hβ₄ : M.β₄ = 0) :
    ¬ HasTrivDer K M.Alg := by
  rw [hasTrivDer_structMatrix_iff]; intro h; by_cases hβ₁ : M.β₁ = 0
  · refine one_ne_zero (h 0 0 0 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).2.2.2 <;> simp [hα₂, hα₃, hα₄, hβ₄, hβ₁]
  · refine one_ne_zero (h 0 0 1 ((M.β₂ + M.β₃ - M.α₁) / M.β₁) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).2.2.1 <;>
      simp [hα₂, hα₃, hα₄, hβ₄]; field_simp [hβ₁]; ring

private lemma not_hasTrivAut_of_diag_flip {M : StructMatrix K} (h2 : (2 : K) ≠ 0)
    (h11 : M.β₁ = 0) (h12 : M.α₂ = 0) (h21 : M.α₃ = 0) (h22 : M.β₄ = 0) :
    ¬ HasTrivAut K M.Alg := by
  rw [hasTrivAut_structMatrix_iff]; intro h; exact h2 (by linear_combination -(h 1 0 0 (-1)
    (by norm_num) (by ext <;> simp [h11]) (by ext <;> simp [h12]) (by ext <;> simp [h21])
    (by ext <;> simp [h22])).2.2.2)

private lemma not_hasTrivAut_of_upper_flip {M : StructMatrix K} (h2 : (2 : K) ≠ 0)
    (h11 : M.α₁ = 0) (h12 : M.β₂ = 0) (h21 : M.β₃ = 0) (h22 : M.α₄ = 0) :
    ¬ HasTrivAut K M.Alg := by
  rw [hasTrivAut_structMatrix_iff]; intro h; exact h2 (by linear_combination -(h (-1) 0 0 1
    (by norm_num) (by ext <;> simp [h11]) (by ext <;> simp [h12]) (by ext <;> simp [h21])
    (by ext <;> simp [h22])).1)

private lemma not_hasTrivAut_stratumII_alpha4_zero {M : StructMatrix K} (h2 : (2 : K) ≠ 0)
    (hα₂ : M.α₂ = 0) (hα₃ : M.α₃ = 0) (hα₄ : M.α₄ = 0) (hβ₄ : M.β₄ = 0) :
    ¬ HasTrivAut K M.Alg := by
  by_cases hβ₁ : M.β₁ = 0
  · exact not_hasTrivAut_of_diag_flip h2 hβ₁ hα₂ hα₃ hβ₄
  · rw [hasTrivAut_structMatrix_iff]; intro h; set k := M.β₂ + M.β₃ - M.α₁
    by_cases hk1 : 1 + k / M.β₁ = 0
    · have hk' : k = -M.β₁ := by rw [(div_eq_iff hβ₁).mp (eq_neg_of_add_eq_zero_right hk1)]; ring
      refine h2 (by linear_combination (h 1 0 2 (-1) (by norm_num) ?_ ?_ ?_ ?_).2.2.1) <;>
        ext <;> simp [hα₂, hα₃, hα₄, hβ₄]; dsimp [k] at hk'; linear_combination 2 * hk'
    · refine one_ne_zero (h 1 0 1 (1 + k / M.β₁) (by simpa using hk1) ?_ ?_ ?_ ?_).2.2.1 <;>
        ext <;> simp [hα₂, hα₃, hα₄, hβ₄]; dsimp [k]; field_simp [hβ₁]; ring

private lemma mscPaperA1_hasTrivDer' (α₁ α₂ α₄ β₁ : K) :
    HasTrivDer K (mscPaperA1 α₁ α₂ α₄ β₁).Alg :=
  (hasTrivDer_congr (structMatrixAlgEquiv _)).mp (mscPaperA1_hasTrivDer α₁ α₂ α₄ β₁)
private lemma mscPaperA1_hasTrivAut' (α₁ α₂ α₄ β₁ : K) :
    HasTrivAut K (mscPaperA1 α₁ α₂ α₄ β₁).Alg :=
  (hasTrivAut_congr (structMatrixAlgEquiv _)).mp (mscPaperA1_hasTrivAut α₁ α₂ α₄ β₁)
private lemma upper_rt {M : StructMatrix K} (h1 : M.rightTrace₁ = 1 := by simp [rightTrace₁_def])
    (h2 : M.rightTrace₂ = 0 := by simp [rightTrace₂_def]) :
    ∀ g : GL (Fin 2) K, M.changeBasis g = M → g 0 0 = 1 ∧ g 0 1 = 0 ∧ g 1 1 ≠ 0 :=
  fun _ hg ↦ changeBasis_eq_self_upper_of_rightTrace hg h1 h2 h1 h2
private lemma upper_lt {M : StructMatrix K} (h1 : M.leftTrace₁ = 1 := by simp [leftTrace₁_def])
    (h2 : M.leftTrace₂ = 0 := by simp [leftTrace₂_def]) :
    ∀ g : GL (Fin 2) K, M.changeBasis g = M → g 0 0 = 1 ∧ g 0 1 = 0 ∧ g 1 1 ≠ 0 :=
  fun _ hg ↦ changeBasis_eq_self_upper_of_leftTrace hg h1 h2 h1 h2

private lemma hasTrivAut_upper_of_alpha2_zero {M : StructMatrix K}
    (hup : ∀ g : GL (Fin 2) K, M.changeBasis g = M → g 0 0 = 1 ∧ g 0 1 = 0 ∧ g 1 1 ≠ 0)
    (hα₂ : M.α₂ = 0) (hβ₁ : M.β₁ = 1) (hα₄ : M.α₄ ≠ 0) : HasTrivAut K M.Alg := by
  rw [hasTrivAut_iff_forall_changeBasis_eq_one]; intro g hg; obtain ⟨ha, hb, hd⟩ := hup g hg
  have hdet : 1 * g 1 1 - 0 * g 1 0 ≠ 0 := by simpa using hd
  have hgmk := gl2_ext_eq ha hb rfl rfl hdet
  have hα₂' := congrArg StructMatrix.α₂ hg; rw [hgmk, changeBasis_gl2Mk_α₂, hα₂, zero_mul] at hα₂'
  have hc : g 1 0 = 0 := eq_zero_of_mul_right (pow_ne_zero 2 hd) <| eq_zero_of_mul_right hα₄ <|
    by linear_combination (mul_eq_zero.mp hα₂').resolve_right (inv_ne_zero hdet)
  have hβ₁' := congrArg StructMatrix.β₁ hg; rw [hgmk, changeBasis_gl2Mk_β₁, hc, hβ₁] at hβ₁'
  exact gl2_eq_one ha hb hc (by simpa using congrArg Inv.inv hβ₁')

private lemma hasTrivAut_upper_of_alpha1_zero {M : StructMatrix K} (h2 : (2 : K) ≠ 0)
    (hup : ∀ g : GL (Fin 2) K, M.changeBasis g = M → g 0 0 = 1 ∧ g 0 1 = 0 ∧ g 1 1 ≠ 0)
    (hα₁ : M.α₁ = 0) (hα₂ : M.α₂ = 1) (hα₃ : M.α₃ = 1) (hα₄ : M.α₄ = 0) :
    HasTrivAut K M.Alg := by
  rw [hasTrivAut_iff_forall_changeBasis_eq_one]; intro g hg; obtain ⟨ha, hb, hd⟩ := hup g hg
  have hdet : 1 * g 1 1 - 0 * g 1 0 ≠ 0 := by simpa using hd
  have hgmk := gl2_ext_eq ha hb rfl rfl hdet
  have hα₂' := congrArg StructMatrix.α₂ hg
  rw [hgmk, changeBasis_gl2Mk_α₂, hα₁, hα₂, hα₃, hα₄] at hα₂'
  have hd1 : g 1 1 = 1 :=
    mul_left_cancel₀ hd (by linear_combination (mul_inv_eq_iff_eq_mul₀ hdet).mp hα₂')
  have hα₁' := congrArg StructMatrix.α₁ hg
  rw [hgmk, changeBasis_gl2Mk_α₁, hd1, hα₁, hα₂, hα₃, hα₄,
    show (1 : K) * 1 - 0 * g 1 0 = 1 by ring, inv_one] at hα₁'
  exact gl2_eq_one ha hb (eq_zero_of_mul_right h2 (by linear_combination hα₁' : g 1 0 * 2 = 0)) hd1

private lemma hasTrivDer_stratumII_iff {M : StructMatrix K} (h2 : (2 : K) ≠ 0)
    (hα₂ : M.α₂ = 0) (hα₃ : M.α₃ = 0) (hβ₄ : M.β₄ = 0)
    (htr : M.rightTrace₁ = 1 ∨ M.leftTrace₁ = 1) : HasTrivDer K M.Alg ↔ M.α₄ ≠ 0 := by
  refine ⟨fun h h0 ↦ not_hasTrivDer_stratumII_alpha2_alpha4_zero hα₂ hα₃ h0 hβ₄ h, fun hα₄ ↦ ?_⟩
  rw [hasTrivDer_structMatrix_iff]; intro a b c d h1 _ h3 h4 h5 h6 h7 h8
  have ⟨ha, hb⟩ : a = 0 ∧ b = 0 := by
    rcases htr with hr | hl <;> [rw [rightTrace₁_def] at hr; rw [leftTrace₁_def] at hl]
    · exact ⟨by linear_combination h1 + h6 - a * hr - c * (hα₂ + hβ₄),
        by linear_combination h3 + h8 - b * hr - d * (hα₂ + hβ₄)⟩
    · exact ⟨by linear_combination h1 + h4 - a * hl - c * (hα₃ + hβ₄),
        by linear_combination h5 + h8 - b * hl - d * (hα₃ + hβ₄)⟩
  exact ⟨ha, hb, eq_zero_of_mul_right hα₄
      (by linear_combination -h8 + (M.β₂ + M.β₃) * hb + d * hβ₄),
    eq_zero_of_mul_right (mul_ne_zero h2 hα₄)
      (by linear_combination h7 + M.α₄ * ha - (M.α₂ + M.α₃ - M.β₄) * hb)⟩

private lemma hasTrivDer_antiDiag_one (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {M : StructMatrix K}
    (hα₁ : M.α₁ = 0) (hα₂ : M.α₂ = 1) (hα₃ : M.α₃ = 1) (hα₄ : M.α₄ = 0) (hβ₄ : M.β₄ = -1)
    (hβ : M.β₂ = 1 ∨ M.β₃ = 1) : HasTrivDer K M.Alg := by
  rw [hasTrivDer_structMatrix_iff]; intro a b c d h1 _ h3' h4 h5 h6 h7 _
  have hb : b = 0 := eq_zero_of_mul_right h3
    (by linear_combination h7 - (2 * d - a) * hα₄ - b * (hα₂ + hα₃ - hβ₄) : b * 3 = 0)
  have hc : c = 0 := eq_zero_of_mul_right h2
    (by linear_combination h1 - a * hα₁ - c * hα₂ - c * hα₃ + M.β₁ * hb : c * 2 = 0)
  rcases hβ with hβ₂ | hβ₃
  · exact ⟨by linear_combination h4 - M.β₁ * hb - a * hβ₂ - c * hβ₄ + c * hα₂ + 2 * hc, hb, hc,
      by linear_combination h3' - b * hα₁ - d * hα₂ - c * hα₄ + b * hβ₂ + hb⟩
  · exact ⟨by linear_combination h6 - M.β₁ * hb - a * hβ₃ - c * hβ₄ + c * hα₃ + 2 * hc, hb, hc,
      by linear_combination h5 - b * hα₁ - d * hα₃ - c * hα₄ + b * hβ₃ + hb⟩

/-- `mscPaperA2 α₁ α₄ β₂` has only trivial derivations iff `α₄ ≠ 0` (`Char ≠ 2`). -/
theorem hasTrivDer_mscPaperA2_iff (h2 : (2 : K) ≠ 0) (α₁ α₄ β₂ : K) :
    HasTrivDer K (mscPaperA2 α₁ α₄ β₂).Alg ↔ α₄ ≠ 0 := by
  rw [hasTrivDer_stratumII_iff h2] <;> simp [rightTrace₁_def]

/-- `mscPaperA2 α₁ α₄ β₂` has only trivial automorphisms iff `α₄ ≠ 0` (`Char ≠ 2`). -/
theorem hasTrivAut_mscPaperA2_iff (h2 : (2 : K) ≠ 0) (α₁ α₄ β₂ : K) :
    HasTrivAut K (mscPaperA2 α₁ α₄ β₂).Alg ↔ α₄ ≠ 0 :=
  ⟨fun haut h0 ↦ not_hasTrivAut_stratumII_alpha4_zero h2 (M := mscPaperA2 α₁ α₄ β₂)
      (by simp) (by simp) (by simp [h0]) (by simp) haut,
    fun hα₄ ↦ hasTrivAut_upper_of_alpha2_zero upper_rt (by simp) (by simp) (by simpa using hα₄)⟩

/-- `mscPaperA3 α₁ α₄ β₂` has only trivial derivations iff `α₄ ≠ 0` (`Char ≠ 2`). -/
theorem hasTrivDer_mscPaperA3_iff (h2 : (2 : K) ≠ 0) (α₁ α₄ β₂ : K) :
    HasTrivDer K (mscPaperA3 α₁ α₄ β₂).Alg ↔ α₄ ≠ 0 := by
  rw [hasTrivDer_stratumII_iff h2] <;> simp [rightTrace₁_def]

/-- `mscPaperA3 α₁ α₄ β₂` always admits a nontrivial involution automorphism (`Char ≠ 2`). -/
theorem not_hasTrivAut_mscPaperA3 (h2 : (2 : K) ≠ 0) (α₁ α₄ β₂ : K) :
    ¬ HasTrivAut K (mscPaperA3 α₁ α₄ β₂).Alg :=
  not_hasTrivAut_of_diag_flip h2 (by simp) (by simp) (by simp) (by simp)

/-- `mscPaperA4 β₁ β₂` always has only trivial derivations (`Char ≠ 2, 3`). -/
theorem hasTrivDer_mscPaperA4 (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (β₁ β₂ : K) :
    HasTrivDer K (mscPaperA4 β₁ β₂).Alg :=
  hasTrivDer_antiDiag_one h2 h3 (by simp) (by simp) (by simp) (by simp) (by simp) (.inr (by simp))

/-- `mscPaperA4 β₁ β₂` always has only trivial automorphisms (`Char ≠ 2`). -/
theorem hasTrivAut_mscPaperA4 (h2 : (2 : K) ≠ 0) (β₁ β₂ : K) :
    HasTrivAut K (mscPaperA4 β₁ β₂).Alg :=
  hasTrivAut_upper_of_alpha1_zero h2 upper_rt (by simp) (by simp) (by simp) (by simp)

/-- `mscPaperA6 α₁ α₄` has only trivial derivations iff `α₄ ≠ 0` (`Char ≠ 2`). -/
theorem hasTrivDer_mscPaperA6_iff (h2 : (2 : K) ≠ 0) (α₁ α₄ : K) :
    HasTrivDer K (mscPaperA6 α₁ α₄).Alg ↔ α₄ ≠ 0 := by
  rw [hasTrivDer_stratumII_iff h2] <;> simp [leftTrace₁_def]

/-- `mscPaperA6 α₁ α₄` has only trivial automorphisms iff `α₄ ≠ 0` (`Char ≠ 2`). -/
theorem hasTrivAut_mscPaperA6_iff (h2 : (2 : K) ≠ 0) (α₁ α₄ : K) :
    HasTrivAut K (mscPaperA6 α₁ α₄).Alg ↔ α₄ ≠ 0 :=
  ⟨fun haut h0 ↦ not_hasTrivAut_stratumII_alpha4_zero h2 (M := mscPaperA6 α₁ α₄)
      (by simp) (by simp) (by simp [h0]) (by simp) haut,
    fun hα₄ ↦ hasTrivAut_upper_of_alpha2_zero upper_lt (by simp) (by simp) (by simpa using hα₄)⟩

/-- `mscPaperA7 α₁ α₄` has only trivial derivations iff `α₄ ≠ 0` (`Char ≠ 2`). -/
theorem hasTrivDer_mscPaperA7_iff (h2 : (2 : K) ≠ 0) (α₁ α₄ : K) :
    HasTrivDer K (mscPaperA7 α₁ α₄).Alg ↔ α₄ ≠ 0 := by
  rw [hasTrivDer_stratumII_iff h2] <;> simp [leftTrace₁_def]

/-- `mscPaperA7 α₁ α₄` always admits a nontrivial involution automorphism (`Char ≠ 2`). -/
theorem not_hasTrivAut_mscPaperA7 (h2 : (2 : K) ≠ 0) (α₁ α₄ : K) :
    ¬ HasTrivAut K (mscPaperA7 α₁ α₄).Alg :=
  not_hasTrivAut_of_diag_flip h2 (by simp) (by simp) (by simp) (by simp)

/-- `mscPaperA8 β₁` always has only trivial derivations (`Char ≠ 2, 3`). -/
theorem hasTrivDer_mscPaperA8 (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (β₁ : K) :
    HasTrivDer K (mscPaperA8 β₁).Alg :=
  hasTrivDer_antiDiag_one h2 h3 (by simp) (by simp) (by simp) (by simp) (by simp) (.inl (by simp))

/-- `mscPaperA8 β₁` always has only trivial automorphisms (`Char ≠ 2`). -/
theorem hasTrivAut_mscPaperA8 (h2 : (2 : K) ≠ 0) (β₁ : K) :
    HasTrivAut K (mscPaperA8 β₁).Alg :=
  hasTrivAut_upper_of_alpha1_zero h2 upper_lt (by simp) (by simp) (by simp) (by simp)

/-- `mscPaperA11 β₁` has only trivial derivations iff `β₁ ≠ 0` (`Char ≠ 3`). -/
theorem hasTrivDer_mscPaperA11_iff (h3 : (3 : K) ≠ 0) (β₁ : K) :
    HasTrivDer K (mscPaperA11 β₁).Alg ↔ β₁ ≠ 0 := by
  rw [hasTrivDer_structMatrix_iff]; simp only [mscPaperA11_entries]; constructor
  · refine fun h h0 ↦ one_ne_zero (h 0 1 0 0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).2.1 <;> ((try rw [h0]); ring)
  · intro hβ₁ a b c d h1 h2' h3' _ _ _ h7 _
    have hd : d = 0 :=
      eq_zero_of_mul_right (mul_ne_zero h3 hβ₁) (by linear_combination h2' + 2 * β₁ * h7)
    exact ⟨by linear_combination -h7 + 2 * hd,
      eq_zero_of_mul_right hβ₁ (by linear_combination -h1), by linear_combination h3', hd⟩

/-- `mscPaperA11 β₁` has only trivial automorphisms iff `β₁ - t³ = 0` has no root, `β₁ ≠ 0`,
and `d³ = 1 → d = 1` (`Char ≠ 2`). -/
theorem hasTrivAut_mscPaperA11_iff (h2 : (2 : K) ≠ 0) (β₁ : K) :
    HasTrivAut K (mscPaperA11 β₁).Alg ↔
      (¬ ∃ t : K, β₁ - t ^ 3 = 0) ∧ β₁ ≠ 0 ∧ (∀ d : K, d ^ 3 = 1 → d = 1) := by
  rw [hasTrivAut_structMatrix_iff]; constructor
  · intro h
    have hβ₁ : β₁ ≠ 0 := by rintro rfl; exact h2 (by linear_combination -(h 1 0 0 (-1)
      (by norm_num) (by ext <;> simp) (by ext <;> simp) (by ext <;> simp) (by ext <;> simp)).2.2.2)
    refine ⟨?_, hβ₁, fun d hd3 ↦ ?_⟩
    · rintro ⟨t, ht⟩
      have ht0 : t ≠ 0 := fun ht0 ↦ hβ₁ (by rw [ht0] at ht; linear_combination ht)
      refine one_ne_zero (h 0 t⁻¹ t 0 (by simp [inv_mul_cancel₀ ht0]) ?_ ?_ ?_ ?_).1.symm <;>
        ext <;> simp <;> field_simp [ht0] <;> first | linear_combination -ht | linear_combination ht
    · have hd0 : d ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hd3, h0]; ring)
      refine (h d 0 0 (d ^ 2) (by simpa [pow_succ] using pow_ne_zero 3 hd0) ?_ ?_ ?_ ?_).1 <;>
        ext <;> simp only [mul_fst, mul_snd, smul_fst, smul_snd, add_fst, add_snd,
          mkVec_fst, mkVec_snd, mscPaperA11_entries] <;> first | ring1 | linear_combination d * hd3
  · rintro ⟨hno, hβ₁, hcube⟩ a b c d hdet h1 h2' _ h4
    simp only [Alg.ext_iff, add_fst, add_snd, mul_fst, mul_snd, smul_fst, smul_snd,
      mkVec_fst, mkVec_snd, mscPaperA11_entries, zero_mul, one_mul, add_zero, zero_add] at h1 h2' h4
    have hd_eq : d = a ^ 2 := (mul_left_cancel₀ hβ₁ (by linear_combination h1.2)).symm
    rcases mul_eq_zero.mp (by linear_combination h4.1 - (d + a ^ 2) * hd_eq :
        a * (a ^ 3 - 1) = 0) with rfl | ha3
    · have hb0 : b ≠ 0 := fun h0 ↦ hdet (by simp [h0])
      have hbc := eq_zero_of_mul_right hβ₁ ((mul_eq_zero.mp (by linear_combination h1.1 -
        (c + β₁ * b ^ 2) * (by linear_combination -h4.2 : c = β₁ * b ^ 2) :
          b * ((β₁ * b ^ 3 - 1) * β₁) = 0)).resolve_left hb0)
      exact (hno ⟨b⁻¹, by field_simp [hb0]; linear_combination hbc⟩).elim
    · have ha1 : a = 1 := hcube a (sub_eq_zero.mp ha3); have hd1 : d = 1 := by rw [hd_eq, ha1]; ring
      exact ⟨ha1, (mul_eq_zero.mp (by simpa [ha1] using h2'.2)).resolve_left hβ₁,
        by simpa [hd1] using h2'.1, hd1⟩

/-- `mscPaperA12 β₁` has only trivial derivations iff `β₁ ≠ 0` (`Char ≠ 2, 3`). -/
theorem hasTrivDer_mscPaperA12_iff (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (β₁ : K) :
    HasTrivDer K (mscPaperA12 β₁).Alg ↔ β₁ ≠ 0 := by
  rw [hasTrivDer_structMatrix_iff]; simp only [mscPaperA12_entries]; constructor
  · refine fun h h0 ↦ one_ne_zero (h 1 0 0 0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).1 <;> ((try rw [h0]); ring)
  · intro hβ₁ a b c d _ h2' h3' h4 _ _ h7 _
    have hb : b = 0 := eq_zero_of_mul_right h3 (by linear_combination h7 : b * 3 = 0)
    have hd : d = 0 := by linear_combination h3'
    exact ⟨eq_zero_of_mul_right (mul_ne_zero h2 hβ₁) (by linear_combination h2' + β₁ * hd), hb,
      eq_zero_of_mul_right h2 (by linear_combination -h4 + β₁ * hb : c * 2 = 0), hd⟩

/-- `mscPaperA12 β₁` always admits a nontrivial involution automorphism (`Char ≠ 2`). -/
theorem not_hasTrivAut_mscPaperA12 (h2 : (2 : K) ≠ 0) (β₁ : K) :
    ¬ HasTrivAut K (mscPaperA12 β₁).Alg :=
  not_hasTrivAut_of_upper_flip h2 (by simp) (by simp) (by simp) (by simp)

/-- Exact characterization of trivial derivations for `mscPaperA10 β₁` (`Char ≠ 2, 3`):
`HasTrivDer K (mscPaperA10 β₁).Alg ↔ β₁ ≠ 0 ∧ β₁ ≠ 4`. -/
theorem hasTrivDer_mscPaperA10_iff (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (β₁ : K) :
    HasTrivDer K (mscPaperA10 β₁).Alg ↔ β₁ ≠ 0 ∧ β₁ ≠ 4 := by
  rw [hasTrivDer_structMatrix_iff]; simp only [mscPaperA10_entries]; constructor
  · refine fun h ↦ ⟨fun h0 ↦ ?_, fun h4 ↦ ?_⟩
    · refine one_ne_zero (h 3 1 0 0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).2.1 <;> ((try rw [h0]); ring)
    · refine one_ne_zero (h (-1) 1 2 (-2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).2.1 <;> ((try rw [h4]); ring)
  · rintro ⟨hβ0, hβ4⟩ a b c d h1 h2' h3' _ _ _ h7 _
    have hdc : d = -c := by linear_combination h3'
    have h2a : 2 * a = -c := by
      linear_combination
        (eq_zero_of_mul_right hβ0 (by linear_combination h2' : (2 * a - d) * β₁ = 0)) + hdc
    have hbc : 2 * b = c := sub_eq_zero.mp (eq_zero_of_mul_right h3
      (by linear_combination 2 * h7 + h2a - 4 * hdc : (2 * b - c) * 3 = 0))
    have hb : b = 0 :=
      eq_zero_of_mul_right (sub_ne_zero.mpr hβ4.symm) (by linear_combination h1 + 2 * hbc)
    have hc : c = 0 := by linear_combination -hbc + 2 * hb
    rw [hc, neg_zero] at h2a hdc
    exact ⟨eq_zero_of_mul_right h2 (by linear_combination h2a), hb, hc, hdc⟩

/-- `a10PolyNoRoot K β₁` implies `HasTrivDer K (mscPaperA10 β₁).Alg` (`Char ≠ 2, 3`). -/
theorem hasTrivDer_mscPaperA10_of_noRoot (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {β₁ : K}
    (hno : a10PolyNoRoot K β₁) : HasTrivDer K (mscPaperA10 β₁).Alg :=
  (hasTrivDer_mscPaperA10_iff h2 h3 β₁).mpr ⟨fun h0 ↦ hno ⟨-(3 : K)⁻¹, by
    rw [h0]; simp [mul_inv_cancel₀ h3]⟩, fun h4 ↦ hno ⟨1, by rw [h4]; ring⟩⟩

private lemma not_hasTrivAut_mscPaperA10_of_eq1 {β₁ : K} (hβ0 : β₁ ≠ 0)
    (heq1 : HasA10AutEq1 K β₁) : ¬ HasTrivAut K (mscPaperA10 β₁).Alg := by
  rcases heq1 with ⟨d, hd, hβeq⟩
  have hsq : β₁ * (d ^ 2 + d + 1) = (2 * d + 1) ^ 2 := by rw [hβeq, div_mul_cancel₀ _ hd]
  have h2d1 : 2 * d + 1 ≠ 0 := fun h0 ↦ hβ0 (by rw [hβeq, h0]; ring)
  rw [hasTrivAut_structMatrix_iff]; intro h; let b := -(2 * d + 1) / β₁
  have hdet : (-d - 1) * d - b * (2 * d + 1) ≠ 0 := by
    rw [show (-d - 1) * d - b * (2 * d + 1) = 1 by
      dsimp [b]; field_simp [hβ0]; linear_combination -hsq]
    exact one_ne_zero
  refine h2d1 (h (-d - 1) b (2 * d + 1) d hdet ?_ ?_ ?_ ?_).2.2.1 <;> ext <;>
    simp only [mul_fst, mul_snd, smul_fst, smul_snd, add_fst, add_snd,
      mkVec_fst, mkVec_snd, mscPaperA10_entries] <;> (try (dsimp [b]; field_simp [hβ0])) <;>
    first | ring1 | linear_combination hsq | linear_combination -hsq | linear_combination β₁ * hsq

private lemma not_hasTrivAut_mscPaperA10_of_eq2 {β₁ : K} (hβ0 : β₁ ≠ 0)
    (heq2 : HasA10AutEq2 K β₁) : ¬ HasTrivAut K (mscPaperA10 β₁).Alg := by
  rcases heq2 with ⟨d, hd0, hβeq⟩; set u := 2 * d + 1
  have hu : u ≠ 0 := fun h0 ↦ hβ0 (by rw [hβeq, h0]; ring)
  have hd1 : d - 1 ≠ 0 := fun h0 ↦ hβ0 (by rw [hβeq, h0]; ring)
  rw [hasTrivAut_structMatrix_iff]; intro h; set b := -d * (d + 1) / u; set c := u * (d - 1) / d
  have hdet : -d * d - b * c ≠ 0 := by
    rw [show -d * d - b * c = -1 by dsimp [b, c]; field_simp [hd0, hu]; ring]
    exact neg_ne_zero.mpr one_ne_zero
  have hc0 : c * d = 0 * d := by
    refine congrArg (· * d) (h (-d) b c d hdet ?_ ?_ ?_ ?_).2.2.1 <;>
      ext <;> (simp [b, c, hβeq]; field_simp [hd0, hu]; ring)
  dsimp [c] at hc0; rw [div_mul_cancel₀ _ hd0, zero_mul] at hc0
  exact (mul_eq_zero.mp hc0).elim hu hd1

/-- Exact characterization of trivial automorphisms for `mscPaperA10 β₁` (`Char ≠ 2, 3`). -/
theorem hasTrivAut_mscPaperA10_iff (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (β₁ : K) :
    HasTrivAut K (mscPaperA10 β₁).Alg ↔
      β₁ ≠ 0 ∧ β₁ ≠ 4 ∧ ¬ HasA10AutEq1 K β₁ ∧ ¬ HasA10AutEq2 K β₁ := by
  constructor
  · intro haut
    have hβ0 : β₁ ≠ 0 := by
      rintro rfl; rw [hasTrivAut_structMatrix_iff] at haut
      have h4 : (4 : K) * 1 - 1 * 0 ≠ 0 := by
        simpa [show (4 : K) = 2 * 2 by norm_num] using mul_ne_zero h2 h2
      exact h3 (by
        linear_combination (haut 4 1 0 1 h4 (by ext <;> simp) (by ext <;> simp)
          (by ext <;> simp) (by ext <;> [(simp; norm_num); simp])).1)
    have hβ4 : β₁ ≠ 4 := by
      rintro rfl; rw [hasTrivAut_structMatrix_iff] at haut
      exact one_ne_zero (haut 0 1 2 (-1) (by simpa using neg_ne_zero.mpr h2)
        (by ext <;> (simp; norm_num)) (by ext <;> simp) (by ext <;> simp)
        (by ext <;> [simp; (simp; norm_num)])).1.symm
    exact ⟨hβ0, hβ4, fun h1 ↦ not_hasTrivAut_mscPaperA10_of_eq1 hβ0 h1 haut,
      fun h2' ↦ not_hasTrivAut_mscPaperA10_of_eq2 hβ0 h2' haut⟩
  · rintro ⟨hβ0, hβ4, hne1, hne2⟩
    rw [hasTrivAut_structMatrix_iff]; intro a b c d hdet h1 h2' _ h4
    simp only [Alg.ext_iff, add_fst, add_snd, mul_fst, mul_snd, smul_fst, smul_snd,
      mkVec_fst, mkVec_snd, mscPaperA10_entries] at h1 h2' h4
    by_cases hb0 : b = 0
    · rw [hb0] at hdet h1 h2' h4
      have ha_eq : a = d ^ 2 := by linear_combination -h4.1
      have hc_eq : c = d * (1 - d) := by linear_combination -h4.2
      by_cases hc0 : c = 0
      · have hd1 : d = 1 := (sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -hc_eq + hc0 :
            d * (1 - d) = 0)).resolve_left fun h0 ↦ hdet (by simp [h0]))).symm
        exact ⟨by rw [ha_eq, hd1]; ring, hb0, hc0, hd1⟩
      · have hd1 : d = -1 := eq_neg_of_add_eq_zero_left
          ((mul_eq_zero.mp (by linear_combination -h2'.2 : c * (d + 1) = 0)).resolve_left hc0)
        rw [ha_eq, hc_eq, hd1] at h1
        exact (hne2 ⟨-1, neg_ne_zero.mpr one_ne_zero, by rw [sub_eq_zero.mp (eq_zero_of_mul_right
          h2 (by linear_combination h1.2 : (β₁ - 2) * 2 = 0))]; norm_num⟩).elim
    · have ha_eq : a = d ^ 2 + (2 * d + 1) * b := by linear_combination -h4.1
      have heqA : β₁ * b ^ 2 + β₁ * d * b + d ^ 2 - 1 = 0 := (mul_eq_zero.mp (by
        linear_combination h2'.1 + (d - 1) * h4.1 + (b + d) * h4.2 :
          b * (β₁ * b ^ 2 + β₁ * d * b + d ^ 2 - 1) = 0)).resolve_left hb0
      have hc_eq : c = 1 + d - 2 * d ^ 2 - β₁ * d * b := by linear_combination heqA - h4.2
      have h1' := h1; rw [ha_eq, hc_eq] at h1'
      have hprod : -β₁ ^ 2 * d * (β₁ - 4) * (d - 1) * (β₁ * d ^ 3 - (2 * d + 1) ^ 2 * (d - 1)) *
          (β₁ * (d ^ 2 + d + 1) - (2 * d + 1) ^ 2) = 0 := by
        linear_combination (-β₁ * (β₁ ^ 2 * d ^ 3 - 6 * β₁ * d ^ 3 + 2 * β₁ * d + β₁ +
            8 * d ^ 3 - 6 * d - 2)) * (β₁ * h1'.2 + β₁ * (β₁ * d ^ 2 - (2 * d + 1) ^ 2) * heqA) -
          (β₁ ^ 2 * d * (β₁ * d ^ 2 - 4 * d ^ 2 + 1)) *
            (β₁ * h1'.1 - β₁ * d * (β₁ * d - 4 * d - 2) * heqA)
      simp only [mul_eq_zero, neg_eq_zero, pow_eq_zero_iff (by norm_num : 2 ≠ 0),
        sub_eq_zero] at hprod
      rcases hprod with ((((h1'' | hd0) | hβ_eq4) | hd_eq1) | h5) | h6
      · exact (hβ0 h1'').elim
      · rw [hd0] at h1' heqA
        exact (hne1 ⟨0, by norm_num, by simp [sub_eq_zero.mp ((mul_eq_zero.mp (by
          linear_combination -(β₁ - 2) ^ 2 * heqA - β₁ * ((β₁ - 2) * b + 1) * h1'.1 :
            (β₁ - 1) * (β₁ - 4) = 0)).resolve_right (sub_ne_zero.mpr hβ4))]⟩).elim
      · exact (hβ4 hβ_eq4).elim
      · rw [hd_eq1] at heqA ha_eq hc_eq
        have hb1 : b = -1 := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp (by
          linear_combination heqA : β₁ * b * (b + 1) = 0)).resolve_left (mul_ne_zero hβ0 hb0))
        rw [hd_eq1, ha_eq, hc_eq, hb1] at h1
        have hβ3 : β₁ = 3 := sub_eq_zero.mp
          ((mul_eq_zero.mp (by linear_combination h1.1 : β₁ * (β₁ - 3) = 0)).resolve_left hβ0)
        have h3ne : (1 : K) ^ 2 + 1 + 1 ≠ 0 := fun h0 ↦ h3 (by linear_combination h0)
        exact (hne1 ⟨1, h3ne, by rw [hβ3, eq_div_iff h3ne]; ring⟩).elim
      · have hd0 : d ≠ 0 := fun h0 ↦ one_ne_zero (by rw [h0] at h5; linear_combination h5)
        exact (hne2 ⟨d, hd0, (eq_div_iff (pow_ne_zero 3 hd0)).mpr h5⟩).elim
      · have hden : d ^ 2 + d + 1 ≠ 0 := fun h0 ↦ h3 <| by
          rw [h0, mul_zero] at h6; linear_combination 4 * h0 - h6.symm
        exact (hne1 ⟨d, hden, (eq_div_iff hden).mpr h6⟩).elim

/-- Under `a10PolyNoRoot K β₁`, `mscPaperA10 β₁` has only trivial automorphisms iff neither
`HasA10AutEq1 K β₁` nor `HasA10AutEq2 K β₁` holds (`Char ≠ 2, 3`). -/
theorem hasTrivAut_mscPaperA10_of_noRoot_iff (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {β₁ : K}
    (hno : a10PolyNoRoot K β₁) :
    HasTrivAut K (mscPaperA10 β₁).Alg ↔ ¬ HasA10AutEq1 K β₁ ∧ ¬ HasA10AutEq2 K β₁ := by
  have hder := (hasTrivDer_mscPaperA10_iff h2 h3 β₁).mp (hasTrivDer_mscPaperA10_of_noRoot h2 h3 hno)
  rw [hasTrivAut_mscPaperA10_iff h2 h3]; exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hder.1, hder.2, h.1, h.2⟩⟩

end FamilyDerivationsAndAuts

/-! ### 3. Trace Strata Reductions and `A₁₀`/`A₁₁` Isomorphism Bridges (`Char ≠ 2, 3`) -/

section StrataReductions

variable {K : Type*} [Field K]

private lemma hasTrivDer_or_hasTrivAut_congr {M N : StructMatrix K} (e : M.Alg ≃ₙₐ[K] N.Alg)
    (h : HasTrivDer K M.Alg ∨ HasTrivAut K M.Alg) : HasTrivDer K N.Alg ∨ HasTrivAut K N.Alg :=
  h.elim (fun hd ↦ Or.inl ((hasTrivDer_congr e).mp hd))
    (fun ha ↦ Or.inr ((hasTrivAut_congr e).mp ha))

private lemma inThm7_1List_of_algEquiv {M N : StructMatrix K} (e : M.Alg ≃ₙₐ[K] N.Alg)
    (hN : InThm7_1List K N) : InThm7_1List K M := by
  have tr {P : StructMatrix K} (h : Nonempty (N.Alg ≃ₙₐ[K] P.Alg)) := h.map e.trans
  rcases hN with ⟨_, _, _, _, h⟩ | ⟨_, _, _, h1, h⟩ | ⟨_, _, _, h1, h⟩ | ⟨_, _, h⟩ |
    ⟨_, _, h1, h⟩ | ⟨_, _, h1, h⟩ | ⟨_, h⟩ | ⟨_, h1, h⟩ | ⟨_, h1, h⟩ | ⟨_, h1, h⟩ <;>
    [exact .inl ⟨_, _, _, _, tr h⟩; exact .inr <| .inl ⟨_, _, _, h1, tr h⟩;
     exact .inr <| .inr <| .inl ⟨_, _, _, h1, tr h⟩;
     exact .inr <| .inr <| .inr <| .inl ⟨_, _, tr h⟩;
     exact .inr <| .inr <| .inr <| .inr <| .inl ⟨_, _, h1, tr h⟩;
     exact .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨_, _, h1, tr h⟩;
     exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨_, tr h⟩;
     exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨_, h1, tr h⟩;
     exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨_, h1, tr h⟩;
     exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr ⟨_, h1, tr h⟩]

private lemma eq_of_traces_zero {P Q : StructMatrix K}
    (hl1 : P.leftTrace₁ = Q.leftTrace₁) (hl2 : P.leftTrace₂ = 0)
    (hr1 : P.rightTrace₁ = Q.rightTrace₁) (hr2 : P.rightTrace₂ = 0)
    (hα₁ : P.α₁ = Q.α₁) (hα₂ : P.α₂ = Q.α₂) (hα₄ : P.α₄ = Q.α₄) (hβ₁ : P.β₁ = Q.β₁)
    (hQl2 : Q.leftTrace₂ = 0 := by simp [leftTrace₂_def])
    (hQr2 : Q.rightTrace₂ = 0 := by simp [rightTrace₂_def]) : P = Q := by
  have hl2' := hl2.trans hQl2.symm; have hr2' := hr2.trans hQr2.symm
  rw [leftTrace₁_def, leftTrace₁_def] at hl1; rw [leftTrace₂_def, leftTrace₂_def] at hl2'
  rw [rightTrace₁_def, rightTrace₁_def] at hr1; rw [rightTrace₂_def, rightTrace₂_def] at hr2'
  ext <;> [exact hα₁; exact hα₂; linear_combination hl2' - hr2' + hα₂; exact hα₄; exact hβ₁;
    linear_combination hl1 - hα₁; linear_combination hr1 - hα₁; linear_combination hr2' - hα₂]

private def gl2Lower (c d : K) (hd : d ≠ 0) : GL (Fin 2) K := gl2Mk 1 0 c d (by simpa using hd)

private lemma gl2Lower_α₁ (M : StructMatrix K) (c d : K) (hd : d ≠ 0) :
    (M.changeBasis (gl2Lower c d hd)).α₁ = M.α₁ + c * (M.α₂ + M.α₃) + c ^ 2 * M.α₄ := by
  rw [gl2Lower, changeBasis_gl2Mk_α₁, show (1 : K) * d - 0 * c = d by ring]; field_simp [hd]; ring
private lemma gl2Lower_α₂ (M : StructMatrix K) (c d : K) (hd : d ≠ 0) :
    (M.changeBasis (gl2Lower c d hd)).α₂ = d * (M.α₂ + c * M.α₄) := by
  rw [gl2Lower, changeBasis_gl2Mk_α₂, show (1 : K) * d - 0 * c = d by ring]; field_simp [hd]; ring
private lemma gl2Lower_α₄ (M : StructMatrix K) (c d : K) (hd : d ≠ 0) :
    (M.changeBasis (gl2Lower c d hd)).α₄ = d ^ 2 * M.α₄ := by
  rw [gl2Lower, changeBasis_gl2Mk_α₄, show (1 : K) * d - 0 * c = d by ring]; field_simp [hd]; ring
private lemma gl2Lower_β₁_zero (M : StructMatrix K) {d : K} (hd : d ≠ 0) :
    (M.changeBasis (gl2Lower 0 d hd)).β₁ = d⁻¹ * M.β₁ := by
  rw [gl2Lower, changeBasis_gl2Mk_β₁, show (1 : K) * d - 0 * 0 = d by ring]; simp [mul_comm]
private lemma gl2Lower_traces (M : StructMatrix K) (c d : K) (hd : d ≠ 0) :
    let Q := M.changeBasis (gl2Lower c d hd)
    Q.leftTrace₁ = M.leftTrace₁ + c * M.leftTrace₂ ∧ Q.leftTrace₂ = d * M.leftTrace₂ ∧
    Q.rightTrace₁ = M.rightTrace₁ + c * M.rightTrace₂ ∧ Q.rightTrace₂ = d * M.rightTrace₂ := by
  simp [gl2Lower, leftTrace₁_changeBasis, leftTrace₂_changeBasis,
    rightTrace₁_changeBasis, rightTrace₂_changeBasis]
private lemma gl2Lower_traces_zero {M : StructMatrix K} (hl2 : M.leftTrace₂ = 0)
    (hr2 : M.rightTrace₂ = 0) (c d : K) (hd : d ≠ 0) :
    let Q := M.changeBasis (gl2Lower c d hd)
    Q.leftTrace₁ = M.leftTrace₁ ∧ Q.leftTrace₂ = 0 ∧
    Q.rightTrace₁ = M.rightTrace₁ ∧ Q.rightTrace₂ = 0 := by
  simpa [hl2, hr2] using gl2Lower_traces M c d hd

private lemma stratumII_alpha2_alpha4_false (h2 : (2 : K) ≠ 0) {M : StructMatrix K}
    (hl2 : M.leftTrace₂ = 0) (hr2 : M.rightTrace₂ = 0) (hα₂ : M.α₂ = 0) (hα₄ : M.α₄ = 0)
    (hM : HasTrivDer K M.Alg ∨ HasTrivAut K M.Alg) : False := by
  have hα₃ : M.α₃ = 0 := by
    rw [leftTrace₂_def] at hl2; rw [rightTrace₂_def] at hr2; linear_combination hl2 - hr2 + hα₂
  have hβ₄ : M.β₄ = 0 := by rw [rightTrace₂_def] at hr2; linear_combination hr2 - hα₂
  exact hM.elim (not_hasTrivDer_stratumII_alpha2_alpha4_zero hα₂ hα₃ hα₄ hβ₄)
    (not_hasTrivAut_stratumII_alpha4_zero h2 hα₂ hα₃ hα₄ hβ₄)

private lemma inThm7_1_of_alpha2_zero {P S : StructMatrix K} (e : P.Alg ≃ₙₐ[K] S.Alg)
    (hSl2 : S.leftTrace₂ = 0) (hSr2 : S.rightTrace₂ = 0) (hSα₂ : S.α₂ = 0) (hSα₄ : S.α₄ ≠ 0)
    (htr : S.rightTrace₁ = 1 ∨ (S.leftTrace₁ = 1 ∧ S.rightTrace₁ = 0))
    (hβ : S.β₁ = 0 ∨ S.β₁ = 1) : InThm7_1List K P := by
  have mk (Q : StructMatrix K) (hl1 : S.leftTrace₁ = Q.leftTrace₁)
      (hr1 : S.rightTrace₁ = Q.rightTrace₁) (hb : S.β₁ = Q.β₁)
      (h1 : S.α₁ = Q.α₁ := by simp) (h2 : S.α₂ = Q.α₂ := by simp [hSα₂])
      (h4 : S.α₄ = Q.α₄ := by simp) (hl2 : Q.leftTrace₂ = 0 := by simp [leftTrace₂_def])
      (hr2 : Q.rightTrace₂ = 0 := by simp [rightTrace₂_def]) : Nonempty (P.Alg ≃ₙₐ[K] Q.Alg) :=
    ⟨e.trans <| castAlgEquiv <| eq_of_traces_zero hl1 hSl2 hr1 hSr2 h1 h2 h4 hb hl2 hr2⟩
  rcases hβ with hβ0 | hβ1 <;> rcases htr with hr1 | ⟨hl1, hr1⟩ <;>
    [exact .inr <| .inr <| .inl ⟨_, _, _, hSα₄, mk (mscPaperA3 S.α₁ S.α₄ S.β₂)
       (by simp [leftTrace₁_def]) (by rw [hr1]; simp [rightTrace₁_def]) (by simp [hβ0])⟩;
     exact .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨_, _, hSα₄, mk (mscPaperA7 S.α₁ S.α₄)
       (by rw [hl1]; simp [leftTrace₁_def]) (by rw [hr1]; simp [rightTrace₁_def]) (by simp [hβ0])⟩;
     exact .inr <| .inl ⟨_, _, _, hSα₄, mk (mscPaperA2 S.α₁ S.α₄ S.β₂)
       (by simp [leftTrace₁_def]) (by rw [hr1]; simp [rightTrace₁_def]) (by simp [hβ1])⟩;
     exact .inr <| .inr <| .inr <| .inr <| .inl ⟨_, _, hSα₄, mk (mscPaperA6 S.α₁ S.α₄)
       (by rw [hl1]; simp [leftTrace₁_def]) (by rw [hr1]; simp [rightTrace₁_def]) (by simp [hβ1])⟩]

private lemma stratumII_norm_to_list (h2 : (2 : K) ≠ 0) {P : StructMatrix K}
    (hl2 : P.leftTrace₂ = 0) (hr2 : P.rightTrace₂ = 0)
    (htr : P.rightTrace₁ = 1 ∨ (P.leftTrace₁ = 1 ∧ P.rightTrace₁ = 0))
    (hP : HasTrivDer K P.Alg ∨ HasTrivAut K P.Alg) : InThm7_1List K P := by
  have hα₃ : P.α₃ = P.α₂ := by
    rw [leftTrace₂_def] at hl2; rw [rightTrace₂_def] at hr2; linear_combination hl2 - hr2
  by_cases hα₄ : P.α₄ = 0
  · by_cases hα₂ : P.α₂ = 0
    · exact (stratumII_alpha2_alpha4_false h2 hl2 hr2 hα₂ hα₄ hP).elim
    · let g := gl2Lower (-P.α₁ * (2 * P.α₂)⁻¹) P.α₂⁻¹ (inv_ne_zero hα₂)
      set Q := P.changeBasis g; let e := P.changeBasisAlgEquiv g
      have hQα₁ : Q.α₁ = 0 := by rw [gl2Lower_α₁, hα₃, hα₄]; field_simp [h2, hα₂]; ring
      have hQα₂ : Q.α₂ = 1 := by rw [gl2Lower_α₂, hα₄, mul_zero, add_zero, inv_mul_cancel₀ hα₂]
      have hQα₄ : Q.α₄ = 0 := by rw [gl2Lower_α₄, hα₄, mul_zero]
      have ⟨hQl1, hQl2, hQr1, hQr2⟩ :=
        gl2Lower_traces_zero hl2 hr2 (-P.α₁ * (2 * P.α₂)⁻¹) P.α₂⁻¹ (inv_ne_zero hα₂)
      rcases htr with hr1 | ⟨hl1, hr1⟩
      · exact .inr <| .inr <| .inr <| .inl ⟨_, _, ⟨e.trans <| castAlgEquiv <|
          eq_of_traces_zero (P := Q) (Q := mscPaperA4 Q.β₁ Q.β₂) (by simp [leftTrace₁_def, hQα₁])
            hQl2 (by rw [hQr1, hr1]; simp [rightTrace₁_def]) hQr2 (by simp [hQα₁])
            (by simp [hQα₂]) (by simp [hQα₄]) (by simp)⟩⟩
      · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨_, ⟨e.trans <| castAlgEquiv <|
          eq_of_traces_zero (P := Q) (Q := mscPaperA8 Q.β₁)
            (by rw [hQl1, hl1]; simp [leftTrace₁_def]) hQl2
            (by rw [hQr1, hr1]; simp [rightTrace₁_def]) hQr2 (by simp [hQα₁])
            (by simp [hQα₂]) (by simp [hQα₄]) (by simp)⟩⟩
  · let g₁ := gl2Lower (-P.α₂ * P.α₄⁻¹) 1 one_ne_zero; set Q := P.changeBasis g₁
    have hQα₄ : Q.α₄ = P.α₄ := by rw [gl2Lower_α₄, one_pow, one_mul]
    have hQα₂ : Q.α₂ = 0 := by rw [gl2Lower_α₂]; field_simp [hα₄]; ring
    have ⟨hQl1, hQl2, hQr1, hQr2⟩ := gl2Lower_traces_zero hl2 hr2 (-P.α₂ * P.α₄⁻¹) 1 one_ne_zero
    by_cases hQβ₁ : Q.β₁ = 0
    · exact inThm7_1_of_alpha2_zero (P.changeBasisAlgEquiv g₁) hQl2 hQr2 hQα₂ (hQα₄.symm ▸ hα₄)
        (by rwa [hQl1, hQr1]) (Or.inl hQβ₁)
    · let g₂ := gl2Lower 0 Q.β₁ hQβ₁
      have ⟨hRl1, hRl2, hRr1, hRr2⟩ := gl2Lower_traces_zero hQl2 hQr2 0 Q.β₁ hQβ₁
      exact inThm7_1_of_alpha2_zero ((P.changeBasisAlgEquiv g₁).trans (Q.changeBasisAlgEquiv g₂))
        hRl2 hRr2 (by rw [gl2Lower_α₂, hQα₂]; simp)
        (by rw [gl2Lower_α₄]; exact mul_ne_zero (pow_ne_zero 2 hQβ₁) (hQα₄.symm ▸ hα₄))
        (by rwa [hRl1, hRr1, hQl1, hQr1]) (Or.inr (by rw [gl2Lower_β₁_zero, inv_mul_cancel₀ hQβ₁]))

private lemma traceless_alpha4_zero_to_list (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    {N : StructMatrix K} (hl1 : N.leftTrace₁ = 0) (hl2 : N.leftTrace₂ = 0)
    (hr1 : N.rightTrace₁ = 0) (hr2 : N.rightTrace₂ = 0) (hα₄ : N.α₄ = 0)
    (hN : HasTrivDer K N.Alg ∨ HasTrivAut K N.Alg) : InThm7_1List K N := by
  have hα₃ : N.α₃ = N.α₂ := by
    rw [leftTrace₂_def] at hl2; rw [rightTrace₂_def] at hr2; linear_combination hl2 - hr2
  by_cases hα₂ : N.α₂ = 0
  · exact (stratumII_alpha2_alpha4_false h2 hl2 hr2 hα₂ hα₄ hN).elim
  · let g := gl2Lower (-N.α₁ * (2 * N.α₂)⁻¹) N.α₂⁻¹ (inv_ne_zero hα₂); set Q := N.changeBasis g
    have ht := (traces_eq_zero_iff_of_changeBasis N g).mpr ⟨hl1, hl2, hr1, hr2⟩
    have hQ : Q = mscPaperA12 Q.β₁ := eq_of_traces_zero (by rw [ht.1, leftTrace₁_def]; simp)
      ht.2.1 (by rw [ht.2.2.1, rightTrace₁_def]; simp) ht.2.2.2
      (by rw [gl2Lower_α₁, hα₃, hα₄]; simp; field_simp [h2, hα₂]; ring)
      (by rw [gl2Lower_α₂, hα₄]; simp [inv_mul_cancel₀ hα₂]) (by rw [gl2Lower_α₄, hα₄]; simp)
      (by simp)
    have he := (N.changeBasisAlgEquiv g).trans (castAlgEquiv hQ)
    exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr ⟨Q.β₁,
      (hasTrivDer_or_hasTrivAut_congr he hN).elim (hasTrivDer_mscPaperA12_iff h2 h3 Q.β₁).mp
        (absurd · (not_hasTrivAut_mscPaperA12 h2 Q.β₁)), ⟨he⟩⟩

private lemma a11_to_list (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (β₁ : K)
    (h : HasTrivDer K (mscPaperA11 β₁).Alg ∨ HasTrivAut K (mscPaperA11 β₁).Alg) :
    InThm7_1List K (mscPaperA11 β₁) := by
  by_cases hno : ¬ ∃ t : K, β₁ - t ^ 3 = 0
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <|
      .inl ⟨β₁, hno, ⟨NonUnitalAlgEquiv.refl K _⟩⟩
  · push Not at hno; obtain ⟨u, hu⟩ := hno; have hu' : β₁ = u ^ 3 := sub_eq_zero.mp hu
    have hu0 : u ≠ 0 := fun h0 ↦ h.elim (hasTrivDer_mscPaperA11_iff h3 β₁).mp
      (fun ha ↦ ((hasTrivAut_mscPaperA11_iff h2 β₁).mp ha).2.1) (by rw [hu', h0]; ring)
    have hdet : (1 : K) * (-u⁻¹) - (-(u ^ 2)⁻¹) * (-u) ≠ 0 := by
      rw [show (1 : K) * (-u⁻¹) - (-(u ^ 2)⁻¹) * (-u) = -(2 * u⁻¹) by field_simp [hu0]; ring]
      exact neg_ne_zero.mpr (mul_ne_zero h2 (inv_ne_zero hu0))
    let g := gl2Mk 1 (-(u ^ 2)⁻¹) (-u) (-u⁻¹) hdet; have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu0
    have hcb : (mscPaperA11 β₁).changeBasis g = mscPaperA12 (-(u ^ 4)) := by
      rw [changeBasis_gl2Mk_eq_iff]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;>
        (simp only [add_fst, add_snd, mul_fst, mul_snd, smul_fst, smul_snd,
          mkVec_fst, mkVec_snd, mscPaperA11_entries, mscPaperA12_entries, hu'];
          field_simp [hu0, hu2]; ring)
    exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr ⟨-(u ^ 4),
      neg_ne_zero.mpr (pow_ne_zero 4 hu0),
      ⟨((mscPaperA11 β₁).changeBasisAlgEquiv g).trans (castAlgEquiv hcb)⟩⟩

private lemma a10_to_list (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (β₁ : K)
    (h : HasTrivDer K (mscPaperA10 β₁).Alg ∨ HasTrivAut K (mscPaperA10 β₁).Alg) :
    InThm7_1List K (mscPaperA10 β₁) := by
  have hβ : β₁ ≠ 0 ∧ β₁ ≠ 4 := h.elim (hasTrivDer_mscPaperA10_iff h2 h3 β₁).mp
    (fun ha ↦ let ⟨h0, h4, _⟩ := (hasTrivAut_mscPaperA10_iff h2 h3 β₁).mp ha; ⟨h0, h4⟩)
  by_cases hno : a10PolyNoRoot K β₁
  · exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <|
      .inl ⟨β₁, hno, ⟨NonUnitalAlgEquiv.refl K _⟩⟩
  · rw [a10PolyNoRoot_iff, not_not] at hno; obtain ⟨t, ht⟩ := hno
    have hfac1 (s : K) (hs : β₁ * s ^ 3 - 3 * s - 1 = 0) : InThm7_1List K (mscPaperA10 β₁) := by
      let g := gl2Mk 1 s 0 1 (by norm_num); let e := (mscPaperA10 β₁).changeBasisAlgEquiv g
      have htN := (traces_eq_zero_iff_of_changeBasis (mscPaperA10 β₁) g).mpr
        ⟨by simp [leftTrace₁_def], by simp [leftTrace₂_def],
          by simp [rightTrace₁_def], by simp [rightTrace₂_def]⟩
      exact inThm7_1List_of_algEquiv e (traceless_alpha4_zero_to_list h2 h3 htN.1 htN.2.1
        htN.2.2.1 htN.2.2.2 (by rw [changeBasis_gl2Mk_α₄]; simp; linear_combination -hs)
        (hasTrivDer_or_hasTrivAut_congr e h))
    rcases mul_eq_zero.mp ht with h12 | hF3
    · rcases mul_eq_zero.mp h12 with hF1 | hF2
      · exact hfac1 t hF1
      · have ht0 : t ≠ 0 := fun h0 ↦ one_ne_zero (by rw [h0] at hF2; linear_combination hF2)
        have ht1 : t + 1 ≠ 0 := fun h0 ↦
          one_ne_zero (by rw [eq_neg_of_add_eq_zero_left h0] at hF2; linear_combination hF2)
        set w := 2 * t + 1; set t1 := t + 1
        have hw : w ≠ 0 := fun h0 ↦ hβ.2 (sub_eq_zero.mp (by
          dsimp [w] at h0; linear_combination -4 * hF2 + β₁ * (2 * t + 1) * h0))
        have hdet : w * 1 - t * (β₁ * t ^ 2 - 1) ≠ 0 := fun h0 ↦ pow_ne_zero 2 hw (by
          dsimp only [w, t1] at *; linear_combination t1 * h0 + t ^ 2 * hF2)
        let g := gl2Mk w t (β₁ * t ^ 2 - 1) 1 hdet; set β' := -(w ^ 3) / (t * t1 ^ 2)
        have hden : t * t1 ^ 2 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero 2 ht1)
        have hmul_den : t * (t + 1) ^ 2 * β' = -((2 * t + 1) ^ 3) := mul_div_cancel₀ _ hden
        have hcb : (mscPaperA10 β₁).changeBasis g = mscPaperA11 β' := by
          rw [changeBasis_gl2Mk_eq_iff]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;>
            simp only [add_fst, add_snd, mul_fst, mul_snd, smul_fst, smul_snd,
              mkVec_fst, mkVec_snd, mscPaperA10_entries, mscPaperA11_entries, w] <;>
            [exact mul_left_cancel₀ hden (by linear_combination -(congrArg (· * t) hmul_den) +
               (t ^ 3 * (β₁ * t ^ 2 + β₁ * t + 4 * t + 3)) * hF2);
             exact mul_left_cancel₀ hden (by linear_combination -hmul_den +
               (-β₁ * t ^ 5 - β₁ * t ^ 4 + 7 * t ^ 3 + 10 * t ^ 2 + 5 * t + 1) * hF2);
             linear_combination t * hF2; linear_combination hF2;
             linear_combination t * hF2; linear_combination hF2; ring; ring]
        have he := ((mscPaperA10 β₁).changeBasisAlgEquiv g).trans (castAlgEquiv hcb)
        exact inThm7_1List_of_algEquiv he
          (a11_to_list h2 h3 β' (hasTrivDer_or_hasTrivAut_congr he h))
    · set w := 2 * t + 1
      have hw : w ≠ 0 := fun h0 ↦ hβ.2 (sub_eq_zero.mp (sq_eq_zero_iff.mp (by
        dsimp [w] at h0; linear_combination
          -8 * hF3 + (4 * β₁ ^ 2 * t ^ 2 + (24 * β₁ - 2 * β₁ ^ 2) * t + β₁ ^ 2) * h0)))
      set s := -(β₁ * t + 2) / (β₁ * w)
      have hsw : β₁ * w * s = -(β₁ * t + 2) := mul_div_cancel₀ _ (mul_ne_zero hβ.1 hw)
      refine hfac1 s (mul_left_cancel₀ (pow_ne_zero 3 (mul_ne_zero hβ.1 hw)) ?_)
      rw [mul_zero, show (β₁ * w) ^ 3 * (β₁ * s ^ 3 - 3 * s - 1) =
        β₁ * (β₁ * w * s) ^ 3 - 3 * (β₁ * w) ^ 2 * (β₁ * w * s) - (β₁ * w) ^ 3 by ring, hsw]
      dsimp [w]; linear_combination -β₁ * (β₁ - 4) * hF3

private lemma exists_thm7_1_stratumIII (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    {M : StructMatrix K} (hl1 : M.leftTrace₁ = 0) (hl2 : M.leftTrace₂ = 0)
    (hr1 : M.rightTrace₁ = 0) (hr2 : M.rightTrace₂ = 0)
    (hM : HasTrivDer K M.Alg ∨ HasTrivAut K M.Alg) : InThm7_1List K M := by
  have hα₃ : M.α₃ = M.α₂ := by
    rw [leftTrace₂_def] at hl2; rw [rightTrace₂_def] at hr2; linear_combination hl2 - hr2
  have hβ₂ : M.β₂ = -M.α₁ := by rw [leftTrace₁_def] at hl1; linear_combination hl1
  have hβ₃ : M.β₃ = -M.α₁ := by rw [rightTrace₁_def] at hr1; linear_combination hr1
  have hβ₄ : M.β₄ = -M.α₂ := by rw [rightTrace₂_def] at hr2; linear_combination hr2
  let F (x y : K) : K := -M.β₁ * x ^ 3 + 3 * M.α₁ * x ^ 2 * y + 3 * M.α₂ * x * y ^ 2 + M.α₄ * y ^ 3
  let Q (x y : K) : K := (M.α₁ ^ 2 + M.α₂ * M.β₁) * x ^ 2 +
    (M.α₁ * M.α₂ + M.α₄ * M.β₁) * x * y + (M.α₂ ^ 2 - M.α₁ * M.α₄) * y ^ 2
  let q (x y : K) : K := 2 * M.α₁ ^ 3 * x ^ 3 + 3 * M.α₁ ^ 2 * M.α₂ * x ^ 2 * y +
    6 * M.α₁ ^ 2 * M.α₄ * x * y ^ 2 - 3 * M.α₁ * M.α₂ ^ 2 * x * y ^ 2 +
    3 * M.α₁ * M.α₂ * M.α₄ * y ^ 3 + 3 * M.α₁ * M.α₂ * M.β₁ * x ^ 3 -
    3 * M.α₁ * M.α₄ * M.β₁ * x ^ 2 * y - 2 * M.α₂ ^ 3 * y ^ 3 + 6 * M.α₂ ^ 2 * M.β₁ * x ^ 2 * y +
    3 * M.α₂ * M.α₄ * M.β₁ * x * y ^ 2 + M.α₄ ^ 2 * M.β₁ * y ^ 3 + M.α₄ * M.β₁ ^ 2 * x ^ 3
  have hF_eq (x y : K) : (M.mkVec x y * M.mkVec x y).fst * y -
      x * (M.mkVec x y * M.mkVec x y).snd = F x y := by simp [hα₃, hβ₂, hβ₃, hβ₄, F]; ring
  have hcomm (x y : K) : (M.mkVec x y * M.mkVec x y) * M.mkVec x y =
      M.mkVec x y * (M.mkVec x y * M.mkVec x y) := by ext <;> (simp [hα₃, hβ₂, hβ₃, hβ₄]; ring)
  have hv_v2 (x y : K) : M.mkVec x y * (M.mkVec x y * M.mkVec x y) = Q x y • M.mkVec x y := by
    ext <;> (simp [hα₃, hβ₂, hβ₃, hβ₄, Q]; ring)
  have hv2_v2 (x y : K) : (M.mkVec x y * M.mkVec x y) * (M.mkVec x y * M.mkVec x y) =
      (-Q x y) • (M.mkVec x y * M.mkVec x y) + q x y • M.mkVec x y := by
    ext <;> (simp [hα₃, hβ₂, hβ₃, hβ₄, Q, q]; ring)
  by_cases hC1 : ∃ x y : K, (x ≠ 0 ∨ y ≠ 0) ∧ F x y = 0
  · obtain ⟨x, y, hxy, hF0⟩ := hC1
    by_cases hx0 : x = 0
    · exact traceless_alpha4_zero_to_list h2 h3 hl1 hl2 hr1 hr2 (eq_zero_of_mul_right
        (pow_ne_zero 3 (hxy.resolve_left (not_not.mpr hx0))) (by simpa [F, hx0] using hF0)) hM
    · let g := gl2Mk 0 x 1 y (by simpa using neg_ne_zero.mpr hx0); let e := M.changeBasisAlgEquiv g
      have htN := (traces_eq_zero_iff_of_changeBasis M g).mpr ⟨hl1, hl2, hr1, hr2⟩
      have hα₄' : (M.changeBasis g).α₄ = 0 := by
        rw [changeBasis_gl2Mk_α₄, hα₃, hβ₂, hβ₃, hβ₄]
        exact mul_eq_zero_of_left (by dsimp [F] at hF0; linear_combination hF0) _
      exact inThm7_1List_of_algEquiv e (traceless_alpha4_zero_to_list h2 h3 htN.1 htN.2.1
        htN.2.2.1 htN.2.2.2 hα₄' (hasTrivDer_or_hasTrivAut_congr e hM))
  · by_cases hC2 : ∃ x y : K, (x ≠ 0 ∨ y ≠ 0) ∧ Q x y = 0
    · obtain ⟨x, y, hxy, hQ0⟩ := hC2; set v := M.mkVec x y; set v2 := v * v
      let g := gl2Mk v2.fst x v2.snd y (by rw [hF_eq]; exact fun h0 ↦ hC1 ⟨x, y, hxy, h0⟩)
      have hcb : M.changeBasis g = mscPaperA11 (q x y) := by
        rw [changeBasis_gl2Mk_eq_iff, show M.mkVec v2.fst v2.snd = v2 by ext <;> rfl]
        have hvv2 : v * v2 = 0 := by simpa [hQ0] using hv_v2 x y
        simp only [mscPaperA11_entries, zero_smul, one_smul, add_zero, zero_add]
        exact ⟨by simpa [hQ0] using hv2_v2 x y, (hcomm x y).trans hvv2, hvv2, rfl⟩
      have he := (M.changeBasisAlgEquiv g).trans (castAlgEquiv hcb)
      exact inThm7_1List_of_algEquiv he
        (a11_to_list h2 h3 (q x y) (hasTrivDer_or_hasTrivAut_congr he hM))
    · set A := M.α₁ ^ 2 + M.α₂ * M.β₁
      have hA : A ≠ 0 := fun h0 ↦ hC2 ⟨1, 0, Or.inl one_ne_zero, by simpa [Q] using h0⟩
      set xp := (M.α₁ ^ 3 + 2 * M.α₁ * M.α₂ * M.β₁ + M.α₄ * M.β₁ ^ 2) / A ^ 2; set yp := -M.β₁ / A
      have hQ1 : Q xp yp = 1 := by dsimp only [Q, xp, yp]; field_simp [hA]; ring
      have hxy : xp ≠ 0 ∨ yp ≠ 0 := by
        by_contra h0; push Not at h0; exact one_ne_zero (hQ1.symm.trans (by simp [Q, h0.1, h0.2]))
      set v := M.mkVec xp yp; set v2 := v * v
      have hdet : (v2.fst + xp) * yp - xp * (v2.snd + yp) ≠ 0 := by
        rw [show (v2.fst + xp) * yp - xp * (v2.snd + yp) = v2.fst * yp - xp * v2.snd by ring, hF_eq]
        exact fun h0 ↦ hC1 ⟨xp, yp, hxy, h0⟩
      let g := gl2Mk (v2.fst + xp) xp (v2.snd + yp) yp hdet
      have hcb : M.changeBasis g = mscPaperA10 (q xp yp + 2) := by
        rw [changeBasis_gl2Mk_eq_iff,
          show M.mkVec (v2.fst + xp) (v2.snd + yp) = v2 + v by ext <;> rfl]
        have hvv2 : v * v2 = v := by simpa [hQ1] using hv_v2 xp yp
        have hv2v2 : v2 * v2 = -v2 + q xp yp • v := by simpa [hQ1] using hv2_v2 xp yp
        simp only [mscPaperA10_entries, zero_smul, one_smul, neg_smul, add_zero, zero_add]
        refine ⟨?_, by rw [add_mul, (hcomm xp yp).trans hvv2, show v * v = v2 from rfl, add_comm],
          by rw [mul_add, hvv2, show v * v = v2 from rfl, add_comm],
          (add_neg_cancel_right v2 v).symm⟩
        rw [add_mul, mul_add, mul_add, hv2v2, (hcomm xp yp).trans hvv2, hvv2,
          show v * v = v2 from rfl]; ext <;> (simp [v]; ring)
      have he := (M.changeBasisAlgEquiv g).trans (castAlgEquiv hcb)
      exact inThm7_1List_of_algEquiv he
        (a10_to_list h2 h3 (q xp yp + 2) (hasTrivDer_or_hasTrivAut_congr he hM))

private lemma exists_gl2_normalize_vec {v₁ v₂ : K} (h : v₁ ≠ 0 ∨ v₂ ≠ 0) :
    ∃ g : GL (Fin 2) K, g 0 0 * v₁ + g 1 0 * v₂ = 1 ∧ g 0 1 * v₁ + g 1 1 * v₂ = 0 := by
  by_cases hv₁ : v₁ ≠ 0
  · exact ⟨gl2Mk v₁⁻¹ (-v₂) 0 v₁ (by simp [inv_mul_cancel₀ hv₁]),
      by simp [inv_mul_cancel₀ hv₁], by simp [mul_comm]⟩
  · have hv₂ : v₂ ≠ 0 := h.resolve_left hv₁
    refine ⟨gl2Mk 0 1 v₂⁻¹ 0 (by simp [hv₂]), ?_, ?_⟩ <;> simp [not_not.mp hv₁, inv_mul_cancel₀ hv₂]

private lemma exists_thm7_1_of_hasTrivDer_or_hasTrivAut (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (M : StructMatrix K) (hM : HasTrivDer K M.Alg ∨ HasTrivAut K M.Alg) : InThm7_1List K M := by
  by_cases hdet : M.traceDet ≠ 0
  · obtain ⟨α₁, α₂, α₄, β₁, g, hg⟩ := exists_changeBasis_mscA1_of_traceDet_ne_zero M hdet
    exact .inl ⟨α₁, α₂, α₄, β₁, ⟨(M.changeBasisAlgEquiv g).trans (castAlgEquiv (hg.trans (by
      ext <;> simp [add_comm, sub_eq_add_neg])))⟩⟩
  · push Not at hdet; by_cases hrt : M.rightTrace₁ = 0 ∧ M.rightTrace₂ = 0
    · by_cases hlt : M.leftTrace₁ = 0 ∧ M.leftTrace₂ = 0
      · exact exists_thm7_1_stratumIII h2 h3 hlt.1 hlt.2 hrt.1 hrt.2 hM
      · obtain ⟨g, hl1, hl2⟩ := exists_gl2_normalize_vec (not_and_or.mp hlt)
        exact inThm7_1List_of_algEquiv (M.changeBasisAlgEquiv g)
          (stratumII_norm_to_list h2 (by rw [leftTrace₂_changeBasis]; exact hl2)
            (by simp [rightTrace₂_changeBasis, hrt.1, hrt.2])
            (.inr ⟨by rw [leftTrace₁_changeBasis]; exact hl1,
              by simp [rightTrace₁_changeBasis, hrt.1, hrt.2]⟩)
            (hasTrivDer_or_hasTrivAut_congr (M.changeBasisAlgEquiv g) hM))
    · obtain ⟨g, hr1, hr2⟩ := exists_gl2_normalize_vec (not_and_or.mp hrt)
      have hr1' : (M.changeBasis g).rightTrace₁ = 1 := by rw [rightTrace₁_changeBasis]; exact hr1
      have hr2' : (M.changeBasis g).rightTrace₂ = 0 := by rw [rightTrace₂_changeBasis]; exact hr2
      have hl2' : (M.changeBasis g).leftTrace₂ = 0 := by
        have h0 := (traceDet_eq_zero_iff_of_changeBasis M g).mpr hdet
        rw [traceDet_def, hr1', hr2'] at h0; linear_combination -h0
      exact inThm7_1List_of_algEquiv (M.changeBasisAlgEquiv g)
        (stratumII_norm_to_list h2 hl2' hr2' (.inl hr1')
          (hasTrivDer_or_hasTrivAut_congr (M.changeBasisAlgEquiv g) hM))

end StrataReductions

/-! ### 4. Section 7 Main Theorems (`Char ≠ 2, 3`) and Case-2 Refutations over `ℚ` -/

section Section7Theorems

/-- **Theorem 7.1 (`Char ≠ 2, 3`)**: over a field `K` with `2 ≠ 0` and `3 ≠ 0`, `M.Alg` has only
trivial derivations iff `InThm7_1List K M`. -/
theorem thm_7_1_iff {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (M : StructMatrix K) : HasTrivDer K M.Alg ↔ InThm7_1List K M := by
  refine ⟨fun h ↦ exists_thm7_1_of_hasTrivDer_or_hasTrivAut h2 h3 M (.inl h), ?_⟩
  rintro (⟨α₁, α₂, α₄, β₁, ⟨e⟩⟩ | ⟨α₁, α₄, β₂, h4, ⟨e⟩⟩ | ⟨α₁, α₄, β₂, h4, ⟨e⟩⟩ |
    ⟨β₁, β₂, ⟨e⟩⟩ | ⟨α₁, α₄, h4, ⟨e⟩⟩ | ⟨α₁, α₄, h4, ⟨e⟩⟩ | ⟨β₁, ⟨e⟩⟩ |
    ⟨β₁, hp, ⟨e⟩⟩ | ⟨β₁, hp, ⟨e⟩⟩ | ⟨β₁, h1, ⟨e⟩⟩) <;> refine (hasTrivDer_congr e).mpr ?_ <;>
    [exact mscPaperA1_hasTrivDer' α₁ α₂ α₄ β₁; exact (hasTrivDer_mscPaperA2_iff h2 α₁ α₄ β₂).mpr h4;
     exact (hasTrivDer_mscPaperA3_iff h2 α₁ α₄ β₂).mpr h4; exact hasTrivDer_mscPaperA4 h2 h3 β₁ β₂;
     exact (hasTrivDer_mscPaperA6_iff h2 α₁ α₄).mpr h4;
     exact (hasTrivDer_mscPaperA7_iff h2 α₁ α₄).mpr h4; exact hasTrivDer_mscPaperA8 h2 h3 β₁;
     exact hasTrivDer_mscPaperA10_of_noRoot h2 h3 hp;
     exact (hasTrivDer_mscPaperA11_iff h3 β₁).mpr fun h0 ↦ hp ⟨0, by simp [h0]⟩;
     exact (hasTrivDer_mscPaperA12_iff h2 h3 β₁).mpr h1]

/-- **Theorem 7.4 (`Char ≠ 2, 3`)**: over a field `K` with `2 ≠ 0` and `3 ≠ 0`, `M.Alg` has only
trivial automorphisms iff `InThm7_4List K M`. -/
theorem thm_7_4_iff {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (M : StructMatrix K) : HasTrivAut K M.Alg ↔ InThm7_4List K M := by
  constructor
  · intro h
    rcases exists_thm7_1_of_hasTrivDer_or_hasTrivAut h2 h3 M (.inr h) with
      h1 | h2' | ⟨α₁, α₄, β₂, _, ⟨e⟩⟩ | h4 | h6 | ⟨α₁, α₄, _, ⟨e⟩⟩ | h8 |
      ⟨β₁, hp, ⟨e⟩⟩ | ⟨β₁, hp, ⟨e⟩⟩ | ⟨β₁, _, ⟨e⟩⟩ <;>
      [exact .inl h1; exact .inr (.inl h2');
       exact absurd ((hasTrivAut_congr e).mp h) (not_hasTrivAut_mscPaperA3 h2 α₁ α₄ β₂);
       exact .inr (.inr (.inl h4)); exact .inr (.inr (.inr (.inl h6)));
       exact absurd ((hasTrivAut_congr e).mp h) (not_hasTrivAut_mscPaperA7 h2 α₁ α₄);
       exact .inr (.inr (.inr (.inr (.inl h8))));
       (have ha := (hasTrivAut_mscPaperA10_of_noRoot_iff h2 h3 hp).mp ((hasTrivAut_congr e).mp h);
        exact .inr (.inr (.inr (.inr (.inr (.inl ⟨β₁, hp, ha.1, ha.2, ⟨e⟩⟩))))));
       (have ha := (hasTrivAut_mscPaperA11_iff h2 β₁).mp ((hasTrivAut_congr e).mp h);
        exact .inr (.inr (.inr (.inr (.inr (.inr ⟨β₁, hp, ha.2.1, ha.2.2, ⟨e⟩⟩))))));
       exact absurd ((hasTrivAut_congr e).mp h) (not_hasTrivAut_mscPaperA12 h2 β₁)]
  · rintro (⟨α₁, α₂, α₄, β₁, ⟨e⟩⟩ | ⟨α₁, α₄, β₂, h4, ⟨e⟩⟩ | ⟨β₁, β₂, ⟨e⟩⟩ | ⟨α₁, α₄, h4, ⟨e⟩⟩ |
      ⟨β₁, ⟨e⟩⟩ | ⟨β₁, hp, hne1, hne2, ⟨e⟩⟩ | ⟨β₁, hno, h0, hcube, ⟨e⟩⟩) <;>
      refine (hasTrivAut_congr e).mpr ?_ <;>
      [exact mscPaperA1_hasTrivAut' α₁ α₂ α₄ β₁;
       exact (hasTrivAut_mscPaperA2_iff h2 α₁ α₄ β₂).mpr h4; exact hasTrivAut_mscPaperA4 h2 β₁ β₂;
       exact (hasTrivAut_mscPaperA6_iff h2 α₁ α₄).mpr h4; exact hasTrivAut_mscPaperA8 h2 β₁;
       exact (hasTrivAut_mscPaperA10_of_noRoot_iff h2 h3 hp).mpr ⟨hne1, hne2⟩;
       exact (hasTrivAut_mscPaperA11_iff h2 β₁).mpr ⟨hno, h0, hcube⟩]

/-- **Theorem 7.11, Part 1 (`Char ≠ 2, 3` inclusion)**: `𝒜_{2, triv.aut} ⊆ 𝒜_{2, triv.der}`. -/
theorem thm_7_11_charNe_inclusion {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    trivAutSet K 2 ⊆ trivDerSet K 2 := by
  intro c hc
  rw [mem_trivDerSet_iff, ← structMatrixToAlgStruct_algStructToStructMatrix c,
    hasTrivDer_congr (structMatrixAlgEquiv _), thm_7_1_iff h2 h3]
  rw [mem_trivAutSet_iff, ← structMatrixToAlgStruct_algStructToStructMatrix c,
    hasTrivAut_congr (structMatrixAlgEquiv _), thm_7_4_iff h2 h3] at hc
  rcases hc with h1 | h2' | h4 | h6 | h8 | ⟨β₁, hp, _, _, he⟩ | ⟨β₁, hp, _, _, he⟩ <;>
    [exact .inl h1; exact .inr <| .inl h2'; exact .inr <| .inr <| .inr <| .inl h4;
     exact .inr <| .inr <| .inr <| .inr <| .inl h6;
     exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl h8;
     exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨_, hp, he⟩;
     exact .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨_, hp, he⟩]

/-- Strict inclusion `𝒜_{2, triv.aut} ⊂ 𝒜_{2, triv.der}` (`Char ≠ 2, 3`). -/
theorem thm_7_11_charNe_ssubset {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    trivAutSet K 2 ⊂ trivDerSet K 2 := by
  refine ssubset_iff_subset_ne.mpr ⟨thm_7_11_charNe_inclusion h2 h3, fun heq ↦ ?_⟩
  have hmem : structMatrixToAlgStruct (mscPaperA12 (1 : K)) ∈ trivDerSet K 2 := by
    rw [mem_trivDerSet_iff, hasTrivDer_congr (structMatrixAlgEquiv _),
      hasTrivDer_mscPaperA12_iff h2 h3]; exact one_ne_zero
  rw [← heq, mem_trivAutSet_iff, hasTrivAut_congr (structMatrixAlgEquiv _)] at hmem
  exact not_hasTrivAut_mscPaperA12 h2 (1 : K) hmem

/-- **Theorem 7.11, Part 1 (`Char ≠ 2, 3` difference)**: `M.Alg` has only trivial derivations and
at least one nontrivial automorphism iff `InThm7_11CharNeList K M`. -/
theorem thm_7_11_charNe_diff_iff {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (M : StructMatrix K) :
    HasTrivDer K M.Alg ∧ ¬ HasTrivAut K M.Alg ↔ InThm7_11CharNeList K M := by
  constructor
  · rintro ⟨hd, ha⟩; rw [thm_7_1_iff h2 h3] at hd
    rcases hd with ⟨α₁, α₂, α₄, β₁, ⟨e⟩⟩ | ⟨α₁, α₄, β₂, h4, ⟨e⟩⟩ | ⟨α₁, α₄, β₂, h4, ⟨e⟩⟩ |
      ⟨β₁, β₂, ⟨e⟩⟩ | ⟨α₁, α₄, h4, ⟨e⟩⟩ | ⟨α₁, α₄, h4, ⟨e⟩⟩ | ⟨β₁, ⟨e⟩⟩ | ⟨β₁, hp, ⟨e⟩⟩ |
      ⟨β₁, hp, ⟨e⟩⟩ | ⟨β₁, h1, ⟨e⟩⟩ <;>
      [exact absurd ((hasTrivAut_congr e).mpr (mscPaperA1_hasTrivAut' α₁ α₂ α₄ β₁)) ha;
       exact absurd ((hasTrivAut_congr e).mpr ((hasTrivAut_mscPaperA2_iff h2 α₁ α₄ β₂).mpr h4)) ha;
       exact .inl ⟨α₁, α₄, β₂, h4, ⟨e⟩⟩;
       exact absurd ((hasTrivAut_congr e).mpr (hasTrivAut_mscPaperA4 h2 β₁ β₂)) ha;
       exact absurd ((hasTrivAut_congr e).mpr ((hasTrivAut_mscPaperA6_iff h2 α₁ α₄).mpr h4)) ha;
       exact .inr (.inl ⟨α₁, α₄, h4, ⟨e⟩⟩);
       exact absurd ((hasTrivAut_congr e).mpr (hasTrivAut_mscPaperA8 h2 β₁)) ha;
       (refine .inr (.inr (.inl ⟨β₁, hp, ?_, ⟨e⟩⟩)); by_contra hc; push Not at hc; exact ha
          ((hasTrivAut_congr e).mpr ((hasTrivAut_mscPaperA10_of_noRoot_iff h2 h3 hp).mpr hc)));
       (have h0 : β₁ ≠ 0 := fun h0 ↦ hp ⟨0, by simp [h0]⟩
        refine .inr (.inr (.inr (.inl ⟨β₁, hp, h0, ?_, ⟨e⟩⟩))); by_contra hc; push Not at hc
        exact ha ((hasTrivAut_congr e).mpr ((hasTrivAut_mscPaperA11_iff h2 β₁).mpr
          ⟨hp, h0, fun d hd ↦ by_contra fun hn ↦ hc d hn hd⟩)));
       exact .inr (.inr (.inr (.inr ⟨β₁, h1, ⟨e⟩⟩)))]
  · rintro (⟨α₁, α₄, β₂, h4, ⟨e⟩⟩ | ⟨α₁, α₄, h4, ⟨e⟩⟩ | ⟨β₁, hp, heq, ⟨e⟩⟩ |
      ⟨β₁, hp, h0, ⟨d, hd1, hd3⟩, ⟨e⟩⟩ | ⟨β₁, h1, ⟨e⟩⟩) <;>
      [exact ⟨(hasTrivDer_congr e).mpr ((hasTrivDer_mscPaperA3_iff h2 α₁ α₄ β₂).mpr h4),
         fun ha ↦ not_hasTrivAut_mscPaperA3 h2 α₁ α₄ β₂ ((hasTrivAut_congr e).mp ha)⟩;
       exact ⟨(hasTrivDer_congr e).mpr ((hasTrivDer_mscPaperA7_iff h2 α₁ α₄).mpr h4),
         fun ha ↦ not_hasTrivAut_mscPaperA7 h2 α₁ α₄ ((hasTrivAut_congr e).mp ha)⟩;
       exact ⟨(hasTrivDer_congr e).mpr (hasTrivDer_mscPaperA10_of_noRoot h2 h3 hp), fun ha ↦
         let hna := (hasTrivAut_mscPaperA10_of_noRoot_iff h2 h3 hp).mp ((hasTrivAut_congr e).mp ha)
         heq.elim hna.1 hna.2⟩;
       exact ⟨(hasTrivDer_congr e).mpr ((hasTrivDer_mscPaperA11_iff h3 β₁).mpr h0), fun ha ↦
         hd1 (((hasTrivAut_mscPaperA11_iff h2 β₁).mp ((hasTrivAut_congr e).mp ha)).2.2 d hd3)⟩;
       exact ⟨(hasTrivDer_congr e).mpr ((hasTrivDer_mscPaperA12_iff h2 h3 β₁).mpr h1),
         fun ha ↦ not_hasTrivAut_mscPaperA12 h2 β₁ ((hasTrivAut_congr e).mp ha)⟩]

private lemma rat_no_cube_root_two_or_four {c : ℕ} (hc : c = 2 ∨ c = 4) :
    ¬ ∃ t : ℚ, (c : ℚ) - t ^ 3 = 0 := by
  rintro ⟨t, ht⟩
  have ht' : (c : ℚ) = ((t.num : ℚ) / (t.den : ℚ)) ^ 3 := by
    rw [Rat.num_div_den]; exact sub_eq_zero.mp ht
  rw [div_pow, eq_div_iff (pow_ne_zero 3 (Nat.cast_ne_zero.mpr t.den_nz))] at ht'
  have hnat : c * t.den ^ 3 = t.num.natAbs ^ 3 := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using
      congrArg Int.natAbs (by exact_mod_cast ht' : (c : ℤ) * (t.den : ℤ) ^ 3 = t.num ^ 3)
  obtain ⟨k, hk⟩ : 2 ∣ t.num.natAbs := Nat.Prime.dvd_of_dvd_pow Nat.prime_two <| by
    rcases hc with rfl | rfl <;> [exact ⟨t.den ^ 3, hnat.symm⟩; exact ⟨2 * t.den ^ 3, by linarith⟩]
  have h3d : 2 ∣ t.den ^ 3 := by rw [hk] at hnat; rcases hc with rfl | rfl <;>
    [exact ⟨2 * k ^ 3, by ring_nf at hnat; omega⟩; exact ⟨k ^ 3, by ring_nf at hnat; omega⟩]
  exact Nat.not_coprime_of_dvd_of_dvd (by decide) ⟨k, hk⟩
    (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h3d) t.reduced

private lemma rat_cube_eq_one (d : ℚ) (hd : d ^ 3 = 1) : d = 1 :=
  sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hd : (d - 1) * (d ^ 2 + d + 1) = 0)
    ).resolve_right (by nlinarith [sq_nonneg (2 * d + 1)]))

private lemma equiv_cb {M N : StructMatrix ℚ} (g : GL (Fin 2) ℚ) (h : M.changeBasis g = N) :
    Nonempty (M.Alg ≃ₙₐ[ℚ] N.Alg) := ⟨(M.changeBasisAlgEquiv g).trans (castAlgEquiv h)⟩

private lemma equiv_A11_two_four :
    Nonempty ((mscPaperA11 (2 : ℚ)).Alg ≃ₙₐ[ℚ] (mscPaperA11 (4 : ℚ)).Alg) :=
  equiv_cb (gl2Mk 0 1 2 0 (by norm_num))
    (by rw [changeBasis_gl2Mk_eq_iff]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp; norm_num)

/-- **Case-2 refutation of `"only one"` in Theorem 7.1**: over `ℚ` (`2 ≠ 0`, `3 ≠ 0`), distinct
listed representatives in `A₃`, `A₁₁`, and `A₁₂` with `HasTrivDer` are isomorphic. -/
theorem thm_7_1_uniqueness_refuted :
    (2 : ℚ) ≠ 0 ∧ (3 : ℚ) ≠ 0 ∧
    (∃ (α₁ α₄₁ α₄₂ β₂ : ℚ), α₄₁ ≠ 0 ∧ α₄₂ ≠ 0 ∧ α₄₁ ≠ α₄₂ ∧
      HasTrivDer ℚ (mscPaperA3 α₁ α₄₁ β₂).Alg ∧ HasTrivDer ℚ (mscPaperA3 α₁ α₄₂ β₂).Alg ∧
      Nonempty ((mscPaperA3 α₁ α₄₁ β₂).Alg ≃ₙₐ[ℚ] (mscPaperA3 α₁ α₄₂ β₂).Alg)) ∧
    (∃ (β₁₁ β₁₂ : ℚ), (¬ ∃ t : ℚ, β₁₁ - t ^ 3 = 0) ∧ (¬ ∃ t : ℚ, β₁₂ - t ^ 3 = 0) ∧
      β₁₁ ≠ β₁₂ ∧ HasTrivDer ℚ (mscPaperA11 β₁₁).Alg ∧ HasTrivDer ℚ (mscPaperA11 β₁₂).Alg ∧
      Nonempty ((mscPaperA11 β₁₁).Alg ≃ₙₐ[ℚ] (mscPaperA11 β₁₂).Alg)) ∧
    (∃ (β₁₁ β₁₂ : ℚ), β₁₁ ≠ 0 ∧ β₁₂ ≠ 0 ∧ β₁₁ ≠ β₁₂ ∧
      HasTrivDer ℚ (mscPaperA12 β₁₁).Alg ∧ HasTrivDer ℚ (mscPaperA12 β₁₂).Alg ∧
      Nonempty ((mscPaperA12 β₁₁).Alg ≃ₙₐ[ℚ] (mscPaperA12 β₁₂).Alg)) := by
  have h2 : (2 : ℚ) ≠ 0 := two_ne_zero; have h3 : (3 : ℚ) ≠ 0 := by norm_num
  exact ⟨h2, h3, ⟨0, 1, 4, 0, by norm_num, by norm_num, by norm_num,
      (hasTrivDer_mscPaperA3_iff h2 0 1 0).mpr (by norm_num),
      (hasTrivDer_mscPaperA3_iff h2 0 4 0).mpr (by norm_num), equiv_cb (gl2Mk 1 0 0 2 (by norm_num))
        (by rw [changeBasis_gl2Mk_eq_iff]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp; norm_num)⟩,
    ⟨2, 4, rat_no_cube_root_two_or_four (.inl rfl), rat_no_cube_root_two_or_four (.inr rfl),
      by norm_num, (hasTrivDer_mscPaperA11_iff h3 2).mpr (by norm_num),
      (hasTrivDer_mscPaperA11_iff h3 4).mpr (by norm_num), equiv_A11_two_four⟩,
    ⟨1, 4, by norm_num, by norm_num, by norm_num,
      (hasTrivDer_mscPaperA12_iff h2 h3 1).mpr (by norm_num),
      (hasTrivDer_mscPaperA12_iff h2 h3 4).mpr (by norm_num), equiv_cb (gl2Mk 2 0 0 1 (by norm_num))
        (by rw [changeBasis_gl2Mk_eq_iff]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp; norm_num)⟩⟩

/-- **Case-2 refutation of `"only one"` in Theorem 7.4**: over `ℚ`, `A₁₁(2) ≅ A₁₁(4)` with both
parameters satisfying all side conditions and `HasTrivAut`. -/
theorem thm_7_4_uniqueness_refuted :
    (2 : ℚ) ≠ 0 ∧ (3 : ℚ) ≠ 0 ∧
    ∃ (β₁₁ β₁₂ : ℚ), (¬ ∃ t : ℚ, β₁₁ - t ^ 3 = 0) ∧ β₁₁ ≠ 0 ∧ (∀ d : ℚ, d ^ 3 = 1 → d = 1) ∧
      (¬ ∃ t : ℚ, β₁₂ - t ^ 3 = 0) ∧ β₁₂ ≠ 0 ∧ (∀ d : ℚ, d ^ 3 = 1 → d = 1) ∧ β₁₁ ≠ β₁₂ ∧
      HasTrivAut ℚ (mscPaperA11 β₁₁).Alg ∧ HasTrivAut ℚ (mscPaperA11 β₁₂).Alg ∧
      Nonempty ((mscPaperA11 β₁₁).Alg ≃ₙₐ[ℚ] (mscPaperA11 β₁₂).Alg) := by
  have h2 : (2 : ℚ) ≠ 0 := two_ne_zero
  have h1 := rat_no_cube_root_two_or_four (.inl rfl)
  have h4 := rat_no_cube_root_two_or_four (.inr rfl)
  exact ⟨h2, by norm_num, 2, 4, h1, by norm_num, rat_cube_eq_one, h4, by norm_num, rat_cube_eq_one,
    by norm_num, (hasTrivAut_mscPaperA11_iff h2 2).mpr ⟨h1, by norm_num, rat_cube_eq_one⟩,
    (hasTrivAut_mscPaperA11_iff h2 4).mpr ⟨h4, by norm_num, rat_cube_eq_one⟩, equiv_A11_two_four⟩

private lemma not_isSimple_A2_0_1_1 :
    ¬ NonAssocAlgebra.IsSimple ℚ (mscPaperA2 (0 : ℚ) 1 1).Alg := by
  rw [isSimple_alg_iff]; rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, he⟩) <;> try (simp at h)
  have hmem : (-1 : ℚ) ∈ (mscPaperA2 (0 : ℚ) 1 1).leftIdealSlopeSet := by
    simp [mem_leftIdealSlopeSet_iff, evalLeftQuad1_def, evalLeftQuad2_def]
  rw [he] at hmem; exact hmem

private lemma rightTrace_eq_zero_congr {F : Type*} [Field F] {M N : StructMatrix F}
    (e : M.Alg ≃ₙₐ[F] N.Alg) :
    (M.rightTrace₁ = 0 ∧ M.rightTrace₂ = 0) ↔ (N.rightTrace₁ = 0 ∧ N.rightTrace₂ = 0) := by
  obtain ⟨g, rfl⟩ := (nonempty_algEquiv_iff_exists_changeBasis M N).mp ⟨e⟩; have hd := gl2_det g
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨by simp [rightTrace₁_changeBasis, h1, h2],
      by simp [rightTrace₂_changeBasis, h1, h2]⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  rw [rightTrace₁_changeBasis] at h1; rw [rightTrace₂_changeBasis] at h2
  exact ⟨mul_left_cancel₀ hd (by linear_combination g 1 1 * h1 - g 1 0 * h2),
    mul_left_cancel₀ hd (by linear_combination -g 0 1 * h1 + g 0 0 * h2)⟩

private lemma gl2Lower_of_rightTrace_equiv {M N : StructMatrix ℚ} (hMr1 : M.rightTrace₁ = 1)
    (hMr2 : M.rightTrace₂ = 0) (e : M.Alg ≃ₙₐ[ℚ] N.Alg)
    (hNr1 : N.rightTrace₁ = 1 := by simp [rightTrace₁_def])
    (hNr2 : N.rightTrace₂ = 0 := by simp [rightTrace₂_def]) :
    ∃ c d : ℚ, ∃ hd : d ≠ 0, M.changeBasis (gl2Lower c d hd) = N := by
  obtain ⟨g, hg⟩ := (nonempty_algEquiv_iff_exists_changeBasis M N).mp ⟨e⟩
  obtain ⟨ha, hb, hd⟩ := changeBasis_eq_self_upper_of_rightTrace hg hMr1 hMr2 hNr1 hNr2
  refine ⟨g 1 0, g 1 1, hd, ?_⟩; rwa [gl2_ext_eq ha hb rfl rfl (by simpa using hd)] at hg

/-- **Case-2 refutation of Theorem 7.7**: over `ℚ`, `A₂(0, 1, 1)` belongs to `InThm7_7List` yet is
not simple, while `A₃(1/2, -1, 1/2)` is simple yet excluded from `InThm7_7List`. -/
theorem thm_7_7_refuted :
    (2 : ℚ) ≠ 0 ∧ (3 : ℚ) ≠ 0 ∧
    (InThm7_7List ℚ (mscPaperA2 (0 : ℚ) 1 1) ∧
      ¬ NonAssocAlgebra.IsSimple ℚ (mscPaperA2 (0 : ℚ) 1 1).Alg) ∧
    (NonAssocAlgebra.IsSimple ℚ (mscPaperA3 ((1 : ℚ) / 2) (-1) ((1 : ℚ) / 2)).Alg ∧
      ¬ InThm7_7List ℚ (mscPaperA3 ((1 : ℚ) / 2) (-1) ((1 : ℚ) / 2))) := by
  refine ⟨by norm_num, by norm_num, ⟨.inr (.inl ⟨0, 1, 1, one_ne_zero,
      ⟨NonUnitalAlgEquiv.refl ℚ _⟩⟩), not_isSimple_A2_0_1_1⟩, ?_, ?_⟩
  · rw [isSimple_alg_iff]; refine .inr (.inr (.inr ⟨by simp, by simp; ring, by simp, ?_⟩))
    ext y; simp only [mem_leftIdealSlopeSet_iff, evalLeftQuad1_def, mscPaperA3_entries,
      Set.mem_empty_iff_false, iff_false, not_and]; intro _ _; nlinarith [sq_nonneg y]
  · set M := mscPaperA3 ((1 : ℚ) / 2) (-1) ((1 : ℚ) / 2)
    have hMr1 : M.rightTrace₁ = 1 := by simp [M, rightTrace₁_def]
    have hMr2 : M.rightTrace₂ = 0 := by simp [M, rightTrace₂_def]
    have hMl1 : M.leftTrace₁ = 1 := by simp [M, leftTrace₁_def]; norm_num
    have hc0_of {N : StructMatrix ℚ} (e : M.Alg ≃ₙₐ[ℚ] N.Alg) (hN2 : N.α₂ = 0 := by simp)
        (hNr1 : N.rightTrace₁ = 1 := by simp [rightTrace₁_def])
        (hNr2 : N.rightTrace₂ = 0 := by simp [rightTrace₂_def]) :
        ∃ d : ℚ, ∃ hd : d ≠ 0, M.changeBasis (gl2Lower 0 d hd) = N := by
      obtain ⟨c, d, hd, hg⟩ := gl2Lower_of_rightTrace_equiv hMr1 hMr2 e hNr1 hNr2
      have hα₂ := congrArg StructMatrix.α₂ hg; rw [gl2Lower_α₂, hN2] at hα₂; simp [M] at hα₂
      exact ⟨d, hd, hα₂.resolve_left hd ▸ hg⟩
    rintro (⟨α₁, α₂, α₄, β₁, _, ⟨e⟩⟩ | ⟨α₁, α₄, β₂, _, ⟨e⟩⟩ | ⟨α₁, α₄, β₂, hc, ⟨e⟩⟩ |
      ⟨β₁, β₂, _, ⟨e⟩⟩ | ⟨α₁, α₄, _, ⟨e⟩⟩ | ⟨α₁, α₄, _, ⟨e⟩⟩ | ⟨β₁, ⟨e⟩⟩ |
      ⟨β₁, _, ⟨e⟩⟩ | ⟨β₁, _, _, ⟨e⟩⟩ | ⟨β₁, _, ⟨e⟩⟩)
    · exact ((traceDet_ne_zero_congr e).mpr (by simp [traceDet_def, leftTrace₁_def,
        leftTrace₂_def, rightTrace₁_def, rightTrace₂_def])) (by
          simp [M, traceDet_def, leftTrace₂_def, rightTrace₂_def])
    · obtain ⟨d, hd, hg⟩ := hc0_of e
      have hβ₁ := congrArg StructMatrix.β₁ hg; rw [gl2Lower_β₁_zero] at hβ₁; simp [M] at hβ₁
    · obtain ⟨d, hd, hg⟩ := hc0_of e
      have hα₁ := congrArg StructMatrix.α₁ hg; rw [gl2Lower_α₁] at hα₁; simp [M] at hα₁
      have hl1 := congrArg StructMatrix.leftTrace₁ hg
      rw [(gl2Lower_traces M 0 d hd).1, hMl1, zero_mul, add_zero] at hl1
      simp [leftTrace₁_def] at hl1
      rcases hc with ⟨hneq, _⟩ | ⟨_, _, _, hnh⟩ <;>
        [exact hneq (by linarith); exact hnh (by linarith)]
    · obtain ⟨c, d, hd, hg⟩ := gl2Lower_of_rightTrace_equiv hMr1 hMr2 e
      have hα₄ : d ^ 2 * (-1) = 0 := by simpa [gl2Lower_α₄, M] using congrArg StructMatrix.α₄ hg
      exact hd (sq_eq_zero_iff.mp (by linear_combination -hα₄))
    all_goals exact one_ne_zero (hMr1.symm.trans
      ((rightTrace_eq_zero_congr e).mpr (by simp [rightTrace₁_def, rightTrace₂_def])).1)

/-- **Case-2 refutation of Corollary 7.10**: over `ℚ`, `A₂(0, 1, 1)` belongs to `InCor7_10List` and
has only trivial derivations and automorphisms yet is not simple, and `A₁₁(2) ≅ A₁₁(4)` refutes
uniqueness among simple algebras with trivial derivations and automorphisms. -/
theorem cor_7_10_refuted :
    (2 : ℚ) ≠ 0 ∧ (3 : ℚ) ≠ 0 ∧
    (InCor7_10List ℚ (mscPaperA2 (0 : ℚ) 1 1) ∧ HasTrivDer ℚ (mscPaperA2 (0 : ℚ) 1 1).Alg ∧
      HasTrivAut ℚ (mscPaperA2 (0 : ℚ) 1 1).Alg ∧
      ¬ NonAssocAlgebra.IsSimple ℚ (mscPaperA2 (0 : ℚ) 1 1).Alg) ∧
    (∃ (β₁₁ β₁₂ : ℚ), β₁₁ ≠ β₁₂ ∧ InCor7_10List ℚ (mscPaperA11 β₁₁) ∧
      InCor7_10List ℚ (mscPaperA11 β₁₂) ∧
      NonAssocAlgebra.IsSimple ℚ (mscPaperA11 β₁₁).Alg ∧
      NonAssocAlgebra.IsSimple ℚ (mscPaperA11 β₁₂).Alg ∧
      HasTrivDer ℚ (mscPaperA11 β₁₁).Alg ∧ HasTrivDer ℚ (mscPaperA11 β₁₂).Alg ∧
      HasTrivAut ℚ (mscPaperA11 β₁₁).Alg ∧ HasTrivAut ℚ (mscPaperA11 β₁₂).Alg ∧
      Nonempty ((mscPaperA11 β₁₁).Alg ≃ₙₐ[ℚ] (mscPaperA11 β₁₂).Alg)) := by
  have h2 : (2 : ℚ) ≠ 0 := two_ne_zero; have h3 : (3 : ℚ) ≠ 0 := by norm_num
  have h11 (β : ℚ) (hβ : β ≠ 0) (hno : ¬ ∃ t : ℚ, β - t ^ 3 = 0) :
      InCor7_10List ℚ (mscPaperA11 β) ∧ NonAssocAlgebra.IsSimple ℚ (mscPaperA11 β).Alg ∧
        HasTrivDer ℚ (mscPaperA11 β).Alg ∧ HasTrivAut ℚ (mscPaperA11 β).Alg := by
    refine ⟨.inr <| .inr <| .inr <| .inr <| .inr <| .inr
        ⟨β, hno, hβ, rat_cube_eq_one, ⟨NonUnitalAlgEquiv.refl ℚ _⟩⟩, ?_,
      (hasTrivDer_mscPaperA11_iff h3 β).mpr hβ,
      (hasTrivAut_mscPaperA11_iff h2 β).mpr ⟨hno, hβ, rat_cube_eq_one⟩⟩
    rw [isSimple_alg_iff]; refine .inr <| .inr <| .inr ⟨by simp, by simp, by simp, ?_⟩
    ext y; simp [mem_leftIdealSlopeSet_iff, evalLeftQuad2_def, hβ]
  obtain ⟨c2, s2, d2, a2⟩ := h11 2 (by norm_num) (rat_no_cube_root_two_or_four (.inl rfl))
  obtain ⟨c4, s4, d4, a4⟩ := h11 4 (by norm_num) (rat_no_cube_root_two_or_four (.inr rfl))
  exact ⟨h2, h3, ⟨.inr (.inl ⟨0, 1, 1, one_ne_zero, ⟨NonUnitalAlgEquiv.refl ℚ _⟩⟩),
      (hasTrivDer_mscPaperA2_iff h2 0 1 1).mpr one_ne_zero,
      (hasTrivAut_mscPaperA2_iff h2 0 1 1).mpr one_ne_zero, not_isSimple_A2_0_1_1⟩,
    ⟨2, 4, by norm_num, c2, c4, s2, s4, d2, d4, a2, a4, equiv_A11_two_four⟩⟩

end Section7Theorems

end Papers.arxiv_2403_15104
