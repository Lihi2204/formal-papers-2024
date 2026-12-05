module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. El bourkadi, M. W. Mansouri,
   "Cosymplectic Jacobi-Jordan Algebras", arXiv:2405.15785, https://arxiv.org/abs/2405.15785.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_15785/README.md.
-/

public import Papers.arxiv_2405_15785.Cosymplectic
public import Papers.arxiv_2405_15785.FiveDimDefs
import PaperLib.Analysis.Real.CardanoCubic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FinCases

/-!
# Five-Dimensional Classification of Cosymplectic Jacobi–Jordan Algebras

Formalization of Section 5 ("Five-dimensional cosymplectic JJ-algebras", `Theorem 5.1`,
`Remark 7`) and the Example 1 non-triviality completion (`main.tex:229-235`, `main.tex:639-757`) of
S. El bourkadi and M. W. Mansouri, *Cosymplectic Jacobi-Jordan Algebras* (`arXiv:2405.15785`).

## Main results

- `not_nonempty_symplecticEquiv_trivialH4_H4`, `example1_trivialH4_witness`: shows `(TrivialH4 K,
  stdOmega4 K)` is a 4D abelian symplectic JJ-algebra not isomorphic to `H4 K` (Example 1 requires
  non-triviality).
- `j51CosymplecticEquivExt`, `j52CosymplecticEquivExt`, `j53CosymplecticEquivExt`,
  `j50CosymplecticEquivExt`: identifies `J51`, `J52`, `J53`, and `J50` with cosymplectic
  extensions of `H4 K` and `TrivialH4 K`, plus `j53EquivCentralExtZeroH4` (`J_{1,4} ⊕ K`, Remark 7).
- `h4LiteralT1Equiv` and `h4LiteralT2`: checks literal normalizations `T₁`, `T₂` and establishes
  corrected symplectic normalizations (`h4NormalizeCase1SympEquiv`, `h4NormalizeCase2SympEquiv`).
- `ratCounterexample_not_cosymplecticEquiv_models`: proves `CosymplecticExtension ℚ (H4 ℚ)
  (h4AdmissibleEnd 0 2)` is a 5D nontrivial cosymplectic JJ-algebra over `ℚ` not cosymplectically
  isomorphic to any of `J51`, `J52`, `J53`, `J50` (cube-root obstruction).
- `classification_5d_cosymplectic_general`, `classification_5d_jacobiJordan`,
  `classification_5d_cosymplectic_of_hasCubeRoot`, `classification_5d_cosymplectic_real`, and
  pairwise cosymplectic non-isomorphism theorems (`Theorem 5.1`).

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2405_15785

open Module
open JacobiJordan (H4 IsSymplectic SymplecticEquiv)

/-! ### 1. Example 1 non-triviality counterexample (`TrivialH4 K` vs `H4 K`) -/

/-- Over every field `K`, `TrivialH4 K` is not Jacobi–Jordan isomorphic to `H4 K`, showing that
Baklouti–Benayadi's 4D uniqueness theorem (`main.tex:234`) requires non-triviality. -/
theorem not_nonempty_jacobiJordanEquiv_trivialH4_H4 (K : Type*) [Field K] :
    ¬ Nonempty (JacobiJordanEquiv K (TrivialH4 K) (H4 K)) := by
  rintro ⟨e⟩
  have h0 : (H4.eVec 0 : H4 K) * H4.eVec 0 = 0 := by
    have hmul := congrArg e (TrivialH4.mul_eq_zero (e.symm (H4.eVec 0)) (e.symm (H4.eVec 0)))
    rwa [map_mul, e.apply_symm_apply, map_zero] at hmul
  exact H4.nonabelian h0

/-- Over every field `K`, `(TrivialH4 K, TrivialH4.stdOmega4 K)` is not symplectically isomorphic
to `(H4 K, H4.symplecticForm K)`. -/
theorem not_nonempty_symplecticEquiv_trivialH4_H4 (K : Type*) [Field K] :
    ¬ Nonempty (SymplecticEquiv (TrivialH4.stdOmega4 K) (H4.symplecticForm K)) := by
  rintro ⟨e⟩
  exact not_nonempty_jacobiJordanEquiv_trivialH4_H4 K ⟨e.toJacobiJordanEquiv⟩

/-- Joint witness for the Example 1 omission: `(TrivialH4 K, stdOmega4 K)` is a 4-dimensional
symplectic Jacobi–Jordan algebra not symplectically isomorphic to `H4 K`. -/
theorem example1_trivialH4_witness (K : Type*) [Field K] :
    finrank K (TrivialH4 K) = 4 ∧ IsJacobiJordan (TrivialH4 K) ∧
      IsSymplectic (TrivialH4.stdOmega4 K) ∧
      ¬ Nonempty (SymplecticEquiv (TrivialH4.stdOmega4 K) (H4.symplecticForm K)) :=
  ⟨TrivialH4.finrank_eq_four, inferInstance, TrivialH4.isSymplectic_stdOmega4,
    not_nonempty_symplecticEquiv_trivialH4_H4 K⟩

/-! ### 2. Cosymplectic extension transport and model identifications -/

section ExtensionTransport

private def jjEquivTrans {K A B C : Type*} [CommRing K]
    [NonUnitalNonAssocCommRing A] [Module K A] [NonUnitalNonAssocCommRing B] [Module K B]
    [NonUnitalNonAssocCommRing C] [Module K C]
    (e₁ : JacobiJordanEquiv K A B) (e₂ : JacobiJordanEquiv K B C) : JacobiJordanEquiv K A C where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_mul' x y := by change e₂ (e₁ (x * y)) = e₂ (e₁ x) * e₂ (e₁ y); rw [map_mul, map_mul]

private def cosymplecticExtensionJJEquiv {K H₁ H₂ : Type*} [Field K]
    [NonUnitalNonAssocCommRing H₁] [Module K H₁] [NonUnitalNonAssocCommRing H₂] [Module K H₂]
    (e : JacobiJordanEquiv K H₁ H₂) {D₁ : H₁ →ₗ[K] H₁} {D₂ : H₂ →ₗ[K] H₂}
    (hD : ∀ x : H₁, e (D₁ x) = D₂ (e x)) :
    JacobiJordanEquiv K (CosymplecticExtension K H₁ D₁) (CosymplecticExtension K H₂ D₂) where
  toFun u := CosymplecticExtension.ofProd K H₂ D₂ (u.toProd.1, e u.toProd.2)
  invFun v := CosymplecticExtension.ofProd K H₁ D₁ (v.toProd.1, e.symm v.toProd.2)
  left_inv u := CosymplecticExtension.ext <| by simp
  right_inv v := CosymplecticExtension.ext <| by simp
  map_add' _ _ := CosymplecticExtension.ext <| by simp [map_add]
  map_smul' _ _ := CosymplecticExtension.ext <| by simp [map_smul]
  map_mul' u v := CosymplecticExtension.ext <| by
    simp [CosymplecticExtension.toProd_mul, map_add, map_smul, map_mul, hD]

private lemma cosymplecticExtensionJJEquiv_apply {K H₁ H₂ : Type*} [Field K]
    [NonUnitalNonAssocCommRing H₁] [Module K H₁] [NonUnitalNonAssocCommRing H₂] [Module K H₂]
    (e : JacobiJordanEquiv K H₁ H₂) {D₁ : H₁ →ₗ[K] H₁} {D₂ : H₂ →ₗ[K] H₂}
    (hD : ∀ x : H₁, e (D₁ x) = D₂ (e x)) (u : CosymplecticExtension K H₁ D₁) :
    cosymplecticExtensionJJEquiv e hD u =
      CosymplecticExtension.ofProd K H₂ D₂ (u.toProd.1, e u.toProd.2) := rfl

private def cosymplecticExtensionEquiv {K H₁ H₂ : Type*} [Field K]
    [NonUnitalNonAssocCommRing H₁] [Module K H₁] [NonUnitalNonAssocCommRing H₂] [Module K H₂]
    {ω₁ : LinearMap.BilinForm K H₁} {ω₂ : LinearMap.BilinForm K H₂}
    (e : SymplecticEquiv ω₁ ω₂) {D₁ : H₁ →ₗ[K] H₁} {D₂ : H₂ →ₗ[K] H₂}
    (hD : ∀ x : H₁, e (D₁ x) = D₂ (e x)) :
    CosymplecticEquiv
      (CosymplecticExtension.extAlpha K H₁ D₁) (CosymplecticExtension.extOmega ω₁)
      (CosymplecticExtension.extAlpha K H₂ D₂) (CosymplecticExtension.extOmega ω₂) :=
  { cosymplecticExtensionJJEquiv e.toJacobiJordanEquiv hD with
    map_alpha' := fun u ↦ by
      change CosymplecticExtension.extAlpha K H₂ D₂
        (cosymplecticExtensionJJEquiv e.toJacobiJordanEquiv hD u) = _
      simp [cosymplecticExtensionJJEquiv_apply]
    map_omega' := fun u v ↦ by
      change CosymplecticExtension.extOmega ω₂
        (cosymplecticExtensionJJEquiv e.toJacobiJordanEquiv hD u)
        (cosymplecticExtensionJJEquiv e.toJacobiJordanEquiv hD v) = _
      rw [cosymplecticExtensionJJEquiv_apply, cosymplecticExtensionJJEquiv_apply,
        CosymplecticExtension.extOmega_apply, CosymplecticExtension.extOmega_apply,
        CosymplecticExtension.toProd_ofProd, CosymplecticExtension.toProd_ofProd]
      exact e.map_bilin u.toProd.2 v.toProd.2 }

end ExtensionTransport

/-- The zero parameter choice `(0, 0)` gives the zero endomorphism of `H4 K`. -/
theorem h4AdmissibleEnd_zero_zero {K : Type*} [CommRing K] :
    h4AdmissibleEnd (0 : K) 0 = 0 :=
  LinearMap.ext fun u ↦ H4.ext fun i ↦ by fin_cases i <;> simp

/-- Cosymplectic isomorphism between `J51 K` and the cosymplectic extension of `(H4 K, ω_H)`
by `h4AdmissibleEnd 0 1`. -/
def j51CosymplecticEquivExt (K : Type*) [Field K] :
    CosymplecticEquiv (J51.stdAlpha5 K) (J51.stdOmega5 K)
      (CosymplecticExtension.extAlpha K (H4 K) (h4AdmissibleEnd 0 1))
      (CosymplecticExtension.extOmega (H4.symplecticForm K)) where
  toFun u := CosymplecticExtension.ofProd K (H4 K) (h4AdmissibleEnd 0 1)
    (u.toTuple 4, H4.ofTuple ![u.toTuple 0, u.toTuple 1, u.toTuple 2, u.toTuple 3])
  invFun p := J51.ofTuple ![p.toProd.2.toTuple 0, p.toProd.2.toTuple 1,
    p.toProd.2.toTuple 2, p.toProd.2.toTuple 3, p.toProd.1]
  left_inv u := J51.ext <| funext fun i ↦ by fin_cases i <;> simp
  right_inv p := CosymplecticExtension.ext <| Prod.ext (by simp) <| H4.ext fun i ↦ by
    fin_cases i <;> simp
  map_add' _ _ := CosymplecticExtension.ext <| Prod.ext (by simp) <| H4.ext fun i ↦ by
    fin_cases i <;> simp
  map_smul' _ _ := CosymplecticExtension.ext <| Prod.ext (by simp) <| H4.ext fun i ↦ by
    fin_cases i <;> simp
  map_mul' _ _ := CosymplecticExtension.ext <| Prod.ext (by simp) <| H4.ext fun i ↦ by
    fin_cases i <;> simp <;> ring
  map_alpha' _ := by simp
  map_omega' _ _ := by simp [H4.symplecticForm_apply]
@[simp, grind =] theorem j51CosymplecticEquivExt_apply {K : Type*} [Field K] (u : J51 K) :
    j51CosymplecticEquivExt K u = CosymplecticExtension.ofProd K (H4 K) (h4AdmissibleEnd 0 1)
      (u.toTuple 4, H4.ofTuple ![u.toTuple 0, u.toTuple 1, u.toTuple 2, u.toTuple 3]) := by rfl
@[simp, grind =] theorem j51CosymplecticEquivExt_symm_apply {K : Type*} [Field K]
    (p : CosymplecticExtension K (H4 K) (h4AdmissibleEnd 0 1)) :
    (j51CosymplecticEquivExt K).symm p = J51.ofTuple ![p.toProd.2.toTuple 0,
      p.toProd.2.toTuple 1, p.toProd.2.toTuple 2, p.toProd.2.toTuple 3, p.toProd.1] :=
  EquivLike.injective (j51CosymplecticEquivExt K) <| by
    rw [CosymplecticEquiv.apply_symm_apply, j51CosymplecticEquivExt_apply]
    exact CosymplecticExtension.ext <| Prod.ext (by simp) <|
      H4.ext fun i ↦ by fin_cases i <;> simp

/-- Cosymplectic isomorphism between `J52 K` and the cosymplectic extension of `(H4 K, ω_H)`
by `h4AdmissibleEnd 1 0`. -/
def j52CosymplecticEquivExt (K : Type*) [Field K] :
    CosymplecticEquiv (J52.stdAlpha5 K) (J52.stdOmega5 K)
      (CosymplecticExtension.extAlpha K (H4 K) (h4AdmissibleEnd 1 0))
      (CosymplecticExtension.extOmega (H4.symplecticForm K)) where
  toFun u := CosymplecticExtension.ofProd K (H4 K) (h4AdmissibleEnd 1 0)
    (u.toTuple 4, H4.ofTuple ![u.toTuple 0, u.toTuple 1, u.toTuple 2, u.toTuple 3])
  invFun p := J52.ofTuple ![p.toProd.2.toTuple 0, p.toProd.2.toTuple 1,
    p.toProd.2.toTuple 2, p.toProd.2.toTuple 3, p.toProd.1]
  left_inv u := J52.ext <| funext fun i ↦ by fin_cases i <;> simp
  right_inv p := CosymplecticExtension.ext <| Prod.ext (by simp) <| H4.ext fun i ↦ by
    fin_cases i <;> simp
  map_add' _ _ := CosymplecticExtension.ext <| Prod.ext (by simp) <| H4.ext fun i ↦ by
    fin_cases i <;> simp
  map_smul' _ _ := CosymplecticExtension.ext <| Prod.ext (by simp) <| H4.ext fun i ↦ by
    fin_cases i <;> simp
  map_mul' _ _ := CosymplecticExtension.ext <| Prod.ext (by simp) <| H4.ext fun i ↦ by
    fin_cases i <;> simp <;> ring
  map_alpha' _ := by simp
  map_omega' _ _ := by simp [H4.symplecticForm_apply]
@[simp, grind =] theorem j52CosymplecticEquivExt_apply {K : Type*} [Field K] (u : J52 K) :
    j52CosymplecticEquivExt K u = CosymplecticExtension.ofProd K (H4 K) (h4AdmissibleEnd 1 0)
      (u.toTuple 4, H4.ofTuple ![u.toTuple 0, u.toTuple 1, u.toTuple 2, u.toTuple 3]) := by rfl
@[simp, grind =] theorem j52CosymplecticEquivExt_symm_apply {K : Type*} [Field K]
    (p : CosymplecticExtension K (H4 K) (h4AdmissibleEnd 1 0)) :
    (j52CosymplecticEquivExt K).symm p = J52.ofTuple ![p.toProd.2.toTuple 0,
      p.toProd.2.toTuple 1, p.toProd.2.toTuple 2, p.toProd.2.toTuple 3, p.toProd.1] :=
  EquivLike.injective (j52CosymplecticEquivExt K) <| by
    rw [CosymplecticEquiv.apply_symm_apply, j52CosymplecticEquivExt_apply]
    exact CosymplecticExtension.ext <| Prod.ext (by simp) <|
      H4.ext fun i ↦ by fin_cases i <;> simp

/-- Cosymplectic isomorphism between `J53 K` and the cosymplectic extension of `(H4 K, ω_H)`
by `h4AdmissibleEnd 0 0`. -/
def j53CosymplecticEquivExt (K : Type*) [Field K] :
    CosymplecticEquiv (J53.stdAlpha5 K) (J53.stdOmega5 K)
      (CosymplecticExtension.extAlpha K (H4 K) (h4AdmissibleEnd 0 0))
      (CosymplecticExtension.extOmega (H4.symplecticForm K)) where
  toFun u := CosymplecticExtension.ofProd K (H4 K) (h4AdmissibleEnd 0 0)
    (u.toTuple 4, H4.ofTuple ![u.toTuple 0, u.toTuple 1, u.toTuple 2, u.toTuple 3])
  invFun p := J53.ofTuple ![p.toProd.2.toTuple 0, p.toProd.2.toTuple 1,
    p.toProd.2.toTuple 2, p.toProd.2.toTuple 3, p.toProd.1]
  left_inv u := J53.ext <| funext fun i ↦ by fin_cases i <;> simp
  right_inv p := CosymplecticExtension.ext <| Prod.ext (by simp) <| H4.ext fun i ↦ by
    fin_cases i <;> simp
  map_add' _ _ := CosymplecticExtension.ext <| Prod.ext (by simp) <| H4.ext fun i ↦ by
    fin_cases i <;> simp
  map_smul' _ _ := CosymplecticExtension.ext <| Prod.ext (by simp) <| H4.ext fun i ↦ by
    fin_cases i <;> simp
  map_mul' _ _ := CosymplecticExtension.ext <| Prod.ext (by simp) <| H4.ext fun i ↦ by
    fin_cases i <;> simp
  map_alpha' _ := by simp
  map_omega' _ _ := by simp [H4.symplecticForm_apply]
@[simp, grind =] theorem j53CosymplecticEquivExt_apply {K : Type*} [Field K] (u : J53 K) :
    j53CosymplecticEquivExt K u = CosymplecticExtension.ofProd K (H4 K) (h4AdmissibleEnd 0 0)
      (u.toTuple 4, H4.ofTuple ![u.toTuple 0, u.toTuple 1, u.toTuple 2, u.toTuple 3]) := by rfl
@[simp, grind =] theorem j53CosymplecticEquivExt_symm_apply {K : Type*} [Field K]
    (p : CosymplecticExtension K (H4 K) (h4AdmissibleEnd 0 0)) :
    (j53CosymplecticEquivExt K).symm p = J53.ofTuple ![p.toProd.2.toTuple 0,
      p.toProd.2.toTuple 1, p.toProd.2.toTuple 2, p.toProd.2.toTuple 3, p.toProd.1] :=
  EquivLike.injective (j53CosymplecticEquivExt K) <| by
    rw [CosymplecticEquiv.apply_symm_apply, j53CosymplecticEquivExt_apply]
    exact CosymplecticExtension.ext <| Prod.ext (by simp) <|
      H4.ext fun i ↦ by fin_cases i <;> simp

/-- Cosymplectic isomorphism between `J50 K` and the cosymplectic extension of `(TrivialH4 K,
stdOmega4 K)` by `TrivialH4.endD2 K`. -/
def j50CosymplecticEquivExt (K : Type*) [Field K] :
    CosymplecticEquiv (J50.stdAlpha5 K) (J50.omega50 K)
      (CosymplecticExtension.extAlpha K (TrivialH4 K) (TrivialH4.endD2 K))
      (CosymplecticExtension.extOmega (TrivialH4.stdOmega4 K)) where
  toFun u := CosymplecticExtension.ofProd K (TrivialH4 K) (TrivialH4.endD2 K)
    (u.toTuple 4, TrivialH4.ofTuple ![u.toTuple 0, u.toTuple 1, u.toTuple 2, u.toTuple 3])
  invFun p := J50.ofTuple ![p.toProd.2.toTuple 0, p.toProd.2.toTuple 1,
    p.toProd.2.toTuple 2, p.toProd.2.toTuple 3, p.toProd.1]
  left_inv u := J50.ext <| funext fun i ↦ by fin_cases i <;> simp
  right_inv p := CosymplecticExtension.ext <| Prod.ext (by simp) <| TrivialH4.ext <| funext fun i ↦
    by fin_cases i <;> simp
  map_add' _ _ := CosymplecticExtension.ext <| Prod.ext (by simp) <| TrivialH4.ext <| funext fun i ↦
    by fin_cases i <;> simp
  map_smul' _ _ := CosymplecticExtension.ext <| Prod.ext (by simp) <| TrivialH4.ext <|
    funext fun i ↦ by fin_cases i <;> simp
  map_mul' _ _ := CosymplecticExtension.ext <| Prod.ext (by simp) <| TrivialH4.ext <| funext fun i ↦
    by fin_cases i <;> simp <;> ring
  map_alpha' _ := by simp
  map_omega' _ _ := by simp [TrivialH4.stdOmega4_apply]
@[simp, grind =] theorem j50CosymplecticEquivExt_apply {K : Type*} [Field K] (u : J50 K) :
    j50CosymplecticEquivExt K u = CosymplecticExtension.ofProd K (TrivialH4 K) (TrivialH4.endD2 K)
      (u.toTuple 4, TrivialH4.ofTuple ![u.toTuple 0, u.toTuple 1, u.toTuple 2, u.toTuple 3]) := by
  rfl
@[simp, grind =] theorem j50CosymplecticEquivExt_symm_apply {K : Type*} [Field K]
    (p : CosymplecticExtension K (TrivialH4 K) (TrivialH4.endD2 K)) :
    (j50CosymplecticEquivExt K).symm p = J50.ofTuple ![p.toProd.2.toTuple 0,
      p.toProd.2.toTuple 1, p.toProd.2.toTuple 2, p.toProd.2.toTuple 3, p.toProd.1] :=
  EquivLike.injective (j50CosymplecticEquivExt K) <| by
    rw [CosymplecticEquiv.apply_symm_apply, j50CosymplecticEquivExt_apply]
    exact CosymplecticExtension.ext <| Prod.ext (by simp) <|
      TrivialH4.ext <| funext fun i ↦ by fin_cases i <;> simp

section RemarkSeven

/-- Remark 7 (`main.tex:753`): `J53 K` is Jacobi–Jordan isomorphic to the direct sum `H4 K ⊕ K`
(modeled as `CentralExt K (H4 K) 0`). -/
def j53EquivCentralExtZeroH4 (K : Type*) [Field K] :
    JacobiJordanEquiv K (J53 K)
      (CentralExt K (H4 K) (0 : LinearMap.BilinForm K (H4 K)) ⟨fun _ _ ↦ rfl⟩) where
  toFun u := CentralExt.ofProd K (H4 K) 0 ⟨fun _ _ ↦ rfl⟩
    (H4.ofTuple ![u.toTuple 0, u.toTuple 1, u.toTuple 2, u.toTuple 3], u.toTuple 4)
  invFun p := J53.ofTuple ![p.toProd.1.toTuple 0, p.toProd.1.toTuple 1,
    p.toProd.1.toTuple 2, p.toProd.1.toTuple 3, p.toProd.2]
  left_inv u := J53.ext <| funext fun i ↦ by fin_cases i <;> simp
  right_inv p := CentralExt.ext <| Prod.ext (H4.ext fun i ↦ by fin_cases i <;> simp) (by simp)
  map_add' _ _ := CentralExt.ext <| Prod.ext (H4.ext fun i ↦ by fin_cases i <;> simp) (by simp)
  map_smul' _ _ := CentralExt.ext <| Prod.ext (H4.ext fun i ↦ by fin_cases i <;> simp) (by simp)
  map_mul' _ _ := CentralExt.ext <| Prod.ext (H4.ext fun i ↦ by fin_cases i <;> simp) (by simp)
@[simp, grind =] theorem j53EquivCentralExtZeroH4_apply {K : Type*} [Field K] (u : J53 K) :
    j53EquivCentralExtZeroH4 K u = CentralExt.ofProd K (H4 K) 0 ⟨fun _ _ ↦ rfl⟩
      (H4.ofTuple ![u.toTuple 0, u.toTuple 1, u.toTuple 2, u.toTuple 3], u.toTuple 4) := by rfl
@[simp, grind =] theorem j53EquivCentralExtZeroH4_symm_apply {K : Type*} [Field K]
    (p : CentralExt K (H4 K) (0 : LinearMap.BilinForm K (H4 K)) ⟨fun _ _ ↦ rfl⟩) :
    (j53EquivCentralExtZeroH4 K).symm p = J53.ofTuple ![p.toProd.1.toTuple 0,
      p.toProd.1.toTuple 1, p.toProd.1.toTuple 2, p.toProd.1.toTuple 3, p.toProd.2] := by rfl

end RemarkSeven

/-! ### 3. Normalizations of `h4AdmissibleEnd a₂₁ a₃₁` -/

private def h4EliminateA21Equiv {K : Type*} [Field K] (a₂₁ a₃₁ : K) (_ha : a₃₁ ≠ 0) :
    SymplecticEquiv (H4.symplecticForm K) (H4.symplecticForm K) where
  toFun u := H4.ofTuple
    ![u.toTuple 0, u.toTuple 1 - (a₂₁ / a₃₁) * u.toTuple 2, u.toTuple 2, u.toTuple 3]
  invFun v := H4.ofTuple
    ![v.toTuple 0, v.toTuple 1 + (a₂₁ / a₃₁) * v.toTuple 2, v.toTuple 2, v.toTuple 3]
  left_inv u := H4.ext fun i ↦ by fin_cases i <;> simp
  right_inv v := H4.ext fun i ↦ by fin_cases i <;> simp
  map_add' _ _ := H4.ext fun i ↦ by fin_cases i <;> simp; ring
  map_smul' _ _ := H4.ext fun i ↦ by fin_cases i <;> simp; ring
  map_mul' _ _ := H4.ext fun i ↦ by fin_cases i <;> simp
  map_bilin' _ _ := by simp [H4.symplecticForm_apply, -mul_eq_mul_left_iff]; ring

private lemma h4EliminateA21Equiv_apply {K : Type*} [Field K] (a₂₁ a₃₁ : K) (ha : a₃₁ ≠ 0)
    (u : H4 K) :
    h4EliminateA21Equiv a₂₁ a₃₁ ha u = H4.ofTuple
      ![u.toTuple 0, u.toTuple 1 - (a₂₁ / a₃₁) * u.toTuple 2, u.toTuple 2, u.toTuple 3] := rfl

private theorem h4EliminateA21Equiv_intertwines {K : Type*} [Field K] (a₂₁ a₃₁ : K)
    (ha : a₃₁ ≠ 0) (u : H4 K) :
    h4EliminateA21Equiv a₂₁ a₃₁ ha (h4AdmissibleEnd a₂₁ a₃₁ u) =
      h4AdmissibleEnd 0 a₃₁ (h4EliminateA21Equiv a₂₁ a₃₁ ha u) := by
  refine H4.ext fun i ↦ ?_
  rw [h4EliminateA21Equiv_apply, h4EliminateA21Equiv_apply]
  fin_cases i
  · simp
  · simp; field_simp [ha]; ring
  · simp
  · simp; field_simp [ha]; ring

/-- Literal automorphism `T₁` of `H4 K` (`main.tex:687-697`) when `a₃₁ ≠ 0`. -/
def h4LiteralT1Equiv {K : Type*} [Field K] (a₂₁ a₃₁ : K) (ha : a₃₁ ≠ 0) :
    JacobiJordanEquiv K (H4 K) (H4 K) where
  toFun u := H4.ofTuple ![u.toTuple 0, u.toTuple 1 - (a₂₁ / a₃₁) * u.toTuple 2,
    a₃₁⁻¹ * u.toTuple 2, a₃₁⁻¹ * u.toTuple 3]
  invFun v := H4.ofTuple ![v.toTuple 0, v.toTuple 1 + a₂₁ * v.toTuple 2,
    a₃₁ * v.toTuple 2, a₃₁ * v.toTuple 3]
  left_inv u := H4.ext fun i ↦ by
    fin_cases i
    · simp
    · simp; field_simp [ha]; ring
    · simp [ha]
    · simp [ha]
  right_inv v := H4.ext fun i ↦ by
    fin_cases i
    · simp
    · simp; field_simp [ha]; ring
    · simp [ha]
    · simp [ha]
  map_add' _ _ := H4.ext fun i ↦ by fin_cases i <;> simp <;> ring
  map_smul' _ _ := H4.ext fun i ↦ by fin_cases i <;> simp <;> ring
  map_mul' _ _ := H4.ext fun i ↦ by
    fin_cases i
    · simp
    · simp
    · simp
    · simp; ring

@[simp, grind =] theorem h4LiteralT1Equiv_apply {K : Type*} [Field K] (a₂₁ a₃₁ : K)
    (ha : a₃₁ ≠ 0) (u : H4 K) :
    h4LiteralT1Equiv a₂₁ a₃₁ ha u = H4.ofTuple ![u.toTuple 0,
      u.toTuple 1 - (a₂₁ / a₃₁) * u.toTuple 2, a₃₁⁻¹ * u.toTuple 2, a₃₁⁻¹ * u.toTuple 3] := by
  rfl

@[simp, grind =] theorem h4LiteralT1Equiv_symm_apply {K : Type*} [Field K] (a₂₁ a₃₁ : K)
    (ha : a₃₁ ≠ 0) (v : H4 K) :
    (h4LiteralT1Equiv a₂₁ a₃₁ ha).symm v = H4.ofTuple ![v.toTuple 0,
      v.toTuple 1 + a₂₁ * v.toTuple 2, a₃₁ * v.toTuple 2, a₃₁ * v.toTuple 3] :=
  EquivLike.injective (h4LiteralT1Equiv a₂₁ a₃₁ ha) <| by
    rw [JacobiJordanEquiv.apply_symm_apply, h4LiteralT1Equiv_apply]
    exact H4.ext fun i ↦ by
      fin_cases i
      · simp
      · simp only [Fin.mk_one, Fin.isValue, H4.toTuple_ofTuple, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        field_simp [ha]; ring
      · simp [ha]
      · simp [ha]

/-- `h4LiteralT1Equiv` intertwines `h4AdmissibleEnd a₂₁ a₃₁` and `h4AdmissibleEnd 0 1`, and
pulls `a₃₁ • H4.symplecticForm K` back to `H4.symplecticForm K` (note: pushforward of
`a₃₁ • H4.symplecticForm K` scales by `a₃₁^2`, not `1`). -/
theorem h4LiteralT1Equiv_intertwines_and_pullback {K : Type*} [Field K] (a₂₁ a₃₁ : K)
    (ha : a₃₁ ≠ 0) :
    (∀ u : H4 K, h4LiteralT1Equiv a₂₁ a₃₁ ha (h4AdmissibleEnd a₂₁ a₃₁ u) =
      h4AdmissibleEnd 0 1 (h4LiteralT1Equiv a₂₁ a₃₁ ha u)) ∧
    (∀ u v : H4 K, (a₃₁ • H4.symplecticForm K) (h4LiteralT1Equiv a₂₁ a₃₁ ha u)
      (h4LiteralT1Equiv a₂₁ a₃₁ ha v) = H4.symplecticForm K u v) := by
  refine ⟨fun u ↦ H4.ext fun i ↦ ?_, fun u v ↦ ?_⟩
  · rw [h4LiteralT1Equiv_apply, h4LiteralT1Equiv_apply]
    fin_cases i
    · simp
    · simp; field_simp [ha]; ring
    · simp [ha]
    · simp; field_simp [ha]; ring
  · rw [h4LiteralT1Equiv_apply, h4LiteralT1Equiv_apply]
    simp [H4.symplecticForm_apply]; field_simp [ha]; ring

/-- Pushforward of `a₃₁ • H4.symplecticForm K` under `h4LiteralT1Equiv` scales by `a₃₁^2`. -/
theorem h4LiteralT1Equiv_pushforward {K : Type*} [Field K] (a₂₁ a₃₁ : K) (ha : a₃₁ ≠ 0)
    (u v : H4 K) :
    (a₃₁ • H4.symplecticForm K) ((h4LiteralT1Equiv a₂₁ a₃₁ ha).symm u)
      ((h4LiteralT1Equiv a₂₁ a₃₁ ha).symm v) = a₃₁ ^ 2 * H4.symplecticForm K u v := by
  rw [h4LiteralT1Equiv_symm_apply, h4LiteralT1Equiv_symm_apply]
  simp [H4.symplecticForm_apply]; ring

/-- Unconditional Jacobi–Jordan isomorphism from `CosymplecticExtension K (H4 K)
(h4AdmissibleEnd a₂₁ a₃₁)` to `J51 K` whenever `a₃₁ ≠ 0`. -/
def cosymplecticExtH4_jjEquiv_J51 {K : Type*} [Field K] (a₂₁ a₃₁ : K) (ha : a₃₁ ≠ 0) :
    JacobiJordanEquiv K (CosymplecticExtension K (H4 K) (h4AdmissibleEnd a₂₁ a₃₁)) (J51 K) :=
  jjEquivTrans
    (cosymplecticExtensionJJEquiv (h4LiteralT1Equiv a₂₁ a₃₁ ha)
      (h4LiteralT1Equiv_intertwines_and_pullback a₂₁ a₃₁ ha).1)
    (j51CosymplecticEquivExt K).toJacobiJordanEquiv.symm
@[simp, grind =] theorem cosymplecticExtH4_jjEquiv_J51_apply {K : Type*} [Field K] (a₂₁ a₃₁ : K)
    (ha : a₃₁ ≠ 0) (u : CosymplecticExtension K (H4 K) (h4AdmissibleEnd a₂₁ a₃₁)) :
    cosymplecticExtH4_jjEquiv_J51 a₂₁ a₃₁ ha u = J51.ofTuple ![u.toProd.2.toTuple 0,
      u.toProd.2.toTuple 1 - (a₂₁ / a₃₁) * u.toProd.2.toTuple 2, a₃₁⁻¹ * u.toProd.2.toTuple 2,
      a₃₁⁻¹ * u.toProd.2.toTuple 3, u.toProd.1] :=
  EquivLike.injective (j51CosymplecticEquivExt K).toJacobiJordanEquiv <| by
    change (j51CosymplecticEquivExt K).toJacobiJordanEquiv
      ((j51CosymplecticEquivExt K).toJacobiJordanEquiv.symm
        (cosymplecticExtensionJJEquiv (h4LiteralT1Equiv a₂₁ a₃₁ ha) _ u)) =
      j51CosymplecticEquivExt K (J51.ofTuple _)
    rw [JacobiJordanEquiv.apply_symm_apply, cosymplecticExtensionJJEquiv_apply,
      j51CosymplecticEquivExt_apply]
    exact CosymplecticExtension.ext <| Prod.ext (by simp) <|
      H4.ext fun i ↦ by fin_cases i <;> simp
@[simp, grind =] theorem cosymplecticExtH4_jjEquiv_J51_symm_apply {K : Type*} [Field K]
    (a₂₁ a₃₁ : K) (ha : a₃₁ ≠ 0) (v : J51 K) :
    (cosymplecticExtH4_jjEquiv_J51 a₂₁ a₃₁ ha).symm v =
      CosymplecticExtension.ofProd K (H4 K) (h4AdmissibleEnd a₂₁ a₃₁) (v.toTuple 4,
        H4.ofTuple ![v.toTuple 0, v.toTuple 1 + a₂₁ * v.toTuple 2, a₃₁ * v.toTuple 2,
          a₃₁ * v.toTuple 3]) :=
  EquivLike.injective (cosymplecticExtH4_jjEquiv_J51 a₂₁ a₃₁ ha) <| by
    rw [JacobiJordanEquiv.apply_symm_apply, cosymplecticExtH4_jjEquiv_J51_apply]
    exact J51.ext <| funext fun i ↦ by
      fin_cases i
      · simp
      · simp only [Fin.mk_one, Fin.isValue, CosymplecticExtension.toProd_ofProd,
          H4.toTuple_ofTuple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          J51.toTuple_ofTuple]
        field_simp [ha]; ring
      · simp [ha]
      · simp [ha]
      · simp

private def h4NormalizeCase1SympEquiv {K : Type*} [Field K] (a₂₁ a₃₁ r : K) (ha : a₃₁ ≠ 0)
    (hr : r ^ 3 = a₃₁) : SymplecticEquiv (H4.symplecticForm K) (H4.symplecticForm K) :=
  have hr0 : r ≠ 0 := fun h0 ↦ ha (by rw [← hr, h0]; ring)
  { toFun := fun u ↦ H4.ofTuple ![r * u.toTuple 0, r ^ 2 * u.toTuple 1 - r⁻¹ * a₂₁ * u.toTuple 2,
      (r ^ 2)⁻¹ * u.toTuple 2, r⁻¹ * u.toTuple 3]
    invFun := fun v ↦ H4.ofTuple ![r⁻¹ * v.toTuple 0,
      (r ^ 2)⁻¹ * v.toTuple 1 + r⁻¹ * a₂₁ * v.toTuple 2, r ^ 2 * v.toTuple 2, r * v.toTuple 3]
    left_inv := fun u ↦ H4.ext fun i ↦ by
      fin_cases i
      · simp [hr0]
      · simp; field_simp [hr0]; ring
      · simp [hr0]
      · simp [hr0]
    right_inv := fun v ↦ H4.ext fun i ↦ by
      fin_cases i
      · simp [hr0]
      · simp; field_simp [hr0]; ring
      · simp [hr0]
      · simp [hr0]
    map_add' := fun _ _ ↦ H4.ext fun i ↦ by fin_cases i <;> simp <;> ring
    map_smul' := fun _ _ ↦ H4.ext fun i ↦ by fin_cases i <;> simp <;> ring
    map_mul' := fun _ _ ↦ H4.ext fun i ↦ by
      fin_cases i
      · simp
      · simp; ring
      · simp
      · simp; field_simp [hr0]
    map_bilin' := fun _ _ ↦ by
      simp [H4.symplecticForm_apply]; field_simp [hr0]; ring }

private lemma h4NormalizeCase1SympEquiv_apply {K : Type*} [Field K] (a₂₁ a₃₁ r : K) (ha : a₃₁ ≠ 0)
    (hr : r ^ 3 = a₃₁) (u : H4 K) :
    h4NormalizeCase1SympEquiv a₂₁ a₃₁ r ha hr u = H4.ofTuple ![r * u.toTuple 0,
      r ^ 2 * u.toTuple 1 - r⁻¹ * a₂₁ * u.toTuple 2, (r ^ 2)⁻¹ * u.toTuple 2, r⁻¹ * u.toTuple 3] :=
  rfl

private theorem h4NormalizeCase1SympEquiv_intertwines {K : Type*} [Field K] (a₂₁ a₃₁ r : K)
    (ha : a₃₁ ≠ 0) (hr : r ^ 3 = a₃₁) (u : H4 K) :
    h4NormalizeCase1SympEquiv a₂₁ a₃₁ r ha hr (h4AdmissibleEnd a₂₁ a₃₁ u) =
      h4AdmissibleEnd 0 1 (h4NormalizeCase1SympEquiv a₂₁ a₃₁ r ha hr u) := by
  have hr0 : r ≠ 0 := fun h0 ↦ ha (by rw [← hr, h0]; ring)
  refine H4.ext fun i ↦ ?_
  rw [h4NormalizeCase1SympEquiv_apply, h4NormalizeCase1SympEquiv_apply]
  fin_cases i
  · simp
  · simp [← hr]; field_simp [hr0]; ring
  · simp [← hr]; field_simp [hr0]
  · simp [← hr]; field_simp [hr0]; ring

private def h4NormalizeCase2SympEquiv {K : Type*} [Field K] (a₂₁ : K) (ha : a₂₁ ≠ 0) :
    SymplecticEquiv (H4.symplecticForm K) (H4.symplecticForm K) where
  toFun u := H4.ofTuple
    ![a₂₁⁻¹ * u.toTuple 0, (a₂₁ ^ 2)⁻¹ * u.toTuple 1, a₂₁ ^ 2 * u.toTuple 2, a₂₁ * u.toTuple 3]
  invFun v := H4.ofTuple
    ![a₂₁ * v.toTuple 0, a₂₁ ^ 2 * v.toTuple 1, (a₂₁ ^ 2)⁻¹ * v.toTuple 2, a₂₁⁻¹ * v.toTuple 3]
  left_inv u := H4.ext fun i ↦ by fin_cases i <;> simp [ha]
  right_inv v := H4.ext fun i ↦ by fin_cases i <;> simp [ha]
  map_add' _ _ := H4.ext fun i ↦ by fin_cases i <;> simp <;> ring
  map_smul' _ _ := H4.ext fun i ↦ by fin_cases i <;> simp <;> ring
  map_mul' _ _ := H4.ext fun i ↦ by
    fin_cases i
    · simp
    · simp; ring
    · simp
    · simp; field_simp [ha]
  map_bilin' _ _ := by simp [H4.symplecticForm_apply]; field_simp [ha]

private lemma h4NormalizeCase2SympEquiv_apply {K : Type*} [Field K] (a₂₁ : K) (ha : a₂₁ ≠ 0)
    (u : H4 K) :
    h4NormalizeCase2SympEquiv a₂₁ ha u = H4.ofTuple ![a₂₁⁻¹ * u.toTuple 0,
      (a₂₁ ^ 2)⁻¹ * u.toTuple 1, a₂₁ ^ 2 * u.toTuple 2, a₂₁ * u.toTuple 3] := rfl

private theorem h4NormalizeCase2SympEquiv_intertwines {K : Type*} [Field K] (a₂₁ : K)
    (ha : a₂₁ ≠ 0) (u : H4 K) :
    h4NormalizeCase2SympEquiv a₂₁ ha (h4AdmissibleEnd a₂₁ 0 u) =
      h4AdmissibleEnd 1 0 (h4NormalizeCase2SympEquiv a₂₁ ha u) := by
  refine H4.ext fun i ↦ ?_
  rw [h4NormalizeCase2SympEquiv_apply, h4NormalizeCase2SympEquiv_apply]
  fin_cases i <;> simp
  · field_simp [ha]
  · field_simp [ha]

/-- Literal matrix `T₂` (`main.tex:700-710`) intertwines `h4AdmissibleEnd a₂₁ 0` with
`h4AdmissibleEnd 1 0`, yet scales `a₂₁ • H4.symplecticForm K` by `a₂₁⁻¹` under pullback and
by `a₂₁ ^ 3` under pushforward. -/
theorem h4LiteralT2_scaling {K : Type*} [Field K] (a₂₁ : K) (ha : a₂₁ ≠ 0) :
    ∃ T₂ : JacobiJordanEquiv K (H4 K) (H4 K),
      (∀ u : H4 K, (T₂ u).toTuple =
        ![a₂₁⁻¹ * u.toTuple 0, (a₂₁ ^ 2)⁻¹ * u.toTuple 1, u.toTuple 2, a₂₁⁻¹ * u.toTuple 3]) ∧
      (∀ u : H4 K, T₂ (h4AdmissibleEnd a₂₁ 0 u) = h4AdmissibleEnd 1 0 (T₂ u)) ∧
      (∀ u v : H4 K, (a₂₁ • H4.symplecticForm K) (T₂ u) (T₂ v) =
        a₂₁⁻¹ * H4.symplecticForm K u v) ∧
      (∀ u v : H4 K, (a₂₁ • H4.symplecticForm K) (T₂.symm u) (T₂.symm v) =
        a₂₁ ^ 3 * H4.symplecticForm K u v) := by
  let T₂ : JacobiJordanEquiv K (H4 K) (H4 K) :=
    { toFun := fun u ↦ H4.ofTuple
        ![a₂₁⁻¹ * u.toTuple 0, (a₂₁ ^ 2)⁻¹ * u.toTuple 1, u.toTuple 2, a₂₁⁻¹ * u.toTuple 3]
      invFun := fun v ↦ H4.ofTuple
        ![a₂₁ * v.toTuple 0, a₂₁ ^ 2 * v.toTuple 1, v.toTuple 2, a₂₁ * v.toTuple 3]
      left_inv := fun u ↦ H4.ext fun i ↦ by fin_cases i <;> simp [ha]
      right_inv := fun v ↦ H4.ext fun i ↦ by fin_cases i <;> simp [ha]
      map_add' := fun _ _ ↦ H4.ext fun i ↦ by fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ H4.ext fun i ↦ by fin_cases i <;> simp <;> ring
      map_mul' := fun _ _ ↦ H4.ext fun i ↦ by fin_cases i <;> simp <;> ring }
  have hT₂ : ∀ u : H4 K, (T₂ u).toTuple =
      ![a₂₁⁻¹ * u.toTuple 0, (a₂₁ ^ 2)⁻¹ * u.toTuple 1, u.toTuple 2, a₂₁⁻¹ * u.toTuple 3] :=
    fun u ↦ H4.toTuple_ofTuple
      ![a₂₁⁻¹ * u.toTuple 0, (a₂₁ ^ 2)⁻¹ * u.toTuple 1, u.toTuple 2, a₂₁⁻¹ * u.toTuple 3]
  have hT₂_symm : ∀ v : H4 K, (T₂.symm v).toTuple =
      ![a₂₁ * v.toTuple 0, a₂₁ ^ 2 * v.toTuple 1, v.toTuple 2, a₂₁ * v.toTuple 3] :=
    fun v ↦ by
      have h : T₂.symm v = H4.ofTuple
          ![a₂₁ * v.toTuple 0, a₂₁ ^ 2 * v.toTuple 1, v.toTuple 2, a₂₁ * v.toTuple 3] :=
        (JacobiJordanEquiv.symm_apply_apply T₂ _).symm.trans <| congrArg T₂.symm <|
          H4.ext fun i ↦ by fin_cases i <;> simp
      rw [h, H4.toTuple_ofTuple]
  refine ⟨T₂, hT₂, fun u ↦ H4.ext fun i ↦ ?_, fun u v ↦ ?_, fun u v ↦ ?_⟩
  · fin_cases i
    · simp [hT₂]
    · simp [hT₂]; field_simp [ha]
    · simp [hT₂]
    · simp [hT₂]; field_simp [ha]
  · simp [H4.symplecticForm_apply, hT₂]; field_simp [ha]
  · simp [H4.symplecticForm_apply, hT₂_symm]; ring

/-! ### 4. Pairwise cosymplectic non-isomorphism and `ℚ` cube-root counterexample -/

private theorem isJacobiJordan_cosymplecticExt_h4 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (a₂₁ a₃₁ : K) : IsJacobiJordan (CosymplecticExtension K (H4 K) (h4AdmissibleEnd a₂₁ a₃₁)) := by
  rw [CosymplecticExtension.isJacobiJordan_iff h2]
  have ⟨hAder, hD2, _⟩ := (h4_end_eq_h4AdmissibleEnd_iff h2 one_ne_zero
    (h4AdmissibleEnd a₂₁ a₃₁)).mpr ⟨a₂₁, a₃₁, rfl⟩
  exact ⟨inferInstance, hAder, hD2⟩

private theorem not_cosymplecticEquiv_trivial_vs_H4 {K J₁ J₂ : Type*} [Field K]
    [NonUnitalNonAssocCommRing J₁] [Module K J₁] [IsScalarTower K J₁ J₁] [SMulCommClass K J₁ J₁]
    [FiniteDimensional K J₁]
    [NonUnitalNonAssocCommRing J₂] [Module K J₂] [IsScalarTower K J₂ J₂] [SMulCommClass K J₂ J₂]
    [FiniteDimensional K J₂]
    {α₁ : Dual K J₁} {ω₁ : LinearMap.BilinForm K J₁} (h₁ : IsCosymplectic α₁ ω₁)
    {α₂ : Dual K J₂} {ω₂ : LinearMap.BilinForm K J₂} (h₂ : IsCosymplectic α₂ ω₂)
    (e₁ : SymplecticEquiv (KerAlpha.omegaKer h₁) (TrivialH4.stdOmega4 K))
    (e₂ : SymplecticEquiv (KerAlpha.omegaKer h₂) (H4.symplecticForm K)) :
    ¬ Nonempty (CosymplecticEquiv α₁ ω₁ α₂ ω₂) := by
  rw [cosymplecticEquiv_iff_symplecticEquiv h₁ h₂]
  rintro ⟨φ, _⟩
  exact not_nonempty_symplecticEquiv_trivialH4_H4 K ⟨(e₁.symm.trans φ).trans e₂⟩

/-- `(J50 K, stdAlpha5 K, omega50 K)` and `(J51 K, stdAlpha5 K, stdOmega5 K)` admit no
cosymplectic isomorphism (`char K ≠ 2`). -/
theorem not_nonempty_cosymplecticEquiv_J50_J51 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    ¬ Nonempty (CosymplecticEquiv (J50.stdAlpha5 K) (J50.omega50 K)
      (J51.stdAlpha5 K) (J51.stdOmega5 K)) := by
  have hE0 := CosymplecticExtension.isCosymplectic_extAlpha_extOmega
    (D := TrivialH4.endD2 K) TrivialH4.isSymplectic_stdOmega4 fun _ _ ↦ by
      simp [TrivialH4.stdOmega4_apply]; ring
  have hE1 := CosymplecticExtension.isCosymplectic_extAlpha_extOmega
    (D := h4AdmissibleEnd (0 : K) 1) (H4.isSymplectic_symplecticForm h2) fun _ _ ↦ by
      simp [H4.symplecticForm_apply]; ring
  have e₀ := kerAlphaEquivOfExtension (D := TrivialH4.endD2 K) TrivialH4.isSymplectic_stdOmega4
    fun _ _ ↦ by simp [TrivialH4.stdOmega4_apply]; ring
  have e₁ := kerAlphaEquivOfExtension (D := h4AdmissibleEnd (0 : K) 1)
    (H4.isSymplectic_symplecticForm h2) fun _ _ ↦ by simp [H4.symplecticForm_apply]; ring
  intro ⟨e⟩
  have e' : CosymplecticEquiv
      (CosymplecticExtension.extAlpha K (TrivialH4 K) (TrivialH4.endD2 K))
      (CosymplecticExtension.extOmega (TrivialH4.stdOmega4 K))
      (CosymplecticExtension.extAlpha K (H4 K) (h4AdmissibleEnd 0 1))
      (CosymplecticExtension.extOmega (H4.symplecticForm K)) :=
    ((j50CosymplecticEquivExt K).symm.trans e).trans (j51CosymplecticEquivExt K)
  exact not_cosymplecticEquiv_trivial_vs_H4 hE0 hE1 e₀ e₁ ⟨e'⟩

/-- `(J50 K, stdAlpha5 K, omega50 K)` and `(J53 K, stdAlpha5 K, stdOmega5 K)` admit no
cosymplectic isomorphism (`char K ≠ 2`). -/
theorem not_nonempty_cosymplecticEquiv_J50_J53 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    ¬ Nonempty (CosymplecticEquiv (J50.stdAlpha5 K) (J50.omega50 K)
      (J53.stdAlpha5 K) (J53.stdOmega5 K)) := by
  have hE0 := CosymplecticExtension.isCosymplectic_extAlpha_extOmega
    (D := TrivialH4.endD2 K) TrivialH4.isSymplectic_stdOmega4 fun _ _ ↦ by
      simp [TrivialH4.stdOmega4_apply]; ring
  have hE3 := CosymplecticExtension.isCosymplectic_extAlpha_extOmega
    (D := h4AdmissibleEnd (0 : K) 0) (H4.isSymplectic_symplecticForm h2) fun _ _ ↦ by
      simp [H4.symplecticForm_apply]
  have e₀ := kerAlphaEquivOfExtension (D := TrivialH4.endD2 K) TrivialH4.isSymplectic_stdOmega4
    fun _ _ ↦ by simp [TrivialH4.stdOmega4_apply]; ring
  have e₃ := kerAlphaEquivOfExtension (D := h4AdmissibleEnd (0 : K) 0)
    (H4.isSymplectic_symplecticForm h2) fun _ _ ↦ by simp [H4.symplecticForm_apply]
  intro ⟨e⟩
  have e' : CosymplecticEquiv
      (CosymplecticExtension.extAlpha K (TrivialH4 K) (TrivialH4.endD2 K))
      (CosymplecticExtension.extOmega (TrivialH4.stdOmega4 K))
      (CosymplecticExtension.extAlpha K (H4 K) (h4AdmissibleEnd 0 0))
      (CosymplecticExtension.extOmega (H4.symplecticForm K)) :=
    ((j50CosymplecticEquivExt K).symm.trans e).trans (j53CosymplecticEquivExt K)
  exact not_cosymplecticEquiv_trivial_vs_H4 hE0 hE3 e₀ e₃ ⟨e'⟩

/-- Pairwise cosymplectic non-isomorphism of `J51`, `J52`, `J53`, and `J50` (`char K ≠ 2`). -/
theorem pairwise_not_nonempty_cosymplecticEquiv {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    ¬ Nonempty (CosymplecticEquiv (J51.stdAlpha5 K) (J51.stdOmega5 K)
        (J52.stdAlpha5 K) (J52.stdOmega5 K)) ∧
      ¬ Nonempty (CosymplecticEquiv (J51.stdAlpha5 K) (J51.stdOmega5 K)
        (J53.stdAlpha5 K) (J53.stdOmega5 K)) ∧
      ¬ Nonempty (CosymplecticEquiv (J52.stdAlpha5 K) (J52.stdOmega5 K)
        (J53.stdAlpha5 K) (J53.stdOmega5 K)) ∧
      ¬ Nonempty (CosymplecticEquiv (J50.stdAlpha5 K) (J50.omega50 K)
        (J51.stdAlpha5 K) (J51.stdOmega5 K)) ∧
      ¬ Nonempty (CosymplecticEquiv (J50.stdAlpha5 K) (J50.omega50 K)
        (J52.stdAlpha5 K) (J52.stdOmega5 K)) ∧
      ¬ Nonempty (CosymplecticEquiv (J50.stdAlpha5 K) (J50.omega50 K)
        (J53.stdAlpha5 K) (J53.stdOmega5 K)) :=
  ⟨fun ⟨e⟩ ↦ not_nonempty_jacobiJordanEquiv_J51_J52 h2 ⟨e.toJacobiJordanEquiv⟩,
    fun ⟨e⟩ ↦ not_nonempty_jacobiJordanEquiv_J51_J53 h2 ⟨e.toJacobiJordanEquiv⟩,
    fun ⟨e⟩ ↦ not_nonempty_jacobiJordanEquiv_J52_J53 ⟨e.toJacobiJordanEquiv⟩,
    not_nonempty_cosymplecticEquiv_J50_J51 h2,
    not_nonempty_cosymplecticEquiv_J50_J52,
    not_nonempty_cosymplecticEquiv_J50_J53 h2⟩

private theorem rat_cube_ne_two (c : ℚ) : c ^ 3 ≠ 2 := by
  intro hc
  have hc0 : c ≠ 0 := fun h0 ↦ by norm_num [h0] at hc
  have hden_ne : c.den ≠ 0 := c.den_nz
  have hq : (c.num : ℚ) ^ 3 = 2 * (c.den : ℚ) ^ 3 := by
    have := congrArg (· * (c.den : ℚ) ^ 3) hc
    rw [← mul_pow, Rat.mul_den_eq_num] at this; exact this
  have hz : c.num ^ 3 = 2 * (c.den : ℤ) ^ 3 := by exact_mod_cast hq
  have hn : c.num.natAbs ^ 3 = 2 * c.den ^ 3 := by
    simpa [Int.natAbs_pow, Int.natAbs_mul] using congrArg Int.natAbs hz
  have hfac := congrArg (fun m : ℕ ↦ m.factorization 2) hn
  rw [Nat.factorization_pow, Nat.factorization_mul two_ne_zero (pow_ne_zero 3 hden_ne),
    Nat.factorization_pow] at hfac
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Nat.Prime.factorization_self Nat.prime_two] at hfac
  omega

/-- Over `ℚ`, `CosymplecticExtension ℚ (H4 ℚ) (h4AdmissibleEnd 0 2)` is a 5-dimensional
nontrivial cosymplectic Jacobi–Jordan algebra that admits no cosymplectic isomorphism to any of
`J51`, `J52`, `J53`, or `J50`. -/
theorem ratCounterexample_not_cosymplecticEquiv_models :
    let D := h4AdmissibleEnd (0 : ℚ) 2
    let JQ := CosymplecticExtension ℚ (H4 ℚ) D
    let αQ := CosymplecticExtension.extAlpha ℚ (H4 ℚ) D
    let ωQ := CosymplecticExtension.extOmega (D := D) (H4.symplecticForm ℚ)
    finrank ℚ JQ = 5 ∧ IsJacobiJordan JQ ∧ IsCosymplectic αQ ωQ ∧ (∃ x y : JQ, x * y ≠ 0) ∧
      ¬ Nonempty (CosymplecticEquiv αQ ωQ (J51.stdAlpha5 ℚ) (J51.stdOmega5 ℚ)) ∧
      ¬ Nonempty (CosymplecticEquiv αQ ωQ (J52.stdAlpha5 ℚ) (J52.stdOmega5 ℚ)) ∧
      ¬ Nonempty (CosymplecticEquiv αQ ωQ (J53.stdAlpha5 ℚ) (J53.stdOmega5 ℚ)) ∧
      ¬ Nonempty (CosymplecticEquiv αQ ωQ (J50.stdAlpha5 ℚ) (J50.omega50 ℚ)) := by
  intro D JQ αQ ωQ
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  have hJJ : IsJacobiJordan JQ := isJacobiJordan_cosymplecticExt_h4 h2 0 2
  have hD_sa : ∀ x y : H4 ℚ, H4.symplecticForm ℚ (D x) y = H4.symplecticForm ℚ x (D y) :=
    fun _ _ ↦ by simp [D, H4.symplecticForm_apply]; ring
  have hcos : IsCosymplectic αQ ωQ :=
    CosymplecticExtension.isCosymplectic_extAlpha_extOmega (H4.isSymplectic_symplecticForm h2) hD_sa
  have hdim : finrank ℚ JQ = 5 := by
    rw [CosymplecticExtension.toLinearEquiv.finrank_eq, Module.finrank_prod, Module.finrank_self,
      H4.finrank_eq_four]
  have hnonab : ∃ x y : JQ, x * y ≠ 0 :=
    ⟨CosymplecticExtension.inl (H4.eVec 0), CosymplecticExtension.inl (H4.eVec 0), fun h0 ↦ by
      have h0' : (CosymplecticExtension.inl (H4.eVec 0) : CosymplecticExtension ℚ (H4 ℚ) D) *
          CosymplecticExtension.inl (H4.eVec 0) = 0 := h0
      rw [CosymplecticExtension.inl_mul_inl] at h0'
      have h1 := congrArg (fun z : CosymplecticExtension ℚ (H4 ℚ) D ↦ z.toProd.2) h0'
      rw [CosymplecticExtension.toProd_inl, CosymplecticExtension.toProd_zero] at h1
      exact H4.nonabelian h1⟩
  have hJJ51 : JacobiJordanEquiv ℚ JQ (J51 ℚ) :=
    cosymplecticExtH4_jjEquiv_J51 (0 : ℚ) 2 h2
  have hE1 := CosymplecticExtension.isCosymplectic_extAlpha_extOmega
    (D := h4AdmissibleEnd (0 : ℚ) 1) (H4.isSymplectic_symplecticForm h2) fun _ _ ↦ by
      simp [H4.symplecticForm_apply]; ring
  have hE0 := CosymplecticExtension.isCosymplectic_extAlpha_extOmega
    (D := TrivialH4.endD2 ℚ) TrivialH4.isSymplectic_stdOmega4 fun _ _ ↦ by
      simp [TrivialH4.stdOmega4_apply]; ring
  have hnot51 : ¬ Nonempty (CosymplecticEquiv αQ ωQ (J51.stdAlpha5 ℚ) (J51.stdOmega5 ℚ)) := by
    rintro ⟨e⟩
    have e' := e.trans (j51CosymplecticEquivExt ℚ)
    obtain ⟨ψ, hψ⟩ := (cosymplecticEquiv_iff_symplecticEquiv hcos hE1).1 ⟨e'⟩
    let kQ := kerAlphaEquivOfExtension (H4.isSymplectic_symplecticForm h2) hD_sa
    let k1 := kerAlphaEquivOfExtension (H4.isSymplectic_symplecticForm h2) (fun _ _ ↦ by
      simp [H4.symplecticForm_apply]; ring :
      ∀ x y : H4 ℚ, H4.symplecticForm ℚ (h4AdmissibleEnd 0 1 x) y =
        H4.symplecticForm ℚ x (h4AdmissibleEnd 0 1 y))
    let φ : SymplecticEquiv (H4.symplecticForm ℚ) (H4.symplecticForm ℚ) :=
      (kQ.symm.trans ψ).trans k1
    have hφD : ∀ x : H4 ℚ, φ (D x) = h4AdmissibleEnd 0 1 (φ x) := fun x ↦ by
      change k1 (ψ (kQ.symm (D x))) = h4AdmissibleEnd 0 1 (k1 (ψ (kQ.symm x)))
      have hkQ : kQ (KerAlpha.reebEnd hcos (kQ.symm x)) = D x := by
        rw [kerAlphaEquivOfExtension_reebEnd, kQ.apply_symm_apply]
      rw [← hkQ, kQ.symm_apply_apply, hψ, kerAlphaEquivOfExtension_reebEnd]
    let c₀ := (φ (H4.eVec 0)).toTuple 0
    let d₂ := (φ (H4.eVec 2)).toTuple 0
    let d₃ := (φ (H4.eVec 2)).toTuple 2
    have hd2 : d₂ = 0 := mul_self_eq_zero.mp <| by
      have hmul := congrArg (fun z : H4 ℚ ↦ z.toTuple 1)
        (show φ (H4.eVec 2) * φ (H4.eVec 2) = 0 by
          rw [← map_mul, H4.eVec_two_mul_two, map_zero])
      simpa [d₂] using hmul
    have hφ3 : φ (H4.eVec 3) = H4.ofTuple ![0, 0, 0, c₀ * d₃] := H4.ext fun i ↦ by
      have hmul : φ (H4.eVec 3) = φ (H4.eVec 0) * φ (H4.eVec 2) := by
        rw [← H4.eVec_zero_mul_two, map_mul]
      rw [hmul]; fin_cases i <;> simp [c₀, d₂, d₃, hd2]
    have hbil : c₀ ^ 2 * d₃ = 1 := by
      have hb := φ.map_bilin (H4.eVec 0) (H4.eVec 3)
      rw [hφ3] at hb
      simpa [H4.symplecticForm_apply, c₀, pow_two, mul_assoc] using hb
    have h2d3 : 2 * d₃ = c₀ := by
      have hev := congrArg (fun z : H4 ℚ ↦ z.toTuple 2) (hφD (H4.eVec 0))
      have hD0 : D (H4.eVec 0) = (2 : ℚ) • H4.eVec 2 := H4.ext fun i ↦ by
        fin_cases i <;> simp [D]
      rw [hD0, map_smul] at hev
      simpa [c₀, d₃] using hev
    exact rat_cube_ne_two c₀ (by linear_combination 2 * hbil - c₀ ^ 2 * h2d3)
  refine ⟨hdim, hJJ, hcos, hnonab, hnot51, ?_, ?_, ?_⟩
  · rintro ⟨e⟩
    exact not_nonempty_jacobiJordanEquiv_J51_J52 h2 ⟨jjEquivTrans hJJ51.symm e.toJacobiJordanEquiv⟩
  · rintro ⟨e⟩
    exact not_nonempty_jacobiJordanEquiv_J51_J53 h2 ⟨jjEquivTrans hJJ51.symm e.toJacobiJordanEquiv⟩
  · rintro ⟨e⟩
    have e' := ((j50CosymplecticEquivExt ℚ).symm.trans e.symm)
    have ekQ := kerAlphaEquivOfExtension (H4.isSymplectic_symplecticForm h2) hD_sa
    have ek0 := kerAlphaEquivOfExtension (D := TrivialH4.endD2 ℚ) TrivialH4.isSymplectic_stdOmega4
      fun _ _ ↦ by simp [TrivialH4.stdOmega4_apply]; ring
    exact not_cosymplecticEquiv_trivial_vs_H4 hE0 hcos ek0 ekQ ⟨e'⟩

/-! ### 5. Theorem 5.1: Five-dimensional classification theorems -/

section ClassificationHelpers

private theorem finrank_kerAlpha_eq_four {K J : Type*} [Field K] [NonUnitalNonAssocCommRing J]
    [Module K J] [FiniteDimensional K J] {α : Dual K J} {ω : LinearMap.BilinForm K J}
    (hcos : IsCosymplectic α ω) (hdim : finrank K J = 5) :
    finrank K (KerAlpha α hcos.alpha_mul) = 4 := by
  have hα : α ≠ 0 := hcos.alpha_ne_zero
  obtain ⟨z, hz⟩ : ∃ z : J, α z ≠ 0 := by
    by_contra! h0; exact hα (LinearMap.ext h0)
  have hr : LinearMap.range α = ⊤ := Submodule.eq_top_iff'.mpr fun c ↦
    ⟨(c * (α z)⁻¹) • z, by simp [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hz]⟩
  have hkr := LinearMap.finrank_range_add_finrank_ker α
  rw [hr, finrank_top, Module.finrank_self] at hkr
  rw [KerAlpha.toLinearEquiv.finrank_eq]; omega

private theorem nondegenerate_comp_symm {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate)
    (e : V ≃ₗ[K] W) : (B.comp e.symm.toLinearMap e.symm.toLinearMap).Nondegenerate := by
  have hsep : ∀ x : W, (∀ y : W, B (e.symm x) (e.symm y) = 0) → x = 0 := fun x hx ↦ by
    have hx0 : e.symm x = 0 := hB.1 (e.symm x) fun v ↦ by
      simpa [e.symm_apply_apply] using hx (e v)
    simpa [e.apply_symm_apply] using congrArg e hx0
  refine ⟨hsep, fun x hx ↦ ?_⟩
  have hx0 : e.symm x = 0 := hB.2 (e.symm x) fun v ↦ by
    simpa [e.symm_apply_apply] using hx (e v)
  simpa [e.apply_symm_apply] using congrArg e hx0

end ClassificationHelpers

/-- **General 5-dimensional cosymplectic classification (`Theorem 5.1`, parametrized form)**:
over any field `K` of characteristic not `2` or `3`, every 5-dimensional nontrivial cosymplectic
Jacobi–Jordan algebra `(J, α, ω)` is cosymplectically isomorphic to `J52`, `J53`, `J50`, or
`CosymplecticExtension K (H4 K) (h4AdmissibleEnd 0 c)` for some `c ≠ 0`. -/
theorem classification_5d_cosymplectic_general {K J : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (h3 : (3 : K) ≠ 0) [NonUnitalNonAssocCommRing J] [Module K J] [IsScalarTower K J J]
    [SMulCommClass K J J] [IsJacobiJordan J] [FiniteDimensional K J] (hdim : finrank K J = 5)
    (hnonab : ∃ x y : J, x * y ≠ 0) {α : Dual K J} {ω : LinearMap.BilinForm K J}
    (hcos : IsCosymplectic α ω) :
    Nonempty (CosymplecticEquiv α ω (J52.stdAlpha5 K) (J52.stdOmega5 K)) ∨
      Nonempty (CosymplecticEquiv α ω (J53.stdAlpha5 K) (J53.stdOmega5 K)) ∨
      Nonempty (CosymplecticEquiv α ω (J50.stdAlpha5 K) (J50.omega50 K)) ∨
      ∃ c : K, c ≠ 0 ∧ Nonempty (CosymplecticEquiv α ω
        (CosymplecticExtension.extAlpha K (H4 K) (h4AdmissibleEnd 0 c))
        (CosymplecticExtension.extOmega (H4.symplecticForm K))) := by
  let H := KerAlpha α hcos.alpha_mul
  let ωH := KerAlpha.omegaKer hcos
  let D := KerAlpha.reebEnd hcos
  have hωH : IsSymplectic ωH := KerAlpha.isSymplectic_omegaKer hcos
  have hdimH : finrank K H = 4 := finrank_kerAlpha_eq_four hcos hdim
  have heqvJ := (equivCosymplecticExtension hcos).symm
  by_cases hnonabH : ∃ x y : H, x * y ≠ 0
  · obtain ⟨φ⟩ := JacobiJordan.exists_symplecticEquiv_H4_of_finrank_eq_four h2 h3 hdimH hnonabH hωH
    let D' : H4 K →ₗ[K] H4 K := φ.toLinearMap.comp (D.comp φ.symm.toLinearMap)
    have hD'_apply (x : H4 K) : D' x = φ (D (φ.symm x)) := rfl
    have hD' : JacobiJordan.IsAntiderivation (JacobiJordan.adjointRep K (H4 K)) D' ∧
        (∀ x : H4 K, D' (D' x) = 0) ∧
        (∀ x y : H4 K, ((1 : K) • H4.symplecticForm K) (D' x) y =
          ((1 : K) • H4.symplecticForm K) x (D' y)) := by
      refine ⟨fun x y ↦ ?_, fun x ↦ ?_, fun x y ↦ ?_⟩
      · have had := KerAlpha.reebEnd_isAntiderivation hcos (φ.symm x) (φ.symm y)
        simp only [JacobiJordan.adjointRep_apply] at had ⊢
        calc D' (x * y) = φ (D (φ.symm x * φ.symm y)) := by rw [hD'_apply, map_mul]
          _ = φ (-(φ.symm x * D (φ.symm y)) - φ.symm y * D (φ.symm x)) := by
            dsimp only [D] at had ⊢; rw [had]
          _ = -(x * D' y) - y * D' x := by
            simp only [map_sub, map_neg, map_mul, φ.apply_symm_apply, hD'_apply]
      · rw [hD'_apply, hD'_apply, φ.symm_apply_apply]
        dsimp only [D]
        rw [KerAlpha.reebEnd_sq_eq_zero h2 hcos, map_zero]
      · simp only [one_smul]
        rw [hD'_apply, hD'_apply]
        calc H4.symplecticForm K (φ (D (φ.symm x))) y
            = H4.symplecticForm K (φ (D (φ.symm x))) (φ (φ.symm y)) := by rw [φ.apply_symm_apply]
          _ = ωH (D (φ.symm x)) (φ.symm y) := φ.map_bilin _ _
          _ = ωH (φ.symm x) (D (φ.symm y)) := KerAlpha.reebEnd_selfAdjoint hcos _ _
          _ = H4.symplecticForm K (φ (φ.symm x)) (φ (D (φ.symm y))) := (φ.map_bilin _ _).symm
          _ = H4.symplecticForm K x (φ (D (φ.symm y))) := by rw [φ.apply_symm_apply]
    obtain ⟨a₂₁, a₃₁, hD'eq⟩ :=
      (h4_end_eq_h4AdmissibleEnd_iff h2 one_ne_zero D').mp hD'
    have hφD : ∀ x : H, φ (D x) = h4AdmissibleEnd a₂₁ a₃₁ (φ x) := fun x ↦ by
      have hx := LinearMap.congr_fun hD'eq (φ x)
      rw [hD'_apply, φ.symm_apply_apply] at hx
      exact hx
    by_cases ha31 : a₃₁ = 0
    · subst ha31
      by_cases ha21 : a₂₁ = 0
      · subst ha21
        refine Or.inr <| Or.inl ⟨(heqvJ.trans (cosymplecticExtensionEquiv φ hφD)).trans
          (j53CosymplecticEquivExt K).symm⟩
      · let ψ := φ.trans (h4NormalizeCase2SympEquiv a₂₁ ha21)
        have hψD : ∀ x : H, ψ (D x) = h4AdmissibleEnd 1 0 (ψ x) := fun x ↦ by
          rw [JacobiJordan.SymplecticEquiv.trans_apply, JacobiJordan.SymplecticEquiv.trans_apply,
            hφD x, h4NormalizeCase2SympEquiv_intertwines]
        exact Or.inl ⟨(heqvJ.trans (cosymplecticExtensionEquiv ψ hψD)).trans
          (j52CosymplecticEquivExt K).symm⟩
    · let ψ := φ.trans (h4EliminateA21Equiv a₂₁ a₃₁ ha31)
      have hψD : ∀ x : H, ψ (D x) = h4AdmissibleEnd 0 a₃₁ (ψ x) := fun x ↦ by
        rw [JacobiJordan.SymplecticEquiv.trans_apply, JacobiJordan.SymplecticEquiv.trans_apply,
          hφD x, h4EliminateA21Equiv_intertwines]
      exact Or.inr <| Or.inr <| Or.inr ⟨a₃₁, ha31, ⟨heqvJ.trans (cosymplecticExtensionEquiv ψ hψD)⟩⟩
  · have habel : ∀ x y : H, x * y = 0 := by push Not at hnonabH; exact hnonabH
    let ψ₀ : H ≃ₗ[K] TrivialH4 K :=
      LinearEquiv.ofFinrankEq H (TrivialH4 K) (by rw [hdimH, TrivialH4.finrank_eq_four])
    let ψ_fin : H ≃ₗ[K] (Fin 4 → K) := ψ₀.trans (TrivialH4.toLinearEquiv K)
    let D_fin : (Fin 4 → K) →ₗ[K] (Fin 4 → K) := ψ_fin.conj D
    have hD_fin_sq : D_fin.comp D_fin = 0 := LinearMap.ext fun v ↦ by
      change D_fin (D_fin v) = 0
      simp only [D_fin, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        ψ_fin.symm_apply_apply]
      dsimp only [D]
      rw [KerAlpha.reebEnd_sq_eq_zero h2 hcos, map_zero]
    obtain ⟨T, hT⟩ := exists_changeOfBasis_D0_D1_D2 D_fin hD_fin_sq
    let ψ : H ≃ₗ[K] TrivialH4 K := (ψ_fin.trans T).trans (TrivialH4.toLinearEquiv K).symm
    have hψ_conj : ∀ x : H, ψ (D x) =
        (TrivialH4.toLinearEquiv K).symm ((T.conj D_fin) ((TrivialH4.toLinearEquiv K) (ψ x))) :=
      fun x ↦ by
        simp [ψ, D_fin, LinearEquiv.conj_apply]
    let ωT : LinearMap.BilinForm K (TrivialH4 K) := ωH.comp ψ.symm.toLinearMap ψ.symm.toLinearMap
    have hωT_alt : ωT.IsAlt := fun u ↦ hωH.isAlt (ψ.symm u)
    have hωT_nd : ωT.Nondegenerate := nondegenerate_comp_symm hωH.nondegenerate ψ
    rcases hT with h0 | h1 | h2_eq
    · exfalso
      have hD0 : ∀ x : H, KerAlpha.reebEnd hcos x = 0 := fun x ↦ ψ.injective <| by
        change ψ (D x) = ψ 0
        rw [hψ_conj x, h0, trivialD0_apply, map_zero, map_zero]
      obtain ⟨x, y, hxy⟩ := hnonab
      apply hxy
      have hm : heqvJ x * heqvJ y = 0 := CosymplecticExtension.ext <| Prod.ext (by simp) <| by
        simp [CosymplecticExtension.toProd_mul, habel, hD0]
      exact EquivLike.injective heqvJ (by rw [map_mul, hm, map_zero])
    · exfalso
      refine trivialD1_no_symplectic_selfAdjoint h2 ωT hωT_alt hωT_nd fun u v ↦ ?_
      have hDu : ψ (D (ψ.symm u)) = TrivialH4.endD1 K u := by
        rw [hψ_conj (ψ.symm u), h1, ψ.apply_symm_apply, ← TrivialH4.endD1_apply]
      have hDv : ψ (D (ψ.symm v)) = TrivialH4.endD1 K v := by
        rw [hψ_conj (ψ.symm v), h1, ψ.apply_symm_apply, ← TrivialH4.endD1_apply]
      calc ωT (TrivialH4.endD1 K u) v
          = ωH (ψ.symm (ψ (D (ψ.symm u)))) (ψ.symm v) := by rw [← hDu]; rfl
        _ = ωH (D (ψ.symm u)) (ψ.symm v) := by rw [ψ.symm_apply_apply]
        _ = ωH (ψ.symm u) (D (ψ.symm v)) := KerAlpha.reebEnd_selfAdjoint hcos _ _
        _ = ωH (ψ.symm u) (ψ.symm (ψ (D (ψ.symm v)))) := by rw [ψ.symm_apply_apply]
        _ = ωT u (TrivialH4.endD1 K v) := by rw [← hDv]; rfl
    · have hself : ∀ u v : TrivialH4 K, ωT (TrivialH4.endD2 K u) v = ωT u (TrivialH4.endD2 K v) :=
        fun u v ↦ by
          have hDu : ψ (D (ψ.symm u)) = TrivialH4.endD2 K u := by
            rw [hψ_conj (ψ.symm u), h2_eq, ψ.apply_symm_apply, ← TrivialH4.endD2_apply]
          have hDv : ψ (D (ψ.symm v)) = TrivialH4.endD2 K v := by
            rw [hψ_conj (ψ.symm v), h2_eq, ψ.apply_symm_apply, ← TrivialH4.endD2_apply]
          calc ωT (TrivialH4.endD2 K u) v
              = ωH (ψ.symm (ψ (D (ψ.symm u)))) (ψ.symm v) := by rw [← hDu]; rfl
            _ = ωH (D (ψ.symm u)) (ψ.symm v) := by rw [ψ.symm_apply_apply]
            _ = ωH (ψ.symm u) (D (ψ.symm v)) := KerAlpha.reebEnd_selfAdjoint hcos _ _
            _ = ωH (ψ.symm u) (ψ.symm (ψ (D (ψ.symm v)))) := by rw [ψ.symm_apply_apply]
            _ = ωT u (TrivialH4.endD2 K v) := by rw [← hDv]; rfl
      obtain ⟨eqv, heqvD⟩ := trivialD2_normalize h2 hωT_alt hωT_nd hself
      let ψSymp : SymplecticEquiv ωH ωT :=
        { toLinearEquiv := ψ
          map_mul' := fun x y ↦ by
            change ψ (x * y) = ψ x * ψ y; rw [habel x y, TrivialH4.mul_eq_zero, map_zero]
          map_bilin' := fun x y ↦ by simp [ωT, ψ.symm_apply_apply] }
      let φ : SymplecticEquiv ωH (TrivialH4.stdOmega4 K) := ψSymp.trans eqv.symm
      have hφD : ∀ x : H, φ (D x) = TrivialH4.endD2 K (φ x) := fun x ↦ by
        have hDx : ψ (D x) = TrivialH4.endD2 K (ψ x) := by
          rw [hψ_conj x, h2_eq, ← TrivialH4.endD2_apply]
        have heq := congrArg eqv.symm (heqvD (eqv.symm (ψ x))).symm
        rw [eqv.symm_apply_apply, eqv.apply_symm_apply] at heq
        change eqv.symm (ψ (D x)) = TrivialH4.endD2 K (eqv.symm (ψ x))
        rw [hDx]
        exact heq
      exact Or.inr <| Or.inr <| Or.inl ⟨(heqvJ.trans (cosymplecticExtensionEquiv φ hφD)).trans
        (j50CosymplecticEquivExt K).symm⟩

/-- **Jacobi–Jordan classification (`Theorem 5.1`)**: over any field `K` of characteristic not `2`
or `3`, every 5-dimensional nontrivial cosymplectic Jacobi–Jordan algebra is isomorphic as a
Jacobi–Jordan algebra to `J51 K`, `J52 K`, or `J53 K`. -/
theorem classification_5d_jacobiJordan {K J : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    [NonUnitalNonAssocCommRing J] [Module K J] [IsScalarTower K J J] [SMulCommClass K J J]
    [IsJacobiJordan J] [FiniteDimensional K J] (hdim : finrank K J = 5)
    (hnonab : ∃ x y : J, x * y ≠ 0) {α : Dual K J} {ω : LinearMap.BilinForm K J}
    (hcos : IsCosymplectic α ω) :
    Nonempty (JacobiJordanEquiv K J (J51 K)) ∨
      Nonempty (JacobiJordanEquiv K J (J52 K)) ∨
      Nonempty (JacobiJordanEquiv K J (J53 K)) := by
  rcases classification_5d_cosymplectic_general h2 h3 hdim hnonab hcos with
    h | h | h | ⟨c, hc, h⟩
  · obtain ⟨e⟩ := h; exact Or.inr <| Or.inl ⟨e.toJacobiJordanEquiv⟩
  · obtain ⟨e⟩ := h; exact Or.inr <| Or.inr ⟨e.toJacobiJordanEquiv⟩
  · obtain ⟨e⟩ := h; exact Or.inr <| Or.inl ⟨jjEquivTrans e.toJacobiJordanEquiv (j50EquivJ52 h2)⟩
  · obtain ⟨e⟩ := h
    exact Or.inl ⟨jjEquivTrans e.toJacobiJordanEquiv (cosymplecticExtH4_jjEquiv_J51 0 c hc)⟩

/-- **Cosymplectic classification (`Theorem 5.1`, fields with cube roots)**: over any field `K` of
characteristic not `2` or `3` in which every element has a cube root, every 5-dimensional
nontrivial cosymplectic Jacobi–Jordan algebra is cosymplectically isomorphic to exactly one of
`J51`, `J52`, `J53`, or `J50`. -/
theorem classification_5d_cosymplectic_of_hasCubeRoot {K J : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (h3 : (3 : K) ≠ 0) (hcbrt : ∀ c : K, ∃ r : K, r ^ 3 = c)
    [NonUnitalNonAssocCommRing J] [Module K J] [IsScalarTower K J J] [SMulCommClass K J J]
    [IsJacobiJordan J] [FiniteDimensional K J] (hdim : finrank K J = 5)
    (hnonab : ∃ x y : J, x * y ≠ 0) {α : Dual K J} {ω : LinearMap.BilinForm K J}
    (hcos : IsCosymplectic α ω) :
    Nonempty (CosymplecticEquiv α ω (J51.stdAlpha5 K) (J51.stdOmega5 K)) ∨
      Nonempty (CosymplecticEquiv α ω (J52.stdAlpha5 K) (J52.stdOmega5 K)) ∨
      Nonempty (CosymplecticEquiv α ω (J53.stdAlpha5 K) (J53.stdOmega5 K)) ∨
      Nonempty (CosymplecticEquiv α ω (J50.stdAlpha5 K) (J50.omega50 K)) := by
  rcases classification_5d_cosymplectic_general h2 h3 hdim hnonab hcos with
    h | h | h | ⟨c, hc, h⟩
  · obtain ⟨e⟩ := h; exact Or.inr <| Or.inl ⟨e⟩
  · obtain ⟨e⟩ := h; exact Or.inr <| Or.inr <| Or.inl ⟨e⟩
  · obtain ⟨e⟩ := h; exact Or.inr <| Or.inr <| Or.inr ⟨e⟩
  · obtain ⟨e⟩ := h
    obtain ⟨r, hr⟩ := hcbrt c
    let φ := h4NormalizeCase1SympEquiv 0 c r hc hr
    have hφD : ∀ x : H4 K, φ (h4AdmissibleEnd 0 c x) = h4AdmissibleEnd 0 1 (φ x) :=
      h4NormalizeCase1SympEquiv_intertwines 0 c r hc hr
    exact Or.inl ⟨(e.trans (cosymplecticExtensionEquiv φ hφD)).trans
      (j51CosymplecticEquivExt K).symm⟩

/-- **Real cosymplectic classification (`Theorem 5.1` over `ℝ`)**: every 5-dimensional nontrivial
real cosymplectic Jacobi–Jordan algebra is cosymplectically isomorphic to `J51`, `J52`, `J53`, or
`J50`. -/
theorem classification_5d_cosymplectic_real {J : Type*} [NonUnitalNonAssocCommRing J] [Module ℝ J]
    [IsScalarTower ℝ J J] [SMulCommClass ℝ J J] [IsJacobiJordan J] [FiniteDimensional ℝ J]
    (hdim : finrank ℝ J = 5) (hnonab : ∃ x y : J, x * y ≠ 0) {α : Dual ℝ J}
    {ω : LinearMap.BilinForm ℝ J} (hcos : IsCosymplectic α ω) :
    Nonempty (CosymplecticEquiv α ω (J51.stdAlpha5 ℝ) (J51.stdOmega5 ℝ)) ∨
      Nonempty (CosymplecticEquiv α ω (J52.stdAlpha5 ℝ) (J52.stdOmega5 ℝ)) ∨
      Nonempty (CosymplecticEquiv α ω (J53.stdAlpha5 ℝ) (J53.stdOmega5 ℝ)) ∨
      Nonempty (CosymplecticEquiv α ω (J50.stdAlpha5 ℝ) (J50.omega50 ℝ)) :=
  classification_5d_cosymplectic_of_hasCubeRoot (by norm_num) (by norm_num)
    (fun c ↦ ⟨Real.signedCbrt c, Real.signedCbrt_pow_three c⟩) hdim hnonab hcos

end Papers.arxiv_2405_15785
