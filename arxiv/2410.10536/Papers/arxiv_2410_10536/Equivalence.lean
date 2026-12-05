module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhikhareva Ekaterina Sergeevna,
   "Three-dimensional Lie algebras admitting regular semisimple algebraic Nijenhuis operators",
   arXiv:2410.10536, https://arxiv.org/abs/2410.10536v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10536.Defs
public import Papers.arxiv_2410_10536.ThreeDimAlgebras
public import Papers.arxiv_2410_10536.QuadraticCriterion

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Equivalence of Regular Semisimple Algebraic Nijenhuis Operators

Formalizes Section 6 ("Remark on equivalence of algebraic Nijenhuis operators") of:

* Zhikhareva Ekaterina Sergeevna,
  *Three-dimensional Lie algebras admitting regular semisimple algebraic Nijenhuis operators*,
  `arXiv:2410.10536` (2024).

Two Nijenhuis eigenbases `b₁, b₂` are equivalent (`AutRescaleEquiv`) if `b₂ i = μ i • Φ (b₁ i)`
for a Lie algebra automorphism `Φ` and nonzero scalars `μ i`; two regular semisimple algebraic
Nijenhuis operators `T₁, T₂` are equivalent (`NijenhuisOpEquiv`) if they admit
`AutRescaleEquiv`-equivalent eigenbases.

We formalize all three results of Section 6:
1. **Abelian Lie algebras**: all bases are Nijenhuis eigenbases and any two bases (hence any two
   regular semisimple algebraic Nijenhuis operators) are equivalent.
2. **$\mathfrak{sl}(2)$** (real $\mathfrak{a}_{3,4} \simeq \mathfrak{sl}(2, \mathbb{R})$,
   complex $\mathfrak{b}_{3,3} \simeq \mathfrak{sl}(2, \mathbb{C})$, and the general model
   `Bianchi3 K (matSL2 K)` over any field `K`): in any Nijenhuis eigenbasis `(b 0, b 1, b 2)`,
   the Lie brackets take the universal form
   `⁅b 0, b 1⁆ = B • b 0 + A • b 1`,
   `⁅b 1, b 2⁆ = C • b 1 + B • b 2`,
   `⁅b 2, b 0⁆ = A • b 2 + C • b 0`
   with `A, B, C` all nonzero; rescaling by `(A'/A, B'/B, C'/C)` realizes any nonzero triple
   `(A', B', C')`, so all Nijenhuis eigenbases and all regular semisimple algebraic Nijenhuis
   operators on $\mathfrak{sl}(2)$ form a single equivalence class.
3. **Type V Lie algebras** ($\mathfrak{a}_{3,5}$ over `ℝ` and $\mathfrak{b}_{3,4}$ over `ℂ`):
   every basis is a Nijenhuis eigenbasis, yet the derived ideal `[L, L]` is proper and preserved
   by every Lie automorphism, so contrasting `stdBasis = ![η₁, η₂, η₃]` against
   `typeVNonStdBasis = ![η₁, η₁ + η₂, η₁ + η₃]` yields inequivalent Nijenhuis eigenbases and
   inequivalent regular semisimple algebraic Nijenhuis operators.

## Main declarations

* `Papers.arxiv_2410_10536.autRescaleEquiv_of_isLieAbelian`,
  `Papers.arxiv_2410_10536.nijenhuisOpEquiv_of_isLieAbelian`,
  `Papers.arxiv_2410_10536.autRescaleEquiv_a31`,
  `Papers.arxiv_2410_10536.nijenhuisOpEquiv_a31`,
  `Papers.arxiv_2410_10536.autRescaleEquiv_b31`,
  `Papers.arxiv_2410_10536.nijenhuisOpEquiv_b31`.
* `Papers.arxiv_2410_10536.sl2_nijenhuisEigenbasis_bracket_form`,
  `Papers.arxiv_2410_10536.sl2_bracket_form_rescale`,
  `Papers.arxiv_2410_10536.autRescaleEquiv_of_isNijenhuisEigenbasis_sl2Model`,
  `Papers.arxiv_2410_10536.nijenhuisOpEquiv_sl2Model`,
  `Papers.arxiv_2410_10536.autRescaleEquiv_a34`,
  `Papers.arxiv_2410_10536.nijenhuisOpEquiv_a34`,
  `Papers.arxiv_2410_10536.autRescaleEquiv_sl2_real`,
  `Papers.arxiv_2410_10536.nijenhuisOpEquiv_sl2_real`,
  `Papers.arxiv_2410_10536.autRescaleEquiv_b33`,
  `Papers.arxiv_2410_10536.nijenhuisOpEquiv_b33`,
  `Papers.arxiv_2410_10536.autRescaleEquiv_sl2_complex`,
  `Papers.arxiv_2410_10536.nijenhuisOpEquiv_sl2_complex`.
* `Papers.arxiv_2410_10536.isNijenhuisEigenbasis_of_typeV`,
  `Papers.arxiv_2410_10536.mem_derivedIdeal_typeV_iff`,
  `Papers.arxiv_2410_10536.exists_not_autRescaleEquiv_a35`,
  `Papers.arxiv_2410_10536.exists_not_nijenhuisOpEquiv_a35`,
  `Papers.arxiv_2410_10536.exists_not_autRescaleEquiv_b34`,
  `Papers.arxiv_2410_10536.exists_not_nijenhuisOpEquiv_b34`.

## Source correspondence

* Section 6, item 1 (`main.tex:404`): `autRescaleEquiv_of_isLieAbelian`,
  `nijenhuisOpEquiv_of_isLieAbelian`, `autRescaleEquiv_a31`, `nijenhuisOpEquiv_a31`,
  `autRescaleEquiv_b31`, `nijenhuisOpEquiv_b31`.
* Section 6, item 2 (`main.tex:406-416`): `sl2_nijenhuisEigenbasis_bracket_form`,
  `sl2_bracket_form_rescale`, `autRescaleEquiv_of_isNijenhuisEigenbasis_sl2Model`,
  `nijenhuisOpEquiv_sl2Model`, and specializations to `A34`, `sl (Fin 2) ℝ`, `B33`,
  `sl (Fin 2) ℂ`.
* Section 6, item 3 (`main.tex:417-421`): `isNijenhuisEigenbasis_of_typeV`,
  `mem_derivedIdeal_typeV_iff`, `derivedIdeal_typeV_ne_top`,
  `exists_not_autRescaleEquiv_a35`, `exists_not_nijenhuisOpEquiv_a35`,
  `exists_not_autRescaleEquiv_b34`, `exists_not_nijenhuisOpEquiv_b34`.

## Formalization Notes

None in Section 6.
-/

public section

namespace Papers.arxiv_2410_10536

open Matrix
open scoped Matrix

/-! ### 1. General Transport Lemmas for Equivalence Relations -/

section Transport

variable {K L L' : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
  [LieRing L'] [LieAlgebra K L']

/-- Transport of `AutRescaleEquiv` along a Lie algebra isomorphism. -/
theorem autRescaleEquiv_map (e : L ≃ₗ⁅K⁆ L') {n : ℕ} (b₁ b₂ : Module.Basis (Fin n) K L) :
    AutRescaleEquiv (b₁.map e.toLinearEquiv) (b₂.map e.toLinearEquiv) ↔
      AutRescaleEquiv b₁ b₂ := by
  simp only [autRescaleEquiv_def, Module.Basis.map_apply, LieEquiv.coe_toLinearEquiv]
  constructor
  · rintro ⟨Φ', μ, h⟩
    refine ⟨(e.trans Φ').trans e.symm, μ, fun i ↦ ?_⟩
    have hi := congrArg e.symm (h i)
    simpa [map_smul, LieEquiv.trans_apply] using hi
  · rintro ⟨Φ, μ, h⟩
    refine ⟨(e.symm.trans Φ).trans e, μ, fun i ↦ ?_⟩
    have hi := congrArg e (h i)
    simpa [map_smul, LieEquiv.trans_apply] using hi

/-- Transport of `AutRescaleEquiv` under reindexing both bases by the same equivalence. -/
theorem autRescaleEquiv_reindex {n m : ℕ} (σ : Fin n ≃ Fin m)
    (b₁ b₂ : Module.Basis (Fin n) K L) :
    AutRescaleEquiv (b₁.reindex σ) (b₂.reindex σ) ↔ AutRescaleEquiv b₁ b₂ := by
  simp only [autRescaleEquiv_def, Module.Basis.reindex_apply]
  constructor
  · rintro ⟨Φ, μ, h⟩
    refine ⟨Φ, fun i ↦ μ (σ i), fun i ↦ ?_⟩
    simpa using h (σ i)
  · rintro ⟨Φ, μ, h⟩
    refine ⟨Φ, fun j ↦ μ (σ.symm j), fun j ↦ h (σ.symm j)⟩

end Transport

/-! ### 2. Section 6, Item 1: Abelian Lie Algebras -/

section AbelianEquivalence

variable {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]

/-- Any two ordered bases of an abelian Lie algebra are automorphism-rescaling equivalent. -/
theorem autRescaleEquiv_of_isLieAbelian [IsLieAbelian L] {n : ℕ}
    (b₁ b₂ : Module.Basis (Fin n) K L) : AutRescaleEquiv b₁ b₂ := by
  rw [autRescaleEquiv_def]
  let Φ : L ≃ₗ⁅K⁆ L :=
    { __ := b₁.equiv b₂ (Equiv.refl (Fin n))
      map_lie' := fun {x y} ↦ by simp [trivial_lie_zero] }
  refine ⟨Φ, fun _ ↦ 1, fun i ↦ ?_⟩
  change b₂ i = (1 : K) • (b₁.equiv b₂ (Equiv.refl (Fin n))) (b₁ i)
  simp

/-- Any two regular semisimple algebraic Nijenhuis operators on an abelian Lie algebra are
equivalent. -/
theorem nijenhuisOpEquiv_of_isLieAbelian [IsLieAbelian L] {T₁ T₂ : Module.End K L}
    (hT₁ : IsRegularSemisimple (K := K) T₁) (hT₂ : IsRegularSemisimple (K := K) T₂) :
    NijenhuisOpEquiv (K := K) T₁ T₂ := by
  rw [isRegularSemisimple_iff] at hT₁ hT₂
  rw [nijenhuisOpEquiv_def]
  obtain ⟨b₁, lam₁, hinj₁, heig₁⟩ := hT₁
  obtain ⟨b₂, lam₂, hinj₂, heig₂⟩ := hT₂
  exact ⟨b₁, b₂, lam₁, lam₂, hinj₁, heig₁, hinj₂, heig₂, autRescaleEquiv_of_isLieAbelian b₁ b₂⟩

/-- All ordered bases of the real abelian Lie algebra $\mathfrak{a}_{3,1}$ are equivalent. -/
theorem autRescaleEquiv_a31 (b₁ b₂ : Module.Basis (Fin 3) ℝ A31) : AutRescaleEquiv b₁ b₂ :=
  autRescaleEquiv_of_isLieAbelian b₁ b₂

/-- All regular semisimple algebraic Nijenhuis operators on $\mathfrak{a}_{3,1}$ are equivalent. -/
theorem nijenhuisOpEquiv_a31 {T₁ T₂ : Module.End ℝ A31}
    (hT₁ : IsRegularSemisimple (K := ℝ) T₁) (hT₂ : IsRegularSemisimple (K := ℝ) T₂) :
    NijenhuisOpEquiv (K := ℝ) T₁ T₂ :=
  nijenhuisOpEquiv_of_isLieAbelian hT₁ hT₂

/-- All ordered bases of the complex abelian Lie algebra $\mathfrak{b}_{3,1}$ are equivalent. -/
theorem autRescaleEquiv_b31 (b₁ b₂ : Module.Basis (Fin 3) ℂ B31) : AutRescaleEquiv b₁ b₂ :=
  autRescaleEquiv_of_isLieAbelian b₁ b₂

/-- All regular semisimple algebraic Nijenhuis operators on $\mathfrak{b}_{3,1}$ are equivalent. -/
theorem nijenhuisOpEquiv_b31 {T₁ T₂ : Module.End ℂ B31}
    (hT₁ : IsRegularSemisimple (K := ℂ) T₁) (hT₂ : IsRegularSemisimple (K := ℂ) T₂) :
    NijenhuisOpEquiv (K := ℂ) T₁ T₂ :=
  nijenhuisOpEquiv_of_isLieAbelian hT₁ hT₂

end AbelianEquivalence

/-! ### 3. Section 6, Item 2: Universal Bracket Form and Uniqueness on $\mathfrak{sl}(2)$ -/

section SL2Equivalence

/-- Helper: trace of the matrix of an endomorphism is independent of the choice of finite basis. -/
private theorem trace_toMatrix_eq {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    {n : ℕ} (b₁ b₂ : Module.Basis (Fin n) K V) (f : Module.End K V) :
    Matrix.trace (LinearMap.toMatrix b₁ b₁ f) = Matrix.trace (LinearMap.toMatrix b₂ b₂ f) := by
  let P := LinearMap.toMatrix b₁ b₂ (LinearMap.id : Module.End K V)
  let Q := LinearMap.toMatrix b₂ b₁ (LinearMap.id : Module.End K V)
  have hPQ : P * Q = 1 := by
    change LinearMap.toMatrix b₁ b₂ LinearMap.id * LinearMap.toMatrix b₂ b₁ LinearMap.id = 1
    rw [← LinearMap.toMatrix_comp b₂ b₁ b₂ LinearMap.id LinearMap.id, LinearMap.comp_id,
      LinearMap.toMatrix_id]
  have hconj : LinearMap.toMatrix b₁ b₁ f = Q * LinearMap.toMatrix b₂ b₂ f * P := by
    change LinearMap.toMatrix b₁ b₁ f =
      LinearMap.toMatrix b₂ b₁ LinearMap.id * LinearMap.toMatrix b₂ b₂ f *
        LinearMap.toMatrix b₁ b₂ LinearMap.id
    rw [← LinearMap.toMatrix_comp b₂ b₂ b₁ LinearMap.id f, LinearMap.id_comp,
      ← LinearMap.toMatrix_comp b₁ b₂ b₁ f LinearMap.id, LinearMap.comp_id]
  rw [hconj, Matrix.trace_mul_cycle, hPQ, Matrix.one_mul]

/-- In `Bianchi3 K (matSL2 K)`, the adjoint endomorphism `ad x` has trace zero in any basis. -/
private theorem trace_ad_matSL2_eq_zero {K : Type*} [CommRing K]
    (b : Module.Basis (Fin 3) K (Bianchi3 K (matSL2 K) (isJacobiMatrix_matSL2 K)))
    (x : Bianchi3 K (matSL2 K) (isJacobiMatrix_matSL2 K)) :
    ∑ i : Fin 3, b.repr ⁅x, b i⁆ i = 0 := by
  let e := Bianchi3.stdBasis (K := K) (S := matSL2 K) (hS := isJacobiMatrix_matSL2 K)
  let f : Module.End K (Bianchi3 K (matSL2 K) (isJacobiMatrix_matSL2 K)) :=
    LieAlgebra.ad K (Bianchi3 K (matSL2 K) (isJacobiMatrix_matSL2 K)) x
  have htr : Matrix.trace (LinearMap.toMatrix b b f) =
      Matrix.trace (LinearMap.toMatrix e e f) :=
    trace_toMatrix_eq b e f
  have htr_e : Matrix.trace (LinearMap.toMatrix e e f) = 0 := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, LinearMap.toMatrix_apply, f,
      LieAlgebra.ad_apply]
    simp [e, Bianchi3.val_bracket, cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [htr_e] at htr
  simpa only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, f,
    LieAlgebra.ad_apply] using htr

/-- **Universal bracket form for $\mathfrak{sl}(2)$**:
In any Nijenhuis eigenbasis `b` of `Bianchi3 K (matSL2 K)` over any field `K`, there exist nonzero
constants `A, B, C : K` such that
`⁅b 0, b 1⁆ = B • b 0 + A • b 1`,
`⁅b 1, b 2⁆ = C • b 1 + B • b 2`, and
`⁅b 2, b 0⁆ = A • b 2 + C • b 0`. -/
theorem sl2_nijenhuisEigenbasis_bracket_form {K : Type*} [Field K]
    (b : Module.Basis (Fin 3) K (Bianchi3 K (matSL2 K) (isJacobiMatrix_matSL2 K)))
    (hb : IsNijenhuisEigenbasis b) :
    ∃ A B C : K, A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧
      ⁅b 0, b 1⁆ = B • b 0 + A • b 1 ∧
      ⁅b 1, b 2⁆ = C • b 1 + B • b 2 ∧
      ⁅b 2, b 0⁆ = A • b 2 + C • b 0 := by
  have hcoeff := (isNijenhuisEigenbasis_iff_exists_coeffs b).mp hb
  obtain ⟨b01, a01, h01⟩ := hcoeff 0 1
  obtain ⟨c12, b12, h12⟩ := hcoeff 1 2
  obtain ⟨a20, c20, h20⟩ := hcoeff 2 0
  have htr0 := trace_ad_matSL2_eq_zero b (b 0)
  have htr1 := trace_ad_matSL2_eq_zero b (b 1)
  have htr2 := trace_ad_matSL2_eq_zero b (b 2)
  have h02 : ⁅b 0, b 2⁆ = -(a20 • b 2 + c20 • b 0) := by
    rw [← lie_skew, h20]
  have h10 : ⁅b 1, b 0⁆ = -(b01 • b 0 + a01 • b 1) := by
    rw [← lie_skew, h01]
  have h21 : ⁅b 2, b 1⁆ = -(c12 • b 1 + b12 • b 2) := by
    rw [← lie_skew, h12]
  have ha_eq : a20 = a01 := by
    rw [Fin.sum_univ_three, lie_self, h01, h02] at htr0
    simp only [map_zero, Finsupp.zero_apply, map_add, map_neg, map_smul, Finsupp.coe_add,
      Finsupp.coe_neg, Finsupp.coe_smul, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      Module.Basis.repr_self, Finsupp.single_apply] at htr0
    norm_num at htr0
    linear_combination -htr0
  have hb_eq : b12 = b01 := by
    rw [Fin.sum_univ_three, h10, lie_self, h12] at htr1
    simp only [map_zero, Finsupp.zero_apply, map_add, map_neg, map_smul, Finsupp.coe_add,
      Finsupp.coe_neg, Finsupp.coe_smul, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      Module.Basis.repr_self, Finsupp.single_apply] at htr1
    norm_num at htr1
    linear_combination htr1
  have hc_eq : c20 = c12 := by
    rw [Fin.sum_univ_three, h20, h21, lie_self] at htr2
    simp only [map_zero, Finsupp.zero_apply, map_add, map_neg, map_smul, Finsupp.coe_add,
      Finsupp.coe_neg, Finsupp.coe_smul, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      Module.Basis.repr_self, Finsupp.single_apply] at htr2
    norm_num at htr2
    linear_combination htr2
  rw [ha_eq, hc_eq] at h20
  rw [hb_eq] at h12
  let M : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i ↦ (b i).val
  let Cmat : Matrix (Fin 3) (Fin 3) K := !![0, c12, b01; c12, 0, a01; b01, a01, 0]
  let W : Matrix (Fin 3) (Fin 3) K := Matrix.of ![⁅b 1, b 2⁆.val, ⁅b 2, b 0⁆.val, ⁅b 0, b 1⁆.val]
  have hW_left : W = Cmat * M := by
    ext i j
    fin_cases i
    · change ⁅b 1, b 2⁆.val j = (Cmat * M) 0 j
      rw [h12]
      simp [Cmat, M, Matrix.mul_apply, Fin.sum_univ_three]
    · change ⁅b 2, b 0⁆.val j = (Cmat * M) 1 j
      rw [h20]
      simp [Cmat, M, Matrix.mul_apply, Fin.sum_univ_three]
      ring
    · change ⁅b 0, b 1⁆.val j = (Cmat * M) 2 j
      rw [h01]
      simp [Cmat, M, Matrix.mul_apply, Fin.sum_univ_three]
  have hW_right : W = Matrix.of (dualTriple (fun i ↦ (b i).val)) * matSL2 K := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [W, dualTriple_zero, dualTriple_one, dualTriple_two, Bianchi3.val_bracket,
        Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hdet_C : Matrix.det Cmat = 2 * a01 * b01 * c12 := by
    rw [Matrix.det_fin_three]
    simp [Cmat]
    ring
  have hdet_SL2 : Matrix.det (matSL2 K) = -1 := by
    rw [Matrix.det_fin_three]
    simp
  have hdet_eq : 2 * a01 * b01 * c12 * Matrix.det M = -(Matrix.det M) ^ 2 := by
    have h1 := congrArg Matrix.det hW_left
    have h2 := congrArg Matrix.det hW_right
    rw [Matrix.det_mul, hdet_C] at h1
    rw [Matrix.det_mul, det_dualTriple, hdet_SL2] at h2
    have h3 := h1.symm.trans h2
    linear_combination h3
  have hdet_M_ne : Matrix.det M ≠ 0 := by
    rw [← linearIndependent_fin3_iff_det_ne_zero (fun i ↦ (b i).val)]
    have hcomp := b.linearIndependent.map'
      (Bianchi3.equivFun (S := matSL2 K) (hS := isJacobiMatrix_matSL2 K)).toLinearMap
      (LinearEquiv.ker (Bianchi3.equivFun (S := matSL2 K) (hS := isJacobiMatrix_matSL2 K)))
    have heq :
        (⇑(Bianchi3.equivFun (S := matSL2 K) (hS := isJacobiMatrix_matSL2 K)).toLinearMap ∘ ⇑b) =
          fun i ↦ (b i).val :=
      funext fun i ↦ Bianchi3.equivFun_apply (b i)
    rwa [heq] at hcomp
  have hprod_ne : 2 * a01 * b01 * c12 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hdet_eq
    have hsq : Matrix.det M ^ 2 = 0 := by linear_combination hdet_eq
    exact hdet_M_ne (sq_eq_zero_iff.mp hsq)
  have ha_ne : a01 ≠ 0 := fun h0 ↦ hprod_ne (by simp [h0])
  have hb_ne : b01 ≠ 0 := fun h0 ↦ hprod_ne (by simp [h0])
  have hc_ne : c12 ≠ 0 := fun h0 ↦ hprod_ne (by simp [h0])
  exact ⟨a01, b01, c12, ha_ne, hb_ne, hc_ne, h01, h12, h20⟩

/-- Transport of the $\mathfrak{sl}(2)$ universal bracket form along any Lie isomorphism
`e : L ≃ₗ⁅K⁆ Bianchi3 K (matSL2 K)`. -/
theorem sl2_nijenhuisEigenbasis_bracket_form_of_equiv {K L : Type*} [Field K]
    [LieRing L] [LieAlgebra K L]
    (e : L ≃ₗ⁅K⁆ Bianchi3 K (matSL2 K) (isJacobiMatrix_matSL2 K))
    (b : Module.Basis (Fin 3) K L) (hb : IsNijenhuisEigenbasis b) :
    ∃ A B C : K, A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧
      ⁅b 0, b 1⁆ = B • b 0 + A • b 1 ∧
      ⁅b 1, b 2⁆ = C • b 1 + B • b 2 ∧
      ⁅b 2, b 0⁆ = A • b 2 + C • b 0 := by
  have hb' : IsNijenhuisEigenbasis (b.map e.toLinearEquiv) :=
    (isNijenhuisEigenbasis_map e b).mpr hb
  obtain ⟨A, B, C, hA, hB, hC, h01, h12, h20⟩ :=
    sl2_nijenhuisEigenbasis_bracket_form (b.map e.toLinearEquiv) hb'
  refine ⟨A, B, C, hA, hB, hC, ?_, ?_, ?_⟩
  · apply e.injective
    simpa [Module.Basis.map_apply, LieEquiv.coe_toLinearEquiv, LieEquiv.map_lie, map_add,
      map_smul] using h01
  · apply e.injective
    simpa [Module.Basis.map_apply, LieEquiv.coe_toLinearEquiv, LieEquiv.map_lie, map_add,
      map_smul] using h12
  · apply e.injective
    simpa [Module.Basis.map_apply, LieEquiv.coe_toLinearEquiv, LieEquiv.map_lie, map_add,
      map_smul] using h20

/-- **Rescaling of $\mathfrak{sl}(2)$ Nijenhuis eigenbases**:
Multiplying a basis `(b 0, b 1, b 2)` with bracket constants `(A, B, C)` by
`(A'/A, B'/B, C'/C)` produces a basis with arbitrary nonzero bracket constants `(A', B', C')`. -/
theorem sl2_bracket_form_rescale {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (b : Module.Basis (Fin 3) K L) {A B C A' B' C' : K}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (hA' : A' ≠ 0) (hB' : B' ≠ 0) (hC' : C' ≠ 0)
    (h01 : ⁅b 0, b 1⁆ = B • b 0 + A • b 1)
    (h12 : ⁅b 1, b 2⁆ = C • b 1 + B • b 2)
    (h20 : ⁅b 2, b 0⁆ = A • b 2 + C • b 0) :
    let c : Fin 3 → Kˣ :=
      ![Units.mk0 (A' / A) (div_ne_zero hA' hA),
        Units.mk0 (B' / B) (div_ne_zero hB' hB),
        Units.mk0 (C' / C) (div_ne_zero hC' hC)]
    let b' := b.unitsSMul c
    ⁅b' 0, b' 1⁆ = B' • b' 0 + A' • b' 1 ∧
    ⁅b' 1, b' 2⁆ = C' • b' 1 + B' • b' 2 ∧
    ⁅b' 2, b' 0⁆ = A' • b' 2 + C' • b' 0 := by
  intro c b'
  have hc0 : (c 0 : K) = A' / A := rfl
  have hc1 : (c 1 : K) = B' / B := rfl
  have hc2 : (c 2 : K) = C' / C := rfl
  refine ⟨?_, ?_, ?_⟩
  · simp only [b', Module.Basis.unitsSMul_apply, Units.smul_def, hc0, hc1, smul_lie, lie_smul, h01,
      smul_add, smul_smul]
    congr 1 <;> congr 1 <;> field_simp [hA, hB]
  · simp only [b', Module.Basis.unitsSMul_apply, Units.smul_def, hc1, hc2, smul_lie, lie_smul, h12,
      smul_add, smul_smul]
    congr 1 <;> congr 1 <;> field_simp [hB, hC]
  · simp only [b', Module.Basis.unitsSMul_apply, Units.smul_def, hc2, hc0, smul_lie, lie_smul, h20,
      smul_add, smul_smul]
    congr 1 <;> congr 1 <;> field_simp [hC, hA]

/-- Helper: two ordered 3-element bases with identical $\mathfrak{sl}(2)$-form structure constants
are related by a Lie algebra automorphism sending `b₁ i ↦ b₂ i`. -/
private noncomputable def lieEquivOfSameSL2Brackets {K L : Type*} [CommRing K] [LieRing L]
    [LieAlgebra K L] (b₁ b₂ : Module.Basis (Fin 3) K L) {A B C : K}
    (h1_01 : ⁅b₁ 0, b₁ 1⁆ = B • b₁ 0 + A • b₁ 1)
    (h1_12 : ⁅b₁ 1, b₁ 2⁆ = C • b₁ 1 + B • b₁ 2)
    (h1_20 : ⁅b₁ 2, b₁ 0⁆ = A • b₁ 2 + C • b₁ 0)
    (h2_01 : ⁅b₂ 0, b₂ 1⁆ = B • b₂ 0 + A • b₂ 1)
    (h2_12 : ⁅b₂ 1, b₂ 2⁆ = C • b₂ 1 + B • b₂ 2)
    (h2_20 : ⁅b₂ 2, b₂ 0⁆ = A • b₂ 2 + C • b₂ 0) : L ≃ₗ⁅K⁆ L :=
  let eLin : L ≃ₗ[K] L := b₁.equiv b₂ (Equiv.refl (Fin 3))
  have hbasis : ∀ i j : Fin 3, eLin ⁅b₁ i, b₁ j⁆ = ⁅eLin (b₁ i), eLin (b₁ j)⁆ := by
    intro i j
    fin_cases i <;> fin_cases j
    · simp
    · simp [eLin, h1_01, h2_01]
    · have h1_02 : ⁅b₁ 0, b₁ 2⁆ = -⁅b₁ 2, b₁ 0⁆ := by rw [← lie_skew]
      have h2_02 : ⁅b₂ 0, b₂ 2⁆ = -⁅b₂ 2, b₂ 0⁆ := by rw [← lie_skew]
      simp [eLin, h1_02, h2_02, h1_20, h2_20]
    · have h1_10 : ⁅b₁ 1, b₁ 0⁆ = -⁅b₁ 0, b₁ 1⁆ := by rw [← lie_skew]
      have h2_10 : ⁅b₂ 1, b₂ 0⁆ = -⁅b₂ 0, b₂ 1⁆ := by rw [← lie_skew]
      simp [eLin, h1_10, h2_10, h1_01, h2_01]
    · simp
    · simp [eLin, h1_12, h2_12]
    · simp [eLin, h1_20, h2_20]
    · have h1_21 : ⁅b₁ 2, b₁ 1⁆ = -⁅b₁ 1, b₁ 2⁆ := by rw [← lie_skew]
      have h2_21 : ⁅b₂ 2, b₂ 1⁆ = -⁅b₂ 1, b₂ 2⁆ := by rw [← lie_skew]
      simp [eLin, h1_21, h2_21, h1_12, h2_12]
    · simp
  { __ := eLin
    map_lie' := fun {x y} ↦ by
      change eLin ⁅x, y⁆ = ⁅eLin x, eLin y⁆
      conv_lhs => rw [← b₁.sum_repr x, ← b₁.sum_repr y]
      conv_rhs => rw [← b₁.sum_repr x, ← b₁.sum_repr y]
      simp only [sum_lie, lie_sum, smul_lie, lie_smul, map_sum, map_smul, hbasis] }

/-- All Nijenhuis eigenbases of `Bianchi3 K (matSL2 K)` are `AutRescaleEquiv`-equivalent. -/
theorem autRescaleEquiv_of_isNijenhuisEigenbasis_sl2Model {K : Type*} [Field K]
    (b₁ b₂ : Module.Basis (Fin 3) K (Bianchi3 K (matSL2 K) (isJacobiMatrix_matSL2 K)))
    (hb₁ : IsNijenhuisEigenbasis b₁) (hb₂ : IsNijenhuisEigenbasis b₂) :
    AutRescaleEquiv b₁ b₂ := by
  rw [autRescaleEquiv_def]
  obtain ⟨A₁, B₁, C₁, hA₁, hB₁, hC₁, h1_01, h1_12, h1_20⟩ :=
    sl2_nijenhuisEigenbasis_bracket_form b₁ hb₁
  obtain ⟨A₂, B₂, C₂, hA₂, hB₂, hC₂, h2_01, h2_12, h2_20⟩ :=
    sl2_nijenhuisEigenbasis_bracket_form b₂ hb₂
  let c : Fin 3 → Kˣ :=
    ![Units.mk0 (A₂ / A₁) (div_ne_zero hA₂ hA₁),
      Units.mk0 (B₂ / B₁) (div_ne_zero hB₂ hB₁),
      Units.mk0 (C₂ / C₁) (div_ne_zero hC₂ hC₁)]
  obtain ⟨h1'_01, h1'_12, h1'_20⟩ :=
    sl2_bracket_form_rescale b₁ hA₁ hB₁ hC₁ hA₂ hB₂ hC₂ h1_01 h1_12 h1_20
  let Φ := lieEquivOfSameSL2Brackets (b₁.unitsSMul c) b₂ h1'_01 h1'_12 h1'_20 h2_01 h2_12 h2_20
  refine ⟨Φ, c, fun i ↦ ?_⟩
  have hΦ : Φ ((b₁.unitsSMul c) i) = b₂ i := by
    change ((b₁.unitsSMul c).equiv b₂ (Equiv.refl (Fin 3))) ((b₁.unitsSMul c) i) = b₂ i
    simp
  rw [Module.Basis.unitsSMul_apply, Units.smul_def, map_smul] at hΦ
  exact hΦ.symm

/-- Any Lie algebra isomorphic to `Bianchi3 K (matSL2 K)` has a unique `AutRescaleEquiv` class
of Nijenhuis eigenbases. -/
theorem autRescaleEquiv_of_lieEquiv_sl2Model {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (e : L ≃ₗ⁅K⁆ Bianchi3 K (matSL2 K) (isJacobiMatrix_matSL2 K))
    (b₁ b₂ : Module.Basis (Fin 3) K L)
    (hb₁ : IsNijenhuisEigenbasis b₁) (hb₂ : IsNijenhuisEigenbasis b₂) :
    AutRescaleEquiv b₁ b₂ := by
  rw [← autRescaleEquiv_map e b₁ b₂]
  exact autRescaleEquiv_of_isNijenhuisEigenbasis_sl2Model _ _
    ((isNijenhuisEigenbasis_map e b₁).mpr hb₁)
    ((isNijenhuisEigenbasis_map e b₂).mpr hb₂)

/-- Any Lie algebra isomorphic to `Bianchi3 K (matSL2 K)` has a unique `NijenhuisOpEquiv` class
of regular semisimple algebraic Nijenhuis operators. -/
theorem nijenhuisOpEquiv_of_lieEquiv_sl2Model {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (e : L ≃ₗ⁅K⁆ Bianchi3 K (matSL2 K) (isJacobiMatrix_matSL2 K))
    {T₁ T₂ : Module.End K L}
    (hreg₁ : IsRegularSemisimple (K := K) T₁) (hnij₁ : IsAlgebraicNijenhuis (K := K) T₁)
    (hreg₂ : IsRegularSemisimple (K := K) T₂) (hnij₂ : IsAlgebraicNijenhuis (K := K) T₂) :
    NijenhuisOpEquiv (K := K) T₁ T₂ := by
  rw [isRegularSemisimple_iff] at hreg₁ hreg₂
  rw [nijenhuisOpEquiv_def]
  have hdim : Module.finrank K L = 3 :=
    e.toLinearEquiv.finrank_eq.trans Bianchi3.finrank_eq_three
  obtain ⟨b₁, lam₁, hinj₁, heig₁⟩ := hreg₁
  obtain ⟨b₂, lam₂, hinj₂, heig₂⟩ := hreg₂
  have hb₁ : IsNijenhuisEigenbasis b₁ :=
    isNijenhuisEigenbasis_of_isAlgebraicNijenhuis_eigenvectors hnij₁ b₁ lam₁ hinj₁ heig₁
  have hb₂ : IsNijenhuisEigenbasis b₂ :=
    isNijenhuisEigenbasis_of_isAlgebraicNijenhuis_eigenvectors hnij₂ b₂ lam₂ hinj₂ heig₂
  have hb₁' : IsNijenhuisEigenbasis (b₁.reindex (finCongr hdim)) := by
    rw [isNijenhuisEigenbasis_def] at hb₁ ⊢
    intro i j
    simpa [Module.Basis.reindex_apply] using hb₁ ((finCongr hdim).symm i) ((finCongr hdim).symm j)
  have hb₂' : IsNijenhuisEigenbasis (b₂.reindex (finCongr hdim)) := by
    rw [isNijenhuisEigenbasis_def] at hb₂ ⊢
    intro i j
    simpa [Module.Basis.reindex_apply] using hb₂ ((finCongr hdim).symm i) ((finCongr hdim).symm j)
  have heq := autRescaleEquiv_of_lieEquiv_sl2Model e _ _ hb₁' hb₂'
  rw [autRescaleEquiv_reindex] at heq
  exact ⟨b₁, b₂, lam₁, lam₂, hinj₁, heig₁, hinj₂, heig₂, heq⟩

/-- All regular semisimple algebraic Nijenhuis operators on `Bianchi3 K (matSL2 K)` are
equivalent. -/
theorem nijenhuisOpEquiv_sl2Model {K : Type*} [Field K]
    {T₁ T₂ : Module.End K (Bianchi3 K (matSL2 K) (isJacobiMatrix_matSL2 K))}
    (hreg₁ : IsRegularSemisimple (K := K) T₁) (hnij₁ : IsAlgebraicNijenhuis (K := K) T₁)
    (hreg₂ : IsRegularSemisimple (K := K) T₂) (hnij₂ : IsAlgebraicNijenhuis (K := K) T₂) :
    NijenhuisOpEquiv (K := K) T₁ T₂ :=
  nijenhuisOpEquiv_of_lieEquiv_sl2Model LieEquiv.refl hreg₁ hnij₁ hreg₂ hnij₂

/-- Universal bracket form for any Nijenhuis eigenbasis of `LieAlgebra.SpecialLinear.sl (Fin 2) K`
over any field `K` with `2 ≠ 0`. -/
theorem sl2_nijenhuisEigenbasis_bracket_form_sl {K : Type*} [Field K] [NeZero (2 : K)]
    (b : Module.Basis (Fin 3) K (LieAlgebra.SpecialLinear.sl (Fin 2) K))
    (hb : IsNijenhuisEigenbasis b) :
    ∃ A B C : K, A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧
      ⁅b 0, b 1⁆ = B • b 0 + A • b 1 ∧
      ⁅b 1, b 2⁆ = C • b 1 + B • b 2 ∧
      ⁅b 2, b 0⁆ = A • b 2 + C • b 0 :=
  sl2_nijenhuisEigenbasis_bracket_form_of_equiv (sl2Equiv K).symm b hb

/-- All Nijenhuis eigenbases of `LieAlgebra.SpecialLinear.sl (Fin 2) K` (with `2 ≠ 0`) are
`AutRescaleEquiv`-equivalent. -/
theorem autRescaleEquiv_sl2 {K : Type*} [Field K] [NeZero (2 : K)]
    (b₁ b₂ : Module.Basis (Fin 3) K (LieAlgebra.SpecialLinear.sl (Fin 2) K))
    (hb₁ : IsNijenhuisEigenbasis b₁) (hb₂ : IsNijenhuisEigenbasis b₂) :
    AutRescaleEquiv b₁ b₂ :=
  autRescaleEquiv_of_lieEquiv_sl2Model (sl2Equiv K).symm b₁ b₂ hb₁ hb₂

/-- All regular semisimple algebraic Nijenhuis operators on
`LieAlgebra.SpecialLinear.sl (Fin 2) K` (with `2 ≠ 0`) are `NijenhuisOpEquiv`-equivalent. -/
theorem nijenhuisOpEquiv_sl2 {K : Type*} [Field K] [NeZero (2 : K)]
    {T₁ T₂ : Module.End K (LieAlgebra.SpecialLinear.sl (Fin 2) K)}
    (hreg₁ : IsRegularSemisimple (K := K) T₁) (hnij₁ : IsAlgebraicNijenhuis (K := K) T₁)
    (hreg₂ : IsRegularSemisimple (K := K) T₂) (hnij₂ : IsAlgebraicNijenhuis (K := K) T₂) :
    NijenhuisOpEquiv (K := K) T₁ T₂ :=
  nijenhuisOpEquiv_of_lieEquiv_sl2Model (sl2Equiv K).symm hreg₁ hnij₁ hreg₂ hnij₂

/-- All Nijenhuis eigenbases of $\mathfrak{a}_{3,4}$ are `AutRescaleEquiv`-equivalent. -/
theorem autRescaleEquiv_a34 (b₁ b₂ : Module.Basis (Fin 3) ℝ A34)
    (hb₁ : IsNijenhuisEigenbasis b₁) (hb₂ : IsNijenhuisEigenbasis b₂) :
    AutRescaleEquiv b₁ b₂ :=
  autRescaleEquiv_of_isNijenhuisEigenbasis_sl2Model b₁ b₂ hb₁ hb₂

/-- All regular semisimple algebraic Nijenhuis operators on $\mathfrak{a}_{3,4}$ are
`NijenhuisOpEquiv`-equivalent. -/
theorem nijenhuisOpEquiv_a34 {T₁ T₂ : Module.End ℝ A34}
    (hreg₁ : IsRegularSemisimple (K := ℝ) T₁) (hnij₁ : IsAlgebraicNijenhuis (K := ℝ) T₁)
    (hreg₂ : IsRegularSemisimple (K := ℝ) T₂) (hnij₂ : IsAlgebraicNijenhuis (K := ℝ) T₂) :
    NijenhuisOpEquiv (K := ℝ) T₁ T₂ :=
  nijenhuisOpEquiv_sl2Model hreg₁ hnij₁ hreg₂ hnij₂

/-- All Nijenhuis eigenbases of $\mathfrak{sl}(2, \mathbb{R})$ are
`AutRescaleEquiv`-equivalent. -/
theorem autRescaleEquiv_sl2_real
    (b₁ b₂ : Module.Basis (Fin 3) ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ))
    (hb₁ : IsNijenhuisEigenbasis b₁) (hb₂ : IsNijenhuisEigenbasis b₂) :
    AutRescaleEquiv b₁ b₂ :=
  autRescaleEquiv_of_lieEquiv_sl2Model a34EquivSl2.symm b₁ b₂ hb₁ hb₂

/-- All regular semisimple algebraic Nijenhuis operators on $\mathfrak{sl}(2, \mathbb{R})$ are
`NijenhuisOpEquiv`-equivalent. -/
theorem nijenhuisOpEquiv_sl2_real
    {T₁ T₂ : Module.End ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)}
    (hreg₁ : IsRegularSemisimple (K := ℝ) T₁) (hnij₁ : IsAlgebraicNijenhuis (K := ℝ) T₁)
    (hreg₂ : IsRegularSemisimple (K := ℝ) T₂) (hnij₂ : IsAlgebraicNijenhuis (K := ℝ) T₂) :
    NijenhuisOpEquiv (K := ℝ) T₁ T₂ :=
  nijenhuisOpEquiv_of_lieEquiv_sl2Model a34EquivSl2.symm hreg₁ hnij₁ hreg₂ hnij₂

/-- All Nijenhuis eigenbases of $\mathfrak{b}_{3,3}$ are `AutRescaleEquiv`-equivalent. -/
theorem autRescaleEquiv_b33 (b₁ b₂ : Module.Basis (Fin 3) ℂ B33)
    (hb₁ : IsNijenhuisEigenbasis b₁) (hb₂ : IsNijenhuisEigenbasis b₂) :
    AutRescaleEquiv b₁ b₂ :=
  autRescaleEquiv_of_lieEquiv_sl2Model b33EquivComplexSL2Model b₁ b₂ hb₁ hb₂

/-- All regular semisimple algebraic Nijenhuis operators on $\mathfrak{b}_{3,3}$ are
`NijenhuisOpEquiv`-equivalent. -/
theorem nijenhuisOpEquiv_b33 {T₁ T₂ : Module.End ℂ B33}
    (hreg₁ : IsRegularSemisimple (K := ℂ) T₁) (hnij₁ : IsAlgebraicNijenhuis (K := ℂ) T₁)
    (hreg₂ : IsRegularSemisimple (K := ℂ) T₂) (hnij₂ : IsAlgebraicNijenhuis (K := ℂ) T₂) :
    NijenhuisOpEquiv (K := ℂ) T₁ T₂ :=
  nijenhuisOpEquiv_of_lieEquiv_sl2Model b33EquivComplexSL2Model hreg₁ hnij₁ hreg₂ hnij₂

/-- All Nijenhuis eigenbases of $\mathfrak{sl}(2, \mathbb{C})$ are
`AutRescaleEquiv`-equivalent. -/
theorem autRescaleEquiv_sl2_complex
    (b₁ b₂ : Module.Basis (Fin 3) ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ))
    (hb₁ : IsNijenhuisEigenbasis b₁) (hb₂ : IsNijenhuisEigenbasis b₂) :
    AutRescaleEquiv b₁ b₂ :=
  autRescaleEquiv_of_lieEquiv_sl2Model
    (b33EquivSl2.symm.trans b33EquivComplexSL2Model) b₁ b₂ hb₁ hb₂

/-- All regular semisimple algebraic Nijenhuis operators on $\mathfrak{sl}(2, \mathbb{C})$ are
`NijenhuisOpEquiv`-equivalent. -/
theorem nijenhuisOpEquiv_sl2_complex
    {T₁ T₂ : Module.End ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)}
    (hreg₁ : IsRegularSemisimple (K := ℂ) T₁) (hnij₁ : IsAlgebraicNijenhuis (K := ℂ) T₁)
    (hreg₂ : IsRegularSemisimple (K := ℂ) T₂) (hnij₂ : IsAlgebraicNijenhuis (K := ℂ) T₂) :
    NijenhuisOpEquiv (K := ℂ) T₁ T₂ :=
  nijenhuisOpEquiv_of_lieEquiv_sl2Model
    (b33EquivSl2.symm.trans b33EquivComplexSL2Model) hreg₁ hnij₁ hreg₂ hnij₂

end SL2Equivalence

/-! ### 4. Section 6, Item 3: Non-Uniqueness on Type V -/

section TypeVNonUniqueness

/-- Every basis of the type V Lie algebra `Bianchi3 K (matTypeV K)` over any field `K` is a
Nijenhuis eigenbasis. -/
theorem isNijenhuisEigenbasis_of_typeV {K : Type*} [Field K]
    (b : Module.Basis (Fin 3) K (Bianchi3 K (matTypeV K) (isJacobiMatrix_matTypeV K))) :
    IsNijenhuisEigenbasis b := by
  rw [isNijenhuisEigenbasis_iff_dualTriple_subalgebraQuad]
  intro k
  exact subalgebraQuad_matTypeV _

/-- In `Bianchi3 K (matTypeV K)`, every Lie bracket has vanishing `0`-th coordinate. -/
theorem bracket_val_zero_typeV {K : Type*} [CommRing K]
    (x y : Bianchi3 K (matTypeV K) (isJacobiMatrix_matTypeV K)) :
    ⁅x, y⁆.val 0 = 0 := by
  simp [Bianchi3.val_bracket, cross_apply, Matrix.mulVec, dotProduct]

/-- In `Bianchi3 K (matTypeV K)`, every vector with `x.val 0 = 0` is fixed by `ad (stdBasis 0)`. -/
theorem bracket_stdBasis_zero_typeV {K : Type*} [CommRing K]
    {x : Bianchi3 K (matTypeV K) (isJacobiMatrix_matTypeV K)} (hx : x.val 0 = 0) :
    ⁅Bianchi3.stdBasis (S := matTypeV K) (hS := isJacobiMatrix_matTypeV K) 0, x⁆ = x := by
  ext i
  fin_cases i
  · simpa [hx] using
      bracket_val_zero_typeV
        (Bianchi3.stdBasis (S := matTypeV K) (hS := isJacobiMatrix_matTypeV K) 0) x
  · simp [Bianchi3.val_bracket, cross_apply, Matrix.mulVec, dotProduct]
  · simp [Bianchi3.val_bracket, cross_apply, Matrix.mulVec, dotProduct]

/-- Characterization of the derived ideal `[L, L]` of `Bianchi3 K (matTypeV K)`: an element lies
in `⁅⊤, ⊤⁆` if and only if its `0`-th coordinate vanishes. -/
theorem mem_derivedIdeal_typeV_iff {K : Type*} [CommRing K]
    (x : Bianchi3 K (matTypeV K) (isJacobiMatrix_matTypeV K)) :
    x ∈ (⁅(⊤ : LieIdeal K (Bianchi3 K (matTypeV K) (isJacobiMatrix_matTypeV K))),
        (⊤ : LieIdeal K (Bianchi3 K (matTypeV K) (isJacobiMatrix_matTypeV K)))⁆ :
      LieIdeal K (Bianchi3 K (matTypeV K) (isJacobiMatrix_matTypeV K))) ↔ x.val 0 = 0 := by
  constructor
  · intro hx
    let I : LieIdeal K (Bianchi3 K (matTypeV K) (isJacobiMatrix_matTypeV K)) :=
      { carrier := {y | y.val 0 = 0}
        add_mem' := fun {a b} ha hb ↦ by
          change a.val 0 = 0 at ha
          change b.val 0 = 0 at hb
          change (a + b).val 0 = 0
          simp [ha, hb]
        zero_mem' := by change (0 : Bianchi3 K (matTypeV K) _).val 0 = 0; simp
        smul_mem' := fun c {a} ha ↦ by
          change a.val 0 = 0 at ha
          change (c • a).val 0 = 0
          simp [ha]
        lie_mem := fun {a b} _ ↦ by
          change ⁅a, b⁆.val 0 = 0
          exact bracket_val_zero_typeV a b }
    have hle :
        (⁅(⊤ : LieIdeal K (Bianchi3 K (matTypeV K) (isJacobiMatrix_matTypeV K))),
          (⊤ : LieIdeal K (Bianchi3 K (matTypeV K) (isJacobiMatrix_matTypeV K)))⁆ :
          LieIdeal K (Bianchi3 K (matTypeV K) (isJacobiMatrix_matTypeV K))) ≤ I := by
      rw [LieSubmodule.lie_le_iff]
      intro u _ v _
      exact bracket_val_zero_typeV u v
    exact hle hx
  · intro hx
    rw [← bracket_stdBasis_zero_typeV hx]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)

/-- The derived ideal of `Bianchi3 K (matTypeV K)` is strictly smaller than the whole algebra
whenever `K` is nontrivial. -/
theorem derivedIdeal_typeV_ne_top {K : Type*} [CommRing K] [Nontrivial K] :
    (⁅(⊤ : LieIdeal K (Bianchi3 K (matTypeV K) (isJacobiMatrix_matTypeV K))),
      (⊤ : LieIdeal K (Bianchi3 K (matTypeV K) (isJacobiMatrix_matTypeV K)))⁆ :
      LieIdeal K (Bianchi3 K (matTypeV K) (isJacobiMatrix_matTypeV K))) ≠ ⊤ := by
  intro htop
  have hmem :
      Bianchi3.stdBasis (K := K) (S := matTypeV K) (hS := isJacobiMatrix_matTypeV K) 0 ∈
        (⁅(⊤ : LieIdeal K (Bianchi3 K (matTypeV K) (isJacobiMatrix_matTypeV K))),
          (⊤ : LieIdeal K (Bianchi3 K (matTypeV K) (isJacobiMatrix_matTypeV K)))⁆ :
          LieIdeal K (Bianchi3 K (matTypeV K) (isJacobiMatrix_matTypeV K))) := by
    rw [htop]
    exact LieSubmodule.mem_top _
  have h0 := (mem_derivedIdeal_typeV_iff _).mp hmem
  simp at h0

/-- Every Lie algebra automorphism of `Bianchi3 K (matTypeV K)` preserves the derived ideal
`{x | x.val 0 = 0}`. -/
theorem lieEquiv_val_zero_eq_zero_typeV {K : Type*} [CommRing K]
    (Φ : Bianchi3 K (matTypeV K) (isJacobiMatrix_matTypeV K) ≃ₗ⁅K⁆
      Bianchi3 K (matTypeV K) (isJacobiMatrix_matTypeV K))
    {x : Bianchi3 K (matTypeV K) (isJacobiMatrix_matTypeV K)} (hx : x.val 0 = 0) :
    (Φ x).val 0 = 0 := by
  rw [← bracket_stdBasis_zero_typeV hx, LieEquiv.map_lie]
  exact bracket_val_zero_typeV _ _

/-- The non-standard basis `![η₁, η₁ + η₂, η₁ + η₃]` of `Bianchi3 K (matTypeV K)`, none of whose
elements lie in the derived ideal `[L, L] = {x | x.val 0 = 0}`. -/
noncomputable def typeVNonStdBasis (K : Type*) [Field K] :
    Module.Basis (Fin 3) K (Bianchi3 K (matTypeV K) (isJacobiMatrix_matTypeV K)) :=
  let v : Fin 3 → Fin 3 → K := ![![1, 0, 0], ![1, 1, 0], ![1, 0, 1]]
  have hv : LinearIndependent K v := by
    rw [linearIndependent_fin3_iff_det_ne_zero]
    rw [Matrix.det_fin_three]
    simp [v]
  let bFun : Module.Basis (Fin 3) K (Fin 3 → K) :=
    basisOfLinearIndependentOfCardEqFinrank hv
      (by rw [Fintype.card_fin, Module.finrank_fin_fun])
  bFun.map (Bianchi3.equivFun (S := matTypeV K) (hS := isJacobiMatrix_matTypeV K)).symm

/-- Every vector of `typeVNonStdBasis K` has `0`-th coordinate equal to `1`. -/
@[simp]
theorem val_typeVNonStdBasis_zero (K : Type*) [Field K] (i : Fin 3) :
    (typeVNonStdBasis K i).val 0 = 1 := by
  fin_cases i <;> simp [typeVNonStdBasis]

/-- `stdBasis` and `typeVNonStdBasis` are not `AutRescaleEquiv`-equivalent in
`Bianchi3 K (matTypeV K)`. -/
theorem not_autRescaleEquiv_stdBasis_typeVNonStdBasis (K : Type*) [Field K] :
    ¬ AutRescaleEquiv
        (Bianchi3.stdBasis (K := K) (S := matTypeV K) (hS := isJacobiMatrix_matTypeV K))
        (typeVNonStdBasis K) := by
  rw [autRescaleEquiv_def]
  rintro ⟨Φ, μ, h⟩
  have h1 := congrArg (fun x ↦ x.val 0) (h 1)
  have hstd1 :
      (Bianchi3.stdBasis (K := K) (S := matTypeV K) (hS := isJacobiMatrix_matTypeV K) 1).val 0 =
        0 := by
    simp
  have hΦ1 : (Φ (Bianchi3.stdBasis (K := K) (S := matTypeV K)
      (hS := isJacobiMatrix_matTypeV K) 1)).val 0 = 0 :=
    lieEquiv_val_zero_eq_zero_typeV Φ hstd1
  simp only [val_typeVNonStdBasis_zero, Bianchi3.val_smul, Pi.smul_apply, smul_eq_mul, hΦ1,
    mul_zero] at h1
  exact one_ne_zero h1

/-- Helper: every nonzero eigenvector of a diagonal operator `diagOp b lam` with pairwise distinct
eigenvalues is a nonzero scalar multiple of a single basis vector `b j`. -/
private theorem eq_smul_basis_of_diagOp_eigenvector {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {n : ℕ} {b : Module.Basis (Fin n) K V} {lam : Fin n → K}
    (hinj : Function.Injective lam) {v : V} {μ : K} (hv : v ≠ 0)
    (heig : b.constr K (fun i ↦ lam i • b i) v = μ • v) :
    ∃ (j : Fin n) (c : K), c ≠ 0 ∧ v = c • b j := by
  have hcoord : ∀ k : Fin n, b.repr (b.constr K (fun i ↦ lam i • b i) v) k =
      lam k * b.repr v k := by
    intro k
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum, map_sum, ← Finsupp.applyAddHom_apply, map_sum]
    simp only [Finsupp.applyAddHom_apply, map_smul, Module.Basis.constr_basis, smul_smul,
      Module.Basis.repr_self, Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hex : ∃ j : Fin n, b.repr v j ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    rw [← b.sum_repr v]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [h j]
  obtain ⟨j, hj⟩ := hex
  have hμ : lam j = μ := by
    have h1 := congrArg (fun x ↦ b.repr x j) heig
    rw [hcoord j, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at h1
    exact mul_right_cancel₀ hj h1
  have hoff : ∀ k : Fin n, k ≠ j → b.repr v k = 0 := by
    intro k hkj
    have h1 := congrArg (fun x ↦ b.repr x k) heig
    rw [hcoord k, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, ← hμ] at h1
    have hdiff : (lam k - lam j) * b.repr v k = 0 := by linear_combination h1
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (hinj.ne hkj))
  refine ⟨j, b.repr v j, hj, ?_⟩
  conv_lhs => rw [← b.sum_repr v]
  rw [Finset.sum_eq_single j]
  · intro k _ hkj
    simp [hoff k hkj]
  · intro hj'
    exact absurd (Finset.mem_univ j) hj'

/-- For any injective eigenvalue family `lam`, the diagonal Nijenhuis operators built from
`stdBasis` and `typeVNonStdBasis` in `Bianchi3 K (matTypeV K)` are not
`NijenhuisOpEquiv`-equivalent. -/
theorem not_nijenhuisOpEquiv_diagOp_typeV {K : Type*} [Field K] {lam : Fin 3 → K}
    (hinj : Function.Injective lam) :
    ¬ NijenhuisOpEquiv (K := K)
        (diagOp (Bianchi3.stdBasis (K := K) (S := matTypeV K) (hS := isJacobiMatrix_matTypeV K))
          lam)
        (diagOp (typeVNonStdBasis K) lam) := by
  let L := Bianchi3 K (matTypeV K) (isJacobiMatrix_matTypeV K)
  let b₁ : Module.Basis (Fin 3) K L := Bianchi3.stdBasis
  let b₂ : Module.Basis (Fin 3) K L := typeVNonStdBasis K
  rw [nijenhuisOpEquiv_def]
  rintro ⟨b₁', b₂', lam₁', lam₂', _, heig₁', _, heig₂', hAut⟩
  rw [autRescaleEquiv_def] at hAut
  obtain ⟨Φ, μ, hΦ⟩ := hAut
  have hdim : Module.finrank K L = 3 := Bianchi3.finrank_eq_three
  have heig₁_vec : ∀ i, ∃ (σ : Fin 3) (c : K), c ≠ 0 ∧ b₁' i = c • b₁ σ := fun i ↦
    eq_smul_basis_of_diagOp_eigenvector hinj (b₁'.ne_zero i) (by
      rw [← diagOp_def]
      exact heig₁' i)
  have heig₂_vec : ∀ i, ∃ (τ : Fin 3) (d : K), d ≠ 0 ∧ b₂' i = d • b₂ τ := fun i ↦
    eq_smul_basis_of_diagOp_eigenvector hinj (b₂'.ne_zero i) (by
      rw [← diagOp_def]
      exact heig₂' i)
  let i₀ : Fin (Module.finrank K L) := ⟨0, by omega⟩
  let i₁ : Fin (Module.finrank K L) := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by
    intro h
    have := congrArg Fin.val h
    norm_num [i₀, i₁] at this
  obtain ⟨σ₀, c₀, hc₀, h0⟩ := heig₁_vec i₀
  obtain ⟨σ₁, c₁, hc₁, h1⟩ := heig₁_vec i₁
  have hstd_zero : ∀ k : Fin 3, k ≠ 0 → (b₁ k).val 0 = 0 := by
    intro k hk
    change (Bianchi3.stdBasis (K := K) (S := matTypeV K) (hS := isJacobiMatrix_matTypeV K) k).val 0
      = 0
    rw [Bianchi3.val_stdBasis, Pi.single_eq_of_ne (Ne.symm hk)]
  have hex_mem : ∃ i : Fin (Module.finrank K L), (b₁' i).val 0 = 0 := by
    by_cases hσ₀ : σ₀ = 0
    · by_cases hσ₁ : σ₁ = 0
      · exfalso
        have hlin : c₁ • b₁' i₀ - c₀ • b₁' i₁ = 0 := by
          rw [h0, h1, hσ₀, hσ₁, smul_smul, smul_smul, mul_comm c₁ c₀, sub_self]
        have hrepr := congrArg (fun x ↦ b₁'.repr x i₀) hlin
        simp only [map_sub, map_smul, map_zero, Finsupp.coe_sub, Finsupp.coe_smul,
          Finsupp.zero_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self,
          Finsupp.single_apply, ↓reduceIte, ite_eq_right_iff.mpr fun h ↦ absurd h hi01.symm,
          mul_one, mul_zero, sub_zero] at hrepr
        exact hc₁ hrepr
      · refine ⟨i₁, ?_⟩
        rw [h1, Bianchi3.val_smul, Pi.smul_apply, smul_eq_mul, hstd_zero σ₁ hσ₁, mul_zero]
    · refine ⟨i₀, ?_⟩
      rw [h0, Bianchi3.val_smul, Pi.smul_apply, smul_eq_mul, hstd_zero σ₀ hσ₀, mul_zero]
  obtain ⟨i, hi⟩ := hex_mem
  have hΦi : (Φ (b₁' i)).val 0 = 0 := lieEquiv_val_zero_eq_zero_typeV Φ hi
  have hb₂'_zero : (b₂' i).val 0 = 0 := by
    rw [hΦ i, Bianchi3.val_smul, Pi.smul_apply, smul_eq_mul, hΦi, mul_zero]
  obtain ⟨τ, d, hd, hτ⟩ := heig₂_vec i
  rw [hτ, Bianchi3.val_smul, Pi.smul_apply, smul_eq_mul, val_typeVNonStdBasis_zero,
    mul_one] at hb₂'_zero
  exact hd hb₂'_zero

/-- In `Bianchi3 K (matTypeV K)` over any field `K`, there exist two Nijenhuis eigenbases that are
not `AutRescaleEquiv`-equivalent. -/
theorem exists_not_autRescaleEquiv_typeV (K : Type*) [Field K] :
    ∃ b₁ b₂ : Module.Basis (Fin 3) K (Bianchi3 K (matTypeV K) (isJacobiMatrix_matTypeV K)),
      IsNijenhuisEigenbasis b₁ ∧ IsNijenhuisEigenbasis b₂ ∧ ¬ AutRescaleEquiv b₁ b₂ :=
  ⟨Bianchi3.stdBasis, typeVNonStdBasis K,
    isNijenhuisEigenbasis_of_typeV _,
    isNijenhuisEigenbasis_of_typeV _,
    not_autRescaleEquiv_stdBasis_typeVNonStdBasis K⟩

/-- In `Bianchi3 K (matTypeV K)` over any characteristic-zero field `K`, there exist two regular
semisimple algebraic Nijenhuis operators that are not `NijenhuisOpEquiv`-equivalent. -/
theorem exists_not_nijenhuisOpEquiv_typeV (K : Type*) [Field K] [CharZero K] :
    ∃ T₁ T₂ : Module.End K (Bianchi3 K (matTypeV K) (isJacobiMatrix_matTypeV K)),
      IsRegularSemisimple (K := K) T₁ ∧ IsAlgebraicNijenhuis (K := K) T₁ ∧
      IsRegularSemisimple (K := K) T₂ ∧ IsAlgebraicNijenhuis (K := K) T₂ ∧
      ¬ NijenhuisOpEquiv (K := K) T₁ T₂ := by
  let L := Bianchi3 K (matTypeV K) (isJacobiMatrix_matTypeV K)
  let b₁ : Module.Basis (Fin 3) K L := Bianchi3.stdBasis
  let b₂ : Module.Basis (Fin 3) K L := typeVNonStdBasis K
  let lam : Fin 3 → K := fun i ↦ (i.val : K)
  have hlam : Function.Injective lam := fun i j hij ↦ Fin.ext (Nat.cast_injective hij)
  have hdim : Module.finrank K L = 3 := Bianchi3.finrank_eq_three
  refine ⟨diagOp b₁ lam, diagOp b₂ lam, ?_, ?_, ?_, ?_, not_nijenhuisOpEquiv_diagOp_typeV hlam⟩
  · rw [isRegularSemisimple_iff]
    refine ⟨b₁.reindex (finCongr hdim.symm), lam ∘ (finCongr hdim.symm).symm,
      hlam.comp (finCongr hdim.symm).symm.injective, fun i ↦ ?_⟩
    simp [Module.Basis.reindex_apply]
  · exact isAlgebraicNijenhuis_diagOp_of_isNijenhuisEigenbasis
      (isNijenhuisEigenbasis_of_typeV b₁) lam
  · rw [isRegularSemisimple_iff]
    refine ⟨b₂.reindex (finCongr hdim.symm), lam ∘ (finCongr hdim.symm).symm,
      hlam.comp (finCongr hdim.symm).symm.injective, fun i ↦ ?_⟩
    simp [Module.Basis.reindex_apply]
  · exact isAlgebraicNijenhuis_diagOp_of_isNijenhuisEigenbasis
      (isNijenhuisEigenbasis_of_typeV b₂) lam

/-- Not all Nijenhuis eigenbases of $\mathfrak{a}_{3,5}$ are `AutRescaleEquiv`-equivalent. -/
theorem exists_not_autRescaleEquiv_a35 :
    ∃ b₁ b₂ : Module.Basis (Fin 3) ℝ A35,
      IsNijenhuisEigenbasis b₁ ∧ IsNijenhuisEigenbasis b₂ ∧ ¬ AutRescaleEquiv b₁ b₂ :=
  exists_not_autRescaleEquiv_typeV ℝ

/-- Not all regular semisimple algebraic Nijenhuis operators on $\mathfrak{a}_{3,5}$ are
`NijenhuisOpEquiv`-equivalent. -/
theorem exists_not_nijenhuisOpEquiv_a35 :
    ∃ T₁ T₂ : Module.End ℝ A35,
      IsRegularSemisimple (K := ℝ) T₁ ∧ IsAlgebraicNijenhuis (K := ℝ) T₁ ∧
      IsRegularSemisimple (K := ℝ) T₂ ∧ IsAlgebraicNijenhuis (K := ℝ) T₂ ∧
      ¬ NijenhuisOpEquiv (K := ℝ) T₁ T₂ :=
  exists_not_nijenhuisOpEquiv_typeV ℝ

/-- Not all Nijenhuis eigenbases of $\mathfrak{b}_{3,4}$ are `AutRescaleEquiv`-equivalent. -/
theorem exists_not_autRescaleEquiv_b34 :
    ∃ b₁ b₂ : Module.Basis (Fin 3) ℂ B34,
      IsNijenhuisEigenbasis b₁ ∧ IsNijenhuisEigenbasis b₂ ∧ ¬ AutRescaleEquiv b₁ b₂ :=
  exists_not_autRescaleEquiv_typeV ℂ

/-- Not all regular semisimple algebraic Nijenhuis operators on $\mathfrak{b}_{3,4}$ are
`NijenhuisOpEquiv`-equivalent. -/
theorem exists_not_nijenhuisOpEquiv_b34 :
    ∃ T₁ T₂ : Module.End ℂ B34,
      IsRegularSemisimple (K := ℂ) T₁ ∧ IsAlgebraicNijenhuis (K := ℂ) T₁ ∧
      IsRegularSemisimple (K := ℂ) T₂ ∧ IsAlgebraicNijenhuis (K := ℂ) T₂ ∧
      ¬ NijenhuisOpEquiv (K := ℂ) T₁ T₂ :=
  exists_not_nijenhuisOpEquiv_typeV ℂ

end TypeVNonUniqueness

end Papers.arxiv_2410_10536
