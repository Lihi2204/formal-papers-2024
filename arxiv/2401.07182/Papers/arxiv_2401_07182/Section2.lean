module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ualbai Umirbaev, "Erroneous proofs of the
   wildness of some automorphisms of free metabelian Lie algebras", arXiv:2401.07182 (v1),
   https://arxiv.org/abs/2401.07182. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.FreeMetabelian.Jacobian

/-!
# Section 2: On the Paper by Bahturin and Nabiyev

This module formalizes Section 2 ("On the paper by Bahturin and Nabiyev") of Ualbai Umirbaev,
*Erroneous proofs of the wildness of some automorphisms of free metabelian Lie algebras*
(`arXiv:2401.07182v1`, `main.tex` lines 196–420), analyzing the
proof of `[BN, Theorem 4]` (Yu. Bahturin and S. Nabiyev, `Abh. Math. Sem. Univ. Hamburg` 62 (1992),
43–57) via Shmel'kin's wreath product and the metabelian Fox Jacobian, and exhibiting an explicit
rank-`3` counterexample to the claimed triangular elimination step.

## Main declarations

* `Papers.arxiv_2401_07182.shmelkinBracket_def`,
  `Papers.arxiv_2401_07182.shmelkinHom_of_eq_ofY_add_ofT`,
  `Papers.arxiv_2401_07182.shmelkin_embedding_injective`,
  `Papers.arxiv_2401_07182.shmelkinHom_range_eq_lieSpan`: §2.1 Shmel'kin wreath embedding.
* `Papers.arxiv_2401_07182.equation_f1`, `Papers.arxiv_2401_07182.equation_f2`,
  `Papers.arxiv_2401_07182.lemma1_jacobian_injective`,
  `Papers.arxiv_2401_07182.lemma1_jacobian_injective_antiHom`,
  `Papers.arxiv_2401_07182.remark1_jacobianTransposeHom`,
  `Papers.arxiv_2401_07182.remark1_jacobianGL_not_surjective`: §2.2 `(f1)`, `(f2)`, Lemma 1,
  Remark 1.
* `Papers.arxiv_2401_07182.jacobian_shearAut`, `Papers.arxiv_2401_07182.lemma2_conj_shearAut`,
  `Papers.arxiv_2401_07182.equation_f3`: §2.3–2.4 shear Jacobian, Lemma 2, and `(f3)`.
* `Papers.arxiv_2401_07182.equation_f5`, `Papers.arxiv_2401_07182.equation_f6`,
  `Papers.arxiv_2401_07182.remark2_shearPsiVec_vecMul`,
  `Papers.arxiv_2401_07182.rankOne_conjugation_identity`,
  `Papers.arxiv_2401_07182.equation_f7`, `Papers.arxiv_2401_07182.equation_f8`,
  `Papers.arxiv_2401_07182.bn_triangular_step_counterexample`: §2.5–2.6 `(f4)`–`(f8)` and
  explicit rank-`3` counterexample.

## Source correspondence

In `main.tex` (`arXiv:2401.07182v1`, lines 196–420):
* §2.1 (`main.tex:200-216`): `shmelkinBracket_def`, `shmelkinHom_of_eq_ofY_add_ofT`,
  `shmelkin_embedding_injective`, `shmelkinHom_range_eq_lieSpan`.
* §2.2, Remark 1 (`main.tex:218-270`):
  `shmelkinHom_tPart_eq_sum_foxDeriv`, `equation_f1`, `equation_f2`, `lemma1_jacobian_injective`,
  `lemma1_jacobian_injective_antiHom`, `jacobianGL_sub_one_mulVec_X`,
  `remark1_jacobianTransposeHom`, `remark1_jacobianGL_not_surjective`,
  `remark1_jacobianGL_not_surjective_of_two_ne_zero`.
* §2.3, `\label{l2}` (`main.tex:273-345`): `jacobian_shearAut`, `lemma2_conj_shearAut`,
  `lemma2_conj_shearAut_col_mul_row`.
* §2.4, `\label{f3}` (`main.tex:347-365`): `inner_ad_sq_eq_zero`, `equation_f3`.
* §2.5–2.6, `\label{f4}`–`\label{f8}`, Remark 2 (`main.tex:366-420`):
  `expAd_wild_fin_two`, `tame_expAd_implies_prod_vecMulVec_eq`, `equation_f5`, `equation_f6`,
  `remark2_shearPsiVec_vecMul`, `rankOne_conjugation_identity`,
  `rankOne_conjugation_three_factor_eq`, `equation_f7`, `equation_f8`,
  `equation_f8_via_reduced_row`, `bnShearElem`, `bnSwap01GL`, `bn_triangular_step_counterexample`.
-/

public section

namespace Papers.arxiv_2401_07182

open scoped Matrix
open LieAlgebra

/-! ### §2.1 The structure of `M_n` via Shmel'kin's wreath product -/

section Subsection2_1

open FreeMetabelianLie

variable {R : Type*} [CommRing R] {n : ℕ}

/-- In Shmel'kin's wreath product `M = Y_n ⊕ T_n`, the Lie bracket of decomposed elements
`a + t` (`a ∈ Y_n`, `t ∈ T_n`) and `b + s` (`b ∈ Y_n`, `s ∈ T_n`) satisfies
`[a + t, b + s] = a(Y) • s - b(Y) • t` in `T_n`. -/
theorem shmelkinBracket_def (a b : Fin n →₀ R) (t s : Fin n →₀ MvPolynomial (Fin n) R) :
    ⁅ShmelkinWreath.mk a 0 + ShmelkinWreath.mk 0 t,
      ShmelkinWreath.mk b 0 + ShmelkinWreath.mk 0 s⁆ =
      ShmelkinWreath.mk 0
        (finsuppToMvPolynomial R (Fin n) a • s - finsuppToMvPolynomial R (Fin n) b • t) := by
  apply ShmelkinWreath.ext
  · simp
  · simp; abel

/-- Shmel'kin's homomorphism maps each free generator `x_i` of `FreeMetabelianLie R (Fin n)` to
`y_i + t_i` in `ShmelkinWreath R (Fin n)`. -/
theorem shmelkinHom_of_eq_ofY_add_ofT (i : Fin n) :
    shmelkinHom R (Fin n) (of R i) = ShmelkinWreath.ofY i + ShmelkinWreath.ofT i := by
  apply ShmelkinWreath.ext <;> simp

variable (R n)

/-- Shmel'kin's Lie algebra homomorphism from `FreeMetabelianLie R (Fin n)` into the wreath product
`ShmelkinWreath R (Fin n)` is injective over every commutative ring `R`. -/
theorem shmelkin_embedding_injective : Function.Injective (shmelkinHom R (Fin n)) :=
  shmelkinHom_injective R (Fin n)

/-- The image of `shmelkinHom R (Fin n)` is the Lie subalgebra of `ShmelkinWreath R (Fin n)`
generated by `{y_i + t_i | i : Fin n}`. -/
theorem shmelkinHom_range_eq_lieSpan :
    (shmelkinHom R (Fin n)).range =
      LieSubalgebra.lieSpan R (ShmelkinWreath R (Fin n))
        (Set.range fun i : Fin n ↦ ShmelkinWreath.ofY i + ShmelkinWreath.ofT i) := by
  have htop : (LieSubalgebra.lieSpan R (FreeMetabelianLie R (Fin n))
      (Set.range (of R))).map (shmelkinHom R (Fin n)) = (shmelkinHom R (Fin n)).range := by
    rw [lieSpan_range_of_eq_top]; ext w; simp [LieHom.mem_range]
  rw [← htop, map_lieSpan_eq]; congr 1; ext w
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, shmelkinHom_of_eq_ofY_add_ofT]

end Subsection2_1

/-! ### §2.2 Metabelian Fox derivatives, `(f1)`, `(f2)`, Lemma 1, and Remark 1 -/

section Subsection2_2

open FreeMetabelianLie

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Every element `f` of `FreeMetabelianLie R (Fin n)` has `T_n`-component in
`ShmelkinWreath R (Fin n)` expanded in the free `U(Y_n)`-basis `t_i` with Fox derivative
coefficients `foxDeriv i f`. -/
theorem shmelkinHom_tPart_eq_sum_foxDeriv (f : FreeMetabelianLie R (Fin n)) :
    (shmelkinHom R (Fin n) f).tPart = ∑ i : Fin n, foxDeriv i f • Finsupp.single i 1 := by
  ext j; rw [Finsupp.coe_finsetSum, Finset.sum_apply]; simp [Finsupp.single_apply, foxDeriv_def]

/-- Derived-ideal Fox derivative criterion: an element `f` of `FreeMetabelianLie R (Fin n)` belongs
to the derived ideal `[M_n, M_n]` if and only if `∑ j, (∂f/∂x_j) Y_j = 0`. -/
theorem equation_f1 (f : FreeMetabelianLie R (Fin n)) :
    f ∈ derivedSeries R (FreeMetabelianLie R (Fin n)) 1 ↔
      ∑ j : Fin n, foxDeriv j f * MvPolynomial.X j = 0 :=
  mem_derivedSeries_one_iff_sum_foxDeriv_mul_X_eq_zero f

/-- Chain rule for the metabelian Fox Jacobian matrix of a composite endomorphism `φ ∘ ψ` on
`FreeMetabelianLie R (Fin n)`: `J(φ ∘ ψ) = φ̄(J(ψ)) * J(φ)`. -/
theorem equation_f2 (φ ψ : FreeMetabelianLie R (Fin n) →ₗ⁅R⁆ FreeMetabelianLie R (Fin n)) :
    jacobian (φ.comp ψ) = (mvPolyEnd φ).mapMatrix (jacobian ψ) * jacobian φ :=
  jacobian_comp φ ψ

/-- The Jacobian map `jacobianGL` on the congruence subgroup
`IAut R (FreeMetabelianLie R (Fin n)) 1` of automorphisms acting trivially modulo `[M_n, M_n]` is
injective. -/
theorem lemma1_jacobian_injective :
    Function.Injective (jacobianGL (R := R) (X := Fin n)) :=
  jacobianGL_injective

/-- The Jacobian map `jacobianGL` is an injective anti-homomorphism from
`IAut R (FreeMetabelianLie R (Fin n)) 1` to `GL (Fin n) (MvPolynomial (Fin n) R)`, equivalently an
injective group homomorphism `jacobianHom` into `(GL (Fin n) (MvPolynomial (Fin n) R))ᵐᵒᵖ`. -/
theorem lemma1_jacobian_injective_antiHom :
    Function.Injective (jacobianHom (R := R) (X := Fin n)) ∧
    ∀ φ ψ : LieEquiv.IAut R (FreeMetabelianLie R (Fin n)) 1,
      jacobianGL (φ * ψ) = jacobianGL ψ * jacobianGL φ :=
  ⟨jacobianHom_injective, jacobianGL_mul⟩

/-- Every automorphism `φ ∈ IAut R (FreeMetabelianLie R (Fin n)) 1` satisfies the linear relation
`(J(φ) - 1) *ᵥ X = 0` over `MvPolynomial (Fin n) R`. -/
theorem jacobianGL_sub_one_mulVec_X (φ : LieEquiv.IAut R (FreeMetabelianLie R (Fin n)) 1) :
    ((jacobianGL φ : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R)) - 1) *ᵥ MvPolynomial.X =
      0 := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, coe_jacobianGL, jacobian_apply,
    LieEquiv.coe_toLieHom, Matrix.one_apply, Pi.zero_apply]
  have hmem : (φ : FreeMetabelianLie R (Fin n) ≃ₗ⁅R⁆ _) (of R i) - of R i ∈
      derivedSeries R (FreeMetabelianLie R (Fin n)) 1 :=
    (LieEquiv.mem_IAut_iff.1 φ.2) (of R i)
  have heq : (∑ j : Fin n,
      (foxDeriv j ((φ : FreeMetabelianLie R (Fin n) ≃ₗ⁅R⁆ _) (of R i)) -
        if i = j then 1 else 0) * MvPolynomial.X j) =
      ∑ j : Fin n, foxDeriv j
        ((φ : FreeMetabelianLie R (Fin n) ≃ₗ⁅R⁆ _) (of R i) - of R i) * MvPolynomial.X j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [foxDeriv_sub, foxDeriv_of]
  rw [heq]; exact (equation_f1 _).1 hmem

/-- Passing to the transpose converts `jacobianGL` into a covariant injective group homomorphism
`jacobianTransposeHom` into `GL (Fin n) (MvPolynomial (Fin n) R)`, matching opposite composition
conventions for automorphisms. -/
theorem remark1_jacobianTransposeHom :
    Function.Injective (jacobianTransposeHom (R := R) (X := Fin n)) :=
  jacobianTransposeHom_injective

/-- For `2 ≤ n` over any nontrivial commutative ring `R`, `jacobianGL` is not surjective onto
`GL (Fin n) (MvPolynomial (Fin n) R)` because every matrix in its image satisfies
`(J(φ) - 1) *ᵥ X = 0`. -/
theorem remark1_jacobianGL_not_surjective [Nontrivial R] (hn : 2 ≤ n) :
    ¬ Function.Surjective (jacobianGL (R := R) (X := Fin n)) := by
  intro hsurj
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h10 : i₁ ≠ i₀ := by simp [i₀, i₁]
  let E : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R) :=
    Matrix.vecMulVec (Pi.single i₀ 1) (Pi.single i₁ 1)
  have hEE : E * E = 0 := by
    have hdot : (Pi.single i₁ (1 : MvPolynomial (Fin n) R) ⬝ᵥ Pi.single i₀ 1) = 0 := by simp [h10]
    rw [Matrix.vecMulVec_mul_vecMulVec, hdot, zero_smul, Matrix.vecMulVec_zero]
  let M : GL (Fin n) (MvPolynomial (Fin n) R) :=
    { val := 1 + E, inv := 1 - E
      val_inv := by rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hEE]; abel
      inv_val := by rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, hEE]; abel }
  obtain ⟨φ, hφ⟩ := hsurj M
  have hzero := congrFun (jacobianGL_sub_one_mulVec_X φ) i₀
  rw [hφ] at hzero
  have hEval : (((M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R)) - 1) *ᵥ MvPolynomial.X) i₀ =
      MvPolynomial.X i₁ := by
    change ((1 + E - 1) *ᵥ MvPolynomial.X) i₀ = MvPolynomial.X i₁
    rw [add_sub_cancel_left, Matrix.vecMulVec_mulVec]; simp
  rw [hEval] at hzero; exact MvPolynomial.X_ne_zero i₁ hzero

/-- For `n ≥ 1` over any commutative ring `R` with `(2 : R) ≠ 0`, `jacobianGL` is not surjective
onto `GL (Fin n) (MvPolynomial (Fin n) R)`, since `-1` does not lie in its image. -/
theorem remark1_jacobianGL_not_surjective_of_two_ne_zero [NeZero n] (h2 : (2 : R) ≠ 0) :
    ¬ Function.Surjective (jacobianGL (R := R) (X := Fin n)) := by
  intro hsurj
  let M : GL (Fin n) (MvPolynomial (Fin n) R) :=
    { val := -1, inv := -1, val_inv := by simp, inv_val := by simp }
  obtain ⟨φ, hφ⟩ := hsurj M
  have hzero := congrFun (jacobianGL_sub_one_mulVec_X φ) (0 : Fin n)
  rw [hφ] at hzero
  have hmul : ((-1 - 1 : MvPolynomial (Fin n) R) * MvPolynomial.X (0 : Fin n)) = 0 := by
    have hz0 : ((-1 - 1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R)) *ᵥ MvPolynomial.X) 0 =
        0 := hzero
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (0 : Fin n)
      (fun j _ hj ↦ by simp [Ne.symm hj]) (fun h0 ↦ absurd (Finset.mem_univ (0 : Fin n)) h0)] at hz0
    simpa [Matrix.one_apply] using hz0
  have hc := congrArg
    (fun p : MvPolynomial (Fin n) R ↦ p.coeff (0 + Finsupp.single (0 : Fin n) 1)) hmul
  rw [MvPolynomial.coeff_mul_X] at hc
  simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_neg, MvPolynomial.coeff_one, ↓reduceIte,
    AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hc
  exact h2 (by linear_combination -hc)

end Subsection2_2

/-! ### §2.3 Tame automorphisms and Lemma 2 -/

section Subsection2_3

variable {R : Type*} [CommRing R] {n : ℕ} [NeZero n]

/-- The Fox Jacobian of the elementary shear automorphism `shearAut f` (`f ∈ [M_n, M_n]` in the
generators `x₁, …, x_{n-1}`) equals `1 + e₀ ∂(f)`, with `∂₀(f) = 0`. -/
theorem jacobian_shearAut
    (f : ↥((derivedSeries R (FreeMetabelianLie R (Fin n)) 1 :
        LieSubalgebra R (FreeMetabelianLie R (Fin n))) ⊓
      LieSubalgebra.lieSpan R (FreeMetabelianLie R (Fin n))
        (FreeMetabelianLie.of R '' {j : Fin n | j ≠ 0}))) :
    FreeMetabelianLie.jacobian (FreeMetabelianLie.shearAut f).toLieHom =
      1 + Matrix.of (fun i j ↦
        (if i = 0 then (1 : MvPolynomial (Fin n) R) else 0) *
          FreeMetabelianLie.foxDeriv j (f : FreeMetabelianLie R (Fin n))) ∧
    FreeMetabelianLie.foxDeriv (0 : Fin n) (f : FreeMetabelianLie R (Fin n)) = 0 := by
  refine ⟨?_, FreeMetabelianLie.foxDeriv_zero_of_mem_shear_domain f⟩
  rw [FreeMetabelianLie.jacobian_shearAut]; congr 1
  apply Matrix.ext; intro i j; simp only [Matrix.of_apply]; split_ifs <;> simp

open FreeMetabelianLie

/-- For any linear automorphism `α ∈ GL (Fin n) R` and elementary shear `shearAut f`, the Jacobian
of the conjugate `α * shearAut f * α⁻¹` has the rank-`1` form `1 + vecMulVec Φ Ψ` with
`Ψ ⬝ᵥ Φ = 0` and `Ψ ⬝ᵥ X = 0`. -/
theorem lemma2_conj_shearAut (α : GL (Fin n) R)
    (f : ↥((derivedSeries R (FreeMetabelianLie R (Fin n)) 1 :
        LieSubalgebra R (FreeMetabelianLie R (Fin n))) ⊓
      LieSubalgebra.lieSpan R (FreeMetabelianLie R (Fin n)) (of R '' {j : Fin n | j ≠ 0}))) :
    jacobian (linearLieEquiv R (Fin n) α * shearAut f * (linearLieEquiv R (Fin n) α)⁻¹).toLieHom =
      1 + Matrix.vecMulVec (shearPhiVec α) (shearPsiVec α f) ∧
    shearPsiVec α f ⬝ᵥ shearPhiVec α = 0 ∧ shearPsiVec α f ⬝ᵥ MvPolynomial.X = 0 :=
  ⟨jacobian_conj_shearAut α f, dotProduct_shearPsiVec_shearPhiVec α f, dotProduct_shearPsiVec_X α f⟩

/-- Column-times-row matrix formulation of the conjugate shear Jacobian:
`J(α * shearAut f * α⁻¹) = 1 + replicateCol (Fin 1) Φ * replicateRow (Fin 1) Ψ`. -/
theorem lemma2_conj_shearAut_col_mul_row (α : GL (Fin n) R)
    (f : ↥((derivedSeries R (FreeMetabelianLie R (Fin n)) 1 :
        LieSubalgebra R (FreeMetabelianLie R (Fin n))) ⊓
      LieSubalgebra.lieSpan R (FreeMetabelianLie R (Fin n)) (of R '' {j : Fin n | j ≠ 0}))) :
    jacobian (linearLieEquiv R (Fin n) α * shearAut f * (linearLieEquiv R (Fin n) α)⁻¹).toLieHom =
      1 + Matrix.replicateCol (Fin 1) (shearPhiVec α) *
        Matrix.replicateRow (Fin 1) (shearPsiVec α f) := by
  rw [(lemma2_conj_shearAut α f).1]; congr 1
  apply Matrix.ext; intro i j; simp [Matrix.vecMulVec_apply, Matrix.mul_apply]

end Subsection2_3

/-! ### §2.4 Inner automorphisms and equation `(f3)` -/

section Subsection2_4

open FreeMetabelianLie

variable {R : Type*} [CommRing R] {n : ℕ}

/-- For every `z` in the derived ideal `[M_n, M_n]`, `(ad z)^2 = 0`, i.e., `⁅z, ⁅z, m⁆⁆ = 0` for all
`m ∈ M_n`. -/
theorem inner_ad_sq_eq_zero {z : FreeMetabelianLie R (Fin n)}
    (hz : z ∈ derivedSeries R (FreeMetabelianLie R (Fin n)) 1)
    (m : FreeMetabelianLie R (Fin n)) : ⁅z, ⁅z, m⁆⁆ = 0 :=
  ad_ad_eq_zero hz m

/-- For any `z ∈ [M_n, M_n]`, the Fox Jacobian of the inner exponential automorphism
`exp(ad z) = id + ad z` is `1 - Y ∂(z)`. -/
theorem equation_f3 {z : FreeMetabelianLie R (Fin n)}
    (hz : z ∈ derivedSeries R (FreeMetabelianLie R (Fin n)) 1) :
    jacobian (expAd hz).toLieHom = 1 - Matrix.vecMulVec MvPolynomial.X (fun j ↦ foxDeriv j z) :=
  jacobian_expAd hz

end Subsection2_4

/-! ### §2.5 Analysis of `[BN, Theorem 4]`: equations `(f4)`–`(f6)` and Remark 2 -/

section Subsection2_5

open FreeMetabelianLie

private lemma vecMulVec_mul_eq_smul {ι A : Type*} [Fintype ι] [CommRing A]
    (Φ₁ Ψ₁ Φ₂ Ψ₂ : ι → A) :
    Matrix.vecMulVec Φ₁ Ψ₁ * Matrix.vecMulVec Φ₂ Ψ₂ =
      (Ψ₁ ⬝ᵥ Φ₂) • Matrix.vecMulVec Φ₁ Ψ₂ := by
  rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul]

private lemma vecMul_smul_vecMulVec {ι A : Type*} [Fintype ι] [CommRing A]
    (u : ι → A) (c : A) (Φ Ψ : ι → A) :
    u ᵥ* (c • Matrix.vecMulVec Φ Ψ) = (c * (u ⬝ᵥ Φ)) • Ψ := by
  funext j
  simp only [Matrix.vecMul, dotProduct, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- In rank `n = 2`, every nontrivial inner exponential automorphism `exp(ad z)` (`z ≠ 0` in
`[M₂, M₂]`) is wild (`∉ TAut R (Fin 2)`). -/
theorem expAd_wild_fin_two {R : Type*} [CommRing R] {z : FreeMetabelianLie R (Fin 2)}
    (hz : z ∈ derivedSeries R (FreeMetabelianLie R (Fin 2)) 1) (hz0 : z ≠ 0) :
    expAd hz ∉ TAut R (Fin 2) :=
  expAd_not_mem_TAut_fin_two hz hz0

/-- If an inner exponential automorphism `exp(ad z)` of `FreeMetabelianLie R (Fin n)` (`n ≥ 1`) is
tame, its Jacobian `1 - Y ∂(z)` factors as a finite product of rank-`1` perturbations
`1 + vecMulVec Φ_k Ψ_k` from shear conjugates satisfying `Ψ_k ⬝ᵥ Φ_k = 0` and `Ψ_k ⬝ᵥ X = 0`. -/
theorem tame_expAd_implies_prod_vecMulVec_eq {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    {z : FreeMetabelianLie R (Fin n)}
    (hz : z ∈ derivedSeries R (FreeMetabelianLie R (Fin n)) 1)
    (htame : expAd hz ∈ TAut R (Fin n)) :
    ∃ l : List (GL (Fin n) R ×
        ↥((derivedSeries R (FreeMetabelianLie R (Fin n)) 1 :
            LieSubalgebra R (FreeMetabelianLie R (Fin n))) ⊓
          LieSubalgebra.lieSpan R (FreeMetabelianLie R (Fin n)) (of R '' {j : Fin n | j ≠ 0}))),
      (l.map fun p ↦ 1 + Matrix.vecMulVec (shearPhiVec p.1) (shearPsiVec p.1 p.2)).prod =
        1 - Matrix.vecMulVec MvPolynomial.X (fun j ↦ foxDeriv j z) ∧
      ∀ p ∈ l, shearPsiVec p.1 p.2 ⬝ᵥ shearPhiVec p.1 = 0 ∧
        shearPsiVec p.1 p.2 ⬝ᵥ MvPolynomial.X = 0 := by
  obtain ⟨l, hJ, horth⟩ :=
    jacobian_eq_list_prod_rankOne_of_mem_TAut_inter_IAut_one htame (expAd_mem_IAut_one hz)
  have hdef : (l.map fun p ↦ 1 + Matrix.vecMulVec (shearPhiVec p.1) (shearPsiVec p.1 p.2)) =
      (l.map fun p ↦ 1 + Matrix.of fun i j ↦ shearPhiVec p.1 i * shearPsiVec p.1 p.2 j) := rfl
  exact ⟨l, by rw [hdef, ← hJ, equation_f3 hz], horth⟩

/-- Three-factor expansion: if `(1 + Φ₁Ψ₁)(1 + Φ₂Ψ₂)(1 + Φ₃Ψ₃) = 1 - Y ∂(z)`, then subtracting `1`
yields `Φ₁Ψ₁ + Φ₂Ψ₂ + Φ₃Ψ₃ + λ₁₂ Φ₁Ψ₂ + λ₁₃ Φ₁Ψ₃ + λ₂₃ Φ₂Ψ₃ + (λ₁₂ * λ₂₃) Φ₁Ψ₃ = - Y ∂(z)`. -/
theorem equation_f5 {R : Type*} [CommRing R] {n : ℕ}
    (Φ₁ Ψ₁ Φ₂ Ψ₂ Φ₃ Ψ₃ : Fin n → MvPolynomial (Fin n) R) (z : FreeMetabelianLie R (Fin n))
    (hf4 : (1 + Matrix.vecMulVec Φ₁ Ψ₁) * (1 + Matrix.vecMulVec Φ₂ Ψ₂) *
        (1 + Matrix.vecMulVec Φ₃ Ψ₃) =
      1 - Matrix.vecMulVec MvPolynomial.X (fun j ↦ foxDeriv j z)) :
    Matrix.vecMulVec Φ₁ Ψ₁ + Matrix.vecMulVec Φ₂ Ψ₂ + Matrix.vecMulVec Φ₃ Ψ₃ +
      (Ψ₁ ⬝ᵥ Φ₂) • Matrix.vecMulVec Φ₁ Ψ₂ + (Ψ₁ ⬝ᵥ Φ₃) • Matrix.vecMulVec Φ₁ Ψ₃ +
      (Ψ₂ ⬝ᵥ Φ₃) • Matrix.vecMulVec Φ₂ Ψ₃ +
      ((Ψ₁ ⬝ᵥ Φ₂) * (Ψ₂ ⬝ᵥ Φ₃)) • Matrix.vecMulVec Φ₁ Ψ₃ =
      -Matrix.vecMulVec MvPolynomial.X (fun j ↦ foxDeriv j z) := by
  have hexp : (1 + Matrix.vecMulVec Φ₁ Ψ₁) * (1 + Matrix.vecMulVec Φ₂ Ψ₂) *
      (1 + Matrix.vecMulVec Φ₃ Ψ₃) =
      1 + (Matrix.vecMulVec Φ₁ Ψ₁ + Matrix.vecMulVec Φ₂ Ψ₂ + Matrix.vecMulVec Φ₃ Ψ₃ +
        (Ψ₁ ⬝ᵥ Φ₂) • Matrix.vecMulVec Φ₁ Ψ₂ + (Ψ₁ ⬝ᵥ Φ₃) • Matrix.vecMulVec Φ₁ Ψ₃ +
        (Ψ₂ ⬝ᵥ Φ₃) • Matrix.vecMulVec Φ₂ Ψ₃ +
        ((Ψ₁ ⬝ᵥ Φ₂) * (Ψ₂ ⬝ᵥ Φ₃)) • Matrix.vecMulVec Φ₁ Ψ₃) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Algebra.smul_mul_assoc, vecMulVec_mul_eq_smul, smul_smul]; abel
  rw [hexp, sub_eq_add_neg] at hf4
  exact add_left_cancel hf4

/-- Left-multiplying the expanded 3-factor equation by `Ψ₁` (using `Ψ₁ ⬝ᵥ Φ₁ = 0` and
`Ψ₁ ⬝ᵥ X = 0`) eliminates `Ψ₁` and yields `λ₁₂ • Ψ₂ + (λ₁₃ + λ₁₂ * λ₂₃) • Ψ₃ = 0`. -/
theorem equation_f6 {R : Type*} [CommRing R] {n : ℕ}
    (Φ₁ Ψ₁ Φ₂ Ψ₂ Φ₃ Ψ₃ : Fin n → MvPolynomial (Fin n) R) (z : FreeMetabelianLie R (Fin n))
    (h₁₁ : Ψ₁ ⬝ᵥ Φ₁ = 0) (hY₁ : Ψ₁ ⬝ᵥ MvPolynomial.X = 0)
    (hf5 : Matrix.vecMulVec Φ₁ Ψ₁ + Matrix.vecMulVec Φ₂ Ψ₂ + Matrix.vecMulVec Φ₃ Ψ₃ +
      (Ψ₁ ⬝ᵥ Φ₂) • Matrix.vecMulVec Φ₁ Ψ₂ + (Ψ₁ ⬝ᵥ Φ₃) • Matrix.vecMulVec Φ₁ Ψ₃ +
      (Ψ₂ ⬝ᵥ Φ₃) • Matrix.vecMulVec Φ₂ Ψ₃ +
      ((Ψ₁ ⬝ᵥ Φ₂) * (Ψ₂ ⬝ᵥ Φ₃)) • Matrix.vecMulVec Φ₁ Ψ₃ =
      -Matrix.vecMulVec MvPolynomial.X (fun j ↦ foxDeriv j z)) :
    (Ψ₁ ⬝ᵥ Φ₂) • Ψ₂ + ((Ψ₁ ⬝ᵥ Φ₃) + (Ψ₁ ⬝ᵥ Φ₂) * (Ψ₂ ⬝ᵥ Φ₃)) • Ψ₃ = 0 := by
  have hmul := congrArg (Matrix.vecMul Ψ₁) hf5
  simp only [Matrix.vecMul_add, Matrix.vecMul_neg, Matrix.vecMul_vecMulVec,
    vecMul_smul_vecMulVec, h₁₁, hY₁, mul_zero, zero_smul, neg_zero, add_zero, zero_add] at hmul
  rw [← hmul, add_smul, mul_comm (Ψ₂ ⬝ᵥ Φ₃) (Ψ₁ ⬝ᵥ Φ₂), add_assoc]

/-- Left-multiplying a matrix `M` first by `J(α)` and then by the row vector `ᾱ(∂f)` equals
left-multiplying `M` directly by `shearPsiVec α f = ᾱ(∂f) ᵥ* J(α)`. -/
theorem remark2_shearPsiVec_vecMul {R : Type*} [CommRing R] {n : ℕ} [NeZero n] (α : GL (Fin n) R)
    (f : ↥((derivedSeries R (FreeMetabelianLie R (Fin n)) 1 :
        LieSubalgebra R (FreeMetabelianLie R (Fin n))) ⊓
      LieSubalgebra.lieSpan R (FreeMetabelianLie R (Fin n)) (of R '' {j : Fin n | j ≠ 0})))
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R)) :
    shearPsiVec α f ᵥ* M =
      (fun k ↦ mvPolyEnd (linearLieEquiv R (Fin n) α).toLieHom (foxDeriv k f)) ᵥ*
        (jacobian (linearLieEquiv R (Fin n) α).toLieHom * M) := by
  have hpsi : shearPsiVec α f =
      (fun k ↦ mvPolyEnd (linearLieEquiv R (Fin n) α).toLieHom (foxDeriv k f)) ᵥ*
        jacobian (linearLieEquiv R (Fin n) α).toLieHom := by
    funext j
    simp only [shearPsiVec_apply, Matrix.vecMul, dotProduct, jacobian_linearLieEquiv_apply]
  rw [hpsi, Matrix.vecMul_vecMul]

end Subsection2_5

/-! ### §2.6 The mistake in `[BN]`: equations `(f7)`, `(f8)`, and explicit counterexample -/

section Subsection2_6

open FreeMetabelianLie

/-- Conjugation identity for unipotent rank-`1` perturbations: whenever `Ψ₁ ⬝ᵥ Φ₁ = 0`,
`(1 + Φ₁Ψ₁)(1 + Φ₂Ψ₂)(1 - Φ₁Ψ₁) = 1 + (Φ₂ + λ₁₂ Φ₁)(Ψ₂ - λ₂₁ Ψ₁)` with `λ_{ij} = Ψ_i ⬝ᵥ Φ_j`. -/
theorem rankOne_conjugation_identity {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A]
    (Φ₁ Ψ₁ Φ₂ Ψ₂ : ι → A) (h₁₁ : Ψ₁ ⬝ᵥ Φ₁ = 0) :
    (1 + Matrix.vecMulVec Φ₁ Ψ₁) * (1 + Matrix.vecMulVec Φ₂ Ψ₂) *
        (1 - Matrix.vecMulVec Φ₁ Ψ₁) =
      1 + Matrix.vecMulVec (Φ₂ + (Ψ₁ ⬝ᵥ Φ₂) • Φ₁) (Ψ₂ - (Ψ₂ ⬝ᵥ Φ₁) • Ψ₁) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Algebra.smul_mul_assoc, vecMulVec_mul_eq_smul, h₁₁, zero_smul]
  apply Matrix.ext; intro i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Matrix.zero_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Rewriting `(1 + Φ₁Ψ₁)(1 + Φ₂Ψ₂)(1 + Φ₃Ψ₃)` via the conjugated factor
`1 + (Φ₂ + λ₁₂ Φ₁)(Ψ₂ - λ₂₁ Ψ₁)` when `Ψ₁ ⬝ᵥ Φ₁ = 0` yields the identical 3-factor product. -/
theorem rankOne_conjugation_three_factor_eq {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A]
    (Φ₁ Ψ₁ Φ₂ Ψ₂ Φ₃ Ψ₃ : ι → A) (h₁₁ : Ψ₁ ⬝ᵥ Φ₁ = 0) :
    (1 + Matrix.vecMulVec (Φ₂ + (Ψ₁ ⬝ᵥ Φ₂) • Φ₁) (Ψ₂ - (Ψ₂ ⬝ᵥ Φ₁) • Ψ₁)) *
        (1 + Matrix.vecMulVec Φ₁ Ψ₁) * (1 + Matrix.vecMulVec Φ₃ Ψ₃) =
      (1 + Matrix.vecMulVec Φ₁ Ψ₁) * (1 + Matrix.vecMulVec Φ₂ Ψ₂) *
        (1 + Matrix.vecMulVec Φ₃ Ψ₃) := by
  rw [← rankOne_conjugation_identity Φ₁ Ψ₁ Φ₂ Ψ₂ h₁₁]
  have hinv : (1 - Matrix.vecMulVec Φ₁ Ψ₁) * (1 + Matrix.vecMulVec Φ₁ Ψ₁) = 1 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
      vecMulVec_mul_eq_smul, h₁₁, zero_smul, add_zero, add_sub_cancel_right]
  rw [Matrix.mul_assoc ((1 + Matrix.vecMulVec Φ₁ Ψ₁) * (1 + Matrix.vecMulVec Φ₂ Ψ₂)),
    hinv, Matrix.mul_one]

/-- Left-multiplying the expanded 3-factor equation by `Ψ₂` (using `Ψ₂ ⬝ᵥ Φ₂ = 0` and
`Ψ₂ ⬝ᵥ X = 0`) yields
`λ₂₁ • Ψ₁ + (λ₂₁ * λ₁₂) • Ψ₂ + (λ₂₃ + λ₂₁ * λ₁₃ + λ₂₁ * λ₁₂ * λ₂₃) • Ψ₃ = 0`. -/
theorem equation_f7 {R : Type*} [CommRing R] {n : ℕ}
    (Φ₁ Ψ₁ Φ₂ Ψ₂ Φ₃ Ψ₃ : Fin n → MvPolynomial (Fin n) R) (z : FreeMetabelianLie R (Fin n))
    (h₂₂ : Ψ₂ ⬝ᵥ Φ₂ = 0) (hY₂ : Ψ₂ ⬝ᵥ MvPolynomial.X = 0)
    (hf5 : Matrix.vecMulVec Φ₁ Ψ₁ + Matrix.vecMulVec Φ₂ Ψ₂ + Matrix.vecMulVec Φ₃ Ψ₃ +
      (Ψ₁ ⬝ᵥ Φ₂) • Matrix.vecMulVec Φ₁ Ψ₂ + (Ψ₁ ⬝ᵥ Φ₃) • Matrix.vecMulVec Φ₁ Ψ₃ +
      (Ψ₂ ⬝ᵥ Φ₃) • Matrix.vecMulVec Φ₂ Ψ₃ +
      ((Ψ₁ ⬝ᵥ Φ₂) * (Ψ₂ ⬝ᵥ Φ₃)) • Matrix.vecMulVec Φ₁ Ψ₃ =
      -Matrix.vecMulVec MvPolynomial.X (fun j ↦ foxDeriv j z)) :
    (Ψ₂ ⬝ᵥ Φ₁) • Ψ₁ + ((Ψ₂ ⬝ᵥ Φ₁) * (Ψ₁ ⬝ᵥ Φ₂)) • Ψ₂ +
      ((Ψ₂ ⬝ᵥ Φ₃) + (Ψ₂ ⬝ᵥ Φ₁) * (Ψ₁ ⬝ᵥ Φ₃) +
        (Ψ₂ ⬝ᵥ Φ₁) * (Ψ₁ ⬝ᵥ Φ₂) * (Ψ₂ ⬝ᵥ Φ₃)) • Ψ₃ = 0 := by
  have hmul := congrArg (Matrix.vecMul Ψ₂) hf5
  simp only [Matrix.vecMul_add, Matrix.vecMul_neg, Matrix.vecMul_vecMulVec,
    vecMul_smul_vecMulVec, h₂₂, hY₂, mul_zero, zero_smul, neg_zero, add_zero] at hmul
  rw [← hmul]; funext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Subtracting `λ₂₁` times the `Ψ₁`-row relation from the `Ψ₂`-row relation yields the corrected
reduced equation `λ₂₁ • Ψ₁ + λ₂₃ • Ψ₃ = 0`, retaining the extra summand `λ₂₁ • Ψ₁`. -/
theorem equation_f8 {R : Type*} [CommRing R] {n : ℕ}
    (Φ₁ Ψ₁ Φ₂ Ψ₂ Φ₃ Ψ₃ : Fin n → MvPolynomial (Fin n) R) (z : FreeMetabelianLie R (Fin n))
    (h₁₁ : Ψ₁ ⬝ᵥ Φ₁ = 0) (h₂₂ : Ψ₂ ⬝ᵥ Φ₂ = 0)
    (hY₁ : Ψ₁ ⬝ᵥ MvPolynomial.X = 0) (hY₂ : Ψ₂ ⬝ᵥ MvPolynomial.X = 0)
    (hf5 : Matrix.vecMulVec Φ₁ Ψ₁ + Matrix.vecMulVec Φ₂ Ψ₂ + Matrix.vecMulVec Φ₃ Ψ₃ +
      (Ψ₁ ⬝ᵥ Φ₂) • Matrix.vecMulVec Φ₁ Ψ₂ + (Ψ₁ ⬝ᵥ Φ₃) • Matrix.vecMulVec Φ₁ Ψ₃ +
      (Ψ₂ ⬝ᵥ Φ₃) • Matrix.vecMulVec Φ₂ Ψ₃ +
      ((Ψ₁ ⬝ᵥ Φ₂) * (Ψ₂ ⬝ᵥ Φ₃)) • Matrix.vecMulVec Φ₁ Ψ₃ =
      -Matrix.vecMulVec MvPolynomial.X (fun j ↦ foxDeriv j z)) :
    (Ψ₂ ⬝ᵥ Φ₁) • Ψ₁ + (Ψ₂ ⬝ᵥ Φ₃) • Ψ₃ = 0 := by
  have hf6 := equation_f6 Φ₁ Ψ₁ Φ₂ Ψ₂ Φ₃ Ψ₃ z h₁₁ hY₁ hf5
  have hf7 := equation_f7 Φ₁ Ψ₁ Φ₂ Ψ₂ Φ₃ Ψ₃ z h₂₂ hY₂ hf5
  funext j
  have h6j := congrFun hf6 j
  have h7j := congrFun hf7 j
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h6j h7j ⊢
  linear_combination h7j - (Ψ₂ ⬝ᵥ Φ₁) * h6j

/-- Left-multiplying the expanded 3-factor rank-`1` sum directly by Bahturin–Nabiyev's reduced row
`Ψ₂ - λ₂₁ • Ψ₁` (when `Ψ₁ ⬝ᵥ Φ₁ = 0` and `Ψ₂ ⬝ᵥ Φ₂ = 0`) equals `λ₂₁ • Ψ₁ + λ₂₃ • Ψ₃`. -/
theorem equation_f8_via_reduced_row {ι A : Type*} [Fintype ι] [CommRing A]
    (Φ₁ Ψ₁ Φ₂ Ψ₂ Φ₃ Ψ₃ : ι → A) (h₁₁ : Ψ₁ ⬝ᵥ Φ₁ = 0) (h₂₂ : Ψ₂ ⬝ᵥ Φ₂ = 0) :
    (Ψ₂ - (Ψ₂ ⬝ᵥ Φ₁) • Ψ₁) ᵥ*
      (Matrix.vecMulVec Φ₁ Ψ₁ + Matrix.vecMulVec Φ₂ Ψ₂ + Matrix.vecMulVec Φ₃ Ψ₃ +
        (Ψ₁ ⬝ᵥ Φ₂) • Matrix.vecMulVec Φ₁ Ψ₂ + (Ψ₁ ⬝ᵥ Φ₃) • Matrix.vecMulVec Φ₁ Ψ₃ +
        (Ψ₂ ⬝ᵥ Φ₃) • Matrix.vecMulVec Φ₂ Ψ₃ +
        ((Ψ₁ ⬝ᵥ Φ₂) * (Ψ₂ ⬝ᵥ Φ₃)) • Matrix.vecMulVec Φ₁ Ψ₃) =
      (Ψ₂ ⬝ᵥ Φ₁) • Ψ₁ + (Ψ₂ ⬝ᵥ Φ₃) • Ψ₃ := by
  have hsub : ∀ M : Matrix ι ι A,
      (Ψ₂ - (Ψ₂ ⬝ᵥ Φ₁) • Ψ₁) ᵥ* M = (Ψ₂ ᵥ* M) - (Ψ₂ ⬝ᵥ Φ₁) • (Ψ₁ ᵥ* M) := fun M ↦ by
    funext j
    simp [Matrix.vecMul, dotProduct, sub_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hsub]
  simp only [Matrix.vecMul_add, Matrix.vecMul_vecMulVec, vecMul_smul_vecMulVec, h₁₁, h₂₂,
    mul_zero, zero_smul, add_zero, zero_add]
  funext j; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-! #### Explicit counterexample on `FreeMetabelianLie R (Fin 3)` -/

/-- The commutator `[x₁, x₂]` (`0`-indexed in `Fin 3`) in the canonical shear domain of
`FreeMetabelianLie R (Fin 3)`. -/
noncomputable def bnShearElem (R : Type*) [CommRing R] :
    ↥((derivedSeries R (FreeMetabelianLie R (Fin 3)) 1 :
        LieSubalgebra R (FreeMetabelianLie R (Fin 3))) ⊓
      LieSubalgebra.lieSpan R (FreeMetabelianLie R (Fin 3)) (of R '' {j : Fin 3 | j ≠ 0})) :=
  ⟨⁅of R (1 : Fin 3), of R (2 : Fin 3)⁆,
    ⟨by
      rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
      exact LieSubmodule.lie_mem_lie trivial trivial,
     LieSubalgebra.lie_mem _
      (LieSubalgebra.subset_lieSpan ⟨(1 : Fin 3), by decide, rfl⟩)
      (LieSubalgebra.subset_lieSpan ⟨(2 : Fin 3), by decide, rfl⟩)⟩⟩

/-- Underlying Lie element of `bnShearElem R`. -/
@[simp] theorem coe_bnShearElem (R : Type*) [CommRing R] :
    (bnShearElem R : FreeMetabelianLie R (Fin 3)) = ⁅of R (1 : Fin 3), of R (2 : Fin 3)⁆ := by rfl

private lemma swap01Matrix_sq (R : Type*) [CommRing R] :
    (Matrix.of fun i j : Fin 3 ↦ if i = Equiv.swap (0 : Fin 3) 1 j then (1 : R) else 0) *
      (Matrix.of fun i j : Fin 3 ↦ if i = Equiv.swap (0 : Fin 3) 1 j then (1 : R) else 0) = 1 := by
  apply Matrix.ext; intro i j; simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (Equiv.swap (0 : Fin 3) 1 j)
    (fun k _ hk ↦ by simp [hk]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [Equiv.swap_apply_self]

/-- The coordinate-swap matrix `swap(0, 1)` in `GL (Fin 3) R` for the rank-`3` counterexample. -/
def bnSwap01GL (R : Type*) [CommRing R] : GL (Fin 3) R :=
  ⟨_, _, swap01Matrix_sq R, swap01Matrix_sq R⟩

/-- Matrix entries of `bnSwap01GL R`. -/
@[simp] theorem coe_bnSwap01GL_apply (R : Type*) [CommRing R] (i j : Fin 3) :
    (bnSwap01GL R : Matrix (Fin 3) (Fin 3) R) i j =
      if i = Equiv.swap (0 : Fin 3) 1 j then 1 else 0 := by rfl

/-- `bnSwap01GL R` is involutive (`(bnSwap01GL R)⁻¹ = bnSwap01GL R`). -/
@[simp] theorem bnSwap01GL_inv (R : Type*) [CommRing R] : (bnSwap01GL R)⁻¹ = bnSwap01GL R := by rfl

private lemma foxDeriv_bnShearElem {R : Type*} [CommRing R] (j : Fin 3) :
    foxDeriv j (bnShearElem R : FreeMetabelianLie R (Fin 3)) =
      if j = 1 then -MvPolynomial.X (2 : Fin 3)
      else if j = 2 then MvPolynomial.X (1 : Fin 3) else 0 := by
  rw [coe_bnShearElem, foxDeriv_lie, shmelkinHom_of, shmelkinHom_of, finsuppToMvPolynomial_single,
    finsuppToMvPolynomial_single, one_smul, one_smul, foxDeriv_of, foxDeriv_of]
  fin_cases j <;> simp

private lemma bnPsi1_apply {R : Type*} [CommRing R] (j : Fin 3) :
    shearPsiVec (1 : GL (Fin 3) R) (bnShearElem R) j =
      if j = 1 then -MvPolynomial.X (2 : Fin 3)
      else if j = 2 then MvPolynomial.X (1 : Fin 3) else 0 := by
  rw [shearPsiVec_apply]
  have hid : (linearLieEquiv R (Fin 3) 1).toLieHom = LieHom.id := by rw [map_one]; rfl
  rw [hid, mvPolyEnd_id]
  simp only [AlgHom.coe_id, id_eq, Units.val_one, Matrix.one_apply, foxDeriv_bnShearElem]
  fin_cases j <;> simp

private lemma bnPsi2_apply {R : Type*} [CommRing R] (j : Fin 3) :
    shearPsiVec (bnSwap01GL R) (bnShearElem R) j =
      if j = 0 then -MvPolynomial.X (2 : Fin 3)
      else if j = 2 then MvPolynomial.X (0 : Fin 3) else 0 := by
  have hmv : ∀ k : Fin 3,
      mvPolyEnd (linearLieEquiv R (Fin 3) (bnSwap01GL R)).toLieHom (MvPolynomial.X k) =
        MvPolynomial.X (Equiv.swap (0 : Fin 3) 1 k) := fun k ↦ by
    rw [mvPolyEnd_linearLieEquiv_X]; simp only [coe_bnSwap01GL_apply]
    rw [Finset.sum_eq_single (Equiv.swap (0 : Fin 3) 1 k)
      (fun m _ hm ↦ by simp [hm]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  rw [shearPsiVec_apply, Fin.sum_univ_three]
  simp only [foxDeriv_bnShearElem, Fin.isValue, show (0 : Fin 3) ≠ 1 by decide,
    show (0 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte, map_zero, map_neg,
    zero_mul, zero_add]
  rw [hmv 2, hmv 1]; simp only [coe_bnSwap01GL_apply, Equiv.swap_apply_def]; fin_cases j <;> simp

/-- Explicit counterexample to Bahturin–Nabiyev's triangular reduction step over any nontrivial
commutative ring `R`: for the two conjugate shear automorphisms of `FreeMetabelianLie R (Fin 3)`
associated to `(α₁ = 1, f₁ = [x₁, x₂])` and `(α₂ = swap(0, 1), f₂ = [x₁, x₂])`, the rank-`1`
vectors `(Φ₁, Ψ₁)` and `(Φ₂, Ψ₂)` satisfy `Ψ_i ⬝ᵥ Φ_i = 0` and `Ψ_i ⬝ᵥ X = 0` (`i = 1, 2`), yet
`λ₁₂ = Ψ₁ ⬝ᵥ Φ₂ ≠ 0`, `λ₂₁ = Ψ₂ ⬝ᵥ Φ₁ ≠ 0`, and the omitted summand `λ₂₁ • Ψ₁` is nonzero. -/
theorem bn_triangular_step_counterexample (R : Type*) [CommRing R] [Nontrivial R] :
    let Φ₁ := shearPhiVec (1 : GL (Fin 3) R)
    let Ψ₁ := shearPsiVec (1 : GL (Fin 3) R) (bnShearElem R)
    let Φ₂ := shearPhiVec (bnSwap01GL R)
    let Ψ₂ := shearPsiVec (bnSwap01GL R) (bnShearElem R)
    Ψ₁ ⬝ᵥ Φ₁ = 0 ∧ Ψ₁ ⬝ᵥ MvPolynomial.X = 0 ∧
    Ψ₂ ⬝ᵥ Φ₂ = 0 ∧ Ψ₂ ⬝ᵥ MvPolynomial.X = 0 ∧
    Ψ₁ ⬝ᵥ Φ₂ ≠ 0 ∧ Ψ₂ ⬝ᵥ Φ₁ ≠ 0 ∧ (Ψ₂ ⬝ᵥ Φ₁) • Ψ₁ ≠ 0 := by
  dsimp only
  have hphi1 : ∀ i : Fin 3, shearPhiVec (1 : GL (Fin 3) R) i = if i = 0 then 1 else 0 := fun i ↦ by
    rw [shearPhiVec_apply, inv_one, Units.val_one, Matrix.one_apply]; fin_cases i <;> simp
  have hphi2 : ∀ i : Fin 3, shearPhiVec (bnSwap01GL R) i = if i = 1 then 1 else 0 := fun i ↦ by
    rw [shearPhiVec_apply, bnSwap01GL_inv, coe_bnSwap01GL_apply]
    fin_cases i <;> simp [Equiv.swap_apply_def]
  have hlam12 : shearPsiVec (1 : GL (Fin 3) R) (bnShearElem R) ⬝ᵥ shearPhiVec (bnSwap01GL R) =
      -MvPolynomial.X (2 : Fin 3) := by
    rw [dotProduct, Fin.sum_univ_three, bnPsi1_apply, bnPsi1_apply, bnPsi1_apply,
      hphi2, hphi2, hphi2]; simp
  have hlam21 : shearPsiVec (bnSwap01GL R) (bnShearElem R) ⬝ᵥ shearPhiVec (1 : GL (Fin 3) R) =
      -MvPolynomial.X (2 : Fin 3) := by
    rw [dotProduct, Fin.sum_univ_three, bnPsi2_apply, bnPsi2_apply, bnPsi2_apply,
      hphi1, hphi1, hphi1]; simp
  refine ⟨dotProduct_shearPsiVec_shearPhiVec _ _, dotProduct_shearPsiVec_X _ _,
    dotProduct_shearPsiVec_shearPhiVec _ _, dotProduct_shearPsiVec_X _ _, ?_, ?_, ?_⟩
  · rw [hlam12, neg_ne_zero]; exact MvPolynomial.X_ne_zero (2 : Fin 3)
  · rw [hlam21, neg_ne_zero]; exact MvPolynomial.X_ne_zero (2 : Fin 3)
  · intro hzero
    have h1 := congrFun hzero (1 : Fin 3)
    rw [Pi.smul_apply, Pi.zero_apply, hlam21, bnPsi1_apply] at h1
    simp only [↓reduceIte, smul_eq_mul, neg_mul_neg] at h1
    have hc := congrArg (fun p : MvPolynomial (Fin 3) R ↦ p.coeff (Finsupp.single (2 : Fin 3) 2)) h1
    have hmon : MvPolynomial.X (2 : Fin 3) * MvPolynomial.X (2 : Fin 3) =
        (MvPolynomial.monomial (Finsupp.single (2 : Fin 3) 2) (1 : R)) := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← Finsupp.single_add]
    rw [hmon] at hc
    simp only [MvPolynomial.coeff_monomial, ↓reduceIte, AddMonoidAlgebra.coeff_zero,
      Finsupp.coe_zero, Pi.zero_apply] at hc
    exact one_ne_zero hc

end Subsection2_6

end Papers.arxiv_2401_07182

end
