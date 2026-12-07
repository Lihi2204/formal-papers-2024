module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ualbai Umirbaev, "Erroneous proofs of the
   wildness of some automorphisms of free metabelian Lie algebras", arXiv:2401.07182 (v2),
   https://arxiv.org/abs/2401.07182. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.FreeMetabelian.Defs
public import PaperLib.Algebra.Lie.FreeMetabelian.Jacobian
public import PaperLib.Algebra.Lie.FreeMetabelian.Shmelkin
public import PaperLib.Algebra.Lie.FreeMetabelian.Tame
public import Papers.arxiv_2401_07182.Section3Witness

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Section 3 (Part II): Rank-`4` Characteristic-`3` Obstruction

This module establishes the rank-`4` characteristic-`3` obstruction for the Özkurt–Ekici
automorphism `ψ` (`main.tex` line 455, `arXiv:2401.07182v2`): over
any field `K` of characteristic `3`, no tame automorphism `φ̄ ∈ TAut(M₄)` satisfies
`φ̄⁻¹ * ψ ∈ IAut₄(M₄)`.

## Main declarations

* `Papers.arxiv_2401_07182.not_exists_tame_approx_ozkurtEkiciPsi_fin_four_char_three`

## Source correspondence

* `main.tex` (`arXiv:2401.07182v2`), lines 424–460.

## Formalization Notes

* Line 455 cites `[BD93-2]` without characteristic hypothesis to claim the existence of a tame
  degree-`4` approximation `φ̄` to `ψ` for all `n ≥ 4`. While `Section3Witness` constructs `φ̄`
  for `n ≥ 5` (every characteristic) and `n = 4` when `char K ≠ 3`,
  `not_exists_tame_approx_ozkurtEkiciPsi_fin_four_char_three` refutes it for `(n = 4, CharP K 3)`.
-/

public section

open scoped DirectSum Matrix

namespace Papers.arxiv_2401_07182

open LieAlgebra

/-! ### 2. Obstruction in rank `4` and characteristic `3` -/

section CharThreeRankFourObstruction

open FreeMetabelianLie

private noncomputable def e4 (u : Fin 4) : Fin 4 →₀ ℕ := Finsupp.single u 1

@[simp]
private lemma e4_apply (u v : Fin 4) : e4 u v = if u = v then 1 else 0 := Finsupp.single_apply

private lemma degree_e4 (u : Fin 4) : (e4 u).degree = 1 := by
  change (Finsupp.single u 1).sum (fun _ e ↦ e) = 1; simp

private lemma sum_eq_degree (m : Fin 4 →₀ ℕ) : (m.sum fun _ e ↦ e) = m.degree := rfl

private lemma coeff_add_poly {K : Type*} [CommRing K] (p q : MvPolynomial (Fin 4) K)
    (m : Fin 4 →₀ ℕ) : (p + q).coeff m = p.coeff m + q.coeff m :=
  map_add (MvPolynomial.lcoeff K m) p q

private lemma coeff_sub_poly {K : Type*} [CommRing K] (p q : MvPolynomial (Fin 4) K)
    (m : Fin 4 →₀ ℕ) : (p - q).coeff m = p.coeff m - q.coeff m :=
  map_sub (MvPolynomial.lcoeff K m) p q

private lemma coeff_neg_poly {K : Type*} [CommRing K] (p : MvPolynomial (Fin 4) K)
    (m : Fin 4 →₀ ℕ) : (-p).coeff m = -p.coeff m := map_neg (MvPolynomial.lcoeff K m) p

private lemma coeff_zero_poly {K : Type*} [CommRing K] (m : Fin 4 →₀ ℕ) :
    (0 : MvPolynomial (Fin 4) K).coeff m = 0 := map_zero (MvPolynomial.lcoeff K m)

private lemma coeff_mul_X_e4 {K : Type*} [CommRing K] (p : MvPolynomial (Fin 4) K)
    (u : Fin 4) (m : Fin 4 →₀ ℕ) :
    (p * MvPolynomial.X u).coeff m = if u ∈ m.support then p.coeff (m - e4 u) else 0 :=
  MvPolynomial.coeff_mul_X' m u p

private lemma coeff_sub_e4_two {K : Type*} [CommRing K] (Q : MvPolynomial (Fin 4) K)
    (a b u : Fin 4) :
    (if u ∈ (e4 a + e4 b).support then Q.coeff ((e4 a + e4 b) - e4 u) else 0) =
      if u = b then Q.coeff (e4 a) else if u = a then Q.coeff (e4 b) else 0 := by
  by_cases hub : u = b
  · subst hub
    have hmem : u ∈ (e4 a + e4 u).support := by simp [Finsupp.mem_support_iff]
    rw [ite_eq_left hmem, ite_eq_left rfl, add_tsub_cancel_right]
  · rw [ite_eq_right hub]
    by_cases hua : u = a
    · subst hua
      have hmem : u ∈ (e4 u + e4 b).support := by simp [Finsupp.mem_support_iff]
      rw [ite_eq_left hmem, ite_eq_left rfl, add_tsub_cancel_left]
    · have hnot : u ∉ (e4 a + e4 b).support := by
        simp [Finsupp.mem_support_iff, Ne.symm hua, Ne.symm hub]
      rw [ite_eq_right hnot, ite_eq_right hua]

private lemma coeff_sub_e4_three {K : Type*} [CommRing K] (Q : MvPolynomial (Fin 4) K)
    (a b d u : Fin 4) :
    (if u ∈ (e4 a + e4 b + e4 d).support then Q.coeff ((e4 a + e4 b + e4 d) - e4 u) else 0) =
      if u = d then Q.coeff (e4 a + e4 b) else if u = b then Q.coeff (e4 a + e4 d) else
        if u = a then Q.coeff (e4 b + e4 d) else 0 := by
  by_cases hud : u = d
  · subst hud
    have hmem : u ∈ (e4 a + e4 b + e4 u).support := by simp [Finsupp.mem_support_iff]
    rw [ite_eq_left hmem, ite_eq_left rfl, add_tsub_cancel_right]
  · rw [ite_eq_right hud]
    by_cases hub : u = b
    · subst hub
      have hmem : u ∈ (e4 a + e4 u + e4 d).support := by simp [Finsupp.mem_support_iff]
      rw [ite_eq_left hmem, ite_eq_left rfl,
        show e4 a + e4 u + e4 d - e4 u = e4 a + e4 d by
          rw [show e4 a + e4 u + e4 d = (e4 a + e4 d) + e4 u by abel, add_tsub_cancel_right]]
    · rw [ite_eq_right hub]
      by_cases hua : u = a
      · subst hua
        have hmem : u ∈ (e4 u + e4 b + e4 d).support := by simp [Finsupp.mem_support_iff]
        rw [ite_eq_left hmem, ite_eq_left rfl,
          show e4 u + e4 b + e4 d - e4 u = e4 b + e4 d by
            rw [show e4 u + e4 b + e4 d = (e4 b + e4 d) + e4 u by abel, add_tsub_cancel_right]]
      · have hnot : u ∉ (e4 a + e4 b + e4 d).support := by
          simp [Finsupp.mem_support_iff, Ne.symm hua, Ne.symm hub, Ne.symm hud]
        rw [ite_eq_right hnot, ite_eq_right hua]

private lemma homogeneousComponent_mul {σ R : Type*} [CommRing R] (n : ℕ)
    (p q : MvPolynomial σ R) :
    MvPolynomial.homogeneousComponent n (p * q) =
      ∑ ij ∈ Finset.antidiagonal n,
        MvPolynomial.homogeneousComponent ij.1 p * MvPolynomial.homogeneousComponent ij.2 q := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => simp only [add_mul, map_add, hp₁, hp₂, ← Finset.sum_add_distrib]
  | monomial d₁ c₁ =>
    induction q using MvPolynomial.induction_on' with
    | add q₁ q₂ hq₁ hq₂ => simp only [mul_add, map_add, hq₁, hq₂, ← Finset.sum_add_distrib]
    | monomial d₂ c₂ =>
      rw [MvPolynomial.monomial_mul_monomial,
        MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_monomial _ rfl)]
      simp_rw [MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_monomial _ rfl)]
      by_cases hdeg : n = (d₁ + d₂).degree
      · rw [ite_eq_left hdeg, Finset.sum_eq_single (d₁.degree, d₂.degree)]
        · simp [MvPolynomial.monomial_mul_monomial]
        · intro ij _ hij
          by_cases h1 : ij.1 = d₁.degree
          · have h2 : ij.2 ≠ d₂.degree := fun h2 ↦ hij (Prod.ext h1 h2); simp [h1, h2]
          · simp [h1]
        · intro hmem; exfalso; apply hmem
          rw [Finset.mem_antidiagonal, ← map_add Finsupp.degree, hdeg]
      · rw [ite_eq_right hdeg]
        refine (Finset.sum_eq_zero fun ij hij ↦ ?_).symm
        by_cases h1 : ij.1 = d₁.degree
        · have h2 : ij.2 ≠ d₂.degree := fun h2 ↦ hdeg
            (by rw [map_add Finsupp.degree, ← h1, ← h2, Finset.mem_antidiagonal.1 hij])
          simp [h1, h2]
        · simp [h1]

private noncomputable def matHomog {K : Type*} [CommRing K] (d : ℕ)
    (P : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K)) :
    Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K) :=
  P.map (MvPolynomial.homogeneousComponent d)

private lemma matHomog_zero_mat {K : Type*} [CommRing K] (d : ℕ) :
    matHomog d (0 : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K)) = 0 := by
  apply Matrix.ext; intro i j; simp [matHomog]

private lemma matHomog_add {K : Type*} [CommRing K] (d : ℕ)
    (P Q : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K)) :
    matHomog d (P + Q) = matHomog d P + matHomog d Q := by
  apply Matrix.ext; intro i j; simp [matHomog, map_add]

private lemma matHomog_mul {K : Type*} [CommRing K] (d : ℕ)
    (P Q : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K)) :
    matHomog d (P * Q) = ∑ uv ∈ Finset.antidiagonal d, matHomog uv.1 P * matHomog uv.2 Q := by
  apply Matrix.ext; intro i j
  simp only [matHomog, Matrix.map_apply, Matrix.mul_apply, map_sum, homogeneousComponent_mul,
    Matrix.sum_apply]
  exact Finset.sum_comm

private lemma matHomog_zero_mul_of_zero {K : Type*} [CommRing K]
    {P Q : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K)} (hP : matHomog 0 P = 0) :
    matHomog 0 (P * Q) = 0 := by
  rw [matHomog_mul, show Finset.antidiagonal 0 = {(0, 0)} by decide, Finset.sum_singleton,
    hP, zero_mul]

private lemma matHomog_one_mul_of_zero {K : Type*} [CommRing K]
    {P Q : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K)}
    (hP : matHomog 0 P = 0) (hQ : matHomog 0 Q = 0) : matHomog 1 (P * Q) = 0 := by
  rw [matHomog_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide]; simp [hP, hQ]

private lemma matHomog_two_mul_of_zero {K : Type*} [CommRing K]
    {P Q : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K)}
    (hP : matHomog 0 P = 0) (hQ : matHomog 0 Q = 0) :
    matHomog 2 (P * Q) = matHomog 1 P * matHomog 1 Q := by
  rw [matHomog_mul, show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide]; simp [hP, hQ]

private lemma matHomog_three_mul_of_zero {K : Type*} [CommRing K]
    {P Q : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K)}
    (hP : matHomog 0 P = 0) (hQ : matHomog 0 Q = 0) :
    matHomog 3 (P * Q) = matHomog 1 P * matHomog 2 Q + matHomog 2 P * matHomog 1 Q := by
  rw [matHomog_mul, show Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} by decide]
  simp [hP, hQ, add_comm]

private noncomputable def matDivCol {K : Type*} [CommRing K]
    (P : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K)) (c : Fin 4) : MvPolynomial (Fin 4) K :=
  ∑ r : Fin 4, MvPolynomial.pderiv r (P r c)

private noncomputable def modThreeInvI123 {K : Type*} [CommRing K]
    (P : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K)) : K :=
  (matDivCol P 2).coeff (e4 1 + e4 3) - (matDivCol P 1).coeff (e4 2 + e4 3)

private lemma modThreeInvI123_zero {K : Type*} [CommRing K] :
    modThreeInvI123 (0 : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K)) = 0 := by
  simp [modThreeInvI123, matDivCol]

private lemma modThreeInvI123_add {K : Type*} [CommRing K]
    (P Q : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K)) :
    modThreeInvI123 (P + Q) = modThreeInvI123 P + modThreeInvI123 Q := by
  unfold modThreeInvI123 matDivCol
  simp only [Matrix.add_apply, map_add, Finset.sum_add_distrib, coeff_add_poly]; ring

private lemma modThreeInvI123_sub {K : Type*} [CommRing K]
    (P Q : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K)) :
    modThreeInvI123 (P - Q) = modThreeInvI123 P - modThreeInvI123 Q := by
  unfold modThreeInvI123 matDivCol
  simp only [Matrix.sub_apply, map_sub, Finset.sum_sub_distrib, coeff_sub_poly]; ring

private lemma modThreeInvI123_eq_coeff {K : Type*} [CommRing K]
    (P : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K)) :
    modThreeInvI123 P =
      ((P 0 2).coeff (e4 0 + e4 1 + e4 3) + (2 : K) * (P 1 2).coeff (e4 1 + e4 1 + e4 3) +
       (P 2 2).coeff (e4 1 + e4 2 + e4 3) + (2 : K) * (P 3 2).coeff (e4 1 + e4 3 + e4 3)) -
      ((P 0 1).coeff (e4 0 + e4 2 + e4 3) + (P 1 1).coeff (e4 1 + e4 2 + e4 3) +
       (2 : K) * (P 2 1).coeff (e4 2 + e4 2 + e4 3) +
       (2 : K) * (P 3 1).coeff (e4 2 + e4 3 + e4 3)) := by
  unfold modThreeInvI123 matDivCol
  simp only [Fin.sum_univ_four, coeff_add_poly, MvPolynomial.coeff_pderiv, Finsupp.add_apply,
    e4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  have hm02 : e4 1 + e4 3 + Finsupp.single (0 : Fin 4) 1 = e4 0 + e4 1 + e4 3 := by
    change e4 1 + e4 3 + e4 0 = _; abel
  have hm12 : e4 1 + e4 3 + Finsupp.single (1 : Fin 4) 1 = e4 1 + e4 1 + e4 3 := by
    change e4 1 + e4 3 + e4 1 = _; abel
  have hm22 : e4 1 + e4 3 + Finsupp.single (2 : Fin 4) 1 = e4 1 + e4 2 + e4 3 := by
    change e4 1 + e4 3 + e4 2 = _; abel
  have hm32 : e4 1 + e4 3 + Finsupp.single (3 : Fin 4) 1 = e4 1 + e4 3 + e4 3 := rfl
  have hm01 : e4 2 + e4 3 + Finsupp.single (0 : Fin 4) 1 = e4 0 + e4 2 + e4 3 := by
    change e4 2 + e4 3 + e4 0 = _; abel
  have hm11 : e4 2 + e4 3 + Finsupp.single (1 : Fin 4) 1 = e4 1 + e4 2 + e4 3 := by
    change e4 2 + e4 3 + e4 1 = _; abel
  have hm21 : e4 2 + e4 3 + Finsupp.single (2 : Fin 4) 1 = e4 2 + e4 2 + e4 3 := by
    change e4 2 + e4 3 + e4 2 = _; abel
  have hm31 : e4 2 + e4 3 + Finsupp.single (3 : Fin 4) 1 = e4 2 + e4 3 + e4 3 := rfl
  rw [hm02, hm12, hm22, hm32, hm01, hm11, hm21, hm31]; ring

private lemma modThreeInvI123_matHomog_three {K : Type*} [CommRing K]
    (P : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K)) :
    modThreeInvI123 (matHomog 3 P) = modThreeInvI123 P := by
  rw [modThreeInvI123_eq_coeff, modThreeInvI123_eq_coeff]
  simp only [matHomog, Matrix.map_apply, MvPolynomial.coeff_homogeneousComponent, map_add,
    degree_e4, Nat.reduceAdd, ↓reduceIte]

private abbrev ShearDom4 (K : Type*) [CommRing K] :=
  ↥((LieAlgebra.derivedSeries K (FreeMetabelianLie K (Fin 4)) 1 :
      LieSubalgebra K (FreeMetabelianLie K (Fin 4))) ⊓
    LieSubalgebra.lieSpan K (FreeMetabelianLie K (Fin 4))
      (of K '' {j : Fin 4 | j ≠ 0}))

private lemma pderiv_zero_foxDeriv_of_mem_shear_domain {K : Type*} [CommRing K]
    (g : ShearDom4 K) (k : Fin 4) :
    MvPolynomial.pderiv (0 : Fin 4) (foxDeriv k (g : FreeMetabelianLie K (Fin 4))) = 0 := by
  let S : LieSubalgebra K (FreeMetabelianLie K (Fin 4)) :=
    { carrier := {h | MvPolynomial.pderiv (0 : Fin 4)
          (finsuppToMvPolynomial K (Fin 4) (shmelkinHom K (Fin 4) h).yPart) = 0 ∧
        ∀ m : Fin 4, MvPolynomial.pderiv (0 : Fin 4) (foxDeriv m h) = 0}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ ⟨by
        change MvPolynomial.pderiv 0 (finsuppToMvPolynomial K (Fin 4)
          (shmelkinHom K (Fin 4) (a + b)).yPart) = 0
        rw [map_add, LieAlgebra.ShmelkinWreath.add_yPart, map_add, map_add, ha.1, hb.1, add_zero],
        fun m ↦ by
          change MvPolynomial.pderiv 0 (foxDeriv m (a + b)) = 0
          rw [foxDeriv_add, map_add, ha.2 m, hb.2 m, add_zero]⟩
      smul_mem' := fun r {a} ha ↦ ⟨by
        change MvPolynomial.pderiv 0 (finsuppToMvPolynomial K (Fin 4)
          (shmelkinHom K (Fin 4) (r • a)).yPart) = 0
        rw [map_smul, LieAlgebra.ShmelkinWreath.smul_yPart, map_smul,
          (MvPolynomial.pderiv (0 : Fin 4)).map_smul, ha.1, smul_zero],
        fun m ↦ by
          change MvPolynomial.pderiv 0 (foxDeriv m (r • a)) = 0
          rw [foxDeriv_smul, (MvPolynomial.pderiv (0 : Fin 4)).map_smul, ha.2 m, smul_zero]⟩
      lie_mem' := fun {a b} ha hb ↦ ⟨by
        change MvPolynomial.pderiv 0 (finsuppToMvPolynomial K (Fin 4)
          (shmelkinHom K (Fin 4) ⁅a, b⁆).yPart) = 0
        rw [LieHom.map_lie, LieAlgebra.ShmelkinWreath.lie_yPart, map_zero, map_zero],
        fun m ↦ by
          change MvPolynomial.pderiv 0 (foxDeriv m ⁅a, b⁆) = 0
          rw [foxDeriv_lie, map_sub, Derivation.leibniz, Derivation.leibniz]
          simp [ha.1, hb.1, ha.2 m, hb.2 m]⟩ }
  have hle : LieSubalgebra.lieSpan K (FreeMetabelianLie K (Fin 4))
      (of K '' {j : Fin 4 | j ≠ 0}) ≤ S := by
    rw [LieSubalgebra.lieSpan_le]
    rintro _ ⟨j, hj, rfl⟩
    refine ⟨?_, fun m ↦ ?_⟩
    · simp only [shmelkinHom_of, finsuppToMvPolynomial_single, one_smul, MvPolynomial.pderiv_X]
      exact Pi.single_eq_of_ne' hj.symm 1
    · rw [foxDeriv_of]; split_ifs <;> simp
  exact (hle g.2.2).2 k

private lemma sum_shearPhi_pderiv_shearPsiVec {K : Type*} [CommRing K] (α : GL (Fin 4) K)
    (g : ShearDom4 K) (j : Fin 4) :
    ∑ r : Fin 4, (((α⁻¹ : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K) 0 r) •
      MvPolynomial.pderiv r (shearPsiVec α g j) = 0 := by
  let c : Fin 4 → K := fun r ↦ ((α⁻¹ : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K) 0 r
  let D : Derivation K (MvPolynomial (Fin 4) K) (MvPolynomial (Fin 4) K) :=
    ∑ r : Fin 4, c r • MvPolynomial.pderiv r
  let E := mvPolyEnd (linearLieEquiv K (Fin 4) α).toLieHom
  have hD_C : ∀ a : K, D (MvPolynomial.C a) = 0 := fun a ↦ by
    rw [← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap]
  have hchain : ∀ q : MvPolynomial (Fin 4) K, D (E q) = E (MvPolynomial.pderiv 0 q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simp [E, ← MvPolynomial.algebraMap_eq]
    | add p₁ p₂ hp₁ hp₂ => simp [map_add, hp₁, hp₂]
    | mul_X p m hp =>
      have hX : D (E (MvPolynomial.X m)) = E (MvPolynomial.pderiv 0 (MvPolynomial.X m)) := by
        rw [show E (MvPolynomial.X m) =
          ∑ s : Fin 4, MvPolynomial.C ((α : Matrix (Fin 4) (Fin 4) K) s m) * MvPolynomial.X s from
            mvPolyEnd_linearLieEquiv_X α m]
        have hD_apply : ∀ p : MvPolynomial (Fin 4) K,
            D p = ∑ r : Fin 4, c r • MvPolynomial.pderiv r p := fun p ↦ by
          change D.toLinearMap p = _
          rw [show D.toLinearMap = ∑ r : Fin 4, (c r • MvPolynomial.pderiv r).toLinearMap from
            Derivation.coe_sum_linearMap _ _, LinearMap.sum_apply]
          rfl
        have hlhs : D (∑ s : Fin 4,
            MvPolynomial.C ((α : Matrix (Fin 4) (Fin 4) K) s m) * MvPolynomial.X s) =
            MvPolynomial.C (∑ r : Fin 4, c r * (α : Matrix (Fin 4) (Fin 4) K) r m) := by
          rw [hD_apply, map_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [map_sum]
          have hsum_s : (∑ s : Fin 4,
              (MvPolynomial.pderiv r)
                (MvPolynomial.C ((α : Matrix (Fin 4) (Fin 4) K) s m) * MvPolynomial.X s)) =
              MvPolynomial.C ((α : Matrix (Fin 4) (Fin 4) K) r m) := by
            rw [Finset.sum_eq_single r]
            · rw [← MvPolynomial.smul_eq_C_mul, (MvPolynomial.pderiv r).map_smul,
                MvPolynomial.pderiv_X_self, MvPolynomial.smul_eq_C_mul, mul_one]
            · intro s _ hsr
              rw [← MvPolynomial.smul_eq_C_mul, (MvPolynomial.pderiv r).map_smul,
                MvPolynomial.pderiv_X_of_ne hsr, smul_zero]
            · intro hr; exact absurd (Finset.mem_univ r) hr
          rw [hsum_s, MvPolynomial.smul_eq_C_mul, ← map_mul]
        rw [hlhs]
        have hmul : (∑ r : Fin 4, c r * (α : Matrix (Fin 4) (Fin 4) K) r m) =
            (((α⁻¹ * α : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K) 0 m) := by
          rw [Units.val_mul, Matrix.mul_apply]
        rw [hmul, inv_mul_cancel, Units.val_one, Matrix.one_apply]
        by_cases hm : (0 : Fin 4) = m
        · subst hm; simp
        · simp [hm]
      rw [map_mul, Derivation.leibniz, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, map_mul, map_mul, hp, hX]
  change D (shearPsiVec α g j) = 0
  rw [shearPsiVec_apply, map_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [Derivation.leibniz, hD_C, smul_zero, zero_add, smul_eq_mul, hchain,
    pderiv_zero_foxDeriv_of_mem_shear_domain g k, map_zero, mul_zero]

private lemma shearPsiVec_coeff_zero {K : Type*} [CommRing K] (α : GL (Fin 4) K)
    (g : ShearDom4 K) (j : Fin 4) :
    (shearPsiVec α g j).coeff 0 = 0 := by
  have h1 : ∑ i : Fin 4,
      ((α⁻¹ : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K) 0 i *
        (α : Matrix (Fin 4) (Fin 4) K) i 0 = 1 := by
    have hmul : (((α⁻¹ * α : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K) 0 0) = 1 := by
      rw [inv_mul_cancel, Units.val_one, Matrix.one_apply_eq]
    rwa [Units.val_mul, Matrix.mul_apply] at hmul
  have h0 : ∀ i : Fin 4, ((α⁻¹ : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K) 0 i *
      (shearPsiVec α g j).coeff 0 = 0 := fun i ↦ by
    have hc := coeff_jacobian_sub_one_eq_zero_of_mem_IAut (by decide : 1 ≤ 1)
      (conj_shearAut_mem_IAut_one α g) i j 0 (by simp)
    rw [jacobian_conj_shearAut, add_sub_cancel_left, Matrix.of_apply, shearPhiVec_apply,
      MvPolynomial.coeff_C_mul] at hc
    exact hc
  calc (shearPsiVec α g j).coeff 0
    _ = (∑ i : Fin 4, ((α⁻¹ : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K) 0 i *
          (α : Matrix (Fin 4) (Fin 4) K) i 0) * (shearPsiVec α g j).coeff 0 := by
        rw [h1, one_mul]
    _ = ∑ i : Fin 4, (α : Matrix (Fin 4) (Fin 4) K) i 0 *
          (((α⁻¹ : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K) 0 i *
            (shearPsiVec α g j).coeff 0) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = 0 := Finset.sum_eq_zero fun i _ ↦ by rw [h0 i, mul_zero]

private noncomputable def rankOneShearZ {K : Type*} [CommRing K] (α : GL (Fin 4) K)
    (g : ShearDom4 K) : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K) :=
  Matrix.of fun i j ↦ shearPhiVec α i * shearPsiVec α g j

private lemma matHomog_rankOneShearZ {K : Type*} [CommRing K] (d : ℕ) (α : GL (Fin 4) K)
    (g : ShearDom4 K) :
    matHomog d (rankOneShearZ α g) =
      Matrix.of fun i j ↦
        shearPhiVec α i * MvPolynomial.homogeneousComponent d (shearPsiVec α g j) := by
  apply Matrix.ext; intro i j
  simp [matHomog, rankOneShearZ, shearPhiVec_apply, MvPolynomial.homogeneousComponent_C_mul]

private lemma matHomog_zero_rankOneShearZ {K : Type*} [CommRing K] (α : GL (Fin 4) K)
    (g : ShearDom4 K) : matHomog 0 (rankOneShearZ α g) = 0 := by
  apply Matrix.ext; intro i j
  rw [matHomog_rankOneShearZ, Matrix.of_apply, Matrix.zero_apply,
    MvPolynomial.homogeneousComponent_zero, shearPsiVec_coeff_zero, map_zero, mul_zero]

private lemma homog_dot_shearPhi_eq_zero {K : Type*} [CommRing K] (d : ℕ) (α : GL (Fin 4) K)
    (g : ShearDom4 K) :
    ∑ k : Fin 4,
      MvPolynomial.homogeneousComponent d (shearPsiVec α g k) * shearPhiVec α k = 0 := by
  have hdot := congrArg (MvPolynomial.homogeneousComponent d)
    (dotProduct_shearPsiVec_shearPhiVec α g)
  change MvPolynomial.homogeneousComponent d
    (∑ k : Fin 4, shearPsiVec α g k * shearPhiVec α k) = _ at hdot
  rw [map_sum, map_zero] at hdot
  rw [← hdot]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [shearPhiVec_apply, mul_comm (shearPsiVec α g k), MvPolynomial.homogeneousComponent_C_mul,
    mul_comm]

private lemma matHomog_rankOneShearZ_mul {K : Type*} [CommRing K] (d₁ d₂ : ℕ) (α : GL (Fin 4) K)
    (g : ShearDom4 K) :
    matHomog d₁ (rankOneShearZ α g) * matHomog d₂ (rankOneShearZ α g) = 0 := by
  apply Matrix.ext; intro i j
  rw [matHomog_rankOneShearZ, matHomog_rankOneShearZ]
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
  calc ∑ k : Fin 4, (shearPhiVec α i * MvPolynomial.homogeneousComponent d₁ (shearPsiVec α g k)) *
        (shearPhiVec α k * MvPolynomial.homogeneousComponent d₂ (shearPsiVec α g j))
    _ = shearPhiVec α i *
        (∑ k : Fin 4, MvPolynomial.homogeneousComponent d₁ (shearPsiVec α g k) * shearPhiVec α k) *
        MvPolynomial.homogeneousComponent d₂ (shearPsiVec α g j) := by
        rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = 0 := by rw [homog_dot_shearPhi_eq_zero, mul_zero, zero_mul]

private lemma trace_matHomog_rankOneShearZ {K : Type*} [CommRing K] (d : ℕ) (α : GL (Fin 4) K)
    (g : ShearDom4 K) : Matrix.trace (matHomog d (rankOneShearZ α g)) = 0 := by
  rw [matHomog_rankOneShearZ]
  change ∑ k : Fin 4,
    shearPhiVec α k * MvPolynomial.homogeneousComponent d (shearPsiVec α g k) = 0
  simpa [mul_comm] using homog_dot_shearPhi_eq_zero d α g

private lemma matHomog_rankOneShearZ_mulVec_X {K : Type*} [CommRing K] (d : ℕ) (α : GL (Fin 4) K)
    (g : ShearDom4 K) : matHomog d (rankOneShearZ α g) *ᵥ MvPolynomial.X = 0 := by
  funext i
  rw [matHomog_rankOneShearZ]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
  have hX := congrArg (MvPolynomial.homogeneousComponent (d + 1)) (dotProduct_shearPsiVec_X α g)
  change MvPolynomial.homogeneousComponent (d + 1)
    (∑ k : Fin 4, shearPsiVec α g k * MvPolynomial.X k) = _ at hX
  rw [map_sum, map_zero] at hX
  have hsum : (∑ k : Fin 4,
      MvPolynomial.homogeneousComponent d (shearPsiVec α g k) * MvPolynomial.X k) = 0 := by
    rw [← hX]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(MvPolynomial.isHomogeneous_X K k).homogeneousComponent_mul_right]
    simp
  calc ∑ k : Fin 4, shearPhiVec α i *
        MvPolynomial.homogeneousComponent d (shearPsiVec α g k) * MvPolynomial.X k
    _ = shearPhiVec α i * ∑ k : Fin 4,
        MvPolynomial.homogeneousComponent d (shearPsiVec α g k) * MvPolynomial.X k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = 0 := by rw [hsum, mul_zero]

private lemma modThreeInvI123_matHomog_three_rankOneShearZ {K : Type*} [CommRing K]
    (α : GL (Fin 4) K) (g : ShearDom4 K) :
    modThreeInvI123 (matHomog 3 (rankOneShearZ α g)) = 0 := by
  rw [modThreeInvI123_matHomog_three]
  have hdiv : ∀ c : Fin 4, matDivCol (rankOneShearZ α g) c = 0 := fun c ↦ by
    unfold matDivCol rankOneShearZ
    have hterm : ∀ r : Fin 4, MvPolynomial.pderiv r (shearPhiVec α r * shearPsiVec α g c) =
        (((α⁻¹ : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K) 0 r) •
          MvPolynomial.pderiv r (shearPsiVec α g c) := fun r ↦ by
      rw [shearPhiVec_apply, ← MvPolynomial.smul_eq_C_mul, (MvPolynomial.pderiv r).map_smul]
    simp only [Matrix.of_apply, hterm]
    exact sum_shearPhi_pderiv_shearPsiVec α g c
  simp [modThreeInvI123, hdiv]

private noncomputable def cubicG {K : Type*} [CommRing K]
    (A : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K)) : K :=
  let s (r a b : Fin 4) : K := (A r a).coeff (e4 b);
  -(s 0 0 1 * s 0 0 1 * s 1 2 3) + s 0 0 1 * s 0 0 2 * s 0 0 3 - s 0 0 1 * s 0 0 2 * s 1 1 3 -
    s 0 0 1 * s 0 0 3 * s 1 1 2 + s 0 0 1 * s 0 2 3 * s 1 0 1 + s 0 0 1 * s 0 2 3 * s 2 0 2 +
    s 0 0 2 * s 0 0 2 * s 2 1 3 - s 0 0 2 * s 0 0 3 * s 2 1 2 - s 0 0 2 * s 0 1 3 * s 1 0 1 -
    s 0 0 2 * s 0 1 3 * s 2 0 2 - s 0 0 3 * s 0 1 2 * s 1 0 1 - s 0 0 3 * s 0 1 3 * s 3 0 2 -
    s 0 0 3 * s 1 1 2 * s 2 1 2 - s 0 0 3 * s 1 1 3 * s 3 1 2 - s 0 1 2 * s 1 0 1 * s 1 1 3 -
    s 0 1 2 * s 1 0 2 * s 2 1 3 + s 0 1 2 * s 1 1 3 * s 2 0 2 - s 0 1 2 * s 1 2 3 * s 2 0 1 -
    s 0 1 3 * s 1 0 1 * s 1 1 2 + s 0 1 3 * s 1 0 2 * s 2 1 2 + s 0 1 3 * s 1 1 2 * s 2 0 2 -
    s 0 1 3 * s 1 1 3 * s 3 0 2 + s 0 1 3 * s 1 2 3 * s 3 0 1 + s 0 2 3 * s 1 0 1 * s 2 1 2 +
    s 0 2 3 * s 1 1 2 * s 2 0 1 - s 0 2 3 * s 1 1 3 * s 3 0 1 - s 0 2 3 * s 2 0 2 * s 2 1 2 -
    s 0 2 3 * s 2 1 3 * s 3 0 2 + s 1 1 2 * s 1 1 2 * s 2 1 3 + s 1 1 2 * s 1 1 3 * s 2 1 2 -
    s 1 1 3 * s 1 1 3 * s 3 1 2 - s 1 2 3 * s 2 1 2 * s 2 1 2 - s 1 2 3 * s 2 1 3 * s 3 1 2

private lemma cubicG_zero {K : Type*} [CommRing K] :
    cubicG (0 : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K)) = 0 := by simp [cubicG]

private lemma cubicG_rankOneShearZ_eq_zero {K : Type*} [CommRing K] [CharP K 3]
    (α : GL (Fin 4) K) (g : ShearDom4 K) :
    cubicG (matHomog 1 (rankOneShearZ α g)) = 0 := by
  have h3 : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  set c : Fin 4 → K := fun r ↦ ((α⁻¹ : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K) 0 r
  set ψ₁ : Fin 4 → MvPolynomial (Fin 4) K :=
    fun j ↦ MvPolynomial.homogeneousComponent 1 (shearPsiVec α g j)
  have hentry : ∀ r a b : Fin 4,
      (matHomog 1 (rankOneShearZ α g) r a).coeff (e4 b) = c r * (ψ₁ a).coeff (e4 b) :=
    fun r a b ↦ by
      rw [matHomog_rankOneShearZ, Matrix.of_apply, shearPhiVec_apply, MvPolynomial.coeff_C_mul]
  have hX_coeff : ∀ m : Fin 4 →₀ ℕ,
      ∑ k : Fin 4, (if k ∈ m.support then (ψ₁ k).coeff (m - e4 k) else 0) = 0 := fun m ↦ by
    have hdot := congrArg (MvPolynomial.lcoeff K m)
      (congrArg (MvPolynomial.homogeneousComponent 2) (dotProduct_shearPsiVec_X α g))
    change MvPolynomial.lcoeff K m
      (MvPolynomial.homogeneousComponent 2 (∑ k : Fin 4, shearPsiVec α g k * MvPolynomial.X k)) =
      MvPolynomial.lcoeff K m (MvPolynomial.homogeneousComponent 2 0) at hdot
    rw [map_sum, map_sum, map_zero, map_zero] at hdot
    have hterm : ∀ k : Fin 4,
        MvPolynomial.lcoeff K m
          (MvPolynomial.homogeneousComponent 2 (shearPsiVec α g k * MvPolynomial.X k)) =
          if k ∈ m.support then (ψ₁ k).coeff (m - e4 k) else 0 := fun k ↦ by
      rw [(MvPolynomial.isHomogeneous_X K k).homogeneousComponent_mul_right,
        ite_eq_left (by decide : 1 ≤ 2), show 2 - 1 = 1 from rfl, MvPolynomial.lcoeff_apply,
        coeff_mul_X_e4]
    simpa only [hterm] using hdot
  have h11 : (ψ₁ 1).coeff (e4 1) = 0 := by
    have h := hX_coeff (e4 1 + e4 1)
    simpa only [coeff_sub_e4_two, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      zero_add, add_zero] using h
  have h21 : (ψ₁ 2).coeff (e4 1) = -(ψ₁ 1).coeff (e4 2) := by
    have h := hX_coeff (e4 1 + e4 2)
    simp only [coeff_sub_e4_two, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      zero_add, add_zero] at h; linear_combination h
  have h31 : (ψ₁ 3).coeff (e4 1) = -(ψ₁ 1).coeff (e4 3) := by
    have h := hX_coeff (e4 1 + e4 3)
    simp only [coeff_sub_e4_two, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      zero_add, add_zero] at h; linear_combination h
  have hdot1 : c 0 * (ψ₁ 0).coeff (e4 1) - c 2 * (ψ₁ 1).coeff (e4 2) -
      c 3 * (ψ₁ 1).coeff (e4 3) = 0 := by
    have hd := congrArg (MvPolynomial.lcoeff K (e4 1)) (homog_dot_shearPhi_eq_zero 1 α g)
    rw [map_sum, map_zero] at hd
    simp only [Fin.sum_univ_four, MvPolynomial.lcoeff_apply, shearPhiVec_apply,
      mul_comm _ (MvPolynomial.C _), MvPolynomial.coeff_C_mul] at hd
    change c 0 * (ψ₁ 0).coeff (e4 1) + c 1 * (ψ₁ 1).coeff (e4 1) + c 2 * (ψ₁ 2).coeff (e4 1) +
      c 3 * (ψ₁ 3).coeff (e4 1) = 0 at hd
    rw [h11, h21, h31] at hd; linear_combination hd
  set w01 := (ψ₁ 0).coeff (e4 1); set w02 := (ψ₁ 0).coeff (e4 2); set w03 := (ψ₁ 0).coeff (e4 3)
  set w12 := (ψ₁ 1).coeff (e4 2); set w13 := (ψ₁ 1).coeff (e4 3); set w23 := (ψ₁ 2).coeff (e4 3)
  set q1 := (c 0 * w02 + c 1 * w12) * (c 0 * w03 + c 1 * w13 + c 2 * w23)
  suffices hsub : cubicG (matHomog 1 (rankOneShearZ α g)) - q1 *
      (c 0 * w01 - c 2 * w12 - c 3 * w13) = 0 by
    rw [hdot1, mul_zero, sub_zero] at hsub; exact hsub
  dsimp only [cubicG, q1, w01, w02, w03, w12, w13, w23]
  simp only [hentry]; ring_nf; simp [h3]

private lemma homog_one_eq_sum_X {K : Type*} [CommRing K] {p : MvPolynomial (Fin 4) K}
    (hp : p.IsHomogeneous 1) :
    p = ∑ u : Fin 4, MvPolynomial.C (p.coeff (e4 u)) * MvPolynomial.X u := by
  conv_lhs => rw [← MvPolynomial.homogeneousComponent_eq_self hp,
    MvPolynomial.homogeneousComponent_one_eq_sum]
  exact Finset.sum_congr rfl fun u _ ↦ MvPolynomial.smul_eq_C_mul _ _

private lemma coeff_mul_homog_one_right {K : Type*} [CommRing K]
    (Q A : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K))
    (hA : ∀ i j, (A i j).IsHomogeneous 1) (r c : Fin 4) (m : Fin 4 →₀ ℕ) :
    ((Q * A) r c).coeff m =
      ∑ k : Fin 4, ∑ u : Fin 4, (A k c).coeff (e4 u) *
        (if u ∈ m.support then (Q r k).coeff (m - e4 u) else 0) := by
  rw [Matrix.mul_apply, ← MvPolynomial.lcoeff_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  conv_lhs => rw [homog_one_eq_sum_X (hA k c), Finset.mul_sum]
  rw [map_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [show Q r k * (MvPolynomial.C ((A k c).coeff (e4 u)) * MvPolynomial.X u) =
    MvPolynomial.C ((A k c).coeff (e4 u)) * (Q r k * MvPolynomial.X u) by ring,
    MvPolynomial.lcoeff_apply, MvPolynomial.coeff_C_mul, coeff_mul_X_e4]

private lemma coeff_mul_homog_one_left {K : Type*} [CommRing K]
    (A Q : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K))
    (hA : ∀ i j, (A i j).IsHomogeneous 1) (r c : Fin 4) (m : Fin 4 →₀ ℕ) :
    ((A * Q) r c).coeff m =
      ∑ k : Fin 4, ∑ u : Fin 4, (A r k).coeff (e4 u) *
        (if u ∈ m.support then (Q k c).coeff (m - e4 u) else 0) := by
  rw [Matrix.mul_apply, ← MvPolynomial.lcoeff_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  conv_lhs => rw [homog_one_eq_sum_X (hA r k), Finset.sum_mul]
  rw [map_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [show MvPolynomial.C ((A r k).coeff (e4 u)) * MvPolynomial.X u * Q k c =
    MvPolynomial.C ((A r k).coeff (e4 u)) * (Q k c * MvPolynomial.X u) by ring,
    MvPolynomial.lcoeff_apply, MvPolynomial.coeff_C_mul, coeff_mul_X_e4]

private lemma v1_relations {K : Type*} [CommRing K]
    {A : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K)}
    (hAX : A *ᵥ MvPolynomial.X = 0) (htr : Matrix.trace A = 0) :
    (∀ r u : Fin 4, (A r u).coeff (e4 u) = 0) ∧
    (∀ r a b : Fin 4, a < b → (A r b).coeff (e4 a) = -(A r a).coeff (e4 b)) ∧
    (A 3 0).coeff (e4 3) = -(A 1 0).coeff (e4 1) - (A 2 0).coeff (e4 2) ∧
    (A 3 1).coeff (e4 3) = (A 0 0).coeff (e4 1) - (A 2 1).coeff (e4 2) ∧
    (A 3 2).coeff (e4 3) = (A 0 0).coeff (e4 2) + (A 1 1).coeff (e4 2) ∧
    (A 2 2).coeff (e4 3) = -(A 0 0).coeff (e4 3) - (A 1 1).coeff (e4 3) := by
  have hX_coeff : ∀ (r : Fin 4) (m : Fin 4 →₀ ℕ),
      ∑ k : Fin 4, (if k ∈ m.support then (A r k).coeff (m - e4 k) else 0) = 0 := fun r m ↦ by
    have hr := congrArg (MvPolynomial.lcoeff K m) (congrFun hAX r)
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, map_sum, map_zero,
      MvPolynomial.lcoeff_apply, coeff_mul_X_e4] at hr
    exact hr
  have hdiag : ∀ r u : Fin 4, (A r u).coeff (e4 u) = 0 := fun r u ↦ by
    have h := hX_coeff r (e4 u + e4 u)
    simp_rw [coeff_sub_e4_two] at h
    rw [Finset.sum_eq_single u] at h
    · simpa using h
    · intro k _ hku; simp [hku]
    · intro hm; exact absurd (Finset.mem_univ u) hm
  have hskew : ∀ r a b : Fin 4, a < b → (A r b).coeff (e4 a) = -(A r a).coeff (e4 b) := by
    intro r a b hab
    have h := hX_coeff r (e4 a + e4 b)
    simp_rw [coeff_sub_e4_two] at h
    have hab_ne : a ≠ b := ne_of_lt hab
    have hsum : (∑ k : Fin 4,
        if k = b then (A r k).coeff (e4 a) else if k = a then (A r k).coeff (e4 b) else 0) =
        (A r b).coeff (e4 a) + (A r a).coeff (e4 b) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), ite_eq_left rfl]
      congr 1
      rw [Finset.sum_eq_single a]
      · simp [hab_ne]
      · intro k _ hka
        by_cases hkb : k = b
        · exfalso; exact (Finset.mem_erase.1 ‹_›).1 hkb
        · simp [hkb, hka]
      · intro hm; exact absurd (Finset.mem_erase.2 ⟨hab_ne, Finset.mem_univ a⟩) hm
    rw [hsum] at h
    linear_combination h
  have htr_u : ∀ u : Fin 4,
      (A 0 0).coeff (e4 u) + (A 1 1).coeff (e4 u) + (A 2 2).coeff (e4 u) +
        (A 3 3).coeff (e4 u) = 0 := fun u ↦ by
    have h := congrArg (MvPolynomial.lcoeff K (e4 u)) htr
    simpa [Matrix.trace, Fin.sum_univ_four, add_assoc] using h
  have h0 := htr_u 0; have h1 := htr_u 1; have h2 := htr_u 2; have h3 := htr_u 3
  rw [hdiag 0 0, hskew 1 0 1 (by decide), hskew 2 0 2 (by decide), hskew 3 0 3 (by decide)] at h0
  rw [hdiag 1 1, hskew 2 1 2 (by decide), hskew 3 1 3 (by decide)] at h1
  rw [hdiag 2 2, hskew 3 2 3 (by decide)] at h2
  rw [hdiag 3 3] at h3
  exact ⟨hdiag, hskew, by linear_combination -h0, by linear_combination -h1,
    by linear_combination -h2, by linear_combination h3⟩

private lemma modThreeInvI123_comm_v2_v1 {K : Type*} [CommRing K] [CharP K 3]
    {B₀ Z₁ : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K)}
    (hZ_hom : ∀ i j, (Z₁ i j).IsHomogeneous 1)
    (hBX : B₀ *ᵥ MvPolynomial.X = 0) (hBtr : Matrix.trace B₀ = 0)
    (hZX : Z₁ *ᵥ MvPolynomial.X = 0) (hZtr : Matrix.trace Z₁ = 0) :
    modThreeInvI123 (B₀ * Z₁ - Z₁ * B₀) = 0 := by
  have h3 : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  have h6 : (6 : K) = 0 := by linear_combination 2 * h3
  obtain ⟨hZdiag, hZskew, hZ303, hZ313, hZ323, hZ223⟩ := v1_relations hZX hZtr
  have hBY : ∀ (r : Fin 4) (m : Fin 4 →₀ ℕ),
      ∑ k : Fin 4, (if k ∈ m.support then (B₀ r k).coeff (m - e4 k) else 0) = 0 := fun r m ↦ by
    have hr := congrArg (MvPolynomial.lcoeff K m) (congrFun hBX r)
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, map_sum, map_zero,
      MvPolynomial.lcoeff_apply, coeff_mul_X_e4] at hr
    exact hr
  have hTR : ∀ m : Fin 4 →₀ ℕ,
      (B₀ 0 0).coeff m + (B₀ 1 1).coeff m + (B₀ 2 2).coeff m + (B₀ 3 3).coeff m = 0 := fun m ↦ by
    have ht := congrArg (MvPolynomial.lcoeff K m) hBtr
    simpa [Matrix.trace, Fin.sum_univ_four, add_assoc] using ht
  have hcomm_entry : ∀ (r c : Fin 4) (m : Fin 4 →₀ ℕ),
      ((B₀ * Z₁ - Z₁ * B₀) r c).coeff m =
        (∑ k : Fin 4, ∑ u : Fin 4, (Z₁ k c).coeff (e4 u) *
          (if u ∈ m.support then (B₀ r k).coeff (m - e4 u) else 0)) -
        (∑ k : Fin 4, ∑ u : Fin 4, (Z₁ r k).coeff (e4 u) *
          (if u ∈ m.support then (B₀ k c).coeff (m - e4 u) else 0)) := fun r c m ↦ by
    rw [Matrix.sub_apply, coeff_sub_poly, coeff_mul_homog_one_right B₀ Z₁ hZ_hom,
      coeff_mul_homog_one_left Z₁ B₀ hZ_hom]
  let t (r a b : Fin 4) : K := (Z₁ r a).coeff (e4 b)
  let byTerm (r u v w : Fin 4) : K :=
    ∑ k : Fin 4, (if k ∈ (e4 u + e4 v + e4 w).support then
      (B₀ r k).coeff ((e4 u + e4 v + e4 w) - e4 k) else 0)
  let trTerm (u v : Fin 4) : K :=
    (B₀ 0 0).coeff (e4 u + e4 v) + (B₀ 1 1).coeff (e4 u + e4 v) +
      (B₀ 2 2).coeff (e4 u + e4 v) + (B₀ 3 3).coeff (e4 u + e4 v)
  let L : K :=
    t 1 2 3 * byTerm 0 0 1 1 + (t 0 0 3 - t 1 1 3) * byTerm 0 0 1 2 +
      (t 0 0 2 + t 1 1 2) * byTerm 0 0 1 3 - t 2 1 3 * byTerm 0 0 2 2 +
      (-t 0 0 1 + t 2 1 2) * byTerm 0 0 2 3 + t 3 1 2 * byTerm 0 0 3 3 +
      t 1 0 3 * byTerm 0 1 1 2 - t 2 0 3 * byTerm 0 1 2 2 -
      t 3 0 2 * byTerm 0 1 3 3 + t 3 0 1 * byTerm 0 2 3 3 -
      t 0 2 3 * byTerm 1 0 1 1 - t 0 1 3 * byTerm 1 0 1 2 +
      (t 0 0 3 - t 1 1 3) * byTerm 1 1 1 2 + (-t 0 0 2 - t 1 1 2) * byTerm 1 1 1 3 +
      t 2 1 3 * byTerm 1 1 2 2 + (-t 0 0 1 + t 2 1 2) * byTerm 1 1 2 3 +
      t 0 2 3 * byTerm 2 0 1 2 + t 0 1 3 * byTerm 2 0 2 2 -
      t 1 2 3 * byTerm 2 1 1 2 + (t 0 0 3 - t 1 1 3) * byTerm 2 1 2 2 +
      (t 0 0 2 + t 1 1 2) * byTerm 2 1 2 3 + (t 0 0 1 - t 2 1 2) * byTerm 2 2 2 3 -
      t 0 2 3 * byTerm 3 0 1 3 + t 0 1 3 * byTerm 3 0 2 3 -
      t 0 1 2 * byTerm 3 0 3 3 + t 1 2 3 * byTerm 3 1 1 3 +
      (t 0 0 3 - t 1 1 3) * byTerm 3 1 2 3 + t 0 0 2 * byTerm 3 1 3 3 -
      t 2 1 3 * byTerm 3 2 2 3 - t 0 0 1 * byTerm 3 2 3 3 +
      t 0 2 3 * trTerm 0 1 - t 0 1 3 * trTerm 0 2 + t 0 1 2 * trTerm 0 3 -
      t 1 2 3 * trTerm 1 1 + (-t 0 0 3 + t 1 1 3) * trTerm 1 2 +
      (t 0 0 2 - t 1 1 2) * trTerm 1 3 + t 2 1 3 * trTerm 2 2 +
      (-t 0 0 1 - t 2 1 2) * trTerm 2 3 - t 3 1 2 * trTerm 3 3
  have hL0 : L = 0 := by
    dsimp only [L, byTerm, trTerm]
    simp only [hBY, hTR, mul_zero, add_zero, sub_zero]
  suffices hdiff : modThreeInvI123 (B₀ * Z₁ - Z₁ * B₀) - L = 0 by
    rw [hL0, sub_zero] at hdiff; exact hdiff
  dsimp only [L, byTerm, trTerm, t]
  rw [modThreeInvI123_eq_coeff]
  simp only [hcomm_entry, coeff_sub_e4_three, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq,
    ↓reduceIte, mul_zero, add_zero, zero_add]
  simp only [hZdiag,
    hZskew _ 0 1 (by decide), hZskew _ 0 2 (by decide), hZskew _ 0 3 (by decide),
    hZskew _ 1 2 (by decide), hZskew _ 1 3 (by decide), hZskew _ 2 3 (by decide),
    hZ303, hZ313, hZ323, hZ223]
  ring_nf
  simp [h3, h6]

private lemma coeff_prod_homog_one_two {K : Type*} [CommRing K]
    (A B : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K))
    (hB : ∀ i j, (B i j).IsHomogeneous 1) (r c x y : Fin 4) :
    ((A * B) r c).coeff (e4 x + e4 y) =
      if x = y then
        ∑ k : Fin 4, (A r k).coeff (e4 x) * (B k c).coeff (e4 x)
      else
        ∑ k : Fin 4, ((A r k).coeff (e4 x) * (B k c).coeff (e4 y) +
          (A r k).coeff (e4 y) * (B k c).coeff (e4 x)) := by
  rw [coeff_mul_homog_one_right A B hB]
  by_cases hxy : x = y
  · subst hxy; rw [ite_eq_left rfl]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [coeff_sub_e4_two]
    rw [Finset.sum_eq_single x]
    · rw [ite_eq_left rfl, mul_comm]
    · intro u _ hux; rw [ite_eq_right hux, ite_eq_right hux, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ x) hm
  · rw [ite_eq_right hxy]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [coeff_sub_e4_two]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y), ite_eq_left rfl]
    have hrest : (∑ u ∈ Finset.univ.erase y, (B k c).coeff (e4 u) *
        if u = y then (A r k).coeff (e4 x)
        else if u = x then (A r k).coeff (e4 y) else 0) =
        (B k c).coeff (e4 x) * (A r k).coeff (e4 y) := by
      rw [Finset.sum_eq_single x]
      · rw [ite_eq_right hxy, ite_eq_left rfl]
      · intro u hu hux
        rw [ite_eq_right (Finset.mem_erase.1 hu).1, ite_eq_right hux, mul_zero]
      · intro hm; exact absurd (Finset.mem_erase.2 ⟨hxy, Finset.mem_univ x⟩) hm
    rw [hrest]; ring

private noncomputable def tripleDistinct {K : Type*} [CommRing K]
    (A B C : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K)) (r c a b d : Fin 4) : K :=
  ∑ k₁ : Fin 4, ∑ k₂ : Fin 4,
    ((A r k₁).coeff (e4 a) * (B k₁ k₂).coeff (e4 b) * (C k₂ c).coeff (e4 d) +
     (A r k₁).coeff (e4 b) * (B k₁ k₂).coeff (e4 a) * (C k₂ c).coeff (e4 d) +
     (A r k₁).coeff (e4 a) * (B k₁ k₂).coeff (e4 d) * (C k₂ c).coeff (e4 b) +
     (A r k₁).coeff (e4 d) * (B k₁ k₂).coeff (e4 a) * (C k₂ c).coeff (e4 b) +
     (A r k₁).coeff (e4 b) * (B k₁ k₂).coeff (e4 d) * (C k₂ c).coeff (e4 a) +
     (A r k₁).coeff (e4 d) * (B k₁ k₂).coeff (e4 b) * (C k₂ c).coeff (e4 a))

private noncomputable def triplePair {K : Type*} [CommRing K]
    (A B C : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K)) (r c a d : Fin 4) : K :=
  ∑ k₁ : Fin 4, ∑ k₂ : Fin 4,
    ((A r k₁).coeff (e4 a) * (B k₁ k₂).coeff (e4 a) * (C k₂ c).coeff (e4 d) +
     (A r k₁).coeff (e4 a) * (B k₁ k₂).coeff (e4 d) * (C k₂ c).coeff (e4 a) +
     (A r k₁).coeff (e4 d) * (B k₁ k₂).coeff (e4 a) * (C k₂ c).coeff (e4 a))

private lemma coeff_triple_distinct {K : Type*} [CommRing K]
    (A B C : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K))
    (hB : ∀ i j, (B i j).IsHomogeneous 1) (hC : ∀ i j, (C i j).IsHomogeneous 1)
    (r c a b d : Fin 4) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    ((A * B * C) r c).coeff (e4 a + e4 b + e4 d) = tripleDistinct A B C r c a b d := by
  unfold tripleDistinct
  rw [coeff_mul_homog_one_right (A * B) C hC]
  have hinner : ∀ k₂ : Fin 4,
      (∑ u : Fin 4, (C k₂ c).coeff (e4 u) *
        if u ∈ (e4 a + e4 b + e4 d).support then
          ((A * B) r k₂).coeff ((e4 a + e4 b + e4 d) - e4 u) else 0) =
      (C k₂ c).coeff (e4 d) * (∑ k₁ : Fin 4, ((A r k₁).coeff (e4 a) * (B k₁ k₂).coeff (e4 b) +
          (A r k₁).coeff (e4 b) * (B k₁ k₂).coeff (e4 a))) +
        (C k₂ c).coeff (e4 b) * (∑ k₁ : Fin 4, ((A r k₁).coeff (e4 a) * (B k₁ k₂).coeff (e4 d) +
          (A r k₁).coeff (e4 d) * (B k₁ k₂).coeff (e4 a))) +
        (C k₂ c).coeff (e4 a) * (∑ k₁ : Fin 4, ((A r k₁).coeff (e4 b) * (B k₁ k₂).coeff (e4 d) +
          (A r k₁).coeff (e4 d) * (B k₁ k₂).coeff (e4 b))) := fun k₂ ↦ by
    simp_rw [coeff_sub_e4_three]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d), ite_eq_left rfl,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hbd, Finset.mem_univ b⟩),
      ite_eq_right hbd, ite_eq_left rfl]
    have hlast : (∑ u ∈ (Finset.univ.erase d).erase b, (C k₂ c).coeff (e4 u) *
        if u = d then ((A * B) r k₂).coeff (e4 a + e4 b)
        else if u = b then ((A * B) r k₂).coeff (e4 a + e4 d)
        else if u = a then ((A * B) r k₂).coeff (e4 b + e4 d) else 0) =
        (C k₂ c).coeff (e4 a) * ((A * B) r k₂).coeff (e4 b + e4 d) := by
      rw [Finset.sum_eq_single a]
      · rw [ite_eq_right had, ite_eq_right hab, ite_eq_left rfl]
      · intro u hu hua
        rw [ite_eq_right (Finset.mem_erase.1 (Finset.mem_erase.1 hu).2).1,
          ite_eq_right (Finset.mem_erase.1 hu).1, ite_eq_right hua, mul_zero]
      · intro hm
        exact absurd (Finset.mem_erase.2 ⟨hab, Finset.mem_erase.2 ⟨had, Finset.mem_univ a⟩⟩) hm
    rw [hlast, add_assoc, coeff_prod_homog_one_two A B hB, ite_eq_right hab,
      coeff_prod_homog_one_two A B hB, ite_eq_right had,
      coeff_prod_homog_one_two A B hB, ite_eq_right hbd]
  simp_rw [hinner, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ by ring

private lemma coeff_triple_pair {K : Type*} [CommRing K]
    (A B C : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K))
    (hB : ∀ i j, (B i j).IsHomogeneous 1) (hC : ∀ i j, (C i j).IsHomogeneous 1)
    (r c a d : Fin 4) (had : a ≠ d) :
    ((A * B * C) r c).coeff (e4 a + e4 a + e4 d) = triplePair A B C r c a d := by
  unfold triplePair
  rw [coeff_mul_homog_one_right (A * B) C hC]
  have hinner : ∀ k₂ : Fin 4,
      (∑ u : Fin 4, (C k₂ c).coeff (e4 u) *
        if u ∈ (e4 a + e4 a + e4 d).support then
          ((A * B) r k₂).coeff ((e4 a + e4 a + e4 d) - e4 u) else 0) =
      (C k₂ c).coeff (e4 d) * (∑ k₁ : Fin 4, (A r k₁).coeff (e4 a) * (B k₁ k₂).coeff (e4 a)) +
        (C k₂ c).coeff (e4 a) * (∑ k₁ : Fin 4, ((A r k₁).coeff (e4 a) * (B k₁ k₂).coeff (e4 d) +
          (A r k₁).coeff (e4 d) * (B k₁ k₂).coeff (e4 a))) := fun k₂ ↦ by
    simp_rw [coeff_sub_e4_three]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d), ite_eq_left rfl]
    have hlast : (∑ u ∈ Finset.univ.erase d, (C k₂ c).coeff (e4 u) *
        if u = d then ((A * B) r k₂).coeff (e4 a + e4 a)
        else if u = a then ((A * B) r k₂).coeff (e4 a + e4 d)
        else if u = a then ((A * B) r k₂).coeff (e4 a + e4 d) else 0) =
        (C k₂ c).coeff (e4 a) * ((A * B) r k₂).coeff (e4 a + e4 d) := by
      rw [Finset.sum_eq_single a]
      · rw [ite_eq_right had, ite_eq_left rfl]
      · intro u hu hua
        rw [ite_eq_right (Finset.mem_erase.1 hu).1, ite_eq_right hua, ite_eq_right hua, mul_zero]
      · intro hm; exact absurd (Finset.mem_erase.2 ⟨had, Finset.mem_univ a⟩) hm
    rw [hlast, coeff_prod_homog_one_two A B hB, ite_eq_left rfl,
      coeff_prod_homog_one_two A B hB, ite_eq_right had]
  simp_rw [hinner, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ by ring

private lemma modThreeInvI123_triple_homog_one {K : Type*} [CommRing K]
    (A B C : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K))
    (hB : ∀ i j, (B i j).IsHomogeneous 1) (hC : ∀ i j, (C i j).IsHomogeneous 1) :
    modThreeInvI123 (A * B * C) =
      (tripleDistinct A B C 0 2 0 1 3 + (2 : K) * triplePair A B C 1 2 1 3 +
       tripleDistinct A B C 2 2 1 2 3 + (2 : K) * triplePair A B C 3 2 3 1) -
      (tripleDistinct A B C 0 1 0 2 3 + tripleDistinct A B C 1 1 1 2 3 +
       (2 : K) * triplePair A B C 2 1 2 3 + (2 : K) * triplePair A B C 3 1 3 2) := by
  rw [modThreeInvI123_eq_coeff,
    coeff_triple_distinct A B C hB hC 0 2 0 1 3 (by decide) (by decide) (by decide),
    coeff_triple_pair A B C hB hC 1 2 1 3 (by decide),
    coeff_triple_distinct A B C hB hC 2 2 1 2 3 (by decide) (by decide) (by decide),
    show e4 1 + e4 3 + e4 3 = e4 3 + e4 3 + e4 1 by abel,
    coeff_triple_pair A B C hB hC 3 2 3 1 (by decide),
    coeff_triple_distinct A B C hB hC 0 1 0 2 3 (by decide) (by decide) (by decide),
    coeff_triple_distinct A B C hB hC 1 1 1 2 3 (by decide) (by decide) (by decide),
    coeff_triple_pair A B C hB hC 2 1 2 3 (by decide),
    show e4 2 + e4 3 + e4 3 = e4 3 + e4 3 + e4 2 by abel,
    coeff_triple_pair A B C hB hC 3 1 3 2 (by decide)]

private noncomputable def cubicG21 {K : Type*} [CommRing K]
    (P Z : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K)) : K :=
  let s (r a b : Fin 4) : K := (P r a).coeff (e4 b);
  let t (r a b : Fin 4) : K := (Z r a).coeff (e4 b);
  t 0 0 1 * (-2 * s 0 0 1 * s 1 2 3 + s 0 0 2 * s 0 0 3 - s 0 0 2 * s 1 1 3 - s 0 0 3 * s 1 1 2 +
      s 0 2 3 * s 1 0 1 + s 0 2 3 * s 2 0 2) +
    t 0 0 2 * (s 0 0 1 * s 0 0 3 - s 0 0 1 * s 1 1 3 + 2 * s 0 0 2 * s 2 1 3 - s 0 0 3 * s 2 1 2 -
      s 0 1 3 * s 1 0 1 - s 0 1 3 * s 2 0 2) +
    t 0 0 3 * (s 0 0 1 * s 0 0 2 - s 0 0 1 * s 1 1 2 - s 0 0 2 * s 2 1 2 - s 0 1 2 * s 1 0 1 -
      s 0 1 3 * s 3 0 2 - s 1 1 2 * s 2 1 2 - s 1 1 3 * s 3 1 2) +
    t 0 1 2 * (-s 0 0 3 * s 1 0 1 - s 1 0 1 * s 1 1 3 - s 1 0 2 * s 2 1 3 + s 1 1 3 * s 2 0 2 -
      s 1 2 3 * s 2 0 1) +
    t 0 1 3 * (-s 0 0 2 * s 1 0 1 - s 0 0 2 * s 2 0 2 - s 0 0 3 * s 3 0 2 - s 1 0 1 * s 1 1 2 +
      s 1 0 2 * s 2 1 2 + s 1 1 2 * s 2 0 2 - s 1 1 3 * s 3 0 2 + s 1 2 3 * s 3 0 1) +
    t 0 2 3 * (s 0 0 1 * s 1 0 1 + s 0 0 1 * s 2 0 2 + s 1 0 1 * s 2 1 2 + s 1 1 2 * s 2 0 1 -
      s 1 1 3 * s 3 0 1 - s 2 0 2 * s 2 1 2 - s 2 1 3 * s 3 0 2) +
    t 1 0 1 * (s 0 0 1 * s 0 2 3 - s 0 0 2 * s 0 1 3 - s 0 0 3 * s 0 1 2 - s 0 1 2 * s 1 1 3 -
      s 0 1 3 * s 1 1 2 + s 0 2 3 * s 2 1 2) +
    t 1 0 2 * (-s 0 1 2 * s 2 1 3 + s 0 1 3 * s 2 1 2) +
    t 1 1 2 * (-s 0 0 1 * s 0 0 3 - s 0 0 3 * s 2 1 2 - s 0 1 3 * s 1 0 1 + s 0 1 3 * s 2 0 2 +
      s 0 2 3 * s 2 0 1 + 2 * s 1 1 2 * s 2 1 3 + s 1 1 3 * s 2 1 2) +
    t 1 1 3 * (-s 0 0 1 * s 0 0 2 - s 0 0 3 * s 3 1 2 - s 0 1 2 * s 1 0 1 + s 0 1 2 * s 2 0 2 -
      s 0 1 3 * s 3 0 2 - s 0 2 3 * s 3 0 1 + s 1 1 2 * s 2 1 2 - 2 * s 1 1 3 * s 3 1 2) +
    t 1 2 3 * (-s 0 0 1 * s 0 0 1 - s 0 1 2 * s 2 0 1 + s 0 1 3 * s 3 0 1 - s 2 1 2 * s 2 1 2 -
      s 2 1 3 * s 3 1 2) +
    t 2 0 1 * (-s 0 1 2 * s 1 2 3 + s 0 2 3 * s 1 1 2) +
    t 2 0 2 * (s 0 0 1 * s 0 2 3 - s 0 0 2 * s 0 1 3 + s 0 1 2 * s 1 1 3 + s 0 1 3 * s 1 1 2 -
      s 0 2 3 * s 2 1 2) +
    t 2 1 2 * (-s 0 0 2 * s 0 0 3 - s 0 0 3 * s 1 1 2 + s 0 1 3 * s 1 0 2 + s 0 2 3 * s 1 0 1 -
      s 0 2 3 * s 2 0 2 + s 1 1 2 * s 1 1 3 - 2 * s 1 2 3 * s 2 1 2) +
    t 2 1 3 * (s 0 0 2 * s 0 0 2 - s 0 1 2 * s 1 0 2 - s 0 2 3 * s 3 0 2 + s 1 1 2 * s 1 1 2 -
      s 1 2 3 * s 3 1 2) +
    t 3 0 1 * (s 0 1 3 * s 1 2 3 - s 0 2 3 * s 1 1 3) +
    t 3 0 2 * (-s 0 0 3 * s 0 1 3 - s 0 1 3 * s 1 1 3 - s 0 2 3 * s 2 1 3) +
    t 3 1 2 * (-s 0 0 3 * s 1 1 3 - s 1 1 3 * s 1 1 3 - s 1 2 3 * s 2 1 3)

private lemma cubicG_add_split {K : Type*} [CommRing K]
    (P Z : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K)) :
    cubicG (P + Z) - cubicG P - cubicG Z = cubicG21 P Z + cubicG21 Z P := by
  dsimp only [cubicG, cubicG21]; simp only [Matrix.add_apply, coeff_add_poly]; ring

private lemma modThreeInvI123_sandwich_v1 {K : Type*} [CommRing K] [CharP K 3]
    {P₁ Z₁ : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K)}
    (hP_hom : ∀ i j, (P₁ i j).IsHomogeneous 1) (hZ_hom : ∀ i j, (Z₁ i j).IsHomogeneous 1)
    (hPX : P₁ *ᵥ MvPolynomial.X = 0) (hPtr : Matrix.trace P₁ = 0)
    (hZX : Z₁ *ᵥ MvPolynomial.X = 0) (hZtr : Matrix.trace Z₁ = 0) :
    modThreeInvI123 (P₁ * Z₁ * P₁) = -cubicG21 P₁ Z₁ := by
  have h3 : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  have h6 : (6 : K) = 0 := by linear_combination 2 * h3
  obtain ⟨hPdiag, hPskew, hP303, hP313, hP323, hP223⟩ := v1_relations hPX hPtr
  obtain ⟨hZdiag, hZskew, hZ303, hZ313, hZ323, hZ223⟩ := v1_relations hZX hZtr
  suffices hsum : modThreeInvI123 (P₁ * Z₁ * P₁) + cubicG21 P₁ Z₁ = 0 by linear_combination hsum
  rw [modThreeInvI123_triple_homog_one P₁ Z₁ P₁ hZ_hom hP_hom]
  dsimp only [tripleDistinct, triplePair, cubicG21]; simp only [Fin.sum_univ_four]
  simp only [hPdiag, hZdiag,
    hPskew _ 0 1 (by decide), hPskew _ 0 2 (by decide), hPskew _ 0 3 (by decide),
    hPskew _ 1 2 (by decide), hPskew _ 1 3 (by decide), hPskew _ 2 3 (by decide),
    hZskew _ 0 1 (by decide), hZskew _ 0 2 (by decide), hZskew _ 0 3 (by decide),
    hZskew _ 1 2 (by decide), hZskew _ 1 3 (by decide), hZskew _ 2 3 (by decide),
    hP303, hP313, hP323, hP223, hZ303, hZ313, hZ323, hZ223, mul_zero, zero_mul, add_zero, zero_add]
  ring_nf; simp [h3, h6]

private lemma modThreeInvI123_sym_triple_v1 {K : Type*} [CommRing K] [CharP K 3]
    {P₁ Z₁ : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K)}
    (hP_hom : ∀ i j, (P₁ i j).IsHomogeneous 1) (hZ_hom : ∀ i j, (Z₁ i j).IsHomogeneous 1)
    (hPX : P₁ *ᵥ MvPolynomial.X = 0) (hPtr : Matrix.trace P₁ = 0)
    (hZX : Z₁ *ᵥ MvPolynomial.X = 0) (hZtr : Matrix.trace Z₁ = 0) :
    modThreeInvI123 (P₁ * P₁ * Z₁ + Z₁ * P₁ * P₁) = -modThreeInvI123 (P₁ * Z₁ * P₁) := by
  have h3 : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  have h6 : (6 : K) = 0 := by linear_combination 2 * h3
  obtain ⟨hPdiag, hPskew, hP303, hP313, hP323, hP223⟩ := v1_relations hPX hPtr
  obtain ⟨hZdiag, hZskew, hZ303, hZ313, hZ323, hZ223⟩ := v1_relations hZX hZtr
  suffices hsum : modThreeInvI123 (P₁ * P₁ * Z₁) + modThreeInvI123 (Z₁ * P₁ * P₁) +
      modThreeInvI123 (P₁ * Z₁ * P₁) = 0 by rw [modThreeInvI123_add]; linear_combination hsum
  rw [modThreeInvI123_triple_homog_one P₁ P₁ Z₁ hP_hom hZ_hom,
    modThreeInvI123_triple_homog_one Z₁ P₁ P₁ hP_hom hP_hom,
    modThreeInvI123_triple_homog_one P₁ Z₁ P₁ hZ_hom hP_hom]
  dsimp only [tripleDistinct, triplePair]; simp only [Fin.sum_univ_four]
  simp only [hPdiag, hZdiag,
    hPskew _ 0 1 (by decide), hPskew _ 0 2 (by decide), hPskew _ 0 3 (by decide),
    hPskew _ 1 2 (by decide), hPskew _ 1 3 (by decide), hPskew _ 2 3 (by decide),
    hZskew _ 0 1 (by decide), hZskew _ 0 2 (by decide), hZskew _ 0 3 (by decide),
    hZskew _ 1 2 (by decide), hZskew _ 1 3 (by decide), hZskew _ 2 3 (by decide),
    hP303, hP313, hP323, hP223, hZ303, hZ313, hZ323, hZ223, mul_zero, zero_mul, add_zero, zero_add]
  ring_nf; simp [h3, h6]

private lemma modThreeInvI123_cubic_v1 {K : Type*} [CommRing K] [CharP K 3]
    {P₁ Z₁ : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K)}
    (hP_hom : ∀ i j, (P₁ i j).IsHomogeneous 1) (hZ_hom : ∀ i j, (Z₁ i j).IsHomogeneous 1)
    (hPX : P₁ *ᵥ MvPolynomial.X = 0) (hPtr : Matrix.trace P₁ = 0)
    (hZX : Z₁ *ᵥ MvPolynomial.X = 0) (hZtr : Matrix.trace Z₁ = 0) :
    modThreeInvI123 (P₁ * P₁ * Z₁ + Z₁ * P₁ * P₁ - Z₁ * P₁ * Z₁) =
      cubicG (P₁ + Z₁) - cubicG P₁ - cubicG Z₁ := by
  rw [modThreeInvI123_sub, modThreeInvI123_sym_triple_v1 hP_hom hZ_hom hPX hPtr hZX hZtr,
    modThreeInvI123_sandwich_v1 hP_hom hZ_hom hPX hPtr hZX hZtr,
    modThreeInvI123_sandwich_v1 hZ_hom hP_hom hZX hZtr hPX hPtr, cubicG_add_split]
  ring

private noncomputable def prefixInv {K : Type*} [CommRing K]
    (M : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K)) : K :=
  modThreeInvI123 (matHomog 3 (M - 1) - matHomog 1 (M - 1) * matHomog 2 (M - 1)) -
    cubicG (matHomog 1 (M - 1))

private structure ValidPrefix {K : Type*} [CommRing K]
    (M : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K)) : Prop where
  h0 : matHomog 0 (M - 1) = 0
  h1X : matHomog 1 (M - 1) *ᵥ MvPolynomial.X = 0
  h1tr : Matrix.trace (matHomog 1 (M - 1)) = 0
  h2X : (matHomog 2 (M - 1) + matHomog 1 (M - 1) * matHomog 1 (M - 1)) *ᵥ MvPolynomial.X = 0
  h2tr : Matrix.trace (matHomog 2 (M - 1) + matHomog 1 (M - 1) * matHomog 1 (M - 1)) = 0
  hinv : prefixInv M = 0

private lemma validPrefix_one {K : Type*} [CommRing K] :
    ValidPrefix (1 : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K)) where
  h0 := by simp [matHomog_zero_mat]
  h1X := by simp [matHomog_zero_mat]
  h1tr := by simp [matHomog_zero_mat]
  h2X := by simp [matHomog_zero_mat]
  h2tr := by simp [matHomog_zero_mat]
  hinv := by simp [prefixInv, matHomog_zero_mat, modThreeInvI123_zero, cubicG_zero]

private lemma validPrefix_mul_rankOneShear {K : Type*} [CommRing K] [CharP K 3]
    {M : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K)} (hM : ValidPrefix M)
    (α : GL (Fin 4) K) (g : ShearDom4 K) :
    ValidPrefix (M * (1 + rankOneShearZ α g)) := by
  have h3_mat : (3 : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) K)) = 0 := by
    apply Matrix.ext; intro i j
    have h3K : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
    have h3P : (3 : MvPolynomial (Fin 4) K) = 0 := by
      rw [← map_ofNat MvPolynomial.C 3, h3K, map_zero]
    simp [Matrix.ofNat_apply, h3P]
  set P := M - 1; set Z := rankOneShearZ α g
  have hprod : M * (1 + Z) - 1 = P + Z + P * Z := by
    change M * (1 + Z) - 1 = (M - 1) + Z + (M - 1) * Z; noncomm_ring
  have hZ0 : matHomog 0 Z = 0 := matHomog_zero_rankOneShearZ α g
  have hP0 : matHomog 0 P = 0 := hM.h0
  set P₁ := matHomog 1 P; set P₂ := matHomog 2 P; set P₃ := matHomog 3 P
  set Z₁ := matHomog 1 Z; set Z₂ := matHomog 2 Z; set Z₃ := matHomog 3 Z
  set B₀ := P₂ + P₁ * P₁
  have h0' : matHomog 0 (M * (1 + Z) - 1) = 0 := by
    rw [hprod, matHomog_add, matHomog_add, hP0, hZ0, matHomog_zero_mul_of_zero hP0, add_zero,
      add_zero]
  have h1_eq : matHomog 1 (M * (1 + Z) - 1) = P₁ + Z₁ := by
    rw [hprod, matHomog_add, matHomog_add, matHomog_one_mul_of_zero hP0 hZ0, add_zero]
  have h2_eq : matHomog 2 (M * (1 + Z) - 1) = P₂ + Z₂ + P₁ * Z₁ := by
    rw [hprod, matHomog_add, matHomog_add, matHomog_two_mul_of_zero hP0 hZ0]
  have h3_eq : matHomog 3 (M * (1 + Z) - 1) = P₃ + Z₃ + (P₁ * Z₂ + P₂ * Z₁) := by
    rw [hprod, matHomog_add, matHomog_add, matHomog_three_mul_of_zero hP0 hZ0]
  have hZ1_sq : Z₁ * Z₁ = 0 := matHomog_rankOneShearZ_mul 1 1 α g
  have hZ1_Z2 : Z₁ * Z₂ = 0 := matHomog_rankOneShearZ_mul 1 2 α g
  have hB0'_eq : matHomog 2 (M * (1 + Z) - 1) +
      matHomog 1 (M * (1 + Z) - 1) * matHomog 1 (M * (1 + Z) - 1) =
      B₀ + Z₂ + (Z₁ * P₁ - P₁ * Z₁) := by
    rw [h1_eq, h2_eq]
    calc P₂ + Z₂ + P₁ * Z₁ + (P₁ + Z₁) * (P₁ + Z₁)
      _ = (P₂ + P₁ * P₁) + Z₂ + (Z₁ * P₁ - P₁ * Z₁) + 3 * (P₁ * Z₁) + Z₁ * Z₁ := by noncomm_ring
      _ = B₀ + Z₂ + (Z₁ * P₁ - P₁ * Z₁) := by rw [h3_mat, zero_mul, hZ1_sq, add_zero, add_zero]
  have hC0'_eq : matHomog 3 (M * (1 + Z) - 1) -
      matHomog 1 (M * (1 + Z) - 1) * matHomog 2 (M * (1 + Z) - 1) =
      (P₃ - P₁ * P₂) + Z₃ + (B₀ * Z₁ - Z₁ * B₀) +
        (P₁ * P₁ * Z₁ + Z₁ * P₁ * P₁ - Z₁ * P₁ * Z₁) := by
    rw [h1_eq, h2_eq, h3_eq]
    calc P₃ + Z₃ + (P₁ * Z₂ + P₂ * Z₁) - (P₁ + Z₁) * (P₂ + Z₂ + P₁ * Z₁)
      _ = (P₃ - P₁ * P₂) + Z₃ + ((P₂ + P₁ * P₁) * Z₁ - Z₁ * (P₂ + P₁ * P₁)) +
          (P₁ * P₁ * Z₁ + Z₁ * P₁ * P₁ - Z₁ * P₁ * Z₁) -
          3 * (P₁ * P₁ * Z₁) - Z₁ * Z₂ := by noncomm_ring
      _ = (P₃ - P₁ * P₂) + Z₃ + (B₀ * Z₁ - Z₁ * B₀) +
          (P₁ * P₁ * Z₁ + Z₁ * P₁ * P₁ - Z₁ * P₁ * Z₁) := by
          rw [h3_mat, zero_mul, hZ1_Z2, sub_zero, sub_zero]
  have hZ1X : Z₁ *ᵥ MvPolynomial.X = 0 := matHomog_rankOneShearZ_mulVec_X 1 α g
  have hZ2X : Z₂ *ᵥ MvPolynomial.X = 0 := matHomog_rankOneShearZ_mulVec_X 2 α g
  have hZ1tr : Matrix.trace Z₁ = 0 := trace_matHomog_rankOneShearZ 1 α g
  have hZ2tr : Matrix.trace Z₂ = 0 := trace_matHomog_rankOneShearZ 2 α g
  refine ⟨h0', by rw [h1_eq, Matrix.add_mulVec, hM.h1X, hZ1X, add_zero],
    by rw [h1_eq, Matrix.trace_add, hM.h1tr, hZ1tr, add_zero], ?_,
    by rw [hB0'_eq, Matrix.trace_add, Matrix.trace_add, Matrix.trace_sub, hM.h2tr, hZ2tr,
        Matrix.trace_mul_comm Z₁ P₁, sub_self, add_zero, add_zero], ?_⟩
  · rw [hB0'_eq, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.sub_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hM.h2X, hZ2X, hM.h1X, hZ1X]; simp
  · dsimp only [prefixInv]
    have hP1_hom : ∀ i j, (P₁ i j).IsHomogeneous 1 :=
      fun i j ↦ MvPolynomial.homogeneousComponent_isHomogeneous 1 (P i j)
    have hZ1_hom : ∀ i j, (Z₁ i j).IsHomogeneous 1 :=
      fun i j ↦ MvPolynomial.homogeneousComponent_isHomogeneous 1 (Z i j)
    have hcomm : modThreeInvI123 (B₀ * Z₁ - Z₁ * B₀) = 0 :=
      modThreeInvI123_comm_v2_v1 hZ1_hom hM.h2X hM.h2tr hZ1X hZ1tr
    have hcub : modThreeInvI123 (P₁ * P₁ * Z₁ + Z₁ * P₁ * P₁ - Z₁ * P₁ * Z₁) =
        cubicG (P₁ + Z₁) - cubicG P₁ - cubicG Z₁ :=
      modThreeInvI123_cubic_v1 hP1_hom hZ1_hom hM.h1X hM.h1tr hZ1X hZ1tr
    rw [hC0'_eq, h1_eq, modThreeInvI123_add, modThreeInvI123_add, modThreeInvI123_add,
      modThreeInvI123_matHomog_three_rankOneShearZ α g, hcomm, hcub,
      cubicG_rankOneShearZ_eq_zero α g]
    have hprev : modThreeInvI123 (P₃ - P₁ * P₂) - cubicG P₁ = 0 := hM.hinv
    linear_combination hprev

private lemma modThreeInvI123_ozkurtEkiciPsi {K : Type*} [CommRing K] :
    modThreeInvI123 (jacobian (ozkurtEkiciPsi K 4 (by omega)).toLieHom - 1) = -2 := by
  rw [modThreeInvI123_eq_coeff]
  simp only [jacobian_ozkurtEkiciPsi_sub_one, show (⟨0, by omega⟩ : Fin 4) = 0 from rfl,
    show (⟨1, by omega⟩ : Fin 4) = 1 from rfl, show (⟨2, by omega⟩ : Fin 4) = 2 from rfl,
    show (⟨3, by omega⟩ : Fin 4) = 3 from rfl, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    coeff_zero_poly]
  have hc1 : (-(MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X (3 : Fin 4)) :
      MvPolynomial (Fin 4) K).coeff (e4 0 + e4 1 + e4 3) = -1 := by
    rw [coeff_neg_poly, coeff_mul_X_e4, coeff_sub_e4_three, ite_eq_left rfl, coeff_mul_X_e4,
      coeff_sub_e4_two, ite_eq_left rfl, show e4 0 = Finsupp.single (0 : Fin 4) 1 from rfl,
      MvPolynomial.coeff_X]; simp
  have hc2 : (MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X (3 : Fin 4) :
      MvPolynomial (Fin 4) K).coeff (e4 0 + e4 2 + e4 3) = 1 := by
    rw [coeff_mul_X_e4, coeff_sub_e4_three, ite_eq_left rfl, coeff_mul_X_e4, coeff_sub_e4_two,
      ite_eq_left rfl, show e4 0 = Finsupp.single (0 : Fin 4) 1 from rfl, MvPolynomial.coeff_X]
    simp
  rw [hc1, hc2]; ring

/-- Over any field `K` of characteristic `3`, **no** tame automorphism
`φ̄ ∈ FreeMetabelianLie.TAut K (Fin 4)` satisfies
`φ̄⁻¹ * ozkurtEkiciPsi K 4 (by omega) ∈ LieEquiv.IAut K (FreeMetabelianLie K (Fin 4)) 4`. -/
theorem not_exists_tame_approx_ozkurtEkiciPsi_fin_four_char_three (K : Type*) [Field K]
    [CharP K 3] :
    ¬ ∃ φ_bar ∈ FreeMetabelianLie.TAut K (Fin 4),
        φ_bar⁻¹ * ozkurtEkiciPsi K 4 (by omega) ∈
          LieEquiv.IAut K (FreeMetabelianLie K (Fin 4)) 4 := by
  rintro ⟨φ_bar, hT, happrox⟩
  set ψ := ozkurtEkiciPsi K 4 (by omega)
  have hψ3 : ψ ∈ LieEquiv.IAut K (FreeMetabelianLie K (Fin 4)) 3 :=
    ozkurtEkiciPsi_mem_IAut_three K 4 (by omega)
  have happrox3 : φ_bar⁻¹ * ψ ∈ LieEquiv.IAut K (FreeMetabelianLie K (Fin 4)) 3 :=
    LieEquiv.IAut_antitone (by decide : 3 ≤ 4) happrox
  have hφ3 : φ_bar ∈ LieEquiv.IAut K (FreeMetabelianLie K (Fin 4)) 3 := by
    have hgrp : φ_bar = ψ * (φ_bar⁻¹ * ψ)⁻¹ := by group
    rw [hgrp]; exact mul_mem hψ3 (inv_mem happrox3)
  have hφ1 := LieEquiv.IAut_antitone (by decide : 1 ≤ 3) hφ3
  have hψ1 := LieEquiv.IAut_antitone (by decide : 1 ≤ 3) hψ3
  obtain ⟨l, hJ, -⟩ := jacobian_eq_list_prod_rankOne_of_mem_TAut_inter_IAut_one hT hφ1
  have hvalid_list : ∀ s : List (GL (Fin 4) K × ShearDom4 K),
      ValidPrefix
        (s.map fun p ↦ 1 + Matrix.of fun i j ↦ shearPhiVec p.1 i * shearPsiVec p.1 p.2 j).prod := by
    intro s; induction s using List.reverseRecOn with
    | nil => simpa using validPrefix_one
    | append_singleton init p ih =>
      simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
        List.prod_nil, mul_one]
      exact validPrefix_mul_rankOneShear ih p.1 p.2
  have hvalid : ValidPrefix (jacobian φ_bar.toLieHom) := hJ ▸ hvalid_list l
  have hP12 : ∀ d ∈ ({1, 2} : Set ℕ), matHomog d (jacobian φ_bar.toLieHom - 1) = 0 := by
    intro d hd; apply Matrix.ext; intro i j; ext m
    rw [matHomog, Matrix.map_apply, MvPolynomial.coeff_homogeneousComponent, Matrix.zero_apply,
      coeff_zero_poly]
    split_ifs with hm
    · rcases hd with rfl | rfl <;>
        exact coeff_jacobian_sub_one_eq_zero_of_mem_IAut (by decide : 1 ≤ 3) hφ3 i j m
          (by rw [sum_eq_degree, hm]; decide)
    · rfl
  have hP3 : matHomog 3 (jacobian φ_bar.toLieHom - 1) = matHomog 3 (jacobian ψ.toLieHom - 1) := by
    apply Matrix.ext; intro i j; ext m
    simp only [matHomog, Matrix.map_apply, MvPolynomial.coeff_homogeneousComponent]
    split_ifs with hm
    · simp only [Matrix.sub_apply, coeff_sub_poly]
      rw [coeff_jacobian_eq_of_inv_mul_mem_IAut (by decide : 1 ≤ 4) hφ1 hψ1 happrox i j m
        (by rw [sum_eq_degree, hm]; decide)]
    · rfl
  have hinv := hvalid.hinv; dsimp only [prefixInv] at hinv
  rw [hP12 1 (by simp), hP12 2 (by simp), zero_mul, sub_zero, cubicG_zero, sub_zero, hP3,
    modThreeInvI123_matHomog_three, modThreeInvI123_ozkurtEkiciPsi] at hinv
  have h3 : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  exact one_ne_zero (by linear_combination h3 + hinv)

end CharThreeRankFourObstruction

end Papers.arxiv_2401_07182

end
