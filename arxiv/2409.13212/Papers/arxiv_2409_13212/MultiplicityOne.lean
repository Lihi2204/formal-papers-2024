module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shushi Harashita, Yuya Yamamoto, "The
   multiplicity-one theorem for the superspeciality of curves of genus two", arXiv:2409.13212,
   https://arxiv.org/abs/2409.13212. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2409_13212.Defs
public import Papers.arxiv_2409_13212.JacobianCriterion

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2409_13212.CartierManin
import Papers.arxiv_2409_13212.Contiguity
import Papers.arxiv_2409_13212.Nonsingularity
import Papers.arxiv_2409_13212.PositiveCharPDE

/-!
# The Multiplicity-One Theorem for Genus-Two Superspeciality

This module completes the proof of Harashita and Yamamoto's multiplicity-one theorem for the
superspeciality of genus-two curves in Rosenhain form (`arXiv:2409.13212`):

- Taylor uniqueness for polynomial solutions of coordinate degree at most $(p - 1)/2$ to the
  positive-characteristic Lauricella PDE system (`lauricella_taylor_uniqueness`).
- Linear independence of same-column-pair gradients $v_{1, j}, v_{2, j}$ at any superspecial
  point (`linearIndependent_gradVec_same_j`).
- Full rank $3$ of the $3 \times 4$ Cartier–Manin Jacobian matrix $J(\lambda)$ at every
  superspecial point (`cartierManinJacobian_rank_eq_three`).
- Theorem B: multiplicity one over every algebraically closed field of odd prime characteristic
  $p$, and reducedness and Artinianity of the quotient ring and affine scheme over $\mathbb{F}_p$
  (`isMultiplicityOne_cartierManinIdeal`, `isReduced_cartierManinQuotient`,
  `isArtinianRing_cartierManinQuotient`, `isReduced_cartierManinScheme`,
  `isArtinianScheme_cartierManinScheme`).
- Concrete characteristic-$5$ non-vacuity and determinant-like identity witnesses at
  $\lambda = (2, 3, 4) \in \mathbb{F}_5^3$ (`superspecial_witness_char5`,
  `cartierManinJacobian_rank_witness_char5`, `determinantLikeExpectation_witness_char5`).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `lem:same_j` (`Proof_ver.tex:1843-1866`): `lauricella_taylor_uniqueness`, `gradVec`,
  `linearIndependent_gradVec_same_j`.
- Theorem on the rank of $J$ (`Proof_ver.tex:1867-1943`): `cartierManinJacobian_rank_eq_three`.
- `thm:MultiplicityOne` (`Proof_ver.tex:315-325, 1058`):
  `isArtinianRing_cartierManinQuotient_algClosed`, `isMultiplicityOne_cartierManinIdeal`,
  `isReduced_cartierManinQuotient_algClosed`, `isReduced_cartierManinQuotient`,
  `isArtinianRing_cartierManinQuotient`, `isReduced_cartierManinScheme`,
  `isArtinianScheme_cartierManinScheme`.
- Non-vacuity witness (`p = 5`, $\lambda = (2, 3, 4)$): `superspecial_witness_char5`,
  `cartierManinJacobian_rank_witness_char5`, `determinantLikeExpectation_witness_char5`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_13212

open MvPolynomial Finsupp

section TaylorUniqueness

private lemma lauricellaOp_eq {R : Type*} [CommRing R] (a : R) (b : Fin 3 → R) (c : R)
    (ℓ : Fin 3) (f : MvPolynomial (Fin 3) R) :
    lauricellaOp a b c ℓ f =
      X ℓ * (1 - X ℓ) * pderiv ℓ (pderiv ℓ f) +
        (∑ k ∈ Finset.univ.erase ℓ, X k * (1 - X ℓ) * pderiv ℓ (pderiv k f)) +
        (C c - C (a + b ℓ + 1) * X ℓ) * pderiv ℓ f -
        (∑ k ∈ Finset.univ.erase ℓ, C (b ℓ) * X k * pderiv k f) - C (a * b ℓ) * f := rfl

private lemma lauricellaAuxOp_eq {R : Type*} [CommRing R] (b : Fin 3 → R) (ℓ m : Fin 3)
    (f : MvPolynomial (Fin 3) R) :
    lauricellaAuxOp b ℓ m f =
      (X ℓ - X m) * pderiv ℓ (pderiv m f) + C (b ℓ) * pderiv m f - C (b m) * pderiv ℓ f := rfl

private noncomputable def shiftHom {K : Type*} [CommRing K] (lam : Fin 3 → K) :
    MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 3) K :=
  MvPolynomial.aeval fun r ↦ MvPolynomial.X r + MvPolynomial.C (lam r)

private lemma shiftHom_leftInverse {K : Type*} [CommRing K] (lam : Fin 3 → K)
    (H : MvPolynomial (Fin 3) K) :
    MvPolynomial.aeval (fun r ↦ MvPolynomial.X r - MvPolynomial.C (lam r)) (shiftHom lam H) = H :=
  AlgHom.congr_fun
    (MvPolynomial.algHom_ext fun r ↦ by simp [shiftHom] :
      (MvPolynomial.aeval (fun r ↦ MvPolynomial.X r - MvPolynomial.C (lam r))).comp
        (shiftHom lam) = AlgHom.id K _) H

private lemma eval_zero_shiftHom {K : Type*} [CommRing K] (lam : Fin 3 → K)
    (H : MvPolynomial (Fin 3) K) :
    MvPolynomial.eval (0 : Fin 3 → K) (shiftHom lam H) = MvPolynomial.eval lam H := by
  simpa [MvPolynomial.aeval_eq_eval] using AlgHom.congr_fun
    (MvPolynomial.algHom_ext fun r ↦ by simp [shiftHom] :
      (MvPolynomial.aeval (0 : Fin 3 → K)).comp (shiftHom lam) = MvPolynomial.aeval lam) H

private lemma pderiv_shiftHom {K : Type*} [CommRing K] (lam : Fin 3 → K) (r : Fin 3)
    (H : MvPolynomial (Fin 3) K) :
    MvPolynomial.pderiv r (shiftHom lam H) = shiftHom lam (MvPolynomial.pderiv r H) := by
  induction H using MvPolynomial.induction_on with
  | C a => simp [shiftHom]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p s hp =>
    have hXs : shiftHom lam (X s) = X s + C (lam s) := by simp [shiftHom]
    simp only [map_mul, map_add, pderiv_mul, pderiv_C, add_zero, hXs, hp]
    by_cases hrs : r = s
    · subst hrs; simp
    · simp [pderiv_X_of_ne (Ne.symm hrs)]

private lemma degreeOf_shiftHom_le {K : Type*} [CommRing K] (lam : Fin 3 → K)
    (H : MvPolynomial (Fin 3) K) (k : Fin 3) : (shiftHom lam H).degreeOf k ≤ H.degreeOf k := by
  have hpow (P : MvPolynomial (Fin 3) K) (m : ℕ) : (P ^ m).degreeOf k ≤ m * P.degreeOf k := by
    induction m with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, add_mul, one_mul]
      exact le_trans (MvPolynomial.degreeOf_mul_le k _ _) (Nat.add_le_add_right ih _)
  have hlin (r : Fin 3) : (X r + C (lam r)).degreeOf k ≤ if r = k then 1 else 0 := by
    refine le_trans (MvPolynomial.degreeOf_add_le k _ _) (max_le ?_ (by simp))
    refine MvPolynomial.degreeOf_le_iff.mpr fun m hm ↦ ?_
    have hm_eq : m = Finsupp.single r 1 := by
      by_contra hne
      exact MvPolynomial.mem_support_iff.mp hm (by simp [MvPolynomial.coeff_X, Ne.symm hne])
    subst hm_eq; split_ifs with h
    · subst h; simp
    · simp [Finsupp.single_eq_of_ne (Ne.symm h)]
  have hsum_le : ∀ (s : Finset (Fin 3 →₀ ℕ)) (g : (Fin 3 →₀ ℕ) → MvPolynomial (Fin 3) K) (d : ℕ),
      (∀ m ∈ s, (g m).degreeOf k ≤ d) → (∑ m ∈ s, g m).degreeOf k ≤ d := by
    intro s g d h; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact le_trans (MvPolynomial.degreeOf_add_le k _ _)
        (max_le (h a (Finset.mem_insert_self a s))
          (ih fun m hm ↦ h m (Finset.mem_insert_of_mem hm)))
  conv_lhs => rw [H.as_sum, map_sum]
  refine hsum_le H.support _ (H.degreeOf k) fun m hm ↦ ?_
  have hmk : m k ≤ H.degreeOf k := MvPolynomial.degreeOf_le_iff.mp le_rfl m hm
  rw [show shiftHom lam (MvPolynomial.monomial m (H.coeff m)) = C (H.coeff m) *
      ((X 0 + C (lam 0)) ^ m 0 * ((X 1 + C (lam 1)) ^ m 1 * (X 2 + C (lam 2)) ^ m 2)) by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_three]
    simp only [map_mul, map_pow, shiftHom, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      MvPolynomial.algebraMap_eq]; ring]
  have hfac (r : Fin 3) : ((X r + C (lam r)) ^ m r).degreeOf k ≤ m r * (if r = k then 1 else 0) :=
    le_trans (hpow _ _) (Nat.mul_le_mul_left _ (hlin r))
  have h1 := MvPolynomial.degreeOf_mul_le k (C (H.coeff m))
    ((X 0 + C (lam 0)) ^ m 0 * ((X 1 + C (lam 1)) ^ m 1 * (X 2 + C (lam 2)) ^ m 2))
  have h2 := MvPolynomial.degreeOf_mul_le k ((X 0 + C (lam 0)) ^ m 0)
    ((X 1 + C (lam 1)) ^ m 1 * (X 2 + C (lam 2)) ^ m 2)
  have h3 := MvPolynomial.degreeOf_mul_le k ((X 1 + C (lam 1)) ^ m 1) ((X 2 + C (lam 2)) ^ m 2)
  rw [MvPolynomial.degreeOf_C, zero_add] at h1
  have hsum : m 0 * (if (0 : Fin 3) = k then 1 else 0) +
      m 1 * (if (1 : Fin 3) = k then 1 else 0) +
      m 2 * (if (2 : Fin 3) = k then 1 else 0) = m k := by fin_cases k <;> simp
  have := hfac 0; have := hfac 1; have := hfac 2; omega

private def VanishesBelow {K : Type*} [CommRing K] (H : MvPolynomial (Fin 3) K) (M : ℕ) : Prop :=
  ∀ n : Fin 3 →₀ ℕ, multiDeg n < M → H.coeff n = 0

private lemma vanishesBelow_add {K : Type*} [CommRing K] {H₁ H₂ : MvPolynomial (Fin 3) K} {M : ℕ}
    (h₁ : VanishesBelow H₁ M) (h₂ : VanishesBelow H₂ M) : VanishesBelow (H₁ + H₂) M :=
  fun n hn ↦ by simp [h₁ n hn, h₂ n hn]

private lemma vanishesBelow_sub {K : Type*} [CommRing K] {H₁ H₂ : MvPolynomial (Fin 3) K} {M : ℕ}
    (h₁ : VanishesBelow H₁ M) (h₂ : VanishesBelow H₂ M) : VanishesBelow (H₁ - H₂) M :=
  fun n hn ↦ by simp [h₁ n hn, h₂ n hn]

private lemma vanishesBelow_sum {K : Type*} [CommRing K] {ι : Type*} {s : Finset ι}
    {f : ι → MvPolynomial (Fin 3) K} {M : ℕ} (hf : ∀ i ∈ s, VanishesBelow (f i) M) :
    VanishesBelow (∑ i ∈ s, f i) M := fun n hn ↦ by
  rw [MvPolynomial.coeff_sum]; exact Finset.sum_eq_zero fun i hi ↦ hf i hi n hn

private lemma vanishesBelow_mul {K : Type*} [CommRing K] {P H : MvPolynomial (Fin 3) K} {M : ℕ}
    (hH : VanishesBelow H M) : VanishesBelow (P * H) M := fun n hn ↦ by
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hle : multiDeg x.2 ≤ multiDeg n := by
    rw [← Finset.mem_antidiagonal.mp hx, multiDeg_add]; omega
  rw [hH x.2 (lt_of_le_of_lt hle hn), mul_zero]

private lemma vanishesBelow_X_mul {K : Type*} [CommRing K] (r : Fin 3)
    {H : MvPolynomial (Fin 3) K} {M : ℕ} (hH : VanishesBelow H M) :
    VanishesBelow (MvPolynomial.X r * H) (M + 1) := fun n hn ↦ by
  rw [MvPolynomial.coeff_X_mul']; split_ifs with hr
  · have hpos : 1 ≤ n r := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hr)
    have hle : Finsupp.single r 1 ≤ n := fun k ↦ by
      by_cases hk : k = r
      · subst hk; simpa using hpos
      · simp [Finsupp.single_eq_of_ne hk]
    have hmd := congrArg multiDeg (tsub_add_cancel_of_le hle)
    rw [multiDeg_add, multiDeg_single] at hmd; exact hH _ (by omega)
  · rfl

private lemma vanishesBelow_pderiv {K : Type*} [CommRing K] (r : Fin 3)
    {H : MvPolynomial (Fin 3) K} {M : ℕ} (hH : VanishesBelow H (M + 1)) :
    VanishesBelow (MvPolynomial.pderiv r H) M := fun n hn ↦ by
  rw [MvPolynomial.coeff_pderiv, hH _ (by rw [multiDeg_add, multiDeg_single]; omega), zero_mul]

private lemma natCast_ne_zero_of_pos_of_lt {p : ℕ}
    {K : Type*} [CommRing K] [CharP K p] {m : ℕ} (hm0 : 0 < m) (hmp : m < p) : (m : K) ≠ 0 := by
  rw [ne_eq, CharP.cast_eq_zero_iff K p]; exact Nat.not_dvd_of_pos_of_lt hm0 hmp

/-- Uniqueness of polynomial solutions of coordinate degree at most `(p - 1) / 2` to the
positive-characteristic Lauricella PDE system from their value and first partial derivatives at a
nonsingular point `lam`. -/
theorem lauricella_taylor_uniqueness {p : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] [CharP K p] (j : Fin 2) (lam : Fin 3 → K)
    (hlam0 : ∀ k : Fin 3, lam k ≠ 0) (hlam1 : ∀ k : Fin 3, lam k ≠ 1)
    (hlam_ne : ∀ k l : Fin 3, k ≠ l → lam k ≠ lam l)
    {F : MvPolynomial (Fin 3) K}
    (hdeg : ∀ k : Fin 3, F.degreeOf k ≤ (p - 1) / 2)
    (hOp : ∀ ℓ : Fin 3, lauricellaOpCharP j ℓ F = 0)
    (hAux : ∀ ℓ m : Fin 3, lauricellaAuxOpHalf ℓ m F = 0)
    (h0 : MvPolynomial.eval lam F = 0)
    (h1 : ∀ r : Fin 3, MvPolynomial.eval lam (MvPolynomial.pderiv r F) = 0) :
    F = 0 := by
  have hp_lt : (p - 1) / 2 < p := by have := (Fact.out : p.Prime).two_le; omega
  set G : MvPolynomial (Fin 3) K := shiftHom lam F
  have hdegG (k : Fin 3) : G.degreeOf k ≤ (p - 1) / 2 :=
    le_trans (degreeOf_shiftHom_le lam F k) (hdeg k)
  have hG0 : G.coeff 0 = 0 := by
    rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero, eval_zero_shiftHom, h0]
  have hG1 (r : Fin 3) : G.coeff (Finsupp.single r 1) = 0 := by
    have hr := congrArg (fun H : MvPolynomial (Fin 3) K ↦ H.coeff 0) (pderiv_shiftHom lam r F)
    rwa [MvPolynomial.coeff_pderiv, zero_add, Finsupp.zero_apply, Nat.cast_zero, zero_add,
      mul_one, ← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero, eval_zero_shiftHom,
      h1 r] at hr
  suffices hall : ∀ N : ℕ, ∀ n : Fin 3 →₀ ℕ, multiDeg n = N → G.coeff n = 0 by
    rw [← shiftHom_leftInverse lam F,
      show shiftHom lam F = 0 by ext n; exact hall (multiDeg n) n rfl, map_zero]
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    rcases N with _ | _ | M
    · intro n hn; rw [multiDeg_eq_sum, Fin.sum_univ_three] at hn
      rw [show n = 0 by ext r; fin_cases r <;> simp <;> omega, hG0]
    · intro n hn; rw [multiDeg_eq_sum, Fin.sum_univ_three] at hn
      by_cases h0' : n 0 = 1
      · rw [show n = Finsupp.single 0 1 by ext k; fin_cases k <;> simp <;> omega]; exact hG1 0
      · by_cases h1' : n 1 = 1
        · rw [show n = Finsupp.single 1 1 by ext k; fin_cases k <;> simp <;> omega]; exact hG1 1
        · rw [show n = Finsupp.single 2 1 by ext k; fin_cases k <;> simp <;> omega]; exact hG1 2
    · have hvan : VanishesBelow G (M + 2) := fun m hm ↦ ih (multiDeg m) hm m rfl
      have hvan_p1 (r : Fin 3) : VanishesBelow (pderiv r G) (M + 1) := vanishesBelow_pderiv r hvan
      have hvan_Xp2 (t r s : Fin 3) : VanishesBelow (X t * pderiv r (pderiv s G)) (M + 1) :=
        vanishesBelow_X_mul t (vanishesBelow_pderiv r (hvan_p1 s))
      have hdeg_zero (n : Fin 3 →₀ ℕ) : (∃ k : Fin 3, (p - 1) / 2 < n k) → G.coeff n = 0 :=
        fun ⟨k, hk⟩ ↦ by
          by_contra hne
          have hle := MvPolynomial.degreeOf_le_iff.mp (hdegG k) n
            (MvPolynomial.mem_support_iff.mpr hne)
          omega
      have hXr (r : Fin 3) : shiftHom lam (X r) = X r + C (lam r) := by simp [shiftHom]
      have hCs (s : K) : shiftHom lam (C s) = C s := by simp [shiftHom]
      have hGeq : shiftHom lam F = G := rfl
      -- Case A: mixed monomials of total degree `M + 2`
      have hmix : ∀ n : Fin 3 →₀ ℕ, multiDeg n = M + 2 →
          (∃ ℓ m : Fin 3, ℓ ≠ m ∧ 1 ≤ n ℓ ∧ 1 ≤ n m) → G.coeff n = 0 := by
        intro n hn ⟨ℓ, m, hℓm, hnℓ, hnm⟩
        by_cases hhi : ∃ k : Fin 3, (p - 1) / 2 < n k
        · exact hdeg_zero n hhi
        · push Not at hhi
          set n' : Fin 3 →₀ ℕ := n - Finsupp.single ℓ 1 - Finsupp.single m 1
          have hn'_add : n' + Finsupp.single ℓ 1 + Finsupp.single m 1 = n := by
            ext r; simp only [n', Finsupp.add_apply, Finsupp.tsub_apply]
            by_cases h1 : r = ℓ
            · subst h1; simp [Finsupp.single_eq_of_ne hℓm]; omega
            · by_cases h2 : r = m
              · subst h2; simp [Finsupp.single_eq_of_ne h1]; omega
              · simp [Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2]
          have hmd' : multiDeg n' = M := by
            have := congrArg multiDeg hn'_add; simp only [multiDeg_add, multiDeg_single] at this
            omega
          have hTaux := congrArg (shiftHom lam) (hAux ℓ m)
          rw [map_zero, lauricellaAuxOpHalf_def, lauricellaAuxOp_eq] at hTaux
          simp only [map_sub, map_add, map_mul, ← pderiv_shiftHom, hXr, hCs, hGeq] at hTaux
          set Raux : MvPolynomial (Fin 3) K :=
            X ℓ * pderiv ℓ (pderiv m G) - X m * pderiv ℓ (pderiv m G) +
              C (2 : K)⁻¹ * pderiv m G - C (2 : K)⁻¹ * pderiv ℓ G
          have hR0 : Raux.coeff n' = 0 := (vanishesBelow_sub (vanishesBelow_add
            (vanishesBelow_sub (hvan_Xp2 ℓ ℓ m) (hvan_Xp2 m ℓ m))
            (vanishesBelow_mul (hvan_p1 m))) (vanishesBelow_mul (hvan_p1 ℓ))) n' (by omega)
          have hc := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff n')
            (show C (lam ℓ - lam m) * pderiv ℓ (pderiv m G) + Raux = 0 by
              rw [← hTaux, map_sub]; dsimp only [Raux]; ring)
          rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, AddMonoidAlgebra.coeff_add,
            Finsupp.add_apply, hR0, add_zero, MvPolynomial.coeff_C_mul,
            MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv, hn'_add,
            ← Nat.cast_add_one, ← Nat.cast_add_one,
            show n' ℓ + 1 = n ℓ by
              simp only [n', Finsupp.tsub_apply, Finsupp.single_eq_same,
                Finsupp.single_eq_of_ne hℓm]; omega,
            show (n' + Finsupp.single ℓ 1 : Fin 3 →₀ ℕ) m + 1 = n m by
              simp only [n', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
                Finsupp.single_eq_of_ne hℓm.symm]; omega] at hc
          exact (mul_eq_zero.mp (by linear_combination hc :
            (lam ℓ - lam m) * ((n m : K) * (n ℓ : K)) * G.coeff n = 0)).resolve_left <|
            mul_ne_zero (sub_ne_zero.mpr (hlam_ne ℓ m hℓm)) <| mul_ne_zero
              (natCast_ne_zero_of_pos_of_lt (by omega) (lt_of_le_of_lt (hhi m) hp_lt))
              (natCast_ne_zero_of_pos_of_lt (by omega) (lt_of_le_of_lt (hhi ℓ) hp_lt))
      -- Case B: pure monomials of total degree `M + 2`
      intro n hn
      by_cases hmix_ex : ∃ ℓ m : Fin 3, ℓ ≠ m ∧ 1 ≤ n ℓ ∧ 1 ≤ n m
      · exact hmix n hn hmix_ex
      · have hpure : ∃ ℓ : Fin 3, n = Finsupp.single ℓ (M + 2) := by
          rw [multiDeg_eq_sum, Fin.sum_univ_three] at hn
          by_cases h0' : 1 ≤ n 0
          · have : n 1 = 0 := by by_contra h; exact hmix_ex ⟨0, 1, by decide, h0', by omega⟩
            have : n 2 = 0 := by by_contra h; exact hmix_ex ⟨0, 2, by decide, h0', by omega⟩
            exact ⟨0, by ext k; fin_cases k <;> simp <;> omega⟩
          · by_cases h1' : 1 ≤ n 1
            · have : n 2 = 0 := by by_contra h; exact hmix_ex ⟨1, 2, by decide, h1', by omega⟩
              exact ⟨1, by ext k; fin_cases k <;> simp <;> omega⟩
            · exact ⟨2, by ext k; fin_cases k <;> simp <;> omega⟩
        obtain ⟨ℓ, rfl⟩ := hpure
        by_cases hhi : (p - 1) / 2 < M + 2
        · exact hdeg_zero (Finsupp.single ℓ (M + 2)) ⟨ℓ, by simpa using hhi⟩
        · push Not at hhi
          set n' : Fin 3 →₀ ℕ := Finsupp.single ℓ M
          have hTop := congrArg (shiftHom lam) (hOp ℓ)
          rw [map_zero, lauricellaOpCharP_def, lauricellaOp_eq] at hTop
          set a : K := (5 : K) / 2 - (j.val + 1 : K); set b : K := (2 : K)⁻¹
          set c : K := 3 - (j.val + 1 : K)
          simp only [map_sub, map_add, map_mul, map_one, map_sum, ← pderiv_shiftHom,
            hXr, hCs, hGeq] at hTop
          set Rdiag : MvPolynomial (Fin 3) K :=
            (C (1 - 2 * lam ℓ) - X ℓ) * (X ℓ * pderiv ℓ (pderiv ℓ G))
          set Roff : Fin 3 → MvPolynomial (Fin 3) K := fun k ↦
            (1 - C (lam ℓ) - X ℓ) * (X k * pderiv ℓ (pderiv k G)) -
              C (lam k) * (X ℓ * pderiv ℓ (pderiv k G))
          set Rlow : MvPolynomial (Fin 3) K :=
            (C c - C (a + b + 1) * (X ℓ + C (lam ℓ))) * pderiv ℓ G -
              (∑ k ∈ Finset.univ.erase ℓ, C b * (X k + C (lam k)) * pderiv k G) - C (a * b) * G
          have hdiag : (X ℓ + C (lam ℓ)) * (1 - (X ℓ + C (lam ℓ))) * pderiv ℓ (pderiv ℓ G) =
              C (lam ℓ * (1 - lam ℓ)) * pderiv ℓ (pderiv ℓ G) + Rdiag := by
            dsimp only [Rdiag]; simp only [map_mul, map_sub, map_one, map_ofNat]; ring
          have hoff (k : Fin 3) :
              (X k + C (lam k)) * (1 - (X ℓ + C (lam ℓ))) * pderiv ℓ (pderiv k G) =
                C (lam k * (1 - lam ℓ)) * pderiv ℓ (pderiv k G) + Roff k := by
            dsimp only [Roff]; simp only [map_mul, map_sub, map_one]; ring
          have hR0 : (Rdiag + (∑ k ∈ Finset.univ.erase ℓ, Roff k) + Rlow).coeff n' = 0 :=
            (vanishesBelow_add
              (vanishesBelow_add (vanishesBelow_mul (hvan_Xp2 ℓ ℓ ℓ))
                (vanishesBelow_sum fun k _ ↦ vanishesBelow_sub
                  (vanishesBelow_mul (hvan_Xp2 k ℓ k)) (vanishesBelow_mul (hvan_Xp2 ℓ ℓ k))))
              (vanishesBelow_sub
                (vanishesBelow_sub (vanishesBelow_mul (hvan_p1 ℓ))
                  (vanishesBelow_sum fun k _ ↦ vanishesBelow_mul (hvan_p1 k)))
                (vanishesBelow_mul (fun m hm ↦ hvan m (by omega))))) n' (by simp [n'])
          have hmix_sum : (∑ k ∈ Finset.univ.erase ℓ,
              C (lam k * (1 - lam ℓ)) * pderiv ℓ (pderiv k G)).coeff n' = 0 := by
            rw [MvPolynomial.coeff_sum]
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            have hkℓ : k ≠ ℓ := (Finset.mem_erase.mp hk).1
            rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv,
              hmix _ (by simp [n', multiDeg_add, multiDeg_single])
                ⟨ℓ, k, hkℓ.symm, by simp [n', Finsupp.single_eq_of_ne hkℓ.symm],
                  by simp [n', Finsupp.single_eq_of_ne hkℓ]⟩, zero_mul, zero_mul, mul_zero]
          have hc := congrArg (fun P : MvPolynomial (Fin 3) K ↦ P.coeff n')
            (show C (lam ℓ * (1 - lam ℓ)) * pderiv ℓ (pderiv ℓ G) +
                (∑ k ∈ Finset.univ.erase ℓ, C (lam k * (1 - lam ℓ)) * pderiv ℓ (pderiv k G)) +
                (Rdiag + (∑ k ∈ Finset.univ.erase ℓ, Roff k) + Rlow) = 0 by
              rw [← hTop, hdiag]; simp_rw [hoff, Finset.sum_add_distrib]
              dsimp only [Rlow]; simp only [map_add, map_mul, map_one]; ring)
          rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, AddMonoidAlgebra.coeff_add,
            Finsupp.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hmix_sum, hR0,
            add_zero, add_zero, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_pderiv,
            MvPolynomial.coeff_pderiv,
            show n' + Finsupp.single ℓ 1 + Finsupp.single ℓ 1 = Finsupp.single ℓ (M + 2) by
              ext r; simp only [n', Finsupp.add_apply]
              by_cases hr : r = ℓ
              · subst hr; simp
              · simp [Finsupp.single_eq_of_ne hr],
            ← Nat.cast_add_one, ← Nat.cast_add_one, show n' ℓ + 1 = M + 1 by simp [n'],
            show (n' + Finsupp.single ℓ 1 : Fin 3 →₀ ℕ) ℓ + 1 = M + 2 by
              simp [n', Finsupp.add_apply]] at hc
          exact (mul_eq_zero.mp (by linear_combination hc :
            lam ℓ * (1 - lam ℓ) * (((M + 2 : ℕ) : K) * ((M + 1 : ℕ) : K)) *
              G.coeff (Finsupp.single ℓ (M + 2)) = 0)).resolve_left <| mul_ne_zero
            (mul_ne_zero (hlam0 ℓ) (sub_ne_zero.mpr (hlam1 ℓ).symm)) <| mul_ne_zero
              (natCast_ne_zero_of_pos_of_lt (by omega) (lt_of_le_of_lt hhi hp_lt))
              (natCast_ne_zero_of_pos_of_lt (by omega) (lt_of_le_of_lt (by omega) hp_lt))

end TaylorUniqueness

section JacobianRank

/-- The gradient vector $v_{i+1, j+1} = \nabla c_{(i+1)p - (j+1)}(\lambda) \in K^3$ of the
$(i, j)$-entry of the genus-two Cartier–Manin matrix evaluated at `lam`. -/
noncomputable def gradVec (K : Type*) [CommRing K] (p : ℕ) (lam : Fin 3 → K) (i j : Fin 2) :
    Fin 3 → K :=
  fun r ↦ MvPolynomial.eval lam
    (MvPolynomial.pderiv r (cartierManinCoeff K p 2 ((i.val + 1) * p - (j.val + 1))))

@[simp]
theorem gradVec_apply (K : Type*) [CommRing K] (p : ℕ) (lam : Fin 3 → K) (i j : Fin 2)
    (r : Fin 3) :
    gradVec K p lam i j r =
      MvPolynomial.eval lam
        (MvPolynomial.pderiv r (cartierManinCoeff K p 2 ((i.val + 1) * p - (j.val + 1)))) := rfl

private lemma eval_cartierManinCoeff_zero {K : Type*} [Field K] {p : ℕ} {lam : Fin 3 → K}
    (hlam : lam ∈ MvPolynomial.zeroLocus K (cartierManinIdeal K p)) (i j : Fin 2) :
    MvPolynomial.eval lam (cartierManinCoeff K p 2 ((i.val + 1) * p - (j.val + 1))) = 0 := by
  have hmem :
      cartierManinCoeff K p 2 ((i.val + 1) * p - (j.val + 1)) ∈ cartierManinIdeal K p := by
    rw [cartierManinIdeal_eq_span_four]
    fin_cases i <;> fin_cases j <;> exact Ideal.subset_span (by simp)
  simpa [MvPolynomial.aeval_def, MvPolynomial.eval₂_id] using
    (MvPolynomial.mem_zeroLocus_iff.mp hlam) _ hmem

/-- For fixed `j : Fin 2`, the gradient vectors `v_{1, j}` and `v_{2, j}` of the Cartier–Manin
entries `c_{p - j - 1}` and `c_{2p - j - 1}` are linearly independent at every point of the
superspeciality zero locus. -/
theorem linearIndependent_gradVec_same_j {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [Field K] [CharP K p] {lam : Fin 3 → K}
    (hlam : lam ∈ MvPolynomial.zeroLocus K (cartierManinIdeal K p)) (j : Fin 2) :
    LinearIndependent K (fun i : Fin 2 ↦ gradVec K p lam i j) := by
  rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_two] at hc
  obtain ⟨hlam0, hlam1, hlam_ne⟩ := superspecial_implies_nonsingular_of_mem_zeroLocus hp2 hlam
  let f (i : Fin 2) : MvPolynomial (Fin 3) K :=
    cartierManinCoeff K p 2 ((i.val + 1) * p - (j.val + 1))
  set F : MvPolynomial (Fin 3) K := C (c 0) * f 0 + C (c 1) * f 1
  have hdeg (k : Fin 3) : F.degreeOf k ≤ (p - 1) / 2 :=
    le_trans (MvPolynomial.degreeOf_add_le k _ _) (max_le
      (le_trans (MvPolynomial.degreeOf_mul_le k _ _) (by
        rw [MvPolynomial.degreeOf_C, zero_add]; exact degreeOf_cartierManinCoeff_le K hp2 0 j k))
      (le_trans (MvPolynomial.degreeOf_mul_le k _ _) (by
        rw [MvPolynomial.degreeOf_C, zero_add]; exact degreeOf_cartierManinCoeff_le K hp2 1 j k)))
  have hOp (ℓ : Fin 3) : lauricellaOpCharP j ℓ F = 0 := by
    rw [lauricellaOpCharP_add, lauricellaOpCharP_C_mul, lauricellaOpCharP_C_mul,
      cartierManinCoeff_annihilated_by_op_field (K := K) hp2 0 j ℓ,
      cartierManinCoeff_annihilated_by_op_field (K := K) hp2 1 j ℓ]; simp
  have hAux (ℓ m : Fin 3) : lauricellaAuxOpHalf ℓ m F = 0 := by
    rw [lauricellaAuxOpHalf_add, lauricellaAuxOpHalf_C_mul, lauricellaAuxOpHalf_C_mul,
      cartierManinCoeff_annihilated_by_auxOp_field (K := K) hp2 0 j ℓ m,
      cartierManinCoeff_annihilated_by_auxOp_field (K := K) hp2 1 j ℓ m]; simp
  have h0 : MvPolynomial.eval lam F = 0 := by
    rw [show F = C (c 0) * f 0 + C (c 1) * f 1 from rfl, map_add, map_mul, map_mul, eval_C,
      eval_C, eval_cartierManinCoeff_zero hlam 0 j, eval_cartierManinCoeff_zero hlam 1 j]; ring
  have h1 (r : Fin 3) : MvPolynomial.eval lam (MvPolynomial.pderiv r F) = 0 := by
    simpa [F, f, map_add, pderiv_C_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, gradVec_apply]
      using congrFun hc r
  have hF0 : C (c 0) * cartierManinCoeff K p 2 (p - (j.val + 1)) +
      C (c 1) * cartierManinCoeff K p 2 (2 * p - (j.val + 1)) = 0 := by
    simpa [F, f] using lauricella_taylor_uniqueness j lam hlam0 hlam1 hlam_ne hdeg hOp hAux h0 h1
  obtain ⟨hc0, hc1⟩ := cartierManinCoeff_linearIndependent_same_j hp2 j hF0
  intro i; fin_cases i
  · exact hc0
  · exact hc1

private lemma det_top_two_ne_zero {K : Type*} [Field K] {v : Fin 2 → (Fin 3 → K)}
    (hli : LinearIndependent K v) {μ : Fin 3 → K} (hμ2 : μ 2 ≠ 0)
    (hrel : ∀ i : Fin 2, ∑ r : Fin 3, μ r * v i r = 0) :
    v 0 0 * v 1 1 - v 0 1 * v 1 0 ≠ 0 := by
  intro hdet; rw [Fintype.linearIndependent_iff] at hli
  have hcomb (a b : K) (hr0 : a * v 0 0 + b * v 1 0 = 0) (hr1 : a * v 0 1 + b * v 1 1 = 0) :
      a = 0 ∧ b = 0 := by
    have hr2 : a * v 0 2 + b * v 1 2 = 0 := by
      have h0 := hrel 0; have h1 := hrel 1; rw [Fin.sum_univ_three] at h0 h1
      exact (mul_eq_zero.mp (by linear_combination a * h0 + b * h1 - μ 0 * hr0 - μ 1 * hr1 :
        μ 2 * (a * v 0 2 + b * v 1 2) = 0)).resolve_left hμ2
    have hsum : ∑ i : Fin 2, (![a, b] i) • v i = 0 := by
      ext r; rw [Fin.sum_univ_two]; fin_cases r <;> simpa using ‹_›
    exact ⟨by simpa using hli ![a, b] hsum 0, by simpa using hli ![a, b] hsum 1⟩
  by_cases h00 : v 0 0 = 0
  · by_cases h01 : v 0 1 = 0
    · exact one_ne_zero (hcomb 1 0 (by simp [h00]) (by simp [h01])).1
    · exact h01 (hcomb (-v 1 1) (v 0 1) (by linear_combination -hdet) (by ring)).2
  · exact h00 (hcomb (-v 1 0) (v 0 0) (by ring) (by linear_combination hdet)).2

private lemma eq_zero_of_det_ne_zero {K : Type*} [Field K] {a b c d α β : K}
    (hdet : a * d - b * c ≠ 0) (h1 : α * a + β * b = 0) (h2 : α * c + β * d = 0) :
    α = 0 ∧ β = 0 :=
  ⟨(mul_eq_zero.mp (by linear_combination d * h1 - b * h2 : (a * d - b * c) * α = 0)).resolve_left
    hdet,
   (mul_eq_zero.mp (by linear_combination a * h2 - c * h1 : (a * d - b * c) * β = 0)).resolve_left
    hdet⟩

/-- The $3 \times 4$ Cartier–Manin Jacobian matrix has full rank $3$ at every point of the
superspeciality zero locus over any field of odd prime characteristic `p`. -/
theorem cartierManinJacobian_rank_eq_three {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [Field K] [CharP K p] {lam : Fin 3 → K}
    (hlam : lam ∈ MvPolynomial.zeroLocus K (cartierManinIdeal K p)) :
    (cartierManinJacobian K p lam).rank = 3 := by
  set J : Matrix (Fin 3) (Fin 4) K := cartierManinJacobian K p lam
  set w : Fin 3 → (Fin 4 → K) := fun r ↦ J r
  obtain ⟨hlam0, hlam1, hlam_ne⟩ := superspecial_implies_nonsingular_of_mem_zeroLocus hp2 hlam
  have hdetA : J 0 2 * J 1 3 - J 1 2 * J 0 3 ≠ 0 := by
    simpa [J] using det_top_two_ne_zero (linearIndependent_gradVec_same_j hp2 hlam 1)
      (sub_ne_zero.mpr (hlam1 2).symm)
      (fun i ↦ by simpa [gradVec_apply] using contiguityRelation_two_eval hp2 i hlam)
  have hdetB : J 0 0 * J 1 1 - J 1 0 * J 0 1 ≠ 0 := by
    have hμ2 : lam 2 - lam 2 ^ 2 ≠ 0 := by
      rw [show lam 2 - lam 2 ^ 2 = lam 2 * (1 - lam 2) by ring]
      exact mul_ne_zero (hlam0 2) (sub_ne_zero.mpr (hlam1 2).symm)
    simpa [J] using det_top_two_ne_zero (linearIndependent_gradVec_same_j hp2 hlam 0) hμ2
      (fun i ↦ by simpa [gradVec_apply] using contiguityRelation_one_eval hp2 i hlam)
  have hw_li : LinearIndependent K w := by
    rw [Fintype.linearIndependent_iff]; by_contra hnot; push Not at hnot
    obtain ⟨c, hc, r₀, hr₀⟩ := hnot; rw [Fin.sum_univ_three] at hc
    have hc2 : c 2 ≠ 0 := fun h0 ↦ by
      have he2 := congrFun hc 2; have he3 := congrFun hc 3
      simp only [h0, zero_smul, add_zero, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul, w] at he2 he3
      obtain ⟨hc0, hc1⟩ := eq_zero_of_det_ne_zero hdetA he2 he3
      fin_cases r₀
      · exact hr₀ hc0
      · exact hr₀ hc1
      · exact hr₀ h0
    set s₀ : K := -c 0 / c 2; set s₁ : K := -c 1 / c 2
    have hw2 (s : Fin 4) : J 2 s = s₀ * J 0 s + s₁ * J 1 s := by
      have hcs := congrFun hc s
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, w] at hcs
      apply mul_left_cancel₀ hc2
      linear_combination hcs - J 0 s * mul_div_cancel₀ (-c 0) hc2 -
        J 1 s * mul_div_cancel₀ (-c 1) hc2
    have hElim (μ : Fin 3 → K) (s : Fin 4) (hrel : (∑ r : Fin 3, μ r * J r s) = 0) :
        (μ 0 + μ 2 * s₀) * J 0 s + (μ 1 + μ 2 * s₁) * J 1 s = 0 := by
      rw [Fin.sum_univ_three] at hrel; linear_combination hrel - μ 2 * hw2 s
    have hu : (1 - lam 0) + (1 - lam 2) * s₀ = 0 ∧ (1 - lam 1) + (1 - lam 2) * s₁ = 0 :=
      eq_zero_of_det_ne_zero hdetA
        (hElim (fun r ↦ 1 - lam r) 2 (by simpa [J] using contiguityRelation_two_eval hp2 0 hlam))
        (hElim (fun r ↦ 1 - lam r) 3 (by simpa [J] using contiguityRelation_two_eval hp2 1 hlam))
    have hv : (lam 0 - lam 0 ^ 2) + (lam 2 - lam 2 ^ 2) * s₀ = 0 ∧
        (lam 1 - lam 1 ^ 2) + (lam 2 - lam 2 ^ 2) * s₁ = 0 :=
      eq_zero_of_det_ne_zero hdetB
        (hElim (fun r ↦ lam r - lam r ^ 2) 0
          (by simpa [J] using contiguityRelation_one_eval hp2 0 hlam))
        (hElim (fun r ↦ lam r - lam r ^ 2) 1
          (by simpa [J] using contiguityRelation_one_eval hp2 1 hlam))
    exact mul_ne_zero
      (mul_ne_zero (sub_ne_zero.mpr (hlam_ne 2 0 (by decide))) (sub_ne_zero.mpr (hlam1 2).symm))
      (sub_ne_zero.mpr (hlam1 0).symm)
      (by linear_combination (lam 2 - lam 2 ^ 2) * hu.1 - (1 - lam 2) * hv.1 :
        (lam 2 - lam 0) * (1 - lam 2) * (1 - lam 0) = 0)
  rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols]
  have hcol : J.transpose.col = w := rfl
  rw [hcol, finrank_span_eq_card hw_li, Fintype.card_fin]

end JacobianRank

section TheoremB

private lemma cartierManinIdeal_eq (R : Type*) [CommRing R] (p : ℕ) :
    cartierManinIdeal R p = Ideal.span (Set.range (cartierManinTuple R p)) := rfl

/-- Over any algebraically closed field of odd prime characteristic `p`, the quotient of
`k[z₁, z₂, z₃]` by the genus-two Cartier–Manin ideal is Artinian. -/
theorem isArtinianRing_cartierManinQuotient_algClosed {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (k : Type*) [Field k] [IsAlgClosed k] [CharP k p] :
    IsArtinianRing (MvPolynomial (Fin 3) k ⧸ cartierManinIdeal k p) :=
  isArtinianRing_of_jacobianRank_eq (cartierManinTuple k p)
    fun _ hlam ↦ cartierManinJacobian_rank_eq_three hp2 hlam

/-- Over any algebraically closed field of odd prime characteristic `p`, the genus-two
Cartier–Manin ideal is of multiplicity one. -/
theorem isMultiplicityOne_cartierManinIdeal {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (k : Type*) [Field k] [IsAlgClosed k] [CharP k p] :
    IsMultiplicityOne (cartierManinIdeal k p) :=
  isMultiplicityOne_of_jacobianRank_eq (cartierManinTuple k p)
    fun _ hlam ↦ cartierManinJacobian_rank_eq_three hp2 hlam

/-- Over any algebraically closed field of odd prime characteristic `p`, the quotient of
`k[z₁, z₂, z₃]` by the genus-two Cartier–Manin ideal is reduced. -/
theorem isReduced_cartierManinQuotient_algClosed {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (k : Type*) [Field k] [IsAlgClosed k] [CharP k p] :
    IsReduced (MvPolynomial (Fin 3) k ⧸ cartierManinIdeal k p) :=
  isReduced_of_jacobianRank_eq (cartierManinTuple k p)
    fun _ hlam ↦ cartierManinJacobian_rank_eq_three hp2 hlam

private lemma map_cartierManinIdeal {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (p : ℕ) : (cartierManinIdeal R p).map (MvPolynomial.map φ) = cartierManinIdeal S p := by
  simp only [cartierManinIdeal_eq, Ideal.map_span, ← Set.range_comp]
  congr 1; ext f; simp [Function.comp_def, map_cartierManinTuple]

/-- The quotient of `𝔽_p[z₁, z₂, z₃]` by the genus-two Cartier–Manin ideal is reduced for every
odd prime `p`. -/
theorem isReduced_cartierManinQuotient {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    IsReduced (MvPolynomial (Fin 3) (ZMod p) ⧸ cartierManinIdeal (ZMod p) p) := by
  let K := AlgebraicClosure (ZMod p)
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  refine isReduced_quotient_of_map (K := K) (cartierManinIdeal (ZMod p) p) ?_
  rw [map_cartierManinIdeal]; exact isReduced_cartierManinQuotient_algClosed hp2 K

/-- The quotient of `𝔽_p[z₁, z₂, z₃]` by the genus-two Cartier–Manin ideal is Artinian for every
odd prime `p`. -/
theorem isArtinianRing_cartierManinQuotient {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    IsArtinianRing (MvPolynomial (Fin 3) (ZMod p) ⧸ cartierManinIdeal (ZMod p) p) := by
  let K := AlgebraicClosure (ZMod p)
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  refine isArtinianRing_quotient_of_map (K := K) (cartierManinIdeal (ZMod p) p) ?_
  rw [map_cartierManinIdeal]; exact isArtinianRing_cartierManinQuotient_algClosed hp2 K

/-- The affine superspeciality scheme `Spec (𝔽_p[z₁, z₂, z₃] ⧸ I)` is reduced for every odd
prime `p`. -/
theorem isReduced_cartierManinScheme {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    AlgebraicGeometry.IsReduced
      (AlgebraicGeometry.Spec
        (CommRingCat.of (MvPolynomial (Fin 3) (ZMod p) ⧸ cartierManinIdeal (ZMod p) p))) := by
  have := isReduced_cartierManinQuotient hp2; exact isReduced_spec_of_isReduced

/-- The affine superspeciality scheme `Spec (𝔽_p[z₁, z₂, z₃] ⧸ I)` is Artinian for every odd
prime `p`. -/
theorem isArtinianScheme_cartierManinScheme {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    AlgebraicGeometry.IsArtinianScheme
      (AlgebraicGeometry.Spec
        (CommRingCat.of (MvPolynomial (Fin 3) (ZMod p) ⧸ cartierManinIdeal (ZMod p) p))) := by
  have := isArtinianRing_cartierManinQuotient hp2; exact isArtinianScheme_spec_of_isArtinianRing

end TheoremB

section NonVacuityWitness

/-- Local primality witness for `5`, supplying `Field (ZMod 5)` for the characteristic-`5`
non-vacuity statements without adding a global instance. -/
local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private lemma rosenhainPolyEval_witness_char5 :
    rosenhainPolyEval (g := 2) (![(2 : ZMod 5), 3, 4]) = Polynomial.X ^ 5 - Polynomial.X := by
  change Polynomial.X * (Polynomial.X - 1) *
      ∏ k : Fin 3, (Polynomial.X - Polynomial.C ((![(2 : ZMod 5), 3, 4]) k)) = _
  rw [Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, map_ofNat]
  have h5 : (5 : Polynomial (ZMod 5)) = 0 := by
    rw [← map_ofNat Polynomial.C, show (5 : ZMod 5) = 0 by decide, map_zero]
  linear_combination (-2 * Polynomial.X ^ 4 + 7 * Polynomial.X ^ 3 - 10 * Polynomial.X ^ 2 +
    5 * Polynomial.X) * h5

/-- Intended-domain non-vacuity witness: the Rosenhain tuple `(2, 3, 4) ∈ 𝔽_5^3` (defining the
superspecial genus-two curve $y^2 = x^5 - x$ over $\mathbb{F}_5$) lies in the zero locus of the
Cartier–Manin ideal. -/
theorem superspecial_witness_char5 :
    (![(2 : ZMod 5), 3, 4] : Fin 3 → ZMod 5) ∈
      MvPolynomial.zeroLocus (ZMod 5) (cartierManinIdeal (ZMod 5) 5) := by
  rw [mem_zeroLocus_cartierManinIdeal_iff]; ext i j
  change ((rosenhainPolyEval (g := 2) ![(2 : ZMod 5), 3, 4]) ^ 2).coeff
      ((i.val + 1) * 5 - (j.val + 1)) = 0
  rw [rosenhainPolyEval_witness_char5,
    show (Polynomial.X ^ 5 - Polynomial.X : Polynomial (ZMod 5)) ^ 2 =
      Polynomial.X ^ 10 - Polynomial.C 2 * Polynomial.X ^ 6 + Polynomial.X ^ 2 by
        rw [map_ofNat]; ring]
  fin_cases i <;> fin_cases j <;> simp [Polynomial.coeff_X_pow, Polynomial.coeff_C_mul]

/-- The Cartier–Manin Jacobian matrix has full rank `3` at the superspecial point
`(2, 3, 4) ∈ 𝔽_5^3`. -/
theorem cartierManinJacobian_rank_witness_char5 :
    (cartierManinJacobian (ZMod 5) 5 ![(2 : ZMod 5), 3, 4]).rank = 3 :=
  cartierManinJacobian_rank_eq_three (by decide : (5 : ℕ) ≠ 2) superspecial_witness_char5

/-- Verification of the determinant-like identity at the superspecial point `(2, 3, 4) ∈ 𝔽_5^3`:
for every variable `r`, `∂_r c_4 · ∂_r c_8 - ∂_r c_9 · ∂_r c_3 = 0`. -/
theorem determinantLikeExpectation_witness_char5 (r : Fin 3) :
    MvPolynomial.eval (![(2 : ZMod 5), 3, 4])
        (MvPolynomial.pderiv r (cartierManinCoeff (ZMod 5) 5 2 (5 - 1))) *
      MvPolynomial.eval (![(2 : ZMod 5), 3, 4])
        (MvPolynomial.pderiv r (cartierManinCoeff (ZMod 5) 5 2 (2 * 5 - 2))) -
    MvPolynomial.eval (![(2 : ZMod 5), 3, 4])
        (MvPolynomial.pderiv r (cartierManinCoeff (ZMod 5) 5 2 (2 * 5 - 1))) *
      MvPolynomial.eval (![(2 : ZMod 5), 3, 4])
        (MvPolynomial.pderiv r (cartierManinCoeff (ZMod 5) 5 2 (5 - 2))) = 0 := by
  set lam : Fin 3 → ZMod 5 := ![(2 : ZMod 5), 3, 4]
  set P : Polynomial (MvPolynomial (Fin 3) (ZMod 5)) := rosenhainPoly (ZMod 5) 2
  have hP : P = Polynomial.X ^ 5 - Polynomial.C (1 + X 0 + X 1 + X 2) * Polynomial.X ^ 4 +
      Polynomial.C (X 0 + X 1 + X 2 + X 0 * X 1 + X 0 * X 2 + X 1 * X 2) * Polynomial.X ^ 3 -
      Polynomial.C (X 0 * X 1 + X 0 * X 2 + X 1 * X 2 + X 0 * X 1 * X 2) * Polynomial.X ^ 2 +
      Polynomial.C (X 0 * X 1 * X 2) * Polynomial.X := by
    change Polynomial.X * (Polynomial.X - 1) *
        ∏ s : Fin 3, (Polynomial.X - Polynomial.C (MvPolynomial.X s)) = _
    rw [Fin.prod_univ_three]; simp only [map_add, map_mul, map_one]; ring
  have hsq (k : ℕ) :
      MvPolynomial.eval lam (MvPolynomial.pderiv r (cartierManinCoeff (ZMod 5) 5 2 k)) =
        2 * ((if 5 < k + 1 then MvPolynomial.eval lam (MvPolynomial.pderiv r (P.coeff (k - 5)))
              else 0) -
            (if 1 < k + 1 then MvPolynomial.eval lam (MvPolynomial.pderiv r (P.coeff (k - 1)))
              else 0)) := by
    change MvPolynomial.eval lam (MvPolynomial.pderiv r ((P ^ 2).coeff k)) = _
    rw [sq, Polynomial.coeff_mul, map_sum, map_sum]
    have hswap : (∑ x ∈ Finset.antidiagonal k,
          MvPolynomial.eval lam (MvPolynomial.pderiv r (P.coeff x.1)) *
            MvPolynomial.eval lam (P.coeff x.2)) =
        ∑ x ∈ Finset.antidiagonal k,
          MvPolynomial.eval lam (P.coeff x.1) *
            MvPolynomial.eval lam (MvPolynomial.pderiv r (P.coeff x.2)) :=
      Finset.sum_equiv (Equiv.prodComm ℕ ℕ)
        (fun x ↦ by simp [Finset.mem_antidiagonal, add_comm]) (fun x _ ↦ by simp [mul_comm])
    have hev (m : ℕ) : MvPolynomial.eval lam (P.coeff m) =
        (Polynomial.X ^ 5 - Polynomial.X : Polynomial (ZMod 5)).coeff m := by
      rw [← Polynomial.coeff_map, eval_rosenhainPoly (g := 2) lam,
        rosenhainPolyEval_witness_char5]
    have h2 : ∑ x ∈ Finset.antidiagonal k,
          MvPolynomial.eval lam (MvPolynomial.pderiv r (P.coeff x.1 * P.coeff x.2)) =
        2 * ∑ x ∈ Finset.antidiagonal k,
          (Polynomial.X ^ 5 - Polynomial.X : Polynomial (ZMod 5)).coeff x.1 *
            MvPolynomial.eval lam (MvPolynomial.pderiv r (P.coeff x.2)) := by
      calc _ = (∑ x ∈ Finset.antidiagonal k,
              MvPolynomial.eval lam (MvPolynomial.pderiv r (P.coeff x.1)) *
                MvPolynomial.eval lam (P.coeff x.2)) +
            ∑ x ∈ Finset.antidiagonal k,
              MvPolynomial.eval lam (P.coeff x.1) *
                MvPolynomial.eval lam (MvPolynomial.pderiv r (P.coeff x.2)) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun x _ ↦ by rw [pderiv_mul, map_add, map_mul, map_mul]
        _ = _ := by
              rw [hswap, ← two_mul]
              congr 1; exact Finset.sum_congr rfl fun x _ ↦ by rw [hev x.1]
    rw [h2, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    congr 1
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X, sub_mul,
      Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_range, Nat.succ_eq_add_one]
  have hPcoeff (m : ℕ) : P.coeff m =
      (if m = 5 then 1 else 0) -
      (1 + X 0 + X 1 + X 2) * (if m = 4 then 1 else 0) +
      (X 0 + X 1 + X 2 + X 0 * X 1 + X 0 * X 2 + X 1 * X 2) * (if m = 3 then 1 else 0) -
      (X 0 * X 1 + X 0 * X 2 + X 1 * X 2 + X 0 * X 1 * X 2) * (if m = 2 then 1 else 0) +
      (X 0 * X 1 * X 2) * (if 1 = m then 1 else 0) := by
    rw [hP]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X]
  have hd4 : MvPolynomial.eval lam (MvPolynomial.pderiv r (P.coeff 4)) = -1 := by
    rw [hPcoeff]; fin_cases r <;> simp
  have hd3 : MvPolynomial.eval lam (MvPolynomial.pderiv r (P.coeff 3)) = -lam r := by
    rw [hPcoeff]; fin_cases r <;> simp +decide [lam]
  have hd2 : MvPolynomial.eval lam (MvPolynomial.pderiv r (P.coeff 2)) = -(lam r ^ 2) := by
    rw [hPcoeff]; fin_cases r <;> simp +decide [lam]
  have hd7 : MvPolynomial.eval lam (MvPolynomial.pderiv r (P.coeff 7)) = 0 := by
    rw [hPcoeff]; simp
  have hd8 : MvPolynomial.eval lam (MvPolynomial.pderiv r (P.coeff 8)) = 0 := by
    rw [hPcoeff]; simp
  rw [hsq, hsq, hsq, hsq]
  norm_num only
  simp only [hd4, hd3, hd2, hd7, hd8, ite_true, ite_false]
  ring

end NonVacuityWitness

end Papers.arxiv_2409_13212
