module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Cooper, Zhibin Du, "Note on the
   Spectra of Steiner Distance Hypermatrices", arXiv:2403.02287,
   https://arxiv.org/abs/2403.02287, DOI: https://doi.org/10.37236/12850. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02287.Defs
public import PaperLib.LinearAlgebra.NonnegativeTensor.AllOnesSpectrum

import PaperLib.LinearAlgebra.NonnegativeTensor.PerronFrobenius
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FinCases

/-!
# Section 2 Proof 2 (`thm:charpolyJ`), `n = 2` Factorization, and Spectral Radius of `D_k(K_2)`

Formalizes the second proof in Section 2 (`main.tex:166-200`) of
Cooper and Du's *Note on the Spectra of Steiner Distance Hypermatrices* (`arXiv:2403.02287`),
operating completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with
zero megatheorems:

1. **Cooper–Dutle characteristic polynomial of `J_n^k` (`\label{thm:charpolyJ}`,
   `main.tex:168-172`)**:
   - `thm_charpolyJ_pow`: expresses
     `((Hypermatrix.allOnesTensor k V).charPoly hk) ^ (k - 1)` using
     `Finset.piAntidiag (Finset.Icc 1 (k - 1)) (Fintype.card V)` and `j ∈ Finset.Icc 1 (k - 1)`,
     derived from `Hypermatrix.pow_charPoly_allOnesTensor_eq_prod_multinomial`.
2. **Shift identity (`main.tex:180-182`)**:
   - `charPoly_sub_unitTensor`: `(A - Hypermatrix.unitTensor k V).charPoly hk =`
     `(A.charPoly hk).comp (Polynomial.X + 1)` over any commutative ring `R`.
   - `charPoly_steinerHypermatrix_completeGraph_fin_two_eq_comp`: `φ_D(λ) = φ_2(λ + 1)`.
3. **Proof 2 of the `n = 2` characteristic polynomial and determinant (`main.tex:174-191`)**:
   - `charPoly_steinerHypermatrix_completeGraph_fin_two`: derived from
     `Hypermatrix.charPoly_allOnesTensor_fin_two` and the shift identity.
   - `charPoly_allOnesTensor_fin_two_from_charpolyJ` and
     `charPoly_steinerHypermatrix_completeGraph_fin_two_from_charpolyJ`: derived directly from
     `thm_charpolyJ_pow` by factoring `r_1 + ... + r_{k-1} = 2` over pairs `(j₁, j₂)` and
     canceling equal `(k - 1)`-th powers of monic polynomials over `ℂ`.
   - `steinerHyperdet_completeGraph_fin_two_from_charPoly_eval_zero`: recovers `det(D_k(K_2))` by
     evaluating `φ_D(0)`.
4. **Spectral radius of `D_k(K_2)` (Corollary, `main.tex:195-200`)**:
   - `spectralRadius_completeGraph_fin_two`: `ρ(D_k(K_2)) = 2 ^ (k - 1) - 1`.
   - `isEigenvalue_completeGraph_fin_two_iff`: exact characterization of all complex eigenvalues
     of `Hypermatrix.toComplex (D_k(K_2))`.
   - `norm_le_two_pow_sub_one_of_isEigenvalue` and
     `isEigenvalue_completeGraph_fin_two_two_pow_sub_one`: every complex eigenvalue satisfies
     `‖μ‖ ≤ 2 ^ (k - 1) - 1`, attained at `j = 0`.

## Main declarations

* `Papers.arxiv_2403_02287.thm_charpolyJ_pow`.
* `Papers.arxiv_2403_02287.charPoly_sub_unitTensor`,
  `Papers.arxiv_2403_02287.charPoly_steinerHypermatrix_completeGraph_fin_two_eq_comp`.
* `Papers.arxiv_2403_02287.charPoly_steinerHypermatrix_completeGraph_fin_two`,
  `Papers.arxiv_2403_02287.charPoly_allOnesTensor_fin_two_from_charpolyJ`,
  `Papers.arxiv_2403_02287.charPoly_steinerHypermatrix_completeGraph_fin_two_from_charpolyJ`,
  `Papers.arxiv_2403_02287.steinerHyperdet_completeGraph_fin_two_from_charPoly_eval_zero`.
* `Papers.arxiv_2403_02287.spectralRadius_completeGraph_fin_two`,
  `Papers.arxiv_2403_02287.isEigenvalue_completeGraph_fin_two_iff`,
  `Papers.arxiv_2403_02287.norm_le_two_pow_sub_one_of_isEigenvalue`,
  `Papers.arxiv_2403_02287.isEigenvalue_completeGraph_fin_two_two_pow_sub_one`.

## Source correspondence

* `\label{thm:charpolyJ}` (`main.tex:168-172`): `thm_charpolyJ_pow`.
* `n = 2` derivation (`main.tex:174-186`): `charPoly_sub_unitTensor`,
  `charPoly_steinerHypermatrix_completeGraph_fin_two_eq_comp`,
  `charPoly_steinerHypermatrix_completeGraph_fin_two`,
  `charPoly_allOnesTensor_fin_two_from_charpolyJ`,
  `charPoly_steinerHypermatrix_completeGraph_fin_two_from_charpolyJ`.
* Constant term recovery (`main.tex:187-191`):
  `steinerHyperdet_completeGraph_fin_two_from_charPoly_eval_zero`.
* Corollary (`main.tex:195-200`): `spectralRadius_completeGraph_fin_two`,
  `isEigenvalue_completeGraph_fin_two_iff`, `norm_le_two_pow_sub_one_of_isEigenvalue`,
  `isEigenvalue_completeGraph_fin_two_two_pow_sub_one`.

## Formalization Notes

None for `main.tex:166-200` (see `README.md#formalization-notes` for Theorem
`\ref{thm:mainthm}`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2403_02287

/-! ### Private Helpers -/

section PrivateHelpers

private lemma root_of_unity_pow_eq_one {m : ℕ} (hm : 1 ≤ m) :
    (Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))) ^ m = 1 := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hm0, Complex.exp_two_pi_mul_I]

private lemma root_of_unity_mod {m : ℕ} (hm : 1 ≤ m) (t : ℕ) :
    (Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))) ^ (t % m) =
      (Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))) ^ t := by
  have hpow := root_of_unity_pow_eq_one hm
  conv_rhs => rw [← Nat.div_add_mod t m, pow_add, pow_mul, hpow, one_pow, one_mul]

private lemma root_of_unity_Icc_eq_mod {m j : ℕ} (hm : 1 ≤ m) (_hj : j ∈ Finset.Icc 1 m) :
    (Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))) ^ j =
      (Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))) ^ (j % m) :=
  (root_of_unity_mod hm j).symm

private lemma fin_to_Icc_mem {m : ℕ} [NeZero m] (hm : 1 ≤ m) (i : Fin m) :
    (if i = 0 then m else (i : ℕ)) ∈ Finset.Icc 1 m := by
  rw [Finset.mem_Icc]
  by_cases hi : i = 0
  · subst hi; simp [hm]
  · have hi_pos : 1 ≤ (i : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi)
    have hi_le : (i : ℕ) ≤ m := le_of_lt i.isLt
    simp [hi, hi_pos, hi_le]

private lemma fin_to_Icc_mod {m : ℕ} [NeZero m] (hm : 1 ≤ m) (i : Fin m) :
    ⟨(if i = 0 then m else (i : ℕ)) % m, Nat.mod_lt _ hm⟩ = i := by
  apply Fin.ext
  by_cases hi : i = 0
  · subst hi; simp
  · simp [hi, Nat.mod_eq_of_lt i.isLt]

private lemma Icc_mod_to_fin_eq {m j : ℕ} [NeZero m] (hm : 1 ≤ m) (hj : j ∈ Finset.Icc 1 m) :
    (if (⟨j % m, Nat.mod_lt j hm⟩ : Fin m) = 0 then m else j % m) = j := by
  rw [Finset.mem_Icc] at hj
  rcases hj.2.eq_or_lt with hjm | hj_lt
  · have h0 : (⟨j % m, Nat.mod_lt j hm⟩ : Fin m) = 0 := Fin.ext (by simp [hjm])
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h, hjm]
  · have hj0 : j % m ≠ 0 := by
      rw [Nat.mod_eq_of_lt hj_lt]
      omega
    have hne : (⟨j % m, Nat.mod_lt j hm⟩ : Fin m) ≠ 0 := fun h ↦
      hj0 (by simpa using congrArg Fin.val h)
    rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, Nat.mod_eq_of_lt hj_lt]

private lemma sum_Icc_eq_sum_fin {m : ℕ} [NeZero m] {M : Type*} [AddCommMonoid M] (hm : 1 ≤ m)
    (f : ℕ → M) (g : Fin m → M)
    (hfg : ∀ j ∈ Finset.Icc 1 m, f j = g ⟨j % m, Nat.mod_lt j hm⟩) :
    ∑ j ∈ Finset.Icc 1 m, f j = ∑ i : Fin m, g i := by
  refine Finset.sum_bij (fun j _ ↦ ⟨j % m, Nat.mod_lt j hm⟩)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun j hj ↦ hfg j hj)
  · intro j₁ hj₁ j₂ hj₂ heq
    have h1 := Icc_mod_to_fin_eq hm hj₁
    have h2 := Icc_mod_to_fin_eq hm hj₂
    have hval : j₁ % m = j₂ % m := congrArg Fin.val heq
    rw [← h1, ← h2, heq, hval]
  · intro i _
    refine ⟨if i = 0 then m else (i : ℕ), fin_to_Icc_mem hm i, fin_to_Icc_mod hm i⟩

private lemma prod_Icc_eq_prod_fin {m : ℕ} [NeZero m] {M : Type*} [CommMonoid M] (hm : 1 ≤ m)
    (f : ℕ → M) (g : Fin m → M)
    (hfg : ∀ j ∈ Finset.Icc 1 m, f j = g ⟨j % m, Nat.mod_lt j hm⟩) :
    ∏ j ∈ Finset.Icc 1 m, f j = ∏ i : Fin m, g i := by
  refine Finset.prod_bij (fun j _ ↦ ⟨j % m, Nat.mod_lt j hm⟩)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun j hj ↦ hfg j hj)
  · intro j₁ hj₁ j₂ hj₂ heq
    have h1 := Icc_mod_to_fin_eq hm hj₁
    have h2 := Icc_mod_to_fin_eq hm hj₂
    have hval : j₁ % m = j₂ % m := congrArg Fin.val heq
    rw [← h1, ← h2, heq, hval]
  · intro i _
    refine ⟨if i = 0 then m else (i : ℕ), fin_to_Icc_mem hm i, fin_to_Icc_mod hm i⟩

private lemma eval_mvPoly_monomial {R S : Type*} [CommRing R] [CommRing S]
    (g : MvPolynomial (Fin 2) R →+* S) (d : Fin 2 →₀ ℕ) (c : R) :
    g (MvPolynomial.monomial d c) =
      g (MvPolynomial.C c) * g (MvPolynomial.X 0) ^ d 0 * g (MvPolynomial.X 1) ^ d 1 := by
  rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd]
  dsimp only [Finsupp.prod]
  simp_rw [map_pow]
  have hfin :
      (∏ i ∈ d.support, g (MvPolynomial.X i) ^ d i) =
        ∏ i : Fin 2, g (MvPolynomial.X i) ^ d i :=
    Finset.prod_subset (Finset.subset_univ d.support) fun i _ hi ↦ by
      rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
  rw [hfin, Fin.prod_univ_two, mul_assoc]

private lemma charPoly_monic {k : ℕ} (hk : 2 ≤ k) {V R : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] [CommRing R] (A : Hypermatrix k V R) : (A.charPoly hk).Monic := by
  classical
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Subsingleton.elim _ _
  have : Nontrivial R := hnt
  let D : ℕ := Fintype.card V * (k - 1) ^ (Fintype.card V - 1)
  let M : Hypermatrix k V (MvPolynomial (Fin 2) R) :=
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) R) •
        (Hypermatrix.unitTensor k V : Hypermatrix k V (MvPolynomial (Fin 2) R)) -
      (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) •
        (fun m ↦ MvPolynomial.C (A m) : Hypermatrix k V (MvPolynomial (Fin 2) R))
  let H : MvPolynomial (Fin 2) R := Hypermatrix.resultantDet hk M
  let φ : MvPolynomial (Fin 2) R →+* Polynomial (MvPolynomial (Fin 2) R) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
      (fun i ↦ Polynomial.X * Polynomial.C (MvPolynomial.X i))
  have hφ_mon : ∀ (d : Fin 2 →₀ ℕ) (c : R),
      φ (MvPolynomial.monomial d c) =
        Polynomial.C (MvPolynomial.monomial d c) * Polynomial.X ^ (d 0 + d 1) := by
    intro d c
    rw [eval_mvPoly_monomial φ d c,
      eval_mvPoly_monomial (Polynomial.C : MvPolynomial (Fin 2) R →+* _) d c]
    simp only [φ, RingHom.comp_apply, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
      mul_pow, ← map_pow]
    ring
  have hφ_H : φ H = Polynomial.X ^ D * Polynomial.C H := by
    have hmap := Hypermatrix.map_resultantDet hk φ M
    change φ H = _ at hmap
    have hmat : (fun m ↦ φ (M m)) =
        (Polynomial.X : Polynomial (MvPolynomial (Fin 2) R)) • fun m ↦ Polynomial.C (M m) := by
      funext m
      simp only [M, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul,
        show φ (MvPolynomial.X 0) = Polynomial.X * Polynomial.C (MvPolynomial.X 0) by simp [φ],
        show φ (MvPolynomial.X 1) = Polynomial.X * Polynomial.C (MvPolynomial.X 1) by simp [φ],
        show φ (MvPolynomial.C (A m)) = Polynomial.C (MvPolynomial.C (A m)) by simp [φ]]
      have hunit :
          φ ((Hypermatrix.unitTensor k V : Hypermatrix k V (MvPolynomial (Fin 2) R)) m) =
            Polynomial.C
              ((Hypermatrix.unitTensor k V : Hypermatrix k V (MvPolynomial (Fin 2) R)) m) := by
        rw [Hypermatrix.unitTensor_apply_of_pos (by omega)]
        split_ifs <;> simp
      rw [hunit]
      ring
    rw [hmap, hmat, Hypermatrix.resultantDet_smul hk,
      ← Hypermatrix.map_resultantDet hk Polynomial.C]
  have hhom : ∀ d ∈ H.support, d 0 + d 1 = D := by
    intro d hd
    have hcoeff_eq := congrArg (fun p : Polynomial (MvPolynomial (Fin 2) R) ↦
      (p.coeff D).coeff d) hφ_H
    have hrhs : ((Polynomial.X ^ D * Polynomial.C H).coeff D).coeff d = H.coeff d := by
      rw [mul_comm, Polynomial.coeff_C_mul_X_pow, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hlhs : ((φ H).coeff D).coeff d = if d 0 + d 1 = D then H.coeff d else 0 := by
      conv_lhs => rw [H.as_sum, map_sum]
      simp_rw [hφ_mon]
      have hsum_coeff :
          (∑ x ∈ H.support,
              Polynomial.C (MvPolynomial.monomial x (H.coeff x)) *
                Polynomial.X ^ (x 0 + x 1)).coeff D =
            ∑ x ∈ H.support,
              (Polynomial.C (MvPolynomial.monomial x (H.coeff x)) *
                Polynomial.X ^ (x 0 + x 1)).coeff D := by
        change (Polynomial.lcoeff (MvPolynomial (Fin 2) R) D) _ = _
        rw [map_sum]
        rfl
      rw [hsum_coeff]
      simp_rw [Polynomial.coeff_C_mul_X_pow]
      rw [MvPolynomial.coeff_sum]
      simp_rw [apply_ite (fun p : MvPolynomial (Fin 2) R ↦ p.coeff d),
        AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single d]
      · simp [eq_comm]
      · intro e _ hed
        simp [hed]
      · intro hd_not
        exact absurd hd hd_not
    rw [hlhs, hrhs] at hcoeff_eq
    by_contra hne
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hcoeff_eq
    exact MvPolynomial.mem_support_iff.mp hd hcoeff_eq.symm
  let ev₀ : MvPolynomial (Fin 2) R →+* R :=
    MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then 1 else 0)
  have hev₀ : ev₀ H = 1 := by
    have hmap := Hypermatrix.map_resultantDet hk ev₀ M
    change ev₀ H = _ at hmap
    have hmat : (fun m ↦ ev₀ (M m)) = (Hypermatrix.unitTensor k V : Hypermatrix k V R) := by
      funext m
      simp only [M, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul,
        show ev₀ (MvPolynomial.X 0) = 1 by simp [ev₀],
        show ev₀ (MvPolynomial.X 1) = 0 by simp [ev₀], one_mul, zero_mul, sub_zero]
      rw [Hypermatrix.unitTensor_apply_of_pos (by omega),
        Hypermatrix.unitTensor_apply_of_pos (by omega)]
      split_ifs <;> simp
    rw [hmap, hmat, Hypermatrix.resultantDet_unitTensor hk]
  let d₀ : Fin 2 →₀ ℕ := Finsupp.single 0 D
  have hd₀_coeff : H.coeff d₀ = 1 := by
    have hsum : ev₀ H = ∑ d ∈ H.support, H.coeff d * (if d 1 = 0 then 1 else 0) := by
      conv_lhs => rw [H.as_sum, map_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [eval_mvPoly_monomial ev₀ d (H.coeff d)]
      simp [ev₀, one_pow, zero_pow_eq]
    have hmem : d₀ ∈ H.support := by
      by_contra hnot
      have h0 : ev₀ H = 0 := by
        rw [hsum]
        refine Finset.sum_eq_zero fun d hd ↦ ?_
        have hd1 : d 1 ≠ 0 := by
          intro h1
          apply hnot
          have hdeg := hhom d hd
          have heq : d = d₀ := by
            ext i
            fin_cases i
            · simp [d₀]; omega
            · simp [d₀, h1]
          rwa [← heq]
        simp [hd1]
      rw [hev₀] at h0
      exact one_ne_zero h0
    have hsum_single : ev₀ H = H.coeff d₀ := by
      rw [hsum, Finset.sum_eq_single d₀]
      · simp [d₀]
      · intro d hd hne
        have hd1 : d 1 ≠ 0 := by
          intro h1
          apply hne
          have hdeg := hhom d hd
          ext i
          fin_cases i
          · simp [d₀]; omega
          · simp [d₀, h1]
        simp [hd1]
      · intro hnot2; exact absurd hmem hnot2
    rw [← hsum_single, hev₀]
  let ev₁ : MvPolynomial (Fin 2) R →+* Polynomial R :=
    MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin 2 ↦ if i = 0 then Polynomial.X else 1)
  have hev₁ : ev₁ H = A.charPoly hk := by
    have hmap := Hypermatrix.map_resultantDet hk ev₁ M
    change ev₁ H = _ at hmap
    rw [hmap, Hypermatrix.charPoly_def]
    congr 1
    funext m
    simp only [M, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul,
      show ev₁ (MvPolynomial.X 0) = Polynomial.X by simp [ev₁],
      show ev₁ (MvPolynomial.X 1) = 1 by simp [ev₁],
      show ev₁ (MvPolynomial.C (A m)) = Polynomial.C (A m) by simp [ev₁], one_mul]
    congr 1
    rw [Hypermatrix.unitTensor_apply_of_pos (by omega),
      Hypermatrix.unitTensor_apply_of_pos (by omega)]
    split_ifs <;> simp
  have hd₀_mem : d₀ ∈ H.support := by
    rw [MvPolynomial.mem_support_iff, hd₀_coeff]
    exact one_ne_zero
  have hchar : A.charPoly hk =
      Polynomial.X ^ D +
        ∑ d ∈ H.support.erase d₀, Polynomial.C (H.coeff d) * Polynomial.X ^ d 0 := by
    rw [← hev₁]
    conv_lhs => rw [H.as_sum, map_sum, ← Finset.add_sum_erase H.support _ hd₀_mem]
    have hterm : ∀ d : Fin 2 →₀ ℕ,
        ev₁ (MvPolynomial.monomial d (H.coeff d)) =
          Polynomial.C (H.coeff d) * Polynomial.X ^ d 0 := fun d ↦ by
      rw [eval_mvPoly_monomial ev₁ d (H.coeff d)]
      simp [ev₁]
    simp_rw [hterm]
    congr 1
    simp [d₀, hd₀_coeff]
  rw [hchar]
  refine (Polynomial.monic_X_pow D).add_of_left ?_
  have hdeg_tail :
      (∑ d ∈ H.support.erase d₀, Polynomial.C (H.coeff d) * Polynomial.X ^ d 0).degree <
        (D : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe D)).mpr fun d hd ↦ ?_
    have hd_mem : d ∈ H.support := Finset.mem_of_mem_erase hd
    have hd_ne : d ≠ d₀ := (Finset.mem_erase.mp hd).1
    have hdeg := hhom d hd_mem
    have hd1_ne : d 1 ≠ 0 := by
      intro h1
      apply hd_ne
      ext i
      fin_cases i
      · simp [d₀]; omega
      · simp [d₀, h1]
    have hd0_lt : d 0 < D := by omega
    refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_
    exact WithBot.coe_lt_coe.mpr hd0_lt
  simpa [Polynomial.degree_X_pow] using hdeg_tail

private lemma eq_of_monic_of_pow_eq {m : ℕ} (hm : 1 ≤ m) {p q : Polynomial ℂ}
    (hp : p.Monic) (hq : q.Monic) (hpow : p ^ m = q ^ m) : p = q := by
  have hroots : p.roots = q.roots := by
    have hr := congrArg Polynomial.roots hpow
    rw [Polynomial.roots_pow, Polynomial.roots_pow] at hr
    ext a
    have hc := congrArg (fun s : Multiset ℂ ↦ s.count a) hr
    simp only [Multiset.count_nsmul] at hc
    exact Nat.mul_left_cancel (by omega : 0 < m) hc
  have hp_sp : p.Splits := IsAlgClosed.splits p
  have hq_sp : q.Splits := IsAlgClosed.splits q
  rw [hp_sp.eq_prod_roots, hq_sp.eq_prod_roots, hp.leadingCoeff, hq.leadingCoeff, hroots]

private lemma comp_X_add_one_allOnes_fin_two_rhs {k : ℕ} :
    (Polynomial.X ^ (k - 1) *
        ∏ j : Fin (k - 1),
          (Polynomial.X - Polynomial.C
            ((1 + Complex.exp (2 * Real.pi * Complex.I / ((k - 1 : ℕ) : ℂ)) ^ (j : ℕ)) ^
              (k - 1)))).comp (Polynomial.X + 1) =
      (Polynomial.X + 1) ^ (k - 1) *
        ∏ j : Fin (k - 1),
          (Polynomial.X - Polynomial.C
            ((1 + Complex.exp (2 * Real.pi * Complex.I / ((k - 1 : ℕ) : ℂ)) ^ (j : ℕ)) ^
              (k - 1) - 1)) := by
  let f : Polynomial ℂ →+* Polynomial ℂ :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.X + 1)
  change f _ = _
  simp only [map_mul, map_pow, map_prod, map_sub, f, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_X, Polynomial.eval₂_C]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [map_one]
  ring

end PrivateHelpers

/-! ### 1. Theorem `\label{thm:charpolyJ}` (`main.tex:168-172`) -/

section ThmCharpolyJ

/-- **Theorem `\ref{thm:charpolyJ}`** (`main.tex:168-172`): Cooper–Dutle characteristic polynomial
of the order-`k` all-ones hypermatrix `J_n^k` on a finite vertex set `V` of cardinality `n ≥ 2`,
raised to the `(k - 1)`-th power so that multinomial exponents are integers and indexed by
`r ∈ Finset.piAntidiag (Finset.Icc 1 (k - 1)) (Fintype.card V)`. -/
theorem thm_charpolyJ_pow {k : ℕ} {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (hn : 2 ≤ Fintype.card V) (hk : 2 ≤ k) :
    ((Hypermatrix.allOnesTensor k V : Hypermatrix k V ℂ).charPoly hk) ^ (k - 1) =
      Polynomial.X ^ ((k - 1) * (Fintype.card V - 1) * (k - 1) ^ (Fintype.card V - 1)) *
        ∏ r ∈ Finset.piAntidiag (Finset.Icc 1 (k - 1)) (Fintype.card V),
          (Polynomial.X - Polynomial.C
            ((∑ j ∈ Finset.Icc 1 (k - 1), (r j : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I / ((k - 1 : ℕ) : ℂ)) ^ j) ^ (k - 1))) ^
                Nat.multinomial (Finset.Icc 1 (k - 1)) r := by
  let m : ℕ := k - 1
  have hm : 1 ≤ m := by omega
  have : NeZero m := ⟨by omega⟩
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  rw [Hypermatrix.pow_charPoly_allOnesTensor_eq_prod_multinomial hn hk]
  congr 1
  let mapR (r : Fin m → ℕ) (j : ℕ) : ℕ :=
    if j ∈ Finset.Icc 1 m then r ⟨j % m, Nat.mod_lt j hm⟩ else 0
  have hsum_r : ∀ r : Fin m → ℕ, ∑ j ∈ Finset.Icc 1 m, mapR r j = ∑ i : Fin m, r i := fun r ↦
    sum_Icc_eq_sum_fin hm (mapR r) r fun j hj ↦ by
      dsimp only [mapR]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]
  have hprod_fact : ∀ r : Fin m → ℕ,
      ∏ j ∈ Finset.Icc 1 m, Nat.factorial (mapR r j) = ∏ i : Fin m, Nat.factorial (r i) :=
    fun r ↦ prod_Icc_eq_prod_fin hm (fun j ↦ Nat.factorial (mapR r j))
      (fun i ↦ Nat.factorial (r i)) fun j hj ↦ by
        dsimp only [mapR]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]
  refine Finset.prod_bij (fun r _ ↦ mapR r) ?_ ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_piAntidiag] at hr ⊢
    refine ⟨(hsum_r r).trans hr.1, fun j hj ↦ ?_⟩
    by_cases hjI : j ∈ Finset.Icc 1 m
    · exact hjI
    · dsimp only [mapR] at hj
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjI] at hj
      exact absurd rfl hj
  · intro r₁ _ r₂ _ heq
    funext i
    have hj : (if i = 0 then m else (i : ℕ)) ∈ Finset.Icc 1 m := fin_to_Icc_mem hm i
    have hval := congrFun heq (if i = 0 then m else (i : ℕ))
    dsimp only [mapR] at hval
    simp_rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h, fin_to_Icc_mod hm i] at hval
    exact hval
  · intro s hs
    rw [Finset.mem_piAntidiag] at hs
    let r : Fin m → ℕ := fun i ↦ s (if i = 0 then m else (i : ℕ))
    refine ⟨r, Finset.mem_piAntidiag.mpr ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩, ?_⟩
    · rw [← sum_Icc_eq_sum_fin hm s r fun j hj ↦ by
        dsimp only [r]
        rw [Icc_mod_to_fin_eq hm hj]]
      exact hs.1
    · funext j
      by_cases hj : j ∈ Finset.Icc 1 m
      · dsimp only [mapR, r]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h, Icc_mod_to_fin_eq hm hj]
      · have hs0 : s j = 0 := by
          by_contra hne
          exact hj (hs.2 j hne)
        dsimp only [mapR]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, hs0]
  · intro r _
    have hmult : Nat.multinomial Finset.univ r = Nat.multinomial (Finset.Icc 1 m) (mapR r) := by
      have h1 := Nat.multinomial_spec Finset.univ r
      have h2 := Nat.multinomial_spec (Finset.Icc 1 m) (mapR r)
      rw [hsum_r r, hprod_fact r] at h2
      have hpos : 0 < ∏ i : Fin m, Nat.factorial (r i) :=
        Finset.prod_pos fun i _ ↦ Nat.factorial_pos _
      exact mul_left_cancel₀ hpos.ne' (h1.trans h2.symm)
    have hsum_c :
        (∑ i : Fin m, (r i : ℂ) * ζ ^ (i : ℕ)) =
          ∑ j ∈ Finset.Icc 1 m, ((mapR r j : ℂ) * ζ ^ j) := by
      symm
      refine sum_Icc_eq_sum_fin hm _ _ fun j hj ↦ ?_
      dsimp only [mapR]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h, root_of_unity_Icc_eq_mod hm hj]
    rw [hmult, hsum_c]

end ThmCharpolyJ

/-! ### 2. Shift Identity (`main.tex:180-182`) -/

section ShiftIdentity

/-- Characteristic polynomial shift identity over any commutative ring `R`:
`φ_{A - I}(λ) = φ_A(λ + 1)`. -/
theorem charPoly_sub_unitTensor {k : ℕ} (hk : 2 ≤ k) {V R : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] [CommRing R] (A : Hypermatrix k V R) :
    (A - Hypermatrix.unitTensor k V).charPoly hk = (A.charPoly hk).comp (Polynomial.X + 1) := by
  let f : Polynomial R →+* Polynomial R := Polynomial.eval₂RingHom Polynomial.C (Polynomial.X + 1)
  rw [Hypermatrix.charPoly_def, Hypermatrix.charPoly_def,
    show (Hypermatrix.resultantDet hk
        ((Polynomial.X : Polynomial R) •
          (Hypermatrix.unitTensor k V : Hypermatrix k V (Polynomial R)) -
          fun m ↦ Polynomial.C (A m))).comp (Polynomial.X + 1) =
      f (Hypermatrix.resultantDet hk
        ((Polynomial.X : Polynomial R) •
          (Hypermatrix.unitTensor k V : Hypermatrix k V (Polynomial R)) -
          fun m ↦ Polynomial.C (A m))) from rfl,
    Hypermatrix.map_resultantDet hk f]
  congr 1
  funext m
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, f,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Polynomial.eval₂_C]
  have hunit :
      Polynomial.eval₂ Polynomial.C (Polynomial.X + 1)
          ((Hypermatrix.unitTensor k V : Hypermatrix k V (Polynomial R)) m) =
        (Hypermatrix.unitTensor k V : Hypermatrix k V (Polynomial R)) m := by
    rw [Hypermatrix.unitTensor_apply_of_pos (by omega)]
    split_ifs <;> simp
  have hunitC :
      Polynomial.C ((Hypermatrix.unitTensor k V : Hypermatrix k V R) m) =
        (Hypermatrix.unitTensor k V : Hypermatrix k V (Polynomial R)) m := by
    rw [Hypermatrix.unitTensor_apply_of_pos (by omega),
      Hypermatrix.unitTensor_apply_of_pos (by omega)]
    split_ifs <;> simp
  rw [hunit, hunitC]
  ring

/-- Shift relation between `D_k(K_2)` and `J_2^k` (`main.tex:180-182`): `φ_D(λ) = φ_2(λ + 1)`. -/
theorem charPoly_steinerHypermatrix_completeGraph_fin_two_eq_comp {k : ℕ} (hk : 2 ≤ k) :
    ((SimpleGraph.completeGraph (Fin 2)).steinerHypermatrix k :
        Hypermatrix k (Fin 2) ℂ).charPoly hk =
      ((Hypermatrix.allOnesTensor k (Fin 2) : Hypermatrix k (Fin 2) ℂ).charPoly hk).comp
        (Polynomial.X + 1) := by
  rw [SimpleGraph.steinerHypermatrix_completeGraph_fin_two_eq_allOnes_sub_unit (by omega),
    charPoly_sub_unitTensor hk]

end ShiftIdentity

/-! ### 3. Proof 2: `n = 2` Characteristic Polynomial & Determinant (`main.tex:174-191`) -/

section ProofTwo

/-- Unconditional complex characteristic polynomial of `D_k(K_2)` via
`Hypermatrix.charPoly_allOnesTensor_fin_two` and the shift identity. -/
theorem charPoly_steinerHypermatrix_completeGraph_fin_two {k : ℕ} (hk : 2 ≤ k) :
    ((SimpleGraph.completeGraph (Fin 2)).steinerHypermatrix k :
        Hypermatrix k (Fin 2) ℂ).charPoly hk =
      (Polynomial.X + 1) ^ (k - 1) *
        ∏ j : Fin (k - 1),
          (Polynomial.X - Polynomial.C
            ((1 + Complex.exp (2 * Real.pi * Complex.I / ((k - 1 : ℕ) : ℂ)) ^ (j : ℕ)) ^
              (k - 1) - 1)) := by
  rw [charPoly_steinerHypermatrix_completeGraph_fin_two_eq_comp hk,
    Hypermatrix.charPoly_allOnesTensor_fin_two hk, comp_X_add_one_allOnes_fin_two_rhs]

private lemma card_pair_fiber_eq_multinomial {S : Finset ℕ} {r : ℕ → ℕ}
    [DecidablePred fun p : ℕ × ℕ ↦
      (fun j ↦ (if j = p.1 then 1 else 0) + (if j = p.2 then 1 else 0)) = r]
    (hr : r ∈ Finset.piAntidiag S 2) :
    ((S ×ˢ S).filter fun p : ℕ × ℕ ↦
        (fun j ↦ (if j = p.1 then 1 else 0) + (if j = p.2 then 1 else 0)) = r).card =
      Nat.multinomial S r := by
  classical
  rw [Finset.mem_piAntidiag] at hr
  rcases hr with ⟨hr_sum, hr_supp⟩
  change ∑ x ∈ S, r x = 2 at hr_sum
  let pairHist (p : ℕ × ℕ) (j : ℕ) : ℕ := (if j = p.1 then 1 else 0) + (if j = p.2 then 1 else 0)
  by_cases htwo : ∃ a ∈ S, r a = 2
  · obtain ⟨a, haS, hra⟩ := htwo
    have hzero : ∀ j, j ≠ a → r j = 0 := fun j hja ↦ by
      by_cases hjS : j ∈ S
      · have h1 := Finset.add_sum_erase S r haS
        have h2 : r j ≤ ∑ x ∈ S.erase a, r x :=
          Finset.single_le_sum (fun x _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hja, hjS⟩)
        omega
      · by_contra hne
        exact hjS (hr_supp j hne)
    have hfilt : (S ×ˢ S).filter (fun p ↦ pairHist p = r) = {(a, a)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨_, hxy⟩
        have hx1 : 1 ≤ r x := by
          have := congrFun hxy x
          simp only [pairHist, ↓reduceIte] at this
          omega
        have hy1 : 1 ≤ r y := by
          have := congrFun hxy y
          simp only [pairHist, ↓reduceIte] at this
          omega
        refine ⟨?_, ?_⟩ <;> by_contra hne
        · rw [hzero x hne] at hx1; omega
        · rw [hzero y hne] at hy1; omega
      · rintro ⟨hx_eq, hy_eq⟩
        rw [hx_eq, hy_eq]
        refine ⟨⟨haS, haS⟩, funext fun j ↦ ?_⟩
        by_cases hja : j = a
        · rw [hja, hra]; simp [pairHist]
        · simp [pairHist, hja, hzero j hja]
    have hprod_f : ∏ j ∈ S, Nat.factorial (r j) = 2 := by
      rw [← Finset.mul_prod_erase S _ haS, hra]
      have h1 : ∏ j ∈ S.erase a, Nat.factorial (r j) = 1 :=
        Finset.prod_eq_one fun j hj ↦ by rw [hzero j (Finset.mem_erase.mp hj).1]; rfl
      simp [h1]
    have hspec := Nat.multinomial_spec S r
    rw [hr_sum, hprod_f, Nat.factorial_two] at hspec
    convert (by rw [hfilt, Finset.card_singleton]; omega :
      ((S ×ˢ S).filter fun p ↦ pairHist p = r).card = Nat.multinomial S r)
  · push Not at htwo
    have hle1 : ∀ j ∈ S, r j ≤ 1 := fun j hj ↦ by
      have hle : r j ≤ ∑ x ∈ S, r x :=
        Finset.single_le_sum (fun x _ ↦ Nat.zero_le _) hj
      have hne2 := htwo j hj
      omega
    have hex_a : ∃ a ∈ S, r a = 1 := by
      by_contra hno
      push Not at hno
      have h0 : ∑ x ∈ S, r x = 0 := Finset.sum_eq_zero fun x hx ↦ by
        have := hle1 x hx
        have := hno x hx
        omega
      omega
    obtain ⟨a, haS, hra⟩ := hex_a
    have hsum_er : ∑ x ∈ S.erase a, r x = 1 := by
      have := Finset.add_sum_erase S r haS
      omega
    have hex_b : ∃ b ∈ S.erase a, r b = 1 := by
      by_contra hno
      push Not at hno
      have h0 : ∑ x ∈ S.erase a, r x = 0 := Finset.sum_eq_zero fun x hx ↦ by
        have hxS := Finset.mem_of_mem_erase hx
        have := hle1 x hxS
        have := hno x hx
        omega
      omega
    obtain ⟨b, hb_er, hrb⟩ := hex_b
    have hba : b ≠ a := (Finset.mem_erase.mp hb_er).1
    have hbS : b ∈ S := Finset.mem_of_mem_erase hb_er
    have hzero : ∀ j, j ≠ a → j ≠ b → r j = 0 := fun j hja hjb ↦ by
      by_cases hjS : j ∈ S
      · have hj_er : j ∈ (S.erase a).erase b :=
          Finset.mem_erase.mpr ⟨hjb, Finset.mem_erase.mpr ⟨hja, hjS⟩⟩
        have hsum_er2 : r b + ∑ x ∈ (S.erase a).erase b, r x = 1 :=
          (Finset.add_sum_erase (S.erase a) r hb_er).trans hsum_er
        have hle2 : r j ≤ ∑ x ∈ (S.erase a).erase b, r x :=
          Finset.single_le_sum (fun x _ ↦ Nat.zero_le _) hj_er
        omega
      · by_contra hne
        exact hjS (hr_supp j hne)
    have hfilt : (S ×ˢ S).filter (fun p ↦ pairHist p = r) = {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨_, hxy⟩
        have hsum_xy : x = a ∨ x = b := by
          by_contra hnot
          rw [not_or] at hnot
          have hx1 := congrFun hxy x
          rw [hzero x hnot.1 hnot.2] at hx1
          simp only [pairHist, ↓reduceIte] at hx1
          omega
        have hy_cond : y = a ∨ y = b := by
          by_contra hnot
          rw [not_or] at hnot
          have hy1 := congrFun hxy y
          rw [hzero y hnot.1 hnot.2] at hy1
          simp only [pairHist, ↓reduceIte] at hy1
          omega
        rcases hsum_xy with hx_eq | hx_eq <;> rcases hy_cond with hy_eq | hy_eq
        · have ha2 := congrFun hxy a
          rw [hx_eq, hy_eq] at ha2
          simp [pairHist] at ha2
          omega
        · exact Or.inl ⟨hx_eq, hy_eq⟩
        · exact Or.inr ⟨hx_eq, hy_eq⟩
        · have hb2 := congrFun hxy b
          rw [hx_eq, hy_eq] at hb2
          simp [pairHist] at hb2
          omega
      · rintro (⟨hx_eq, hy_eq⟩ | ⟨hx_eq, hy_eq⟩)
        · rw [hx_eq, hy_eq]
          refine ⟨⟨haS, hbS⟩, funext fun j ↦ ?_⟩
          by_cases hja : j = a
          · subst hja; simp [pairHist, hra, hba.symm]
          · by_cases hjb : j = b
            · subst hjb; simp [pairHist, hrb, hba]
            · simp [pairHist, hja, hjb, hzero j hja hjb]
        · rw [hx_eq, hy_eq]
          refine ⟨⟨hbS, haS⟩, funext fun j ↦ ?_⟩
          by_cases hja : j = a
          · subst hja; simp [pairHist, hra, hba.symm]
          · by_cases hjb : j = b
            · subst hjb; simp [pairHist, hrb, hba]
            · simp [pairHist, hja, hjb, hzero j hja hjb]
    have hprod_f : ∏ j ∈ S, Nat.factorial (r j) = 1 := by
      rw [← Finset.mul_prod_erase S _ haS, ← Finset.mul_prod_erase (S.erase a) _ hb_er, hra, hrb]
      have h1 : ∏ j ∈ (S.erase a).erase b, Nat.factorial (r j) = 1 :=
        Finset.prod_eq_one fun j hj ↦ by
          have hj1 := Finset.mem_erase.mp hj
          have hj2 := Finset.mem_erase.mp hj1.2
          rw [hzero j hj2.1 hj1.1]; rfl
      simp [h1]
    have hne_pair : ((a, b) : ℕ × ℕ) ≠ (b, a) := by simp [hba.symm]
    have hspec := Nat.multinomial_spec S r
    rw [hr_sum, hprod_f, one_mul] at hspec
    convert (by rw [hfilt, Finset.card_pair hne_pair]; exact hspec.symm :
      ((S ×ˢ S).filter fun p ↦ pairHist p = r).card = Nat.multinomial S r)

/-- **Proof 2 (`n = 2` specialization, `main.tex:174-179`)**: derives the un-powered `n = 2`
characteristic polynomial factorization of `allOnesTensor k (Fin 2)` directly from
`thm_charpolyJ_pow` by expanding the `r₁ + ... + r_{k-1} = 2` product over pairs `(j₁, j₂)` and
canceling equal `(k - 1)`-th powers of monic polynomials over `ℂ`. -/
theorem charPoly_allOnesTensor_fin_two_from_charpolyJ {k : ℕ} (hk : 2 ≤ k) :
    (Hypermatrix.allOnesTensor k (Fin 2) : Hypermatrix k (Fin 2) ℂ).charPoly hk =
      Polynomial.X ^ (k - 1) *
        ∏ j : Fin (k - 1),
          (Polynomial.X - Polynomial.C
            ((1 + Complex.exp (2 * Real.pi * Complex.I / ((k - 1 : ℕ) : ℂ)) ^ (j : ℕ)) ^
              (k - 1))) := by
  classical
  let m : ℕ := k - 1
  have hm : 1 ≤ m := by omega
  have : NeZero m := ⟨by omega⟩
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  have hζ_pow : ζ ^ m = 1 := root_of_unity_pow_eq_one hm
  have hζ_mod : ∀ t : ℕ, ζ ^ (t % m) = ζ ^ t := root_of_unity_mod hm
  let P : Polynomial ℂ :=
    (Hypermatrix.allOnesTensor k (Fin 2) : Hypermatrix k (Fin 2) ℂ).charPoly hk
  let Q : Polynomial ℂ :=
    Polynomial.X ^ m *
      ∏ j : Fin m, (Polynomial.X - Polynomial.C ((1 + ζ ^ (j : ℕ)) ^ m))
  have hP_pow := thm_charpolyJ_pow (k := k) (V := Fin 2) (by simp) hk
  simp only [Fintype.card_fin, show 2 - 1 = 1 from rfl, pow_one, mul_one] at hP_pow
  let S : Finset ℕ := Finset.Icc 1 m
  let pairHist (p : ℕ × ℕ) (j : ℕ) : ℕ :=
    (if j = p.1 then 1 else 0) + (if j = p.2 then 1 else 0)
  have hmaps : ∀ p ∈ S ×ˢ S, pairHist p ∈ Finset.piAntidiag S 2 := fun p hp ↦ by
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rw [Finset.mem_piAntidiag]
    refine ⟨?_, fun j hj ↦ ?_⟩
    · simp only [pairHist, Finset.sum_add_distrib, Finset.sum_ite_eq', hp1, hp2, ↓reduceIte]
    · by_contra hnot
      have h1 : j ≠ p.1 := fun h ↦ hnot (h ▸ hp1)
      have h2 : j ≠ p.2 := fun h ↦ hnot (h ▸ hp2)
      simp [pairHist, h1, h2] at hj
  have hfib :
      (∏ p ∈ S ×ˢ S, (Polynomial.X - Polynomial.C ((ζ ^ p.1 + ζ ^ p.2) ^ m))) =
        ∏ r ∈ Finset.piAntidiag S (2 : ℕ),
          (Polynomial.X - Polynomial.C ((∑ j ∈ S, (r j : ℂ) * ζ ^ j) ^ m)) ^
            Nat.multinomial S r := by
    rw [← Finset.prod_fiberwise_of_maps_to hmaps]
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hconst :
        (∏ p ∈ (S ×ˢ S).filter (fun p ↦ pairHist p = r),
            (Polynomial.X - Polynomial.C ((ζ ^ p.1 + ζ ^ p.2) ^ m))) =
          ∏ _p ∈ (S ×ˢ S).filter (fun p ↦ pairHist p = r),
            (Polynomial.X - Polynomial.C ((∑ j ∈ S, (r j : ℂ) * ζ ^ j) ^ m)) := by
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      rcases Finset.mem_filter.mp hp with ⟨hpS, hpr⟩
      rcases Finset.mem_product.mp hpS with ⟨hp1, hp2⟩
      have hsum_p : ∑ j ∈ S, (r j : ℂ) * ζ ^ j = ζ ^ p.1 + ζ ^ p.2 := by
        rw [← hpr]
        simp only [pairHist, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, add_mul,
          ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', hp1, hp2,
          ↓reduceIte]
      rw [hsum_p]
    rw [hconst, Finset.prod_const]
    congr 1
    exact card_pair_fiber_eq_multinomial hr
  have hpair_prod :
      (∏ p ∈ S ×ˢ S, (Polynomial.X - Polynomial.C ((ζ ^ p.1 + ζ ^ p.2) ^ m))) =
        (∏ j : Fin m, (Polynomial.X - Polynomial.C ((1 + ζ ^ (j : ℕ)) ^ m))) ^ m := by
    rw [Finset.prod_product]
    have h1 :
        (∏ x ∈ S, ∏ y ∈ S, (Polynomial.X - Polynomial.C ((ζ ^ x + ζ ^ y) ^ m))) =
          ∏ j₁ : Fin m, ∏ y ∈ S, (Polynomial.X - Polynomial.C ((ζ ^ (j₁ : ℕ) + ζ ^ y) ^ m)) :=
      prod_Icc_eq_prod_fin hm _ _ fun x hx ↦ by
        refine Finset.prod_congr rfl fun y _ ↦ ?_
        rw [root_of_unity_Icc_eq_mod hm hx]
    rw [h1]
    have h2 : ∀ j₁ : Fin m,
        (∏ y ∈ S, (Polynomial.X - Polynomial.C ((ζ ^ (j₁ : ℕ) + ζ ^ y) ^ m))) =
          ∏ j₂ : Fin m, (Polynomial.X - Polynomial.C ((ζ ^ (j₁ : ℕ) + ζ ^ (j₂ : ℕ)) ^ m)) :=
      fun j₁ ↦ prod_Icc_eq_prod_fin hm _ _ fun y hy ↦ by
        rw [root_of_unity_Icc_eq_mod hm hy]
    simp_rw [h2]
    have hshift : ∀ j₁ : Fin m,
        (∏ j₂ : Fin m, (Polynomial.X - Polynomial.C ((ζ ^ (j₁ : ℕ) + ζ ^ (j₂ : ℕ)) ^ m))) =
          ∏ j : Fin m, (Polynomial.X - Polynomial.C ((1 + ζ ^ (j : ℕ)) ^ m)) := fun j₁ ↦ by
      rw [← Fintype.prod_equiv (Equiv.addLeft j₁) _ (fun j₂ ↦
        Polynomial.X - Polynomial.C ((ζ ^ (j₁ : ℕ) + ζ ^ (j₂ : ℕ)) ^ m)) (fun _ ↦ rfl)]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hroot : (ζ ^ (j₁ : ℕ)) ^ m = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hζ_pow, one_pow]
      have hbase : (ζ ^ (j₁ : ℕ) + ζ ^ ((j₁ + j : Fin m) : ℕ)) ^ m = (1 + ζ ^ (j : ℕ)) ^ m := by
        calc (ζ ^ (j₁ : ℕ) + ζ ^ ((j₁ + j : Fin m) : ℕ)) ^ m
            = (ζ ^ (j₁ : ℕ) * (1 + ζ ^ (j : ℕ))) ^ m := by
              congr 1
              rw [Fin.val_add, hζ_mod, pow_add, mul_add, mul_one]
          _ = (ζ ^ (j₁ : ℕ)) ^ m * (1 + ζ ^ (j : ℕ)) ^ m := mul_pow _ _ m
          _ = (1 + ζ ^ (j : ℕ)) ^ m := by rw [hroot, one_mul]
      change Polynomial.X - Polynomial.C ((ζ ^ (j₁ : ℕ) + ζ ^ ((j₁ + j : Fin m) : ℕ)) ^ m) = _
      rw [hbase]
    simp_rw [hshift, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpow_eq : P ^ m = Q ^ m := by
    calc P ^ m
        = Polynomial.X ^ (m * m) *
            ∏ r ∈ Finset.piAntidiag S (2 : ℕ),
              (Polynomial.X - Polynomial.C ((∑ j ∈ S, (r j : ℂ) * ζ ^ j) ^ m)) ^
                Nat.multinomial S r := hP_pow
      _ = Polynomial.X ^ (m * m) *
            (∏ j : Fin m, (Polynomial.X - Polynomial.C ((1 + ζ ^ (j : ℕ)) ^ m))) ^ m := by
            rw [← hfib, hpair_prod]
      _ = (Polynomial.X ^ m *
            ∏ j : Fin m, (Polynomial.X - Polynomial.C ((1 + ζ ^ (j : ℕ)) ^ m))) ^ m := by
            rw [mul_pow, ← pow_mul]
  have hP_monic : P.Monic := charPoly_monic hk _
  have hQ_monic : Q.Monic :=
    (Polynomial.monic_X_pow m).mul
      (Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _)
  exact eq_of_monic_of_pow_eq hm hP_monic hQ_monic hpow_eq

/-- **Proof 2 (`main.tex:180-186`)**: recovers the characteristic polynomial of `D_k(K_2)` from
`charPoly_allOnesTensor_fin_two_from_charpolyJ` (`thm:charpolyJ`) via the shift `λ ↦ λ + 1`. -/
theorem charPoly_steinerHypermatrix_completeGraph_fin_two_from_charpolyJ {k : ℕ} (hk : 2 ≤ k) :
    ((SimpleGraph.completeGraph (Fin 2)).steinerHypermatrix k :
        Hypermatrix k (Fin 2) ℂ).charPoly hk =
      (Polynomial.X + 1) ^ (k - 1) *
        ∏ j : Fin (k - 1),
          (Polynomial.X - Polynomial.C
            ((1 + Complex.exp (2 * Real.pi * Complex.I / ((k - 1 : ℕ) : ℂ)) ^ (j : ℕ)) ^
              (k - 1) - 1)) := by
  rw [charPoly_steinerHypermatrix_completeGraph_fin_two_eq_comp hk,
    charPoly_allOnesTensor_fin_two_from_charpolyJ hk, comp_X_add_one_allOnes_fin_two_rhs]

/-- **Proof 2 determinant recovery (`main.tex:187-191`)**: evaluating `φ_D` at `0` recovers
`det(D_k(K_2)) = (-1) ^ (k - 1) * ∏ j, ((1 + ζ^j)^(k-1) - 1)`. -/
theorem steinerHyperdet_completeGraph_fin_two_from_charPoly_eval_zero {k : ℕ} (hk : 2 ≤ k) :
    (((SimpleGraph.completeGraph (Fin 2)).steinerHyperdet k : ℝ) : ℂ) =
      (-1 : ℂ) ^ (k - 1) *
        ∏ j : Fin (k - 1),
          ((1 + Complex.exp (2 * Real.pi * Complex.I / ((k - 1 : ℕ) : ℂ)) ^ (j : ℕ)) ^
            (k - 1) - 1) := by
  let D : Hypermatrix k (Fin 2) ℂ :=
    ((SimpleGraph.completeGraph (Fin 2)).steinerHypermatrix k : Hypermatrix k (Fin 2) ℂ)
  have hdet_eq :
      (((SimpleGraph.completeGraph (Fin 2)).steinerHyperdet k : ℝ) : ℂ) = D.resultantDet hk := by
    rw [SimpleGraph.steinerHyperdet_eq_resultantDet (SimpleGraph.completeGraph (Fin 2)) hk]
    change Complex.ofRealHom
      (((SimpleGraph.completeGraph (Fin 2)).steinerHypermatrix k :
        Hypermatrix k (Fin 2) ℝ).resultantDet hk) = _
    rw [Hypermatrix.map_resultantDet hk Complex.ofRealHom]
    congr 1
    funext m
    exact SimpleGraph.steinerHypermatrix_map Complex.ofRealHom (SimpleGraph.completeGraph (Fin 2))
      k m
  have heval0 : (D.charPoly hk).eval 0 = D.resultantDet hk := by
    rw [Hypermatrix.eval_charPoly hk D 0, zero_smul, zero_sub,
      show (-D : Hypermatrix k (Fin 2) ℂ) = (-1 : ℂ) • D from by
        funext m; simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul],
      Hypermatrix.resultantDet_smul hk]
    have hpow : (-1 : ℂ) ^ (Fintype.card (Fin 2) * (k - 1) ^ (Fintype.card (Fin 2) - 1)) = 1 := by
      simp only [Fintype.card_fin, show 2 - 1 = 1 from rfl, pow_one, pow_mul]
      norm_num
    rw [hpow, one_mul]
  have hpoly0 := congrArg (fun p : Polynomial ℂ ↦ p.eval 0)
    (charPoly_steinerHypermatrix_completeGraph_fin_two_from_charpolyJ hk)
  change (D.charPoly hk).eval 0 = _ at hpoly0
  rw [heval0] at hpoly0
  rw [hdet_eq, hpoly0]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, zero_add, one_pow, one_mul, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_C, zero_sub]
  have hneg : ∀ j : Fin (k - 1),
      -((1 + Complex.exp (2 * Real.pi * Complex.I / ((k - 1 : ℕ) : ℂ)) ^ (j : ℕ)) ^
          (k - 1) - 1) =
        (-1 : ℂ) *
          ((1 + Complex.exp (2 * Real.pi * Complex.I / ((k - 1 : ℕ) : ℂ)) ^ (j : ℕ)) ^
            (k - 1) - 1) := fun j ↦ neg_eq_neg_one_mul _
  simp_rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end ProofTwo

/-! ### 4. Corollary: Spectral Radius of `D_k(K_2)` (`main.tex:195-200`) -/

section SpectralRadius

private lemma toComplex_steinerHypermatrix_completeGraph_fin_two {k : ℕ} :
    Hypermatrix.toComplex
        ((SimpleGraph.completeGraph (Fin 2)).steinerHypermatrix k : Hypermatrix k (Fin 2) ℝ) =
      ((SimpleGraph.completeGraph (Fin 2)).steinerHypermatrix k : Hypermatrix k (Fin 2) ℂ) := by
  funext m
  rw [Hypermatrix.toComplex_apply]
  exact SimpleGraph.steinerHypermatrix_map Complex.ofRealHom
    (SimpleGraph.completeGraph (Fin 2)) k m

/-- **Corollary (`main.tex:195-197`)**: for order `k ≥ 2`, the Steiner distance hypermatrix
`D_k(K_2)` has spectral radius `2 ^ (k - 1) - 1`. -/
theorem spectralRadius_completeGraph_fin_two {k : ℕ} (hk : 2 ≤ k) :
    ((SimpleGraph.completeGraph (Fin 2)).steinerHypermatrix k :
      Hypermatrix k (Fin 2) ℝ).spectralRadius = (2 : ℝ) ^ (k - 1) - 1 := by
  let x : Fin 2 → ℝ := ![1, 1]
  have hx_pos : x ∈ Hypermatrix.posOrthant (Fin 2) := fun i ↦ by fin_cases i <;> norm_num [x]
  have hx_ne : x ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have hx_eig :
      ((SimpleGraph.completeGraph (Fin 2)).steinerHypermatrix k :
        Hypermatrix k (Fin 2) ℝ).IsEigenvector ((2 : ℝ) ^ (k - 1) - 1) x := by
    refine ⟨hx_ne, funext fun i ↦ ?_⟩
    rw [SimpleGraph.contract_steinerHypermatrix_completeGraph_fin_two (by omega : 1 ≤ k) x i]
    fin_cases i <;> simp [x, one_add_one_eq_two]
  exact (Hypermatrix.eq_spectralRadius_of_isEigenvector_of_mem_posOrthant hk
    (SimpleGraph.isSymmetric_steinerHypermatrix (SimpleGraph.completeGraph (Fin 2)) k)
    (SimpleGraph.isNonneg_steinerHypermatrix (SimpleGraph.completeGraph (Fin 2)) k)
    hx_pos hx_eig).symm

/-- Exact classification of all complex eigenvalues of `Hypermatrix.toComplex (D_k(K_2))`
(`main.tex:198-199`): `μ` is an eigenvalue iff `μ = -1` or
`μ = (1 + ζ ^ j) ^ (k - 1) - 1` for some `0 ≤ j ≤ k - 2`. -/
theorem isEigenvalue_completeGraph_fin_two_iff {k : ℕ} (hk : 2 ≤ k) (μ : ℂ) :
    Hypermatrix.IsEigenvalue
        (Hypermatrix.toComplex
          ((SimpleGraph.completeGraph (Fin 2)).steinerHypermatrix k :
            Hypermatrix k (Fin 2) ℝ)) μ ↔
      μ = -1 ∨
        ∃ j : Fin (k - 1),
          μ =
            (1 + Complex.exp (2 * Real.pi * Complex.I / ((k - 1 : ℕ) : ℂ)) ^ (j : ℕ)) ^
              (k - 1) - 1 := by
  rw [toComplex_steinerHypermatrix_completeGraph_fin_two]
  constructor
  · intro hμ
    have hroot := Hypermatrix.IsEigenvalue.isRoot_charPoly (hr := hk) hμ
    rw [Polynomial.IsRoot, charPoly_steinerHypermatrix_completeGraph_fin_two hk,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_prod] at hroot
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hroot
    rcases mul_eq_zero.mp hroot with hpow | hprod
    · left
      exact eq_neg_of_add_eq_zero_left (eq_zero_of_pow_eq_zero hpow)
    · right
      obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hprod
      exact ⟨j, sub_eq_zero.mp hj⟩
  · intro hμ
    rw [Hypermatrix.isEigenvalue_iff_isRoot_charPoly hk _ μ, Polynomial.IsRoot,
      charPoly_steinerHypermatrix_completeGraph_fin_two hk, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rcases hμ with rfl | ⟨j, rfl⟩
    · simp [zero_pow (by omega : k - 1 ≠ 0)]
    · rw [Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _), mul_zero]

/-- **Eigenvalue modulus bound (`main.tex:198-200`)**: every complex eigenvalue `μ` of
`Hypermatrix.toComplex (D_k(K_2))` satisfies `‖μ‖ ≤ 2 ^ (k - 1) - 1`. -/
theorem norm_le_two_pow_sub_one_of_isEigenvalue {k : ℕ} (hk : 2 ≤ k) {μ : ℂ}
    (hμ : Hypermatrix.IsEigenvalue
      (Hypermatrix.toComplex
        ((SimpleGraph.completeGraph (Fin 2)).steinerHypermatrix k :
          Hypermatrix k (Fin 2) ℝ)) μ) :
    ‖μ‖ ≤ (2 : ℝ) ^ (k - 1) - 1 := by
  have hgreat := Hypermatrix.isGreatest_norm_eigenvalues_spectralRadius hk
    (SimpleGraph.isSymmetric_steinerHypermatrix (SimpleGraph.completeGraph (Fin 2)) k)
    (SimpleGraph.isNonneg_steinerHypermatrix (SimpleGraph.completeGraph (Fin 2)) k)
  rw [← spectralRadius_completeGraph_fin_two hk]
  exact hgreat.2 ⟨μ, hμ, rfl⟩

/-- Attainment at `j = 0` (`main.tex:199-200`): `((2 : ℂ) ^ (k - 1) - 1)` is a complex eigenvalue
of `Hypermatrix.toComplex (D_k(K_2))` whose modulus equals `(2 : ℝ) ^ (k - 1) - 1`. -/
theorem isEigenvalue_completeGraph_fin_two_two_pow_sub_one {k : ℕ} (hk : 2 ≤ k) :
    Hypermatrix.IsEigenvalue
        (Hypermatrix.toComplex
          ((SimpleGraph.completeGraph (Fin 2)).steinerHypermatrix k :
            Hypermatrix k (Fin 2) ℝ)) ((2 : ℂ) ^ (k - 1) - 1) ∧
      ‖((2 : ℂ) ^ (k - 1) - 1)‖ = (2 : ℝ) ^ (k - 1) - 1 := by
  refine ⟨(isEigenvalue_completeGraph_fin_two_iff hk _).mpr ?_, ?_⟩
  · refine Or.inr ⟨⟨0, by omega⟩, ?_⟩
    simp [one_add_one_eq_two]
  · have hnonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (k - 1) - 1 := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := one_le_pow₀ (by norm_num)
      linarith
    rw [show ((2 : ℂ) ^ (k - 1) - 1) = (((2 : ℝ) ^ (k - 1) - 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]

end SpectralRadius

end Papers.arxiv_2403_02287
