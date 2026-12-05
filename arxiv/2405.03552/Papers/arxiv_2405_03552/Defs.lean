module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Shakov, "Polynomials whose divisors
   are enumerated by $SL_2(N_0)$", arXiv:2405.03552 (v1), https://arxiv.org/abs/2405.03552v1.
   Original paper copyright (c) 2024 Anton Shakov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ContinuedFractions.SpecialLinearNat.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.ComputeDegree

/-!
# Polynomials Enumerated by $SL_2(\mathbb{N}_0)$: Core Definitions

This module formalizes Section 1 and the divisor-pair and monoid-action foundations of Section 2 of
Anton Shakov, *Polynomials in $\mathbf{Z}[x]$ whose divisors are enumerated by
$SL_2(\mathbf{N}_0)$* (`arXiv:2405.03552v1`), under standard Lean axioms on
`Matrix.SpecialLinearNat` ($SL_2(\mathbb{N}_0)$), `ℤ[X]`, and `ℕ × ℕ`.

## Main declarations

* **Diophantus identities and introductory bridges (Section 1--2)**:
  `diophantus_identity`, `diophantus_det_identity`, `diophantus_connection`,
  `diophantus_add_identity`, `diophantus_sub_identity`, `diophantus_sub_swap_identity`,
  `phiPoly_zero_isBunyakovsky`, `landau_of_bunyakovskyConjecture`.
* **Quadratic families, divisor pairs, and $\Phi_\beta, \Psi_\beta$ (Section 2)**:
  `phiPoly`, `psiPoly`, `eval_phiPoly`, `eval_psiPoly`, `phiPoly_nonvanishing_of_nonneg`,
  `psiPoly_nonvanishing_of_pos`, `divisorPairs`, `mem_divisorPairs_iff`, `phiMapPair`, `PhiMap`,
  `psiMapPair`, `PsiMap`.
* **Matrix-complement propositions and pair operators $\bar{S}, \bar{c}_f, \bar{T}_f$ (Section 2)**:
  `comp_outer_conj`, `comp_alternating_word`, `genT_mul_eq_comp_genS_comp'`,
  `uniqueness_of_left_factors`, `sBar`, `cBar`, `tBar`, `sl2Action`, `sBar_mem_divisorPairs`,
  `cBar_mem_divisorPairs`, `tBar_mem_divisorPairs_of_eval_ne_zero`, `tBar_mem_divisorPairs`,
  `cBar_cBar_eq`, `psiPoly_zero_discrepancy`.

## Source correspondence

* Section 1: Diophantus' identity and `\label{connection}`
  (`diophantus_identity`, `diophantus_det_identity`, `diophantus_connection`); Conjectures
  `\label{landau}` and `\label{bunyakovsky}` (`phiPoly_zero_isBunyakovsky`,
  `landau_of_bunyakovskyConjecture` via `Polynomial.BunyakovskyConjecture`); generator powers and
  `\label{remark_interior}` (`Matrix.SpecialLinearNat.genS_pow`,
  `Matrix.SpecialLinearNat.genT_pow`, `Matrix.SpecialLinearNat.IsInterior`).
* Section 2: `\label{lilphiandpsi}` (`phiPoly`, `psiPoly`),
  `divisorPairs`, `PhiMap`, `\label{Psifamily}` (`PsiMap`), `\label{refl}`
  (`comp_alternating_word`), `\label{depmatrix}` (`genT_mul_eq_comp_genS_comp'`),
  `\label{uniqueness of factors}` (`uniqueness_of_left_factors`), `\label{c_bar_f}` (`cBar`),
  `sBar`, `tBar`, `sl2Action`, and `\label{invariance}` (`sBar_mem_divisorPairs`,
  `cBar_mem_divisorPairs`, `tBar_mem_divisorPairs_of_eval_ne_zero`, `tBar_mem_divisorPairs`).

## Formalization Notes

* Section 2 (`arXiv:2405.03552v1`, Proposition `\label{invariance}`, line 550): $\bar{c}_f(m, n) =
  (|f(n)|/m, n)$ requires $m \neq 0$ (as noted in Definition `\label{c_bar_f}`), and when
  $f(n) = 0$ (e.g. $f = \psi_0$ at $(1, 1) \in \mathcal{D}_{\psi_0}$) we have
  $\bar{c}_{\psi_0}(1, 1) = (0, 1)$, so the outer $\bar{c}_f$ in
  $\bar{T}_f = \bar{c}_f \circ \bar{S} \circ \bar{c}_f$ divides by $0$, while at $(2, 1)$ the map
  $\bar{c}_{\psi_0}$ fails involutivity (`psiPoly_zero_discrepancy`). Guarding $\bar{c}_f$ by
  $m \neq 0$ and $\bar{T}_f$ / involutivity by $f(n) \neq 0$ yields sharp statements.
-/

public section

namespace Polynomial

/-- A polynomial `f : ℤ[X]` satisfies the Bunyakovsky conditions: positive degree, positive leading
coefficient, irreducible over `ℤ`, and no integer `d > 1` divides `f(n)` for all `n : ℕ`. -/
def IsBunyakovsky (f : ℤ[X]) : Prop :=
  0 < f.natDegree ∧ 0 < f.leadingCoeff ∧ Irreducible f ∧
    ∀ d : ℕ, 1 < d → ¬ ∀ n : ℕ, (d : ℤ) ∣ f.eval (n : ℤ)

/-- Bunyakovsky's conjecture: every `f : ℤ[X]` satisfying `f.IsBunyakovsky` takes prime values
`|f(n)|` for infinitely many `n : ℕ`. -/
def BunyakovskyConjecture : Prop :=
  ∀ f : ℤ[X], f.IsBunyakovsky → {n : ℕ | (f.eval (n : ℤ)).natAbs.Prime}.Infinite

end Polynomial

namespace Papers.arxiv_2405_03552

open PaperLib Matrix SpecialLinearNat Polynomial

section EntryInequalities

/-- Natural-number Diophantus factorization `(a * c + b * d) ^ 2 + 1 = (a ^ 2 + b ^ 2) *
(c ^ 2 + d ^ 2)` for every matrix `A` in `Matrix.SpecialLinearNat`. -/
theorem diophantus_connection (A : SpecialLinearNat) :
    (toNatMatrix A 0 0 * toNatMatrix A 1 0 + toNatMatrix A 0 1 * toNatMatrix A 1 1) ^ 2 + 1 =
      (toNatMatrix A 0 0 ^ 2 + toNatMatrix A 0 1 ^ 2) *
        (toNatMatrix A 1 0 ^ 2 + toNatMatrix A 1 1 ^ 2) := by
  have hdet := det_nat_eq A
  zify at hdet ⊢
  nlinarith

/-- If `b < a` in the top row of `A : SpecialLinearNat`, then `b * d ≤ a * c`. -/
theorem mul_le_mul_of_lt_first_row {A : SpecialLinearNat}
    (hab : toNatMatrix A 0 1 < toNatMatrix A 0 0) :
    toNatMatrix A 0 1 * toNatMatrix A 1 1 ≤ toNatMatrix A 0 0 * toNatMatrix A 1 0 := by
  have hdet := det_nat_eq A
  rcases Nat.eq_zero_or_pos (toNatMatrix A 0 1) with hb0 | _
  · simp [hb0]
  · have hdpos : 0 < toNatMatrix A 1 1 := by
      rcases Nat.eq_zero_or_pos (toNatMatrix A 1 1) with hd0 | hd
      · rw [hd0, mul_zero] at hdet; omega
      · exact hd
    have h1 := Nat.mul_le_mul_right (toNatMatrix A 1 1) hab
    have h2 := Nat.mul_le_mul_right (toNatMatrix A 1 0) (Nat.le_of_lt hab)
    nlinarith

/-- If `b < a` in the top row of a non-identity `A : SpecialLinearNat`, then `d ≤ c`. -/
theorem snd_row_ge_of_lt_first_row {A : SpecialLinearNat}
    (hab : toNatMatrix A 0 1 < toNatMatrix A 0 0) (hA : A ≠ 1) :
    toNatMatrix A 1 1 ≤ toNatMatrix A 1 0 := by
  have hdet := det_nat_eq A
  rcases Nat.eq_zero_or_pos (toNatMatrix A 1 0) with hc0 | hcpos
  · exfalso
    rw [hc0, mul_zero, zero_add] at hdet
    have ha1 : toNatMatrix A 0 0 = 1 := by
      rcases ha : toNatMatrix A 0 0 with _ | _ | k <;>
        rcases hd : toNatMatrix A 1 1 with _ | _ | m <;> rw [ha, hd] at hdet <;> nlinarith
    have hd1 : toNatMatrix A 1 1 = 1 := by rw [ha1, one_mul] at hdet; exact hdet
    have hb0 : toNatMatrix A 0 1 = 0 := by omega
    apply hA; apply SpecialLinearNat.ext_nat; intro i j
    fin_cases i <;> fin_cases j <;> simp [ha1, hb0, hc0, hd1]
  · have hsub : 1 ≤ (toNatMatrix A 0 0 - toNatMatrix A 0 1) * toNatMatrix A 1 0 :=
      Nat.mul_pos (by omega) hcpos
    rw [Nat.sub_mul] at hsub
    nlinarith

/-- If `a ≤ b` in the top row of `A : SpecialLinearNat`, then `c < d` and `a * c < b * d`. -/
theorem snd_row_lt_and_mul_lt_of_le_first_row {A : SpecialLinearNat}
    (hab : toNatMatrix A 0 0 ≤ toNatMatrix A 0 1) :
    toNatMatrix A 1 0 < toNatMatrix A 1 1 ∧
      toNatMatrix A 0 0 * toNatMatrix A 1 0 < toNatMatrix A 0 1 * toNatMatrix A 1 1 := by
  have hdet := det_nat_eq A
  have hac_le := Nat.mul_le_mul_right (toNatMatrix A 1 0) hab
  have had_le := Nat.mul_le_mul_right (toNatMatrix A 1 1) hab
  refine ⟨?_, by omega⟩
  by_contra hge
  have hle := Nat.mul_le_mul_left (toNatMatrix A 0 0)
    (show toNatMatrix A 1 1 ≤ toNatMatrix A 1 0 by omega)
  omega

/-- Outer conjugation formula for the complement `SpecialLinearNat.comp` by `[[0, 1], [1, 0]]`. -/
theorem comp_outer_conj (A : SpecialLinearNat) :
    ((SpecialLinearNat.comp A : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of ![![(0 : ℤ), 1], ![1, 0]] *
        ((A : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *
          Matrix.of ![![(0 : ℤ), 1], ![1, 0]] :=
  SpecialLinearNat.coe_comp_eq_conj A

/-- Reflection across alternating products of `genS ^ α` and `genT ^ α`: `SpecialLinearNat.comp`
swaps `genS ^ α` and `genT ^ α` in every factor list. -/
theorem comp_alternating_word (w : List (Bool × ℕ)) :
    SpecialLinearNat.comp
        ((w.map fun p ↦ if p.1 then genT ^ p.2 else genS ^ p.2).prod) =
      (w.map fun p ↦ if p.1 then genS ^ p.2 else genT ^ p.2).prod := by
  induction w with
  | nil => simp
  | cons p w ih =>
    rcases p with ⟨b, α⟩
    cases b <;> simp [List.prod_cons, map_mul, map_pow, ih]

/-- Conjugation relation `genT * A = comp (genS * comp A)`. -/
theorem genT_mul_eq_comp_genS_comp' (A : SpecialLinearNat) :
    genT * A = SpecialLinearNat.comp (genS * SpecialLinearNat.comp A) :=
  SpecialLinearNat.genT_mul_eq_comp_genS_comp A

/-- Left-factorization dichotomy: for `A ≠ 1`, exactly one of `A`
or `comp A` begins with `genS`. -/
theorem uniqueness_of_left_factors {A : SpecialLinearNat} (hA : A ≠ 1) :
    Xor (∃ B, A = genS * B) (∃ B, SpecialLinearNat.comp A = genS * B) :=
  SpecialLinearNat.left_factor_uniqueness_comp hA

end EntryInequalities

section Diophantus

/-- **Diophantus' identity** (Brahmagupta--Fibonacci identity) in any commutative ring:
`(a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = (a * c + b * d) ^ 2 + (a * d - b * c) ^ 2`. -/
theorem diophantus_identity {R : Type*} [CommRing R] (a b c d : R) :
    (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = (a * c + b * d) ^ 2 + (a * d - b * c) ^ 2 := by
  ring

/-- Determinant form of Diophantus' identity for $2 \times 2$ matrices over a commutative ring. -/
theorem diophantus_det_identity {R : Type*} [CommRing R] (a b c d : R) :
    (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) =
      (a * c + b * d) ^ 2 + (Matrix.of ![![a, b], ![c, d]]).det ^ 2 := by
  simp [Matrix.det_fin_two]
  ring

/-- Additive $\beta$-generalization of Diophantus' identity in any commutative ring. -/
theorem diophantus_add_identity {R : Type*} [CommRing R] (β a b c d : R) :
    (a ^ 2 + β * a * b + b ^ 2) * (c ^ 2 + β * c * d + d ^ 2) =
      (a * c + β * b * c + b * d) ^ 2 +
        β * (a * c + β * b * c + b * d) * (a * d - b * c) + (a * d - b * c) ^ 2 := by
  ring

/-- Subtractive $\beta$-generalization of Diophantus' identity in any commutative ring. -/
theorem diophantus_sub_identity {R : Type*} [CommRing R] (β a b c d : R) :
    (a ^ 2 + β * a * b - b ^ 2) * (c ^ 2 + β * c * d - d ^ 2) =
      (a * c + β * b * c - b * d) ^ 2 +
        β * (a * c + β * b * c - b * d) * (a * d - b * c) - (a * d - b * c) ^ 2 := by
  ring

/-- Column-swapped subtractive $\beta$-generalization of Diophantus' identity in any commutative
ring. -/
theorem diophantus_sub_swap_identity {R : Type*} [CommRing R] (β a b c d : R) :
    (b ^ 2 + β * a * b - a ^ 2) * (d ^ 2 + β * c * d - c ^ 2) =
      (b * d + β * b * c - a * c) ^ 2 +
        β * (b * d + β * b * c - a * c) * (a * d - b * c) - (a * d - b * c) ^ 2 := by
  ring

end Diophantus

section QuadraticFamiliesAndDivisorPairs

/-- The monic quadratic polynomial $\phi_\beta(X) = X^2 + \beta X + 1 \in \mathbb{Z}[X]$. -/
noncomputable def phiPoly (β : ℤ) : ℤ[X] := X ^ 2 + C β * X + 1

/-- Definitional unfolding of `phiPoly`. -/
theorem phiPoly_def (β : ℤ) : phiPoly β = X ^ 2 + C β * X + 1 := by rfl

@[simp, grind =]
theorem eval_phiPoly (β n : ℤ) : (phiPoly β).eval n = n ^ 2 + β * n + 1 := by
  simp [phiPoly]

/-- Explicit formula `phiPoly 0 = X ^ 2 + 1`. -/
theorem phiPoly_zero_eq : phiPoly 0 = X ^ 2 + 1 := by
  simp [phiPoly]

@[simp, grind =]
theorem coeff_phiPoly_zero (β : ℤ) : (phiPoly β).coeff 0 = 1 := by
  simp [phiPoly]

@[simp, grind =]
theorem coeff_phiPoly_one (β : ℤ) : (phiPoly β).coeff 1 = β := by
  simp [phiPoly, coeff_one]

@[simp, grind =]
theorem coeff_phiPoly_two (β : ℤ) : (phiPoly β).coeff 2 = 1 := by
  rw [phiPoly, coeff_add, coeff_add, coeff_C_mul]
  simp [coeff_X_pow, coeff_X, coeff_one]

theorem coeff_phiPoly_of_gt_two (β : ℤ) {k : ℕ} (hk : 2 < k) : (phiPoly β).coeff k = 0 := by
  rw [phiPoly, coeff_add, coeff_add, coeff_C_mul]
  simp only [coeff_X_pow, coeff_X, coeff_one]
  split_ifs <;> omega

@[simp, grind =]
theorem natDegree_phiPoly (β : ℤ) : (phiPoly β).natDegree = 2 := by
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ coeff_phiPoly_of_gt_two β hk)
    (le_natDegree_of_ne_zero ?_)
  rw [coeff_phiPoly_two]; decide

@[simp, grind =]
theorem leadingCoeff_phiPoly (β : ℤ) : (phiPoly β).leadingCoeff = 1 := by
  rw [leadingCoeff, natDegree_phiPoly, coeff_phiPoly_two]

theorem monic_phiPoly (β : ℤ) : (phiPoly β).Monic :=
  leadingCoeff_phiPoly β

/-- `phiPoly 0 = X ^ 2 + 1` satisfies the Bunyakovsky hypotheses. -/
theorem phiPoly_zero_isBunyakovsky : (phiPoly 0).IsBunyakovsky := by
  refine ⟨by rw [natDegree_phiPoly]; omega, by rw [leadingCoeff_phiPoly]; omega, ?_, ?_⟩
  · rw [phiPoly_zero_eq]
    have hdeg : (X ^ 2 + 1 : ℤ[X]).natDegree = 2 := by
      rw [← phiPoly_zero_eq]; exact natDegree_phiPoly 0
    have hlc : (X ^ 2 + 1 : ℤ[X]).leadingCoeff = 1 := by
      rw [← phiPoly_zero_eq]; exact leadingCoeff_phiPoly 0
    have hne : (X ^ 2 + 1 : ℤ[X]) ≠ 0 := fun h0 ↦ by simp [h0] at hlc
    refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
    intro p q hpq
    have hp0 : p ≠ 0 := fun h0 ↦ hne (by simp [hpq, h0])
    have hq0 : q ≠ 0 := fun h0 ↦ hne (by simp [hpq, h0])
    have hdeg_add : p.natDegree + q.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul hp0 hq0, ← hpq, hdeg]
    have hlc_mul : p.leadingCoeff * q.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hpq, hlc]
    by_cases hpdeg : p.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero hpdeg]
      have hu : IsUnit (p.coeff 0) :=
        isUnit_iff_exists_inv.mpr ⟨q.leadingCoeff,
          by rwa [Polynomial.leadingCoeff, hpdeg] at hlc_mul⟩
      exact hu.map Polynomial.C
    · by_cases hqdeg : q.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hqdeg]
        have hu : IsUnit (q.coeff 0) :=
          isUnit_iff_exists_inv.mpr ⟨p.leadingCoeff,
            by rw [← hqdeg, ← Polynomial.leadingCoeff, mul_comm]; exact hlc_mul⟩
        exact hu.map Polynomial.C
      · exfalso
        have hp1 : p.natDegree = 1 := by omega
        have hp_le : p.degree ≤ 1 := Polynomial.degree_le_of_natDegree_le (le_of_eq hp1)
        have hpeq : p = Polynomial.C (p.coeff 1) * X + Polynomial.C (p.coeff 0) :=
          Polynomial.eq_X_add_C_of_degree_le_one hp_le
        have ha_eq : p.coeff 1 = p.leadingCoeff := by rw [Polynomial.leadingCoeff, hp1]
        have ha_sq : p.coeff 1 * p.coeff 1 = 1 := by
          rw [ha_eq]
          rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hlc_mul with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
            simp [h1]
        set r : ℤ := -(p.coeff 1 * p.coeff 0)
        have hpr : p.eval r = 0 := by
          conv_lhs => rw [hpeq]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
            r]
          calc p.coeff 1 * -(p.coeff 1 * p.coeff 0) + p.coeff 0
              = -(p.coeff 1 * p.coeff 1) * p.coeff 0 + p.coeff 0 := by ring
            _ = 0 := by rw [ha_sq]; ring
        have heval : (X ^ 2 + 1 : ℤ[X]).eval r = 0 := by
          rw [hpq, Polynomial.eval_mul, hpr, zero_mul]
        simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one] at heval
        nlinarith
  · intro d hd hall
    have h0 := hall 0
    simp only [eval_phiPoly, Nat.cast_zero, sq, mul_zero, zero_add] at h0
    have hd1 : d ∣ 1 := Int.natCast_dvd_natCast.mp h0
    have := Nat.le_of_dvd (by decide) hd1
    omega

/-- Landau's 4th problem follows as a special case of `Polynomial.BunyakovskyConjecture`. -/
theorem landau_of_bunyakovskyConjecture (hB : Polynomial.BunyakovskyConjecture) :
    {n : ℕ | (n ^ 2 + 1).Prime}.Infinite := by
  have h := hB (phiPoly 0) phiPoly_zero_isBunyakovsky
  convert h using 1
  ext n
  simp only [Set.mem_ofPred_eq, eval_phiPoly, zero_mul, add_zero]
  rw [show (n : ℤ) ^ 2 + 1 = ((n ^ 2 + 1 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]

/-- For `0 ≤ β` and `n : ℕ`, `(phiPoly β).eval (n : ℤ)` is strictly positive. -/
theorem phiPoly_eval_pos_of_nonneg {β : ℤ} (hβ : 0 ≤ β) (n : ℕ) :
    0 < (phiPoly β).eval (n : ℤ) := by
  rw [eval_phiPoly]
  have hn : (0 : ℤ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- For `0 ≤ β`, `phiPoly β` is nonvanishing on `ℕ`. -/
theorem phiPoly_nonvanishing_of_nonneg {β : ℤ} (hβ : 0 ≤ β) (n : ℕ) :
    (phiPoly β).eval (n : ℤ) ≠ 0 :=
  ne_of_gt (phiPoly_eval_pos_of_nonneg hβ n)

/-- The monic quadratic polynomial $\psi_\beta(X) = X^2 + \beta X - 1 \in \mathbb{Z}[X]$. -/
noncomputable def psiPoly (β : ℤ) : ℤ[X] := X ^ 2 + C β * X - 1

/-- Definitional unfolding of `psiPoly`. -/
theorem psiPoly_def (β : ℤ) : psiPoly β = X ^ 2 + C β * X - 1 := by rfl

@[simp, grind =]
theorem eval_psiPoly (β n : ℤ) : (psiPoly β).eval n = n ^ 2 + β * n - 1 := by
  simp [psiPoly]

@[simp, grind =]
theorem coeff_psiPoly_zero (β : ℤ) : (psiPoly β).coeff 0 = -1 := by
  simp [psiPoly]

@[simp, grind =]
theorem coeff_psiPoly_one (β : ℤ) : (psiPoly β).coeff 1 = β := by
  simp [psiPoly, coeff_one]

@[simp, grind =]
theorem coeff_psiPoly_two (β : ℤ) : (psiPoly β).coeff 2 = 1 := by
  rw [psiPoly, coeff_sub, coeff_add, coeff_C_mul]
  simp [coeff_X_pow, coeff_X, coeff_one]

theorem coeff_psiPoly_of_gt_two (β : ℤ) {k : ℕ} (hk : 2 < k) : (psiPoly β).coeff k = 0 := by
  rw [psiPoly, coeff_sub, coeff_add, coeff_C_mul]
  simp only [coeff_X_pow, coeff_X, coeff_one]
  split_ifs <;> omega

@[simp, grind =]
theorem natDegree_psiPoly (β : ℤ) : (psiPoly β).natDegree = 2 := by
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ coeff_psiPoly_of_gt_two β hk)
    (le_natDegree_of_ne_zero ?_)
  rw [coeff_psiPoly_two]; decide

@[simp, grind =]
theorem leadingCoeff_psiPoly (β : ℤ) : (psiPoly β).leadingCoeff = 1 := by
  rw [leadingCoeff, natDegree_psiPoly, coeff_psiPoly_two]

theorem monic_psiPoly (β : ℤ) : (psiPoly β).Monic :=
  leadingCoeff_psiPoly β

/-- For `0 < β` and `1 ≤ n`, `(psiPoly β).eval (n : ℤ)` is strictly positive. -/
theorem psiPoly_eval_pos_of_pos {β : ℤ} (hβ : 0 < β) {n : ℕ} (hn : 1 ≤ n) :
    0 < (psiPoly β).eval (n : ℤ) := by
  rw [eval_psiPoly]
  have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
  nlinarith

/-- For `0 < β`, `psiPoly β` is nonvanishing on `ℕ`. -/
theorem psiPoly_nonvanishing_of_pos {β : ℤ} (hβ : 0 < β) (n : ℕ) :
    (psiPoly β).eval (n : ℤ) ≠ 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact ne_of_gt (psiPoly_eval_pos_of_pos hβ hn)

/-- The divisor-pair set $\mathcal{D}_f = \{(m, n) \in \mathbb{N}_0 \times \mathbb{N}_0 \mid
m \mid f(n)\}$ of an integer polynomial `f : ℤ[X]`. -/
def divisorPairs (f : ℤ[X]) : Set (ℕ × ℕ) :=
  {p | (p.1 : ℤ) ∣ f.eval (p.2 : ℤ)}

/-- Definitional equality for `divisorPairs`. -/
theorem divisorPairs_def (f : ℤ[X]) :
    divisorPairs f = {p | (p.1 : ℤ) ∣ f.eval (p.2 : ℤ)} := by rfl

@[simp, grind =]
theorem mem_divisorPairs_iff {f : ℤ[X]} {p : ℕ × ℕ} :
    p ∈ divisorPairs f ↔ (p.1 : ℤ) ∣ f.eval (p.2 : ℤ) := by rfl

/-- Every polynomial admits `(1, n)` as a divisor pair for every `n : ℕ`. -/
theorem one_mem_divisorPairs (f : ℤ[X]) (n : ℕ) : (1, n) ∈ divisorPairs f := by simp

/-- Every polynomial admits the root pair `(1, 0)` as a divisor pair. -/
theorem one_zero_mem_divisorPairs (f : ℤ[X]) : (1, 0) ∈ divisorPairs f :=
  one_mem_divisorPairs f 0

/-- Every polynomial admits `(|f(n)|, n)` as a divisor pair for every `n : ℕ`. -/
theorem natAbs_eval_mem_divisorPairs (f : ℤ[X]) (n : ℕ) :
    ((f.eval (n : ℤ)).natAbs, n) ∈ divisorPairs f :=
  Int.natCast_dvd.mpr dvd_rfl

/-- If `(m, n) ∈ divisorPairs f` and `f.eval n ≠ 0`, then `m ≠ 0`. -/
theorem fst_ne_zero_of_mem_divisorPairs {f : ℤ[X]} {p : ℕ × ℕ}
    (hp : p ∈ divisorPairs f) (hf_ne : f.eval (p.2 : ℤ) ≠ 0) : p.1 ≠ 0 := by
  intro hp0
  rw [mem_divisorPairs_iff, hp0, Nat.cast_zero, zero_dvd_iff] at hp
  exact hf_ne hp

/-- Underlying `ℕ × ℕ` pair `(a^2 + β a b + b^2, a c + β b c + b d)` for `PhiMap`. -/
def phiMapPair (β : ℕ) (A : SpecialLinearNat) : ℕ × ℕ :=
  (toNatMatrix A 0 0 ^ 2 + β * toNatMatrix A 0 0 * toNatMatrix A 0 1 + toNatMatrix A 0 1 ^ 2,
    toNatMatrix A 0 0 * toNatMatrix A 1 0 + β * toNatMatrix A 0 1 * toNatMatrix A 1 0 +
      toNatMatrix A 0 1 * toNatMatrix A 1 1)

/-- Definitional unfolding of `phiMapPair`. -/
theorem phiMapPair_def (β : ℕ) (A : SpecialLinearNat) :
    phiMapPair β A =
      (toNatMatrix A 0 0 ^ 2 + β * toNatMatrix A 0 0 * toNatMatrix A 0 1 + toNatMatrix A 0 1 ^ 2,
        toNatMatrix A 0 0 * toNatMatrix A 1 0 + β * toNatMatrix A 0 1 * toNatMatrix A 1 0 +
          toNatMatrix A 0 1 * toNatMatrix A 1 1) := by rfl

@[simp, grind =]
theorem phiMapPair_fst (β : ℕ) (A : SpecialLinearNat) :
    (phiMapPair β A).1 =
      toNatMatrix A 0 0 ^ 2 + β * toNatMatrix A 0 0 * toNatMatrix A 0 1 +
        toNatMatrix A 0 1 ^ 2 := by
  rfl

@[simp, grind =]
theorem phiMapPair_snd (β : ℕ) (A : SpecialLinearNat) :
    (phiMapPair β A).2 =
      toNatMatrix A 0 0 * toNatMatrix A 1 0 + β * toNatMatrix A 0 1 * toNatMatrix A 1 0 +
        toNatMatrix A 0 1 * toNatMatrix A 1 1 := by
  rfl

/-- `phiMapPair β A` belongs to `divisorPairs (phiPoly β)` for all `β` and `A`. -/
theorem phiMapPair_mem_divisorPairs (β : ℕ) (A : SpecialLinearNat) :
    phiMapPair β A ∈ divisorPairs (phiPoly β) := by
  rw [mem_divisorPairs_iff, eval_phiPoly, phiMapPair]
  set a : ℤ := (toNatMatrix A 0 0 : ℤ)
  set b : ℤ := (toNatMatrix A 0 1 : ℤ)
  set c : ℤ := (toNatMatrix A 1 0 : ℤ)
  set d : ℤ := (toNatMatrix A 1 1 : ℤ)
  have hdet : a * d - b * c = 1 := by have h := det_nat_eq A; zify at h; linarith
  refine ⟨c ^ 2 + (β : ℤ) * c * d + d ^ 2, ?_⟩
  push_cast
  have hid := diophantus_add_identity (β : ℤ) a b c d
  rw [hdet] at hid
  linarith

/-- The map $\Phi_\beta : SL_2(\mathbb{N}_0) \to \mathcal{D}_{\phi_\beta}$ sending
$\begin{pmatrix} a & b \\ c & d \end{pmatrix}$ to
$(a^2 + \beta a b + b^2,\ a c + \beta b c + b d)$. -/
def PhiMap (β : ℕ) (A : SpecialLinearNat) : divisorPairs (phiPoly β) :=
  ⟨phiMapPair β A, phiMapPair_mem_divisorPairs β A⟩

/-- Definitional unfolding of `PhiMap`. -/
theorem PhiMap_def (β : ℕ) (A : SpecialLinearNat) :
    PhiMap β A = ⟨phiMapPair β A, phiMapPair_mem_divisorPairs β A⟩ := by rfl

@[simp, grind =]
theorem PhiMap_coe (β : ℕ) (A : SpecialLinearNat) :
    (PhiMap β A : ℕ × ℕ) =
      (toNatMatrix A 0 0 ^ 2 + β * toNatMatrix A 0 0 * toNatMatrix A 0 1 + toNatMatrix A 0 1 ^ 2,
        toNatMatrix A 0 0 * toNatMatrix A 1 0 + β * toNatMatrix A 0 1 * toNatMatrix A 1 0 +
          toNatMatrix A 0 1 * toNatMatrix A 1 1) := by rfl

/-- Value of `PhiMap β` at the identity matrix `1`. -/
theorem PhiMap_one (β : ℕ) : (PhiMap β 1 : ℕ × ℕ) = (1, 0) := by simp

/-- The first coordinate of `PhiMap β A` is strictly positive for all `β` and `A`. -/
theorem PhiMap_fst_pos (β : ℕ) (A : SpecialLinearNat) : 0 < (PhiMap β A : ℕ × ℕ).1 := by
  rw [PhiMap_coe]
  rcases row_nonzero A 0 with ha | hb
  · have := pow_pos (Nat.pos_of_ne_zero ha) 2; omega
  · have := pow_pos (Nat.pos_of_ne_zero hb) 2; omega

/-- Underlying `ℕ × ℕ` pair
`(max a b ^ 2 + β a b - min a b ^ 2, max (a c) (b d) + β b c - min (a c) (b d))` for `PsiMap`. -/
def psiMapPair (β : ℕ) (A : SpecialLinearNat) : ℕ × ℕ :=
  (max (toNatMatrix A 0 0) (toNatMatrix A 0 1) ^ 2 +
      β * toNatMatrix A 0 0 * toNatMatrix A 0 1 -
      min (toNatMatrix A 0 0) (toNatMatrix A 0 1) ^ 2,
    max (toNatMatrix A 0 0 * toNatMatrix A 1 0) (toNatMatrix A 0 1 * toNatMatrix A 1 1) +
      β * toNatMatrix A 0 1 * toNatMatrix A 1 0 -
      min (toNatMatrix A 0 0 * toNatMatrix A 1 0) (toNatMatrix A 0 1 * toNatMatrix A 1 1))

/-- Definitional unfolding of `psiMapPair`. -/
theorem psiMapPair_def (β : ℕ) (A : SpecialLinearNat) :
    psiMapPair β A =
      (max (toNatMatrix A 0 0) (toNatMatrix A 0 1) ^ 2 +
          β * toNatMatrix A 0 0 * toNatMatrix A 0 1 -
          min (toNatMatrix A 0 0) (toNatMatrix A 0 1) ^ 2,
        max (toNatMatrix A 0 0 * toNatMatrix A 1 0) (toNatMatrix A 0 1 * toNatMatrix A 1 1) +
          β * toNatMatrix A 0 1 * toNatMatrix A 1 0 -
          min (toNatMatrix A 0 0 * toNatMatrix A 1 0) (toNatMatrix A 0 1 * toNatMatrix A 1 1)) := by
  rfl

@[simp, grind =]
theorem psiMapPair_fst (β : ℕ) (A : SpecialLinearNat) :
    (psiMapPair β A).1 =
      max (toNatMatrix A 0 0) (toNatMatrix A 0 1) ^ 2 +
        β * toNatMatrix A 0 0 * toNatMatrix A 0 1 -
        min (toNatMatrix A 0 0) (toNatMatrix A 0 1) ^ 2 := by rfl

@[simp, grind =]
theorem psiMapPair_snd (β : ℕ) (A : SpecialLinearNat) :
    (psiMapPair β A).2 =
      max (toNatMatrix A 0 0 * toNatMatrix A 1 0) (toNatMatrix A 0 1 * toNatMatrix A 1 1) +
        β * toNatMatrix A 0 1 * toNatMatrix A 1 0 -
        min (toNatMatrix A 0 0 * toNatMatrix A 1 0) (toNatMatrix A 0 1 * toNatMatrix A 1 1) := by
  rfl

/-- Simplified formula for `psiMapPair β A` when `A 0 1 < A 0 0`. -/
theorem psiMapPair_eq_of_lt (β : ℕ) {A : SpecialLinearNat}
    (hab : toNatMatrix A 0 1 < toNatMatrix A 0 0) :
    psiMapPair β A =
      (toNatMatrix A 0 0 ^ 2 + β * toNatMatrix A 0 0 * toNatMatrix A 0 1 - toNatMatrix A 0 1 ^ 2,
        toNatMatrix A 0 0 * toNatMatrix A 1 0 + β * toNatMatrix A 0 1 * toNatMatrix A 1 0 -
          toNatMatrix A 0 1 * toNatMatrix A 1 1) := by
  have hle := Nat.le_of_lt hab
  have hmul := mul_le_mul_of_lt_first_row hab
  simp [psiMapPair, max_eq_left hle, min_eq_right hle, max_eq_left hmul, min_eq_right hmul]

/-- Simplified formula for `psiMapPair β A` when `A 0 0 ≤ A 0 1`. -/
theorem psiMapPair_eq_of_le (β : ℕ) {A : SpecialLinearNat}
    (hab : toNatMatrix A 0 0 ≤ toNatMatrix A 0 1) :
    psiMapPair β A =
      (toNatMatrix A 0 1 ^ 2 + β * toNatMatrix A 0 0 * toNatMatrix A 0 1 - toNatMatrix A 0 0 ^ 2,
        toNatMatrix A 0 1 * toNatMatrix A 1 1 + β * toNatMatrix A 0 1 * toNatMatrix A 1 0 -
          toNatMatrix A 0 0 * toNatMatrix A 1 0) := by
  have hmul := Nat.le_of_lt (snd_row_lt_and_mul_lt_of_le_first_row hab).2
  simp [psiMapPair, max_eq_right hab, min_eq_left hab, max_eq_right hmul, min_eq_left hmul]

/-- `psiMapPair β A` belongs to `divisorPairs (psiPoly β)` for all `β` and `A`. -/
theorem psiMapPair_mem_divisorPairs (β : ℕ) (A : SpecialLinearNat) :
    psiMapPair β A ∈ divisorPairs (psiPoly β) := by
  rw [mem_divisorPairs_iff, eval_psiPoly]
  have hdet : (toNatMatrix A 0 0 : ℤ) * toNatMatrix A 1 1 -
      (toNatMatrix A 0 1 : ℤ) * toNatMatrix A 1 0 = 1 := by
    have h := det_nat_eq A; zify at h; linarith
  by_cases hab : toNatMatrix A 0 1 < toNatMatrix A 0 0
  · rw [psiMapPair_eq_of_lt β hab]
    have hle := Nat.le_of_lt hab
    have hmul := mul_le_mul_of_lt_first_row hab
    refine ⟨(toNatMatrix A 1 0 : ℤ) ^ 2 + (β : ℤ) * toNatMatrix A 1 0 * toNatMatrix A 1 1 -
      (toNatMatrix A 1 1 : ℤ) ^ 2, ?_⟩
    dsimp only
    zify [le_trans (Nat.pow_le_pow_left hle 2) (Nat.le_add_right _ _),
      le_trans hmul (Nat.le_add_right _ _)]
    have hid := diophantus_sub_identity (β : ℤ)
      (toNatMatrix A 0 0) (toNatMatrix A 0 1) (toNatMatrix A 1 0) (toNatMatrix A 1 1)
    rw [hdet] at hid; linarith
  · have hle : toNatMatrix A 0 0 ≤ toNatMatrix A 0 1 := by omega
    rw [psiMapPair_eq_of_le β hle]
    have hmul := Nat.le_of_lt (snd_row_lt_and_mul_lt_of_le_first_row hle).2
    refine ⟨(toNatMatrix A 1 1 : ℤ) ^ 2 + (β : ℤ) * toNatMatrix A 1 0 * toNatMatrix A 1 1 -
      (toNatMatrix A 1 0 : ℤ) ^ 2, ?_⟩
    dsimp only
    zify [le_trans (Nat.pow_le_pow_left hle 2) (Nat.le_add_right _ _),
      le_trans hmul (Nat.le_add_right _ _)]
    have hid := diophantus_sub_swap_identity (β : ℤ)
      (toNatMatrix A 0 0) (toNatMatrix A 0 1) (toNatMatrix A 1 0) (toNatMatrix A 1 1)
    rw [hdet] at hid; linarith

/-- The map $\Psi_\beta : SL_2(\mathbb{N}_0) \to \mathcal{D}_{\psi_\beta}$ sending
$\begin{pmatrix} a & b \\ c & d \end{pmatrix}$ to
$(\max(a, b)^2 + \beta a b - \min(a, b)^2,\ \max(a c, b d) + \beta b c - \min(a c, b d))$. -/
def PsiMap (β : ℕ) (A : SpecialLinearNat) : divisorPairs (psiPoly β) :=
  ⟨psiMapPair β A, psiMapPair_mem_divisorPairs β A⟩

/-- Definitional unfolding of `PsiMap`. -/
theorem PsiMap_def (β : ℕ) (A : SpecialLinearNat) :
    PsiMap β A = ⟨psiMapPair β A, psiMapPair_mem_divisorPairs β A⟩ := by rfl

@[simp, grind =]
theorem PsiMap_coe (β : ℕ) (A : SpecialLinearNat) :
    (PsiMap β A : ℕ × ℕ) = psiMapPair β A := by rfl

/-- Value of `PsiMap β` at the identity matrix `1`. -/
theorem PsiMap_one (β : ℕ) : (PsiMap β 1 : ℕ × ℕ) = (1, 0) := by simp [psiMapPair]

/-- For `1 ≤ β`, the first coordinate of `PsiMap β A` is strictly positive for all `A`. -/
theorem PsiMap_fst_pos_of_pos {β : ℕ} (hβ : 1 ≤ β) (A : SpecialLinearNat) :
    0 < (PsiMap β A : ℕ × ℕ).1 := by
  rw [PsiMap_coe]
  by_cases hab : toNatMatrix A 0 1 < toNatMatrix A 0 0
  · rw [psiMapPair_eq_of_lt β hab]
    have := Nat.pow_lt_pow_left hab (n := 2) (by decide); dsimp; omega
  · have hle : toNatMatrix A 0 0 ≤ toNatMatrix A 0 1 := by omega
    rw [psiMapPair_eq_of_le β hle]
    have hdet := det_nat_eq A
    have hapos : 1 ≤ toNatMatrix A 0 0 := by
      rcases Nat.eq_zero_or_pos (toNatMatrix A 0 0) with ha0 | hap
      · rw [ha0, zero_mul] at hdet; omega
      · exact hap
    have hsq := Nat.pow_le_pow_left hle 2
    have hprod := Nat.mul_pos (Nat.mul_pos hβ hapos) (le_trans hapos hle)
    dsimp; omega

end QuadraticFamiliesAndDivisorPairs

section PairMapsAndAction

/-- The left-shear pair map $\bar{S}(m, n) = (m, m + n)$ on `ℕ × ℕ`. -/
def sBar (p : ℕ × ℕ) : ℕ × ℕ := (p.1, p.1 + p.2)

/-- Definitional unfolding of `sBar`. -/
theorem sBar_def (p : ℕ × ℕ) : sBar p = (p.1, p.1 + p.2) := by rfl

@[simp, grind =]
theorem sBar_fst (p : ℕ × ℕ) : (sBar p).1 = p.1 := by rfl

@[simp, grind =]
theorem sBar_snd (p : ℕ × ℕ) : (sBar p).2 = p.1 + p.2 := by rfl

/-- Explicit pair formula for `sBar`. -/
@[simp, grind =]
theorem sBar_mk (m n : ℕ) : sBar (m, n) = (m, m + n) := by rfl

/-- The $k$-fold iterate of `sBar` sends `(m, n)` to `(m, k * m + n)`. -/
@[simp, grind =]
theorem sBar_iterate (k : ℕ) (p : ℕ × ℕ) : sBar^[k] p = (p.1, k * p.1 + p.2) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, ih, sBar_def]; ext <;> dsimp; ring

/-- The divisor-complement pair map $\bar{c}_f(m, n) = (|f(n)| / m, n)$ on `ℕ × ℕ`. -/
def cBar (f : ℤ[X]) (p : ℕ × ℕ) : ℕ × ℕ := ((f.eval (p.2 : ℤ)).natAbs / p.1, p.2)

/-- Definitional unfolding of `cBar`. -/
theorem cBar_def (f : ℤ[X]) (p : ℕ × ℕ) :
    cBar f p = ((f.eval (p.2 : ℤ)).natAbs / p.1, p.2) := by rfl

@[simp, grind =]
theorem cBar_fst (f : ℤ[X]) (p : ℕ × ℕ) :
    (cBar f p).1 = (f.eval (p.2 : ℤ)).natAbs / p.1 := by rfl

@[simp, grind =]
theorem cBar_snd (f : ℤ[X]) (p : ℕ × ℕ) : (cBar f p).2 = p.2 := by rfl

/-- Explicit pair formula for `cBar`. -/
@[simp, grind =]
theorem cBar_mk (f : ℤ[X]) (m n : ℕ) : cBar f (m, n) = ((f.eval (n : ℤ)).natAbs / m, n) := by rfl

/-- The right-shear pair map $\bar{T}_f = \bar{c}_f \circ \bar{S} \circ \bar{c}_f$ on `ℕ × ℕ`. -/
def tBar (f : ℤ[X]) (p : ℕ × ℕ) : ℕ × ℕ := cBar f (sBar (cBar f p))

/-- Definitional unfolding of `tBar`. -/
theorem tBar_def (f : ℤ[X]) (p : ℕ × ℕ) : tBar f p = cBar f (sBar (cBar f p)) := by rfl

@[simp, grind =]
theorem tBar_fst (f : ℤ[X]) (p : ℕ × ℕ) :
    (tBar f p).1 =
      (f.eval (((f.eval (p.2 : ℤ)).natAbs / p.1 + p.2 : ℕ) : ℤ)).natAbs /
        ((f.eval (p.2 : ℤ)).natAbs / p.1) := by rfl

@[simp, grind =]
theorem tBar_snd (f : ℤ[X]) (p : ℕ × ℕ) :
    (tBar f p).2 = (f.eval (p.2 : ℤ)).natAbs / p.1 + p.2 := by rfl

/-- Left monoid action of `Matrix.SpecialLinearNat` on `ℕ × ℕ` determined via
`freeMonoidEquiv.symm` by sending `genS` to `sBar` and `genT` to `tBar f`. -/
def sl2Action (f : ℤ[X]) (A : SpecialLinearNat) (p : ℕ × ℕ) : ℕ × ℕ :=
  (freeMonoidEquiv.symm A).toList.foldr (fun b ↦ if b then tBar f else sBar) p

/-- Definitional unfolding of `sl2Action`. -/
theorem sl2Action_def (f : ℤ[X]) (A : SpecialLinearNat) (p : ℕ × ℕ) :
    sl2Action f A p =
      (freeMonoidEquiv.symm A).toList.foldr (fun b ↦ if b then tBar f else sBar) p := by rfl

@[simp, grind =]
theorem sl2Action_one (f : ℤ[X]) (p : ℕ × ℕ) : sl2Action f 1 p = p := by simp [sl2Action]

/-- Multiplicativity of the left action `sl2Action`. -/
theorem sl2Action_mul (f : ℤ[X]) (A B : SpecialLinearNat) (p : ℕ × ℕ) :
    sl2Action f (A * B) p = sl2Action f A (sl2Action f B p) := by
  simp [sl2Action, map_mul, List.foldr_append]

@[simp, grind =]
theorem sl2Action_genS (f : ℤ[X]) (p : ℕ × ℕ) : sl2Action f genS p = sBar p := by simp [sl2Action]

@[simp, grind =]
theorem sl2Action_genT (f : ℤ[X]) (p : ℕ × ℕ) : sl2Action f genT p = tBar f p := by
  simp [sl2Action]

@[simp, grind =]
theorem sl2Action_genS_mul (f : ℤ[X]) (A : SpecialLinearNat) (p : ℕ × ℕ) :
    sl2Action f (genS * A) p = sBar (sl2Action f A p) := by rw [sl2Action_mul, sl2Action_genS]

@[simp, grind =]
theorem sl2Action_genT_mul (f : ℤ[X]) (A : SpecialLinearNat) (p : ℕ × ℕ) :
    sl2Action f (genT * A) p = tBar f (sl2Action f A p) := by rw [sl2Action_mul, sl2Action_genT]

/-- For every `f : ℤ[X]`, `sBar` maps `divisorPairs f` into `divisorPairs f`. -/
theorem sBar_mem_divisorPairs {f : ℤ[X]} {p : ℕ × ℕ} (hp : p ∈ divisorPairs f) :
    sBar p ∈ divisorPairs f := by
  rw [mem_divisorPairs_iff] at hp ⊢
  rw [sBar_fst, sBar_snd, Nat.cast_add]
  have hsub : (p.1 : ℤ) ∣ f.eval ((p.1 : ℤ) + (p.2 : ℤ)) - f.eval (p.2 : ℤ) := by
    simpa using sub_dvd_eval_sub ((p.1 : ℤ) + (p.2 : ℤ)) (p.2 : ℤ) f
  simpa using dvd_add hsub hp

/-- Exact complementary factorization `(cBar f p).1 * p.1 = |f(p.2)|` for `p ∈ divisorPairs f`. -/
theorem cBar_fst_mul_eq {f : ℤ[X]} {p : ℕ × ℕ} (hp : p ∈ divisorPairs f) :
    (cBar f p).1 * p.1 = (f.eval (p.2 : ℤ)).natAbs := by
  rw [cBar_fst]
  exact Nat.div_mul_cancel (Int.natCast_dvd.mp hp)

/-- Exact complementary factorization `p.1 * (cBar f p).1 = |f(p.2)|` for `p ∈ divisorPairs f`. -/
theorem mul_cBar_fst_eq {f : ℤ[X]} {p : ℕ × ℕ} (hp : p ∈ divisorPairs f) :
    p.1 * (cBar f p).1 = (f.eval (p.2 : ℤ)).natAbs := by
  rw [mul_comm, cBar_fst_mul_eq hp]

/-- For `p ∈ divisorPairs f` with `p.1 ≠ 0`, `cBar f p` has a genuine non-zero divisor quotient and
lies in `divisorPairs f`. -/
theorem cBar_mem_divisorPairs {f : ℤ[X]} {p : ℕ × ℕ}
    (hp : p ∈ divisorPairs f) (hp1 : p.1 ≠ 0) : cBar f p ∈ divisorPairs f := by
  rw [mem_divisorPairs_iff] at hp ⊢
  rw [cBar_fst, cBar_snd]
  obtain ⟨q, hq⟩ := Int.natCast_dvd.mp hp
  have hdiv : (f.eval (p.2 : ℤ)).natAbs / p.1 = q := by
    rw [hq]; exact Nat.mul_div_right q (Nat.pos_of_ne_zero hp1)
  rw [hdiv]
  exact Int.natCast_dvd.mpr ⟨p.1, by rw [hq, mul_comm]⟩

/-- If `p ∈ divisorPairs f` and `f.eval p.2 ≠ 0`, then `(cBar f p).1 ≠ 0`. -/
theorem cBar_fst_ne_zero {f : ℤ[X]} {p : ℕ × ℕ}
    (hp : p ∈ divisorPairs f) (hf_ne : f.eval (p.2 : ℤ) ≠ 0) : (cBar f p).1 ≠ 0 := by
  intro hc0
  have hmul := cBar_fst_mul_eq hp
  rw [hc0, zero_mul] at hmul
  exact hf_ne (Int.natAbs_eq_zero.mp hmul.symm)

/-- `cBar f` is an involution on pairs `p ∈ divisorPairs f` with `f.eval p.2 ≠ 0`. -/
theorem cBar_cBar_eq {f : ℤ[X]} {p : ℕ × ℕ}
    (hp : p ∈ divisorPairs f) (hf_ne : f.eval (p.2 : ℤ) ≠ 0) :
    cBar f (cBar f p) = p := by
  have hmul := cBar_fst_mul_eq hp
  have hc_pos : 0 < (cBar f p).1 := Nat.pos_of_ne_zero (cBar_fst_ne_zero hp hf_ne)
  ext
  · rw [cBar_fst, cBar_snd, ← hmul]; exact Nat.mul_div_right p.1 hc_pos
  · rfl

/-- When `p ∈ divisorPairs f` and `f.eval p.2 ≠ 0`, `tBar f p` is evaluated with strictly positive
intermediate divisors and lies in `divisorPairs f`. -/
theorem tBar_mem_divisorPairs_of_eval_ne_zero {f : ℤ[X]} {p : ℕ × ℕ}
    (hp : p ∈ divisorPairs f) (hf_ne : f.eval (p.2 : ℤ) ≠ 0) :
    tBar f p ∈ divisorPairs f :=
  cBar_mem_divisorPairs
    (sBar_mem_divisorPairs (cBar_mem_divisorPairs hp (fst_ne_zero_of_mem_divisorPairs hp hf_ne)))
    (cBar_fst_ne_zero hp hf_ne)

/-- For `f` nonvanishing on `ℕ`, `tBar f` maps `divisorPairs f` into `divisorPairs f`. -/
theorem tBar_mem_divisorPairs {f : ℤ[X]} (hf : ∀ n : ℕ, f.eval (n : ℤ) ≠ 0)
    {p : ℕ × ℕ} (hp : p ∈ divisorPairs f) : tBar f p ∈ divisorPairs f :=
  tBar_mem_divisorPairs_of_eval_ne_zero hp (hf p.2)

/-- For `f` nonvanishing on `ℕ`, `sl2Action f A` preserves `divisorPairs f` for all `A`. -/
theorem sl2Action_mem_divisorPairs {f : ℤ[X]} (hf : ∀ n : ℕ, f.eval (n : ℤ) ≠ 0)
    (A : SpecialLinearNat) {p : ℕ × ℕ} (hp : p ∈ divisorPairs f) :
    sl2Action f A p ∈ divisorPairs f := by
  rw [sl2Action_def]
  induction (freeMonoidEquiv.symm A).toList with
  | nil => exact hp
  | cons b _ ih => cases b <;> [exact sBar_mem_divisorPairs ih; exact tBar_mem_divisorPairs hf ih]

/-- Explicit edge-case witness for `psiPoly 0 = X ^ 2 - 1`: `(1, 1) ∈ divisorPairs (psiPoly 0)`
sends `cBar (psiPoly 0) (1, 1)` to `(0, 1)` (whose first entry vanishes, causing division by `0` in
`tBar`), and `(2, 1) ∈ divisorPairs (psiPoly 0)` fails `cBar`-involutivity despite `2 ≠ 0`. -/
theorem psiPoly_zero_discrepancy :
    (1, 1) ∈ divisorPairs (psiPoly 0) ∧
      cBar (psiPoly 0) (1, 1) = (0, 1) ∧
      (cBar (psiPoly 0) (1, 1)).1 = 0 ∧
      (2, 1) ∈ divisorPairs (psiPoly 0) ∧
      cBar (psiPoly 0) (cBar (psiPoly 0) (2, 1)) ≠ (2, 1) := by
  refine ⟨by simp, by ext <;> simp, by simp, by simp, fun h ↦ ?_⟩
  have h1 := congrArg Prod.fst h
  simp at h1

end PairMapsAndAction

end Papers.arxiv_2405_03552
